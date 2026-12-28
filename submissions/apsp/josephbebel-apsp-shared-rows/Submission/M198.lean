module

public import Submission.M110
public import Submission.M119
public import Submission.M13
public import Submission.M152
public import Submission.M16
public import Submission.M162
public import Submission.M163
public import Submission.M193
public import Submission.M195
public import Submission.M196
public import Submission.M199
public meta import Submission.M3
public import Submission.M345
public import Submission.M51
public import Submission.M72
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Shared-rows 2.8532298: kind RAM library, the adapter's header and stage B (`ModSr2LayKindRamLibTupsAdZb`)

Prefix `sr2lkrta`. `Sr2lkrtaW` (the 28 header words), `Sr2lkrtaBase` (the scratch facts every
fill of the adapter reads: header, SF/SO rows, addresses of the label tables),
`Sr2lkrtaBase.lay` (the fill memory `Sr2lkrtaLay` from it), and **`sr2lkrta_pb_meets`** (prep
stage B: the LT, CRT, CJT, PV, PJ, PS fills; NOT yet proved here).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The 28 header words of the adapter (layout of AdG). -/
structure Sr2lkrtaW where
  sft : ℕ
  sot : ℕ
  nf : ℕ
  no : ℕ
  nk : ℕ
  ff : ℕ
  fo : ℕ
  nr : ℕ
  np : ℕ
  sl : ℕ
  inv : ℕ
  lt : ℕ
  toff : ℕ
  npr : ℕ
  nt : ℕ
  crt : ℕ
  cjt : ℕ
  pv : ℕ
  pj : ℕ
  ps : ℕ
  edg : ℕ
  pa : ℕ
  nb : ℕ
  sigt : ℕ
  vofa : ℕ
  jofa : ℕ
  siga : ℕ
  nj : ℕ

/-- The header as a function of the word index. -/
def Sr2lkrtaW.hv (W : Sr2lkrtaW) (s : ℕ) : ℕ :=
  [W.sft, W.sot, W.nf, W.no, W.nk, W.ff, W.fo, W.nr, W.np, W.sl, W.inv, W.lt, W.toff, W.npr,
   W.nt, W.crt, W.cjt, W.pv, W.pj, W.ps, W.edg, W.pa, W.nb, W.sigt, W.vofa, W.jofa, W.siga, W.nj].getD s 0

@[simp] theorem Sr2lkrtaW.hv_0 (W : Sr2lkrtaW) : W.hv 0 = W.sft := rfl
@[simp] theorem Sr2lkrtaW.hv_1 (W : Sr2lkrtaW) : W.hv 1 = W.sot := rfl
@[simp] theorem Sr2lkrtaW.hv_2 (W : Sr2lkrtaW) : W.hv 2 = W.nf := rfl
@[simp] theorem Sr2lkrtaW.hv_3 (W : Sr2lkrtaW) : W.hv 3 = W.no := rfl
@[simp] theorem Sr2lkrtaW.hv_4 (W : Sr2lkrtaW) : W.hv 4 = W.nk := rfl
@[simp] theorem Sr2lkrtaW.hv_5 (W : Sr2lkrtaW) : W.hv 5 = W.ff := rfl
@[simp] theorem Sr2lkrtaW.hv_6 (W : Sr2lkrtaW) : W.hv 6 = W.fo := rfl
@[simp] theorem Sr2lkrtaW.hv_7 (W : Sr2lkrtaW) : W.hv 7 = W.nr := rfl
@[simp] theorem Sr2lkrtaW.hv_8 (W : Sr2lkrtaW) : W.hv 8 = W.np := rfl
@[simp] theorem Sr2lkrtaW.hv_9 (W : Sr2lkrtaW) : W.hv 9 = W.sl := rfl
@[simp] theorem Sr2lkrtaW.hv_10 (W : Sr2lkrtaW) : W.hv 10 = W.inv := rfl
@[simp] theorem Sr2lkrtaW.hv_11 (W : Sr2lkrtaW) : W.hv 11 = W.lt := rfl
@[simp] theorem Sr2lkrtaW.hv_12 (W : Sr2lkrtaW) : W.hv 12 = W.toff := rfl
@[simp] theorem Sr2lkrtaW.hv_13 (W : Sr2lkrtaW) : W.hv 13 = W.npr := rfl
@[simp] theorem Sr2lkrtaW.hv_14 (W : Sr2lkrtaW) : W.hv 14 = W.nt := rfl
@[simp] theorem Sr2lkrtaW.hv_15 (W : Sr2lkrtaW) : W.hv 15 = W.crt := rfl
@[simp] theorem Sr2lkrtaW.hv_16 (W : Sr2lkrtaW) : W.hv 16 = W.cjt := rfl
@[simp] theorem Sr2lkrtaW.hv_17 (W : Sr2lkrtaW) : W.hv 17 = W.pv := rfl
@[simp] theorem Sr2lkrtaW.hv_18 (W : Sr2lkrtaW) : W.hv 18 = W.pj := rfl
@[simp] theorem Sr2lkrtaW.hv_19 (W : Sr2lkrtaW) : W.hv 19 = W.ps := rfl
@[simp] theorem Sr2lkrtaW.hv_20 (W : Sr2lkrtaW) : W.hv 20 = W.edg := rfl
@[simp] theorem Sr2lkrtaW.hv_21 (W : Sr2lkrtaW) : W.hv 21 = W.pa := rfl
@[simp] theorem Sr2lkrtaW.hv_22 (W : Sr2lkrtaW) : W.hv 22 = W.nb := rfl
@[simp] theorem Sr2lkrtaW.hv_23 (W : Sr2lkrtaW) : W.hv 23 = W.sigt := rfl
@[simp] theorem Sr2lkrtaW.hv_24 (W : Sr2lkrtaW) : W.hv 24 = W.vofa := rfl
@[simp] theorem Sr2lkrtaW.hv_25 (W : Sr2lkrtaW) : W.hv 25 = W.jofa := rfl
@[simp] theorem Sr2lkrtaW.hv_26 (W : Sr2lkrtaW) : W.hv 26 = W.siga := rfl
@[simp] theorem Sr2lkrtaW.hv_27 (W : Sr2lkrtaW) : W.hv 27 = W.nj := rfl

/-- The uniform time of an adapter fill over `n` records. -/
def sr2lkrtaFT (B n : ℕ) : ℕ := sr2lake3FillT n (sr2lkrtaUT B + 80 * 28 + 40)

/-- `cR τ` and `cJ τ` of the labelling, from the header words `numR`, `nP`, `SL`. -/
def sr2lkrtaCR (g : Sr2lvgPar) (W : Sr2lkrtaW) (τ : ℕ) : ℕ :=
  g.nRowP W.nr (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1

def sr2lkrtaCJ (g : Sr2lvgPar) (W : Sr2lkrtaW) (τ : ℕ) : ℕ :=
  W.sl * g.nNmP W.np (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1

def sr2lkrtaCRJ (g : Sr2lvgPar) (W : Sr2lkrtaW) (τ : ℕ) : ℕ := sr2lkrtaCR g W τ * sr2lkrtaCJ g W τ

/-- The tuple triples are in range. -/
theorem sr2lkrta_trip_bd (g : Sr2lvgPar) (hOK : g.OK) {τ : ℕ} (h : τ < g.trips.length) :
    (sr2lvlTrip g τ).1 < 2 ^ g.nK ∧ (sr2lvlTrip g τ).2.1 < 2 ^ g.nK ∧
      (sr2lvlTrip g τ).2.2 < 2 ^ (g.NF + g.NO) := by
  have hm : ((sr2lvlTrip g τ).1, (sr2lvlTrip g τ).2.1, (sr2lvlTrip g τ).2.2) ∈ g.trips := by
    unfold sr2lvlTrip; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
  obtain ⟨h1, h2, -, h3⟩ := g.mem_trips.1 hm
  exact ⟨h1, h2, lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by norm_num)
    (sr2lkrta_sigma_le g hOK _ _))⟩

/-- **The scratch facts** every adapter fill reads. The header at `H`, the SF/SO rows in
`[PG, H)`, the label tables `LT .. PS` at their addresses below `PB`. -/
structure Sr2lkrtaBase (lim : Limits) (μ : ℕ → ℤ) (g : Sr2lvgPar) (W : Sr2lkrtaW)
    (H PG PB : ℕ) : Prop where
  hd : ∀ s < 28, μ (H + s) = W.hv s
  hw : ∀ s < 28, (W.hv s : ℤ) ≤ lim.word
  pg : PG ≤ H ∧ H + 28 ≤ W.inv ∧ W.inv + W.sl * W.np ≤ W.toff
  gv : W.nf = g.NF ∧ W.no = g.NO ∧ W.nk = g.nK ∧ W.ff = g.FF ∧ W.fo = g.FO
  npr : W.npr = 2 ^ g.nK * 2 ^ g.nK
  nt : W.nt = g.trips.length
  ad : W.lt = W.toff + W.npr + 1 ∧ W.crt = W.lt + 3 * W.nt ∧ W.cjt = W.crt + W.nt ∧
    W.pv = W.cjt + W.nt ∧ W.pj = W.pv + W.nt + 1 ∧ W.ps = W.pj + W.nt + 1 ∧
    W.ps + W.nt + 1 ≤ PB
  sf : ∀ l < 2 ^ g.nK, ∀ s < g.NF, μ (W.sft + l * g.NF + s) = sr2lkrlMem (g.SF l) s ∧
    PG ≤ W.sft + l * g.NF + s ∧ W.sft + l * g.NF + s < H
  so : ∀ l < 2 ^ g.nK, ∀ s < g.NO, μ (W.sot + l * g.NO + s) = sr2lkrlMem (g.SO l) s ∧
    PG ≤ W.sot + l * g.NO + s ∧ W.sot + l * g.NO + s < H
  ok : g.OK

theorem Sr2lkrtaBase.ntO {lim : Limits} {μ : ℕ → ℤ} {g : Sr2lvgPar} {W : Sr2lkrtaW}
    {H PG PB : ℕ} (hI : Sr2lkrtaBase lim μ g W H PG PB) :
    sr2lake3Off (sr2lkrtaBf g) (2 ^ g.nK * 2 ^ g.nK) = W.nt := by
  rw [hI.nt, sr2lkrta_trips_len]

/-- The base facts move to a memory that agrees on `[PG, LT)`. -/
theorem Sr2lkrtaBase.agree {lim : Limits} {μ μ' : ℕ → ℤ} {g : Sr2lvgPar} {W : Sr2lkrtaW}
    {H PG PB : ℕ} (hI : Sr2lkrtaBase lim μ g W H PG PB)
    (hag : ∀ z, PG ≤ z → z < W.lt → μ' z = μ z) : Sr2lkrtaBase lim μ' g W H PG PB := by
  obtain ⟨h1, h2, h3⟩ := hI.pg
  have hl := hI.ad.1
  refine ⟨fun s hs => ?_, hI.hw, hI.pg, hI.gv, hI.npr, hI.nt, hI.ad, fun l hl' s hs => ?_,
    fun l hl' s hs => ?_, hI.ok⟩
  · rw [hag _ (by omega) (by omega)]; exact hI.hd s hs
  · obtain ⟨a, b, c⟩ := hI.sf l hl' s hs; exact ⟨by rw [hag _ b (by omega)]; exact a, b, c⟩
  · obtain ⟨a, b, c⟩ := hI.so l hl' s hs; exact ⟨by rw [hag _ b (by omega)]; exact a, b, c⟩

/-- **The fill memory** from the base facts and the LT table, for a target `[A1, A2)` above the
label tables or below `PG`. -/
theorem Sr2lkrtaBase.lay {lim : Limits} {μ : ℕ → ℤ} {g : Sr2lvgPar} {W : Sr2lkrtaW}
    {H PG PB A1 A2 : ℕ} (hI : Sr2lkrtaBase lim μ g W H PG PB)
    (hlt : ∀ τ < W.nt, ∀ f < 3, μ (W.lt + 3 * τ + f) = ((sr2lkrtaTw (sr2lvlTrip g τ)).getD f 0 : ℤ))
    (hA : W.ps + W.nt + 1 ≤ A1 ∨ A2 ≤ PG) :
    Sr2lkrtaLay μ g H PB A1 A2 W.hv W.nt (sr2lvlTrip g) := by
  obtain ⟨h1, h2, h3⟩ := hI.pg
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hI.ad
  obtain ⟨g1, g2, g3, g4, g5⟩ := hI.gv
  refine ⟨fun s hs => ⟨hI.hd s hs, by omega, by omega⟩, fun l hl s hs => ?_, fun l hl s hs => ?_,
    fun τ hτ f hf => ⟨hlt τ hτ f hf, by simp only [Sr2lkrtaW.hv_11]; omega, by simp only [Sr2lkrtaW.hv_11]; omega⟩, ⟨g1, g2, g3, g4, g5⟩,
    fun τ hτ => ?_⟩
  · obtain ⟨a, b, c⟩ := hI.sf l hl s hs; exact ⟨a, by simp only [Sr2lkrtaW.hv_0]; omega, by simp only [Sr2lkrtaW.hv_0]; omega⟩
  · obtain ⟨a, b, c⟩ := hI.so l hl s hs; exact ⟨a, by simp only [Sr2lkrtaW.hv_1]; omega, by simp only [Sr2lkrtaW.hv_1]; omega⟩
  · have := sr2lkrta_trip_bd g hI.ok (τ := τ) (by rw [← hI.nt]; exact hτ)
    exact ⟨this.1, this.2.1⟩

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
# Shared-rows 2.8532298: kind RAM library, the prep stage meets: statements (`ModSr2LayKindRamLibTupsAdSStmt`)

Prefix `sr2lkrtaS`. **Design note.** The four stage procedures of `sr2lkrtaPrepBody` meet:
* `sr2lkrtaS_pa_meets`  (20 prep args)   -> `∃ W`, header/TOFF/RB facts, `Sr2lkrtaBase` at `PB₀ = W.ps + W.nt + 1`;
* `sr2lkrtaS_pb_meets`  (args `[H, PB]`)  -> `Sr2lkrtaTabsB` (LT, CRT, CJT, PV, PJ, PS) and `Sr2lkrtaBase` kept;
* `sr2lkrtaS_pc_meets`  (args `[H, PB, TT]`) -> header words 24..26 set (`W'`), TT, VOFA, INV, JOFA, SIGA tables;
* `sr2lkrtaS_pd_meets`  (args `[H, PB, RB]`) -> E9 table and `RB[0..5)`.

Conventions. `W : Sr2lkrtaW` is the header (`W.hv s` = word `s`); `H = SCR + 6`. The header words
24..26 (`vofa, jofa, siga`) are 0 during PA/PB; `Sr2lkrtaBase` is stated with the header **as it is in
memory** (so for PA/PB `W.vofa = W.jofa = W.siga = 0`, and PC's post is stated for `W'` with them set).
`Sr2lkrtaBase.mono_pb` moves `PB₀` to the real `PB`. All numeric bounds are in `Sr2lkrtaNB` (one `B`).
Programs: `Sr2lkrtaIxAt P x` (all procedures/fills present). Depth: every stage meets needs `d + 3 < lim.depth`
(stage at depth `d`, fills at `d+1`, edge pass inside at `d+1` needing `+2`).
Free parameters (`tr = sr2lvlTrip g`, `π`, `sigOf`, `ed`, `pool`) appear only in the PC/PD hypotheses.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- All procedures of the prep present in `P` (stage bodies, fills, shared arithmetic). -/
structure Sr2lkrtaIxAt (P : Program) (x : Sr2lkrtaIx) : Prop where
  pa : P[x.pa]? = some (sr2lkrtaPABody x)
  pb : P[x.pb]? = some (sr2lkrtaPBBody x)
  pc : P[x.pc]? = some (sr2lkrtaPCBody x)
  pd : P[x.pd]? = some (sr2lkrtaPDBody x)
  div : P[x.div]? = some srDivNatBody
  pow : P[x.pow]? = some paPow2Body
  log : P[x.log]? = some srLog2Body
  toffp : P[x.toff.p]? = some (sr2lake3FillBody x.toff.q)
  toffq : P[x.toff.q]? = some (sr2lake3XBody x.div x.pow x.log (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaToffE))
  ltp : P[x.lt.p]? = some (sr2lake3FillBody x.lt.q)
  ltq : P[x.lt.q]? = some (sr2lake3XBody x.div x.pow x.log (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaLtE))
  crtp : P[x.crt.p]? = some (sr2lake3FillBody x.crt.q)
  crtq : P[x.crt.q]? = some (sr2lake3XBody x.div x.pow x.log (sr2lake3Pre 0 0 sr2lkrtaK (sr2lkrtaTupE 31 2 2 2 sr2lkrtaCRE)))
  cjtp : P[x.cjt.p]? = some (sr2lake3FillBody x.cjt.q)
  cjtq : P[x.cjt.q]? = some (sr2lake3XBody x.div x.pow x.log (sr2lake3Pre 0 0 sr2lkrtaK (sr2lkrtaTupE 31 2 2 2 sr2lkrtaCJE)))
  pvp : P[x.pv.p]? = some (sr2lake3FillBody x.pv.q)
  pvq : P[x.pv.q]? = some (sr2lake3XBody x.div x.pow x.log (sr2lake3Pre 0 0 sr2lkrtaK (sr2lkrtaPfxE 17 (sr2lkrtaInc1E 15))))
  pjp : P[x.pj.p]? = some (sr2lake3FillBody x.pj.q)
  pjq : P[x.pj.q]? = some (sr2lake3XBody x.div x.pow x.log (sr2lake3Pre 0 0 sr2lkrtaK (sr2lkrtaPfxE 18 (sr2lkrtaInc1E 16))))
  psp : P[x.ps.p]? = some (sr2lake3FillBody x.ps.q)
  psq : P[x.ps.q]? = some (sr2lake3XBody x.div x.pow x.log (sr2lake3Pre 0 0 sr2lkrtaK (sr2lkrtaPfxE 19 (sr2lkrtaInc2E 15 16))))
  sigap : P[x.siga.p]? = some (sr2lake3FillBody x.siga.q)
  sigaq : P[x.siga.q]? = some (sr2lake3XBody x.div x.pow x.log (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaSigaE))
  vofap : P[x.vofa.p]? = some (sr2lake3FillBody x.vofa.q)
  vofaq : P[x.vofa.q]? = some (sr2lake3XBody x.div x.pow x.log (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaVofaE))
  inv0p : P[x.inv0.p]? = some (sr2lake3FillBody x.inv0.q)
  inv0q : P[x.inv0.q]? = some (sr2lake3XBody x.div x.pow x.log (Sr2lnkrexE.c 0))
  invp : P[x.inv.p]? = some (sr2lake3ScatBody x.inv.q)
  invq : P[x.inv.q]? = some (sr2lake3XBody x.div x.pow x.log (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaInvE))
  jofap : P[x.jofa.p]? = some (sr2lake3FillBody x.jofa.q)
  jofaq : P[x.jofa.q]? = some (sr2lake3XBody x.div x.pow x.log (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaJofaE))
  ttp : P[x.tt.p]? = some (sr2lake3FillBody x.tt.q)
  ttq : P[x.tt.q]? = some (sr2lake3XBody x.div x.pow x.log (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaTtE))
  ep : P[x.ep]? = some (sr2lkrtaEpBody x.er.p x.en.p x.e9.p)
  epat : Sr2lkrtaEpAt P x.er.p x.er.q x.en.p x.en.q x.e9.p x.e9.q x.div x.pow x.log

/-- Sum of the code depths the stage fills need (any `D ≥` this works). -/
def sr2lkrtaDDB : ℕ :=
  (3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaLtE)) +
  (3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK (sr2lkrtaTupE 31 2 2 2 sr2lkrtaCRE))) +
  (3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK (sr2lkrtaTupE 31 2 2 2 sr2lkrtaCJE))) +
  (3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK (sr2lkrtaPfxE 17 (sr2lkrtaInc1E 15)))) +
  (3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK (sr2lkrtaPfxE 18 (sr2lkrtaInc1E 16)))) +
  (3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK (sr2lkrtaPfxE 19 (sr2lkrtaInc2E 15 16))))

def sr2lkrtaDDC : ℕ :=
  (3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaSigaE)) +
  (3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaVofaE)) +
  (3 + sr2lnkrexDep (Sr2lnkrexE.c 0)) +
  (3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaInvE)) +
  (3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaJofaE)) +
  (3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaTtE))

def sr2lkrtaDDA : ℕ := 3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaToffE)

/-- The numeric bounds of a prep, all in one `B`. -/
structure Sr2lkrtaNB (lim : Limits) (g : Sr2lvgPar) (W : Sr2lkrtaW) (B : ℕ) : Prop where
  b : 2 * g.nK + g.NF + g.NO + 3 < B
  sm : W.nr < 2 ^ B ∧ W.np < 2 ^ B ∧ W.sl < 2 ^ B
  nt : 8 * W.nt < 2 ^ B
  sl : W.sl * (2 ^ (g.NF + g.NO) * (W.np + 1)) ≤ 2 ^ B * 2 ^ B
  w : ((2 ^ (2 * B + 8) + lim.space : ℕ) : ℤ) ≤ lim.word
  big : W.sft ≤ lim.space ∧ W.sot ≤ lim.space ∧ 3 ≤ lim.space
  nj : W.nj < 2 ^ B
  sg : W.nt * W.nb < 2 ^ B
  vo : sr2lake3Off (sr2lkrtaCR g W) W.nt < 2 ^ B ∧ sr2lake3Off (sr2lkrtaCJ g W) W.nt < 2 ^ B
  crj : sr2lake3Off (sr2lkrtaCRJ g W) W.nt ≤ 2 ^ B * 2 ^ B

/-- The label tables of stage B. -/
def Sr2lkrtaTabsB (μ : ℕ → ℤ) (g : Sr2lvgPar) (W : Sr2lkrtaW) : Prop :=
  (∀ τ < W.nt, ∀ f < 3, μ (W.lt + 3 * τ + f) = ((sr2lkrtaTw (sr2lvlTrip g τ)).getD f 0 : ℤ)) ∧
  (∀ τ < W.nt, μ (W.crt + τ) = (sr2lkrtaCR g W τ : ℤ)) ∧
  (∀ τ < W.nt, μ (W.cjt + τ) = (sr2lkrtaCJ g W τ : ℤ)) ∧
  (∀ i ≤ W.nt, μ (W.pv + i) = (sr2lake3Off (sr2lkrtaCR g W) i : ℤ)) ∧
  (∀ i ≤ W.nt, μ (W.pj + i) = (sr2lake3Off (sr2lkrtaCJ g W) i : ℤ)) ∧
  (∀ i ≤ W.nt, μ (W.ps + i) = (sr2lake3Off (sr2lkrtaCRJ g W) i : ℤ))

/-- The base facts move to a larger `PB`. -/
theorem Sr2lkrtaBase.mono_pb {lim : Limits} {μ : ℕ → ℤ} {g : Sr2lvgPar} {W : Sr2lkrtaW}
    {H PG PB PB' : ℕ} (hI : Sr2lkrtaBase lim μ g W H PG PB) (h : PB ≤ PB') :
    Sr2lkrtaBase lim μ g W H PG PB' := by
  refine ⟨hI.hd, hI.hw, hI.pg, hI.gv, hI.npr, hI.nt, ?_, hI.sf, hI.so, hI.ok⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hI.ad
  exact ⟨a1, a2, a3, a4, a5, a6, by omega⟩

/-- Time of PB. -/
def sr2lkrtaPBT (B nT : ℕ) : ℕ :=
  sr2lkrtaFT B (3 * nT) + 2 * sr2lkrtaFT B nT + 3 * sr2lkrtaFT B (nT + 1) + 400

set_option linter.unusedVariables false in
/-- **Stage B.** Args `[H, PB]`; the header words 24..26 are 0. -/
def sr2lkrtaS_pb_meets.stmt {lim : Limits} {P : Program} {x : Sr2lkrtaIx} {d : ℕ}
    (hx : Sr2lkrtaIxAt P x) {μ : ℕ → ℤ} {g : Sr2lvgPar} {W : Sr2lkrtaW} {H PG PB D B : ℕ}
    (hd : d + 3 < lim.depth) (hI : Sr2lkrtaBase lim μ g W H PG PB)
    (hz : W.vofa = 0 ∧ W.jofa = 0 ∧ W.siga = 0)
    (htoff : ∀ c ≤ 2 ^ g.nK * 2 ^ g.nK,
      μ (W.toff + c) = (sr2lake3Off (sr2lkrtaBf g) c : ℤ))
    (hNB : Sr2lkrtaNB lim g W B) (hD : sr2lkrtaDDB ≤ D) (hsp : PB + D ≤ lim.space) (_ :
    Meets lim P x.pb d [(H : ℤ), (PB : ℤ)] μ (sr2lkrtaPBT B W.nt) fun r μ' =>
      r = 0 ∧ Sr2lkrtaBase lim μ' g W H PG PB ∧ Sr2lkrtaTabsB μ' g W ∧
        ∀ z < PB, (z < W.lt ∨ W.ps + W.nt + 1 ≤ z) → μ' z = μ z) :
    Prop := True

/-- The base facts move to a memory that agrees on `[PG, H + 28)` only (the INV region may change). -/
theorem Sr2lkrtaBase.agree2 {lim : Limits} {μ μ' : ℕ → ℤ} {g : Sr2lvgPar} {W : Sr2lkrtaW}
    {H PG PB : ℕ} (hI : Sr2lkrtaBase lim μ g W H PG PB)
    (hag : ∀ z, PG ≤ z → z < H + 28 → μ' z = μ z) : Sr2lkrtaBase lim μ' g W H PG PB := by
  obtain ⟨h1, h2, h3⟩ := hI.pg
  refine ⟨fun s hs => ?_, hI.hw, hI.pg, hI.gv, hI.npr, hI.nt, hI.ad, fun l hl' s hs => ?_,
    fun l hl' s hs => ?_, hI.ok⟩
  · rw [hag _ (by omega) (by omega)]; exact hI.hd s hs
  · obtain ⟨a, b, c⟩ := hI.sf l hl' s hs; exact ⟨by rw [hag _ b (by omega)]; exact a, b, c⟩
  · obtain ⟨a, b, c⟩ := hI.so l hl' s hs; exact ⟨by rw [hag _ b (by omega)]; exact a, b, c⟩

/-- `W` with the header words 24..26 set (VOFA, JOFA, SIGA after TT). -/
def sr2lkrtaSetW (g : Sr2lvgPar) (W : Sr2lkrtaW) (TT : ℕ) : Sr2lkrtaW :=
  { W with
    vofa := TT + 8 * W.nt
    jofa := TT + 8 * W.nt + sr2lake3Off (sr2lkrtaCR g W) W.nt
    siga := TT + 8 * W.nt + sr2lake3Off (sr2lkrtaCR g W) W.nt + sr2lake3Off (sr2lkrtaCJ g W) W.nt }

/-- Time of PC. -/
def sr2lkrtaPCT (B nT sR sJ nb sn nj : ℕ) : ℕ :=
  sr2lkrtaFT B (nT * nb) + sr2lkrtaFT B sR + sr2lkrtaFT B sn + sr2lkrtaFT B nj +
    sr2lkrtaFT B sJ + sr2lkrtaFT B (8 * nT) + 600

set_option linter.unusedVariables false in
/-- **Stage C.** Args `[H, PB, TT]`. `W'` is `W` with the header words 24..26 set. The targets
`[TT, SIGAend)` lie above the label tables or below `PG`; `INV` is the region
`[W.inv, W.inv + SL·nP)`. -/
def sr2lkrtaS_pc_meets.stmt {lim : Limits} {P : Program} {x : Sr2lkrtaIx} {d : ℕ}
    (hx : Sr2lkrtaIxAt P x) {μ : ℕ → ℤ} {g : Sr2lvgPar} {W W' : Sr2lkrtaW} {H PG PB D B TT : ℕ}
    {numJ nP : ℕ} (π : Fin numJ → Fin nP) (sigOf : ℕ → ℕ → List ℕ)
    (hd : d + 3 < lim.depth) (hI : Sr2lkrtaBase lim μ g W H PG PB)
    (hz : W.vofa = 0 ∧ W.jofa = 0 ∧ W.siga = 0)
    (hW' : W' = sr2lkrtaSetW g W TT)
    (hT : Sr2lkrtaTabsB μ g W) (hNB : Sr2lkrtaNB lim g W B)
    (hnj : W.nj = numJ) (hnp : W.np = nP) (hsl : W.sl = sr2lvgSL numJ nP) (hnP1 : 1 ≤ nP)
    (hA : W.ps + W.nt + 1 ≤ TT ∨ W'.siga + W.nt * W.nb ≤ PG) (hAP : W'.siga + W.nt * W.nb ≤ PB)
    (hsg : ∀ l₁ < 2 ^ g.nK, ∀ l₂ < 2 ^ g.nK, ∀ r < W.nb,
      μ (W.sigt + (l₁ * 2 ^ g.nK + l₂) * W.nb + r) = ((sigOf l₁ l₂).getD r 0 : ℤ) ∧
      W.sigt + (l₁ * 2 ^ g.nK + l₂) * W.nb + r < PB ∧
      (W.sigt + (l₁ * 2 ^ g.nK + l₂) * W.nb + r < H ∨ H + 28 ≤ W.sigt + (l₁ * 2 ^ g.nK + l₂) * W.nb + r) ∧
      (W.sigt + (l₁ * 2 ^ g.nK + l₂) * W.nb + r < W'.siga ∨
        W'.siga + W.nt * W.nb ≤ W.sigt + (l₁ * 2 ^ g.nK + l₂) * W.nb + r) ∧
      ((sigOf l₁ l₂).getD r 0 : ℤ) ≤ lim.word)
    (hpool : ∀ j (hj : j < numJ), μ (W.pa + j) = ((π ⟨j, hj⟩).val : ℤ) ∧ W.pa + j < PB ∧
      (W.pa + j < H ∨ H + 28 ≤ W.pa + j) ∧
      (W.pa + j < TT ∨ W'.siga + W.nt * W.nb ≤ W.pa + j) ∧
      (W.pa + j < W.inv ∨ W.inv + W.sl * W.np ≤ W.pa + j))
    (hD : sr2lkrtaDDC ≤ D) (hsp : PB + D ≤ lim.space) (_ :
    Meets lim P x.pc d [(H : ℤ), (PB : ℤ), (TT : ℤ)] μ
      (sr2lkrtaPCT B W.nt (sr2lake3Off (sr2lkrtaCR g W) W.nt) (sr2lake3Off (sr2lkrtaCJ g W) W.nt)
        W.nb (W.sl * W.np) W.nj) fun r μ' =>
      r = 0 ∧ Sr2lkrtaBase lim μ' g W' H PG PB ∧ Sr2lkrtaTabsB μ' g W ∧
      (∀ τ < W.nt, μ' (TT + 8 * τ) = 0 ∧ μ' (TT + 8 * τ + 1) = (sr2lkrtaCR g W τ : ℤ) ∧
        μ' (TT + 8 * τ + 2) = (sr2lkrtaCJ g W τ : ℤ) ∧
        μ' (TT + 8 * τ + 3) = ((W'.vofa + sr2lake3Off (sr2lkrtaCR g W) τ : ℕ) : ℤ) ∧
        μ' (TT + 8 * τ + 4) = ((W'.jofa + sr2lake3Off (sr2lkrtaCJ g W) τ : ℕ) : ℤ) ∧
        μ' (TT + 8 * τ + 5) = ((W'.siga + W.nb * τ : ℕ) : ℤ) ∧ μ' (TT + 8 * τ + 6) = (W.nb : ℤ) ∧
        μ' (TT + 8 * τ + 7) = (sr2lake3Off (sr2lkrtaCRJ g W) τ : ℤ)) ∧
      (∀ τ < W.nt, ∀ ρ < sr2lkrtaCR g W τ, μ' (W'.vofa + sr2lake3Off (sr2lkrtaCR g W) τ + ρ) =
        (sr2lkrtaVofV g W.nr (sr2lvlTrip g) τ ρ : ℤ)) ∧
      (∀ s < W.sl, ∀ a < W.np, μ' (W.inv + (s * W.np + a)) = (sr2lake3InvM π numJ s a : ℤ)) ∧
      (∀ τ < W.nt, ∀ j < sr2lkrtaCJ g W τ, μ' (W'.jofa + sr2lake3Off (sr2lkrtaCJ g W) τ + j) =
        (sr2lkrtaJofV g π W.sl (sr2lvlTrip g) τ j : ℤ)) ∧
      (∀ τ < W.nt, ∀ r < W.nb, μ' (W'.siga + W.nb * τ + r) =
        ((sigOf (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1).getD r 0 : ℤ)) ∧
      ∀ z < PB, (z < W.inv ∨ W.inv + W.sl * W.np ≤ z) → (z < TT ∨ W'.siga + W.nt * W.nb ≤ z) →
        (z < H + 24 ∨ H + 27 ≤ z) → μ' z = μ z) :
    Prop := True

/-- Time of PD. -/
def sr2lkrtaPDT (B nE : ℕ) : ℕ := sr2lkrtaEpT nE B + 300

set_option linter.unusedVariables false in
/-- **Stage D.** Args `[H, PB, RB]`; `W` is the final header (words 24..26 set). The edge pass
reads `Sr2lkrtaEpIn` with `ER = W.ps + nT + 1`, `E9 = W.siga + nT·nb`, `sb = Off CRJ`, `cj = CJ`. -/
def sr2lkrtaS_pd_meets.stmt {lim : Limits} {P : Program} {x : Sr2lkrtaIx} {d : ℕ}
    (hx : Sr2lkrtaIxAt P x) {μ : ℕ → ℤ} {g : Sr2lvgPar} {W : Sr2lkrtaW} {H PG PB D B B9 RB nE : ℕ}
    {ed : ℕ → ℕ → ℕ} {pool : ℕ → ℕ}
    (hd : d + 3 < lim.depth) (hT : Sr2lkrtaTabsB μ g W) (hNB : Sr2lkrtaNB lim g W B)
    (hnE : μ W.edg = (nE : ℤ)) (hedg : W.edg < W.siga + W.nt * W.nb) (hH : H + 28 ≤ W.ps + W.nt + 1)
    (hI : Sr2lkrtaEpIn lim μ g H PB (W.ps + W.nt + 1) (W.siga + W.nt * W.nb) nE D W.hv W.nt
      (sr2lvlTrip g) B B9 ed pool (sr2lake3Off (sr2lkrtaCRJ g W)) (sr2lkrtaCJ g W))
    (hRB : RB + 5 ≤ H) (hRBd : RB + 5 ≤ W.siga + W.nt * W.nb ∨ W.siga + W.nt * W.nb + nE * 9 ≤ RB) (_ :
    Meets lim P x.pd d [(H : ℤ), (PB : ℤ), (RB : ℤ)] μ (sr2lkrtaPDT B nE) fun r μ' =>
      r = 0 ∧
      (∀ i < nE * 9, μ' (W.siga + W.nt * W.nb + i) = (sr2lake3E9V ed (sr2lake3Off (sr2lkrtaCRJ g W))
        (sr2lkrtaCJ g W)
        (fun q => g.rowOf (sr2lvlTrip g (ed q 4)).1 (sr2lvlTrip g (ed q 4)).2.1 (ed q 2) (ed q 3))
        (fun q => ed q 1 / W.np + W.sl * g.nmOf (sr2lvlTrip g (ed q 4)).1
          (sr2lvlTrip g (ed q 4)).2.1 (ed q 0) (pool (ed q 1))) pool W.np (i / 9) (i % 9) : ℤ)) ∧
      μ' RB = (nE : ℤ) ∧ μ' (RB + 1) = ((W.siga + W.nt * W.nb : ℕ) : ℤ) ∧
      μ' (RB + 2) = ((W.siga + W.nt * W.nb + 9 * nE : ℕ) : ℤ) ∧
      μ' (RB + 3) = (sr2lake3Off (sr2lkrtaCRJ g W) W.nt : ℤ) ∧ μ' (RB + 4) = (W.nt : ℤ) ∧
      ∀ z < W.ps + W.nt + 1, (z < W.siga + W.nt * W.nb ∨ W.siga + W.nt * W.nb + nE * 9 ≤ z) →
        (z < RB ∨ RB + 5 ≤ z) → μ' z = μ z) :
    Prop := True

/-- Time of PA. -/
def sr2lkrtaPAT (B nK numJ nP : ℕ) : ℕ :=
  sr2lake3FillT (2 ^ nK * 2 ^ nK + 1) (sr2lkrtaToffT B + 80 * 28 + 40) + srDivNatSteps numJ nP +
    (30 * nK + 30) + 1000

set_option linter.unusedVariables false in
/-- **Stage A.** The 20 prep args (`N numR numI numJ 2^w T_TAB E_OFF E_I E_D L_OFF L_VAL nP POOL
SLOTS FR PH TUP PG Wb SCR`). Reads the geometry words `PG[0..10]`; `H = SCR + 6`. The SF/SO rows
lie in `[PG, SCR)`. -/
def sr2lkrtaS_pa_meets.stmt {lim : Limits} {P : Program} {x : Sr2lkrtaIx} {d : ℕ}
    (hx : Sr2lkrtaIxAt P x) {μ : ℕ → ℤ} {g : Sr2lvgPar} {D B : ℕ}
    {N numR numI numJ tw ttab eoff ei ed loff lval nP pool slots fr ph TUP PG Wb SCR : ℕ}
    {SFT SOT SIGT nb : ℕ}
    (hd : d + 3 < lim.depth) (hOK : g.OK)
    (hg0 : μ PG = (g.nK : ℤ)) (hg1 : μ (PG + 1) = (g.NF : ℤ)) (hg2 : μ (PG + 2) = (g.FF : ℤ))
    (hg3 : μ (PG + 3) = (g.NO : ℤ)) (hg4 : μ (PG + 4) = (g.FO : ℤ))
    (hg5 : μ (PG + 5) = (SFT : ℤ)) (hg6 : μ (PG + 6) = (SOT : ℤ))
    (hg9 : μ (PG + 9) = (SIGT : ℤ)) (hg10 : μ (PG + 10) = (nb : ℤ))
    (hgb : SFT ≤ lim.space ∧ SOT ≤ lim.space ∧ SIGT ≤ lim.space ∧ nb ≤ lim.space ∧ pool ≤ lim.space)
    (hsf : ∀ l < 2 ^ g.nK, ∀ s < g.NF, μ (SFT + l * g.NF + s) = sr2lkrlMem (g.SF l) s ∧
      PG ≤ SFT + l * g.NF + s ∧ SFT + l * g.NF + s < SCR)
    (hso : ∀ l < 2 ^ g.nK, ∀ s < g.NO, μ (SOT + l * g.NO + s) = sr2lkrlMem (g.SO l) s ∧
      PG ≤ SOT + l * g.NO + s ∧ SOT + l * g.NO + s < SCR)
    (hPG : PG ≤ SCR) (hnP1 : 1 ≤ nP)
    (hB : 2 * g.nK + g.NF + g.NO + 3 < B) (hm : numR < 2 ^ B ∧ nP < 2 ^ B ∧ sr2lvgSL numJ nP < 2 ^ B)
    (hw : ((2 ^ (2 * B + 8) + lim.space : ℕ) : ℤ) ≤ lim.word)
    (hD : sr2lkrtaDDA ≤ D)
    (hsp : SCR + 42 + sr2lvgSL numJ nP * nP + 2 ^ g.nK * 2 ^ g.nK + D ≤ lim.space)
    (hTUP : TUP + 1 + 16 * g.trips.length + 1 ≤ lim.word) (hnt : 8 * g.trips.length < 2 ^ B) (_ :
    Meets lim P x.pa d [(N : ℤ), numR, numI, numJ, tw, ttab, eoff, ei, ed, loff, lval, nP, pool,
        slots, fr, ph, TUP, PG, Wb, SCR] μ (sr2lkrtaPAT B g.nK numJ nP) fun r μ' =>
      r = 0 ∧ ∃ W : Sr2lkrtaW, W.sft = SFT ∧ W.sot = SOT ∧ W.nr = numR ∧ W.np = nP ∧ W.nj = numJ ∧
        W.pa = pool ∧ W.nb = nb ∧ W.sigt = SIGT ∧ W.sl = sr2lvgSL numJ nP ∧ W.inv = SCR + 41 ∧
        W.vofa = 0 ∧ W.jofa = 0 ∧ W.siga = 0 ∧ W.edg = TUP + 1 + 16 * W.nt + 1 ∧
        W.toff = W.inv + W.sl * W.np ∧
        Sr2lkrtaBase lim μ' g W (SCR + 6) PG (W.ps + W.nt + 1) ∧
        (∀ c ≤ 2 ^ g.nK * 2 ^ g.nK, μ' (W.toff + c) = (sr2lake3Off (sr2lkrtaBf g) c : ℤ)) ∧
        μ' (SCR + 1) = ((TUP + 1 + 16 * W.nt : ℕ) : ℤ) ∧ μ' (SCR + 2) = ((W.ps + W.nt + 1 : ℕ) : ℤ) ∧
        ∀ z < W.lt, z ≠ SCR + 1 → z ≠ SCR + 2 → (z < SCR + 6 ∨ SCR + 34 ≤ z) →
          (z < W.toff ∨ W.lt ≤ z) → μ' z = μ z) :
    Prop := True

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
# Shared-rows 2.8532298: kind RAM library, the prep post from the table facts
(`ModSr2LayKindRamLibTupsAdTa`)

Prefix `sr2lkrtaT`. Pure assembly of the post `Sr2lake3sPost` of the prep from the memory facts
the stages leave.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

variable {numR numI numJ w nP : ℕ}

theorem sr2lkrtaT_off_succ_le (f : ℕ → ℕ) {τ n : ℕ} (h : τ < n) :
    sr2lake3Off f τ + f τ ≤ sr2lake3Off f n := by
  unfold sr2lake3Off
  rw [← Finset.sum_range_succ]
  exact Finset.sum_le_sum_of_subset (by intro x hx; simp at hx ⊢; omega)


theorem sr2lkrtaT_sb (g : Sr2lvgPar) (sigOf : ℕ → ℕ → List ℕ) (π : Fin numJ → Fin nP)
    (v₀ : Fin numR) (j₀ : Fin numJ) (W : Sr2lkrtaW) (hnr : W.nr = numR) (hnp : W.np = nP)
    (hsl : W.sl = sr2lvgSL numJ nP) (τ : ℕ) :
    sr2lake3Off (sr2lkrtaCRJ g W) τ = sr2lkrtSB (sr2lvlLab g sigOf π v₀ j₀) τ := by
  unfold sr2lake3Off sr2lkrtSB sr2lkrtaCRJ sr2lkrtaCR sr2lkrtaCJ
  refine Finset.sum_congr rfl fun τ' _ => ?_
  simp only [sr2lvlLab, hnr, hnp, hsl]

theorem sr2lkrtaT_cR (g : Sr2lvgPar) (sigOf : ℕ → ℕ → List ℕ) (π : Fin numJ → Fin nP)
    (v₀ : Fin numR) (j₀ : Fin numJ) (W : Sr2lkrtaW) (hnr : W.nr = numR) (τ : ℕ) :
    sr2lkrtaCR g W τ = (sr2lvlLab g sigOf π v₀ j₀).cR τ := by
  simp only [sr2lkrtaCR, sr2lvlLab, hnr]

theorem sr2lkrtaT_cJ (g : Sr2lvgPar) (sigOf : ℕ → ℕ → List ℕ) (π : Fin numJ → Fin nP)
    (v₀ : Fin numR) (j₀ : Fin numJ) (W : Sr2lkrtaW) (hnp : W.np = nP)
    (hsl : W.sl = sr2lvgSL numJ nP) (τ : ℕ) :
    sr2lkrtaCJ g W τ = (sr2lvlLab g sigOf π v₀ j₀).cJ τ := by
  simp only [sr2lkrtaCJ, sr2lvlLab, hnp, hsl]


set_option maxHeartbeats 8000000 in
/-- **The prep post** from the table facts. -/
theorem sr2lkrtaT_post {lim : Limits} {inst : SrListInst numR numI numJ w} {μ0 μ : ℕ → ℤ}
    (csr : SrListCsr inst μ0) (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP)
    (g : Sr2lvgPar) (sigOf : ℕ → ℕ → List ℕ) (v₀ : Fin numR) (j₀ : Fin numJ)
    (hv₀ : v₀.val = 0) (hj₀ : j₀.val = 0) (hOK : g.OK) {nb : ℕ}
    (hsl2 : ∀ l₁ < 2 ^ g.nK, ∀ l₂ < 2 ^ g.nK, (sigOf l₁ l₂).length = nb)
    (W : Sr2lkrtaW) (hnr : W.nr = numR) (hnp : W.np = nP) (hsl : W.sl = sr2lvgSL numJ nP)
    (hnb : W.nb = nb) (hnt : W.nt = g.trips.length)
    (lst : List (Sr2lcEdge numR numJ nP)) (hnd : lst.Nodup)
    (hset : lst.toFinset = sr2lcEdges inst π F)
    (hlab : Sr2lvtLabOK inst π F (sr2lvlLab g sigOf π v₀ j₀))
    (hcls : ∀ (x : Fin numR) (a : Fin nP), (F.cls (x, a)).val = x.val * nP + a.val)
    {TUP RB TT BND TC : ℕ} (hTT : TUP + 1 + 16 * W.nt ≤ TT)
    (hvo : W.vofa = TT + 8 * W.nt) (hjo : W.jofa = W.vofa + sr2lake3Off (sr2lkrtaCR g W) W.nt)
    (hsi : W.siga = W.jofa + sr2lake3Off (sr2lkrtaCJ g W) W.nt)
    (htt : ∀ τ < W.nt, μ (TT + 8 * τ) = 0 ∧ μ (TT + 8 * τ + 1) = (sr2lkrtaCR g W τ : ℤ) ∧
        μ (TT + 8 * τ + 2) = (sr2lkrtaCJ g W τ : ℤ) ∧
        μ (TT + 8 * τ + 3) = ((W.vofa + sr2lake3Off (sr2lkrtaCR g W) τ : ℕ) : ℤ) ∧
        μ (TT + 8 * τ + 4) = ((W.jofa + sr2lake3Off (sr2lkrtaCJ g W) τ : ℕ) : ℤ) ∧
        μ (TT + 8 * τ + 5) = ((W.siga + W.nb * τ : ℕ) : ℤ) ∧ μ (TT + 8 * τ + 6) = (W.nb : ℤ) ∧
        μ (TT + 8 * τ + 7) = (sr2lake3Off (sr2lkrtaCRJ g W) τ : ℤ))
    (hvf : ∀ τ < W.nt, ∀ ρ < sr2lkrtaCR g W τ,
      μ (W.vofa + sr2lake3Off (sr2lkrtaCR g W) τ + ρ) =
        (sr2lkrtaVofV g W.nr (sr2lvlTrip g) τ ρ : ℤ))
    (hjf : ∀ τ < W.nt, ∀ j < sr2lkrtaCJ g W τ,
      μ (W.jofa + sr2lake3Off (sr2lkrtaCJ g W) τ + j) =
        (sr2lkrtaJofV g π W.sl (sr2lvlTrip g) τ j : ℤ))
    (hsg : ∀ τ < W.nt, ∀ r < W.nb, μ (W.siga + W.nb * τ + r) =
      ((sigOf (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1).getD r 0 : ℤ))
    (hE9 : ∀ i < lst.length * 9, μ (W.siga + W.nt * W.nb + i) =
      (sr2lake3E9V (sr2lkrtaEd5 (sr2lvlLab g sigOf π v₀ j₀) lst)
        (sr2lake3Off (sr2lkrtaCRJ g W)) (sr2lkrtaCJ g W)
        (fun q => g.rowOf (sr2lvlTrip g (sr2lkrtaEd5 (sr2lvlLab g sigOf π v₀ j₀) lst q 4)).1
          (sr2lvlTrip g (sr2lkrtaEd5 (sr2lvlLab g sigOf π v₀ j₀) lst q 4)).2.1
          (sr2lkrtaEd5 (sr2lvlLab g sigOf π v₀ j₀) lst q 2)
          (sr2lkrtaEd5 (sr2lvlLab g sigOf π v₀ j₀) lst q 3))
        (fun q => sr2lkrtaEd5 (sr2lvlLab g sigOf π v₀ j₀) lst q 1 / W.np + W.sl *
          g.nmOf (sr2lvlTrip g (sr2lkrtaEd5 (sr2lvlLab g sigOf π v₀ j₀) lst q 4)).1
            (sr2lvlTrip g (sr2lkrtaEd5 (sr2lvlLab g sigOf π v₀ j₀) lst q 4)).2.1
            (sr2lkrtaEd5 (sr2lvlLab g sigOf π v₀ j₀) lst q 0)
            (sr2lkrtaPool π (sr2lkrtaEd5 (sr2lvlLab g sigOf π v₀ j₀) lst q 1)))
        (sr2lkrtaPool π) W.np (i / 9) (i % 9) : ℤ))
    (hRB : μ RB = (lst.length : ℤ) ∧ μ (RB + 1) = ((W.siga + W.nt * W.nb : ℕ) : ℤ) ∧
      μ (RB + 2) = ((W.siga + W.nt * W.nb + 9 * lst.length : ℕ) : ℤ) ∧
      μ (RB + 3) = (sr2lake3Off (sr2lkrtaCRJ g W) W.nt : ℤ) ∧ μ (RB + 4) = (W.nt : ℤ) ∧
      μ (RB + 5) = (TT : ℤ))
    (hEw : ∀ q < lst.length, ∀ f < 9,
      (sr2lkrtEd π F (sr2lvlLab g sigOf π v₀ j₀) lst q f : ℤ) ≤ lim.word)
    (hTE : sr2lkrtTEnd csr (sr2lvlLab g sigOf π v₀ j₀) lst
      (W.siga + W.nt * W.nb + 9 * lst.length) ≤ BND)
    (hTEs : sr2lkrtTEnd csr (sr2lvlLab g sigOf π v₀ j₀) lst
      (W.siga + W.nt * W.nb + 9 * lst.length) ≤ lim.space)
    (hTC : sr2lkrtCoreT csr (sr2lvlLab g sigOf π v₀ j₀) lst ≤ TC)
    (hfr : ∀ a < TUP, μ a = μ0 a) :
    Sr2lake3sPost lim csr π F (sr2lvlLab g sigOf π v₀ j₀) μ TUP RB BND TC := by
  have hlabnT : (sr2lvlLab g sigOf π v₀ j₀).nT = W.nt := by rw [hnt]; rfl
  have hCR := sr2lkrtaT_cR g sigOf π v₀ j₀ W hnr
  have hCJ := sr2lkrtaT_cJ g sigOf π v₀ j₀ W hnp hsl
  have hSB := sr2lkrtaT_sb g sigOf π v₀ j₀ W hnr hnp hsl
  have hlt : ∀ x ∈ lst, (sr2lvlLab g sigOf π v₀ j₀).etup x < (sr2lvlLab g sigOf π v₀ j₀).nT :=
    fun x hx => (hlab x (by rw [← hset]; simpa using hx)).1
  have hcrf : sr2lkrtaCR g W = (sr2lvlLab g sigOf π v₀ j₀).cR := funext hCR
  have hcjf : sr2lkrtaCJ g W = (sr2lvlLab g sigOf π v₀ j₀).cJ := funext hCJ
  have hsbf : sr2lake3Off (sr2lkrtaCRJ g W) = sr2lkrtSB (sr2lvlLab g sigOf π v₀ j₀) := funext hSB
  have hE9' : ∀ q < lst.length, ∀ f < 9, μ (W.siga + W.nt * W.nb + 9 * q + f) =
      (sr2lkrtEd π F (sr2lvlLab g sigOf π v₀ j₀) lst q f : ℤ) := by
    intro q hq f hf
    have hi : 9 * q + f < lst.length * 9 := by omega
    have h1 := hE9 (9 * q + f) hi
    have e1 : (9 * q + f) / 9 = q := by omega
    have e2 : (9 * q + f) % 9 = f := by omega
    rw [e1, e2, hsbf, hcjf, hnp, hsl] at h1
    have h2 := sr2lkrta_e9V_eq g sigOf π v₀ j₀ F hcls lst hlt hq hf
    rw [show W.siga + W.nt * W.nb + 9 * q + f = W.siga + W.nt * W.nb + (9 * q + f) by ring, h1]
    exact_mod_cast h2
  have hoff : ∀ τ < W.nt, sr2lake3Off (sr2lkrtaCR g W) τ + sr2lkrtaCR g W τ ≤
      sr2lake3Off (sr2lkrtaCR g W) W.nt := fun τ h => sr2lkrtaT_off_succ_le _ h
  have hoffJ : ∀ τ < W.nt, sr2lake3Off (sr2lkrtaCJ g W) τ + sr2lkrtaCJ g W τ ≤
      sr2lake3Off (sr2lkrtaCJ g W) W.nt := fun τ h => sr2lkrtaT_off_succ_le _ h
  have hcbd : ∀ τ < W.nt, (sr2lvlTrip g τ).1 < 2 ^ g.nK ∧ (sr2lvlTrip g τ).2.1 < 2 ^ g.nK :=
    fun τ h => by
      have := sr2lkrta_trip_bd g hOK (τ := τ) (by rw [← hnt]; exact h)
      exact ⟨this.1, this.2.1⟩
  have hsiglen : ∀ τ < W.nt, ((sr2lvlLab g sigOf π v₀ j₀).sig τ).length = nb := fun τ h =>
    hsl2 _ (hcbd τ h).1 _ (hcbd τ h).2
  have hE9le : W.siga + W.nt * W.nb ≤ W.siga + W.nt * W.nb + 9 * lst.length := by omega
  refine ⟨lst, W.siga + W.nt * W.nb, W.siga + W.nt * W.nb + 9 * lst.length, TT,
    fun τ => W.vofa + sr2lake3Off (sr2lkrtaCR g W) τ,
    fun τ => W.jofa + sr2lake3Off (sr2lkrtaCJ g W) τ, fun τ => W.siga + W.nb * τ,
    ⟨hnd, hset, ⟨?_, by omega⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, hTE, hTEs, hTC, hfr⟩
  · rw [hlabnT]
    have : 0 ≤ sr2lake3Off (sr2lkrtaCR g W) W.nt := Nat.zero_le _
    have : 0 ≤ sr2lake3Off (sr2lkrtaCJ g W) W.nt := Nat.zero_le _
    omega
  · intro q hq f hf
    exact ⟨hE9' q hq f hf, hEw q hq f hf⟩
  · rw [hlabnT]; omega
  · rw [hlabnT]; omega
  · intro τ hτ
    rw [hlabnT] at hτ
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := htt τ hτ
    refine ⟨a0, ?_, ?_, a3, a4, a5, ?_, ?_⟩
    · rw [← hCR]; exact a1
    · rw [← hCJ]; exact a2
    · rw [hsiglen τ hτ, ← hnb]; exact a6
    · rw [← hSB]; exact a7
  · intro τ hτ
    rw [hlabnT] at hτ
    refine ⟨by omega, ?_, fun ρ hρ => ?_⟩
    · rw [← hCR]; have := hoff τ hτ; omega
    · have := hvf τ hτ ρ (by rw [hCR]; exact hρ)
      have e := sr2lkrta_vOf_eq g sigOf π v₀ j₀ hv₀ τ ρ
      rw [this, hnr]; exact_mod_cast e.symm
  · intro τ hτ
    rw [hlabnT] at hτ
    refine ⟨by omega, ?_, fun j hj => ?_⟩
    · rw [← hCJ]; have := hoffJ τ hτ; omega
    · have := hjf τ hτ j (by rw [hCJ]; exact hj)
      have e := sr2lkrta_jOf_eq g sigOf π v₀ j₀ hj₀ τ j
      rw [this, hsl]; exact_mod_cast e.symm
  · intro τ hτ
    rw [hlabnT] at hτ
    have hl := hsiglen τ hτ
    refine ⟨by omega, ?_, fun q hq => ?_⟩
    · rw [hl]
      have : W.nb * τ + nb ≤ W.nt * W.nb := by
        rw [← hnb, Nat.mul_comm W.nt]; nlinarith
      omega
    · have := hsg τ hτ q (by rw [hnb, ← hl]; exact hq)
      rw [this]
      have hq' : q < (sigOf (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1).length := hq
      simp [sr2lvlLab, List.getElem?_eq_getElem hq']
  · refine fun s hs => ?_
    interval_cases s
    · simpa using hRB.1
    · simpa using hRB.2.1
    · simpa using hRB.2.2.1
    · rw [hsbf] at hRB; simpa [hlabnT] using hRB.2.2.2.1
    · simpa [hlabnT] using hRB.2.2.2.2.1
    · simpa using hRB.2.2.2.2.2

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
# Shared-rows 2.8532298: kind RAM library, the prep context and the PA stage (`ModSr2LayKindRamLibTupsAdTc`)

Prefix `sr2lkrtaTc`. `Sr2lkrtaTcC` bundles the adapter-contract hypotheses of `sr2lkrta_prep_meets`
(everything but the time/closed-form monotone hypotheses), so the stage wrappers stay short.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The wEdges writer (`sr2lkreaBody`) and all its procedures are present. -/
def Sr2lkrtaEaAt (P : Program) (p : ℕ) : Prop :=
  ∃ iPG iPow iTop iPairs iRow iStep iCnt iPair iEnt iCopy iAll iDRow iDon iBits iLow iDL iRecv
      iPass : ℕ,
    P[p]? = some (sr2lkreaBody iPG) ∧
    P[iPG]? = some (sr2lkrePGBody iPow iTop) ∧ P[iPow]? = some sr2lkrePowBody ∧
    P[iTop]? = some (sr2lkreTopBody iPairs iAll iCopy) ∧
    P[iPairs]? = some (sr2lkrePairsBody iRow) ∧
    P[iRow]? = some (sr2lkreRowBody iStep) ∧
    P[iStep]? = some (sr2lkreStepBody iCnt iPair) ∧
    P[iCnt]? = some sr2lkreCntBody ∧ P[iPair]? = some (sr2lkrePairBody iEnt) ∧
    P[iEnt]? = some (sr2lkreEntBody iCopy) ∧ P[iCopy]? = some sr2lkreCopyBody ∧
    P[iAll]? = some (sr2lkreDAllBody iDRow) ∧ P[iDRow]? = some (sr2lkreDRowBody iDon) ∧
    P[iDon]? = some (sr2lkreDonBody iBits iLow iDL) ∧ P[iBits]? = some sr2lkreBitsBody ∧
    P[iLow]? = some sr2lkreLowBody ∧ P[iDL]? = some (sr2lkreDLoopBody iRecv) ∧
    P[iRecv]? = some (sr2lkreRecvBody iPass) ∧ P[iPass]? = some sr2lkrePassBody


variable {numR numI numJ w nP : ℕ}

/-- The adapter contract (all hypotheses of the prep that do not mention the times). -/
structure Sr2lkrtaTcC (lim : Limits) {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP)
    (g : Sr2lvgPar) (sigOf : ℕ → ℕ → List ℕ)
    (nb Wb POOL TUP PG PGE SCR SFT SOT RFT ROT SIGT B B9 D nEm BND : ℕ) : Prop where
  hR : 0 < numR
  hJ : 0 < numJ
  hsw : (lim.space : ℤ) ≤ lim.word
  hb : ∀ a, sr2stIn csr a → a < TUP
  hlr : Sr2lkrtLR csr
  hTUPs : TUP + 2 ^ (w + 1) ≤ lim.space
  hpool : ∀ j : Fin numJ, μ (POOL + j.val) = ((π j).val : ℤ)
  hPT : POOL + numJ ≤ TUP
  hcls : ∀ (x : Fin numR) (a : Fin nP), (F.cls (x, a)).val = x.val * nP + a.val
  hF : (sr2lkrlEdgeList inst π g).toFinset = sr2lcEdges inst π F
  hlab : Sr2lvtLabOK inst π F (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩)
  hPL : Sr2lkrlParLoc μ PG PGE g sigOf nb
  h5 : μ (PG + 5) = SFT
  h6 : μ (PG + 6) = SOT
  h7 : μ (PG + 7) = RFT
  h8 : μ (PG + 8) = ROT
  h9 : μ (PG + 9) = SIGT
  h11 : PG + 11 ≤ PGE
  hTB : SFT + 2 ^ g.nK * g.NF ≤ PGE ∧ SOT + 2 ^ g.nK * g.NO ≤ PGE ∧
      RFT + 2 ^ g.nK * g.NF ≤ PGE ∧ ROT + 2 ^ g.nK * g.NO ≤ PGE ∧
      SIGT + 2 ^ g.nK * 2 ^ g.nK * nb ≤ PGE
  hPGS : PG ≤ SFT ∧ PG ≤ SOT ∧ PG ≤ SIGT
  hPGE : PGE ≤ SCR
  hok : g.OK
  hwb : g.nK + g.NF + g.NO ≤ Wb
  hEB : sr2lkreEB inst π g nb (TUP + 1 + 16 * g.trips.length + 1) ≤ PG
  hEL : (sr2lkrlEdgeList inst π g).length ≤ nEm
  hNBf : ∀ W : Sr2lkrtaW, W.nr = numR → W.np = nP → W.sl = sr2lvgSL numJ nP → W.nb = nb →
      W.nt = g.trips.length → W.sft = SFT → W.sot = SOT → W.nj = numJ → Sr2lkrtaNB lim g W B
  hB9 : numR ≤ B9 ∧ numJ ≤ B9 ∧ nP ≤ B9 ∧ g.trips.length ≤ B9 ∧ numR * nP ≤ B9
  hw9 : ((lim.space + 16 * (B9 + nEm * 9 + 20) : ℕ) : ℤ) ≤ lim.word
  hSBs : sr2lake3Off (fun τ => g.nRowP numR (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1 *
      (sr2lvgSL numJ nP * g.nNmP nP (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1)) g.trips.length ≤
        lim.space
  hD : sr2lkrtaDDA ≤ D ∧ sr2lkrtaDDB ≤ D ∧ sr2lkrtaDDC ≤ D ∧
      3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaErB) ≤ D ∧
      3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaEnB) ≤ D ∧
      3 + sr2lnkrexDep sr2lake3E9E ≤ D
  hsp : SCR + 64 + sr2lvgSL numJ nP * nP + 2 ^ g.nK * 2 ^ g.nK + 8 * g.trips.length +
      2 * nEm + sr2lkreCellsW g nb Wb + D ≤ lim.space
  hBNDPG : BND ≤ PG
  hsigw : ∀ l₁ < 2 ^ g.nK, ∀ l₂ < 2 ^ g.nK, ∀ r < nb, ((sigOf l₁ l₂).getD r 0 : ℤ) ≤ lim.word
  hnR : numR ≤ 2 ^ Wb
  hnP : nP ≤ 2 ^ Wb
  hword : (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) + (lim.space : ℤ) ≤ lim.word

/-- A dummy header carrying the fields `Sr2lkrtaNB` reads. -/
def sr2lkrtaTcW0 (g : Sr2lvgPar) (numR nP numJ nb SFT SOT : ℕ) : Sr2lkrtaW :=
  { sft := SFT, sot := SOT, nf := 0, no := 0, nk := 0, ff := 0, fo := 0, nr := numR, np := nP,
    sl := sr2lvgSL numJ nP, inv := 0, lt := 0, toff := 0, npr := 0, nt := g.trips.length,
    crt := 0, cjt := 0, pv := 0, pj := 0, ps := 0, edg := 0, pa := 0, nb := nb, sigt := 0,
    vofa := 0, jofa := 0, siga := 0, nj := numJ }

section
variable {lim : Limits} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  {csr : SrListCsr inst μ} {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP}
  {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ}
  {nb Wb POOL TUP PG PGE SCR SFT SOT RFT ROT SIGT B B9 D nEm BND : ℕ}

theorem Sr2lkrtaTcC.nb0 (C : Sr2lkrtaTcC lim csr π F g sigOf nb Wb POOL TUP PG PGE SCR SFT SOT RFT ROT
    SIGT B B9 D nEm BND) :
    Sr2lkrtaNB lim g (sr2lkrtaTcW0 g numR nP numJ nb SFT SOT) B :=
  C.hNBf _ rfl rfl rfl rfl rfl rfl rfl rfl

theorem Sr2lkrtaTcC.nP1 (C : Sr2lkrtaTcC lim csr π F g sigOf nb Wb POOL TUP PG PGE SCR SFT SOT RFT ROT
    SIGT B B9 D nEm BND) : 1 ≤ nP :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (π ⟨0, C.hJ⟩).isLt

end

/-- What PA leaves: the header `W` and the base facts. -/
def Sr2lkrtaTcPA (lim : Limits) (μ μ' : ℕ → ℤ) (g : Sr2lvgPar)
    (numR nP numJ POOL nb SFT SOT SIGT TUP PG SCR : ℕ) (W : Sr2lkrtaW) : Prop :=
  W.sft = SFT ∧ W.sot = SOT ∧ W.nr = numR ∧ W.np = nP ∧ W.nj = numJ ∧
        W.pa = POOL ∧ W.nb = nb ∧ W.sigt = SIGT ∧ W.sl = sr2lvgSL numJ nP ∧ W.inv = SCR + 41 ∧
        W.vofa = 0 ∧ W.jofa = 0 ∧ W.siga = 0 ∧ W.edg = TUP + 1 + 16 * W.nt + 1 ∧
        W.toff = W.inv + W.sl * W.np ∧
        Sr2lkrtaBase lim μ' g W (SCR + 6) PG (W.ps + W.nt + 1) ∧
        (∀ c ≤ 2 ^ g.nK * 2 ^ g.nK, μ' (W.toff + c) = (sr2lake3Off (sr2lkrtaBf g) c : ℤ)) ∧
        μ' (SCR + 1) = ((TUP + 1 + 16 * W.nt : ℕ) : ℤ) ∧ μ' (SCR + 2) = ((W.ps + W.nt + 1 : ℕ) : ℤ) ∧
        ∀ z < W.lt, z ≠ SCR + 1 → z ≠ SCR + 2 → (z < SCR + 6 ∨ SCR + 34 ≤ z) →
          (z < W.toff ∨ W.lt ≤ z) → μ' z = μ z

section
variable {lim : Limits} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  {csr : SrListCsr inst μ} {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP}
  {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ}
  {nb Wb POOL TUP PG PGE SCR SFT SOT RFT ROT SIGT B B9 D nEm BND : ℕ}


/-- **The CSR emptiness test** (a copy of `sr2lkrea_in` that needs only `below` and `lrange`). -/
theorem sr2lkrtaTc_in {μ : ℕ → ℤ} (csr : SrListCsr inst μ) {BASE POOL : ℕ}
    (hbelow : ∀ a, sr2stIn csr a → a < BASE) (hlr : Sr2lkrtLR csr)
    {π : Fin numJ → Fin nP}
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
    h'' _ (hbelow _ (hin _ (by omega))), h'' _ (hbelow _ (hin _ hidx)),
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
    obtain ⟨h0, h1⟩ := hlr (csr.lOff (v'.val * numJ + j.val))
      (lt_of_lt_of_le hlt (hmono _ _ hidx le_rfl))
    obtain ⟨x, hx⟩ : ∃ x : ZMod (2 ^ w),
        (x.val : ℤ) = μ (csr.L_VAL + csr.lOff (v'.val * numJ + j.val)) := by
      refine ⟨((μ (csr.L_VAL + csr.lOff (v'.val * numJ + j.val))).toNat : ZMod (2 ^ w)), ?_⟩
      have hz : ((μ (csr.L_VAL + csr.lOff (v'.val * numJ + j.val))).toNat : ℤ) <
          ((2 ^ w : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg h0]; push_cast; exact h1
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by exact_mod_cast hz), Int.toNat_of_nonneg h0]
    exact ⟨x, (hp x).2 ⟨_, le_rfl, hlt, hx.symm⟩⟩

end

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
# Shared-rows 2.8532298: kind RAM library, the writer stage of the prep (`ModSr2LayKindRamLibTupsAdTd`)

Prefix `sr2lkrtaTd`. Frame consequences of PA and the writer wrapper `sr2lkrtaTd_ea`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

variable {numR numI numJ w nP : ℕ}

section
variable {lim : Limits} {inst : SrListInst numR numI numJ w} {μ μ1 : ℕ → ℤ}
  {csr : SrListCsr inst μ} {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP}
  {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ} {W : Sr2lkrtaW}
  {nb Wb POOL TUP PG PGE SCR SFT SOT RFT ROT SIGT B B9 D nEm BND : ℕ}

/-- The layout of PA: the scratch addresses. -/
theorem sr2lkrtaTd_lt (hpa : Sr2lkrtaTcPA lim μ μ1 g numR nP numJ POOL nb SFT SOT SIGT TUP PG SCR W) :
    SCR + 41 ≤ W.inv ∧ W.inv ≤ W.toff ∧ W.toff < W.lt ∧ W.lt + 8 * W.nt + 3 = W.ps + W.nt + 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hinv, -, -, -, -, htoff, hB, -⟩ := hpa
  obtain ⟨-, -, hpg, -, -, hnt, ⟨a1, a2, a3, a4, a5, a6, a7⟩, -, -, -⟩ := hB
  have : W.sl * W.np ≥ 0 := Nat.zero_le _
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- The end `ER` of the label tables, closed form. -/
theorem sr2lkrtaTd_er (hpa : Sr2lkrtaTcPA lim μ μ1 g numR nP numJ POOL nb SFT SOT SIGT TUP PG SCR W) :
    W.ps + W.nt + 1 = SCR + 41 + sr2lvgSL numJ nP * nP + 2 ^ g.nK * 2 ^ g.nK +
      8 * g.trips.length + 4 := by
  obtain ⟨-, -, -, hnp, -, -, -, -, hsl, hinv, -, -, -, -, htoff, hB, -⟩ := hpa
  obtain ⟨-, -, hpg, -, hnpr, hnt, ⟨a1, a2, a3, a4, a5, a6, a7⟩, -, -, -⟩ := hB
  rw [hsl, hnp] at htoff
  omega

/-- PA leaves memory below `SCR` alone. -/
theorem sr2lkrtaTd_low (hpa : Sr2lkrtaTcPA lim μ μ1 g numR nP numJ POOL nb SFT SOT SIGT TUP PG SCR W)
    {a : ℕ} (ha : a < SCR) : μ1 a = μ a := by
  obtain ⟨h1, h2, h3, h4⟩ := sr2lkrtaTd_lt hpa
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfr⟩ := hpa
  exact hfr a (by omega) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega))

/-- **The writer stage** from the contract and PA. -/
theorem sr2lkrtaTd_ea (C : Sr2lkrtaTcC lim csr π F g sigOf nb Wb POOL TUP PG PGE SCR SFT SOT RFT ROT
    SIGT B B9 D nEm BND) {P : Program} {d p : ℕ} (hea : Sr2lkrtaEaAt P p)
    (hd : d + 9 < lim.depth)
    (hpa : Sr2lkrtaTcPA lim μ μ1 g numR nP numJ POOL nb SFT SOT SIGT TUP PG SCR W) :
    Meets lim P p d [(PG : ℤ), (csr.L_OFF : ℤ), (POOL : ℤ), (numR : ℤ), (numJ : ℤ), (nP : ℤ), (Wb : ℤ),
      (W.edg : ℤ), ((TUP + 1 + 16 * W.nt : ℕ) : ℤ), ((W.ps + W.nt + 1 : ℕ) : ℤ)] μ1
      (sr2lkreaT g nb Wb numR numJ) fun res μ' => ∃ CLS END : ℕ, res = (END : ℤ) ∧
        μ' (TUP + 1 + 16 * W.nt) = (CLS : ℤ) ∧ W.edg ≤ CLS ∧ CLS ≤ END ∧
        END ≤ sr2lkreEB inst π g nb W.edg ∧
        Sr2lcEdgesLoc μ' W.edg CLS nb END inst π F (sr2lkreaEt g sigOf π)
          (sr2lkreaCl g sigOf numR numJ) ∧
        (∀ a, (a < W.edg ∨ (sr2lkreEB inst π g nb W.edg ≤ a ∧ a < W.ps + W.nt + 1) ∨
          W.ps + W.nt + 1 + sr2lkreCellsW g nb Wb ≤ a) → a ≠ TUP + 1 + 16 * W.nt → μ' a = μ1 a) := by
  obtain ⟨iPG, iPow, iTop, iPairs, iRow, iStep, iCnt, iPair, iEnt, iCopy, iAll, iDRow, iDon, iBits,
    iLow, iDL, iRecv, iPass, hp, hpg, hpow, htop, hpairs, hrow, hs, hcnt, hpair, he, hc, hall, hdrow,
    hdon, hb, hl, hdl, hr, hps⟩ := hea
  have hlow : ∀ a, a < SCR → μ1 a = μ a := fun a ha => sr2lkrtaTd_low hpa ha
  obtain ⟨h1, h2, h3, h4⟩ := sr2lkrtaTd_lt hpa
  have hnt : W.nt = g.trips.length := hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.nt
  have hedg : W.edg = TUP + 1 + 16 * g.trips.length + 1 := by
    have := hpa.2.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [hnt] at this; exact this
  have hEB := C.hEB
  have hPGE := C.hPGE
  have h11 := C.h11
  have hPT := C.hPT
  have hsp := C.hsp
  have hEBge : TUP + 1 + 16 * g.trips.length + 1 + 2 ≤ sr2lkreEB inst π g nb
      (TUP + 1 + 16 * g.trips.length + 1) := by unfold sr2lkreEB; omega
  have hk : ∀ a, PG ≤ a → a < PGE → μ1 a = μ a := fun a _ ha => hlow a (by omega)
  have hER := sr2lkrtaTd_er hpa
  have hsp' : W.ps + W.nt + 1 + sr2lkreCellsW g nb Wb ≤ lim.space := by omega
  have hLs : csr.L_OFF + numR * numJ < lim.space := by
    have := C.hb (csr.L_OFF + numR * numJ) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by omega, by omega⟩)))))
    have := C.hTUPs
    have : 0 < 2 ^ (w + 1) := by positivity
    omega
  have hmem := sr2lkrea_meets (lim := lim) (P := P) (d := d) hp hpg hpow htop hpairs hrow hs hcnt hpair
    he hc hall hdrow hdon hb hl hdl hr hps (g := g) (sigOf := sigOf) (nb := nb) (Wb := Wb) inst π F
    (fun _ => C.hF) (PG := PG) (PGE := PGE) (SFT := SFT) (SOT := SOT) (RFT := RFT) (ROT := ROT)
    (SIGT := SIGT) (LOFF := csr.L_OFF) (PA := POOL) (EDG := W.edg) (OUTC := TUP + 1 + 16 * W.nt)
    (SCR := W.ps + W.nt + 1) (μ := μ1) (C.hPL.mono hk)
    (by rw [hlow _ (by omega)]; exact C.h5) (by rw [hlow _ (by omega)]; exact C.h6)
    (by rw [hlow _ (by omega)]; exact C.h7) (by rw [hlow _ (by omega)]; exact C.h8)
    (by rw [hlow _ (by omega)]; exact C.h9) h11 C.hTB C.hok C.hwb C.hword (fun μ'' h'' => sr2lkrtaTc_in csr C.hb C.hlr C.hpool C.hPT (BASE := TUP) (fun a ha => by rw [h'' a (Or.inl (by omega)), hlow a (by omega)])) (by omega)
    (by rw [hedg]; exact hEB) (by omega) hsp' hLs (by omega) C.hnR C.hnP hd
  exact hmem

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
# Shared-rows 2.8532298: kind RAM library, the writer's edge table lies inside `[EDG, END)`
(`ModSr2LayKindRamLibTupsAdTe`)

Prefix `sr2lkrtaTe`. `sr2lkrtaTe_edges`: from `Sr2lcEdgesLoc` get the edge list at the stored memory
with `EDG + 1 + 5·|lst| ≤ END`. (Perturb the memory outside `[EDG, END)` to `-1`: every edge word
is a natural number, hence lies inside.)
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

variable {numR numI numJ w nP : ℕ}

theorem sr2lkrtaTe_edges {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP}
    {F : Sr2lcFrame numR numJ nP} {μ : ℕ → ℤ} {EDG CLS nb END : ℕ}
    {etup : Sr2lcEdge numR numJ nP → ℕ} {cls : List (ℕ × List ℕ)}
    (h : Sr2lcEdgesLoc μ EDG CLS nb END inst π F etup cls) :
    ∃ lst : List (Sr2lcEdge numR numJ nP), lst.Nodup ∧ lst.toFinset = sr2lcEdges inst π F ∧
      EDG + 1 + 5 * lst.length ≤ END ∧ μ EDG = (lst.length : ℤ) ∧
      ∀ q (hq : q < lst.length),
        μ (EDG + 1 + 5 * q) = ((lst[q]).1.val : ℤ) ∧
        μ (EDG + 1 + 5 * q + 1) = ((lst[q]).2.1.val : ℤ) ∧
        μ (EDG + 1 + 5 * q + 2) = ((lst[q]).2.2.1.val : ℤ) ∧
        μ (EDG + 1 + 5 * q + 3) = ((lst[q]).2.2.2.val : ℤ) ∧
        μ (EDG + 1 + 5 * q + 4) = (etup lst[q] : ℤ) := by
  set μ'' : ℕ → ℤ := fun a => if EDG ≤ a ∧ a < END then μ a else -1 with hμ''
  obtain ⟨lst, hnd, hset, hcnt, hcell, -⟩ := h μ'' (fun a h1 h2 => by simp [hμ'', h1, h2])
  have hin : ∀ a, 0 ≤ μ'' a → EDG ≤ a ∧ a < END := fun a ha => by
    by_contra hc
    simp [hμ'', hc] at ha
  have heq : ∀ a, 0 ≤ μ'' a → μ a = μ'' a := fun a ha => by
    simp [hμ'', hin a ha]
  have hc0 := hin EDG (by rw [hcnt]; positivity)
  refine ⟨lst, hnd, hset, ?_, by rw [heq EDG (by rw [hcnt]; positivity), hcnt], fun q hq => ?_⟩
  · rcases Nat.eq_zero_or_pos lst.length with h0 | h0
    · omega
    · have := (hin _ (by rw [(hcell (lst.length - 1) (by omega)).2.2.2.2]; positivity)).2
      omega
  · obtain ⟨c0, c1, c2, c3, c4⟩ := hcell q hq
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [heq _ (by rw [c0]; positivity), c0]
    · rw [heq _ (by rw [c1]; positivity), c1]
    · rw [heq _ (by rw [c2]; positivity), c2]
    · rw [heq _ (by rw [c3]; positivity), c3]
    · rw [heq _ (by rw [c4]; positivity), c4]

theorem sr2lkrtaTe_ed5 {μ : ℕ → ℤ} {EDG : ℕ} {lab : Sr2lvtLab numR numJ nP}
    {lst : List (Sr2lcEdge numR numJ nP)}
    (h : ∀ q (hq : q < lst.length),
        μ (EDG + 1 + 5 * q) = ((lst[q]).1.val : ℤ) ∧
        μ (EDG + 1 + 5 * q + 1) = ((lst[q]).2.1.val : ℤ) ∧
        μ (EDG + 1 + 5 * q + 2) = ((lst[q]).2.2.1.val : ℤ) ∧
        μ (EDG + 1 + 5 * q + 3) = ((lst[q]).2.2.2.val : ℤ) ∧
        μ (EDG + 1 + 5 * q + 4) = (lab.etup lst[q] : ℤ)) :
    ∀ q < lst.length, ∀ t < 5, μ (EDG + 1 + 5 * q + t) = (sr2lkrtaEd5 lab lst q t : ℤ) := by
  intro q hq t ht
  obtain ⟨c0, c1, c2, c3, c4⟩ := h q hq
  interval_cases t
  · simpa [sr2lkrtaEd5, sr2lkrtaEw5, hq] using c0
  · simpa [sr2lkrtaEd5, sr2lkrtaEw5, hq] using c1
  · simpa [sr2lkrtaEd5, sr2lkrtaEw5, hq] using c2
  · simpa [sr2lkrtaEd5, sr2lkrtaEw5, hq] using c3
  · simpa [sr2lkrtaEd5, sr2lkrtaEw5, hq] using c4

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
# Shared-rows 2.8532298: kind RAM library, the PB stage of the prep (`ModSr2LayKindRamLibTupsAdTf`)

Prefix `sr2lkrtaTf`. `sr2lkrtaTf_base`: the base facts move to the memory after the writer and the
store `SCR[5] := TT`; `sr2lkrtaTf_pb`: the PB wrapper.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

variable {numR numI numJ w nP : ℕ}

section
variable {lim : Limits} {inst : SrListInst numR numI numJ w} {μ μ1 μ2 : ℕ → ℤ}
  {csr : SrListCsr inst μ} {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP}
  {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ} {W : Sr2lkrtaW}
  {nb Wb POOL TUP PG PGE SCR SFT SOT RFT ROT SIGT B B9 D nEm BND : ℕ}

/-- The base facts move to a memory that agrees on `[ER-region]` except one address below the
header, above the SF/SO rows. -/
theorem sr2lkrtaTf_base {μ' : ℕ → ℤ} {H PB a : ℕ}
    (hI : Sr2lkrtaBase lim μ g W H PG PB)
    (hag : ∀ z, PG ≤ z → z < H + 28 → z ≠ a → μ' z = μ z) (ha : a < H)
    (hsf : W.sft + 2 ^ g.nK * g.NF ≤ a) (hso : W.sot + 2 ^ g.nK * g.NO ≤ a) :
    Sr2lkrtaBase lim μ' g W H PG PB := by
  obtain ⟨h1, h2, h3⟩ := hI.pg
  refine ⟨fun s hs => ?_, hI.hw, hI.pg, hI.gv, hI.npr, hI.nt, hI.ad, fun l hl' s hs => ?_,
    fun l hl' s hs => ?_, hI.ok⟩
  · rw [hag _ (by omega) (by omega) (by omega)]; exact hI.hd s hs
  · obtain ⟨x, b, c⟩ := hI.sf l hl' s hs
    have : l * g.NF + s < 2 ^ g.nK * g.NF := by
      have := Nat.mul_le_mul_right g.NF (show l + 1 ≤ 2 ^ g.nK from hl')
      rw [Nat.add_mul] at this; omega
    exact ⟨by rw [hag _ b (by omega) (by omega)]; exact x, b, c⟩
  · obtain ⟨x, b, c⟩ := hI.so l hl' s hs
    have : l * g.NO + s < 2 ^ g.nK * g.NO := by
      have := Nat.mul_le_mul_right g.NO (show l + 1 ≤ 2 ^ g.nK from hl')
      rw [Nat.add_mul] at this; omega
    exact ⟨by rw [hag _ b (by omega) (by omega)]; exact x, b, c⟩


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
# Shared-rows 2.8532298: kind RAM library, the PC stage of the prep (`ModSr2LayKindRamLibTupsAdTg`)

Prefix `sr2lkrtaTg`. The SIGT facts from the contract, offset conversions, the PC wrapper.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

variable {numR numI numJ w nP : ℕ}

theorem sr2lkrtaTg_idx {X l1 l2 : ℕ} (h1 : l1 < X) (h2 : l2 < X) (nb r : ℕ) (hr : r < nb) :
    (l1 * X + l2) * nb + r < X * X * nb := by
  have h : l1 * X + l2 + 1 ≤ X * X := by nlinarith
  nlinarith

section
variable {lim : Limits} {inst : SrListInst numR numI numJ w} {μ μ1 : ℕ → ℤ}
  {csr : SrListCsr inst μ} {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP}
  {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ} {W : Sr2lkrtaW}
  {nb Wb POOL TUP PG PGE SCR SFT SOT RFT ROT SIGT B B9 D nEm BND : ℕ}

/-- The SIGT cells from the contract. -/
theorem sr2lkrtaTg_sig (C : Sr2lkrtaTcC lim csr π F g sigOf nb Wb POOL TUP PG PGE SCR SFT SOT RFT ROT
    SIGT B B9 D nEm BND) :
    ∀ l₁ < 2 ^ g.nK, ∀ l₂ < 2 ^ g.nK, ∀ r < nb,
      μ (SIGT + (l₁ * 2 ^ g.nK + l₂) * nb + r) = ((sigOf l₁ l₂).getD r 0 : ℤ) ∧
      PG ≤ SIGT + (l₁ * 2 ^ g.nK + l₂) * nb + r ∧ SIGT + (l₁ * 2 ^ g.nK + l₂) * nb + r < SCR := by
  obtain ⟨SFT', SOT', RFT', ROT', SIGT', g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, hsf, hso, hsg⟩ :=
    C.hPL.at
  have e9 : SIGT = SIGT' := by have := C.h9; rw [g9] at this; exact_mod_cast this.symm
  subst e9
  intro l1 h1 l2 h2 r hr
  obtain ⟨hl, hv⟩ := hsg l1 h1 l2 h2
  have hlt := sr2lkrtaTg_idx h1 h2 nb r hr
  have := C.hTB.2.2.2.2
  have := C.hPGS.2.2
  have := C.hPGE
  refine ⟨?_, by omega, by omega⟩
  rw [hv r (by omega), List.getD_eq_getElem _ _ (by omega)]

theorem sr2lkrtaTg_offcr (hnr : W.nr = numR) (n : ℕ) :
    sr2lake3Off (sr2lkrtaCR g W) n =
      sr2lake3Off (fun τ => g.nRowP numR (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1) n := by
  have : sr2lkrtaCR g W = fun τ => g.nRowP numR (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1 := by
    funext τ; simp only [sr2lkrtaCR, hnr]
  rw [this]

theorem sr2lkrtaTg_offcj (hnp : W.np = nP) (hsl : W.sl = sr2lvgSL numJ nP) (n : ℕ) :
    sr2lake3Off (sr2lkrtaCJ g W) n =
      sr2lake3Off (fun τ => sr2lvgSL numJ nP * g.nNmP nP (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1) n := by
  have : sr2lkrtaCJ g W = fun τ => sr2lvgSL numJ nP *
      g.nNmP nP (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1 := by
    funext τ; simp only [sr2lkrtaCJ, hnp, hsl]
  rw [this]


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
# Shared-rows 2.8532298: the adapter's closed forms, geometry bounds (`ModSr2LayKindRamLibTupsAdMa`)

Prefix `sr2lkrtaM`. Bounds of the tuple count and the table sizes of a valid geometry in terms of
the width `Wb` (`nK + NF + NO ≤ Wb`), used to discharge `Sr2lkrtaNB`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2lkrtaM_trips_le (g : Sr2lvgPar) (hOK : g.OK) :
    g.trips.length ≤ 2 ^ g.nK * 2 ^ g.nK * 2 ^ (g.NF + g.NO) := by
  unfold Sr2lvgPar.trips
  rw [List.length_flatMap]
  have h1 : ∀ l₁ ∈ List.range (2 ^ g.nK),
      (fun l₁ => ((List.range (2 ^ g.nK)).flatMap fun l₂ =>
        if l₁ = l₂ then [] else (List.range (2 ^ g.sigma l₁ l₂)).map fun z => (l₁, l₂, z)).length) l₁ ≤
      2 ^ g.nK * 2 ^ (g.NF + g.NO) := by
    intro l₁ _
    dsimp only
    rw [List.length_flatMap]
    have h2 : ∀ l₂ ∈ List.range (2 ^ g.nK),
        (fun l₂ => (if l₁ = l₂ then [] else (List.range (2 ^ g.sigma l₁ l₂)).map fun z => (l₁, l₂, z)).length) l₂
        ≤ 2 ^ (g.NF + g.NO) := by
      intro l₂ _
      dsimp only
      split_ifs
      · simp
      · simp only [List.length_map, List.length_range]
        exact Nat.pow_le_pow_right (by norm_num) (sr2lkrta_sigma_le g hOK _ _)
    have := List.sum_le_card_nsmul _ _ (fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact h2 a ha)
    simpa [List.length_range, smul_eq_mul] using this
  have := List.sum_le_card_nsmul _ _ (fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact h1 a ha)
  simpa [List.length_range, smul_eq_mul, mul_assoc] using this

theorem sr2lkrtaM_card_le (S : Finset ℕ) (n : ℕ) (h : S ⊆ range n) : S.card ≤ n := by
  simpa using Finset.card_le_card h

theorem sr2lkrtaM_nRowP_le (g : Sr2lvgPar) (numR l₁ l₂ : ℕ) :
    g.nRowP numR l₁ l₂ ≤ 2 ^ (g.NF + g.NO) * (numR + 1) := by
  unfold Sr2lvgPar.nRowP
  have h1 : (g.cF l₁ l₂).card ≤ g.NF := sr2lkrtaM_card_le _ _ (Finset.sdiff_subset)
  have h2 : (g.cO l₁ l₂).card ≤ g.NO := sr2lkrtaM_card_le _ _ (Finset.sdiff_subset)
  have h3 : g.unT numR ≤ numR := Nat.div_le_self _ _
  have h4 : 2 ^ (g.cF l₁ l₂).card ≤ 2 ^ g.NF := Nat.pow_le_pow_right (by norm_num) h1
  have h5 : 2 ^ (g.cO l₁ l₂).card ≤ 2 ^ g.NO := Nat.pow_le_pow_right (by norm_num) h2
  rw [pow_add]
  calc _ ≤ 2 ^ g.NF * (2 ^ g.NO * (numR + 1)) := by gcongr
    _ = _ := by ring

theorem sr2lkrtaM_nNmP_le (g : Sr2lvgPar) (hOK : g.OK) (nP l₁ l₂ : ℕ) :
    g.nNmP nP l₁ l₂ ≤ 2 ^ (g.NF + g.NO) * (nP + 1) := by
  unfold Sr2lvgPar.nNmP
  obtain ⟨hSF, -, hSO, -⟩ := hOK l₁
  have h1 : (g.bF l₁ l₂).card ≤ g.NF :=
    sr2lkrtaM_card_le _ _ (Finset.inter_subset_left.trans hSF)
  have h2 : (g.bO l₁ l₂).card ≤ g.NO :=
    sr2lkrtaM_card_le _ _ (Finset.inter_subset_left.trans hSO)
  have h3 : g.unS nP ≤ nP := Nat.div_le_self _ _
  have h4 : 2 ^ (g.bF l₁ l₂).card ≤ 2 ^ g.NF := Nat.pow_le_pow_right (by norm_num) h1
  have h5 : 2 ^ (g.bO l₁ l₂).card ≤ 2 ^ g.NO := Nat.pow_le_pow_right (by norm_num) h2
  rw [pow_add]
  calc _ ≤ 2 ^ g.NF * (2 ^ g.NO * (nP + 1)) := by gcongr
    _ = _ := by ring

theorem sr2lkrtaM_off_le (f : ℕ → ℕ) (n M : ℕ) (h : ∀ i < n, f i ≤ M) :
    sr2lake3Off f n ≤ n * M := by
  unfold sr2lake3Off
  calc ∑ c' ∈ range n, f c' ≤ ∑ _c' ∈ range n, M := sum_le_sum fun i hi => h i (mem_range.1 hi)
    _ = n * M := by simp


theorem sr2lkrtaM_nt_mul (g : Sr2lvgPar) (hOK : g.OK) {Wb : ℕ} (hwb : g.nK + g.NF + g.NO ≤ Wb) :
    g.trips.length * 2 ^ (g.NF + g.NO) ≤ 2 ^ (2 * Wb) := by
  have h := sr2lkrtaM_trips_le g hOK
  calc g.trips.length * 2 ^ (g.NF + g.NO) ≤ 2 ^ g.nK * 2 ^ g.nK * 2 ^ (g.NF + g.NO) * 2 ^ (g.NF + g.NO) :=
        Nat.mul_le_mul_right _ h
    _ = 2 ^ (g.nK + g.nK + (g.NF + g.NO) + (g.NF + g.NO)) := by simp only [pow_add]
    _ ≤ 2 ^ (2 * Wb) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem sr2lkrtaM_nt_le (g : Sr2lvgPar) (hOK : g.OK) {Wb : ℕ} (hwb : g.nK + g.NF + g.NO ≤ Wb) :
    g.trips.length ≤ 2 ^ (2 * Wb) :=
  (Nat.le_mul_of_pos_right _ (by positivity)).trans (sr2lkrtaM_nt_mul g hOK hwb)

theorem sr2lkrtaM_sl_le {Wb numJ nP : ℕ} (hJ : numJ ≤ 2 ^ Wb) : sr2lvgSL numJ nP ≤ 2 ^ (Wb + 1) := by
  unfold sr2lvgSL
  have := Nat.div_le_self numJ nP
  have : 1 ≤ 2 ^ Wb := Nat.one_le_two_pow
  rw [pow_succ]; omega

theorem sr2lkrtaM_succ_le {Wb n : ℕ} (h : n ≤ 2 ^ Wb) : n + 1 ≤ 2 ^ (Wb + 1) := by
  have : 1 ≤ 2 ^ Wb := Nat.one_le_two_pow
  rw [pow_succ]; omega

/-- `Off cR ≤ 2^(3Wb+1)`. -/
theorem sr2lkrtaM_offcr_le (g : Sr2lvgPar) (hOK : g.OK) {Wb numR : ℕ}
    (hwb : g.nK + g.NF + g.NO ≤ Wb) (hR : numR ≤ 2 ^ Wb) :
    sr2lake3Off (fun τ => g.nRowP numR (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1) g.trips.length ≤
      2 ^ (3 * Wb + 1) := by
  refine (sr2lkrtaM_off_le _ _ _ fun i _ => sr2lkrtaM_nRowP_le g numR _ _).trans ?_
  have h1 := sr2lkrtaM_nt_mul g hOK hwb
  have h2 := sr2lkrtaM_succ_le hR
  calc g.trips.length * (2 ^ (g.NF + g.NO) * (numR + 1))
      = (g.trips.length * 2 ^ (g.NF + g.NO)) * (numR + 1) := by ring
    _ ≤ 2 ^ (2 * Wb) * 2 ^ (Wb + 1) := Nat.mul_le_mul h1 h2
    _ = 2 ^ (3 * Wb + 1) := by rw [← pow_add]; congr 1; omega

/-- `Off cJ ≤ 2^(4Wb+2)`. -/
theorem sr2lkrtaM_offcj_le (g : Sr2lvgPar) (hOK : g.OK) {Wb numJ nP : ℕ}
    (hwb : g.nK + g.NF + g.NO ≤ Wb) (hJ : numJ ≤ 2 ^ Wb) (hP : nP ≤ 2 ^ Wb) :
    sr2lake3Off (fun τ => sr2lvgSL numJ nP * g.nNmP nP (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1)
      g.trips.length ≤ 2 ^ (4 * Wb + 2) := by
  refine (sr2lkrtaM_off_le _ _ (sr2lvgSL numJ nP * (2 ^ (g.NF + g.NO) * (nP + 1)))
    fun i _ => Nat.mul_le_mul_left _ (sr2lkrtaM_nNmP_le g hOK nP _ _)).trans ?_
  have h1 := sr2lkrtaM_nt_mul g hOK hwb
  have h2 := sr2lkrtaM_succ_le hP
  have h3 := sr2lkrtaM_sl_le (nP := nP) hJ
  calc g.trips.length * (sr2lvgSL numJ nP * (2 ^ (g.NF + g.NO) * (nP + 1)))
      = (g.trips.length * 2 ^ (g.NF + g.NO)) * (sr2lvgSL numJ nP * (nP + 1)) := by ring
    _ ≤ 2 ^ (2 * Wb) * (2 ^ (Wb + 1) * 2 ^ (Wb + 1)) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul h3 h2)
    _ = 2 ^ (4 * Wb + 2) := by rw [← pow_add, ← pow_add]; congr 1; omega

/-- `Off cR·cJ ≤ 2^(6Wb+3)`. -/
theorem sr2lkrtaM_offcrj_le (g : Sr2lvgPar) (hOK : g.OK) {Wb numR numJ nP : ℕ}
    (hwb : g.nK + g.NF + g.NO ≤ Wb) (hR : numR ≤ 2 ^ Wb) (hJ : numJ ≤ 2 ^ Wb) (hP : nP ≤ 2 ^ Wb) :
    sr2lake3Off (fun τ => g.nRowP numR (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1 *
      (sr2lvgSL numJ nP * g.nNmP nP (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1)) g.trips.length ≤
      2 ^ (6 * Wb + 3) := by
  refine (sr2lkrtaM_off_le _ _ ((2 ^ (g.NF + g.NO) * (numR + 1)) *
    (sr2lvgSL numJ nP * (2 ^ (g.NF + g.NO) * (nP + 1))))
    fun i _ => Nat.mul_le_mul (sr2lkrtaM_nRowP_le g numR _ _)
      (Nat.mul_le_mul_left _ (sr2lkrtaM_nNmP_le g hOK nP _ _))).trans ?_
  have h1 := sr2lkrtaM_nt_mul g hOK hwb
  have h2 := sr2lkrtaM_succ_le hP
  have h2' := sr2lkrtaM_succ_le hR
  have h3 := sr2lkrtaM_sl_le (nP := nP) hJ
  have h4 : 2 ^ (g.NF + g.NO) ≤ 2 ^ Wb := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc g.trips.length * ((2 ^ (g.NF + g.NO) * (numR + 1)) *
        (sr2lvgSL numJ nP * (2 ^ (g.NF + g.NO) * (nP + 1))))
      = (g.trips.length * 2 ^ (g.NF + g.NO)) * (2 ^ (g.NF + g.NO) * ((numR + 1) *
          (sr2lvgSL numJ nP * (nP + 1)))) := by ring
    _ ≤ 2 ^ (2 * Wb) * (2 ^ Wb * (2 ^ (Wb + 1) * (2 ^ (Wb + 1) * 2 ^ (Wb + 1)))) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul h4 (Nat.mul_le_mul h2' (Nat.mul_le_mul h3 h2)))
    _ = 2 ^ (6 * Wb + 3) := by simp only [← pow_add]; congr 1; omega


/-- **`Sr2lkrtaNB`** for the width `B = 4Wb + nb + 12`. -/
theorem sr2lkrtaM_NB {lim : Limits} {g : Sr2lvgPar} (hOK : g.OK) {Wb nb numR numJ nP : ℕ}
    (W : Sr2lkrtaW) (hwb : g.nK + g.NF + g.NO ≤ Wb) (hR : numR ≤ 2 ^ Wb) (hJ : numJ ≤ 2 ^ Wb)
    (hP : nP ≤ 2 ^ Wb) (hnr : W.nr = numR) (hnp : W.np = nP) (hsl : W.sl = sr2lvgSL numJ nP)
    (hnbW : W.nb = nb) (hnt : W.nt = g.trips.length) (hnj : W.nj = numJ)
    (hsft : W.sft ≤ lim.space) (hsot : W.sot ≤ lim.space) (h3 : 3 ≤ lim.space)
    (hw : ((2 ^ (8 * Wb + 2 * nb + 32) : ℕ) : ℤ) + lim.space ≤ lim.word) :
    Sr2lkrtaNB lim g W (4 * Wb + nb + 12) := by
  have hlt : ∀ k, k < 4 * Wb + nb + 12 → 2 ^ k < 2 ^ (4 * Wb + nb + 12) :=
    fun k hk => Nat.pow_lt_pow_right (by norm_num) hk
  have hRl : numR < 2 ^ (4 * Wb + nb + 12) :=
    lt_of_le_of_lt hR (hlt Wb (by omega))
  have hPl : nP < 2 ^ (4 * Wb + nb + 12) := lt_of_le_of_lt hP (hlt Wb (by omega))
  have hJl : numJ < 2 ^ (4 * Wb + nb + 12) := lt_of_le_of_lt hJ (hlt Wb (by omega))
  have hSL := sr2lkrtaM_sl_le (nP := nP) hJ
  have hSLl : sr2lvgSL numJ nP < 2 ^ (4 * Wb + nb + 12) := lt_of_le_of_lt hSL (hlt _ (by omega))
  have hntl := sr2lkrtaM_nt_le g hOK hwb
  have hcr := sr2lkrtaM_offcr_le g hOK hwb hR
  have hcj := sr2lkrtaM_offcj_le g hOK hwb hJ hP
  have hcrj := sr2lkrtaM_offcrj_le g hOK hwb hR hJ hP
  have hB2 : 2 ^ (4 * Wb + nb + 12) * 2 ^ (4 * Wb + nb + 12) = 2 ^ (8 * Wb + 2 * nb + 24) := by
    rw [← pow_add]; congr 1; omega
  refine ⟨by omega, ⟨by rw [hnr]; exact hRl, by rw [hnp]; exact hPl, by rw [hsl]; exact hSLl⟩, ?_, ?_,
    ?_, ⟨hsft, hsot, h3⟩, by rw [hnj]; exact hJl, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [hnt]
    calc 8 * g.trips.length ≤ 8 * 2 ^ (2 * Wb) := by omega
      _ = 2 ^ (2 * Wb + 3) := by rw [pow_add]; ring
      _ < _ := hlt _ (by omega)
  · rw [hsl, hnp]
    have h4 : 2 ^ (g.NF + g.NO) ≤ 2 ^ Wb := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5 := sr2lkrtaM_succ_le hP
    calc sr2lvgSL numJ nP * (2 ^ (g.NF + g.NO) * (nP + 1))
        ≤ 2 ^ (Wb + 1) * (2 ^ Wb * 2 ^ (Wb + 1)) := Nat.mul_le_mul hSL (Nat.mul_le_mul h4 h5)
      _ = 2 ^ (3 * Wb + 2) := by simp only [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (8 * Wb + 2 * nb + 24) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = _ := hB2.symm
  · have : 2 * (4 * Wb + nb + 12) + 8 = 8 * Wb + 2 * nb + 32 := by ring
    rw [this]; exact_mod_cast hw
  · rw [hnt, hnbW]
    calc g.trips.length * nb ≤ 2 ^ (2 * Wb) * nb := Nat.mul_le_mul_right _ hntl
      _ < 2 ^ (2 * Wb) * 2 ^ nb := Nat.mul_lt_mul_of_pos_left (Nat.lt_two_pow_self) (by positivity)
      _ = 2 ^ (2 * Wb + nb) := by rw [pow_add]
      _ < _ := hlt _ (by omega)
  · rw [hnt, sr2lkrtaTg_offcr hnr]
    exact lt_of_le_of_lt hcr (hlt _ (by omega))
  · rw [hnt, sr2lkrtaTg_offcj hnp hsl]
    exact lt_of_le_of_lt hcj (hlt _ (by omega))
  · have e : sr2lkrtaCRJ g W = fun τ => g.nRowP numR (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1 *
        (sr2lvgSL numJ nP * g.nNmP nP (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1) := by
      funext τ; simp only [sr2lkrtaCRJ, sr2lkrtaCR, sr2lkrtaCJ, hnr, hnp, hsl]
    rw [hnt, e]
    exact hcrj.trans (by rw [hB2]; exact Nat.pow_le_pow_right (by norm_num) (by omega))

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
# Shared-rows 2.8532298: kind RAM library, the PD stage of the prep (`ModSr2LayKindRamLibTupsAdTh`)

Prefix `sr2lkrtaTh`. `sr2lkrtaTh_vb`: the slot bounds of the edge pass (`Sr2lkrtaEpIn.vb`) from
`Sr2lvtLabOK` and `hSBs`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

variable {numR numI numJ w nP : ℕ}

theorem sr2lkrtaTh_vb {lim : Limits} {inst : SrListInst numR numI numJ w}
    {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP} {g : Sr2lvgPar}
    {sigOf : ℕ → ℕ → List ℕ} (hR : 0 < numR) (hJ : 0 < numJ) {W : Sr2lkrtaW}
    (hnr : W.nr = numR) (hnp : W.np = nP) (hsl : W.sl = sr2lvgSL numJ nP)
    (hlab : Sr2lvtLabOK inst π F (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩))
    {lst : List (Sr2lcEdge numR numJ nP)} (hset : lst.toFinset = sr2lcEdges inst π F)
    (hnt : W.nt = g.trips.length)
    (hSB : sr2lake3Off (sr2lkrtaCRJ g W) W.nt ≤ lim.space) {B9 : ℕ} (hB9 : numR * nP ≤ B9) :
    ∀ q < lst.length,
      sr2lake3Off (sr2lkrtaCRJ g W) (sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst q 4) +
        g.rowOf (sr2lvlTrip g (sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst q 4)).1
          (sr2lvlTrip g (sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst q 4)).2.1
          (sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst q 2)
          (sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst q 3) *
          sr2lkrtaCJ g W (sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst q 4) +
        (sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst q 1 / W.np + W.sl *
          g.nmOf (sr2lvlTrip g (sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst q 4)).1
            (sr2lvlTrip g (sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst q 4)).2.1
            (sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst q 0)
            (sr2lkrtaPool π (sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst q 1))) ≤ lim.space ∧
      g.rowOf (sr2lvlTrip g (sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst q 4)).1
          (sr2lvlTrip g (sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst q 4)).2.1
          (sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst q 2)
          (sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst q 3) ≤ lim.space ∧
      sr2lkrtaCJ g W (sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst q 4) ≤ lim.space ∧
      sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst q 0 * W.np +
        sr2lkrtaPool π (sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst q 1) ≤ B9 ∧
      sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst q 2 * W.np +
        sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst q 3 ≤ B9 := by
  intro q hq
  generalize hL : sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩ = lab at hlab ⊢
  have hx : lst[q] ∈ sr2lcEdges inst π F := by
    rw [← hset]; exact List.mem_toFinset.2 (List.getElem_mem hq)
  obtain ⟨hT, hrow, hnm, -, -⟩ := hlab _ hx
  have e0 : ∀ t, sr2lkrtaEd5 lab lst q t = (sr2lkrtaEw5 lab lst[q]).getD t 0 := fun t => by
    simp [sr2lkrtaEd5, hq]
  have ht := sr2lkrta_trip_etup g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩ lst[q] (by rw [hL]; exact hT)
  rw [hL] at ht
  have hrow' : lab.erow lst[q] = g.rowOf (g.tag (π lst[q].2.1).val) (g.tag lst[q].2.2.2.val)
      lst[q].2.2.1.val lst[q].2.2.2.val := by rw [← hL]; rfl
  have hnm' : lab.ename lst[q] = lst[q].2.1.val / nP + sr2lvgSL numJ nP *
      g.nmOf (g.tag (π lst[q].2.1).val) (g.tag lst[q].2.2.2.val) lst[q].1.val
        (π lst[q].2.1).val := by rw [← hL]; rfl
  have hp : sr2lkrtaPool π lst[q].2.1.val = (π lst[q].2.1).val := by
    simp [sr2lkrtaPool, lst[q].2.1.isLt]
  have hcR : sr2lkrtaCR g W = lab.cR := by rw [← hL]; funext τ; simp only [sr2lkrtaCR, sr2lvlLab, hnr]
  have hcJ : sr2lkrtaCJ g W = lab.cJ := by
    rw [← hL]; funext τ; simp only [sr2lkrtaCJ, sr2lvlLab, hnp, hsl]
  have e4 : sr2lkrtaEd5 lab lst q 4 = lab.etup lst[q] := by rw [e0]; simp [sr2lkrtaEw5]
  have e3 : sr2lkrtaEd5 lab lst q 3 = lst[q].2.2.2.val := by rw [e0]; simp [sr2lkrtaEw5]
  have e2 : sr2lkrtaEd5 lab lst q 2 = lst[q].2.2.1.val := by rw [e0]; simp [sr2lkrtaEw5]
  have e1 : sr2lkrtaEd5 lab lst q 1 = lst[q].2.1.val := by rw [e0]; simp [sr2lkrtaEw5]
  have e0' : sr2lkrtaEd5 lab lst q 0 = lst[q].1.val := by rw [e0]; simp [sr2lkrtaEw5]
  rw [e4, e3, e2, e1, e0', ht, hp, hnp]
  simp only []
  -- the three quantities
  have hnT : lab.nT = g.trips.length := by rw [← hL]; rfl
  have hOff : sr2lake3Off (sr2lkrtaCRJ g W) (lab.etup lst[q]) + sr2lkrtaCRJ g W (lab.etup lst[q]) ≤
      sr2lake3Off (sr2lkrtaCRJ g W) W.nt := by
    refine sr2lkrtaT_off_succ_le _ ?_
    rw [hnt, ← hnT]; exact hT
  have hCRJ : sr2lkrtaCRJ g W (lab.etup lst[q]) = lab.cR (lab.etup lst[q]) * lab.cJ (lab.etup lst[q]) := by
    simp only [sr2lkrtaCRJ, hcR, hcJ]
  rw [hCRJ] at hOff
  have hrow2 : g.rowOf (g.tag (π lst[q].2.1).val) (g.tag lst[q].2.2.2.val) lst[q].2.2.1.val
      lst[q].2.2.2.val < lab.cR (lab.etup lst[q]) := hrow' ▸ hrow
  have hnm2 : lst[q].2.1.val / nP + sr2lvgSL numJ nP * g.nmOf (g.tag (π lst[q].2.1).val)
      (g.tag lst[q].2.2.2.val) lst[q].1.val (π lst[q].2.1).val < lab.cJ (lab.etup lst[q]) :=
    hnm' ▸ hnm
  rw [hcJ, hsl]
  have hS := hSB
  have b1 := lst[q].1.isLt
  have b2 := (π lst[q].2.1).isLt
  have b3 := lst[q].2.2.1.isLt
  have b4 := lst[q].2.2.2.isLt
  have p1 : lst[q].1.val * nP + (π lst[q].2.1).val < numR * nP := by
    have := Nat.mul_le_mul_right nP (show lst[q].1.val + 1 ≤ numR from b1)
    rw [Nat.add_mul] at this; omega
  have p2 : lst[q].2.2.1.val * nP + lst[q].2.2.2.val < numR * nP := by
    have := Nat.mul_le_mul_right nP (show lst[q].2.2.1.val + 1 ≤ numR from b3)
    rw [Nat.add_mul] at this; omega
  generalize g.rowOf (g.tag ↑(π lst[q].2.1)) (g.tag ↑lst[q].2.2.2) ↑lst[q].2.2.1 ↑lst[q].2.2.2 = A at *
  generalize lst[q].2.1.val / nP + sr2lvgSL numJ nP * g.nmOf (g.tag ↑(π lst[q].2.1)) (g.tag ↑lst[q].2.2.2) ↑lst[q].1 ↑(π lst[q].2.1) = N at *
  generalize lab.cR (lab.etup lst[q]) = R at *
  generalize lab.cJ (lab.etup lst[q]) = J at *
  generalize sr2lake3Off (sr2lkrtaCRJ g W) (lab.etup lst[q]) = O at *
  generalize sr2lake3Off (sr2lkrtaCRJ g W) W.nt = Z at *
  have hJ1 : 1 ≤ J := by omega
  have hAJ : A * J + N < R * J := by
    have := Nat.mul_le_mul_right J (show A + 1 ≤ R by omega)
    rw [Nat.add_mul] at this; omega
  have hAA : A ≤ A * J := Nat.le_mul_of_pos_right _ (by omega)
  have hRJ : R ≤ R * J := Nat.le_mul_of_pos_right _ (by omega)
  have hJJ : J ≤ R * J := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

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
# Shared-rows 2.8532298: kind RAM library, the edge-pass precondition of the prep
(`ModSr2LayKindRamLibTupsAdTi`)

Prefix `sr2lkrtaTi`. `sr2lkrtaTi_edb`: per-edge index bounds; `sr2lkrtaTi_epin`: `Sr2lkrtaEpIn` of the
edge pass from the contract, the label tables (`Sr2lkrtaTabsB`) and the edge/pool cells.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

variable {numR numI numJ w nP : ℕ}

/-- The edge words of `lst` are in range. -/
theorem sr2lkrtaTi_edb {inst : SrListInst numR numI numJ w}
    {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP} {g : Sr2lvgPar}
    {sigOf : ℕ → ℕ → List ℕ} (hR : 0 < numR) (hJ : 0 < numJ)
    (hlab : Sr2lvtLabOK inst π F (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩))
    {lst : List (Sr2lcEdge numR numJ nP)} (hset : lst.toFinset = sr2lcEdges inst π F) {q : ℕ}
    (hq : q < lst.length) :
    sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst q 0 < numR ∧
    sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst q 1 < numJ ∧
    sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst q 2 < numR ∧
    sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst q 3 < nP ∧
    sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst q 4 < g.trips.length := by
  have hx : lst[q] ∈ sr2lcEdges inst π F := by
    rw [← hset]; exact List.mem_toFinset.2 (List.getElem_mem hq)
  have hT := (hlab _ hx).1
  have e0 : ∀ t, sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst q t =
      (sr2lkrtaEw5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst[q]).getD t 0 := fun t => by
    simp [sr2lkrtaEd5, hq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e0]; simpa [sr2lkrtaEw5] using lst[q].1.isLt
  · rw [e0]; simpa [sr2lkrtaEw5] using lst[q].2.1.isLt
  · rw [e0]; simpa [sr2lkrtaEw5] using lst[q].2.2.1.isLt
  · rw [e0]; simpa [sr2lkrtaEw5] using lst[q].2.2.2.isLt
  · have : (sr2lkrtaEw5 (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩) lst[q]).getD 4 0 =
        (sr2lvlLab g sigOf π ⟨0, hR⟩ ⟨0, hJ⟩).etup lst[q] := by simp [sr2lkrtaEw5]
    rw [e0, this]; exact hT

section
variable {lim : Limits} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  {csr : SrListCsr inst μ} {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP}
  {g : Sr2lvgPar} {sigOf : ℕ → ℕ → List ℕ}
  {nb Wb POOL TUP PG PGE SCR SFT SOT RFT ROT SIGT B B9 D nEm BND : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The edge-pass precondition.** -/
theorem sr2lkrtaTi_epin (C : Sr2lkrtaTcC lim csr π F g sigOf nb Wb POOL TUP PG PGE SCR SFT SOT RFT ROT
    SIGT B B9 D nEm BND) {W : Sr2lkrtaW} {μ4 : ℕ → ℤ} {lst : List (Sr2lcEdge numR numJ nP)} {nE : ℕ}
    (hnE : nE = lst.length) (hnEm : nE ≤ nEm)
    (hnr : W.nr = numR) (hnp : W.np = nP) (hsl : W.sl = sr2lvgSL numJ nP) (hnbW : W.nb = nb)
    (hsft : W.sft = SFT) (hsot : W.sot = SOT) (hnj : W.nj = numJ) (hpaW : W.pa = POOL)
    (hinv : W.inv = SCR + 41) (htoff : W.toff = W.inv + W.sl * W.np) (hset : lst.toFinset = sr2lcEdges inst π F)
    (hI : Sr2lkrtaBase lim μ4 g W (SCR + 6) PG (W.ps + W.nt + 1 + nE + nE + 7))
    (hT : Sr2lkrtaTabsB μ4 g W)
    (hedg4 : ∀ q < lst.length, ∀ t < 5, μ4 (W.edg + 1 + 5 * q + t) =
      (sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, C.hR⟩ ⟨0, C.hJ⟩) lst q t : ℤ))
    (hpool4 : ∀ j (hj : j < numJ), μ4 (W.pa + j) = ((π ⟨j, hj⟩).val : ℤ))
    (hE9bd : W.siga + W.nt * W.nb + 9 * nE ≤ PG)
    (hedgle : W.edg + 1 + 5 * nE ≤ W.siga) (hpale : W.pa + numJ ≤ W.siga) :
    Sr2lkrtaEpIn lim μ4 g (SCR + 6) (W.ps + W.nt + 1 + nE + nE + 7) (W.ps + W.nt + 1)
      (W.siga + W.nt * W.nb) nE D W.hv W.nt (sr2lvlTrip g) B B9
      (sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, C.hR⟩ ⟨0, C.hJ⟩) lst) (sr2lkrtaPool π)
      (sr2lake3Off (sr2lkrtaCRJ g W)) (sr2lkrtaCJ g W) := by
  have hnt : W.nt = g.trips.length := hI.nt
  have hNB : Sr2lkrtaNB lim g W B := C.hNBf W hnr hnp hsl hnbW hnt hsft hsot hnj
  have hsp := C.hsp
  have hB9 := C.hB9
  have hEL : nE ≤ nEm := hnEm
  obtain ⟨ad1, ad2, ad3, ad4, ad5, ad6, ad7⟩ := hI.ad
  have hpg := hI.pg
  have hnpr := hI.npr
  rw [hsl, hnp] at htoff
  have hbd := fun q (hq : q < lst.length) => sr2lkrtaTi_edb C.hR C.hJ C.hlab hset hq
  have hSB : sr2lake3Off (sr2lkrtaCRJ g W) W.nt ≤ lim.space := by
    have : sr2lkrtaCRJ g W = fun τ => g.nRowP numR (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1 *
        (sr2lvgSL numJ nP * g.nNmP nP (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1) := by
      funext τ; simp only [sr2lkrtaCRJ, sr2lkrtaCR, sr2lkrtaCJ, hnr, hnp, hsl]
    rw [this, hnt]; exact C.hSBs
  have hvb := sr2lkrtaTh_vb (lim := lim) C.hR C.hJ hnr hnp hsl C.hlab hset hnt hSB (B9 := B9) hB9.2.2.2.2
  refine ⟨C.hok, hI.lay hT.1 (Or.inl le_rfl), fun τ hτ => ?_, hI.hw, ?_, ?_, ?_, hNB.w, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, le_rfl, C.hD.2.2.2, ?_, ?_, fun q hq => ?_⟩
  · have := sr2lkrta_trip_bd g C.hok (τ := τ) (by rw [← hnt]; exact hτ)
    have h2 : 2 ^ (g.NF + g.NO) ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by have := hNB.b; omega)
    exact lt_of_lt_of_le this.2.2 h2
  · exact ⟨hNB.sm.1, hNB.sm.2.1, hNB.sm.2.2⟩
  · exact ⟨by simpa [hsft] using hNB.big.1, by simpa [hsot] using hNB.big.2.1,
      by simp only [Sr2lkrtaW.hv_10]; omega, hNB.big.2.2⟩
  · have := hNB.b; omega
  · intro q hq t ht
    exact ⟨hedg4 q (by omega) t ht, by simp only [Sr2lkrtaW.hv_20]; omega, by
      obtain ⟨b0, b1, b2, b3, b4⟩ := hbd q (by omega)
      interval_cases t <;> omega⟩
  · intro q hq
    obtain ⟨b0, b1, b2, b3, b4⟩ := hbd q (by omega)
    have := hNB.sm
    have := hNB.nj
    have := hNB.nt
    refine ⟨by omega, by omega, by omega, by omega⟩
  · intro q hq
    obtain ⟨b0, b1, b2, b3, b4⟩ := hbd q (by omega)
    have h1 := hpool4 _ b1
    have := hNB.sm
    refine ⟨?_, by simp only [Sr2lkrtaW.hv_21]; omega, ?_⟩
    · simp only [Sr2lkrtaW.hv_21]; rw [h1]; simp [sr2lkrtaPool, b1]
    · have hlt : sr2lkrtaPool π (sr2lkrtaEd5 (sr2lvlLab g sigOf π ⟨0, C.hR⟩ ⟨0, C.hJ⟩) lst q 1) < nP := by
        simp only [sr2lkrtaPool, dif_pos b1]; exact (π _).isLt
      omega
  · intro τ hτ
    refine ⟨hT.2.2.2.2.2 τ hτ.le, ?_, ?_⟩ <;> simp only [Sr2lkrtaW.hv_19] <;> omega
  · intro τ hτ
    refine ⟨hT.2.2.1 τ hτ, ?_, ?_⟩ <;> simp only [Sr2lkrtaW.hv_16] <;> omega
  · simp only [Sr2lkrtaW.hv_8]; rw [hnp]; exact C.nP1
  · simp only [Sr2lkrtaW.hv_8]; rw [hnp]; exact hB9.2.2.1
  · omega
  · omega
  · have : ((lim.space + 16 * (B9 + nEm * 9 + 20) : ℕ) : ℤ) ≤ lim.word := C.hw9
    have h2 : nE * 9 ≤ nEm * 9 := Nat.mul_le_mul_right 9 hnEm
    have h3 : ((lim.space + 16 * (B9 + nE * 9 + 20) : ℕ) : ℤ) ≤ ((lim.space + 16 * (B9 + nEm * 9 + 20) : ℕ) : ℤ) :=
      by exact_mod_cast (by omega)
    exact h3.trans this
  · have := hvb q (by omega)
    simp only [Sr2lkrtaW.hv_8, Sr2lkrtaW.hv_9]
    exact this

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
# Shared-rows 2.8532298: the adapter's closed forms (`ModSr2LayKindRamLibTupsAdMb`)

Prefix `sr2lkrtaM`. The closed forms `TA`, `EB`, `Scr` of the tuple adapter as functions of
`(g, nb, Wb, numR, numI, numJ, nP, w, capA)` only (no addresses, no `lim.space`), and the
lemmas: monotonicity, the edge-list length and the read cap.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The number of edges is at most this. -/
def sr2lkrtaMNE (g : Sr2lvgPar) (numR numJ : ℕ) : ℕ := numR * numJ * 2 ^ g.nK

/-- The read cap actually used (the instance cap, clipped to its structural bound). -/
def sr2lkrtaMA (numI w capA : ℕ) : ℕ := min capA (numI * 2 ^ w)

/-- The donor count per edge (`≤ capB`, `≤ 2^w`). -/
def sr2lkrtaMQ (w capB : ℕ) : ℕ := min capB (2 ^ w)

def sr2lkrtaMcR (g : Sr2lvgPar) (numR : ℕ) : ℕ → ℕ :=
  fun τ => g.nRowP numR (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1

def sr2lkrtaMcJ (g : Sr2lvgPar) (numJ nP : ℕ) : ℕ → ℕ :=
  fun τ => sr2lvgSL numJ nP * g.nNmP nP (sr2lvlTrip g τ).1 (sr2lvlTrip g τ).2.1

/-- The code depth bound `D`. -/
def sr2lkrtaMD : ℕ :=
  sr2lkrtaDDA + sr2lkrtaDDB + sr2lkrtaDDC + (3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaErB)) +
    (3 + sr2lnkrexDep (sr2lake3Pre 0 0 sr2lkrtaK sr2lkrtaEnB)) + (3 + sr2lnkrexDep sr2lake3E9E)

/-- Core time bound `TC`. -/
def sr2lkrtaMTC (g : Sr2lvgPar) (numR numI numJ nP w capA capB : ℕ) : ℕ :=
  sr2lkrtaCT (sr2lkrtaMNE g numR numJ) (sr2lkrtaMNE g numR numJ * sr2lkrtaMQ w capB) nP numI
    (sr2lkrtaMA numI w capA) g.trips.length (sr2lkrtaMcR g numR) (sr2lkrtaMcJ g numJ nP)

/-- Core extent bound. -/
def sr2lkrtaMCE (g : Sr2lvgPar) (numR numI numJ nP w capA capB : ℕ) : ℕ :=
  sr2lkrtaCE (sr2lkrtaMNE g numR numJ * sr2lkrtaMQ w capB) nP numI
    (sr2lkrtaMA numI w capA) g.trips.length (sr2lkrtaMcR g numR) (sr2lkrtaMcJ g numJ nP)

/-- **The end bound** `EB` (relative to `TUP`). -/
def sr2lkrtaMEB (g : Sr2lvgPar) (nb numR numI numJ nP w capA capB : ℕ) : ℕ :=
  16 * g.trips.length + 4 + 5 * sr2lkrtaMNE g numR numJ + (1 + nb) * g.trips.length +
    8 * g.trips.length + sr2lake3Off (sr2lkrtaMcR g numR) g.trips.length +
    sr2lake3Off (sr2lkrtaMcJ g numJ nP) g.trips.length + g.trips.length * nb +
    9 * sr2lkrtaMNE g numR numJ + sr2lkrtaMCE g numR numI numJ nP w capA capB

/-- **The scratch** `Scr`. -/
def sr2lkrtaMScr (g : Sr2lvgPar) (nb Wb numR numJ nP : ℕ) : ℕ :=
  64 + sr2lvgSL numJ nP * nP + 2 ^ g.nK * 2 ^ g.nK + 8 * g.trips.length +
    2 * sr2lkrtaMNE g numR numJ + sr2lkreCellsW g nb Wb + sr2lkrtaMD

/-- Time of the prep. -/
def sr2lkrtaMTp (g : Sr2lvgPar) (nb Wb numR numJ nP : ℕ) : ℕ :=
  sr2lkrtaPAT (4 * Wb + nb + 12) g.nK numJ nP + sr2lkreaT g nb Wb numR numJ +
    sr2lkrtaPBT (4 * Wb + nb + 12) g.trips.length +
    sr2lkrtaPCT (4 * Wb + nb + 12) g.trips.length
      (sr2lake3Off (sr2lkrtaMcR g numR) g.trips.length)
      (sr2lake3Off (sr2lkrtaMcJ g numJ nP) g.trips.length) nb (sr2lvgSL numJ nP * nP) numJ +
    sr2lkrtaPDT (4 * Wb + nb + 12) (sr2lkrtaMNE g numR numJ) + 1000

/-- **The adapter time** `TA`. -/
def sr2lkrtaMTA (g : Sr2lvgPar) (nb Wb numR numI numJ nP w capA capB : ℕ) : ℕ :=
  sr2lake3sTopT 2 (sr2lkrtaMTp g nb Wb numR numJ nP) (sr2lkrtaMTC g numR numI numJ nP w capA capB) + 30

theorem sr2lkrtaM_log_mono {a b : ℕ} (h : a ≤ b) : Nat.log 2 a ≤ Nat.log 2 b :=
  Nat.log_mono_right h

theorem sr2lkrtaM_CT_mono {nE nE' m m' nP nI A A' nT : ℕ} {cR cJ : ℕ → ℕ} (h1 : nE ≤ nE')
    (h2 : m ≤ m') (h3 : A ≤ A') :
    sr2lkrtaCT nE m nP nI A nT cR cJ ≤ sr2lkrtaCT nE' m' nP nI A' nT cR cJ := by
  unfold sr2lkrtaCT
  have hl := sr2lkrtaM_log_mono (a := m) (b := m') h2
  have h4 : (m + 1) * (Nat.log 2 m + 1) ≤ (m' + 1) * (Nat.log 2 m' + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h5 : ∀ τ ∈ range nT, 6000 * sr2lkrtaU nI A (cR τ) (cJ τ) ≤ 6000 * sr2lkrtaU nI A' (cR τ) (cJ τ) := by
    intro τ _
    unfold sr2lkrtaU
    have := Nat.mul_le_mul_left (cR τ) (show cJ τ + A + 1 ≤ cJ τ + A' + 1 by omega)
    omega
  have := sum_le_sum h5
  omega

theorem sr2lkrtaM_CE_mono {m m' nP nI A A' nT : ℕ} {cR cJ : ℕ → ℕ} (h2 : m ≤ m') (h3 : A ≤ A') :
    sr2lkrtaCE m nP nI A nT cR cJ ≤ sr2lkrtaCE m' nP nI A' nT cR cJ := by
  unfold sr2lkrtaCE
  have h5 : ∀ τ ∈ range nT, 9 * sr2lkrtaU nI A (cR τ) (cJ τ) ≤ 9 * sr2lkrtaU nI A' (cR τ) (cJ τ) := by
    intro τ _
    unfold sr2lkrtaU
    have := Nat.mul_le_mul_left (cR τ) (show cJ τ + A + 1 ≤ cJ τ + A' + 1 by omega)
    omega
  have := sum_le_sum h5
  omega

/-- The sum of `9 · U` dominates `9 Σ cR cJ`. -/
theorem sr2lkrtaM_CE_ge (m nP nI A nT : ℕ) (cR cJ : ℕ → ℕ) :
    sr2lake3Off (fun τ => cR τ * cJ τ) nT ≤ sr2lkrtaCE m nP nI A nT cR cJ := by
  unfold sr2lkrtaCE sr2lake3Off
  dsimp only
  have h5 : ∀ τ ∈ range nT, cR τ * cJ τ ≤ 9 * sr2lkrtaU nI A (cR τ) (cJ τ) := by
    intro τ _
    unfold sr2lkrtaU
    have : cR τ * cJ τ ≤ cR τ * (cJ τ + A + 1) := Nat.mul_le_mul_left _ (by omega)
    nlinarith [Nat.zero_le (nI * (cJ τ + 1)), Nat.zero_le (cR τ * (cJ τ + A + 1))]
  have := sum_le_sum h5
  omega

theorem sr2lkrtaM_PDT_mono {B nE nE' : ℕ} (h : nE ≤ nE') : sr2lkrtaPDT B nE ≤ sr2lkrtaPDT B nE' := by
  unfold sr2lkrtaPDT sr2lkrtaEpT sr2lake3FillT sr2lake3E9T sr2lnkrexmLdT srLog2Steps
  have h1 : Nat.log2 (nE * 9) ≤ Nat.log2 (nE' * 9) := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right (Nat.mul_le_mul_right _ h)
  have h2 : nE * 9 ≤ nE' * 9 := Nat.mul_le_mul_right _ h
  generalize Nat.log2 (nE * 9) = a at *
  generalize Nat.log2 (nE' * 9) = b at *
  generalize Nat.log2 9 = c
  have h3 : (a + 2) * (30 * a + 700) ≤ (b + 2) * (30 * b + 700) := Nat.mul_le_mul (by omega) (by omega)
  have h4 : nE * (sr2lkrtaEPT B + 80 * 28 + 40 + 30) ≤ nE' * (sr2lkrtaEPT B + 80 * 28 + 40 + 30) :=
    Nat.mul_le_mul_right _ h
  have h5 : nE * 9 * (2 * (400 + (30 * a + 35) + (30 * c + 35) + (a + 2) * (30 * a + 700)) + 2000 + 80 * 7 + 40 + 30) ≤
    nE' * 9 * (2 * (400 + (30 * b + 35) + (30 * c + 35) + (b + 2) * (30 * b + 700)) + 2000 + 80 * 7 + 40 + 30) :=
    Nat.mul_le_mul h2 (by omega)
  omega


theorem sr2lkrtaM_recvs_le {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (g : Sr2lvgPar) (v' : Fin numR)
    (j : Fin numJ) : (sr2lkrlRecvs π g v' j).length ≤ 2 ^ g.nK := by
  unfold sr2lkrlRecvs
  exact (List.length_filterMap_le _ _).trans (by simp)

/-- **The edge list is short.** -/
theorem sr2lkrtaM_el_le {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (g : Sr2lvgPar) :
    (sr2lkrlEdgeList inst π g).length ≤ sr2lkrtaMNE g numR numJ := by
  unfold sr2lkrlEdgeList sr2lkrtaMNE
  rw [List.length_flatMap]
  have h1 : ∀ v' ∈ List.finRange numR, ((fun v' : Fin numR => ((List.finRange numJ).flatMap fun j =>
      if (inst.L v' j).Nonempty then sr2lkrlRecvs π g v' j else []).length) v') ≤ numJ * 2 ^ g.nK := by
    intro v' _
    dsimp only
    rw [List.length_flatMap]
    have h2 : ∀ j ∈ List.finRange numJ, ((fun j : Fin numJ =>
        (if (inst.L v' j).Nonempty then sr2lkrlRecvs π g v' j else []).length) j) ≤ 2 ^ g.nK := by
      intro j _
      dsimp only
      split_ifs
      · exact sr2lkrtaM_recvs_le π g v' j
      · simp
    have := List.sum_le_card_nsmul _ _ (fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact h2 a ha)
    simpa [List.length_finRange, smul_eq_mul] using this
  have := List.sum_le_card_nsmul _ _ (fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact h1 a ha)
  simpa [List.length_finRange, smul_eq_mul, mul_assoc] using this

/-- **The read cap is at most `min capA (numI 2^w)`.** -/
theorem sr2lkrtaM_cap_le {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) :
    sr2lvtCapA (Sr2lcRd.ofCsr csr) numR ≤ sr2lkrtaMA numI w inst.capA := by
  unfold sr2lvtCapA sr2lkrtaMA
  refine Finset.sup_le fun v _ => le_min ?_ ?_
  · exact csr.row_eLen_le v
  · change csr.eOff (v.val + 1) - csr.eOff v.val ≤ numI * 2 ^ w
    let rng := Finset.Ico (csr.eOff v.val) (csr.eOff (v.val + 1))
    have hcard_rng : rng.card = csr.eOff (v.val + 1) - csr.eOff v.val := Nat.card_Ico _ _
    rw [← hcard_rng]
    have := Finset.card_le_card_of_injOn (s := rng) (t := (Finset.univ : Finset (Fin numI × ZMod (2 ^ w))))
      (fun p => (csr.eI p, csr.eD p)) (fun _ _ => Finset.mem_univ _) (by
        intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_Ico.mp hp₁ with ⟨h1, h2⟩
        rcases Finset.mem_Ico.mp hp₂ with ⟨h3, h4⟩
        exact csr.he_nodup v p₁ p₂ h1 h2 h3 h4 (congrArg Prod.fst heq) (congrArg Prod.snd heq))
    simpa [Finset.card_univ, Fintype.card_prod, ZMod.card] using this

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
# Shared-rows 2.8532298: the prep meets with the closed forms (`ModSr2LayKindRamLibTupsAdMc`)

Prefix `sr2lkrtaM`. `sr2lkrtaM_prep`: `sr2lkrta_prep_meets` with all closed-form hypotheses
(`hTp hBND hTC hNBf hw9 hSBs hsigw hBNDPG hnR hnP hword`) discharged, from the adapter contract.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

variable {numR numI numJ w nP : ℕ}

theorem sr2lkrtaM_word {Wb nb : ℕ} {lim : Limits}
    (hw1 : ((2 ^ (8 * Wb + 2 * nb + 32) : ℕ) : ℤ) + lim.space ≤ lim.word) :
    (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) + (lim.space : ℤ) ≤ lim.word := by
  have h1 : 2 * Wb + 3 ≤ 2 ^ (2 * Wb + 3) := (Nat.lt_two_pow_self).le
  have h2 : (2 * Wb + 3) * 2 ^ (2 * Wb + 2) ≤ 2 ^ (8 * Wb + 2 * nb + 32) :=
    calc (2 * Wb + 3) * 2 ^ (2 * Wb + 2) ≤ 2 ^ (2 * Wb + 3) * 2 ^ (2 * Wb + 2) := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (4 * Wb + 5) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) ≤ ((2 ^ (8 * Wb + 2 * nb + 32) : ℕ) : ℤ) := by
    exact_mod_cast h2
  linarith

theorem sr2lkrtaM_w9 {Wb nb numR numJ nK : ℕ} {lim : Limits} (hR : numR ≤ 2 ^ Wb) (hJ : numJ ≤ 2 ^ Wb)
    (hK : nK ≤ Wb)
    (hw1 : ((2 ^ (8 * Wb + 2 * nb + 32) : ℕ) : ℤ) + lim.space ≤ lim.word) :
    ((lim.space + 16 * (2 ^ (2 * Wb) + numR * numJ * 2 ^ nK * 9 + 20) : ℕ) : ℤ) ≤ lim.word := by
  have h3 : numR * numJ * 2 ^ nK ≤ 2 ^ (3 * Wb) := by
    calc numR * numJ * 2 ^ nK ≤ 2 ^ Wb * 2 ^ Wb * 2 ^ Wb :=
          Nat.mul_le_mul (Nat.mul_le_mul hR hJ) (Nat.pow_le_pow_right (by norm_num) hK)
      _ = 2 ^ (3 * Wb) := by simp only [← pow_add]; congr 1; omega
  have h2 : 2 ^ (2 * Wb) ≤ 2 ^ (3 * Wb) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : 1 ≤ 2 ^ (3 * Wb) := Nat.one_le_two_pow
  have h4 : 2 ^ (3 * Wb) * 2 ^ 9 ≤ 2 ^ (8 * Wb + 2 * nb + 32) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : 16 * (2 ^ (2 * Wb) + numR * numJ * 2 ^ nK * 9 + 20) ≤ 2 ^ (8 * Wb + 2 * nb + 32) := by
    have : (2 : ℕ) ^ 9 = 512 := by norm_num
    omega
  have : ((16 * (2 ^ (2 * Wb) + numR * numJ * 2 ^ nK * 9 + 20) : ℕ) : ℤ) ≤
      ((2 ^ (8 * Wb + 2 * nb + 32) : ℕ) : ℤ) := by exact_mod_cast h5
  push_cast at this hw1 ⊢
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
# Shared-rows 2.8532298: the tuple adapter meets (`ModSr2LayKindRamLibTupsAdMd`)

Prefix `sr2lkrtaM`. `Sr2lkrtaMSpec`: the adapter statement (the shape of `Sr2lvkptuSpec`, with two
added hypotheses `hPGS` (`PG ≤ SFT, SOT, SIGT`) and `hsigw` (the stored crossing counts are words)).
`sr2lkrta_meets`: the adapter `sr2lkrtaBody` meets it, with the closed forms `sr2lkrtaMTA/MEB/MScr`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- **The statement of the tuple adapter.** -/
def Sr2lkrtaMSpec (lim : Limits) (Q : Program) (iA d : ℕ)
    (TA EB Scr : Sr2lvgPar → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : Sr2lvgPar) (sigOf : ℕ → ℕ → List ℕ) (nb Wb : ℕ) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (ξ : ℕ → ZMod (2 ^ w))
    (N POOL SLOTS PH TUP PG PGE SCR SFT SOT RFT ROT SIGT : ℕ),
    (∀ a, sr2stIn csr a → a < TUP) →
    (∀ p < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < 2 ^ w) →
    TUP + 2 ^ (w + 1) ≤ lim.space →
    (∀ j : Fin numJ, μ (POOL + j.val) = ((π j).val : ℤ)) → POOL + numJ ≤ TUP →
    Sr2lcPhasesAt μ PH F.nCls ξ → PH + F.nCls ≤ TUP →
    (∀ (x : Fin numR) (a : Fin nP), (F.cls (x, a)).val = x.val * nP + a.val) →
    (0 < numR ∧ 0 < numJ → (sr2lkrlEdgeList inst π g).toFinset = sr2lcEdges inst π F) →
    (∀ h : 0 < numR ∧ 0 < numJ,
      Sr2lvtLabOK inst π F (sr2lvlLab g sigOf π ⟨0, h.1⟩ ⟨0, h.2⟩) ∧
        Sr2lvtRpOK inst π F (sr2lvlLab g sigOf π ⟨0, h.1⟩ ⟨0, h.2⟩)) →
    Sr2lkrlParLoc μ PG PGE g sigOf nb →
    μ (PG + 5) = SFT → μ (PG + 6) = SOT → μ (PG + 7) = RFT → μ (PG + 8) = ROT →
    μ (PG + 9) = SIGT → PG + 11 ≤ PGE →
    (SFT + 2 ^ g.nK * g.NF ≤ PGE ∧ SOT + 2 ^ g.nK * g.NO ≤ PGE ∧
      RFT + 2 ^ g.nK * g.NF ≤ PGE ∧ ROT + 2 ^ g.nK * g.NO ≤ PGE ∧
      SIGT + 2 ^ g.nK * 2 ^ g.nK * nb ≤ PGE) →
    (PG ≤ SFT ∧ PG ≤ SOT ∧ PG ≤ SIGT) →
    g.OK → g.nK + g.NF + g.NO ≤ Wb → numR ≤ 2 ^ Wb → numJ ≤ 2 ^ Wb → nP ≤ 2 ^ Wb →
    TUP + EB g nb Wb numR numI numJ nP w inst.capA inst.capB ≤ PG → PGE ≤ SCR →
    SCR + Scr g nb Wb numR numI numJ nP w inst.capA inst.capB ≤ lim.space →
    ((2 ^ (8 * Wb + 2 * nb + 32) : ℕ) : ℤ) + lim.space ≤ lim.word →
    (∀ l₁ < 2 ^ g.nK, ∀ l₂ < 2 ^ g.nK, ∀ r < nb, ((sigOf l₁ l₂).getD r 0 : ℤ) ≤ lim.word) →
    ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word → ((numR + numJ + numI + 2 ^ w : ℕ) : ℤ) ≤ lim.word →
    d + 12 < lim.depth →
    Meets lim Q iA d (sr2lcArgs csr N nP POOL SLOTS ++
        [(PH : ℤ), (TUP : ℤ), (PG : ℤ), (Wb : ℤ), (SCR : ℤ)]) μ
      (TA g nb Wb numR numI numJ nP w inst.capA inst.capB)
      (fun res μ' => ∃ TEND : ℕ, res = (TEND : ℤ) ∧ TUP ≤ TEND ∧
        TEND ≤ TUP + EB g nb Wb numR numI numJ nP w inst.capA inst.capB ∧
        Sr2TupMemLoc μ' TUP TEND
          (if h : 0 < numR ∧ 0 < numJ then
            sr2lvtTups inst π F (Sr2lcRd.ofCsr csr) ξ (sr2lvlLab g sigOf π ⟨0, h.1⟩ ⟨0, h.2⟩)
          else []) ∧
        ∀ a < TUP, μ' a = μ a)


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: the tuple adapter, relocatable code (`ModSr2LayKindRamLibTupsAdMe`)

Prefix `sr2lkrtaM`. `sr2lkrtaMCode b` is the list of the 77 procedures of the adapter (the adapter
body at `b`, the top at `b+1`, ...); `sr2lkrta_reloc` is `sr2lkrta_meets` for every program that
holds this list at `b`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Procedure numbers of the prep, relative to `b`. -/
def sr2lkrtaMIx (b : ℕ) : Sr2lkrtaIx where
  pa := b + 18
  pb := b + 19
  pc := b + 20
  pd := b + 21
  ep := b + 22
  div := b + 23
  pow := b + 24
  log := b + 25
  ea := b + 26
  toff := ⟨b + 27, b + 28⟩
  lt := ⟨b + 29, b + 30⟩
  crt := ⟨b + 31, b + 32⟩
  cjt := ⟨b + 33, b + 34⟩
  pv := ⟨b + 35, b + 36⟩
  pj := ⟨b + 37, b + 38⟩
  ps := ⟨b + 39, b + 40⟩
  siga := ⟨b + 41, b + 42⟩
  vofa := ⟨b + 43, b + 44⟩
  inv0 := ⟨b + 45, b + 46⟩
  inv := ⟨b + 47, b + 48⟩
  jofa := ⟨b + 49, b + 50⟩
  tt := ⟨b + 51, b + 52⟩
  er := ⟨b + 53, b + 54⟩
  en := ⟨b + 55, b + 56⟩
  e9 := ⟨b + 57, b + 58⟩

/-- Procedure numbers of the top. -/
def sr2lkrtaMXt (b : ℕ) : Sr2lake3sTopIx where
  prep := b + 17
  sel := b + 2
  pcore := b + 3
  core :=
    { recs := b + 4, edge := b + 5, sort := b + 6, gp := b + 7, tl := b + 8, tp := b + 9,
      q := { tcp := b + 12, gat := b + 13, psd := b + 11, op := b + 14, sp := b + 15,
             fill := b + 10, sh := b + 16 } }

/-- **The code** (77 procedures; entry `b`). -/
def sr2lkrtaMCode (b : ℕ) : List Stmt :=
  let Pre := sr2lake3Pre 0 0 sr2lkrtaK
  let X := fun E => sr2lake3XBody (b + 23) (b + 24) (b + 25) E
  [ sr2lkrtaBody (b + 1), sr2lake3sTopBody (sr2lkrtaMXt b) 2 0, sr2lkrcSelBody,
    sr2lkrtCoreBody (sr2lkrtaMXt b).core, sr2lkrtRecsBody (b + 5), sr2lkrtEdgeBody,
    APSPResearch.Frontier.h2q3sSortBody, sr2lkrtGpBody, sr2lkrtTlBody (b + 9),
    sr2lkrtTpBody (sr2lkrtaMXt b).core.q, sr2lkrtFillBody, sr2lkrtPsdBody,
    sr2lkrtTcpBody (b + 13), sr2lkrtGatherBody, sr2lkrtOpBody (b + 10), sr2lkrtSpBody,
    sr2lkrtShiftBody, sr2lkrtaPrepBody (sr2lkrtaMIx b), sr2lkrtaPABody (sr2lkrtaMIx b),
    sr2lkrtaPBBody (sr2lkrtaMIx b), sr2lkrtaPCBody (sr2lkrtaMIx b), sr2lkrtaPDBody (sr2lkrtaMIx b),
    sr2lkrtaEpBody (b + 53) (b + 55) (b + 57), srDivNatBody, paPow2Body, srLog2Body,
    sr2lkreaBody (b + 59),
    sr2lake3FillBody (b + 28), X (Pre sr2lkrtaToffE),
    sr2lake3FillBody (b + 30), X (Pre sr2lkrtaLtE),
    sr2lake3FillBody (b + 32), X (Pre (sr2lkrtaTupE 31 2 2 2 sr2lkrtaCRE)),
    sr2lake3FillBody (b + 34), X (Pre (sr2lkrtaTupE 31 2 2 2 sr2lkrtaCJE)),
    sr2lake3FillBody (b + 36), X (Pre (sr2lkrtaPfxE 17 (sr2lkrtaInc1E 15))),
    sr2lake3FillBody (b + 38), X (Pre (sr2lkrtaPfxE 18 (sr2lkrtaInc1E 16))),
    sr2lake3FillBody (b + 40), X (Pre (sr2lkrtaPfxE 19 (sr2lkrtaInc2E 15 16))),
    sr2lake3FillBody (b + 42), X (Pre sr2lkrtaSigaE),
    sr2lake3FillBody (b + 44), X (Pre sr2lkrtaVofaE),
    sr2lake3FillBody (b + 46), X (Sr2lnkrexE.c 0),
    sr2lake3ScatBody (b + 48), X (Pre sr2lkrtaInvE),
    sr2lake3FillBody (b + 50), X (Pre sr2lkrtaJofaE),
    sr2lake3FillBody (b + 52), X (Pre sr2lkrtaTtE),
    sr2lake3FillBody (b + 54), X (Pre sr2lkrtaErB),
    sr2lake3FillBody (b + 56), X (Pre sr2lkrtaEnB),
    sr2lake3FillBody (b + 58), X sr2lake3E9E,
    sr2lkrePGBody (b + 60) (b + 61), sr2lkrePowBody, sr2lkreTopBody (b + 62) (b + 69) (b + 68),
    sr2lkrePairsBody (b + 63), sr2lkreRowBody (b + 64), sr2lkreStepBody (b + 65) (b + 66),
    sr2lkreCntBody, sr2lkrePairBody (b + 67), sr2lkreEntBody (b + 68), sr2lkreCopyBody,
    sr2lkreDAllBody (b + 70), sr2lkreDRowBody (b + 71), sr2lkreDonBody (b + 72) (b + 73) (b + 74),
    sr2lkreBitsBody, sr2lkreLowBody, sr2lkreDLoopBody (b + 75), sr2lkreRecvBody (b + 76),
    sr2lkrePassBody ]

theorem sr2lkrtaMCode_len (b : ℕ) : (sr2lkrtaMCode b).length = 77 := rfl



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
# Shared-rows 2.8532298: the adapter's polynomial bound (`ModSr2LayKindRamLibTupsAdMg`)

Prefix `sr2lkrtaM`. `sr2lkrtaM_poly`: `EB + Scr ≤ cE · (2^Wb (nb+1)(numI+1) 2^w)^7`, uniformly in
`capA`, `capB` (`EB` uses `min capA (numI 2^w)` and `min capB 2^w`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2lkrtaM_U_le (nI cR cJ A y I v : ℕ) (hI : nI ≤ I) (hcR : cR ≤ 2 * y ^ 2) (hcJ : cJ ≤ 4 * y ^ 3)
    (hA : A ≤ I * v) (hy : 1 ≤ y) (hI1 : 1 ≤ I) (hv : 1 ≤ v) :
    sr2lkrtaU nI A cR cJ ≤ 20 * (y ^ 5 * I * v) := by
  unfold sr2lkrtaU
  have h2 : y ^ 2 ≤ y ^ 5 := Nat.pow_le_pow_right hy (by norm_num)
  have h3 : y ^ 3 ≤ y ^ 5 := Nat.pow_le_pow_right hy (by norm_num)
  have h0 : 1 ≤ y ^ 5 := Nat.one_le_pow _ _ hy
  have e1 : nI * (cJ + 1) ≤ I * (4 * y ^ 3 + 1) := Nat.mul_le_mul hI (by omega)
  have e2 : cR * (cJ + A + 1) ≤ 2 * y ^ 2 * (4 * y ^ 3 + I * v + 1) := Nat.mul_le_mul hcR (by omega)
  have e3 : I * (4 * y ^ 3 + 1) ≤ 5 * (y ^ 5 * I * v) := by nlinarith [Nat.mul_le_mul_left I h3, Nat.mul_le_mul_left I h0, Nat.mul_le_mul h3 hv]
  have e4 : 2 * y ^ 2 * (4 * y ^ 3 + I * v + 1) ≤ 14 * (y ^ 5 * I * v) := by
    have a1 : y ^ 2 * y ^ 3 = y ^ 5 := by rw [← pow_add]
    have a2 : y ^ 5 ≤ y ^ 5 * I * v := by nlinarith [Nat.mul_le_mul_left (y^5) hI1, Nat.mul_le_mul_left (y^5 * I) hv]
    have a3 : y ^ 2 * (I * v) ≤ y ^ 5 * I * v := by
      have := Nat.mul_le_mul_right (I * v) h2
      nlinarith
    have a4 : y ^ 2 ≤ y ^ 5 * I * v := h2.trans a2
    nlinarith
  have e5 : 1 ≤ y ^ 5 * I * v := by nlinarith [Nat.mul_le_mul_left (y^5) hI1, Nat.mul_le_mul_left (y^5 * I) hv]
  omega


theorem sr2lkrtaM_G {y Z I v : ℕ} (hy : 1 ≤ y) {a : ℕ} (ha : a ≤ 7) {p q r : ℕ} (hp : p ≤ Z) (hq : q ≤ I)
    (hr : r ≤ v) : y ^ a * p * q * r ≤ y ^ 7 * Z * I * v :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right hy ha) hp) hq) hr

set_option maxHeartbeats 8000000 in
/-- **The polynomial bound** of `EB + Scr`. -/
theorem sr2lkrtaM_poly (g : Sr2lvgPar) (hok : g.OK) {Wb nb numR numI numJ nP w capA capB : ℕ}
    (hwb : g.nK + g.NF + g.NO ≤ Wb) (hR : numR ≤ 2 ^ Wb) (hJ : numJ ≤ 2 ^ Wb) (hP : nP ≤ 2 ^ Wb) :
    sr2lkrtaMEB g nb numR numI numJ nP w capA capB + sr2lkrtaMScr g nb Wb numR numJ nP ≤
      (sr2lkrtaMD + 4000) * (2 ^ Wb * (nb + 1) * (numI + 1) * 2 ^ w) ^ 7 := by
  obtain ⟨y, hyd⟩ : ∃ y, y = 2 ^ Wb := ⟨_, rfl⟩
  obtain ⟨v, hvd⟩ : ∃ v, v = 2 ^ w := ⟨_, rfl⟩
  have hy : 1 ≤ y := by rw [hyd]; exact Nat.one_le_two_pow
  have hv : 1 ≤ v := by rw [hvd]; exact Nat.one_le_two_pow
  rw [← hyd, ← hvd]
  have hRy : numR ≤ y := by rw [hyd]; exact hR
  have hJy : numJ ≤ y := by rw [hyd]; exact hJ
  have hPy : nP ≤ y := by rw [hyd]; exact hP
  have hZ : 1 ≤ nb + 1 := by omega
  have hI : 1 ≤ numI + 1 := by omega
  -- G
  have hGX : y ^ 7 * (nb + 1) * (numI + 1) * v ≤ (y * (nb + 1) * (numI + 1) * v) ^ 7 := by
    rw [mul_pow, mul_pow, mul_pow]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.le_self_pow (by norm_num) _))
      (Nat.le_self_pow (by norm_num) _)) (Nat.le_self_pow (by norm_num) _)
  obtain ⟨G, hGd⟩ : ∃ G, G = y ^ 7 * (nb + 1) * (numI + 1) * v := ⟨_, rfl⟩
  rw [← hGd] at hGX
  have hG1 : ∀ {a : ℕ}, a ≤ 7 → y ^ a ≤ G := fun {a} ha => by
    have := sr2lkrtaM_G (Z := nb + 1) (I := numI + 1) (v := v) hy ha (p := 1) (q := 1) (r := 1) hZ hI hv
    rw [hGd]; simpa using this
  have hGZ : ∀ {a : ℕ}, a ≤ 7 → y ^ a * (nb + 1) ≤ G := fun {a} ha => by
    have := sr2lkrtaM_G (Z := nb + 1) (I := numI + 1) (v := v) hy ha (p := nb + 1) (q := 1) (r := 1) le_rfl hI hv
    rw [hGd]; simpa using this
  have hGI : ∀ {a : ℕ}, a ≤ 7 → y ^ a * (numI + 1) * v ≤ G := fun {a} ha => by
    have := sr2lkrtaM_G (Z := nb + 1) (I := numI + 1) (v := v) hy ha (p := 1) (q := numI + 1) (r := v) hZ le_rfl le_rfl
    rw [hGd]; simpa using this
  have hGV : ∀ {a : ℕ}, a ≤ 7 → y ^ a * v ≤ G := fun {a} ha => by
    have := sr2lkrtaM_G (Z := nb + 1) (I := numI + 1) (v := v) hy ha (p := 1) (q := 1) (r := v) hZ hI le_rfl
    rw [hGd]; simpa using this
  -- base facts
  have hpow : ∀ k, (2 : ℕ) ^ (k * Wb) = y ^ k := fun k => by rw [hyd, ← pow_mul, mul_comm]
  have tnT : g.trips.length ≤ y ^ 2 := by
    have := sr2lkrtaM_nt_le g hok hwb; rwa [hpow] at this
  have tK : 2 ^ g.nK ≤ y := by rw [hyd]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have tNF : 2 ^ (g.NF + g.NO) ≤ y := by rw [hyd]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have tNE : sr2lkrtaMNE g numR numJ ≤ y ^ 3 := by
    unfold sr2lkrtaMNE
    calc numR * numJ * 2 ^ g.nK ≤ y * y * y := Nat.mul_le_mul (Nat.mul_le_mul hRy hJy) tK
      _ = y ^ 3 := by ring
  have tcr : sr2lake3Off (sr2lkrtaMcR g numR) g.trips.length ≤ 2 * y ^ 3 := by
    have := sr2lkrtaM_offcr_le g hok hwb hR
    have e : (2 : ℕ) ^ (3 * Wb + 1) = 2 * y ^ 3 := by rw [pow_succ, hpow]; ring
    exact (by rw [← e]; exact this)
  have tcj : sr2lake3Off (sr2lkrtaMcJ g numJ nP) g.trips.length ≤ 4 * y ^ 4 := by
    have := sr2lkrtaM_offcj_le g hok hwb hJ hP
    have e : (2 : ℕ) ^ (4 * Wb + 2) = 4 * y ^ 4 := by rw [pow_add, hpow]; ring
    exact (by rw [← e]; exact this)
  have tSL : sr2lvgSL numJ nP ≤ 2 * y := by
    have := sr2lkrtaM_sl_le (nP := nP) hJ
    rw [pow_succ, ← hyd] at this; omega
  have tWb : Wb ≤ y := by rw [hyd]; exact (Nat.lt_two_pow_self).le
  have tQ : sr2lkrtaMQ w capB ≤ v := by unfold sr2lkrtaMQ; rw [hvd]; exact min_le_right _ _
  have tA : sr2lkrtaMA numI w capA ≤ (numI + 1) * v := by
    unfold sr2lkrtaMA; rw [hvd]
    exact (min_le_right _ _).trans (Nat.mul_le_mul_right _ (by omega))
  have tcR : ∀ τ, sr2lkrtaMcR g numR τ ≤ 2 * y ^ 2 := fun τ => by
    refine (sr2lkrtaM_nRowP_le g numR _ _).trans ?_
    calc 2 ^ (g.NF + g.NO) * (numR + 1) ≤ y * (2 * y) := Nat.mul_le_mul tNF (by
        have := sr2lkrtaM_succ_le hR; rw [pow_succ, ← hyd] at this; omega)
      _ = 2 * y ^ 2 := by ring
  have tcJ : ∀ τ, sr2lkrtaMcJ g numJ nP τ ≤ 4 * y ^ 3 := fun τ => by
    refine (Nat.mul_le_mul_left _ (sr2lkrtaM_nNmP_le g hok nP _ _)).trans ?_
    calc sr2lvgSL numJ nP * (2 ^ (g.NF + g.NO) * (nP + 1)) ≤ (2 * y) * (y * (2 * y)) :=
          Nat.mul_le_mul tSL (Nat.mul_le_mul tNF (by
            have := sr2lkrtaM_succ_le hP; rw [pow_succ, ← hyd] at this; omega))
      _ = 4 * y ^ 3 := by ring
  have tU : ∀ τ, sr2lkrtaU numI (sr2lkrtaMA numI w capA) (sr2lkrtaMcR g numR τ) (sr2lkrtaMcJ g numJ nP τ) ≤
      20 * (y ^ 5 * (numI + 1) * v) := fun τ =>
    sr2lkrtaM_U_le _ _ _ _ y (numI + 1) v (by omega) (tcR τ) (tcJ τ) tA hy hI hv
  have tsum : ∑ τ ∈ range g.trips.length, 9 * sr2lkrtaU numI (sr2lkrtaMA numI w capA)
      (sr2lkrtaMcR g numR τ) (sr2lkrtaMcJ g numJ nP τ) ≤ y ^ 2 * (180 * (y ^ 5 * (numI + 1) * v)) := by
    calc _ ≤ ∑ _τ ∈ range g.trips.length, 9 * (20 * (y ^ 5 * (numI + 1) * v)) :=
          sum_le_sum fun τ _ => Nat.mul_le_mul_left _ (tU τ)
      _ = g.trips.length * (9 * (20 * (y ^ 5 * (numI + 1) * v))) := by simp
      _ ≤ y ^ 2 * (9 * (20 * (y ^ 5 * (numI + 1) * v))) := Nat.mul_le_mul_right _ tnT
      _ = _ := by ring
  have tm : sr2lkrtaMNE g numR numJ * sr2lkrtaMQ w capB ≤ y ^ 3 * v := Nat.mul_le_mul tNE tQ
  have tCE : sr2lkrtaMCE g numR numI numJ nP w capA capB ≤ 22 * (y ^ 3 * v) + y + 2 + 180 * (y ^ 7 * (numI + 1) * v) := by
    unfold sr2lkrtaMCE sr2lkrtaCE
    have e7 : y ^ 2 * (180 * (y ^ 5 * (numI + 1) * v)) = 180 * (y ^ 7 * (numI + 1) * v) := by ring
    rw [e7] at tsum
    have := hPy
    omega
  -- the monomials
  have m1 := hG1 (a := 2)
  have m2 := hG1 (a := 3)
  have m3 := hG1 (a := 4)
  have m4 := hG1 (a := 1) (by norm_num)
  have m5 := hGZ (a := 2) (by norm_num)
  have m6 := hGV (a := 3) (by norm_num)
  have m7 := hGI (a := 7) (by norm_num)
  have m8 := hG1 (a := 0) (by norm_num)
  have m1' := m1 (by norm_num)
  have m2' := m2 (by norm_num)
  have m3' := m3 (by norm_num)
  have m6' : y ^ 3 * v ≤ G := m6
  have hCW : sr2lkreCellsW g nb Wb ≤ 2 * y + 3 + (2 * y + 8 + y * y + (1 + nb) * y ^ 2) := by
    unfold sr2lkreCellsW sr2lkreCells
    have h1 : (1 + nb) * g.trips.length ≤ (1 + nb) * y ^ 2 := Nat.mul_le_mul_left _ tnT
    have h2 : 2 ^ g.nK * 2 ^ g.nK ≤ y * y := Nat.mul_le_mul tK tK
    omega
  have hSLP : sr2lvgSL numJ nP * nP ≤ 2 * y * y := Nat.mul_le_mul tSL hPy
  have e2 : y ^ 2 = y * y := by ring
  have h1nb : (1 + nb) * y ^ 2 = y ^ 2 * (nb + 1) := by ring
  have hnTnb : g.trips.length * nb ≤ y ^ 2 * (nb + 1) := Nat.mul_le_mul tnT (by omega)
  have h1nT : (1 + nb) * g.trips.length ≤ y ^ 2 * (nb + 1) := by
    have := Nat.mul_le_mul_left (1 + nb) tnT; rw [h1nb] at this; exact this
  have hGge : 1 ≤ G := by have := hG1 (a := 0) (by norm_num); simpa using this
  have hmD : sr2lkrtaMD ≤ sr2lkrtaMD * G := Nat.le_mul_of_pos_right _ hGge
  unfold sr2lkrtaMEB sr2lkrtaMScr
  have hEq : (sr2lkrtaMD + 4000) * (y * (nb + 1) * (numI + 1) * v) ^ 7 ≥ (sr2lkrtaMD + 4000) * G :=
    Nat.mul_le_mul_left _ hGX
  have e3 : (sr2lkrtaMD + 4000) * G = sr2lkrtaMD * G + 4000 * G := by ring
  have hy3 : y ≤ G := by simpa using hG1 (a := 1) (by norm_num)
  have hy4 : y ^ 2 * (nb + 1) ≤ G := hGZ (a := 2) (by norm_num)
  have hyy : y * y ≤ G := by rw [← e2]; exact hG1 (a := 2) (by norm_num)
  have hy2 : y ^ 2 ≤ G := hG1 (a := 2) (by norm_num)
  have hy3' : y ^ 3 ≤ G := hG1 (a := 3) (by norm_num)
  have hy4' : y ^ 4 ≤ G := hG1 (a := 4) (by norm_num)
  have hyv : y ^ 3 * v ≤ G := m6'
  have hiv : y ^ 7 * (numI + 1) * v ≤ G := hGI (a := 7) (by norm_num)
  have hyyy : 2 * y * y = 2 * (y * y) := by ring
  have hKK : 2 ^ g.nK * 2 ^ g.nK ≤ y * y := Nat.mul_le_mul tK tK
  have hxx : 2 * y ≤ 2 * G := by omega
  generalize hXX : (y * (nb + 1) * (numI + 1) * v) ^ 7 = XX at hEq ⊢
  have hq1 : y * y = y ^ 2 := by ring
  have hq2 : 2 * y * y = 2 * (y * y) := by ring
  omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: the tuple adapter data (`ModSr2LayKindRamLibTupsAdDone`)

Prefix `sr2lkrtaD`. **`sr2lkrta_adapter_data`**: the relocatable code `adc` of the generic tuple
adapter (placed at `base + 28`), its spec `Sr2lkrtaMSpec` (`Sr2lvkptuSpec` plus `capB` and the two
hypotheses `hPGS`, `hsigw`) with the closed forms `TA = sr2lkrtaMTA`, `EB = sr2lkrtaMEB`,
`Scr = sr2lkrtaMScr`, and the polynomial bound `Sr2lkrtaMPoly` (the 10-argument `Sr2lvkptfPoly`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **The polynomial bound of the adapter's end bound and scratch** (10 arguments, `capB` added). -/
def Sr2lkrtaMPoly (EB Scr : Sr2lvgPar → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (cE kE : ℕ) : Prop :=
  ∀ (g : Sr2lvgPar) (nb Wb numR numI numJ nP w capA capB : ℕ), g.OK → g.nK + g.NF + g.NO ≤ Wb →
    numR ≤ 2 ^ Wb → numJ ≤ 2 ^ Wb → nP ≤ 2 ^ Wb →
    EB g nb Wb numR numI numJ nP w capA capB + Scr g nb Wb numR numI numJ nP w capA capB ≤
      cE * (2 ^ Wb * (nb + 1) * (numI + 1) * 2 ^ w) ^ kE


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
# Shared-rows 2.8532298: sharp trip geometry for the adapter cost (`ModSr2LayKindRamLibTupsAdN1`)

Prefix `sr2lkrtaN`. Sums over the tuples `g.trips`: `2^σ · 2^{|bF|+|bO|} = 2^{FF+FO}`,
`σ + |cF| + |cO| = MF + MO`, and the trip sums `Σ cR`, `Σ cJ`, `Σ cR·cJ`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2lkrtaN_getD_sum {α : Type*} (f : α → ℕ) (l : List α) (d : α) :
    ∑ τ ∈ range l.length, f (l.getD τ d) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih]; omega

theorem sr2lkrtaN_trip_sum (g : Sr2lvgPar) (f : ℕ × ℕ × ℕ → ℕ) :
    ∑ τ ∈ range g.trips.length, f (sr2lvlTrip g τ) = (g.trips.map f).sum :=
  sr2lkrtaN_getD_sum f g.trips (0, 0, 0)

theorem sr2lkrtaN_flat_sum_le {α : Type*} (l : List α) (F : α → List ℕ) (c : ℕ)
    (h : ∀ x ∈ l, (F x).sum ≤ c) : (l.flatMap F).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.sum_append, List.length_cons, Nat.succ_mul]
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have := h a (List.mem_cons_self ..)
    omega

theorem sr2lkrtaN_trips_sum_le (g : Sr2lvgPar) (f : ℕ × ℕ × ℕ → ℕ) (h : ℕ → ℕ → ℕ) (c : ℕ)
    (hf : ∀ l₁ l₂ z, f (l₁, l₂, z) ≤ h l₁ l₂)
    (hc : ∀ l₁ l₂, l₁ < 2 ^ g.nK → l₂ < 2 ^ g.nK → l₁ ≠ l₂ → 2 ^ g.sigma l₁ l₂ * h l₁ l₂ ≤ c) :
    (g.trips.map f).sum ≤ 2 ^ g.nK * (2 ^ g.nK * c) := by
  unfold Sr2lvgPar.trips
  rw [List.map_flatMap]
  refine (sr2lkrtaN_flat_sum_le _ _ (2 ^ g.nK * c) ?_).trans (by simp)
  intro l₁ hl₁
  have hl₁' := List.mem_range.1 hl₁
  rw [List.map_flatMap]
  refine (sr2lkrtaN_flat_sum_le _ _ c ?_).trans (by simp)
  intro l₂ hl₂
  have hl₂' := List.mem_range.1 hl₂
  by_cases e : l₁ = l₂
  · simp [e]
  · rw [apply_ite (List.map f), if_neg e, List.map_map]
    refine (List.sum_le_card_nsmul _ (h l₁ l₂) ?_).trans ?_
    · intro w hw
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hw
      exact hf _ _ _
    · simpa using hc l₁ l₂ hl₁' hl₂' e

theorem sr2lkrtaN_xb_F (g : Sr2lvgPar) (hOK : g.OK) (l₁ l₂ : ℕ) :
    (g.xF l₁ l₂).card + (g.bF l₁ l₂).card = g.FF := by
  unfold Sr2lvgPar.xF Sr2lvgPar.bF
  rw [Finset.card_sdiff_add_card_inter]; exact (hOK l₁).2.1

theorem sr2lkrtaN_xb_O (g : Sr2lvgPar) (hOK : g.OK) (l₁ l₂ : ℕ) :
    (g.xO l₁ l₂).card + (g.bO l₁ l₂).card = g.FO := by
  unfold Sr2lvgPar.xO Sr2lvgPar.bO
  rw [Finset.card_sdiff_add_card_inter]; exact (hOK l₁).2.2.2

/-- `2^σ · 2^{|bF|+|bO|} = 2^{FF+FO}`. -/
theorem sr2lkrtaN_sig_b (g : Sr2lvgPar) (hOK : g.OK) (l₁ l₂ : ℕ) :
    2 ^ g.sigma l₁ l₂ * 2 ^ ((g.bF l₁ l₂).card + (g.bO l₁ l₂).card) = 2 ^ (g.FF + g.FO) := by
  rw [← pow_add]; congr 1
  have := sr2lkrtaN_xb_F g hOK l₁ l₂
  have := sr2lkrtaN_xb_O g hOK l₁ l₂
  unfold Sr2lvgPar.sigma; omega

theorem sr2lkrtaN_xc_F (g : Sr2lvgPar) (hOK : g.OK) (hFN : g.FF ≤ g.NF) (l₁ l₂ : ℕ) :
    (g.xF l₁ l₂).card + (g.cF l₁ l₂).card = g.MF := by
  obtain ⟨h1, c1, -, -⟩ := hOK l₁
  obtain ⟨h2, c2, -, -⟩ := hOK l₂
  have hu : g.SF l₁ ∪ g.SF l₂ ⊆ range g.NF := Finset.union_subset h1 h2
  have e1 : (g.cF l₁ l₂).card = g.NF - (g.SF l₁ ∪ g.SF l₂).card := by
    unfold Sr2lvgPar.cF; rw [Finset.card_sdiff_of_subset hu, Finset.card_range]
  have e2 := Finset.card_union_add_card_inter (g.SF l₁) (g.SF l₂)
  have e3 := sr2lkrtaN_xb_F g hOK l₁ l₂
  have e4 : (g.SF l₁ ∪ g.SF l₂).card ≤ g.NF := by
    have := Finset.card_le_card hu; simpa using this
  unfold Sr2lvgPar.MF
  unfold Sr2lvgPar.bF at e3
  omega

theorem sr2lkrtaN_xc_O (g : Sr2lvgPar) (hOK : g.OK) (hFN : g.FO ≤ g.NO) (l₁ l₂ : ℕ) :
    (g.xO l₁ l₂).card + (g.cO l₁ l₂).card = g.MO := by
  obtain ⟨-, -, h1, c1⟩ := hOK l₁
  obtain ⟨-, -, h2, c2⟩ := hOK l₂
  have hu : g.SO l₁ ∪ g.SO l₂ ⊆ range g.NO := Finset.union_subset h1 h2
  have e1 : (g.cO l₁ l₂).card = g.NO - (g.SO l₁ ∪ g.SO l₂).card := by
    unfold Sr2lvgPar.cO; rw [Finset.card_sdiff_of_subset hu, Finset.card_range]
  have e2 := Finset.card_union_add_card_inter (g.SO l₁) (g.SO l₂)
  have e3 := sr2lkrtaN_xb_O g hOK l₁ l₂
  have e4 : (g.SO l₁ ∪ g.SO l₂).card ≤ g.NO := by
    have := Finset.card_le_card hu; simpa using this
  unfold Sr2lvgPar.MO
  unfold Sr2lvgPar.bO at e3
  omega

theorem sr2lkrtaN_FF_le (g : Sr2lvgPar) (hOK : g.OK) : g.FF ≤ g.NF ∧ g.FO ≤ g.NO := by
  obtain ⟨h1, c1, h2, c2⟩ := hOK 0
  have := Finset.card_le_card h1; have := Finset.card_le_card h2
  simp at *; omega

/-- `2^σ · cR ≤ numR + 2^{MF+MO}`. -/
theorem sr2lkrtaN_sigcR (g : Sr2lvgPar) (hOK : g.OK) (numR l₁ l₂ : ℕ) :
    2 ^ g.sigma l₁ l₂ * g.nRowP numR l₁ l₂ ≤ numR + 2 ^ (g.MF + g.MO) := by
  obtain ⟨hF, hO⟩ := sr2lkrtaN_FF_le g hOK
  have a := sr2lkrtaN_xc_F g hOK hF l₁ l₂
  have b := sr2lkrtaN_xc_O g hOK hO l₁ l₂
  unfold Sr2lvgPar.nRowP Sr2lvgPar.sigma
  have e : 2 ^ ((g.xF l₁ l₂).card + (g.xO l₁ l₂).card) * (2 ^ (g.cF l₁ l₂).card *
      (2 ^ (g.cO l₁ l₂).card * (g.unT numR + 1))) = 2 ^ (g.MF + g.MO) * (g.unT numR + 1) := by
    rw [← a, ← b]; ring
  rw [e]
  unfold Sr2lvgPar.unT
  have := Nat.div_add_mod numR (2 ^ (g.MF + g.MO))
  have h2 : 2 ^ (g.MF + g.MO) * (numR / 2 ^ (g.MF + g.MO)) ≤ numR := Nat.mul_div_le _ _
  nlinarith

/-- `cJ ≤ SL · (nP / 2^nK + 2^{FF+FO})`, and `2^σ · cJ ≤ ` the same. -/
theorem sr2lkrtaN_cJ_le (g : Sr2lvgPar) (hOK : g.OK) (SL nP l₁ l₂ : ℕ) :
    SL * g.nNmP nP l₁ l₂ ≤ SL * (nP / 2 ^ g.nK + 2 ^ (g.FF + g.FO)) := by
  refine Nat.mul_le_mul_left _ ?_
  have hb : 2 ^ ((g.bF l₁ l₂).card + (g.bO l₁ l₂).card) ≤ 2 ^ (g.FF + g.FO) := by
    refine Nat.pow_le_pow_right (by norm_num) ?_
    have := sr2lkrtaN_xb_F g hOK l₁ l₂
    have := sr2lkrtaN_xb_O g hOK l₁ l₂
    omega
  unfold Sr2lvgPar.nNmP Sr2lvgPar.unS
  have e : 2 ^ g.nK * 2 ^ (g.FF + g.FO) = 2 ^ (g.nK + g.FF + g.FO) := by rw [← pow_add]; ring_nf
  have hd : 2 ^ ((g.bF l₁ l₂).card + (g.bO l₁ l₂).card) * (nP / 2 ^ (g.nK + g.FF + g.FO)) ≤
      nP / 2 ^ g.nK := by
    rw [← e, ← Nat.div_div_eq_div_mul]
    calc _ ≤ 2 ^ (g.FF + g.FO) * (nP / 2 ^ g.nK / 2 ^ (g.FF + g.FO)) :=
          Nat.mul_le_mul_right _ hb
      _ ≤ _ := Nat.mul_div_le _ _
  calc _ = 2 ^ ((g.bF l₁ l₂).card + (g.bO l₁ l₂).card) * (nP / 2 ^ (g.nK + g.FF + g.FO)) +
        2 ^ ((g.bF l₁ l₂).card + (g.bO l₁ l₂).card) := by rw [pow_add]; ring
    _ ≤ _ := Nat.add_le_add hd hb

/-- `2^σ · cJ ≤ SL · (nP / 2^nK + 2^{FF+FO})`. -/
theorem sr2lkrtaN_sigcJ (g : Sr2lvgPar) (hOK : g.OK) (SL nP l₁ l₂ : ℕ) :
    2 ^ g.sigma l₁ l₂ * (SL * g.nNmP nP l₁ l₂) ≤ SL * (nP / 2 ^ g.nK + 2 ^ (g.FF + g.FO)) := by
  have e := sr2lkrtaN_sig_b g hOK l₁ l₂
  unfold Sr2lvgPar.nNmP Sr2lvgPar.unS
  have hd : 2 ^ (g.FF + g.FO) * (nP / 2 ^ (g.nK + g.FF + g.FO)) ≤ nP / 2 ^ g.nK := by
    have e' : 2 ^ (g.nK + g.FF + g.FO) = 2 ^ g.nK * 2 ^ (g.FF + g.FO) := by
      rw [← pow_add]; ring_nf
    rw [e', ← Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le _ _
  have : 2 ^ g.sigma l₁ l₂ * (SL * (2 ^ (g.bF l₁ l₂).card * (2 ^ (g.bO l₁ l₂).card *
      (nP / 2 ^ (g.nK + g.FF + g.FO) + 1)))) =
      SL * (2 ^ (g.FF + g.FO) * (nP / 2 ^ (g.nK + g.FF + g.FO)) + 2 ^ (g.FF + g.FO)) := by
    rw [← e, pow_add]; ring
  rw [this]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hd _)

section Sums
variable (g : Sr2lvgPar) (hOK : g.OK) (numR numJ nP : ℕ)
include hOK

theorem sr2lkrtaN_sumR :
    sr2lake3Off (sr2lkrtaMcR g numR) g.trips.length ≤
      2 ^ g.nK * (2 ^ g.nK * (numR + 2 ^ (g.MF + g.MO))) := by
  unfold sr2lake3Off
  have := sr2lkrtaN_trip_sum g (fun p => g.nRowP numR p.1 p.2.1)
  refine (le_of_eq this).trans ?_
  exact sr2lkrtaN_trips_sum_le g _ (fun a b => g.nRowP numR a b) _ (fun _ _ _ => le_rfl)
    (fun a b _ _ _ => sr2lkrtaN_sigcR g hOK numR a b)

theorem sr2lkrtaN_sumJ :
    sr2lake3Off (sr2lkrtaMcJ g numJ nP) g.trips.length ≤
      2 ^ g.nK * (2 ^ g.nK * (sr2lvgSL numJ nP * (nP / 2 ^ g.nK + 2 ^ (g.FF + g.FO)))) := by
  unfold sr2lake3Off
  have := sr2lkrtaN_trip_sum g (fun p => sr2lvgSL numJ nP * g.nNmP nP p.1 p.2.1)
  refine (le_of_eq this).trans ?_
  exact sr2lkrtaN_trips_sum_le g _ (fun a b => sr2lvgSL numJ nP * g.nNmP nP a b) _
    (fun _ _ _ => le_rfl) (fun a b _ _ _ => sr2lkrtaN_sigcJ g hOK _ nP a b)

theorem sr2lkrtaN_sumRJ :
    sr2lake3Off (fun τ => sr2lkrtaMcR g numR τ * sr2lkrtaMcJ g numJ nP τ) g.trips.length ≤
      2 ^ g.nK * (2 ^ g.nK * ((numR + 2 ^ (g.MF + g.MO)) *
        (sr2lvgSL numJ nP * (nP / 2 ^ g.nK + 2 ^ (g.FF + g.FO))))) := by
  unfold sr2lake3Off
  have := sr2lkrtaN_trip_sum g (fun p => g.nRowP numR p.1 p.2.1 *
    (sr2lvgSL numJ nP * g.nNmP nP p.1 p.2.1))
  refine (le_of_eq this).trans ?_
  refine sr2lkrtaN_trips_sum_le g _ (fun a b => g.nRowP numR a b *
    (sr2lvgSL numJ nP * g.nNmP nP a b)) _ (fun _ _ _ => le_rfl) (fun a b _ _ _ => ?_)
  rw [← mul_assoc]
  have h1 := sr2lkrtaN_sigcR g hOK numR a b
  have h2 := sr2lkrtaN_cJ_le g hOK (sr2lvgSL numJ nP) nP a b
  calc _ ≤ _ := Nat.mul_le_mul h1 h2

theorem sr2lkrtaN_trips_le : g.trips.length ≤ 2 ^ g.nK * (2 ^ g.nK * 2 ^ (g.FF + g.FO)) :=
  sr2lvkdw_trips_le g hOK

end Sums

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
# Shared-rows 2.8532298: arithmetic of the adapter cost (`ModSr2LayKindRamLibTupsAdN3`)

Prefix `sr2lkrtaN`. Time pieces `FT`, `PAT`, `EpT` bounded by `C · u^k · (size + 1)` when
`B + 2 ≤ u`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2lkrtaN_FT_le {B u : ℕ} (n : ℕ) (hB : B + 2 ≤ u) :
    sr2lkrtaFT B n ≤ 110000 * u ^ 3 * (n + 1) := by
  unfold sr2lkrtaFT sr2lake3FillT sr2lkrtaUT
  have h : (B + 2) ^ 3 ≤ u ^ 3 := Nat.pow_le_pow_left hB 3
  have hP : 1 ≤ u ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h1 : n * (100000 * (B + 2) ^ 3 + 80 * 28 + 40 + 30) ≤ n * (100000 * u ^ 3 + 2310) :=
    Nat.mul_le_mul_left _ (by omega)
  nlinarith

theorem sr2lkrtaN_Toff_le {B u : ℕ} (hB : B + 2 ≤ u) : sr2lkrtaToffT B ≤ 27000 * u ^ 3 := by
  unfold sr2lkrtaToffT sr2lkrtaET
  have h3 : (B + 2) ^ 3 ≤ u ^ 3 := Nat.pow_le_pow_left hB 3
  have h2 : (B + 2) ^ 2 ≤ u ^ 3 := (Nat.pow_le_pow_left hB 2).trans
    (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hP : 1 ≤ u ^ 3 := Nat.one_le_pow _ _ (by omega)
  have : B ≤ u ^ 3 := by
    have : u ≤ u ^ 3 := Nat.le_self_pow (by norm_num) _
    omega
  omega

theorem sr2lkrtaN_PAT_le {B u : ℕ} (nK J nP : ℕ) (hB : B + 2 ≤ u) (hK : nK ≤ u) :
    sr2lkrtaPAT B nK J nP ≤ 41000 * u ^ 3 * (2 ^ nK * 2 ^ nK + 1) + 30 * J + 100 * u ^ 3 := by
  unfold sr2lkrtaPAT srDivNatSteps sr2lake3FillT
  have hT := sr2lkrtaN_Toff_le hB
  have hP : 1 ≤ u ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hu : u ≤ u ^ 3 := Nat.le_self_pow (by norm_num) _
  have h1 : (2 ^ nK * 2 ^ nK + 1) * (sr2lkrtaToffT B + 80 * 28 + 40 + 30) ≤
      (2 ^ nK * 2 ^ nK + 1) * (27000 * u ^ 3 + 2310) := Nat.mul_le_mul_left _ (by omega)
  have h2 : J / nP ≤ J := Nat.div_le_self _ _
  nlinarith

end APSPResearch.Modular.SharedRows

namespace APSPResearch.Modular.SharedRows
theorem sr2lkrtaN_log9 : Nat.log2 9 = 3 := by
  rw [Nat.log2_eq_log_two]; decide +kernel

theorem sr2lkrtaN_Ep_le {B u : ℕ} (nE : ℕ) (hB : B + 2 ≤ u) (hl : Nat.log2 (nE * 9) ≤ 6 * u) :
    sr2lkrtaEpT nE B ≤ 300000 * u ^ 3 * (nE + 1) := by
  unfold sr2lkrtaEpT sr2lake3FillT sr2lake3E9T sr2lnkrexmLdT srLog2Steps sr2lkrtaEPT sr2lkrtaLT
  rw [sr2lkrtaN_log9]
  have hE : sr2lkrtaET B ≤ 20000 * u ^ 3 := by
    unfold sr2lkrtaET
    have h3 : (B + 2) ^ 3 ≤ u ^ 3 := Nat.pow_le_pow_left hB 3
    omega
  have hP : 1 ≤ u ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hu2 : u ^ 2 ≤ u ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hu1 : u ≤ u ^ 2 := Nat.le_self_pow (by norm_num) _
  have hB2 : (B + 2) ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left hB 2
  generalize Nat.log2 (nE * 9) = lg at *
  have h1 : (lg + 2) * (30 * lg + 700) ≤ (6 * u + 2) * (180 * u + 700) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (6 * u + 2) * (180 * u + 700) ≤ 8000 * u ^ 2 := by nlinarith
  have h3 : nE * (sr2lkrtaET B + 18 * 100 + 3 * 165 + 1000 * (B + 2) ^ 2 + 1000 + 80 * 28 + 40 + 30) ≤
      nE * (30000 * u ^ 3) := Nat.mul_le_mul_left _ (by nlinarith)
  have h4 : nE * 9 * (2 * (400 + (30 * lg + 35) + (30 * 3 + 35) + (lg + 2) * (30 * lg + 700)) + 2000 +
      80 * 7 + 40 + 30) ≤ nE * 9 * (30000 * u ^ 3) := Nat.mul_le_mul_left _ (by nlinarith)
  nlinarith
end APSPResearch.Modular.SharedRows

namespace APSPResearch.Modular.SharedRows

theorem sr2lkrtaN_H1 {u S n c : ℕ} (hu : 1 ≤ u) (hS : 1 ≤ S) (hn : n ≤ c * (u * S)) :
    u ^ 3 * (n + 1) ≤ (c + 1) * (u ^ 4 * S) := by
  have h1 : 1 ≤ u * S := Nat.mul_pos hu hS
  have h2 : u ^ 3 * (n + 1) ≤ u ^ 3 * (c * (u * S) + u * S) :=
    Nat.mul_le_mul_left _ (by omega)
  have h3 : u ^ 3 * (c * (u * S) + u * S) = (c + 1) * (u ^ 4 * S) := by ring
  omega

/-- `Σ cJ` and the like: `nT² · SL · (nP/nT + s) ≤ 3·SB·nT + SLb·s·nT²`. -/
theorem sr2lkrtaN_bigJ {nT s J nP SB SLb : ℕ} (hnT : 1 ≤ nT) (hSB : 1 ≤ SB) (hJ : J ≤ SB) (hP : nP ≤ J + 1)
    (hSL : J / nP + 1 ≤ SLb) :
    nT * (nT * ((J / nP + 1) * (nP / nT + s))) ≤ 3 * SB * nT + SLb * s * (nT * nT) := by
  have e1 : (J / nP + 1) * nP ≤ J + nP := by
    have := Nat.div_mul_le_self J nP; nlinarith
  have e2 : nT * (nP / nT) ≤ nP := Nat.mul_div_le _ _
  have e3 : nT * (nT * ((J / nP + 1) * (nP / nT))) ≤ nT * ((J / nP + 1) * nP) := by
    calc _ = nT * ((J / nP + 1) * (nT * (nP / nT))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e2)
  have e4 : nT * ((J / nP + 1) * nP) ≤ nT * (3 * SB) := Nat.mul_le_mul_left _ (by omega)
  have e5 : nT * (nT * ((J / nP + 1) * s)) ≤ SLb * s * (nT * nT) := by
    calc _ = (J / nP + 1) * s * (nT * nT) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hSL)
  have : nT * (nT * ((J / nP + 1) * (nP / nT + s))) =
      nT * (nT * ((J / nP + 1) * (nP / nT))) + nT * (nT * ((J / nP + 1) * s)) := by ring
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
# Shared-rows 2.8532298: the adapter cost bound (`ModSr2LayKindRamLibTupsAdN4`)

Prefix `sr2lkrtaN`. See `sr2lkrtaN_cost`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2lkrtaN_sumU (nI A nT : ℕ) (cR cJ : ℕ → ℕ) :
    ∑ τ ∈ range nT, sr2lkrtaU nI A (cR τ) (cJ τ) =
      nI * sr2lake3Off cJ nT + nI * nT + sr2lake3Off (fun τ => cR τ * cJ τ) nT +
        (A + 1) * sr2lake3Off cR nT + nT := by
  have : ∀ τ, sr2lkrtaU nI A (cR τ) (cJ τ) =
      nI * cJ τ + nI + cR τ * cJ τ + (A + 1) * cR τ + 1 := fun τ => by unfold sr2lkrtaU; ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    smul_eq_mul, mul_one]
  unfold sr2lake3Off
  rw [Nat.mul_comm nT nI]

/-- The polylog shape of the adapter time (see `sr2lkrtaN_cost`). -/
def sr2lkrtaNShape (g : Sr2lvgPar) (SA SI SB SCA SW Rb SLb : ℕ) : ℕ :=
  SA * SB * 2 ^ g.nK * SW + SI * SB * 2 ^ g.nK + Rb * SB * 2 ^ g.nK +
    (SI + Rb) * SLb * 2 ^ (g.FF + g.FO) * (2 ^ g.nK * 2 ^ g.nK) +
    SCA * Rb * (2 ^ g.nK * 2 ^ g.nK) + 2 ^ g.nK * 2 ^ g.nK * 2 ^ (g.FF + g.FO)

/-- The shape with explicit `nT = 2^nK`, `s = 2^{FF+FO}`. -/
def sr2lkrtaNShapeA (nT s SA SI SB SCA SW Rb SLb : ℕ) : ℕ :=
  SA * SB * nT * SW + SI * SB * nT + Rb * SB * nT + (SI + Rb) * SLb * s * (nT * nT) +
    SCA * Rb * (nT * nT) + nT * nT * s

theorem sr2lkrtaN_arith {nT s r M SA SI SB SCA SW Rb SLb SL q numI A len sR sJ sRJ : ℕ}
    (hnT : 1 ≤ nT) (hs : 1 ≤ s) (hSB : 1 ≤ SB) (hSI : 1 ≤ SI) (hSCA : 1 ≤ SCA) (hSA : 1 ≤ SA)
    (hSLb : 1 ≤ SLb) (hSW : 1 ≤ SW) (hr : r ≤ SA) (hMr : SA + M ≤ Rb) (hSL : SL ≤ SLb)
    (hI : numI ≤ SI) (hA : A ≤ SCA)
    (hlen : len ≤ nT * (nT * s)) (hsR : sR ≤ nT * (nT * (r + M)))
    (hsJ : sJ ≤ nT * (nT * (SL * (q + s))))
    (hsRJ : sRJ ≤ nT * (nT * ((r + M) * (SL * (q + s)))))
    (hbig : nT * (nT * (SL * (q + s))) ≤ 3 * SB * nT + SLb * s * (nT * nT)) :
    len ≤ sr2lkrtaNShapeA nT s SA SI SB SCA SW Rb SLb ∧
    sR ≤ sr2lkrtaNShapeA nT s SA SI SB SCA SW Rb SLb ∧
    sJ ≤ 4 * sr2lkrtaNShapeA nT s SA SI SB SCA SW Rb SLb ∧
    numI * sJ + numI * len + sRJ + (A + 1) * sR + len ≤
      12 * sr2lkrtaNShapeA nT s SA SI SB SCA SW Rb SLb := by
  unfold sr2lkrtaNShapeA
  have hRb1 : 1 ≤ Rb := by omega
  have hMr' : r + M ≤ Rb := by omega
  have p1 : SB * nT ≤ SI * SB * nT := by
    calc SB * nT = (1 * SB) * nT := by ring
      _ ≤ (SI * SB) * nT := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hSI)
  have p2 : SLb * s * (nT * nT) ≤ (SI + Rb) * SLb * s * (nT * nT) := by
    calc SLb * s * (nT * nT) = (1 * (SLb * s)) * (nT * nT) := by ring
      _ ≤ ((SI + Rb) * (SLb * s)) * (nT * nT) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring
  have p3 : nT * (nT * s) ≤ nT * nT * s := le_of_eq (by ring)
  have p4 : nT * (nT * Rb) ≤ SCA * Rb * (nT * nT) := by
    calc nT * (nT * Rb) = (1 * Rb) * (nT * nT) := by ring
      _ ≤ (SCA * Rb) * (nT * nT) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hSCA)
  have p5 : nT * (nT * (r + M)) ≤ nT * (nT * Rb) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hMr')
  have p6 : SI * (nT * (nT * s)) ≤ (SI + Rb) * SLb * s * (nT * nT) := by
    have h1 : SI * s ≤ (SI + Rb) * (SLb * s) := by
      have : SI * s ≤ (SI + Rb) * s := Nat.mul_le_mul_right _ (by omega)
      have : (SI + Rb) * s ≤ (SI + Rb) * (SLb * s) :=
        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hSLb)
      omega
    calc SI * (nT * (nT * s)) = (SI * s) * (nT * nT) := by ring
      _ ≤ ((SI + Rb) * (SLb * s)) * (nT * nT) := Nat.mul_le_mul_right _ h1
      _ = _ := by ring
  have hXj : sJ ≤ 3 * SB * nT + SLb * s * (nT * nT) := hsJ.trans hbig
  have hXs : 3 * SB * nT = 3 * (SB * nT) := by ring
  have q1 : numI * sJ ≤ SI * (3 * SB * nT + SLb * s * (nT * nT)) :=
    Nat.mul_le_mul hI hXj
  have q2 : SI * (SLb * s * (nT * nT)) ≤ (SI + Rb) * SLb * s * (nT * nT) := by
    calc SI * (SLb * s * (nT * nT)) ≤ (SI + Rb) * (SLb * s * (nT * nT)) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have q3 : SI * (3 * SB * nT) = 3 * (SI * SB * nT) := by ring
  have q4 : numI * len ≤ SI * (nT * (nT * s)) := Nat.mul_le_mul hI hlen
  have q5 : sRJ ≤ Rb * (3 * SB * nT + SLb * s * (nT * nT)) := by
    refine hsRJ.trans ?_
    calc nT * (nT * ((r + M) * (SL * (q + s)))) = (r + M) * (nT * (nT * (SL * (q + s)))) := by ring
      _ ≤ Rb * (3 * SB * nT + SLb * s * (nT * nT)) := Nat.mul_le_mul hMr' hbig
  have q6 : Rb * (3 * SB * nT) = 3 * (Rb * SB * nT) := by ring
  have q7 : Rb * (SLb * s * (nT * nT)) ≤ (SI + Rb) * SLb * s * (nT * nT) := by
    calc Rb * (SLb * s * (nT * nT)) ≤ (SI + Rb) * (SLb * s * (nT * nT)) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hsR' : sR ≤ Rb * (nT * nT) := by
    refine hsR.trans (p5.trans (le_of_eq ?_)); ring
  have q8 : (A + 1) * sR ≤ (SCA + SCA) * (Rb * (nT * nT)) :=
    Nat.mul_le_mul (by omega) hsR'
  have q8' : (SCA + SCA) * (Rb * (nT * nT)) = 2 * (SCA * Rb * (nT * nT)) := by ring
  have r1 : SI * (3 * SB * nT + SLb * s * (nT * nT)) =
      3 * (SI * SB * nT) + SI * (SLb * s * (nT * nT)) := by ring
  have r2 : Rb * (3 * SB * nT + SLb * s * (nT * nT)) =
      3 * (Rb * SB * nT) + Rb * (SLb * s * (nT * nT)) := by ring
  have r3 : sR ≤ SCA * Rb * (nT * nT) := hsR.trans (p5.trans p4)
  have z1 := Nat.zero_le (SA * SB * nT * SW)
  have z2 := Nat.zero_le (SI * SB * nT)
  have z3 := Nat.zero_le (Rb * SB * nT)
  have z4 := Nat.zero_le ((SI + Rb) * SLb * s * (nT * nT))
  have z5 := Nat.zero_le (SCA * Rb * (nT * nT))
  have z6 := Nat.zero_le (nT * nT * s)
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith


set_option maxHeartbeats 4000000 in
/-- The trip sums of the cost, in the shape. -/
theorem sr2lkrtaN_pieces (g : Sr2lvgPar) (hok : g.OK) {numR numI numJ nP capA w : ℕ}
    {SA SI SB SCA Rb SLb SW : ℕ} (hr : numR ≤ SA) (hI : numI ≤ SI) (hJ : numJ ≤ SB)
    (hP : nP ≤ numJ + 1) (hCA : capA ≤ SCA) (hRb : SA + 2 ^ (g.MF + g.MO) ≤ Rb)
    (hSL : sr2lvgSL numJ nP ≤ SLb) (hSB : 1 ≤ SB) (hSI : 1 ≤ SI) (hSCA : 1 ≤ SCA)
    (hSA : 1 ≤ SA) (hSLb : 1 ≤ SLb) (hSW : 1 ≤ SW) :
    g.trips.length ≤ sr2lkrtaNShape g SA SI SB SCA SW Rb SLb ∧
    sr2lake3Off (sr2lkrtaMcR g numR) g.trips.length ≤ sr2lkrtaNShape g SA SI SB SCA SW Rb SLb ∧
    sr2lake3Off (sr2lkrtaMcJ g numJ nP) g.trips.length ≤
      4 * sr2lkrtaNShape g SA SI SB SCA SW Rb SLb ∧
    sr2lvgSL numJ nP * nP ≤ 3 * SB ∧
    ∑ τ ∈ range g.trips.length, sr2lkrtaU numI (sr2lkrtaMA numI w capA)
      (sr2lkrtaMcR g numR τ) (sr2lkrtaMcJ g numJ nP τ) ≤
      12 * sr2lkrtaNShape g SA SI SB SCA SW Rb SLb := by
  have hnT : 1 ≤ 2 ^ g.nK := Nat.one_le_two_pow
  have hs : 1 ≤ 2 ^ (g.FF + g.FO) := Nat.one_le_two_pow
  have hSLd : sr2lvgSL numJ nP = numJ / nP + 1 := rfl
  have hbig := sr2lkrtaN_bigJ (nT := 2 ^ g.nK) (s := 2 ^ (g.FF + g.FO)) hnT hSB hJ hP (hSLd ▸ hSL)
  rw [← hSLd] at hbig
  have e1 : sr2lvgSL numJ nP * nP ≤ 3 * SB := by
    rw [hSLd]
    have := Nat.div_mul_le_self numJ nP
    nlinarith
  have hA : sr2lkrtaMA numI w capA ≤ SCA := (min_le_left _ _).trans hCA
  have key := sr2lkrtaN_arith (nT := 2 ^ g.nK) (s := 2 ^ (g.FF + g.FO)) (r := numR)
    (M := 2 ^ (g.MF + g.MO)) (SW := SW) (SL := sr2lvgSL numJ nP) (q := nP / 2 ^ g.nK)
    (numI := numI) (A := sr2lkrtaMA numI w capA) (SA := SA) (SI := SI) (SB := SB) (SCA := SCA)
    (Rb := Rb) (SLb := SLb) hnT hs hSB hSI hSCA hSA hSLb hSW hr hRb hSL hI hA
    (sr2lkrtaN_trips_le g hok) (sr2lkrtaN_sumR g hok numR) (sr2lkrtaN_sumJ g hok numJ nP)
    (sr2lkrtaN_sumRJ g hok numR numJ nP) hbig
  obtain ⟨k1, k2, k3, k4⟩ := key
  refine ⟨k1, k2, k3, e1, ?_⟩
  rw [sr2lkrtaN_sumU]
  exact k4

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
# Shared-rows 2.8532298: the adapter cost bound (`ModSr2LayKindRamLibTupsAdN5`)

Prefix `sr2lkrtaN`. `sr2lkrtaN_cost`: see the docstring of `ModSr2LayKindRamLibTupsAdN1`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2lkrtaN_logE {nE Wb u : ℕ} (hE : nE ≤ 2 ^ (3 * Wb)) (hu : 4 * Wb + 14 ≤ u) :
    Nat.log2 (nE * 9) ≤ 6 * u := by
  by_cases h0 : nE * 9 = 0
  · rw [h0]; simp
  · have : nE * 9 < 2 ^ (3 * Wb + 4) := by
      rw [pow_add]; nlinarith [Nat.one_le_two_pow (n := 3 * Wb)]
    have := (Nat.log2_lt h0).2 this
    omega

theorem sr2lkrtaN_logM {m Wb w u : ℕ} (hm : m ≤ 2 ^ (3 * Wb + w)) (hu : 4 * Wb + 14 ≤ u)
    (hw : w ≤ u) : Nat.log 2 m ≤ 4 * u := by
  have := Nat.log_mono_right (b := 2) hm
  rw [Nat.log_pow (by norm_num)] at this
  omega

set_option maxHeartbeats 16000000 in
/-- **The cost of the tuple adapter** (`sr2lkrtaMTA ≤ 3·10⁷ · u⁴ · Shape`). -/
theorem sr2lkrtaN_cost (g : Sr2lvgPar) (hok : g.OK)
    {nb Wb numR numI numJ nP w capA capB u SA SI SB SCA SW Rb SLb : ℕ}
    (hwb : g.nK + g.NF + g.NO ≤ Wb) (hu : 4 * Wb + nb + 14 ≤ u) (hwu : w ≤ u)
    (hnR : numR ≤ 2 ^ Wb) (hnJ : numJ ≤ 2 ^ Wb)
    (hr : numR ≤ SA) (hI : numI ≤ SI) (hJ : numJ ≤ SB) (hP : nP ≤ numJ + 1)
    (hCA : capA ≤ SCA) (hW : 2 ^ w ≤ SW) (hRb : SA + 2 ^ (g.MF + g.MO) ≤ Rb)
    (hSL : sr2lvgSL numJ nP ≤ SLb) (hSA : 1 ≤ SA) (hSB : 1 ≤ SB) (hSI : 1 ≤ SI)
    (hSCA : 1 ≤ SCA) (hSLb : 1 ≤ SLb) :
    sr2lkrtaMTA g nb Wb numR numI numJ nP w capA capB ≤
      30000000 * u ^ 4 * sr2lkrtaNShape g SA SI SB SCA SW Rb SLb := by
  have hSW : 1 ≤ SW := (Nat.one_le_two_pow (n := w)).trans hW
  obtain ⟨hlen, hsR, hsJ, hsn, hU⟩ := sr2lkrtaN_pieces g hok (numI := numI) (capA := capA) (w := w)
    hr hI hJ hP hCA hRb hSL hSB hSI hSCA hSA hSLb hSW
  obtain ⟨S, hSd⟩ : ∃ S, S = sr2lkrtaNShape g SA SI SB SCA SW Rb SLb := ⟨_, rfl⟩
  rw [← hSd] at hlen hsR hsJ hU ⊢
  have hnT : 1 ≤ 2 ^ g.nK := Nat.one_le_two_pow
  have hs : 1 ≤ 2 ^ (g.FF + g.FO) := Nat.one_le_two_pow
  obtain ⟨nT, hnTd⟩ : ∃ x, x = 2 ^ g.nK := ⟨_, rfl⟩
  obtain ⟨s, hsd⟩ : ∃ x, x = 2 ^ (g.FF + g.FO) := ⟨_, rfl⟩
  have zs : ∀ a b c d e f : ℕ, a ≤ a + b + c + d + e + f := fun a b c d e f => by omega
  -- the monomials are at most S
  have hRb1 : 1 ≤ Rb := le_trans hSA (le_trans (Nat.le_add_right _ _) hRb)
  have hnTs : nT * nT * s ≤ S := by
    rw [hSd]; unfold sr2lkrtaNShape; rw [← hnTd, ← hsd]; omega
  have hM1 : SA * SB * nT * SW ≤ S := by
    rw [hSd]; unfold sr2lkrtaNShape; rw [← hnTd, ← hsd]; omega
  have hM2 : SI * SB * nT ≤ S := by
    rw [hSd]; unfold sr2lkrtaNShape; rw [← hnTd, ← hsd]; omega
  have hS1 : 1 ≤ S := by
    have : 1 ≤ nT * nT * s := by
      have := Nat.mul_le_mul (Nat.mul_le_mul (hnTd ▸ hnT) (hnTd ▸ hnT)) (hsd ▸ hs)
      simpa using this
    omega
  have hu1 : 1 ≤ u := by omega
  obtain ⟨V, hV⟩ : ∃ V, V = u ^ 4 * S := ⟨_, rfl⟩
  have hSV : S ≤ V := by
    rw [hV]; exact Nat.le_mul_of_pos_left _ (Nat.one_le_pow 4 u hu1)
  have hSB' : SB ≤ S := by
    have : SB ≤ SI * SB * nT := by
      calc SB = 1 * SB * 1 := by ring
        _ ≤ SI * SB * nT := Nat.mul_le_mul (Nat.mul_le_mul hSI le_rfl) (hnTd ▸ hnT)
    omega
  have H : ∀ n c, n ≤ c * (u * S) → u ^ 3 * (n + 1) ≤ (c + 1) * V := fun n c h => by
    rw [hV]; exact sr2lkrtaN_H1 hu1 hS1 h
  have hSuS : S ≤ u * S := Nat.le_mul_of_pos_left _ hu1
  have hB' : 4 * Wb + nb + 12 + 2 ≤ u := by omega
  -- sizes
  have hnE : sr2lkrtaMNE g numR numJ ≤ S := by
    unfold sr2lkrtaMNE
    rw [← hnTd]
    have h1 : numR * numJ * nT ≤ SA * SB * nT := Nat.mul_le_mul (Nat.mul_le_mul hr hJ) le_rfl
    have h2 : SA * SB * nT ≤ SA * SB * nT * SW := Nat.le_mul_of_pos_right _ hSW
    linarith
  have hQ : sr2lkrtaMQ w capB ≤ SW := (min_le_right _ _).trans hW
  have hm : sr2lkrtaMNE g numR numJ * sr2lkrtaMQ w capB ≤ S := by
    unfold sr2lkrtaMNE
    rw [← hnTd]
    have h1 : numR * numJ * nT * sr2lkrtaMQ w capB ≤ SA * SB * nT * SW :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hr hJ) le_rfl) hQ
    linarith
  have hE2 : sr2lkrtaMNE g numR numJ ≤ 2 ^ (3 * Wb) := by
    unfold sr2lkrtaMNE
    have h1 : 2 ^ g.nK ≤ 2 ^ Wb := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc numR * numJ * 2 ^ g.nK ≤ 2 ^ Wb * 2 ^ Wb * 2 ^ Wb := Nat.mul_le_mul (Nat.mul_le_mul hnR hnJ) h1
      _ = 2 ^ (3 * Wb) := by rw [← pow_add, ← pow_add]; ring_nf
  have hm2 : sr2lkrtaMNE g numR numJ * sr2lkrtaMQ w capB ≤ 2 ^ (3 * Wb + w) := by
    rw [pow_add]
    exact Nat.mul_le_mul hE2 ((min_le_right _ _))
  have hlogE := sr2lkrtaN_logE (u := u) hE2 (by omega)
  have hlogM := sr2lkrtaN_logM (u := u) hm2 (by omega) hwu
  -- the pieces of the prep
  have hPAT := sr2lkrtaN_PAT_le g.nK numJ nP hB' (by omega : g.nK ≤ u)
  rw [← hnTd] at hPAT
  have hFT : ∀ n c, n ≤ c * (u * S) → sr2lkrtaFT (4 * Wb + nb + 12) n ≤ 110000 * ((c + 1) * V) :=
    fun n c h => (sr2lkrtaN_FT_le n hB').trans (by
      have := H n c h
      have e : 110000 * u ^ 3 * (n + 1) = 110000 * (u ^ 3 * (n + 1)) := by ring
      rw [e]; exact Nat.mul_le_mul_left _ this)
  have hP1 := H (nT * nT) 1 (by nlinarith)
  have hP2 : u ^ 3 * 1 ≤ 2 * V := by
    have := H 0 1 (by omega); simpa using this
  have hAT : sr2lkreaT g nb Wb numR numJ ≤ 3000 * V := by
    have h1 := sr2lvkpef_aT_le g hok nb (Wb := Wb) (Wb' := Wb) (numR := numR) (numJ := numJ)
      (A := SA) (B := SB) le_rfl hr hJ
    have h2 := sr2lvkpef_ATs_le g nb Wb SA SB u hu1 hSA hSB (by omega) (by omega) (by omega)
      (by omega) (by omega) (by
        have := sr2lkrtaN_FF_le g hok
        obtain ⟨h3, h4⟩ := this
        omega)
    refine h1.trans (h2.trans ?_)
    have e : 3000 * (u * (u * (u * u)) * (SA * SB * 2 ^ g.nK + 2 ^ g.nK * (2 ^ g.nK * 2 ^ (g.FF + g.FO)))) =
        3000 * (u ^ 4 * (SA * SB * nT + nT * (nT * s))) := by rw [hnTd, hsd]; ring
    rw [e]
    have : SA * SB * nT + nT * (nT * s) ≤ S := by
      have : nT * (nT * s) = nT * nT * s := by ring
      have : SA * SB * nT ≤ SA * SB * nT * SW := Nat.le_mul_of_pos_right _ hSW
      have hz : SA * SB * nT * SW + nT * nT * s ≤ S := by
        rw [hSd]; unfold sr2lkrtaNShape; rw [← hnTd, ← hsd]
        linarith [Nat.zero_le (SI * SB * nT), Nat.zero_le (Rb * SB * nT),
          Nat.zero_le ((SI + Rb) * SLb * s * (nT * nT)), Nat.zero_le (SCA * Rb * (nT * nT))]
      linarith
    have := Nat.mul_le_mul_left (u ^ 4) this
    rw [hV]
    linarith
  have hSuV : u * S ≤ V := by
    rw [hV]
    have : u ≤ u ^ 4 := Nat.le_self_pow (by norm_num) _
    exact Nat.mul_le_mul_right _ this
  have hnbu : nb ≤ u := by omega
  have f1 := hFT (3 * g.trips.length) 3 (by omega)
  have f2 := hFT g.trips.length 1 (by omega)
  have f3 := hFT (g.trips.length + 1) 2 (by omega)
  have f4 := hFT (g.trips.length * nb) 1 (by
    have := Nat.mul_le_mul hlen hnbu
    linarith)
  have f5 := hFT (sr2lake3Off (sr2lkrtaMcR g numR) g.trips.length) 1 (by omega)
  have f6 := hFT (sr2lvgSL numJ nP * nP) 3 (by omega)
  have f7 := hFT numJ 1 (by omega)
  have f8 := hFT (sr2lake3Off (sr2lkrtaMcJ g numJ nP) g.trips.length) 4 (by omega)
  have f9 := hFT (8 * g.trips.length) 8 (by omega)
  have hEp := (sr2lkrtaN_Ep_le (sr2lkrtaMNE g numR numJ) hB' hlogE).trans
    (le_of_eq (show 300000 * u ^ 3 * (sr2lkrtaMNE g numR numJ + 1) =
      300000 * (u ^ 3 * (sr2lkrtaMNE g numR numJ + 1)) by ring))
  have hEp2 := H (sr2lkrtaMNE g numR numJ) 1 (by omega)
  have hlm : (sr2lkrtaMNE g numR numJ * sr2lkrtaMQ w capB + 1) *
      (Nat.log 2 (sr2lkrtaMNE g numR numJ * sr2lkrtaMQ w capB) + 1) ≤ 10 * V := by
    have h1 : (sr2lkrtaMNE g numR numJ * sr2lkrtaMQ w capB + 1) *
        (Nat.log 2 (sr2lkrtaMNE g numR numJ * sr2lkrtaMQ w capB) + 1) ≤ (2 * S) * (5 * u) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : 2 * S * (5 * u) = 10 * (u * S) := by ring
    omega
  have hPAT' : sr2lkrtaPAT (4 * Wb + nb + 12) g.nK numJ nP ≤ 83000 * V + 30 * V + 200 * V := by
    have e1 : 41000 * u ^ 3 * (nT * nT + 1) = 41000 * (u ^ 3 * (nT * nT + 1)) := by ring
    have : 30 * numJ ≤ 30 * V := by omega
    omega
  unfold sr2lkrtaMTA sr2lake3sTopT sr2lkrtaMTp sr2lkrtaMTC sr2lkrtaCT sr2lkrtaPBT sr2lkrtaPCT
    sr2lkrtaPDT
  rw [← Finset.mul_sum]
  have goalE : 30000000 * u ^ 4 * S = 30000000 * V := by rw [hV]; ring
  rw [goalE]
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
# Shared-rows 2.8532298: the real-exponent budget of the adapter cost (`ModSr2LayKindRamLibTupsAdN2`)
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The shape at the caller's choices. -/
noncomputable def sr2lkrtaNbShape (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (η : ℚ) (N : ℕ) (es : List ℕ) (SLb : ℕ) : ℕ :=
  sr2lkrtaNShape (sr2lvkpefG0 L W η N es) (sr2lvkpefSA S η N es)
    (srExpSizeExact N ((S.st (es.map (srExchRate N))).A - (S.st (es.map (srExchRate N))).X + η))
    (sr2lvkpefSB S η N es) (srExpSizeExact N ((S.st (es.map (srExchRate N))).A + η))
    (32 * srExpSizeExact N (S.w (es.map (srExchRate N))))
    (sr2lvkpefSA S η N es + 2 ^ ((sr2lvkpefG0 L W η N es).MF + (sr2lvkpefG0 L W η N es).MO)) SLb

theorem sr2lkrtaNb_mc {N : ℕ} (hN : 1 ≤ N) {x c : ℝ} {p q : ℚ} (hc : 0 ≤ c)
    (h : x ≤ c * (N : ℝ) ^ ((p : ℚ) : ℝ)) (hpq : p ≤ q) : x ≤ c * (N : ℝ) ^ ((q : ℚ) : ℝ) :=
  h.trans (mul_le_mul_of_nonneg_left (sr2lvkdecs_rpow_le hN hpq) hc)

theorem sr2lkrtaNb_m2 {N : ℕ} (hN : 1 ≤ N) {x y c1 c2 : ℝ} {p q : ℚ} (hc1 : 0 ≤ c1) (hy0 : 0 ≤ y)
    (hc2 : 0 ≤ c2) (hx : x ≤ c1 * (N : ℝ) ^ ((p : ℚ) : ℝ))
    (hy : y ≤ c2 * (N : ℝ) ^ ((q : ℚ) : ℝ)) :
    x * y ≤ c1 * c2 * (N : ℝ) ^ (((p + q : ℚ)) : ℝ) := by
  have h1 : 0 ≤ (N : ℝ) ^ ((q : ℚ) : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc x * y ≤ (c1 * (N : ℝ) ^ ((p : ℚ) : ℝ)) * (c2 * (N : ℝ) ^ ((q : ℚ) : ℝ)) :=
        mul_le_mul hx hy hy0 (by positivity)
    _ = c1 * c2 * ((N : ℝ) ^ ((p : ℚ) : ℝ) * (N : ℝ) ^ ((q : ℚ) : ℝ)) := by ring
    _ = _ := by rw [sr2lvkdecs_rpow_mul hN]

theorem sr2lkrtaNb_pad {N j c : ℕ} {x : ℝ} (hN : 1 ≤ N) (hx : 0 ≤ x)
    (hj : (j : ℝ) ≤ Nat.log2 N * x + c) : (2 : ℝ) ^ j ≤ 2 ^ c * (N : ℝ) ^ x := by
  have h2 : ((2 ^ Nat.log2 N : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.log2_self_le (by omega)
  calc (2 : ℝ) ^ j = (2 : ℝ) ^ (j : ℝ) := (Real.rpow_natCast 2 j).symm
    _ ≤ (2 : ℝ) ^ ((Nat.log2 N : ℝ) * x + (c : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hj
    _ = (2 : ℝ) ^ ((Nat.log2 N : ℝ) * x) * (2 : ℝ) ^ (c : ℝ) :=
        Real.rpow_add (by norm_num) _ _
    _ = (2 : ℝ) ^ c * ((2 : ℝ) ^ (Nat.log2 N : ℝ)) ^ x := by
        rw [Real.rpow_mul (by norm_num), mul_comm]; simp only [Real.rpow_natCast]
    _ = 2 ^ c * (((2 ^ Nat.log2 N : ℕ)) : ℝ) ^ x := by rw [Real.rpow_natCast]; push_cast; rfl
    _ ≤ 2 ^ c * (N : ℝ) ^ x :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2 hx) (by positivity)

set_option maxHeartbeats 8000000 in
/-- **The real-exponent budget.** -/
theorem sr2lkrtaN_budget {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {η : ℚ} (hη : 0 < η)
    (hηm : η ≤ sr2LSlack ^ 2 / 16) (ε : ℚ) (C0 : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 24)
    (hC0 : 0 ≤ C0)
    (hpad : ∀ (N : ℕ) (es : List ℕ), S.dom (es.map (srExchRate N)) → 1 ≤ N →
      (((sr2lvkpefG0 L W η N es).MF + (sr2lvkpefG0 L W η N es).MO : ℕ) : ℝ) ≤
        (Nat.log2 N : ℝ) * (((S.st (es.map (srExchRate N))).R + ε : ℚ) : ℝ) + C0)
    (SLb u : ℕ → List ℕ → ℕ) (cSL : ℕ)
    (hSLb : ∀ (N : ℕ) (es : List ℕ), S.dom (es.map (srExchRate N)) → 1 ≤ N →
      (SLb N es : ℝ) ≤ cSL * (N : ℝ) ^ (((S.w (es.map (srExchRate N)) -
        (S.st (es.map (srExchRate N))).G + η : ℚ)) : ℝ))
    (hu : ∀ (N : ℕ) (es : List ℕ), S.dom (es.map (srExchRate N)) → 1 ≤ N →
      u N es ≤ sr2lvkpefLc L W η * (Nat.log2 N + 1)) :
    ∃ cA N1 : ℕ, ∀ (N : ℕ) (es : List ℕ), N1 ≤ N → S.dom (es.map (srExchRate N)) →
      1 ≤ N ∧ ((30000000 * u N es ^ 4 * sr2lkrtaNbShape S L W η N es (SLb N es) : ℕ) : ℝ) ≤
        (cA : ℝ) * ((sr2lvkpefLc L W η * (Nat.log2 N + 1) : ℕ) : ℝ) ^ 4 *
        (N : ℝ) ^ ((sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
          (sr2lvkpKη L W : ℚ) * η : ℚ) : ℝ) := by
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hη1 : η ≤ 1 := by
    have : sr2LSlack ^ 2 / 16 ≤ 1 := by sr2_slack
    linarith
  obtain ⟨T2, hT2⟩ : ∃ x : ℚ, x = 16 * (3 * ((2 * L.nb + 4) / sr2LSlack) +
      (L.nb * sr2lvkpMB L W : ℚ) * sr2LSlack / 8) / (3 * sr2LSlack) := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c : ℕ, c = ⌈C0⌉₊ := ⟨_, rfl⟩
  refine ⟨30000000 * (40 + (1 + 2 ^ c0) * (3 + cSL) + cSL), 2 ^ (⌈T2⌉₊ + 1), fun N es hN hdom => ?_⟩
  have hN0 : N ≠ 0 := by have := Nat.one_le_two_pow (n := ⌈T2⌉₊ + 1); omega
  have hlog : ⌈T2⌉₊ + 1 ≤ Nat.log2 N := (Nat.le_log2 hN0).2 hN
  have hN1 : 1 ≤ N := by omega
  have hn2 : T2 ≤ (Nat.log2 N : ℚ) :=
    (Nat.le_ceil T2).trans (by exact_mod_cast (by omega : ⌈T2⌉₊ ≤ Nat.log2 N))
  have hn : 16 * (3 * (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) +
      (L.nb * sr2lvkpMB L W : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 8) ≤
        3 * ((sr2LSlack : ℚ) : ℝ) * (Nat.log2 N : ℝ) := by
    have h3 : (0 : ℚ) < 3 * sr2LSlack := by positivity
    rw [hT2] at hn2
    have := (div_le_iff₀ h3).1 hn2
    have h' : 16 * (3 * ((2 * L.nb + 4) / sr2LSlack) +
        (L.nb * sr2lvkpMB L W : ℚ) * sr2LSlack / 8) ≤ 3 * sr2LSlack * (Nat.log2 N : ℚ) := by
      linarith
    exact_mod_cast h'
  refine ⟨hN1, ?_⟩
  have hdom' : S.dom (sr2lvkdXs N es) := hdom
  have hBig := sr2lvkpb_big L W hW
  have hFFO := sr2lvkprc_FFO hL hset hW hdom' hF hη.le hBig hηm hn (fun _ => 0)
  have hpd := hpad N es hdom hN1
  have hSL := hSLb N es hdom hN1
  have hu' := hu N es hdom hN1
  obtain ⟨parent, t, -, inv⟩ := hset _ hdom'
  obtain ⟨r1, -, r3, -⟩ := sr2lvkdecs_rates hL hW hdom' hη.le hη1
  have fA := srExpSizeExact_le_rpow hN1 r1
  have fB := srExpSizeExact_le_rpow hN1 r3
  have fT := sr2lvkdecs_nT hL hW hN1 hdom'
  change ((30000000 * u N es ^ 4 * sr2lkrtaNbShape S L W η N es (SLb N es) : ℕ) : ℝ) ≤ _
  unfold sr2lkrtaNbShape sr2lkrtaNShape
  generalize hSLd : SLb N es = SLb' at hSL ⊢
  set xs := sr2lvkdXs N es with hxs
  set st := S.st xs with hst
  have hk0 : 0 ≤ L.k xs := by have := inv.k_pos; linarith
  have hx0 : 0 ≤ st.B - S.w xs - L.k xs := by
    have := inv.B_gt; have := inv.dk; have := inv.w_lt; have := inv.d_pos; linarith
  have hw0 : 0 ≤ S.w xs := by have := inv.X_nonneg; have := inv.X_le; linarith
  have hAX : 0 ≤ st.A - st.X + η := by
    have := inv.A_gt; have := inv.X_le; have := inv.w_lt; linarith
  have hA0 : 0 ≤ st.A + η := by have := inv.A_gt; linarith
  have fI := srExpSizeExact_le_rpow hN1 hAX
  have fCA := srExpSizeExact_le_rpow hN1 hA0
  have fW := srExpSizeExact_le_rpow hN1 hw0
  have fS : ((2 ^ ((sr2lvkpefG0 L W η N es).FF + (sr2lvkpefG0 L W η N es).FO) : ℕ) : ℝ) ≤
      (N : ℝ) ^ (((st.B - S.w xs - L.k xs : ℚ)) : ℝ) := by
    push_cast
    exact sr2lvkdecs_two_pow hN1 (by exact_mod_cast hx0)
      (by have h := hFFO; push_cast at h ⊢; linarith)
  have hR0 : 0 ≤ st.R + ε := by
    have := inv.RXG; have := inv.X_le; have := inv.G_lt; have := inv.w_lt; linarith
  have fP : ((2 ^ ((sr2lvkpefG0 L W η N es).MF + (sr2lvkpefG0 L W η N es).MO) : ℕ) : ℝ) ≤
      2 ^ c0 * (N : ℝ) ^ (((st.R + ε : ℚ)) : ℝ) := by
    push_cast
    refine sr2lkrtaNb_pad hN1 (by exact_mod_cast hR0) ?_
    have h1 : C0 ≤ (c0 : ℝ) := by rw [hc0]; exact Nat.le_ceil C0
    have h2 : (((sr2lvkpefG0 L W η N es).MF + (sr2lvkpefG0 L W η N es).MO : ℕ) : ℝ) ≤
      Nat.log2 N * (((st.R + ε : ℚ)) : ℝ) + C0 := hpd
    push_cast at h2 ⊢; linarith
  -- the exponents
  have hKe : (16 : ℚ) ≤ sr2lvkpKη L W := by
    have : 16 ≤ sr2lvkpKη L W := by unfold sr2lvkpKη; omega
    exact_mod_cast this
  obtain ⟨E, hEd⟩ : ∃ x : ℚ, x = sr2fsF st - S.d xs + (sr2lvkpKη L W : ℚ) * η := ⟨_, rfl⟩
  have hKη : 16 * η ≤ (sr2lvkpKη L W : ℚ) * η := by nlinarith
  have hE : E = st.R + st.A + st.B - S.d xs + (sr2lvkpKη L W : ℚ) * η := by
    rw [hEd]; unfold sr2fsF; ring
  have hgoal : sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
      (sr2lvkpKη L W : ℚ) * η = E := hEd.symm
  rw [hgoal]
  have iA := inv.A_gt; have iB := inv.B_gt; have idk := inv.dk; have ik := inv.k_pos
  have iw := inv.w_lt; have iXle := inv.X_le; have iRXG := inv.RXG; have iAG := inv.AG
  have iGl := inv.G_lt; have iG0 := inv.G_nonneg; have iX0 := inv.X_nonneg
  have id' := inv.d_pos
  -- exponent inequalities
  have e1 : (st.R + η) + (st.B - st.G + η) + L.k xs + S.w xs ≤ E := by
    rw [hE]; linarith
  have e2 : (st.A - st.X + η) + (st.B - st.G + η) + L.k xs ≤ E := by
    rw [hE]; linarith
  have e3 : (st.R + ε + η) + (st.B - st.G + η) + L.k xs ≤ E := by
    rw [hE]; linarith
  have e4a : (st.A - st.X + η) + (S.w xs - st.G + η) + (st.B - S.w xs - L.k xs) +
      (L.k xs + L.k xs) ≤ E := by
    rw [hE]; linarith
  have e4b : (st.R + ε + η) + (S.w xs - st.G + η) + (st.B - S.w xs - L.k xs) +
      (L.k xs + L.k xs) ≤ E := by
    rw [hE]; linarith
  have e5 : (st.A + η) + (st.R + ε + η) + (L.k xs + L.k xs) ≤ E := by
    rw [hE]; linarith
  have e6 : (L.k xs + L.k xs) + (st.B - S.w xs - L.k xs) ≤ E := by
    rw [hE]; linarith
  -- abstract
  obtain ⟨a, had⟩ : ∃ x, x = sr2lvkpefSA S η N es := ⟨_, rfl⟩
  obtain ⟨b, hbd⟩ : ∃ x, x = sr2lvkpefSB S η N es := ⟨_, rfl⟩
  obtain ⟨i, hid⟩ : ∃ x, x = srExpSizeExact N ((S.st (es.map (srExchRate N))).A -
    (S.st (es.map (srExchRate N))).X + η) := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ x, x = srExpSizeExact N ((S.st (es.map (srExchRate N))).A + η) := ⟨_, rfl⟩
  obtain ⟨sw, hswd⟩ : ∃ x, x = srExpSizeExact N (S.w (es.map (srExchRate N))) := ⟨_, rfl⟩
  obtain ⟨nT, hnTd⟩ : ∃ x, x = 2 ^ (sr2lvkpGd L W N es).nK := ⟨_, rfl⟩
  obtain ⟨sm, hsd⟩ : ∃ x, x = 2 ^ ((sr2lvkpefG0 L W η N es).FF + (sr2lvkpefG0 L W η N es).FO) :=
    ⟨_, rfl⟩
  obtain ⟨pd, hpdd⟩ : ∃ x, x = 2 ^ ((sr2lvkpefG0 L W η N es).MF + (sr2lvkpefG0 L W η N es).MO) :=
    ⟨_, rfl⟩
  have eK : (sr2lvkpefG0 L W η N es).nK = (sr2lvkpGd L W N es).nK := rfl
  rw [eK, ← hnTd, ← hsd, ← hpdd, ← had, ← hbd, ← hid, ← hcd, ← hswd]
  replace fA : (a : ℝ) ≤ 1 * (N : ℝ) ^ ((st.R + η : ℚ) : ℝ) := by rw [had, one_mul]; exact fA
  replace fB : (b : ℝ) ≤ 1 * (N : ℝ) ^ ((st.B - st.G + η : ℚ) : ℝ) := by
    rw [hbd, one_mul]; exact fB
  replace fI : (i : ℝ) ≤ 1 * (N : ℝ) ^ ((st.A - st.X + η : ℚ) : ℝ) := by
    rw [hid, one_mul]; exact fI
  replace fCA : (c : ℝ) ≤ 1 * (N : ℝ) ^ ((st.A + η : ℚ) : ℝ) := by rw [hcd, one_mul]; exact fCA
  replace fW : (32 * sw : ℝ) ≤ 32 * (N : ℝ) ^ ((S.w xs : ℚ) : ℝ) := by
    rw [hswd]; exact mul_le_mul_of_nonneg_left fW (by norm_num)
  replace fT : (nT : ℝ) ≤ 1 * (N : ℝ) ^ ((L.k xs : ℚ) : ℝ) := by
    rw [hnTd, one_mul]; exact_mod_cast fT
  replace fS : (sm : ℝ) ≤ 1 * (N : ℝ) ^ (((st.B - S.w xs - L.k xs : ℚ)) : ℝ) := by
    rw [hsd, one_mul]; exact_mod_cast fS
  replace fP : (pd : ℝ) ≤ 2 ^ c0 * (N : ℝ) ^ (((st.R + ε : ℚ)) : ℝ) := by
    rw [hpdd]; exact_mod_cast fP
  have fSL : (SLb' : ℝ) ≤ cSL * (N : ℝ) ^ (((S.w xs - st.G + η : ℚ)) : ℝ) := by
    exact hSL
  have hRb : ((a + pd : ℕ) : ℝ) ≤ (1 + 2 ^ c0) * (N : ℝ) ^ ((st.R + ε + η : ℚ) : ℝ) := by
    rw [Nat.cast_add]
    have h1 := sr2lkrtaNb_mc hN1 (by norm_num) fA (show st.R + η ≤ st.R + ε + η by linarith)
    have h2 := sr2lkrtaNb_mc hN1 (by positivity) fP (show st.R + ε ≤ st.R + ε + η by linarith)
    linarith
  have z : ∀ x : ℚ, 0 ≤ (N : ℝ) ^ (x : ℝ) := fun x => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hc2 : (0 : ℝ) ≤ 1 + 2 ^ c0 := by positivity
  have pa : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have pb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have pi : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have pc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have pt : (0 : ℝ) ≤ nT := Nat.cast_nonneg _
  have ps : (0 : ℝ) ≤ sm := Nat.cast_nonneg _
  have pl : (0 : ℝ) ≤ SLb' := Nat.cast_nonneg _
  have prb : (0 : ℝ) ≤ ((a + pd : ℕ) : ℝ) := Nat.cast_nonneg _
  have psw : (0 : ℝ) ≤ 32 * sw := by positivity
  have hcS : (0 : ℝ) ≤ cSL := Nat.cast_nonneg _
  have fTT := sr2lkrtaNb_m2 hN1 (by positivity) pt (by norm_num) fT fT
  -- the terms
  have T1 : (a : ℝ) * b * nT * (32 * sw) ≤ 1 * 1 * 1 * 32 * (N : ℝ) ^ (E : ℝ) := by
    have h := sr2lkrtaNb_m2 hN1 (by positivity) psw (by norm_num) (sr2lkrtaNb_m2 hN1 (by positivity) pt (by norm_num)
      (sr2lkrtaNb_m2 hN1 (by positivity) pb (by norm_num) fA fB) fT) fW
    have := sr2lkrtaNb_mc hN1 (by norm_num) h e1
    linarith
  have T2 : (i : ℝ) * b * nT ≤ 1 * 1 * 1 * (N : ℝ) ^ (E : ℝ) := by
    have h := sr2lkrtaNb_m2 hN1 (by positivity) pt (by norm_num)
      (sr2lkrtaNb_m2 hN1 (by positivity) pb (by norm_num) fI fB) fT
    have := sr2lkrtaNb_mc hN1 (by norm_num) h e2
    linarith
  have T3 : ((a + pd : ℕ) : ℝ) * b * nT ≤ (1 + 2 ^ c0) * 1 * 1 * (N : ℝ) ^ (E : ℝ) := by
    have h := sr2lkrtaNb_m2 hN1 (by positivity) pt (by norm_num)
      (sr2lkrtaNb_m2 hN1 (by positivity) pb (by norm_num) hRb fB) fT
    exact sr2lkrtaNb_mc hN1 (by positivity) h e3
  have T4a : (i : ℝ) * SLb' * sm * (nT * nT) ≤ 1 * cSL * 1 * (1 * 1) * (N : ℝ) ^ (E : ℝ) := by
    have h := sr2lkrtaNb_m2 hN1 (by positivity) (by positivity) (by norm_num)
      (sr2lkrtaNb_m2 hN1 (by positivity) ps (by norm_num) (sr2lkrtaNb_m2 hN1 (by positivity) pl hcS fI fSL) fS) fTT
    have := sr2lkrtaNb_mc hN1 (by positivity) h e4a
    linarith
  have T4b : ((a + pd : ℕ) : ℝ) * SLb' * sm * (nT * nT) ≤
      (1 + 2 ^ c0) * cSL * 1 * (1 * 1) * (N : ℝ) ^ (E : ℝ) := by
    have h := sr2lkrtaNb_m2 hN1 (by positivity) (by positivity) (by norm_num)
      (sr2lkrtaNb_m2 hN1 (by positivity) ps (by norm_num) (sr2lkrtaNb_m2 hN1 (by positivity) pl hcS hRb fSL) fS) fTT
    exact sr2lkrtaNb_mc hN1 (by positivity) h e4b
  have T5 : (c : ℝ) * ((a + pd : ℕ) : ℝ) * (nT * nT) ≤ 1 * (1 + 2 ^ c0) * (1 * 1) *
      (N : ℝ) ^ (E : ℝ) := by
    have h := sr2lkrtaNb_m2 hN1 (by positivity) (by positivity) (by norm_num)
      (sr2lkrtaNb_m2 hN1 (by positivity) prb hc2 fCA hRb) fTT
    exact sr2lkrtaNb_mc hN1 (by positivity) h e5
  have T6 : (nT : ℝ) * nT * sm ≤ 1 * 1 * 1 * (N : ℝ) ^ (E : ℝ) := by
    have h := sr2lkrtaNb_m2 hN1 (by positivity) ps (by norm_num) fTT fS
    have := sr2lkrtaNb_mc hN1 (by norm_num) h e6
    linarith
  have hPE := z E
  have hsum : ((a * b * nT * (32 * sw) + i * b * nT + (a + pd) * b * nT +
      (i + (a + pd)) * SLb' * sm * (nT * nT) + c * (a + pd) * (nT * nT) +
      nT * nT * sm : ℕ) : ℝ) ≤ (40 + (1 + 2 ^ c0) * (3 + cSL) + cSL) * (N : ℝ) ^ (E : ℝ) := by
    push_cast at T3 T4b T5 ⊢
    nlinarith [T1, T2, T3, T4a, T4b, T5, T6]
  have hu4 : ((u N es ^ 4 : ℕ) : ℝ) ≤ ((sr2lvkpefLc L W η * (Nat.log2 N + 1) : ℕ) : ℝ) ^ 4 := by
    exact_mod_cast Nat.pow_le_pow_left hu' 4
  push_cast
  push_cast at hsum hu4
  have hS0 : (0 : ℝ) ≤ (a * b * nT * (32 * sw) + i * b * nT + (a + pd) * b * nT +
      (i + (a + pd)) * SLb' * sm * (nT * nT) + c * (a + pd) * (nT * nT) + nT * nT * sm) := by
    positivity
  calc (30000000 : ℝ) * (u N es : ℝ) ^ 4 * (a * b * nT * (32 * sw) + i * b * nT +
        (a + pd) * b * nT + (i + (a + pd)) * SLb' * sm * (nT * nT) + c * (a + pd) * (nT * nT) +
        nT * nT * sm)
      ≤ 30000000 * ((sr2lvkpefLc L W η : ℝ) * (Nat.log2 N + 1)) ^ 4 *
        ((40 + (1 + 2 ^ c0) * (3 + cSL) + cSL) * (N : ℝ) ^ (E : ℝ)) := by
        apply mul_le_mul _ hsum hS0 (by positivity)
        exact mul_le_mul_of_nonneg_left hu4 (by norm_num)
    _ = _ := by push_cast; ring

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
# S2a expansion and debit (`ModSr2StepCorrExp`)

Proves `sr2sc_expand_rate_done : type_of% @sr2sc_expand_rate`.

Program `[sr2xOutBody 1, sr2xMidBody 2, sr2xInnerBody]`, procedure `0`. The record loop reads the
views of the records from memory (`sr2xViewOf`); a record passing the full-order test
`x (x − 2^w) = 0` is a solution of `c.ti`, and records ↔ solutions is a bijection
(`sr2xe_bij`). Per record the debits are the `lPreAt` counts and name sums (`sr2xTot_Md`,
`sr2x_filter_count`), so the totals are `fCnt` / `fSum`; the time is
`O(nrec + Σ_sol |ePre| |lPre|) = O(nrec + redI w)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Views read from memory -/


/-- The view of record `t`, read from memory. -/
def sr2xViewOf (μ : ℕ → ℤ) (G : Sr2xHdr) (REC t : ℕ) : Sr2xView :=
  let eP := (μ (REC + 4 * t + 1)).toNat
  let j := (μ (REC + 4 * t + 2)).toNat
  let lP := (μ (REC + 4 * t + 3)).toNat
  let iv := (μ (G.E_I + eP)).toNat
  let elo := (μ (G.EP_OFF + eP)).toNat
  let llo := (μ (G.LP_OFF + lP)).toNat
  { eP := eP, j := j, lP := lP, iv := iv
    dv := (μ (G.E_D + eP)).toNat
    lv := (μ (G.L_VAL + lP)).toNat
    tv := (μ (G.T_TAB + iv * G.cJ + j)).toNat
    elo := elo, llo := llo
    elst := (List.range ((μ (G.EP_OFF + eP + 1)).toNat - elo)).map fun x =>
      ((μ (G.EP + 2 * (elo + x))).toNat, (μ (G.EP + 2 * (elo + x) + 1)).toNat)
    dl := (List.range ((μ (G.LP_OFF + lP + 1)).toNat - llo)).map fun q =>
      ((μ (G.LP + 4 * (llo + q) + 1)).toNat, (μ (G.LP + 4 * (llo + q) + 3)).toNat) }

/-- Pool codes read from memory. -/
def sr2xCdOf (μ : ℕ → ℤ) : ℕ → ℕ → ℕ := fun b g => (μ (b + g)).toNat

/-! ## 2. Generic helpers -/

/-- Records ↔ solutions. -/
theorem sr2xe_bij {κ : Type*} (n : ℕ) (fl : ℕ → Prop) [DecidablePred fl] (S : Finset κ)
    (sol : ∀ t, t < n → κ) (F : ℕ → ℤ) (G : κ → ℤ)
    (hF : ∀ t (ht : t < n), F t = if fl t then G (sol t ht) else 0)
    (hmem : ∀ t (ht : t < n), fl t → sol t ht ∈ S)
    (hinj : ∀ t1 (h1 : t1 < n) t2 (h2 : t2 < n), fl t1 → fl t2 → sol t1 h1 = sol t2 h2 → t1 = t2)
    (hsurj : ∀ s ∈ S, ∃ t, ∃ ht : t < n, fl t ∧ sol t ht = s) :
    ∑ t ∈ Finset.range n, F t = ∑ s ∈ S, G s := by
  classical
  have h1 : ∑ t ∈ Finset.range n, F t = ∑ t ∈ (Finset.range n).filter fl, F t := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t ht
    by_cases h : fl t <;> simp [hF t (Finset.mem_range.1 ht), h]
  rw [h1]
  refine Finset.sum_bij (fun t ht => sol t (Finset.mem_range.1 (Finset.mem_filter.1 ht).1))
    ?_ ?_ ?_ ?_
  · intro t ht
    exact hmem _ _ (Finset.mem_filter.1 ht).2
  · intro t1 h1 t2 h2 he
    exact hinj _ _ _ _ (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2 he
  · intro s hs
    obtain ⟨t, ht, hf, rfl⟩ := hsurj s hs
    exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_range.2 ht, hf⟩, rfl⟩
  · intro t ht
    rw [hF t _, if_pos (Finset.mem_filter.1 ht).2]

theorem sr2xe_words_length (recs : List (ℕ × ℕ × ℕ × ℕ)) :
    (sr2scRecWords recs).length = 4 * recs.length := by
  induction recs with
  | nil => simp [sr2scRecWords]
  | cons r rs ih =>
    simp only [sr2scRecWords, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    rw [ih]; ring

/-- The words of record `t`. -/
theorem sr2xe_seg {μ : ℕ → ℤ} : ∀ (recs : List (ℕ × ℕ × ℕ × ℕ)) (REC : ℕ),
    Seg μ REC (sr2scRecWords recs) → ∀ t (ht : t < recs.length),
      μ (REC + 4 * t) = ((recs[t]).1 : ℤ) ∧ μ (REC + 4 * t + 1) = ((recs[t]).2.1 : ℤ) ∧
      μ (REC + 4 * t + 2) = ((recs[t]).2.2.1 : ℤ) ∧ μ (REC + 4 * t + 3) = ((recs[t]).2.2.2 : ℤ)
  | [], _, _, t, ht => by simp at ht
  | r :: rs, REC, hs, t, ht => by
    have hw : sr2scRecWords (r :: rs) =
        [(r.1 : ℤ), (r.2.1 : ℤ), (r.2.2.1 : ℤ), (r.2.2.2 : ℤ)] ++ sr2scRecWords rs := by
      simp [sr2scRecWords, List.flatMap_cons]
    rw [hw] at hs
    have hl := sr2xe_words_length rs
    cases t with
    | zero =>
      have e0 := hs 0 (by simp)
      have e1 := hs 1 (by simp)
      have e2 := hs 2 (by simp)
      have e3 := hs 3 (by simp)
      rw [List.getElem_append_left (by simp)] at e0 e1 e2 e3
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, add_zero] at e0 e1 e2 e3
      simp only [mul_zero, add_zero, List.getElem_cons_zero]
      exact ⟨e0, e1, e2, e3⟩
    | succ t =>
      have hs' : Seg μ (REC + 4) (sr2scRecWords rs) := by
        intro i hi
        have := hs (4 + i) (by simp; omega)
        rw [List.getElem_append_right (by simp)] at this
        simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left] at this
        rw [← this]; congr 1; ring
      have ht' : t < rs.length := by simp at ht; omega
      obtain ⟨a0, a1, a2, a3⟩ := sr2xe_seg rs (REC + 4) hs' t ht'
      simp only [List.getElem_cons_succ]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← a0]; congr 1; ring
      · rw [← a1]; congr 1; ring
      · rw [← a2]; congr 1; ring
      · rw [← a3]; congr 1; ring

theorem sr2xe_toNat {z : ℤ} {n : ℕ} (h : z = n) : z.toNat = n := by rw [h, Int.toNat_natCast]

/-- The full-order test. -/
theorem sr2xe_full {w : ℕ} (d l T : ZMod (2 ^ w)) :
    ((d.val : ℤ) + l.val - T.val) * ((d.val : ℤ) + l.val - T.val - ((2 ^ w : ℕ) : ℤ)) = 0 ↔
      d + l = T := by
  have hd := ZMod.val_lt d
  have hl := ZMod.val_lt l
  have hT := ZMod.val_lt T
  rw [← (ZMod.val_injective _).eq_iff, ZMod.val_add, mul_eq_zero]
  by_cases h : d.val + l.val < 2 ^ w
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- Full records. -/
def Sr2xView.full (V : Sr2xView) (Q : ℕ) : Prop :=
  ((V.dv : ℤ) + V.lv - V.tv) * ((V.dv : ℤ) + V.lv - V.tv - Q) = 0

instance (V : Sr2xView) (Q : ℕ) : Decidable (V.full Q) := by unfold Sr2xView.full; infer_instance

theorem sr2xTot_Ds {BUCKETS nP nReads Q : ℕ} {cd : ℕ → ℕ → ℕ} {V : Sr2xView}
    (hp : ∀ e ∈ V.elst, e.1 < nReads) (ha : ∀ e ∈ V.elst, ∀ q ∈ V.dl, cd q.2 e.2 ≤ nP)
    {p a : ℕ} (hpn : p < nReads) (han : a < nP) :
    sr2xTot (sr2xDs BUCKETS nP Q cd V) (BUCKETS + 3 * (p * nP + a)) = 0 ∧
    sr2xTot (sr2xDs BUCKETS nP Q cd V) (BUCKETS + 3 * (p * nP + a) + 1) =
      (if V.full Q then sr2xCnt V.elst V.dl cd p a else 0) ∧
    sr2xTot (sr2xDs BUCKETS nP Q cd V) (BUCKETS + 3 * (p * nP + a) + 2) =
      (if V.full Q then sr2xSum V.elst V.dl cd p a else 0) := by
  obtain ⟨t0, t1, t2⟩ := sr2xTot_Md (BUCKETS := BUCKETS) hp ha hpn han
  unfold sr2xDs
  by_cases hf : V.full Q
  · by_cases hdl : 0 < V.dl.length
    · rw [if_pos (show V.ok Q from ⟨hf, hdl⟩), if_pos hf, if_pos hf]
      exact ⟨t0, t1, t2⟩
    · have h0 : V.dl = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [if_neg (show ¬ V.ok Q from fun h => hdl h.2), if_pos hf, if_pos hf]
      simp [sr2xCnt, sr2xSum, h0]
  · rw [if_neg (show ¬ V.ok Q from fun h => hf h.1), if_neg hf, if_neg hf]
    simp

theorem sr2xTot_All (BUCKETS nP Q : ℕ) (cd : ℕ → ℕ → ℕ) (V : ℕ → Sr2xView) (n x : ℕ) :
    sr2xTot (sr2xAll BUCKETS nP Q cd V n) x =
      ∑ t ∈ Finset.range n, sr2xTot (sr2xDs BUCKETS nP Q cd (V t)) x := by
  induction n with
  | zero => simp [sr2xAll]
  | succ n ih => rw [sr2xAll_succ, sr2xTot_append, ih, Finset.sum_range_succ]

theorem sr2xAll_form {BUCKETS nP Q nReads n : ℕ} {cd : ℕ → ℕ → ℕ} {V : ℕ → Sr2xView}
    (hV : ∀ t < n, (∀ e ∈ (V t).elst, e.1 < nReads) ∧
      ∀ e ∈ (V t).elst, ∀ q ∈ (V t).dl, cd q.2 e.2 ≤ nP)
    {d : ℕ × ℤ} (hd : d ∈ sr2xAll BUCKETS nP Q cd V n) :
    0 ≤ d.2 ∧ ∃ p < nReads, ∃ a < nP, d.1 = BUCKETS + 3 * (p * nP + a) + 1 ∨
      d.1 = BUCKETS + 3 * (p * nP + a) + 2 := by
  simp only [sr2xAll, List.mem_flatMap, List.mem_range] at hd
  obtain ⟨t, ht, hd⟩ := hd
  unfold sr2xDs at hd
  split_ifs at hd
  · simp only [sr2xMd, List.mem_flatMap] at hd
    obtain ⟨e, he, hd⟩ := hd
    simp only [sr2xIn, List.mem_flatMap] at hd
    obtain ⟨q, hq, hd⟩ := hd
    simp only [sr2xL, List.mem_map] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    have hc := (hV t ht).2 e he q' hq'
    have hpe := (hV t ht).1 e he
    unfold sr2xOne at hd
    split_ifs at hd with h0
    · simp at hd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      have h0' : cd q'.2 e.2 ≠ 0 := h0
      refine ⟨by rcases hd with rfl | rfl <;> simp, e.1, hpe, cd q'.2 e.2 - 1, by omega, ?_⟩
      rcases hd with rfl | rfl
      · left; ring
      · right; ring
  · simp at hd

/-- `redI` at full order is the product over the solutions. -/
theorem sr2xe_redI_full {numR numJ w nP : ℕ} (c : Sr2Tup numR numJ w nP) :
    c.redI w le_rfl = ∑ s ∈ srListSols c.ti, (c.ePre s.v s.i s.d).card * (c.lPre s.v s.j s.l).card := by
  unfold Sr2Tup.redI srListSols
  have hr : ∀ x : ZMod (2 ^ w), reduceMod (le_refl w) x = x := by
    intro x; rw [sr2scl_reduceMod_eq, ZMod.natCast_zmod_val]
  simp only [hr]

theorem sr2xe_prod_pos : ∀ ps : List ℕ, 1 ≤ (ps.map (· + 1)).prod
  | [] => by simp
  | p :: ps => by
    simp only [List.map_cons, List.prod_cons]
    have := sr2xe_prod_pos ps
    nlinarith

theorem sr2xe_getD_le : ∀ (ps : List ℕ) (i : ℕ), ps.getD i 0 + 1 ≤ (ps.map (· + 1)).prod
  | [], i => by simp
  | p :: ps, 0 => by
    simp only [List.getD_cons_zero, List.map_cons, List.prod_cons]
    have := sr2xe_prod_pos ps
    nlinarith
  | p :: ps, i + 1 => by
    simp only [List.getD_cons_succ, List.map_cons, List.prod_cons]
    have := sr2xe_getD_le ps i
    nlinarith

/-- Need: word `4 Q² + nrec + 16`, no cells, two call levels. -/
def sr2xNeed (ps : List ℕ) : Need :=
  { word := 4 * (ps.getD 0 0) ^ 2 + ps.getD 3 0 + 16, cells := 0, depth := 2 }

theorem sr2xNeed_poly : PolyNeedN sr2xNeed := by
  refine ⟨5, 2, fun ps => ?_⟩
  have h0 := sr2xe_getD_le ps 0
  have h3 := sr2xe_getD_le ps 3
  have h1 := sr2xe_prod_pos ps
  set X := (ps.map (· + 1)).prod
  have hb : polyBound 5 2 ps = 32 * X ^ 2 := by simp only [polyBound, X]; ring
  rw [hb]
  simp only [sr2xNeed]
  refine ⟨?_, by positivity, by nlinarith⟩
  have : ps.getD 0 0 ≤ X := by omega
  have : (ps.getD 0 0) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left this 2
  nlinarith

/-! ## 3. One record -/

section Rec

variable {numR numJ w nP : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The view of one solving record.** -/
theorem sr2xe_rec {c : Sr2Tup numR numJ w nP} {μ μ0 : ℕ → ℤ}
    {BND SP : ℕ} (hreg : ∀ a (n : ℕ), μ0 a = n → BND ≤ a ∧ a < SP)
    (hval : ∀ a (n : ℕ), μ0 a = n → μ a = n)
    (csr : SrListCsr c.ti μ0) {EP_OFF EP LP_OFF LP : ℕ} {epOff lpOff : ℕ → ℕ}
    (hepOff : ∀ p ≤ csr.eOff c.cR, μ0 (EP_OFF + p) = (epOff p : ℤ))
    (hep : ∀ (ρ : Fin c.cR) (p : ℕ), csr.eOff ρ.val ≤ p → p < csr.eOff (ρ.val + 1) →
      epOff p ≤ epOff (p + 1) ∧
      ∃ lst : List (ℕ × ℕ), lst.Nodup ∧ lst.toFinset = c.ePre ρ (csr.eI p) (csr.eD p) ∧
        lst.length = epOff (p + 1) - epOff p ∧
        Sr2PreSeg μ0 EP 2 (epOff p) (lst.map fun q => [(q.1 : ℤ), (q.2 : ℤ)]))
    (hlpOff : ∀ p ≤ csr.lOff (c.cR * c.cJ), μ0 (LP_OFF + p) = (lpOff p : ℤ))
    (hlp : ∀ (ρ : Fin c.cR) (j' : Fin c.cJ) (p : ℕ), csr.lOff (ρ.val * c.cJ + j'.val) ≤ p →
      p < csr.lOff (ρ.val * c.cJ + j'.val + 1) →
      lpOff p ≤ lpOff (p + 1) ∧
      ∃ (l : ZMod (2 ^ w)) (lst : List ((Fin numR × Fin numJ × ZMod (2 ^ w)) × ℕ)),
        μ0 (csr.L_VAL + p) = (l.val : ℤ) ∧ (lst.map Prod.fst).Nodup ∧
        (lst.map Prod.fst).toFinset = c.lPre ρ j' l ∧
        lst.length = lpOff (p + 1) - lpOff p ∧
        Sr2PreSeg μ0 LP 4 (lpOff p) (lst.map fun q =>
          [(q.1.1.val : ℤ), (q.1.2.1.val : ℤ), (q.1.2.2.val : ℤ), (q.2 : ℤ)]) ∧
        ∀ q ∈ lst, ∀ g, (∃ (i' : Fin c.cI) (e : ZMod (2 ^ w)), ∃ x ∈ c.ePre ρ i' e, x.2 = g) →
          μ0 (q.2 + g) = (((c.rpool (q.1.1, q.1.2.1) g).elim 0 fun a => a.val + 1 : ℕ) : ℤ))
    {nReads : ℕ} (hePre : ∀ ρ i' e, ∀ q ∈ c.ePre ρ i' e, q.1 < nReads)
    {REC t : ℕ} {r : ℕ × ℕ × ℕ × ℕ}
    (hr1 : μ (REC + 4 * t + 1) = r.2.1) (hr2 : μ (REC + 4 * t + 2) = r.2.2.1)
    (hr3 : μ (REC + 4 * t + 3) = r.2.2.2) (hrB : BND ≤ REC + 4 * t)
    (hrS : REC + 4 * t + 4 ≤ SP)
    (ha : r.1 < c.cR) (hb : r.2.2.1 < c.cJ)
    (c1 : csr.eOff r.1 ≤ r.2.1) (c2 : r.2.1 < csr.eOff (r.1 + 1))
    (c2' : r.2.1 < csr.eOff c.cR)
    (c3 : csr.lOff (r.1 * c.cJ + r.2.2.1) ≤ r.2.2.2)
    (c4 : r.2.2.2 < csr.lOff (r.1 * c.cJ + r.2.2.1 + 1))
    (c4' : r.2.2.2 < csr.lOff (c.cR * c.cJ)) :
    ∃ (l : ZMod (2 ^ w)) (lstE : List (ℕ × ℕ))
      (lstL : List ((Fin numR × Fin numJ × ZMod (2 ^ w)) × ℕ)),
      Sr2xViewOK μ (Sr2xHdr.mk csr.T_TAB csr.E_I csr.E_D csr.L_VAL c.cJ EP_OFF EP LP_OFF LP)
        REC t (2 ^ w) nP nReads BND SP (sr2xCdOf μ)
        (sr2xViewOf μ (Sr2xHdr.mk csr.T_TAB csr.E_I csr.E_D csr.L_VAL c.cJ EP_OFF EP LP_OFF LP)
          REC t) ∧
      μ0 (csr.L_VAL + r.2.2.2) = (l.val : ℤ) ∧
      (sr2xViewOf μ (Sr2xHdr.mk csr.T_TAB csr.E_I csr.E_D csr.L_VAL c.cJ EP_OFF EP LP_OFF LP)
          REC t).dv = (csr.eD r.2.1).val ∧
      (sr2xViewOf μ (Sr2xHdr.mk csr.T_TAB csr.E_I csr.E_D csr.L_VAL c.cJ EP_OFF EP LP_OFF LP)
          REC t).lv = l.val ∧
      (sr2xViewOf μ (Sr2xHdr.mk csr.T_TAB csr.E_I csr.E_D csr.L_VAL c.cJ EP_OFF EP LP_OFF LP)
          REC t).tv = (c.ti.T (csr.eI r.2.1) ⟨r.2.2.1, hb⟩).val ∧
      (sr2xViewOf μ (Sr2xHdr.mk csr.T_TAB csr.E_I csr.E_D csr.L_VAL c.cJ EP_OFF EP LP_OFF LP)
          REC t).elst = lstE ∧ lstE.Nodup ∧
      lstE.toFinset = c.ePre ⟨r.1, ha⟩ (csr.eI r.2.1) (csr.eD r.2.1) ∧
      (sr2xViewOf μ (Sr2xHdr.mk csr.T_TAB csr.E_I csr.E_D csr.L_VAL c.cJ EP_OFF EP LP_OFF LP)
          REC t).dl = lstL.map (fun q => (q.1.2.1.val, q.2)) ∧
      (lstL.map Prod.fst).Nodup ∧
      (lstL.map Prod.fst).toFinset = c.lPre ⟨r.1, ha⟩ ⟨r.2.2.1, hb⟩ l ∧
      ∀ q ∈ lstL, ∀ e ∈ lstE, sr2xCdOf μ q.2 e.2 = sr2xCode (c.rpool (q.1.1, q.1.2.1) e.2) := by
  set G := Sr2xHdr.mk csr.T_TAB csr.E_I csr.E_D csr.L_VAL c.cJ EP_OFF EP LP_OFF LP with hG
  set V := sr2xViewOf μ G REC t with hV
  set p := r.2.1 with hp
  set P := r.2.2.2 with hP
  set ρ : Fin c.cR := ⟨r.1, ha⟩ with hρ
  set j' : Fin c.cJ := ⟨r.2.2.1, hb⟩ with hj'
  have vEP : V.eP = p := sr2xe_toNat hr1
  have vJ : V.j = r.2.2.1 := sr2xe_toNat hr2
  have vLP : V.lP = P := sr2xe_toNat hr3
  obtain ⟨mI, mD⟩ := csr.he_mem p c2'
  have mI' := hval _ _ mI
  have mD' := hval _ _ mD
  have vIV : V.iv = (csr.eI p).val := by
    show (μ (csr.E_I + V.eP)).toNat = _
    rw [vEP]; exact sr2xe_toNat mI'
  have vDV : V.dv = (csr.eD p).val := by
    show (μ (csr.E_D + V.eP)).toNat = _
    rw [vEP]; exact sr2xe_toNat mD'
  obtain ⟨hlpm, l, lstL, hl, hndL, hsetL, hlenL, hsegL, htab⟩ := hlp ρ j' P c3 c4
  have hl' := hval _ _ hl
  have vLV : V.lv = l.val := by
    show (μ (csr.L_VAL + V.lP)).toNat = _
    rw [vLP]; exact sr2xe_toNat hl'
  have mT := csr.hT (csr.eI p) j'
  have mT' := hval _ _ mT
  have vTV : V.tv = (c.ti.T (csr.eI p) j').val := by
    show (μ (csr.T_TAB + V.iv * c.cJ + V.j)).toNat = _
    rw [vIV, vJ]; exact sr2xe_toNat mT'
  obtain ⟨hepm, lstE, hndE, hsetE, hlenE, hsegE⟩ := hep ρ p c1 c2
  have mE0 := hepOff p c2'.le
  have mE1 := hepOff (p + 1) c2'
  have mL0 := hlpOff P c4'.le
  have mL1 := hlpOff (P + 1) c4'
  have mE0' := hval _ _ mE0
  have mE1' := hval _ _ mE1
  have mL0' := hval _ _ mL0
  have mL1' := hval _ _ mL1
  simp only [← add_assoc] at mE1 mE1' mL1 mL1'
  have vELO : V.elo = epOff p := by
    show (μ (EP_OFF + V.eP)).toNat = _
    rw [vEP]; exact sr2xe_toNat mE0'
  have vLLO : V.llo = lpOff P := by
    show (μ (LP_OFF + V.lP)).toNat = _
    rw [vLP]; exact sr2xe_toNat mL0'
  -- the read entries
  have hsegE' : ∀ x (hx : x < lstE.length),
      μ0 (EP + 2 * (epOff p + x)) = ((lstE[x]).1 : ℤ) ∧
      μ0 (EP + 2 * (epOff p + x) + 1) = ((lstE[x]).2 : ℤ) := by
    intro x hx
    have a0 := hsegE x (by simpa using hx) 0 (by simp)
    have a1 := hsegE x (by simpa using hx) 1 (by simp)
    simp only [List.getElem_map, add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at a0 a1
    exact ⟨a0, a1⟩
  have vEL : V.elst = lstE := by
    show (List.range ((μ (EP_OFF + V.eP + 1)).toNat - V.elo)).map (fun x =>
      ((μ (EP + 2 * (V.elo + x))).toNat, (μ (EP + 2 * (V.elo + x) + 1)).toNat)) = lstE
    rw [vEP, vELO, sr2xe_toNat mE1', ← hlenE]
    apply List.ext_getElem (by simp)
    intro x h1 h2
    obtain ⟨a0, a1⟩ := hsegE' x h2
    simp only [List.getElem_map, List.getElem_range]
    rw [sr2xe_toNat (hval _ _ a0), sr2xe_toNat (hval _ _ a1)]
  -- the donor entries
  have hsegL' : ∀ q (hq : q < lstL.length),
      μ0 (LP + 4 * (lpOff P + q) + 1) = ((lstL[q]).1.2.1.val : ℤ) ∧
      μ0 (LP + 4 * (lpOff P + q) + 3) = ((lstL[q]).2 : ℤ) ∧
      μ0 (LP + 4 * (lpOff P + q)) = ((lstL[q]).1.1.val : ℤ) := by
    intro q hq
    have a1 := hsegL q (by simpa using hq) 1 (by simp)
    have a3 := hsegL q (by simpa using hq) 3 (by simp)
    have a0 := hsegL q (by simpa using hq) 0 (by simp)
    simp only [List.getElem_map, add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at a0 a1 a3
    exact ⟨a1, a3, a0⟩
  have vDL : V.dl = lstL.map (fun q => (q.1.2.1.val, q.2)) := by
    show (List.range ((μ (LP_OFF + V.lP + 1)).toNat - V.llo)).map (fun q =>
      ((μ (LP + 4 * (V.llo + q) + 1)).toNat, (μ (LP + 4 * (V.llo + q) + 3)).toNat)) = _
    rw [vLP, vLLO, sr2xe_toNat mL1', ← hlenL]
    apply List.ext_getElem (by simp)
    intro x h1 h2
    obtain ⟨a1, a3, -⟩ := hsegL' x (by simpa using h2)
    simp only [List.getElem_map, List.getElem_range]
    rw [sr2xe_toNat (hval _ _ a1), sr2xe_toNat (hval _ _ a3)]
  -- the table
  have htab' : ∀ q ∈ lstL, ∀ e ∈ lstE,
      μ0 (q.2 + e.2) = (sr2xCode (c.rpool (q.1.1, q.1.2.1) e.2) : ℤ) := by
    intro q hq e he
    have hx : e ∈ c.ePre ρ (csr.eI p) (csr.eD p) := by
      rw [← hsetE]; exact List.mem_toFinset.2 he
    exact htab q hq e.2 ⟨csr.eI p, csr.eD p, e, hx, rfl⟩
  have hcdv : ∀ q ∈ lstL, ∀ e ∈ lstE, sr2xCdOf μ q.2 e.2 = sr2xCode (c.rpool (q.1.1, q.1.2.1) e.2) :=
    fun q hq e he => sr2xe_toNat (hval _ _ (htab' q hq e he))
  refine ⟨l, lstE, lstL, ?_, hl, vDV, vLV, vTV, vEL, hndE, hsetE, vDL, hndL, hsetL, hcdv⟩
  have hlenDL : V.dl.length = lstL.length := by rw [vDL, List.length_map]
  have hlenEL : V.elst.length = lstE.length := by rw [vEL]
  exact {
    rec1 := by rw [vEP]; exact hr1
    rec2 := by rw [vJ]; exact hr2
    rec3 := by rw [vLP]; exact hr3
    recB := hrB
    recS := hrS
    iv := by show μ (csr.E_I + V.eP) = V.iv; rw [vEP, vIV]; exact mI'
    dv := by show μ (csr.E_D + V.eP) = V.dv; rw [vEP, vDV]; exact mD'
    lv := by show μ (csr.L_VAL + V.lP) = V.lv; rw [vLP, vLV]; exact hl'
    tv := by show μ (csr.T_TAB + V.iv * c.cJ + V.j) = V.tv; rw [vIV, vJ, vTV]; exact mT'
    dQ := by rw [vDV]; exact ZMod.val_lt _
    lQ := by rw [vLV]; exact ZMod.val_lt _
    tQ := by rw [vTV]; exact ZMod.val_lt _
    rdB := by
      show BND ≤ csr.E_I + V.eP ∧ BND ≤ csr.E_D + V.eP ∧ BND ≤ csr.L_VAL + V.lP ∧
        BND ≤ csr.T_TAB + V.iv * c.cJ + V.j ∧ BND ≤ EP_OFF + V.eP ∧ BND ≤ LP_OFF + V.lP
      rw [vEP, vLP, vIV, vJ]
      exact ⟨(hreg _ _ mI).1, (hreg _ _ mD).1, (hreg _ _ hl).1, (hreg _ _ mT).1,
        (hreg _ _ mE0).1, (hreg _ _ mL0).1⟩
    rdS := by
      show csr.E_I + V.eP < SP ∧ csr.E_D + V.eP < SP ∧ csr.L_VAL + V.lP < SP ∧
        csr.T_TAB + V.iv * c.cJ + V.j < SP ∧ EP_OFF + V.eP + 1 < SP ∧ LP_OFF + V.lP + 1 < SP
      rw [vEP, vLP, vIV, vJ]
      exact ⟨(hreg _ _ mI).2, (hreg _ _ mD).2, (hreg _ _ hl).2, (hreg _ _ mT).2,
        (hreg _ _ mE1).2, (hreg _ _ mL1).2⟩
    elo := by show μ (EP_OFF + V.eP) = V.elo; rw [vEP, vELO]; exact mE0'
    ehi := by
      show μ (EP_OFF + V.eP + 1) = ((V.elo + V.elst.length : ℕ) : ℤ)
      rw [vEP, vELO, hlenEL, hlenE, Nat.add_sub_cancel' hepm]; exact mE1'
    llo := by show μ (LP_OFF + V.lP) = V.llo; rw [vLP, vLLO]; exact mL0'
    lhi := by
      show μ (LP_OFF + V.lP + 1) = ((V.llo + V.dl.length : ℕ) : ℤ)
      rw [vLP, vLLO, hlenDL, hlenL, Nat.add_sub_cancel' hlpm]; exact mL1'
    segE := fun x hx => by
      have hx' : x < lstE.length := hlenEL ▸ hx
      have hg : V.elst[x] = lstE[x] := List.getElem_of_eq vEL hx
      show μ (EP + 2 * (V.elo + x)) = _ ∧ μ (EP + 2 * (V.elo + x) + 1) = _
      rw [hg, vELO]
      exact ⟨hval _ _ (hsegE' x hx').1, hval _ _ (hsegE' x hx').2⟩
    segL := fun q hq => by
      have hq' : q < lstL.length := hlenDL ▸ hq
      have hg : V.dl[q] = (lstL[q].1.2.1.val, lstL[q].2) := by
        rw [List.getElem_of_eq vDL hq, List.getElem_map]
      show μ (LP + 4 * (V.llo + q) + 1) = _ ∧ μ (LP + 4 * (V.llo + q) + 3) = _
      rw [hg, vLLO]
      exact ⟨hval _ _ (hsegL' q hq').1, hval _ _ (hsegL' q hq').2.1⟩
    hp := fun e he => by
      rw [vEL] at he
      exact hePre ρ _ _ e (hsetE ▸ List.mem_toFinset.2 he)
    hcd := fun e he q hq => by
      rw [vEL] at he
      rw [vDL] at hq
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      have h := htab' q' hq' e he
      refine ⟨?_, ?_, (hreg _ _ h).1, (hreg _ _ h).2⟩
      · rw [hcdv q' hq' e he]; exact hval _ _ h
      · rw [hcdv q' hq' e he]; exact sr2xCode_le _
    belE := fun x hx => by
      have hx' : x < lstE.length := hlenEL ▸ hx
      show BND ≤ EP + 2 * (V.elo + x)
      rw [vELO]
      exact (hreg _ _ (hsegE' x hx').1).1
    belL := fun h => by
      have h0 : 0 < lstL.length := hlenDL ▸ h
      show BND ≤ LP + 4 * V.llo
      rw [vLLO]
      have := (hreg _ _ (hsegL' 0 h0).2.2).1
      simpa using this
    spE := fun x hx => by
      have hx' : x < lstE.length := hlenEL ▸ hx
      show EP + 2 * (V.elo + x) + 1 < SP
      rw [vELO]
      exact (hreg _ _ (hsegE' x hx').2).2
    spL := fun h => by
      have h0 : 0 < lstL.length := hlenDL ▸ h
      show LP + 4 * (V.llo + V.dl.length) ≤ SP
      rw [vLLO, hlenDL]
      have := (hreg _ _ (hsegL' (lstL.length - 1) (by omega)).2.1).2
      have e : lstL.length - 1 + 1 = lstL.length := by omega
      omega }

/-- Counts and name sums of one solving record. -/
theorem sr2xe_cnt {c : Sr2Tup numR numJ w nP} {ρ : Fin c.cR} {i : Fin c.cI} {d : ZMod (2 ^ w)}
    {j' : Fin c.cJ} {l : ZMod (2 ^ w)} {lstE : List (ℕ × ℕ)}
    {lstL : List ((Fin numR × Fin numJ × ZMod (2 ^ w)) × ℕ)} {cd : ℕ → ℕ → ℕ}
    (hndE : lstE.Nodup) (hsetE : lstE.toFinset = c.ePre ρ i d)
    (hndL : (lstL.map Prod.fst).Nodup) (hsetL : (lstL.map Prod.fst).toFinset = c.lPre ρ j' l)
    (hcd : ∀ q ∈ lstL, ∀ e ∈ lstE, cd q.2 e.2 = sr2xCode (c.rpool (q.1.1, q.1.2.1) e.2))
    (p : ℕ) (a : Fin nP) :
    sr2xCnt lstE (lstL.map fun q => (q.1.2.1.val, q.2)) cd p a.val =
      ∑ e ∈ c.ePre ρ i d, (if e.1 = p then ((c.lPreAt ρ j' l e.2 a).card : ℤ) else 0) ∧
    sr2xSum lstE (lstL.map fun q => (q.1.2.1.val, q.2)) cd p a.val =
      ∑ e ∈ c.ePre ρ i d,
        (if e.1 = p then ∑ q ∈ c.lPreAt ρ j' l e.2 a, (q.2.1.val : ℤ) else 0) := by
  have key := fun e (he : e ∈ lstE) => sr2x_filter_count lstL (c.lPre ρ j' l) hndL hsetL
    (fun D => c.rpool (D.1, D.2.1) e.2) (fun D => D.2.1.val) cd e.2 a (fun q hq => hcd q hq e he)
  unfold sr2xCnt sr2xSum
  rw [← hsetE, List.sum_toFinset _ hndE, List.sum_toFinset _ hndE]
  constructor
  · congr 1
    apply List.map_congr_left
    intro e he
    split_ifs
    · exact (key e he).1
    · rfl
  · congr 1
    apply List.map_congr_left
    intro e he
    split_ifs
    · exact (key e he).2
    · rfl

end Rec

/-! ## 4. The expansion -/

set_option maxHeartbeats 8000000 in
theorem sr2sc_expand_rate_done : stub_pi% @sr2sc_expand_rate.stmt := by
  refine ⟨[sr2xOutBody 1, sr2xMidBody 2, sr2xInnerBody], 0, sr2xNeed, 200, sr2xNeed_poly, ?_⟩
  intro R lim dp numR numJ w nP c μ nReads BUCKETS H TUP TEND REC SCR w' hw recs hat hTH hHT
    hePre hBT hTR hnd hrec hseg hword hRS hneed
  classical
  obtain ⟨hNw, hNc, hNs, hNd⟩ := hneed
  simp only [sr2xNeed, List.getD_cons_zero, List.getD_cons_succ] at hNw hNc hNd
  push_cast at hNw
  have hSP : REC + 4 * recs.length ≤ lim.space := by omega
  -- the region memory
  let μ0 : ℕ → ℤ := fun a => if TUP ≤ a ∧ a < TEND then μ a else -1
  have hag : ∀ a, TUP ≤ a → a < TEND → μ0 a = μ a := fun a h1 h2 => by simp [μ0, h1, h2]
  have hin : ∀ a (m : ℕ), μ0 a = m → TUP ≤ a ∧ a < TEND := by
    intro a m h
    by_contra hc
    have : μ0 a = -1 := by simp [μ0, hc]
    omega
  have hval : ∀ a (m : ℕ), μ0 a = m → μ a = m := fun a m h => by
    have := hin a m h
    rw [← hag a this.1 this.2]
    exact h
  have hreg : ∀ a (m : ℕ), μ0 a = m → BUCKETS + 3 * (nReads * nP) ≤ a ∧ a < lim.space :=
    fun a m h => by have := hin a m h; omega
  obtain ⟨csr, EP_OFF, EP, LP_OFF, LP, SIG, epOff, lpOff, -, -, -, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, h13, -, -, -, hepOff, hep, hlpOff, hlp⟩ := hat μ0 hag
  have hHd : ∀ k < 16, μ (H + k) = μ0 (H + k) := fun k hk => (hag _ (by omega) (by omega)).symm
  have hmonoE : ∀ v k, v + k ≤ c.cR → csr.eOff v ≤ csr.eOff (v + k) := by
    intro v k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro h
      exact (ih (by omega)).trans (csr.heOff_mono _ (by omega))
  have hmonoL : ∀ i k, i + k ≤ c.cR * c.cJ → csr.lOff i ≤ csr.lOff (i + k) := by
    intro i k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro h
      exact (ih (by omega)).trans (csr.hlOff_mono _ (by omega))
  have hS := sr2xe_seg recs REC hseg
  -- the facts of a record
  have hR : ∀ t (ht : t < recs.length), ∃ (ha : recs[t].1 < c.cR) (hb : recs[t].2.2.1 < c.cJ),
      csr.eOff recs[t].1 ≤ recs[t].2.1 ∧ recs[t].2.1 < csr.eOff (recs[t].1 + 1) ∧
      recs[t].2.1 < csr.eOff c.cR ∧
      csr.lOff (recs[t].1 * c.cJ + recs[t].2.2.1) ≤ recs[t].2.2.2 ∧
      recs[t].2.2.2 < csr.lOff (recs[t].1 * c.cJ + recs[t].2.2.1 + 1) ∧
      recs[t].2.2.2 < csr.lOff (c.cR * c.cJ) := by
    intro t ht
    obtain ⟨ha, hb, hc1, hc2, hc3, hc4, -⟩ := (hrec recs[t]).1 (List.getElem_mem ht)
    have hidx : recs[t].1 * c.cJ + recs[t].2.2.1 + 1 ≤ c.cR * c.cJ := by
      have : (recs[t].1 + 1) * c.cJ ≤ c.cR * c.cJ := Nat.mul_le_mul_right _ ha
      nlinarith
    rw [hHd 5 (by norm_num), h5] at hc1 hc2
    rw [hHd 8 (by norm_num), h8] at hc3 hc4
    simp only [Int.toNat_natCast] at hc1 hc2 hc3 hc4
    rw [hval _ _ (csr.heOff_mem _ ha.le)] at hc1
    have q2 := hval _ _ (csr.heOff_mem (recs[t].1 + 1) ha)
    have q3 := hval _ _ (csr.hlOff_mem (recs[t].1 * c.cJ + recs[t].2.2.1) (by omega))
    have q4 := hval _ _ (csr.hlOff_mem _ hidx)
    simp only [← add_assoc] at q2 q3 q4
    rw [q2] at hc2
    rw [q3] at hc3
    rw [q4] at hc4
    have hc1' : csr.eOff recs[t].1 ≤ recs[t].2.1 := by exact_mod_cast hc1
    have hc2' : recs[t].2.1 < csr.eOff (recs[t].1 + 1) := by exact_mod_cast hc2
    have hc3' : csr.lOff (recs[t].1 * c.cJ + recs[t].2.2.1) ≤ recs[t].2.2.2 := by
      exact_mod_cast hc3
    have hc4' : recs[t].2.2.2 < csr.lOff (recs[t].1 * c.cJ + recs[t].2.2.1 + 1) := by
      exact_mod_cast hc4
    have e1 := hmonoE (recs[t].1 + 1) (c.cR - (recs[t].1 + 1)) (by omega)
    rw [Nat.add_sub_cancel' ha] at e1
    have e2 := hmonoL (recs[t].1 * c.cJ + recs[t].2.2.1 + 1)
      (c.cR * c.cJ - (recs[t].1 * c.cJ + recs[t].2.2.1 + 1)) (by omega)
    rw [Nat.add_sub_cancel' hidx] at e2
    exact ⟨ha, hb, hc1', hc2', by omega, hc3', hc4', by omega⟩
  -- the views
  set G := Sr2xHdr.mk csr.T_TAB csr.E_I csr.E_D csr.L_VAL c.cJ EP_OFF EP LP_OFF LP with hG
  have hVR : ∀ t (ht : t < recs.length), ∃ (l : ZMod (2 ^ w)) (lstE : List (ℕ × ℕ))
      (lstL : List ((Fin numR × Fin numJ × ZMod (2 ^ w)) × ℕ)),
      Sr2xViewOK μ G REC t (2 ^ w) nP nReads (BUCKETS + 3 * (nReads * nP)) lim.space
        (sr2xCdOf μ) (sr2xViewOf μ G REC t) ∧
      μ0 (csr.L_VAL + recs[t].2.2.2) = (l.val : ℤ) ∧
      (sr2xViewOf μ G REC t).dv = (csr.eD recs[t].2.1).val ∧
      (sr2xViewOf μ G REC t).lv = l.val ∧
      (sr2xViewOf μ G REC t).tv =
        (c.ti.T (csr.eI recs[t].2.1) ⟨recs[t].2.2.1, (hR t ht).2.1⟩).val ∧
      (sr2xViewOf μ G REC t).elst = lstE ∧ lstE.Nodup ∧
      lstE.toFinset = c.ePre ⟨recs[t].1, (hR t ht).1⟩ (csr.eI recs[t].2.1) (csr.eD recs[t].2.1) ∧
      (sr2xViewOf μ G REC t).dl = lstL.map (fun q => (q.1.2.1.val, q.2)) ∧
      (lstL.map Prod.fst).Nodup ∧
      (lstL.map Prod.fst).toFinset =
        c.lPre ⟨recs[t].1, (hR t ht).1⟩ ⟨recs[t].2.2.1, (hR t ht).2.1⟩ l ∧
      ∀ q ∈ lstL, ∀ e ∈ lstE, sr2xCdOf μ q.2 e.2 = sr2xCode (c.rpool (q.1.1, q.1.2.1) e.2) := by
    intro t ht
    obtain ⟨ha, hb, c1, c2, c2', c3, c4, c4'⟩ := hR t ht
    obtain ⟨s0, s1, s2, s3⟩ := hS t ht
    exact sr2xe_rec hreg hval csr hepOff hep hlpOff hlp hePre s1 s2 s3 (by omega) (by omega)
      ha hb c1 c2 c2' c3 c4 c4'
  choose l lstE lstL hVOK hlv hdv hlvv htv hel hndE hsetE hdl hndL hsetL hcdv using hVR
  set V : ℕ → Sr2xView := fun t => sr2xViewOf μ G REC t with hVdef
  let sol : ∀ t, t < recs.length → SrSol c.cR c.cI c.cJ w := fun t ht =>
    ⟨⟨recs[t].1, (hR t ht).1⟩, csr.eI recs[t].2.1, csr.eD recs[t].2.1,
      ⟨recs[t].2.2.1, (hR t ht).2.1⟩, l t ht⟩
  have hfull : ∀ t (ht : t < recs.length), (V t).full (2 ^ w) ↔
      (sol t ht).d + (sol t ht).l = c.ti.T (sol t ht).i (sol t ht).j := by
    intro t ht
    unfold Sr2xView.full
    rw [hdv t ht, hlvv t ht, htv t ht]
    exact sr2xe_full _ _ _
  have hmem : ∀ t (ht : t < recs.length), (V t).full (2 ^ w) → sol t ht ∈ srListSols c.ti := by
    intro t ht hf
    obtain ⟨ha, hb, c1, c2, c2', c3, c4, c4'⟩ := hR t ht
    rw [mem_srListSols]
    exact ⟨csr.he_sound ⟨recs[t].1, ha⟩ _ c1 c2,
      (csr.hl_mem_iff ⟨recs[t].1, ha⟩ ⟨recs[t].2.2.1, hb⟩ (l t ht)).2 ⟨_, c3, c4, hlv t ht⟩,
      (hfull t ht).1 hf⟩
  have hinj : ∀ t1 (h1 : t1 < recs.length) t2 (h2 : t2 < recs.length),
      (V t1).full (2 ^ w) → (V t2).full (2 ^ w) → sol t1 h1 = sol t2 h2 → t1 = t2 := by
    intro t1 h1 t2 h2 _ _ he
    obtain ⟨ha, hb, x1, x2, -, x3, x4, -⟩ := hR t1 h1
    obtain ⟨ha', hb', y1, y2, -, y3, y4, -⟩ := hR t2 h2
    have x5 := hlv t1 h1
    have y5 := hlv t2 h2
    simp only [sol, SrSol.mk.injEq, Fin.mk.injEq] at he
    obtain ⟨e1, e2, e3, e4, e5⟩ := he
    have hp : recs[t1].2.1 = recs[t2].2.1 :=
      csr.he_nodup ⟨recs[t1].1, ha⟩ _ _ x1 x2 (by simp only; rw [e1]; exact y1)
        (by simp only; rw [e1]; exact y2) e2 e3
    have hq : recs[t1].2.2.2 = recs[t2].2.2.2 := by
      rcases lt_trichotomy recs[t1].2.2.2 recs[t2].2.2.2 with h | h | h
      · have := csr.hl_sorted ⟨recs[t1].1, ha⟩ ⟨recs[t1].2.2.1, hb⟩ _ _ x3 h
          (by simp only; rw [e1, e4]; exact y4)
        rw [x5, y5, e5] at this
        exact absurd this (lt_irrefl _)
      · exact h
      · have := csr.hl_sorted ⟨recs[t1].1, ha⟩ ⟨recs[t1].2.2.1, hb⟩ _ _
          (by simp only; rw [e1, e4]; exact y3) h x4
        rw [x5, y5, e5] at this
        exact absurd this (lt_irrefl _)
    have hrr : recs[t1] = recs[t2] := Prod.ext e1 (Prod.ext hp (Prod.ext e4 hq))
    exact (hnd.getElem_inj_iff).1 hrr
  have hsurj : ∀ s ∈ srListSols c.ti, ∃ t, ∃ ht : t < recs.length,
      (V t).full (2 ^ w) ∧ sol t ht = s := by
    rintro ⟨sv, si, sd, sj, sl⟩ hs
    rw [mem_srListSols] at hs
    obtain ⟨hd, hl, heq⟩ := hs
    simp only at hd hl heq
    obtain ⟨p, p1, p2, hpi, hpd⟩ := csr.he_complete sv si sd hd
    obtain ⟨P, P1, P2, hP⟩ := (csr.hl_mem_iff sv sj sl).1 hl
    have hidx : sv.val * c.cJ + sj.val + 1 ≤ c.cR * c.cJ := by
      have : (sv.val + 1) * c.cJ ≤ c.cR * c.cJ := Nat.mul_le_mul_right _ sv.isLt
      have := sj.isLt
      nlinarith
    have pE : p < csr.eOff c.cR := by
      have e1 := hmonoE (sv.val + 1) (c.cR - (sv.val + 1)) (by have := sv.isLt; omega)
      rw [Nat.add_sub_cancel' sv.isLt] at e1
      omega
    obtain ⟨mI, mD⟩ := csr.he_mem p pE
    have hT := csr.hT si sj
    have hok : sr2scRecOK μ H c.cR c.cJ w' (sv.val, p, sj.val, P) := by
      unfold sr2scRecOK
      rw [hHd 5 (by norm_num), h5, hHd 8 (by norm_num), h8, hHd 4 (by norm_num), h4,
        hHd 6 (by norm_num), h6, hHd 7 (by norm_num), h7, hHd 9 (by norm_num), h9]
      simp only [Int.toNat_natCast]
      have q1 := hval _ _ (csr.heOff_mem _ sv.isLt.le)
      have q2 := hval _ _ (csr.heOff_mem (sv.val + 1) sv.isLt)
      have q3 := hval _ _ (csr.hlOff_mem (sv.val * c.cJ + sj.val) (by omega))
      have q4 := hval _ _ (csr.hlOff_mem _ hidx)
      simp only [← add_assoc] at q2 q3 q4
      rw [q1, q2, q3, q4, hval _ _ mI, hval _ _ mD, hval _ _ hP, Int.toNat_natCast, hpi, hpd,
        hval _ _ hT]
      refine ⟨sv.isLt, sj.isLt, by exact_mod_cast p1, by exact_mod_cast p2, by exact_mod_cast P1,
        by exact_mod_cast P2, ?_⟩
      have hz := (sr2xe_full sd sl (c.ti.T si sj)).2 heq
      have hdv : ((2 ^ w' : ℕ) : ℤ) ∣ ((2 ^ w : ℕ) : ℤ) := by
        exact_mod_cast Nat.pow_dvd_pow 2 hw
      rcases mul_eq_zero.1 hz with h | h
      · rw [h]; exact dvd_zero _
      · rw [sub_eq_zero] at h; rw [h]; exact hdv
    obtain ⟨t, ht, hrt⟩ := List.mem_iff_getElem.1 ((hrec _).2 hok)
    have hsol : sol t ht = ⟨sv, si, sd, sj, sl⟩ := by
      have hl5 := hlv t ht
      rw [hrt] at hl5
      simp only at hl5
      rw [hP] at hl5
      have hll : l t ht = sl := ZMod.val_injective _ (by exact_mod_cast hl5.symm)
      simp only [sol, SrSol.mk.injEq, Fin.ext_iff, hrt, hpi, hpd, hll, and_self]
    refine ⟨t, ht, (hfull t ht).2 ?_, hsol⟩
    rw [hsol]
    exact heq
  -- debit totals
  have hVa : ∀ t < recs.length, (∀ e ∈ (V t).elst, e.1 < nReads) ∧
      ∀ e ∈ (V t).elst, ∀ q ∈ (V t).dl, sr2xCdOf μ q.2 e.2 ≤ nP :=
    fun t ht => ⟨(hVOK t ht).hp, fun e he q hq => ((hVOK t ht).hcd e he q hq).2.1⟩
  have hcnt : ∀ t (ht : t < recs.length) (p : ℕ) (a : Fin nP),
      sr2xCnt (V t).elst (V t).dl (sr2xCdOf μ) p a.val =
        ∑ e ∈ c.ePre (sol t ht).v (sol t ht).i (sol t ht).d, (if e.1 = p then
          ((c.lPreAt (sol t ht).v (sol t ht).j (sol t ht).l e.2 a).card : ℤ) else 0) ∧
      sr2xSum (V t).elst (V t).dl (sr2xCdOf μ) p a.val =
        ∑ e ∈ c.ePre (sol t ht).v (sol t ht).i (sol t ht).d, (if e.1 = p then
          ∑ q ∈ c.lPreAt (sol t ht).v (sol t ht).j (sol t ht).l e.2 a, (q.2.1.val : ℤ) else 0) := by
    intro t ht p a
    show sr2xCnt (sr2xViewOf μ G REC t).elst (sr2xViewOf μ G REC t).dl _ _ _ = _ ∧
      sr2xSum (sr2xViewOf μ G REC t).elst (sr2xViewOf μ G REC t).dl _ _ _ = _
    rw [hel t ht, hdl t ht]
    exact sr2xe_cnt (hndE t ht) (hsetE t ht) (hndL t ht) (hsetL t ht) (hcdv t ht) p a
  have hTot : ∀ p < nReads, ∀ a : Fin nP,
      sr2xTot (sr2xAll BUCKETS nP (2 ^ w) (sr2xCdOf μ) V recs.length)
        (BUCKETS + 3 * (p * nP + a.val)) = 0 ∧
      sr2xTot (sr2xAll BUCKETS nP (2 ^ w) (sr2xCdOf μ) V recs.length)
        (BUCKETS + 3 * (p * nP + a.val) + 1) = c.fCnt p a ∧
      sr2xTot (sr2xAll BUCKETS nP (2 ^ w) (sr2xCdOf μ) V recs.length)
        (BUCKETS + 3 * (p * nP + a.val) + 2) = c.fSum p a := by
    intro p hpn a
    rw [sr2xTot_All, sr2xTot_All, sr2xTot_All]
    refine ⟨Finset.sum_eq_zero fun t ht =>
      (sr2xTot_Ds (hVa t (Finset.mem_range.1 ht)).1 (hVa t (Finset.mem_range.1 ht)).2 hpn
        a.isLt).1, ?_, ?_⟩
    · rw [sr2xe_bij recs.length (fun t => (V t).full (2 ^ w)) (srListSols c.ti) sol _
        (fun s => ∑ e ∈ c.ePre s.v s.i s.d, (if e.1 = p then
          ((c.lPreAt s.v s.j s.l e.2 a).card : ℤ) else 0)) ?_ hmem hinj hsurj]
      · unfold Sr2Tup.fCnt
        push_cast
        rfl
      · intro t ht
        rw [(sr2xTot_Ds (hVa t ht).1 (hVa t ht).2 hpn a.isLt).2.1]
        split_ifs
        · exact (hcnt t ht p a).1
        · rfl
    · rw [sr2xe_bij recs.length (fun t => (V t).full (2 ^ w)) (srListSols c.ti) sol _
        (fun s => ∑ e ∈ c.ePre s.v s.i s.d, (if e.1 = p then
          ∑ q ∈ c.lPreAt s.v s.j s.l e.2 a, (q.2.1.val : ℤ) else 0)) ?_ hmem hinj hsurj]
      · unfold Sr2Tup.fSum
        push_cast
        rfl
      · intro t ht
        rw [(sr2xTot_Ds (hVa t ht).1 (hVa t ht).2 hpn a.isLt).2.2]
        split_ifs
        · exact (hcnt t ht p a).2
        · rfl
  -- room
  have hW0 : (16 : ℤ) ≤ lim.word := by
    have : (0 : ℤ) ≤ 4 * 2 ^ w ^ 2 + recs.length := by positivity
    linarith
  have hroom : sr2xRoom lim.word μ (sr2xAll BUCKETS nP (2 ^ w) (sr2xCdOf μ) V recs.length) := by
    refine ⟨fun d hd => (sr2xAll_form hVa hd).1, fun d hd => ?_⟩
    obtain ⟨-, p, hpn, a, ha, hd1 | hd1⟩ := sr2xAll_form hVa hd
    · obtain ⟨-, t1, -⟩ := hTot p hpn ⟨a, ha⟩
      obtain ⟨w1, w2, -, -⟩ := hword p hpn ⟨a, ha⟩
      simp only at t1 w1 w2
      rw [hd1, t1]
      constructor <;> linarith
    · obtain ⟨-, -, t2⟩ := hTot p hpn ⟨a, ha⟩
      obtain ⟨-, -, w3, w4⟩ := hword p hpn ⟨a, ha⟩
      simp only at t2 w3 w4
      rw [hd1, t2]
      constructor <;> linarith
  have hQW : 4 * ((2 ^ w : ℕ) : ℤ) * ((2 ^ w : ℕ) : ℤ) ≤ lim.word := by
    push_cast
    have : (0 : ℤ) ≤ recs.length := by positivity
    nlinarith
  have hM := sr2x_out_meets (Prog := [sr2xOutBody 1, sr2xMidBody 2, sr2xInnerBody] ++ R)
    (d := dp) (i0 := 0) (i1 := 1) (i2 := 2) (by simp) (by simp) (by simp) (by omega)
    (μ := μ) (Q := 2 ^ w) (nP := nP) (nReads := nReads) (BUCKETS := BUCKETS) (H := H)
    (REC := REC) (nrec := recs.length) (SCR := SCR) (G := G) (cd := sr2xCdOf μ) (V := V)
    ⟨by rw [hHd 4 (by norm_num)]; exact h4, by rw [hHd 6 (by norm_num)]; exact h6,
      by rw [hHd 7 (by norm_num)]; exact h7, by rw [hHd 9 (by norm_num)]; exact h9,
      by rw [hHd 3 (by norm_num)]; exact h3, by rw [hHd 10 (by norm_num)]; exact h10,
      by rw [hHd 11 (by norm_num)]; exact h11, by rw [hHd 12 (by norm_num)]; exact h12,
      by rw [hHd 13 (by norm_num)]; exact h13⟩
    (by omega) (fun t ht => hVOK t ht) hNs hW0 hQW (by linarith) hroom
  refine hM.mono ?_ ?_
  · have hRt : ∀ t ∈ Finset.range recs.length, 104 + sr2xRt (2 ^ w) (V t) ≤
        109 + 140 * (if (V t).full (2 ^ w) then (V t).elst.length * (V t).dl.length else 0) := by
      intro t _
      unfold sr2xRt
      split_ifs with hok hf hf
      · have h1 : 1 ≤ (V t).dl.length := hok.2
        nlinarith
      · exact absurd hok.1 hf
      · omega
      · omega
    have hbij := sr2xe_bij recs.length (fun t => (V t).full (2 ^ w)) (srListSols c.ti) sol
      (fun t => (((if (V t).full (2 ^ w) then (V t).elst.length * (V t).dl.length else 0 : ℕ))
        : ℤ))
      (fun s => (((c.ePre s.v s.i s.d).card * (c.lPre s.v s.j s.l).card : ℕ) : ℤ)) ?_ hmem hinj
      hsurj
    · have hsum : ∑ t ∈ Finset.range recs.length,
          (if (V t).full (2 ^ w) then (V t).elst.length * (V t).dl.length else 0) =
          c.redI w le_rfl := by
        rw [sr2xe_redI_full]
        exact_mod_cast hbij
      have h1 := Finset.sum_le_sum hRt
      have h2 : ∑ t ∈ Finset.range recs.length, (109 + 140 *
          (if (V t).full (2 ^ w) then (V t).elst.length * (V t).dl.length else 0)) =
          109 * recs.length + 140 * c.redI w le_rfl := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
          ← Finset.mul_sum, hsum]
        ring
      rw [h2] at h1
      omega
    · intro t ht
      split_ifs with hf
      · have e1 : (V t).elst.length = (c.ePre (sol t ht).v (sol t ht).i (sol t ht).d).card := by
          show (sr2xViewOf μ G REC t).elst.length = _
          rw [hel t ht, ← List.toFinset_card_of_nodup (hndE t ht), hsetE t ht]
        have e2 : (V t).dl.length = (c.lPre (sol t ht).v (sol t ht).j (sol t ht).l).card := by
          show (sr2xViewOf μ G REC t).dl.length = _
          rw [hdl t ht, List.length_map, ← List.length_map (f := Prod.fst),
            ← List.toFinset_card_of_nodup (hndL t ht), hsetL t ht]
        rw [e1, e2]
      · simp
  · rintro r μ' rfl
    refine ⟨fun p hpn a => ?_, fun a ha hout => ?_⟩
    · obtain ⟨t0, t1, t2⟩ := hTot p hpn a
      simp only [sr2xDeb]
      rw [t0, t1, t2]
      simp
    · apply sr2xDeb_of_not_mem
      intro d hd
      have := sr2xAll_addr hVa hd
      obtain ⟨-, p, -, a', -, h | h⟩ := sr2xAll_form hVa hd <;> omega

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
# S2a part 2 (child solutions), glue stages (`ModSr2StepCorrSolsPrep`)

Program text of procedure `0` of `sr2sc_sols_rate_done` and its first stages. Arguments
`0..5 = N, 2^w, H, TUP, TEND, OUT`, `6..5+m = es`. Locals (`m` = arity of `S`):
`6+m: X = TEND − TUP`, `7+m: W = OUT + 4X³` (copy of `es ++ σs`), `8+m: SIG`, `9+m: nSig`,
`10+m: q`, `11+m: Lg = max 1 (log₂ N)`, `12+m: ROUT = W + m + nSig`, `13+m: |es'|`,
`14+m: kid`, `15+m: sw`, `16+m: W2 = ROUT + 2 + |es'|`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Program text -/

/-- Stores `es[j]` (local `6 + j`) at `W + j` for `j < n`. -/
def sr2soEsSt (m : ℕ) : ℕ → Stmt
  | 0 => .skip
  | j + 1 => sr2soEsSt m j ;; .store (v (7 + m) +' k j) (v (6 + j))

/-- The copy loop of `σs`. -/
def sr2soSigLoop (m : ℕ) : Stmt :=
  .while (v (10 + m) <' v (9 + m))
    (.store (v (7 + m) +' k m +' v (10 + m)) (M (v (8 + m) +' v (10 + m))) ;;
     .set (10 + m) (v (10 + m) +' k 1))

/-- Stage 1: `X`, `W`, `SIG`, `nSig`, copy of `es ++ σs` to `W`. -/
def sr2soPrepSt (m : ℕ) : Stmt :=
  .set (6 + m) (v 4 -' v 3) ;;
  .set (7 + m) (v 5 +' k 4 *' v (6 + m) *' v (6 + m) *' v (6 + m)) ;;
  .set (8 + m) (M (v 2 +' k 14)) ;;
  .set (9 + m) (M (v 2 +' k 15)) ;;
  sr2soEsSt m m ;;
  .set (10 + m) (k 0) ;;
  sr2soSigLoop m

/-- Route arguments `[Lg, pop, m, nSig, W, ROUT]`. -/
def sr2soRArgs (m : ℕ) : List Expr :=
  [v (11 + m), M (v 2), k m, v (9 + m), v (7 + m), v (12 + m)]


/-- Pipeline arguments `[N, 2^w, H, TUP, TEND, OUT, sw, ROUT + 2, W2]`. -/
def sr2soPArgs (m : ℕ) : List Expr :=
  [v 0, v 1, v 2, v 3, v 4, v 5, v (15 + m), v (12 + m) +' k 2, v (16 + m)]

/-- Stage 3: dispatch on the kid index (local `14 + m`) to the pipeline entries. -/
def sr2soDisp (m : ℕ) : ℕ → List ℕ → Stmt
  | _, [] => .skip
  | j, e :: es => .ite (v (14 + m) =' k j) (.call e (sr2soPArgs m) 0) (sr2soDisp m (j + 1) es)


/-! ## 2. Stage 1 -/

theorem sr2so_esSt_ends {lim : Limits} {P : Program} {d m : ℕ} {loc μ : ℕ → ℤ} {W : ℕ}
    {es : List ℕ} (hW : loc (7 + m) = W) (hes : ∀ j < m, loc (6 + j) = (es.getD j 0 : ℤ))
    (hsp : W + m ≤ lim.space) (hword : ((W + m : ℕ) : ℤ) ≤ lim.word) :
    ∀ j ≤ m, Ends lim P d (sr2soEsSt m j) ⟨loc, μ⟩ (5 * j)
      (fun σ => σ.loc = loc ∧ (∀ q < j, σ.mem (W + q) = (es.getD q 0 : ℤ)) ∧
        ∀ a, (a < W ∨ W + j ≤ a) → σ.mem a = μ a) := by
  intro j
  induction j with
  | zero => intro _; exact Ends.skip ⟨rfl, fun q hq => absurd hq (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | succ j ih =>
    intro hj
    refine Ends.seq (5 * j) 5 ((ih (by omega)).mono le_rfl ?_) (by omega)
    rintro ⟨loc', μ'⟩ ⟨hl, h1, h2⟩
    dsimp only at hl h1 h2
    subst hl
    have hwj : ((W : ℤ) + (j : ℤ)) ≤ lim.word := by push_cast at hword; omega
    refine Ends.store ⟨trivial, by simp only [Expr.Safe]; omega, by
        simp only [Expr.val, Op.eval, hW, abs_le]; constructor <;> omega⟩ trivial
      (by simp only [Limits.Addr, Expr.val, Op.eval, hW]; constructor <;> omega) (by simp) ?_
    simp only [Expr.val, Op.eval, hW, hes j (by omega), toNat_natCast_add_natCast]
    refine ⟨trivial, fun q hq => ?_, fun a ha => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
      · rw [Function.update_of_ne (by omega)]; exact h1 q hq
      · simp
    · rw [Function.update_of_ne (by omega)]; exact h2 a (by omega)

theorem sr2so_sigLoop_ends {lim : Limits} {P : Program} {d m : ℕ} {L0 μ0 : ℕ → ℤ} {W SIG : ℕ}
    {σs : List ℕ} (hW : L0 (7 + m) = W) (hS : L0 (8 + m) = SIG) (hn : L0 (9 + m) = σs.length)
    (hsig : ∀ q (hq : q < σs.length), SIG + q < W ∧ μ0 (SIG + q) = (σs[q] : ℤ))
    (hsp : W + m + σs.length ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Ends lim P d (sr2soSigLoop m) ⟨Function.update L0 (10 + m) 0, μ0⟩ (20 * σs.length + 4)
      (fun σ => (∀ j, j < 10 + m → σ.loc j = L0 j) ∧
        (∀ q (hq : q < σs.length), σ.mem (W + m + q) = (σs[q] : ℤ)) ∧
        ∀ a, a < W + m → σ.mem a = μ0 a) := by
  let I : ℕ → State → Prop := fun t σ =>
    σ.loc = Function.update L0 (10 + m) (t : ℤ) ∧
      (∀ q (hq : q < σs.length), q < t → σ.mem (W + m + q) = (σs[q] : ℤ)) ∧
      ∀ a, (a < W + m ∨ W + m + t ≤ a) → σ.mem a = μ0 a
  refine (Ends.while I σs.length (fun _ => 14) ⟨by simp, fun q _ hq => absurd hq (by omega),
    fun _ _ => rfl⟩ ?_ ?_).mono ?_ (fun _ h => h)
  · rintro t ⟨loc, μ⟩ ht ⟨hl, h1, h2⟩
    dsimp only at hl h1 h2
    subst hl
    have hr := hsig t ht
    have hrd : μ (SIG + t) = (σs[t] : ℤ) := by rw [h2 _ (Or.inl (by omega))]; exact hr.2
    have hwd : ((W : ℤ) + m + t) ≤ lim.word := by
      have : ((W + m + t : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : W + m + t ≤ lim.space)
      push_cast at this; omega
    have hsd : ((SIG : ℤ) + t) < lim.space := by
      have : SIG + t < lim.space := by omega
      exact_mod_cast this
    refine ⟨⟨trivial, trivial⟩, by simp [hn]; exact_mod_cast ht, ?_⟩
    refine Ends.storeThen ?_ ⟨⟨⟨trivial, by simp only [Expr.Safe]; omega, by
        simp only [Expr.val, Op.eval, hW, Function.update_apply, show 7 + m ≠ 10 + m by omega,
          if_false, abs_le]; constructor <;> omega⟩, trivial, by
        simp only [Expr.val, Op.eval, hW, Function.update_apply, show 7 + m ≠ 10 + m by omega,
          if_false, if_true, abs_le]; constructor <;> omega⟩, ⟨⟨trivial, trivial, by
        simp only [Expr.val, Op.eval, hS, Function.update_apply, show 8 + m ≠ 10 + m by omega,
          if_false, if_true, abs_le]; constructor <;> omega⟩, by
        simp only [Limits.Addr, Expr.val, Op.eval, hS, Function.update_apply,
          show 8 + m ≠ 10 + m by omega, if_false, if_true]; constructor <;> omega⟩, by
        simp only [Limits.Addr, Expr.val, Op.eval, hW, Function.update_apply,
          show 7 + m ≠ 10 + m by omega, if_false, if_true]; constructor <;> omega⟩ (by simp)
    refine Ends.setLast ?_ ⟨trivial, by simp only [Expr.Safe]; omega, by
      simp only [Expr.val, Op.eval, Function.update_apply, if_true, abs_le]; constructor <;> omega⟩
      (by simp)
    have haddr : ((((W : ℤ) + (m : ℤ)) + (t : ℤ))).toNat = W + m + t := by omega
    have hsrc : (((SIG : ℤ) + (t : ℤ))).toNat = SIG + t := by omega
    simp only [Expr.val, Op.eval, hW, hS, Function.update_apply, show 7 + m ≠ 10 + m by omega,
      show 8 + m ≠ 10 + m by omega, if_false, if_true, haddr, hsrc, hrd]
    refine ⟨?_, fun q hq hqt => ?_, fun a ha => ?_⟩
    · funext x; by_cases hx : x = 10 + m
      · subst hx; simp
      · simp [hx]
    · by_cases hqe : q = t
      · subst hqe; simp
      · dsimp only; rw [Function.update_of_ne (by omega)]; exact h1 q hq (by omega)
    · dsimp only; rw [Function.update_of_ne (by omega)]; exact h2 a (by omega)
  · rintro ⟨loc, μ⟩ ⟨hl, h1, h2⟩
    dsimp only at hl h1 h2
    subst hl
    refine ⟨⟨trivial, trivial⟩, by simp [hn], fun j hj => by simp [show j ≠ 10 + m by omega],
      fun q hq => h1 q hq hq, fun a ha => h2 a (Or.inl ha)⟩
  · simp only [Cond.cost, Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega

/-- The argument frame of the child-solutions procedure. -/
def sr2soVals (N w H TUP TEND OUT : ℕ) (es : List ℕ) : List ℤ :=
  [(N : ℤ), ((2 ^ w : ℕ) : ℤ), (H : ℤ), (TUP : ℤ), (TEND : ℤ), (OUT : ℤ)] ++
    es.map (fun e : ℕ => (e : ℤ))

theorem sr2so_frame_es (N w H TUP TEND OUT : ℕ) (es : List ℕ) (j : ℕ) :
    frame (sr2soVals N w H TUP TEND OUT es) (6 + j) = (es.getD j 0 : ℤ) := by
  simp only [frame, sr2soVals, List.cons_append, show 6 + j = j + 1 + 1 + 1 + 1 + 1 + 1 by omega,
    List.getD_cons_succ, List.nil_append]
  simpa using List.getD_map (f := fun e : ℕ => (e : ℤ)) (l := es) (n := j) (d := 0)

theorem sr2so_abs_le {a word : ℤ} (h0 : 0 ≤ a) (h : a ≤ word) : -word ≤ a ∧ a ≤ word :=
  ⟨by linarith, h⟩

set_option maxHeartbeats 1000000 in
/-- **Stage 1** (`sr2soPrepSt`): `es ++ σs` is copied to `W = OUT + 4X³`. -/
theorem sr2so_prep_ends {lim : Limits} {P : Program} {d m : ℕ} {μ : ℕ → ℤ}
    {N w H TUP TEND OUT SIG : ℕ} {es σs : List ℕ}
    (hTT : TUP ≤ TEND) (hH : H + 16 ≤ TEND) (hOT : TEND ≤ OUT)
    (h14 : μ (H + 14) = SIG) (h15 : μ (H + 15) = σs.length)
    (hsig : ∀ q (hq : q < σs.length), SIG + q < TEND ∧ μ (SIG + q) = (σs[q] : ℤ))
    (hsp : OUT + 4 * (TEND - TUP) ^ 3 + m + σs.length ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h16 : (16 : ℤ) ≤ lim.word) :
    Ends lim P d (sr2soPrepSt m) ⟨frame (sr2soVals N w H TUP TEND OUT es), μ⟩
      (5 * m + 20 * σs.length + 60)
      (fun σ => (∀ j < 6 + m, σ.loc j = frame (sr2soVals N w H TUP TEND OUT es) j) ∧
        σ.loc (7 + m) = ((OUT + 4 * (TEND - TUP) ^ 3 : ℕ) : ℤ) ∧
        σ.loc (9 + m) = (σs.length : ℤ) ∧
        (∀ q < m, σ.mem (OUT + 4 * (TEND - TUP) ^ 3 + q) = (es.getD q 0 : ℤ)) ∧
        (∀ q (hq : q < σs.length), σ.mem (OUT + 4 * (TEND - TUP) ^ 3 + m + q) = (σs[q] : ℤ)) ∧
        ∀ a < OUT + 4 * (TEND - TUP) ^ 3, σ.mem a = μ a) := by
  set F := frame (sr2soVals N w H TUP TEND OUT es) with hF
  set X := TEND - TUP with hX
  set W := OUT + 4 * X ^ 3 with hW
  have hWsp : W + m + σs.length ≤ lim.space := hsp
  have hF2 : F 2 = H := by simp [hF, sr2soVals]
  have hF3 : F 3 = TUP := by simp [hF, sr2soVals]
  have hF4 : F 4 = TEND := by simp [hF, sr2soVals]
  have hF5 : F 5 = OUT := by simp [hF, sr2soVals]
  have hX3 : X ≤ X ^ 3 := by
    rcases Nat.eq_zero_or_pos X with h | h
    · simp [h]
    · calc X = X ^ 1 := (pow_one X).symm
        _ ≤ X ^ 3 := Nat.pow_le_pow_right h (by norm_num)
  have hX2 : X ^ 2 ≤ X ^ 3 := by
    rcases Nat.eq_zero_or_pos X with h | h
    · simp [h]
    · exact Nat.pow_le_pow_right h (by norm_num)
  have hWs : ((W : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : W ≤ lim.space)) hsw
  have hsp' : ((lim.space : ℕ) : ℤ) ≤ lim.word := hsw
  unfold sr2soPrepSt
  -- X
  refine Ends.setThen ?_ ⟨trivial, trivial, by
    simp only [Expr.val, Op.eval, hF3, hF4, abs_le]; push_cast; constructor <;> omega⟩ (by simp)
  have hXv : (Expr.val ⟨F, μ⟩ (v 4 -' v 3)) = (X : ℤ) := by
    simp only [Expr.val, Op.eval, hF3, hF4, hX]; push_cast [Nat.cast_sub hTT]; ring
  rw [hXv]
  set L1 := Function.update F (6 + m) (X : ℤ) with hL1
  have hL1X : L1 (6 + m) = X := by simp [hL1]
  -- W
  have h4X : (4 * X : ℕ) ≤ W := by nlinarith
  have h4X2 : (4 * X * X : ℕ) ≤ W := by nlinarith
  have h4X3 : (4 * X * X * X : ℕ) = 4 * X ^ 3 := by ring
  refine Ends.setThen ?_ ⟨trivial, ⟨⟨⟨by simp only [Expr.Safe]; omega, trivial, ?_⟩, trivial, ?_⟩, trivial, ?_⟩, ?_⟩
    (by simp)
  rotate_left
  · simp only [Expr.val, Op.eval, hL1X, abs_le, Nat.cast_ofNat]
    have : ((4 * X : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h4X) hWs
    push_cast at this
    exact sr2so_abs_le (by positivity) this
  · simp only [Expr.val, Op.eval, hL1X, abs_le, Nat.cast_ofNat]
    have : ((4 * X * X : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h4X2) hWs
    push_cast at this
    exact sr2so_abs_le (by positivity) this
  · simp only [Expr.val, Op.eval, hL1X, abs_le, Nat.cast_ofNat]
    have : ((4 * X * X * X : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast (by rw [h4X3]; omega : 4 * X * X * X ≤ W)) hWs
    push_cast at this
    exact sr2so_abs_le (by positivity) this
  · simp only [Expr.val, Op.eval, hL1X, abs_le, hL1, Function.update_apply,
      show (5 : ℕ) ≠ 6 + m by omega, if_false, hF5]
    have : ((OUT + 4 * X * X * X : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast (by rw [h4X3] : OUT + 4 * X * X * X ≤ W)) hWs
    have h2 := sr2so_abs_le (Nat.cast_nonneg (α := ℤ) _) this
    push_cast at h2; exact h2
  have hWv : Expr.val ⟨L1, μ⟩ (v 5 +' k 4 *' v (6 + m) *' v (6 + m) *' v (6 + m)) = (W : ℤ) := by
    simp only [Expr.val, Op.eval, hL1X, hL1, Function.update_apply,
      show (5 : ℕ) ≠ 6 + m by omega, if_false, hF5, hW]
    push_cast; ring
  rw [hWv]
  set L2 := Function.update L1 (7 + m) (W : ℤ) with hL2
  have hL22 : L2 2 = H := by
    simp [hL2, hL1, Function.update_apply, show (2 : ℕ) ≠ 7 + m by omega,
      show (2 : ℕ) ≠ 6 + m by omega, hF2]
  -- SIG, nSig
  have hH14 : ((H : ℤ) + 14) < lim.space := by
    have : H + 14 < lim.space := by omega
    exact_mod_cast this
  refine Ends.setThen ?_ ⟨⟨trivial, by simp only [Expr.Safe]; omega, by
    simp only [Expr.val, Op.eval, hL22, abs_le]; constructor <;> omega⟩, by
    simp only [Limits.Addr, Expr.val, Op.eval, hL22]; constructor <;> omega⟩ (by simp)
  have hSv : Expr.val ⟨L2, μ⟩ (M (v 2 +' k 14)) = (SIG : ℤ) := by
    simp only [Expr.val, Op.eval, hL22]
    rw [show ((H : ℤ) + ((14 : ℕ) : ℤ)).toNat = H + 14 by omega, h14]
  rw [hSv]
  set L3 := Function.update L2 (8 + m) (SIG : ℤ) with hL3
  have hL32 : L3 2 = H := by
    simp [hL3, Function.update_apply, show (2 : ℕ) ≠ 8 + m by omega, hL22]
  refine Ends.setThen ?_ ⟨⟨trivial, by simp only [Expr.Safe]; omega, by
    simp only [Expr.val, Op.eval, hL32, abs_le]; constructor <;> omega⟩, by
    simp only [Limits.Addr, Expr.val, Op.eval, hL32]; constructor <;> omega⟩ (by simp)
  have hNv : Expr.val ⟨L3, μ⟩ (M (v 2 +' k 15)) = (σs.length : ℤ) := by
    simp only [Expr.val, Op.eval, hL32]
    rw [show ((H : ℤ) + ((15 : ℕ) : ℤ)).toNat = H + 15 by omega, h15]
  rw [hNv]
  set L4 := Function.update L3 (9 + m) (σs.length : ℤ) with hL4
  have hL4W : L4 (7 + m) = W := by simp [hL4, hL3, hL2]
  have hL4S : L4 (8 + m) = SIG := by simp [hL4, hL3]
  have hL4n : L4 (9 + m) = σs.length := by simp [hL4]
  have hL4lo : ∀ j < 6 + m, L4 j = F j := fun j hj => by
    simp [hL4, hL3, hL2, hL1, Function.update_apply, show j ≠ 9 + m by omega,
      show j ≠ 8 + m by omega, show j ≠ 7 + m by omega, show j ≠ 6 + m by omega]
  -- es stores
  have hes := sr2so_esSt_ends (P := P) (d := d) (μ := μ) (es := es) hL4W
    (fun j hj => by rw [hL4lo (6 + j) (by omega), hF, sr2so_frame_es])
    (Nat.le_trans (Nat.le_add_right _ _) hWsp)
    (le_trans (by exact_mod_cast (Nat.le_trans (Nat.le_add_right _ _) hWsp)) hsw) m le_rfl
  refine Ends.next (5 * m) (hes.mono le_rfl ?_) (by simp only [Expr.cost]; omega)
  rintro ⟨loc', μ1⟩ ⟨hl, e1, e2⟩
  dsimp only at hl e1 e2
  subst hl
  refine Ends.setThen ?_ (by simp only [Expr.Safe]; omega) (by simp only [Expr.cost]; omega)
  simp only [Expr.val, Nat.cast_ofNat, Nat.cast_zero]
  have hloop := sr2so_sigLoop_ends (P := P) (d := d) (m := m) (L0 := L4) (μ0 := μ1) (σs := σs)
    hL4W hL4S hL4n (fun q hq => by
      have := hsig q hq
      refine ⟨by omega, ?_⟩
      rw [e2 _ (Or.inl (by omega))]; exact this.2) hWsp hsw
  refine (hloop.mono (by simp only [Expr.cost]; omega) ?_)
  rintro ⟨loc2, μ2⟩ ⟨f1, f2, f3⟩
  dsimp only at f1 f2 f3 ⊢
  refine ⟨fun j hj => by rw [f1 j (by omega), hL4lo j hj], by rw [f1 _ (by omega), hL4W],
    by rw [f1 _ (by omega), hL4n], fun q hq => by rw [f3 _ (by omega)]; exact e1 q hq,
    f2, fun a ha => by rw [f3 _ (by omega)]; exact e2 a (Or.inl ha)⟩

/-! ## 3. Stage 2: log, route call, kid words -/

/-- **Stage 2b**: `ROUT`, the route call, then `kid`, `sw`, `W2`. -/
theorem sr2so_routeB_ends {lim : Limits} {P : Program} {d m iRoute : ℕ} {loc μ1 : ℕ → ℤ}
    {W nS Lg p κ : ℕ} {swb : ℤ} {es' : List ℕ} {Tr : ℕ}
    (hW : loc (7 + m) = W) (hn : loc (9 + m) = nS) (hLg : loc (11 + m) = Lg)
    (hp : loc 2 ≥ 0) (hpop : μ1 (loc 2).toNat = p) (hpa : (loc 2).toNat < lim.space)
    (hsp : W + m + nS + 2 + es'.length ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hd : d < lim.depth)
    (hR : Meets lim P iRoute (d + 1) [(Lg : ℤ), (p : ℤ), (m : ℤ), (nS : ℤ), (W : ℤ),
        ((W + m + nS : ℕ) : ℤ)] μ1 Tr
      (fun res μ' => res = (es'.length : ℤ) ∧
        Seg μ' (W + m + nS) ((κ : ℤ) :: swb :: es'.map (fun e : ℕ => (e : ℤ))) ∧
        ∀ a < W + m + nS, μ' a = μ1 a)) :
    Ends lim P d
      (.set (12 + m) (v (7 + m) +' k m +' v (9 + m)) ;;
        .call iRoute (sr2soRArgs m) (13 + m) ;;
        .set (14 + m) (M (v (12 + m))) ;;
        .set (15 + m) (M (v (12 + m) +' k 1)) ;;
        .set (16 + m) (v (12 + m) +' k 2 +' v (13 + m)))
      ⟨loc, μ1⟩ (Tr + 60)
      (fun σ => (∀ j < 12 + m, σ.loc j = loc j) ∧ σ.loc (12 + m) = ((W + m + nS : ℕ) : ℤ) ∧
        σ.loc (14 + m) = (κ : ℤ) ∧ σ.loc (15 + m) = swb ∧
        σ.loc (16 + m) = ((W + m + nS + 2 + es'.length : ℕ) : ℤ) ∧
        Seg σ.mem (W + m + nS) ((κ : ℤ) :: swb :: es'.map (fun e : ℕ => (e : ℤ))) ∧
        ∀ a < W + m + nS, σ.mem a = μ1 a) := by
  have hw1 : ((W + m + nS + 2 + es'.length : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast hsp) hsw
  push_cast at hw1
  refine Ends.setThen ?_ ⟨⟨trivial, by simp only [Expr.Safe]; omega, by
      simp only [Expr.val, Op.eval, hW, abs_le]; constructor <;> omega⟩, trivial, by
      simp only [Expr.val, Op.eval, hW, hn, abs_le]; constructor <;> omega⟩
      (by simp only [Expr.cost, Cond.cost, sr2soRArgs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  have hRv : Expr.val ⟨loc, μ1⟩ (v (7 + m) +' k m +' v (9 + m)) = ((W + m + nS : ℕ) : ℤ) := by
    simp only [Expr.val, Op.eval, hW, hn]; push_cast; ring
  rw [hRv]
  set L1 := Function.update loc (12 + m) ((W + m + nS : ℕ) : ℤ) with hL1
  have hL1lo : ∀ j < 12 + m, L1 j = loc j := fun j hj => by
    simp [hL1, Function.update_apply, show j ≠ 12 + m by omega]
  have hL1R : L1 (12 + m) = ((W + m + nS : ℕ) : ℤ) := by simp [hL1]
  refine Ends.callThen hR (fun r μ2 hpost => ?_) ⟨?_, ?_⟩ hd (by
    simp only [sr2soRArgs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
    omega)
  rotate_left
  · intro e he
    simp only [sr2soRArgs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    · refine ⟨trivial, ?_⟩
      simp only [Limits.Addr, Expr.val, hL1lo 2 (by omega)]; constructor <;> omega
    · simp only [Expr.Safe]; omega
    · trivial
    · trivial
    · trivial
  · simp only [sr2soRArgs, List.map_cons, List.map_nil, Expr.val, hL1lo 2 (by omega),
      hL1lo (11 + m) (by omega), hL1lo (9 + m) (by omega), hL1lo (7 + m) (by omega), hW, hn, hLg,
      hL1R, hpop]
  obtain ⟨hres, hseg, hkeep⟩ := hpost
  have hs0 := hseg 0 (by simp)
  have hs1 := hseg 1 (by simp)
  simp only [List.getElem_cons_zero, Nat.add_zero] at hs0
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hs1
  set L2 := Function.update L1 (13 + m) r with hL2
  have hL2R : L2 (12 + m) = ((W + m + nS : ℕ) : ℤ) := by simp [hL2, hL1R]
  have hL2r : L2 (13 + m) = (es'.length : ℤ) := by simp [hL2, hres]
  have hA0 : (((W + m + nS : ℕ) : ℤ)).toNat = W + m + nS := by omega
  have hA1 : (((W + m + nS : ℕ) : ℤ) + ((1 : ℕ) : ℤ)).toNat = W + m + nS + 1 := by omega
  refine Ends.setThen ?_ ⟨trivial, by
      simp only [Limits.Addr, Expr.val, hL2R]; constructor <;> omega⟩
      (by simp only [Expr.cost, Cond.cost, sr2soRArgs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  simp only [Expr.val, hL2R, hA0, hs0]
  refine Ends.setThen ?_ ⟨⟨trivial, by simp only [Expr.Safe]; omega, by
      simp only [Expr.val, Op.eval, Function.update_apply, show 12 + m ≠ 14 + m by omega,
        if_false, hL2R, abs_le]; push_cast; constructor <;> omega⟩, by
      simp only [Limits.Addr, Expr.val, Op.eval, Function.update_apply,
        show 12 + m ≠ 14 + m by omega, if_false, hL2R]; push_cast; constructor <;> omega⟩
      (by simp only [Expr.cost, Cond.cost, sr2soRArgs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  simp only [Expr.val, Op.eval, Function.update_apply, show 12 + m ≠ 14 + m by omega, if_false,
    hL2R, hA1, hs1]
  refine Ends.setLast ?_ ⟨⟨trivial, by simp only [Expr.Safe]; omega, by
      simp only [Expr.val, Op.eval, Function.update_apply, show 12 + m ≠ 14 + m by omega,
        show 12 + m ≠ 15 + m by omega, if_false, hL2R, abs_le]; push_cast; constructor <;> omega⟩,
      trivial, by
      simp only [Expr.val, Op.eval, Function.update_apply, show 12 + m ≠ 14 + m by omega,
        show 12 + m ≠ 15 + m by omega, show 13 + m ≠ 14 + m by omega,
        show 13 + m ≠ 15 + m by omega, if_false, hL2R, hL2r, abs_le]
      push_cast; constructor <;> omega⟩
      (by simp only [Expr.cost, Cond.cost, sr2soRArgs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  simp only [Expr.val, Op.eval, Function.update_apply, show 12 + m ≠ 14 + m by omega,
    show 12 + m ≠ 15 + m by omega, show 13 + m ≠ 14 + m by omega,
    show 13 + m ≠ 15 + m by omega, if_false, hL2R, hL2r]
  refine ⟨fun j hj => ?_, ?_, ?_, ?_, ?_, hseg, hkeep⟩
  · simp [show j ≠ 16 + m by omega, show j ≠ 15 + m by omega, show j ≠ 14 + m by omega, hL2,
      show j ≠ 13 + m by omega, hL1lo j hj]
  · simp [hL2R]
  · simp
  · simp
  · simp

/-- **Stage 2a**: `Lg = max 1 (log₂ N)`. -/
theorem sr2so_log_ends {lim : Limits} {P : Program} {d m iLog : ℕ} {loc μ : ℕ → ℤ} {N : ℕ}
    {s : Stmt} {T : ℕ} {Q : State → Prop}
    (hlog : P[iLog]? = some akkLgLog2Body) (hN0 : loc 0 = N) (hN : 1 ≤ N)
    (hNw : ((2 * N + 2 : ℕ) : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hrest : ∀ loc' : ℕ → ℤ, (∀ j, j ≠ 11 + m → loc' j = loc j) →
      loc' (11 + m) = (max 1 (Nat.log2 N) : ℕ) → Ends lim P d s ⟨loc', μ⟩ T Q) :
    Ends lim P d (.call iLog [v 0] (11 + m) ;;
        .ite (v (11 + m) <' k 1) (.set (11 + m) (k 1)) .skip ;; s) ⟨loc, μ⟩
      (T + 20 * Nat.log2 N + 40) Q := by
  have hM : Meets lim P iLog (d + 1) [(N : ℤ)] μ (20 * Nat.log 2 N + 25)
      (fun r μ' => r = (Nat.log 2 N : ℤ) ∧ μ' = μ) :=
    Meets.of_body hlog ((akkLgLog2_ends hN hNw).mono le_rfl fun σ h => h)
  have hc1 : ([v 0].map Expr.cost).sum = 1 := rfl
  rw [Nat.log2_eq_log_two] at hrest ⊢
  refine Ends.callThen hM (fun r μ' hp => ?_) ⟨by simp, by simp [hN0]⟩ hd
    (by simp only [Expr.cost, Cond.cost, hc1]; omega)
  obtain ⟨rfl, rfl⟩ := hp
  refine Ends.iteThen (fun hc => ?_) (fun hc => ?_) ⟨trivial, by simp only [Expr.Safe]; omega⟩
    (by simp only [Expr.cost, Cond.cost]; omega)
  · have h0 : Nat.log 2 N = 0 := by
      simp only [Cond.Holds, Expr.val, Function.update_self] at hc; omega
    refine Ends.setThen ?_ (by simp only [Expr.Safe]; omega)
      (by simp only [Expr.cost, Cond.cost, hc1]; omega)
    refine (hrest _ (fun j hj => by simp [hj]) (by simp [h0])).mono (by simp only [Expr.cost, Cond.cost, hc1]; omega) (fun _ h => h)
  · have h0 : 1 ≤ Nat.log 2 N := by
      simp only [Cond.Holds, Expr.val, Function.update_self] at hc; omega
    refine Ends.skipThen ((hrest _ (fun j hj => by simp [hj]) (by
      simp [max_eq_right h0])).mono (by simp only [Expr.cost, Cond.cost, hc1]; omega) (fun _ h => h))

/-! ## 4. Stage 3: dispatch -/

theorem sr2so_disp_ends {lim : Limits} {P : Program} {d m T : ℕ} {loc μ : ℕ → ℤ} {vals : List ℤ}
    {post : ℤ → (ℕ → ℤ) → Prop} (f : ℕ) (hf : loc (14 + m) = (f : ℤ)) (hd : d < lim.depth)
    (hsafe : ∀ e ∈ sr2soPArgs m, e.Safe lim ⟨loc, μ⟩)
    (hvals : (sr2soPArgs m).map (·.val ⟨loc, μ⟩) = vals) :
    ∀ (es : List ℕ) (j : ℕ), j ≤ f → f < j + es.length → ((j + es.length : ℕ) : ℤ) ≤ lim.word →
      Meets lim P (es.getD (f - j) 0) (d + 1) vals μ T post →
      Ends lim P d (sr2soDisp m j es) ⟨loc, μ⟩ (T + 4 * es.length + 30)
        (fun σ => post (σ.loc 0) σ.mem)
  | [], j, _, hf', _, _ => by simp at hf'; omega
  | e :: es, j, hj, hf', hw, hM => by
    simp only [List.length_cons] at hf' hw
    simp only [sr2soDisp]
    refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) ?_ ?_
    · have hfj : f = j := by
        simp only [Cond.Holds, Expr.val, hf] at hc
        exact_mod_cast hc
      subst hfj
      simp only [Nat.sub_self, List.getD_cons_zero] at hM
      refine Ends.callLast hM (fun r μ' h => by simpa using h) ⟨hsafe, hvals⟩ hd ?_
      simp only [sr2soPArgs, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, List.length_cons]
      omega
    · have hfj : f ≠ j := by
        intro hfj; apply hc
        simp only [Cond.Holds, Expr.val, hf, hfj]
      have hget : (e :: es).getD (f - j) 0 = es.getD (f - (j + 1)) 0 := by
        obtain ⟨t, ht⟩ : ∃ t, f - j = t + 1 := ⟨f - j - 1, by omega⟩
        rw [ht, List.getD_cons_succ]
        congr 1
        omega
      rw [hget] at hM
      have := sr2so_disp_ends f hf hd hsafe hvals es (j + 1) (by omega) (by omega)
        (le_trans (by push_cast; omega) hw) hM
      exact this.mono (by simp only [Cond.cost, Expr.cost, List.length_cons]; omega) (fun _ h => h)
    · simp only [Cond.Safe, Expr.Safe]
      exact ⟨trivial, le_trans (by push_cast; omega) hw⟩
    · simp only [Cond.cost, Expr.cost]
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
# S2a part 2 (child solutions), the top procedure (`ModSr2StepCorrSolsTop`)

`sr2so_top_ends`: the whole procedure `0` (stage 1 copy, `log₂`, route call, dispatch) as one
`Ends`, given the route call and the pipeline calls as `Meets` hypotheses on the memories that
arise.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Stage 2b block. -/
def sr2soRB (m iRoute : ℕ) : Stmt :=
  .set (12 + m) (v (7 + m) +' k m +' v (9 + m)) ;;
  .call iRoute (sr2soRArgs m) (13 + m) ;;
  .set (14 + m) (M (v (12 + m))) ;;
  .set (15 + m) (M (v (12 + m) +' k 1)) ;;
  .set (16 + m) (v (12 + m) +' k 2 +' v (13 + m))

/-- **Procedure `0`** (the `log₂` routine is procedure `iLog`). -/
def sr2soTop (m iLog iRoute : ℕ) (ents : List ℕ) : Stmt :=
  sr2soPrepSt m ;; (.call iLog [v 0] (11 + m) ;;
    (.ite (v (11 + m) <' k 1) (.set (11 + m) (k 1)) .skip ;; (sr2soRB m iRoute ;; sr2soDisp m 0 ents)))

theorem sr2so_top_ends {lim : Limits} {Prog : Program} {dp m iLog iRoute : ℕ} {ents : List ℕ}
    {μ : ℕ → ℤ} {N w H TUP TEND OUT SIG p κ : ℕ} {es σs es' : List ℕ} {swb : ℤ} {Tr Tp : ℕ}
    {post : ℤ → (ℕ → ℤ) → Prop}
    (hlog : Prog[iLog]? = some akkLgLog2Body) (hes : es.length = m)
    (hTT : TUP ≤ TEND) (hH : H + 16 ≤ TEND) (hOT : TEND ≤ OUT)
    (h14 : μ (H + 14) = SIG) (h15 : μ (H + 15) = σs.length) (hpop : μ H = p)
    (hsig : ∀ q (hq : q < σs.length), SIG + q < TEND ∧ μ (SIG + q) = (σs[q] : ℤ))
    (hN : 1 ≤ N)
    (hsp : OUT + 4 * (TEND - TUP) ^ 3 + m + σs.length + 2 + es'.length ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h64 : (64 : ℤ) ≤ lim.word)
    (hNw : ((2 * N + 2 : ℕ) : ℤ) ≤ lim.word) (hd : dp < lim.depth)
    (hents : ((ents.length : ℕ) : ℤ) ≤ lim.word) (hκ : κ < ents.length)
    (hR : ∀ μ1 : ℕ → ℤ,
      (∀ q (hq : q < (es ++ σs).length),
        μ1 (OUT + 4 * (TEND - TUP) ^ 3 + q) = ((es ++ σs)[q] : ℤ)) →
      (∀ a < OUT + 4 * (TEND - TUP) ^ 3, μ1 a = μ a) →
      Meets lim Prog iRoute (dp + 1)
        [((max 1 (Nat.log2 N) : ℕ) : ℤ), (p : ℤ), (m : ℤ), (σs.length : ℤ),
          ((OUT + 4 * (TEND - TUP) ^ 3 : ℕ) : ℤ),
          ((OUT + 4 * (TEND - TUP) ^ 3 + m + σs.length : ℕ) : ℤ)] μ1 Tr
        (fun res μ' => res = (es'.length : ℤ) ∧
          Seg μ' (OUT + 4 * (TEND - TUP) ^ 3 + m + σs.length)
            ((κ : ℤ) :: swb :: es'.map (fun e : ℕ => (e : ℤ))) ∧
          ∀ a < OUT + 4 * (TEND - TUP) ^ 3 + m + σs.length, μ' a = μ1 a))
    (hP : ∀ μ2 : ℕ → ℤ, (∀ a < OUT + 4 * (TEND - TUP) ^ 3, μ2 a = μ a) →
      Seg μ2 (OUT + 4 * (TEND - TUP) ^ 3 + m + σs.length)
        ((κ : ℤ) :: swb :: es'.map (fun e : ℕ => (e : ℤ))) →
      Meets lim Prog (ents.getD κ 0) (dp + 1)
        [(N : ℤ), ((2 ^ w : ℕ) : ℤ), (H : ℤ), (TUP : ℤ), (TEND : ℤ), (OUT : ℤ), swb,
          ((OUT + 4 * (TEND - TUP) ^ 3 + m + σs.length + 2 : ℕ) : ℤ),
          ((OUT + 4 * (TEND - TUP) ^ 3 + m + σs.length + 2 + es'.length : ℕ) : ℤ)] μ2 Tp post) :
    Ends lim Prog dp (sr2soTop m iLog iRoute ents) ⟨frame (sr2soVals N w H TUP TEND OUT es), μ⟩
      (5 * m + 20 * σs.length + Tr + Tp + 4 * ents.length + 20 * Nat.log2 N + 300)
      (fun σ => post (σ.loc 0) σ.mem) := by
  set W := OUT + 4 * (TEND - TUP) ^ 3 with hW
  unfold sr2soTop
  refine Ends.pieceThen (sr2so_prep_ends (P := Prog) (d := dp) (m := m) (N := N) (w := w)
    (es := es) hTT hH hOT h14 h15 hsig (by omega) hsw (le_trans (by norm_num) h64))
    (fun σ1 hσ1 => ?_) (by omega)
  obtain ⟨loc1, μ1⟩ := σ1
  obtain ⟨l1, l7, l9, m1, m2, m3⟩ := hσ1
  dsimp only at l1 l7 l9 m1 m2 m3
  have hF0 : frame (sr2soVals N w H TUP TEND OUT es) 0 = N := by simp [sr2soVals]
  have hF1 : frame (sr2soVals N w H TUP TEND OUT es) 1 = ((2 ^ w : ℕ) : ℤ) := by simp [sr2soVals]
  have hF2 : frame (sr2soVals N w H TUP TEND OUT es) 2 = H := by simp [sr2soVals]
  have hF3 : frame (sr2soVals N w H TUP TEND OUT es) 3 = TUP := by simp [sr2soVals]
  have hF4 : frame (sr2soVals N w H TUP TEND OUT es) 4 = TEND := by simp [sr2soVals]
  have hF5 : frame (sr2soVals N w H TUP TEND OUT es) 5 = OUT := by simp [sr2soVals]
  have hin : ∀ q (hq : q < (es ++ σs).length), μ1 (W + q) = ((es ++ σs)[q] : ℤ) := by
    intro q hq
    rw [List.getElem_append]
    split_ifs with h
    · rw [m1 q (by omega)]; simp [List.getElem?_eq_getElem h]
    · have hq' : q - es.length < σs.length := by simp at hq; omega
      have := m2 (q - es.length) hq'
      have he : W + q = W + m + (q - es.length) := by omega
      rw [he, this]
  have hR1 := hR μ1 hin m3
  refine (sr2so_log_ends (m := m) (N := N) (s := sr2soRB m iRoute ;; sr2soDisp m 0 ents)
    (T := Tr + 60 + (Tp + 4 * ents.length + 30)) hlog (by rw [l1 0 (by omega), hF0]) hN hNw hd
    (fun loc' e1 e2 => ?_)).mono (by omega) (fun _ h => h)
  have hL2 : loc' 2 = H := by rw [e1 2 (by omega), l1 2 (by omega), hF2]
  have hpop1 : μ1 (loc' 2).toNat = p := by
    rw [hL2, Int.toNat_natCast, m3 H (by omega), hpop]
  refine Ends.pieceThen (sr2so_routeB_ends (iRoute := iRoute) (W := W) (nS := σs.length)
    (Lg := max 1 (Nat.log2 N)) (p := p) (κ := κ) (swb := swb) (es' := es') (Tr := Tr)
    (by rw [e1 _ (by omega), l7]) (by rw [e1 _ (by omega), l9]) e2 (by rw [hL2]; positivity) hpop1
    (by rw [hL2, Int.toNat_natCast]; omega) (by omega) hsw hd hR1)
    (fun σ2 hσ2 => ?_) (by omega)
  obtain ⟨loc2, μ2⟩ := σ2
  obtain ⟨k1, k12, k14, k15, k16, kseg, kkeep⟩ := hσ2
  dsimp only at k1 k12 k14 k15 k16 kseg kkeep
  have hag : ∀ a < W, μ2 a = μ a := fun a ha => by rw [kkeep a (by omega), m3 a ha]
  have hM := hP μ2 hag kseg
  have hlo : ∀ j < 6, loc2 j = frame (sr2soVals N w H TUP TEND OUT es) j := fun j hj => by
    rw [k1 j (by omega), e1 j (by omega), l1 j (by omega)]
  have hWw : ((W + m + σs.length + 2 + es'.length : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast hsp) hsw
  refine (sr2so_disp_ends (m := m) (T := Tp) κ k14 hd ?_ ?_ ents 0 (Nat.zero_le _)
    (by omega) (by simpa using hents) (by simpa using hM)).mono
    (by omega) (fun _ h => h)
  · intro e he
    simp only [sr2soPArgs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try trivial
    refine ⟨trivial, by simp only [Expr.Safe]; omega, ?_⟩
    simp only [Expr.val, Op.eval, k12, abs_le]; push_cast at hWw ⊢; constructor <;> omega
  · simp only [sr2soPArgs, List.map_cons, List.map_nil, Expr.val, Op.eval, hlo 0 (by omega),
      hlo 1 (by omega), hlo 2 (by omega), hlo 3 (by omega), hlo 4 (by omega), hlo 5 (by omega),
      hF0, hF1, hF2, hF3, hF4, hF5, k12, k15, k16]
    push_cast; ring_nf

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
# S2a part 2: child solutions (`ModSr2StepCorrSols`)

Procedure `0` is `sr2soTop`
(`ModSr2StepCorrSolsTop`); procedure `1` is the `log₂` routine; behind them the route program,
then the pipeline of every kid (`sr2cdLink`).

* Defs: the contracts.
* Bd: polylog bounds on `es` and `σs`.
* Prep: the RAM stages.
* Need: the need, unpacking it, and the time arithmetic.
* Top: procedure 0 as one `Ends`.
* This file: linking and the theorem.

Pitfalls:
* `set` variables (`X`, `W0`, `ROUT`, `c0`) do not unfold for omega. Use `show … by omega` or
  `rw [hW0, hX] at h`.
* `push_cast` on a cast `List.sum` breaks linarith. Use explicit `calc` or `le_of_eq` instead.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Linking -/

/-- Programs behind procedures `0, 1`: the route, then the kid pipelines. -/
def sr2soPs {n : ℕ} (Pr : Program) (Pp : Fin n → Program) : ℕ → Program
  | 0 => Pr
  | j + 1 => if h : j < n then Pp ⟨j, h⟩ else []

/-- Entry of the pipeline of kid `j`. -/
def sr2soEnt {n : ℕ} (Pr : Program) (Pp : Fin n → Program) (ip : Fin n → ℕ) (j : ℕ) : ℕ :=
  (if h : j < n then ip ⟨j, h⟩ else 0) + (2 + ∑ t ∈ Finset.range (j + 1), (sr2soPs Pr Pp t).length)

def sr2soEnts {n : ℕ} (Pr : Program) (Pp : Fin n → Program) (ip : Fin n → ℕ) : List ℕ :=
  (List.range n).map (sr2soEnt Pr Pp ip)

/-- The linked program. -/
def sr2soProg {n : ℕ} (m ir : ℕ) (Pr : Program) (Pp : Fin n → Program) (ip : Fin n → ℕ) :
    Program :=
  sr2cdLink [sr2soTop m 1 (ir + 2) (sr2soEnts Pr Pp ip), akkLgLog2Body] (sr2soPs Pr Pp) (n + 1)

section Link

variable {n : ℕ} {m ir : ℕ} {Pr : Program} {Pp : Fin n → Program} {ip : Fin n → ℕ}

theorem sr2so_prog_pre1 : [sr2soTop m 1 (ir + 2) (sr2soEnts Pr Pp ip), akkLgLog2Body] <+:
    sr2soProg m ir Pr Pp ip :=
  sr2cdLink_prefix _ _ (Nat.zero_le _)

theorem sr2so_prog_get0 (R : Program) :
    (sr2soProg m ir Pr Pp ip ++ R)[0]? = some (sr2soTop m 1 (ir + 2) (sr2soEnts Pr Pp ip)) := by
  obtain ⟨t, ht⟩ := (sr2so_prog_pre1 (m := m) (ir := ir) (Pr := Pr) (Pp := Pp) (ip := ip))
  rw [← ht, List.append_assoc]; rfl

theorem sr2so_prog_get1 (R : Program) :
    (sr2soProg m ir Pr Pp ip ++ R)[1]? = some akkLgLog2Body := by
  obtain ⟨t, ht⟩ := (sr2so_prog_pre1 (m := m) (ir := ir) (Pr := Pr) (Pp := Pp) (ip := ip))
  rw [← ht, List.append_assoc]; rfl

theorem sr2so_route_meets {lim : Limits} {d T : ℕ} {vals : List ℤ} {μ : ℕ → ℤ}
    {post : ℤ → (ℕ → ℤ) → Prop} (h : Meets lim (Pr ++ []) ir d vals μ T post) (R : Program) :
    Meets lim (sr2soProg m ir Pr Pp ip ++ R) (ir + 2) d vals μ T post := by
  have hb := sr2cd_meets_behind
    (Q := [sr2soTop m 1 (ir + 2) (sr2soEnts Pr Pp ip), akkLgLog2Body]) (P := sr2soPs Pr Pp 0) h
  have hpre := sr2cdLink_prefix [sr2soTop m 1 (ir + 2) (sr2soEnts Pr Pp ip), akkLgLog2Body]
    (sr2soPs Pr Pp) (show 1 ≤ n + 1 by omega)
  exact sr2cd_meets_prefix hpre (by simpa [sr2cdLink] using hb) R

theorem sr2so_pipe_meets (i : Fin n) {lim : Limits} {d T : ℕ} {vals : List ℤ} {μ : ℕ → ℤ}
    {post : ℤ → (ℕ → ℤ) → Prop} (h : Meets lim (Pp i ++ []) (ip i) d vals μ T post)
    (R : Program) :
    Meets lim (sr2soProg m ir Pr Pp ip ++ R) ((sr2soEnts Pr Pp ip).getD i.val 0) d vals μ T post := by
  have h' : Meets lim (sr2soPs Pr Pp (i.val + 1) ++ []) (ip i) d vals μ T post := by
    simpa [sr2soPs, i.isLt] using h
  have hb := sr2cd_meets_behind
    (Q := sr2cdLink [sr2soTop m 1 (ir + 2) (sr2soEnts Pr Pp ip), akkLgLog2Body] (sr2soPs Pr Pp)
      (i.val + 1)) h'
  rw [sr2cdLink_length] at hb
  have hpre := sr2cdLink_prefix [sr2soTop m 1 (ir + 2) (sr2soEnts Pr Pp ip), akkLgLog2Body]
    (sr2soPs Pr Pp) (show i.val + 2 ≤ n + 1 by omega)
  have hent : (sr2soEnts Pr Pp ip).getD i.val 0 = ip i +
      ([sr2soTop m 1 (ir + 2) (sr2soEnts Pr Pp ip), akkLgLog2Body].length +
        ∑ t ∈ Finset.range (i.val + 1), (sr2soPs Pr Pp t).length) := by
    simp [sr2soEnts, sr2soEnt, List.getD_eq_getElem?_getD, i.isLt]
  rw [hent]
  exact sr2cd_meets_prefix hpre (by simpa [sr2cdLink] using hb) R

end Link

/-! ## 2. The tuple header -/

/-- Pop word, `σs` address, length and contents, and `σs` inside `[TUP, TEND)` (the `−1` trick). -/
theorem sr2so_tup_facts {numR numJ w nP : ℕ} {c : Sr2Tup numR numJ w nP} {μ : ℕ → ℤ}
    {H TUP TEND : ℕ}
    (hat : ∀ μ'' : ℕ → ℤ, (∀ a, TUP ≤ a → a < TEND → μ'' a = μ a) → Sr2TupAt μ'' H c)
    (hH : TUP ≤ H) (hH' : H + 16 ≤ TEND) :
    ∃ SIG : ℕ, μ H = (c.pop : ℤ) ∧ μ (H + 14) = (SIG : ℤ) ∧ μ (H + 15) = (c.sig.length : ℤ) ∧
      ∀ q (hq : q < c.sig.length), SIG + q < TEND ∧ μ (SIG + q) = (c.sig[q] : ℤ) := by
  classical
  let μ'' : ℕ → ℤ := fun a => if TUP ≤ a ∧ a < TEND then μ a else -1
  have hag : ∀ a, TUP ≤ a → a < TEND → μ'' a = μ a := fun a h1 h2 => by simp [μ'', h1, h2]
  have hin : ∀ a, μ'' a ≠ -1 → TUP ≤ a ∧ a < TEND := by
    intro a ha; by_contra hc; exact ha (by simp [μ'', hc])
  obtain ⟨-, -, -, -, -, SIG, -, -, hpop, -, -, -, -, -, -, -, -, -, -, -, -, -, h14, h15, hsig, -⟩ :=
    hat μ'' hag
  refine ⟨SIG, by rw [← hag H hH (by omega)]; exact hpop,
    by rw [← hag (H + 14) (by omega) (by omega)]; exact h14,
    by rw [← hag (H + 15) (by omega) (by omega)]; exact h15, fun q hq => ?_⟩
  have h := hsig q hq
  have hr := hin (SIG + q) (by rw [h]; omega)
  exact ⟨hr.2, by rw [← hag _ hr.1 hr.2]; exact h⟩

/-! ## 3. The theorem -/

theorem sr2so_lg_le_self {N : ℕ} (hN : 1 ≤ N) : max 1 (Nat.log2 N) ≤ N := by
  rw [Nat.log2_eq_log_two]
  exact max_le hN (Nat.log_le_self 2 N)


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
# `sr2so_cost_le`, helper lemmas (`ModSr2StepCorrCostLem`)

* dyadic caps: division bound `N^y ≤ 2^{Bd+1} 2^{⌊ℓ z⌋}` (`sr2cc_dy_div`), name-batch ratio
  `P = 1 + n/2^{dyA − dyX} ≤ 3 N^e` (`sr2cc_P_le`), `w + 1 ≤ 6 (log N + 1)` (`sr2cc_w_le`);
* the parent bound `Bd` (`sr2ccBd`): the unswapped child's `R, A, B ≤ Bd`;
* the population shares are `≥ 0` (`sr2cc_pop_r_nonneg`, nested `h ≥ 0`), so `X_c ≥ 0`;
* exponent facts of the route (`sr2cc_expo`), the oriented child (`sr2ccOr`), `I ≤ redI`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Dyadic caps -/

/-- `N^y ≤ 2^{Bd+1} · 2^{⌊ℓ z⌋}` for `y ≤ z`, `y ≤ Bd`, `0 ≤ z`, `0 ≤ Bd`. -/
theorem sr2cc_dy_div {N : ℕ} (hN : 1 ≤ N) {y z Bd : ℚ} (hyz : y ≤ z) (hyB : y ≤ Bd)
    (hz : 0 ≤ z) (hB : 0 ≤ Bd) :
    (N : ℝ) ^ (y : ℝ) ≤
      (2 : ℝ) ^ ((Bd : ℝ) + 1) * ((2 ^ srDyadicExpExact (Nat.log2 N) z : ℕ) : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hB' : (0 : ℝ) ≤ Bd := by exact_mod_cast hB
  have hc1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((Bd : ℝ) + 1) :=
    Real.one_le_rpow (by norm_num) (by linarith)
  have hp1 : (1 : ℝ) ≤ ((2 ^ srDyadicExpExact (Nat.log2 N) z : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_two_pow
  rcases le_or_gt y 0 with hy | hy
  · have : (N : ℝ) ^ (y : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN1 (by exact_mod_cast hy)
    nlinarith
  · have hge := srExpSizeExact_ge_rpow hN hy.le
    have hmono : srExpSizeExact N y ≤ 2 ^ srDyadicExpExact (Nat.log2 N) z :=
      Nat.pow_le_pow_right (by norm_num) (srDyadicExpExact_mono _ hy.le hyz)
    have hmono' : (srExpSizeExact N y : ℝ) ≤ ((2 ^ srDyadicExpExact (Nat.log2 N) z : ℕ) : ℝ) := by
      exact_mod_cast hmono
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((y : ℝ) + 1) := by positivity
    have hyB' : (y : ℝ) ≤ Bd := by exact_mod_cast hyB
    have h2le : (2 : ℝ) ^ ((y : ℝ) + 1) ≤ (2 : ℝ) ^ ((Bd : ℝ) + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h1 : (N : ℝ) ^ (y : ℝ) ≤ (2 : ℝ) ^ ((y : ℝ) + 1) * (srExpSizeExact N y : ℝ) := by
      rw [one_div_mul_eq_div, div_le_iff₀ h2pos] at hge; linarith
    calc (N : ℝ) ^ (y : ℝ) ≤ (2 : ℝ) ^ ((y : ℝ) + 1) * (srExpSizeExact N y : ℝ) := h1
      _ ≤ (2 : ℝ) ^ ((Bd : ℝ) + 1) * ((2 ^ srDyadicExpExact (Nat.log2 N) z : ℕ) : ℝ) :=
          mul_le_mul h2le hmono' (by positivity) (by positivity)

/-- Name-batch count: `n ≤ 2^{⌊ℓt⌋}` and `t + max x 0 ≤ a + e` give
`n ≤ 2^{⌊ℓe⌋ + 1} · 2^{⌊ℓa⌋ − ⌊ℓx⌋}`. -/
theorem sr2cc_dy_ratio (Lg : ℕ) {n : ℕ} {t a x e : ℚ} (ht : 0 ≤ t) (ha : 0 ≤ a) (he : 0 ≤ e)
    (hn : n ≤ 2 ^ srDyadicExpExact Lg t) (hle : t + max x 0 ≤ a + e) :
    n ≤ 2 ^ (srDyadicExpExact Lg e + 1) *
      2 ^ (srDyadicExpExact Lg a - srDyadicExpExact Lg x) := by
  have hx' : srDyadicExpExact Lg x = srDyadicExpExact Lg (max x 0) := by
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, srDyadicExpExact_of_nonpos _ h, srDyadicExpExact_zero]
    · rw [max_eq_left h]
  set dx := srDyadicExpExact Lg x with hdx
  have hm0 : (0 : ℚ) ≤ max x 0 := le_max_right _ _
  have h1 : srDyadicExpExact Lg t + dx ≤ srDyadicExpExact Lg a + srDyadicExpExact Lg e + 1 := by
    rw [hx']
    refine (srDyadicExpExact_add_le Lg ht hm0).trans ?_
    refine (srDyadicExpExact_mono Lg (add_nonneg ht hm0) hle).trans ?_
    exact srDyadicExpExact_add_le_succ Lg ha he
  have h2 : n * 2 ^ dx ≤ 2 ^ (srDyadicExpExact Lg e + 1) *
      2 ^ (srDyadicExpExact Lg a - dx) * 2 ^ dx := by
    calc n * 2 ^ dx ≤ 2 ^ srDyadicExpExact Lg t * 2 ^ dx := Nat.mul_le_mul_right _ hn
      _ = 2 ^ (srDyadicExpExact Lg t + dx) := by rw [pow_add]
      _ ≤ 2 ^ (srDyadicExpExact Lg e + 1 + ((srDyadicExpExact Lg a - dx) + dx)) := by
          apply Nat.pow_le_pow_right (by norm_num); omega
      _ = _ := by rw [mul_assoc, ← pow_add, ← pow_add]
  exact Nat.le_of_mul_le_mul_right h2 (by positivity)

/-- **Name batches**: `1 + n / 2^{⌊ℓa⌋ − ⌊ℓx⌋} ≤ 3 N^e`. -/
theorem sr2cc_P_le {N : ℕ} (hN : 1 ≤ N) {n : ℕ} {t a x e : ℚ} (ht : 0 ≤ t) (ha : 0 ≤ a)
    (he : 0 ≤ e) (hn : n ≤ srExpSizeExact N t) (hle : t + max x 0 ≤ a + e) :
    1 + (n : ℝ) / ((2 ^ (srDyadicExpExact (Nat.log2 N) a -
        srDyadicExpExact (Nat.log2 N) x) : ℕ) : ℝ) ≤ 3 * (N : ℝ) ^ (e : ℝ) := by
  have hr := sr2cc_dy_ratio (Nat.log2 N) ht ha he hn hle
  have hpos : (0 : ℝ) < ((2 ^ (srDyadicExpExact (Nat.log2 N) a -
      srDyadicExpExact (Nat.log2 N) x) : ℕ) : ℝ) := by positivity
  have hsz : (srExpSizeExact N e : ℝ) ≤ (N : ℝ) ^ (e : ℝ) := srExpSizeExact_le_rpow hN he
  have hsz' : ((2 ^ srDyadicExpExact (Nat.log2 N) e : ℕ) : ℝ) ≤ (N : ℝ) ^ (e : ℝ) := hsz
  have hr' : (n : ℝ) ≤ 2 * ((2 ^ srDyadicExpExact (Nat.log2 N) e : ℕ) : ℝ) *
      ((2 ^ (srDyadicExpExact (Nat.log2 N) a - srDyadicExpExact (Nat.log2 N) x) : ℕ) : ℝ) := by
    have : (n : ℝ) ≤ ((2 ^ (srDyadicExpExact (Nat.log2 N) e + 1) *
        2 ^ (srDyadicExpExact (Nat.log2 N) a - srDyadicExpExact (Nat.log2 N) x) : ℕ) : ℝ) := by
      exact_mod_cast hr
    refine this.trans (le_of_eq ?_)
    push_cast; ring
  have hdiv : (n : ℝ) / ((2 ^ (srDyadicExpExact (Nat.log2 N) a -
      srDyadicExpExact (Nat.log2 N) x) : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ (e : ℝ) := by
    rw [div_le_iff₀ hpos]
    refine hr'.trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hpos.le
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (e : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by exact_mod_cast he)
  linarith

/-- `w + 1 ≤ 6 (log N + 1)` at a tight order `w` of an order exponent `wo ≤ 1`. -/
theorem sr2cc_w_le {N : ℕ} (hN : 2 ≤ N) {wo : ℚ} (hwo : wo ≤ 1) {w : ℕ}
    (hord : Sr2TightOrd N wo w) : (w : ℝ) + 1 ≤ 6 * (Real.log (N : ℝ) + 1) := by
  set dy := srDyadicExpExact (Nat.log2 N) wo with hdy
  have hw5 : w ≤ dy + 5 := by
    have h32 := hord.2
    have e : 32 * srExpSizeExact N wo = 2 ^ (dy + 5) := by
      rw [pow_add]; simp only [srExpSizeExact, ← hdy]; ring
    rw [e] at h32
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h32
  have hdyl : (dy : ℝ) ≤ (Nat.log2 N : ℝ) := by
    rcases le_total wo 0 with h | h
    · rw [hdy, srDyadicExpExact_of_nonpos _ h]; simp
    · have := srDyadicExpExact_le_mul (Nat.log2 N) h
      have hw1 : (wo : ℝ) ≤ 1 := by exact_mod_cast hwo
      have hl0 : (0 : ℝ) ≤ (Nat.log2 N : ℝ) := Nat.cast_nonneg _
      nlinarith
  have hlog : (Nat.log2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h2 : ((2 ^ Nat.log2 N : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.log2_self_le (by omega)
    have := Real.log_le_log (by positivity) h2
    rw [Nat.cast_pow, Real.log_pow] at this
    simpa using this
  have hl2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hl0 : (0 : ℝ) ≤ (Nat.log2 N : ℝ) := Nat.cast_nonneg _
  have hw : (w : ℝ) ≤ (dy : ℝ) + 5 := by exact_mod_cast hw5
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  nlinarith

/-! ## 2. Parent bound and population shares -/

/-- `Σ_j λ_j f_j ≤ Σ_j |f_j|` for convex weights. -/
theorem sr2cc_mix_le (L : Sr2LaySpec) {xs : List ℚ} (h0 : ∀ j, 0 ≤ L.lam xs j)
    (h1 : ∑ j, L.lam xs j = 1) (f : Fin L.nb → ℚ) : L.mix xs f ≤ ∑ j, |f j| := by
  unfold Sr2LaySpec.mix
  apply Finset.sum_le_sum
  intro j _
  have hl1 : L.lam xs j ≤ 1 := by
    rw [← h1]; exact Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ j)
  calc L.lam xs j * f j ≤ L.lam xs j * |f j| := mul_le_mul_of_nonneg_left (le_abs_self _) (h0 j)
    _ ≤ 1 * |f j| := mul_le_mul_of_nonneg_right hl1 (abs_nonneg _)
    _ = |f j| := one_mul _

theorem sr2cc_mix_sub (L : Sr2LaySpec) (xs : List ℚ) (f g : Fin L.nb → ℚ) :
    L.mix xs f - L.mix xs g = L.mix xs (fun j => f j - g j) := by
  unfold Sr2LaySpec.mix; rw [← Finset.sum_sub_distrib]; congr 1; ext j; ring

theorem sr2cc_mix_add (L : Sr2LaySpec) (xs : List ℚ) (f g : Fin L.nb → ℚ) :
    L.mix xs f + L.mix xs g = L.mix xs (fun j => f j + g j) := by
  unfold Sr2LaySpec.mix; rw [← Finset.sum_add_distrib]; congr 1; ext j; ring

theorem sr2cc_mix_nonneg (L : Sr2LaySpec) {xs : List ℚ} (h0 : ∀ j, 0 ≤ L.lam xs j)
    (f : Fin L.nb → ℚ) (hf : ∀ j, 0 ≤ f j) : 0 ≤ L.mix xs f :=
  Finset.sum_nonneg fun j _ => mul_nonneg (h0 j) (hf j)

/-- The parent bound of a layout spec: `Σ_j (|R_j| + |A_j| + |B_j| + Σ_{p<np} (|t| + |r| + |y| + |D|))`. -/
def sr2ccBd (L : Sr2LaySpec) : ℚ :=
  ∑ j, (|(L.blk j).s.R| + |(L.blk j).s.A| + |(L.blk j).s.B| +
    ∑ p ∈ Finset.range L.np,
      (|(L.pop j p).t| + |(L.pop j p).r| + |(L.pop j p).y| + |(L.pop j p).D|))

theorem sr2ccBd_nonneg (L : Sr2LaySpec) : 0 ≤ sr2ccBd L := by
  unfold sr2ccBd; positivity

theorem sr2cc_pop_abs (L : Sr2LaySpec) (j : Fin L.nb) {p : ℕ} (hp : p < L.np) :
    |(L.pop j p).t| + |(L.pop j p).r| + |(L.pop j p).y| + |(L.pop j p).D| ≤
      ∑ p ∈ Finset.range L.np,
        (|(L.pop j p).t| + |(L.pop j p).r| + |(L.pop j p).y| + |(L.pop j p).D|) :=
  Finset.single_le_sum (f := fun p => |(L.pop j p).t| + |(L.pop j p).r| + |(L.pop j p).y| +
    |(L.pop j p).D|) (fun _ _ => by positivity) (Finset.mem_range.2 hp)

theorem sr2cc_exch_nonneg (N : ℕ) (e : ℕ) : 0 ≤ srExchRate N e := by
  unfold srExchRate; positivity

/-- **The unswapped child is bounded** by the parent bound. -/
theorem sr2cc_child_bd {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {N : ℕ}
    {es σs : List ℕ} {p : ℕ} (hdom : S.dom (es.map (srExchRate N))) (hp : p < L.np) :
    (sr2stChild S L N es σs p false).R ≤ sr2ccBd L ∧
      (sr2stChild S L N es σs p false).A ≤ sr2ccBd L ∧
      (sr2stChild S L N es σs p false).B ≤ sr2ccBd L := by
  have hst := hL.st _ hdom
  have h0 := hL.lam_nonneg _ hdom
  have h1 := hL.lam_sum _ hdom
  have hσ := sr2cc_exch_nonneg N σs.sum
  have hR : (sr2stChild S L N es σs p false).R =
      L.mix (es.map (srExchRate N)) (fun j => (L.blk j).s.R) -
        L.mix (es.map (srExchRate N)) (fun j => (L.pop j p).t) - srExchRate N σs.sum := by
    simp only [sr2stChild, Sr2Lists.child, hst, Sr2LaySpec.st]; simp; ring
  have hA : (sr2stChild S L N es σs p false).A =
      L.mix (es.map (srExchRate N)) (fun j => (L.blk j).s.A) +
        L.mix (es.map (srExchRate N)) (fun j => (L.pop j p).r) := by
    simp only [sr2stChild, Sr2Lists.child, hst, Sr2LaySpec.st]; simp
  have hB : (sr2stChild S L N es σs p false).B =
      L.mix (es.map (srExchRate N)) (fun j => (L.blk j).s.B) -
        L.mix (es.map (srExchRate N)) (fun j => (L.pop j p).y) -
        L.mix (es.map (srExchRate N)) (fun j => (L.pop j p).D) := by
    simp only [sr2stChild, Sr2Lists.child, hst, Sr2LaySpec.st]; simp
  have hsum : ∀ g : Fin L.nb → ℚ, (∀ j, |g j| ≤ |(L.blk j).s.R| + |(L.blk j).s.A| +
      |(L.blk j).s.B| + ∑ p ∈ Finset.range L.np,
        (|(L.pop j p).t| + |(L.pop j p).r| + |(L.pop j p).y| + |(L.pop j p).D|)) →
      L.mix (es.map (srExchRate N)) g ≤ sr2ccBd L := fun g hg =>
    (sr2cc_mix_le L h0 h1 g).trans (Finset.sum_le_sum fun j _ => hg j)
  refine ⟨?_, ?_, ?_⟩
  · rw [hR, sr2cc_mix_sub]
    have := hsum (fun j => (L.blk j).s.R - (L.pop j p).t) (fun j => by
      have hpa := sr2cc_pop_abs L j hp
      have := abs_sub (L.blk j).s.R (L.pop j p).t
      have := abs_nonneg (L.blk j).s.A; have := abs_nonneg (L.blk j).s.B
      have := abs_nonneg (L.pop j p).r; have := abs_nonneg (L.pop j p).y
      have := abs_nonneg (L.pop j p).D
      linarith)
    linarith
  · rw [hA, sr2cc_mix_add]
    exact hsum _ (fun j => by
      have hpa := sr2cc_pop_abs L j hp
      have := abs_add_le (L.blk j).s.A (L.pop j p).r
      have := abs_nonneg (L.blk j).s.R; have := abs_nonneg (L.blk j).s.B
      have := abs_nonneg (L.pop j p).t; have := abs_nonneg (L.pop j p).y
      have := abs_nonneg (L.pop j p).D
      linarith)
  · rw [hB, sr2cc_mix_sub, sr2cc_mix_sub]
    exact hsum _ (fun j => by
      have hpa := sr2cc_pop_abs L j hp
      have h1 := abs_sub ((L.blk j).s.B - (L.pop j p).y) (L.pop j p).D
      have h2 := abs_sub (L.blk j).s.B (L.pop j p).y
      have := abs_nonneg (L.blk j).s.R; have := abs_nonneg (L.blk j).s.A
      have := abs_nonneg (L.pop j p).t; have := abs_nonneg (L.pop j p).r
      linarith)

/-- Population shares of a checked block are nonnegative (nested: `h ≥ 0`; others `0`). -/
theorem sr2cc_pops_r {b : Sr2Block} (h : Sr2BlockOK b) : ∀ x ∈ sr2stBlockPops b, 0 ≤ x.r := by
  intro x hx
  unfold sr2stBlockPops at hx
  unfold Sr2BlockOK at h
  rcases hb : b.lrec with ⟨a, pw⟩ | ⟨v, loss⟩ | fw | ⟨pc, row, grouped⟩ | ⟨s0, ell, term, right⟩ <;>
    rw [hb] at hx h
  · simp at hx; rcases hx with rfl | rfl <;> simp
  · simp at hx; rw [hx]
  · simp at hx; rw [hx]
  · obtain ⟨-, -, -, hlog⟩ := h
    have hfam := (sr2ln_high_sound (by sr2_slack) hlog).family
    have hh : 0 ≤ row.h := by
      cases grouped
      · simp at hfam; rw [hfam.1]
      · simp at hfam; exact hfam.1.le
    cases grouped <;> cases hin : row.inside <;> simp [hin] at hx
    all_goals (try rcases hx with rfl | rfl) <;> simp [hh]
  · simp at hx; rw [hx]

theorem sr2cc_pop_r_nonneg {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (j : Fin L.nb) (p : ℕ) : 0 ≤ (L.pop j p).r := by
  unfold Sr2LaySpec.pop
  rw [List.getD_eq_getElem?_getD]
  cases h : (sr2stBlockPops (L.blk j))[p]? with
  | none => simp [sr2stPop0]
  | some x => exact sr2cc_pops_r (hL.blk j) x (List.mem_of_getElem? h)

/-- Facts of the unswapped child: `X, G ≥ 0`, `A − X ≥ 0`. -/
theorem sr2cc_child_XG {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {N : ℕ} {es σs : List ℕ} {p : ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    0 ≤ (sr2stChild S L N es σs p false).X ∧ 0 ≤ (sr2stChild S L N es σs p false).G ∧
      0 ≤ (sr2stChild S L N es σs p false).A - (sr2stChild S L N es σs p false).X ∧
      S.w (es.map (srExchRate N)) ≤ 1 := by
  obtain ⟨parent, t, -, hinv⟩ := hset _ hdom
  have h0 := hL.lam_nonneg _ hdom
  have hr := sr2cc_mix_nonneg L h0 (fun j => (L.pop j p).r) (fun j => sr2cc_pop_r_nonneg hL j p)
  have hσ := sr2cc_exch_nonneg N σs.sum
  have hsl : (0 : ℚ) ≤ sr2LSlack := by sr2_slack
  have hX := hinv.X_nonneg; have hG := hinv.G_nonneg; have hXw := hinv.X_le
  have hwl := hinv.w_lt; have hA := hinv.A_gt
  refine ⟨?_, ?_, ?_, by linarith⟩
  · simp only [sr2stChild, Sr2Lists.child]; simp; linarith
  · simp only [sr2stChild, Sr2Lists.child]; simp; linarith
  · simp only [sr2stChild, Sr2Lists.child]; simp; linarith

/-! ## 3. Oriented child and exponent facts -/

/-- The child in orientation `sw` (`true`: transposed). -/
def sr2ccOr (c : Sr2Lists) (sw : Bool) : Sr2Lists :=
  if sw then ⟨c.R, c.B, c.A, c.G, c.X⟩ else c

theorem sr2cc_child_or (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es σs : List ℕ) (p : ℕ)
    (sw : Bool) : sr2stChild S L N es σs p sw = sr2ccOr (sr2stChild S L N es σs p false) sw := by
  cases sw <;> rfl

/-- Pad parts. -/
def sr2ccPR (co k : Sr2Lists) : ℚ := max 0 (co.R - k.R)
def sr2ccPA (co k : Sr2Lists) : ℚ := max (max 0 (co.A - k.A)) ((co.A - co.X) - (k.A - k.X))
def sr2ccPB (co k : Sr2Lists) : ℚ := max (max 0 (co.B - k.B)) ((co.B - co.G) - (k.B - k.G))

theorem sr2cc_pad_eq (co k : Sr2Lists) :
    sr2stPad co k = sr2ccPR co k + sr2ccPA co k + sr2ccPB co k := rfl

/-- **Exponent facts** of a routed kid. -/
theorem sr2cc_expo {co k : Sr2Lists} {d q η : ℚ} (hR0 : 0 ≤ k.R) (hroom : Sr2KidRoom k d)
    (hF : sr2fsF k - d + sr2stPad co k ≤ sr2fsF co - q)
    (hX : 0 ≤ co.X) (hG : 0 ≤ co.G) :
    sr2fsF k - d ≤ co.R + co.A + co.B - q - sr2ccPR co k - sr2ccPA co k - sr2ccPB co k ∧
      0 ≤ sr2ccPR co k ∧ 0 ≤ sr2ccPA co k ∧ 0 ≤ sr2ccPB co k ∧
      sr2ccPA co k + sr2ccPB co k ≤ co.A + co.B - q ∧ q ≤ co.A ∧ q ≤ co.B ∧
      (co.A - co.X) + (co.B - co.G) ≤ co.R + co.A + co.B - q ∧ q ≤ d ∧
      co.R - sr2ccPR co k ≤ k.R ∧ co.A - sr2ccPA co k ≤ k.A ∧ co.B - sr2ccPB co k ≤ k.B ∧
      (co.A - co.X + η) + max k.X 0 ≤ k.A + (sr2ccPA co k + η) ∧
      (co.B - co.G + η) + max k.G 0 ≤ k.B + (sr2ccPB co k + η) := by
  obtain ⟨hd0, hdA, hdB, hdAG, hdRXG⟩ := hroom
  rw [sr2cc_pad_eq] at hF
  unfold sr2fsF at hF ⊢
  have r1 : 0 ≤ sr2ccPR co k := le_max_left _ _
  have r2 : co.R - k.R ≤ sr2ccPR co k := le_max_right _ _
  have a1 : 0 ≤ sr2ccPA co k := le_trans (le_max_left _ _) (le_max_left _ _)
  have a2 : co.A - k.A ≤ sr2ccPA co k := le_trans (le_max_right _ _) (le_max_left _ _)
  have a3 : (co.A - co.X) - (k.A - k.X) ≤ sr2ccPA co k := le_max_right _ _
  have b1 : 0 ≤ sr2ccPB co k := le_trans (le_max_left _ _) (le_max_left _ _)
  have b2 : co.B - k.B ≤ sr2ccPB co k := le_trans (le_max_right _ _) (le_max_left _ _)
  have b3 : (co.B - co.G) - (k.B - k.G) ≤ sr2ccPB co k := le_max_right _ _
  have mx : max k.X 0 ≤ k.X ∨ max k.X 0 ≤ 0 := by
    rcases le_total k.X 0 with h | h
    · right; rw [max_eq_right h]
    · left; rw [max_eq_left h]
  have mg : max k.G 0 ≤ k.G ∨ max k.G 0 ≤ 0 := by
    rcases le_total k.G 0 with h | h
    · right; rw [max_eq_right h]
    · left; rw [max_eq_left h]
  refine ⟨by linarith, r1, a1, b1, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · rcases mx with h | h <;> linarith
  · rcases mg with h | h <;> linarith

/-! ## 4. Incidence before merging -/

/-- Every reduced solution has a preimage pair: `I_{w'} ≤ redI(w')`. -/
theorem sr2cc_I_le_redI {numR numJ w nP : ℕ} (c : Sr2Tup numR numJ w nP)
    (hne : (∀ ρ i' e, e ∈ c.ti.E ρ i' → (c.ePre ρ i' e).Nonempty) ∧
      (∀ ρ j' l, l ∈ c.ti.L ρ j' → (c.lPre ρ j' l).Nonempty)) {w' : ℕ} (hw : w' ≤ w) :
    reducedSolCount c.ti hw ≤ c.redI w' hw := by
  unfold reducedSolCount Sr2Tup.redI
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro s hs
  simp only [Finset.mem_filter] at hs
  obtain ⟨-, hd, hl, -⟩ := hs
  exact Nat.mul_pos (hne.1 _ _ _ hd).card_pos (hne.2 _ _ _ hl).card_pos

/-! ## 5. Sums and the padded work -/

theorem sr2cc_sum_expand {k : ℕ} (P Q a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (f g : Fin k → ℝ) :
    ∑ v, (P + f v / a) * (Q + g v / b) =
      (k : ℝ) * P * Q + P * (∑ v, g v) / b + Q * (∑ v, f v) / a +
        (∑ v, f v * g v) / (a * b) := by
  have h : ∀ v, (P + f v / a) * (Q + g v / b) =
      P * Q + P / b * g v + Q / a * f v + (1 / (a * b)) * (f v * g v) := by
    intro v; field_simp; ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `ω_c N^{−q} = N^{F_c − q} + cR N^{A_c + B_c − q} + mass N^{A_c − q}`. -/
theorem sr2cc_omega_eq {N : ℕ} (hN : 1 ≤ N) (cs : Sr2Lists) {numR numJ w nP : ℕ}
    (c : Sr2Tup numR numJ w nP) (q : ℚ) :
    sr2stOmega N cs c * (N : ℝ) ^ (-(q : ℝ)) =
      (N : ℝ) ^ ((cs.R : ℝ) + cs.A + cs.B - q) + (c.cR : ℝ) * (N : ℝ) ^ ((cs.A : ℝ) + cs.B - q) +
        (c.lMass : ℝ) * (N : ℝ) ^ ((cs.A : ℝ) - q) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold sr2stOmega
  push_cast
  have e1 : (N : ℝ) ^ ((cs.R : ℝ) + cs.A + cs.B - q) =
      (N : ℝ) ^ (cs.R : ℝ) * ((N : ℝ) ^ ((cs.A : ℝ) + cs.B) * (N : ℝ) ^ (-(q : ℝ))) := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; ring_nf
  have e2 : (N : ℝ) ^ ((cs.A : ℝ) + cs.B - q) =
      (N : ℝ) ^ ((cs.A : ℝ) + cs.B) * (N : ℝ) ^ (-(q : ℝ)) := by
    rw [← Real.rpow_add hN0]; ring_nf
  have e3 : (N : ℝ) ^ ((cs.A : ℝ) - q) * (N : ℝ) ^ (cs.B : ℝ) =
      (N : ℝ) ^ ((cs.A : ℝ) + cs.B) * (N : ℝ) ^ (-(q : ℝ)) := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]; ring_nf
  have hB : (0 : ℝ) < (N : ℝ) ^ (cs.B : ℝ) := Real.rpow_pos_of_pos hN0 _
  rw [e1, e2]
  have e4 : (N : ℝ) ^ ((cs.A : ℝ) - q) =
      (N : ℝ) ^ ((cs.A : ℝ) + cs.B) * (N : ℝ) ^ (-(q : ℝ)) / (N : ℝ) ^ (cs.B : ℝ) := by
    rw [← e3]; field_simp
  rw [e4]
  field_simp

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
# `sr2so_cost_le` (`ModSr2StepCorrCost`)

`sr2so_cost_le_done : type_of% @sr2so_cost_le`, with `Kc = 1` and
`C = 6 (C1 + 8)`, `C1 = 34 + 9 cS + 6 cS² + cS³`, `cS = 2^{Bd+1}`, `Bd = sr2ccBd L` (a bound on the unswapped
child's `R, A, B`, from the convex mix of the blocks).

Per term of `sr2soPipeCost` (oriented child `co`, kid `k`, `q = b + Σuσ`, pads `pR, pA, pB`):
* route: `F_k − d_k + pR + pA + pB ≤ F_co − q` (`sr2cc_expo` derives `q ≤ A, B`, `q ≤ d_k`, …);
* caps: `N^{co.R − pR} ≤ cS S`, `N^{co.A − pA} ≤ cS a`, `N^{co.B − pB} ≤ cS b` (`sr2cc_dy_div`; needs
  the parent bound `Bd`), and `P ≤ 3 N^{pA + η}`, `Q ≤ 3 N^{pB + η}` (`sr2cc_P_le`; needs
  `X_co, G_co ≥ 0`: `X_c = X + r` with population shares `r ≥ 0`, `sr2cc_pop_r_nonneg`);
* the real core `sr2cc_core` bounds kid calls and the `(w+1)` part by
  `(w+1) C1 N^{2η} ω_c N^{−q}`;
* incidence: `I_{w'} ≤ redI(w') ≤ 4 phase` (`sr2sc_redI_order_le_done`) and
  `N^{w_k − d_k} I_{w'} ≤ 4 · 2^{w0} N^{−q} redI(w0) ≤ 4 phase` (`q ≤ d_k`, `sr2sclo_quarter`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Constant of the real core. -/
noncomputable def sr2ccC1 (cS : ℝ) : ℝ := 34 + 9 * cS + 6 * cS ^ 2 + cS ^ 3

/-- The mass facts at the unswapped child `cs` (orientation-free). -/
theorem sr2cc_mfacts {N : ℕ} (hN : 1 ≤ N) {numR numJ w nP : ℕ} (c : Sr2Tup numR numJ w nP)
    (cs : Sr2Lists) {q η : ℚ} (hη : 0 ≤ η) (hqA : q ≤ cs.A) (hqB : q ≤ cs.B) (hA : 0 ≤ cs.A)
    (hcap : c.ti.capA ≤ srExpSizeExact N (cs.A + η))
    (hne : ∀ ρ j' l, l ∈ c.ti.L ρ j' → (c.lPre ρ j' l).Nonempty) :
    let Em := ∑ v, (sr2soERow c v : ℝ)
    let lM := ∑ v, (sr2soLRow c v : ℝ)
    let Z := (c.lMass : ℝ) * (N : ℝ) ^ ((cs.A : ℝ) - q)
    let Y := (N : ℝ) ^ ((cs.A : ℝ) + cs.B - q)
    Em * (N : ℝ) ^ ((cs.B : ℝ) - q) ≤ (N : ℝ) ^ (η : ℝ) * ((c.cR : ℝ) * Y + Z) ∧
      lM * (N : ℝ) ^ ((cs.A : ℝ) - q) ≤ (N : ℝ) ^ (η : ℝ) * ((c.cR : ℝ) * Y + Z) ∧
      (∑ v, (sr2soERow c v : ℝ) * (sr2soLRow c v : ℝ)) * (N : ℝ) ^ (-(q : ℝ)) ≤
        (N : ℝ) ^ (η : ℝ) * Z ∧
      Em + lM ≤ (N : ℝ) ^ (η : ℝ) * ((c.cR : ℝ) * Y + Z) ∧ 0 ≤ Z := by
  intro Em lM Z Y
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlM : lM ≤ (c.lMass : ℝ) := by
    have := sr2st_lMass_ge_merged c hne
    simp only [lM, sr2soLRow]; exact_mod_cast this
  have hcapN : (c.ti.capA : ℝ) ≤ (N : ℝ) ^ ((cs.A : ℝ) + η) := by
    have h1 : (c.ti.capA : ℝ) ≤ (srExpSizeExact N (cs.A + η) : ℝ) := by exact_mod_cast hcap
    have h2 := srExpSizeExact_le_rpow hN (show (0 : ℚ) ≤ cs.A + η by linarith)
    push_cast at h2; linarith
  have hrow : ∀ v, (sr2soERow c v : ℝ) ≤ (N : ℝ) ^ ((cs.A : ℝ) + η) := fun v =>
    le_trans (by exact_mod_cast c.ti.hcapA v) hcapN
  have hEm : Em ≤ (c.cR : ℝ) * (N : ℝ) ^ ((cs.A : ℝ) + η) := by
    calc Em ≤ ∑ _v : Fin c.cR, (N : ℝ) ^ ((cs.A : ℝ) + η) := Finset.sum_le_sum fun v _ => hrow v
      _ = _ := by simp
  have hEL : (∑ v, (sr2soERow c v : ℝ) * (sr2soLRow c v : ℝ)) ≤
      (N : ℝ) ^ ((cs.A : ℝ) + η) * lM := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hrow v) (Nat.cast_nonneg _)
  have rp : ∀ x y : ℝ, (N : ℝ) ^ (x + y) = (N : ℝ) ^ x * (N : ℝ) ^ y :=
    fun x y => Real.rpow_add hN0 x y
  have he1 : (1 : ℝ) ≤ (N : ℝ) ^ (η : ℝ) := Real.one_le_rpow hN1 (by exact_mod_cast hη)
  have hZ0 : 0 ≤ Z := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hcR0 : (0 : ℝ) ≤ c.cR := Nat.cast_nonneg _
  have hlM0 : 0 ≤ lM := Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
  have hNA0 : 0 ≤ (N : ℝ) ^ ((cs.A : ℝ) - q) := by positivity
  have hqA' : (q : ℝ) ≤ cs.A := by exact_mod_cast hqA
  have hqB' : (q : ℝ) ≤ cs.B := by exact_mod_cast hqB
  have eAY : (N : ℝ) ^ ((cs.A : ℝ) + η) * (N : ℝ) ^ ((cs.B : ℝ) - q) = (N : ℝ) ^ (η : ℝ) * Y := by
    rw [← rp, ← rp]; ring_nf
  have eAZ : (N : ℝ) ^ ((cs.A : ℝ) + η) * (N : ℝ) ^ (-(q : ℝ)) =
      (N : ℝ) ^ (η : ℝ) * (N : ℝ) ^ ((cs.A : ℝ) - q) := by
    rw [← rp, ← rp]; ring_nf
  have hAY : (N : ℝ) ^ ((cs.A : ℝ) + η) ≤ (N : ℝ) ^ (η : ℝ) * Y := by
    rw [← eAY]
    exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow hN1 (by linarith))
  have hlZ' : lM * (N : ℝ) ^ ((cs.A : ℝ) - q) ≤ Z :=
    mul_le_mul_of_nonneg_right hlM hNA0
  have hlZ : lM ≤ Z := by
    refine le_trans ?_ hlZ'
    exact le_mul_of_one_le_right hlM0 (Real.one_le_rpow hN1 (by linarith))
  refine ⟨?_, ?_, ?_, ?_, hZ0⟩
  · calc Em * (N : ℝ) ^ ((cs.B : ℝ) - q)
        ≤ ((c.cR : ℝ) * (N : ℝ) ^ ((cs.A : ℝ) + η)) * (N : ℝ) ^ ((cs.B : ℝ) - q) :=
          mul_le_mul_of_nonneg_right hEm (by positivity)
      _ = (N : ℝ) ^ (η : ℝ) * ((c.cR : ℝ) * Y) := by rw [mul_assoc, eAY]; ring
      _ ≤ _ := by nlinarith
  · have : Z ≤ (N : ℝ) ^ (η : ℝ) * Z := le_mul_of_one_le_left hZ0 he1
    nlinarith
  · calc (∑ v, (sr2soERow c v : ℝ) * (sr2soLRow c v : ℝ)) * (N : ℝ) ^ (-(q : ℝ))
        ≤ ((N : ℝ) ^ ((cs.A : ℝ) + η) * lM) * (N : ℝ) ^ (-(q : ℝ)) :=
          mul_le_mul_of_nonneg_right hEL (by positivity)
      _ = (N : ℝ) ^ (η : ℝ) * (lM * (N : ℝ) ^ ((cs.A : ℝ) - q)) := by
          rw [mul_comm _ lM, mul_assoc, eAZ]; ring
      _ ≤ (N : ℝ) ^ (η : ℝ) * Z := mul_le_mul_of_nonneg_left hlZ' (by positivity)
  · have h1 : Em ≤ (N : ℝ) ^ (η : ℝ) * ((c.cR : ℝ) * Y) := by
      calc Em ≤ (c.cR : ℝ) * (N : ℝ) ^ ((cs.A : ℝ) + η) := hEm
        _ ≤ (c.cR : ℝ) * ((N : ℝ) ^ (η : ℝ) * Y) := mul_le_mul_of_nonneg_left hAY hcR0
        _ = _ := by ring
    nlinarith

/-- **One orientation.** The kid-call and `(w+1)` parts of the pipeline cost, for the oriented
child `co` and generic row/name data. -/
theorem sr2cc_orient {N : ℕ} (hN : 1 ≤ N) {k co : Sr2Lists} {d q η Bd : ℚ} (hη : 0 ≤ η)
    (hBd : 0 ≤ Bd) (hR0 : 0 ≤ k.R) (hroom : Sr2KidRoom k d)
    (hF : sr2fsF k - d + sr2stPad co k ≤ sr2fsF co - q)
    (hX : 0 ≤ co.X) (hG : 0 ≤ co.G) (hAX : 0 ≤ co.A - co.X) (hBG : 0 ≤ co.B - co.G)
    (hRb : co.R ≤ Bd) (hAb : co.A ≤ Bd) (hBb : co.B ≤ Bd)
    {cR n1 n2 w : ℕ} (r1 r2 : Fin cR → ℝ) (hr1 : ∀ v, 0 ≤ r1 v) (hr2 : ∀ v, 0 ≤ r2 v)
    {nn Z W : ℝ} (hnn : nn = (n1 : ℝ) * n2) (hZ : 0 ≤ Z)
    (hn1 : n1 ≤ srExpSizeExact N (co.A - co.X + η))
    (hn2 : n2 ≤ srExpSizeExact N (co.B - co.G + η))
    (hm1b : (∑ v, r1 v) * (N : ℝ) ^ ((co.B : ℝ) - q) ≤
      (N : ℝ) ^ (η : ℝ) * ((cR : ℝ) * (N : ℝ) ^ ((co.A : ℝ) + co.B - q) + Z))
    (hm2b : (∑ v, r2 v) * (N : ℝ) ^ ((co.A : ℝ) - q) ≤
      (N : ℝ) ^ (η : ℝ) * ((cR : ℝ) * (N : ℝ) ^ ((co.A : ℝ) + co.B - q) + Z))
    (hm12b : (∑ v, r1 v * r2 v) * (N : ℝ) ^ (-(q : ℝ)) ≤ (N : ℝ) ^ (η : ℝ) * Z)
    (hmsum : (∑ v, r1 v) + (∑ v, r2 v) ≤
      (N : ℝ) ^ (η : ℝ) * ((cR : ℝ) * (N : ℝ) ^ ((co.A : ℝ) + co.B - q) + Z))
    (hW : (N : ℝ) ^ ((co.R : ℝ) + co.A + co.B - q) + (cR : ℝ) * (N : ℝ) ^ ((co.A : ℝ) + co.B - q) +
      Z ≤ W) :
    (N : ℝ) ^ (((sr2fsF k - d : ℚ)) : ℝ) *
        ((1 + (n1 : ℝ) / ((2 ^ (srDyadicExpExact (Nat.log2 N) k.A -
            srDyadicExpExact (Nat.log2 N) k.X) : ℕ) : ℝ)) *
          (1 + (n2 : ℝ) / ((2 ^ (srDyadicExpExact (Nat.log2 N) k.B -
            srDyadicExpExact (Nat.log2 N) k.G) : ℕ) : ℝ)) +
        (∑ v, ((1 + (n1 : ℝ) / ((2 ^ (srDyadicExpExact (Nat.log2 N) k.A -
            srDyadicExpExact (Nat.log2 N) k.X) : ℕ) : ℝ)) +
              r1 v / ((2 ^ srDyadicExpExact (Nat.log2 N) k.A : ℕ) : ℝ)) *
            ((1 + (n2 : ℝ) / ((2 ^ (srDyadicExpExact (Nat.log2 N) k.B -
            srDyadicExpExact (Nat.log2 N) k.G) : ℕ) : ℝ)) +
              r2 v / ((2 ^ srDyadicExpExact (Nat.log2 N) k.B : ℕ) : ℝ))) /
          ((2 ^ srDyadicExpExact (Nat.log2 N) k.R : ℕ) : ℝ)) +
      ((w : ℝ) + 1) * ((cR : ℝ) *
          (1 + (n1 : ℝ) / ((2 ^ (srDyadicExpExact (Nat.log2 N) k.A -
            srDyadicExpExact (Nat.log2 N) k.X) : ℕ) : ℝ)) *
          (1 + (n2 : ℝ) / ((2 ^ (srDyadicExpExact (Nat.log2 N) k.B -
            srDyadicExpExact (Nat.log2 N) k.G) : ℕ) : ℝ)) +
        ∑ v, (r1 v + r2 v) + (cR : ℝ) * ((n1 : ℝ) + (n2 : ℝ) + 1) + nn + (n1 : ℝ) + (n2 : ℝ) + 1) ≤
      ((w : ℝ) + 1) * sr2ccC1 ((2 : ℝ) ^ ((Bd : ℝ) + 1)) * (N : ℝ) ^ (2 * (η : ℝ)) * W := by
  obtain ⟨e1, pR0, pA0, pB0, ePAB, eqA, eqB, eF3, -, eR, eA, eB, eXA, eGB⟩ :=
    sr2cc_expo (η := η) hR0 hroom hF hX hG
  obtain ⟨hd0, hdA, hdB, -, -⟩ := hroom
  have hkA : 0 ≤ k.A := le_trans hd0 hdA
  have hkB : 0 ≤ k.B := le_trans hd0 hdB
  set cS : ℝ := (2 : ℝ) ^ ((Bd : ℝ) + 1) with hcS
  have hcS1 : 1 ≤ cS := Real.one_le_rpow (by norm_num)
    (by have : (0 : ℝ) ≤ Bd := by exact_mod_cast hBd
        linarith)
  -- caps
  have hSd := sr2cc_dy_div hN (y := co.R - sr2ccPR co k) (z := k.R) eR (by linarith) hR0 hBd
  have had := sr2cc_dy_div hN (y := co.A - sr2ccPA co k) (z := k.A) eA (by linarith) hkA hBd
  have hbd := sr2cc_dy_div hN (y := co.B - sr2ccPB co k) (z := k.B) eB (by linarith) hkB hBd
  rw [Rat.cast_sub] at hSd had hbd
  have hP := sr2cc_P_le hN (by linarith) hkA (add_nonneg pA0 hη) hn1 eXA
  have hQ := sr2cc_P_le hN (by linarith) hkB (add_nonneg pB0 hη) hn2 eGB
  rw [Rat.cast_add] at hP hQ
  have hn1b := srExpSizeExact_le_rpow hN (show (0 : ℚ) ≤ co.A - co.X + η by linarith)
  have hn2b := srExpSizeExact_le_rpow hN (show (0 : ℚ) ≤ co.B - co.G + η by linarith)
  rw [Rat.cast_add, Rat.cast_sub] at hn1b hn2b
  have hn1r : (n1 : ℝ) ≤ (N : ℝ) ^ ((co.A : ℝ) - co.X + η) :=
    le_trans (by exact_mod_cast hn1) hn1b
  have hn2r : (n2 : ℝ) ≤ (N : ℝ) ^ ((co.B : ℝ) - co.G + η) :=
    le_trans (by exact_mod_cast hn2) hn2b
  have hE : (((sr2fsF k - d : ℚ)) : ℝ) ≤ (co.R : ℝ) + co.A + co.B - q - (sr2ccPR co k : ℝ) -
      (sr2ccPA co k : ℝ) - (sr2ccPB co k : ℝ) := by exact_mod_cast e1
  have hcore := sr2cc_core (N := N) (ρ := co.R) (α := co.A) (β := co.B) (ξ := co.X)
    (γ := co.G) (pR := sr2ccPR co k) (pA := sr2ccPA co k) (pB := sr2ccPB co k)
    (E := ((sr2fsF k - d : ℚ) : ℝ)) (q := q) (η := η) (cS := cS) hN hcS1
    (by exact_mod_cast hη) hE (by exact_mod_cast pR0) (by exact_mod_cast ePAB)
    (by exact_mod_cast eqA) (by exact_mod_cast eqB) (by exact_mod_cast hX)
    (by exact_mod_cast (show (0 : ℚ) ≤ co.B by linarith))
    (by exact_mod_cast hG) (by exact_mod_cast eF3) (by exact_mod_cast hAX)
    (by exact_mod_cast hBG)
    (cR := (cR : ℝ)) (n1 := (n1 : ℝ)) (n2 := (n2 : ℝ)) (m1 := ∑ v, r1 v) (m2 := ∑ v, r2 v)
    (m12 := ∑ v, r1 v * r2 v) (Z := Z) (w1 := (w : ℝ) + 1)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun v _ => hr1 v) (Finset.sum_nonneg fun v _ => hr2 v)
    (Finset.sum_nonneg fun v _ => mul_nonneg (hr1 v) (hr2 v)) hZ
    (by positivity) (by positivity) (by positivity) (by linarith [(Nat.cast_nonneg w : (0 : ℝ) ≤ w)])
    hSd had hbd (by positivity) (by positivity) hP hQ hn1r hn2r hm1b hm2b hm12b hmsum
  have hexp := sr2cc_sum_expand
    (1 + (n1 : ℝ) / ((2 ^ (srDyadicExpExact (Nat.log2 N) k.A -
      srDyadicExpExact (Nat.log2 N) k.X) : ℕ) : ℝ))
    (1 + (n2 : ℝ) / ((2 ^ (srDyadicExpExact (Nat.log2 N) k.B -
      srDyadicExpExact (Nat.log2 N) k.G) : ℕ) : ℝ))
    ((2 ^ srDyadicExpExact (Nat.log2 N) k.A : ℕ) : ℝ)
    ((2 ^ srDyadicExpExact (Nat.log2 N) k.B : ℕ) : ℝ) (by positivity) (by positivity) r1 r2
  rw [hexp, Finset.sum_add_distrib, hnn]
  refine hcore.trans ?_
  unfold sr2ccC1
  apply mul_le_mul_of_nonneg_left hW
  have : (0 : ℝ) ≤ (w : ℝ) + 1 := by positivity
  positivity

theorem sr2cc_or_XG {c : Sr2Lists} (hX : 0 ≤ c.X) (hG : 0 ≤ c.G) (sw : Bool) :
    0 ≤ (sr2ccOr c sw).X ∧ 0 ≤ (sr2ccOr c sw).G := by
  cases sw
  · exact ⟨hX, hG⟩
  · exact ⟨hG, hX⟩

theorem sr2cc_or_qAB {c : Sr2Lists} {q : ℚ} (sw : Bool) (hA : q ≤ (sr2ccOr c sw).A)
    (hB : q ≤ (sr2ccOr c sw).B) : q ≤ c.A ∧ q ≤ c.B := by
  cases sw
  · exact ⟨hA, hB⟩
  · exact ⟨hB, hA⟩

/-- **The pipeline cost of one routed kid** (both orientations): kid calls and the `(w+1)` part
by the core, the incidence part kept. -/
theorem sr2cc_pipe {K : Sr2NodeSpec} {N : ℕ} (hN : 1 ≤ N) {es' : List ℕ} {numR numJ w nP : ℕ}
    (c : Sr2Tup numR numJ w nP) (sw : Bool) (cs0 : Sr2Lists) {q η Bd : ℚ} (hη : 0 ≤ η)
    (hBd : 0 ≤ Bd)
    (hR0 : 0 ≤ (K.st (es'.map (srExchRate N))).R)
    (hroom : Sr2KidRoom (K.st (es'.map (srExchRate N))) (K.d (es'.map (srExchRate N))))
    (hF : sr2fsF (K.st (es'.map (srExchRate N))) - K.d (es'.map (srExchRate N)) +
      sr2stPad (sr2ccOr cs0 sw) (K.st (es'.map (srExchRate N))) ≤ sr2fsF (sr2ccOr cs0 sw) - q)
    (hX : 0 ≤ cs0.X) (hG : 0 ≤ cs0.G) (hAX : 0 ≤ cs0.A - cs0.X) (hBG : 0 ≤ cs0.B - cs0.G)
    (hRb : cs0.R ≤ Bd) (hAb : cs0.A ≤ Bd) (hBb : cs0.B ≤ Bd)
    (hcI : c.cI ≤ srExpSizeExact N (cs0.A - cs0.X + η))
    (hcJ : c.cJ ≤ srExpSizeExact N (cs0.B - cs0.G + η))
    (hcap : c.ti.capA ≤ srExpSizeExact N (cs0.A + η))
    (hne : ∀ ρ j' l, l ∈ c.ti.L ρ j' → (c.lPre ρ j' l).Nonempty) :
    sr2soPipeCost K N es' c sw ≤
      ((w : ℝ) + 1) * sr2ccC1 ((2 : ℝ) ^ ((Bd : ℝ) + 1)) * (N : ℝ) ^ (2 * (η : ℝ)) *
          (sr2stOmega N cs0 c * (N : ℝ) ^ (-(q : ℝ))) +
        ((N : ℝ) ^ (((K.w (es'.map (srExchRate N)) - K.d (es'.map (srExchRate N)) : ℚ)) : ℝ) +
            (w : ℝ) + 1) *
          (reducedSolCount c.ti (sr2soOrd_le K N es' w) : ℝ) := by
  obtain ⟨hcoX, hcoG⟩ := sr2cc_or_XG hX hG sw
  obtain ⟨-, -, -, -, -, eqA, eqB, -⟩ := sr2cc_expo (η := η) hR0 hroom hF hcoX hcoG
  obtain ⟨hqA, hqB⟩ := sr2cc_or_qAB sw eqA eqB
  have hA0 : 0 ≤ cs0.A := by linarith
  obtain ⟨FE, FL, F12, Fsum, hZ0⟩ := sr2cc_mfacts hN c cs0 hη hqA hqB hA0 hcap hne
  have hWeq := sr2cc_omega_eq hN cs0 c q
  cases sw
  · simp only [sr2ccOr, Bool.false_eq_true, ↓reduceIte] at hF
    have h := sr2cc_orient (w := w) hN hη hBd hR0 hroom hF hX hG hAX hBG hRb hAb hBb
      (fun v => (sr2soERow c v : ℝ)) (fun v => (sr2soLRow c v : ℝ))
      (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) rfl hZ0 hcI hcJ FE FL F12 Fsum
      (le_of_eq hWeq.symm)
    beta_reduce at h
    simp only [sr2soPipeCost, sr2soCaps, sr2soDy, Bool.false_eq_true, ↓reduceIte]
    linarith
  · simp only [sr2ccOr, ↓reduceIte] at hF
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have eY : (N : ℝ) ^ ((cs0.B : ℝ) + cs0.A - q) = (N : ℝ) ^ ((cs0.A : ℝ) + cs0.B - q) := by
      ring_nf
    have eT : (N : ℝ) ^ ((cs0.R : ℝ) + cs0.B + cs0.A - q) =
        (N : ℝ) ^ ((cs0.R : ℝ) + cs0.A + cs0.B - q) := by ring_nf
    rw [← eY] at FE FL Fsum
    rw [← eY, ← eT] at hWeq
    have h := sr2cc_orient (w := w) (co := ⟨cs0.R, cs0.B, cs0.A, cs0.G, cs0.X⟩) hN hη hBd hR0
      hroom hF hG hX hBG hAX hRb hBb hAb
      (fun v => (sr2soLRow c v : ℝ)) (fun v => (sr2soERow c v : ℝ))
      (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) (mul_comm _ _) hZ0 hcJ hcI FL FE
      (by simpa only [mul_comm] using F12) (by rw [add_comm]; exact Fsum)
      (le_of_eq hWeq.symm)
    beta_reduce at h
    simp only [sr2soPipeCost, sr2soCaps, sr2soDy, ↓reduceIte]
    linarith

/-- `N^{w_K} ≤ 4 · 2^{min w ⌊ℓ w_K⌋}` at a tight parent order (`w_K ≤ S.w ≤ 1`). -/
theorem sr2cc_kw_le {N : ℕ} (hN : 1 ≤ N) {kw sw : ℚ} (hks : kw ≤ sw) (hs1 : sw ≤ 1) {w : ℕ}
    (hord : Sr2TightOrd N sw w) :
    (N : ℝ) ^ (kw : ℝ) ≤ 4 * ((2 ^ (min w (srDyadicExpExact (Nat.log2 N) kw)) : ℕ) : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have key : (1 : ℝ) ≤ 4 * (((2 ^ (min w (srDyadicExpExact (Nat.log2 N) kw)) : ℕ) : ℝ) *
      (N : ℝ) ^ (-((kw : ℚ) : ℝ))) := by
    rcases le_total w (srDyadicExpExact (Nat.log2 N) kw) with h | h
    · rw [min_eq_left h]
      have hq := sr2sclo_quarter hN hks hs1
      have h2 : ((2 ^ srDyadicExpExact (Nat.log2 N) sw : ℕ) : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) := by
        exact_mod_cast hord.1
      have h0 : (0 : ℝ) ≤ (N : ℝ) ^ (-((kw : ℚ) : ℝ)) := by positivity
      nlinarith
    · rw [min_eq_right h]
      exact sr2sclo_quarter hN le_rfl (hks.trans hs1)
  have hc : (N : ℝ) ^ (kw : ℝ) * (N : ℝ) ^ (-((kw : ℚ) : ℝ)) = 1 := by
    rw [← Real.rpow_add hN0]; simp
  have hp : (0 : ℝ) ≤ (N : ℝ) ^ (kw : ℝ) := by positivity
  nlinarith

theorem sr2so_cost_le_done : stub_pi% @sr2so_cost_le.stmt := by
  intro S L b n kids route hL hset hret hroute η hη
  have hBd := sr2ccBd_nonneg L
  have hC1 : 0 ≤ sr2ccC1 ((2 : ℝ) ^ (((sr2ccBd L : ℚ) : ℝ) + 1)) := by
    unfold sr2ccC1; positivity
  refine ⟨6 * (sr2ccC1 ((2 : ℝ) ^ (((sr2ccBd L : ℚ) : ℝ) + 1)) + 8), 1, by positivity, ?_⟩
  intro N es numR numJ w nP c hN hdom hord hpre
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  obtain ⟨-, hR0, hKw, hroom, α, hα, hF, -⟩ :=
    hroute N es c.sig c.pop hdom hpre.pop_lt hpre.sig_len hpre.child_R hpre.child_G
  rw [sr2cc_child_or] at hF
  obtain ⟨hX, hG, hAX, hSw1⟩ := sr2cc_child_XG hL hset (σs := c.sig) (p := c.pop) hdom
  obtain ⟨hRb, hAb, hBb⟩ := sr2cc_child_bd hL (σs := c.sig) hdom hpre.pop_lt
  obtain ⟨hGB, -⟩ := hpre.child_G
  obtain ⟨hcI, hcJ, hcap⟩ := hpre.sizes
  have hBG : 0 ≤ (sr2stChild S L N es c.sig c.pop false).B -
      (sr2stChild S L N es c.sig c.pop false).G := by linarith
  -- the sizes carry the fixed slack `σ/4`: the pipe runs at `η + σ/4`
  have hησ : (0 : ℚ) ≤ sr2LSlack / 4 + η := by
    have : (0 : ℚ) ≤ sr2LSlack := by sr2_slack
    linarith
  have hpipe := sr2cc_pipe hN1 c _ _ hησ hBd hR0 hroom hF hX hG hAX hBG hRb hAb hBb
    (by simpa only [add_assoc] using hcI) (by simpa only [add_assoc] using hcJ)
    (by simpa only [add_assoc] using hcap) hpre.pre_ne.2
  have hpow : (N : ℝ) ^ (2 * (((sr2LSlack / 4 + η : ℚ)) : ℝ)) =
      (N : ℝ) ^ (2 * (η : ℝ)) * (N : ℝ) ^ ((sr2LSlack / 2 : ℚ) : ℝ) := by
    rw [← Real.rpow_add hN0]; push_cast; ring_nf
  rw [hpow] at hpipe
  -- the routed alternative and the exponent facts
  obtain ⟨hcoX, hcoG⟩ := sr2cc_or_XG hX hG (route (max 1 (Nat.log2 N)) c.pop es c.sig).2.2
  obtain ⟨-, -, -, -, -, -, -, -, hqd, -⟩ := sr2cc_expo (η := η) hR0 hroom hF hcoX hcoG
  set K := kids (route (max 1 (Nat.log2 N)) c.pop es c.sig).1 with hK
  set es' := (route (max 1 (Nat.log2 N)) c.pop es c.sig).2.1 with hes'
  set ys := es'.map (srExchRate N) with hys
  set q := b c.pop α (es.map (srExchRate N)) + L.usig N c.pop α c.sig with hq
  set dyK := srDyadicExpExact (Nat.log2 N) (K.w ys) with hdyK
  set Ph := sr2scPh L b (sr2stWc kids route) N es c with hPh
  set W := sr2stOmega N (sr2stChild S L N es c.sig c.pop false) c * (N : ℝ) ^ (-(q : ℝ)) with hW
  -- incidence
  have hI1 := sr2cc_I_le_redI c hpre.pre_ne (sr2soOrd_le K N es' w)
  have hI2 : (c.redI (sr2soOrd K N es' w) (sr2soOrd_le K N es' w) : ℝ) ≤ 4 * Ph :=
    sr2sc_redI_order_le_done hset hroute hN hdom hord c hpre
  have hI3 := sr2sc_redI_anti c (show min w dyK ≤ sr2soOrd K N es' w from
    min_le_min_left _ (Nat.le_add_right _ _)) (sr2soOrd_le K N es' w)
  have hterm_nn : ∀ x ∈ (List.range (L.na c.pop)).map (fun α =>
      ((2 ^ (min w dyK) : ℕ) : ℝ) *
        (N : ℝ) ^ (-((b c.pop α (es.map (srExchRate N)) + L.usig N c.pop α c.sig : ℚ) : ℝ)) *
        (c.redI (min w dyK) (Nat.min_le_left _ _) : ℝ)), 0 ≤ x := by
    intro x hx
    obtain ⟨α, -, rfl⟩ := List.mem_map.1 hx
    positivity
  have hph : Ph = (c.redI (w - 1) (Nat.sub_le _ _) : ℝ) + ((List.range (L.na c.pop)).map (fun α =>
      ((2 ^ (min w dyK) : ℕ) : ℝ) *
        (N : ℝ) ^ (-((b c.pop α (es.map (srExchRate N)) + L.usig N c.pop α c.sig : ℚ) : ℝ)) *
        (c.redI (min w dyK) (Nat.min_le_left _ _) : ℝ))).sum := rfl
  have hPh1 : ((2 ^ (min w dyK) : ℕ) : ℝ) * (N : ℝ) ^ (-(q : ℝ)) *
      (c.redI (min w dyK) (Nat.min_le_left _ _) : ℝ) ≤ Ph := by
    rw [hph]
    have := List.single_le_sum hterm_nn _ (List.mem_map.2 ⟨α, List.mem_range.2 hα, rfl⟩)
    have h0 : (0 : ℝ) ≤ (c.redI (w - 1) (Nat.sub_le _ _) : ℝ) := Nat.cast_nonneg _
    linarith
  have hkw := sr2cc_kw_le hN1 hKw hSw1 hord
  have hNw : (N : ℝ) ^ (((K.w ys - K.d ys : ℚ)) : ℝ) ≤
      4 * ((2 ^ (min w dyK) : ℕ) : ℝ) * (N : ℝ) ^ (-(q : ℝ)) := by
    have e1 : (N : ℝ) ^ (((K.w ys - K.d ys : ℚ)) : ℝ) ≤ (N : ℝ) ^ ((K.w ys : ℝ) + -(q : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1' (by
        have : (q : ℝ) ≤ K.d ys := by exact_mod_cast hqd
        push_cast; linarith)
    rw [Real.rpow_add hN0] at e1
    refine e1.trans ?_
    exact mul_le_mul_of_nonneg_right hkw (by positivity)
  have hIr : (reducedSolCount c.ti (sr2soOrd_le K N es' w) : ℝ) ≤
      (c.redI (sr2soOrd K N es' w) (sr2soOrd_le K N es' w) : ℝ) := by exact_mod_cast hI1
  have hI3r : (c.redI (sr2soOrd K N es' w) (sr2soOrd_le K N es' w) : ℝ) ≤
      (c.redI (min w dyK) (Nat.min_le_left _ _) : ℝ) := by exact_mod_cast hI3
  have hmid : ((N : ℝ) ^ (((K.w ys - K.d ys : ℚ)) : ℝ) + (w : ℝ) + 1) *
      (reducedSolCount c.ti (sr2soOrd_le K N es' w) : ℝ) ≤ 4 * Ph + ((w : ℝ) + 1) * (4 * Ph) := by
    have hI0 : (0 : ℝ) ≤ (reducedSolCount c.ti (sr2soOrd_le K N es' w) : ℝ) := Nat.cast_nonneg _
    have hw0 : (0 : ℝ) ≤ (w : ℝ) + 1 := by positivity
    have a1 : (N : ℝ) ^ (((K.w ys - K.d ys : ℚ)) : ℝ) *
        (reducedSolCount c.ti (sr2soOrd_le K N es' w) : ℝ) ≤ 4 * Ph := by
      calc _ ≤ (4 * ((2 ^ (min w dyK) : ℕ) : ℝ) * (N : ℝ) ^ (-(q : ℝ))) *
            (c.redI (min w dyK) (Nat.min_le_left _ _) : ℝ) :=
            mul_le_mul hNw (hIr.trans hI3r) hI0 (by positivity)
        _ = 4 * (((2 ^ (min w dyK) : ℕ) : ℝ) * (N : ℝ) ^ (-(q : ℝ)) *
            (c.redI (min w dyK) (Nat.min_le_left _ _) : ℝ)) := by ring
        _ ≤ 4 * Ph := by linarith
    have a2 : ((w : ℝ) + 1) * (reducedSolCount c.ti (sr2soOrd_le K N es' w) : ℝ) ≤
        ((w : ℝ) + 1) * (4 * Ph) := mul_le_mul_of_nonneg_left (hIr.trans hI2) hw0
    nlinarith
  -- the charge
  have hWle : W ≤ ((List.range (L.na c.pop)).map (sr2scOmB S L b N es c)).sum := by
    apply List.single_le_sum (fun x hx => by
      obtain ⟨β, -, rfl⟩ := List.mem_map.1 hx; exact sr2scOmB_nonneg _ _ _ _ _ _ _)
    exact List.mem_map.2 ⟨α, List.mem_range.2 hα, rfl⟩
  have hch : sr2scCharge S L b (sr2stWc kids route) N es c =
      (N : ℝ) ^ ((sr2LSlack / 2 : ℚ) : ℝ) *
        ((List.range (L.na c.pop)).map (sr2scOmB S L b N es c)).sum + Ph := rfl
  have hA1 : (1 : ℝ) ≤ (N : ℝ) ^ ((sr2LSlack / 2 : ℚ) : ℝ) := sr2sc_slack_ge_one hN1
  rw [hch, pow_one]
  have hw := sr2cc_w_le hN hSw1 hord
  have hW0 : 0 ≤ W := mul_nonneg (sr2scOmega_nonneg _ _ _) (by positivity)
  have hPh0 : 0 ≤ Ph := sr2scPh_nonneg _ _ _ _ _ _
  have hη' : (0 : ℝ) ≤ 2 * (η : ℝ) := by
    have : (0 : ℝ) < η := by exact_mod_cast hη
    linarith
  have he2 : (1 : ℝ) ≤ (N : ℝ) ^ (2 * (η : ℝ)) := Real.one_le_rpow hN1' hη'
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1'
  have hP2 := hpipe.trans (add_le_add_right hmid _)
  clear hpipe hmid
  have hw1 : (1 : ℝ) ≤ (w : ℝ) + 1 := by have : (0 : ℝ) ≤ w := Nat.cast_nonneg _; linarith
  generalize sr2ccC1 ((2 : ℝ) ^ (((sr2ccBd L : ℚ) : ℝ) + 1)) = C1 at *
  generalize (N : ℝ) ^ (2 * (η : ℝ)) = e2 at *
  generalize ((List.range (L.na c.pop)).map (sr2scOmB S L b N es c)).sum = OB at *
  generalize Real.log (N : ℝ) + 1 = Λ at *
  generalize (w : ℝ) + 1 = w1 at *
  -- absorb the size slack `A = N^{σ/2}` into the tuple charge
  generalize (N : ℝ) ^ ((sr2LSlack / 2 : ℚ) : ℝ) = A at *
  clear_value W
  have hA0 : 0 ≤ A := by linarith
  have hWle' : A * W ≤ A * OB := mul_le_mul_of_nonneg_left hWle hA0
  have hW0' : 0 ≤ A * W := mul_nonneg hA0 hW0
  have hP2' := hP2.trans (le_of_eq (show _ = w1 * C1 * e2 * (A * W) + (4 * Ph + w1 * (4 * Ph)) by
    ring))
  clear hP2 hWle hW0
  generalize A * W = W at *
  generalize A * OB = OB at *
  have hP2 := hP2'
  have hWle := hWle'
  have hW0 := hW0'
  -- final arithmetic
  have hw0 : 0 ≤ w1 := by linarith
  have he0 : 0 ≤ e2 := by linarith
  have hOB : 0 ≤ OB := le_trans hW0 hWle
  have s1 : w1 * C1 * e2 * W ≤ w1 * C1 * e2 * OB :=
    mul_le_mul_of_nonneg_left hWle (mul_nonneg (mul_nonneg hw0 hC1) he0)
  have s2 : Ph ≤ w1 * Ph := le_mul_of_one_le_left hPh0 hw1
  have s3 : w1 * Ph ≤ w1 * (e2 * Ph) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hPh0 he2) hw0
  have hX0 : 0 ≤ C1 * e2 * OB + 8 * (e2 * Ph) := by positivity
  have s4 : w1 * (C1 * e2 * OB + 8 * (e2 * Ph)) ≤ (6 * Λ) * (C1 * e2 * OB + 8 * (e2 * Ph)) :=
    mul_le_mul_of_nonneg_right hw hX0
  have s5 : C1 * e2 * OB + 8 * (e2 * Ph) ≤ (C1 + 8) * e2 * (OB + Ph) := by
    have : 0 ≤ C1 * e2 * Ph := by positivity
    have : 0 ≤ 8 * e2 * OB := by positivity
    nlinarith
  have hΛ0 : 0 ≤ 6 * Λ := by linarith
  have s6 := mul_le_mul_of_nonneg_left s5 hΛ0
  calc _ ≤ w1 * C1 * e2 * W + (4 * Ph + w1 * (4 * Ph)) := hP2
    _ ≤ w1 * (C1 * e2 * OB + 8 * (e2 * Ph)) := by nlinarith
    _ ≤ (6 * Λ) * ((C1 + 8) * e2 * (OB + Ph)) := s4.trans s6
    _ = 6 * (C1 + 8) * Λ * e2 * (OB + Ph) := by ring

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
# Shared-rows root primary driver: stages 2a–2b (read index, prime candidates) (`ModSr2TopEndsS2ab`)
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light Filter

set_option hygiene false in
/-- `omega` without the register facts `hl*` of `srTe_tail_ends` (they make `omega` very slow). -/
local macro "srTe_om" : tactic => `(tactic| first | (clear hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl12 hl14 hl18 hl19 hl22 hl25 hl27 hl28 hl29 hl30 hl31 hl32 hl33 hl34 hl35 hl36 hl37 hl38 hl39 hl40 hl41 hl42 hl43 hl44 hl45 hl46 hl47 hl48 hl49 hl50 hl51 hl52 hl53; (try clear hRprops); (try clear hw_base); (try clear hctxMem7); (try clear hw_coll); (try clear hw_2M); (try clear hw_M); (try clear hw_L); (try clear hhist_w); (try clear hw2Q); (try clear hparam3); (try clear hpowM); (try clear hpow_le); (try clear hPcard); (try clear hw1024); (try clear hw1); (try clear hsw); (try clear hC_le_pow2Mp); (try clear hnB3); (try clear hl54); (try clear hl55); (try clear hS34); omega) | (clear hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl12 hl14 hl18 hl19 hl22 hl25 hl27 hl28 hl29 hl30 hl31 hl32 hl33 hl34 hl35 hl36 hl37 hl38 hl39 hl40 hl41 hl42 hl43 hl44 hl45 hl46 hl47 hl48 hl49 hl50 hl51 hl52 hl53; (try clear hRprops); (try clear hw_base); (try clear hctxMem7); omega))

set_option hygiene false in
/-- `omega` over the arena layout equations only (no prime-count bound). -/
local macro "srTe_omb" : tactic => `(tactic| (clear * - ePO eTT eEO eEI eED eLO eLV eSO eSC e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39 e40 e41 e42 e43 e44 e45 e46 e47 e48 e49 e50 e51 e52 e53 hPS64 hR_le_nn hnn_le hdp hT_eq hEo_eq hEi_eq hEd_eq hLo_eq hLv_eq hpow_le; omega))

set_option hygiene false in
/-- `omega` over the arena layout equations only. -/
local macro "srTe_oml" : tactic => `(tactic| (clear * - ePO eTT eEO eEI eED eLO eLV eSO eSC e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39 e40 e41 e42 e43 e44 e45 e46 e47 e48 e49 e50 e51 e52 e53 hPS64 hR_le_nn hnn_le hdp hT_eq hEo_eq hEi_eq hEd_eq hLo_eq hLv_eq hpow_le hC_le_pow2Mp; omega))

set_option maxHeartbeats 2000000 in
/-- Stages 2a (`READ_IDX`) and 2b (prime candidates) of the fast path, then `srTe_s2c_ends`. -/
theorem srTe_s2ab_ends (F : SrRootPrimaryPlanCore) {C_p : ℕ}
    {P_hist : Program} {iHist : ℕ} {T_hist : List ℕ → ℕ} {need_hist : List ℕ → Need}
    (hHistSol : SolvesN incProdTask P_hist iHist T_hist need_hist)
    (Rext : Program) (lim : Limits) (dp : ℕ) (x : ListInst) (w fr : ℕ) (μ μ1 : ℕ → ℤ)
    (hpre : x.Pre μ fr) (hq : x.q = 2 ^ w)
    (hnF : F.N0 ≤ x.n) (hn1 : 1 ≤ x.n)
    (hwin : F.win x.n x.q)
    (hpres1 : ∀ a < fr, μ1 a = μ a)
    (csr : SrListCsr (rootInstOfListInst x w) μ1)
    (hLR : ∀ p < csr.lOff (x.n * x.n),
      0 ≤ μ1 (csr.L_VAL + p) ∧ μ1 (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (hparam3 : μ1 (fr + 3) = ((Nat.log 4 (x.n * x.n * x.K + 1) + 1 : ℕ) : ℤ))
    (hKpos : 1 ≤ x.K) (hK_le : x.K ≤ srRootKThresh F.kThreshNum x.n)
    {L B M_p : ℕ} {xPars : List ℕ}
    (hB_def : B = Nat.log2 (8 * x.K) + 1)
    (hxPars : xPars =
      [(incMixDims [IncFactor.dense 1 1 1 1] 1).BC, (incMixDims [IncFactor.dense 1 1 1 1] 1).AB,
       (incMixDims [IncFactor.dense 1 1 1 1] 1).AC, (incMixDims [IncFactor.dense 1 1 1 1] 1).ACU,
       (incMixDims [IncFactor.dense 1 1 1 1] 1).ABU, (incMixDims [IncFactor.dense 1 1 1 1] 1).CU,
       L, x.q, x.n, incSize (incMixDims [IncFactor.dense 1 1 1 1] 1) L x.q] ++
      incUsPars (incMixUs [IncFactor.dense 1 1 1 1] 1))
    (hL2 : 2 ≤ L) (hBL : B ≤ L) (hnL : x.n ≤ 2 ^ L) (h8K : 8 * x.K ≤ 2 ^ B)
    (hPcard : L ^ 3 ≤ (Nat.primesLE (2 ^ M_p - 1)).card)
    {PARAM_OUT T_TAB E_OFF E_I E_D L_OFF L_VAL SOLS_OUT SCRATCH : ℕ}
    {T_MASKED READ_BLK READ_I READ_D READ_IDX CANDS SIEVE_SCR PHI X_OUT Y_OUT Z_OUT H_FULL TALLY_CTX
      KNOWN POOL_OUT CHOSEN COLL_ARR AUX COLL_OUT BUCKETS RAW_OUT ACC_CNT ACC_SUM NPIECES_CELL
      BDESC_BASE RDESC_BASE PLAN_SCR : ℕ}
    (hT_eq : csr.T_TAB = T_TAB) (hEo_eq : csr.E_OFF = E_OFF) (hEi_eq : csr.E_I = E_I)
    (hEd_eq : csr.E_D = E_D) (hLo_eq : csr.L_OFF = L_OFF) (hLv_eq : csr.L_VAL = L_VAL)
    (ePO : PARAM_OUT = fr) (eTT : T_TAB = PARAM_OUT + 64) (eEO : E_OFF = T_TAB + x.n * x.n)
    (eEI : E_I = E_OFF + x.n + 1) (eED : E_D = E_I + x.n * x.n) (eLO : L_OFF = E_D + x.n * x.n)
    (eLV : L_VAL = L_OFF + x.n * x.n + 1)
    (eSO : SOLS_OUT = L_VAL + x.n * x.n * x.q + 2 * x.q + (w + 1))
    (eSC : SCRATCH = SOLS_OUT + 5 * (x.n * x.n) * x.K + 1)
    (e27 : T_MASKED = SCRATCH) (e28 : READ_BLK = T_MASKED + x.n * x.n)
    (e29 : READ_I = READ_BLK + x.n * x.n) (e30 : READ_D = READ_I + x.n * x.n)
    (e31 : READ_IDX = READ_D + x.n * x.n) (e32 : CANDS = READ_IDX + x.n * x.n)
    (e33 : SIEVE_SCR = CANDS + 2 * (2 ^ M_p * 2 ^ M_p)) (e34 : PHI = SIEVE_SCR + 2 * 2 ^ M_p)
    (e35 : X_OUT = PHI + 1) (e36 : Y_OUT = X_OUT + 2 ^ L * 2 ^ L * x.q)
    (e37 : Z_OUT = Y_OUT + 2 ^ L * 2 ^ L * x.q)
    (e38 : H_FULL = Z_OUT + 2 ^ L * 2 ^ L * (2 * x.q - 1))
    (e39 : TALLY_CTX = H_FULL + x.n * x.n * x.q) (e40 : KNOWN = TALLY_CTX + 32)
    (e41 : POOL_OUT = KNOWN + 2 * (x.n * x.n * x.K + x.n * x.n * 2 ^ B)) (e42 : CHOSEN = POOL_OUT + x.n)
    (e43 : COLL_ARR = CHOSEN + 2 * B) (e44 : AUX = COLL_ARR + 2 ^ M_p * 2 ^ M_p)
    (e45 : COLL_OUT = AUX + (2 * L + M_p + 3 * x.n)) (e46 : BUCKETS = COLL_OUT + 1)
    (e47 : RAW_OUT = BUCKETS + 3 * (x.n * x.n) * 2 ^ B)
    (e48 : ACC_CNT = RAW_OUT + 2 * (x.n * x.n) * 2 ^ B)
    (e49 : ACC_SUM = ACC_CNT + x.n * x.n * 2 ^ B) (e50 : NPIECES_CELL = ACC_SUM + x.n * x.n * 2 ^ B)
    (e51 : BDESC_BASE = NPIECES_CELL + 1) (e52 : RDESC_BASE = BDESC_BASE + 56 * (x.n * x.n))
    (e53 : PLAN_SCR = RDESC_BASE + 96 * (x.n * x.n))
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw_base : ((4 * (x.n * x.n * x.K + 1) * (x.n * x.n * x.K + 1) + 4 * 2 ^ (2 * M_p) + 4 * 2 ^ L +
      4 * x.q + 1024 : ℕ) : ℤ) ≤ lim.word)
    (hdp : dp + 22 ≤ lim.depth) (hPS64 : PLAN_SCR + 64 ≤ lim.space)
    (hHist_need : (need_hist xPars).Ok lim H_FULL (dp + 4))
    (hPlan_need : (F.planNeed [x.n, x.q, x.K]).Ok lim PLAN_SCR (dp + 10))
    (loc : ℕ → ℤ) {T : ℕ}
    (hl0 : loc 0 = (x.n : ℤ)) (hl1 : loc 1 = (x.q : ℤ)) (hl2 : loc 2 = (x.K : ℤ))
    (hl3 : loc 3 = ((w + 1 : ℕ) : ℤ)) (hl4 : loc 4 = (PARAM_OUT : ℤ)) (hl5 : loc 5 = (T_TAB : ℤ))
    (hl6 : loc 6 = (E_OFF : ℤ)) (hl7 : loc 7 = (E_I : ℤ)) (hl8 : loc 8 = (E_D : ℤ))
    (hl9 : loc 9 = (L_OFF : ℤ)) (hl10 : loc 10 = (L_VAL : ℤ)) (hl12 : loc 12 = (SOLS_OUT : ℤ))
    (hl14 : loc 14 = (x.ey : ℤ)) (hl18 : loc 18 = (L : ℤ)) (hl19 : loc 19 = (B : ℤ))
    (hl22 : loc 22 = (M_p : ℤ)) (hl25 : loc 25 = ((2 ^ L : ℕ) : ℤ))
    (hl27 : loc 27 = (T_MASKED : ℤ)) (hl28 : loc 28 = (READ_BLK : ℤ)) (hl29 : loc 29 = (READ_I : ℤ))
    (hl30 : loc 30 = (READ_D : ℤ)) (hl31 : loc 31 = (READ_IDX : ℤ)) (hl32 : loc 32 = (CANDS : ℤ))
    (hl33 : loc 33 = (SIEVE_SCR : ℤ)) (hl34 : loc 34 = (PHI : ℤ)) (hl35 : loc 35 = (X_OUT : ℤ))
    (hl36 : loc 36 = (Y_OUT : ℤ)) (hl37 : loc 37 = (Z_OUT : ℤ)) (hl38 : loc 38 = (H_FULL : ℤ))
    (hl39 : loc 39 = (TALLY_CTX : ℤ)) (hl40 : loc 40 = (KNOWN : ℤ)) (hl41 : loc 41 = (POOL_OUT : ℤ))
    (hl42 : loc 42 = (CHOSEN : ℤ)) (hl43 : loc 43 = (COLL_ARR : ℤ)) (hl44 : loc 44 = (AUX : ℤ))
    (hl45 : loc 45 = (COLL_OUT : ℤ)) (hl46 : loc 46 = (BUCKETS : ℤ)) (hl47 : loc 47 = (RAW_OUT : ℤ))
    (hl48 : loc 48 = (ACC_CNT : ℤ)) (hl49 : loc 49 = (ACC_SUM : ℤ))
    (hl50 : loc 50 = (NPIECES_CELL : ℤ)) (hl51 : loc 51 = (BDESC_BASE : ℤ))
    (hl52 : loc 52 = (RDESC_BASE : ℤ)) (hl53 : loc 53 = (PLAN_SCR : ℤ))
    (loc3 μ3 : ℕ → ℤ) (hlo3 : ∀ i < 54, loc3 i = loc i)
    (hl54 : loc3 54 = ((csr.eOff x.n : ℕ) : ℤ)) (hRpos : 1 ≤ csr.eOff x.n)
    (hlow3 : (∀ a < T_MASKED, μ3 a = μ1 a)) (hTM3 : (∀ i j : Fin x.n, μ3 (T_MASKED + i.val * x.n + j.val) =
      if srRootEyMask x i j = true then (((rootInstOfListInst x w).T i j).val : ℤ) else -1))
    (hRead3 : (∀ p : Fin (csr.eOff x.n), μ3 (READ_BLK + p.val) = ((srCsrReadBlk csr p).val : ℤ) ∧
      μ3 (READ_I + p.val) = ((csr.eI p.val).val : ℤ) ∧ μ3 (READ_D + p.val) = ((csr.eD p.val).val : ℤ)))
    (hT : srBuildReadIdxSteps x.n (x.n * x.n) + srBuildPrimeCandsSteps M_p + srRootDemHistSteps x.n 1 L w (x.n * x.n) (T_hist xPars) + (srOracleFreeRecoverySteps (Nat.log 4 (x.n * x.n * x.K + 1) + 1)
      (srRootPrimaryTallySteps (x.n * x.n) (2 ^ B) (F.tPlan x.n x.q x.K) (F.tBins x.n x.q x.K)
        (F.tDebits x.n x.q x.K))
      x.n L B (2 ^ M_p * 2 ^ M_p) M_p x.K (x.n * x.n) + srKnownToSubSolsSteps (x.n * x.n * x.K) + 400) + 100 ≤ T) :
    Ends lim (srRootPrimarySolveProg C_p F.kThreshNum F.P_plan P_hist F.iPlan F.iBins F.iDebits iHist ++ Rext) (dp + 2) (.call ((Program.behind F.P_plan P_hist).length + 10) [v 0, v 54, v 28, v 29, v 31] 55 ;;
      .call ((Program.behind F.P_plan P_hist).length + 12) [v 22, v 32, v 33] 55 ;; .call ((Program.behind F.P_plan P_hist).length + 16) [v 0, v 25, v 1, k 2, v 18, v 6, v 7, v 8, v 27,
        v 34, v 35, v 36, v 37, v 38, v 38] 56 ;; (srRootPrimaryStage34Stmt ((Program.behind F.P_plan P_hist).length + 28) ((Program.behind F.P_plan P_hist).length + 29))) ⟨loc3, μ3⟩ T
      (fun σ => ∃ outList : List (SrSol x.n x.n x.n w),
        outList.Nodup ∧ (∀ s, s ∈ outList ↔ s ∈ srFilteredRootSols x w) ∧
        σ.loc 0 = (outList.length : ℤ) ∧ Seg σ.mem SOLS_OUT (outList.flatMap srSolWords) ∧
        (∀ a < fr, σ.mem a = μ1 a)) := by
  set P0 := Program.behind F.P_plan P_hist
  set b := P0.length
  set helpers : Program := [
    srLog2Body, srDivNatBody, srPow2ScalarBody, srPow2Body, srBinSearchBody,
    srTransposeEyBody, srDirectDictMaskedBody (b + 3) (b + 4),
    srRootDirectFallbackBody (b + 5) (b + 6), srMaskRootTBody,
    srBuildRootReadsBody, srBuildReadIdxBody, sieveBody,
    srBuildPrimeCandsBody (b + 11), srPackRootHistXBody, srPackRootHistYBody,
    srExtractRootHistFoldBody,
    srRootDemHistBody (b + 13) (b + 14) (iHist + F.P_plan.length) (b + 15),
    srSubAccFromRawBody, srAdaptBucketsBody,
    srRootPrimaryTallyBody F.iPlan F.iBins F.iDebits (b + 17) (b + 18),
    srPrimeParityHashBody, srBitSufArrBody, srBuildTryPoolBody (b + 20),
    srSubtractKnownBody, srOracleFreeCollBody, srGreedyBitSelectBody,
    srOracleFreeBitSelectBody (b + 21) (b + 22) (b + 19) (b + 23) (b + 24) (b + 25),
    srTwoMarkPeelBody,
    srOracleFreeRecoveryLoopBody (b + 26) (b + 19) (b + 23) (b + 27),
    srKnownToSubSolsBody,
    srRootPrimarySolveBody C_p F.kThreshNum (b + 0) (b + 1) (b + 2) (b + 7)
      (b + 8) (b + 9) (b + 10) (b + 12) (b + 16) (b + 28) (b + 29)
  ]
  set P := srRootPrimarySolveProg C_p F.kThreshNum F.P_plan P_hist F.iPlan F.iBins F.iDebits iHist ++ Rext
  have hP_as_P0 : P = P0 ++ (helpers ++ Rext) := by
    dsimp only [P, srRootPrimarySolveProg, P0, helpers, b]; rw [List.append_assoc]
  have hP_as_Plan : P = F.P_plan ++ (P_hist.map (Stmt.shift F.P_plan.length) ++ (helpers ++ Rext)) := by
    rw [hP_as_P0]; dsimp only [P0, Program.behind]; rw [List.append_assoc]
  have hP_get : ∀ idx (hidx : idx < 31), P[b + idx]? = helpers[idx]? := by
    intro idx hidx
    rw [hP_as_P0, List.getElem?_append_right (by srTe_om), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by dsimp only [helpers]; simpa using hidx)]
  have hpMaskT : P[b + 8]? = some srMaskRootTBody := hP_get 8 (by srTe_om)
  have hpBuildReads : P[b + 9]? = some srBuildRootReadsBody := hP_get 9 (by srTe_om)
  have hpBuildReadIdx : P[b + 10]? = some srBuildReadIdxBody := hP_get 10 (by srTe_om)
  have hpPrimeCands : P[b + 12]? = some (srBuildPrimeCandsBody (b + 11)) := hP_get 12 (by srTe_om)
  have hpDemHist : P[b + 16]? = some (srRootDemHistBody (b + 13) (b + 14) (iHist + F.P_plan.length) (b + 15)) :=
    hP_get 16 (by srTe_om)
  -- Word / space facts (proved in a small context: `hw_base` makes `omega` slow)
  have hpowM : 2 ^ M_p ≤ 2 ^ (2 * M_p) := Nat.pow_le_pow_right (by norm_num) (by clear * - ; omega)
  have hw1024 : (1024 : ℤ) ≤ lim.word := by clear * - hw_base; omega
  have hw1 : (1 : ℤ) ≤ lim.word := by clear * - hw_base; omega
  have hw2Q : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word := by rw [← hq]; clear * - hw_base; omega
  have hhist_w : ((x.n + 1 : ℕ) : ℤ) ≤ lim.word := by clear * - hw_base hnL; omega
  have hw_L : ((2 * 2 ^ L + 1 : ℕ) : ℤ) ≤ lim.word := by clear * - hw_base; omega
  have hw_M : ((2 ^ M_p : ℕ) : ℤ) ≤ lim.word := by clear * - hw_base hpowM; omega
  have hw_2M : ((2 * 2 ^ M_p : ℕ) : ℤ) ≤ lim.word := by clear * - hw_base hpowM; omega
  have hw_coll : ((4 * (x.n * x.n * x.K + 1) * (x.n * x.n * x.K + 1) : ℕ) : ℤ) ≤ lim.word := by
    clear * - hw_base; omega
  have hpow_le : 2 ^ M_p ≤ 2 ^ M_p * 2 ^ M_p := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hnn_le : x.n * x.n ≤ x.n * x.n * x.q := Nat.le_mul_of_pos_right _ (by rw [hq]; exact Nat.two_pow_pos _)
  obtain ⟨S34, hS34⟩ : ∃ v, v = (srOracleFreeRecoverySteps (Nat.log 4 (x.n * x.n * x.K + 1) + 1)
      (srRootPrimaryTallySteps (x.n * x.n) (2 ^ B) (F.tPlan x.n x.q x.K) (F.tBins x.n x.q x.K)
        (F.tDebits x.n x.q x.K))
      x.n L B (2 ^ M_p * 2 ^ M_p) M_p x.K (x.n * x.n) + srKnownToSubSolsSteps (x.n * x.n * x.K) + 400) := ⟨_, rfl⟩
  rw [← hS34] at hT
  set R := csr.eOff x.n
  have hR_le_nn : R ≤ (x.n * x.n) := (srCsrRead_root_props hpre hq csr).1
  have hRprops := srCsrRead_root_props hpre hq csr
  set readBlk : Fin R → Fin x.n := srCsrReadBlk csr
  set readI : Fin R → Fin x.n := fun r => csr.eI r.val
  set readD : Fin R → ZMod (2 ^ w) := fun r => csr.eD r.val
  -- Stage 2a: iBuildReadIdx (with the "−1 off the reads" guarantee)
  have hIdx_m : Meets lim P (b + 10) (dp + 3) [(x.n : ℤ), R, READ_BLK, READ_I, READ_IDX] μ3
      (srBuildReadIdxSteps x.n (x.n * x.n))
      fun _ μ4 =>
        (∀ r : Fin R, μ4 (READ_IDX + (readBlk r).val * x.n + (readI r).val) = (r.val : ℤ)) ∧
        (∀ a, a < READ_IDX ∨ READ_IDX + (x.n * x.n) ≤ a → μ4 a = μ3 a) ∧
        (∀ b' i' : Fin x.n, (∀ r : Fin R, ¬(readBlk r = b' ∧ readI r = i')) →
          μ4 (READ_IDX + b'.val * x.n + i'.val) = -1) := by
    refine Meets.of_body hpBuildReadIdx ?_
    have h1 := sr2ri_buildReadIdx_ends (Prog := P) (READ_IDX := READ_IDX) (dp := dp + 3) (readBlk := readBlk) (readI := readI)
      hRprops.2.1 (fun r => (hRead3 r).1) (fun r => (hRead3 r).2.1)
      ⟨by srTe_om, by srTe_om, by srTe_om⟩ (fun a ha1 ha2 => ⟨Or.inr (by srTe_om), Or.inr (by srTe_om)⟩)
      hsw hw1 (by srTe_om)
    exact h1.mono (by unfold srBuildReadIdxSteps; srTe_om) fun _ h => h.2
  refine srTe_call (srBuildPrimeCandsSteps M_p + srRootDemHistSteps x.n 1 L w (x.n * x.n) (T_hist xPars) + S34 + 75) hIdx_m ?_
    ⟨fun e he => by simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> exact trivial,
     by simp [Expr.val, hl54, hlo3 0 (by norm_num), hlo3 28 (by norm_num), hlo3 29 (by norm_num), hlo3 31 (by norm_num), hl0, hl28, hl29, hl31]⟩
    (by srTe_om) (by (try simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost]); srTe_om)
  rintro r55a μ4 ⟨hIdx4, hpres4, hnone4⟩
  -- Stage 2b: iPrimeCands
  set Pset := Nat.primesLE (2 ^ M_p - 1)
  set C := Pset.card * 2 ^ M_p
  have hC_le_pow2Mp : C ≤ (2 ^ M_p * 2 ^ M_p) := Nat.mul_le_mul_right _ (by
    have hsub : Pset ⊆ Finset.range (2 ^ M_p) := fun p hp =>
      Finset.mem_range.mpr (by have := (Nat.mem_primesLE.mp hp).1; have := Nat.two_pow_pos M_p; srTe_om)
    exact le_trans (Finset.card_le_card hsub) (by simp))
  have hCx : (Nat.primesLE (2 ^ M_p - 1)).card * 2 ^ M_p ≤ 2 ^ M_p * 2 ^ M_p := hC_le_pow2Mp
  have hCands_m : Meets lim P (b + 12) (dp + 3) [(M_p : ℤ), CANDS, SIEVE_SCR] μ4
      (srBuildPrimeCandsSteps M_p)
      fun r μ5 =>
        r = (C : ℤ) ∧
        (∀ c : Fin C,
          μ5 (CANDS + 2 * c.val) = ((srPrimeCandAt M_p c).1 : ℤ) ∧
          μ5 (CANDS + 2 * c.val + 1) = ((srPrimeCandAt M_p c).2 : ℤ)) ∧
        (∀ a, (a < CANDS ∨ CANDS + 2 * C ≤ a) → (a < SIEVE_SCR ∨ SIEVE_SCR + 2 * 2 ^ M_p ≤ a) →
          μ5 a = μ4 a) := by
    refine Meets.of_body hpPrimeCands ?_
    exact (srBuildPrimeCands_ends (hP_get 11 (by srTe_om)) (by srTe_om)
      (by srTe_om) (by srTe_om) hsw (by srTe_om) (Or.inl (by srTe_om))).mono le_rfl
      fun _ h => ⟨h.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
  refine srTe_call (srRootDemHistSteps x.n 1 L w (x.n * x.n) (T_hist xPars) + S34 + 50) hCands_m ?_
    ⟨fun e he => by simp at he; rcases he with rfl | rfl | rfl <;> exact trivial,
     by simp [Expr.val, hlo3 22 (by norm_num), hlo3 32 (by norm_num), hlo3 33 (by norm_num), hl22, hl32, hl33]⟩
    (by srTe_om) (by (try simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost]); srTe_om)
  rintro r55 μ5 ⟨hr55, hCands5, hpres5⟩
  have hlo5 : ∀ i < 54, Function.update (Function.update loc3 55 r55a) 55 r55 i = loc i :=
    fun i hi => by rw [Function.update_of_ne (by clear * - hi; omega), Function.update_of_ne (by clear * - hi; omega)]; exact hlo3 i hi
  exact srTe_s2c_ends F hHistSol Rext lim dp x w fr μ μ1 hpre hq hnF hn1 hwin hpres1 csr hLR hparam3 hKpos hK_le hB_def hxPars hL2 hBL hnL h8K hPcard hT_eq hEo_eq hEi_eq hEd_eq hLo_eq hLv_eq ePO eTT eEO eEI eED eLO eLV eSO eSC e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39 e40 e41 e42 e43 e44 e45 e46 e47 e48 e49 e50 e51 e52 e53 hsw hw_base hdp hPS64 hHist_need hPlan_need loc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl12 hl14 hl18 hl19 hl22 hl25 hl27 hl28 hl29 hl30 hl31 hl32 hl33 hl34 hl35 hl36 hl37 hl38 hl39 hl40 hl41 hl42 hl43 hl44 hl45 hl46 hl47 hl48 hl49 hl50 hl51 hl52 hl53 _ μ5 hlo5
    (by rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num)]; exact hl54)
    (by rw [Function.update_self]; exact hr55) hRpos
    (fun a ha => by
      rw [hpres5 a (Or.inl (by srTe_om)) (Or.inl (by srTe_om)), hpres4 a (Or.inl (by srTe_om))]
      exact hlow3 a ha)
    (fun i j => by
      have hlt : T_MASKED + i.val * x.n + j.val < READ_BLK := srTe_lin_lt i.isLt j.isLt (by srTe_om)
      exact ((hpres5 _ (Or.inl (by srTe_om)) (Or.inl (by srTe_om))).trans ((hpres4 _ (Or.inl (by srTe_om))).trans (hTM3 i j))))
    (fun r => by
      have hr : r.val < R := r.isLt; refine ⟨?_, ?_, ?_⟩
      · exact ((hpres5 _ (Or.inl (by srTe_om)) (Or.inl (by srTe_om))).trans ((hpres4 _ (Or.inl (by srTe_om))).trans ((hRead3 r).1)))
      · exact ((hpres5 _ (Or.inl (by srTe_om)) (Or.inl (by srTe_om))).trans ((hpres4 _ (Or.inl (by srTe_om))).trans ((hRead3 r).2.1)))
      · exact ((hpres5 _ (Or.inl (by srTe_om)) (Or.inl (by srTe_om))).trans ((hpres4 _ (Or.inl (by srTe_om))).trans ((hRead3 r).2.2))))
    (fun r => by
      have hlt : READ_IDX + (srCsrReadBlk csr r).val * x.n + (csr.eI r.val).val < CANDS :=
        srTe_lin_lt (srCsrReadBlk csr r).isLt (csr.eI r.val).isLt (by srTe_om)
      exact ((hpres5 _ (Or.inl (by srTe_om)) (Or.inl (by srTe_om))).trans (hIdx4 r)))
    (fun b' i' h => by
      have hlt : READ_IDX + b'.val * x.n + i'.val < CANDS := srTe_lin_lt b'.isLt i'.isLt (by srTe_om)
      exact ((hpres5 _ (Or.inl (by srTe_om)) (Or.inl (by srTe_om))).trans (hnone4 b' i' h)))
    hCands5 (le_of_eq (by rw [hS34]))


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
# Shared-rows root primary driver: stages 1a–1b and the `R = 0` branch (`ModSr2TopEndsTail`)
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light Filter

set_option hygiene false in
/-- `omega` without the register facts `hl*` of `srTe_tail_ends` (they make `omega` very slow). -/
local macro "srTe_om" : tactic => `(tactic| first | (clear hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl12 hl14 hl18 hl19 hl22 hl25 hl27 hl28 hl29 hl30 hl31 hl32 hl33 hl34 hl35 hl36 hl37 hl38 hl39 hl40 hl41 hl42 hl43 hl44 hl45 hl46 hl47 hl48 hl49 hl50 hl51 hl52 hl53; (try clear hRprops); (try clear hw_base); (try clear hctxMem7); (try clear hw_coll); (try clear hw_2M); (try clear hw_M); (try clear hw_L); (try clear hhist_w); (try clear hw2Q); (try clear hparam3); (try clear hpowM); (try clear hpow_le); (try clear hPcard); (try clear hw1024); (try clear hw1); (try clear hsw); (try clear hC_le_pow2Mp); (try clear hnB3); (try clear hl54); (try clear hl55); (try clear hS34); omega) | (clear hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl12 hl14 hl18 hl19 hl22 hl25 hl27 hl28 hl29 hl30 hl31 hl32 hl33 hl34 hl35 hl36 hl37 hl38 hl39 hl40 hl41 hl42 hl43 hl44 hl45 hl46 hl47 hl48 hl49 hl50 hl51 hl52 hl53; (try clear hRprops); (try clear hw_base); (try clear hctxMem7); omega))

set_option hygiene false in
/-- `omega` over the arena layout equations only (no prime-count bound). -/
local macro "srTe_omb" : tactic => `(tactic| (clear * - ePO eTT eEO eEI eED eLO eLV eSO eSC e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39 e40 e41 e42 e43 e44 e45 e46 e47 e48 e49 e50 e51 e52 e53 hPS64 hR_le_nn hnn_le hdp hT_eq hEo_eq hEi_eq hEd_eq hLo_eq hLv_eq hpow_le; omega))

set_option hygiene false in
/-- `omega` over the arena layout equations only. -/
local macro "srTe_oml" : tactic => `(tactic| (clear * - ePO eTT eEO eEI eED eLO eLV eSO eSC e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39 e40 e41 e42 e43 e44 e45 e46 e47 e48 e49 e50 e51 e52 e53 hPS64 hR_le_nn hnn_le hdp hT_eq hEo_eq hEi_eq hEd_eq hLo_eq hLv_eq hpow_le hC_le_pow2Mp; omega))

set_option maxHeartbeats 2000000 in
/-- Stage 1b (`READ_*` arrays) and the `R = 0` branch of the fast path, then `srTe_s2ab_ends`. -/
theorem srTe_s1b_ends (F : SrRootPrimaryPlanCore) {C_p : ℕ}
    {P_hist : Program} {iHist : ℕ} {T_hist : List ℕ → ℕ} {need_hist : List ℕ → Need}
    (hHistSol : SolvesN incProdTask P_hist iHist T_hist need_hist)
    (Rext : Program) (lim : Limits) (dp : ℕ) (x : ListInst) (w fr : ℕ) (μ μ1 : ℕ → ℤ)
    (hpre : x.Pre μ fr) (hq : x.q = 2 ^ w)
    (hnF : F.N0 ≤ x.n) (hn1 : 1 ≤ x.n)
    (hwin : F.win x.n x.q)
    (hpres1 : ∀ a < fr, μ1 a = μ a)
    (csr : SrListCsr (rootInstOfListInst x w) μ1)
    (hLR : ∀ p < csr.lOff (x.n * x.n),
      0 ≤ μ1 (csr.L_VAL + p) ∧ μ1 (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (hparam3 : μ1 (fr + 3) = ((Nat.log 4 (x.n * x.n * x.K + 1) + 1 : ℕ) : ℤ))
    (hKpos : 1 ≤ x.K) (hK_le : x.K ≤ srRootKThresh F.kThreshNum x.n)
    {L B M_p : ℕ} {xPars : List ℕ}
    (hB_def : B = Nat.log2 (8 * x.K) + 1)
    (hxPars : xPars =
      [(incMixDims [IncFactor.dense 1 1 1 1] 1).BC, (incMixDims [IncFactor.dense 1 1 1 1] 1).AB,
       (incMixDims [IncFactor.dense 1 1 1 1] 1).AC, (incMixDims [IncFactor.dense 1 1 1 1] 1).ACU,
       (incMixDims [IncFactor.dense 1 1 1 1] 1).ABU, (incMixDims [IncFactor.dense 1 1 1 1] 1).CU,
       L, x.q, x.n, incSize (incMixDims [IncFactor.dense 1 1 1 1] 1) L x.q] ++
      incUsPars (incMixUs [IncFactor.dense 1 1 1 1] 1))
    (hL2 : 2 ≤ L) (hBL : B ≤ L) (hnL : x.n ≤ 2 ^ L) (h8K : 8 * x.K ≤ 2 ^ B)
    (hPcard : L ^ 3 ≤ (Nat.primesLE (2 ^ M_p - 1)).card)
    {PARAM_OUT T_TAB E_OFF E_I E_D L_OFF L_VAL SOLS_OUT SCRATCH : ℕ}
    {T_MASKED READ_BLK READ_I READ_D READ_IDX CANDS SIEVE_SCR PHI X_OUT Y_OUT Z_OUT H_FULL TALLY_CTX
      KNOWN POOL_OUT CHOSEN COLL_ARR AUX COLL_OUT BUCKETS RAW_OUT ACC_CNT ACC_SUM NPIECES_CELL
      BDESC_BASE RDESC_BASE PLAN_SCR : ℕ}
    (hT_eq : csr.T_TAB = T_TAB) (hEo_eq : csr.E_OFF = E_OFF) (hEi_eq : csr.E_I = E_I)
    (hEd_eq : csr.E_D = E_D) (hLo_eq : csr.L_OFF = L_OFF) (hLv_eq : csr.L_VAL = L_VAL)
    (ePO : PARAM_OUT = fr) (eTT : T_TAB = PARAM_OUT + 64) (eEO : E_OFF = T_TAB + x.n * x.n)
    (eEI : E_I = E_OFF + x.n + 1) (eED : E_D = E_I + x.n * x.n) (eLO : L_OFF = E_D + x.n * x.n)
    (eLV : L_VAL = L_OFF + x.n * x.n + 1)
    (eSO : SOLS_OUT = L_VAL + x.n * x.n * x.q + 2 * x.q + (w + 1))
    (eSC : SCRATCH = SOLS_OUT + 5 * (x.n * x.n) * x.K + 1)
    (e27 : T_MASKED = SCRATCH) (e28 : READ_BLK = T_MASKED + x.n * x.n)
    (e29 : READ_I = READ_BLK + x.n * x.n) (e30 : READ_D = READ_I + x.n * x.n)
    (e31 : READ_IDX = READ_D + x.n * x.n) (e32 : CANDS = READ_IDX + x.n * x.n)
    (e33 : SIEVE_SCR = CANDS + 2 * (2 ^ M_p * 2 ^ M_p)) (e34 : PHI = SIEVE_SCR + 2 * 2 ^ M_p)
    (e35 : X_OUT = PHI + 1) (e36 : Y_OUT = X_OUT + 2 ^ L * 2 ^ L * x.q)
    (e37 : Z_OUT = Y_OUT + 2 ^ L * 2 ^ L * x.q)
    (e38 : H_FULL = Z_OUT + 2 ^ L * 2 ^ L * (2 * x.q - 1))
    (e39 : TALLY_CTX = H_FULL + x.n * x.n * x.q) (e40 : KNOWN = TALLY_CTX + 32)
    (e41 : POOL_OUT = KNOWN + 2 * (x.n * x.n * x.K + x.n * x.n * 2 ^ B)) (e42 : CHOSEN = POOL_OUT + x.n)
    (e43 : COLL_ARR = CHOSEN + 2 * B) (e44 : AUX = COLL_ARR + 2 ^ M_p * 2 ^ M_p)
    (e45 : COLL_OUT = AUX + (2 * L + M_p + 3 * x.n)) (e46 : BUCKETS = COLL_OUT + 1)
    (e47 : RAW_OUT = BUCKETS + 3 * (x.n * x.n) * 2 ^ B)
    (e48 : ACC_CNT = RAW_OUT + 2 * (x.n * x.n) * 2 ^ B)
    (e49 : ACC_SUM = ACC_CNT + x.n * x.n * 2 ^ B) (e50 : NPIECES_CELL = ACC_SUM + x.n * x.n * 2 ^ B)
    (e51 : BDESC_BASE = NPIECES_CELL + 1) (e52 : RDESC_BASE = BDESC_BASE + 56 * (x.n * x.n))
    (e53 : PLAN_SCR = RDESC_BASE + 96 * (x.n * x.n))
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw_base : ((4 * (x.n * x.n * x.K + 1) * (x.n * x.n * x.K + 1) + 4 * 2 ^ (2 * M_p) + 4 * 2 ^ L +
      4 * x.q + 1024 : ℕ) : ℤ) ≤ lim.word)
    (hdp : dp + 22 ≤ lim.depth) (hPS64 : PLAN_SCR + 64 ≤ lim.space)
    (hHist_need : (need_hist xPars).Ok lim H_FULL (dp + 4))
    (hPlan_need : (F.planNeed [x.n, x.q, x.K]).Ok lim PLAN_SCR (dp + 10))
    (loc : ℕ → ℤ) {T : ℕ}
    (hl0 : loc 0 = (x.n : ℤ)) (hl1 : loc 1 = (x.q : ℤ)) (hl2 : loc 2 = (x.K : ℤ))
    (hl3 : loc 3 = ((w + 1 : ℕ) : ℤ)) (hl4 : loc 4 = (PARAM_OUT : ℤ)) (hl5 : loc 5 = (T_TAB : ℤ))
    (hl6 : loc 6 = (E_OFF : ℤ)) (hl7 : loc 7 = (E_I : ℤ)) (hl8 : loc 8 = (E_D : ℤ))
    (hl9 : loc 9 = (L_OFF : ℤ)) (hl10 : loc 10 = (L_VAL : ℤ)) (hl12 : loc 12 = (SOLS_OUT : ℤ))
    (hl14 : loc 14 = (x.ey : ℤ)) (hl18 : loc 18 = (L : ℤ)) (hl19 : loc 19 = (B : ℤ))
    (hl22 : loc 22 = (M_p : ℤ)) (hl25 : loc 25 = ((2 ^ L : ℕ) : ℤ))
    (hl27 : loc 27 = (T_MASKED : ℤ)) (hl28 : loc 28 = (READ_BLK : ℤ)) (hl29 : loc 29 = (READ_I : ℤ))
    (hl30 : loc 30 = (READ_D : ℤ)) (hl31 : loc 31 = (READ_IDX : ℤ)) (hl32 : loc 32 = (CANDS : ℤ))
    (hl33 : loc 33 = (SIEVE_SCR : ℤ)) (hl34 : loc 34 = (PHI : ℤ)) (hl35 : loc 35 = (X_OUT : ℤ))
    (hl36 : loc 36 = (Y_OUT : ℤ)) (hl37 : loc 37 = (Z_OUT : ℤ)) (hl38 : loc 38 = (H_FULL : ℤ))
    (hl39 : loc 39 = (TALLY_CTX : ℤ)) (hl40 : loc 40 = (KNOWN : ℤ)) (hl41 : loc 41 = (POOL_OUT : ℤ))
    (hl42 : loc 42 = (CHOSEN : ℤ)) (hl43 : loc 43 = (COLL_ARR : ℤ)) (hl44 : loc 44 = (AUX : ℤ))
    (hl45 : loc 45 = (COLL_OUT : ℤ)) (hl46 : loc 46 = (BUCKETS : ℤ)) (hl47 : loc 47 = (RAW_OUT : ℤ))
    (hl48 : loc 48 = (ACC_CNT : ℤ)) (hl49 : loc 49 = (ACC_SUM : ℤ))
    (hl50 : loc 50 = (NPIECES_CELL : ℤ)) (hl51 : loc 51 = (BDESC_BASE : ℤ))
    (hl52 : loc 52 = (RDESC_BASE : ℤ)) (hl53 : loc 53 = (PLAN_SCR : ℤ))
    (loc2 μ2 : ℕ → ℤ) (hlo2 : ∀ i < 54, loc2 i = loc i)
    (hlow2 : (∀ a < T_MASKED, μ2 a = μ1 a)) (hTM2 : (∀ i j : Fin x.n, μ2 (T_MASKED + i.val * x.n + j.val) =
      if srRootEyMask x i j = true then (((rootInstOfListInst x w).T i j).val : ℤ) else -1))
    (hT : srBuildRootReadsSteps x.n (x.n * x.n) + srBuildReadIdxSteps x.n (x.n * x.n) + srBuildPrimeCandsSteps M_p + srRootDemHistSteps x.n 1 L w (x.n * x.n) (T_hist xPars) + (srOracleFreeRecoverySteps (Nat.log 4 (x.n * x.n * x.K + 1) + 1)
      (srRootPrimaryTallySteps (x.n * x.n) (2 ^ B) (F.tPlan x.n x.q x.K) (F.tBins x.n x.q x.K)
        (F.tDebits x.n x.q x.K))
      x.n L B (2 ^ M_p * 2 ^ M_p) M_p x.K (x.n * x.n) + srKnownToSubSolsSteps (x.n * x.n * x.K) + 400) + 150 ≤ T) :
    Ends lim (srRootPrimarySolveProg C_p F.kThreshNum F.P_plan P_hist F.iPlan F.iBins F.iDebits iHist ++ Rext) (dp + 2) (.call ((Program.behind F.P_plan P_hist).length + 9) [v 0, v 6, v 7, v 8, v 28, v 29, v 30] 54 ;;
      .ite (v 54 =' k 0) (.set 0 (k 0)) (.call ((Program.behind F.P_plan P_hist).length + 10) [v 0, v 54, v 28, v 29, v 31] 55 ;;
      .call ((Program.behind F.P_plan P_hist).length + 12) [v 22, v 32, v 33] 55 ;; .call ((Program.behind F.P_plan P_hist).length + 16) [v 0, v 25, v 1, k 2, v 18, v 6, v 7, v 8, v 27,
        v 34, v 35, v 36, v 37, v 38, v 38] 56 ;; (srRootPrimaryStage34Stmt ((Program.behind F.P_plan P_hist).length + 28) ((Program.behind F.P_plan P_hist).length + 29)))) ⟨loc2, μ2⟩ T
      (fun σ => ∃ outList : List (SrSol x.n x.n x.n w),
        outList.Nodup ∧ (∀ s, s ∈ outList ↔ s ∈ srFilteredRootSols x w) ∧
        σ.loc 0 = (outList.length : ℤ) ∧ Seg σ.mem SOLS_OUT (outList.flatMap srSolWords) ∧
        (∀ a < fr, σ.mem a = μ1 a)) := by
  set P0 := Program.behind F.P_plan P_hist
  set b := P0.length
  set helpers : Program := [
    srLog2Body, srDivNatBody, srPow2ScalarBody, srPow2Body, srBinSearchBody,
    srTransposeEyBody, srDirectDictMaskedBody (b + 3) (b + 4),
    srRootDirectFallbackBody (b + 5) (b + 6), srMaskRootTBody,
    srBuildRootReadsBody, srBuildReadIdxBody, sieveBody,
    srBuildPrimeCandsBody (b + 11), srPackRootHistXBody, srPackRootHistYBody,
    srExtractRootHistFoldBody,
    srRootDemHistBody (b + 13) (b + 14) (iHist + F.P_plan.length) (b + 15),
    srSubAccFromRawBody, srAdaptBucketsBody,
    srRootPrimaryTallyBody F.iPlan F.iBins F.iDebits (b + 17) (b + 18),
    srPrimeParityHashBody, srBitSufArrBody, srBuildTryPoolBody (b + 20),
    srSubtractKnownBody, srOracleFreeCollBody, srGreedyBitSelectBody,
    srOracleFreeBitSelectBody (b + 21) (b + 22) (b + 19) (b + 23) (b + 24) (b + 25),
    srTwoMarkPeelBody,
    srOracleFreeRecoveryLoopBody (b + 26) (b + 19) (b + 23) (b + 27),
    srKnownToSubSolsBody,
    srRootPrimarySolveBody C_p F.kThreshNum (b + 0) (b + 1) (b + 2) (b + 7)
      (b + 8) (b + 9) (b + 10) (b + 12) (b + 16) (b + 28) (b + 29)
  ]
  set P := srRootPrimarySolveProg C_p F.kThreshNum F.P_plan P_hist F.iPlan F.iBins F.iDebits iHist ++ Rext
  have hP_as_P0 : P = P0 ++ (helpers ++ Rext) := by
    dsimp only [P, srRootPrimarySolveProg, P0, helpers, b]; rw [List.append_assoc]
  have hP_as_Plan : P = F.P_plan ++ (P_hist.map (Stmt.shift F.P_plan.length) ++ (helpers ++ Rext)) := by
    rw [hP_as_P0]; dsimp only [P0, Program.behind]; rw [List.append_assoc]
  have hP_get : ∀ idx (hidx : idx < 31), P[b + idx]? = helpers[idx]? := by
    intro idx hidx
    rw [hP_as_P0, List.getElem?_append_right (by srTe_om), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by dsimp only [helpers]; simpa using hidx)]
  have hpMaskT : P[b + 8]? = some srMaskRootTBody := hP_get 8 (by srTe_om)
  have hpBuildReads : P[b + 9]? = some srBuildRootReadsBody := hP_get 9 (by srTe_om)
  have hpBuildReadIdx : P[b + 10]? = some srBuildReadIdxBody := hP_get 10 (by srTe_om)
  have hpPrimeCands : P[b + 12]? = some (srBuildPrimeCandsBody (b + 11)) := hP_get 12 (by srTe_om)
  have hpDemHist : P[b + 16]? = some (srRootDemHistBody (b + 13) (b + 14) (iHist + F.P_plan.length) (b + 15)) :=
    hP_get 16 (by srTe_om)
  -- Word / space facts (proved in a small context: `hw_base` makes `omega` slow)
  have hpowM : 2 ^ M_p ≤ 2 ^ (2 * M_p) := Nat.pow_le_pow_right (by norm_num) (by clear * - ; omega)
  have hw1024 : (1024 : ℤ) ≤ lim.word := by clear * - hw_base; omega
  have hw1 : (1 : ℤ) ≤ lim.word := by clear * - hw_base; omega
  have hw2Q : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word := by rw [← hq]; clear * - hw_base; omega
  have hhist_w : ((x.n + 1 : ℕ) : ℤ) ≤ lim.word := by clear * - hw_base hnL; omega
  have hw_L : ((2 * 2 ^ L + 1 : ℕ) : ℤ) ≤ lim.word := by clear * - hw_base; omega
  have hw_M : ((2 ^ M_p : ℕ) : ℤ) ≤ lim.word := by clear * - hw_base hpowM; omega
  have hw_2M : ((2 * 2 ^ M_p : ℕ) : ℤ) ≤ lim.word := by clear * - hw_base hpowM; omega
  have hw_coll : ((4 * (x.n * x.n * x.K + 1) * (x.n * x.n * x.K + 1) : ℕ) : ℤ) ≤ lim.word := by
    clear * - hw_base; omega
  have hpow_le : 2 ^ M_p ≤ 2 ^ M_p * 2 ^ M_p := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hnn_le : x.n * x.n ≤ x.n * x.n * x.q := Nat.le_mul_of_pos_right _ (by rw [hq]; exact Nat.two_pow_pos _)
  obtain ⟨S34, hS34⟩ : ∃ v, v = (srOracleFreeRecoverySteps (Nat.log 4 (x.n * x.n * x.K + 1) + 1)
      (srRootPrimaryTallySteps (x.n * x.n) (2 ^ B) (F.tPlan x.n x.q x.K) (F.tBins x.n x.q x.K)
        (F.tDebits x.n x.q x.K))
      x.n L B (2 ^ M_p * 2 ^ M_p) M_p x.K (x.n * x.n) + srKnownToSubSolsSteps (x.n * x.n * x.K) + 400) := ⟨_, rfl⟩
  rw [← hS34] at hT
  -- Stage 1b: iBuildReads
  set R := csr.eOff x.n
  have hRprops := srCsrRead_root_props hpre hq csr
  have hR_le_nn : R ≤ (x.n * x.n) := hRprops.1
  have hlOff_le : csr.lOff (x.n * x.n) ≤ x.n * x.n * x.q := srTe_lOff_root_le hq hn1 csr
  have hb1 : csr.T_TAB + x.n * x.n ≤ T_MASKED := by rw [hT_eq]; srTe_om
  have hb2 : csr.E_OFF + x.n + 1 ≤ T_MASKED := by rw [hEo_eq]; srTe_om
  have hb3 : csr.E_I + csr.eOff x.n ≤ T_MASKED := by rw [hEi_eq]; srTe_om
  have hb4 : csr.E_D + csr.eOff x.n ≤ T_MASKED := by rw [hEd_eq]; srTe_om
  have hb5 : csr.L_OFF + x.n * x.n + 1 ≤ T_MASKED := by rw [hLo_eq]; srTe_om
  have hb6 : csr.L_VAL + csr.lOff (x.n * x.n) ≤ T_MASKED := by rw [hLv_eq]; srTe_om
  let hcsr2 : SrListCsr (rootInstOfListInst x w) μ2 :=
    srTe_csrBelow csr T_MASKED hlow2 hb1 hb2 hb3 hb4 hb5 hb6
  have hc2EO : hcsr2.E_OFF = E_OFF := hEo_eq
  have hc2EI : hcsr2.E_I = E_I := hEi_eq
  have hc2ED : hcsr2.E_D = E_D := hEd_eq
  have hReads_m : Meets lim P (b + 9) (dp + 3)
      [(x.n : ℤ), E_OFF, E_I, E_D, READ_BLK, READ_I, READ_D] μ2 (srBuildRootReadsSteps x.n (x.n * x.n))
      fun r μ3 =>
        r = (R : ℤ) ∧
        (∀ p : Fin R, μ3 (READ_BLK + p.val) = ((srCsrReadBlk csr p).val : ℤ) ∧
          μ3 (READ_I + p.val) = ((csr.eI p.val).val : ℤ) ∧
          μ3 (READ_D + p.val) = ((csr.eD p.val).val : ℤ)) ∧
        (∀ a, (a < READ_BLK ∨ READ_BLK + R ≤ a) →
              (a < READ_I ∨ READ_I + R ≤ a) →
              (a < READ_D ∨ READ_D + R ≤ a) → μ3 a = μ2 a) := by
    refine Meets.of_body hpBuildReads ?_
    have h1 := srBuildRootReads_ends (Prog := P) (dp := dp + 3) (READ_BLK := READ_BLK) (READ_I := READ_I)
      (READ_D := READ_D) hcsr2
      ⟨(by rw [hEo_eq]; srTe_omb : csr.E_OFF + x.n + 1 ≤ lim.space),
       (by rw [hEi_eq]; srTe_omb : csr.E_I + csr.eOff x.n ≤ lim.space),
       (by rw [hEd_eq]; srTe_omb : csr.E_D + csr.eOff x.n ≤ lim.space)⟩
      ⟨(by srTe_omb : READ_BLK + csr.eOff x.n ≤ lim.space),
       (by srTe_omb : READ_I + csr.eOff x.n ≤ lim.space),
       (by srTe_omb : READ_D + csr.eOff x.n ≤ lim.space)⟩
      (fun a => srTe_reads_disj (R := R) (by rw [hc2EO]; srTe_omb) (by rw [hc2EI]; srTe_omb)
        (by rw [hc2ED]; srTe_omb) (by srTe_omb) (by srTe_omb))
      hsw hw1
    rw [hc2EO, hc2EI, hc2ED] at h1
    have hle : srBuildRootReadsSteps x.n R ≤ srBuildRootReadsSteps x.n (x.n * x.n) := by
      unfold srBuildRootReadsSteps; srTe_omb
    refine (h1.mono hle fun σ ⟨hloc0, hmemR, hpres3⟩ => ⟨hloc0, fun p => ?_, hpres3⟩)
    have hsp := srCsrReadBlk_spec csr p
    exact hmemR (srCsrReadBlk csr p) p.val hsp.1 hsp.2
  clear hc2EO hc2EI hc2ED hcsr2
  refine srTe_call (srBuildReadIdxSteps x.n (x.n * x.n) + srBuildPrimeCandsSteps M_p + srRootDemHistSteps x.n 1 L w (x.n * x.n) (T_hist xPars) + S34 + 120) hReads_m ?_
    ⟨fun e he => by simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact trivial,
     by simp [Expr.val, hlo2 0 (by norm_num), hlo2 6 (by norm_num), hlo2 7 (by norm_num), hlo2 8 (by norm_num), hlo2 28 (by norm_num), hlo2 29 (by norm_num), hlo2 30 (by norm_num), hl0, hl6, hl7, hl8, hl28, hl29, hl30]⟩
    (by srTe_om) (by (try simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost]); srTe_om)
  rintro r54 μ3 ⟨hr54, hRmem3, hpres3⟩
  -- Branch 3: R = 0 shortcut
  refine srTe_ite (srBuildReadIdxSteps x.n (x.n * x.n) + srBuildPrimeCandsSteps M_p + srRootDemHistSteps x.n 1 L w (x.n * x.n) (T_hist xPars) + S34 + 100) (fun hR0_c => ?_) (fun hR0_c => ?_)
    (by exact ⟨trivial, by simp [Expr.Safe]; srTe_om⟩)
    (by (try simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost]); srTe_om)
  · have hR0 : R = 0 := by
      have h' : Function.update loc2 54 r54 54 = 0 := hR0_c
      rw [Function.update_self] at h'; srTe_om
    refine sr_set (0 : ℤ) ?_ (sr_gv_const (c := 0) (by srTe_om))
      (by (try simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost]); srTe_om)
    refine ⟨[], List.nodup_nil, fun s => ?_, by simp, by simp [Seg], fun a ha => ?_⟩
    · rw [hRprops.2.2.2.2.2.2.2 hR0]; simp
    · dsimp only
      rw [hpres3 a (Or.inl (by srTe_om)) (Or.inl (by srTe_om)) (Or.inl (by srTe_om)), hlow2 a (by srTe_om)]
  · have hRpos : 1 ≤ R := by
      have h' : Function.update loc2 54 r54 54 ≠ 0 := hR0_c
      rw [Function.update_self] at h'; srTe_om
    exact srTe_s2ab_ends F hHistSol Rext lim dp x w fr μ μ1 hpre hq hnF hn1 hwin hpres1 csr hLR hparam3 hKpos hK_le hB_def hxPars hL2 hBL hnL h8K hPcard hT_eq hEo_eq hEi_eq hEd_eq hLo_eq hLv_eq ePO eTT eEO eEI eED eLO eLV eSO eSC e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39 e40 e41 e42 e43 e44 e45 e46 e47 e48 e49 e50 e51 e52 e53 hsw hw_base hdp hPS64 hHist_need hPlan_need loc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl12 hl14 hl18 hl19 hl22 hl25 hl27 hl28 hl29 hl30 hl31 hl32 hl33 hl34 hl35 hl36 hl37 hl38 hl39 hl40 hl41 hl42 hl43 hl44 hl45 hl46 hl47 hl48 hl49 hl50 hl51 hl52 hl53 _ μ3
      (fun i hi => by rw [Function.update_of_ne (by clear * - hi; omega)]; exact hlo2 i hi)
      (by rw [Function.update_self]; exact hr54) hRpos
      (fun a ha => by
        rw [hpres3 a (Or.inl (by srTe_om)) (Or.inl (by srTe_om)) (Or.inl (by srTe_om))]; exact hlow2 a ha)
      (fun i j => by
        have hlt : T_MASKED + i.val * x.n + j.val < READ_BLK := srTe_lin_lt i.isLt j.isLt (by srTe_om)
        exact ((hpres3 _ (Or.inl (by srTe_om)) (Or.inl (by srTe_om)) (Or.inl (by srTe_om))).trans (hTM2 i j)))
      hRmem3 (le_of_eq (by rw [hS34]))

set_option maxHeartbeats 2000000 in
/-- The fast path of `srRootPrimarySolveBody` after the register block: stage 1a (`T_MASKED`),
1b (root reads), the `R = 0` shortcut, 2a (`READ_IDX`), 2b (prime candidates), 2c (demand
histogram) and stages 3–4 through `srRootPrimarySolve_stage34_ends`, with the planner call
discharged by `F.hPlanSpec`. All parameters (`L`, `B`, `M_p`) and arena pointers are opaque
variables, so that `omega` never sees the defining terms. -/
theorem srTe_tail_ends (F : SrRootPrimaryPlanCore) {C_p : ℕ}
    {P_hist : Program} {iHist : ℕ} {T_hist : List ℕ → ℕ} {need_hist : List ℕ → Need}
    (hHistSol : SolvesN incProdTask P_hist iHist T_hist need_hist)
    (Rext : Program) (lim : Limits) (dp : ℕ) (x : ListInst) (w fr : ℕ) (μ μ1 : ℕ → ℤ)
    (hpre : x.Pre μ fr) (hq : x.q = 2 ^ w)
    (hnF : F.N0 ≤ x.n) (hn1 : 1 ≤ x.n)
    (hwin : F.win x.n x.q)
    (hpres1 : ∀ a < fr, μ1 a = μ a)
    (csr : SrListCsr (rootInstOfListInst x w) μ1)
    (hLR : ∀ p < csr.lOff (x.n * x.n),
      0 ≤ μ1 (csr.L_VAL + p) ∧ μ1 (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (hparam3 : μ1 (fr + 3) = ((Nat.log 4 (x.n * x.n * x.K + 1) + 1 : ℕ) : ℤ))
    (hKpos : 1 ≤ x.K) (hK_le : x.K ≤ srRootKThresh F.kThreshNum x.n)
    {L B M_p : ℕ} {xPars : List ℕ}
    (hB_def : B = Nat.log2 (8 * x.K) + 1)
    (hxPars : xPars =
      [(incMixDims [IncFactor.dense 1 1 1 1] 1).BC, (incMixDims [IncFactor.dense 1 1 1 1] 1).AB,
       (incMixDims [IncFactor.dense 1 1 1 1] 1).AC, (incMixDims [IncFactor.dense 1 1 1 1] 1).ACU,
       (incMixDims [IncFactor.dense 1 1 1 1] 1).ABU, (incMixDims [IncFactor.dense 1 1 1 1] 1).CU,
       L, x.q, x.n, incSize (incMixDims [IncFactor.dense 1 1 1 1] 1) L x.q] ++
      incUsPars (incMixUs [IncFactor.dense 1 1 1 1] 1))
    (hL2 : 2 ≤ L) (hBL : B ≤ L) (hnL : x.n ≤ 2 ^ L) (h8K : 8 * x.K ≤ 2 ^ B)
    (hPcard : L ^ 3 ≤ (Nat.primesLE (2 ^ M_p - 1)).card)
    {PARAM_OUT T_TAB E_OFF E_I E_D L_OFF L_VAL SOLS_OUT SCRATCH : ℕ}
    {T_MASKED READ_BLK READ_I READ_D READ_IDX CANDS SIEVE_SCR PHI X_OUT Y_OUT Z_OUT H_FULL TALLY_CTX
      KNOWN POOL_OUT CHOSEN COLL_ARR AUX COLL_OUT BUCKETS RAW_OUT ACC_CNT ACC_SUM NPIECES_CELL
      BDESC_BASE RDESC_BASE PLAN_SCR : ℕ}
    (hT_eq : csr.T_TAB = T_TAB) (hEo_eq : csr.E_OFF = E_OFF) (hEi_eq : csr.E_I = E_I)
    (hEd_eq : csr.E_D = E_D) (hLo_eq : csr.L_OFF = L_OFF) (hLv_eq : csr.L_VAL = L_VAL)
    (ePO : PARAM_OUT = fr) (eTT : T_TAB = PARAM_OUT + 64) (eEO : E_OFF = T_TAB + x.n * x.n)
    (eEI : E_I = E_OFF + x.n + 1) (eED : E_D = E_I + x.n * x.n) (eLO : L_OFF = E_D + x.n * x.n)
    (eLV : L_VAL = L_OFF + x.n * x.n + 1)
    (eSO : SOLS_OUT = L_VAL + x.n * x.n * x.q + 2 * x.q + (w + 1))
    (eSC : SCRATCH = SOLS_OUT + 5 * (x.n * x.n) * x.K + 1)
    (e27 : T_MASKED = SCRATCH) (e28 : READ_BLK = T_MASKED + x.n * x.n)
    (e29 : READ_I = READ_BLK + x.n * x.n) (e30 : READ_D = READ_I + x.n * x.n)
    (e31 : READ_IDX = READ_D + x.n * x.n) (e32 : CANDS = READ_IDX + x.n * x.n)
    (e33 : SIEVE_SCR = CANDS + 2 * (2 ^ M_p * 2 ^ M_p)) (e34 : PHI = SIEVE_SCR + 2 * 2 ^ M_p)
    (e35 : X_OUT = PHI + 1) (e36 : Y_OUT = X_OUT + 2 ^ L * 2 ^ L * x.q)
    (e37 : Z_OUT = Y_OUT + 2 ^ L * 2 ^ L * x.q)
    (e38 : H_FULL = Z_OUT + 2 ^ L * 2 ^ L * (2 * x.q - 1))
    (e39 : TALLY_CTX = H_FULL + x.n * x.n * x.q) (e40 : KNOWN = TALLY_CTX + 32)
    (e41 : POOL_OUT = KNOWN + 2 * (x.n * x.n * x.K + x.n * x.n * 2 ^ B)) (e42 : CHOSEN = POOL_OUT + x.n)
    (e43 : COLL_ARR = CHOSEN + 2 * B) (e44 : AUX = COLL_ARR + 2 ^ M_p * 2 ^ M_p)
    (e45 : COLL_OUT = AUX + (2 * L + M_p + 3 * x.n)) (e46 : BUCKETS = COLL_OUT + 1)
    (e47 : RAW_OUT = BUCKETS + 3 * (x.n * x.n) * 2 ^ B)
    (e48 : ACC_CNT = RAW_OUT + 2 * (x.n * x.n) * 2 ^ B)
    (e49 : ACC_SUM = ACC_CNT + x.n * x.n * 2 ^ B) (e50 : NPIECES_CELL = ACC_SUM + x.n * x.n * 2 ^ B)
    (e51 : BDESC_BASE = NPIECES_CELL + 1) (e52 : RDESC_BASE = BDESC_BASE + 56 * (x.n * x.n))
    (e53 : PLAN_SCR = RDESC_BASE + 96 * (x.n * x.n))
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw_base : ((4 * (x.n * x.n * x.K + 1) * (x.n * x.n * x.K + 1) + 4 * 2 ^ (2 * M_p) + 4 * 2 ^ L +
      4 * x.q + 1024 : ℕ) : ℤ) ≤ lim.word)
    (hdp : dp + 22 ≤ lim.depth) (hPS64 : PLAN_SCR + 64 ≤ lim.space)
    (hHist_need : (need_hist xPars).Ok lim H_FULL (dp + 4))
    (hPlan_need : (F.planNeed [x.n, x.q, x.K]).Ok lim PLAN_SCR (dp + 10))
    (loc : ℕ → ℤ) {T : ℕ}
    (hl0 : loc 0 = (x.n : ℤ)) (hl1 : loc 1 = (x.q : ℤ)) (hl2 : loc 2 = (x.K : ℤ))
    (hl3 : loc 3 = ((w + 1 : ℕ) : ℤ)) (hl4 : loc 4 = (PARAM_OUT : ℤ)) (hl5 : loc 5 = (T_TAB : ℤ))
    (hl6 : loc 6 = (E_OFF : ℤ)) (hl7 : loc 7 = (E_I : ℤ)) (hl8 : loc 8 = (E_D : ℤ))
    (hl9 : loc 9 = (L_OFF : ℤ)) (hl10 : loc 10 = (L_VAL : ℤ)) (hl12 : loc 12 = (SOLS_OUT : ℤ))
    (hl14 : loc 14 = (x.ey : ℤ)) (hl18 : loc 18 = (L : ℤ)) (hl19 : loc 19 = (B : ℤ))
    (hl22 : loc 22 = (M_p : ℤ)) (hl25 : loc 25 = ((2 ^ L : ℕ) : ℤ))
    (hl27 : loc 27 = (T_MASKED : ℤ)) (hl28 : loc 28 = (READ_BLK : ℤ)) (hl29 : loc 29 = (READ_I : ℤ))
    (hl30 : loc 30 = (READ_D : ℤ)) (hl31 : loc 31 = (READ_IDX : ℤ)) (hl32 : loc 32 = (CANDS : ℤ))
    (hl33 : loc 33 = (SIEVE_SCR : ℤ)) (hl34 : loc 34 = (PHI : ℤ)) (hl35 : loc 35 = (X_OUT : ℤ))
    (hl36 : loc 36 = (Y_OUT : ℤ)) (hl37 : loc 37 = (Z_OUT : ℤ)) (hl38 : loc 38 = (H_FULL : ℤ))
    (hl39 : loc 39 = (TALLY_CTX : ℤ)) (hl40 : loc 40 = (KNOWN : ℤ)) (hl41 : loc 41 = (POOL_OUT : ℤ))
    (hl42 : loc 42 = (CHOSEN : ℤ)) (hl43 : loc 43 = (COLL_ARR : ℤ)) (hl44 : loc 44 = (AUX : ℤ))
    (hl45 : loc 45 = (COLL_OUT : ℤ)) (hl46 : loc 46 = (BUCKETS : ℤ)) (hl47 : loc 47 = (RAW_OUT : ℤ))
    (hl48 : loc 48 = (ACC_CNT : ℤ)) (hl49 : loc 49 = (ACC_SUM : ℤ))
    (hl50 : loc 50 = (NPIECES_CELL : ℤ)) (hl51 : loc 51 = (BDESC_BASE : ℤ))
    (hl52 : loc 52 = (RDESC_BASE : ℤ)) (hl53 : loc 53 = (PLAN_SCR : ℤ))
    (hT : srMaskRootTSteps x.n + srBuildRootReadsSteps x.n (x.n * x.n) +
      srBuildReadIdxSteps x.n (x.n * x.n) + srBuildPrimeCandsSteps M_p +
      srRootDemHistSteps x.n 1 L w (x.n * x.n) (T_hist xPars) +
      srOracleFreeRecoverySteps (Nat.log 4 (x.n * x.n * x.K + 1) + 1)
        (srRootPrimaryTallySteps (x.n * x.n) (2 ^ B) (F.tPlan x.n x.q x.K) (F.tBins x.n x.q x.K)
          (F.tDebits x.n x.q x.K))
        x.n L B (2 ^ M_p * 2 ^ M_p) M_p x.K (x.n * x.n) +
      srKnownToSubSolsSteps (x.n * x.n * x.K) + 600 ≤ T) :
    Ends lim (srRootPrimarySolveProg C_p F.kThreshNum F.P_plan P_hist F.iPlan F.iBins F.iDebits iHist ++ Rext)
      (dp + 2)
      (srTeTailStmt ((Program.behind F.P_plan P_hist).length + 8)
        ((Program.behind F.P_plan P_hist).length + 9) ((Program.behind F.P_plan P_hist).length + 10)
        ((Program.behind F.P_plan P_hist).length + 12) ((Program.behind F.P_plan P_hist).length + 16)
        ((Program.behind F.P_plan P_hist).length + 28) ((Program.behind F.P_plan P_hist).length + 29))
      ⟨loc, μ1⟩ T
      (fun σ => ∃ outList : List (SrSol x.n x.n x.n w),
        outList.Nodup ∧ (∀ s, s ∈ outList ↔ s ∈ srFilteredRootSols x w) ∧
        σ.loc 0 = (outList.length : ℤ) ∧ Seg σ.mem SOLS_OUT (outList.flatMap srSolWords) ∧
        (∀ a < fr, σ.mem a = μ1 a)) := by
  set P0 := Program.behind F.P_plan P_hist
  set b := P0.length
  set helpers : Program := [
    srLog2Body, srDivNatBody, srPow2ScalarBody, srPow2Body, srBinSearchBody,
    srTransposeEyBody, srDirectDictMaskedBody (b + 3) (b + 4),
    srRootDirectFallbackBody (b + 5) (b + 6), srMaskRootTBody,
    srBuildRootReadsBody, srBuildReadIdxBody, sieveBody,
    srBuildPrimeCandsBody (b + 11), srPackRootHistXBody, srPackRootHistYBody,
    srExtractRootHistFoldBody,
    srRootDemHistBody (b + 13) (b + 14) (iHist + F.P_plan.length) (b + 15),
    srSubAccFromRawBody, srAdaptBucketsBody,
    srRootPrimaryTallyBody F.iPlan F.iBins F.iDebits (b + 17) (b + 18),
    srPrimeParityHashBody, srBitSufArrBody, srBuildTryPoolBody (b + 20),
    srSubtractKnownBody, srOracleFreeCollBody, srGreedyBitSelectBody,
    srOracleFreeBitSelectBody (b + 21) (b + 22) (b + 19) (b + 23) (b + 24) (b + 25),
    srTwoMarkPeelBody,
    srOracleFreeRecoveryLoopBody (b + 26) (b + 19) (b + 23) (b + 27),
    srKnownToSubSolsBody,
    srRootPrimarySolveBody C_p F.kThreshNum (b + 0) (b + 1) (b + 2) (b + 7)
      (b + 8) (b + 9) (b + 10) (b + 12) (b + 16) (b + 28) (b + 29)
  ]
  set P := srRootPrimarySolveProg C_p F.kThreshNum F.P_plan P_hist F.iPlan F.iBins F.iDebits iHist ++ Rext
  have hP_as_P0 : P = P0 ++ (helpers ++ Rext) := by
    dsimp only [P, srRootPrimarySolveProg, P0, helpers, b]; rw [List.append_assoc]
  have hP_as_Plan : P = F.P_plan ++ (P_hist.map (Stmt.shift F.P_plan.length) ++ (helpers ++ Rext)) := by
    rw [hP_as_P0]; dsimp only [P0, Program.behind]; rw [List.append_assoc]
  have hP_get : ∀ idx (hidx : idx < 31), P[b + idx]? = helpers[idx]? := by
    intro idx hidx
    rw [hP_as_P0, List.getElem?_append_right (by srTe_om), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by dsimp only [helpers]; simpa using hidx)]
  have hpMaskT : P[b + 8]? = some srMaskRootTBody := hP_get 8 (by srTe_om)
  have hpBuildReads : P[b + 9]? = some srBuildRootReadsBody := hP_get 9 (by srTe_om)
  have hpBuildReadIdx : P[b + 10]? = some srBuildReadIdxBody := hP_get 10 (by srTe_om)
  have hpPrimeCands : P[b + 12]? = some (srBuildPrimeCandsBody (b + 11)) := hP_get 12 (by srTe_om)
  have hpDemHist : P[b + 16]? = some (srRootDemHistBody (b + 13) (b + 14) (iHist + F.P_plan.length) (b + 15)) :=
    hP_get 16 (by srTe_om)
  -- Word / space facts (proved in a small context: `hw_base` makes `omega` slow)
  have hpowM : 2 ^ M_p ≤ 2 ^ (2 * M_p) := Nat.pow_le_pow_right (by norm_num) (by clear * - ; omega)
  have hw1024 : (1024 : ℤ) ≤ lim.word := by clear * - hw_base; omega
  have hw1 : (1 : ℤ) ≤ lim.word := by clear * - hw_base; omega
  have hw2Q : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word := by rw [← hq]; clear * - hw_base; omega
  have hhist_w : ((x.n + 1 : ℕ) : ℤ) ≤ lim.word := by clear * - hw_base hnL; omega
  have hw_L : ((2 * 2 ^ L + 1 : ℕ) : ℤ) ≤ lim.word := by clear * - hw_base; omega
  have hw_M : ((2 ^ M_p : ℕ) : ℤ) ≤ lim.word := by clear * - hw_base hpowM; omega
  have hw_2M : ((2 * 2 ^ M_p : ℕ) : ℤ) ≤ lim.word := by clear * - hw_base hpowM; omega
  have hw_coll : ((4 * (x.n * x.n * x.K + 1) * (x.n * x.n * x.K + 1) : ℕ) : ℤ) ≤ lim.word := by
    clear * - hw_base; omega
  have hpow_le : 2 ^ M_p ≤ 2 ^ M_p * 2 ^ M_p := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hnn_le : x.n * x.n ≤ x.n * x.n * x.q := Nat.le_mul_of_pos_right _ (by rw [hq]; exact Nat.two_pow_pos _)
  -- Stage 1a: iMaskT
  have hEY_sp : x.ey + (x.n * x.n) ≤ fr := by have := hpre.belowEY; have := hpre.belowOut; srTe_om
  have hMask_m : Meets lim P (b + 8) (dp + 3) [(x.n : ℤ), T_TAB, x.ey, T_MASKED] μ1 (srMaskRootTSteps x.n)
      fun _ μ2 =>
        (∀ i j : Fin x.n, μ2 (T_MASKED + i.val * x.n + j.val) =
          if srRootEyMask x i j = true then (((rootInstOfListInst x w).T i j).val : ℤ) else -1) ∧
        (∀ a, a < T_MASKED ∨ T_MASKED + (x.n * x.n) ≤ a → μ2 a = μ1 a) := by
    refine Meets.of_body hpMaskT ?_
    exact (srMaskRootT_ends (inst := rootInstOfListInst x w) (eyMask := srRootEyMask x)
      (fun i j => by rw [← hT_eq]; exact csr.hT i j) (sr_eyMask_mem_eq hpre hpres1)
      (by srTe_om) (by srTe_om) (by srTe_om) (fun a ha1 ha2 => ⟨Or.inr (by srTe_om), Or.inr (by srTe_om)⟩)
      hsw hw1 (by rw [← hq]; srTe_om)).mono le_rfl fun _ h => h.2
  unfold srTeTailStmt
  obtain ⟨S34, hS34⟩ : ∃ v, v = srOracleFreeRecoverySteps (Nat.log 4 (x.n * x.n * x.K + 1) + 1)
      (srRootPrimaryTallySteps (x.n * x.n) (2 ^ B) (F.tPlan x.n x.q x.K) (F.tBins x.n x.q x.K)
        (F.tDebits x.n x.q x.K))
      x.n L B (2 ^ M_p * 2 ^ M_p) M_p x.K (x.n * x.n) + srKnownToSubSolsSteps (x.n * x.n * x.K) + 400 :=
    ⟨_, rfl⟩
  refine srTe_call (srBuildRootReadsSteps x.n (x.n * x.n) + srBuildReadIdxSteps x.n (x.n * x.n) + srBuildPrimeCandsSteps M_p + srRootDemHistSteps x.n 1 L w (x.n * x.n) (T_hist xPars) + S34 + 150) hMask_m ?_
    ⟨fun e he => by simp at he; rcases he with rfl | rfl | rfl | rfl <;> exact trivial,
     by simp [Expr.val, hl0, hl5, hl14, hl27]⟩
    (by srTe_om) (by (try simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost]); srTe_om)
  rintro r54a μ2 ⟨hTM2, hpres2⟩
  exact srTe_s1b_ends F hHistSol Rext lim dp x w fr μ μ1 hpre hq hnF hn1 hwin hpres1 csr hLR hparam3 hKpos hK_le hB_def hxPars hL2 hBL hnL h8K hPcard hT_eq hEo_eq hEi_eq hEd_eq hLo_eq hLv_eq ePO eTT eEO eEI eED eLO eLV eSO eSC e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39 e40 e41 e42 e43 e44 e45 e46 e47 e48 e49 e50 e51 e52 e53 hsw hw_base hdp hPS64 hHist_need hPlan_need loc hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl12 hl14 hl18 hl19 hl22 hl25 hl27 hl28 hl29 hl30 hl31 hl32 hl33 hl34 hl35 hl36 hl37 hl38 hl39 hl40 hl41 hl42 hl43 hl44 hl45 hl46 hl47 hl48 hl49 hl50 hl51 hl52 hl53 _ μ2
    (fun i hi => by rw [Function.update_of_ne (by clear * - hi; omega)])
    (fun a ha => hpres2 a (Or.inl ha)) hTM2 (le_of_eq (by rw [hS34]))

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows Root Primary Top-Level Driver `Ends` Proof (`ModSrRootPrimaryPlanTopEnds`)

Proves:
1. **`srRootPrimarySolve_spec`**: unconditional `SrRootSolverSpec` for `srRootPrimarySolveBody`
   inside `srRootPrimarySolveProg ++ Rext` for ALL `K` (`K = 0`, `K > K_thresh` fallback via
   `srRootDirectFallback_ends`, and fast path `1 ≤ K ≤ K_thresh` via `srMaskRootT_ends` →
   `srBuildRootReads_ends` → `R = 0` shortcut → `srBuildReadIdx_ends` → `srBuildPrimeCands_ends` →
   `srRootDemHist_ends` → `srRootPrimarySolve_stage34_ends`).
2.
-/


namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light Filter

/-- Shrink an `Ends` budget to an explicit `T0 ≤ T`. -/
theorem srTe_budget_split {lim : Limits} {P : Program} {d : ℕ} {s : Stmt} {σ : State} {T : ℕ}
    {Q : State → Prop} (T0 : ℕ) (hT : T0 ≤ T) (h : Ends lim P d s σ T0 Q) : Ends lim P d s σ T Q :=
  h.mono hT fun _ h => h

set_option maxHeartbeats 4000000 in
theorem srRootPrimarySolve_spec (F : SrRootPrimaryPlanCore)
    {C_p : ℕ} (hCp : 0 < C_p)
    (hPwin : ∀ L : ℕ, 2 ≤ L → ∃ M : ℕ, 2 ≤ M ∧ 2 ^ M ≤ C_p * L ^ 3 * (Nat.log 2 L + 2) ∧
      L ^ 3 ≤ (Nat.primesLE (2 ^ M - 1)).card)
    {P_hist : Program} {iHist : ℕ} {T_hist : List ℕ → ℕ} {need_hist : List ℕ → Need}
    (hHistSol : SolvesN incProdTask P_hist iHist T_hist need_hist)
    (Rext : Program) (lim : Limits) (dp : ℕ) (x : ListInst) (w fr : ℕ) (μ μ1 : ℕ → ℤ)
    (hpre : x.Pre μ fr) (hq : x.q = 2 ^ w)
    (hnN0 : max F.N0 (2 ^ 40) ≤ x.n)
    (hwin : F.win x.n x.q)
    (hok : (srFullListNeed (max F.N0 (2 ^ 40)) F.M
      (srRootPrimarySolveNeed C_p F.kThreshNum need_hist F.planNeed) [x.n, x.q, x.K]).Ok lim fr dp)
    (hpres1 : ∀ a < fr, μ1 a = μ a)
    (hcsr : ∃ csr : SrListCsr (rootInstOfListInst x w) μ1,
      csr.T_TAB = fr + 64 ∧
      csr.E_OFF = fr + 64 + x.n * x.n ∧
      csr.E_I = fr + 64 + x.n * x.n + x.n + 1 ∧
      csr.E_D = fr + 64 + x.n * x.n + x.n + 1 + x.n * x.n ∧
      csr.L_OFF = fr + 64 + x.n * x.n + x.n + 1 + x.n * x.n + x.n * x.n ∧
      csr.L_VAL = fr + 64 + x.n * x.n + x.n + 1 + x.n * x.n + x.n * x.n + x.n * x.n + 1 ∧
      (∀ p < csr.lOff (x.n * x.n),
        0 ≤ μ1 (csr.L_VAL + p) ∧ μ1 (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ)))
    (hparam : let pr := srComputeParams x.n x.q x.K F.M
      μ1 (fr + 0) = (pr.logN : ℤ) ∧
      μ1 (fr + 1) = (pr.logSubN : ℤ) ∧
      μ1 (fr + 2) = (pr.subN : ℤ) ∧
      μ1 (fr + 3) = (pr.nRounds : ℤ)) :
    let nn := x.n * x.n
    let PARAM_OUT := fr
    let T_TAB := PARAM_OUT + 64
    let E_OFF := T_TAB + nn
    let E_I := E_OFF + x.n + 1
    let E_D := E_I + nn
    let L_OFF := E_D + nn
    let L_VAL := L_OFF + nn + 1
    let POW2 := L_VAL + nn * x.q + 2 * x.q
    let SOLS_OUT := POW2 + (w + 1)
    let SCRATCH := SOLS_OUT + 5 * nn * x.K + 1
    SrRootSolverSpec lim
      (srRootPrimarySolveProg C_p F.kThreshNum F.P_plan P_hist F.iPlan F.iBins F.iDebits iHist ++ Rext)
      (dp + 1)
      ((Program.behind F.P_plan P_hist).length + 30)
      x w fr PARAM_OUT T_TAB E_OFF E_I E_D L_OFF L_VAL POW2 SOLS_OUT SCRATCH
      (srRootPrimarySolveSteps C_p F.kThreshNum T_hist F.tPlan F.tBins F.tDebits [x.n, x.q, x.K])
      μ1 := by
  intro nn PARAM_OUT T_TAB E_OFF E_I E_D L_OFF L_VAL POW2 SOLS_OUT SCRATCH
  have hnn_def : nn = x.n * x.n := rfl
  obtain ⟨csr, hT_eq, hEo_eq, hEi_eq, hEd_eq, hLo_eq, hLv_eq, hLR⟩ := hcsr
  set P0 := Program.behind F.P_plan P_hist
  set b := P0.length
  set helpers : Program := [
    srLog2Body, srDivNatBody, srPow2ScalarBody, srPow2Body, srBinSearchBody,
    srTransposeEyBody, srDirectDictMaskedBody (b + 3) (b + 4),
    srRootDirectFallbackBody (b + 5) (b + 6), srMaskRootTBody,
    srBuildRootReadsBody, srBuildReadIdxBody, sieveBody,
    srBuildPrimeCandsBody (b + 11), srPackRootHistXBody, srPackRootHistYBody,
    srExtractRootHistFoldBody,
    srRootDemHistBody (b + 13) (b + 14) (iHist + F.P_plan.length) (b + 15),
    srSubAccFromRawBody, srAdaptBucketsBody,
    srRootPrimaryTallyBody F.iPlan F.iBins F.iDebits (b + 17) (b + 18),
    srPrimeParityHashBody, srBitSufArrBody, srBuildTryPoolBody (b + 20),
    srSubtractKnownBody, srOracleFreeCollBody, srGreedyBitSelectBody,
    srOracleFreeBitSelectBody (b + 21) (b + 22) (b + 19) (b + 23) (b + 24) (b + 25),
    srTwoMarkPeelBody,
    srOracleFreeRecoveryLoopBody (b + 26) (b + 19) (b + 23) (b + 27),
    srKnownToSubSolsBody,
    srRootPrimarySolveBody C_p F.kThreshNum (b + 0) (b + 1) (b + 2) (b + 7)
      (b + 8) (b + 9) (b + 10) (b + 12) (b + 16) (b + 28) (b + 29)
  ]
  set P := srRootPrimarySolveProg C_p F.kThreshNum F.P_plan P_hist F.iPlan F.iBins F.iDebits iHist ++ Rext
  have hP_as_P0 : P = P0 ++ (helpers ++ Rext) := by
    dsimp only [P, srRootPrimarySolveProg, P0, helpers, b]; rw [List.append_assoc]
  have hP_as_Plan : P = F.P_plan ++ (P_hist.map (Stmt.shift F.P_plan.length) ++ (helpers ++ Rext)) := by
    rw [hP_as_P0]; dsimp only [P0, Program.behind]; rw [List.append_assoc]
  have hP_get : ∀ idx (hidx : idx < 31), P[b + idx]? = helpers[idx]? := by
    intro idx hidx
    rw [hP_as_P0, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by dsimp only [helpers]; simpa using hidx)]
  have hpLog2 : P[b + 0]? = some srLog2Body := hP_get 0 (by omega)
  have hpDiv : P[b + 1]? = some srDivNatBody := hP_get 1 (by omega)
  have hpPow2S : P[b + 2]? = some srPow2ScalarBody := hP_get 2 (by omega)
  have hpFall : P[b + 7]? = some (srRootDirectFallbackBody (b + 5) (b + 6)) := hP_get 7 (by omega)
  have hpMaskT : P[b + 8]? = some srMaskRootTBody := hP_get 8 (by omega)
  have hpBuildReads : P[b + 9]? = some srBuildRootReadsBody := hP_get 9 (by omega)
  have hpBuildReadIdx : P[b + 10]? = some srBuildReadIdxBody := hP_get 10 (by omega)
  have hpPrimeCands : P[b + 12]? = some (srBuildPrimeCandsBody (b + 11)) := hP_get 12 (by omega)
  have hpDemHist : P[b + 16]? = some (srRootDemHistBody (b + 13) (b + 14) (iHist + F.P_plan.length) (b + 15)) :=
    hP_get 16 (by omega)
  have hpSolve : P[b + 30]? = some (srRootPrimarySolveBody C_p F.kThreshNum (b + 0) (b + 1) (b + 2)
      (b + 7) (b + 8) (b + 9) (b + 10) (b + 12) (b + 16) (b + 28) (b + 29)) := hP_get 30 (by omega)
  -- Unpack resource bounds from `hok`
  set sN := srRootPrimarySolveNeed C_p F.kThreshNum need_hist F.planNeed [x.n, x.q, x.K]
  have hn40 : 2 ^ 40 ≤ x.n := le_trans (le_max_right _ _) hnN0
  have hnF : F.N0 ≤ x.n := le_trans (le_max_left _ _) hnN0
  have hn16 : 16 ≤ x.n := le_trans F.hN0 hnF
  have hn1 : 1 ≤ x.n := by omega
  have hw_lt_q : w + 1 ≤ x.q := by rw [hq]; exact Nat.succ_le_of_lt Nat.lt_two_pow_self
  have hlogq : Nat.log2 x.q = w := by rw [hq]; exact sr_log2_two_pow w
  have hSCR_le : SCRATCH ≤ fr + srRootPipelineBaseCells x.n x.q x.K := by
    dsimp only [SCRATCH, SOLS_OUT, POW2, L_VAL, L_OFF, E_D, E_I, E_OFF, T_TAB, PARAM_OUT, nn,
      srRootPipelineBaseCells]
    have h4 : 4 * x.n * x.n = x.n * x.n + x.n * x.n + x.n * x.n + x.n * x.n := by ring
    have h5 : 5 * x.n * x.n * x.K = 5 * (x.n * x.n) * x.K := by ring
    omega
  have hok_cells : SCRATCH + sN.cells ≤ lim.space := by
    have h1 := hok.cells
    unfold srFullListNeed at h1
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h1
    dsimp only [sN] at ⊢; omega
  have hok_word : (sN.word : ℤ) ≤ lim.word := by
    have h1 := hok.word
    unfold srFullListNeed at h1
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h1
    dsimp only [sN] at ⊢; omega
  have hok_depth : dp + 2 + sN.depth ≤ lim.depth := by
    have h1 := hok.depth
    unfold srFullListNeed at h1
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h1
    dsimp only [sN] at ⊢; omega
  have hok_depth10 : dp + 10 ≤ lim.depth ∧ dp + 6 + sN.depth ≤ lim.depth := by
    have h1 := hok.depth
    unfold srFullListNeed at h1
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h1
    dsimp only [sN] at ⊢; omega
  have hsw : (lim.space : ℤ) ≤ lim.word := hok.space
  have hbase_word :
      ((100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * (Nat.log2 x.n + 2) + F.kThreshNum * (Nat.log2 x.n + 2) +
       4 * (x.n * x.n * x.K + 1) * (x.n * x.n * x.K + 1) + 4 * x.n * x.n * (2 ^ (Nat.log2 (8 * x.K) + 1) + 1) +
       4 * 2 ^ (2 * srPrimeExpOf C_p (Nat.log2 x.n + 1)) + 4 * 2 ^ (Nat.log2 x.n + 1) +
       4 * x.q + C_p * (Nat.log2 x.n + 1) ^ 3 * (Nat.log2 (Nat.log2 x.n + 1) + 2) + 1024 : ℕ) : ℤ) ≤ lim.word := by
    have h1 : 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * (Nat.log2 x.n + 2) + F.kThreshNum * (Nat.log2 x.n + 2) +
       4 * (x.n * x.n * x.K + 1) * (x.n * x.n * x.K + 1) + 4 * x.n * x.n * (2 ^ (Nat.log2 (8 * x.K) + 1) + 1) +
       4 * 2 ^ (2 * srPrimeExpOf C_p (Nat.log2 x.n + 1)) + 4 * 2 ^ (Nat.log2 x.n + 1) +
       4 * x.q + C_p * (Nat.log2 x.n + 1) ^ 3 * (Nat.log2 (Nat.log2 x.n + 1) + 2) + 1024 ≤ sN.word := by
      dsimp only [sN, srRootPrimarySolveNeed]
      simp only [List.getD_cons_zero, List.getD_cons_succ]; exact le_max_right _ _
    exact le_trans (by exact_mod_cast h1) hok_word
  have hw1024 : (1024 : ℤ) ≤ lim.word := by omega
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  have hw5 : (5 : ℤ) ≤ lim.word := by omega
  have hw2Q : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word := by rw [← hq]; omega
  -- Enter `SrRootSolverSpec` via `Meets.of_body hpSolve`
  unfold SrRootSolverSpec
  refine Meets.of_body hpSolve ?_
  set initL : List ℤ :=
    [(x.n : ℤ), x.q, x.K, ((w + 1 : ℕ) : ℤ), PARAM_OUT, T_TAB, E_OFF, E_I, E_D,
     L_OFF, L_VAL, POW2, SOLS_OUT, SCRATCH, x.ey]
  set loc0 := frame initL
  unfold srRootPrimarySolveBody srRootPrimarySolveSteps
  simp only [List.getD_cons_zero, List.getD_cons_succ, hlogq]
  -- Branch 1: K = 0
  refine Ends.iteLast (fun hK0_c => ?_) (fun hK0_c => ?_)
    (by exact ⟨trivial, by simp [Expr.Safe]; omega⟩)
    (by split_ifs <;> simp only [Cond.cost, Expr.cost] <;> omega)
  · have hK0 : x.K = 0 := by
      have h' : (x.K : ℤ) = 0 := hK0_c
      omega
    simp only [hK0, ↓reduceIte]
    refine sr_set (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by simp only [Cond.cost, Expr.cost]; omega)
    refine ⟨[], List.nodup_nil, fun s => ?_, by simp, by simp [Seg], fun _ _ => rfl⟩
    rw [srRootZeroK_sols_empty hpre hq hK0]; simp
  · have hKpos : 1 ≤ x.K := by
      have h' : (x.K : ℤ) ≠ 0 := hK0_c
      omega
    have hKne0 : x.K ≠ 0 := by omega
    simp only [hKne0, ↓reduceIte]
    have hlogN_mem : μ1 PARAM_OUT = (Nat.log2 x.n : ℤ) := by
      have h := hparam.1; simpa [PARAM_OUT, srComputeParams] using h
    refine sr_setThen (Nat.log2 x.n : ℤ) ?_
      (sr_gv_load (sr_gv_var (by simp [loc0, initL, frame] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))) (by omega) hlogN_mem)
      (by split_ifs <;> simp only [Expr.cost, Cond.cost] <;> omega)
    set loc1 := Function.update loc0 15 (Nat.log2 x.n : ℤ)
    have hdiv_arg : SrGives lim ⟨loc1, μ1⟩ (v 15 *' k F.kThreshNum) ((Nat.log2 x.n * F.kThreshNum : ℕ) : ℤ) :=
      sr_gv_mulN (sr_gv_var (by simp [loc1] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))) (sr_gv_const (c := F.kThreshNum) (by
        have : F.kThreshNum * 1 ≤ F.kThreshNum * (Nat.log2 x.n + 2) := Nat.mul_le_mul_left _ (by omega); omega))
        (by have : Nat.log2 x.n * F.kThreshNum ≤ F.kThreshNum * (Nat.log2 x.n + 2) := by
              rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
            omega)
    have hdiv_m : Meets lim P (b + 1) (dp + 3)
        [((Nat.log2 x.n * F.kThreshNum : ℕ) : ℤ), (100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℤ)] μ1
        (srDivNatSteps (Nat.log2 x.n * F.kThreshNum) 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
        fun r μ' => r = (((Nat.log2 x.n * F.kThreshNum) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℕ) : ℤ) ∧ μ' = μ1 := by
      exact srTe_div_meets hpDiv (a := Nat.log2 x.n * F.kThreshNum) (b := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (by norm_num)
        (by have : Nat.log2 x.n * F.kThreshNum ≤ F.kThreshNum * (Nat.log2 x.n + 2) := by
              rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
            have : 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * 1 ≤ 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * (Nat.log2 x.n + 2) := Nat.mul_le_mul_left _ (by omega)
            push_cast; omega)
    refine Ends.callThen hdiv_m ?_
      ⟨fun e he => by simp at he; rcases he with rfl | rfl; exact hdiv_arg.1
                      exact by simp [Expr.Safe]; have : 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * 1 ≤ 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * (Nat.log2 x.n + 2) := Nat.mul_le_mul_left _ (by omega); omega,
       by rw [List.map_cons, List.map_cons, List.map_nil, hdiv_arg.2]; rfl⟩
      (by omega) (by split_ifs <;> simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost] <;> omega)
    rintro r16 μ1' ⟨hr16, hμeq⟩; subst μ1'
    set loc2 := Function.update loc1 16 r16
    set kExp := (Nat.log2 x.n * F.kThreshNum) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    have hkExp_le : kExp ≤ Nat.log2 x.n := Nat.div_le_of_le_mul (by
      have hfk : F.kThreshNum ≤ 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := le_trans F.hkThresh_hi.le (by norm_num)
      calc Nat.log2 x.n * F.kThreshNum ≤ Nat.log2 x.n * 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := Nat.mul_le_mul_left _ hfk
        _ = 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * Nat.log2 x.n := by ring)
    have h2kExp_w : ((2 ^ (kExp + 1) : ℕ) : ℤ) ≤ lim.word := by
      have : 2 ^ (kExp + 1) ≤ 2 ^ (Nat.log2 x.n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega); omega
    refine Ends.callThen (id (srTe_pow2_meets hpPow2S (e := kExp) h2kExp_w)) ?_
      ⟨fun e he => by simp at he; subst he; exact trivial, by simp [Expr.val, loc2, hr16]⟩
      (by omega) (by split_ifs <;> simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost] <;> omega)
    rintro r17 μ1'' ⟨hr17, hμeq⟩; subst μ1''
    set loc3 := Function.update loc2 17 r17
    have hl3_17 : loc3 17 = ((2 ^ kExp : ℕ) : ℤ) := by simp [loc3, hr17]
    have hl3_2 : loc3 2 = (x.K : ℤ) := by simp [loc3, loc2, loc1, loc0, initL, frame]
    -- Branch 2: K_thresh < K vs K ≤ K_thresh
    refine Ends.iteLast (fun hlt_c => ?_) (fun hlt_c => ?_) ⟨trivial, trivial⟩
      (by split_ifs <;> simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost] <;> omega)
    · -- Fallback branch: K_thresh < x.K
      have hK_gt : srRootKThresh F.kThreshNum x.n < x.K := by
        have h' : loc3 17 < loc3 2 := hlt_c
        rw [hl3_17, hl3_2] at h'
        show 2 ^ kExp < x.K; exact_mod_cast h'
      simp only [hK_gt, ↓reduceIte]
      have hFall_m : Meets lim P (b + 7) (dp + 3) initL μ1 (srRootDirectFallbackSteps x.n w)
          fun res μ' => ∃ outList : List (SrSol x.n x.n x.n w),
            outList.Nodup ∧ (∀ s, s ∈ outList ↔ s ∈ srFilteredRootSols x w) ∧
            res = (outList.length : ℤ) ∧ Seg μ' SOLS_OUT (outList.flatMap srSolWords) ∧
            (∀ a < fr, μ' a = μ1 a) := by
        refine Meets.of_body hpFall ?_
        have hsp_Sc : SCRATCH + x.n * x.n ≤ lim.space := by
          have : x.n * x.n ≤ sN.cells := by
            dsimp only [sN, srRootPrimarySolveNeed]; simp only [List.getD_cons_zero, List.getD_cons_succ]; exact le_max_left _ _
          omega
        have hlk1 : x.n * x.n * x.q = nn * x.q := rfl
        have hlk2 : 5 * (x.n * x.n) * x.K = 5 * nn * x.K := rfl
        exact srRootDirectFallback_ends (hP_get 3 (by omega)) (hP_get 4 (by omega))
          (hP_get 5 (by omega)) (hP_get 6 (by omega)) hpre hq hpres1 csr
          hT_eq hEo_eq hEi_eq hEd_eq hLo_eq hLv_eq
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) hsp_Sc (by dsimp only [sN, srRootPrimarySolveNeed] at hok_depth; omega)
          hsw hw5 hw2Q
      refine Ends.callLast hFall_m (fun _ _ h => h)
        ⟨fun e he => by simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact trivial,
         by simp [Expr.val, loc3, loc2, loc1, loc0, initL, frame]⟩
        (by omega) (by (try simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost]); omega)
    · -- Fast path: 1 ≤ x.K ≤ srRootKThresh F.kThreshNum x.n
      have hK_le : x.K ≤ srRootKThresh F.kThreshNum x.n := by
        have h' : ¬ (loc3 17 < loc3 2) := hlt_c
        rw [hl3_17, hl3_2] at h'
        show x.K ≤ 2 ^ kExp; exact_mod_cast not_lt.mp h'
      have hnot_gt : ¬ (srRootKThresh F.kThreshNum x.n < x.K) := by omega
      simp only [hnot_gt, ↓reduceIte]
      set L := Nat.log2 x.n + 1
      set B := Nat.log2 (8 * x.K) + 1
      set twoB := 2 ^ B
      set logL := Nat.log2 L
      set M_p := srPrimeExpOf C_p L
      set powMp := 2 ^ M_p
      set pow2Mp := powMp * powMp
      set nPow := 2 ^ L
      have hL2 : 2 ≤ L := by
        have h1 : Nat.log2 (2 ^ 40) ≤ Nat.log2 x.n := by
          rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right hn40
        rw [sr_log2_two_pow] at h1; dsimp only [L]; omega
      have hBL : B ≤ L := srRoot_B_le_L hn40 F.hkThresh_hi hK_le
      have hnL : x.n ≤ nPow := (Nat.lt_log2_self (n := x.n)).le
      have h8K : 8 * x.K ≤ twoB := (Nat.lt_log2_self (n := 8 * x.K)).le
      have hMp_spec := srPrimeExpOf_spec hCp hL2 (hPwin L hL2)
      -- Monotonic arena pointers
      set T_MASKED := SCRATCH
      set READ_BLK := T_MASKED + nn
      set READ_I := READ_BLK + nn
      set READ_D := READ_I + nn
      set READ_IDX := READ_D + nn
      set CANDS := READ_IDX + nn
      set SIEVE_SCR := CANDS + 2 * pow2Mp
      set PHI := SIEVE_SCR + 2 * powMp
      set X_OUT := PHI + 1
      set Y_OUT := X_OUT + nPow * nPow * x.q
      set Z_OUT := Y_OUT + nPow * nPow * x.q
      set H_FULL := Z_OUT + nPow * nPow * (2 * x.q - 1)
      set TALLY_CTX := H_FULL + nn * x.q
      set KNOWN := TALLY_CTX + 32
      set POOL_OUT := KNOWN + 2 * (nn * x.K + nn * twoB)
      set CHOSEN := POOL_OUT + x.n
      set COLL_ARR := CHOSEN + 2 * B
      set AUX := COLL_ARR + pow2Mp
      set COLL_OUT := AUX + (2 * L + M_p + 3 * x.n)
      set BUCKETS := COLL_OUT + 1
      set RAW_OUT := BUCKETS + 3 * nn * twoB
      set ACC_CNT := RAW_OUT + 2 * nn * twoB
      set ACC_SUM := ACC_CNT + nn * twoB
      set NPIECES_CELL := ACC_SUM + nn * twoB
      set BDESC_BASE := NPIECES_CELL + 1
      set RDESC_BASE := BDESC_BASE + 56 * nn
      set PLAN_SCR := RDESC_BASE + 96 * nn
      have hPLAN_SCR_eq : PLAN_SCR + 64 = SCRATCH + srRootPrimaryTopBaseCells C_p x.n x.q x.K := by
        dsimp only [PLAN_SCR, RDESC_BASE, BDESC_BASE, NPIECES_CELL, ACC_SUM, ACC_CNT, RAW_OUT,
          BUCKETS, COLL_OUT, AUX, COLL_ARR, CHOSEN, POOL_OUT, KNOWN, TALLY_CTX, H_FULL, Z_OUT,
          Y_OUT, X_OUT, PHI, SIEVE_SCR, CANDS, READ_IDX, READ_D, READ_I, READ_BLK, T_MASKED,
          srRootPrimaryTopBaseCells, nn, nPow, pow2Mp, powMp, M_p, twoB, B, L]; ring
      set xPars :=
        [(incMixDims [IncFactor.dense 1 1 1 1] 1).BC, (incMixDims [IncFactor.dense 1 1 1 1] 1).AB,
         (incMixDims [IncFactor.dense 1 1 1 1] 1).AC, (incMixDims [IncFactor.dense 1 1 1 1] 1).ACU,
         (incMixDims [IncFactor.dense 1 1 1 1] 1).ABU, (incMixDims [IncFactor.dense 1 1 1 1] 1).CU,
         L, x.q, x.n, incSize (incMixDims [IncFactor.dense 1 1 1 1] 1) L x.q] ++
        incUsPars (incMixUs [IncFactor.dense 1 1 1 1] 1)
      have hbase_cells : srRootPrimaryTopBaseCells C_p x.n x.q x.K +
          max (need_hist xPars).cells (F.planNeed [x.n, x.q, x.K]).cells ≤ sN.cells := by
        dsimp only [sN, srRootPrimarySolveNeed, xPars]
        simp only [List.getD_cons_zero, List.getD_cons_succ]; exact le_max_right _ _
      have hPLAN_sp : PLAN_SCR + 64 ≤ lim.space := by omega
      have hHF_le : H_FULL ≤ PLAN_SCR := by
        dsimp only [PLAN_SCR, RDESC_BASE, BDESC_BASE, NPIECES_CELL, ACC_SUM, ACC_CNT, RAW_OUT,
          BUCKETS, COLL_OUT, AUX, COLL_ARR, CHOSEN, POOL_OUT, KNOWN, TALLY_CTX]
        clear * -; omega
      have hHist_need : (need_hist xPars).Ok lim H_FULL (dp + 4) := by
        refine ⟨?_, ?_, hsw, ?_⟩
        · have h1 : (need_hist xPars).word ≤ sN.word := by
            dsimp only [sN, srRootPrimarySolveNeed, xPars]
            simp only [List.getD_cons_zero, List.getD_cons_succ]; exact le_trans (le_max_left _ _) (le_max_left _ _)
          exact le_trans (by exact_mod_cast h1) hok_word
        · have h2 : (need_hist xPars).cells ≤ max (need_hist xPars).cells (F.planNeed [x.n, x.q, x.K]).cells := le_max_left _ _
          clear_value H_FULL PLAN_SCR SCRATCH sN
          clear * - h2 hHF_le hPLAN_SCR_eq hok_cells hbase_cells; omega
        · have h2 : (need_hist xPars).depth + 20 ≤ sN.depth :=
            Nat.add_le_add_right (le_max_left (need_hist xPars).depth (F.planNeed [x.n, x.q, x.K]).depth) 20
          clear_value sN; clear * - h2 hok_depth; omega
      have hPlan_need : (F.planNeed [x.n, x.q, x.K]).Ok lim PLAN_SCR (dp + 10) := by
        refine ⟨?_, ?_, hsw, ?_⟩
        · have h1 : (F.planNeed [x.n, x.q, x.K]).word ≤ sN.word := by
            dsimp only [sN, srRootPrimarySolveNeed]
            simp only [List.getD_cons_zero, List.getD_cons_succ]; exact le_trans (le_max_right _ _) (le_max_left _ _)
          exact le_trans (by exact_mod_cast h1) hok_word
        · have h2 : (F.planNeed [x.n, x.q, x.K]).cells ≤ max (need_hist xPars).cells (F.planNeed [x.n, x.q, x.K]).cells := le_max_right _ _
          clear_value PLAN_SCR SCRATCH sN
          clear * - h2 hPLAN_SCR_eq hok_cells hbase_cells; omega
        · have h2 : (F.planNeed [x.n, x.q, x.K]).depth + 20 ≤ sN.depth :=
            Nat.add_le_add_right (le_max_right (need_hist xPars).depth (F.planNeed [x.n, x.q, x.K]).depth) 20
          clear_value sN; clear * - h2 hok_depth; omega
      have hdp22 : dp + 22 ≤ lim.depth := by
        have h2 : (need_hist xPars).depth + 20 ≤ sN.depth :=
          Nat.add_le_add_right (le_max_left (need_hist xPars).depth (F.planNeed [x.n, x.q, x.K]).depth) 20
        clear_value sN; clear * - h2 hok_depth; omega
      have hpow2Mp_eq : pow2Mp = 2 ^ (2 * M_p) := by dsimp only [pow2Mp, powMp]; rw [← pow_add, two_mul]
      have h2B_w : ((2 ^ (B + 1) : ℕ) : ℤ) ≤ lim.word := by
        have : 2 ^ (B + 1) = 2 * twoB := by rw [pow_succ, mul_comm]
        have : 2 * twoB ≤ 4 * x.n * x.n * (twoB + 1) := srTe_tw hn1
        omega
      have h2L_w : ((2 ^ (L + 1) : ℕ) : ℤ) ≤ lim.word := by
        have : 2 ^ (L + 1) = 2 * nPow := by rw [pow_succ, mul_comm]
        omega
      have h2Mp_w : ((2 ^ (M_p + 1) : ℕ) : ℤ) ≤ lim.word := by
        have : 2 ^ (M_p + 1) = 2 * powMp := by rw [pow_succ, mul_comm]
        have : powMp ≤ pow2Mp := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _); omega
      -- Compute v 18..v 26
      refine sr_setThen (L : ℤ) ?_
        (sr_gv_addN (sr_gv_var (by simp [loc3, loc2, loc1] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))) (sr_gv_const (c := 1) hw1)
          (by have : L ≤ nPow := Nat.le_of_lt Nat.lt_two_pow_self; omega))
        (by (try simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost]); omega)
      set loc4 := Function.update loc3 18 (L : ℤ)
      have h8K_gv : SrGives lim ⟨loc4, μ1⟩ (k 8 *' v 2) ((8 * x.K : ℕ) : ℤ) :=
        sr_gv_mulN (sr_gv_const (c := 8) (by omega)) (sr_gv_var (by simp [loc4, loc3, loc2, loc1, loc0, initL, frame] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul])))
          (by have := srTe_tw (t := twoB) hn1; omega)
      refine Ends.callThen (id (srTe_log2_meets hpLog2 (n := 8 * x.K) (by omega)
          (by have := srTe_tw (t := twoB) hn1; omega))) ?_
        ⟨fun e he => by simp at he; subst he; exact h8K_gv.1, by rw [List.map_cons, List.map_nil, h8K_gv.2]⟩
        (by omega) (by (try simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost]); omega)
      rintro r19a μ1a ⟨hr19a, hμeq⟩; subst μ1a
      set loc5a := Function.update loc4 19 r19a
      refine sr_setThen (B : ℤ) ?_
        (sr_gv_addN (sr_gv_var (by simp [loc5a, hr19a] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))) (sr_gv_const (c := 1) hw1)
          (by have : B ≤ twoB := Nat.le_of_lt Nat.lt_two_pow_self
              have := srTe_tw (t := twoB) hn1; omega))
        (by (try simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost]); omega)
      set loc5 := Function.update loc5a 19 (B : ℤ)
      refine Ends.callThen (id (srTe_pow2_meets hpPow2S (e := B) h2B_w)) ?_
        ⟨fun e he => by simp at he; subst he; exact trivial, by simp [Expr.val, loc5]⟩
        (by omega) (by (try simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost]); omega)
      rintro r20 μ1b ⟨hr20, hμeq⟩; subst μ1b
      set loc6 := Function.update loc5 20 r20
      refine Ends.callThen (id (srTe_log2_meets hpLog2 (n := L) (by omega)
          (by have := Nat.lt_two_pow_self (n := L); omega))) ?_
        ⟨fun e he => by simp at he; subst he; exact trivial, by simp [Expr.val, loc6, loc5, loc5a, loc4]⟩
        (by omega) (by (try simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost]); omega)
      rintro r21 μ1c ⟨hr21, hμeq⟩; subst μ1c
      set loc7 := Function.update loc6 21 r21
      set Xprime := C_p * L ^ 3 * (logL + 2)
      have hXdef : Xprime = C_p * L ^ 3 * (logL + 2) := rfl
      have hMp_def : M_p = Nat.log2 Xprime + 1 := rfl
      have hX1 := srTe_X1 (g := logL) hCp (L := L) (by omega)
      have hX2 := srTe_X2 (g := logL) hCp (L := L) (by omega)
      have hX4 := srTe_X4 (g := logL) hCp (L := L) (by omega)
      have hXprime_pos : 1 ≤ Xprime := Nat.mul_pos (Nat.mul_pos hCp (Nat.one_le_pow 3 L (by omega))) (by omega)
      have hXprime_w : ((2 * Xprime + 2 : ℕ) : ℤ) ≤ lim.word := by
        have : Xprime < powMp := Nat.lt_log2_self
        have : powMp ≤ pow2Mp := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _); omega
      have hXp_gv : SrGives lim ⟨loc7, μ1⟩ (k C_p *' v 18 *' v 18 *' v 18 *' (v 21 +' k 2)) (Xprime : ℤ) := by
        have hCp_le : C_p ≤ Xprime := by
          have : 1 ≤ L ^ 3 * (logL + 2) := Nat.mul_pos (Nat.one_le_pow 3 L (by omega)) (by omega)
          calc C_p = C_p * 1 := (mul_one _).symm
            _ ≤ C_p * (L ^ 3 * (logL + 2)) := Nat.mul_le_mul_left _ this
            _ = Xprime := by dsimp only [Xprime]; ring
        have h1 : SrGives lim ⟨loc7, μ1⟩ (k C_p *' v 18) ((C_p * L : ℕ) : ℤ) :=
          sr_gv_mulN (sr_gv_const (c := C_p) (by omega)) (sr_gv_var (by simp [loc7, loc6, loc5, loc5a, loc4] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul])))
            (by omega)
        have h2 : SrGives lim ⟨loc7, μ1⟩ (k C_p *' v 18 *' v 18) ((C_p * L * L : ℕ) : ℤ) :=
          sr_gv_mulN h1 (sr_gv_var (by simp [loc7, loc6, loc5, loc5a, loc4] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul])))
            (by omega)
        have h3 : SrGives lim ⟨loc7, μ1⟩ (k C_p *' v 18 *' v 18 *' v 18) ((C_p * L * L * L : ℕ) : ℤ) :=
          sr_gv_mulN h2 (sr_gv_var (by simp [loc7, loc6, loc5, loc5a, loc4] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul])))
            (by have : C_p * L * L * L = C_p * L ^ 3 := by ring
                have : C_p * L ^ 3 ≤ Xprime := Nat.le_mul_of_pos_right _ (by omega); omega)
        have h4 : SrGives lim ⟨loc7, μ1⟩ (v 21 +' k 2) ((logL + 2 : ℕ) : ℤ) :=
          sr_gv_addN (sr_gv_var (by simp [loc7, hr21, logL] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))) (sr_gv_const (c := 2) (by omega))
            (by omega)
        have h5 := sr_gv_mulN h3 h4 (by
          have : C_p * L * L * L * (logL + 2) = Xprime := (by rw [hXdef]; ring)
          omega)
        simpa [show C_p * L * L * L * (logL + 2) = Xprime by rw [hXdef]; ring] using h5
      refine Ends.callThen (id (srTe_log2_meets hpLog2 (n := Xprime) hXprime_pos hXprime_w)) ?_
        ⟨fun e he => by simp at he; subst he; exact hXp_gv.1, by rw [List.map_cons, List.map_nil, hXp_gv.2]⟩
        (by omega) (by (try simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost]); omega)
      rintro r22a μ1d ⟨hr22a, hμeq⟩; subst μ1d
      set loc8a := Function.update loc7 22 r22a
      refine sr_setThen (M_p : ℤ) ?_
        (sr_gv_addN (a := Nat.log2 Xprime) (b := 1) (sr_gv_var (by simp [loc8a, hr22a] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))) (sr_gv_const (c := 1) hw1)
          (by have : M_p ≤ powMp := Nat.le_of_lt Nat.lt_two_pow_self
              have : powMp ≤ pow2Mp := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _); omega))
        (by (try simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost]); omega)
      set loc8 := Function.update loc8a 22 (M_p : ℤ)
      refine Ends.callThen (id (srTe_pow2_meets hpPow2S (e := M_p) h2Mp_w)) ?_
        ⟨fun e he => by simp at he; subst he; exact trivial, by simp [Expr.val, loc8]⟩
        (by omega) (by (try simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost]); omega)
      rintro r23 μ1e ⟨hr23, hμeq⟩; subst μ1e
      set loc9 := Function.update loc8 23 r23
      refine sr_setThen (pow2Mp : ℤ) ?_
        (sr_gv_mulN (a := powMp) (b := powMp) (sr_gv_var (by simp [loc9, hr23, powMp] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))) (sr_gv_var (by simp [loc9, hr23, powMp] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))) (by omega))
        (by (try simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost]); omega)
      set loc10 := Function.update loc9 24 (pow2Mp : ℤ)
      refine Ends.callThen (id (srTe_pow2_meets hpPow2S (e := L) h2L_w)) ?_
        ⟨fun e he => by simp at he; subst he; exact trivial,
         by simp [Expr.val, loc10, loc9, loc8, loc8a, loc7, loc6, loc5, loc5a, loc4]⟩
        (by omega) (by (try simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost]); omega)
      rintro r25 μ1f ⟨hr25, hμeq⟩; subst μ1f
      set loc11 := Function.update loc10 25 r25
      refine sr_setThen (nn : ℤ) ?_
        (sr_gv_mulN (sr_gv_var (by simp [loc11, loc10, loc9, loc8, loc8a, loc7, loc6, loc5, loc5a, loc4, loc3, loc2, loc1, loc0, initL, frame] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul])))
          (sr_gv_var (by simp [loc11, loc10, loc9, loc8, loc8a, loc7, loc6, loc5, loc5a, loc4, loc3, loc2, loc1, loc0, initL, frame] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))) (by omega))
        (by (try simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost]); omega)
      set loc12 := Function.update loc11 26 (nn : ℤ)
      -- Resources for the tail
      have hw_base : ((4 * (x.n * x.n * x.K + 1) * (x.n * x.n * x.K + 1) + 4 * 2 ^ (2 * M_p) + 4 * 2 ^ L +
          4 * x.q + 1024 : ℕ) : ℤ) ≤ lim.word := by
        have h := hbase_word
        have h2 : 4 * (x.n * x.n * x.K + 1) * (x.n * x.n * x.K + 1) + 4 * 2 ^ (2 * M_p) + 4 * 2 ^ L +
            4 * x.q + 1024 ≤ 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * (Nat.log2 x.n + 2) + F.kThreshNum * (Nat.log2 x.n + 2) +
            4 * (x.n * x.n * x.K + 1) * (x.n * x.n * x.K + 1) + 4 * x.n * x.n * (2 ^ (Nat.log2 (8 * x.K) + 1) + 1) +
            4 * 2 ^ (2 * srPrimeExpOf C_p (Nat.log2 x.n + 1)) + 4 * 2 ^ (Nat.log2 x.n + 1) +
            4 * x.q + C_p * (Nat.log2 x.n + 1) ^ 3 * (Nat.log2 (Nat.log2 x.n + 1) + 2) + 1024 := by
          dsimp only [M_p, L]; omega
        exact le_trans (by exact_mod_cast h2) h
      have hparam3 : μ1 (fr + 3) = ((Nat.log 4 (x.n * x.n * x.K + 1) + 1 : ℕ) : ℤ) := by
        have h := hparam.2.2.2; simpa [srComputeParams] using h
      have hq1 : 1 ≤ x.q := by rw [hq]; exact Nat.one_le_two_pow
      have hA0 : loc12 0 = (x.n : ℤ) := by first | rfl | (simp [loc12, loc11, loc10, loc9, loc8, loc8a, loc7, loc6, loc5, loc5a, loc4, loc3, loc2, loc1, loc0, initL, frame, hr20, hr23, hr25] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))
      have hA1 : loc12 1 = (x.q : ℤ) := by first | rfl | (simp [loc12, loc11, loc10, loc9, loc8, loc8a, loc7, loc6, loc5, loc5a, loc4, loc3, loc2, loc1, loc0, initL, frame, hr20, hr23, hr25] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))
      have hA2 : loc12 2 = (x.K : ℤ) := by first | rfl | (simp [loc12, loc11, loc10, loc9, loc8, loc8a, loc7, loc6, loc5, loc5a, loc4, loc3, loc2, loc1, loc0, initL, frame, hr20, hr23, hr25] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))
      have hA3 : loc12 3 = ((w + 1 : ℕ) : ℤ) := by first | rfl | (simp [loc12, loc11, loc10, loc9, loc8, loc8a, loc7, loc6, loc5, loc5a, loc4, loc3, loc2, loc1, loc0, initL, frame, hr20, hr23, hr25] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))
      have hA4 : loc12 4 = (PARAM_OUT : ℤ) := by first | rfl | (simp [loc12, loc11, loc10, loc9, loc8, loc8a, loc7, loc6, loc5, loc5a, loc4, loc3, loc2, loc1, loc0, initL, frame, hr20, hr23, hr25] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))
      have hA5 : loc12 5 = (T_TAB : ℤ) := by first | rfl | (simp [loc12, loc11, loc10, loc9, loc8, loc8a, loc7, loc6, loc5, loc5a, loc4, loc3, loc2, loc1, loc0, initL, frame, hr20, hr23, hr25] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))
      have hA6 : loc12 6 = (E_OFF : ℤ) := by first | rfl | (simp [loc12, loc11, loc10, loc9, loc8, loc8a, loc7, loc6, loc5, loc5a, loc4, loc3, loc2, loc1, loc0, initL, frame, hr20, hr23, hr25] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))
      have hA7 : loc12 7 = (E_I : ℤ) := by first | rfl | (simp [loc12, loc11, loc10, loc9, loc8, loc8a, loc7, loc6, loc5, loc5a, loc4, loc3, loc2, loc1, loc0, initL, frame, hr20, hr23, hr25] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))
      have hA8 : loc12 8 = (E_D : ℤ) := by first | rfl | (simp [loc12, loc11, loc10, loc9, loc8, loc8a, loc7, loc6, loc5, loc5a, loc4, loc3, loc2, loc1, loc0, initL, frame, hr20, hr23, hr25] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))
      have hA9 : loc12 9 = (L_OFF : ℤ) := by first | rfl | (simp [loc12, loc11, loc10, loc9, loc8, loc8a, loc7, loc6, loc5, loc5a, loc4, loc3, loc2, loc1, loc0, initL, frame, hr20, hr23, hr25] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))
      have hA10 : loc12 10 = (L_VAL : ℤ) := by first | rfl | (simp [loc12, loc11, loc10, loc9, loc8, loc8a, loc7, loc6, loc5, loc5a, loc4, loc3, loc2, loc1, loc0, initL, frame, hr20, hr23, hr25] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))
      have hA12 : loc12 12 = (SOLS_OUT : ℤ) := by first | rfl | (simp [loc12, loc11, loc10, loc9, loc8, loc8a, loc7, loc6, loc5, loc5a, loc4, loc3, loc2, loc1, loc0, initL, frame, hr20, hr23, hr25] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))
      have hA13 : loc12 13 = (SCRATCH : ℤ) := by first | rfl | (simp [loc12, loc11, loc10, loc9, loc8, loc8a, loc7, loc6, loc5, loc5a, loc4, loc3, loc2, loc1, loc0, initL, frame, hr20, hr23, hr25] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))
      have hA14 : loc12 14 = (x.ey : ℤ) := by first | rfl | (simp [loc12, loc11, loc10, loc9, loc8, loc8a, loc7, loc6, loc5, loc5a, loc4, loc3, loc2, loc1, loc0, initL, frame, hr20, hr23, hr25] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))
      have hA18 : loc12 18 = (L : ℤ) := by first | rfl | (simp [loc12, loc11, loc10, loc9, loc8, loc8a, loc7, loc6, loc5, loc5a, loc4, loc3, loc2, loc1, loc0, initL, frame, hr20, hr23, hr25] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))
      have hA19 : loc12 19 = (B : ℤ) := by first | rfl | (simp [loc12, loc11, loc10, loc9, loc8, loc8a, loc7, loc6, loc5, loc5a, loc4, loc3, loc2, loc1, loc0, initL, frame, hr20, hr23, hr25] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))
      have hA20 : loc12 20 = (twoB : ℤ) := by first | rfl | (simp [loc12, loc11, loc10, loc9, loc8, loc8a, loc7, loc6, loc5, loc5a, loc4, loc3, loc2, loc1, loc0, initL, frame, hr20, hr23, hr25] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))
      have hA22 : loc12 22 = (M_p : ℤ) := by first | rfl | (simp [loc12, loc11, loc10, loc9, loc8, loc8a, loc7, loc6, loc5, loc5a, loc4, loc3, loc2, loc1, loc0, initL, frame, hr20, hr23, hr25] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))
      have hA23 : loc12 23 = (powMp : ℤ) := by first | rfl | (simp [loc12, loc11, loc10, loc9, loc8, loc8a, loc7, loc6, loc5, loc5a, loc4, loc3, loc2, loc1, loc0, initL, frame, hr20, hr23, hr25] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))
      have hA24 : loc12 24 = (pow2Mp : ℤ) := by first | rfl | (simp [loc12, loc11, loc10, loc9, loc8, loc8a, loc7, loc6, loc5, loc5a, loc4, loc3, loc2, loc1, loc0, initL, frame, hr20, hr23, hr25] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))
      have hA25 : loc12 25 = (nPow : ℤ) := by first | rfl | (simp [loc12, loc11, loc10, loc9, loc8, loc8a, loc7, loc6, loc5, loc5a, loc4, loc3, loc2, loc1, loc0, initL, frame, hr20, hr23, hr25] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))
      have hA26 : loc12 26 = (nn : ℤ) := by first | rfl | (simp [loc12, loc11, loc10, loc9, loc8, loc8a, loc7, loc6, loc5, loc5a, loc4, loc3, loc2, loc1, loc0, initL, frame, hr20, hr23, hr25] <;> (try simp only [T_MASKED, powMp, nPow, twoB, pow2Mp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]))
      -- Pointer assignments v 27 .. v 53 (`srTe_regs_ends`), then the tail (`srTe_tail_ends`)
      refine srTe_budget_split (400 + (srMaskRootTSteps x.n + srBuildRootReadsSteps x.n (x.n * x.n) + srBuildReadIdxSteps x.n (x.n * x.n) +
          srBuildPrimeCandsSteps M_p + srRootDemHistSteps x.n 1 L w (x.n * x.n) (T_hist xPars) +
          srOracleFreeRecoverySteps (Nat.log 4 (x.n * x.n * x.K + 1) + 1)
            (srRootPrimaryTallySteps (x.n * x.n) twoB (F.tPlan x.n x.q x.K) (F.tBins x.n x.q x.K)
              (F.tDebits x.n x.q x.K))
            x.n L B pow2Mp M_p x.K (x.n * x.n) +
          srKnownToSubSolsSteps (x.n * x.n * x.K) + 600)) ?_ ?_
      · simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost, Nat.sub_sub]
        clear * -
        omega
      refine srTe_regs_ends (n := x.n) (q := x.q) (K := x.K) (SCRATCH := SCRATCH) (L := L) (B := B)
        (twoB := twoB) (M_p := M_p) (powMp := powMp) (pow2Mp := pow2Mp) (nPow := nPow) (nn := nn)
        (T_MASKED := T_MASKED) (READ_BLK := READ_BLK) (READ_I := READ_I) (READ_D := READ_D) (READ_IDX := READ_IDX) (CANDS := CANDS) (SIEVE_SCR := SIEVE_SCR) (PHI := PHI) (X_OUT := X_OUT) (Y_OUT := Y_OUT) (Z_OUT := Z_OUT) (H_FULL := H_FULL) (TALLY_CTX := TALLY_CTX) (KNOWN := KNOWN) (POOL_OUT := POOL_OUT) (CHOSEN := CHOSEN) (COLL_ARR := COLL_ARR) (AUX := AUX) (COLL_OUT := COLL_OUT) (BUCKETS := BUCKETS) (RAW_OUT := RAW_OUT) (ACC_CNT := ACC_CNT) (ACC_SUM := ACC_SUM) (NPIECES_CELL := NPIECES_CELL) (BDESC_BASE := BDESC_BASE) (RDESC_BASE := RDESC_BASE) (PLAN_SCR := PLAN_SCR)
        hA0 hA1 hA2 hA13 hA18 hA19 hA20 hA22 hA23 hA24 hA25 hA26 hq1 (Nat.one_le_two_pow) (Nat.one_le_two_pow)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsw hw1024
        (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hPLAN_sp) ?_
      intro loc' hlo h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53
      have hB : ∀ i, i < 27 → ∀ z : ℤ, loc12 i = z → loc' i = z := fun i hi z h => (hlo i hi).trans h
      exact srTe_tail_ends F hHistSol Rext lim dp x w fr μ μ1 hpre hq hnF hn1 hwin hpres1 csr hLR hparam3
        hKpos hK_le (L := L) (B := B) (M_p := M_p) (xPars := xPars) rfl rfl hL2 hBL hnL h8K hMp_spec.2.2
        (PARAM_OUT := PARAM_OUT) (T_TAB := T_TAB) (E_OFF := E_OFF) (E_I := E_I) (E_D := E_D) (L_OFF := L_OFF)
        (L_VAL := L_VAL) (SOLS_OUT := SOLS_OUT) (SCRATCH := SCRATCH) (T_MASKED := T_MASKED) (READ_BLK := READ_BLK) (READ_I := READ_I) (READ_D := READ_D) (READ_IDX := READ_IDX) (CANDS := CANDS) (SIEVE_SCR := SIEVE_SCR) (PHI := PHI) (X_OUT := X_OUT) (Y_OUT := Y_OUT) (Z_OUT := Z_OUT) (H_FULL := H_FULL) (TALLY_CTX := TALLY_CTX) (KNOWN := KNOWN) (POOL_OUT := POOL_OUT) (CHOSEN := CHOSEN) (COLL_ARR := COLL_ARR) (AUX := AUX) (COLL_OUT := COLL_OUT) (BUCKETS := BUCKETS) (RAW_OUT := RAW_OUT) (ACC_CNT := ACC_CNT) (ACC_SUM := ACC_SUM) (NPIECES_CELL := NPIECES_CELL) (BDESC_BASE := BDESC_BASE) (RDESC_BASE := RDESC_BASE) (PLAN_SCR := PLAN_SCR)
        hT_eq hEo_eq hEi_eq hEd_eq hLo_eq hLv_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hsw hw_base hdp22 hPLAN_sp hHist_need hPlan_need loc'
        (hB 0 (by norm_num) _ hA0) (hB 1 (by norm_num) _ hA1) (hB 2 (by norm_num) _ hA2) (hB 3 (by norm_num) _ hA3) (hB 4 (by norm_num) _ hA4) (hB 5 (by norm_num) _ hA5) (hB 6 (by norm_num) _ hA6) (hB 7 (by norm_num) _ hA7) (hB 8 (by norm_num) _ hA8) (hB 9 (by norm_num) _ hA9) (hB 10 (by norm_num) _ hA10) (hB 12 (by norm_num) _ hA12) (hB 14 (by norm_num) _ hA14) (hB 18 (by norm_num) _ hA18) (hB 19 (by norm_num) _ hA19) (hB 22 (by norm_num) _ hA22) (hB 25 (by norm_num) _ hA25)
        h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53
        (by rw [Nat.add_sub_cancel_left]; try exact le_rfl)


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Exponent-generic rate lemmas for the route-A root solver (`ModSr2RootSolverRate`)

Copies of the rate part of `ModSrRootPrimaryPlanTopProof` / `TopStage`, with the order exponent
`p` and the ceiling `E` as parameters (the old files fix `srP`, `srCeilExp`):

* `sr2rs_asymptotic_total_le` — `srRootPrimary_asymptotic_total_le` at any `E`;
* `sr2rs_kThresh_eventually_ge` — `K_thresh(n) ≥ (κ+1) n^(1-p) (log n + 1)^κ` eventually,
  for `kThreshNum / 10^98 > 1 − p`;
* `sr2rs_hist_rate` — the demand-histogram native in `C n^E` for `q ≤ 4 n^p`, if `9/4 + p < E`;
* `sr2rs_solveSteps_rate_le` — `srRootPrimarySolveSteps ≤ C n^(E+ε)`, with the plan time allowed
  the same polylog as the bins.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light Filter

theorem sr2rs_asymptotic_total_le
    {E ε C_hist C_bins C_deb C_rec : ℝ} {K_rec K_B K_D : ℕ}
    (hε : 0 < ε) (hCh : 0 ≤ C_hist) (hCb : 0 ≤ C_bins) (hCd : 0 ≤ C_deb) (hCr : 0 ≤ C_rec) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      C_hist * (n : ℝ) ^ E +
        (Real.log (n : ℝ) + 1) ^ K_rec *
          (C_bins * (Real.log (n : ℝ) + 1) ^ K_B * (n : ℝ) ^ E +
           C_deb * (Real.log (n : ℝ) + 1) ^ K_D * (n : ℝ) ^ (E + ε / 2) +
           C_rec * (n : ℝ) ^ E) ≤
        C * (n : ℝ) ^ (E + ε) := by
  set Kmax : ℕ := K_rec + max K_B K_D
  set Csum : ℝ := C_hist + C_bins + C_deb + C_rec
  have hCsum : 0 ≤ Csum := by positivity
  have hhalf : 0 < ε / 2 := half_pos hε
  have hlog := sr_eventually_log_pow_le Kmax 1 (r := ε / 2) hhalf
  refine ⟨Csum + 1, by positivity, ?_⟩
  filter_upwards [hlog, eventually_ge_atTop 1] with n hln hn1
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) + 1 := by linarith [Real.log_nonneg hnR1]
  have hlog_pow : (Real.log (n : ℝ) + 1) ^ Kmax ≤ (n : ℝ) ^ (ε / 2) := by
    simpa [one_mul] using hln
  have hle_half : (n : ℝ) ^ E ≤ (n : ℝ) ^ (E + ε / 2) :=
    Real.rpow_le_rpow_of_exponent_le hnR1 (by linarith)
  have hle_full : (n : ℝ) ^ E ≤ (n : ℝ) ^ (E + ε) :=
    Real.rpow_le_rpow_of_exponent_le hnR1 (by linarith)
  have hprod_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (E + ε / 2) = (n : ℝ) ^ (E + ε) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  have hKB : (Real.log (n : ℝ) + 1) ^ K_rec * (Real.log (n : ℝ) + 1) ^ K_B ≤ (Real.log (n : ℝ) + 1) ^ Kmax := by
    rw [← pow_add]; exact pow_le_pow_right₀ hlog1 (by omega)
  have hKD : (Real.log (n : ℝ) + 1) ^ K_rec * (Real.log (n : ℝ) + 1) ^ K_D ≤ (Real.log (n : ℝ) + 1) ^ Kmax := by
    rw [← pow_add]; exact pow_le_pow_right₀ hlog1 (by omega)
  have hKR : (Real.log (n : ℝ) + 1) ^ K_rec ≤ (Real.log (n : ℝ) + 1) ^ Kmax :=
    pow_le_pow_right₀ hlog1 (by omega)
  have h1 : C_hist * (n : ℝ) ^ E ≤ C_hist * (n : ℝ) ^ (E + ε) := by gcongr
  have h2 : (Real.log (n : ℝ) + 1) ^ K_rec * (C_bins * (Real.log (n : ℝ) + 1) ^ K_B * (n : ℝ) ^ E) ≤
      C_bins * (n : ℝ) ^ (E + ε) := by
    calc (Real.log (n : ℝ) + 1) ^ K_rec * (C_bins * (Real.log (n : ℝ) + 1) ^ K_B * (n : ℝ) ^ E)
        = C_bins * ((Real.log (n : ℝ) + 1) ^ K_rec * (Real.log (n : ℝ) + 1) ^ K_B) * (n : ℝ) ^ E := by ring
      _ ≤ C_bins * (Real.log (n : ℝ) + 1) ^ Kmax * (n : ℝ) ^ (E + ε / 2) := by gcongr
      _ ≤ C_bins * (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (E + ε / 2) := by gcongr
      _ = C_bins * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (E + ε / 2)) := by ring
      _ = C_bins * (n : ℝ) ^ (E + ε) := by rw [hprod_rpow]
  have h3 : (Real.log (n : ℝ) + 1) ^ K_rec * (C_deb * (Real.log (n : ℝ) + 1) ^ K_D * (n : ℝ) ^ (E + ε / 2)) ≤
      C_deb * (n : ℝ) ^ (E + ε) := by
    calc (Real.log (n : ℝ) + 1) ^ K_rec * (C_deb * (Real.log (n : ℝ) + 1) ^ K_D * (n : ℝ) ^ (E + ε / 2))
        = C_deb * ((Real.log (n : ℝ) + 1) ^ K_rec * (Real.log (n : ℝ) + 1) ^ K_D) * (n : ℝ) ^ (E + ε / 2) := by ring
      _ ≤ C_deb * (Real.log (n : ℝ) + 1) ^ Kmax * (n : ℝ) ^ (E + ε / 2) := by gcongr
      _ ≤ C_deb * (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (E + ε / 2) := by gcongr
      _ = C_deb * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (E + ε / 2)) := by ring
      _ = C_deb * (n : ℝ) ^ (E + ε) := by rw [hprod_rpow]
  have h4 : (Real.log (n : ℝ) + 1) ^ K_rec * (C_rec * (n : ℝ) ^ E) ≤
      C_rec * (n : ℝ) ^ (E + ε) := by
    calc (Real.log (n : ℝ) + 1) ^ K_rec * (C_rec * (n : ℝ) ^ E)
        = C_rec * (Real.log (n : ℝ) + 1) ^ K_rec * (n : ℝ) ^ E := by ring
      _ ≤ C_rec * (Real.log (n : ℝ) + 1) ^ Kmax * (n : ℝ) ^ (E + ε / 2) := by gcongr
      _ ≤ C_rec * (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (E + ε / 2) := by gcongr
      _ = C_rec * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (E + ε / 2)) := by ring
      _ = C_rec * (n : ℝ) ^ (E + ε) := by rw [hprod_rpow]
  have hpow_nn : 0 ≤ (n : ℝ) ^ (E + ε) := Real.rpow_nonneg hn_pos.le _
  have hdist : (Real.log (n : ℝ) + 1) ^ K_rec *
      (C_bins * (Real.log (n : ℝ) + 1) ^ K_B * (n : ℝ) ^ E +
       C_deb * (Real.log (n : ℝ) + 1) ^ K_D * (n : ℝ) ^ (E + ε / 2) +
       C_rec * (n : ℝ) ^ E) =
      (Real.log (n : ℝ) + 1) ^ K_rec * (C_bins * (Real.log (n : ℝ) + 1) ^ K_B * (n : ℝ) ^ E) +
      (Real.log (n : ℝ) + 1) ^ K_rec * (C_deb * (Real.log (n : ℝ) + 1) ^ K_D * (n : ℝ) ^ (E + ε / 2)) +
      (Real.log (n : ℝ) + 1) ^ K_rec * (C_rec * (n : ℝ) ^ E) := by ring
  rw [hdist]
  dsimp only [Csum]
  nlinarith

lemma sr2rs_kThresh_eventually_ge (p : ℝ) (kThreshNum κ : ℕ)
    (hk : 1 - p < (kThreshNum : ℝ) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (hk_hi : kThreshNum < 90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) :
    ∀ᶠ n : ℕ in atTop,
      ((κ + 1 : ℕ) : ℝ) * (n : ℝ) ^ (1 - p) * (Real.log (n : ℝ) + 1) ^ κ ≤
        (srRootKThresh kThreshNum n : ℝ) := by
  set δ : ℝ := (kThreshNum : ℝ) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 - (1 - p)
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hlog := sr_eventually_log_pow_le κ (4 * ((κ + 1 : ℕ) : ℝ)) (r := δ) hδ_pos
  filter_upwards [hlog, eventually_ge_atTop 16] with n hln hn16
  have hn1 : 1 ≤ n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have h2L : (n : ℝ) / 2 ≤ (2 : ℝ) ^ (Nat.log2 n : ℝ) := by
    have hlt : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
    have hR : (n : ℝ) ≤ (2 : ℝ) ^ ((Nat.log2 n + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hlt.le
    rw [Nat.cast_add, Nat.cast_one, Real.rpow_add (by norm_num), Real.rpow_one] at hR
    linarith
  have hrate_eq : (kThreshNum : ℝ) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = (1 - p) + δ := by dsimp only [δ]; ring
  have hexp_ge : (Nat.log2 n : ℝ) * ((1 - p) + δ) - 1 ≤
      (((Nat.log2 n * kThreshNum) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℕ) : ℝ) := by
    rw [← hrate_eq]
    have hlt : Nat.log2 n * kThreshNum < ((Nat.log2 n * kThreshNum) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 + 1) * 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by omega
    have hR : ((Nat.log2 n * kThreshNum : ℕ) : ℝ) ≤
        ((((Nat.log2 n * kThreshNum) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 + 1) * 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hlt.le
    push_cast at hR
    linarith
  have hKth_ge : (n : ℝ) ^ ((1 - p) + δ) / 4 ≤ (srRootKThresh kThreshNum n : ℝ) := by
    unfold srRootKThresh
    have h1 : (2 : ℝ) ^ ((Nat.log2 n : ℝ) * ((1 - p) + δ) - 1) ≤
        ((2 ^ ((Nat.log2 n * kThreshNum) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
    have h2 : (2 : ℝ) ^ ((Nat.log2 n : ℝ) * ((1 - p) + δ) - 1) =
        ((2 : ℝ) ^ (Nat.log2 n : ℝ)) ^ ((1 - p) + δ) / 2 := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_mul (by norm_num)]
    have hexp_nn : (0 : ℝ) ≤ (1 - p) + δ := by
      rw [← hrate_eq]; positivity
    have h3 : ((n : ℝ) / 2) ^ ((1 - p) + δ) ≤
        ((2 : ℝ) ^ (Nat.log2 n : ℝ)) ^ ((1 - p) + δ) :=
      Real.rpow_le_rpow (by linarith) h2L hexp_nn
    have h4 : (n : ℝ) ^ ((1 - p) + δ) / 2 ≤ ((n : ℝ) / 2) ^ ((1 - p) + δ) := by
      rw [Real.div_rpow hnR_pos.le (by norm_num)]
      have hpow_le : (2 : ℝ) ^ ((1 - p) + δ) ≤ 2 := by
        have hexp1 : (1 - p) + δ ≤ 1 := by
          rw [← hrate_eq]
          have hle100 : kThreshNum ≤ 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := le_trans hk_hi.le (by norm_num)
          have hR100 : (kThreshNum : ℝ) ≤ 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := Nat.cast_le.mpr hle100
          linarith
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp1
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hnR_pos.le _) (Real.rpow_pos_of_pos (by norm_num) _) hpow_le
    linarith
  have h5 : ((κ + 1 : ℕ) : ℝ) * (n : ℝ) ^ (1 - p) * (Real.log (n : ℝ) + 1) ^ κ ≤
      (n : ℝ) ^ ((1 - p) + δ) / 4 := by
    rw [Real.rpow_add hnR_pos]
    have h6 : 4 * ((κ + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 1) ^ κ ≤ (n : ℝ) ^ δ := hln
    have h7 : 0 ≤ (n : ℝ) ^ (1 - p) := Real.rpow_nonneg hnR_pos.le _
    calc ((κ + 1 : ℕ) : ℝ) * (n : ℝ) ^ (1 - p) * (Real.log (n : ℝ) + 1) ^ κ
        = (n : ℝ) ^ (1 - p) * (((κ + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 1) ^ κ) := by ring
      _ ≤ (n : ℝ) ^ (1 - p) * ((n : ℝ) ^ δ / 4) := mul_le_mul_of_nonneg_left (by linarith) h7
      _ = (n : ℝ) ^ (1 - p) * (n : ℝ) ^ δ / 4 := by ring
  exact le_trans h5 hKth_ge

/-- Demand-histogram native rate for `q ≤ 4 n^p`, at any ceiling `E > 9/4 + p` (`p ≤ 1`). -/
theorem sr2rs_hist_rate {p E : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hE : 9 / 4 + p < E) :
    ∃ (P_hist : Program) (iHist : ℕ) (T_hist : List ℕ → ℕ) (need_hist : List ℕ → Need) (C : ℝ),
      SolvesN incProdTask P_hist iHist T_hist need_hist ∧
      PolyNeedN need_hist ∧ 0 ≤ C ∧
      ∀ (n q : ℕ), 1 ≤ n → (q : ℝ) ≤ 4 * (n : ℝ) ^ p →
        let L := Nat.log2 n + 1
        let xPars :=
          [(incMixDims [IncFactor.dense 1 1 1 1] 1).BC, (incMixDims [IncFactor.dense 1 1 1 1] 1).AB,
           (incMixDims [IncFactor.dense 1 1 1 1] 1).AC, (incMixDims [IncFactor.dense 1 1 1 1] 1).ACU,
           (incMixDims [IncFactor.dense 1 1 1 1] 1).ABU, (incMixDims [IncFactor.dense 1 1 1 1] 1).CU,
           L, q, n, incSize (incMixDims [IncFactor.dense 1 1 1 1] 1) L q] ++
          incUsPars (incMixUs [IncFactor.dense 1 1 1 1] 1)
        (T_hist xPars : ℝ) ≤ C * (n : ℝ) ^ E := by
  set η : ℝ := (E - (9 / 4 + p)) / 4
  have hε_pos : (0 : ℝ) < η := by dsimp only [η]; linarith
  obtain ⟨P_h, iH, T_h, need_h, hsol, hpoly, hrate⟩ :=
    srRootHistIncRate_done 1 η hε_pos
  obtain ⟨C_ip, hC_ip⟩ := hrate ([IncFactor.dense 1 1 1 1], 1) (by simp) 2
  set C0 : ℝ := max C_ip 0 * (2 : ℝ) ^ ((9 / 4 : ℝ) + η) * (5 : ℝ) ^ (1 + η)
  refine ⟨P_h, iH, T_h, need_h, C0, hsol, hpoly, by positivity, ?_⟩
  intro n q hn hq
  dsimp only
  set L := Nat.log2 n + 1
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hBd : n ≤ 2 ^ (1 * L * 2) := by
    have hnat : n ≤ 2 ^ L := (Nat.lt_log2_self (n := n)).le
    exact le_trans hnat (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2L_hi : (2 : ℝ) ^ ((1 * L : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    rw [one_mul, Real.rpow_natCast]
    have hnat : 2 ^ L ≤ 2 * n := by
      dsimp only [L]; rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (by omega))
    exact_mod_cast hnat
  have hT := hC_ip L q n hBd
  dsimp only at hT
  rw [srRootHist_incMixPrice_eq] at hT
  have hC_le : C_ip ≤ max C_ip 0 := le_max_left _ _
  have hq1 : (q : ℝ) + 1 ≤ 5 * (n : ℝ) ^ p := by
    have hnp1 : (1 : ℝ) ≤ (n : ℝ) ^ p := Real.one_le_rpow hnR1 hp0
    linarith
  have he1_nn : (0 : ℝ) ≤ (9 / 4 : ℝ) + η := by positivity
  have he2_nn : (0 : ℝ) ≤ 1 + η := by positivity
  have hpow1 : (2 : ℝ) ^ (((1 * L : ℕ) : ℝ) * ((9 / 4 : ℝ) + η)) ≤
      (2 : ℝ) ^ ((9 / 4 : ℝ) + η) * (n : ℝ) ^ ((9 / 4 : ℝ) + η) := by
    rw [Real.rpow_mul (by norm_num)]
    calc ((2 : ℝ) ^ ((1 * L : ℕ) : ℝ)) ^ ((9 / 4 : ℝ) + η)
        ≤ (2 * (n : ℝ)) ^ ((9 / 4 : ℝ) + η) := Real.rpow_le_rpow (by positivity) h2L_hi he1_nn
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]
  have hpow2 : ((q : ℝ) + 1) ^ (1 + η) ≤ (5 : ℝ) ^ (1 + η) * (n : ℝ) ^ (p * (1 + η)) := by
    calc ((q : ℝ) + 1) ^ (1 + η)
        ≤ (5 * (n : ℝ) ^ p) ^ (1 + η) := Real.rpow_le_rpow (by positivity) hq1 he2_nn
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le]
  have hexp_le : ((9 / 4 : ℝ) + η) + p * (1 + η) ≤ E := by
    have : p * η ≤ η := by nlinarith
    dsimp only [η] at this ⊢; linarith
  calc (T_h _ : ℝ)
      ≤ C_ip * (2 : ℝ) ^ (((1 * L : ℕ) : ℝ) * ((9 / 4 : ℝ) + η)) * ((q : ℝ) + 1) ^ (1 + η) := hT
    _ ≤ max C_ip 0 * ((2 : ℝ) ^ ((9 / 4 : ℝ) + η) * (n : ℝ) ^ ((9 / 4 : ℝ) + η)) *
          ((5 : ℝ) ^ (1 + η) * (n : ℝ) ^ (p * (1 + η))) := by
        apply mul_le_mul (mul_le_mul hC_le hpow1 (by positivity) (le_max_right _ _)) hpow2
          (by positivity) (by positivity)
    _ = C0 * ((n : ℝ) ^ ((9 / 4 : ℝ) + η) * (n : ℝ) ^ (p * (1 + η))) := by dsimp only [C0]; ring
    _ = C0 * (n : ℝ) ^ (((9 / 4 : ℝ) + η) + p * (1 + η)) := by rw [← Real.rpow_add hn_pos]
    _ ≤ C0 * (n : ℝ) ^ E :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR1 hexp_le) (by positivity)

theorem sr2rs_natLog2_le_two_log (n : ℕ) (hn : 1 ≤ n) :
    (Nat.log2 n : ℝ) ≤ 2 * (Real.log (n : ℝ) + 1) := by
  have h2L : (2 : ℝ) ^ (Nat.log2 n : ℕ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.log2_self_le (by omega : n ≠ 0)
  have hlog : Real.log ((2 : ℝ) ^ (Nat.log2 n : ℕ)) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) h2L
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnn : (0 : ℝ) ≤ (Nat.log2 n : ℝ) := Nat.cast_nonneg _
  nlinarith

set_option maxHeartbeats 1600000 in
set_option linreal true in
set_option ringshrink true in
/-- Window- and exponent-generic rate of `srRootPrimarySolveSteps`: a copy of
`srRootPrimarySolveSteps_rate_le` with `srP ↦ p` and `srCeilExp ↦ E`, where the plan time may
carry the same polylog factor as the bins. -/
theorem sr2rs_solveSteps_rate_le {ε : ℝ} (hε : 0 < ε) {p E : ℝ}
    (hp0 : 0 < p) (hE2 : 2 + p ≤ E) (hE3 : 3 - p < E)
    {kThreshNum : ℕ} (hk : 1 - p < (kThreshNum : ℝ) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (hk_hi : kThreshNum < 90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    {tPlan tBins tDebits : ℕ → ℕ → ℕ → ℕ} {C_bins C_deb C_plan : ℝ} {K_B K_D : ℕ}
    (hCb : 0 ≤ C_bins) (hCd : 0 ≤ C_deb) (hCp_nn : 0 ≤ C_plan)
    (hFrate : ∀ᶠ n : ℕ in atTop, ∀ q K : ℕ,
        (n : ℝ) ^ p ≤ (q : ℝ) → (q : ℝ) ≤ 4 * (n : ℝ) ^ p →
        1 ≤ K → K ≤ 2 ^ ((Nat.log2 n * kThreshNum) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) →
        (tPlan n q K : ℝ) ≤ C_plan * (Real.log n + 1) ^ K_B * (n : ℝ) ^ E ∧
        (tBins n q K : ℝ) ≤ C_bins * (Real.log n + 1) ^ K_B * (n : ℝ) ^ E ∧
        (tDebits n q K : ℝ) ≤ C_deb * (Real.log n + 1) ^ K_D * (n : ℝ) ^ (E + ε / 2))
    {C_p : ℕ} (hCp : 0 < C_p)
    {T_hist : List ℕ → ℕ} {C_hist : ℝ} (hCh : 0 ≤ C_hist)
    (hHistRate : ∀ (n q : ℕ), 1 ≤ n → (q : ℝ) ≤ 4 * (n : ℝ) ^ p →
      let L := Nat.log2 n + 1
      let xPars :=
        [(incMixDims [IncFactor.dense 1 1 1 1] 1).BC, (incMixDims [IncFactor.dense 1 1 1 1] 1).AB,
         (incMixDims [IncFactor.dense 1 1 1 1] 1).AC, (incMixDims [IncFactor.dense 1 1 1 1] 1).ACU,
         (incMixDims [IncFactor.dense 1 1 1 1] 1).ABU, (incMixDims [IncFactor.dense 1 1 1 1] 1).CU,
         L, q, n, incSize (incMixDims [IncFactor.dense 1 1 1 1] 1) L q] ++
        incUsPars (incMixUs [IncFactor.dense 1 1 1 1] 1)
      (T_hist xPars : ℝ) ≤ C_hist * (n : ℝ) ^ E)
    (κ : ℕ) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ q K : ℕ,
      (n : ℝ) ^ p ≤ (q : ℝ) → (q : ℝ) ≤ 4 * (n : ℝ) ^ p →
      (K : ℝ) ≤ (κ + 1) * (n : ℝ) ^ (1 - p) * (Real.log n + 1) ^ κ →
      (srRootPrimarySolveSteps C_p kThreshNum T_hist tPlan tBins tDebits [n, q, K] : ℝ) ≤
        C * (n : ℝ) ^ (E + ε) := by
  have hKth := sr2rs_kThresh_eventually_ge p kThreshNum κ hk hk_hi
  -- Scale constants for srRootPrimary_asymptotic_total_le
  set cLog : ℝ := 10 ^ 8 * ((C_p : ℝ) + 1) ^ 2 with hcLog
  set C_hist' : ℝ := C_hist + 10000 with hCh'
  set C_bins' : ℝ := 2 * cLog * (C_bins + C_plan) with hCb'
  set C_deb' : ℝ := 2 * cLog * C_deb with hCd'
  set C_rec' : ℝ := cLog * 10000 with hCr'
  have hAbs := sr2rs_asymptotic_total_le (E := E) (ε := ε)
    (C_hist := C_hist') (C_bins := C_bins') (C_deb := C_deb') (C_rec := C_rec')
    (K_rec := 16) (K_B := K_B) (K_D := K_D) hε (by positivity) (by positivity) (by positivity) (by positivity)
  obtain ⟨C_tot, hC_tot_nn, hC_tot⟩ := hAbs
  have hcLog0 : 0 ≤ cLog := by positivity
  clear_value cLog C_hist' C_bins' C_deb' C_rec'
  -- Also absorb (κ + 1) * n^(3 - srP) * (log n + 1)^κ ≤ n^E
  have hgap3 : (0 : ℝ) < E - (3 - p) := by linarith
  have hlog3 := sr_eventually_log_pow_le κ (200 * ((κ + 1 : ℕ) : ℝ)) (r := E - (3 - p)) hgap3
  -- Also absorb 10^6 * (C_p + 1)^2 * (log n + 1)^16 ≤ n^(E - 2)
  have hgap2 : (0 : ℝ) < E - 2 := by linarith
  have hlog2 := sr_eventually_log_pow_le 16 (10 ^ 6 * ((C_p : ℝ) + 1) ^ 2) (r := E - 2) hgap2
  refine ⟨C_tot + 5000, ?_⟩
  filter_upwards [hFrate, hKth, hC_tot, hlog3, hlog2, eventually_ge_atTop 64] with
    n hnF hnKth hnTot hnL3 hnL2 hnBig
  intro q K hqLo hqHi hK
  have hn64 : 64 ≤ n := hnBig
  have hn1 : 1 ≤ n := by omega
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) + 1 := by linarith [Real.log_nonneg hnR1]
  have hceil_ge2 : (2 : ℝ) ≤ E := by linarith
  have hceil_ge0 : (0 : ℝ) ≤ E := by linarith
  have h1_le_Ec : (1 : ℝ) ≤ (n : ℝ) ^ E := Real.one_le_rpow hnR1 hceil_ge0
  have h1_le_Ee : (1 : ℝ) ≤ (n : ℝ) ^ (E + ε) := Real.one_le_rpow hnR1 (by linarith)
  have hEc_le_Ee : (n : ℝ) ^ E ≤ (n : ℝ) ^ (E + ε) :=
    Real.rpow_le_rpow_of_exponent_le hnR1 (by linarith)
  by_cases hK0 : K = 0
  · unfold srRootPrimarySolveSteps
    simp only [List.getD_cons_zero, List.getD_cons_succ, hK0, ↓reduceIte]
    have : (0 : ℝ) ≤ C_tot * (n : ℝ) ^ (E + ε) := by positivity
    push_cast; nlinarith
  · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
    have hK_le_Kth : K ≤ srRootKThresh kThreshNum n := by
      have hR : (K : ℝ) ≤ (srRootKThresh kThreshNum n : ℝ) := le_trans (by simpa using hK) hnKth
      exact_mod_cast hR
    have hnot_gt : ¬ (srRootKThresh kThreshNum n < K) := by omega
    unfold srRootPrimarySolveSteps
    simp only [List.getD_cons_zero, List.getD_cons_succ, hK0, hnot_gt, ↓reduceIte]
    -- Bound key quantities in terms of logN' := Real.log n + 1 and n^E
    set lg : ℝ := Real.log (n : ℝ) + 1 with hlg_def
    have hlg1 : 1 ≤ lg := hlog1
    have hlog2_le : (Nat.log2 n : ℝ) ≤ 2 * lg := sr2rs_natLog2_le_two_log n hn1
    clear_value lg
    set L := Nat.log2 n + 1
    set B := Nat.log2 (8 * K) + 1
    set M_p := srPrimeExpOf C_p L
    have hL_R : (L : ℝ) ≤ 3 * lg := by dsimp only [L]; push_cast; linarith
    have h2L_le : 2 ^ L ≤ 2 * n := by
      dsimp only [L]; rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (by omega))
    have h2B_le : 2 ^ B ≤ 16 * K := by
      dsimp only [B]; rw [pow_succ']
      have := Nat.log2_self_le (show 8 * K ≠ 0 by omega); omega
    have hKth_le_n : srRootKThresh kThreshNum n ≤ n := by
      unfold srRootKThresh
      have hexp : (Nat.log2 n * kThreshNum) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ≤ Nat.log2 n :=
        Nat.div_le_of_le_mul (by have := hk_hi; nlinarith)
      exact le_trans (Nat.pow_le_pow_right (by norm_num) hexp) (Nat.log2_self_le (by omega))
    have hK_le_n : K ≤ n := le_trans hK_le_Kth hKth_le_n
    have hB_le : B ≤ Nat.log2 n + 5 := by
      have h8K : 8 * K < 2 ^ (Nat.log2 n + 4) := by
        have hlt : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
        have : 2 ^ (Nat.log2 n + 4) = 8 * 2 ^ (Nat.log2 n + 1) := by
          rw [show Nat.log2 n + 4 = (Nat.log2 n + 1) + 3 by omega, pow_add]; norm_num; ring
        omega
      have hlog8K : Nat.log2 (8 * K) < Nat.log2 n + 4 := by
        rw [Nat.log2_eq_log_two]; exact Nat.log_lt_of_lt_pow (by omega) h8K
      dsimp only [B]; omega
    have hB_R : (B : ℝ) ≤ 7 * lg := by
      have : (B : ℝ) ≤ (Nat.log2 n : ℝ) + 5 := by exact_mod_cast hB_le
      linarith
    have h2Mp_R : ((2 ^ M_p : ℕ) : ℝ) ≤ 6 * (C_p : ℝ) * (3 * lg) ^ 4 := by
      have hlogL : Nat.log2 L + 2 ≤ 3 * L := by have := Nat.log2_le_self L; omega
      have hX_le : C_p * L ^ 3 * (Nat.log2 L + 2) ≤ 3 * C_p * L ^ 4 := by
        calc C_p * L ^ 3 * (Nat.log2 L + 2) ≤ C_p * L ^ 3 * (3 * L) := Nat.mul_le_mul_left _ hlogL
          _ = 3 * C_p * L ^ 4 := by ring
      have hX_pos : C_p * L ^ 3 * (Nat.log2 L + 2) ≠ 0 := by
        have : 0 < L ^ 3 := Nat.pow_pos (by dsimp only [L]; omega)
        exact Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos hCp this) (by omega))
      have h2M_nat : 2 ^ M_p ≤ 6 * C_p * L ^ 4 := by
        unfold M_p srPrimeExpOf; rw [pow_succ']
        calc 2 * 2 ^ Nat.log2 (C_p * L ^ 3 * (Nat.log2 L + 2))
            ≤ 2 * (C_p * L ^ 3 * (Nat.log2 L + 2)) := Nat.mul_le_mul_left 2 (Nat.log2_self_le hX_pos)
          _ ≤ 2 * (3 * C_p * L ^ 4) := Nat.mul_le_mul_left 2 hX_le
          _ = 6 * C_p * L ^ 4 := by ring
      have h2M_R : ((2 ^ M_p : ℕ) : ℝ) ≤ 6 * (C_p : ℝ) * (L : ℝ) ^ 4 := by exact_mod_cast h2M_nat
      have hL4 : (L : ℝ) ^ 4 ≤ (3 * lg) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hL_R 4
      exact le_trans h2M_R (mul_le_mul_of_nonneg_left hL4 (by positivity))
    have hMp_R : (M_p : ℝ) ≤ 6 * (C_p : ℝ) * (3 * lg) ^ 4 :=
      le_trans (by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self) h2Mp_R
    have hCmax_R : ((2 ^ M_p * 2 ^ M_p : ℕ) : ℝ) ≤ 36 * (C_p : ℝ) ^ 2 * (3 * lg) ^ 8 := by
      rw [Nat.cast_mul]
      have hsq := mul_le_mul h2Mp_R h2Mp_R (by positivity) (by positivity)
      calc ((2 ^ M_p : ℕ) : ℝ) * ((2 ^ M_p : ℕ) : ℝ) ≤ (6 * (C_p : ℝ) * (3 * lg) ^ 4) * (6 * (C_p : ℝ) * (3 * lg) ^ 4) := hsq
        _ = 36 * (C_p : ℝ) ^ 2 * (3 * lg) ^ 8 := by ring
    have hRounds_R : ((Nat.log 4 (n * n * K + 1) + 1 : ℕ) : ℝ) ≤ 11 * lg := by
      have h1 : Nat.log 4 (n * n * K + 1) ≤ Nat.log2 (n * n * K + 1) := by
        rw [Nat.log2_eq_log_two]; exact Nat.log_anti_left (by norm_num) (by norm_num)
      have h2 : n * n * K + 1 < 2 ^ (3 * Nat.log2 n + 4) := by
        have hlt : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
        have h3 : n * n * n < (2 ^ (Nat.log2 n + 1)) ^ 3 := by
          have : n ^ 3 < (2 ^ (Nat.log2 n + 1)) ^ 3 := Nat.pow_lt_pow_left hlt (by norm_num)
          simpa [pow_succ, pow_zero, mul_assoc] using this
        have hpow : (2 ^ (Nat.log2 n + 1)) ^ 3 = 2 ^ (3 * Nat.log2 n + 3) := by
          rw [← pow_mul]; congr 1; ring
        have h4 : n * n * K ≤ n * n * n := Nat.mul_le_mul_left (n * n) hK_le_n
        have h5 : 2 ^ (3 * Nat.log2 n + 3) + 1 ≤ 2 ^ (3 * Nat.log2 n + 4) := by
          conv_rhs => rw [show 3 * Nat.log2 n + 4 = (3 * Nat.log2 n + 3) + 1 by omega, pow_succ]
          have := Nat.one_le_two_pow (n := 3 * Nat.log2 n + 3); omega
        omega
      have h3 : Nat.log2 (n * n * K + 1) < 3 * Nat.log2 n + 4 := by
        rw [Nat.log2_eq_log_two]; exact Nat.log_lt_of_lt_pow (by omega) h2
      have h4 : Nat.log 4 (n * n * K + 1) + 1 ≤ 3 * Nat.log2 n + 5 := by omega
      have h5 : ((Nat.log 4 (n * n * K + 1) + 1 : ℕ) : ℝ) ≤ 3 * (Nat.log2 n : ℝ) + 5 := by exact_mod_cast h4
      linarith
    have hnnK_R : ((n * n * K : ℕ) : ℝ) ≤ (n : ℝ) ^ E / 200 := by
      have h1 : ((n * n * K : ℕ) : ℝ) = (n : ℝ) ^ (2 : ℝ) * (K : ℝ) := by rw [Real.rpow_two]; push_cast; ring
      rw [h1]
      have h2 : (n : ℝ) ^ (2 : ℝ) * (K : ℝ) ≤
          ((κ + 1 : ℕ) : ℝ) * (n : ℝ) ^ (3 - p) * lg ^ κ := by
        have hadd : (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (1 - p) = (n : ℝ) ^ (3 - p) := by
          rw [← Real.rpow_add hnR_pos]; congr 1; ring
        have hmul := mul_le_mul_of_nonneg_left (show (K : ℝ) ≤ ((κ + 1 : ℕ) : ℝ) * (n : ℝ) ^ (1 - p) * lg ^ κ by simpa using hK) (Real.rpow_nonneg hnR_pos.le 2)
        calc (n : ℝ) ^ (2 : ℝ) * (K : ℝ)
            ≤ (n : ℝ) ^ (2 : ℝ) * (((κ + 1 : ℕ) : ℝ) * (n : ℝ) ^ (1 - p) * lg ^ κ) := hmul
          _ = ((κ + 1 : ℕ) : ℝ) * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (1 - p)) * lg ^ κ := by ring
          _ = ((κ + 1 : ℕ) : ℝ) * (n : ℝ) ^ (3 - p) * lg ^ κ := by rw [hadd]
      have h3 : 200 * (((κ + 1 : ℕ) : ℝ) * (n : ℝ) ^ (3 - p) * lg ^ κ) ≤ (n : ℝ) ^ E := by
        have hadd : (n : ℝ) ^ (3 - p) * (n : ℝ) ^ (E - (3 - p)) = (n : ℝ) ^ E := by
          rw [← Real.rpow_add hnR_pos]; congr 1; ring
        have hmul := mul_le_mul_of_nonneg_left hnL3 (Real.rpow_nonneg hnR_pos.le (3 - p))
        calc 200 * (((κ + 1 : ℕ) : ℝ) * (n : ℝ) ^ (3 - p) * lg ^ κ)
            = (n : ℝ) ^ (3 - p) * (200 * ((κ + 1 : ℕ) : ℝ) * lg ^ κ) := by ring
          _ ≤ (n : ℝ) ^ (3 - p) * (n : ℝ) ^ (E - (3 - p)) := hmul
          _ = (n : ℝ) ^ E := hadd
      linarith
    have hnn2B_R : ((n * n * 2 ^ B : ℕ) : ℝ) ≤ (n : ℝ) ^ E / 10 := by
      have : n * n * 2 ^ B ≤ 16 * (n * n * K) := by
        calc n * n * 2 ^ B ≤ n * n * (16 * K) := Nat.mul_le_mul_left _ h2B_le
          _ = 16 * (n * n * K) := by ring
      have hR : ((n * n * 2 ^ B : ℕ) : ℝ) ≤ 16 * ((n * n * K : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hnn_R : ((n * n : ℕ) : ℝ) ≤ (n : ℝ) ^ E := by
      have hsq : ((n * n : ℕ) : ℝ) = (n : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]; push_cast; ring
      rw [hsq]; exact Real.rpow_le_rpow_of_exponent_le hnR1 hceil_ge2
    have hnnq_R : ((n * n * q : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ E := by
      have h1 : ((n * n * q : ℕ) : ℝ) = (n : ℝ) ^ (2 : ℝ) * (q : ℝ) := by rw [Real.rpow_two]; push_cast; ring
      rw [h1]
      have h2 : (n : ℝ) ^ (2 : ℝ) * (q : ℝ) ≤ 4 * (n : ℝ) ^ (2 + p) := by
        have hadd : (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ p = (n : ℝ) ^ (2 + p) := by
          rw [← Real.rpow_add hnR_pos]
        calc (n : ℝ) ^ (2 : ℝ) * (q : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) * (4 * (n : ℝ) ^ p) :=
              mul_le_mul_of_nonneg_left hqHi (Real.rpow_nonneg hnR_pos.le 2)
          _ = 4 * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ p) := by ring
          _ = 4 * (n : ℝ) ^ (2 + p) := by rw [hadd]
      have h2p_le : (2 : ℝ) + p ≤ E := hE2
      have h3 : (n : ℝ) ^ (2 + p) ≤ (n : ℝ) ^ E := Real.rpow_le_rpow_of_exponent_le hnR1 h2p_le
      linarith
    have hF_bd := hnF q K hqLo hqHi hK1 hK_le_Kth
    set xPars :=
      [(incMixDims [IncFactor.dense 1 1 1 1] 1).BC, (incMixDims [IncFactor.dense 1 1 1 1] 1).AB,
       (incMixDims [IncFactor.dense 1 1 1 1] 1).AC, (incMixDims [IncFactor.dense 1 1 1 1] 1).ACU,
       (incMixDims [IncFactor.dense 1 1 1 1] 1).ABU, (incMixDims [IncFactor.dense 1 1 1 1] 1).CU,
       L, q, n, incSize (incMixDims [IncFactor.dense 1 1 1 1] 1) L q] ++
      incUsPars (incMixUs [IncFactor.dense 1 1 1 1] 1)
    have hH_bd : (T_hist xPars : ℝ) ≤ C_hist * (n : ℝ) ^ E := by
      have hq' : (q : ℝ) ≤ 4 * (n : ℝ) ^ p := hqHi
      simpa [xPars] using hHistRate n q hn1 hq'
    -- Combine all terms into srRootPrimary_asymptotic_total_le's exact form!
    have hHist_tot : (srRootDemHistSteps n 1 L (Nat.log2 q) (n * n) (T_hist xPars) : ℝ) ≤ C_hist' * (n : ℝ) ^ E := by
      unfold srRootDemHistSteps srPackRootHistXSteps srPackRootHistYSteps srExtractRootHistFoldSteps
      have hq1 : 1 ≤ q := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) ^ p := Real.one_le_rpow hnR1 hp0.le
        have h2 : (1 : ℝ) ≤ (q : ℝ) := le_trans h1 hqLo
        exact_mod_cast h2
      have h2w_le : 2 ^ Nat.log2 q ≤ q := Nat.log2_self_le (by omega)
      have h2L1 : 2 ^ (1 * L) ≤ 2 * n := by simpa using h2L_le
      have h2L2q : 2 ^ (1 * L) * 2 ^ (1 * L) * 2 ^ Nat.log2 q ≤ 4 * (n * n * q) := by
        calc 2 ^ (1 * L) * 2 ^ (1 * L) * 2 ^ Nat.log2 q ≤ (2 * n) * (2 * n) * q :=
            Nat.mul_le_mul (Nat.mul_le_mul h2L1 h2L1) h2w_le
          _ = 4 * (n * n * q) := by ring
      have h2L2 : 2 ^ (1 * L) * 2 ^ (1 * L) ≤ 4 * (n * n) := by
        calc 2 ^ (1 * L) * 2 ^ (1 * L) ≤ (2 * n) * (2 * n) := Nat.mul_le_mul h2L1 h2L1
          _ = 4 * (n * n) := by ring
      have h2L2q_R : ((2 ^ (1 * L) * 2 ^ (1 * L) * 2 ^ Nat.log2 q : ℕ) : ℝ) ≤ 16 * (n : ℝ) ^ E := by
        have : ((2 ^ (1 * L) * 2 ^ (1 * L) * 2 ^ Nat.log2 q : ℕ) : ℝ) ≤ 4 * ((n * n * q : ℕ) : ℝ) := by exact_mod_cast h2L2q
        linarith
      have h2L2_R : ((2 ^ (1 * L) * 2 ^ (1 * L) : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ E := by
        have : ((2 ^ (1 * L) * 2 ^ (1 * L) : ℕ) : ℝ) ≤ 4 * ((n * n : ℕ) : ℝ) := by exact_mod_cast h2L2
        linarith
      have hn_R : (n : ℝ) ≤ (n : ℝ) ^ E := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnR1 (by linarith : (1 : ℝ) ≤ E)
      have hq_nnq : ((n * n * 2 ^ Nat.log2 q : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ E := by
        have : ((n * n * 2 ^ Nat.log2 q : ℕ) : ℝ) ≤ ((n * n * q : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.mul_le_mul_left _ h2w_le)
        linarith
      push_cast at h2L2q_R h2L2_R hq_nnq hnn_R ⊢
      rw [hCh']; linarith
    -- Bound the recovery loop + overhead by lg^16 * (C_bins' * lg^K_B * n^E + C_deb' * lg^K_D * n^(E + ε/2) + C_rec' * n^E)
    set T_tal := srRootPrimaryTallySteps (n * n) (2 ^ B) (tPlan n q K) (tBins n q K) (tDebits n q K)
    have hTtal_R : (T_tal : ℝ) ≤
        400 * (n : ℝ) ^ E +
        (C_bins + C_plan) * lg ^ K_B * (n : ℝ) ^ E +
        C_deb * lg ^ K_D * (n : ℝ) ^ (E + ε / 2) := by
      unfold T_tal srRootPrimaryTallySteps srSubAccFromRawSteps srAdaptBucketsSteps
      have h1 := hF_bd.1; have h2 := hF_bd.2.1; have h3 := hF_bd.2.2
      push_cast at hnn2B_R hnn_R ⊢
      try simp only [← hlg_def] at h1 h2 h3 ⊢
      linarith only [h1, h2, h3, hnn2B_R, hnn_R, h1_le_Ec]
    -- Bound nRounds * (B * Cmax + 1) ≤ cLog * lg^16
    have hlg_pow : ∀ a b : ℕ, a ≤ b → lg ^ a ≤ lg ^ b := fun a b hab => pow_le_pow_right₀ hlg1 hab
    have hrec_mult : ((Nat.log 4 (n * n * K + 1) + 1 : ℕ) : ℝ) * ((B : ℝ) * ((2 ^ M_p * 2 ^ M_p : ℕ) : ℝ) + 1) ≤
        cLog * lg ^ 16 := by
      have h1 : (B : ℝ) * ((2 ^ M_p * 2 ^ M_p : ℕ) : ℝ) ≤ (7 * lg) * (36 * (C_p : ℝ) ^ 2 * (3 * lg) ^ 8) :=
        mul_le_mul hB_R hCmax_R (by positivity) (by positivity)
      have h2 : (7 * lg) * (36 * (C_p : ℝ) ^ 2 * (3 * lg) ^ 8) = 7 * 36 * 3 ^ 8 * (C_p : ℝ) ^ 2 * lg ^ 9 := by ring
      have h3 : (C_p : ℝ) ^ 2 ≤ ((C_p : ℝ) + 1) ^ 2 := by
        have hcp0 : (0 : ℝ) ≤ (C_p : ℝ) := Nat.cast_nonneg C_p
        nlinarith only [hcp0]
      have hlg9 : lg ^ 9 ≤ lg ^ 15 := hlg_pow 9 15 (by omega)
      have h1_le15 : (1 : ℝ) ≤ ((C_p : ℝ) + 1) ^ 2 * lg ^ 15 := by
        have hcp1 : (1 : ℝ) ≤ ((C_p : ℝ) + 1) ^ 2 := by
          have hcp0 : (0 : ℝ) ≤ (C_p : ℝ) := Nat.cast_nonneg C_p
          nlinarith only [hcp0]
        have hl15 : (1 : ℝ) ≤ lg ^ 15 := one_le_pow₀ hlg1
        exact one_le_mul_of_one_le_of_one_le hcp1 hl15
      have hbc : (B : ℝ) * ((2 ^ M_p * 2 ^ M_p : ℕ) : ℝ) + 1 ≤ 2 * 10 ^ 6 * ((C_p : ℝ) + 1) ^ 2 * lg ^ 15 := by
        have h17 : (7 * 36 * 3 ^ 8 : ℝ) ≤ 2 * 10 ^ 6 - 1 := by norm_num
        have hmul1 : 7 * 36 * 3 ^ 8 * (C_p : ℝ) ^ 2 * lg ^ 9 ≤ (2 * 10 ^ 6 - 1) * ((C_p : ℝ) + 1) ^ 2 * lg ^ 15 := by
          gcongr
        linarith only [h1, h2, hmul1, h1_le15]
      have hmul2 := mul_le_mul hRounds_R hbc (by positivity) (by positivity)
      calc ((Nat.log 4 (n * n * K + 1) + 1 : ℕ) : ℝ) * ((B : ℝ) * ((2 ^ M_p * 2 ^ M_p : ℕ) : ℝ) + 1)
          ≤ (11 * lg) * (2 * 10 ^ 6 * ((C_p : ℝ) + 1) ^ 2 * lg ^ 15) := hmul2
        _ = 22 * 10 ^ 6 * ((C_p : ℝ) + 1) ^ 2 * lg ^ 16 := by ring
        _ ≤ cLog * lg ^ 16 := by
            rw [hcLog]
            have hnn : (0 : ℝ) ≤ ((C_p : ℝ) + 1) ^ 2 * lg ^ 16 := by positivity
            nlinarith only [hnn]
    -- Bound the recovery loop steps
    have hRec_tot : (srOracleFreeRecoverySteps (Nat.log 4 (n * n * K + 1) + 1) T_tal n L B (2 ^ M_p * 2 ^ M_p) M_p K (n * n) : ℝ) ≤
        lg ^ 16 * (C_bins' * lg ^ K_B * (n : ℝ) ^ E +
          C_deb' * lg ^ K_D * (n : ℝ) ^ (E + ε / 2) +
          C_rec' * (n : ℝ) ^ E) := by
      have hcp0 : (0 : ℝ) ≤ (C_p : ℝ) := Nat.cast_nonneg C_p
      have hcp_le : (C_p : ℝ) ≤ ((C_p : ℝ) + 1) ^ 2 := by nlinarith only [hcp0]
      have hcp2_le : (C_p : ℝ) ^ 2 ≤ ((C_p : ℝ) + 1) ^ 2 := by nlinarith only [hcp0]
      have h1cp : (1 : ℝ) ≤ ((C_p : ℝ) + 1) ^ 2 := by nlinarith only [hcp0]
      have hnML : (n : ℝ) * ((M_p : ℝ) + (L : ℝ) + 2) ≤ (n : ℝ) ^ E := by
        have h1 : (M_p : ℝ) + (L : ℝ) + 2 ≤ 10 ^ 6 * ((C_p : ℝ) + 1) ^ 2 * lg ^ 16 := by
          have hlg4 : lg ^ 4 ≤ lg ^ 16 := hlg_pow 4 16 (by omega)
          have hlg1' : lg ≤ lg ^ 16 := by simpa using hlg_pow 1 16 (by omega)
          have h1_16 : (1 : ℝ) ≤ lg ^ 16 := one_le_pow₀ hlg1
          have h34 : (3 * lg) ^ 4 = 81 * lg ^ 4 := by ring
          have hMp_le' : (M_p : ℝ) ≤ 486 * ((C_p : ℝ) + 1) ^ 2 * lg ^ 16 := by
            rw [h34] at hMp_R
            have h1' : 6 * (C_p : ℝ) * (81 * lg ^ 4) = 486 * (C_p : ℝ) * lg ^ 4 := by ring
            rw [h1'] at hMp_R
            have h2' : 486 * (C_p : ℝ) * lg ^ 4 ≤ 486 * ((C_p : ℝ) + 1) ^ 2 * lg ^ 16 := by gcongr
            linarith only [hMp_R, h2']
          have hL_le' : (L : ℝ) ≤ 3 * ((C_p : ℝ) + 1) ^ 2 * lg ^ 16 := by
            have : 3 * lg ≤ 3 * ((C_p : ℝ) + 1) ^ 2 * lg ^ 16 := by
              have h := one_le_mul_of_one_le_of_one_le h1cp (le_refl (1 : ℝ))
              have h' : lg ≤ ((C_p : ℝ) + 1) ^ 2 * lg ^ 16 := by
                calc lg ≤ 1 * lg ^ 16 := by linarith only [hlg1']
                  _ ≤ ((C_p : ℝ) + 1) ^ 2 * lg ^ 16 := mul_le_mul_of_nonneg_right h1cp (by positivity)
              linarith only [h']
            linarith only [hL_R, this]
          have h2_le' : (2 : ℝ) ≤ 2 * ((C_p : ℝ) + 1) ^ 2 * lg ^ 16 := by
            have := one_le_mul_of_one_le_of_one_le h1cp h1_16; linarith only [this]
          linarith only [hMp_le', hL_le', h2_le', h1_16, h1cp]
        have h2 : (M_p : ℝ) + (L : ℝ) + 2 ≤ (n : ℝ) ^ (E - 2) := le_trans h1 hnL2
        have h3 : (n : ℝ) * (n : ℝ) ^ (E - 2) ≤ (n : ℝ) ^ E := by
          have hn_le_n2 : (n : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
            conv_lhs => rw [← Real.rpow_one (n : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le hnR1 (by norm_num)
          have hadd : (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (E - 2) = (n : ℝ) ^ E := by
            rw [← Real.rpow_add hnR_pos]; congr 1; ring
          calc (n : ℝ) * (n : ℝ) ^ (E - 2)
              ≤ (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (E - 2) := mul_le_mul_of_nonneg_right hn_le_n2 (Real.rpow_nonneg hnR_pos.le _)
            _ = (n : ℝ) ^ E := hadd
        exact le_trans (mul_le_mul_of_nonneg_left h2 hnR_pos.le) h3
      have hcand_le : (srOracleFreeCandStep T_tal n L M_p (n * n * K) (n * n) B + 120 : ℝ) ≤
          (T_tal : ℝ) + 1000 * (n : ℝ) ^ E := by
        unfold srOracleFreeCandStep
        push_cast at hnnK_R hnn2B_R ⊢
        linarith only [hnML, hnnK_R, hnn2B_R, h1_le_Ec]
      have hC_le_Ec : ((2 ^ M_p * 2 ^ M_p : ℕ) : ℝ) ≤ (n : ℝ) ^ E := by
        have h1 : 36 * (C_p : ℝ) ^ 2 * (3 * lg) ^ 8 ≤ 10 ^ 6 * ((C_p : ℝ) + 1) ^ 2 * lg ^ 16 := by
          have h38 : (3 * lg) ^ 8 = 6561 * lg ^ 8 := by ring
          have hlg8 : lg ^ 8 ≤ lg ^ 16 := hlg_pow 8 16 (by omega)
          rw [h38]
          calc 36 * (C_p : ℝ) ^ 2 * (6561 * lg ^ 8) = 236196 * (C_p : ℝ) ^ 2 * lg ^ 8 := by ring
            _ ≤ 10 ^ 6 * ((C_p : ℝ) + 1) ^ 2 * lg ^ 16 := by
              have h236 : (236196 : ℝ) ≤ 10 ^ 6 := by norm_num
              exact mul_le_mul (mul_le_mul h236 hcp2_le (by positivity) (by positivity)) hlg8 (by positivity) (by positivity)
        have h2 : ((2 ^ M_p * 2 ^ M_p : ℕ) : ℝ) ≤ (n : ℝ) ^ (E - 2) := le_trans (le_trans hCmax_R h1) hnL2
        exact le_trans h2 (Real.rpow_le_rpow_of_exponent_le hnR1 (by linarith))
      have hL_le_Ec : (L : ℝ) ≤ (n : ℝ) ^ E := by
        have h1 : L ≤ n + 1 := by dsimp only [L]; have := Nat.log2_le_self n; omega
        have h2 : (L : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast h1
        have h3 : (n : ℝ) + 1 ≤ (n : ℝ) ^ (2 : ℝ) := by
          rw [Real.rpow_two]; have h64 : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn64
          nlinarith only [h64]
        exact le_trans (le_trans h2 h3) (Real.rpow_le_rpow_of_exponent_le hnR1 hceil_ge2)
      have hn_le_Ec : (n : ℝ) ≤ (n : ℝ) ^ E := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnR1 (by linarith : (1 : ℝ) ≤ E)
      have hB_le_Ec : (B : ℝ) ≤ (n : ℝ) ^ E := by
        have h1 : B ≤ n + 5 := by have := Nat.log2_le_self n; omega
        have h2 : (B : ℝ) ≤ (n : ℝ) + 5 := by exact_mod_cast h1
        have h3 : (n : ℝ) + 5 ≤ (n : ℝ) ^ (2 : ℝ) := by
          rw [Real.rpow_two]; have h64 : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn64
          nlinarith only [h64]
        exact le_trans (le_trans h2 h3) (Real.rpow_le_rpow_of_exponent_le hnR1 hceil_ge2)
      have hbit_le : (srOracleFreeBitSelectSteps T_tal n L B (2 ^ M_p * 2 ^ M_p) M_p (n * n * K) (n * n) : ℝ) ≤
          ((B : ℝ) * ((2 ^ M_p * 2 ^ M_p : ℕ) : ℝ) + 1) * ((T_tal : ℝ) + 2000 * (n : ℝ) ^ E) := by
        unfold srOracleFreeBitSelectSteps
        push_cast
        have hC1 : (1 : ℝ) ≤ ((2 ^ M_p * 2 ^ M_p : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos (Nat.two_pow_pos M_p) (Nat.two_pow_pos M_p)
        have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by dsimp only [B]; omega : 1 ≤ B)
        have hT0 : (0 : ℝ) ≤ (T_tal : ℝ) := Nat.cast_nonneg _
        have hmul_c := mul_le_mul_of_nonneg_left hcand_le (by positivity : (0 : ℝ) ≤ ((2 ^ M_p * 2 ^ M_p : ℕ) : ℝ))
        have hinner : ((2 ^ M_p * 2 ^ M_p : ℕ) : ℝ) * (srOracleFreeCandStep T_tal n L M_p (n * n * K) (n * n) B + 120 : ℝ) +
            30 * ((2 ^ M_p * 2 ^ M_p : ℕ) : ℝ) + 220 * ((n : ℝ) * ((M_p : ℝ) + (L : ℝ) + 2) + 1) + 200 ≤
            ((2 ^ M_p * 2 ^ M_p : ℕ) : ℝ) * ((T_tal : ℝ) + 1800 * (n : ℝ) ^ E) := by
          have h1 : (n : ℝ) ^ E ≤ ((2 ^ M_p * 2 ^ M_p : ℕ) : ℝ) * (n : ℝ) ^ E :=
            le_mul_of_one_le_left (by positivity) hC1
          have h2 : ((2 ^ M_p * 2 ^ M_p : ℕ) : ℝ) ≤ ((2 ^ M_p * 2 ^ M_p : ℕ) : ℝ) * (n : ℝ) ^ E :=
            le_mul_of_one_le_right (by positivity) h1_le_Ec
          linarith only [hmul_c, hnML, h1, h2, h1_le_Ec]
        have hmul_b := mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ (B : ℝ))
        have htail : 30 * ((L : ℝ) + (n : ℝ) + 2) ≤ 200 * (n : ℝ) ^ E := by
          linarith only [hL_le_Ec, hn_le_Ec, h1_le_Ec]
        have hbc1 : (B : ℝ) * ((2 ^ M_p * 2 ^ M_p : ℕ) : ℝ) * (1800 * (n : ℝ) ^ E) + 200 * (n : ℝ) ^ E ≤
            ((B : ℝ) * ((2 ^ M_p * 2 ^ M_p : ℕ) : ℝ) + 1) * (2000 * (n : ℝ) ^ E) := by
          have hnn : (0 : ℝ) ≤ (B : ℝ) * ((2 ^ M_p * 2 ^ M_p : ℕ) : ℝ) * (n : ℝ) ^ E := by positivity
          linarith only [hnn, h1_le_Ec]
        have hTle : (B : ℝ) * ((2 ^ M_p * 2 ^ M_p : ℕ) : ℝ) * (T_tal : ℝ) ≤
            ((B : ℝ) * ((2 ^ M_p * 2 ^ M_p : ℕ) : ℝ) + 1) * (T_tal : ℝ) := by linarith only [hT0]
        push_cast at hmul_b hbc1 hTle ⊢
        linarith only [hmul_b, htail, hbc1, hTle]
      have hround_inner :
          (srOracleFreeBitSelectSteps T_tal n L B (2 ^ M_p * 2 ^ M_p) M_p (n * n * K) (n * n) : ℝ) +
          (T_tal : ℝ) + 75 * (((n * n * K : ℕ) : ℝ) + 1) + 80 * (((n * n * 2 ^ B : ℕ) : ℝ) + 1) + 120 ≤
          ((B : ℝ) * ((2 ^ M_p * 2 ^ M_p : ℕ) : ℝ) + 1) * (2 * (T_tal : ℝ) + 2500 * (n : ℝ) ^ E) := by
        have hB1 : (1 : ℝ) ≤ (B : ℝ) * ((2 ^ M_p * 2 ^ M_p : ℕ) : ℝ) + 1 := by
          have : (0 : ℝ) ≤ (B : ℝ) * ((2 ^ M_p * 2 ^ M_p : ℕ) : ℝ) := by positivity
          linarith only [this]
        have hT0 : (0 : ℝ) ≤ (T_tal : ℝ) := Nat.cast_nonneg _
        have h1 : (T_tal : ℝ) ≤ ((B : ℝ) * ((2 ^ M_p * 2 ^ M_p : ℕ) : ℝ) + 1) * (T_tal : ℝ) :=
          le_mul_of_one_le_left hT0 hB1
        have h2 : 500 * (n : ℝ) ^ E ≤ ((B : ℝ) * ((2 ^ M_p * 2 ^ M_p : ℕ) : ℝ) + 1) * (500 * (n : ℝ) ^ E) :=
          le_mul_of_one_le_left (by positivity) hB1
        linarith only [hbit_le, hnnK_R, hnn2B_R, h1_le_Ec, h1, h2]
      have hmul_r := mul_le_mul_of_nonneg_left hround_inner
        (by positivity : (0 : ℝ) ≤ ((Nat.log 4 (n * n * K + 1) + 1 : ℕ) : ℝ))
      have hmul_tot : ((Nat.log 4 (n * n * K + 1) + 1 : ℕ) : ℝ) *
          (((B : ℝ) * ((2 ^ M_p * 2 ^ M_p : ℕ) : ℝ) + 1) * (2 * (T_tal : ℝ) + 2500 * (n : ℝ) ^ E)) ≤
          (cLog * lg ^ 16) * (2 * (T_tal : ℝ) + 2500 * (n : ℝ) ^ E) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hrec_mult (by positivity)
      have htail_r : 25 * (B : ℝ) + 40 ≤ 100 * (n : ℝ) ^ E := by linarith only [hB_le_Ec, h1_le_Ec]
      have htail_r2 : 100 * (n : ℝ) ^ E ≤ cLog * lg ^ 16 * (100 * (n : ℝ) ^ E) := by
        have hc1 : (1 : ℝ) ≤ cLog := by rw [hcLog]; linarith only [h1cp]
        have hlg16 : (1 : ℝ) ≤ lg ^ 16 := one_le_pow₀ hlg1
        exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hc1 hlg16)
      have hstep : (srOracleFreeRecoverySteps (Nat.log 4 (n * n * K + 1) + 1) T_tal n L B (2 ^ M_p * 2 ^ M_p) M_p K (n * n) : ℝ) ≤
          cLog * lg ^ 16 * (2 * (T_tal : ℝ) + 2600 * (n : ℝ) ^ E) := by
        unfold srOracleFreeRecoverySteps
        push_cast at hmul_r hmul_tot htail_r htail_r2 ⊢
        linarith only [hmul_r, hmul_tot, htail_r, htail_r2]
      have hstep2 : cLog * lg ^ 16 * (2 * (T_tal : ℝ) + 2600 * (n : ℝ) ^ E) ≤
          lg ^ 16 * (C_bins' * lg ^ K_B * (n : ℝ) ^ E +
            C_deb' * lg ^ K_D * (n : ℝ) ^ (E + ε / 2) +
            C_rec' * (n : ℝ) ^ E) := by
        have h1 : 2 * (T_tal : ℝ) + 2600 * (n : ℝ) ^ E ≤
            2 * (C_bins + C_plan) * lg ^ K_B * (n : ℝ) ^ E +
            2 * C_deb * lg ^ K_D * (n : ℝ) ^ (E + ε / 2) +
            10000 * (n : ℝ) ^ E := by linarith only [hTtal_R, h1_le_Ec]
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hcLog0 (by positivity) : (0 : ℝ) ≤ cLog * lg ^ 16)
        have h3 : cLog * lg ^ 16 * (2 * (C_bins + C_plan) * lg ^ K_B * (n : ℝ) ^ E +
            2 * C_deb * lg ^ K_D * (n : ℝ) ^ (E + ε / 2) +
            10000 * (n : ℝ) ^ E) =
            lg ^ 16 * (C_bins' * lg ^ K_B * (n : ℝ) ^ E +
              C_deb' * lg ^ K_D * (n : ℝ) ^ (E + ε / 2) +
              C_rec' * (n : ℝ) ^ E) := by
          rw [hCb', hCd', hCr']; ring
        exact h2.trans_eq h3
      exact le_trans hstep hstep2
    -- Bound all remaining O(n^2 + polylog n + n^2 K) setup/decode steps by 1000 * n^E
    have hSetup_le :
        (srDivNatSteps (Nat.log2 n * kThreshNum) 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 + srPow2ScalarSteps ((Nat.log2 n * kThreshNum) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) +
         srLog2Steps (8 * K) + srPow2ScalarSteps B + srLog2Steps L +
         srLog2Steps (C_p * L ^ 3 * (Nat.log2 L + 2)) + srPow2ScalarSteps M_p + srPow2ScalarSteps L +
         srMaskRootTSteps n + srBuildRootReadsSteps n (n * n) + srBuildReadIdxSteps n (n * n) +
         srBuildPrimeCandsSteps M_p + srKnownToSubSolsSteps (n * n * K) + 2000 : ℝ) ≤
        5000 * (n : ℝ) ^ E := by
      have hcp0 : (0 : ℝ) ≤ (C_p : ℝ) := Nat.cast_nonneg C_p
      have hcp2_le : (C_p : ℝ) ^ 2 ≤ ((C_p : ℝ) + 1) ^ 2 := by nlinarith only [hcp0]
      have hC_le_Ec : ((2 ^ M_p * 2 ^ M_p : ℕ) : ℝ) ≤ (n : ℝ) ^ E := by
        have h1 : 36 * (C_p : ℝ) ^ 2 * (3 * lg) ^ 8 ≤ 10 ^ 6 * ((C_p : ℝ) + 1) ^ 2 * lg ^ 16 := by
          have h38 : (3 * lg) ^ 8 = 6561 * lg ^ 8 := by ring
          have hlg8 : lg ^ 8 ≤ lg ^ 16 := hlg_pow 8 16 (by omega)
          rw [h38]
          calc 36 * (C_p : ℝ) ^ 2 * (6561 * lg ^ 8) = 236196 * (C_p : ℝ) ^ 2 * lg ^ 8 := by ring
            _ ≤ 10 ^ 6 * ((C_p : ℝ) + 1) ^ 2 * lg ^ 16 := by
              have h236 : (236196 : ℝ) ≤ 10 ^ 6 := by norm_num
              exact mul_le_mul (mul_le_mul h236 hcp2_le (by positivity) (by positivity)) hlg8 (by positivity) (by positivity)
        exact le_trans (le_trans (le_trans hCmax_R h1) hnL2) (Real.rpow_le_rpow_of_exponent_le hnR1 (by linarith))
      have h2Mp_le_Ec : ((2 ^ M_p : ℕ) : ℝ) ≤ (n : ℝ) ^ E :=
        le_trans (by exact_mod_cast Nat.le_mul_of_pos_right (2 ^ M_p) (Nat.two_pow_pos M_p)) hC_le_Ec
      have hMp_le_Ec : (M_p : ℝ) ≤ (n : ℝ) ^ E :=
        le_trans (by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self) h2Mp_le_Ec
      have hn_le_Ec : (n : ℝ) ≤ (n : ℝ) ^ E := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnR1 (by linarith : (1 : ℝ) ≤ E)
      have hlogn_le : (Nat.log2 n : ℝ) ≤ (n : ℝ) ^ E :=
        le_trans (by exact_mod_cast Nat.log2_le_self n) hn_le_Ec
      have hL_le_Ec : (L : ℝ) ≤ 2 * (n : ℝ) ^ E := by dsimp only [L]; push_cast; linarith only [hlogn_le, h1_le_Ec]
      have hB_le_Ec : (B : ℝ) ≤ 6 * (n : ℝ) ^ E := by
        have h1 : (B : ℝ) ≤ (Nat.log2 n : ℝ) + 5 := by exact_mod_cast hB_le
        linarith only [h1, hlogn_le, h1_le_Ec]
      have hdiv_nat : (Nat.log2 n * kThreshNum) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ≤ Nat.log2 n :=
        Nat.div_le_of_le_mul (by
          have hfk : kThreshNum ≤ 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := le_trans hk_hi.le (by norm_num)
          calc Nat.log2 n * kThreshNum ≤ Nat.log2 n * 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := Nat.mul_le_mul_left _ hfk
            _ = 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * Nat.log2 n := by ring)
      have hdiv_le : (srDivNatSteps (Nat.log2 n * kThreshNum) 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ 100 * (n : ℝ) ^ E := by
        unfold srDivNatSteps
        have h2 : (((Nat.log2 n * kThreshNum) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℕ) : ℝ) ≤ (Nat.log2 n : ℝ) := Nat.cast_le.mpr hdiv_nat
        push_cast; linarith only [h2, hlogn_le, h1_le_Ec]
      have hpow_le : (srPow2ScalarSteps ((Nat.log2 n * kThreshNum) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : ℝ) ≤ 100 * (n : ℝ) ^ E := by
        unfold srPow2ScalarSteps
        have h2 : (((Nat.log2 n * kThreshNum) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℕ) : ℝ) ≤ (Nat.log2 n : ℝ) := Nat.cast_le.mpr hdiv_nat
        push_cast; linarith only [h2, hlogn_le, h1_le_Ec]
      have hlog8K_le : (srLog2Steps (8 * K) : ℝ) ≤ 250 * (n : ℝ) ^ E := by
        unfold srLog2Steps
        have h1 : Nat.log2 (8 * K) ≤ B := by dsimp only [B]; omega
        have h2 : (Nat.log2 (8 * K) : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr h1
        push_cast; linarith only [h2, hB_le_Ec, h1_le_Ec]
      have hlogX_le : (srLog2Steps (C_p * L ^ 3 * (Nat.log2 L + 2)) : ℝ) ≤ 100 * (n : ℝ) ^ E := by
        unfold srLog2Steps
        have h1 : Nat.log2 (C_p * L ^ 3 * (Nat.log2 L + 2)) ≤ M_p := by unfold M_p srPrimeExpOf; omega
        have h2 : (Nat.log2 (C_p * L ^ 3 * (Nat.log2 L + 2)) : ℝ) ≤ (M_p : ℝ) := Nat.cast_le.mpr h1
        push_cast; linarith only [h2, hMp_le_Ec, h1_le_Ec]
      have hsieve_le : (srBuildPrimeCandsSteps M_p : ℝ) ≤ 400 * (n : ℝ) ^ E := by
        unfold srBuildPrimeCandsSteps sieveTime
        have h1 : (2 ^ M_p - 1) * (Nat.log 2 (2 ^ M_p - 1) + 5) ≤ 2 ^ M_p * 2 ^ M_p + 5 * 2 ^ M_p := by
          have ha : 2 ^ M_p - 1 ≤ 2 ^ M_p := Nat.sub_le _ 1
          have hb : Nat.log 2 (2 ^ M_p - 1) ≤ 2 ^ M_p := le_trans (Nat.log_le_self 2 _) ha
          calc (2 ^ M_p - 1) * (Nat.log 2 (2 ^ M_p - 1) + 5)
              ≤ 2 ^ M_p * (2 ^ M_p + 5) := Nat.mul_le_mul ha (by omega)
            _ = 2 ^ M_p * 2 ^ M_p + 5 * 2 ^ M_p := by ring
        have h2 : (((2 ^ M_p - 1) * (Nat.log 2 (2 ^ M_p - 1) + 5) : ℕ) : ℝ) ≤
            ((2 ^ M_p * 2 ^ M_p + 5 * 2 ^ M_p : ℕ) : ℝ) := Nat.cast_le.mpr h1
        have h3 : (15 * (2 ^ M_p - 1) * (Nat.log 2 (2 ^ M_p - 1) + 5) : ℕ) =
            15 * ((2 ^ M_p - 1) * (Nat.log 2 (2 ^ M_p - 1) + 5)) := by ring
        rw [h3]
        push_cast at h2 hC_le_Ec h2Mp_le_Ec ⊢
        linarith only [h2, hC_le_Ec, h2Mp_le_Ec, hMp_le_Ec, h1_le_Ec]
      have hpB_le : (srPow2ScalarSteps B : ℝ) ≤ 300 * (n : ℝ) ^ E := by
        unfold srPow2ScalarSteps; push_cast; linarith only [hB_le_Ec, h1_le_Ec]
      have hlL_le : (srLog2Steps L : ℝ) ≤ 100 * (n : ℝ) ^ E := by
        unfold srLog2Steps
        have hlogL_le : (Nat.log2 L : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (Nat.log2_le_self L)
        push_cast; linarith only [hlogL_le, hL_le_Ec, h1_le_Ec]
      have hpMp_le : (srPow2ScalarSteps M_p : ℝ) ≤ 100 * (n : ℝ) ^ E := by
        unfold srPow2ScalarSteps; push_cast; linarith only [hMp_le_Ec, h1_le_Ec]
      have hpL_le : (srPow2ScalarSteps L : ℝ) ≤ 100 * (n : ℝ) ^ E := by
        unfold srPow2ScalarSteps; push_cast; linarith only [hL_le_Ec, h1_le_Ec]
      have hmask_le : (srMaskRootTSteps n : ℝ) ≤ 200 * (n : ℝ) ^ E := by
        unfold srMaskRootTSteps; push_cast at hnn_R ⊢; linarith only [hnn_R, hn_le_Ec, h1_le_Ec]
      have hreads_le : (srBuildRootReadsSteps n (n * n) : ℝ) ≤ 200 * (n : ℝ) ^ E := by
        unfold srBuildRootReadsSteps; push_cast at hnn_R ⊢; linarith only [hnn_R, hn_le_Ec, h1_le_Ec]
      have hidx_le : (srBuildReadIdxSteps n (n * n) : ℝ) ≤ 200 * (n : ℝ) ^ E := by
        unfold srBuildReadIdxSteps; push_cast at hnn_R ⊢; linarith only [hnn_R, h1_le_Ec]
      have hknown_le : (srKnownToSubSolsSteps (n * n * K) : ℝ) ≤ 200 * (n : ℝ) ^ E := by
        unfold srKnownToSubSolsSteps; push_cast at hnnK_R ⊢; linarith only [hnnK_R, h1_le_Ec]
      calc _ ≤ 100 * (n : ℝ) ^ E + 100 * (n : ℝ) ^ E + 250 * (n : ℝ) ^ E + 300 * (n : ℝ) ^ E +
          100 * (n : ℝ) ^ E + 100 * (n : ℝ) ^ E + 100 * (n : ℝ) ^ E + 100 * (n : ℝ) ^ E +
          200 * (n : ℝ) ^ E + 200 * (n : ℝ) ^ E + 200 * (n : ℝ) ^ E + 400 * (n : ℝ) ^ E +
          200 * (n : ℝ) ^ E + 2000 := by gcongr
        _ ≤ 5000 * (n : ℝ) ^ E := by linarith only [h1_le_Ec]
    have hcomb : C_hist' * (n : ℝ) ^ E +
        lg ^ 16 * (C_bins' * lg ^ K_B * (n : ℝ) ^ E +
          C_deb' * lg ^ K_D * (n : ℝ) ^ (E + ε / 2) +
          C_rec' * (n : ℝ) ^ E) ≤ C_tot * (n : ℝ) ^ (E + ε) := hnTot
    push_cast at hHist_tot hRec_tot hSetup_le ⊢
    linarith only [hHist_tot, hRec_tot, hSetup_le, hcomb, hEc_le_Ee]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W10: the fast root solver from a 2.8532298 planner factory (`ModSr2RootSolver`)

Route A, at order `w`:
* correctness: `srRootPrimarySolve_spec` (ModSrRootPrimaryPlanTopEnds) for the window-generic
  core `SrRootPrimaryPlanCore`. A `SrRootPrimaryPlanFactory2` maps into it with window
  `srQWinLo2` (`SrRootPrimaryPlanFactory2.toCore`). The need `srFullListNeed2` dominates
  `srFullListNeed` (`sr2rs_fullNeed_ok`). All `K` are covered: `K = 0`, the `K > K_thresh`
  fallback `srRootDirectFallbackBody`, and the fast path;
* rate: `sr2rs_solveSteps_rate_le` (ModSr2RootSolverRate) at `p = srP2`, `E = srCeilExp2`.
  The plan-time polylog `K_P` is merged with the bins polylog `K_B`.

The mask adapter (W8) is not used here. It lives inside the factory, around the child calls of
the debits. The unsatisfiable total `readIdx` of `srRootAccumToQ_ends` is not used either.
-/

namespace APSPResearch.Modular.SharedRows

open Light Filter

/-- The core of a 2.8532298 factory: window `srQWinLo2`. -/
def SrRootPrimaryPlanFactory2.toCore {ε : ℝ} (F : SrRootPrimaryPlanFactory2 ε) :
    SrRootPrimaryPlanCore where
  N0 := F.N0
  M := F.M
  kThreshNum := F.kThreshNum
  P_plan := F.P_plan
  iPlan := F.iPlan
  iBins := F.iBins
  iDebits := F.iDebits
  tPlan := F.tPlan
  tBins := F.tBins
  tDebits := F.tDebits
  planNeed := F.planNeed
  win := fun n q => srQWinLo2 n ≤ q ∧ q ≤ 16 * srQWinLo2 n
  hN0 := F.hN0
  hkThresh_hi := F.hkThresh_hi
  hPlanSpec := fun Rext lim dp x w fr μ μ1 μ2 csr R B ctx a1 a2 a3 a4 a5 a6 a7 rb ri rd ts tO
      hpre hq hN hwin => F.hPlanSpec Rext lim dp x w fr μ μ1 μ2 csr R B ctx a1 a2 a3 a4 a5 a6 a7
        rb ri rd ts tO hpre hq hN hwin.1 hwin.2

/-- The retargeted need `srFullListNeed2` (wider word term) dominates `srFullListNeed`. -/
theorem sr2rs_fullNeed_ok {N0 M : ℕ} {solveNeed : List ℕ → Need} {ps : List ℕ}
    {lim : Limits} {fr dp : ℕ} (h : (srFullListNeed2 N0 M solveNeed ps).Ok lim fr dp) :
    (srFullListNeed N0 M solveNeed ps).Ok lim fr dp := by
  refine h.mono ?_ le_rfl le_rfl
  simp only [srFullListNeed, srFullListNeed2]
  omega

theorem sr2rs_p_pos : (0 : ℝ) < ((srP2 : ℚ) : ℝ) := by rw [srP2_real]; norm_num

theorem sr2rs_p_le_one : ((srP2 : ℚ) : ℝ) ≤ 1 := by rw [srP2_real]; norm_num

theorem sr2rs_two_add_p_le : 2 + ((srP2 : ℚ) : ℝ) ≤ srCeilExp2 := srCeilExp2_lower.2.1
theorem sr2rs_three_sub_p_lt : 3 - ((srP2 : ℚ) : ℝ) < srCeilExp2 := srCeilExp2_lower.1
theorem sr2rs_hist_exp_lt : 9 / 4 + ((srP2 : ℚ) : ℝ) < srCeilExp2 := srCeilExp2_lower.2.2.1

/-- `kThreshNum / 10^98 > 1 − srP2` from the factory's `68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 < kThreshNum`. -/
theorem sr2rs_kThresh_gt {kThreshNum : ℕ} (hk : 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 < kThreshNum) :
    1 - ((srP2 : ℚ) : ℝ) < (kThreshNum : ℝ) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  have hR : (68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) < (kThreshNum : ℝ) := by exact_mod_cast hk
  rw [srP2_real]
  rw [lt_div_iff₀ (by norm_num)]
  linarith

/-- The factory rates, with the plan polylog merged into one exponent `K_P + K_B`. -/
theorem sr2rs_factory_rate {ε : ℝ} (F : SrRootPrimaryPlanFactory2 ε) :
    ∃ (C_bins C_deb C_plan : ℝ) (K_B K_D : ℕ),
      0 ≤ C_bins ∧ 0 ≤ C_deb ∧ 0 ≤ C_plan ∧
      ∀ᶠ n : ℕ in atTop, ∀ q K : ℕ,
        (n : ℝ) ^ ((srP2 : ℚ) : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ 4 * (n : ℝ) ^ ((srP2 : ℚ) : ℝ) →
        1 ≤ K → K ≤ 2 ^ ((Nat.log2 n * F.kThreshNum) / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) →
        (F.tPlan n q K : ℝ) ≤ C_plan * (Real.log n + 1) ^ K_B * (n : ℝ) ^ srCeilExp2 ∧
        (F.tBins n q K : ℝ) ≤ C_bins * (Real.log n + 1) ^ K_B * (n : ℝ) ^ srCeilExp2 ∧
        (F.tDebits n q K : ℝ) ≤ C_deb * (Real.log n + 1) ^ K_D * (n : ℝ) ^ (srCeilExp2 + ε / 2) := by
  obtain ⟨C_bins, C_deb, C_plan, K_B, K_D, K_P, hCb, hCd, hCp, hev⟩ := F.hRate
  refine ⟨C_bins, C_deb, C_plan, K_P + K_B, K_D, hCb, hCd, hCp, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1 q K h1 h2 h3 h4
  obtain ⟨hP, hB, hD⟩ := hn q K h1 h2 h3 h4
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hlg1 : (1 : ℝ) ≤ Real.log n + 1 := by linarith [Real.log_nonneg hnR1]
  have hE0 : (0 : ℝ) ≤ (n : ℝ) ^ srCeilExp2 := Real.rpow_nonneg (by linarith) _
  have hP' : (Real.log n + 1) ^ K_P ≤ (Real.log n + 1) ^ (K_P + K_B) :=
    pow_le_pow_right₀ hlg1 (by omega)
  have hB' : (Real.log n + 1) ^ K_B ≤ (Real.log n + 1) ^ (K_P + K_B) :=
    pow_le_pow_right₀ hlg1 (by omega)
  refine ⟨le_trans hP ?_, le_trans hB ?_, hD⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP' hCp) hE0
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB' hCb) hE0

/-- **W10 (root solve driver at 2.8532298).** -/
theorem sr2sk_rootSolver_of_planFactory_done : stub_pi% @sr2sk_rootSolver_of_planFactory.stmt := by
  intro hF ε hε
  obtain ⟨F⟩ := hF ε hε
  obtain ⟨C_p, hCp, hPwin⟩ := sr_exists_prime_exp
  obtain ⟨P_hist, iHist, T_hist, need_hist, C_hist, hHistSol, hHistPoly, hCh, hHistRate⟩ :=
    sr2rs_hist_rate sr2rs_p_pos.le sr2rs_p_le_one sr2rs_hist_exp_lt
  obtain ⟨C_bins, C_deb, C_plan, K_B, K_D, hCb, hCd, hCpl, hFrate⟩ := sr2rs_factory_rate F
  refine ⟨max F.N0 (2 ^ 40), F.M,
    srRootPrimarySolveProg C_p F.kThreshNum F.P_plan P_hist F.iPlan F.iBins F.iDebits iHist,
    (Program.behind F.P_plan P_hist).length + 30,
    srRootPrimarySolveSteps C_p F.kThreshNum T_hist F.tPlan F.tBins F.tDebits,
    srRootPrimarySolveNeed C_p F.kThreshNum need_hist F.planNeed,
    F.hM, srRootPrimarySolveNeed_poly hCp hHistPoly F.hPoly, ?_, ?_⟩
  · intro R lim dp x w fr μ μ1 hpre hq hnN0 hqLo hqHi hok _ _ _ _ _ _ _ _ _ _ _ hpres1 hcsr hparam
    exact srRootPrimarySolve_spec F.toCore hCp hPwin hHistSol R lim dp x w fr μ μ1 hpre hq hnN0
      ⟨hqLo, hqHi⟩ (sr2rs_fullNeed_ok hok) hpres1 hcsr hparam
  · intro κ
    exact sr2rs_solveSteps_rate_le hε sr2rs_p_pos sr2rs_two_add_p_le sr2rs_three_sub_p_lt
      (sr2rs_kThresh_gt F.hkThresh_lo) F.hkThresh_hi hCb hCd hCpl hFrate hCp hCh hHistRate κ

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
# Projected wFrame fit, part G: the `Sr2lvkpgiLim` block (`ModSr2LayVisKindProjRamFrFitG`)

Prefix `sr2lvkpaff`. `sr2lvkpaff_gilim`: the geometry-writer limits at the restricted space `Sp`
(`PB + np + XS ≤ Sp`, `Sp + XW ≤ lim.space`), as in `sr2lvkpef_fits` (EdFitF) with `XS`, `XW` =
`sr2lvkpefXS`, `sr2lvkpefXW` (the wFrame adds more space and words on top of these, so `Sp` is larger).
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 8000000 in
theorem sr2lvkpaff_gilim (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (numR nP : ℕ) (lim : Limits) (Sp PB FR : ℕ)
    (hXS : PB + (32 + 16 * L.nb) + sr2lvkpefXS L W η N es numR nP ≤ Sp)
    (hroom : Sp + sr2lvkpefXW L W η N es numR nP ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hFR : FR + 2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es ≤ PB + (32 + 16 * L.nb)) :
    Sr2lvkpgiLim { lim with space := Sp } L W η N es PB FR (PB + sr2lvkprpNp L.nb) := by
  have hnp : sr2lvkprpNp L.nb = 32 + 16 * L.nb := rfl
  rw [hnp]
  obtain ⟨XS, hXSd⟩ : ∃ x, x = sr2lvkpefXS L W η N es numR nP := ⟨_, rfl⟩
  obtain ⟨XW, hXW⟩ : ∃ x, x = sr2lvkpefXW L W η N es numR nP := ⟨_, rfl⟩
  have hPS := hXSd; have hPW := hXW
  unfold sr2lvkpefXS sr2lvkpefPS at hPS
  unfold sr2lvkpefXW sr2lvkpefPW at hPW
  rw [← hXSd] at hXS
  rw [← hXW] at hroom
  have hlen : sr2lvkpgiLen L W η N es = 11 + (2 * (2 ^ (sr2lvkpGd L W N es).nK *
      (sr2lvkpGd L W N es).NF) + 2 * (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpgiNO L W η N es)) +
      sr2lvkpgiW L W η N es + 2 ^ (sr2lvkpGd L W N es).nK * 2 ^ (sr2lvkpGd L W N es).nK * L.nb +
      (sr2lvkpruList L W).length + sr2lvkpraLen L.nb +
      ((sr2lvkpGd L W N es).Bt + 1) * ((sr2lvkpGd L W N es).Bt + 1) + sr2lvkpgiW L W η N es := rfl
  have hFO0 : (sr2lvkpPar L W η N es fun _ => 0).FO = (sr2lvkpefG0 L W η N es).FO := rfl
  have hBO : PB + (32 + 16 * L.nb) ≤ PB + (32 + 16 * L.nb) := le_rfl
  have hwd : ∀ x : ℕ, Sp + x ≤ lim.space → ((Sp : ℕ) : ℤ) + (x : ℤ) ≤ lim.word := fun x hx => by
    have := (Nat.cast_le (α := ℤ)).2 hx
    push_cast at this ⊢
    linarith
  have hXWe : sr2lvkpefPW (sr2lvkpaeWb L W η N es numR nP)
      (2 ^ (2 * sr2lvkpaeWb L W η N es numR nP + 2)) (2 ^ ((sr2lvkpGd L W N es).Bt + 1))
      (sr2lvkpGd L W N es).nc (sr2lvkpGd L W N es).Bt (2 ^ sr2lvkpgiYm L W) (2 ^ sr2lvkpgiAm L W)
      (2 ^ sr2lvkpgiW L W η N es) (2 ^ (sr2lvkpGd L W N es).nK) (sr2lvkpGd L W N es).nK
      (sr2lvkpruMax L W) = XW := hXW.symm
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := sr2lvkpef_PW_parts (sr2lvkpaeWb L W η N es numR nP)
      (2 ^ (2 * sr2lvkpaeWb L W η N es numR nP + 2)) (2 ^ ((sr2lvkpGd L W N es).Bt + 1))
      (sr2lvkpGd L W N es).nc (sr2lvkpGd L W N es).Bt (2 ^ sr2lvkpgiYm L W) (2 ^ sr2lvkpgiAm L W)
      (2 ^ sr2lvkpgiW L W η N es) (2 ^ (sr2lvkpGd L W N es).nK) (sr2lvkpGd L W N es).nK
      (sr2lvkpruMax L W)
  rw [hXWe] at w1 w2 w3 w4 w5 w6 w7
  clear hPW
  refine ⟨Or.inl hBO, Or.inl (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have hru : sr2lvkpruMax L W ≤ XW := by
      rw [hXW]; unfold sr2lvkpefXW sr2lvkpefPW; exact Nat.le_add_left _ _
    have := hwd (sr2lvkpruMax L W) (by omega)
    have h0 : (0 : ℤ) ≤ (Sp : ℤ) := Nat.cast_nonneg _
    linarith
  · have := hwd (2 * 2 ^ ((sr2lvkpGd L W N es).Bt + 1) +
      ((sr2lvkpGd L W N es).nc + 1) * (sr2lvkpGd L W N es).Bt + ((sr2lvkpGd L W N es).nc + 1) +
        1) (by omega)
    push_cast at this ⊢; linarith
  · have := hwd (2 * 2 ^ sr2lvkpgiYm L W) (by omega)
    push_cast at this ⊢; linarith
  · have := hwd (2 * 2 ^ sr2lvkpgiAm L W) (by omega)
    push_cast at this ⊢; linarith
  · have := hwd (2 ^ sr2lvkpgiW L W η N es) (by omega)
    push_cast at this ⊢; linarith
  · have := hwd (2 ^ (sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).nK + 1) (by omega)
    have h0 : (0 : ℤ) ≤ (Sp : ℤ) := Nat.cast_nonneg _
    push_cast at this ⊢; linarith

end APSPResearch.Modular.SharedRows

end
end

module

public import Mathlib
public import Mathlib.Tactic
public import Submission.M10
public import Submission.M11
public import Submission.M17
public import Submission.M32
public import Submission.M38
public import Submission.M4
public import Submission.M40
public import Submission.M50
public import Submission.M51
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


-- Base copy of `ModA1pNParts` (ModA* cut): only the declarations the ModSr2Assembly closure uses; `ModA1pNParts` itself is unchanged.

-- Base copy of `ModA1pHParts` (ModA* cut): only the declarations the ModSr2Assembly closure uses; `ModA1pHParts` itself is unchanged.

-- Base copy of `ModA1pHIDone` (ModA* cut): only the declarations the ModSr2Assembly closure uses; `ModA1pHIDone` itself is unchanged.

section

@[expose] public section


/-!
# ModA1pN: the native low-phase program, from relocatable modules

| module | spec | result | time |
|---|---|---|---|
| init (`SpecInit`) | constants, tables, env block, `P := G0` | `NStat` (ρ*, Q, η-bound, `A = 2(M0N+q+1)`, `B = G0 T`, …) | `TInit` |
| cost (`SpecCost`) | cost cell `l` of point `p` | `locG Pt lo p l` | `TCost p` |
| argmin (`SpecArg`) | `lo[p] :=` first argmin of the costs | `argminN` | `TArg` |
| update (`SpecUpd`) | the `P` table after step `p` | `updG Pt lo p` | `TUpd p` |

Helper modules (used inside cost/update, not by the composition): `SpecEdge` (`loadN`, the
edge load from the histogram cells) and `SpecDen` (`denN`).

Memory above the stage's free pointer `fr` (`NAd.ofFr`):
`lo` (`nPt` cells) at `fr` (written in place, the stage result), the env block (`envLen` cells), the
tables `iOf = u / Pn`, `poolOf = u % Pn`, `nameStart` (`Pn+1`), `nameList` (`n`), the cost cells
(`Q`), the order table (`nTup`), the `P` table (`nTup · etaB · 3`) and scratch (`scLen`).
-/

namespace APSPResearch
namespace Modular

noncomputable section

open Finset Light ModAphCore ModAphBands ModA1pLCore

/-! ## Addresses -/

/-- The addresses the procedures use. -/
structure NAd where
  xA : ℕ
  exA : ℕ
  eyA : ℕ
  ptA : ℕ
  runA : ℕ
  binA : ℕ
  rowA : ℕ
  rowPtsA : ℕ
  rowPtrA : ℕ
  exchA : ℕ
  pairPtrA : ℕ
  pairTupA : ℕ
  colA : ℕ
  histA : ℕ
  loA : ℕ
  eb : ℕ
  iOfA : ℕ
  poolOfA : ℕ
  nsA : ℕ
  nlA : ℕ
  costA : ℕ
  ordA : ℕ
  PA : ℕ
  scA : ℕ

/-- Length of the env block. -/
def envLen : ℕ := 48

/-- The size of the `P` table. -/
def nPtab (x : MomInst) (Λ : L1Layout) : ℕ := Λ.nTup * etaB x * 3

/-! ## Bounds -/

/-- Bound of the `P` table entries along a greedy run: `|Θ| G0 + G0 T + nPt |Θ|`. -/
def Pmax (x : MomInst) (Λ : L1Layout) : ℕ :=
  a1pLNTh x Λ * a1pLG0 x Λ + a1pLG0 x Λ * a1pLT x Λ + x.nPt * a1pLNTh x Λ

/-- Bound of numerators and denominators: `16 (n + w + 1)² (Q + 1)`. -/
def Kmax (x : MomInst) : ℕ := 16 * (x.L.n + x.w + 1) ^ 2 * (a1pLQ x + 1)

/-- **The word bound** granted to the modules (every value they form). -/
def Wn (x : MomInst) (Λ : L1Layout) : ℕ :=
  (64 * (a1pNA x Λ + a1pNB x Λ + 1) * (Pmax x Λ + 1) * Kmax x * (x.nPt + 1) * (etaB x + 1) *
    (x.L.n + 1) ^ 2) ^ 2

/-- Log factor of divisions and residues. -/
def LG (x : MomInst) (Λ : L1Layout) : ℕ := Nat.log 2 (Wn x Λ) + 4

/-- Scratch cells of the modules. -/
def scLen (x : MomInst) (Λ : L1Layout) : ℕ := x.L.n + 8 * LG x Λ + 64

/-- The env block: constants, then addresses. -/
noncomputable def envWords (x : MomInst) (Λ : L1Layout) (ad : NAd) : List ℤ :=
  [x.L.n, x.L.q, x.Pn, x.w, x.nPt, Λ.nTup, etaB x, a1pNrho x, a1pLQ x, a1pNA x Λ, a1pNB x Λ,
    a1pLG0 x Λ, Λ.nBin, Λ.nRow, a1RhoMax x.L.n, Wn x Λ,
    ad.xA, ad.exA, ad.eyA, ad.ptA, ad.runA, ad.binA, ad.rowA, ad.rowPtsA, ad.rowPtrA, ad.exchA,
    ad.pairPtrA, ad.pairTupA, ad.colA, ad.histA, ad.loA, ad.eb, ad.iOfA, ad.poolOfA, ad.nsA,
    ad.nlA, ad.costA, ad.ordA, ad.PA, ad.scA]

/-! ## Name lists (counting sort of the pool table) -/

/-- First position of the names of pool `P`. -/
def nameStart (x : MomInst) (P : ℕ) : ℕ := ((range x.L.n).filter fun k => x.pool k < P).card

/-- The names grouped by pool, in increasing order within a pool. -/
def nameListL (x : MomInst) : List ℕ :=
  (List.range x.Pn).flatMap fun P => (List.range x.L.n).filter fun k => x.pool k = P

/-! ## The static memory -/

/-- **What the modules read**, unchanged from the end of init on. Every fact lies below `fr`, in
`[eb, costA)` or in `[ordA, PA)`. -/
structure NStat (x : MomInst) (Λ : L1Layout) (col : ℕ → ℕ → ℕ) (ad : NAd) (μ : ℕ → ℤ) : Prop where
  env : Seg μ ad.eb (envWords x Λ ad)
  X : ∀ i < x.L.n, ∀ k < x.L.n, μ (ad.xA + (i * x.L.n + k)) = x.Xv i k
  EX : ∀ i < x.L.n, ∀ k < x.L.n, μ (ad.exA + (i * x.L.n + k)) = x.EXv i k
  run : ∀ R < x.nPt, μ (ad.runA + R) = Λ.run R ∧ μ (ad.binA + R) = Λ.bin R ∧
    μ (ad.rowA + R) = Λ.row R
  rowPts : ∀ t < x.nPt, μ (ad.rowPtsA + t) = Λ.rowPts.getD t 0
  rowPtr : ∀ s ≤ Λ.nGrp, μ (ad.rowPtrA + s) = Λ.rowPtr.getD s 0
  pairPtr : ∀ s ≤ Λ.nGrp, μ (ad.pairPtrA + s) = Λ.pairPtr s
  pairTup : ∀ i < Λ.pairWords.length, μ (ad.pairTupA + i) = Λ.pairWords.getD i 0
  col : ∀ i < a1pColSize Λ, μ (ad.colA + i) = (a1pColWords Λ col).getD i 0
  hist : ∀ i < a1HistSize x.L.n (a1RhoMax x.L.n),
    μ (ad.histA + i) = (a1HistWords x (a1RhoMax x.L.n)).getD i 0
  iOf : ∀ u < x.nPt, μ (ad.iOfA + u) = (u / x.Pn : ℕ) ∧ μ (ad.poolOfA + u) = (u % x.Pn : ℕ)
  ns : ∀ P ≤ x.Pn, μ (ad.nsA + P) = nameStart x P
  nl : ∀ j < x.L.n, μ (ad.nlA + j) = (nameListL x).getD j 0
  ord : ∀ τ < Λ.nTup, μ (ad.ordA + τ) = a1pLOrd x Λ τ
  /-- The read-only data lies below `fr = loA`. -/
  below : ad.xA + x.L.n * x.L.n ≤ ad.loA ∧ ad.exA + x.L.n * x.L.n ≤ ad.loA ∧
    ad.runA + x.nPt ≤ ad.loA ∧ ad.binA + x.nPt ≤ ad.loA ∧ ad.rowA + x.nPt ≤ ad.loA ∧
    ad.rowPtsA + x.nPt ≤ ad.loA ∧ ad.rowPtrA + Λ.nGrp + 1 ≤ ad.loA ∧
    ad.pairPtrA + Λ.nGrp + 1 ≤ ad.loA ∧ ad.pairTupA + Λ.pairWords.length ≤ ad.loA ∧
    ad.colA + a1pColSize Λ ≤ ad.loA ∧ ad.histA + a1HistSize x.L.n (a1RhoMax x.L.n) ≤ ad.loA
  /-- The layout above `fr`. -/
  lay : ad.eb = ad.loA + x.nPt ∧ ad.iOfA = ad.eb + envLen ∧ ad.poolOfA = ad.iOfA + x.nPt ∧
    ad.nsA = ad.poolOfA + x.nPt ∧ ad.nlA = ad.nsA + (x.Pn + 1) ∧ ad.costA = ad.nlA + x.L.n ∧
    ad.ordA = ad.costA + a1pLQ x ∧ ad.PA = ad.ordA + Λ.nTup ∧ ad.scA = ad.PA + nPtab x Λ

/-- The limits the modules need: the scratch fits, and every value fits a word. -/
structure NLim (x : MomInst) (Λ : L1Layout) (ad : NAd) (lim : Limits) : Prop where
  space : ad.scA + scLen x Λ ≤ lim.space
  sw : (lim.space : ℤ) ≤ lim.word
  word : (Wn x Λ : ℤ) ≤ lim.word

/-- The instance hypotheses the modules may use. -/
structure NInst (x : MomInst) (Λ : L1Layout) (col : ℕ → ℕ → ℕ) : Prop where
  wf : Λ.WF x
  col : a1pColOK x Λ col
  names : ∀ D < x.nPt, (x.names D).card ≤ x.w
  qpow : ∃ e, x.L.q = 2 ^ e
  n_pos : 1 ≤ x.L.n
  pool : ∀ k < x.L.n, x.pool k < x.Pn
  Xin : ∀ i < x.L.n, ∀ k < x.L.n, 0 ≤ x.Xv i k ∧ x.Xv i k < x.L.q
  EXbit : ∀ i < x.L.n, ∀ k < x.L.n, x.EXv i k = 0 ∨ x.EXv i k = 1
  ordLe : ∀ τ < Λ.nTup, a1pLOrd x Λ τ ≤ a1pNrho x

/-! ## Dynamic memory -/

/-! ## Times -/

/-! ## Modules -/

/-! ## A call loop with a time per round -/

/-! ## Static memory transfer -/

/-! ## The invariant of the point loop -/

/-! ## The step procedure -/

/-! ## The top procedure and the program -/

end

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# ModA1pH: the native high-digit stage (`a1p_high`), from relocatable modules

The selection math is fully proved in ModA1pHMath: decomposition `a1pH_est_split`, step
`a1pH_step`, contract `a1pH_greedy_visits`. `a1pH_inst` and `a1pH_recAt_lam` are proved here.

For init: the env block `envH` (26 cells) holds `Q = 2^{ρ*}` and `m = q / Q`. Compute `ρ*` as
`min (log₂ q) (rhoMaxN (log₂ n))` (`a1pRho_eq`, ModA1pNSpec; `q` is a power of two). `hqA` needs
`a1pColSize Λ`, which is the length cell `ly + 35` of the record, and `a1HistSize`. The tables
`iOf`/`poolOf` take a double loop over `i < n`, `P < Pn`. `nameStart`/`nameList` take a loop over
pools with an inner scan of the `n` names (`n · Pn` steps, within `TInitH`).

## The program

Same architecture as the low phases (ModA1pNParts): a top procedure, a step procedure, and three
relocatable modules (`NModule`).

| module | spec | effect | time |
|---|---|---|---|
| init (`SpecInitH`) | tables and env block | `HStat` | `TInitH` |
| cost (`SpecCostH`) | cost cell `v < m` of point `P` | `a1pHCost P hi v` | `TCostH P` |
| argmin (`SpecArgH`) | `lam[P] := lo P + 2^{ρ*} · argmin` | | `TArgH` |

The **new phase table** lies at `fr` (`nPt` cells). It doubles as the store of the chosen
digits: the cost module reads `lam u` (`u < P`) there. At the end, the top procedure points the
record's `lam` table at it (header cell `ly + 8 := fr − ly`; the other tables are untouched,
`a1pH_recAt_lam`) and returns `nPt`.

Memory from `fr` on (`HAd.ofFr`): `lam` (`nPt`), env block (`envLenH`), `nameStart` (`Pn+1`),
`nameList` (`n`), cost cells (`m`), scratch (`scLenH`).

For the cost module: the sum over the group is `a1pHCost_grp` (ModA1pHMath), the names of a point
are `a1pN_names_sum` (ModA1pNNames), and a histogram cell is `a1HistQWords` at
`(i n + k) q + d` with `d = (−X + lam R − lam D) mod q` (`a1p_histQ_congr`).
-/

namespace APSPResearch
namespace Modular

noncomputable section

open Finset Light

/-! ## Constants -/

/-- `ρ*`, `Q = 2^{ρ*}` and `m = q / Q` of the instance. -/
abbrev a1pHrho (x : MomInst) : ℕ := a1pRho x.L.n x.L.q
abbrev a1pHQ (x : MomInst) : ℕ := 2 ^ a1pHrho x
abbrev a1pHm (x : MomInst) : ℕ := a1pM x.L.n x.L.q

/-- The word bound granted to the modules. -/
def WnH (x : MomInst) : ℕ :=
  (8 * (x.L.n + 1) ^ 2 * (x.L.q + 1) * (x.nPt + 1) * (x.w + 1)) ^ 2

/-- Log factor of divisions and residues. -/
def LGH (x : MomInst) : ℕ := Nat.log 2 (WnH x) + 4

/-- Length of the env block. -/
def envLenH : ℕ := 32

/-- Scratch cells of the modules. -/
def scLenH (x : MomInst) : ℕ := x.L.n + 8 * LGH x + 64

/-! ## Addresses -/

structure HAd where
  xA : ℕ
  exA : ℕ
  runA : ℕ
  binA : ℕ
  rowA : ℕ
  rowPtsA : ℕ
  rowPtrA : ℕ
  hqA : ℕ
  loA : ℕ
  lamA : ℕ
  eb : ℕ
  iOfA : ℕ
  poolOfA : ℕ
  nsA : ℕ
  nlA : ℕ
  costA : ℕ
  scA : ℕ

/-- The env block: constants, then addresses. -/
def envH (x : MomInst) (Λ : L1Layout) (ad : HAd) : List ℤ :=
  [x.L.n, x.L.q, x.Pn, x.nPt, a1pHQ x, a1pHm x, Λ.nBin, Λ.nRow, WnH x,
    ad.xA, ad.exA, ad.runA, ad.binA, ad.rowA, ad.rowPtsA, ad.rowPtrA, ad.hqA, ad.loA, ad.lamA,
    ad.eb, ad.nsA, ad.nlA, ad.costA, ad.scA, ad.iOfA, ad.poolOfA]

/-! ## Static memory, instance facts, limits -/

/-- **What the modules read**, unchanged from the end of init on. -/
structure HStat (x : MomInst) (Λ : L1Layout) (lo : ℕ → ℕ) (ad : HAd) (μ : ℕ → ℤ) : Prop where
  env : Seg μ ad.eb (envH x Λ ad)
  X : ∀ i < x.L.n, ∀ k < x.L.n, μ (ad.xA + (i * x.L.n + k)) = x.Xv i k
  EX : ∀ i < x.L.n, ∀ k < x.L.n, μ (ad.exA + (i * x.L.n + k)) = x.EXv i k
  run : ∀ R < x.nPt, μ (ad.runA + R) = Λ.run R ∧ μ (ad.binA + R) = Λ.bin R ∧
    μ (ad.rowA + R) = Λ.row R
  rowPts : ∀ t < x.nPt, μ (ad.rowPtsA + t) = Λ.rowPts.getD t 0
  rowPtr : ∀ s ≤ Λ.nGrp, μ (ad.rowPtrA + s) = Λ.rowPtr.getD s 0
  hq : ∀ i < a1HistQSize x.L.n x.L.q, μ (ad.hqA + i) = (a1HistQWords x).getD i 0
  lo : ∀ p < x.nPt, μ (ad.loA + p) = lo p
  iOf : ∀ u < x.nPt, μ (ad.iOfA + u) = (u / x.Pn : ℕ) ∧ μ (ad.poolOfA + u) = (u % x.Pn : ℕ)
  ns : ∀ P ≤ x.Pn, μ (ad.nsA + P) = nameStart x P
  nl : ∀ j < x.L.n, μ (ad.nlA + j) = (nameListL x).getD j 0
  below : ad.xA + x.L.n * x.L.n ≤ ad.lamA ∧ ad.exA + x.L.n * x.L.n ≤ ad.lamA ∧
    ad.runA + x.nPt ≤ ad.lamA ∧ ad.binA + x.nPt ≤ ad.lamA ∧ ad.rowA + x.nPt ≤ ad.lamA ∧
    ad.rowPtsA + x.nPt ≤ ad.lamA ∧ ad.rowPtrA + Λ.nGrp + 1 ≤ ad.lamA ∧
    ad.hqA + a1HistQSize x.L.n x.L.q ≤ ad.lamA ∧ ad.loA + x.nPt ≤ ad.lamA
  lay : ad.eb = ad.lamA + x.nPt ∧ ad.iOfA = ad.eb + envLenH ∧ ad.poolOfA = ad.iOfA + x.nPt ∧
    ad.nsA = ad.poolOfA + x.nPt ∧ ad.nlA = ad.nsA + (x.Pn + 1) ∧
    ad.costA = ad.nlA + x.L.n ∧ ad.scA = ad.costA + a1pHm x

/-- The instance facts the modules may use. -/
structure HInst (x : MomInst) (Λ : L1Layout) (lo : ℕ → ℕ) : Prop where
  wf : Λ.WF x
  names : ∀ D < x.nPt, (x.names D).card ≤ x.w
  n_pos : 1 ≤ x.L.n
  pool : ∀ k < x.L.n, x.pool k < x.Pn
  Xin : ∀ i < x.L.n, ∀ k < x.L.n, 0 ≤ x.Xv i k ∧ x.Xv i k < x.L.q
  EXbit : ∀ i < x.L.n, ∀ k < x.L.n, x.EXv i k = 0 ∨ x.EXv i k = 1
  qeq : x.L.q = a1pHQ x * a1pHm x
  m_pos : 0 < a1pHm x
  lo_lt : ∀ p < x.nPt, lo p < a1pHQ x

/-- The limits the modules need. -/
structure HLim (x : MomInst) (ad : HAd) (lim : Limits) : Prop where
  space : ad.scA + scLenH x ≤ lim.space
  sw : (lim.space : ℤ) ≤ lim.word
  word : (WnH x : ℤ) ≤ lim.word

/-! ## Times -/

/-! ## Module specifications -/

/-! ## Instance facts -/

/-! ## Static memory transfer -/

/-! ## The invariant of the point loop -/

/-! ## The step procedure -/

/-! ## The new phase table in the record -/

/-! ## The top procedure and the program -/

end

end Modular
end APSPResearch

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
# ModA1pHI: the native high-digit init module (`a1pH_init_mod_done`)

Computes `nPt`, `nBin`, `nRow`, `L = log₂ n`, `e = log₂ q`, `ρmax = ⌊3180111 L / 10000000⌋`,
`ρ* = min e ρmax`, `Q = 2^{ρ*}`, `m = 2^{e - ρ*}`, all 17 addresses of `HAd.ofFr`, and `WnH x`;
fills `iOf`/`poolOf` via `niIdxBody`, fills `nameStart`/`nameList` via `selectorRequestBucketsBody`
+ `countSortBody`, writes the 26-word `envH` block via `niStL`, and proves `a1pH_init_mod_done`.
-/

namespace APSPResearch
namespace Modular

noncomputable section

open Finset Light ThreeSumApsp

/-! ## Binary-doubling `log₂` in `O(log₂ n)` steps -/

/-- `hiLog2(n)`: locals `0 n`, `1 pw`, `2 k`; returns `Nat.log 2 n` for `1 ≤ n`. -/
def hiLog2Body : Stmt :=
  .set 1 (k 1) ;;
  .set 2 (k 0) ;;
  .while (v 1 ≤' v 0 -' v 1) (.set 1 (v 1 +' v 1) ;; .set 2 (v 2 +' k 1)) ;;
  .set 0 (v 2)

theorem hiLog2_meets {lim : Limits} {P : Program} {d p : ℕ} (hp : P[p]? = some hiLog2Body)
    {μ : ℕ → ℤ} {n : ℕ} (hn : 1 ≤ n) (hnw : (n : ℤ) ≤ lim.word) :
    Meets lim P p d [(n : ℤ)] μ (20 * Nat.log 2 n + 35) fun r μ' =>
      r = (Nat.log 2 n : ℤ) ∧ μ' = μ := by
  refine .of_body hp ?_
  unfold hiLog2Body
  have hw0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg n) hnw
  have hw1 : (1 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hn) hnw
  set L := Nat.log 2 n
  have h2L : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn2L : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  light_set 1
  light_set 0
  refine Ends.next (L * (((v 1 ≤' v 0 -' v 1).cost + 1) + 12) + ((v 1 ≤' v 0 -' v 1).cost + 1))
    (Ends.whileConst (I := fun j σ => σ.loc = frame [(n : ℤ), ((2 ^ j : ℕ) : ℤ), j] ∧ σ.mem = μ)
      L 12 ?_ ?_ ?_ le_rfl) ?_
  · refine ⟨?_, rfl⟩
    simp [setLocal]
  · rintro j ⟨loc, mem⟩ hj ⟨hl, hm'⟩
    simp only at hl hm'
    subst hl hm'
    have h2j1 : 2 ^ (j + 1) ≤ n := le_trans (Nat.pow_le_pow_right (by norm_num) hj) h2L
    have h2j : 2 ^ j ≤ n := le_trans (Nat.pow_le_pow_right (by norm_num) hj.le) h2L
    have hj1 : j + 1 ≤ n := le_trans (Nat.lt_two_pow_self (n := j + 1)).le h2j1
    set pw := 2 ^ j
    have h2jeq : 2 ^ (j + 1) = pw + pw := by dsimp only [pw]; rw [pow_succ]; ring
    have hp_le_n : (pw : ℤ) ≤ n := by exact_mod_cast h2j
    have hp2_le_n : (pw : ℤ) + pw ≤ n := by exact_mod_cast (by omega : pw + pw ≤ n)
    have hwp : (pw : ℤ) ≤ lim.word := le_trans hp_le_n hnw
    have hw2j1 : ((2 ^ (j + 1) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h2j1) hnw
    have hwj1 : ((j + 1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hj1) hnw
    have hsub : |(n : ℤ) - pw| ≤ lim.word := by
      rw [abs_of_nonneg (sub_nonneg.2 hp_le_n)]
      have := Int.natCast_nonneg pw; omega
    have hsub1 : |(n : ℤ) - pw + 1| ≤ lim.word := by
      have hp1 : (1 : ℤ) ≤ pw := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ pw)
      rw [abs_of_nonneg (by omega)]; omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ]
      exact ⟨trivial, ⟨trivial, trivial, hsub⟩, (by simp; omega), hsub1⟩
    · rw [Cond.holds_le]; simp only [Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ]; omega
    · have hst1 : Ends lim P d (.set 1 (v 1 +' v 1)) ⟨frame [(n : ℤ), (pw : ℤ), j], mem⟩ 6
          fun σ => σ = ⟨Function.update (frame [(n : ℤ), (pw : ℤ), j]) 1 ((2 ^ (j + 1) : ℕ) : ℤ), mem⟩ := by
        refine Ends.set ?_ (by simp [Expr.cost]) ?_
        · simp only [Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ]
          refine ⟨trivial, trivial, ?_⟩
          rw [abs_of_nonneg (by positivity)]; omega
        · simp only [Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ, h2jeq]; push_cast; ring
      refine Ends.seq 6 6 (hst1.mono le_rfl fun _ hσ => ?_) (by omega)
      subst hσ
      refine Ends.set ?_ (by simp [Expr.cost]) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, frame, Function.update_apply, List.getD_cons_zero, List.getD_cons_succ]
        refine ⟨trivial, (by simp; omega), ?_⟩
        rw [abs_of_nonneg (by positivity)]; push_cast at hwj1; omega
      · refine ⟨?_, rfl⟩
        funext k
        simp only [Function.update_apply, frame]
        rcases k with _ | _ | _ | k
        · simp
        · simp
        · simp [Expr.val, Op.eval, frame, Function.update_apply]
        · simp
  · rintro ⟨loc, mem⟩ ⟨hl, hm'⟩
    simp only at hl hm'
    subst hl hm'
    set p := 2 ^ L
    have hp_le_n : (p : ℤ) ≤ n := by exact_mod_cast h2L
    have hsub : |(n : ℤ) - p| ≤ lim.word := by
      rw [abs_of_nonneg (by omega)]; omega
    have hsub1 : |(n : ℤ) - p + 1| ≤ lim.word := by
      have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ p)
      rw [abs_of_nonneg (by omega)]; omega
    have h2Leq : 2 ^ (L + 1) = p + p := by dsimp only [p]; rw [pow_succ]; ring
    have hn_lt : (n : ℤ) < (p : ℤ) + p := by exact_mod_cast (by omega : n < p + p)
    refine ⟨?_, ?_, ?_⟩
    · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ]
      exact ⟨trivial, ⟨trivial, trivial, hsub⟩, (by simp; omega), hsub1⟩
    · rw [Cond.holds_le]; simp only [Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ]; omega
    · light_set (L : ℤ)
      refine ⟨by simp [frame, setLocal], rfl⟩
  · simp only [Cond.cost, Expr.cost]; omega

/-! ## The high-digit init procedure (`hiTopBody`) -/

/-- Midpoint local-variable state between `hiTopP1` and `hiTopP2`. -/
structure HiMidLoc (x : MomInst) (Λ : L1Layout) (ad : HAd) (loc : ℕ → ℤ) : Prop where
  l0 : loc 0 = x.L.n
  l1 : loc 1 = x.L.q
  l3 : loc 3 = x.L.x
  l6 : loc 6 = x.L.ex
  l10 : loc 10 = x.Pn
  l11 : loc 11 = x.w
  l12 : loc 12 = x.pt
  l14 : loc 14 = ad.lamA
  l15 : loc 15 = x.nPt
  l17 : loc 17 = Λ.nBin
  l18 : loc 18 = Λ.nRow
  l23 : loc 23 = a1pHQ x
  l24 : loc 24 = a1pHm x
  l26 : loc 26 = ad.loA
  l27 : loc 27 = ad.hqA
  l28 : loc 28 = ad.runA
  l29 : loc 29 = ad.binA
  l30 : loc 30 = ad.rowA
  l31 : loc 31 = ad.rowPtsA
  l32 : loc 32 = ad.rowPtrA

/-! ## The module `a1pH_init_mod_done` -/

end

end Modular
end APSPResearch

end
end

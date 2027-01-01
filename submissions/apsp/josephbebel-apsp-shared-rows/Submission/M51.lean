module

public import Mathlib
public import Mathlib.Tactic
public import Submission.M10
public import Submission.M11
public import Submission.M13
public import Submission.M18
public meta import Submission.M3
public import Submission.M32
public import Submission.M38
public import Submission.M40
public import Submission.M49
public import Submission.M5
public import Submission.M50
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


-- Base copy of `ModAFmt` (ModA* cut): only the declarations the ModSr2Assembly closure uses; `ModAFmt` itself is unchanged.

-- Base copy of `ModASem` (ModA* cut): only the declarations the ModSr2Assembly closure uses; `ModASem` itself is unchanged.

-- Base copy of `ModACert` (ModA* cut): only the declarations the ModSr2Assembly closure uses; `ModACert` itself is unchanged.

-- Base copy of `ModATask` (ModA* cut): only the declarations the ModSr2Assembly closure uses; `ModATask` itself is unchanged.

-- Base copy of `ModA1Seq` (ModA* cut): only the declarations the ModSr2Assembly closure uses; `ModA1Seq` itself is unchanged.

-- Base copy of `ModACertTop` (ModA* cut): only the declarations the ModSr2Assembly closure uses; `ModACertTop` itself is unchanged.

-- Base copy of `ModAMath` (ModA* cut): only the declarations the ModSr2Assembly closure uses; `ModAMath` itself is unchanged.

-- Base copy of `ModA1Fmt` (ModA* cut): only the declarations the ModSr2Assembly closure uses; `ModA1Fmt` itself is unchanged.

-- Base copy of `ModA1pFmt` (ModA* cut): only the declarations the ModSr2Assembly closure uses; `ModA1pFmt` itself is unchanged.

-- Base copy of `ModA1pLCore` (ModA* cut): only the declarations the ModSr2Assembly closure uses; `ModA1pLCore` itself is unchanged.

-- Base copy of `ModAphCore` (ModA* cut): only the declarations the ModSr2Assembly closure uses; `ModAphCore` itself is unchanged.

-- Base copy of `ModAphVisits` (ModA* cut): only the declarations the ModSr2Assembly closure uses; `ModAphVisits` itself is unchanged.

-- Base copy of `ModA1pLowMath` (ModA* cut): only the declarations the ModSr2Assembly closure uses; `ModA1pLowMath` itself is unchanged.

-- Base copy of `ModA1pLMath` (ModA* cut): only the declarations the ModSr2Assembly closure uses; `ModA1pLMath` itself is unchanged.

-- Base copy of `ModA1pNSpec` (ModA* cut): only the declarations the ModSr2Assembly closure uses; `ModA1pNSpec` itself is unchanged.

-- Base copy of `ModAcbCyc` (ModA* cut): only the declarations the ModSr2Assembly closure uses; `ModAcbCyc` itself is unchanged.

-- Base copy of `ModAdnCore` (ModA* cut): only the declarations the ModSr2Assembly closure uses; `ModAdnCore` itself is unchanged.

-- Base copy of `ModAkRegSub` (ModA* cut): only the declarations the ModSr2Assembly closure uses; `ModAkRegSub` itself is unchanged.

section

@[expose] public section


/-!
Everything here is a definition.

* `RecAt`: a record of tables at **relative addresses**. Cell `b + 2t` holds the offset of table
  `t` relative to the base `b`, cell `b + 2t + 1` its length. Readers follow offsets only, so a
  record can be copied, and each stage receives the base of the record it reads (memory pitfall 3:
  records thread their context pointers).
* `L1Layout`: the level-1 layout (frames, runs, bins, rows, middles, phases, tuples). It is
  ordinary data: the layout stage computes it deterministically (no choice; a list order that the
  writer picks is a field, e.g. `rowPts`).
* `DonorOcc`, `DistinctRead`, `Registration`, `CtxRec`: the correction records of risk review §2a.
  A donor occurrence carries its **full-order key**, **both original phases** and the
  **receiving-group pointer `G`**; a distinct read is separate from its registrations.
-/

namespace APSPResearch
namespace Modular

open Light

/-! ## Relative-address records -/

/-- A record of the tables `tabs` at base `b`, of total size `sz` (header included). -/
def RecAt (μ : ℕ → ℤ) (b sz : ℕ) (tabs : List (List ℤ)) : Prop :=
  ∀ t (ht : t < tabs.length), ∃ off : ℕ,
    μ (b + 2 * t) = (off : ℤ) ∧ μ (b + 2 * t + 1) = ((tabs[t]'ht).length : ℤ) ∧
      2 * tabs.length ≤ off ∧ off + (tabs[t]'ht).length ≤ sz ∧ Seg μ (b + off) (tabs[t]'ht)

/-- A table of naturals. -/
def natTab (L : List ℕ) : List ℤ := L.map fun v => (v : ℤ)

/-! ## The level-1 layout -/

/-- **Level-1 layout** (Liu A "Sharing product rows", "Physical addresses", Lemma `address`,
frontier §3). Points are `p = i * Pn + P` (`i < n` target row, `P < Pn` pool); the names of a
donor point are the `k` of its pool. Bins, rows and middles are those of Lemma `address`; runs
are the word-freeness cover runs times the small-exchange label-cover translations; each point is
active in exactly one run (`run p`). A **tuple** (labels at both ends and the hidden difference)
describes a position permutation `tperm τ` of the physical words followed by the translation
`tmask τ`; the ordered pairs sharing a row are exactly the pairs related by one tuple. -/
structure L1Layout where
  nRun : ℕ
  nBin : ℕ
  nRow : ℕ
  nMid : ℕ
  nTup : ℕ
  /-- Number of bit positions of a physical word. -/
  nb : ℕ
  run : ℕ → ℕ
  bin : ℕ → ℕ
  row : ℕ → ℕ
  /-- Level-1 phase `λ_p`, a residue modulo `q`. -/
  lam : ℕ → ℕ
  /-- Middle index of name `k` installed by the donor of row `i` (its pool is `pool k`). -/
  mid : ℕ → ℕ → ℕ
  /-- Physical word bits of a point (after the common exclusive-or translation). -/
  wbit : ℕ → ℕ → Bool
  /-- The tuple of an ordered sharing pair `(D, R)`. -/
  tup : ℕ → ℕ → ℕ
  /-- Class of a tuple: 0..5 = SN, DN, SK, DK, DS, DD. -/
  cls : ℕ → ℕ
  /-- Exchange of a tuple in bits. -/
  exch : ℕ → ℕ
  tperm : ℕ → ℕ → ℕ
  tmask : ℕ → ℕ → Bool
  /-- Donor-side source positions of a tuple (bits of the donor pool). -/
  tsrc : ℕ → ℕ → Bool
  /-- Receiver-side target positions of a tuple (bits of the receiver row). -/
  ttgt : ℕ → ℕ → Bool
  /-- The points grouped by shared row (key `(run * nBin + bin) * nRow + row`), in the
  writer's order, and the CSR pointers of the groups. -/
  rowPts : List ℕ
  rowPtr : List ℕ
  /-- The chosen finite tables in the record's own encoding (masks, orientations, maps
  `U_j,J_j,H_j,L_j,V_j`, tables `b_j,d_j,e_j`, cover shifts). Only the layout and tuple stages
  read them; their meaning is fixed by those stages' proofs. -/
  frames : List ℤ

/-- Shared-row key of a point. -/
def L1Layout.key (Λ : L1Layout) (p : ℕ) : ℕ := (Λ.run p * Λ.nBin + Λ.bin p) * Λ.nRow + Λ.row p

/-- Two points share a product row (same run, bin and row). -/
def L1Layout.Share (Λ : L1Layout) (p p' : ℕ) : Prop :=
  Λ.run p = Λ.run p' ∧ Λ.bin p = Λ.bin p' ∧ Λ.row p = Λ.row p'

instance (Λ : L1Layout) (p p' : ℕ) : Decidable (Λ.Share p p') :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Field indices of the level-1 record (`L1Layout.tables`). -/
inductive L1Tab
  | hdr | run | bin | row | lam | mid | rowPts | rowPtr | tupCls | tupExch | frames
  | wbit | tperm | tmask | tsrc | ttgt | pairPtr | pairTup
  deriving DecidableEq

/-- A table of bits (`1` for `true`). -/
def bitTab (L : List Bool) : List ℤ := L.map fun b => if b then 1 else 0

/-- Number of points in shared-row group `s` (CSR). -/
def L1Layout.grpLen (Λ : L1Layout) (s : ℕ) : ℕ := Λ.rowPtr.getD (s + 1) 0 - Λ.rowPtr.getD s 0

/-- Number of shared-row groups. -/
def L1Layout.nGrp (Λ : L1Layout) : ℕ := Λ.nRun * Λ.nBin * Λ.nRow

/-- Pair pointers: group `s` owns the `grpLen s ^ 2` cells from `pairPtr s` of the pair table. -/
def L1Layout.pairPtr (Λ : L1Layout) (s : ℕ) : ℕ :=
  ((List.range s).map fun s' => Λ.grpLen s' ^ 2).sum

/-- The **pair table**: for every group `s` (members `rowPts[rowPtr s + a]`, `a < g`) the
`g × g` matrix of tuples, cell `pairPtr s + a * g + b` holding `tup D R` with `D` the member `a`
and `R` the member `b` (the diagonal is stored but meaningless). -/
def L1Layout.pairWords (Λ : L1Layout) : List ℕ :=
  (List.range Λ.nGrp).flatMap fun s =>
    let a := Λ.rowPtr.getD s 0
    let g := Λ.grpLen s
    (List.range (g * g)).map fun t => Λ.tup (Λ.rowPts.getD (a + t / g) 0) (Λ.rowPts.getD (a + t % g) 0)

/-- The tables of the level-1 record. Per-point tables have `n * Pn` entries, `mid` has `n * n`
entries (cell `i * n + k`), the tuple tables `nTup` entries. Header: `[n, Pn, nRun, nBin, nRow,
nMid, nTup, nb]`. The words (`wbit`, `n * Pn` rows of `nb` bits) and the tuple actions
(`tperm, tmask, tsrc, ttgt`, `nTup` rows of `nb` entries) are stored, and so is the tuple of every
ordered pair of every shared-row group (`pairPtr`, `pairTup`, see `pairWords`): the record
determines the sharing relation, its tuples and every debit (no meaning is hidden in `frames`). -/
def L1Layout.tables (Λ : L1Layout) (n Pn : ℕ) : List (List ℤ) :=
  [ natTab [n, Pn, Λ.nRun, Λ.nBin, Λ.nRow, Λ.nMid, Λ.nTup, Λ.nb],
    natTab ((List.range (n * Pn)).map Λ.run),
    natTab ((List.range (n * Pn)).map Λ.bin),
    natTab ((List.range (n * Pn)).map Λ.row),
    natTab ((List.range (n * Pn)).map Λ.lam),
    natTab ((List.range (n * n)).map fun t => Λ.mid (t / n) (t % n)),
    natTab Λ.rowPts,
    natTab Λ.rowPtr,
    natTab ((List.range Λ.nTup).map Λ.cls),
    natTab ((List.range Λ.nTup).map Λ.exch),
    Λ.frames,
    bitTab ((List.range (n * Pn * Λ.nb)).map fun t => Λ.wbit (t / Λ.nb) (t % Λ.nb)),
    natTab ((List.range (Λ.nTup * Λ.nb)).map fun t => Λ.tperm (t / Λ.nb) (t % Λ.nb)),
    bitTab ((List.range (Λ.nTup * Λ.nb)).map fun t => Λ.tmask (t / Λ.nb) (t % Λ.nb)),
    bitTab ((List.range (Λ.nTup * Λ.nb)).map fun t => Λ.tsrc (t / Λ.nb) (t % Λ.nb)),
    bitTab ((List.range (Λ.nTup * Λ.nb)).map fun t => Λ.ttgt (t / Λ.nb) (t % Λ.nb)),
    natTab ((List.range (Λ.nGrp + 1)).map Λ.pairPtr),
    natTab Λ.pairWords ]

/-- The level-1 record lies at `ly` with size `sz`. -/
def L1Layout.At (Λ : L1Layout) (n Pn : ℕ) (μ : ℕ → ℤ) (ly sz : ℕ) : Prop :=
  RecAt μ ly sz (Λ.tables n Pn)

/-! ## Correction records (risk review §2a) -/

/-- **Donor occurrence** at a transposed level. `key` is the full-order key
`B + α − ξ_D + ξ_R mod r`; `phD, phR` the original donor and receiver phases; `grp` the unique
receiving group `G` (determined by the tuple's permutation, stored before any query); `num` the
numerical name at this level; `src` the relative pointer of the originating record one level up
(each preimage has its own occurrence: equal keys are never merged); `rot` the rotation to undo. -/
structure DonorOcc where
  key : ℕ
  phD : ℕ
  phR : ℕ
  grp : ℕ
  num : ℕ
  src : ℕ
  rot : ℕ

/-- **Distinct read** `(G, i, d)` with `d` a full residue mod `r`: one raw accumulator (three
moment words at relative pointer `acc`) and the list of its original registrations at
`regOff` (`regLen` records). Debits go to the accumulator, once per matching donor occurrence;
the registrations are traversed only after the corrected `j`-support has been recovered. -/
structure DistinctRead where
  grp : ℕ
  num : ℕ
  dem : ℕ
  acc : ℕ
  regOff : ℕ
  regLen : ℕ

/-- **Registration** (subscription) of an original demand: the demand record (relative
pointer `occ`), its receiving row `u` and rotation `α_u`. -/
structure Registration where
  occ : ℕ
  row : ℕ
  rot : ℕ

/-- **Context record**: the chain of enclosing records of a stage (level-1 layout, the tuple
record, the group record, …), each as an offset relative to the context base `cb`, followed by
the level descriptor words. A stage receives `cb` only. -/
structure CtxRec where
  parents : List ℕ
  level : ℕ
  desc : List ℤ

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
* `l1Own`, `l1Read`, `l1TupDebit`: the own congruence count, the raw shared-row read and the
  foreign debit of one tuple at a receiver `R`, column `j`, moment `e` (marks `(k+1)^e`).
  `modA_read_split` (ModAMath) is the identity `read = own + Σ_τ debit` (R1 on one row).
* `L1Layout.WF`: well-formedness, including the frame semantics the tuple stage relies on.
* `L1Params`, `L1Layout.Valid`: what the deterministic level-1 choices guarantee (cover runs,
  exclusion of small exchanges, the six population moments, total visits, the band loads of the
  level-1 phases). These are the only facts the per-tuple stage and the rate bound use.
-/

namespace APSPResearch
namespace Modular

open Light

variable (x : MomInst)

/-- Entries of the moment instance. -/
def MomInst.Xv (i k : ℕ) : ℤ := mget x.L.X x.L.n i k
def MomInst.Yv (k j : ℕ) : ℤ := mget x.L.Y x.L.n k j
def MomInst.Zv (i j : ℕ) : ℤ := mget x.L.Z x.L.n i j
def MomInst.EXv (i k : ℕ) : ℤ := mget x.L.EX x.L.n i k
def MomInst.EYv (k j : ℕ) : ℤ := mget x.L.EY x.L.n k j

/-- Number of points `n * Pn`. -/
def MomInst.nPt : ℕ := x.L.n * x.Pn

/-- Names of the pool of point `p` (pool `p % Pn`). -/
def MomInst.names (p : ℕ) : Finset ℕ := (Finset.range x.L.n).filter fun k => x.pool k = p % x.Pn

/-- Debit demand of donor `D`, name `k`, receiver `R`: `−X_{i'k} + λ_R − λ_D` (eq. (debit)). -/
def l1Dem (Λ : L1Layout) (D k R : ℕ) : ℤ := -x.Xv (D / x.Pn) k + Λ.lam R - Λ.lam D

/-- A foreign term `(D, k)` hits `(R, j)`. -/
def l1Hit (Λ : L1Layout) (D k R j : ℕ) : Prop :=
  x.EXv (D / x.Pn) k = 1 ∧ x.EYv k j = 1 ∧
    (x.Yv k j - x.Zv (R / x.Pn) j - l1Dem x Λ D k R) % (x.L.q : ℤ) = 0

instance (Λ : L1Layout) (D k R j : ℕ) : Decidable (l1Hit x Λ D k R j) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The ordered foreign pairs of tuple `τ` with receiver `R`. -/
def l1Donors (Λ : L1Layout) (τ R : ℕ) : Finset ℕ :=
  (Finset.range x.nPt).filter fun D => D ≠ R ∧ Λ.Share D R ∧ Λ.tup D R = τ

/-- Number of foreign hits of tuple `τ` (the signed visits it must perform). -/
def l1TupHits (Λ : L1Layout) (τ : ℕ) : ℕ :=
  ∑ R ∈ Finset.range x.nPt, ∑ j ∈ Finset.range x.L.n, ∑ D ∈ l1Donors x Λ τ R,
    ((x.names D).filter fun k => l1Hit x Λ D k R j).card

/-- Compatible (name, receiving row) pairs of tuple `τ`: `(k, R / Pn)` for a foreign pair `(D, R)`
of `τ` and a name `k` of `D` with `EX_{D/Pn,k} = 1` (Liu's rectangle description). -/
noncomputable def l1TupCand (Λ : L1Layout) (τ : ℕ) : Finset (ℕ × ℕ) :=
  open Classical in
  ((Finset.range x.L.n) ×ˢ (Finset.range x.L.n)).filter fun ki =>
    ∃ R < x.nPt, R / x.Pn = ki.2 ∧
      ∃ D ∈ l1Donors x Λ τ R, ki.1 ∈ x.names D ∧ x.EXv (D / x.Pn) ki.1 = 1

/-- Foreign records `(D, k)` of tuple `τ` (every name of every donor). -/
def l1TupRecs (Λ : L1Layout) (τ : ℕ) : ℕ :=
  ∑ R ∈ Finset.range x.nPt, ∑ D ∈ l1Donors x Λ τ R, (x.names D).card

def L1Layout.SameRect (Λ : L1Layout) (τ D D' : ℕ) : Prop :=
  ∀ b < Λ.nb, Λ.tsrc τ b → Λ.ttgt τ (Λ.tperm τ b) → Λ.wbit D b = Λ.wbit D' b

/-- Receiving rows `u = R / Pn` of the rectangle of donor `D₀` in tuple `τ`. -/
noncomputable def l1RectRows (Λ : L1Layout) (τ D₀ : ℕ) : Finset ℕ :=
  open Classical in
  (Finset.range x.L.n).filter fun u =>
    ∃ R < x.nPt, R / x.Pn = u ∧ ∃ D ∈ l1Donors x Λ τ R, Λ.SameRect τ D D₀

/-- Names (`EX = 1`) of the rectangle of donor `D₀` in tuple `τ`. -/
noncomputable def l1RectNames (Λ : L1Layout) (τ D₀ : ℕ) : Finset ℕ :=
  open Classical in
  (Finset.range x.L.n).filter fun k =>
    ∃ R < x.nPt, ∃ D ∈ l1Donors x Λ τ R, Λ.SameRect τ D D₀ ∧ k ∈ x.names D ∧
      x.EXv (D / x.Pn) k = 1

/-- Completions of the pair `(k, u)` in tuple `τ`: the foreign pairs `(D, R)` with `R / Pn = u`
and `k` a name of `D`. -/
def l1TupCompl (Λ : L1Layout) (τ k u : ℕ) : ℕ :=
  ∑ R ∈ (Finset.range x.nPt).filter (fun R => R / x.Pn = u),
    ((l1Donors x Λ τ R).filter fun D => k ∈ x.names D).card

/-- **Well-formedness** of a level-1 layout for instance `x`. The frame fields describe the
sharing relation exactly: the sharing pairs are the pairs related by one tuple, and a tuple acts
on physical words by a position permutation followed by a translation, with fixed donor-source
and receiver-target positions; `exch` counts the source positions sent to target positions. -/
structure L1Layout.WF (Λ : L1Layout) : Prop where
  dom : ∀ p < x.nPt, Λ.run p < Λ.nRun ∧ Λ.bin p < Λ.nBin ∧ Λ.row p < Λ.nRow ∧ Λ.lam p < x.L.q
  midDom : ∀ i < x.L.n, ∀ k < x.L.n, Λ.mid i k < Λ.nMid
  /-- Bin and middle determine the name (the right operand is well defined). -/
  rightWD : ∀ D < x.nPt, ∀ D' < x.nPt, ∀ k ∈ x.names D, ∀ k' ∈ x.names D',
    Λ.run D = Λ.run D' → Λ.bin D = Λ.bin D' → Λ.mid (D / x.Pn) k = Λ.mid (D' / x.Pn) k' → k = k'
  rowPts : Λ.rowPts.Perm (List.range x.nPt)
  rowPtr : Λ.rowPtr.length = Λ.nRun * Λ.nBin * Λ.nRow + 1 ∧
    ∀ s < Λ.nRun * Λ.nBin * Λ.nRow, ∀ t, Λ.rowPtr.getD s 0 ≤ t → t < Λ.rowPtr.getD (s + 1) 0 →
      Λ.key (Λ.rowPts.getD t 0) = s
  /-- The CSR pointers stay inside the point list. -/
  rowPtrLe : ∀ s ≤ Λ.nRun * Λ.nBin * Λ.nRow, Λ.rowPtr.getD s 0 ≤ x.nPt
  /-- Every point lies in the CSR range of its key. -/
  rowPtrCov : ∀ p < x.nPt, ∃ t, Λ.rowPtr.getD (Λ.key p) 0 ≤ t ∧ t < Λ.rowPtr.getD (Λ.key p + 1) 0 ∧
    Λ.rowPts.getD t 0 = p
  wordInj : ∀ p < x.nPt, ∀ p' < x.nPt, (∀ b < Λ.nb, Λ.wbit p b = Λ.wbit p' b) → p = p'
  tupDom : ∀ D < x.nPt, ∀ R < x.nPt, D ≠ R → Λ.Share D R → Λ.tup D R < Λ.nTup
  clsDom : ∀ τ < Λ.nTup, Λ.cls τ < 6
  permBij : ∀ τ < Λ.nTup, Set.BijOn (Λ.tperm τ) (Set.Iio Λ.nb) (Set.Iio Λ.nb)
  exchEq : ∀ τ < Λ.nTup,
    Λ.exch τ = ((Finset.range Λ.nb).filter fun b => Λ.tsrc τ b ∧ Λ.ttgt τ (Λ.tperm τ b)).card
  act : ∀ D < x.nPt, ∀ R < x.nPt, D ≠ R → Λ.Share D R → ∀ b < Λ.nb,
    Λ.wbit R (Λ.tperm (Λ.tup D R) b) = (Λ.wbit D b != Λ.tmask (Λ.tup D R) b)
  /-- Conversely every image of a point under a tuple, if it is a point active in the same run,
  shares its row (tuples parametrize the sharing relation). -/
  actInv : ∀ τ < Λ.nTup, ∀ D < x.nPt, ∀ R < x.nPt, D ≠ R → Λ.run D = Λ.run R →
    (∃ D' < x.nPt, ∃ R' < x.nPt, D' ≠ R' ∧ Λ.Share D' R' ∧ Λ.tup D' R' = τ ∧
      ∀ b < Λ.nb, Λ.tsrc τ b → Λ.wbit D b = Λ.wbit D' b) →
    (∀ b < Λ.nb, Λ.wbit R (Λ.tperm τ b) = (Λ.wbit D b != Λ.tmask τ b)) → Λ.Share D R ∧ Λ.tup D R = τ
  /-- The donor pool is read from the donor-source positions, the receiver row from the
  receiver-target positions. -/
  srcPool : ∀ D < x.nPt, ∀ R < x.nPt, ∀ D' < x.nPt, ∀ R' < x.nPt, D ≠ R → D' ≠ R' →
    Λ.Share D R → Λ.Share D' R' → Λ.tup D R = Λ.tup D' R' →
      (∀ b < Λ.nb, Λ.tsrc (Λ.tup D R) b → Λ.wbit D b = Λ.wbit D' b) → D % x.Pn = D' % x.Pn
  tgtRow : ∀ D < x.nPt, ∀ R < x.nPt, ∀ D' < x.nPt, ∀ R' < x.nPt, D ≠ R → D' ≠ R' →
    Λ.Share D R → Λ.Share D' R' → Λ.tup D R = Λ.tup D' R' →
      (∀ b < Λ.nb, Λ.ttgt (Λ.tup D R) b → Λ.wbit R b = Λ.wbit R' b) → R / x.Pn = R' / x.Pn

/-! ## What the level-1 choices guarantee -/

/-- Pool factor `1 + Pn / n^{1−p}`: stage costs and visits are linear in the number of pools. -/
noncomputable def poolFac (n Pn : ℕ) : ℝ := 1 + (Pn : ℝ) / (n : ℝ) ^ (1 - (modP : ℝ))

/-- Constants of the level-1 guarantee. Rates are in base `n`. `A i`, `t i`: intercept and power
of population `i` (SN, DN, SK, DK, DS, DD); `vs = v + s`; `kS` the sharing rate (visits
`3 − p + kS`); `e0 n` the least admissible exchange in bits (`⌈x₀ c log₂ n⌉`); `ord τ` the
order exponent (bits) of the family serving tuple `τ`. -/
structure L1Params where
  δ : ℝ
  C : ℝ
  A : ℕ → ℝ
  t : ℕ → ℝ
  vs : ℝ
  /-- Receiving-label rate `s` (`v = vs − s`). -/
  s : ℝ
  kS : ℝ
  e0 : ℕ → ℕ
  /-- `ord n e`: order exponent (bits) of the family serving exchange `e`. -/
  ord : ℕ → ℕ → ℕ

/-- Histogram at `(R, k)` modulo `2^ρ`: the `j` with `EY_{kj} = 1` and `Y_{kj} − Z_{ij} ≡ d`. -/
def l1Hist (ρ R k : ℕ) (d : ℤ) : ℕ :=
  ((Finset.range x.L.n).filter fun j =>
    x.EYv k j = 1 ∧ (x.Yv k j - x.Zv (R / x.Pn) j - d) % (2 ^ ρ : ℤ) = 0).card

/-- Load of tuple `τ` in the dyadic degree band `η` at order `2^ρ`. -/
def l1BandLoad (Λ : L1Layout) (ρ τ η : ℕ) : ℕ :=
  ∑ R ∈ Finset.range x.nPt, ∑ D ∈ l1Donors x Λ τ R,
    ∑ k ∈ (x.names D).filter (fun k => x.EXv (D / x.Pn) k = 1),
      let h := l1Hist x ρ R k (l1Dem x Λ D k R)
      if 2 ^ η ≤ h ∧ h < 2 ^ (η + 1) then h else 0

/-- Its mean under uniform phase differences. -/
noncomputable def l1BandMean (Λ : L1Layout) (ρ τ η : ℕ) : ℝ :=
  (∑ R ∈ Finset.range x.nPt, ∑ D ∈ l1Donors x Λ τ R,
    ∑ k ∈ (x.names D).filter (fun k => x.EXv (D / x.Pn) k = 1),
      ∑ d ∈ Finset.range (2 ^ ρ),
        let h := l1Hist x ρ R k d
        if 2 ^ η ≤ h ∧ h < 2 ^ (η + 1) then (h : ℝ) else 0) / 2 ^ ρ

/-- **Validity** of a level-1 layout: the deterministic choices of the layout stage (A4, A5,
level-1 phases) meet these bounds. -/
structure L1Layout.Valid (Λ : L1Layout) (π : L1Params) : Prop where
  wf : Λ.WF x
  runs : (Λ.nRun : ℝ) ≤ π.C * (Real.log x.L.n + 1) ^ 2
  /-- Physical words have `O(log n)` positions; tuples number at most `n^{2(v+s)+k+δ}`. -/
  wordLen : (Λ.nb : ℝ) ≤ π.C * (Real.log x.L.n + 1)
  tups : (Λ.nTup : ℝ) ≤ π.C * (x.L.n : ℝ) ^ (2 * π.vs + π.kS + π.δ)
  /-- Small exchanges are excluded by the label cover (frontier §3). -/
  excl : ∀ τ < Λ.nTup, π.e0 x.L.n ≤ Λ.exch τ
  /-- The six population moments (frontier §3), summed over all tuples of the class. -/
  pop : ∀ i < 6, (∑ τ ∈ (Finset.range Λ.nTup).filter (fun τ => Λ.cls τ = i),
      (2 : ℝ) ^ (-(π.t i) * Λ.exch τ)) ≤
    π.C * (x.L.n : ℝ) ^ (π.vs - π.A i + π.δ)
  /-- Signed visits: total foreign hits (Liu `3 − p + k`). -/
  visits : (∑ τ ∈ Finset.range Λ.nTup, (l1TupHits x Λ τ : ℝ)) ≤
    π.C * (x.L.n : ℝ) ^ (3 - (modP : ℝ) + π.kS + π.δ) * poolFac x.L.n x.Pn
  /-- The order of each tuple's family divides `q`, so that phase differences are uniform
  modulo it. -/
  ordDvd : ∀ τ < Λ.nTup, 2 ^ π.ord x.L.n (Λ.exch τ) ∣ x.L.q
  /-- Band loads of the level-1 phases at the order of each tuple's family (Liu "Simultaneous
  phases on actual partial permutations", deterministic version). The slack carries the pool
  width `w` (one edge carries up to `w` names, which all move with one phase difference; Liu's
  guard `1 − ν − w − .34 > 0` pays for it downstream). -/
  bands : ∀ τ < Λ.nTup, ∀ η, (l1BandLoad x Λ (π.ord x.L.n (Λ.exch τ)) τ η : ℝ) ≤
    2 * l1BandMean x Λ (π.ord x.L.n (Λ.exch τ)) τ η +
      π.C * (x.L.n : ℝ) ^ π.δ * x.w * 2 ^ (η + 1)
  /-- Rectangle description (Liu §pop): at most `n^{2−(v+s)}·2^{−e}` compatible (name,
  receiving row) pairs. -/
  cand : ∀ τ < Λ.nTup, ((l1TupCand x Λ τ).card : ℝ) ≤
    π.C * (x.L.n : ℝ) ^ (2 - π.vs + π.δ) * (2 : ℝ) ^ (-(Λ.exch τ : ℝ)) * poolFac x.L.n x.Pn
  /-- `N^x` completions per compatible pair: at most `n^{2−(v+s)}` records per tuple. -/
  recs : ∀ τ < Λ.nTup, (l1TupRecs x Λ τ : ℝ) ≤
    π.C * (x.L.n : ℝ) ^ (2 - π.vs + π.δ) * poolFac x.L.n x.Pn
  /-- Exchanges stay below the label length (Liu checks `1 − b − cx > 0`). -/
  exchLe : ∀ τ < Λ.nTup, (Λ.exch τ : ℝ) ≤ Nat.log 2 x.L.n + π.C
  rectRows : ∀ τ < Λ.nTup, ∀ D₀ < x.nPt, ((l1RectRows x Λ τ D₀).card : ℝ) ≤
    π.C * (x.L.n : ℝ) ^ (1 - π.s + π.δ) * (2 : ℝ) ^ (-(Λ.exch τ : ℝ))
  rectNames : ∀ τ < Λ.nTup, ∀ D₀ < x.nPt, ((l1RectNames x Λ τ D₀).card : ℝ) ≤
    π.C * (x.L.n : ℝ) ^ (1 - (π.vs - π.s) + π.δ) * (2 : ℝ) ^ (-(Λ.exch τ : ℝ)) *
      poolFac x.L.n x.Pn
  compl : ∀ τ < Λ.nTup, ∀ k u, (l1TupCompl x Λ τ k u : ℝ) ≤
    π.C * (x.L.n : ℝ) ^ π.δ * (2 : ℝ) ^ (Λ.exch τ : ℝ)

end Modular
end APSPResearch

end
end

section

@[expose] public section


namespace APSPResearch
namespace Modular

/-- Top-level certificate data (see module doc). Population order: SN, DN, SK, DK, DS, DD. -/
structure CertTop where
  b0 : ℚ
  p : ℚ
  x0 : ℚ
  xD : ℚ
  nuStar : ℚ
  k : ℚ
  v : ℚ
  s : ℚ
  k0 : ℚ
  rho : ℚ
  pa : ℚ
  pb : ℚ
  xf : ℚ
  quotaF : List (ℕ × ℚ)
  quotaO : List (ℕ × ℚ)
  /-- `(power, fixed-section tilts, omitted-section tilts)`. -/
  tilts : List (ℚ × List ℚ × List ℚ)
  price : ℚ
  powers : List ℚ
  popA : List ℚ
  /-- `(stop, family index)`: family serves `(previous stop, stop]`, the first from `x0`. -/
  schedule : List (ℚ × ℕ)
  /-- Per family: order rate `w` and knots `(x, β)`. -/
  offers : List (ℚ × List (ℚ × ℚ))

namespace CertTop

variable (d : CertTop)

def c : ℚ := 1 - d.b0
/-- Fixed part `f = k − v − s − k₀`. -/
def f : ℚ := d.k - d.v - d.s - d.k0

/-- Section lengths from a quota at prime 17: `(target, source)`. -/
def secLen (rows : List (ℕ × ℚ)) : ℚ × ℚ :=
  let total := (rows.map Prod.snd).sum
  let src := (rows.map fun r => (((Finset.range 17).filter fun j => r.1.testBit j).card : ℚ) * r.2).sum
  (17 * total - src, src)

def mf : ℚ := (secLen d.quotaF).1
def po : ℚ := (secLen d.quotaO).2

/-- Primary axes (`root_rates`): bins `B`, rows `L`, middle `W`, and `R, M, D`. -/
def binB : ℚ := d.mf + 1 - d.p - d.po - d.k + d.k0 + d.s
def rowL : ℚ := 1 - d.s - d.mf + d.po - d.k0
def midW : ℚ := d.p + d.po + d.v + d.f

/-- Population `i`: power, intercept, slope `c(1/2 − t)`, penalty. -/
def pow (i : ℕ) : ℚ := d.powers.getD i 0
def popInt (i : ℕ) : ℚ := d.popA.getD i 0

def offerW (fam : ℕ) : ℚ := (d.offers.getD fam (0, [])).1

end CertTop

/-! ## Semantic population scores (prime 17, real logarithms) -/

/-- Family scheduled at a real exchange: the first stop `≥ x`. -/
noncomputable def CertTop.famAtR (d : CertTop) (x : ℝ) : ℕ :=
  ((d.schedule.find? fun s => decide (x ≤ (s.1 : ℝ))).map Prod.snd).getD 0

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
| stage | task | rate |
|---|---|---|
| S01 level-1 layout (frames, covers, tables, phases; deterministic), primary products, raw reads | `l1LayReadTask` | `L1Rate d a` |
| S2 debits of one tuple (families, levels 2–4, terminal) | `l1TupTask` | `TupRate d adm unit` |

`MomentRateHalf` is `MomentRate` with the pool count bounded by `n^{1−p+ε/2}` instead of
`n^{1−p+ε}` (see the restatement note in the doc, §1): every stage is linear in the number of
pools, and the primary product is charged at exactly `A`, so the pool slack must be a fixed
fraction of `ε`. The S01 rate is stated for every `Pn ≤ (κ+1) n^{2−p}` (regime slack `1`) with
the explicit linear pool factor `poolFac`; the S2 rates only for regime slack `γ ≤ η/2` (K-2).
-/

namespace APSPResearch
namespace Modular

open Filter Light

/-! ## The regime and the restated moment rate -/

/-- **Admissibility of the S01 call** (κ-free, decidable by `Nat.log` arithmetic), with
`L = ⌊log₂ n⌋`, slack bits `ℓ = ⌊log₂ L⌋ + 1` and `p = pn/pd`:
`n^p ≤ q·2^{ℓ+1}`, `Pn < n^{2−p}·2^{ℓ+1}`, `w < n^p·2^{ℓ+1}` (up to the `Nat.log` roundings), and
`2^{⌊.319·c·L⌋} ≤ q` (`c = .9969`), so that every family order divides `q` (`ordDvd`; the
largest offer is `w = .319`, and `p − .319c = 10⁻⁸ > 0`).
It holds eventually in `MomRegime κ γ` (`γ ≤ 1`) for every `κ` (`ModA1sAdm.l1Adm_eventually`). The
driver tests it and runs a brute-force `momTask` otherwise. -/
def l1AdmPars (n q Pn w : ℕ) : Prop :=
  (Nat.log 2 n + 1) * 31801111 ≤ 100000000 * (Nat.log 2 q + (Nat.log 2 (Nat.log 2 n) + 1)) ∧
    100000000 * Nat.log 2 Pn ≤
      168198889 * Nat.log 2 n + 100000000 * (Nat.log 2 (Nat.log 2 n) + 1) ∧
    100000000 * Nat.log 2 w ≤
      31801111 * Nat.log 2 n + 100000000 * (Nat.log 2 (Nat.log 2 n) + 1) ∧
    319 * 9969 * Nat.log 2 n ≤ 10000000 * Nat.log 2 q

instance (n q Pn w : ℕ) : Decidable (l1AdmPars n q Pn w) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-! ## Real-valued schedule quantities -/

namespace CertTop

variable (d : CertTop)

/-- Exchange rate of `e` bits at size `n`: `x = e / (c ⌊log₂ n⌋)` — a rational, so that the
family dispatch and the orders `r = 2^{⌊w c ⌊log₂ n⌋⌋}` are computable exactly (the real
`log₂ n` differs by a factor `1 + O(1/log n)`, i.e. a constant factor in every charge). -/
noncomputable def xOf (n e : ℕ) : ℝ := e / ((d.c : ℝ) * (Nat.log 2 n : ℝ))

/-- Level-1 constants from the certificate at slack `δ` and constant `C`. -/
noncomputable def l1Params (δ C : ℝ) : L1Params where
  δ := δ
  C := C
  A i := d.popInt i
  t i := d.pow i
  vs := d.v + d.s
  s := d.s
  kS := d.k
  e0 n := ⌈(d.x0 : ℝ) * d.c * (Nat.log 2 n : ℝ)⌉₊
  ord n e := ⌊(d.offerW (d.famAtR (d.xOf n e)) : ℝ) * d.c * (Nat.log 2 n : ℝ)⌋₊

end CertTop

/-! ## S01: layout, primary products and raw reads -/

/-- A moment instance with its level-1 record at `ly` (size `sz`), above the pool table. -/
structure L1Inst : Type where
  x : MomInst
  Λ : L1Layout
  ly : ℕ
  sz : ℕ

structure L1Inst.Pre (y : L1Inst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  mom : MomInst.Pre y.x μ fr
  wf : y.Λ.WF y.x
  at_ : y.Λ.At y.x.L.n y.x.Pn μ y.ly y.sz
  above : y.x.pt + y.x.L.n ≤ y.ly
  below : y.ly + y.sz ≤ fr

/-! ## S2: the debits of one tuple -/

/-- A tuple instance: a level-1 instance, a tuple `τ`, and (ghost) its hit count. -/
structure L1TupInst : Type where
  y : L1Inst
  τ : ℕ
  hits : ℕ

/-! ## Rate predicates -/

/-! ## Charges -/

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# ModA1: level-1 stage convention and its sequential composition

A **level-1 stage** (`A1Stage`) is a native task on a moment instance `x` and the base `ly` of the
level-1 record. Its arguments are `momTask.args x ++ [ly]`, with the free pointer last.
* `Pre x μ ly fr` describes what lies in memory when the stage is called.
* `Post x μ' ly fr'` describes what lies there afterwards, at the new free pointer
  `fr' = fr + res`.
* The result `res` is the number of cells the stage leaves in use, at most `sz` of the
  parameters.
* Below `ly` nothing changes except the output region (`KeptBut`).

`a1_seq_solves` composes two stages, the first called at `fr + c0` and the second at
`fr + c0 + resA`. `a1_top_solves` turns a stage into the S01 task `l1LayReadTask` by calling it
with `ly := fr`. Both work in one program, and `SolvesN.behind` places independent programs behind
each other.
-/

namespace APSPResearch
namespace Modular

open Light Filter

/-- A level-1 stage (see the module doc). -/
structure A1Stage where
  Pre : MomInst → (ℕ → ℤ) → ℕ → ℕ → Prop
  Post : MomInst → (ℕ → ℤ) → ℕ → ℕ → Prop
  sz : List ℕ → ℕ

/-- A solver placed behind another program, at the shifted entry. -/
theorem SolvesN.behind {task : TaskN} {P : Program} {p : ℕ} {T : List ℕ → ℕ}
    {need : List ℕ → Need} (h : SolvesN task P p T need) (Q : Program) :
    SolvesN task (Program.behind Q P) (p + Q.length) T need := by
  obtain ⟨body, hp, hb⟩ := h
  refine ⟨body.shift Q.length, Program.getElem?_behind_right Q hp, fun R lim d x μ fr hpre hok => ?_⟩
  exact (hb [] lim d x μ fr hpre hok |>.mono le_rfl fun _ h => h) |> fun h' => by
    have := (Ends.shift_append (by simpa using h') Q R)
    exact this

/-! ## Rates -/

theorem polyBound_mono {s s' k k' : ℕ} (hs : s ≤ s') (hk : k ≤ k') (ps : List ℕ) :
    polyBound s k ps ≤ polyBound s' k' ps := by
  unfold polyBound
  have h1 : 1 ≤ (ps.map (· + 1)).prod := by
    apply List.one_le_prod_of_one_le
    intro x hx; simp only [List.mem_map] at hx; obtain ⟨y, _, rfl⟩ := hx; omega
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hs) (Nat.pow_le_pow_right h1 hk)

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-! Do not edit. -/

namespace APSPResearch
namespace Modular

/-- The top-level certificate data of the 2.853868664 witness. -/
def modCertTop : CertTop where
  b0 := (31/10000 : ℚ)
  p := (31801111/100000000 : ℚ)
  x0 := (1049/100000 : ℚ)
  xD := (316/1000 : ℚ)
  nuStar := (612/100000 : ℚ)
  k := (8593988607233/50000000000000 : ℚ)
  v := (229359651651/25000000000000 : ℚ)
  s := (30999981/10000000000 : ℚ)
  k0 := (11374130319737/100000000000000 : ℚ)
  rho := (5935235006411/50000000000000 : ℚ)
  pa := (543013331371/100000000000000 : ℚ)
  pb := (1549999/500000000 : ℚ)
  xf := (564436034297/12500000000000 : ℚ)
  quotaF := [(4399, (4200220171/100000000000000 : ℚ)), (8783, (637072251/50000000000000 : ℚ)), (1335, (4130027949/25000000000000 : ℚ)), (8863, (2053860883/20000000000000 : ℚ)), (29719, (7755428171/50000000000000 : ℚ)), (128944, (77702338789/100000000000000 : ℚ)), (126952, (484885998047/100000000000000 : ℚ)), (130776, (47855669627/10000000000000 : ℚ)), (130932, (495929277857/100000000000000 : ℚ)), (129012, (122141615817/50000000000000 : ℚ)), (131052, (8918021011/25000000000000 : ℚ)), (131068, (215986404289/50000000000000 : ℚ))]
  quotaO := [(139, (54390674959/100000000000000 : ℚ)), (4119, (4306149950947/100000000000000 : ℚ)), (295, (30095259347/1250000000000 : ℚ)), (395, (424439996533/100000000000000 : ℚ)), (2127, (138995904529/50000000000000 : ℚ)), (663, (13619939771/25000000000000 : ℚ))]
  tilts := [((12305/18014 : ℚ), [(2049533076226603/100000000000000 : ℚ), (2049533197554053/100000000000000 : ℚ), (2049532939127163/100000000000000 : ℚ), (2316468508866961/100000000000000 : ℚ), (1158234444579159/50000000000000 : ℚ), (3363063614358159/100000000000000 : ℚ), (762851776647887/20000000000000 : ℚ), (3814258713707343/100000000000000 : ℚ), (173282473496039/4000000000000 : ℚ), (2166030872566233/50000000000000 : ℚ), (985530129357333/20000000000000 : ℚ), (2805511412308741/50000000000000 : ℚ)], [(522081445939837/100000000000000 : ℚ), (720194088734271/100000000000000 : ℚ), (720194632042177/100000000000000 : ℚ), (720196976283107/100000000000000 : ℚ), (498452720249937/50000000000000 : ℚ), (124613422632163/12500000000000 : ℚ)]), ((4731/9976 : ℚ), [(827677062878723/100000000000000 : ℚ), (103456189983683/12500000000000 : ℚ), (827675320676267/100000000000000 : ℚ), (900103216386841/100000000000000 : ℚ), (450071210119079/50000000000000 : ℚ), (72558198501341/6250000000000 : ℚ), (1264801795388977/100000000000000 : ℚ), (1264809515746299/100000000000000 : ℚ), (1378812838471553/100000000000000 : ℚ), (275763007399489/20000000000000 : ℚ), (94005290131199/6250000000000 : ℚ), (1641587295111551/100000000000000 : ℚ)], [(7932323424631/2500000000000 : ℚ), (198832219524899/50000000000000 : ℚ), (397663039040689/100000000000000 : ℚ), (397658618984047/100000000000000 : ℚ), (19966358570557/4000000000000 : ℚ), (124788871757397/25000000000000 : ℚ)])]
  price := (27390869176569/12500000000000 : ℚ)
  powers := [(12305/18014 : ℚ), (12305/18014 : ℚ), (4731/9976 : ℚ), (4731/9976 : ℚ), (12305/18014 : ℚ), (12305/18014 : ℚ)]
  popA := [(23947657/500000000 : ℚ), (23947657/500000000 : ℚ), (1240849/250000000 : ℚ), (1240849/250000000 : ℚ), (23947657/500000000 : ℚ), (47895313/1000000000 : ℚ)]
  schedule := [((23/500 : ℚ), 39), ((29/400 : ℚ), 32), ((21/200 : ℚ), 33), ((13/100 : ℚ), 34), ((63/400 : ℚ), 35), ((353/2000 : ℚ), 36), ((3919945017/20000000000 : ℚ), 37), ((2577175763/12500000000 : ℚ), 38), ((20668344933/100000000000 : ℚ), 10), ((10354908163/50000000000 : ℚ), 4), ((10402662549/50000000000 : ℚ), 5), ((20867966519/100000000000 : ℚ), 28), ((20929983367/100000000000 : ℚ), 1), ((420286383/2000000000 : ℚ), 9), ((8427/40000 : ℚ), 8), ((2121/10000 : ℚ), 7), ((4299/20000 : ℚ), 25), ((4381/20000 : ℚ), 12), ((22319873287/100000000000 : ℚ), 23), ((11314016599/50000000000 : ℚ), 2), ((11438799859/50000000000 : ℚ), 13), ((289/1250 : ℚ), 6), ((471/2000 : ℚ), 14), ((481/2000 : ℚ), 15), ((491/2000 : ℚ), 16), ((501/2000 : ℚ), 17), ((511/2000 : ℚ), 18), ((521/2000 : ℚ), 19), ((531/2000 : ℚ), 21), ((5408955471/20000000000 : ℚ), 22), ((5491/20000 : ℚ), 20), ((13863985731/50000000000 : ℚ), 0), ((27942655729/100000000000 : ℚ), 24), ((28081323197/100000000000 : ℚ), 29), ((28219048507/100000000000 : ℚ), 26), ((28288603771/100000000000 : ℚ), 27), ((28348615401/100000000000 : ℚ), 3), ((14182234889/50000000000 : ℚ), 11), ((293/1000 : ℚ), 30), ((79/250 : ℚ), 31)]
  offers := [
    ((319/1000 : ℚ), [((2741/10000 : ℚ), (1487751822909/10000000000000 : ℚ)), ((11/40 : ℚ), (11638660759/78125000000 : ℚ)), ((2777/10000 : ℚ), (59750169753/400000000000 : ℚ))]),
    ((319/1000 : ℚ), [((1033/5000 : ℚ), (340647295053/2500000000000 : ℚ)), ((2093/10000 : ℚ), (1369044527659/10000000000000 : ℚ))]),
    ((319/1000 : ℚ), [((223/1000 : ℚ), (1395433867927/10000000000000 : ℚ)), ((91/400 : ℚ), (280327934289/2000000000000 : ℚ))]),
    ((319/1000 : ℚ), [((2827/10000 : ℚ), (1502988522303/10000000000000 : ℚ)), ((5667/20000 : ℚ), (1504235680389/10000000000000 : ℚ)), ((71/250 : ℚ), (1505175762809/10000000000000 : ℚ))]),
    ((319/1000 : ℚ), [((41/200 : ℚ), (135985070909/1000000000000 : ℚ)), ((4123/20000 : ℚ), (681319570481/5000000000000 : ℚ)), ((2073/10000 : ℚ), (1365174963067/10000000000000 : ℚ))]),
    ((319/1000 : ℚ), [((2059/10000 : ℚ), (68089152513/500000000000 : ℚ)), ((8259/40000 : ℚ), (681592470983/5000000000000 : ℚ)), ((1041/5000 : ℚ), (1367045031471/10000000000000 : ℚ))]),
    ((319/1000 : ℚ), [((1137/5000 : ℚ), (350891868317/2500000000000 : ℚ)), ((29/125 : ℚ), (28218925249/200000000000 : ℚ))]),
    ((319/1000 : ℚ), [((4207/20000 : ℚ), (1370939306311/10000000000000 : ℚ)), ((2127/10000 : ℚ), (1376163876507/10000000000000 : ℚ))]),
    ((319/1000 : ℚ), [((209/1000 : ℚ), (42731161811/312500000000 : ℚ)), ((21/100 : ℚ), (136983349783/1000000000000 : ℚ)), ((211/1000 : ℚ), (686090793817/5000000000000 : ℚ))]),
    ((319/1000 : ℚ), [((417/2000 : ℚ), (1366652720081/10000000000000 : ℚ)), ((8357/40000 : ℚ), (1367688495329/10000000000000 : ℚ)), ((4187/20000 : ℚ), (2673286907/19531250000 : ℚ)), ((1051/5000 : ℚ), (34267500437/250000000000 : ℚ))]),
    ((319/1000 : ℚ), [((41/200 : ℚ), (54409184153/400000000000 : ℚ)), ((2059/10000 : ℚ), (68118206487/500000000000 : ℚ)), ((4127/20000 : ℚ), (681668110479/5000000000000 : ℚ)), ((517/2500 : ℚ), (1364246149823/10000000000000 : ℚ))]),
    ((319/1000 : ℚ), [((5669/20000 : ℚ), (30088516429/200000000000 : ℚ)), ((22689/80000 : ℚ), (376166095103/2500000000000 : ℚ)), ((11351/40000 : ℚ), (94056306913/625000000000 : ℚ)), ((2841/10000 : ℚ), (752683982911/5000000000000 : ℚ))]),
    ((319/1000 : ℚ), [((134/625 : ℚ), (689494029747/5000000000000 : ℚ)), ((549/2500 : ℚ), (1387636401547/10000000000000 : ℚ))]),
    ((319/1000 : ℚ), [((1127/5000 : ℚ), (350113889121/2500000000000 : ℚ)), ((1153/5000 : ℚ), (175888811983/1250000000000 : ℚ))]),
    ((319/1000 : ℚ), [((144/625 : ℚ), (88102072021/625000000000 : ℚ)), ((589/2500 : ℚ), (28338884177/200000000000 : ℚ))]),
    ((319/1000 : ℚ), [((1177/5000 : ℚ), (709340325961/5000000000000 : ℚ)), ((1203/5000 : ℚ), (1426480539309/10000000000000 : ℚ))]),
    ((319/1000 : ℚ), [((601/2500 : ℚ), (713832153957/5000000000000 : ℚ)), ((307/1250 : ℚ), (717855808049/5000000000000 : ℚ))]),
    ((319/1000 : ℚ), [((1227/5000 : ℚ), (287309801791/2000000000000 : ℚ)), ((1253/5000 : ℚ), (1444785804783/10000000000000 : ℚ))]),
    ((319/1000 : ℚ), [((313/1250 : ℚ), (45167608053/312500000000 : ℚ)), ((639/2500 : ℚ), (363441891559/2500000000000 : ℚ))]),
    ((319/1000 : ℚ), [((1277/5000 : ℚ), (1454165480657/10000000000000 : ℚ)), ((1303/5000 : ℚ), (731838463969/5000000000000 : ℚ))]),
    ((319/1000 : ℚ), [((27/100 : ℚ), (1479601235287/10000000000000 : ℚ)), ((217/800 : ℚ), (1482436047209/10000000000000 : ℚ)), ((11/40 : ℚ), (1489469317469/10000000000000 : ℚ))]),
    ((319/1000 : ℚ), [((651/2500 : ℚ), (292559278301/2000000000000 : ℚ)), ((166/625 : ℚ), (1472538604701/10000000000000 : ℚ))]),
    ((319/1000 : ℚ), [((1327/5000 : ℚ), (1471347545747/10000000000000 : ℚ)), ((1353/5000 : ℚ), (370333211939/2500000000000 : ℚ))]),
    ((319/1000 : ℚ), [((437/2000 : ℚ), (21665763701/156250000000 : ℚ)), ((879/4000 : ℚ), (694635668417/5000000000000 : ℚ)), ((447/2000 : ℚ), (697261648107/5000000000000 : ℚ))]),
    ((319/1000 : ℚ), [((277/1000 : ℚ), (1492572854211/10000000000000 : ℚ)), ((5581/20000 : ℚ), (187079203151/1250000000000 : ℚ)), ((2811/10000 : ℚ), (1499456732703/10000000000000 : ℚ))]),
    ((319/1000 : ℚ), [((423/2000 : ℚ), (686424519651/5000000000000 : ℚ)), ((431/2000 : ℚ), (1381377352111/10000000000000 : ℚ))]),
    ((319/1000 : ℚ), [((351/1250 : ℚ), (1499663766337/10000000000000 : ℚ)), ((1127/4000 : ℚ), (300290150317/2000000000000 : ℚ)), ((2827/10000 : ℚ), (1502803637419/10000000000000 : ℚ))]),
    ((319/1000 : ℚ), [((2821/10000 : ℚ), (375474067277/2500000000000 : ℚ)), ((22603/80000 : ℚ), (1502811480513/10000000000000 : ℚ)), ((5677/20000 : ℚ), (1504774809529/10000000000000 : ℚ))]),
    ((319/1000 : ℚ), [((1027/5000 : ℚ), (1359989341021/10000000000000 : ℚ)), ((2081/10000 : ℚ), (1366508659461/10000000000000 : ℚ)), ((209/1000 : ℚ), (1368437019549/10000000000000 : ℚ))]),
    ((319/1000 : ℚ), [((279/1000 : ℚ), (1496705732077/10000000000000 : ℚ)), ((11179/40000 : ℚ), (748812520711/5000000000000 : ℚ)), ((2809/10000 : ℚ), (749826769647/5000000000000 : ℚ))]),
    ((319/1000 : ℚ), [((27/100 : ℚ), (1471573498877/10000000000000 : ℚ)), ((141/500 : ℚ), (1500733043299/10000000000000 : ℚ)), ((57/200 : ℚ), (150798962837/1000000000000 : ℚ)), ((147/500 : ℚ), (1529633512163/10000000000000 : ℚ))]),
    ((319/1000 : ℚ), [((73/250 : ℚ), (152480191721/1000000000000 : ℚ)), ((159/500 : ℚ), (1586427094847/10000000000000 : ℚ))]),
    ((301/1000 : ℚ), [((9/200 : ℚ), (702742103459/5000000000000 : ℚ)), ((3/40 : ℚ), (1417129563361/10000000000000 : ℚ))]),
    ((31/100 : ℚ), [((7/100 : ℚ), (1410202708641/10000000000000 : ℚ)), ((11/100 : ℚ), (1405307912983/10000000000000 : ℚ))]),
    ((63/200 : ℚ), [((1/10 : ℚ), (282236249141/2000000000000 : ℚ)), ((13/100 : ℚ), (1387350909709/10000000000000 : ℚ))]),
    ((301/1000 : ℚ), [((13/100 : ℚ), (1383050269879/10000000000000 : ℚ)), ((33/200 : ℚ), (1377166477769/10000000000000 : ℚ))]),
    ((38/125 : ℚ), [((3/20 : ℚ), (276037245793/2000000000000 : ℚ)), ((37/200 : ℚ), (685597786561/5000000000000 : ℚ))]),
    ((31/100 : ℚ), [((21/125 : ℚ), (86003507527/625000000000 : ℚ)), ((41/200 : ℚ), (17037966011/125000000000 : ℚ))]),
    ((319/1000 : ℚ), [((47/250 : ℚ), (1369782420383/10000000000000 : ℚ)), ((103/500 : ℚ), (21297447473/156250000000 : ℚ)), ((129/625 : ℚ), (681424535733/5000000000000 : ℚ)), ((43/200 : ℚ), (271712835969/2000000000000 : ℚ))]),
    ((153/500 : ℚ), [((1/100 : ℚ), (1413441699359/10000000000000 : ℚ)), ((13/1250 : ℚ), (706690912591/5000000000000 : ℚ)), ((47/1000 : ℚ), (351818820933/2500000000000 : ℚ))])]

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
Every statement here is
self-contained (no native semantics) except `modA_read_split` / `modA_own_mom`, which are about
the level-1 semantics of `ModASem`.
-/

namespace APSPResearch
namespace Modular

open Finset

/-! ## R1 on the level-1 layout -/

/-! ## Rate theorem (Liu (P), frontier §3, §6) -/

/-! ## Scores (Liu "Pricing the ordered maps") -/

/-- Binary entropy numerator `E(m,f) = (m+f)log(m+f) − m log m − f log f` (bits). -/
noncomputable def entE (m f : ℝ) : ℝ :=
  (m + f) * Real.logb 2 (m + f) - m * Real.logb 2 m - f * Real.logb 2 f

set_option linter.unusedVariables false in
/-- **MA-P2 modal binomial term.** `2^{E(m,f)} ≤ (m+f+1) C(m+f, f)`. -/
def modA_binom_entropy.stmt (m f : ℕ) (_ :
    (2 : ℝ) ^ entE m f ≤ (m + f + 1 : ℝ) * ((m + f).choose f : ℝ)) :
    Prop := True


/-! ## Deterministic choices (R5) -/

set_option linter.unusedVariables false in
/-- **MA-D3 neighbour prefixes** (Liu "A smaller tensor", frontier §5 support): for a uniform
permutation of `N` names, the chance that a prefix of `B` positions holds at least `h` of `S`
marked names is at most `(|S| B / N)^h / h!`. -/
def modA_prefix_bound.stmt (N B h : ℕ) (S : Finset (Fin N)) (hB : B ≤ N) (hN : 0 < N) (_ :
    ((univ : Finset (Equiv.Perm (Fin N))).filter fun σ =>
        h ≤ (S.filter fun s => (σ s : ℕ) < B).card).card ≤
      (N.factorial : ℝ) * ((S.card : ℝ) * B / N) ^ h / h.factorial) :
    Prop := True

/-! ## Transposed branch (frontier §4, risk review §2) -/

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
S01 is the chain of six level-1 stages (`A1Stage`,
`ModA1Seq`), called with `ly := fr`. The level-1 record (`L1Layout.At`, 18 tables, header of
36 cells) lies at `ly`, and every later stage writes above it.

| stage | doc | Pre → Post | rate |
|---|---|---|---|
| `a1Static δ C` | N1a–N1g | moment instance → static layout `Λ` (`Static`, `Shape`) at `ly` | setup |
| `a1Hist δ C` | N1h | static layout → also the histograms `a1HistWords` just below `fr`, and `a1HistQWords` (order `q`) below them | setup |
| `a1Phase δ C C'` | N1i (+ M1h) | layout and histograms → the phases: `Λ` valid (`Valid` at `C'`) | setup |
| `a1Install δ C` | N2a | valid layout → the left and right cyclic arrays `a1InstWords` | setup |
| `a1IncProd δ C` | N2b | arrays → the per-bin products `a1ProdWords` | primary |
| `a1Reads δ C` | N2c | products → the raw reads `l1RawWords` over the output region | setup |

The output of a stage that a later stage reads lies **directly below the later stage's free
pointer**, with a size the later stage computes from the parameters and the record header
(`a1HistSize`, `a1InstSize`, `a1ProdSize`). No context cells are needed.

All predicates are about `L1Layout` (ModAFmt/ModASem), plus three dense formats:
* the histograms at every order `ρ ≤ a1RhoMax n`;
* the left and right cyclic arrays of every bin;
* the products of every bin.
-/

namespace APSPResearch
namespace Modular

open Light

/-- Level-1 constants at slack `δ` and constant `C`. -/
noncomputable abbrev a1π (δ C : ℝ) : L1Params := modCertTop.l1Params δ C

/-! ## The static layout (everything but the phases) -/

/-- **Static layout** at `π`: the fields of `Valid` that do not depend on the phases. -/
structure L1Layout.Static (x : MomInst) (Λ : L1Layout) (π : L1Params) : Prop where
  wf : Λ.WF x
  runs : (Λ.nRun : ℝ) ≤ π.C * (Real.log x.L.n + 1) ^ 2
  wordLen : (Λ.nb : ℝ) ≤ π.C * (Real.log x.L.n + 1)
  tups : (Λ.nTup : ℝ) ≤ π.C * (x.L.n : ℝ) ^ (2 * π.vs + π.kS + π.δ)
  excl : ∀ τ < Λ.nTup, π.e0 x.L.n ≤ Λ.exch τ
  pop : ∀ i < 6, (∑ τ ∈ (Finset.range Λ.nTup).filter (fun τ => Λ.cls τ = i),
      (2 : ℝ) ^ (-(π.t i) * Λ.exch τ)) ≤
    π.C * (x.L.n : ℝ) ^ (π.vs - π.A i + π.δ)
  ordDvd : ∀ τ < Λ.nTup, 2 ^ π.ord x.L.n (Λ.exch τ) ∣ x.L.q
  cand : ∀ τ < Λ.nTup, ((l1TupCand x Λ τ).card : ℝ) ≤
    π.C * (x.L.n : ℝ) ^ (2 - π.vs + π.δ) * (2 : ℝ) ^ (-(Λ.exch τ : ℝ)) * poolFac x.L.n x.Pn
  recs : ∀ τ < Λ.nTup, (l1TupRecs x Λ τ : ℝ) ≤
    π.C * (x.L.n : ℝ) ^ (2 - π.vs + π.δ) * poolFac x.L.n x.Pn
  exchLe : ∀ τ < Λ.nTup, (Λ.exch τ : ℝ) ≤ Nat.log 2 x.L.n + π.C
  rectRows : ∀ τ < Λ.nTup, ∀ D₀ < x.nPt, ((l1RectRows x Λ τ D₀).card : ℝ) ≤
    π.C * (x.L.n : ℝ) ^ (1 - π.s + π.δ) * (2 : ℝ) ^ (-(Λ.exch τ : ℝ))
  rectNames : ∀ τ < Λ.nTup, ∀ D₀ < x.nPt, ((l1RectNames x Λ τ D₀).card : ℝ) ≤
    π.C * (x.L.n : ℝ) ^ (1 - (π.vs - π.s) + π.δ) * (2 : ℝ) ^ (-(Λ.exch τ : ℝ)) *
      poolFac x.L.n x.Pn
  compl : ∀ τ < Λ.nTup, ∀ k u, (l1TupCompl x Λ τ k u : ℝ) ≤
    π.C * (x.L.n : ℝ) ^ π.δ * (2 : ℝ) ^ (Λ.exch τ : ℝ)
  /-- Candidate terms over `q` (the mean of the signed visits under uniform phases): `n` columns
  times the foreign records, at most `C q n^{3−p+kS+δ}` times the pool factor. N1i turns it into
  `Valid.visits` by a Markov term in the phase potential. -/
  visT : (x.L.n : ℝ) * ∑ τ ∈ Finset.range Λ.nTup, (l1TupRecs x Λ τ : ℝ) ≤
    π.C * x.L.q * (x.L.n : ℝ) ^ (3 - (modP : ℝ) + π.kS + π.δ) * poolFac x.L.n x.Pn

/-- Bin index `run * nBin + bin` of a point. -/
def L1Layout.binIx (Λ : L1Layout) (p : ℕ) : ℕ := Λ.run p * Λ.nBin + Λ.bin p

/-- Dimensions of the restricted incidence pattern (Liu (inc)) at block size `M`. -/
abbrev a1Dims (M : ℕ) : ShareDims := ShareDims.ofAxes modPrimaryAxes M

/-!
Digits and packing in base `b` (computable, so the Light natives can read them). A block code
`c < b^t` is the sequence of its digits `a1Dig b i c`, `i < t`. -/

/-- Digit `i` of `c` in base `b`. -/
def a1Dig (b i c : ℕ) : ℕ := c / b ^ i % b

/-- Pack the digits `f 0, …, f (t-1)` in base `b`. -/
def a1Pack (b : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | t + 1, f => f 0 + b * a1Pack b t (fun i => f (i + 1))

/-- Precision-indexed menu exponent `j = 2 * 2 ^ (2 ^ 43 * N)` (`M = 2 ^ j`). -/
def a1MExpN (N : ℕ) : ℕ := 2 * 2 ^ (2 ^ 43 * N)

/-- Exponent `j` of the block-size menu `M = 2 ^ j`. Chosen large enough (depending on `δ` only,
through `N = ⌈2 / δ⌉₊ + 2^20 = a1sPrec δ`) that the grouped incidence sizing `a1IncG_MenuOk N j`
holds directly for every `δ > 0`. -/
noncomputable def a1MExp (δ : ℝ) : ℕ :=
  a1MExpN (⌈(2 : ℝ) / δ⌉₊ + 2 ^ 20)

/-- **Block-size menu.** The block size of the incidence product depends on `δ` only (not on `n`),
as `modIncProd_rate` needs a finite menu: `M = 2 ^ a1MExp δ`. -/
noncomputable def a1M (δ : ℝ) : ℕ := 2 ^ a1MExp δ

/-- Number of neighbour ordinals per block (Liu: at most `m = O(M)` neighbours per prefix). -/
noncomputable abbrev a1Eo (δ : ℝ) : ℕ := a1M δ

/-- The `ACU` coordinate of block `i` of a row code (a block digit `r < AC · ACU · CU` decodes to
`AC = r % AC`, `ACU = r / AC % ACU`, `CU = r / AC / ACU % CU`). -/
def a1RowAcu (d : ShareDims) (code i : ℕ) : ℕ :=
  a1Dig (d.AC * d.ACU * d.CU) i code / d.AC % d.ACU

/-- The `CU` coordinate of block `i` of a row code. -/
def a1RowCu (d : ShareDims) (code i : ℕ) : ℕ :=
  a1Dig (d.AC * d.ACU * d.CU) i code / d.AC / d.ACU % d.CU


/-! ### Compact serialized incidence plan at the end of `Λ.frames` (table 10) -/

namespace A1IncPlan

def word (Λ : L1Layout) (k : ℕ) : ℕ :=
  (Λ.frames.getD (Λ.frames.length - (k + 1)) 0).toNat

def blockCount (Λ : L1Layout) : ℕ := word Λ 0

def cells (d : ShareDims) (Λ : L1Layout) : ℕ :=
  1 + d.ACU * d.ABU + Λ.nRun * Λ.nBin * (Λ.nRow + Λ.nMid)

def lookup (d : ShareDims) (Λ : L1Layout) (a b : ℕ) : ℕ :=
  word Λ (1 + a * d.ABU + b)

def rowCode (d : ShareDims) (Λ : L1Layout) (β ρ : ℕ) : ℕ :=
  word Λ (1 + d.ACU * d.ABU + β * Λ.nRow + ρ)

def base (d : ShareDims) (Λ : L1Layout) (β μ : ℕ) : ℕ :=
  word Λ (1 + d.ACU * d.ABU + Λ.nRun * Λ.nBin * Λ.nRow + β * Λ.nMid + μ)

def radix (d : ShareDims) (E : ℕ) : ℕ := d.AB * (d.ABU / E)

def expand (A E z e : ℕ) : ℕ := z % A + A * (z / A * E + e)


def accepts (d : ShareDims) (Λ : L1Layout) (E r z i u : ℕ) : Bool :=
  lookup d Λ (a1RowAcu d r i) (expand d.AB E (a1Dig (radix d E) i z) u / d.AB % d.ABU)
    == a1RowCu d r i + 1



/-- Concrete readiness of the compact incidence plan stored at the end of `Λ.frames`. -/
structure Ready (x : MomInst) (Λ : L1Layout) (d : ShareDims) (E : ℕ) : Prop where
  fits : cells d Λ ≤ Λ.frames.length
  nonneg : ∀ k < cells d Λ, 0 ≤ Λ.frames.getD (Λ.frames.length - (k + 1)) 0
  ab : 0 < d.AB
  abu : E ≤ d.ABU
  pos : 0 < E
  row_lt : ∀ β < Λ.nRun * Λ.nBin, ∀ ρ < Λ.nRow,
    rowCode d Λ β ρ < (d.AC * d.ACU * d.CU) ^ blockCount Λ
  row_inj : ∀ β < Λ.nRun * Λ.nBin, Set.InjOn (rowCode d Λ β) (Set.Iio Λ.nRow)
  base_lt : ∀ β < Λ.nRun * Λ.nBin, ∀ μ < Λ.nMid,
    base d Λ β μ < radix d E ^ blockCount Λ
  base_inj : ∀ β < Λ.nRun * Λ.nBin, Set.InjOn (base d Λ β) (Set.Iio Λ.nMid)
  cover : ∀ β < Λ.nRun * Λ.nBin, ∀ D < x.nPt, Λ.binIx D = β → ∀ k ∈ x.names D,
    x.EXv (D / x.Pn) k = 1 → ∀ i < blockCount Λ, ∃ u < E,
      accepts d Λ E (rowCode d Λ β (Λ.row D)) (base d Λ β (Λ.mid (D / x.Pn) k)) i u = true

end A1IncPlan

/-- **Restricted incidence shape** (Lemma address, tensor (inc)), concrete native-accessible version.
The compact incidence plan (`A1IncPlan.Ready`) is stored at the end of `Λ.frames` (table 10), so
N2b (`modA1_incprod`) reads `blockCount`, `lookup`, `rowCode`, and `base` directly from memory. -/
def L1Layout.IncShape (x : MomInst) (Λ : L1Layout) (δ C : ℝ) : Prop :=
  A1IncPlan.Ready x Λ (a1Dims (a1M δ)) (a1Eo δ) ∧
  x.L.n ≤ 2 ^ (a1M δ * A1IncPlan.blockCount Λ) ∧
  (2 : ℝ) ^ (a1M δ * A1IncPlan.blockCount Λ) ≤ C * (x.L.n : ℝ) ^ (1 + δ)

/-- **Shape** of the primary products: bin, row and middle counts at the rates
`B, L, W` of Lemma address, and the restricted tensor. Independent of the phases. -/
structure L1Layout.Shape (x : MomInst) (Λ : L1Layout) (δ C : ℝ) : Prop where
  bins : ((Λ.nRun * Λ.nBin : ℕ) : ℝ) ≤
    C * (x.L.n : ℝ) ^ ((modCertTop.binB : ℝ) + δ) * poolFac x.L.n x.Pn
  rows : (Λ.nRow : ℝ) ≤ C * (x.L.n : ℝ) ^ ((modCertTop.rowL : ℝ) + δ)
  mids : (Λ.nMid : ℝ) ≤ C * (x.L.n : ℝ) ^ ((modCertTop.midW : ℝ) + δ)
  inc : Λ.IncShape x δ C

/-! ## Histograms (N1h) -/

/-- The largest family order (bits): `⌊w_max c ⌊log₂ n⌋⌋`, `w_max = .319`. -/
noncomputable def a1RhoMax (n : ℕ) : ℕ :=
  ⌊((319 / 1000 : ℚ) : ℝ) * (modCertTop.c : ℝ) * (Nat.log 2 n : ℝ)⌋₊

/-- The histograms at orders `ρ ≤ a1RhoMax n`: block `ρ` at offset `n² (2^ρ − 1)`, cell
`(i n + k) 2^ρ + d` holding `l1Hist ρ (i Pn) k d` (it depends on `R` only through `R / Pn`). -/
def a1HistWords (x : MomInst) (ρm : ℕ) : List ℤ :=
  (List.range (ρm + 1)).flatMap fun ρ =>
    (List.range (x.L.n * x.L.n * 2 ^ ρ)).map fun t =>
      (l1Hist x ρ (t / 2 ^ ρ / x.L.n * x.Pn) (t / 2 ^ ρ % x.L.n) (t % 2 ^ ρ : ℕ) : ℤ)

/-- Their size. -/
def a1HistSize (n ρm : ℕ) : ℕ := n * n * (2 ^ (ρm + 1) - 1)

/-- Histogram at `(R, k)` modulo `q` (full order): the `j` with `EY_{kj} = 1` and
`Y_{kj} − Z_{ij} ≡ d (mod q)`. N1i needs it for the visits term once a phase is fully fixed. -/
def l1HistQ (x : MomInst) (R k : ℕ) (d : ℤ) : ℕ :=
  ((Finset.range x.L.n).filter fun j =>
    x.EYv k j = 1 ∧ (x.Yv k j - x.Zv (R / x.Pn) j - d) % (x.L.q : ℤ) = 0).card

/-- The order-`q` histograms: cell `(i n + k) q + d` holding `l1HistQ (i Pn) k d`. -/
def a1HistQWords (x : MomInst) : List ℤ :=
  (List.range (x.L.n * x.L.n * x.L.q)).map fun t =>
    (l1HistQ x (t / x.L.q / x.L.n * x.Pn) (t / x.L.q % x.L.n) (t % x.L.q : ℕ) : ℤ)

/-- Their size. -/
def a1HistQSize (n q : ℕ) : ℕ := n * n * q

/-! ## Cyclic arrays and products (N2a–N2c) -/

/-! ## The stage predicates -/

/-! ## The stages -/

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
N1i chooses the level-1 phases `λ_p ∈ [0, q)`. `q` need not be a power of two; only the orders
`2^{ord τ}` divide it. So a phase is split as `λ = lo + 2^{ρ*} hi`:
* `ρ* = a1pRho n q` is the largest `b ≤ a1RhoMax n` with `2^b ∣ q`. Every tuple order satisfies
  `ord τ ≤ ρ*`, so the band tests depend on `lo` only.
* `lo < 2^{ρ*}` is chosen bit by bit. The objective is the band potential of
  `ModAphCore.exists_phases` (centered `2d`-moments, truncated-EGF product trees) plus the
  Markov visits term `a1pMlow / (2m)`.
* `hi < m = q / 2^{ρ*}` is chosen point by point, by trying all `m` values. Only the visits term
  depends on it. Its conditional mean given `lo` is `a1pMlow lo`, computed from the order-`2^{ρ*}`
  histograms, and the exact term uses the order-`q` histograms `a1HistQWords`.

| stage | Pre → Post | memory just below `fr` |
|---|---|---|
| `a1pCol δ C` | `a1S2` → `a1pQ1` | adds the colours of the live pairs (`a1pColWords`) |
| `a1pLow δ C C₂` | `a1pQ1` → `a1pQ3` | adds the low phases `lo` (`n Pn` cells) |
| `a1pHigh δ C C₂ C'` | `a1pQ3` → `a1S3` | writes `lam = lo + 2^{ρ*} hi` into the record |

Layout of `a1pQ3`, from the bottom: record at `ly`, `a1HistQWords`, `a1HistWords`, the colour
block (`a1pColSize`), `lo`, then `fr`.
-/

namespace APSPResearch
namespace Modular

open Light

/-- `ρ*`: the largest `b ≤ a1RhoMax n` with `2^b ∣ q`. -/
noncomputable def a1pRho (n q : ℕ) : ℕ := Nat.findGreatest (fun b => 2 ^ b ∣ q) (a1RhoMax n)

/-- The number of high digits: `m = q / 2^{ρ*}`. -/
noncomputable def a1pM (n q : ℕ) : ℕ := q / 2 ^ a1pRho n q

/-- A point is **live** if its pool has a name: only live donors carry weight. -/
def a1pLive (x : MomInst) (D : ℕ) : Prop := (x.names D).Nonempty

instance (x : MomInst) (D : ℕ) : Decidable (a1pLive x D) :=
  inferInstanceAs (Decidable (x.names D).Nonempty)

/-! ## Colours (the three matchings of every tuple) -/

/-- **Proper colouring** of the live foreign pairs. If two consecutive live pairs `D → R → R'`
belong to one tuple, they get different colours. So for each tuple and colour, the live pairs of
that colour form a matching whose receivers are never its donors (`ModAphCore.shear`). -/
structure a1pColOK (x : MomInst) (Λ : L1Layout) (col : ℕ → ℕ → ℕ) : Prop where
  lt3 : ∀ D < x.nPt, ∀ R < x.nPt, col D R < 3
  proper : ∀ D < x.nPt, ∀ R < x.nPt, ∀ R' < x.nPt, D ≠ R → R ≠ R' →
    Λ.Share D R → Λ.Share R R' → Λ.tup D R = Λ.tup R R' →
    a1pLive x D → a1pLive x R → col D R ≠ col R R'

/-- The colour table, aligned with `L1Layout.pairWords`: cell `pairPtr s + a g + b` of group `s`
holds `col D R` for the members `D` (`a`) and `R` (`b`). It is meaningful on live foreign pairs
only; any value `< 3` elsewhere. -/
def a1pColWords (Λ : L1Layout) (col : ℕ → ℕ → ℕ) : List ℤ :=
  (List.range Λ.nGrp).flatMap fun s =>
    let a := Λ.rowPtr.getD s 0
    let g := Λ.grpLen s
    (List.range (g * g)).map fun t =>
      (col (Λ.rowPts.getD (a + t / g) 0) (Λ.rowPts.getD (a + t % g) 0) : ℤ)

/-- Size of the colour block: the length of the pair table. -/
def a1pColSize (Λ : L1Layout) : ℕ := Λ.pairWords.length

/-! ## The visits term -/

/-- **Conditional mean of the signed visits given the low phases** `lo`. The high digits are
uniform and independent, the donor is never the receiver, and an order-`q` count summed over the
`m` lifts is the order-`2^{ρ*}` count. So each candidate record contributes
`hist_{ρ*} · 2^{ρ*} / q`. -/
noncomputable def a1pMlow (x : MomInst) (Λ : L1Layout) (ρs : ℕ) (lo : ℕ → ℕ) : ℝ :=
  ∑ τ ∈ Finset.range Λ.nTup, ∑ R ∈ Finset.range x.nPt, ∑ D ∈ l1Donors x Λ τ R,
    ∑ k ∈ (x.names D).filter (fun k => x.EXv (D / x.Pn) k = 1),
      (l1Hist x ρs R k (-x.Xv (D / x.Pn) k + (lo R : ℤ) - (lo D : ℤ)) : ℝ) * 2 ^ ρs / x.L.q

/-- **What the low phases guarantee** at constant `C₂`:
* they are residues mod `2^{ρ*}`;
* every band test passes (the bands depend on `lo` only);
* the conditional visits mean is at the visits rate. -/
structure a1pLowOK (δ C₂ : ℝ) (x : MomInst) (Λ : L1Layout) (lo : ℕ → ℕ) : Prop where
  lt : ∀ p < x.nPt, lo p < 2 ^ a1pRho x.L.n x.L.q
  bands : ∀ τ < Λ.nTup, ∀ η,
    (l1BandLoad x { Λ with lam := lo } ((a1π δ C₂).ord x.L.n (Λ.exch τ)) τ η : ℝ) ≤
      2 * l1BandMean x { Λ with lam := lo } ((a1π δ C₂).ord x.L.n (Λ.exch τ)) τ η +
        C₂ * (x.L.n : ℝ) ^ δ * x.w * 2 ^ (η + 1)
  mlow : a1pMlow x Λ (a1pRho x.L.n x.L.q) lo ≤
    C₂ * (x.L.n : ℝ) ^ (3 - (modP : ℝ) + (a1π δ C₂).kS + δ) * poolFac x.L.n x.Pn

/-! ## Stage predicates -/

/-! ## The stages -/

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# ModA1pL core: point-by-point pessimistic estimator with integer rounding (abstract)

This file is the abstract selection theorem behind the native low-phase stage `a1p_low` (N1i-b).
It replaces the `2d`-moment potential with a **Chernoff-type product potential**, and the bit-by-bit
exposure with **all values at one point**. The two are equivalent for the guarantee, but this
version needs only integer arithmetic and no EGF product trees.

Setting (`Data`):
- points `Fin N`, phases `ph : Fin N → ZMod Q`;
- tests `θ : Θ` with source maps `src θ` (a matching: sources are not receivers, and every source
  has at most one receiver);
- integer ratios `num θ v z / den θ v` of the edges `(v, src θ v)` at `z = ph v − ph (src v)`,
  with `Σ_z num θ v z = Q · den θ v` (mean ratio one);
- Markov pairs `ξ : Ξ` with endpoints `R ξ, D ξ` and integer weights `H ξ` at `ph R − ph D`.

The points are fixed in order `0, 1, …, N−1`. After step `p`, the edges with both endpoints `< p`
are fixed:
- `P θ p` is the scaled test value. `P θ 0 = G0`, and `P θ (p+1) = ⌈P θ p · Π num / Π den⌉`, the
  product taken over the edges completed by point `p` (at most one per test);
- `Mh p` is the scaled Markov term: `Q·H` on fixed pairs and `Σ_z H` (the mean) on the others;
- `V = A Σ_θ P θ + B Mh`.

`Greedy`: each point takes a value minimizing `V (p+1)`. Since the average over the values at `p` is
at most `V p + A |Θ|` (one rounding per test), the run ends with
`V N ≤ V 0 + N A |Θ|` (`V_final_le`). With `A = 2(M0 + c)`, `B = G0 T` and
`2|Θ|(G0 + N) ≤ G0 T` (`main`):
- every test has `Π_v num/den < T`;
- the Markov term is `< 2 (M0 + c)`.

`chernoff`: `Π (1 + w)/(1 + μ) < T` with `w ∈ [0,1]`, `μ ≥ 0` gives `Σ w ≤ 2 Σ μ + log₂ T`.
-/

namespace APSPResearch
namespace Modular
namespace ModA1pLCore

open Finset



/-- The abstract data of the low-phase selection. -/
structure Data (N Q : ℕ) (Θ Ξ : Type) where
  src : Θ → Fin N → Option (Fin N)
  num : Θ → Fin N → ZMod Q → ℕ
  den : Θ → Fin N → ℕ
  R : Ξ → Fin N
  D : Ξ → Fin N
  H : Ξ → ZMod Q → ℕ

/-- Hypotheses on the data. -/
structure Data.OK {N Q : ℕ} {Θ Ξ : Type} [NeZero Q] (d : Data N Q Θ Ξ) : Prop where
  den_pos : ∀ θ v, 0 < d.den θ v
  sum_num : ∀ θ v u, d.src θ v = some u → ∑ z, d.num θ v z = Q * d.den θ v
  match_ : ∀ θ v u, d.src θ v = some u → d.src θ u = none
  inj : ∀ θ v v' u, d.src θ v = some u → d.src θ v' = some u → v = v'
  RD : ∀ ξ, d.R ξ = d.D ξ → ∀ z, d.H ξ z = 0

namespace Data

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {N Q : ℕ} [NeZero Q] {Θ Ξ : Type} [Fintype Θ] [Fintype Ξ] (d : Data N Q Θ Ξ)

/-! ## Structure of the completed edges -/

/-! ## Locality -/

/-! ## Averages over the value at one point -/

/-! ## Lower bound of the test values -/

/-! ## The local cost (what the native program compares) -/

end Data

/-! ## The Chernoff step -/

end ModA1pLCore
end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# M1h core: simultaneous phases on matchings (Liu "Simultaneous phases on actual partial
permutations", deterministic version)

Abstract setting:
- points `V`, with phases `ph : V → ZMod q`;
- tests `θ : Θ`, each with a **matching** given by a source map `s θ : V → Option V`. Receiver
  `v` has source `u` when `s θ v = some u`, and a source is never itself a receiver (`hs`);
- per-receiver weights `w θ v : ZMod q → [0,1]`, evaluated at the phase difference
  `ph v − ph u`.

`exists_phases`: if `|Θ| (2d)^{2d} < t^d` with `t ≥ 1`, some phase assignment has every test sum
at most `2·mean + t`.

The proof:
1. The shear `ph ↦ (v ↦ ph v − ph (s v))` is a bijection (`shearEquiv`), so the phase differences
   on one matching are independent and uniform.
2. MA-D1 (`modA_centered_moment_done`) bounds each centered `2d`-moment by `(2d)^{2d}(1+2μ)^d`.
3. The potential `Φ = Σ_θ (S_θ − μ_θ)^{2d} / (μ_θ + t)^{2d}` has mean `< 1`.
   The same potential, with exact conditional expectations, is the objective of the native
   derandomizer N1i.
-/

namespace APSPResearch
namespace Modular
namespace ModAphCore

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ} [NeZero q]

noncomputable def testMean (w : V → ZMod q → ℝ) : ℝ := ∑ v, (∑ z, w v z) / q

/-! ## The potential as a named objective, and an extra Markov term -/

end ModAphCore
end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# M1h with visits: band tests and the signed-visit total in one phase choice

`L1Layout.Valid.visits` depends on the phases, since `l1Hit` uses `l1Dem`. N1i must therefore choose
phases that pass all band tests and also keep the total of foreign hits near its mean. The total
is added to the potential as one Markov term (`ModAphCore.exists_phases_markov`):
- each candidate term `(τ, R, j, D, k)` hits for exactly one value of `λ_R − λ_D ∈ ZMod q`;
- so the mean total is `T/q` (`sum_hits_eq`), where `T` (`candCount`) counts the candidate terms;
- the conclusion is `Σ_τ hits ≤ 2(T/q + 1)`.

The structural bound `T/q ≤ C n^{3−p+kS+δ}·poolFac` belongs to the layout stage (S01).

This file also re-exposes the band tests as top-level definitions (`tW`, `lamOf`) and proves
`bands_of_tests`, so that any phase table passing the core tests (for example one found by the
greedy exposure of `ModAphGreedy`) satisfies the band bounds.
-/

namespace APSPResearch
namespace Modular
namespace ModAphBands

open Finset ModAphCore

/-- Number of bands tested. -/
def etaB (x : MomInst) : ℕ := Nat.log 2 x.L.n + 1

/-! ## Visits: the Markov term -/

end ModAphBands

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# ModA1p: the band tests of the low phases (N1i-b), from the stored colours

The low stage `a1p_low` works with the colours it reads (`a1pColOK`), not with the classical
colouring of ModAphBands, and with phases modulo `Q = 2^{ρ*}` rather than modulo `q`. This file
proves:
* `a1pSrc`: the donor of colour `c` of a receiver in tuple `τ`, among the live donors;
* `a1pSrc_matching`: each `(τ, c)` is a matching whose receivers are never its donors, which is
  `ModAphCore.shear`'s hypothesis;
* `a1p_sum_donors_colors`: donor sums of functions vanishing on dead donors split over colours;
* `a1p_bands_of_tests`: phases `ph : Fin nPt → ZMod Q` passing every core test
  (`testSum ≤ 2 testMean + t`, weights `a1pW`) satisfy every band bound with slack
  `3 t R0 2^{η+1}`. This holds for the phases `lo p = (ph p).val`, at every order `2^{ρ τ} ∣ Q`.

So the low stage needs, besides the native work, only the first-moment bound
`E[potential + Mlow/(2m)] < 1/2` and `ModAphGreedy.rounded_greedy`.
-/

namespace APSPResearch
namespace Modular

open Finset ModAphCore ModAphBands

variable (x : MomInst) (Λ : L1Layout) (col : ℕ → ℕ → ℕ)

/-! ## Tests modulo `Q` -/

/-! ## The mean of the visits term under uniform low phases -/

/-- Number of columns `j` with `EY_{kj} = 1`. -/
def a1pEY (x : MomInst) (k : ℕ) : ℕ := ((range x.L.n).filter fun j => x.EYv k j = 1).card

/-! ## Existence of the low phases -/

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# ModA1pL: the low-phase selection on a level-1 layout (the math of `a1p_low`)

This file instantiates the abstract selection theorem `ModA1pLCore.Data.main` on the stored colours
(`a1pColOK`), and turns its greedy run into `a1pLowOK`:
- the points are `Fin nPt`, the modulus is `Q = 2^{ρ*}` (`a1pLQ`);
- the tests are those of `a1p_bands_of_tests`, `θ = (τ, η, c)`, with the live donor of colour
  `c` as source (`a1pSrc`);
- an edge `(v, u)` of `θ` has the integer ratio
  `(s Q + Q · edgeLoad(z)) / (s Q + Σ_z edgeLoad)` with `s = w 2^{η+1}`, which is
  `(1 + a1pW) / (1 + mean a1pW)`;
- the Markov pairs are the triples `(τ, R, D)` with `D` a donor of `R` in `τ`, weighted by their
  histograms at order `2^{ρ*}`.

`a1pLGreedy x Λ col lo` is the **native contract**: `lo p < Q`, and every point takes a value
minimizing the objective `V` after its step.

`a1pL_lowOK_of_greedy` turns any greedy run into `a1pLowOK` at a uniform constant `C₂`:
- the test slack is `t = log₂ T`, `T = 2|Θ| + 2`, which is `O(log n)`;
- the Markov term is below `2 (M0 + q + 1)` (`M0 = q · mean`).
-/

namespace APSPResearch
namespace Modular

open Finset ModAphCore ModAphBands ModA1pLCore

/-- The low modulus `Q = 2^{ρ*}`. -/
noncomputable def a1pLQ (x : MomInst) : ℕ := 2 ^ a1pRho x.L.n x.L.q

instance a1pLQ_neZero (x : MomInst) : NeZero (a1pLQ x) := ⟨by unfold a1pLQ; positivity⟩

/-- The band order of tuple `τ` (`L1Params.ord` does not depend on `δ, C`). -/
noncomputable def a1pLOrd (x : MomInst) (Λ : L1Layout) (τ : ℕ) : ℕ :=
  (a1π 0 0).ord x.L.n (Λ.exch τ)

/-- The tests. -/
abbrev a1pLTh (x : MomInst) (Λ : L1Layout) : Type := Fin Λ.nTup × Fin (etaB x) × Fin 3

/-- The Markov triples. -/
abbrev a1pLXi (x : MomInst) (Λ : L1Layout) : Type := Fin Λ.nTup × Fin x.nPt × Fin x.nPt

/-- Number of tests `|Θ| = 3 nTup (log₂ n + 1)`. -/
def a1pLNTh (x : MomInst) (Λ : L1Layout) : ℕ := 3 * Λ.nTup * etaB x

/-- The test threshold `T = 2|Θ| + 2` (slack `log₂ T`). -/
def a1pLT (x : MomInst) (Λ : L1Layout) : ℕ := 2 * a1pLNTh x Λ + 2

/-- The initial scaled test value `G0 = |Θ| nPt + 1`. -/
def a1pLG0 (x : MomInst) (Λ : L1Layout) : ℕ := a1pLNTh x Λ * x.nPt + 1

/-! ## The hypotheses of the abstract theorem -/

/-! ## Tests -/

/-! ## The Markov term -/

/-! ## The low phases from a greedy run -/

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# ModA1pN: pure specifications of the native low-phase program (`a1pL_native`)

Each procedure of the native program (ModA1pNParts) computes one of the pure functions below.
Each function is proved equal to the term of `Data.loc` / the potential it stands for.
1. Constants: `a1RhoMax n = rhoMaxN (log₂ n)`, `ρ* = min (log₂ q) rhoMaxN` (`q` is a power of
   two), `Q = 2^{ρ*}`, `etaB`, `G0`, `T` (already pure), and `M0 = M0N`, a sum over the points
   (`(grpLen − 1) · Σ_{k} #EY_k`).
2. `edgeLoad` from the histogram cells: `a1pN_hist_cell` (cell `n²(2^ρ−1) + (i n + k) 2^ρ + d` of
   `a1HistWords`), `edgeLoad_eq_cells`.
3. The denominators `denN` (`= Data.den`, `a1pN_den_eq`).
4. The local cost `locG` at `(p, l)`, a sum over the members of `p`'s group (`a1pN_loc_eq`).
5. The argmin `argminN` and the sequential `P` update `updG` (`a1pN_upd_eq`).
6. `lo` is written in place at `fr` (no copy is needed).
-/

namespace APSPResearch
namespace Modular

open Finset ModAphCore ModAphBands ModA1pLCore

/-! ## Groups -/

section groups

variable {x : MomInst} {Λ : L1Layout}

/-! ## 1. Constants -/

/-- The weight of a donor in `M0`: `Σ_{k ∈ names D, EX = 1} #EY_k`. -/
def wEY (x : MomInst) (D : ℕ) : ℕ :=
  ∑ k ∈ (x.names D).filter (fun k => x.EXv (D / x.Pn) k = 1), a1pEY x k

/-- **`M0` as a sum over points**: each point is the donor of `grpLen − 1` pairs. -/
def M0N (x : MomInst) (Λ : L1Layout) : ℕ :=
  ∑ D ∈ range x.nPt, (Λ.grpLen (Λ.key D) - 1) * wEY x D

end groups

/-! ## 2. Edge loads from the histogram cells -/

/-! ## 3. Denominators -/

/-! ## 4. The local cost -/

section loc

variable (x : MomInst) (Λ : L1Layout) (col : ℕ → ℕ → ℕ)

/-- The weight `A = 2 (M0 + q + 1)` of the tests. -/
def a1pNA : ℕ := 2 * (M0N x Λ + (x.L.q + 1))

/-- The weight `B = G0 T` of the Markov term. -/
def a1pNB : ℕ := a1pLG0 x Λ * a1pLT x Λ

/-- `ρ*`. -/
noncomputable abbrev a1pNrho : ℕ := a1pRho x.L.n x.L.q

/-! ## 5. The argmin and the `P` update -/

end loc

section locproof

variable {x : MomInst} {Λ : L1Layout} {col : ℕ → ℕ → ℕ}

end locproof

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# K-3: the shared sparse incidence-product native (`modIncProd_rate`)

* N2b `modA1_incprod` (primary products, axes `modPrimaryAxes`, Liu Lemma `address` tensor (inc));
* the family kernels' KB solve stage (`akSolve`): F2f, the second product (static sparse at
  `η = 0`), and F3d, the projected third price (axes `(L,W,dL,dp+y',dp)/C`).

**Task** (`incProdTask`). The per-block dimensions are `d : ShareDims`, there are `t` blocks, and
`Φ` is a 0/1 table on one block's `U` leg (`ACU × ABU × CU`). The task computes the `t`-th tensor
power of the contracted sharing pattern `shareTensor d Φ` (ModZhou), applied to a dense left
array `X` over leg `A^t = (AB, AC, ACU, ABU)^t` and a dense right array `Y` over leg
`B^t = (BC, AB, ABU)^t`. The entries are integer polynomials of length `L`; the products are
linear, of length `2L − 1`, and cyclic reduction is the caller's. Output, over leg
`C^t = (BC, AC, ACU, CU)^t`:

`Z(bc, ac, acu, cu) = Σ_{ab, abu} Φ^{⊗t}(acu, abu, cu) · X(ab, ac, acu, abu) · Y(bc, ab, abu)`,

with every `t`-tuple coordinate stored as one base-`dim` number, digit `i` for block `i`
(`incDigit`). Like `polyProdTask` the task is axes-agnostic: the dimensions are instance
parameters, and the axes enter only the rate. The parameters include the total size
`incSize d t L`, because the legs are `t`-th powers and `PolyNeedN` is polynomial in the
parameters. Off the menu, and for `M = 0`, the program may run the naive sum.

**Rate** (`IncProdRate S`, mixed menu, KB-1 2026-12-14). A menu entry is a *mixed block*: a
finite list of factor types `IncFactor` (sparse sharing pattern at axes `a`, or dense product
`⟨rows l, inner w, cols c⟩`), each with a multiplicity `k`, plus the block size `M`. The per-block
dimensions are the Kronecker product `incMixDims fs M` of the factor dimensions (a dense factor
has a trivial `U` leg), and `Φ` is a 0/1 table on the combined `U` leg that is a Kronecker product over the factors
(`IncPhiSplit` at the split `incMixUs fs M`). **IP-Φ fix (2026-12-14):** Zhou's bound has one site
`U` for the whole block, so a non-product `Φ` across distinct sparse axes is not bounded by
`Σ k_i price_i`. Within one factor (all its `k` copies) `Φ` is arbitrary. On instances with these
dimensions the time is `O(2^{M t (Σ k_i price_i + ε)} (L+1)^{1+ε})`, where a sparse factor costs
its certified price and a dense one `matrixCurve l w c`. One program serves the whole finite
menu, as in `PolyProdRate`. A single-factor menu `[([.sparse a 1], M)]` is the old form (N2b).
Consumers round the weights to a grid fixed by their slack, so the menu is finite.

- sparse factors: `modIncRank_le` (asymptotic rank `≤ 2^{M·price}`) for the contracted pattern;
  for a combined `Φ` that is not a product, bound the uncontracted four-leg pattern and contract
  the combined `U` leg by the linear functional `Φ` (a restriction, Liu "contract its leg by a
  linear functional");
- dense factors: the fixed selector formulas of `rationalCurveSelectorFixedMenu_exists` (as in
  `ppPlan_exists`), of rank `≤ 2^{M s (matrixCurve + ε/2)}` at a fixed power `s`;
- the Kronecker product of the fixed-power formulas of all factors (multiplicities as powers) is
  a fixed bilinear formula for the mixed block, with rank `≤ 2^{M s (Σ k_i price_i + ε/2)}`;
  finitely many menu entries and `Φ`s for fixed `M`, so `s` and the formulas are uniform;
- Yates evaluation of the `⌈t/s⌉`-th power (padding `t`) by the shared Kronecker evaluator
  (`ppKron_meets`/`ppEval_meets`), with exact division by the scale;
- the polynomial channel by Toom (`modToom_rank`).

**Consumer notes.**
- `M` is a menu entry, so a consumer must use finitely many block sizes, chosen from its slack.
  For N2b this means the `M` in `L1Layout.IncShape` must be bounded in terms of `δ`.
- The instance carries the `U`-leg split `us` (one group per factor, `incMixUs`), and `Φ` must
  be a product over it (`Pre.split`). A single-factor consumer (N2b) uses `us = [(ACU,ABU,CU)]`.
-/

namespace APSPResearch
namespace Modular

open Light

/-- Restricted incidence-product instance. Addresses: `Φ` at `f` (cell
`(acu₁ · ABU + abu₁) · CU + cu₁` of one block), `X` at `a` (entry
`((ab · AC^t + ac) · ACU^t + acu) · ABU^t + abu`, coefficient `e` at `entry · L + e`), `Y` at `b`
(entry `(bc · AB^t + ab) · ABU^t + abu`), output at `c` (entry
`((bc · AC^t + ac) · ACU^t + acu) · CU^t + cu`, coefficient `e < 2L − 1` at
`entry · (2L − 1) + e`). `Bd` bounds the input coefficients (it enters only the word need). -/
structure IncProdInst : Type where
  d : ShareDims
  /-- The `U`-leg split (IP-Φ fix, 2026-12-14): one group `(ACU_j, ABU_j, CU_j)` per factor;
  `Φ` is a Kronecker product over the groups (`IncPhiSplit`). Not an argument of the call. -/
  us : List (ℕ × ℕ × ℕ)
  t : ℕ
  L : ℕ
  Bd : ℕ
  f : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  Φ : List ℤ
  X : List ℤ
  Y : List ℤ

namespace IncProdInst

variable (x : IncProdInst)

/-- Sizes of the `t`-fold legs. -/
def nBC : ℕ := x.d.BC ^ x.t
def nAB : ℕ := x.d.AB ^ x.t
def nAC : ℕ := x.d.AC ^ x.t
def nACU : ℕ := x.d.ACU ^ x.t
def nABU : ℕ := x.d.ABU ^ x.t
def nCU : ℕ := x.d.CU ^ x.t

/-- Lengths of the four tables. -/
def lenΦ : ℕ := x.d.ACU * x.d.ABU * x.d.CU
def lenX : ℕ := x.nAB * x.nAC * x.nACU * x.nABU * x.L
def lenY : ℕ := x.nBC * x.nAB * x.nABU * x.L
def lenZ : ℕ := x.nBC * x.nAC * x.nACU * x.nCU * (2 * x.L - 1)

end IncProdInst

/-- Total size of the four tables at per-block dimensions `d`, `t` blocks and length `L`: the
`(t+10)`-th parameter, so that the need can be polynomial (the legs are `t`-th powers). -/
def incSize (d : ShareDims) (t L : ℕ) : ℕ :=
  d.ACU * d.ABU * d.CU + d.AB ^ t * d.AC ^ t * d.ACU ^ t * d.ABU ^ t * L +
    d.BC ^ t * d.AB ^ t * d.ABU ^ t * L + d.BC ^ t * d.AC ^ t * d.ACU ^ t * d.CU ^ t * (2 * L - 1)

/-- Digit `i` (block `i`) of a `t`-tuple coordinate stored in base `D`. -/
def incDigit (D v i : ℕ) : ℕ := v / D ^ i % D

/-- The `t`-th tensor power of the `U`-leg table at `(acu, abu, cu)`. -/
def incPhi (x : IncProdInst) (acu abu cu : ℕ) : ℤ :=
  ∏ i ∈ Finset.range x.t,
    x.Φ.getD ((incDigit x.d.ACU acu i * x.d.ABU + incDigit x.d.ABU abu i) * x.d.CU +
      incDigit x.d.CU cu i) 0

/-- Output coefficient `e` at `(bc, ac, acu, cu)`. -/
def incProdCoeff (x : IncProdInst) (bc ac acu cu e : ℕ) : ℤ :=
  ∑ ab ∈ Finset.range x.nAB, ∑ abu ∈ Finset.range x.nABU,
    incPhi x acu abu cu * ∑ e₁ ∈ Finset.range x.L,
      if e₁ ≤ e ∧ e - e₁ < x.L then
        x.X.getD ((((ab * x.nAC + ac) * x.nACU + acu) * x.nABU + abu) * x.L + e₁) 0 *
          x.Y.getD (((bc * x.nAB + ab) * x.nABU + abu) * x.L + (e - e₁)) 0
      else 0

/-- The output words. -/
def incProdList (x : IncProdInst) : List ℤ :=
  (List.range x.lenZ).map fun k =>
    let e := k % (2 * x.L - 1)
    let r := k / (2 * x.L - 1)
    incProdCoeff x (r / x.nCU / x.nACU / x.nAC) (r / x.nCU / x.nACU % x.nAC)
      (r / x.nCU % x.nACU) (r % x.nCU) e

/-- Digit `j` of `v` in the mixed radix `bs` (group 0 most significant). -/
def incSplitDigit (bs : List ℕ) (v j : ℕ) : ℕ := v / (bs.drop (j + 1)).prod % bs.getD j 1

/-- **IP-Φ fix.** The `U`-leg table `Φ` (dimensions `d`) is the Kronecker product of one table
per group of the split `us`: each `U` coordinate is a mixed-radix number over the groups (group
0 most significant). Mixed blocks need this (Liu: the tensor product of the endpoint
constructions); a single group allows any `Φ`. -/
def IncPhiSplit (us : List (ℕ × ℕ × ℕ)) (d : ShareDims) (Φ : List ℤ) : Prop :=
  d.ACU = (us.map (·.1)).prod ∧ d.ABU = (us.map (·.2.1)).prod ∧ d.CU = (us.map (·.2.2)).prod ∧
  ∃ φs : ℕ → ℕ → ℕ → ℕ → ℤ, ∀ acu < d.ACU, ∀ abu < d.ABU, ∀ cu < d.CU,
    Φ.getD ((acu * d.ABU + abu) * d.CU + cu) 0 =
      ∏ j ∈ Finset.range us.length,
        φs j (incSplitDigit (us.map (·.1)) acu j) (incSplitDigit (us.map (·.2.1)) abu j)
          (incSplitDigit (us.map (·.2.2)) cu j)

/-- The split as parameters. -/
def incUsPars (us : List (ℕ × ℕ × ℕ)) : List ℕ := us.flatMap fun u => [u.1, u.2.1, u.2.2]

structure IncProdInst.Pre (x : IncProdInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  L_pos : 1 ≤ x.L
  split : IncPhiSplit x.us x.d x.Φ
  lenΦ : x.Φ.length = x.lenΦ
  lenX : x.X.length = x.lenX
  lenY : x.Y.length = x.lenY
  binΦ : ∀ v ∈ x.Φ, v = 0 ∨ v = 1
  segΦ : Seg μ x.f x.Φ
  segX : Seg μ x.a x.X
  segY : Seg μ x.b x.Y
  bdX : ∀ v ∈ x.X, |v| ≤ x.Bd
  bdY : ∀ v ∈ x.Y, |v| ≤ x.Bd
  belowΦ : x.f + x.lenΦ ≤ x.c
  belowX : x.a + x.lenX ≤ x.c
  belowY : x.b + x.lenY ≤ x.c
  belowZ : x.c + x.lenZ ≤ fr

/-- **Restricted incidence product** (the `t`-th power of the contracted sharing pattern). -/
def incProdTask : TaskN where
  Inst := IncProdInst
  pars x := [x.d.BC, x.d.AB, x.d.AC, x.d.ACU, x.d.ABU, x.d.CU, x.t, x.L, x.Bd,
    incSize x.d x.t x.L] ++ incUsPars x.us
  args x := [x.d.BC, x.d.AB, x.d.AC, x.d.ACU, x.d.ABU, x.d.CU, x.t, x.L, x.Bd,
    x.f, x.a, x.b, x.c]
  Pre := IncProdInst.Pre
  Post x μ fr _ μ' := Seg μ' x.c (incProdList x) ∧ KeptBut μ μ' fr x.c x.lenZ

/-- One factor type of a mixed block, with multiplicity `k`: a sparse sharing pattern at axes `a`,
or a dense product with rows `2^{⌊Ml⌋}`, inner `2^{⌊Mw⌋}` and columns `2^{⌊Mc⌋}`. -/
inductive IncFactor where
  | sparse (a : IncAxes) (k : ℕ)
  | dense (l w c : ℚ) (k : ℕ)
  deriving Inhabited

/-- Admissible factor: certified sparse axes, or a dense shape with positive rates. -/
def IncFactor.OK : IncFactor → Prop
  | .sparse a _ => a.Valid ∧ PriceTestOK a
  | .dense l w c _ => 0 < l ∧ 0 < w ∧ 0 < c

/-- Multiplicity of a factor. -/
def IncFactor.mult : IncFactor → ℕ
  | .sparse _ k => k
  | .dense _ _ _ k => k

/-- Dimensions of one copy of a factor at block size `M` (a dense factor: `AC` rows, `AB` inner,
`BC` columns, trivial `U` leg). -/
def IncFactor.dims1 (M : ℕ) : IncFactor → ShareDims
  | .sparse a _ => ShareDims.ofAxes a M
  | .dense l w c _ =>
      ⟨2 ^ ⌊(M : ℚ) * c⌋₊, 2 ^ ⌊(M : ℚ) * w⌋₊, 2 ^ ⌊(M : ℚ) * l⌋₊, 1, 1, 1⟩

/-- Price of a factor (all its copies): `k · price` (sparse) or `k · matrixCurve l w c` (dense). -/
noncomputable def IncFactor.price : IncFactor → ℝ
  | .sparse a k => (k : ℝ) * (a.price : ℝ)
  | .dense l w c k => (k : ℝ) * matrixCurve l w c

/-- Componentwise product of share dimensions (Kronecker product of patterns). -/
def incDimsMul (d e : ShareDims) : ShareDims :=
  ⟨d.BC * e.BC, d.AB * e.AB, d.AC * e.AC, d.ACU * e.ACU, d.ABU * e.ABU, d.CU * e.CU⟩

/-- Componentwise power of share dimensions. -/
def incDimsPow (d : ShareDims) (k : ℕ) : ShareDims :=
  ⟨d.BC ^ k, d.AB ^ k, d.AC ^ k, d.ACU ^ k, d.ABU ^ k, d.CU ^ k⟩

/-- Per-block dimensions of a mixed block: the Kronecker product of all factor copies. -/
def incMixDims (fs : List IncFactor) (M : ℕ) : ShareDims :=
  fs.foldr (fun f acc => incDimsMul (incDimsPow (f.dims1 M) f.mult) acc) ⟨1, 1, 1, 1, 1, 1⟩

/-- The `U`-leg split of a mixed block: one group per factor (all its copies). -/
def incMixUs (fs : List IncFactor) (M : ℕ) : List (ℕ × ℕ × ℕ) :=
  fs.map fun f => ((incDimsPow (f.dims1 M) f.mult).ACU, (incDimsPow (f.dims1 M) f.mult).ABU,
    (incDimsPow (f.dims1 M) f.mult).CU)

/-- Price of a mixed block (per unit of `M`): `Σ k_i price_i`. -/
noncomputable def incMixPrice (fs : List IncFactor) : ℝ := (fs.map IncFactor.price).sum

/-- **Rate of restricted incidence products** for a finite menu `S` of mixed blocks
(factor list, block size `M`): one program, and for each entry, time
`O(2^{M t (Σ k_i price_i + ε)} (L+1)^{1+ε})` on the instances with per-block dimensions
`incMixDims fs M`, uniformly for coefficient bounds `Bd ≤ 2^{M t κ}`. -/
def IncProdRate (S : List (List IncFactor × ℕ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (P : Program) (entry : ℕ) (T : List ℕ → ℕ) (need : List ℕ → Need),
    SolvesN incProdTask P entry T need ∧ PolyNeedN need ∧
    ∀ s ∈ S, ∀ κ : ℕ, ∃ C : ℝ, ∀ t L Bd : ℕ, Bd ≤ 2 ^ (s.2 * t * κ) →
      (T ([(incMixDims s.1 s.2).BC, (incMixDims s.1 s.2).AB,
          (incMixDims s.1 s.2).AC, (incMixDims s.1 s.2).ACU,
          (incMixDims s.1 s.2).ABU, (incMixDims s.1 s.2).CU, t, L, Bd,
          incSize (incMixDims s.1 s.2) t L] ++ incUsPars (incMixUs s.1 s.2)) : ℝ) ≤
        C * (2 : ℝ) ^ (((s.2 * t : ℕ) : ℝ) * (incMixPrice s.1 + ε)) * ((L : ℝ) + 1) ^ (1 + ε)


end Modular
end APSPResearch

end
end

section

@[expose] public section


namespace APSPResearch
namespace Modular

open Finset

namespace AcbCyc

/-- Number of run starts of a finite set of naturals. -/
def st (T : Finset ℕ) : ℕ := (T.filter fun t => t = 0 ∨ t - 1 ∉ T).card

/-- Linear words of length `n`, `0 ∈ T`, `i` ones, `j` runs, last bit 0 (`A`) / 1 (`B`). -/
def cntA (n i j : ℕ) : ℕ :=
  ((range n).powerset.filter fun T => 0 ∈ T ∧ T.card = i ∧ st T = j ∧ n - 1 ∉ T).card
def cntB (n i j : ℕ) : ℕ :=
  ((range n).powerset.filter fun T => 0 ∈ T ∧ T.card = i ∧ st T = j ∧ n - 1 ∈ T).card

lemma card_filter_powerset_insert (s : Finset ℕ) (a : ℕ) (ha : a ∉ s) (P : Finset ℕ → Prop)
    [DecidablePred P] :
    ((insert a s).powerset.filter P).card =
      (s.powerset.filter P).card + (s.powerset.filter fun T => P (insert a T)).card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_powerset_insert ha]

lemma st_insert (T : Finset ℕ) (m : ℕ) (hT : ∀ t ∈ T, t ≤ m) :
    st (insert (m+1) T) = st T + (if m ∈ T then 0 else 1) := by
  have hn : m + 1 ∉ T := fun h => by have := hT _ h; omega
  unfold st
  have h1 : (insert (m+1) T).filter (fun t => t = 0 ∨ t - 1 ∉ insert (m+1) T) =
      (if m ∈ T then (∅ : Finset ℕ) else {m+1}) ∪ T.filter (fun t => t = 0 ∨ t - 1 ∉ T) := by
    ext t
    simp only [mem_filter, mem_insert, mem_union]
    split_ifs with hm
    · simp only [Finset.notMem_empty, false_or]
      constructor
      · rintro ⟨rfl | ht, h2⟩
        · exfalso
          rcases h2 with h2 | h2
          · omega
          · exact h2 (Or.inr (by simpa using hm))
        · refine ⟨ht, ?_⟩
          rcases h2 with h2 | h2
          · exact Or.inl h2
          · right; intro h; exact h2 (Or.inr h)
      · rintro ⟨ht, h2⟩
        refine ⟨Or.inr ht, ?_⟩
        rcases h2 with h2 | h2
        · exact Or.inl h2
        · right; rintro (h | h)
          · have := hT _ ht; omega
          · exact h2 h
    · simp only [mem_singleton]
      constructor
      · rintro ⟨rfl | ht, h2⟩
        · exact Or.inl rfl
        · refine Or.inr ⟨ht, ?_⟩
          rcases h2 with h2 | h2
          · exact Or.inl h2
          · right; intro h; exact h2 (Or.inr h)
      · rintro (rfl | ⟨ht, h2⟩)
        · refine ⟨Or.inl rfl, Or.inr ?_⟩
          simp [hm]
        · refine ⟨Or.inr ht, ?_⟩
          rcases h2 with h2 | h2
          · exact Or.inl h2
          · right; rintro (h | h)
            · have := hT _ ht; omega
            · exact h2 h
  rw [h1, Finset.card_union_of_disjoint]
  · split_ifs <;> simp
    omega
  · split_ifs
    · simp
    · rw [Finset.disjoint_singleton_left]; simp [hn]

lemma split_last (s : Finset (Finset ℕ)) (Q : Finset ℕ → Prop) [DecidablePred Q] (m : ℕ) :
    (s.filter Q).card = (s.filter fun T => Q T ∧ m ∉ T).card +
      (s.filter fun T => Q T ∧ m ∈ T).card := by
  have := Finset.card_filter_add_card_filter_not (s := s.filter Q) (fun T => m ∈ T)
  rw [Finset.filter_filter, Finset.filter_filter] at this
  rw [← this, add_comm]

lemma mem_range_sub (m : ℕ) (T : Finset ℕ) (hT : T ∈ (range (m+1)).powerset) : ∀ t ∈ T, t ≤ m := by
  intro t ht
  have := Finset.mem_powerset.1 hT ht
  simp at this; omega

lemma cntA_succ (m i j : ℕ) : cntA (m+2) i j = cntA (m+1) i j + cntB (m+1) i j := by
  unfold cntA cntB
  rw [Finset.range_add_one (n := m+1), card_filter_powerset_insert _ _ (by simp)]
  have h0 : ((range (m+1)).powerset.filter fun T => 0 ∈ insert (m+1) T ∧
      (insert (m+1) T).card = i ∧ st (insert (m+1) T) = j ∧ m + 2 - 1 ∉ insert (m+1) T) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro T _ h
    exact h.2.2.2 (by simp)
  rw [h0, Finset.card_empty, add_zero]
  rw [split_last _ _ m]
  congr 1
  · congr 1; apply Finset.filter_congr; intro T hT
    have : m + 1 ∉ T := by
      have := mem_range_sub m T hT (m+1)
      intro h; have := this h; omega
    simp [this, and_assoc]
  · congr 1; apply Finset.filter_congr; intro T hT
    have : m + 1 ∉ T := by
      have := mem_range_sub m T hT (m+1)
      intro h; have := this h; omega
    simp [this, and_assoc]

lemma cntB_succ (m i j : ℕ) :
    cntB (m+2) (i+1) (j+1) = cntB (m+1) i (j+1) + cntA (m+1) i j := by
  unfold cntA cntB
  rw [Finset.range_add_one (n := m+1), card_filter_powerset_insert _ _ (by simp)]
  have h0 : ((range (m+1)).powerset.filter fun T => 0 ∈ T ∧
      T.card = i + 1 ∧ st T = j + 1 ∧ m + 2 - 1 ∈ T) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro T hT h
    have := mem_range_sub m T hT (m+2-1) h.2.2.2
    omega
  rw [h0, Finset.card_empty, zero_add]
  have h1 : ((range (m+1)).powerset.filter fun T => 0 ∈ insert (m+1) T ∧
      (insert (m+1) T).card = i + 1 ∧ st (insert (m+1) T) = j + 1 ∧ m + 2 - 1 ∈ insert (m+1) T) =
      ((range (m+1)).powerset.filter fun T => 0 ∈ T ∧ T.card = i ∧
        st T + (if m ∈ T then 0 else 1) = j + 1) := by
    apply Finset.filter_congr
    intro T hT
    have hn : m + 1 ∉ T := by
      have := mem_range_sub m T hT (m+1)
      intro h; have := this h; omega
    rw [st_insert T m (mem_range_sub m T hT), Finset.card_insert_of_notMem hn]
    simp
  rw [h1, split_last _ _ m, add_comm]
  congr 1
  · congr 1; apply Finset.filter_congr; intro T hT
    simp only [Nat.add_sub_cancel]
    by_cases hm : m ∈ T <;> simp [hm, and_assoc]
  · congr 1; apply Finset.filter_congr; intro T hT
    simp only [Nat.add_sub_cancel]
    by_cases hm : m ∈ T <;> simp [hm, and_assoc]

lemma st_pos (T : Finset ℕ) (h : 0 ∈ T) : 0 < st T := by
  unfold st
  exact Finset.card_pos.2 ⟨0, by simp [h]⟩

lemma cntB_zero_j (n i : ℕ) : cntB n i 0 = 0 := by
  unfold cntB
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro T _ h
  have := st_pos T h.1
  omega

lemma cntB_zero_i (n j : ℕ) : cntB n 0 j = 0 := by
  unfold cntB
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro T _ h
  have : T.Nonempty := ⟨0, h.1⟩
  have := Finset.card_pos.2 this
  omega

def cA : ℕ → ℕ → ℕ → ℕ
  | a+1, b+1, k+1 => a.choose k * b.choose k
  | _, _, _ => 0

def cB : ℕ → ℕ → ℕ → ℕ
  | _+1, 0, 1 => 1
  | a+1, b+1, k+2 => a.choose (k+1) * b.choose k
  | _, _, _ => 0

lemma RA (o z j : ℕ) : cA o (z+1) j = cA o z j + cB o z j := by
  rcases o with _ | a
  · simp [cA, cB]
  rcases j with _ | k
  · simp [cA, cB]
  rcases z with _ | b
  · rcases k with _ | k <;> simp [cA, cB]
  · rcases k with _ | k
    · simp [cA, cB]
    · simp only [cA, cB, Nat.choose_succ_succ']; ring

lemma RB (o z j : ℕ) (h : 1 ≤ o + z) : cB (o+1) z (j+1) = cB o z (j+1) + cA o z j := by
  rcases o with _ | a
  · rcases z with _ | b
    · omega
    · rcases j with _ | k <;> simp [cA, cB]
  · rcases z with _ | b
    · rcases j with _ | k <;> simp [cA, cB]
    · rcases j with _ | k
      · simp [cA, cB]
      · rcases k with _ | k
        · simp [cA, cB]
        · simp only [cA, cB, Nat.choose_succ_succ']; ring

lemma cnt_big (n i j : ℕ) (h : n < i) : cntA n i j = 0 ∧ cntB n i j = 0 := by
  unfold cntA cntB
  refine ⟨?_, ?_⟩ <;> rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] <;>
    intro T hT hh <;>
    · have := Finset.card_le_card (Finset.mem_powerset.1 hT)
      simp at this
      omega

lemma cnt_one (i j : ℕ) : cntA 1 i j = 0 ∧ cntB 1 i j = if i = 1 ∧ j = 1 then 1 else 0 := by
  have hp : (range 1).powerset = {∅, {0}} := by decide
  unfold cntA cntB
  rw [hp]
  constructor
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro T hT h
    simp at hT
    rcases hT with rfl | rfl <;> simp at h
  · by_cases hij : i = 1 ∧ j = 1
    · obtain ⟨rfl, rfl⟩ := hij
      have : ({∅, {0}} : Finset (Finset ℕ)).filter (fun T => 0 ∈ T ∧ T.card = 1 ∧ st T = 1 ∧ 1 - 1 ∈ T) = {{0}} := by
        ext T
        simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, h⟩
          · simp at h
          · rfl
        · rintro rfl
          refine ⟨Or.inr rfl, by simp, by simp, ?_, by simp⟩
          decide
      rw [this]; simp
    · rw [if_neg hij, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro T hT h
      simp at hT
      rcases hT with rfl | rfl
      · simp at h
      · apply hij
        refine ⟨by simpa using h.2.1.symm, ?_⟩
        have : st ({0} : Finset ℕ) = 1 := by decide
        rw [← h.2.2.1, this]

theorem closed (n : ℕ) (hn : 1 ≤ n) : ∀ i j, i ≤ n →
    cntA n i j = cA i (n - i) j ∧ cntB n i j = cB i (n - i) j := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro i j hi
    obtain ⟨h1, h2⟩ := cnt_one i j
    rcases i with _ | _ | i
    · refine ⟨h1, ?_⟩
      rw [cntB_zero_i]; simp [cB]
    · refine ⟨?_, ?_⟩
      · rw [h1]; simp [cA]
      · rw [h2]; rcases j with _ | _ | j <;> simp [cB]
    · omega
  | succ m hm ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    intro i j hi
    refine ⟨?_, ?_⟩
    · rw [cntA_succ]
      rcases Nat.lt_or_ge (m+1) i with hlt | hge
      · have : i = m + 2 := by omega
        subst this
        rw [(cnt_big (m+1) (m+2) j (by omega)).1, (cnt_big (m+1) (m+2) j (by omega)).2]
        simp [cA]
      · obtain ⟨a1, b1⟩ := ih i j hge
        rw [a1, b1, show m + 1 + 1 - i = (m + 1 - i) + 1 by omega, RA]
    · rcases i with _ | i
      · rw [cntB_zero_i]; simp [cB]
      rcases j with _ | j
      · rw [cntB_zero_j]; simp [cB]
      rw [cntB_succ]
      obtain ⟨a1, b1⟩ := ih i j (by omega)
      obtain ⟨a2, b2⟩ := ih i (j+1) (by omega)
      rw [b2, a1, show m + 1 + 1 - (i+1) = m + 1 - i by omega, RB _ _ _ (by omega)]

/-! ### The cycle -/


section cyc
variable {q : ℕ} [NeZero q]












end cyc

end AcbCyc


end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# `AddNative` (prefix `ModAdn`): proof combinators

* `gv_*`: the value and safety of an expression, compositionally (`Expr.Gives`).
* `adn_setThen`, `adn_storeThen`, …: one statement for locals given as a function.
* `adnFor`: a counting loop whose rounds have different costs.
* `adnWhilePot`: a loop with a potential (amortized cost).
-/

namespace APSPResearch
namespace Modular

open Light

section Gives

variable {lim : Limits} {σ : State}

theorem gv_var {x : ℕ} {z : ℤ} (h : σ.loc x = z) : (v x).Gives lim σ z := ⟨trivial, h⟩

theorem gv_const {n : ℕ} (h : (n : ℤ) ≤ lim.word) : (k n).Gives lim σ (n : ℤ) := ⟨h, rfl⟩

theorem gv_add {a b : Expr} {za zb : ℤ} (ha : a.Gives lim σ za) (hb : b.Gives lim σ zb)
    (h : |za + zb| ≤ lim.word) : (a +' b).Gives lim σ (za + zb) :=
  ⟨⟨ha.1, hb.1, by simpa [Op.eval, ha.2, hb.2] using h⟩, by simp [Expr.val, Op.eval, ha.2, hb.2]⟩

theorem gv_mul {a b : Expr} {za zb : ℤ} (ha : a.Gives lim σ za) (hb : b.Gives lim σ zb)
    (h : |za * zb| ≤ lim.word) : (a *' b).Gives lim σ (za * zb) :=
  ⟨⟨ha.1, hb.1, by simpa [Op.eval, ha.2, hb.2] using h⟩, by simp [Expr.val, Op.eval, ha.2, hb.2]⟩

theorem gv_load {a : Expr} {A : ℕ} {z : ℤ} (ha : a.Gives lim σ (A : ℤ)) (hA : A < lim.space)
    (hz : σ.mem A = z) : (M a).Gives lim σ z :=
  ⟨⟨ha.1, by rw [ha.2]; exact ⟨by positivity, by exact_mod_cast hA⟩⟩,
    by simp only [Expr.val]; rw [ha.2, Int.toNat_natCast, hz]⟩

/-- Natural-number sums and products of naturals below the word. -/
theorem gv_addN {a b : Expr} {za zb : ℕ} (ha : a.Gives lim σ (za : ℤ)) (hb : b.Gives lim σ (zb : ℤ))
    (h : ((za + zb : ℕ) : ℤ) ≤ lim.word) : (a +' b).Gives lim σ ((za + zb : ℕ) : ℤ) := by
  have := gv_add ha hb (by rw [abs_of_nonneg (by positivity)]; push_cast at h; exact h)
  push_cast; exact this

theorem gv_mulN {a b : Expr} {za zb : ℕ} (ha : a.Gives lim σ (za : ℤ)) (hb : b.Gives lim σ (zb : ℤ))
    (h : ((za * zb : ℕ) : ℤ) ≤ lim.word) : (a *' b).Gives lim σ ((za * zb : ℕ) : ℤ) := by
  have := gv_mul ha hb (by rw [abs_of_nonneg (by positivity)]; push_cast at h; exact h)
  push_cast; exact this

theorem gv_cast {e : Expr} {z z' : ℤ} (h : e.Gives lim σ z) (hz : z = z') : e.Gives lim σ z' :=
  hz ▸ h

end Gives

section Rules

variable {lim : Limits} {P : Program} {d : ℕ}

theorem adn_set {loc μ : ℕ → ℤ} {x : ℕ} {e : Expr} {z : ℤ} {T : ℕ} {Q : State → Prop}
    (he : e.Gives lim ⟨loc, μ⟩ z) (hT : e.cost + 1 ≤ T) (h : Q ⟨Function.update loc x z, μ⟩) :
    Ends lim P d (.set x e) ⟨loc, μ⟩ T Q :=
  Ends.set he.1 hT (he.2 ▸ h)

theorem adn_setThen {loc μ : ℕ → ℤ} {x : ℕ} {e : Expr} {s : Stmt} {z : ℤ} {T : ℕ}
    {Q : State → Prop} (he : e.Gives lim ⟨loc, μ⟩ z) (hT : e.cost + 1 ≤ T)
    (h : Ends lim P d s ⟨Function.update loc x z, μ⟩ (T - (e.cost + 1)) Q) :
    Ends lim P d (.set x e ;; s) ⟨loc, μ⟩ T Q :=
  Ends.next _ (adn_set he le_rfl h) hT

end Rules

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# ModAkRegSub: Light RAM sub-procedures for KA (`akRowMaxBody`, `akStepCostBody`, `akBlockBody`)

Provides the three inner Light RAM procedures used by KA (`akReg`):
* `akRowMaxBody`: linear scan over `(key, u)`-sorted records computing `akRowMax recs` in `O(m)`.
* `akStepCostBody`: evaluates `akStepCost x o prev rsPrev rsU u α` in `O(|rsU| * i + |rsPrev|)`.
* `akBlockBody`: runs `akRunBlock` on one packed group, writing directly into the output buffers
  (`BS`, `ROWS`, `RDS`, `REG`) and `REM` scratch array.
-/

namespace APSPResearch
namespace Modular

open Light

/-! ## Helper lemmas for Light RAM proofs -/

lemma akr_set {lim : Limits} {P : Program} {d x T : ℕ} {e : Expr}
    {loc μ : ℕ → ℤ} {Q : State → Prop} (val : ℤ)
    (hQ : Q ⟨Function.update loc x val, μ⟩)
    (he : e.Gives lim ⟨loc, μ⟩ val) (hc : e.cost + 1 ≤ T) :
    Ends lim P d (.set x e) ⟨loc, μ⟩ T Q :=
  Ends.set he.1 hc (he.2 ▸ hQ)

lemma akr_setThen {lim : Limits} {P : Program} {d x T : ℕ} {e : Expr} {s : Stmt}
    {loc μ : ℕ → ℤ} {Q : State → Prop} (val : ℤ)
    (hs : Ends lim P d s ⟨Function.update loc x val, μ⟩ (T - (e.cost + 1)) Q)
    (he : e.Gives lim ⟨loc, μ⟩ val) (hc : e.cost + 1 ≤ T) :
    Ends lim P d (.set x e ;; s) ⟨loc, μ⟩ T Q :=
  Ends.next _ (akr_set val hs he le_rfl) hc

lemma akr_store {lim : Limits} {P : Program} {d T : ℕ} (a : ℕ) {ea ev : Expr}
    {loc μ : ℕ → ℤ} {Q : State → Prop} (val : ℤ)
    (hQ : Q ⟨loc, Function.update μ a val⟩)
    (h : ea.Gives lim ⟨loc, μ⟩ (a : ℤ) ∧ ev.Gives lim ⟨loc, μ⟩ val ∧ a < lim.space)
    (hc : ea.cost + ev.cost + 1 ≤ T) :
    Ends lim P d (.store ea ev) ⟨loc, μ⟩ T Q := by
  refine Ends.store h.1.1 h.2.1.1 ?_ hc ?_
  · rw [h.1.2]; exact ⟨by positivity, by exact_mod_cast h.2.2⟩
  · simp only [h.1.2, h.2.1.2, Int.toNat_natCast]; exact hQ

lemma akr_storeThen {lim : Limits} {P : Program} {d T : ℕ} (a : ℕ) {ea ev : Expr} {s : Stmt}
    {loc μ : ℕ → ℤ} {Q : State → Prop} (val : ℤ)
    (hs : Ends lim P d s ⟨loc, Function.update μ a val⟩ (T - (ea.cost + ev.cost + 1)) Q)
    (h : ea.Gives lim ⟨loc, μ⟩ (a : ℤ) ∧ ev.Gives lim ⟨loc, μ⟩ val ∧ a < lim.space)
    (hc : ea.cost + ev.cost + 1 ≤ T) :
    Ends lim P d (.store ea ev ;; s) ⟨loc, μ⟩ T Q :=
  Ends.next _ (akr_store a val hs h le_rfl) hc

lemma akr_next {lim : Limits} {P : Program} {d T : ℕ} {s1 s2 : Stmt} {σ : State}
    {Q1 Q2 : State → Prop} (T1 : ℕ) (h1 : Ends lim P d s1 σ T1 Q1) (hle : T1 ≤ T)
    (h2 : ∀ σ', Q1 σ' → Ends lim P d s2 σ' (T - T1) Q2) :
    Ends lim P d (s1 ;; s2) σ T Q2 :=
  Ends.next T1 (h1.mono le_rfl h2) hle

lemma akr_gv_var {lim : Limits} {loc μ : ℕ → ℤ} {i : ℕ} {w : ℤ} (h : loc i = w) :
    (v i).Gives lim ⟨loc, μ⟩ w := ⟨trivial, h⟩

lemma akr_gv_const {lim : Limits} {σ : State} {c : ℕ} (h : (c : ℤ) ≤ lim.word) :
    (k c).Gives lim σ (c : ℤ) :=
  ⟨by simpa [Expr.Safe] using h, rfl⟩

lemma akr_gv_add {lim : Limits} {σ : State} {e1 e2 : Expr} {a b : ℤ}
    (h1 : e1.Gives lim σ a) (h2 : e2.Gives lim σ b) (hb : |a + b| ≤ lim.word) :
    (e1 +' e2).Gives lim σ (a + b) := by
  refine ⟨⟨h1.1, h2.1, ?_⟩, ?_⟩
  · simpa [Expr.val, Op.eval, h1.2, h2.2] using hb
  · simp [Expr.val, Op.eval, h1.2, h2.2]



lemma akr_gv_load {lim : Limits} {σ : State} {ea : Expr} {a : ℕ} {w : ℤ}
    (ha : ea.Gives lim σ (a : ℤ)) (hsp : a < lim.space) (hm : σ.mem a = w) :
    (M ea).Gives lim σ w := by
  refine ⟨⟨ha.1, ?_, ?_⟩, ?_⟩
  · rw [ha.2]; exact Int.natCast_nonneg a
  · rw [ha.2]; exact_mod_cast hsp
  · simp [Expr.val, ha.2, hm]

/-! ## Procedure 1: `akRowMaxBody` -/

/-! ## Procedure 2: `akStepCostBody` -/

/-- Fixed locals preserved by `akStepCostBody` (`0..13`). -/
private structure AkSCFix (RB HB MT n r ROWS rowStart TS BYU_ST BYU_LN gStart i u α : ℕ)
    (loc : ℕ → ℤ) : Prop where
  l0 : loc 0 = (RB : ℤ)
  l1 : loc 1 = (HB : ℤ)
  l2 : loc 2 = (MT : ℤ)
  l3 : loc 3 = (n : ℤ)
  l4 : loc 4 = (r : ℤ)
  l5 : loc 5 = (ROWS : ℤ)
  l6 : loc 6 = (rowStart : ℤ)
  l7 : loc 7 = (TS : ℤ)
  l8 : loc 8 = (BYU_ST : ℤ)
  l9 : loc 9 = (BYU_LN : ℤ)
  l10 : loc 10 = (gStart : ℤ)
  l11 : loc 11 = (i : ℤ)
  l12 : loc 12 = (u : ℤ)
  l13 : loc 13 = (α : ℤ)

end Modular
end APSPResearch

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


namespace APSPResearch
namespace Modular

open Light Finset

/-! ## Local arithmetic helpers -/

private theorem akkCsr_gv_add_nat {lim : Limits} {s : State} {e1 e2 : Expr} {a b : ℕ}
    (h1 : e1.Gives lim s (a : ℤ)) (h2 : e2.Gives lim s (b : ℤ))
    (hsum : ((a + b : ℕ) : ℤ) ≤ lim.word) :
    (e1 +' e2).Gives lim s ((a + b : ℕ) : ℤ) := by
  simpa [Nat.cast_add] using akr_gv_add (lim := lim) h1 h2
    (by rw [← Nat.cast_add, abs_of_nonneg (by positivity)]; exact hsum)

private theorem akkCsr_gv_add_k {lim : Limits} {s : State} {e : Expr} {a c : ℕ}
    (he : e.Gives lim s (a : ℤ)) (hc : (c : ℤ) ≤ lim.word)
    (hsum : ((a + c : ℕ) : ℤ) ≤ lim.word) :
    (e +' k c).Gives lim s ((a + c : ℕ) : ℤ) :=
  akkCsr_gv_add_nat he (akr_gv_const (lim := lim) (c := c) hc) hsum


/-! ## Section 1: Pure math for stable counting-sort CSR -/

/-- Indices `t < len` with `key t = b`, in increasing order (preserving relative order). -/
def akkCsr_bucket (key : ℕ → ℕ) (len b : ℕ) : List ℕ :=
  (List.range len).filter (fun t => key t == b)

/-- Number of indices `t < len` with `key t = b`. -/
def akkCsr_cnt (key : ℕ → ℕ) (len b : ℕ) : ℕ :=
  (akkCsr_bucket key len b).length

/-- Exclusive prefix sum of bucket sizes: `OFF[b] = ∑_{j < b} #{t < len | key t = j}`. -/
def akkCsr_off (key : ℕ → ℕ) (len b : ℕ) : ℕ :=
  ((List.range b).map (akkCsr_cnt key len)).sum

theorem akkCsr_bucket_zero (key : ℕ → ℕ) (b : ℕ) :
    akkCsr_bucket key 0 b = [] := rfl

theorem akkCsr_bucket_succ (key : ℕ → ℕ) (i b : ℕ) :
    akkCsr_bucket key (i + 1) b =
      akkCsr_bucket key i b ++ (if key i = b then [i] else []) := by
  unfold akkCsr_bucket
  rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  by_cases h : key i = b <;> simp [h]

theorem akkCsr_cnt_zero (key : ℕ → ℕ) (b : ℕ) : akkCsr_cnt key 0 b = 0 := rfl

theorem akkCsr_cnt_succ (key : ℕ → ℕ) (i b : ℕ) :
    akkCsr_cnt key (i + 1) b = akkCsr_cnt key i b + (if key i = b then 1 else 0) := by
  unfold akkCsr_cnt
  rw [akkCsr_bucket_succ, List.length_append]
  split_ifs <;> simp

theorem akkCsr_cnt_le (key : ℕ → ℕ) {i len : ℕ} (hi : i ≤ len) (b : ℕ) :
    akkCsr_cnt key i b ≤ akkCsr_cnt key len b := by
  induction hi with
  | refl => exact le_rfl
  | @step m _ ih => rw [akkCsr_cnt_succ]; omega

theorem akkCsr_cnt_lt_of_eq (key : ℕ → ℕ) {i len : ℕ} (hi : i < len) (b : ℕ) (hb : key i = b) :
    akkCsr_cnt key i b < akkCsr_cnt key len b := by
  have h1 : akkCsr_cnt key (i + 1) b ≤ akkCsr_cnt key len b := akkCsr_cnt_le key hi b
  rw [akkCsr_cnt_succ, ite_eq_left_iff.mpr (fun h => absurd hb h)] at h1; omega

theorem akkCsr_off_zero (key : ℕ → ℕ) (len : ℕ) : akkCsr_off key len 0 = 0 := rfl

theorem akkCsr_off_succ (key : ℕ → ℕ) (len b : ℕ) :
    akkCsr_off key len (b + 1) = akkCsr_off key len b + akkCsr_cnt key len b := by
  unfold akkCsr_off
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

theorem akkCsr_off_mono (key : ℕ → ℕ) (len : ℕ) {b₁ b₂ : ℕ} (h : b₁ ≤ b₂) :
    akkCsr_off key len b₁ ≤ akkCsr_off key len b₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih => rw [akkCsr_off_succ]; omega

theorem akkCsr_bucket_mem_iff (key : ℕ → ℕ) (len b t : ℕ) :
    t ∈ akkCsr_bucket key len b ↔ t < len ∧ key t = b := by
  simp [akkCsr_bucket]


theorem akkCsr_bucket_nodup (key : ℕ → ℕ) (len b : ℕ) :
    (akkCsr_bucket key len b).Nodup :=
  (List.nodup_range).filter _



private theorem akkCsr_count_flatMap_range (key : ℕ → ℕ) (len nBkt x : ℕ) :
    ((List.range nBkt).flatMap (akkCsr_bucket key len)).count x =
      if x < len ∧ key x < nBkt then 1 else 0 := by
  induction nBkt with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.count_append, ih]
    have hnd : (akkCsr_bucket key len m).Nodup := akkCsr_bucket_nodup key len m
    by_cases hmem : x ∈ akkCsr_bucket key len m
    · rw [List.count_eq_one_of_mem hnd hmem]
      obtain ⟨hxlt, hkx⟩ := (akkCsr_bucket_mem_iff key len m x).mp hmem
      split_ifs <;> omega
    · rw [List.count_eq_zero_of_not_mem hmem]
      have hneq : ¬ (x < len ∧ key x = m) := fun h => hmem ((akkCsr_bucket_mem_iff key len m x).mpr h)
      split_ifs <;> omega

/-- The concatenation of all buckets `0 .. nBkt - 1` is a permutation of `List.range len`. -/
theorem akkCsr_flatMap_perm (key : ℕ → ℕ) (len nBkt : ℕ)
    (hkey : ∀ t < len, key t < nBkt) :
    ((List.range nBkt).flatMap (akkCsr_bucket key len)).Perm (List.range len) := by
  rw [List.perm_iff_count]; intro x; rw [akkCsr_count_flatMap_range]
  by_cases hx : x < len
  · have hmem : x ∈ List.range len := List.mem_range.mpr hx
    rw [List.count_eq_one_of_mem List.nodup_range hmem]; split_ifs with h
    · rfl
    · exact absurd ⟨hx, hkey x hx⟩ h
  · have hnot : x ∉ List.range len := by simpa [List.mem_range] using hx
    rw [List.count_eq_zero_of_not_mem hnot]; split_ifs with h
    · exact absurd h.1 hx
    · rfl

/-- Total offset `OFF[nBkt]` equals `len` when every key is `< nBkt`. -/
theorem akkCsr_off_total (key : ℕ → ℕ) (len nBkt : ℕ)
    (hkey : ∀ t < len, key t < nBkt) :
    akkCsr_off key len nBkt = len := by
  have hlen := (akkCsr_flatMap_perm key len nBkt hkey).length_eq
  rw [List.length_flatMap, List.length_range] at hlen
  unfold akkCsr_off akkCsr_cnt; exact hlen

/-! ## Section 2: 2-Pass Counting-Sort CSR Builder (`akkBuildCsrBody` / `akkBuildCsr_ends`) -/

/-- **2-Pass Counting-Sort CSR Builder (`akkBuildCsrBody`)**:
Given `KEY[0 .. len - 1]` with values `< nBkt`, builds `OFF[0 .. nBkt]` and `VAL[0 .. len - 1]`
using cursor array `CUR[0 .. nBkt - 1]`.

Arguments (locals `0..5`):
`0: KEY`, `1: len`, `2: nBkt`, `3: OFF`, `4: CUR`, `5: VAL`.
Scratch locals (`6..9`): `6: i`, `7: b`, `8: s/p`, `9: c`. -/
def akkBuildCsrBody : Stmt :=
  -- Pass 1: zero CUR[0 .. nBkt - 1]
  .set 6 (k 0) ;;
  .while (v 6 <' v 2)
    (.store (v 4 +' v 6) (k 0) ;;
     .set 6 (v 6 +' k 1)) ;;
  -- Pass 2: histogram CUR[KEY[i]] += 1 for i = 0 .. len - 1
  .set 6 (k 0) ;;
  .while (v 6 <' v 1)
    (.set 7 (M (v 0 +' v 6)) ;;
     .store (v 4 +' v 7) (M (v 4 +' v 7) +' k 1) ;;
     .set 6 (v 6 +' k 1)) ;;
  -- Pass 3: exclusive prefix sum into OFF[0 .. nBkt] and CUR[0 .. nBkt - 1]
  .set 6 (k 0) ;;
  .set 8 (k 0) ;;
  .while (v 6 <' v 2)
    (.set 9 (M (v 4 +' v 6)) ;;
     .store (v 3 +' v 6) (v 8) ;;
     .store (v 4 +' v 6) (v 8) ;;
     .set 8 (v 8 +' v 9) ;;
     .set 6 (v 6 +' k 1)) ;;
  .store (v 3 +' v 2) (v 8) ;;
  -- Pass 4: stable scatter VAL[CUR[KEY[i]]++] = i for i = 0 .. len - 1
  .set 6 (k 0) ;;
  .while (v 6 <' v 1)
    (.set 7 (M (v 0 +' v 6)) ;;
     .set 8 (M (v 4 +' v 7)) ;;
     .store (v 5 +' v 8) (v 6) ;;
     .store (v 4 +' v 7) (v 8 +' k 1) ;;
     .set 6 (v 6 +' k 1))

set_option maxHeartbeats 1200000 in
/-- **Exact specification of `akkBuildCsrBody`**:
Builds `OFF[0 .. nBkt]` (`OFF[b] = akkCsr_off key len b`) and `VAL[0 .. len - 1]`
(`VAL[OFF[b] + k] = (akkCsr_bucket key len b).getD k 0`) in `85 * len + 65 * nBkt + 90` steps,
preserving all memory outside `[OFF, OFF + nBkt + 1) ∪ [CUR, CUR + nBkt) ∪ [VAL, VAL + len)`. -/
theorem akkBuildCsr_ends {lim : Limits} {P : Program} {dp KEY len nBkt OFF CUR VAL : ℕ}
    {μ : ℕ → ℤ} {key : ℕ → ℕ}
    (hkey : ∀ t < len, μ (KEY + t) = (key t : ℤ) ∧ key t < nBkt)
    (hdisj_ko : KEY + len ≤ OFF ∨ OFF + (nBkt + 1) ≤ KEY)
    (hdisj_kc : KEY + len ≤ CUR ∨ CUR + nBkt ≤ KEY)
    (hdisj_kv : KEY + len ≤ VAL ∨ VAL + len ≤ KEY)
    (hdisj_oc : OFF + (nBkt + 1) ≤ CUR ∨ CUR + nBkt ≤ OFF)
    (hdisj_ov : OFF + (nBkt + 1) ≤ VAL ∨ VAL + len ≤ OFF)
    (hdisj_cv : CUR + nBkt ≤ VAL ∨ VAL + len ≤ CUR)
    (hsp_k : KEY + len ≤ lim.space)
    (hsp_o : OFF + (nBkt + 1) ≤ lim.space)
    (hsp_c : CUR + nBkt ≤ lim.space)
    (hsp_v : VAL + len ≤ lim.space)
    (hspw : (lim.space : ℤ) ≤ lim.word)
    (hw1 : (1 : ℤ) ≤ lim.word) :
    Ends lim P dp akkBuildCsrBody
      ⟨frame [(KEY : ℤ), len, nBkt, OFF, CUR, VAL], μ⟩
      (85 * len + 65 * nBkt + 90) fun σ =>
        (∀ a, (a < OFF ∨ OFF + (nBkt + 1) ≤ a) → (a < CUR ∨ CUR + nBkt ≤ a) →
          (a < VAL ∨ VAL + len ≤ a) → σ.mem a = μ a) ∧
        (∀ b ≤ nBkt, σ.mem (OFF + b) = (akkCsr_off key len b : ℤ)) ∧
        (∀ b < nBkt, ∀ k < (akkCsr_bucket key len b).length,
          σ.mem (VAL + (akkCsr_off key len b + k)) = ((akkCsr_bucket key len b).getD k 0 : ℤ)) := by
  unfold akkBuildCsrBody
  have htot : akkCsr_off key len nBkt = len :=
    akkCsr_off_total key len nBkt (fun t ht => (hkey t ht).2)
  set f0 := frame [(KEY : ℤ), len, nBkt, OFF, CUR, VAL]
  have hf0 : f0 0 = KEY ∧ f0 1 = len ∧ f0 2 = nBkt ∧ f0 3 = OFF ∧ f0 4 = CUR ∧ f0 5 = VAL := by
    simp [f0, frame]
  -- Pass 1: zero CUR[0 .. nBkt - 1]
  refine akr_setThen (0 : ℤ) ?_ (akr_gv_const (lim := lim) (c := 0) (by omega)) (by simp only [Expr.cost]; omega)
  set l0 := Function.update f0 6 (0 : ℤ)
  let I1 (i : ℕ) (σ : State) : Prop :=
    i ≤ nBkt ∧ σ.loc 0 = KEY ∧ σ.loc 1 = len ∧ σ.loc 2 = nBkt ∧ σ.loc 3 = OFF ∧ σ.loc 4 = CUR ∧ σ.loc 5 = VAL ∧
    σ.loc 6 = i ∧ (∀ a, a < CUR ∨ CUR + nBkt ≤ a → σ.mem a = μ a) ∧ (∀ b < i, σ.mem (CUR + b) = 0)
  refine akr_next (Q1 := I1 nBkt) (20 * nBkt + 15) ?_ (by simp only [Expr.cost]; omega) ?_
  · refine (Ends.while (Q := I1 nBkt) I1 nBkt (fun _ => 15) ?_ ?_ ?_).mono ?_ (fun _ h => h)
    · exact ⟨Nat.zero_le _, by simp [l0, hf0.1], by simp [l0, hf0.2.1], by simp [l0, hf0.2.2.1],
        by simp [l0, hf0.2.2.2.1], by simp [l0, hf0.2.2.2.2.1], by simp [l0, hf0.2.2.2.2.2],
        by simp [l0], fun _ _ => rfl, fun _ hb => by omega⟩
    · intro i ⟨li, μi⟩ hi hI
      obtain ⟨_, h0, h1, h2, h3, h4, h5, h6, hpres, hzero⟩ := hI; dsimp only at h0 h1 h2 h3 h4 h5 h6 hpres hzero
      refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h6, h2]; omega, ?_⟩
      have ha : (v 4 +' v 6).Gives lim ⟨li, μi⟩ ((CUR + i : ℕ) : ℤ) :=
        akkCsr_gv_add_nat (akr_gv_var (μ := μi) h4) (akr_gv_var (μ := μi) h6) (by clear * - hsp_c hspw hi; omega)
      refine akr_storeThen (CUR + i) (0 : ℤ) ?_ ⟨ha, akr_gv_const (lim := lim) (c := 0) (by omega), by clear * - hsp_c hi; omega⟩ (by simp only [Expr.cost]; omega)
      set μ1 := Function.update μi (CUR + i) (0 : ℤ)
      have he6 : (v 6 +' k 1).Gives lim ⟨li, μ1⟩ ((i + 1 : ℕ) : ℤ) := akkCsr_gv_add_k (akr_gv_var (μ := μ1) h6) hw1 (by clear * - hsp_c hspw hi; omega)
      refine akr_set ((i + 1 : ℕ) : ℤ) ?_ he6 (by simp only [Expr.cost]; omega)
      refine ⟨by omega, by simp [h0], by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5], by simp,
        fun a ha' => by change μ1 a = μ a; dsimp only [μ1]; rw [Function.update_of_ne (by clear * - ha' hi; omega)]; exact hpres a ha',
        fun b hb => by
          change μ1 (CUR + b) = 0; dsimp only [μ1]
          by_cases hbi : b = i
          · subst hbi; simp
          · rw [Function.update_of_ne (by omega)]; exact hzero b (by omega)⟩
    · intro σ hI; exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, hI.2.2.2.2.2.2.2.1, hI.2.2.2.1]; omega, hI⟩
    · have hcc : (v 6 <' v 2).cost = 3 := rfl; simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  rintro ⟨l1, μ1⟩ ⟨_, h1_0, h1_1, h1_2, h1_3, h1_4, h1_5, _, hpres1, hzero1⟩; dsimp only at h1_0 h1_1 h1_2 h1_3 h1_4 h1_5 hpres1 hzero1
  -- Pass 2: histogram CUR[KEY[i]] += 1
  refine akr_setThen (0 : ℤ) ?_ (akr_gv_const (lim := lim) (c := 0) (by omega)) (by simp only [Expr.cost]; omega)
  set l2 := Function.update l1 6 (0 : ℤ)
  let I2 (i : ℕ) (σ : State) : Prop :=
    i ≤ len ∧ σ.loc 0 = KEY ∧ σ.loc 1 = len ∧ σ.loc 2 = nBkt ∧ σ.loc 3 = OFF ∧ σ.loc 4 = CUR ∧ σ.loc 5 = VAL ∧
    σ.loc 6 = i ∧ (∀ a, a < CUR ∨ CUR + nBkt ≤ a → σ.mem a = μ a) ∧ (∀ b < nBkt, σ.mem (CUR + b) = (akkCsr_cnt key i b : ℤ))
  refine akr_next (Q1 := I2 len) (35 * len + 15) ?_ (by simp only [Expr.cost]; omega) ?_
  · refine (Ends.while (Q := I2 len) I2 len (fun _ => 30) ?_ ?_ ?_).mono ?_ (fun _ h => h)
    · exact ⟨Nat.zero_le _, by simp [l2, h1_0], by simp [l2, h1_1], by simp [l2, h1_2], by simp [l2, h1_3], by simp [l2, h1_4], by simp [l2, h1_5], by simp [l2], hpres1, fun b hb => by simpa [akkCsr_cnt_zero] using hzero1 b hb⟩
    · intro i ⟨li, μi⟩ hi hI
      obtain ⟨_, h0, h1, h2, h3, h4, h5, h6, hpres, hcnt⟩ := hI; dsimp only at h0 h1 h2 h3 h4 h5 h6 hpres hcnt
      refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h6, h1]; omega, ?_⟩
      obtain ⟨hki_mem, hki_lt⟩ := hkey i hi; set bi := key i
      have hki_eq : μi (KEY + i) = (bi : ℤ) := (hpres (KEY + i) (by clear * - hdisj_kc hi; rcases hdisj_kc with h | h <;> [left; right] <;> omega)).trans hki_mem
      have he7 : (M (v 0 +' v 6)).Gives lim ⟨li, μi⟩ (bi : ℤ) :=
        akr_gv_load (a := KEY + i) (akkCsr_gv_add_nat (akr_gv_var (μ := μi) h0) (akr_gv_var (μ := μi) h6) (by clear * - hsp_k hspw hi; omega)) (by clear * - hsp_k hi; omega) hki_eq
      refine akr_setThen (bi : ℤ) ?_ he7 (by simp only [Expr.cost]; omega); set li1 := Function.update li 7 (bi : ℤ)
      have ha_cur : (v 4 +' v 7).Gives lim ⟨li1, μi⟩ ((CUR + bi : ℕ) : ℤ) :=
        akkCsr_gv_add_nat (akr_gv_var (μ := μi) (by simp [li1, h4])) (akr_gv_var (μ := μi) (by simp [li1])) (by clear * - hsp_c hspw hki_lt; omega)
      have hcnt_le : akkCsr_cnt key i bi < len := by
        have hlt := akkCsr_cnt_lt_of_eq key hi bi rfl
        have h1' : akkCsr_off key len (bi + 1) ≤ akkCsr_off key len nBkt := akkCsr_off_mono key len hki_lt
        rw [akkCsr_off_succ] at h1'; omega
      have hv_old : (M (v 4 +' v 7)).Gives lim ⟨li1, μi⟩ (akkCsr_cnt key i bi : ℤ) :=
        akr_gv_load (a := CUR + bi) ha_cur (by clear * - hsp_c hki_lt; omega) (hcnt bi hki_lt)
      have hv_new : (M (v 4 +' v 7) +' k 1).Gives lim ⟨li1, μi⟩ ((akkCsr_cnt key i bi + 1 : ℕ) : ℤ) :=
        akkCsr_gv_add_k hv_old hw1 (by clear * - hsp_k hspw hcnt_le; omega)
      refine akr_storeThen (CUR + bi) ((akkCsr_cnt key i bi + 1 : ℕ) : ℤ) ?_ ⟨ha_cur, hv_new, by clear * - hsp_c hki_lt; omega⟩ (by simp only [Expr.cost]; omega)
      set μi1 := Function.update μi (CUR + bi) ((akkCsr_cnt key i bi + 1 : ℕ) : ℤ)
      have he6 : (v 6 +' k 1).Gives lim ⟨li1, μi1⟩ ((i + 1 : ℕ) : ℤ) := akkCsr_gv_add_k (akr_gv_var (μ := μi1) (by simp [li1, h6])) hw1 (by clear * - hsp_k hspw hi; omega)
      refine akr_set ((i + 1 : ℕ) : ℤ) ?_ he6 (by simp only [Expr.cost]; omega)
      refine ⟨by omega, by simp [li1, h0], by simp [li1, h1], by simp [li1, h2], by simp [li1, h3], by simp [li1, h4], by simp [li1, h5], by simp,
        fun a ha' => by change μi1 a = μ a; dsimp only [μi1]; rw [Function.update_of_ne (by clear * - ha' hki_lt; omega)]; exact hpres a ha',
        fun b hb => by
          change μi1 (CUR + b) = (akkCsr_cnt key (i + 1) b : ℤ); rw [akkCsr_cnt_succ]; dsimp only [μi1]
          by_cases hbb : b = bi
          · subst hbb; simp [bi]
          · rw [Function.update_of_ne (by omega)]; simp [bi, Ne.symm hbb, hcnt b hb]⟩
    · intro σ hI; exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, hI.2.2.2.2.2.2.2.1, hI.2.2.1]; omega, hI⟩
    · have hcc : (v 6 <' v 1).cost = 3 := rfl; simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  rintro ⟨l3, μ3⟩ ⟨_, h3_0, h3_1, h3_2, h3_3, h3_4, h3_5, _, hpres3, hcnt3⟩; dsimp only at h3_0 h3_1 h3_2 h3_3 h3_4 h3_5 hpres3 hcnt3
  -- Pass 3: exclusive prefix sum into OFF[0 .. nBkt] and CUR[0 .. nBkt - 1]
  refine akr_setThen (0 : ℤ) ?_ (akr_gv_const (lim := lim) (c := 0) (by omega)) (by simp only [Expr.cost]; omega); set l4a := Function.update l3 6 (0 : ℤ)
  refine akr_setThen (0 : ℤ) ?_ (akr_gv_const (lim := lim) (c := 0) (by omega)) (by simp only [Expr.cost]; omega); set l4 := Function.update l4a 8 (0 : ℤ)
  let I3 (i : ℕ) (σ : State) : Prop :=
    i ≤ nBkt ∧ σ.loc 0 = KEY ∧ σ.loc 1 = len ∧ σ.loc 2 = nBkt ∧ σ.loc 3 = OFF ∧ σ.loc 4 = CUR ∧ σ.loc 5 = VAL ∧
    σ.loc 6 = i ∧ σ.loc 8 = (akkCsr_off key len i : ℤ) ∧
    (∀ a, (a < OFF ∨ OFF + (nBkt + 1) ≤ a) → (a < CUR ∨ CUR + nBkt ≤ a) → σ.mem a = μ a) ∧
    (∀ b < i, σ.mem (OFF + b) = (akkCsr_off key len b : ℤ) ∧ σ.mem (CUR + b) = (akkCsr_off key len b : ℤ)) ∧
    (∀ b, i ≤ b → b < nBkt → σ.mem (CUR + b) = (akkCsr_cnt key len b : ℤ))
  refine akr_next (Q1 := I3 nBkt) (45 * nBkt + 15) ?_ (by simp only [Expr.cost]; omega) ?_
  · refine (Ends.while (Q := I3 nBkt) I3 nBkt (fun _ => 40) ?_ ?_ ?_).mono ?_ (fun _ h => h)
    · exact ⟨Nat.zero_le _, by simp [l4, l4a, h3_0], by simp [l4, l4a, h3_1], by simp [l4, l4a, h3_2], by simp [l4, l4a, h3_3], by simp [l4, l4a, h3_4], by simp [l4, l4a, h3_5],
        by simp [l4, l4a], by simp [l4, akkCsr_off_zero], fun a _ hca => hpres3 a hca, fun _ hb => by omega, fun b _ hb => hcnt3 b hb⟩
    · intro i ⟨li, μi⟩ hi hI
      obtain ⟨_, h0, h1, h2, h3, h4, h5, h6, h8, hpres, hdone, hrem⟩ := hI; dsimp only at h0 h1 h2 h3 h4 h5 h6 h8 hpres hdone hrem
      refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h6, h2]; omega, ?_⟩
      have hoff_le : akkCsr_off key len (i + 1) ≤ len := (akkCsr_off_mono key len hi).trans htot.le
      have hoff_eq : akkCsr_off key len (i + 1) = akkCsr_off key len i + akkCsr_cnt key len i := akkCsr_off_succ key len i
      have ha_cur : (v 4 +' v 6).Gives lim ⟨li, μi⟩ ((CUR + i : ℕ) : ℤ) := akkCsr_gv_add_nat (akr_gv_var (μ := μi) h4) (akr_gv_var (μ := μi) h6) (by clear * - hsp_c hspw hi; omega)
      have he9 : (M (v 4 +' v 6)).Gives lim ⟨li, μi⟩ (akkCsr_cnt key len i : ℤ) := akr_gv_load (a := CUR + i) ha_cur (by clear * - hsp_c hi; omega) (hrem i le_rfl hi)
      refine akr_setThen (akkCsr_cnt key len i : ℤ) ?_ he9 (by simp only [Expr.cost]; omega); set li1 := Function.update li 9 (akkCsr_cnt key len i : ℤ)
      have ha_off : (v 3 +' v 6).Gives lim ⟨li1, μi⟩ ((OFF + i : ℕ) : ℤ) := akkCsr_gv_add_nat (akr_gv_var (μ := μi) (by simp [li1, h3])) (akr_gv_var (μ := μi) (by simp [li1, h6])) (by clear * - hsp_o hspw hi; omega)
      refine akr_storeThen (OFF + i) (akkCsr_off key len i : ℤ) ?_ ⟨ha_off, akr_gv_var (μ := μi) (by simp [li1, h8]), by clear * - hsp_o hi; omega⟩ (by simp only [Expr.cost]; omega)
      set μi1 := Function.update μi (OFF + i) (akkCsr_off key len i : ℤ)
      have ha_cur1 : (v 4 +' v 6).Gives lim ⟨li1, μi1⟩ ((CUR + i : ℕ) : ℤ) := akkCsr_gv_add_nat (akr_gv_var (μ := μi1) (by simp [li1, h4])) (akr_gv_var (μ := μi1) (by simp [li1, h6])) (by clear * - hsp_c hspw hi; omega)
      refine akr_storeThen (CUR + i) (akkCsr_off key len i : ℤ) ?_ ⟨ha_cur1, akr_gv_var (μ := μi1) (by simp [li1, h8]), by clear * - hsp_c hi; omega⟩ (by simp only [Expr.cost]; omega)
      set μi2 := Function.update μi1 (CUR + i) (akkCsr_off key len i : ℤ)
      have he8 : (v 8 +' v 9).Gives lim ⟨li1, μi2⟩ ((akkCsr_off key len (i + 1) : ℕ) : ℤ) := by
        rw [hoff_eq]; exact akkCsr_gv_add_nat (akr_gv_var (μ := μi2) (by simp [li1, h8])) (akr_gv_var (μ := μi2) (by simp [li1])) (by clear * - hsp_k hspw hoff_le hoff_eq; omega)
      refine akr_setThen (akkCsr_off key len (i + 1) : ℤ) ?_ he8 (by simp only [Expr.cost]; omega); set li2 := Function.update li1 8 (akkCsr_off key len (i + 1) : ℤ)
      have he6 : (v 6 +' k 1).Gives lim ⟨li2, μi2⟩ ((i + 1 : ℕ) : ℤ) := akkCsr_gv_add_k (akr_gv_var (μ := μi2) (by simp [li2, li1, h6])) hw1 (by clear * - hsp_c hspw hi; omega)
      refine akr_set ((i + 1 : ℕ) : ℤ) ?_ he6 (by simp only [Expr.cost]; omega)
      refine ⟨by omega, by simp [li2, li1, h0], by simp [li2, li1, h1], by simp [li2, li1, h2], by simp [li2, li1, h3], by simp [li2, li1, h4], by simp [li2, li1, h5], by simp, by simp [li2],
        fun a hoa hca => by change μi2 a = μ a; dsimp only [μi2, μi1]; rw [Function.update_of_ne (by clear * - hca hi; omega), Function.update_of_ne (by clear * - hoa hi; omega)]; exact hpres a hoa hca,
        fun b hb => by
          change μi2 (OFF + b) = (akkCsr_off key len b : ℤ) ∧ μi2 (CUR + b) = (akkCsr_off key len b : ℤ); dsimp only [μi2, μi1]
          by_cases hbi : b = i
          · subst hbi; rw [Function.update_of_ne (by clear * - hdisj_oc hi; rcases hdisj_oc with h | h <;> omega), Function.update_self, Function.update_self]; exact ⟨rfl, rfl⟩
          · rw [Function.update_of_ne (by clear * - hdisj_oc hi hb; rcases hdisj_oc with h | h <;> omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by clear * - hdisj_oc hi hb; rcases hdisj_oc with h | h <;> omega)]; exact hdone b (by omega),
        fun b hbi hb => by
          change μi2 (CUR + b) = (akkCsr_cnt key len b : ℤ)
          dsimp only [μi2, μi1]
          rw [Function.update_of_ne (by omega),
            Function.update_of_ne (by clear * - hdisj_oc hi hb; rcases hdisj_oc with h | h <;> omega)]
          exact hrem b (by omega) hb⟩
    · intro σ hI
      exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, hI.2.2.2.2.2.2.2.1, hI.2.2.2.1]; omega, hI⟩
    · have hcc : (v 6 <' v 2).cost = 3 := rfl
      simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  rintro ⟨l5, μ5⟩ ⟨_, h5_0, h5_1, h5_2, h5_3, h5_4, h5_5, _, h5_8, hpres5, hdone5, _⟩
  dsimp only at h5_0 h5_1 h5_2 h5_3 h5_4 h5_5 h5_8 hpres5 hdone5
  -- Store OFF[nBkt] = s (= akkCsr_off key len nBkt)
  have ha_offn : (v 3 +' v 2).Gives lim ⟨l5, μ5⟩ ((OFF + nBkt : ℕ) : ℤ) :=
    akkCsr_gv_add_nat (akr_gv_var (μ := μ5) h5_3) (akr_gv_var (μ := μ5) h5_2)
      (by clear * - hsp_o hspw; omega)
  refine akr_storeThen (OFF + nBkt) (akkCsr_off key len nBkt : ℤ) ?_
    ⟨ha_offn, akr_gv_var (μ := μ5) h5_8, by clear * - hsp_o; omega⟩ (by simp only [Expr.cost]; omega)
  set μ6 := Function.update μ5 (OFF + nBkt) (akkCsr_off key len nBkt : ℤ)
  have hoff6 : ∀ b ≤ nBkt, μ6 (OFF + b) = (akkCsr_off key len b : ℤ) := fun b hb => by
    dsimp only [μ6]
    by_cases hbn : b = nBkt
    · subst hbn; simp
    · rw [Function.update_of_ne (by omega)]; exact (hdone5 b (by omega)).1
  have hcur6 : ∀ b < nBkt, μ6 (CUR + b) = (akkCsr_off key len b : ℤ) := fun b hb => by
    dsimp only [μ6]
    rw [Function.update_of_ne (by clear * - hdisj_oc hb; rcases hdisj_oc with h | h <;> omega)]
    exact (hdone5 b hb).2
  have hpres6 : ∀ a, (a < OFF ∨ OFF + (nBkt + 1) ≤ a) → (a < CUR ∨ CUR + nBkt ≤ a) → μ6 a = μ a :=
    fun a hoa hca => by
      dsimp only [μ6]; rw [Function.update_of_ne (by clear * - hoa; omega)]; exact hpres5 a hoa hca
  -- Pass 4: stable scatter VAL[CUR[KEY[i]]++] = i
  refine akr_setThen (0 : ℤ) ?_ (akr_gv_const (lim := lim) (c := 0) (by omega))
    (by simp only [Expr.cost]; omega)
  set l7 := Function.update l5 6 (0 : ℤ)
  let I4 (i : ℕ) (σ : State) : Prop :=
    i ≤ len ∧
    σ.loc 0 = KEY ∧ σ.loc 1 = len ∧ σ.loc 2 = nBkt ∧ σ.loc 3 = OFF ∧ σ.loc 4 = CUR ∧ σ.loc 5 = VAL ∧
    σ.loc 6 = i ∧
    (∀ a, (a < OFF ∨ OFF + (nBkt + 1) ≤ a) → (a < CUR ∨ CUR + nBkt ≤ a) →
      (a < VAL ∨ VAL + len ≤ a) → σ.mem a = μ a) ∧
    (∀ b ≤ nBkt, σ.mem (OFF + b) = (akkCsr_off key len b : ℤ)) ∧
    (∀ b < nBkt, σ.mem (CUR + b) = ((akkCsr_off key len b + akkCsr_cnt key i b : ℕ) : ℤ)) ∧
    (∀ b < nBkt, ∀ k < (akkCsr_bucket key i b).length,
      σ.mem (VAL + (akkCsr_off key len b + k)) = ((akkCsr_bucket key i b).getD k 0 : ℤ))
  refine (Ends.while (Q := I4 len) I4 len (fun _ => 45) ?_ ?_ ?_).mono ?_ ?_
  · refine ⟨Nat.zero_le _, by simp [l7, h5_0], by simp [l7, h5_1], by simp [l7, h5_2],
      by simp [l7, h5_3], by simp [l7, h5_4], by simp [l7, h5_5], by simp [l7],
      fun a hoa hca _ => hpres6 a hoa hca, hoff6,
      fun b hb => by simpa [akkCsr_cnt_zero] using hcur6 b hb,
      fun _ _ _ hk => by simp [akkCsr_bucket_zero] at hk⟩
  · intro i ⟨li, μi⟩ hi hI
    obtain ⟨_, h0, h1, h2, h3, h4, h5, h6, hpres, hoff, hcur, hval⟩ := hI
    dsimp only at h0 h1 h2 h3 h4 h5 h6 hpres hoff hcur hval
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h6, h1]; omega, ?_⟩
    obtain ⟨hki_mem, hki_lt⟩ := hkey i hi
    set bi := key i
    have hki_eq : μi (KEY + i) = (bi : ℤ) :=
      (hpres (KEY + i)
        (by clear * - hdisj_ko hi; rcases hdisj_ko with h | h <;> [left; right] <;> omega)
        (by clear * - hdisj_kc hi; rcases hdisj_kc with h | h <;> [left; right] <;> omega)
        (by clear * - hdisj_kv hi; rcases hdisj_kv with h | h <;> [left; right] <;> omega)).trans hki_mem
    have he7 : (M (v 0 +' v 6)).Gives lim ⟨li, μi⟩ (bi : ℤ) :=
      akr_gv_load (a := KEY + i)
        (akkCsr_gv_add_nat (akr_gv_var (μ := μi) h0) (akr_gv_var (μ := μi) h6)
          (by clear * - hsp_k hspw hi; omega))
        (by clear * - hsp_k hi; omega) hki_eq
    refine akr_setThen (bi : ℤ) ?_ he7 (by simp only [Expr.cost]; omega)
    set li1 := Function.update li 7 (bi : ℤ)
    set pos := akkCsr_off key len bi + akkCsr_cnt key i bi
    have hcnt_lt : akkCsr_cnt key i bi < akkCsr_cnt key len bi :=
      akkCsr_cnt_lt_of_eq key hi bi rfl
    have hpos_lt_next : pos < akkCsr_off key len (bi + 1) := by
      dsimp only [pos]; rw [akkCsr_off_succ]; omega
    have hpos_lt_len : pos < len := by
      have hle : akkCsr_off key len (bi + 1) ≤ len := (akkCsr_off_mono key len hki_lt).trans htot.le
      omega
    have ha_cur : (v 4 +' v 7).Gives lim ⟨li1, μi⟩ ((CUR + bi : ℕ) : ℤ) :=
      akkCsr_gv_add_nat (akr_gv_var (μ := μi) (by simp [li1, h4]))
        (akr_gv_var (μ := μi) (by simp [li1])) (by clear * - hsp_c hspw hki_lt; omega)
    have he8 : (M (v 4 +' v 7)).Gives lim ⟨li1, μi⟩ (pos : ℤ) :=
      akr_gv_load (a := CUR + bi) ha_cur (by clear * - hsp_c hki_lt; omega) (hcur bi hki_lt)
    refine akr_setThen (pos : ℤ) ?_ he8 (by simp only [Expr.cost]; omega)
    set li2 := Function.update li1 8 (pos : ℤ)
    have ha_val : (v 5 +' v 8).Gives lim ⟨li2, μi⟩ ((VAL + pos : ℕ) : ℤ) :=
      akkCsr_gv_add_nat (akr_gv_var (μ := μi) (by simp [li2, li1, h5]))
        (akr_gv_var (μ := μi) (by simp [li2])) (by clear * - hsp_v hspw hpos_lt_len; omega)
    refine akr_storeThen (VAL + pos) (i : ℤ) ?_
      ⟨ha_val, akr_gv_var (μ := μi) (by simp [li2, li1, h6]), by clear * - hsp_v hpos_lt_len; omega⟩
      (by simp only [Expr.cost]; omega)
    set μi1 := Function.update μi (VAL + pos) (i : ℤ)
    have ha_cur2 : (v 4 +' v 7).Gives lim ⟨li2, μi1⟩ ((CUR + bi : ℕ) : ℤ) :=
      akkCsr_gv_add_nat (akr_gv_var (μ := μi1) (by simp [li2, li1, h4]))
        (akr_gv_var (μ := μi1) (by simp [li2, li1])) (by clear * - hsp_c hspw hki_lt; omega)
    have hv_pos1 : (v 8 +' k 1).Gives lim ⟨li2, μi1⟩ ((pos + 1 : ℕ) : ℤ) :=
      akkCsr_gv_add_k (akr_gv_var (μ := μi1) (by simp [li2])) hw1
        (by clear * - hsp_v hspw hpos_lt_len; omega)
    refine akr_storeThen (CUR + bi) ((pos + 1 : ℕ) : ℤ) ?_
      ⟨ha_cur2, hv_pos1, by clear * - hsp_c hki_lt; omega⟩ (by simp only [Expr.cost]; omega)
    set μi2 := Function.update μi1 (CUR + bi) ((pos + 1 : ℕ) : ℤ)
    have he6 : (v 6 +' k 1).Gives lim ⟨li2, μi2⟩ ((i + 1 : ℕ) : ℤ) :=
      akkCsr_gv_add_k (akr_gv_var (μ := μi2) (by simp [li2, li1, h6])) hw1
        (by clear * - hsp_k hspw hi; omega)
    refine akr_set ((i + 1 : ℕ) : ℤ) ?_ he6 (by simp only [Expr.cost]; omega)
    refine ⟨by omega, by simp [li2, li1, h0], by simp [li2, li1, h1], by simp [li2, li1, h2],
      by simp [li2, li1, h3], by simp [li2, li1, h4], by simp [li2, li1, h5], by simp,
      fun a hoa hca hva => by
        change μi2 a = μ a; dsimp only [μi2, μi1]
        rw [Function.update_of_ne (by clear * - hca hki_lt; omega),
          Function.update_of_ne (by clear * - hva hpos_lt_len; omega)]
        exact hpres a hoa hca hva,
      fun b hb => by
        change μi2 (OFF + b) = (akkCsr_off key len b : ℤ); dsimp only [μi2, μi1]
        rw [Function.update_of_ne (by clear * - hdisj_oc hb hki_lt; rcases hdisj_oc with h | h <;> omega),
          Function.update_of_ne (by clear * - hdisj_ov hb hpos_lt_len; rcases hdisj_ov with h | h <;> omega)]
        exact hoff b hb,
      fun b hb => by
        change μi2 (CUR + b) = ((akkCsr_off key len b + akkCsr_cnt key (i + 1) b : ℕ) : ℤ)
        rw [akkCsr_cnt_succ]; dsimp only [μi2, μi1]
        by_cases hbb : b = bi
        · subst hbb; simp [pos, bi, Nat.add_assoc]
        · rw [Function.update_of_ne (by omega),
            Function.update_of_ne (by clear * - hdisj_cv hb hpos_lt_len; rcases hdisj_cv with h | h <;> omega)]
          simp [bi, Ne.symm hbb, hcur b hb],
      fun b hb k hk => by
        change μi2 (VAL + (akkCsr_off key len b + k)) = ((akkCsr_bucket key (i + 1) b).getD k 0 : ℤ)
        have hbk_le_len : akkCsr_off key len b + k < len := by
          have hk_le : k < akkCsr_cnt key len b := by
            have hle : akkCsr_cnt key (i + 1) b ≤ akkCsr_cnt key len b := akkCsr_cnt_le key (by omega) b
            unfold akkCsr_cnt at hle ⊢; omega
          have hnext : akkCsr_off key len (b + 1) ≤ len := (akkCsr_off_mono key len hb).trans htot.le
          rw [akkCsr_off_succ] at hnext; omega
        dsimp only [μi2, μi1]
        rw [Function.update_of_ne (by clear * - hdisj_cv hki_lt hbk_le_len; rcases hdisj_cv with h | h <;> omega)]
        by_cases hbb : b = bi
        · subst hbb
          have hbk_eq : akkCsr_bucket key (i + 1) bi = akkCsr_bucket key i bi ++ [i] := by
            simpa [bi] using akkCsr_bucket_succ key i bi
          have hlen_succ : (akkCsr_bucket key (i + 1) bi).length = akkCsr_cnt key i bi + 1 := by
            rw [hbk_eq, List.length_append, List.length_singleton]; rfl
          by_cases hkeq : k = akkCsr_cnt key i bi
          · subst hkeq
            rw [show akkCsr_off key len bi + akkCsr_cnt key i bi = pos from rfl, Function.update_self,
              List.getD_eq_getElem _ _ hk]
            simp [hbk_eq, akkCsr_cnt]
          · have hk_lt : k < (akkCsr_bucket key i bi).length := by unfold akkCsr_cnt at hlen_succ hkeq; omega
            rw [Function.update_of_ne (by dsimp only [pos]; unfold akkCsr_cnt; omega)]
            rw [hval bi hb k hk_lt, List.getD_eq_getElem _ _ hk_lt, List.getD_eq_getElem _ _ hk]
            simp [hbk_eq, List.getElem_append_left hk_lt]
        · have hbk_eq : akkCsr_bucket key (i + 1) b = akkCsr_bucket key i b := by
            simpa [bi, Ne.symm hbb] using akkCsr_bucket_succ key i b
          have hk_lt : k < (akkCsr_bucket key i b).length := by simpa [hbk_eq] using hk
          have hne_pos : akkCsr_off key len b + k ≠ pos := by
            by_cases hlt : b < bi
            · have h1' : akkCsr_off key len (b + 1) ≤ akkCsr_off key len bi := akkCsr_off_mono key len hlt
              have h2' : akkCsr_cnt key i b ≤ akkCsr_cnt key len b := akkCsr_cnt_le key (Nat.le_of_lt hi) b
              rw [akkCsr_off_succ] at h1'; dsimp only [pos]; unfold akkCsr_cnt at h1' h2'; omega
            · have hgt : bi + 1 ≤ b := by omega
              have h1' : akkCsr_off key len (bi + 1) ≤ akkCsr_off key len b := akkCsr_off_mono key len hgt
              omega
          rw [Function.update_of_ne (by omega), hbk_eq]
          exact hval b hb k hk_lt⟩
  · intro σ hI
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, hI.2.2.2.2.2.2.2.1, hI.2.2.1]; omega, hI⟩
  · have hcc : (v 6 <' v 1).cost = 3 := rfl
    simp only [hcc, Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  · rintro σ ⟨_, _, _, _, _, _, _, _, hpres, hoff, _, hval⟩
    exact ⟨hpres, hoff, hval⟩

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


namespace APSPResearch
namespace Modular

open Light Finset Filter

/-! ## Private Light-RAM Arithmetic Helpers -/

private theorem pg_gv_add_nat {lim : Limits} {s : State} {e1 e2 : Expr} {a b : ℕ}
    (h1 : e1.Gives lim s (a : ℤ)) (h2 : e2.Gives lim s (b : ℤ)) (hsum : ((a + b : ℕ) : ℤ) ≤ lim.word) :
    (e1 +' e2).Gives lim s ((a + b : ℕ) : ℤ) := by
  simpa [Nat.cast_add] using akr_gv_add (lim := lim) h1 h2 (by rw [← Nat.cast_add, abs_of_nonneg (by positivity)]; exact hsum)
private theorem pg_gv_add_k {lim : Limits} {s : State} {e : Expr} {a c : ℕ}
    (he : e.Gives lim s (a : ℤ)) (hc : (c : ℤ) ≤ lim.word) (hsum : ((a + c : ℕ) : ℤ) ≤ lim.word) :
    (e +' k c).Gives lim s ((a + c : ℕ) : ℤ) := pg_gv_add_nat he (akr_gv_const (lim := lim) (c := c) hc) hsum

/-! ## Section 1: Light-RAM Chart-Parameter & Power-of-Two Cap Evaluator -/

/-- **Light-RAM `Nat.log 2 n` routine (`akkLgLog2Body`)**: Args `0: n` (`1 ≤ n`). Returns `Nat.log 2 n` in `v 0`. -/
def akkLgLog2Body : Stmt :=
  .set 1 (k 0) ;; .set 2 (k 1) ;; .while (v 2 +' v 2 <' v 0 +' k 1) (.set 2 (v 2 +' v 2) ;; .set 1 (v 1 +' k 1)) ;; .set 0 (v 1)

set_option maxHeartbeats 600000 in
/-- **Exact specification of `akkLgLog2Body`**: computes `Nat.log 2 n` in `20 * Nat.log 2 n + 25` steps. -/
theorem akkLgLog2_ends {lim : Limits} {P : Program} {dp n : ℕ} {μ : ℕ → ℤ}
    (hn : 1 ≤ n) (hw : ((2 * n + 2 : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P dp akkLgLog2Body ⟨frame [(n : ℤ)], μ⟩ (20 * Nat.log 2 n + 25) fun σ =>
      σ.loc 0 = (Nat.log 2 n : ℤ) ∧ σ.mem = μ := by
  unfold akkLgLog2Body; set lg := Nat.log 2 n
  have h2lg : 2 ^ lg ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlg_le : lg ≤ n := Nat.log_le_self 2 n; have hn_lt : n < 2 ^ (lg + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h1w : (1 : ℤ) ≤ lim.word := (by omega); set f0 := frame [(n : ℤ)]; have hf0 : f0 0 = (n : ℤ) := by simp [f0, frame]
  refine akr_setThen (0 : ℤ) ?_ (akr_gv_const (lim := lim) (c := 0) (by omega)) (by simp only [Expr.cost]; omega); set l1 := Function.update f0 1 (0 : ℤ)
  refine akr_setThen (1 : ℤ) ?_ (akr_gv_const (lim := lim) (c := 1) h1w) (by simp only [Expr.cost]; omega); set l2 := Function.update l1 2 (1 : ℤ)
  let I (i : ℕ) (σ : State) : Prop := i ≤ lg ∧ σ.mem = μ ∧ σ.loc 0 = (n : ℤ) ∧ σ.loc 1 = (i : ℤ) ∧ σ.loc 2 = ((2 ^ i : ℕ) : ℤ)
  refine akr_next (Q1 := I lg) (18 * lg + 15) ?_ (by simp only [Expr.cost]; omega) ?_
  · refine (Ends.while (Q := I lg) I lg (fun _ => 10) ?_ ?_ ?_).mono ?_ (fun _ h => h)
    · exact ⟨Nat.zero_le _, rfl, by simp [l2, l1, hf0], by simp [l2, l1], by simp [l2]⟩
    · intro i ⟨li, μi⟩ hi hI; obtain ⟨_, hμ, h0, h1, h2⟩ := hI; dsimp only at hμ h0 h1 h2; subst hμ
      have h2i : 2 ^ (i + 1) ≤ n := le_trans (Nat.pow_le_pow_right (by norm_num) hi) h2lg
      have hgv_d : (v 2 +' v 2).Gives lim ⟨li, μi⟩ ((2 ^ (i + 1) : ℕ) : ℤ) := by
        rw [show 2 ^ (i + 1) = 2 ^ i + 2 ^ i by rw [Nat.pow_succ, Nat.mul_two]]; exact pg_gv_add_nat (akr_gv_var (μ := μi) h2) (akr_gv_var (μ := μi) h2) (by omega)
      have hgv_n : (v 0 +' k 1).Gives lim ⟨li, μi⟩ ((n + 1 : ℕ) : ℤ) := pg_gv_add_k (akr_gv_var (μ := μi) h0) h1w (by omega)
      refine ⟨⟨hgv_d.1, hgv_n.1⟩, by simp only [Cond.Holds, hgv_d.2, hgv_n.2]; omega, ?_⟩
      refine akr_setThen ((2 ^ (i + 1) : ℕ) : ℤ) ?_ hgv_d (by simp only [Expr.cost]; omega); set li1 := Function.update li 2 ((2 ^ (i + 1) : ℕ) : ℤ)
      refine akr_set ((i + 1 : ℕ) : ℤ) ?_ (pg_gv_add_k (akr_gv_var (μ := μi) (by simp [li1, h1])) h1w (by omega)) (by simp only [Expr.cost]; omega)
      exact ⟨by omega, rfl, by simp [li1, h0], by simp, by simp [li1]⟩
    · intro ⟨lN, μN⟩ hI; obtain ⟨_, hμ, h0, h1, h2⟩ := hI; dsimp only at hμ h0 h1 h2; subst hμ
      have hgv_d : (v 2 +' v 2).Gives lim ⟨lN, μN⟩ ((2 ^ (lg + 1) : ℕ) : ℤ) := by
        rw [show 2 ^ (lg + 1) = 2 ^ lg + 2 ^ lg by rw [Nat.pow_succ, Nat.mul_two]]; exact pg_gv_add_nat (akr_gv_var (μ := μN) h2) (akr_gv_var (μ := μN) h2) (by omega)
      have hgv_n : (v 0 +' k 1).Gives lim ⟨lN, μN⟩ ((n + 1 : ℕ) : ℤ) := pg_gv_add_k (akr_gv_var (μ := μN) h0) h1w (by omega)
      exact ⟨⟨hgv_d.1, hgv_n.1⟩, by simp only [Cond.Holds, hgv_d.2, hgv_n.2]; omega, ⟨le_rfl, rfl, h0, h1, h2⟩⟩
    · have hcc : (v 2 +' v 2 <' v 0 +' k 1).cost = 7 := rfl; simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  rintro ⟨l3, μ3⟩ ⟨_, hμ3, _, h3_1, _⟩; dsimp only at hμ3 h3_1; subst hμ3
  exact akr_set (lg : ℤ) ⟨by simp, rfl⟩ (akr_gv_var (μ := μ3) h3_1) (by simp only [Expr.cost]; omega)

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# K-3 `modIncProd_rate`: second-level skeleton, definitions (`ModIp*`)

This file holds only definitions.

* **Flat block tensor** `ipBlockT d Φ` on one block in the task's layout (A index
  `((ab·AC+ac)·ACU+acu)·ABU+abu`, B index `(bc·AB+ab)·ABU+abu`, C index
  `((bc·AC+ac)·ACU+acu)·CU+cu`), and its `n`-th power `ipPowT` in base `|A|, |B|, |C|` (block 0
  least significant). A formula for `ipPowT d Φ s` is a `PpFormula` whose levels feed the shared
  Kronecker evaluator (`ppEvalBody`) unchanged.
* **Plan** `IpPlan`: a finite list of entries `(d, Φ, s, F)` (`F` a scaled integer formula for
  `ipPowT d Φ s`) and one Toom formula.
* **Time** `ipTime pl K`: on parameters `[BC, AB, AC, ACU, ABU, CU, t, L, Bd, size] ++ us`, the
  cost of the cheapest admissible entry times the Toom factor and a `log³`. With all dimensions
  `1` the effective power is `min t 1` (`Φ` is 0/1).
* **Covering** `IpCovers pl s ε`: every admissible `Φ` of the menu entry `s` has an entry, and
  every such entry costs `≤ 2^{sM(price+ε)}` per `s` blocks.
-/

namespace APSPResearch
namespace Modular

open Classical

/-! ## Flat block tensors -/

/-- Leg sizes of one block. -/
def ipXs (d : ShareDims) : ℕ := d.AB * d.AC * d.ACU * d.ABU
def ipYs (d : ShareDims) : ℕ := d.BC * d.AB * d.ABU
def ipZs (d : ShareDims) : ℕ := d.BC * d.AC * d.ACU * d.CU

/-- The contracted sharing pattern of one block on flat indices (zero-safe outside). -/
def ipBlockT (d : ShareDims) (Φ : List ℤ) (x y z : ℕ) : ℤ :=
  if x / d.ABU / d.ACU / d.AC = y / d.ABU % d.AB ∧
      x / d.ABU / d.ACU % d.AC = z / d.CU / d.ACU % d.AC ∧
      y / d.ABU / d.AB = z / d.CU / d.ACU / d.AC ∧
      x / d.ABU % d.ACU = z / d.CU % d.ACU ∧ x % d.ABU = y % d.ABU then
    Φ.getD ((x / d.ABU % d.ACU * d.ABU + x % d.ABU) * d.CU + z % d.CU) 0
  else 0

/-- The `n`-th power on base-`|A|, |B|, |C|` indices, block 0 least significant. -/
def ipPowT (d : ShareDims) (Φ : List ℤ) (n x y z : ℕ) : ℤ :=
  ∏ i ∈ Finset.range n,
    ipBlockT d Φ (x / ipXs d ^ i % ipXs d) (y / ipYs d ^ i % ipYs d) (z / ipZs d ^ i % ipZs d)

/-! ## Plans -/

/-- A plan entry: a scaled integer formula `F` for `s` blocks of `(d, Φ)`. -/
structure IpEnt : Type where
  d : ShareDims
  Φ : List ℤ
  s : ℕ
  F : PpFormula

/-- A valid entry: the formula identity for `ipPowT d Φ s`, a positive scale, the leg sizes. -/
def IpEnt.Ok (e : IpEnt) : Prop :=
  1 ≤ e.s ∧ e.F.Ok ∧ 0 < e.F.s ∧ 1 ≤ e.F.U.R ∧ e.F.U.X = ipXs e.d ^ e.s ∧
    e.F.V.X = ipYs e.d ^ e.s ∧ e.F.W.R = ipZs e.d ^ e.s ∧ e.F.T = ipPowT e.d e.Φ e.s

/-- A plan: formula entries and one Toom formula. -/
structure IpPlan : Type where
  ents : List IpEnt
  conv : PpConv

def IpPlan.Valid (pl : IpPlan) : Prop := ∀ e ∈ pl.ents, e.Ok

/-- An admissible `U` table at dimensions `d` and split `us` (as in `IncProdInst.Pre`). -/
def ipAdm (us : List (ℕ × ℕ × ℕ)) (d : ShareDims) (Φ : List ℤ) : Prop :=
  Φ.length = d.ACU * d.ABU * d.CU ∧ (∀ v ∈ Φ, v = 0 ∨ v = 1) ∧ IncPhiSplit us d Φ

/-! ## Time -/

/-- Per-level cost of the trivial (rank `|A|·|B|`) formula of one block, squared: the dense
mode transforms cost `R·X` per position and `Φ` must be read (fix 2026-12-14). -/
def ipTriv (d : ShareDims) : ℕ := max (ipXs d * ipYs d) (ipZs d) ^ 2

/-- The per-`s`-blocks size bound of an entry (rank and the three leg sizes). -/
def IpEnt.size (e : IpEnt) : ℕ :=
  max e.F.U.R (max (ipXs e.d ^ e.s) (max (ipYs e.d ^ e.s) (ipZs e.d ^ e.s)))

/-- Cost of an entry on `t` blocks: `⌊t/s⌋` formula levels and `t mod s` trivial levels. -/
def IpEnt.cost (e : IpEnt) (t : ℕ) : ℕ := e.size ^ (t / e.s) * ipTriv e.d ^ (t % e.s)

/-- Effective power: with all dimensions `1`, `Φ^{⊗t} = Φ^{⊗ min t 1}`. -/
def ipTeff (d : ShareDims) (t : ℕ) : ℕ :=
  if d.BC = 1 ∧ d.AB = 1 ∧ d.AC = 1 ∧ d.ACU = 1 ∧ d.ABU = 1 ∧ d.CU = 1 then min t 1 else t

/-- Cost on `t` (effective) blocks: the most expensive admissible entry, or the trivial cost
when some admissible table has no entry. -/
noncomputable def ipCost (pl : IpPlan) (d : ShareDims) (us : List (ℕ × ℕ × ℕ)) (t : ℕ) : ℕ :=
  max (if ∀ Φ, ipAdm us d Φ → ∃ e ∈ pl.ents, e.d = d ∧ e.Φ = Φ then 0 else ipTriv d ^ t)
    (((pl.ents.filter fun e => decide (e.d = d ∧ ipAdm us d e.Φ)).map fun e => e.cost t).foldr
      max 0)

/-- Parameters back to the split. -/
def ipUsOf : List ℕ → List (ℕ × ℕ × ℕ)
  | a :: b :: c :: r => (a, b, c) :: ipUsOf r
  | _ => []

/-- Parameters back to the dimensions. -/
def ipDimsOf (ps : List ℕ) : ShareDims :=
  ⟨ps.getD 0 0, ps.getD 1 0, ps.getD 2 0, ps.getD 3 0, ps.getD 4 0, ps.getD 5 0⟩

/-- The logarithmic factor (levels, divisions, selection): `log₂(size + Bd + 2) + 1`. -/
def ipLog (ps : List ℕ) : ℕ := Nat.log 2 (ps.getD 9 0 + ps.getD 8 0 + 2) + 1

/-- **The explicit time of the native solver** on `incProdTask.pars`. -/
noncomputable def ipTime (pl : IpPlan) (K : ℕ) (ps : List ℕ) : ℕ :=
  K * (ipLog ps ^ 3 *
    (ipCost pl (ipDimsOf ps) (ipUsOf (ps.drop 10)) (ipTeff (ipDimsOf ps) (ps.getD 6 0)) *
      (2 * pl.conv.b - 1) ^ Nat.clog pl.conv.b (ps.getD 7 0)) + 1)

/-- The plan covers the menu entry `s` at slack `ε`. -/
def IpCovers (pl : IpPlan) (s : List IncFactor × ℕ) (ε : ℝ) : Prop :=
  (∀ Φ, ipAdm (incMixUs s.1 s.2) (incMixDims s.1 s.2) Φ →
      ∃ e ∈ pl.ents, e.d = incMixDims s.1 s.2 ∧ e.Φ = Φ) ∧
    ∀ e ∈ pl.ents, e.d = incMixDims s.1 s.2 → ipAdm (incMixUs s.1 s.2) e.d e.Φ →
      (e.size : ℝ) ≤ (2 : ℝ) ^ (((e.s * s.2 : ℕ) : ℝ) * (incMixPrice s.1 + ε))

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# K-3 `modIncProd_rate`: second-level skeleton (`ModIp*`)

* `IpPlanExists` (IP-P, math): a plan covering every menu entry and admissible `Φ`;
* `IpNativeExists` (IP-N, native): a Light solver of `incProdTask` in time `ipTime pl K`;
* `IpTimeRate` (IP-T, real arithmetic): `ipTime` is within the rate.

The math leaves of IP-P are typed rank statements (IP1-S, IP1-D, IP2-M) and the conversion to a
flat integer formula (IP2-F).
-/

namespace APSPResearch
namespace Modular

open Light Classical

/-- The parameters of `incProdTask` at a menu entry (as in `IncProdRate`). -/
def ipParsOf (s : List IncFactor × ℕ) (t L Bd : ℕ) : List ℕ :=
  [(incMixDims s.1 s.2).BC, (incMixDims s.1 s.2).AB,
    (incMixDims s.1 s.2).AC, (incMixDims s.1 s.2).ACU,
    (incMixDims s.1 s.2).ABU, (incMixDims s.1 s.2).CU, t, L, Bd,
    incSize (incMixDims s.1 s.2) t L] ++ incUsPars (incMixUs s.1 s.2)

/-! ## First level -/

/-- **IP-P.** A plan for every finite menu (given the Zhou realization). -/
def IpPlanExists : Prop :=
  ∀ S : List (List IncFactor × ℕ), (∀ s ∈ S, ∀ f ∈ s.1, f.OK) →
    ∀ ε : ℝ, 0 < ε → ∃ pl : IpPlan, pl.Valid ∧ (∀ s ∈ S, IpCovers pl s ε) ∧ pl.conv.Fine ε

/-- **IP-N.** Every valid plan has a native solver in time `ipTime pl K`. -/
def IpNativeExists : Prop :=
  ∀ pl : IpPlan, pl.Valid → ∃ (K : ℕ) (P : Program) (entry : ℕ) (need : List ℕ → Need),
    SolvesN incProdTask P entry (ipTime pl K) need ∧ PolyNeedN need

/-- **IP-T.** The explicit time is within the rate (slack `2ε`). -/
def IpTimeRate : Prop :=
  ∀ (pl : IpPlan) (K : ℕ) (s : List IncFactor × ℕ) (ε : ℝ) (κ : ℕ), 0 < ε → pl.Valid →
    (∀ f ∈ s.1, f.OK) → IpCovers pl s ε → pl.conv.Fine ε →
    ∃ C : ℝ, ∀ t L Bd : ℕ, Bd ≤ 2 ^ (s.2 * t * κ) →
      (ipTime pl K (ipParsOf s t L Bd) : ℝ) ≤
        C * (2 : ℝ) ^ (((s.2 * t : ℕ) : ℝ) * (incMixPrice s.1 + 2 * ε)) * ((L : ℝ) + 1) ^ (1 + 2 * ε)

/-- **Composition.** -/
theorem modIncProd_rate_of_parts (hplan : IpPlanExists) (hnat : IpNativeExists)
    (hrate : IpTimeRate) :
    ∀ S : List (List IncFactor × ℕ), (∀ s ∈ S, ∀ f ∈ s.1, f.OK) → IncProdRate S := by
  intro S hS ε hε
  obtain ⟨pl, hv, hcov, hfine⟩ := hplan S hS (ε / 2) (by positivity)
  obtain ⟨K, P, entry, need, hsol, hneed⟩ := hnat pl hv
  refine ⟨P, entry, ipTime pl K, need, hsol, hneed, fun s hs κ => ?_⟩
  obtain ⟨C, hC⟩ := hrate pl K s (ε / 2) κ (by positivity) hv (hS s hs) (hcov s hs) hfine
  refine ⟨C, fun t L Bd hBd => ?_⟩
  have h := hC t L Bd hBd
  rw [show 2 * (ε / 2) = ε by ring] at h
  exact h

/-! ## Second level: math leaves of IP-P -/

/-- The `U` table of a flat list, as a function on the typed `U` leg. -/
def ipPhiQ (d : ShareDims) (Φ : List ℤ) : d.LegU → ℚ :=
  fun u => (Φ.getD ((u.1.1 * d.ABU + u.2.1.1) * d.CU + u.2.2.1) 0 : ℚ)

set_option linter.unusedVariables false in
/-- **IP1-D.** Dense factor: fixed-power rank `≤ 2^{n M (k·matrixCurve + ε)}` (selector menus,
`ppAction_exists`, restriction to the floors; any `Φ` on the trivial `U` leg). -/
def ipDense_rank.stmt (l w c : ℚ) (hl : 0 < l) (hw : 0 < w) (hc : 0 < c) (k M : ℕ)
    (Φ : (incDimsPow ((IncFactor.dense l w c k).dims1 M) k).LegU → ℚ) (ε : ℝ) (hε : 0 < ε) (_ :
    ∃ n r : ℕ, 0 < n ∧
      FiniteTensorRankLE
        (finiteTensorPower (shareTensor (incDimsPow ((IncFactor.dense l w c k).dims1 M) k) Φ) n) r ∧
      (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (M : ℝ) * ((k : ℝ) * matrixCurve l w c + ε))) :
    Prop := True

set_option linter.unusedVariables false in
/-- **IP2-M.** Mixed block: for an admissible (split-product) `Φ`, a fixed power has rank
`≤ 2^{n M (Σ kᵢ priceᵢ + ε)}` (IP1-S/IP1-D per factor, common power, Kronecker product,
reindexing along the mixed radix). -/
def ipMix_rank.stmt
    (hZhou : ∀ f : FiniteTensorClass ℂ →+* ℝ, Monotone f → Nonempty (ZhouPlacement f))
    (fs : List IncFactor) (hfs : ∀ f ∈ fs, f.OK) (M : ℕ) (Φ : List ℤ)
    (hΦ : ipAdm (incMixUs fs M) (incMixDims fs M) Φ) (ε : ℝ) (hε : 0 < ε) (_ :
    ∃ n r : ℕ, 0 < n ∧
      FiniteTensorRankLE
        (finiteTensorPower (shareTensor (incMixDims fs M) (ipPhiQ (incMixDims fs M) Φ)) n) r ∧
      (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (M : ℝ) * (incMixPrice fs + ε))) :
    Prop := True

set_option linter.unusedVariables false in
/-- **IP2-F.** A rational rank bound of the `n`-th power gives a scaled integer flat formula
(cleared denominators; flat indices in the task's block layout). -/
def ipEnt_of_rank.stmt (d : ShareDims) (Φ : List ℤ) (n r : ℕ) (hn : 0 < n)
    (h : FiniteTensorRankLE (finiteTensorPower (shareTensor d (ipPhiQ d Φ)) n) r) (_ :
    ∃ F : PpFormula, (⟨d, Φ, n, F⟩ : IpEnt).Ok ∧ F.U.R ≤ max r 1) :
    Prop := True

set_option linter.unusedVariables false in
/-- **IP2-D.** The leg sizes of a mixed block are within its price. -/
def ipMixDims_le.stmt (fs : List IncFactor) (hfs : ∀ f ∈ fs, f.OK) (M : ℕ) (_ :
    (ipXs (incMixDims fs M) : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) * incMixPrice fs) ∧
      (ipYs (incMixDims fs M) : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) * incMixPrice fs) ∧
      (ipZs (incMixDims fs M) : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) * incMixPrice fs)) :
    Prop := True

set_option linter.unusedVariables false in
def ipPlan_exists.stmt
    (hZhou : ∀ f : FiniteTensorClass ℂ →+* ℝ, Monotone f → Nonempty (ZhouPlacement f)) (_ :
    IpPlanExists) :
    Prop := True

set_option linter.unusedVariables false in
def ipNative_exists.stmt (_ : IpNativeExists) :
    Prop := True

set_option linter.unusedVariables false in
def ipTime_rate.stmt (_ : IpTimeRate) :
    Prop := True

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
# IP2-D `ipMixDims_le`: the leg sizes of a mixed block are within its price

Per factor copy, `|A|, |B|, |C| ≤ 2^{M·price₁}` (sparse: `Valid`; dense: `pair_le_matrixCurve`).
The legs are multiplicative under `incDimsMul` / `incDimsPow`, so the bound passes to the mixed
block by induction on the factor list.
-/

namespace APSPResearch
namespace Modular

/-- Price of one copy of a factor. -/
noncomputable def ipPrice1 : IncFactor → ℝ
  | .sparse a _ => (a.price : ℝ)
  | .dense l w c _ => matrixCurve l w c

theorem ipFactor_price (f : IncFactor) : f.price = (f.mult : ℝ) * ipPrice1 f := by
  cases f <;> rfl

theorem ipTwoFloor_le (M : ℕ) (x : ℚ) (hx : 0 ≤ x) :
    (((2 ^ ⌊(M : ℚ) * x⌋₊ : ℕ) : ℝ)) ≤ (2 : ℝ) ^ ((M : ℝ) * x) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h1 : ((⌊(M : ℚ) * x⌋₊ : ℚ)) ≤ (M : ℚ) * x := Nat.floor_le (by positivity)
  exact_mod_cast h1

theorem ipTwoM (M : ℕ) : (((2 ^ M : ℕ) : ℕ) : ℝ) = (2 : ℝ) ^ ((M : ℝ) * (1 : ℚ)) := by
  push_cast; rw [mul_one, Real.rpow_natCast]

/-- Generic: a multiplicative leg size bounded per copy is bounded on the mixed block. -/
theorem ipLeg_mix (L : ShareDims → ℕ)
    (hmul : ∀ d e, L (incDimsMul d e) = L d * L e) (hpow : ∀ d k, L (incDimsPow d k) = L d ^ k)
    (hone : L ⟨1, 1, 1, 1, 1, 1⟩ = 1) (M : ℕ)
    (h1 : ∀ f : IncFactor, f.OK → (L (f.dims1 M) : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) * ipPrice1 f)) :
    ∀ fs : List IncFactor, (∀ f ∈ fs, f.OK) →
      (L (incMixDims fs M) : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) * incMixPrice fs)
  | [], _ => by simp [incMixDims, incMixPrice, hone]
  | f :: fs, hfs => by
    have ih := ipLeg_mix L hmul hpow hone M h1 fs fun g hg => hfs g (List.mem_cons_of_mem _ hg)
    have hf := h1 f (hfs f List.mem_cons_self)
    have e1 : incMixDims (f :: fs) M = incDimsMul (incDimsPow (f.dims1 M) f.mult) (incMixDims fs M) :=
      rfl
    have e2 : incMixPrice (f :: fs) = f.price + incMixPrice fs := by
      simp [incMixPrice]
    rw [e1, e2, hmul, hpow, Nat.cast_mul, Nat.cast_pow, mul_add, Real.rpow_add (by norm_num),
      ipFactor_price]
    apply mul_le_mul _ ih (by positivity) (by positivity)
    calc ((L (f.dims1 M) : ℕ) : ℝ) ^ f.mult ≤ ((2 : ℝ) ^ ((M : ℝ) * ipPrice1 f)) ^ f.mult :=
          pow_le_pow_left₀ (by positivity) hf _
      _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1; ring

/-- Per-copy bounds for the three legs. -/
theorem ipFactor_legs (f : IncFactor) (hf : f.OK) (M : ℕ) :
    (ipXs (f.dims1 M) : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) * ipPrice1 f) ∧
      (ipYs (f.dims1 M) : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) * ipPrice1 f) ∧
      (ipZs (f.dims1 M) : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) * ipPrice1 f) := by
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  cases f with
  | sparse a k =>
    obtain ⟨⟨hd0, hdrm, hrl, hmw, hwl, hp⟩, -⟩ := hf
    have hdr : a.d < a.r := lt_of_lt_of_le hdrm (min_le_left _ _)
    have hdm : a.d < a.m := lt_of_lt_of_le hdrm (min_le_right _ _)
    have hw1 : a.w ≤ 1 := hwl.trans (min_le_right _ _)
    have hlw : a.l + a.w ≤ a.price := (le_max_left _ _).trans hp
    have hl1 : a.l + 1 ≤ a.price := ((le_max_left _ _).trans (le_max_right _ _)).trans hp
    have hw1p : a.w + 1 ≤ a.price := ((le_max_right _ _).trans (le_max_right _ _)).trans hp
    have hlw' : (a.l : ℝ) + a.w ≤ a.price := by exact_mod_cast hlw
    have hl1' : (a.l : ℝ) + 1 ≤ a.price := by exact_mod_cast hl1
    have hw1' : (a.w : ℝ) + 1 ≤ a.price := by exact_mod_cast hw1p
    have hd' : (0 : ℝ) < a.d := by exact_mod_cast hd0
    have gBC := ipTwoM M
    have gAB := ipTwoFloor_le M (a.w - a.m) (by linarith)
    have gAC := ipTwoFloor_le M (a.l - a.r) (by linarith)
    have gACU := ipTwoFloor_le M (a.r - a.d) (by linarith)
    have gABU := ipTwoFloor_le M a.m (by linarith)
    have gCU := ipTwoFloor_le M a.d (by linarith)
    simp only [IncFactor.dims1, ShareDims.ofAxes, ipXs, ipYs, ipZs, ipPrice1, Nat.cast_mul]
    refine ⟨?_, ?_, ?_⟩
    · calc _ ≤ (2 : ℝ) ^ ((M : ℝ) * ((a.w - a.m : ℚ) : ℝ)) * 2 ^ ((M : ℝ) * ((a.l - a.r : ℚ) : ℝ)) *
            2 ^ ((M : ℝ) * ((a.r - a.d : ℚ) : ℝ)) * 2 ^ ((M : ℝ) * (a.m : ℝ)) := by gcongr
        _ ≤ _ := by
          simp only [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast
          nlinarith
    · calc _ ≤ (2 : ℝ) ^ ((M : ℝ) * ((1 : ℚ) : ℝ)) * 2 ^ ((M : ℝ) * ((a.w - a.m : ℚ) : ℝ)) *
            2 ^ ((M : ℝ) * (a.m : ℝ)) := by rw [← gBC]; gcongr
        _ ≤ _ := by
          simp only [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast
          nlinarith
    · calc _ ≤ (2 : ℝ) ^ ((M : ℝ) * ((1 : ℚ) : ℝ)) * 2 ^ ((M : ℝ) * ((a.l - a.r : ℚ) : ℝ)) *
            2 ^ ((M : ℝ) * ((a.r - a.d : ℚ) : ℝ)) * 2 ^ ((M : ℝ) * (a.d : ℝ)) := by rw [← gBC]; gcongr
        _ ≤ _ := by
          simp only [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast
          nlinarith
  | dense l w c k =>
    obtain ⟨hl, hw, hc⟩ := hf
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    have hw' : (0 : ℝ) < w := by exact_mod_cast hw
    have hc' : (0 : ℝ) < c := by exact_mod_cast hc
    obtain ⟨p1, p2, p3⟩ := pair_le_matrixCurve (l : ℝ) w c hl' hw' hc'
    have gc := ipTwoFloor_le M c hc.le
    have gw := ipTwoFloor_le M w hw.le
    have gl := ipTwoFloor_le M l hl.le
    simp only [IncFactor.dims1, ipXs, ipYs, ipZs, ipPrice1, Nat.cast_mul, mul_one]
    refine ⟨?_, ?_, ?_⟩
    · calc _ ≤ (2 : ℝ) ^ ((M : ℝ) * (w : ℝ)) * 2 ^ ((M : ℝ) * (l : ℝ)) := by gcongr
        _ ≤ _ := by
          rw [← Real.rpow_add (by norm_num)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          nlinarith
    · calc _ ≤ (2 : ℝ) ^ ((M : ℝ) * (c : ℝ)) * 2 ^ ((M : ℝ) * (w : ℝ)) := by gcongr
        _ ≤ _ := by
          rw [← Real.rpow_add (by norm_num)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          nlinarith
    · calc _ ≤ (2 : ℝ) ^ ((M : ℝ) * (c : ℝ)) * 2 ^ ((M : ℝ) * (l : ℝ)) := by gcongr
        _ ≤ _ := by
          rw [← Real.rpow_add (by norm_num)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          nlinarith

theorem ipMixDims_le_done : stub_pi% @ipMixDims_le.stmt := by
  intro fs hfs M
  refine ⟨ipLeg_mix ipXs (fun d e => by simp only [ipXs, incDimsMul]; ring)
      (fun d k => by simp only [ipXs, incDimsPow]; ring) rfl M
      (fun f hf => (ipFactor_legs f hf M).1) fs hfs,
    ipLeg_mix ipYs (fun d e => by simp only [ipYs, incDimsMul]; ring)
      (fun d k => by simp only [ipYs, incDimsPow]; ring) rfl M
      (fun f hf => (ipFactor_legs f hf M).2.1) fs hfs,
    ipLeg_mix ipZs (fun d e => by simp only [ipZs, incDimsMul]; ring)
      (fun d k => by simp only [ipZs, incDimsPow]; ring) rfl M
      (fun f hf => (ipFactor_legs f hf M).2.2) fs hfs⟩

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
# PP-M2: scaled level formulas evaluate the Kronecker target (`ppEvalOut_bilinear`)

Induction on the level list: the first level is split off with `ppApply_cons`, the inner
evaluator is linear in its two inputs, and the level identity collapses the first rank digit.
-/

namespace APSPResearch
namespace Modular

theorem ppApply_cons (A : PpMat) (As : List PpMat) (g : ℕ → ℤ) (t : ℕ) :
    ppApply (A :: As) g t = ∑ x₁ ∈ Finset.range A.X,
      A.get (t / ppRs As) x₁ * ppApply As (fun x₂ => g (x₁ * ppXs As + x₂)) (t % ppRs As) := by
  unfold ppApply
  rw [ppXs_cons, ppSum_range_mul]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ hx₂ => ?_
  have h2 : x₂ < ppXs As := Finset.mem_range.1 hx₂
  simp only [ppKron]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h2, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]
  ring_nf

theorem ppApply_congr (As : List PpMat) {g g' : ℕ → ℤ} (h : ∀ x < ppXs As, g x = g' x) (r : ℕ) :
    ppApply As g r = ppApply As g' r :=
  Finset.sum_congr rfl fun x hx => by rw [h x (Finset.mem_range.1 hx)]

theorem ppApply_sum {ι : Type} (As : List PpMat) (s : Finset ι) (F : ι → ℕ → ℤ) (r : ℕ) :
    ppApply As (fun t => ∑ i ∈ s, F i t) r = ∑ i ∈ s, ppApply As (F i) r := by
  unfold ppApply
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem ppApply_smul (As : List PpMat) (c : ℤ) (F : ℕ → ℤ) (r : ℕ) :
    ppApply As (fun t => c * F t) r = c * ppApply As F r := by
  unfold ppApply
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem ppFormula_dims (Fs : List PpFormula) (hF : ∀ f ∈ Fs, f.Ok) :
    ppRs (Fs.map PpFormula.U) = ppXs (Fs.map PpFormula.W) ∧
      ppRs (Fs.map PpFormula.V) = ppXs (Fs.map PpFormula.W) := by
  induction Fs with
  | nil => simp
  | cons f Fs ih =>
    obtain ⟨h1, h2⟩ := ih fun g hg => hF g (List.mem_cons_of_mem _ hg)
    obtain ⟨hv, hw, _⟩ := hF f List.mem_cons_self
    simp only [List.map_cons, ppRs_cons, ppXs_cons, h1, h2, hv, hw]
    all_goals first | exact ⟨trivial, trivial⟩ | exact ⟨rfl, rfl⟩ | trivial

theorem ppEvalOut_bilinear_done : stub_pi% @ppEvalOut_bilinear.stmt := by
  intro Fs
  induction Fs with
  | nil =>
    intro _ a b z hz
    simp only [List.map_nil, ppRs_nil, Nat.lt_one_iff] at hz
    subst hz
    simp [ppEvalOut, ppApply, ppKron, ppT3]
  | cons f Fs ih =>
    intro hF a b z hz
    have hFs : ∀ g ∈ Fs, g.Ok := fun g hg => hF g (List.mem_cons_of_mem _ hg)
    obtain ⟨hv, hw, hid⟩ := hF f List.mem_cons_self
    obtain ⟨hU, hV⟩ := ppFormula_dims Fs hFs
    set Us := Fs.map PpFormula.U
    set Vs := Fs.map PpFormula.V
    set Ws := Fs.map PpFormula.W
    set T' := ppXs Ws
    set Z' := ppRs Ws
    set X' := ppXs Us
    set Y' := ppXs Vs
    have hZ' : 0 < Z' := by
      rcases Nat.eq_zero_or_pos Z' with h0 | h0
      · simp only [List.map_cons, ppRs_cons] at hz
        rw [show ppRs Ws = Z' from rfl, h0, mul_zero] at hz; omega
      · exact h0
    have hz1 : z / Z' < f.W.R := by
      simp only [List.map_cons, ppRs_cons] at hz
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    -- split the first level of the output transform
    simp only [ppEvalOut, List.map_cons]
    rw [ppApply_cons]
    -- rewrite the inner product at `t₁·T' + t₂`
    have hinner : ∀ t₁ < f.W.X,
        ppApply Ws (fun t₂ => ppApply (f.U :: Us) a (t₁ * T' + t₂) *
            ppApply (f.V :: Vs) b (t₁ * T' + t₂)) (z % Z') =
          ∑ x₁ ∈ Finset.range f.U.X, ∑ y₁ ∈ Finset.range f.V.X,
            f.U.get t₁ x₁ * f.V.get t₁ y₁ *
              ppEvalOut Us Vs Ws (fun x₂ => a (x₁ * X' + x₂)) (fun y₂ => b (y₁ * Y' + y₂))
                (z % Z') := by
      intro t₁ _
      rw [ppApply_congr Ws (g' := fun t₂ => ∑ x₁ ∈ Finset.range f.U.X, ∑ y₁ ∈ Finset.range f.V.X,
          f.U.get t₁ x₁ * f.V.get t₁ y₁ *
            (ppApply Us (fun x₂ => a (x₁ * X' + x₂)) t₂ *
              ppApply Vs (fun y₂ => b (y₁ * Y' + y₂)) t₂))]
      · rw [ppApply_sum]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [ppApply_sum]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [ppApply_smul]
        rfl
      · intro t₂ ht₂
        rw [ppApply_cons, ppApply_cons, hU, hV]
        have e1 : (t₁ * T' + t₂) / T' = t₁ := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht₂, zero_add]
        have e2 : (t₁ * T' + t₂) % T' = t₂ := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht₂]
        rw [e1, e2, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun y₁ _ => ?_
        ring
    rw [Finset.sum_congr rfl fun t₁ ht₁ => by rw [hinner t₁ (Finset.mem_range.1 ht₁)]]
    -- collapse the first rank digit with the level identity
    conv_lhs =>
      arg 2; ext t₁; rw [Finset.mul_sum]; arg 2; ext x₁; rw [Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => arg 2; ext x₁; rw [Finset.sum_comm]
    have hlev : ∀ x₁ ∈ Finset.range f.U.X, ∀ y₁ ∈ Finset.range f.V.X,
        ∑ t₁ ∈ Finset.range f.W.X, f.W.get (z / Z') t₁ * (f.U.get t₁ x₁ * f.V.get t₁ y₁ *
            ppEvalOut Us Vs Ws (fun x₂ => a (x₁ * X' + x₂)) (fun y₂ => b (y₁ * Y' + y₂)) (z % Z')) =
          f.s * f.T x₁ y₁ (z / Z') *
            ((Fs.map PpFormula.s).prod * ∑ x₂ ∈ Finset.range X', ∑ y₂ ∈ Finset.range Y',
              ppT3 Fs x₂ y₂ (z % Z') * a (x₁ * X' + x₂) * b (y₁ * Y' + y₂)) := by
      intro x₁ hx₁ y₁ hy₁
      rw [← ih hFs _ _ (z % Z') (Nat.mod_lt _ hZ'), hw,
        ← hid x₁ (Finset.mem_range.1 hx₁) y₁ (Finset.mem_range.1 hy₁) (z / Z') hz1,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_congr rfl fun x₁ hx₁ => Finset.sum_congr rfl fun y₁ hy₁ => hlev x₁ hx₁ y₁ hy₁]
    -- the right side
    simp only [List.map_cons, List.prod_cons, ppXs_cons]
    rw [ppSum_range_mul]
    simp_rw [ppSum_range_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ hx₁ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₁ hy₁ => Finset.sum_congr rfl fun x₂ hx₂ =>
      Finset.sum_congr rfl fun y₂ hy₂ => ?_
    have hx₂' : x₂ < X' := Finset.mem_range.1 hx₂
    have hy₂' : y₂ < Y' := Finset.mem_range.1 hy₂
    have d1 : (x₁ * X' + x₂) / X' = x₁ := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hx₂', zero_add]
    have m1 : (x₁ * X' + x₂) % X' = x₂ := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx₂']
    have d2 : (y₁ * Y' + y₂) / Y' = y₁ := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hy₂', zero_add]
    have m2 : (y₁ * Y' + y₂) % Y' = y₂ := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy₂']
    have hX : ppXs (Fs.map PpFormula.U) = X' := rfl
    have hY : ppXs (Fs.map PpFormula.V) = Y' := rfl
    have hZ : ppRs (Fs.map PpFormula.W) = Z' := rfl
    simp only [ppT3, hX, hY, hZ, d1, m1, d2, m2,
      if_pos (And.intro (Finset.mem_range.1 hx₁) (And.intro (Finset.mem_range.1 hy₁) hz1))]
    ring

end Modular
end APSPResearch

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
# PP-M4: correctness of the polynomial-product layout (`ppPoly_correct`)

The level list is `Fs = sel^n ++ toom^m` (`ppSelF`, `ppToomF`), so `ppEvalOut_bilinear` reduces
the evaluator to the target tensor `ppT3 Fs`.  `ppT3` of a concatenation is a product
(`ppT3_append`), and `ppT3` of a replicated level is a digit-wise product (`ppT3_rep`).  The
scattered inputs are expanded with `ppScatter_sum`; the selector part is the Kronecker delta of the
interleaved digits (`ppPair_digit`), the Toom part summed over the collapse is `[e₁+e₂ = e]`.
-/

namespace APSPResearch
namespace Modular

open Finset

/-! ## Matrices and digits -/

theorem ppMatOf_get (R X : ℕ) (f : ℕ → ℕ → ℤ) (r x : ℕ) :
    (ppMatOf R X f).get r x = if r < R ∧ x < X then f r x else 0 := by
  unfold PpMat.get ppMatOf
  dsimp only
  split_ifs with h
  · have hlt : r * X + x < R * X := by nlinarith [h.1, h.2]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
    simp only [Option.map_some, Option.getD_some]
    have hX : 0 < X := by omega
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hX, Nat.div_eq_of_lt h.2, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h.2]
  · rfl

theorem ppDig_sum_lt {M n : ℕ} (c : ℕ → ℕ) (hc : ∀ l < n, c l < M) :
    ∑ l ∈ range n, c l * M ^ l < M ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have h1 := ih fun l hl => hc l (by omega)
    have h2 : c n + 1 ≤ M := hc n (by omega)
    have h3 := Nat.mul_le_mul_right (M ^ n) h2
    nlinarith

theorem ppDig_sum_digit {M n : ℕ} (c : ℕ → ℕ) (hc : ∀ l < n, c l < M) (t : ℕ) (ht : t < n) :
    (∑ l ∈ range n, c l * M ^ l) / M ^ t % M = c t := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) (hc 0 (by omega))
    rw [sum_range_succ]
    have hs := ppDig_sum_lt c (fun l hl => hc l (by omega)) (n := n)
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht' | rfl
    · have e : c n * M ^ n = (c n * M ^ (n - t - 1)) * M * M ^ t := by
        have : M ^ n = M ^ (n - t - 1) * M * M ^ t := by
          rw [← pow_succ, ← pow_add]; congr 1; omega
        rw [this]; ring
      rw [e, Nat.add_mul_div_right _ _ (pow_pos hM _), Nat.add_mul_mod_self_right]
      exact ih (fun l hl => hc l (by omega)) ht'
    · rw [Nat.add_mul_div_right _ _ (pow_pos hM _), Nat.div_eq_of_lt hs,
        zero_add, Nat.mod_eq_of_lt (hc _ (by omega))]

theorem ppDig_recon (M x n : ℕ) : ∑ l ∈ range n, x / M ^ l % M * M ^ l = x % M ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [sum_range_succ, ih, Nat.mod_pow_succ]; ring

theorem ppDig_eq_iff {M n x y : ℕ} (hx : x < M ^ n) (hy : y < M ^ n) :
    (∀ l < n, x / M ^ l % M = y / M ^ l % M) ↔ x = y := by
  constructor
  · intro h
    rw [← Nat.mod_eq_of_lt hx, ← Nat.mod_eq_of_lt hy, ← ppDig_recon, ← ppDig_recon]
    exact sum_congr rfl fun l hl => by rw [h l (mem_range.1 hl)]
  · rintro rfl _ _; rfl

theorem ppDigit_lt {M x l : ℕ} (hM : 1 ≤ M) : x / M ^ l % M < M := Nat.mod_lt _ (by omega)

theorem ppPairDiv {a b Q : ℕ} (hb : b < Q) : (a * Q + b) / Q = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, zero_add]

theorem ppPairMod {a b Q : ℕ} (hb : b < Q) : (a * Q + b) % Q = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

/-- The interleaved index of a pair: digit `l` is `u_l · Q + v_l` in base `P·Q`. -/
theorem ppPair_sum (P Q n u v : ℕ) :
    ppSpread P (P * Q) Q n u + ppSpread Q (P * Q) 1 n v =
      ∑ l ∈ range n, (u / P ^ l % P * Q + v / Q ^ l % Q) * (P * Q) ^ l := by
  unfold ppSpread
  rw [← sum_add_distrib]
  exact sum_congr rfl fun l _ => by ring

theorem ppPair_lt {P Q n : ℕ} (hP : 1 ≤ P) (hQ : 1 ≤ Q) (u v : ℕ) :
    ppSpread P (P * Q) Q n u + ppSpread Q (P * Q) 1 n v < (P * Q) ^ n := by
  rw [ppPair_sum]
  refine ppDig_sum_lt _ fun l _ => ?_
  have h1 : u / P ^ l % P < P := ppDigit_lt hP
  have h2 : v / Q ^ l % Q < Q := ppDigit_lt hQ
  nlinarith

theorem ppPair_digit {P Q n : ℕ} (hP : 1 ≤ P) (hQ : 1 ≤ Q) (u v l : ℕ) (hl : l < n) :
    (ppSpread P (P * Q) Q n u + ppSpread Q (P * Q) 1 n v) / (P * Q) ^ l % (P * Q) =
      u / P ^ l % P * Q + v / Q ^ l % Q := by
  rw [ppPair_sum]
  refine ppDig_sum_digit (fun l => u / P ^ l % P * Q + v / Q ^ l % Q) (fun l _ => ?_) l hl
  have h1 : u / P ^ l % P < P := ppDigit_lt hP
  have h2 : v / Q ^ l % Q < Q := ppDigit_lt hQ
  nlinarith

/-! ## The target tensor of concatenated and replicated level lists -/

/-- Sizes of the target tensor. -/
abbrev ppTX (Fs : List PpFormula) : ℕ := ppXs (Fs.map PpFormula.U)
abbrev ppTY (Fs : List PpFormula) : ℕ := ppXs (Fs.map PpFormula.V)
abbrev ppTZ (Fs : List PpFormula) : ℕ := ppRs (Fs.map PpFormula.W)

def PpFPos (Fs : List PpFormula) : Prop := ∀ f ∈ Fs, 1 ≤ f.U.X ∧ 1 ≤ f.V.X ∧ 1 ≤ f.W.R

theorem ppTX_pos {Fs : List PpFormula} (h : PpFPos Fs) : 0 < ppTX Fs :=
  List.prod_pos fun a ha => by
    simp only [List.map_map, List.mem_map, Function.comp] at ha
    obtain ⟨f, hf, rfl⟩ := ha
    exact (h f hf).1

theorem ppTY_pos {Fs : List PpFormula} (h : PpFPos Fs) : 0 < ppTY Fs :=
  List.prod_pos fun a ha => by
    simp only [List.map_map, List.mem_map, Function.comp] at ha
    obtain ⟨f, hf, rfl⟩ := ha
    exact (h f hf).2.1

theorem ppTZ_pos {Fs : List PpFormula} (h : PpFPos Fs) : 0 < ppTZ Fs :=
  List.prod_pos fun a ha => by
    simp only [List.map_map, List.mem_map, Function.comp] at ha
    obtain ⟨f, hf, rfl⟩ := ha
    exact (h f hf).2.2

theorem ppT3_cons (f : PpFormula) (Fs : List PpFormula) (x y z : ℕ) :
    ppT3 (f :: Fs) x y z =
      (if x / ppTX Fs < f.U.X ∧ y / ppTY Fs < f.V.X ∧ z / ppTZ Fs < f.W.R then
        f.T (x / ppTX Fs) (y / ppTY Fs) (z / ppTZ Fs) else 0) *
        ppT3 Fs (x % ppTX Fs) (y % ppTY Fs) (z % ppTZ Fs) := rfl

theorem ppTX_cons (f : PpFormula) (Fs : List PpFormula) : ppTX (f :: Fs) = f.U.X * ppTX Fs := rfl
theorem ppTY_cons (f : PpFormula) (Fs : List PpFormula) : ppTY (f :: Fs) = f.V.X * ppTY Fs := rfl
theorem ppTZ_cons (f : PpFormula) (Fs : List PpFormula) : ppTZ (f :: Fs) = f.W.R * ppTZ Fs := rfl

theorem ppT3_support {Fs : List PpFormula} (h : PpFPos Fs) (x y z : ℕ)
    (hn : ¬ (x < ppTX Fs ∧ y < ppTY Fs ∧ z < ppTZ Fs)) : ppT3 Fs x y z = 0 := by
  induction Fs generalizing x y z with
  | nil =>
    simp only [ppTX, ppTY, ppTZ, List.map_nil, ppXs_nil, ppRs_nil, Nat.lt_one_iff] at hn
    simp [ppT3, hn]
  | cons f Fs ih =>
    have h' : PpFPos Fs := fun g hg => h g (List.mem_cons_of_mem _ hg)
    have hX := ppTX_pos h'
    have hY := ppTY_pos h'
    have hZ := ppTZ_pos h'
    rw [ppT3_cons]
    by_cases h1 : x / ppTX Fs < f.U.X ∧ y / ppTY Fs < f.V.X ∧ z / ppTZ Fs < f.W.R
    · exfalso; apply hn
      rw [ppTX_cons, ppTY_cons, ppTZ_cons]
      have := Nat.div_add_mod x (ppTX Fs)
      have := Nat.div_add_mod y (ppTY Fs)
      have := Nat.div_add_mod z (ppTZ Fs)
      have := Nat.mod_lt x hX
      have := Nat.mod_lt y hY
      have := Nat.mod_lt z hZ
      refine ⟨?_, ?_, ?_⟩ <;> nlinarith [h1.1, h1.2.1, h1.2.2]
    · rw [if_neg h1, zero_mul]

theorem ppT3_append (F₁ F₂ : List PpFormula) (h : PpFPos F₂) (x y z : ℕ) :
    ppT3 (F₁ ++ F₂) x y z =
      ppT3 F₁ (x / ppTX F₂) (y / ppTY F₂) (z / ppTZ F₂) *
        ppT3 F₂ (x % ppTX F₂) (y % ppTY F₂) (z % ppTZ F₂) := by
  induction F₁ generalizing x y z with
  | nil =>
    simp only [List.nil_append]
    by_cases hin : x < ppTX F₂ ∧ y < ppTY F₂ ∧ z < ppTZ F₂
    · rw [Nat.div_eq_of_lt hin.1, Nat.div_eq_of_lt hin.2.1, Nat.div_eq_of_lt hin.2.2,
        Nat.mod_eq_of_lt hin.1, Nat.mod_eq_of_lt hin.2.1, Nat.mod_eq_of_lt hin.2.2]
      simp [ppT3]
    · rw [ppT3_support h x y z hin]
      by_cases h' : x / ppTX F₂ = 0 ∧ y / ppTY F₂ = 0 ∧ z / ppTZ F₂ = 0
      · exfalso; apply hin
        exact ⟨(Nat.div_eq_zero_iff_lt (ppTX_pos h)).1 h'.1,
          (Nat.div_eq_zero_iff_lt (ppTY_pos h)).1 h'.2.1,
          (Nat.div_eq_zero_iff_lt (ppTZ_pos h)).1 h'.2.2⟩
      · simp only [ppT3, if_neg h', zero_mul]
  | cons f F₁ ih =>
    rw [List.cons_append, ppT3_cons, ppT3_cons, ih]
    have eX : ppTX (F₁ ++ F₂) = ppTX F₁ * ppTX F₂ := by simp [ppTX, ppXs_append]
    have eY : ppTY (F₁ ++ F₂) = ppTY F₁ * ppTY F₂ := by simp [ppTY, ppXs_append]
    have eZ : ppTZ (F₁ ++ F₂) = ppTZ F₁ * ppTZ F₂ := by simp [ppTZ, ppRs_append]
    rw [eX, eY, eZ]
    have h1 : ∀ a b c : ℕ, a / c / b = a / (b * c) := fun a b c => by
      rw [Nat.div_div_eq_div_mul, mul_comm]
    rw [h1 x, h1 y, h1 z, Nat.mod_mul_left_div_self, Nat.mod_mul_left_div_self,
      Nat.mod_mul_left_div_self, Nat.mod_mul_left_mod, Nat.mod_mul_left_mod, Nat.mod_mul_left_mod]
    ring

theorem ppTX_rep (f : PpFormula) (n : ℕ) : ppTX (List.replicate n f) = f.U.X ^ n := by
  simp [ppTX, ppXs, List.map_replicate, List.prod_replicate]
theorem ppTY_rep (f : PpFormula) (n : ℕ) : ppTY (List.replicate n f) = f.V.X ^ n := by
  simp [ppTY, ppXs, List.map_replicate, List.prod_replicate]
theorem ppTZ_rep (f : PpFormula) (n : ℕ) : ppTZ (List.replicate n f) = f.W.R ^ n := by
  simp [ppTZ, ppRs, List.map_replicate, List.prod_replicate]

theorem ppModPowDigit {X n l x : ℕ} (hX : 1 ≤ X) (hl : l < n) :
    x % X ^ n / X ^ l % X = x / X ^ l % X := by
  rw [show X ^ n = X ^ (n - l) * X ^ l by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_left_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self X (by omega))

theorem ppT3_rep (f : PpFormula) (hU : 1 ≤ f.U.X) (hV : 1 ≤ f.V.X) (hW : 1 ≤ f.W.R)
    (n x y z : ℕ) :
    ppT3 (List.replicate n f) x y z =
      if x < f.U.X ^ n ∧ y < f.V.X ^ n ∧ z < f.W.R ^ n then
        ∏ l ∈ range n, f.T (x / f.U.X ^ l % f.U.X) (y / f.V.X ^ l % f.V.X) (z / f.W.R ^ l % f.W.R)
      else 0 := by
  induction n generalizing x y z with
  | zero => simp [ppT3]
  | succ n ih =>
    have hin' : x % f.U.X ^ n < f.U.X ^ n ∧ y % f.V.X ^ n < f.V.X ^ n ∧
        z % f.W.R ^ n < f.W.R ^ n := ⟨Nat.mod_lt _ (pow_pos (show 0 < f.U.X by omega) _),
        Nat.mod_lt _ (pow_pos (show 0 < f.V.X by omega) _),
        Nat.mod_lt _ (pow_pos (show 0 < f.W.R by omega) _)⟩
    rw [List.replicate_succ, ppT3_cons, ppTX_rep, ppTY_rep, ppTZ_rep, ih, if_pos hin']
    have ex : ∀ {X x : ℕ}, 1 ≤ X → (x / X ^ n < X ↔ x < X ^ (n + 1)) := fun {X x} hX => by
      rw [Nat.div_lt_iff_lt_mul (pow_pos (show 0 < X by omega) _), pow_succ, mul_comm]
    simp only [ex hU, ex hV, ex hW]
    split_ifs with hin
    · rw [prod_range_succ, mul_comm]
      congr 1
      · exact prod_congr rfl fun l hl => by
          rw [ppModPowDigit hU (mem_range.1 hl), ppModPowDigit hV (mem_range.1 hl),
            ppModPowDigit hW (mem_range.1 hl)]
      · rw [Nat.mod_eq_of_lt ((ex hU).2 hin.1), Nat.mod_eq_of_lt ((ex hV).2 hin.2.1),
          Nat.mod_eq_of_lt ((ex hW).2 hin.2.2)]
    · rw [zero_mul]

theorem ppTX_append (F₁ F₂ : List PpFormula) : ppTX (F₁ ++ F₂) = ppTX F₁ * ppTX F₂ := by
  simp [ppTX, ppXs_append]
theorem ppTY_append (F₁ F₂ : List PpFormula) : ppTY (F₁ ++ F₂) = ppTY F₁ * ppTY F₂ := by
  simp [ppTY, ppXs_append]
theorem ppTZ_append (F₁ F₂ : List PpFormula) : ppTZ (F₁ ++ F₂) = ppTZ F₁ * ppTZ F₂ := by
  simp [ppTZ, ppRs_append]

/-! ## The two level formulas -/

/-- Selector target: `(p,q) × (q',j') × (i,j) ↦ [p = i ∧ j' = j ∧ q = q']`. -/
def ppSelT (a : SelectorArenaMenuAction) (x y z : ℕ) : ℤ :=
  if x / a.inner = z / a.cols ∧ y % a.cols = z % a.cols ∧ x % a.inner = y / a.cols then 1 else 0

def ppSelF (a : SelectorArenaMenuAction) : PpFormula :=
  ⟨ppSelU a, ppSelV a, ppSelW a, a.formula.scale, ppSelT a⟩

def ppToomF (c : PpConv) : PpFormula :=
  ⟨c.Um, c.Vm, c.Wm, c.scale, fun x y z => if x + y = z then 1 else 0⟩

theorem ppSelF_ok (a : SelectorArenaMenuAction) : (ppSelF a).Ok := by
  refine ⟨rfl, rfl, fun x hx y hy z hz => ?_⟩
  change x < a.rows * a.inner at hx
  change y < a.inner * a.cols at hy
  change z < a.rows * a.cols at hz
  have hw : 0 < a.inner := by
    rcases Nat.eq_zero_or_pos a.inner with h | h
    · simp [h] at hx
    · exact h
  have hc : 0 < a.cols := by
    rcases Nat.eq_zero_or_pos a.cols with h | h
    · simp [h] at hy
    · exact h
  have hx1 : x / a.inner < a.rows := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hx2 : x % a.inner < a.inner := Nat.mod_lt _ hw
  have hy1 : y / a.cols < a.inner := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hy2 : y % a.cols < a.cols := Nat.mod_lt _ hc
  have hz1 : z / a.cols < a.rows := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hz2 : z % a.cols < a.cols := Nat.mod_lt _ hc
  have key := a.formula.coeff ⟨z / a.cols, hz1⟩ ⟨z % a.cols, hz2⟩
    (⟨x / a.inner, hx1⟩, ⟨x % a.inner, hx2⟩) (⟨y / a.cols, hy1⟩, ⟨y % a.cols, hy2⟩)
  show ∑ t ∈ range a.rank, (ppSelF a).W.get z t * (ppSelF a).U.get t x * (ppSelF a).V.get t y =
    a.formula.scale * ppSelT a x y z
  rw [Finset.sum_range]
  rw [show (∑ t : Fin a.rank, (ppSelF a).W.get z ↑t * (ppSelF a).U.get ↑t x * (ppSelF a).V.get ↑t y)
      = ∑ t, a.formula.formula.outputWeight (⟨z / a.cols, hz1⟩, ⟨z % a.cols, hz2⟩) t *
        a.formula.formula.leftWeight t (⟨x / a.inner, hx1⟩, ⟨x % a.inner, hx2⟩) *
        a.formula.formula.rightWeight t (⟨y / a.cols, hy1⟩, ⟨y % a.cols, hy2⟩) from
    Finset.sum_congr rfl fun t _ => by
      simp [ppSelF, ppSelU, ppSelV, ppSelW, ppMatOf_get, ppOW, ppLW, ppRW, hz, hx, hy, hx1, hx2,
        hy1, hy2, hz1, hz2, t.isLt]]
  rw [key]
  simp only [ppSelF, ppSelT, Prod.mk.injEq, Fin.mk.injEq]
  split_ifs with h1 h2 h2 <;> first | simp | (exfalso; tauto)

theorem ppToomF_ok (c : PpConv) : (ppToomF c).Ok := by
  refine ⟨rfl, rfl, fun x hx y hy z hz => ?_⟩
  change x < c.b at hx
  change y < c.b at hy
  change z < 2 * c.b - 1 at hz
  have := c.coeff x hx y hy z hz
  rw [show (∑ t ∈ range (ppToomF c).U.R, (ppToomF c).W.get z t * (ppToomF c).U.get t x *
      (ppToomF c).V.get t y) = ∑ t ∈ range (2 * c.b - 1), c.W z t * c.U t x * c.V t y from
    Finset.sum_congr rfl fun t ht => by
      have ht' : t < 2 * c.b - 1 := mem_range.1 ht
      simp [ppToomF, PpConv.Um, PpConv.Vm, PpConv.Wm, ppMatOf_get, hx, hy, hz, ht']]
  rw [this]
  simp only [ppToomF]
  split_ifs <;> simp

/-! ## The selector part and the Toom part of the target -/

theorem ppSel_T3 (a : SelectorArenaMenuAction) (hr : 1 ≤ a.rows) (hw : 1 ≤ a.inner)
    (hc : 1 ≤ a.cols) (n i' k k' j' i j : ℕ) (hi' : i' < a.rows ^ n) (hi : i < a.rows ^ n)
    (hk : k < a.inner ^ n) (hk' : k' < a.inner ^ n) (hj' : j' < a.cols ^ n) (hj : j < a.cols ^ n) :
    ppT3 (List.replicate n (ppSelF a))
      (ppSpread a.rows (a.rows * a.inner) a.inner n i' + ppSpread a.inner (a.rows * a.inner) 1 n k)
      (ppSpread a.inner (a.inner * a.cols) a.cols n k' + ppSpread a.cols (a.inner * a.cols) 1 n j')
      (ppSpread a.rows (a.rows * a.cols) a.cols n i + ppSpread a.cols (a.rows * a.cols) 1 n j) =
      if i' = i ∧ k = k' ∧ j' = j then 1 else 0 := by
  have hU : (ppSelF a).U.X = a.rows * a.inner := rfl
  have hV : (ppSelF a).V.X = a.inner * a.cols := rfl
  have hW : (ppSelF a).W.R = a.rows * a.cols := rfl
  have h1 : 1 ≤ a.rows * a.inner := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h2 : 1 ≤ a.inner * a.cols := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h3 : 1 ≤ a.rows * a.cols := Nat.one_le_iff_ne_zero.2 (by positivity)
  rw [ppT3_rep _ (hU ▸ h1) (hV ▸ h2) (hW ▸ h3), hU, hV, hW,
    if_pos ⟨ppPair_lt hr hw _ _, ppPair_lt hw hc _ _, ppPair_lt hr hc _ _⟩]
  rw [prod_congr rfl fun l hl => by
    rw [ppPair_digit hr hw _ _ _ (mem_range.1 hl), ppPair_digit hw hc _ _ _ (mem_range.1 hl),
      ppPair_digit hr hc _ _ _ (mem_range.1 hl)]]
  have hd : ∀ {M u : ℕ} (l : ℕ), 1 ≤ M → u / M ^ l % M < M := fun l hM => ppDigit_lt hM
  simp only [ppSelF, ppSelT, ppPairDiv (hd _ hw), ppPairMod (hd _ hw), ppPairDiv (hd _ hc),
    ppPairMod (hd _ hc)]
  rw [prod_boole]
  congr 1
  apply propext
  rw [← ppDig_eq_iff hi' hi, ← ppDig_eq_iff hk hk', ← ppDig_eq_iff hj' hj]
  constructor
  · intro h
    exact ⟨fun l hl => (h l (mem_range.2 hl)).1, fun l hl => (h l (mem_range.2 hl)).2.2,
      fun l hl => (h l (mem_range.2 hl)).2.1⟩
  · intro ⟨ha, hb, hc⟩ l hl
    have hl := mem_range.1 hl
    exact ⟨ha l hl, hc l hl, hb l hl⟩

theorem ppToom_T3 (c : PpConv) (m e₁ e₂ e : ℕ) (he₁ : e₁ < c.b ^ m) (he₂ : e₂ < c.b ^ m) :
    ∑ g ∈ range ((2 * c.b - 1) ^ m),
      (if ppSpread (2 * c.b - 1) c.b 1 m g = e then
        ppT3 (List.replicate m (ppToomF c)) e₁ e₂ g else 0) =
      if e₁ + e₂ = e then 1 else 0 := by
  have hb := c.two_le
  have hU : (ppToomF c).U.X = c.b := rfl
  have hV : (ppToomF c).V.X = c.b := rfl
  have hW : (ppToomF c).W.R = 2 * c.b - 1 := rfl
  set M := 2 * c.b - 1 with hM
  have hM1 : 1 ≤ M := by omega
  set dg : ℕ → ℕ := fun l => e₁ / c.b ^ l % c.b + e₂ / c.b ^ l % c.b with hdg
  have hdgM : ∀ l < m, dg l < M := fun l _ => by
    have := ppDigit_lt (M := c.b) (x := e₁) (l := l) (by omega)
    have := ppDigit_lt (M := c.b) (x := e₂) (l := l) (by omega)
    simp only [hdg]; omega
  set gs := ∑ l ∈ range m, dg l * M ^ l with hgs
  have hgsM : gs < M ^ m := ppDig_sum_lt dg hdgM
  have hterm : ∀ g ∈ range (M ^ m), (if ppSpread M c.b 1 m g = e then
      ppT3 (List.replicate m (ppToomF c)) e₁ e₂ g else 0) =
      if g = gs then (if ppSpread M c.b 1 m g = e then 1 else 0) else 0 := by
    intro g hg
    have hg := mem_range.1 hg
    have hin : e₁ < c.b ^ m ∧ e₂ < c.b ^ m ∧ g < M ^ m := ⟨he₁, he₂, hg⟩
    rw [ppT3_rep _ (by rw [hU]; omega) (by rw [hV]; omega) (by rw [hW]; omega), hU, hV, hW,
      if_pos hin]
    simp only [ppToomF]
    rw [prod_boole]
    have hiff : (∀ l ∈ range m, e₁ / c.b ^ l % c.b + e₂ / c.b ^ l % c.b = g / M ^ l % M) ↔
        g = gs := by
      rw [← ppDig_eq_iff hg hgsM]
      refine ⟨fun h l hl => ?_, fun h l hl => ?_⟩
      · rw [hgs, ppDig_sum_digit dg hdgM l hl]; exact (h l (mem_range.2 hl)).symm
      · have := h l (mem_range.1 hl)
        rw [hgs, ppDig_sum_digit dg hdgM l (mem_range.1 hl)] at this
        exact this.symm
    by_cases hge : g = gs
    · rw [if_pos (hiff.2 hge), if_pos hge]
    · rw [if_neg (mt hiff.1 hge), if_neg hge]
      split_ifs <;> rfl
  rw [sum_congr rfl hterm, sum_ite_eq' (range (M ^ m)) gs, if_pos (mem_range.2 hgsM)]
  have hcol : ppSpread M c.b 1 m gs = e₁ + e₂ := by
    unfold ppSpread
    rw [sum_congr rfl fun l hl => by
      rw [hgs, ppDig_sum_digit dg hdgM l (mem_range.1 hl)]]
    simp only [hdg, mul_one, add_mul, sum_add_distrib]
    rw [ppDig_recon, ppDig_recon, Nat.mod_eq_of_lt he₁, Nat.mod_eq_of_lt he₂]
  rw [hcol]


/-! ## Expanding the scattered inputs and collapsing the deltas -/

theorem ppScatter_sum (d₁ d₂ L : ℕ) (TI TK : ℕ → ℕ) (bm : ℕ) (src : ℕ → ℤ) (X : ℕ)
    (f : ℕ → ℤ) (hX : ∀ i < d₁, ∀ k < d₂, ∀ e < L, (TI i + TK k) * bm + e < X) :
    ∑ x ∈ range X, f x * ppScatter d₁ d₂ L TI TK bm src x =
      ∑ i ∈ range d₁, ∑ k ∈ range d₂, ∑ e ∈ range L,
        f ((TI i + TK k) * bm + e) * src ((i * d₂ + k) * L + e) := by
  unfold ppScatter
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]; refine sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]; refine sum_congr rfl fun k hk => ?_
  rw [Finset.sum_comm]; refine sum_congr rfl fun e he => ?_
  simp_rw [mul_ite, mul_zero]
  rw [sum_ite_eq' (range X), if_pos (mem_range.2 (hX i (mem_range.1 hi) k (mem_range.1 hk) e
    (mem_range.1 he)))]

theorem ppCollapse (d₁ d₂ d₃ L i j e : ℕ) (hi : i < d₁) (hj : j < d₃)
    (Av Bv : ℕ → ℕ → ℕ → ℤ) :
    ∑ i' ∈ range d₁, ∑ k ∈ range d₂, ∑ e₁ ∈ range L,
      (∑ k' ∈ range d₂, ∑ j' ∈ range d₃, ∑ e₂ ∈ range L,
        (if i' = i ∧ k = k' ∧ j' = j ∧ e₁ + e₂ = e then (1 : ℤ) else 0) * Bv k' j' e₂) *
        Av i' k e₁ =
      ∑ k ∈ range d₂, ∑ e₁ ∈ range L,
        if e₁ ≤ e ∧ e - e₁ < L then Av i k e₁ * Bv k j (e - e₁) else 0 := by
  rw [sum_eq_single_of_mem i (mem_range.2 hi) fun i' _ hne => by simp [hne]]
  refine sum_congr rfl fun k hk => sum_congr rfl fun e₁ he₁ => ?_
  rw [sum_eq_single_of_mem k hk fun k' _ hne => by simp [Ne.symm hne]]
  rw [sum_eq_single_of_mem j (mem_range.2 hj) fun j' _ hne => by simp [hne]]
  simp only [true_and]
  by_cases hc : e₁ ≤ e ∧ e - e₁ < L
  · rw [if_pos hc, sum_eq_single_of_mem (e - e₁) (mem_range.2 hc.2) fun e₂ _ hne => by
      rw [if_neg (by omega), zero_mul], if_pos (by omega)]
    ring
  · rw [if_neg hc, sum_eq_zero fun e₂ he₂ => by
      rw [if_neg (by have := mem_range.1 he₂; omega), zero_mul], zero_mul]


theorem ppAssemble (S0 : ℤ) (Fm X Y : ℕ) (col : ℕ → ℕ) (e : ℕ) (T : ℕ → ℕ → ℕ → ℤ)
    (A' B' : ℕ → ℤ) :
    ∑ g ∈ range Fm, (if col g = e then
      S0 * ∑ x' ∈ range X, ∑ y' ∈ range Y, T g x' y' * A' x' * B' y' else 0) =
    S0 * ∑ x' ∈ range X,
      (∑ y' ∈ range Y, (∑ g ∈ range Fm, if col g = e then T g x' y' else 0) * B' y') * A' x' := by
  rw [show ∑ g ∈ range Fm, (if col g = e then
      S0 * ∑ x' ∈ range X, ∑ y' ∈ range Y, T g x' y' * A' x' * B' y' else 0) =
      ∑ g ∈ range Fm, S0 * ∑ x' ∈ range X, ∑ y' ∈ range Y,
        (if col g = e then T g x' y' else 0) * A' x' * B' y' from
    sum_congr rfl fun g _ => by split_ifs <;> simp]
  rw [← mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun x' _ => ?_
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun y' _ => ?_
  simp only [sum_mul]
  exact sum_congr rfl fun g _ => by ring

theorem ppPosLt {p P e Bm L : ℕ} (hp : p < P) (he : e < L) (hL : L ≤ Bm) :
    p * Bm + e < P * Bm := by
  have := Nat.mul_le_mul_right Bm (show p + 1 ≤ P from hp)
  rw [add_mul, one_mul] at this
  omega

/-! ## PP-M4 -/

theorem ppPoly_correct_done : stub_pi% @ppPoly_correct.stmt := by
  intro a c n m x hdims h1 h2 h3 hL hL1 i j e hi hj he
  obtain ⟨hr, hw, hcc⟩ := hdims
  have hb := c.two_le
  have hr1 : 1 ≤ a.rows := by omega
  have hw1 : 1 ≤ a.inner := by omega
  have hc1 : 1 ≤ a.cols := by omega
  set Fs := List.replicate n (ppSelF a) ++ List.replicate m (ppToomF c) with hFs
  have hFU : Fs.map PpFormula.U = ppLs a c n m := by
    simp [hFs, ppLs, ppSelF, ppToomF, List.map_replicate]
  have hFV : Fs.map PpFormula.V = ppRsL a c n m := by
    simp [hFs, ppRsL, ppSelF, ppToomF, List.map_replicate]
  have hFW : Fs.map PpFormula.W = ppOs a c n m := by
    simp [hFs, ppOs, ppSelF, ppToomF, List.map_replicate]
  have hOk : ∀ f ∈ Fs, f.Ok := by
    intro f hf
    rcases List.mem_append.1 hf with h | h
    · rw [List.eq_of_mem_replicate h]; exact ppSelF_ok a
    · rw [List.eq_of_mem_replicate h]; exact ppToomF_ok c
  have hsc : (Fs.map PpFormula.s).prod = a.formula.scale ^ n * c.scale ^ m := by
    simp [hFs, List.map_replicate, List.prod_replicate, ppSelF, ppToomF]
  have hTpos : PpFPos (List.replicate m (ppToomF c)) := by
    intro f hf; rw [List.eq_of_mem_replicate hf]
    exact ⟨show 1 ≤ c.b by omega, show 1 ≤ c.b by omega, show 1 ≤ 2 * c.b - 1 by omega⟩
  have hTX : ppTX (List.replicate m (ppToomF c)) = c.b ^ m := ppTX_rep _ _
  have hTY : ppTY (List.replicate m (ppToomF c)) = c.b ^ m := ppTY_rep _ _
  have hTZ : ppTZ (List.replicate m (ppToomF c)) = (2 * c.b - 1) ^ m := ppTZ_rep _ _
  have hSX : ppTX (List.replicate n (ppSelF a)) = (a.rows * a.inner) ^ n := ppTX_rep _ _
  have hSY : ppTY (List.replicate n (ppSelF a)) = (a.inner * a.cols) ^ n := ppTY_rep _ _
  have hSZ : ppTZ (List.replicate n (ppSelF a)) = (a.rows * a.cols) ^ n := ppTZ_rep _ _
  have hFX : ppTX Fs = (a.rows * a.inner) ^ n * c.b ^ m := by rw [hFs, ppTX_append, hSX, hTX]
  have hFY : ppTY Fs = (a.inner * a.cols) ^ n * c.b ^ m := by rw [hFs, ppTY_append, hSY, hTY]
  have hFZ : ppTZ Fs = (a.rows * a.cols) ^ n * (2 * c.b - 1) ^ m := by
    rw [hFs, ppTZ_append, hSZ, hTZ]
  have hzb : ppSpread a.rows (a.rows * a.cols) a.cols n i + ppSpread a.cols (a.rows * a.cols) 1 n j
      < (a.rows * a.cols) ^ n := ppPair_lt hr1 hc1 _ _
  have hbm : 0 < c.b ^ m := pow_pos (by omega) _
  -- the evaluator through the bilinear identity
  have hres : ∀ g < (2 * c.b - 1) ^ m, ∀ A' B' : ℕ → ℤ,
      ppEvalOut (ppLs a c n m) (ppRsL a c n m) (ppOs a c n m) A' B'
        ((ppSpread a.rows (a.rows * a.cols) a.cols n i + ppSpread a.cols (a.rows * a.cols) 1 n j) *
          (2 * c.b - 1) ^ m + g) =
      (a.formula.scale ^ n * c.scale ^ m) * ∑ x' ∈ range (ppTX Fs), ∑ y' ∈ range (ppTY Fs),
        ppT3 Fs x' y' ((ppSpread a.rows (a.rows * a.cols) a.cols n i +
          ppSpread a.cols (a.rows * a.cols) 1 n j) * (2 * c.b - 1) ^ m + g) * A' x' * B' y' := by
    intro g hg A' B'
    rw [← hFU, ← hFV, ← hFW, ppEvalOut_bilinear_done Fs hOk _ _ _ ?_, hsc]
    change _ < ppTZ Fs
    rw [hFZ]
    have := Nat.mul_le_mul_right ((2 * c.b - 1) ^ m) (show _ + 1 ≤ _ from hzb)
    nlinarith
  -- the kernel: selector delta times the collapsed Toom delta
  have hK : ∀ i' < x.d₁, ∀ k < x.d₂, ∀ e₁ < x.L, ∀ k' < x.d₂, ∀ j' < x.d₃, ∀ e₂ < x.L,
      ∑ g ∈ range ((2 * c.b - 1) ^ m), (if ppSpread (2 * c.b - 1) c.b 1 m g = e then
        ppT3 Fs ((ppSpread a.rows (a.rows * a.inner) a.inner n i' +
            ppSpread a.inner (a.rows * a.inner) 1 n k) * c.b ^ m + e₁)
          ((ppSpread a.inner (a.inner * a.cols) a.cols n k' +
            ppSpread a.cols (a.inner * a.cols) 1 n j') * c.b ^ m + e₂)
          ((ppSpread a.rows (a.rows * a.cols) a.cols n i +
            ppSpread a.cols (a.rows * a.cols) 1 n j) * (2 * c.b - 1) ^ m + g) else 0) =
        if i' = i ∧ k = k' ∧ j' = j ∧ e₁ + e₂ = e then 1 else 0 := by
    intro i' hi' k hk e₁ he₁ k' hk' j' hj' e₂ he₂
    have he₁' : e₁ < c.b ^ m := by omega
    have he₂' : e₂ < c.b ^ m := by omega
    rw [sum_congr rfl fun g hg => by
      rw [hFs, ppT3_append _ _ hTpos, hTX, hTY, hTZ, ppPairDiv he₁', ppPairMod he₁',
        ppPairDiv he₂', ppPairMod he₂', ppPairDiv (mem_range.1 hg), ppPairMod (mem_range.1 hg)]]
    rw [ppSel_T3 a hr1 hw1 hc1 n i' k k' j' i j (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]
    rw [show ∀ (P : Prop) [Decidable P] (F : ℕ → ℤ), (∑ g ∈ range ((2 * c.b - 1) ^ m),
        (if ppSpread (2 * c.b - 1) c.b 1 m g = e then (if P then (1 : ℤ) else 0) * F g else 0)) =
        (if P then 1 else 0) * ∑ g ∈ range ((2 * c.b - 1) ^ m),
          (if ppSpread (2 * c.b - 1) c.b 1 m g = e then F g else 0) from fun P _ F => by
      rw [mul_sum]; exact sum_congr rfl fun g _ => by split_ifs <;> simp]
    rw [ppToom_T3 c m e₁ e₂ e he₁' he₂']
    split_ifs <;> simp_all
  -- assemble
  unfold ppGather
  rw [sum_congr rfl fun g hg => by rw [hres g (mem_range.1 hg)]]
  refine (ppAssemble _ _ _ _ _ _ _ _ _).trans ?_
  refine congrArg (fun t : ℤ => a.formula.scale ^ n * c.scale ^ m * t) ?_
  rw [ppScatter_sum (X := ppTX Fs)]
  swap
  · intro i' hi' k hk e₁ he₁
    rw [hFX]
    exact ppPosLt (ppPair_lt hr1 hw1 i' k) he₁ hL
  refine Eq.trans ?_ (ppCollapse x.d₁ x.d₂ x.d₃ x.L i j e hi hj
    (fun i' k e₁ => x.A.getD ((i' * x.d₂ + k) * x.L + e₁) 0)
    (fun k' j' e₂ => x.B.getD ((k' * x.d₃ + j') * x.L + e₂) 0))
  refine sum_congr rfl fun i' hi' => sum_congr rfl fun k hk => sum_congr rfl fun e₁ he₁ => ?_
  rw [ppScatter_sum (X := ppTY Fs)]
  swap
  · intro k' hk' j' hj' e₂ he₂
    rw [hFY]
    exact ppPosLt (ppPair_lt hw1 hc1 k' j') he₂ hL
  refine congrArg (fun t : ℤ => t * x.A.getD ((i' * x.d₂ + k) * x.L + e₁) 0)
    (sum_congr rfl fun k' hk' => sum_congr rfl fun j' hj' => sum_congr rfl fun e₂ he₂ => ?_)
  rw [hK i' (mem_range.1 hi') k (mem_range.1 hk) e₁ (mem_range.1 he₁) k' (mem_range.1 hk')
    j' (mem_range.1 hj') e₂ (mem_range.1 he₂)]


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
# IP2-F `ipEnt_of_rank`: a rational rank bound gives a flat integer formula

The typed legs `Fin n → d.LegA` are decoded from flat base-`|A|` indices (`ipDecA`, block `i`
is digit `i`), so the power of `shareTensor d (ipPhiQ d Φ)` at decoded indices is `ipPowT`
(`ipPow_dec`). The rank decomposition is padded to `max r 1` terms and cleared to integers by the
product of all denominators of each factor (`ipClear`).
-/

namespace APSPResearch
namespace Modular

open Classical Finset

/-! ## Decoding flat indices -/

/-- All six dimensions are positive. -/
def IpPos (d : ShareDims) : Prop :=
  0 < d.BC ∧ 0 < d.AB ∧ 0 < d.AC ∧ 0 < d.ACU ∧ 0 < d.ABU ∧ 0 < d.CU

def ipDecA (d : ShareDims) (hp : IpPos d) (x : ℕ) : d.LegA :=
  (⟨x / d.ABU / d.ACU / d.AC % d.AB, Nat.mod_lt _ hp.2.1⟩,
    ⟨x / d.ABU / d.ACU % d.AC, Nat.mod_lt _ hp.2.2.1⟩,
    ⟨x / d.ABU % d.ACU, Nat.mod_lt _ hp.2.2.2.1⟩, ⟨x % d.ABU, Nat.mod_lt _ hp.2.2.2.2.1⟩)

def ipDecB (d : ShareDims) (hp : IpPos d) (y : ℕ) : d.LegB :=
  (⟨y / d.ABU / d.AB % d.BC, Nat.mod_lt _ hp.1⟩, ⟨y / d.ABU % d.AB, Nat.mod_lt _ hp.2.1⟩,
    ⟨y % d.ABU, Nat.mod_lt _ hp.2.2.2.2.1⟩)

def ipDecC (d : ShareDims) (hp : IpPos d) (z : ℕ) : d.LegC :=
  (⟨z / d.CU / d.ACU / d.AC % d.BC, Nat.mod_lt _ hp.1⟩,
    ⟨z / d.CU / d.ACU % d.AC, Nat.mod_lt _ hp.2.2.1⟩,
    ⟨z / d.CU % d.ACU, Nat.mod_lt _ hp.2.2.2.1⟩, ⟨z % d.CU, Nat.mod_lt _ hp.2.2.2.2.2⟩)

private theorem ipDiv3_lt {x a b c e : ℕ} (h : x < e * a * b * c) : x / c / b / a < e := by
  rw [Nat.div_lt_iff_lt_mul (by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp at h
      · exact ha),
    Nat.div_lt_iff_lt_mul (by
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp at h
      · exact hb),
    Nat.div_lt_iff_lt_mul (by
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · simp at h
      · exact hc)]
  calc x < e * a * b * c := h
    _ = e * a * b * c := rfl

private theorem ipDiv2_lt {y a b e : ℕ} (h : y < e * a * b) : y / b / a < e := by
  rw [Nat.div_lt_iff_lt_mul (by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp at h
      · exact ha),
    Nat.div_lt_iff_lt_mul (by
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp at h
      · exact hb)]
  exact h

/-- One block at decoded indices. -/
theorem ipBlock_dec (d : ShareDims) (hp : IpPos d) (Φ : List ℤ) {x y z : ℕ}
    (hx : x < ipXs d) (hy : y < ipYs d) (hz : z < ipZs d) :
    shareTensor d (ipPhiQ d Φ) (ipDecA d hp x) (ipDecB d hp y) (ipDecC d hp z) =
      (ipBlockT d Φ x y z : ℚ) := by
  have h1 : x / d.ABU / d.ACU / d.AC < d.AB := ipDiv3_lt hx
  have h2 : y / d.ABU / d.AB < d.BC := ipDiv2_lt hy
  have h3 : z / d.CU / d.ACU / d.AC < d.BC := ipDiv3_lt (by unfold ipZs at hz; linarith)
  unfold shareTensor ipBlockT ipDecA ipDecB ipDecC ipPhiQ
  simp only [Fin.mk.injEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]
  split_ifs <;> simp_all

/-- The `n`-tuple decoding: block `i` is base-`|A|` digit `i`. -/
def ipDecAn (d : ShareDims) (hp : IpPos d) (n x : ℕ) : Fin n → d.LegA :=
  fun i => ipDecA d hp (x / ipXs d ^ (i : ℕ) % ipXs d)
def ipDecBn (d : ShareDims) (hp : IpPos d) (n y : ℕ) : Fin n → d.LegB :=
  fun i => ipDecB d hp (y / ipYs d ^ (i : ℕ) % ipYs d)
def ipDecCn (d : ShareDims) (hp : IpPos d) (n z : ℕ) : Fin n → d.LegC :=
  fun i => ipDecC d hp (z / ipZs d ^ (i : ℕ) % ipZs d)

theorem ipPow_dec (d : ShareDims) (hp : IpPos d) (Φ : List ℤ) (n x y z : ℕ) :
    finiteTensorPower (shareTensor d (ipPhiQ d Φ)) n (ipDecAn d hp n x) (ipDecBn d hp n y)
      (ipDecCn d hp n z) = (ipPowT d Φ n x y z : ℚ) := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp
  have hX : 0 < ipXs d := by unfold ipXs; positivity
  have hY : 0 < ipYs d := by unfold ipYs; positivity
  have hZ : 0 < ipZs d := by unfold ipZs; positivity
  unfold finiteTensorPower ipPowT
  rw [Int.cast_prod, ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ =>
    ipBlock_dec d _ Φ (Nat.mod_lt _ hX) (Nat.mod_lt _ hY) (Nat.mod_lt _ hZ)

/-! ## Clearing denominators -/

/-- Common denominator of `f` on `range R × range X`. -/
def ipDen (f : ℕ → ℕ → ℚ) (R X : ℕ) : ℕ := ∏ t ∈ range R, ∏ x ∈ range X, (f t x).den

theorem ipDen_pos (f : ℕ → ℕ → ℚ) (R X : ℕ) : 0 < ipDen f R X :=
  prod_pos fun _ _ => prod_pos fun _ _ => (f _ _).den_pos

/-- The cleared integer entries. -/
def ipClear (f : ℕ → ℕ → ℚ) (R X : ℕ) (t x : ℕ) : ℤ :=
  (f t x).num * ((ipDen f R X / (f t x).den : ℕ) : ℤ)

theorem ipClear_eq (f : ℕ → ℕ → ℚ) (R X t x : ℕ) (ht : t < R) (hx : x < X) :
    (ipClear f R X t x : ℚ) = f t x * ipDen f R X := by
  have h1 : (f t x).den ∣ ∏ x ∈ range X, (f t x).den :=
    dvd_prod_of_mem (fun x => (f t x).den) (mem_range.2 hx)
  have h2 : ∏ x ∈ range X, (f t x).den ∣ ipDen f R X :=
    dvd_prod_of_mem (fun t => ∏ x ∈ range X, (f t x).den) (mem_range.2 ht)
  have hdvd : (f t x).den ∣ ipDen f R X := h1.trans h2
  obtain ⟨c, hc⟩ := hdvd
  unfold ipClear
  rw [hc, Nat.mul_div_cancel_left _ (f t x).den_pos]
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

/-! ## IP2-F -/

theorem ipEnt_of_rank_done : stub_pi% @ipEnt_of_rank.stmt := by
  intro d Φ n r hn h
  by_cases hp : IpPos d
  · obtain ⟨A, B, C, hT⟩ := (finiteTensorRankLE_iff _ _).1 h
    set R := max r 1 with hR
    set Xn := ipXs d ^ n
    set Yn := ipYs d ^ n
    set Zn := ipZs d ^ n
    let fA : ℕ → ℕ → ℚ := fun t x => if ht : t < r then A ⟨t, ht⟩ (ipDecAn d hp n x) else 0
    let fB : ℕ → ℕ → ℚ := fun t y => if ht : t < r then B ⟨t, ht⟩ (ipDecBn d hp n y) else 0
    let fC : ℕ → ℕ → ℚ := fun t z => if ht : t < r then C ⟨t, ht⟩ (ipDecCn d hp n z) else 0
    let F : PpFormula :=
      ⟨ppMatOf R Xn (ipClear fA R Xn), ppMatOf R Yn (ipClear fB R Yn),
        ppMatOf Zn R (fun z t => ipClear fC R Zn t z),
        (ipDen fA R Xn * ipDen fB R Yn * ipDen fC R Zn : ℕ), ipPowT d Φ n⟩
    refine ⟨F, ⟨hn, ⟨rfl, rfl, ?_⟩, ?_, le_max_right _ _, rfl, rfl, rfl, rfl⟩, le_rfl⟩
    · intro x hx y hy z hz
      have hx' : x < Xn := hx
      have hy' : y < Yn := hy
      have hz' : z < Zn := hz
      apply Int.cast_injective (α := ℚ)
      simp only [F, ppMatOf_get]
      push_cast
      rw [Finset.sum_congr rfl (g := fun t => (ipDen fA R Xn * ipDen fB R Yn * ipDen fC R Zn : ℚ) *
          (fC t z * fA t x * fB t y)) (fun t ht => by
        have ht' : t < R := mem_range.1 ht
        rw [if_pos ⟨hz', ht'⟩, if_pos ⟨ht', hx'⟩, if_pos ⟨ht', hy'⟩, ipClear_eq _ _ _ _ _ ht' hz',
          ipClear_eq _ _ _ _ _ ht' hx', ipClear_eq _ _ _ _ _ ht' hy']
        ring), ← Finset.mul_sum]
      congr 1
      rw [← ipPow_dec d hp Φ n x y z, hT]
      have hrR : r ≤ R := le_max_left _ _
      change ∑ i ∈ range R, fC i z * fA i x * fB i y = _
      rw [← Finset.sum_range_add_sum_Ico _ hrR, Finset.sum_eq_zero (s := Ico r R)
        (fun t ht => by simp [fC, show ¬ t < r by simp at ht; omega]), add_zero,
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [fA, fB, fC, dif_pos t.isLt]
      ring
    · show (0 : ℤ) < ((ipDen fA R Xn * ipDen fB R Yn * ipDen fC R Zn : ℕ) : ℤ)
      have := ipDen_pos fA R Xn
      have := ipDen_pos fB R Yn
      have := ipDen_pos fC R Zn
      positivity
  · -- some dimension is zero: one leg is empty and the identity is vacuous
    let F : PpFormula :=
      ⟨ppMatOf 1 (ipXs d ^ n) fun _ _ => 0, ppMatOf 1 (ipYs d ^ n) fun _ _ => 0,
        ppMatOf (ipZs d ^ n) 1 fun _ _ => 0, 1, ipPowT d Φ n⟩
    refine ⟨F, ⟨hn, ⟨rfl, rfl, ?_⟩, one_pos, le_rfl, rfl, rfl, rfl, rfl⟩, le_max_right _ _⟩
    intro x hx y hy z hz
    exfalso
    have hn0 : n ≠ 0 := hn.ne'
    simp only [F, ppMatOf] at hx hy hz
    unfold IpPos at hp
    simp only [not_and_or, not_lt, Nat.le_zero] at hp
    rcases hp with h0 | h0 | h0 | h0 | h0 | h0 <;>
      simp [ipXs, ipYs, ipZs, h0, zero_pow hn0] at hx hy hz

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# PP-NT: the native solver of `polyProdTask` (definitions)

Program `ppProg pl` (indices):

| idx | body |
|---|---|
| 0 | `ppTopBody pl` — selection of the cheapest action, dispatch |
| 1 | `ppEvalBody 2` |
| 2 | `ppKronBody 3` |
| 3 | `ppModeBody` |
| 4 | `ppDigitBody` |
| 5 | `ppScatterBody` |
| 6 | `ppGatherBody 7` |
| 7 | `ppDivBody` |
| 8 | `ppClogBody` — `clog base d` |
| 9 | `ppPowBody` — `base ^ e` |
| 10 | `ppDescBody` — descriptor array of `n × (X₁,R₁,u₁)` then `m × (X₂,R₂,u₂)` |
| 11 + t | `ppActBody acts[t] conv (11 + A + t)` — the whole product with action `t` |
| 11 + A + t | `selectorArenaInstallCoefficientsBody (ppWords acts[t] conv)` |

**Top** (args `d₁ d₂ d₃ L Bd a b c fr`, locals 9–16): per action `t` compute
`n_t = max (clog rows d₁) (clog inner d₂) (clog cols d₃)` and `cost_t = rank ^ n_t`, keep the first
minimizer (`14` best cost, `15` index, `16` its `n`), then dispatch through `ppChain`.

**Act** (args `d₁ d₂ d₃ L Bd a b c n fr`, locals 10–34).  Layout from `fr`:
`fr+2`: the six tables (`ppWords`); then the descriptor arrays `dL dR dO` (`3(n+m)` each); the
digit tables `TIa TKa TKb TJb TI TJ col`; the padded operands `a'` (`(rw)^n b^m`), `b'`
(`(wc)^n b^m`); the evaluator output `res` (`R^n (2b-1)^m`); free pointer `fe` of eval and
gather.
-/

namespace APSPResearch
namespace Modular

open Light

/-! ## Small procedures -/

/-- `clog(base, d)`: the least `n` with `d ≤ base ^ n`. Locals 2 `p`, 3 `n`. -/
def ppClogBody : Stmt :=
  .set 2 (k 1) ;; .set 3 (k 0) ;;
  .while (v 2 <' v 1) (.set 2 (v 2 *' v 0) ;; .set 3 (v 3 +' k 1)) ;;
  .set 0 (v 3)

def ppClogTime (base d : ℕ) : ℕ := 20 * Nat.clog base d + 20

/-- `pow(base, e)`. Locals 2 accumulator, 3 counter. -/
def ppPowBody : Stmt :=
  .set 2 (k 1) ;; Stmt.for 3 (v 1) (.set 2 (v 2 *' v 0)) ;; .set 0 (v 2)

def ppPowTime (e : ℕ) : ℕ := 20 * e + 20

/-- `desc(dst, n, X₁, R₁, u₁, m, X₂, R₂, u₂)`. Local 9 counter. -/
def ppDescBody : Stmt :=
  Stmt.for 9 (v 1)
    (.store (v 0 +' k 3 *' v 9) (v 2) ;; .store (v 0 +' k 3 *' v 9 +' k 1) (v 3) ;;
     .store (v 0 +' k 3 *' v 9 +' k 2) (v 4)) ;;
  Stmt.for 9 (v 5)
    (.store (v 0 +' k 3 *' (v 1 +' v 9)) (v 6) ;; .store (v 0 +' k 3 *' (v 1 +' v 9) +' k 1) (v 7) ;;
     .store (v 0 +' k 3 *' (v 1 +' v 9) +' k 2) (v 8)) ;;
  .set 0 (k 0)

def ppDescTime (n m : ℕ) : ℕ := 60 * (n + m) + 40

/-- The descriptor word `i` of `n` copies of `(X₁,R₁,u₁)` followed by copies of `(X₂,R₂,u₂)`. -/
def ppDescWord (n X₁ R₁ u₁ X₂ R₂ u₂ : ℕ) (i : ℕ) : ℤ :=
  if i / 3 < n then (if i % 3 = 0 then X₁ else if i % 3 = 1 then R₁ else u₁)
  else (if i % 3 = 0 then X₂ else if i % 3 = 1 then R₂ else u₂)

/-! ## The plan's tables -/

/-- The six tables of an action and the Toom formula, in installation order. -/
def ppWords (a : SelectorArenaMenuAction) (c : PpConv) : List ℤ :=
  (ppSelU a).M ++ (ppSelV a).M ++ (ppSelW a).M ++ c.Um.M ++ c.Vm.M ++ c.Wm.M

/-- Offsets of the six tables from `fr` (the installer writes from `fr + 2`). -/
def ppOffSV (a : SelectorArenaMenuAction) : ℕ := 2 + (ppSelU a).M.length
def ppOffSW (a : SelectorArenaMenuAction) : ℕ := ppOffSV a + (ppSelV a).M.length
def ppOffTU (a : SelectorArenaMenuAction) : ℕ := ppOffSW a + (ppSelW a).M.length
def ppOffTV (a : SelectorArenaMenuAction) (c : PpConv) : ℕ := ppOffTU a + c.Um.M.length
def ppOffTW (a : SelectorArenaMenuAction) (c : PpConv) : ℕ := ppOffTV a c + c.Vm.M.length
def ppOffEnd (a : SelectorArenaMenuAction) (c : PpConv) : ℕ := ppOffTW a c + c.Wm.M.length

/-! ## The product with one action -/

/-- Act, phase 1: install the tables, `m = clog b L`, and the powers (locals 10–18). -/
def ppActPow (a : SelectorArenaMenuAction) (c : PpConv) (pInst : ℕ) : Stmt :=
  .call pInst [v 9] 10 ;;
  .call 8 [k c.b, v 3] 10 ;;
  .call 9 [k a.rows, v 8] 11 ;;
  .call 9 [k a.inner, v 8] 12 ;;
  .call 9 [k a.cols, v 8] 13 ;;
  .call 9 [k a.rank, v 8] 14 ;;
  .call 9 [k a.formula.scale.toNat, v 8] 15 ;;
  .call 9 [k c.b, v 10] 16 ;;
  .call 9 [k (2 * c.b - 1), v 10] 17 ;;
  .call 9 [k c.scale.toNat, v 10] 18

/-- Act, phase 2: the layout (locals 19–33). -/
def ppActLay (a : SelectorArenaMenuAction) (c : PpConv) : Stmt :=
  .set 19 (v 8 +' v 10) ;;
  .set 20 (v 9 +' k (ppOffEnd a c)) ;;
  .set 21 (v 20 +' k 3 *' v 19) ;;
  .set 22 (v 21 +' k 3 *' v 19) ;;
  .set 23 (v 22 +' k 3 *' v 19) ;;
  .set 24 (v 23 +' v 11) ;;
  .set 25 (v 24 +' v 12) ;;
  .set 26 (v 25 +' v 12) ;;
  .set 27 (v 26 +' v 13) ;;
  .set 28 (v 27 +' v 11) ;;
  .set 29 (v 28 +' v 13) ;;
  .set 30 (v 29 +' v 17) ;;
  .set 31 (v 30 +' v 11 *' v 12 *' v 16) ;;
  .set 32 (v 31 +' v 12 *' v 13 *' v 16) ;;
  .set 33 (v 32 +' v 14 *' v 17)

/-- Act, phase 3: descriptor arrays and digit tables. -/
def ppActTab (a : SelectorArenaMenuAction) (c : PpConv) : Stmt :=
  .call 10 [v 20, v 8, k (a.rows * a.inner), k a.rank, v 9 +' k 2, v 10, k c.b, k (2 * c.b - 1),
    v 9 +' k (ppOffTU a)] 34 ;;
  .call 10 [v 21, v 8, k (a.inner * a.cols), k a.rank, v 9 +' k (ppOffSV a), v 10, k c.b,
    k (2 * c.b - 1), v 9 +' k (ppOffTV a c)] 34 ;;
  .call 10 [v 22, v 8, k a.rank, k (a.rows * a.cols), v 9 +' k (ppOffSW a), v 10, k (2 * c.b - 1),
    k (2 * c.b - 1), v 9 +' k (ppOffTW a c)] 34 ;;
  .call 4 [k a.rows, k (a.rows * a.inner), k a.inner, v 8, v 23] 34 ;;
  .call 4 [k a.inner, k (a.rows * a.inner), k 1, v 8, v 24] 34 ;;
  .call 4 [k a.inner, k (a.inner * a.cols), k a.cols, v 8, v 25] 34 ;;
  .call 4 [k a.cols, k (a.inner * a.cols), k 1, v 8, v 26] 34 ;;
  .call 4 [k a.rows, k (a.rows * a.cols), k a.cols, v 8, v 27] 34 ;;
  .call 4 [k a.cols, k (a.rows * a.cols), k 1, v 8, v 28] 34 ;;
  .call 4 [k (2 * c.b - 1), k c.b, k 1, v 10, v 29] 34

/-- Act, phase 4: scatter both operands, evaluate, gather. -/
def ppActRun : Stmt :=
  .call 5 [v 0, v 1, v 3, v 5, v 23, v 24, v 16, v 30, v 11 *' v 12 *' v 16] 34 ;;
  .call 5 [v 1, v 2, v 3, v 6, v 25, v 26, v 16, v 31, v 12 *' v 13 *' v 16] 34 ;;
  .call 1 [v 19, v 20, v 21, v 22, v 30, v 31, v 32, v 14 *' v 17, v 14 *' v 17, v 33] 34 ;;
  .call 6 [v 0, v 2, v 3, v 27, v 28, v 29, v 17, v 32, v 7, v 15 *' v 18, v 33] 34 ;;
  .set 0 (k 0)

/-- **Act** `act(d₁, d₂, d₃, L, Bd, a, b, c, n, fr)` with action `a`, Toom formula `c`; `pInst` is
the index of the installer of `ppWords a c`.  See the module doc for the layout. -/
def ppActBody (a : SelectorArenaMenuAction) (c : PpConv) (pInst : ℕ) : Stmt :=
  ppActPow a c pInst ;; ppActLay a c ;; ppActTab a c ;; ppActRun

/-! ## Selection and dispatch -/

/-- The selector power and the cost of action `a` into locals 12 and 13. -/
def ppCostBlock (a : SelectorArenaMenuAction) : Stmt :=
  .call 8 [k a.rows, v 0] 9 ;;
  .call 8 [k a.inner, v 1] 10 ;;
  .call 8 [k a.cols, v 2] 11 ;;
  .set 12 (v 9) ;;
  .ite (v 12 <' v 10) (.set 12 (v 10)) .skip ;;
  .ite (v 12 <' v 11) (.set 12 (v 11)) .skip ;;
  .call 9 [k a.rank, v 12] 13

/-- Actions `t, t+1, …`: keep the first strict minimum (best 14, index 15, power 16). -/
def ppSelBlocks : ℕ → List SelectorArenaMenuAction → Stmt
  | _, [] => .skip
  | t, a :: as =>
      ppCostBlock a ;;
      .ite (v 13 <' v 14) (.set 14 (v 13) ;; .set 15 (k t) ;; .set 16 (v 12)) .skip ;;
      ppSelBlocks (t + 1) as

/-- Dispatch on local 15 to `act_{pAct}, act_{pAct+1}, …` (`cnt` actions). -/
def ppChain (pAct : ℕ) : ℕ → Stmt
  | 0 => .skip
  | 1 => .call pAct [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 16, v 8] 17
  | cnt + 2 => .ite (v 15 =' k 0) (.call pAct [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 16, v 8] 17)
      (.set 15 (v 15 -' k 1) ;; ppChain (pAct + 1) (cnt + 1))

/-- **Top** `top(d₁, d₂, d₃, L, Bd, a, b, c, fr)`. -/
def ppTopBody (acts : List SelectorArenaMenuAction) : Stmt :=
  match acts with
  | [] => .skip
  | a :: as =>
      ppCostBlock a ;; .set 14 (v 13) ;; .set 15 (k 0) ;; .set 16 (v 12) ;;
      ppSelBlocks 1 as ;;
      ppChain 11 (a :: as).length ;;
      .set 0 (k 0)

/-- **The program.** -/
def ppProg (pl : PpPlan) : Program :=
  [ppTopBody pl.acts, ppEvalBody 2, ppKronBody 3, ppModeBody, ppDigitBody, ppScatterBody,
    ppGatherBody 7, ppDivBody, ppClogBody, ppPowBody, ppDescBody] ++
  pl.acts.mapIdx (fun t a => ppActBody a pl.conv (11 + pl.acts.length + t)) ++
  pl.acts.map (fun a => selectorArenaInstallCoefficientsBody (ppWords a pl.conv))

end Modular
end APSPResearch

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
# PP-NT: small procedures (`clog`, `pow`, descriptor fill)
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp

macro "pqt_side" : tactic => `(tactic| (
  simp only [Expr.Gives, Expr.Safe, Expr.val, frame, Op.eval, List.getD_cons_succ,
    List.getD_cons_zero, Limits.Addr, true_and, and_true, setLocal]
  and_intros <;> first
    | trivial
    | omega
    | (rw [abs_le]; constructor <;> push_cast <;> omega)
    | (push_cast; ring)
    | (push_cast; omega)))

macro "pqt_time" : tactic => `(tactic| first | omega |
  (simp only [Expr.cost, Stmt.blockCost, Cond.cost, List.map, List.sum_cons, List.sum_nil]; omega))


theorem ppClog_meets {lim : Limits} {P : Program} {d p : ℕ} (hp : P[p]? = some ppClogBody)
    {μ : ℕ → ℤ} {base dd : ℕ} (hb : 2 ≤ base) (hw : ((base * (dd + 1) : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(base : ℤ), dd] μ (ppClogTime base dd)
      fun r μ' => r = Nat.clog base dd ∧ μ' = μ := by
  apply Meets.of_body hp
  unfold ppClogBody ppClogTime
  set n := Nat.clog base dd with hn
  have hbl : 1 < base := by omega
  have hnd : n ≤ dd := by
    rw [hn]; exact (Nat.clog_le_iff_le_pow hbl).2 (Nat.lt_pow_self hbl).le
  have hdw : ((dd + 1 : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.le_mul_of_pos_left _ (by omega)) hw
  have hbw : ((base : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.le_mul_of_pos_right _ (by omega)) hw
  refine Ends.setToThen 1 ?_ (by light_side) (by pqt_time)
  refine Ends.setToThen 0 ?_ (by light_side) (by pqt_time)
  simp only [setLocal]
  refine Ends.next (n * 12 + 4) (Ends.whileBlock (fun j σ =>
      σ = ⟨frame [(base : ℤ), dd, ((base ^ j : ℕ) : ℤ), (j : ℤ)], μ⟩) n
      (by simp) ?round ?done (by simp only [Cond.cost, Expr.cost, Stmt.blockCost]; omega))
    (by pqt_time)
  case round =>
    rintro j σ hj rfl
    have hlt : base ^ j < dd := Nat.pow_lt_of_lt_clog hj
    have h1 : base ^ j * base ≤ base * dd := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hlt.le
    refine ⟨⟨trivial, trivial⟩, by simp [Cond.Holds, Expr.val, frame]; exact_mod_cast hlt, ?_⟩
    refine ⟨⟨⟨trivial, trivial, ?_⟩, trivial, ?_, ?_⟩, ?_⟩
    · simp only [Expr.val, frame, Op.eval, List.getD_cons_succ, List.getD_cons_zero]
      rw [← Nat.cast_mul, abs_of_nonneg (by positivity)]
      exact le_trans (Nat.cast_le.2 (by nlinarith)) hw
    · simp only [Expr.Safe]; omega
    · simp only [Stmt.after, Expr.val, frame, Op.eval, List.getD_cons_succ, List.getD_cons_zero,
        Function.update, Op.eval]
      simp
      rw [abs_le]; constructor <;> omega
    · simp only [Stmt.after, Expr.val, Op.eval, State.mk.injEq, and_true]
      funext y; rcases y with _ | _ | _ | _ | y <;> simp [frame, Function.update, pow_succ]
  case done =>
    rintro σ rfl
    have hge : dd ≤ base ^ n := Nat.le_pow_clog hbl dd
    refine ⟨⟨trivial, trivial⟩, by simp [Cond.Holds, Expr.val, frame]; exact_mod_cast hge, ?_⟩
    refine Ends.setTo (n : ℤ) ?_ (by light_side) (by pqt_time)
    simp [frame]
  -- unreachable goals closed above

theorem ppPow_meets {lim : Limits} {P : Program} {d p : ℕ} (hp : P[p]? = some ppPowBody)
    {μ : ℕ → ℤ} {base e : ℕ} (hb : 1 ≤ base) (hw : ((base ^ e + base + e + 1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(base : ℤ), e] μ (ppPowTime e) fun r μ' => r = ((base ^ e : ℕ) : ℤ) ∧ μ' = μ := by
  apply Meets.of_body hp
  unfold ppPowBody ppPowTime
  refine Ends.setToThen 1 ?_ (by light_side) (by pqt_time)
  simp only [setLocal]
  have hew : (e : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega)) hw
  refine Ends.next (e * 14 + 6) (Ends.for (fun j σ =>
      σ = ⟨frame [(base : ℤ), e, ((base ^ j : ℕ) : ℤ), (j : ℤ)], μ⟩) e 6 ?start ?round ?done ?bound
      hew (by pqt_time)) (by pqt_time)
  case start =>
    simp only [State.mk.injEq, and_true]
    funext y; rcases y with _ | _ | _ | _ | y <;> simp [frame, Function.update]
  case round =>
    rintro j σ hj - rfl
    have hle : base ^ (j + 1) ≤ base ^ e := Nat.pow_le_pow_right hb hj
    refine Ends.setTo (((base ^ (j + 1) : ℕ) : ℤ)) ?_ ?_ (by pqt_time)
    · refine ⟨by simp [frame, setLocal], ?_⟩
      simp only [State.mk.injEq, and_true]
      funext y; rcases y with _ | _ | _ | _ | y <;> simp [frame, Function.update, setLocal]
    · simp only [Expr.Gives, Expr.Safe, Expr.val, frame, Op.eval, List.getD_cons_succ,
        List.getD_cons_zero, true_and]
      have e1 : ((base ^ j : ℕ) : ℤ) * (base : ℤ) = ((base ^ (j + 1) : ℕ) : ℤ) := by
        push_cast; ring
      rw [e1]
      refine ⟨abs_le.2 ⟨by omega, le_trans (by exact_mod_cast (by omega)) hw⟩, rfl⟩
  case done =>
    rintro σ - rfl
    refine Ends.setTo (((base ^ e : ℕ) : ℤ)) ?_ (by light_side) (by pqt_time)
    simp [frame]
  case bound =>
    rintro j σ - - rfl
    exact ⟨trivial, by simp [frame]⟩

theorem ppDesc_wrote3 {μ : ℕ → ℤ} {dst t : ℕ} {F : ℕ → ℤ} :
    Function.update (Function.update (Function.update (wrote μ dst F (3 * t)) (dst + 3 * t) (F (3 * t)))
      (dst + 3 * t + 1) (F (3 * t + 1))) (dst + 3 * t + 2) (F (3 * t + 2)) =
      wrote μ dst F (3 * (t + 1)) := by
  rw [wrote_succ, show dst + 3 * t + 1 = dst + (3 * t + 1) by omega, wrote_succ,
    show dst + 3 * t + 2 = dst + (3 * t + 1 + 1) by omega, wrote_succ,
    show 3 * t + 1 + 1 + 1 = 3 * (t + 1) by ring]

theorem ppDesc_meets {lim : Limits} {P : Program} {d p : ℕ} (hp : P[p]? = some ppDescBody)
    {μ : ℕ → ℤ} {dst n X₁ R₁ u₁ m X₂ R₂ u₂ : ℕ}
    (hv : ((X₁ + R₁ + X₂ + R₂ + 3 : ℕ) : ℤ) ≤ lim.word) (hu₁ : (u₁ : ℤ) ≤ lim.word)
    (hu₂ : (u₂ : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : dst + 3 * (n + m) ≤ lim.space) :
    Meets lim P p d [(dst : ℤ), n, X₁, R₁, u₁, m, X₂, R₂, u₂] μ (ppDescTime n m)
      fun _ μ' => (∀ i < 3 * (n + m), μ' (dst + i) = ppDescWord n X₁ R₁ u₁ X₂ R₂ u₂ i) ∧
        SameOutside μ μ' dst (3 * (n + m)) := by
  apply Meets.of_body hp
  unfold ppDescBody ppDescTime
  set F := ppDescWord n X₁ R₁ u₁ X₂ R₂ u₂ with hF
  push_cast at hv
  have hspw : ((dst + 3 * (n + m) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast hsp) hsw
  have hvw : ∀ x : ℕ, x ≤ X₁ + R₁ + X₂ + R₂ + 3 → (x : ℤ) ≤ lim.word :=
    fun x hx => le_trans (by exact_mod_cast hx) hv
  refine Ends.next (n * 35 + 6) (Ends.forScratch [] (fun t M => M = wrote μ dst F (3 * t)) n 27
    (by rw [mul_zero, wrote_zero]) ?r1 ?d1 ?b1 (by simp) (by simp)
    (le_trans (show (n : ℤ) ≤ ((dst + 3 * (n + m) : ℕ) : ℤ) by push_cast; omega) hspw) (by pqt_time))
    (by pqt_time)
  case b1 =>
    intro j l9 M hj _
    simp only [refreshLocals, setLocal]
    exact ⟨trivial, by simp [frame]⟩
  case r1 =>
    intro t l9 M ht hM
    subst hM
    simp only [refreshLocals, setLocal]
    have h0 : F (3 * t) = X₁ := by simp [hF, ppDescWord, show 3 * t / 3 = t by omega, ht]
    have h1 : F (3 * t + 1) = R₁ := by
      simp [hF, ppDescWord, show (3 * t + 1) / 3 = t by omega, ht, show (3 * t + 1) % 3 = 1 by omega]
    have h2 : F (3 * t + 2) = u₁ := by
      simp [hF, ppDescWord, show (3 * t + 2) / 3 = t by omega, ht, show (3 * t + 2) % 3 = 2 by omega]
    have a3 : 3 * t + 2 < 3 * (n + m) := by omega
    refine Ends.storeToThen (dst + 3 * t) (X₁ : ℤ) ?_ ?_ (by pqt_time)
    · refine Ends.storeToThen (dst + 3 * t + 1) (R₁ : ℤ) ?_ ?_ (by pqt_time)
      · refine Ends.storeTo (dst + 3 * t + 2) (u₁ : ℤ) ?_ ?_ (by pqt_time)
        · show _ = _
          rw [← h0, ← h1, ← h2]; exact ppDesc_wrote3
        pqt_side
      pqt_side
    pqt_side
  case d1 =>
    intro l9 M hM
    subst hM
    simp only [refreshLocals, setLocal]
    refine Ends.next (m * 41 + 6) (Ends.forScratch [] (fun t M => M = wrote μ dst F (3 * (n + t))) m 33
      (by rw [add_zero]) ?r2 ?d2 ?b2 (by simp) (by simp)
      (le_trans (show (m : ℤ) ≤ ((dst + 3 * (n + m) : ℕ) : ℤ) by push_cast; omega) hspw)
      (by pqt_time)) (by pqt_time)
    case b2 =>
      intro j l9 M hj _
      simp only [refreshLocals, setLocal]
      exact ⟨trivial, by simp [frame]⟩
    case r2 =>
      intro t l9 M ht hM
      subst hM
      simp only [refreshLocals, setLocal]
      have hn : ¬ (3 * (n + t)) / 3 < n := by omega
      have h0 : F (3 * (n + t)) = X₂ := by
        simp [hF, ppDescWord, show 3 * (n + t) / 3 = n + t by omega]
      have h1 : F (3 * (n + t) + 1) = R₂ := by
        simp [hF, ppDescWord, show (3 * (n + t) + 1) / 3 = n + t by omega,
          show (3 * (n + t) + 1) % 3 = 1 by omega]
      have h2 : F (3 * (n + t) + 2) = u₂ := by
        simp [hF, ppDescWord, show (3 * (n + t) + 2) / 3 = n + t by omega,
          show (3 * (n + t) + 2) % 3 = 2 by omega]
      have a3 : 3 * (n + t) + 2 < 3 * (n + m) := by omega
      refine Ends.storeToThen (dst + 3 * (n + t)) (X₂ : ℤ) ?_ ?_ (by pqt_time)
      · refine Ends.storeToThen (dst + 3 * (n + t) + 1) (R₂ : ℤ) ?_ ?_
          (by pqt_time)
        · refine Ends.storeTo (dst + 3 * (n + t) + 2) (u₂ : ℤ) ?_ ?_
            (by pqt_time)
          · show _ = _
            rw [← h0, ← h1, ← h2, ppDesc_wrote3]; congr 1
          pqt_side
        pqt_side
      pqt_side
    case d2 =>
      intro l9 M hM
      subst hM
      refine Ends.setTo 0 ?_ (by light_side) (by pqt_time)
      refine ⟨fun i hi => wrote_done hi, sameOutside_wrote le_rfl⟩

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
# PP-NT: arithmetic facts used by the solver

* stage values grow by at most `X·Bt` per level (`ppStage_abs_le`);
* descriptor arrays of `n` copies followed by `m` copies (`ppDesc_rep_seg`);
* sizes of the level lists `ppLs`, `ppRsL`, `ppOs`.
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp Finset

/-! ## Stage value bounds -/

theorem ppStage_abs_le (As : List PpMat) (hpos : ∀ A ∈ As, 1 ≤ A.R ∧ 1 ≤ A.X) (Bt X : ℕ)
    (hX : ∀ A ∈ As, A.X ≤ X) (hbt : ∀ A ∈ As, ∀ r x, |A.get r x| ≤ Bt) (v : ℕ → ℤ) (V : ℕ)
    (hv : ∀ i < ppXs As, |v i| ≤ V) :
    ∀ j ≤ As.length, ∀ i < ppStageSize As j, |ppStage As j v i| ≤ ((X * Bt) ^ j * V : ℕ) := by
  obtain ⟨h0, hstep, -⟩ := ppStage_spec_done As hpos v
  intro j
  induction j with
  | zero =>
    intro _ i hi
    have : i < ppXs As := by simpa [ppStageSize] using hi
    rw [h0 i this]; simpa using hv i this
  | succ j ih =>
    intro hj i hi
    have hjl : j < As.length := by omega
    rw [← hstep j hjl i hi]
    set A := As[j]
    set Q := ppXs (As.drop (j + 1))
    have hA := hpos A (List.getElem_mem hjl)
    have hQ : 0 < Q := ppXs_pos _ fun D hD => hpos D (List.mem_of_mem_drop hD)
    have htake : As.take (j + 1) = As.take j ++ [A] := List.take_succ_eq_append_getElem hjl
    have hdrop : As.drop j = A :: As.drop (j + 1) := List.drop_eq_getElem_cons hjl
    have hsz : ppStageSize As j = ppRs (As.take j) * (A.X * Q) := by
      simp only [ppStageSize, hdrop, ppXs_cons]; rfl
    have hsz1 : ppStageSize As (j + 1) = ppRs (As.take j) * A.R * Q := by
      simp only [ppStageSize, htake, ppRs_append, ppRs_cons, ppRs_nil, mul_one]; rfl
    unfold ppModeOut
    have hbound : ∀ x ∈ range A.X, |A.get (i / Q % A.R) x *
        ppStage As j v ((i / Q / A.R * A.X + x) * Q + i % Q)| ≤ ((Bt * ((X * Bt) ^ j * V) : ℕ) : ℤ) := by
      intro x hx
      have hxA : x < A.X := mem_range.1 hx
      have hidx : (i / Q / A.R * A.X + x) * Q + i % Q < ppStageSize As j := by
        rw [hsz]
        have h1 : i / Q / A.R < ppRs (As.take j) := by
          rw [hsz1] at hi
          apply Nat.div_lt_of_lt_mul; apply Nat.div_lt_of_lt_mul
          calc i < ppRs (As.take j) * A.R * Q := hi
            _ = Q * (A.R * ppRs (As.take j)) := by ring
        have h2 : i / Q / A.R * A.X + x < ppRs (As.take j) * A.X := by
          calc i / Q / A.R * A.X + x < i / Q / A.R * A.X + A.X := by omega
            _ = (i / Q / A.R + 1) * A.X := by ring
            _ ≤ ppRs (As.take j) * A.X := Nat.mul_le_mul_right _ h1
        have h3 : i % Q < Q := Nat.mod_lt _ hQ
        calc (i / Q / A.R * A.X + x) * Q + i % Q < (i / Q / A.R * A.X + x) * Q + Q := by omega
          _ = (i / Q / A.R * A.X + x + 1) * Q := by ring
          _ ≤ ppRs (As.take j) * A.X * Q := Nat.mul_le_mul_right _ h2
          _ = _ := by ring
      rw [abs_mul]
      push_cast
      exact mul_le_mul (hbt A (List.getElem_mem hjl) _ _) (by exact_mod_cast ih (by omega) _ hidx)
        (abs_nonneg _) (by positivity)
    calc |∑ x ∈ range A.X, A.get (i / Q % A.R) x *
          ppStage As j v ((i / Q / A.R * A.X + x) * Q + i % Q)|
        ≤ ∑ x ∈ range A.X, |A.get (i / Q % A.R) x *
          ppStage As j v ((i / Q / A.R * A.X + x) * Q + i % Q)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ range A.X, ((Bt * ((X * Bt) ^ j * V) : ℕ) : ℤ) := sum_le_sum hbound
      _ = ((A.X * (Bt * ((X * Bt) ^ j * V)) : ℕ) : ℤ) := by simp
      _ ≤ (((X * Bt) ^ (j + 1) * V : ℕ) : ℤ) := by
        have := hX A (List.getElem_mem hjl)
        exact_mod_cast (by
          calc A.X * (Bt * ((X * Bt) ^ j * V)) ≤ X * (Bt * ((X * Bt) ^ j * V)) :=
                Nat.mul_le_mul_right _ this
            _ = (X * Bt) ^ (j + 1) * V := by ring)

/-- The applied map is the last stage. -/
theorem ppApply_abs_le (As : List PpMat) (hpos : ∀ A ∈ As, 1 ≤ A.R ∧ 1 ≤ A.X) (Bt X : ℕ)
    (hX : ∀ A ∈ As, A.X ≤ X) (hbt : ∀ A ∈ As, ∀ r x, |A.get r x| ≤ Bt) (v : ℕ → ℤ) (V : ℕ)
    (hv : ∀ i < ppXs As, |v i| ≤ V) :
    ∀ i < ppRs As, |ppApply As v i| ≤ ((X * Bt) ^ As.length * V : ℕ) := by
  intro i hi
  obtain ⟨-, -, hlast⟩ := ppStage_spec_done As hpos v
  rw [← hlast i hi]
  refine ppStage_abs_le As hpos Bt X hX hbt v V hv _ le_rfl i ?_
  simpa [ppStageSize] using hi

/-! ## Descriptor arrays -/

theorem ppDesc_rep (n m : ℕ) (A₁ A₂ : PpMat) (u₁ u₂ : ℕ) :
    ppDesc (List.replicate n A₁ ++ List.replicate m A₂) (List.replicate n u₁ ++ List.replicate m u₂) =
      (List.range (3 * (n + m))).map (ppDescWord n A₁.X A₁.R u₁ A₂.X A₂.R u₂) := by
  induction n with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, zero_add]
    induction m with
    | zero => simp [ppDesc]
    | succ m ih =>
      rw [List.replicate_succ, List.replicate_succ, ppDesc, ih,
        show 3 * (m + 1) = 3 + 3 * m by ring, List.range_add, List.map_append, List.map_map]
      congr 1
      · simp [ppDescWord]
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append, ppDesc, ih,
      show 3 * (n + 1 + m) = 3 + 3 * (n + m) by ring, List.range_add, List.map_append, List.map_map]
    congr 1
    · simp [ppDescWord]

theorem ppDesc_rep_seg {μ : ℕ → ℤ} {dst n m : ℕ} {A₁ A₂ : PpMat} {u₁ u₂ : ℕ}
    (h : ∀ i < 3 * (n + m), μ (dst + i) = ppDescWord n A₁.X A₁.R u₁ A₂.X A₂.R u₂ i) :
    Seg μ dst (ppDesc (List.replicate n A₁ ++ List.replicate m A₂)
      (List.replicate n u₁ ++ List.replicate m u₂)) := by
  rw [ppDesc_rep]
  intro i hi
  simp only [List.length_map, List.length_range] at hi
  rw [h i hi, List.getElem_map, List.getElem_range]

end Modular
end APSPResearch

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
# PP-NT: the act procedure, phases 1–2 (powers and layout)
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp

/-! ## Frames -/

/-- The arguments of the act procedure. -/
def pqtL0 (x : PolyProdInst) (n fr : ℕ) : List ℤ :=
  [(x.d₁ : ℤ), x.d₂, x.d₃, x.L, x.Bd, x.a, x.b, x.c, n, fr]

/-- The powers computed by phase 1 (locals 10–18). -/
def pqtPw (a : SelectorArenaMenuAction) (c : PpConv) (n m : ℕ) : List ℤ :=
  [(m : ℤ), ((a.rows ^ n : ℕ) : ℤ), ((a.inner ^ n : ℕ) : ℤ), ((a.cols ^ n : ℕ) : ℤ),
    ((a.rank ^ n : ℕ) : ℤ), ((a.formula.scale.toNat ^ n : ℕ) : ℤ), ((c.b ^ m : ℕ) : ℤ),
    (((2 * c.b - 1) ^ m : ℕ) : ℤ), ((c.scale.toNat ^ m : ℕ) : ℤ)]

/-- The layout (locals 19–33). -/
structure PqtLay : Type where
  nm : ℕ
  dL : ℕ
  dR : ℕ
  dO : ℕ
  TIa : ℕ
  TKa : ℕ
  TKb : ℕ
  TJb : ℕ
  TI : ℕ
  TJ : ℕ
  col : ℕ
  pa : ℕ
  pb : ℕ
  res : ℕ
  fe : ℕ

def pqtLay (a : SelectorArenaMenuAction) (c : PpConv) (n m fr : ℕ) : PqtLay :=
  let nm := n + m
  let dL := fr + ppOffEnd a c
  let dR := dL + 3 * nm
  let dO := dR + 3 * nm
  let TIa := dO + 3 * nm
  let TKa := TIa + a.rows ^ n
  let TKb := TKa + a.inner ^ n
  let TJb := TKb + a.inner ^ n
  let TI := TJb + a.cols ^ n
  let TJ := TI + a.rows ^ n
  let col := TJ + a.cols ^ n
  let pa := col + (2 * c.b - 1) ^ m
  let pb := pa + a.rows ^ n * a.inner ^ n * c.b ^ m
  let res := pb + a.inner ^ n * a.cols ^ n * c.b ^ m
  let fe := res + a.rank ^ n * (2 * c.b - 1) ^ m
  ⟨nm, dL, dR, dO, TIa, TKa, TKb, TJb, TI, TJ, col, pa, pb, res, fe⟩

def PqtLay.toList (y : PqtLay) : List ℤ :=
  [(y.nm : ℤ), y.dL, y.dR, y.dO, y.TIa, y.TKa, y.TKb, y.TJb, y.TI, y.TJ, y.col, y.pa, y.pb, y.res,
    y.fe]

/-- All 34 locals after phase 2. -/
def pqtL2 (a : SelectorArenaMenuAction) (c : PpConv) (x : PolyProdInst) (n m fr : ℕ) : List ℤ :=
  pqtL0 x n fr ++ pqtPw a c n m ++ (pqtLay a c n m fr).toList

/-! ## Calls of `pow` and `clog` -/

section
variable {lim : Limits} {P : Program} {d : ℕ}

theorem pqt_powThen {l : List ℤ} {x : ℕ} {eb ee : Expr} {rest : Stmt} {μ : ℕ → ℤ} {T : ℕ}
    {Q : State → Prop} {base e : ℕ} (hp : P[9]? = some ppPowBody) (hb : 1 ≤ base)
    (hw : ((base ^ e + base + e + 1 : ℕ) : ℤ) ≤ lim.word)
    (ha : (∀ a ∈ [eb, ee], a.Safe lim ⟨frame l, μ⟩) ∧
      [eb, ee].map (·.val ⟨frame l, μ⟩) = [(base : ℤ), (e : ℤ)])
    (hd : d < lim.depth) (hT : ([eb, ee].map Expr.cost).sum + 2 + ppPowTime e ≤ T)
    (h : Ends lim P d rest ⟨frame (setLocal l x ((base ^ e : ℕ) : ℤ)), μ⟩
      (T - (([eb, ee].map Expr.cost).sum + 2 + ppPowTime e)) Q) :
    Ends lim P d (.call 9 [eb, ee] x ;; rest) ⟨frame l, μ⟩ T Q :=
  Ends.callToThen (ppPow_meets (d := d + 1) hp hb hw)
    (fun r μ' ⟨hr, hμ⟩ => by subst hr; subst hμ; exact h) ha hd hT

theorem pqt_powLast {l : List ℤ} {x : ℕ} {eb ee : Expr} {μ : ℕ → ℤ} {T : ℕ}
    {Q : State → Prop} {base e : ℕ} (hp : P[9]? = some ppPowBody) (hb : 1 ≤ base)
    (hw : ((base ^ e + base + e + 1 : ℕ) : ℤ) ≤ lim.word)
    (ha : (∀ a ∈ [eb, ee], a.Safe lim ⟨frame l, μ⟩) ∧
      [eb, ee].map (·.val ⟨frame l, μ⟩) = [(base : ℤ), (e : ℤ)])
    (hd : d < lim.depth) (hT : ([eb, ee].map Expr.cost).sum + 2 + ppPowTime e ≤ T)
    (h : Q ⟨frame (setLocal l x ((base ^ e : ℕ) : ℤ)), μ⟩) :
    Ends lim P d (.call 9 [eb, ee] x) ⟨frame l, μ⟩ T Q :=
  Ends.callTo (ppPow_meets (d := d + 1) hp hb hw)
    (fun r μ' ⟨hr, hμ⟩ => by subst hr; subst hμ; exact h) ha hd hT

end

/-! ## Phase 1 -/

/-- The word needs of phase 1. -/
def pqtW1 (a : SelectorArenaMenuAction) (c : PpConv) (x : PolyProdInst) (n m : ℕ) : ℕ :=
  (a.rows ^ n + a.rows + n + 1) + (a.inner ^ n + a.inner + n + 1) + (a.cols ^ n + a.cols + n + 1) +
  (a.rank ^ n + a.rank + n + 1) + (a.formula.scale.toNat ^ n + a.formula.scale.toNat + n + 1) +
  (c.b ^ m + c.b + m + 1) + ((2 * c.b - 1) ^ m + (2 * c.b - 1) + m + 1) +
  (c.scale.toNat ^ m + c.scale.toNat + m + 1) + c.b * (x.L + 1)

def pqtT1 (a : SelectorArenaMenuAction) (c : PpConv) (x : PolyProdInst) (n m : ℕ) : ℕ :=
  9 * (ppWords a c).length + ppClogTime c.b x.L + 5 * ppPowTime n + 3 * ppPowTime m + 100

theorem pqt_phase1 {lim : Limits} {P : Program} {d pInst : ℕ} {μ : ℕ → ℤ}
    (a : SelectorArenaMenuAction) (c : PpConv) (x : PolyProdInst) (n fr : ℕ)
    (hInst : P[pInst]? = some (selectorArenaInstallCoefficientsBody (ppWords a c)))
    (hClog : P[8]? = some ppClogBody) (hPow : P[9]? = some ppPowBody)
    (hdims : 2 ≤ a.rows ∧ 2 ≤ a.inner ∧ 2 ≤ a.cols ∧ 1 ≤ a.rank)
    (hsc : 1 ≤ a.formula.scale.toNat) (hcs : 1 ≤ c.scale.toNat)
    (hW : ((pqtW1 a c x n (Nat.clog c.b x.L) : ℕ) : ℤ) ≤ lim.word)
    (hWords : ∀ z ∈ ppWords a c, |z| ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hRoom : fr + 2 + (ppWords a c).length ≤ lim.space)
    (hfr : (fr : ℤ) ≤ lim.word) (hnw : ((n + x.d₁ + x.d₂ + x.d₃ + x.L + x.Bd : ℕ) : ℤ) ≤ lim.word)
    (hd : d < lim.depth) :
    Ends lim P d (ppActPow a c pInst) ⟨frame (pqtL0 x n fr), μ⟩ (pqtT1 a c x n (Nat.clog c.b x.L))
      fun σ' => ∃ μ', σ' = ⟨frame (pqtL0 x n fr ++ pqtPw a c n (Nat.clog c.b x.L)), μ'⟩ ∧
        Seg μ' (fr + 2) (ppWords a c) ∧ SameOutside μ μ' (fr + 2) (ppWords a c).length := by
  set m := Nat.clog c.b x.L with hm
  have hb := c.two_le
  push_cast at hnw
  have hpw : ∀ {base e : ℕ}, base ^ e + base + e + 1 ≤ pqtW1 a c x n m →
      ((base ^ e + base + e + 1 : ℕ) : ℤ) ≤ lim.word := fun h => le_trans (Nat.cast_le.2 h) hW
  have hle : ∀ y : ℕ, y ≤ pqtW1 a c x n m → (y : ℤ) ≤ lim.word :=
    fun y h => le_trans (Nat.cast_le.2 h) hW
  have k1 := hle a.rows (by unfold pqtW1; omega)
  have k2 := hle a.inner (by unfold pqtW1; omega)
  have k3 := hle a.cols (by unfold pqtW1; omega)
  have k4 := hle a.rank (by unfold pqtW1; omega)
  have k5 := hle a.formula.scale.toNat (by unfold pqtW1; omega)
  have k6 := hle c.b (by unfold pqtW1; omega)
  have k7 := hle (2 * c.b - 1) (by unfold pqtW1; omega)
  have k8 := hle c.scale.toNat (by unfold pqtW1; omega)
  have k9 := hle m (by unfold pqtW1; omega)
  unfold ppActPow pqtT1
  have hIT := selectorArenaInstallCoefficientsTime_le (ppWords a c)
  refine Ends.callToThen (selectorArenaInstallCoefficients_meets (d := d + 1) (ppWords a c) hInst
    hRoom hsw hWords) ?_ (by simp [pqtL0, frame]) hd (by simp [pqtL0]; omega)
  rintro r μ1 ⟨hseg, hso⟩
  simp only [pqtL0, setLocal]
  have hcl : ((c.b * (x.L + 1) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (Nat.cast_le.2 (by unfold pqtW1; omega)) hW
  refine Ends.callToThen (ppClog_meets (d := d + 1) hClog (base := c.b) (dd := x.L) hb hcl) ?_
    (by simp [frame]; push_cast; omega) hd (by simp [ppClogTime]; omega)
  rintro r μ2 ⟨rfl, rfl⟩
  simp only [setLocal]
  refine pqt_powThen hPow (base := a.rows) (e := n) (by omega : 1 ≤ a.rows) (hpw (by unfold pqtW1; omega))
    (by simp [frame]; omega) hd (by simp [ppPowTime]; omega) ?_
  simp only [setLocal]
  refine pqt_powThen hPow (base := a.inner) (e := n) (by omega : 1 ≤ a.inner) (hpw (by unfold pqtW1; omega))
    (by simp [frame]; omega) hd (by simp [ppPowTime]; omega) ?_
  simp only [setLocal]
  refine pqt_powThen hPow (base := a.cols) (e := n) (by omega : 1 ≤ a.cols) (hpw (by unfold pqtW1; omega))
    (by simp [frame]; omega) hd (by simp [ppPowTime]; omega) ?_
  simp only [setLocal]
  refine pqt_powThen hPow (base := a.rank) (e := n) (by omega : 1 ≤ a.rank) (hpw (by unfold pqtW1; omega))
    (by simp [frame]; omega) hd (by simp [ppPowTime]; omega) ?_
  simp only [setLocal]
  refine pqt_powThen hPow (base := a.formula.scale.toNat) (e := n) (by omega : 1 ≤ a.formula.scale.toNat) (hpw (by unfold pqtW1; omega))
    (by simp [frame]; omega) hd (by simp [ppPowTime]; omega) ?_
  simp only [setLocal]
  refine pqt_powThen hPow (base := c.b) (e := m) (by omega : 1 ≤ c.b) (hpw (by unfold pqtW1; omega))
    (by simp [frame]; omega) hd (by simp [ppPowTime]; omega) ?_
  simp only [setLocal]
  refine pqt_powThen hPow (base := 2 * c.b - 1) (e := m) (by omega : 1 ≤ 2 * c.b - 1) (hpw (by unfold pqtW1; omega))
    (by simp [frame]; omega) hd (by simp [ppPowTime]; omega) ?_
  simp only [setLocal]
  refine pqt_powLast hPow (base := c.scale.toNat) (e := m) (by omega : 1 ≤ c.scale.toNat) (hpw (by unfold pqtW1; omega))
    (by simp [frame]; omega) hd (by simp [ppPowTime]; omega) ?_
  exact ⟨_, by simp [setLocal, pqtPw, hm], hseg, hso⟩


/-! ## Phase 2 -/

theorem pqt_phase2 {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    (a : SelectorArenaMenuAction) (c : PpConv) (x : PolyProdInst) (n m fr : ℕ)
    (hsp : (pqtLay a c n m fr).fe ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (h3 : (3 : ℤ) ≤ lim.word) :
    Ends lim P d (ppActLay a c) ⟨frame (pqtL0 x n fr ++ pqtPw a c n m), μ⟩ 120
      fun σ' => σ' = ⟨frame (pqtL2 a c x n m fr), μ⟩ := by
  have hfe : ((pqtLay a c n m fr).fe : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hsp) hsw
  simp only [pqtLay] at hfe
  push_cast at hfe
  have p1 : (0 : ℤ) ≤ (a.rows : ℤ) ^ n * (a.inner : ℤ) ^ n := by positivity
  have p2 : (0 : ℤ) ≤ (a.inner : ℤ) ^ n * (a.cols : ℤ) ^ n := by positivity
  have p3 : (0 : ℤ) ≤ (a.rows : ℤ) ^ n * (a.inner : ℤ) ^ n * (c.b : ℤ) ^ m := by positivity
  have p4 : (0 : ℤ) ≤ (a.inner : ℤ) ^ n * (a.cols : ℤ) ^ n * (c.b : ℤ) ^ m := by positivity
  have p5 : (0 : ℤ) ≤ (a.rank : ℤ) ^ n * ((2 * c.b - 1 : ℕ) : ℤ) ^ m := by positivity
  have q1 : (a.rows : ℤ) ^ n * (a.inner : ℤ) ^ n ≤ (a.rows : ℤ) ^ n * (a.inner : ℤ) ^ n * (c.b : ℤ) ^ m :=
    le_mul_of_one_le_right p1 (one_le_pow₀ (by have := c.two_le; omega))
  have q2 : (a.inner : ℤ) ^ n * (a.cols : ℤ) ^ n ≤ (a.inner : ℤ) ^ n * (a.cols : ℤ) ^ n * (c.b : ℤ) ^ m :=
    le_mul_of_one_le_right p2 (one_le_pow₀ (by have := c.two_le; omega))
  have r0 : (0 : ℤ) ≤ (a.rows : ℤ) ^ n := by positivity
  have r1 : (0 : ℤ) ≤ (a.inner : ℤ) ^ n := by positivity
  have r2 : (0 : ℤ) ≤ (a.cols : ℤ) ^ n := by positivity
  have r3 : (0 : ℤ) ≤ ((2 * c.b - 1 : ℕ) : ℤ) ^ m := by positivity
  refine Ends.block ⟨?_, ?_⟩ (by simp only [ppActLay, Stmt.blockCost, Expr.cost]; omega)
  · simp only [ppActLay, Stmt.BlockSafe, Stmt.after, Expr.Safe, Expr.val, Op.eval,
      update_frame_setLocal, pqtL0, pqtPw, List.cons_append, List.nil_append, setLocal, frame,
      List.getD_cons_succ, List.getD_cons_zero, abs_le]
    push_cast
    and_intros <;> first | trivial | omega
  · simp only [ppActLay, Stmt.after, Expr.val, Op.eval, update_frame_setLocal, pqtL0, pqtPw,
      List.cons_append, List.nil_append, setLocal, frame, List.getD_cons_succ,
      List.getD_cons_zero, pqtL2, pqtLay, PqtLay.toList, State.mk.injEq, and_true]
    push_cast
    congr 1

end Modular
end APSPResearch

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
# PP-NT: the act procedure, phase 3 (descriptor arrays and digit tables)
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp

/-! ## Frames with the scratch local 34 -/

theorem pqt_setLocal_append (L l : List ℤ) (j : ℕ) (z : ℤ) :
    setLocal (L ++ l) (L.length + j) z = L ++ setLocal l j z := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.length_cons, show L.length + 1 + j = (L.length + j) + 1 by omega, List.cons_append,
      setLocal, ih]
    rfl

theorem pqtL2_length (a : SelectorArenaMenuAction) (c : PpConv) (x : PolyProdInst) (n m fr : ℕ) :
    (pqtL2 a c x n m fr).length = 34 := by
  simp [pqtL2, pqtL0, pqtPw, PqtLay.toList]

theorem pqt_set34 (L : List ℤ) (hL : L.length = 34) (r : ℤ) : setLocal L 34 r = L ++ [r] := by
  have := pqt_setLocal_append L [] 0 r
  rw [hL, List.append_nil] at this
  simpa using this

theorem pqt_set34' (L : List ℤ) (hL : L.length = 34) (r r' : ℤ) :
    setLocal (L ++ [r]) 34 r' = L ++ [r'] := by
  have := pqt_setLocal_append L [r] 0 r'
  rw [hL] at this
  simpa using this

/-! ## Agreement outside a window -/

/-- `μ'` agrees with `μ` below `e` and from `pa` on. -/
def PqtAg (e pa : ℕ) (μ μ' : ℕ → ℤ) : Prop := ∀ z, z < e ∨ pa ≤ z → μ' z = μ z

theorem PqtAg.of_so {e pa dst sz : ℕ} {μ μ' : ℕ → ℤ} (h : SameOutside μ μ' dst sz) (he : e ≤ dst)
    (hp : dst + sz ≤ pa) : PqtAg e pa μ μ' := fun z hz => h z (by unfold Outside; omega)

theorem PqtAg.trans {e e' pa : ℕ} {μ μ' μ'' : ℕ → ℤ} (h : PqtAg e pa μ μ') (h' : PqtAg e' pa μ' μ'')
    (he : e ≤ e') : PqtAg e pa μ μ'' := fun z hz => (h' z (by omega)).trans (h z hz)

theorem PqtAg.fact {e pa b s : ℕ} {μ μ' : ℕ → ℤ} {f : ℕ → ℤ} (h : PqtAg e pa μ μ') (hb : b + s ≤ e)
    (hf : ∀ i < s, μ (b + i) = f i) : ∀ i < s, μ' (b + i) = f i := fun i hi => by
  rw [h (b + i) (by omega), hf i hi]

/-! ## Phase 3 -/

/-- The word need of one digit table. -/
def pqtDg (base mult coef n : ℕ) : ℕ :=
  (n + 1) * (base + 1) * (coef + 1) * (mult + 1) ^ (n + 1) * base ^ (n + 1)

def pqtW3 (a : SelectorArenaMenuAction) (c : PpConv) (n m : ℕ) : ℕ :=
  pqtDg a.rows (a.rows * a.inner) a.inner n + pqtDg a.inner (a.rows * a.inner) 1 n +
  pqtDg a.inner (a.inner * a.cols) a.cols n + pqtDg a.cols (a.inner * a.cols) 1 n +
  pqtDg a.rows (a.rows * a.cols) a.cols n + pqtDg a.cols (a.rows * a.cols) 1 n +
  pqtDg (2 * c.b - 1) c.b 1 m +
  (a.rows * a.inner + a.inner * a.cols + a.rows * a.cols + a.rank + c.b + 2 * (2 * c.b - 1) + 3)

def pqtT3 (a : SelectorArenaMenuAction) (c : PpConv) (n m : ℕ) : ℕ :=
  3 * (ppDescTime n m + 40) +
  (ppDigitTime a.rows n + ppDigitTime a.inner n + ppDigitTime a.inner n + ppDigitTime a.cols n +
    ppDigitTime a.rows n + ppDigitTime a.cols n + ppDigitTime (2 * c.b - 1) m + 7 * 40)

macro "pqt_args" : tactic => `(tactic| (refine ⟨?_, ?_⟩ <;>
  simp [List.forall_mem_cons, Expr.Safe, Expr.val, frame, pqtL2, pqtL0, pqtPw, PqtLay.toList,
    Op.eval, Limits.Addr, abs_le] <;> (try push_cast) <;> (try and_intros) <;> (try omega) <;> (try rfl)))

/-- The facts established by phase 3. -/
structure PqtTabFacts (a : SelectorArenaMenuAction) (c : PpConv) (n m fr : ℕ) (μ : ℕ → ℤ) :
    Prop where
  dL : ∀ i < 3 * (n + m), μ ((pqtLay a c n m fr).dL + i) =
    ppDescWord n (a.rows * a.inner) a.rank (fr + 2) c.b (2 * c.b - 1) (fr + ppOffTU a) i
  dR : ∀ i < 3 * (n + m), μ ((pqtLay a c n m fr).dR + i) =
    ppDescWord n (a.inner * a.cols) a.rank (fr + ppOffSV a) c.b (2 * c.b - 1) (fr + ppOffTV a c) i
  dO : ∀ i < 3 * (n + m), μ ((pqtLay a c n m fr).dO + i) =
    ppDescWord n a.rank (a.rows * a.cols) (fr + ppOffSW a) (2 * c.b - 1) (2 * c.b - 1)
      (fr + ppOffTW a c) i
  TIa : ∀ i < a.rows ^ n, μ ((pqtLay a c n m fr).TIa + i) = ppSpread a.rows (a.rows * a.inner) a.inner n i
  TKa : ∀ i < a.inner ^ n, μ ((pqtLay a c n m fr).TKa + i) = ppSpread a.inner (a.rows * a.inner) 1 n i
  TKb : ∀ i < a.inner ^ n, μ ((pqtLay a c n m fr).TKb + i) =
    ppSpread a.inner (a.inner * a.cols) a.cols n i
  TJb : ∀ i < a.cols ^ n, μ ((pqtLay a c n m fr).TJb + i) = ppSpread a.cols (a.inner * a.cols) 1 n i
  TI : ∀ i < a.rows ^ n, μ ((pqtLay a c n m fr).TI + i) = ppSpread a.rows (a.rows * a.cols) a.cols n i
  TJ : ∀ i < a.cols ^ n, μ ((pqtLay a c n m fr).TJ + i) = ppSpread a.cols (a.rows * a.cols) 1 n i
  col : ∀ i < (2 * c.b - 1) ^ m, μ ((pqtLay a c n m fr).col + i) = ppSpread (2 * c.b - 1) c.b 1 m i

set_option maxHeartbeats 1000000 in
theorem pqt_phase3 {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    (a : SelectorArenaMenuAction) (c : PpConv) (x : PolyProdInst) (n m fr : ℕ)
    (hDesc : P[10]? = some ppDescBody) (hDig : P[4]? = some ppDigitBody)
    (hdims : 2 ≤ a.rows ∧ 2 ≤ a.inner ∧ 2 ≤ a.cols ∧ 1 ≤ a.rank)
    (hW : ((pqtW3 a c n m : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : (pqtLay a c n m fr).fe ≤ lim.space)
    (hd : d < lim.depth) :
    Ends lim P d (ppActTab a c) ⟨frame (pqtL2 a c x n m fr), μ⟩ (pqtT3 a c n m)
      fun σ' => ∃ r μ', σ' = ⟨frame (pqtL2 a c x n m fr ++ [r]), μ'⟩ ∧
        PqtAg (pqtLay a c n m fr).dL (pqtLay a c n m fr).pa μ μ' ∧ PqtTabFacts a c n m fr μ' := by
  have hb := c.two_le
  obtain ⟨hr, hw, hcc, hR⟩ := hdims
  set y := pqtLay a c n m fr with hy
  have hle : ∀ z : ℕ, z ≤ pqtW3 a c n m → (z : ℤ) ≤ lim.word :=
    fun z h => le_trans (Nat.cast_le.2 h) hW
  have hlen := pqtL2_length a c x n m fr
  -- the layout, as natural-number equations
  have eR : y.dR = y.dL + 3 * (n + m) := rfl
  have eO : y.dO = y.dR + 3 * (n + m) := rfl
  have eIa : y.TIa = y.dO + 3 * (n + m) := rfl
  have eKa : y.TKa = y.TIa + a.rows ^ n := rfl
  have eKb : y.TKb = y.TKa + a.inner ^ n := rfl
  have eJb : y.TJb = y.TKb + a.inner ^ n := rfl
  have eI : y.TI = y.TJb + a.cols ^ n := rfl
  have eJ : y.TJ = y.TI + a.rows ^ n := rfl
  have ec : y.col = y.TJ + a.cols ^ n := rfl
  have epa : y.pa = y.col + (2 * c.b - 1) ^ m := rfl
  have hpafe : y.pa ≤ y.fe := by simp only [hy, pqtLay]; omega
  have hdL : y.dL = fr + ppOffEnd a c := rfl
  have hoff : 2 ≤ ppOffSV a ∧ ppOffSV a ≤ ppOffSW a ∧ ppOffSW a ≤ ppOffTU a ∧
      ppOffTU a ≤ ppOffTV a c ∧ ppOffTV a c ≤ ppOffTW a c ∧ ppOffTW a c ≤ ppOffEnd a c := by
    simp only [ppOffSV, ppOffSW, ppOffTU, ppOffTV, ppOffTW, ppOffEnd]; omega
  have hspw : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word :=
    fun z h => le_trans (Nat.cast_le.2 h) hsw
  have kfr := hspw (fr + ppOffEnd a c) (by omega)
  have kn := hspw (n + m) (by omega)
  have kt1 := hspw (fr + 2) (by omega)
  have kt2 := hspw (fr + ppOffSV a) (by omega)
  have kt3 := hspw (fr + ppOffSW a) (by omega)
  have kt4 := hspw (fr + ppOffTU a) (by omega)
  have kt5 := hspw (fr + ppOffTV a c) (by omega)
  have kt6 := hspw (fr + ppOffTW a c) (by omega)
  have kc1 := hle (a.rows * a.inner) (by unfold pqtW3; omega)
  have kc2 := hle (a.inner * a.cols) (by unfold pqtW3; omega)
  have kc3 := hle (a.rows * a.cols) (by unfold pqtW3; omega)
  have kc4 := hle a.rank (by unfold pqtW3; omega)
  have kc5 := hle c.b (by unfold pqtW3; omega)
  have kc6 := hle (2 * c.b - 1) (by unfold pqtW3; omega)
  have kc7 := hle a.rows (by unfold pqtW3; have : a.rows ≤ a.rows * a.inner := Nat.le_mul_of_pos_right _ (by omega); omega)
  have kc8 := hle a.inner (by unfold pqtW3; have : a.inner ≤ a.inner * a.cols := Nat.le_mul_of_pos_right _ (by omega); omega)
  have kc9 := hle a.cols (by unfold pqtW3; have : a.cols ≤ a.inner * a.cols := Nat.le_mul_of_pos_left _ (by omega); omega)
  have kc0 := hle 1 (by unfold pqtW3; omega)
  unfold ppActTab pqtT3
  refine Ends.callToThen (ppDesc_meets (d := d + 1) hDesc (μ := μ) (dst := y.dL) (n := n) (m := m) (X₁ := a.rows * a.inner) (R₁ := a.rank) (u₁ := fr + 2) (X₂ := c.b) (R₂ := 2 * c.b - 1) (u₂ := fr + ppOffTU a)
      (hle _ (by unfold pqtW3; omega)) (by assumption) (by assumption) hsw (by omega)) ?_
    (by pqt_args) hd (by simp only [Expr.cost, List.map, List.sum_cons, List.sum_nil]; omega)
  rintro r1 μ1 ⟨hG1, hso1⟩
  rw [pqt_set34 _ hlen]
  refine Ends.callToThen (ppDesc_meets (d := d + 1) hDesc (μ := μ1) (dst := y.dR) (n := n) (m := m) (X₁ := a.inner * a.cols) (R₁ := a.rank) (u₁ := fr + ppOffSV a) (X₂ := c.b) (R₂ := 2 * c.b - 1) (u₂ := fr + ppOffTV a c)
      (hle _ (by unfold pqtW3; omega)) (by assumption) (by assumption) hsw (by omega)) ?_
    (by pqt_args) hd (by simp only [Expr.cost, List.map, List.sum_cons, List.sum_nil]; omega)
  rintro r2 μ2 ⟨hG2, hso2⟩
  rw [pqt_set34' _ hlen]
  refine Ends.callToThen (ppDesc_meets (d := d + 1) hDesc (μ := μ2) (dst := y.dO) (n := n) (m := m) (X₁ := a.rank) (R₁ := a.rows * a.cols) (u₁ := fr + ppOffSW a) (X₂ := 2 * c.b - 1) (R₂ := 2 * c.b - 1) (u₂ := fr + ppOffTW a c)
      (hle _ (by unfold pqtW3; omega)) (by assumption) (by assumption) hsw (by omega)) ?_
    (by pqt_args) hd (by simp only [Expr.cost, List.map, List.sum_cons, List.sum_nil]; omega)
  rintro r3 μ3 ⟨hG3, hso3⟩
  rw [pqt_set34' _ hlen]
  refine Ends.callToThen (ppDigit_meets_done (d := d + 1) (p := 4) hDig (μ := μ3) (base := a.rows) (mult := a.rows * a.inner) (coef := a.inner) (n := n) (T := y.TIa)
      (by omega) (hle _ (by unfold pqtW3 pqtDg; omega)) hsw (by omega)) ?_
    (by pqt_args) hd (by simp only [Expr.cost, List.map, List.sum_cons, List.sum_nil]; omega)
  rintro r4 μ4 ⟨hG4, hso4⟩
  rw [pqt_set34' _ hlen]
  refine Ends.callToThen (ppDigit_meets_done (d := d + 1) (p := 4) hDig (μ := μ4) (base := a.inner) (mult := a.rows * a.inner) (coef := 1) (n := n) (T := y.TKa)
      (by omega) (hle _ (by unfold pqtW3 pqtDg; omega)) hsw (by omega)) ?_
    (by pqt_args) hd (by simp only [Expr.cost, List.map, List.sum_cons, List.sum_nil]; omega)
  rintro r5 μ5 ⟨hG5, hso5⟩
  rw [pqt_set34' _ hlen]
  refine Ends.callToThen (ppDigit_meets_done (d := d + 1) (p := 4) hDig (μ := μ5) (base := a.inner) (mult := a.inner * a.cols) (coef := a.cols) (n := n) (T := y.TKb)
      (by omega) (hle _ (by unfold pqtW3 pqtDg; omega)) hsw (by omega)) ?_
    (by pqt_args) hd (by simp only [Expr.cost, List.map, List.sum_cons, List.sum_nil]; omega)
  rintro r6 μ6 ⟨hG6, hso6⟩
  rw [pqt_set34' _ hlen]
  refine Ends.callToThen (ppDigit_meets_done (d := d + 1) (p := 4) hDig (μ := μ6) (base := a.cols) (mult := a.inner * a.cols) (coef := 1) (n := n) (T := y.TJb)
      (by omega) (hle _ (by unfold pqtW3 pqtDg; omega)) hsw (by omega)) ?_
    (by pqt_args) hd (by simp only [Expr.cost, List.map, List.sum_cons, List.sum_nil]; omega)
  rintro r7 μ7 ⟨hG7, hso7⟩
  rw [pqt_set34' _ hlen]
  refine Ends.callToThen (ppDigit_meets_done (d := d + 1) (p := 4) hDig (μ := μ7) (base := a.rows) (mult := a.rows * a.cols) (coef := a.cols) (n := n) (T := y.TI)
      (by omega) (hle _ (by unfold pqtW3 pqtDg; omega)) hsw (by omega)) ?_
    (by pqt_args) hd (by simp only [Expr.cost, List.map, List.sum_cons, List.sum_nil]; omega)
  rintro r8 μ8 ⟨hG8, hso8⟩
  rw [pqt_set34' _ hlen]
  refine Ends.callToThen (ppDigit_meets_done (d := d + 1) (p := 4) hDig (μ := μ8) (base := a.cols) (mult := a.rows * a.cols) (coef := 1) (n := n) (T := y.TJ)
      (by omega) (hle _ (by unfold pqtW3 pqtDg; omega)) hsw (by omega)) ?_
    (by pqt_args) hd (by simp only [Expr.cost, List.map, List.sum_cons, List.sum_nil]; omega)
  rintro r9 μ9 ⟨hG9, hso9⟩
  rw [pqt_set34' _ hlen]
  refine Ends.callTo (ppDigit_meets_done (d := d + 1) (p := 4) hDig (μ := μ9) (base := 2 * c.b - 1) (mult := c.b) (coef := 1) (n := m) (T := y.col)
      (by omega) (hle _ (by unfold pqtW3 pqtDg; omega)) hsw (by omega)) ?_
    (by pqt_args) hd (by simp only [Expr.cost, List.map, List.sum_cons, List.sum_nil]; omega)
  rintro r10 μ10 ⟨hG10, hso10⟩
  rw [pqt_set34' _ hlen]
  clear_value y
  have A10 : PqtAg y.col y.pa μ9 μ10 := PqtAg.of_so hso10 le_rfl (by omega)
  have A9 : PqtAg y.TJ y.pa μ8 μ10 := (PqtAg.of_so hso9 le_rfl (by omega)).trans A10 (by omega)
  have A8 : PqtAg y.TI y.pa μ7 μ10 := (PqtAg.of_so hso8 le_rfl (by omega)).trans A9 (by omega)
  have A7 : PqtAg y.TJb y.pa μ6 μ10 := (PqtAg.of_so hso7 le_rfl (by omega)).trans A8 (by omega)
  have A6 : PqtAg y.TKb y.pa μ5 μ10 := (PqtAg.of_so hso6 le_rfl (by omega)).trans A7 (by omega)
  have A5 : PqtAg y.TKa y.pa μ4 μ10 := (PqtAg.of_so hso5 le_rfl (by omega)).trans A6 (by omega)
  have A4 : PqtAg y.TIa y.pa μ3 μ10 := (PqtAg.of_so hso4 le_rfl (by omega)).trans A5 (by omega)
  have A3 : PqtAg y.dO y.pa μ2 μ10 := (PqtAg.of_so hso3 le_rfl (by omega)).trans A4 (by omega)
  have A2 : PqtAg y.dR y.pa μ1 μ10 := (PqtAg.of_so hso2 le_rfl (by omega)).trans A3 (by omega)
  have A1 : PqtAg y.dL y.pa μ μ10 := (PqtAg.of_so hso1 le_rfl (by omega)).trans A2 (by omega)
  have F1 := A2.fact (by omega) hG1
  have F2 := A3.fact (by omega) hG2
  have F3 := A4.fact (by omega) hG3
  have F4 := A5.fact (by omega) hG4
  have F5 := A6.fact (by omega) hG5
  have F6 := A7.fact (by omega) hG6
  have F7 := A8.fact (by omega) hG7
  have F8 := A9.fact (by omega) hG8
  have F9 := A10.fact (by omega) hG9
  subst hy
  exact ⟨r10, μ10, rfl, A1, ⟨F1, F2, F3, F4, F5, F6, F7, F8, F9, hG10⟩⟩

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
# PP-NT: helper facts for phase 4 (tables, injectivity, value bounds)
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp Finset

/-! ## The installed tables -/

theorem ppMatOf_len (R X : ℕ) (f : ℕ → ℕ → ℤ) : (ppMatOf R X f).M.length = R * X := by
  simp [ppMatOf]

theorem pqt_selU_len (a : SelectorArenaMenuAction) :
    (ppSelU a).M.length = (ppSelU a).R * (ppSelU a).X := ppMatOf_len _ _ _
theorem pqt_selV_len (a : SelectorArenaMenuAction) :
    (ppSelV a).M.length = (ppSelV a).R * (ppSelV a).X := ppMatOf_len _ _ _
theorem pqt_selW_len (a : SelectorArenaMenuAction) :
    (ppSelW a).M.length = (ppSelW a).R * (ppSelW a).X := ppMatOf_len _ _ _
theorem pqt_Um_len (c : PpConv) : c.Um.M.length = c.Um.R * c.Um.X := ppMatOf_len _ _ _
theorem pqt_Vm_len (c : PpConv) : c.Vm.M.length = c.Vm.R * c.Vm.X := ppMatOf_len _ _ _
theorem pqt_Wm_len (c : PpConv) : c.Wm.M.length = c.Wm.R * c.Wm.X := ppMatOf_len _ _ _

/-- The six tables, split out of the installed word list. -/
theorem pqt_words_seg {μ : ℕ → ℤ} {a : SelectorArenaMenuAction} {c : PpConv} {fr : ℕ}
    (h : Seg μ (fr + 2) (ppWords a c)) :
    Seg μ (fr + 2) (ppSelU a).M ∧ Seg μ (fr + ppOffSV a) (ppSelV a).M ∧
    Seg μ (fr + ppOffSW a) (ppSelW a).M ∧ Seg μ (fr + ppOffTU a) c.Um.M ∧
    Seg μ (fr + ppOffTV a c) c.Vm.M ∧ Seg μ (fr + ppOffTW a c) c.Wm.M := by
  unfold ppWords at h
  simp only [seg_append, List.length_append] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [ppOffSV, Nat.add_assoc] using h2
  · simpa [ppOffSW, ppOffSV, Nat.add_assoc] using h3
  · simpa [ppOffTU, ppOffSW, ppOffSV, Nat.add_assoc] using h4
  · simpa [ppOffTV, ppOffTU, ppOffSW, ppOffSV, Nat.add_assoc] using h5
  · simpa [ppOffTW, ppOffTV, ppOffTU, ppOffSW, ppOffSV, Nat.add_assoc] using h6

theorem pqt_tables_rep {μ : ℕ → ℤ} {A₁ A₂ : PpMat} {u₁ u₂ : ℕ} (n m : ℕ)
    (h1 : Seg μ u₁ A₁.M) (h1l : A₁.M.length = A₁.R * A₁.X)
    (h2 : Seg μ u₂ A₂.M) (h2l : A₂.M.length = A₂.R * A₂.X) :
    PpTables μ (List.replicate n A₁ ++ List.replicate m A₂)
      (List.replicate n u₁ ++ List.replicate m u₂) := by
  refine ⟨by simp, fun l h h' => ?_⟩
  by_cases hl : l < n
  · rw [List.getElem_append_left (by simpa using hl), List.getElem_append_left (by simpa using hl)]
    simp only [List.getElem_replicate]
    exact ⟨h1, h1l⟩
  · rw [List.getElem_append_right (by simpa using hl), List.getElem_append_right (by simpa using hl)]
    simp only [List.getElem_replicate]
    exact ⟨h2, h2l⟩

/-! ## Entry bound of the tables -/

/-- An entry bound for all tables of an action and the Toom formula. -/
def pqtBt (a : SelectorArenaMenuAction) (c : PpConv) : ℕ := ((ppWords a c).map Int.natAbs).sum + 1

theorem pqt_word_le {a : SelectorArenaMenuAction} {c : PpConv} {z : ℤ} (hz : z ∈ ppWords a c) :
    |z| ≤ (pqtBt a c : ℤ) := by
  have : z.natAbs ≤ ((ppWords a c).map Int.natAbs).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨z, hz, rfl⟩)
  rw [Int.abs_eq_natAbs]; unfold pqtBt
  have h2 : ((z.natAbs : ℕ) : ℤ) ≤ (((ppWords a c).map Int.natAbs).sum : ℕ) := by exact_mod_cast this
  push_cast [-Nat.cast_list_sum] at h2 ⊢
  omega

theorem pqt_get_le {A : PpMat} {B : ℤ} (h : ∀ z ∈ A.M, |z| ≤ B) (hB : 0 ≤ B) (r x : ℕ) :
    |A.get r x| ≤ B := by
  unfold PpMat.get
  split_ifs
  · rw [List.getD_eq_getElem?_getD]
    cases hg : A.M[r * A.X + x]? with
    | none => simpa using hB
    | some z => exact h z (List.mem_of_getElem? hg)
  · simpa using hB

theorem pqt_mats_le (a : SelectorArenaMenuAction) (c : PpConv) :
    ∀ A ∈ [ppSelU a, ppSelV a, ppSelW a, c.Um, c.Vm, c.Wm], ∀ r x, |A.get r x| ≤ (pqtBt a c : ℤ) := by
  intro A hA r x
  refine pqt_get_le (fun z hz => pqt_word_le ?_) (by positivity) r x
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
  unfold ppWords
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hz]

/-! ## Scatter: placement facts -/

theorem pqt_fit {P Q n d₁ d₂ L bm : ℕ} (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hL : L ≤ bm) :
    ∀ i < d₁, ∀ k < d₂, ∀ e < L,
      (ppSpread P (P * Q) Q n i + ppSpread Q (P * Q) 1 n k) * bm + e < P ^ n * Q ^ n * bm := by
  intro i _ k _ e he
  rw [← mul_pow P Q n]
  exact ppPosLt (ppPair_lt hP hQ i k) he hL

theorem pqt_inj {P Q n d₁ d₂ L bm : ℕ} (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hL : L ≤ bm)
    (h1 : d₁ ≤ P ^ n) (h2 : d₂ ≤ Q ^ n) :
    ∀ i < d₁, ∀ k < d₂, ∀ e < L, ∀ i' < d₁, ∀ k' < d₂, ∀ e' < L,
      (ppSpread P (P * Q) Q n i + ppSpread Q (P * Q) 1 n k) * bm + e =
        (ppSpread P (P * Q) Q n i' + ppSpread Q (P * Q) 1 n k') * bm + e' →
      i = i' ∧ k = k' ∧ e = e' := by
  intro i hi k hk e he i' hi' k' hk' e' he' heq
  have hb : 0 < bm := by omega
  have hdiv := congrArg (· / bm) heq
  have hmod := congrArg (· % bm) heq
  try dsimp only at hdiv hmod
  rw [ppPairDiv (by omega), ppPairDiv (by omega)] at hdiv
  rw [ppPairMod (by omega), ppPairMod (by omega)] at hmod
  have hdig : ∀ l < n, i / P ^ l % P = i' / P ^ l % P ∧ k / Q ^ l % Q = k' / Q ^ l % Q := by
    intro l hl
    have := ppPair_digit hP hQ i k l hl
    rw [hdiv, ppPair_digit hP hQ i' k' l hl] at this
    have a1 : k / Q ^ l % Q < Q := ppDigit_lt hQ
    have a2 : k' / Q ^ l % Q < Q := ppDigit_lt hQ
    have e1 := congrArg (· / Q) this
    have e2 := congrArg (· % Q) this
    try dsimp only at e1 e2
    rw [ppPairDiv a1, ppPairDiv a2] at e1
    rw [ppPairMod a1, ppPairMod a2] at e2
    exact ⟨e1.symm, e2.symm⟩
  refine ⟨(ppDig_eq_iff (by omega) (by omega)).1 fun l hl => (hdig l hl).1,
    (ppDig_eq_iff (by omega) (by omega)).1 fun l hl => (hdig l hl).2, hmod⟩

/-! ## Value bounds -/

theorem pqt_scatter_abs (d₁ d₂ L : ℕ) (TI TK : ℕ → ℕ) (bm : ℕ) (src : ℕ → ℤ) (B : ℕ)
    (hB : ∀ t < d₁ * d₂ * L, |src t| ≤ B) (y : ℕ) :
    |ppScatter d₁ d₂ L TI TK bm src y| ≤ ((d₁ * d₂ * L * B : ℕ) : ℤ) := by
  unfold ppScatter
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i ∈ range d₁, |∑ k ∈ range d₂, ∑ e ∈ range L,
      if y = (TI i + TK k) * bm + e then src ((i * d₂ + k) * L + e) else 0| ≤ ((d₂ * L * B : ℕ) : ℤ) := by
    intro i hi
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ k ∈ range d₂, |∑ e ∈ range L,
        if y = (TI i + TK k) * bm + e then src ((i * d₂ + k) * L + e) else 0| ≤ ((L * B : ℕ) : ℤ) := by
      intro k hk
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ e ∈ range L, |if y = (TI i + TK k) * bm + e then src ((i * d₂ + k) * L + e) else 0|
          ≤ (B : ℤ) := by
        intro e he
        split_ifs
        · refine hB _ ?_
          have := mem_range.1 hi; have := mem_range.1 hk; have := mem_range.1 he
          have : (i * d₂ + k) * L + e < (i * d₂ + k + 1) * L := by nlinarith
          have : (i * d₂ + k + 1) * L ≤ d₁ * d₂ * L := Nat.mul_le_mul_right _ (by nlinarith)
          omega
        · simp
      refine (sum_le_sum this).trans ?_
      simp
    refine (sum_le_sum this).trans ?_
    simp [mul_assoc]
  refine (sum_le_sum this).trans ?_
  simp [mul_assoc]

theorem pqt_gather_abs (TI TJ col : ℕ → ℕ) (Fm : ℕ) (res : ℕ → ℤ) (B rsz : ℕ)
    (hB : ∀ y < rsz, |res y| ≤ B) (i j e : ℕ) (hfit : (TI i + TJ j) * Fm + Fm ≤ rsz) :
    |ppGather TI TJ col Fm res i j e| ≤ ((Fm * B : ℕ) : ℤ) := by
  unfold ppGather
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ g ∈ range Fm, |if col g = e then res ((TI i + TJ j) * Fm + g) else 0| ≤ (B : ℤ) := by
    intro g hg
    split_ifs
    · exact hB _ (by have := mem_range.1 hg; omega)
    · simp
  refine (sum_le_sum this).trans ?_
  simp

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
# PP-NT: shapes of the level lists and congruence lemmas
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp Finset

/-! ## Sizes of replicated level lists -/

theorem pqt_Rs_rep (A₁ A₂ : PpMat) (n m : ℕ) :
    ppRs (List.replicate n A₁ ++ List.replicate m A₂) = A₁.R ^ n * A₂.R ^ m := by
  simp [ppRs, List.map_append, List.map_replicate, List.prod_append, List.prod_replicate]

theorem pqt_Xs_rep (A₁ A₂ : PpMat) (n m : ℕ) :
    ppXs (List.replicate n A₁ ++ List.replicate m A₂) = A₁.X ^ n * A₂.X ^ m := by
  simp [ppXs, List.map_append, List.map_replicate, List.prod_append, List.prod_replicate]

theorem pqt_stage_le (As : List PpMat) (j : ℕ) :
    ppStageSize As j ≤ (As.map fun A => max A.R A.X).prod := by
  induction As generalizing j with
  | nil => cases j <;> simp [ppStageSize, ppRs, ppXs]
  | cons A As ih =>
    cases j with
    | zero =>
      have := ih 0
      simp only [ppStageSize, List.take_zero, List.drop_zero, ppRs, ppXs, List.map_nil,
        List.prod_nil, one_mul, List.map_cons, List.prod_cons] at this ⊢
      exact Nat.mul_le_mul (le_max_right _ _) this
    | succ j =>
      have := ih j
      simp only [ppStageSize, List.take_succ_cons, List.drop_succ_cons, ppRs, ppXs,
        List.map_cons, List.prod_cons] at this ⊢
      rw [mul_assoc]
      exact Nat.mul_le_mul (le_max_left _ _) this

theorem pqt_stage_rep (A₁ A₂ : PpMat) (n m K₁ K₂ j : ℕ) (h1 : A₁.R ≤ K₁ ∧ A₁.X ≤ K₁)
    (h2 : A₂.R ≤ K₂ ∧ A₂.X ≤ K₂) :
    ppStageSize (List.replicate n A₁ ++ List.replicate m A₂) j ≤ K₁ ^ n * K₂ ^ m := by
  refine (pqt_stage_le _ j).trans ?_
  simp only [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (max_le h1.1 h1.2) _)
    (Nat.pow_le_pow_left (max_le h2.1 h2.2) _)

theorem pqt_tabb_rep {A₁ A₂ : PpMat} {u₁ u₂ F n m : ℕ} (h1 : u₁ + A₁.R * A₁.X ≤ F)
    (h2 : u₂ + A₂.R * A₂.X ≤ F) :
    ∀ l (h : l < (List.replicate n A₁ ++ List.replicate m A₂).length)
      (h' : l < (List.replicate n u₁ ++ List.replicate m u₂).length),
      (List.replicate n u₁ ++ List.replicate m u₂)[l] +
        (List.replicate n A₁ ++ List.replicate m A₂)[l].R *
          (List.replicate n A₁ ++ List.replicate m A₂)[l].X ≤ F := by
  intro l h h'
  by_cases hl : l < n
  · rw [List.getElem_append_left (by simpa using hl), List.getElem_append_left (by simpa using hl)]
    simpa using h1
  · rw [List.getElem_append_right (by simpa using hl), List.getElem_append_right (by simpa using hl)]
    simpa using h2

theorem pqt_mem_rep {A₁ A₂ A : PpMat} {n m : ℕ} (h : A ∈ List.replicate n A₁ ++ List.replicate m A₂) :
    A = A₁ ∨ A = A₂ := by
  simp only [List.mem_append, List.mem_replicate] at h
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ## Congruence -/

theorem pqt_apply_congr (As : List PpMat) {v w : ℕ → ℤ} (h : ∀ x < ppXs As, v x = w x) (r : ℕ) :
    ppApply As v r = ppApply As w r :=
  sum_congr rfl fun x hx => by rw [h x (mem_range.1 hx)]

theorem pqt_evalOut_congr (Ls Rs Os : List PpMat) {a a' b b' : ℕ → ℤ}
    (ha : ∀ x < ppXs Ls, a x = a' x) (hb : ∀ x < ppXs Rs, b x = b' x) (z : ℕ) :
    ppEvalOut Ls Rs Os a b z = ppEvalOut Ls Rs Os a' b' z := by
  unfold ppEvalOut
  congr 1
  funext t
  rw [pqt_apply_congr Ls ha, pqt_apply_congr Rs hb]

theorem pqt_scatter_congr (d₁ d₂ L : ℕ) (TI TK : ℕ → ℕ) (bm : ℕ) {s s' : ℕ → ℤ}
    (h : ∀ t < d₁ * d₂ * L, s t = s' t) (y : ℕ) :
    ppScatter d₁ d₂ L TI TK bm s y = ppScatter d₁ d₂ L TI TK bm s' y := by
  unfold ppScatter
  refine sum_congr rfl fun i hi => sum_congr rfl fun k hk => sum_congr rfl fun e he => ?_
  have := mem_range.1 hi; have := mem_range.1 hk; have := mem_range.1 he
  have h1 : (i * d₂ + k) * L + e < (i * d₂ + k + 1) * L := by nlinarith
  have h2 : (i * d₂ + k + 1) * L ≤ d₁ * d₂ * L := Nat.mul_le_mul_right _ (by nlinarith)
  rw [h _ (by omega)]

theorem pqt_gather_congr (TI TJ col : ℕ → ℕ) (Fm : ℕ) {r r' : ℕ → ℤ} (rsz i j e : ℕ)
    (hfit : (TI i + TJ j) * Fm + Fm ≤ rsz) (h : ∀ y < rsz, r y = r' y) :
    ppGather TI TJ col Fm r i j e = ppGather TI TJ col Fm r' i j e := by
  unfold ppGather
  refine sum_congr rfl fun g hg => ?_
  rw [h _ (by have := mem_range.1 hg; omega)]

/-! ## The output words -/

theorem pqt_out_seg {μ : ℕ → ℤ} (x : PolyProdInst)
    (h : ∀ i < x.d₁, ∀ j < x.d₃, ∀ e < 2 * x.L - 1,
      μ (x.c + (i * x.d₃ + j) * (2 * x.L - 1) + e) = polyProdCoeff x i j e) :
    Seg μ x.c (polyProdList x) := by
  intro t ht
  simp only [polyProdList, List.length_map, List.length_range] at ht
  simp only [polyProdList, List.getElem_map, List.getElem_range]
  set E := 2 * x.L - 1
  have hE : 0 < E := by
    rcases Nat.eq_zero_or_pos E with h0 | h0
    · rw [h0, mul_zero] at ht; omega
    · exact h0
  have hd3 : 0 < x.d₃ := by
    rcases Nat.eq_zero_or_pos x.d₃ with h0 | h0
    · rw [h0, mul_zero, zero_mul] at ht; omega
    · exact h0
  have hq : t / E < x.d₁ * x.d₃ := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ht)
  have := h (t / E / x.d₃) (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hq)) (t / E % x.d₃)
    (Nat.mod_lt _ hd3) (t % E) (Nat.mod_lt _ hE)
  rw [← this, Nat.div_add_mod' (t / E) x.d₃, Nat.add_assoc, Nat.div_add_mod' t E]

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
# IP-N: per-level stage bounds of the Kronecker evaluator

`ppStage_abs_le` with one bound per level: stage `j` is bounded by
`Π_{l<j} (X_l · bt_l) · V`.  Used with three kinds of levels (entry formula, trivial formula,
Toom), whose bases differ.
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp Finset

/-- The per-level growth factor. -/
def ipnBeta (bt : PpMat → ℕ) (As : List PpMat) : ℕ := (As.map fun A => A.X * bt A).prod

theorem ipnBeta_take_succ (bt : PpMat → ℕ) (As : List PpMat) (j : ℕ) (hj : j < As.length) :
    ipnBeta bt (As.take (j + 1)) = ipnBeta bt (As.take j) * (As[j].X * bt As[j]) := by
  rw [List.take_succ_eq_append_getElem hj]
  simp only [ipnBeta, List.map_append, List.map_cons, List.map_nil, List.prod_append,
    List.prod_cons, List.prod_nil, mul_one]

theorem ipnStage_abs_le (As : List PpMat) (hpos : ∀ A ∈ As, 1 ≤ A.R ∧ 1 ≤ A.X)
    (bt : PpMat → ℕ) (hbt : ∀ A ∈ As, ∀ r x, |A.get r x| ≤ bt A) (v : ℕ → ℤ) (V : ℕ)
    (hv : ∀ i < ppXs As, |v i| ≤ V) :
    ∀ j ≤ As.length, ∀ i < ppStageSize As j,
      |ppStage As j v i| ≤ ((ipnBeta bt (As.take j) * V : ℕ) : ℤ) := by
  obtain ⟨h0, hstep, -⟩ := ppStage_spec_done As hpos v
  intro j
  induction j with
  | zero =>
    intro _ i hi
    have : i < ppXs As := by simpa [ppStageSize] using hi
    rw [h0 i this]; simpa [ipnBeta] using hv i this
  | succ j ih =>
    intro hj i hi
    have hjl : j < As.length := by omega
    rw [← hstep j hjl i hi, ipnBeta_take_succ bt As j hjl]
    set A := As[j]
    set Q := ppXs (As.drop (j + 1))
    set Bj := ipnBeta bt (As.take j)
    have hA := hpos A (List.getElem_mem hjl)
    have hQ : 0 < Q := ppXs_pos _ fun D hD => hpos D (List.mem_of_mem_drop hD)
    have htake : As.take (j + 1) = As.take j ++ [A] := List.take_succ_eq_append_getElem hjl
    have hdrop : As.drop j = A :: As.drop (j + 1) := List.drop_eq_getElem_cons hjl
    have hsz : ppStageSize As j = ppRs (As.take j) * (A.X * Q) := by
      simp only [ppStageSize, hdrop, ppXs_cons]; rfl
    have hsz1 : ppStageSize As (j + 1) = ppRs (As.take j) * A.R * Q := by
      simp only [ppStageSize, htake, ppRs_append, ppRs_cons, ppRs_nil, mul_one]; rfl
    unfold ppModeOut
    have hbound : ∀ x ∈ range A.X, |A.get (i / Q % A.R) x *
        ppStage As j v ((i / Q / A.R * A.X + x) * Q + i % Q)| ≤ ((bt A * (Bj * V) : ℕ) : ℤ) := by
      intro x hx
      have hxA : x < A.X := mem_range.1 hx
      have hidx : (i / Q / A.R * A.X + x) * Q + i % Q < ppStageSize As j := by
        rw [hsz]
        have h1 : i / Q / A.R < ppRs (As.take j) := by
          rw [hsz1] at hi
          apply Nat.div_lt_of_lt_mul; apply Nat.div_lt_of_lt_mul
          calc i < ppRs (As.take j) * A.R * Q := hi
            _ = Q * (A.R * ppRs (As.take j)) := by ring
        have h2 : i / Q / A.R * A.X + x < ppRs (As.take j) * A.X := by
          calc i / Q / A.R * A.X + x < i / Q / A.R * A.X + A.X := by omega
            _ = (i / Q / A.R + 1) * A.X := by ring
            _ ≤ ppRs (As.take j) * A.X := Nat.mul_le_mul_right _ h1
        have h3 : i % Q < Q := Nat.mod_lt _ hQ
        calc (i / Q / A.R * A.X + x) * Q + i % Q < (i / Q / A.R * A.X + x) * Q + Q := by omega
          _ = (i / Q / A.R * A.X + x + 1) * Q := by ring
          _ ≤ ppRs (As.take j) * A.X * Q := Nat.mul_le_mul_right _ h2
          _ = _ := by ring
      rw [abs_mul]
      push_cast
      exact mul_le_mul (hbt A (List.getElem_mem hjl) _ _) (by exact_mod_cast ih (by omega) _ hidx)
        (abs_nonneg _) (by positivity)
    calc |∑ x ∈ range A.X, A.get (i / Q % A.R) x *
          ppStage As j v ((i / Q / A.R * A.X + x) * Q + i % Q)|
        ≤ ∑ x ∈ range A.X, |A.get (i / Q % A.R) x *
          ppStage As j v ((i / Q / A.R * A.X + x) * Q + i % Q)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ range A.X, ((bt A * (Bj * V) : ℕ) : ℤ) := sum_le_sum hbound
      _ = ((A.X * (bt A * (Bj * V)) : ℕ) : ℤ) := by simp
      _ = (((Bj * (A.X * bt A)) * V : ℕ) : ℤ) := by push_cast; ring

theorem ipnApply_abs_le (As : List PpMat) (hpos : ∀ A ∈ As, 1 ≤ A.R ∧ 1 ≤ A.X)
    (bt : PpMat → ℕ) (hbt : ∀ A ∈ As, ∀ r x, |A.get r x| ≤ bt A) (v : ℕ → ℤ) (V : ℕ)
    (hv : ∀ i < ppXs As, |v i| ≤ V) :
    ∀ i < ppRs As, |ppApply As v i| ≤ ((ipnBeta bt As * V : ℕ) : ℤ) := by
  intro i hi
  obtain ⟨-, -, hlast⟩ := ppStage_spec_done As hpos v
  rw [← hlast i hi]
  have := ipnStage_abs_le As hpos bt hbt v V hv _ le_rfl i (by simpa [ppStageSize] using hi)
  simpa using this

theorem ipnBeta_take_le (bt : PpMat → ℕ) (As : List PpMat) (h : ∀ A ∈ As, 1 ≤ A.X * bt A) (j : ℕ) :
    ipnBeta bt (As.take j) ≤ ipnBeta bt As := by
  induction As generalizing j with
  | nil => simp [ipnBeta]
  | cons A As ih =>
    cases j with
    | zero =>
      simp only [List.take_zero, ipnBeta, List.map_nil, List.prod_nil]
      exact Nat.one_le_iff_ne_zero.2 (List.prod_ne_zero (by
        simp only [List.mem_map, not_exists, not_and]
        intro B hB e; have := h B hB; omega))
    | succ j =>
      simp only [List.take_succ_cons, ipnBeta, List.map_cons, List.prod_cons]
      exact Nat.mul_le_mul_left _ (ih (fun B hB => h B (List.mem_cons_of_mem _ hB)) j)


/-- Entry bound of a matrix from its words. -/
def ipnMB (A : PpMat) : ℕ := (A.M.map Int.natAbs).sum + 1

theorem ipnMB_get (A : PpMat) (r x : ℕ) : |A.get r x| ≤ (ipnMB A : ℤ) := by
  unfold PpMat.get ipnMB
  split_ifs
  · rw [List.getD_eq_getElem?_getD]
    rcases h : A.M[r * A.X + x]? with _ | z
    · simp only [Option.getD_none, abs_zero]; positivity
    · have hz := List.mem_of_getElem? h
      have : z.natAbs ≤ (A.M.map Int.natAbs).sum := List.le_sum_of_mem (List.mem_map.2 ⟨z, hz, rfl⟩)
      simp only [Option.getD_some]
      rw [Int.abs_eq_natAbs]
      push_cast [-Nat.cast_list_sum]
      have h2 : ((z.natAbs : ℕ) : ℤ) ≤ (((A.M.map Int.natAbs).sum : ℕ) : ℤ) := by exact_mod_cast this
      push_cast [-Nat.cast_list_sum] at h2
      linarith
  · simp only [abs_zero]; positivity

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
# W13: the b′ block expansion (`ModSr2IncBlock`)

This file makes the floors exact.

* `sr2ibRates a`, `sr2ibDen`, `Sr2ibExactL`: a fixed base `M` clearing all denominators makes
  every `M·ℓ` a natural number (`sr2ibExact_of_dvd`, `sr2ib_floor_eq`).
* `sr2ib_dims1_mul`, `sr2ib_mixDims_single`: with exact floors, `m` copies of a factor at base `M`
  are *exactly* one block at scale `m·M` (`ShareDims.ofAxes a (m*M) = (ofAxes a M)^m`); dense
  factors (`C_i = 1`, unnormalized axes) likewise.
* `sr2ibBp D lam b`: the enlarged block length `b′`, `b + lam·log₂ b` rounded up to a multiple of
  `D`; with `D = M·Q` and `C.den ∣ Q` the copy count `m = b′C/M` is a natural number
  (`sr2ibMult_spec`), positive for `C > 0`.
* `sr2ib_price_scale`: price of the `m` copies times `M` is `b′·C·P`.
* `sr2ib_capacity_nat`: a positive rate `ρ` with `lam·C·ρ ≥ 2κ+1` absorbs `κ` extra
  `log₂ b`-bit fields (the neighbor ordinal, floors, orbit slack): `2^{⌈bCρ⌉}·b^κ ≤ 2^{b′Cρ}`.
* `sr2ib_overhead_small`: `lam·log₂ b + D ≤ δ·b` for large `b`, so `b′ ≤ (1+δ)·b`
  (`sr2ibBp_le_mul`); the same bound pays any excess tiled on a zero-rate wire
  (`O(log b)` bits per block).

Everything here is pure arithmetic about the existing interface; no RAM.
-/

namespace APSPResearch
namespace Modular

open Finset

/-! ## 1. Exact floors -/

/-- The five non-trivial normalized lengths `(w−m, l−r, r−d, m, d)` of `ShareDims.ofAxes`
(the sixth, `BC`, has length `1`). -/
def sr2ibRates (a : IncAxes) : List ℚ := [a.w - a.m, a.l - a.r, a.r - a.d, a.m, a.d]

/-- The lengths of a factor: sparse `sr2ibRates`, dense `(c, w, l)` (`BC, AB, AC`). -/
def sr2ibFactorRates : IncFactor → List ℚ
  | .sparse a _ => sr2ibRates a
  | .dense l w c _ => [c, w, l]

/-- A common denominator of a list of rationals (`lcm` of the denominators). -/
def sr2ibDen : List ℚ → ℕ
  | [] => 1
  | q :: qs => Nat.lcm q.den (sr2ibDen qs)

theorem sr2ibDen_pos : ∀ qs : List ℚ, 0 < sr2ibDen qs
  | [] => Nat.one_pos
  | q :: qs => Nat.lcm_pos q.den_pos (sr2ibDen_pos qs)

theorem sr2ibDen_dvd : ∀ {qs : List ℚ} {q : ℚ}, q ∈ qs → q.den ∣ sr2ibDen qs
  | [], _, h => by simp at h
  | p :: qs, q, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.dvd_lcm_left _ _
    · exact (sr2ibDen_dvd h).trans (Nat.dvd_lcm_right _ _)


/-- Every length of `qs` is a natural number at base `M`. -/
def Sr2ibExactL (qs : List ℚ) (M : ℕ) : Prop :=
  ∀ q ∈ qs, ((⌊(M : ℚ) * q⌋₊ : ℕ) : ℚ) = (M : ℚ) * q

/-- Exact floors for sparse axes. -/
def Sr2ibExact (a : IncAxes) (M : ℕ) : Prop := Sr2ibExactL (sr2ibRates a) M

/-- Exact floors for a factor. -/
def Sr2ibFactorExact (f : IncFactor) (M : ℕ) : Prop := Sr2ibExactL (sr2ibFactorRates f) M

/-- A nonnegative rational times a multiple of its denominator is a natural number. -/
theorem sr2ib_mul_nat {q : ℚ} (hq : 0 ≤ q) {M : ℕ} (hM : q.den ∣ M) :
    ((⌊(M : ℚ) * q⌋₊ : ℕ) : ℚ) = (M : ℚ) * q := by
  obtain ⟨j, rfl⟩ := hM
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hval : ((q.den * j : ℕ) : ℚ) * q = ((j * q.num.toNat : ℕ) : ℚ) := by
    have h1 : (q : ℚ) * q.den = q.num := Rat.mul_den_eq_num q
    have h2 : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum
    push_cast
    rw [h2, ← h1]
    ring
  rw [hval, Nat.floor_natCast]



/-- The normalized lengths of valid axes are nonnegative. -/
theorem sr2ibRates_nonneg {a : IncAxes} (ha : a.Valid) : ∀ q ∈ sr2ibRates a, 0 ≤ q := by
  obtain ⟨hd, hdrm, hrl, hmw, -, -⟩ := ha
  have hdr : a.d < a.r := lt_of_lt_of_le hdrm (min_le_left _ _)
  have hdm : a.d < a.m := lt_of_lt_of_le hdrm (min_le_right _ _)
  intro q hq
  simp only [sr2ibRates, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> linarith






/-! ## 2. Copies at base `M` are one block at scale `m·M` -/




/-- The fields of a mixed block are products over the factors. -/
theorem sr2ib_incMixDims_fields (M : ℕ) : ∀ fs : List IncFactor,
    (incMixDims fs M).BC = (fs.map fun f => (f.dims1 M).BC ^ f.mult).prod ∧
    (incMixDims fs M).AB = (fs.map fun f => (f.dims1 M).AB ^ f.mult).prod ∧
    (incMixDims fs M).AC = (fs.map fun f => (f.dims1 M).AC ^ f.mult).prod ∧
    (incMixDims fs M).ACU = (fs.map fun f => (f.dims1 M).ACU ^ f.mult).prod ∧
    (incMixDims fs M).ABU = (fs.map fun f => (f.dims1 M).ABU ^ f.mult).prod ∧
    (incMixDims fs M).CU = (fs.map fun f => (f.dims1 M).CU ^ f.mult).prod
  | [] => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | f :: fs => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sr2ib_incMixDims_fields M fs
    have hcons : incMixDims (f :: fs) M =
        incDimsMul (incDimsPow (f.dims1 M) f.mult) (incMixDims fs M) := rfl
    rw [hcons]
    simp only [List.map_cons, List.prod_cons]
    exact ⟨by rw [← h1]; rfl, by rw [← h2]; rfl, by rw [← h3]; rfl, by rw [← h4]; rfl,
      by rw [← h5]; rfl, by rw [← h6]; rfl⟩

/-- One common base for a whole menu: the `lcm` of all factor denominators. -/
def sr2ibMenuDen (fs : List IncFactor) : ℕ := sr2ibDen (fs.flatMap sr2ibFactorRates)

theorem sr2ibMenuDen_pos (fs : List IncFactor) : 0 < sr2ibMenuDen fs := sr2ibDen_pos _







/-! ## 3. The enlarged block length `b′` -/






/-- Copies of base-`M` factors in one block of `b′` bits at column rate `C`: `b′C/M`. -/
def sr2ibMult (bp M : ℕ) (C : ℚ) : ℕ := ⌊(bp : ℚ) * C / M⌋₊

/-- **Copy count.** If `M·Q ∣ b′`, `C ≥ 0` and `C.den ∣ Q`, then `m·M = b′·C` exactly. -/
theorem sr2ibMult_spec {bp M Q : ℕ} {C : ℚ} (hM : 0 < M) (hC : 0 ≤ C) (hQ : C.den ∣ Q)
    (hdvd : M * Q ∣ bp) : ((sr2ibMult bp M C : ℕ) : ℚ) * M = (bp : ℚ) * C := by
  obtain ⟨j, rfl⟩ := hdvd
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hex := sr2ib_mul_nat hC (hQ.trans (Dvd.intro j rfl) : C.den ∣ Q * j)
  have hval : ((M * Q * j : ℕ) : ℚ) * C / M = ((Q * j : ℕ) : ℚ) * C := by
    rw [div_eq_iff hMq]; push_cast; ring
  unfold sr2ibMult
  rw [hval, hex]
  push_cast; ring




/-! ## 4. Positive rates absorb `O(log b)` bits -/




/-! ## 5. The overhead is `o(b)` -/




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
# R5 piece library: the per-cell loops of the lift driver (`ModSr2HubPieceLiftCell`)

Part of `sr2hb_pieceLib` (`ModSr2HubStubs`), task (b). Locals as in `ModSr2HubPieceLiftStep`.
The data of the driver are abstract (`Sr2plData`: ℕ-valued views of the memory) and the input
facts are bundled in `Sr2plIn`. The merged records are grouped by cell `keyF t = r'·J + j'` by the
stable counting sort (`akkCsr_bucket`/`akkCsr_off`, tables `OFF`, `VAL`).

* `sr2plBktStmt` — run the lift step on every record of the bucket of cell `c` (local `20`);
* `sr2plCellStmt` — thread the cell's `E` entries, run the bucket, reset the heads, `c += 1`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Data -/

/-- ℕ-valued views of the lift driver's inputs. -/
structure Sr2plData where
  nM : ℕ
  J : ℕ
  I : ℕ
  RJ : ℕ
  Q : ℕ
  Rb : ℕ
  eTot : ℕ
  MSOL : ℕ
  T_OUT : ℕ
  L_OFF : ℕ
  L_VAL : ℕ
  ECELL : ℕ
  E_D : ℕ
  MOD : ℕ
  KEY : ℕ
  OFF : ℕ
  CUR : ℕ
  VAL : ℕ
  HEAD : ℕ
  NEXT : ℕ
  OUT : ℕ
  recV : ℕ → ℕ
  recJ : ℕ → ℕ
  recD : ℕ → ℕ
  recI : ℕ → ℕ
  tv : ℕ → ℕ
  lsF : ℕ → ℕ
  leF : ℕ → ℕ
  evF : ℕ → ℕ
  cellOff : ℕ → ℕ
  val : ℕ → ℕ

namespace Sr2plData

variable (D : Sr2plData)

/-- Cell of record `t`. -/
def keyF (t : ℕ) : ℕ := D.recV t * D.J + D.recJ t

/-- Residue key of the `E` entry `p`. -/
def keyE (p : ℕ) : ℕ := D.val p % D.Rb

/-- The chain walked for record `t`: entries of its cell with key `recD t`. -/
def chain (t : ℕ) : List ℕ :=
  sr2hpChain D.keyE (D.cellOff (D.keyF t)) (D.cellOff (D.keyF t + 1) - D.cellOff (D.keyF t))
    (D.recD t)

/-- Whether record `t` lifts. -/
def em (t : ℕ) : Prop :=
  sr2plEm (D.lsF t) (D.leF t) (D.tv t) (D.evF t) D.Q (D.chain t) fun q => (D.val q : ℤ)

instance (t : ℕ) : Decidable (D.em t) := by unfold em; infer_instance

/-- The full record emitted for `t`. -/
def words (t : ℕ) : List ℤ :=
  [(D.recV t : ℤ), D.recJ t, (sr2plX (D.tv t) (D.evF t) D.Q : ℕ), D.recI t, D.evF t]

/-- Bucket of cell `c` (indices of merged records) and its offset. -/
def bkt (c : ℕ) : List ℕ := akkCsr_bucket D.keyF D.nM c
def off (c : ℕ) : ℕ := akkCsr_off D.keyF D.nM c

/-- The lifted records of the bucket of `c`. -/
def emB (c : ℕ) : List ℕ := (D.bkt c).filter fun t => decide (D.em t)

/-- The argument locals of the driver. -/
def LocOK (loc : ℕ → ℤ) : Prop :=
  loc 0 = D.MSOL ∧ loc 1 = D.nM ∧ loc 2 = D.J ∧ loc 3 = D.I ∧ loc 4 = D.RJ ∧ loc 5 = D.T_OUT ∧
  loc 6 = D.L_OFF ∧ loc 7 = D.L_VAL ∧ loc 8 = D.ECELL ∧ loc 9 = D.E_D ∧ loc 10 = D.MOD ∧
  loc 11 = D.Q ∧ loc 12 = D.Rb ∧ loc 13 = D.KEY ∧ loc 14 = D.OFF ∧ loc 15 = D.CUR ∧
  loc 16 = D.VAL ∧ loc 17 = D.HEAD ∧ loc 18 = D.NEXT ∧ loc 19 = D.OUT

lemma LocOK.congr {D : Sr2plData} {loc loc' : ℕ → ℤ} (h : D.LocOK loc)
    (h' : ∀ i < 20, loc' i = loc i) : D.LocOK loc' := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18,
    a19⟩ := h
  exact ⟨(h' 0 (by decide)).trans a0, (h' 1 (by decide)).trans a1, (h' 2 (by decide)).trans a2,
    (h' 3 (by decide)).trans a3, (h' 4 (by decide)).trans a4, (h' 5 (by decide)).trans a5,
    (h' 6 (by decide)).trans a6, (h' 7 (by decide)).trans a7, (h' 8 (by decide)).trans a8,
    (h' 9 (by decide)).trans a9, (h' 10 (by decide)).trans a10, (h' 11 (by decide)).trans a11,
    (h' 12 (by decide)).trans a12, (h' 13 (by decide)).trans a13, (h' 14 (by decide)).trans a14,
    (h' 15 (by decide)).trans a15, (h' 16 (by decide)).trans a16, (h' 17 (by decide)).trans a17,
    (h' 18 (by decide)).trans a18, (h' 19 (by decide)).trans a19⟩

end Sr2plData

/-- Input facts of the lift driver in memory `μ` (all below `HEAD`), layout and word bounds. -/
structure Sr2plIn (lim : Limits) (D : Sr2plData) (μ : ℕ → ℤ) : Prop where
  hrec : ∀ t < D.nM, μ (D.MSOL + 5 * t) = D.recV t ∧ μ (D.MSOL + 5 * t + 1) = D.recJ t ∧
    μ (D.MSOL + 5 * t + 2) = D.recD t ∧ μ (D.MSOL + 5 * t + 3) = D.recI t
  hkey : ∀ t < D.nM, D.keyF t < D.RJ
  hrd : ∀ t < D.nM, D.recD t < D.Rb
  hT : ∀ t < D.nM, μ (D.T_OUT + D.recJ t * D.I + D.recI t) = D.tv t ∧ D.tv t < D.Q ∧
    D.T_OUT + D.recJ t * D.I + D.recI t < D.HEAD
  hL : ∀ t < D.nM, μ (D.L_OFF + D.recV t * D.I + D.recI t) = D.lsF t ∧
    μ (D.L_OFF + D.recV t * D.I + D.recI t + 1) = D.leF t ∧
    D.L_OFF + D.recV t * D.I + D.recI t + 1 < D.HEAD ∧ D.evF t < D.Q ∧
    (D.lsF t < D.leF t → μ (D.L_VAL + D.lsF t) = D.evF t ∧ D.L_VAL + D.lsF t < D.HEAD)
  hcell : ∀ c ≤ D.RJ, μ (D.ECELL + c) = D.cellOff c
  hcellMono : ∀ c < D.RJ, D.cellOff c ≤ D.cellOff (c + 1)
  hcellTot : D.cellOff D.RJ ≤ D.eTot
  hval : ∀ p < D.eTot, μ (D.E_D + p) = D.val p ∧ D.val p < D.Q
  hmod : ∀ x < D.Q, μ (D.MOD + x) = ((x % D.Rb : ℕ) : ℤ)
  hoff : ∀ c ≤ D.RJ, μ (D.OFF + c) = D.off c
  hvalt : ∀ c < D.RJ, ∀ k < (D.bkt c).length, μ (D.VAL + (D.off c + k)) = (D.bkt c).getD k 0
  lay : D.MSOL + 5 * D.nM ≤ D.HEAD ∧ D.ECELL + D.RJ + 1 ≤ D.HEAD ∧ D.E_D + D.eTot ≤ D.HEAD ∧
    D.MOD + D.Q ≤ D.HEAD ∧ D.OFF + D.RJ + 1 ≤ D.HEAD ∧ D.VAL + D.nM ≤ D.HEAD ∧
    D.HEAD + D.Rb ≤ D.NEXT ∧ D.NEXT + D.eTot ≤ D.OUT ∧ D.OUT + 5 * D.nM ≤ lim.space
  hRb : 0 < D.Rb
  hsw : (lim.space : ℤ) ≤ lim.word
  hQw : ((2 * D.Q : ℕ) : ℤ) ≤ lim.word


/-! ## 2. Small list facts -/


lemma sr2pl_sum_range_getD (l : List ℕ) (g : ℕ → ℕ) :
    ∑ k ∈ Finset.range l.length, g (l.getD k 0) = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih, add_comm]

lemma Sr2plIn.cellOff_mono {lim : Limits} {D : Sr2plData} {μ : ℕ → ℤ} (h : Sr2plIn lim D μ)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ D.RJ) : D.cellOff a ≤ D.cellOff b := by
  induction hab with
  | refl => exact le_rfl
  | step hm ih => exact (ih (by omega)).trans (h.hcellMono _ (by omega))

lemma Sr2plIn.off_succ (D : Sr2plData) (c : ℕ) : D.off (c + 1) = D.off c + (D.bkt c).length := by
  unfold Sr2plData.off Sr2plData.bkt; rw [akkCsr_off_succ]; rfl

lemma Sr2plIn.off_le {lim : Limits} {D : Sr2plData} {μ : ℕ → ℤ} (h : Sr2plIn lim D μ)
    {c : ℕ} (hc : c ≤ D.RJ) : D.off c ≤ D.nM := by
  have h3 := akkCsr_off_total D.keyF D.nM D.RJ h.hkey
  have := akkCsr_off_mono D.keyF D.nM hc
  unfold Sr2plData.off; omega

lemma Sr2plData.bkt_mem {D : Sr2plData} {c t : ℕ} (ht : t ∈ D.bkt c) : t < D.nM ∧ D.keyF t = c := by
  unfold Sr2plData.bkt at ht; rw [akkCsr_bucket_mem_iff] at ht; exact ht

/-! ## 3. The bucket loop of one cell -/



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# R5 piece library: the cell body and the cell loop of the lift driver (`ModSr2HubPieceLiftLoop`)

Part of `sr2hb_pieceLib` (`ModSr2HubStubs`), task (b). Locals as in `ModSr2HubPieceLiftStep`.

* `sr2plCellStmt` — `lo, hi := ECELL[c], ECELL[c+1]`; thread the cell's entries
  (`sr2hpInsStmt`); run the bucket (`sr2plBktStmt`); reset the heads (`sr2hpClrStmt`); `c += 1`.
  All heads are `−1` before and after (`sr2hp_heads_reset`).
* `sr2plCellsStmt` — `c := 0; while c < RJ: cell`. The output at `OUT` is the concatenation of
  the lifted records of the buckets, in cell order (`Sr2plData.outL`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Steps of one cell. -/
def Sr2plData.cellCost (D : Sr2plData) (c : ℕ) : ℕ :=
  80 * (D.cellOff (c + 1) - D.cellOff c) +
    ((D.bkt c).map fun t => 30 * (D.chain t).length + 260).sum + 60



/-! ## The cell loop -/

/-- Lifted record indices of the cells `< c`, in cell order. -/
def Sr2plData.outL (D : Sr2plData) (c : ℕ) : List ℕ := (List.range c).flatMap D.emB

lemma Sr2plData.outL_succ (D : Sr2plData) (c : ℕ) : D.outL (c + 1) = D.outL c ++ D.emB c := by
  unfold Sr2plData.outL; rw [List.range_succ, List.flatMap_append]; simp

lemma Sr2plData.outL_length_le (D : Sr2plData) (c : ℕ) : (D.outL c).length ≤ D.off c := by
  induction c with
  | zero => simp [Sr2plData.outL, Sr2plData.off, akkCsr_off_zero]
  | succ c ih =>
    rw [D.outL_succ, List.length_append, Sr2plIn.off_succ]
    have : (D.emB c).length ≤ (D.bkt c).length := List.length_filter_le _ _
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
# R5 piece library: the lift driver procedure (`ModSr2HubPieceLiftDrv`)

Part of `sr2hb_pieceLib` (`ModSr2HubStubs`), task (b). `sr2plLiftBody iCsr` (locals as in
`ModSr2HubPieceLiftStep`, 20 arguments):
1. `KEY[t] := MSOL[5t]·J + MSOL[5t+1]` (the cell of merged record `t`);
2. call the counting sort `akkBuildCsrBody` at `iCsr` (buckets by cell into `OFF`, `VAL`);
3. `HEAD[r] := −1` for `r < Rb`;
4. the cell loop `sr2plCellsStmt`; return the number of emitted full records.

`sr2plLift_meets`: from the input facts `Sr2plIn0` (all below `KEY`), the procedure returns
`|outL RJ|`, writes the records `(outL RJ).flatMap words` at `OUT`, and changes no cell below
`KEY`, in `115·nM + 65·RJ + 20·Rb + Σ_c (cellCost c + 4) + 200` steps.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Input facts of the driver before the counting sort (reads below `KEY`). -/
structure Sr2plIn0 (lim : Limits) (D : Sr2plData) (μ : ℕ → ℤ) : Prop where
  hrec : ∀ t < D.nM, μ (D.MSOL + 5 * t) = D.recV t ∧ μ (D.MSOL + 5 * t + 1) = D.recJ t ∧
    μ (D.MSOL + 5 * t + 2) = D.recD t ∧ μ (D.MSOL + 5 * t + 3) = D.recI t
  hkey : ∀ t < D.nM, D.keyF t < D.RJ
  hrd : ∀ t < D.nM, D.recD t < D.Rb
  hT : ∀ t < D.nM, μ (D.T_OUT + D.recJ t * D.I + D.recI t) = D.tv t ∧ D.tv t < D.Q ∧
    D.T_OUT + D.recJ t * D.I + D.recI t < D.KEY
  hL : ∀ t < D.nM, μ (D.L_OFF + D.recV t * D.I + D.recI t) = D.lsF t ∧
    μ (D.L_OFF + D.recV t * D.I + D.recI t + 1) = D.leF t ∧
    D.L_OFF + D.recV t * D.I + D.recI t + 1 < D.KEY ∧ D.evF t < D.Q ∧
    (D.lsF t < D.leF t → μ (D.L_VAL + D.lsF t) = D.evF t ∧ D.L_VAL + D.lsF t < D.KEY)
  hcell : ∀ c ≤ D.RJ, μ (D.ECELL + c) = D.cellOff c
  hcellMono : ∀ c < D.RJ, D.cellOff c ≤ D.cellOff (c + 1)
  hcellTot : D.cellOff D.RJ ≤ D.eTot
  hval : ∀ p < D.eTot, μ (D.E_D + p) = D.val p ∧ D.val p < D.Q
  hmod : ∀ x < D.Q, μ (D.MOD + x) = ((x % D.Rb : ℕ) : ℤ)
  lay : D.MSOL + 5 * D.nM ≤ D.KEY ∧ D.ECELL + D.RJ + 1 ≤ D.KEY ∧ D.E_D + D.eTot ≤ D.KEY ∧
    D.MOD + D.Q ≤ D.KEY ∧ D.KEY + D.nM ≤ D.OFF ∧ D.OFF + D.RJ + 1 ≤ D.CUR ∧
    D.CUR + D.RJ ≤ D.VAL ∧ D.VAL + D.nM ≤ D.HEAD ∧ D.HEAD + D.Rb ≤ D.NEXT ∧
    D.NEXT + D.eTot ≤ D.OUT ∧ D.OUT + 5 * D.nM ≤ lim.space
  hRb : 0 < D.Rb
  hsw : (lim.space : ℤ) ≤ lim.word
  hQw : ((2 * D.Q : ℕ) : ℤ) ≤ lim.word

/-- `KEY[t] := MSOL[5t]·J + MSOL[5t+1]` for `t < nM`. -/
def sr2plKeyStmt : Stmt :=
  .set 28 (k 0) ;;
  .while (v 28 <' v 1)
    (.set 29 (v 0 +' k 5 *' v 28) ;;
     .store (v 13 +' v 28) (M (v 29) *' v 2 +' M (v 29 +' k 1)) ;;
     .set 28 (v 28 +' k 1))

set_option maxHeartbeats 1600000 in
lemma sr2plKey_ends {lim : Limits} {P : Program} {d : ℕ} {D : Sr2plData} {loc μ : ℕ → ℤ}
    (hin : Sr2plIn0 lim D μ) (hlo : D.LocOK loc) :
    Ends lim P d sr2plKeyStmt ⟨loc, μ⟩ (30 * D.nM + 10) fun σ =>
      (∀ i < 28, σ.loc i = loc i) ∧ (∀ t < D.nM, σ.mem (D.KEY + t) = (D.keyF t : ℤ)) ∧
      (∀ a, (a < D.KEY ∨ D.KEY + D.nM ≤ a) → σ.mem a = μ a) := by
  obtain ⟨a0, a1, a2, _, _, _, _, _, _, _, _, _, _, a13, _⟩ := hlo
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := hin.lay
  have hsw := hin.hsw
  have hw0 : (0 : ℤ) ≤ lim.word := by have := hin.hQw; omega
  unfold sr2plKeyStmt
  refine sr_setThen 0 ?_ (sr_gv_const (c := 0) (by simpa using hw0)) (by light_time)
  let Inv (t : ℕ) (σ : State) : Prop :=
    t ≤ D.nM ∧ σ.loc 28 = (t : ℤ) ∧ (∀ i < 28, σ.loc i = loc i) ∧
      (∀ u < t, σ.mem (D.KEY + u) = (D.keyF u : ℤ)) ∧
      (∀ a, (a < D.KEY ∨ D.KEY + t ≤ a) → σ.mem a = μ a)
  refine Ends.whileConst Inv D.nM 23 ⟨Nat.zero_le _, by simp, fun i hi => by
      simp [Function.update_of_ne (show i ≠ 28 by omega)], fun u hu => absurd hu (by omega),
      fun _ _ => rfl⟩ ?_ ?_ (by simp only [Cond.cost, Expr.cost]; omega)
  · rintro t ⟨lt, μt⟩ ht ⟨_, g28, goth, gkey, gmem⟩
    dsimp only at g28 goth gkey gmem
    have g1 : lt 1 = D.nM := (goth 1 (by decide)).trans a1
    have hadr : D.MSOL + 5 * t + 4 < lim.space := by omega
    have hw5 : (5 : ℤ) ≤ lim.word := by omega
    refine ⟨⟨trivial, trivial⟩, by change lt 28 < lt 1; rw [g28, g1]; exact_mod_cast ht, ?_⟩
    have g0 : lt 0 = D.MSOL := (goth 0 (by decide)).trans a0
    refine sr_setThen ((D.MSOL + 5 * t : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var g0)
      (sr_gv_mulN (sr_gv_const (c := 5) hw5) (sr_gv_var g28) (by omega)) (by omega))
      (by light_time)
    set L1 := Function.update lt 29 ((D.MSOL + 5 * t : ℕ) : ℤ) with hL1
    have f29 : L1 29 = ((D.MSOL + 5 * t : ℕ) : ℤ) := by simp [hL1]
    have f2 : L1 2 = D.J := by simp [hL1]; exact (goth 2 (by decide)).trans a2
    have f13 : L1 13 = D.KEY := by simp [hL1]; exact (goth 13 (by decide)).trans a13
    have f28 : L1 28 = t := by simp [hL1, g28]
    obtain ⟨r0, r1, -, -⟩ := hin.hrec t ht
    have hk := hin.hkey t ht
    have hkw : ((D.keyF t : ℕ) : ℤ) ≤ lim.word := by omega
    have gv : SrGives lim ⟨L1, μt⟩ (M (v 29) *' v 2 +' M (v 29 +' k 1)) ((D.keyF t : ℕ) : ℤ) := by
      have e0 : μt (D.MSOL + 5 * t) = D.recV t := by rw [gmem _ (Or.inl (by omega))]; exact r0
      have e1 : μt (D.MSOL + 5 * t + 1) = D.recJ t := by rw [gmem _ (Or.inl (by omega))]; exact r1
      have hm : D.recV t * D.J ≤ D.keyF t := by unfold Sr2plData.keyF; omega
      have := sr_gv_addN (sr_gv_mulN (sr_gv_load (sr_gv_var f29) (by clear * - hadr; omega) e0) (sr_gv_var f2)
        (le_trans (by exact_mod_cast hm) hkw)) (sr_gv_load (sr_gv_addN (sr_gv_var f29) (sr_gv_const (c := 1) (by omega))
          (by omega)) (by omega) e1) (by unfold Sr2plData.keyF at hkw; exact hkw)
      exact this
    refine sr_storeThen (D.KEY + t) _ ?_ ⟨sr_gv_addN (sr_gv_var f13) (sr_gv_var f28) (by omega),
      gv, by omega⟩ (by light_time)
    refine sr_set ((t + 1 : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var f28) (sr_gv_const (c := 1) (by omega)) (by omega)) (by light_time)
    refine ⟨by omega, by simp, fun i hi => ?_, fun u hu => ?_, fun a ha => ?_⟩
    · simp [Function.update_of_ne (show i ≠ 28 by omega), hL1,
        Function.update_of_ne (show i ≠ 29 by omega), goth i hi]
    · dsimp only
      by_cases hut : u = t
      · subst hut; simp
      · rw [Function.update_of_ne (by omega)]; exact gkey u (by omega)
    · dsimp only; rw [Function.update_of_ne (by omega)]; exact gmem a (by omega)
  · rintro ⟨lf, μf⟩ hI
    have hI' := hI
    obtain ⟨_, g28, goth, gkey, gmem⟩ := hI'
    change lf 28 = _ at g28
    have g1 : lf 1 = D.nM := (goth 1 (by decide)).trans a1
    exact ⟨⟨trivial, trivial⟩, by change ¬ lf 28 < lf 1; rw [g28, g1]; exact lt_irrefl _,
      goth, gkey, gmem⟩


/-- Steps of the driver. -/
def Sr2plData.steps (D : Sr2plData) : ℕ :=
  115 * D.nM + 65 * D.RJ + 20 * D.Rb + (∑ c ∈ Finset.range D.RJ, (D.cellCost c + 4)) + 300

/-- The argument list of the driver. -/
def Sr2plData.args (D : Sr2plData) : List ℤ :=
  [(D.MSOL : ℤ), D.nM, D.J, D.I, D.RJ, D.T_OUT, D.L_OFF, D.L_VAL, D.ECELL, D.E_D, D.MOD, D.Q,
    D.Rb, D.KEY, D.OFF, D.CUR, D.VAL, D.HEAD, D.NEXT, D.OUT]

lemma Sr2plData.locOK_args (D : Sr2plData) : D.LocOK (frame D.args) := by
  simp [Sr2plData.LocOK, Sr2plData.args, frame]

/-- From the pre-sort facts, the sort output and the heads, the driver's loop facts. -/
lemma Sr2plIn0.toIn {lim : Limits} {D : Sr2plData} {μ μ3 : ℕ → ℤ} (hin : Sr2plIn0 lim D μ)
    (h3 : ∀ a < D.KEY, μ3 a = μ a)
    (hoff : ∀ b ≤ D.RJ, μ3 (D.OFF + b) = (akkCsr_off D.keyF D.nM b : ℤ))
    (hvalt : ∀ b < D.RJ, ∀ k < (akkCsr_bucket D.keyF D.nM b).length,
      μ3 (D.VAL + (akkCsr_off D.keyF D.nM b + k)) = ((akkCsr_bucket D.keyF D.nM b).getD k 0 : ℤ)) :
    Sr2plIn lim D μ3 := by
  obtain ⟨hrec, hkey, hrd, hT, hL, hcell, hcm, hct, hval, hmod, lay, hRb, hsw, hQw⟩ := hin
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := lay
  refine ⟨fun t ht => ?_, hkey, hrd, fun t ht => ?_, fun t ht => ?_, fun c hc => ?_, hcm, hct,
    fun p hp => ?_, fun x hx => ?_, hoff, fun c hc k hk => ?_,
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, l9, l10, l11⟩, hRb, hsw, hQw⟩
  · rw [h3 _ (by omega), h3 _ (by omega), h3 _ (by omega), h3 _ (by omega)]; exact hrec t ht
  · obtain ⟨a, b, c⟩ := hT t ht; exact ⟨(h3 _ c).trans a, b, by omega⟩
  · obtain ⟨a, b, c, e, f⟩ := hL t ht
    exact ⟨(h3 _ (by omega)).trans a, (h3 _ c).trans b, by omega, e, fun hl =>
      ⟨(h3 _ (f hl).2).trans (f hl).1, by have := (f hl).2; omega⟩⟩
  · rw [h3 _ (by omega)]; exact hcell c hc
  · rw [h3 _ (by omega)]; exact hval p hp
  · rw [h3 _ (by omega)]; exact hmod x hx
  · exact hvalt c hc k hk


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
# Piece callee, tail mode: the candidate generator (`ModSr2HubPieceCallTailGen`)

Part of `sr2hb_pieceLib_done` (task (d), tail mode, `J_rect = 1`). `sr2pcGenBody` runs over the
cells `t = r·I + i < N` of the child `L` CSR (odometer `r = t / I`, `i = t % I`) and, when the
receiver segment `[LO[t], LO[t+1])` is nonempty and `MASK[i] = 1`, writes the four record words
`(r, 0, MOD[(T[i] − e₀) mod Q], i)` (`e₀ = LV[LO[t]]`) at `OUT + 5·cnt`. It returns `cnt`.

Arguments: `0 LO, 1 LV, 2 TT, 3 MK, 4 MD, 5 OUT, 6 N, 7 I, 8 Q`; scratch `9 t, 10 r, 11 i,
12 cnt, 13 ls, 14 e₀, 15 T, 16 x, 17 base`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- One generator step. -/
def sr2pcGenStep : Stmt :=
  .set 13 (M (v 0 +' v 9)) ;;
  .ite (v 13 <' M (v 0 +' v 9 +' k 1))
    (.ite (M (v 3 +' v 11) =' k 1)
      (.set 14 (M (v 1 +' v 13)) ;;
       .set 15 (M (v 2 +' v 11)) ;;
       .ite (v 15 <' v 14) (.set 16 (v 15 +' v 8 -' v 14)) (.set 16 (v 15 -' v 14)) ;;
       .set 17 (v 5 +' k 5 *' v 12) ;;
       .store (v 17) (v 10) ;;
       .store (v 17 +' k 1) (k 0) ;;
       .store (v 17 +' k 2) (M (v 4 +' v 16)) ;;
       .store (v 17 +' k 3) (v 11) ;;
       .set 12 (v 12 +' k 1))
      .skip)
    .skip ;;
  .set 11 (v 11 +' k 1) ;;
  .ite (v 11 =' v 7) (.set 11 (k 0) ;; .set 10 (v 10 +' k 1)) .skip ;;
  .set 9 (v 9 +' k 1)

/-- The generator procedure. -/
def sr2pcGenBody : Stmt :=
  .set 9 (k 0) ;; .set 10 (k 0) ;; .set 11 (k 0) ;; .set 12 (k 0) ;;
  .while (v 9 <' v 6) sr2pcGenStep ;;
  .set 0 (v 12)

/-- Input facts of the generator (all inputs below `OUT`). -/
structure Sr2pcGenIn (lim : Limits) (μ : ℕ → ℤ) (LO LV TT MK MD OUT N I Q : ℕ)
    (lsF leF evF TvF md : ℕ → ℕ) (mk : ℕ → Bool) : Prop where
  hls : ∀ t < N, μ (LO + t) = lsF t ∧ μ (LO + t + 1) = leF t
  hmk : ∀ i < I, μ (MK + i) = if mk i then 1 else 0
  hev : ∀ t < N, lsF t < leF t → mk (t % I) = true →
    μ (LV + lsF t) = evF t ∧ evF t < Q ∧ LV + lsF t < OUT
  hT : ∀ i < I, μ (TT + i) = TvF i ∧ TvF i < Q
  hmd : ∀ x < Q, μ (MD + x) = md x
  lay : LO + N + 1 ≤ OUT ∧ MK + I ≤ OUT ∧ TT + I ≤ OUT ∧ MD + Q ≤ OUT ∧
    OUT + 5 * N ≤ lim.space
  hIN : I ≤ lim.space
  hNI : 0 < N → 0 < I
  hsw : (lim.space : ℤ) ≤ lim.word
  hQw : ((2 * Q : ℕ) : ℤ) ≤ lim.word

/-- Whether cell `t` gives a candidate. -/
def sr2pcGenCond (lsF leF : ℕ → ℕ) (mk : ℕ → Bool) (I t : ℕ) : Prop :=
  lsF t < leF t ∧ mk (t % I) = true

instance (lsF leF : ℕ → ℕ) (mk : ℕ → Bool) (I t : ℕ) : Decidable (sr2pcGenCond lsF leF mk I t) := by
  unfold sr2pcGenCond; infer_instance

/-- The candidate cells among the first `t`. -/
def sr2pcGenL (lsF leF : ℕ → ℕ) (mk : ℕ → Bool) (I t : ℕ) : List ℕ :=
  (List.range t).filter fun u => decide (sr2pcGenCond lsF leF mk I u)

lemma sr2pcGenL_succ (lsF leF : ℕ → ℕ) (mk : ℕ → Bool) (I t : ℕ) :
    sr2pcGenL lsF leF mk I (t + 1) = sr2pcGenL lsF leF mk I t ++
      (if sr2pcGenCond lsF leF mk I t then [t] else []) := by
  unfold sr2pcGenL
  rw [List.range_succ, List.filter_append]
  by_cases h : sr2pcGenCond lsF leF mk I t <;> simp [h]

lemma sr2pcGenL_length_le (lsF leF : ℕ → ℕ) (mk : ℕ → Bool) (I t : ℕ) :
    (sr2pcGenL lsF leF mk I t).length ≤ t := by
  unfold sr2pcGenL
  exact (List.length_filter_le _ _).trans (by simp)

/-- The value word of cell `t`. -/
def sr2pcGenD (evF TvF md : ℕ → ℕ) (I Q t : ℕ) : ℕ := md (sr2plX (TvF (t % I)) (evF t) Q)

/-- The four record words of the candidates `G` at `OUT`. -/
def sr2pcGenRec (μ : ℕ → ℤ) (OUT I : ℕ) (dF : ℕ → ℕ) (G : List ℕ) : Prop :=
  ∀ c (hc : c < G.length), μ (OUT + 5 * c) = ((G[c] / I : ℕ) : ℤ) ∧ μ (OUT + 5 * c + 1) = 0 ∧
    μ (OUT + 5 * c + 2) = (dF G[c] : ℤ) ∧ μ (OUT + 5 * c + 3) = ((G[c] % I : ℕ) : ℤ)

lemma sr2pcG_odo {t I : ℕ} (hI : 0 < I) :
    (t % I + 1 = I → (t + 1) % I = 0 ∧ (t + 1) / I = t / I + 1) ∧
    (t % I + 1 ≠ I → (t + 1) % I = t % I + 1 ∧ (t + 1) / I = t / I) := by
  have hdm := Nat.div_add_mod t I
  have hlt := Nat.mod_lt t hI
  constructor
  · intro h
    have e : t + 1 = I * (t / I + 1) := by rw [mul_add, mul_one]; omega
    rw [e, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hI]
    exact ⟨rfl, rfl⟩
  · intro h
    have e : t + 1 = (t % I + 1) + I * (t / I) := by omega
    have hl : t % I + 1 < I := by omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl, Nat.add_mul_div_left _ _ hI,
      Nat.div_eq_of_lt hl, zero_add]
    exact ⟨rfl, rfl⟩

set_option maxHeartbeats 3200000 in
/-- **One generator step.** -/
lemma sr2pcGenStep_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ μ0 : ℕ → ℤ}
    {LO LV TT MK MD OUT N I Q t cnt : ℕ} {lsF leF evF TvF md : ℕ → ℕ} {mk : ℕ → Bool}
    (hin : Sr2pcGenIn lim μ0 LO LV TT MK MD OUT N I Q lsF leF evF TvF md mk)
    (h0 : loc 0 = LO) (h1 : loc 1 = LV) (h2 : loc 2 = TT) (h3 : loc 3 = MK) (h4 : loc 4 = MD)
    (h5 : loc 5 = OUT) (h7 : loc 7 = I) (h8 : loc 8 = Q)
    (h9 : loc 9 = t) (h10 : loc 10 = ((t / I : ℕ) : ℤ)) (h11 : loc 11 = ((t % I : ℕ) : ℤ))
    (h12 : loc 12 = cnt) (ht : t < N) (hcnt : cnt ≤ t) (hμ : ∀ a < OUT, μ a = μ0 a) :
    Ends lim P d sr2pcGenStep ⟨loc, μ⟩ 200 fun σ =>
      (∀ i < 9, σ.loc i = loc i) ∧ σ.loc 9 = ((t + 1 : ℕ) : ℤ) ∧
      σ.loc 10 = (((t + 1) / I : ℕ) : ℤ) ∧ σ.loc 11 = (((t + 1) % I : ℕ) : ℤ) ∧
      σ.loc 12 = ((cnt + if sr2pcGenCond lsF leF mk I t then 1 else 0 : ℕ) : ℤ) ∧
      (¬ sr2pcGenCond lsF leF mk I t → σ.mem = μ) ∧
      (sr2pcGenCond lsF leF mk I t →
        (∀ a, (a < OUT + 5 * cnt ∨ OUT + 5 * cnt + 4 ≤ a) → σ.mem a = μ a) ∧
        σ.mem (OUT + 5 * cnt) = ((t / I : ℕ) : ℤ) ∧ σ.mem (OUT + 5 * cnt + 1) = 0 ∧
        σ.mem (OUT + 5 * cnt + 2) = (sr2pcGenD evF TvF md I Q t : ℤ) ∧
        σ.mem (OUT + 5 * cnt + 3) = ((t % I : ℕ) : ℤ)) := by
  obtain ⟨hls, hmk, hev, hT, hmd, ⟨y1, y2, y3, y4, y5⟩, hIN, hNI, hsw, hQw⟩ := hin
  have hI : 0 < I := hNI (by omega)
  have hiI : t % I < I := Nat.mod_lt t hI
  have hdiv : t / I ≤ t := Nat.div_le_self t I
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  have hw5 : (5 : ℤ) ≤ lim.word := by omega
  obtain ⟨hls1, hle1⟩ := hls t ht
  unfold sr2pcGenStep
  -- ls := LO[t]
  have g0a : SrGives lim ⟨loc, μ⟩ (v 0 +' v 9) ((LO + t : ℕ) : ℤ) :=
    sr_gv_addN (sr_gv_var h0) (sr_gv_var h9) (by omega)
  refine sr_setThen (lsF t : ℤ) ?_
    (sr_gv_load g0a (by omega) (by show μ (LO + t) = _; rw [hμ _ (by omega)]; exact hls1)) (by light_time)
  set l1 := Function.update loc 13 (lsF t : ℤ) with hl1
  have e1 : ∀ i, i ≠ 13 → l1 i = loc i := fun i hi => by simp [hl1, Function.update_of_ne hi]
  have g13 : l1 13 = lsF t := by simp [hl1]
  -- the rest (odometer and `t += 1`) from any state
  have hrest : ∀ (lr μr : ℕ → ℤ) (cnt' : ℕ), (∀ i < 12, lr i = loc i) → lr 12 = cnt' →
      Ends lim P d (.set 11 (v 11 +' k 1) ;;
        .ite (v 11 =' v 7) (.set 11 (k 0) ;; .set 10 (v 10 +' k 1)) .skip ;;
        .set 9 (v 9 +' k 1)) ⟨lr, μr⟩ 30 fun σ =>
          (∀ i < 9, σ.loc i = loc i) ∧ σ.loc 9 = ((t + 1 : ℕ) : ℤ) ∧
          σ.loc 10 = (((t + 1) / I : ℕ) : ℤ) ∧ σ.loc 11 = (((t + 1) % I : ℕ) : ℤ) ∧
          σ.loc 12 = cnt' ∧ σ.mem = μr := by
    intro lr μr cnt' hlr hl12
    have r11 : lr 11 = ((t % I : ℕ) : ℤ) := (hlr 11 (by decide)).trans h11
    have r10 : lr 10 = ((t / I : ℕ) : ℤ) := (hlr 10 (by decide)).trans h10
    have r9 : lr 9 = (t : ℤ) := (hlr 9 (by decide)).trans h9
    have r7 : lr 7 = (I : ℤ) := (hlr 7 (by decide)).trans h7
    obtain ⟨od1, od2⟩ := sr2pcG_odo (t := t) hI
    refine sr_setThen ((t % I + 1 : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var r11) (sr_gv_const (c := 1) hw1) (by omega)) (by light_time)
    set m1 := Function.update lr 11 ((t % I + 1 : ℕ) : ℤ) with hm1
    have m11 : m1 11 = ((t % I + 1 : ℕ) : ℤ) := by simp [hm1]
    have m7 : m1 7 = (I : ℤ) := by simp [hm1, r7]
    have m10 : m1 10 = ((t / I : ℕ) : ℤ) := by simp [hm1, r10]
    have m9 : m1 9 = (t : ℤ) := by simp [hm1, r9]
    refine sr_next 14 (Q1 := fun σ => σ.mem = μr ∧ σ.loc 9 = (t : ℤ) ∧
        σ.loc 10 = (((t + 1) / I : ℕ) : ℤ) ∧ σ.loc 11 = (((t + 1) % I : ℕ) : ℤ) ∧
        ∀ i, i ≠ 10 → i ≠ 11 → σ.loc i = lr i) ?_ (by light_time) ?_
    · refine Ends.ite 10 ⟨trivial, trivial⟩ ?_ ?_ (by simp only [Cond.cost, Expr.cost]; omega)
      · intro hc
        change m1 11 = m1 7 at hc
        rw [m11, m7] at hc
        have hc' : t % I + 1 = I := by exact_mod_cast hc
        obtain ⟨o1, o2⟩ := od1 hc'
        refine sr_setThen 0 ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
        refine sr_set ((t / I + 1 : ℕ) : ℤ) ?_
          (sr_gv_addN (sr_gv_var (by simp [m10])) (sr_gv_const (c := 1) hw1) (by omega))
          (by light_time)
        refine ⟨rfl, by simp [m9], by simp [o2], by simp [o1], fun i hi1 hi2 => ?_⟩
        simp [Function.update_of_ne hi1, Function.update_of_ne hi2, hm1]
      · intro hc
        change ¬ m1 11 = m1 7 at hc
        rw [m11, m7] at hc
        have hc' : t % I + 1 ≠ I := fun h => hc (by exact_mod_cast h)
        obtain ⟨o1, o2⟩ := od2 hc'
        refine Ends.skip ⟨rfl, m9, by show m1 10 = _; rw [m10, o2], by show m1 11 = _; rw [m11, o1], fun i hi1 hi2 => ?_⟩
        simp [hm1, Function.update_of_ne hi2]
    · rintro ⟨l2, μ2⟩ ⟨hμ2, g9, g10, g11, goth⟩
      dsimp only at hμ2 g9 g10 g11 goth
      refine sr_set ((t + 1 : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_var g9) (sr_gv_const (c := 1) hw1) (by omega)) (by light_time)
      refine ⟨fun i hi => ?_, by simp, by simp [g10], by simp [g11], ?_, hμ2⟩
      · simp only [Function.update_of_ne (show i ≠ 9 by omega)]
        rw [goth i (by omega) (by omega)]; exact hlr i (by omega)
      · simp only [Function.update_of_ne (show (12 : ℕ) ≠ 9 by decide)]
        rw [goth 12 (by decide) (by decide)]; exact hl12
  -- the candidate test
  have hle_g : SrGives lim ⟨l1, μ⟩ (M (v 0 +' v 9 +' k 1)) (leF t : ℤ) :=
    sr_gv_load (sr_gv_addN (sr_gv_addN (sr_gv_var ((e1 0 (by decide)).trans h0))
      (sr_gv_var ((e1 9 (by decide)).trans h9)) (by omega)) (sr_gv_const (c := 1) hw1) (by omega))
      (by omega) (by show μ (LO + t + 1) = _; rw [hμ _ (by omega)]; exact hle1)
  by_cases hcond : sr2pcGenCond lsF leF mk I t
  · -- a candidate is written
    obtain ⟨hlt, hmkt⟩ := hcond
    obtain ⟨hevm, hevQ, hevO⟩ := hev t ht hlt hmkt
    obtain ⟨hTm, hTQ⟩ := hT (t % I) hiI
    have hmkm : μ (MK + t % I) = 1 := by
      rw [hμ _ (by omega), hmk _ hiI, if_pos hmkt]
    set x := sr2plX (TvF (t % I)) (evF t) Q with hx
    have hxQ : x < Q := sr2plX_lt hTQ hevQ
    refine sr_next 160 (Q1 := fun σ => (∀ i < 12, σ.loc i = loc i) ∧
        σ.loc 12 = ((cnt + 1 : ℕ) : ℤ) ∧
        (∀ a, (a < OUT + 5 * cnt ∨ OUT + 5 * cnt + 4 ≤ a) → σ.mem a = μ a) ∧
        σ.mem (OUT + 5 * cnt) = ((t / I : ℕ) : ℤ) ∧ σ.mem (OUT + 5 * cnt + 1) = 0 ∧
        σ.mem (OUT + 5 * cnt + 2) = (sr2pcGenD evF TvF md I Q t : ℤ) ∧
        σ.mem (OUT + 5 * cnt + 3) = ((t % I : ℕ) : ℤ)) ?_ (by light_time) ?_
    · refine Ends.ite 150 ⟨trivial, hle_g.1⟩ ?_ ?_ (by simp only [Cond.cost, Expr.cost]; omega)
      swap
      · intro hc
        exfalso; apply hc
        change l1 13 < (M (v 0 +' v 9 +' k 1)).val ⟨l1, μ⟩
        rw [hle_g.2, g13]; exact_mod_cast hlt
      intro _
      have gmk : SrGives lim ⟨l1, μ⟩ (M (v 3 +' v 11)) 1 :=
        sr_gv_load (sr_gv_addN (sr_gv_var ((e1 3 (by decide)).trans h3))
          (sr_gv_var ((e1 11 (by decide)).trans h11)) (by omega)) (by omega) hmkm
      refine Ends.ite 140 ⟨gmk.1, sr_gv_const (c := 1) hw1 |>.1⟩ ?_ ?_
        (by simp only [Cond.cost, Expr.cost]; omega)
      swap
      · intro hc; exfalso; apply hc
        change (M (v 3 +' v 11)).val ⟨l1, μ⟩ = ((1 : ℕ) : ℤ)
        rw [gmk.2]; rfl
      intro _
      -- e₀ := LV[ls]
      refine sr_setThen (evF t : ℤ) ?_
        (sr_gv_load (sr_gv_addN (sr_gv_var ((e1 1 (by decide)).trans h1)) (sr_gv_var g13)
          (by omega)) (by omega) (by show μ (LV + lsF t) = _; rw [hμ _ hevO]; exact hevm)) (by light_time)
      set l2 := Function.update l1 14 (evF t : ℤ) with hl2
      have e2 : ∀ i, i ≠ 14 → i ≠ 13 → l2 i = loc i := fun i h1 h2 => by
        simp [hl2, Function.update_of_ne h1, e1 i h2]
      refine sr_setThen (TvF (t % I) : ℤ) ?_
        (sr_gv_load (sr_gv_addN (sr_gv_var ((e2 2 (by decide) (by decide)).trans h2))
          (sr_gv_var ((e2 11 (by decide) (by decide)).trans h11)) (by omega)) (by omega)
          (by show μ (TT + t % I) = _; rw [hμ _ (by omega)]; exact hTm)) (by light_time)
      set l3 := Function.update l2 15 (TvF (t % I) : ℤ) with hl3
      have g14 : l3 14 = evF t := by simp [hl3, hl2]
      have g15 : l3 15 = TvF (t % I) := by simp [hl3]
      have g8 : l3 8 = Q := by
        simp [hl3, Function.update_of_ne (show (8 : ℕ) ≠ 15 by decide)]
        exact (e2 8 (by decide) (by decide)).trans h8
      refine sr_next 12 (Q1 := fun σ => σ.mem = μ ∧ σ.loc = Function.update l3 16 (x : ℤ)) ?_
        (by light_time) ?_
      · refine Ends.ite 8 ⟨trivial, trivial⟩ ?_ ?_ (by simp only [Cond.cost, Expr.cost]; omega)
        · intro hc
          change l3 15 < l3 14 at hc
          rw [g14, g15] at hc
          have hlt' : TvF (t % I) < evF t := by exact_mod_cast hc
          have hxv : x = TvF (t % I) + Q - evF t := by rw [hx, sr2plX, if_pos hlt']
          refine sr_set ((TvF (t % I) + Q - evF t : ℕ) : ℤ) ⟨rfl, by rw [hxv]⟩
            (sr_gv_subN (sr_gv_addN (sr_gv_var g15) (sr_gv_var g8) (by omega)) (sr_gv_var g14)
              (by omega) (by omega)) (by light_time)
        · intro hc
          change ¬ l3 15 < l3 14 at hc
          rw [g14, g15] at hc
          have hlt' : ¬ TvF (t % I) < evF t := by exact_mod_cast hc
          have hxv : x = TvF (t % I) - evF t := by rw [hx, sr2plX, if_neg hlt']
          refine sr_set ((TvF (t % I) - evF t : ℕ) : ℤ) ⟨rfl, by rw [hxv]⟩
            (sr_gv_subN (sr_gv_var g15) (sr_gv_var g14) (by omega) (by omega)) (by light_time)
      rintro ⟨l4, μ4⟩ ⟨hμ4, hl4⟩
      dsimp only at hμ4 hl4
      subst μ4 l4
      have e4 : ∀ i, i < 13 → Function.update l3 16 (x : ℤ) i = loc i := fun i hi => by
        simp [hl3, Function.update_of_ne (show i ≠ 16 by omega),
          Function.update_of_ne (show i ≠ 15 by omega), e2 i (by omega) (by omega)]
      have g16 : Function.update l3 16 (x : ℤ) 16 = x := by simp
      refine sr_setThen ((OUT + 5 * cnt : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_var ((e4 5 (by decide)).trans h5))
          (sr_gv_mulN (sr_gv_const (c := 5) hw5) (sr_gv_var ((e4 12 (by decide)).trans h12))
            (by omega)) (by omega)) (by light_time)
      set B := OUT + 5 * cnt with hB
      set l5 := Function.update (Function.update l3 16 (x : ℤ)) 17 ((B : ℕ) : ℤ) with hl5
      have e5 : ∀ i, i < 13 → l5 i = loc i := fun i hi => by
        simp only [hl5, Function.update_of_ne (show i ≠ 17 by omega)]; exact e4 i hi
      have g17 : l5 17 = ((B : ℕ) : ℤ) := by simp [hl5]
      have g16' : l5 16 = x := by simp [hl5]
      have hBsp : B + 4 ≤ lim.space := by omega
      have gB : ∀ (j : ℕ) (μ' : ℕ → ℤ), j ≤ 3 →
          SrGives lim ⟨l5, μ'⟩ (v 17 +' k j) ((B + j : ℕ) : ℤ) := fun j μ' hj =>
        sr_gv_addN (sr_gv_var g17) (sr_gv_const (by omega)) (by omega)
      refine sr_storeThen B (((t / I : ℕ) : ℤ)) ?_
        ⟨sr_gv_var g17, sr_gv_var ((e5 10 (by decide)).trans h10), by omega⟩ (by light_time)
      refine sr_storeThen (B + 1) 0 ?_
        ⟨gB 1 _ (by omega), sr_gv_const (c := 0) (by omega), by omega⟩ (by light_time)
      have hmdx : μ (MD + x) = md x := by rw [hμ _ (by omega)]; exact hmd x hxQ
      have hmdx' : Function.update (Function.update μ B ((t / I : ℕ) : ℤ)) (B + 1) 0 (MD + x) =
          md x := by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hmdx
      refine sr_storeThen (B + 2) (md x : ℤ) ?_
        ⟨gB 2 _ (by omega), sr_gv_load (sr_gv_addN (sr_gv_var ((e5 4 (by decide)).trans h4))
          (sr_gv_var g16') (by omega)) (by omega) hmdx', by omega⟩ (by light_time)
      refine sr_storeThen (B + 3) (((t % I : ℕ) : ℤ)) ?_
        ⟨gB 3 _ (by omega), sr_gv_var ((e5 11 (by decide)).trans h11), by omega⟩ (by light_time)
      refine sr_set ((cnt + 1 : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_var ((e5 12 (by decide)).trans h12)) (sr_gv_const (c := 1) hw1)
          (by omega)) (by light_time)
      refine ⟨fun i hi => ?_, by simp, fun a ha => ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Function.update_of_ne (show i ≠ 12 by omega)]; exact e5 i (by omega)
      · dsimp only
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      · dsimp only
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_self]
      · dsimp only
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]
      · dsimp only
        rw [Function.update_of_ne (by omega), Function.update_self]
        rfl
      · dsimp only
        rw [Function.update_self]
    · rintro ⟨l6, μ6⟩ ⟨g6, g12, hfr, w0, w1, w2, w3⟩
      dsimp only at g6 g12 hfr w0 w1 w2 w3
      refine (hrest l6 μ6 (cnt + 1) g6 g12).mono (by light_time) ?_
      rintro ⟨l7, μ7⟩ ⟨a1, a2, a3, a4, a5, a6⟩
      dsimp only at a1 a2 a3 a4 a5 a6
      subst a6
      have hc : sr2pcGenCond lsF leF mk I t := ⟨hlt, hmkt⟩
      refine ⟨a1, a2, a3, a4, by show l7 12 = _; rw [a5, if_pos hc], fun h => absurd hc h,
        fun _ => ⟨hfr, w0, w1, w2, w3⟩⟩
  · -- nothing is written
    refine sr_next 20 (Q1 := fun σ => σ.mem = μ ∧ σ.loc = l1) ?_ (by light_time) ?_
    · refine Ends.ite 10 ⟨trivial, hle_g.1⟩ ?_ ?_ (by simp only [Cond.cost, Expr.cost]; omega)
      · intro hc
        change l1 13 < (M (v 0 +' v 9 +' k 1)).val ⟨l1, μ⟩ at hc
        rw [hle_g.2, g13] at hc
        have hlt : lsF t < leF t := by exact_mod_cast hc
        have hmkf : mk (t % I) = false := by
          cases h : mk (t % I)
          · rfl
          · exact absurd ⟨hlt, h⟩ hcond
        have hmkm : μ (MK + t % I) = 0 := by
          rw [hμ _ (by omega), hmk _ hiI, hmkf]; rfl
        have gmk : SrGives lim ⟨l1, μ⟩ (M (v 3 +' v 11)) 0 :=
          sr_gv_load (sr_gv_addN (sr_gv_var ((e1 3 (by decide)).trans h3))
            (sr_gv_var ((e1 11 (by decide)).trans h11)) (by omega)) (by omega) hmkm
        refine Ends.ite 0 ⟨gmk.1, sr_gv_const (c := 1) hw1 |>.1⟩ ?_ ?_ (by light_time)
        · intro hc2
          change (M (v 3 +' v 11)).val ⟨l1, μ⟩ = ((1 : ℕ) : ℤ) at hc2
          rw [gmk.2] at hc2; norm_num at hc2
        · intro _; exact Ends.skip ⟨rfl, rfl⟩
      · intro _; exact Ends.skip ⟨rfl, rfl⟩
    · rintro ⟨l6, μ6⟩ ⟨hμ6, hl6⟩
      dsimp only at hμ6 hl6
      subst μ6 l6
      refine (hrest l1 μ cnt (fun i hi => e1 i (by omega)) ((e1 12 (by decide)).trans h12)).mono
        (by light_time) ?_
      rintro ⟨l7, μ7⟩ ⟨a1, a2, a3, a4, a5, a6⟩
      dsimp only at a1 a2 a3 a4 a5 a6
      refine ⟨a1, a2, a3, a4, by show l7 12 = _; rw [a5, if_neg hcond, Nat.add_zero], fun _ => a6,
        fun h => absurd h hcond⟩

lemma sr2pcGenRec_snoc {μ μ' : ℕ → ℤ} {OUT I : ℕ} {dF : ℕ → ℕ} {G : List ℕ} {t : ℕ}
    (hrec : sr2pcGenRec μ OUT I dF G) (hfr : ∀ a < OUT + 5 * G.length, μ' a = μ a)
    (w0 : μ' (OUT + 5 * G.length) = ((t / I : ℕ) : ℤ)) (w1 : μ' (OUT + 5 * G.length + 1) = 0)
    (w2 : μ' (OUT + 5 * G.length + 2) = (dF t : ℤ))
    (w3 : μ' (OUT + 5 * G.length + 3) = ((t % I : ℕ) : ℤ)) :
    sr2pcGenRec μ' OUT I dF (G ++ [t]) := by
  intro c hc
  rw [List.length_append, List.length_singleton] at hc
  rcases Nat.lt_or_ge c G.length with h | h
  · rw [List.getElem_append_left h]
    obtain ⟨a0, a1, a2, a3⟩ := hrec c h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hfr _ (by omega)]; exact a0
    · rw [hfr _ (by omega)]; exact a1
    · rw [hfr _ (by omega)]; exact a2
    · rw [hfr _ (by omega)]; exact a3
  · have hcG : c = G.length := by omega
    subst hcG
    rw [List.getElem_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    exact ⟨w0, w1, w2, w3⟩

set_option maxHeartbeats 3200000 in
/-- **The generator procedure.** -/
theorem sr2pcGen_meets {lim : Limits} {P : Program} {p d : ℕ} {μ : ℕ → ℤ}
    {LO LV TT MK MD OUT N I Q : ℕ} {lsF leF evF TvF md : ℕ → ℕ} {mk : ℕ → Bool}
    (hp : P[p]? = some sr2pcGenBody)
    (hin : Sr2pcGenIn lim μ LO LV TT MK MD OUT N I Q lsF leF evF TvF md mk) :
    Meets lim P p d [(LO : ℤ), LV, TT, MK, MD, OUT, N, I, Q] μ (210 * N + 30) fun r μ' =>
      r = ((sr2pcGenL lsF leF mk I N).length : ℤ) ∧
      sr2pcGenRec μ' OUT I (sr2pcGenD evF TvF md I Q) (sr2pcGenL lsF leF mk I N) ∧
      ∀ a, (a < OUT ∨ OUT + 5 * N ≤ a) → μ' a = μ a := by
  have hsw := hin.hsw
  have hQw := hin.hQw
  obtain ⟨y1, y2, y3, y4, y5⟩ := hin.lay
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  refine Meets.of_body hp ?_
  unfold sr2pcGenBody
  set loc0 := frame [(LO : ℤ), LV, TT, MK, MD, OUT, N, I, Q] with hloc0
  have f0 : loc0 0 = LO := by simp [hloc0, frame]
  have f1 : loc0 1 = LV := by simp [hloc0, frame]
  have f2 : loc0 2 = TT := by simp [hloc0, frame]
  have f3 : loc0 3 = MK := by simp [hloc0, frame]
  have f4 : loc0 4 = MD := by simp [hloc0, frame]
  have f5 : loc0 5 = OUT := by simp [hloc0, frame]
  have f6 : loc0 6 = N := by simp [hloc0, frame]
  have f7 : loc0 7 = I := by simp [hloc0, frame]
  have f8 : loc0 8 = Q := by simp [hloc0, frame]
  refine sr_setThen 0 ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  refine sr_setThen 0 ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  refine sr_setThen 0 ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  refine sr_setThen 0 ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  set G := sr2pcGenL lsF leF mk I with hG
  let Inv (t : ℕ) (σ : State) : Prop :=
    t ≤ N ∧ (∀ i < 9, σ.loc i = loc0 i) ∧ σ.loc 9 = (t : ℤ) ∧ σ.loc 10 = ((t / I : ℕ) : ℤ) ∧
      σ.loc 11 = ((t % I : ℕ) : ℤ) ∧ σ.loc 12 = ((G t).length : ℤ) ∧
      (∀ a, (a < OUT ∨ OUT + 5 * (G t).length ≤ a) → σ.mem a = μ a) ∧
      sr2pcGenRec σ.mem OUT I (sr2pcGenD evF TvF md I Q) (G t)
  have hG0 : G 0 = [] := by simp [hG, sr2pcGenL]
  refine sr_next (N * (3 + 1 + 200) + (3 + 1)) (Q1 := Inv N)
    (Ends.whileConst Inv N 200 ⟨Nat.zero_le _, fun i hi => by
        simp [Function.update_of_ne (show i ≠ 12 by omega),
          Function.update_of_ne (show i ≠ 11 by omega), Function.update_of_ne (show i ≠ 10 by omega),
          Function.update_of_ne (show i ≠ 9 by omega)],
      by simp, by simp, by simp, by simp [hG0], fun a _ => rfl,
      by rw [hG0]; intro c hc; simp at hc⟩ ?_ ?_ le_rfl)
    (by simp only [Expr.cost]; omega) ?_
  · rintro t ⟨lt, μt⟩ ht ⟨-, g8, g9, g10, g11, g12, gfr, grec⟩
    dsimp only at g8 g9 g10 g11 g12 gfr grec
    have g6 : lt 6 = N := (g8 6 (by decide)).trans f6
    refine ⟨⟨trivial, trivial⟩, by change lt 9 < lt 6; rw [g9, g6]; exact_mod_cast ht, ?_⟩
    have hlen := sr2pcGenL_length_le lsF leF mk I t
    refine (sr2pcGenStep_ends (μ0 := μ) (cnt := (G t).length) hin
      ((g8 0 (by decide)).trans f0) ((g8 1 (by decide)).trans f1) ((g8 2 (by decide)).trans f2)
      ((g8 3 (by decide)).trans f3) ((g8 4 (by decide)).trans f4) ((g8 5 (by decide)).trans f5)
      ((g8 7 (by decide)).trans f7) ((g8 8 (by decide)).trans f8) g9 g10 g11 g12 ht hlen
      (fun a ha => gfr a (Or.inl ha))).mono le_rfl ?_
    rintro ⟨l', μ'⟩ ⟨a1, a2, a3, a4, a5, a6, a7⟩
    dsimp only at a1 a2 a3 a4 a5 a6 a7
    have hsucc : G (t + 1) = G t ++ (if sr2pcGenCond lsF leF mk I t then [t] else []) :=
      sr2pcGenL_succ lsF leF mk I t
    refine ⟨by omega, fun i hi => (a1 i hi).trans (g8 i hi), a2, a3, a4, ?_, ?_, ?_⟩
    · show l' 12 = _
      rw [a5, hsucc]
      by_cases hc : sr2pcGenCond lsF leF mk I t <;> simp [hc]
    · by_cases hc : sr2pcGenCond lsF leF mk I t
      · obtain ⟨hfr, -⟩ := a7 hc
        rw [hsucc, if_pos hc, List.length_append, List.length_singleton]
        intro a ha
        show μ' a = _
        rw [hfr a (by omega)]; exact gfr a (by omega)
      · rw [a6 hc, hsucc, if_neg hc, List.append_nil]; exact gfr
    · by_cases hc : sr2pcGenCond lsF leF mk I t
      · obtain ⟨hfr, w0, w1, w2, w3⟩ := a7 hc
        rw [hsucc, if_pos hc]
        exact sr2pcGenRec_snoc grec (fun a ha => hfr a (Or.inl ha)) w0 w1 w2 w3
      · rw [a6 hc, hsucc, if_neg hc, List.append_nil]; exact grec
  · rintro ⟨lf, μf⟩ hI
    have hI' := hI
    obtain ⟨-, g8, g9, -⟩ := hI'
    change lf 9 = _ at g9
    have g6 : lf 6 = N := (g8 6 (by decide)).trans f6
    exact ⟨⟨trivial, trivial⟩, by change ¬ lf 9 < lf 6; rw [g9, g6]; exact lt_irrefl _, hI⟩
  · rintro ⟨lf, μf⟩ ⟨-, -, -, -, -, g12, gfr, grec⟩
    dsimp only at g12 gfr grec
    have hlen : (G N).length ≤ N := sr2pcGenL_length_le lsF leF mk I N
    refine Ends.setLast ⟨by simp [Expr.val, g12], grec, fun a ha => gfr a (by omega)⟩
      (by simp [Expr.Safe]) (by light_time)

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
# Merge (W: `sr2sp_merge_rate`), list math (`ModSr2StepCorrMergeMath`)

* **Binary descent** (`sr2mgBit`): `x % 2^{b+1} = x % 2^b + 2^b · bit_b x`.
* **Stable passes** (`sr2mgPass`): a counting-sort pass by a key is a permutation, and a list sorted
  by a rank `rk < K` becomes sorted by `key · K + rk` (LSD radix).
* **Counting sort in memory**: the scatter list of `akkBuildCsr_ends` read through `ORD` is the pass
  (`sr2mg_flat_getElem`, `sr2mg_flat_map`).
* **Groups** (`sr2mgStarts`): in a list sorted by a rank, the runs of equal rank start at the
  positions where the rank changes; the run of a start holds exactly the elements of its rank.
-/

namespace APSPResearch.Modular.SharedRows

open APSPResearch.Modular

/-! ## 1. Bits -/

/-- Bit `b` of `x`. -/
def sr2mgBit (x b : ℕ) : ℕ := x / 2 ^ b % 2

lemma sr2mgBit_le_one (x b : ℕ) : sr2mgBit x b ≤ 1 := by
  unfold sr2mgBit; have := Nat.mod_lt (x / 2 ^ b) (show 0 < 2 by norm_num); omega

lemma sr2mg_mod_succ (x b : ℕ) : x % 2 ^ (b + 1) = x % 2 ^ b + 2 ^ b * sr2mgBit x b := by
  unfold sr2mgBit
  rw [pow_succ, Nat.mod_mul, Nat.add_comm]

/-- One step of the descent: compare with `2^b`. -/
lemma sr2mg_desc_step (x b : ℕ) :
    (2 ^ b ≤ x % 2 ^ (b + 1) ↔ sr2mgBit x b = 1) ∧
      x % 2 ^ (b + 1) - 2 ^ b * sr2mgBit x b = x % 2 ^ b := by
  have h := sr2mg_mod_succ x b
  have hlt : x % 2 ^ b < 2 ^ b := Nat.mod_lt _ (by positivity)
  have hb := sr2mgBit_le_one x b
  refine ⟨⟨fun h' => ?_, fun h' => ?_⟩, by omega⟩
  · rcases Nat.lt_or_ge (sr2mgBit x b) 1 with h1 | h1
    · have : sr2mgBit x b = 0 := by omega
      rw [this] at h; omega
    · omega
  · rw [h', mul_one] at h; omega

lemma sr2mg_mod_mod_of_le {x a b : ℕ} (h : a ≤ b) : x % 2 ^ b % 2 ^ a = x % 2 ^ a :=
  Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 h)

/-! ## 2. Stable passes -/

/-- A stable counting-sort pass by `key` with `nB` buckets. -/
def sr2mgPass (key : ℕ → ℕ) (nB : ℕ) (l : List ℕ) : List ℕ :=
  (List.range nB).flatMap fun b => l.filter fun a => key a == b

lemma sr2mgPass_count (key : ℕ → ℕ) (l : List ℕ) (a : ℕ) :
    ∀ m, (sr2mgPass key m l).count a = if key a < m then l.count a else 0 := by
  intro m
  induction m with
  | zero => simp [sr2mgPass]
  | succ m ih =>
    unfold sr2mgPass at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.count_append, ih]
    by_cases h2 : key a = m
    · rw [List.count_filter (by simp [h2])]
      rw [if_neg (by omega), if_pos (by omega)]; omega
    · have hz : (l.filter fun a => key a == m).count a = 0 :=
        List.count_eq_zero_of_not_mem (by simp [h2])
      rw [hz]
      by_cases h1 : key a < m
      · rw [if_pos h1, if_pos (by omega)]; omega
      · rw [if_neg h1, if_neg (by omega)]

theorem sr2mgPass_perm {key : ℕ → ℕ} {nB : ℕ} {l : List ℕ} (h : ∀ a ∈ l, key a < nB) :
    (sr2mgPass key nB l).Perm l := by
  rw [List.perm_iff_count]
  intro a
  rw [sr2mgPass_count]
  split_ifs with ha
  · rfl
  · rw [List.count_eq_zero_of_not_mem]
    exact fun hm => ha (h a hm)

/-- **LSD radix step.** -/
theorem sr2mgPass_sorted {key rk : ℕ → ℕ} {nB K : ℕ} {l : List ℕ} (hrk : ∀ a ∈ l, rk a < K)
    (hs : l.Pairwise fun a b => rk a ≤ rk b) :
    (sr2mgPass key nB l).Pairwise fun a b => key a * K + rk a ≤ key b * K + rk b := by
  unfold sr2mgPass
  rw [List.pairwise_flatMap]
  refine ⟨fun b _ => ?_, ?_⟩
  · refine (hs.filter _).imp_of_mem ?_
    intro x y hx hy hxy
    simp only [List.mem_filter, beq_iff_eq] at hx hy
    rw [hx.2, hy.2]; omega
  · refine List.pairwise_lt_range.imp_of_mem ?_
    intro b1 b2 _ _ hb x hx y hy
    simp only [List.mem_filter, beq_iff_eq] at hx hy
    have h1 := hrk x hx.1
    rw [hx.2, hy.2]
    have : (b1 + 1) * K ≤ b2 * K := Nat.mul_le_mul_right _ hb
    rw [Nat.succ_mul] at this
    omega

/-! ## 3. The counting sort in memory -/

/-- Reading the concatenated buckets at an offset. -/
theorem sr2mg_flat_getElem (key : ℕ → ℕ) (len : ℕ) :
    ∀ m (b k : ℕ), b < m → k < (akkCsr_bucket key len b).length →
      ((List.range m).flatMap (akkCsr_bucket key len)).getD (akkCsr_off key len b + k) 0 =
        (akkCsr_bucket key len b).getD k 0 := by
  have hlen : ∀ m, ((List.range m).flatMap (akkCsr_bucket key len)).length =
      akkCsr_off key len m := by
    intro m
    unfold akkCsr_off akkCsr_cnt
    rw [List.length_flatMap]
  intro m
  induction m with
  | zero => intro b k hb; omega
  | succ m ih =>
    intro b k hb hk
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_or_ge b m with hbm | hbm
    · have hlt : akkCsr_off key len b + k < akkCsr_off key len m := by
        have h1 : akkCsr_off key len (b + 1) ≤ akkCsr_off key len m := akkCsr_off_mono key len hbm
        rw [akkCsr_off_succ] at h1
        unfold akkCsr_cnt at h1; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen]; exact hlt),
        ← List.getD_eq_getElem?_getD]
      exact ih b k hbm hk
    · have hb' : b = m := by omega
      subst hb'
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]; omega), hlen,
        Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]

/-- Every position of the concatenation lies in a bucket. -/
theorem sr2mg_flat_cover (key : ℕ → ℕ) (len nB : ℕ) (hkey : ∀ t < len, key t < nB) :
    ∀ s < len, ∃ b < nB, ∃ k < (akkCsr_bucket key len b).length, s = akkCsr_off key len b + k := by
  intro s hs
  have htot := akkCsr_off_total key len nB hkey
  -- the largest `b` with `off b ≤ s`
  have : ∀ m ≤ nB, akkCsr_off key len m ≤ s →
      ∃ b < nB, ∃ k < (akkCsr_bucket key len b).length, s = akkCsr_off key len b + k := by
    intro m hm hoff
    induction h : nB - m generalizing m with
    | zero =>
      have : m = nB := by omega
      subst this; omega
    | succ e ih =>
      by_cases hn : s < akkCsr_off key len (m + 1)
      · rw [akkCsr_off_succ] at hn
        exact ⟨m, by omega, s - akkCsr_off key len m, by unfold akkCsr_cnt at hn; omega, by omega⟩
      · exact ih (m + 1) (by omega) (by omega) (by omega)
  exact this 0 (Nat.zero_le _) (by rw [akkCsr_off_zero]; omega)

/-- The scatter list read through `ORD` is the pass. -/
theorem sr2mg_flat_map (ord : List ℕ) (key : ℕ → ℕ) (nB : ℕ) :
    ((List.range nB).flatMap (akkCsr_bucket (fun t => key (ord.getD t 0)) ord.length)).map
        (fun t => ord.getD t 0) = sr2mgPass key nB ord := by
  unfold sr2mgPass
  rw [List.map_flatMap]
  congr 1
  funext b
  unfold akkCsr_bucket
  have hord : ord = (List.range ord.length).map (fun t => ord.getD t 0) := by
    apply List.ext_getElem (by simp)
    intro n h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  conv_rhs => rw [hord]
  rw [List.filter_map]
  rfl

/-! ## 4. Groups -/

section Groups

variable (rk : ℕ → ℕ) (ord : List ℕ)

/-- Position `s` starts a run (of equal rank). -/
def sr2mgIsStart (s : ℕ) : Bool :=
  s == 0 || rk (ord.getD s 0) != rk (ord.getD (s - 1) 0)

/-- The run starts below `s`. -/
def sr2mgSt (s : ℕ) : List ℕ := (List.range s).filter (sr2mgIsStart rk ord)

lemma sr2mgSt_succ (s : ℕ) :
    sr2mgSt rk ord (s + 1) =
      sr2mgSt rk ord s ++ (if sr2mgIsStart rk ord s then [s] else []) := by
  unfold sr2mgSt
  rw [List.range_succ, List.filter_append]
  split_ifs with h <;> simp [h]

lemma sr2mgSt_lt {s q : ℕ} (hq : q < (sr2mgSt rk ord s).length) :
    (sr2mgSt rk ord s)[q] < s := by
  have := List.getElem_mem hq
  unfold sr2mgSt at this
  simp only [List.mem_filter, List.mem_range] at this
  exact this.1

lemma sr2mgSt_start {s q : ℕ} (hq : q < (sr2mgSt rk ord s).length) :
    sr2mgIsStart rk ord (sr2mgSt rk ord s)[q] = true := by
  have := List.getElem_mem hq
  unfold sr2mgSt at this
  simp only [List.mem_filter] at this
  exact this.2

lemma sr2mgSt_sorted (s : ℕ) : (sr2mgSt rk ord s).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

lemma sr2mgSt_strict {s q q' : ℕ} (hqq : q < q') (hq' : q' < (sr2mgSt rk ord s).length) :
    (sr2mgSt rk ord s)[q] < (sr2mgSt rk ord s)[q'] :=
  List.pairwise_iff_getElem.1 (sr2mgSt_sorted rk ord s) q q' (by omega) hq' hqq

lemma sr2mgSt_mem {s t : ℕ} (ht : t < s) (hst : sr2mgIsStart rk ord t = true) :
    ∃ q, ∃ hq : q < (sr2mgSt rk ord s).length, (sr2mgSt rk ord s)[q] = t := by
  have : t ∈ sr2mgSt rk ord s := by
    unfold sr2mgSt; simp [List.mem_filter, ht, hst]
  obtain ⟨q, hq, h⟩ := List.mem_iff_getElem.1 this
  exact ⟨q, hq, h⟩

/-- The end of run `q` (of the starts below `n`). -/
def sr2mgEnd (n q : ℕ) : ℕ := (sr2mgSt rk ord n).getD (q + 1) n

variable {rk ord}

lemma sr2mgSt_zero_start (_s : ℕ) : sr2mgIsStart rk ord 0 = true := by
  simp [sr2mgIsStart]



lemma sr2mgEnd_gt {n q : ℕ} (hq : q < (sr2mgSt rk ord n).length) :
    (sr2mgSt rk ord n)[q] < sr2mgEnd rk ord n q := by
  unfold sr2mgEnd
  by_cases h : q + 1 < (sr2mgSt rk ord n).length
  · rw [List.getD_eq_getElem _ _ h]; exact sr2mgSt_strict rk ord (by omega) h
  · rw [List.getD_eq_default _ _ (by omega)]; exact sr2mgSt_lt rk ord hq

lemma sr2mgEnd_le {n q : ℕ} (hq : q < (sr2mgSt rk ord n).length) : sr2mgEnd rk ord n q ≤ n := by
  unfold sr2mgEnd
  by_cases h : q + 1 < (sr2mgSt rk ord n).length
  · rw [List.getD_eq_getElem _ _ h]; exact (sr2mgSt_lt rk ord h).le
  · rw [List.getD_eq_default _ _ (by omega)]

/-- No start strictly inside a run. -/
lemma sr2mg_no_start_inside {n q s : ℕ} (hq : q < (sr2mgSt rk ord n).length)
    (h1 : (sr2mgSt rk ord n)[q] < s) (h2 : s < sr2mgEnd rk ord n q) :
    sr2mgIsStart rk ord s = false := by
  by_contra hc
  rw [Bool.not_eq_false] at hc
  have hsn : s < n := lt_of_lt_of_le h2 (sr2mgEnd_le hq)
  obtain ⟨q', hq', hq's⟩ := sr2mgSt_mem (rk := rk) (ord := ord) hsn hc
  rcases Nat.lt_trichotomy q' q with h | h | h
  · have := sr2mgSt_strict rk ord h hq; omega
  · subst h; omega
  · unfold sr2mgEnd at h2
    by_cases h3 : q + 1 < (sr2mgSt rk ord n).length
    · rw [List.getD_eq_getElem _ _ h3] at h2
      rcases Nat.eq_or_lt_of_le (show q + 1 ≤ q' by omega) with h4 | h4
      · subst h4; omega
      · have := sr2mgSt_strict rk ord h4 hq'; omega
    · omega

/-- Ranks are constant on a run. -/
lemma sr2mg_rank_run {n q : ℕ} (hq : q < (sr2mgSt rk ord n).length) :
    ∀ s, (sr2mgSt rk ord n)[q] ≤ s → s < sr2mgEnd rk ord n q →
      rk (ord.getD s 0) = rk (ord.getD (sr2mgSt rk ord n)[q] 0) := by
  intro s h1 h2
  induction s with
  | zero =>
    have : (sr2mgSt rk ord n)[q] = 0 := by omega
    rw [this]
  | succ s ih =>
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · rw [h]
    · have hns := sr2mg_no_start_inside hq h h2
      simp only [sr2mgIsStart, Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
        at hns
      rw [hns.2, Nat.add_sub_cancel]
      exact ih (by omega) (by omega)

/-- Every position lies in a run. -/
lemma sr2mg_run_cover {n s : ℕ} (hs : s < n) :
    ∃ q, ∃ hq : q < (sr2mgSt rk ord n).length, (sr2mgSt rk ord n)[q] ≤ s ∧
      s < sr2mgEnd rk ord n q := by
  -- the last start `≤ s`
  have key : ∀ e t, s - t ≤ e → t ≤ s → sr2mgIsStart rk ord t = true →
      ∃ q, ∃ hq : q < (sr2mgSt rk ord n).length,
      (sr2mgSt rk ord n)[q] ≤ s ∧ s < sr2mgEnd rk ord n q := by
    intro e
    induction e with
    | zero =>
      intro t h ht hst
      have hts : t = s := by omega
      subst hts
      obtain ⟨q, hq, hqt⟩ := sr2mgSt_mem (rk := rk) (ord := ord) hs hst
      exact ⟨q, hq, by omega, by have := sr2mgEnd_gt hq; omega⟩
    | succ e ih =>
      intro t h ht hst
      obtain ⟨q, hq, hqt⟩ := sr2mgSt_mem (rk := rk) (ord := ord) (by omega : t < n) hst
      by_cases hend : s < sr2mgEnd rk ord n q
      · exact ⟨q, hq, by omega, hend⟩
      · have hq1 : q + 1 < (sr2mgSt rk ord n).length := by
          by_contra hc
          unfold sr2mgEnd at hend
          rw [List.getD_eq_default _ _ (by omega)] at hend
          omega
        have he : sr2mgEnd rk ord n q = (sr2mgSt rk ord n)[q + 1] := by
          unfold sr2mgEnd; rw [List.getD_eq_getElem _ _ hq1]
        have hgt := sr2mgEnd_gt hq
        have hst' := sr2mgSt_start rk ord hq1
        rw [← he] at hst'
        exact ih _ (by omega) (by omega) hst'
  exact key s 0 (by omega) (Nat.zero_le _) (sr2mgSt_zero_start 0)

/-- Runs have strictly increasing ranks in a sorted list. -/
lemma sr2mg_rank_strict {n q q' : ℕ} (hn : n ≤ ord.length)
    (hs : ord.Pairwise fun a b => rk a ≤ rk b) (hqq : q < q')
    (hq' : q' < (sr2mgSt rk ord n).length) :
    rk (ord.getD (sr2mgSt rk ord n)[q] 0) < rk (ord.getD (sr2mgSt rk ord n)[q'] 0) := by
  have hmono : ∀ s t, s ≤ t → t < ord.length → rk (ord.getD s 0) ≤ rk (ord.getD t 0) := by
    intro s t hst ht
    rcases Nat.eq_or_lt_of_le hst with h | h
    · rw [h]
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ ht]
      exact List.pairwise_iff_getElem.1 hs s t (by omega) ht h
  have hq : q < (sr2mgSt rk ord n).length := by omega
  have hlt := sr2mgSt_strict rk ord hqq hq'
  have hst := sr2mgSt_start rk ord hq'
  have hpos : 0 < (sr2mgSt rk ord n)[q'] := by omega
  have hn' := sr2mgSt_lt rk ord hq'
  simp only [sr2mgIsStart, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hst
  rcases hst with h0 | hne
  · omega
  · have h1 := hmono (sr2mgSt rk ord n)[q] ((sr2mgSt rk ord n)[q'] - 1) (by omega) (by omega)
    have h2 := hmono ((sr2mgSt rk ord n)[q'] - 1) (sr2mgSt rk ord n)[q'] (by omega) (by omega)
    omega

/-- **The run of a start holds exactly the elements of its rank** (in a sorted duplicate-free
list of length `n`). -/
theorem sr2mg_run_mem {n q : ℕ} (hn : n = ord.length) (hs : ord.Pairwise fun a b => rk a ≤ rk b)
    (hq : q < (sr2mgSt rk ord n).length) (a : ℕ) :
    (∃ s, (sr2mgSt rk ord n)[q] ≤ s ∧ s < sr2mgEnd rk ord n q ∧ ord.getD s 0 = a) ↔
      a ∈ ord ∧ rk a = rk (ord.getD (sr2mgSt rk ord n)[q] 0) := by
  constructor
  · rintro ⟨s, h1, h2, rfl⟩
    have hsn : s < ord.length := by have := sr2mgEnd_le hq; omega
    refine ⟨by rw [List.getD_eq_getElem _ _ hsn]; exact List.getElem_mem hsn, ?_⟩
    exact sr2mg_rank_run hq s h1 h2
  · rintro ⟨ha, hr⟩
    obtain ⟨s, hs', rfl⟩ := List.mem_iff_getElem.1 ha
    obtain ⟨q', hq', h1, h2⟩ := sr2mg_run_cover (rk := rk) (ord := ord) (show s < n by omega)
    have hr' := sr2mg_rank_run hq' s h1 h2
    rw [← List.getD_eq_getElem _ 0 hs'] at hr
    have : q' = q := by
      rcases Nat.lt_trichotomy q' q with h | h | h
      · have := sr2mg_rank_strict (show n ≤ ord.length by omega) hs h hq; omega
      · exact h
      · have := sr2mg_rank_strict (show n ≤ ord.length by omega) hs h hq'; omega
    subst this
    exact ⟨s, h1, h2, by rw [List.getD_eq_getElem _ _ hs']⟩

end Groups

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
# Merge: the binary descent (`ModSr2StepCorrMergeDesc`)

`desc(x, w, w', POW, BB)` (`x < 2^w`, powers `2^0 … 2^{w−1}` at `POW`) walks the bits of `x` from
`w − 1` down to `0` by comparing with `2^b`, writes bit `b` of `x` at `BB + b` for `b < w'`, and
returns `x mod 2^{w'}`. Cost `30 w + 10`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The memory with bits `lo ≤ b < hi` of `x` written at `BB + b`. -/
def sr2mgBitsMem (μ : ℕ → ℤ) (BB x lo hi : ℕ) : ℕ → ℤ := fun a =>
  if BB + lo ≤ a ∧ a < BB + hi then (sr2mgBit x (a - BB) : ℤ) else μ a

lemma sr2mgBitsMem_empty {μ : ℕ → ℤ} {BB x lo hi : ℕ} (h : hi ≤ lo) :
    sr2mgBitsMem μ BB x lo hi = μ := by
  funext a; unfold sr2mgBitsMem; rw [if_neg (by omega)]

lemma sr2mgBitsMem_step {μ : ℕ → ℤ} {BB x c hi : ℕ} (h : c < hi) :
    Function.update (sr2mgBitsMem μ BB x (c + 1) hi) (BB + c) (sr2mgBit x c : ℤ) =
      sr2mgBitsMem μ BB x c hi := by
  funext a
  unfold sr2mgBitsMem
  by_cases ha : a = BB + c
  · subst ha; rw [Function.update_self, if_pos (by omega), Nat.add_sub_cancel_left]
  · rw [Function.update_of_ne ha]
    by_cases h1 : BB + (c + 1) ≤ a ∧ a < BB + hi
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]

lemma sr2mgBitsMem_high {μ : ℕ → ℤ} {BB x c hi : ℕ} (h : hi ≤ c) :
    sr2mgBitsMem μ BB x (c + 1) hi = sr2mgBitsMem μ BB x c hi := by
  rw [sr2mgBitsMem_empty (by omega), sr2mgBitsMem_empty h]

/-- `desc(x, w, w', POW, BB)`. Locals: `0 x, 1 b, 2 w', 3 POW, 4 BB, 5 r, 6 pw`. -/
def sr2mgDescBody : Stmt :=
  .set 5 (k 0) ;; .set 6 (k 0) ;;
  .while (k 0 <' v 1)
    (.set 1 (v 1 -' k 1) ;;
     .set 6 (M (v 3 +' v 1)) ;;
     .ite (v 0 <' v 6)
       (.ite (v 1 <' v 2) (.store (v 4 +' v 1) (k 0)) .skip)
       (.set 0 (v 0 -' v 6) ;;
        .ite (v 1 <' v 2) (.store (v 4 +' v 1) (k 1) ;; .set 5 (v 5 +' v 6)) .skip)) ;;
  .set 0 (v 5)

/-- The residue part accumulated above bit `b`. -/
def sr2mgDescR (x w' b : ℕ) : ℕ := x % 2 ^ w' - x % 2 ^ (min b w')

lemma sr2mgDescR_step_hi {x w' c : ℕ} (h : w' ≤ c) : sr2mgDescR x w' c = 0 := by
  unfold sr2mgDescR; rw [min_eq_right h]; simp

lemma sr2mgDescR_step_lo {x w' c : ℕ} (h : c < w') :
    sr2mgDescR x w' c = sr2mgDescR x w' (c + 1) + 2 ^ c * sr2mgBit x c := by
  unfold sr2mgDescR
  rw [min_eq_left h.le, min_eq_left (by omega : c + 1 ≤ w'), sr2mg_mod_succ]
  have h1 : x % 2 ^ (c + 1) ≤ x % 2 ^ w' := by
    rw [← sr2mg_mod_mod_of_le (x := x) (show c + 1 ≤ w' by omega)]
    exact Nat.mod_le _ _
  rw [sr2mg_mod_succ] at h1
  omega

lemma sr2mgDescR_zero (x w' : ℕ) : sr2mgDescR x w' 0 = x % 2 ^ w' := by
  unfold sr2mgDescR; simp [Nat.mod_one]

lemma sr2mgDescR_le (x w' b : ℕ) : sr2mgDescR x w' b ≤ x % 2 ^ w' := by
  unfold sr2mgDescR; omega

theorem sr2mgDesc_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hP : P[p]? = some sr2mgDescBody) {μ : ℕ → ℤ} {x w w' POW BB : ℕ}
    (hx : x < 2 ^ w) (hww'' : w' ≤ w) (hpow : ∀ b < w, μ (POW + b) = ((2 ^ b : ℕ) : ℤ))
    (hdis : POW + w ≤ BB ∨ BB + w' ≤ POW)
    (hsp1 : POW + w ≤ lim.space) (hsp2 : BB + w' ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hww : ((2 ^ w : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(x : ℤ), (w : ℤ), (w' : ℤ), (POW : ℤ), (BB : ℤ)] μ (40 * w + 20)
      (fun r μ' => r = ((x % 2 ^ w' : ℕ) : ℤ) ∧ μ' = sr2mgBitsMem μ BB x 0 w') := by
  refine Meets.of_body hP ?_
  unfold sr2mgDescBody
  have hw1 : (1 : ℤ) ≤ lim.word := by
    have : (1 : ℤ) ≤ ((2 ^ w : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
    omega
  have hxw : x % 2 ^ w' ≤ x := Nat.mod_le _ _
  have hww' : (w : ℤ) ≤ lim.word := by
    have : w < 2 ^ w := Nat.lt_two_pow_self
    have : ((w : ℕ) : ℤ) < ((2 ^ w : ℕ) : ℤ) := by exact_mod_cast this
    omega
  let I : ℕ → State → Prop := fun j σ => j ≤ w ∧ ∃ pw : ℤ, σ = ⟨frame [((x % 2 ^ (w - j) : ℕ) : ℤ),
      ((w - j : ℕ) : ℤ), (w' : ℤ), (POW : ℤ), (BB : ℤ), ((sr2mgDescR x w' (w - j) : ℕ) : ℤ), pw],
      sr2mgBitsMem μ BB x (w - j) w'⟩
  light_set 0
  light_set 0
  refine Ends.next (w * 34 + 4) ((Ends.whileConst (T := w * 34 + 4) (Q := I w) I w 30 ?_ ?_ ?_
    (by light_time)).mono le_rfl (fun σ h => ?_)) (by light_time)
  · refine ⟨Nat.zero_le _, 0, ?_⟩
    simp only [Nat.sub_zero, Nat.mod_eq_of_lt hx, sr2mgDescR_step_hi hww'',
      sr2mgBitsMem_empty hww'', setLocal, Nat.cast_zero]
  · rintro j σ hj ⟨-, pw, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, w - j = c + 1 := ⟨w - j - 1, by omega⟩
    have hc' : w - (j + 1) = c := by omega
    have hcw : c < w := by omega
    have hpc := hpow c hcw
    have hm : sr2mgBitsMem μ BB x (c + 1) w' (POW + c) = ((2 ^ c : ℕ) : ℤ) := by
      unfold sr2mgBitsMem; rw [if_neg (by omega), hpc]
    have h2c : 2 ^ c < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) hcw
    have hxc : x % 2 ^ (c + 1) ≤ x := Nat.mod_le _ _
    obtain ⟨hstep1, hstep2⟩ := sr2mg_desc_step x c
    have hbit := sr2mgBit_le_one x c
    have hRle := sr2mgDescR_le x w' c
    have hRle1 := sr2mgDescR_le x w' (c + 1)
    refine ⟨by simp; omega, by simp; omega, ?_⟩
    rw [hc]
    light_set ((c : ℕ) : ℤ)
    light_head
    refine Ends.setToThen ((2 ^ c : ℕ) : ℤ) ?_ ?_ ?_
    on_goal 2 => simp [Limits.Addr, abs_le, hm]; omega
    on_goal 2 => light_time
    light_if h1 h2 : (((x % 2 ^ (c + 1) : ℕ) : ℤ) < ((2 ^ c : ℕ) : ℤ))
    · have h1 : x % 2 ^ (c + 1) < 2 ^ c := by exact_mod_cast h1
      have hb0 : sr2mgBit x c = 0 := by
        rcases Nat.lt_or_ge (sr2mgBit x c) 1 with h | h
        · omega
        · exact absurd (hstep1.2 (by omega)) (by omega)
      have hxm : x % 2 ^ (c + 1) = x % 2 ^ c := by rw [hb0] at hstep2; simpa using hstep2
      light_if h3 h4 : (c < w')
      · light_store (BB + c) 0
        refine ⟨by omega, (2 ^ c : ℕ), ?_⟩
        rw [hc']
        simp only [setLocal, hxm]
        rw [sr2mgDescR_step_lo h3, hb0, mul_zero, add_zero]
        congr 1
        rw [← sr2mgBitsMem_step h3, hb0]; rfl
      · light_skip
        refine ⟨by omega, (2 ^ c : ℕ), ?_⟩
        rw [hc']
        simp only [setLocal, hxm]
        rw [sr2mgDescR_step_hi (by omega), sr2mgDescR_step_hi (by omega), sr2mgBitsMem_high (by omega)]
    · have h2 : ¬ x % 2 ^ (c + 1) < 2 ^ c := fun h => h2 (by exact_mod_cast h)
      have hb1 : sr2mgBit x c = 1 := hstep1.1 (by omega)
      have hxm : x % 2 ^ (c + 1) - 2 ^ c = x % 2 ^ c := by rw [hb1, mul_one] at hstep2; exact hstep2
      have e1 : ((x % 2 ^ (c + 1) : ℕ) : ℤ) - ((2 ^ c : ℕ) : ℤ) = ((x % 2 ^ c : ℕ) : ℤ) := by
        rw [← hxm, Nat.cast_sub (by omega)]
      have e2 : ((x % 2 ^ c : ℕ) : ℤ) ≤ (x : ℤ) := by exact_mod_cast Nat.mod_le _ _
      push_cast at e1 e2
      light_set ((x % 2 ^ c : ℕ) : ℤ)
      light_if h3 h4 : (c < w')
      · light_store (BB + c) 1
        have e3 : ((sr2mgDescR x w' (c + 1) : ℕ) : ℤ) + 2 ^ c = ((sr2mgDescR x w' c : ℕ) : ℤ) := by
          rw [sr2mgDescR_step_lo h3, hb1]; push_cast; ring
        light_set ((sr2mgDescR x w' c : ℕ) : ℤ)
        refine ⟨by omega, (2 ^ c : ℕ), ?_⟩
        rw [hc']
        simp only [setLocal]
        congr 1
        rw [← sr2mgBitsMem_step h3, hb1]; rfl
      · light_skip
        refine ⟨by omega, (2 ^ c : ℕ), ?_⟩
        rw [hc']
        simp only [setLocal]
        rw [sr2mgDescR_step_hi (by omega), sr2mgDescR_step_hi (by omega), sr2mgBitsMem_high (by omega)]
  · rintro σ ⟨hle, pw, rfl⟩
    exact ⟨by simp; omega, by simp, hle, pw, rfl⟩
  · obtain ⟨-, pw, rfl⟩ := h
    light_set ((x % 2 ^ w' : ℕ) : ℤ) using sr2mgDescR_zero
    exact ⟨by simp, by simp⟩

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
# Merge: extracting the records of one side (`ModSr2StepCorrMergeExt`)

The input is a CSR-shaped side: `nCell = cR·q` cells with offsets `off` at `OFF` (cell
`v·q + j`, row `v`, column `j`), the record at position `a` has value `M[VA + a] < 2^w` and name
`M[NA + a]` (`g = 1`) or its column `j` (`g = 0`). One loop with two pointers (`idx` over the
cells, `a` over the positions; `n + nCell` rounds) writes for every record `a`, from `R` on:
`R[a] = val mod 2^{w'}`, `X[a] = name`, `KAP[a] = row·nX + name`, `OKY[a] = row·mO + fO·name`,
the bits `BITS[a·w' + b]` (`b < w'`) and `ORD[a] = a`, where
`X = R + n, KAP = X + n, OKY = KAP + n, BITS = OKY + n, ORD = BITS + n·w'`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. The cell of a position -/

/-- Number of cells that end at or before `a`: the cell of `a`. -/
def sr2mgCellOf (off : ℕ → ℕ) (N a : ℕ) : ℕ := ((Finset.range N).filter fun i => off (i + 1) ≤ a).card

lemma sr2mg_off_mono {off : ℕ → ℕ} {N : ℕ} (h : ∀ i < N, off i ≤ off (i + 1)) :
    ∀ i j, i ≤ j → j ≤ N → off i ≤ off j := by
  intro i j hij hj
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact le_rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (by omega) (by omega)) (h j (by omega))

lemma sr2mgCellOf_eq {off : ℕ → ℕ} {N i a : ℕ} (hm : ∀ i < N, off i ≤ off (i + 1)) (hi : i < N)
    (h1 : off i ≤ a) (h2 : a < off (i + 1)) : sr2mgCellOf off N a = i := by
  have hmono := sr2mg_off_mono hm
  unfold sr2mgCellOf
  have : ((Finset.range N).filter fun i' => off (i' + 1) ≤ a) = Finset.range i := by
    ext i'
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h3, h4⟩
      by_contra hc
      have := hmono (i + 1) (i' + 1) (by omega) (by omega)
      omega
    · intro h3
      exact ⟨by omega, le_trans (hmono (i' + 1) i (by omega) (by omega)) h1⟩
  rw [this, Finset.card_range]

/-! ## 2. Records -/

/-- Name of the record at `a`. -/
def sr2mgNameOf (μ0 : ℕ → ℤ) (off : ℕ → ℕ) (N q g NA a : ℕ) : ℕ :=
  if g = 1 then (μ0 (NA + a)).toNat else sr2mgCellOf off N a % q

/-- The extracted facts of the record at `a` in memory `μ`. -/
def sr2mgRecAt (μ0 μ : ℕ → ℤ) (off : ℕ → ℕ) (N q g NA VA w' nX mO fO R n a : ℕ) : Prop :=
  μ (R + a) = (((μ0 (VA + a)).toNat % 2 ^ w' : ℕ) : ℤ) ∧
  μ (R + n + a) = (sr2mgNameOf μ0 off N q g NA a : ℤ) ∧
  μ (R + n + n + a) = ((sr2mgCellOf off N a / q * nX + sr2mgNameOf μ0 off N q g NA a : ℕ) : ℤ) ∧
  μ (R + n + n + n + a) =
    ((sr2mgCellOf off N a / q * mO + fO * sr2mgNameOf μ0 off N q g NA a : ℕ) : ℤ) ∧
  μ (R + n + n + n + n + n * w' + a) = (a : ℤ) ∧
  ∀ b < w', μ (R + n + n + n + n + a * w' + b) = (sr2mgBit (μ0 (VA + a)).toNat b : ℤ)

/-- The cells written for record `a`. -/
def sr2mgTouch (R n w' a x : ℕ) : Prop :=
  x = R + a ∨ x = R + n + a ∨ x = R + n + n + a ∨ x = R + n + n + n + a ∨
    x = R + n + n + n + n + n * w' + a ∨
    (R + n + n + n + n + a * w' ≤ x ∧ x < R + n + n + n + n + a * w' + w')

lemma sr2mg_bits_lt {a a' w' b : ℕ} (h : a' < a) (hb : b < w') : a' * w' + b < a * w' := by
  have : (a' + 1) * w' ≤ a * w' := Nat.mul_le_mul_right _ h
  rw [Nat.succ_mul] at this; omega

lemma sr2mg_bits_le {a n w' b : ℕ} (h : a < n) (hb : b < w') : a * w' + b < n * w' :=
  sr2mg_bits_lt h hb

/-- Records do not touch each other's cells. -/
lemma sr2mgRecAt_congr {μ0 μ μ' : ℕ → ℤ} {off : ℕ → ℕ} {N q g NA VA w' nX mO fO R n a a' : ℕ}
    (ha : a < n) (ha' : a' < n) (hne : a' ≠ a)
    (hag : ∀ x, ¬ sr2mgTouch R n w' a x → μ' x = μ x)
    (h : sr2mgRecAt μ0 μ off N q g NA VA w' nX mO fO R n a') :
    sr2mgRecAt μ0 μ' off N q g NA VA w' nX mO fO R n a' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hnw : a * w' ≤ n * w' := Nat.mul_le_mul_right _ ha.le
  have hnw' : a' * w' ≤ n * w' := Nat.mul_le_mul_right _ ha'.le
  have hnw2 : a * w' + w' ≤ n * w' := by
    have : (a + 1) * w' ≤ n * w' := Nat.mul_le_mul_right _ ha
    rw [Nat.succ_mul] at this; exact this
  have nt : ∀ x, x < R + n + n + n + n ∨ R + n + n + n + n + n * w' ≤ x → ¬ sr2mgTouch R n w' a x →
      μ' x = μ x := fun x _ h => hag x h
  refine ⟨?_, ?_, ?_, ?_, ?_, fun b hb => ?_⟩
  · rw [hag _ (by unfold sr2mgTouch; omega), h1]
  · rw [hag _ (by unfold sr2mgTouch; omega), h2]
  · rw [hag _ (by unfold sr2mgTouch; omega), h3]
  · rw [hag _ (by unfold sr2mgTouch; omega), h4]
  · rw [hag _ (by unfold sr2mgTouch; omega), h5]
  · rw [hag _ ?_, h6 b hb]
    unfold sr2mgTouch
    have hb' := sr2mg_bits_le ha' hb
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := sr2mg_bits_lt hlt hb; omega
    · have := sr2mg_bits_lt hlt (show w' - 1 < w' by omega)
      omega

/-- The memory after one record of the extraction. -/
def sr2mgExtNew (μr : ℕ → ℤ) (R n w' a xv vv nX mO fO nmv : ℕ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (sr2mgBitsMem μr (R + n + n + n + n + a * w') xv 0 w') (R + a) ((xv % 2 ^ w' : ℕ) : ℤ))
    (R + n + a) (nmv : ℤ)) (R + n + n + a) ((vv * nX + nmv : ℕ) : ℤ))
    (R + n + n + n + a) ((vv * mO + fO * nmv : ℕ) : ℤ)) (R + n + n + n + n + n * w' + a) (a : ℤ)

lemma sr2mgExtNew_out {μr : ℕ → ℤ} {R n w' a xv vv nX mO fO nmv x : ℕ}
    (hx : ¬ sr2mgTouch R n w' a x) : sr2mgExtNew μr R n w' a xv vv nX mO fO nmv x = μr x := by
  unfold sr2mgTouch at hx
  simp only [not_or, not_and, not_lt] at hx
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx
  unfold sr2mgExtNew
  rw [Function.update_of_ne h5, Function.update_of_ne h4, Function.update_of_ne h3,
    Function.update_of_ne h2, Function.update_of_ne h1]
  unfold sr2mgBitsMem
  rw [if_neg (by omega)]

lemma sr2mgExtNew_rec {μ0 μr : ℕ → ℤ} {off : ℕ → ℕ} {N q g NA VA w' nX mO fO R n a : ℕ}
    (ha : a < n) :
    sr2mgRecAt μ0 (sr2mgExtNew μr R n w' a (μ0 (VA + a)).toNat (sr2mgCellOf off N a / q) nX mO fO
      (sr2mgNameOf μ0 off N q g NA a)) off N q g NA VA w' nX mO fO R n a := by
  have haw : a * w' + w' ≤ n * w' := by
    have : (a + 1) * w' ≤ n * w' := Nat.mul_le_mul_right _ ha
    rw [Nat.succ_mul] at this; exact this
  unfold sr2mgRecAt sr2mgExtNew
  refine ⟨?_, ?_, ?_, ?_, ?_, fun b hb => ?_⟩ <;> simp only [Function.update_apply] <;>
    split_ifs <;> first | rfl | (exfalso; omega) | skip
  unfold sr2mgBitsMem
  rw [if_pos (by omega)]
  congr 2; omega

/-! ## 3. The extraction procedure -/

/-- Extraction. Args `[OFF, q, g, NA, VA, w, w', POW, nX, mO, fO, R, n, nCell]` (locals
`0..13`); `14 X, 15 KAP, 16 OKY, 17 BITS, 18 ORD, 19 idx, 20 v, 21 a, 22 j, 23 name, 24 r`. -/
def sr2mgExtBody (iDesc : ℕ) : Stmt :=
  .set 14 (v 11 +' v 12) ;; .set 15 (v 14 +' v 12) ;; .set 16 (v 15 +' v 12) ;;
  .set 17 (v 16 +' v 12) ;; .set 18 (v 17 +' v 12 *' v 6) ;;
  .set 19 (k 0) ;; .set 20 (k 0) ;; .set 21 (k 0) ;; .set 22 (k 0) ;; .set 23 (k 0) ;;
  .set 24 (k 0) ;;
  .while (v 19 <' v 13)
    (.ite (v 21 <' M (v 0 +' v 19 +' k 1))
      (.set 23 (v 2 *' M (v 3 +' v 21) +' (k 1 -' v 2) *' v 22) ;;
       .call iDesc [M (v 4 +' v 21), v 5, v 6, v 7, v 17 +' v 21 *' v 6] 24 ;;
       .store (v 11 +' v 21) (v 24) ;;
       .store (v 14 +' v 21) (v 23) ;;
       .store (v 15 +' v 21) (v 20 *' v 8 +' v 23) ;;
       .store (v 16 +' v 21) (v 20 *' v 9 +' v 10 *' v 23) ;;
       .store (v 18 +' v 21) (v 21) ;;
       .set 21 (v 21 +' k 1))
      (.set 19 (v 19 +' k 1) ;; .set 22 (v 22 +' k 1) ;;
       .ite (v 22 =' v 1) (.set 22 (k 0) ;; .set 20 (v 20 +' k 1)) .skip))

/-- Time of the extraction. -/
def sr2mgExtSteps (n nCell w : ℕ) : ℕ := (n + nCell) * (40 * w + 200) + 100

set_option maxHeartbeats 1600000 in
theorem sr2mgExt_meets {lim : Limits} {P : Program} {p iDesc d : ℕ}
    (hP : P[p]? = some (sr2mgExtBody iDesc)) (hD : P[iDesc]? = some sr2mgDescBody)
    {μ : ℕ → ℤ} {OFF q g NA VA w w' POW nX mO fO R n nCell : ℕ} (off : ℕ → ℕ)
    (hq : 0 < q) (hg : g ≤ 1) (hww : w' ≤ w)
    (hoff : ∀ i ≤ nCell, μ (OFF + i) = (off i : ℤ)) (hm : ∀ i < nCell, off i ≤ off (i + 1))
    (h0 : off 0 = 0) (hn : off nCell = n)
    (hNA : ∀ a < n, g = 1 → 0 ≤ μ (NA + a))
    (hVA : ∀ a < n, 0 ≤ μ (VA + a) ∧ (μ (VA + a)).toNat < 2 ^ w)
    (hpow : ∀ b < w, μ (POW + b) = ((2 ^ b : ℕ) : ℤ))
    (hwd : ∀ a < n, ((sr2mgCellOf off nCell a / q * nX + sr2mgNameOf μ off nCell q g NA a : ℕ) : ℤ)
      ≤ lim.word ∧ ((sr2mgCellOf off nCell a / q * mO + fO * sr2mgNameOf μ off nCell q g NA a : ℕ) : ℤ)
      ≤ lim.word)
    (hrd : OFF + nCell < R ∧ NA + n ≤ R ∧ VA + n ≤ R ∧ POW + w ≤ R)
    (hsp : R + n + n + n + n + n * w' + n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (h2w : ((2 ^ w : ℕ) : ℤ) ≤ lim.word) (hqw : (q : ℤ) ≤ lim.word) (hdp : d + 1 < lim.depth) :
    Meets lim P p d [(OFF : ℤ), (q : ℤ), (g : ℤ), (NA : ℤ), (VA : ℤ), (w : ℤ), (w' : ℤ), (POW : ℤ),
      (nX : ℤ), (mO : ℤ), (fO : ℤ), (R : ℤ), (n : ℤ), (nCell : ℤ)] μ (sr2mgExtSteps n nCell w)
      (fun _ μ' => (∀ a < n, sr2mgRecAt μ μ' off nCell q g NA VA w' nX mO fO R n a) ∧
        ∀ x, (x < R ∨ R + n + n + n + n + n * w' + n ≤ x) → μ' x = μ x) := by
  refine Meets.of_body hP ?_
  unfold sr2mgExtBody sr2mgExtSteps
  have hw1 : (1 : ℤ) ≤ lim.word := by
    have : (1 : ℤ) ≤ ((2 ^ w : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
    omega
  obtain ⟨hr1, hr2, hr3, hr4⟩ := hrd
  have hnwc : ((n * w' : ℕ) : ℤ) = (n : ℤ) * (w' : ℤ) := by push_cast; ring
  have hmono := sr2mg_off_mono hm
  set E := R + n + n + n + n + n * w' + n with hE
  light_set ((R + n : ℕ) : ℤ)
  light_set ((R + n + n : ℕ) : ℤ)
  light_set ((R + n + n + n : ℕ) : ℤ)
  light_set ((R + n + n + n + n : ℕ) : ℤ)
  light_set ((R + n + n + n + n + n * w' : ℕ) : ℤ)
  light_set 0
  light_set 0
  light_set 0
  light_set 0
  light_set 0
  light_set 0
  let F : ℕ → ℕ → ℕ → ℕ → ℤ → ℤ → List ℤ := fun idx vv a j nm rr =>
    [(OFF : ℤ), (q : ℤ), (g : ℤ), (NA : ℤ), (VA : ℤ), (w : ℤ), (w' : ℤ), (POW : ℤ), (nX : ℤ),
      (mO : ℤ), (fO : ℤ), (R : ℤ), (n : ℤ), (nCell : ℤ), ((R + n : ℕ) : ℤ), ((R + n + n : ℕ) : ℤ),
      ((R + n + n + n : ℕ) : ℤ), ((R + n + n + n + n : ℕ) : ℤ),
      ((R + n + n + n + n + n * w' : ℕ) : ℤ), (idx : ℤ), (vv : ℤ), (a : ℤ), (j : ℤ), nm, rr]
  let I : ℕ → State → Prop := fun r σ => ∃ (idx vv a j : ℕ) (nm rr : ℤ) (μr : ℕ → ℤ),
    σ = ⟨frame (F idx vv a j nm rr), μr⟩ ∧ r = idx + a ∧ idx ≤ nCell ∧ off idx ≤ a ∧ a ≤ n ∧
    idx = vv * q + j ∧ j < q ∧ (∀ x, (x < R ∨ E ≤ x) → μr x = μ x) ∧
    ∀ a' < a, sr2mgRecAt μ μr off nCell q g NA VA w' nX mO fO R n a'
  refine (Ends.whileConst (Q := I (n + nCell)) I (n + nCell) (40 * w + 150) ?_ ?_ ?_
    (le_refl _)).mono ?_ ?_
  · refine ⟨0, 0, 0, 0, 0, 0, μ, ?_, by omega, by omega, by omega, by omega, by simp, hq,
      fun _ _ => rfl, fun a' ha' => absurd ha' (Nat.not_lt_zero _)⟩
    simp only [setLocal, F, Nat.cast_zero]
  · rintro r σ hr0 ⟨idx, vv, a, j, nm, rr, μr, rfl, hr, hidx, hoa, han, hij, hjq, hout, hrec⟩
    have hil : idx < nCell := by
      by_contra hc
      have : idx = nCell := by omega
      subst this; rw [hn] at hoa; omega
    refine ⟨by simp [F], by simp [F]; omega, ?_⟩
    have hoi1 : μr (OFF + idx + 1) = (off (idx + 1) : ℤ) := by
      rw [hout _ (by omega), show OFF + idx + 1 = OFF + (idx + 1) by ring]; exact hoff _ hil
    have ea1 : ((OFF : ℤ) + idx + 1).toNat = OFF + idx + 1 := by omega
    light_if hc1 hc2 : (a < off (idx + 1)) using hoi1, ea1, F
    · have han' : a < n := by have := hmono (idx + 1) nCell (by omega) le_rfl; omega
      have hcell : sr2mgCellOf off nCell a = idx := sr2mgCellOf_eq hm hil hoa hc1
      have hrow : sr2mgCellOf off nCell a / q = vv := by
        rw [hcell, hij, Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hjq, zero_add]
      have hcol : sr2mgCellOf off nCell a % q = j := by
        rw [hcell, hij, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjq]
      set nmv := sr2mgNameOf μ off nCell q g NA a with hnmv
      have hNAr : μr (NA + a) = μ (NA + a) := hout _ (by omega)
      have hVAr : μr (VA + a) = μ (VA + a) := hout _ (by omega)
      obtain ⟨hv0, hvlt⟩ := hVA a han'
      set xv := (μ (VA + a)).toNat with hxv
      have hxv' : μ (VA + a) = (xv : ℤ) := by rw [hxv]; omega
      obtain ⟨hk1, hk2⟩ := hwd a han'
      rw [hrow] at hk1 hk2
      have hnmw : (nmv : ℤ) ≤ lim.word := by
        have h1 : (nmv : ℤ) ≤ ((vv * nX + nmv : ℕ) : ℤ) := by exact_mod_cast Nat.le_add_left _ _
        omega
      have hG : (v 2 *' M (v 3 +' v 21) +' (k 1 -' v 2) *' v 22).Gives lim
          ⟨frame (F idx vv a j nm rr), μr⟩ (nmv : ℤ) := by
        rcases (show g = 0 ∨ g = 1 by omega) with hg0 | hg1
        · have hn0 : nmv = j := by rw [hnmv, sr2mgNameOf, if_neg (by omega), hcol]
          subst hg0
          simp [F, Limits.Addr, abs_le]
          refine ⟨?_, hn0.symm⟩
          omega
        · have hn1 : (nmv : ℤ) = μr (NA + a) := by
            rw [hnmv, sr2mgNameOf, if_pos hg1, hNAr]; exact Int.toNat_of_nonneg (hNA a han' hg1)
          subst hg1
          simp [F, Limits.Addr, abs_le]
          refine ⟨?_, hn1.symm⟩
          omega
      light_head
      refine Ends.setToThen (nmv : ℤ) ?_ hG (by light_time)
      have haw : a * w' + w' ≤ n * w' := by
        have : (a + 1) * w' ≤ n * w' := Nat.mul_le_mul_right _ han'
        rw [Nat.succ_mul] at this; exact this
      have hawc : ((a * w' : ℕ) : ℤ) = (a : ℤ) * (w' : ℤ) := by push_cast; ring
      have hdesc := sr2mgDesc_meets (lim := lim) (P := P) (d := d + 1) hD (μ := μr) (x := xv)
        (w := w) (w' := w') (POW := POW) (BB := R + n + n + n + n + a * w') hvlt hww
        (fun b hb => by rw [hout _ (by omega)]; exact hpow b hb) (by left; omega) (by omega)
        (by omega) hsw h2w
      light_call hdesc using F, hVAr, hxv' with rv μd ⟨hrv, hμd⟩
      have hk1c : (vv : ℤ) * nX + nmv ≤ lim.word := by push_cast at hk1; exact hk1
      have hk2c : (vv : ℤ) * mO + fO * nmv ≤ lim.word := by push_cast at hk2; exact hk2
      have hp1 : (0 : ℤ) ≤ (vv : ℤ) * nX := by positivity
      have hp2 : (0 : ℤ) ≤ (vv : ℤ) * mO := by positivity
      have hp3 : (0 : ℤ) ≤ (fO : ℤ) * nmv := by positivity
      light_store (R + a) rv using F
      light_store (R + n + a) (nmv : ℤ) using F
      light_store (R + n + n + a) ((vv * nX + nmv : ℕ) : ℤ) using F
      light_store (R + n + n + n + a) ((vv * mO + fO * nmv : ℕ) : ℤ) using F
      light_store (R + n + n + n + n + n * w' + a) (a : ℤ) using F
      light_set ((a + 1 : ℕ) : ℤ) using F
      subst hμd hrv
      have hag : ∀ x, ¬ sr2mgTouch R n w' a x →
          sr2mgExtNew μr R n w' a xv vv nX mO fO nmv x = μr x := fun x hx => sr2mgExtNew_out hx
      have hnew : sr2mgRecAt μ (sr2mgExtNew μr R n w' a xv vv nX mO fO nmv) off nCell q g NA VA w'
          nX mO fO R n a := by
        rw [hxv, ← hrow, hnmv]; exact sr2mgExtNew_rec han'
      refine ⟨idx, vv, a + 1, j, (nmv : ℤ), ((xv % 2 ^ w' : ℕ) : ℤ),
        sr2mgExtNew μr R n w' a xv vv nX mO fO nmv, ?_, by omega, hidx, by omega,
        by omega, hij, hjq, fun x hx => ?_, fun a' ha' => ?_⟩
      · simp only [setLocal, F]; rfl
      · rw [hag x (by unfold sr2mgTouch; omega), hout x hx]
      · rcases Nat.lt_or_ge a' a with h | h
        · exact sr2mgRecAt_congr han' (by omega) (by omega) hag (hrec a' h)
        · have : a' = a := by omega
          subst this; exact hnew
    · have hvq : vv ≤ vv * q := Nat.le_mul_of_pos_right _ hq
      have hcw : (nCell : ℤ) ≤ lim.word := by
        have : ((OFF + nCell : ℕ) : ℤ) < lim.space := by exact_mod_cast (show OFF + nCell < lim.space by omega)
        push_cast at this; omega
      light_set ((idx + 1 : ℕ) : ℤ) using F
      light_set ((j + 1 : ℕ) : ℤ) using F
      light_if h3 h4 : (j + 1 = q) using F
      · light_set 0 using F
        light_set ((vv + 1 : ℕ) : ℤ) using F
        refine ⟨idx + 1, vv + 1, a, 0, nm, rr, μr, ?_, by omega, by omega, by omega, han, ?_, hq,
          hout, hrec⟩
        · simp only [setLocal, F, Nat.cast_zero]
        · rw [Nat.succ_mul]; omega
      · light_skip
        refine ⟨idx + 1, vv, a, j + 1, nm, rr, μr, ?_, by omega, by omega, by omega, han, by omega,
          by omega, hout, hrec⟩
        simp only [setLocal, F]
  · rintro σ ⟨idx, vv, a, j, nm, rr, μr, rfl, hr, hidx, hoa, han, hij, hjq, hout, hrec⟩
    refine ⟨by simp [F], by simp [F]; omega, idx, vv, a, j, nm, rr, μr, rfl, hr, hidx, hoa, han, hij, hjq,
      hout, hrec⟩
  · simp only [Cond.cost, Expr.cost]
    have : (n + nCell) * (1 + 1 + 1 + 1 + (40 * w + 150)) + 46 ≤
        (n + nCell) * (40 * w + 200) + 100 := by nlinarith
    omega
  · rintro σ ⟨idx, vv, a, j, nm, rr, μr, rfl, hr, hidx, hoa, han, hij, hjq, hout, hrec⟩
    have : a = n := by omega
    subst this
    exact ⟨hrec, hout⟩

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
# Merge: one stable counting-sort pass (`ModSr2StepCorrMergePass`)

`pass(ORD, ORD2, KEY, OFF, CUR, VAL, n, nB, KS, st, of)`: the list `l` of `n` ids at `ORD` is
replaced by the stable pass `sr2mgPass κ nB l`, where `κ a = M[KS + a·st + of] < nB`.
1. `KEY[t] := M[KS + ORD[t]·st + of]`;
2. `akkBuildCsrBody` (procedure `iCsr`): `VAL` = positions `t` grouped by key, stably;
3. `ORD2[s] := ORD[VAL[s]]`; 4. `ORD[s] := ORD2[s]`.
The scratch arrays follow `ORD` in the order `ORD2, KEY, VAL, OFF (nB + 1), CUR (nB)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light APSPResearch.Modular

/-- The concatenated buckets of a pass over the positions of `l`. -/
def sr2mgFlat (l : List ℕ) (κ : ℕ → ℕ) (nB : ℕ) : List ℕ :=
  (List.range nB).flatMap (akkCsr_bucket (fun t => κ (l.getD t 0)) l.length)

lemma sr2mgFlat_length {l : List ℕ} {κ : ℕ → ℕ} {nB : ℕ} (hk : ∀ a ∈ l, κ a < nB) :
    (sr2mgFlat l κ nB).length = l.length := by
  have := (akkCsr_flatMap_perm (fun t => κ (l.getD t 0)) l.length nB (fun t ht => by
    apply hk; rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht)).length_eq
  rw [List.length_range] at this
  exact this

lemma sr2mgFlat_lt {l : List ℕ} {κ : ℕ → ℕ} {nB s : ℕ} (hk : ∀ a ∈ l, κ a < nB)
    (hs : s < l.length) : (sr2mgFlat l κ nB).getD s 0 < l.length := by
  have hperm := akkCsr_flatMap_perm (fun t => κ (l.getD t 0)) l.length nB (fun t ht => by
    apply hk; rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht)
  have hl := sr2mgFlat_length (nB := nB) hk
  have hmem : (sr2mgFlat l κ nB).getD s 0 ∈ sr2mgFlat l κ nB := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have := hperm.subset hmem
  simpa using this

lemma sr2mgPass_getD {l : List ℕ} {κ : ℕ → ℕ} {nB s : ℕ} (hk : ∀ a ∈ l, κ a < nB)
    (hs : s < l.length) :
    (sr2mgPass κ nB l).getD s 0 = l.getD ((sr2mgFlat l κ nB).getD s 0) 0 := by
  have hl := sr2mgFlat_length (nB := nB) hk
  have h1 := sr2mgFlat_lt (nB := nB) hk hs
  rw [← sr2mg_flat_map l κ nB]
  change ((sr2mgFlat l κ nB).map fun t => l.getD t 0).getD s 0 = _
  have e1 : ((sr2mgFlat l κ nB).map fun t => l.getD t 0).getD s 0 =
      ((sr2mgFlat l κ nB).map fun t => l.getD t 0)[s]'(by simp; omega) :=
    List.getD_eq_getElem _ _ _
  have e2 : (sr2mgFlat l κ nB).getD s 0 = (sr2mgFlat l κ nB)[s]'(by omega) :=
    List.getD_eq_getElem _ _ _
  rw [e1, List.getElem_map, e2]

/-- The memory of the scatter list is the concatenated buckets. -/
lemma sr2mgFlat_mem {l : List ℕ} {κ : ℕ → ℕ} {nB VAL : ℕ} {μ : ℕ → ℤ}
    (hk : ∀ a ∈ l, κ a < nB)
    (hv : ∀ b < nB, ∀ k < (akkCsr_bucket (fun t => κ (l.getD t 0)) l.length b).length,
      μ (VAL + (akkCsr_off (fun t => κ (l.getD t 0)) l.length b + k)) =
        ((akkCsr_bucket (fun t => κ (l.getD t 0)) l.length b).getD k 0 : ℤ))
    {s : ℕ} (hs : s < l.length) : μ (VAL + s) = ((sr2mgFlat l κ nB).getD s 0 : ℤ) := by
  obtain ⟨b, hb, k, hk', rfl⟩ := sr2mg_flat_cover (fun t => κ (l.getD t 0)) l.length nB
    (fun t ht => by apply hk; rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht) s hs
  rw [hv b hb k hk']
  unfold sr2mgFlat
  rw [sr2mg_flat_getElem _ _ nB b k hb hk']

/-- The pass body (calls `akkBuildCsrBody` as procedure `iCsr`). Locals `0..10` args,
`11` counter, `12` call result. -/
def sr2mgPassBody (iCsr : ℕ) : Stmt :=
  Stmt.for 11 (v 6) (.store (v 2 +' v 11) (M (v 8 +' M (v 0 +' v 11) *' v 9 +' v 10))) ;;
  .call iCsr [v 2, v 6, v 7, v 3, v 4, v 5] 12 ;;
  Stmt.for 11 (v 6) (.store (v 1 +' v 11) (M (v 0 +' M (v 5 +' v 11)))) ;;
  Stmt.for 11 (v 6) (.store (v 0 +' v 11) (M (v 1 +' v 11)))

/-- Time of a pass. -/
def sr2mgPassSteps (n nB : ℕ) : ℕ := 300 * n + 100 * nB + 200

theorem sr2mgPass_meets {lim : Limits} {P : Program} {p iCsr d : ℕ}
    (hP : P[p]? = some (sr2mgPassBody iCsr)) (hC : P[iCsr]? = some akkBuildCsrBody)
    {μ : ℕ → ℤ} {ORD ORD2 KEY OFF CUR VAL n nB KS st of LO : ℕ} (l : List ℕ) (κ : ℕ → ℕ)
    (hlen : l.length = n) (hl : ∀ t < n, μ (ORD + t) = (l.getD t 0 : ℤ))
    (hκ : ∀ a ∈ l, μ (KS + a * st + of) = (κ a : ℤ) ∧ κ a < nB ∧ KS + a * st + of < LO)
    (hLO : LO ≤ ORD) (h2 : ORD2 = ORD + n) (h3 : KEY = ORD2 + n) (h4 : VAL = KEY + n)
    (h5 : OFF = VAL + n) (h6 : CUR = OFF + (nB + 1))
    (hsp : CUR + nB ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word)
    (hdp : d + 1 < lim.depth) :
    Meets lim P p d [(ORD : ℤ), (ORD2 : ℤ), (KEY : ℤ), (OFF : ℤ), (CUR : ℤ), (VAL : ℤ), (n : ℤ),
      (nB : ℤ), (KS : ℤ), (st : ℤ), (of : ℤ)] μ (sr2mgPassSteps n nB)
      (fun _ μ' => (∀ t < n, μ' (ORD + t) = ((sr2mgPass κ nB l).getD t 0 : ℤ)) ∧
        ∀ a, (a < ORD ∨ CUR + nB ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hP ?_
  unfold sr2mgPassBody sr2mgPassSteps
  subst h2 h3 h4 h5 h6 hlen
  have hmem : ∀ t < l.length, l.getD t 0 ∈ l := fun t ht => by
    rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
  have hk : ∀ a ∈ l, κ a < nB := fun a ha => (hκ a ha).2.1
  set n := l.length with hn
  set f1 : ℕ → ℤ := fun t => (κ (l.getD t 0) : ℤ) with hf1
  -- 1. keys
  light_piece (Ends.forFrame (T := 40 * n + 10)
      (Q := fun σ => σ = ⟨frame (setLocal [(ORD : ℤ), ((ORD + n : ℕ) : ℤ), ((ORD + n + n : ℕ) : ℤ),
        ((ORD + n + n + n + n : ℕ) : ℤ), ((ORD + n + n + n + n + (nB + 1) : ℕ) : ℤ),
        ((ORD + n + n + n : ℕ) : ℤ), (n : ℤ), (nB : ℤ), (KS : ℤ), (st : ℤ), (of : ℤ)] 11 n),
        wrote μ (ORD + n + n) f1 n⟩)
      (fun j μ' => μ' = wrote μ (ORD + n + n) f1 j) n wrote_zero.symm ?_ (fun μ' h => by rw [h])
      ?_ ?_ ?_) with σ1 hσ1
  · intro j μ' hj hI
    subst hI
    obtain ⟨e1, -, e3⟩ := hκ _ (hmem j hj)
    have r1 : wrote μ (ORD + n + n) f1 j (ORD + j) = ((l.getD j 0 : ℕ) : ℤ) := by
      rw [wrote_rest (by omega)]; exact hl j hj
    have r2 : wrote μ (ORD + n + n) f1 j (KS + l.getD j 0 * st + of) = f1 j := by
      rw [wrote_rest (by omega)]; exact e1
    have ea : ((KS : ℤ) + ((l.getD j 0 : ℕ) : ℤ) * (st : ℤ) + (of : ℤ)).toNat =
        KS + l.getD j 0 * st + of := by
      rw [show ((KS : ℤ) + ((l.getD j 0 : ℕ) : ℤ) * (st : ℤ) + (of : ℤ)) =
        ((KS + l.getD j 0 * st + of : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    have hb1 : ((l.getD j 0 * st : ℕ) : ℤ) ≤ lim.word := by
      have : ((KS + l.getD j 0 * st + of : ℕ) : ℤ) < lim.space := by exact_mod_cast (by omega)
      push_cast at this ⊢; nlinarith
    generalize l.getD j 0 = a at r1 r2 ea hb1 e3
    light_store (ORD + n + n + j) (f1 j) using r1, r2, ea
    exact ⟨rfl, wrote_succ⟩
  · intros; light_side
  · omega
  · light_time
  subst hσ1
  -- 2. counting sort of the positions
  set keyT : ℕ → ℕ := fun t => κ (l.getD t 0) with hkeyT
  have hkey : ∀ t < n, wrote μ (ORD + n + n) f1 n (ORD + n + n + t) = (keyT t : ℤ) ∧ keyT t < nB :=
    fun t ht => ⟨by rw [wrote_done ht], hk _ (hmem t ht)⟩
  have hcsr := Meets.of_body (d := d + 1) (Q := fun _ σm =>
      (∀ a, (a < ORD + n + n + n + n ∨ ORD + n + n + n + n + (nB + 1) ≤ a) →
        (a < ORD + n + n + n + n + (nB + 1) ∨ ORD + n + n + n + n + (nB + 1) + nB ≤ a) →
        (a < ORD + n + n + n ∨ ORD + n + n + n + n ≤ a) → σm a = wrote μ (ORD + n + n) f1 n a) ∧
      (∀ b ≤ nB, σm (ORD + n + n + n + n + b) = (akkCsr_off keyT n b : ℤ)) ∧
      (∀ b < nB, ∀ k < (akkCsr_bucket keyT n b).length,
        σm (ORD + n + n + n + (akkCsr_off keyT n b + k)) = ((akkCsr_bucket keyT n b).getD k 0 : ℤ)))
    hC (akkBuildCsr_ends (P := P) (lim := lim) (key := keyT) hkey (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hsw hw1)
  light_call hcsr with r μ2 ⟨hpres2, -, hval2⟩
  have hflat : ∀ t < n, μ2 (ORD + n + n + n + t) = ((sr2mgFlat l κ nB).getD t 0 : ℤ) :=
    fun t ht => sr2mgFlat_mem (VAL := ORD + n + n + n) hk hval2 ht
  have hord2 : ∀ x < n, μ2 (ORD + x) = (l.getD x 0 : ℤ) := fun x hx => by
    rw [hpres2 _ (by omega) (by omega) (by omega), wrote_rest (by omega)]; exact hl x hx
  set f3 : ℕ → ℤ := fun t => (l.getD ((sr2mgFlat l κ nB).getD t 0) 0 : ℤ) with hf3
  -- 3. gather
  light_piece (Ends.forFrame (T := 60 * n + 10)
      (Q := fun σ => σ = ⟨frame (setLocal (setLocal (setLocal [(ORD : ℤ), ((ORD + n : ℕ) : ℤ),
        ((ORD + n + n : ℕ) : ℤ), ((ORD + n + n + n + n : ℕ) : ℤ),
        ((ORD + n + n + n + n + (nB + 1) : ℕ) : ℤ), ((ORD + n + n + n : ℕ) : ℤ), (n : ℤ), (nB : ℤ),
        (KS : ℤ), (st : ℤ), (of : ℤ)] 11 n) 12 r) 11 n),
        wrote μ2 (ORD + n) f3 n⟩)
      (fun j μ' => μ' = wrote μ2 (ORD + n) f3 j) n wrote_zero.symm ?_ (fun μ' h => by rw [h])
      ?_ ?_ ?_) with σ3 hσ3
  · intro j μ' hj hI
    subst hI
    have hx := sr2mgFlat_lt (nB := nB) hk hj
    have r1 : wrote μ2 (ORD + n) f3 j (ORD + n + n + n + j) =
        (((sr2mgFlat l κ nB).getD j 0 : ℕ) : ℤ) := by
      rw [wrote_rest (by omega)]; exact hflat j hj
    have r2 : wrote μ2 (ORD + n) f3 j (ORD + (sr2mgFlat l κ nB).getD j 0) = f3 j := by
      rw [wrote_rest (by omega)]; exact hord2 _ hx
    have ea : ((ORD : ℤ) + n + n + n + j).toNat = ORD + n + n + n + j := by
      rw [show ((ORD : ℤ) + n + n + n + j) = ((ORD + n + n + n + j : ℕ) : ℤ) by push_cast; ring,
        Int.toNat_natCast]
    generalize (sr2mgFlat l κ nB).getD j 0 = x at r1 r2 hx
    light_store (ORD + n + j) (f3 j) using r1, r2, ea
    exact ⟨rfl, wrote_succ⟩
  · intros; light_side
  · omega
  · light_time
  subst hσ3
  -- 4. copy back
  light_piece (Ends.forFrame (T := 60 * n + 10)
      (Q := fun σ => σ.mem = wrote (wrote μ2 (ORD + n) f3 n) ORD f3 n)
      (fun j μ' => μ' = wrote (wrote μ2 (ORD + n) f3 n) ORD f3 j) n wrote_zero.symm ?_
      (fun μ' h => by rw [h]) ?_ ?_ ?_) with σ4 hσ4
  · intro j μ' hj hI
    subst hI
    have r1 : wrote (wrote μ2 (ORD + n) f3 n) ORD f3 j (ORD + n + j) = f3 j := by
      rw [wrote_rest (by omega), wrote_done hj]
    have ea : ((ORD : ℤ) + n + j).toNat = ORD + n + j := by
      rw [show ((ORD : ℤ) + n + j) = ((ORD + n + j : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    light_store (ORD + j) (f3 j) using r1, ea
    exact ⟨rfl, wrote_succ⟩
  · intros; light_side
  · omega
  · light_time
  refine ⟨fun t ht => ?_, fun a ha => ?_⟩
  · rw [hσ4, wrote_done ht, sr2mgPass_getD hk ht]
  · rw [hσ4, wrote_rest (by omega), wrote_rest (by omega), hpres2 _ (by omega) (by omega)
      (by omega), wrote_rest (by omega)]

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
# Merge: the reduced `T` table (`ModSr2StepCorrMergeTtab`)

`ttab(TSRC, s1, s2, n1, n2, w, w', POW, TDST, BB)`: for `i < n1`, `j < n2` (one loop over
`idx = i·n2 + j`), `TDST[idx] = M[TSRC + i·s1 + j·s2] mod 2^{w'}` (by the descent, bits junk at
`BB … BB + w'`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Locals `0..9` args, `10 idx, 11 i, 12 j, 13 (unused), 14 r`. -/
def sr2mgTtabBody (iDesc : ℕ) : Stmt :=
  .set 10 (k 0) ;; .set 11 (k 0) ;; .set 12 (k 0) ;; .set 13 (k 0) ;; .set 14 (k 0) ;;
  .while (v 10 <' v 3 *' v 4)
    (.call iDesc [M (v 0 +' v 11 *' v 1 +' v 12 *' v 2), v 5, v 6, v 7, v 9] 14 ;;
     .store (v 8 +' v 10) (v 14) ;;
     .set 10 (v 10 +' k 1) ;; .set 12 (v 12 +' k 1) ;;
     .ite (v 12 =' v 4) (.set 12 (k 0) ;; .set 11 (v 11 +' k 1)) .skip)

/-- Steps of the table. -/
def sr2mgTtabSteps (n1 n2 w : ℕ) : ℕ := n1 * n2 * (40 * w + 100) + 20

set_option maxHeartbeats 1600000 in
theorem sr2mgTtab_meets {lim : Limits} {P : Program} {p iDesc d : ℕ}
    (hP : P[p]? = some (sr2mgTtabBody iDesc)) (hD : P[iDesc]? = some sr2mgDescBody)
    {μ : ℕ → ℤ} {TSRC s1 s2 n1 n2 w w' POW TDST : ℕ} (tv : ℕ → ℕ → ℕ) (hn2 : 0 < n2)
    (hww : w' ≤ w)
    (hsrc : ∀ i < n1, ∀ j < n2, μ (TSRC + i * s1 + j * s2) = (tv i j : ℤ) ∧ tv i j < 2 ^ w ∧
      TSRC + i * s1 + j * s2 < TDST)
    (hpow : ∀ b < w, μ (POW + b) = ((2 ^ b : ℕ) : ℤ)) (hPOW : POW + w ≤ TDST)
    (hsp : TDST + n1 * n2 + w' ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (h2w : ((2 ^ w : ℕ) : ℤ) ≤ lim.word) (hdp : d + 1 < lim.depth) :
    Meets lim P p d [(TSRC : ℤ), (s1 : ℤ), (s2 : ℤ), (n1 : ℤ), (n2 : ℤ), (w : ℤ), (w' : ℤ),
      (POW : ℤ), (TDST : ℤ), ((TDST + n1 * n2 : ℕ) : ℤ)] μ (sr2mgTtabSteps n1 n2 w)
      (fun _ μ' => (∀ i < n1, ∀ j < n2, μ' (TDST + (i * n2 + j)) = ((tv i j % 2 ^ w' : ℕ) : ℤ)) ∧
        ∀ x, (x < TDST ∨ TDST + n1 * n2 + w' ≤ x) → μ' x = μ x) := by
  refine Meets.of_body hP ?_
  unfold sr2mgTtabBody sr2mgTtabSteps
  have hw1 : (1 : ℤ) ≤ lim.word := by
    have : (1 : ℤ) ≤ ((2 ^ w : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
    omega
  set N := n1 * n2 with hN
  have hNc : ((N : ℕ) : ℤ) = (n1 : ℤ) * (n2 : ℤ) := by rw [hN]; push_cast; ring
  have hNw : (n1 : ℤ) * (n2 : ℤ) ≤ lim.word := by
    rw [← hNc]; have : N ≤ lim.space := by omega
    omega
  light_set 0
  light_set 0
  light_set 0
  light_set 0
  light_set 0
  let F : ℕ → ℕ → ℕ → ℤ → List ℤ := fun idx i j r => [(TSRC : ℤ), (s1 : ℤ), (s2 : ℤ), (n1 : ℤ),
    (n2 : ℤ), (w : ℤ), (w' : ℤ), (POW : ℤ), (TDST : ℤ), ((TDST + N : ℕ) : ℤ), (idx : ℤ), (i : ℤ),
    (j : ℤ), 0, r]
  let I : ℕ → State → Prop := fun idx σ => ∃ (i j : ℕ) (r : ℤ) (μr : ℕ → ℤ),
    σ = ⟨frame (F idx i j r), μr⟩ ∧ idx = i * n2 + j ∧ j < n2 ∧
    (∀ i' < n1, ∀ j' < n2, i' * n2 + j' < idx →
      μr (TDST + (i' * n2 + j')) = ((tv i' j' % 2 ^ w' : ℕ) : ℤ)) ∧
    ∀ x, (x < TDST ∨ TDST + N + w' ≤ x) → μr x = μ x
  refine (Ends.whileConst (Q := I N) I N (40 * w + 90) ?_ ?_ ?_ ?_).mono le_rfl ?_
  · exact ⟨0, 0, 0, μ, by simp [setLocal, F], by simp, hn2, fun _ _ _ _ h => absurd h (by omega),
      fun _ _ => rfl⟩
  · rintro idx σ hidx ⟨i, j, r, μr, rfl, hij, hj, hdone, hout⟩
    have hi : i < n1 := by
      by_contra hc
      have : n1 * n2 ≤ i * n2 := Nat.mul_le_mul_right _ (by omega)
      omega
    refine ⟨by simp [F, hNw], by simp [F]; rw [← hNc]; exact_mod_cast hidx, ?_⟩
    have hiN : i + 1 ≤ N := by
      have : (i + 1) * 1 ≤ n1 * n2 := Nat.mul_le_mul (by omega) hn2
      omega
    obtain ⟨e1, e2, e3⟩ := hsrc i hi j hj
    set A1 := i * s1 with hA1
    set A2 := j * s2 with hA2
    have hc1 : (i : ℤ) * s1 = (A1 : ℤ) := by rw [hA1]; push_cast; ring
    have hc2 : (j : ℤ) * s2 = (A2 : ℤ) := by rw [hA2]; push_cast; ring
    have ea : ((TSRC : ℤ) + A1 + A2).toNat = TSRC + A1 + A2 := by omega
    have hr : μr (TSRC + A1 + A2) = (tv i j : ℤ) := by rw [hout _ (by omega)]; exact e1
    have hdesc := sr2mgDesc_meets (lim := lim) (P := P) (d := d + 1) hD (μ := μr) (x := tv i j)
      (w := w) (w' := w') (POW := POW) (BB := TDST + N) e2 hww
      (fun b hb => by rw [hout _ (by omega)]; exact hpow b hb) (by left; omega) (by omega)
      (by omega) hsw h2w
    light_call hdesc using F, hc1, hc2, ea, hr with rv μd ⟨hrv, hμd⟩
    subst hrv hμd
    have hidxN : idx < N := hidx
    light_store (TDST + idx) ((tv i j % 2 ^ w' : ℕ) : ℤ) using F
    light_set ((idx + 1 : ℕ) : ℤ) using F
    light_set ((j + 1 : ℕ) : ℤ) using F
    have hnew : ∀ x, (x < TDST ∨ TDST + N + w' ≤ x) →
        Function.update (sr2mgBitsMem μr (TDST + N) (tv i j) 0 w') (TDST + idx)
          ((tv i j % 2 ^ w' : ℕ) : ℤ) x = μ x := by
      intro x hx
      rw [Function.update_of_ne (by omega)]
      unfold sr2mgBitsMem
      rw [if_neg (by omega)]
      exact hout x hx
    have hdone' : ∀ i' < n1, ∀ j' < n2, i' * n2 + j' < idx + 1 →
        Function.update (sr2mgBitsMem μr (TDST + N) (tv i j) 0 w') (TDST + idx)
          ((tv i j % 2 ^ w' : ℕ) : ℤ) (TDST + (i' * n2 + j')) = ((tv i' j' % 2 ^ w' : ℕ) : ℤ) := by
      intro i' hi' j' hj' hlt
      have hlt' : i' * n2 + j' < N := by
        have : (i' + 1) * n2 ≤ n1 * n2 := Nat.mul_le_mul_right _ hi'
        rw [Nat.succ_mul] at this; omega
      rcases Nat.lt_or_ge (i' * n2 + j') idx with h | h
      · rw [Function.update_of_ne (by omega)]
        unfold sr2mgBitsMem
        rw [if_neg (by omega)]
        exact hdone i' hi' j' hj' h
      · have he : i' * n2 + j' = i * n2 + j := by omega
        have hii : i' = i := by
          have h1 : (i' * n2 + j') / n2 = i' := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn2, Nat.div_eq_of_lt hj', zero_add]
          have h2 : (i * n2 + j) / n2 = i := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn2, Nat.div_eq_of_lt hj, zero_add]
          rw [← h1, ← h2, he]
        subst hii
        have hjj : j' = j := by omega
        subst hjj
        rw [show TDST + (i' * n2 + j') = TDST + idx by omega, Function.update_self]
    light_if g1 g2 : (j + 1 = n2) using F
    · light_set 0 using F
      light_set ((i + 1 : ℕ) : ℤ) using F
      refine ⟨i + 1, 0, ((tv i j % 2 ^ w' : ℕ) : ℤ), _, ?_, by rw [Nat.succ_mul]; omega, hn2, hdone', hnew⟩
      simp only [setLocal, F, Nat.cast_zero]
    · light_skip
      exact ⟨i, j + 1, ((tv i j % 2 ^ w' : ℕ) : ℤ), _, by simp only [setLocal, F], by omega, by omega,
        hdone', hnew⟩
  · rintro σ ⟨i, j, r, μr, rfl, hij, hj, hdone, hout⟩
    refine ⟨by simp [F, hNw], by simp [F]; rw [← hNc], i, j, r, μr, rfl, hij, hj, hdone, hout⟩
  · simp only [Cond.cost, Expr.cost]
    have := Nat.mul_le_mul_left N (show 1 + (1 + 1 + 1) + 1 + 1 + (40 * w + 90) ≤ 40 * w + 100 by omega)
    omega
  · rintro σ ⟨i, j, r, μr, rfl, hij, hj, hdone, hout⟩
    refine ⟨fun i' hi' j' hj' => hdone i' hi' j' hj' ?_, hout⟩
    have : (i' + 1) * n2 ≤ n1 * n2 := Nat.mul_le_mul_right _ hi'
    rw [Nat.succ_mul] at this; omega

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


namespace APSPResearch.Modular.SharedRows

/-- Abstract arithmetic for `hTE`: `F1 + 22 Mx + nP + 2 + 45 P ≤ 100 (cD+cC+1)^2 Z^(2 max dD dC)`. -/
theorem sr2lakat30_arith {cD dD cC dC Z NTb WT FS OS NT nP nE nb nV nJ Mx P C Jd : ℕ}
    (hZ : 1 ≤ Z) (hdD : 1 ≤ dD)
    (hNTb : NTb ≤ cD * Z ^ dD) (hWT : NTb * WT ≤ cD * Z ^ dD) (hFS : FS ≤ cD * Z ^ dD)
    (hOS : OS ≤ cD * Z ^ dD) (hC : C ≤ cC * Z ^ dC) (hNT : NT ≤ C) (hJd : Jd ≤ C) (hnE : nE ≤ C)
    (hnb : nb ≤ C) (hnV : nV ≤ C) (hnJ : nJ ≤ C) (hnP : nP ≤ C) (hP : P ≤ C) (hMx : Mx ≤ C * Z) :
    (NTb + 1) + 3 * (NTb * WT) + 4 * (NTb * (FS + OS)) + 15 * NT + 3 + Jd + 11 * nE + NT * nb + nV + nJ
      + 22 * Mx + nP + 2 + 45 * P ≤ 100 * (cD + cC + 1) ^ 2 * Z ^ (2 * max dD dC) := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Z ^ max dD dC := ⟨_, rfl⟩
  have hm1 : 1 ≤ max dD dC := le_trans hdD (le_max_left _ _)
  have hY1 : 1 ≤ Y := by rw [hY]; exact Nat.one_le_pow _ _ hZ
  have hZY : Z ≤ Y := by
    rw [hY]; calc Z = Z ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right hZ hm1
  have hbD : cD * Z ^ dD ≤ cD * Y := Nat.mul_le_mul_left _ (by rw [hY]; exact Nat.pow_le_pow_right hZ (le_max_left _ _))
  have hbC : cC * Z ^ dC ≤ cC * Y := Nat.mul_le_mul_left _ (by rw [hY]; exact Nat.pow_le_pow_right hZ (le_max_right _ _))
  have e2 : Z ^ (2 * max dD dC) = Y * Y := by rw [hY, two_mul, pow_add]
  rw [e2]
  have hB := hNTb.trans hbD
  have hF := hFS.trans hbD
  have hO := hOS.trans hbD
  have hCY : C ≤ cC * Y := hC.trans hbC
  have hWT' := hWT.trans hbD
  have h1 : NTb * (FS + OS) ≤ (cD * Y) * (cD * Y + cD * Y) :=
    Nat.mul_le_mul hB (Nat.add_le_add hF hO)
  have h2 : NT * nb ≤ (cC * Y) * (cC * Y) := Nat.mul_le_mul (hNT.trans hCY) (hnb.trans hCY)
  have h3 : Mx ≤ (cC * Y) * Y := hMx.trans (Nat.mul_le_mul hCY hZY)
  have hYY : Y ≤ Y * Y := Nat.le_mul_of_pos_left _ hY1
  have hYY1 : 1 ≤ Y * Y := hY1.trans hYY
  have hcD : cD * Y ≤ cD * (Y * Y) := Nat.mul_le_mul_left _ hYY
  have hcC : cC * Y ≤ cC * (Y * Y) := Nat.mul_le_mul_left _ hYY
  have hn : ∀ x, x ≤ C → x ≤ cC * (Y * Y) := fun x hx => (hx.trans hCY).trans hcC
  have := hn _ hNT; have := hn _ hJd; have := hn _ hnE; have := hn _ hnV; have := hn _ hnJ
  have := hn _ hnP; have := hn _ hP
  have e1 : (cD * Y) * (cD * Y + cD * Y) = 2 * (cD * cD) * (Y * Y) := by ring
  have e2' : (cC * Y) * (cC * Y) = (cC * cC) * (Y * Y) := by ring
  have e3 : (cC * Y) * Y = cC * (Y * Y) := by ring
  rw [e1] at h1; rw [e2'] at h2; rw [e3] at h3
  have hB' : NTb ≤ cD * (Y * Y) := hB.trans hcD
  have hW' : NTb * WT ≤ cD * (Y * Y) := hWT'.trans hcD
  generalize Y * Y = y2 at *
  have hK : cD + 1 + 3 * cD + 8 * (cD * cD) + 76 * cC + cC * cC + 22 * cC + 5 ≤ 100 * (cD + cC + 1) ^ 2 := by
    nlinarith [Nat.zero_le (cD * cC), Nat.zero_le cD, Nat.zero_le cC]
  have hy : (cD + 1 + 3 * cD + 8 * (cD * cD) + 76 * cC + cC * cC + 22 * cC + 5) * y2 ≤ 100 * (cD + cC + 1) ^ 2 * y2 :=
    Nat.mul_le_mul_right _ hK
  have h5 : 1 ≤ y2 := hYY1
  have h6 : 5 ≤ 5 * y2 := by omega
  have l1 : (cD + 1 + 3 * cD + 8 * (cD * cD) + 76 * cC + cC * cC + 22 * cC + 5) * y2 =
      cD * y2 + y2 + 3 * (cD * y2) + 8 * (cD * cD * y2) + 76 * (cC * y2) + cC * cC * y2 + 22 * (cC * y2) + 5 * y2 := by ring
  have h7 : cD * cD * y2 = cD * cD * y2 := rfl
  have e4 : 2 * (cD * cD) * y2 = 2 * (cD * cD * y2) := by ring
  have e5 : cC * cC * y2 = cC * cC * y2 := rfl
  rw [e4] at h1
  linarith [hy, l1, hB', hW', h1, h2, h3, ‹NT ≤ cC * y2›, ‹Jd ≤ cC * y2›, ‹nE ≤ cC * y2›, ‹nV ≤ cC * y2›, ‹nJ ≤ cC * y2›, ‹nP ≤ cC * y2›, ‹P ≤ cC * y2›]

/-- The same bound against `cT * Z ^ dT`, given `100 (cD+cC+1)^2 ≤ cT` and `2 max dD dC ≤ dT`. -/
theorem sr2lakat30_room {cD dD cC dC Z NTb WT FS OS NT nP nE nb nV nJ Mx P C Jd cT dT : ℕ}
    (hZ : 1 ≤ Z) (hdD : 1 ≤ dD)
    (hNTb : NTb ≤ cD * Z ^ dD) (hWT : NTb * WT ≤ cD * Z ^ dD) (hFS : FS ≤ cD * Z ^ dD)
    (hOS : OS ≤ cD * Z ^ dD) (hC : C ≤ cC * Z ^ dC) (hNT : NT ≤ C) (hJd : Jd ≤ C) (hnE : nE ≤ C)
    (hnb : nb ≤ C) (hnV : nV ≤ C) (hnJ : nJ ≤ C) (hnP : nP ≤ C) (hP : P ≤ C) (hMx : Mx ≤ C * Z)
    (hcT : 100 * (cD + cC + 1) ^ 2 ≤ cT) (hdT : 2 * max dD dC ≤ dT) :
    (NTb + 1) + 3 * (NTb * WT) + 4 * (NTb * (FS + OS)) + 15 * NT + 3 + Jd + 11 * nE + NT * nb + nV + nJ
      + 22 * Mx + nP + 2 + 45 * P ≤ cT * Z ^ dT :=
  (sr2lakat30_arith hZ hdD hNTb hWT hFS hOS hC hNT hJd hnE hnb hnV hnJ hnP hP hMx).trans
    (Nat.mul_le_mul hcT (Nat.pow_le_pow_right hZ hdT))

end APSPResearch.Modular.SharedRows

end
end

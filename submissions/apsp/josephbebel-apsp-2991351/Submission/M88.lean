import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Ring.RingNF
import Submission.M4
import Submission.M41
import Submission.M45
import Submission.M75
import Submission.M76
import Submission.M78
import Submission.M84
import Submission.M85
import Submission.M86
import Submission.M87
import Submission.M89

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierH2_Q3_DictBankFmt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' `bank`: the fill kit (formats and procedure specifications)

The fill stage `frontierH2Q3K_fill` (`H2Q3KTabs → H2Q3KFilled`) is one linked library of
relocatable parts (`H2Q3KPart`, the pattern of the marg kit `H2Q3MPart`). The procedures:

| part | procedure | calls | size |
|---|---|---|---|
| F1a | `octx(r₀, z, side, oc)` + the operand reader `oper` | – | L |
| F1b | `dict(r₀, oc, side, dst, w)`: one capped dictionary of the operand of `oc` | `oper` | L |
| F1c | `obs(r₀, z, values, w)`: the observations `h2Q3DObs z (leaf j)` of request `z` | `octx`, `dict` | M |
| F2 | `links(r₀, lk, dst, zc, w)`: the capped zeta link table `H2Q3KLinksAt` | – | M |
| F3 | `szeta` (13-word ABI of `oracleLightLCMSeedZetaBody`): LCM seed + capped zeta passes | – | M |
| F4 | `store` (`selectorHighZetaColumnStoreBody`): one column into the bank | – | S |
| F5 | `driver`: the stage body | `obs, links, szeta, store` | M |

Math stubs (in `FrontierH2_Q3_DictBankParts`): `h2Q3K_words` (value bounds, M),
`h2Q3K_queryCounts` (S), `h2Q3K_caps` (cells and work caps on every input, M), and from
`FrontierH2_Q3_DictBank`: `h2Q3K_guard`, `h2Q3K_obsZeta`, `h2Q3K_fillCost`.

**Algorithm of the driver** (record `[fr,rw,repT,ordT,offT,powT,count,mid,cut]` at `r₀`,
frontier `fr₀`). Layout from `ra = fr₀`: header `[fra,ctx,bank,tags,cols,count]` at `ra`, bank
`[ra+6, ra+6+V)` (`V = tags·cols·count`), record `[fr', rw, ra]` at `r' = fra = ra+6+V`,
`fr' = r'+3`, then the workspace at `w₀ = r'+3`:
`zc = w₀` (one zero cell), `values = w₀+1` (`count`), `lk = values+count` (`5·count·sites`),
`wb = lk+5·count·sites` (`(H+1)²`, `H = 2·mid`), `scratch = wb+(H+1)²`, the clobber area of the
weight sweep `[scratch, scratch+10H+4)`, the zeta arena `dst = scratch+10H+4`
(`count·(sites+1)`), and the call workspace `cw = dst+count·(sites+1)` (`3·h2Q3KColWs`).
1. Write the header, zero the bank (`V` stores), write `zc := 0`.
2. If some column has a representative (a scan of `repT`), call `links(r₀, lk, dst, zc, cw)`
   once (the links hold absolute `dst` addresses, so every column reuses the same arena).
3. For `t < tags`, `c < cols` (nested counting loops, the row offset `t·cols` and the bank
   offset `t·cols·count` by accumulators, no `div/mod`): `z := repT[t·cols+c]`; if `z ≥ 0`:
   `obs(r₀, z, values, cw)`, `szeta(H, powT, 10H+3, scratch, wb, count, ordT, values, cut,
   anchor, dst, sites, lk)`, `store(count, dst+count·sites, bank+t·cols·count+c, cols)`.
4. Write the record `[fr', rw, ra]` at `r'` and return `r'`.
Values: column `(t,c)` is the zeta column of its representative (F3 with
`query = D.query z`, `h2Q3K_queryCounts` turns `H`, the baseline into `2·mid`, `2·outer`, so the
seed is `h2Q3KSeed`), which is that of every request of the column (`h2Q3K_obsZeta`).
Time: `c·(h2Q3KFillWork D+1)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## The objects of the fill -/

/-- The objects of `H2Q3KTabs` with the record position `r₀` and its frontier `fr₀`. -/
structure H2Q3KObj (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : Type 1 where
  D : H2ADict x hp
  e : D.I ≃ Fin (h2QSites x hp)
  rw : ℕ
  frw : ℕ
  r₁ : ℕ
  fr₁ : ℕ
  dsc : ℕ
  repT : ℕ
  ordT : ℕ
  offT : ℕ
  powT : ℕ
  r₀ : ℕ
  fr₀ : ℕ

namespace H2Q3KObj

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3KObj x hp)

/-- The `H2Q3KTabs` record of the objects at `r₀`. -/
def Rec (Q : H2MDictReq) (ps : PlanStage) (lim : Limits) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ)
    (live : Set ℤ) : Prop :=
  Seg mem o.r₀ [(o.fr₀ : ℤ),(o.rw : ℤ),(o.repT : ℤ),(o.ordT : ℤ),(o.offT : ℤ),(o.powT : ℤ),
    (o.D.count : ℤ),(mid x hp : ℤ),(selectorLowFullFoldCutoff (mid x hp) : ℤ),(b : ℤ)] ∧
  oracleLightDenseSpan live o.r₀ 10 ∧ o.frw ≤ o.r₀ ∧ o.r₀+10 ≤ o.fr₀ ∧
  H2Q3KWordsAt Q ps lim x hp hn source plan b hb mem live o.D o.e o.r₁ o.fr₁ o.dsc o.rw o.frw ∧
  H2Q3KRepAt o.D mem live o.repT o.r₀ ∧ H2Q3KStaticAt o.D mem live o.ordT o.offT o.powT o.r₀

end H2Q3KObj

/-- (proved) `H2Q3KTabs` is `Rec` for some objects. -/
theorem h2Q3K_tabs_iff {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} :
    H2Q3KTabs Q ps lim x hp hn source plan b hb mem live r fr ↔
      ∃ o : H2Q3KObj x hp, o.r₀ = r ∧ o.fr₀ = fr ∧
        o.Rec Q ps lim hn source plan b hb mem live := by
  constructor
  · rintro ⟨rw,frw,r₁,fr₁,dsc,repT,ordT,offT,powT,D,e,h⟩
    exact ⟨⟨D,e,rw,frw,r₁,fr₁,dsc,repT,ordT,offT,powT,r,fr⟩,rfl,rfl,h⟩
  · rintro ⟨o,rfl,rfl,h⟩
    exact ⟨o.rw,o.frw,o.r₁,o.fr₁,o.dsc,o.repT,o.ordT,o.offT,o.powT,o.D,o.e,h⟩

/-! ## Mathematical objects -/

/-- The two operands of request `z` (the `operands` of `h2AObserve`): the regional source-gated
crops of the global Walsh operands of the two physical bands of `z`. -/
def h2Q3KOps {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (z : Fin (h2QReqs x hp)) :
    (WalshOperandWords (mid x hp+outer x hp) → ℤ) × (WalshOperandWords (mid x hp+outer x hp) → ℤ) :=
  let layout := oracleUnitPackedLayout x (finProdFinEquiv.symm z).1.val hp
  let M := layout.middleBits
  let k := outer x hp
  let good := selectorPhysicalGoodCatalog M k
  let order := selectorPhysicalSortedSuffixRank good
  let width := selectorPhysicalBandWidth good
  let pos := layout.positions source hn
  let l := (finProdFinEquiv pos.1).val
  let r := (finProdFinEquiv pos.2).val
  let pair := APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ
  walshRegionalSourceGatedOperands good pair.1 pair.2
    (layout.physicalWalshBand false source good order (l/width))
    (layout.physicalWalshBand true source good order (r/width))
    plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR
    (finProdFinEquiv.symm ⟨b,hb⟩).1 (finProdFinEquiv.symm ⟨b,hb⟩).2
    (((finProdFinEquiv.symm z).2.val : ℤ)-((mid x hp+outer x hp : ℕ) : ℤ))

/-- The operand of side `right` of request `z`. -/
def h2Q3KOp {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (z : Fin (h2QReqs x hp)) (right : Bool) : WalshOperandWords (mid x hp+outer x hp) → ℤ :=
  if right then (h2Q3KOps hn source plan b hb z).2 else (h2Q3KOps hn source plan b hb z).1

/-- The dictionary value of side `right` of an operand at a word over `D.I`. -/
def h2Q3KDictVal {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) (right : Bool)
    (operand : WalshOperandWords (mid x hp+outer x hp) → ℤ) (w : D.I → Option (Bool × Bool)) : ℤ :=
  if right then highWalshRightDictionary operand (w ∘ D.position)
  else highWalshLeftDictionary operand (w ∘ D.position)

/-- (proved) The observation is the product of the two dictionary values. -/
theorem h2Q3K_obs_eq {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (z : Fin (h2QReqs x hp))
    (w : D.I → Option (Bool × Bool)) :
    h2Q3DObs hn source plan b hb D.position z w =
      h2Q3KDictVal D false (h2Q3KOp hn source plan b hb z false) w *
        h2Q3KDictVal D true (h2Q3KOp hn source plan b hb z true) w := rfl

open Classical in
/-- The capped zeta link table at `links` for the arena `dst` and the zero cell `zc` (the link
hypothesis of `oracleLightLCMCappedSeedZeta_meets` for `D`). -/
def H2Q3KLinksAt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) (mem : ℕ → ℤ)
    (links dst zc : ℕ) : Prop :=
  letI := D.fin
  letI := D.ord
  let ranking := alignedCappedBaseOffsetRank D.sites D.cap (alignedBlockOffsets _) rfl
  let leaf := fun j : Fin (∑ code, alignedMaskBlockSize D.sites D.cap code) => (ranking.symm j).val
  let fallback : {base // AlignedBaseWithinCaps D.sites D.cap base} :=
    ⟨fun _ => some (false,false),by intro group; simp⟩
  let lookup := fun base =>
    if h : AlignedBaseWithinCaps D.sites D.cap base then ranking ⟨base,h⟩ else ranking fallback
  let schedule := (Finset.univ.sort : List D.I).reverse
  ∀ k (hk : k < schedule.length) (i : Fin (∑ code, alignedMaskBlockSize D.sites D.cap code))
    (j : Fin 5),
    mem (links+5*D.count*k+(5*i.val+j.val)) =
      (highZetaRankAddress leaf lookup schedule[k] (dst+D.count*k) zc i j : ℤ)

/-- The reader scratch above the caller's frontier. -/
def h2Q3KReadWs (L : ℕ) : ℕ := 1024*(L+1)^2+1024

/-- **The operand reader contract** (the interface F1a → F1b). The reader at `pOper` for side
`right`, on the context `ctx` with run word `run`, built in memory `μ₀` with live set `live₀`
(the context and everything it reads lie below `top`): for every operand word `u` written at two
pointers (normal half, `Fin 4` digits, at `np`; opposite half, `Fin 3` digits, at `op`), every
memory that agrees with `μ₀` below `top`, and every live set containing `live₀`, the reader
returns `operand u` within `fuel` steps, writes only in the reader scratch
`[fr, fr+h2Q3KReadWs L)` above the caller's frontier `fr` and keeps the live set. (The upper bound
lets the dictionary frame its workspace; the reader gets it by running under limits restricted to
`fr+h2Q3KReadWs L`, `h2Q3K_imeets_restrict`.) This is the `hOperand` hypothesis of
`selectorHighDictionarySeedPhysicalPipeline_meets` (through
`selectorHighDictionaryRawDescriptor_digits`), in initialized form. (If the old `_initialized`
lemmas need the per-`Exec` form, F1a and F1b may strengthen this contract together.) -/
def H2Q3KOperOK (lim : Limits) (P : Program) (pOper L : ℕ) (right : Bool) (run : ℤ)
    (ctx top fuel : ℕ) (operand : WalshOperandWords L → ℤ) (μ₀ : ℕ → ℤ) (live₀ : Set ℤ) : Prop :=
  ∀ (d np op powers binLen fr : ℕ) (u : WalshOperandWords L) (mem : ℕ → ℤ) (r : Set ℤ),
    d+12 ≤ lim.depth → top ≤ fr → fr+h2Q3KReadWs L ≤ lim.space →
    (∀ z < top, mem z = μ₀ z) → live₀ ⊆ r →
    np+L ≤ fr → op+L ≤ fr →
    (∀ i : Fin L, mem (np+i.val) = ((u.1 i).val : ℤ) ∧ mem (op+i.val) = ((u.2 i).val : ℤ)) →
    oracleLightDenseSpan r np L → oracleLightDenseSpan r op L →
    L < binLen → powers+binLen ≤ fr → Seg mem powers (powList 2 binLen) →
    oracleLightDenseSpan r powers binLen →
    IMeets lim P pOper d (walshWeightedReadWords np op L right run powers ctx) mem r fuel
      (fun ret μ' r' => ret = operand u ∧
        (∀ z, (z < fr ∨ fr+h2Q3KReadWs L ≤ z) → μ' z = mem z) ∧ r ⊆ r')

/-! ## Linking -/

/-- Entry addresses of the fill procedures. -/
structure H2Q3KAddr where
  octx : ℕ
  oper : ℕ
  dict : ℕ
  obs : ℕ
  links : ℕ
  szeta : ℕ
  store : ℕ
  driver : ℕ

/-- A relocatable part of the fill library (as `H2Q3MPart`). A part may carry private helper
procedures: its library is installed at `base = own A 0 - ent 0`, so the helpers' addresses are
`base + i` (compute them from `A`). -/
structure H2Q3KPart (m : ℕ) (own : H2Q3KAddr → Fin m → ℕ)
    (Need Give : H2Q3KAddr → Program → Prop) where
  lib : H2Q3KAddr → Program
  len : ℕ
  hlen : ∀ A, (lib A).length = len
  ent : Fin m → ℕ
  spec : ∀ (A : H2Q3KAddr) (P : Program) (base : ℕ), (∀ i, own A i = base+ent i) →
    Installed P base (lib A) → Need A P → Give A P

/-- The word bound every fill procedure may assume (`polyBound h2Q3ValK h2Q3ValK [n]`, below
the stage's word need). The value facts below it are the math stub `h2Q3K_words`. -/
abbrev h2Q3KW (x : OracleInst) : ℕ := polyBound h2Q3ValK h2Q3ValK [x.n]

/-! ## Specifications of the procedures -/

/-- (F1a) `octx(r₀, z, side, oc)`, with the operand reader at `A.oper`. For request `z` and side
`right` (`side = 1` iff `right`), it writes at `oc` the record `[ctx, run]` and the reader context
in `[oc, oc+h2Q3KColWs D)`, after which the reader at `A.oper` meets the contract `H2Q3KOperOK`
for the operand `h2Q3KOp z right`, with `top = oc+h2Q3KColWs D` and fuel `c·(sites+1)^3`.

Algorithm/templates. `(q, ρ)` of `z` by the division procedure (`h2q3sDivBody`, spec
`h2q3bDiv_imeets`, `O(log)` once); the positions `ℓ(q), r(q)` from the reduced target as in the
words stage (`FrontierH2_Q3_DictWordsPos*`); `run = ρ − (mid+outer)`; the band numbers
`ℓ/width`, `r/width` (division procedure); the good catalog, the locator matrices, the shifts and
the region tables (`plan`) as the read context of the old reader chain
(`selectorHighDictionarySeedRegionalReader_meets` → `selectorHighDictionarySeedLoadedReader_meets`
→ `walshLocatorPhysicalContextBody`; context words `walshLocatorPhysicalArgs`, frames as in
`OracleLightPhysicalRequestFrameInitialization`). Band cells come from `red` (0/1 comparisons
mod `p` are reads of `red`, as in `FrontierL2_Build_BKVecRawBandsSrc*`); **no `emod`**.
**Cost risk:** the context must be built in `c·(count+1)·(sites+1)^4`; a band must not be
materialised at its full width `selectorPhysicalBandWidth` unless that is `≤ count·poly(sites)`
(else read the band lazily in the reader, within the fuel). -/
def H2Q3KOctxSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3KAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (o : H2Q3KObj x hp) (z : Fin (h2QReqs x hp)) (right : Bool)
    (oc : ℕ), o.Rec Q ps lim hn source plan b hb mem live → Std lim → d+24 ≤ lim.depth →
    o.fr₀ ≤ oc → oc+h2Q3KColWs o.D ≤ lim.space → ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.octx d [(o.r₀ : ℤ),(z.val : ℤ),(if right then 1 else 0),(oc : ℤ)] mem live
      (c*h2Q3KY o.D)
      (fun _ μ' r' => SameOutside mem μ' oc (h2Q3KColWs o.D) ∧ live ⊆ r' ∧
        ∃ (ctx : ℕ) (run : ℤ), Seg μ' oc [(ctx : ℤ),run] ∧ oracleLightDenseSpan r' oc 2 ∧
          |run| ≤ lim.word ∧ (ctx : ℤ) ≤ lim.word ∧
          H2Q3KOperOK lim P A.oper (mid x hp+outer x hp) right run ctx (oc+h2Q3KColWs o.D)
            (c*(h2QSites x hp+1)^3) (h2Q3KOp hn source plan b hb z right) μ' r')

/-- (F1b) `dict(r₀, oc, side, dst, w)`: one capped dictionary. Reads `[ctx, run]` at `oc`; for
every capped base of rank `j`, `dst+j ↦ h2Q3KDictVal D right operand (leaf j)`. Workspace
`[w, w+h2Q3KColWs D)`.

Algorithm/templates: the old 48-word seeded dictionary entry, relocated (all its procedures take
their indices as parameters): `selectorHighSeededDictionaryEntry_meets` (seed, two place tables,
prepared sweep), the seed via `selectorHighDictionarySeedPhysicalPipeline_meets` with the
operand reader `A.oper` (its `hOperand` from `H2Q3KOperOK`, the digit cells by
`selectorHighDictionaryRawDescriptor_digits`), the sweep `selectorHighPreparedDictionarySchedule_meets`,
the output by `selectorHighDictionaryPhysicalRankedOutput`. The sites and caps come from the
descriptor (`H2ADictNat`: `siteTab`, `capTab`, over `Fin sites` through `e`); transport the ranks
to `D.I` with `StrictMono e` and `e ∘ position = finSumFinEquiv`. Raw rows `12^L ≤ count`
(`selectorHighDictionaryRawRows_le_cappedCount`). Clock per raw row: the reader fuel. -/
def H2Q3KDictSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3KAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (o : H2Q3KObj x hp) (right : Bool)
    (operand : WalshOperandWords (mid x hp+outer x hp) → ℤ) (B : ℕ) (oc ctx fuel dst w : ℕ)
    (run : ℤ), o.Rec Q ps lim hn source plan b hb mem live → Std lim → d+24 ≤ lim.depth →
    Seg mem oc [(ctx : ℤ),run] → oracleLightDenseSpan live oc 2 → o.fr₀ ≤ oc →
    H2Q3KOperOK lim P A.oper (mid x hp+outer x hp) right run ctx (oc+h2Q3KColWs o.D) fuel operand
      mem live →
    |run| ≤ lim.word → (ctx : ℤ) ≤ lim.word →
    (∀ u, |operand u| ≤ B) → (((B+1)*16^(h2QSites x hp+1) : ℕ) : ℤ) ≤ lim.word →
    oc+h2Q3KColWs o.D ≤ dst → dst+o.D.count ≤ w → w+h2Q3KColWs o.D ≤ lim.space →
    ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.dict d [(o.r₀ : ℤ),(oc : ℤ),(if right then 1 else 0),(dst : ℤ),(w : ℤ)] mem live
      (c*((o.D.count+1)*((h2QSites x hp+1)^4+fuel)))
      (fun _ μ' r' => SameOn (fun y => (y < dst ∨ dst+o.D.count ≤ y) ∧
          (y < w ∨ w+h2Q3KColWs o.D ≤ y)) mem μ' ∧ live ⊆ r' ∧
        oracleLightDenseSpan r' dst o.D.count ∧
        ∀ j : Fin o.D.count, μ' (dst+j.val) = h2Q3KDictVal o.D right operand (h2Q3KLeaf o.D j))

/-- (F1c) `obs(r₀, z, values, w)`: the observations of request `z`,
`values+j ↦ h2Q3DObs z (leaf j)`. Workspace `[w, w+3·h2Q3KColWs D+2·count)`.

Algorithm: `octx(r₀,z,0,w)`, `octx(r₀,z,1,w+ColWs)`, `dict(r₀,w,0,uL,w')`,
`dict(r₀,w+ColWs,1,uR,w')` with `uL = w+2·ColWs`, `uR = uL+count`, `w' = uR+count` (the second
`dict` keeps the first context and `uL`: frames), then `values+j := uL[j]·uR[j]` (one loop).
Values: `h2Q3K_obs_eq`; the operand bound `B` and the word facts from `h2Q3K_words`. -/
def H2Q3KObsSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3KAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (o : H2Q3KObj x hp) (z : Fin (h2QReqs x hp)) (values w : ℕ),
    o.Rec Q ps lim hn source plan b hb mem live → Std lim → d+26 ≤ lim.depth →
    o.fr₀ ≤ values → values+o.D.count ≤ w → w+(3*h2Q3KColWs o.D+2*o.D.count) ≤ lim.space →
    ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.obs d [(o.r₀ : ℤ),(z.val : ℤ),(values : ℤ),(w : ℤ)] mem live
      (c*h2Q3KY o.D)
      (fun _ μ' r' => SameOn (fun y => (y < values ∨ values+o.D.count ≤ y) ∧
          (y < w ∨ w+(3*h2Q3KColWs o.D+2*o.D.count) ≤ y)) mem μ' ∧ live ⊆ r' ∧
        oracleLightDenseSpan r' values o.D.count ∧
        ∀ j : Fin o.D.count,
          μ' (values+j.val) = h2Q3DObs hn source plan b hb o.D.position z (h2Q3KLeaf o.D j))

/-- (F2) `links(r₀, lk, dst, zc, w)`: the capped zeta link table `H2Q3KLinksAt D lk dst zc`
(`5·count·sites` cells at `lk`). Workspace `[w, w+h2Q3KColWs D)`.

Algorithm/templates: `oracleLightHighCappedZetaLinkSchedule_produces`
(OracleLightHighLinkedObservedZeta.lean:265; every index is already a parameter, install its
~22 procedures, `emodBody` and `exactQuotientBody` included, in the part's library) on
`Fin sites` with the site/cap tables of the descriptor; the block offsets are `offT`; the
place tables `2^i`, `4^i` (`i < sites`) and the search powers `2^i` (`i < levels`,
`2^sites+1 < 2^levels`) by doubling. Transport to `D.I` through `e` (`StrictMono e`).
The arena and the zero cell lie below the workspace (`dst+count·(sites+1) ≤ w`, `zc < w`): the
generator runs under limits restricted to `w+h2Q3KColWs D`, and its address words must fit them
(sub-skeleton `FrontierH2_Q3_DictBankK2Fmt`). -/
def H2Q3KLinksSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3KAddr) (P : Program) :
    Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (o : H2Q3KObj x hp) (lk dst zc w : ℕ),
    o.Rec Q ps lim hn source plan b hb mem live → Std lim → d+12 ≤ lim.depth →
    o.fr₀ ≤ lk → lk+5*o.D.count*h2QSites x hp ≤ w → w+h2Q3KColWs o.D ≤ lim.space →
    dst+o.D.count*(h2QSites x hp+1) ≤ w → zc < w →
    ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.links d [(o.r₀ : ℤ),(lk : ℤ),(dst : ℤ),(zc : ℤ),(w : ℤ)] mem live
      (c*((o.D.count+1)*(h2QSites x hp+1)^4))
      (fun _ μ' r' => SameOn (fun y => (y < lk ∨ lk+5*o.D.count*h2QSites x hp ≤ y) ∧
          (y < w ∨ w+h2Q3KColWs o.D ≤ y)) mem μ' ∧ live ⊆ r' ∧
        oracleLightDenseSpan r' lk (5*o.D.count*h2QSites x hp) ∧
        H2Q3KLinksAt o.D μ' lk dst zc)

open Classical in
/-- (F3) `szeta`: the LCM seed and the capped zeta passes, the 13-word ABI of
`oracleLightLCMSeedZetaBody`. This is `oracleLightLCMCappedSeedZeta_meets` together with
`oracleLightLCMCappedSeedZeta_initialized`, **re-proved with index parameters**: the bodies that
call fixed indices (`oracleLightLCMSeedZetaBody` → 59/61, `oracleLightLCMSeedEntryBody` → 56/58,
`oracleLightLCMWeightSweepBody` → 54) are copied with parameters; the library holds them with
`selectorHighZetaPassBody`, `selectorHighZetaScheduleBody`, `selectorHighRedistributionSeedSweepBody`,
`selectorHighRedistributionWeightReadBody`, `walshRedistributionWeightSetupBody`,
`walshRedistributionWeightsBody`, `walshLCMBody`, `walshGcdBody`, `emodBody`,
`exactQuotientBody` (their lemmas already take `P[i]? = some _`). Clock: the existing time
`oracleLightLCMSeedEntryTime H count+selectorHighZetaScheduleTime count passes+40`, bounded by
`oracleLightLCMSeedEntryTime_le`. -/
def H2Q3KSzetaSpec (c : ℕ) (A : H2Q3KAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {I G : Type} [Fintype I] [LinearOrder I] (sites : G → Finset I)
    (cap : G → ℕ) (query : I → Option (Bool × Bool)) (observe : (I → Option (Bool × Bool)) → ℤ)
    (B : ℤ) (n powers scratch weightBase orders values t a dst links zeroCell : ℕ)
    (μ : ℕ → ℤ) (ready : Set ℤ),
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let H := Fintype.card (alignedBasePrivateSites query)
    let baseline := (ordinaryLeafSites query).card
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let leaf := fun j : Fin count => (ranking.symm j).val
    let seed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto H) baseline a t observe
    let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨fun _ => some (false,false),by intro group; simp⟩
    let lookup := fun base =>
      if h : AlignedBaseWithinCaps sites cap base then ranking ⟨base,h⟩ else ranking fallback
    let schedule := (Finset.univ.sort : List I).reverse
    let passes := schedule.length
    0 < n → H ≤ 6*(Nat.log 2 n+1) →
    d+8 ≤ lim.depth →
    scratch+(Nat.log 2 (2^(10*H)+1)+2) ≤ lim.space →
    powers+walshRedistributionWeightBits H ≤ scratch →
    weightBase+(H+1)^2 ≤ scratch →
    Apart weightBase ((H+1)^2) powers (walshRedistributionWeightBits H) →
    (lim.space : ℤ) ≤ lim.word → (2*n : ℤ)^132 ≤ lim.word →
    Seg μ powers (powList 2 (walshRedistributionWeightBits H)) →
    a ≤ t → a ≤ H → (t : ℤ) ≤ lim.word →
    orders+count ≤ scratch → values+count ≤ scratch → dst+count ≤ lim.space →
    Apart orders count weightBase ((H+1)^2) → Apart values count weightBase ((H+1)^2) →
    Apart dst count orders count → Apart dst count values count →
    Apart dst (count*(passes+1)) weightBase ((H+1)^2) →
    Apart dst (count*(passes+1)) powers (walshRedistributionWeightBits H) →
    (∀ j : Fin count, μ (orders+j.val) = (((ordinaryLeafSites (leaf j)).card-baseline : ℕ) : ℤ) ∧
      μ (values+j.val) = observe (leaf j) ∧ |observe (leaf j)| ≤ lim.word ∧
      (Nat.lcmUpto H : ℤ)*|observe (leaf j)| ≤ lim.word) →
    links+5*count*passes ≤ scratch → dst+count*(passes+1) ≤ lim.space →
    Apart dst (count*(passes+1)) links (5*count*passes) →
    Apart links (5*count*passes) weightBase ((H+1)^2) →
    (5*count : ℕ) ≤ lim.word → (5 : ℤ) ≤ lim.word → (passes : ℤ)+1 ≤ lim.word →
    0 ≤ B → 5^passes*B ≤ lim.word →
    (zeroCell < scratch ∧ Outside dst (count*(passes+1)) zeroCell ∧
      Outside weightBase ((H+1)^2) zeroCell ∧ μ zeroCell = 0) →
    (∀ i : Fin count, |seed (leaf i)| ≤ B) →
    (∀ k (hk : k < passes) (i : Fin count) (j : Fin 5),
      μ (links+5*count*k+(5*i.val+j.val)) =
        (highZetaRankAddress leaf lookup schedule[k] (dst+count*k) zeroCell i j : ℤ)) →
    oracleLightDenseSpan ready powers (walshRedistributionWeightBits H) →
    oracleLightDenseSpan ready orders count → oracleLightDenseSpan ready values count →
    oracleLightDenseSpan ready links (5*count*passes : ℕ) → (zeroCell : ℤ) ∈ ready →
    IMeets lim P A.szeta d
      [H,powers,walshRedistributionWeightBits H,scratch,weightBase,count,orders,values,t,a,dst,
        passes,links] μ ready
      (c*((count+1)*(passes+H+1)^4))
      (fun _ μ' r' => ready ⊆ r' ∧ oracleLightDenseSpan r' (dst+count*passes : ℕ) count ∧
        (∀ i : Fin count, μ' (dst+count*passes+i.val) = (alignedCappedZetaTable sites cap seed).get i) ∧
        (∀ z < scratch, Outside dst (count*(passes+1)) z →
          Outside weightBase ((H+1)^2) z → μ' z = μ z))

/-- (F4) `store`: `selectorHighZetaColumnStoreBody` (args `[count, src, dst+col, jobs]`),
`dst+i·jobs+col ↦ src+i`. From `selectorHighZetaColumnStore_meets` and
`selectorHighZetaColumnStore_initialized`. -/
def H2Q3KStoreSpec (c : ℕ) (A : H2Q3KAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d count src dst jobs col : ℕ) (μ : ℕ → ℤ) (ready : Set ℤ),
    Std lim → col < jobs → jobs ≤ lim.space → src+count ≤ lim.space →
    dst+count*jobs ≤ lim.space → Apart src count dst (count*jobs) →
    (∀ i < count, |μ (src+i)| ≤ lim.word) → oracleLightDenseSpan ready src count →
    IMeets lim P A.store d [(count : ℤ),(src : ℤ),((dst+col : ℕ) : ℤ),(jobs : ℤ)] μ ready
      (c*(count+1))
      (fun _ μ' r' => ready ⊆ r' ∧ (∀ i < count, μ' (dst+i*jobs+col) = μ (src+i)) ∧
        (∀ i < count, ((dst+i*jobs+col : ℕ) : ℤ) ∈ r') ∧
        ∀ z, (∀ i < count, z ≠ dst+i*jobs+col) → μ' z = μ z)

/-- (F5) **The stage body** at `driver`, on the tabs record `o` at `r₀ = o.r₀`, `fr₀ = o.fr₀`
(the algorithm and layout of the module doc). Cells below `fr₀` are unchanged. Time
`c·(h2Q3KFillWork D+1)`.

Obligations: the header and `H2ADictAt` (`ctx` and `H2QCtxOk` from the `H2Q3DRed` record at
`r₁`, framed by `frontierH2C5Q_passFrame`; the facts of `H2Q3DictFacts`; the zeta identity per
request column from the column's representative, `h2Q3K_obsZeta`, `h2Q3K_queryCounts`); unused
columns are zero (the zeroing pass, untouched by `store`); `H2Q3KWordsAt` by frame (below `fr₀`).
The word facts of `szeta` (`(2n)^132`, `B = max |seed|`, `5^sites·B`) from `h2Q3K_words`
and `h2Q3K_guard`. -/
def H2Q3KDriverSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3KAddr) (P : Program) :
    Prop :=
  ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (o : H2Q3KObj x hp),
    o.Rec Q ps lim hn source plan b hb mem live → Std lim → d+32 ≤ lim.depth →
    o.fr₀+h2Q3KFillCells o.D ≤ lim.space → ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word →
    ∃ body, P[A.driver]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' : ℕ),
        t ≤ c*(h2Q3KFillWork o.D+1) ∧
        OracleNativeInitializedExec lim P d body ⟨frame [(b : ℤ),(o.r₀ : ℤ),(o.fr₀ : ℤ)],mem⟩ out t
          live live' ∧
        out.loc 0 = (r' : ℤ) ∧ o.fr₀ ≤ r' ∧ r'+3 ≤ o.fr₀+h2Q3KFillCells o.D ∧
        out.mem r' = ((r'+3 : ℕ) : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < o.fr₀, out.mem z = mem z) ∧
        H2Q3KFilled Q ps lim x hp hn source plan b hb out.mem live' r' (r'+3)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankKSub` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' `bank` fill: shared tools of the part sub-skeletons

The sub-skeletons of the fill parts F1a, F1b, F2 and F3 (`FrontierH2_Q3_DictBankK{1a,1b,2,3}Fmt`)
share three things.

* **Sub-parts** (`H2Q3KSub`): a part's private library is linked from relocatable sub-parts over
  the part's own address record `α`, in the same way as `H2Q3KPart` over `H2Q3KAddr`. A part's
  `_of_parts` links them into one `H2Q3KPart`. That part's library at `A` is installed at
  `base = own A 0 - ent 0`, so the sub-addresses are computed from that base.
* **The transported dictionary** (`h2Q3KTSites`, `h2Q3KTCount`, `h2Q3KTLeaf`, `H2Q3KTLinksAt`).
  The legacy procedures (the link schedule, the seeded dictionary) are proved over
  `Fin ((M+k)+(M+k)) = Fin (h2QSites x hp)`, but the descriptor's dictionary is over `D.I`. The
  descriptor (`H2ADictNat`) gives `e : D.I ≃ Fin sites` with `StrictMono e`. The objects over
  `Fin sites` use the pushed sites `g ↦ (D.sites g).map e`. The transport lemmas
  (`FrontierH2_Q3_DictBankKSubParts`) follow from the rank formula `h2q3m2_rank_formula`.
* **Restricted limits** (`h2Q3KLim`). Legacy postconditions only frame the cells below their
  frontier `fr`, and their scratch is everything at or above `fr`. A part runs the legacy
  procedure under `⟨lim.word, top, lim.depth⟩` with `top` the end of its workspace. The tool
  `h2Q3K_iexec_restrict` turns that run into a run under `lim` that leaves every cell
  `≥ top` unchanged. This gives the upper frame of `H2Q3KLinksSpec` and `H2Q3KDictSpec`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Sub-parts -/

/-- A relocatable sub-part of a fill part's private library, over the address record `α`. -/
structure H2Q3KSub (α : Type) (m : ℕ) (own : α → Fin m → ℕ) (Need Give : α → Program → Prop) where
  lib : α → Program
  len : ℕ
  hlen : ∀ A, (lib A).length = len
  ent : Fin m → ℕ
  spec : ∀ (A : α) (P : Program) (base : ℕ), (∀ i, own A i = base+ent i) →
    Installed P base (lib A) → Need A P → Give A P

/-- (proved) An installed concatenation installs both halves (as `h2Q3S_installed_append`). -/
theorem h2Q3K_installed_append {P : Program} {base : ℕ} {l₁ l₂ : Program}
    (h : Installed P base (l₁ ++ l₂)) : Installed P base l₁ ∧ Installed P (base+l₁.length) l₂ := by
  constructor
  · intro i hi
    rw [h i (by simp; omega), List.getElem?_append_left hi]
  · intro i hi
    have := h (l₁.length+i) (by simp; omega)
    rw [← Nat.add_assoc] at this
    rw [this, List.getElem?_append_right (by omega)]
    simp

/-- (proved) An installed list gives the code of each of its slots. -/
theorem h2Q3K_installed_get {P : Program} {base : ℕ} {l : Program} (h : Installed P base l)
    (i : ℕ) (hi : i < l.length) : P[base+i]? = some l[i] := by
  rw [h i hi]
  exact List.getElem?_eq_getElem hi

/-! ## Restricted limits -/

/-- The limits `lim` with the space cut down to `top`. -/
def h2Q3KLim (lim : Limits) (top : ℕ) : Limits := ⟨lim.word, top, lim.depth⟩

/-! ## The transported dictionary (over `Fin sites`) -/

section Transport

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The site groups pushed to `Fin sites` along `e`. -/
def h2Q3KTSites (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp)) :
    D.SG → Finset (Fin (h2QSites x hp)) :=
  fun g => (D.sites g).map e.toEmbedding

open Classical in
/-- The number of capped bases over `Fin sites`. It equals `D.count` (`h2Q3KT_count`). -/
def h2Q3KTCount (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp)) : ℕ :=
  ∑ code, alignedMaskBlockSize (h2Q3KTSites D e) D.cap code

open Classical in
/-- The capped base of rank `j` over `Fin sites`. -/
def h2Q3KTLeaf (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp)) (j : Fin (h2Q3KTCount D e)) :
    Fin (h2QSites x hp) → Option (Bool × Bool) :=
  ((alignedCappedBaseOffsetRank (h2Q3KTSites D e) D.cap (alignedBlockOffsets _) rfl).symm j).val

open Classical in
/-- `H2Q3KLinksAt` over `Fin sites`: the conclusion of
`oracleLightHighCappedZetaLinkSchedule_produces` for the pushed sites. -/
def H2Q3KTLinksAt (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp)) (mem : ℕ → ℤ)
    (links dst zc : ℕ) : Prop :=
  let sites := h2Q3KTSites D e
  let count := h2Q3KTCount D e
  let ranking := alignedCappedBaseOffsetRank sites D.cap (alignedBlockOffsets _) rfl
  let leaf := fun j : Fin count => (ranking.symm j).val
  let fallback : {base // AlignedBaseWithinCaps sites D.cap base} :=
    ⟨fun _ => some (false,false),by intro group; simp⟩
  let lookup := fun base =>
    if h : AlignedBaseWithinCaps sites D.cap base then ranking ⟨base,h⟩ else ranking fallback
  let schedule := (Finset.univ.sort : List (Fin (h2QSites x hp))).reverse
  ∀ k (hk : k < schedule.length) (i : Fin count) (j : Fin 5),
    mem (links+5*count*k+(5*i.val+j.val)) =
      (highZetaRankAddress leaf lookup schedule[k] (dst+count*k) zc i j : ℤ)

/-- The dictionary value of side `right` at a leaf over `Fin sites` (`L+L`), in the form of
`selectorHighDictionaryPhysicalRankedOutput`. -/
def h2Q3KTDictVal (right : Bool) (operand : WalshOperandWords (mid x hp+outer x hp) → ℤ)
    (w : Fin (h2QSites x hp) → Option (Bool × Bool)) : ℤ :=
  (if right then highWalshRightDictionary else highWalshLeftDictionary) operand (w ∘ finSumFinEquiv)

end Transport

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK1aFmt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1a `octx`/`oper`: sub-skeleton (formats and specifications)

## The cost risk, settled

`octx` materializes the **whole operand table** of side `right` of request `z`:
`tab + idx u ↦ h2Q3KOp z right u` for all `12^L` operand words `u` (`L = mid+outer`). The reader
`oper` then only computes the mixed-radix index `idx u` from the two digit words and does one
read, in `O(L)` steps. The sizes, with `12^L ≤ count` (`selectorHighDictionaryRawRows_le_cappedCount`,
the stub `h2Q3K1a_twelve_le`):

* operand table: `12^L ≤ count` cells;
* gated band table: `2^L·4^k·4^k·4^M = 8^L ≤ count` cells (block by its mask code `< 2^L`,
  then the normal word, the frequency word, and the two middle words);
* locator matrices `Γ, Ξ` (`L·L` cells) and the good table (`2^L` cells).

Work per `octx` call:

* the locator matrices (the greedy `deterministicBinaryLocatorMatrices`, over `C(L,M)` subsets)
  and the good table: `2^{1.1L}·poly ≪ count`;
* the band: the source cells from `red`, then an **in-place fast Walsh transform** over the `k`
  frequency bits, `8^L·k` steps (a naive sum per cell costs `8^L·2^k`, about `2^{3.8L}`, which
  is too much), then translation and gate per cell: `8^L·poly`;
* the operand table: `12^L·poly(L)` (one locator read, a crop test over at most `pairC` regions,
  and one band read per word).

All of these fit in `c·(count+1)·(sites+1)^4`.

## Layout of the octx frame `[oc, oc+ColWs)` (`S = sites`, `cnt = count`)

| cells | content |
|---|---|
| `oc, oc+1` | `[ctx, run]` with `ctx = oc+2` |
| `oc+2 .. oc+4` | the reader record `[tab, p4, p3]` |
| `oc+5 .. oc+7` | the band key `[slab, bandNo, b]` (`H2Q3K1aKeyAt`, written by `top`) |
| `p4 = oc+8` | `powList 4 (L+1)` |
| `p3 = oc+8+(S+1)` | `powList 3 L` |
| `lc = h2q3k1aLc oc S` | `Γ` (rows `0..M-1`), `Ξ` (rows `M..L-1`), `L` columns each; then the good table at `lc+L·L` |
| `tb = h2q3k1aTb oc S cnt` | the gated band table (`h2q3k1aCell`) |
| `tab = h2q3k1aTab oc S cnt` | the operand table (`h2q3k1aIdx`) |
| `[h2q3k1aWk oc S cnt, oc+ColWs)` | sub-part scratch (`≥ 32·(cnt+1)·(S+8)²` cells) |

## Sub-parts

| sub-part | ABI | spec |
|---|---|---|
| K1a-r `oper` (body fixed here) | `walshWeightedReadWords` | `H2Q3K1aReaderSpec` |
| K1a-a `loc` | `[r₀, oc]` | `H2Q3K1aLocSpec` |
| K1a-b `band` | `[r₀, z, side, oc]` | `H2Q3K1aBandSpec` |
| K1a-c `fill` | `[r₀, z, side, oc]` (reads `run` at `oc+1`) | `H2Q3K1aFillSpec` |
| K1a-t `top` (`octx`) | `[r₀, z, side, oc]` | `H2Q3K1aTopSpec` (= `H2Q3KOctxSpec`) |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Encodings -/

/-- A bit word as a number. -/
def h2q3k1aBits {m : ℕ} (f : Fin m → Bool) : ℕ := ∑ i, if f i then 2^i.val else 0

/-- The mask code of a site set. -/
def h2q3k1aMask {n : ℕ} (Q : Finset (Fin n)) : ℕ := ∑ i ∈ Q, 2^i.val

/-- The operand-table index of an operand word: `Σ u.1 i·4^i + 4^L·Σ u.2 i·3^i < 12^L`. -/
def h2q3k1aIdx {L : ℕ} (u : WalshOperandWords L) : ℕ :=
  (∑ i, (u.1 i).val*4^i.val)+4^L*∑ i, (u.2 i).val*3^i.val

/-- The band-table cell of `(Q, normal, freq, h)` (`< 8^(M+k)`). -/
def h2q3k1aCell {M k : ℕ} (Q : WalshBandBlock M k) (normal freq : Fin k → Bool)
    (h : (Fin M → Bool) × (Fin M → Bool)) : ℕ :=
  h2q3k1aMask Q.1*4^(M+k)+(h2q3k1aBits normal*2^k+h2q3k1aBits freq)*4^M+
    h2q3k1aBits h.1*2^M+h2q3k1aBits h.2

/-! ## Layout -/

def h2q3k1aLc (oc S : ℕ) : ℕ := oc+16*(S+8)^2
def h2q3k1aTb (oc S cnt : ℕ) : ℕ := h2q3k1aLc oc S+S*S+cnt
def h2q3k1aTab (oc S cnt : ℕ) : ℕ := h2q3k1aTb oc S cnt+cnt
def h2q3k1aWk (oc S cnt : ℕ) : ℕ := h2q3k1aTab oc S cnt+cnt

/-! ## Mathematical objects -/

section Math

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The gated band of side `right` of request `z` (the `left'`/`right'` of
`walshRegionalSourceGatedOperands` in `h2Q3KOps`). -/
def h2q3k1aBand (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (z : Fin (h2QReqs x hp)) (right : Bool) :
    WalshBandTransform ℤ (mid x hp) (outer x hp) :=
  let layout := oracleUnitPackedLayout x (finProdFinEquiv.symm z).1.val hp
  let M := layout.middleBits
  let k := outer x hp
  let good := selectorPhysicalGoodCatalog M k
  let order := selectorPhysicalSortedSuffixRank good
  let width := selectorPhysicalBandWidth good
  let pos := layout.positions source hn
  let l := (finProdFinEquiv pos.1).val
  let r := (finProdFinEquiv pos.2).val
  let pair := APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ
  if right then
    walshRegionalSourceGatedBand true (layout.physicalWalshBand true source good order (r/width))
      pair.1 plan.shiftsL plan.shiftsR (finProdFinEquiv.symm ⟨b,hb⟩).1
      (finProdFinEquiv.symm ⟨b,hb⟩).2 plan.regions plan.sites plan.capR
  else
    walshRegionalSourceGatedBand false (layout.physicalWalshBand false source good order (l/width))
      pair.1 plan.shiftsL plan.shiftsR (finProdFinEquiv.symm ⟨b,hb⟩).1
      (finProdFinEquiv.symm ⟨b,hb⟩).2 plan.regions plan.sites plan.capL

/-- The run of request `z`. -/
def h2q3k1aRun (z : Fin (h2QReqs x hp)) : ℤ :=
  ((finProdFinEquiv.symm z).2.val : ℤ)-((mid x hp+outer x hp : ℕ) : ℤ)

/-- The slab `q/n²` of request `z = (q, ρ)`: the physical band depends on `q` only through it
(`l2bk_physicalWalshBand_congr`). -/
def h2q3k1aSlab (z : Fin (h2QReqs x hp)) : ℕ := (finProdFinEquiv.symm z).1.val/(x.n*x.n)

/-- The band number of side `right` of request `z` (`ℓ/width` or `r/width` in `h2q3k1aBand`). -/
def h2q3k1aBandNo (hn : 0 < x.n) (source : ℕ → ℤ) (z : Fin (h2QReqs x hp)) (right : Bool) : ℕ :=
  let layout := oracleUnitPackedLayout x (finProdFinEquiv.symm z).1.val hp
  let width := selectorPhysicalBandWidth (selectorPhysicalGoodCatalog layout.middleBits (outer x hp))
  let pos := layout.positions source hn
  if right then (finProdFinEquiv pos.2).val/width else (finProdFinEquiv pos.1).val/width

/-- (proved) The operand from the gated band. -/
theorem h2q3k1a_op_eq (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (z : Fin (h2QReqs x hp)) (right : Bool) :
    h2Q3KOp hn source plan b hb z right =
      walshRegionalCrop plan.regions plan.sites (if right then plan.capR else plan.capL)
        (if right then plan.capL else plan.capR)
        (fun w => walshGlobalOperand right (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))
          (APSP.PriceCertificate.deterministicBinaryLocatorMatrices (mid x hp) (outer x hp)
            Finset.univ).1
          (APSP.PriceCertificate.deterministicBinaryLocatorMatrices (mid x hp) (outer x hp)
            Finset.univ).2
          (h2q3k1aBand hn source plan b hb z right) (h2q3k1aRun z) w.1 w.2) := by
  cases right <;> rfl

end Math

/-! ## Memory records -/

/-- The reader record at `ctx`: `[tab, p4, p3]`, the place tables, and the operand table, all
initialized and below `top`. -/
def H2Q3K1aCtxAt (mem : ℕ → ℤ) (live : Set ℤ) (L ctx top : ℕ)
    (operand : WalshOperandWords L → ℤ) : Prop :=
  ∃ tab p4 p3 : ℕ, Seg mem ctx [(tab : ℤ),(p4 : ℤ),(p3 : ℤ)] ∧ oracleLightDenseSpan live ctx 3 ∧
    Seg mem p4 (powList 4 (L+1)) ∧ oracleLightDenseSpan live p4 (L+1) ∧
    Seg mem p3 (powList 3 L) ∧ oracleLightDenseSpan live p3 L ∧
    (∀ u, mem (tab+h2q3k1aIdx u) = operand u) ∧ oracleLightDenseSpan live tab (12^L) ∧
    ctx+3 ≤ top ∧ p4+(L+1) ≤ top ∧ p3+L ≤ top ∧ tab+12^L ≤ top

/-- The locator record at `lc`: `Γ`, `Ξ` as `0/1` cells and the good table by mask code. -/
def H2Q3K1aLocAt (mem : ℕ → ℤ) (live : Set ℤ) (M k lc : ℕ) : Prop :=
  (∀ (i : Fin M) (j : Fin (M+k)), mem (lc+i.val*(M+k)+j.val) =
    (((APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ).1 i j).val : ℤ)) ∧
  (∀ (i : Fin k) (j : Fin (M+k)), mem (lc+(M+i.val)*(M+k)+j.val) =
    (((APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ).2 i j).val : ℤ)) ∧
  (∀ Q : WalshBandBlock M k, mem (lc+(M+k)*(M+k)+h2q3k1aMask Q.1) =
    if Q ∈ selectorPhysicalGoodCatalog M k then 1 else 0) ∧
  oracleLightDenseSpan live lc ((M+k)*(M+k)+2^(M+k))

/-- The gated band table at `tb`. -/
def H2Q3K1aBandAt (mem : ℕ → ℤ) (live : Set ℤ) {M k : ℕ} (band : WalshBandTransform ℤ M k)
    (tb : ℕ) : Prop :=
  (∀ Q normal freq h, mem (tb+h2q3k1aCell Q normal freq h) = band Q normal freq h) ∧
  oracleLightDenseSpan live tb (8^(M+k))

/-- The band key at `oc+5`: `[slab, bandNo, b]`. The band needs it: `slab` and `bandNo` cost
`Θ(log n)` divisions from `z` (outside the band's clock, which is `n`-free), and the shift pair
`(i, j)` of `b` is not otherwise reachable. `top` writes it. -/
def H2Q3K1aKeyAt (mem : ℕ → ℤ) (live : Set ℤ) (oc slab bandNo b : ℕ) : Prop :=
  Seg mem (oc+5) [(slab : ℤ),(bandNo : ℤ),(b : ℤ)] ∧ oracleLightDenseSpan live (oc+5) 3

/-! ## The reader (fixed) -/

/-- The operand reader (locals as `walshWeightedReadWords`: `0 np, 1 op, 2 L, 3 bit, 4 run,
5 powers, 6 ctx`): `ret = tab[Σ np[i]·4^i + 4^L·Σ op[i]·3^i]`. -/
def h2q3k1aReaderBody : Stmt :=
  .set 7 (M (v 6 +' k 0)) ;; .set 8 (M (v 6 +' k 1)) ;; .set 9 (M (v 6 +' k 2)) ;;
  .set 10 (k 0) ;; .set 11 (k 0) ;;
  .for 12 (v 2)
    (.set 10 (v 10 +' (M (v 0 +' v 12) *' M (v 8 +' v 12))) ;;
      .set 11 (v 11 +' (M (v 1 +' v 12) *' M (v 9 +' v 12)))) ;;
  .set 13 (M (v 8 +' v 2)) ;;
  .set 0 (M ((v 7 +' v 10) +' (v 13 *' v 11)))

/-- (K1a-r) The reader at `A.oper` meets the reader contract on every reader record. -/
def H2Q3K1aReaderSpec (cr : ℕ) (pOper : ℕ) (P : Program) : Prop :=
  ∀ (lim : Limits) (L : ℕ) (right : Bool) (run : ℤ) (ctx top : ℕ)
    (operand : WalshOperandWords L → ℤ) (μ₀ : ℕ → ℤ) (live₀ : Set ℤ),
    Std lim → ((12^L : ℕ) : ℤ) ≤ lim.word → (top : ℤ) ≤ lim.word →
    H2Q3K1aCtxAt μ₀ live₀ L ctx top operand →
    H2Q3KOperOK lim P pOper L right run ctx top (cr*(L+1)) operand μ₀ live₀

/-! ## Sub-part addresses and specifications -/

/-- The sub-part addresses of F1a. -/
structure H2Q3K1aAddr where
  octx : ℕ
  oper : ℕ
  loc : ℕ
  band : ℕ
  fill : ℕ

/-- The common hypotheses of the F1a sub-specs: the objects `o` of `mem₀`, the octx frame `oc`,
and the current memory `mem`, which agrees with `mem₀` below `oc`. -/
def H2Q3K1aPre (Q : H2MDictReq) (ps : PlanStage) (lim : Limits) (d : ℕ) {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem₀ mem : ℕ → ℤ) (live₀ live : Set ℤ)
    (o : H2Q3KObj x hp) (oc : ℕ) : Prop :=
  o.Rec Q ps lim hn source plan b hb mem₀ live₀ ∧ Std lim ∧ d+20 ≤ lim.depth ∧
  o.fr₀ ≤ oc ∧ oc+h2Q3KColWs o.D ≤ lim.space ∧ ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word ∧
  (∀ y < oc, mem y = mem₀ y) ∧ live₀ ⊆ live

/-- The frame of an F1a sub-part writing `[out, out+n)` and the scratch above
`h2q3k1aWk`: nothing else in or out of the octx frame changes. -/
def H2Q3K1aFrame (mem μ' : ℕ → ℤ) (oc S cnt ws out n : ℕ) : Prop :=
  ∀ y, Outside out n y → (y < h2q3k1aWk oc S cnt ∨ ws ≤ y) → μ' y = mem y

/-- (K1a-a) `loc(r₀, oc)`: the locator record at `lc`. -/
def H2Q3K1aLocSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3K1aAddr) (P : Program) :
    Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem₀ mem : ℕ → ℤ) (live₀ live : Set ℤ) (o : H2Q3KObj x hp) (oc : ℕ),
    H2Q3K1aPre Q ps lim d hn source plan b hb mem₀ mem live₀ live o oc →
    IMeets lim P A.loc d [(o.r₀ : ℤ),(oc : ℤ)] mem live (c*((o.D.count+1)*(h2QSites x hp+1)^4))
      (fun _ μ' r' => H2Q3K1aFrame mem μ' oc (h2QSites x hp) o.D.count (oc+h2Q3KColWs o.D)
          (h2q3k1aLc oc (h2QSites x hp)) ((h2QSites x hp)*(h2QSites x hp)+o.D.count) ∧
        live ⊆ r' ∧ H2Q3K1aLocAt μ' r' (mid x hp) (outer x hp) (h2q3k1aLc oc (h2QSites x hp)))

/-- (K1a-b) `band(r₀, z, side, oc)`: the gated band table at `tb`, given the locator record and
the band key at `oc+5` (spec fix: without the key the band would need `b`, which no record
holds, and `Θ(log n)` divisions, which its clock does not pay). -/
def H2Q3K1aBandSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3K1aAddr) (P : Program) :
    Prop :=
  ps.pairC ≤ planPairC →
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem₀ mem : ℕ → ℤ) (live₀ live : Set ℤ) (o : H2Q3KObj x hp) (z : Fin (h2QReqs x hp))
    (right : Bool) (oc : ℕ),
    H2Q3K1aPre Q ps lim d hn source plan b hb mem₀ mem live₀ live o oc →
    H2Q3K1aLocAt mem live (mid x hp) (outer x hp) (h2q3k1aLc oc (h2QSites x hp)) →
    H2Q3K1aKeyAt mem live oc (h2q3k1aSlab z) (h2q3k1aBandNo hn source z right) b →
    IMeets lim P A.band d [(o.r₀ : ℤ),(z.val : ℤ),(if right then 1 else 0),(oc : ℤ)] mem live
      (c*((o.D.count+1)*(h2QSites x hp+1)^4))
      (fun _ μ' r' => H2Q3K1aFrame mem μ' oc (h2QSites x hp) o.D.count (oc+h2Q3KColWs o.D)
          (h2q3k1aTb oc (h2QSites x hp) o.D.count) o.D.count ∧
        live ⊆ r' ∧ H2Q3K1aBandAt μ' r' (h2q3k1aBand hn source plan b hb z right)
          (h2q3k1aTb oc (h2QSites x hp) o.D.count))

/-- (K1a-c) `fill(r₀, z, side, oc)`: the operand table at `tab`, given the locator record, the
band table and `run` at `oc+1`. -/
def H2Q3K1aFillSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3K1aAddr) (P : Program) :
    Prop :=
  ps.pairC ≤ planPairC →
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem₀ mem : ℕ → ℤ) (live₀ live : Set ℤ) (o : H2Q3KObj x hp) (z : Fin (h2QReqs x hp))
    (right : Bool) (oc : ℕ),
    H2Q3K1aPre Q ps lim d hn source plan b hb mem₀ mem live₀ live o oc →
    H2Q3K1aLocAt mem live (mid x hp) (outer x hp) (h2q3k1aLc oc (h2QSites x hp)) →
    H2Q3K1aBandAt mem live (h2q3k1aBand hn source plan b hb z right)
      (h2q3k1aTb oc (h2QSites x hp) o.D.count) →
    mem (oc+1) = h2q3k1aRun z → (oc+1 : ℤ) ∈ live →
    IMeets lim P A.fill d [(o.r₀ : ℤ),(z.val : ℤ),(if right then 1 else 0),(oc : ℤ)] mem live
      (c*((o.D.count+1)*(h2QSites x hp+1)^4))
      (fun _ μ' r' => H2Q3K1aFrame mem μ' oc (h2QSites x hp) o.D.count (oc+h2Q3KColWs o.D)
          (h2q3k1aTab oc (h2QSites x hp) o.D.count) o.D.count ∧
        live ⊆ r' ∧
        oracleLightDenseSpan r' (h2q3k1aTab oc (h2QSites x hp) o.D.count)
          (12^(mid x hp+outer x hp)) ∧
        ∀ u, μ' (h2q3k1aTab oc (h2QSites x hp) o.D.count+h2q3k1aIdx u) =
          h2Q3KOp hn source plan b hb z right u)

/-- (K1a-t) The top `octx` at `A.octx` (with the reader at `A.oper`) meets `H2Q3KOctxSpec`. -/
def H2Q3K1aTopSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3K1aAddr) (P : Program) :
    Prop :=
  ∀ A' : H2Q3KAddr, A'.octx = A.octx → A'.oper = A.oper → H2Q3KOctxSpec Q ps c A' P

end

end Frontier
end APSPResearch

end

/-! ### merged from `SelectorLocatorWinnerCommitRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Reinstall the winning pair using the existing candidate matrix writer.
Candidate-pair ABI with a single rank-record pointer replacing the two ranks. -/
def selectorLocatorWinnerCommitBody (pPair : ℕ) : Stmt :=
  .call pPair [v 0,v 1,v 2,v 3,v 4,v 5,v 6,M (v 7),M (v 7 +' k 1)] 0

theorem selectorLocatorWinnerCommit_meets
    {lim : Limits} {P : Program} {d entry pPair pColumn sourceA sourceB columns m k powers record : ℕ}
    {μ : ℕ → ℤ}
    (A : Matrix (Fin m) (Fin columns) (ZMod 2)) (B : Matrix (Fin k) (Fin columns) (ZMod 2))
    (site : Fin columns) (a : Fin (2^m)) (b : Fin (2^k))
    (he : P[entry]? = some (selectorLocatorWinnerCommitBody pPair))
    (hPair : P[pPair]? = some (selectorLocatorCandidatePairBody pColumn))
    (hColumn : P[pColumn]? = some selectorLocatorCandidateColumnBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hLeft : sourceA+site.val+m*columns ≤ sourceB)
    (hRight : sourceB+site.val+k*columns ≤ powers) (hEnd : powers+max m k ≤ lim.space)
    (hColumns : (columns : ℤ) ≤ lim.word) (hRecord : record+2 ≤ lim.space)
    (hPowWord : ((2^(max m k) : ℕ) : ℤ) ≤ lim.word)
    (hPow : ∀ i < max m k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hA : SelectorLocatorMatrixWords μ sourceA A) (hB : SelectorLocatorMatrixWords μ sourceB B)
    (hRankA : μ record = (a.val : ℤ)) (hRankB : μ (record+1) = (b.val : ℤ)) :
    Meets lim P entry d [sourceA,sourceB,columns,m,k,site.val,powers,record] μ
      (selectorLocatorCandidatePairTime m k+45)
      (fun ret out => ret = 0 ∧
        SelectorLocatorMatrixWords out sourceA (A.updateCol site (selectorLocatorCandidateVector a)) ∧
        SelectorLocatorMatrixWords out sourceB (B.updateCol site (selectorLocatorCandidateVector b)) ∧
        ∀ z, Outside sourceA (powers-sourceA) z → out z = μ z) := by
  have hm := Nat.le_max_left m k
  have hk := Nat.le_max_right m k
  have hSite := site.isLt
  have hRankAW : (a.val : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (a.isLt.le.trans (Nat.pow_le_pow_right (by decide) hm))).trans hPowWord
  have hRankBW : (b.val : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (b.isLt.le.trans (Nat.pow_le_pow_right (by decide) hk))).trans hPowWord
  have hAddr : ((record : ℤ)+1).toNat = record+1 := by omega
  apply Meets.of_body he
  unfold selectorLocatorWinnerCommitBody
  exact Ends.callTo
    (selectorLocatorCandidatePair_meets (d := d+1) A B site a b hPair hColumn hDepth
      hSpace hOne hLeft hRight hEnd hColumns hPowWord hPow hA hB)
    (fun _ _ h => h) (by light_side [hAddr,hRankA,hRankB]) (by omega) (by light_time)

/-- Scan every candidate rank pair, then install the winning columns.
ABI [matrix A, matrix B, ambient width, left dimension, right dimension, site,
powers, winner record, left rank count, right rank count, scoring context]. -/
def selectorLocatorSweepCommitBody (pSweep pCommit : ℕ) : Stmt :=
  .call pSweep [v 8,v 9,v 10] 11 ;;
  .call pCommit [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7] 0

/-- The scoring sweep can alter its trial column. The commit needs only
that every other column still agrees with the matrix before the round. -/
def SelectorLocatorRoundMatrixState {rows columns : ℕ}
    (mem : ℕ → ℤ) (base : ℕ) (site : Fin columns)
    (original : Matrix (Fin rows) (Fin columns) (ZMod 2)) : Prop :=
  ∃ current, SelectorLocatorMatrixWords mem base current ∧
    ∀ i j, j ≠ site → current i j = original i j

theorem selectorLocatorUpdateCol_of_agree {rows columns : ℕ}
    (A B : Matrix (Fin rows) (Fin columns) (ZMod 2)) (site : Fin columns)
    (value : Fin rows → ZMod 2) (h : ∀ i j, j ≠ site → A i j = B i j) :
    A.updateCol site value = B.updateCol site value := by
  ext i j
  by_cases he : j = site
  · subst j
    simp
  · simp [Matrix.updateCol_ne he,h i j he]

set_option maxHeartbeats 1800000 in
theorem selectorLocatorSweepCommit_meets
    {lim : Limits} {P : Program}
    {d entry pSweep pRight pVisit pCommit pPair pColumn
      sourceA sourceB columns m k powers record best len ctx stepFuel : ℕ} {μ : ℕ → ℤ}
    (A : Matrix (Fin m) (Fin columns) (ZMod 2)) (B : Matrix (Fin k) (Fin columns) (ZMod 2))
    (site : Fin columns) (score : ℕ → ℕ → ℕ) (inv : (ℕ → ℤ) → Prop) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLocatorSweepCommitBody pSweep pCommit))
    (hSweep : P[pSweep]? = some (selectorLocatorRankSweepBody pRight))
    (hRightSweep : P[pRight]? = some (selectorLocatorRightSweepBody pVisit))
    (hCommit : P[pCommit]? = some (selectorLocatorWinnerCommitBody pPair))
    (hPair : P[pPair]? = some (selectorLocatorCandidatePairBody pColumn))
    (hColumn : P[pColumn]? = some selectorLocatorCandidateColumnBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hLeft : sourceA+site.val+m*columns ≤ sourceB)
    (hRight : sourceB+site.val+k*columns ≤ powers) (hEnd : powers+max m k ≤ lim.space)
    (hColumns : (columns : ℤ) ≤ lim.word) (hRecord : record+2 ≤ lim.space)
    (_hBest : best+len ≤ lim.space)
    (hBestSep : ∀ i < len, Outside sourceA (powers-sourceA) (best+i))
    (hRecordSep : Outside sourceA (powers-sourceA) record ∧ Outside sourceA (powers-sourceA) (record+1))
    (hPowWord : ((2^(max m k) : ℕ) : ℤ) ≤ lim.word) (hCtx : (ctx : ℤ) ≤ lim.word)
    (hInit : inv μ)
    (hBestInit : SelectorLocatorLoadedScore μ best len (score 0 0))
    (hLeftInit : μ record = 0) (hRightInit : μ (record+1) = 0)
    (hVisit : ∀ (i : ℕ), i < 2^m → ∀ (j : ℕ), j < 2^k → ∀ (a : ℕ), a < 2^m → ∀ (b : ℕ), b < 2^k → ∀ mem, inv mem →
      mem record = (a : ℤ) → mem (record+1) = (b : ℤ) →
      SelectorLocatorLoadedScore mem best len (score a b) →
      Meets lim P pVisit (d+3) [i,j,ctx] mem stepFuel
        (fun _ out => inv out ∧
          out record = ((if score a b < score i j then i else a : ℕ) : ℤ) ∧
          out (record+1) = ((if score a b < score i j then j else b : ℕ) : ℤ) ∧
          SelectorLocatorLoadedScore out best len (max (score a b) (score i j))))
    (hInvariant : ∀ mem, inv mem →
      SelectorLocatorRoundMatrixState mem sourceA site A ∧
      SelectorLocatorRoundMatrixState mem sourceB site B ∧
      (∀ i < max m k, mem (powers+i) = ((2^i : ℕ) : ℤ)) ∧
      (∀ z, keep z → mem z = μ z)) :
    Meets lim P entry d [sourceA,sourceB,columns,m,k,site.val,powers,record,
      (2^m : ℕ),(2^k : ℕ),ctx] μ
      (selectorLocatorRankSweepTime (2^m) (2^k) stepFuel+selectorLocatorCandidatePairTime m k+115)
      (fun ret out => ret = 0 ∧ ∃ (a : Fin (2^m)) (b : Fin (2^k)),
        SelectorLocatorMatrixWords out sourceA (A.updateCol site (selectorLocatorCandidateVector a)) ∧
        SelectorLocatorMatrixWords out sourceB (B.updateCol site (selectorLocatorCandidateVector b)) ∧
        out record = (a.val : ℤ) ∧ out (record+1) = (b.val : ℤ) ∧
        SelectorLocatorLoadedScore out best len (score a.val b.val) ∧
        (∀ i < 2^m, ∀ j < 2^k, score i j ≤ score a.val b.val ∧
          (score i j = score a.val b.val → ¬ SelectorLocatorSeenRank a.val b.val i j)) ∧
        ∀ z, keep z → Outside sourceA (powers-sourceA) z → out z = μ z) := by
  have hm := Nat.le_max_left m k
  have hk := Nat.le_max_right m k
  have hSite := site.isLt
  have hmFit : ((2^m : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hm)).trans hPowWord
  have hkFit : ((2^k : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hk)).trans hPowWord
  apply Meets.of_body he
  unfold selectorLocatorSweepCommitBody
  refine Ends.callToThen
    (selectorLocatorRankSweepChoice_meets (d := d+1) score inv hSweep hRightSweep hDepth
      hmFit hkFit hCtx hOne (by positivity) (by positivity) hInit hBestInit hLeftInit hRightInit hVisit)
    ?_ (by light_side) (by omega) (by light_time)
  rintro ret mid ⟨_,hI,a,b,ha,hb,hA,hB,hLoaded,hMax⟩
  obtain ⟨⟨A',hLoadedA,hAgreeA⟩,⟨B',hLoadedB,hAgreeB⟩,hPow,hKeep⟩ := hInvariant mid hI
  let ra : Fin (2^m) := ⟨a,ha⟩
  let rb : Fin (2^k) := ⟨b,hb⟩
  refine Ends.callTo
    (selectorLocatorWinnerCommit_meets (d := d+1) A' B' site ra rb hCommit hPair hColumn
      hDepth hSpace hOne hLeft hRight hEnd hColumns hRecord hPowWord hPow hLoadedA hLoadedB hA hB)
    ?_ (by light_side) (by omega) (by light_time)
  rintro retC out ⟨hRet,hNewA,hNewB,hFrame⟩
  rw [selectorLocatorUpdateCol_of_agree _ _ _ _ hAgreeA] at hNewA
  rw [selectorLocatorUpdateCol_of_agree _ _ _ _ hAgreeB] at hNewB
  refine ⟨hRet,ra,rb,hNewA,hNewB,(hFrame _ hRecordSep.1).trans hA,
    (hFrame _ hRecordSep.2).trans hB,?_,hMax,fun z hz hs => (hFrame z hs).trans (hKeep z hz)⟩
  obtain ⟨digits,hDigits,hValue⟩ := hLoaded
  exact ⟨digits,fun i hi => ⟨(hDigits i hi).1,(hFrame _ (hBestSep i hi)).trans (hDigits i hi).2⟩,hValue⟩

/-- Use the same little-endian vector ranks as the native writer. The
right column varies fastest, as in the nested native sweep. -/
def selectorLocatorNativeCandidates (m k : ℕ) : List ((Fin m → ZMod 2) × (Fin k → ZMod 2)) :=
  List.ofFn fun rank : Fin (2^m*2^k) =>
    let ij : Fin (2^m) × Fin (2^k) := finProdFinEquiv.symm rank
    (selectorLocatorCandidateVector ij.1,selectorLocatorCandidateVector ij.2)

theorem selectorLocatorNativeCandidates_get (m k : ℕ) (i : Fin (2^m)) (j : Fin (2^k)) :
    (selectorLocatorNativeCandidates m k)[(finProdFinEquiv (i,j)).val]'(by
      simpa [selectorLocatorNativeCandidates] using (finProdFinEquiv (i,j)).isLt) =
      (selectorLocatorCandidateVector i,selectorLocatorCandidateVector j) := by
  simp only [selectorLocatorNativeCandidates, List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]

theorem selectorLocatorNativeCandidates_complete (m k : ℕ)
    (candidate : (Fin m → ZMod 2) × (Fin k → ZMod 2)) :
    candidate ∈ selectorLocatorNativeCandidates m k := by
  obtain ⟨i,hi⟩ := (selectorLocatorCandidateVector_bijective m).surjective candidate.1
  obtain ⟨j,hj⟩ := (selectorLocatorCandidateVector_bijective k).surjective candidate.2
  have hc : candidate = (selectorLocatorCandidateVector i,selectorLocatorCandidateVector j) :=
    Prod.ext hi.symm hj.symm
  rw [hc, ← selectorLocatorNativeCandidates_get m k i j]
  exact List.getElem_mem _

open APSP.PriceCertificate Classical in
theorem selectorLocatorNativeCandidates_catalogDensity (m k : ℕ) :
    let matrices := chooseBinaryLocatorMatrices m k Finset.univ (selectorLocatorNativeCandidates m k)
    let good := Finset.univ.filter (fun q : WalshBandBlock m k => binaryLocatorGood matrices q)
    (81/1024 : ℝ)*((m+k).choose m : ℕ) ≤ good.card := by
  intro matrices good
  have h := chooseBinaryLocatorMatrices_goodCount m k Finset.univ
    (selectorLocatorNativeCandidates m k) (selectorLocatorNativeCandidates_complete m k)
  have hQ : (81/1024 : ℚ)*((m+k).choose m : ℕ) ≤ good.card := by
    simpa only [good,matrices,binaryLocatorGood_iff,Finset.card_univ,
      Fintype.card_finset_len,Fintype.card_fin] using h
  have hR : (((81/1024 : ℚ)*((m+k).choose m : ℕ) : ℚ) : ℝ) ≤
      (((good.card : ℕ) : ℚ) : ℝ) := Rat.cast_le.mpr hQ
  simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using hR

open APSP.PriceCertificate Classical in
/-- The lexicographic winner published by the native sweep agrees with
the exact first-maximizer convention of the certified greedy search. -/
theorem selectorLocatorNativeCandidates_bestColumn
    {m k : ℕ} (score : ((Fin m → ZMod 2) × (Fin k → ZMod 2)) → ℕ)
    (a : Fin (2^m)) (b : Fin (2^k))
    (hBest : ∀ i : Fin (2^m), ∀ j : Fin (2^k),
      score (selectorLocatorCandidateVector i,selectorLocatorCandidateVector j) ≤
        score (selectorLocatorCandidateVector a,selectorLocatorCandidateVector b) ∧
      (score (selectorLocatorCandidateVector i,selectorLocatorCandidateVector j) =
          score (selectorLocatorCandidateVector a,selectorLocatorCandidateVector b) →
        ¬ SelectorLocatorSeenRank a.val b.val i.val j.val)) :
    bestColumn (selectorLocatorNativeCandidates m k) (0,0) score =
      (selectorLocatorCandidateVector a,selectorLocatorCandidateVector b) := by
  let f (r : Fin (2^m*2^k)) :=
    let ij := finProdFinEquiv.symm r
    (selectorLocatorCandidateVector ij.1,selectorLocatorCandidateVector ij.2)
  let entries := (selectorLocatorNativeCandidates m k).map fun v => (v,score v)
  let winner := (selectorLocatorCandidateVector a,selectorLocatorCandidateVector b)
  have hInj : Function.Injective f := by
    intro i j hij
    apply finProdFinEquiv.symm.injective
    exact Prod.ext ((selectorLocatorCandidateVector_bijective m).injective (congrArg Prod.fst hij))
      ((selectorLocatorCandidateVector_bijective k).injective (congrArg Prod.snd hij))
  have hNoDup : entries.Nodup :=
    (List.nodup_ofFn_ofInjective hInj).map (fun _ _ h => congrArg Prod.fst h)
  letI : BEq (((Fin m → ZMod 2) × (Fin k → ZMod 2)) × ℕ) := instBEqOfDecidableEq
  have hIdx (i : Fin (2^m)) (j : Fin (2^k)) :
      entries.idxOf ((selectorLocatorCandidateVector i,selectorLocatorCandidateVector j),
        score (selectorLocatorCandidateVector i,selectorLocatorCandidateVector j)) =
          (finProdFinEquiv (i,j)).val := by
    let r := finProdFinEquiv (i,j)
    have hr : r.val < entries.length := by simpa [entries,selectorLocatorNativeCandidates] using r.isLt
    have hGet : entries[r.val] = ((selectorLocatorCandidateVector i,selectorLocatorCandidateVector j),
        score (selectorLocatorCandidateVector i,selectorLocatorCandidateVector j)) := by
      simp only [entries,List.getElem_map]
      rw [selectorLocatorNativeCandidates_get]
    rw [← hGet]
    exact hNoDup.idxOf_getElem r.val hr
  have hArg : entries.argmax Prod.snd = some (winner,score winner) := by
    apply List.argmax_eq_some_iff.mpr
    refine ⟨List.mem_map.mpr ⟨winner,selectorLocatorNativeCandidates_complete _ _ _,rfl⟩,?_,?_⟩
    · intro v hv
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
      obtain ⟨i,hi⟩ := (selectorLocatorCandidateVector_bijective m).surjective c.1
      obtain ⟨j,hj⟩ := (selectorLocatorCandidateVector_bijective k).surjective c.2
      rw [show c = (selectorLocatorCandidateVector i,selectorLocatorCandidateVector j) from Prod.ext hi.symm hj.symm]
      exact (hBest i j).1
    · intro v hv hScore
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hv
      obtain ⟨i,hi⟩ := (selectorLocatorCandidateVector_bijective m).surjective c.1
      obtain ⟨j,hj⟩ := (selectorLocatorCandidateVector_bijective k).surjective c.2
      have eq : c = (selectorLocatorCandidateVector i,selectorLocatorCandidateVector j) := Prod.ext hi.symm hj.symm
      rw [eq] at hScore ⊢
      dsimp only [winner] at hScore ⊢
      rw [hIdx,hIdx]
      have hLex := (hBest i j).2 (Nat.le_antisymm (hBest i j).1 hScore)
      have ha : a.val ≤ i.val := Nat.le_of_not_gt (fun h => hLex (Or.inl h))
      change b.val + 2^k*a.val ≤ j.val + 2^k*i.val
      rcases Nat.lt_or_eq_of_le ha with hlt | he
      · have hn := Nat.mul_le_mul_left (2^k) (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_succ] at hn
        have hb := b.isLt
        omega
      · have hb : b.val ≤ j.val := Nat.le_of_not_gt (fun h => hLex (Or.inr ⟨he.symm,h⟩))
        rw [he]
        exact Nat.add_le_add_right hb _
  unfold bestColumn
  change ((entries.argmax Prod.snd).map Prod.fst).getD (0,0) = winner
  rw [hArg]
  rfl

open APSP.PriceCertificate in
/-- Reconstruct the scorer's assigned lists from the committed prefix. -/
def selectorLocatorAssignedPrefix {I U V : Type*} :
    List (I → Bool × Bool) → List (U × V) → (I → List U × List V) →
      ℕ → (I → List U × List V)
  | selected :: mask, column :: columns, assigned, t+1 =>
    selectorLocatorAssignedPrefix mask columns (extendLocatorFamily selected column assigned) t
  | _, _, assigned, _ => assigned

open APSP.PriceCertificate in
theorem selectorLocatorGreedyColumn_eq_bestColumn
    {I U V S : Type*} [LinearOrder S]
    (candidates : List (U × V)) (fallback : U × V)
    (score : List (I → Bool × Bool) → (I → List U × List V) → S)
    (mask : List (I → Bool × Bool)) (assigned : I → List U × List V)
    (j : Fin mask.length) :
    let columns := (chooseLocatorColumns candidates fallback score mask assigned).1
    let prefixState := selectorLocatorAssignedPrefix mask columns assigned j.val
    columns[j.val]'(by rw [chooseLocatorColumns_length]; exact j.isLt) =
      bestColumn candidates fallback (fun v =>
        score (mask.drop (j.val+1)) (extendLocatorFamily mask[j.val] v prefixState)) := by
  induction mask generalizing assigned with
  | nil => exact j.elim0
  | cons selected mask ih =>
    rcases j with ⟨j,hj⟩
    cases j with
    | zero => rfl
    | succ t =>
      let v := bestColumn candidates fallback (fun v =>
        score mask (extendLocatorFamily selected v assigned))
      let next := extendLocatorFamily selected v assigned
      have ht : t < mask.length := by simpa using hj
      exact ih next ⟨t,ht⟩

open APSP.PriceCertificate in
theorem selectorLocatorNativeMatrixColumn_eq_bestColumn {m k : ℕ}
    (j : Fin (m+k)) :
    let candidates := selectorLocatorNativeCandidates m k
    let masks := binaryLocatorMasks (fun s : WalshBandBlock m k => s.val)
    let score := binaryLocatorFamilyNumerator m k Finset.univ
    let assigned : WalshBandBlock m k → List (Fin m → ZMod 2) × List (Fin k → ZMod 2) :=
      fun _ => ([],[])
    let columns := (chooseLocatorColumns candidates (0,0) score masks assigned).1
    let state := selectorLocatorAssignedPrefix masks columns assigned j.val
    let matrices := chooseBinaryLocatorMatrices m k Finset.univ candidates
    (matrices.1.col j,matrices.2.col j) =
      bestColumn candidates (0,0) (fun v => score (masks.drop (j.val+1))
        (extendLocatorFamily (masks[j.val]'(by simpa [masks,binaryLocatorMasks] using j.isLt)) v state)) := by
  intro candidates masks score assigned columns state matrices
  have hj : j.val < masks.length := by simpa [masks,binaryLocatorMasks] using j.isLt
  exact selectorLocatorGreedyColumn_eq_bestColumn candidates (0,0) score masks assigned ⟨j.val,hj⟩

open APSP.PriceCertificate in
theorem selectorLocatorAssignedPrefix_eq_replay {I U V : Type*}
    (masks : List (I → Bool × Bool)) (columns : List (U × V))
    (assigned : I → List U × List V) (rounds : ℕ) :
    selectorLocatorAssignedPrefix masks columns assigned rounds =
      replayLocatorColumns (masks.take rounds) (columns.take rounds) assigned := by
  induction rounds generalizing masks columns assigned with
  | zero => cases masks <;> cases columns <;> rfl
  | succ t ih =>
    cases masks with
    | nil => rfl
    | cons selected masks =>
      cases columns with
      | nil => rfl
      | cons v columns =>
        exact ih masks columns (extendLocatorFamily selected v assigned)

open APSP.PriceCertificate in
/-- The native gathers read the same newest-first column lists as the
certified score replay, including the trial column when rounds is j+1. -/
theorem selectorLocatorMatrixAssignedPrefix_eq_native
    {m k : ℕ} (A : Matrix (Fin m) (Fin (m+k)) (ZMod 2))
    (B : Matrix (Fin k) (Fin (m+k)) (ZMod 2))
    (rounds : ℕ) (hRounds : rounds ≤ m+k) (Q : WalshBandBlock m k) :
    let selected (j : ℕ) := if hj : j < m+k then decide ((⟨j,hj⟩ : Fin (m+k)) ∈ Q.val) else false
    let columns := List.ofFn (fun j => (A.col j,B.col j))
    let masks := binaryLocatorMasks (fun s : WalshBandBlock m k => s.val)
    let read (j : ℕ) := if hj : j < m+k then (A.col ⟨j,hj⟩,B.col ⟨j,hj⟩) else (0,0)
    selectorLocatorAssignedPrefix masks columns (fun _ => ([],[])) rounds Q =
      ((selectorLocatorAssignedSites selected true rounds).map (fun j => (read j).1),
       (selectorLocatorAssignedSites selected false rounds).map (fun j => (read j).2)) := by
  intro selected columns masks read
  rw [selectorLocatorAssignedPrefix_eq_replay]
  have hMasks : masks.take rounds =
      (List.range rounds).map (fun j (q : WalshBandBlock m k) =>
        if hj : j < m+k then (decide ((⟨j,hj⟩ : Fin (m+k)) ∈ q.val),
          decide ((⟨j,hj⟩ : Fin (m+k)) ∈ q.valᶜ)) else (false,false)) := by
    apply List.ext_getElem
    · simp [masks,binaryLocatorMasks,Nat.min_eq_left hRounds]
    · intro j hL hR
      have hj : j < rounds := by simpa using hR
      have h : j < m+k := hj.trans_le hRounds
      simp [masks,binaryLocatorMasks,h]
  have hColumns : columns.take rounds = (List.range rounds).map read := by
    apply List.ext_getElem
    · simp [columns,Nat.min_eq_left hRounds]
    · intro j hL hR
      have hj : j < rounds := by simpa using hR
      simp [columns,read,hj.trans_le hRounds]
  rw [hMasks,hColumns,replayLocatorColumns_indexed]
  simp only [List.append_nil]
  unfold selectorLocatorAssignedSites
  congr 2 <;> apply congrArg List.reverse <;> apply List.filter_congr <;> intro j hj
  all_goals have h : j < m+k := (List.mem_range.mp hj).trans_le hRounds
  all_goals simp [selected,h,Finset.mem_compl]

open APSP.PriceCertificate in
theorem selectorLocatorAssignedPrefix_extend {I U V : Type*}
    (masks : List (I → Bool × Bool)) (columns : List (U × V))
    (assigned : I → List U × List V) (v : U × V)
    (j : ℕ) (hm : j < masks.length) (hc : j ≤ columns.length) :
    selectorLocatorAssignedPrefix masks (columns.take j ++ [v]) assigned (j+1) =
      extendLocatorFamily masks[j] v (selectorLocatorAssignedPrefix masks columns assigned j) := by
  induction j generalizing masks columns assigned with
  | zero =>
    cases masks with
    | nil => simp at hm
    | cons f fs =>
      cases columns <;> cases fs <;> rfl
  | succ j ih =>
    cases masks with
    | nil => simp at hm
    | cons f fs =>
      cases columns with
      | nil => simp at hc
      | cons c cs =>
        exact ih fs cs (extendLocatorFamily f c assigned) (by simpa using hm) (by simpa using hc)

open APSP.PriceCertificate in
theorem selectorLocatorAssignedPrefix_counts {I U V : Type*}
    (masks : List (I → Bool × Bool)) (cols : List (U × V))
    (assigned : I → List U × List V) (rounds : ℕ) (q : I)
    (hm : rounds ≤ masks.length) (hc : rounds ≤ cols.length) :
    let state := selectorLocatorAssignedPrefix masks cols assigned rounds q
    state.1.length = (assigned q).1.length +
      ((masks.take rounds).map fun f => (f q).1).count true ∧
    state.2.length = (assigned q).2.length +
      ((masks.take rounds).map fun f => (f q).2).count true := by
  induction rounds generalizing masks cols assigned with
  | zero => cases masks <;> cases cols <;> simp [selectorLocatorAssignedPrefix]
  | succ t ih =>
    cases masks with
    | nil => simp at hm
    | cons f fs =>
      cases cols with
      | nil => simp at hc
      | cons c cs =>
        have h := ih fs cs (extendLocatorFamily f c assigned)
          (Nat.le_of_succ_le_succ hm) (Nat.le_of_succ_le_succ hc)
        simp only [selectorLocatorAssignedPrefix, List.take_succ_cons, List.map_cons]
        dsimp only at h
        cases ha : (f q).1 <;> cases hb : (f q).2 <;>
          simp [extendLocatorFamily,ha,hb] at h ⊢ <;> omega

open APSP.PriceCertificate in
theorem selectorLocatorAssignedPrefix_mass {m k : ℕ}
    (cols : List ((Fin m → ZMod 2) × (Fin k → ZMod 2)))
    (rounds : ℕ) (hm : rounds ≤ m+k) (hc : rounds ≤ cols.length)
    (Q : WalshBandBlock m k) :
    let masks := binaryLocatorMasks (fun q : WalshBandBlock m k => q.val)
    let state := selectorLocatorAssignedPrefix masks cols (fun _ => ([],[])) rounds Q
    state.1.length + ((masks.drop rounds).map fun f => (f Q).1).count true = m ∧
    state.2.length + ((masks.drop rounds).map fun f => (f Q).2).count true = k := by
  intro masks state
  have hLen : rounds ≤ masks.length := by simpa [masks,binaryLocatorMasks] using hm
  have hAssigned := selectorLocatorAssignedPrefix_counts masks cols (fun _ => ([],[])) rounds Q hLen hc
  change state.1.length = 0 + _ ∧ state.2.length = 0 + _ at hAssigned
  have hAll := binaryLocatorMasks_counts (fun q : WalshBandBlock m k => q.val) Q
  change ((masks.map fun f => (f Q).1).count true = Q.val.card) ∧
    ((masks.map fun f => (f Q).2).count true = Q.valᶜ.card) at hAll
  have hA : Q.val.card = m := Q.property
  have hB : Q.valᶜ.card = k := by simp [Finset.card_compl, Q.property]
  have hSplit (g : (WalshBandBlock m k → Bool × Bool) → Bool) :
      (masks.map g).count true = ((masks.take rounds).map g).count true +
        ((masks.drop rounds).map g).count true := by
    rw [← List.count_append, ← List.map_append, List.take_append_drop]
  have hL := hSplit (fun f => (f Q).1)
  have hR := hSplit (fun f => (f Q).2)
  omega

open APSP.PriceCertificate in
theorem selectorLocatorAssignedPrefix_remaining {m k : ℕ}
    (cols : List ((Fin m → ZMod 2) × (Fin k → ZMod 2)))
    (rounds : ℕ) (hm : rounds ≤ m+k) (hc : rounds ≤ cols.length)
    (Q : WalshBandBlock m k) :
    let masks := binaryLocatorMasks (fun q : WalshBandBlock m k => q.val)
    let state := selectorLocatorAssignedPrefix masks cols (fun _ => ([],[])) rounds Q
    m-state.1.length = ((masks.drop rounds).map fun f => (f Q).1).count true ∧
    k-state.2.length = ((masks.drop rounds).map fun f => (f Q).2).count true := by
  have h := selectorLocatorAssignedPrefix_mass cols rounds hm hc Q
  exact ⟨by omega,by omega⟩

open APSP.PriceCertificate in
/-- The native factor descriptor's shift is legal and agrees with the
certified numerator after extracting the factors' powers of two. -/
theorem selectorLocatorAssignedPrefix_scoreShift {m k : ℕ}
    (cols : List ((Fin m → ZMod 2) × (Fin k → ZMod 2)))
    (rounds : ℕ) (hm : rounds ≤ m+k) (hc : rounds ≤ cols.length)
    (Q : WalshBandBlock m k) :
    let masks := binaryLocatorMasks (fun q : WalshBandBlock m k => q.val)
    let state := selectorLocatorAssignedPrefix masks cols (fun _ => ([],[])) rounds Q
    let remaining := m+k-rounds
    let r := ((masks.drop rounds).map fun f => (f Q).1).count true
    let s := ((masks.drop rounds).map fun f => (f Q).2).count true
    let shift := selectorLocatorTriangle (m-state.1.length)+selectorLocatorTriangle (k-state.2.length)
    shift ≤ (m+k)*remaining ∧
      ((m+k)*remaining-(m*r+k*s)) +
        (∑ q ∈ Finset.range r, (m-r+q)) +
        (∑ q ∈ Finset.range s, (k-s+q)) =
      (m+k)*remaining-shift := by
  intro masks state remaining r s shift
  have h := selectorLocatorAssignedPrefix_remaining cols rounds hm hc Q
  change m-state.1.length = r ∧ k-state.2.length = s at h
  have hr : r ≤ m := h.1 ▸ Nat.sub_le _ _
  have hs : s ≤ k := h.2 ▸ Nat.sub_le _ _
  have hLen : (masks.drop rounds).length = remaining := by simp [masks,binaryLocatorMasks,remaining]
  have hr' : r ≤ remaining := by
    change ((masks.drop rounds).map fun f => (f Q).1).count true ≤ remaining
    rw [← hLen, ← List.length_map (f := fun f => (f Q).1)]
    exact List.count_le_length
  have hs' : s ≤ remaining := by
    change ((masks.drop rounds).map fun f => (f Q).2).count true ≤ remaining
    rw [← hLen, ← List.length_map (f := fun f => (f Q).2)]
    exact List.count_le_length
  have hTriangle (t d : ℕ) (ht : t ≤ d) : selectorLocatorTriangle t ≤ d*t := by
    calc
      _ ≤ ∑ _ ∈ Finset.range t, d := by
        apply Finset.sum_le_sum
        intro j hj
        have := Finset.mem_range.mp hj
        omega
      _ = _ := by simp [Nat.mul_comm]
  change selectorLocatorTriangle (m-state.1.length)+selectorLocatorTriangle (k-state.2.length) ≤ _ ∧ _
  have hShift : shift = selectorLocatorTriangle r + selectorLocatorTriangle s := by
    dsimp only [shift]
    rw [h.1,h.2]
  constructor
  · rw [h.1,h.2,Nat.add_mul]
    exact Nat.add_le_add ((hTriangle _ _ hr).trans (Nat.mul_le_mul_left _ hr'))
      ((hTriangle _ _ hs).trans (Nat.mul_le_mul_left _ hs'))
  · rw [hShift]
    exact selectorLocatorScoreShift_eq m k remaining r s hr hs hr' hs'

/-- Numerator stored at a factor-cache pointer for two remaining counts
and the joint independence bit. -/
def selectorLocatorFactorCacheValue (r s : ℕ) (live : Bool) : ℕ :=
  if live then (∏ q ∈ Finset.range r, (2^(r-q)-1)) * ∏ q ∈ Finset.range s, (2^(s-q)-1)
  else 0

/-- A row seeded with the left prefix product supplies the live cache entries. -/
theorem selectorLocatorFactorCacheValue_live (r s : ℕ) :
    selectorLocatorFactorCacheValue r s true =
      selectorLocatorOddFactorPrefix s * selectorLocatorOddFactorPrefix r := by
  rw [selectorLocatorOddFactorPrefix_eq s, selectorLocatorOddFactorPrefix_eq r]
  simp [selectorLocatorFactorCacheValue, Nat.mul_comm]

open APSP.PriceCertificate in
theorem selectorLocatorAssignedPrefix_factorScore {m k : ℕ}
    (cols : List ((Fin m → ZMod 2) × (Fin k → ZMod 2)))
    (rounds : ℕ) (hm : rounds ≤ m+k) (hc : rounds ≤ cols.length)
    (family : Finset (WalshBandBlock m k)) :
    let masks := binaryLocatorMasks (fun q : WalshBandBlock m k => q.val)
    let state := selectorLocatorAssignedPrefix masks cols (fun _ => ([],[])) rounds
    binaryLocatorFamilyNumerator m k family (masks.drop rounds) state =
      ∑ Q ∈ family,
        let r := m-(state Q).1.length
        let s := k-(state Q).2.length
        selectorLocatorFactorCacheValue r s (binaryIndependent (state Q).1 && binaryIndependent (state Q).2) *
          2^((m+k)*(m+k-rounds)-(selectorLocatorTriangle r+selectorLocatorTriangle s)) := by
  intro masks state
  have hmasks : masks.length = m+k := by simp [masks,binaryLocatorMasks]
  rw [selectorLocatorFamilyNumerator_factored m k family (masks.drop rounds) state
    (fun q _ => (selectorLocatorAssignedPrefix_mass cols rounds hm hc q).1)
    (fun q _ => (selectorLocatorAssignedPrefix_mass cols rounds hm hc q).2)]
  apply Finset.sum_congr rfl
  intro q _
  have h := selectorLocatorAssignedPrefix_mass cols rounds hm hc q
  have hCounts := selectorLocatorAssignedPrefix_remaining cols rounds hm hc q
  have hShift := (selectorLocatorAssignedPrefix_scoreShift cols rounds hm hc q).2
  dsimp only at h hCounts hShift ⊢
  change (state q).1.length + ((masks.drop rounds).map fun f => (f q).1).count true = m ∧
    (state q).2.length + ((masks.drop rounds).map fun f => (f q).2).count true = k at h
  dsimp only [selectorLocatorFactorCacheValue]
  rw [List.length_drop,hmasks]
  rw [show (state q).1.length =
      m-((masks.drop rounds).map fun f => (f q).1).count true by omega,
    show (state q).2.length =
      k-((masks.drop rounds).map fun f => (f q).2).count true by omega]
  -- Use the remaining-count equations to rewrite the cache arguments.
  have hLeft : m-(m-((masks.drop rounds).map fun f => (f q).1).count true) =
      ((masks.drop rounds).map fun f => (f q).1).count true := by omega
  have hRight : k-(k-((masks.drop rounds).map fun f => (f q).2).count true) =
      ((masks.drop rounds).map fun f => (f q).2).count true := by omega
  rw [hLeft,hRight,hShift]
  rw [← hCounts.1, ← hCounts.2]

theorem selectorLocatorFactorCacheValue_fits (r s : ℕ) (live : Bool) :
    selectorLocatorFactorCacheValue r s live < 2^(r*r+s*s+1) := by
  have hProduct (t : ℕ) : (∏ q ∈ Finset.range t, (2^(t-q)-1)) ≤ 2^(t*t) := by
    calc
      _ ≤ ∏ _ ∈ Finset.range t, 2^t := by
        exact Finset.prod_le_prod' (fun q _ =>
          (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le t q)))
      _ = _ := by rw [Finset.prod_const, Finset.card_range, pow_mul]
  cases live
  · simp [selectorLocatorFactorCacheValue,Nat.two_pow_pos]
  · calc
      _ ≤ 2^(r*r)*2^(s*s) := Nat.mul_le_mul (hProduct r) (hProduct s)
      _ = 2^(r*r+s*s) := (pow_add _ _ _).symm
      _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

theorem selectorLocatorFactorCacheRow_fits {r count len : ℕ}
    (hLen : r*r+count*count+1 ≤ len) :
    ∀ s ≤ count, selectorLocatorOddFactorPrefix s * selectorLocatorOddFactorPrefix r < 2^len := by
  intro s hs
  rw [← selectorLocatorFactorCacheValue_live]
  have hSq : s*s ≤ count*count := Nat.mul_le_mul hs hs
  exact (selectorLocatorFactorCacheValue_fits r s true).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))

/-- The factor uses at most the bits released by the triangle correction.
This is the per-contribution fit required by the shifted accumulation. -/
theorem selectorLocatorFactorCacheValue_shift_fits
    {r s budget len : ℕ} (live : Bool)
    (hBudget : selectorLocatorTriangle r+selectorLocatorTriangle s ≤ budget)
    (hLen : budget < len) :
    selectorLocatorFactorCacheValue r s live <
      2^(len-(budget-(selectorLocatorTriangle r+selectorLocatorTriangle s))) := by
  have hFactor (n : ℕ) : selectorLocatorOddFactorPrefix n ≤ 2^selectorLocatorTriangle n := by
    unfold selectorLocatorOddFactorPrefix selectorLocatorTriangle
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' (fun _ _ => Nat.sub_le _ _)
  cases live
  · simp [selectorLocatorFactorCacheValue]
  · rw [selectorLocatorFactorCacheValue_live]
    calc
      _ ≤ 2^selectorLocatorTriangle s * 2^selectorLocatorTriangle r :=
        Nat.mul_le_mul (hFactor s) (hFactor r)
      _ = 2^(selectorLocatorTriangle s+selectorLocatorTriangle r) := (pow_add ..).symm
      _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

theorem selectorLocatorFactorCache_shifted_digits
    {mem : ℕ → ℤ} {ptr r s budget len : ℕ} (live : Bool)
    (hValue : SelectorLocatorLoadedScore mem ptr len (selectorLocatorFactorCacheValue r s live))
    (hBudget : selectorLocatorTriangle r+selectorLocatorTriangle s ≤ budget)
    (hLen : budget < len) :
    let value := selectorLocatorFactorCacheValue r s live
    let short := len-(budget-(selectorLocatorTriangle r+selectorLocatorTriangle s))
    (∀ i < short, value / 2^i % 2 < 2 ∧ mem (ptr+i) = ((value / 2^i % 2 : ℕ) : ℤ)) ∧
      selectorLocatorScorePrefix 2 (fun i => value / 2^i % 2) short = value :=
  selectorLocatorLoadedScore_canonical_truncate hValue (Nat.sub_le _ _)
    (selectorLocatorFactorCacheValue_shift_fits live hBudget hLen)

open APSP.PriceCertificate in
/-- The actual short read supplies the exact shifted summand used by the
candidate family scorer. -/
theorem selectorLocatorFactorCache_shifted_contribution
    {mem : ℕ → ℤ} {ptr m k a b r s round len : ℕ} (liveA liveB : Bool)
    (hValue : SelectorLocatorLoadedScore mem ptr len (selectorLocatorFactorCacheValue r s (liveA && liveB)))
    (ha : a+r = m) (hb : b+s = k) (hr : r ≤ round) (hs : s ≤ round)
    (hBudget : selectorLocatorTriangle r+selectorLocatorTriangle s ≤ (m+k)*round)
    (hLen : (m+k)*round < len) :
    let value := selectorLocatorFactorCacheValue r s (liveA && liveB)
    let shift := (m+k)*round-(selectorLocatorTriangle r+selectorLocatorTriangle s)
    let digits := fun i : ℕ => value / 2^i % 2
    (∀ i < len-shift, digits i < 2 ∧ mem (ptr+i) = (digits i : ℤ)) ∧
      2^shift*selectorLocatorScorePrefix 2 digits (len-shift) =
        (independentScoreNumerator 2 m a r liveA *
          independentScoreNumerator 2 k b s liveB) <<< ((m+k)*round-(m*r+k*s)) := by
  intro value shift digits
  obtain ⟨hDigits,hShort⟩ := selectorLocatorFactorCache_shifted_digits
    (liveA && liveB) hValue hBudget hLen
  refine ⟨hDigits,?_⟩
  change selectorLocatorScorePrefix 2 digits (len-shift) = value at hShort
  rw [hShort,selectorLocatorScoreNumerator_factor m a r ha,
    selectorLocatorScoreNumerator_factor k b s hb,Nat.shiftLeft_eq]
  have hShift := selectorLocatorScoreShift_eq m k round r s (by omega) (by omega) hr hs
  rw [show m-r = a by omega,show k-s = b by omega] at hShift
  change _ = shift at hShift
  rw [← hShift]
  dsimp only [value,selectorLocatorFactorCacheValue]
  cases liveA <;> cases liveB <;> simp [pow_add] <;> ac_rfl

/-- One uniform limb width suffices for both the left seeds and the live grid. -/
theorem selectorLocatorFactorCache_width {left right len : ℕ}
    (hLen : left*left+right*right+1 ≤ len) :
    (∀ r ≤ left, selectorLocatorOddFactorPrefix r < 2^len) ∧
    (∀ r ≤ left, ∀ s ≤ right,
      selectorLocatorOddFactorPrefix s * selectorLocatorOddFactorPrefix r < 2^len) := by
  have hRows (r : ℕ) (hr : r ≤ left) :
      ∀ s ≤ right, selectorLocatorOddFactorPrefix s * selectorLocatorOddFactorPrefix r < 2^len :=
    selectorLocatorFactorCacheRow_fits (by
      have h := Nat.mul_le_mul hr hr
      omega)
  exact ⟨fun r hr => by
    simpa [selectorLocatorOddFactorPrefix] using hRows r hr 0 (Nat.zero_le right),
    hRows⟩

/-- The row-major grid and its directory implement the scorer's cache lookup. -/
theorem selectorLocatorFactorCache_lookup
    {μ : ℕ → ℤ} {directory grid zero len rows count r s : ℕ}
    (hr : r < rows) (hs : s ≤ count) (live : Bool)
    (hDirectory : ∀ i < rows*(count+1), μ (directory+2*i) = (zero : ℤ) ∧
      μ (directory+2*i+1) = ((grid+len*i : ℕ) : ℤ))
    (hZero : SelectorLocatorLoadedScore μ zero len 0)
    (hGrid : ∀ i < rows, ∀ j ≤ count,
      SelectorLocatorLoadedScore μ (grid+i*(len*(count+1))+len*j) len
        (selectorLocatorOddFactorPrefix j * selectorLocatorOddFactorPrefix i)) :
    ∃ ptr : ℕ, μ (directory+2*(r*(count+1)+s)+live.toNat) = (ptr : ℤ) ∧
      SelectorLocatorLoadedScore μ ptr len (selectorLocatorFactorCacheValue r s live) := by
  have hIndex : r*(count+1)+s < rows*(count+1) := by
    have h := Nat.mul_le_mul_right (count+1) (Nat.succ_le_of_lt hr)
    rw [Nat.succ_mul] at h
    omega
  obtain ⟨hInactive,hActive⟩ := hDirectory _ hIndex
  cases live
  · exact ⟨zero,by simpa using hInactive,by simpa [selectorLocatorFactorCacheValue] using hZero⟩
  · refine ⟨grid+len*(r*(count+1)+s), hActive, ?_⟩
    rw [selectorLocatorFactorCacheValue_live]
    have hAddr : grid+len*(r*(count+1)+s) = grid+r*(len*(count+1))+len*s := by ring
    rw [hAddr]
    exact hGrid r hr s hs

/-- Initialize the tables shared by all conditional-expectation queries.
ABI: prefixes, grid, directory, zero, triangles, scratch, limb width,
largest left count, largest right count, largest triangle index. -/
def selectorLocatorFactorCacheInitBody
    (pPrefixes pGrid pDirectory pFill pTriangles : ℕ) : Stmt :=
  .call pPrefixes [v 0,v 6,v 5,v 7] 10 ;;
  .call pGrid [v 1,v 6,v 5,v 8,v 7 +' k 1,v 6 *' (v 8 +' k 1),v 0] 10 ;;
  .call pDirectory [v 2,v 1,v 3,v 6,(v 7 +' k 1) *' (v 8 +' k 1)] 10 ;;
  .call pFill [v 3,v 6,k 0] 10 ;;
  .call pTriangles [v 4,v 9] 0

theorem selectorLocatorLoadedScore_of_agree
    {mem out : ℕ → ℤ} {base len value : ℕ}
    (h : SelectorLocatorLoadedScore mem base len value)
    (hAgree : ∀ i < len, out (base+i) = mem (base+i)) :
    SelectorLocatorLoadedScore out base len value := by
  obtain ⟨digits,hDigits,hValue⟩ := h
  exact ⟨digits,fun i hi => ⟨(hDigits i hi).1,(hAgree i hi).trans (hDigits i hi).2⟩,hValue⟩

/-- The postcondition needed by the scorer after cache initialization. -/
def SelectorLocatorFactorCacheLoaded (mem : ℕ → ℤ)
    (grid directory zeroBase triangles len left right triangleCount : ℕ) : Prop :=
  (∀ r ≤ left, ∀ s ≤ right, ∀ live : Bool,
    let selected := if live then grid+len*(r*(right+1)+s) else zeroBase
    mem (directory+2*(r*(right+1)+s)+live.toNat) = (selected : ℤ) ∧
      SelectorLocatorLoadedScore mem selected len (selectorLocatorFactorCacheValue r s live)) ∧
  (∀ i ≤ triangleCount, mem (triangles+i) = (selectorLocatorTriangle i : ℤ))

theorem selectorLocatorFactorCacheLoaded_of_tables
    {mem : ℕ → ℤ} {grid directory zeroBase triangles len left right triangleCount : ℕ}
    (hGrid : ∀ r < left+1, ∀ s ≤ right,
      SelectorLocatorLoadedScore mem (grid+r*(len*(right+1))+len*s) len
        (selectorLocatorOddFactorPrefix s * selectorLocatorOddFactorPrefix r))
    (hDirectory : ∀ i < (left+1)*(right+1),
      mem (directory+2*i) = (zeroBase : ℤ) ∧
        mem (directory+2*i+1) = ((grid+len*i : ℕ) : ℤ))
    (hZero : SelectorLocatorLoadedScore mem zeroBase len 0)
    (hTriangles : ∀ i ≤ triangleCount, mem (triangles+i) = (selectorLocatorTriangle i : ℤ)) :
    SelectorLocatorFactorCacheLoaded mem grid directory zeroBase triangles len left right
      triangleCount := by
  refine ⟨?_,hTriangles⟩
  intro r hr s hs live
  have hIndex : r*(right+1)+s < (left+1)*(right+1) := by
    have h := Nat.mul_le_mul_right (right+1) (show r+1 ≤ left+1 by omega)
    rw [Nat.succ_mul] at h
    omega
  obtain ⟨hInactive,hActive⟩ := hDirectory _ hIndex
  cases live
  · exact ⟨hInactive,hZero⟩
  · refine ⟨hActive,?_⟩
    change SelectorLocatorLoadedScore mem (grid+len*(r*(right+1)+s)) len
      (selectorLocatorFactorCacheValue r s true)
    rw [selectorLocatorFactorCacheValue_live,
      show grid+len*(r*(right+1)+s) = grid+r*(len*(right+1))+len*s by ring]
    exact hGrid r (Nat.lt_succ_of_le hr) s hs

/-- Cache reads and their targets lie below the scorer's matrix workspace. -/
theorem selectorLocatorFactorCacheLoaded_lookup
    {mem : ℕ → ℤ} {grid directory zeroBase triangles len left right top workspace r s : ℕ}
    (h : SelectorLocatorFactorCacheLoaded mem grid directory zeroBase triangles len left right top)
    (hr : r ≤ left) (hs : s ≤ right) (live : Bool)
    (hGrid : grid+len*((left+1)*(right+1)) ≤ workspace)
    (hZero : zeroBase+len ≤ workspace)
    (hDirectory : directory+2*((left+1)*(right+1)) ≤ workspace)
    (hTriangle : triangles+top+1 ≤ workspace) (hTop : max left right ≤ top) :
    ∃ ptr : ℕ, ptr+len ≤ workspace ∧
      directory+2*(r*(right+1)+s)+live.toNat < workspace ∧
      triangles+r < workspace ∧ triangles+s < workspace ∧
      mem (directory+2*(r*(right+1)+s)+live.toNat) = (ptr : ℤ) ∧
      mem (triangles+r) = (selectorLocatorTriangle r : ℤ) ∧
      mem (triangles+s) = (selectorLocatorTriangle s : ℤ) ∧
      SelectorLocatorLoadedScore mem ptr len (selectorLocatorFactorCacheValue r s live) := by
  let index := r*(right+1)+s
  let ptr := if live then grid+len*index else zeroBase
  have hIndex : index < (left+1)*(right+1) := by
    have hRow := Nat.mul_le_mul_right (right+1) (show r+1 ≤ left+1 by omega)
    rw [Nat.succ_mul] at hRow
    dsimp [index]
    omega
  have hLive : live.toNat ≤ 1 := by cases live <;> decide
  have hR : r ≤ top := hr.trans ((Nat.le_max_left _ _).trans hTop)
  have hS : s ≤ top := hs.trans ((Nat.le_max_right _ _).trans hTop)
  obtain ⟨hPtr,hVal⟩ := h.1 r hr s hs live
  refine ⟨ptr,?_,by change directory+2*index+live.toNat < workspace; omega,
    by omega,by omega,hPtr,h.2 r hR,h.2 s hS,hVal⟩
  cases live
  · exact hZero
  · have hEnd := Nat.mul_le_mul_left len (Nat.succ_le_of_lt hIndex)
    rw [Nat.mul_succ] at hEnd
    change grid+len*index+len ≤ workspace
    omega

/-- Cache invariants survive any scoring step that preserves the memory
below the work areas. -/
theorem selectorLocatorFactorCacheLoaded_of_agree_below
    {mem out : ℕ → ℤ} {grid directory zeroBase triangles len left right top bound : ℕ}
    (h : SelectorLocatorFactorCacheLoaded mem grid directory zeroBase triangles len left right top)
    (hGrid : grid+len*((left+1)*(right+1)) ≤ bound)
    (hZero : zeroBase+len ≤ bound)
    (hDirectory : directory+2*((left+1)*(right+1)) ≤ bound)
    (hTriangle : triangles+top+1 ≤ bound) (hTop : max left right ≤ top)
    (hAgree : ∀ z < bound, out z = mem z) :
    SelectorLocatorFactorCacheLoaded out grid directory zeroBase triangles len left right top := by
  refine ⟨?_,fun i hi => (hAgree _ (by omega)).trans (h.2 i hi)⟩
  intro r hr s hs live
  obtain ⟨ptr,hPtr,hAddr,_,_,hRead,_,_,hValue⟩ := selectorLocatorFactorCacheLoaded_lookup
    h hr hs live hGrid hZero hDirectory hTriangle hTop
  let selected := if live then grid+len*(r*(right+1)+s) else zeroBase
  have hEq : ptr = selected := by
    have hCast : (ptr : ℤ) = (selected : ℤ) := hRead.symm.trans (h.1 r hr s hs live).1
    exact_mod_cast hCast
  subst ptr
  exact ⟨(hAgree _ hAddr).trans hRead,
    selectorLocatorLoadedScore_of_agree hValue (fun i hi => hAgree _ (by omega))⟩

theorem selectorLocatorFactorCacheLoaded_of_agree_interval
    {mem out : ℕ → ℤ} {grid directory zeroBase triangles len left right top start bound : ℕ}
    (h : SelectorLocatorFactorCacheLoaded mem grid directory zeroBase triangles len left right top)
    (hGrid : grid+len*((left+1)*(right+1)) ≤ bound)
    (hZero : zeroBase+len ≤ bound)
    (hDirectory : directory+2*((left+1)*(right+1)) ≤ bound)
    (hTriangle : triangles+top+1 ≤ bound) (hTop : max left right ≤ top)
    (hStartGrid : start ≤ grid) (hStartZero : start ≤ zeroBase)
    (hStartDir : start ≤ directory) (hStartTri : start ≤ triangles)
    (hAgree : ∀ z, start ≤ z → z < bound → out z = mem z) :
    SelectorLocatorFactorCacheLoaded out grid directory zeroBase triangles len left right top := by
  refine ⟨?_,fun i hi => (hAgree _ (by omega) (by omega)).trans (h.2 i hi)⟩
  intro r hr s hs live
  obtain ⟨ptr,hPtr,hAddr,_,_,hRead,_,_,hValue⟩ := selectorLocatorFactorCacheLoaded_lookup
    h hr hs live hGrid hZero hDirectory hTriangle hTop
  let selected := if live then grid+len*(r*(right+1)+s) else zeroBase
  have hEq : ptr = selected := by
    have hCast : (ptr : ℤ) = (selected : ℤ) := hRead.symm.trans (h.1 r hr s hs live).1
    exact_mod_cast hCast
  subst ptr
  have hStart : start ≤ selected := by
    dsimp only [selected]
    split <;> omega
  exact ⟨(hAgree _ (by omega) hAddr).trans hRead,
    selectorLocatorLoadedScore_of_agree hValue (fun i hi => hAgree _ (by omega) (by omega))⟩

open APSP.PriceCertificate in
/-- Instantiate the contribution routine's cache premise from initialized tables. -/
theorem selectorLocatorFactorCacheLoaded_contribution
    {mem : ℕ → ℤ} {grid directory zeroBase triangles len m k top workspace budget : ℕ}
    (colsA : List (Fin m → ZMod 2)) (colsB : List (Fin k → ZMod 2))
    (h : SelectorLocatorFactorCacheLoaded mem grid directory zeroBase triangles len m k top)
    (hGrid : grid+len*((m+1)*(k+1)) ≤ workspace)
    (hZero : zeroBase+len ≤ workspace)
    (hDirectory : directory+2*((m+1)*(k+1)) ≤ workspace)
    (hTriangle : triangles+top+1 ≤ workspace) (hTop : max m k ≤ top)
    (hBudget : selectorLocatorTriangle (m-colsA.length)+
      selectorLocatorTriangle (k-colsB.length) ≤ budget) :
    ∃ ptr : ℕ, ptr+len ≤ workspace ∧
      (let r := m-colsA.length
       let s := k-colsB.length
       let live := (binaryIndependent colsA && binaryIndependent colsB).toNat
       let addr := directory+2*(r*(k+1)+s)+live
       addr < workspace ∧ triangles+r < workspace ∧ triangles+s < workspace ∧
         mem addr = (ptr : ℤ) ∧
         mem (triangles+r) = (selectorLocatorTriangle r : ℤ) ∧
         mem (triangles+s) = (selectorLocatorTriangle s : ℤ) ∧
         selectorLocatorTriangle r+selectorLocatorTriangle s ≤ budget) ∧
      SelectorLocatorLoadedScore mem ptr len
        (selectorLocatorFactorCacheValue (m-colsA.length) (k-colsB.length)
          (binaryIndependent colsA && binaryIndependent colsB)) := by
  obtain ⟨ptr,hPtr,hAddr,hR,hS,hRead,hReadR,hReadS,hValue⟩ :=
    selectorLocatorFactorCacheLoaded_lookup h (Nat.sub_le m colsA.length)
      (Nat.sub_le k colsB.length) (binaryIndependent colsA && binaryIndependent colsB)
      hGrid hZero hDirectory hTriangle hTop
  exact ⟨ptr,hPtr,⟨hAddr,hR,hS,hRead,hReadR,hReadS,hBudget⟩,hValue⟩

def selectorLocatorFactorCacheInitTime (len left right top : ℕ) : ℕ :=
  let prefixFuel := fillTime len+left*(left*75+selectorLocatorScoreAccumulateTime len left+150)+80
  let rowFuel := copyTime len+right*(right*75+selectorLocatorScoreAccumulateTime len right+150)+70
  let pairs := (left+1)*(right+1)
  prefixFuel+((left+1)*(rowFuel+90)+25)+(pairs*100+25)+fillTime len+(65*top+40)+240

/-- The initialization cost is polynomial in the limb and matrix dimensions. -/
theorem selectorLocatorFactorCacheInitTime_le {len left right top n : ℕ}
    (hlen : len ≤ n) (hl : left+1 ≤ n) (hr : right+1 ≤ n) (ht : top ≤ n) :
    selectorLocatorFactorCacheInitTime len left right top ≤ 2000*n^4 := by
  have hn : 1 ≤ n := by omega
  have hleft : left ≤ n := by omega
  have hright : right ≤ n := by omega
  have hsq : n ≤ n^2 := by simpa [pow_two] using Nat.mul_le_mul_left n hn
  have hcub : n^2 ≤ n^3 := by
    rw [show n^3 = n^2*n from pow_succ n 2]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (n^2) hn
  have hquart : n^3 ≤ n^4 := by
    rw [show n^4 = n^3*n from pow_succ n 3]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (n^3) hn
  unfold selectorLocatorFactorCacheInitTime
  dsimp only
  calc
    _ ≤ (fillTime n+n*(n*75+selectorLocatorScoreAccumulateTime n n+150)+80) +
        (n*((copyTime n+n*(n*75+selectorLocatorScoreAccumulateTime n n+150)+70)+90)+25) +
        (n*n*100+25)+fillTime n+(65*n+40)+240 := by
          unfold fillTime copyTime selectorLocatorScoreAccumulateTime
            selectorLocatorShiftedScoreAddTime selectorLocatorScoreAddTime
          simp only [Nat.sub_zero]
          gcongr <;> (simp only [fillTime]; omega)
    _ ≤ _ := by
      simp only [fillTime,copyTime,selectorLocatorScoreAccumulateTime,
        selectorLocatorShiftedScoreAddTime,selectorLocatorScoreAddTime,Nat.sub_zero]
      nlinarith only [hn,hsq,hcub,hquart]

set_option maxHeartbeats 2200000 in
theorem selectorLocatorFactorCacheInit_meets
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    {d entry pPrefixes pGrid pDirectory pFill pTriangles pCopyRow pCopy pRow pMultiply
      pAcc pShift pAdd prefixes grid directory zeroBase triangles scratch len left right top : ℕ}
    (he : P[entry]? = some (selectorLocatorFactorCacheInitBody pPrefixes pGrid pDirectory pFill pTriangles))
    (hPrefixes : P[pPrefixes]? = some (selectorLocatorOddFactorTableBody pFill pRow))
    (hGridCode : P[pGrid]? = some (selectorLocatorOddFactorGridBody pCopyRow))
    (hDirectory : P[pDirectory]? = some selectorLocatorFactorDirectoryBody)
    (hFill : P[pFill]? = some fillBody)
    (hTriangles : P[pTriangles]? = some selectorLocatorTriangleTableBody)
    (hCopyRow : P[pCopyRow]? = some (selectorLocatorOddFactorCopyRowBody pCopy pRow))
    (hCopy : P[pCopy]? = some copyBody)
    (hRow : P[pRow]? = some (selectorLocatorOddFactorRowBody pMultiply))
    (hMultiply : P[pMultiply]? = some (selectorLocatorMersenneMultiplyBody pAcc))
    (hAcc : P[pAcc]? = some (selectorLocatorScoreAccumulateBody pFill pShift))
    (hShift : P[pShift]? = some (selectorLocatorShiftedScoreAddBody pAdd))
    (hAdd : P[pAdd]? = some selectorLocatorScoreAddBody)
    (hDepth : d+6 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 3 ≤ lim.word)
    (hLen : 0 < len) (hLeft : left ≤ len) (hRight : right ≤ len)
    (hWidth : left*left+right*right+1 ≤ len)
    (hPrefixesEnd : prefixes+len*(left+1) ≤ grid)
    (hGridEnd : grid+len*((left+1)*(right+1)) ≤ directory)
    (hDirectoryEnd : directory+2*((left+1)*(right+1)) ≤ zeroBase)
    (hZeroEnd : zeroBase+len ≤ triangles)
    (hTriangleEnd : triangles+top+1 ≤ scratch)
    (hScratchEnd : scratch+2*max left right ≤ lim.space)
    (hTop : max left right ≤ top) (hTriangleWord : (selectorLocatorTriangle top : ℤ) ≤ lim.word) :
    Meets lim P entry d [prefixes,grid,directory,zeroBase,triangles,scratch,len,left,right,top] μ
      (selectorLocatorFactorCacheInitTime len left right top)
      (fun ret out => ret = 0 ∧
        SelectorLocatorFactorCacheLoaded out grid directory zeroBase triangles len left right top ∧
        SameOutside μ out prefixes (scratch+2*max left right-prefixes)) := by
  let prefixFuel := fillTime len+left*(left*75+selectorLocatorScoreAccumulateTime len left+150)+80
  let rowFuel := copyTime len+right*(right*75+selectorLocatorScoreAccumulateTime len right+150)+70
  let pairs := (left+1)*(right+1)
  change Meets lim P entry d [prefixes,grid,directory,zeroBase,triangles,scratch,len,left,right,top] μ
    (prefixFuel+((left+1)*(rowFuel+90)+25)+(pairs*100+25)+fillTime len+(65*top+40)+240) _
  change grid+len*pairs ≤ directory at hGridEnd
  change directory+2*pairs ≤ zeroBase at hDirectoryEnd
  have hLeftScratch := Nat.mul_le_mul_left 2 (Nat.le_max_left left right)
  have hRightScratch := Nat.mul_le_mul_left 2 (Nat.le_max_right left right)
  have hGridShape : (left+1)*(len*(right+1)) = len*pairs := by dsimp [pairs]; ring
  have hGridRoom : grid+(left+1)*(len*(right+1)) ≤ scratch := by rw [hGridShape]; omega
  obtain ⟨hPrefixFit,hGridFit⟩ := selectorLocatorFactorCache_width hWidth
  have hRunPrefix := selectorLocatorOddFactorTable_meets (d := d+1) (μ := μ)
    (table := prefixes) (desc := scratch) (len := len) (count := left)
    hPrefixes hFill hRow hMultiply hAcc hShift hAdd (by omega) hSpace hSmall
    (by omega) (by omega) (Or.inl (by omega)) hLen hLeft hPrefixFit
  change Meets lim P pPrefixes (d+1) [prefixes,len,scratch,left] μ prefixFuel _ at hRunPrefix
  apply Meets.of_body he
  unfold selectorLocatorFactorCacheInitBody
  light_call hRunPrefix with retA a hA
  obtain ⟨_,hSeeds,hFrameA⟩ := hA
  have hRunGrid := selectorLocatorOddFactorGrid_meets (d := d+1) (μ := a)
    hGridCode hCopyRow hCopy hRow hFill hMultiply hAcc hShift hAdd (by omega) hSpace hSmall
    hLen hRight (Nat.succ_pos left) (by simpa only [Nat.mul_comm] using hPrefixesEnd)
    hGridRoom (by omega)
    (fun r hr => by simpa only [Nat.mul_comm] using hSeeds r (Nat.lt_succ_iff.mp hr))
    (fun r hr => hGridFit r (Nat.lt_succ_iff.mp hr))
  change Meets lim P pGrid (d+1) [grid,len,scratch,right,left+1,len*(right+1),prefixes] a
    ((left+1)*(rowFuel+90)+25) _ at hRunGrid
  have hPairSize : (pairs : ℤ) ≤ lim.word := by omega
  have hStrideSize : ((len*(right+1) : ℕ) : ℤ) ≤ lim.word := by
    have h := Nat.mul_le_mul_right (len*(right+1)) (show 1 ≤ left+1 by omega)
    rw [Nat.one_mul] at h
    omega
  have hStrideCast : (len : ℤ)*((right : ℤ)+1) = ((len*(right+1) : ℕ) : ℤ) := by push_cast; rfl
  have hStrideNonneg : 0 ≤ (len : ℤ)*((right : ℤ)+1) := by positivity
  light_call hRunGrid using Nat.cast_add,Nat.cast_mul with retB b hB
  obtain ⟨_,hGrid,hFrameB⟩ := hB
  have hRunDirectory := selectorLocatorFactorDirectory_meets (d := d+1) (μ := b)
    (pairs := pairs) (directory := directory) (grid := grid) (zero := zeroBase) (len := len) hDirectory hSpace (by omega) (by omega) (by omega) (by omega)
  have hPairCast : ((left : ℤ)+1)*((right : ℤ)+1) = (pairs : ℤ) := by
    dsimp [pairs]
  have hPairNonneg : 0 ≤ ((left : ℤ)+1)*((right : ℤ)+1) := by positivity
  light_call hRunDirectory using pairs,Nat.cast_add,Nat.cast_mul with retC c hC
  obtain ⟨_,hPointers,hFrameC⟩ := hC
  have hRunZero := fill_meets (d := d+1) (μ := c) (dst := zeroBase) (n := len)
    (x := 0) hFill hSpace (by omega)
  light_call hRunZero with retD e hD
  obtain ⟨hZero,hFrameD⟩ := hD
  have hRunTriangles := selectorLocatorTriangleTable_meets (d := d+1) (μ := e)
    (dst := triangles) (count := top) hTriangles (by omega) hSpace hTriangleWord
  refine Ends.callTo hRunTriangles ?_ (by light_side) (by omega) (by light_time)
  rintro ret out ⟨hRet,hTriangleValues,hFrameE⟩
  refine ⟨hRet,selectorLocatorFactorCacheLoaded_of_tables ?_ ?_ ?_ hTriangleValues,?_⟩
  · intro r hr s hs
    apply selectorLocatorLoadedScore_of_agree (hGrid r hr s hs)
    intro i hi
    have hRow := Nat.mul_le_mul_right (len*(right+1)) (Nat.succ_le_of_lt hr)
    rw [Nat.succ_mul,hGridShape] at hRow
    have hCol := Nat.mul_le_mul_left len (show s+1 ≤ right+1 by omega)
    rw [Nat.mul_succ len s] at hCol
    have hx : grid+r*(len*(right+1))+len*s+i < directory := by omega
    exact (hFrameE _ (Or.inl (by omega))).trans
      ((hFrameD _ (Or.inl (by omega))).trans (hFrameC _ (Or.inl hx)))
  · intro i hi
    change i < pairs at hi
    obtain ⟨h0,h1⟩ := hPointers i hi
    exact ⟨(hFrameE _ (Or.inl (by omega))).trans ((hFrameD _ (Or.inl (by omega))).trans h0),
      (hFrameE _ (Or.inl (by omega))).trans ((hFrameD _ (Or.inl (by omega))).trans h1)⟩
  · apply selectorLocatorLoadedScore_of_agree (selectorLocatorLoadedScore_zero_of_fill hZero)
    intro i hi
    exact hFrameE _ (Or.inl (by omega))
  · intro x hx
    unfold Outside at hx
    exact (hFrameE x (by unfold Outside; omega)).trans
      ((hFrameD x (by unfold Outside; omega)).trans
      ((hFrameC x (by unfold Outside; omega)).trans
      ((hFrameB x ⟨by change Outside grid ((left+1)*(len*(right+1))) x; unfold Outside; omega,
        by unfold Outside; omega⟩).trans
        (hFrameA x ⟨by unfold Outside; omega,by unfold Outside; omega⟩))))


/-- Space for a contiguous seed table, live grid, pointer directory, shared
zero, triangle table, and descriptor scratch. -/
def selectorLocatorFactorCacheWords (len left right : ℕ) : ℕ :=
  len*(left+1)+len*((left+1)*(right+1))+2*((left+1)*(right+1))+len+
    (max left right+1)+2*max left right

theorem selectorLocatorFactorCacheWords_le {len left right n : ℕ}
    (hlen : len ≤ n) (hl : left+1 ≤ n) (hr : right+1 ≤ n) :
    selectorLocatorFactorCacheWords len left right ≤ 10*n^3 := by
  have hn : 1 ≤ n := by omega
  have hmax : max left right ≤ n := max_le (by omega) (by omega)
  have hmax' : max left right+1 ≤ n := by omega
  have hsq : n ≤ n^2 := by simpa [pow_two] using Nat.mul_le_mul_left n hn
  have hcub : n^2 ≤ n^3 := by
    rw [show n^3 = n^2*n from pow_succ n 2]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (n^2) hn
  unfold selectorLocatorFactorCacheWords
  calc
    _ ≤ n*n+n*(n*n)+2*(n*n)+n+n+2*n := by gcongr
    _ ≤ _ := by nlinarith only [hsq,hcub]

/-- The packed layout consumes exactly the reserved memory and fits the RAM word
limit whenever the allocation fits. -/
theorem selectorLocatorFactorCachePacked_layout {lim : Limits} {base left right : ℕ}
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRoom : base+selectorLocatorFactorCacheWords ((left+right)^2+(left+right)+1) left right ≤ lim.space) :
    let len := (left+right)^2+(left+right)+1
    let top := max left right
    let grid := base+len*(left+1)
    let directory := grid+len*((left+1)*(right+1))
    let zeroBase := directory+2*((left+1)*(right+1))
    let triangles := zeroBase+len
    let scratch := triangles+top+1
    0 < len ∧ left ≤ len ∧ right ≤ len ∧
      scratch+2*top ≤ lim.space ∧ (selectorLocatorTriangle top : ℤ) ≤ lim.word := by
  intro len top grid directory zeroBase triangles scratch
  have hEnd : scratch+2*top = base+selectorLocatorFactorCacheWords len left right := by
    dsimp [scratch,triangles,zeroBase,directory,grid,top,selectorLocatorFactorCacheWords]
    ac_rfl
  have hScratch := hEnd.le.trans hRoom
  have hL : left ≤ left*left := by
    cases left with
    | zero => simp
    | succ l => simpa using Nat.mul_le_mul_left (l+1) (show 1 ≤ l+1 by omega)
  have hR : right ≤ right*right := by
    cases right with
    | zero => simp
    | succ r => simpa using Nat.mul_le_mul_left (r+1) (show 1 ≤ r+1 by omega)
  have hTri : selectorLocatorTriangle top ≤ top*top := by
    unfold selectorLocatorTriangle
    calc
      _ ≤ ∑ _ ∈ Finset.range top, top :=
        Finset.sum_le_sum (fun i hi => Nat.succ_le_of_lt (Finset.mem_range.mp hi))
      _ = _ := by simp
  have hSq : top*top ≤ left*left+right*right := by
    dsimp [top]
    rcases le_total left right with h | h
    · rw [max_eq_right h]
      omega
    · rw [max_eq_left h]
      omega
  have hLenRoom : len ≤ lim.space := by
    dsimp [scratch,triangles] at hScratch
    omega
  have hWidth : left*left+right*right+1 ≤ len := by dsimp [len]; nlinarith
  refine ⟨by omega,by omega,by omega,hScratch,?_⟩
  exact (Nat.cast_le.mpr (hTri.trans (hSq.trans (by omega)))).trans
    ((Nat.cast_le.mpr hLenRoom).trans hSpace)

/-- The concrete packed allocation initializes all cache reads using only a total
space bound for the caller's reserved interval. -/
theorem selectorLocatorFactorCachePacked_meets
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    {d entry pPrefixes pGrid pDirectory pFill pTriangles pCopyRow pCopy pRow pMultiply
      pAcc pShift pAdd base left right : ℕ}
    (he : P[entry]? = some (selectorLocatorFactorCacheInitBody pPrefixes pGrid pDirectory pFill pTriangles))
    (hPrefixes : P[pPrefixes]? = some (selectorLocatorOddFactorTableBody pFill pRow))
    (hGridCode : P[pGrid]? = some (selectorLocatorOddFactorGridBody pCopyRow))
    (hDirectory : P[pDirectory]? = some selectorLocatorFactorDirectoryBody)
    (hFill : P[pFill]? = some fillBody)
    (hTriangles : P[pTriangles]? = some selectorLocatorTriangleTableBody)
    (hCopyRow : P[pCopyRow]? = some (selectorLocatorOddFactorCopyRowBody pCopy pRow))
    (hCopy : P[pCopy]? = some copyBody)
    (hRow : P[pRow]? = some (selectorLocatorOddFactorRowBody pMultiply))
    (hMultiply : P[pMultiply]? = some (selectorLocatorMersenneMultiplyBody pAcc))
    (hAcc : P[pAcc]? = some (selectorLocatorScoreAccumulateBody pFill pShift))
    (hShift : P[pShift]? = some (selectorLocatorShiftedScoreAddBody pAdd))
    (hAdd : P[pAdd]? = some selectorLocatorScoreAddBody)
    (hDepth : d+6 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 3 ≤ lim.word)
    (hRoom : base+selectorLocatorFactorCacheWords ((left+right)^2+(left+right)+1) left right ≤ lim.space) :
    let len := (left+right)^2+(left+right)+1
    let top := max left right
    let grid := base+len*(left+1)
    let directory := grid+len*((left+1)*(right+1))
    let zeroBase := directory+2*((left+1)*(right+1))
    let triangles := zeroBase+len
    let scratch := triangles+top+1
    Meets lim P entry d [base,grid,directory,zeroBase,triangles,scratch,len,left,right,top] μ
      (selectorLocatorFactorCacheInitTime len left right top)
      (fun ret out => ret = 0 ∧
        SelectorLocatorFactorCacheLoaded out grid directory zeroBase triangles len left right top ∧
        SameOutside μ out base (selectorLocatorFactorCacheWords len left right)) := by
  intro len top grid directory zeroBase triangles scratch
  obtain ⟨hLen,hLeft,hRight,hScratch,hTriangle⟩ :=
    selectorLocatorFactorCachePacked_layout hSpace hRoom
  have hEnd : scratch+2*top-base = selectorLocatorFactorCacheWords len left right := by
    have hAdd : scratch+2*top = base+selectorLocatorFactorCacheWords len left right := by
      dsimp [scratch,triangles,zeroBase,directory,grid,top,selectorLocatorFactorCacheWords]
      ac_rfl
    omega
  have hWidth : left*left+right*right+1 ≤ len := by dsimp [len]; nlinarith
  have hRun := selectorLocatorFactorCacheInit_meets (μ := μ)
    (prefixes := base) (grid := grid) (directory := directory) (zeroBase := zeroBase)
    (triangles := triangles) (scratch := scratch) (len := len) (left := left) (right := right) (top := top)
    he hPrefixes hGridCode hDirectory hFill hTriangles hCopyRow hCopy hRow hMultiply
    hAcc hShift hAdd hDepth hSpace hSmall hLen hLeft hRight hWidth le_rfl le_rfl le_rfl
    le_rfl le_rfl hScratch le_rfl hTriangle
  change scratch+2*max left right-base = selectorLocatorFactorCacheWords len left right at hEnd
  simpa only [hEnd] using hRun

/-- Scoring iterations retain the catalog, installed trial matrices, and
the caller's fixed cells. Descriptor cells are handled by the loop itself. -/
def SelectorLocatorCandidateStable {m k columns : ℕ}
    (initial mem : ℕ → ℤ) (keep : ℕ → Prop) (rows sourceA sourceB : ℕ)
    (A : Matrix (Fin m) (Fin columns) (ZMod 2))
    (B : Matrix (Fin k) (Fin columns) (ZMod 2)) : Prop :=
  SelectorLocatorRowsLoaded mem rows m k ∧
  SelectorLocatorMatrixWords mem sourceA A ∧ SelectorLocatorMatrixWords mem sourceB B ∧
  ∀ z, keep z → mem z = initial z

theorem selectorLocatorCandidateStable_of_agree
    {m k columns rows sourceA sourceB : ℕ} {initial mem out : ℕ → ℤ} {keep : ℕ → Prop}
    {A : Matrix (Fin m) (Fin columns) (ZMod 2)} {B : Matrix (Fin k) (Fin columns) (ZMod 2)}
    (h : SelectorLocatorCandidateStable initial mem keep rows sourceA sourceB A B)
    (hAgree : ∀ z,
      keep z ∨ ¬ Outside rows (m*((m+k).choose m)) z ∨
        ¬ Outside sourceA (m*columns) z ∨ ¬ Outside sourceB (k*columns) z →
      out z = mem z) :
    SelectorLocatorCandidateStable initial out keep rows sourceA sourceB A B := by
  have hOffset {dim i j : ℕ} (hi : i < dim) (hj : j < columns) :
      i*columns+j < dim*columns := by
    have h := Nat.mul_le_mul_right columns (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at h
    omega
  refine ⟨?_,?_,?_,fun z hz => (hAgree z (Or.inl hz)).trans (h.2.2.2 z hz)⟩
  · intro j hj i hi
    have hIn : ¬ Outside rows (m*((m+k).choose m)) (rows+m*j+i) := by
      have hEnd := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hj)
      rw [Nat.mul_succ] at hEnd
      unfold Outside
      omega
    exact (hAgree _ (Or.inr (Or.inl hIn))).trans (h.1 j hj i hi)
  · intro i j
    have hIn : ¬ Outside sourceA (m*columns) (sourceA+i.val*columns+j.val) := by
      have h := hOffset i.isLt j.isLt
      unfold Outside
      omega
    exact (hAgree _ (Or.inr (Or.inr (Or.inl hIn)))).trans (h.2.1 i j)
  · intro i j
    have hIn : ¬ Outside sourceB (k*columns) (sourceB+i.val*columns+j.val) := by
      have h := hOffset i.isLt j.isLt
      unfold Outside
      omega
    exact (hAgree _ (Or.inr (Or.inr (Or.inr hIn)))).trans (h.2.2.1 i j)

/-- Execute a family-loop iteration against the initialized factor cache. -/
theorem selectorLocatorFamilyTerm_cached_meets
    {lim : Limits} {P : Program}
    {d entry pScore pFlags pAssigned pScatter pSites pGatherContribution pLoad pFill pGather pRow pContribution pRank pDescriptor pStage pFind pChooseSwap pSwap pCopy pEliminate pAdd
      left m right k scratch dst directory triangle budget sourceA sourceB sitesA sitesB columns flags rounds sparse grid zeroBase len top ctx base rows : ℕ}
    {μ initial : ℕ → ℤ}
    (keep : ℕ → Prop)
    (A : Matrix (Fin m) (Fin columns) (ZMod 2)) (B : Matrix (Fin k) (Fin columns) (ZMod 2))
    (j : Fin ((m+k).choose m)) (hRoundsColumns : rounds ≤ columns)
    (he : P[entry]? = some (selectorLocatorFamilyTermBody pScore))
    (hScore : P[pScore]? = some (selectorLocatorSparseContributionBody pFlags pAssigned))
    (hFlagsCode : P[pFlags]? = some (selectorLocatorRestrictionFlagsBody pFill pScatter))
    (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (hAssigned : P[pAssigned]? = some (selectorLocatorAssignedContributionBody pSites pGatherContribution))
    (hSites : P[pSites]? = some selectorLocatorAssignedSitesBody)
    (hGatherContribution : P[pGatherContribution]? = some (selectorLocatorGatherContributionBody pLoad pContribution))
    (hLoad : P[pLoad]? = some (selectorLocatorLoadPrefixBody pFill pGather))
    (hFill : P[pFill]? = some fillBody)
    (hGather : P[pGather]? = some (selectorLocatorGatherPrefixBody pRow))
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (hContribution : P[pContribution]? = some (selectorLocatorScoreContributionBody pRank pDescriptor))
    (hRank : P[pRank]? = some (selectorLocatorPrefixRankBody pStage))
    (hDesc : P[pDescriptor]? = some selectorLocatorScoreDescriptorBody)
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd))
    (hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+8 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : 15 ≤ lim.word)
    (hCtx : ctx+16 ≤ lim.space)
    (hContext : ∀ i < 16, μ (ctx+i) =
      ([left,m,right,k,scratch,directory,triangle,k+1,budget,sourceA,sourceB,sitesA,sitesB,
        columns,flags,rounds] : List ℤ)[i]!)
    (hIndex : dst = base+2*j.val)
    (hTables : dst ≤ flags ∧ dst ≤ sitesA ∧ dst ≤ left)
    (hStable : SelectorLocatorCandidateStable initial μ keep rows sourceA sourceB A B)
    (hSafe : ∀ z, keep z ∨ ¬ Outside rows (m*((m+k).choose m)) z ∨
      ¬ Outside sourceA (m*columns) z ∨ ¬ Outside sourceB (k*columns) z →
      Outside dst 2 z ∧ Outside flags (m+k) z ∧
      Outside sitesA (sitesB+rounds-sitesA) z ∧ Outside left (scratch+max m k-left) z)
    (hLeft : left+m*m ≤ right) (hRight : right+k*k ≤ scratch)
    (hEnd : scratch+max m k ≤ lim.space)
    (hSitesA : sitesA+rounds ≤ sitesB) (hSitesB : sitesB+rounds ≤ left)
    (hRounds : rounds ≤ m+k)
    (hFlags : flags+(m+k) ≤ sitesA)
    (hSparse : sparse+m ≤ lim.space)
    (hSparseSep : Apart flags (m+k) sparse m)
    (hRowIndex : sparse = rows+m*j.val)
    (hSourceAFlags : flags+(m+k) ≤ sourceA) (hSourceBFlags : flags+(m+k) ≤ sourceB)
    (hDirFlags : flags+(m+k) ≤ directory) (hTriFlags : flags+(m+k) ≤ triangle)
    (hSourceA' : sourceA+m*columns ≤ sitesA) (hSourceB' : sourceB+k*columns ≤ sitesA)
    (hColumnWord : (columns : ℤ) ≤ lim.word)
    (hDst : dst+2 ≤ left)
    (hBudgetWord : (budget : ℤ) ≤ lim.word)
    (hCache : SelectorLocatorFactorCacheLoaded μ grid directory zeroBase triangle len m k top)
    (hCacheGrid : grid+len*((m+1)*(k+1)) ≤ sitesA)
    (hCacheZero : zeroBase+len ≤ sitesA)
    (hCacheDir : directory+2*((m+1)*(k+1)) ≤ sitesA)
    (hCacheTriangle : triangle+top+1 ≤ sitesA) (hTop : max m k ≤ top)
    (hBudget : let restriction := selectorGoodLocatorRank m k j
      let colsA := selectorLocatorCatalogColumns A restriction true hRoundsColumns
      let colsB := selectorLocatorCatalogColumns B restriction false hRoundsColumns
      selectorLocatorTriangle (m-colsA.length)+selectorLocatorTriangle (k-colsB.length) ≤ budget) :
    let restriction := selectorGoodLocatorRank m k j
    let colsA := selectorLocatorCatalogColumns A restriction true hRoundsColumns
    let colsB := selectorLocatorCatalogColumns B restriction false hRoundsColumns
    let live := APSP.PriceCertificate.binaryIndependent colsA && APSP.PriceCertificate.binaryIndependent colsB
    let selected := if live then grid+len*((m-colsA.length)*(k+1)+(k-colsB.length)) else zeroBase
    selected+len ≤ sitesA ∧
      SelectorLocatorLoadedScore μ selected len
        (selectorLocatorFactorCacheValue (m-colsA.length) (k-colsB.length)
          (APSP.PriceCertificate.binaryIndependent colsA && APSP.PriceCertificate.binaryIndependent colsB)) ∧
      Meets lim P entry d [sparse,dst,ctx] μ
        (selectorLocatorFamilyTermTime (selectorLocatorSparseContributionTime m m k k rounds))
        (fun _ out => SelectorLocatorCandidateStable initial out keep rows sourceA sourceB A B ∧
          out (base+2*j.val) = (selected : ℤ) ∧
          out (base+2*j.val+1) = (budget-(selectorLocatorTriangle (m-colsA.length)+
            selectorLocatorTriangle (k-colsB.length)) : ℕ) ∧
          ∀ i < j.val, out (base+2*i) = μ (base+2*i) ∧
            out (base+2*i+1) = μ (base+2*i+1)) := by
  intro restriction colsA colsB live selected
  obtain ⟨ptr,hPtr,hRead,hValue⟩ := selectorLocatorFactorCacheLoaded_contribution colsA colsB
    hCache hCacheGrid hCacheZero hCacheDir hCacheTriangle hTop hBudget
  have hRadix : k+1 ≤ lim.space := by
    have hk : k ≤ top := (Nat.le_max_right _ _).trans hTop
    omega
  have hSelected := (hCache.1 (m-colsA.length) (Nat.sub_le ..)
    (k-colsB.length) (Nat.sub_le ..) live).1
  have hEq : ptr = selected := by
    have hPtrCast : (ptr : ℤ) = (selected : ℤ) := hRead.2.2.2.1.symm.trans hSelected
    exact_mod_cast hPtrCast
  subst ptr
  refine ⟨hPtr,hValue,?_⟩
  have hRun := selectorLocatorCatalogTerm_meets (d := d+1) A B j hRoundsColumns
    hScore hFlagsCode hScatter
    hAssigned hSites hGatherContribution hLoad hFill hGather hRow hContribution hRank
    hDesc hStage hFind hChooseSwap hSwap hCopy hEliminate hAdd (by omega) hSpace (by omega)
    hLeft hRight hEnd hSitesA hSitesB hRounds hFlags hSparse hSparseSep (fun i hi => hRowIndex ▸ hStable.1 j.val j.isLt i hi)
    hSourceAFlags hSourceBFlags hDirFlags hTriFlags hSourceA' hSourceB' hColumnWord
    hStable.2.1 hStable.2.2.1 hDst hRadix hBudgetWord (by omega) hRead
  have hA : colsA.length ≤ m := by
    simpa [colsA,selectorLocatorCatalogColumns] using selectorLocatorAssignedSites_cap restriction true hRounds
  have hB : colsB.length ≤ k := by
    simpa [colsB,selectorLocatorCatalogColumns] using selectorLocatorAssignedSites_cap restriction false hRounds
  have hFuel : selectorLocatorSparseContributionTime m colsA.length k colsB.length rounds ≤
      selectorLocatorSparseContributionTime m m k k rounds := by
    unfold selectorLocatorSparseContributionTime selectorLocatorAssignedContributionTime
      selectorLocatorGatherContributionTime selectorLocatorScoreContributionTime
      selectorLocatorLoadPrefixTime selectorLocatorGatherPrefixTime selectorLocatorPrefixRankTime
      selectorGoodRestrictionRowTime
    gcongr
  let preserved (z : ℕ) := keep z ∨ ¬ Outside rows (m*((m+k).choose m)) z ∨
    ¬ Outside sourceA (m*columns) z ∨ ¬ Outside sourceB (k*columns) z
  refine (selectorLocatorFamilyTerm_preserves_meets (initial := μ) preserved he (by omega)
    hSpace hCtx hSmall (by omega) (by omega) hContext hIndex (by omega)
    (fun _ _ => rfl) hSafe (hRun.mono hFuel (fun _ _ h => h))).mono le_rfl ?_
  intro _ out h
  exact ⟨selectorLocatorCandidateStable_of_agree hStable h.1,h.2⟩

open APSP.PriceCertificate in
/-- Fixed source addresses, shifts, and digit functions for the descriptor loop.
Any memory satisfying the cache invariant supplies the same summands. -/
theorem selectorLocatorFamilyCache_inputs
    {grid directory zeroBase triangles len m k top score round count : ℕ}
    (A : ℕ → List (Fin m → ZMod 2)) (B : ℕ → List (Fin k → ZMod 2))
    (hGrid : grid+len*((m+1)*(k+1)) ≤ score)
    (hZero : zeroBase+len ≤ score)
    (hDir : directory+2*((m+1)*(k+1)) ≤ score)
    (hTri : triangles+top+1 ≤ score) (hTop : max m k ≤ top)
    (hLen : (m+k)*round < len)
    (hCounts : ∀ j < count, (A j).length ≤ m ∧ (B j).length ≤ k ∧
      m-(A j).length ≤ round ∧ k-(B j).length ≤ round)
    (hBudget : ∀ j < count, selectorLocatorTriangle (m-(A j).length) +
      selectorLocatorTriangle (k-(B j).length) ≤ (m+k)*round) :
    let r := fun j => m-(A j).length
    let s := fun j => k-(B j).length
    let live := fun j => binaryIndependent (A j) && binaryIndependent (B j)
    let src := fun j => if live j then grid+len*(r j*(k+1)+s j) else zeroBase
    let shift := fun j => (m+k)*round-(selectorLocatorTriangle (r j)+selectorLocatorTriangle (s j))
    let digits : ℕ → ℕ → ℕ := fun j i => selectorLocatorFactorCacheValue (r j) (s j) (live j) / 2^i % 2
    ∀ mem, SelectorLocatorFactorCacheLoaded mem grid directory zeroBase triangles len m k top →
      ∀ j < count, shift j ≤ len ∧ src j+len ≤ score ∧
        (∀ i < len-shift j, digits j i < 2 ∧ mem (src j+i) = (digits j i : ℤ)) ∧
        2^shift j*selectorLocatorScorePrefix 2 (digits j) (len-shift j) =
          (independentScoreNumerator 2 m (A j).length (r j) (binaryIndependent (A j)) *
           independentScoreNumerator 2 k (B j).length (s j) (binaryIndependent (B j))) <<<
            ((m+k)*round-(m*r j+k*s j)) := by
  intro r s live src shift digits mem hCache j hj
  obtain ⟨ha,hb,hr,hs⟩ := hCounts j hj
  obtain ⟨ptr,hPtr,_,_,_,hRead,_,_,hValue⟩ := selectorLocatorFactorCacheLoaded_lookup hCache
    (Nat.sub_le m (A j).length) (Nat.sub_le k (B j).length) (live j)
    hGrid hZero hDir hTri hTop
  have hEq : ptr = src j := by
    have hSelected := (hCache.1 (r j) (Nat.sub_le ..) (s j) (Nat.sub_le ..) (live j)).1
    have hCast : (ptr : ℤ) = (src j : ℤ) := hRead.symm.trans hSelected
    exact_mod_cast hCast
  subst ptr
  have hShift : shift j ≤ len := (Nat.sub_le _ _).trans hLen.le
  obtain ⟨hDigits,hSum⟩ := selectorLocatorFactorCache_shifted_contribution
    (binaryIndependent (A j)) (binaryIndependent (B j)) hValue
    (Nat.add_sub_of_le ha) (Nat.add_sub_of_le hb) hr hs (hBudget j hj) hLen
  exact ⟨hShift,hPtr,hDigits,hSum⟩


open APSP.PriceCertificate in
/-- Identify the actual catalog gathers with the two lists in the replay state. -/
theorem selectorLocatorCatalogColumns_eq_assignedPrefix
    {m k rounds : ℕ} (A : Matrix (Fin m) (Fin (m+k)) (ZMod 2))
    (B : Matrix (Fin k) (Fin (m+k)) (ZMod 2))
    (hRounds : rounds ≤ m+k) (Q : WalshBandBlock m k) :
    let masks := binaryLocatorMasks (fun q : WalshBandBlock m k => q.val)
    let columns := List.ofFn (fun j => (A.col j,B.col j))
    (selectorLocatorCatalogColumns A Q true hRounds,
      selectorLocatorCatalogColumns B Q false hRounds) =
        selectorLocatorAssignedPrefix masks columns (fun _ => ([],[])) rounds Q := by
  intro masks columns
  rw [selectorLocatorMatrixAssignedPrefix_eq_native A B rounds hRounds Q]
  rw [show (fun j => if hj : j < m+k then decide ((⟨j,hj⟩ : Fin (m+k)) ∈ Q.val) else false)
      = selectorGoodSelected Q from rfl]
  apply Prod.ext
  · apply List.ext_getElem
    · simp [selectorLocatorCatalogColumns]
    · intro i hL hR
      let sites := selectorLocatorAssignedSites (selectorGoodSelected Q) true rounds
      have hi : i < sites.length := by simpa [sites] using hR
      have hSite := (selectorLocatorAssignedSites_lt _ _ _ _ hi).trans_le hRounds
      simp [selectorLocatorCatalogColumns,selectorLocatorAssignedSelect,hSite]
  · apply List.ext_getElem
    · simp [selectorLocatorCatalogColumns]
    · intro i hL hR
      let sites := selectorLocatorAssignedSites (selectorGoodSelected Q) false rounds
      have hi : i < sites.length := by simpa [sites] using hR
      have hSite := (selectorLocatorAssignedSites_lt _ _ _ _ hi).trans_le hRounds
      simp [selectorLocatorCatalogColumns,selectorLocatorAssignedSelect,hSite]

open APSP.PriceCertificate in
theorem selectorLocatorCatalogColumns_score_budget
    {m k rounds : ℕ} (A : Matrix (Fin m) (Fin (m+k)) (ZMod 2))
    (B : Matrix (Fin k) (Fin (m+k)) (ZMod 2))
    (hRounds : rounds ≤ m+k) (Q : WalshBandBlock m k) :
    let colsA := selectorLocatorCatalogColumns A Q true hRounds
    let colsB := selectorLocatorCatalogColumns B Q false hRounds
    let masks := (binaryLocatorMasks (fun q : WalshBandBlock m k => q.val)).drop rounds
    m-colsA.length = (masks.map fun f => (f Q).1).count true ∧
      k-colsB.length = (masks.map fun f => (f Q).2).count true ∧
      selectorLocatorTriangle (m-colsA.length)+selectorLocatorTriangle (k-colsB.length) ≤
        (m+k)*(m+k-rounds) := by
  intro colsA colsB masks
  let columns := List.ofFn (fun j => (A.col j,B.col j))
  have hc : rounds ≤ columns.length := by simpa [columns] using hRounds
  have hState := selectorLocatorCatalogColumns_eq_assignedPrefix A B hRounds Q
  have hRemaining := selectorLocatorAssignedPrefix_remaining columns rounds hRounds hc Q
  have hShift := (selectorLocatorAssignedPrefix_scoreShift columns rounds hRounds hc Q).1
  dsimp only at hState hRemaining hShift
  rw [← hState] at hRemaining hShift
  exact ⟨hRemaining.1,hRemaining.2,hShift⟩

open APSP.PriceCertificate in
set_option maxHeartbeats 2600000 in
/-- Score an installed trial column and its catalog using the initialized cache.
The loop callback has fixed source and shift functions derived from the trial. -/
theorem selectorLocatorBuiltCandidateScore_cached_meets
    {lim : Limits} {P : Program}
    {d entry pCatalog pInit pLoop pAppend pSubsetStep pPivot pSuffix pCopy
      pCandidate pPair pColumn pFamily pTerms pAcc pTerm pFill pShift pAdd
      sourceA sourceB m k powers rows desc ctx score len stepFuel ptr cursor rounds grid directory zeroBase triangle top : ℕ}
    {μ : ℕ → ℤ}
    (A : Matrix (Fin m) (Fin (m+k)) (ZMod 2)) (B : Matrix (Fin k) (Fin (m+k)) (ZMod 2))
    (site : Fin (m+k)) (a : Fin (2^m)) (b : Fin (2^k))
    (inv : (ℕ → ℤ) → Prop) (keep : ℕ → Prop)
    (hRounds : rounds ≤ m+k)
    (he : P[entry]? = some (selectorLocatorBuiltCandidateScoreBody pCatalog pCandidate))
    (hCatalog : P[pCatalog]? = some (selectorInitVisitSubsetsBody pInit pLoop))
    (hInit : P[pInit]? = some selectorSubsetSuffixBody)
    (hLoop : P[pLoop]? = some (selectorVisitSubsetsBody pAppend pSubsetStep))
    (hSubsetStep : P[pSubsetStep]? = some (selectorSubsetStepBody pPivot pSuffix))
    (hPivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hSuffix : P[pSuffix]? = some selectorSubsetSuffixBody)
    (hAppend : P[pAppend]? = some (selectorLocatorCatalogAppendBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hCandidate : P[pCandidate]? = some (selectorLocatorCandidateFamilyBody pPair pFamily))
    (hPair : P[pPair]? = some (selectorLocatorCandidatePairBody pColumn))
    (hColumn : P[pColumn]? = some selectorLocatorCandidateColumnBody)
    (hFamily : P[pFamily]? = some (selectorLocatorFamilyScoreBody pTerms pAcc))
    (hTerms : P[pTerms]? = some (selectorLocatorFamilyTermsBody pTerm))
    (hAcc : P[pAcc]? = some (selectorLocatorScoreAccumulateBody pFill pShift))
    (hFill : P[pFill]? = some fillBody)
    (hShift : P[pShift]? = some (selectorLocatorShiftedScoreAddBody pAdd))
    (hAdd : P[pAdd]? = some selectorLocatorScoreAddBody)
    (hDepth : d+4 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 3 ≤ lim.word)
    (hN : ((m+k : ℕ) : ℤ) ≤ lim.word)
    (hLeft : sourceA+site.val+m*(m+k) ≤ sourceB)
    (hRight : sourceB+site.val+k*(m+k) ≤ powers)
    (hEnd : powers+max m k ≤ rows)
    (hPowWord : ((2^(max m k) : ℕ) : ℤ) ≤ lim.word)
    (hPow : ∀ i < max m k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hA : SelectorLocatorMatrixWords μ sourceA A) (hB : SelectorLocatorMatrixWords μ sourceB B)
    (hLayout : rows+m*((m+k).choose m) ≤ ptr)
    (hPtr : ptr+m ≤ cursor) (hCursor : cursor < lim.space)
    (hDesc : desc+2*((m+k).choose m) ≤ lim.space) (hCtx : ctx ≤ lim.space)
    (hScore : score+len ≤ lim.space) (hSep : Apart score len desc (2*((m+k).choose m)))
    (hInvariant : ∀ mem, SelectorLocatorRowsLoaded mem rows m k →
      SelectorLocatorMatrixWords mem sourceA (A.updateCol site (selectorLocatorCandidateVector a)) →
      SelectorLocatorMatrixWords mem sourceB (B.updateCol site (selectorLocatorCandidateVector b)) →
      (∀ z, z ≠ cursor → Outside rows (m*((m+k).choose m)) z → Outside ptr m z →
        Outside sourceA (powers-sourceA) z → mem z = μ z) → inv mem)
    (hInitialCache : SelectorLocatorFactorCacheLoaded μ grid directory zeroBase triangle len m k top)
    (hCache : ∀ mem, inv mem →
      SelectorLocatorFactorCacheLoaded mem grid directory zeroBase triangle len m k top)
    (hGrid : grid+len*((m+1)*(k+1)) ≤ score) (hZero : zeroBase+len ≤ score)
    (hDirectory : directory+2*((m+1)*(k+1)) ≤ score)
    (hTriangle : triangle+top+1 ≤ score) (hTop : max m k ≤ top)
    (hLen : (m+k)^2+(m+k)+1 ≤ len)
    (hKeep : ∀ mem, inv mem → ∀ z, keep z → mem z = μ z) :
    let A' := A.updateCol site (selectorLocatorCandidateVector a)
    let B' := B.updateCol site (selectorLocatorCandidateVector b)
    let count := (m+k).choose m
    let masks := binaryLocatorMasks (fun q : WalshBandBlock m k => q.val)
    let columns := List.ofFn (fun col => (A'.col col,B'.col col))
    let assigned := selectorLocatorAssignedPrefix masks columns (fun _ => ([],[])) rounds
    let Arow := fun j => if hj : j < count then
      selectorLocatorCatalogColumns A' (selectorGoodLocatorRank m k ⟨j,hj⟩) true hRounds else []
    let Brow := fun j => if hj : j < count then
      selectorLocatorCatalogColumns B' (selectorGoodLocatorRank m k ⟨j,hj⟩) false hRounds else []
    let r := fun j => m-(Arow j).length
    let s := fun j => k-(Brow j).length
    let live := fun j => binaryIndependent (Arow j) && binaryIndependent (Brow j)
    let src := fun j => if live j then grid+len*(r j*(k+1)+s j) else zeroBase
    let shift := fun j => (m+k)*(m+k-rounds)-(selectorLocatorTriangle (r j)+selectorLocatorTriangle (s j))
    (∀ j < count, ∀ mem, inv mem →
      Meets lim P pTerm (d+4) [((rows+m*j : ℕ) : ℤ),((desc+2*j : ℕ) : ℤ),ctx] mem stepFuel
        (fun _ out => inv out ∧ out (desc+2*j) = (src j : ℤ) ∧
          out (desc+2*j+1) = (shift j : ℤ) ∧
          ∀ i < j, out (desc+2*i) = mem (desc+2*i) ∧ out (desc+2*i+1) = mem (desc+2*i+1))) →
    Meets lim P entry d [sourceA,sourceB,(m+k : ℕ),m,k,site.val,powers,a.val,b.val,
      rows,m,count,desc,ctx,score,len,ptr,cursor] μ
      (selectorLocatorBuiltCandidateScoreTime m k stepFuel len)
      (fun ret out => ret = 0 ∧ SelectorLocatorLoadedScore out score len
          (binaryLocatorFamilyNumerator m k Finset.univ (masks.drop rounds) assigned) ∧
        (∀ z, keep z → Outside score len z → out z = μ z) ∧
        ∃ mid, inv mid ∧ SameOutside mid out score len) := by
  intro A' B' count masks columns assigned Arow Brow r s live src shift hStep
  let round := m+k-rounds
  let digits : ℕ → ℕ → ℕ := fun j i => selectorLocatorFactorCacheValue (r j) (s j) (live j) / 2^i % 2
  have hMaskLen : (masks.drop rounds).length = round := by simp [masks,binaryLocatorMasks,round]
  have hRound : (m+k)*round < len := by
    have hm := Nat.mul_le_mul_left (m+k) (Nat.sub_le (m+k) rounds)
    rw [← pow_two] at hm
    exact hm.trans_lt (by omega)
  have hRows (j : Fin count) : (Arow j,Brow j) = assigned (selectorGoodLocatorRank m k j) := by
    simpa only [Arow,Brow,dif_pos j.isLt] using
      selectorLocatorCatalogColumns_eq_assignedPrefix A' B' hRounds (selectorGoodLocatorRank m k j)
  have hRowData (j : Fin count) :
      r j = ((masks.drop rounds).map fun f => (f (selectorGoodLocatorRank m k j)).1).count true ∧
      s j = ((masks.drop rounds).map fun f => (f (selectorGoodLocatorRank m k j)).2).count true ∧
      selectorLocatorTriangle (r j)+selectorLocatorTriangle (s j) ≤ (m+k)*round := by
    simpa only [r,s,Arow,Brow,dif_pos j.isLt] using
      selectorLocatorCatalogColumns_score_budget A' B' hRounds (selectorGoodLocatorRank m k j)
  have hCounts : ∀ j < count, (Arow j).length ≤ m ∧ (Brow j).length ≤ k ∧
      r j ≤ round ∧ s j ≤ round := by
    intro j hj
    let q := selectorGoodLocatorRank m k ⟨j,hj⟩
    have hA : (Arow j).length ≤ m := by
      simpa [Arow,hj,selectorLocatorCatalogColumns] using selectorLocatorAssignedSites_cap q true hRounds
    have hB : (Brow j).length ≤ k := by
      simpa [Brow,hj,selectorLocatorCatalogColumns] using selectorLocatorAssignedSites_cap q false hRounds
    obtain ⟨hR,hS,_⟩ := hRowData ⟨j,hj⟩
    refine ⟨hA,hB,?_,?_⟩
    · rw [hR,← hMaskLen,← List.length_map (f := fun f => (f q).1)]
      exact List.count_le_length
    · rw [hS,← hMaskLen,← List.length_map (f := fun f => (f q).2)]
      exact List.count_le_length
  have hBudget : ∀ j < count, selectorLocatorTriangle (r j)+selectorLocatorTriangle (s j) ≤ (m+k)*round :=
    fun j hj => (hRowData ⟨j,hj⟩).2.2
  have hInputs := selectorLocatorFamilyCache_inputs (count := count) Arow Brow
    hGrid hZero hDirectory hTriangle hTop hRound hCounts hBudget
  have hFit : ∀ j < count, shift j ≤ len ∧ src j+(len-shift j) ≤ lim.space ∧
      Apart score len (src j) (len-shift j) := by
    intro j hj
    have hR := Nat.mul_le_mul_right (k+1) (show r j+1 ≤ m+1 by dsimp [r]; omega)
    rw [Nat.succ_mul] at hR
    have hS : s j ≤ k := Nat.sub_le .. 
    have hBound : src j+len ≤ score := by
      dsimp only [src]
      split
      · have hle : r j*(k+1)+s j+1 ≤ (m+1)*(k+1) := by omega
        have hx := Nat.mul_le_mul_left len hle
        rw [Nat.mul_succ] at hx
        omega
      · exact hZero
    exact ⟨(Nat.sub_le _ _).trans hRound.le,by omega,Or.inr (by omega)⟩
  refine selectorLocatorBuiltCandidateScore_meets A B site a b (masks.drop rounds) assigned
    inv keep src shift digits he hCatalog hInit hLoop hSubsetStep hPivot hSuffix hAppend hCopy
    hCandidate hPair hColumn hFamily hTerms hAcc hFill hShift hAdd hDepth hSpace hSmall hN
    hLeft hRight hEnd hN hPowWord hPow hA hB hLayout hPtr hCursor hDesc hCtx hScore hSep
    hInvariant hStep hFit (fun mem hmem j hj => (hInputs mem (hCache mem hmem) j hj).2.2.1)
    ?_ (by omega) hLen hKeep
  intro j
  let q := selectorGoodLocatorRank m k j
  have hProof := (hInputs μ hInitialCache j j.isLt).2.2.2
  obtain ⟨hR,hS,_⟩ := hRowData j
  have hColsA := congrArg Prod.fst (hRows j)
  have hColsB := congrArg Prod.snd (hRows j)
  dsimp only at hColsA hColsB
  dsimp only
  rw [hMaskLen,← hR,← hS,← hColsA,← hColsB]
  exact hProof



open APSP.PriceCertificate in
set_option maxHeartbeats 3000000 in
/-- The native candidate scorer executes its actual row callback for every
restriction, using the initialized cache and the caller's disjoint work areas. -/
theorem selectorLocatorBuiltCandidateScore_native_meets
    {lim : Limits} {P : Program}
    {d entry pCatalog pInit pLoop pAppend pSubsetStep pPivot pSuffix pCopy
      pCandidate pPair pColumn pFamily pTerms pAcc pTerm pFill pShift pAdd
      sourceA sourceB m k powers rows desc ctx score len ptr cursor rounds grid directory zeroBase triangle top cacheStart cacheEnd
      left right scratch sitesA sitesB flags pScore pFlags pAssigned pScatter pSites
      pGatherContribution pLoad pGather pRow pContribution pRank pDescriptor pStage
      pFind pChooseSwap pSwap pEliminate pRankAdd : ℕ}
    {μ : ℕ → ℤ}
    (A : Matrix (Fin m) (Fin (m+k)) (ZMod 2)) (B : Matrix (Fin k) (Fin (m+k)) (ZMod 2))
    (site : Fin (m+k)) (a : Fin (2^m)) (b : Fin (2^k))
    (keep : ℕ → Prop)
    (hRounds : rounds ≤ m+k)
    (he : P[entry]? = some (selectorLocatorBuiltCandidateScoreBody pCatalog pCandidate))
    (hCatalog : P[pCatalog]? = some (selectorInitVisitSubsetsBody pInit pLoop))
    (hInit : P[pInit]? = some selectorSubsetSuffixBody)
    (hLoop : P[pLoop]? = some (selectorVisitSubsetsBody pAppend pSubsetStep))
    (hSubsetStep : P[pSubsetStep]? = some (selectorSubsetStepBody pPivot pSuffix))
    (hPivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hSuffix : P[pSuffix]? = some selectorSubsetSuffixBody)
    (hAppend : P[pAppend]? = some (selectorLocatorCatalogAppendBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hCandidate : P[pCandidate]? = some (selectorLocatorCandidateFamilyBody pPair pFamily))
    (hPair : P[pPair]? = some (selectorLocatorCandidatePairBody pColumn))
    (hColumn : P[pColumn]? = some selectorLocatorCandidateColumnBody)
    (hFamily : P[pFamily]? = some (selectorLocatorFamilyScoreBody pTerms pAcc))
    (hTerms : P[pTerms]? = some (selectorLocatorFamilyTermsBody pTerm))
    (hAcc : P[pAcc]? = some (selectorLocatorScoreAccumulateBody pFill pShift))
    (hFill : P[pFill]? = some fillBody)
    (hShift : P[pShift]? = some (selectorLocatorShiftedScoreAddBody pAdd))
    (hAdd : P[pAdd]? = some selectorLocatorScoreAddBody)
    (hTermCode : P[pTerm]? = some (selectorLocatorFamilyTermBody pScore))
    (hScoreCode : P[pScore]? = some (selectorLocatorSparseContributionBody pFlags pAssigned))
    (hFlagsCode : P[pFlags]? = some (selectorLocatorRestrictionFlagsBody pFill pScatter))
    (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (hAssigned : P[pAssigned]? = some (selectorLocatorAssignedContributionBody pSites pGatherContribution))
    (hSites : P[pSites]? = some selectorLocatorAssignedSitesBody)
    (hGatherContribution : P[pGatherContribution]? = some (selectorLocatorGatherContributionBody pLoad pContribution))
    (hLoad : P[pLoad]? = some (selectorLocatorLoadPrefixBody pFill pGather))
    (hGather : P[pGather]? = some (selectorLocatorGatherPrefixBody pRow))
    (hRow : P[pRow]? = some selectorGoodRestrictionRowBody)
    (hContribution : P[pContribution]? = some (selectorLocatorScoreContributionBody pRank pDescriptor))
    (hRank : P[pRank]? = some (selectorLocatorPrefixRankBody pStage))
    (hDescriptor : P[pDescriptor]? = some selectorLocatorScoreDescriptorBody)
    (hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pChooseSwap pEliminate))
    (hFind : P[pFind]? = some selectorGoodBinaryPivotBody)
    (hChooseSwap : P[pChooseSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap))
    (hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy))
    (hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pRankAdd))
    (hRankAdd : P[pRankAdd]? = some selectorGoodBinaryRowAddBody)
    (hDepth : d+12 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 15 ≤ lim.word)
    (hN : ((m+k : ℕ) : ℤ) ≤ lim.word)
    (hLeft : sourceA+site.val+m*(m+k) ≤ sourceB)
    (hRight : sourceB+site.val+k*(m+k) ≤ powers)
    (hEnd : powers+max m k ≤ rows)
    (hPowWord : ((2^(max m k) : ℕ) : ℤ) ≤ lim.word)
    (hPow : ∀ i < max m k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hA : SelectorLocatorMatrixWords μ sourceA A) (hB : SelectorLocatorMatrixWords μ sourceB B)
    (hLayout : rows+m*((m+k).choose m) ≤ ptr)
    (hPtr : ptr+m ≤ cursor) (hCursor : cursor < lim.space)
    (hDesc : desc+2*((m+k).choose m) ≤ lim.space) (hCtx : ctx ≤ lim.space)
    (hMatricesBeforeScore : powers ≤ score)
    (hScore : score+len ≤ lim.space) (hSep : Apart score len desc (2*((m+k).choose m)))
    (hInitialCache : SelectorLocatorFactorCacheLoaded μ grid directory zeroBase triangle len m k top)
    (hGrid : grid+len*((m+1)*(k+1)) ≤ cacheEnd) (hZero : zeroBase+len ≤ cacheEnd)
    (hDirectory : directory+2*((m+1)*(k+1)) ≤ cacheEnd)
    (hTriangle : triangle+top+1 ≤ cacheEnd) (hTop : max m k ≤ top)
    (hCacheStart : cacheStart ≤ grid ∧ cacheStart ≤ zeroBase ∧
      cacheStart ≤ directory ∧ cacheStart ≤ triangle)
    (hCacheEnd : cacheEnd ≤ score ∧ cacheEnd ≤ sitesA)
    (hCacheKeep : ∀ z, cacheStart ≤ z → z < cacheEnd → keep z)
    (hLen : (m+k)^2+(m+k)+1 ≤ len)
    (hContextRoom : ctx+16 ≤ lim.space)
    (hContextKeep : ∀ i < 16, keep (ctx+i))
    (hContext : ∀ i < 16, μ (ctx+i) =
      ([left,m,right,k,scratch,directory,triangle,k+1,((m+k)*(m+k-rounds) : ℕ),
        sourceA,sourceB,sitesA,sitesB,(m+k : ℕ),flags,rounds] : List ℤ)[i]!)
    (hInitialSafe : ∀ z, keep z → z ≠ cursor ∧
      Outside rows (m*((m+k).choose m)) z ∧ Outside ptr m z ∧
        Outside sourceA (powers-sourceA) z)
    (hStepSafe : ∀ z, keep z ∨ ¬ Outside rows (m*((m+k).choose m)) z ∨
      ¬ Outside sourceA (m*(m+k)) z ∨ ¬ Outside sourceB (k*(m+k)) z →
      Outside desc (2*((m+k).choose m)) z ∧ Outside flags (m+k) z ∧
        Outside sitesA (sitesB+rounds-sitesA) z ∧ Outside left (scratch+max m k-left) z)
    (hLeftWork : left+m*m ≤ right) (hRightWork : right+k*k ≤ scratch)
    (hScratch : scratch+max m k ≤ lim.space)
    (hSitesA : sitesA+rounds ≤ sitesB) (hSitesB : sitesB+rounds ≤ left)
    (hFlags : flags+(m+k) ≤ sitesA)
    (hFlagReads : flags+(m+k) ≤ sourceA ∧ flags+(m+k) ≤ sourceB ∧
      flags+(m+k) ≤ directory ∧ flags+(m+k) ≤ triangle ∧ flags+(m+k) ≤ rows)
    (hMatrixEnd : sourceA+m*(m+k) ≤ sitesA ∧ sourceB+k*(m+k) ≤ sitesA)
    (hDescEnd : desc+2*((m+k).choose m) ≤ flags ∧ desc+2*((m+k).choose m) ≤ sitesA ∧
      desc+2*((m+k).choose m) ≤ left)
    (hBudgetWord : (((m+k)*(m+k-rounds) : ℕ) : ℤ) ≤ lim.word) :
    let A' := A.updateCol site (selectorLocatorCandidateVector a)
    let B' := B.updateCol site (selectorLocatorCandidateVector b)
    let masks := binaryLocatorMasks (fun q : WalshBandBlock m k => q.val)
    let columns := List.ofFn (fun col => (A'.col col,B'.col col))
    let assigned := selectorLocatorAssignedPrefix masks columns (fun _ => ([],[])) rounds
    let stepFuel := selectorLocatorFamilyTermTime (selectorLocatorSparseContributionTime m m k k rounds)
    Meets lim P entry d [sourceA,sourceB,(m+k : ℕ),m,k,site.val,powers,a.val,b.val,
      rows,m,((m+k).choose m : ℕ),desc,ctx,score,len,ptr,cursor] μ
      (selectorLocatorBuiltCandidateScoreTime m k stepFuel len)
      (fun ret out => ret = 0 ∧ SelectorLocatorLoadedScore out score len
          (binaryLocatorFamilyNumerator m k Finset.univ (masks.drop rounds) assigned) ∧
        (∀ z, keep z → Outside score len z → out z = μ z) ∧
        SelectorLocatorMatrixWords out sourceA A' ∧ SelectorLocatorMatrixWords out sourceB B') := by
  intro A' B' masks columns assigned stepFuel
  let inv (mem : ℕ → ℤ) := SelectorLocatorCandidateStable μ mem keep rows sourceA sourceB A' B'
  have hCache (mem : ℕ → ℤ) (hm : inv mem) :
      SelectorLocatorFactorCacheLoaded mem grid directory zeroBase triangle len m k top :=
    selectorLocatorFactorCacheLoaded_of_agree_interval hInitialCache hGrid hZero hDirectory
      hTriangle hTop hCacheStart.1 hCacheStart.2.1 hCacheStart.2.2.1 hCacheStart.2.2.2
      (fun z hz hEnd => hm.2.2.2 z (hCacheKeep z hz hEnd))
  refine (selectorLocatorBuiltCandidateScore_cached_meets A B site a b inv keep hRounds
    he hCatalog hInit hLoop hSubsetStep hPivot hSuffix hAppend hCopy hCandidate hPair hColumn
    hFamily hTerms hAcc hFill hShift hAdd (by omega) hSpace (by omega) hN hLeft hRight hEnd
    hPowWord hPow hA hB hLayout hPtr hCursor hDesc hCtx hScore hSep ?_
    hInitialCache hCache (hGrid.trans hCacheEnd.1) (hZero.trans hCacheEnd.1)
    (hDirectory.trans hCacheEnd.1) (hTriangle.trans hCacheEnd.1) hTop hLen
    (fun _ hm => hm.2.2.2) ?_).mono le_rfl ?_
  · intro mem hm hma hmb hFrame
    refine ⟨hm,hma,hmb,fun z hz => ?_⟩
    obtain ⟨hc,hr,hp,ha⟩ := hInitialSafe z hz
    exact hFrame z hc hr hp ha
  · intro j hj mem hInv
    let row : Fin ((m+k).choose m) := ⟨j,hj⟩
    let sparse := rows+m*j
    let dst := desc+2*j
    have hRowEnd : sparse+m ≤ ptr := by
      have h := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hj)
      rw [Nat.mul_succ] at h
      dsimp [sparse]
      omega
    have hd : dst+2 ≤ desc+2*((m+k).choose m) := by dsimp [dst]; omega
    have hContext' (i : ℕ) (hi : i < 16) := (hInv.2.2.2 _ (hContextKeep i hi)).trans (hContext i hi)
    have hSafe z (hz : keep z ∨ ¬ Outside rows (m*((m+k).choose m)) z ∨
        ¬ Outside sourceA (m*(m+k)) z ∨ ¬ Outside sourceB (k*(m+k)) z) :
        Outside dst 2 z ∧ Outside flags (m+k) z ∧
          Outside sitesA (sitesB+rounds-sitesA) z ∧ Outside left (scratch+max m k-left) z := by
      obtain ⟨hD,hF,hS,hL⟩ := hStepSafe z hz
      have hD' : Outside dst 2 z := by unfold Outside at hD ⊢; dsimp [dst]; omega
      exact ⟨hD',hF,hS,hL⟩
    have hBudget := (selectorLocatorCatalogColumns_score_budget A' B' hRounds
      (selectorGoodLocatorRank m k row)).2.2
    obtain ⟨_,_,hRun⟩ := selectorLocatorFamilyTerm_cached_meets
      (d := d+4) (entry := pTerm) (dst := dst) (sparse := sparse) (base := desc)
      (ctx := ctx) (rows := rows) (budget := (m+k)*(m+k-rounds)) keep A' B' row hRounds
      hTermCode hScoreCode hFlagsCode hScatter hAssigned hSites hGatherContribution hLoad
      hFill hGather hRow hContribution hRank hDescriptor hStage hFind hChooseSwap hSwap hCopy
      hEliminate hRankAdd (by omega) hSpace hSmall hContextRoom hContext' rfl
      (by dsimp [dst]; omega) hInv hSafe hLeftWork hRightWork hScratch hSitesA hSitesB
      hRounds hFlags (by omega) (Or.inl (by dsimp [sparse]; omega)) rfl
      hFlagReads.1 hFlagReads.2.1 hFlagReads.2.2.1 hFlagReads.2.2.2.1
      hMatrixEnd.1 hMatrixEnd.2 hN (by omega) hBudgetWord (hCache mem hInv)
      (hGrid.trans hCacheEnd.2) (hZero.trans hCacheEnd.2) (hDirectory.trans hCacheEnd.2)
      (hTriangle.trans hCacheEnd.2) hTop hBudget
    simpa [hj,row,sparse,dst,stepFuel] using hRun
  · rintro ret out ⟨hRet,hValue,hKeep,mid,hStable,hFrame⟩
    have hOffset {dim i j : ℕ} (hi : i < dim) (hj : j < m+k) :
        i*(m+k)+j < dim*(m+k) := by
      have hMul := Nat.mul_le_mul_right (m+k) (Nat.succ_le_of_lt hi)
      rw [Nat.succ_mul] at hMul
      omega
    refine ⟨hRet,hValue,hKeep,?_,?_⟩
    · intro i j
      have hOff := hOffset i.isLt j.isLt
      exact (hFrame _ (Or.inl (by omega))).trans (hStable.2.1 i j)
    · intro i j
      have hOff := hOffset i.isLt j.isLt
      exact (hFrame _ (Or.inl (by omega))).trans (hStable.2.2.1 i j)


open APSP.PriceCertificate in
/-- Comparing a trial to the incumbent preserves the installed trial matrices,
so the next trial can change the same column without rebuilding their prefix. -/
theorem selectorLocatorNativeScoreAndChoose_meets
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    {d entry pScore pChoose pCompare pCopy sourceA sourceB m k powers
      rows desc ctx trial len ptr cursor best record oldLeft oldRight bestValue stepFuel : ℕ}
    (A : Matrix (Fin m) (Fin (m+k)) (ZMod 2)) (B : Matrix (Fin k) (Fin (m+k)) (ZMod 2))
    (site : Fin (m+k)) (a : Fin (2^m)) (b : Fin (2^k))
    (mask : List (WalshBandBlock m k → Bool × Bool))
    (assigned : WalshBandBlock m k → List (Fin m → ZMod 2) × List (Fin k → ZMod 2))
    (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLocatorScoreAndChooseBody pScore pChoose))
    (hChoose : P[pChoose]? = some (selectorLocatorChooseStepBody pCompare pCopy))
    (hCompare : P[pCompare]? = some selectorLocatorScoreCompareBody)
    (hCopy : P[pCopy]? = some copyBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 2 ≤ lim.word)
    (hRecord : record+2 ≤ best) (hBest : best+len ≤ trial) (hTrial : trial+len ≤ lim.space)
    (hLeft : sourceA+m*(m+k) ≤ record) (hRight : sourceB+k*(m+k) ≤ record)
    (hArgFit : ∀ x ∈ ([sourceA,sourceB,m+k,m,k,site.val,powers,a.val,b.val,
      rows,m,((m+k).choose m : ℕ),desc,ctx,trial,len,ptr,cursor] : List ℕ), (x : ℤ) ≤ lim.word)
    (hOldLeft : μ record = (oldLeft : ℤ)) (hOldRight : μ (record+1) = (oldRight : ℤ))
    (hBestScore : SelectorLocatorLoadedScore μ best len bestValue)
    (hRecordKeep : keep record ∧ keep (record+1)) (hBestKeep : ∀ i < len, keep (best+i))
    (hScorer : Meets lim P pScore (d+1)
      [sourceA,sourceB,(m+k : ℕ),m,k,site.val,powers,a.val,b.val,
        rows,m,((m+k).choose m : ℕ),desc,ctx,trial,len,ptr,cursor] μ
      (selectorLocatorBuiltCandidateScoreTime m k stepFuel len)
      (fun ret out => ret = 0 ∧ SelectorLocatorLoadedScore out trial len
          (binaryLocatorFamilyNumerator m k Finset.univ mask assigned) ∧
        (∀ z, keep z → Outside trial len z → out z = μ z) ∧
        SelectorLocatorMatrixWords out sourceA (A.updateCol site (selectorLocatorCandidateVector a)) ∧
        SelectorLocatorMatrixWords out sourceB (B.updateCol site (selectorLocatorCandidateVector b)))) :
    let value := binaryLocatorFamilyNumerator m k Finset.univ mask assigned
    Meets lim P entry d [sourceA,sourceB,(m+k : ℕ),m,k,site.val,powers,a.val,b.val,
      rows,m,((m+k).choose m : ℕ),desc,ctx,trial,len,ptr,cursor,best,record] μ
      (selectorLocatorBuiltCandidateScoreTime m k stepFuel len+selectorLocatorChooseStepTime len+85)
      (fun ret out =>
        ret = (if bestValue < value then 1 else 0) ∧
        SelectorLocatorLoadedScore out best len (max bestValue value) ∧
        out record = ((if bestValue < value then a.val else oldLeft : ℕ) : ℤ) ∧
        out (record+1) = ((if bestValue < value then b.val else oldRight : ℕ) : ℤ) ∧
        (∀ z, keep z → Outside trial len z → Outside record 2 z → Outside best len z → out z = μ z) ∧
        SelectorLocatorMatrixWords out sourceA (A.updateCol site (selectorLocatorCandidateVector a)) ∧
        SelectorLocatorMatrixWords out sourceB (B.updateCol site (selectorLocatorCandidateVector b))) := by
  intro value
  let scored (mem : ℕ → ℤ) :=
    SelectorLocatorMatrixWords mem sourceA (A.updateCol site (selectorLocatorCandidateVector a)) ∧
    SelectorLocatorMatrixWords mem sourceB (B.updateCol site (selectorLocatorCandidateVector b))
  refine (selectorLocatorScoreAndChoose_meets mask assigned keep scored he hChoose hCompare hCopy
    hDepth hSpace hSmall hRecord hBest hTrial hArgFit hOldLeft hOldRight hBestScore hRecordKeep
    hBestKeep (hScorer.mono le_rfl (fun _ _ h => h.2))).mono le_rfl ?_
  rintro ret out ⟨hRet,hBest',hRankA,hRankB,hKeep,mid,hMatrix,hFrame⟩
  have hOffset {dim i j : ℕ} (hi : i < dim) (hj : j < m+k) :
      i*(m+k)+j < dim*(m+k) := by
    have hMul := Nat.mul_le_mul_right (m+k) (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hMul
    omega
  refine ⟨hRet,hBest',hRankA,hRankB,hKeep,?_,?_⟩
  · intro i j
    have hOff := hOffset i.isLt j.isLt
    exact (hFrame _ ⟨Or.inl (by omega),Or.inl (by omega)⟩).trans (hMatrix.1 i j)
  · intro i j
    have hOff := hOffset i.isLt j.isLt
    exact (hFrame _ ⟨Or.inl (by omega),Or.inl (by omega)⟩).trans (hMatrix.2 i j)

end APSPResearch

end

/-! ### merged from `FrontierP_Cover_Locators_Round` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Round-level spec of the generic locator pass

The native pass `locPassMatrix d W F S act` (see `FrontierP_Cover_Locators.lean`) is a sweep over
the columns `j < W`. This file gives the per-round characterization the native proof needs.

* `locCandidate d a`: the candidate of rank `a < 2^d`. It is big-endian, so coordinate `t` is
  bit `d-1-t` of `a`. This is the order of `binaryColumnCandidates`
  (`binaryColumnCandidates_eq_map`).
* `locRoundScore d W F S act B j v`: the closed-form greedy score of candidate `v` at round
  `j`. It reads only the columns `< j` of the working matrix `B`. Each active row `i`
  contributes `locRoundTerm d L r (W-1-j)`, where
  - `L = locRowList S B j v i` is `[v]` if `j ∈ S i`, followed by the columns of `B` at the
    positions `< j` of `S i`, latest first;
  - `r = locRemain S j i` is the number of positions `> j` in `S i`.
* `locPassMatrix_col_eq`: if `B` agrees with the target on the columns `< j`, and `a < 2^d` is
  the first maximizer of `a ↦ locRoundScore … B j (locCandidate d a)`, then
  column `j` of the target is `locCandidate d a`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

/-! ## Candidates -/

/-- Big-endian candidate of rank `a`. -/
def locCandidate (d a : ℕ) : Fin d → ZMod 2 := fun t => ((a / 2^(d-1-t.val) % 2 : ℕ) : ZMod 2)

theorem locCandidate_succ (d a : ℕ) (ha : a < 2^d) (b : ℕ) (hb : b < 2) :
    locCandidate (d+1) (b*2^d+a) = Fin.cons (b : ZMod 2) (locCandidate d a) := by
  funext t
  refine Fin.cases ?_ (fun t => ?_) t
  · simp only [locCandidate, Fin.cons_zero, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
    congr 1
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos d), Nat.div_eq_of_lt ha,
      Nat.zero_add, Nat.mod_eq_of_lt hb]
  · simp only [locCandidate, Fin.cons_succ, Fin.val_succ]
    congr 1
    have he : d+1-1-(t.val+1) = d-1-t.val := by omega
    rw [he]
    have hlt : d-1-t.val < d := by have := t.isLt; omega
    obtain ⟨c, hc⟩ : ∃ c, d = (d-1-t.val)+(c+1) := ⟨t.val, by have := t.isLt; omega⟩
    have hpow : b*2^d = (b*2^c*2)*2^(d-1-t.val) := by
      conv_lhs => rw [hc, pow_add, pow_succ]
      ring
    rw [hpow, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_right]

theorem binaryColumnCandidates_eq_map (d : ℕ) :
    binaryColumnCandidates d = (List.range (2^d)).map (locCandidate d) := by
  induction d with
  | zero =>
    simp only [binaryColumnCandidates, pow_zero, List.range_one, List.map_cons, List.map_nil]
    congr 1
    funext t
    exact t.elim0
  | succ d ih =>
    simp only [binaryColumnCandidates, ih, pow_succ, Nat.mul_two, List.range_add, List.map_append,
      List.map_map]
    congr 1
    · apply List.map_congr_left
      intro a ha
      have ha' := List.mem_range.mp ha
      have := locCandidate_succ d a ha' 0 (by decide)
      simpa using this.symm
    · apply List.map_congr_left
      intro a ha
      have ha' := List.mem_range.mp ha
      have := locCandidate_succ d a ha' 1 (by decide)
      simp only [Function.comp_apply, Nat.cast_one, one_mul] at this ⊢
      exact this.symm

/-! ## First maximizers -/

theorem argmax_map_snd {V W' S : Type*} [LinearOrder S] (g : V → W') (f : W' → S)
    (xs : List V) :
    ((xs.map g).map fun v => (v, f v)).argmax Prod.snd =
      ((xs.map fun x => (x, f (g x))).argmax Prod.snd).map (fun p => (g p.1, p.2)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons]
    rw [List.argmax_cons, List.argmax_cons]
    simp only [List.map_map, Function.comp_def] at ih ⊢
    rw [ih]
    cases (xs.map fun x => (x, f (g x))).argmax Prod.snd with
    | none => rfl
    | some c =>
      simp only [Option.map_some]
      split <;> rfl

theorem bestColumn_map {V W' S : Type*} [LinearOrder S] (g : V → W') (f : W' → S)
    (xs : List V) (x0 : V) :
    bestColumn (xs.map g) (g x0) f = g (bestColumn xs x0 (f ∘ g)) := by
  unfold bestColumn
  rw [argmax_map_snd]
  simp only [Function.comp_def]
  cases (xs.map fun x => (x, f (g x))).argmax Prod.snd <;> rfl

/-- The first maximizer of a score on `range N`, as checked by a native scan. -/
theorem bestColumn_range_eq_of_first {N : ℕ} (score : ℕ → ℕ) (a : ℕ) (ha : a < N)
    (hmax : ∀ i < N, score i ≤ score a ∧ (score i = score a → a ≤ i)) :
    bestColumn (List.range N) 0 score = a := by
  have hN : 0 < N := by omega
  rw [← selectorLocatorScanWinner_eq_bestColumn score N hN]
  obtain ⟨hb, hspec⟩ := selectorLocatorScanWinner_spec score N hN
  set b := selectorLocatorScanWinner score N
  have h1 := hspec a ha
  have h2 := hmax b hb
  have heq : score a = score b := le_antisymm h1.1 h2.1
  exact le_antisymm (h1.2 heq) (h2.2 heq.symm)

/-! ## Closed-form round score -/

section Round
variable (d W F : ℕ) (S : Fin F → Finset (Fin W)) (act : Fin F → Bool)

/-- Assigned list of row `i` after placing `v` in column `j`, latest first. -/
def locRowList (B : Matrix (Fin d) (Fin W) (ZMod 2)) (j : Fin W) (v : Fin d → ZMod 2)
    (i : Fin F) : List (Fin d → ZMod 2) :=
  (if j ∈ S i then [v] else []) ++
    ((((List.finRange W).take j.val).filter fun q => decide (q ∈ S i)).reverse.map B.col)

/-- Remaining positions of row `i` after round `j`. -/
def locRemain (j : Fin W) (i : Fin F) : ℕ :=
  (((List.finRange W).drop (j.val+1)).filter fun q => decide (q ∈ S i)).length

/-- One row's contribution, for `len` remaining rounds. -/
def locRoundTerm (L : List (Fin d → ZMod 2)) (r len : ℕ) : ℕ :=
  independentScoreNumerator 2 d L.length r (binaryIndependent L) <<< (d*len-d*r)

/-- Closed-form greedy score of candidate `v` at round `j`. -/
def locRoundScore (B : Matrix (Fin d) (Fin W) (ZMod 2)) (j : Fin W) (v : Fin d → ZMod 2) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => act i = true),
    locRoundTerm d (locRowList d W F S B j v i) (locRemain W F S j i) (W-1-j.val)

end Round

/-- The paired mask list of a pass. -/
def locPairMask {F W : ℕ} (S : Fin F → Finset (Fin W)) : List (Fin F → Bool × Bool) :=
  (List.finRange W).map fun q i => (decide (q ∈ S i), false)

theorem binaryIndependent_nil {d : ℕ} : binaryIndependent ([] : List (Fin d → ZMod 2)) = true := by
  simp [binaryIndependent]

/-- The greedy's score at round `j`, from a committed prefix that matches `B`, is the closed
form. -/
theorem locRoundScore_eq (d W F : ℕ) (S : Fin F → Finset (Fin W)) (act : Fin F → Bool)
    (B : Matrix (Fin d) (Fin W) (ZMod 2)) (j : Fin W) (v : Fin d → ZMod 2) (w : Fin 0 → ZMod 2) :
    binaryLocatorFamilyNumerator d 0 (Finset.univ.filter fun i => act i = true)
      ((locPairMask S).drop (j.val+1))
      (extendLocatorFamily ((locPairMask S)[j.val]'(by simp [locPairMask]))
        (v, w)
        (replayLocatorColumns ((locPairMask S).take j.val)
          (((List.finRange W).take j.val).map fun q => (B.col q, (0 : Fin 0 → ZMod 2)))
          (fun _ => ([], [])))) =
      locRoundScore d W F S act B j v := by
  unfold binaryLocatorFamilyNumerator locRoundScore
  apply Finset.sum_congr rfl
  intro i _
  have hmask : (locPairMask S).take j.val =
      ((List.finRange W).take j.val).map fun q i => (decide (q ∈ S i), false) := by
    simp [locPairMask, List.map_take]
  have hget : (locPairMask S)[j.val]'(by simp [locPairMask]) =
      fun i => (decide (j ∈ S i), false) := by
    simp [locPairMask]
  rw [hmask, hget]
  simp only [extendLocatorFamily, replayLocatorColumns_indexed, List.append_nil]
  have hr : ((((locPairMask S).drop (j.val+1)).map fun f => (f i).1).count true) =
      locRemain W F S j i := by
    simp [locPairMask, locRemain, List.map_drop, List.count_eq_countP,
      List.countP_eq_length_filter, Function.comp_def]
    rw [← List.map_drop, List.filter_map, List.length_map]
    rfl
  have hs : ((((locPairMask S).drop (j.val+1)).map fun f => (f i).2).count true) = 0 := by
    simp [locPairMask, List.map_drop, List.count_eq_countP, List.countP_eq_length_filter]
    intro h
    have := List.mem_of_mem_drop h
    simp at this
  have hlen : ((locPairMask S).drop (j.val+1)).length = W-1-j.val := by
    simp [locPairMask]; omega
  simp only [hr, hs, hlen]
  have hRow : (if decide (j ∈ S i) then v :: (((List.finRange W).take j.val).filter
      (fun q => decide (q ∈ S i))).reverse.map (fun q => (B.col q, (0 : Fin 0 → ZMod 2)).1)
      else (((List.finRange W).take j.val).filter
      (fun q => decide (q ∈ S i))).reverse.map (fun q => (B.col q, (0 : Fin 0 → ZMod 2)).1)) =
      locRowList d W F S B j v i := by
    unfold locRowList
    by_cases h : j ∈ S i <;> simp [h]
  have hRight : (if (false : Bool) = true then [w] else
      (((List.finRange W).take j.val).filter (fun q => (false : Bool))).reverse.map
        (fun q => (B.col q, (0 : Fin 0 → ZMod 2)).2)) = [] := by
    simp
  simp only [Bool.false_eq_true, ↓reduceIte, List.filter_false, List.reverse_nil, List.map_nil]
  rw [show (if decide (j ∈ S i) = true then v :: (((List.finRange W).take j.val).filter
      (fun q => decide (q ∈ S i))).reverse.map (fun q => (B.col q, (0 : Fin 0 → ZMod 2)).1)
      else (((List.finRange W).take j.val).filter
      (fun q => decide (q ∈ S i))).reverse.map (fun q => (B.col q, (0 : Fin 0 → ZMod 2)).1)) =
      locRowList d W F S B j v i from hRow]
  simp [locRoundTerm, independentScoreNumerator, binaryIndependent_nil]

open private singleBinaryMask from Submission.M8 in
/-- Round characterization of the pass: column `j` of the target is the first maximizer of the
closed-form round score, computed from any working matrix that agrees with the target on the
columns `< j`. -/
theorem locPassMatrix_col_eq (d W F : ℕ) (S : Fin F → Finset (Fin W)) (act : Fin F → Bool)
    (B : Matrix (Fin d) (Fin W) (ZMod 2)) (j : Fin W)
    (hB : ∀ q : Fin W, q.val < j.val → B.col q = (locPassMatrix d W F S act).col q)
    (a : ℕ) (ha : a < 2^d)
    (hmax : ∀ i < 2^d,
      locRoundScore d W F S act B j (locCandidate d i) ≤
          locRoundScore d W F S act B j (locCandidate d a) ∧
        (locRoundScore d W F S act B j (locCandidate d i) =
          locRoundScore d W F S act B j (locCandidate d a) → a ≤ i)) :
    (locPassMatrix d W F S act).col j = locCandidate d a := by
  set fam := Finset.univ.filter fun i : Fin F => act i = true with hfam
  set T := locPassMatrix d W F S act with hT
  let cands : List ((Fin d → ZMod 2) × (Fin 0 → ZMod 2)) :=
    (binaryColumnCandidates d).map fun v => (v, 0)
  let score := binaryLocatorFamilyNumerator d 0 fam
  let init : Fin F → List (Fin d → ZMod 2) × List (Fin 0 → ZMod 2) := fun _ => ([], [])
  have hmask : (singleBinaryMask S).map (fun m i => (m i, false)) = locPairMask S := by
    simp [singleBinaryMask, locPairMask, List.map_map, Function.comp_def]
  let cols := (chooseLocatorColumns cands (0, 0) score (locPairMask S) init).1
  have hcolsDef : (singleBinaryLocatorColumns d fam (singleBinaryMask S)).1 = cols := by
    unfold singleBinaryLocatorColumns
    rw [hmask]
  have hlen : cols.length = W := by
    simp [cols, chooseLocatorColumns_length, locPairMask]
  have hTcol (q : Fin W) : T.col q = (cols[q.val]'(by omega)).1 := by
    funext i
    change ((singleBinaryLocatorColumns d fam (singleBinaryMask S)).1.get _).1 i = _
    simp only [List.get_eq_getElem, Fin.val_cast, hcolsDef]
  have hjm : j.val < (locPairMask S).length := by simp [locPairMask]
  have hgreedy := selectorLocatorGreedyColumn_eq_bestColumn cands (0, 0) score (locPairMask S)
    init ⟨j.val, hjm⟩
  simp only [selectorLocatorAssignedPrefix_eq_replay] at hgreedy
  have htake : cols.take j.val =
      ((List.finRange W).take j.val).map fun q => (B.col q, (0 : Fin 0 → ZMod 2)) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro t h1 h2
      simp only [List.getElem_take, List.getElem_map, List.getElem_finRange]
      have ht : t < j.val := by simp at h2; omega
      have htW : t < W := by omega
      simp only [Fin.cast_mk]
      rw [hB ⟨t, htW⟩ ht, hTcol]
      exact Prod.ext rfl (Subsingleton.elim _ _)
  rw [htake] at hgreedy
  have hscore : (fun v : (Fin d → ZMod 2) × (Fin 0 → ZMod 2) =>
      score ((locPairMask S).drop (j.val+1))
        (extendLocatorFamily ((locPairMask S)[j.val]'hjm) v
          (replayLocatorColumns ((locPairMask S).take j.val)
            (((List.finRange W).take j.val).map fun q => (B.col q, (0 : Fin 0 → ZMod 2))) init))) =
      fun v => locRoundScore d W F S act B j v.1 := by
    funext v
    exact locRoundScore_eq d W F S act B j v.1 v.2
  rw [hscore] at hgreedy
  let g : ℕ → (Fin d → ZMod 2) × (Fin 0 → ZMod 2) := fun a => (locCandidate d a, 0)
  have hcands : cands = (List.range (2^d)).map g := by
    simp [cands, g, binaryColumnCandidates_eq_map, List.map_map, Function.comp_def]
  have h00 : ((0 : Fin d → ZMod 2), (0 : Fin 0 → ZMod 2)) = g 0 := by
    refine Prod.ext ?_ rfl
    funext t
    simp [g, locCandidate]
  have hbest : bestColumn cands (0, 0) (fun v => locRoundScore d W F S act B j v.1) = g a := by
    rw [hcands, h00, bestColumn_map]
    exact congrArg g (bestColumn_range_eq_of_first _ a ha hmax)
  rw [hbest] at hgreedy
  rw [hTcol j]
  exact congrArg Prod.fst hgreedy

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.locPassMatrix_col_eq

end

/-! ### merged from `FrontierP_Cover_Locators_Pass` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The generic native locator pass, and the left and right sub-phases

`LocPassProgram` is the interface of one native greedy pass over a loaded subset table. It
writes `locPassMatrix d W F S' A` row-major at `dst`, where `S' i = S i` or `(S i)ᶜ`
(flag `comp`). The active rows are all rows (`useAct = false`) or the rows flagged in `act`.

The left and right sub-phases of `FrontierP_Cover_Locators.lean` are two calls of this pass,
after the shared layout prelude `pcLayoutPre` (`FrontierP_Cover_Layout.lean`):

* left: `[M, W, cap, locTab, locAct, 0, 0, pcMatBase, locScr]`; the result is `Γ.1` by
  `pcΓ_fst_eq_pass`;
* right: `[k, W, cap, locTab, locAct, 1, 1, pcMatBase+M·W, locScr]`; the result is `Γ.2` by
  `pcΓ_snd_eq_pass`.

The native proof of the pass should be a column sweep. Round `j` scans the ranks `a < 2^d`
for the first maximizer of `locRoundScore … B j (locCandidate d a)` and writes the winner into
column `j` of `dst`. Correctness is `locPassMatrix_col_eq` (proved in
`FrontierP_Cover_Locators_Round.lean`), with `B` the partially written matrix at `dst`.

Time shape: `W` rounds × `2^d` candidates × `F` rows × `O(W^3)` (gather, elimination,
shifted bignum add of a cached numerator) gives `K·(W+1)^6·2^d·(F+1)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

/-- Subsets used by a pass: the table rows or their complements. -/
def locPassSubsets {W F : ℕ} (S : Fin F → Finset (Fin W)) (comp : Bool) : Fin F → Finset (Fin W) :=
  fun i => if comp then (S i)ᶜ else S i

/-- Native greedy pass. ABI `[d, W, F, tab, act, useAct, comp, dst, scr]`. -/
structure LocPassProgram where
  lib : ℕ → Program
  entry : ℕ
  K : ℕ
  depth : ℕ
  scratch : ℕ → ℕ → ℕ → ℕ
  scratch_le : ∀ d W F, scratch d W F ≤ K*((W+1)^3*(F+1))
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (dep d W F tab act dst scr : ℕ) (useAct comp : Bool)
      (S : Fin F → Finset (Fin W)) (A : Fin F → Bool) (mem : ℕ → ℤ) (live : Set ℤ),
    dep+depth < lim.depth → (lim.space : ℤ) ≤ lim.word →
    ((2^(W+1)*((W+1)^3*(F+1)) : ℕ) : ℤ) ≤ lim.word →
    scr+scratch d W F ≤ lim.space →
    d ≤ W → dst+d*W ≤ tab → tab+W*F ≤ act → act+F ≤ scr →
    (∀ (i : Fin F) (q : Fin W), mem (tab+i.val*W+q.val) = if q ∈ S i then 1 else 0) →
    oracleLightDenseSpan live tab (W*F) →
    (useAct = true → (∀ i : Fin F, mem (act+i.val) = if A i then 1 else 0) ∧
      oracleLightDenseSpan live act F) →
    (useAct = false → ∀ i, A i = true) →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ),
        t ≤ K*((W+1)^6*(2^d*(F+1))) ∧
        OracleNativeInitializedExec lim P dep body
          ⟨frame [(d : ℤ),W,F,tab,act,(useAct.toNat : ℤ),(comp.toNat : ℤ),dst,scr],mem⟩ out t
          live live' ∧
        (∀ (i : Fin d) (q : Fin W), out.mem (dst+i.val*W+q.val) =
          (((locPassMatrix d W F (locPassSubsets S comp) A) i q).val : ℤ)) ∧
        oracleLightDenseSpan live' dst (d*W) ∧
        ∀ z, (z < dst ∨ (dst+d*W ≤ z ∧ z < scr)) → out.mem z = mem z

/-! ## Parts -/

/-- (L-2a, XL) The native pass. Its column sweep uses `locPassMatrix_col_eq`. -/
theorem frontierPC_locPass : Nonempty LocPassProgram := by
  sorry

/-- (L-2b, M) Clock of the right pass, the larger of the two: `2^k·cap·W^6` against
`n^2 (log n)^2`, using `(s·p)^4 ≤ n`, `2^M ≤ 2·(s·p)^{1/2}`, `k ≤ 9.107M+1` and
`cap = C(W,M) ≤ (e·W/M)^M`. Margin: `2^{9.107}·27.5 ≈ 15150 < 2^16`. -/
theorem frontierPC_locPassClock : ∃ C : ℕ, ∀ (x : OracleInst) (hp : 0 < x.p),
    oracleLightPhysicalTrialFits 4 x.n x.s x.p →
    (pcW x hp+1)^6*(2^(outer x hp)*(pcCap x hp+1)) ≤
      C*(x.n^2*(Nat.log 2 x.n+1)^2+1) := by
  sorry

/-- (L-2c, M) The left sub-phase: layout prelude, then one pass with `d = M`, all rows active. -/
theorem frontierPC_locLeft_of_pass : Nonempty LocPassProgram → Nonempty LocLeftPhase := by
  sorry

/-- (L-2d, M) The right sub-phase: layout prelude, then one pass with `d = k` over the
complements, survivors active. Includes the dense span of `[pcMatBase, +W·W)`. -/
theorem frontierPC_locRight_of_pass : Nonempty LocPassProgram → Nonempty LocRightPhase := by
  sorry

theorem frontierPC_locLeft_done : type_of% @APSPResearch.Frontier.frontierPC_locLeft :=
  frontierPC_locLeft_of_pass frontierPC_locPass

theorem frontierPC_locRight_done : type_of% @APSPResearch.Frontier.frontierPC_locRight :=
  frontierPC_locRight_of_pass frontierPC_locPass

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierP_Cover_LocPass` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Sub-skeleton for `frontierPC_locPass`: the native greedy pass

This file fixes the native program `locPassLib` and its per-procedure specifications
(`Lp*Spec`, all with initialized runs, `IMeets`). The assembly `frontierPC_locPass_of_main`
turns the top-level specification into `LocPassProgram`. The specifications are discharged in
`FrontierP_Cover_LocPass_*.lean`; see `FRONTIER_LOCPASS.md` for the status.

## The program (offsets from the library base `b`)

| off | name      | ABI                                                   |
|-----|-----------|-------------------------------------------------------|
|  0  | main      | `[d,W,F,tab,act,useAct,comp,dst,scr]`                 |
|  1  | round     | `[d,W,F,tab,act,useAct,comp,dst,scr,j,n,pw]`          |
|  2  | score     | `[d,W,F,tab,act,useAct,comp,dst,scr,j,n,a]` → `hi`    |
|  3  | row       | `[d,W,tab,comp,dst,scr,j,n,i]` → carry                |
|  4  | cnt       | `[rb,comp,lo,hi]` → number of selected flags          |
|  5  | gather    | `[d,W,rb,comp,dst,j,V,A]`                             |
|  6  | term      | `[d,X,Y,n,a,r,shift]`                                 |
|  7  | mul       | `[X,Y,n,d,c]`: `X := X·(2^d-2^c)`                     |
|  8  | cand      | `[d,a,V]`: big-endian bits of `a`                     |
|  9  | shiftedAdd| existing `selectorLocatorShiftedScoreAddBody`         |
| 10  | add       | existing `selectorLocatorScoreAddBody`                |
| 11  | compare   | existing `selectorLocatorScoreCompareBody`            |
| 12  | fill      | `fillBody`                                            |
| 13  | copy      | `copyBody`                                            |
| 14  | rank      | existing `selectorLocatorPrefixRankBody`              |
| 15–20 | GoodBinary stage, pivot, maybeSwap, swap, eliminate, rowAdd |

Scores are binary bignums of `n = d·W+1` limbs plus a word-sized high part `hi` that collects
the carries. One row term is `independentScoreNumerator 2 d a r ok · 2^(d(W-1-j)-d r)`, computed
as `2^shift` multiplied by `2^d-2^(a+t)` for `t < r`, each multiplication being a run of shifted
additions (`2^d-2^c = Σ_{c ≤ s < d} 2^s`).

Scratch layout from `scr` (`n = d·W+1`):
`best = scr`, `V = scr+n` (`d` cells), `acc = scr+n+d`, `X = acc+n`, `Y = X+n`,
`A = Y+n` (`d·d` cells), `SW = A+d·d` (`d` cells); total `4n+2d+d·d`.
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate

noncomputable section

/-! ## The program -/

/-- main `[d0,W1,F2,tab3,act4,useAct5,comp6,dst7,scr8]`. -/
def lpMainBody (b : ℕ) : Stmt :=
  .set 9 (v 0 *' v 1 +' k 1) ;;
  .set 10 (k 1) ;;
  .for 11 (v 0) (.set 10 (v 10 +' v 10)) ;;
  .call (b+12) [v 8, v 9, k 0] 13 ;;
  .for 12 (v 1) (.call (b+1) [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 12, v 9, v 10] 13) ;;
  .set 0 (k 0)

/-- round `[d0,W1,F2,tab3,act4,useAct5,comp6,dst7,scr8,j9,n10,pw11]`. -/
def lpRoundBody (b : ℕ) : Stmt :=
  .set 12 (k 0) ;;
  .set 13 (k 0) ;;
  .for 14 (v 11) (
    .call (b+2) [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 14] 15 ;;
    .set 16 (k 0) ;;
    .ite (v 14 =' k 0) (.set 16 (k 1))
      (.ite (v 12 <' v 15) (.set 16 (k 1))
        (.ite (v 15 =' v 12)
          (.call (b+11) [v 8, v 8 +' v 10 +' v 0, v 10] 17 ;;
            .ite (v 17 <' k 0) (.set 16 (k 1)) .skip)
          .skip)) ;;
    .ite (v 16 =' k 1)
      (.call (b+13) [v 8 +' v 10 +' v 0, v 8, v 10] 17 ;; .set 12 (v 15) ;; .set 13 (v 14))
      .skip) ;;
  .call (b+8) [v 0, v 13, v 8 +' v 10] 17 ;;
  .for 18 (v 0) (.store (v 7 +' v 18 *' v 1 +' v 9) (M (v 8 +' v 10 +' v 18))) ;;
  .set 0 (k 0)

/-- score `[d0,W1,F2,tab3,act4,useAct5,comp6,dst7,scr8,j9,n10,a11]`, returns `hi`. -/
def lpScoreBody (b : ℕ) : Stmt :=
  .call (b+8) [v 0, v 11, v 8 +' v 10] 12 ;;
  .call (b+12) [v 8 +' v 10 +' v 0, v 10, k 0] 12 ;;
  .set 13 (k 0) ;;
  .for 14 (v 2) (
    .set 15 (k 1) ;;
    .ite (v 5 =' k 1) (.set 15 (M (v 4 +' v 14))) .skip ;;
    .ite (v 15 =' k 1)
      (.call (b+3) [v 0, v 1, v 3, v 6, v 7, v 8, v 9, v 10, v 14] 16 ;; .set 13 (v 13 +' v 16))
      .skip) ;;
  .set 0 (v 13)

/-- row `[d0,W1,tab2,comp3,dst4,scr5,j6,n7,i8]`, returns the carry of the accumulation. -/
def lpRowBody (b : ℕ) : Stmt :=
  .set 9 (v 2 +' v 8 *' v 1) ;;
  .call (b+4) [v 9, v 3, v 6, v 6 +' k 1] 10 ;;
  .call (b+4) [v 9, v 3, k 0, v 6] 11 ;;
  .call (b+4) [v 9, v 3, v 6 +' k 1, v 1] 12 ;;
  .set 13 (v 10 +' v 11) ;;
  .ite (v 0 <' v 13 +' v 12) (.set 0 (k 0))
    (.call (b+5) [v 0, v 1, v 9, v 3, v 4, v 6, v 5 +' v 7, v 5 +' k 4 *' v 7 +' v 0] 14 ;;
      .call (b+14) [v 5 +' k 4 *' v 7 +' v 0, v 0, v 5 +' k 4 *' v 7 +' v 0 +' v 0 *' v 0,
        v 13] 15 ;;
      .ite (v 15 =' k 1)
        (.call (b+6) [v 0, v 5 +' k 2 *' v 7 +' v 0, v 5 +' k 3 *' v 7 +' v 0, v 7, v 13, v 12,
            v 0 *' (v 1 -' k 1 -' v 6) -' v 0 *' v 12] 14 ;;
          .call (b+10) [v 5 +' v 7 +' v 0, v 5 +' k 2 *' v 7 +' v 0, v 7] 0)
        (.set 0 (k 0)))

/-- cnt `[rb0,comp1,lo2,hi3]`: the number of `q ∈ [lo,hi)` whose flag, complemented when
`comp = 1`, is set. -/
def lpCntBody : Stmt :=
  .set 4 (k 0) ;;
  .for 5 (v 3 -' v 2) (
    .set 6 (M (v 0 +' v 2 +' v 5)) ;;
    .ite (v 1 =' k 1) (.set 6 (k 1 -' v 6)) .skip ;;
    .set 4 (v 4 +' v 6)) ;;
  .set 0 (v 4)

/-- gather `[d0,W1,rb2,comp3,dst4,j5,V6,A7]`: loads the assigned list of the row as the first
columns of the `d×d` matrix at `A` (zero elsewhere). -/
def lpGatherBody (b : ℕ) : Stmt :=
  .call (b+12) [v 7, v 0 *' v 0, k 0] 8 ;;
  .set 9 (k 0) ;;
  .set 10 (M (v 2 +' v 5)) ;;
  .ite (v 3 =' k 1) (.set 10 (k 1 -' v 10)) .skip ;;
  .ite (v 10 =' k 1)
    (.for 11 (v 0) (.store (v 7 +' v 11 *' v 0) (M (v 6 +' v 11))) ;; .set 9 (k 1))
    .skip ;;
  .for 12 (v 5) (
    .set 13 (v 5 -' k 1 -' v 12) ;;
    .set 10 (M (v 2 +' v 13)) ;;
    .ite (v 3 =' k 1) (.set 10 (k 1 -' v 10)) .skip ;;
    .ite (v 10 =' k 1)
      (.for 11 (v 0) (.store (v 7 +' v 11 *' v 0 +' v 9) (M (v 4 +' v 11 *' v 1 +' v 13))) ;;
        .set 9 (v 9 +' k 1))
      .skip) ;;
  .set 0 (k 0)

/-- term `[d0,X1,Y2,n3,a4,r5,shift6]`: `X := 2^shift · ∏_{t<r} (2^d-2^(a+t))`. -/
def lpTermBody (b : ℕ) : Stmt :=
  .call (b+12) [v 1, v 3, k 0] 7 ;;
  .store (v 1 +' v 6) (k 1) ;;
  .for 8 (v 5) (.call (b+7) [v 1, v 2, v 3, v 0, v 4 +' v 8] 7) ;;
  .set 0 (k 0)

/-- mul `[X0,Y1,n2,d3,c4]`: `X := X·(2^d-2^c)`, through `Y`. -/
def lpMulBody (b : ℕ) : Stmt :=
  .call (b+12) [v 1, v 2, k 0] 5 ;;
  .for 6 (v 3 -' v 4) (.call (b+9) [v 1, v 0, v 2, v 4 +' v 6] 5) ;;
  .call (b+13) [v 1, v 0, v 2] 5 ;;
  .set 0 (k 0)

/-- cand `[d0,a1,V2]`: `V[t] := bit (d-1-t) of a`. -/
def lpCandBody : Stmt :=
  .set 3 (v 1) ;;
  .for 4 (v 0) (
    .set 5 (k 1) ;;
    .for 6 (v 0 -' k 1 -' v 4) (.set 5 (v 5 +' v 5)) ;;
    .ite (v 3 <' v 5) (.store (v 2 +' v 4) (k 0))
      (.store (v 2 +' v 4) (k 1) ;; .set 3 (v 3 -' v 5))) ;;
  .set 0 (k 0)

/-- The library of the pass. -/
def locPassLib (b : ℕ) : Program :=
  [lpMainBody b, lpRoundBody b, lpScoreBody b, lpRowBody b, lpCntBody, lpGatherBody b,
    lpTermBody b, lpMulBody b, lpCandBody,
    selectorLocatorShiftedScoreAddBody (b+10), selectorLocatorScoreAddBody,
    selectorLocatorScoreCompareBody, fillBody, copyBody,
    selectorLocatorPrefixRankBody (b+15),
    selectorGoodBinaryStageBody (b+16) (b+17) (b+19), selectorGoodBinaryPivotBody,
    selectorGoodBinaryMaybeSwapBody (b+18), selectorGoodBinarySwapBody (b+13),
    selectorGoodBinaryEliminateBody (b+20), selectorGoodBinaryRowAddBody]

theorem locPassLib_length (b : ℕ) : (locPassLib b).length = 21 := rfl

/-- Reading the installed library. -/
theorem locPassLib_at {P : Program} {b : ℕ} (h : Installed P b (locPassLib b)) (i : ℕ)
    (hi : i < 21) : P[b+i]? = (locPassLib b)[i]? :=
  h i (by rw [locPassLib_length]; exact hi)

/-! ## Mathematical side -/

/-- Number of limbs of a score. -/
def lpLimbs (d W : ℕ) : ℕ := d*W+1

/-- Scratch length. -/
def lpScratchLen (d W : ℕ) : ℕ := 4*lpLimbs d W+2*d+d*d

/-- `x` in binary, little-endian, in the `len` cells from `base`. -/
def BnHolds (μ : ℕ → ℤ) (base len x : ℕ) : Prop :=
  x < 2^len ∧ ∀ t < len, μ (base+t) = ((x / 2^t % 2 : ℕ) : ℤ)

/-- The candidate of rank `a`, as stored by `cand`. -/
def CandHolds (μ : ℕ → ℤ) (V d a : ℕ) : Prop :=
  ∀ t < d, μ (V+t) = ((a / 2^(d-1-t) % 2 : ℕ) : ℤ)

/-- The subset table, row-major, one flag per position. -/
def TabHolds {W F : ℕ} (μ : ℕ → ℤ) (tab : ℕ) (S : Fin F → Finset (Fin W)) : Prop :=
  ∀ (i : Fin F) (q : Fin W), μ (tab+i.val*W+q.val) = if q ∈ S i then 1 else 0

/-- The columns `< j` of the output hold `T`. -/
def MatPrefix {d W : ℕ} (μ : ℕ → ℤ) (dst : ℕ) (T : Matrix (Fin d) (Fin W) (ZMod 2)) (j : ℕ) :
    Prop :=
  ∀ (t : Fin d) (q : Fin W), q.val < j → μ (dst+t.val*W+q.val) = ((T t q).val : ℤ)

/-- The cells of the columns `< j` of the output are live. -/
def MatLive (r : Set ℤ) (dst d W j : ℕ) : Prop :=
  ∀ t < d, ∀ q < j, ((dst+t*W+q : ℕ) : ℤ) ∈ r

/-- The target of the pass. -/
abbrev lpTarget (d W F : ℕ) (S : Fin F → Finset (Fin W)) (comp : Bool) (A : Fin F → Bool) :
    Matrix (Fin d) (Fin W) (ZMod 2) :=
  locPassMatrix d W F (locPassSubsets S comp) A

/-- One row term of round `j` for the candidate of rank `a`. -/
def lpRowTerm (d W F : ℕ) (S' : Fin F → Finset (Fin W)) (T : Matrix (Fin d) (Fin W) (ZMod 2))
    (j : Fin W) (a : ℕ) (i : Fin F) : ℕ :=
  locRoundTerm d (locRowList d W F S' T j (locCandidate d a) i) (locRemain W F S' j i)
    (W-1-j.val)

/-! ## Specifications of the parts

Each specification holds for any installation of `locPassLib` and any depth with enough room
for the nested calls. The live set grows (`r ⊆ r'`). -/

/-- (cand) -/
def LpCandSpec : Prop :=
  ∃ K : ℕ, ∀ (lim : Limits) (P : Program) (b : ℕ), Installed P b (locPassLib b) →
    ∀ (dep d a V : ℕ) (μ : ℕ → ℤ) (r : Set ℤ),
    (lim.space : ℤ) ≤ lim.word → ((2^d : ℕ) : ℤ) ≤ lim.word → a < 2^d → V+d ≤ lim.space →
    IMeets lim P (b+8) dep [(d : ℤ), a, V] μ r (K*(d+1)^2) fun _ μ' r' =>
      CandHolds μ' V d a ∧ SameOutside μ μ' V d ∧ r ⊆ r' ∧ oracleLightDenseSpan r' V d

/-- (cnt) -/
def LpCntSpec : Prop :=
  ∃ K : ℕ, ∀ (lim : Limits) (P : Program) (b : ℕ), Installed P b (locPassLib b) →
    ∀ (dep rb lo hi : ℕ) (comp : Bool) (f : ℕ → Bool) (μ : ℕ → ℤ) (r : Set ℤ),
    (lim.space : ℤ) ≤ lim.word → 1 ≤ lim.word → lo ≤ hi → rb+hi ≤ lim.space →
    (∀ q, lo ≤ q → q < hi → μ (rb+q) = if f q then 1 else 0) →
    (∀ q, lo ≤ q → q < hi → ((rb+q : ℕ) : ℤ) ∈ r) →
    IMeets lim P (b+4) dep [(rb : ℤ), (comp.toNat : ℤ), lo, hi] μ r (K*(hi-lo+1))
      fun ret μ' r' => ret = (((Finset.Ico lo hi).filter fun q => xor (f q) comp = true).card : ℤ) ∧
        μ' = μ ∧ r ⊆ r'

/-- The assigned list of row `i` in round `j` (`locRowList`). -/
abbrev lpList (d W F : ℕ) (S' : Fin F → Finset (Fin W)) (T : Matrix (Fin d) (Fin W) (ZMod 2))
    (j : Fin W) (a : ℕ) (i : Fin F) : List (Fin d → ZMod 2) :=
  locRowList d W F S' T j (locCandidate d a) i

/-- The square matrix loaded by `gather`: the list as first columns, zero elsewhere. -/
def lpGatherMatrix {d : ℕ} (L : List (Fin d → ZMod 2)) : Matrix (Fin d) (Fin d) (ZMod 2) :=
  fun t c => if h : c.val < L.length then L[c.val] t else 0

/-- (gather) -/
def LpGatherSpec : Prop :=
  ∃ K : ℕ, ∀ (lim : Limits) (P : Program) (b : ℕ), Installed P b (locPassLib b) →
    ∀ (dep d W F tab dst V A : ℕ) (comp : Bool) (S : Fin F → Finset (Fin W))
      (T : Matrix (Fin d) (Fin W) (ZMod 2)) (j : Fin W) (a : ℕ) (i : Fin F)
      (μ : ℕ → ℤ) (r : Set ℤ),
    dep+1 < lim.depth → (lim.space : ℤ) ≤ lim.word → 1 ≤ lim.word → d ≤ W → a < 2^d →
    dst+d*W ≤ tab → tab+W*F ≤ V → V+d ≤ A → A+d*d ≤ lim.space →
    TabHolds μ tab S → oracleLightDenseSpan r tab (W*F) →
    MatPrefix μ dst T j.val → MatLive r dst d W j.val →
    CandHolds μ V d a → oracleLightDenseSpan r V d →
    (lpList d W F (locPassSubsets S comp) T j a i).length ≤ d →
    IMeets lim P (b+5) dep [(d : ℤ), W, tab+i.val*W, (comp.toNat : ℤ), dst, j.val, V, A] μ r
      (K*(W+1)^2) fun _ μ' r' =>
      SelectorGoodBinaryMatrixLoaded μ' A
          (lpGatherMatrix (lpList d W F (locPassSubsets S comp) T j a i)) ∧
        SameOutside μ μ' A (d*d) ∧ r ⊆ r' ∧ oracleLightDenseSpan r' A (d*d)

open Classical in
/-- (rank) the existing prefix-rank test, with initialized runs. -/
def LpRankSpec : Prop :=
  ∃ K : ℕ, ∀ (lim : Limits) (P : Program) (b : ℕ), Installed P b (locPassLib b) →
    ∀ (dep A n SW count : ℕ) (Am : Matrix (Fin n) (Fin n) (ZMod 2)) (μ : ℕ → ℤ) (r : Set ℤ),
    dep+4 < lim.depth → (lim.space : ℤ) ≤ lim.word → 1 ≤ lim.word →
    count ≤ n → A+n*n ≤ SW → SW+n ≤ lim.space →
    SelectorGoodBinaryMatrixLoaded μ A Am → oracleLightDenseSpan r A (n*n) →
    IMeets lim P (b+14) dep [(A : ℤ), n, SW, count] μ r (K*(n+1)^3) fun ret μ' r' =>
      ret = (if SelectorLocatorPrefixIndependent Am count then 1 else 0) ∧
      (∀ z, (z < A ∨ SW+n ≤ z) → μ' z = μ z) ∧ r ⊆ r'

/-- (term) -/
def LpTermSpec : Prop :=
  ∃ K : ℕ, ∀ (lim : Limits) (P : Program) (b : ℕ), Installed P b (locPassLib b) →
    ∀ (dep d X Y n a r shift : ℕ) (μ : ℕ → ℤ) (live : Set ℤ),
    dep+4 < lim.depth → (lim.space : ℤ) ≤ lim.word → 3 ≤ lim.word →
    a+r ≤ d → shift+d*r < n → X+n ≤ Y → Y+n ≤ lim.space →
    IMeets lim P (b+6) dep [(d : ℤ), X, Y, n, a, r, shift] μ live (K*((d+1)*(r+1)*(n+1)))
      fun _ μ' live' =>
        BnHolds μ' X n (independentScoreNumerator 2 d a r true*2^shift) ∧
        (∀ z, (z < X ∨ Y+n ≤ z) → μ' z = μ z) ∧ live ⊆ live' ∧
        oracleLightDenseSpan live' X n

/-- (row) -/
def LpRowSpec : Prop :=
  ∃ K : ℕ, ∀ (lim : Limits) (P : Program) (b : ℕ), Installed P b (locPassLib b) →
    ∀ (dep d W F tab dst scr : ℕ) (comp : Bool) (S : Fin F → Finset (Fin W))
      (j : Fin W) (a z : ℕ) (Aflag : Fin F → Bool) (i : Fin F) (μ : ℕ → ℤ) (r : Set ℤ),
    dep+8 < lim.depth → (lim.space : ℤ) ≤ lim.word →
    ((2^(W+1)*((W+1)^3*(F+1)) : ℕ) : ℤ) ≤ lim.word →
    d ≤ W → a < 2^d → dst+d*W ≤ tab → tab+W*F ≤ scr → scr+lpScratchLen d W ≤ lim.space →
    TabHolds μ tab S → oracleLightDenseSpan r tab (W*F) →
    MatPrefix μ dst (lpTarget d W F S comp Aflag) j.val → MatLive r dst d W j.val →
    CandHolds μ (scr+lpLimbs d W) d a → oracleLightDenseSpan r (scr+lpLimbs d W) d →
    BnHolds μ (scr+lpLimbs d W+d) (lpLimbs d W) z →
    oracleLightDenseSpan r (scr+lpLimbs d W+d) (lpLimbs d W) →
    IMeets lim P (b+3) dep [(d : ℤ), W, tab, (comp.toNat : ℤ), dst, scr, j.val, lpLimbs d W, i.val]
      μ r (K*((W+1)^2*(lpLimbs d W+1)))
      fun ret μ' r' => ∃ c z' : ℕ, ret = c ∧ c ≤ 1 ∧
        BnHolds μ' (scr+lpLimbs d W+d) (lpLimbs d W) z' ∧
        z'+2^(lpLimbs d W)*c =
          z+lpRowTerm d W F (locPassSubsets S comp) (lpTarget d W F S comp Aflag) j a i ∧
        (∀ x, (x < scr+lpLimbs d W+d ∨ scr+lpScratchLen d W ≤ x) → μ' x = μ x) ∧ r ⊆ r'

/-- (score) -/
def LpScoreSpec : Prop :=
  ∃ K : ℕ, ∀ (lim : Limits) (P : Program) (b : ℕ), Installed P b (locPassLib b) →
    ∀ (dep d W F tab act dst scr : ℕ) (useAct comp : Bool) (S : Fin F → Finset (Fin W))
      (Aflag : Fin F → Bool) (j : Fin W) (a : ℕ) (μ : ℕ → ℤ) (r : Set ℤ),
    dep+9 < lim.depth → (lim.space : ℤ) ≤ lim.word →
    ((2^(W+1)*((W+1)^3*(F+1)) : ℕ) : ℤ) ≤ lim.word →
    d ≤ W → a < 2^d → dst+d*W ≤ tab → tab+W*F ≤ act → act+F ≤ scr →
    scr+lpScratchLen d W ≤ lim.space →
    TabHolds μ tab S → oracleLightDenseSpan r tab (W*F) →
    (useAct = true → (∀ i : Fin F, μ (act+i.val) = if Aflag i then 1 else 0) ∧
      oracleLightDenseSpan r act F) →
    (useAct = false → ∀ i, Aflag i = true) →
    MatPrefix μ dst (lpTarget d W F S comp Aflag) j.val → MatLive r dst d W j.val →
    IMeets lim P (b+2) dep [(d : ℤ), W, F, tab, act, (useAct.toNat : ℤ), (comp.toNat : ℤ), dst,
        scr, j.val, lpLimbs d W, a] μ r (K*((F+1)*((W+1)^2*(lpLimbs d W+1))))
      fun ret μ' r' => ∃ hi z : ℕ, ret = hi ∧
        BnHolds μ' (scr+lpLimbs d W+d) (lpLimbs d W) z ∧
        hi*2^(lpLimbs d W)+z = locRoundScore d W F (locPassSubsets S comp) Aflag
          (lpTarget d W F S comp Aflag) j (locCandidate d a) ∧
        (∀ x, (x < scr+lpLimbs d W ∨ scr+lpScratchLen d W ≤ x) → μ' x = μ x) ∧ r ⊆ r' ∧
        oracleLightDenseSpan r' (scr+lpLimbs d W) (d+lpLimbs d W)

/-- (round) -/
def LpRoundSpec : Prop :=
  ∃ K : ℕ, ∀ (lim : Limits) (P : Program) (b : ℕ), Installed P b (locPassLib b) →
    ∀ (dep d W F tab act dst scr : ℕ) (useAct comp : Bool) (S : Fin F → Finset (Fin W))
      (Aflag : Fin F → Bool) (j : Fin W) (μ : ℕ → ℤ) (r : Set ℤ),
    dep+10 < lim.depth → (lim.space : ℤ) ≤ lim.word →
    ((2^(W+1)*((W+1)^3*(F+1)) : ℕ) : ℤ) ≤ lim.word →
    d ≤ W → dst+d*W ≤ tab → tab+W*F ≤ act → act+F ≤ scr →
    scr+lpScratchLen d W ≤ lim.space →
    TabHolds μ tab S → oracleLightDenseSpan r tab (W*F) →
    (useAct = true → (∀ i : Fin F, μ (act+i.val) = if Aflag i then 1 else 0) ∧
      oracleLightDenseSpan r act F) →
    (useAct = false → ∀ i, Aflag i = true) →
    MatPrefix μ dst (lpTarget d W F S comp Aflag) j.val → MatLive r dst d W j.val →
    oracleLightDenseSpan r scr (lpLimbs d W) →
    IMeets lim P (b+1) dep [(d : ℤ), W, F, tab, act, (useAct.toNat : ℤ), (comp.toNat : ℤ), dst,
        scr, j.val, lpLimbs d W, ((2^d : ℕ) : ℤ)] μ r
      (K*(2^d*((F+1)*((W+1)^2*(lpLimbs d W+1)))))
      fun _ μ' r' =>
        MatPrefix μ' dst (lpTarget d W F S comp Aflag) (j.val+1) ∧
        MatLive r' dst d W (j.val+1) ∧
        (∀ x, (x < dst ∨ (dst+d*W ≤ x ∧ x < scr) ∨ scr+lpScratchLen d W ≤ x) → μ' x = μ x) ∧
        r ⊆ r'

/-- (main) the whole pass, in the shape of `LocPassProgram.spec`. -/
def LpMainSpec : Prop :=
  ∃ K : ℕ, ∀ (lim : Limits) (P : Program) (b : ℕ), Installed P b (locPassLib b) →
    ∀ (dep d W F tab act dst scr : ℕ) (useAct comp : Bool) (S : Fin F → Finset (Fin W))
      (A : Fin F → Bool) (mem : ℕ → ℤ) (live : Set ℤ),
    dep+11 < lim.depth → (lim.space : ℤ) ≤ lim.word →
    ((2^(W+1)*((W+1)^3*(F+1)) : ℕ) : ℤ) ≤ lim.word →
    scr+lpScratchLen d W ≤ lim.space →
    d ≤ W → dst+d*W ≤ tab → tab+W*F ≤ act → act+F ≤ scr →
    TabHolds mem tab S → oracleLightDenseSpan live tab (W*F) →
    (useAct = true → (∀ i : Fin F, mem (act+i.val) = if A i then 1 else 0) ∧
      oracleLightDenseSpan live act F) →
    (useAct = false → ∀ i, A i = true) →
    IMeets lim P b dep [(d : ℤ), W, F, tab, act, (useAct.toNat : ℤ), (comp.toNat : ℤ), dst, scr]
      mem live (K*((W+1)^6*(2^d*(F+1)))) fun _ μ' live' =>
        (∀ (i : Fin d) (q : Fin W), μ' (dst+i.val*W+q.val) =
          (((locPassMatrix d W F (locPassSubsets S comp) A) i q).val : ℤ)) ∧
        oracleLightDenseSpan live' dst (d*W) ∧
        ∀ z, (z < dst ∨ (dst+d*W ≤ z ∧ z < scr)) → μ' z = mem z

/-! ## Assembly -/

theorem lpScratchLen_le (d W : ℕ) (hd : d ≤ W) : lpScratchLen d W ≤ 8*(W+1)^2 := by
  unfold lpScratchLen lpLimbs
  have h1 : d*W ≤ W*W := Nat.mul_le_mul_right W hd
  have h2 : d*d ≤ W*W := Nat.mul_le_mul hd hd
  nlinarith

/-- The pass from the top-level specification. -/
theorem frontierPC_locPass_of_main (h : LpMainSpec) : Nonempty LocPassProgram := by
  obtain ⟨K, hK⟩ := h
  refine ⟨{
    lib := locPassLib
    entry := 0
    K := K+8
    depth := 12
    scratch := fun d W _ => lpScratchLen (min d W) W
    scratch_le := ?_
    spec := ?_ }⟩
  · intro d W F
    have h1 := lpScratchLen_le (min d W) W (min_le_right _ _)
    have h2 : (W+1)^2 ≤ (W+1)^3*(F+1) := by
      calc (W+1)^2 ≤ (W+1)^3 := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ (W+1)^3*(F+1) := Nat.le_mul_of_pos_right _ (by omega)
    calc lpScratchLen (min d W) W ≤ 8*(W+1)^2 := h1
      _ ≤ (K+8)*((W+1)^3*(F+1)) := Nat.mul_le_mul (by omega) h2
  · intro base P hInst lim dep d W F tab act dst scr useAct comp S A mem live hDep hSpace hWord
      hScr hdW hDst hTab hAct hMem hLive hUse hAll
    have hmin : min d W = d := min_eq_left hdW
    rw [hmin] at hScr
    obtain ⟨body, hb, out, t, live', hExec, ht, hPost⟩ :=
      hK lim P base hInst dep d W F tab act dst scr useAct comp S A mem live (by omega) hSpace
        hWord hScr hdW hDst hTab hAct hMem hLive hUse hAll
    refine ⟨body, by simpa using hb, out, t, live', ?_, hExec, hPost⟩
    calc t ≤ K*((W+1)^6*(2^d*(F+1))) := ht
      _ ≤ (K+8)*((W+1)^6*(2^d*(F+1))) := Nat.mul_le_mul_right _ (by omega)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierP_Cover_Locators_Clock` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Clock of the locator passes

`frontierPC_locPassClock_done`: `(W+1)^6·2^k·(cap+1) ≤ C·(n^2 (log n+1)^2+1)`.

The proof is all in `ℕ`.
* Binomial term: `C(W,M)·8^k ≤ 9^W`, from `(8+1)^W`.
* `5W ≤ 51M+5` (from the ceiling) and `9^51 ≤ 2^162` give `4·9^W ≤ 9·4096^M·4^W`.
* Together: `4·C(W,M)·2^k ≤ 9·16384^M`.
* Polynomial factor: `(M+1)^6 ≤ 729·4^M`.
* Alphabet: `65536^M ≤ 65536·n^2`, from `4^(M-1) < s·p` and `(s·p)^4 ≤ n`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

theorem locClock_binom (W M : ℕ) (h : M ≤ W) : W.choose M*8^(W-M) ≤ 9^W := by
  have hsum := (add_pow (8 : ℕ) 1 W)
  simp only [one_pow, mul_one] at hsum
  have hterm : 8^(W-M)*W.choose (W-M) ≤ ∑ m ∈ Finset.range (W+1), 8^m*W.choose m :=
    Finset.single_le_sum (f := fun m => 8^m*W.choose m) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))
  rw [Nat.choose_symm h] at hterm
  calc W.choose M*8^(W-M) = 8^(W-M)*W.choose M := Nat.mul_comm _ _
    _ ≤ _ := hterm
    _ = 9^W := by rw [hsum]; simp

theorem locClock_poly (M : ℕ) : (M+1)^6 ≤ 729*4^M := by
  have hu : M/3+1 ≤ 2^(M/3) := Nat.lt_two_pow_self
  have h1 : M+1 ≤ 3*2^(M/3) := by omega
  calc (M+1)^6 ≤ (3*2^(M/3))^6 := Nat.pow_le_pow_left h1 6
    _ = 729*2^(6*(M/3)) := by rw [mul_pow, ← pow_mul]; ring_nf
    _ ≤ 729*2^(2*M) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ = 729*4^M := by rw [pow_mul]; norm_num

theorem locClock_ratio (W M : ℕ) (h5 : 5*W ≤ 51*M+5) : 4*9^W ≤ 9*4096^M*4^W := by
  -- (4·9^W)^5 ≤ (9·4096^M·4^W)^5
  apply (Nat.pow_le_pow_iff_left (n := 5) (by norm_num)).mp
  obtain ⟨e, he⟩ : ∃ e, 51*M+5 = 5*W+e := ⟨51*M+5-5*W, by omega⟩
  have key : 9^(5*W)*4^(51*M+5) ≤ 9^(51*M+5)*4^(5*W) := by
    rw [he, pow_add, pow_add]
    have : 4^e ≤ 9^e := Nat.pow_le_pow_left (by norm_num) e
    calc 9^(5*W)*(4^(5*W)*4^e) = 9^(5*W)*4^(5*W)*4^e := by ring
      _ ≤ 9^(5*W)*4^(5*W)*9^e := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  have h51 : (9:ℕ)^51 ≤ 2^162 := by norm_num
  have hA : 9^(51*M+5) ≤ 9^5*2^(162*M) := by
    rw [pow_add, pow_mul, pow_mul, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h51 M)
  have hB : 4^(51*M+5) = 4^5*2^(102*M) := by
    rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  have hC : 9^(5*W)*(4^5*2^(102*M)) ≤ 9^5*2^(162*M)*4^(5*W) := by
    rw [← hB]; exact key.trans (Nat.mul_le_mul_right _ hA)
  have hsplit : 2^(162*M) = 2^(60*M)*2^(102*M) := by rw [← pow_add]; ring_nf
  have hpos : 0 < 2^(102*M) := by positivity
  have hD : 9^(5*W)*4^5 ≤ 9^5*2^(60*M)*4^(5*W) := by
    rw [hsplit] at hC
    have : 9^(5*W)*4^5*2^(102*M) ≤ 9^5*2^(60*M)*4^(5*W)*2^(102*M) := by
      calc 9^(5*W)*4^5*2^(102*M) = 9^(5*W)*(4^5*2^(102*M)) := by ring
        _ ≤ 9^5*(2^(60*M)*2^(102*M))*4^(5*W) := hC
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right this hpos
  calc (4*9^W)^5 = 9^(5*W)*4^5 := by rw [mul_pow, ← pow_mul]; ring_nf
    _ ≤ 9^5*2^(60*M)*4^(5*W) := hD
    _ = (9*4096^M*4^W)^5 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show (4096:ℕ) = 2^12 by norm_num, ← pow_mul]
      ring_nf

theorem locClock_alphabet {n s p : ℕ} (hn : 0 < n) (hFit : (s*p)^4 ≤ n) :
    65536^(Nat.clog 4 (s*p)) ≤ 65536*n^2 := by
  set M := Nat.clog 4 (s*p) with hM
  rcases Nat.eq_zero_or_pos M with h0 | hpos
  · rw [h0]; have : 1 ≤ n^2 := Nat.one_le_pow _ _ hn; omega
  · have hlt : 4^(M-1) < s*p := Nat.pow_pred_clog_lt_self (by norm_num) (by
      by_contra hle
      push Not at hle
      have : M = 0 := Nat.clog_of_right_le_one hle 4
      omega)
    have h8 : (4^(M-1))^8 ≤ ((s*p)^4)^2 := by
      calc (4^(M-1))^8 ≤ (s*p)^8 := Nat.pow_le_pow_left hlt.le 8
        _ = ((s*p)^4)^2 := by ring
    calc 65536^M = 65536*(4^(M-1))^8 := by
          obtain ⟨t, ht⟩ : ∃ t, M = t+1 := ⟨M-1, by omega⟩
          rw [ht, Nat.add_sub_cancel, pow_succ, ← pow_mul,
            show (65536:ℕ)^t = (4^8)^t by norm_num, ← pow_mul]
          ring
      _ ≤ 65536*((s*p)^4)^2 := Nat.mul_le_mul_left _ h8
      _ ≤ 65536*n^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hFit 2)

theorem frontierPC_locPassClock_done : type_of% @APSPResearch.Frontier.frontierPC_locPassClock := by
  refine ⟨2*12^6*729*9*65536, fun x hp hFit => ?_⟩
  have hn : 0 < x.n := by have := hFit.1; omega
  have hMl : mid x hp = Nat.clog 4 (x.s*x.p) := rfl
  obtain ⟨hTiff, hT11, hMT⟩ := param_ceil_facts (mid x hp) _ rfl
  set M := mid x hp with hMdef
  set T := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ with hTdef
  have hOut : outer x hp = T-M := rfl
  have hW : pcW x hp = T := by
    change M+outer x hp = T; rw [hOut]; omega
  have h5 : 5*T ≤ 51*M+5 := by
    rcases Nat.eq_zero_or_pos T with h | h
    · omega
    · have := (hTiff (T-1)).mp (by omega); omega
  have hcapPos : 1 ≤ pcCap x hp := by
    change 1 ≤ (pcW x hp).choose M
    rw [hW]; exact Nat.choose_pos hMT
  have hcap : pcCap x hp = T.choose M := by change (pcW x hp).choose M = _; rw [hW]
  rw [hW, hOut, hcap]
  rw [hcap] at hcapPos
  set k := T-M with hk
  set c := T.choose M
  -- 4·c·2^k ≤ 9·16384^M
  have hbin := locClock_binom T M hMT
  have hrat := locClock_ratio T M h5
  have hT : T = M+k := by omega
  have hcore : 4*(c*2^k) ≤ 9*16384^M := by
    have h8 : (8:ℕ)^k = 2^k*4^k := by rw [← mul_pow]; norm_num
    have e1 : 4*(c*2^k)*4^k*4^M ≤ 9*16384^M*4^k*4^M := by
      calc 4*(c*2^k)*4^k*4^M = 4*(c*8^(T-M))*4^M := by rw [← hk, h8]; ring
        _ ≤ 4*9^T*4^M := by
          have := Nat.mul_le_mul_left 4 hbin
          exact Nat.mul_le_mul_right _ this
        _ ≤ 9*4096^M*4^T*4^M := Nat.mul_le_mul_right _ hrat
        _ = 9*16384^M*4^k*4^M := by
          rw [hT, pow_add, show (16384:ℕ) = 4096*4 by norm_num, mul_pow]; ring
    have hpos : 0 < 4^k*4^M := by positivity
    have : 4*(c*2^k)*(4^k*4^M) ≤ 9*16384^M*(4^k*4^M) := by
      simpa [mul_assoc] using e1
    exact Nat.le_of_mul_le_mul_right this hpos
  have hpoly : (T+1)^6 ≤ 12^6*(729*4^M) := by
    calc (T+1)^6 ≤ (12*(M+1))^6 := Nat.pow_le_pow_left (by omega) 6
      _ = 12^6*(M+1)^6 := mul_pow _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (locClock_poly M)
  have halpha := locClock_alphabet hn hFit.2
  rw [← hMl] at halpha
  have hL : 1 ≤ (Nat.log 2 x.n+1)^2 := Nat.one_le_pow _ _ (by omega)
  have hY : 65536*x.n^2 ≤ 65536*(x.n^2*(Nat.log 2 x.n+1)^2+1) := by
    apply Nat.mul_le_mul_left
    nlinarith
  have h64 : (65536:ℕ)^M = 16384^M*4^M := by rw [← mul_pow]; norm_num
  have hc : 2^k*(c+1) ≤ 2*(c*2^k) := by
    calc 2^k*(c+1) ≤ 2^k*(2*c) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*(c*2^k) := by ring
  have h1 : (T+1)^6*(2^k*(c+1)) ≤ (12^6*(729*4^M))*(2*(c*2^k)) := Nat.mul_le_mul hpoly hc
  have h2 : 2*((12^6*(729*4^M))*(2*(c*2^k))) = (12^6*729*4^M)*(4*(c*2^k)) := by ring
  have h3 : (12^6*729*4^M)*(4*(c*2^k)) ≤ (12^6*729*4^M)*(9*16384^M) :=
    Nat.mul_le_mul_left _ hcore
  have h4 : (12^6*729*4^M)*(9*16384^M) = 12^6*729*9*65536^M := by rw [h64]; ring
  calc (T+1)^6*(2^k*(c+1)) ≤ 2*(12^6*729*9*65536^M) := by omega
    _ ≤ 2*(12^6*729*9*(65536*x.n^2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ halpha)
    _ = 2*12^6*729*9*(65536*x.n^2) := by ring
    _ ≤ 2*12^6*729*9*65536*(x.n^2*(Nat.log 2 x.n+1)^2+1) := by
        rw [Nat.mul_assoc (2*12^6*729*9) 65536]
        exact Nat.mul_le_mul_left _ hY

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierPC_locPassClock_done

end

/-! ### merged from `FrontierP_Cover_LocLR` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The left and right locator sub-phases from the generic pass

`frontierPC_locLeft_of_pass_done` and `frontierPC_locRight_of_pass_done`. Each sub-phase body is
`pcLayoutPre`, then one `LocPassProgram` call:

* left (`flag = false`): `[M, W, cap, locTab, locAct, 0, 0, matBase, locScr]`;
* right (`flag = true`): `[k, W, cap, locTab, locAct, 1, 1, matBase+M·W, locScr]`.

The shared core is `locLR_core`. The results are `Γ.1` and `Γ.2` by `pcΓ_fst_eq_pass` and
`pcΓ_snd_eq_pass`; the time is bounded by the clock `frontierPC_locPassClock_done`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

/-! ## Program -/

/-- Pass arguments, read from the layout registers `13..22`. -/
def locPassArgs (flag : Bool) : List Expr :=
  [v (if flag then 15 else 13), v 14, v 18, v 20, v 20 +' (v 14 *' v 18),
    k flag.toNat, k flag.toNat, v 19 +' (k flag.toNat *' (v 13 *' v 14)),
    (v 20 +' (v 14 *' v 18)) +' v 18]

def locLRBody (b pPass : ℕ) (flag : Bool) : Stmt :=
  pcLayoutPre b ;; .call pPass (locPassArgs flag) 23

def locLRLib (Q : LocPassProgram) (flag : Bool) (base : ℕ) : Program :=
  [locLRBody (base+1) (base+6+Q.entry) flag] ++ (pcLayoutLib ++ Q.lib (base+6))

/-- Rows of the pass: `M` (left) or `k` (right). -/
abbrev locDim (x : OracleInst) (hp : 0 < x.p) (flag : Bool) : ℕ :=
  if flag then outer x hp else mid x hp

/-- Destination of the pass. -/
abbrev locDst (x : OracleInst) (hp : 0 < x.p) (ptr : ℕ) (flag : Bool) : ℕ :=
  pcMatBase x ptr+flag.toNat*(mid x hp*pcW x hp)

theorem locPassArgs_cost (flag : Bool) : ((locPassArgs flag).map Expr.cost).sum = 25 := by
  cases flag <;> simp [locPassArgs,Expr.cost]

/-! ## Need -/

def locLRNeed (Q : LocPassProgram) (pars : List ℕ) : Need :=
  ⟨0,18*(parN pars+1)+(2*Q.K+7)*(65536*(parN pars)^2)^4,Q.depth+2⟩

theorem locLRNeed_poly (Q : LocPassProgram) : PolyNeedN (locLRNeed Q) := by
  refine ⟨2*Q.K+89+Q.depth,8,fun pars => ?_⟩
  have hN : parN pars+1 ≤ (pars.map (·+1)).prod := oracleParam_le_prod pars 0
  set n := parN pars
  set Pr := (pars.map (·+1)).prod
  have hpb : polyBound (2*Q.K+89+Q.depth) 8 pars = 2^(2*Q.K+89+Q.depth)*Pr^8 := by
    simp [polyBound,Pr]
  have hP1 : 1 ≤ Pr^8 := Nat.one_le_pow _ _ (by omega)
  have hn8 : (n+1)^8 ≤ Pr^8 := Nat.pow_le_pow_left hN 8
  have hK : 2*Q.K+25 ≤ 2^(2*Q.K+25) := (Nat.lt_two_pow_self).le
  have hD : Q.depth+2 ≤ 2^(Q.depth+2) := (Nat.lt_two_pow_self).le
  have hsplit : 2^(2*Q.K+89+Q.depth) = 2^(2*Q.K+25)*2^64*2^Q.depth := by
    rw [← pow_add, ← pow_add]
  have hcells : 18*(n+1)+(2*Q.K+7)*(65536*n^2)^4 ≤ (2*Q.K+25)*2^64*(n+1)^8 := by
    have h1 : n+1 ≤ (n+1)^8 := Nat.le_self_pow (by norm_num) _
    have h2 : (65536*n^2)^4 ≤ 2^64*(n+1)^8 := by
      rw [mul_pow, ← pow_mul]
      have : n^(2*4) ≤ (n+1)^8 := Nat.pow_le_pow_left (by omega) 8
      calc 65536^4*n^(2*4) ≤ 65536^4*(n+1)^8 := Nat.mul_le_mul_left _ this
        _ = 2^64*(n+1)^8 := by norm_num
    have h3 : (2*Q.K+7)*(65536*n^2)^4 ≤ (2*Q.K+7)*(2^64*(n+1)^8) := Nat.mul_le_mul_left _ h2
    have h4 : 18*(n+1) ≤ 18*(2^64*(n+1)^8) := by
      have : (n+1)^8 ≤ 2^64*(n+1)^8 := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    calc 18*(n+1)+(2*Q.K+7)*(65536*n^2)^4 ≤ 18*(2^64*(n+1)^8)+(2*Q.K+7)*(2^64*(n+1)^8) :=
          Nat.add_le_add h4 h3
      _ = (2*Q.K+25)*2^64*(n+1)^8 := by ring
  refine ⟨?_,?_,?_⟩
  · simp [locLRNeed]
  · show 18*(n+1)+(2*Q.K+7)*(65536*n^2)^4 ≤ _
    rw [hpb, hsplit]
    calc 18*(n+1)+(2*Q.K+7)*(65536*n^2)^4 ≤ (2*Q.K+25)*2^64*(n+1)^8 := hcells
      _ ≤ 2^(2*Q.K+25)*2^64*Pr^8 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hK) hn8
      _ ≤ 2^(2*Q.K+25)*2^64*2^Q.depth*Pr^8 := by
          apply Nat.mul_le_mul_right
          exact Nat.le_mul_of_pos_right _ (by positivity)
  · show Q.depth+2 ≤ _
    rw [hpb]
    have : 2^(Q.depth+2) ≤ 2^(2*Q.K+89+Q.depth) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc Q.depth+2 ≤ 2^(2*Q.K+89+Q.depth) := hD.trans this
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)

/-! ## Arithmetic -/

theorem locLR_cells_aux {W cap A K Y : ℕ} (hW : W+1 ≤ Y) (hcap : cap ≤ Y) (hA : A ≤ Y) :
    W*W+1+cap+A*cap ≤ 7*Y^4 ∧ W*W+W*cap+cap+K*((W+1)^3*(cap+1)) ≤ (2*K+7)*Y^4 := by
  have hY : 1 ≤ Y := by omega
  have hY2 : Y^2 ≤ Y^4 := Nat.pow_le_pow_right hY (by norm_num)
  have hY1 : Y ≤ Y^4 := by
    calc Y = Y^1 := (pow_one _).symm
      _ ≤ Y^4 := Nat.pow_le_pow_right hY (by norm_num)
  have hWW : W*W ≤ Y^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hWc : W*cap ≤ Y^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) hcap
  have hAc : A*cap ≤ Y^2 := by rw [sq]; exact Nat.mul_le_mul hA hcap
  have hcube : (W+1)^3*(cap+1) ≤ 2*Y^4 := by
    calc (W+1)^3*(cap+1) ≤ Y^3*(2*Y) := Nat.mul_le_mul (Nat.pow_le_pow_left hW 3) (by omega)
      _ = 2*Y^4 := by ring
  have hK : K*((W+1)^3*(cap+1)) ≤ K*(2*Y^4) := Nat.mul_le_mul_left _ hcube
  have h1 : 1 ≤ Y^4 := Nat.one_le_pow _ _ hY
  constructor
  · omega
  · have : (2*K+7)*Y^4 = K*(2*Y^4)+7*Y^4 := by ring
    omega

theorem locLR_word_aux {W cap n : ℕ} (hcap : cap ≤ 2^W) (hY : 2^W ≤ 65536*n^2)
    (hn : 0 < n) : 2^(W+1)*((W+1)^3*(cap+1)) ≤ (2*n)^132 := by
  set Y := 2^W with hYdef
  have hW : W+1 ≤ Y := Nat.lt_two_pow_self
  have hY1 : 1 ≤ Y := by omega
  have h1 : 2^(W+1)*((W+1)^3*(cap+1)) ≤ (2*Y)*(Y^3*(2*Y)) := by
    rw [pow_succ, ← hYdef]
    have := Nat.mul_le_mul (Nat.pow_le_pow_left hW 3) (show cap+1 ≤ 2*Y by omega)
    calc Y*2*((W+1)^3*(cap+1)) ≤ Y*2*(Y^3*(2*Y)) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  have h2 : (2*Y)*(Y^3*(2*Y)) = 4*Y^5 := by ring
  have h3 : Y^5 ≤ (65536*n^2)^5 := Nat.pow_le_pow_left hY 5
  have h4 : 4*(65536*n^2)^5 = 2^82*n^10 := by
    rw [mul_pow, ← pow_mul]; norm_num; ring
  have h5 : n^10 ≤ n^132 := Nat.pow_le_pow_right hn (by norm_num)
  have h6 : 2^82*n^10 ≤ 2^132*n^132 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by norm_num)) h5
  rw [mul_pow]
  omega

theorem locSpan_mono {r r' : Set ℤ} {base len : ℤ} (h : oracleLightDenseSpan r base len)
    (hs : r ⊆ r') : oracleLightDenseSpan r' base len := fun i h0 h1 => hs (h i h0 h1)

/-- Size facts used by both sub-phases. -/
theorem locLR_sizes (x : OracleInst) (hp : 0 < x.p) (hn : 0 < x.n) (hs : 1 ≤ x.s)
    (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p) :
    pcW x hp+1 ≤ 2^pcW x hp ∧ pcCap x hp ≤ 2^pcW x hp ∧ pcA x hp ≤ 2^pcW x hp ∧
      2^pcW x hp ≤ 65536*x.n^2 ∧ mid x hp ≤ outer x hp := by
  obtain ⟨_,_,hMT,_,_,_,_,h2T⟩ := pcLayout_size x hp hn hs hFit
  obtain ⟨hTiff,_,_⟩ := pcCeil_facts (mid x hp) _ (pcW_eq x hp)
  refine ⟨Nat.lt_two_pow_self,Nat.choose_le_two_pow _ _,
    Nat.pow_le_pow_right (by norm_num) (by omega),h2T,?_⟩
  have hW : pcW x hp = mid x hp+outer x hp := rfl
  rcases Nat.eq_zero_or_pos (mid x hp) with h0 | hpos
  · omega
  · have := (hTiff (2*mid x hp)).mpr (by omega)
    omega

theorem locPassArgs_safe (flag : Bool) (lim : Limits) (σ : State) (M W kk cap mb cb : ℤ)
    (h13 : σ.loc 13 = M) (h14 : σ.loc 14 = W) (_h15 : σ.loc 15 = kk) (h18 : σ.loc 18 = cap)
    (h19 : σ.loc 19 = mb) (h20 : σ.loc 20 = cb)
    (hM : 0 ≤ M) (hW : 0 ≤ W) (hcap : 0 ≤ cap) (hmb : 0 ≤ mb)
    (hMW : M*W ≤ W*W) (hcb : cb = mb+W*W) (hB : cb+W*cap+cap ≤ lim.word) (h1 : 1 ≤ lim.word) :
    ∀ ex ∈ locPassArgs flag, ex.Safe lim σ ∧ oracleNativeRegisterExpr ex = true := by
  have c0 : 0 ≤ W*cap := mul_nonneg hW hcap
  have c1 : 0 ≤ M*W := mul_nonneg hM hW
  have c2 : 0 ≤ W*W := mul_nonneg hW hW
  intro ex hex
  cases flag <;>
    simp only [locPassArgs,List.mem_cons,List.mem_nil_iff,or_false,ite_true,ite_false,
      Bool.false_eq_true] at hex <;>
    rcases hex with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Expr.Safe,Expr.val,Op.eval,oracleNativeRegisterExpr,h13,h14,h18,h19,h20,abs_le,
      abs_of_nonneg hM,abs_of_nonneg hW,abs_of_nonneg hcap,abs_of_nonneg hmb] <;>
    (try constructorm* _ ∧ _) <;> linarith

theorem locPassArgs_val (flag : Bool) (σ : State) (M W kk cap mb cb : ℤ)
    (h13 : σ.loc 13 = M) (h14 : σ.loc 14 = W) (h15 : σ.loc 15 = kk) (h18 : σ.loc 18 = cap)
    (h19 : σ.loc 19 = mb) (h20 : σ.loc 20 = cb) :
    (locPassArgs flag).map (·.val σ) =
      [if flag then kk else M,W,cap,cb,cb+W*cap,(flag.toNat : ℤ),(flag.toNat : ℤ),
        mb+(flag.toNat : ℤ)*(M*W),cb+W*cap+cap] := by
  cases flag <;> simp [locPassArgs,Expr.val,Op.eval,h13,h14,h15,h18,h19,h20]

set_option maxHeartbeats 4000000 in
/-- One sub-phase run: the layout prelude, then one pass call. -/
theorem locLR_core (Q : LocPassProgram) (flag : Bool) {base : ℕ} {P : Program}
    (hInst : Installed P base (locLRLib Q flag base)) {lim : Limits} {d : ℕ} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n) {source mem : ℕ → ℤ} {live : Set ℤ} {fr ptr : ℕ}
    (hIn : InputFacts x hp lim source mem live fr)
    (hNeed : (locLRNeed Q (foldedScratchOracleTask.pars x)).Ok lim ptr d)
    {Cc : ℕ} (hCc : ∀ (x : OracleInst) (hp : 0 < x.p),
      oracleLightPhysicalTrialFits 4 x.n x.s x.p →
      (pcW x hp+1)^6*(2^(outer x hp)*(pcCap x hp+1)) ≤ Cc*(x.n^2*(Nat.log 2 x.n+1)^2+1))
    (S : Fin (pcCap x hp) → Finset (Fin (pcW x hp)))
    (hTab : ∀ (i : Fin (pcCap x hp)) (q : Fin (pcW x hp)),
      mem (locTab x hp ptr+i.val*pcW x hp+q.val) = if q ∈ S i then 1 else 0)
    (hTabLive : oracleLightDenseSpan live (locTab x hp ptr) (pcW x hp*pcCap x hp))
    (A : Fin (pcCap x hp) → Bool)
    (hAct : flag = true → (∀ i : Fin (pcCap x hp), mem (locAct x hp ptr+i.val) = if A i then 1 else 0) ∧
      oracleLightDenseSpan live (locAct x hp ptr) (pcCap x hp))
    (hAll : flag = false → ∀ i, A i = true) :
    ∃ body, P[base+0]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ),
        t ≤ cheapTime (pcLayoutC+Q.K*Cc+27) (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body ⟨frame (coverArgVals x hp fr ptr),mem⟩ out t
          live live' ∧
        (∀ (i : Fin (locDim x hp flag)) (q : Fin (pcW x hp)),
          out.mem (locDst x hp ptr flag+i.val*pcW x hp+q.val) =
            (((locPassMatrix (locDim x hp flag) (pcW x hp) (pcCap x hp) (locPassSubsets S flag) A)
              i q).val : ℤ)) ∧
        oracleLightDenseSpan live' (locDst x hp ptr flag) (locDim x hp flag*pcW x hp) ∧
        live ⊆ live' ∧
        ∀ z, (z < locDst x hp ptr flag ∨
          (locDst x hp ptr flag+locDim x hp flag*pcW x hp ≤ z ∧ z < locScr x hp ptr)) →
          out.mem z = mem z := by
  -- code
  obtain ⟨hB,hR⟩ := frontierP_installed_append hInst
  obtain ⟨hL,hQ⟩ := frontierP_installed_append hR
  have hBody := hB 0 (by simp)
  have h6 : base+[locLRBody (base+1) (base+6+Q.entry) flag].length+pcLayoutLib.length =
      base+6 := by simp [pcLayoutLib]
  have h1 : base+[locLRBody (base+1) (base+6+Q.entry) flag].length = base+1 := by simp
  rw [h6] at hQ
  rw [h1] at hL
  refine ⟨_,by simpa using hBody,?_⟩
  -- sizes
  have hs : 1 ≤ x.s := hIn.pre.2.1
  have hFit := hIn.guard.2
  obtain ⟨hWY,hcapY,hAY,hYX,hMk⟩ := locLR_sizes x hp hn hs hFit
  have hWdef : pcW x hp = mid x hp+outer x hp := rfl
  have hddW : locDim x hp flag ≤ pcW x hp := by
    simp only [locDim]; split <;> omega
  have hddk : locDim x hp flag ≤ outer x hp := by simp only [locDim]; split <;> omega
  obtain ⟨hcA,hcB⟩ := locLR_cells_aux (K := Q.K) hWY hcapY hAY
  have hX4 : (2^pcW x hp)^4 ≤ (65536*x.n^2)^4 := Nat.pow_le_pow_left hYX 4
  have hlogn : Nat.log 2 x.n+1 ≤ x.n+1 := by
    have := Nat.log_lt_self 2 hn.ne'; omega
  have hpn : parN (foldedScratchOracleTask.pars x) = x.n := rfl
  have hCells := hNeed.cells
  simp only [locLRNeed,hpn] at hCells
  have hDep := hNeed.depth
  simp only [locLRNeed] at hDep
  have hSpace := hIn.space
  have hK7 : 7*(2^pcW x hp)^4 ≤ (2*Q.K+7)*(65536*x.n^2)^4 := Nat.mul_le_mul (by omega) hX4
  have hK7' : (2*Q.K+7)*(2^pcW x hp)^4 ≤ (2*Q.K+7)*(65536*x.n^2)^4 := Nat.mul_le_mul_left _ hX4
  have hScrRoom : pcScrBase x hp ptr ≤ lim.space := by
    have e1 : pcScrBase x hp ptr = ptr+18*(Nat.log 2 x.n+1)+
        (pcW x hp*pcW x hp+1+pcCap x hp+pcA x hp*pcCap x hp) := by
      simp only [pcScrBase,pcTabBase,pcCatBase,pcMatBase,pcRoom]; ring
    omega
  have hLocRoom : locScr x hp ptr+Q.scratch (locDim x hp flag) (pcW x hp) (pcCap x hp) ≤
      lim.space := by
    have hsc := Q.scratch_le (locDim x hp flag) (pcW x hp) (pcCap x hp)
    have e1 : locScr x hp ptr = ptr+18*(Nat.log 2 x.n+1)+
        (pcW x hp*pcW x hp+pcW x hp*pcCap x hp+pcCap x hp) := by
      simp only [locScr,locAct,locTab,pcMatBase,pcRoom]; ring
    have hsc' : Q.scratch (locDim x hp flag) (pcW x hp) (pcCap x hp) ≤
        Q.K*((pcW x hp+1)^3*(pcCap x hp+1)) := hsc
    omega
  -- prelude
  obtain ⟨loc',t1,live1,ht1,hE1,hRegs⟩ := pcLayoutPre_exec (d := d) hn hL hIn
    (loc := frame (coverArgVals x hp fr ptr)) (fun _ _ => rfl) hScrRoom (by omega)
  obtain ⟨_,h13,h14,h15,_,_,h18,h19,h20,_,_⟩ := hRegs
  have hsub1 := hE1.keeps
  -- pass
  have hWord : ((2^(pcW x hp+1)*((pcW x hp+1)^3*(pcCap x hp+1)) : ℕ) : ℤ) ≤ lim.word := by
    have h := locLR_word_aux hcapY hYX hn
    have h' : ((2^(pcW x hp+1)*((pcW x hp+1)^3*(pcCap x hp+1)) : ℕ) : ℤ) ≤
        (((2*x.n)^132 : ℕ) : ℤ) := by exact_mod_cast h
    have hw := hIn.word
    push_cast at h' hw ⊢
    exact h'.trans hw
  have hMW : mid x hp*pcW x hp ≤ pcW x hp*pcW x hp := Nat.mul_le_mul_right _ (by omega)
  have hTabDst : locDst x hp ptr flag+locDim x hp flag*pcW x hp ≤ locTab x hp ptr := by
    simp only [locDst,locTab,locDim]
    cases flag
    · simp only [Bool.toNat_false,zero_mul,add_zero,ite_false,Bool.false_eq_true]
      omega
    · simp only [Bool.toNat_true,one_mul,ite_true]
      have : mid x hp*pcW x hp+outer x hp*pcW x hp = pcW x hp*pcW x hp := by
        rw [← Nat.add_mul]
      omega
  obtain ⟨body',hCode,out,t2,live2,ht2,hE2,hMat,hSpan,hKeep⟩ :=
    Q.spec (base+6) P hQ lim (d+1) (locDim x hp flag) (pcW x hp) (pcCap x hp) (locTab x hp ptr)
      (locAct x hp ptr) (locDst x hp ptr flag) (locScr x hp ptr) flag flag S A mem live1
      (by omega) hSpace hWord hLocRoom hddW hTabDst (by simp only [locAct]; omega)
      (by simp only [locScr]; omega)
      hTab (locSpan_mono hTabLive hsub1)
      (fun h => ⟨(hAct h).1,locSpan_mono (hAct h).2 hsub1⟩) hAll
  -- the call
  have hVals : (locPassArgs flag).map (·.val ⟨loc',mem⟩) =
      [((locDim x hp flag : ℕ) : ℤ),((pcW x hp : ℕ) : ℤ),((pcCap x hp : ℕ) : ℤ),
        ((locTab x hp ptr : ℕ) : ℤ),((locAct x hp ptr : ℕ) : ℤ),
        (flag.toNat : ℤ),(flag.toNat : ℤ),((locDst x hp ptr flag : ℕ) : ℤ),
        ((locScr x hp ptr : ℕ) : ℤ)] := by
    rw [locPassArgs_val flag _ _ _ _ _ _ _ h13 h14 h15 h18 h19 h20]
    have e1 : ((locTab x hp ptr : ℕ) : ℤ) = ((pcCatBase x hp ptr : ℕ) : ℤ) := rfl
    have e2 : ((locAct x hp ptr : ℕ) : ℤ) = ((pcCatBase x hp ptr : ℕ) : ℤ)+
        ((pcW x hp : ℕ) : ℤ)*((pcCap x hp : ℕ) : ℤ) := by
      rw [← Nat.cast_mul, ← Nat.cast_add]
    have e3 : ((locScr x hp ptr : ℕ) : ℤ) = ((pcCatBase x hp ptr : ℕ) : ℤ)+
        ((pcW x hp : ℕ) : ℤ)*((pcCap x hp : ℕ) : ℤ)+((pcCap x hp : ℕ) : ℤ) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add]
    have e4 : ((locDst x hp ptr flag : ℕ) : ℤ) = ((pcMatBase x ptr : ℕ) : ℤ)+
        (flag.toNat : ℤ)*(((mid x hp : ℕ) : ℤ)*((pcW x hp : ℕ) : ℤ)) := by
      simp only [locDst]; push_cast; ring
    rw [e1,e2,e3,e4]
    cases flag <;> rfl
  have hSafe := locPassArgs_safe flag lim ⟨loc',mem⟩ _ _ _ _ _ _ h13 h14 h15 h18 h19 h20
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hMW) (by simp only [pcCatBase]; push_cast; ring)
    (by
      have e3 : ((pcCatBase x hp ptr : ℕ) : ℤ)+((pcW x hp : ℕ) : ℤ)*((pcCap x hp : ℕ) : ℤ)+
          ((pcCap x hp : ℕ) : ℤ) = ((locScr x hp ptr : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add]
      rw [e3]
      have : ((locScr x hp ptr : ℕ) : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast (by omega)
      omega)
    (by
      have hw := hIn.word
      have : (1 : ℤ) ≤ (2*x.n : ℤ)^132 := one_le_pow₀ (by omega)
      omega)
  have hC := OracleNativeInitializedExec.call (lim := lim) (P := P) (d := d)
    (σ := ⟨loc',mem⟩) (x := 23) (r := live1) (args := locPassArgs flag)
    (fun ex hex => (hSafe ex hex).1)
    (fun ex hex => oracleNativeRegisterExpr_reads (hSafe ex hex).2 _ _) hCode (by omega)
    (by rw [hVals]; simpa using hE2)
  rw [locPassArgs_cost] at hC
  refine ⟨_,_,live2,?_,.seq hE1 hC,hMat,hSpan,hsub1.trans hE2.keeps,fun z hz => hKeep z hz⟩
  -- time
  have hclk := hCc x hp hFit
  have hpow : 2^locDim x hp flag ≤ 2^(outer x hp) := Nat.pow_le_pow_right (by norm_num) hddk
  have ht2' : t2 ≤ Q.K*(Cc*(x.n^2*(Nat.log 2 x.n+1)^2+1)) := by
    refine ht2.trans (Nat.mul_le_mul_left _ (le_trans ?_ hclk))
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
  simp only [cheapTime,hpn] at ht1 ⊢
  have hY : 1 ≤ x.n^2*(Nat.log 2 x.n+1)^2+1 := by omega
  have e5 : (pcLayoutC+Q.K*Cc+27)*(x.n^2*(Nat.log 2 x.n+1)^2+1) =
      pcLayoutC*(x.n^2*(Nat.log 2 x.n+1)^2+1)+Q.K*(Cc*(x.n^2*(Nat.log 2 x.n+1)^2+1))+
        27*(x.n^2*(Nat.log 2 x.n+1)^2+1) := by ring
  rw [e5]
  omega

theorem locIdx_lt {i cap q W : ℕ} (hi : i < cap) (hq : q < W) : i*W+q < W*cap := by
  calc i*W+q < i*W+W := by omega
    _ = (i+1)*W := by ring
    _ ≤ cap*W := Nat.mul_le_mul_right _ hi
    _ = W*cap := Nat.mul_comm _ _

/-- The table survives a pass: it lies in `[dst+d·W, scr)`. -/
theorem locTable_keep (flag : Bool) {x : OracleInst} {hp : 0 < x.p}
    {ptr : ℕ} {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {e : Fin (pcCap x hp) → Finset (Fin (pcW x hp))}
    (h : LocTable x hp ptr mem live e) (hsub : live ⊆ live')
    (hKeep : ∀ z, (z < locDst x hp ptr flag ∨
          (locDst x hp ptr flag+locDim x hp flag*pcW x hp ≤ z ∧ z < locScr x hp ptr)) →
          mem' z = mem z) :
    LocTable x hp ptr mem' live' e := by
  obtain ⟨hcard,hinj,hTab,hLive⟩ := h
  have hWdef : pcW x hp = mid x hp+outer x hp := rfl
  have hTD : locDst x hp ptr flag+locDim x hp flag*pcW x hp ≤ locTab x hp ptr := by
    simp only [locDst,locTab,locDim]
    have hMW : mid x hp*pcW x hp ≤ pcW x hp*pcW x hp := Nat.mul_le_mul_right _ (by omega)
    cases flag
    · simp only [Bool.toNat_false,zero_mul,add_zero,ite_false,Bool.false_eq_true]
      omega
    · simp only [Bool.toNat_true,one_mul,ite_true]
      have : mid x hp*pcW x hp+outer x hp*pcW x hp = pcW x hp*pcW x hp := by
        rw [← Nat.add_mul]
      omega
  refine ⟨hcard,hinj,fun i q => ?_,locSpan_mono hLive hsub⟩
  have hlt := locIdx_lt i.isLt q.isLt
  rw [hKeep _ (Or.inr ⟨by omega,by simp only [locScr,locAct] at hlt ⊢; omega⟩)]
  exact hTab i q

/-- The left sub-phase from a pass and a clock constant. -/
def locLeftPhase (Q : LocPassProgram) (Cc : ℕ) (hCc : ∀ (x : OracleInst) (hp : 0 < x.p),
      oracleLightPhysicalTrialFits 4 x.n x.s x.p →
      (pcW x hp+1)^6*(2^(outer x hp)*(pcCap x hp+1)) ≤ Cc*(x.n^2*(Nat.log 2 x.n+1)^2+1)) :
    LocLeftPhase where
  lib := locLRLib Q false
  entry := 0
  C := pcLayoutC+Q.K*Cc+27
  need := locLRNeed Q
  need_poly := locLRNeed_poly Q
  spec base P hInst lim d x _ hp hn source mem live fr ptr hIn _ hNeed hPre := by
    obtain ⟨e,hT⟩ := hPre
    obtain ⟨hcard,hinj,hTab,hTabLive⟩ := hT
    obtain ⟨body,hb,out,t,live',ht,hE,hMat,hSpan,hsub,hKeep⟩ :=
      locLR_core Q false hInst hn hIn hNeed hCc e hTab hTabLive (fun _ => true) (by simp)
        (fun _ _ => rfl)
    have hDst : locDst x hp ptr false = pcMatBase x ptr := by simp [locDst]
    refine ⟨body,hb,out,t,live',ht,hE,⟨e,locTable_keep false ⟨hcard,hinj,hTab,hTabLive⟩ hsub hKeep,
      ⟨fun i q => ?_,?_⟩⟩,fun z hz => hKeep z (Or.inl ?_)⟩
    · have h1 := hMat i q
      rw [hDst] at h1
      rw [h1]
      have hΓ := pcΓ_fst_eq_pass (mid x hp) (outer x hp) e hcard hinj
      have hS : locPassSubsets e false = e := by funext i; simp [locPassSubsets]
      rw [hS]
      change _ = (((deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).1 i q).val : ℤ)
      rw [hΓ]
      rfl
    · have h2 := hSpan
      rw [hDst] at h2
      exact h2
    · rw [hDst]
      rcases hz with hz | ⟨_,hz⟩
      · simp only [pcMatBase]; omega
      · exact hz

/-- The right sub-phase from a pass and a clock constant. -/
def locRightPhase (Q : LocPassProgram) (Cc : ℕ) (hCc : ∀ (x : OracleInst) (hp : 0 < x.p),
      oracleLightPhysicalTrialFits 4 x.n x.s x.p →
      (pcW x hp+1)^6*(2^(outer x hp)*(pcCap x hp+1)) ≤ Cc*(x.n^2*(Nat.log 2 x.n+1)^2+1)) :
    LocRightPhase where
  lib := locLRLib Q true
  entry := 0
  C := pcLayoutC+Q.K*Cc+27
  need := locLRNeed Q
  need_poly := locLRNeed_poly Q
  spec base P hInst lim d x _ hp hn source mem live fr ptr hIn _ hNeed hPre := by
    obtain ⟨e,⟨hcard,hinj,hTab,hTabLive⟩,⟨hLeft,hLeftLive⟩,⟨hAct,hActLive⟩⟩ := hPre
    obtain ⟨body,hb,out,t,live',ht,hE,hMat,hSpan,hsub,hKeep⟩ :=
      locLR_core Q true hInst hn hIn hNeed hCc e hTab hTabLive
        (fun i => locSurvivor (mid x hp) (outer x hp) (pcΓ x hp).1 (e i))
        (fun _ => ⟨hAct,hActLive⟩) (by simp)
    have hWdef : pcW x hp = mid x hp+outer x hp := rfl
    have hDst : locDst x hp ptr true = pcMatBase x ptr+mid x hp*pcW x hp := by simp [locDst]
    have hMW : mid x hp*pcW x hp+outer x hp*pcW x hp = pcW x hp*pcW x hp := by
      rw [← Nat.add_mul]
    refine ⟨body,hb,out,t,live',ht,hE,⟨fun i q => ?_,fun i q => ?_,?_⟩,
      fun z hz => hKeep z (Or.inl ?_)⟩
    · have hlt : i.val*pcW x hp+q.val < mid x hp*pcW x hp := by
        have := locIdx_lt i.isLt q.isLt; rw [Nat.mul_comm (pcW x hp)] at this; exact this
      rw [hKeep _ (Or.inl (by rw [hDst]; omega))]
      exact hLeft i q
    · have h1 := hMat i q
      rw [hDst] at h1
      rw [h1]
      have hΓ := pcΓ_snd_eq_pass (mid x hp) (outer x hp) e hcard hinj
      have hS : locPassSubsets e true = fun i => (e i)ᶜ := by funext i; simp [locPassSubsets]
      rw [hS]
      change _ = (((deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).2 i q).val : ℤ)
      rw [hΓ]
      rfl
    · intro j h0 h1
      by_cases hj : j < ((mid x hp*pcW x hp : ℕ) : ℤ)
      · exact hsub (hLeftLive j h0 hj)
      · have hMWz : ((mid x hp : ℕ) : ℤ)*((pcW x hp : ℕ) : ℤ)+((outer x hp : ℕ) : ℤ)*((pcW x hp : ℕ) : ℤ) =
            ((pcW x hp : ℕ) : ℤ)*((pcW x hp : ℕ) : ℤ) := by exact_mod_cast hMW
        have h2 := hSpan (j-((mid x hp*pcW x hp : ℕ) : ℤ)) (by omega) (by
          change _ < ((outer x hp : ℕ) : ℤ)*((pcW x hp : ℕ) : ℤ)
          rw [Nat.cast_mul] at hj ⊢
          linarith)
        rw [hDst] at h2
        have e1 : ((pcMatBase x ptr+mid x hp*pcW x hp : ℕ) : ℤ)+
            (j-((mid x hp*pcW x hp : ℕ) : ℤ)) = (pcMatBase x ptr : ℤ)+j := by
          push_cast; ring
        rw [e1] at h2
        exact h2
    · rw [hDst]
      rcases hz with hz | ⟨_,hz⟩
      · exact lt_of_lt_of_le hz (Nat.le_add_right_of_le (Nat.le_add_right _ _))
      · exact lt_of_lt_of_le hz (Nat.le_add_right _ _)

theorem frontierPC_locLeft_of_pass_done :
    type_of% @APSPResearch.Frontier.frontierPC_locLeft_of_pass := by
  rintro ⟨Q⟩
  obtain ⟨Cc,hCc⟩ := frontierPC_locPassClock_done
  exact ⟨locLeftPhase Q Cc hCc⟩

theorem frontierPC_locRight_of_pass_done :
    type_of% @APSPResearch.Frontier.frontierPC_locRight_of_pass := by
  rintro ⟨Q⟩
  obtain ⟨Cc,hCc⟩ := frontierPC_locPassClock_done
  exact ⟨locRightPhase Q Cc hCc⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierPC_locLeft_of_pass_done
#print axioms APSPResearch.Frontier.frontierPC_locRight_of_pass_done

end

/-! ### merged from `FrontierP_Cover_LocVisit` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The shared subset visitor of the locator table and act phases

The `M`-subsets of `Fin W` are visited in the order of `selectorSubsetSequence` (the order of
`selectorGoodLocatorRank`) by the existing in-place subset visitor. The visit procedure
`locVisitBody` writes the flag row of the current subset at the row cursor `ctx+1` and, when the
flag `ctx+6` is set, the restriction-determinant bit of the matrix at `ctx+3` to the act cursor
`ctx+2`. The table phase (`FrontierP_Cover_LocTable.lean`) runs it with the flag cleared; the act
phase (`FrontierP_Cover_LocAct.lean`) runs it with the flag set.

Context cells: `ctx = [W, rowCursor, actCursor, mat, work, scr, flag]`, followed by the `M`
coordinates at `sites = ctx+7`, the restriction work `work = sites+M` (`M·M` cells) and the
determinant scratch `scr = work+M·M` (`M` cells).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

/-! ## Expression helpers -/

theorem locG_load {lim : Limits} {σ : State} {x c base : ℕ} {z : ℤ} (hx : σ.loc x = base)
    (hz : σ.mem (base+c) = z) (hb : base+c < lim.space) (hw : (lim.space : ℤ) ≤ lim.word) :
    (M (v x +' k c)).Gives lim σ z := by
  have ht : ((base : ℤ)+(c : ℤ)).toNat = base+c := by omega
  simp only [Expr.Gives,Expr.Safe,Expr.val,Op.eval,Limits.Addr,hx,ht,hz,and_true,true_and,
    abs_le]
  omega

theorem locG_load0 {lim : Limits} {σ : State} {x base : ℕ} {z : ℤ} (hx : σ.loc x = base)
    (hz : σ.mem base = z) (hb : base < lim.space) :
    (M (v x)).Gives lim σ z := by
  simp only [Expr.Gives,Expr.Safe,Expr.val,Limits.Addr,hx,Int.toNat_natCast,hz,and_true,
    true_and]
  omega

theorem locG_add {lim : Limits} {σ : State} {x c base : ℕ} (hx : σ.loc x = base)
    (hb : base+c < lim.space) (hw : (lim.space : ℤ) ≤ lim.word) :
    (v x +' k c).Gives lim σ ((base+c : ℕ) : ℤ) := by
  simp only [Expr.Gives,Expr.Safe,Expr.val,Op.eval,hx,true_and,abs_le,Nat.cast_add]
  refine ⟨⟨?_,?_,?_⟩,trivial⟩ <;> omega

theorem locG_var {lim : Limits} {σ : State} {x : ℕ} {z : ℤ} (hx : σ.loc x = z) :
    (v x).Gives lim σ z := by
  simp [Expr.Gives,Expr.Safe,Expr.val,hx]

theorem locG_const {lim : Limits} {σ : State} {c : ℕ} (hc : (c : ℤ) ≤ lim.word) :
    (k c).Gives lim σ c := by
  simp [Expr.Gives,Expr.Safe,Expr.val,hc]

/-- A store at a natural address, followed by the rest. -/
theorem locStoreThen {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ} {T : ℕ} {a e : Expr}
    {s : Stmt} {Q : State → Prop} (b : ℕ) (z : ℤ)
    (h : Ends lim P d s ⟨loc,Function.update μ b z⟩ (T-(a.cost+e.cost+1)) Q)
    (ha : a.Gives lim ⟨loc,μ⟩ b) (he : e.Gives lim ⟨loc,μ⟩ z) (hb : b < lim.space)
    (hT : a.cost+e.cost+1 ≤ T) :
    Ends lim P d (.store a e ;; s) ⟨loc,μ⟩ T Q := by
  refine Ends.next _ (Ends.store ha.1 he.1 ?_ le_rfl ?_) hT
  · rw [ha.2]; exact ⟨Int.natCast_nonneg b,by exact_mod_cast hb⟩
  · simp only [ha.2,he.2,Int.toNat_natCast]; exact h

theorem locStoreLast {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ} {T : ℕ} {a e : Expr}
    {Q : State → Prop} (b : ℕ) (z : ℤ) (h : Q ⟨loc,Function.update μ b z⟩)
    (ha : a.Gives lim ⟨loc,μ⟩ b) (he : e.Gives lim ⟨loc,μ⟩ z) (hb : b < lim.space)
    (hT : a.cost+e.cost+1 ≤ T) :
    Ends lim P d (.store a e) ⟨loc,μ⟩ T Q := by
  refine Ends.store ha.1 he.1 ?_ hT ?_
  · rw [ha.2]; exact ⟨Int.natCast_nonneg b,by exact_mod_cast hb⟩
  · simp only [ha.2,he.2,Int.toNat_natCast]; exact h

/-! ## The visit procedure -/

/-- Visit one subset. ABI `[M, sites, ctx]`. The restriction test runs first, on the entry
memory; then the act bit is stored, the act cursor advanced, and the flag row written. -/
def locVisitBody (pTest : ℕ) : Stmt :=
  .ite (M (v 2 +' k 6) =' k 1)
    (.call pTest [M (v 2 +' k 3),M (v 2),v 0,v 1,M (v 2 +' k 4),M (v 2 +' k 5)] 6)
    (.set 6 (k 0)) ;;
  .set 7 (M (v 2 +' k 2)) ;;
  .store (v 7) (v 6) ;;
  .store (v 2 +' k 2) (v 7 +' k 1) ;;
  .set 3 (M (v 2 +' k 1)) ;;
  .set 4 (M (v 2)) ;;
  .for 5 (v 4) (.store (v 3 +' v 5) (k 0)) ;;
  .for 5 (v 0) (.store (v 3 +' M (v 1 +' v 5)) (k 1)) ;;
  .store (v 2 +' k 1) (v 3 +' v 4) ;;
  .set 0 (k 0)

def locVisitTime (m W : ℕ) : ℕ := 13*W+16*m+selectorGoodRestrictionTestTime m+100

/-- The act bit of one visit. -/
def locActVal (flag : Bool) {m W : ℕ} (A : Matrix (Fin m) (Fin W) (ZMod 2)) (c : ℕ → ℕ)
    (hc : ∀ i < m, c i < W) : ℤ :=
  if flag then (if (A.submatrix id (fun i : Fin m => (⟨c i,hc i i.isLt⟩ : Fin W))).det = 0
    then 0 else 1) else 0

/-- The code of the restriction tester. -/
structure LocTestLinks (P : Program) (pTest : ℕ) where
  (pRestrict pRow pDet pStage pFind pMaybeSwap pSwap pCopy pEliminate pAdd : ℕ)
  hTest : P[pTest]? = some (selectorGoodRestrictionTestBody pRestrict pDet)
  hRestrict : P[pRestrict]? = some (selectorGoodRestrictionBody pRow)
  hRow : P[pRow]? = some selectorGoodRestrictionRowBody
  hDet : P[pDet]? = some (selectorGoodBinaryDeterminantBody pStage)
  hStage : P[pStage]? = some (selectorGoodBinaryStageBody pFind pMaybeSwap pEliminate)
  hFind : P[pFind]? = some selectorGoodBinaryPivotBody
  hMaybeSwap : P[pMaybeSwap]? = some (selectorGoodBinaryMaybeSwapBody pSwap)
  hSwap : P[pSwap]? = some (selectorGoodBinarySwapBody pCopy)
  hCopy : P[pCopy]? = some copyBody
  hEliminate : P[pEliminate]? = some (selectorGoodBinaryEliminateBody pAdd)
  hAdd : P[pAdd]? = some selectorGoodBinaryRowAddBody

/-- Layout and register facts of one visit. -/
structure LocVisitEnv (lim : Limits) (m W r a mat ctx : ℕ) : Prop where
  space : (lim.space : ℤ) ≤ lim.word
  one : 1 ≤ lim.word
  mW : m ≤ W
  lay1 : mat+m*W ≤ r
  lay2 : r+W ≤ a
  lay3 : a < ctx
  room : ctx+7+m+m*m+m ≤ lim.space

theorem locG_addv {lim : Limits} {σ : State} {x y b1 b2 : ℕ} (hx : σ.loc x = b1)
    (hy : σ.loc y = b2) (hb : b1+b2 < lim.space) (hw : (lim.space : ℤ) ≤ lim.word) :
    (v x +' v y).Gives lim σ ((b1+b2 : ℕ) : ℤ) := by
  simp only [Expr.Gives,Expr.Safe,Expr.val,Op.eval,hx,hy,true_and,abs_le,Nat.cast_add]
  refine ⟨⟨?_,?_⟩,trivial⟩ <;> omega

theorem locG_addLoad {lim : Limits} {σ : State} {x y w b1 b2 t q : ℕ} (hx : σ.loc x = b1)
    (hy : σ.loc y = b2) (hw : σ.loc w = t) (hq : σ.mem (b2+t) = q) (hb : b2+t < lim.space)
    (hb1 : b1+q < lim.space) (hs : (lim.space : ℤ) ≤ lim.word) :
    (v x +' M (v y +' v w)).Gives lim σ ((b1+q : ℕ) : ℤ) := by
  have ht : ((b2 : ℤ)+(t : ℤ)).toNat = b2+t := by omega
  simp only [Expr.Gives,Expr.Safe,Expr.val,Op.eval,Limits.Addr,hx,hy,hw,ht,hq,true_and,abs_le,
    Nat.cast_add]
  refine ⟨⟨⟨⟨?_,?_⟩,?_,?_⟩,?_,?_⟩,trivial⟩ <;> omega

/-- The post of one visit. -/
def LocVisitPost (m W r a ctx work scr : ℕ) (c : ℕ → ℕ) (val : ℤ) (μ out : ℕ → ℤ) : Prop :=
  (∀ q < W, out (r+q) = if ∃ i < m, c i = q then 1 else 0) ∧
  out a = val ∧ out (ctx+1) = ((r+W : ℕ) : ℤ) ∧ out (ctx+2) = ((a+1 : ℕ) : ℤ) ∧
  ∀ z, z ≠ ctx+1 → z ≠ ctx+2 → z ≠ a → Outside r W z → Outside work (m*m) z →
    Outside scr m z → out z = μ z

set_option maxHeartbeats 8000000 in
theorem locVisit_meets {lim : Limits} {P : Program} {D pVisit pTest : ℕ}
    {m W r a mat ctx : ℕ} {μ : ℕ → ℤ} (flag : Bool)
    (A : Matrix (Fin m) (Fin W) (ZMod 2)) (c : ℕ → ℕ) (hc : ∀ i < m, c i < W)
    (hVisit : P[pVisit]? = some (locVisitBody pTest)) (L : LocTestLinks P pTest)
    (hDepth : D+5 < lim.depth) (E : LocVisitEnv lim m W r a mat ctx)
    (h0 : μ ctx = W) (h1 : μ (ctx+1) = r) (h2 : μ (ctx+2) = a) (h3 : μ (ctx+3) = mat)
    (h4 : μ (ctx+4) = ((ctx+7+m : ℕ) : ℤ)) (h5 : μ (ctx+5) = ((ctx+7+m+m*m : ℕ) : ℤ))
    (h6 : μ (ctx+6) = (flag.toNat : ℤ))
    (hCoords : ∀ i < m, μ (ctx+7+i) = c i)
    (hA : flag = true → ∀ (i : Fin m) (q : Fin W), μ (mat+i.val*W+q.val) = ((A i q).val : ℤ)) :
    Meets lim P pVisit D [(m : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)] μ (locVisitTime m W) fun _ out =>
      LocVisitPost m W r a ctx (ctx+7+m) (ctx+7+m+m*m) c (locActVal flag A c hc) μ out := by
  obtain ⟨hSpace,hOne,hmW,hL1,hL2,hL3,hRoom⟩ := E
  have hmm : m*m ≤ m*W := Nat.mul_le_mul_left _ hmW
  have hTv : locVisitTime m W = 13*W+16*m+selectorGoodRestrictionTestTime m+100 := rfl
  apply Meets.of_body hVisit
  unfold locVisitBody
  set l0 : ℕ → ℤ := frame [(m : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)] with hl0
  have e0 : l0 0 = m := rfl
  have e1 : l0 1 = ((ctx+7 : ℕ) : ℤ) := rfl
  have e2 : l0 2 = ctx := rfl
  clear_value l0
  -- the continuation after the test
  have hB : ∀ (ret : ℤ) (μ' : ℕ → ℤ), ret = locActVal flag A c hc →
      (∀ z, Outside (ctx+7+m) (m*m) z → Outside (ctx+7+m+m*m) m z → μ' z = μ z) →
      Ends lim P D (.set 7 (M (v 2 +' k 2)) ;; .store (v 7) (v 6) ;;
        .store (v 2 +' k 2) (v 7 +' k 1) ;; .set 3 (M (v 2 +' k 1)) ;; .set 4 (M (v 2)) ;;
        .for 5 (v 4) (.store (v 3 +' v 5) (k 0)) ;;
        .for 5 (v 0) (.store (v 3 +' M (v 1 +' v 5)) (k 1)) ;;
        .store (v 2 +' k 1) (v 3 +' v 4) ;; .set 0 (k 0))
        ⟨Function.update l0 6 ret,μ'⟩ (13*W+16*m+50) (fun σ' =>
          LocVisitPost m W r a ctx (ctx+7+m) (ctx+7+m+m*m) c (locActVal flag A c hc) μ σ'.mem) := by
    intro ret μ' hret hμ'
    have hK : ∀ z, z < ctx+7+m → μ' z = μ z := fun z hz => hμ' z (Or.inl hz) (Or.inl (by omega))
    have g0 : Function.update l0 6 ret 0 = m := by simp [Function.update_of_ne,e0]
    have g1 : Function.update l0 6 ret 1 = ((ctx+7 : ℕ) : ℤ) := by simp [Function.update_of_ne,e1]
    have g2 : Function.update l0 6 ret 2 = ctx := by simp [Function.update_of_ne,e2]
    refine Ends.setValThen (a : ℤ) ?_ (locG_load (base := ctx) g2
      (by dsimp only; rw [hK _ (by omega)]; exact h2) (by omega) hSpace)
      (by simp only [Expr.cost]; omega)
    refine locStoreThen a ret ?_ (locG_var (by simp)) (locG_var (by simp [Function.update_of_ne]))
      (by omega) (by simp only [Expr.cost]; omega)
    refine locStoreThen (ctx+2) ((a+1 : ℕ) : ℤ) ?_
      (locG_add (by simp [Function.update_of_ne,e2]) (by omega) hSpace)
      (locG_add (by simp) (by omega) hSpace) (by omega) (by simp only [Expr.cost]; omega)
    set μa := Function.update (Function.update μ' a ret) (ctx+2) ((a+1 : ℕ) : ℤ) with hμa
    have hKa : ∀ z, z < ctx+7+m → z ≠ a → z ≠ ctx+2 → μa z = μ z := by
      intro z hz ha hc2
      rw [hμa,Function.update_of_ne hc2,Function.update_of_ne ha]; exact hK z hz
    refine Ends.setValThen (r : ℤ) ?_ (locG_load (x := 2) (base := ctx)
      (by simp [Function.update_of_ne,e2])
      (by dsimp only; rw [hKa _ (by omega) (by omega) (by omega)]; exact h1) (by omega) hSpace)
      (by simp only [Expr.cost]; omega)
    refine Ends.setValThen (W : ℤ) ?_ (locG_load0 (base := ctx) (by simp [Function.update_of_ne,e2])
      (by dsimp only; rw [hKa _ (by omega) (by omega) (by omega)]; exact h0) (by omega))
      (by simp only [Expr.cost]; omega)
    set l2 := Function.update (Function.update (Function.update (Function.update l0 6 ret) 7 (a : ℤ))
      3 (r : ℤ)) 4 (W : ℤ) with hl2
    have f0 : l2 0 = m := by simp [hl2,Function.update_of_ne,e0]
    have f1 : l2 1 = ((ctx+7 : ℕ) : ℤ) := by simp [hl2,Function.update_of_ne,e1]
    have f2 : l2 2 = ctx := by simp [hl2,Function.update_of_ne,e2]
    have f3 : l2 3 = r := by simp [hl2,Function.update_of_ne]
    have f4 : l2 4 = W := by simp [hl2]
    clear_value l2
    -- zero the row
    let μ1 := wrote μa r (fun _ => 0) W
    refine Ends.pieceThen (T₁ := W*(1+5+7)+1+5)
      (R := fun σ => σ = ⟨Function.update l2 5 W,μ1⟩)
      (Ends.forMem (fun t μ'' => μ'' = wrote μa r (fun _ => 0) t) W 5 wrote_zero.symm ?_
        (fun μ'' h => by rw [h]) ?_ (by omega) (by simp [Expr.cost])) ?_
      (by simp only [Expr.cost]; omega)
    · intro t μ'' ht hI
      subst hI
      refine locStoreLast (r+t) 0 ⟨rfl,?_⟩
        (locG_addv (by simp [Function.update_of_ne,f3]) (by simp) (by omega) hSpace)
        (locG_const (by omega)) (by omega) (by simp [Expr.cost])
      exact wrote_succ (f := fun _ => (0 : ℤ))
    · intro t μ'' _ _
      simp [Expr.Safe,Expr.val,Function.update_of_ne,f4]
    rintro σ rfl
    -- the flags of the row
    have hμ1row : ∀ q < W, μ1 (r+q) = 0 := fun q hq => wrote_done hq
    have hμ1out : ∀ z, Outside r W z → μ1 z = μa z := fun z hz => wrote_rest hz
    let I2 : ℕ → (ℕ → ℤ) → Prop := fun t μ'' =>
      (∀ q < W, μ'' (r+q) = if ∃ i < t, c i = q then 1 else 0) ∧ ∀ z, Outside r W z → μ'' z = μa z
    refine Ends.pieceThen (T₁ := m*(1+8+7)+1+5)
      (R := fun σ => σ.loc = Function.update (Function.update l2 5 W) 5 m ∧ I2 m σ.mem)
      (Ends.forMem I2 m 8 ⟨fun q hq => by simp [hμ1row q hq],hμ1out⟩ ?_
        (fun μ'' h => ⟨rfl,h⟩) ?_ (by omega) (by simp [Expr.cost])) ?_
      (by simp only [Expr.cost]; omega)
    · intro t μ'' ht ⟨hrow,hout⟩
      have hct := hc t ht
      have hsite : μ'' (ctx+7+t) = c t := by
        rw [hout _ (Or.inr (by omega)),hKa _ (by omega) (by omega) (by omega)]
        exact hCoords t ht
      have g1' : Function.update (Function.update l2 5 (W : ℤ)) 5 (t : ℤ) 1 = ((ctx+7 : ℕ) : ℤ) := by
        simp [Function.update_of_ne,f1]
      have g3' : Function.update (Function.update l2 5 (W : ℤ)) 5 (t : ℤ) 3 = r := by
        simp [Function.update_of_ne,f3]
      refine locStoreLast (r+c t) 1 ⟨rfl,?_,?_⟩
        (locG_addLoad (σ := ⟨_,μ''⟩) g3' g1' (by simp) hsite (by omega) (by omega) hSpace)
        (locG_const (by omega)) (by omega) (by simp [Expr.cost])
      · intro q hq
        dsimp only
        by_cases hqt : q = c t
        · subst hqt; rw [Function.update_self, if_pos ⟨t,by omega,rfl⟩]
        · rw [Function.update_of_ne (by omega),hrow q hq]
          congr 1
          apply propext
          constructor
          · rintro ⟨i,hi,he⟩; exact ⟨i,by omega,he⟩
          · rintro ⟨i,hi,he⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
            · exact ⟨i,hi,he⟩
            · subst hi; exact absurd he.symm hqt
      · intro z hz
        dsimp only
        rw [Function.update_of_ne (by unfold Outside at hz; omega)]; exact hout z hz
    · intro t μ'' _ _
      simp [Expr.Safe,Expr.val,Function.update_of_ne,f0]
    rintro ⟨l3,μ2⟩ ⟨hl3,hrow2,hout2⟩
    simp only at hl3
    subst hl3
    have k2 : Function.update (Function.update l2 5 (W : ℤ)) 5 (m : ℤ) 2 = ctx := by
      simp [Function.update_of_ne,f2]
    have k3 : Function.update (Function.update l2 5 (W : ℤ)) 5 (m : ℤ) 3 = r := by
      simp [Function.update_of_ne,f3]
    have k4 : Function.update (Function.update l2 5 (W : ℤ)) 5 (m : ℤ) 4 = W := by
      simp [Function.update_of_ne,f4]
    refine locStoreThen (ctx+1) ((r+W : ℕ) : ℤ) ?_ (locG_add k2 (by omega) hSpace)
      (locG_addv k3 k4 (by omega) hSpace) (by omega) (by simp only [Expr.cost]; omega)
    refine Ends.setVal (0 : ℤ) ?_ (locG_const (by omega)) (by simp only [Expr.cost]; omega)
    dsimp only
    have hout' : ∀ z, Outside r W z → z ≠ ctx+1 →
        Function.update μ2 (ctx+1) ((r+W : ℕ) : ℤ) z = μa z := by
      intro z hz h1'; rw [Function.update_of_ne h1']; exact hout2 z hz
    refine ⟨fun q hq => ?_,?_,?_,?_,fun z hz1 hz2 hza hzr hzw hzs => ?_⟩
    · rw [Function.update_of_ne (by omega)]; exact hrow2 q hq
    · rw [hout' _ (Or.inr (by omega)) (by omega),hμa,Function.update_of_ne (by omega)]
      simp [hret]
    · simp
    · rw [hout' _ (Or.inr (by omega)) (by omega),hμa]; simp
    · rw [hout' _ hzr hz1,hμa,Function.update_of_ne hz2,Function.update_of_ne hza]
      exact hμ' z hzw hzs
  -- the branch
  have hfl : ((ctx : ℤ)+((6 : ℕ) : ℤ)).toNat = ctx+6 := by omega
  refine Ends.iteThen ?_ ?_ ?_ (by simp only [Cond.cost,Expr.cost]; omega)
  · intro hOn
    have hflag : flag = true := by
      simp only [Cond.Holds,Expr.val,Op.eval,e2] at hOn
      rw [hfl,h6] at hOn
      cases flag <;> simp_all
    subst hflag
    let sel : Fin m → Fin W := fun i => ⟨c i,hc i i.isLt⟩
    have hT := selectorGoodRestrictionTest_meets (d := D+1) (dst := ctx+7+m)
      (scratch := ctx+7+m+m*m) (sites := ctx+7) (source := mat) (μ := μ) A sel L.hTest L.hRestrict
      L.hRow L.hDet L.hStage L.hFind L.hMaybeSwap L.hSwap L.hCopy L.hEliminate L.hAdd (by omega)
      hSpace hOne (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
      (Or.inr (by omega)) (Or.inl (by omega)) (hA rfl) (fun i => hCoords i i.isLt)
    refine Ends.callThen hT ?_ ?_ (by omega) (by simp only [Expr.cost,Cond.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    · rintro ret μ' ⟨hret,hsame⟩
      refine (hB ret μ' (by simp [locActVal,hret,sel]) (fun z hz1 hz2 => hsame z ⟨hz1,hz2⟩)).mono
        (by simp only [Expr.cost,Cond.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) (fun _ h => h)
    · have t3 : ((ctx : ℤ)+((3 : ℕ) : ℤ)).toNat = ctx+3 := by omega
      have t4 : ((ctx : ℤ)+((4 : ℕ) : ℤ)).toNat = ctx+4 := by omega
      have t5 : ((ctx : ℤ)+((5 : ℕ) : ℤ)).toNat = ctx+5 := by omega
      refine ⟨fun e he => ?_,?_⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;>
          simp [Expr.Safe,Expr.val,Op.eval,Limits.Addr,e0,e1,e2,abs_le] <;> omega
      · have t3' : ((ctx : ℤ)+3).toNat = ctx+3 := by omega
        have t4' : ((ctx : ℤ)+4).toNat = ctx+4 := by omega
        have t5' : ((ctx : ℤ)+5).toNat = ctx+5 := by omega
        simp [Expr.val,Op.eval,e0,e1,e2,t3,t4,t5,t3',t4',t5',h0,h3,h4,h5]
  · intro hOff
    have hflag : flag = false := by
      simp only [Cond.Holds,Expr.val,Op.eval,e2] at hOff
      rw [hfl,h6] at hOff
      cases flag <;> simp_all
    subst hflag
    refine Ends.setValThen 0 ?_ (locG_const (by omega)) (by simp only [Expr.cost,Cond.cost]; omega)
    exact (hB 0 μ (by simp [locActVal]) (fun _ _ _ => rfl)).mono
      (by simp only [Expr.cost,Cond.cost]; omega) (fun _ h => h)
  · simp [Cond.Safe,Expr.Safe,Expr.val,Op.eval,Limits.Addr,e2,abs_le]
    omega

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.locVisit_meets

end

/-! ### merged from `FrontierP_Cover_CatalogProcs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Small procedures of the catalog phase

* `pcStripBody`: `[n,src,dst]`, stores `mem[src+i]-1` at `dst+i` for `i < n`.
* `pcCtxBody`: writes the tester context of the concrete catalog scan.
-/

namespace APSPResearch
namespace Frontier

open Light

/-! ## Strip -/

def pcStripBody : Stmt :=
  .for 3 (v 0) (.store (v 2 +' v 3) (M (v 1 +' v 3) -' k 1)) ;;
  .set 0 (k 0)

theorem pcStrip_meets {lim : Limits} {P : Program} {d entry n src dst : ℕ} {μ : ℕ → ℤ}
    (tag : ℕ → ℤ) (hEntry : P[entry]? = some pcStripBody)
    (hTag : ∀ i < n, μ (src+i) = tag i ∧ 0 < tag i ∧ tag i ≤ lim.word)
    (hSrcFit : src+n ≤ lim.space) (hDstFit : dst+n ≤ lim.space)
    (hApart : Apart dst n src n)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) :
    Meets lim P entry d [n,src,dst] μ (45*n+20)
      (fun _ out => (∀ i < n, out (dst+i) = tag i-1) ∧ SameOutside μ out dst n) := by
  apply Meets.of_body hEntry
  let value (i : ℕ) : ℤ := tag i-1
  let inv (j : ℕ) (mem : ℕ → ℤ) := mem = wrote μ dst value j
  have hn : (n : ℤ) ≤ lim.word := by omega
  unfold pcStripBody
  refine Ends.next (45*n+10)
    (Ends.forScratch [] inv n 32 wrote_zero.symm ?_ ?_ ?_
      (by simp) (by simp) hn ?_) ?_
  · intro j loc mem hj hm
    unfold inv at hm
    subst mem
    obtain ⟨hValue,hPos,hBound⟩ := hTag j hj
    have hValue' : wrote μ dst value j (src+j) = tag j :=
      (wrote_rest (by unfold Apart at hApart; unfold Outside; omega)).trans hValue
    have hValueInt : wrote μ dst value j ((src : ℤ)+(j : ℤ)).toNat = tag j := by
      rw [← Nat.cast_add,Int.toNat_natCast,hValue']
    refine Ends.storeTo (dst+j) (value j) ?_ ?_ (by light_time)
    · exact wrote_succ (μ := μ) (dst := dst) (f := value) (j := j)
    · light_side [hValue',hValueInt,value,Nat.cast_add]
  · intro loc mem h
    unfold inv at h
    subst mem
    exact Ends.setTo 0 ⟨fun _ hi => wrote_done (μ := μ) (f := value) hi,
      fun _ hi => wrote_rest (μ := μ) (f := value) hi⟩ (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    omega
  · light_time

theorem pcStrip_initialized {lim : Limits} {P : Program} {d t n src dst : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (h : Exec lim P d pcStripBody ⟨frame [n,src,dst],μ⟩ out t)
    (hSrc : oracleLightDenseSpan ready src n) :
    ∃ final, OracleNativeInitializedExec lim P d pcStripBody ⟨frame [n,src,dst],μ⟩ out t
      ready final ∧ oracleLightDenseSpan final dst n := by
  unfold pcStripBody at h ⊢
  cases h with | seq hFor hRet =>
  cases hRet with | set hr =>
  obtain ⟨final,hTrack,hWrite⟩ := oracleTrackedStoreFor_initialized (by decide)
    (fun i => ({(dst : ℤ)+i} : Set ℤ)) hFor (ready := ready) (by
      intro τ live hLoc hLive h0 hlt
      have h1 : τ.loc 1 = src := by rw [hLoc 1 (by decide)]; simp [frame]
      have h2 : τ.loc 2 = dst := by rw [hLoc 2 (by decide)]; simp [frame]
      have hlt' : τ.loc 3 < n := by simpa [frame] using hlt
      refine ⟨⟨trivial,trivial⟩,⟨⟨⟨trivial,trivial⟩,?_⟩,trivial⟩,?_⟩
      · simp only [Expr.val,Op.eval,h1]
        exact hLive (hSrc _ h0 hlt')
      · rw [Set.singleton_subset_iff]
        simp only [Expr.val,Op.eval,h2]
        exact Set.mem_insert _ _)
  refine ⟨final,.seq hTrack (.set hr trivial),?_⟩
  intro i hi hj
  exact hWrite i hi (by simpa [frame] using hj) (Set.mem_singleton _)

/-! ## The tester context -/

/-- ABI `[mat,M,W,k,S,ctx,dst,cursor,fr]`. Writes
`[mat, mat+M·W, k, fr, fr+W, S, fr+2W, fr+2W+W²+W]` at `ctx` and `cursor, dst` at `ctx+16`. -/
def pcCtxBody : Stmt :=
  .store (v 5) (v 0) ;;
  .store (v 5 +' k 1) (v 0 +' v 1 *' v 2) ;;
  .store (v 5 +' k 2) (v 3) ;;
  .store (v 5 +' k 3) (v 8) ;;
  .store (v 5 +' k 4) (v 8 +' v 2) ;;
  .store (v 5 +' k 5) (v 4) ;;
  .store (v 5 +' k 6) (v 8 +' v 2 +' v 2) ;;
  .store (v 5 +' k 7) (v 8 +' v 2 +' v 2 +' v 2 *' v 2 +' v 2) ;;
  .store (v 5 +' k 16) (v 7) ;;
  .store (v 5 +' k 17) (v 6) ;;
  .set 0 (k 0)

set_option maxHeartbeats 1000000 in
theorem pcCtx_meets {lim : Limits} {P : Program} {d entry mat m W k S ctx dst cursor fr : ℕ}
    {μ : ℕ → ℤ} (hEntry : P[entry]? = some pcCtxBody)
    (hCtx : ctx+18 ≤ lim.space) (hMat : mat+m*W ≤ lim.space) (_hS : S ≤ lim.space)
    (hFr : fr+W+W+W*W+W ≤ lim.space) (_hDst : dst ≤ lim.space) (_hCur : cursor ≤ lim.space)
    (_hK : k ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P entry d [mat,m,W,k,S,ctx,dst,cursor,fr] μ 200
      (fun _ out => Seg out ctx [mat,mat+m*W,k,fr,fr+W,S,fr+W+W,fr+W+W+W*W+W] ∧
        out (ctx+16) = cursor ∧ out (ctx+17) = dst ∧
        ∀ z, z < ctx ∨ ctx+18 ≤ z → out z = μ z) := by
  have hmW : m*W ≤ lim.space := by omega
  have hWW : W*W ≤ lim.space := by omega
  have hc (i : ℕ) : ((ctx : ℤ)+i).toNat = ctx+i := by omega
  apply Meets.of_body hEntry
  unfold pcCtxBody
  light_store ctx (mat : ℤ)
  light_store (ctx+1) ((mat+m*W : ℕ) : ℤ) using Nat.cast_mul
  light_store (ctx+2) (k : ℤ)
  light_store (ctx+3) (fr : ℤ)
  light_store (ctx+4) ((fr+W : ℕ) : ℤ)
  light_store (ctx+5) (S : ℤ)
  light_store (ctx+6) ((fr+W+W : ℕ) : ℤ)
  light_store (ctx+7) ((fr+W+W+W*W+W : ℕ) : ℤ) using Nat.cast_mul
  light_store (ctx+16) (cursor : ℤ)
  light_store (ctx+17) (dst : ℤ)
  refine Ends.setTo 0 ⟨?_,?_,?_,?_⟩ (by light_side) (by light_time)
  · intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    interval_cases i <;>
      simp (disch := omega) only [Nat.add_zero,Function.update_self,Function.update_of_ne,
        List.getElem_cons_zero,List.getElem_cons_succ]
    all_goals (push_cast; ring)
  · simp (disch := omega) only [Function.update_self,Function.update_of_ne]
  · simp (disch := omega) only [Function.update_self]
  · intro z hz
    simp (disch := omega) only [Function.update_of_ne]

theorem pcCtx_initialized {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State}
    (h : Exec lim P d pcCtxBody σ σ' t) (r : Set ℤ) :
    ∃ r', OracleNativeInitializedExec lim P d pcCtxBody σ σ' t r r' :=
  oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) h
    (by intro p body hp; simp at hp) (by decide) r

theorem pcPowers_initialized {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State}
    (h : Exec lim P d walshFrequencyPowersBody σ σ' t) (r : Set ℤ) :
    ∃ r', OracleNativeInitializedExec lim P d walshFrequencyPowersBody σ σ' t r r' :=
  oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) h
    (by intro p body hp; simp at hp) (by decide) r

/-! ## The phase's main procedure -/

/-- ABI `[mat,M,W,k,cap,cat,S,ctx,sites,dst,cursor,fr,len]`, with `W = M+k`, `cap = W.choose M`,
`ctx = S+W`, `sites = ctx+18`, `dst = sites+M`, `cursor = dst+cap`, `fr = cursor+1` and
`len = pcScanLen M k`. Fills `[S,S+len)`, writes the powers table at `S` and the tester context
at `ctx`, runs the concrete scan, stores the count at `cat` and the stripped masks after it. -/
def pcCatalogMainBody (pFill pPow pCtx pScan pStrip : ℕ) : Stmt :=
  .call pFill [v 6,v 12,k 0] 13 ;;
  .call pPow [v 6,v 2] 13 ;;
  .call pCtx [v 0,v 1,v 2,v 3,v 6,v 7,v 9,v 10,v 11] 13 ;;
  .call pScan [v 1,v 2,v 8,v 7,v 10] 13 ;;
  .store (v 5) (v 13) ;;
  .call pStrip [v 13,v 9,v 5 +' k 1] 14 ;;
  .set 0 (k 0)

/-- The argument list of the main procedure. -/
def pcCatalogMainArgs (mat m k cat S : ℕ) : List ℤ :=
  let n := m+k
  let cap := n.choose m
  [mat,m,n,k,cap,cat,S,S+n,S+n+18,S+n+18+m,S+n+18+m+cap,S+n+18+m+cap+1,
    n+18+m+cap+1+selectorGoodCandidateScratch n]

/-- Length of the filled scan region. -/
abbrev pcScanLen (m k : ℕ) : ℕ :=
  (m+k)+18+m+(m+k).choose m+1+selectorGoodCandidateScratch (m+k)

def pcCatalogMainTime (m k : ℕ) : ℕ :=
  selectorGoodCatalogConcreteTime m k+13*pcScanLen m k+45*(m+k).choose m+30*(m+k)+1000

theorem pcCatalogPrefix_mem {m k : ℕ} (M : APSP.PriceCertificate.BinaryLocatorMatrixPair m k)
    {z : ℤ} (hz : z ∈ selectorGoodCatalogPrefix (selectorGoodLocatorTag M) ((m+k).choose m)) :
    0 < z ∧ z ≤ ((2^(m+k) : ℕ) : ℤ) := by
  unfold selectorGoodCatalogPrefix at hz
  obtain ⟨hz,hpos⟩ := List.mem_filter.mp hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  refine ⟨by simpa using hpos,?_⟩
  unfold selectorGoodLocatorTag
  split
  · rename_i hj'
    let s := selectorGoodLocatorRank m k ⟨j,hj'⟩
    have hBound : selectorPhysicalGoodMask s+1 ≤ 2^(m+k) :=
      (walshWordIndex (m+k) (fun i => decide (i ∈ s.val))).isLt
    dsimp only
    split
    · exact_mod_cast hBound
    · positivity
  · positivity

set_option maxHeartbeats 4000000 in
theorem pcCatalogMain_meets {lim : Limits} {P : Program}
    {d entry pFill pPow pCtx pScan pStrip mat m k cat S : ℕ} {μ : ℕ → ℤ}
    (Mx : APSP.PriceCertificate.BinaryLocatorMatrixPair m k)
    (hEntry : P[entry]? = some (pcCatalogMainBody pFill pPow pCtx pScan pStrip))
    (hFill : P[pFill]? = some fillBody) (hPowCode : P[pPow]? = some walshFrequencyPowersBody)
    (hCtxCode : P[pCtx]? = some pcCtxBody) (L : SelectorGoodCatalogScanLinks P pScan)
    (hStripCode : P[pStrip]? = some pcStripBody)
    (hDepth : d+12 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 17 ≤ lim.word)
    (hWord : ((2^(m+k) : ℕ) : ℤ) ≤ lim.word)
    (hMatCat : mat+(m+k)*(m+k) ≤ cat) (hCatS : cat+1+(m+k).choose m ≤ S)
    (hRoom : S+pcScanLen m k ≤ lim.space)
    (hA : ∀ i q, μ (mat+i.val*(m+k)+q.val) = ((Mx.1 i q).val : ℤ))
    (hB : ∀ i q, μ (mat+m*(m+k)+i.val*(m+k)+q.val) = ((Mx.2 i q).val : ℤ)) :
    let tags := selectorGoodCatalogPrefix (selectorGoodLocatorTag Mx) ((m+k).choose m)
    Meets lim P entry d (pcCatalogMainArgs mat m k cat S) μ
      (pcCatalogMainTime m k)
      (fun _ out => out cat = (tags.length : ℤ) ∧
        (∀ i (hi : i < tags.length), out (cat+1+i) = tags[i]-1) ∧
        ∀ z < cat, out z = μ z) := by
  intro tags
  set n := m+k with hn
  set cap := n.choose m with hcap
  set span := selectorGoodCandidateScratch n with hspan
  have hSpanEq : span = n*n+4*n := rfl
  have hmn : m*n ≤ n*n := Nat.mul_le_mul_right n (by omega)
  have hkn : k*n ≤ n*n := Nat.mul_le_mul_right n (by omega)
  have hmkn : m*n+k*n = n*n := by rw [← Nat.add_mul]
  have hN2 : n ≤ 2^n := (Nat.lt_two_pow_self).le
  have hCap2 : cap ≤ 2^n := by
    rw [hcap]; exact Nat.choose_le_two_pow n m
  have hTagsLen : tags.length ≤ cap := by
    rw [selectorGoodCatalogPrefix_length]
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  let ctx := S+n
  let sites := ctx+18
  let dst := sites+m
  let cursor := dst+cap
  let fr := cursor+1
  let fin := fr+(n*n+4*n)
  have hFin : fin = S+pcScanLen m k := by
    simp only [fin,fr,cursor,dst,sites,ctx,pcScanLen]; rw [← hn,← hcap,← hspan,hSpanEq]; omega
  apply Meets.of_body hEntry
  unfold pcCatalogMainBody pcCatalogMainTime pcCatalogMainArgs
  have e1 : (m+k).choose m = cap := rfl
  have e2 : selectorGoodCandidateScratch (m+k) = n*n+4*n := rfl
  have e3 : pcScanLen m k = n+18+m+cap+1+(n*n+4*n) := rfl
  have hLenW : ((pcScanLen m k : ℕ) : ℤ) ≤ lim.word := by omega
  light_call (fill_meets (d := d+1) (μ := μ) (dst := S) (n := pcScanLen m k) (x := 0) hFill hSpace
    (by omega)) using fillTime with _ μ1 ⟨hZero,hFillFrame⟩
  have hPowFit : ((2^n : ℕ) : ℤ) ≤ lim.word := hWord
  light_call (walshFrequencyPowers_meets (d := d+1) (μ := μ1) (dst := S) (bits := n) hPowCode
    (by omega) hSpace hPowFit) with _ μ2 ⟨_,hPow2,hPowFrame⟩
  light_call (pcCtx_meets (d := d+1) (μ := μ2) (mat := mat) (m := m) (W := n) (k := k) (S := S)
    (ctx := ctx) (dst := dst) (cursor := cursor) (fr := fr) hCtxCode (by omega)
    (by nlinarith) (by omega) (by simp only [fr,cursor,dst,sites,ctx] at hFin ⊢; omega) (by omega)
    (by omega) (by omega) hSpace) with _ μ3 ⟨hSeg3,h16,h17,hCtxFrame⟩
  -- the memory before the scan
  have hKeep3 (z : ℕ) (hz : z < S) : μ3 z = μ z := by
    rw [hCtxFrame z (Or.inl (by omega)),hPowFrame z (Or.inl hz),hFillFrame z (Or.inl hz)]
  have hSrcIndex (rows : ℕ) (src : ℕ) (i : Fin rows) (q : Fin n) (hSrc : src+rows*n ≤ S) :
      src+i.val*n+q.val < S := by
    have hI := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at hI
    have hQ := q.isLt
    omega
  have hA3 (i : Fin m) (q : Fin n) : μ3 (mat+i.val*n+q.val) = ((Mx.1 i q).val : ℤ) :=
    (hKeep3 _ (hSrcIndex m mat i q (by omega))).trans (hA i q)
  have hB3 (i : Fin k) (q : Fin n) : μ3 (mat+m*n+i.val*n+q.val) = ((Mx.2 i q).val : ℤ) :=
    (hKeep3 _ (hSrcIndex k (mat+m*n) i q (by omega))).trans (hB i q)
  have hPow3 (i : ℕ) (hi : i < n) : μ3 (S+i) = ((2^i : ℕ) : ℤ) :=
    (hCtxFrame _ (Or.inl (by omega))).trans (hPow2 i hi)
  have hScan := selectorGoodCatalogConcrete_meets (d := d+1) (μ := μ3) (srcLeft := mat)
    (srcRight := mat+m*n) (sites := sites) (powers := S) (ctx := ctx) Mx L (by omega) hSpace hSmall
    hWord (by change mat+m*n ≤ sites; omega) (by change mat+m*n+k*n ≤ sites; omega)
    (by omega) (by omega)
    (by change sites+m+cap+1+(n*n+4*n) ≤ lim.space; omega) hA3 hB3 hPow3 hSeg3 h16 h17
  light_call hScan using selectorGoodCatalogConcreteTime with _ μ4 ⟨rfl,hStream,hScanFrame⟩
  have hCard : (Finset.univ.filter (fun s : WalshBandBlock m k =>
      APSP.PriceCertificate.binaryLocatorGood Mx s)).card = tags.length :=
    (selectorGoodLocatorCatalog_card Mx).symm
  light_store cat ((tags.length : ℕ) : ℤ) using hCard
  have hTag (i : ℕ) (hi : i < tags.length) :
      Function.update μ4 cat ((tags.length : ℕ) : ℤ) (dst+i) = tags.getD i 0 ∧
        0 < tags.getD i 0 ∧ tags.getD i 0 ≤ lim.word := by
    rw [Function.update_of_ne (by omega),List.getD_eq_getElem _ _ hi]
    have hMem := pcCatalogPrefix_mem Mx (List.getElem_mem hi)
    exact ⟨hStream.2 i hi,hMem.1,hMem.2.trans hWord⟩
  light_call (pcStrip_meets (d := d+1) (n := tags.length) (src := dst) (dst := cat+1)
    (fun i => tags.getD i 0) hStripCode hTag (by omega) (by omega) (Or.inl (by omega)) hSpace
    (by omega)) using hCard with _ μ6 ⟨hStripVals,hStripFrame⟩
  refine Ends.setTo 0 ⟨?_,?_,?_⟩ (by light_side) (by light_time)
  · dsimp only
    rw [hStripFrame cat (Or.inl (by omega)),Function.update_self]
  · intro i hi
    dsimp only
    rw [hStripVals i hi,List.getD_eq_getElem _ _ hi]
  · intro z hz
    dsimp only
    rw [hStripFrame z (Or.inl (by omega)),Function.update_of_ne (by omega),
      hScanFrame z (by omega),hKeep3 z (by omega)]

/-! ## Initialization of the main procedure -/

theorem pcCall_post {lim : Limits} {P : Program} {d t p x T : ℕ} {args : List Expr}
    {vals : List ℤ} {σ out : State} {Q : ℤ → (ℕ → ℤ) → Prop}
    (hv : args.map (·.val σ) = vals) (hMeets : Meets lim P p (d+1) vals σ.mem T Q)
    (h : Exec lim P d (.call p args x) σ out t) : Q (out.loc x) out.mem :=
  oracleLightNativeCall_post (by rw [hv]; exact hMeets) h

theorem pcCall_init {lim : Limits} {P : Program} {d t p x : ℕ} {args : List Expr} {body : Stmt}
    {vals : List ℤ} {σ out : State} {live : Set ℤ} {R : Set ℤ → Prop}
    (hv : args.map (·.val σ) = vals) (hCode : P[p]? = some body)
    (hReads : ∀ e ∈ args, OracleNativeExpressionReads σ live e)
    (h : Exec lim P d (.call p args x) σ out t)
    (hBody : ∀ out' t', Exec lim P (d+1) body ⟨frame vals,σ.mem⟩ out' t' →
      ∃ r', OracleNativeInitializedExec lim P (d+1) body ⟨frame vals,σ.mem⟩ out' t' live r' ∧ R r') :
    ∃ r', OracleNativeInitializedExec lim P d (.call p args x) σ out t live r' ∧ R r' := by
  cases h with | call hSafe hC hD hRun =>
  rw [hCode,Option.some.injEq] at hC
  cases hC
  rw [hv] at hRun
  obtain ⟨r',hT,hR⟩ := hBody _ _ hRun
  exact ⟨r',.call hSafe hReads hCode hD (by rw [hv]; exact hT),hR⟩

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierP_Cover_CatalogMain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Initialized execution of the catalog phase's main procedure
-/

namespace APSPResearch
namespace Frontier

open Light

theorem pcStore_init {lim : Limits} {P : Program} {d t : ℕ} {a e : Expr} {σ σ' : State}
    {r : Set ℤ} {z : ℤ} (h : Exec lim P d (.store a e) σ σ' t)
    (ha : OracleNativeExpressionReads σ r a) (he : OracleNativeExpressionReads σ r e)
    (hv : a.val σ = z) :
    OracleNativeInitializedExec lim P d (.store a e) σ σ' t r (insert z r) := by
  cases h with | store hA hE hAddr =>
  rw [← hv]
  exact .store hA hE hAddr ha he

set_option maxHeartbeats 8000000 in
theorem pcCatalogMain_initialized {lim : Limits} {P : Program}
    {d t pFill pPow pCtx pScan pStrip mat m k cat S : ℕ} {μ : ℕ → ℤ} {out : State}
    {ready : Set ℤ}
    (Mx : APSP.PriceCertificate.BinaryLocatorMatrixPair m k)
    (hFill : P[pFill]? = some fillBody) (hPowCode : P[pPow]? = some walshFrequencyPowersBody)
    (hCtxCode : P[pCtx]? = some pcCtxBody) (L : SelectorGoodCatalogScanLinks P pScan)
    (hStripCode : P[pStrip]? = some pcStripBody)
    (hDepth : d+12 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 17 ≤ lim.word)
    (hWord : ((2^(m+k) : ℕ) : ℤ) ≤ lim.word)
    (hMatCat : mat+(m+k)*(m+k) ≤ cat) (hCatS : cat+1+(m+k).choose m ≤ S)
    (hRoom : S+pcScanLen m k ≤ lim.space)
    (hA : ∀ i q, μ (mat+i.val*(m+k)+q.val) = ((Mx.1 i q).val : ℤ))
    (hB : ∀ i q, μ (mat+m*(m+k)+i.val*(m+k)+q.val) = ((Mx.2 i q).val : ℤ))
    (hMatLive : oracleLightDenseSpan ready mat ((m+k)*(m+k) : ℕ))
    (h : Exec lim P d (pcCatalogMainBody pFill pPow pCtx pScan pStrip)
      ⟨frame (pcCatalogMainArgs mat m k cat S),μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (pcCatalogMainBody pFill pPow pCtx pScan pStrip)
      ⟨frame (pcCatalogMainArgs mat m k cat S),μ⟩ out t ready final ∧
      oracleLightDenseSpan final cat
        (1+(selectorGoodCatalogPrefix (selectorGoodLocatorTag Mx) ((m+k).choose m)).length : ℕ) := by
  set tags := selectorGoodCatalogPrefix (selectorGoodLocatorTag Mx) ((m+k).choose m) with htags
  set n := m+k with hn
  set cap := n.choose m with hcap
  have e1 : (m+k).choose m = cap := rfl
  have e2 : selectorGoodCandidateScratch (m+k) = n*n+4*n := rfl
  have e3 : pcScanLen m k = n+18+m+cap+1+(n*n+4*n) := rfl
  have hmn : m*n ≤ n*n := Nat.mul_le_mul_right n (by omega)
  have hkn : k*n ≤ n*n := Nat.mul_le_mul_right n (by omega)
  have hmkn : m*n+k*n = n*n := by rw [← Nat.add_mul]
  have hTagsLen : tags.length ≤ cap := by
    rw [htags,selectorGoodCatalogPrefix_length]
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  let ctx := S+n
  let sites := ctx+18
  let dst := sites+m
  let cursor := dst+cap
  let fr := cursor+1
  let len := pcScanLen m k
  have hArgs : pcCatalogMainArgs mat m k cat S = [mat,m,n,k,cap,cat,S,ctx,sites,dst,cursor,fr,len] := by
    simp only [pcCatalogMainArgs,ctx,sites,dst,cursor,fr,len,pcScanLen]; push_cast; rfl
  rw [hArgs] at h ⊢
  unfold pcCatalogMainBody at h ⊢
  cases h with | seq hF h =>
  cases h with | seq hP h =>
  cases h with | seq hC h =>
  cases h with | seq hS h =>
  cases h with | seq hSt h =>
  cases h with | seq hR h0 =>
  have hLenRoom : S+len ≤ lim.space := hRoom
  have hFin : fr+(n*n+4*n) = S+len := by simp only [fr,cursor,dst,sites,ctx,len]; omega
  -- fill
  have hvF : [v 6,v 12,Light.k 0].map (·.val ⟨frame [mat,m,n,k,cap,cat,S,ctx,sites,dst,cursor,fr,len],μ⟩) =
      [(S : ℤ),(len : ℤ),0] := by simp [Expr.val,frame]
  obtain ⟨hZero,hFillFrame⟩ := pcCall_post hvF
    (fill_meets (d := d+1) (μ := μ) (dst := S) (n := len) (x := 0) hFill hSpace hLenRoom) hF
  obtain ⟨r1,hT1,hSpan1⟩ := pcCall_init (R := fun r => oracleLightDenseSpan r S len) hvF hFill
    (by simp [OracleNativeExpressionReads]) hF (by
      intro out' t' hRun
      obtain ⟨r',hT,hW⟩ := oracleLightFill_initialized (r := ready) hRun
      exact ⟨r',hT,fun i hi hl => by simpa [frame] using hW i hi (by simpa [frame] using hl)⟩)
  cases hF with | call _ _ _ _ =>
  -- powers
  have hPowFit : ((2^n : ℕ) : ℤ) ≤ lim.word := hWord
  obtain ⟨_,hPow2,hPowFrame⟩ := pcCall_post (vals := [(S : ℤ),(n : ℤ)])
    (by simp [Expr.val,frame,Function.update_of_ne])
    (walshFrequencyPowers_meets (d := d+1) (dst := S) (bits := n) hPowCode (by omega) hSpace hPowFit) hP
  obtain ⟨r2,hT2,-⟩ := pcCall_init (R := fun _ => True) (vals := [(S : ℤ),(n : ℤ)])
    (by simp [Expr.val,frame,Function.update_of_ne]) hPowCode
    (by simp [OracleNativeExpressionReads]) hP (by
      intro out' t' hRun
      obtain ⟨r',hT⟩ := pcPowers_initialized hRun r1
      exact ⟨r',hT,trivial⟩)
  cases hP with | call _ _ _ _ =>
  -- context
  obtain ⟨hSeg3,h16,h17,hCtxFrame⟩ := pcCall_post
    (vals := [(mat : ℤ),(m : ℤ),(n : ℤ),(k : ℤ),(S : ℤ),(ctx : ℤ),(dst : ℤ),(cursor : ℤ),(fr : ℤ)])
    (by simp [Expr.val,frame,Function.update_of_ne])
    (pcCtx_meets (d := d+1) (mat := mat) (m := m) (W := n) (k := k) (S := S)
    (ctx := ctx) (dst := dst) (cursor := cursor) (fr := fr) hCtxCode (by omega)
    (by nlinarith) (by omega) (by omega) (by omega) (by omega) (by omega) hSpace) hC
  obtain ⟨r3,hT3,-⟩ := pcCall_init (R := fun _ => True)
    (vals := [(mat : ℤ),(m : ℤ),(n : ℤ),(k : ℤ),(S : ℤ),(ctx : ℤ),(dst : ℤ),(cursor : ℤ),(fr : ℤ)])
    (by simp [Expr.val,frame,Function.update_of_ne]) hCtxCode
    (by simp [OracleNativeExpressionReads]) hC (by
      intro out' t' hRun
      obtain ⟨r',hT⟩ := pcCtx_initialized hRun r2
      exact ⟨r',hT,trivial⟩)
  cases hC with | call _ _ _ _ =>
  -- the memory and live cells before the scan
  have hR13 : r1 ⊆ r3 := hT2.keeps.trans hT3.keeps
  have hReg (a l : ℕ) (ha : S ≤ a) (hl : a+l ≤ S+len) : oracleLightDenseSpan r3 a l :=
    pcDenseSpan_mono (pcDenseSpan_sub hSpan1 ha hl) hR13
  have hMat3 (a l : ℕ) (ha : mat ≤ a) (hl : a+l ≤ mat+n*n) : oracleLightDenseSpan r3 a l :=
    pcDenseSpan_mono (pcDenseSpan_sub hMatLive ha hl) (hT1.keeps.trans hR13)
  have hSrcIndex (rows : ℕ) (src : ℕ) (i : Fin rows) (q : Fin n) (hSrc : src+rows*n ≤ S) :
      src+i.val*n+q.val < S := by
    have hI := Nat.mul_le_mul_right n i.isLt
    rw [Nat.succ_mul] at hI
    have hQ := q.isLt
    omega
  have hKeep3 (z : ℕ) (hz : z < S) := (hCtxFrame z (Or.inl (by omega))).trans
    ((hPowFrame z (Or.inl hz)).trans (hFillFrame z (Or.inl hz)))
  obtain ⟨r4,hT4,-⟩ := pcCall_init (R := fun _ => True)
    (vals := [(m : ℤ),(n : ℤ),(sites : ℤ),(ctx : ℤ),(cursor : ℤ)])
    (by simp [Expr.val,frame,Function.update_of_ne]) L.collectCode
    (by simp [OracleNativeExpressionReads]) hS (by
      intro out' t' hRun
      have E : PCScanEnv lim Mx mat (mat+m*n) sites S ctx dst cursor fr (fr+n) (fr+n+n)
          (fr+n+n+n*n+n) _ r3 :=
        { space := hSpace, small := hSmall, word := hWord
          leftLe := by change mat+m*n ≤ sites; omega
          rightLe := by change mat+m*n+k*n ≤ sites; omega
          powLe := by omega
          ctxLe := by omega
          hDst := rfl, hCur := rfl, hFr := rfl, hOm := rfl, hWk := rfl, hSc := rfl
          room := by change fr+(n*n+4*n) ≤ lim.space; omega
          A := fun i q => (hKeep3 _ (hSrcIndex m mat i q (by omega))).trans (hA i q)
          B := fun i q => (hKeep3 _ (hSrcIndex k (mat+m*n) i q (by omega))).trans (hB i q)
          pow := fun i hi => (hCtxFrame _ (Or.inl (by omega))).trans (hPow2 i hi)
          seg := hSeg3
          curField := h16
          dstField := h17
          leftLive := hMat3 mat (m*n) le_rfl (by omega)
          rightLive := hMat3 (mat+m*n) (k*n) (by omega) (by omega)
          powLive := hReg S n le_rfl (by omega)
          ctxLive := hReg ctx 18 (by omega) (by omega)
          regionLive := hReg sites (m+cap+1+(n*n+4*n)) (by omega) (by omega) }
      obtain ⟨fin,hT⟩ := pcCatalogScan_initialized L E (by omega) hRun
      exact ⟨fin,hT,trivial⟩)
  have hScanMeets := selectorGoodCatalogConcrete_meets (d := d+1) (srcLeft := mat)
    (srcRight := mat+m*n) (sites := sites) (powers := S) (ctx := ctx) Mx L (by omega) hSpace hSmall
    hWord (by change mat+m*n ≤ sites; omega) (by change mat+m*n+k*n ≤ sites; omega)
    (by omega) (by omega) (by change sites+m+cap+1+(n*n+4*n) ≤ lim.space; omega)
    (fun i q => (hKeep3 _ (hSrcIndex m mat i q (by omega))).trans (hA i q))
    (fun i q => (hKeep3 _ (hSrcIndex k (mat+m*n) i q (by omega))).trans (hB i q))
    (fun i hi => (hCtxFrame _ (Or.inl (by omega))).trans (hPow2 i hi)) hSeg3 h16 h17
  obtain ⟨hRet,hStream,hScanFrame⟩ := pcCall_post
    (vals := [(m : ℤ),(n : ℤ),(sites : ℤ),(ctx : ℤ),(cursor : ℤ)])
    (by simp [Expr.val,frame,Function.update_of_ne]) hScanMeets hS
  have hCard : (Finset.univ.filter (fun s : WalshBandBlock m k =>
      APSP.PriceCertificate.binaryLocatorGood Mx s)).card = tags.length :=
    (selectorGoodLocatorCatalog_card Mx).symm
  rw [hCard] at hRet
  cases hS with | call _ _ _ _ =>
  simp only [Function.update_self] at hRet
  have hT5 := pcStore_init (r := r4) (z := cat) hSt trivial trivial
    (by simp [Expr.val,frame,Function.update_of_ne])
  have hR14 : r1 ⊆ r4 := hR13.trans hT4.keeps
  have hSrc5 : oracleLightDenseSpan (insert (cat : ℤ) r4) dst tags.length :=
    pcDenseSpan_mono (pcDenseSpan_mono (pcDenseSpan_sub hSpan1 (by omega) (by omega)) hR14)
      (Set.subset_insert _ _)
  cases hSt with | store _ _ _ =>
  obtain ⟨r6,hT6,hSpan6⟩ := pcCall_init
    (R := fun r => oracleLightDenseSpan r ((cat+1 : ℕ) : ℤ) (tags.length : ℤ))
    (vals := [(tags.length : ℤ),(dst : ℤ),((cat+1 : ℕ) : ℤ)])
    (by simp [Expr.val,frame,Function.update_of_ne,hRet]) hStripCode
    (by simp [OracleNativeExpressionReads]) hR (by
      intro out' t' hRun
      exact pcStrip_initialized hRun hSrc5)
  cases hR with | call _ _ _ _ =>
  cases h0 with | set hs0 =>
  refine ⟨r6,.seq hT1 (.seq hT2 (.seq hT3 (.seq hT4 (.seq hT5 (.seq hT6 (.set hs0 trivial)))))),?_⟩
  intro i hi hl
  rcases (show i = 0 ∨ 0 < i by omega) with h0 | hpos
  · subst h0
    simpa using hT6.keeps (Set.mem_insert (cat : ℤ) r4)
  · have := hSpan6 (i-1) (by omega) (by push_cast at hl ⊢; omega)
    convert this using 1
    push_cast
    ring

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierP_Cover_LocScan` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The subset scan of the locator table and act phases

The visitor loop runs `locVisitBody` once per `M`-subset of `Fin W`, in the order of
`selectorSubsetSequence`; after visit `j` the row `j` of the flag table and the act bit `j` are
written. This file proves the loop's `Meets` and its initialized execution.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

theorem locMeets_mono {lim : Limits} {P : Program} {p d : ℕ} {vals : List ℤ} {μ : ℕ → ℤ}
    {T T' : ℕ} {Q Q' : ℤ → (ℕ → ℤ) → Prop} (h : Meets lim P p d vals μ T Q) (hT : T ≤ T')
    (hQ : ∀ r out, Q r out → Q' r out) : Meets lim P p d vals μ T' Q' := by
  obtain ⟨body,hb,hE⟩ := h
  exact ⟨body,hb,hE.mono hT (fun σ h => hQ _ _ h)⟩

/-- The coordinates of subset `j`. -/
abbrev locCo {m W : ℕ} (hk : m ≤ W) (j : ℕ) : ℕ → ℕ := (selectorSubsetSequence hk j).coords

theorem locCo_lt {m W : ℕ} (hk : m ≤ W) (j : ℕ) : ∀ i < m, locCo hk j i < W :=
  fun i hi => (selectorSubsetSequence hk j).coords_valid.1 i hi

/-- The act bit of subset `j`. -/
def locActAt (flag : Bool) {m W : ℕ} (A : Matrix (Fin m) (Fin W) (ZMod 2)) (hk : m ≤ W) (j : ℕ) : ℤ :=
  locActVal flag A (locCo hk j) (locCo_lt hk j)

/-- The flag row of subset `j`. -/
def locRow {m W : ℕ} (hk : m ≤ W) (j q : ℕ) : ℤ := if ∃ i < m, locCo hk j i = q then 1 else 0

/-- Layout of the scan: matrix, table rows, act cells, context, coordinates, work, scratch. -/
structure LocLay (lim : Limits) (m W tab act mat ctx : ℕ) : Prop where
  space : (lim.space : ℤ) ≤ lim.word
  one : 1 ≤ lim.word
  mW : m ≤ W
  wW : (W : ℤ) ≤ lim.word
  matTab : mat+m*W ≤ tab
  tabAct : tab+W.choose m*W ≤ act
  actCtx : act+W.choose m ≤ ctx
  room : ctx+7+m+m*m+m ≤ lim.space

/-- The scan's invariant after `j` visits, from the loop-entry memory `μ`. -/
structure LocAcc (m W tab act mat ctx : ℕ) (flag : Bool) (A : Matrix (Fin m) (Fin W) (ZMod 2))
    (hk : m ≤ W) (μ : ℕ → ℤ) (j : ℕ) (mem : ℕ → ℤ) : Prop where
  f0 : mem ctx = W
  f1 : mem (ctx+1) = ((tab+j*W : ℕ) : ℤ)
  f2 : mem (ctx+2) = ((act+j : ℕ) : ℤ)
  f3 : mem (ctx+3) = mat
  f4 : mem (ctx+4) = ((ctx+7+m : ℕ) : ℤ)
  f5 : mem (ctx+5) = ((ctx+7+m+m*m : ℕ) : ℤ)
  f6 : mem (ctx+6) = (flag.toNat : ℤ)
  rows : ∀ i < j, ∀ q < W, mem (tab+i*W+q) = locRow hk i q
  acts : ∀ i < j, mem (act+i) = locActAt flag A hk i
  keep : ∀ z < tab, mem z = μ z

theorem locAcc_stable {m W tab act mat ctx : ℕ} {flag : Bool} {A : Matrix (Fin m) (Fin W) (ZMod 2)}
    {hk : m ≤ W} {μ : ℕ → ℤ} {j : ℕ} {mem out : ℕ → ℤ} (hj : j ≤ W.choose m)
    (hTA : tab+W.choose m*W ≤ act) (hAC : act+W.choose m ≤ ctx)
    (h : LocAcc m W tab act mat ctx flag A hk μ j mem) (hs : SameOutside mem out (ctx+7) m) :
    LocAcc m W tab act mat ctx flag A hk μ j out := by
  have hjW : j*W ≤ W.choose m*W := Nat.mul_le_mul_right _ hj
  refine ⟨?_,?_,?_,?_,?_,?_,?_,fun i hi q hq => ?_,fun i hi => ?_,fun z hz => ?_⟩
  · rw [hs _ (Or.inl (by omega))]; exact h.f0
  · rw [hs _ (Or.inl (by omega))]; exact h.f1
  · rw [hs _ (Or.inl (by omega))]; exact h.f2
  · rw [hs _ (Or.inl (by omega))]; exact h.f3
  · rw [hs _ (Or.inl (by omega))]; exact h.f4
  · rw [hs _ (Or.inl (by omega))]; exact h.f5
  · rw [hs _ (Or.inl (by omega))]; exact h.f6
  · have : i*W+W ≤ j*W := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
    rw [hs _ (Or.inl (by omega))]; exact h.rows i hi q hq
  · rw [hs _ (Or.inl (by omega))]; exact h.acts i hi
  · rw [hs _ (Or.inl (by omega))]; exact h.keep z hz

set_option maxHeartbeats 4000000 in
/-- One visit of the scan. -/
theorem locVisitStep_meets {lim : Limits} {P : Program} {D pVisit pTest : ℕ}
    {m W tab act mat ctx : ℕ} {flag : Bool} {A : Matrix (Fin m) (Fin W) (ZMod 2)} {μ : ℕ → ℤ}
    (Y : LocLay lim m W tab act mat ctx)
    (hVisit : P[pVisit]? = some (locVisitBody pTest)) (L : LocTestLinks P pTest)
    (hDepth : D+5 < lim.depth)
    (hA : flag = true → ∀ (i : Fin m) (q : Fin W), μ (mat+i.val*W+q.val) = ((A i q).val : ℤ))
    (j : ℕ) (hj : j < W.choose m) (mem : ℕ → ℤ)
    (h : LocAcc m W tab act mat ctx flag A Y.mW μ j mem)
    (hCo : ∀ i < m, mem (ctx+7+i) = (locCo Y.mW j i : ℤ)) :
    Meets lim P pVisit D [(m : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)] mem (locVisitTime m W) fun _ out =>
      LocAcc m W tab act mat ctx flag A Y.mW μ (j+1) out ∧
        ∀ i < m, out (ctx+7+i) = (locCo Y.mW j i : ℤ) := by
  obtain ⟨hSpace,hOne,hmW,_,hMT,hTA,hAC,hRoom⟩ := Y
  have hjW : (j+1)*W ≤ W.choose m*W := Nat.mul_le_mul_right _ hj
  rw [Nat.succ_mul] at hjW
  have E : LocVisitEnv lim m W (tab+j*W) (act+j) mat ctx :=
    ⟨hSpace,hOne,hmW,by omega,by omega,by omega,hRoom⟩
  have hSrc (i : Fin m) (q : Fin W) : mat+i.val*W+q.val < tab := by
    have hI := Nat.mul_le_mul_right W i.isLt
    rw [Nat.succ_mul] at hI
    have := q.isLt
    omega
  refine locMeets_mono (locVisit_meets flag A (locCo hmW j) (locCo_lt hmW j) hVisit L hDepth E
    h.f0 h.f1 h.f2 h.f3 h.f4 h.f5 h.f6 hCo
    (fun hf i q => (h.keep _ (hSrc i q)).trans (hA hf i q))) le_rfl ?_
  rintro _ out ⟨hRow,hAct,h1,h2,hFr⟩
  have hFr' (z : ℕ) (hz : (z < tab+j*W ∨ tab+j*W+W ≤ z) ∧ z ≠ act+j ∧ z ≠ ctx+1 ∧ z ≠ ctx+2 ∧
      z < ctx+7+m) : out z = mem z :=
    hFr z (by omega) (by omega) (by omega) (by unfold Outside; omega) (Or.inl (by omega))
      (Or.inl (by omega))
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,fun i hi q hq => ?_,fun i hi => ?_,fun z hz => ?_⟩,fun i hi => ?_⟩
  · rw [hFr' _ (by omega)]; exact h.f0
  · rw [h1]; congr 1; rw [Nat.succ_mul]; omega
  · rw [h2]; rfl
  · rw [hFr' _ (by omega)]; exact h.f3
  · rw [hFr' _ (by omega)]; exact h.f4
  · rw [hFr' _ (by omega)]; exact h.f5
  · rw [hFr' _ (by omega)]; exact h.f6
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · have : i*W+W ≤ j*W := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
      rw [hFr' _ (by omega)]; exact h.rows i hi q hq
    · rw [hRow q hq]; rfl
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [hFr' _ (by omega)]; exact h.acts i hi
    · rw [hAct]; rfl
  · rw [hFr' _ (by omega)]; exact h.keep _ hz
  · rw [hFr' _ (by omega)]; exact hCo i hi

def locScanTime (m W : ℕ) : ℕ := 16*m+W.choose m*(locVisitTime m W+60*m+135)+65

theorem locAcc_zero {m W tab act mat ctx : ℕ} {flag : Bool} {A : Matrix (Fin m) (Fin W) (ZMod 2)}
    {hk : m ≤ W} {μ : ℕ → ℤ}
    (h0 : μ ctx = W) (h1 : μ (ctx+1) = tab) (h2 : μ (ctx+2) = act) (h3 : μ (ctx+3) = mat)
    (h4 : μ (ctx+4) = ((ctx+7+m : ℕ) : ℤ)) (h5 : μ (ctx+5) = ((ctx+7+m+m*m : ℕ) : ℤ))
    (h6 : μ (ctx+6) = (flag.toNat : ℤ)) :
    LocAcc m W tab act mat ctx flag A hk μ 0 μ :=
  ⟨h0,by simpa using h1,by simpa using h2,h3,h4,h5,h6,fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _),fun _ _ => rfl⟩

set_option maxHeartbeats 4000000 in
/-- The whole scan: after it, all `W.choose m` rows and act bits are written. -/
theorem locScan_meets {lim : Limits} {P : Program}
    {d pInit pSuf pLoop pVisit pStep pPivot pSuf2 pTest : ℕ}
    {m W tab act mat ctx : ℕ} {flag : Bool} {A : Matrix (Fin m) (Fin W) (ZMod 2)} {μ : ℕ → ℤ}
    (Y : LocLay lim m W tab act mat ctx)
    (hInitCode : P[pInit]? = some (selectorInitVisitSubsetsBody pSuf pLoop))
    (hSuf : P[pSuf]? = some selectorSubsetSuffixBody)
    (hLoop : P[pLoop]? = some (selectorVisitSubsetsBody pVisit pStep))
    (hStepCode : P[pStep]? = some (selectorSubsetStepBody pPivot pSuf2))
    (hPivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hSuf2 : P[pSuf2]? = some selectorSubsetSuffixBody)
    (hVisit : P[pVisit]? = some (locVisitBody pTest)) (L : LocTestLinks P pTest)
    (hDepth : d+7 < lim.depth)
    (hA : flag = true → ∀ (i : Fin m) (q : Fin W), μ (mat+i.val*W+q.val) = ((A i q).val : ℤ))
    (h0 : μ ctx = W) (h1 : μ (ctx+1) = tab) (h2 : μ (ctx+2) = act) (h3 : μ (ctx+3) = mat)
    (h4 : μ (ctx+4) = ((ctx+7+m : ℕ) : ℤ)) (h5 : μ (ctx+5) = ((ctx+7+m+m*m : ℕ) : ℤ))
    (h6 : μ (ctx+6) = (flag.toNat : ℤ)) :
    Meets lim P pInit d [(m : ℤ),(W : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)] μ (locScanTime m W)
      fun _ out => LocAcc m W tab act mat ctx flag A Y.mW μ (W.choose m) out := by
  have Y' := Y
  obtain ⟨hSpace,hOne,hmW,hWw,hMT,hTA,hAC,hRoom⟩ := Y'
  have h := selectorVisitAllSubsets_meets (d := d) (k := m) (n := W) (ptr := ctx+7) (ctx := ctx)
    (μ := μ) (fun _ => locVisitTime m W) (LocAcc m W tab act mat ctx flag A hmW μ)
    hInitCode hSuf hLoop hStepCode hPivot hSuf2
    (fun mem hs => locAcc_stable (Nat.zero_le _) hTA hAC (locAcc_zero h0 h1 h2 h3 h4 h5 h6) hs)
    hmW (by omega) hWw (by omega) hSpace hOne (by omega)
    (fun j hj mem hacc hco => locVisitStep_meets Y hVisit L (by omega) hA j hj mem hacc hco)
    (fun j hj mem out hacc hs => locAcc_stable hj hTA hAC hacc hs)
  refine locMeets_mono h ?_ (fun _ _ h => h)
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,locScanTime]
  apply le_of_eq; ring

/-! ## Initialized execution -/

theorem locInit_seq {lim : Limits} {P : Program} {d t₁ t₂ : ℕ} {s₁ s₂ : Stmt} {σ σ' σ'' : State}
    {ready : Set ℤ}
    (h₁ : ∀ r, ready ⊆ r → ∃ r', OracleNativeInitializedExec lim P d s₁ σ σ' t₁ r r')
    (h₂ : ∀ r, ready ⊆ r → ∃ r', OracleNativeInitializedExec lim P d s₂ σ' σ'' t₂ r r') :
    ∀ r, ready ⊆ r → ∃ r', OracleNativeInitializedExec lim P d (s₁ ;; s₂) σ σ'' (t₁+t₂) r r' := by
  intro r hr
  obtain ⟨r₁,H₁⟩ := h₁ r hr
  obtain ⟨r₂,H₂⟩ := h₂ r₁ (hr.trans H₁.keeps)
  exact ⟨r₂,.seq H₁ H₂⟩

/-- Statements that never assign register `j`. -/
def locNoWrite (j : ℕ) : Stmt → Bool
  | .skip => true
  | .set x _ => x != j
  | .store _ _ => true
  | .seq s t => locNoWrite j s && locNoWrite j t
  | .ite _ s t => locNoWrite j s && locNoWrite j t
  | .while _ s => locNoWrite j s
  | .call _ _ x => x != j

theorem locNoWrite_keeps {lim : Limits} {P : Program} {d t j : ℕ} {s : Stmt} {σ σ' : State}
    (h : Exec lim P d s σ σ' t) (hs : locNoWrite j s = true) : σ'.loc j = σ.loc j := by
  induction h with
  | skip => rfl
  | set _ =>
    simp only [locNoWrite,bne_iff_ne,ne_eq] at hs
    exact Function.update_of_ne (Ne.symm hs) ..
  | store => rfl
  | seq _ _ ih₁ ih₂ =>
    simp only [locNoWrite,Bool.and_eq_true] at hs
    exact (ih₂ hs.2).trans (ih₁ hs.1)
  | iteTrue _ _ _ ih =>
    simp only [locNoWrite,Bool.and_eq_true] at hs
    exact ih hs.1
  | iteFalse _ _ _ ih =>
    simp only [locNoWrite,Bool.and_eq_true] at hs
    exact ih hs.2
  | whileFalse => rfl
  | whileTrue _ _ _ _ ih₁ ih₂ =>
    exact (ih₂ hs).trans (ih₁ hs)
  | call =>
    simp only [locNoWrite,bne_iff_ne,ne_eq] at hs
    exact Function.update_of_ne (Ne.symm hs) ..

theorem locFor_init {lim : Limits} {P : Program} {idx len d t : ℕ} {a e : Expr} {σ σ' : State}
    {ready : Set ℤ} (h : Exec lim P d (.for idx (v len) (.store a e)) σ σ' t) (hNe : idx ≠ len)
    (hReads : ∀ τ live, (∀ j ≠ idx, τ.loc j = σ.loc j) → ready ⊆ live →
      0 ≤ τ.loc idx → τ.loc idx < σ.loc len →
      OracleNativeExpressionReads τ live a ∧ OracleNativeExpressionReads τ live e) :
    ∀ r, ready ⊆ r → ∃ r', OracleNativeInitializedExec lim P d (.for idx (v len) (.store a e))
      σ σ' t r r' := by
  intro r hr
  obtain ⟨f,hT,-⟩ := oracleTrackedStoreFor_initialized (ready := r) hNe (fun _ => ∅) h
    (fun τ live hl hs h0 h1 => ⟨(hReads τ live hl (hr.trans hs) h0 h1).1,
      (hReads τ live hl (hr.trans hs) h0 h1).2,Set.empty_subset _⟩)
  exact ⟨f,hT⟩

/-- The visit's tail after the test: every load reads the context or the coordinates. -/
theorem locTail_initialized {lim : Limits} {P : Program} {D t m ctx : ℕ} {σ out : State}
    {ready : Set ℤ}
    (hl0 : σ.loc 0 = m) (hl1 : σ.loc 1 = ((ctx+7 : ℕ) : ℤ)) (hl2 : σ.loc 2 = ctx)
    (hR : ∀ i < 7+m, (ctx : ℤ)+(i : ℤ) ∈ ready)
    (h : Exec lim P D (.set 7 (M (v 2 +' k 2)) ;; .store (v 7) (v 6) ;;
        .store (v 2 +' k 2) (v 7 +' k 1) ;; .set 3 (M (v 2 +' k 1)) ;; .set 4 (M (v 2)) ;;
        .for 5 (v 4) (.store (v 3 +' v 5) (k 0)) ;;
        .for 5 (v 0) (.store (v 3 +' M (v 1 +' v 5)) (k 1)) ;;
        .store (v 2 +' k 1) (v 3 +' v 4) ;; .set 0 (k 0)) σ out t) :
    ∀ r, ready ⊆ r → ∃ r', OracleNativeInitializedExec lim P D (.set 7 (M (v 2 +' k 2)) ;;
        .store (v 7) (v 6) ;;
        .store (v 2 +' k 2) (v 7 +' k 1) ;; .set 3 (M (v 2 +' k 1)) ;; .set 4 (M (v 2)) ;;
        .for 5 (v 4) (.store (v 3 +' v 5) (k 0)) ;;
        .for 5 (v 0) (.store (v 3 +' M (v 1 +' v 5)) (k 1)) ;;
        .store (v 2 +' k 1) (v 3 +' v 4) ;; .set 0 (k 0)) σ out t r r' := by
  have r0 : (ctx : ℤ) ∈ ready := by simpa using hR 0 (by omega)
  have r1 : (ctx : ℤ)+1 ∈ ready := by simpa using hR 1 (by omega)
  have r2 : (ctx : ℤ)+2 ∈ ready := by simpa using hR 2 (by omega)
  cases h with | seq h1 h =>
  cases h1 with | set hs1 =>
  cases h with | seq h2 h =>
  cases h2 with | store ha2 he2 hd2 =>
  cases h with | seq h3 h =>
  cases h3 with | store ha3 he3 hd3 =>
  cases h with | seq h4 h =>
  cases h4 with | set hs4 =>
  cases h with | seq h5 h =>
  cases h5 with | set hs5 =>
  cases h with | seq h6 h =>
  cases h with | seq h7 h =>
  cases h with | seq h8 h9 =>
  cases h8 with | store ha8 he8 hd8 =>
  cases h9 with | set hs9 =>
  refine locInit_seq (fun r hr => ⟨r,.set hs1 ?_⟩) (locInit_seq
    (fun r hr => ⟨_,.store ha2 he2 hd2 trivial trivial⟩) (locInit_seq
    (fun r hr => ⟨_,.store ha3 he3 hd3 ⟨trivial,trivial⟩ ⟨trivial,trivial⟩⟩) (locInit_seq
    (fun r hr => ⟨r,.set hs4 ?_⟩) (locInit_seq (fun r hr => ⟨r,.set hs5 ?_⟩) (locInit_seq
    (locFor_init h6 (by decide) ?_) (locInit_seq (locFor_init h7 (by decide) ?_) (locInit_seq
    (fun r hr => ⟨_,.store ha8 he8 hd8 ⟨trivial,trivial⟩ ⟨trivial,trivial⟩⟩)
    (fun r hr => ⟨r,.set hs9 trivial⟩))))))))
  · simp only [OracleNativeExpressionReads,Expr.val,Op.eval,hl2]
    exact ⟨⟨trivial,trivial⟩,hr r2⟩
  · simp [OracleNativeExpressionReads,Expr.val,Op.eval,Function.update_of_ne,hl2]
    exact hr r1
  · simp [OracleNativeExpressionReads,Expr.val,Op.eval,Function.update_of_ne,hl2]
    exact hr r0
  · intro τ live _ _ _ _; exact ⟨⟨trivial,trivial⟩,trivial⟩
  · intro τ live hLoc hsub hpos hlt
    refine ⟨⟨trivial,⟨trivial,trivial⟩,?_⟩,trivial⟩
    have k6 := fun j (hj : locNoWrite j (.for 5 (v 4) (.store (v 3 +' v 5) (k 0))) = true) =>
      locNoWrite_keeps h6 hj
    have e1 := (hLoc 1 (by decide)).trans (k6 1 rfl)
    have e0 := k6 0 rfl
    simp [Function.update_of_ne,hl1,hl0,Expr.val] at e1 e0
    rw [e0] at hlt
    simp only [Expr.val,Op.eval,e1]
    have hτ : 0 ≤ τ.loc 5 := hpos
    obtain ⟨i,hi⟩ := Int.eq_ofNat_of_zero_le hτ
    rw [hi] at hlt ⊢
    have := hR (7+i) (by omega)
    apply hsub
    convert this using 1
    push_cast; ring

set_option maxHeartbeats 4000000 in
/-- One visit reads only the context, the coordinates and (in the test) the matrix. -/
theorem locVisitBody_initialized {lim : Limits} {P : Program} {D t pTest : ℕ}
    {m W mat ctx dst scr : ℕ} {μ : ℕ → ℤ} {out : State} {ready : Set ℤ} (L : LocTestLinks P pTest)
    (hR : ∀ i < 7+m, (ctx : ℤ)+(i : ℤ) ∈ ready)
    (hMat : oracleLightDenseSpan ready mat ((m*W : ℕ) : ℤ))
    (h0 : μ ctx = W) (h3 : μ (ctx+3) = mat) (h4 : μ (ctx+4) = dst) (h5 : μ (ctx+5) = scr)
    (hSep : ctx+7+m ≤ dst)
    (hItem : ∀ i < m, 0 ≤ μ (ctx+7+i) ∧ μ (ctx+7+i) < W)
    (h : Exec lim P D (locVisitBody pTest) ⟨frame [(m : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P D (locVisitBody pTest)
      ⟨frame [(m : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)],μ⟩ out t ready final := by
  unfold locVisitBody at h ⊢
  cases h with | seq hIte hTail =>
  have hk (j : ℕ) (hj : j < 3) : _ := locNoWrite_keeps (j := j) hIte (by
    interval_cases j <;> rfl)
  have hl0 := hk 0 (by decide)
  have hl1 := hk 1 (by decide)
  have hl2 := hk 2 (by decide)
  simp only [frame,List.getD_cons_zero,List.getD_cons_succ] at hl0 hl1 hl2
  have r0 : (ctx : ℤ) ∈ ready := by simpa using hR 0 (by omega)
  have r3 : (ctx : ℤ)+3 ∈ ready := by simpa using hR 3 (by omega)
  have r4 : (ctx : ℤ)+4 ∈ ready := by simpa using hR 4 (by omega)
  have r5 : (ctx : ℤ)+5 ∈ ready := by simpa using hR 5 (by omega)
  have r6 : (ctx : ℤ)+6 ∈ ready := by simpa using hR 6 (by omega)
  have t3 : ((ctx : ℤ)+3).toNat = ctx+3 := by omega
  have t4 : ((ctx : ℤ)+4).toNat = ctx+4 := by omega
  have t5 : ((ctx : ℤ)+5).toNat = ctx+5 := by omega
  refine locInit_seq (ready := ready) (fun r hr => ?_)
    (locTail_initialized hl0 hl1 hl2 hR hTail) ready subset_rfl
  have hCond : OracleNativeConditionReads ⟨frame [(m : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)],μ⟩ r
      (M (v 2 +' k 6) =' k 1) := by
    refine ⟨⟨⟨trivial,trivial⟩,?_⟩,trivial⟩
    simpa [Expr.val,Op.eval,frame] using hr r6
  cases hIte with
  | iteFalse hs hc hSet =>
    cases hSet with | set hs' =>
    exact ⟨r,.iteFalse hs hc hCond (.set hs' trivial)⟩
  | iteTrue hs hc hCall =>
    have hv : [M (v 2 +' k 3),M (v 2),v 0,v 1,M (v 2 +' k 4),M (v 2 +' k 5)].map
        (·.val ⟨frame [(m : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)],μ⟩) =
        [((mat : ℕ) : ℤ),((W : ℕ) : ℤ),((m : ℕ) : ℤ),((ctx+7 : ℕ) : ℤ),((dst : ℕ) : ℤ),
          ((scr : ℕ) : ℤ)] := by
      simp [Expr.val,Op.eval,frame,t3,t4,t5,h0,h3,h4,h5]
    obtain ⟨r',hT,-⟩ := pcCall_init (R := fun _ => True) hv L.hTest
      (by
        intro e he
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl
        · exact ⟨⟨trivial,trivial⟩,by simpa [Expr.val,Op.eval,frame] using hr r3⟩
        · exact ⟨trivial,by simpa [Expr.val,Op.eval,frame] using hr r0⟩
        · trivial
        · trivial
        · exact ⟨⟨trivial,trivial⟩,by simpa [Expr.val,Op.eval,frame] using hr r4⟩
        · exact ⟨⟨trivial,trivial⟩,by simpa [Expr.val,Op.eval,frame] using hr r5⟩)
      hCall
      (by
        intro out' t' hRun
        obtain ⟨f,hf⟩ := oracleLightGoodRestrictionTestConcrete_initialized (ready := r)
          L.hRestrict L.hRow L.hDet L.hStage L.hFind L.hMaybeSwap L.hSwap L.hCopy L.hEliminate
          L.hAdd hRun (pcDenseSpan_mono hMat hr)
          (fun i hi hl => by
            have hi' : i.toNat < m := by omega
            have := hr (hR (7+i.toNat) (by omega))
            convert this using 1; push_cast; omega)
          hSep (fun i hi => by simpa using hItem i hi)
        exact ⟨f,hf,trivial⟩)
    exact ⟨r',.iteTrue hs hc hCond hT⟩

set_option maxHeartbeats 8000000 in
/-- The scan reads only initialized cells. -/
theorem locScan_initialized {lim : Limits} {P : Program}
    {d t pSuf pLoop pVisit pStep pPivot pSuf2 pTest : ℕ}
    {m W tab act mat ctx : ℕ} {flag : Bool} {A : Matrix (Fin m) (Fin W) (ZMod 2)} {μ : ℕ → ℤ}
    {out : State} {ready : Set ℤ}
    (Y : LocLay lim m W tab act mat ctx)
    (hSuf : P[pSuf]? = some selectorSubsetSuffixBody)
    (hLoop : P[pLoop]? = some (selectorVisitSubsetsBody pVisit pStep))
    (hStepCode : P[pStep]? = some (selectorSubsetStepBody pPivot pSuf2))
    (hPivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hSuf2 : P[pSuf2]? = some selectorSubsetSuffixBody)
    (hVisit : P[pVisit]? = some (locVisitBody pTest)) (L : LocTestLinks P pTest)
    (hDepth : d+7 < lim.depth)
    (hA : flag = true → ∀ (i : Fin m) (q : Fin W), μ (mat+i.val*W+q.val) = ((A i q).val : ℤ))
    (h0 : μ ctx = W) (h1 : μ (ctx+1) = tab) (h2 : μ (ctx+2) = act) (h3 : μ (ctx+3) = mat)
    (h4 : μ (ctx+4) = ((ctx+7+m : ℕ) : ℤ)) (h5 : μ (ctx+5) = ((ctx+7+m+m*m : ℕ) : ℤ))
    (h6 : μ (ctx+6) = (flag.toNat : ℤ))
    (hR : ∀ i < 7+m, (ctx : ℤ)+(i : ℤ) ∈ ready)
    (hMat : oracleLightDenseSpan ready mat ((m*W : ℕ) : ℤ))
    (h : Exec lim P d (selectorInitVisitSubsetsBody pSuf pLoop)
      ⟨frame [(m : ℤ),(W : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorInitVisitSubsetsBody pSuf pLoop)
      ⟨frame [(m : ℤ),(W : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)],μ⟩ out t ready final := by
  have Y' := Y
  obtain ⟨hSpace,hOne,hmW,hWw,hMT,hTA,hAC,hRoom⟩ := Y'
  set cap := W.choose m with hcap
  have hCapPos : 0 < cap := Nat.choose_pos hmW
  have hSites (live : Set ℤ) (hl : ready ⊆ live) : oracleLightDenseSpan live ((ctx+7 : ℕ) : ℤ) m := by
    intro i hi hl'
    have := hl (hR (7+i.toNat) (by omega))
    convert this using 1; push_cast; omega
  let Inv : State → Set ℤ → Prop := fun st live => ready ⊆ live ∧ ∃ j ≤ cap,
    (0 < st.loc 4 → j < cap) ∧ LocAcc m W tab act mat ctx flag A hmW μ j st.mem ∧
    (j < cap → ∀ i < m, st.mem (ctx+7+i) = (locCo hmW j i : ℤ))
  let Seen : State → Set ℤ → Prop := fun st live => ready ⊆ live ∧ ∃ j < cap,
    LocAcc m W tab act mat ctx flag A hmW μ (j+1) st.mem ∧
    ∀ i < m, st.mem (ctx+7+i) = (locCo hmW j i : ℤ)
  have hl0 : frame [(m : ℤ),(W : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)] 0 = m := rfl
  have hl1 : frame [(m : ℤ),(W : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)] 1 = W := rfl
  have hl2 : frame [(m : ℤ),(W : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)] 2 = ((ctx+7 : ℕ) : ℤ) := rfl
  have hl3 : frame [(m : ℤ),(W : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)] 3 = ctx := rfl
  have hLoopRun : ∀ (mem : ℕ → ℤ) (next : Set ℤ) (stop : State) steps, ready ⊆ next →
      (∀ i < m, mem (ctx+7+i) = (i : ℤ)) ∧ SameOutside μ mem (ctx+7) m →
      Exec lim P (d+1) (selectorVisitSubsetsBody pVisit pStep)
        ⟨frame [(m : ℤ),(W : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)],mem⟩ stop steps →
      ∃ final, OracleNativeInitializedExec lim P (d+1) (selectorVisitSubsetsBody pVisit pStep)
        ⟨frame [(m : ℤ),(W : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)],mem⟩ stop steps next final := by
    intro mem next stop steps hNext ⟨hFirst,hSame⟩ hRun
    obtain ⟨final,hTrack,_⟩ := oracleLightGoodCatalogVisitSubsets_initialized Inv Seen hRun
      (by
        refine ⟨hNext,0,Nat.zero_le _,fun _ => hCapPos,
          locAcc_stable (Nat.zero_le _) hTA hAC (locAcc_zero h0 h1 h2 h3 h4 h5 h6) hSame,?_⟩
        intro _ i hi
        change mem (ctx+7+i) = _
        rw [hFirst i hi]
        exact_mod_cast (selectorSubsetSequence_first hmW i hi).symm)
      (by
        intro work start stp live hLoc hPos hInv hCall
        obtain ⟨hReady,j,hjle,hjlt,hAcc,hCo⟩ := hInv
        have hj := hjlt hPos
        have hCo' := hCo hj
        have s0 := (hLoc 0 (by decide)).trans hl0
        have s2 := (hLoc 2 (by decide)).trans hl2
        have s3 := (hLoc 3 (by decide)).trans hl3
        have hv : [v 0,v 2,v 3].map (·.val start) = [(m : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)] := by
          simp [Expr.val,s0,s2,s3]
        have hMeets := locVisitStep_meets (D := d+2) Y hVisit L (by omega) hA j hj start.mem hAcc hCo'
        obtain ⟨hAcc',hCo''⟩ := pcCall_post hv hMeets hCall
        obtain ⟨r',hT,-⟩ := pcCall_init (R := fun _ => True) hv hVisit
          (by simp [OracleNativeExpressionReads]) hCall
          (by
            intro out' t' hRun'
            obtain ⟨f,hf⟩ := locVisitBody_initialized (dst := ctx+7+m) (scr := ctx+7+m+m*m) L
              (fun i hi => hReady (hR i hi)) (pcDenseSpan_mono hMat hReady) hAcc.f0 hAcc.f3
              hAcc.f4 hAcc.f5 le_rfl
              (fun i hi => by rw [hCo' i hi]; have := locCo_lt hmW j i hi; omega) hRun'
            exact ⟨f,hf,trivial⟩)
        exact ⟨r',hT,hReady.trans hT.keeps,j,hj,hAcc',hCo''⟩)
      (by
        intro work start stp live hLoc hSeen hCall
        obtain ⟨hReady,j,hj,hAcc,hCo⟩ := hSeen
        have s0 := (hLoc 0 (by decide)).trans hl0
        have s1 := (hLoc 1 (by decide)).trans hl1
        have s2 := (hLoc 2 (by decide)).trans hl2
        let a := locCo hmW j
        have hMeets := selectorSubsetStep_meets (d := d+2) (k := m) (n := W) (ptr := ctx+7)
          (μ := start.mem) a hStepCode hPivot hSuf2 hCo (locCo_lt hmW j) hmW (by omega) hWw hSpace
          hOne (by omega)
        have hArgs : [v 0,v 1,v 2].map (·.val start) = [(m : ℤ),(W : ℤ),((ctx+7 : ℕ) : ℤ)] := by
          simp [Expr.val,s0,s1,s2]
        have hPost := oracleLightNativeCall_post (by rw [hArgs]; exact hMeets) hCall
        cases hCall with | call hSafe hCode hD hRun =>
        rw [hStepCode,Option.some.injEq] at hCode
        cases hCode
        rw [hArgs] at hRun
        obtain ⟨next,hTrack,_⟩ := oracleLightGoodCatalogSubsetStep_initialized (ready := live) a
          hPivot hSuf2 hCo (locCo_lt hmW j) hmW (by omega) hWw hSpace hOne (hSites live hReady) hRun
        refine ⟨next,.call hSafe (by simp [OracleNativeExpressionReads]) hStepCode hD
          (by rw [hArgs]; exact hTrack),hReady.trans hTrack.keeps,j+1,hj,?_⟩
        have hStop := selectorSubsetSequence_stop hmW hj
        simp only [Function.update_self] at hPost ⊢
        change (if selectorSubsetPivot a W m m = 0 then _ else _) at hPost
        by_cases hp : selectorSubsetPivot a W m m = 0
        · simp only [hp,↓reduceIte] at hPost
          obtain ⟨hRet,hSame⟩ := hPost
          refine ⟨fun hpos => by omega,?_,?_⟩
          · rw [hSame]; exact hAcc
          · intro hlt; exact absurd hlt (hStop.mp hp)
        · simp only [hp,↓reduceIte] at hPost
          obtain ⟨hRet,hNew,hSame⟩ := hPost
          have hNext : j+1 < cap := by
            by_contra hc; exact hp (hStop.mpr hc)
          refine ⟨fun _ => hNext,locAcc_stable hj hTA hAC hAcc hSame,?_⟩
          intro _ i hi
          show _ = ((selectorSubsetSequence hmW (j+1)).coords i : ℤ)
          rw [hNew i hi,selectorSubsetSequence_step hmW hj hi]
          simp only [a,hp,false_or])
    exact ⟨final,hTrack⟩
  obtain ⟨final,hT⟩ := pcInitVisit_initialized (ready := ready)
    (fun mem => (∀ i < m, mem (ctx+7+i) = (i : ℤ)) ∧ SameOutside μ mem (ctx+7) m)
    hSuf hLoop h
    (by
      intro mid steps hSufRun
      have hSufMeets := selectorSubsetSuffix_meets (d := d+1) (len := m) (ptr := ctx+7)
        (first := 0) (μ := μ) hSuf (by omega) (by push_cast; omega) hSpace hOne
      have hPost := pcMeets_post hSufMeets hSuf (by simpa [frame] using hSufRun)
      exact ⟨fun i hi => by simpa using hPost.2.1 i hi,hPost.2.2⟩)
    (by
      intro mem next stop steps hNext hRr hExec
      exact hLoopRun mem next stop steps hNext hRr (by simpa [frame] using hExec))
  exact ⟨final,hT⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.locScan_meets
#print axioms APSPResearch.Frontier.locScan_initialized

end

/-! ### merged from `FrontierP_Cover_LocMain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The main procedure of the locator table and act phases

ABI `[M, W, start, len, tab, mat, act, ctx, flag]`. It fills `[start, start+len)` with zeros,
writes the scan context at `ctx` and runs the subset scan (`FrontierP_Cover_LocScan.lean`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

def locMainBody (pFill pInit : ℕ) : Stmt :=
  .call pFill [v 2,v 3,k 0] 9 ;;
  .store (v 7) (v 1) ;;
  .store (v 7 +' k 1) (v 4) ;;
  .store (v 7 +' k 2) (v 6) ;;
  .store (v 7 +' k 3) (v 5) ;;
  .store (v 7 +' k 4) ((v 7 +' k 7) +' v 0) ;;
  .store (v 7 +' k 5) (((v 7 +' k 7) +' v 0) +' (v 0 *' v 0)) ;;
  .store (v 7 +' k 6) (v 8) ;;
  .call pInit [v 0,v 1,v 7 +' k 7,v 7] 9 ;;
  .set 0 (k 0)

def locMainTime (m W len : ℕ) : ℕ := 13*len+locScanTime m W+200

/-- The argument values of the main procedure. -/
abbrev locMainVals (m W start len tab mat act ctx : ℕ) (flag : Bool) : List ℤ :=
  [(m : ℤ),(W : ℤ),(start : ℤ),(len : ℤ),(tab : ℤ),(mat : ℤ),(act : ℤ),(ctx : ℤ),(flag.toNat : ℤ)]

theorem locG_c7 {lim : Limits} {σ : State} {x y c m : ℕ} (hx : σ.loc x = c) (hy : σ.loc y = m)
    (hb : c+7+m ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word) :
    ((v x +' k 7) +' v y).Gives lim σ ((c+7+m : ℕ) : ℤ) := by
  simp only [Expr.Gives,Expr.Safe,Expr.val,Op.eval,hx,hy,true_and,and_true,abs_le,Nat.cast_add,
    Nat.cast_ofNat]
  omega

theorem locG_c7sq {lim : Limits} {σ : State} {x y c m : ℕ} (hx : σ.loc x = c) (hy : σ.loc y = m)
    (hb : c+7+m+m*m ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word) :
    (((v x +' k 7) +' v y) +' (v y *' v y)).Gives lim σ ((c+7+m+m*m : ℕ) : ℤ) := by
  have hmm : ((m : ℤ)*m) ≤ lim.space := by
    have : ((m*m : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : m*m ≤ lim.space)
    simpa using this
  have hm0 : (0 : ℤ) ≤ (m : ℤ)*m := by positivity
  simp only [Expr.Gives,Expr.Safe,Expr.val,Op.eval,hx,hy,true_and,and_true,abs_le,Nat.cast_add,
    Nat.cast_mul,Nat.cast_ofNat]
  omega

set_option maxHeartbeats 8000000 in
theorem locMain_meets {lim : Limits} {P : Program}
    {d entry pFill pInit pSuf pLoop pVisit pStep pPivot pSuf2 pTest : ℕ}
    {m W start len tab act mat ctx : ℕ} {flag : Bool} {A : Matrix (Fin m) (Fin W) (ZMod 2)}
    {μ : ℕ → ℤ}
    (Y : LocLay lim m W tab act mat ctx)
    (hEntry : P[entry]? = some (locMainBody pFill pInit)) (hFill : P[pFill]? = some fillBody)
    (hInitCode : P[pInit]? = some (selectorInitVisitSubsetsBody pSuf pLoop))
    (hSuf : P[pSuf]? = some selectorSubsetSuffixBody)
    (hLoop : P[pLoop]? = some (selectorVisitSubsetsBody pVisit pStep))
    (hStepCode : P[pStep]? = some (selectorSubsetStepBody pPivot pSuf2))
    (hPivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hSuf2 : P[pSuf2]? = some selectorSubsetSuffixBody)
    (hVisit : P[pVisit]? = some (locVisitBody pTest)) (L : LocTestLinks P pTest)
    (hDepth : d+8 < lim.depth)
    (hStart : start ≤ tab) (hEnd : ctx+7+m+m*m+m ≤ start+len) (hLen : start+len ≤ lim.space)
    (hA : flag = true → mat+m*W ≤ start ∧
      ∀ (i : Fin m) (q : Fin W), μ (mat+i.val*W+q.val) = ((A i q).val : ℤ)) :
    Meets lim P entry d (locMainVals m W start len tab mat act ctx flag) μ (locMainTime m W len)
      (fun _ out => (∀ i < W.choose m, ∀ q < W, out (tab+i*W+q) = locRow Y.mW i q) ∧
        (∀ i < W.choose m, out (act+i) = locActAt flag A Y.mW i) ∧ ∀ z < start, out z = μ z) := by
  have Y' := Y
  obtain ⟨hSpace,hOne,hmW,hWw,hMT,hTA,hAC,hRoom⟩ := Y'
  have hTm : locMainTime m W len = 13*len+locScanTime m W+200 := rfl
  have hc3 : (List.map Expr.cost [v 2,v 3,k 0]).sum = 3 := rfl
  have hc4 : (List.map Expr.cost [v 0,v 1,v 7 +' k 7,v 7]).sum = 6 := rfl
  have hfT : fillTime len = 13*len+6 := rfl
  apply Meets.of_body hEntry
  unfold locMainBody
  refine Ends.callThen (fill_meets (d := d+1) (μ := μ) (dst := start) (n := len) (x := 0) hFill
    hSpace hLen) ?_ ⟨?_,?_⟩ (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,fillTime]; omega)
  · rintro r μ1 ⟨-,hF⟩
    have e0 : Function.update (frame (locMainVals m W start len tab mat act ctx flag)) 9 r 0 = m := by
      simp [Function.update_of_ne,frame]
    have e1 : Function.update (frame (locMainVals m W start len tab mat act ctx flag)) 9 r 1 = W := by
      simp [Function.update_of_ne,frame]
    have e4 : Function.update (frame (locMainVals m W start len tab mat act ctx flag)) 9 r 4 = tab := by
      simp [Function.update_of_ne,frame]
    have e5 : Function.update (frame (locMainVals m W start len tab mat act ctx flag)) 9 r 5 = mat := by
      simp [Function.update_of_ne,frame]
    have e6 : Function.update (frame (locMainVals m W start len tab mat act ctx flag)) 9 r 6 = act := by
      simp [Function.update_of_ne,frame]
    have e7 : Function.update (frame (locMainVals m W start len tab mat act ctx flag)) 9 r 7 = ctx := by
      simp [Function.update_of_ne,frame]
    have e8 : Function.update (frame (locMainVals m W start len tab mat act ctx flag)) 9 r 8 =
        (flag.toNat : ℤ) := by
      simp [Function.update_of_ne,frame]
    generalize Function.update (frame (locMainVals m W start len tab mat act ctx flag)) 9 r = l1
      at e0 e1 e4 e5 e6 e7 e8
    refine locStoreThen ctx (W : ℤ) ?_ (locG_var e7) (locG_var e1) (by omega)
      (by simp only [Expr.cost]; omega)
    refine locStoreThen (ctx+1) (tab : ℤ) ?_ (locG_add e7 (by omega) hSpace) (locG_var e4) (by omega)
      (by simp only [Expr.cost]; omega)
    refine locStoreThen (ctx+2) (act : ℤ) ?_ (locG_add e7 (by omega) hSpace) (locG_var e6) (by omega)
      (by simp only [Expr.cost]; omega)
    refine locStoreThen (ctx+3) (mat : ℤ) ?_ (locG_add e7 (by omega) hSpace) (locG_var e5) (by omega)
      (by simp only [Expr.cost]; omega)
    refine locStoreThen (ctx+4) ((ctx+7+m : ℕ) : ℤ) ?_ (locG_add e7 (by omega) hSpace)
      (locG_c7 (c := ctx) (m := m) e7 e0 (by omega) hSpace) (by omega) (by simp only [Expr.cost]; omega)
    refine locStoreThen (ctx+5) ((ctx+7+m+m*m : ℕ) : ℤ) ?_ (locG_add e7 (by omega) hSpace)
      (locG_c7sq (c := ctx) (m := m) e7 e0 (by omega) hSpace) (by omega) (by simp only [Expr.cost]; omega)
    refine locStoreThen (ctx+6) (flag.toNat : ℤ) ?_ (locG_add e7 (by omega) hSpace) (locG_var e8)
      (by omega) (by simp only [Expr.cost]; omega)
    set μ0 := Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update μ1 ctx (W : ℤ)) (ctx+1) (tab : ℤ)) (ctx+2) (act : ℤ))
      (ctx+3) (mat : ℤ)) (ctx+4) ((ctx+7+m : ℕ) : ℤ)) (ctx+5) ((ctx+7+m+m*m : ℕ) : ℤ))
      (ctx+6) (flag.toNat : ℤ) with hμ0
    have hK (z : ℕ) (hz : z < ctx) : μ0 z = μ1 z := by
      simp only [hμ0]
      rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),
        Function.update_of_ne (by omega),Function.update_of_ne (by omega),
        Function.update_of_ne (by omega),Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    have hK' (z : ℕ) (hz : z < start) : μ0 z = μ z :=
      (hK z (by omega)).trans (hF z (Or.inl hz))
    have hScan := locScan_meets (d := d+1) (μ := μ0) (A := A) (flag := flag) Y hInitCode hSuf hLoop
      hStepCode hPivot hSuf2 hVisit L (by omega)
      (fun hf i q => by
        obtain ⟨hle,hv⟩ := hA hf
        have hI := Nat.mul_le_mul_right W i.isLt
        rw [Nat.succ_mul] at hI
        have := q.isLt
        rw [hK' _ (by omega)]; exact hv i q)
      (by simp [hμ0]) (by simp [hμ0]) (by simp [hμ0]) (by simp [hμ0]) (by simp [hμ0])
      (by simp [hμ0]) (by simp [hμ0])
    refine Ends.callThen hScan ?_ ⟨?_,?_⟩ (by omega)
      (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    · rintro r' out hAcc
      refine Ends.setVal 0 ⟨hAcc.rows,hAcc.acts,fun z hz => ?_⟩ (locG_const (by omega))
        (by simp only [Expr.cost]; omega)
      exact (hAcc.keep z (by omega)).trans (hK' z hz)
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl <;>
        simp [Expr.Safe,Expr.val,Op.eval,e0,e1,e7,abs_le] <;> omega
    · simp [Expr.val,Op.eval,e0,e1,e7]
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> simp [Expr.Safe] <;> omega
  · simp [Expr.val,frame]

theorem locStore_init {lim : Limits} {P : Program} {d t : ℕ} {a e : Expr} {σ σ' : State}
    (h : Exec lim P d (.store a e) σ σ' t) (ha : oracleNativeRegisterExpr a = true)
    (he : oracleNativeRegisterExpr e = true) (r : Set ℤ) :
    ∃ r', OracleNativeInitializedExec lim P d (.store a e) σ σ' t r r' :=
  ⟨_,pcStore_init h (oracleNativeRegisterExpr_reads ha _ _) (oracleNativeRegisterExpr_reads he _ _) rfl⟩

set_option maxHeartbeats 8000000 in
theorem locMain_initialized {lim : Limits} {P : Program}
    {d t pFill pInit pSuf pLoop pVisit pStep pPivot pSuf2 pTest : ℕ}
    {m W start len tab act mat ctx : ℕ} {flag : Bool} {A : Matrix (Fin m) (Fin W) (ZMod 2)}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (Y : LocLay lim m W tab act mat ctx)
    (hFill : P[pFill]? = some fillBody)
    (hInitCode : P[pInit]? = some (selectorInitVisitSubsetsBody pSuf pLoop))
    (hSuf : P[pSuf]? = some selectorSubsetSuffixBody)
    (hLoop : P[pLoop]? = some (selectorVisitSubsetsBody pVisit pStep))
    (hStepCode : P[pStep]? = some (selectorSubsetStepBody pPivot pSuf2))
    (hPivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hSuf2 : P[pSuf2]? = some selectorSubsetSuffixBody)
    (hVisit : P[pVisit]? = some (locVisitBody pTest)) (L : LocTestLinks P pTest)
    (hDepth : d+8 < lim.depth)
    (hStart : start ≤ tab) (hEnd : ctx+7+m+m*m+m ≤ start+len) (hLen : start+len ≤ lim.space)
    (hA : flag = true → mat+m*W ≤ start ∧
      ∀ (i : Fin m) (q : Fin W), μ (mat+i.val*W+q.val) = ((A i q).val : ℤ))
    (hMat : oracleLightDenseSpan ready mat ((m*W : ℕ) : ℤ) ∨ (start ≤ mat ∧ mat+m*W ≤ start+len))
    (h : Exec lim P d (locMainBody pFill pInit)
      ⟨frame (locMainVals m W start len tab mat act ctx flag),μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (locMainBody pFill pInit)
      ⟨frame (locMainVals m W start len tab mat act ctx flag),μ⟩ out t ready final ∧
      oracleLightDenseSpan final start len := by
  have Y' := Y
  obtain ⟨hSpace,hOne,hmW,hWw,hMT,hTA,hAC,hRoom⟩ := Y'
  unfold locMainBody at h ⊢
  cases h with | seq hF h =>
  cases h with | seq hS0 h =>
  cases h with | seq hS1 h =>
  cases h with | seq hS2 h =>
  cases h with | seq hS3 h =>
  cases h with | seq hS4 h =>
  cases h with | seq hS5 h =>
  cases h with | seq hS6 h =>
  cases h with | seq hC h0 =>
  -- fill
  have hvF : [v 2,v 3,k 0].map (·.val ⟨frame (locMainVals m W start len tab mat act ctx flag),μ⟩) =
      [(start : ℤ),(len : ℤ),0] := by simp [Expr.val,frame]
  obtain ⟨-,hFF⟩ := pcCall_post hvF
    (fill_meets (d := d+1) (μ := μ) (dst := start) (n := len) (x := 0) hFill hSpace hLen) hF
  obtain ⟨r1,hT1,hSpan1⟩ := pcCall_init (R := fun r => oracleLightDenseSpan r start len) hvF hFill
    (by simp [OracleNativeExpressionReads]) hF (by
      intro out' t' hRun
      obtain ⟨r',hT,hW⟩ := oracleLightFill_initialized (r := ready) hRun
      exact ⟨r',hT,fun i hi hl => by simpa [frame] using hW i hi (by simpa [frame] using hl)⟩)
  cases hF with | call _ _ _ _ =>
  -- stores
  obtain ⟨r2,hT2⟩ := locStore_init hS0 rfl rfl r1
  cases hS0 with | store _ _ _ =>
  obtain ⟨r3,hT3⟩ := locStore_init hS1 rfl rfl r2
  cases hS1 with | store _ _ _ =>
  obtain ⟨r4,hT4⟩ := locStore_init hS2 rfl rfl r3
  cases hS2 with | store _ _ _ =>
  obtain ⟨r5,hT5⟩ := locStore_init hS3 rfl rfl r4
  cases hS3 with | store _ _ _ =>
  obtain ⟨r6,hT6⟩ := locStore_init hS4 rfl rfl r5
  cases hS4 with | store _ _ _ =>
  obtain ⟨r7,hT7⟩ := locStore_init hS5 rfl rfl r6
  cases hS5 with | store _ _ _ =>
  obtain ⟨r8,hT8⟩ := locStore_init hS6 rfl rfl r7
  cases hS6 with | store _ _ _ =>
  have hK18 := hT2.keeps.trans (hT3.keeps.trans (hT4.keeps.trans (hT5.keeps.trans
    (hT6.keeps.trans (hT7.keeps.trans hT8.keeps)))))
  have t1 : ((ctx : ℤ)+1).toNat = ctx+1 := by omega
  have t2 : ((ctx : ℤ)+2).toNat = ctx+2 := by omega
  have t3 : ((ctx : ℤ)+3).toNat = ctx+3 := by omega
  have t4 : ((ctx : ℤ)+4).toNat = ctx+4 := by omega
  have t5 : ((ctx : ℤ)+5).toNat = ctx+5 := by omega
  have t6 : ((ctx : ℤ)+6).toNat = ctx+6 := by omega
  -- the scan
  obtain ⟨r9,hT9,-⟩ := pcCall_init (R := fun _ => True)
    (vals := [(m : ℤ),(W : ℤ),((ctx+7 : ℕ) : ℤ),(ctx : ℤ)])
    (by simp [Expr.val,Op.eval,frame,Function.update_of_ne]) hInitCode
    (fun e _ => oracleNativeRegisterExpr_reads (by revert e; decide) _ _) hC (by
      intro out' t' hRun
      have hSpan := pcDenseSpan_mono hSpan1 hK18
      obtain ⟨fin,hf⟩ := locScan_initialized (A := A) Y hSuf hLoop hStepCode hPivot hSuf2 hVisit L
        (by omega) (fun hf i q => by
          obtain ⟨hle,hv⟩ := hA hf
          have hI := Nat.mul_le_mul_right W i.isLt
          rw [Nat.succ_mul] at hI
          have := q.isLt
          simp only [Expr.val,Op.eval,frame,List.map_cons,List.map_nil,Function.update_apply,t1,t2,t3,
            t4,t5,t6,List.getD_cons_zero,List.getD_cons_succ,Int.toNat_natCast,
            show (7 : ℕ) ≠ 9 by decide,show (0 : ℕ) ≠ 9 by decide,show (1 : ℕ) ≠ 9 by decide,
            show (8 : ℕ) ≠ 9 by decide,show (4 : ℕ) ≠ 9 by decide,show (5 : ℕ) ≠ 9 by decide,
            show (6 : ℕ) ≠ 9 by decide,ite_false]
          split_ifs <;> try omega
          rw [hFF _ (Or.inl (by omega))]; exact hv i q)
        (by simp [Expr.val,Op.eval,frame,Function.update_of_ne,t1,t2,t3,t4,t5,t6])
        (by simp [Expr.val,Op.eval,frame,Function.update_of_ne,t1,t2,t3,t4,t5,t6])
        (by simp [Expr.val,Op.eval,frame,Function.update_of_ne,t1,t2,t3,t4,t5,t6])
        (by simp [Expr.val,Op.eval,frame,Function.update_of_ne,t1,t2,t3,t4,t5,t6])
        (by simp [Expr.val,Op.eval,frame,Function.update_of_ne,t1,t2,t3,t4,t5,t6])
        (by simp [Expr.val,Op.eval,frame,Function.update_of_ne,t1,t2,t3,t4,t5,t6])
        (by simp [Expr.val,Op.eval,frame,Function.update_of_ne,t1,t2,t3,t4,t5,t6])
        (fun i hi => by
          have := hSpan (ctx-start+i) (by omega) (by omega)
          convert this using 1; push_cast; omega)
        (by
          rcases hMat with hM | ⟨h1,h2⟩
          · exact pcDenseSpan_mono hM (hT1.keeps.trans hK18)
          · exact pcDenseSpan_sub hSpan h1 h2)
        hRun
      exact ⟨fin,hf,trivial⟩)
  cases h0 with | set hs0 =>
  refine ⟨r9,.seq hT1 (.seq hT2 (.seq hT3 (.seq hT4 (.seq hT5 (.seq hT6 (.seq hT7 (.seq hT8
    (.seq hT9 (.set hs0 trivial))))))))),?_⟩
  exact pcDenseSpan_mono hSpan1 (hK18.trans hT9.keeps)

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.locMain_meets
#print axioms APSPResearch.Frontier.locMain_initialized

end

/-! ### merged from `FrontierH2_Q3_DictBankK1a2Fmt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a: the second-level sub-skeleton of `loc`, `band`, `fill` (formats, specs)

The three large stubs of `FrontierH2_Q3_DictBankK1aParts` (`h2Q3K1a_loc`, `h2Q3K1a_band`,
`h2Q3K1a_fill`) are each split into at most four helper sub-parts and a driver ("top"). The
helpers live at `a1 … a4` of the address record `H2Q3K1a2Addr`, the driver at `top`. The driver
needs the helper specs. `h2q3k1a2Comp` (proved here) links them, and the `_of_parts` theorems of
`FrontierH2_Q3_DictBankK1a2Parts` turn the result into the K1a stubs. Every helper is at most
~400 lines of Lean. Templates and sizes are in `DICTBANK_PLAN.md`.

## Cost check (every input)

Write `M = mid`, `k = outer = ⌈10.107·M⌉ − M`, `L = M+k`, `S = sites = 2L`, `cnt = count`. Then:

* `k ≥ 9.107·M`, so `M ≤ L/10.107` and `2^M ≤ 2^(0.099·L) < 1.5^L`.
* `cnt ≥ 12^L` (`h2Q3KT_twelve_le`). The budget of every K1a sub-part is `c·(cnt+1)·(S+1)^4`.
* `PlanGood`, which the record carries through `StageInput`, gives `|shifts| ≤ 2^M` and
  `|regions| ≤ pairC`.

| piece | work | why it fits |
|---|---|---|
| loc: subset tables, two greedy passes, good table | `K·(L+1)^6·2^k·C(L,M) + C(L,M)·L^3 + 2^L ≤ K·(L+1)^6·4^L` | `(L+1)^2·4^L ≤ c·12^L` |
| band: catalog, sources, FWHT | `2^L·L + 850·B·4^L + 74·k·B·4^L ≤ c·L·8^L` | `B ≤ 2^L` |
| band: gate table (acceptance table, then first-accept by xor) | `B·2^M·(|shifts|+1)·(M+1) ≤ 2^L·4^M·(L+1)` | `≤ 2^(1.2L)·(L+1)` |
| band: translate and gate, `8^L` cells, `O(1)` each with translation tables | `c·8^L` | |
| fill: `12^L` words × (scan, three `GF(2)` addresses, crop) | `c·12^L·(L+1)^2·(pairC+1)` | `(S+1)^4 ≥ (L+1)^2` |

The router worry does not apply. The gate of a cell depends only on `(Q, h_side)`. Even per cell,
the cost is `8^L·2^M·poly ≤ 2^(3.1L)·poly < 12^L`. The gate table `bGate` (the proved L2
procedure `l2gOuter_imeets`) removes the factor anyway.

## What does not fit, and the fixes

* **The shift pair.** `h2Q3KOp … b …` depends on `b`, through `(i, j)`, but no record reachable
  from `[r₀, z, side, oc]` stores `b`. (The stage frame `[b, r, fr]` has it, but the
  obs/octx ABIs drop it.)
* **`n`-dependent work.** The band key `slab = q/n²`, `bandNo = pos/width` and `(q, ρ) = z ÷ runs`
  each need `Θ(log n)` divisions. The ops are `+, −, ×` only. Off the regular set, `n` is
  unbounded while `cnt` is fixed (`M = clog₄(s·p)` does not depend on `n`). So the octx clock
  `c·(cnt+1)·(S+1)^4` is too small on such inputs.
* **The K1a fix (done).** `H2Q3K1aBandSpec` now assumes the band key `[slab, bandNo, b]` at
  `oc+5` (`H2Q3K1aKeyAt`), which `top` writes. Band, loc and fill are then `n`-free.
* **The top-level fixes (for main).** The top still has to produce the key.
  * Put `b` in the tabs record (`[…, cut, b]`, ten words).
  * Add `c·(Nat.log 2 x.n+1)` to the octx and obs fuels and `(tags·cols+1)·(Nat.log 2 x.n+1)` to
    `h2Q3KFillWork`. On the regular set, `log n ≤ 12^L ≤ cnt`.

## Layout inside the octx work area `[h2q3k1aWk, oc+ColWs)` (≥ `32·(cnt+1)·(S+8)²` cells)

Each driver lays out its own helpers' regions from `w = h2q3k1aWk oc S cnt`. The helper specs
take explicit pointers, plus space and disjointness hypotheses. Every helper writes only its
stated output range.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false

noncomputable section

/-! ## Linking: four helpers and a driver -/

/-- Addresses of a second-level split: the driver `top` and helpers `a1 … a4`. -/
structure H2Q3K1a2Addr where
  top : ℕ
  a1 : ℕ
  a2 : ℕ
  a3 : ℕ
  a4 : ℕ

/-- A helper at `own A`, needing nothing. -/
abbrev H2Q3K1a2Help (own : H2Q3K1a2Addr → ℕ) (N : H2Q3K1a2Addr → Program → Prop) : Type :=
  H2Q3KSub H2Q3K1a2Addr 1 (fun A _ => own A) (fun _ _ => True) N

/-- (proved) The empty helper. -/
def h2q3k1a2Nil (own : H2Q3K1a2Addr → ℕ) : H2Q3K1a2Help own (fun _ _ => True) :=
  ⟨fun _ => [], 0, fun _ => rfl, ![0], fun _ _ _ _ _ _ => trivial⟩

/-- (proved) Four helpers and a driver, linked as one sub-part entered at the driver. The helper
addresses are computed from the entry `e`. -/
def h2q3k1a2Comp {N1 N2 N3 N4 G : H2Q3K1a2Addr → Program → Prop}
    (s1 : H2Q3K1a2Help (·.a1) N1) (s2 : H2Q3K1a2Help (·.a2) N2) (s3 : H2Q3K1a2Help (·.a3) N3)
    (s4 : H2Q3K1a2Help (·.a4) N4)
    (sT : H2Q3KSub H2Q3K1a2Addr 1 (fun A _ => A.top)
      (fun A P => N1 A P ∧ N2 A P ∧ N3 A P ∧ N4 A P) G) :
    H2Q3KSub ℕ 1 (fun e _ => e) (fun _ _ => True)
      (fun e P => ∃ B : H2Q3K1a2Addr, B.top = e ∧ G B P) :=
  let n := s1.len+s2.len+s3.len+s4.len
  let B := fun e : ℕ => (⟨e, e-(n+sT.ent 0)+s1.ent 0, e-(n+sT.ent 0)+s1.len+s2.ent 0,
    e-(n+sT.ent 0)+s1.len+s2.len+s3.ent 0, e-(n+sT.ent 0)+s1.len+s2.len+s3.len+s4.ent 0⟩ :
      H2Q3K1a2Addr)
  { lib := fun e => s1.lib (B e) ++ s2.lib (B e) ++ s3.lib (B e) ++ s4.lib (B e) ++ sT.lib (B e)
    len := n+sT.len
    hlen := fun e => by simp [n, s1.hlen, s2.hlen, s3.hlen, s4.hlen, sT.hlen]; omega
    ent := ![n+sT.ent 0]
    spec := fun e P b hown hinst _ => by
      have he : e = b+(n+sT.ent 0) := by simpa using hown 0
      have hb : e-(n+sT.ent 0) = b := by omega
      obtain ⟨h1234, h5⟩ := h2Q3K_installed_append hinst
      obtain ⟨h123, h4⟩ := h2Q3K_installed_append h1234
      obtain ⟨h12, h3⟩ := h2Q3K_installed_append h123
      obtain ⟨h1, h2⟩ := h2Q3K_installed_append h12
      simp only [List.length_append, s1.hlen, s2.hlen, s3.hlen, s4.hlen] at h2 h3 h4 h5
      have g1 := s1.spec (B e) P b (fun i => by fin_cases i; simp [B, hb]) h1 trivial
      have g2 := s2.spec (B e) P (b+s1.len) (fun i => by fin_cases i; simp [B, hb]) h2 trivial
      have g3 := s3.spec (B e) P (b+(s1.len+s2.len))
        (fun i => by fin_cases i; simp [B, hb]; omega) h3 trivial
      have g4 := s4.spec (B e) P (b+(s1.len+s2.len+s3.len))
        (fun i => by fin_cases i; simp [B, hb]; omega) h4 trivial
      have gT := sT.spec (B e) P (b+(s1.len+s2.len+s3.len+s4.len))
        (fun i => by fin_cases i; simp [B, he, n]; omega) h5 ⟨g1, g2, g3, g4⟩
      exact ⟨B e, rfl, gT⟩ }

/-- (proved) A linked split as a K1a sub-part at `sel A`. -/
def h2q3k1a2Sub {Gn : ℕ → Program → Prop} {Give : H2Q3K1aAddr → Program → Prop}
    (sel : H2Q3K1aAddr → ℕ) (S : H2Q3KSub ℕ 1 (fun e _ => e) (fun _ _ => True) Gn)
    (h : ∀ A P, Gn (sel A) P → Give A P) :
    H2Q3KSub H2Q3K1aAddr 1 (fun A _ => sel A) (fun _ _ => True) Give :=
  { lib := fun A => S.lib (sel A)
    len := S.len
    hlen := fun A => S.hlen _
    ent := S.ent
    spec := fun A P b hown hinst _ => h A P (S.spec (sel A) P b hown hinst trivial) }

/-! ## Shared formats -/

/-- The common hypotheses of a context helper: `H2Q3K1aPre` without the depth (helpers are
called one level down). -/
def H2Q3K1a2Pre (Q : H2MDictReq) (ps : PlanStage) (lim : Limits) {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem₀ mem : ℕ → ℤ) (live₀ live : Set ℤ)
    (o : H2Q3KObj x hp) (oc : ℕ) : Prop :=
  o.Rec Q ps lim hn source plan b hb mem₀ live₀ ∧ Std lim ∧ o.fr₀ ≤ oc ∧
  oc+h2Q3KColWs o.D ≤ lim.space ∧ ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word ∧
  (∀ y < oc, mem y = mem₀ y) ∧ live₀ ⊆ live

/-- (proved) `H2Q3K1aPre` gives `H2Q3K1a2Pre` and the depth. -/
theorem h2q3k1a2_pre {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {d : ℕ} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
    {o : H2Q3KObj x hp} {oc : ℕ}
    (h : H2Q3K1aPre Q ps lim d hn source plan b hb mem₀ mem live₀ live o oc) :
    H2Q3K1a2Pre Q ps lim hn source plan b hb mem₀ mem live₀ live o oc ∧ d+20 ≤ lim.depth :=
  ⟨⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩,
    h.2.2.1⟩

/-- An operand word at `st`: normal digits at `st+i`, opposite digits at `st+L+i`. -/
def H2Q3K1a2WordAt (mem : ℕ → ℤ) (live : Set ℤ) (L st : ℕ) (u : WalshOperandWords L) : Prop :=
  (∀ i : Fin L, mem (st+i.val) = ((u.1 i).val : ℤ) ∧ mem (st+L+i.val) = ((u.2 i).val : ℤ)) ∧
  oracleLightDenseSpan live st (2*L)

/-- Region rows at `rg`: row `r < nR` is `L+2` words, the site bits, `capN r`, `capO r`. -/
def H2Q3K1a2RowsAt (mem : ℕ → ℤ) (live : Set ℤ) (L nR rg : ℕ) (sites : ℕ → Finset (Fin L))
    (capN capO : ℕ → ℕ) : Prop :=
  (∀ r < nR, (∀ t : Fin L, mem (rg+r*(L+2)+t.val) = if t ∈ sites r then 1 else 0) ∧
    mem (rg+r*(L+2)+L) = (capN r : ℤ) ∧ mem (rg+r*(L+2)+L+1) = (capO r : ℤ)) ∧
  oracleLightDenseSpan live rg (nR*(L+2))

/-- The locator matrices at `lc` (the first two conjuncts of `H2Q3K1aLocAt`), live. -/
def H2Q3K1a2GammaAt (mem : ℕ → ℤ) (live : Set ℤ) (M k lc : ℕ) : Prop :=
  (∀ (i : Fin M) (j : Fin (M+k)), mem (lc+i.val*(M+k)+j.val) =
    (((APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ).1 i j).val : ℤ)) ∧
  (∀ (i : Fin k) (j : Fin (M+k)), mem (lc+(M+i.val)*(M+k)+j.val) =
    (((APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ).2 i j).val : ℤ)) ∧
  oracleLightDenseSpan live lc ((M+k)*(M+k))

/-! ## Fill (K1a-c): scan, addr, crop, prep, top -/

/-- The normal bits of the private block: `normal (e (inr j)) = 1` (`walshGlobalRead`), as a
number, or `0` if the private set is not an `M`-set. -/
def h2q3k1a2NBits {M k : ℕ} (N : Fin (M+k) → Fin 4) : ℕ :=
  if hc : (alignedNormalPrivate N).card = M then
    h2q3k1aBits (fun j : Fin k =>
      decide (N (binaryLocatorIndex M k ⟨alignedNormalPrivate N, hc⟩ (.inr j)) = 1))
  else 0

/-- The five scan words of a word: `[|private|, mask private, |rare N|, |rare O|, nbits]`. -/
def h2q3k1a2Scan {M k : ℕ} (u : WalshOperandWords (M+k)) : List ℤ :=
  [((alignedNormalPrivate u.1).card : ℤ), (h2q3k1aMask (alignedNormalPrivate u.1) : ℤ),
    ((alignedNormalRare u.1).card : ℤ), ((alignedOppositeRare u.2).card : ℤ),
    (h2q3k1a2NBits u.1 : ℤ)]

/-- (F-1, `a1`) `scan(M, k, st, pw, out)`: the scan words of the word at `st` into `out…out+4`.
`pw` holds `powList 2 (L+1)`. -/
def H2Q3K1a2ScanSpec (c : ℕ) (A : H2Q3K1a2Addr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d M k st pw out : ℕ) (u : WalshOperandWords (M+k)) (mem : ℕ → ℤ)
    (live : Set ℤ),
    Std lim → d+4 ≤ lim.depth → ((2^(M+k+1) : ℕ) : ℤ) ≤ lim.word →
    H2Q3K1a2WordAt mem live (M+k) st u → Seg mem pw (powList 2 (M+k+1)) →
    oracleLightDenseSpan live pw (M+k+1) →
    st+2*(M+k) ≤ lim.space → pw+(M+k+1) ≤ lim.space → out+5 ≤ lim.space →
    (out+5 ≤ st ∨ st+2*(M+k) ≤ out) → (out+5 ≤ pw ∨ pw+(M+k+1) ≤ out) →
    IMeets lim P A.a1 d [(M : ℤ),(k : ℤ),(st : ℤ),(pw : ℤ),(out : ℤ)] mem live (c*(M+k+1))
      (fun _ μ' r' => (∀ y, Outside out 5 y → μ' y = mem y) ∧ live ⊆ r' ∧
        Seg μ' out (h2q3k1a2Scan u) ∧ oracleLightDenseSpan r' out 5)

/-- (F-2, `a2`) `addr(mat, dd, L, st, letter, pw)`, read only: the `GF(2)` address
`walshRawAddress Mx w letter` as a number (`Γ·[N=3]`, `Γ·[O=2]`, `Ξ·[O=1]`). -/
def H2Q3K1a2AddrSpec (c : ℕ) (A : H2Q3K1a2Addr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d M k dd l mat st pw : ℕ) (Mx : Matrix (Fin dd) (Fin (M+k)) (ZMod 2))
    (w : Fin (M+k) → Fin l) (letter : Fin l) (mem : ℕ → ℤ) (live : Set ℤ),
    Std lim → d+4 ≤ lim.depth → ((2^(dd+1)*(M+k+1) : ℕ) : ℤ) ≤ lim.word →
    (∀ (i : Fin dd) (j : Fin (M+k)), mem (mat+i.val*(M+k)+j.val) = ((Mx i j).val : ℤ)) →
    oracleLightDenseSpan live mat (dd*(M+k)) →
    (∀ j : Fin (M+k), mem (st+j.val) = ((w j).val : ℤ)) → oracleLightDenseSpan live st (M+k) →
    Seg mem pw (powList 2 (dd+1)) → oracleLightDenseSpan live pw (dd+1) →
    mat+dd*(M+k) ≤ lim.space → st+(M+k) ≤ lim.space → pw+(dd+1) ≤ lim.space →
    IMeets lim P A.a2 d [(mat : ℤ),(dd : ℤ),((M+k : ℕ) : ℤ),(st : ℤ),((letter.val : ℕ) : ℤ),(pw : ℤ)]
      mem live (c*((dd+1)*(M+k+1)))
      (fun ret μ' r' => ret = (h2q3k1aBits (walshRawAddress Mx w letter) : ℤ) ∧ μ' = mem ∧
        r' = live)

/-- The regional crop test of `walshRegionalCrop` with `nR` regions. -/
def h2q3k1a2CropOk {L : ℕ} (nR : ℕ) (sites : ℕ → Finset (Fin L)) (capN capO : ℕ → ℕ)
    (u : WalshOperandWords L) : Bool :=
  decide (∀ r < nR, (alignedNormalRare u.1 ∩ sites r).card ≤ capN r ∧
    (alignedOppositeRare u.2 ∩ sites r).card ≤ capO r)

/-- (F-3, `a3`) `crop(rg, nR, L, st)`, read only: `1` iff the word at `st` passes every row. -/
def H2Q3K1a2CropSpec (c : ℕ) (A : H2Q3K1a2Addr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d L nR rg st : ℕ) (sites : ℕ → Finset (Fin L)) (capN capO : ℕ → ℕ)
    (u : WalshOperandWords L) (mem : ℕ → ℤ) (live : Set ℤ),
    Std lim → d+4 ≤ lim.depth → ((L+2 : ℕ) : ℤ) ≤ lim.word →
    H2Q3K1a2RowsAt mem live L nR rg sites capN capO → H2Q3K1a2WordAt mem live L st u →
    rg+nR*(L+2) ≤ lim.space → st+2*L ≤ lim.space →
    IMeets lim P A.a3 d [(rg : ℤ),(nR : ℤ),(L : ℤ),(st : ℤ)] mem live (c*((nR+1)*(L+1)))
      (fun ret μ' r' => ret = (if h2q3k1a2CropOk nR sites capN capO u then 1 else 0) ∧
        μ' = mem ∧ r' = live)

/-- The fill context length. -/
def h2q3k1a2FLen (L pairC : ℕ) : ℕ := 5+(L+1)+pairC*(L+2)

/-- The fill context at `pr`: `[M, k, nR, rg, pw]`, `powList 2 (L+1)` at `pw = pr+5`, and the region
rows of side `right` at `rg = pw+L+1` (normal caps `capR` on the right, as `walshRegionalCrop` in
`h2q3k1a_op_eq`). -/
def H2Q3K1a2FCtxAt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (plan : Plan x hp) (right : Bool)
    (mem : ℕ → ℤ) (live : Set ℤ) (pr : ℕ) : Prop :=
  ∃ nR : ℕ, Seg mem pr [(mid x hp : ℤ),(outer x hp : ℤ),(nR : ℤ),
      ((pr+5+(mid x hp+outer x hp+1) : ℕ) : ℤ),((pr+5 : ℕ) : ℤ)] ∧
    oracleLightDenseSpan live pr 5 ∧
    Seg mem (pr+5) (powList 2 (mid x hp+outer x hp+1)) ∧
    oracleLightDenseSpan live (pr+5) (mid x hp+outer x hp+1) ∧
    plan.regions = Finset.range nR ∧
    H2Q3K1a2RowsAt mem live (mid x hp+outer x hp) nR (pr+5+(mid x hp+outer x hp+1)) plan.sites
      (if right then plan.capR else plan.capL) (if right then plan.capL else plan.capR)

/-- (F-4, `a4`) `prep(r₀, side, pr)`: the fill context, from `mid` at `r₀+7` and the plan reached
through `r₀ → rw → r₁ → ctx → freeBase` (`PlanStored`; `nR ≤ pairC` by `PlanGood`). -/
def H2Q3K1a2FPrepSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3K1a2Addr) (P : Program) :
    Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem₀ mem : ℕ → ℤ) (live₀ live : Set ℤ) (o : H2Q3KObj x hp) (oc pr : ℕ) (right : Bool),
    H2Q3K1a2Pre Q ps lim hn source plan b hb mem₀ mem live₀ live o oc → d+8 ≤ lim.depth →
    h2q3k1aWk oc (h2QSites x hp) o.D.count ≤ pr →
    pr+h2q3k1a2FLen (mid x hp+outer x hp) ps.pairC ≤ oc+h2Q3KColWs o.D →
    IMeets lim P A.a4 d [(o.r₀ : ℤ),(if right then 1 else 0),(pr : ℤ)] mem live
      (c*(h2QSites x hp+1)^2)
      (fun _ μ' r' => (∀ y, Outside pr (h2q3k1a2FLen (mid x hp+outer x hp) ps.pairC) y →
          μ' y = mem y) ∧ live ⊆ r' ∧ H2Q3K1a2FCtxAt plan right μ' r' pr)

/-- (F-top) The fill driver meets `H2Q3K1aFillSpec` at `top`. -/
def H2Q3K1a2FillGive (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (B : H2Q3K1a2Addr) (P : Program) :
    Prop :=
  ∀ A : H2Q3K1aAddr, A.fill = B.top → H2Q3K1aFillSpec Q ps c A P

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK1a2FmtB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, second level: the band and locator helper specs

The continuation of `FrontierH2_Q3_DictBankK1a2Fmt` (linking, shared formats, fill specs). The
cost table and layout notes are in that module doc.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false

noncomputable section

/-! ## Band (K1a-b): cat, src, fwht, gate, top -/

/-- The good masks in increasing order (`l2wSorted` for general `M, k`). -/
def h2q3k1a2Sorted (M k : ℕ) : List ℕ :=
  ((selectorPhysicalGoodCatalog M k).map selectorPhysicalGoodMask).sort

/-- The catalog length: `[B]`, `2^L` sorted-mask slots, the `2^L` rank table. -/
def h2q3k1a2CatLen (L : ℕ) : ℕ := 1+2*2^L

/-- The catalog at `out`: `B`, the sorted masks at `out+1`, and the rank table at
`out+1+2^L` (`rank` of a good mask, `-1` otherwise). -/
def H2Q3K1a2CatAt (mem : ℕ → ℤ) (live : Set ℤ) (M k out : ℕ) : Prop :=
  mem out = ((h2q3k1a2Sorted M k).length : ℤ) ∧
  (∀ ρ < (h2q3k1a2Sorted M k).length,
    mem (out+1+ρ) = (((h2q3k1a2Sorted M k)[ρ]?).getD 0 : ℤ)) ∧
  (∀ m < 2^(M+k), mem (out+1+2^(M+k)+m) =
    if m ∈ h2q3k1a2Sorted M k then ((h2q3k1a2Sorted M k).idxOf m : ℤ) else -1) ∧
  oracleLightDenseSpan live out (h2q3k1a2CatLen (M+k))

/-- (B-1, `a1`) `cat(M, k, g, pw, out)`: the catalog from the good table at `g` (defined on
`M`-sets only, so the scan tests the popcount). -/
def H2Q3K1a2CatSpec (c : ℕ) (A : H2Q3K1a2Addr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d M k g pw out : ℕ) (mem : ℕ → ℤ) (live : Set ℤ),
    Std lim → d+4 ≤ lim.depth → ((2^(M+k+1) : ℕ) : ℤ) ≤ lim.word →
    (∀ Q : WalshBandBlock M k, mem (g+h2q3k1aMask Q.1) =
      if Q ∈ selectorPhysicalGoodCatalog M k then 1 else 0) →
    oracleLightDenseSpan live g (2^(M+k)) → Seg mem pw (powList 2 (M+k+1)) →
    oracleLightDenseSpan live pw (M+k+1) →
    g+2^(M+k) ≤ out → pw+(M+k+1) ≤ out → out+h2q3k1a2CatLen (M+k) ≤ lim.space →
    IMeets lim P A.a1 d [(M : ℤ),(k : ℤ),(g : ℤ),(pw : ℤ),(out : ℤ)] mem live
      (c*((M+k+1)*2^(M+k)))
      (fun _ μ' r' => (∀ y, Outside out (h2q3k1a2CatLen (M+k)) y → μ' y = mem y) ∧ live ⊆ r' ∧
        H2Q3K1a2CatAt μ' r' M k out)

/-- The rank-ordered band index (`l2wbvBandIdx`): rank, normal bits, axis `a`, the middle pair. -/
def h2q3k1a2RIdx {M k : ℕ} (ρ : ℕ) (nb a : Fin k → Bool) (h : (Fin M → Bool) × (Fin M → Bool)) :
    ℕ :=
  ((ρ*2^k+h2q3k1aBits nb)*2^k+h2q3k1aBits a)*4^M+(h2q3k1aBits h.1+2^M*h2q3k1aBits h.2)

/-- A rank-ordered band table at `g`: the row of rank `ρ` holds `v Q` for the good block `Q` of
rank `ρ`; all `B·4^L` cells are bounded by `bd` and live. -/
def H2Q3K1a2RTabAt (mem : ℕ → ℤ) (live : Set ℤ) (M k B : ℕ) (v : WalshBandTransform ℤ M k)
    (bd g : ℕ) : Prop :=
  (∀ Q ∈ selectorPhysicalGoodCatalog M k, ∀ ρ,
    (h2q3k1a2Sorted M k)[ρ]? = some (h2q3k1aMask Q.1) →
    ∀ nb a h, mem (g+h2q3k1a2RIdx ρ nb a h) = v Q nb a h) ∧
  (∀ t < B*4^(M+k), |mem (g+t)| ≤ (bd : ℤ)) ∧ oracleLightDenseSpan live g (B*4^(M+k))

/-- The physical band of slab `slab` and band number `bandNo` (`l2bkBand`). -/
def h2q3k1a2Phys {x : OracleInst} [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (slab bandNo : ℕ) (right : Bool) : WalshBandTransform ℤ (mid x hp) (outer x hp) :=
  let layout := oracleUnitPackedLayout x (slab*(x.n*x.n)) hp
  let good := selectorPhysicalGoodCatalog layout.middleBits (outer x hp)
  layout.physicalWalshBand right source good (selectorPhysicalSortedSuffixRank good) bandNo

/-- The source scratch beyond the table (the clobber of `l2wbv_src_run`). -/
def h2q3k1a2SrcLen (M k B : ℕ) : ℕ := 3+2*(B*4^(M+k))+8*4^M+64

/-- (B-2, `a2`) `src(r₀, side, slab, bandNo, B, g)`: the 0/1 source table by rank at `g+3`. The
residues come from `red` (rows `bc`, `ac` at `red+n²`), and `n, s, p` from the pass context.
The key is that of a request `z` (out-of-range band numbers are not needed). -/
def H2Q3K1a2SrcSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3K1a2Addr) (P : Program) :
    Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem₀ mem : ℕ → ℤ) (live₀ live : Set ℤ) (o : H2Q3KObj x hp) (oc : ℕ) (right : Bool)
    (z : Fin (h2QReqs x hp)) (slab bandNo g : ℕ),
    H2Q3K1a2Pre Q ps lim hn source plan b hb mem₀ mem live₀ live o oc → d+8 ≤ lim.depth →
    slab = h2q3k1aSlab z → bandNo = h2q3k1aBandNo hn source z right →
    h2q3k1aWk oc (h2QSites x hp) o.D.count ≤ g →
    g+h2q3k1a2SrcLen (mid x hp) (outer x hp) (h2q3k1a2Sorted (mid x hp) (outer x hp)).length ≤
      oc+h2Q3KColWs o.D →
    IMeets lim P A.a2 d [(o.r₀ : ℤ),(if right then 1 else 0),(slab : ℤ),(bandNo : ℤ),
        ((h2q3k1a2Sorted (mid x hp) (outer x hp)).length : ℤ),(g : ℤ)] mem live
      (c*((o.D.count+1)*(h2QSites x hp+1)^4))
      (fun _ μ' r' => (∀ y, Outside g (h2q3k1a2SrcLen (mid x hp) (outer x hp)
          (h2q3k1a2Sorted (mid x hp) (outer x hp)).length) y → μ' y = mem y) ∧ live ⊆ r' ∧
        H2Q3K1a2RTabAt μ' r' (mid x hp) (outer x hp) (h2q3k1a2Sorted (mid x hp) (outer x hp)).length
          (h2q3k1a2Phys hp source slab bandNo right) 1 (g+3))

/-- (B-3, `a3`) `fwht(M, k, B, g)`, in place over the `a` axis (stride `4^M`, `k` stages). -/
def H2Q3K1a2FwhtSpec (c : ℕ) (A : H2Q3K1a2Addr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d M k B g : ℕ) (v : WalshBandTransform ℤ M k) (mem : ℕ → ℤ) (live : Set ℤ),
    Std lim → d+4 ≤ lim.depth → ((2^k*(B*4^(M+k)+1) : ℕ) : ℤ) ≤ lim.word →
    B = (h2q3k1a2Sorted M k).length → H2Q3K1a2RTabAt mem live M k B v 1 g →
    g+B*4^(M+k) ≤ lim.space →
    IMeets lim P A.a3 d [(M : ℤ),(k : ℤ),(B : ℤ),(g : ℤ)] mem live (c*((k+1)*(B*4^(M+k)+1)))
      (fun _ μ' r' => (∀ y, Outside g (B*4^(M+k)) y → μ' y = mem y) ∧ live ⊆ r' ∧
        H2Q3K1a2RTabAt μ' r' M k B (walshTransformBand v) (2^k) g)

/-- The source-local first-accept gate of `walshRegionalSourceGatedBand` at shift index `ti`. -/
def h2q3k1a2Gate {M k : ℕ} (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (regions : Finset ℕ)
    (sites : ℕ → Finset (Fin (M+k))) (cap : ℕ → ℕ) (shifts : List (Fin M → ZMod 2)) (ti : ℕ)
    (Q : WalshBandBlock M k) (h : Fin M → Bool) : Bool :=
  decide (routeTranslation shifts
    (fun q s => walshRegionalTranslationGood Γ Q regions sites cap (walshVectorEquiv M q) s)
    ((walshMiddleShift (shifts.getD ti 0)).symm h) = some ti)

/-- The gate region: the table (`B·2^M ≤ B·2^L`) and the scratch of `l2gOuter_imeets`. -/
def h2q3k1a2GateLen (L B pairC : ℕ) : ℕ := B*2^L+2^L+(pairC+8)*(L+2)+64

/-- (B-4, `a4`) `gate(r₀, side, ti, lc, sc, out)`: the gate table by rank at `out` (`ρ·2^M + bits h`),
for side `right` (shifts, caps of that side), from `Γ.1` at `lc` and the sorted masks at `sc`, whose count `B` sits just below them at
`sc-1` (the catalog's layout: count at `out`, masks from `out+1`). -/
def H2Q3K1a2GateSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3K1a2Addr) (P : Program) :
    Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem₀ mem : ℕ → ℤ) (live₀ live : Set ℤ) (o : H2Q3KObj x hp) (oc : ℕ) (right : Bool)
    (ti sc out : ℕ),
    H2Q3K1a2Pre Q ps lim hn source plan b hb mem₀ mem live₀ live o oc → d+8 ≤ lim.depth →
    H2Q3K1a2GammaAt mem live (mid x hp) (outer x hp) (h2q3k1aLc oc (h2QSites x hp)) →
    (∀ ρ < (h2q3k1a2Sorted (mid x hp) (outer x hp)).length,
      mem (sc+ρ) = (((h2q3k1a2Sorted (mid x hp) (outer x hp))[ρ]?).getD 0 : ℤ)) →
    oracleLightDenseSpan live sc (h2q3k1a2Sorted (mid x hp) (outer x hp)).length →
    1 ≤ sc → sc+(h2q3k1a2Sorted (mid x hp) (outer x hp)).length ≤ lim.space → mem (sc-1) = ((h2q3k1a2Sorted (mid x hp) (outer x hp)).length : ℤ) →
    ((sc-1 : ℕ) : ℤ) ∈ live →
    ti < (if right then plan.shiftsR else plan.shiftsL).length →
    h2q3k1aWk oc (h2QSites x hp) o.D.count ≤ out →
    out+h2q3k1a2GateLen (mid x hp+outer x hp) (h2q3k1a2Sorted (mid x hp) (outer x hp)).length
      ps.pairC ≤ oc+h2Q3KColWs o.D →
    (sc+(h2q3k1a2Sorted (mid x hp) (outer x hp)).length ≤ out ∨
      out+h2q3k1a2GateLen (mid x hp+outer x hp) (h2q3k1a2Sorted (mid x hp) (outer x hp)).length
        ps.pairC ≤ sc) →
    IMeets lim P A.a4 d [(o.r₀ : ℤ),(if right then 1 else 0),(ti : ℤ),
        (h2q3k1aLc oc (h2QSites x hp) : ℤ),(sc : ℤ),(out : ℤ)] mem live
      (c*((o.D.count+1)*(h2QSites x hp+1)^4))
      (fun _ μ' r' => (∀ y, Outside out (h2q3k1a2GateLen (mid x hp+outer x hp)
          (h2q3k1a2Sorted (mid x hp) (outer x hp)).length ps.pairC) y → μ' y = mem y) ∧
        live ⊆ r' ∧
        (∀ Q ∈ selectorPhysicalGoodCatalog (mid x hp) (outer x hp), ∀ ρ,
          (h2q3k1a2Sorted (mid x hp) (outer x hp))[ρ]? = some (h2q3k1aMask Q.1) →
          ∀ h : Fin (mid x hp) → Bool,
            μ' (out+ρ*2^mid x hp+h2q3k1aBits h) =
              if h2q3k1a2Gate (APSP.PriceCertificate.deterministicBinaryLocatorMatrices (mid x hp)
                  (outer x hp) Finset.univ).1 plan.regions plan.sites
                  (if right then plan.capR else plan.capL)
                  (if right then plan.shiftsR else plan.shiftsL) ti Q h
              then 1 else 0) ∧
        oracleLightDenseSpan r' out ((h2q3k1a2Sorted (mid x hp) (outer x hp)).length*2^mid x hp))

/-- (B-top) The band driver meets `H2Q3K1aBandSpec` at `top`. -/
def H2Q3K1a2BandGive (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (B : H2Q3K1a2Addr) (P : Program) :
    Prop :=
  ∀ A : H2Q3K1aAddr, A.band = B.top → H2Q3K1aBandSpec Q ps c A P

/-! ## Loc (K1a-a): tab, pass, good, top -/

/-- (L-1, `a1`) The legacy subset-table / survivor-flag procedure `locMainBody` (library
`locProcs`), ABI `[m, W, start, len, tab, mat, act, ctx, flag]`: `locMain_meets` and
`locMain_initialized` in `IMeets` form. -/
def H2Q3K1a2LTabSpec (c : ℕ) (A : H2Q3K1a2Addr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d m W start len tab act mat ctx : ℕ) (flag : Bool)
    (Am : Matrix (Fin m) (Fin W) (ZMod 2)) (μ : ℕ → ℤ) (live : Set ℤ)
    (Y : LocLay lim m W tab act mat ctx),
    d+8 < lim.depth → start ≤ tab → ctx+7+m+m*m+m ≤ start+len → start+len ≤ lim.space →
    (flag = true → mat+m*W ≤ start ∧
      ∀ (i : Fin m) (q : Fin W), μ (mat+i.val*W+q.val) = ((Am i q).val : ℤ)) →
    (oracleLightDenseSpan live mat ((m*W : ℕ) : ℤ) ∨ (start ≤ mat ∧ mat+m*W ≤ start+len)) →
    IMeets lim P A.a1 d (locMainVals m W start len tab mat act ctx flag) μ live
      (c*locMainTime m W len)
      (fun _ μ' r' => (∀ i < W.choose m, ∀ q < W, μ' (tab+i*W+q) = locRow Y.mW i q) ∧
        (∀ i < W.choose m, μ' (act+i) = locActAt flag Am Y.mW i) ∧ (∀ z < start, μ' z = μ z) ∧
        live ⊆ r' ∧ oracleLightDenseSpan r' start len)

/-- (L-2, `a2`) The generic greedy pass (`LpMainSpec`, library `locPassLib`). -/
def H2Q3K1a2LPassSpec (c : ℕ) (A : H2Q3K1a2Addr) (P : Program) : Prop :=
  ∀ (lim : Limits) (dep d W F tab act dst scr : ℕ) (useAct comp : Bool)
    (S : Fin F → Finset (Fin W)) (Af : Fin F → Bool) (mem : ℕ → ℤ) (live : Set ℤ),
    dep+11 < lim.depth → (lim.space : ℤ) ≤ lim.word →
    ((2^(W+1)*((W+1)^3*(F+1)) : ℕ) : ℤ) ≤ lim.word →
    scr+lpScratchLen d W ≤ lim.space →
    d ≤ W → dst+d*W ≤ tab → tab+W*F ≤ act → act+F ≤ scr →
    TabHolds mem tab S → oracleLightDenseSpan live tab (W*F) →
    (useAct = true → (∀ i : Fin F, mem (act+i.val) = if Af i then 1 else 0) ∧
      oracleLightDenseSpan live act F) →
    (useAct = false → ∀ i, Af i = true) →
    IMeets lim P A.a2 dep [(d : ℤ), W, F, tab, act, (useAct.toNat : ℤ), (comp.toNat : ℤ), dst, scr]
      mem live (c*((W+1)^6*(2^d*(F+1)))) fun _ μ' live' =>
        (∀ (i : Fin d) (q : Fin W), μ' (dst+i.val*W+q.val) =
          (((locPassMatrix d W F (locPassSubsets S comp) Af) i q).val : ℤ)) ∧
        oracleLightDenseSpan live' dst (d*W) ∧
        ∀ z, (z < dst ∨ (dst+d*W ≤ z ∧ z < scr)) → μ' z = mem z

/-- The scratch of `good`. -/
def h2q3k1a2GoodScr (L : ℕ) : ℕ := 16*(L+8)^2*(2^L+1)

/-- (L-3, `a3`) `good(M, k, lc, scr)`: the good table at `lc+L·L` from `Γ, Ξ` at `lc` (the catalog
scan `pcCatalogMain_meets` and a scatter of its masks into a zeroed `2^L` table). -/
def H2Q3K1a2LGoodSpec (c : ℕ) (A : H2Q3K1a2Addr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d M k lc scr : ℕ) (mem : ℕ → ℤ) (live : Set ℤ),
    Std lim → d+14 ≤ lim.depth → ((2^(4*(M+k)+4) : ℕ) : ℤ) ≤ lim.word →
    H2Q3K1a2GammaAt mem live M k lc → lc+(M+k)*(M+k)+2^(M+k) ≤ scr →
    scr+h2q3k1a2GoodScr (M+k) ≤ lim.space →
    IMeets lim P A.a3 d [(M : ℤ),(k : ℤ),(lc : ℤ),(scr : ℤ)] mem live (c*((M+k+1)^6*4^(M+k)))
      (fun _ μ' r' => (∀ y, y < lc+(M+k)*(M+k) → μ' y = mem y) ∧
        (∀ y, lc+(M+k)*(M+k)+2^(M+k) ≤ y → y < scr → μ' y = mem y) ∧
        (∀ y, scr+h2q3k1a2GoodScr (M+k) ≤ y → μ' y = mem y) ∧ live ⊆ r' ∧
        H2Q3K1aLocAt μ' r' M k lc)

/-- (L-top) The locator driver meets `H2Q3K1aLocSpec` at `top`. -/
def H2Q3K1a2LocGive (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (B : H2Q3K1a2Addr) (P : Program) :
    Prop :=
  ∀ A : H2Q3K1aAddr, A.loc = B.top → H2Q3K1aLocSpec Q ps c A P

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankKSubParts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' `bank` fill: the shared tool stubs

| stub | size | notes |
|---|---|---|
| `h2Q3K_iexec_restrict` | S | induction on `OracleNativeInitializedExec`. A store is `Addr`-checked under the small limits, so it is below `top`. `Expr.Safe`/`Cond.Safe` only grow with the space. |
| `h2Q3KT_twelve_le` | S | `selectorHighDictionaryRawRows_le_cappedCount` (SelectorHighDictionaryPreparedBudget.lean:10, unconditional) plus `h2Q3KT_count` |
| `h2Q3KT_count` | M | template `h2q3m2_rank_formula` (FrontierH2_Q3_MargM2Rank). Use `h2q3m2_maskCode_val`/`h2q3m2_ordered_eq`: the mask codes and block sizes agree under the order isomorphism `e`. |
| `h2Q3KT_offsets` | S | from the block sizes agreeing code by code (same proof as `h2Q3KT_count`) |
| `h2Q3KT_leaf` | M | the rank formula on both sides: the rank of `β` over `D.I` is the rank of `β ∘ e.symm` |
| `h2Q3KT_links` | M | from `h2Q3KT_leaf`, the lookup (rank) transport, and `schedule[k] = e (scheduleI[k])` (`StrictMono e`) |

The corollary `h2Q3K_imeets_restrict` is proved here.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3kl_safe {l l' : Limits} (hw : l'.word = l.word) (hs : l'.space ≤ l.space)
    (σ : State) : ∀ e : Expr, e.Safe l' σ → e.Safe l σ := by
  intro e
  induction e with
  | const c => simp [Expr.Safe, hw]
  | var v => simp [Expr.Safe]
  | load a ih =>
    simp only [Expr.Safe, Limits.Addr]
    rintro ⟨h1, h2, h3⟩
    exact ⟨ih h1, h2, lt_of_lt_of_le h3 (by exact_mod_cast hs)⟩
  | op o a b iha ihb =>
    simp only [Expr.Safe]
    rintro ⟨h1, h2, h3⟩
    exact ⟨iha h1, ihb h2, by rw [← hw]; exact h3⟩

theorem h2q3kl_csafe {l l' : Limits} (hw : l'.word = l.word) (hs : l'.space ≤ l.space)
    (σ : State) : ∀ c : Cond, c.Safe l' σ → c.Safe l σ := by
  intro c
  cases c <;> (rintro ⟨h1, h2⟩; exact ⟨h2q3kl_safe hw hs σ _ h1, h2q3kl_safe hw hs σ _ h2⟩)

/-- (tool, S) **Restricted limits.** A run under `⟨lim.word, top, lim.depth⟩` is a run under
`lim` (`top ≤ lim.space`) and leaves every cell at or above `top` unchanged. -/
theorem h2Q3K_iexec_restrict {lim : Limits} {top : ℕ} (htop : top ≤ lim.space) {P : Program}
    {d t : ℕ} {s : Stmt} {σ σ' : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec (h2Q3KLim lim top) P d s σ σ' t r r') :
    OracleNativeInitializedExec lim P d s σ σ' t r r' ∧ ∀ z, top ≤ z → σ'.mem z = σ.mem z := by
  have hw : (h2Q3KLim lim top).word = lim.word := rfl
  have hs : (h2Q3KLim lim top).space ≤ lim.space := htop
  induction h with
  | skip => exact ⟨.skip, fun _ _ => rfl⟩
  | set hs' hr =>
    exact ⟨.set (h2q3kl_safe hw hs _ _ hs') hr, fun _ _ => rfl⟩
  | store ha he haddr hra hre =>
    rename_i d σ a e r
    refine ⟨.store (h2q3kl_safe hw hs _ _ ha) (h2q3kl_safe hw hs _ _ he)
      ⟨haddr.1, lt_of_lt_of_le haddr.2 (by exact_mod_cast hs)⟩ hra hre, ?_⟩
    intro z hz
    show Function.update σ.mem (a.val σ).toNat (e.val σ) z = σ.mem z
    apply Function.update_of_ne
    have h1 : (a.val σ) < top := haddr.2
    have h2 := haddr.1
    omega
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨h1, f1⟩ := ih₁
    obtain ⟨h2, f2⟩ := ih₂
    exact ⟨.seq h1 h2, fun z hz => (f2 z hz).trans (f1 z hz)⟩
  | iteTrue hsf hc hr _ ih =>
    exact ⟨.iteTrue (h2q3kl_csafe hw hs _ _ hsf) hc hr ih.1, ih.2⟩
  | iteFalse hsf hc hr _ ih =>
    exact ⟨.iteFalse (h2q3kl_csafe hw hs _ _ hsf) hc hr ih.1, ih.2⟩
  | whileFalse hsf hc hr =>
    exact ⟨.whileFalse (h2q3kl_csafe hw hs _ _ hsf) hc hr, fun _ _ => rfl⟩
  | whileTrue hsf hc hr _ _ ih₁ ih₂ =>
    exact ⟨.whileTrue (h2q3kl_csafe hw hs _ _ hsf) hc hr ih₁.1 ih₂.1,
      fun z hz => (ih₂.2 z hz).trans (ih₁.2 z hz)⟩
  | call hsf hr hp hd _ ih =>
    exact ⟨.call (fun e he => h2q3kl_safe hw hs _ _ (hsf e he)) hr hp hd ih.1, ih.2⟩

/-- (proved) `IMeets` under the restricted limits gives `IMeets` under `lim` with the upper
frame. -/
theorem h2Q3K_imeets_restrict {lim : Limits} {top : ℕ} (htop : top ≤ lim.space) {P : Program}
    {p d : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ}
    {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} (h : IMeets (h2Q3KLim lim top) P p d vals μ r T R) :
    IMeets lim P p d vals μ r T (fun ret μ' r' => R ret μ' r' ∧ ∀ z, top ≤ z → μ' z = μ z) := by
  obtain ⟨body, hb, σ', c, r', he, hc, hq⟩ := h
  obtain ⟨he', hup⟩ := h2Q3K_iexec_restrict htop he
  exact ⟨body, hb, σ', c, r', he', hc, hq, hup⟩

section Transport

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- (math, S) The capped count covers the raw rows: `12^L ≤ count` (`L = mid+outer`). It is
`selectorHighDictionaryRawRows_le_cappedCount` (unconditional) over the transported sites, then
`h2Q3KT_count` and `StrictMono e` from the record. Used for the F1a tables (`12^L`, `8^L`, `2^L`
cells) and the F1b clock. -/
theorem h2Q3KT_twelve_le {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {o : H2Q3KObj x hp}
    (h : o.Rec Q ps lim hn source plan b hb mem live) :
    12^(mid x hp+outer x hp) ≤ o.D.count := by
  sorry

/-- (transport, M) The capped-base counts agree. -/
theorem h2Q3KT_count (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp))
    (he : letI := D.ord; StrictMono e) :
    h2Q3KTCount D e = D.count := by
  sorry

open Classical in
/-- (transport, S) The mask-block offset tables agree (as lists; the code ranges have the same
length `2^sites+1`). -/
theorem h2Q3KT_offsets (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp))
    (he : letI := D.ord; StrictMono e) (m : ℕ) :
    (letI := D.fin; letI := D.ord;
      (alignedBlockOffsets (alignedMaskBlockSize D.sites D.cap)).toList.getD m 0) =
      (alignedBlockOffsets (alignedMaskBlockSize (h2Q3KTSites D e) D.cap)).toList.getD m 0 := by
  sorry

/-- (transport, M) The leaves agree: the rank-`j` base over `D.I` is the rank-`j` base over
`Fin sites` read through `e`. -/
theorem h2Q3KT_leaf (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp))
    (he : letI := D.ord; StrictMono e) (j : Fin D.count) :
    h2Q3KLeaf D j = h2Q3KTLeaf D e (Fin.cast (h2Q3KT_count D e he).symm j) ∘ e := by
  sorry

/-- (transport, M) The link tables agree. -/
theorem h2Q3KT_links (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp))
    (he : letI := D.ord; StrictMono e) {mem : ℕ → ℤ} {links dst zc : ℕ}
    (h : H2Q3KTLinksAt D e mem links dst zc) : H2Q3KLinksAt D mem links dst zc := by
  sorry

end Transport

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankParts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' `bank` fill: the parts (stubs)

There is one theorem per procedure of the fill kit (`FrontierH2_Q3_DictBankFmt`, which has the
specifications, the call graph and the driver algorithm), plus the every-input caps. The
assembly in `FrontierH2_Q3_DictBankFill` is proved and links them.

| part | size | notes |
|---|---|---|
| `h2Q3K_k1a_octx` | L | two entries: `octx` and the operand reader `oper` (`H2Q3KOperOK`); see the cost risk in `H2Q3KOctxSpec` |
| `h2Q3K_k1b_dict` | L | the relocated 48-word seeded dictionary; the reader contract is a hypothesis of the spec |
| `h2Q3K_k1c_obs` | M | `octx` twice, `dict` twice, one product loop; values by `h2Q3K_obs_eq` |
| `h2Q3K_k2_links` | M | `oracleLightHighCappedZetaLinkSchedule_produces` installed |
| `h2Q3K_k3_szeta` | M | `oracleLightLCMCappedSeedZeta_meets`/`_initialized` re-proved with index parameters |
| `h2Q3K_k4_store` | S | `selectorHighZetaColumnStore_meets`/`_initialized` |
| `h2Q3K_k5_driver` | M | the driver of the module doc of `FrontierH2_Q3_DictBankFmt` |
| `h2Q3K_caps` | M | math: work, cells and `h2Q3KW` are `polyBound s k pars` on every input |

The driver's proof also needs these, which its prover states and proves:
* the value bounds `h2Q3K_words`: the seeds (`|seed| ≤ B`, `5^sites·B ≤ h2Q3KW`), the operand bound
  of `H2Q3KDictSpec` (`(B+1)·16^(sites+1) ≤ h2Q3KW`), `(2n)^132 ≤ h2Q3KW`, and
  `lcmUpto(2·mid)·|obs| ≤ h2Q3KW`. These follow from `h2Q3K_guard` and the template of
  `h2Q3K_cellCap`.
* the query counts `h2Q3K_queryCounts`: the query of a request has `2·mid` private and `2·outer`
  ordinary sites. This is the shared-count lemma of `highWalshQuery`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Native parts -/

/-- (F1a, L) `octx` and the operand reader (entries `![octx, oper]`). -/
theorem h2Q3K_k1a_octx (Q : H2MDictReq) (ps : PlanStage) (hpc : ps.pairC ≤ planPairC) : ∃ c : ℕ,
    Nonempty (H2Q3KPart 2 (fun A => ![A.octx, A.oper]) (fun _ _ => True)
      (H2Q3KOctxSpec Q ps c)) := by
  sorry

/-- (F1b, L) One capped dictionary. -/
theorem h2Q3K_k1b_dict (Q : H2MDictReq) (ps : PlanStage) : ∃ c : ℕ,
    Nonempty (H2Q3KPart 1 (fun A _ => A.dict) (fun _ _ => True) (H2Q3KDictSpec Q ps c)) := by
  sorry

/-- (F1c, M) The observations of one request, from `octx` and `dict`. -/
theorem h2Q3K_k1c_obs (Q : H2MDictReq) (ps : PlanStage) (ca cb : ℕ) : ∃ c : ℕ,
    Nonempty (H2Q3KPart 1 (fun A _ => A.obs)
      (fun A P => H2Q3KOctxSpec Q ps ca A P ∧ H2Q3KDictSpec Q ps cb A P)
      (H2Q3KObsSpec Q ps c)) := by
  sorry

/-- (F2, M) The capped zeta link table. -/
theorem h2Q3K_k2_links (Q : H2MDictReq) (ps : PlanStage) : ∃ c : ℕ,
    Nonempty (H2Q3KPart 1 (fun A _ => A.links) (fun _ _ => True) (H2Q3KLinksSpec Q ps c)) := by
  sorry

/-- (F3, M) The LCM seed and the capped zeta passes, relocatable. -/
theorem h2Q3K_k3_szeta : ∃ c : ℕ,
    Nonempty (H2Q3KPart 1 (fun A _ => A.szeta) (fun _ _ => True) (H2Q3KSzetaSpec c)) := by
  sorry

/-- (F4, S) The column store. -/
theorem h2Q3K_k4_store : ∃ c : ℕ,
    Nonempty (H2Q3KPart 1 (fun A _ => A.store) (fun _ _ => True) (H2Q3KStoreSpec c)) := by
  sorry

/-- (F5, M) The driver. -/
theorem h2Q3K_k5_driver (Q : H2MDictReq) (ps : PlanStage) (c1 c2 c3 c4 : ℕ) : ∃ c : ℕ,
    Nonempty (H2Q3KPart 1 (fun A _ => A.driver)
      (fun A P => H2Q3KObsSpec Q ps c1 A P ∧ H2Q3KLinksSpec Q ps c2 A P ∧ H2Q3KSzetaSpec c3 A P ∧
        H2Q3KStoreSpec c4 A P)
      (H2Q3KDriverSpec Q ps c)) := by
  sorry

/-! ## Math parts -/

/-- (caps, math M) **Every-input caps.** The fill work, the fill cells and the word bound
`h2Q3KW` are at most `polyBound s k pars`.

Proof sketch:
* The guard `h2Q3K_guard` (from the words record's `H2QCtxOk`) gives `(s·p)^4 ≤ n`. Then
  `mid, outer, sites = O(log n)`, so `(sites+8)^4 ≤ n^{O(1)}`.
* `count ≤ 5^sites ≤ n^{O(1)}` (`count = Σ` over masks of `4^|mask|`).
* `tags·cols ≤ 2·reqs` (`H2MDictPack`, in the words record) and `reqs ≤ n^{O(1)}`.
* `h2Q3KW = polyBound h2Q3ValK h2Q3ValK [n]` lifts by `h2Q3_polyBound_n_le`. -/
theorem h2Q3K_caps (Q : H2MDictReq) (ps : PlanStage) : ∃ s k : ℕ,
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3KObj x hp), o.Rec Q ps lim hn source plan b hb mem live →
      h2Q3KFillWork o.D ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3KFillCells o.D ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3KW x ≤ polyBound s k (foldedScratchOracleTask.pars x) := by
  sorry

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK1aParts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1a `octx`/`oper`: the stubs and the composition

| stub | size | template | notes |
|---|---|---|---|
| `h2Q3K1a_reader` | S | the loop pattern of `h2q3k1cLoop_iends` (FrontierH2_Q3_DictBankK1cLoop) | straight-line plus one `for` loop. Index bound `idx u < 12^L` (digits `< 4`, `< 3`). No writes outside the locals, so the frame holds on both sides of `[fr, fr+ReadWs)`. |
| `h2Q3K1a_loc` | L | FrontierP_Cover_Loc* (native locator computation), `deterministicBinaryLocatorMatrices` (GoodLocators.lean:2452), `selectorPhysicalGoodCatalog` (SelectorPhysicalBands.lean:29) | the greedy over the `C(L,M)` subsets in `2^{1.1L}·poly`, then the good table by mask code. Split `Γ` (`singleBinaryLocatorMatrix`) from `Ξ` (survivors) if it runs long. |
| `h2Q3K1a_band` | L | `oracleUnitPackedLayout.physicalWalshBand`, FrontierL2_Build_BKVecRawBandsSrc* (source cells from `red`), FrontierH2_Q3_DictWordsPos* (positions) | three passes: source cells, an in-place FWT over the frequency bits (`walshTransformBand`, `8^L·k`), then translation (`walshMiddleShift`) and the gate (`walshRegionalSourceGatedBand`) per cell. The shifts and regions come from `PlanStored` (FrontierSkeleton.lean:149), reached through the words record. Split into `src`, `fwt` and `gate` sub-parts if it is too long. |
| `h2Q3K1a_fill` | M | `walshGlobalOperand`/`walshGlobalRead` (WalshGlobalOperands.lean:29-64), `walshRegionalCrop` (LowRunFactors.lean:1222), `h2q3k1a_op_eq` (proved) | one loop over the `12^L` words: rare/private sets, the locator address from `Γ, Ξ` at `lc`, the good-table test, one band read, the run test, `2^rare`, the crop test over `PlanStored` regions. |
| `h2Q3K1a_top` | M | `h2q3sDivBody`/`h2q3bDiv_imeets` (the request split `z ↦ (q, ρ)`), `powTable_meets`, the K1c composition pattern | writes `[oc+2, ρ-L]`, the reader record and the place tables, then calls `loc`, `band`, `fill`. The reader contract comes from `H2Q3K1aReaderSpec` at `top = oc+ColWs`, with the fuel raised by `IMeets.mono`. The table sizes come from `h2Q3KT_twelve_le`. |

`h2Q3K_k1a_octx_of_parts : type_of% @h2Q3K_k1a_octx` is proved here.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (K1a-r, S) The fixed reader meets the reader contract. -/
theorem h2Q3K1a_reader : ∃ cr : ℕ, ∀ (P : Program) (pOper : ℕ),
    P[pOper]? = some h2q3k1aReaderBody → H2Q3K1aReaderSpec cr pOper P := by
  sorry

/-- (K1a-a, L) The locator sub-part. -/
theorem h2Q3K1a_loc (Q : H2MDictReq) (ps : PlanStage) : ∃ c : ℕ,
    Nonempty (H2Q3KSub H2Q3K1aAddr 1 (fun A _ => A.loc) (fun _ _ => True)
      (H2Q3K1aLocSpec Q ps c)) := by
  sorry

/-- (K1a-b, L) The band sub-part. -/
theorem h2Q3K1a_band (Q : H2MDictReq) (ps : PlanStage) : ∃ c : ℕ,
    Nonempty (H2Q3KSub H2Q3K1aAddr 1 (fun A _ => A.band) (fun _ _ => True)
      (H2Q3K1aBandSpec Q ps c)) := by
  sorry

/-- (K1a-c, M) The operand-table sub-part. -/
theorem h2Q3K1a_fill (Q : H2MDictReq) (ps : PlanStage) : ∃ c : ℕ,
    Nonempty (H2Q3KSub H2Q3K1aAddr 1 (fun A _ => A.fill) (fun _ _ => True)
      (H2Q3K1aFillSpec Q ps c)) := by
  sorry

/-- (K1a-t, M) The top `octx` sub-part. -/
theorem h2Q3K1a_top (Q : H2MDictReq) (ps : PlanStage) (hpc : ps.pairC ≤ planPairC)
    (cl cb cf cr : ℕ) : ∃ c : ℕ,
    Nonempty (H2Q3KSub H2Q3K1aAddr 1 (fun A _ => A.octx)
      (fun A P => H2Q3K1aLocSpec Q ps cl A P ∧ H2Q3K1aBandSpec Q ps cb A P ∧
        H2Q3K1aFillSpec Q ps cf A P ∧ H2Q3K1aReaderSpec cr A.oper P)
      (H2Q3K1aTopSpec Q ps c)) := by
  sorry

/-! ## Composition (proved) -/

/-- (proved) The F1a part from the sub-parts. -/
def h2q3k1aPart (Q : H2MDictReq) (ps : PlanStage) (cl cb cf cr c : ℕ)
    (sL : H2Q3KSub H2Q3K1aAddr 1 (fun A _ => A.loc) (fun _ _ => True) (H2Q3K1aLocSpec Q ps cl))
    (sB : H2Q3KSub H2Q3K1aAddr 1 (fun A _ => A.band) (fun _ _ => True) (H2Q3K1aBandSpec Q ps cb))
    (sF : H2Q3KSub H2Q3K1aAddr 1 (fun A _ => A.fill) (fun _ _ => True) (H2Q3K1aFillSpec Q ps cf))
    (sT : H2Q3KSub H2Q3K1aAddr 1 (fun A _ => A.octx)
      (fun A P => H2Q3K1aLocSpec Q ps cl A P ∧ H2Q3K1aBandSpec Q ps cb A P ∧
        H2Q3K1aFillSpec Q ps cf A P ∧ H2Q3K1aReaderSpec cr A.oper P)
      (H2Q3K1aTopSpec Q ps c))
    (hR : ∀ (P : Program) (pOper : ℕ), P[pOper]? = some h2q3k1aReaderBody →
      H2Q3K1aReaderSpec cr pOper P) :
    H2Q3KPart 2 (fun A => ![A.octx, A.oper]) (fun _ _ => True) (H2Q3KOctxSpec Q ps c) :=
  let n := sL.len+sB.len+sF.len+sT.len
  let base := fun A : H2Q3KAddr => A.oper-n
  let A1 := fun A : H2Q3KAddr => (⟨A.octx, A.oper, base A+sL.ent 0, base A+sL.len+sB.ent 0,
    base A+sL.len+sB.len+sF.ent 0⟩ : H2Q3K1aAddr)
  { lib := fun A => sL.lib (A1 A) ++ sB.lib (A1 A) ++ sF.lib (A1 A) ++ sT.lib (A1 A) ++
      [h2q3k1aReaderBody]
    len := n+1
    hlen := fun A => by simp [n, sL.hlen, sB.hlen, sF.hlen, sT.hlen]; omega
    ent := ![sL.len+sB.len+sF.len+sT.ent 0, n]
    spec := fun A P b hown hinst _ => by
      have hT : A.octx = b+(sL.len+sB.len+sF.len+sT.ent 0) := by simpa using hown 0
      have hO : A.oper = b+n := by simpa using hown 1
      have hb : base A = b := by simp only [base]; omega
      obtain ⟨h1234, h5⟩ := h2Q3K_installed_append hinst
      obtain ⟨h123, h4⟩ := h2Q3K_installed_append h1234
      obtain ⟨h12, h3⟩ := h2Q3K_installed_append h123
      obtain ⟨h1, h2⟩ := h2Q3K_installed_append h12
      simp only [List.length_append, sL.hlen, sB.hlen, sF.hlen, sT.hlen] at h2 h3 h4 h5
      have gL := sL.spec (A1 A) P b (fun i => by fin_cases i; simp [A1, hb]) h1 trivial
      have gB := sB.spec (A1 A) P (b+sL.len) (fun i => by fin_cases i; simp [A1, hb]) h2 trivial
      have gF := sF.spec (A1 A) P (b+(sL.len+sB.len))
        (fun i => by fin_cases i; simp [A1, hb]; omega) h3 trivial
      have hRd : P[A.oper]? = some h2q3k1aReaderBody := by
        rw [hO]; simpa [n, Nat.add_assoc] using h5 0 (by simp)
      have gT := sT.spec (A1 A) P (b+(sL.len+sB.len+sF.len))
        (fun i => by fin_cases i; simp [A1, hT]; omega) h4 ⟨gL, gB, gF, hR P _ hRd⟩
      exact gT A rfl rfl }

/-- (F1a, proved from the parts) -/
theorem h2Q3K_k1a_octx_of_parts : type_of% @h2Q3K_k1a_octx := by
  intro Q ps hpc
  obtain ⟨cr, hR⟩ := h2Q3K1a_reader
  obtain ⟨cl, ⟨sL⟩⟩ := h2Q3K1a_loc Q ps
  obtain ⟨cb, ⟨sB⟩⟩ := h2Q3K1a_band Q ps
  obtain ⟨cf, ⟨sF⟩⟩ := h2Q3K1a_fill Q ps
  obtain ⟨c, ⟨sT⟩⟩ := h2Q3K1a_top Q ps hpc cl cb cf cr
  exact ⟨c, ⟨h2q3k1aPart Q ps cl cb cf cr c sL sB sF sT hR⟩⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK1a2Parts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a: second-level stubs of `loc`, `band`, `fill`, and their compositions

Each K1a stub is a driver (`…Top`) over at most four helpers, linked by `h2q3k1a2Comp`. The
`_of_parts` theorems at the end (proved) give `h2Q3K1a_loc`, `h2Q3K1a_band`, `h2Q3K1a_fill`.
Sizes are lines of Lean for the proof (S ≤ 150, M ≤ 300, L ≤ 400).

| stub | size | template |
|---|---|---|
| `h2Q3K1a2_fScan` | M | one `for` over `L` digits. The private card and mask come from the digit `0`/`1` tests, the rare counts from digit `3`/`2`. For `nbits`, `binaryLocatorIndex … (.inr j)` lists the complement of the private set in reverse order (`retainedIndices`), so the scan runs from `L-1` down and adds `pw[j]` for the `j`-th outer site with digit `1`. Math: `binaryLocatorIndex` (GoodLocators). |
| `h2Q3K1a2_fAddr` | S | two nested `for` loops. The row parity is reduced mod 2 by a `while ≥ 2` subtract, or by `h2q3sDivBody`. Then `ret += pw[i]·bit`. |
| `h2Q3K1a2_fCrop` | S | two nested `for` loops with counters. Compare as `walshRegionalCrop` (LowRunFactors.lean:1222). |
| `h2Q3K1a2_fPrep` | M | follow `r₀+1 = rw → r₁ → ctx`, then `ctx+12 → freeBase` (`PlanStored`, FrontierSkeleton.lean:149). `powTable_meets` writes the powers. Each region row is unpacked from `siteMask` by long division (`h2q3sDivBody`) on `pw`. `nR ≤ pairC` comes from `PlanGood`. `outer = (10107·M+999)/1000 − M` by `pcCeil`. |
| `h2Q3K1a2_fTop` | M | the odometer over `c < 12^L`, with `L` digits base 4 and then `L` digits base 3 (`h2q3k1al_idx_word`/`_injective`, FrontierH2_Q3_DictBankL1aFillIdx). Per word: scan, good-table test, three `addr` calls, one band read at `h2q3k1aCell`, the run test, `2^rareN = pw[rareN]`, then `crop`. Math: `h2q3k1a_op_eq`. |
| `h2Q3K1a2_bCat` | S | a scan `m < 2^L` with a counter. `sorted[ρ] = m` and `rank[m] = ρ` for good `m`, `-1` otherwise. The popcount test uses `pw`. Math: `Finset.sort` equals the increasing filter. |
| `h2Q3K1a2_bSrc` | L | a shim writes the fake layout `lay` for `l2wbv_src_run` (FrontierL2_Build_BKVecRawBandsSrcRun): `lay+10 → stop`, with `n, s, p` at `stop, stop+5, stop+6`, read from the pass context (`ctx` = `slabArgVals ++ [stop]`). The residues come from `red+n²` (check `h2Q3Mat`: `bc = 1`, `ac = 2`). Math: `l2wbv_bandSrc_eq`, `l2wbvSrcVal_eq_leaf`, `l2bk_physicalWalshBand_congr`. |
| `h2Q3K1a2_bFwht` | S | `l2wbv_fwht_loop` (FrontierL2_Build_BKVecRawBandsFwht*) with the stride, plus `frontierL2WBV_bandFwht_done`. |
| `h2Q3K1a2_bGate` | M | `l2gOuter_imeets`, `l2gTab_imeets`, `l2gGate_imeets`, `l2gTable_math` (FrontierL2_Build_Gates*): the gate by sorted rank and the xor-shift route. The rows and caps come from `PlanStored`. |
| `h2Q3K1a2_bTop` | L | reads the key at `oc+5`. Splits `b ↦ (b / #R, b % #R)` by `h2q3sDivBody` (`O(M)`). The pointers are `cat` in the work area, `src` at `g`, then `fwht` and `gate`. Then a loop over the `8^L` cells `(m, nb, a, h)`: zero unless `rank[m] ≥ 0`. Otherwise read `g+3+RIdx(rank, nb, a, h ⊕ shifts)` (the translation `walshTranslatedBand`, xor by digit) and the gate at `rank·2^M + h_side`. Math: `walshRegionalSourceGatedBand` unfolds to mask ∘ translate ∘ transform. |
| `h2Q3K1a2_lTab` | M | relocate `locProcs` (FrontierP_Cover_LocMain), with `locMain_meets` and `locMain_initialized`. |
| `h2Q3K1a2_lPass` | S | relocate `locPassLib`, then apply `lpMain_spec` (FrontierP_Cover_LocPass, proved). |
| `h2Q3K1a2_lGood` | M | `pcCatalogMain_meets` (FrontierP_Cover_CatalogProcs), or the direct test of `selectorPhysicalGoodCatalog` per `M`-set, scattered into a zeroed `2^L` table at `lc+L·L`. |
| `h2Q3K1a2_lTop` | M | `M` comes from `r₀+7` and `k` from `pcCeil`. Layout in the work area. `lTab(flag=false)` then `lPass(d=M)` gives `Γ` at `lc`. `lTab(flag=true, mat=Γ)` then `lPass(d=k, comp, useAct)` gives `Ξ` at `lc+M·L`. Then `lGood`. Math: `pcΓ_fst_eq_pass`, `pcΓ_snd_eq_pass` (FrontierP_Cover_Locators). |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false

noncomputable section

/-! ## Fill -/

/-- (F-1, M) -/
theorem h2Q3K1a2_fScan : ∃ c : ℕ, Nonempty (H2Q3K1a2Help (·.a1) (H2Q3K1a2ScanSpec c)) := by
  sorry

/-- (F-2, S) -/
theorem h2Q3K1a2_fAddr : ∃ c : ℕ, Nonempty (H2Q3K1a2Help (·.a2) (H2Q3K1a2AddrSpec c)) := by
  sorry

/-- (F-3, S) -/
theorem h2Q3K1a2_fCrop : ∃ c : ℕ, Nonempty (H2Q3K1a2Help (·.a3) (H2Q3K1a2CropSpec c)) := by
  sorry

/-- (F-4, M) -/
theorem h2Q3K1a2_fPrep (Q : H2MDictReq) (ps : PlanStage) : ∃ c : ℕ,
    Nonempty (H2Q3K1a2Help (·.a4) (H2Q3K1a2FPrepSpec Q ps c)) := by
  sorry

/-- (F-top, M) -/
theorem h2Q3K1a2_fTop (Q : H2MDictReq) (ps : PlanStage) (c1 c2 c3 c4 : ℕ) : ∃ c : ℕ,
    Nonempty (H2Q3KSub H2Q3K1a2Addr 1 (fun A _ => A.top)
      (fun A P => H2Q3K1a2ScanSpec c1 A P ∧ H2Q3K1a2AddrSpec c2 A P ∧ H2Q3K1a2CropSpec c3 A P ∧
        H2Q3K1a2FPrepSpec Q ps c4 A P)
      (H2Q3K1a2FillGive Q ps c)) := by
  sorry

/-! ## Band -/

/-- (B-1, S) -/
theorem h2Q3K1a2_bCat : ∃ c : ℕ, Nonempty (H2Q3K1a2Help (·.a1) (H2Q3K1a2CatSpec c)) := by
  sorry

/-- (B-2, L) -/
theorem h2Q3K1a2_bSrc (Q : H2MDictReq) (ps : PlanStage) : ∃ c : ℕ,
    Nonempty (H2Q3K1a2Help (·.a2) (H2Q3K1a2SrcSpec Q ps c)) := by
  sorry

/-- (B-3, S) -/
theorem h2Q3K1a2_bFwht : ∃ c : ℕ, Nonempty (H2Q3K1a2Help (·.a3) (H2Q3K1a2FwhtSpec c)) := by
  sorry

/-- (B-4, M) -/
theorem h2Q3K1a2_bGate (Q : H2MDictReq) (ps : PlanStage) : ∃ c : ℕ,
    Nonempty (H2Q3K1a2Help (·.a4) (H2Q3K1a2GateSpec Q ps c)) := by
  sorry

/-- (B-top, L) -/
theorem h2Q3K1a2_bTop (Q : H2MDictReq) (ps : PlanStage) (c1 c2 c3 c4 : ℕ) : ∃ c : ℕ,
    Nonempty (H2Q3KSub H2Q3K1a2Addr 1 (fun A _ => A.top)
      (fun A P => H2Q3K1a2CatSpec c1 A P ∧ H2Q3K1a2SrcSpec Q ps c2 A P ∧
        H2Q3K1a2FwhtSpec c3 A P ∧ H2Q3K1a2GateSpec Q ps c4 A P)
      (H2Q3K1a2BandGive Q ps c)) := by
  sorry

/-! ## Loc -/

/-- (L-1, M) -/
theorem h2Q3K1a2_lTab : ∃ c : ℕ, Nonempty (H2Q3K1a2Help (·.a1) (H2Q3K1a2LTabSpec c)) := by
  sorry

/-- (L-2, S) -/
theorem h2Q3K1a2_lPass : ∃ c : ℕ, Nonempty (H2Q3K1a2Help (·.a2) (H2Q3K1a2LPassSpec c)) := by
  sorry

/-- (L-3, M) -/
theorem h2Q3K1a2_lGood : ∃ c : ℕ, Nonempty (H2Q3K1a2Help (·.a3) (H2Q3K1a2LGoodSpec c)) := by
  sorry

/-- (L-top, M) -/
theorem h2Q3K1a2_lTop (Q : H2MDictReq) (ps : PlanStage) (c1 c2 c3 : ℕ) : ∃ c : ℕ,
    Nonempty (H2Q3KSub H2Q3K1a2Addr 1 (fun A _ => A.top)
      (fun A P => H2Q3K1a2LTabSpec c1 A P ∧ H2Q3K1a2LPassSpec c2 A P ∧
        H2Q3K1a2LGoodSpec c3 A P ∧ True)
      (H2Q3K1a2LocGive Q ps c)) := by
  sorry

/-! ## Compositions (proved) -/

/-- (K1a-c, proved from the parts) -/
theorem h2Q3K1a_fill_of_parts : type_of% @h2Q3K1a_fill := by
  intro Q ps
  obtain ⟨c1, ⟨s1⟩⟩ := h2Q3K1a2_fScan
  obtain ⟨c2, ⟨s2⟩⟩ := h2Q3K1a2_fAddr
  obtain ⟨c3, ⟨s3⟩⟩ := h2Q3K1a2_fCrop
  obtain ⟨c4, ⟨s4⟩⟩ := h2Q3K1a2_fPrep Q ps
  obtain ⟨c, ⟨sT⟩⟩ := h2Q3K1a2_fTop Q ps c1 c2 c3 c4
  exact ⟨c, ⟨h2q3k1a2Sub (·.fill) (h2q3k1a2Comp s1 s2 s3 s4 sT)
    fun A _ ⟨_, hB, g⟩ => g A hB.symm⟩⟩

/-- (K1a-b, proved from the parts) -/
theorem h2Q3K1a_band_of_parts : type_of% @h2Q3K1a_band := by
  intro Q ps
  obtain ⟨c1, ⟨s1⟩⟩ := h2Q3K1a2_bCat
  obtain ⟨c2, ⟨s2⟩⟩ := h2Q3K1a2_bSrc Q ps
  obtain ⟨c3, ⟨s3⟩⟩ := h2Q3K1a2_bFwht
  obtain ⟨c4, ⟨s4⟩⟩ := h2Q3K1a2_bGate Q ps
  obtain ⟨c, ⟨sT⟩⟩ := h2Q3K1a2_bTop Q ps c1 c2 c3 c4
  exact ⟨c, ⟨h2q3k1a2Sub (·.band) (h2q3k1a2Comp s1 s2 s3 s4 sT)
    fun A _ ⟨_, hB, g⟩ => g A hB.symm⟩⟩

/-- (K1a-a, proved from the parts) -/
theorem h2Q3K1a_loc_of_parts : type_of% @h2Q3K1a_loc := by
  intro Q ps
  obtain ⟨c1, ⟨s1⟩⟩ := h2Q3K1a2_lTab
  obtain ⟨c2, ⟨s2⟩⟩ := h2Q3K1a2_lPass
  obtain ⟨c3, ⟨s3⟩⟩ := h2Q3K1a2_lGood
  obtain ⟨c, ⟨sT⟩⟩ := h2Q3K1a2_lTop Q ps c1 c2 c3
  exact ⟨c, ⟨h2q3k1a2Sub (·.loc) (h2q3k1a2Comp s1 s2 s3 (h2q3k1a2Nil (·.a4)) sT)
    fun A _ ⟨_, hB, g⟩ => g A hB.symm⟩⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Envelope` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # L2: the low envelope is paid by the sparse-read slot

The read slot (term 5) has the exponent `3-b+(b+phase)·reads`, and
`ψ < 0.40305471 ≤ reads` (`savedFullFoldLowEntropy_upper`). The envelope is
`n^{3-b}·#channels·polylog ≤ n^{3-b+(b+phase+ε)ψ+δ}`. -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

theorem four_pow_clog_le (m : ℕ) (hm : 1 ≤ m) : 4^(Nat.clog 4 m) ≤ 4*m := by
  rcases Nat.lt_or_ge 1 m with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 4) h
    have h2 : 1 ≤ Nat.clog 4 m := Nat.clog_pos (by norm_num) h
    have : 4^(Nat.clog 4 m) = 4*4^(Nat.clog 4 m).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos h2).symm
    omega
  · have : m = 1 := by omega
    subst this
    simp

theorem lowEntropy_le_readBudget :
    binomialEntropy 1 (8024864471460624/10^17) ≤ savedHighSparseReadBudget := by
  have h := savedFullFoldLowEntropy_upper
  have h2 : (40305471/10^8 : ℝ) ≤ savedHighSparseReadBudget := by
    norm_num [savedHighSparseReadBudget, PriceTreeReplay.replayBudgets, savedBudgetDecrease]
  have h3 : ((8024864471460624/10^17 : ℚ) : ℝ) = (8024864471460624/10^17 : ℝ) := by norm_num
  rw [h3] at h
  linarith

theorem lowEntropy_nonneg : 0 ≤ binomialEntropy 1 (8024864471460624/10^17) := by
  unfold binomialEntropy
  simp only [div_one, one_mul]
  apply div_nonneg _ (Real.log_nonneg (by norm_num))
  have he := Real.binEntropy_nonneg (p := (8024864471460624/10^17 : ℝ)) (by norm_num) (by norm_num)
  simpa only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
    neg_mul, sub_eq_add_neg] using he

theorem lowEntropy_le_one : binomialEntropy 1 (8024864471460624/10^17) ≤ 1 := by
  unfold binomialEntropy
  simp only [div_one, one_mul]
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
  simpa only [one_mul, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
    neg_mul, sub_eq_add_neg] using (Real.binEntropy_le_log_two (p := (8024864471460624/10^17 : ℝ)))

/-- Channel count by the binary entropy rate. -/
theorem lowChannelCount_le (M : ℕ) :
    (lowChannelCount M : ℝ) ≤ (selectorLowFullFoldCutoff M : ℝ)*
      ((2 : ℝ)^(2*M))^(binomialEntropy 1 (8024864471460624/10^17)) := by
  have hcard := lowRunChannels_card M (selectorLowFullFoldCutoff M)
  unfold lowChannelCount
  rw [← hcard]
  apply selectorLowChannels_le_entropyRate M _ _ (by unfold selectorLowFullFoldCutoff; omega)
  · unfold selectorLowFullFoldCutoff
    have : 2*M*8024864471460624/10^17 ≤ M := Nat.div_le_of_le_mul (by omega)
    omega
  · norm_num
  · have hw : selectorLowFullFoldCutoff M-1 = 2*M*8024864471460624/10^17 := by
      unfold selectorLowFullFoldCutoff; omega
    rw [hw]
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; norm_num
    · have h1 : ((2*M*8024864471460624/10^17 : ℕ) : ℝ) ≤ ((2*M*8024864471460624 : ℕ) : ℝ)/((10^17 : ℕ) : ℝ) :=
        Nat.cast_div_le
      have h2 : (0 : ℝ) < ((2*M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2*M)
      rw [div_le_iff₀ h2]
      refine h1.trans (le_of_eq ?_)
      push_cast
      ring

/-- `Nat.log 2 n+1` against a small power. -/
theorem natLog_succ_le_rpow {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ((Nat.log 2 n : ℕ) : ℝ)+1 ≤ (2/ε+1)*(n : ℝ)^ε := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : ((Nat.log 2 n : ℕ) : ℝ) ≤ 2*Real.log n := by
    have h1 : ((Nat.log 2 n : ℕ) : ℝ)*Real.log 2 ≤ Real.log n := by
      rw [← Real.log_pow]
      apply Real.log_le_log (by positivity)
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h2 : (1 : ℝ)/2 ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have h3 : (0 : ℝ) ≤ Nat.log 2 n := by positivity
    nlinarith
  have hl := Real.log_le_rpow_div hn0.le hε
  have hone : (1 : ℝ) ≤ (n : ℝ)^ε := Real.one_le_rpow hnR hε.le
  have : 2*Real.log n ≤ (2/ε)*(n : ℝ)^ε := by
    calc 2*Real.log n ≤ 2*((n : ℝ)^ε/ε) := by linarith
      _ = _ := by ring
  nlinarith

set_option maxHeartbeats 1000000 in
theorem frontierL2_envelopeCharge_done : type_of% @frontierL2_envelopeCharge := by
  intro C threshold inflation degree hT hI
  let ψ := binomialEntropy 1 (8024864471460624/10^17 : ℝ)
  let b := fullFoldWitnessBlockExponent
  let ε : ℝ := 1/10^14
  let ε₁ : ℝ := (1/10^13)/((C : ℝ)+1)
  let A : ℝ := 2*(2/ε₁+1)
  let K : ℝ := (C : ℝ)*3*A^(C+1)*(8 : ℝ)^ψ
  have hψ0 : 0 ≤ ψ := lowEntropy_nonneg
  have hψ1 : ψ ≤ 1 := lowEntropy_le_one
  have hε₁ : 0 < ε₁ := by positivity
  have hA : 0 ≤ A := by positivity
  have hK : 0 ≤ K := by positivity
  have hHost := walshHostTrialModulus_bounds threshold inflation degree hT hI (ε := ε)
    (by norm_num [ε]) (by norm_num [ε])
  refine ⟨K,hK,?_⟩
  filter_upwards [hHost,eventually_ge_atTop 1] with n hHost hn
  intro U hU hD s floor factors hLen hPool hRun phase
  obtain ⟨hlo,hhi,hpn⟩ := hHost U hU hD factors hLen hPool
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hphase : 0 ≤ phase := by
    change 0 ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
    unfold fullFoldWitnessBlockExponent; positivity
  have hb : 0 ≤ b := by unfold b fullFoldWitnessBlockExponent; positivity
  obtain ⟨_,hsHi,hs1,hsn⟩ := fullFoldWitnessBlock_bounds hn
  have hp1 : 1 ≤ factors.prod := by
    have h1 : (1 : ℝ) ≤ (n : ℝ)^phase := Real.one_le_rpow hnR hphase
    exact_mod_cast h1.trans hlo
  let ℓ := Nat.log 2 n
  let M := Nat.clog 4 (s*factors.prod)
  have hsp : 1 ≤ s*factors.prod := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hM4 : 4^M ≤ 4*(s*factors.prod) := four_pow_clog_le _ hsp
  have hMl : M ≤ ℓ+1 := by
    have h1 : n < 2^(ℓ+1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h2 : n*n < 4^(ℓ+1) := by
      calc n*n < 2^(ℓ+1)*2^(ℓ+1) := Nat.mul_lt_mul'' h1 h1
        _ = 4^(ℓ+1) := by rw [← mul_pow]; norm_num
    have h3 : 4^M < 4^(ℓ+2) := by
      calc 4^M ≤ 4*(s*factors.prod) := hM4
        _ ≤ 4*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hsn hpn)
        _ < 4*4^(ℓ+1) := by omega
        _ = 4^(ℓ+2) := by ring
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp h3
    omega
  -- the three factors
  have hR : ((((n+s-1)/s*(n*n)+1 : ℕ)) : ℝ) ≤ 3*(n : ℝ)^(3-b) := by
    have h := selectorWitnessBlockMajorRequests_le hn
    have he : (n+s-1)/s*(n*n) = walshNativeBlockCount n (fullFoldWitnessBlock n)*n*n := by
      unfold walshNativeBlockCount; ring
    have h1 : (1 : ℝ) ≤ (n : ℝ)^(3-b) := Real.one_le_rpow hnR (by unfold b fullFoldWitnessBlockExponent; norm_num)
    rw [Nat.cast_add,he,Nat.cast_one]
    linarith
  have hL : (((ℓ+M+1 : ℕ)) : ℝ) ≤ A*(n : ℝ)^ε₁ := by
    have h := natLog_succ_le_rpow hn hε₁
    have h2 : (((ℓ+M+1 : ℕ)) : ℝ) ≤ 2*(((ℓ : ℕ) : ℝ)+1) := by
      have : ℓ+M+1 ≤ 2*(ℓ+1) := by omega
      exact_mod_cast this
    calc _ ≤ 2*(((ℓ : ℕ) : ℝ)+1) := h2
      _ ≤ 2*((2/ε₁+1)*(n : ℝ)^ε₁) := by gcongr
      _ = _ := by ring
  have hVol : ((2 : ℝ)^(2*M))^ψ ≤ (8 : ℝ)^ψ*(n : ℝ)^((b+phase+ε)*ψ) := by
    have h1 : (2 : ℝ)^(2*M) ≤ 8*(n : ℝ)^(b+phase+ε) := by
      have e1 : (2 : ℝ)^(2*M) = ((4^M : ℕ) : ℝ) := by push_cast; rw [pow_mul]; norm_num
      have h4 : ((4^M : ℕ) : ℝ) ≤ 4*((s : ℝ)*(factors.prod : ℝ)) := by exact_mod_cast hM4
      rw [e1]
      calc _ ≤ 4*((s : ℝ)*(factors.prod : ℝ)) := h4
        _ ≤ 4*((2*(n : ℝ)^b)*(n : ℝ)^(phase+ε)) := by gcongr
        _ = 8*(n : ℝ)^(b+phase+ε) := by
          rw [Real.rpow_add hn0 phase,Real.rpow_add hn0 (b+phase),Real.rpow_add hn0 b]; ring
    calc ((2 : ℝ)^(2*M))^ψ ≤ (8*(n : ℝ)^(b+phase+ε))^ψ := Real.rpow_le_rpow (by positivity) h1 hψ0
      _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_mul hn0.le]
  have hChan : (lowChannelCount M : ℝ) ≤ (((ℓ+M+1 : ℕ)) : ℝ)*((8 : ℝ)^ψ*(n : ℝ)^((b+phase+ε)*ψ)) := by
    have h := lowChannelCount_le M
    have hw : (selectorLowFullFoldCutoff M : ℝ) ≤ (((ℓ+M+1 : ℕ)) : ℝ) := by
      have : selectorLowFullFoldCutoff M ≤ M+1 := by
        unfold selectorLowFullFoldCutoff
        have : 2*M*8024864471460624/10^17 ≤ M := Nat.div_le_of_le_mul (by omega)
        omega
      exact_mod_cast (show selectorLowFullFoldCutoff M ≤ ℓ+M+1 by omega)
    calc _ ≤ _ := h
      _ ≤ _ := by gcongr
  -- assemble
  let X := 3-b+(b+phase+ε)*ψ+ε₁*((C : ℝ)+1)
  have hEnv : (lowEnvelope C [n,U,s,factors.prod] : ℝ) ≤ K*(n : ℝ)^X := by
    have e : lowEnvelope C [n,U,s,factors.prod] =
        C*(((n+s-1)/s*(n*n)+1)*((ℓ+M+1)^C*lowChannelCount M)) := rfl
    rw [e,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
    have hLpow : ((((ℓ+M+1 : ℕ)) : ℝ))^C ≤ (A*(n : ℝ)^ε₁)^C := pow_le_pow_left₀ (by positivity) hL C
    calc (C : ℝ)*((((n+s-1)/s*(n*n)+1 : ℕ) : ℝ)*((((ℓ+M+1 : ℕ)) : ℝ)^C*(lowChannelCount M : ℝ))) ≤
        (C : ℝ)*((3*(n : ℝ)^(3-b))*((A*(n : ℝ)^ε₁)^C*((A*(n : ℝ)^ε₁)*((8 : ℝ)^ψ*(n : ℝ)^((b+phase+ε)*ψ))))) := by
          gcongr
          exact hChan.trans (by gcongr)
      _ = K*(n : ℝ)^X := by
          have e2 : (n : ℝ)^X = (n : ℝ)^(3-b)*(((n : ℝ)^ε₁)^(C+1)*(n : ℝ)^((b+phase+ε)*ψ)) := by
            rw [← Real.rpow_mul_natCast hn0.le,← Real.rpow_add hn0,← Real.rpow_add hn0]
            congr 1
            simp only [X]; push_cast; ring
          rw [e2]
          simp only [K]
          ring_nf
  have hExp : X ≤ savedHighSparsePerTrialReadExponent phase+1/(2*10^12) := by
    have h := savedHighSparseIncidenceExponent_le_read phase ψ (1/10^13) hphase
      lowEntropy_le_readBudget le_rfl
    have hε₁C : ε₁*((C : ℝ)+1) = 1/10^13 := by
      simp only [ε₁]; field_simp
    have hεψ : ε*ψ ≤ ε := by nlinarith [show (0 : ℝ) ≤ ε by norm_num [ε]]
    simp only [savedHighSparseIncidenceExponent] at h
    simp only [X,hε₁C]
    have : (b+phase+ε)*ψ = (fullFoldWitnessBlockExponent+phase)*ψ+ε*ψ := by simp only [b]; ring
    rw [this]
    norm_num [ε] at hεψ ⊢
    simp only [b] at *
    linarith
  have hStart : 0 ≤ K*(n : ℝ)^(savedHighProductPerTrialStartupExponent phase+1/(2*10^12)) := by
    positivity
  calc (lowEnvelope C [n,U,s,factors.prod] : ℝ) ≤ K*(n : ℝ)^X := hEnv
    _ ≤ K*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase+1/(2*10^12)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hExp) hK
    _ ≤ _ := by linarith

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2_envelopeCharge_done

end

/-! ### merged from `FrontierL2_Readout` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # L2: the fixed low readout fits the low envelope -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2

noncomputable section

theorem lowRunSite_card (M : ℕ) : Fintype.card (LowRunSite M) = 2*M := by
  simp [two_mul]

theorem selectorLowFullFoldCutoff_le (M : ℕ) : selectorLowFullFoldCutoff M ≤ M+1 := by
  unfold selectorLowFullFoldCutoff
  have : 2*M*8024864471460624/10^17 ≤ M := Nat.div_le_of_le_mul (by omega)
  omega

theorem lowChannelCount_pos (M : ℕ) : 1 ≤ lowChannelCount M := by
  unfold lowChannelCount selectorLowFullFoldCutoff
  rw [Finset.sum_range_succ']
  simp

theorem outer_le (M : ℕ) : ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ ≤ 11*M+1 := by
  apply Nat.ceil_le.mpr
  push_cast
  have : (0 : ℝ) ≤ M := by positivity
  linarith

/-- The polynomial core: the readout clock in its atoms. -/
theorem lowReadoutTime_poly (M E sL sR u v L : ℕ) (hE : E ≤ 27*u*L)
    (hcp : selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (sL*sR)
      (selectorLowFullFoldCutoff M) ≤ v*L^2)
    (hw : selectorLowFullFoldCutoff M ≤ L) (hS : Fintype.card (LowRunSite M) ≤ 2*L)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hL : 1 ≤ L) :
    lowReadoutTime M E sL sR+200 ≤ 1000000*(u*(v*L^6)) := by
  have hT : sL*sR ≤ selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (sL*sR)
      (selectorLowFullFoldCutoff M) := by
    unfold selectorLowChannelCardPrefix
    have : 1 ≤ ∑ k ∈ Finset.range (selectorLowFullFoldCutoff M),
        (Fintype.card (LowRunSite M)).choose k := by
      unfold selectorLowFullFoldCutoff
      rw [Finset.sum_range_succ']
      simp
    exact Nat.le_mul_of_pos_left _ this
  have hrec : selectorLowEndpointRecordTime = 70 := by decide
  have hover : oracleLightLowWorkspaceReadoutOverhead = 150 := by decide
  unfold lowReadoutTime
  simp only [hrec,hover,selectorLowRaggedRestoreZeroTime,fillTime,selectorLowRaggedRestoreTime,
    selectorLowChannelCardinalityTime,selectorLowResidualWeightsTime,selectorLowMatchedScalarBatchTime,
    selectorLowMatchedScalarCopyTime,selectorLowAntiDiagonalDotTime]
  generalize selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (sL*sR)
    (selectorLowFullFoldCutoff M) = cp at hcp hT ⊢
  generalize selectorLowFullFoldCutoff M = w at hw ⊢
  generalize Fintype.card (LowRunSite M) = S at hS ⊢
  calc _ ≤ 37+((13*(2*L*((27*u*L)*(v*L^2)))+6+((40*L+250)*((27*u*L)*(v*L^2))+85)+20)+
          ((L*(30*(2*L+1)^2+13*(v*L^2)+130)+25)+(L*(30*(2*L+1)^2+65)+25)+
            ((27*u*L)*(70+100)+20+((27*u*L)*((v*L^2)*(L*(48*L+25+75)+25+80)+25+160)+20)+90)+31)+
          22+150)+200 := by gcongr
    _ ≤ _ := by
      obtain ⟨u,rfl⟩ : ∃ u', u = u'+1 := ⟨u-1,by omega⟩
      obtain ⟨v,rfl⟩ : ∃ v', v = v'+1 := ⟨v-1,by omega⟩
      obtain ⟨L,rfl⟩ : ∃ L', L = L'+1 := ⟨L-1,by omega⟩
      ring_nf
      linarith [Nat.zero_le (L^0), Nat.zero_le (L^0*v), Nat.zero_le (L^0*u), Nat.zero_le (L^0*u*v), Nat.zero_le (L^1), Nat.zero_le (L^1*v), Nat.zero_le (L^1*u), Nat.zero_le (L^1*u*v), Nat.zero_le (L^2), Nat.zero_le (L^2*v), Nat.zero_le (L^2*u), Nat.zero_le (L^2*u*v), Nat.zero_le (L^3), Nat.zero_le (L^3*v), Nat.zero_le (L^3*u), Nat.zero_le (L^3*u*v), Nat.zero_le (L^4), Nat.zero_le (L^4*v), Nat.zero_le (L^4*u), Nat.zero_le (L^4*u*v), Nat.zero_le (L^5), Nat.zero_le (L^5*v), Nat.zero_le (L^5*u), Nat.zero_le (L^5*u*v), Nat.zero_le (L^6), Nat.zero_le (L^6*v), Nat.zero_le (L^6*u), Nat.zero_le (L^6*u*v)]

theorem frontierL2_readout_le_done : type_of% @frontierL2_readout_le := by
  intro pairC
  refine ⟨1000000*(pairC+1)+6,?_⟩
  intro x _ hp plan hGood
  let M := mid x hp
  let L := Nat.log 2 x.n+M+1
  let u := x.len+1
  let chan := lowChannelCount M
  let v := chan*(pairC+1)
  have hL : 1 ≤ L := by omega
  have hchan : 1 ≤ chan := lowChannelCount_pos M
  have hv : 1 ≤ v := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hT : plan.shiftsL.length*plan.shiftsR.length ≤ pairC*L^2 :=
    hGood.2.2.1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have hcp : selectorLowChannelCardPrefix (Fintype.card (LowRunSite M))
      (plan.shiftsL.length*plan.shiftsR.length) (selectorLowFullFoldCutoff M) ≤ v*L^2 := by
    unfold selectorLowChannelCardPrefix
    rw [lowRunSite_card]
    change chan*_ ≤ _
    calc chan*(plan.shiftsL.length*plan.shiftsR.length) ≤ chan*(pairC*L^2) :=
          Nat.mul_le_mul_left _ hT
      _ ≤ v*L^2 := by
          simp only [v]
          nlinarith [Nat.zero_le (chan*L^2)]
  have hw : selectorLowFullFoldCutoff M ≤ L := (selectorLowFullFoldCutoff_le M).trans (by omega)
  have hS : Fintype.card (LowRunSite M) ≤ 2*L := by rw [lowRunSite_card]; omega
  have hE : slabWidth x hp ≤ 27*u*L := by
    have ho := outer_le M
    have hruns : runs x hp ≤ 27*L := by
      change 2*(M+(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M))+1 ≤ 27*L
      omega
    change x.len*runs x hp ≤ 27*u*L
    calc x.len*runs x hp ≤ u*(27*L) := Nat.mul_le_mul (by omega) hruns
      _ = 27*u*L := by ring
  have hpoly := lowReadoutTime_poly M (slabWidth x hp) plan.shiftsL.length plan.shiftsR.length
    u v L hE hcp hw hS (by omega) hv hL
  refine hpoly.trans ?_
  change 1000000*(u*(v*L^6)) ≤ (1000000*(pairC+1)+6)*(u*(L^(1000000*(pairC+1)+6)*chan))
  have hpow : L^6 ≤ L^(1000000*(pairC+1)+6) := Nat.pow_le_pow_right hL (by omega)
  calc 1000000*(u*(v*L^6)) = (1000000*(pairC+1))*(u*(L^6*chan)) := by simp only [v]; ring
    _ ≤ (1000000*(pairC+1)+6)*(u*(L^(1000000*(pairC+1)+6)*chan)) := by gcongr; omega

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2_readout_le_done

end

/-! ### merged from `FrontierL2_Main` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # L2 assembled: only the bank program `frontierL2_bankProgram` remains open -/

namespace APSPResearch
namespace Frontier

/-- `frontier_lowBank` from the bank program alone (no `sorry`). -/
theorem frontier_lowBank_of_bankProgram (hBank : type_of% @frontierL2_bankProgram) :
    type_of% @APSPResearch.Frontier.frontier_lowBank :=
  frontier_lowBank_of_parts frontierL2_baseWork_done frontierL2_envelopeCharge_done
    frontierL2_readout_le_done hBank

theorem frontier_lowBank_done' : type_of% @APSPResearch.Frontier.frontier_lowBank :=
  frontier_lowBank_of_bankProgram frontierL2_bankProgram

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontier_lowBank_of_bankProgram

end

/-! ### merged from `FrontierL2_Bank` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2-bank sub-skeleton (route C, as in H2): the ragged coefficient bank

Target: `frontierL2_bankProgram_done : type_of% @frontierL2_bankProgram`.

The bank procedure `l2bBody` makes three calls and then returns:

1. **prep** (`L2BPrep`, XL, native Light). It reads the stored plan and the source and writes,
   in scratch `≥ stop`:
   * the seven-word low header at `hdr`, the `lengths` array and a zeroed ragged region
     `[ragged,ragged+packed)`;
   * a two-word record `rec = [hdr,ragged]` above the ragged region;
   * at `rec+2`, the H2 virtual raw heap (`H2TileReady`). Its prepared tile jobs have
     staging contributions `target c`, and `target c` is the ragged cell `c`. The low tile
     identity is `selectorLowGroupedCroppedTile_coeff`: a padded tile product is a channel
     coefficient of the regionally cropped operand.
   It returns `rec`.
2. **run** (H2's C1 + C2): the Light raw interpreter runs the fixed 1083-instruction
   `selectorTileScheduledDispatch` (`h2Raw`) on that heap.
3. **back** (H2's C3): `h2ReadbackBody` adds the staging array into the zeroed ragged region.
4. It returns `hdr`.

Named parts:
* `frontierL2B_prep : Nonempty (L2BPrep ps)`: the native preparation, with its `charge`. XL.
  The owner should split it into:
  - B1: header, lengths and zeroed ragged region; the `LowBankReady` transfer clause
    (`l2b_ready_transfer` below states it as a lemma);
  - B2: the cropped channel roots, i.e. the `B` matrices: the source-gated operands
    `walshRegionalSourceGatedOperands` contracted on the inner sites (`lowRunChannelRoot`);
  - B3: the degree selectors, i.e. the `A` matrices `selectorLowGroupedDegreeSelector`, and
    the `SelectorCurveShape` (11/10,1,11) tile jobs;
  - B4: the charge, from `tiledSelectorScalarWork_log_le` and the regional caps
    (`lowRunRegionCroppedChannel_subwindow`, `lowRunSubwindowRegionalRare_card_le`).
* `frontierL2B_spec`: the glue (`l2bBody` meets `LowBankProgram.spec`), using H2's
  `frontierH2_C1_untilInitialized`, `frontierH2_C2_dispatchTrace`, `frontierH2_C2_jumps`,
  `frontierH2_C3_readback` and `frontierH2_C4_literals`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## The preparation contract -/

/-- (L2B) State after the preparation, which returned `rec`:
* `rec = [hdr,ragged]`, with the low header at `hdr ≥ stop` and the zeroed ragged region
  `[ragged,ragged+packed)` with `stop ≤ ragged` and `ragged+packed ≤ rec`;
* transfer: every memory that agrees below `rec` outside the ragged region and holds
  `target` in the ragged region is `LowBankReady` (for every larger initialized set);
* the H2 virtual raw heap at `rec+2`, whose staging contributions are `target`. -/
def L2BReady (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ)
    (stop rec wMax steps widthMax : ℕ) : Prop :=
  ∃ (hdr ragged lengths packed : ℕ) (target : ℕ → ℤ),
    stop ≤ hdr ∧ stop ≤ ragged ∧ ragged+packed ≤ rec ∧ packed ≤ widthMax ∧
    Seg mem rec [(hdr : ℤ),(ragged : ℤ)] ∧ oracleLightDenseSpan live rec 2 ∧
    (∀ c < packed, mem (ragged+c) = 0) ∧ oracleLightDenseSpan live ragged packed ∧
    (∀ (mem' : ℕ → ℤ) (live' : Set ℤ), live ⊆ live' →
      (∀ z < rec, (z < ragged ∨ ragged+packed ≤ z) → mem' z = mem z) →
      (∀ c < packed, mem' (ragged+c) = target c) →
      LowBankReady x hp hn source plan lim mem' live' hdr ragged lengths) ∧
    H2TileReady lim mem live (rec+2) (rec+2) wMax steps packed target

/-- (B) The native preparation. `charge` (B4) pays prep, the interpreter run (with its
`O(w)` per-step overhead) and the readback. -/
structure L2BPrep (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  time : List ℕ → ℕ
  wMax : List ℕ → ℕ
  steps : List ℕ → ℕ
  widthMax : List ℕ → ℕ
  need : List ℕ → Need
  need_poly : PolyNeedN need
  charge : HighProductCharge (fun pars =>
    time pars+h2RunTime (wMax pars) (steps pars)+h2BackTime (widthMax pars)+200)
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source mem : ℕ → ℤ) (live : Set ℤ) (fr : ℕ) (plan : Plan x hp) (stop : ℕ),
    StageInput ps x hp lim source mem live fr plan stop →
    (need (foldedScratchOracleTask.pars x)).Ok lim stop d →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (rec : ℕ),
        t ≤ time (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body
          ⟨frame (slabArgVals x hp fr ++ [(stop : ℤ)]),mem⟩ out t live live' ∧
        out.loc 0 = (rec : ℤ) ∧ (∀ z < stop, out.mem z = mem z) ∧
        L2BReady x hp hn source plan lim out.mem live' stop rec
          (wMax (foldedScratchOracleTask.pars x)) (steps (foldedScratchOracleTask.pars x))
          (widthMax (foldedScratchOracleTask.pars x))

/-- (B, with B4 as its `charge`) The native preparation exists. -/
theorem frontierL2B_prep (ps : PlanStage) : Nonempty (L2BPrep ps) := by
  sorry

/-! ## The bank procedure -/

def l2bBody (pPrep pRun pBack : ℕ) : Stmt :=
  .call pPrep (slabArgs ++ [v 13]) 14 ;;
  .call pRun [k 0,M (v 14 +' k 2),M (v 14 +' k 3),M (v 14 +' k 4),M (v 14 +' k 5),k 1083] 15 ;;
  .call pBack [M (v 14 +' k 1),M (v 14 +' k 6),M (v 14 +' k 7)] 15 ;;
  .set 0 (M (v 14))

/-- Library layout at `base`: bank body, interpreter loop, raw dispatch, the ten word
procedures (`h2Procs base`), the readback loop, then prep at `base+14`. -/
def l2bLib {ps : PlanStage} (prep : L2BPrep ps) (base : ℕ) : Program :=
  [l2bBody (base+14+prep.entry) (base+1) (base+13),
   oracleLightWordUntilBody (base+2),
   oracleLightWordDispatchBody (h2Procs base) h2Raw,
   oracleLightWordOneBody,
   oracleLightWordArithmeticBody (base+10) .add,
   oracleLightWordArithmeticBody (base+10) .sub,
   oracleLightWordArithmeticBody (base+10) .mul,
   oracleLightWordLoadBody,
   oracleLightWordStoreBody,
   oracleLightWordBranchBody,
   oracleLightWordWrapBody (base+11),
   Light.emodBody,
   oracleLightWordZeroBody,
   h2ReadbackBody] ++ prep.lib (base+14)

def l2bTime {ps : PlanStage} (prep : L2BPrep ps) (pars : List ℕ) : ℕ :=
  prep.time pars+h2RunTime (prep.wMax pars) (prep.steps pars)+h2BackTime (prep.widthMax pars)+100

def l2bNeed {ps : PlanStage} (prep : L2BPrep ps) (pars : List ℕ) : Need :=
  { word := (prep.need pars).word, cells := (prep.need pars).cells,
    depth := (prep.need pars).depth+6 }

theorem l2bLib_get {ps : PlanStage} {prep : L2BPrep ps} {P : Program} {base : ℕ}
    (h : Installed P base (l2bLib prep base)) (i : ℕ) (hi : i < 14) :
    P[base+i]? = (l2bLib prep base)[i]? :=
  h i (by simp [l2bLib]; omega)

theorem l2bLib_prep {ps : PlanStage} {prep : L2BPrep ps} {P : Program} {base : ℕ}
    (h : Installed P base (l2bLib prep base)) : Installed P (base+14) (prep.lib (base+14)) := by
  intro i hi
  have := h (14+i) (by simp [l2bLib]; omega)
  rw [← Nat.add_assoc] at this
  rw [this,l2bLib,List.getElem?_append_right (by simp)]
  simp

theorem l2b_linked {ps : PlanStage} {prep : L2BPrep ps} {P : Program} {base : ℕ}
    (h : Installed P base (l2bLib prep base)) : (h2Procs base).Linked P := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [h2Procs,l2bLib] using l2bLib_get h 3 (by omega)
  · intro op
    cases op
    · simpa [h2Procs,l2bLib] using l2bLib_get h 4 (by omega)
    · simpa [h2Procs,l2bLib] using l2bLib_get h 5 (by omega)
    · simpa [h2Procs,l2bLib] using l2bLib_get h 6 (by omega)
  · simpa [h2Procs,l2bLib] using l2bLib_get h 7 (by omega)
  · simpa [h2Procs,l2bLib] using l2bLib_get h 8 (by omega)
  · simpa [h2Procs,l2bLib] using l2bLib_get h 9 (by omega)
  · simpa [h2Procs,l2bLib] using l2bLib_get h 10 (by omega)
  · simpa [h2Procs,l2bLib] using l2bLib_get h 11 (by omega)
  · simpa [h2Procs,l2bLib] using l2bLib_get h 12 (by omega)

theorem l2bNeed_poly {ps : PlanStage} (prep : L2BPrep ps) : PolyNeedN (l2bNeed prep) := by
  obtain ⟨s,k,h⟩ := prep.need_poly
  refine ⟨s+3,k,fun pars => ?_⟩
  obtain ⟨hw,hc,hd⟩ := h pars
  have hm := polyBound_mono (s := s) (s' := s+3) (k := k) (k' := k) (by omega) le_rfl pars
  have h1 : 1 ≤ polyBound s k pars := by
    unfold polyBound
    exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (List.prod_pos (by simp)))
  have h8 : polyBound (s+3) k pars = 8*polyBound s k pars := by
    unfold polyBound; rw [pow_add]; ring
  refine ⟨hw.trans hm,hc.trans hm,?_⟩
  change (prep.need pars).depth+6 ≤ _
  omega

theorem l2b_charge {ps : PlanStage} (prep : L2BPrep ps) : HighProductCharge (l2bTime prep) :=
  prep.charge.mono (fun pars => by unfold l2bTime; omega)

/-! ## Glue -/

/-- (glue) The bank procedure meets `LowBankProgram.spec`. -/
theorem frontierL2B_spec {ps : PlanStage} (prep : L2BPrep ps) :
    ∀ (base : ℕ) (P : Program), Installed P base (l2bLib prep base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source mem : ℕ → ℤ) (live : Set ℤ) (fr : ℕ) (plan : Plan x hp) (stop : ℕ),
    StageInput ps x hp lim source mem live fr plan stop →
    (l2bNeed prep (foldedScratchOracleTask.pars x)).Ok lim stop d →
    ∃ body, P[base+0]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (hdr ragged lengths : ℕ),
        t ≤ l2bTime prep (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body
          ⟨frame (slabArgVals x hp fr ++ [(stop : ℤ)]),mem⟩ out t live live' ∧
        out.loc 0 = (hdr : ℤ) ∧ stop ≤ hdr ∧
        LowBankReady x hp hn source plan lim out.mem live' hdr ragged lengths ∧
        ∀ z < stop, out.mem z = mem z := by
  intro base P hInst lim d x _ hp hn source mem live fr plan stop hIn hNeed
  set pars := foldedScratchOracleTask.pars x with hpars
  have hNeedPrep : (prep.need pars).Ok lim stop (d+1) :=
    hNeed.mono le_rfl le_rfl (by change d+1+_ ≤ d+((prep.need pars).depth+6); omega)
  have hDepth : d+6 ≤ lim.depth := by
    have := hNeed.depth
    change d+((prep.need pars).depth+6) ≤ lim.depth at this
    omega
  have hSpaceWord : (lim.space : ℤ) ≤ lim.word := hNeed.space
  obtain ⟨body₁,hBody₁,out₁,t₁,live₁,rec,ht₁,hExec₁,hRet₁,hFrame₁,hReady⟩ :=
    prep.spec (base+14) P (l2bLib_prep hInst) lim (d+1) x hp hn source mem live fr plan stop
      hIn hNeedPrep
  obtain ⟨hdrL,ragged,lengths,packed,target,hStopHdr,hStopRag,hRagRec,hPackMax,hRecSeg,hRecLive,
    hRagZero,hRagLive,hTransfer,hTile⟩ := hReady
  obtain ⟨w,V,bias,lower,bound,total,jobs,base',stage,init,hw1,hw12,hwMax,hPre,hV,hLowHdr,hHdrLower,
    hLowerBias,hBiasBound,hSeg,hHdrLive,hStage81,hStageTop,hInitMap,hFoot,hLayout,hBaseC,hCountC,
    hPrepd,hZero,hSum,hRange,hStepsLe⟩ := hTile
  obtain ⟨n,last,final,hnLe,hRun,hTrace,hInitFinal,hTracked⟩ :=
    frontierH2_C2_dispatchTrace (by omega) jobs base' total (h2Tracked stage packed) init hLayout
      (h2RawMem w bias out₁.mem) hBaseC hCountC hPrepd hFoot
  have hw0 : 0 < w := by omega
  have hBoundSpace : bound ≤ lim.space := by have := hPre.free; omega
  have hPow12 : (2 : ℤ)^11 ≤ (2 : ℤ)^(w-1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hLinked := l2b_linked hInst
  have hDispatch : P[base+2]? = some (oracleLightWordDispatchBody (h2Procs base) h2Raw) := by
    simpa [l2bLib] using l2bLib_get hInst 2 (by omega)
  have hUntil : P[base+1]? = some (oracleLightWordUntilBody (base+2)) := by
    simpa [l2bLib] using l2bLib_get hInst 1 (by omega)
  have hBack : P[base+13]? = some h2ReadbackBody := by
    simpa [l2bLib] using l2bLib_get hInst 13 (by omega)
  have hWordPre : (4*V+4*2^w+16 : ℤ) ≤ lim.word := by exact_mod_cast hPre.word
  have hBiasWord : (bias : ℤ) ≤ lim.word := by
    have : (bias : ℤ) ≤ lim.space := by
      exact_mod_cast (Nat.le_add_right _ _).trans (hBiasBound.trans hBoundSpace)
    omega
  have hCodeWord : (h2Raw.length : ℤ) ≤ lim.word := by
    rw [h2Raw_length]
    have : (2 : ℤ)^11 ≤ 2^w := pow_le_pow_right₀ (by norm_num) (by omega)
    omega
  have hJumpWord : ∀ i target, EndStatement.Instr.bltz i target ∈ h2Raw → (target : ℤ) ≤ lim.word :=
    fun i target h => (by exact_mod_cast frontierH2_C2_jumps i target h : (target : ℤ) ≤ h2Raw.length).trans
      hCodeWord
  have hHeap₁ : OracleWordTrackedHeap bias lower bound init out₁.mem (h2RawMem w bias out₁.mem) := by
    intro z _ _ _ hz
    obtain ⟨_,hlo,hhi⟩ := hInitMap z hz
    exact (BitVec.toInt_ofInt_eq_self hw0 hlo hhi).symm
  have hSafe : OracleWordSafeTrace h2Raw bias lower bound V n
      (⟨0,h2RawMem w bias out₁.mem⟩ : Cfg w) ⟨h2Raw.length,last⟩ :=
    OracleWordSafeTrace.of_static hw0 hLowerBias hBiasBound hV
      (fun ins hins a ha => h2_valid hLowerBias hBiasBound
        (lt_of_lt_of_le (frontierH2_C4_literals ins hins a ha) hPow12)) hRun
  have hBefore := OracleWordBeforeExit.of_steps (raw := h2Raw)
    (last := (⟨h2Raw.length,last⟩ : Cfg w)) le_rfl hRun
  obtain ⟨out₂,t₂,live₂,ht₂,hExec₂,hHeap₂,hKept₂,hLive₂⟩ :=
    frontierH2_C1_untilInitialized (live := live₁) (d := d+1) (h2Procs base) hLinked hDispatch (by omega) hw1 hPre
      hBiasWord hCodeWord hJumpWord hHeap₁ hTrace hSafe hBefore
      (fun z hz _ => (hInitMap z hz).1)
  -- layout facts
  set stageL := oracleWordAddress bias stage with hstageL
  have hStageNN : -(bias : ℤ) ≤ stage := by omega
  have hStageCast : (stageL : ℤ) = bias+stage := oracleWordAddress_cast hStageNN
  have hHalfLe : (2 : ℤ)^(w-1) = ((2^(w-1) : ℕ) : ℤ) := by push_cast; rfl
  have hLowerBias' : (lower : ℤ)+(2 : ℤ)^(w-1) ≤ bias := by rw [hHalfLe]; exact_mod_cast hLowerBias
  have hBiasBound' : (bias : ℤ)+(2 : ℤ)^(w-1) ≤ bound := by rw [hHalfLe]; exact_mod_cast hBiasBound
  have hBoundSpace' : (bound : ℤ) ≤ lim.space := by exact_mod_cast hBoundSpace
  have hStageAddr (c : ℕ) (hc : c < packed) : oracleWordAddress bias (stage+c) = stageL+c := by
    have h := oracleWordAddress_cast (bias := bias) (z := stage+c) (by omega)
    have : ((oracleWordAddress bias (stage+c) : ℕ) : ℤ) = ((stageL+c : ℕ) : ℤ) := by
      push_cast; rw [h,hStageCast]; ring
    exact_mod_cast this
  have hStageValid (c : ℕ) (hc : c < packed) : OracleWordAddressValid bias lower bound (stage+c) := by
    refine h2_valid hLowerBias hBiasBound ?_
    rw [abs_lt]; constructor <;> omega
  have hStageFinal (c : ℕ) (hc : c < packed) : stage+c ∈ final :=
    hInitFinal (hFoot (Or.inl (Or.inr ⟨c,hc,rfl⟩)))
  have hStageVal (c : ℕ) (hc : c < packed) : out₂.mem (stageL+c) = target c := by
    obtain ⟨hz,hzb,hzl⟩ := hStageValid c hc
    have hv := hHeap₂ (stage+c) hz hzb hzl (hStageFinal c hc)
    rw [hStageAddr c hc] at hv
    rw [hv]
    change (last (stage+c)).toInt = _
    rw [hTracked _ ⟨c,hc,rfl⟩,hSum c hc]
    have h0 : h2RawMem w bias out₁.mem (stage+c) = 0 := by
      simp [h2RawMem,hZero c hc]
    rw [h0]
    simpa using BitVec.toInt_ofInt_eq_self hw0 (hRange c hc).1 (hRange c hc).2
  have hRecLower : rec+8 ≤ lower := by omega
  have hRagVal (c : ℕ) (hc : c < packed) : out₂.mem (ragged+c) = 0 := by
    rw [hKept₂ (ragged+c) (by omega)]
    exact hRagZero c hc
  have hKeep₁ := hExec₁.keeps
  have hKeep₂ := hExec₂.keeps
  obtain ⟨out₃,t₃,live₃,ht₃,hExec₃,hBackVal,hBackFrame⟩ :=
    frontierH2_C3_readback (P := P) (d := d+1) (mem := out₂.mem) (live := live₂) (hi := ragged)
      (stage := stageL) (width := packed)
      (by have : (ragged : ℤ)+packed ≤ stageL := by omega
          exact_mod_cast this)
      (by have : (stageL : ℤ)+packed ≤ lim.space := by omega
          exact_mod_cast this)
      hSpaceWord
      (fun i h0 h1 => hKeep₂ (hRagLive i h0 h1))
      (by
        intro i h0 h1
        obtain ⟨c,rfl⟩ := Int.eq_ofNat_of_zero_le h0
        have hc : c < packed := by exact_mod_cast h1
        have := hLive₂ _ (hStageFinal c hc) (hStageValid c hc)
        rw [hStageAddr c hc] at this
        exact_mod_cast this)
      (by
        intro c hc
        rw [hRagVal c hc,hStageVal c hc,zero_add]
        obtain ⟨h1,h2⟩ := hRange c hc
        have h3 : (2 : ℤ)^(w-1) ≤ 2^w := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [abs_le]; constructor <;> omega)
  have hKeep₃ := hExec₃.keeps
  -- record and header words
  have hR0 : out₁.mem rec = (hdrL : ℤ) := hRecSeg 0 (by simp)
  have hR1 : out₁.mem (rec+1) = (ragged : ℤ) := hRecSeg 1 (by simp)
  have hSeg' (i : ℕ) (hi6 : i < 6) := hSeg i (by simp; omega)
  have hH0 : out₁.mem (rec+2) = bias := hSeg' 0 (by omega)
  have hH1 : out₁.mem (rec+2+1) = bound := hSeg' 1 (by omega)
  have hH2 : out₁.mem (rec+2+2) = ((2^(w-1) : ℕ) : ℤ) := hSeg' 2 (by omega)
  have hH3 : out₁.mem (rec+2+3) = ((2^w : ℕ) : ℤ) := hSeg' 3 (by omega)
  have hH4 : out₁.mem (rec+2+4) = (stageL : ℤ) := hSeg' 4 (by omega)
  have hH5 : out₁.mem (rec+2+5) = (packed : ℤ) := hSeg' 5 (by omega)
  have hRecSpace : rec+8 ≤ lim.space := by omega
  have hHdrLive' (i : ℕ) (hi6 : i < 6) : ((rec+2 : ℕ) : ℤ)+i ∈ live₁ :=
    hHdrLive i (by omega) (by exact_mod_cast hi6)
  have hRecLive' (i : ℕ) (hi2 : i < 2) : (rec : ℤ)+i ∈ live₁ :=
    hRecLive i (by omega) (by exact_mod_cast hi2)
  have h2wWord : ((2^w : ℕ) : ℤ) ≤ lim.word := by push_cast; omega
  have h1083 : (1083 : ℤ) ≤ lim.word := by
    have : (2 : ℤ)^11 ≤ 2^w := pow_le_pow_right₀ (by norm_num) (by omega)
    omega
  have hRecWord : (rec : ℤ)+8 ≤ lim.word := by
    have : ((rec+8 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hRecSpace
    push_cast at this
    omega
  -- the four statements
  let L := slabArgVals x hp fr ++ [(stop : ℤ)]
  let σ₀ : State := ⟨frame L,mem⟩
  let σ₁ : State := ⟨Function.update σ₀.loc 14 (out₁.loc 0),out₁.mem⟩
  let σ₂ : State := ⟨Function.update σ₁.loc 15 (out₂.loc 0),out₂.mem⟩
  let σ₃ : State := ⟨Function.update σ₂.loc 15 (out₃.loc 0),out₃.mem⟩
  have hE1 : OracleNativeInitializedExec lim P d (.call (base+14+prep.entry) (slabArgs ++ [v 13]) 14)
      σ₀ σ₁ (((slabArgs ++ [v 13]).map Expr.cost).sum+2+t₁) live live₁ := by
    refine .call (slabArgs13_safe lim σ₀) (slabArgs13_reads σ₀ live) hBody₁ (by omega) ?_
    rw [slabArgs13_map σ₀ L (by simp [L,slabArgVals_length]) (fun _ _ => rfl)]
    exact hExec₁
  have hLoc14₁ : σ₁.loc 14 = rec := by simp [σ₁,hRet₁]
  have hE2 : OracleNativeInitializedExec lim P d
      (.call (base+1) [k 0,M (v 14 +' k 2),M (v 14 +' k 3),M (v 14 +' k 4),M (v 14 +' k 5),k 1083] 15)
      σ₁ σ₂ (18+2+t₂) live₁ live₂ := by
    refine .call ?_ ?_ hUntil (by omega) ?_
    · intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [Expr.Safe,Expr.val,Op.eval,Limits.Addr,hLoc14₁] <;> (try omega) <;>
        exact ⟨by rw [abs_of_nonneg (by omega)]; omega,by omega⟩
    · intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [OracleNativeExpressionReads,Expr.val,Op.eval,hLoc14₁]
      · simpa using hHdrLive' 0 (by omega)
      · have := hHdrLive' 1 (by omega); push_cast at this ⊢; convert this using 1; ring
      · have := hHdrLive' 2 (by omega); push_cast at this ⊢; convert this using 1; ring
      · have := hHdrLive' 3 (by omega); push_cast at this ⊢; convert this using 1; ring
    · have hArgs : ([k 0,M (v 14 +' k 2),M (v 14 +' k 3),M (v 14 +' k 4),M (v 14 +' k 5),k 1083] :
          List Expr).map (·.val σ₁) =
          oracleLightWordHandlerLocals (⟨0,h2RawMem w bias out₁.mem⟩ : Cfg w).pc bias bound w ++
            [((⟨h2Raw.length,last⟩ : Cfg w).pc : ℤ)] := by
        simp only [List.map_cons,List.map_nil,Expr.val,Op.eval,hLoc14₁,
          oracleLightWordHandlerLocals,h2Raw_length,List.cons_append,List.nil_append]
        have e2 : ((rec : ℤ)+(2 : ℕ)).toNat = rec+2 := by omega
        have e3 : ((rec : ℤ)+(3 : ℕ)).toNat = rec+2+1 := by omega
        have e4 : ((rec : ℤ)+(4 : ℕ)).toNat = rec+2+2 := by omega
        have e5 : ((rec : ℤ)+(5 : ℕ)).toNat = rec+2+3 := by omega
        change [((0 : ℕ) : ℤ),out₁.mem ((rec : ℤ)+(2 : ℕ)).toNat,out₁.mem ((rec : ℤ)+(3 : ℕ)).toNat,
          out₁.mem ((rec : ℤ)+(4 : ℕ)).toNat,out₁.mem ((rec : ℤ)+(5 : ℕ)).toNat,((1083 : ℕ) : ℤ)] = _
        rw [e2,e3,e4,e5,hH0,hH1,hH2,hH3]
      rw [hArgs]
      exact hExec₂
  have hKeptRec (i : ℕ) (hi8 : i < 8) : out₂.mem (rec+i) = out₁.mem (rec+i) := hKept₂ _ (by omega)
  have hLoc14₂ : σ₂.loc 14 = rec := by simp [σ₂,σ₁,hRet₁]
  have hE3 : OracleNativeInitializedExec lim P d
      (.call (base+13) [M (v 14 +' k 1),M (v 14 +' k 6),M (v 14 +' k 7)] 15) σ₂ σ₃ (12+2+t₃)
      live₂ live₃ := by
    refine .call ?_ ?_ hBack (by omega) ?_
    · intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl|rfl <;>
        simp [Expr.Safe,Expr.val,Op.eval,Limits.Addr,hLoc14₂] <;>
        exact ⟨by rw [abs_of_nonneg (by omega)]; omega,by omega⟩
    · intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl|rfl <;>
        simp [OracleNativeExpressionReads,Expr.val,Op.eval,hLoc14₂]
      · exact_mod_cast hKeep₂ (hRecLive' 1 (by omega))
      · have := hKeep₂ (hHdrLive' 4 (by omega)); push_cast at this ⊢; convert this using 1; ring
      · have := hKeep₂ (hHdrLive' 5 (by omega)); push_cast at this ⊢; convert this using 1; ring
    · have hArgs : ([M (v 14 +' k 1),M (v 14 +' k 6),M (v 14 +' k 7)] : List Expr).map (·.val σ₂) =
          [(ragged : ℤ),(stageL : ℤ),(packed : ℤ)] := by
        simp only [List.map_cons,List.map_nil,Expr.val,Op.eval,hLoc14₂]
        have e1 : ((rec : ℤ)+(1 : ℕ)).toNat = rec+1 := by omega
        have e6 : ((rec : ℤ)+(6 : ℕ)).toNat = rec+(2+4) := by omega
        have e7 : ((rec : ℤ)+(7 : ℕ)).toNat = rec+(2+5) := by omega
        change [out₂.mem ((rec : ℤ)+(1 : ℕ)).toNat,out₂.mem ((rec : ℤ)+(6 : ℕ)).toNat,
          out₂.mem ((rec : ℤ)+(7 : ℕ)).toNat] = _
        rw [e1,e6,e7,hKeptRec 1 (by omega),hKeptRec (2+4) (by omega),hKeptRec (2+5) (by omega),
          ← Nat.add_assoc,← Nat.add_assoc,hR1,hH4,hH5]
      rw [hArgs]
      exact hExec₃
  have hLoc14₃ : σ₃.loc 14 = rec := by simp [σ₃,σ₂,σ₁,hRet₁]
  have hRecOut : out₃.mem rec = (hdrL : ℤ) := by
    rw [hBackFrame rec (Or.inr (by omega)),hKept₂ rec (by omega),hR0]
  have hE4 : OracleNativeInitializedExec lim P d (.set 0 (M (v 14))) σ₃
      { σ₃ with loc := Function.update σ₃.loc 0 ((M (v 14)).val σ₃) } (2+1) live₃ live₃ := by
    refine .set ?_ ?_
    · simp [Expr.Safe,Expr.val,Limits.Addr,hLoc14₃]; omega
    · simp only [OracleNativeExpressionReads,Expr.val,hLoc14₃]
      exact ⟨trivial,by simpa using hKeep₃ (hKeep₂ (hRecLive' 0 (by omega)))⟩
  refine ⟨l2bBody (base+14+prep.entry) (base+1) (base+13),
    by simpa [l2bLib] using l2bLib_get hInst 0 (by omega),_,_,live₃,hdrL,ragged,lengths,?_,
    .seq hE1 (.seq hE2 (.seq hE3 hE4)),?_,hStopHdr,?_,?_⟩
  · have hc : ((slabArgs ++ [v 13]).map Expr.cost).sum = 14 := by decide +kernel
    have hRunLe : t₂ ≤ h2RunTime (prep.wMax pars) (prep.steps pars) := by
      have ht₂' : t₂ ≤ oracleLightWordUntilTime w 1083 n := h2Raw_length ▸ ht₂
      exact ht₂'.trans (h2_untilTime_mono hwMax (hnLe.trans hStepsLe))
    have hBackLe : t₃ ≤ h2BackTime (prep.widthMax pars) := by
      refine ht₃.trans ?_
      unfold h2BackTime
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 30 hPackMax) 30
    rw [← hpars] at ht₁
    rw [hc]
    unfold l2bTime
    omega
  · change ((M (v 14)).val σ₃) = _
    simp only [Expr.val,hLoc14₃]
    simpa using hRecOut
  · refine hTransfer out₃.mem live₃ (hKeep₂.trans hKeep₃) ?_ ?_
    · intro z hz hOut
      rw [hBackFrame z hOut,hKept₂ z (by omega)]
    · intro c hc
      rw [hBackVal c hc,hRagVal c hc,hStageVal c hc,zero_add]
  · intro z hz
    change out₃.mem z = mem z
    rw [hBackFrame z (Or.inl (by omega)),hKept₂ z (by omega)]
    exact hFrame₁ z hz

/-- The bank program from the preparation. -/
theorem frontierL2_bankProgram_of_prep {ps : PlanStage} (prep : L2BPrep ps) :
    Nonempty (LowBankProgram ps) :=
  ⟨{ lib := l2bLib prep, entry := 0, time := l2bTime prep, need := l2bNeed prep,
     need_poly := l2bNeed_poly prep, charge := l2b_charge prep,
     spec := frontierL2B_spec prep }⟩

theorem frontierL2_bankProgram_done : type_of% @frontierL2_bankProgram := fun ps =>
  let ⟨prep⟩ := frontierL2B_prep ps
  frontierL2_bankProgram_of_prep prep

/-- `frontier_lowBank` through the bank sub-skeleton. Open: `frontierL2B_prep` and H2's C1, C2, C3. -/
theorem frontier_lowBank_viaBank : type_of% @APSPResearch.Frontier.frontier_lowBank :=
  frontier_lowBank_of_bankProgram frontierL2_bankProgram_done

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2_bankProgram_done
#print axioms APSPResearch.Frontier.frontier_lowBank_viaBank

end

/-! ### merged from `FrontierQ` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

theorem frontier_cheapCharge_done : type_of% @APSPResearch.Frontier.frontier_cheapCharge := by
  intro C threshold inflation degree hT hI
  refine ⟨37*(C : ℝ), by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  intro U hU hD s floor factors hLen hPool hRun phase
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hPhase : 0 ≤ phase := by unfold phase fullFoldWitnessBlockExponent; positivity
  have hE := savedHighSparseRowsExponent_le_read phase hPhase
  have hE' : (2.9 : ℝ) ≤ savedHighSparsePerTrialReadExponent phase + 1/(2*10^12) := by
    norm_num [fullFoldWitnessBlockExponent] at hE ⊢
    linarith
  have hStart : 0 ≤ 37*(C : ℝ)*(n : ℝ)^(savedHighProductPerTrialStartupExponent phase+1/(2*10^12)) := by positivity
  have hmono : (n : ℝ)^(2.9 : ℝ) ≤ (n : ℝ)^(savedHighSparsePerTrialReadExponent phase + 1/(2*10^12)) :=
    Real.rpow_le_rpow_of_exponent_le hnR hE'
  have hn0 : (0 : ℝ) < n := by linarith
  -- log bound
  have hm : ((Nat.log 2 n : ℕ) : ℝ) ≤ 2 * Real.log n := by
    have h1 : ((Nat.log 2 n : ℕ) : ℝ) * Real.log 2 ≤ Real.log n := by
      rw [← Real.log_pow]
      apply Real.log_le_log (by positivity)
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h2 : (1 : ℝ)/2 ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have h3 : (0:ℝ) ≤ Nat.log 2 n := by positivity
    nlinarith
  have hl := Real.log_le_rpow_div hn0.le (show (0:ℝ) < 0.45 by norm_num)
  have hone : (1 : ℝ) ≤ (n : ℝ)^(0.45 : ℝ) := Real.one_le_rpow hnR (by norm_num)
  have hm2 : ((Nat.log 2 n : ℕ) : ℝ) + 1 ≤ 6 * (n : ℝ)^(0.45 : ℝ) := by
    have : 2 * Real.log n ≤ 2 * ((n:ℝ)^(0.45:ℝ) / 0.45) := by linarith
    have : 2 * ((n:ℝ)^(0.45:ℝ) / 0.45) = (2/0.45) * (n:ℝ)^(0.45:ℝ) := by ring
    nlinarith
  have hsq : (((Nat.log 2 n : ℕ) : ℝ) + 1)^2 ≤ 36 * (n : ℝ)^(0.9 : ℝ) := by
    have h0 : (0:ℝ) ≤ (Nat.log 2 n : ℕ) + 1 := by positivity
    calc (((Nat.log 2 n : ℕ) : ℝ) + 1)^2 ≤ (6 * (n : ℝ)^(0.45 : ℝ))^2 := pow_le_pow_left₀ h0 hm2 2
      _ = 36 * ((n : ℝ)^(0.45 : ℝ) * (n : ℝ)^(0.45 : ℝ)) := by ring
      _ = 36 * (n : ℝ)^(0.9 : ℝ) := by
        rw [← Real.rpow_add hn0]; norm_num
  have hn2 : ((n:ℝ))^2 * (n : ℝ)^(0.9 : ℝ) = (n:ℝ)^(2.9:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hn0]
    norm_num
  have h1 : (1:ℝ) ≤ (n:ℝ)^(2.9:ℝ) := Real.one_le_rpow hnR (by norm_num)
  have hcast : (cheapTime C [n,U,s,factors.prod] : ℝ) =
      C*((n:ℝ)^2*(((Nat.log 2 n : ℕ) : ℝ)+1)^2+1) := by
    simp [cheapTime, parN]
  rw [hcast]
  have hC : (0:ℝ) ≤ C := by positivity
  have : (n:ℝ)^2*(((Nat.log 2 n : ℕ) : ℝ)+1)^2+1 ≤ 37*(n:ℝ)^(2.9:ℝ) := by
    have : (n:ℝ)^2*(((Nat.log 2 n : ℕ) : ℝ)+1)^2 ≤ (n:ℝ)^2*(36*(n:ℝ)^(0.9:ℝ)) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    nlinarith
  calc (C:ℝ)*((n:ℝ)^2*(((Nat.log 2 n : ℕ) : ℝ)+1)^2+1) ≤ C*(37*(n:ℝ)^(2.9:ℝ)) :=
        mul_le_mul_of_nonneg_left this hC
    _ ≤ 37*C*(n:ℝ)^(savedHighSparsePerTrialReadExponent phase + 1/(2*10^12)) := by
        have := mul_le_mul_of_nonneg_left hmono (by positivity : (0:ℝ) ≤ 37*C)
        nlinarith
    _ ≤ _ := by linarith

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontier_cheapCharge_done

end

/-! ### merged from `FrontierH2_C5B_Finish` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

theorem h2Finish_fillStep {lim : Limits} {P : Program} {d pFill dst n y : ℕ}
    (hFill : P[pFill]? = some fillBody) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFit : dst+n ≤ lim.space) (hd : d < lim.depth) {σ : State} {args : List Expr}
    (hSafe : ∀ e ∈ args, Expr.Safe lim σ e)
    (hvals : args.map (fun e => Expr.val σ e) = [(dst : ℤ),(n : ℤ),0]) :
    ∃ (σ' : State) (c : ℕ), Exec lim P d (.call pFill args y) σ σ' c ∧
      c ≤ (args.map Expr.cost).sum+2+fillTime n ∧
      (∀ i < n, σ'.mem (dst+i) = 0) ∧ (∀ a, Outside dst n a → σ'.mem a = σ.mem a) ∧
      (∀ i, i ≠ y → σ'.loc i = σ.loc i) := by
  obtain ⟨body,hp,σ1,c,hE,hc,hQ⟩ := fill_meets (d := d+1) (μ := σ.mem) (x := 0) hFill hSpace hFit
  have hE' : Exec lim P (d+1) body ⟨frame (args.map (fun e => Expr.val σ e)),σ.mem⟩ σ1 c := by
    rw [hvals]; exact hE
  refine ⟨_,_,Exec.call hSafe hp hd hE',?_,?_,?_,?_⟩
  · omega
  · intro i hi
    have := hQ.1 i (by simpa using hi)
    simpa using this
  · intro a ha; exact hQ.2 a ha
  · intro i hi; simp [Function.update_of_ne hi]


theorem h2Finish_main {lim : Limits} {P : Program} {d pFill hdr bias stageL width : ℕ}
    {mem : ℕ → ℤ} {live : Set ℤ} (hFill : P[pFill]? = some fillBody) (hd : d+1 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (h0 : mem hdr = bias) (h4 : mem (hdr+4) = stageL) (h5 : mem (hdr+5) = width)
    (hLive : oracleLightDenseSpan live hdr 6) (hHdr : hdr+6 ≤ bias) (hStage : bias+128 ≤ stageL)
    (hFit : stageL+width ≤ lim.space) :
    ∃ (out : State) (t : ℕ) (live' : Set ℤ), t ≤ h2FinishTime width ∧
      OracleNativeInitializedExec lim P d (h2FinishBody pFill) ⟨frame [(hdr : ℤ)],mem⟩ out t live live' ∧
      out.loc 0 = hdr ∧
      (∀ i < 128, i ≠ 100 → i ≠ 101 → out.mem (bias+i) = 0 ∧ ((bias+i : ℕ) : ℤ) ∈ live') ∧
      (∀ c < width, out.mem (stageL+c) = 0 ∧ ((stageL+c : ℕ) : ℤ) ∈ live') ∧
      (∀ a, (a < bias ∨ a = bias+100 ∨ a = bias+101 ∨ (bias+128 ≤ a ∧ a < stageL) ∨
        stageL+width ≤ a) → out.mem a = mem a) := by
  have hd0 : d < lim.depth := by omega
  set σ0 : State := ⟨frame [(hdr : ℤ)],mem⟩ with hσ0
  have hH : (hdr : ℤ) ∈ live := by simpa using hLive 0 (by norm_num) (by norm_num)
  have hH4 : ((hdr+4 : ℕ) : ℤ) ∈ live := by simpa using hLive 4 (by norm_num) (by norm_num)
  have hH5 : ((hdr+5 : ℕ) : ℤ) ∈ live := by simpa using hLive 5 (by norm_num) (by norm_num)
  have hW : (128 : ℤ) ≤ lim.word := by
    have : (128 : ℤ) ≤ lim.space := by omega
    omega
  have hSp : (bias : ℤ) + 128 ≤ lim.space := by omega
  -- first fill
  obtain ⟨σ1,c1,hE1,hc1,hz1,ho1,hl1⟩ := h2Finish_fillStep (pFill := pFill) (dst := bias) (n := 100)
    (y := 1) hFill hSpace (by omega) hd0 (σ := σ0) (args := [M (v 0),k 100,k 0]) (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;>
        simp [Expr.Safe, Expr.val, σ0, frame, Limits.Addr] <;> omega) (by
      simp [Expr.val, σ0, frame, h0])
  have hL1 : σ1.loc 0 = hdr := by rw [hl1 0 (by norm_num)]; simp [σ0, frame]
  have hM1 : ∀ a, a < bias → σ1.mem a = mem a := fun a ha => ho1 a (Or.inl ha)
  obtain ⟨σ2,c2,hE2,hc2,hz2,ho2,hl2⟩ := h2Finish_fillStep (pFill := pFill) (dst := bias+102)
    (n := 26) (y := 1) hFill hSpace (by omega) hd0 (σ := σ1) (args := [M (v 0) +' k 102,k 26,k 0]) (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;>
        simp [Expr.Safe, Expr.val, hL1, frame, Limits.Addr, abs_le, hM1 hdr (by omega), h0] <;> omega) (by
      simp [Expr.val, hL1, frame, hM1 hdr (by omega), h0])
  have hL2 : σ2.loc 0 = hdr := by rw [hl2 0 (by norm_num)]; exact hL1
  have hM2 : ∀ a, a < bias → σ2.mem a = mem a := fun a ha => by
    rw [ho2 a (Or.inl (by omega))]; exact hM1 a ha
  have hT4 : ((hdr : ℤ)+4).toNat = hdr+4 := by omega
  have hT5 : ((hdr : ℤ)+5).toNat = hdr+5 := by omega
  obtain ⟨σ3,c3,hE3,hc3,hz3,ho3,hl3⟩ := h2Finish_fillStep (pFill := pFill) (dst := stageL)
    (n := width) (y := 1) hFill hSpace hFit hd0 (σ := σ2)
    (args := [M (v 0 +' k 4),M (v 0 +' k 5),k 0]) (by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;>
        simp [Expr.Safe, Expr.val, hL2, frame, Limits.Addr, abs_le, hT4, hT5, hM2 (hdr+4) (by omega),
          hM2 (hdr+5) (by omega), h4, h5] <;> omega) (by
      simp [Expr.val, hL2, frame, hT4, hT5, hM2 (hdr+4) (by omega), hM2 (hdr+5) (by omega), h4, h5])
  have hL3 : σ3.loc 0 = hdr := by rw [hl3 0 (by norm_num)]; exact hL2
  have hM3 : ∀ a, a < bias → σ3.mem a = mem a := fun a ha => by
    rw [ho3 a (Or.inl (by omega))]; exact hM2 a ha
  obtain ⟨r1,hI1,hW1⟩ := oracleLightFillCall_initialized (r := live) hFill hE1
    (by intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> simp [OracleNativeExpressionReads, Expr.val, σ0, frame, hH])
  have hk1 := hI1.keeps
  have hH4' : (hdr : ℤ)+4 ∈ live := by exact_mod_cast hH4
  have hH5' : (hdr : ℤ)+5 ∈ live := by exact_mod_cast hH5
  obtain ⟨r2,hI2,hW2⟩ := oracleLightFillCall_initialized (r := r1) hFill hE2
    (by intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;>
          simp [OracleNativeExpressionReads, Expr.val, hL1, frame, hk1 hH])
  have hk2 := hI2.keeps
  obtain ⟨r3,hI3,hW3⟩ := oracleLightFillCall_initialized (r := r2) hFill hE3
    (by intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;>
          simp [OracleNativeExpressionReads, Expr.val, hL2, frame, hT4, hT5,
            hk2 (hk1 hH4'), hk2 (hk1 hH5')])
  have hk3 := hI3.keeps
  have hv1 : ([M (v 0),k 100,k 0].map (fun e => Expr.val σ0 e)) = [(bias : ℤ),100,0] := by
    simp [Expr.val, σ0, frame, h0]
  have hv2 : ([M (v 0) +' k 102,k 26,k 0].map (fun e => Expr.val σ1 e)) =
      [((bias+102 : ℕ) : ℤ),26,0] := by
    simp [Expr.val, hL1, frame, hM1 hdr (by omega), h0]
  have hv3 : ([M (v 0 +' k 4),M (v 0 +' k 5),k 0].map (fun e => Expr.val σ2 e)) =
      [(stageL : ℤ),(width : ℤ),0] := by
    simp [Expr.val, hL2, frame, hT4, hT5, hM2 (hdr+4) (by omega), hM2 (hdr+5) (by omega), h4, h5]
  rw [hv1] at hW1
  rw [hv2] at hW2
  rw [hv3] at hW3
  refine ⟨⟨Function.update σ3.loc 0 (Expr.val σ3 (v 0)),σ3.mem⟩,
    c1+(c2+(c3+((v 0).cost+1))),r3,?_,?_,?_,?_,?_,?_⟩
  · simp [fillTime, h2FinishTime, Expr.cost] at hc1 hc2 hc3 ⊢
    omega
  · exact .seq hI1 (.seq hI2 (.seq hI3 (.set trivial trivial)))
  · simp [Expr.val, hL3]
  · intro i hi h100 h101
    have hm : σ3.mem (bias+i) = (if i < 100 then σ1.mem (bias+i) else σ2.mem (bias+i)) := by
      rw [ho3 _ (by omega)]
      split_ifs with h
      · rw [ho2 _ (by omega)]
      · rfl
    by_cases h : i < 100
    · refine ⟨?_,?_⟩
      · rw [hm, if_pos h]; exact hz1 i h
      · exact hk3 (hk2 (by simpa [frame] using hW1 i (by omega) (by simpa [frame] using h)))
    · refine ⟨?_,?_⟩
      · rw [hm, if_neg h]
        have := hz2 (i-102) (by omega)
        rwa [show bias+102+(i-102) = bias+i by omega] at this
      · have := hW2 (i-102) (by omega) (by simp only [frame]; norm_num; omega)
        have e : (((bias+102 : ℕ) : ℤ)+(((i-102 : ℕ)) : ℤ)) = ((bias+i : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub (by omega : 102 ≤ i)]; ring
        simp only [frame] at this
        exact hk3 (by simpa [e] using this)
  · intro c hc
    refine ⟨hz3 c hc,?_⟩
    simpa [frame] using hW3 c (by omega) (by simpa [frame] using hc)
  · intro a ha
    simp only
    rw [ho3 a (by omega), ho2 a (by omega), ho1 a (by omega)]

theorem frontierH2C5B_finish_done : type_of% @APSPResearch.Frontier.frontierH2C5B_finish :=
  @h2Finish_main

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2C5B_finish_done

end

/-! ### merged from `FrontierL2_Build_LayArith` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 builder, B1: the arithmetic of the clock

The step count of the layout body, written in the sizes `M, cut, sites, tr, cop, E, jobs, R`, is
at most `4000·(pairC+1)·(u+1)·L⁴·chan + 4000` once `M+1 ≤ L`, `cut ≤ M+1`, `tr ≤ pairC·L²`,
`cop = chan·tr` and `E ≤ 25·u·L`.
-/

namespace APSPResearch
namespace Frontier

theorem l2_time_arith {L M cut sites tr cop E jobs R u chan pc pre post : ℕ}
    (hL : M+1 ≤ L) (hcut : cut ≤ M+1) (hsites : sites = 2*M) (htr : tr ≤ pc*L^2)
    (hcop : cop = chan*tr) (hE : E ≤ 25*u*L) (hjobs : jobs = E*cop) (hR : R = (cut+cut)*jobs)
    (hchan : 1 ≤ chan)
    (hpre : pre = (12*M+80)+((16*cut+20)+((cut*(30*(sites+1)^2+20)+20)+40)))
    (hpost : post = (7+(cut*(30*(sites+1)^2+13*cop+130)+25))+((cop*20+10)+
      (((jobs-cop)*22+10)+((5+(13*R+6))+(47+(57+2)))))) :
    pre+post ≤ 4000*((pc+1)*((u+1)*(L^4*chan)))+4000 := by
  set X := (pc+1)*((u+1)*(L^4*chan)) with hX
  have hL1 : 1 ≤ L := by omega
  have hcL : cut ≤ L := by omega
  have hsL : sites+1 ≤ 2*L := by omega
  have hL3 : L^3 ≤ X := by
    calc L^3 ≤ L^4 := Nat.pow_le_pow_right hL1 (by norm_num)
      _ ≤ L^4*chan := Nat.le_mul_of_pos_right _ hchan
      _ ≤ (u+1)*(L^4*chan) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ X := Nat.le_mul_of_pos_left _ (by omega)
  have hLL3 : L ≤ L^3 := by
    calc L = L^1 := (pow_one L).symm
      _ ≤ L^3 := Nat.pow_le_pow_right hL1 (by norm_num)
  have hsq : (sites+1)^2 ≤ 4*L^2 := by
    calc (sites+1)^2 ≤ (2*L)^2 := Nat.pow_le_pow_left hsL 2
      _ = 4*L^2 := by ring
  have hA : cut*(30*(sites+1)^2) ≤ 120*L^3 := by
    calc cut*(30*(sites+1)^2) ≤ L*(30*(4*L^2)) :=
          Nat.mul_le_mul hcL (Nat.mul_le_mul_left _ hsq)
      _ = 120*L^3 := by ring
  have hcopX : cop*L ≤ X := by
    calc cop*L = chan*tr*L := by rw [hcop]
      _ ≤ chan*(pc*L^2)*L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ htr)
      _ = pc*(L^3*chan) := by ring
      _ ≤ (pc+1)*((u+1)*(L^4*chan)) := by
          apply Nat.mul_le_mul (by omega)
          calc L^3*chan ≤ L^4*chan := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hL1 (by norm_num))
            _ ≤ (u+1)*(L^4*chan) := Nat.le_mul_of_pos_left _ (by omega)
  have hcop1 : cop ≤ X := (Nat.le_mul_of_pos_right _ hL1).trans hcopX
  have hcutcop : cut*cop ≤ X := (Nat.mul_le_mul_right _ hcL).trans (by rw [mul_comm]; exact hcopX)
  have hjobsL : jobs*L ≤ 25*X := by
    calc jobs*L = E*(chan*tr)*L := by rw [hjobs,hcop]
      _ ≤ (25*u*L)*(chan*(pc*L^2))*L :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hE (Nat.mul_le_mul_left _ htr))
      _ = 25*(pc*(u*(L^4*chan))) := by ring
      _ ≤ 25*X := by
          apply Nat.mul_le_mul_left
          exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
  have hjobs1 : jobs ≤ 25*X := (Nat.le_mul_of_pos_right _ hL1).trans hjobsL
  have hR1 : R ≤ 50*X := by
    calc R = 2*(cut*jobs) := by rw [hR]; ring
      _ ≤ 2*(L*jobs) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcL)
      _ = 2*(jobs*L) := by ring
      _ ≤ 50*X := by omega
  have hB : cut*(30*(sites+1)^2+20) ≤ 140*X := by
    have : cut*(30*(sites+1)^2+20) = cut*(30*(sites+1)^2)+20*cut := by ring
    omega
  have hC : cut*(30*(sites+1)^2+13*cop+130) ≤ 263*X := by
    have : cut*(30*(sites+1)^2+13*cop+130) = cut*(30*(sites+1)^2)+13*(cut*cop)+130*cut := by ring
    omega
  have hJ : (jobs-cop)*22 ≤ 22*jobs := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  subst hpre hpost
  omega

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2_time_arith

end

-- ported by pkg/scripts/port.py

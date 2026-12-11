import Submission.M100
import Submission.M128
import Submission.M133
import Submission.M137
import Submission.M4
import Submission.M85
import Submission.M86
import Submission.M90
import Submission.M92
import Submission.M96
import Submission.M99

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierH2_Q3_DictGeomFmt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' `geom`: the geometry kit (formats and procedure specifications)

The stage `frontierH2Q3D_geom` (`H2Q3DBanked → H2ADicted'`) is one linked library of relocatable
parts (`H2Q3GPart`, the pattern of `H2Q3KPart`).

## The explicit geometry (reference definitions, all `Nat`-level)

* `h2q3gPlan C F₀ n S` is the tuple `(F, T, L, nmax)`. The candidate is `F = max 1 (min (min F₀ (Fcap n)) S)`
  with `Fcap n = log₂ log₂ n`, the family `balFam F (finRange S)` of `T` partitions
  (`FrontierH2_Mix_Balance`), `L = |sizes|-1` and `nmax = max_f propShare S F f`. The candidate is
  used iff the cap `T·(nmax+1)^(F(L+1)) ≤ n+S+1` holds (**for every input**, `H2MGeoCap`); otherwise
  the fallback `(F,T,L,nmax) = (1,1,0,S)`: one unit holding every site, one all-zero partition row.
* `h2q3gRow F S τ i`: the unit of site `i` in partition `τ` (the `τ`-th member of `balFam`).
* `h2q3gPick S F T rows w`: the first partition `τ < T` in which the word `w` is exactly balanced
  (`propShare` of its private count in every unit), else `0`.
* `h2q3gUnitCell C m F f k`: cell `k` of the unit spec `[h, sizes 0..L]` of unit `f`:
  `h = propShare m F f` (`m = 2·mid`), `sizes t = ⌊(Σ take t sizes)·h⌋`.

## Layout of the driver (record `[fr,ra,dsc]` at `r₀`, frontier `fr₀`)

`geo = fr₀` (header `[F,T,L,nmax,partTab,pickTab,unitTab]`), `pl = fr₀+7` (the plan record
`[S,R,m,n,F,T,L,nmax]`, 8 cells), `partTab = fr₀+15` (`T·S`), `pickTab = partTab+T·S` (`R`),
`unitTab = pickTab+R` (`T·F·(L+2)`), the record `[fr',ra,dsc,geo]` at `r' = unitTab+T·F·(L+2)`,
`fr' = r'+4`, the workspace `w₀ = fr'` (`h2q3gWs`). The plan call uses `[fr₀+15, fr₀+15+64)` as
scratch (dead afterwards).

1. `plan(r₀, pl, fr₀+15)`; read `F,T,L,nmax`; compute the offsets.
2. `rows(S,F,T,partTab,w₀)`.
3. For `z < R`: `pickTab+z := pick(S,F,T,partTab, qwTab+z·S, w₀)` (`qwTab` read from `dsc`).
4. `units(m,F,L,T,unitTab)`; write the header and the record; return `r'`.

## Procedures

| part | procedure | calls | size |
|---|---|---|---|
| G0 | `div`: the shift-subtract division, relocated (`h2q3sDivBody`) | – | S (proved) |
| G1 | `fcap(n)`: `⌊log₂ log₂ n⌋` by two counting loops | – | S |
| G2 | `share(X,F,f)`: `propShare X F f` (recursive halving, `div`) | `div` | M |
| G3 | `tcount(S,F,B)`: `min B |balFam F (finRange S)|`, saturating, by `T(n,F) = max 1 n·T(w,F/2)·T(n-w,F-F/2)`, `w = n⌊F/2⌋/F` | `div` | M |
| G4 | `plan(r₀,out,w)`: reads `S,R,m,n` from the pass context, `F,T,L,nmax`, the cap test | `fcap, share, tcount` | M |
| G5 | `row(S,F,τ,out,w)`: row `τ` of the family: decode the digits of `τ` (mixed radix, no table of the family), descend the split tree on arrays (rotate, take, drop) | `div` | L |
| G6 | `rows(S,F,T,out,w)`: loop over `τ < T` | `row` | S |
| G7 | `pick(S,F,T,part,wp,w)`: first balanced partition of one word | `share` | M |
| G8 | `units(m,F,L,T,out)`: the `T·F` unit blocks | `share, div` | M |
| G9 | `driver` | `plan, rows, pick, units` | M |

Math stubs (in `FrontierH2_Q3_DictGeomParts`): `h2Q3G_geom_ex` (L: `G` from the tables, `anch`,
`H2MGeoCap`), `h2Q3G_regular` (M: the regular-set facts), `h2Q3G_caps` (M: every-input caps),
`h2Q3G_cost` (M: regular-set clock), `h2Q3G_sites_pos` (S: `0 < sites`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-! ## Reference definitions -/

/-- The unit-count schedule `Fcap n = ⌊log₂ log₂ n⌋` (slow, unbounded, monotone). -/
def h2q3gFcap (n : ℕ) : ℕ := Nat.log 2 (Nat.log 2 n)

/-- The explicit partition family on `S` sites into `F` units. -/
def h2q3gFam (F S : ℕ) : List (Fin S → Fin F) := balFam F (List.finRange S)

/-- The largest unit size of `F` units on `S` sites. -/
def h2q3gNmax (S F : ℕ) : ℕ := (List.range F).foldl (fun a f => max a (propShare S F f)) 0

/-- The plan `(F,T,L,nmax)` of the geometry. -/
structure H2Q3GPlan where
  F : ℕ
  T : ℕ
  L : ℕ
  nmax : ℕ

/-- The geometry plan: the candidate when it meets the cap, else the fallback `(1,1,0,S)`. -/
def h2q3gPlan (C : MixCert) (F₀ n S : ℕ) : H2Q3GPlan :=
  let Fe := max 1 (min (min F₀ (h2q3gFcap n)) S)
  let L := C.g.sizes.length-1
  let T := (h2q3gFam Fe S).length
  let nm := h2q3gNmax S Fe
  if T*(nm+1)^(Fe*(L+1)) ≤ n+S+1 then ⟨Fe,T,L,nm⟩ else ⟨1,1,0,S⟩

/-- The unit of site `i` in partition `τ` of the family (`0` out of range). -/
def h2q3gRow (F S τ i : ℕ) : ℕ :=
  match (h2q3gFam F S)[τ]? with
  | some g => if h : i < S then (g ⟨i,h⟩ : ℕ) else 0
  | none => 0

/-- The word `w` (letter codes, private = `0`) is exactly balanced by the partition `row`. -/
def h2q3gBal (S F : ℕ) (row w : ℕ → ℕ) : Bool :=
  let priv := ((List.range S).filter (fun i => w i == 0)).length
  (List.range F).all fun f =>
    ((List.range S).filter (fun i => w i == 0 && row i == f)).length == propShare priv F f

/-- The first balanced partition of `w` among `T` (else `0`). -/
def h2q3gPick (S F T : ℕ) (rows : ℕ → ℕ → ℕ) (w : ℕ → ℕ) : ℕ :=
  ((List.range T).find? fun τ => h2q3gBal S F (rows τ) w).getD 0

/-- `⌊(Σ take t sizes)·h⌋`. -/
def h2q3gSizeAt (C : MixCert) (h t : ℕ) : ℕ := ⌊((C.g.sizes.take t).sum : ℚ)*(h : ℚ)⌋₊

/-- Cell `k` of the unit block of unit `f`: `[h, sizes 0, …, sizes L]`. -/
def h2q3gUnitCell (C : MixCert) (m F f k : ℕ) : ℕ :=
  if k = 0 then propShare m F f else h2q3gSizeAt C (propShare m F f) (k-1)

/-- The query word of request `z` as letter codes over the flat coordinates `Fin sites`. -/
def h2q3gWord {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (e : D.I ≃ Fin (h2QSites x hp)) (z : Fin (h2QReqs x hp)) : ℕ → ℕ :=
  fun j => if h : j < h2QSites x hp then h2QLetter (D.query z (e.symm ⟨j,h⟩)) else 0

/-! ## Sizes, times, caps -/

/-- Division-based recursions (`share`, `tcount`): `F` levels, each one division of `log X` bits. -/
def h2q3gDivTime (X F : ℕ) : ℕ := (F+1)*(Nat.log 2 (X+1)+2)

/-- One row of the family. -/
def h2q3gRowTime (S F T : ℕ) : ℕ := (F+1)*(S+1)*(Nat.log 2 (T+1)+2)

/-- The `rows` loop. -/
def h2q3gRowsTime (S F T : ℕ) : ℕ := (T+1)*(h2q3gRowTime S F T+1)

/-- One `pick`: per partition, one pass over the word and `F` shares. -/
def h2q3gPickTime (S F T : ℕ) : ℕ := (T+1)*((S+1)+(F+1)*h2q3gDivTime S F)

/-- The `units` procedure: `F` shares, `F·(L+2)` floors, the copies to `T` partitions. -/
def h2q3gUnitsTime (m F L T : ℕ) : ℕ :=
  (F+1)*h2q3gDivTime m F+(F+1)*(L+2)*(Nat.log 2 (m+1)+2)+(T+1)*(F+1)*(L+2)

/-- The `plan` procedure. -/
def h2q3gPlanTime (F₀ S n : ℕ) : ℕ :=
  (F₀+1)*h2q3gDivTime S F₀+(F₀+1)*(F₀+1)+Nat.log 2 n+8

/-- Workspace of `row`: two arrays of `S` words per level. -/
def h2q3gRowWs (S F : ℕ) : ℕ := 4*(S+1)*(F+1)+64

/-- Workspace of `pick`. -/
def h2q3gPickWs (F : ℕ) : ℕ := 4*(F+1)+64

/-- Scratch of `plan` (the region `[fr₀+15, fr₀+15+64)`). -/
def h2q3gPlanWs : ℕ := 64

/-- The product of the denominators of `sizes` (bounds the denominators and numerators of all
partial sums, which are `≤ 1`). -/
def h2q3gDen (C : MixCert) : ℕ := (C.g.sizes.map fun q => q.den).prod

/-- The word bound every geometry procedure may assume. -/
abbrev h2q3gW (C : MixCert) (x : OracleInst) : ℕ :=
  polyBound (h2Q3ValK+8*(h2q3gDen C+2)^2+C.g.sizes.length) h2Q3ValK [x.n]

/-- The stage depth need (the recursion of `row`/`share` is `≤ F₀` deep). -/
def h2q3gDepth (F₀ : ℕ) : ℕ := 33+F₀

/-- The word bound of `units`: numerators and denominators of the partial sums of `sizes`. -/
def h2q3gUW (C : MixCert) (m : ℕ) : ℕ :=
  8*((h2q3gDen C+2)^2)*(m+2)

/-- The geometry cells: header, plan record, partition table, pick table, unit table, record,
workspace. Every input: the plan has `T·(nmax+1)^(F(L+1)) ≤ n+S+1`. -/
def h2q3gCells (C : MixCert) (F₀ : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : ℕ :=
  let pl := h2q3gPlan C F₀ x.n (h2QSites x hp)
  15+pl.T*h2QSites x hp+h2QReqs x hp+pl.T*pl.F*(pl.L+2)+4+
    (h2q3gRowWs (h2QSites x hp) pl.F+h2q3gPickWs pl.F+h2q3gPlanWs+64)

/-- The geometry work (the driver's clock is `c·(work+1)`). -/
def h2q3gWork (C : MixCert) (F₀ : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : ℕ :=
  let pl := h2q3gPlan C F₀ x.n (h2QSites x hp)
  h2q3gPlanTime F₀ (h2QSites x hp) x.n+h2q3gRowsTime (h2QSites x hp) pl.F pl.T+
    (h2QReqs x hp+1)*(h2q3gPickTime (h2QSites x hp) pl.F pl.T+1)+
    h2q3gUnitsTime (2*mid x hp) pl.F pl.L pl.T+h2QReqs x hp+h2QSites x hp+8

/-! ## The objects of the geometry stage -/

/-- The objects of `H2Q3DBanked` with the record position `r₀` and its frontier `fr₀`. -/
structure H2Q3GObj (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : Type 1 where
  D : H2ADict x hp
  e : D.I ≃ Fin (h2QSites x hp)
  ra : ℕ
  fra : ℕ
  dsc : ℕ
  r₀ : ℕ
  fr₀ : ℕ

namespace H2Q3GObj

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3GObj x hp)

/-- The `H2Q3DBanked` record of the objects at `r₀`. -/
def Rec (Q : H2MDictReq) (ps : PlanStage) (lim : Limits) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ)
    (live : Set ℤ) : Prop :=
  Seg mem o.r₀ [(o.fr₀ : ℤ),(o.ra : ℤ),(o.dsc : ℤ)] ∧ oracleLightDenseSpan live o.r₀ 3 ∧
  o.fra ≤ o.r₀ ∧ o.r₀+3 ≤ o.fr₀ ∧
  H2ADictAt ps o.D lim hn source plan b hb mem live o.ra o.fra ∧
  H2ADictNat o.D o.e mem live o.dsc o.r₀ ∧ H2ADictCellCap o.D mem o.r₀ ∧
  selectorLowFullFoldCutoff (mid x hp) ≤ o.D.anchor+1 ∧
  (h2Regular Q.N (foldedScratchOracleTask.pars x) → H2MDictPack Q.U Q.Cp Q.Cs Q.η o.D)

end H2Q3GObj

/-- (proved) `H2Q3DBanked` is `Rec` for some objects. -/
theorem h2Q3G_banked_iff {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} :
    H2Q3DBanked Q ps lim x hp hn source plan b hb mem live r fr ↔
      ∃ o : H2Q3GObj x hp, o.r₀ = r ∧ o.fr₀ = fr ∧
        o.Rec Q ps lim hn source plan b hb mem live := by
  constructor
  · rintro ⟨ra,fra,dsc,D,e,h⟩
    exact ⟨⟨D,e,ra,fra,dsc,r,fr⟩,rfl,rfl,h⟩
  · rintro ⟨o,rfl,rfl,h⟩
    exact ⟨o.ra,o.fra,o.dsc,o.D,o.e,h⟩

/-- **The geometry tables** at `geo` (below `fr`), as pure table facts (no `H2MGeom`): the header
`[F,T,L,nmax,partTab,pickTab,unitTab]` holds the plan `h2q3gPlan`; the partition rows are the
members of the explicit family in list order; the pick table holds the first balanced partition
of the query word of each request; the unit table holds the unit blocks. -/
def H2Q3GTabsAt (C : MixCert) (F₀ : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (D : H2ADict x hp) (e : D.I ≃ Fin (h2QSites x hp)) (mem : ℕ → ℤ) (live : Set ℤ)
    (geo fr : ℕ) : Prop :=
  let pl := h2q3gPlan C F₀ x.n (h2QSites x hp)
  ∃ partTab pickTab unitTab : ℕ,
    Seg mem geo [(pl.F : ℤ),(pl.T : ℤ),(pl.L : ℤ),(pl.nmax : ℤ),(partTab : ℤ),(pickTab : ℤ),
      (unitTab : ℤ)] ∧
    oracleLightDenseSpan live geo 7 ∧ geo+7 ≤ fr ∧
    (∀ τ < pl.T, ∀ i < h2QSites x hp,
      mem (partTab+τ*h2QSites x hp+i) = (h2q3gRow pl.F (h2QSites x hp) τ i : ℤ)) ∧
    (∀ z : Fin (h2QReqs x hp), mem (pickTab+z.val) =
      (h2q3gPick (h2QSites x hp) pl.F pl.T
        (fun τ i => h2q3gRow pl.F (h2QSites x hp) τ i) (h2q3gWord D e z) : ℤ)) ∧
    (∀ τ < pl.T, ∀ f < pl.F, ∀ k < pl.L+2,
      mem (unitTab+(τ*pl.F+f)*(pl.L+2)+k) = (h2q3gUnitCell C (2*mid x hp) pl.F f k : ℤ)) ∧
    partTab+pl.T*h2QSites x hp ≤ fr ∧ oracleLightDenseSpan live partTab (pl.T*h2QSites x hp) ∧
    pickTab+h2QReqs x hp ≤ fr ∧ oracleLightDenseSpan live pickTab (h2QReqs x hp) ∧
    unitTab+pl.T*pl.F*(pl.L+2) ≤ fr ∧ oracleLightDenseSpan live unitTab (pl.T*pl.F*(pl.L+2))

/-- The output of the driver at record `r` (`[fr,ra,dsc,geo]`): the old formats carried over
(with the new frontier `r`) and the tables. -/
def H2Q3GRes (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} (o : H2Q3GObj x hp) (lim : Limits) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ) : Prop :=
  ∃ geo : ℕ, Seg mem r [(fr : ℤ),(o.ra : ℤ),(o.dsc : ℤ),(geo : ℤ)] ∧
    oracleLightDenseSpan live r 4 ∧ o.fra ≤ r ∧ r+4 ≤ fr ∧
    H2ADictAt ps o.D lim hn source plan b hb mem live o.ra o.fra ∧
    H2ADictNat o.D o.e mem live o.dsc r ∧ H2ADictCellCap o.D mem r ∧
    selectorLowFullFoldCutoff (mid x hp) ≤ o.D.anchor+1 ∧
    (h2Regular Q.N (foldedScratchOracleTask.pars x) → H2MDictPack Q.U Q.Cp Q.Cs Q.η o.D) ∧
    H2Q3GTabsAt C Q.F o.D o.e mem live geo r

/-! ## Linking -/

/-- Entry addresses of the geometry procedures. -/
structure H2Q3GAddr where
  div : ℕ
  fcap : ℕ
  share : ℕ
  tcount : ℕ
  plan : ℕ
  row : ℕ
  rows : ℕ
  pick : ℕ
  units : ℕ
  driver : ℕ

/-- A relocatable part of the geometry library (as `H2Q3KPart`). -/
structure H2Q3GPart (m : ℕ) (own : H2Q3GAddr → Fin m → ℕ)
    (Need Give : H2Q3GAddr → Program → Prop) where
  lib : H2Q3GAddr → Program
  len : ℕ
  hlen : ∀ A, (lib A).length = len
  ent : Fin m → ℕ
  spec : ∀ (A : H2Q3GAddr) (P : Program) (base : ℕ), (∀ i, own A i = base+ent i) →
    Installed P base (lib A) → Need A P → Give A P

/-! ## Specifications of the procedures -/

/-- (G0) The division procedure is installed at `A.div` (`h2q3bDiv_imeets` is its contract). -/
def H2Q3GDivSpec (A : H2Q3GAddr) (P : Program) : Prop := P[A.div]? = some h2q3sDivBody

/-- (G1) `fcap(n) = ⌊log₂ log₂ n⌋`: two counting loops (`log₂ n` by doubling, then of that).
Clock `c·(log₂ n+1)`; words `≤ 2n+2` (the doubling). Covers `n = 0, 1`. -/
def H2Q3GFcapSpec (c : ℕ) (A : H2Q3GAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d n : ℕ) (μ : ℕ → ℤ) (live : Set ℤ), Std lim → d+2 ≤ lim.depth →
    ((2*n+2 : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.fcap d [(n : ℤ)] μ live (c*(Nat.log 2 n+1))
      (fun ret μ' r' => ret = (h2q3gFcap n : ℤ) ∧ μ' = μ ∧ r' = live)

/-- (G2) `share(X,F,f) = propShare X F f` (any `F`, `f`): the recursion of `propShare` with one
`div` per level (`N = X·(F/2) < F·2^{bits X+1}`). Depth `≤ F` levels. -/
def H2Q3GShareSpec (c : ℕ) (A : H2Q3GAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d X F f : ℕ) (μ : ℕ → ℤ) (live : Set ℤ), Std lim → d+4+F ≤ lim.depth →
    ((8*(X+1)*(F+1) : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.share d [(X : ℤ),(F : ℤ),(f : ℤ)] μ live (c*h2q3gDivTime X F)
      (fun ret μ' r' => ret = (propShare X F f : ℤ) ∧ μ' = μ ∧ r' = live)

/-- (G3) `tcount(S,F,B) = min B |balFam F (finRange S)|` by the saturating recursion
`T(n,F) = max 1 n·T(⌊n⌊F/2⌋/F⌋,F/2)·T(n-⌊n⌊F/2⌋/F⌋,F-F/2)` (`T(·,0)=0`, `T(·,1)=1`; every
factor is capped at `B` first, so words stay `≤ (B+1)^3`). Needs the length formula (a math
fact of the stub). -/
def H2Q3GTcountSpec (c : ℕ) (A : H2Q3GAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d S F B : ℕ) (μ : ℕ → ℤ) (live : Set ℤ), Std lim → d+4+F ≤ lim.depth →
    (((B+1)^3+8*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.tcount d [(S : ℤ),(F : ℤ),(B : ℤ)] μ live (c*h2q3gDivTime S F)
      (fun ret μ' r' => ret = (min B (h2q3gFam F S).length : ℤ) ∧ μ' = μ ∧ r' = live)

/-- (G4) `plan(r₀, out, w)`: reads `S = sites`, `R = reqs`, `m = 2·mid` and `n` from the pass
context of the record (`mid` by the `clog₄` loop of the words stage; `R = len·runs` by
`runs = 2(M+k)+1`; all `≤ n^{O(1)}` by the guard), then writes at `out` the eight cells
`[S, R, m, n, F, T, L, nmax]` of `h2q3gPlan C F₀ n S`, where `F₀ = Q.F` is a literal:
`Fe` from `fcap`, `T = tcount(S,Fe,n+S+2)` (saturated; if it saturates the cap fails), `nmax` by
`F` calls of `share`, the cap `T·(nmax+1)^{Fe(L+1)} ≤ n+S+1` by saturating multiplications
(`Fe·(L+1) ≤ F₀·|sizes|` iterations), and the fallback. Scratch `[w, w+64)`. -/
def H2Q3GPlanSpec (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3GAddr)
    (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (o : H2Q3GObj x hp) (out w : ℕ),
    o.Rec Q ps lim hn source plan b hb mem live → Std lim → d+h2q3gDepth Q.F ≤ lim.depth+1 →
    o.fr₀ ≤ out → out+8 ≤ w → w+h2q3gPlanWs ≤ lim.space → ((h2q3gW C x : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.plan d [(o.r₀ : ℤ),(out : ℤ),(w : ℤ)] mem live
      (c*h2q3gPlanTime Q.F (h2QSites x hp) x.n)
      (fun _ μ' r' => SameOn (fun y => (y < out ∨ out+8 ≤ y) ∧ (y < w ∨ w+h2q3gPlanWs ≤ y)) mem μ' ∧
        live ⊆ r' ∧ oracleLightDenseSpan r' out 8 ∧
        Seg μ' out [(h2QSites x hp : ℤ),(h2QReqs x hp : ℤ),((2*mid x hp : ℕ) : ℤ),(x.n : ℤ),
          ((h2q3gPlan C Q.F x.n (h2QSites x hp)).F : ℤ),((h2q3gPlan C Q.F x.n (h2QSites x hp)).T : ℤ),
          ((h2q3gPlan C Q.F x.n (h2QSites x hp)).L : ℤ),
          ((h2q3gPlan C Q.F x.n (h2QSites x hp)).nmax : ℤ)])

/-- (G5) `row(S,F,τ,out,w)`: `out+i ↦ h2q3gRow F S τ i` for `i < S`, for `τ < |balFam F (finRange S)|`.
Algorithm: the digits of `τ` in the mixed radix of `balFam` (`s`, then the index in the window
family, then in the rest; the radices `max 1 n`, `T(w,F/2)`, `T(n-w,F-F/2)` by the `tcount`
recursion without saturation, `T ≤` word by the hypothesis) are peeled by `div`; each level
rotates the current site list by `s` (arrays in the workspace), assigns the window `take w` units
`< F/2` and recurses on the window and on the rest with `F/2`, `F-F/2` and offset `F/2`.
Workspace `[w, w+RowWs)`, depth `≤ F` levels. Covers `S = 0` (no cell written) and `F = 1`. -/
def H2Q3GRowSpec (c : ℕ) (A : H2Q3GAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d S F τ out w : ℕ) (μ : ℕ → ℤ) (live : Set ℤ), Std lim →
    d+8+F ≤ lim.depth → 1 ≤ F → τ < (h2q3gFam F S).length →
    ((8*((h2q3gFam F S).length+1)*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word →
    out+S ≤ w → w+h2q3gRowWs S F ≤ lim.space →
    IMeets lim P A.row d [(S : ℤ),(F : ℤ),(τ : ℤ),(out : ℤ),(w : ℤ)] μ live
      (c*h2q3gRowTime S F (h2q3gFam F S).length)
      (fun _ μ' r' => SameOn (fun y => (y < out ∨ out+S ≤ y) ∧ (y < w ∨ w+h2q3gRowWs S F ≤ y)) μ μ' ∧
        live ⊆ r' ∧ oracleLightDenseSpan r' out S ∧
        ∀ i < S, μ' (out+i) = (h2q3gRow F S τ i : ℤ))

/-- (G6) `rows(S,F,T,out,w)` with `T = |balFam F (finRange S)|`: `out+τ·S+i ↦ h2q3gRow F S τ i`
for `τ < T`, `i < S` (the row offset `τ·S` by an accumulator). Workspace `[w, w+RowWs)`. -/
def H2Q3GRowsSpec (c : ℕ) (A : H2Q3GAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d S F T out w : ℕ) (μ : ℕ → ℤ) (live : Set ℤ), Std lim →
    d+10+F ≤ lim.depth → 1 ≤ F → T = (h2q3gFam F S).length →
    ((8*(T+1)*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word →
    out+T*S ≤ w → w+h2q3gRowWs S F ≤ lim.space →
    IMeets lim P A.rows d [(S : ℤ),(F : ℤ),(T : ℤ),(out : ℤ),(w : ℤ)] μ live
      (c*h2q3gRowsTime S F T)
      (fun _ μ' r' => SameOn (fun y => (y < out ∨ out+T*S ≤ y) ∧ (y < w ∨ w+h2q3gRowWs S F ≤ y))
          μ μ' ∧
        live ⊆ r' ∧ oracleLightDenseSpan r' out (T*S) ∧
        ∀ τ < T, ∀ i < S, μ' (out+τ*S+i) = (h2q3gRow F S τ i : ℤ))

/-- (G7) `pick(S,F,T,part,wp,w)`: the first partition `τ < T` of the table at `part` (row `τ` at
`part+τ·S`, entries `< F`) that exactly balances the word at `wp` (`S` cells; `h2q3gBal`), else
`0`. Per partition: zero `F` counters, one pass over the word (count the private letters `0` per
unit and in total), then compare the `F` counters with `share(priv,F,f)` (`priv ≤ S`). Workspace
`[w, w+PickWs)`. Covers `T = 0` (returns `0`). -/
def H2Q3GPickSpec (c : ℕ) (A : H2Q3GAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d S F T part wp w : ℕ) (μ : ℕ → ℤ) (live : Set ℤ), Std lim →
    d+8+F ≤ lim.depth → 1 ≤ F →
    ((8*(T+1)*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word →
    (∀ τ < T, ∀ i < S, 0 ≤ μ (part+τ*S+i) ∧ μ (part+τ*S+i) < F) →
    oracleLightDenseSpan live part (T*S) → oracleLightDenseSpan live wp S →
    Apart part (T*S) w (h2q3gPickWs F) → Apart wp S w (h2q3gPickWs F) →
    part+T*S ≤ lim.space → wp+S ≤ lim.space →
    w+h2q3gPickWs F ≤ lim.space →
    IMeets lim P A.pick d [(S : ℤ),(F : ℤ),(T : ℤ),(part : ℤ),(wp : ℤ),(w : ℤ)] μ live
      (c*h2q3gPickTime S F T)
      (fun ret μ' r' => SameOn (fun y => y < w ∨ w+h2q3gPickWs F ≤ y) μ μ' ∧ live ⊆ r' ∧
        ret = (h2q3gPick S F T (fun τ i => (μ (part+τ*S+i)).toNat) (fun j => (μ (wp+j)).toNat) : ℤ))

/-- (G8) `units(m,F,L,T,out)`: block `(τ,f)` at `out+(τ·F+f)·(L+2)` holds
`h2q3gUnitCell C m F f k`, `k < L+2` (`h = share(m,F,f)` once per unit, `sizes t = (num_t·h)/den_t`
with the literal reduced numerator and denominator of `Σ take t sizes` by `div`, then copied to the
`T` partitions). Covers `T = 0`. -/
def H2Q3GUnitsSpec (C : MixCert) (c : ℕ) (A : H2Q3GAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d m F L T out : ℕ) (μ : ℕ → ℤ) (live : Set ℤ), Std lim →
    d+8+F ≤ lim.depth → 1 ≤ F → L+1 ≤ C.g.sizes.length →
    ((h2q3gUW C m+8*(m+1)*(F+1)+8*(T+1)*(F+1)*(L+2) : ℕ) : ℤ) ≤ lim.word →
    out+T*F*(L+2) ≤ lim.space →
    IMeets lim P A.units d [(m : ℤ),(F : ℤ),(L : ℤ),(T : ℤ),(out : ℤ)] μ live
      (c*h2q3gUnitsTime m F L T)
      (fun _ μ' r' => SameOn (fun y => y < out ∨ out+T*F*(L+2) ≤ y) μ μ' ∧ live ⊆ r' ∧
        oracleLightDenseSpan r' out (T*F*(L+2)) ∧
        ∀ τ < T, ∀ f < F, ∀ k < L+2, μ' (out+(τ*F+f)*(L+2)+k) = (h2q3gUnitCell C m F f k : ℤ))

/-- (G9) **The stage body** at `driver`, on the record `o` (layout and algorithm of the module
doc). Cells below `fr₀` are unchanged. Time `c·(h2q3gWork+1)`. Obligations: the table facts
`H2Q3GTabsAt` from the four callee contracts (`pl` gives `S,R,m,n`; the pick table by the loop,
`qwTab` read from `dsc`; the letters at `qwTab+z·S+j` are `h2QLetter (D.query z (e.symm j))` by
`H2ADictNat`; the pick spec's row hypotheses from the rows contract, entries `< F` by
`h2q3gRow` of `balFam`); the old formats by frame (`H2ADictAt.frame`, `H2ADictNat.frame` with the
frontier raised, the cell cap); the words `≤ h2q3gW`. -/
def H2Q3GDriverSpec (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3GAddr)
    (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (o : H2Q3GObj x hp),
    o.Rec Q ps lim hn source plan b hb mem live → Std lim → d+h2q3gDepth Q.F ≤ lim.depth →
    o.fr₀+h2q3gCells C Q.F x hp ≤ lim.space → ((h2q3gW C x : ℕ) : ℤ) ≤ lim.word →
    ∃ body, P[A.driver]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' : ℕ),
        t ≤ c*(h2q3gWork C Q.F x hp+1) ∧
        OracleNativeInitializedExec lim P d body ⟨frame [(b : ℤ),(o.r₀ : ℤ),(o.fr₀ : ℤ)],mem⟩ out t
          live live' ∧
        out.loc 0 = (r' : ℤ) ∧ o.fr₀ ≤ r' ∧ r'+4 ≤ o.fr₀+h2q3gCells C Q.F x hp ∧
        out.mem r' = ((r'+4 : ℕ) : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < o.fr₀, out.mem z = mem z) ∧
        H2Q3GRes C Q ps o lim hn source plan b hb out.mem live' r' (r'+4)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomParts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' `geom`: the parts (stubs)

One theorem per procedure of the kit (`FrontierH2_Q3_DictGeomFmt`: reference definitions, layout,
call graph, specs), plus the math parts. The assembly in `FrontierH2_Q3_DictGeom` is proved.

| part | size | notes |
|---|---|---|
| `h2q3g_p0_div` | S (proved) | `[h2q3sDivBody]` |
| `h2q3g_p1_fcap` | S | two counting loops |
| `h2q3g_p2_share` | M | `propShare` recursion |
| `h2q3g_p3_tcount` | M | saturating `|balFam|`; needs the length formula |
| `h2q3g_p4_plan` | M | context reads, cap test, fallback |
| `h2q3g_p5_row` | L | row `τ` of `balFam` by mixed-radix digits and array rotation |
| `h2q3g_p6_rows` | S | loop |
| `h2q3g_p7_pick` | M | first balanced partition of one word |
| `h2q3g_p8_units` | M | unit blocks |
| `h2q3g_p9_driver` | M | stage body |
| `h2Q3G_geom_ex` | L math | `G` from the tables: `anch`, `H2MGeoCap` |
| `h2Q3G_regular` | M math | `F = Q.F`, `Sized`, `Nh`, `UnitMatches` |
| `h2Q3G_sites_pos` | S math | `0 < sites` (else `F ≥ 1, F ≤ sites` is unsatisfiable) |
| `h2Q3G_caps` | M math | cells, work, word on every input |
| `h2Q3G_cost` | M math | regular-set work `≤ K·(env+1)` |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-! ## Native parts -/

theorem h2q3g_p0_div : Nonempty (H2Q3GPart 1 (fun A _ => A.div) (fun _ _ => True) H2Q3GDivSpec) := by
  sorry

/-- (G1, S) -/
theorem h2q3g_p1_fcap : ∃ c : ℕ,
    Nonempty (H2Q3GPart 1 (fun A _ => A.fcap) (fun A P => H2Q3GDivSpec A P) (H2Q3GFcapSpec c)) := by
  sorry

/-- (G2, M) -/
theorem h2q3g_p2_share : ∃ c : ℕ,
    Nonempty (H2Q3GPart 1 (fun A _ => A.share) (fun A P => H2Q3GDivSpec A P) (H2Q3GShareSpec c)) := by
  sorry

/-- (G3, M) -/
theorem h2q3g_p3_tcount : ∃ c : ℕ,
    Nonempty (H2Q3GPart 1 (fun A _ => A.tcount) (fun A P => H2Q3GDivSpec A P)
      (H2Q3GTcountSpec c)) := by
  sorry

/-- (G4, M) -/
theorem h2q3g_p4_plan (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (cf cs ct : ℕ) : ∃ c : ℕ,
    Nonempty (H2Q3GPart 1 (fun A _ => A.plan)
      (fun A P => H2Q3GFcapSpec cf A P ∧ H2Q3GShareSpec cs A P ∧ H2Q3GTcountSpec ct A P)
      (H2Q3GPlanSpec C Q ps c)) := by
  sorry

/-- (G5, L) -/
theorem h2q3g_p5_row : ∃ c : ℕ,
    Nonempty (H2Q3GPart 1 (fun A _ => A.row) (fun A P => H2Q3GDivSpec A P) (H2Q3GRowSpec c)) := by
  sorry

/-- (G6, S) -/
theorem h2q3g_p6_rows (cr : ℕ) : ∃ c : ℕ,
    Nonempty (H2Q3GPart 1 (fun A _ => A.rows) (fun A P => H2Q3GRowSpec cr A P)
      (H2Q3GRowsSpec c)) := by
  sorry

/-- (G7, M) -/
theorem h2q3g_p7_pick (cs : ℕ) : ∃ c : ℕ,
    Nonempty (H2Q3GPart 1 (fun A _ => A.pick) (fun A P => H2Q3GShareSpec cs A P)
      (H2Q3GPickSpec c)) := by
  sorry

/-- (G8, M) -/
theorem h2q3g_p8_units (C : MixCert) (cs : ℕ) : ∃ c : ℕ,
    Nonempty (H2Q3GPart 1 (fun A _ => A.units)
      (fun A P => H2Q3GShareSpec cs A P ∧ H2Q3GDivSpec A P) (H2Q3GUnitsSpec C c)) := by
  sorry

/-- (G9, M) -/
theorem h2q3g_p9_driver (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (cp cw ck cu : ℕ) :
    ∃ c : ℕ, Nonempty (H2Q3GPart 1 (fun A _ => A.driver)
      (fun A P => H2Q3GPlanSpec C Q ps cp A P ∧ H2Q3GRowsSpec cw A P ∧ H2Q3GPickSpec ck A P ∧
        H2Q3GUnitsSpec C cu A P)
      (H2Q3GDriverSpec C Q ps c)) := by
  sorry

/-! ## Math parts -/

/-- (math L) **The geometry from the tables.** For every input, the tables of `H2Q3GTabsAt` give an
explicit `H2MGeom` pinned to them (`H2MGeomAt`) with `anch` and the size cap `H2MGeoCap`.
Sketch: `fam τ` has units `U f = ⟨n_f, h_f, L, sizes, …⟩` with `n_f = propShare S F f`
(`balFam_sizes`), `h_f = propShare (2·mid) F f`, `sizes t = ⌊(Σ take t)·h_f⌋`
(`h_f ≤ n_f` by monotonicity of `propShare`; `hsize` since the partial sums are `≤ 1`);
`qword`/`bw` restrict a word to the unit sites of row `τ`; `pick` is `h2q3gPick`, balanced by
`balFam_balanced` because every query has exactly `2·mid` private sites
(`h2Q3K_queryCounts`, from `H2ADictAt`); `anch` is `GlobalInc`: every unit fits (the catalog
covers every `h_f`-subset, `buildNestedMaskCatalog_spec`, for **any** sizes) and the profile sum
is the anchor. `H2MGeoCap` is the plan's cap test (`h2q3gPlan`); the fallback `(1,1,0,S)` has
`1·(S+1)^1 ≤ n+S+1`. `F ≤ sites` by `h2Q3G_sites_pos`. -/
theorem h2Q3G_geom_ex (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (o : H2Q3GObj x hp) (hc : o.D.AnchorsCapped) (geo r : ℕ)
    (hAt : H2ADictAt ps o.D lim hn source plan b hb mem live o.ra o.fra)
    (hT : H2Q3GTabsAt C Q.F o.D o.e mem live geo r) (hS : 0 < h2QSites x hp) :
    ∃ (F T : ℕ) (G : H2MGeom o.D hc F T), 0 < F ∧
      F = (h2q3gPlan C Q.F x.n (h2QSites x hp)).F ∧ H2MGeomAt G o.e mem live geo r ∧
      H2MGeoCap C G := by
  sorry

/-- (math M) **Regular-set facts.** For `N ≥ N₀` and `h2Regular N pars`: `Fcap n ≥ F₀`,
`F₀ ≤ sites`, the cap test passes (`T ≤ sites^{F-1}`, `nmax ≤ 11·mass+2`, `polylog(n) ≤ n`), so
the plan is the candidate with `F = Q.F`; `mass = Σ h_f = 2·mid` (`Sized`); `h_f ≥ Nh` since
`2·mid/F → ∞`; `UnitMatches`: `L+1 = |sizes|`, the size formula by definition,
`|n_f - c·h_f| ≤ 2` from `sites = 2(mid+outer)` and `outer = ⌈10.107 mid⌉ - mid`, `h_f` within
`1` of each other (`propShare`), and `|anchor - v·mass| ≤ 2` from the bracket `cutoff-1 ≤ anchor ≤ cutoff` (`H2ADictAt` and the
lower bound of `H2Q3DBanked`), `cutoff = ⌊2M·V⌋+1` and `C.hvq : C.g.v = V`. -/
theorem h2Q3G_regular (C : MixCert) (Q : H2MDictReq) (hF : 0 < Q.F) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
    ∀ (ps : PlanStage) {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (o : H2Q3GObj x hp) (hc : o.D.AnchorsCapped) (geo r : ℕ)
    {F T : ℕ} (G : H2MGeom o.D hc F T),
    H2ADictAt ps o.D lim hn source plan b hb mem live o.ra o.fra → H2ADictLoose o.D →
    H2Q3GTabsAt C Q.F o.D o.e mem live geo r → H2MGeomAt G o.e mem live geo r →
    F = (h2q3gPlan C Q.F x.n (h2QSites x hp)).F →
    h2Regular N (foldedScratchOracleTask.pars x) →
    H2MDictPack Q.U Q.Cp Q.Cs Q.η o.D → selectorLowFullFoldCutoff (mid x hp) ≤ o.D.anchor+1 →
    F = Q.F ∧ G.Sized ∧ (∀ τ f, Q.Nh ≤ ((G.fam τ).U f).h) ∧
      (∀ τ, UnitMatches C (G.fam τ) o.D.anchor) ∧ H2MDictPack Q.U Q.Cp Q.Cs Q.η o.D := by
  sorry

/-- (math S) The dictionary has coordinates. `H2QCtxOk` gives the guard `(s·p)^4 ≤ n` and the
window `mid ≥ 1` (so `sites = 2(mid+outer) ≥ 2`). -/
theorem h2Q3G_sites_pos (Q : H2MDictReq) (ps : PlanStage) {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
    (o : H2Q3GObj x hp) (h : o.Rec Q ps lim hn source plan b hb mem live) :
    0 < h2QSites x hp := by
  sorry

/-- (math M) **Every-input caps.** From the guard: `S = O(log n)`, `R = len·runs ≤ n^{O(1)}`, the
cap test gives `T ≤ n+S+1`, `F ≤ S`, `L+2 ≤ |sizes|+1`; hence the cells, the work and the word
bound `h2q3gW` are `≤ polyBound s k pars`. -/
theorem h2Q3G_caps (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) : ∃ s k : ℕ,
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3GObj x hp), o.Rec Q ps lim hn source plan b hb mem live →
      h2q3gCells C Q.F x hp ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2q3gWork C Q.F x hp ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2q3gW C x ≤ polyBound s k (foldedScratchOracleTask.pars x) := by
  sorry

/-- (math M) **Regular-set cost.** `plan time + rows + R·pick + units ≤ K·(h2Env+1)`: the plan
is the candidate (`T·nmax^… ≤ polylog`), so every term is `polylog(n)·R` and
`R = len·runs ≤ env/polylog` (as for the bank fill, `h2Q3K_fillCost`). The regular set already
gives the guard `(s·p)^4 ≤ n` (`s = fullFoldWitnessBlock n`, `p ≤ n^{0.0893}`), so no memory is
involved and `N₀` does not depend on the instance. -/
theorem h2Q3G_cost (C : MixCert) (F₀ : ℕ) : ∃ K₁ N₀ : ℕ,
    ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p),
      h2Regular N₀ (foldedScratchOracleTask.pars x) →
      h2q3gWork C F₀ x hp ≤ K₁*(h2Env (foldedScratchOracleTask.pars x)+1) := by
  sorry

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeom` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' `geom`: the kit, the stage and the composition

* `H2Q3GKit`: the ten parts with their clock constants, linked into one library. `driver_spec`
  (proved) gives the driver contract for the linked library.
* `h2Q3G_post` (proved from `h2Q3G_geom_ex`, `h2Q3G_regular`): the driver output `H2Q3GRes` gives
  `H2ADicted'`.
* `h2Q3GStage` (proved): the stage from the kit, the regular-set cost and the caps.
* `frontierH2Q3D_geom_of_parts : type_of% @frontierH2Q3D_geom`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-! ## The kit -/

/-- All geometry parts with their constants. -/
structure H2Q3GKit (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) where
  cf : ℕ
  cs : ℕ
  ct : ℕ
  cp : ℕ
  cr : ℕ
  cw : ℕ
  ck : ℕ
  cu : ℕ
  cd : ℕ
  X0 : H2Q3GPart 1 (fun A _ => A.div) (fun _ _ => True) H2Q3GDivSpec
  X1 : H2Q3GPart 1 (fun A _ => A.fcap) (fun A P => H2Q3GDivSpec A P) (H2Q3GFcapSpec cf)
  X2 : H2Q3GPart 1 (fun A _ => A.share) (fun A P => H2Q3GDivSpec A P) (H2Q3GShareSpec cs)
  X3 : H2Q3GPart 1 (fun A _ => A.tcount) (fun A P => H2Q3GDivSpec A P) (H2Q3GTcountSpec ct)
  X4 : H2Q3GPart 1 (fun A _ => A.plan)
    (fun A P => H2Q3GFcapSpec cf A P ∧ H2Q3GShareSpec cs A P ∧ H2Q3GTcountSpec ct A P)
    (H2Q3GPlanSpec C Q ps cp)
  X5 : H2Q3GPart 1 (fun A _ => A.row) (fun A P => H2Q3GDivSpec A P) (H2Q3GRowSpec cr)
  X6 : H2Q3GPart 1 (fun A _ => A.rows) (fun A P => H2Q3GRowSpec cr A P) (H2Q3GRowsSpec cw)
  X7 : H2Q3GPart 1 (fun A _ => A.pick) (fun A P => H2Q3GShareSpec cs A P) (H2Q3GPickSpec ck)
  X8 : H2Q3GPart 1 (fun A _ => A.units) (fun A P => H2Q3GShareSpec cs A P ∧ H2Q3GDivSpec A P)
    (H2Q3GUnitsSpec C cu)
  X9 : H2Q3GPart 1 (fun A _ => A.driver)
    (fun A P => H2Q3GPlanSpec C Q ps cp A P ∧ H2Q3GRowsSpec cw A P ∧ H2Q3GPickSpec ck A P ∧
      H2Q3GUnitsSpec C cu A P)
    (H2Q3GDriverSpec C Q ps cd)

/-- (proved) The kit from the parts. -/
theorem h2Q3G_kit (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) : Nonempty (H2Q3GKit C Q ps) := by
  obtain ⟨X0⟩ := h2q3g_p0_div
  obtain ⟨cf, ⟨X1⟩⟩ := h2q3g_p1_fcap
  obtain ⟨cs, ⟨X2⟩⟩ := h2q3g_p2_share
  obtain ⟨ct, ⟨X3⟩⟩ := h2q3g_p3_tcount
  obtain ⟨cp, ⟨X4⟩⟩ := h2q3g_p4_plan C Q ps cf cs ct
  obtain ⟨cr, ⟨X5⟩⟩ := h2q3g_p5_row
  obtain ⟨cw, ⟨X6⟩⟩ := h2q3g_p6_rows cr
  obtain ⟨ck, ⟨X7⟩⟩ := h2q3g_p7_pick cs
  obtain ⟨cu, ⟨X8⟩⟩ := h2q3g_p8_units C cs
  obtain ⟨cd, ⟨X9⟩⟩ := h2q3g_p9_driver C Q ps cp cw ck cu
  exact ⟨⟨cf,cs,ct,cp,cr,cw,ck,cu,cd,X0,X1,X2,X3,X4,X5,X6,X7,X8,X9⟩⟩

namespace H2Q3GKit

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} (K : H2Q3GKit C Q ps)

/-- Slot offsets of the ten libraries. -/
def o1 : ℕ := K.X0.len
def o2 : ℕ := K.o1+K.X1.len
def o3 : ℕ := K.o2+K.X2.len
def o4 : ℕ := K.o3+K.X3.len
def o5 : ℕ := K.o4+K.X4.len
def o6 : ℕ := K.o5+K.X5.len
def o7 : ℕ := K.o6+K.X6.len
def o8 : ℕ := K.o7+K.X7.len
def o9 : ℕ := K.o8+K.X8.len

/-- The address record of the library at `base`. -/
def addr (base : ℕ) : H2Q3GAddr where
  div := base+K.X0.ent 0
  fcap := base+K.o1+K.X1.ent 0
  share := base+K.o2+K.X2.ent 0
  tcount := base+K.o3+K.X3.ent 0
  plan := base+K.o4+K.X4.ent 0
  row := base+K.o5+K.X5.ent 0
  rows := base+K.o6+K.X6.ent 0
  pick := base+K.o7+K.X7.ent 0
  units := base+K.o8+K.X8.ent 0
  driver := base+K.o9+K.X9.ent 0

/-- The linked library at `base`. -/
def lib (base : ℕ) : Program :=
  K.X0.lib (K.addr base) ++ (K.X1.lib (K.addr base) ++ (K.X2.lib (K.addr base) ++
    (K.X3.lib (K.addr base) ++ (K.X4.lib (K.addr base) ++ (K.X5.lib (K.addr base) ++
    (K.X6.lib (K.addr base) ++ (K.X7.lib (K.addr base) ++ (K.X8.lib (K.addr base) ++
    K.X9.lib (K.addr base)))))))))

/-- (proved) The linked library meets the driver specification. -/
theorem driver_spec {P : Program} {base : ℕ} (h : Installed P base (K.lib base)) :
    H2Q3GDriverSpec C Q ps K.cd (K.addr base) P := by
  set A := K.addr base with hA
  unfold lib at h
  obtain ⟨h0, h⟩ := h2Q3S_installed_append h
  obtain ⟨h1, h⟩ := h2Q3S_installed_append h
  obtain ⟨h2, h⟩ := h2Q3S_installed_append h
  obtain ⟨h3, h⟩ := h2Q3S_installed_append h
  obtain ⟨h4, h⟩ := h2Q3S_installed_append h
  obtain ⟨h5, h⟩ := h2Q3S_installed_append h
  obtain ⟨h6, h⟩ := h2Q3S_installed_append h
  obtain ⟨h7, h⟩ := h2Q3S_installed_append h
  obtain ⟨h8, h9⟩ := h2Q3S_installed_append h
  simp only [K.X0.hlen, K.X1.hlen, K.X2.hlen, K.X3.hlen, K.X4.hlen, K.X5.hlen, K.X6.hlen,
    K.X7.hlen, K.X8.hlen] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  have g0 : H2Q3GDivSpec A P := K.X0.spec A P base (fun i => by fin_cases i; rfl) h0 trivial
  have g1 : H2Q3GFcapSpec K.cf A P := K.X1.spec A P (base+K.o1) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o1]) h1) g0
  have g2 : H2Q3GShareSpec K.cs A P := K.X2.spec A P (base+K.o2) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o1, o2]; omega) h2) g0
  have g3 : H2Q3GTcountSpec K.ct A P := K.X3.spec A P (base+K.o3) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o1, o2, o3]; omega) h3) g0
  have g4 : H2Q3GPlanSpec C Q ps K.cp A P := K.X4.spec A P (base+K.o4)
    (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o1, o2, o3, o4]; omega) h4) ⟨g1, g2, g3⟩
  have g5 : H2Q3GRowSpec K.cr A P := K.X5.spec A P (base+K.o5) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o1, o2, o3, o4, o5]; omega) h5) g0
  have g6 : H2Q3GRowsSpec K.cw A P := K.X6.spec A P (base+K.o6) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o1, o2, o3, o4, o5, o6]; omega) h6) g5
  have g7 : H2Q3GPickSpec K.ck A P := K.X7.spec A P (base+K.o7) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o1, o2, o3, o4, o5, o6, o7]; omega) h7) g2
  have g8 : H2Q3GUnitsSpec C K.cu A P := K.X8.spec A P (base+K.o8) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o1, o2, o3, o4, o5, o6, o7, o8]; omega) h8) ⟨g2, g0⟩
  exact K.X9.spec A P (base+K.o9) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o1, o2, o3, o4, o5, o6, o7, o8, o9]; omega) h9)
    ⟨g4, g6, g7, g8⟩

end H2Q3GKit

/-! ## The output format gives `H2ADicted'` -/

/-- (proved from `h2Q3G_geom_ex` and `h2Q3G_regular`) The driver output is the a2 postcondition. -/
theorem h2Q3G_post (C : MixCert) (Q : H2MDictReq) (hF : 0 < Q.F) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
    ∀ (ps : PlanStage) (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3GObj x hp) (r fr : ℕ), 0 < h2QSites x hp →
      H2Q3GRes C { Q with N := N } ps o lim hn source plan b hb mem live r fr →
      H2ADicted' C { Q with N := N } ps lim x hp hn source plan b hb mem live r fr := by
  obtain ⟨N₀, hN⟩ := h2Q3G_regular C Q hF
  refine ⟨N₀, fun N hN0 ps lim x _ hp hn source plan b hb mem live o r fr hS hRes => ?_⟩
  obtain ⟨geo, hSeg, hd, hfr, hrf, hAt, hNat, hCell, hLo, hPack, hT⟩ := hRes
  have hc : o.D.AnchorsCapped := by
    unfold H2ADictAt at hAt
    obtain ⟨ctx, -, -, -, -, -, -, -, -, -, hc, -⟩ := hAt
    exact hc
  obtain ⟨F, T, G, hF0, hFe, hGeo, hCap⟩ :=
    h2Q3G_geom_ex C { Q with N := N } ps hn source plan b hb mem live o hc geo r hAt hT hS
  refine ⟨o.D, hc, F, T, G, hF0, ⟨o.ra, o.fra, o.dsc, geo, o.e, hSeg, hd, hfr, hrf, hAt, hNat, hGeo⟩,
    hCap, hCell, fun hR => ?_⟩
  exact hN N hN0 ps hn source plan b hb mem live o hc geo r G hAt hNat.loose hT hGeo hFe hR (hPack hR) hLo

/-! ## The stage -/

theorem h2q3g_depth_le (F₀ s k : ℕ) (pars : List ℕ) :
    h2q3gDepth F₀ ≤ polyBound (s+7+h2q3gDepth F₀) k pars := by
  have h1 := h2Q3S_polyBound_ge (s+7+h2q3gDepth F₀) k pars
  have h2 : h2q3gDepth F₀ < 2^(h2q3gDepth F₀) := Nat.lt_two_pow_self
  have h3 : 2^(h2q3gDepth F₀) ≤ 2^(s+7+h2q3gDepth F₀) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

set_option maxHeartbeats 4000000 in
/-- (proved) The stage from the kit, the regular-set cost, the caps and the output conversion. -/
def h2Q3GStage (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (K : H2Q3GKit C Q ps)
    (K₁ N s k : ℕ)
    (hcost : ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p),
      h2Regular N (foldedScratchOracleTask.pars x) →
      h2q3gWork C Q.F x hp ≤ K₁*(h2Env (foldedScratchOracleTask.pars x)+1))
    (hcap : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3GObj x hp), o.Rec Q ps lim hn source plan b hb mem live →
      h2q3gCells C Q.F x hp ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2q3gWork C Q.F x hp ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2q3gW C x ≤ polyBound s k (foldedScratchOracleTask.pars x))
    (hsites : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3GObj x hp), o.Rec Q ps lim hn source plan b hb mem live → 0 < h2QSites x hp)
    (hpost : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3GObj x hp) (r fr : ℕ), 0 < h2QSites x hp →
      H2Q3GRes C Q ps o lim hn source plan b hb mem live r fr →
      H2ADicted' C Q ps lim x hp hn source plan b hb mem live r fr) :
    H2QStage (H2Q3DBanked Q ps) (H2ADicted' C Q ps) where
  lib := K.lib
  entry := K.o9+K.X9.ent 0
  K := K.cd*(K₁+1)
  N := N
  g pars := K.cd*(polyBound s k pars+1)
  need pars := ⟨polyBound (s+7+h2q3gDepth Q.F) k pars, polyBound (s+7+h2q3gDepth Q.F) k pars,
    h2q3gDepth Q.F⟩
  need_poly := ⟨s+7+h2q3gDepth Q.F, k, fun pars => ⟨le_rfl, le_rfl, h2q3g_depth_le Q.F s k pars⟩⟩
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨o, rfl, rfl, hRec⟩ := h2Q3G_banked_iff.mp hPre
    obtain ⟨hCl, hWk, hKW⟩ := hcap lim x hp hn source plan b hb mem live o hRec
    have hS := hsites lim x hp hn source plan b hb mem live o hRec
    have hW := hNeed.word
    have hC := hNeed.cells
    have hSp := hNeed.space
    have hD := hNeed.depth
    simp only at hW hC hD
    set pars := foldedScratchOracleTask.pars x with hpars
    have hle : polyBound s k pars ≤ polyBound (s+7+h2q3gDepth Q.F) k pars :=
      polyBound_mono (by omega) le_rfl pars
    have h2s := h2Q3S_polyBound_ge (s+7+h2q3gDepth Q.F) k pars
    have h27 : 2^7 ≤ 2^(s+7+h2q3gDepth Q.F) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hstd : Std lim := ⟨hSp, by
      have : ((100 : ℕ) : ℤ) ≤ ((polyBound (s+7+h2q3gDepth Q.F) k pars : ℕ) : ℤ) := by
        exact_mod_cast (by omega)
      push_cast at this
      linarith⟩
    have hwd : ∀ n : ℕ, n ≤ polyBound s k pars → (n : ℤ) ≤ lim.word := by
      intro n hn'
      have : (n : ℤ) ≤ ((polyBound (s+7+h2q3gDepth Q.F) k pars : ℕ) : ℤ) := by
        exact_mod_cast hn'.trans hle
      linarith
    obtain ⟨body,hbody,out,t,live',r',ht,hexec,hret,hfr,hcells,hrec,hlive,hkeep,hRes⟩ :=
      K.driver_spec hInst lim d x hp hn source plan b hb mem live o hRec hstd (by omega)
        (by have := hCl.trans hle; omega) (hwd _ hKW)
    refine ⟨body, ?_, out, t, live', r', r'+4, ?_, hexec, hret, hfr, by omega,
      (show r'+4 ≤ o.fr₀+polyBound (s+7+h2q3gDepth Q.F) k pars by
        have := hCl.trans hle; omega), hrec, hlive, hkeep,
      hpost lim x hp hn source plan b hb out.mem live' o r' (r'+4) hS hRes⟩
    · simpa [H2Q3GKit.addr, Nat.add_assoc] using hbody
    · unfold h2Clock
      split_ifs with hRg
      · have hWk' : h2q3gWork C Q.F x hp ≤ K₁*(h2Env pars+1) := hcost x hp hRg
        have h2 := Nat.mul_le_mul_left K.cd (Nat.add_le_add_right hWk' 1)
        rw [Nat.add_zero]
        have h4 : K.cd*(K₁*(h2Env pars+1)+1) ≤ K.cd*(K₁+1)*(h2Env pars+1) := by
          rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left; nlinarith
        omega
      · beta_reduce
        have h2 := Nat.mul_le_mul_left K.cd (Nat.add_le_add_right hWk 1)
        have h3 := Nat.le_add_left (K.cd*(polyBound s k pars+1)) (K.cd*(K₁+1)*(h2Env pars+1))
        omega

/-! ## Composition (proved) -/

theorem frontierH2Q3D_geom_of_parts : type_of% @frontierH2Q3D_geom := fun C ps Q hF hUq => by
  obtain ⟨K₁, Nc, hcost⟩ := h2Q3G_cost C Q.F
  obtain ⟨Np, hpost⟩ := h2Q3G_post C Q hF
  refine ⟨max Nc Np, fun N hN => ?_⟩
  obtain ⟨s, k, hcap⟩ := h2Q3G_caps C { Q with N := N } ps
  obtain ⟨K⟩ := h2Q3G_kit C { Q with N := N } ps
  refine ⟨h2Q3GStage C { Q with N := N } ps K K₁ N s k ?_ hcap ?_ ?_⟩
  · intro x _ hp hR
    exact hcost x hp (h2Regular_mono (le_trans (le_max_left _ _) hN) hR)
  · intro lim x _ hp hn source plan b hb mem live o hRec
    exact h2Q3G_sites_pos { Q with N := N } ps hn source plan b hb mem live o hRec
  · intro lim x _ hp hn source plan b hb mem live o r fr hS hRes
    exact hpost N (le_trans (le_max_right _ _) hN) ps lim x hp hn source plan b hb mem live o r fr
      hS hRes

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2Q3D_geom_of_parts

end

/-! ### merged from `FrontierH2_Q3_DictGeomK4Facts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry `plan`: the cells read from the record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem h2q3gk4_seg_get {μ : ℕ → ℤ} {a i : ℕ} {l : List ℤ} {w : ℤ} (h : Seg μ a l)
    (hi : l[i]? = some w) : μ (a+i) = w := by
  obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.mp hi
  rw [h i hl, e]

/-- The cells the plan reads. -/
structure H2Q3G4Facts {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3GObj x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) (dsc ctx lo : ℕ) : Prop where
  m1 : mem (o.r₀+1) = (o.ra : ℤ)
  m2 : mem (o.r₀+2) = (dsc : ℤ)
  ms : mem dsc = (h2QSites x hp : ℤ)
  mc : mem (o.ra+1) = (ctx : ℤ)
  mn : mem ctx = (x.n : ℤ)
  mlo : mem (ctx+9) = (lo : ℤ)
  mhi : mem (ctx+10) = ((lo+h2QReqs x hp : ℕ) : ℤ)
  ms5 : mem (ctx+5) = (x.s : ℤ)
  mp6 : mem (ctx+6) = (x.p : ℤ)
  l1 : ((o.r₀+1 : ℕ) : ℤ) ∈ live
  l2 : ((o.r₀+2 : ℕ) : ℤ) ∈ live
  ls : (dsc : ℤ) ∈ live
  lc : ((o.ra+1 : ℕ) : ℤ) ∈ live
  ln : (ctx : ℤ) ∈ live
  l9 : ((ctx+9 : ℕ) : ℤ) ∈ live
  l10 : ((ctx+10 : ℕ) : ℤ) ∈ live
  l5 : ((ctx+5 : ℕ) : ℤ) ∈ live
  l6 : ((ctx+6 : ℕ) : ℤ) ∈ live
  hRS : h2QReqs x hp*h2QSites x hp ≤ o.r₀
  below : ctx+14 ≤ o.ra ∧ o.ra ≤ o.r₀ ∧ dsc < o.r₀ ∧ o.r₀+3 ≤ o.fr₀
  guard : (x.s*x.p)^4 ≤ x.n ∧ 1 ≤ x.s ∧ 1 < x.p

theorem h2q3gk4_facts {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    {o : H2Q3GObj x hp} (h : o.Rec Q ps lim hn source plan b hb mem live) :
    ∃ dsc ctx lo, H2Q3G4Facts o mem live dsc ctx lo := by
  obtain ⟨hseg, hdense, hfra, hr3, hAt, hNat, -, -, -⟩ := h
  obtain ⟨ctx, hsA, hdA, hcA, hctx, hb1, hb2, -⟩ := hAt
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hsN, hdN, hdsc, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hqw, -, -⟩ := hNat
  obtain ⟨fr0, stop, hF⟩ := hctx
  obtain ⟨hSt, -, -, hctxSeg, hctxLive, -⟩ := hF
  have hIn := hSt.1
  have hdn : ∀ i : ℕ, i < 3 → ((o.r₀+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hdense i (by positivity) (by exact_mod_cast hi); simpa using this
  have hdA' : ∀ i : ℕ, i < 6 → ((o.ra+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hdA i (by positivity) (by exact_mod_cast hi); simpa using this
  have hdN' : ∀ i : ℕ, i < 9 → ((o.dsc+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hdN i (by positivity) (by exact_mod_cast hi); simpa using this
  have hdC : ∀ i : ℕ, i < 14 → ((ctx+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hctxLive i (by positivity) (by exact_mod_cast hi); simpa using this
  have hp1 := hIn.guard.1.2
  have hs1 := hIn.pre.2.1
  have hg := hIn.guard.2.2
  have hqw' : h2QReqs x hp*h2QSites x hp ≤ o.r₀ := le_trans (Nat.le_add_left _ _) hqw
  refine ⟨o.dsc, ctx, loBase x fr0, ?_⟩
  have g := fun {l : List ℤ} {i : ℕ} {w : ℤ} (hh : Seg mem o.r₀ l) (hi : l[i]? = some w) =>
    h2q3gk4_seg_get hh hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdn 1 (by norm_num), hdn 2 (by norm_num),
    by simpa using hdN' 0 (by norm_num), hdA' 1 (by norm_num), by simpa using hdC 0 (by norm_num),
    hdC 9 (by norm_num), hdC 10 (by norm_num), hdC 5 (by norm_num), hdC 6 (by norm_num),
    hqw', ⟨?_, ?_, ?_, ?_⟩, ⟨hg, hs1, hp1⟩⟩
  · simpa using h2q3gk4_seg_get hseg (i := 1) (by simp)
  · simpa using h2q3gk4_seg_get hseg (i := 2) (by simp)
  · simpa using h2q3gk4_seg_get hsN (i := 0) (by simp)
  · simpa using h2q3gk4_seg_get hsA (i := 1) (by simp)
  · simpa using h2q3gk4_seg_get hctxSeg (i := 0) (by simp [passContext, slabArgVals, foldedScratchOracleTask])
  · simpa using h2q3gk4_seg_get hctxSeg (i := 9) (by simp [passContext, slabArgVals, foldedScratchOracleTask])
  · simpa using h2q3gk4_seg_get hctxSeg (i := 10) (by simp [passContext, slabArgVals, foldedScratchOracleTask])
  · simpa using h2q3gk4_seg_get hctxSeg (i := 5) (by simp [passContext, slabArgVals, foldedScratchOracleTask])
  · simpa using h2q3gk4_seg_get hctxSeg (i := 6) (by simp [passContext, slabArgVals, foldedScratchOracleTask])
  · omega
  · omega
  · omega
  · omega

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomK4Code` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry `plan`: the code and the environments of its calls
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- Registers: 0 `r₀`, 1 `out`, 2 `w`, 3 `dsc`, 4 `S`, 5 `ra`, 6 `ctx`, 7 `n`, 8 `lo`, 9 `hi`,
10 `R`, 11 `s`, 12 `p`, 13 `s·p`, 14 `pw`, 15 `mid`, 16 loop, 17 `2·mid`, 18 `fcap`, 19 `Fe`,
20 `n+S+2`, 21 `T'`, 22 `nmax`, 23 loop, 24 share, 25 `nmax+1`, 26 acc, 27 loop, 28 `n+S+1`,
29..32 the cells. -/
def h2q3gk4A : List Sm :=
  [.ld 3 (v 0 +' k 2), .ld 4 (v 3), .ld 5 (v 0 +' k 1), .ld 6 (v 5 +' k 1), .ld 7 (v 6),
   .ld 8 (v 6 +' k 9), .ld 9 (v 6 +' k 10), .set 10 (v 9 -' v 8), .ld 11 (v 6 +' k 5),
   .ld 12 (v 6 +' k 6), .set 13 (v 11 *' v 12), .set 14 (k 1), .set 15 (k 0)]

def h2q3gk4L1 : List Sm :=
  [.cset (.lt (v 14) (v 13)) 15 (v 15 +' k 1), .cset (.lt (v 14) (v 13)) 14 (v 14 *' k 4)]

def h2q3gk4B1a (pf : ℕ) : List Sm := [.set 17 (v 15 *' k 2), .call pf [v 7] 18]

def h2q3gk4Stp : Sm := .cset (.lt (v 19) (v 33)) 19 (v 19 +' k 1)

def h2q3gk4B1b (F₀ : ℕ) : List Sm :=
  [.set 33 (v 18), .cset (.lt (v 4) (v 33)) 33 (v 4), .set 19 (k 0)] ++
  List.replicate F₀ h2q3gk4Stp ++
  [.cset (.lt (v 19) (k 1)) 19 (k 1), .set 20 ((v 7 +' v 4) +' k 2), .set 22 (k 0)]

def h2q3gk4B2 (pt : ℕ) : List Sm := [.call pt [v 4, v 19, v 20] 21]

def h2q3gk4L2 (ps : ℕ) : List Sm :=
  [.call ps [v 4, v 19, v 23] 24, .cset (.lt (v 22) (v 24)) 22 (v 24)]

def h2q3gk4C : List Sm := [.set 25 (v 22 +' k 1), .set 26 (v 21)]

def h2q3gk4L3 : List Sm :=
  [.set 26 (v 26 *' v 25), .cset (.lt (v 20) (v 26)) 26 (v 20)]

def h2q3gk4D (Lv : ℕ) : List Sm :=
  [.set 28 ((v 7 +' v 4) +' k 1), .set 29 (v 19), .set 30 (v 21), .set 31 (k Lv), .set 32 (v 22),
   .cset (.lt (v 28) (v 26)) 29 (k 1), .cset (.lt (v 28) (v 26)) 30 (k 1),
   .cset (.lt (v 28) (v 26)) 31 (k 0), .cset (.lt (v 28) (v 26)) 32 (v 4),
   .st (v 1) (v 4), .st (v 1 +' k 1) (v 10), .st (v 1 +' k 2) (v 17), .st (v 1 +' k 3) (v 7),
   .st (v 1 +' k 4) (v 29), .st (v 1 +' k 5) (v 30), .st (v 1 +' k 6) (v 31),
   .st (v 1 +' k 7) (v 32)]

/-- The body of `plan` (`pf`, `pt`, `ps`: `fcap`, `tcount`, `share`; `Lv = |sizes|-1`). -/
def h2q3gk4Body (pf pt ps F₀ Lv : ℕ) : Stmt :=
  smStmt h2q3gk4A ;; (Stmt.for 16 (v 4) (smStmt h2q3gk4L1) ;;
  (smStmt (h2q3gk4B1a pf) ;; (smStmt (h2q3gk4B1b F₀) ;; (smStmt (h2q3gk4B2 pt) ;;
  (Stmt.for 23 (v 19) (smStmt (h2q3gk4L2 ps)) ;; (smStmt h2q3gk4C ;;
  (Stmt.for 27 (v 19 *' k (Lv+1)) (smStmt h2q3gk4L3) ;; smStmt (h2q3gk4D Lv))))))))

/-- The call environments. -/
def h2q3gk4E0 : SmEnv where
  O := fun _ _ _ => 0
  Mf := fun _ _ μ => μ
  Rf := fun _ _ r => r
  Tc := fun _ _ => 0

def h2q3gk4E1 (cf : ℕ) : SmEnv where
  O := fun _ args _ => h2q3gFcap (args.getD 0 0)
  Mf := fun _ _ μ => μ
  Rf := fun _ _ r => r
  Tc := fun _ args => cf*(Nat.log 2 (args.getD 0 0)+1)

def h2q3gk4E2 (ct : ℕ) : SmEnv where
  O := fun _ args _ => min (args.getD 2 0) (h2q3gFam (args.getD 1 0) (args.getD 0 0)).length
  Mf := fun _ _ μ => μ
  Rf := fun _ _ r => r
  Tc := fun _ args => ct*h2q3gDivTime (args.getD 0 0) (args.getD 1 0)

def h2q3gk4E3 (cs : ℕ) : SmEnv where
  O := fun _ args _ => propShare (args.getD 0 0) (args.getD 1 0) (args.getD 2 0)
  Mf := fun _ _ μ => μ
  Rf := fun _ _ r => r
  Tc := fun _ args => cs*h2q3gDivTime (args.getD 0 0) (args.getD 1 0)


section
variable {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {o : H2Q3GObj x hp} {mem : ℕ → ℤ} {live : Set ℤ} {dsc ctx lo : ℕ}

theorem k4A_run (E : SmEnv) (F : H2Q3G4Facts o mem live dsc ctx lo) (out w : ℕ) :
    let s := smRun E h2q3gk4A (m3init [o.r₀, out, w] mem live)
    s.ρ 0 = o.r₀ ∧ s.ρ 1 = out ∧ s.ρ 4 = h2QSites x hp ∧ s.ρ 7 = x.n ∧ s.ρ 10 = h2QReqs x hp ∧
      s.ρ 13 = x.s*x.p ∧ s.ρ 14 = 1 ∧ s.ρ 15 = 0 ∧ s.μ = mem ∧ s.r = live := by
  have t1 : (mem (o.r₀+1)).toNat = o.ra := by rw [F.m1]; simp
  have t2 : (mem (o.r₀+2)).toNat = dsc := by rw [F.m2]; simp
  have t3 : (mem dsc).toNat = h2QSites x hp := by rw [F.ms]; exact Int.toNat_natCast _
  have t4 : (mem (o.ra+1)).toNat = ctx := by rw [F.mc]; simp
  have t5 : (mem ctx).toNat = x.n := by rw [F.mn]; simp
  have t6 : (mem (ctx+9)).toNat = lo := by rw [F.mlo]; simp
  have t7 : (mem (ctx+10)).toNat = lo+h2QReqs x hp := by rw [F.mhi]; exact Int.toNat_natCast _
  have t8 : (mem (ctx+5)).toNat = x.s := by rw [F.ms5]; simp
  have t9 : (mem (ctx+6)).toNat = x.p := by rw [F.mp6]; simp
  simp [smRun, h2q3gk4A, Sm.step, slEv, m3init, Function.update_apply, t1, t2, t3, t4, t5, t6, t7, t8, t9]
end


theorem k4L1_iter (E : SmEnv) (s0 : SlSt) (sp S : ℕ) (h13 : s0.ρ 13 = sp) (h4 : s0.ρ 4 = S)
    (h14 : s0.ρ 14 = 1) (h15 : s0.ρ 15 = 0) :
    ∀ j, (smIter E h2q3gk4L1 16 s0 j).ρ 13 = sp ∧ (smIter E h2q3gk4L1 16 s0 j).ρ 4 = S ∧
      (smIter E h2q3gk4L1 16 s0 j).ρ 14 = 4^(min j (Nat.clog 4 sp)) ∧
      (smIter E h2q3gk4L1 16 s0 j).ρ 15 = min j (Nat.clog 4 sp) ∧
      (smIter E h2q3gk4L1 16 s0 j).ρ 16 = j ∧ (smIter E h2q3gk4L1 16 s0 j).μ = s0.μ ∧
      (smIter E h2q3gk4L1 16 s0 j).r = s0.r ∧
      ∀ x, x ≠ 13 → x ≠ 4 → x ≠ 14 → x ≠ 15 → x ≠ 16 → (smIter E h2q3gk4L1 16 s0 j).ρ x = s0.ρ x := by
  intro j
  induction j with
  | zero =>
    simp [smIter, h13, h4, h14, h15, Function.update_apply]
    intro x _ _ _ _ h; simp [h]
  | succ j ih =>
    obtain ⟨i13, i4, i14, i15, i16, im, ir, io⟩ := ih
    simp only [smIter]
    generalize smIter E h2q3gk4L1 16 s0 j = s at *
    have hc : (4:ℕ)^j < sp ↔ j < Nat.clog 4 sp := by
      rw [← not_le, ← not_le, Nat.clog_le_iff_le_pow (by norm_num)]
    by_cases hj : j < Nat.clog 4 sp
    · have hm1 : min j (Nat.clog 4 sp) = j := by omega
      have hm2 : min (j+1) (Nat.clog 4 sp) = j+1 := by omega
      rw [hm1] at i14 i15
      have hlt : 4^j < sp := hc.mpr hj
      simp [smRun, h2q3gk4L1, Sm.step, slEv, Cn.b, i13, i14, i15, hlt, Function.update_apply, hm2, pow_succ, im, ir]
      refine ⟨i4, ?_⟩
      intro x a b c d e
      simp [a, b, c, d, e, io x a b c d e]
    · have hm1 : min j (Nat.clog 4 sp) = Nat.clog 4 sp := by omega
      have hm2 : min (j+1) (Nat.clog 4 sp) = Nat.clog 4 sp := by omega
      rw [hm1] at i14 i15
      have hle : sp ≤ 4^(Nat.clog 4 sp) := Nat.le_pow_clog (by norm_num) sp
      have hnl : ¬ 4^(Nat.clog 4 sp) < sp := not_lt.mpr hle
      simp [smRun, h2q3gk4L1, Sm.step, slEv, Cn.b, i13, i14, i15, hnl, Function.update_apply, hm2, im, ir]
      refine ⟨i4, ?_⟩
      intro x a b c d e
      simp [a, b, c, d, e, io x a b c d e]







section AOk

variable {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {o : H2Q3GObj x hp} {mem : ℕ → ℤ} {live : Set ℤ} {dsc ctx lo : ℕ}

theorem k4A_ok (E : SmEnv) (F : H2Q3G4Facts o mem live dsc ctx lo) (out w : ℕ)
    (hr0 : o.r₀+3 ≤ lim.space) (hspB : lim.space ≤ B) (hspn : x.s*x.p ≤ B)
    (hR : h2QReqs x hp ≤ B) :
    smOk E lim P d B h2q3gk4A (m3init [o.r₀, out, w] mem live) := by
  have t1 : (mem (o.r₀+1)).toNat = o.ra := by rw [F.m1]; simp
  have t2 : (mem (o.r₀+2)).toNat = dsc := by rw [F.m2]; simp
  have t3 : (mem dsc).toNat = h2QSites x hp := by rw [F.ms]; exact Int.toNat_natCast _
  have t4 : (mem (o.ra+1)).toNat = ctx := by rw [F.mc]; simp
  have t5 : (mem ctx).toNat = x.n := by rw [F.mn]; simp
  have t6 : (mem (ctx+9)).toNat = lo := by rw [F.mlo]; simp
  have t7 : (mem (ctx+10)).toNat = lo+h2QReqs x hp := by rw [F.mhi]; exact Int.toNat_natCast _
  have t8 : (mem (ctx+5)).toNat = x.s := by rw [F.ms5]; simp
  have t9 : (mem (ctx+6)).toNat = x.p := by rw [F.mp6]; simp
  have n1 := F.l1; have n2 := F.l2; have n3 := F.ls; have n4 := F.lc; have n5 := F.ln
  have n6 := F.l9; have n7 := F.l10; have n8 := F.l5; have n9 := F.l6
  have nn1 : 0 ≤ mem (o.r₀+1) := by rw [F.m1]; exact Int.natCast_nonneg _
  have nn2 : 0 ≤ mem (o.r₀+2) := by rw [F.m2]; exact Int.natCast_nonneg _
  have nn3 : 0 ≤ mem dsc := by rw [F.ms]; exact Int.natCast_nonneg _
  have nn4 : 0 ≤ mem (o.ra+1) := by rw [F.mc]; exact Int.natCast_nonneg _
  have nn5 : 0 ≤ mem ctx := by rw [F.mn]; exact Int.natCast_nonneg _
  have nn6 : 0 ≤ mem (ctx+9) := by rw [F.mlo]; exact Int.natCast_nonneg _
  have nn7 : 0 ≤ mem (ctx+10) := by rw [F.mhi]; exact Int.natCast_nonneg _
  have nn8 : 0 ≤ mem (ctx+5) := by rw [F.ms5]; exact Int.natCast_nonneg _
  have nn9 : 0 ≤ mem (ctx+6) := by rw [F.mp6]; exact Int.natCast_nonneg _
  obtain ⟨b1, b2, b3, b4⟩ := F.below
  generalize h2QSites x hp = S at t3 t7 hR
  generalize h2QReqs x hp = R at t7 hR
  push_cast at n1 n2 n3 n4 n5 n6 n7 n8 n9
  simp [smOk, h2q3gk4A, Sm.ok, Sm.step, slRok, slEv, m3init, Function.update_apply, t1, t2, t3, t4, t5,
    t6, t7, t8, t9, n1, n2, n3, n4, n5, n6, n7, n8, n9, nn1, nn2, nn3, nn4, nn5, nn6, nn7, nn8, nn9]
  omega

end AOk

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomK4Cost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section Blocks

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem k4cost_A (E : SmEnv) (s : SlSt) : smCost E h2q3gk4A s ≤ 400 := by
  simp [smCost, Sm.cost, Cn.cost, Expr.cost, h2q3gk4A]
theorem k4cost_L1 (E : SmEnv) (s : SlSt) : smCost E h2q3gk4L1 s ≤ 40 := by
  simp [smCost, Sm.cost, Cn.cost, Expr.cost, h2q3gk4L1]
theorem k4cost_C (E : SmEnv) (s : SlSt) : smCost E h2q3gk4C s ≤ 40 := by
  simp [smCost, Sm.cost, Cn.cost, Expr.cost, h2q3gk4C]
theorem k4cost_L3 (E : SmEnv) (s : SlSt) : smCost E h2q3gk4L3 s ≤ 40 := by
  simp [smCost, Sm.cost, Cn.cost, Expr.cost, h2q3gk4L3]
theorem k4cost_D (E : SmEnv) (Lv : ℕ) (s : SlSt) : smCost E (h2q3gk4D Lv) s ≤ 400 := by
  simp [smCost, Sm.cost, Cn.cost, Expr.cost, h2q3gk4D]
theorem k4cost_Stp (E : SmEnv) (j : ℕ) (s : SlSt) :
    smCost E (List.replicate j h2q3gk4Stp) s ≤ 20*j := by
  induction j generalizing s with
  | zero => simp [smCost]
  | succ j ih =>
    rw [List.replicate_succ]
    simp only [smCost]
    have := ih (h2q3gk4Stp.step E s)
    have h1 : h2q3gk4Stp.cost E s ≤ 20 := by
      simp [h2q3gk4Stp, Sm.cost, Cn.cost, Expr.cost]
    omega
theorem k4cost_B1b (E : SmEnv) (F₀ : ℕ) (s : SlSt) : smCost E (h2q3gk4B1b F₀) s ≤ 200+20*F₀ := by
  unfold h2q3gk4B1b
  rw [List.append_assoc]
  have e1 : ∀ (l1 l2 : List Sm) (s : SlSt), smCost E (l1 ++ l2) s = smCost E l1 s + smCost E l2 (smRun E l1 s) := by
    intro l1 l2 s
    induction l1 generalizing s with
    | nil => simp [smCost, smRun]
    | cons a l ih => simp only [List.cons_append, smCost, smRun, ih]; omega
  rw [e1, e1]
  have a1 : smCost E [.set 33 (v 18), .cset (.lt (v 4) (v 33)) 33 (v 4), .set 19 (k 0)] s ≤ 60 := by
    simp [smCost, Sm.cost, Cn.cost, Expr.cost]
  have a3 : ∀ s', smCost E [.cset (.lt (v 19) (k 1)) 19 (k 1), .set 20 ((v 7 +' v 4) +' k 2), .set 22 (k 0)] s' ≤ 100 := by
    intro s'; simp [smCost, Sm.cost, Cn.cost, Expr.cost]
  have := k4cost_Stp E F₀ (smRun E [.set 33 (v 18), .cset (.lt (v 4) (v 33)) 33 (v 4), .set 19 (k 0)] s)
  have := a3 (smRun E (List.replicate F₀ h2q3gk4Stp) (smRun E [.set 33 (v 18), .cset (.lt (v 4) (v 33)) 33 (v 4), .set 19 (k 0)] s))
  all_goals omega


theorem k4cost_B1a (cf pf n : ℕ) (s : SlSt) (h7 : s.ρ 7 = n) :
    smCost (h2q3gk4E1 cf) (h2q3gk4B1a pf) s ≤ 30+cf*(Nat.log 2 n+1) := by
  simp [smCost, Sm.cost, Expr.cost, h2q3gk4B1a, Sm.step, slEv, h7, Function.update_apply, h2q3gk4E1]
  all_goals omega

theorem k4cost_B2 (ct pt S Fe : ℕ) (s : SlSt) (h4 : s.ρ 4 = S) (h19 : s.ρ 19 = Fe) :
    smCost (h2q3gk4E2 ct) (h2q3gk4B2 pt) s ≤ 30+ct*h2q3gDivTime S Fe := by
  simp [smCost, Sm.cost, Expr.cost, h2q3gk4B2, slEv, h4, h19, h2q3gk4E2]
  all_goals omega

theorem k4cost_L2 (cs ps S Fe : ℕ) (s : SlSt) (h4 : s.ρ 4 = S) (h19 : s.ρ 19 = Fe) :
    smCost (h2q3gk4E3 cs) (h2q3gk4L2 ps) s ≤ 60+cs*h2q3gDivTime S Fe := by
  simp [smCost, Sm.cost, Cn.cost, Expr.cost, h2q3gk4L2, Sm.step, slEv, h4, h19, h2q3gk4E3,
    Function.update_apply]
  all_goals omega

theorem k4_forcost (n K hc : ℕ) (f : ℕ → ℕ) (h : ∀ j < n, hc + f j + 7 ≤ K) :
    ∑ j ∈ Finset.range n, (hc + f j + 7) + hc + 5 ≤ n*K + hc + 5 := by
  have : ∑ j ∈ Finset.range n, (hc + f j + 7) ≤ ∑ j ∈ Finset.range n, K :=
    Finset.sum_le_sum fun j hj => h j (Finset.mem_range.mp hj)
  simp at this
  all_goals omega


end Blocks

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomK4Math` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry `plan`: arithmetic (mid, sites, words)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- `mid = clog₄(s·p) ≤ log₂ n` from the guard. -/
theorem h2q3gk4_mid_le_log (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (hg : (x.s*x.p)^4 ≤ x.n) (hs : 1 ≤ x.s) (hp1 : 1 < x.p) :
    1 ≤ mid x hp ∧ mid x hp ≤ Nat.log 2 x.n := by
  rw [pcMid_eq]
  have hsp : 2 ≤ x.s*x.p := by nlinarith
  have hc : 0 < Nat.clog 4 (x.s*x.p) := Nat.clog_pos (by norm_num) (by omega)
  refine ⟨hc, ?_⟩
  have h1 := Nat.pow_pred_clog_lt_self (b := 4) (by norm_num) (x := x.s*x.p) (by omega)
  set m := Nat.clog 4 (x.s*x.p) with hm
  have h2 : (4^m.pred)^4 < (x.s*x.p)^4 := Nat.pow_lt_pow_left h1 (by norm_num)
  have h3 : 2^(8*m.pred) ≤ x.n := by
    have : (4^m.pred)^4 = 2^(8*m.pred) := by
      rw [← pow_mul, show (4:ℕ) = 2^2 by norm_num, ← pow_mul]; ring_nf
    omega
  have h4 := Nat.le_log_of_pow_le (by norm_num : 1 < 2) h3
  have h5 : 16 ≤ x.n := by
    have : 16 ≤ (x.s*x.p)^4 := by nlinarith [Nat.pow_le_pow_left hsp 4]
    omega
  have h6 : 4 ≤ Nat.log 2 x.n := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hpr : m.pred + 1 = m := Nat.succ_pred_eq_of_pos hc
  omega

/-- `sites ≤ 22·mid`, `sites ≥ 2·mid`. -/
theorem h2q3gk4_sites_bounds (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    2*mid x hp ≤ h2QSites x hp ∧ h2QSites x hp ≤ 22*mid x hp := by
  unfold h2QSites outer
  have h1 : (⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊) ≤ 11*mid x hp := by
    rw [Nat.ceil_le]; push_cast
    have : (0:ℝ) ≤ ((mid x hp : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have h2 : mid x hp ≤ ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ := by
    have h0 := Nat.le_ceil ((10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ))
    have : (0:ℝ) ≤ ((mid x hp : ℕ) : ℝ) := Nat.cast_nonneg _
    have h3 : ((mid x hp : ℕ) : ℝ) ≤ ((⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ : ℕ) : ℝ) := by
      linarith
    exact_mod_cast h3
  omega


/-- Everything polynomial in `n` (and linear in `|sizes|`) is below the word bound. -/
theorem h2q3gk4_W_mul (C : MixCert) (x : OracleInst) (q a : ℕ) (hq : q ≤ 2^30*(x.n+1)^8)
    (ha : a ≤ C.g.sizes.length+1) : q*a ≤ h2q3gW C x := by
  unfold h2q3gW polyBound
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have hl : C.g.sizes.length+1 ≤ 2^C.g.sizes.length := Nat.lt_two_pow_self
  have h1 : q*a ≤ (2^30*(x.n+1)^8)*(2^C.g.sizes.length) :=
    Nat.mul_le_mul hq (ha.trans hl)
  refine h1.trans ?_
  have h2 : 2^30*2^C.g.sizes.length ≤ 2^(h2Q3ValK+8*(h2q3gDen C+2)^2+C.g.sizes.length) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by unfold h2Q3ValK; omega)
  have h3 : (x.n+1)^8 ≤ (x.n+1)^h2Q3ValK := Nat.pow_le_pow_right (by omega) (by unfold h2Q3ValK; omega)
  calc 2^30*(x.n+1)^8*2^C.g.sizes.length = (2^30*2^C.g.sizes.length)*(x.n+1)^8 := by ring
    _ ≤ _ := Nat.mul_le_mul h2 h3

theorem h2q3gk4_W_ge (C : MixCert) (x : OracleInst) (q : ℕ) (hq : q ≤ 2^30*(x.n+1)^8) :
    q ≤ h2q3gW C x := by
  simpa using h2q3gk4_W_mul C x q 1 hq (by omega)

/-- The `n`-bounds of the plan's quantities. -/
theorem h2q3gk4_nb (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (hg : (x.s*x.p)^4 ≤ x.n) (hs : 1 ≤ x.s) (hp1 : 1 < x.p) :
    x.s*x.p ≤ x.n ∧ 1 ≤ mid x hp ∧ mid x hp ≤ x.n ∧ h2QSites x hp ≤ 22*x.n ∧ 2 ≤ h2QSites x hp := by
  obtain ⟨h1, h2⟩ := h2q3gk4_mid_le_log x hp hg hs hp1
  obtain ⟨h3, h4⟩ := h2q3gk4_sites_bounds x hp
  have h5 := Nat.log_le_self 2 x.n
  have hsp : 1 ≤ x.s*x.p := by nlinarith
  have h6 : x.s*x.p ≤ (x.s*x.p)^4 := Nat.le_self_pow (by norm_num) _
  refine ⟨by omega, h1, by omega, by omega, by omega⟩

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomK4Ph1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry `plan`: phase 1 (the reads and `mid`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {o : H2Q3GObj x hp} {mem : ℕ → ℤ} {live : Set ℤ} {dsc ctx lo : ℕ}

/-- The state after phase 1. -/
def h2q3gk4P1 (x : OracleInst) [NeZero x.p] {hp : 0 < x.p} (o : H2Q3GObj x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (out w : ℕ) : SlSt :=
  smIter h2q3gk4E0 h2q3gk4L1 16 (smRun h2q3gk4E0 h2q3gk4A (m3init [o.r₀, out, w] mem live))
    (h2QSites x hp)

theorem k4_ph1 (hB : (B : ℤ) ≤ lim.word) (F : H2Q3G4Facts o mem live dsc ctx lo) (out w : ℕ)
    (hr0 : o.r₀+3 ≤ lim.space) (hspB : lim.space ≤ B) (hspn : 4*(x.s*x.p) ≤ B)
    (hR : h2QReqs x hp ≤ B) (hSB : h2QSites x hp+1 ≤ B) (hmS : mid x hp ≤ h2QSites x hp) :
    IEnds lim P d (smStmt h2q3gk4A ;; (Stmt.for 16 (v 4) (smStmt h2q3gk4L1)))
      (m3init [o.r₀, out, w] mem live).σ live (400 + (60*h2QSites x hp+10))
      (fun σ' r' => σ' = (h2q3gk4P1 x o mem live out w).σ ∧ live ⊆ r' ∧
        (h2q3gk4P1 x o mem live out w).ρ 1 = out ∧ (h2q3gk4P1 x o mem live out w).ρ 4 = h2QSites x hp ∧
        (h2q3gk4P1 x o mem live out w).ρ 7 = x.n ∧ (h2q3gk4P1 x o mem live out w).ρ 10 = h2QReqs x hp ∧
        (h2q3gk4P1 x o mem live out w).ρ 15 = mid x hp ∧ (h2q3gk4P1 x o mem live out w).μ = mem ∧
        (h2q3gk4P1 x o mem live out w).r = live) := by
  have hspn' : x.s*x.p ≤ B := by omega
  have hA := smIEnds h2q3gk4E0 (lim := lim) (P := P) (d := d) hB h2q3gk4A (m3init [o.r₀, out, w] mem live)
    live (Set.Subset.refl _) (k4A_ok h2q3gk4E0 F out w hr0 hspB hspn' hR)
  obtain ⟨a0, a1, a4, a7, a10, a13, a14, a15, am, ar⟩ := k4A_run h2q3gk4E0 F out w
  set sA := smRun h2q3gk4E0 h2q3gk4A (m3init [o.r₀, out, w] mem live) with hsA
  have hit := k4L1_iter h2q3gk4E0 sA (x.s*x.p) (h2QSites x hp) a13 a4 a14 a15
  have hc : Nat.clog 4 (x.s*x.p) = mid x hp := (pcMid_eq x hp).symm
  refine IEnds.seq _ (hA.mono (k4cost_A _ _) (fun σ r h => h)) ?_ (by omega)
  rintro σ1 r1 ⟨rfl, hr1⟩
  have hfor := smFor_iends h2q3gk4E0 (lim := lim) (P := P) (d := d) hB 16 (v 4) (h2QSites x hp)
    h2q3gk4L1 sA r1 (by rw [ar]; exact hr1) (by simp [h2q3gk4L1, Sm.dest]) ?_ ?_ ?_
  · refine hfor.mono ?_ ?_
    · have hk := k4_forcost (h2QSites x hp) 48 (Expr.cost (v 4))
        (fun j => smCost h2q3gk4E0 h2q3gk4L1 (smIter h2q3gk4E0 h2q3gk4L1 16 sA j)) (fun j hj => by
          have := k4cost_L1 h2q3gk4E0 (smIter h2q3gk4E0 h2q3gk4L1 16 sA j)
          simp [Expr.cost] at this ⊢
          omega)
      simp [Expr.cost] at hk ⊢
      omega
    · rintro σ' r' ⟨rfl, hr'⟩
      obtain ⟨i13, i4, i14, i15, i16, im, ir, io⟩ := hit (h2QSites x hp)
      have hm : min (h2QSites x hp) (Nat.clog 4 (x.s*x.p)) = mid x hp := by rw [hc]; omega
      refine ⟨rfl, ?_, ?_, i4, ?_, ?_, ?_, ?_, ?_⟩
      · have : (smIter h2q3gk4E0 h2q3gk4L1 16 sA (h2QSites x hp)).r = live := by rw [ir, ar]
        rw [← this]; exact hr'
      · change (smIter h2q3gk4E0 h2q3gk4L1 16 sA (h2QSites x hp)).ρ 1 = out
        rw [io 1 (by omega) (by omega) (by omega) (by omega) (by omega), a1]
      · change (smIter h2q3gk4E0 h2q3gk4L1 16 sA (h2QSites x hp)).ρ 7 = x.n
        rw [io 7 (by omega) (by omega) (by omega) (by omega) (by omega), a7]
      · change (smIter h2q3gk4E0 h2q3gk4L1 16 sA (h2QSites x hp)).ρ 10 = h2QReqs x hp
        rw [io 10 (by omega) (by omega) (by omega) (by omega) (by omega), a10]
      · change (smIter h2q3gk4E0 h2q3gk4L1 16 sA (h2QSites x hp)).ρ 15 = mid x hp
        rw [i15, hm]
      · change (smIter h2q3gk4E0 h2q3gk4L1 16 sA (h2QSites x hp)).μ = mem
        rw [im, am]
      · change (smIter h2q3gk4E0 h2q3gk4L1 16 sA (h2QSites x hp)).r = live
        rw [ir, ar]
  · intro j hj
    obtain ⟨i13, i4, -⟩ := hit j
    simp [slRok, slEv, i4]
  · intro j hj
    obtain ⟨i13, i4, i14, i15, i16, im, ir, io⟩ := hit j
    generalize smIter h2q3gk4E0 h2q3gk4L1 16 sA j = s at i13 i4 i14 i15 i16 im ir io ⊢
    simp [smOk, h2q3gk4L1, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, i13, i14, i15]
    split_ifs <;> simp_all [Function.update_apply] <;> omega
  · omega

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomK4Blk1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section Blocks

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem k4B1a_run (cf pf : ℕ) (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth) (s : SlSt) (n mid : ℕ)
    (h7 : s.ρ 7 = n) (h15 : s.ρ 15 = mid) (hBm : 2*mid ≤ B) (hB2 : 2 ≤ B)
    (hf : ∀ μ live, IMeets lim P pf (d+1) [(n : ℤ)] μ live (cf*(Nat.log 2 n+1))
      (fun ret μ' r' => ret = (h2q3gFcap n : ℤ) ∧ μ' = μ ∧ r' = live)) :
    smOk (h2q3gk4E1 cf) lim P d B (h2q3gk4B1a pf) s ∧
    (let s' := smRun (h2q3gk4E1 cf) (h2q3gk4B1a pf) s
     s'.ρ 17 = 2*mid ∧ s'.ρ 18 = h2q3gFcap n ∧ s'.μ = s.μ ∧ s'.r = s.r ∧
       ∀ x, x ≠ 17 → x ≠ 18 → s'.ρ x = s.ρ x) := by
  refine ⟨?_, ?_⟩
  · simp only [smOk, h2q3gk4B1a, Sm.ok, Sm.step, slRok, slEv, h15, h7]
    refine ⟨⟨trivial, hB2, by omega⟩, ⟨?_, hd, le_rfl, ?_⟩, trivial⟩
    · intro e he; simp at he; subst he; trivial
    · intro r0 hr
      have hv : List.map (fun z : ℕ => (z : ℤ)) (List.map (slEv (Function.update s.ρ 17 (mid*2))) [v 7]) = [(n : ℤ)] := by
        simp [slEv, h7]
      rw [hv]
      refine (hf s.μ r0).mono ?_ ?_
      · simp [h2q3gk4E1, slEv, h7]
      · rintro ret μ' r' ⟨h1, h2, h3⟩
        simp [h2q3gk4E1, slEv, h7, h1, h2, h3]
        exact hr
  · simp [smRun, h2q3gk4B1a, Sm.step, slEv, h7, h15, Function.update_apply, h2q3gk4E1]
    refine ⟨by ring, fun x h1 h2 => by simp [h1, h2]⟩


theorem k4_smOk_append (E : SmEnv) : ∀ (l1 l2 : List Sm) (s : SlSt),
    smOk E lim P d B (l1 ++ l2) s ↔ smOk E lim P d B l1 s ∧ smOk E lim P d B l2 (smRun E l1 s)
  | [], l2, s => by simp [smOk, smRun]
  | a :: l, l2, s => by
    simp only [List.cons_append, smOk, smRun]
    rw [k4_smOk_append E l l2 (a.step E s)]
    tauto

theorem k4Stp_rep (E : SmEnv) (t : ℕ) (hB : t+1 ≤ B) : ∀ (j : ℕ) (s : SlSt) (a : ℕ),
    s.ρ 19 = a → s.ρ 33 = t → a ≤ t →
    smOk E lim P d B (List.replicate j h2q3gk4Stp) s ∧
    (let s' := smRun E (List.replicate j h2q3gk4Stp) s
     s'.ρ 19 = min (a+j) t ∧ s'.ρ 33 = t ∧ s'.μ = s.μ ∧ s'.r = s.r ∧
       ∀ x, x ≠ 19 → s'.ρ x = s.ρ x)
  | 0, s, a, h19, h33, ha => by simp [smOk, smRun, h19, h33]; omega
  | j+1, s, a, h19, h33, ha => by
    have step : (h2q3gk4Stp.step E s).ρ 19 = min (a+1) t ∧ (h2q3gk4Stp.step E s).ρ 33 = t ∧
        (h2q3gk4Stp.step E s).μ = s.μ ∧ (h2q3gk4Stp.step E s).r = s.r ∧
        ∀ x, x ≠ 19 → (h2q3gk4Stp.step E s).ρ x = s.ρ x := by
      by_cases hlt : a < t
      · simp [h2q3gk4Stp, Sm.step, slEv, Cn.b, h19, h33, hlt, Function.update_apply]
        intro x h1 h2
        exact absurd h2 h1
      · have : a = t := by omega
        subst this
        simp [h2q3gk4Stp, Sm.step, slEv, Cn.b, h19, h33, Function.update_apply]
    obtain ⟨s1, s2, s3, s4, s5⟩ := step
    have ih := k4Stp_rep E t hB j (h2q3gk4Stp.step E s) (min (a+1) t) s1 s2 (by omega)
    have hok : h2q3gk4Stp.ok E lim P d B s := by
      simp [h2q3gk4Stp, Sm.ok, slRok, slEv, Cn.ok, Cn.b, h19, h33]
      omega
    rw [List.replicate_succ]
    refine ⟨⟨hok, ih.1⟩, ?_⟩
    simp only [smRun]
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih.2
    refine ⟨by rw [i1]; omega, i2, by rw [i3, s3], by rw [i4, s4], fun x h => by rw [i5 x h, s5 x h]⟩

theorem k4B1b_run (E : SmEnv) (F₀ : ℕ) (s : SlSt) (n S f : ℕ)
    (h4 : s.ρ 4 = S) (h7 : s.ρ 7 = n) (h18 : s.ρ 18 = f) (hBn : n+S+2 ≤ B) :
    smOk E lim P d B (h2q3gk4B1b F₀) s ∧
    (let s' := smRun E (h2q3gk4B1b F₀) s
     s'.ρ 19 = max 1 (min (min F₀ f) S) ∧ s'.ρ 20 = n+S+2 ∧ s'.ρ 22 = 0 ∧
       s'.μ = s.μ ∧ s'.r = s.r ∧
       ∀ x, x ≠ 19 → x ≠ 20 → x ≠ 22 → x ≠ 33 → s'.ρ x = s.ρ x) := by
  set t := min f S with ht
  set s1 := smRun E [.set 33 (v 18), .cset (.lt (v 4) (v 33)) 33 (v 4), .set 19 (k 0)] s with hs1
  have ok1 : smOk E lim P d B [.set 33 (v 18), .cset (.lt (v 4) (v 33)) 33 (v 4), .set 19 (k 0)] s := by
    simp [smOk, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, h4, h7, h18, Function.update_apply]
  have e1 : s1.ρ 19 = 0 ∧ s1.ρ 33 = t ∧ s1.ρ 4 = S ∧ s1.ρ 7 = n ∧ s1.μ = s.μ ∧ s1.r = s.r ∧
      ∀ x, x ≠ 19 → x ≠ 33 → s1.ρ x = s.ρ x := by
    simp only [hs1, smRun, Sm.step, slEv, Cn.b, ht]
    simp [h4, h7, h18, Function.update_apply]
    split_ifs <;> simp_all [Function.update_apply] <;> omega
  obtain ⟨a19, a33, a4, a7, am, ar, ao⟩ := e1
  have htS : t ≤ S := by rw [ht]; exact min_le_right _ _
  have rep := k4Stp_rep (lim := lim) (P := P) (d := d) (B := B) E t (by omega) F₀ s1 0 a19 a33 (by omega)
  obtain ⟨rok, r19, r33, rm, rr, ro⟩ := And.intro rep.1 rep.2
  set s2 := smRun E (List.replicate F₀ h2q3gk4Stp) s1 with hs2
  have e3 : smOk E lim P d B [.cset (.lt (v 19) (k 1)) 19 (k 1), .set 20 ((v 7 +' v 4) +' k 2), .set 22 (k 0)] s2 ∧
      (let s' := smRun E [.cset (.lt (v 19) (k 1)) 19 (k 1), .set 20 ((v 7 +' v 4) +' k 2), .set 22 (k 0)] s2
       s'.ρ 19 = max 1 (s2.ρ 19) ∧ s'.ρ 20 = n+S+2 ∧ s'.ρ 22 = 0 ∧ s'.μ = s2.μ ∧ s'.r = s2.r ∧
         ∀ x, x ≠ 19 → x ≠ 20 → x ≠ 22 → s'.ρ x = s2.ρ x) := by
    have h4' : s2.ρ 4 = S := by rw [ro 4 (by omega), a4]
    have h7' : s2.ρ 7 = n := by rw [ro 7 (by omega), a7]
    refine ⟨?_, ?_⟩
    · simp [smOk, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, h4', h7', Function.update_apply]
      split_ifs <;> simp_all <;> omega
    · simp [smRun, Sm.step, slEv, Cn.b, h4', h7', Function.update_apply]
      split_ifs <;> simp_all [Function.update_apply] <;> omega
  have hsplit : h2q3gk4B1b F₀ = [.set 33 (v 18), .cset (.lt (v 4) (v 33)) 33 (v 4), .set 19 (k 0)] ++
      (List.replicate F₀ h2q3gk4Stp ++ [.cset (.lt (v 19) (k 1)) 19 (k 1), .set 20 ((v 7 +' v 4) +' k 2), .set 22 (k 0)]) := by
    simp [h2q3gk4B1b]
  rw [hsplit, k4_smOk_append, ← hs1, show (List.replicate F₀ h2q3gk4Stp ++ [Sm.cset (.lt (v 19) (k 1)) 19 (k 1), .set 20 ((v 7 +' v 4) +' k 2), .set 22 (k 0)]) = List.replicate F₀ h2q3gk4Stp ++ [Sm.cset (.lt (v 19) (k 1)) 19 (k 1), .set 20 ((v 7 +' v 4) +' k 2), .set 22 (k 0)] from rfl, k4_smOk_append, ← hs2]
  refine ⟨⟨ok1, rok, e3.1⟩, ?_⟩
  simp only [smRun_append E]
  rw [← hs1, ← hs2]
  obtain ⟨b19, b20, b22, bm, br, bo⟩ := e3.2
  refine ⟨?_, b20, b22, ?_, ?_, fun x h1 h2 h3 h4 => ?_⟩
  · rw [b19, r19]; simp only [zero_add]; omega
  · rw [bm, rm, am]
  · rw [br, rr, ar]
  · rw [bo x h1 h2 h3, ro x h1, ao x h1 h4]
theorem k4B2_run (ct pt : ℕ) (hd : d < lim.depth) (s : SlSt) (S Fe Bp : ℕ)
    (h4 : s.ρ 4 = S) (h19 : s.ρ 19 = Fe) (h20 : s.ρ 20 = Bp)
    (hht : ∀ μ live, IMeets lim P pt (d+1) [(S : ℤ), (Fe : ℤ), (Bp : ℤ)] μ live (ct*h2q3gDivTime S Fe)
      (fun ret μ' r' => ret = (min Bp (h2q3gFam Fe S).length : ℕ) ∧ μ' = μ ∧ r' = live)) :
    smOk (h2q3gk4E2 ct) lim P d B (h2q3gk4B2 pt) s ∧
    (let s' := smRun (h2q3gk4E2 ct) (h2q3gk4B2 pt) s
     s'.ρ 21 = min Bp (h2q3gFam Fe S).length ∧ s'.μ = s.μ ∧ s'.r = s.r ∧
       ∀ x, x ≠ 21 → s'.ρ x = s.ρ x) := by
  refine ⟨?_, ?_⟩
  · simp only [smOk, h2q3gk4B2, Sm.ok, Sm.step, slRok, slEv, h4, h19, h20]
    refine ⟨⟨?_, hd, le_rfl, ?_⟩, trivial⟩
    · intro e he; simp at he; rcases he with rfl | rfl | rfl <;> trivial
    · intro r0 hr
      have hv : List.map (fun z : ℕ => (z : ℤ)) (List.map (slEv s.ρ) [v 4, v 19, v 20]) = [(S : ℤ), (Fe : ℤ), (Bp : ℤ)] := by
        simp [slEv, h4, h19, h20]
      rw [hv]
      refine (hht s.μ r0).mono ?_ ?_
      · simp [h2q3gk4E2, slEv, h4, h19]
      · rintro ret μ' r' ⟨h1, h2, h3⟩
        simp [h2q3gk4E2, slEv, h4, h19, h20, h1, h2, h3]
        exact ⟨rfl, hr⟩
  · simp [smRun, h2q3gk4B2, Sm.step, slEv, h4, h19, h20, Function.update_apply, h2q3gk4E2]
    have hg : List.map (slEv s.ρ) [v 4, v 19, v 20] = [S, Fe, Bp] := by simp [slEv, h4, h19, h20]
    rw [hg]
    exact ⟨rfl, fun x a b => absurd b a⟩



end Blocks

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomK4Ph2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry `plan`: phase 2 (`fcap`, the unit count, `tcount`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

/-- The unit count of the candidate. -/
def h2q3gk4Fe (F₀ n S : ℕ) : ℕ := max 1 (min (min F₀ (h2q3gFcap n)) S)

/-- The state after phase 2. -/
def h2q3gk4P2 (cf ct pf pt F₀ : ℕ) (s : SlSt) : SlSt :=
  smRun (h2q3gk4E2 ct) (h2q3gk4B2 pt)
    (smRun h2q3gk4E0 (h2q3gk4B1b F₀) (smRun (h2q3gk4E1 cf) (h2q3gk4B1a pf) s))

theorem k4_ph2 (cf ct pf pt F₀ : ℕ) (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth) (s : SlSt)
    (n S mid : ℕ) (h4 : s.ρ 4 = S) (h7 : s.ρ 7 = n) (h15 : s.ρ 15 = mid)
    (hBn : n+S+2 ≤ B) (hBm : 2*mid ≤ B) (hB2 : 2 ≤ B)
    (hf : ∀ μ live, IMeets lim P pf (d+1) [(n : ℤ)] μ live (cf*(Nat.log 2 n+1))
      (fun ret μ' r' => ret = (h2q3gFcap n : ℤ) ∧ μ' = μ ∧ r' = live))
    (hht : ∀ μ live, IMeets lim P pt (d+1) [(S : ℤ), (h2q3gk4Fe F₀ n S : ℤ), ((n+S+2 : ℕ) : ℤ)] μ live
      (ct*h2q3gDivTime S (h2q3gk4Fe F₀ n S))
      (fun ret μ' r' => ret = (min (n+S+2) (h2q3gFam (h2q3gk4Fe F₀ n S) S).length : ℕ) ∧ μ' = μ ∧ r' = live))
    (r0 : Set ℤ) (hr : s.r ⊆ r0) :
    IEnds lim P d (smStmt (h2q3gk4B1a pf) ;; (smStmt (h2q3gk4B1b F₀) ;; smStmt (h2q3gk4B2 pt)))
      s.σ r0 ((30+cf*(Nat.log 2 n+1)) + ((200+20*F₀) + (30+ct*h2q3gDivTime S (h2q3gk4Fe F₀ n S))))
      (fun σ' r' => σ' = (h2q3gk4P2 cf ct pf pt F₀ s).σ ∧ s.r ⊆ r' ∧
        (h2q3gk4P2 cf ct pf pt F₀ s).ρ 17 = 2*mid ∧ (h2q3gk4P2 cf ct pf pt F₀ s).ρ 19 = h2q3gk4Fe F₀ n S ∧
        (h2q3gk4P2 cf ct pf pt F₀ s).ρ 20 = n+S+2 ∧
        (h2q3gk4P2 cf ct pf pt F₀ s).ρ 21 = min (n+S+2) (h2q3gFam (h2q3gk4Fe F₀ n S) S).length ∧
        (h2q3gk4P2 cf ct pf pt F₀ s).ρ 22 = 0 ∧ (h2q3gk4P2 cf ct pf pt F₀ s).ρ 4 = S ∧
        (h2q3gk4P2 cf ct pf pt F₀ s).ρ 7 = n ∧ (h2q3gk4P2 cf ct pf pt F₀ s).μ = s.μ ∧
        (h2q3gk4P2 cf ct pf pt F₀ s).r = s.r ∧
        ∀ x, x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 33 →
          (h2q3gk4P2 cf ct pf pt F₀ s).ρ x = s.ρ x) := by
  have hk := k4B1a_run (lim := lim) (P := P) (d := d) (B := B) cf pf hB hd s n mid h7 h15 hBm hB2 hf
  obtain ⟨ok1, r17, r18, r1m, r1r, r1o⟩ := hk
  set s1 := smRun (h2q3gk4E1 cf) (h2q3gk4B1a pf) s with hs1
  have hk2 := k4B1b_run (lim := lim) (P := P) (d := d) (B := B) h2q3gk4E0 F₀ s1 n S (h2q3gFcap n)
    (by rw [r1o 4 (by omega) (by omega), h4]) (by rw [r1o 7 (by omega) (by omega), h7]) r18 hBn
  obtain ⟨ok2, q19, q20, q22, q2m, q2r, q2o⟩ := hk2
  set s2 := smRun h2q3gk4E0 (h2q3gk4B1b F₀) s1 with hs2
  have e4 : s2.ρ 4 = S := by rw [q2o 4 (by omega) (by omega) (by omega) (by omega), r1o 4 (by omega) (by omega), h4]
  have e7 : s2.ρ 7 = n := by rw [q2o 7 (by omega) (by omega) (by omega) (by omega), r1o 7 (by omega) (by omega), h7]
  have e19 : s2.ρ 19 = h2q3gk4Fe F₀ n S := by rw [q19]; unfold h2q3gk4Fe; omega
  have hk3 := k4B2_run (lim := lim) (P := P) (d := d) (B := B) ct pt hd s2 S (h2q3gk4Fe F₀ n S) (n+S+2)
    e4 e19 q20 hht
  obtain ⟨ok3, t21, t3m, t3r, t3o⟩ := hk3
  have c1 := k4cost_B1a cf pf n s (by rw [h7])
  have c2 := k4cost_B1b h2q3gk4E0 F₀ s1
  have c3 := k4cost_B2 ct pt S (h2q3gk4Fe F₀ n S) s2 e4 e19
  refine IEnds.seq _ ((smIEnds (h2q3gk4E1 cf) (lim := lim) (P := P) (d := d) hB _ s r0 hr ok1).mono c1
    (fun σ r h => h)) ?_ (by omega)
  rintro σ1 r1' ⟨rfl, hr1'⟩
  refine IEnds.seq _ ((smIEnds h2q3gk4E0 (lim := lim) (P := P) (d := d) hB _ s1 r1' hr1' ok2).mono c2
    (fun σ r h => h)) ?_ (by omega)
  rintro σ2 r2' ⟨rfl, hr2'⟩
  refine ((smIEnds (h2q3gk4E2 ct) (lim := lim) (P := P) (d := d) hB _ s2 r2' hr2' ok3).mono (by omega) ?_)
  rintro σ3 r3' ⟨rfl, hr3'⟩
  have key : h2q3gk4P2 cf ct pf pt F₀ s = smRun (h2q3gk4E2 ct) (h2q3gk4B2 pt) s2 := rfl
  rw [key]
  set s3 := smRun (h2q3gk4E2 ct) (h2q3gk4B2 pt) s2 with hs3
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← r1r, ← q2r, ← t3r]; exact hr3'
  · rw [t3o 17 (by omega), q2o 17 (by omega) (by omega) (by omega) (by omega), r17]
  · rw [t3o 19 (by omega), e19]
  · rw [t3o 20 (by omega), q20]
  · exact t21
  · rw [t3o 22 (by omega), q22]
  · rw [t3o 4 (by omega), e4]
  · rw [t3o 7 (by omega), e7]
  · rw [t3m, q2m, r1m]
  · rw [t3r, q2r, r1r]
  · intro x h17 h18 h19 h20 h21 h22 h33
    rw [t3o x h21, q2o x h19 h20 h22 h33, r1o x h17 h18]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomK4Blk2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section Blocks

variable {lim : Limits} {P : Program} {d B : ℕ}

def h2q3gk4Mx (S Fe j : ℕ) : ℕ := (List.range j).foldl (fun a f => max a (propShare S Fe f)) 0

theorem k4L2_iter (cs ps : ℕ) (s0 : SlSt) (S Fe : ℕ) (h4 : s0.ρ 4 = S) (h19 : s0.ρ 19 = Fe)
    (h22 : s0.ρ 22 = 0) :
    ∀ j, (smIter (h2q3gk4E3 cs) (h2q3gk4L2 ps) 23 s0 j).ρ 4 = S ∧
      (smIter (h2q3gk4E3 cs) (h2q3gk4L2 ps) 23 s0 j).ρ 19 = Fe ∧
      (smIter (h2q3gk4E3 cs) (h2q3gk4L2 ps) 23 s0 j).ρ 22 = h2q3gk4Mx S Fe j ∧
      (smIter (h2q3gk4E3 cs) (h2q3gk4L2 ps) 23 s0 j).ρ 23 = j ∧
      (smIter (h2q3gk4E3 cs) (h2q3gk4L2 ps) 23 s0 j).μ = s0.μ ∧
      (smIter (h2q3gk4E3 cs) (h2q3gk4L2 ps) 23 s0 j).r = s0.r ∧
      ∀ x, x ≠ 22 → x ≠ 23 → x ≠ 24 → (smIter (h2q3gk4E3 cs) (h2q3gk4L2 ps) 23 s0 j).ρ x = s0.ρ x := by
  intro j
  induction j with
  | zero =>
    simp [smIter, h4, h19, h22, h2q3gk4Mx, Function.update_apply]
    intro x a b c; simp [a, b, c]
  | succ j ih =>
    obtain ⟨i4, i19, i22, i23, im, ir, io⟩ := ih
    simp only [smIter]
    generalize smIter (h2q3gk4E3 cs) (h2q3gk4L2 ps) 23 s0 j = s at *
    have hmx : h2q3gk4Mx S Fe (j+1) = max (h2q3gk4Mx S Fe j) (propShare S Fe j) := by
      simp [h2q3gk4Mx, List.range_succ]
    simp [smRun, h2q3gk4L2, Sm.step, slEv, Cn.b, i4, i19, i22, i23, im, ir, Function.update_apply,
      h2q3gk4E3, hmx]
    split_ifs <;> simp [Function.update_apply, i4, i19] <;> refine ⟨by omega, fun x a b c => ?_⟩ <;> simp [a, b, c, io x a b c]


theorem k4L2_ok (cs ps : ℕ) (hd : d < lim.depth) (s : SlSt) (S Fe j : ℕ) (h4 : s.ρ 4 = S)
    (h19 : s.ρ 19 = Fe) (h23 : s.ρ 23 = j)
    (hsh : ∀ (f : ℕ) μ live, IMeets lim P ps (d+1) [(S : ℤ), (Fe : ℤ), (f : ℤ)] μ live
      (cs*h2q3gDivTime S Fe) (fun ret μ' r' => ret = (propShare S Fe f : ℕ) ∧ μ' = μ ∧ r' = live)) :
    smOk (h2q3gk4E3 cs) lim P d B (h2q3gk4L2 ps) s := by
  simp only [smOk, h2q3gk4L2, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b]
  refine ⟨⟨?_, hd, le_rfl, ?_⟩, ?_⟩
  · intro e he; simp at he; rcases he with rfl | rfl | rfl <;> trivial
  · intro r0 hr
    have hv : List.map (fun z : ℕ => (z : ℤ)) (List.map (slEv s.ρ) [v 4, v 19, v 23]) = [(S : ℤ), (Fe : ℤ), (j : ℤ)] := by
      simp [slEv, h4, h19, h23]
    have hg : List.map (slEv s.ρ) [v 4, v 19, v 23] = [S, Fe, j] := by simp [slEv, h4, h19, h23]
    rw [hv]
    refine (hsh j s.μ r0).mono ?_ ?_
    · simp [h2q3gk4E3, hg]
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      simp only [h2q3gk4E3, hg]
      exact ⟨by simpa using h1, h2, by rw [h3]; exact hr⟩
  · simp


theorem k4_min_mul (x Bp c : ℕ) (hc : 1 ≤ c) : min (min x Bp * c) Bp = min (x*c) Bp := by
  by_cases h : x ≤ Bp
  · rw [min_eq_left h]
  · have h1 : min x Bp = Bp := min_eq_right (by omega)
    rw [h1]
    have h2 : Bp ≤ Bp*c := Nat.le_mul_of_pos_right _ hc
    have h3 : Bp ≤ x*c := le_trans (by omega) (Nat.le_mul_of_pos_right x hc)
    rw [min_eq_right h2, min_eq_right h3]

theorem k4C_run (E : SmEnv) (s : SlSt) (nm T' : ℕ) (h21 : s.ρ 21 = T') (h22 : s.ρ 22 = nm)
    (hB : nm+1 ≤ B) :
    smOk E lim P d B h2q3gk4C s ∧
    (let s' := smRun E h2q3gk4C s
     s'.ρ 25 = nm+1 ∧ s'.ρ 26 = T' ∧ s'.μ = s.μ ∧ s'.r = s.r ∧
       ∀ x, x ≠ 25 → x ≠ 26 → s'.ρ x = s.ρ x) := by
  refine ⟨?_, ?_⟩
  · simp [smOk, h2q3gk4C, Sm.ok, Sm.step, slRok, slEv, h21, h22, hB]
    omega
  · simp [smRun, h2q3gk4C, Sm.step, slEv, h21, h22, Function.update_apply]
    intro x a b; simp [a, b]

theorem k4L3_iter (E : SmEnv) (s0 : SlSt) (Bp c a0 : ℕ) (h20 : s0.ρ 20 = Bp) (h25 : s0.ρ 25 = c)
    (h26 : s0.ρ 26 = a0) (hc : 1 ≤ c) (ha : a0 ≤ Bp) :
    ∀ j, (smIter E h2q3gk4L3 27 s0 j).ρ 20 = Bp ∧ (smIter E h2q3gk4L3 27 s0 j).ρ 25 = c ∧
      (smIter E h2q3gk4L3 27 s0 j).ρ 26 = min (a0*c^j) Bp ∧
      (smIter E h2q3gk4L3 27 s0 j).ρ 27 = j ∧ (smIter E h2q3gk4L3 27 s0 j).μ = s0.μ ∧
      (smIter E h2q3gk4L3 27 s0 j).r = s0.r ∧
      ∀ x, x ≠ 26 → x ≠ 27 → (smIter E h2q3gk4L3 27 s0 j).ρ x = s0.ρ x := by
  intro j
  induction j with
  | zero =>
    simp [smIter, h20, h25, h26, Function.update_apply, min_eq_left ha]
    intro x a b; simp [a, b]
  | succ j ih =>
    obtain ⟨i20, i25, i26, i27, im, ir, io⟩ := ih
    simp only [smIter]
    generalize smIter E h2q3gk4L3 27 s0 j = s at *
    have hpw : a0*c^(j+1) = a0*c^j*c := by ring
    have hmm := k4_min_mul (a0*c^j) Bp c hc
    have hml : min (a0*c^j) Bp * c ≤ a0*c^j*c := Nat.mul_le_mul_right c (min_le_left _ _)
    simp [smRun, h2q3gk4L3, Sm.step, slEv, Cn.b, i20, i25, i26, i27, im, ir, Function.update_apply, hpw]
    split_ifs <;> simp_all [Function.update_apply]
    all_goals omega


theorem k4L3_ok (E : SmEnv) (s : SlSt) (Bp c a0 j : ℕ) (h20 : s.ρ 20 = Bp) (h25 : s.ρ 25 = c)
    (h26 : s.ρ 26 = min (a0*c^j) Bp) (hBc : Bp*c ≤ B) :
    smOk E lim P d B h2q3gk4L3 s := by
  have : min (a0*c^j) Bp * c ≤ Bp*c := Nat.mul_le_mul_right c (min_le_right _ _)
  simp [smOk, h2q3gk4L3, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, h20, h25, h26]
  omega


theorem k4D_run (E : SmEnv) (Lv : ℕ) (s : SlSt) (out S R m2 n Fe T' nm acc : ℕ)
    (h1 : s.ρ 1 = out) (h4 : s.ρ 4 = S) (h7 : s.ρ 7 = n) (h10 : s.ρ 10 = R) (h17 : s.ρ 17 = m2)
    (h19 : s.ρ 19 = Fe) (h21 : s.ρ 21 = T') (h22 : s.ρ 22 = nm) (h26 : s.ρ 26 = acc)
    (hBn : n+S+1 ≤ B) (hLv : Lv ≤ B) (hsp : out+8 ≤ lim.space) (hB7 : 8 ≤ B)
    (hspB : lim.space ≤ B) :
    smOk E lim P d B (h2q3gk4D Lv) s ∧
    (let s' := smRun E (h2q3gk4D Lv) s
     (∀ i < 8, s'.μ (out+i) = (([S, R, m2, n, if n+S+1 < acc then 1 else Fe,
        if n+S+1 < acc then 1 else T', if n+S+1 < acc then 0 else Lv,
        if n+S+1 < acc then S else nm].getD i 0 : ℕ) : ℤ)) ∧
     (∀ y, (y < out ∨ out+8 ≤ y) → s'.μ y = s.μ y) ∧ s.r ⊆ s'.r ∧
     ∀ i < 8, ((out+i : ℕ) : ℤ) ∈ s'.r) := by
  by_cases hc : n+S+1 < acc <;>
  · refine ⟨?_, ?_⟩
    · simp [smOk, h2q3gk4D, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, h1, h4, h7, h10, h17, h19, h21,
        h22, h26, hc, Function.update_apply]
      omega
    · simp only [smRun, h2q3gk4D, Sm.step, slEv, Cn.b]
      simp [h1, h4, h7, h10, h17, h19, h21, h22, h26, hc, Function.update_apply]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi
        interval_cases i <;> simp (config := {failIfUnchanged := false})
      · intro y hy
        repeat rw [if_neg (by omega)]
      · intro z hz
        simp only [Set.mem_insert_iff]
        iterate 8 right
        exact hz
      · intro i hi
        interval_cases i <;> simp


end Blocks

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomK4Ph3` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry `plan`: phase 3 (the loop over the unit sizes)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

/-- The state after the `nmax` loop. -/
def h2q3gk4P3 (cs ps Fe : ℕ) (s : SlSt) : SlSt := smIter (h2q3gk4E3 cs) (h2q3gk4L2 ps) 23 s Fe

theorem k4_ph3 (cs ps : ℕ) (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth) (s : SlSt)
    (S Fe : ℕ) (h4 : s.ρ 4 = S) (h19 : s.ρ 19 = Fe) (h22 : s.ρ 22 = 0) (hFB : Fe ≤ B)
    (hsh : ∀ (f : ℕ) μ live, IMeets lim P ps (d+1) [(S : ℤ), (Fe : ℤ), (f : ℤ)] μ live
      (cs*h2q3gDivTime S Fe) (fun ret μ' r' => ret = (propShare S Fe f : ℕ) ∧ μ' = μ ∧ r' = live))
    (r0 : Set ℤ) (hr : s.r ⊆ r0) :
    IEnds lim P d (Stmt.for 23 (v 19) (smStmt (h2q3gk4L2 ps))) s.σ r0
      (Fe*(70+cs*h2q3gDivTime S Fe)+10)
      (fun σ' r' => σ' = (h2q3gk4P3 cs ps Fe s).σ ∧ s.r ⊆ r' ∧
        (h2q3gk4P3 cs ps Fe s).ρ 22 = h2q3gNmax S Fe ∧ (h2q3gk4P3 cs ps Fe s).ρ 4 = S ∧
        (h2q3gk4P3 cs ps Fe s).ρ 19 = Fe ∧ (h2q3gk4P3 cs ps Fe s).μ = s.μ ∧
        (h2q3gk4P3 cs ps Fe s).r = s.r ∧
        ∀ x, x ≠ 22 → x ≠ 23 → x ≠ 24 → (h2q3gk4P3 cs ps Fe s).ρ x = s.ρ x) := by
  have hit := k4L2_iter cs ps s S Fe h4 h19 h22
  have hfor := smFor_iends (h2q3gk4E3 cs) (lim := lim) (P := P) (d := d) hB 23 (v 19) Fe
    (h2q3gk4L2 ps) s r0 hr (by simp [h2q3gk4L2, Sm.dest]) ?_ ?_ ?_
  · refine hfor.mono ?_ ?_
    · have hk := k4_forcost Fe (70+cs*h2q3gDivTime S Fe) (Expr.cost (v 19))
        (fun j => smCost (h2q3gk4E3 cs) (h2q3gk4L2 ps) (smIter (h2q3gk4E3 cs) (h2q3gk4L2 ps) 23 s j))
        (fun j hj => by
          obtain ⟨i4, i19, -⟩ := hit j
          have := k4cost_L2 cs ps S Fe _ i4 i19
          simp [Expr.cost] at this ⊢
          omega)
      simp [Expr.cost] at hk ⊢
      omega
    · rintro σ' r' ⟨rfl, hr'⟩
      obtain ⟨i4, i19, i22, i23, im, ir, io⟩ := hit Fe
      exact ⟨rfl, ir ▸ hr', i22, i4, i19, im, ir, io⟩
  · intro j hj
    obtain ⟨i4, i19, -⟩ := hit j
    simp [slRok, slEv, i19]
  · intro j hj
    obtain ⟨i4, i19, i22, i23, -⟩ := hit j
    exact k4L2_ok cs ps hd _ S Fe j i4 i19 i23 hsh
  · exact le_trans (by exact_mod_cast hFB) hB

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomK4Ph4` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry `plan`: phase 4 (the cap test and the stores)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem k4_ph4 (Lv : ℕ) (hB : (B : ℤ) ≤ lim.word) (s : SlSt) (out S R m2 n Fe T' nm Bp : ℕ)
    (h1 : s.ρ 1 = out) (h4 : s.ρ 4 = S) (h7 : s.ρ 7 = n) (h10 : s.ρ 10 = R) (h17 : s.ρ 17 = m2)
    (h19 : s.ρ 19 = Fe) (h20 : s.ρ 20 = Bp) (h21 : s.ρ 21 = T') (h22 : s.ρ 22 = nm)
    (hBp : Bp = n+S+2) (hT : T' ≤ Bp) (hnm : Bp*(nm+1) ≤ B) (hK : Fe*(Lv+1) ≤ B)
    (hLv : Lv+1 ≤ B) (hBn : n+S+1 ≤ B) (hsp : out+8 ≤ lim.space) (hB7 : 8 ≤ B)
    (hspB : lim.space ≤ B) (r0 : Set ℤ) (hr : s.r ⊆ r0) :
    IEnds lim P d (smStmt h2q3gk4C ;; (Stmt.for 27 (v 19 *' k (Lv+1)) (smStmt h2q3gk4L3) ;;
      smStmt (h2q3gk4D Lv))) s.σ r0 (40 + ((Fe*(Lv+1)*60+10) + 400))
      (fun σ' r' =>
        (∀ i < 8, σ'.mem (out+i) = (([S, R, m2, n,
          if n+S+1 < min (T'*(nm+1)^(Fe*(Lv+1))) Bp then 1 else Fe,
          if n+S+1 < min (T'*(nm+1)^(Fe*(Lv+1))) Bp then 1 else T',
          if n+S+1 < min (T'*(nm+1)^(Fe*(Lv+1))) Bp then 0 else Lv,
          if n+S+1 < min (T'*(nm+1)^(Fe*(Lv+1))) Bp then S else nm].getD i 0 : ℕ) : ℤ)) ∧
        (∀ y, (y < out ∨ out+8 ≤ y) → σ'.mem y = s.μ y) ∧ s.r ⊆ r' ∧
        ∀ i < 8, ((out+i : ℕ) : ℤ) ∈ r') := by
  have hB1 : 1 ≤ B := by omega
  have hc1 : nm+1 ≤ B := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hnm
  obtain ⟨okC, c25, c26, cm, cr, co⟩ := k4C_run (lim := lim) (P := P) (d := d) (B := B) h2q3gk4E0 s nm T' h21 h22 hc1
  set s1 := smRun h2q3gk4E0 h2q3gk4C s with hs1
  have e20 : s1.ρ 20 = Bp := by rw [co 20 (by omega) (by omega), h20]
  have hit := k4L3_iter h2q3gk4E0 s1 Bp (nm+1) T' e20 c25 c26 (by omega) hT
  set N := Fe*(Lv+1) with hN
  set s2 := smIter h2q3gk4E0 h2q3gk4L3 27 s1 N with hs2
  obtain ⟨j20, j25, j26, j27, jm, jr, jo⟩ := hit N
  have hbase : ∀ x, x ≠ 25 → x ≠ 26 → x ≠ 27 → s2.ρ x = s.ρ x := fun x a b c => by
    rw [jo x b c, co x a b]
  have hhi : ∀ j ≤ N, slRok (smIter h2q3gk4E0 h2q3gk4L3 27 s1 j).ρ B (v 19 *' k (Lv+1)) ∧
      slEv (smIter h2q3gk4E0 h2q3gk4L3 27 s1 j).ρ (v 19 *' k (Lv+1)) = N := by
    intro j hj
    obtain ⟨i20, i25, i26, i27, im, ir, io⟩ := hit j
    have : (smIter h2q3gk4E0 h2q3gk4L3 27 s1 j).ρ 19 = Fe := by
      rw [io 19 (by omega) (by omega), co 19 (by omega) (by omega), h19]
    simp [slRok, slEv, this, hN]
    omega
  have hok : ∀ j < N, smOk h2q3gk4E0 lim P d B h2q3gk4L3 (smIter h2q3gk4E0 h2q3gk4L3 27 s1 j) := by
    intro j hj
    obtain ⟨i20, i25, i26, i27, im, ir, io⟩ := hit j
    exact k4L3_ok h2q3gk4E0 _ Bp (nm+1) T' j i20 i25 i26 hnm
  have hn : (N : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hK) hB
  have hfor := fun r (h : s1.r ⊆ r) => smFor_iends h2q3gk4E0 (lim := lim) (P := P) (d := d) hB 27
    (v 19 *' k (Lv+1)) N h2q3gk4L3 s1 r h (by simp [h2q3gk4L3, Sm.dest]) hhi hok hn
  · have hD := k4D_run (lim := lim) (P := P) (d := d) (B := B) h2q3gk4E0 Lv s2 out S R m2 n Fe T' nm
      (min (T'*(nm+1)^N) Bp)
      (by rw [hbase 1 (by omega) (by omega) (by omega), h1]) (by rw [hbase 4 (by omega) (by omega) (by omega), h4])
      (by rw [hbase 7 (by omega) (by omega) (by omega), h7]) (by rw [hbase 10 (by omega) (by omega) (by omega), h10])
      (by rw [hbase 17 (by omega) (by omega) (by omega), h17]) (by rw [hbase 19 (by omega) (by omega) (by omega), h19])
      (by rw [hbase 21 (by omega) (by omega) (by omega), h21]) (by rw [hbase 22 (by omega) (by omega) (by omega), h22])
      j26 (by omega) (by omega) hsp hB7 hspB
    obtain ⟨okD, d1, d2, d3, d4⟩ := hD
    refine IEnds.seq 40 ((smIEnds h2q3gk4E0 (lim := lim) (P := P) (d := d) hB _ s r0 hr okC).mono
      (k4cost_C _ _) (fun σ r h => h)) ?_ (by omega)
    rintro σ1 r1' ⟨rfl, hr1'⟩
    refine IEnds.seq (N*60+10) ((hfor r1' (by rw [hs1, cr]; exact hr1')).mono ?_ (fun σ r h => h)) ?_ (by omega)
    · have hk := k4_forcost N 60 (Expr.cost (v 19 *' k (Lv+1)))
        (fun j => smCost h2q3gk4E0 h2q3gk4L3 (smIter h2q3gk4E0 h2q3gk4L3 27 s1 j))
        (fun j hj => by
          have := k4cost_L3 h2q3gk4E0 (smIter h2q3gk4E0 h2q3gk4L3 27 s1 j)
          simp [Expr.cost] at this ⊢
          omega)
      simp [Expr.cost] at hk ⊢
      omega
    · rintro σ2 r2' ⟨rfl, hr2'⟩
      refine ((smIEnds h2q3gk4E0 (lim := lim) (P := P) (d := d) hB _ s2 r2' hr2' okD).mono
        (le_trans (k4cost_D _ _ _) (by omega)) ?_)
      rintro σ3 r3' ⟨rfl, hr3'⟩
      refine ⟨d1, fun y hy => ?_, ?_, fun i hi => hr3' (d4 i hi)⟩
      · exact (d2 y hy).trans (by rw [jm, cm])
      · exact (by rw [← cr, ← jr] : s.r ⊆ s2.r).trans (d3.trans hr3')

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomK4Time` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry `plan`: the clock
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The exact steps of the plan body, as a bound. -/
def h2q3gk4Tot (cf cs ct F₀ Lv S n Fe : ℕ) : ℕ :=
  400 + (60*S+10) + (30+cf*(Nat.log 2 n+1)) + (200+20*F₀) + (30+ct*h2q3gDivTime S Fe) +
    (Fe*(70+cs*h2q3gDivTime S Fe)+10) + 40 + (Fe*(Lv+1)*60+10) + 400

/-- The clock constant. -/
def h2q3gk4c (cf cs ct len : ℕ) : ℕ := 3000+cf+2*ct+2*cs+60*(len+1)

theorem h2q3gk4_time (cf cs ct F₀ Lv len S n Fe : ℕ) (hS : S ≤ 22*Nat.log 2 n) (hFe : Fe ≤ F₀+1)
    (hL : Lv+1 ≤ len+1) :
    h2q3gk4Tot cf cs ct F₀ Lv S n Fe ≤ h2q3gk4c cf cs ct len * h2q3gPlanTime F₀ S n := by
  unfold h2q3gk4Tot h2q3gk4c h2q3gPlanTime h2q3gDivTime
  set a := Nat.log 2 (S+1)+2 with ha
  set lg := Nat.log 2 n with hlg
  set N := F₀+1 with hN
  have ha2 : 2 ≤ a := by omega
  have hN1 : 1 ≤ N := by omega
  set X := N*N*a with hX
  have hX1 : N*N ≤ X := by rw [hX]; nlinarith
  have hPT : (F₀+1)*((F₀+1)*a)+(F₀+1)*(F₀+1)+lg+8 = X+N*N+lg+8 := by rw [hX, hN]; ring
  rw [hPT]
  set PT := X+N*N+lg+8 with hPTd
  have hlgPT : lg+1 ≤ PT := by omega
  have hXPT : X ≤ PT := by omega
  have hNN : N*N ≤ PT := by omega
  have hNPT : N ≤ PT := by nlinarith
  have hDT : (Fe+1)*a ≤ 2*X := by
    have : Fe+1 ≤ 2*N := by omega
    calc (Fe+1)*a ≤ (2*N)*a := Nat.mul_le_mul_right _ this
      _ ≤ 2*(N*N)*a := by nlinarith
      _ = 2*X := by rw [hX]; ring
  have hFD : Fe*((Fe+1)*a) ≤ 2*X := by
    calc Fe*((Fe+1)*a) ≤ N*((Fe+1)*a) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ N*(2*N*a) := Nat.mul_le_mul_left _ (by
          have : Fe+1 ≤ 2*N := by omega
          exact Nat.mul_le_mul_right _ this)
      _ = 2*X := by rw [hX]; ring
  have hK : Fe*(Lv+1) ≤ (len+1)*(N*N) := by
    calc Fe*(Lv+1) ≤ N*(len+1) := Nat.mul_le_mul (by omega) hL
      _ = (len+1)*N := by ring
      _ ≤ (len+1)*(N*N) := Nat.mul_le_mul_left _ (Nat.le_mul_self N)
  have e1 : cf*(lg+1) ≤ cf*PT := Nat.mul_le_mul_left _ hlgPT
  have e2 : ct*((Fe+1)*a) ≤ ct*(2*X) := Nat.mul_le_mul_left _ hDT
  have e3 : cs*(Fe*((Fe+1)*a)) ≤ cs*(2*X) := Nat.mul_le_mul_left _ hFD
  have e4 : Fe*(Lv+1)*60 ≤ 60*((len+1)*PT) := by
    calc Fe*(Lv+1)*60 ≤ (len+1)*(N*N)*60 := Nat.mul_le_mul_right _ hK
      _ ≤ (len+1)*PT*60 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hNN)
      _ = _ := by ring
  have e5 : cs*(2*X) ≤ cs*(2*PT) := Nat.mul_le_mul_left _ (by omega)
  have e6 : ct*(2*X) ≤ ct*(2*PT) := Nat.mul_le_mul_left _ (by omega)
  have e7 : Fe*(70+cs*((Fe+1)*a)) = 70*Fe + cs*(Fe*((Fe+1)*a)) := by ring
  rw [e7]
  have e8 : 70*Fe ≤ 70*PT := by omega
  nlinarith [e1, e2, e3, e4, e5, e6, e8]

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomKUnitMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- The partial sum of the first `t` sizes. -/
def h2q3gkuQ (C : MixCert) (t : ℕ) : ℚ := (C.g.sizes.take t).sum

/-- The literal pair `(num, den)` of the partial sum. -/
def h2q3gkuPair (C : MixCert) (t : ℕ) : ℕ × ℕ := ((h2q3gkuQ C t).num.toNat, (h2q3gkuQ C t).den)

/-- The literals of the program. -/
def h2q3gkuPs (C : MixCert) : List (ℕ × ℕ) :=
  (List.range C.g.sizes.length).map (h2q3gkuPair C)

theorem h2q3gku_ps_length (C : MixCert) : (h2q3gkuPs C).length = C.g.sizes.length := by
  simp [h2q3gkuPs]

theorem h2q3gku_ps_get (C : MixCert) {t : ℕ} (ht : t < C.g.sizes.length) :
    (h2q3gkuPs C).getD t (0,0) = h2q3gkuPair C t := by
  simp [h2q3gkuPs, List.getD_eq_getElem?_getD, ht]

theorem h2q3gku_nonneg (C : MixCert) : ∀ x ∈ C.g.sizes, 0 ≤ x := by
  intro x hx
  obtain ⟨i, rfl⟩ := List.get_of_mem hx
  exact C.nonneg i

theorem h2q3gku_Q_nonneg (C : MixCert) (t : ℕ) : 0 ≤ h2q3gkuQ C t :=
  List.sum_nonneg (fun x hx => h2q3gku_nonneg C x (List.mem_of_mem_take hx))

theorem h2q3gku_Q_le_one (C : MixCert) (t : ℕ) : h2q3gkuQ C t ≤ 1 := by
  have h := List.sum_take_add_sum_drop C.g.sizes t
  have h2 : 0 ≤ (C.g.sizes.drop t).sum :=
    List.sum_nonneg (fun x hx => h2q3gku_nonneg C x (List.mem_of_mem_drop hx))
  unfold h2q3gkuQ
  linarith [C.hs]

theorem h2q3gku_den_dvd (l : List ℚ) : (l.sum).den ∣ (l.map fun q => q.den).prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.sum_cons, List.map_cons, List.prod_cons]
    exact (Rat.add_den_dvd q l.sum).trans (Nat.mul_dvd_mul_left _ ih)

theorem h2q3gku_den_le (C : MixCert) (t : ℕ) : (h2q3gkuQ C t).den ≤ h2q3gDen C := by
  have h1 : (h2q3gkuQ C t).den ∣ ((C.g.sizes.take t).map fun q => q.den).prod :=
    h2q3gku_den_dvd _
  have h2 : ((C.g.sizes.take t).map fun q => q.den).prod ∣ h2q3gDen C := by
    unfold h2q3gDen
    have := List.prod_take_mul_prod_drop (C.g.sizes.map fun q => q.den) t
    refine ⟨((C.g.sizes.map fun q => q.den).drop t).prod, ?_⟩
    rw [← this, List.map_take]
  have hpos : 0 < h2q3gDen C := by
    unfold h2q3gDen
    apply List.prod_pos
    intro a ha
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
    exact q.den_pos
  exact Nat.le_of_dvd hpos (h1.trans h2)

theorem h2q3gku_num_le (C : MixCert) (t : ℕ) : (h2q3gkuQ C t).num.toNat ≤ (h2q3gkuQ C t).den := by
  have h0 := h2q3gku_Q_nonneg C t
  have h1 := h2q3gku_Q_le_one C t
  have hn : 0 ≤ (h2q3gkuQ C t).num := Rat.num_nonneg.mpr h0
  have : (h2q3gkuQ C t).num ≤ (h2q3gkuQ C t).den := by
    have hd : (0 : ℚ) < (h2q3gkuQ C t).den := by exact_mod_cast (h2q3gkuQ C t).den_pos
    have hq1 : ((h2q3gkuQ C t).num : ℚ)/(h2q3gkuQ C t).den ≤ 1 := by
      rw [Rat.num_div_den]; exact h1
    exact_mod_cast (div_le_one hd).mp hq1
  omega

theorem h2q3gku_size (C : MixCert) (h t : ℕ) :
    h2q3gSizeAt C h t = (h2q3gkuPair C t).1*h/(h2q3gkuPair C t).2 := by
  unfold h2q3gSizeAt
  have h0 := h2q3gku_Q_nonneg C t
  set q := h2q3gkuQ C t with hq
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr h0
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have e : (q.num.toNat : ℚ) = (q.num : ℚ) := by
    have : ((q.num.toNat : ℤ) : ℚ) = (q.num : ℚ) := by rw [Int.toNat_of_nonneg hn]
    exact_mod_cast this
  have hqe : q = (q.num.toNat : ℚ)/(q.den : ℚ) := by
    rw [e]; exact (Rat.num_div_den q).symm
  have : (q*(h : ℚ)) = ((q.num.toNat*h : ℕ) : ℚ)/(q.den : ℚ) := by
    conv_lhs => rw [hqe]
    push_cast; ring
  show ⌊q*(h : ℚ)⌋₊ = _
  rw [this, Nat.floor_div_eq_div]
  rfl

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomKPickZ` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Zero the `F` counters at `w`: registers `1 = F`, `5 = w`, loop variable `11`. -/
def h2q3gkpZ : Stmt := Stmt.for 11 (v 1) (.store (v 5 +' v 11) (k 0))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3gkpZ_iends (σ : State) (r : Set ℤ) (F w : ℕ) (hS : Std lim) (h1 : σ.loc 1 = F)
    (h5 : σ.loc 5 = w) (hsp : w+F ≤ lim.space) :
    IEnds lim P d h2q3gkpZ σ r (13*F+6) fun σ' r' =>
      (∀ x, x ≠ 11 → σ'.loc x = σ.loc x) ∧ (∀ y, (y < w ∨ w+F ≤ y) → σ'.mem y = σ.mem y) ∧
      (∀ f < F, σ'.mem (w+f) = 0) ∧ r ⊆ r' ∧ ∀ f < F, ((w+f : ℕ) : ℤ) ∈ r' := by
  have hsw := hS.space_le
  have h100 := hS.const_le
  have hFw : (F : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : F ≤ lim.space)) hsw
  unfold h2q3gkpZ
  refine IEnds.for (i := 11) (hi := v 1)
    (fun j σ' r' => (∀ x, x ≠ 11 → σ'.loc x = σ.loc x) ∧ (∀ y, (y < w ∨ w+j ≤ y) → σ'.mem y = σ.mem y) ∧
      (∀ f < j, σ'.mem (w+f) = 0) ∧ r ⊆ r' ∧ ∀ f < j, ((w+f : ℕ) : ℤ) ∈ r') F 5 ?_ ?_ ?_ ?_ hFw ?_
  · refine ⟨fun x hx => by simp [Function.update_apply, hx], fun y hy => rfl, fun f hf => by omega,
      subset_rfl, fun f hf => by omega⟩
  · rintro j σ' r' hj hc ⟨a1, a2, a3, a4, a5⟩
    have e1 : σ'.loc 1 = F := by rw [a1 1 (by omega), h1]
    have e5 : σ'.loc 5 = w := by rw [a1 5 (by omega), h5]
    have hav : (v 5 +' v 11).val σ' = ((w+j : ℕ) : ℤ) := by simp [Expr.val, Op.eval, e5, hc]
    have hlt : w+j < lim.space := by omega
    have hsafe : (v 5 +' v 11).Safe lim σ' := by
      simp only [Expr.Safe, Expr.val, Op.eval, e5, hc]
      refine ⟨trivial, trivial, ?_⟩
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (by exact_mod_cast (by omega : w+j ≤ lim.space)) hsw
    refine IEnds.store hsafe (by simp [Expr.Safe]; omega)
      (by rw [hav]; exact ⟨by positivity, by exact_mod_cast hlt⟩) (reads_reg rfl) (reads_reg rfl)
      (by simp [Expr.cost]) ?_
    rw [hav]
    simp only [Int.toNat_natCast, Expr.val]
    refine ⟨by simp [hc], ?_⟩
    refine ⟨fun x hx => by simp [Function.update_apply, hx, a1 x hx], ?_, ?_, ?_, ?_⟩
    · intro y hy
      simp only [Function.update_apply]
      have : y ≠ w+j := by omega
      simp [this]
      exact a2 y (by omega)
    · intro f hf
      simp only [Function.update_apply]
      by_cases hfj : f = j
      · subst hfj; simp
      · have : f ≠ j := hfj
        simp [this]
        exact a3 f (by omega)
    · exact a4.trans (Set.subset_insert _ _)
    · intro f hf
      by_cases hfj : f = j
      · subst hfj; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (a5 f (by omega))
  · rintro σ' r' hc ⟨a1, a2, a3, a4, a5⟩
    exact ⟨a1, fun y hy => a2 y hy, a3, a4, a5⟩
  · rintro j σ' r' hj hc ⟨a1, a2, a3, a4, a5⟩
    refine ⟨by simp [Expr.Safe], by simp [Expr.val, a1 1 (by omega), h1], reads_reg rfl⟩
  · simp [Expr.cost]; omega

end
end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomKShareRound` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The call oracle of `share`: the division procedure at `dv`. -/
def h2q3gkO (dv : ℕ) (p : ℕ) (vals : List ℕ) : ℕ :=
  if p = dv then vals.getD 0 0 / vals.getD 1 0 else 0

def h2q3gkT (dv : ℕ) (p : ℕ) (vals : List ℕ) : ℕ :=
  if p = dv then 40*(vals.getD 2 0+1) else 0

/-- One halving step. Registers: `0 X, 1 F, 2 f, 5 mX, 7 mF, 8 h, 9 w, 10 q`. -/
def h2q3gk2Round (dv : ℕ) : Stmt :=
  slStmt [.call dv [v 1, k 2, v 7] 8, .set 9 (v 0 *' v 8), .call dv [v 9, v 1, v 5] 10] ;;
  .ite (v 2 <' v 8) (slStmt [.set 0 (v 10), .set 1 (v 8)])
    (slStmt [.set 0 (v 0 -' v 10), .set 1 (v 1 -' v 8), .set 2 (v 2 -' v 8)])

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3gk2_blk {dv B : ℕ} (s : SlSt) (hS : Std lim) (hdv : P[dv]? = some h2q3sDivBody)
    (hd : d < lim.depth) (hB : (B : ℤ) ≤ lim.word) (hF2 : 2 ≤ s.ρ 1)
    (hFc : s.ρ 1 < 2*2^(s.ρ 7)) (hXc : s.ρ 0 < 2^(s.ρ 5+1))
    (hW1 : 2*(2*2^(s.ρ 7)) ≤ B) (hW2 : 2*(s.ρ 1*2^(s.ρ 5)) ≤ B) (hW3 : s.ρ 0*s.ρ 1 ≤ B)
    (hm7 : s.ρ 7 ≤ B) (hm5 : s.ρ 5 ≤ B) (hF : s.ρ 1 ≤ B) (hB2 : 2 ≤ B) :
    slOk (h2q3gkO dv) (h2q3gkT dv) lim P d B
      [.call dv [v 1, k 2, v 7] 8, .set 9 (v 0 *' v 8), .call dv [v 9, v 1, v 5] 10] s := by
  have hh : s.ρ 1/2 ≤ s.ρ 1 := Nat.div_le_self _ _
  have hh2 : 2*(s.ρ 1/2) ≤ s.ρ 1 := Nat.mul_div_le _ _
  have hX0 : s.ρ 0*(s.ρ 1/2) ≤ s.ρ 0*s.ρ 1 := Nat.mul_le_mul_left _ hh
  simp [slOk, Sl.ok, Sl.step, slRok, slEv, h2q3gkO, h2q3gkT, Function.update_apply]
  have hw1 : ((2*(2*2^(s.ρ 7)) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hW1) hB
  have hw2 : ((2*(s.ρ 1*2^(s.ρ 5)) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hW2) hB
  have hmw7 : ((s.ρ 7 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hm7) hB
  have hmw5 : ((s.ρ 5 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hm5) hB
  have hq : s.ρ 0*(s.ρ 1/2) < s.ρ 1*2^(s.ρ 5) := by
    have h5 : 2*2^(s.ρ 5) = 2^(s.ρ 5+1) := by ring
    have : s.ρ 0*s.ρ 1 < 2*2^(s.ρ 5)*s.ρ 1 := by
      rw [h5]; exact Nat.mul_lt_mul_of_pos_right hXc (by omega)
    have h3 : s.ρ 0*(2*(s.ρ 1/2)) ≤ s.ρ 0*s.ρ 1 := Nat.mul_le_mul_left _ hh2
    nlinarith
  refine ⟨⟨hB2, hd, ?_⟩, hX0.trans hW3, hd, ?_⟩
  · have := h2q3bDiv_imeets (lim := lim) (P := P) (d := d) (pDiv := dv) (N := s.ρ 1) (D := 2)
      (m := s.ρ 7) (μ := s.μ) (r := s.r) hS (by norm_num) hdv hFc hw1 hmw7
    push_cast at this; exact this
  · have := h2q3bDiv_imeets (lim := lim) (P := P) (d := d) (pDiv := dv) (N := s.ρ 0*(s.ρ 1/2))
      (D := s.ρ 1) (m := s.ρ 5) (μ := s.μ) (r := s.r) hS (by omega) hdv hq hw2 hmw5
    push_cast at this; exact this

/-- The next triple of the halving recursion. -/
def h2q3gShNext (X F f : ℕ) : ℕ × ℕ × ℕ :=
  if f < F/2 then (X*(F/2)/F, F/2, f) else (X - X*(F/2)/F, F-F/2, f-F/2)

theorem h2q3gk2_round {dv B : ℕ} (s : SlSt) (hS : Std lim) (hdv : P[dv]? = some h2q3sDivBody)
    (hd : d < lim.depth) (hB : (B : ℤ) ≤ lim.word) (hF2 : 2 ≤ s.ρ 1)
    (hFc : s.ρ 1 < 2*2^(s.ρ 7)) (hXc : s.ρ 0 < 2^(s.ρ 5+1))
    (hW1 : 2*(2*2^(s.ρ 7)) ≤ B) (hW2 : 2*(s.ρ 1*2^(s.ρ 5)) ≤ B) (hW3 : s.ρ 0*s.ρ 1 ≤ B)
    (hm7 : s.ρ 7 ≤ B) (hm5 : s.ρ 5 ≤ B) (hF : s.ρ 1 ≤ B) (hB2 : 2 ≤ B) (hf : s.ρ 2 ≤ s.ρ 1)
    (hX : s.ρ 0 ≤ B) :
    IEnds lim P d (h2q3gk2Round dv) s.σ s.r (40*(s.ρ 7+1)+40*(s.ρ 5+1)+50) fun σ' r' =>
      ∃ s' : SlSt, σ' = s'.σ ∧ r' = s.r ∧ s'.μ = s.μ ∧ s'.r = s.r ∧ s'.ρ 5 = s.ρ 5 ∧
        s'.ρ 7 = s.ρ 7 ∧ s'.ρ 0 = (h2q3gShNext (s.ρ 0) (s.ρ 1) (s.ρ 2)).1 ∧
        s'.ρ 1 = (h2q3gShNext (s.ρ 0) (s.ρ 1) (s.ρ 2)).2.1 ∧
        s'.ρ 2 = (h2q3gShNext (s.ρ 0) (s.ρ 1) (s.ρ 2)).2.2 := by
  have hB' : (B : ℤ) ≤ lim.word := hB
  have hok := h2q3gk2_blk (d := d) s hS hdv hd hB hF2 hFc hXc hW1 hW2 hW3 hm7 hm5 hF hB2
  have h1 := slIEnds (h2q3gkO dv) (h2q3gkT dv) hB _ s hok
  unfold h2q3gk2Round
  refine IEnds.seq _ h1 ?_ (by simp [slCost, Sl.cost, Expr.cost, h2q3gkT, Sl.step, slEv, Function.update_apply]; omega)
  rintro σ1 r1 ⟨rfl, rfl⟩
  set s1 := slRun (h2q3gkO dv) [Sl.call dv [v 1, k 2, v 7] 8, Sl.set 9 (Expr.op Op.mul (v 0) (v 8)),
    Sl.call dv [v 9, v 1, v 5] 10] s with hs1
  have e0 : s1.ρ 0 = s.ρ 0 := by simp [hs1, slRun, Sl.step, slEv, h2q3gkO, Function.update_apply]
  have e1 : s1.ρ 1 = s.ρ 1 := by simp [hs1, slRun, Sl.step, slEv, h2q3gkO, Function.update_apply]
  have e2 : s1.ρ 2 = s.ρ 2 := by simp [hs1, slRun, Sl.step, slEv, h2q3gkO, Function.update_apply]
  have e5 : s1.ρ 5 = s.ρ 5 := by simp [hs1, slRun, Sl.step, slEv, h2q3gkO, Function.update_apply]
  have e7 : s1.ρ 7 = s.ρ 7 := by simp [hs1, slRun, Sl.step, slEv, h2q3gkO, Function.update_apply]
  have e8 : s1.ρ 8 = s.ρ 1/2 := by simp [hs1, slRun, Sl.step, slEv, h2q3gkO, Function.update_apply]
  have e10 : s1.ρ 10 = s.ρ 0*(s.ρ 1/2)/s.ρ 1 := by
    simp [hs1, slRun, Sl.step, slEv, h2q3gkO, Function.update_apply]
  have em : s1.μ = s.μ := by simp [hs1, slRun, Sl.step]
  have er : s1.r = s.r := by simp [hs1, slRun, Sl.step]
  have hq : s.ρ 0*(s.ρ 1/2)/s.ρ 1 ≤ s.ρ 0 := by
    apply Nat.div_le_of_le_mul
    have := Nat.div_le_self (s.ρ 1) 2
    nlinarith [Nat.zero_le (s.ρ 0)]
  have hh : s.ρ 1/2 ≤ s.ρ 1 := Nat.div_le_self _ _
  have hcost1 : slCost (h2q3gkO dv) (h2q3gkT dv)
      [Sl.call dv [v 1, k 2, v 7] 8, Sl.set 9 (Expr.op Op.mul (v 0) (v 8)),
        Sl.call dv [v 9, v 1, v 5] 10] s = 40*(s.ρ 7+1)+40*(s.ρ 5+1)+14 := by
    simp [slCost, Sl.cost, Expr.cost, h2q3gkT, Sl.step, slEv, Function.update_apply, h2q3gkO]
    omega
  rw [hcost1]
  have hc : Cond.cost (v 2 <' v 8) = 3 := by simp [Cond.cost, Expr.cost]
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_ (by omega)
  · intro hcond
    have hlt : s.ρ 2 < s.ρ 1/2 := by
      have : s1.σ.loc 2 < s1.σ.loc 8 := hcond
      simp only [SlSt.σ_loc, e2, e8] at this; exact_mod_cast this
    have hok : slOk (h2q3gkO dv) (h2q3gkT dv) lim P d B [Sl.set 0 (v 10), Sl.set 1 (v 8)] s1 := by
      simp [slOk, Sl.ok, Sl.step, slRok, slEv, Function.update_apply, e10, e8, em, er]
    refine (slIEnds (h2q3gkO dv) (h2q3gkT dv) hB _ s1 hok).mono (by
      simp [slCost, Sl.cost, Expr.cost, hc]) ?_
    rintro σ' r' ⟨rfl, rfl⟩
    refine ⟨_, rfl, er, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [slRun, Sl.step, slEv, Function.update_apply, e10, e8, e2, e5, e7, er, em, h2q3gShNext, hlt]
  · intro hcond
    have hge : ¬ s.ρ 2 < s.ρ 1/2 := by
      intro hlt; apply hcond
      show s1.σ.loc 2 < s1.σ.loc 8
      simp only [SlSt.σ_loc, e2, e8]; exact_mod_cast hlt
    have hok : slOk (h2q3gkO dv) (h2q3gkT dv) lim P d B [Sl.set 0 (Expr.op Op.sub (v 0) (v 10)),
        Sl.set 1 (Expr.op Op.sub (v 1) (v 8)), Sl.set 2 (Expr.op Op.sub (v 2) (v 8))] s1 := by
      simp [slOk, Sl.ok, Sl.step, slRok, slEv, Function.update_apply, e10, e8, e0, e1, e2, em, er]
      refine ⟨⟨hq, by omega⟩, ⟨hh, by omega⟩, by omega, by omega⟩
    refine (slIEnds (h2q3gkO dv) (h2q3gkT dv) hB _ s1 hok).mono (by
      simp [slCost, Sl.cost, Expr.cost, hc]) ?_
    rintro σ' r' ⟨rfl, rfl⟩
    refine ⟨_, rfl, er, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [slRun, Sl.step, slEv, Function.update_apply, e10, e8, e0, e1, e2, e5, e7, er, em,
        h2q3gShNext, hge]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomKShareMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The number of halving steps of `propShare m F f`. -/
def h2q3gShSteps (F f : ℕ) : ℕ :=
  if h : F ≤ 1 then 0 else if f < F/2 then 1 + h2q3gShSteps (F/2) f
    else 1 + h2q3gShSteps (F-F/2) (f-F/2)
termination_by F
decreasing_by all_goals omega

theorem h2q3gShSteps_le_one {F f : ℕ} (h : F ≤ 1) : h2q3gShSteps F f = 0 := by
  rw [h2q3gShSteps]; simp [h]

theorem h2q3gShSteps_ge_two {F f : ℕ} (h : 2 ≤ F) : h2q3gShSteps F f =
    1 + h2q3gShSteps (h2q3gShNext 0 F f).2.1 (h2q3gShNext 0 F f).2.2 := by
  rw [h2q3gShSteps, dif_neg (by omega)]
  unfold h2q3gShNext
  by_cases hf : f < F/2 <;> simp [hf]

theorem h2q3gShSteps_le : ∀ (L F f : ℕ), F ≤ 2^L → h2q3gShSteps F f ≤ L := by
  intro L
  induction L with
  | zero => intro F f h; rw [h2q3gShSteps_le_one (by simpa using h)]
  | succ L ih =>
    intro F f h
    by_cases hF : F ≤ 1
    · rw [h2q3gShSteps_le_one hF]; omega
    · rw [h2q3gShSteps_ge_two (by omega)]
      have h2 : (h2q3gShNext 0 F f).2.1 ≤ 2^L := by
        unfold h2q3gShNext
        rw [pow_succ] at h
        by_cases hf : f < F/2 <;> simp [hf] <;> omega
      have := ih _ (h2q3gShNext 0 F f).2.2 h2
      omega

theorem h2q3gShNext_lt {X F f : ℕ} (h : 2 ≤ F) :
    (h2q3gShNext X F f).2.1 ≤ F ∧ (h2q3gShNext X F f).2.1 < F := by
  unfold h2q3gShNext
  by_cases hf : f < F/2 <;> simp [hf] <;> omega

theorem propShare_le_one {F m f : ℕ} (h : F ≤ 1) : propShare m F f = m := by
  rw [propShare]; simp [h]

theorem propShare_clamp : ∀ (F m f : ℕ), propShare m F f = propShare m F (min f F) := by
  intro F
  induction F using Nat.strong_induction_on with
  | _ F ih =>
    intro m f
    by_cases hF : F ≤ 1
    · rw [propShare_le_one hF, propShare_le_one hF]
    · have e1 := propShare_ge_two (m := m) (f := f) (by omega : 2 ≤ F)
      have e2 := propShare_ge_two (m := m) (f := min f F) (by omega : 2 ≤ F)
      rw [e1, e2]
      by_cases hf : f < F/2
      · have : min f F = f := by omega
        rw [this]
      · have hm : min f F - F/2 = min (f - F/2) (F - F/2) := by omega
        have h1 : ¬ min f F < F/2 := by omega
        rw [if_neg hf, if_neg h1, hm]
        exact ih _ (by omega) _ _

theorem h2q3gLog_sq (F : ℕ) (hF : 1 ≤ F) : (Nat.log 2 F+1)*(Nat.log 2 F+1) ≤ 4*F := by
  have h1 : 2^Nat.log 2 F ≤ F := Nat.pow_log_le_self 2 (by omega)
  have key : ∀ L : ℕ, (L+1)*(L+1) ≤ 4*2^L := by
    intro L
    induction L with
    | zero => norm_num
    | succ L ih =>
      rcases Nat.lt_or_ge L 2 with h | h
      · interval_cases L <;> norm_num
      · rw [pow_succ]; nlinarith
  have := key (Nat.log 2 F)
  omega

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomKUnitPre` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem propShare_le_self : ∀ (F m f : ℕ), propShare m F f ≤ m := by
  intro F
  induction F using Nat.strong_induction_on with
  | _ F ih =>
    intro m f
    by_cases hF : F ≤ 1
    · rw [propShare_le_one hF]
    · rw [propShare_ge_two (by omega : 2 ≤ F)]
      have h1 : m*(F/2)/F ≤ m := by
        apply Nat.div_le_of_le_mul
        calc m*(F/2) ≤ m*F := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
          _ = F*m := Nat.mul_comm _ _
      split_ifs
      · exact (ih (F/2) (by omega) _ _).trans h1
      · exact (ih (F-F/2) (by omega) _ _).trans (Nat.sub_le _ _)

/-- Set-up of `units`: `15 := L+2`, `19 := F·(L+2)`, `5 := m+1`, the log, `7 := ⌊log₂(m+1)⌋+1`. -/
def h2q3gkuPre : Stmt :=
  slStmt [.set 15 (v 2 +' k 2), .set 19 (v 1 *' v 15), .set 5 (v 0 +' k 1)] ;;
  h2q3gkLog 6 7 5 ;; .set 7 (v 7 +' k 1)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3gkuPre_iends (m F L T out : ℕ) (μ : ℕ → ℤ) (live : Set ℤ) (hS : Std lim)
    (hw : ((F*(L+2)+L+2*m+8 : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3gkuPre ⟨frame [(m : ℤ),(F : ℤ),(L : ℤ),(T : ℤ),(out : ℤ)], μ⟩ live
      (20*Nat.log 2 (m+1)+120) fun σ' r' =>
      σ'.loc 0 = m ∧ σ'.loc 1 = F ∧ σ'.loc 2 = L ∧ σ'.loc 3 = T ∧ σ'.loc 4 = out ∧
      σ'.loc 15 = ((L+2 : ℕ) : ℤ) ∧ σ'.loc 19 = ((F*(L+2) : ℕ) : ℤ) ∧
      σ'.loc 7 = ((Nat.log 2 (m+1)+1 : ℕ) : ℤ) ∧ σ'.mem = μ ∧ r' = live := by
  have h100 := hS.const_le
  set s0 : SlSt := ⟨fun x => if x = 0 then m else if x = 1 then F else if x = 2 then L else
    if x = 3 then T else if x = 4 then out else 0, μ, live⟩ with hs0
  have hσ : (⟨frame [(m : ℤ),(F : ℤ),(L : ℤ),(T : ℤ),(out : ℤ)], μ⟩ : State) = s0.σ := by
    simp only [SlSt.σ, hs0, State.mk.injEq, and_true]
    funext x
    rcases x with _ | _ | _ | _ | _ | x <;> simp [frame]
  have hB : ((F*(L+2)+L+2*m+8 : ℕ) : ℤ) ≤ lim.word := hw
  have hok : slOk (fun _ _ => 0) (fun _ _ => 0) lim P d (F*(L+2)+L+2*m+8)
      [.set 15 (v 2 +' k 2), .set 19 (v 1 *' v 15), .set 5 (v 0 +' k 1)] s0 := by
    simp [slOk, Sl.ok, slRok, slEv, hs0, Sl.step]
    have hFL : F*(L+2) = F*L+2*F := by ring
    refine ⟨by omega, by omega, by omega⟩
  have hA := slIEnds (lim := lim) (P := P) (d := d) (fun _ _ => 0) (fun _ _ => 0) hB _ s0 hok
  set s1 := slRun (fun _ _ => 0) [.set 15 (v 2 +' k 2), .set 19 (v 1 *' v 15), .set 5 (v 0 +' k 1)] s0
    with hs1
  have t15 : s1.ρ 15 = L+2 := by simp [hs1, slRun, Sl.step, slEv, hs0, Function.update_apply]
  have t19 : s1.ρ 19 = F*(L+2) := by simp [hs1, slRun, Sl.step, slEv, hs0, Function.update_apply]
  have t5 : s1.ρ 5 = m+1 := by simp [hs1, slRun, Sl.step, slEv, hs0, Function.update_apply]
  have t0 : s1.ρ 0 = m := by simp [hs1, slRun, Sl.step, slEv, hs0, Function.update_apply]
  have t1 : s1.ρ 1 = F := by simp [hs1, slRun, Sl.step, slEv, hs0, Function.update_apply]
  have t2 : s1.ρ 2 = L := by simp [hs1, slRun, Sl.step, slEv, hs0, Function.update_apply]
  have t3 : s1.ρ 3 = T := by simp [hs1, slRun, Sl.step, slEv, hs0, Function.update_apply]
  have t4 : s1.ρ 4 = out := by simp [hs1, slRun, Sl.step, slEv, hs0, Function.update_apply]
  have tm : s1.μ = μ := by simp [hs1, slRun, Sl.step, hs0]
  have tr : s1.r = live := by simp [hs1, slRun, Sl.step, hs0]
  have hlog := h2q3gkLog_iends (P := P) (d := d) s1 (pw := 6) (lg := 7) (t := 5) (N := m+1)
    (by omega) (by omega) (by omega) t5 (by omega) (by
      refine le_trans ?_ hw; exact_mod_cast (by omega : 2*(m+1)+2 ≤ F*(L+2)+L+2*m+8))
  set s2 := h2q3gkLogSt s1 6 7 (m+1) with hs2
  have hlogm : Nat.log 2 (m+1) ≤ m+1 := Nat.log_le_self 2 _
  unfold h2q3gkuPre
  rw [hσ]
  refine IEnds.seq _ (hA.mono le_rfl (fun _ _ h => h)) ?_ (by simp [slCost, Sl.cost, Expr.cost])
  rintro σ' r' ⟨rfl, rfl⟩
  refine IEnds.seq (20*Nat.log 2 (m+1)+60) hlog ?_ (by
    simp [slCost, Sl.cost, Expr.cost])
  rintro σ' r' ⟨rfl, rfl⟩
  have hv : ((v 7 +' k 1).val s2.σ) = ((Nat.log 2 (m+1)+1 : ℕ) : ℤ) := by
    simp [Expr.val, Op.eval, hs2, h2q3gkLogSt, SlSt.σ, Function.update_apply]
  refine IEnds.set (by
      simp only [Expr.Safe, Expr.val, Op.eval, hs2, h2q3gkLogSt, SlSt.σ, Function.update_apply]
      refine ⟨trivial, by simpa using (by omega : (1:ℤ) ≤ lim.word), ?_⟩
      simp
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (by exact_mod_cast (by omega : Nat.log 2 (m+1)+1 ≤ F*(L+2)+L+2*m+8)) hw)
    (reads_reg rfl) (by simp [slCost, Sl.cost, Expr.cost]) ?_
  simp [hs2, h2q3gkLogSt, SlSt.σ, Function.update_apply, t0, t1, t2, t3, t4, t15, t19, tm, tr]

end
end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomK4Run` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry `plan`: assembly
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem k4_assoc {σ : State} {r : Set ℤ} {T T₁ : ℕ} {a b c : Stmt} {Q Q₁ : State → Set ℤ → Prop}
    (h : IEnds lim P d (a ;; b) σ r T₁ Q₁)
    (hc : ∀ σ' r', Q₁ σ' r' → IEnds lim P d c σ' r' (T-T₁) Q) (hT : T₁ ≤ T) :
    IEnds lim P d (a ;; (b ;; c)) σ r T Q := by
  obtain ⟨σ₁, c₁, r₁, e₁, hc₁, hq₁⟩ := h
  obtain ⟨σ₂, c₂, r₂, e₂, hc₂, hq₂⟩ := hc σ₁ r₁ hq₁
  cases e₁ with
  | seq ea eb => exact ⟨σ₂, _, r₂, .seq ea (.seq eb e₂), by omega, hq₂⟩

theorem k4_assoc' {σ : State} {r : Set ℤ} {T T₁ : ℕ} {a b c X : Stmt} {Q Q₁ : State → Set ℤ → Prop}
    (h : IEnds lim P d (a ;; (b ;; c)) σ r T₁ Q₁)
    (hc : ∀ σ' r', Q₁ σ' r' → IEnds lim P d X σ' r' (T-T₁) Q) (hT : T₁ ≤ T) :
    IEnds lim P d (a ;; (b ;; (c ;; X))) σ r T Q := by
  obtain ⟨σ₁, c₁, r₁, e₁, hc₁, hq₁⟩ := h
  obtain ⟨σ₂, c₂, r₂, e₂, hc₂, hq₂⟩ := hc σ₁ r₁ hq₁
  cases e₁ with
  | seq ea eb =>
    cases eb with
    | seq eb1 eb2 => exact ⟨σ₂, _, r₂, .seq ea (.seq eb1 (.seq eb2 e₂)), by omega, hq₂⟩

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomK4Chain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry `plan`: the four phases chained
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {o : H2Q3GObj x hp} {mem : ℕ → ℤ} {live : Set ℤ} {dsc ctx lo : ℕ}

/-- The eight cells the body writes. -/
def h2q3gk4Cells (F₀ Lv n S Fe T' nm R m2 : ℕ) : List ℕ :=
  [S, R, m2, n,
    if n+S+1 < min (T'*(nm+1)^(Fe*(Lv+1))) (n+S+2) then 1 else Fe,
    if n+S+1 < min (T'*(nm+1)^(Fe*(Lv+1))) (n+S+2) then 1 else T',
    if n+S+1 < min (T'*(nm+1)^(Fe*(Lv+1))) (n+S+2) then 0 else Lv,
    if n+S+1 < min (T'*(nm+1)^(Fe*(Lv+1))) (n+S+2) then S else nm]

theorem k4_run (cf cs ct pf pt ps F₀ Lv : ℕ) (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (F : H2Q3G4Facts o mem live dsc ctx lo) (out w : ℕ)
    (hr0 : o.r₀+3 ≤ lim.space) (hspB : lim.space ≤ B) (hspn : 4*(x.s*x.p) ≤ B)
    (hR : h2QReqs x hp ≤ B) (hSB : h2QSites x hp+1 ≤ B) (hBn : x.n+h2QSites x hp+2 ≤ B)
    (hBm : 2*mid x hp ≤ B) (hB2 : 2 ≤ B) (hFB : h2q3gk4Fe F₀ x.n (h2QSites x hp) ≤ B)
    (hnm : (x.n+h2QSites x hp+2)*(h2q3gNmax (h2QSites x hp) (h2q3gk4Fe F₀ x.n (h2QSites x hp))+1) ≤ B)
    (hK : h2q3gk4Fe F₀ x.n (h2QSites x hp)*(Lv+1) ≤ B) (hLv : Lv+1 ≤ B) (hsp : out+8 ≤ lim.space)
    (hB7 : 8 ≤ B)
    (hf : ∀ μ live, IMeets lim P pf (d+1) [(x.n : ℤ)] μ live (cf*(Nat.log 2 x.n+1))
      (fun ret μ' r' => ret = (h2q3gFcap x.n : ℤ) ∧ μ' = μ ∧ r' = live))
    (hht : ∀ μ live, IMeets lim P pt (d+1) [((h2QSites x hp : ℕ) : ℤ),
      (h2q3gk4Fe F₀ x.n (h2QSites x hp) : ℤ), ((x.n+h2QSites x hp+2 : ℕ) : ℤ)] μ live
      (ct*h2q3gDivTime (h2QSites x hp) (h2q3gk4Fe F₀ x.n (h2QSites x hp)))
      (fun ret μ' r' => ret = (min (x.n+h2QSites x hp+2)
        (h2q3gFam (h2q3gk4Fe F₀ x.n (h2QSites x hp)) (h2QSites x hp)).length : ℕ) ∧ μ' = μ ∧ r' = live))
    (hsh : ∀ (f : ℕ) μ live, IMeets lim P ps (d+1) [((h2QSites x hp : ℕ) : ℤ),
      (h2q3gk4Fe F₀ x.n (h2QSites x hp) : ℤ), (f : ℤ)] μ live
      (cs*h2q3gDivTime (h2QSites x hp) (h2q3gk4Fe F₀ x.n (h2QSites x hp)))
      (fun ret μ' r' => ret = (propShare (h2QSites x hp) (h2q3gk4Fe F₀ x.n (h2QSites x hp)) f : ℕ) ∧
        μ' = μ ∧ r' = live)) :
    IEnds lim P d (h2q3gk4Body pf pt ps F₀ Lv) (m3init [o.r₀, out, w] mem live).σ live
      (h2q3gk4Tot cf cs ct F₀ Lv (h2QSites x hp) x.n (h2q3gk4Fe F₀ x.n (h2QSites x hp)))
      (fun σ' r' =>
        (∀ i < 8, σ'.mem (out+i) = ((h2q3gk4Cells F₀ Lv x.n (h2QSites x hp)
          (h2q3gk4Fe F₀ x.n (h2QSites x hp))
          (min (x.n+h2QSites x hp+2) (h2q3gFam (h2q3gk4Fe F₀ x.n (h2QSites x hp)) (h2QSites x hp)).length)
          (h2q3gNmax (h2QSites x hp) (h2q3gk4Fe F₀ x.n (h2QSites x hp))) (h2QReqs x hp)
          (2*mid x hp)).getD i 0 : ℕ)) ∧
        (∀ y, (y < out ∨ out+8 ≤ y) → σ'.mem y = mem y) ∧ live ⊆ r' ∧
        ∀ i < 8, ((out+i : ℕ) : ℤ) ∈ r') := by
  set S := h2QSites x hp with hS
  set Fe := h2q3gk4Fe F₀ x.n S with hFe
  obtain ⟨hs1, hs2⟩ := h2q3gk4_sites_bounds x hp
  have hmS : mid x hp ≤ S := by omega
  have hSpec : IEnds lim P d (smStmt h2q3gk4A ;; (Stmt.for 16 (v 4) (smStmt h2q3gk4L1)))
      (m3init [o.r₀, out, w] mem live).σ live (400 + (60*S+10)) _ :=
    k4_ph1 (B := B) hB F out w hr0 hspB hspn hR hSB hmS
  unfold h2q3gk4Body
  refine k4_assoc hSpec ?_ (by unfold h2q3gk4Tot; omega)
  rintro σ1 r1 ⟨rfl, hr1, p1, p4, p7, p10, p15, pm, pr⟩
  set s1 := h2q3gk4P1 x o mem live out w with hs1d
  have hph2 := k4_ph2 (lim := lim) (P := P) (d := d) (B := B) cf ct pf pt F₀ hB hd s1 x.n S (mid x hp) p4 p7 p15
    hBn hBm hB2 hf hht r1 (fun z hz => hr1 (pr ▸ hz))
  simp only [← hFe] at hph2
  refine k4_assoc' hph2 ?_ (by unfold h2q3gk4Tot; omega)
  rintro σ2 r2 ⟨rfl, hr2, q17, q19, q20, q21, q22, q4, q7, qm, qr, qo⟩
  set s2 := h2q3gk4P2 cf ct pf pt F₀ s1 with hs2d
  have hph3 := k4_ph3 (lim := lim) (P := P) (d := d) (B := B) cs ps hB hd s2 S Fe q4 (by rw [q19]) q22 hFB hsh r2
    (by rw [qr]; exact hr2)
  refine IEnds.seq _ hph3 ?_ (by unfold h2q3gk4Tot; omega)
  rintro σ3 r3 ⟨rfl, hr3, u22, u4, u19, um, ur, uo⟩
  set s3 := h2q3gk4P3 cs ps Fe s2 with hs3d
  have e1 : s3.ρ 1 = out := by
    rw [uo 1 (by omega) (by omega) (by omega), qo 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), p1]
  have e10 : s3.ρ 10 = h2QReqs x hp := by
    rw [uo 10 (by omega) (by omega) (by omega), qo 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), p10]
  have e17 : s3.ρ 17 = 2*mid x hp := by rw [uo 17 (by omega) (by omega) (by omega), q17]
  have e20 : s3.ρ 20 = x.n+S+2 := by rw [uo 20 (by omega) (by omega) (by omega), q20]
  have e21 : s3.ρ 21 = min (x.n+S+2) (h2q3gFam Fe S).length := by rw [uo 21 (by omega) (by omega) (by omega), q21]
  have e7 : s3.ρ 7 = x.n := by rw [uo 7 (by omega) (by omega) (by omega), q7]
  have hph4 := k4_ph4 (lim := lim) (P := P) (d := d) (B := B) Lv hB s3 out S (h2QReqs x hp) (2*mid x hp) x.n Fe
    (min (x.n+S+2) (h2q3gFam Fe S).length) (h2q3gNmax S Fe) (x.n+S+2) e1 u4 e7 e10 e17 u19 e20 e21 u22 rfl
    (min_le_left _ _) hnm hK hLv (by omega) hsp hB7 hspB r3 (by rw [ur]; exact hr3)
  refine hph4.mono (by unfold h2q3gk4Tot; omega) ?_
  rintro σ' r' ⟨c1, c2, c3, c4⟩
  refine ⟨fun i hi => ?_, fun y hy => by rw [c2 y hy, um, qm, pm], ?_, c4⟩
  · rw [c1 i hi]; rfl
  · have := c3; rw [ur, qr, pr] at this; exact this

end
end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomK4Eq` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry `plan`: the cap test of the code is the cap test of the plan
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem k4_cap_pos (n S T X : ℕ) (hX : 1 ≤ X) (h : T*X ≤ n+S+1) :
    ¬ (n+S+1 < min (min (n+S+2) T * X) (n+S+2)) ∧ min (n+S+2) T = T := by
  have h1 : T ≤ T*X := Nat.le_mul_of_pos_right _ hX
  have hm : min (n+S+2) T = T := by omega
  refine ⟨?_, hm⟩
  rw [hm]; omega

theorem k4_cap_neg (n S T X : ℕ) (hX : 1 ≤ X) (h : ¬ T*X ≤ n+S+1) :
    n+S+1 < min (min (n+S+2) T * X) (n+S+2) := by
  rcases le_total (n+S+2) T with hT | hT
  · have hm : min (n+S+2) T = n+S+2 := by omega
    have : n+S+2 ≤ (n+S+2)*X := Nat.le_mul_of_pos_right _ hX
    rw [hm]; omega
  · have hm : min (n+S+2) T = T := by omega
    rw [hm]; omega

theorem k4_cells_eq (C : MixCert) (F₀ n S R m2 i : ℕ) :
    (h2q3gk4Cells F₀ (C.g.sizes.length-1) n S (max 1 (min (min F₀ (h2q3gFcap n)) S))
      (min (n+S+2) (h2q3gFam (max 1 (min (min F₀ (h2q3gFcap n)) S)) S).length)
      (h2q3gNmax S (max 1 (min (min F₀ (h2q3gFcap n)) S))) R m2).getD i 0 =
    [S, R, m2, n, (h2q3gPlan C F₀ n S).F, (h2q3gPlan C F₀ n S).T, (h2q3gPlan C F₀ n S).L,
      (h2q3gPlan C F₀ n S).nmax].getD i 0 := by
  simp only [h2q3gk4Cells, h2q3gPlan]
  generalize (max 1 (min (min F₀ (h2q3gFcap n)) S)) = Fe
  generalize h2q3gNmax S Fe = nm
  generalize (h2q3gFam Fe S).length = T
  have hX : 1 ≤ (nm+1)^(Fe*(C.g.sizes.length-1+1)) := Nat.one_le_pow _ _ (by omega)
  by_cases h : T*(nm+1)^(Fe*(C.g.sizes.length-1+1)) ≤ n+S+1
  · obtain ⟨h1, h2⟩ := k4_cap_pos n S T _ hX h
    rw [if_pos h, h2]; rw [h2] at h1; simp only [h1, ite_false]
  · have := k4_cap_neg n S T _ hX h
    rw [if_neg h]; simp only [this, ite_true]
    
end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomK4Words` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry `plan`: the word bounds of the phases
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem k4_N3 (n q : ℕ) (h : q ≤ 20000*(n+1)^3) : q ≤ 2^30*(n+1)^8 := by
  have h1 : (n+1)^3 ≤ (n+1)^8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

theorem k4_words (C : MixCert) (x : OracleInst) (S Fe nm mid Lv sp : ℕ) (hS : S ≤ 22*x.n)
    (hFe : Fe ≤ S) (hnm : nm ≤ S) (hmid : mid ≤ x.n) (hsp : sp ≤ x.n) (hLv : Lv+1 ≤ C.g.sizes.length+1) :
    x.n+S+2 ≤ h2q3gW C x ∧ (x.n+S+2+1)^3+8*(S+1)*(Fe+1) ≤ h2q3gW C x ∧
    8*(S+1)*(Fe+1) ≤ h2q3gW C x ∧ (x.n+S+2)*(nm+1) ≤ h2q3gW C x ∧
    Fe*(Lv+1) ≤ h2q3gW C x ∧ Lv+1 ≤ h2q3gW C x ∧ 4*sp ≤ h2q3gW C x ∧ 2*x.n+2 ≤ h2q3gW C x ∧
    2*mid ≤ h2q3gW C x ∧ S+1 ≤ h2q3gW C x := by
  set N := x.n+1 with hN
  have hN1 : 1 ≤ N := by omega
  have hN2 : N ≤ N^2 := by nlinarith
  have hN3 : N^2 ≤ N^3 := by nlinarith
  have hS1 : S+1 ≤ 22*N := by omega
  have hX := h2q3gk4_W_ge C x
  have K2 : ∀ q, q ≤ 20000*N^3 → q ≤ 2^30*(x.n+1)^8 := fun q h => k4_N3 x.n q h
  have K : ∀ q, q ≤ 20000*N^3 → q ≤ h2q3gW C x := fun q h => hX q (k4_N3 x.n q h)
  have hN3' : 1 ≤ N^3 := Nat.one_le_pow _ _ (by omega)
  have c1 : (x.n+S+2+1)^3 ≤ (23*N)^3 := Nat.pow_le_pow_left (by omega) 3
  have c2 : (23*N)^3 = 12167*N^3 := by ring
  have c3 : 8*(S+1)*(Fe+1) ≤ 8*(22*N)*(22*N) := by
    have : Fe+1 ≤ 22*N := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 hS1) this
  have c4 : 8*(22*N)*(22*N) = 3872*N^2 := by ring
  have c5 : (x.n+S+2)*(nm+1) ≤ (23*N)*(22*N) := Nat.mul_le_mul (by omega) (by omega)
  have c6 : (23*N)*(22*N) = 506*N^2 := by ring
  have hLw := h2q3gk4_W_mul C x 1 (Lv+1) (K2 1 (by have := hN3'; omega)) hLv
  have hFw := h2q3gk4_W_mul C x Fe (Lv+1) (K2 Fe (by have := hN2.trans hN3; omega)) hLv
  refine ⟨K _ (by nlinarith), K _ (by nlinarith),
    K _ (by nlinarith), K _ (by nlinarith), hFw, by simpa using hLw,
    K _ (by nlinarith), K _ (by nlinarith),
    K _ (by nlinarith), K _ (by nlinarith)⟩

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomK4Part` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry `plan`: the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem k4_nmax_le (S F : ℕ) : h2q3gNmax S F ≤ S := by
  unfold h2q3gNmax
  have : ∀ (l : List ℕ) (a : ℕ), a ≤ S → (l.foldl (fun a f => max a (propShare S F f)) a) ≤ S := by
    intro l
    induction l with
    | nil => intro a h; simpa using h
    | cons f l ih =>
      intro a h
      simp only [List.foldl_cons]
      exact ih _ (max_le h (propShare_le_self F S f))
  exact this _ _ (Nat.zero_le _)

theorem k4_fe_le (F₀ n S : ℕ) (hS : 1 ≤ S) : h2q3gk4Fe F₀ n S ≤ S := by
  unfold h2q3gk4Fe; omega

theorem k4_fe_le_F (F₀ n S : ℕ) : h2q3gk4Fe F₀ n S ≤ F₀+1 := by
  unfold h2q3gk4Fe; omega

theorem k4_fe_pos (F₀ n S : ℕ) : 1 ≤ h2q3gk4Fe F₀ n S := by
  unfold h2q3gk4Fe; omega

/-- The part. -/
def h2q3gk4Part (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (cf cs ct : ℕ) :
    H2Q3GPart 1 (fun A _ => A.plan)
      (fun A P => H2Q3GFcapSpec cf A P ∧ H2Q3GShareSpec cs A P ∧ H2Q3GTcountSpec ct A P)
      (H2Q3GPlanSpec C Q ps (h2q3gk4c cf cs ct C.g.sizes.length)) where
  lib A := [h2q3gk4Body A.fcap A.tcount A.share Q.F (C.g.sizes.length-1)]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst ⟨hf, hs, ht⟩ lim d x _ hp hn source plan b hb mem live o out w hrec hS hd
      hfo how hws hword
    have hA : A.plan = base := by simpa using hown 0
    have hP : P[A.plan]? = some (h2q3gk4Body A.fcap A.tcount A.share Q.F (C.g.sizes.length-1)) := by
      rw [hA]; simpa using hinst 0 (by simp)
    refine IMeets.of_body hP ?_
    obtain ⟨dsc, ctx, lo, F⟩ := h2q3gk4_facts hrec
    obtain ⟨hg, hs1, hp1⟩ := F.guard
    obtain ⟨hsp0, hmid1, hmidn, hS22, hS2⟩ := h2q3gk4_nb x hp hg hs1 hp1
    obtain ⟨hmid1', hmidl⟩ := h2q3gk4_mid_le_log x hp hg hs1 hp1
    obtain ⟨hsb1, hsb2⟩ := h2q3gk4_sites_bounds x hp
    have hFeS : h2q3gk4Fe Q.F x.n (h2QSites x hp) ≤ h2QSites x hp := k4_fe_le _ _ _ (by omega)
    have hFeF := k4_fe_le_F Q.F x.n (h2QSites x hp)
    have hnmS := k4_nmax_le (h2QSites x hp) (h2q3gk4Fe Q.F x.n (h2QSites x hp))
    have hLv : (C.g.sizes.length-1)+1 ≤ C.g.sizes.length+1 := by omega
    obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10⟩ :=
      k4_words C x (h2QSites x hp) (h2q3gk4Fe Q.F x.n (h2QSites x hp))
        (h2q3gNmax (h2QSites x hp) (h2q3gk4Fe Q.F x.n (h2QSites x hp))) (mid x hp) (C.g.sizes.length-1)
        (x.s*x.p) hS22 hFeS hnmS hmidn hsp0 hLv
    have hw0 : 0 ≤ lim.word := le_trans (Int.natCast_nonneg _) hword
    have hW : ∀ q, q ≤ h2q3gW C x → q ≤ lim.word.toNat := fun q h => by
      have := le_trans (by exact_mod_cast h : (q : ℤ) ≤ (h2q3gW C x : ℤ)) hword; omega
    have hwj : ∀ q : ℕ, q ≤ h2q3gW C x → (q : ℤ) ≤ lim.word := fun q h =>
      le_trans (by exact_mod_cast h) hword
    have hsw := hS.space_le
    have hc100 := hS.const_le
    have hspB : lim.space ≤ lim.word.toNat := by omega
    have hr0 : o.r₀+3 ≤ lim.space := by have := F.below.2.2.2; omega
    have hRsp : h2QReqs x hp ≤ lim.space := by
      have h1 := F.hRS
      have h2 : h2QReqs x hp ≤ h2QReqs x hp*h2QSites x hp := Nat.le_mul_of_pos_right _ (by omega)
      have h3 := F.below.2.1
      omega
    have hdd : d+h2q3gDepth Q.F ≤ lim.depth+1 := hd
    unfold h2q3gDepth at hdd
    have hdep : d+32+Q.F ≤ lim.depth := by omega
    have hWB : ((lim.word.toNat : ℕ) : ℤ) ≤ lim.word := by omega
    have hrun := k4_run (lim := lim) (P := P) (d := d) (B := lim.word.toNat) (o := o) (mem := mem)
      (live := live) (dsc := dsc) (ctx := ctx) (lo := lo) cf cs ct A.fcap A.tcount A.share Q.F
      (C.g.sizes.length-1) hWB (by omega) F out w hr0 hspB (hW _ w7) (by omega) (hW _ w10) (hW _ w1)
      (hW _ w9) (by omega) (by have := hW _ w10; omega) (hW _ w4) (hW _ w5) (hW _ w6) (by omega) (by omega)
      (fun μ lv => hf lim (d+1) x.n μ lv hS (by omega) (hwj _ w8))
      (fun μ lv => (ht lim (d+1) (h2QSites x hp) _ (x.n+h2QSites x hp+2) μ lv hS (by omega) (hwj _ w2)).mono le_rfl
        (fun ret μ' r' h => ⟨by simpa [Nat.cast_min] using h.1, h.2.1, h.2.2⟩))
      (fun f μ lv => hs lim (d+1) (h2QSites x hp) _ f μ lv hS (by omega) (hwj _ w3))
    have e : (m3init [o.r₀, out, w] mem live).σ = ⟨frame [(o.r₀ : ℤ), (out : ℤ), (w : ℤ)], mem⟩ := by
      rw [m3init_σ]; rfl
    rw [e] at hrun
    refine hrun.mono ?_ ?_
    · exact h2q3gk4_time cf cs ct Q.F (C.g.sizes.length-1) C.g.sizes.length (h2QSites x hp) x.n _
        (by omega) hFeF hLv
    · rintro σ' r' ⟨c1, c2, c3, c4⟩
      refine ⟨fun y hy => c2 y hy.1, c3, fun i hi0 hi1 => ?_, fun i hi => ?_⟩
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, (Int.toNat_of_nonneg hi0).symm⟩
        have := c4 n (by exact_mod_cast hi1); simpa using this
      · have hi8 : i < 8 := by simpa using hi
        rw [c1 i hi8]
        have := k4_cells_eq C Q.F x.n (h2QSites x hp) (h2QReqs x hp) (2*mid x hp) i
        have h8 : (h2q3gk4Fe Q.F x.n (h2QSites x hp)) = max 1 (min (min Q.F (h2q3gFcap x.n)) (h2QSites x hp)) := rfl
        rw [h8] at *
        rw [this]
        interval_cases i <;> simp

/-- (G4, M) -/
theorem h2q3g_p4_plan_done : type_of% @h2q3g_p4_plan := fun C Q ps cf cs ct =>
  ⟨h2q3gk4c cf cs ct C.g.sizes.length, ⟨h2q3gk4Part C Q ps cf cs ct⟩⟩

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomKSitesPos` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2Q3G_sites_pos_done : type_of% @h2Q3G_sites_pos := by
  intro Q ps lim x _ hp hn source plan b hb mem live o h
  obtain ⟨ctx, -, -, -, hctx, -⟩ := h.2.2.2.2.1
  obtain ⟨fr0, stop, hF, -⟩ := hctx
  have hIn := hF.1
  have hs : 1 ≤ x.s := hIn.pre.2.1
  have hp1 : 1 < x.p := hIn.guard.1.2
  have hM1 : 1 ≤ mid x hp := by
    rw [pcMid_eq]
    exact Nat.clog_pos (by norm_num) (by nlinarith)
  show 0 < (mid x hp+outer x hp)+(mid x hp+outer x hp)
  omega

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomKCapsArith` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry caps: the arithmetic
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3gkc_plan (C : MixCert) (F₀ n S : ℕ) :
    (h2q3gPlan C F₀ n S).F ≤ S+1 ∧ (h2q3gPlan C F₀ n S).T ≤ n+S+1 ∧
      (h2q3gPlan C F₀ n S).L ≤ C.g.sizes.length := by
  unfold h2q3gPlan
  dsimp only
  split_ifs with h
  · refine ⟨?_, ?_, Nat.sub_le _ _⟩
    · simp only [max_le_iff]; omega
    · have : 1 ≤ ((h2q3gNmax S (max 1 (min (min F₀ (h2q3gFcap n)) S)))+1)^
          (max 1 (min (min F₀ (h2q3gFcap n)) S)*(C.g.sizes.length-1+1)) :=
        Nat.one_le_pow _ _ (by omega)
      calc _ ≤ _ := Nat.le_mul_of_pos_right _ this
        _ ≤ n+S+1 := h
  · simp

theorem h2q3gkc_cells (S R T F L M : ℕ) (hM : 1 ≤ M) (hS : S ≤ M) (hR : R ≤ M) (hT : T ≤ M)
    (hF : F ≤ M) (hL : L ≤ M) :
    15+T*S+R+T*F*(L+2)+4+(h2q3gRowWs S F+h2q3gPickWs F+h2q3gPlanWs+64) ≤ 1000*M^3 := by
  unfold h2q3gRowWs h2q3gPickWs h2q3gPlanWs
  have h1 : 15+T*S+R+T*F*(L+2)+4+(4*(S+1)*(F+1)+64+(4*(F+1)+64)+64+64) ≤
      15+M*M+M+M*M*(M+2)+4+(4*(M+1)*(M+1)+64+(4*(M+1)+64)+64+64) := by gcongr
  refine h1.trans ?_
  have e2 : M ≤ M^2 := by nlinarith
  have e3 : M^2 ≤ M^3 := by nlinarith [Nat.zero_le (M^2)]
  have e0 : 1 ≤ M^3 := Nat.one_le_pow _ _ hM
  ring_nf
  nlinarith

theorem h2q3gkc_work (F₀ S R n m F T L M : ℕ) (hM : 1 ≤ M) (hF0 : F₀ ≤ M) (hS : S ≤ M)
    (hR : R ≤ M) (hn : n ≤ M) (hm : m ≤ M) (hT : T ≤ M) (hF : F ≤ M) (hL : L ≤ M) :
    h2q3gPlanTime F₀ S n+h2q3gRowsTime S F T+(R+1)*(h2q3gPickTime S F T+1)+
      h2q3gUnitsTime m F L T+R+S+8 ≤ 100000*M^5 := by
  unfold h2q3gPlanTime h2q3gRowsTime h2q3gRowTime h2q3gPickTime h2q3gUnitsTime h2q3gDivTime
  have l1 := Nat.log_le_self 2 (S+1)
  have l2 := Nat.log_le_self 2 (T+1)
  have l3 := Nat.log_le_self 2 (m+1)
  have l4 := Nat.log_le_self 2 n
  generalize Nat.log 2 (S+1) = a1 at *
  generalize Nat.log 2 (T+1) = a2 at *
  generalize Nat.log 2 (m+1) = a3 at *
  generalize Nat.log 2 n = a4 at *
  have a1' : a1 ≤ M+1 := by omega
  have a2' : a2 ≤ M+1 := by omega
  have a3' : a3 ≤ M+1 := by omega
  have a4' : a4 ≤ M := by omega
  refine le_trans (b := (M+1)*((M+1)*((M+1)+2))+(M+1)*(M+1)+M+8 +
      ((M+1)*((M+1)*(M+1)*((M+1)+2)+1)) +
      ((M+1)*((M+1)*((M+1)+(M+1)*((M+1)*((M+1)+2)))+1)) +
      ((M+1)*((M+1)*((M+1)+2))+(M+1)*(M+2)*((M+1)+2)+(M+1)*(M+1)*(M+2)) + M + M + 8) ?_ ?_
  · gcongr
  · have e2 : M ≤ M^2 := by nlinarith
    have e3 : M^2 ≤ M^3 := by nlinarith [Nat.zero_le (M^2)]
    have e4 : M^3 ≤ M^4 := by nlinarith [Nat.zero_le (M^3)]
    have e5 : M^4 ≤ M^5 := by nlinarith [Nat.zero_le (M^4)]
    have e0 : 1 ≤ M^5 := Nat.one_le_pow _ _ hM
    ring_nf
    nlinarith

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomKCaps` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry caps (`h2Q3G_caps`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3gkc_pb (s k : ℕ) (pars : List ℕ) :
    polyBound s k pars = 2^s*((pars.map (·+1)).prod)^k := by
  unfold polyBound; rfl

theorem h2Q3G_caps_done : type_of% @h2Q3G_caps := by
  intro C Q ps
  set K0 : ℕ := 600+C.g.sizes.length+Q.F with hK0
  -- constants
  set c1 : ℕ := 1000*K0^3 with hc1
  set c2 : ℕ := 100000*K0^5 with hc2
  refine ⟨c1+c2+4096+8*(h2q3gDen C+2)^2+C.g.sizes.length, 4096+25, ?_⟩
  intro lim x _ hp hn source plan b hb mem live o hRec
  set pars := foldedScratchOracleTask.pars x with hpars
  set Qp := (pars.map (·+1)).prod with hQp
  have hQ1 : 1 ≤ Qp := h2q3nsm_Q_pos pars
  have hnQ : x.n+1 ≤ Qp := (h2q3nsm_Q_ge x).1
  have hR : h2QReqs x hp ≤ 256*Qp^5 := by
    have := (h2q3cr_poly pars).1
    rw [hpars, h2WidthMax_eq] at this
    rw [h2q3gkc_pb] at this
    simpa using this
  have hS : h2QSites x hp ≤ 256*Qp^5 := by
    have := (h2q3cr_poly pars).2
    rw [hpars, h2SitesMax_eq] at this
    rw [h2q3gkc_pb] at this
    simpa using this
  have hmid : 2*mid x hp ≤ 2*h2QSites x hp := by
    have : mid x hp ≤ h2QSites x hp := by unfold h2QSites; omega
    omega
  have hQ5 : 1 ≤ Qp^5 := Nat.one_le_pow _ _ hQ1
  have hQQ : Qp ≤ Qp^5 := by
    calc Qp = Qp^1 := (pow_one _).symm
      _ ≤ Qp^5 := Nat.pow_le_pow_right hQ1 (by norm_num)
  obtain ⟨hF, hT, hL⟩ := h2q3gkc_plan C Q.F x.n (h2QSites x hp)
  set pl := h2q3gPlan C Q.F x.n (h2QSites x hp) with hpl
  set M : ℕ := K0*Qp^5 with hM
  have hK : 600 ≤ K0 := by omega
  have hMK : Qp^5 ≤ M := Nat.le_mul_of_pos_left _ (by omega)
  have hM1 : 1 ≤ M := le_trans hQ5 hMK
  have hKM : 256*Qp^5 ≤ M := Nat.mul_le_mul_right _ (by omega)
  have hlen : C.g.sizes.length ≤ M := by
    calc C.g.sizes.length ≤ K0 := by omega
      _ = K0*1 := (mul_one _).symm
      _ ≤ K0*Qp^5 := Nat.mul_le_mul_left _ hQ5
  have hF0 : Q.F ≤ M := by
    calc Q.F ≤ K0 := by omega
      _ = K0*1 := (mul_one _).symm
      _ ≤ K0*Qp^5 := Nat.mul_le_mul_left _ hQ5
  have hSM : h2QSites x hp+1 ≤ M := by
    have : 257*Qp^5 ≤ M := Nat.mul_le_mul_right _ (by omega)
    omega
  have hRM : h2QReqs x hp ≤ M := by omega
  have hnM : x.n ≤ M := by omega
  have hmM : 2*mid x hp ≤ M := by
    have : 512*Qp^5 ≤ M := Nat.mul_le_mul_right _ (by omega)
    omega
  have hTM : pl.T ≤ M := by
    have : 600*Qp^5 ≤ M := Nat.mul_le_mul_right _ (by omega)
    omega
  have hFM : pl.F ≤ M := by omega
  have hLM : pl.L ≤ M := by omega
  have hMQ3 : M^3 ≤ K0^3*Qp^15 := by
    rw [hM, mul_pow, ← pow_mul]
  have hMQ5 : M^5 ≤ K0^5*Qp^25 := by
    rw [hM, mul_pow, ← pow_mul]
  have hc1' := h2q3gkc_cells (h2QSites x hp) (h2QReqs x hp) pl.T pl.F pl.L M hM1 (by omega) hRM hTM hFM hLM
  have hc2' := h2q3gkc_work Q.F (h2QSites x hp) (h2QReqs x hp) x.n (2*mid x hp) pl.F pl.T pl.L M
    hM1 hF0 (by omega) hRM hnM hmM hTM hFM hLM
  have hP2 : ∀ a b : ℕ, a ≤ b → 2^a*Qp^15 ≤ 2^b*Qp^(4096+25) := fun a b hab =>
    Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hab) (Nat.pow_le_pow_right hQ1 (by norm_num))
  have hP3 : ∀ a b : ℕ, a ≤ b → 2^a*Qp^25 ≤ 2^b*Qp^(4096+25) := fun a b hab =>
    Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hab) (Nat.pow_le_pow_right hQ1 (by norm_num))
  have hlt : ∀ y : ℕ, y ≤ 2^y := fun y => (Nat.lt_two_pow_self).le
  refine ⟨?_, ?_, ?_⟩
  · rw [h2q3gkc_pb]
    unfold h2q3gCells
    refine le_trans hc1' ?_
    calc 1000*M^3 ≤ 1000*(K0^3*Qp^15) := Nat.mul_le_mul_left _ hMQ3
      _ = c1*Qp^15 := by rw [hc1]; ring
      _ ≤ 2^c1*Qp^15 := Nat.mul_le_mul_right _ (hlt _)
      _ ≤ _ := hP2 _ _ (by omega)
  · rw [h2q3gkc_pb]
    unfold h2q3gWork
    refine le_trans hc2' ?_
    calc 100000*M^5 ≤ 100000*(K0^5*Qp^25) := Nat.mul_le_mul_left _ hMQ5
      _ = c2*Qp^25 := by rw [hc2]; ring
      _ ≤ 2^c2*Qp^25 := Nat.mul_le_mul_right _ (hlt _)
      _ ≤ _ := hP3 _ _ (by omega)
  · calc h2q3gW C x ≤ polyBound (4096+8*(h2q3gDen C+2)^2+C.g.sizes.length) 4096 pars := h2Q3_polyBound_n_le _ _ x
      _ ≤ _ := by
        rw [h2q3gkc_pb, h2q3gkc_pb]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
          (Nat.pow_le_pow_right hQ1 (by omega))

end
end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2Q3G_caps_done

end

/-! ### merged from `FrontierH2_Q3_DictGeomM1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry existence: arithmetic (`propShare` monotone, size formula)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem h2q3gm_floor_mono {m m' a F : ℕ} (hm : m ≤ m') (ha : a ≤ F) :
    m*a/F ≤ m'*a/F ∧ m - m*a/F ≤ m' - m'*a/F := by
  rcases Nat.eq_zero_or_pos F with rfl | hF
  · simpa using hm
  have h1 : m*a/F ≤ m'*a/F := Nat.div_le_div_right (Nat.mul_le_mul_right _ hm)
  refine ⟨h1, ?_⟩
  -- m' a/F ≤ m a/F + (m'-m)
  have h2 : m'*a/F ≤ m*a/F + (m'-m) := by
    have : m'*a ≤ m*a + (m'-m)*F := by
      have : m'*a = m*a + (m'-m)*a := by
        rw [← Nat.add_mul]; congr 1; omega
      rw [this]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ha) _
    calc m'*a/F ≤ (m*a + (m'-m)*F)/F := Nat.div_le_div_right this
      _ = m*a/F + (m'-m) := by rw [Nat.add_mul_div_right _ _ hF]
  have h3 : m*a/F ≤ m := by
    apply Nat.div_le_of_le_mul
    calc m*a ≤ m*F := Nat.mul_le_mul_left _ ha
      _ = F*m := Nat.mul_comm _ _
  omega

theorem h2q3gm_ps_le1 {F m f : ℕ} (h : F ≤ 1) : propShare m F f = m := by
  rw [propShare]; simp [h]

theorem h2q3gm_propShare_mono : ∀ (F m m' f : ℕ), m ≤ m' → propShare m F f ≤ propShare m' F f := by
  intro F
  induction F using Nat.strong_induction_on with
  | _ F ih =>
    intro m m' f hm
    by_cases hF : F ≤ 1
    · rw [h2q3gm_ps_le1 hF, h2q3gm_ps_le1 hF]; exact hm
    · rw [propShare_ge_two (by omega : 2 ≤ F), propShare_ge_two (by omega : 2 ≤ F)]
      obtain ⟨h1, h2⟩ := h2q3gm_floor_mono hm (Nat.div_le_self F 2)
      split_ifs
      · exact ih (F/2) (by omega) _ _ _ h1
      · exact ih (F-F/2) (by omega) _ _ _ h2

/-- Partial sums of the sizes are in `[0,1]`. -/
theorem h2q3gm_take_le (C : MixCert) (t : ℕ) : (C.g.sizes.take t).sum ≤ 1 := by
  have h := C.hs
  have hnn : ∀ q ∈ C.g.sizes.drop t, 0 ≤ q := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have := C.nonneg ⟨t+i, by simp at hi; omega⟩
    simpa [List.get_eq_getElem] using this
  have hd : 0 ≤ (C.g.sizes.drop t).sum := List.sum_nonneg hnn
  have := List.sum_take_add_sum_drop C.g.sizes t
  linarith

theorem h2q3gm_take_mono (C : MixCert) {s t : ℕ} (h : s ≤ t) :
    (C.g.sizes.take s).sum ≤ (C.g.sizes.take t).sum := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have hnn : ∀ q ∈ (C.g.sizes.drop s).take k, 0 ≤ q := by
    intro q hq
    have := List.mem_of_mem_take hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem this
    have := C.nonneg ⟨s+i, by simp at hi; omega⟩
    simpa [List.get_eq_getElem] using this
  have e : C.g.sizes.take (s+k) = C.g.sizes.take s ++ (C.g.sizes.drop s).take k :=
    List.take_add
  rw [e, List.sum_append]
  linarith [List.sum_nonneg hnn]

theorem h2q3gm_sizeAt_zero (C : MixCert) (h : ℕ) : h2q3gSizeAt C h 0 = 0 := by
  simp [h2q3gSizeAt]

theorem h2q3gm_sizeAt_mono (C : MixCert) (h : ℕ) : Monotone (h2q3gSizeAt C h) := by
  intro s t hst
  unfold h2q3gSizeAt
  apply Nat.floor_le_floor
  exact mul_le_mul_of_nonneg_right (h2q3gm_take_mono C hst) (by positivity)

theorem h2q3gm_sizeAt_le (C : MixCert) (h t : ℕ) : h2q3gSizeAt C h t ≤ h := by
  unfold h2q3gSizeAt
  have h1 : ((C.g.sizes.take t).sum : ℚ)*(h:ℚ) ≤ (h:ℚ) := by
    have := h2q3gm_take_le C t
    nlinarith [(Nat.cast_nonneg h : (0:ℚ) ≤ h)]
  exact (Nat.floor_le_floor h1).trans (by simp)

theorem h2q3gm_sizes_pos (C : MixCert) : 0 < C.g.sizes.length := by
  rcases Nat.eq_zero_or_pos C.g.sizes.length with h | h
  · have := C.hs
    rw [List.length_eq_zero_iff.mp h] at this
    simp at this
  · exact h

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomM5` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry existence: facts of the plan
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem h2q3gm_foldl_max (l : List ℕ) (g : ℕ → ℕ) (a : ℕ) :
    a ≤ l.foldl (fun a f => max a (g f)) a ∧ ∀ f ∈ l, g f ≤ l.foldl (fun a f => max a (g f)) a := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := ih (max a (g x))
    refine ⟨(le_max_left _ _).trans h1, ?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact (le_max_right _ _).trans h1
    · exact h2 f hf

theorem h2q3gm_nmax_ge (S F f : ℕ) (hf : f < F) : propShare S F f ≤ h2q3gNmax S F :=
  (h2q3gm_foldl_max (List.range F) (fun f => propShare S F f) 0).2 f (List.mem_range.mpr hf)

theorem h2q3gm_fam_one (S : ℕ) : (h2q3gFam 1 S).length = 1 := by
  unfold h2q3gFam; rw [balFam_one]; rfl

theorem h2q3gm_plan_facts (C : MixCert) (F₀ n S : ℕ) (hS : 0 < S) :
    let pl := h2q3gPlan C F₀ n S
    1 ≤ pl.F ∧ pl.F ≤ S ∧ pl.T = (h2q3gFam pl.F S).length ∧ pl.L+1 ≤ C.g.sizes.length ∧
      (∀ f < pl.F, propShare S pl.F f ≤ pl.nmax) ∧
      pl.T*(pl.nmax+1)^(pl.F*(pl.L+1)) ≤ n+S+1 := by
  intro pl
  have hsz := h2q3gm_sizes_pos C
  by_cases hc : (h2q3gFam (max 1 (min (min F₀ (h2q3gFcap n)) S)) S).length *
      (h2q3gNmax S (max 1 (min (min F₀ (h2q3gFcap n)) S))+1)^
        (max 1 (min (min F₀ (h2q3gFcap n)) S)*(C.g.sizes.length-1+1)) ≤ n+S+1
  · have e : pl = ⟨max 1 (min (min F₀ (h2q3gFcap n)) S),
        (h2q3gFam (max 1 (min (min F₀ (h2q3gFcap n)) S)) S).length, C.g.sizes.length-1,
        h2q3gNmax S (max 1 (min (min F₀ (h2q3gFcap n)) S))⟩ := by
      simp only [pl, h2q3gPlan]; rw [if_pos hc]
    rw [e]
    dsimp only
    refine ⟨le_max_left _ _, max_le hS (min_le_right _ _), rfl, by omega, ?_, hc⟩
    intro f hf; exact h2q3gm_nmax_ge S _ f hf
  · have e : pl = ⟨1, 1, 0, S⟩ := by
      simp only [pl, h2q3gPlan]; rw [if_neg hc]
    rw [e]
    dsimp only
    refine ⟨le_rfl, hS, (h2q3gm_fam_one S).symm, by omega, ?_, ?_⟩
    · intro f hf
      obtain rfl : f = 0 := by omega
      rw [h2q3gm_ps_le1 le_rfl]
    · simp

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKGcP` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G1 `gcopy`: the pure list facts
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- A flatten of equal-width rows. -/
theorem h2q3ngk_flat_unif {c : ℕ} : ∀ (Bs : List (List ℤ)), (∀ b ∈ Bs, b.length = c) →
    ∀ i (hi : i < Bs.length) t, t < c → Bs.flatten.getD (i*c+t) 0 = (Bs[i]).getD t 0 := by
  intro Bs
  induction Bs with
  | nil => intro _ i hi; simp at hi
  | cons b Bs ih =>
    intro h i hi t ht
    have hb : b.length = c := h b (by simp)
    cases i with
    | zero =>
      simp only [List.flatten_cons, List.getElem_cons_zero, Nat.zero_mul, Nat.zero_add]
      rw [List.getD_append _ _ _ _ (by omega)]
    | succ i =>
      simp only [List.flatten_cons, List.getElem_cons_succ]
      rw [show (i+1)*c+t = b.length + (i*c+t) by rw [hb]; ring, List.getD_append_right _ _ _ _ (by omega)]
      simp only [Nat.add_sub_cancel_left]
      exact ih (fun b' hb' => h b' (by simp [hb'])) i (by simpa using hi) t ht

/-- A flatten at a block boundary. -/
theorem h2q3ngk_flat_pref : ∀ (Bs : List (List ℤ)) (j : ℕ) (hj : j < Bs.length) (q : ℕ),
    q < (Bs[j]).length → Bs.flatten.getD (((Bs.take j).map List.length).sum+q) 0 = (Bs[j]).getD q 0 := by
  intro Bs
  induction Bs with
  | nil => intro j hj; simp at hj
  | cons b Bs ih =>
    intro j hj q hq
    cases j with
    | zero =>
      simp only [List.flatten_cons, List.getElem_cons_zero, List.take_zero, List.map_nil,
        List.sum_nil, Nat.zero_add]
      rw [List.getD_append _ _ _ _ (by simpa using hq)]
    | succ j =>
      simp only [List.flatten_cons, List.getElem_cons_succ, List.take_succ_cons, List.map_cons,
        List.sum_cons]
      rw [show b.length + ((Bs.take j).map List.length).sum + q =
        b.length + (((Bs.take j).map List.length).sum + q) by ring,
        List.getD_append_right _ _ _ _ (by omega)]
      simp only [Nat.add_sub_cancel_left]
      exact ih j (by simpa using hj) q (by simpa using hq)

/-- The block of request `j`. -/
def h2q3ngkBlkL (ieN : ℕ → List (List ℤ)) (j : ℕ) : List ℤ :=
  ((ieN j).map fun e => e ++ [(j : ℤ)]).flatten

/-- The blocks of all requests. -/
def h2q3ngkBlks (ieN : ℕ → List (List ℤ)) (reqs : ℕ) : List (List ℤ) :=
  (List.range reqs).map (h2q3ngkBlkL ieN)

/-- The offset of request `j`. -/
def h2q3ngkOff (ieN : ℕ → List (List ℤ)) (reqs j : ℕ) : ℕ :=
  (((h2q3ngkBlks ieN reqs).take j).map List.length).sum

theorem h2q3ngkBlkL_length (ieN : ℕ → List (List ℤ)) (w j : ℕ) (h : ∀ e ∈ ieN j, e.length = w) :
    (h2q3ngkBlkL ieN j).length = (ieN j).length*(w+1) := by
  unfold h2q3ngkBlkL
  rw [List.length_flatten]
  have : ∀ x ∈ (ieN j).map (fun e => e ++ [(j : ℤ)]), x.length = w+1 := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx
    simp [h e he]
  rw [List.map_congr_left this]
  simp [Function.comp_def, List.map_const', List.sum_replicate]

theorem h2q3ngkOff_zero (ieN : ℕ → List (List ℤ)) (reqs : ℕ) : h2q3ngkOff ieN reqs 0 = 0 := by
  simp [h2q3ngkOff]

theorem h2q3ngkOff_succ (ieN : ℕ → List (List ℤ)) (reqs w j : ℕ) (hj : j < reqs)
    (h : ∀ e ∈ ieN j, e.length = w) :
    h2q3ngkOff ieN reqs (j+1) = h2q3ngkOff ieN reqs j + (ieN j).length*(w+1) := by
  unfold h2q3ngkOff
  have hl : j < (h2q3ngkBlks ieN reqs).length := by simp [h2q3ngkBlks, hj]
  rw [List.take_succ, List.getElem?_eq_getElem hl]
  simp only [Option.toList_some, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  congr 1
  simp only [h2q3ngkBlks, List.getElem_map, List.getElem_range]
  exact h2q3ngkBlkL_length ieN w j h

/-- The cells of an item of a request. -/
theorem h2q3ngk_items_get (ieN : ℕ → List (List ℤ)) (reqs w : ℕ)
    (h : ∀ j < reqs, ∀ e ∈ ieN j, e.length = w) (j : ℕ) (hj : j < reqs) (i : ℕ)
    (hi : i < (ieN j).length) :
    (∀ t < w, (h2q3ngkBlks ieN reqs).flatten.getD (h2q3ngkOff ieN reqs j+i*(w+1)+t) 0 =
        ((ieN j)[i]).getD t 0) ∧
      (h2q3ngkBlks ieN reqs).flatten.getD (h2q3ngkOff ieN reqs j+i*(w+1)+w) 0 = (j : ℤ) := by
  have hl : j < (h2q3ngkBlks ieN reqs).length := by simp [h2q3ngkBlks, hj]
  have hB : (h2q3ngkBlks ieN reqs)[j] = h2q3ngkBlkL ieN j := by
    simp [h2q3ngkBlks]
  have hm : ∀ x ∈ (ieN j).map (fun e => e ++ [(j : ℤ)]), x.length = w+1 := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx
    simp [h j hj e he]
  have hbl := h2q3ngkBlkL_length ieN w j (h j hj)
  have hq : i*(w+1)+w < (h2q3ngkBlks ieN reqs)[j].length := by
    rw [hB, hbl]; nlinarith
  have key : ∀ t, t ≤ w → (h2q3ngkBlks ieN reqs).flatten.getD
      (h2q3ngkOff ieN reqs j+i*(w+1)+t) 0 = (h2q3ngkBlkL ieN j).getD (i*(w+1)+t) 0 := by
    intro t ht
    have := h2q3ngk_flat_pref (h2q3ngkBlks ieN reqs) j hl (i*(w+1)+t) (by
      rw [hB, hbl]; nlinarith)
    rw [hB] at this
    rw [← this]
    unfold h2q3ngkOff
    rw [Nat.add_assoc]
  have hu := h2q3ngk_flat_unif (c := w+1) _ hm i (by simpa using hi)
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [key t ht.le]
    unfold h2q3ngkBlkL
    rw [hu t (by omega)]
    simp only [List.getElem_map]
    rw [List.getD_append _ _ _ _ (by rw [h j hj _ (List.getElem_mem _)]; exact ht)]
  · rw [key w le_rfl]
    unfold h2q3ngkBlkL
    rw [hu w (by omega)]
    simp only [List.getElem_map]
    rw [List.getD_append_right _ _ _ _ (by rw [h j hj _ (List.getElem_mem _)])]
    simp [h j hj _ (List.getElem_mem _)]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKFacts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`: run-time reads of `F` and the request count
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

set_option maxHeartbeats 4000000 in
/-- The chain `r₀ → rd → ra → ctx` gives the request count, `rd → geo` gives `F`. -/
theorem h2q3ngk_facts {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (k : H2Q3NIObj C x hp) {mem : ℕ → ℤ} {live : Set ℤ}
    (hE : H2Q3NIEnv C Q Nb M ε ps lim k mem live) :
    ∃ rd ra ctx geo : ℕ,
      mem (k.o.r₀+1) = rd ∧ ((k.o.r₀+1 : ℕ) : ℤ) ∈ live ∧
      mem (rd+1) = ra ∧ ((rd+1 : ℕ) : ℤ) ∈ live ∧
      mem (rd+3) = geo ∧ ((rd+3 : ℕ) : ℤ) ∈ live ∧
      mem (ra+1) = ctx ∧ ((ra+1 : ℕ) : ℤ) ∈ live ∧
      mem (ctx+10)-mem (ctx+9) = (h2QReqs x hp : ℤ) ∧ ((ctx+9 : ℕ) : ℤ) ∈ live ∧
      ((ctx+10 : ℕ) : ℤ) ∈ live ∧ mem geo = (k.o.F : ℤ) ∧ (geo : ℤ) ∈ live ∧
      rd+4 ≤ k.o.r₀ ∧ ra+6 ≤ rd ∧ ctx+14 ≤ ra ∧ geo+7 ≤ rd := by
  obtain ⟨hn, source, plan, b, hb, hRec⟩ := hE
  obtain ⟨hRo, hr0r1, hSegK, hDenseK, hr1fr, -⟩ := hRec
  obtain ⟨hSeg0, hDense0, hr0fr, hBase, -⟩ := hRo
  obtain ⟨hfrd, hDA, hLn, hCat, -⟩ := hBase
  obtain ⟨hF0, hNat, -, -, -⟩ := hDA
  obtain ⟨ra, fra, dsc, geo, e, hSegR, hDenseR, hfra, hrdfr, hDictAt, hDNat, hGeo⟩ := hNat
  obtain ⟨ctx, cSeg, cSpan, c14, cOk, hbk, hbf, -⟩ := hDictAt
  obtain ⟨L', nmax', partTab, pickTab, unitTab, hGSeg, hGDense, hGle, -⟩ := hGeo
  obtain ⟨F0, stop, hIn⟩ := cOk
  obtain ⟨-, -, hStop, hCSeg, hCSpan, -⟩ := hIn
  have sl : ∀ (a n : ℕ) (hs : oracleLightDenseSpan live a n) (i : ℕ), i < n →
      ((a+i : ℕ) : ℤ) ∈ live := fun a n hs i hi => by
    have := hs i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have cx : ∀ i (hi : i < 14), mem (ctx+i) = (passContext x hp F0 stop)[i]'(by
      simpa [passContext, slabArgVals, foldedScratchOracleTask] using hi) := fun i hi => hCSeg i _
  have cl : ∀ i < 14, ((ctx+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hCSpan i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have c9 : mem (ctx+9) = (loBase x F0 : ℤ) := by
    simpa [passContext, slabArgVals, foldedScratchOracleTask] using cx 9 (by norm_num)
  have c10 : mem (ctx+10) = (hiBase x hp F0 : ℤ) := by
    simpa [passContext, slabArgVals, foldedScratchOracleTask] using cx 10 (by norm_num)
  have hw : mem (ctx+10)-mem (ctx+9) = (h2QReqs x hp : ℤ) := by
    rw [c9, c10]; simp only [hiBase, slabWidth, h2QReqs]; push_cast; ring
  have m1 : mem (k.o.r₀+1) = k.o.rd := by simpa using hSeg0 1 (by simp)
  have g1 : mem (k.o.rd+1) = ra := by simpa using hSegR 1 (by simp)
  have g3 : mem (k.o.rd+3) = geo := by simpa using hSegR 3 (by simp)
  have a1 : mem (ra+1) = ctx := by simpa using cSeg 1 (by simp)
  have f0 : mem geo = k.o.F := by simpa using hGSeg 0 (by simp)
  refine ⟨k.o.rd, ra, ctx, geo, m1, sl _ 7 hDense0 1 (by norm_num), g1, sl _ 4 hDenseR 1 (by norm_num),
    g3, sl _ 4 hDenseR 3 (by norm_num), a1, sl _ 6 cSpan 1 (by norm_num), hw, cl 9 (by norm_num),
    cl 10 (by norm_num), f0, by simpa using sl _ 7 hGDense 0 (by norm_num), by omega, by omega,
    by omega, by omega⟩
end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKRlistB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G3 `rlist`: the zeroing and counting loops
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The count cells `rOff+2z+1 := 0`. Registers `2 n`, `3 rOff`. -/
def h2q3ngkRlB : Stmt :=
  .set 6 (v 3) ;; Stmt.for 5 (v 2) (.store (v 6 +' k 1) (k 0) ;; .set 6 (v 6 +' k 2))

/-- The odd cells of the table. -/
def h2q3ngkOdd (rOff n w : ℕ) : Prop := rOff ≤ w ∧ w < rOff+2*n ∧ (w-rOff)%2 = 1

instance (rOff n w : ℕ) : Decidable (h2q3ngkOdd rOff n w) := by unfold h2q3ngkOdd; infer_instance

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3ngkRlB_run {σ : State} {r : Set ℤ} {n rOff : ℕ} (hS : Std lim)
    (h2 : σ.loc 2 = n) (h3 : σ.loc 3 = rOff) (hsp : rOff+2*n ≤ lim.space)
    (hnw : (n : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3ngkRlB σ r (50*n+30) fun σ' r' =>
      (∀ x, x < 5 → σ'.loc x = σ.loc x) ∧
      (∀ w, σ'.mem w = if h2q3ngkOdd rOff n w then 0 else σ.mem w) ∧
      (∀ i < n, ((rOff+2*i+1 : ℕ) : ℤ) ∈ r') ∧ r ⊆ r' := by
  have hw := hS.space_le
  unfold h2q3ngkRlB
  refine IEnds.ngkSet (by ngk_side [h3]) (by ngk_side [h3]) (by ngk_side []) ?_
  refine IEnds.mono (T := 50*n+30-(Expr.cost (v 3)+1)) ?_ le_rfl (fun _ _ h => h)
  refine IEnds.forVar (i := 5) (hi := v 2)
    (fun j σ1 r1 => (∀ x, x < 5 → σ1.loc x = σ.loc x) ∧ σ1.loc 6 = ((rOff+2*j : ℕ) : ℤ) ∧
      (∀ w, σ1.mem w = if h2q3ngkOdd rOff j w then 0 else σ.mem w) ∧
      (∀ i < j, ((rOff+2*i+1 : ℕ) : ℤ) ∈ r1) ∧ r ⊆ r1) n (fun _ => 40) ?_ ?_ ?_ ?_ hnw ?_
  · refine ⟨fun x hx => ?_, ?_, fun w => ?_, fun i hi => by omega, subset_rfl⟩
    · simp [Function.update_apply, show x ≠ 6 by omega, show x ≠ 5 by omega]
    · simp [Function.update_apply, h3, Expr.val]
    · simp [Function.update_apply, h2q3ngkOdd]
      intro h1 h2 h3; omega
  · intro j σ1 r1 hj hj5 ⟨e1, e6, em, el, er⟩
    refine IEnds.ngkStore (rOff+2*j+1) (by ngk_side [e6]) (by ngk_side [e6]) (by ngk_side [])
      (by omega) (by ngk_side [e6]) (by ngk_side []) (by ngk_side []) ?_
    refine IEnds.ngkSetL (by ngk_side [e6]) (by ngk_side [e6]) (by ngk_side []) ?_
    refine ⟨by simp [Function.update_apply, hj5], ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp [Function.update_apply, show x ≠ 6 by omega, show x ≠ 5 by omega, e1 x hx]
    · simp [Function.update_apply, e6]; omega
    · intro w
      simp only [Function.update_apply]
      by_cases hwj : w = rOff+2*j+1
      · subst hwj
        rw [if_pos rfl, if_pos (by unfold h2q3ngkOdd; omega)]
        simp [Expr.val]
      · rw [if_neg hwj, em w]
        by_cases ho : h2q3ngkOdd rOff j w
        · rw [if_pos ho, if_pos (by unfold h2q3ngkOdd at ho ⊢; omega)]
        · rw [if_neg ho, if_neg (by unfold h2q3ngkOdd at ho ⊢; omega)]
    · intro i hi
      simp only [Set.mem_insert_iff]
      by_cases hij : i = j
      · subst hij
        left
        simp [Expr.val]
      · right; exact el i (by omega)
    · intro x hx; exact Set.mem_insert_of_mem _ (er hx)
  · intro σ1 r1 h5 ⟨e1, e6, em, el, er⟩
    exact ⟨e1, em, el, er⟩
  · intro j σ1 r1 hj h5 ⟨e1, e6, em, el, er⟩
    have : σ1.loc 2 = n := by rw [e1 2 (by norm_num)]; exact h2
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKRlistD` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G3 `rlist`: the prefix loop
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The sum of the first `j` counts. -/
def h2q3ngkPre (c : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, c i

theorem h2q3ngkPre_mono (c : ℕ → ℕ) {j n : ℕ} (h : j ≤ n) : h2q3ngkPre c j ≤ h2q3ngkPre c n :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem h2q3ngkPre_succ (c : ℕ → ℕ) (j : ℕ) : h2q3ngkPre c (j+1) = h2q3ngkPre c j + c j := by
  simp [h2q3ngkPre, Finset.sum_range_succ]

/-- `rOff+2z := lp + Σ_{i<z} cnt i`. Registers `2 n`, `3 rOff`, `4 lp`. -/
def h2q3ngkRlD : Stmt :=
  .set 6 (v 3) ;; .set 7 (v 4) ;;
  Stmt.for 5 (v 2) (.store (v 6) (v 7) ;; .set 8 (M (v 6 +' k 1)) ;; .set 7 (v 7 +' v 8) ;;
    .set 6 (v 6 +' k 2))

/-- The even cells of the table. -/
def h2q3ngkEv (rOff n w : ℕ) : Prop := rOff ≤ w ∧ w < rOff+2*n ∧ (w-rOff)%2 = 0

instance (rOff n w : ℕ) : Decidable (h2q3ngkEv rOff n w) := by unfold h2q3ngkEv; infer_instance

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3ngkRlD_run {σ : State} {r : Set ℤ} {m n rOff lp : ℕ} (c : ℕ → ℕ) (hS : Std lim)
    (h2 : σ.loc 2 = n) (h3 : σ.loc 3 = rOff) (h4 : σ.loc 4 = lp)
    (hc : ∀ i < n, σ.mem (rOff+2*i+1) = c i) (hrc : ∀ i < n, ((rOff+2*i+1 : ℕ) : ℤ) ∈ r)
    (hsum : h2q3ngkPre c n ≤ m) (hrl : rOff+2*n ≤ lp) (hsp : lp+m ≤ lim.space)
    (hnw : (n : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3ngkRlD σ r (80*n+30) fun σ' r' =>
      (∀ x, x < 5 → σ'.loc x = σ.loc x) ∧
      (∀ w, σ'.mem w = if h2q3ngkEv rOff n w then
        ((lp+h2q3ngkPre c ((w-rOff)/2) : ℕ) : ℤ) else σ.mem w) ∧
      (∀ i < n, ((rOff+2*i : ℕ) : ℤ) ∈ r') ∧ r ⊆ r' := by
  have hw := hS.space_le
  have hpre : ∀ j ≤ n, h2q3ngkPre c j ≤ m := fun j hj =>
    le_trans (h2q3ngkPre_mono c hj) hsum
  unfold h2q3ngkRlD
  refine IEnds.ngkSet (by ngk_side [h3]) (by ngk_side [h3]) (by ngk_side []) ?_
  refine IEnds.ngkSet (by ngk_side [h4]) (by ngk_side [h4]) (by ngk_side []) ?_
  refine IEnds.mono (T := 80*n+30-(Expr.cost (v 3)+1)-(Expr.cost (v 4)+1)) ?_ le_rfl
    (fun _ _ h => h)
  refine IEnds.forVar (i := 5) (hi := v 2)
    (fun j σ1 r1 => (∀ x, x < 5 → σ1.loc x = σ.loc x) ∧ σ1.loc 6 = ((rOff+2*j : ℕ) : ℤ) ∧
      σ1.loc 7 = ((lp+h2q3ngkPre c j : ℕ) : ℤ) ∧
      (∀ w, σ1.mem w = if h2q3ngkEv rOff j w then
        ((lp+h2q3ngkPre c ((w-rOff)/2) : ℕ) : ℤ) else σ.mem w) ∧
      (∀ i < j, ((rOff+2*i : ℕ) : ℤ) ∈ r1) ∧ r ⊆ r1) n (fun _ => 70) ?_ ?_ ?_ ?_ hnw ?_
  · refine ⟨fun x hx => ?_, ?_, ?_, fun w => ?_, fun i hi => by omega, subset_rfl⟩
    · simp [Function.update_apply, show x ≠ 6 by omega, show x ≠ 5 by omega,
        show x ≠ 7 by omega]
    · simp [Function.update_apply, h3, Expr.val]
    · simp [Function.update_apply, h4, Expr.val, h2q3ngkPre]
    · simp [Function.update_apply, h2q3ngkEv]
      intro h1 h2 h3; omega
  · intro j σ1 r1 hj hj5 ⟨e1, e6, e7, em, el, er⟩
    have hpj := hpre j hj.le
    have hpj1 := hpre (j+1) hj
    have hodd : σ1.mem (rOff+2*j+1) = c j := by
      rw [em, if_neg (by unfold h2q3ngkEv; omega)]; exact hc j hj
    have hrj : ((rOff+2*j+1 : ℕ) : ℤ) ∈ r1 := er (hrc j hj)
    have hs1 := h2q3ngkPre_succ c j
    have hbd : lp + h2q3ngkPre c j + c j ≤ lim.space := by omega
    refine IEnds.ngkStoreV (rOff+2*j) ((lp+h2q3ngkPre c j : ℕ) : ℤ) (by ngk_side [e6])
      (by ngk_side [e7]) (by ngk_side [e6]) (by ngk_side [e7]) (by omega) (by ngk_side [e6])
      (by ngk_side [e7]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (c j : ℤ) (by
        rw [ngk_ldval (x := 6) (A := rOff+2*j) (by simpa using e6)]
        simp only [Function.update_apply]
        rw [if_neg (by omega), hodd]) (by ngk_side [e6]) (by ngk_side [e6, hrj]) (by ngk_side []) ?_
    refine IEnds.ngkSetV ((lp+h2q3ngkPre c (j+1) : ℕ) : ℤ) (by ngk_side [e7, hs1]) (by ngk_side [e7, hbd])
      (by ngk_side [e7]) (by ngk_side []) ?_
    refine IEnds.ngkSetLV ((rOff+2*(j+1) : ℕ) : ℤ) (by ngk_side [e6]) (by ngk_side [e6])
      (by ngk_side [e6]) (by ngk_side []) ?_
    refine ⟨by simp [Function.update_apply, hj5], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp [Function.update_apply, show x ≠ 6 by omega, show x ≠ 5 by omega, e1 x hx,
        show x ≠ 7 by omega, show x ≠ 8 by omega]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · intro w
      simp only [Function.update_apply]
      by_cases hwj : w = rOff+2*j
      · subst hwj
        rw [if_pos rfl, if_pos (by unfold h2q3ngkEv; omega)]
        rw [show (rOff+2*j-rOff)/2 = j by omega]
      · rw [if_neg hwj, em w]
        by_cases ho : h2q3ngkEv rOff j w
        · rw [if_pos ho, if_pos (by unfold h2q3ngkEv at ho ⊢; omega)]
        · rw [if_neg ho, if_neg (by unfold h2q3ngkEv at ho ⊢; omega)]
    · intro i hi
      simp only [Set.mem_insert_iff]
      by_cases hij : i = j
      · subst hij
        left
        simp [Expr.val, e6]
      · right; exact el i (by omega)
    · intro x hx; exact Set.mem_insert_of_mem _ (er hx)
  · intro σ1 r1 h5 ⟨e1, e6, e7, em, el, er⟩
    exact ⟨e1, em, el, er⟩
  · intro j σ1 r1 hj h5 ⟨e1, e6, e7, em, el, er⟩
    have : σ1.loc 2 = n := by rw [e1 2 (by norm_num)]; exact h2
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKGcM1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G1 `gcopy`: the table and source reads
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

namespace H2Q3NIObj

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The route list of request `j` (empty past the end). -/
def ieN (k : H2Q3NIObj C x hp) (j : ℕ) : List (List ℤ) :=
  if h : j < h2QReqs x hp then k.ie ⟨j, h⟩ else []

/-- The source pointer of request `j`. -/
def ptrN (k : H2Q3NIObj C x hp) (j : ℕ) : ℕ :=
  if h : j < h2QReqs x hp then k.iPtr ⟨j, h⟩ else 0

end H2Q3NIObj

theorem h2q3ngk_flatM_eq {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (k : H2Q3NIObj C x hp) :
    k.items.flatten = (h2q3ngkBlks k.ieN (h2QReqs x hp)).flatten := by
  unfold H2Q3NIObj.items h2q3ngkBlks h2q3ngkBlkL
  have e1 : ∀ z : Fin (h2QReqs x hp), ((k.ie z).map fun e => e ++ [(z.val : ℤ)]) =
      (k.ieN z.val).map fun e => e ++ [(z.val : ℤ)] := by
    intro z; simp [H2Q3NIObj.ieN, z.2]
  rw [List.flatMap_def, List.flatten_flatten, List.map_map]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, Function.comp_apply]
    rw [e1]; simp

theorem h2q3ngk_m_eq {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (k : H2Q3NIObj C x hp) :
    k.m = h2q3ngkPre (fun j => (k.ieN j).length) (h2QReqs x hp) := by
  unfold H2Q3NIObj.m h2q3ngkPre
  rw [← Fin.sum_univ_eq_sum_range (fun j => (k.ieN j).length)]
  apply Finset.sum_congr rfl
  intro z _
  simp [H2Q3NIObj.ieN, z.2]

set_option maxHeartbeats 4000000 in
theorem h2q3ngk_gc_tab {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (k : H2Q3NIObj C x hp) {mem : ℕ → ℤ} {live : Set ℤ}
    (hE : H2Q3NIEnv C Q Nb M ε ps lim k mem live) :
    mem (k.r₂+1) = (k.o.r₀ : ℤ) ∧ mem (k.r₂+2) = (k.incOff : ℤ) ∧
      ((k.r₂+1 : ℕ) : ℤ) ∈ live ∧ ((k.r₂+2 : ℕ) : ℤ) ∈ live ∧
      k.incOff+2*h2QReqs x hp ≤ k.r₂ ∧ k.r₂+3 ≤ k.fr₂ ∧
      (∀ j < h2QReqs x hp, mem (k.incOff+2*j) = (k.ptrN j : ℤ) ∧
        mem (k.incOff+2*j+1) = ((k.ieN j).length : ℤ) ∧
        ((k.incOff+2*j : ℕ) : ℤ) ∈ live ∧ ((k.incOff+2*j+1 : ℕ) : ℤ) ∈ live) ∧
      (∀ j < h2QReqs x hp, ∀ e ∈ k.ieN j, e.length = 3+2*k.o.F) ∧
      (∀ j < h2QReqs x hp, ∀ i (hi : i < (k.ieN j).length), ∀ t < 3+2*k.o.F,
        k.ptrN j+i*(3+2*k.o.F)+t < k.r₂ ∧ ((k.ptrN j+i*(3+2*k.o.F)+t : ℕ) : ℤ) ∈ live ∧
        mem (k.ptrN j+i*(3+2*k.o.F)+t) = (((k.ieN j)[i]).getD t 0)) ∧
      k.o.r₀+7 ≤ k.r₂ := by
  obtain ⟨hn, source, plan, b, hb, hRec⟩ := hE
  obtain ⟨hRo, hr0r1, hSegK, hDenseK, hr1fr, hSIn, htab, -⟩ := hRec
  have hr7 : k.o.r₀+7 ≤ k.r₂ := by
    have := hRo.2.2.1; omega
  have sl : ∀ (a n : ℕ), oracleLightDenseSpan live a n → ∀ i, i < n → ((a+i : ℕ) : ℤ) ∈ live :=
    fun a n hs i hi => by
      have := hs i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  obtain ⟨hlo, hhi, hdens⟩ := hSIn
  have s0 := hSegK 0 (by simp)
  have s1 := hSegK 1 (by simp)
  have s2 := hSegK 2 (by simp)
  simp at s0 s1 s2
  refine ⟨by simpa using s1, by simpa using s2, sl _ _ hDenseK 1 (by norm_num),
    sl _ _ hDenseK 2 (by norm_num), hhi, hr1fr, ?_, ?_, ?_, hr7⟩
  · intro j hj
    obtain ⟨e1, e2, -⟩ := htab ⟨j, hj⟩
    have a1 := e1 0 (by simp)
    have a2 := e1 1 (by simp)
    simp at a1 a2
    refine ⟨by simpa [H2Q3NIObj.ptrN, hj] using a1, by simpa [H2Q3NIObj.ieN, hj] using a2,
      sl _ _ hdens (2*j) (by omega), ?_⟩
    have := sl _ _ hdens (2*j+1) (by omega)
    simpa [Nat.add_assoc] using this
  · intro j hj e he
    obtain ⟨-, -, -, hl, -⟩ := htab ⟨j, hj⟩
    simp only [H2Q3NIObj.ieN, hj, dite_true] at he
    exact hl e he
  · intro j hj i hi t ht
    obtain ⟨-, hseg, hin, hl, -⟩ := htab ⟨j, hj⟩
    obtain ⟨-, hhi2, hd2⟩ := hin
    have hi' : i < (k.ie ⟨j, hj⟩).length := by simpa [H2Q3NIObj.ieN, hj] using hi
    have hflat := h2q3ngk_flat_unif (c := 3+2*k.o.F) (k.ie ⟨j, hj⟩) hl i hi' t ht
    have hlen : ((k.ie ⟨j, hj⟩).flatten).length = (k.ie ⟨j, hj⟩).length*(3+2*k.o.F) := by
      rw [List.length_flatten, List.map_congr_left hl]
      simp [Function.comp_def, List.sum_replicate]
    have hq : i*(3+2*k.o.F)+t < (k.ie ⟨j, hj⟩).length*(3+2*k.o.F) := by nlinarith
    have hp : k.ptrN j = k.iPtr ⟨j, hj⟩ := by simp [H2Q3NIObj.ptrN, hj]
    rw [hp]
    refine ⟨by nlinarith, ?_, ?_⟩
    · have := sl _ _ hd2 (i*(3+2*k.o.F)+t) hq
      simpa [Nat.add_assoc] using this
    · have := hseg (i*(3+2*k.o.F)+t) (by rw [hlen]; exact hq)
      rw [← Nat.add_assoc] at this
      rw [this, ← List.getD_eq_getElem _ 0, hflat]
      simp [H2Q3NIObj.ieN, hj]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKGcT` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G1 `gcopy`: the cell loop
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The memory after `P` cells of the output list `L` at `a`. -/
def h2q3ngkOut (L : List ℤ) (μ : ℕ → ℤ) (a P : ℕ) (mem : ℕ → ℤ) : Prop :=
  ∀ q, mem q = if a ≤ q ∧ q < a+P then L.getD (q-a) 0 else μ q

/-- Copies `w` cells from `M[16]` to `M[20]`. Registers `12 w`, `16` source, `20` destination. -/
def h2q3ngkGcT : Stmt :=
  Stmt.for 19 (v 12) (.store (v 20) (M (v 16)) ;; .set 16 (v 16 +' k 1) ;; .set 20 (v 20 +' k 1))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3ngkGcT_run {σ : State} {r : Set ℤ} {a Pr S w : ℕ} (L : List ℤ) (μ : ℕ → ℤ)
    (hS : Std lim) (h12 : σ.loc 12 = w) (h16 : σ.loc 16 = S) (h20 : σ.loc 20 = ((a+Pr : ℕ) : ℤ))
    (hm : h2q3ngkOut L μ a Pr σ.mem) (hl : ∀ q < Pr, ((a+q : ℕ) : ℤ) ∈ r)
    (hsrc : ∀ t < w, L.getD (Pr+t) 0 = μ (S+t) ∧ S+t < a ∧ ((S+t : ℕ) : ℤ) ∈ r)
    (hroom : a+Pr+w ≤ lim.space) (hww : (w : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3ngkGcT σ r (60*w+30) fun σ' r' =>
      (∀ x, x ≠ 19 → x ≠ 16 → x ≠ 20 → σ'.loc x = σ.loc x) ∧ σ'.loc 16 = ((S+w : ℕ) : ℤ) ∧
      σ'.loc 20 = ((a+(Pr+w) : ℕ) : ℤ) ∧ h2q3ngkOut L μ a (Pr+w) σ'.mem ∧
      (∀ q < Pr+w, ((a+q : ℕ) : ℤ) ∈ r') ∧ r ⊆ r' := by
  have hw := hS.space_le
  unfold h2q3ngkGcT
  refine IEnds.forVar (i := 19) (hi := v 12)
    (fun t σ1 r1 => (∀ x, x ≠ 19 → x ≠ 16 → x ≠ 20 → σ1.loc x = σ.loc x) ∧
      σ1.loc 16 = ((S+t : ℕ) : ℤ) ∧ σ1.loc 20 = ((a+(Pr+t) : ℕ) : ℤ) ∧
      h2q3ngkOut L μ a (Pr+t) σ1.mem ∧ (∀ q < Pr+t, ((a+q : ℕ) : ℤ) ∈ r1) ∧ r ⊆ r1) w
    (fun _ => 50) ?_ ?_ ?_ ?_ hww ?_
  · refine ⟨fun x h1 h2 h3 => ?_, ?_, ?_, ?_, ?_, subset_rfl⟩
    · simp [Function.update_apply, h1]
    · simpa [Function.update_apply] using h16
    · simpa [Function.update_apply] using h20
    · simpa [Function.update_apply] using hm
    · simpa [Function.update_apply] using hl
  · intro t σ1 r1 ht ht19 ⟨e1, e16, e20, em, el, er⟩
    obtain ⟨hv, hsa, hsr⟩ := hsrc t ht
    have hmt : σ1.mem (S+t) = μ (S+t) := by
      rw [em, if_neg (by omega)]
    have hrt : ((S+t : ℕ) : ℤ) ∈ r1 := er hsr
    refine IEnds.ngkStoreV (a+(Pr+t)) (μ (S+t)) (by ngk_side [e20]) (by rw [ngk_ldval0 e16, hmt])
      (by ngk_side [e20]) (by ngk_side [e16]) (by omega) (by ngk_side [e20])
      (by ngk_side [e16, hrt]) (by ngk_side []) ?_
    refine IEnds.ngkSet (by ngk_side [e16]) (by ngk_side [e16]) (by ngk_side []) ?_
    refine IEnds.ngkSetL (by ngk_side [e20]) (by ngk_side [e20]) (by ngk_side []) ?_
    refine ⟨by simp [Function.update_apply, ht19], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x h1 h2 h3
      simp [Function.update_apply, h1, h2, h3, e1 x h1 h2 h3]
    · simp [Function.update_apply, e16]; omega
    · simp [Function.update_apply, e20]; omega
    · intro q
      simp only [Function.update_apply]
      by_cases hq : q = a+(Pr+t)
      · subst hq
        rw [if_pos rfl, if_pos (by omega), Nat.add_sub_cancel_left, hv]
      · rw [if_neg hq, em q]
        split_ifs <;> first | rfl | omega
    · intro q hq
      simp only [Set.mem_insert_iff]
      by_cases hqt : q = Pr+t
      · subst hqt; left; simp
      · right; exact el q (by omega)
    · exact er.trans (fun x hx => Set.mem_insert_of_mem _ hx)
  · intro σ1 r1 h19 ⟨e1, e16, e20, em, el, er⟩
    exact ⟨e1, e16, e20, em, el, er⟩
  · intro t σ1 r1 ht h19 ⟨e1, e16, e20, em, el, er⟩
    have : σ1.loc 12 = w := by rw [e1 12 (by norm_num) (by norm_num) (by norm_num)]; exact h12
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKGcI` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G1 `gcopy`: the item loop
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- `i` items of width `w+1`, `i` items of width `w`. -/
def h2q3ngkBlk (w i : ℕ) : ℕ := i*(w+1)
def h2q3ngkSrc (w i : ℕ) : ℕ := i*w

theorem h2q3ngkBlk_zero (w : ℕ) : h2q3ngkBlk w 0 = 0 := by simp [h2q3ngkBlk]
theorem h2q3ngkSrc_zero (w : ℕ) : h2q3ngkSrc w 0 = 0 := by simp [h2q3ngkSrc]
theorem h2q3ngkBlk_succ (w i : ℕ) : h2q3ngkBlk w (i+1) = h2q3ngkBlk w i+(w+1) := by
  unfold h2q3ngkBlk; ring
theorem h2q3ngkSrc_succ (w i : ℕ) : h2q3ngkSrc w (i+1) = h2q3ngkSrc w i+w := by
  unfold h2q3ngkSrc; ring
theorem h2q3ngkBlk_mono (w : ℕ) {i j : ℕ} (h : i ≤ j) : h2q3ngkBlk w i ≤ h2q3ngkBlk w j :=
  Nat.mul_le_mul_right _ h

/-- The items of one request: `w` cells, then the request number (register `13`). -/
def h2q3ngkGcI : Stmt :=
  Stmt.for 18 (v 17) (h2q3ngkGcT ;; .store (v 20) (v 13) ;; .set 20 (v 20 +' k 1))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3ngkGcI_run {σ : State} {r : Set ℤ} {a off len w ptr z : ℕ} (L : List ℤ) (μ : ℕ → ℤ)
    (hS : Std lim) (h12 : σ.loc 12 = w) (h13 : σ.loc 13 = z) (h16 : σ.loc 16 = ptr)
    (h17 : σ.loc 17 = len) (h20 : σ.loc 20 = ((a+off : ℕ) : ℤ))
    (hm : h2q3ngkOut L μ a off σ.mem) (hl : ∀ q < off, ((a+q : ℕ) : ℤ) ∈ r)
    (hit : ∀ i < len, (∀ t < w, L.getD (off+(h2q3ngkBlk w i)+t) 0 = μ (ptr+(h2q3ngkSrc w i)+t) ∧ ptr+(h2q3ngkSrc w i)+t < a ∧
      ((ptr+(h2q3ngkSrc w i)+t : ℕ) : ℤ) ∈ r) ∧ L.getD (off+(h2q3ngkBlk w i)+w) 0 = z)
    (hroom : a+off+(h2q3ngkBlk w len) ≤ lim.space) (hww : (w : ℤ) ≤ lim.word)
    (hlw : (len : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3ngkGcI σ r (len*(60*w+90)+10) fun σ' r' =>
      (∀ x, x ≠ 18 → x ≠ 19 → x ≠ 16 → x ≠ 20 → σ'.loc x = σ.loc x) ∧
      σ'.loc 16 = ((ptr+(h2q3ngkSrc w len) : ℕ) : ℤ) ∧ σ'.loc 20 = ((a+(off+(h2q3ngkBlk w len)) : ℕ) : ℤ) ∧
      h2q3ngkOut L μ a (off+(h2q3ngkBlk w len)) σ'.mem ∧
      (∀ q < off+(h2q3ngkBlk w len), ((a+q : ℕ) : ℤ) ∈ r') ∧ r ⊆ r' := by
  have hw := hS.space_le
  have hc := hS.const_le
  unfold h2q3ngkGcI
  refine IEnds.forVar (i := 18) (hi := v 17)
    (fun i σ1 r1 => (∀ x, x ≠ 18 → x ≠ 19 → x ≠ 16 → x ≠ 20 → σ1.loc x = σ.loc x) ∧
      σ1.loc 16 = ((ptr+(h2q3ngkSrc w i) : ℕ) : ℤ) ∧ σ1.loc 20 = ((a+(off+(h2q3ngkBlk w i)) : ℕ) : ℤ) ∧
      h2q3ngkOut L μ a (off+(h2q3ngkBlk w i)) σ1.mem ∧
      (∀ q < off+(h2q3ngkBlk w i), ((a+q : ℕ) : ℤ) ∈ r1) ∧ r ⊆ r1) len
    (fun _ => 60*w+80) ?_ ?_ ?_ ?_ hlw ?_
  · refine ⟨fun x h1 h2 h3 h4 => ?_, ?_, ?_, ?_, ?_, subset_rfl⟩
    · simp [Function.update_apply, h1]
    · simpa [Function.update_apply, h2q3ngkSrc_zero] using h16
    · simpa [Function.update_apply, h2q3ngkBlk_zero] using h20
    · simpa [Function.update_apply, h2q3ngkBlk_zero] using hm
    · simpa [Function.update_apply, h2q3ngkBlk_zero] using hl
  · intro i σ1 r1 hi hi18 ⟨e1, e16, e20, em, el, er⟩
    obtain ⟨hsrc, hz⟩ := hit i hi
    have hroom' : a+(off+(h2q3ngkBlk w i))+w+1 ≤ lim.space := by
      have h1 := h2q3ngkBlk_mono w (show i+1 ≤ len by omega)
      have h2 := h2q3ngkBlk_succ w i
      omega
    have e12 : σ1.loc 12 = w := by rw [e1 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact h12
    have e13 : σ1.loc 13 = z := by rw [e1 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact h13
    have hT := h2q3ngkGcT_run (σ := σ1) (r := r1) (d := d) (P := P) (a := a) (Pr := off+(h2q3ngkBlk w i))
      (S := ptr+(h2q3ngkSrc w i)) (w := w) L μ hS e12 e16 e20 em el
      (fun t ht => by
        obtain ⟨h1, h2, h3⟩ := hsrc t ht
        exact ⟨h1, h2, er h3⟩) (by omega) hww
    refine IEnds.seq (60*w+30) hT ?_ (by omega)
    rintro σ2 r2 ⟨f1, f16, f20, fm, fl, fr⟩
    have f13 : σ2.loc 13 = z := by rw [f1 13 (by norm_num) (by norm_num) (by norm_num)]; exact e13
    have hzz : L.getD (off+(h2q3ngkBlk w i)+w) 0 = z := hz
    have hx : a+(off+(h2q3ngkBlk w i)+w)+1 ≤ lim.space := by omega
    refine IEnds.ngkStoreV (a+(off+(h2q3ngkBlk w i)+w)) (z : ℤ) (by ngk_side [f20]) (by ngk_side [f13])
      (by ngk_side [f20]) (by ngk_side [f13]) (by omega) (by ngk_side [f20])
      (by ngk_side [f13]) (by ngk_side []) ?_
    refine IEnds.ngkSetLV ((a+(off+(h2q3ngkBlk w (i+1))) : ℕ) : ℤ) (by
      simp only [Expr.val, Op.eval, f20]; rw [h2q3ngkBlk_succ]; push_cast; ring) (by ngk_side [f20]) (by ngk_side [f20]) (by ngk_side []) ?_
    have h2 := h2q3ngkBlk_succ w i
    have h3 := h2q3ngkSrc_succ w i
    refine ⟨by simp [Function.update_apply]; rw [f1 18 (by norm_num) (by norm_num) (by norm_num)]; exact hi18, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x h1 h2' h3' h4
      simp [Function.update_apply, h1, h2', h3', h4, f1 x h2' h3' h4, e1 x h1 h2' h3' h4]
    · simp [Function.update_apply, f16, h2q3ngkSrc_succ]; try (push_cast; ring)
    · simp [Function.update_apply, h2q3ngkBlk_succ]; try omega
    · intro q
      simp only [Function.update_apply]
      by_cases hq : q = a+(off+(h2q3ngkBlk w i)+w)
      · subst hq
        rw [if_pos rfl, if_pos (by omega), show a+(off+(h2q3ngkBlk w i)+w)-a = off+(h2q3ngkBlk w i)+w by omega, hzz]
      · rw [if_neg hq, fm q]
        split_ifs <;> first | rfl | omega
    · intro q hq
      simp only [Set.mem_insert_iff]
      by_cases hqt : q = off+(h2q3ngkBlk w i)+w
      · subst hqt; left; simp
      · right; exact fl q (by omega)
    · exact (er.trans fr).trans (fun x hx => Set.mem_insert_of_mem _ hx)
  · intro σ1 r1 h18 ⟨e1, e16, e20, em, el, er⟩
    exact ⟨e1, e16, e20, em, el, er⟩
  · intro i σ1 r1 hi h18 ⟨e1, e16, e20, em, el, er⟩
    have : σ1.loc 17 = len := by
      rw [e1 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact h17
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
    nlinarith

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKGcZ` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G1 `gcopy`: the request loop
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The items of every request. Registers `9 reqs`, `12 w`, `15 table`, `20` destination,
`21` item count. -/
def h2q3ngkGcZ : Stmt :=
  Stmt.for 13 (v 9) (.set 16 (M (v 15)) ;; .set 17 (M (v 15 +' k 1)) ;; h2q3ngkGcI ;;
    .set 15 (v 15 +' k 2) ;; .set 21 (v 21 +' v 17))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3ngkGcZ_run {σ : State} {r : Set ℤ} {a w reqs incOff m : ℕ} (L : List ℤ) (μ : ℕ → ℤ)
    (len ptr off : ℕ → ℕ) (hS : Std lim) (h9 : σ.loc 9 = reqs) (h12 : σ.loc 12 = w)
    (h15 : σ.loc 15 = incOff) (h20 : σ.loc 20 = a) (h21 : σ.loc 21 = 0)
    (hm : h2q3ngkOut L μ a 0 σ.mem) (hoff0 : off 0 = 0)
    (hoffs : ∀ j < reqs, off (j+1) = off j + h2q3ngkBlk w (len j))
    (htab : ∀ j < reqs, μ (incOff+2*j) = ptr j ∧ μ (incOff+2*j+1) = len j ∧ incOff+2*j+1 < a ∧
      ((incOff+2*j : ℕ) : ℤ) ∈ r ∧ ((incOff+2*j+1 : ℕ) : ℤ) ∈ r)
    (hit : ∀ j < reqs, ∀ i < len j, (∀ t < w, L.getD (off j+h2q3ngkBlk w i+t) 0 =
        μ (ptr j+h2q3ngkSrc w i+t) ∧ ptr j+h2q3ngkSrc w i+t < a ∧
        ((ptr j+h2q3ngkSrc w i+t : ℕ) : ℤ) ∈ r) ∧ L.getD (off j+h2q3ngkBlk w i+w) 0 = j)
    (hroom : a+off reqs ≤ lim.space) (hmono : ∀ j ≤ reqs, off j ≤ off reqs)
    (hpre : ∀ j ≤ reqs, h2q3ngkPre len j ≤ off j) (hsum : h2q3ngkPre len reqs = m)
    (hlen : ∀ j < reqs, len j ≤ off (j+1)) (hww : (w : ℤ) ≤ lim.word) (hrw : (reqs : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3ngkGcZ σ r (m*(60*w+90)+reqs*110+10) fun σ' r' =>
      (∀ x, x ≠ 13 → x ≠ 15 → x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 →
        σ'.loc x = σ.loc x) ∧ σ'.loc 21 = m ∧ h2q3ngkOut L μ a (off reqs) σ'.mem ∧
      (∀ q < off reqs, ((a+q : ℕ) : ℤ) ∈ r') ∧ r ⊆ r' := by
  have hw := hS.space_le
  have hc := hS.const_le
  unfold h2q3ngkGcZ
  refine IEnds.forVar (i := 13) (hi := v 9)
    (fun j σ1 r1 => (∀ x, x ≠ 13 → x ≠ 15 → x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 →
        σ1.loc x = σ.loc x) ∧
      σ1.loc 15 = ((incOff+2*j : ℕ) : ℤ) ∧ σ1.loc 20 = ((a+off j : ℕ) : ℤ) ∧
      σ1.loc 21 = ((h2q3ngkPre len j : ℕ) : ℤ) ∧ h2q3ngkOut L μ a (off j) σ1.mem ∧
      (∀ q < off j, ((a+q : ℕ) : ℤ) ∈ r1) ∧ r ⊆ r1) reqs
    (fun j => len j*(60*w+90)+100) ?_ ?_ ?_ ?_ hrw ?_
  · refine ⟨fun x h1 h2 h3 h4 h5 h6 h7 h8 => ?_, ?_, ?_, ?_, ?_, ?_, subset_rfl⟩
    · simp [Function.update_apply, h1]
    · simpa [Function.update_apply] using h15
    · simpa [Function.update_apply, hoff0] using h20
    · simpa [Function.update_apply, h2q3ngkPre] using h21
    · simpa [Function.update_apply, hoff0] using hm
    · intro q hq; rw [hoff0] at hq; omega
  · intro j σ1 r1 hj hj13 ⟨e1, e15, e20, e21, em, el, er⟩
    obtain ⟨t1, t2, t3, t4, t5⟩ := htab j hj
    have hj1 := hoffs j hj
    have hmj1 := hmono (j+1) (by omega)
    have hlj := hlen j hj
    have hpj := hpre j hj.le
    have hpj1 := hpre (j+1) hj
    have hps := (show h2q3ngkPre len (j+1) = h2q3ngkPre len j + len j by
      simp [h2q3ngkPre, Finset.sum_range_succ])
    have hb1 := h2q3ngkBlk_mono w (show 1 ≤ len j + 1 by omega)
    have hlb : len j ≤ h2q3ngkBlk w (len j) := by
      unfold h2q3ngkBlk; nlinarith
    have m15 : σ1.mem (incOff+2*j) = ptr j := by
      rw [em, if_neg (by omega)]; exact t1
    have m16 : σ1.mem (incOff+2*j+1) = len j := by
      rw [em, if_neg (by omega)]; exact t2
    have e12 : σ1.loc 12 = w := by
      rw [e1 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)]; exact h12
    have l15 := er t4
    have l16 := er t5
    refine IEnds.ngkSetV ((ptr j : ℕ) : ℤ) (by rw [ngk_ldval0 e15, m15]) (by ngk_side [e15])
      (by ngk_side [e15]) (by ngk_side []) ?_
    refine IEnds.ngkSetV ((len j : ℕ) : ℤ) (by
        rw [ngk_ldval (x := 15) (A := incOff+2*j) (by simp [Function.update_apply, e15])]
        exact m16) (by ngk_side [e15])
      (by ngk_side [e15]) (by ngk_side []) ?_
    have hI := h2q3ngkGcI_run (σ := ⟨Function.update (Function.update σ1.loc 16 ((ptr j : ℕ) : ℤ))
        17 ((len j : ℕ) : ℤ), σ1.mem⟩) (r := r1) (d := d) (P := P) (a := a) (off := off j)
      (len := len j) (w := w) (ptr := ptr j) (z := j) L μ hS
      (by simp [Function.update_apply, e12]) (by simp [Function.update_apply, hj13])
      (by simp [Function.update_apply]) (by simp [Function.update_apply])
      (by simpa [Function.update_apply] using e20) em el
      (fun i hi => by
        obtain ⟨h1, h2⟩ := hit j hj i hi
        exact ⟨fun t ht => by
          obtain ⟨u1, u2, u3⟩ := h1 t ht
          exact ⟨u1, u2, er u3⟩, h2⟩) (by omega) hww (by omega)
    refine IEnds.seq (len j*(60*w+90)+10) hI ?_ (by simp only [Expr.cost]; omega)
    rintro σ2 r2 ⟨f1, f16, f20, fm, fl, fr⟩
    have f17 : σ2.loc 17 = len j := by
      rw [f1 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; simp [Function.update_apply]
    have f15 : σ2.loc 15 = ((incOff+2*j : ℕ) : ℤ) := by
      rw [f1 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; simpa [Function.update_apply] using e15
    have f21 : σ2.loc 21 = ((h2q3ngkPre len j : ℕ) : ℤ) := by
      rw [f1 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; simpa [Function.update_apply] using e21
    have f13 : σ2.loc 13 = j := by
      rw [f1 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; simpa [Function.update_apply] using hj13
    refine IEnds.ngkSet (by ngk_side [f15]) (by ngk_side [f15]) (by ngk_side []) ?_
    refine IEnds.ngkSetLV ((h2q3ngkPre len (j+1) : ℕ) : ℤ) (by
        simp [Expr.val, Op.eval, Function.update_apply, f21, f17, hps])
      (by ngk_side [f21, f17]) (by ngk_side [f21, f17]) (by ngk_side []) ?_
    refine ⟨by simpa [Function.update_apply] using f13, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x h1 h2 h3 h4 h5 h6 h7 h8
      simp [Function.update_apply, h1, h2, h3, h4, h5, h6, h7, h8, f1 x h5 h6 h3 h7,
        e1 x h1 h2 h3 h4 h5 h6 h7 h8]
    · simp [Function.update_apply, f15]; omega
    · simp [Function.update_apply, f20, hj1]
    · simp [Function.update_apply]
    · rw [hj1]; exact fm
    · rw [hj1]; exact fl
    · exact er.trans fr
  · intro σ1 r1 h13 ⟨e1, e15, e20, e21, em, el, er⟩
    refine ⟨e1, ?_, em, el, er⟩
    rw [e21, hsum]
  · intro j σ1 r1 hj h13 ⟨e1, e15, e20, e21, em, el, er⟩
    have : σ1.loc 9 = reqs := by
      rw [e1 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)]; exact h9
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩
  · simp only [Expr.cost, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul]
    have hs : ∑ x ∈ Finset.range reqs, len x * (60 * w + 90) = m * (60*w+90) := by
      rw [← Finset.sum_mul, ← hsum]; rfl
    omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKRlistA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G3 `rlist`: the copy loop
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- `lp+i := second word of pair i`. Registers: `0 pr, 1 m, 4 lp`, `5` counter, `6, 7` cursors. -/
def h2q3ngkRlA : Stmt :=
  .set 6 (v 0) ;; .set 7 (v 4) ;;
  Stmt.for 5 (v 1) (.store (v 7) (M (v 6 +' k 1)) ;; .set 6 (v 6 +' k 2) ;; .set 7 (v 7 +' k 1))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3ngkRlA_run {σ : State} {r : Set ℤ} {pr m lp : ℕ} (fv : ℕ → ℤ) (hS : Std lim)
    (h0 : σ.loc 0 = pr) (h1 : σ.loc 1 = m) (h4 : σ.loc 4 = lp)
    (hv : ∀ i < m, σ.mem (pr+2*i+1) = fv i) (hr : ∀ i < m, ((pr+2*i+1 : ℕ) : ℤ) ∈ r)
    (hpl : pr+2*m ≤ lp) (hsp : lp+m ≤ lim.space) (hmw : (m : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3ngkRlA σ r (50*m+30) fun σ' r' =>
      (∀ x, x < 5 → σ'.loc x = σ.loc x) ∧
      (∀ w, σ'.mem w = if lp ≤ w ∧ w < lp+m then fv (w-lp) else σ.mem w) ∧
      (∀ i < m, ((lp+i : ℕ) : ℤ) ∈ r') ∧ r ⊆ r' := by
  have hw := hS.space_le
  unfold h2q3ngkRlA
  refine IEnds.ngkSet (by ngk_side [h0]) (by ngk_side [h0]) (by ngk_side []) ?_
  refine IEnds.ngkSet (by ngk_side [h4]) (by ngk_side [h4]) (by ngk_side []) ?_
  refine IEnds.mono (T := 50*m+30-(Expr.cost (v 0)+1)-(Expr.cost (v 4)+1)) ?_ le_rfl
    (fun _ _ h => h)
  refine IEnds.forVar (i := 5) (hi := v 1)
    (fun j σ1 r1 => (∀ x, x < 5 → σ1.loc x = σ.loc x) ∧ σ1.loc 6 = ((pr+2*j : ℕ) : ℤ) ∧
      σ1.loc 7 = ((lp+j : ℕ) : ℤ) ∧
      (∀ w, σ1.mem w = if lp ≤ w ∧ w < lp+j then fv (w-lp) else σ.mem w) ∧
      (∀ i < j, ((lp+i : ℕ) : ℤ) ∈ r1) ∧ r ⊆ r1) m (fun _ => 40) ?_ ?_ ?_ ?_ hmw ?_
  · refine ⟨fun x hx => ?_, ?_, ?_, fun w => ?_, fun i hi => by omega, subset_rfl⟩
    · simp [Function.update_apply, show x ≠ 7 by omega, show x ≠ 6 by omega,
        show x ≠ 5 by omega]
    · simp [Function.update_apply, h0, Expr.val]
    · simp [Function.update_apply, h4, Expr.val]
    · simp [Function.update_apply]
  · intro j σ1 r1 hj hj5 ⟨e1, e6, e7, em, el, er⟩
    have hmj : σ1.mem (pr+2*j+1) = fv j := by
      rw [em, if_neg (by omega)]; exact hv j hj
    have hrj : ((pr+2*j+1 : ℕ) : ℤ) ∈ r1 := er (hr j hj)
    refine IEnds.ngkStore (lp+j) (by ngk_side [e7]) (by ngk_side [e7]) (by ngk_side [e6]) (by omega)
      (by ngk_side [e7]) (by ngk_side [e6, hrj]) (by ngk_side []) ?_
    refine IEnds.ngkSet (by ngk_side [e6]) (by ngk_side [e6]) (by ngk_side []) ?_
    refine IEnds.ngkSetL (by ngk_side [e7]) (by ngk_side [e7]) (by ngk_side []) ?_
    refine ⟨by simp [Function.update_apply, hj5], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp [Function.update_apply, show x ≠ 7 by omega, show x ≠ 6 by omega,
        show x ≠ 5 by omega, e1 x hx]
    · simp [Function.update_apply, e6]; omega
    · simp [Function.update_apply, e7]; omega
    · intro w
      simp only [Function.update_apply]
      by_cases hwj : w = lp+j
      · subst hwj
        rw [if_pos rfl, if_pos (by omega)]
        rw [ngk_ldval e6, Nat.add_sub_cancel_left]
        simpa [Nat.add_assoc] using hmj
      · rw [if_neg hwj, em w]
        split_ifs <;> first | rfl | omega
    · intro i hi
      simp only [Set.mem_insert_iff]
      by_cases hij : i = j
      · subst hij
        left
        simp [Expr.val, e7]
      · right; exact el i (by omega)
    · intro x hx; exact Set.mem_insert_of_mem _ (er hx)
  · intro σ1 r1 h5 ⟨e1, e6, e7, em, el, er⟩
    exact ⟨e1, em, el, er⟩
  · intro j σ1 r1 hj h5 ⟨e1, e6, e7, em, el, er⟩
    have : σ1.loc 1 = m := by rw [e1 1 (by norm_num)]; exact h1
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKRlistC` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G3 `rlist`: the counting loop
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The number of the first `j` pairs with first word `z`. -/
def h2q3ngkCnt (a : ℕ → ℤ) (z j : ℕ) : ℕ := (List.range j).countP (fun i => decide (a i = (z : ℤ)))

theorem h2q3ngkCnt_zero (a : ℕ → ℤ) (z : ℕ) : h2q3ngkCnt a z 0 = 0 := by
  simp [h2q3ngkCnt]

theorem h2q3ngkCnt_succ (a : ℕ → ℤ) (z j : ℕ) :
    h2q3ngkCnt a z (j+1) = h2q3ngkCnt a z j + if a j = (z : ℤ) then 1 else 0 := by
  unfold h2q3ngkCnt
  rw [List.range_succ, List.countP_append]
  simp

/-- `cnt[a j] += 1` for every pair `j`. Registers `0 pr, 1 m, 3 rOff`. -/
def h2q3ngkRlC : Stmt :=
  .set 6 (v 0) ;;
  Stmt.for 5 (v 1) (.set 8 (M (v 6)) ;; .set 9 (v 3 +' v 8) ;; .set 9 (v 9 +' v 8) ;;
    .set 10 (M (v 9 +' k 1)) ;; .store (v 9 +' k 1) (v 10 +' k 1) ;; .set 6 (v 6 +' k 2))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3ngkRlC_run {σ : State} {r : Set ℤ} {pr m n rOff : ℕ} (a : ℕ → ℤ) (hS : Std lim)
    (h0 : σ.loc 0 = pr) (h1 : σ.loc 1 = m) (h3 : σ.loc 3 = rOff)
    (hav : ∀ i < m, σ.mem (pr+2*i) = a i) (han : ∀ i < m, 0 ≤ a i ∧ a i < n)
    (hr : ∀ i < m, ((pr+2*i : ℕ) : ℤ) ∈ r)
    (hz : ∀ i < n, σ.mem (rOff+2*i+1) = 0) (hrz : ∀ i < n, ((rOff+2*i+1 : ℕ) : ℤ) ∈ r)
    (hpo : pr+2*m ≤ rOff) (hsp : rOff+2*n ≤ lim.space) (hmw : (m : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3ngkRlC σ r (80*m+30) fun σ' r' =>
      (∀ x, x < 5 → σ'.loc x = σ.loc x) ∧
      (∀ w, σ'.mem w = if h2q3ngkOdd rOff n w then (h2q3ngkCnt a ((w-rOff)/2) m : ℤ) else σ.mem w) ∧
      r ⊆ r' := by
  have hw := hS.space_le
  unfold h2q3ngkRlC
  refine IEnds.ngkSet (by ngk_side [h0]) (by ngk_side [h0]) (by ngk_side []) ?_
  refine IEnds.mono (T := 80*m+30-(Expr.cost (v 0)+1)) ?_ le_rfl (fun _ _ h => h)
  refine IEnds.forVar (i := 5) (hi := v 1)
    (fun j σ1 r1 => (∀ x, x < 5 → σ1.loc x = σ.loc x) ∧ σ1.loc 6 = ((pr+2*j : ℕ) : ℤ) ∧
      (∀ w, σ1.mem w = if h2q3ngkOdd rOff n w then (h2q3ngkCnt a ((w-rOff)/2) j : ℤ) else σ.mem w) ∧
      r ⊆ r1) m (fun _ => 70) ?_ ?_ ?_ ?_ hmw ?_
  · refine ⟨fun x hx => ?_, ?_, fun w => ?_, subset_rfl⟩
    · simp [Function.update_apply, show x ≠ 6 by omega, show x ≠ 5 by omega]
    · simp [Function.update_apply, h0, Expr.val]
    · simp only [Function.update_apply]
      split_ifs with ho
      · rw [h2q3ngkCnt_zero]
        have := hz ((w-rOff)/2) (by unfold h2q3ngkOdd at ho; omega)
        rw [show rOff+2*((w-rOff)/2)+1 = w by unfold h2q3ngkOdd at ho; omega] at this
        simpa using this
      · rfl
  · intro j σ1 r1 hj hj5 ⟨e1, e6, em, er⟩
    obtain ⟨ha0, han'⟩ := han j hj
    obtain ⟨z0, hz0⟩ : ∃ z0 : ℕ, a j = z0 := ⟨(a j).toNat, by omega⟩
    have hrj : ((pr+2*j : ℕ) : ℤ) ∈ r1 := er (hr j hj)
    have hmj : σ1.mem (pr+2*j) = z0 := by
      rw [em, if_neg (by unfold h2q3ngkOdd; omega)]; rw [hav j hj, hz0]
    have hzn : z0 < n := by have := (han j hj).2; omega
    have e3 : σ1.loc 3 = rOff := by rw [e1 3 (by norm_num)]; exact h3
    have hodd : h2q3ngkOdd rOff n (rOff+2*z0+1) := by unfold h2q3ngkOdd; omega
    have hrzj : ((rOff+2*z0+1 : ℕ) : ℤ) ∈ r1 := er (hrz z0 hzn)
    have hcle : h2q3ngkCnt a z0 j ≤ j := by
      unfold h2q3ngkCnt
      exact List.countP_le_length.trans (by simp)
    have hcz : (rOff+2*z0+1-rOff)/2 = z0 := by omega
    refine IEnds.ngkSetV (z0 : ℤ) (by rw [ngk_ldval0 e6, hmj]) (by ngk_side [e6])
      (by ngk_side [e6, hrj]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (((rOff+z0 : ℕ)) : ℤ) (by ngk_side [e3]) (by ngk_side [e3])
      (by ngk_side [e3]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (((rOff+2*z0 : ℕ)) : ℤ) (by ngk_side [e3]) (by ngk_side [e3])
      (by ngk_side [e3]) (by ngk_side []) ?_
    refine IEnds.ngkSetV (h2q3ngkCnt a z0 j : ℤ) (by
        rw [ngk_ldval (x := 9) (A := rOff+2*z0) (by simp [Function.update_apply]), em, if_pos hodd, hcz])
      (by ngk_side [e3]) (by ngk_side [e3, hrzj]) (by ngk_side []) ?_
    refine IEnds.ngkStoreV (rOff+2*z0+1) ((h2q3ngkCnt a z0 j : ℤ)+1) (by ngk_side [e3])
      (by ngk_side [e3]) (by ngk_side [e3]) (by ngk_side [e3]) (by omega) (by ngk_side [e3])
      (by ngk_side [e3]) (by ngk_side []) ?_
    refine IEnds.ngkSetLV ((pr+2*(j+1) : ℕ) : ℤ) (by ngk_side [e6]) (by ngk_side [e6])
      (by ngk_side [e6]) (by ngk_side []) ?_
    refine ⟨by simp [Function.update_apply, hj5], ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp [Function.update_apply, show x ≠ 6 by omega, show x ≠ 5 by omega, e1 x hx,
        show x ≠ 8 by omega, show x ≠ 9 by omega, show x ≠ 10 by omega]
    · simp [Function.update_apply]
    · intro w
      simp only [Function.update_apply]
      by_cases hwj : w = rOff+2*z0+1
      · subst hwj
        rw [if_pos rfl, if_pos hodd, hcz, h2q3ngkCnt_succ, if_pos hz0]
        push_cast; rfl
      · rw [if_neg hwj, em w]
        by_cases ho : h2q3ngkOdd rOff n w
        · rw [if_pos ho, if_pos ho, h2q3ngkCnt_succ, if_neg]
          · simp
          · intro hh
            have : (w-rOff)/2 = z0 := by rw [hz0] at hh; omega
            unfold h2q3ngkOdd at ho; omega
        · rw [if_neg ho, if_neg ho]
    · exact er.trans (fun x hx => Set.mem_insert_of_mem _ hx)
  · intro σ1 r1 h5 ⟨e1, e6, em, er⟩
    exact ⟨e1, em, er⟩
  · intro j σ1 r1 hj h5 ⟨e1, e6, em, er⟩
    have : σ1.loc 1 = m := by rw [e1 1 (by norm_num)]; exact h1
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKRlistE` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G3 `rlist`: pure counting facts
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- Rows of two words in a segment. -/
theorem h2q3ngk_flat2 {μ : ℕ → ℤ} : ∀ (S : List (List ℤ)) (a : ℕ), (∀ p ∈ S, p.length = 2) →
    Seg μ a S.flatten → ∀ i (hi : i < S.length), μ (a+2*i) = (S.getD i []).getD 0 0 ∧
      μ (a+2*i+1) = (S.getD i []).getD 1 0 := by
  intro S
  induction S with
  | nil => intro a _ _ i hi; simp at hi
  | cons p S ih =>
    intro a hl h i hi
    obtain ⟨x, y, rfl⟩ : ∃ x y, p = [x, y] := by
      have := hl p (by simp)
      match p, this with
      | [x, y], _ => exact ⟨x, y, rfl⟩
    cases i with
    | zero =>
      have h0 := h 0 (by simp)
      have h1 := h 1 (by simp)
      simp at h0 h1
      simp [h0, h1]
    | succ i =>
      have hS : Seg μ (a+2) S.flatten := by
        intro j hj
        have := h (j+2) (by simp only [List.flatten_cons, List.length_append, List.length_cons, List.length_nil]; omega)
        simp at this
        rw [show a+2+j = a+(j+2) by omega]
        simpa using this
      have := ih (a+2) (fun q hq => hl q (by simp [hq])) hS i (by simpa using hi)
      simp only [List.getD_cons_succ]
      rw [show a+2*(i+1) = a+2+2*i by ring]
      exact this

/-- A count over indices is the count over the list. -/
theorem h2q3ngk_count_range {α : Type*} (f : α → Bool) (dflt : α) :
    ∀ S : List α, (List.range S.length).countP (fun i => f (S.getD i dflt)) = S.countP f := by
  intro S
  induction S with
  | nil => simp
  | cons x S ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map]
    simp only [List.getD_cons_zero, List.countP_cons, Function.comp_def, List.getD_cons_succ]
    rw [ih]

theorem h2q3ngk_cnt_lt (a : ℕ → ℤ) (m Z : ℕ) :
    (List.range m).countP (fun i => decide (a i < ((Z+1 : ℕ) : ℤ))) =
      (List.range m).countP (fun i => decide (a i < (Z : ℤ))) +
        (List.range m).countP (fun i => decide (a i = (Z : ℤ))) := by
  induction (List.range m) with
  | nil => simp
  | cons x l ih =>
    simp only [List.countP_cons, ih, decide_eq_true_eq]
    split_ifs <;> omega

/-- The prefix sums of the counts count the smaller first words. -/
theorem h2q3ngk_pre_cnt (a : ℕ → ℤ) (m : ℕ) (h0 : ∀ i < m, 0 ≤ a i) :
    ∀ Z, h2q3ngkPre (fun z => h2q3ngkCnt a z m) Z =
      (List.range m).countP (fun i => decide (a i < (Z : ℤ))) := by
  intro Z
  induction Z with
  | zero =>
    simp only [h2q3ngkPre, Finset.range_zero, Finset.sum_empty]
    symm
    rw [List.countP_eq_zero]
    intro i hi
    have := h0 i (List.mem_range.mp hi)
    simp; omega
  | succ Z ih =>
    rw [h2q3ngkPre_succ, ih, h2q3ngk_cnt_lt]
    rfl

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpParts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `owners` / `groups`: the parts (stubs)

One theorem per procedure of the groups kit (`FrontierH2_Q3_OwnersGrpFmt`), and the math parts.
The assembly `FrontierH2_Q3_OwnersGrp` (proved) links them; the shared sort `h2q3nlib_sort`
enters through `H2Q3NLeaf.toNG`.

| part | size | notes |
|---|---|---|
| `h2q3ngrp_g1_gcopy` | S | two nested loops over `incOff`, copy `3+2F` words and append `z` |
| `h2q3ngrp_g2_gnum` | M | one pass over the sorted rows, comparison with the previous prefix; `h2Q3NDist` is the sorted dedup of the prefixes (sortedness of `h2Q3NSorted` and `List.Sorted.take`-style prefix monotonicity) |
| `h2q3ngrp_g3_rlist` | S | counting pass over the sorted pairs (first words `< n`) |
| `h2q3ngrp_g4_driver` | M | layout of the module doc; `rl z` from the pairs of `z`: increasing since the pairs are sorted and the items of `z` are distinct (`Nodup`); `gd` from `h2Q3NDist`; `∀ s, ∃ z` since every prefix comes from an item |
| `h2q3ngrp_cost` | M | math: `m ≤ K·(h2Env+1)` on the regular set (the routes of the inventory) |
| `h2q3ngrp_caps` | S | math: every-input caps (`m ≤ polyBound 64 32 [n]` from the record, `F ≤ sites`) |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- (G1, S) -/
theorem h2q3ngrp_g1_gcopy (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) : ∃ c : ℕ,
    Nonempty (H2Q3NGPart 1 (fun A _ => A.gcopy) (fun _ _ => True)
      (H2Q3NGcopySpec C Q Nb M ε ps c)) := by
  sorry

/-- (G2, M) -/
theorem h2q3ngrp_g2_gnum : ∃ c : ℕ,
    Nonempty (H2Q3NGPart 1 (fun A _ => A.gnum) (fun _ _ => True) (H2Q3NGnumSpec c)) := by
  sorry

/-- (G3, S) -/
theorem h2q3ngrp_g3_rlist : ∃ c : ℕ,
    Nonempty (H2Q3NGPart 1 (fun A _ => A.rlist) (fun _ _ => True) (H2Q3NRlistSpec c)) := by
  sorry

/-- (G4, M) -/
theorem h2q3ngrp_g4_driver (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (c0 c1 c2 c3 : ℕ) : ∃ c : ℕ,
    Nonempty (H2Q3NGPart 1 (fun A _ => A.driver)
      (fun A P => H2Q3NSortSpec c0 A.sort P ∧ H2Q3NGcopySpec C Q Nb M ε ps c1 A P ∧
        H2Q3NGnumSpec c2 A P ∧ H2Q3NRlistSpec c3 A P)
      (H2Q3NGDriverSpec C Q Nb M ε ps c)) := by
  sorry

/-- (cost, math M) **The groups work fits the clock on the regular set.** No `0 < cols` is
needed. Route: `m = Σ_z |ie z|` equals `Σ_z |route z|` of the explicit owner (`h2Q3NRte`
↔ route, duplicate-free; inventory from `hH.1` as in `h2q3nsel_cost`), at most
`rowC·n^{incidence exponent}` (`H2MInventory`, last conjunct); `h2Q3CR_incEnv` turns this into
`C·(h2Env+1)`. The factors `log m+1 ≤ C·log n` and `2F+5` (`F = Q.F` on the regular set) are
polylogarithmic: keep the `n^{h2EnvSlack}` margin of the incidence bound against the read term
(as `h2Width_main` does for the requests). `reqs+1 ≤ C·(h2Env+1)` by `h2Width_main`. -/
theorem h2q3ngrp_cost (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (hH : H2Q3NHyp C Q M ε) : ∃ K₁ N : ℕ,
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (k : H2Q3NIObj C x hp), k.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Regular N (foldedScratchOracleTask.pars x) →
      h2Q3NGrpWork k ≤ K₁*(h2Env (foldedScratchOracleTask.pars x)+1) := by
  sorry

/-- (caps, math S) **Every-input caps.** `m ≤ polyBound 64 32 [n]` (the record),
`F ≤ sites` (`H2MGeoCap`), `sites = O(log n)` (`h2Q3K_guard`), `reqs ≤ n`. -/
theorem h2q3ngrp_caps (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) : ∃ s k : ℕ,
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (kk : H2Q3NIObj C x hp), kk.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Q3NGrpWork kk ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3NGrpCells kk ≤ polyBound s k (foldedScratchOracleTask.pars x) := by
  sorry

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKRlist` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G3 `rlist`: the part
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def h2q3ngkRlBody : Stmt := h2q3ngkRlA ;; h2q3ngkRlB ;; h2q3ngkRlC ;; h2q3ngkRlD

theorem h2q3ngk_span2 {r : Set ℤ} {a m : ℕ} (h : oracleLightDenseSpan r (a : ℤ) (2*(m : ℤ)))
    (i : ℕ) (hi : i < 2*m) : ((a+i : ℕ) : ℤ) ∈ r := by
  have := h (i : ℤ) (by positivity) (by omega)
  push_cast; exact this

theorem h2q3ngk_span_of {r : Set ℤ} {a l : ℕ} (h : ∀ i < l, ((a+i : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r (a : ℤ) (l : ℤ) := by
  intro i h0 hi
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, i = t := ⟨i.toNat, by omega⟩
  have := h t (by exact_mod_cast hi)
  push_cast at this; exact this

theorem h2q3ngk_span2_of {r : Set ℤ} {a m : ℕ} (h : ∀ i < 2*m, ((a+i : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r (a : ℤ) (2*(m : ℤ)) := by
  intro i h0 hi
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, i = t := ⟨i.toNat, by omega⟩
  have := h t (by omega)
  push_cast at this; exact this

theorem h2q3ngkRlist_spec (A : H2Q3NGAddr) (P : Program)
    (hP : P[A.rlist]? = some h2q3ngkRlBody) : H2Q3NRlistSpec 300 A P := by
  intro lim d m n pr rOff lp pairs μ r hS hd hlen hpairs hseg hdense hpr hro hlp hsp
  have hW := hS.space_le
  have hsp' : (m : ℤ) + n ≤ lim.word := by exact_mod_cast hsp
  have hmw : (m : ℤ) ≤ lim.word := by omega
  have hnw : (n : ℤ) ≤ lim.word := by omega
  set S := h2Q3NSorted pairs with hSdef
  have hperm : S.Perm pairs := List.perm_insertionSort _ _
  have hSlen : S.length = m := hperm.length_eq.trans hlen
  have hSp : ∀ p ∈ S, p.length = 2 ∧ 0 ≤ p.getD 0 0 ∧ p.getD 0 0 < n := fun p hp =>
    hpairs p (hperm.mem_iff.mp hp)
  have hrows := h2q3ngk_flat2 S pr (fun p hp => (hSp p hp).1) hseg
  set a : ℕ → ℤ := fun i => (S.getD i []).getD 0 0 with ha
  set fv : ℕ → ℤ := fun i => (S.getD i []).getD 1 0 with hfv
  have hav : ∀ i < m, μ (pr+2*i) = a i := fun i hi => (hrows i (by omega)).1
  have hvv : ∀ i < m, μ (pr+2*i+1) = fv i := fun i hi => (hrows i (by omega)).2
  have han : ∀ i < m, 0 ≤ a i ∧ a i < n := by
    intro i hi
    have hmem : S.getD i [] ∈ S := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    exact (hSp _ hmem).2
  have hrpr : ∀ i < 2*m, ((pr+i : ℕ) : ℤ) ∈ r := h2q3ngk_span2 hdense
  refine IMeets.of_body hP ?_
  unfold h2q3ngkRlBody
  have hA := h2q3ngkRlA_run (σ := ⟨frame [(pr : ℤ), (m : ℤ), (n : ℤ), (rOff : ℤ), (lp : ℤ)], μ⟩)
    (r := r) (d := d) (P := P) (pr := pr) (m := m) (lp := lp) fv hS (by simp [frame]) (by simp [frame]) (by simp [frame])
    hvv (fun i hi => by have := hrpr (2*i+1) (by omega); rwa [← Nat.add_assoc] at this)
    (by omega) (by omega) hmw
  refine IEnds.seq (50*m+30) hA ?_ (by omega)
  rintro σA rA ⟨eA1, eAm, eAl, eAr⟩
  have eAm' : ∀ w, σA.mem w = if lp ≤ w ∧ w < lp+m then fv (w-lp) else μ w := eAm
  have l2 : σA.loc 2 = n := by rw [eA1 2 (by norm_num)]; simp [frame]
  have l3 : σA.loc 3 = rOff := by rw [eA1 3 (by norm_num)]; simp [frame]
  have l4 : σA.loc 4 = lp := by rw [eA1 4 (by norm_num)]; simp [frame]
  have l0 : σA.loc 0 = pr := by rw [eA1 0 (by norm_num)]; simp [frame]
  have l1 : σA.loc 1 = m := by rw [eA1 1 (by norm_num)]; simp [frame]
  have hB := h2q3ngkRlB_run (σ := σA) (r := rA) (d := d) (P := P) (n := n) (rOff := rOff) hS l2 l3
    (by omega) hnw
  refine IEnds.seq (50*n+30) hB ?_ (by omega)
  rintro σB rB ⟨eB1, eBm, eBl, eBr⟩
  have k0 : σB.loc 0 = pr := by rw [eB1 0 (by norm_num)]; exact l0
  have k1 : σB.loc 1 = m := by rw [eB1 1 (by norm_num)]; exact l1
  have k2 : σB.loc 2 = n := by rw [eB1 2 (by norm_num)]; exact l2
  have k3 : σB.loc 3 = rOff := by rw [eB1 3 (by norm_num)]; exact l3
  have k4 : σB.loc 4 = lp := by rw [eB1 4 (by norm_num)]; exact l4
  have hC := h2q3ngkRlC_run (σ := σB) (r := rB) (d := d) (P := P) (pr := pr) (m := m) (n := n)
    (rOff := rOff) a hS k0 k1 k3
    (fun i hi => by
      rw [eBm, if_neg (by unfold h2q3ngkOdd; omega), eAm', if_neg (by omega)]; exact hav i hi)
    han
    (fun i hi => eBr (eAr (by have := hrpr (2*i) (by omega); exact this)))
    (fun i hi => by rw [eBm, if_pos (by unfold h2q3ngkOdd; omega)])
    (fun i hi => eBl i hi) hpr (by omega) hmw
  refine IEnds.seq (80*m+30) hC ?_ (by omega)
  rintro σC rC ⟨eC1, eCm, eCr⟩
  have j0 : σC.loc 0 = pr := by rw [eC1 0 (by norm_num)]; exact k0
  have j2 : σC.loc 2 = n := by rw [eC1 2 (by norm_num)]; exact k2
  have j3 : σC.loc 3 = rOff := by rw [eC1 3 (by norm_num)]; exact k3
  have j4 : σC.loc 4 = lp := by rw [eC1 4 (by norm_num)]; exact k4
  set c : ℕ → ℕ := fun z => h2q3ngkCnt a z m with hc
  have hpre := h2q3ngk_pre_cnt a m (fun i hi => (han i hi).1)
  have hsum : h2q3ngkPre c n ≤ m := by
    rw [hpre n]; exact List.countP_le_length.trans (by simp)
  have hD := h2q3ngkRlD_run (σ := σC) (r := rC) (d := d) (P := P) (m := m) (n := n)
    (rOff := rOff) (lp := lp) c hS j2 j3 j4
    (fun i hi => by
      rw [eCm, if_pos (by unfold h2q3ngkOdd; omega), show (rOff+2*i+1-rOff)/2 = i by omega])
    (fun i hi => eCr (eBl i hi)) hsum hro hlp hnw
  refine (hD.mono (by omega) ?_)
  rintro σD rD ⟨eD1, eDm, eDl, eDr⟩
  have hsub : r ⊆ rD := eAr.trans (eBr.trans (eCr.trans eDr))
  have hout : ∀ y, (y < rOff ∨ rOff+2*n ≤ y) → (y < lp ∨ lp+m ≤ y) → σD.mem y = μ y := by
    intro y h1 h2
    rw [eDm, if_neg (by unfold h2q3ngkEv; omega), eCm, if_neg (by unfold h2q3ngkOdd; omega),
      eBm, if_neg (by unfold h2q3ngkOdd; omega), eAm', if_neg (by omega)]
  have hcnt : ∀ z : ℕ, ((S.filter fun p => decide (p.getD 0 0 = (z : ℤ))).length) = c z := by
    intro z
    rw [← List.countP_eq_length_filter, ← h2q3ngk_count_range (fun p => decide (p.getD 0 0 = (z : ℤ))) [] S, hSlen]
    rfl
  have hlt : ∀ z : ℕ, (pairs.filter fun p => decide (p.getD 0 0 < (z : ℤ))).length =
      h2q3ngkPre c z := by
    intro z
    rw [hpre z, ← List.countP_eq_length_filter, ← hperm.countP_eq,
      ← h2q3ngk_count_range (fun p => decide (p.getD 0 0 < (z : ℤ))) [] S, hSlen]
  refine ⟨fun y hy => hout y hy.1 hy.2, hsub, ?_, ?_, ?_, ?_⟩
  · refine h2q3ngk_span2_of fun i hi => ?_
    by_cases hi2 : i % 2 = 0
    · rw [show rOff+i = rOff+2*(i/2) by omega]; exact eDl (i/2) (by omega)
    · rw [show rOff+i = rOff+2*(i/2)+1 by omega]
      exact eDr (eCr (eBl (i/2) (by omega)))
  · exact h2q3ngk_span_of fun i hi => eDr (eCr (eBr (eAl i hi)))
  · intro i hi
    have hi' : i < m := by simpa [hSlen] using hi
    rw [eDm, if_neg (by unfold h2q3ngkEv; omega), eCm, if_neg (by unfold h2q3ngkOdd; omega),
      eBm, if_neg (by unfold h2q3ngkOdd; omega), eAm', if_pos (by omega)]
    have hg : S.getD i [] = S[i]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    simp only [Nat.add_sub_cancel_left, List.getElem_map]
    show (S.getD i []).getD 1 0 = _
    rw [hg]
  · intro z hz i hi
    have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases hi2 with rfl | rfl
    · rw [eDm, if_pos (by unfold h2q3ngkEv; omega), show (rOff+2*z+0-rOff)/2 = z by omega]
      simp only [Nat.add_zero, List.getElem_cons_zero]
      rw [← hlt z]
    · rw [eDm, if_neg (by unfold h2q3ngkEv; omega), eCm, if_pos (by unfold h2q3ngkOdd; omega),
        show (rOff+2*z+1-rOff)/2 = z by omega]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, h2Q3NRl, List.length_map]
      rw [hcnt z]

def h2q3ngkRlistPart : H2Q3NGPart 1 (fun A _ => A.rlist) (fun _ _ => True)
    (H2Q3NRlistSpec 300) where
  lib _ := [h2q3ngkRlBody]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _
    have hA : A.rlist = base := by simpa using hown 0
    have hP : P[A.rlist]? = some h2q3ngkRlBody := by
      rw [hA]; simpa using hinst 0 (by simp)
    exact h2q3ngkRlist_spec A P hP

/-- (G3, S) -/
theorem h2q3ngrp_g3_rlist_done : type_of% @h2q3ngrp_g3_rlist :=
  ⟨300, ⟨h2q3ngkRlistPart⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3ngrp_g3_rlist_done

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKGcM2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G1 `gcopy`: offsets, then the procedure
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3ngk_off_eq (ieN : ℕ → List (List ℤ)) (reqs w : ℕ)
    (h : ∀ j < reqs, ∀ e ∈ ieN j, e.length = w) :
    ∀ j ≤ reqs, h2q3ngkOff ieN reqs j = h2q3ngkPre (fun j => (ieN j).length) j * (w+1) := by
  intro j
  induction j with
  | zero => intro _; simp [h2q3ngkOff_zero, h2q3ngkPre]
  | succ j ih =>
    intro hj
    rw [h2q3ngkOff_succ ieN reqs w j (by omega) (h j (by omega)), ih (by omega)]
    have : h2q3ngkPre (fun j => (ieN j).length) (j+1) =
        h2q3ngkPre (fun j => (ieN j).length) j + (ieN j).length := by
      simp [h2q3ngkPre, Finset.sum_range_succ]
    rw [this]; ring

theorem h2q3ngk_L_length (ieN : ℕ → List (List ℤ)) (reqs : ℕ) :
    (h2q3ngkBlks ieN reqs).flatten.length = h2q3ngkOff ieN reqs reqs := by
  unfold h2q3ngkOff
  rw [List.take_of_length_le (by simp [h2q3ngkBlks]), List.length_flatten]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKGcopy` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G1 `gcopy`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The procedure: read the table, then copy. Returns the item count. -/
def h2q3ngkGcBody : Stmt :=
  .set 2 (M (v 0 +' k 1)) ;; .set 3 (M (v 0 +' k 2)) ;;
  .set 4 (M (v 2 +' k 1)) ;; .set 5 (M (v 4 +' k 1)) ;; .set 6 (M (v 5 +' k 1)) ;;
  .set 7 (M (v 6 +' k 9)) ;; .set 8 (M (v 6 +' k 10)) ;; .set 9 (v 8 -' v 7) ;;
  .set 10 (M (v 4 +' k 3)) ;; .set 11 (M (v 10)) ;; .set 12 (v 11 +' v 11 +' k 3) ;;
  .set 15 (v 3) ;; .set 20 (v 1) ;; .set 21 (k 0) ;; h2q3ngkGcZ ;; .set 0 (v 21)

set_option maxHeartbeats 8000000 in
theorem h2q3ngkGcopy_spec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (A : H2Q3NGAddr) (P : Program)
    (hP : P[A.gcopy]? = some h2q3ngkGcBody) : H2Q3NGcopySpec C Q Nb M ε ps 300 A P := by
  intro lim d x _ hp k mem live a hE hS hd hfr hroom
  have hW := hS.space_le
  have hc := hS.const_le
  obtain ⟨rd, ra, ctx, geo, hrd, lrd, hra, lra, hgeo, lgeo, hctx, lctx, hreq, l9, l10, hF, lF,
    b1, b2, b3, b4⟩ := h2q3ngk_facts k hE
  obtain ⟨t1, t2, lt1, lt2, hinc, hfr2, htab, hlen, hsrc, hr7⟩ := h2q3ngk_gc_tab k hE
  obtain ⟨w, hw⟩ : ∃ w, w = 3+2*k.o.F := ⟨_, rfl⟩
  rw [← hw] at hlen hsrc
  set reqs := h2QReqs x hp with hreqs
  have hspace : a+(k.m+1)*(w+1) ≤ lim.space := by
    have : (4+2*k.o.F) = w+1 := by omega
    rw [this] at hroom; exact hroom
  have hsw : ((lim.space : ℕ) : ℤ) ≤ lim.word := hW
  have hr2 : k.r₂ < a := by omega
  have hw1 : w+1 ≤ (k.m+1)*(w+1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have ha4 : a < lim.space := by clear * - hspace hw1; omega
  have hFs : 2*k.o.F+4 ≤ lim.space := by clear * - hspace hw1 hw; omega
  have hbig : 1500 ≤ 300*((k.m+1)*(2*k.o.F+5)+reqs) := by
    have h5 : 5 ≤ (k.m+1)*(2*k.o.F+5) := le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos k.m))
    clear * - h5; omega
  refine IMeets.of_body hP ?_
  unfold h2q3ngkGcBody
  refine IEnds.ngkSetV (k.o.r₀ : ℤ) (by rw [ngk_ldval (A := k.r₂) (by simp [frame])]; exact t1)
    (by ngk_side [frame]) (by ngk_side [frame, lt1]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (k.incOff : ℤ) (by rw [ngk_ldval (A := k.r₂) (by simp [frame])]; exact t2)
    (by ngk_side [frame]) (by ngk_side [frame, lt2]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (rd : ℤ) (by rw [ngk_ldval (A := k.o.r₀) (by simp [frame, Function.update_apply])]; exact hrd)
    (by ngk_side [frame]) (by ngk_side [frame, lrd]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (ra : ℤ) (by rw [ngk_ldval (A := rd) (by simp [frame, Function.update_apply])]; exact hra)
    (by ngk_side [frame]) (by ngk_side [frame, lra]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (ctx : ℤ) (by rw [ngk_ldval (A := ra) (by simp [frame, Function.update_apply])]; exact hctx)
    (by ngk_side [frame]) (by ngk_side [frame, lctx]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (mem (ctx+9)) (by rw [ngk_ldval (A := ctx) (by simp [frame, Function.update_apply])])
    (by ngk_side [frame]) (by ngk_side [frame, l9]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (mem (ctx+10)) (by rw [ngk_ldval (A := ctx) (by simp [frame, Function.update_apply])])
    (by ngk_side [frame]) (by ngk_side [frame, l10]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (reqs : ℤ) (by simp [Expr.val, Op.eval, frame, Function.update_apply]; omega)
    (by ngk_side [frame]) (by ngk_side [frame]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (geo : ℤ) (by rw [ngk_ldval (A := rd) (by simp [frame, Function.update_apply])]; exact hgeo)
    (by ngk_side [frame]) (by ngk_side [frame, lgeo]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (k.o.F : ℤ) (by rw [ngk_ldval0 (A := geo) (by simp [frame, Function.update_apply])]; exact hF)
    (by ngk_side [frame]) (by ngk_side [frame, lF]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (w : ℤ) (by simp [Expr.val, Op.eval, frame, Function.update_apply, hw]; omega)
    (by ngk_side [frame]) (by ngk_side [frame]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (k.incOff : ℤ) (by simp [Expr.val, frame, Function.update_apply])
    (by ngk_side [frame]) (by ngk_side [frame]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (a : ℤ) (by simp [Expr.val, frame, Function.update_apply])
    (by ngk_side [frame]) (by ngk_side [frame]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (0 : ℤ) (by simp [Expr.val, frame, Function.update_apply])
    (by ngk_side [frame]) (by ngk_side [frame]) (by ngk_side []) ?_
  have hL := h2q3ngk_flatM_eq k
  have hmeq := h2q3ngk_m_eq k
  rw [← hreqs] at hL hmeq
  have hoffE := h2q3ngk_off_eq k.ieN reqs w (fun j hj => hlen j hj)
  have hLl := h2q3ngk_L_length k.ieN reqs
  set len : ℕ → ℕ := fun j => (k.ieN j).length with hlenD
  have hPm := fun {j n : ℕ} (h : j ≤ n) => h2q3ngkPre_mono len h
  have hPs := h2q3ngkPre_succ len
  have hmw : (a : ℤ) ≤ lim.word := by omega
  have hZ := h2q3ngkGcZ_run (lim := lim) (P := P) (d := d)
    (σ := ⟨Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (frame [(k.r₂ : ℤ), (a : ℤ)]) 2 (k.o.r₀ : ℤ)) 3 (k.incOff : ℤ)) 4 (rd : ℤ)) 5 (ra : ℤ)) 6 (ctx : ℤ)) 7 (mem (ctx+9))) 8 (mem (ctx+10))) 9 (reqs : ℤ)) 10 (geo : ℤ)) 11 (k.o.F : ℤ)) 12 (w : ℤ)) 15 (k.incOff : ℤ)) 20 (a : ℤ)) 21 (0 : ℤ), mem⟩)
    (r := live) (a := a) (w := w) (reqs := reqs) (incOff := k.incOff) (m := k.m)
    (h2q3ngkBlks k.ieN reqs).flatten mem len k.ptrN (h2q3ngkOff k.ieN reqs) hS
    (by simp [Function.update_apply, frame]) (by simp [Function.update_apply, frame])
    (by simp [Function.update_apply, frame]) (by simp [Function.update_apply, frame])
    (by simp [Function.update_apply, frame])
    (fun q => by simp [h2q3ngkOut]) (h2q3ngkOff_zero _ _)
    (fun j hj => by
      rw [h2q3ngkOff_succ k.ieN reqs w j hj (hlen j hj)]; rfl)
    (fun j hj => by
      obtain ⟨u1, u2, u3, u4⟩ := htab j hj
      refine ⟨u1, u2, ?_, u3, u4⟩
      have := hfr2; omega)
    (fun j hj i hi => by
      obtain ⟨c1, c2⟩ := h2q3ngk_items_get k.ieN reqs w (fun j hj => hlen j hj) j hj i hi
      refine ⟨fun t ht => ?_, c2⟩
      obtain ⟨v1, v2, v3⟩ := hsrc j hj i hi t ht
      refine ⟨?_, by unfold h2q3ngkSrc; omega, v2⟩
      simp only [h2q3ngkBlk, h2q3ngkSrc]
      rw [c1 t ht, v3])
    (by rw [hoffE reqs le_rfl, ← hmeq]; have h := hspace; rw [Nat.add_mul, Nat.one_mul] at h; clear * - h; omega)
    (fun j hj => by
      rw [hoffE reqs le_rfl, hoffE j hj]
      exact Nat.mul_le_mul_right _ (hPm hj))
    (fun j hj => by
      rw [hoffE j hj]; exact Nat.le_mul_of_pos_right _ (by omega))
    hmeq.symm
    (fun j hj => by
      rw [hoffE (j+1) hj, hPs]
      exact le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    (by omega) (by omega)
  have hnl : k.m*(60*w+90)+reqs*110+10+300 ≤ 300*((k.m+1)*(2*k.o.F+5)+reqs) := by
    subst hw; clear * -; nlinarith [Nat.zero_le (k.m*k.o.F), Nat.zero_le k.o.F, Nat.zero_le reqs]
  refine IEnds.seq (k.m*(60*w+90)+reqs*110+10) hZ ?_ (by simp only [Expr.cost]; omega)
  rintro σ2 r2 ⟨f1, f21, fm, fr, fs⟩
  refine IEnds.ngkSetLV (k.m : ℤ) (by simp [Expr.val, f21]) (by ngk_side [f21]) (by ngk_side [f21]) (by ngk_side []) ?_
  have hoff : h2q3ngkOff k.ieN reqs reqs = k.m*(4+2*k.o.F) := by
    rw [hoffE reqs le_rfl, ← hmeq]; rw [hw] at *; ring_nf
  refine ⟨by simp, ?_, fs, ?_, ?_⟩
  · intro y hy
    rw [fm y, if_neg]
    rw [hoff]; unfold Outside at hy; omega
  · have := h2q3ngk_span_of (r := r2) (a := a) (l := k.m*(4+2*k.o.F)) (by rw [← hoff]; exact fr)
    push_cast at this; exact this
  · rw [hL]
    intro i hi
    have hi' : i < h2q3ngkOff k.ieN reqs reqs := by rw [← hLl]; exact hi
    rw [fm (a+i), if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left,
      List.getD_eq_getElem _ _ hi]

def h2q3ngkGcopyPart (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) : H2Q3NGPart 1 (fun A _ => A.gcopy) (fun _ _ => True)
    (H2Q3NGcopySpec C Q Nb M ε ps 300) where
  lib _ := [h2q3ngkGcBody]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _
    have hA : A.gcopy = base := by simpa using hown 0
    have hP : P[A.gcopy]? = some h2q3ngkGcBody := by
      rw [hA]; simpa using hinst 0 (by simp)
    exact h2q3ngkGcopy_spec C Q Nb M ε ps A P hP

/-- (G1, S) -/
theorem h2q3ngrp_g1_gcopy_done : type_of% @h2q3ngrp_g1_gcopy :=
  fun C Q Nb M ε ps => ⟨300, ⟨h2q3ngkGcopyPart C Q Nb M ε ps⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3ngrp_g1_gcopy_done

end

/-! ### merged from `FrontierH2_Q3_OwnersLibSortList` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, the record sort: the list level

Bottom-up merge sort on lists of records: runs of width `s` (all but the last of length `s`),
merged pairwise, then doubling.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- Merge two sorted runs of records. -/
def h2q3sMerge (c d : List (List ℤ)) : List (List ℤ) :=
  c.merge d (fun a b => decide (a ≤ b))

/-- Merge adjacent runs pairwise. -/
def h2q3sPM : List (List (List ℤ)) → List (List (List ℤ))
  | [] => []
  | [c] => [c]
  | c :: d :: t => h2q3sMerge c d :: h2q3sPM t

/-- Runs: sorted, nonempty, at most `s`, all but the last exactly `s`. -/
def h2q3sGood (s : ℕ) : List (List (List ℤ)) → Prop
  | [] => True
  | c :: t => c.Pairwise (fun a b => a ≤ b) ∧ 0 < c.length ∧ c.length ≤ s ∧
      (t ≠ [] → c.length = s) ∧ h2q3sGood s t

theorem h2q3sPM_eq_nil (cs : List (List (List ℤ))) : h2q3sPM cs = [] ↔ cs = [] := by
  match cs with
  | [] => simp [h2q3sPM]
  | [c] => simp [h2q3sPM]
  | c :: d :: t => simp [h2q3sPM]

theorem h2q3sMerge_length (c d : List (List ℤ)) : (h2q3sMerge c d).length = c.length + d.length := by
  unfold h2q3sMerge; simp

theorem h2q3sMerge_sorted {c d : List (List ℤ)} (hc : c.Pairwise (fun a b => a ≤ b))
    (hd : d.Pairwise (fun a b => a ≤ b)) : (h2q3sMerge c d).Pairwise (fun a b => a ≤ b) := by
  unfold h2q3sMerge
  exact List.Pairwise.merge (r := fun a b : List ℤ => a ≤ b) hc hd

theorem h2q3sMerge_perm (c d : List (List ℤ)) : (h2q3sMerge c d).Perm (c ++ d) := by
  unfold h2q3sMerge; exact List.merge_perm_append _

theorem h2q3sGood_pm (s : ℕ) : ∀ cs : List (List (List ℤ)), h2q3sGood s cs →
    h2q3sGood (2*s) (h2q3sPM cs)
  | [], _ => trivial
  | [c], h => by
    obtain ⟨h1, h2, h3, -, -⟩ := h
    exact ⟨h1, h2, by omega, fun h => absurd rfl h, trivial⟩
  | c :: d :: t, h => by
    obtain ⟨hc1, hc2, hc3, hc4, hd1, hd2, hd3, hd4, ht⟩ := h
    have ih := h2q3sGood_pm s t ht
    have hcs : c.length = s := hc4 (by simp)
    refine ⟨h2q3sMerge_sorted hc1 hd1, ?_, ?_, fun hne => ?_, ih⟩
    · rw [h2q3sMerge_length]; omega
    · rw [h2q3sMerge_length]; omega
    · rw [h2q3sMerge_length]
      have htn : t ≠ [] := fun h => hne (by simp [h, h2q3sPM])
      have := hd4 htn
      omega

theorem h2q3sPM_perm : ∀ cs : List (List (List ℤ)), (h2q3sPM cs).flatten.Perm cs.flatten
  | [] => by simp [h2q3sPM]
  | [c] => by simp [h2q3sPM]
  | c :: d :: t => by
    have ih := h2q3sPM_perm t
    simp only [h2q3sPM, List.flatten_cons]
    have h1 := h2q3sMerge_perm c d
    have h2 : (c ++ d ++ (h2q3sPM t).flatten).Perm (c ++ d ++ t.flatten) := ih.append_left _
    have h3 := (h1.append_right (h2q3sPM t).flatten).trans h2
    simpa using h3

theorem h2q3sGood_init (rows : List (List ℤ)) : h2q3sGood 1 (rows.map fun r => [r]) := by
  induction rows with
  | nil => trivial
  | cons r t ih => exact ⟨by simp, by simp, by simp, fun _ => by simp, ih⟩

theorem h2q3sGood_final {s : ℕ} {cs : List (List (List ℤ))} (h : h2q3sGood s cs)
    (hm : cs.flatten.length ≤ s) : cs.flatten.Pairwise (fun a b => a ≤ b) := by
  match cs, h with
  | [], _ => simp
  | [c], h => simpa using h.1
  | c :: d :: t, h =>
    obtain ⟨hc1, hc2, hc3, hc4, hd1, hd2, -⟩ := h
    have := hc4 (by simp)
    simp at hm
    omega

theorem h2q3s_sorted_eq {rows l : List (List ℤ)} (hp : l.Perm rows)
    (hs : l.Pairwise (fun a b => a ≤ b)) : l = h2Q3NSorted rows := by
  unfold h2Q3NSorted
  exact List.Perm.eq_of_pairwise' (r := fun a b : List ℤ => a ≤ b) hs
    (List.pairwise_insertionSort _ _) (hp.trans (List.perm_insertionSort _ _).symm)


theorem h2q3sPM_len (cs : List (List (List ℤ))) :
    (h2q3sPM cs).flatten.length = cs.flatten.length := (h2q3sPM_perm cs).length_eq

theorem h2q3sGood_suffix {s : ℕ} : ∀ (pre rest : List (List (List ℤ))),
    h2q3sGood s (pre ++ rest) → h2q3sGood s rest
  | [], rest, h => h
  | c :: pre, rest, h => h2q3sGood_suffix pre rest h.2.2.2.2

theorem h2q3sGood_len {s : ℕ} {c : List (List ℤ)} {t : List (List (List ℤ))}
    (h : h2q3sGood s (c :: t)) : c.length = min s (c.length + t.flatten.length) := by
  obtain ⟨-, -, h3, h4, -⟩ := h
  by_cases ht : t = []
  · subst ht; simp; omega
  · have := h4 ht
    have hpos : 0 ≤ t.flatten.length := Nat.zero_le _
    omega

/-- The state of a pass between two output records. -/
def h2q3sAbs (cs : List (List (List ℤ))) (t : ℕ) (out ln rn : List (List ℤ))
    (rest : List (List (List ℤ))) (iL iR : ℕ) : Prop :=
  (∃ pre, cs = pre ++ rest) ∧
  (h2q3sPM cs).flatten = out ++ h2q3sMerge ln rn ++ (h2q3sPM rest).flatten ∧ out.length = t ∧
  ln = (cs.flatten.drop iL).take ln.length ∧ iL + ln.length ≤ cs.flatten.length ∧
  rn = (cs.flatten.drop iR).take rn.length ∧ iR + rn.length ≤ cs.flatten.length

theorem h2q3sAbs_len {cs t out ln rn rest iL iR} (h : h2q3sAbs cs t out ln rn rest iL iR) :
    t + ln.length + rn.length + rest.flatten.length = cs.flatten.length := by
  obtain ⟨-, hf, ho, -⟩ := h
  have h1 := congrArg List.length hf
  rw [h2q3sPM_len] at h1
  simp only [List.length_append, h2q3sMerge_length, h2q3sPM_len] at h1
  omega

theorem h2q3sAbs_final {cs out ln rn rest iL iR} (h : h2q3sAbs cs cs.flatten.length out ln rn rest iL iR) :
    out = (h2q3sPM cs).flatten := by
  have hl := h2q3sAbs_len h
  obtain ⟨-, hf, ho, -⟩ := h
  have e1 : ln = [] := List.length_eq_zero_iff.mp (by omega)
  have e2 : rn = [] := List.length_eq_zero_iff.mp (by omega)
  have e3 : (h2q3sPM rest).flatten = [] := List.length_eq_zero_iff.mp (by rw [h2q3sPM_len]; omega)
  rw [hf, e1, e2, e3]
  simp [h2q3sMerge]

theorem h2q3sAbs_left {cs t out x ln' rn rest iL iR}
    (h : h2q3sAbs cs t out (x :: ln') rn rest iL iR)
    (hle : rn = [] ∨ ∃ y rn', rn = y :: rn' ∧ x ≤ y) :
    h2q3sAbs cs (t+1) (out ++ [x]) ln' rn rest (iL+1) iR ∧ cs.flatten[iL]? = some x := by
  obtain ⟨hpre, hf, ho, hln, hl1, hrn, hr1⟩ := h
  simp only [List.length_cons] at hl1 hln
  have hiL : iL < cs.flatten.length := by omega
  have hd : cs.flatten.drop iL = cs.flatten[iL] :: cs.flatten.drop (iL+1) :=
    List.drop_eq_getElem_cons hiL
  rw [hd, List.take_succ_cons, List.cons.injEq] at hln
  obtain ⟨hx, hln'⟩ := hln
  have hm : h2q3sMerge (x :: ln') rn = x :: h2q3sMerge ln' rn := by
    rcases hle with rfl | ⟨y, rn', rfl, hxy⟩
    · simp [h2q3sMerge]
    · unfold h2q3sMerge
      rw [List.cons_merge_cons_pos _ _ _ (by simpa using hxy)]
  refine ⟨⟨hpre, ?_, by simp [ho], hln', by omega, hrn, hr1⟩, by rw [List.getElem?_eq_getElem hiL, hx]⟩
  rw [hf, hm]
  simp

theorem h2q3sAbs_right {cs t out ln y rn' rest iL iR}
    (h : h2q3sAbs cs t out ln (y :: rn') rest iL iR)
    (hle : ln = [] ∨ ∃ x ln', ln = x :: ln' ∧ ¬ x ≤ y) :
    h2q3sAbs cs (t+1) (out ++ [y]) ln rn' rest iL (iR+1) ∧ cs.flatten[iR]? = some y := by
  obtain ⟨hpre, hf, ho, hln, hl1, hrn, hr1⟩ := h
  simp only [List.length_cons] at hr1 hrn
  have hiR : iR < cs.flatten.length := by omega
  have hd : cs.flatten.drop iR = cs.flatten[iR] :: cs.flatten.drop (iR+1) :=
    List.drop_eq_getElem_cons hiR
  rw [hd, List.take_succ_cons, List.cons.injEq] at hrn
  obtain ⟨hy, hrn'⟩ := hrn
  have hm : h2q3sMerge ln (y :: rn') = y :: h2q3sMerge ln rn' := by
    rcases hle with rfl | ⟨x, ln', rfl, hxy⟩
    · simp [h2q3sMerge]
    · unfold h2q3sMerge
      rw [List.cons_merge_cons_neg _ _ _ (by simpa using hxy)]
  refine ⟨⟨hpre, ?_, by simp [ho], hln, hl1, hrn', by omega⟩, by rw [List.getElem?_eq_getElem hiR, hy]⟩
  rw [hf, hm]
  simp

theorem h2q3sAbs_init (cs : List (List (List ℤ))) :
    h2q3sAbs cs 0 [] [] [] cs 0 0 := by
  refine ⟨⟨[], by simp⟩, ?_, rfl, by simp, by simp, by simp, by simp⟩
  simp [h2q3sMerge]

theorem h2q3sAbs_start {s : ℕ} {cs : List (List (List ℤ))} {t : ℕ} {out : List (List ℤ)}
    {rest : List (List (List ℤ))} {iL iR : ℕ} (hg : h2q3sGood s cs)
    (h : h2q3sAbs cs t out [] [] rest iL iR) (ht : t < cs.flatten.length) :
    ∃ ln rn rest', h2q3sAbs cs t out ln rn rest' t (t+ln.length) ∧
      ln.length = min s (cs.flatten.length - t) ∧
      rn.length = min s (cs.flatten.length - t - ln.length) ∧ 0 < ln.length := by
  have hl := h2q3sAbs_len h
  obtain ⟨⟨pre, hpre⟩, hf, ho, -⟩ := h
  have hgr : h2q3sGood s rest := h2q3sGood_suffix pre rest (hpre ▸ hg)
  have hflat : cs.flatten = pre.flatten ++ rest.flatten := by rw [hpre, List.flatten_append]
  have hpl : pre.flatten.length = t := by
    have := congrArg List.length hflat
    rw [List.length_append] at this
    simp only [List.length_nil] at hl
    omega
  generalize hm : cs.flatten.length = m at *
  simp only [List.length_nil] at hl
  rcases rest with _ | ⟨c, _ | ⟨d, t'⟩⟩
  · simp only [List.flatten_nil, List.length_nil] at hl; omega
  · obtain ⟨hc1, hc2, hc3, -, -⟩ := hgr
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append] at hl hflat
    refine ⟨c, [], [], ⟨⟨pre ++ [c], by simpa using hpre⟩, ?_, ho, ?_, ?_, ?_, ?_⟩, ?_, ?_, hc2⟩
    · rw [hf]; simp [h2q3sMerge, h2q3sPM]
    · rw [hflat, ← hpl, List.drop_left, List.take_length]
    · omega
    · simp
    · simp only [List.length_nil]; omega
    · omega
    · simp; omega
  · have hc := h2q3sGood_len hgr
    have hd := h2q3sGood_len hgr.2.2.2.2
    obtain ⟨hc1, hc2, hc3, -, hgr2⟩ := hgr
    simp only [List.flatten_cons, List.length_append] at hl hflat hc hd
    refine ⟨c, d, t', ⟨⟨pre ++ [c, d], by simpa using hpre⟩, ?_, ho, ?_, ?_, ?_, ?_⟩, ?_, ?_, hc2⟩
    · rw [hf]; simp [h2q3sPM, h2q3sMerge]
    · rw [hflat, ← hpl, List.drop_left, List.take_left]
    · omega
    · rw [hflat, ← List.append_assoc, List.drop_left' (by simp [hpl]), List.take_left]
    · omega
    · omega
    · omega


theorem h2q3sAbs_headL {cs t out x ln' rn rest iL iR}
    (h : h2q3sAbs cs t out (x :: ln') rn rest iL iR) : cs.flatten[iL]? = some x := by
  obtain ⟨-, -, -, hln, hl1, -⟩ := h
  simp only [List.length_cons] at hl1 hln
  have hiL : iL < cs.flatten.length := by omega
  rw [List.drop_eq_getElem_cons hiL, List.take_succ_cons, List.cons.injEq] at hln
  rw [List.getElem?_eq_getElem hiL, hln.1]

theorem h2q3sAbs_headR {cs t out ln y rn' rest iL iR}
    (h : h2q3sAbs cs t out ln (y :: rn') rest iL iR) : cs.flatten[iR]? = some y := by
  obtain ⟨-, -, -, -, -, hrn, hr1⟩ := h
  simp only [List.length_cons] at hr1 hrn
  have hiR : iR < cs.flatten.length := by omega
  rw [List.drop_eq_getElem_cons hiR, List.take_succ_cons, List.cons.injEq] at hrn
  rw [List.getElem?_eq_getElem hiR, hrn.1]


theorem h2q3sAbs_out_mem {cs t out ln rn rest iL iR} (h : h2q3sAbs cs t out ln rn rest iL iR) :
    ∀ row ∈ out, row ∈ cs.flatten := by
  obtain ⟨-, hf, -⟩ := h
  intro row hrow
  have : row ∈ (h2q3sPM cs).flatten := by rw [hf]; simp [hrow]
  exact (h2q3sPM_perm cs).mem_iff.mp this

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKGnP` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G2 `gnum`: the pure layer

For the sorted rows `R`, `DD R w n` lists the prefixes of the rows `< n` that differ from the
previous row's prefix. `h2Q3NDist w rows = DD R w |R|` and the number of a row's prefix is
`|DD R w (j+1)|-1`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3ngk_take_lt : ∀ (w : ℕ) (a b : List ℤ), b.take w < a.take w → b < a := by
  intro w
  induction w with
  | zero => intro a b h; simp at h
  | succ w ih =>
    intro a b h
    cases a with
    | nil => simp at h
    | cons x a =>
      cases b with
      | nil => exact List.nil_lt_cons _ _
      | cons y b =>
        simp only [List.take_succ_cons, List.cons_lt_cons_iff] at h ⊢
        rcases h with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, ih _ _ h2⟩

def h2q3ngkPref (R : List (List ℤ)) (w i : ℕ) : List ℤ := (R.getD i []).take w

def h2q3ngkNew (R : List (List ℤ)) (w i : ℕ) : Bool :=
  decide (i = 0 ∨ h2q3ngkPref R w i ≠ h2q3ngkPref R w (i-1))

def h2q3ngkDD (R : List (List ℤ)) (w n : ℕ) : List (List ℤ) :=
  ((List.range n).filter (h2q3ngkNew R w)).map (h2q3ngkPref R w)

theorem h2q3ngkDD_zero (R : List (List ℤ)) (w : ℕ) : h2q3ngkDD R w 0 = [] := by
  simp [h2q3ngkDD]

theorem h2q3ngkDD_succ (R : List (List ℤ)) (w n : ℕ) :
    h2q3ngkDD R w (n+1) = h2q3ngkDD R w n ++
      (if h2q3ngkNew R w n then [h2q3ngkPref R w n] else []) := by
  unfold h2q3ngkDD
  rw [List.range_succ, List.filter_append, List.map_append]
  by_cases h : h2q3ngkNew R w n <;> simp [h]

theorem h2q3ngkPref_mono {R : List (List ℤ)} {w : ℕ} (hR : R.Pairwise (fun a b => a ≤ b))
    {i j : ℕ} (hij : i ≤ j) (hj : j < R.length) : h2q3ngkPref R w i ≤ h2q3ngkPref R w j := by
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  · have := List.pairwise_iff_getElem.mp hR i j (by omega) hj h
    unfold h2q3ngkPref
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj]
    by_contra hc
    exact absurd this (not_le.mpr (h2q3ngk_take_lt w _ _ (not_le.mp hc)))

theorem h2q3ngkDD_mem (R : List (List ℤ)) (w : ℕ) (x : List ℤ) (n : ℕ) :
    x ∈ h2q3ngkDD R w n ↔ ∃ j < n, x = h2q3ngkPref R w j := by
  constructor
  · intro h
    simp only [h2q3ngkDD, List.mem_map, List.mem_filter, List.mem_range] at h
    obtain ⟨j, ⟨hj, -⟩, rfl⟩ := h
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    have : ∀ j, ∃ i ≤ j, h2q3ngkNew R w i = true ∧ h2q3ngkPref R w i = h2q3ngkPref R w j := by
      intro j
      induction j with
      | zero => exact ⟨0, le_rfl, by simp [h2q3ngkNew], rfl⟩
      | succ j ih =>
        by_cases h : h2q3ngkPref R w (j+1) = h2q3ngkPref R w j
        · obtain ⟨i, hi, h1, h2⟩ := ih
          exact ⟨i, by omega, h1, by rw [h2, h]⟩
        · exact ⟨j+1, le_rfl, by simp [h2q3ngkNew, h], rfl⟩
    obtain ⟨i, hi, h1, h2⟩ := this j
    simp only [h2q3ngkDD, List.mem_map, List.mem_filter, List.mem_range]
    exact ⟨i, ⟨by omega, h1⟩, h2⟩

theorem h2q3ngkDD_sorted {R : List (List ℤ)} {w : ℕ} (hR : R.Pairwise (fun a b => a ≤ b)) :
    ∀ n ≤ R.length, (h2q3ngkDD R w n).Pairwise (fun a b => a < b) := by
  intro n
  induction n with
  | zero => intro _; simp [h2q3ngkDD_zero]
  | succ n ih =>
    intro hn
    rw [h2q3ngkDD_succ]
    by_cases h : h2q3ngkNew R w n = true
    · rw [if_pos h, List.pairwise_append]
      refine ⟨ih (by omega), by simp, ?_⟩
      intro x hx y hy
      simp at hy; subst hy
      obtain ⟨j, hj, rfl⟩ := (h2q3ngkDD_mem R w x n).mp hx
      have hn0 : n ≠ 0 := by omega
      have hne : h2q3ngkPref R w n ≠ h2q3ngkPref R w (n-1) := by
        simpa [h2q3ngkNew, hn0] using h
      have h1 := h2q3ngkPref_mono (w := w) hR (show j ≤ n-1 by omega) (by omega)
      have h2 := h2q3ngkPref_mono (w := w) hR (show n-1 ≤ n by omega) (by omega)
      exact lt_of_le_of_lt h1 (lt_of_le_of_ne h2 (Ne.symm hne))
    · rw [if_neg h]; simpa using ih (by omega)

theorem h2q3ngkDD_last (R : List (List ℤ)) (w : ℕ) : ∀ j, ∃ l, h2q3ngkDD R w (j+1) = l ++ [h2q3ngkPref R w j] := by
  intro j
  induction j with
  | zero => exact ⟨[], by simp [h2q3ngkDD_succ, h2q3ngkDD_zero, h2q3ngkNew]⟩
  | succ j ih =>
    obtain ⟨l, hl⟩ := ih
    rw [h2q3ngkDD_succ]
    by_cases h : h2q3ngkNew R w (j+1) = true
    · exact ⟨_, by rw [if_pos h]⟩
    · refine ⟨l, ?_⟩
      rw [if_neg h, hl]
      have : h2q3ngkPref R w (j+1) = h2q3ngkPref R w j := by
        simpa [h2q3ngkNew] using h
      simp [this]

theorem h2q3ngkDD_ext (R : List (List ℤ)) (w : ℕ) {j n : ℕ} (h : j ≤ n) :
    ∃ t, h2q3ngkDD R w n = h2q3ngkDD R w j ++ t := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ n _ ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t ++ (if h2q3ngkNew R w n then [h2q3ngkPref R w n] else []), ?_⟩
    rw [h2q3ngkDD_succ, ht, List.append_assoc]

/-- The number of the prefix of row `j`. -/
theorem h2q3ngkDD_idx {R : List (List ℤ)} {w : ℕ} (hR : R.Pairwise (fun a b => a ≤ b))
    {j : ℕ} (hj : j < R.length) :
    (h2q3ngkDD R w R.length).idxOf (h2q3ngkPref R w j) = (h2q3ngkDD R w (j+1)).length - 1 := by
  obtain ⟨l, hl⟩ := h2q3ngkDD_last R w j
  obtain ⟨t, ht⟩ := h2q3ngkDD_ext R w (show j+1 ≤ R.length by omega)
  have hnd : (h2q3ngkDD R w R.length).Nodup :=
    (h2q3ngkDD_sorted hR R.length le_rfl).imp (fun h => ne_of_lt h)
  have hlj : (h2q3ngkDD R w (j+1)).length - 1 = l.length := by rw [hl]; simp
  have ht' : h2q3ngkDD R w R.length = (l ++ [h2q3ngkPref R w j]) ++ t := by rw [ht, hl]
  have hlen : (h2q3ngkDD R w (j+1)).length - 1 < (h2q3ngkDD R w R.length).length := by
    rw [hlj, ht']; simp
  have hget : (h2q3ngkDD R w R.length)[(h2q3ngkDD R w (j+1)).length - 1] = h2q3ngkPref R w j := by
    simp only [hlj]
    simp only [ht']
    rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
    simp
  rw [← hget]
  exact hnd.idxOf_getElem _ hlen

theorem h2q3ngk_dist_eq (w : ℕ) (rows : List (List ℤ)) :
    h2Q3NDist w rows = h2q3ngkDD (h2Q3NSorted rows) w rows.length := by
  set R := h2Q3NSorted rows with hRd
  have hperm : R.Perm rows := List.perm_insertionSort _ _
  have hsorted : R.Pairwise (fun a b => a ≤ b) := List.pairwise_insertionSort _ _
  have hRl : R.length = rows.length := hperm.length_eq
  rw [← hRl]
  unfold h2Q3NDist
  have hDs := h2q3ngkDD_sorted (w := w) hsorted R.length le_rfl
  have hnd : (h2q3ngkDD R w R.length).Nodup := hDs.imp (fun h => ne_of_lt h)
  have hmem : ∀ x, x ∈ h2q3ngkDD R w R.length ↔ x ∈ (rows.map fun row => row.take w).dedup := by
    intro x
    rw [h2q3ngkDD_mem, List.mem_dedup, List.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨R[j], hperm.mem_iff.mp (List.getElem_mem _), ?_⟩
      have hg : R.getD j [] = R[j] := List.getD_eq_getElem _ _ hj
      simp only [h2q3ngkPref, hg]
    · rintro ⟨row, hrow, rfl⟩
      obtain ⟨j, hj, hjr⟩ := List.getElem_of_mem (hperm.mem_iff.mpr hrow)
      have hg : R.getD j [] = R[j] := List.getD_eq_getElem _ _ hj
      exact ⟨j, hj, by simp only [h2q3ngkPref, hg, hjr]⟩
  have hp1 : (h2q3ngkDD R w R.length).Perm (rows.map fun row => row.take w).dedup :=
    (List.perm_ext_iff_of_nodup hnd (List.nodup_dedup _)).mpr hmem
  have hp2 := List.perm_insertionSort (fun a b : List ℤ => a ≤ b)
    (rows.map fun row => row.take w).dedup
  unfold h2Q3NSorted
  refine List.Perm.eq_of_pairwise' (r := fun a b : List ℤ => a ≤ b)
    (List.pairwise_insertionSort _ _) (hDs.imp (fun h => le_of_lt h)) (hp2.trans hp1.symm)

theorem h2q3ngk_take_eq_iff {A B : List ℤ} {w : ℕ} (hA : w ≤ A.length) (hB : w ≤ B.length) :
    A.take w = B.take w ↔ ∀ t < w, A.getD t 0 = B.getD t 0 := by
  constructor
  · intro h t ht
    have := congrArg (fun l => l.getD t 0) h
    simpa [List.getD_eq_getElem?_getD, List.getElem?_take, ht] using this
  · intro h
    apply List.ext_getElem?
    intro n
    by_cases hn : n < w
    · have := h n hn
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
      simp [List.getElem?_take, hn, List.getElem?_eq_getElem (show n < A.length by omega),
        List.getElem?_eq_getElem (show n < B.length by omega), this]
    · simp [List.getElem?_take, hn]

theorem h2q3ngkNew_iff {R : List (List ℤ)} {w : ℕ} (hl : ∀ row ∈ R, row.length = w+1)
    {i : ℕ} (hi : i < R.length) (h0 : i ≠ 0) :
    h2q3ngkNew R w i = true ↔
      ¬ ∀ t < w, (R.getD i []).getD t 0 = (R.getD (i-1) []).getD t 0 := by
  have h1 : (R.getD i []).length = w+1 := hl _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _)
  have h2 : (R.getD (i-1) []).length = w+1 :=
    hl _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
  simp only [h2q3ngkNew, h2q3ngkPref, decide_eq_true_eq, h0, false_or]
  exact not_congr (h2q3ngk_take_eq_iff (by omega) (by omega))

theorem h2q3ngkDD_length (R : List (List ℤ)) (w n : ℕ) : (h2q3ngkDD R w n).length ≤ n := by
  induction n with
  | zero => simp [h2q3ngkDD_zero]
  | succ n ih => rw [h2q3ngkDD_succ]; split_ifs <;> simp <;> omega

theorem h2q3ngkDD_flat_len (R : List (List ℤ)) (w n : ℕ) (hl : ∀ row ∈ R, row.length = w+1)
    (hn : n ≤ R.length) : (h2q3ngkDD R w n).flatten.length = (h2q3ngkDD R w n).length * w := by
  rw [List.length_flatten]
  have : ∀ x ∈ h2q3ngkDD R w n, x.length = w := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := (h2q3ngkDD_mem R w x n).mp hx
    have : (R.getD j []).length = w+1 := hl _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
    simp only [h2q3ngkPref, List.length_take, this]; omega
  rw [List.map_congr_left this]
  simp [Function.comp_def, List.sum_replicate]

theorem h2q3ngkDD_flat_new {R : List (List ℤ)} {w : ℕ} (hl : ∀ row ∈ R, row.length = w+1)
    {i : ℕ} (hi : i < R.length) (hnew : h2q3ngkNew R w i = true) {t : ℕ} (ht : t < w) :
    (h2q3ngkDD R w R.length).flatten.getD ((h2q3ngkDD R w i).length*w+t) 0 =
      (R.getD i []).getD t 0 := by
  obtain ⟨s, hs⟩ := h2q3ngkDD_ext R w (show i+1 ≤ R.length by omega)
  have hrow : (R.getD i []).length = w+1 :=
    hl _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _)
  have hflen := h2q3ngkDD_flat_len R w i hl (by omega)
  rw [hs, h2q3ngkDD_succ, if_pos hnew]
  simp only [List.append_assoc, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.singleton_append]
  rw [List.getD_append_right _ _ _ _ (by omega)]
  rw [show (h2q3ngkDD R w i).length*w+t-(h2q3ngkDD R w i).flatten.length = t by omega]
  have hlenp : (h2q3ngkPref R w i).length = w := by
    simp only [h2q3ngkPref, List.length_take, hrow]; omega
  rw [List.getD_append _ _ _ _ (by omega)]
  simp [h2q3ngkPref, List.getD_eq_getElem?_getD, List.getElem?_take, ht]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKGnD` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G2 `gnum`: the comparison loop
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- `M[9] := 1` if the `w` cells at `M[6]` and `M[14]` differ (`M[9]` starts `0`). Registers
`12 w`, `13` loop. -/
def h2q3ngkGnD : Stmt :=
  Stmt.for 13 (v 12) (Stmt.ite (M (v 6 +' v 13) =' M (v 14 +' v 13)) .skip (.set 9 (k 1)))

theorem ngk_ldval2 {σ : State} {x y A B : ℕ} (hx : σ.loc x = A) (hy : σ.loc y = B) :
    (M (v x +' v y)).val σ = σ.mem (A+B) := by
  simp only [Expr.val, Op.eval, hx, hy]
  rw [← Nat.cast_add, Int.toNat_natCast]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3ngkGnD_run {σ : State} {r : Set ℤ} {w p q : ℕ} (f g : ℕ → ℤ) (hS : Std lim)
    (h12 : σ.loc 12 = w) (h6 : σ.loc 6 = p) (h14 : σ.loc 14 = q) (h9 : σ.loc 9 = 0)
    (hp : ∀ t < w, σ.mem (p+t) = f t ∧ p+t < lim.space ∧ ((p+t : ℕ) : ℤ) ∈ r)
    (hq : ∀ t < w, σ.mem (q+t) = g t ∧ q+t < lim.space ∧ ((q+t : ℕ) : ℤ) ∈ r)
    (hww : (w : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3ngkGnD σ r (50*w+30) fun σ' r' =>
      (∀ x, x ≠ 13 → x ≠ 9 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 9 = if ∀ t < w, f t = g t then (0 : ℤ) else 1 := by
  have hw := hS.space_le
  unfold h2q3ngkGnD
  refine IEnds.forVar (i := 13) (hi := v 12)
    (fun j σ1 r1 => (∀ x, x ≠ 13 → x ≠ 9 → σ1.loc x = σ.loc x) ∧ σ1.mem = σ.mem ∧ r1 = r ∧
      σ1.loc 9 = if ∀ t < j, f t = g t then (0 : ℤ) else 1) w (fun _ => 40) ?_ ?_ ?_ ?_ hww ?_
  · refine ⟨fun x h1 h2 => ?_, rfl, rfl, ?_⟩
    · simp [Function.update_apply, h1]
    · simpa [Function.update_apply] using h9
  · intro t σ1 r1 ht ht13 ⟨e1, em, er, e9⟩
    subst er
    have a6 : σ1.loc 6 = p := by rw [e1 6 (by norm_num) (by norm_num)]; exact h6
    have a14 : σ1.loc 14 = q := by rw [e1 14 (by norm_num) (by norm_num)]; exact h14
    obtain ⟨p1, p2, p3⟩ := hp t ht
    obtain ⟨q1, q2, q3⟩ := hq t ht
    have m1 : (M (v 6 +' v 13)).val σ1 = f t := by
      rw [ngk_ldval2 a6 ht13, em]; exact p1
    have m2 : (M (v 14 +' v 13)).val σ1 = g t := by
      rw [ngk_ldval2 a14 ht13, em]; exact q1
    refine IEnds.ite (by ngk_side [a6, a14, ht13]) (by simp [OracleNativeConditionReads, OracleNativeExpressionReads, Expr.val, Op.eval, a6, a14, ht13]; exact ⟨p3, q3⟩) (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost, Expr.cost])
    · have hcm : f t = g t := by rw [← m1, ← m2]; exact hc
      refine IEnds.skip ⟨by simp [Function.update_apply, ht13], fun x h1 h2 => ?_, em, rfl, ?_⟩
      · simp [Function.update_apply, h1, h2, e1 x h1 h2]
      · have h9' : (Function.update σ1.loc 13 ((t:ℤ)+1)) 9 = σ1.loc 9 := by
          simp [Function.update_apply]
        show (Function.update σ1.loc 13 ((t:ℤ)+1)) 9 = _
        rw [h9', e9]
        have key : (∀ t' < t+1, f t' = g t') ↔ ∀ t' < t, f t' = g t' :=
          ⟨fun h t' ht' => h t' (by omega), fun h t' ht' => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with h1 | rfl
            · exact h t' h1
            · exact hcm⟩
        exact if_congr key.symm rfl rfl
    · have hcm : f t ≠ g t := by rw [← m1, ← m2]; exact hc
      refine IEnds.ngkSetLV (1 : ℤ) (by simp [Expr.val]) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
      refine ⟨by simp [Function.update_apply, ht13], fun x h1 h2 => ?_, em, rfl, ?_⟩
      · simp [Function.update_apply, h1, h2, e1 x h1 h2]
      · have h9' : (Function.update (Function.update σ1.loc 9 1) 13 ((t:ℤ)+1)) 9 = 1 := by
          simp [Function.update_apply]
        show (Function.update (Function.update σ1.loc 9 1) 13 ((t:ℤ)+1)) 9 = _
        rw [h9', if_neg (fun h => hcm (h t (by omega)))]
  · intro σ1 r1 h13 ⟨e1, em, er, e9⟩
    exact ⟨e1, em, er, e9⟩
  · intro t σ1 r1 ht h13 ⟨e1, em, er, e9⟩
    have : σ1.loc 12 = w := by rw [e1 12 (by norm_num) (by norm_num)]; exact h12
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKGnB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G2 `gnum`: the optional copy of a new prefix
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- If the flag `M[9]` is set, copy the `w` cells at `M[6]` to `M[20]` and count. -/
def h2q3ngkGnB : Stmt :=
  Stmt.ite (v 9 =' k 0) .skip (.set 16 (v 6) ;; h2q3ngkGcT ;; .set 5 (v 5 +' k 1))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3ngkGnB_run {σ : State} {r : Set ℤ} {gdT cnt w S : ℕ} (nw : Bool) (L : List ℤ)
    (μ : ℕ → ℤ) (hS : Std lim)
    (h5 : σ.loc 5 = cnt) (h6 : σ.loc 6 = S) (h9 : σ.loc 9 = if nw then 1 else 0)
    (h12 : σ.loc 12 = w) (h20 : σ.loc 20 = ((gdT+cnt*w : ℕ) : ℤ))
    (hm : h2q3ngkOut L μ gdT (cnt*w) σ.mem) (hl : ∀ q < cnt*w, ((gdT+q : ℕ) : ℤ) ∈ r)
    (hsrc : nw = true → ∀ t < w, L.getD (cnt*w+t) 0 = μ (S+t) ∧ S+t < gdT ∧ ((S+t : ℕ) : ℤ) ∈ r)
    (hroom : nw = true → gdT+cnt*w+w ≤ lim.space) (hcnt : nw = true → (cnt : ℤ)+1 ≤ lim.word) (hww : (w : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3ngkGnB σ r (60*w+90) fun σ' r' =>
      (∀ x, x ≠ 5 → x ≠ 16 → x ≠ 19 → x ≠ 20 → σ'.loc x = σ.loc x) ∧
      σ'.loc 5 = ((cnt + if nw then 1 else 0 : ℕ) : ℤ) ∧
      σ'.loc 20 = ((gdT+(cnt + if nw then 1 else 0)*w : ℕ) : ℤ) ∧
      h2q3ngkOut L μ gdT ((cnt + if nw then 1 else 0)*w) σ'.mem ∧
      (∀ q < (cnt + if nw then 1 else 0)*w, ((gdT+q : ℕ) : ℤ) ∈ r') ∧ r ⊆ r' := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hcn := hcnt
  unfold h2q3ngkGnB
  cases nw with
  | false =>
    refine IEnds.ite (by ngk_side [h9]) (by ngk_side [h9]) (fun hc => ?_) (fun hc => ?_)
      (by simp [Cond.cost, Expr.cost])
    · refine IEnds.skip ⟨fun x _ _ _ _ => rfl, by simpa using h5, by simpa using h20, by simpa using hm,
        by simpa using hl, subset_rfl⟩
    · exfalso; apply hc; simp [Cond.Holds, Expr.val, h9]
  | true =>
    refine IEnds.ite (by ngk_side [h9]) (by ngk_side [h9]) (fun hc => ?_) (fun hc => ?_)
      (by simp [Cond.cost, Expr.cost])
    · exfalso; simp [Cond.Holds, Expr.val, h9] at hc
    · obtain hs := hsrc rfl
      have hr := hroom rfl
      refine IEnds.ngkSet (by ngk_side [h6]) (by ngk_side [h6]) (by ngk_side []) ?_
      have hT := h2q3ngkGcT_run (σ := ⟨Function.update σ.loc 16 ((S : ℕ) : ℤ), σ.mem⟩) (r := r)
        (d := d) (P := P) (a := gdT) (Pr := cnt*w) (S := S) (w := w) L μ hS
        (by simpa [Function.update_apply] using h12) (by simp [Function.update_apply])
        (by simpa [Function.update_apply] using h20) hm hl hs (by omega) hww
      have hcn' := hcnt rfl
      have e6 : (v 6 : Expr).val σ = (S : ℤ) := by simp [Expr.val, h6]
      rw [e6]
      refine IEnds.seq (60*w+30) hT ?_ (by simp only [Expr.cost, Cond.cost]; omega)
      rintro σ2 r2 ⟨f1, f16, f20, fm, fl, fr⟩
      have f5 : σ2.loc 5 = cnt := by
        rw [f1 5 (by norm_num) (by norm_num) (by norm_num)]; simpa [Function.update_apply] using h5
      have e : (cnt+1)*w = cnt*w+w := by ring
      refine IEnds.ngkSetLV ((cnt+1 : ℕ) : ℤ) (by simp [Expr.val, Op.eval, f5]) (by ngk_side [f5])
        (by ngk_side [f5]) (by ngk_side []) ?_
      simp only [if_true, e]
      refine ⟨fun x h1 h2 h3 h4 => ?_, by simp, by simpa using f20, by simpa using fm, ?_, ?_⟩
      · simp [Function.update_apply, h1, h2, h3, h4, f1 x h3 h2 h4]
      · simpa using fl
      · exact fr
end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKGnA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G2 `gnum`: the new-prefix flag
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- `M[9] := 1` iff row `M[11]` is the first or its prefix differs from the previous one. -/
def h2q3ngkGnA : Stmt :=
  Stmt.ite (v 11 =' k 0) (.set 9 (k 1)) (.set 9 (k 0) ;; h2q3ngkGnD)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3ngkGnA_run {σ : State} {r : Set ℤ} {w p q i : ℕ} (f g : ℕ → ℤ) (nw : Bool)
    (hS : Std lim) (h11 : σ.loc 11 = i) (h12 : σ.loc 12 = w) (h6 : σ.loc 6 = p)
    (h14 : i ≠ 0 → σ.loc 14 = q)
    (hp : ∀ t < w, σ.mem (p+t) = f t ∧ p+t < lim.space ∧ ((p+t : ℕ) : ℤ) ∈ r)
    (hq : i ≠ 0 → ∀ t < w, σ.mem (q+t) = g t ∧ q+t < lim.space ∧ ((q+t : ℕ) : ℤ) ∈ r)
    (hww : (w : ℤ) ≤ lim.word)
    (hnw : nw = true ↔ (i = 0 ∨ ¬ ∀ t < w, f t = g t)) :
    IEnds lim P d h2q3ngkGnA σ r (50*w+60) fun σ' r' =>
      (∀ x, x ≠ 9 → x ≠ 13 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 9 = if nw then 1 else 0 := by
  have hw := hS.space_le
  have hc := hS.const_le
  unfold h2q3ngkGnA
  by_cases hi : i = 0
  · subst hi
    have hnw' : nw = true := hnw.mpr (Or.inl rfl)
    refine IEnds.ite (by ngk_side [h11]) (by ngk_side [h11]) (fun hc => ?_) (fun hc => ?_)
      (by simp [Cond.cost, Expr.cost])
    · refine IEnds.ngkSetLV (1 : ℤ) (by simp [Expr.val]) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
      refine ⟨fun x h1 h2 => ?_, rfl, rfl, by simp [hnw']⟩
      simp [Function.update_apply, h1]
    · exfalso; apply hc; simp [Cond.Holds, Expr.val, h11]
  · refine IEnds.ite (by ngk_side [h11]) (by ngk_side [h11]) (fun hc => ?_) (fun hc => ?_)
      (by simp [Cond.cost, Expr.cost])
    · exfalso; simp [Cond.Holds, Expr.val, h11] at hc; omega
    · refine IEnds.ngkSet (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
      have hD := h2q3ngkGnD_run (σ := ⟨Function.update σ.loc 9 ((k 0 : Expr).val σ), σ.mem⟩) (r := r)
        (d := d) (P := P) (w := w) (p := p) (q := q) f g hS
        (by simpa [Function.update_apply] using h12) (by simpa [Function.update_apply] using h6)
        (by simpa [Function.update_apply] using h14 hi) (by simp [Function.update_apply, Expr.val])
        hp (hq hi) hww
      refine hD.mono (by simp [Expr.cost, Cond.cost] <;> omega) ?_
      rintro σ2 r2 ⟨f1, fm, fr, f9⟩
      refine ⟨fun x h1 h2 => ?_, fm, fr, ?_⟩
      · rw [f1 x h2 h1]; simp [Function.update_apply, h1]
      · rw [f9]
        by_cases hall : ∀ t < w, f t = g t
        · have : nw = false := by
            by_contra h; have := hnw.mp (by simpa using h); tauto
          rw [if_pos hall, this]; simp
        · have : nw = true := hnw.mpr (Or.inr hall)
          rw [if_neg hall, this]; simp

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKGnC` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G2 `gnum`: the pair and the pointers
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- Write the pair `[last word, cnt-1]` at `M[7]`, advance the pointers. -/
def h2q3ngkGnC : Stmt :=
  .store (v 7) (M (v 6 +' v 12)) ;; .store (v 7 +' k 1) (v 5 -' k 1) ;;
  .set 7 (v 7 +' k 2) ;; .set 14 (v 6) ;; .set 6 (v 6 +' v 12 +' k 1)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3ngkGnC_run {σ : State} {r : Set ℤ} {c p pq w : ℕ} (hS : Std lim)
    (h5 : σ.loc 5 = c) (h6 : σ.loc 6 = p) (h7 : σ.loc 7 = pq) (h12 : σ.loc 12 = w)
    (hc1 : 1 ≤ c) (hcw : (c : ℤ) ≤ lim.word) (hpw : (p+w+1 : ℤ) ≤ lim.word)
    (hpq : pq+2 ≤ lim.space) (hpS : p+w < lim.space) (hpr : ((p+w : ℕ) : ℤ) ∈ r) :
    IEnds lim P d h2q3ngkGnC σ r 80 fun σ' r' =>
      (∀ x, x ≠ 6 → x ≠ 7 → x ≠ 14 → σ'.loc x = σ.loc x) ∧ σ'.loc 6 = ((p+w+1 : ℕ) : ℤ) ∧
      σ'.loc 7 = ((pq+2 : ℕ) : ℤ) ∧ σ'.loc 14 = p ∧
      σ'.mem = Function.update (Function.update σ.mem pq (σ.mem (p+w))) (pq+1) ((c : ℤ)-1) ∧
      r' = insert ((pq+1 : ℕ) : ℤ) (insert (pq : ℤ) r) := by
  have hw := hS.space_le
  have hc := hS.const_le
  unfold h2q3ngkGnC
  have e1 : (M (v 6 +' v 12)).val σ = σ.mem (p+w) := by
    simp only [Expr.val, Op.eval, h6, h12]
    rw [← Nat.cast_add, Int.toNat_natCast]
  refine IEnds.ngkStoreV pq (σ.mem (p+w)) (by simp [Expr.val, h7]) e1 (by ngk_side [h7])
    (by ngk_side [h6, h12]) (by omega) (by ngk_side [h7]) (by ngk_side [h6, h12, hpr]) (by simp [Expr.cost]) ?_
  refine IEnds.ngkStoreV (pq+1) ((c : ℤ)-1) (by simp [Expr.val, Op.eval, h7]) (by simp [Expr.val, Op.eval, h5])
    (by ngk_side [h7]) (by ngk_side [h5]) (by omega) (by ngk_side [h7]) (by ngk_side [h5]) (by simp [Expr.cost]) ?_
  refine IEnds.ngkSet (by ngk_side [h7]) (by ngk_side [h7]) (by simp [Expr.cost]) ?_
  refine IEnds.ngkSet (by ngk_side [h6]) (by ngk_side [h6]) (by simp [Expr.cost]) ?_
  refine IEnds.ngkSetL (by ngk_side [h6, h12]) (by ngk_side [h6, h12]) (by simp [Expr.cost]) ?_
  refine ⟨fun x h1 h2 h3 => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Function.update_apply, h1, h2, h3]
  · simp [Function.update_apply, Expr.val, Op.eval, h6, h12]
  · simp [Function.update_apply, Expr.val, Op.eval, h7]
  · simp [Function.update_apply, Expr.val, h6]
  · rfl
  · rfl

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKGnI` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G2 `gnum`: one row
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- One row. -/
def h2q3ngkGnI : Stmt := h2q3ngkGnA ;; h2q3ngkGnB ;; h2q3ngkGnC

/-- The memory of the pairs written so far. -/
def h2q3ngkMp (pr : ℕ) (PR : List ℤ) (μ : ℕ → ℤ) (i : ℕ) : ℕ → ℤ :=
  fun q => if pr ≤ q ∧ q < pr+2*i then PR.getD (q-pr) 0 else μ q

/-- The static facts of the pass. -/
structure H2q3ngkGnEnv (lim : Limits) (R : List (List ℤ)) (w a gdT pr : ℕ) (μ : ℕ → ℤ)
    (Lf PR : List ℤ) (r0 : Set ℤ) : Prop where
  hl : ∀ row ∈ R, row.length = w+1
  hag : a+R.length*(w+1) ≤ gdT
  hgp : gdT+R.length*w ≤ pr
  hsp : pr+2*R.length ≤ lim.space
  hsrc : ∀ j < R.length, ∀ t ≤ w, μ (a+j*(w+1)+t) = (R.getD j []).getD t 0
  hr0 : ∀ q < R.length*(w+1), ((a+q : ℕ) : ℤ) ∈ r0
  hLf : ∀ i < R.length, h2q3ngkNew R w i = true → ∀ t < w,
    Lf.getD ((h2q3ngkDD R w i).length*w+t) 0 = (R.getD i []).getD t 0
  hPR0 : ∀ i < R.length, PR.getD (2*i) 0 = (R.getD i []).getD w 0
  hPR1 : ∀ i < R.length, PR.getD (2*i+1) 0 = (((h2q3ngkDD R w (i+1)).length - 1 : ℕ) : ℤ)
  hww : (R.length+w+1 : ℤ) ≤ lim.word

/-- The loop invariant after `j` rows. -/
def H2q3ngkGnInv (lim : Limits) (R : List (List ℤ)) (w a gdT pr : ℕ) (μ : ℕ → ℤ)
    (Lf PR : List ℤ) (r0 : Set ℤ) (j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  σ.loc 1 = (R.length : ℤ) ∧ σ.loc 12 = w ∧
  σ.loc 5 = (((h2q3ngkDD R w j).length : ℕ) : ℤ) ∧ σ.loc 6 = ((a+j*(w+1) : ℕ) : ℤ) ∧
  σ.loc 7 = ((pr+2*j : ℕ) : ℤ) ∧ (j ≠ 0 → σ.loc 14 = ((a+(j-1)*(w+1) : ℕ) : ℤ)) ∧
  σ.loc 20 = ((gdT+(h2q3ngkDD R w j).length*w : ℕ) : ℤ) ∧
  h2q3ngkOut Lf (h2q3ngkMp pr PR μ j) gdT ((h2q3ngkDD R w j).length*w) σ.mem ∧
  (∀ q < (h2q3ngkDD R w j).length*w, ((gdT+q : ℕ) : ℤ) ∈ r) ∧
  (∀ q < 2*j, ((pr+q : ℕ) : ℤ) ∈ r) ∧ r0 ⊆ r

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3ngkGnI_run {R : List (List ℤ)} {w a gdT pr : ℕ} {μ : ℕ → ℤ} {Lf PR : List ℤ}
    {r0 : Set ℤ} (hE : H2q3ngkGnEnv lim R w a gdT pr μ Lf PR r0) (hS : Std lim)
    {j : ℕ} (hj : j < R.length) {σ : State} {r : Set ℤ}
    (h11 : σ.loc 11 = j) (hI : H2q3ngkGnInv lim R w a gdT pr μ Lf PR r0 j σ r) :
    IEnds lim P d h2q3ngkGnI σ r (120*w+300) fun σ' r' =>
      (∀ x, x ≠ 5 → x ≠ 6 → x ≠ 7 → x ≠ 9 → x ≠ 13 → x ≠ 14 → x ≠ 16 → x ≠ 19 → x ≠ 20 →
        σ'.loc x = σ.loc x) ∧ H2q3ngkGnInv lim R w a gdT pr μ Lf PR r0 (j+1) σ' r' := by
  obtain ⟨e1, e12, e5, e6, e7, e14, e20, hm, hdl, hdp, hsub⟩ := hI
  obtain ⟨hl, hag, hgp, hsp, hsrc, hr0, hLf, hPR0, hPR1, hww⟩ := hE
  have hw := hS.space_le
  have hc := hS.const_le
  set m := R.length with hmdef
  set cnt := (h2q3ngkDD R w j).length with hcnt
  have hcle : cnt ≤ j := h2q3ngkDD_length R w j
  have hmu : ∀ j' < m, ∀ t ≤ w, h2q3ngkMp pr PR μ j (a+j'*(w+1)+t) = (R.getD j' []).getD t 0 := by
    intro j' hj' t ht
    have : a+j'*(w+1)+t < a+m*(w+1) := by nlinarith
    unfold h2q3ngkMp
    rw [if_neg (by omega)]; exact hsrc j' hj' t ht
  have hread : ∀ j' < m, ∀ t ≤ w, σ.mem (a+j'*(w+1)+t) = (R.getD j' []).getD t 0 ∧
      a+j'*(w+1)+t < gdT ∧ ((a+j'*(w+1)+t : ℕ) : ℤ) ∈ r := by
    intro j' hj' t ht
    have hlt : a+j'*(w+1)+t < a+m*(w+1) := by nlinarith
    refine ⟨?_, by omega, hsub ?_⟩
    · rw [hm, if_neg (by omega)]; exact hmu j' hj' t ht
    · have := hr0 (j'*(w+1)+t) (by nlinarith)
      rwa [← Nat.add_assoc] at this
  have hnwD : h2q3ngkNew R w j = true ↔ (j = 0 ∨ ¬ ∀ t < w, (R.getD j []).getD t 0 = (R.getD (j-1) []).getD t 0) := by
    by_cases h0 : j = 0
    · subst h0; simp [h2q3ngkNew]
    · rw [h2q3ngkNew_iff hl hj h0]; simp [h0]
  have hA := h2q3ngkGnA_run (σ := σ) (r := r) (d := d) (P := P) (w := w) (p := a+j*(w+1))
    (q := a+(j-1)*(w+1)) (i := j) (fun t => (R.getD j []).getD t 0)
    (fun t => (R.getD (j-1) []).getD t 0) (h2q3ngkNew R w j) hS h11 e12 e6 e14
    (fun t ht => by have h := hread j hj t ht.le; exact ⟨h.1, by omega, h.2.2⟩)
    (fun h0 t ht => by have h := hread (j-1) (by omega) t ht.le; exact ⟨h.1, by omega, h.2.2⟩) (by omega) hnwD
  refine IEnds.seq (50*w+60) hA ?_ (by omega)
  rintro σA rA ⟨a1, aM, aR, a9⟩
  subst aR
  have hdd : (h2q3ngkDD R w (j+1)).length = cnt + if h2q3ngkNew R w j then 1 else 0 := by
    rw [h2q3ngkDD_succ, List.length_append]; split_ifs <;> simp [hcnt]
  have hB := h2q3ngkGnB_run (σ := σA) (r := rA) (d := d) (P := P) (gdT := gdT) (cnt := cnt) (w := w)
    (S := a+j*(w+1)) (h2q3ngkNew R w j) Lf (h2q3ngkMp pr PR μ j) hS
    (by rw [a1 5 (by norm_num) (by norm_num)]; exact e5)
    (by rw [a1 6 (by norm_num) (by norm_num)]; exact e6) a9
    (by rw [a1 12 (by norm_num) (by norm_num)]; exact e12)
    (by rw [a1 20 (by norm_num) (by norm_num)]; exact e20)
    (by rw [aM]; exact hm) hdl
    (fun hn t ht => by
      have h := hread j hj t ht.le
      exact ⟨by rw [hLf j hj hn t ht]; exact (hmu j hj t ht.le).symm, h.2.1, h.2.2⟩)
    (fun hn => by have := h2q3ngkDD_length R w j; nlinarith)
    (fun hn => by omega) (by omega)
  refine IEnds.seq (60*w+90) hB ?_ (by omega)
  rintro σB rB ⟨b1, b5, b20, bm, bd, bsub⟩
  have hdle := h2q3ngkDD_length R w (j+1)
  have hc1 : 1 ≤ (h2q3ngkDD R w (j+1)).length := by
    obtain ⟨l, hl'⟩ := h2q3ngkDD_last R w j
    rw [hl']; simp
  have hrB : ∀ x, x ≠ 5 → x ≠ 9 → x ≠ 13 → x ≠ 16 → x ≠ 19 → x ≠ 20 →
      σB.loc x = σ.loc x := fun x h5 h9 h13 h16 h19 h20 => by
    rw [b1 x h5 h16 h19 h20, a1 x h9 h13]
  have b6 : σB.loc 6 = ((a+j*(w+1) : ℕ) : ℤ) := by rw [b1 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num), a1 6 (by norm_num) (by norm_num)]; exact e6
  have b7 : σB.loc 7 = ((pr+2*j : ℕ) : ℤ) := by rw [b1 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num), a1 7 (by norm_num) (by norm_num)]; exact e7
  have b12 : σB.loc 12 = w := by rw [b1 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num), a1 12 (by norm_num) (by norm_num)]; exact e12
  have hpr : ((a+j*(w+1)+w : ℕ) : ℤ) ∈ rB := bsub (by have := hread j hj w le_rfl; exact this.2.2)
  have hC := h2q3ngkGnC_run (σ := σB) (r := rB) (d := d) (P := P) (c := (h2q3ngkDD R w (j+1)).length)
    (p := a+j*(w+1)) (pq := pr+2*j) (w := w) hS (by rw [b5, hdd]) b6 b7 b12 hc1 (by omega)
    (by push_cast; nlinarith) (by omega) (by have := hread j hj w le_rfl; omega)
    (by rw [Nat.add_assoc] at hpr ⊢; exact hpr)
  refine hC.mono (by omega) ?_
  rintro σC rC ⟨c1, c6, c7, c14, cm, cr⟩
  have c5 : σC.loc 5 = (((h2q3ngkDD R w (j+1)).length : ℕ) : ℤ) := by
    rw [c1 5 (by norm_num) (by norm_num) (by norm_num), b5, hdd]
  rw [← hdd] at bm bd b20
  have hlw : (h2q3ngkDD R w (j+1)).length*w ≤ m*w := Nat.mul_le_mul_right _ (by omega)
  have hpw0 : σB.mem (a+j*(w+1)+w) = (R.getD j []).getD w 0 := by
    rw [bm, if_neg (by have := hread j hj w le_rfl; omega)]; exact hmu j hj w le_rfl
  have hP0 := hPR0 j hj
  have hP1 := hPR1 j hj
  refine ⟨fun x h5 h6 h7 h9 h13 h14 h16 h19 h20 => ?_, ?_⟩
  · rw [c1 x h6 h7 h14, hrB x h5 h9 h13 h16 h19 h20]
  have hrC : ∀ x, x ≠ 5 → x ≠ 6 → x ≠ 7 → x ≠ 9 → x ≠ 13 → x ≠ 14 → x ≠ 16 → x ≠ 19 → x ≠ 20 →
      σC.loc x = σ.loc x := fun x h5 h6 h7 h9 h13 h14 h16 h19 h20 => by
    rw [c1 x h6 h7 h14, hrB x h5 h9 h13 h16 h19 h20]
  refine ⟨?_, ?_, c5, by rw [c6]; exact_mod_cast (by ring : a+j*(w+1)+w+1 = a+(j+1)*(w+1)),
    by rw [c7]; exact_mod_cast (by ring : pr+2*j+2 = pr+2*(j+1)),
    fun _ => by rw [c14]; simp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrC 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]; exact e1
  · rw [hrC 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]; exact e12
  · rw [c1 20 (by norm_num) (by norm_num) (by norm_num), b20]
  · intro q
    rw [cm]
    have hpm : ∀ q', h2q3ngkMp pr PR μ (j+1) q' = if q' = pr+2*j+1 then PR.getD (2*j+1) 0 else
        if q' = pr+2*j then PR.getD (2*j) 0 else h2q3ngkMp pr PR μ j q' := by
      intro q'; unfold h2q3ngkMp
      by_cases h1 : q' = pr+2*j+1
      · subst h1; rw [if_pos rfl, if_pos (by omega)]; congr 2; omega
      · by_cases h2 : q' = pr+2*j
        · subst h2; rw [if_neg h1, if_pos rfl, if_pos (by omega)]; congr 2; omega
        · rw [if_neg h1, if_neg h2]
          by_cases h3 : pr ≤ q' ∧ q' < pr+2*j
          · rw [if_pos h3, if_pos (by omega)]
          · rw [if_neg h3, if_neg (by omega)]
    simp only [Function.update_apply]
    by_cases h1 : q = pr+2*j+1
    · subst h1
      rw [if_pos rfl, hpm, if_pos rfl, if_neg (by omega)]
      rw [hP1]; push_cast; rw [Nat.cast_sub hc1]; simp
    · by_cases h2 : q = pr+2*j
      · subst h2
        rw [if_neg h1, if_pos rfl, hpm, if_neg h1, if_pos rfl, if_neg (by omega), hpw0, hP0]
      · rw [if_neg (by omega), if_neg (by omega), hpm, if_neg h1, if_neg h2, bm]
  · intro q hq; exact cr.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (bd q hq))
  · intro q hq
    rw [cr]
    by_cases h1 : q = 2*j+1
    · subst h1; left; push_cast; ring_nf
    · by_cases h2 : q = 2*j
      · subst h2; right; left; push_cast; ring_nf
      · right; right; exact bsub (hdp q (by omega))
  · exact hsub.trans (bsub.trans (by rw [cr]; intro x hx; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx)))

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKGnE` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G2 `gnum`: the static facts of a pass
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3ngk_flat_length {c : ℕ} (Bs : List (List ℤ)) (h : ∀ b ∈ Bs, b.length = c) :
    Bs.flatten.length = Bs.length*c := by
  rw [List.length_flatten, List.map_congr_left h]
  simp [Function.comp_def, List.sum_replicate]

theorem h2q3ngkGnEnv_mk {lim : Limits} {rows : List (List ℤ)} {w m a gdT pr : ℕ} {μ : ℕ → ℤ}
    {r : Set ℤ} (hlen : rows.length = m) (hrows : ∀ row ∈ rows, row.length = w+1)
    (hseg : Seg μ a (h2Q3NSorted rows).flatten) (hdense : oracleLightDenseSpan r a (m*(w+1)))
    (hag : a+m*(w+1) ≤ gdT) (hgp : gdT+m*w ≤ pr) (hpr : pr+2*m ≤ lim.space)
    (hww : (((m+w+1 : ℕ)) : ℤ) ≤ lim.word) :
    H2q3ngkGnEnv lim (h2Q3NSorted rows) w a gdT pr μ
      (h2q3ngkDD (h2Q3NSorted rows) w m).flatten
      ((h2Q3NSorted rows).map (h2Q3NPair w rows)).flatten r := by
  have hperm : (h2Q3NSorted rows).Perm rows := List.perm_insertionSort _ _
  have hRlen : (h2Q3NSorted rows).length = m := hperm.length_eq.trans hlen
  have hl : ∀ row ∈ h2Q3NSorted rows, row.length = w+1 := fun row h => hrows row (hperm.mem_iff.mp h)
  have hdist := h2q3ngk_dist_eq w rows
  rw [hlen] at hdist
  have hsorted : (h2Q3NSorted rows).Pairwise (fun a b => a ≤ b) := List.pairwise_insertionSort _ _
  refine ⟨hl, by rw [hRlen]; exact hag, by rw [hRlen]; exact hgp, by rw [hRlen]; exact hpr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj t ht
    rw [hRlen] at hj
    have h1 := h2q3ngk_flat_unif (c := w+1) (h2Q3NSorted rows) hl j (by omega) t (by omega)
    have hfl := h2q3ngk_flat_length (c := w+1) (h2Q3NSorted rows) hl
    have hq : j*(w+1)+t < (h2Q3NSorted rows).flatten.length := by
      rw [hfl, hRlen]; nlinarith
    have h2 := hseg (j*(w+1)+t) hq
    rw [← Nat.add_assoc] at h2
    have hg : (h2Q3NSorted rows).getD j [] = (h2Q3NSorted rows)[j] := List.getD_eq_getElem _ _ (by omega)
    rw [h2, ← List.getD_eq_getElem _ 0 hq, h1, hg, List.getD_eq_getElem _ _ (by rw [hl _ (List.getElem_mem _)]; omega)]
  · intro q hq
    rw [hRlen] at hq
    have := hdense (q : ℤ) (by positivity) (by exact_mod_cast hq)
    push_cast at this ⊢; exact this
  · intro i hi hn t ht
    rw [hRlen] at hi
    have := h2q3ngkDD_flat_new hl (by omega) hn ht
    rwa [hRlen] at this
  · intro i hi
    rw [hRlen] at hi
    have hpl : ∀ b ∈ (h2Q3NSorted rows).map (h2Q3NPair w rows), b.length = 2 := by
      intro b hb; simp only [List.mem_map] at hb; obtain ⟨x, -, rfl⟩ := hb; simp [h2Q3NPair]
    have := h2q3ngk_flat_unif (c := 2) _ hpl i (by simp; omega) 0 (by norm_num)
    rw [Nat.mul_comm, Nat.add_zero] at this
    rw [Nat.mul_comm] at this ⊢
    rw [this]
    simp [h2Q3NPair]
    rw [List.getElem?_eq_getElem (show i < (h2Q3NSorted rows).length by omega)]; rfl
  · intro i hi
    rw [hRlen] at hi
    have hpl : ∀ b ∈ (h2Q3NSorted rows).map (h2Q3NPair w rows), b.length = 2 := by
      intro b hb; simp only [List.mem_map] at hb; obtain ⟨x, -, rfl⟩ := hb; simp [h2Q3NPair]
    have := h2q3ngk_flat_unif (c := 2) _ hpl i (by simp; omega) 1 (by norm_num)
    rw [show i*2+1 = 2*i+1 by ring] at this
    rw [this]
    have hidx := h2q3ngkDD_idx (w := w) hsorted (j := i) (by omega)
    rw [hRlen] at hidx
    simp only [List.getElem_map, h2Q3NPair, List.getD_cons_succ, List.getD_cons_zero]
    rw [hdist]
    have hg : (h2Q3NSorted rows)[i]'(by omega) = (h2Q3NSorted rows).getD i [] := (List.getD_eq_getElem _ _ _).symm
    rw [hg]
    simp only [h2q3ngkPref] at hidx
    rw [hidx]
  · rw [hRlen]; exact_mod_cast hww

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKGnum` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G2 `gnum`: the part
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The procedure `gnum(a, m, w, gdT, pr)`. -/
def h2q3ngkGnBody : Stmt :=
  .set 5 (k 0) ;; .set 6 (v 0) ;; .set 7 (v 4) ;; .set 12 (v 2) ;; .set 20 (v 3) ;;
  Stmt.for 11 (v 1) h2q3ngkGnI ;; .set 0 (v 5)

theorem h2q3ngkGnInv_upd {lim : Limits} {R : List (List ℤ)} {w a gdT pr : ℕ} {μ : ℕ → ℤ}
    {Lf PR : List ℤ} {r0 : Set ℤ} {j : ℕ} {σ : State} {r : Set ℤ} (z : ℤ) :
    H2q3ngkGnInv lim R w a gdT pr μ Lf PR r0 j { σ with loc := Function.update σ.loc 11 z } r ↔
      H2q3ngkGnInv lim R w a gdT pr μ Lf PR r0 j σ r := by
  unfold H2q3ngkGnInv
  simp [Function.update_apply]

set_option maxRecDepth 20000 in
theorem h2q3ngkGnum_spec (A : H2Q3NGAddr) (P : Program)
    (hP : P[A.gnum]? = some h2q3ngkGnBody) : H2Q3NGnumSpec 500 A P := by
  intro lim d m w a gdT pr rows μ r hS hd hlen hrows hseg hdense hag hgp hpr hww
  have hE := h2q3ngkGnEnv_mk (lim := lim) hlen hrows hseg hdense hag hgp hpr hww
  have hw := hS.space_le
  have hc := hS.const_le
  have hperm : (h2Q3NSorted rows).Perm rows := List.perm_insertionSort _ _
  have hRlen : (h2Q3NSorted rows).length = m := hperm.length_eq.trans hlen
  have hdist := h2q3ngk_dist_eq w rows
  rw [hlen] at hdist
  set R := h2Q3NSorted rows with hRd
  set Lf := (h2q3ngkDD R w m).flatten with hLf
  set PR := (R.map (h2Q3NPair w rows)).flatten with hPR
  have hbig : m*(120*w+310)+10+100 ≤ 500*((m+1)*(w+1)) := by nlinarith [Nat.zero_le (m*w)]
  refine IMeets.of_body hP ?_
  unfold h2q3ngkGnBody
  refine IEnds.ngkSetV (0 : ℤ) (by simp [Expr.val]) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetV (a : ℤ) (by simp [Expr.val, frame, Function.update_apply])
    (by ngk_side [frame]) (by ngk_side [frame]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (pr : ℤ) (by simp [Expr.val, frame, Function.update_apply])
    (by ngk_side [frame]) (by ngk_side [frame]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (w : ℤ) (by simp [Expr.val, frame, Function.update_apply])
    (by ngk_side [frame]) (by ngk_side [frame]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (gdT : ℤ) (by simp [Expr.val, frame, Function.update_apply])
    (by ngk_side [frame]) (by ngk_side [frame]) (by ngk_side []) ?_
  refine IEnds.seq (m*(120*w+310)+10) (Q₁ := fun σ1 r1 => H2q3ngkGnInv lim R w a gdT pr μ Lf PR r m σ1 r1) (IEnds.forVar (i := 11) (hi := v 1)
    (fun j σ1 r1 => H2q3ngkGnInv lim R w a gdT pr μ Lf PR r j σ1 r1) m
    (fun _ => 120*w+300) ?_ ?_ ?_ ?_ (by omega) ?_) ?_ (by simp only [Expr.cost]; omega)
  · simp [H2q3ngkGnInv, h2q3ngkDD_zero, h2q3ngkOut, h2q3ngkMp, Function.update_apply, frame, hRlen]
    intro q; split_ifs <;> first | rfl | omega
  · intro j σ1 r1 hj h11 hI
    have hI' := hI
    have hrun := h2q3ngkGnI_run (P := P) (d := d) hE hS (by omega : j < R.length) h11 hI
    refine hrun.mono le_rfl ?_
    rintro σ' r' ⟨hx, hI2⟩
    exact ⟨by rw [hx 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]; exact h11, (h2q3ngkGnInv_upd _).mpr hI2⟩
  · intro σ1 r1 h11 hI; exact hI
  · intro j σ1 r1 hj h11 hI
    have h1 := hI.1
    exact ⟨trivial, by show σ1.loc 1 = (m : ℤ); rw [h1, hRlen], trivial⟩
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
    nlinarith
  · rintro σ2 r2 ⟨i1, i12, i5, i6, i7, i14, i20, im, idl, idp, isub⟩
    have hdle := h2q3ngkDD_length R w m
    have hflen := h2q3ngkDD_flat_len R w m hE.hl (by omega)
    have hcl : ((h2q3ngkDD R w m).length : ℤ) ≤ lim.word := by omega
    refine IEnds.ngkSetLV (((h2q3ngkDD R w m).length : ℕ) : ℤ) (by simp [Expr.val, i5])
      (by ngk_side [i5]) (by ngk_side [i5]) (by ngk_side []) ?_
    have hdl : (h2Q3NDist w rows).length = (h2q3ngkDD R w m).length := by rw [hdist]
    have hcw : (h2q3ngkDD R w m).length*w ≤ m*w := Nat.mul_le_mul_right _ hdle
    refine ⟨by simp [hdl], ?_, isub, ?_, ?_, ?_, ?_⟩
    · intro y hy
      simp only [Function.update_apply]
      show σ2.mem y = μ y
      rw [im y, if_neg (by omega)]
      unfold h2q3ngkMp; rw [if_neg (by omega)]
    · rw [hdl]
      have := h2q3ngk_span_of (r := r2) (a := gdT) (l := (h2q3ngkDD R w m).length*w) idl
      push_cast at this; exact this
    · rw [hdist]
      intro i hi
      have hi' : i < (h2q3ngkDD R w m).length*w := by rw [← hflen]; exact hi
      rw [im (gdT+i), if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left,
        List.getD_eq_getElem _ _ hi]
    · have := h2q3ngk_span2_of (r := r2) (a := pr) (m := m) (fun q hq => by
        have := idp q (by omega); exact this)
      push_cast at this ⊢; exact this
    · intro i hi
      have hfl : PR.length = 2*m := by
        rw [hPR, h2q3ngk_flat_length (c := 2) _ (fun b hb => by
          simp only [List.mem_map] at hb; obtain ⟨x, -, rfl⟩ := hb; simp [h2Q3NPair])]
        simp [hRlen]; ring
      have hi' : i < 2*m := by rw [← hfl]; exact hi
      rw [im (pr+i), if_neg (by omega)]
      unfold h2q3ngkMp
      rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left,
        List.getD_eq_getElem _ _ hi]

def h2q3ngkGnumPart : H2Q3NGPart 1 (fun A _ => A.gnum) (fun _ _ => True) (H2Q3NGnumSpec 500) where
  lib _ := [h2q3ngkGnBody]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _
    have hA : A.gnum = base := by simpa using hown 0
    have hP : P[A.gnum]? = some h2q3ngkGnBody := by
      rw [hA]; simpa using hinst 0 (by simp)
    exact h2q3ngkGnum_spec A P hP

/-- (G2, M) -/
theorem h2q3ngrp_g2_gnum_done : type_of% @h2q3ngrp_g2_gnum :=
  ⟨500, ⟨h2q3ngkGnumPart⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3ngrp_g2_gnum_done

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKSemA` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G4 `driver`: the items and their prefixes (pure layer)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The items of the lists `ie`. -/
def h2q3ngkItems {n : ℕ} (ie : Fin n → List (List ℤ)) : List (List ℤ) :=
  (List.finRange n).flatMap fun z => (ie z).map fun e => e ++ [(z.val : ℤ)]

theorem h2q3ngkItems_mem {n : ℕ} (ie : Fin n → List (List ℤ)) (row : List ℤ) :
    row ∈ h2q3ngkItems ie ↔ ∃ z, ∃ e ∈ ie z, row = e ++ [(z.val : ℤ)] := by
  simp only [h2q3ngkItems, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ⟨z, e, he, rfl⟩; exact ⟨z, e, he, rfl⟩
  · rintro ⟨z, e, he, rfl⟩; exact ⟨z, e, he, rfl⟩

theorem h2q3ngkItems_len {n w : ℕ} (ie : Fin n → List (List ℤ)) (hl : ∀ z, ∀ e ∈ ie z, e.length = w)
    (row : List ℤ) (h : row ∈ h2q3ngkItems ie) : row.length = w+1 := by
  obtain ⟨z, e, he, rfl⟩ := (h2q3ngkItems_mem ie row).mp h
  simp [hl z e he]

theorem h2q3ngkItems_length {n : ℕ} (ie : Fin n → List (List ℤ)) :
    (h2q3ngkItems ie).length = ∑ z, (ie z).length := by
  simp only [h2q3ngkItems, List.length_flatMap, List.length_map]
  rw [← Fin.sum_univ_def]

/-- The prefix of an item is the route. -/
theorem h2q3ngk_take_item {w : ℕ} {e : List ℤ} (he : e.length = w) (z : ℤ) :
    (e ++ [z]).take w = e := by
  rw [List.take_append_of_le_length (by omega)]; simp [he]

theorem h2q3ngk_pair_item {n w : ℕ} (ie : Fin n → List (List ℤ))
    (hl : ∀ z, ∀ e ∈ ie z, e.length = w) (z : Fin n) (e : List ℤ) (he : e ∈ ie z) :
    h2Q3NPair w (h2q3ngkItems ie) (e ++ [(z.val : ℤ)]) =
      [(z.val : ℤ), ((h2Q3NDist w (h2q3ngkItems ie)).idxOf e : ℤ)] := by
  have hel := hl z e he
  unfold h2Q3NPair
  rw [h2q3ngk_take_item hel, List.getD_append_right _ _ _ _ (by omega)]
  simp [hel]

/-- The record numbers of request `z` among the unsorted pairs, as a list over the routes. -/
theorem h2q3ngk_Rl_perm {n w : ℕ} (ie : Fin n → List (List ℤ))
    (hl : ∀ z, ∀ e ∈ ie z, e.length = w) (z : Fin n) :
    (h2Q3NRl (h2Q3NSorted ((h2Q3NSorted (h2q3ngkItems ie)).map
      (h2Q3NPair w (h2q3ngkItems ie)))) z.val).Perm
      ((ie z).map fun e => ((h2Q3NDist w (h2q3ngkItems ie)).idxOf e : ℤ)) := by
  have p1 : (h2Q3NSorted (h2q3ngkItems ie)).Perm (h2q3ngkItems ie) := List.perm_insertionSort _ _
  have p2 := (p1.map (h2Q3NPair w (h2q3ngkItems ie)))
  have p3 : (h2Q3NSorted ((h2Q3NSorted (h2q3ngkItems ie)).map
      (h2Q3NPair w (h2q3ngkItems ie)))).Perm ((h2q3ngkItems ie).map (h2Q3NPair w (h2q3ngkItems ie))) :=
    (List.perm_insertionSort _ _).trans p2
  unfold h2Q3NRl
  refine ((p3.filter _).map _).trans ?_
  have key : ∀ (l : List (Fin n)) (A : List ℤ), l.Nodup → z ∈ l →
      (l.flatMap fun z' => if z' = z then A else []) = A := by
    intro l A
    induction l with
    | nil => intro _ h; simp at h
    | cons a t ih =>
      intro hnd hz
      rw [List.nodup_cons] at hnd
      simp only [List.flatMap_cons]
      by_cases ha : a = z
      · subst ha
        rw [if_pos rfl]
        have : (t.flatMap fun z' => if z' = a then A else []) = [] := by
          rw [List.flatMap_eq_nil_iff]
          intro y hy
          rw [if_neg (fun h => hnd.1 (by rw [h] at hy; exact hy))]
        rw [this]; simp
      · rw [if_neg ha, List.nil_append]
        exact ih hnd.2 (by simpa [Ne.symm ha] using hz)
  have e : (((h2q3ngkItems ie).map (h2Q3NPair w (h2q3ngkItems ie))).filter
        (fun pr => decide (pr.getD 0 0 = (z.val : ℤ)))).map (fun pr => pr.getD 1 0) =
      (List.finRange n).flatMap fun z' => if z' = z then
        (ie z).map (fun e => ((h2Q3NDist w (h2q3ngkItems ie)).idxOf e : ℤ)) else [] := by
    set pf := h2Q3NPair w (h2q3ngkItems ie) with hpf
    set D := h2Q3NDist w (h2q3ngkItems ie) with hD
    unfold h2q3ngkItems
    rw [List.map_flatMap, List.filter_flatMap, List.map_flatMap]
    apply List.flatMap_congr
    intro z' _
    have hb : ((ie z').map fun e => e ++ [(z'.val : ℤ)]).map (h2Q3NPair w (h2q3ngkItems ie)) =
        (ie z').map fun e => [(z'.val : ℤ), ((h2Q3NDist w (h2q3ngkItems ie)).idxOf e : ℤ)] := by
      rw [List.map_map]
      apply List.map_congr_left
      intro e he
      exact h2q3ngk_pair_item ie hl z' e he
    rw [hb]
    by_cases h : z' = z
    · subst h
      rw [if_pos rfl, List.filter_map, List.map_map]
      simp [Function.comp_def, hD]
    · rw [if_neg h]
      have hne : ((z'.val : ℕ) : ℤ) ≠ ((z.val : ℕ) : ℤ) := fun hh => h (Fin.ext (by exact_mod_cast hh))
      simp [hne]
  rw [e, key _ _ (List.nodup_finRange n) (List.mem_finRange z)]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKSemB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G4 `driver`: the distinct routes
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {n w : ℕ} (ie : Fin n → List (List ℤ))

theorem h2q3ngk_dist_mem (hl : ∀ z, ∀ e ∈ ie z, e.length = w) (x : List ℤ) :
    x ∈ h2Q3NDist w (h2q3ngkItems ie) ↔ ∃ z, x ∈ ie z := by
  unfold h2Q3NDist h2Q3NSorted
  rw [(List.perm_insertionSort _ _).mem_iff, List.mem_dedup, List.mem_map]
  constructor
  · rintro ⟨row, hrow, rfl⟩
    obtain ⟨z, e, he, rfl⟩ := (h2q3ngkItems_mem ie row).mp hrow
    exact ⟨z, by rw [h2q3ngk_take_item (hl z e he)]; exact he⟩
  · rintro ⟨z, hx⟩
    exact ⟨x ++ [(z.val : ℤ)], (h2q3ngkItems_mem ie _).mpr ⟨z, x, hx, rfl⟩,
      h2q3ngk_take_item (hl z x hx) _⟩

theorem h2q3ngk_dist_sorted (hl : ∀ z, ∀ e ∈ ie z, e.length = w) :
    (h2Q3NDist w (h2q3ngkItems ie)).Pairwise (fun a b => a < b) := by
  have hperm : (h2Q3NSorted (h2q3ngkItems ie)).Perm (h2q3ngkItems ie) := List.perm_insertionSort _ _
  have hlen : ∀ row ∈ h2Q3NSorted (h2q3ngkItems ie), row.length = w+1 := fun row h =>
    h2q3ngkItems_len ie hl row (hperm.mem_iff.mp h)
  rw [h2q3ngk_dist_eq]
  exact h2q3ngkDD_sorted (List.pairwise_insertionSort _ _) _ hperm.length_eq.symm.le

theorem h2q3ngk_dist_len (hl : ∀ z, ∀ e ∈ ie z, e.length = w) (e : List ℤ) (he : e ∈ h2Q3NDist w (h2q3ngkItems ie)) : e.length = w := by
  obtain ⟨z, hz⟩ := (h2q3ngk_dist_mem ie hl e).mp he
  exact hl z e hz

theorem h2q3ngk_idx_lt (hl : ∀ z, ∀ e ∈ ie z, e.length = w) (z : Fin n) (e : List ℤ) (he : e ∈ ie z) :
    (h2Q3NDist w (h2q3ngkItems ie)).idxOf e < (h2Q3NDist w (h2q3ngkItems ie)).length :=
  List.idxOf_lt_length_of_mem ((h2q3ngk_dist_mem ie hl e).mpr ⟨z, he⟩)

theorem h2q3ngk_idx_inj (hl : ∀ z, ∀ e ∈ ie z, e.length = w) (z : Fin n) (e e' : List ℤ) (he : e ∈ ie z) (he' : e' ∈ ie z)
    (h : (h2Q3NDist w (h2q3ngkItems ie)).idxOf e = (h2Q3NDist w (h2q3ngkItems ie)).idxOf e') :
    e = e' := by
  exact (List.idxOf_inj ((h2q3ngk_dist_mem ie hl e).mpr ⟨z, he⟩)).mp h

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKSemC` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G4 `driver`: the record numbers of a request
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- A sorted list's `f = z` block is a contiguous slice. -/
theorem h2q3ngk_slice {α : Type} (f g : α → ℤ) (z : ℤ) :
    ∀ S : List α, S.Pairwise (fun a b => f a ≤ f b) →
      (S.filter fun a => decide (f a = z)).map g =
        (((S.map g).drop (S.filter fun a => decide (f a < z)).length).take
          (S.filter fun a => decide (f a = z)).length)
  | [], _ => by simp
  | x :: t, h => by
    rw [List.pairwise_cons] at h
    obtain ⟨h1, h2⟩ := h
    have ih := h2q3ngk_slice f g z t h2
    by_cases hlt : f x < z
    · have hne : ¬ f x = z := ne_of_lt hlt
      simp only [List.filter_cons, hlt, hne, decide_true, decide_false, if_true, if_false,
        List.map_cons, List.length_cons, List.drop_succ_cons]
      exact ih
    · by_cases heq : f x = z
      · have hno : t.filter (fun a => decide (f a < z)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy; have := h1 y hy; simp; omega
        have hzz : ¬ z < z := lt_irrefl z
        simp only [List.filter_cons, hlt, heq, hzz, decide_true, decide_false, if_true, if_false, Bool.false_eq_true,
          List.map_cons, hno, List.length_nil, List.drop_zero, List.length_cons]
        rw [List.take_succ_cons]
        have ih' := ih
        rw [hno] at ih'
        simp only [List.length_nil, List.drop_zero] at ih'
        rw [ih']
      · have hgt : z < f x := by omega
        have hno : t.filter (fun a => decide (f a = z)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy; have := h1 y hy; simp; omega
        have hno2 : t.filter (fun a => decide (f a < z)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy; have := h1 y hy; simp; omega
        simp [List.filter_cons, hlt, heq, hno]

theorem h2q3ngk_seg_slice {μ : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg μ a l) (c cnt : ℕ) :
    Seg μ (a+c) ((l.drop c).take cnt) := by
  intro i hi
  simp only [List.length_take, List.length_drop] at hi
  have := h (c+i) (by omega)
  rw [show a+c+i = a+(c+i) by ring, this]
  simp [List.getElem_take, List.getElem_drop]

theorem h2q3ngk_pair_le {a b a' b' : ℤ} (h : ([a, b] : List ℤ) ≤ [a', b']) (ha : a = a') : b ≤ b' := by
  subst ha
  by_contra hc
  have hlt : b' < b := not_le.mp hc
  have : ([a, b'] : List ℤ) < [a, b] := by
    rw [List.cons_lt_cons_iff]; right; refine ⟨rfl, ?_⟩
    rw [List.cons_lt_cons_iff]; left; exact hlt
  exact absurd h (not_le.mpr this)

section

variable {n w : ℕ} (ie : Fin n → List (List ℤ))

/-- The pairs of the sorted items, sorted. -/
def h2q3ngkSp : List (List ℤ) :=
  h2Q3NSorted ((h2Q3NSorted (h2q3ngkItems ie)).map (h2Q3NPair w (h2q3ngkItems ie)))

theorem h2q3ngkSp_len2 (p : List ℤ) (hp : p ∈ h2q3ngkSp (w := w) ie) : p.length = 2 := by
  unfold h2q3ngkSp h2Q3NSorted at hp
  rw [(List.perm_insertionSort _ _).mem_iff] at hp
  simp only [List.mem_map] at hp
  obtain ⟨row, -, rfl⟩ := hp
  simp [h2Q3NPair]

theorem h2q3ngk_Rl_facts (hl : ∀ z, ∀ e ∈ ie z, e.length = w) (hnd : ∀ z, (ie z).Nodup)
    (z : Fin n) :
    (h2Q3NRl (h2q3ngkSp (w := w) ie) z.val).Nodup ∧
    (h2Q3NRl (h2q3ngkSp (w := w) ie) z.val).Pairwise (fun a b => a < b) ∧
    (∀ v ∈ h2Q3NRl (h2q3ngkSp (w := w) ie) z.val, ∃ e ∈ ie z,
      v = ((h2Q3NDist w (h2q3ngkItems ie)).idxOf e : ℤ)) ∧
    (∀ e ∈ ie z, ((h2Q3NDist w (h2q3ngkItems ie)).idxOf e : ℤ) ∈
      h2Q3NRl (h2q3ngkSp (w := w) ie) z.val) ∧
    (h2Q3NRl (h2q3ngkSp (w := w) ie) z.val).length = (ie z).length := by
  have hp := h2q3ngk_Rl_perm ie hl z
  have hnd' : ((ie z).map fun e => ((h2Q3NDist w (h2q3ngkItems ie)).idxOf e : ℤ)).Nodup := by
    refine List.Nodup.map_on ?_ (hnd z)
    intro e he e' he' h
    exact h2q3ngk_idx_inj ie hl z e e' he he' (by exact_mod_cast h)
  have hN : (h2Q3NRl (h2q3ngkSp (w := w) ie) z.val).Nodup := hp.nodup_iff.mpr hnd'
  have hsort : (h2q3ngkSp (w := w) ie).Pairwise (fun a b => a ≤ b) := List.pairwise_insertionSort _ _
  have hle : (h2Q3NRl (h2q3ngkSp (w := w) ie) z.val).Pairwise (fun a b => a ≤ b) := by
    unfold h2Q3NRl
    rw [List.pairwise_map]
    have := hsort.sublist (List.filter_sublist (p := fun pr : List ℤ => decide (pr.getD 0 0 = (z.val : ℤ))))
    refine this.imp_of_mem ?_
    intro a b ha hb hab
    have ha' := List.mem_filter.mp ha
    have hb' := List.mem_filter.mp hb
    have l1 := h2q3ngkSp_len2 ie a ha'.1
    have l2 := h2q3ngkSp_len2 ie b hb'.1
    obtain ⟨a0, a1, rfl⟩ : ∃ a0 a1, a = [a0, a1] := by
      match a, l1 with | [a0, a1], _ => exact ⟨a0, a1, rfl⟩
    obtain ⟨b0, b1, rfl⟩ : ∃ b0 b1, b = [b0, b1] := by
      match b, l2 with | [b0, b1], _ => exact ⟨b0, b1, rfl⟩
    have e1 := of_decide_eq_true ha'.2
    have e2 := of_decide_eq_true hb'.2
    simp only [List.getD_cons_zero] at e1 e2
    simpa using h2q3ngk_pair_le hab (e1.trans e2.symm)
  refine ⟨hN, ?_, ?_, ?_, hp.length_eq.trans (by simp)⟩
  · exact (List.Pairwise.and hle hN).imp fun h => lt_of_le_of_ne h.1 h.2
  · intro v hv
    have := hp.mem_iff.mp hv
    simp only [List.mem_map] at this
    obtain ⟨e, he, rfl⟩ := this
    exact ⟨e, he, rfl⟩
  · intro e he
    exact hp.mem_iff.mpr (by simp; exact ⟨e, he, rfl⟩)

end

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKSemD` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G4 `driver`: the groups record from the memory facts
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3ngk_lift {ng : ℕ} : ∀ R : List ℤ, (∀ v ∈ R, ∃ s : Fin ng, (s.val : ℤ) = v) →
    ∃ l : List (Fin ng), l.map (fun s => (s.val : ℤ)) = R
  | [], _ => ⟨[], rfl⟩
  | v :: t, h => by
    obtain ⟨s, hs⟩ := h v (by simp)
    obtain ⟨l, hl⟩ := h2q3ngk_lift t (fun u hu => h u (by simp [hu]))
    exact ⟨s :: l, by simp [hs, hl]⟩

theorem h2q3ngk_dense_sub {r : Set ℤ} {a l c cnt : ℕ} (h : oracleLightDenseSpan r (a : ℤ) (l : ℤ))
    (hc : c+cnt ≤ l) : oracleLightDenseSpan r ((a+c : ℕ) : ℤ) (cnt : ℤ) := by
  intro i h0 hi
  have := h (c+i) (by omega) (by omega)
  push_cast at this ⊢
  rw [show (a : ℤ)+(c+i) = a+c+i by ring] at this
  exact this

theorem h2q3ngk_pair_first {a b a' b' : ℤ} (h : ([a, b] : List ℤ) ≤ [a', b']) : a ≤ a' := by
  by_contra hc
  have hlt : a' < a := not_le.mp hc
  have : ([a', b'] : List ℤ) < [a, b] := by
    rw [List.cons_lt_cons_iff]; left; exact hlt
  exact absurd h (not_le.mpr this)

theorem h2q3ngkSp_first_mono {n w : ℕ} (ie : Fin n → List (List ℤ)) :
    (h2q3ngkSp (w := w) ie).Pairwise (fun a b => a.getD 0 0 ≤ b.getD 0 0) := by
  have hsort : (h2q3ngkSp (w := w) ie).Pairwise (fun a b => a ≤ b) := List.pairwise_insertionSort _ _
  refine hsort.imp_of_mem ?_
  intro a b ha hb hab
  have l1 := h2q3ngkSp_len2 ie a ha
  have l2 := h2q3ngkSp_len2 ie b hb
  obtain ⟨a0, a1, rfl⟩ : ∃ a0 a1, a = [a0, a1] := by
    match a, l1 with | [a0, a1], _ => exact ⟨a0, a1, rfl⟩
  obtain ⟨b0, b1, rfl⟩ : ∃ b0 b1, b = [b0, b1] := by
    match b, l2 with | [b0, b1], _ => exact ⟨b0, b1, rfl⟩
  simpa using h2q3ngk_pair_first hab

/-- The groups record from the memory facts. -/
theorem h2q3ngk_grp_sem {n w : ℕ} (ie : Fin n → List (List ℤ))
    (hl : ∀ z, ∀ e ∈ ie z, e.length = w) (hnd : ∀ z, (ie z).Nodup)
    (Rte : Fin n → List ℤ → Prop) (hie : ∀ z e, e ∈ ie z ↔ Rte z e) (B : ℕ)
    (hB : ∑ z, (ie z).length ≤ B) (mem : ℕ → ℤ) (live : Set ℤ) (r gdT rOff lp : ℕ)
    (A1 : Seg mem gdT (h2Q3NDist w (h2q3ngkItems ie)).flatten)
    (A3 : ∀ z : Fin n, Seg mem (rOff+2*z.val)
      [((lp+(((h2Q3NSorted (h2q3ngkItems ie)).map (h2Q3NPair w (h2q3ngkItems ie))).filter
          fun p => decide (p.getD 0 0 < (z.val : ℤ))).length : ℕ) : ℤ),
        ((h2Q3NRl (h2q3ngkSp (w := w) ie) z.val).length : ℤ)])
    (A5 : Seg mem lp ((h2q3ngkSp (w := w) ie).map fun p => p.getD 1 0))
    (D5 : oracleLightDenseSpan live (lp : ℤ) (((h2q3ngkItems ie).length : ℕ) : ℤ))
    (hlp : lp+(h2q3ngkItems ie).length ≤ r) :
    ∃ (gd : Fin (h2Q3NDist w (h2q3ngkItems ie)).length → List ℤ)
      (rl : Fin n → List (Fin (h2Q3NDist w (h2q3ngkItems ie)).length)) (rPtr : Fin n → ℕ),
      (∀ s, Seg mem (gdT+s.val*w) (gd s)) ∧ (∀ s, (gd s).length = w) ∧
      (∀ s s', s < s' → gd s < gd s') ∧
      (∀ z, Seg mem (rOff+2*z.val) [(rPtr z : ℤ),((rl z).length : ℤ)] ∧
        Seg mem (rPtr z) ((rl z).map fun s => (s.val : ℤ)) ∧ H2Q3SIn live 0 r (rPtr z) (rl z).length ∧
        (rl z).Pairwise (· < ·) ∧ ∀ e, (∃ s ∈ rl z, gd s = e) ↔ Rte z e) ∧
      (∀ s, ∃ z, s ∈ rl z) ∧ (∑ z, (rl z).length) ≤ B := by
  set IT := h2q3ngkItems ie with hIT
  set D := h2Q3NDist w IT with hD
  have hsorted := h2q3ngk_dist_sorted ie hl
  have hDl := h2q3ngk_dist_len ie hl
  have hRl := h2q3ngk_Rl_facts ie hl hnd
  -- gd
  refine ⟨fun s => D[s.val]'s.2, ?_⟩
  have hliftz : ∀ z : Fin n, ∃ l : List (Fin D.length),
      l.map (fun s => (s.val : ℤ)) = h2Q3NRl (h2q3ngkSp (w := w) ie) z.val := by
    intro z
    apply h2q3ngk_lift
    intro v hv
    obtain ⟨e, he, rfl⟩ := (hRl z).2.2.1 v hv
    exact ⟨⟨D.idxOf e, h2q3ngk_idx_lt ie hl z e he⟩, rfl⟩
  choose rl hrl using hliftz
  refine ⟨rl, fun z => lp + (((h2Q3NSorted IT).map (h2Q3NPair w IT)).filter
    fun p => decide (p.getD 0 0 < (z.val : ℤ))).length, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s i hi
    have hfl := h2q3ngk_flat_length (c := w) D (fun b hb => hDl b hb)
    have hlen : (D[s.val]'s.2).length = w := hDl _ (List.getElem_mem _)
    have hi' : i < w := by simpa [hlen] using hi
    have hq : s.val*w+i < D.flatten.length := by
      rw [hfl]; have := s.2; nlinarith
    have := A1 (s.val*w+i) hq
    rw [← Nat.add_assoc] at this
    rw [this, ← List.getD_eq_getElem _ 0 hq, h2q3ngk_flat_unif (c := w) D (fun b hb => hDl b hb) s.val s.2 i hi']
    exact List.getD_eq_getElem _ _ (by omega)
  · exact fun s => hDl _ (List.getElem_mem _)
  · intro s s' hss
    exact List.pairwise_iff_getElem.mp hsorted s.val s'.val s.2 s'.2 hss
  · intro z
    have hz := hrl z
    have hlenz : (rl z).length = (h2Q3NRl (h2q3ngkSp (w := w) ie) z.val).length := by
      rw [← hz]; simp
    obtain ⟨hN, hP, hmem, hmem2, hlen⟩ := hRl z
    set Sp := h2q3ngkSp (w := w) ie with hSp
    have hperm : Sp.Perm ((h2Q3NSorted IT).map (h2Q3NPair w IT)) := List.perm_insertionSort _ _
    have hc : (((h2Q3NSorted IT).map (h2Q3NPair w IT)).filter
        fun p => decide (p.getD 0 0 < (z.val : ℤ))).length =
        (Sp.filter fun p => decide (p.getD 0 0 < (z.val : ℤ))).length :=
      ((hperm.filter _).length_eq).symm
    have hsl := h2q3ngk_slice (fun p : List ℤ => p.getD 0 0) (fun p : List ℤ => p.getD 1 0)
      (z.val : ℤ) Sp (h2q3ngkSp_first_mono ie)
    have hRz : h2Q3NRl Sp z.val = (Sp.filter fun p => decide (p.getD 0 0 = (z.val : ℤ))).map
        fun p => p.getD 1 0 := rfl
    have hSplen : Sp.length = IT.length := by
      rw [hperm.length_eq]; simp [h2Q3NSorted, (List.perm_insertionSort _ _).length_eq]
    set c' := (Sp.filter fun p => decide (p.getD 0 0 < (z.val : ℤ))).length with hc'
    have hbound : c' + (rl z).length ≤ IT.length := by
      have e1 : (h2Q3NRl Sp z.val).length = min (Sp.filter fun p => decide (p.getD 0 0 = (z.val : ℤ))).length
          (Sp.length - c') := by rw [hRz, hsl]; simp
      have e2 : (h2Q3NRl Sp z.val).length = (Sp.filter fun p => decide (p.getD 0 0 = (z.val : ℤ))).length := by
        rw [hRz]; simp
      rw [e2] at e1
      have e3 := min_eq_left_iff.mp e1.symm
      have e4 : c' ≤ Sp.length := List.length_filter_le _ _
      rw [hlenz, e2]
      omega
    refine ⟨?_, ?_, ⟨Nat.zero_le _, by beta_reduce; rw [hc]; omega, ?_⟩, ?_, ?_⟩
    · have := A3 z
      beta_reduce
      rw [hlenz]; exact this
    · beta_reduce
      rw [hc, show (rl z).map (fun s => (s.val : ℤ)) = h2Q3NRl Sp z.val from hz, hRz, hsl]
      exact h2q3ngk_seg_slice A5 c' _
    · beta_reduce; rw [hc]
      exact h2q3ngk_dense_sub D5 (by omega)
    · have := hP
      rw [← hz, List.pairwise_map] at this
      exact this.imp fun h => by exact_mod_cast h
    · intro e
      rw [← hie z e]
      constructor
      · rintro ⟨s, hs, rfl⟩
        have : (s.val : ℤ) ∈ h2Q3NRl Sp z.val := by rw [← hz]; exact List.mem_map_of_mem hs
        obtain ⟨e', he', hv⟩ := hmem _ this
        have hv' : s.val = D.idxOf e' := by exact_mod_cast hv
        have : D[s.val]'s.2 = e' := by
          simp only [hv']; exact List.getElem_idxOf _
        beta_reduce; rw [this]; exact he'
      · intro he
        have hin := hmem2 e he
        rw [← hz] at hin
        obtain ⟨s, hs, hsv⟩ := List.mem_map.mp hin
        refine ⟨s, hs, ?_⟩
        have hsv' : s.val = D.idxOf e := by exact_mod_cast hsv
        beta_reduce; simp only [hsv']; exact List.getElem_idxOf _
  · intro s
    have hs : D[s.val]'s.2 ∈ D := List.getElem_mem _
    obtain ⟨z, hz⟩ := (h2q3ngk_dist_mem ie hl _).mp hs
    refine ⟨z, ?_⟩
    have hnd' : D.Nodup := hsorted.imp (fun h => ne_of_lt h)
    have hin := (hRl z).2.2.2.1 _ hz
    have hidx : D.idxOf (D[s.val]'s.2) = s.val := hnd'.idxOf_getElem s.val s.2
    rw [hidx, ← hrl z] at hin
    obtain ⟨s', hs', hsv⟩ := List.mem_map.mp hin
    have : s' = s := Fin.ext (by exact_mod_cast hsv)
    exact this ▸ hs'
  · calc ∑ z, (rl z).length = ∑ z, (ie z).length := by
          apply Finset.sum_congr rfl
          intro z _
          have h1 := congrArg List.length (hrl z)
          simp only [List.length_map] at h1
          rw [h1]; exact (hRl z).2.2.2.2
      _ ≤ B := hB

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomKTcountMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The length of `balFam F l` as a function of `|l| = n`. -/
def h2q3gTc (n F : ℕ) : ℕ :=
  if h : F ≤ 1 then (if F = 0 then 0 else 1)
  else max 1 n * h2q3gTc (n*(F/2)/F) (F/2) * h2q3gTc (n - n*(F/2)/F) (F-F/2)
termination_by F
decreasing_by all_goals omega

theorem h2q3gTc_zero (n : ℕ) : h2q3gTc n 0 = 0 := by rw [h2q3gTc]; simp

theorem h2q3gTc_one (n : ℕ) : h2q3gTc n 1 = 1 := by rw [h2q3gTc]; simp

theorem h2q3gTc_ge_two {n F : ℕ} (h : 2 ≤ F) : h2q3gTc n F =
    max 1 n * h2q3gTc (n*(F/2)/F) (F/2) * h2q3gTc (n - n*(F/2)/F) (F-F/2) := by
  rw [h2q3gTc, dif_neg (by omega)]

theorem h2q3gTc_pos : ∀ (F n : ℕ), 1 ≤ F → 1 ≤ h2q3gTc n F := by
  intro F
  induction F using Nat.strong_induction_on with
  | _ F ih =>
    intro n hF
    by_cases h1 : F ≤ 1
    · obtain rfl : F = 1 := by omega
      rw [h2q3gTc_one]
    · rw [h2q3gTc_ge_two (by omega)]
      have a := ih (F/2) (by omega) (n*(F/2)/F) (by omega)
      have b := ih (F-F/2) (by omega) (n - n*(F/2)/F) (by omega)
      have c : 1 ≤ max 1 n := le_max_left _ _
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)

theorem h2q3gTc_length {α : Type} [DecidableEq α] : ∀ (F : ℕ) (l : List α),
    (balFam F l).length = h2q3gTc l.length F := by
  intro F
  induction F using Nat.strong_induction_on with
  | _ F ih =>
    intro l
    by_cases h1 : F ≤ 1
    · rcases Nat.lt_or_ge F 1 with h0 | h0
      · obtain rfl : F = 0 := by omega
        rw [balFam, h2q3gTc_zero]; simp
      · obtain rfl : F = 1 := by omega
        rw [balFam_one, h2q3gTc_one]; simp
    · have hF : 2 ≤ F := by omega
      rw [balFam_ge_two hF, h2q3gTc_ge_two hF, List.length_flatMap]
      have hs : ∀ s ∈ List.range (max 1 l.length), (((balFam (F/2)
          ((l.rotate s).take (l.length*(F/2)/F))).flatMap fun τ1 =>
          (balFam (F - F/2) ((l.rotate s).drop (l.length*(F/2)/F))).map fun τ2 =>
            joinPart ((l.rotate s).take (l.length*(F/2)/F)) τ1 τ2)).length =
          h2q3gTc (l.length*(F/2)/F) (F/2) * h2q3gTc (l.length - l.length*(F/2)/F) (F-F/2) := by
        intro s _
        rw [List.length_flatMap]
        have e1 := ih (F/2) (by omega) ((l.rotate s).take (l.length*(F/2)/F))
        rw [take_rotate_length l s (by omega)] at e1
        have e2 := ih (F-F/2) (by omega) ((l.rotate s).drop (l.length*(F/2)/F))
        rw [drop_rotate_length] at e2
        simp only [List.length_map, e2]
        rw [List.map_const', List.sum_replicate, smul_eq_mul, e1]
      rw [List.map_congr_left hs, List.map_const', List.sum_replicate, List.length_range,
        smul_eq_mul]
      ring

theorem h2q3gFam_length (F S : ℕ) : (h2q3gFam F S).length = h2q3gTc S F := by
  unfold h2q3gFam
  rw [h2q3gTc_length]; simp

theorem min_cap3 (B x y z : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) :
    min B (x*y*z) = min B (min B x * min B y * min B z) := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp
  · by_cases hxb : x ≤ B
    · by_cases hyb : y ≤ B
      · by_cases hzb : z ≤ B
        · rw [min_eq_right hxb, min_eq_right hyb, min_eq_right hzb]
        · have : B ≤ z := by omega
          have h1 : B ≤ x*y*z := by nlinarith [Nat.mul_pos hx hy]
          have h2 : B ≤ min B x * min B y * min B z := by
            rw [min_eq_left this]
            nlinarith [Nat.mul_pos (lt_of_lt_of_le one_pos (le_min hB hx)) (lt_of_lt_of_le one_pos (le_min hB hy))]
          rw [min_eq_left h1, min_eq_left h2]
      · have : B ≤ y := by omega
        have h1 : B ≤ x*y*z := by nlinarith [Nat.mul_pos hx hz]
        have h2 : B ≤ min B x * min B y * min B z := by
          rw [min_eq_left this]
          nlinarith [Nat.mul_pos (lt_of_lt_of_le one_pos (le_min hB hx)) (lt_of_lt_of_le one_pos (le_min hB hz))]
        rw [min_eq_left h1, min_eq_left h2]
    · have : B ≤ x := by omega
      have h1 : B ≤ x*y*z := by nlinarith [Nat.mul_pos hy hz]
      have h2 : B ≤ min B x * min B y * min B z := by
        rw [min_eq_left this]
        nlinarith [Nat.mul_pos (lt_of_lt_of_le one_pos (le_min hB hy)) (lt_of_lt_of_le one_pos (le_min hB hz))]
      rw [min_eq_left h1, min_eq_left h2]

/-- The log potential. -/
def h2q3gkW (F : ℕ) : ℕ := 2*F - Nat.log 2 F - 2

theorem h2q3gk_log_le (F : ℕ) : Nat.log 2 F < F ∨ F = 0 := by
  rcases Nat.eq_zero_or_pos F with h | h
  · exact Or.inr h
  · exact Or.inl (Nat.log_lt_self 2 (by omega))

theorem h2q3gkW_step {F : ℕ} (hF : 2 ≤ F) :
    Nat.log 2 F + h2q3gkW (F/2) + h2q3gkW (F-F/2) ≤ h2q3gkW F := by
  have h1 : Nat.log 2 (F/2) + 1 = Nat.log 2 F := by
    have := Nat.log_div_base 2 F
    have h2 : 1 ≤ Nat.log 2 F := Nat.log_pos (by norm_num) hF
    omega
  have h2 : Nat.log 2 (F/2) ≤ Nat.log 2 (F-F/2) := Nat.log_mono_right (by omega)
  have a1 : Nat.log 2 (F/2) < F/2 := Nat.log_lt_self 2 (by omega)
  have a2 : Nat.log 2 (F-F/2) < F-F/2 := Nat.log_lt_self 2 (by omega)
  have a3 : Nat.log 2 (F-F/2) ≤ Nat.log 2 F := Nat.log_mono_right (by omega)
  have a4 : Nat.log 2 F < F := Nat.log_lt_self 2 (by omega)
  unfold h2q3gkW
  omega

/-- The time of `tcount`: `Y = log(S+1)`. -/
def h2q3gkV (Y F : ℕ) : ℕ := (F-1)*(300*(Y+2)+40) + 70*h2q3gkW F + 40*(F+1)

theorem h2q3gkV_mono {Y Y' : ℕ} (h : Y' ≤ Y) (F : ℕ) : h2q3gkV Y' F ≤ h2q3gkV Y F := by
  unfold h2q3gkV
  have : (F-1)*(300*(Y'+2)+40) ≤ (F-1)*(300*(Y+2)+40) := Nat.mul_le_mul_left _ (by omega)
  exact Nat.add_le_add (Nat.add_le_add this le_rfl) le_rfl

theorem h2q3gkV_step {Y F : ℕ} (hF : 2 ≤ F) :
    300*(Y+2)+70*Nat.log 2 F + h2q3gkV Y (F/2) + h2q3gkV Y (F-F/2) ≤ h2q3gkV Y F := by
  have hw := h2q3gkW_step hF
  unfold h2q3gkV
  generalize hA : 300*(Y+2)+40 = A
  have e : (F/2-1)*A + (F-F/2-1)*A + A = (F-1)*A := by
    have : (F/2-1) + (F-F/2-1) + 1 = F-1 := by omega
    rw [← this]; ring
  generalize (F/2-1)*A = p1 at *
  generalize (F-F/2-1)*A = p2 at *
  generalize (F-1)*A = p3 at *
  omega

theorem h2q3gkV_le (Y F : ℕ) : h2q3gkV Y F ≤ 1000*((F+1)*(Y+2)) := by
  unfold h2q3gkV h2q3gkW
  rcases Nat.eq_zero_or_pos F with rfl | hF
  · simp; nlinarith
  · have a4 : Nat.log 2 F < F := Nat.log_lt_self 2 (by omega)
    have h1 : (F-1)*(300*(Y+2)+40) ≤ F*(300*(Y+2)+40) := Nat.mul_le_mul_right _ (by omega)
    have h4 : 70*(2*F - Nat.log 2 F - 2) ≤ 140*F := by omega
    refine le_trans (Nat.add_le_add (Nat.add_le_add h1 h4) le_rfl) ?_
    nlinarith [Nat.zero_le (F*Y), Nat.zero_le Y]

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomK5Math` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- A node of the split tree on the path of one site. -/
structure H5W where
  n : ℕ
  F : ℕ
  off : ℕ
  τ : ℕ
  pos : ℕ

/-- One descent step (the loop body of `row`). -/
def h2q3gk5Step (a : H5W) : H5W :=
  if a.F < 2 then a else
  let h := a.F/2
  let w := a.n*h/a.F
  let T1 := h2q3gTc w h
  let T2 := h2q3gTc (a.n-w) (a.F-h)
  let P := T1*T2
  let s := a.τ/P
  let rm := a.τ - s*P
  let i1 := rm/T2
  let i2 := rm - i1*T2
  let q := if s ≤ a.pos then a.pos - s else a.pos + a.n - s
  if q < w then ⟨w,h,a.off,i1,q⟩ else ⟨a.n-w, a.F-h, a.off+h, i2, q-w⟩

theorem h2q3gk5Step_small {a : H5W} (h : a.F < 2) : h2q3gk5Step a = a := by
  simp [h2q3gk5Step, h]

theorem h2q3gk5_iter_small {a : H5W} (h : a.F < 2) (K : ℕ) : (h2q3gk5Step^[K]) a = a := by
  induction K with
  | zero => rfl
  | succ K ih => rw [Function.iterate_succ_apply, h2q3gk5Step_small h]; exact ih

/-- A block-indexed lookup in a `flatMap` with constant block length. -/
theorem h2q3gk5_getElem?_flatMap {α β : Type} (A : List α) (f : α → List β) (B : ℕ) (hB : 0 < B)
    (hf : ∀ a ∈ A, (f a).length = B) (q : ℕ) :
    (A.flatMap f)[q]? = (A[q/B]?).bind (fun a => (f a)[q%B]?) := by
  induction A generalizing q with
  | nil => simp
  | cons a A ih =>
    rw [List.flatMap_cons]
    by_cases hq : q < B
    · rw [List.getElem?_append_left (by rw [hf a (by simp)]; exact hq)]
      rw [Nat.div_eq_of_lt hq, Nat.mod_eq_of_lt hq]; simp
    · rw [List.getElem?_append_right (by rw [hf a (by simp)]; omega), hf a (by simp)]
      rw [ih (fun b hb => hf b (by simp [hb])) (q-B)]
      have e0 : q = (q-B)+B := by omega
      have e1 : q/B = (q-B)/B + 1 := by
        conv_lhs => rw [e0]
        exact Nat.add_div_right _ hB
      have e2 : q%B = (q-B)%B := by
        conv_lhs => rw [e0]
        exact Nat.add_mod_right _ _
      rw [e1, e2]; simp

theorem h2q3gk5_fam_getElem {α : Type} [DecidableEq α] {F : ℕ} (hF : 2 ≤ F) (l : List α)
    (hn : 0 < l.length) (τ : ℕ) (hτ : τ < h2q3gTc l.length F) {w T1 T2 s i1 i2 : ℕ}
    (hw : w = l.length*(F/2)/F) (hT1 : T1 = h2q3gTc w (F/2))
    (hT2 : T2 = h2q3gTc (l.length-w) (F-F/2)) (hs : s = τ/(T1*T2))
    (hi1 : i1 = τ%(T1*T2)/T2) (hi2 : i2 = τ%T2) :
    s < l.length ∧ ∃ τ1 τ2, (balFam (F/2) ((l.rotate s).take w))[i1]? = some τ1 ∧
      (balFam (F-F/2) ((l.rotate s).drop w))[i2]? = some τ2 ∧
      (balFam F l)[τ]? = some (joinPart ((l.rotate s).take w) τ1 τ2) := by
  have hT1p : 1 ≤ T1 := hT1 ▸ h2q3gTc_pos _ _ (by omega)
  have hT2p : 1 ≤ T2 := hT2 ▸ h2q3gTc_pos _ _ (by omega)
  have hP : 0 < T1*T2 := Nat.mul_pos hT1p hT2p
  have hmax : max 1 l.length = l.length := by omega
  have hTc : h2q3gTc l.length F = l.length*(T1*T2) := by
    rw [h2q3gTc_ge_two hF, hmax, ← hw, ← hT1, ← hT2]; ring
  have hsn : s < l.length := by
    rw [hs]; rw [hTc] at hτ
    exact (Nat.div_lt_iff_lt_mul hP).mpr (by linarith [Nat.mul_comm l.length (T1*T2)])
  have hlenW : ∀ s' : ℕ, ((l.rotate s').take w).length = w := by
    intro s'; rw [hw]; exact take_rotate_length l s' (by omega)
  have hlenD : ∀ s' : ℕ, ((l.rotate s').drop w).length = l.length - w := by
    intro s'; exact drop_rotate_length l s' w
  have hA : ∀ s' : ℕ, (balFam (F/2) ((l.rotate s').take w)).length = T1 := by
    intro s'; rw [h2q3gTc_length, hlenW, hT1]
  have hB : ∀ s' : ℕ, (balFam (F-F/2) ((l.rotate s').drop w)).length = T2 := by
    intro s'; rw [h2q3gTc_length, hlenD, hT2]
  refine ⟨hsn, ?_⟩
  rw [balFam_ge_two hF, hmax, ← hw]
  rw [h2q3gk5_getElem?_flatMap (List.range l.length) _ (T1*T2) hP ?_ τ]
  · rw [List.getElem?_range (by rw [← hs]; exact hsn)]
    simp only [Option.bind_some]
    rw [← hs]
    rw [h2q3gk5_getElem?_flatMap _ _ T2 hT2p ?_ _]
    · have hi1' : i1 < T1 := by
        rw [hi1, Nat.div_lt_iff_lt_mul hT2p]
        calc τ%(T1*T2) < T1*T2 := Nat.mod_lt _ hP
          _ = T1*T2 := rfl
      have hi2' : i2 < T2 := by rw [hi2]; exact Nat.mod_lt _ hT2p
      have e2 : τ%(T1*T2)%T2 = i2 := by
        rw [hi2]; exact Nat.mod_mod_of_dvd _ (Dvd.intro_left _ rfl)
      rw [e2, ← hi1]
      obtain ⟨τ1, h1⟩ : ∃ τ1, (balFam (F/2) ((l.rotate s).take w))[i1]? = some τ1 :=
        ⟨_, List.getElem?_eq_getElem (by rw [hA]; exact hi1')⟩
      obtain ⟨τ2, h2⟩ : ∃ τ2, (balFam (F-F/2) ((l.rotate s).drop w))[i2]? = some τ2 :=
        ⟨_, List.getElem?_eq_getElem (by rw [hB]; exact hi2')⟩
      refine ⟨τ1, τ2, h1, h2, ?_⟩
      rw [h1]; simp [h2]
    · intro a _
      simp [hB]
  · intro s' hs'
    rw [List.length_flatMap]
    simp only [List.length_map, hB, hA]
    rw [List.map_const', List.sum_replicate, smul_eq_mul, hA]

theorem h2q3gk5_step_eq {a : H5W} (hF : 2 ≤ a.F) {w T1 T2 s i1 i2 q : ℕ}
    (hw : w = a.n*(a.F/2)/a.F) (hT1 : T1 = h2q3gTc w (a.F/2))
    (hT2 : T2 = h2q3gTc (a.n-w) (a.F-a.F/2)) (hs : s = a.τ/(T1*T2))
    (hi1 : i1 = a.τ%(T1*T2)/T2) (hi2 : i2 = a.τ%T2)
    (hq : q = if s ≤ a.pos then a.pos - s else a.pos + a.n - s) :
    h2q3gk5Step a = if q < w then ⟨w,a.F/2,a.off,i1,q⟩
      else ⟨a.n-w, a.F-a.F/2, a.off+a.F/2, i2, q-w⟩ := by
  have hT2p : 1 ≤ T2 := hT2 ▸ h2q3gTc_pos _ _ (by omega)
  have e1 : a.τ - s*(T1*T2) = a.τ%(T1*T2) := by
    rw [hs, Nat.mod_def]; rw [Nat.mul_comm]
  have e2 : a.τ%(T1*T2) - i1*T2 = i2 := by
    rw [hi1, hi2, ← Nat.mod_mod_of_dvd a.τ (Dvd.intro_left T1 rfl : T2 ∣ T1*T2)]
    rw [Nat.mod_def (a.τ%(T1*T2)) T2]; congr 1; exact Nat.mul_comm _ _
  unfold h2q3gk5Step
  rw [if_neg (by omega)]
  simp only []
  rw [← hw, ← hT1, ← hT2, ← hs, e1, ← hi1, e2, ← hq]

theorem h2q3gk5_row_eq {α : Type} [DecidableEq α] : ∀ (F : ℕ) (l : List α) (τ pos off K : ℕ)
    (x : α), 1 ≤ F → F ≤ K+1 → l.Nodup → l[pos]? = some x → τ < h2q3gTc l.length F →
    ∃ g : α → Fin F, (balFam F l)[τ]? = some g ∧
      (g x : ℕ) + off = ((h2q3gk5Step^[K]) ⟨l.length,F,off,τ,pos⟩).off := by
  intro F
  induction F using Nat.strong_induction_on with
  | _ F ih =>
  intro l τ pos off K x hF hK hnd hpos hτ
  by_cases h1 : F < 2
  · obtain rfl : F = 1 := by omega
    rw [h2q3gTc_one] at hτ
    obtain rfl : τ = 0 := by omega
    refine ⟨fun _ => ⟨0, by omega⟩, by rw [balFam_one]; simp, ?_⟩
    rw [h2q3gk5_iter_small (a := ⟨l.length,1,off,0,pos⟩) (by simp)]
    simp
  · have hF2 : 2 ≤ F := by omega
    have hn : 0 < l.length := by
      have := (List.getElem?_eq_some_iff.mp hpos).1
      omega
    obtain ⟨w, hw⟩ : ∃ w, w = l.length*(F/2)/F := ⟨_, rfl⟩
    obtain ⟨T1, hT1⟩ : ∃ T1, T1 = h2q3gTc w (F/2) := ⟨_, rfl⟩
    obtain ⟨T2, hT2⟩ : ∃ T2, T2 = h2q3gTc (l.length-w) (F-F/2) := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, s = τ/(T1*T2) := ⟨_, rfl⟩
    obtain ⟨i1, hi1⟩ : ∃ i1, i1 = τ%(T1*T2)/T2 := ⟨_, rfl⟩
    obtain ⟨i2, hi2⟩ : ∃ i2, i2 = τ%T2 := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = if s ≤ pos then pos - s else pos + l.length - s := ⟨_, rfl⟩
    have hT1p : 1 ≤ T1 := hT1 ▸ h2q3gTc_pos _ _ (by omega)
    have hT2p : 1 ≤ T2 := hT2 ▸ h2q3gTc_pos _ _ (by omega)
    obtain ⟨hsn, τ1, τ2, e1, e2, e3⟩ := h2q3gk5_fam_getElem hF2 l hn τ hτ hw hT1 hT2 hs hi1 hi2
    have hpn : pos < l.length := (List.getElem?_eq_some_iff.mp hpos).1
    have hqn : q < l.length := by rw [hq]; split_ifs <;> omega
    have hqx : (l.rotate s)[q]? = some x := by
      rw [List.getElem?_rotate hqn, ← hpos]
      congr 1
      rw [hq]; split_ifs with hh
      · rw [Nat.sub_add_cancel hh]; exact Nat.mod_eq_of_lt hpn
      · rw [show pos + l.length - s + s = pos + l.length by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt hpn
    have hlr : (l.rotate s).Nodup := List.nodup_rotate.mpr hnd
    have hwn : w ≤ l.length := by
      rw [hw]; exact Nat.div_le_of_le_mul (by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
    have hlenW : ((l.rotate s).take w).length = w := by
      rw [hw]; exact take_rotate_length l s (by omega)
    obtain ⟨K', rfl⟩ : ∃ K', K = K'+1 := ⟨K-1, by omega⟩
    rw [Function.iterate_succ_apply]
    have hstep := h2q3gk5_step_eq (a := ⟨l.length,F,off,τ,pos⟩) hF2 hw hT1 hT2 hs hi1 hi2 hq
    rw [hstep]
    by_cases hqw : q < w
    · rw [if_pos hqw]
      have hxW : ((l.rotate s).take w)[q]? = some x := by
        rw [List.getElem?_take_of_lt hqw]; exact hqx
      obtain ⟨g1, hg1, hv1⟩ := ih (F/2) (by omega) ((l.rotate s).take w) i1 q off K' x (by omega)
        (by omega) (hlr.sublist (List.take_sublist _ _)) hxW (by
          rw [hlenW, hi1, ← hT1, Nat.div_lt_iff_lt_mul hT2p]
          exact Nat.mod_lt _ (Nat.mul_pos hT1p hT2p))
      rw [e1] at hg1; obtain rfl := Option.some.inj hg1
      refine ⟨_, e3, ?_⟩
      have hxin : x ∈ (l.rotate s).take w := List.mem_of_getElem? hxW
      simp only [joinPart, hxin, if_true]
      rw [hlenW] at hv1
      exact hv1
    · rw [if_neg hqw]
      have hxD : ((l.rotate s).drop w)[q-w]? = some x := by
        rw [List.getElem?_drop, show w + (q-w) = q by omega]; exact hqx
      have hlenD : ((l.rotate s).drop w).length = l.length - w := drop_rotate_length l s w
      obtain ⟨g2, hg2, hv2⟩ := ih (F-F/2) (by omega) ((l.rotate s).drop w) i2 (q-w) (off+F/2) K' x
        (by omega) (by omega) (hlr.sublist (List.drop_sublist _ _)) hxD (by
          rw [hlenD, hi2, ← hT2]; exact Nat.mod_lt _ hT2p)
      rw [e2] at hg2; obtain rfl := Option.some.inj hg2
      refine ⟨_, e3, ?_⟩
      have hxD' : x ∈ (l.rotate s).drop w := List.mem_of_getElem? hxD
      have hxW : x ∉ (l.rotate s).take w := fun hh =>
        List.disjoint_take_drop hlr (le_refl w) hh hxD'
      simp only [joinPart, hxW, if_false]
      rw [hlenD] at hv2
      omega

theorem h2q3gk5_row_final (F S τ i K : ℕ) (hF : 1 ≤ F) (hK : F ≤ K+1) (hi : i < S)
    (hτ : τ < (h2q3gFam F S).length) :
    h2q3gRow F S τ i = ((h2q3gk5Step^[K]) ⟨S,F,0,τ,i⟩).off := by
  have hx : (List.finRange S)[i]? = some ⟨i,hi⟩ := by
    rw [List.getElem?_eq_getElem (by simpa using hi)]; simp
  obtain ⟨g, hg, hv⟩ := h2q3gk5_row_eq F (List.finRange S) τ i 0 K ⟨i,hi⟩ hF hK
    (List.nodup_finRange S) hx (by
      rw [h2q3gFam_length] at hτ; simpa using hτ)
  have := hv
  simp only [List.length_finRange, add_zero] at this
  unfold h2q3gRow h2q3gFam
  rw [hg]; simp only [dif_pos hi]
  exact this

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomK5Memo` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The memory effect of `tcm` (the split-tree memo): the record `[T1,T2,h,bits(T1)]` of node
`(off,F)` at `M+4(2off+F-1)`. -/
def h5Fill (M : ℕ) (n F off : ℕ) (μ : ℕ → ℤ) : ℕ → ℤ :=
  if h : n < 1 ∨ F < 2 then μ else
    Function.update (Function.update (Function.update (Function.update
      (h5Fill M (n-n*(F/2)/F) (F-F/2) (off+F/2) (h5Fill M (n*(F/2)/F) (F/2) off μ))
      (M+4*(2*off+F-1)) ((h2q3gTc (n*(F/2)/F) (F/2) : ℕ) : ℤ))
      (M+4*(2*off+F-1)+1) ((h2q3gTc (n-n*(F/2)/F) (F-F/2) : ℕ) : ℤ))
      (M+4*(2*off+F-1)+2) ((F/2 : ℕ) : ℤ))
      (M+4*(2*off+F-1)+3) ((Nat.log 2 (h2q3gTc (n*(F/2)/F) (F/2)+1)+1 : ℕ) : ℤ)
termination_by F
decreasing_by all_goals omega

/-- The live cells written by `tcm`. -/
def h5Live (M : ℕ) (n F off : ℕ) (r : Set ℤ) : Set ℤ :=
  if h : n < 1 ∨ F < 2 then r else
    h5Live M (n-n*(F/2)/F) (F-F/2) (off+F/2) (h5Live M (n*(F/2)/F) (F/2) off r) ∪
      {z | ∃ k < 4, z = ((M+4*(2*off+F-1)+k : ℕ) : ℤ)}
termination_by F
decreasing_by all_goals omega

/-- The memo is valid for the subtree of node `(n,F,off)`. -/
def h5Ok (M : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (n F off : ℕ) : Prop :=
  if h : n < 1 ∨ F < 2 then True else
    (μ (M+4*(2*off+F-1)) = ((h2q3gTc (n*(F/2)/F) (F/2) : ℕ) : ℤ) ∧
      μ (M+4*(2*off+F-1)+1) = ((h2q3gTc (n-n*(F/2)/F) (F-F/2) : ℕ) : ℤ) ∧
      μ (M+4*(2*off+F-1)+2) = ((F/2 : ℕ) : ℤ) ∧
      μ (M+4*(2*off+F-1)+3) = ((Nat.log 2 (h2q3gTc (n*(F/2)/F) (F/2)+1)+1 : ℕ) : ℤ) ∧
      ∀ k < 4, ((M+4*(2*off+F-1)+k : ℕ) : ℤ) ∈ r) ∧
    h5Ok M μ r (n*(F/2)/F) (F/2) off ∧ h5Ok M μ r (n-n*(F/2)/F) (F-F/2) (off+F/2)
termination_by F
decreasing_by all_goals omega

theorem h5Fill_triv {M n F off : ℕ} {μ : ℕ → ℤ} (h : n < 1 ∨ F < 2) : h5Fill M n F off μ = μ := by
  rw [h5Fill, dif_pos h]

theorem h5Live_triv {M n F off : ℕ} {r : Set ℤ} (h : n < 1 ∨ F < 2) : h5Live M n F off r = r := by
  rw [h5Live, dif_pos h]

theorem h5Ok_triv {M n F off : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (h : n < 1 ∨ F < 2) :
    h5Ok M μ r n F off := by
  rw [h5Ok, dif_pos h]; trivial

theorem h5Ok_nt {M n F off : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (h : ¬ (n < 1 ∨ F < 2)) :
    h5Ok M μ r n F off ↔ ((μ (M+4*(2*off+F-1)) = ((h2q3gTc (n*(F/2)/F) (F/2) : ℕ) : ℤ) ∧
      μ (M+4*(2*off+F-1)+1) = ((h2q3gTc (n-n*(F/2)/F) (F-F/2) : ℕ) : ℤ) ∧
      μ (M+4*(2*off+F-1)+2) = ((F/2 : ℕ) : ℤ) ∧
      μ (M+4*(2*off+F-1)+3) = ((Nat.log 2 (h2q3gTc (n*(F/2)/F) (F/2)+1)+1 : ℕ) : ℤ) ∧
      ∀ k < 4, ((M+4*(2*off+F-1)+k : ℕ) : ℤ) ∈ r) ∧
    h5Ok M μ r (n*(F/2)/F) (F/2) off ∧ h5Ok M μ r (n-n*(F/2)/F) (F-F/2) (off+F/2)) := by
  rw [h5Ok, dif_neg h]

theorem h5Fill_nt {M n F off : ℕ} {μ : ℕ → ℤ} (h : ¬ (n < 1 ∨ F < 2)) :
    h5Fill M n F off μ = Function.update (Function.update (Function.update (Function.update
      (h5Fill M (n-n*(F/2)/F) (F-F/2) (off+F/2) (h5Fill M (n*(F/2)/F) (F/2) off μ))
      (M+4*(2*off+F-1)) ((h2q3gTc (n*(F/2)/F) (F/2) : ℕ) : ℤ))
      (M+4*(2*off+F-1)+1) ((h2q3gTc (n-n*(F/2)/F) (F-F/2) : ℕ) : ℤ))
      (M+4*(2*off+F-1)+2) ((F/2 : ℕ) : ℤ))
      (M+4*(2*off+F-1)+3) ((Nat.log 2 (h2q3gTc (n*(F/2)/F) (F/2)+1)+1 : ℕ) : ℤ) := by
  rw [h5Fill, dif_neg h]

theorem h5Live_nt {M n F off : ℕ} {r : Set ℤ} (h : ¬ (n < 1 ∨ F < 2)) :
    h5Live M n F off r =
    h5Live M (n-n*(F/2)/F) (F-F/2) (off+F/2) (h5Live M (n*(F/2)/F) (F/2) off r) ∪
      {z | ∃ k < 4, z = ((M+4*(2*off+F-1)+k : ℕ) : ℤ)} := by
  rw [h5Live, dif_neg h]

theorem h5Live_sub : ∀ (F M n off : ℕ) (r : Set ℤ), r ⊆ h5Live M n F off r := by
  intro F
  induction F using Nat.strong_induction_on with
  | _ F ih =>
    intro M n off r
    by_cases h : n < 1 ∨ F < 2
    · rw [h5Live_triv h]
    · rw [h5Live_nt h]
      refine (ih (F/2) (by omega) M _ off r).trans ((ih (F-F/2) (by omega) M _ _ _).trans
        Set.subset_union_left)

theorem h5Fill_frame : ∀ (F M n off : ℕ) (μ : ℕ → ℤ) (y : ℕ),
    (y < M+8*off+4 ∨ M+8*off+8*F-8 ≤ y) → h5Fill M n F off μ y = μ y := by
  intro F
  induction F using Nat.strong_induction_on with
  | _ F ih =>
    intro M n off μ y hy
    by_cases h : n < 1 ∨ F < 2
    · rw [h5Fill_triv h]
    · rw [h5Fill_nt h]
      have hF : 2 ≤ F := by omega
      simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [ih (F-F/2) (by omega) M _ _ _ y (by omega), ih (F/2) (by omega) M _ _ _ y (by omega)]

theorem h5Ok_congr : ∀ (F M n off : ℕ) (μ μ' : ℕ → ℤ) (r r' : Set ℤ), r ⊆ r' →
    (∀ y, M+8*off+4 ≤ y → y < M+8*off+8*F-8 → μ' y = μ y) → h5Ok M μ r n F off →
    h5Ok M μ' r' n F off := by
  intro F
  induction F using Nat.strong_induction_on with
  | _ F ih =>
    intro M n off μ μ' r r' hr hμ hok
    by_cases h : n < 1 ∨ F < 2
    · exact h5Ok_triv h
    · rw [h5Ok_nt h] at hok ⊢
      obtain ⟨⟨a1,a2,a3,a4,a5⟩,b1,b2⟩ := hok
      refine ⟨⟨?_,?_,?_,?_,fun k hk => hr (a5 k hk)⟩, ?_, ?_⟩
      · rw [hμ _ (by omega) (by omega)]; exact a1
      · rw [hμ _ (by omega) (by omega)]; exact a2
      · rw [hμ _ (by omega) (by omega)]; exact a3
      · rw [hμ _ (by omega) (by omega)]; exact a4
      · exact ih (F/2) (by omega) M _ off μ μ' r r' hr (fun y h1 h2 => hμ y h1 (by omega)) b1
      · exact ih (F-F/2) (by omega) M _ _ μ μ' r r' hr (fun y h1 h2 => hμ y (by omega) (by omega)) b2

theorem h5Ok_fill : ∀ (F M n off : ℕ) (μ : ℕ → ℤ) (r : Set ℤ),
    h5Ok M (h5Fill M n F off μ) (h5Live M n F off r) n F off := by
  intro F
  induction F using Nat.strong_induction_on with
  | _ F ih =>
    intro M n off μ r
    by_cases h : n < 1 ∨ F < 2
    · exact h5Ok_triv h
    · have hF : 2 ≤ F := by omega
      rw [h5Ok_nt h, h5Fill_nt h, h5Live_nt h]
      refine ⟨⟨?_,?_,?_,?_,?_⟩, ?_, ?_⟩
      · simp only [Function.update_apply]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
      · simp only [Function.update_apply]
        rw [if_neg (by omega), if_neg (by omega)]; simp
      · simp only [Function.update_apply]
        rw [if_neg (by omega)]; simp
      · simp only [Function.update_apply]
        simp
      · intro k hk
        exact Or.inr ⟨k, hk, rfl⟩
      · refine h5Ok_congr (F/2) M _ off (h5Fill M (n*(F/2)/F) (F/2) off μ) _ _ _ ?_ ?_
          (ih (F/2) (by omega) M _ off μ r)
        · exact (h5Live_sub _ _ _ _ _).trans Set.subset_union_left
        · intro y h1 h2
          simp only [Function.update_apply]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact h5Fill_frame (F-F/2) M _ _ _ y (by omega)
      · refine h5Ok_congr (F-F/2) M _ _ (h5Fill M (n-n*(F/2)/F) (F-F/2) (off+F/2) (h5Fill M (n*(F/2)/F) (F/2) off μ)) _ _ _ ?_ ?_
          (ih (F-F/2) (by omega) M _ _ _ (h5Live M (n*(F/2)/F) (F/2) off r))
        · exact Set.subset_union_left
        · intro y h1 h2
          simp only [Function.update_apply]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem h5Live_mono : ∀ (F M n off : ℕ) (r r' : Set ℤ), r ⊆ r' →
    h5Live M n F off r ⊆ h5Live M n F off r' := by
  intro F
  induction F using Nat.strong_induction_on with
  | _ F ih =>
    intro M n off r r' hr
    by_cases h : n < 1 ∨ F < 2
    · rw [h5Live_triv h, h5Live_triv h]; exact hr
    · rw [h5Live_nt h, h5Live_nt h]
      exact Set.union_subset_union_left _ (ih (F-F/2) (by omega) M _ _ _ _ (ih (F/2) (by omega) M _ _ _ _ hr))

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomK5Tcm1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- `tcm(n,F,off,M,mS)`: frame `0 n, 1 F, 2 off, 3 M, 4 mS`. -/
def h5L2 (dv : ℕ) : List Sm :=
  [.call dv [v 1, k 2, v 6] 7, .call dv [v 0 *' v 7, v 1, v 4] 8]

def h5L3 (tc : ℕ) : List Sm :=
  [.call tc [v 8, v 7, v 2, v 3, v 4] 9, .set 13 (v 0 -' v 8), .set 14 (v 1 -' v 7),
   .set 15 (v 2 +' v 7), .call tc [v 13, v 14, v 15, v 3, v 4] 10, .set 16 (v 9 +' k 1)]

def h5L5 : List Sm :=
  [.set 14 ((k 4 *' ((k 2 *' v 2 +' v 1) -' k 1)) +' v 3), .st (v 14) (v 9),
   .st (v 14 +' k 1) (v 10), .st (v 14 +' k 2) (v 7), .st (v 14 +' k 3) (v 12 +' k 1),
   .set 15 (v 9 *' v 10), .set 0 (v 0 *' v 15)]

def h5Big (dv tc : ℕ) : Stmt :=
  h2q3gkLog 5 6 1 ;; smStmt (h5L2 dv) ;; smStmt (h5L3 tc) ;; h2q3gkLog 11 12 16 ;; smStmt h5L5

def h5Body (dv tc : ℕ) : Stmt :=
  .ite (v 0 <' k 1) (.set 0 (k 1)) (.ite (v 1 <' k 2) (.set 0 (k 1)) (h5Big dv tc))

/-- The time bound `V(Y,F)`, `Y = mS + log(Tc n F + 1)`. -/
def h5Y (mS n F : ℕ) : ℕ := mS + Nat.log 2 (h2q3gTc n F + 1)

def h5E (dv tc : ℕ) : SmEnv where
  O p vals := if p = dv then vals.getD 0 0 / vals.getD 1 0
    else if p = tc then h2q3gTc (vals.getD 0 0) (vals.getD 1 0) else 0
  Mf p vals μ := if p = tc then h5Fill (vals.getD 3 0) (vals.getD 0 0) (vals.getD 1 0)
    (vals.getD 2 0) μ else μ
  Rf p vals r := if p = tc then h5Live (vals.getD 3 0) (vals.getD 0 0) (vals.getD 1 0)
    (vals.getD 2 0) r else r
  Tc p vals := if p = dv then 40*(vals.getD 2 0+1)
    else if p = tc then h2q3gkV (h5Y (vals.getD 4 0) (vals.getD 0 0) (vals.getD 1 0)) (vals.getD 1 0)
    else 0

/-- The induction hypothesis: `tcm` on smaller `F`. -/
def H5IH (lim : Limits) (P : Program) (tc F : ℕ) : Prop :=
  ∀ F' < F, ∀ (n off M mS S d' : ℕ) (μ : ℕ → ℤ) (r : Set ℤ), 1 ≤ F' → d'+4+F' ≤ lim.depth →
    n ≤ S → S < 2^mS → 2^mS ≤ 2*(S+1) → M+8*off+8*F' ≤ lim.space →
    ((8*(h2q3gTc n F'+1)*(S+1)*(F'+1) : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P tc d' [(n : ℤ),(F' : ℤ),(off : ℤ),(M : ℤ),(mS : ℤ)] μ r
      (h2q3gkV (h5Y mS n F') F')
      fun ret μ' r' => ret = ((h2q3gTc n F' : ℕ) : ℤ) ∧ μ' = h5Fill M n F' off μ ∧
        h5Live M n F' off r ⊆ r'

theorem h5Tc_zero : ∀ F : ℕ, 1 ≤ F → h2q3gTc 0 F = 1 := by
  intro F
  induction F using Nat.strong_induction_on with
  | _ F ih =>
    intro hF
    by_cases h1 : F ≤ 1
    · obtain rfl : F = 1 := by omega
      exact h2q3gTc_one 0
    · rw [h2q3gTc_ge_two (by omega)]
      simp only [Nat.zero_mul, Nat.zero_div, Nat.zero_sub]
      rw [ih (F/2) (by omega) (by omega), ih (F-F/2) (by omega) (by omega)]
      simp

theorem h5_tc_facts {n F : ℕ} (hF : 2 ≤ F) (hn : 1 ≤ n) :
    h2q3gTc n F = n * (h2q3gTc (n*(F/2)/F) (F/2) * h2q3gTc (n-n*(F/2)/F) (F-F/2)) ∧
    1 ≤ h2q3gTc (n*(F/2)/F) (F/2) ∧ 1 ≤ h2q3gTc (n-n*(F/2)/F) (F-F/2) ∧
    h2q3gTc (n*(F/2)/F) (F/2) ≤ h2q3gTc n F ∧ h2q3gTc (n-n*(F/2)/F) (F-F/2) ≤ h2q3gTc n F := by
  have a := h2q3gTc_pos (F/2) (n*(F/2)/F) (by omega)
  have b := h2q3gTc_pos (F-F/2) (n-n*(F/2)/F) (by omega)
  have e : h2q3gTc n F = n * (h2q3gTc (n*(F/2)/F) (F/2) * h2q3gTc (n-n*(F/2)/F) (F-F/2)) := by
    rw [h2q3gTc_ge_two hF, max_eq_right hn]; ring
  refine ⟨e, a, b, ?_, ?_⟩
  · rw [e]
    exact le_trans (Nat.le_mul_of_pos_right _ b) (Nat.le_mul_of_pos_left _ hn)
  · rw [e]
    exact le_trans (Nat.le_mul_of_pos_left _ a) (Nat.le_mul_of_pos_left _ hn)

theorem h5_prod_mono {a a' c c' : ℕ} (S : ℕ) (ha : a ≤ a') (hc : c ≤ c') :
    8*(a+1)*(S+1)*(c+1) ≤ 8*(a'+1)*(S+1)*(c'+1) :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 8 (by omega)) le_rfl) (by omega)

theorem h5_prod_ge (T S F : ℕ) : 8*(T+1) ≤ 8*(T+1)*(S+1)*(F+1) ∧ 8*(S+1) ≤ 8*(T+1)*(S+1)*(F+1) ∧
    8*(F+1) ≤ 8*(T+1)*(S+1)*(F+1) := by
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [Nat.zero_le T, Nat.zero_le S, Nat.zero_le F,
    Nat.zero_le (T*S), Nat.zero_le (T*F), Nat.zero_le (S*F), Nat.zero_le (T*S*F)]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h5_blk2 {dv tc Bw : ℕ} (hne : tc ≠ dv) (s : SlSt) (hS : Std lim)
    (hdv : P[dv]? = some h2q3sDivBody) (hd : d < lim.depth) (hB : (Bw : ℤ) ≤ lim.word)
    (hF2 : 2 ≤ s.ρ 1) (h6 : s.ρ 6 = Nat.log 2 (s.ρ 1)) (hW1 : 4*s.ρ 1 ≤ Bw)
    (hBw2 : 2 ≤ Bw) (hFB : s.ρ 1 ≤ Bw) (hm6 : s.ρ 6 ≤ Bw)
    (hq : s.ρ 0*(s.ρ 1/2) < s.ρ 1*2^(s.ρ 4)) (hW2 : 2*(s.ρ 1*2^(s.ρ 4)) ≤ Bw)
    (hm4 : s.ρ 4 ≤ Bw) (hW3 : s.ρ 0*(s.ρ 1/2) ≤ Bw) (h0 : s.ρ 0 ≤ Bw) :
    smOk (h5E dv tc) lim P d Bw (h5L2 dv) s := by
  have hL : s.ρ 1 < 2*2^(s.ρ 6) := by
    rw [h6]; have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (s.ρ 1); rw [pow_succ] at this; omega
  have hL2 : 2^(s.ρ 6) ≤ s.ρ 1 := by rw [h6]; exact Nat.pow_log_le_self 2 (by omega)
  have hw1 : ((2*(2*2^(s.ρ 6)) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : 2*(2*2^(s.ρ 6)) ≤ Bw)) hB
  have hmw6 : ((s.ρ 6 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hm6) hB
  have hw2 : ((2*(s.ρ 1*2^(s.ρ 4)) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hW2) hB
  have hmw4 : ((s.ρ 4 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hm4) hB
  have hh1 : 1 ≤ s.ρ 1/2 := by omega
  have hhF : s.ρ 1/2 < s.ρ 1 := by omega
  simp [smOk, Sm.ok, Sm.step, slRok, slEv, h5E, h5L2, Function.update_apply, hne, hne.symm]
  refine ⟨⟨hBw2, hd, fun r0 hr0 => ?_⟩, hW3, hd, fun r0 hr0 => ?_⟩
  · have := h2q3bDiv_imeets (lim := lim) (P := P) (d := d) (pDiv := dv) (N := s.ρ 1) (D := 2)
      (m := s.ρ 6) (μ := s.μ) (r := r0) hS (by norm_num) hdv hL hw1 hmw6
    push_cast at this
    exact this.mono le_rfl (fun ret μ' r' h => ⟨h.1, h.2.1, by rw [h.2.2]; exact hr0⟩)
  · have := h2q3bDiv_imeets (lim := lim) (P := P) (d := d) (pDiv := dv)
      (N := s.ρ 0*(s.ρ 1/2)) (D := s.ρ 1) (m := s.ρ 4) (μ := s.μ) (r := r0) hS (by omega) hdv hq
      hw2 hmw4
    push_cast at this
    exact this.mono le_rfl (fun ret μ' r' h => ⟨h.1, h.2.1, by rw [h.2.2]; exact hr0⟩)

theorem h5_blk3 {dv tc Bw S : ℕ} (hne : tc ≠ dv) (s : SlSt) (hS : Std lim) (hd : d+4+s.ρ 1 ≤ lim.depth)
    (hB : (Bw : ℤ) ≤ lim.word) (hF2 : 2 ≤ s.ρ 1) (hn1 : 1 ≤ s.ρ 0) (hnS : s.ρ 0 ≤ S)
    (hS1 : S < 2^(s.ρ 4)) (hS2 : 2^(s.ρ 4) ≤ 2*(S+1))
    (h7 : s.ρ 7 = s.ρ 1/2) (h8 : s.ρ 8 = s.ρ 0*(s.ρ 1/2)/s.ρ 1)
    (hsp : s.ρ 3+8*s.ρ 2+8*s.ρ 1 ≤ lim.space)
    (hw : ((8*(h2q3gTc (s.ρ 0) (s.ρ 1)+1)*(S+1)*(s.ρ 1+1) : ℕ) : ℤ) ≤ lim.word)
    (hBw : s.ρ 3+8*s.ρ 2+8*s.ρ 1 ≤ Bw) (hBw' : 8*(h2q3gTc (s.ρ 0) (s.ρ 1)+1)*(S+1)*(s.ρ 1+1) ≤ Bw)
    (hIH : H5IH lim P tc (s.ρ 1)) :
    smOk (h5E dv tc) lim P d Bw (h5L3 tc) s := by
  have hh1 : 1 ≤ s.ρ 1/2 := by omega
  have hhF : s.ρ 1/2 < s.ρ 1 := by omega
  have hwle : s.ρ 0*(s.ρ 1/2)/s.ρ 1 ≤ s.ρ 0 := by
    apply Nat.div_le_of_le_mul
    calc s.ρ 0*(s.ρ 1/2) ≤ s.ρ 0*s.ρ 1 := Nat.mul_le_mul_left _ hhF.le
      _ = s.ρ 1*s.ρ 0 := Nat.mul_comm _ _
  simp [smOk, Sm.ok, Sm.step, slRok, slEv, h5E, h5L3, Function.update_apply, hne, hne.symm, h7, h8]
  have hc := h5_tc_facts (n := s.ρ 0) (F := s.ρ 1) hF2 hn1
  obtain ⟨hTe, hT1p, hT2p, hT1le, hT2le⟩ := hc
  obtain ⟨g1, g2, g3⟩ := h5_prod_ge (h2q3gTc (s.ρ 0) (s.ρ 1)) S (s.ρ 1)
  have hT1B : h2q3gTc (s.ρ 0*(s.ρ 1/2)/s.ρ 1) (s.ρ 1/2) < Bw := by omega
  have hwd1 : ((8*(h2q3gTc (s.ρ 0*(s.ρ 1/2)/s.ρ 1) (s.ρ 1/2)+1)*(S+1)*(s.ρ 1/2+1) : ℕ) : ℤ) ≤ lim.word := by
    exact le_trans (by exact_mod_cast h5_prod_mono S (by omega) (by omega)) hw
  have hwd2 : ((8*(h2q3gTc (s.ρ 0 - s.ρ 0*(s.ρ 1/2)/s.ρ 1) (s.ρ 1 - s.ρ 1/2)+1)*(S+1)*(s.ρ 1 - s.ρ 1/2+1) : ℕ) : ℤ) ≤ lim.word := by
    exact le_trans (by exact_mod_cast h5_prod_mono S (by omega) (by omega)) hw
  refine ⟨⟨by omega, h5Live_sub _ _ _ _ _, fun r0 hr0 => ?_⟩, ⟨hwle, by omega⟩, ⟨by omega, by omega⟩,
    by omega, ⟨by omega, ?_, fun r0 hr0 => ?_⟩, by omega, hT1B⟩
  · have := hIH (s.ρ 1/2) hhF (s.ρ 0*(s.ρ 1/2)/s.ρ 1) (s.ρ 2) (s.ρ 3) (s.ρ 4) S (d+1) s.μ r0 hh1
      (by omega) (by omega) hS1 hS2 (by omega) hwd1
    push_cast at this
    exact this.mono le_rfl (fun ret μ' r' h => ⟨h.1, h.2.1, (h5Live_mono _ _ _ _ _ _ hr0).trans h.2.2⟩)
  · exact h5Live_sub _ _ _ _ _
  · have := hIH (s.ρ 1 - s.ρ 1/2) (by omega) (s.ρ 0 - s.ρ 0*(s.ρ 1/2)/s.ρ 1) (s.ρ 2 + s.ρ 1/2)
      (s.ρ 3) (s.ρ 4) S (d+1)
      (h5Fill (s.ρ 3) (s.ρ 0*(s.ρ 1/2)/s.ρ 1) (s.ρ 1/2) (s.ρ 2) s.μ) r0 (by omega) (by omega) (by omega) hS1 hS2 (by omega) hwd2
    push_cast at this
    exact this.mono le_rfl (fun ret μ' r' h => ⟨h.1, h.2.1, (h5Live_mono _ _ _ _ _ _ hr0).trans h.2.2⟩)

theorem h5_blk5 {dv tc Bw S : ℕ} (s : SlSt) (hF2 : 2 ≤ s.ρ 1) (hn1 : 1 ≤ s.ρ 0)
    (hB : (Bw : ℤ) ≤ lim.word) (hsp : s.ρ 3+8*s.ρ 2+8*s.ρ 1 ≤ lim.space)
    (hBw : s.ρ 3+8*s.ρ 2+8*s.ρ 1 ≤ Bw) (hBw1 : 4 ≤ Bw)
    (h7 : s.ρ 7 = s.ρ 1/2) (hT : s.ρ 0*(s.ρ 9*s.ρ 10) < Bw) (h9 : 1 ≤ s.ρ 9) (h10 : 1 ≤ s.ρ 10)
    (h12 : s.ρ 12 ≤ s.ρ 9) (hn : s.ρ 0 ≤ s.ρ 0*(s.ρ 9*s.ρ 10)) :
    smOk (h5E dv tc) lim P d Bw h5L5 s := by
  have hc : s.ρ 9 ≤ s.ρ 9*s.ρ 10 := Nat.le_mul_of_pos_right _ h10
  have hc2 : s.ρ 9*s.ρ 10 ≤ s.ρ 0*(s.ρ 9*s.ρ 10) := Nat.le_mul_of_pos_left _ hn1
  simp [smOk, Sm.ok, Sm.step, slRok, slEv, h5E, h5L5, Function.update_apply]
  repeat' apply And.intro
  all_goals omega

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomKCost1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry cost: the plan is polylogarithmic, the work is `poly(mid)·R`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem h2q3gkco_tc_le : ∀ (F n : ℕ), 1 ≤ F → h2q3gTc n F ≤ (max 1 n)^(F-1) := by
  intro F
  induction F using Nat.strong_induction_on with
  | _ F ih =>
    intro n hF
    by_cases h1 : F ≤ 1
    · obtain rfl : F = 1 := by omega
      rw [h2q3gTc_one]; simp
    · rw [h2q3gTc_ge_two (by omega)]
      have a := ih (F/2) (by omega) (n*(F/2)/F) (by omega)
      have b := ih (F-F/2) (by omega) (n - n*(F/2)/F) (by omega)
      have h1n : n*(F/2)/F ≤ n := by
        calc n*(F/2)/F ≤ n*F/F := Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.div_le_self _ _))
          _ = n := Nat.mul_div_cancel _ (by omega)
      have ma : max 1 (n*(F/2)/F) ≤ max 1 n := max_le_max le_rfl h1n
      have mb : max 1 (n - n*(F/2)/F) ≤ max 1 n := max_le_max le_rfl (Nat.sub_le _ _)
      set N := max 1 n with hN
      have N1 : 1 ≤ N := le_max_left _ _
      have a' : h2q3gTc (n*(F/2)/F) (F/2) ≤ N^(F/2-1) :=
        a.trans (Nat.pow_le_pow_left ma _)
      have b' : h2q3gTc (n - n*(F/2)/F) (F-F/2) ≤ N^(F-F/2-1) :=
        b.trans (Nat.pow_le_pow_left mb _)
      calc N * h2q3gTc (n*(F/2)/F) (F/2) * h2q3gTc (n - n*(F/2)/F) (F-F/2)
          ≤ N * N^(F/2-1) * N^(F-F/2-1) := Nat.mul_le_mul (Nat.mul_le_mul le_rfl a') b'
        _ = N^(F-1) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega

/-- The plan is polylogarithmic. -/
theorem h2q3gkco_plan (C : MixCert) (F₀ n S X : ℕ) (hS : S ≤ X) (hX : 1 ≤ X) :
    (h2q3gPlan C F₀ n S).F ≤ F₀+1 ∧ (h2q3gPlan C F₀ n S).T ≤ X^F₀ ∧
      (h2q3gPlan C F₀ n S).L ≤ C.g.sizes.length := by
  unfold h2q3gPlan
  dsimp only
  split_ifs with h
  · dsimp only
    refine ⟨by omega, ?_, Nat.sub_le _ _⟩
    rw [h2q3gFam_length]
    have hF : 1 ≤ max 1 (min (min F₀ (h2q3gFcap n)) S) := le_max_left _ _
    refine (h2q3gkco_tc_le _ _ hF).trans ?_
    calc (max 1 S)^(max 1 (min (min F₀ (h2q3gFcap n)) S) - 1) ≤ X^(max 1 (min (min F₀ (h2q3gFcap n)) S) - 1) :=
          Nat.pow_le_pow_left (max_le hX hS) _
      _ ≤ X^F₀ := Nat.pow_le_pow_right hX (by omega)
  · dsimp only
    exact ⟨by omega, Nat.one_le_pow _ _ hX, by omega⟩


theorem h2q3gkco_work (F₀ S R n m F T L M : ℕ) (hM : 1 ≤ M) (hF0 : F₀ ≤ M) (hS : S ≤ M)
    (hm : m ≤ M) (hT : T ≤ M) (hF : F ≤ M) (hL : L ≤ M) (hR : Nat.log 2 n ≤ R) :
    h2q3gPlanTime F₀ S n+h2q3gRowsTime S F T+(R+1)*(h2q3gPickTime S F T+1)+
      h2q3gUnitsTime m F L T+R+S+8 ≤ 100002*M^5*(R+1) := by
  have key := h2q3gkc_work F₀ S 0 0 m F T L M hM hF0 hS (Nat.zero_le _) (Nat.zero_le _) hm hT hF hL
  have e : h2q3gPlanTime F₀ S n = h2q3gPlanTime F₀ S 0+Nat.log 2 n := by
    unfold h2q3gPlanTime; simp only [Nat.log_zero_right]; ring
  rw [e]
  set B := 100000*M^5 with hB
  have hB1 : 1 ≤ M^5 := Nat.one_le_pow _ _ hM
  have hp : h2q3gPickTime S F T+1 ≤ B := by
    have : (0+1)*(h2q3gPickTime S F T+1) ≤ B := le_trans (by omega) key
    omega
  have h2 : R*(h2q3gPickTime S F T+1) ≤ R*B := Nat.mul_le_mul_left _ hp
  have h3 : (R+1)*(h2q3gPickTime S F T+1) = R*(h2q3gPickTime S F T+1)+(h2q3gPickTime S F T+1) := by ring
  have h4 : 100002*M^5*(R+1) = B*(R+1)+2*M^5*(R+1) := by rw [hB]; ring
  have h5 : B*(R+1) = B*R+B := by ring
  have h6 : R*B = B*R := by ring
  have h7 : 2*M^5*(R+1) ≥ 2*R+2 := by nlinarith
  omega

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomKDiv` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def h2q3gk0Part : H2Q3GPart 1 (fun A _ => A.div) (fun _ _ => True) H2Q3GDivSpec where
  lib _ := [h2q3sDivBody]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _
    have hA : A.div = base := by simpa using hown 0
    unfold H2Q3GDivSpec
    rw [hA]; simpa using hinst 0 (by simp)

theorem h2q3g_p0_div_done : type_of% @h2q3g_p0_div := ⟨h2q3gk0Part⟩

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictGeomM2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry existence: unit words of a partition
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The sites of unit `f` in increasing order. -/
def h2q3gmUsl {S F : ℕ} (g : Fin S → Fin F) (f : Fin F) : List (Fin S) :=
  (List.finRange S).filter fun i => decide (g i = f)

theorem h2q3gm_usl_nodup {S F : ℕ} (g : Fin S → Fin F) (f : Fin F) : (h2q3gmUsl g f).Nodup :=
  (List.nodup_finRange S).filter _

theorem h2q3gm_mem_usl {S F : ℕ} (g : Fin S → Fin F) (f : Fin F) (i : Fin S) :
    i ∈ h2q3gmUsl g f ↔ g i = f := by
  simp [h2q3gmUsl]

/-- Restriction of a word on the sites to unit `f`. -/
def h2q3gmQw {S F : ℕ} (g : Fin S → Fin F) (w : Fin S → Option (Bool × Bool)) (f : Fin F) :
    Word (h2q3gmUsl g f).length := fun j => w ((h2q3gmUsl g f).get j)

theorem h2q3gm_usl_len {S F : ℕ} (g : Fin S → Fin F) (f : Fin F) :
    (h2q3gmUsl g f).length = (Finset.univ.filter fun i => g i = f).card := by
  rw [← List.toFinset_card_of_nodup (h2q3gm_usl_nodup g f)]
  congr 1; ext i; simp [h2q3gm_mem_usl]

theorem h2q3gm_card_unit {S F : ℕ} (g : Fin S → Fin F) (f : Fin F) (P : Fin S → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun j : Fin (h2q3gmUsl g f).length => P ((h2q3gmUsl g f).get j)).card =
      (Finset.univ.filter fun i => g i = f ∧ P i).card := by
  apply Finset.card_nbij (fun j => (h2q3gmUsl g f).get j)
  · intro j hj
    have hj' : P ((h2q3gmUsl g f).get j) := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h2q3gm_mem_usl g f _).mp (List.get_mem _ _), hj'⟩
  · intro a _ b _ h
    exact (List.nodup_iff_injective_get.mp (h2q3gm_usl_nodup g f)) h
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((h2q3gm_mem_usl g f i).mpr hi.1)
    refine ⟨j, ?_, hj⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [hj]; exact hi.2

theorem h2q3gm_priv_card {S F : ℕ} (g : Fin S → Fin F) (w : Fin S → Option (Bool × Bool))
    (f : Fin F) :
    (privSet (h2q3gmQw g w f)).card = (Finset.univ.filter fun i => g i = f ∧ w i = none).card :=
  h2q3gm_card_unit g f (fun i => w i = none)

theorem h2q3gm_descends {S F : ℕ} (g : Fin S → Fin F) (w b : Fin S → Option (Bool × Bool)) :
    (∀ f, MixDescends (h2q3gmQw g w f) (h2q3gmQw g b f)) ↔ ∀ i l, w i = some l → b i = some l := by
  constructor
  · intro h i l hl
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((h2q3gm_mem_usl g (g i) i).mpr rfl)
    have e : (h2q3gmUsl g (g i)).get j = i := hj
    have := h (g i) j l (by show w ((h2q3gmUsl g (g i)).get j) = some l; rw [e]; exact hl)
    have h2 : b ((h2q3gmUsl g (g i)).get j) = some l := this
    rw [e] at h2; exact h2
  · intro h f j l hl
    exact h _ l hl

end
end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

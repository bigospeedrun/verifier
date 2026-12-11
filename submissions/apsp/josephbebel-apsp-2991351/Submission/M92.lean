import Mathlib.Data.Nat.BitIndices
import Submission.M4
import Submission.M84
import Submission.M86
import Submission.M87
import Submission.M88
import Submission.M90
import Submission.M91
import Submission.M93

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierH2_Q3_SamplesFmt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `samples`: formats, part specifications and linking

The samples stage `H2Q3OPol → H2Q3OSmp` computes the fixed-point sampler `UnitAct.smpFix` of
every `(τ, valid class c, unit f)` and every prefix `p`. Its sub-skeleton consists of:
* this file: the memory formats, the specifications of the native procedures, and the linking
  structure `H2Q3SPart`;
* `FrontierH2_Q3_SamplesParts`: the part stubs;
* `FrontierH2_Q3_Samples`: the proved assembly (P8).

## Data flow of one unit `(U, A, ρ)`

`A = (G.fam τ).uact (selPolicy C (sel τ)) c f` and `ρ = (G.fam τ).clsρ c f`.
1. `ctx` (P7a): the unit context `[n,h,L,j,catJ,|cat j|,catL,|cat L|,K,tK,tR] ++ ρ ++ w ++ sizes`
   at `u`. `K = rateK`, `tK` and `tR` come from `consts` (P3b).
2. `wiTab` (P2a): the word table, indexed by word code. Per word `q` it holds
   `[prefixIdx q (−1 if none), fullPath? flag, shell masks 0..L]`.
3. For every prefix `p`, in a workspace at `s`:
   * `sets` (P4): candidates, cover pairs, route caps and the counters at `S = []`,
     `rest = cands`;
   * `greedy` (P5): the pass `runFix`;
   * `complete` (P6): cover completion.
   The accepted words are kept in chronological order, so the array is the reversed list.
4. `unitRun` (P7b) copies each finished array, reversed, to the output. The result is exactly
   `(smpFix ρ p).map code`.

Words are passed as base-5 codes `h2Q3WordCode`. Loops run in `allWords` order (`h2Q3RankCode`,
P1), because `runFix` and `complete` depend on the candidate order.

## Linking

Each part is an `H2Q3SPart`:
* a relocatable library `lib A` of fixed length, whose callees are found through the address
  record `A`;
* entry offsets for the procedures it owns;
* a specification `Give A P`, under the specifications `Need A P` of its callees.
The assembly places the libraries one after another and fills `A`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-! ## Pure layer -/

/-- The samples the stage computes: the fixed-point sampler of every class and unit. -/
def h2Q3Smp (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G) : SmpAll C G sel :=
  fun τ c f => ((G.fam τ).uact (selPolicy C (sel τ)) c f).smpFix ((G.fam τ).clsρ c f)

/-- The code of the `k`-th word of `allWords n`. -/
def h2Q3RankCode (n k : ℕ) : ℕ := h2Q3WordCode ((allWords n).getD k fun _ => none)

/-- The class of a class code (mixed radix `nmax+1`, digit `f(L+1)+d`). -/
def h2Q3ClsOf {F : ℕ} (fam : Mix.UnitFam F) (code : ℕ) : fam.Cls :=
  fun f d => ⟨(code/(fam.nmax+1)^(f.val*(fam.L+1)+d.val)) % (fam.nmax+1),
    Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- Cover pairs of prefix `p`: the incidences `(q, b)` of prefix `p`, in `coverList` order. -/
def h2Q3SCovPairs {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) :
    List (Word U.n × Word U.n) :=
  (allWords U.n).flatMap fun q => (allWords U.n).filterMap fun b =>
    if U.Inc ρ q b ∧ A.prefixIdx q = some p then some (q, b) else none

/-- The cover set of a cover pair. -/
def h2Q3SCovSet {U : UnitSpec} (A : UnitAct U) (p : A.Pre) (qb : Word U.n × Word U.n) :
    Word U.n → Bool :=
  fun ω => decide (A.Eligible p qb.1 (A.rawKey p qb.2).1 ω)

/-- The queries of prefix `p` (route caps), in `capList` order. -/
def h2Q3SRoutes {U : UnitSpec} (A : UnitAct U) (p : A.Pre) : List (Word U.n) :=
  (allWords U.n).filter fun q => decide (A.prefixIdx q = some p)

/-- The key cap set of key word `k`. -/
def h2Q3SKeySet {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre)
    (k : Word U.n) : Word U.n → Bool :=
  fun ω => decide (A.KeyFits ρ p ω (k, A.canonKey ρ))

/-- The route cap set of query `q`. -/
def h2Q3SRteSet {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre)
    (q : Word U.n) : Word U.n → Bool :=
  fun ω => decide (A.RouteOK ρ p q ω)

/-- (proved) The cover list is the cover sets of the cover pairs. -/
theorem h2Q3S_coverList_eq {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) :
    A.coverList ρ p = (h2Q3SCovPairs A ρ p).map (h2Q3SCovSet A p) := by
  unfold UnitAct.coverList h2Q3SCovPairs
  rw [List.map_flatMap]
  congr 1
  funext q
  rw [List.map_filterMap]
  congr 1
  funext b
  split_ifs <;> rfl

/-- (proved) The cap list is the key caps, then the route caps. -/
theorem h2Q3S_capList_eq {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) :
    A.capList ρ p = (allWords U.n).map (fun k => (h2Q3SKeySet A ρ p k, A.tK ρ)) ++
      (h2Q3SRoutes A p).map (fun q => (h2Q3SRteSet A ρ p q, A.tR ρ)) := by
  unfold UnitAct.capList h2Q3SRoutes
  congr 1
  induction allWords U.n with
  | nil => rfl
  | cons q l ih =>
    by_cases h : A.prefixIdx q = some p
    · simp [h, ih]; rfl
    · simp [h, ih]

/-! ## Sizes -/

/-- Total catalog length of a unit over all depths `t ≤ L`. -/
def h2Q3SCatS (U : UnitSpec) : ℕ := ∑ t ∈ Finset.range (U.L+1), (U.catalog t).length

/-- Work of one unit (all prefixes): `(catalogs+1)·(n+1)²(L+2)·625^n`. One factor `n+1` pays for
the `fixBits U = 10n+6`-bit arithmetic of the greedy pass. -/
def h2Q3SUW (U : UnitSpec) : ℕ := (h2Q3SCatS U+1)*(U.n+1)^2*(U.L+2)*625^U.n

/-- Cells of one prefix workspace. -/
def h2Q3SWsCells (n : ℕ) : ℕ := 16+16*25^n

/-- Width of the unit context. -/
def h2Q3SCtxW (L : ℕ) : ℕ := 11+3*(L+1)

/-- Cells of one unit run (outputs, word table, workspaces). -/
def h2Q3SCellsU (U : UnitSpec) : ℕ := (h2Q3SCatS U+2)*(U.L+4)*(64+16*25^U.n)

/-- Word bound of one unit: codes `5^n`, masks `2^n`, fixed point `2^{10n+6}·K`, thresholds
`(n+2)^{L+8}·8^n`. -/
def h2Q3SUnitWord (n L : ℕ) : ℕ := (n+2)^(L+8)*2^(14*n+10)

/-- A bound on the owner rates and the mixture count of the menu of `C`:
`1+|decodedMenu|+|sizes|+Σ_b (1+Σ_{u ∈ owners b} (|num u|+den u))`.
It depends only on `C`, so it is a constant. The context (`ctx`, P7a) stores numerators and
denominators of owner rates and computes `w = ⌊u·(s-ρ)⌋`. The class spec asks
`OwnW·UnitWord ≤ word`, so these products cannot overflow. -/
def h2Q3SOwnW (C : MixCert) : ℕ :=
  1+(PriceTreeReplay.decodedMenu C.g C.tree).length+C.g.sizes.length+
    ∑ b : PriceTreeReplay.MenuAction C.g C.tree,
      (1+(b.action.owners.map (fun u : ℚ => u.num.natAbs+u.den)).sum)

theorem h2Q3SOwnW_pos (C : MixCert) : 1 ≤ h2Q3SOwnW C := by
  unfold h2Q3SOwnW; omega

/-- (proved) The number of shells of the certificate is below `OwnW` (action depths are
`< |sizes|`, `hvalid`). -/
theorem h2Q3SOwnW_sizes (C : MixCert) : C.g.sizes.length < h2Q3SOwnW C := by
  unfold h2Q3SOwnW; omega

/-- (proved) The number of menu mixtures is below `OwnW`. -/
theorem h2Q3SOwnW_menu (C : MixCert) :
    (PriceTreeReplay.decodedMenu C.g C.tree).length < h2Q3SOwnW C := by
  unfold h2Q3SOwnW; omega

/-- (proved) Every owner rate of a menu action has `|num|+den < OwnW`. -/
theorem h2Q3SOwnW_bound (C : MixCert) (b : PriceTreeReplay.MenuAction C.g C.tree) (u : ℚ)
    (hu : u ∈ b.action.owners) : u.num.natAbs+u.den < h2Q3SOwnW C := by
  unfold h2Q3SOwnW
  have h1 : u.num.natAbs+u.den ≤ (b.action.owners.map (fun u : ℚ => u.num.natAbs+u.den)).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨u, hu, rfl⟩)
  have h2 : 1+(b.action.owners.map (fun u : ℚ => u.num.natAbs+u.den)).sum ≤
      ∑ b : PriceTreeReplay.MenuAction C.g C.tree,
        (1+(b.action.owners.map (fun u : ℚ => u.num.natAbs+u.den)).sum) :=
    Finset.single_le_sum (f := fun b : PriceTreeReplay.MenuAction C.g C.tree =>
      1+(b.action.owners.map (fun u : ℚ => u.num.natAbs+u.den)).sum) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ b)
  omega

/-- (proved) The actions of every menu mixture number fewer than `OwnW`. -/
theorem h2Q3SOwnW_idx (C : MixCert) (b : PriceTreeReplay.MenuAction C.g C.tree) :
    ((PriceTreeReplay.decodedMenu C.g C.tree).get b.1).length < h2Q3SOwnW C := by
  unfold h2Q3SOwnW
  have h1 : ((PriceTreeReplay.decodedMenu C.g C.tree).get b.1).length ≤
      Fintype.card (PriceTreeReplay.MenuAction C.g C.tree) := by
    rw [show Fintype.card (PriceTreeReplay.MenuAction C.g C.tree) = _ from Fintype.card_sigma]
    have := Finset.single_le_sum (f := fun a : Fin (PriceTreeReplay.decodedMenu C.g C.tree).length =>
      Fintype.card (Fin ((PriceTreeReplay.decodedMenu C.g C.tree).get a).length))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ b.1)
    simpa using this
  have h2 : Fintype.card (PriceTreeReplay.MenuAction C.g C.tree) ≤
      ∑ b : PriceTreeReplay.MenuAction C.g C.tree,
        (1+(b.action.owners.map (fun u : ℚ => u.num.natAbs+u.den)).sum) := by
    rw [Fintype.card_eq_sum_ones]
    exact Finset.sum_le_sum fun _ _ => Nat.le_add_right _ _
  omega

/-- The work of the samples stage: the unit-count table, then for every class code of every
partition and every unit, decoding and validity, the context and the unit run. -/
def h2Q3SmpWork {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (NC : ℕ) : ℕ :=
  (T+1)*(h2QSites x hp+1)*(F+1) +
    NC*∑ τ, ∑ f, ((F+1)*(((G.fam τ).U f).L+2) + (((G.fam τ).U f).n+((G.fam τ).U f).L+2)^3 +
      h2Q3SUW ((G.fam τ).U f))

/-- The cells of the samples stage: record, globals, unit-count table and `smpTab`, then per
unit the context, the consts scratch and the unit run. -/
def h2Q3SmpCells {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (NC : ℕ) : ℕ :=
  32+(T+1)*(F+1)+T*NC*F +
    NC*∑ τ, ∑ f, (h2Q3SCellsU ((G.fam τ).U f)+h2Q3SCtxW ((G.fam τ).U f).L+
      (((G.fam τ).U f).n+((G.fam τ).U f).L+8))

/-! ## Memory formats -/

/-- The cells `[a, a+l)` lie in `[lo, hi)` and are live. -/
def H2Q3SIn (live : Set ℤ) (lo hi a l : ℕ) : Prop :=
  lo ≤ a ∧ a+l ≤ hi ∧ oracleLightDenseSpan live a l

/-- The words of a unit context. -/
def h2Q3SCtxWords (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ)
    (catJ catL K tK tR : ℕ) : List ℤ :=
  [(U.n : ℤ),(U.h : ℤ),(U.L : ℤ),(A.j : ℤ),(catJ : ℤ),((U.catalog A.j).length : ℤ),(catL : ℤ),
    ((U.catalog U.L).length : ℤ),(K : ℤ),(tK : ℤ),(tR : ℤ)] ++
  List.ofFn (fun d : Fin (U.L+1) => (ρ d : ℤ)) ++ List.ofFn (fun d : Fin (U.L+1) => (A.w d : ℤ)) ++
  List.ofFn (fun d : Fin (U.L+1) => (U.sizes d.val : ℤ))

/-- A unit context at `u` with the given `K, tK, tR` slots. The context and the catalogs of
depth `j` and `L` (fixed width `L+2`, `h2Q3HistWords`) lie below `top` and are live. The
catalogs avoid the slots `[u+8, u+11)` that `consts` writes (in the driver they lie in the
globals, below the context). -/
def H2Q3SCtxRaw (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (K tK tR : ℕ)
    (mem : ℕ → ℤ) (live : Set ℤ) (u top : ℕ) : Prop :=
  ∃ catJ catL : ℕ, Seg mem u (h2Q3SCtxWords U A ρ catJ catL K tK tR) ∧
    H2Q3SIn live 0 top u (h2Q3SCtxW U.L) ∧
    Seg mem catJ ((U.catalog A.j).flatMap (h2Q3HistWords U.L)) ∧
    H2Q3SIn live 0 top catJ ((U.L+2)*(U.catalog A.j).length) ∧
    (catJ+(U.L+2)*(U.catalog A.j).length ≤ u+8 ∨ u+11 ≤ catJ) ∧
    Seg mem catL ((U.catalog U.L).flatMap (h2Q3HistWords U.L)) ∧
    H2Q3SIn live 0 top catL ((U.L+2)*(U.catalog U.L).length) ∧
    (catL+(U.L+2)*(U.catalog U.L).length ≤ u+8 ∨ u+11 ≤ catL)

/-- The full unit context: `K = rateK`, `tK`, `tR`. -/
def H2Q3SCtxAt (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (mem : ℕ → ℤ)
    (live : Set ℤ) (u top : ℕ) : Prop :=
  H2Q3SCtxRaw U A ρ (A.rateK ρ) (A.tK ρ) (A.tR ρ) mem live u top

/-- The word-table entry of `q`: prefix index (`-1` if none), the `fullPath` flag, the shell
masks. -/
def h2Q3SWiWords (U : UnitSpec) (A : UnitAct U) (q : Word U.n) : List ℤ :=
  (match A.prefixIdx q with
    | none => -1
    | some p => (p.val : ℤ)) ::
  (if (U.fullPath q).isSome then 1 else 0) ::
  List.ofFn (fun d : Fin (U.L+1) => (h2Q3Mask (U.shell q d) : ℤ))

/-- The word table at `wi`, indexed by word code, width `L+3`. -/
def H2Q3SWiAt (U : UnitSpec) (A : UnitAct U) (mem : ℕ → ℤ) (live : Set ℤ) (wi : ℕ) : Prop :=
  ∀ q : Word U.n, Seg mem (wi+h2Q3WordCode q*(U.L+3)) (h2Q3SWiWords U A q) ∧
    oracleLightDenseSpan live (wi+h2Q3WordCode q*(U.L+3)) (U.L+3)

/-- The code of a word as a memory word. -/
abbrev h2Q3SC {n : ℕ} (w : Word n) : ℤ := (h2Q3WordCode w : ℤ)

/-- **The prefix workspace** at `s` in greedy state `(S, rest)` with accepted array `acc`.
Header `[candP,|cands|,covP,|pairs|,rteP,|routes|,hitP,crP,kxP,krP,rxP,rrP,accP,|acc|]`, then:
* the candidates and the cover pairs (two codes each);
* the routes;
* per cover set the hit flag `S.any` and the count left in `rest`;
* per key cap and per route cap the counts in `S` and in `rest`;
* the accepted array `acc`, with room for `|cands|+|pairs|` words.
The blocks lie in this order and are pairwise disjoint (the increasing chain of pointers), all
in `[s, s+h2Q3SWsCells n)`: `14 + 7·5^n + 5·25^n ≤ 16+16·25^n` words. -/
def H2Q3SWsAt {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre)
    (S rest acc : List (Word U.n)) (mem : ℕ → ℤ) (live : Set ℤ) (s : ℕ) : Prop :=
  ∃ candP covP rteP hitP crP kxP krP rxP rrP accP : ℕ,
    Seg mem s [(candP : ℤ),((A.cands ρ p).length : ℤ),(covP : ℤ),((h2Q3SCovPairs A ρ p).length : ℤ),
      (rteP : ℤ),((h2Q3SRoutes A p).length : ℤ),(hitP : ℤ),(crP : ℤ),(kxP : ℤ),(krP : ℤ),
      (rxP : ℤ),(rrP : ℤ),(accP : ℤ),(acc.length : ℤ)] ∧
    H2Q3SIn live s (s+h2Q3SWsCells U.n) s 14 ∧
    s+14 ≤ candP ∧ candP+(A.cands ρ p).length ≤ covP ∧
    covP+2*(h2Q3SCovPairs A ρ p).length ≤ rteP ∧ rteP+(h2Q3SRoutes A p).length ≤ hitP ∧
    hitP+(h2Q3SCovPairs A ρ p).length ≤ crP ∧ crP+(h2Q3SCovPairs A ρ p).length ≤ kxP ∧
    kxP+5^U.n ≤ krP ∧ krP+5^U.n ≤ rxP ∧ rxP+(h2Q3SRoutes A p).length ≤ rrP ∧
    rrP+(h2Q3SRoutes A p).length ≤ accP ∧
    Seg mem candP ((A.cands ρ p).map h2Q3SC) ∧
    H2Q3SIn live (s+14) (s+h2Q3SWsCells U.n) candP (A.cands ρ p).length ∧
    Seg mem covP ((h2Q3SCovPairs A ρ p).flatMap fun qb => [h2Q3SC qb.1, h2Q3SC qb.2]) ∧
    H2Q3SIn live (s+14) (s+h2Q3SWsCells U.n) covP (2*(h2Q3SCovPairs A ρ p).length) ∧
    Seg mem rteP ((h2Q3SRoutes A p).map h2Q3SC) ∧
    H2Q3SIn live (s+14) (s+h2Q3SWsCells U.n) rteP (h2Q3SRoutes A p).length ∧
    Seg mem hitP ((h2Q3SCovPairs A ρ p).map fun qb => if S.any (h2Q3SCovSet A p qb) then 1 else 0) ∧
    H2Q3SIn live (s+14) (s+h2Q3SWsCells U.n) hitP (h2Q3SCovPairs A ρ p).length ∧
    Seg mem crP ((h2Q3SCovPairs A ρ p).map fun qb => ((rest.countP (h2Q3SCovSet A p qb) : ℕ) : ℤ)) ∧
    H2Q3SIn live (s+14) (s+h2Q3SWsCells U.n) crP (h2Q3SCovPairs A ρ p).length ∧
    Seg mem kxP ((allWords U.n).map fun k => ((S.countP (h2Q3SKeySet A ρ p k) : ℕ) : ℤ)) ∧
    H2Q3SIn live (s+14) (s+h2Q3SWsCells U.n) kxP (5^U.n) ∧
    Seg mem krP ((allWords U.n).map fun k => ((rest.countP (h2Q3SKeySet A ρ p k) : ℕ) : ℤ)) ∧
    H2Q3SIn live (s+14) (s+h2Q3SWsCells U.n) krP (5^U.n) ∧
    Seg mem rxP ((h2Q3SRoutes A p).map fun q => ((S.countP (h2Q3SRteSet A ρ p q) : ℕ) : ℤ)) ∧
    H2Q3SIn live (s+14) (s+h2Q3SWsCells U.n) rxP (h2Q3SRoutes A p).length ∧
    Seg mem rrP ((h2Q3SRoutes A p).map fun q => ((rest.countP (h2Q3SRteSet A ρ p q) : ℕ) : ℤ)) ∧
    H2Q3SIn live (s+14) (s+h2Q3SWsCells U.n) rrP (h2Q3SRoutes A p).length ∧
    Seg mem accP (acc.map h2Q3SC) ∧
    H2Q3SIn live (s+14) (s+h2Q3SWsCells U.n) accP acc.length ∧
    accP+(A.cands ρ p).length+(h2Q3SCovPairs A ρ p).length ≤ s+h2Q3SWsCells U.n

/-- Only the accepted array of the workspace at `s` (after completion). -/
def H2Q3SAccAt (n : ℕ) (acc : List (Word n)) (mem : ℕ → ℤ) (live : Set ℤ) (s : ℕ) : Prop :=
  ∃ accP : ℕ, mem (s+12) = (accP : ℤ) ∧ mem (s+13) = (acc.length : ℤ) ∧
    oracleLightDenseSpan live s 14 ∧ Seg mem accP (acc.map h2Q3SC) ∧
    H2Q3SIn live (s+14) (s+h2Q3SWsCells n) accP acc.length

/-- The output of a unit run in `[o, o')`: the base block `[ptr_p, len_p]` of every prefix at
`o+2p`, and the word codes of every list. -/
def H2Q3SOutAt {U : UnitSpec} (A : UnitAct U) (S : A.Sample) (mem : ℕ → ℤ) (live : Set ℤ)
    (o o' : ℕ) : Prop :=
  o+2*(U.catalog A.j).length ≤ o' ∧ oracleLightDenseSpan live o (2*(U.catalog A.j).length) ∧
  ∀ p : A.Pre, ∃ ptr : ℕ, Seg mem (o+2*p.val) [(ptr : ℤ),((S p).length : ℤ)] ∧
    Seg mem ptr ((S p).map h2Q3SC) ∧ H2Q3SIn live o o' ptr (S p).length

/-- **The stage globals** at `g` (built by the driver):
`[T,F,L,nmax,NC,unitTab,nTab,cat,polTab,anchor]`, with
* the unit specs `[h, sizes 0..L]` per `(τ,f)`;
* the unit sizes `n` per `(τ,f)`;
* the catalogs (`H2Q3OCatAt`);
* the policy table of `H2Q3OPolAt`.
Everything lies below `top` and is live. -/
def H2Q3SGlobAt (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G) (NC : ℕ)
    (mem : ℕ → ℤ) (live : Set ℤ) (g top : ℕ) : Prop :=
  ∃ L nmax unitTab nTab cat polTab : ℕ,
    Seg mem g [(T : ℤ),(F : ℤ),(L : ℤ),(nmax : ℤ),(NC : ℤ),(unitTab : ℤ),(nTab : ℤ),(cat : ℤ),
      (polTab : ℤ),(D.anchor : ℤ)] ∧ H2Q3SIn live 0 top g 10 ∧
    (∀ τ, (G.fam τ).L = L ∧ (G.fam τ).nmax = nmax) ∧ NC = (nmax+1)^(F*(L+1)) ∧
    (∀ (τ : Fin T) (f : Fin F), Seg mem (unitTab+(τ.val*F+f.val)*(L+2))
      ((((G.fam τ).U f).h : ℤ) :: (List.range (L+1)).map fun t => ((((G.fam τ).U f).sizes t : ℕ) : ℤ))) ∧
    H2Q3SIn live 0 top unitTab (T*F*(L+2)) ∧
    (∀ (τ : Fin T) (f : Fin F), mem (nTab+τ.val*F+f.val) = (((G.fam τ).U f).n : ℤ)) ∧
    H2Q3SIn live 0 top nTab (T*F) ∧
    H2Q3OCatAt G L mem live cat top ∧
    (∀ τ c, (G.fam τ).ValidCls D.anchor c → ∀ f : Fin F,
      Seg mem (polTab+((τ.val*NC+h2Q3ClsCode (G.fam τ) c)*F+f.val)*2)
        [((sel τ c f).1.val : ℤ),((sel τ c f).2.val : ℤ)]) ∧
    H2Q3SIn live 0 top polTab (T*NC*F*2)

/-! ## Limits -/

/-- The profile and the owner additions are at most `n` (so `ρ d + w d` and `Σ w` fit a word).
For a valid class, `ρ d ≤ shellSize d ≤ n` and `ρ d + w d ≤ shellSize d` (`unitActOf_feasible`). -/
def H2Q3SBnd (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) : Prop :=
  ∀ d : Fin (U.L+1), ρ d ≤ U.n ∧ A.w d ≤ U.n

/-- The limits of a unit-level procedure called at depth `d` that nests `dd` levels. -/
def H2Q3SUnitLim (U : UnitSpec) (lim : Limits) (d dd : ℕ) : Prop :=
  Std lim ∧ d+dd ≤ lim.depth ∧ ((h2Q3SUnitWord U.n U.L : ℕ) : ℤ) ≤ lim.word

/-! ## Linking -/

/-- Entry addresses of the samples procedures. -/
structure H2Q3SAddr where
  rank : ℕ
  wiTab : ℕ
  shaped : ℕ
  inc : ℕ
  elig : ℕ
  keyFits : ℕ
  route : ℕ
  covHat : ℕ
  capHat : ℕ
  consts : ℕ
  sets : ℕ
  greedy : ℕ
  complete : ℕ
  valid : ℕ
  ctx : ℕ
  unitRun : ℕ
  driver : ℕ

/-- A relocatable part: its library (fixed length `len`) reads callee addresses from `A`. It owns
the `m` addresses `own A i`, which sit at `base + ent i`, and it meets `Give` once its callees
meet `Need`. -/
structure H2Q3SPart (m : ℕ) (own : H2Q3SAddr → Fin m → ℕ)
    (Need Give : H2Q3SAddr → Program → Prop) where
  lib : H2Q3SAddr → Program
  len : ℕ
  hlen : ∀ A, (lib A).length = len
  ent : Fin m → ℕ
  spec : ∀ (A : H2Q3SAddr) (P : Program) (base : ℕ), (∀ i, own A i = base+ent i) →
    Installed P base (lib A) → Need A P → Give A P

/-! ## Specifications of the procedures -/

/-- (P1) `rank(n, k)`: the code of the `k`-th word of `allWords n`. Pure. -/
def H2Q3SRankSpec (c : ℕ) (A : H2Q3SAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d n k : ℕ) (μ : ℕ → ℤ) (r : Set ℤ), Std lim → d+2 ≤ lim.depth →
    (((5^(n+1) : ℕ) : ℤ) ≤ lim.word) → k < 5^n →
    IMeets lim P A.rank d [(n : ℤ),(k : ℤ)] μ r (c*(n+1))
      (fun ret μ' r' => ret = (h2Q3RankCode n k : ℤ) ∧ μ' = μ ∧ r ⊆ r')

/-- (P2a) `wiTab(u, wi)`: the word table of the unit at `wi`. Writes only `[wi, wi+5^n(L+3))`. -/
def H2Q3SWiSpec (c : ℕ) (A : H2Q3SAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (μ : ℕ → ℤ)
    (r : Set ℤ) (u top wi : ℕ), H2Q3SUnitLim U lim d 3 → H2Q3SCtxAt U Ac ρ μ r u top → H2Q3SBnd U Ac ρ →
    top ≤ wi → wi+5^U.n*(U.L+3) ≤ lim.space →
    IMeets lim P A.wiTab d [(u : ℤ),(wi : ℤ)] μ r
      (c*(5^U.n*((U.catalog U.L).length+(U.catalog Ac.j).length+1)*(U.n+1)*(U.L+2)))
      (fun _ μ' r' => SameOutside μ μ' wi (5^U.n*(U.L+3)) ∧ r ⊆ r' ∧ H2Q3SWiAt U Ac μ' r' wi)

/-- (P2b) The five unit predicates on word codes, from the context and the word table (both
below `lim.space`). Pure, time `c·(n+1)(L+2)` each:
* `shaped(u,wi,p,ω)`: `ShapedW ρ p ω`;
* `inc(u,wi,q,b)`: `Inc ρ q b`;
* `elig(u,wi,p,q,b,ω)`: `Eligible p q (rawKey p b).1 ω`;
* `keyFits(u,wi,p,ω,k)`: `KeyFits ρ p ω (k, canonKey ρ)`;
* `route(u,wi,p,q,ω)`: `RouteOK ρ p q ω`. -/
def H2Q3SPredSpec (c : ℕ) (A : H2Q3SAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (μ : ℕ → ℤ)
    (r : Set ℤ) (u top wi : ℕ), H2Q3SUnitLim U lim d 2 → H2Q3SCtxAt U Ac ρ μ r u top → H2Q3SBnd U Ac ρ →
    H2Q3SWiAt U Ac μ r wi → top ≤ wi → wi+5^U.n*(U.L+3) ≤ lim.space →
    (∀ (p : Ac.Pre) (ω : Word U.n),
      IMeets lim P A.shaped d [(u : ℤ),(wi : ℤ),(p.val : ℤ),h2Q3SC ω] μ r (c*((U.n+1)*(U.L+2)))
        (fun ret μ' r' => ret = (if Ac.ShapedW ρ p ω then 1 else 0) ∧ μ' = μ ∧ r ⊆ r')) ∧
    (∀ q b : Word U.n,
      IMeets lim P A.inc d [(u : ℤ),(wi : ℤ),h2Q3SC q,h2Q3SC b] μ r (c*((U.n+1)*(U.L+2)))
        (fun ret μ' r' => ret = (if U.Inc ρ q b then 1 else 0) ∧ μ' = μ ∧ r ⊆ r')) ∧
    (∀ (p : Ac.Pre) (q b ω : Word U.n),
      IMeets lim P A.elig d [(u : ℤ),(wi : ℤ),(p.val : ℤ),h2Q3SC q,h2Q3SC b,h2Q3SC ω] μ r
        (c*((U.n+1)*(U.L+2)))
        (fun ret μ' r' => ret = (if Ac.Eligible p q (Ac.rawKey p b).1 ω then 1 else 0) ∧ μ' = μ ∧
          r ⊆ r')) ∧
    (∀ (p : Ac.Pre) (ω k : Word U.n),
      IMeets lim P A.keyFits d [(u : ℤ),(wi : ℤ),(p.val : ℤ),h2Q3SC ω,h2Q3SC k] μ r
        (c*((U.n+1)*(U.L+2)))
        (fun ret μ' r' => ret = (if Ac.KeyFits ρ p ω (k, Ac.canonKey ρ) then 1 else 0) ∧ μ' = μ ∧
          r ⊆ r')) ∧
    (∀ (p : Ac.Pre) (q ω : Word U.n),
      IMeets lim P A.route d [(u : ℤ),(wi : ℤ),(p.val : ℤ),h2Q3SC q,h2Q3SC ω] μ r
        (c*((U.n+1)*(U.L+2)))
        (fun ret μ' r' => ret = (if Ac.RouteOK ρ p q ω then 1 else 0) ∧ μ' = μ ∧ r ⊆ r'))

/-- (P3) The fixed-point terms. Pure, time `c·(u+1)·(b+1)`:
* `covHat(K,b,u)`: `u` steps `mulUp v (K-1) K`, each a shift-subtract division with quotient
  `< 2^(b+1)`, so `O(b)` steps (the word hypothesis covers `K·2^(b+1)`);
* `capHat(K,b,X,u,t)`: `powF` the same way, then a shift by `min(t-(X+e), b+2)`. When
  `t ≥ X+e+b+2` the shifted float is `1`, so no `2^t` is formed.
A clock independent of `b` is impossible: `covHat K b 0 = 2^b`. -/
def H2Q3SNumSpec (c : ℕ) (A : H2Q3SAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d K b u : ℕ) (μ : ℕ → ℤ) (r : Set ℤ), Std lim → d+2 ≤ lim.depth → 1 ≤ K →
    (((2^(b+3)*(K+2)+u : ℕ) : ℤ) ≤ lim.word) →
    IMeets lim P A.covHat d [(K : ℤ),(b : ℤ),(u : ℤ)] μ r (c*((u+1)*(b+1)))
      (fun ret μ' r' => ret = (Greedy.covHat K b u : ℤ) ∧ μ' = μ ∧ r ⊆ r') ∧
    ∀ X t : ℕ, (((X+t : ℕ) : ℤ) ≤ lim.word) →
      IMeets lim P A.capHat d [(K : ℤ),(b : ℤ),(X : ℤ),(u : ℤ),(t : ℤ)] μ r (c*((u+1)*(b+1)))
        (fun ret μ' r' => ret = (Greedy.capHat K b X u t : ℤ) ∧ μ' = μ ∧ r ⊆ r')

/-- (P3b) `consts(u, sc)`: writes `K = rateK`, `tK` and `tR` into the context slots
`u+8..u+10`, from `n, L, j, ρ, w, sizes` (binomials, powers). It needs `ρ d ≤ n`, which holds for
valid classes. Writes only those slots and the scratch `[sc, sc+n+L+8)`. -/
def H2Q3SConstSpec (c : ℕ) (A : H2Q3SAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (μ : ℕ → ℤ)
    (r : Set ℤ) (u top sc K tK tR : ℕ), H2Q3SUnitLim U lim d 3 →
    H2Q3SCtxRaw U Ac ρ K tK tR μ r u top → H2Q3SBnd U Ac ρ → top ≤ sc →
    sc+(U.n+U.L+8) ≤ lim.space →
    IMeets lim P A.consts d [(u : ℤ),(sc : ℤ)] μ r (c*(U.n+U.L+2)^3)
      (fun _ μ' r' => SameOn (fun z => (z < u+8 ∨ u+11 ≤ z) ∧ (z < sc ∨ sc+(U.n+U.L+8) ≤ z)) μ μ' ∧
        r ⊆ r' ∧ H2Q3SCtxAt U Ac ρ μ' r' u top)

/-- (P4) `sets(u, wi, p, s)`: the workspace of prefix `p` at state `S = []`, `rest = cands`,
`acc = []`. Writes only `[s, s+h2Q3SWsCells n)`. Calls `rank` and the predicates. -/
def H2Q3SSetsSpec (c : ℕ) (A : H2Q3SAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (μ : ℕ → ℤ)
    (r : Set ℤ) (u top wi s : ℕ) (p : Ac.Pre), H2Q3SUnitLim U lim d 3 →
    H2Q3SCtxAt U Ac ρ μ r u top → H2Q3SBnd U Ac ρ → H2Q3SWiAt U Ac μ r wi → top ≤ wi →
    wi+5^U.n*(U.L+3) ≤ s → s+h2Q3SWsCells U.n ≤ lim.space →
    IMeets lim P A.sets d [(u : ℤ),(wi : ℤ),(p.val : ℤ),(s : ℤ)] μ r
      (c*((U.n+1)*(U.L+2)*125^U.n))
      (fun _ μ' r' => SameOutside μ μ' s (h2Q3SWsCells U.n) ∧ r ⊆ r' ∧
        H2Q3SWsAt Ac ρ p [] (Ac.cands ρ p) [] μ' r' s)

/-- (P5) `greedy(u, wi, p, s)`: the fixed-point pass. From the start state, the workspace ends in
state `S = R`, `rest = []` with `acc = R.reverse`, where
`R = runFix (rateK ρ) (fixBits U) (coverList ρ p) (capList ρ p) [] (cands ρ p)`. The decision is
the delta test `runFix_delta_iff` (only the sets containing the candidate) on the counters.
Writes only the workspace. Calls the predicates and the fixed-point terms, the latter at
`b = fixBits U = 10n+6` (hence the factor `(n+1)²`). -/
def H2Q3SGreedySpec (c : ℕ) (A : H2Q3SAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (μ : ℕ → ℤ)
    (r : Set ℤ) (u top wi s : ℕ) (p : Ac.Pre), H2Q3SUnitLim U lim d 3 →
    H2Q3SCtxAt U Ac ρ μ r u top → H2Q3SBnd U Ac ρ → H2Q3SWiAt U Ac μ r wi → top ≤ wi →
    wi+5^U.n*(U.L+3) ≤ s → s+h2Q3SWsCells U.n ≤ lim.space →
    H2Q3SWsAt Ac ρ p [] (Ac.cands ρ p) [] μ r s →
    IMeets lim P A.greedy d [(u : ℤ),(wi : ℤ),(p.val : ℤ),(s : ℤ)] μ r
      (c*((U.n+1)^2*(U.L+2)*625^U.n))
      (fun _ μ' r' => SameOutside μ μ' s (h2Q3SWsCells U.n) ∧ r ⊆ r' ∧
        let R := Greedy.runFix (Ac.rateK ρ) (fixBits U) (Ac.coverList ρ p) (Ac.capList ρ p) []
          (Ac.cands ρ p)
        H2Q3SWsAt Ac ρ p R [] R.reverse μ' r' s)

/-- (P6) `complete(u, wi, p, s)`: cover completion. From state `S` (`rest = []`, `acc = S.reverse`,
`|S| ≤ |cands|`), the accepted array becomes `(complete (coverList ρ p) (cands ρ p) S).reverse`.
Writes only the workspace. Calls the predicates. -/
def H2Q3SCompleteSpec (c : ℕ) (A : H2Q3SAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (μ : ℕ → ℤ)
    (r : Set ℤ) (u top wi s : ℕ) (p : Ac.Pre) (S : List (Word U.n)), H2Q3SUnitLim U lim d 3 →
    H2Q3SCtxAt U Ac ρ μ r u top → H2Q3SBnd U Ac ρ → H2Q3SWiAt U Ac μ r wi → top ≤ wi →
    wi+5^U.n*(U.L+3) ≤ s → s+h2Q3SWsCells U.n ≤ lim.space →
    S.length ≤ (Ac.cands ρ p).length → H2Q3SWsAt Ac ρ p S [] S.reverse μ r s →
    IMeets lim P A.complete d [(u : ℤ),(wi : ℤ),(p.val : ℤ),(s : ℤ)] μ r
      (c*((U.n+1)*(U.L+2)*125^U.n))
      (fun _ μ' r' => SameOutside μ μ' s (h2Q3SWsCells U.n) ∧ r ⊆ r' ∧
        H2Q3SAccAt U.n (Greedy.complete (Ac.coverList ρ p) (Ac.cands ρ p) S).reverse μ' r' s)

/-- (P7a) Class procedures on the globals at `g`:
* `valid(g,τ,code)`: is the class `h2Q3ClsOf code` valid? Pure, time `c·(F+1)(L+2)`.
* `ctx(g,τ,code,f,u,sc)`, for a valid code: the full context of unit `f` at `u`. This covers
  `j = min depth L` and `w` of the menu action from `polTab` (a menu table compiled from `C`),
  the catalog pointers from `cat`, and `consts`. Writes only `[u, u+ctxW)` and `[sc, sc+n+L+8)`.
  Time `c·((F+1)(L+2)+(n+L+2)^3)`. The owner rates of `C` have `|num|+den < h2Q3SOwnW C`
  (`h2Q3SOwnW_bound`), and the spec assumes `OwnW·UnitWord ≤ word`.
Both procedures read the class digits `h2Q3ClsOf code f d` from the driver's odometer at `dg`
(`F(L+1)` live cells below `top`): `Expr` has no division, so the digits of `code` cannot be
decoded within the clock. `code` itself is still passed, for the `polTab` index. -/
def H2Q3SClassSpec (C : MixCert) (c : ℕ) (A : H2Q3SAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (hc : D.AnchorsCapped) {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G) (NC : ℕ)
    (μ : ℕ → ℤ) (r : Set ℤ) (g top : ℕ) (τ : Fin T) (code dg : ℕ),
    H2Q3SGlobAt C G sel NC μ r g top → top ≤ lim.space → code < NC →
    (∀ (f : Fin F) (d : Fin ((G.fam τ).L+1)),
      μ (dg+f.val*((G.fam τ).L+1)+d.val) = ((h2Q3ClsOf (G.fam τ) code f d : ℕ) : ℤ)) →
    H2Q3SIn r 0 top dg (F*((G.fam τ).L+1)) → Std lim → d+4 ≤ lim.depth →
    ((h2Q3SUnitWord (h2QSites x hp) (G.fam τ).L : ℕ) : ℤ) ≤ lim.word →
    ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) (G.fam τ).L : ℕ) : ℤ) ≤ lim.word →
    (∀ f, ((G.fam τ).U f).n ≤ h2QSites x hp) →
    ((∑ f : Fin F, (((G.fam τ).U f).n+1) : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.valid d [(g : ℤ),(τ.val : ℤ),(code : ℤ),(dg : ℤ)] μ r (c*((F+1)*((G.fam τ).L+2)))
      (fun ret μ' r' => (ret = 1 ↔ (G.fam τ).ValidCls D.anchor (h2Q3ClsOf (G.fam τ) code)) ∧
        (ret = 0 ∨ ret = 1) ∧ μ' = μ ∧ r ⊆ r') ∧
    ((G.fam τ).ValidCls D.anchor (h2Q3ClsOf (G.fam τ) code) →
      ∀ (f : Fin F) (u sc : ℕ), top ≤ u → u+h2Q3SCtxW (G.fam τ).L ≤ sc →
        sc+(((G.fam τ).U f).n+((G.fam τ).U f).L+8) ≤ lim.space →
        IMeets lim P A.ctx d [(g : ℤ),(τ.val : ℤ),(code : ℤ),(f.val : ℤ),(u : ℤ),(sc : ℤ),(dg : ℤ)] μ r
          (c*((F+1)*((G.fam τ).L+2)+(((G.fam τ).U f).n+((G.fam τ).U f).L+2)^3))
          (fun _ μ' r' =>
            SameOn (fun z => (z < u ∨ u+h2Q3SCtxW (G.fam τ).L ≤ z) ∧
              (z < sc ∨ sc+(((G.fam τ).U f).n+((G.fam τ).U f).L+8) ≤ z)) μ μ' ∧ r ⊆ r' ∧
            H2Q3SCtxAt ((G.fam τ).U f) ((G.fam τ).uact (selPolicy C (sel τ)) (h2Q3ClsOf (G.fam τ) code) f)
              ((G.fam τ).clsρ (h2Q3ClsOf (G.fam τ) code) f) μ' r' u (u+h2Q3SCtxW (G.fam τ).L) ∧
            H2Q3SBnd ((G.fam τ).U f) ((G.fam τ).uact (selPolicy C (sel τ)) (h2Q3ClsOf (G.fam τ) code) f)
              ((G.fam τ).clsρ (h2Q3ClsOf (G.fam τ) code) f)))

/-- (P7b) `unitRun(u, o)`: for every prefix `p < |cat j|`, `sets`, `greedy` and `complete` in a
workspace, then the accepted array reversed into the output. The word table and workspaces lie
above the outputs, inside `[o, o+h2Q3SCellsU U)`. Returns `o'`, the end of the outputs, so
the outputs are `(smpFix ρ p).map code` in `[o, o')`. -/
def H2Q3SUnitRunSpec (c : ℕ) (A : H2Q3SAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (μ : ℕ → ℤ)
    (r : Set ℤ) (u top o : ℕ), H2Q3SUnitLim U lim d 4 → H2Q3SCtxAt U Ac ρ μ r u top → H2Q3SBnd U Ac ρ →
    top ≤ o → o+h2Q3SCellsU U ≤ lim.space →
    IMeets lim P A.unitRun d [(u : ℤ),(o : ℤ)] μ r (c*h2Q3SUW U)
      (fun ret μ' r' => ∃ o' : ℕ, ret = (o' : ℤ) ∧ o' ≤ o+h2Q3SCellsU U ∧
        SameOutside μ μ' o (h2Q3SCellsU U) ∧ r ⊆ r' ∧ H2Q3SOutAt Ac (Ac.smpFix ρ) μ' r' o o')

/-- (P7c) **The stage body** at `driver`, on the destructured precondition of `H2Q3OPol`:
1. the globals (unit counts `n` from the partition rows);
2. for every `τ` and class code `< NC`, `valid`; for a valid code and every unit, `ctx` and
   `unitRun`, and the base pointer is written into `smpTab`; for an invalid code, `0`;
3. the record `[fr',rd,cat,sh,pre,pol,smpT]` at `r'`, above all tables.
Cells below `fr` are unchanged. The inherited facts move to the new record (`H2ADictedAt'` and the
catalog/shell/policy formats only read cells below `r`: `FrontierH2_Q3_DictFrames`). Time
`c·(h2Q3SmpWork+1)`. -/
def H2Q3SDriverSpec (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3SAddr)
    (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ) (rd frd cat sh pre pol L nmax NC : ℕ)
    (D : H2ADict x hp) (hc : D.AnchorsCapped) (F T : ℕ) (G : H2MGeom D hc F T) (sel : Sel C G)
    (entC : ∀ τ, (G.fam τ).Cls → ℕ),
    Seg mem r [(fr : ℤ),(rd : ℤ),(cat : ℤ),(sh : ℤ),(pre : ℤ),(pol : ℤ)] →
    oracleLightDenseSpan live r 6 → r+6 ≤ fr →
    H2Q3OBase C Q ps D hc G lim hn source plan b hb mem live L nmax rd frd cat sh pre r →
    H2Q3OPolAt C G sel entC mem live NC pol r → NC = (nmax+1)^(F*(L+1)) →
    Std lim → d+6 ≤ lim.depth → fr+h2Q3SmpCells G NC ≤ lim.space →
    (0 < T → ((h2Q3SUnitWord (h2QSites x hp) L : ℕ) : ℤ) ≤ lim.word) →
    (0 < T → ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) L : ℕ) : ℤ) ≤ lim.word) →
    ∃ body, P[A.driver]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' fr' smpT : ℕ),
        t ≤ c*(h2Q3SmpWork G NC+1) ∧
        OracleNativeInitializedExec lim P d body ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)],mem⟩ out t
          live live' ∧
        out.loc 0 = (r' : ℤ) ∧ fr ≤ r' ∧ fr' = r'+7 ∧ fr' ≤ fr+h2Q3SmpCells G NC ∧
        out.mem r' = (fr' : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < fr, out.mem z = mem z) ∧
        Seg out.mem r' [(fr' : ℤ),(rd : ℤ),(cat : ℤ),(sh : ℤ),(pre : ℤ),(pol : ℤ),(smpT : ℤ)] ∧
        oracleLightDenseSpan live' r' 7 ∧
        H2Q3OBase C Q ps D hc G lim hn source plan b hb out.mem live' L nmax rd frd cat sh pre r' ∧
        H2Q3OPolAt C G sel entC out.mem live' NC pol r' ∧
        H2Q3OSmpAt C G sel (h2Q3Smp C G sel) out.mem live' NC smpT r'

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargFmt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `marg`: formats and procedure specifications of `fill`

The fill stage (`frontierH2Q3M_fill`, `H2Q3ORoutes → H2Q3MVals`) is one linked library of
relocatable parts (`H2Q3MPart`, the pattern of the samples kit). The procedures and their
callees:

| part | procedure(s) | calls | size |
|---|---|---|---|
| reused P3b | `consts` (samples `H2Q3SConstSpec`) | – | (samples) |
| reused P7a | `valid`, `ctx` (samples `H2Q3SClassSpec`) | `consts` | (samples) |
| M1 | `glob(r₀, g)`: the samples globals `H2Q3SGlobAt` from the routes record | – | S |
| M2 | `bases(r₀, τ, bw)`: unit word codes of every bank row | – | M |
| M3 | `bidx(us, F, bw, bi, count, ws)`: padded class index of every bank row, or `-1` | – | M |
| M4 | `keyTab(u, sb, kt, ws)`: one unit's direct-address slot table | – | L |
| M5 | `umap(u, kt, um, ws)`: one unit's map `profile word × prefix ↦ slot` | – | M |
| M6 | `agg(bi, count, cb, st, xa, nin)`: one bank column into the padded array | – | S |
| M7 | `kpass(...)`: one unit's Kronecker step on a mixed-radix array | – | M |
| M8 | `kron(...)`: all units in increasing-ratio order, ping-pong buffers | `kpass` | M |
| M9 | `copy(...)`: one record's values for one column | – | M |
| M10 | `run(...)`: one class run of records | `bases, bidx, keyTab, umap, agg, kron, copy` | L |
| M11 | `driver`: the stage body (globals, class odometer, runs, record) | `glob, valid, ctx, run` | M |

Math parts (in `FrontierH2_Q3_MargParts`): the value lemma `h2Q3M_value` (Kronecker sums are
the owner values), the regular-set cost `h2Q3M_cost`, the every-input caps `h2Q3M_caps`.

The unit-level procedures are generic in `(U, A, ρ, S)` and read the samples unit context
`H2Q3SCtxAt` (built by the reused `ctx`). The array procedures (`agg`, `kpass`, `kron`, `copy`)
are generic in plain memory tables.

**Algorithm of a class run** `(τ, c)` (records `s ∈ [s₀, s₁)`, sorted class-first by
`H2Q3ORoutesAt'`). Early returns (all values `0`): `cols = 0`, `count = 0`, or the padded
volume `in = Π_f din_f = 0` (then no copied base exists: the value lemma). Otherwise `bases`,
`bidx`, per unit `keyTab` and `umap`; then for every tag of the run and every column: `agg`,
`kron`, and `copy` for the run's records with that tag.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-! ## The objects of the marg stages -/

/-- The objects of `H2Q3ORoutes`, with the witnesses of `H2Q3ORoutesAt`, the record position `r₀`
and its frontier `fr₀`. -/
structure H2Q3MObj (C : MixCert) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : Type 1 where
  D : H2ADict x hp
  hc : D.AnchorsCapped
  F : ℕ
  T : ℕ
  G : H2MGeom D hc F T
  sel : Sel C G
  entC : ∀ τ, (G.fam τ).Cls → ℕ
  smp : SmpAll C G sel
  hreq : ∀ z, D.request z < D.tags
  L : ℕ
  nmax : ℕ
  NC : ℕ
  rd : ℕ
  frd : ℕ
  cat : ℕ
  sh : ℕ
  pre : ℕ
  pol : ℕ
  smpT : ℕ
  ng : ℕ
  grp : ℕ
  rOff : ℕ
  aOff : ℕ
  gs : Fin ng → Fin (h2Q3Owner C G sel smp hreq entC).groups
  slot : ∀ g, (h2Q3Owner C G sel smp hreq entC).K g ≃ Fin ((h2Q3Owner C G sel smp hreq entC).keys g)
  descPtr : Fin ng → ℕ
  keyPtr : Fin ng → ℕ
  rl : Fin (h2QReqs x hp) → List (Fin ng)
  sk : Fin (h2QReqs x hp) → Fin ng → List ℕ
  rPtr : Fin (h2QReqs x hp) → ℕ
  aPtr : Fin (h2QReqs x hp) → ℕ
  r₀ : ℕ
  fr₀ : ℕ

namespace H2Q3MObj

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)

/-- The explicit owner. -/
abbrev O : H2MOwner o.D := h2Q3Owner C o.G o.sel o.smp o.hreq o.entC

/-- The `H2Q3ORoutes` record of the objects at `r₀`. -/
def Rec (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) (lim : Limits)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ) : Prop :=
  Seg mem o.r₀ [(o.fr₀ : ℤ),(o.rd : ℤ),(o.cat : ℤ),(o.sh : ℤ),(o.pre : ℤ),(o.pol : ℤ),(o.smpT : ℤ),
    (o.ng : ℤ),(o.grp : ℤ),(o.rOff : ℤ),(o.aOff : ℤ)] ∧
  oracleLightDenseSpan live o.r₀ 11 ∧ o.r₀+11 ≤ o.fr₀ ∧
  H2Q3OBase C Q ps o.D o.hc o.G lim hn source plan b hb mem live o.L o.nmax o.rd o.frd o.cat o.sh
    o.pre o.r₀ ∧
  H2Q3OPolAt C o.G o.sel o.entC mem live o.NC o.pol o.r₀ ∧ H2Q3OPolGood C Nb M ε o.G o.sel o.entC ∧
  H2Q3OSmpAt C o.G o.sel o.smp mem live o.NC o.smpT o.r₀ ∧ H2Q3OSmpGood C Nb o.G o.sel o.smp ∧
  H2Q3ORoutesAt' C o.hc o.G o.sel o.smp o.O o.gs o.slot o.descPtr o.keyPtr o.rl o.sk o.rPtr o.aPtr mem
    live o.grp o.rOff o.aOff o.r₀ ∧
  o.NC = (o.nmax+1)^(o.F*(o.L+1))

end H2Q3MObj

/-! ## Stage predicates -/

open Classical in
/-- After `fill`: record `[fr, r₀, grp']`. Per routed record `s`, at `grp'+4s`,
`[tag, entry, keys, valPtr]` of the group `gs s`, and at `valPtr` the compressed operand
`keys × cols` (the value conjunct of `H2MTabsAt'`, for the slots of `H2Q3ORoutesAt'`). The
operand volume is at most `polyBound h2Q3VolK h2Q3VolK [n]` on every input (from the stage's cells). -/
def H2Q3MVals (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) :
    H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (o : H2Q3MObj C x hp) (grp' : ℕ) (valPtr : Fin o.ng → ℕ),
    o.Rec Q Nb M ε ps lim hn source plan b hb mem live ∧ o.fr₀ ≤ r ∧
    Seg mem r [(fr : ℤ),(o.r₀ : ℤ),(grp' : ℤ)] ∧ oracleLightDenseSpan live r 3 ∧ r+3 ≤ fr ∧
    H2Q3SIn live 0 r grp' (4*o.ng) ∧
    (∑ s, o.O.keys (o.gs s)*o.D.cols) ≤ polyBound h2Q3VolK h2Q3VolK [x.n] ∧
    ∀ s, Seg mem (grp'+4*s.val) [(o.O.tag (o.gs s) : ℤ),(o.O.entry (o.gs s) : ℤ),
        (o.O.keys (o.gs s) : ℤ),(valPtr s : ℤ)] ∧
      H2Q3SIn live 0 r (valPtr s) (o.O.keys (o.gs s)*o.D.cols) ∧
      ∀ (k : o.O.K (o.gs s)) (c : Fin o.D.cols),
        mem (valPtr s+(o.slot (o.gs s) k).val*o.D.cols+c.val) =
          alignedCompressedOwnerValue o.O.copied o.O.key
            (fun β => mem (o.D.cell (o.O.tag (o.gs s)) (o.D.rank β).val c.val)) (o.gs s) k

/-! ## Mathematical objects of the marginal pass -/

/-- The profile words of a unit: private count `h − Σ_d ρ_d`, in `allWords` order. -/
def h2Q3MProf (U : UnitSpec) (ρ : Fin (U.L+1) → ℕ) : List (Word U.n) :=
  (allWords U.n).filter fun w => (privSet w).card+∑ d, ρ d = U.h

open Classical in
/-- The output slots of a unit: pairs `(p, code γ)` of a prefix and an outside word that fits a
sampled word of `p` (with the canonical erased counts), prefix-major, `allWords` order. -/
def h2Q3MSlots (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) :
    List (ℕ × ℕ) :=
  (List.finRange (U.catalog A.j).length).flatMap fun p =>
    ((allWords U.n).filter fun γ => ∃ ω ∈ S p, A.KeyFits ρ p ω (γ, A.canonKey ρ)).map
      fun γ => (p.val, h2Q3WordCode γ)

open Classical in
/-- The slot of word `w` in the table of prefix `p`, or `-1`. -/
def h2Q3MMap (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) (w : Word U.n)
    (p : A.Pre) : ℤ :=
  if ∃ ω ∈ S p, A.KeyFits ρ p ω (A.rawKey p w) then
    (((h2Q3MSlots U A ρ S).idxOf (p.val, h2Q3WordCode (A.rawKey p w).1) : ℕ) : ℤ)
  else -1

/-- The 0/1 unit matrix: `#{p | map (prof i) p = j}` (at most one prefix per slot). -/
def h2Q3MMat (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) (j i : ℕ) : ℕ :=
  ((List.finRange (U.catalog A.j).length).filter fun p =>
    h2Q3MMap U A ρ S ((h2Q3MProf U ρ).getD i fun _ => none) p = (j : ℤ)).length

/-- Mixed radix (unit `0` fastest). -/
def h2Q3MRad {F : ℕ} (dims i : Fin F → ℕ) : ℕ :=
  ∑ f, i f*∏ f' ∈ Finset.univ.filter (fun f' => f' < f), dims f'

/-- The index box of `dims`. -/
abbrev h2Q3MBox {F : ℕ} (dims : Fin F → ℕ) : Finset (Fin F → ℕ) :=
  Fintype.piFinset fun f => Finset.range (dims f)

/-- Dimensions after transforming the units of `S`. -/
def h2Q3MDims {F : ℕ} (din dout : Fin F → ℕ) (S : Finset (Fin F)) : Fin F → ℕ :=
  fun f => if f ∈ S then dout f else din f

/-- The partial Kronecker product: units in `S` transformed by `A f`. -/
def h2Q3MKr {F : ℕ} (din : Fin F → ℕ) (A : Fin F → ℕ → ℕ → ℕ) (S : Finset (Fin F))
    (x : (Fin F → ℕ) → ℤ) (k : Fin F → ℕ) : ℤ :=
  ∑ i ∈ h2Q3MBox din, if ∀ f ∉ S, i f = k f then (∏ f ∈ S, (A f (k f) (i f) : ℤ))*x i else 0

/-- A mixed-radix array at `a`: `mem (a + rad dims k) = z k` on the box. -/
def H2Q3MArr {F : ℕ} (dims : Fin F → ℕ) (z : (Fin F → ℕ) → ℤ) (mem : ℕ → ℤ) (a : ℕ) : Prop :=
  ∀ k ∈ h2Q3MBox dims, mem (a+h2Q3MRad dims k) = z k

/-- The scratch cells of one unit (binomial and power tables, digit and odometer arrays) used
by `bidx`, `keyTab` and `umap`; the callee may overwrite them freely. -/
def h2Q3MScr (n L : ℕ) : ℕ := (n+2)^2+4*(n+L+4)+16

/-! ## Per class quantities (for a family `fam`) -/

section Cls

variable {F : ℕ} (fam : Mix.UnitFam F) (pol : fam.Policy) (smp : fam.Smp pol) (c : fam.Cls)

/-- Padded input dimensions. -/
def h2Q3MDin : Fin F → ℕ := fun f => (h2Q3MProf (fam.U f) (fam.clsρ c f)).length

/-- Output dimensions. -/
def h2Q3MDout : Fin F → ℕ := fun f =>
  (h2Q3MSlots (fam.U f) (fam.uact pol c f) (fam.clsρ c f) (smp c f)).length

/-- The unit matrices of the class. -/
def h2Q3MMats : Fin F → ℕ → ℕ → ℕ := fun f =>
  h2Q3MMat (fam.U f) (fam.uact pol c f) (fam.clsρ c f) (smp c f)

open Classical in
/-- The padded index of a base with unit words `w`, or `-1` (not of the class profile). -/
def h2Q3MBIdx (w : fam.UW) : ℤ :=
  if ∀ f, w f ∈ h2Q3MProf (fam.U f) (fam.clsρ c f) then
    (h2Q3MRad (h2Q3MDin fam c) (fun f => (h2Q3MProf (fam.U f) (fam.clsρ c f)).idxOf (w f)) : ℤ)
  else -1

/-- The workspace of a class run: base words and indices, unit contexts and scratch, digits,
key and map tables, the unit scratch (`h2Q3MScr`), the `bases` scratch (`Σ_f n_f = sites` cells, after
the bases table), and two ping-pong buffers of `max(in,out)` (sorted order). -/
def h2Q3MWs (count : ℕ) : ℕ :=
  count*(F+1)+(∑ f, (fam.U f).n)+F*(fam.L+1)+∑ f, (h2Q3SCtxW fam.L+((fam.U f).n+(fam.U f).L+8)+8+
    ((fam.U f).catalog (fam.uact pol c f).j).length*(5^(fam.U f).n+h2Q3MDin fam c f)+
    h2Q3MScr (fam.U f).n fam.L)+
  2*max (∏ f, h2Q3MDin fam c f) (∏ f, h2Q3MDout fam pol smp c f)+16

end Cls

open Classical in
/-- The per-class factor of `h2Q3MargWork` (without `tags·cols`). -/
def h2Q3MClassW (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G) (smp : SmpAll C G sel)
    (τ : Fin T) (c : (G.fam τ).Cls) : ℕ :=
  ((h2Q3MargCat (G.fam τ) (selPolicy C (sel τ)) c+1)*
    max (h2Q3MargIn (G.fam τ) c) (h2Q3MargOut (G.fam τ) (selPolicy C (sel τ)) (smp τ) c)+D.count)*
    h2Q3MargW (G.fam τ) (h2QSites x hp)

open Classical in
/-- The fill work: the marg work (times `(L+2)^3` for the per-unit contexts), the records, the
class odometer, the globals, and the samples work (`keyTab` reads the sample lists of a class,
`Σ_f h2Q3SUW` per class; the odometer visits at most `NC` classes per `τ`). -/
def h2Q3MFillWork (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G) (smp : SmpAll C G sel)
    (O : H2MOwner D) (L ng NC : ℕ) : ℕ :=
  (L+2)^3*h2Q3MargWork C G sel smp O+ng+T*NC*(F*(L+1)+1)+T*(h2QSites x hp+F+1)+1+h2Q3SmpWork G NC

open Classical in
/-- The fill cells: the record, the group records, the value tables of all groups, the globals,
and the largest class workspace (plus the `F` unit contexts and the `F(L+1)` odometer digits
below it). -/
def h2Q3MFillCells {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (C : MixCert) (sel : Sel C G)
    (smp : SmpAll C G sel) (O : H2MOwner D) (ng : ℕ) : ℕ :=
  3+4*ng+(∑ g, O.keys g)*D.cols+(10+T*F)+
    Finset.univ.sup fun τ : Fin T => Finset.univ.sup fun c : (G.fam τ).Cls =>
      (h2Q3MWs (G.fam τ) (selPolicy C (sel τ)) (smp τ) c D.count+F*h2Q3SCtxW (G.fam τ).L+
        F*((G.fam τ).L+1))

/-! ## Linking -/

/-- Entry addresses of the fill procedures (`consts`, `valid`, `ctx` are the reused samples
procedures). -/
structure H2Q3MAddr where
  consts : ℕ
  valid : ℕ
  ctx : ℕ
  glob : ℕ
  bases : ℕ
  bidx : ℕ
  keyTab : ℕ
  umap : ℕ
  agg : ℕ
  kpass : ℕ
  kron : ℕ
  copy : ℕ
  run : ℕ
  driver : ℕ

/-- The samples addresses of the reused procedures. -/
def H2Q3MAddr.toS (A : H2Q3MAddr) : H2Q3SAddr where
  rank := 0
  wiTab := 0
  shaped := 0
  inc := 0
  elig := 0
  keyFits := 0
  route := 0
  covHat := 0
  capHat := 0
  consts := A.consts
  sets := 0
  greedy := 0
  complete := 0
  valid := A.valid
  ctx := A.ctx
  unitRun := 0
  driver := 0

/-- A relocatable part of the fill library (as `H2Q3SPart`). -/
structure H2Q3MPart (m : ℕ) (own : H2Q3MAddr → Fin m → ℕ)
    (Need Give : H2Q3MAddr → Program → Prop) where
  lib : H2Q3MAddr → Program
  len : ℕ
  hlen : ∀ A, (lib A).length = len
  ent : Fin m → ℕ
  spec : ∀ (A : H2Q3MAddr) (P : Program) (base : ℕ), (∀ i, own A i = base+ent i) →
    Installed P base (lib A) → Need A P → Give A P

/-- (proved) A samples part as a fill part, at the samples addresses `A.toS`. -/
def H2Q3SPart.toM {m : ℕ} {own : H2Q3SAddr → Fin m → ℕ} {Need Give : H2Q3SAddr → Program → Prop}
    (X : H2Q3SPart m own Need Give) : H2Q3MPart m (fun A => own A.toS) (fun A => Need A.toS)
      (fun A => Give A.toS) where
  lib A := X.lib A.toS
  len := X.len
  hlen A := X.hlen A.toS
  ent := X.ent
  spec A P base h hI hN := X.spec A.toS P base h hI hN

/-! ## The environment -/

/-- The read-only inputs of every fill procedure: the routes record of `o` at `o.r₀` (all
below `o.fr₀`). Procedures write only at or above `o.fr₀`, so the environment persists. -/
def H2Q3MEnv (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) : Prop :=
  ∃ (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length),
    o.Rec Q Nb M ε ps lim hn source plan b hb mem live

/-- The unit contexts of class `c` at `us + f·ctxW` (built by the reused `ctx`). -/
def H2Q3MUnits {F : ℕ} (fam : Mix.UnitFam F) (pol : fam.Policy) (c : fam.Cls) (mem : ℕ → ℤ)
    (live : Set ℤ) (us top : ℕ) : Prop :=
  ∀ f, H2Q3SCtxAt (fam.U f) (fam.uact pol c f) (fam.clsρ c f) mem live
      (us+f.val*h2Q3SCtxW fam.L) top ∧ H2Q3SBnd (fam.U f) (fam.uact pol c f) (fam.clsρ c f)

/-- The sample lists of a unit at `sb` (the `H2Q3OSmpAt` layout). -/
def H2Q3MSmpAt (U : UnitSpec) (A : UnitAct U) (S : A.Sample) (mem : ℕ → ℤ) (live : Set ℤ)
    (sb top : ℕ) : Prop :=
  H2Q3SIn live 0 top sb (2*(U.catalog A.j).length) ∧
  ∀ p : A.Pre, ∃ ptr : ℕ, Seg mem (sb+2*p.val) [(ptr : ℤ),((S p).length : ℤ)] ∧
    Seg mem ptr ((S p).map fun ω => (h2Q3WordCode ω : ℤ)) ∧ H2Q3SIn live 0 top ptr (S p).length

/-- The slot table of a unit at `kt` (`cat·5^n` cells). -/
def H2Q3MKeyTab (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample)
    (mem : ℕ → ℤ) (kt : ℕ) : Prop :=
  ∀ (p : A.Pre) (γ : Word U.n), mem (kt+p.val*5^U.n+h2Q3WordCode γ) =
    if (p.val, h2Q3WordCode γ) ∈ h2Q3MSlots U A ρ S then
      (((h2Q3MSlots U A ρ S).idxOf (p.val, h2Q3WordCode γ) : ℕ) : ℤ) else -1

/-- The count matrix of a map table at `um` with rows of length `cat`. -/
def h2Q3MCnt (mem : ℕ → ℤ) (um cat : ℕ) (j i : ℕ) : ℕ :=
  ((List.range cat).filter fun p => mem (um+i*cat+p) = (j : ℤ)).length

/-- The value `copy` writes for key slot `t`: the slot words at `kp` (per unit the outside word
code, `-1` for a `none` component), the prefixes of the descriptor at `desc`, the slot tables
at `kt f` (row width `pw f = 5^{n_f}`), and the Kronecker output at `ya` (dims `dout`). -/
def h2Q3MCopyVal {F : ℕ} (mem : ℕ → ℤ) (desc kp : ℕ) (kt pw dout : Fin F → ℕ) (ya t : ℕ) : ℤ :=
  if ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) then
    if ∀ f : Fin F, 0 ≤ mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+
        (mem (kp+t*(2*F)+2*f.val)).toNat) then
      mem (ya+h2Q3MRad dout fun f => (mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+
        (mem (kp+t*(2*F)+2*f.val)).toNat)).toNat)
    else 0
  else 0

/-! ## Specifications of the procedures -/

/-- (M1) `glob(r₀, g)`: the samples globals at `g` (`10+T·F` cells: the header and the unit sizes
`n` from the partition rows; the other tables are the routes record's). -/
def H2Q3MGlobSpec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (c : ℕ) (A : H2Q3MAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) (g : ℕ), H2Q3MEnv C Q Nb M ε ps lim o mem live → Std lim →
    d+2 ≤ lim.depth → o.fr₀ ≤ g → g+(10+o.T*o.F) ≤ lim.space →
    IMeets lim P A.glob d [(o.r₀ : ℤ),(g : ℤ)] mem live (c*(o.T*(h2QSites x hp+o.F+1)+1))
      (fun _ μ' r' => SameOutside mem μ' g (10+o.T*o.F) ∧ live ⊆ r' ∧
        H2Q3SGlobAt C o.G o.sel o.NC μ' r' g (g+(10+o.T*o.F)))

/-- (M2) `bases(r₀, τ, bw)`: the unit word codes of every bank row, `count × F` at `bw`. Cost
`O((count+1)(sites+1)²)`; the `sites` cells at `bw+count*F` are scratch (the letter array). The `2^n ≤ count` mask codes are each tested against the `nG ≤ sites+1` groups
(`H2ADictNat`) in `O(n)` per group, and each row costs `O(n)`. -/
def H2Q3MBasesSpec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (c : ℕ) (A : H2Q3MAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) (τ : Fin o.T) (bw : ℕ), H2Q3MEnv C Q Nb M ε ps lim o mem live →
    Std lim → d+2 ≤ lim.depth → o.fr₀ ≤ bw → bw+o.D.count*o.F+h2QSites x hp ≤ lim.space →
    (((5^(h2QSites x hp+1) : ℕ) : ℤ) ≤ lim.word) →
    IMeets lim P A.bases d [(o.r₀ : ℤ),(τ.val : ℤ),(bw : ℤ)] mem live
      (c*((o.D.count+1)*(h2QSites x hp+1)^2))
      (fun _ μ' r' => SameOutside mem μ' bw (o.D.count*o.F+h2QSites x hp) ∧ live ⊆ r' ∧
        H2Q3SIn r' 0 (bw+o.D.count*o.F) bw (o.D.count*o.F) ∧
        ∀ (β : o.D.Base) (f : Fin o.F),
          μ' (bw+(o.D.rank β).val*o.F+f.val) = (h2Q3WordCode (o.G.bw τ β f) : ℤ))

/-- (M3) `bidx(us, F, bw, bi, count, ws)`: the padded class index of every row (`h2Q3MBIdx`), from
the unit contexts at `us` and the word codes at `bw` (rows `W r`). Ranking in the profile list is
by binomial tables (`O(n_f²)` per unit) in the scratch at `ws` (the callee may overwrite
`[ws, ws+Σ scratch)`), then `O(n_f)` per row and unit. -/
def H2Q3MBidxSpec (c : ℕ) (A : H2Q3MAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {F : ℕ} (fam : Mix.UnitFam F) (pol : fam.Policy) (cl : fam.Cls)
    (mem : ℕ → ℤ) (live : Set ℤ) (us top bw bi count ws : ℕ) (W : Fin count → fam.UW),
    Std lim → d+2 ≤ lim.depth → H2Q3MUnits fam pol cl mem live us top →
    (∀ (r : Fin count) (f : Fin F), mem (bw+r.val*F+f.val) = (h2Q3WordCode (W r f) : ℤ)) →
    H2Q3SIn live 0 top bw (count*F) → top ≤ bi → bi+count ≤ ws →
    ws+(∑ f, h2Q3MScr (fam.U f).n fam.L) ≤ lim.space →
    (∀ f, ((5^((fam.U f).n+1) : ℕ) : ℤ) ≤ lim.word) →
    (((∏ f, h2Q3MDin fam cl f : ℕ) : ℤ) ≤ lim.word) →
    IMeets lim P A.bidx d [(us : ℤ),(F : ℤ),(bw : ℤ),(bi : ℤ),(count : ℤ),(ws : ℤ)] mem live
      (c*((count+1)*(∑ f, ((fam.U f).n+2)+1)+∑ f, ((fam.U f).n+2)^2+F*(fam.L+1)))
      (fun _ μ' r' => SameOn (fun y => (y < bi ∨ bi+count ≤ y) ∧
          (y < ws ∨ ws+(∑ f, h2Q3MScr (fam.U f).n fam.L) ≤ y)) mem μ' ∧ live ⊆ r' ∧
        H2Q3SIn r' 0 (bi+count) bi count ∧
        ∀ r : Fin count, μ' (bi+r.val) = h2Q3MBIdx fam cl (W r))

/-- (M4) `keyTab(u, sb, kt, ws)`: the slot table of one unit, and returns the slot count. Per prefix:
zero the row (`5^n`), then enumerate the keys below each sampled word (`≤ 2^n` each). -/
def H2Q3MKeyTabSpec (c : ℕ) (A : H2Q3MAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample)
    (mem : ℕ → ℤ) (live : Set ℤ) (u top sb kt ws : ℕ), H2Q3SUnitLim U lim d 2 →
    H2Q3SCtxAt U Ac ρ mem live u top → H2Q3SBnd U Ac ρ → H2Q3MSmpAt U Ac S mem live sb top →
    top ≤ kt → kt+(U.catalog Ac.j).length*5^U.n ≤ ws → ws+h2Q3MScr U.n U.L ≤ lim.space →
    IMeets lim P A.keyTab d [(u : ℤ),(sb : ℤ),(kt : ℤ),(ws : ℤ)] mem live
      (c*((U.n+1)*(U.L+2)*(((U.catalog Ac.j).length+1)*5^U.n+(∑ p : Ac.Pre, (S p).length)*2^U.n)))
      (fun ret μ' r' => ret = ((h2Q3MSlots U Ac ρ S).length : ℤ) ∧
        SameOn (fun y => (y < kt ∨ kt+(U.catalog Ac.j).length*5^U.n ≤ y) ∧
          (y < ws ∨ ws+h2Q3MScr U.n U.L ≤ y)) mem μ' ∧ live ⊆ r' ∧
        H2Q3SIn r' 0 (kt+(U.catalog Ac.j).length*5^U.n) kt ((U.catalog Ac.j).length*5^U.n) ∧
        H2Q3MKeyTab U Ac ρ S μ' kt)

/-- (M5) `umap(u, kt, um, ws)`: the map table of one unit, `din × cat` at `um`: row `i` is the
profile word `i`, entry `p` its slot (`h2Q3MMap`). -/
def H2Q3MUmapSpec (c : ℕ) (A : H2Q3MAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample)
    (mem : ℕ → ℤ) (live : Set ℤ) (u top kt um ws : ℕ), H2Q3SUnitLim U lim d 2 →
    H2Q3SCtxAt U Ac ρ mem live u top → H2Q3SBnd U Ac ρ → H2Q3MKeyTab U Ac ρ S mem kt →
    H2Q3SIn live 0 top kt ((U.catalog Ac.j).length*5^U.n) → top ≤ um →
    um+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length ≤ ws → ws+h2Q3MScr U.n U.L ≤ lim.space →
    IMeets lim P A.umap d [(u : ℤ),(kt : ℤ),(um : ℤ),(ws : ℤ)] mem live
      (c*((U.n+1)*(U.L+2)*(5^U.n+((h2Q3MProf U ρ).length+1)*((U.catalog Ac.j).length+1))))
      (fun _ μ' r' => SameOn (fun y => (y < um ∨ um+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length ≤ y) ∧
          (y < ws ∨ ws+h2Q3MScr U.n U.L ≤ y)) mem μ' ∧ live ⊆ r' ∧ H2Q3SIn r' 0 (um+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length) um
          ((h2Q3MProf U ρ).length*(U.catalog Ac.j).length) ∧
        ∀ (i : Fin (h2Q3MProf U ρ).length) (p : Ac.Pre),
          μ' (um+i.val*(U.catalog Ac.j).length+p.val) = h2Q3MMap U Ac ρ S ((h2Q3MProf U ρ).get i) p)

/-- (M6) `agg(bi, count, cb, st, xa, nin)`: zero `[xa, xa+nin)` and add cell `cb+st·r` at the
index `bi[r]` of every row (`-1`: skipped). -/
def H2Q3MAggSpec (c : ℕ) (A : H2Q3MAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (bi count cb st xa nin top : ℕ),
    Std lim → d+2 ≤ lim.depth → H2Q3SIn live 0 top bi count →
    (∀ r < count, cb+st*r < top ∧ ((cb+st*r : ℕ) : ℤ) ∈ live) →
    (∀ r < count, mem (bi+r) = -1 ∨ (0 ≤ mem (bi+r) ∧ mem (bi+r) < nin)) →
    (∑ r ∈ Finset.range count, |mem (cb+st*r)| ≤ lim.word) →
    top ≤ xa → xa+nin ≤ lim.space →
    IMeets lim P A.agg d [(bi : ℤ),(count : ℤ),(cb : ℤ),(st : ℤ),(xa : ℤ),(nin : ℤ)] mem live
      (c*(count+nin+1))
      (fun _ μ' r' => SameOutside mem μ' xa nin ∧ live ⊆ r' ∧ H2Q3SIn r' 0 (xa+nin) xa nin ∧
        ∀ k < nin, μ' (xa+k) =
          ∑ r ∈ Finset.range count, if mem (bi+r) = (k : ℤ) then mem (cb+st*r) else 0)

/-- (M7) `kpass(F, dp, f, m, um, cat, a, a')`: transform unit `f` of the array at `a` (dims at
`dp`) by the count matrix of the map table at `um` (below `top ≤ a'`; the input need not lie below `top`,
only be live, in range and disjoint from the output, so kron can ping-pong in both directions); the result (dims `dims[f := m]`) at `a'`.
The dims at `dp` are updated to `dims[f := m]`. -/
def H2Q3MKpassSpec (c : ℕ) (A : H2Q3MAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d F : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (dims : Fin F → ℕ)
    (z : (Fin F → ℕ) → ℤ) (f : Fin F) (m dp um cat a a' top : ℕ),
    Std lim → d+2 ≤ lim.depth → (m : ℤ) ≤ lim.word →
    Seg mem dp (List.ofFn fun f => (dims f : ℤ)) →
    oracleLightDenseSpan live dp F → H2Q3SIn live 0 top um (dims f*cat) →
    (∀ i < dims f, ∀ p < cat, mem (um+i*cat+p) < m) → H2Q3MArr dims z mem a →
    (oracleLightDenseSpan live a (∏ f, dims f) ∧ a+∏ f, dims f ≤ lim.space) → top ≤ a' →
    a'+∏ g, Function.update dims f m g ≤ lim.space →
    (a'+∏ g, Function.update dims f m g ≤ a ∨ a+∏ g, dims g ≤ a') → dp+F ≤ a' →
    (∀ k ∈ h2Q3MBox (Function.update dims f m), ∑ i ∈ Finset.range (dims f),
      (h2Q3MCnt mem um cat (k f) i : ℤ)*|z (Function.update k f i)| ≤ lim.word) →
    IMeets lim P A.kpass d [(F : ℤ),(dp : ℤ),(f.val : ℤ),(m : ℤ),(um : ℤ),(cat : ℤ),(a : ℤ),(a' : ℤ)]
      mem live (c*((∏ g, dims g)*(cat+1)+(∏ g, Function.update dims f m g)+F+1))
      (fun _ μ' r' => SameOn (fun y => (y < a' ∨ a'+∏ g, Function.update dims f m g ≤ y) ∧
          (y < dp ∨ dp+F ≤ y)) mem μ' ∧ live ⊆ r' ∧
        Seg μ' dp (List.ofFn fun g => (Function.update dims f m g : ℤ)) ∧
        H2Q3SIn r' 0 (a'+∏ g, Function.update dims f m g) a' (∏ g, Function.update dims f m g) ∧
        H2Q3MArr (Function.update dims f m)
          (fun k => ∑ i ∈ Finset.range (dims f), (h2Q3MCnt mem um cat (k f) i : ℤ)*z (Function.update k f i))
          μ' a')

/-- (M8) `kron(F, dp, tp, a₁, a₂, V)`: all units, in increasing order of `dout f / din f`
(`h2Q3_sorted_prefix_sum_le` keeps every intermediate volume `≤ max(in, out) ≤ V`), ping-pong
between `a₁` (holding the input `x`, dims `din` at `dp`) and `a₂`. Unit `f`'s table descriptor
`[um_f, cat_f, dout_f]` is at `tp+3f`. Returns the buffer of the output
`h2Q3MKr din (count matrices) univ x` (dims `dout`). Every `din f ≥ 1`; the count matrices are
`0/1`. -/
def H2Q3MKronSpec (c : ℕ) (A : H2Q3MAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d F : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (din dout um cat : Fin F → ℕ)
    (x : (Fin F → ℕ) → ℤ) (dp tp a₁ a₂ V top : ℕ),
    Std lim → d+3 ≤ lim.depth → (∀ f, 1 ≤ din f) →
    Seg mem dp (List.ofFn fun f => (din f : ℤ)) → oracleLightDenseSpan live dp F →
    (∀ f : Fin F, Seg mem (tp+3*f.val) [(um f : ℤ),(cat f : ℤ),(dout f : ℤ)]) →
    H2Q3SIn live 0 top tp (3*F) → (∀ f, H2Q3SIn live 0 top (um f) (din f*cat f)) →
    (∀ f, ∀ i < din f, ∀ p < cat f, mem (um f+i*cat f+p) < dout f) →
    (∀ f j, ∀ i < din f, h2Q3MCnt mem (um f) (cat f) j i ≤ 1) →
    (tp+3*F ≤ dp ∨ dp+F ≤ tp) → (∀ f, um f+din f*cat f ≤ dp ∨ dp+F ≤ um f) →
    (∀ f, um f+din f*cat f ≤ tp ∨ tp+3*F ≤ um f) →
    H2Q3MArr din x mem a₁ → max (∏ f, din f) (∏ f, dout f) ≤ V →
    H2Q3SIn live 0 (a₁+V) a₁ V → top ≤ a₁ → a₁+V ≤ a₂ → a₂+V ≤ lim.space → dp+F ≤ top →
    (∑ i ∈ h2Q3MBox din, |x i| ≤ lim.word) →
    IMeets lim P A.kron d [(F : ℤ),(dp : ℤ),(tp : ℤ),(a₁ : ℤ),(a₂ : ℤ),(V : ℤ)] mem live
      (c*((∑ f, cat f+F+1)*V+(F+1)^2))
      (fun ret μ' r' => (ret = a₁ ∨ ret = a₂) ∧
        SameOn (fun y => (y < a₁ ∨ a₂+V ≤ y) ∧ (y < dp ∨ dp+F ≤ y)) mem μ' ∧ live ⊆ r' ∧
        H2Q3SIn r' 0 (a₂+V) ret.toNat (∏ f, dout f) ∧
        H2Q3MArr dout (h2Q3MKr din (fun f => h2Q3MCnt mem (um f) (cat f)) Finset.univ x) μ'
          ret.toNat)

/-- (M9) `copy(F, desc, kp, keys, ktp, ya, dp, vp, cols, cl)`: column `cl` of one record's
values: slot `t` gets `h2Q3MCopyVal` (unit `f`'s slot table `[kt_f, 5^{n_f}]` at `ktp+2f`, the
output dims at `dp`). -/
def H2Q3MCopySpec (c : ℕ) (A : H2Q3MAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d F : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (kt pw dout : Fin F → ℕ)
    (desc kp keys ktp ya dp vp cols cl top : ℕ),
    Std lim → d+2 ≤ lim.depth → (∀ f : Fin F, Seg mem (ktp+2*f.val) [(kt f : ℤ),(pw f : ℤ)]) →
    Seg mem dp (List.ofFn fun f => (dout f : ℤ)) → ktp+2*F ≤ top → dp+F ≤ top →
    cl < cols → top ≤ vp → vp+keys*cols ≤ lim.space →
    oracleLightDenseSpan live ktp (2*F) → oracleLightDenseSpan live dp F →
    oracleLightDenseSpan live desc (2+2*F) → desc+(2+2*F) ≤ lim.space →
    (∀ f : Fin F, 0 ≤ mem (desc+2+2*f.val)) →
    oracleLightDenseSpan live kp (keys*(2*F)) → kp+keys*(2*F) ≤ lim.space →
    oracleLightDenseSpan live ya (∏ f, dout f) → ya+∏ f, dout f ≤ lim.space →
    (∀ i < ∏ f, dout f, |mem (ya+i)| ≤ lim.word) →
    (∀ t < keys, ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) →
      ((kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat : ℕ) : ℤ) ∈ live ∧
      kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat < lim.space ∧
      (0 ≤ mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat) →
        (mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat)).toNat <
          dout f)) →
    (kp+keys*(2*F) ≤ vp ∨ vp+keys*cols ≤ kp) → (desc+(2+2*F) ≤ vp ∨ vp+keys*cols ≤ desc) →
    (ya+∏ f, dout f ≤ vp ∨ vp+keys*cols ≤ ya) →
    (∀ t < keys, ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) →
      (kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat < vp ∨
        vp+keys*cols ≤ kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat)) →
    IMeets lim P A.copy d [(F : ℤ),(desc : ℤ),(kp : ℤ),(keys : ℤ),(ktp : ℤ),(ya : ℤ),(dp : ℤ),
        (vp : ℤ),(cols : ℤ),(cl : ℤ)] mem live (c*((keys+1)*(F+1)))
      (fun _ μ' r' => SameOn (fun y => y < vp ∨ vp+keys*cols ≤ y ∨
          ∀ t < keys, y ≠ vp+t*cols+cl) mem μ' ∧ live ⊆ r' ∧
        (∀ t < keys, ((vp+t*cols+cl : ℕ) : ℤ) ∈ r') ∧
        ∀ t < keys, μ' (vp+t*cols+cl) = h2Q3MCopyVal mem desc kp kt pw dout ya t)

/-- The bank bound of the word: `(count+1)·(|cell|+1) ≤ word` for every bank cell. -/
def H2Q3MBankWord {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) (mem : ℕ → ℤ)
    (lim : Limits) : Prop :=
  ∀ t < D.tags, ∀ r < D.count, ∀ k < D.cols,
    (((D.count+1)*((mem (D.cell t r k)).natAbs+1) : ℕ) : ℤ) ≤ lim.word

open Classical in
/-- (M10) `run(r₀, s₀, s₁, us, grp', a, w)`: the class run of the records `s ∈ [s₀, s₁)`, all of
the valid class `(τ, cl)` (by their descriptors), with the unit contexts at `us`. It allocates
the value tables at increasing `valPtr s` from `a` (`Σ keys·cols` cells; returns the end), writes
the group records `[tag, entry, keys, valPtr]` at `grp'+4s`, and uses the workspace at `w`.
Values: `copy` gives the Kronecker sums (`h2Q3MCopyVal`), which are the owner values by the
value lemma `h2Q3M_value` and `H2Q3ODescOK`. Early returns: `cols = 0`, `count = 0`, `in = 0`.

How `run` supplies the hypotheses added to `copy`, `kpass`, `kron` (layout: `us` contexts and
tables below `top`, value tables `[a, w)`, workspace `[w, ...)` above, all inside `lim.space`):
* `kron`: the dims `dp`, descriptors `tp` and map tables `um f` are three disjoint workspace
  regions (allocated one after another), so the three disjointness hypotheses hold; the count
  matrices are `0/1` since a prefix has at most one slot (`h2Q3MMat`); `kpass` gets `dp+F ≤ a'`
  from `dp+F ≤ top ≤ a₁ ≤ a'`.
* `copy`: `kp`, `desc`, `ya` and the slot tables are live (written by earlier procedures or
  the record) and below `lim.space`; `ya` (the kron output buffer) and the tables are workspace,
  disjoint from the value tables `[vp, vp+keys*cols) ⊆ [a, w)`; slots are `< dout f` since they
  are `idxOf` in the slot list (`H2Q3MKeyTab`), `|mem (ya+i)| ≤ word` from the `kron` result
  bound (`H2Q3MBankWord` and the value lemma); `0 ≤ mem (desc+2+2f)` holds because the prefixes
  in the descriptor are natural numbers (the prefix descriptors of the class record). If any of
  these cannot come from the `run`
  environment, tell main. -/
def H2Q3MRunSpec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (c : ℕ) (A : H2Q3MAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) (τ : Fin o.T) (cl : (o.G.fam τ).Cls)
    (s₀ s₁ us top grp' a w : ℕ), H2Q3MEnv C Q Nb M ε ps lim o mem live → Std lim →
    d+4 ≤ lim.depth → (o.G.fam τ).ValidCls o.D.anchor cl → s₀ ≤ s₁ → s₁ ≤ o.ng →
    (∀ s : Fin o.ng, s₀ ≤ s.val → s.val < s₁ → mem (o.descPtr s) = (τ.val : ℤ) ∧
      mem (o.descPtr s+1) = (h2Q3ClsCode (o.G.fam τ) cl : ℤ)) →
    H2Q3MUnits (o.G.fam τ) (selPolicy C (o.sel τ)) cl mem live us top →
    o.fr₀ ≤ grp' → grp'+4*o.ng ≤ top → top ≤ a →
    a+(∑ s ∈ Finset.univ.filter (fun s : Fin o.ng => s₀ ≤ s.val ∧ s.val < s₁),
      o.O.keys (o.gs s)*o.D.cols) ≤ w →
    w+h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count ≤ lim.space →
    (((5^(h2QSites x hp+1) : ℕ) : ℤ) ≤ lim.word) →
    (((h2Q3SUnitWord (h2QSites x hp) o.L : ℕ) : ℤ) ≤ lim.word) → H2Q3MBankWord o.D mem lim →
    IMeets lim P A.run d [(o.r₀ : ℤ),(s₀ : ℤ),(s₁ : ℤ),(us : ℤ),(grp' : ℤ),(a : ℤ),(w : ℤ)] mem live
      (c*((o.L+2)^3*h2Q3MClassW C o.G o.sel o.smp τ cl*(o.D.tags*o.D.cols)+
        ∑ s ∈ Finset.univ.filter (fun s : Fin o.ng => s₀ ≤ s.val ∧ s.val < s₁),
          ((o.F+1)*o.O.keys (o.gs s)*o.D.cols+1)+1+
        ∑ f, h2Q3SUW ((o.G.fam τ).U f)))
      (fun ret μ' r' => ∃ valPtr : Fin o.ng → ℕ,
        ret = ((a+∑ s ∈ Finset.univ.filter (fun s : Fin o.ng => s₀ ≤ s.val ∧ s.val < s₁),
          o.O.keys (o.gs s)*o.D.cols : ℕ) : ℤ) ∧
        SameOn (fun y => (y < a ∨ w+h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl
            o.D.count ≤ y) ∧ ∀ s : Fin o.ng, s₀ ≤ s.val → s.val < s₁ →
            (y < grp'+4*s.val ∨ grp'+4*s.val+4 ≤ y)) mem μ' ∧ live ⊆ r' ∧
        ∀ s : Fin o.ng, s₀ ≤ s.val → s.val < s₁ →
          Seg μ' (grp'+4*s.val) [(o.O.tag (o.gs s) : ℤ),(o.O.entry (o.gs s) : ℤ),
            (o.O.keys (o.gs s) : ℤ),(valPtr s : ℤ)] ∧ oracleLightDenseSpan r' (grp'+4*s.val) 4 ∧
          a ≤ valPtr s ∧ H2Q3SIn r' 0 (a+∑ s' ∈ Finset.univ.filter (fun s' : Fin o.ng => s₀ ≤ s'.val ∧ s'.val < s₁),
            o.O.keys (o.gs s')*o.D.cols) (valPtr s) (o.O.keys (o.gs s)*o.D.cols) ∧
          (∀ s' : Fin o.ng, s < s' → s'.val < s₁ →
            valPtr s+o.O.keys (o.gs s)*o.D.cols ≤ valPtr s') ∧
          ∀ (k : o.O.K (o.gs s)) (cc : Fin o.D.cols),
            μ' (valPtr s+(o.slot (o.gs s) k).val*o.D.cols+cc.val) =
              alignedCompressedOwnerValue o.O.copied o.O.key
                (fun β => μ' (o.D.cell (o.O.tag (o.gs s)) (o.D.rank β).val cc.val)) (o.gs s) k)

/-- (M11) **The stage body** at `driver`, on the routes record `o` at `r = o.r₀`, `fr = o.fr₀`:
1. `glob` (the samples globals, for the reused `valid`/`ctx`) and the group table `grp'`;
2. the class odometer over `(τ, code)` (`T·NC` steps, digits at `dg` incrementally), walking
   the class-sorted records: for the class of the next record, `ctx` for every unit, then `run`;
3. the record `[fr', r₀, grp']` at `r'`, above all tables.
Cells below `fr` are unchanged (so `o.Rec` persists). Time `c·(h2Q3MFillWork+1)`. -/
def H2Q3MDriverSpec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (c : ℕ) (A : H2Q3MAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (o : H2Q3MObj C x hp),
    o.Rec Q Nb M ε ps lim hn source plan b hb mem live → Std lim → d+6 ≤ lim.depth →
    o.fr₀+h2Q3MFillCells o.G C o.sel o.smp o.O o.ng ≤ lim.space →
    (((5^(h2QSites x hp+1) : ℕ) : ℤ) ≤ lim.word) → H2Q3MBankWord o.D mem lim →
    (0 < o.T → ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) o.L : ℕ) : ℤ) ≤ lim.word) →
    (∑ s, o.O.keys (o.gs s)*o.D.cols) ≤ polyBound h2Q3VolK h2Q3VolK [x.n] →
    ∃ body, P[A.driver]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' : ℕ),
        t ≤ c*(h2Q3MFillWork C o.G o.sel o.smp o.O o.L o.ng o.NC+1) ∧
        OracleNativeInitializedExec lim P d body ⟨frame [(b : ℤ),(o.r₀ : ℤ),(o.fr₀ : ℤ)],mem⟩ out t
          live live' ∧
        out.loc 0 = (r' : ℤ) ∧ o.fr₀ ≤ r' ∧ r'+3 ≤ o.fr₀+h2Q3MFillCells o.G C o.sel o.smp o.O o.ng ∧
        out.mem r' = ((r'+3 : ℕ) : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < o.fr₀, out.mem z = mem z) ∧
        H2Q3MVals C Q Nb M ε ps lim x hp hn source plan b hb out.mem live' r' (r'+3)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM3Math` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bidx` (M3): the ranking mathematics

STATUS: math file done: `h2q3m3N`, `h2q3m3rk`, `h2q3m3_idxOf`, `h2q3m3prof_length`.
Plan: machine part decodes top-down with a `5^j` table and sums the rank in the `N` table.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open APSPResearch.Mix

noncomputable section

/-- Words of length `r` with exactly `q` nones. -/
def h2q3m3N : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _+1 => 0
  | r+1, 0 => 4*h2q3m3N r 0
  | r+1, q+1 => h2q3m3N r q+4*h2q3m3N r (q+1)

def h2q3m3cnt {n : ℕ} (w : Word n) : ℕ := (privSet w).card

/-- The words with `m` nones, in `allWords` order. -/
def h2q3m3prof (n m : ℕ) : List (Word n) :=
  (allWords n).filter fun w => decide (h2q3m3cnt w = m)

theorem h2q3m3cnt_cons {n : ℕ} (l : Ltr) (w : Word n) :
    h2q3m3cnt (Fin.cons l w : Word (n+1)) = h2q3m3cnt w + if l = none then 1 else 0 := by
  unfold h2q3m3cnt privSet
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp [add_comm]

theorem h2q3m3prof_succ (n m : ℕ) : h2q3m3prof (n+1) m =
    (if m = 0 then [] else (h2q3m3prof n (m-1)).map (fun w => (Fin.cons none w : Word (n+1)))) ++
    (ltrs.tail.flatMap fun l => (h2q3m3prof n m).map (fun w => (Fin.cons l w : Word (n+1)))) := by
  unfold h2q3m3prof
  rw [allWords, List.filter_flatMap]
  have e : ltrs = none :: ltrs.tail := rfl
  conv_lhs => rw [e]
  rw [List.flatMap_cons]
  congr 1
  · rw [List.filter_map]
    split_ifs with h
    · subst h
      rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro a _
      simp [h2q3m3cnt_cons]
    · congr 1
      apply List.filter_congr
      intro w _
      simp only [Function.comp, h2q3m3cnt_cons, ite_true, decide_eq_decide]
      omega
  · refine List.flatMap_congr fun l hl => ?_
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro w _
    have : l ≠ none := by
      intro h; subst h; simp [ltrs, List.tail] at hl
    simp [Function.comp, h2q3m3cnt_cons, this]

theorem h2q3m3prof_length : ∀ n m, (h2q3m3prof n m).length = h2q3m3N n m
  | 0, m => by
    unfold h2q3m3prof
    rcases m with _ | m <;>
    simp [allWords, h2q3m3N, h2q3m3cnt, privSet]
  | n+1, m => by
    rw [h2q3m3prof_succ]
    have hl : ((ltrs.tail.flatMap fun l => (h2q3m3prof n m).map
        (fun w => (Fin.cons l w : Word (n+1))))).length = 4*h2q3m3N n m := by
      simp [ltrs, List.length_flatMap, h2q3m3prof_length n m]
      ring
    rcases m with _ | q
    · simp [hl, h2q3m3N]
    · simp [hl, h2q3m3N, h2q3m3prof_length n q]

/-- Position of a letter in `ltrs`. -/
def h2q3m3ord (l : Ltr) : ℕ := ltrs.idxOf l

/-- The rank of a word among the words with its own none count. -/
def h2q3m3rk : (n : ℕ) → Word n → ℕ
  | 0, _ => 0
  | n+1, w =>
    (if w 0 = none then 0 else
      (if 1 ≤ h2q3m3cnt (Fin.tail w) then h2q3m3N n (h2q3m3cnt (Fin.tail w) - 1) else 0) +
        (h2q3m3ord (w 0) - 1)*h2q3m3N n (h2q3m3cnt (Fin.tail w))) + h2q3m3rk n (Fin.tail w)

theorem h2q3m3_cons_inj {n : ℕ} (l : Ltr) :
    Function.Injective (fun w : Word n => (Fin.cons l w : Word (n+1))) := fun a b h =>
  funext fun i => by simpa using congrFun h i.succ

theorem idxOf_map_inj {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β)
    (hf : Function.Injective f) (L : List α) (x : α) :
    (L.map f).idxOf (f x) = L.idxOf x := by
  induction L with
  | nil => simp
  | cons a t ih =>
    by_cases h : a = x
    · subst h; simp
    · have : f a ≠ f x := fun e => h (hf e)
      simp [List.idxOf_cons, h, this, ih]

theorem h2q3m3_block {n : ℕ} (P : List (Word n)) (ls : List Ltr) (hls : ls.Nodup) (l : Ltr)
    (hl : l ∈ ls) (v : Word n) (hv : v ∈ P) :
    ((ls.flatMap fun l' => P.map (fun w => (Fin.cons l' w : Word (n+1)))).idxOf
      (Fin.cons l v : Word (n+1))) = ls.idxOf l*P.length + P.idxOf v := by
  induction ls with
  | nil => simp at hl
  | cons a t ih =>
    rw [List.flatMap_cons]
    have hinj := fun b : Ltr => h2q3m3_cons_inj (n := n) b
    by_cases h : l = a
    · subst h
      rw [List.idxOf_append_of_mem (List.mem_map.mpr ⟨v, hv, rfl⟩)]
      simp [idxOf_map_inj _ (hinj l)]
    · have hlt : l ∈ t := by simpa [h] using hl
      have hnm : (Fin.cons l v : Word (n+1)) ∉ P.map (fun w => (Fin.cons a w : Word (n+1))) := by
        simp only [List.mem_map, not_exists, not_and]
        intro w _ e
        have := congrFun e 0
        simp at this; exact h this.symm
      rw [List.idxOf_append_of_notMem hnm, List.length_map,
        ih (List.nodup_cons.mp hls).2 hlt]
      simp [List.idxOf_cons, h, Ne.symm h]
      ring

theorem h2q3m3_idxOf : ∀ (n : ℕ) (w : Word n),
    (h2q3m3prof n (h2q3m3cnt w)).idxOf w = h2q3m3rk n w
  | 0, w => by
    have : w = Fin.elim0 := funext fun i => i.elim0
    subst this
    simp [h2q3m3prof, allWords, h2q3m3cnt, privSet, h2q3m3rk]
  | n+1, w => by
    obtain ⟨l, v, rfl⟩ : ∃ l v, w = (Fin.cons l v : Word (n+1)) := ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
    have ih := h2q3m3_idxOf n v
    have hmem : v ∈ h2q3m3prof n (h2q3m3cnt v) := by
      simp [h2q3m3prof, mem_allWords]
    rw [h2q3m3cnt_cons, h2q3m3prof_succ]
    simp only [h2q3m3rk, Fin.cons_zero, Fin.tail_cons]
    by_cases hl : l = none
    · subst hl
      simp only [ite_true, add_tsub_cancel_right, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ite_false]
      rw [List.idxOf_append_of_mem (List.mem_map.mpr ⟨v, hmem, rfl⟩),
        idxOf_map_inj _ (h2q3m3_cons_inj none), ih]
      simp
    · simp only [hl, ite_false, add_zero]
      have hnm : (Fin.cons l v : Word (n+1)) ∉ (if h2q3m3cnt v = 0 then [] else
          (h2q3m3prof n (h2q3m3cnt v-1)).map (fun w => (Fin.cons none w : Word (n+1)))) := by
        split_ifs
        · simp
        · simp only [List.mem_map, not_exists, not_and]
          intro w _ e
          have := congrFun e 0
          simp at this; exact hl this.symm
      rw [List.idxOf_append_of_notMem hnm,
        h2q3m3_block _ _ (by simp [ltrs]) l (by revert hl; rcases l with _ | ⟨_ | _, _ | _⟩ <;> simp [ltrs]) v hmem, h2q3m3prof_length, ih]
      have ho : List.idxOf l ltrs.tail = h2q3m3ord l - 1 := by
        unfold h2q3m3ord
        revert hl; rcases l with _ | ⟨_ | _, _ | _⟩ <;> simp [ltrs]
      have hlen : (if h2q3m3cnt v = 0 then ([] : List (Word (n+1))) else List.map
          (fun w => (Fin.cons none w : Word (n+1))) (h2q3m3prof n (h2q3m3cnt v - 1))).length =
          if 1 ≤ h2q3m3cnt v then h2q3m3N n (h2q3m3cnt v - 1) else 0 := by
        by_cases h0 : h2q3m3cnt v = 0
        · simp [h0]
        · rw [if_neg h0, if_pos (by omega), List.length_map, h2q3m3prof_length]
      rw [hlen, ho]; ring

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM3Dec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bidx` (M3): the greedy top-down decoder and its rank

STATUS (session 5, FINAL): ALL DONE. `h2Q3M_m3_bidx_done` builds in FrontierH2_Q3_MargM3Done (axioms: propext, Classical.choice, Quot.sound only), constant c = 1000.
Files Fam/Hyp/Val/Fin/Done link the spec to MAIN (`m3fam_hyp`, `m3row_val`, `m3bidx_imeets`, part `h2q3m3Part` with callees at base+1..8). The REMAINING list below is obsolete.
STATUS (session 5, earlier): spec fix applied by coordinator (cost has `F*(L+1)`). DONE and building (all in lakefile, no sorry): PB (`PbDef/PbIter/PbMath/PbMeets`:
`m3pb_for_iends`), PA (`PaDef/PaMem/PaIter/PaStep/PaOk/PaLoop`: `m3pa_for_iends`, invariant `M3PaInv` incl. `m3paLive`), `Main` (`h2q3m3Main`, `m3main_chain`),
`Glue` (`PaP.pb`, `m3pb_ctx`: the `M3PbCtx` of PB from PA's memory + PINIT), `Aux` (`m3a`, `m3DS`), `Run` (states `m3S1..m3S6`, `m3S3_μ`, `m3S6_μ`),
`Facts` (`M3MainHyp`, `M3Progs`, `m3s0`, `m3S2_inv`, `m3S3_facts`), `Ends` (`m3main_mid`: the PINIT call is ok).
ALSO DONE: `Ends2` (`pb_num`, `m3main_forB`, `m3main_S5`, `m3main_post`), `Ends3` (`m3main_ends`), `Cost`..`Cost4`: `m3main_ends_cost` = IEnds of `h2q3m3Main` from `m3s0`
with cost `1000*((cnt+1)*(m3S nf F+1)+m3Q nf F+F*(L+1))` and post = final `smRun` state of S5 (memory = `m3convMem ((R.pb ..).mem T (F*a)) T cnt`, via `m3S6_μ`).
ALSO DONE: `Imeets` (`m3main_imeets`: IMeets of MAIN, post `μ' = m3convMem (Q.mem T (F*a)) T cnt ∧ r0⊆r' ∧ cells⊆r'`), `Link` (`m3unit_Df/val/rank`), `Tv` (`PbP.tv_closed`),
`Rd` (`m3unit_rd`), `Br` (`m3rd_*`), `Fam` (`m3R`, `m3fam_ctx`), `Hyp` (`m3fam_hyp`: `M3MainHyp` from the spec's hypotheses, B = lim.word.toNat).
REMAINING (was: IMeets wrapper done):
bridge `H2Q3MUnits` -> `M3PaCtx` (cells u+0,1,2,11+d, h<=n, rho<=n), `PaP.Df = (h2Q3MProf).length` (`h2q3m3_prof_link`,`prof_length`),
final value = `h2Q3MBIdx` (tv closed form, `rk<Din`, mixed radix = `h2Q3MRad`), frames (SameOn, H2Q3SIn), cost bound, `H2Q3MPart` assembly, `h2Q3M_m3_bidx_done`.
STATUS (session 4, resolved): STOPPED, SPEC FALSE. `H2Q3MBidxSpec` cost `c*((count+1)*(Σ(n_f+2)+1)+Σ(n_f+2)^2)` has no `L` term, but RHO must
scan the `L+1` cells `ρ` of each unit context (Σρ is not stored anywhere else; L is not bounded by n: `sizes` may be constant).
Counterexample: F=1, n=h=1, L huge, count=1, ρ ∈ {0,1}^{L+1}: m=h-Σρ changes with any unread ρ_d, so Ω(L) reads vs bound 17c.
Minimal fix in MargFmt: cost `c*((count+1)*(Σ(n_f+2)+1)+Σ(n_f+2)^2+F*(fam.L+1))`. Everything else in the design stands (RHO cost 30(L+1)+70
takes `Tc` from env constant Lc = fam.L, all units share L by `fam.hL`).
STATUS (session 3): machine side DONE with IMeets (no sorry, all in lakefile): Lib (`m3proc3_imeets` wrapper: pre;for;post
over `Sm` blocks, `m3init`, `m3cells`), Pow (`h2q3m3Pow_imeets`: ptab[j]=5^j), Zero (`h2q3m3Zero_imeets`, `m3zeroMem`),
Ntab (+NtabMath/NtabIter: `h2q3m3Ntab_imeets` calls Zero via env `m3EZ`; `m3ntFinal_get` : table cell r*(n+2)+c = `m3Nq r c`
= if c=0 then 0 else N r (c-1), cells `m3ntSize n = (n+1)(n+2)+1`), Rho (`h2q3m3Rho_imeets`: returns `m3rhoVal n h Σρ`
= h-Σρ or n+1, ctx cells u+0..2, u+11+d via `M3RhoCtx`), Dec (DecSeg/DecBnd/DecIter/DecOk/DecBody/DecMeets:
`h2q3m3Dec_imeets`, ctx `M3DecCtx`, returns `m3decVal n m code`; `m3decVal_word`: = if cnt w = m then rk w+1 else 0).
Pattern per proc: body/pre/post `List Sm`, invariant lemma on `smIter`, `m3proc3_imeets` + bullets for ok/hhi/final.
Also DONE: PASS (`h2q3m3Pass_imeets`, MargM3Pass/PassIter/PassMeets; env `m3EDec pd` for the DEC call; result memory `m3passMem`;
hyps `M3PassCtx`, `m3val`, bounds old<=stride, val<=Din, Din*stride<=B, Din<=B), PINIT (`h2q3m3Init_imeets`, MargM3Init, `m3initMem`),
CONV (`h2q3m3Conv_imeets`, MargM3Conv, `m3convMem` = T[r]-1 in Z).
TODO: PB (units loop f<F: wsf pointer += (n+2)^2+4(n+L+4)+16, calls PASS(bw,F,f,count,bi,n,m,ntab,ptab,stride), stride*=Din_f),
PA (units loop: NTAB at wsf, POW at wsf+(n+2)^2, RHO(u), Din_f=ntab[n*(n+2)+m+1] if m<=n else 0, meta cells after ptab;
returns prod Din), MAIN (straight line via m3proc3 with `for _ (k 0) skip`: PA; allpos:=cset(0<P); PINIT(bi,count,allpos); PB; CONV),
math glue to `h2Q3MBIdx` (prof_link + idxOf=rk + m3decVal_word + mixed radix sum), SameOn/H2Q3SIn frames, cost c*(..),
assembly into `H2Q3MPart` (lib list of bodies, ent=![0], Installed, `h2Q3M_m3_bidx_done`). Callee addresses = base+k.
OLD STATUS (end of session 1): this file and `MargM3Math` are DONE (no sorry). Math side of M3 is
complete: `h2q3m3_prof_link` (profile list = none-count list), `h2q3m3_idxOf` (idxOf = `h2q3m3rk`),
`h2q3m3st_word` (the greedy top-down state after `n` steps is `(0, cnt w, rk w)`),
`h2q3m3prof_length` (length = `h2q3m3N n m`). SESSION 2 (machine side, in progress): built `MargM3Sm` (blocks `Sm` = set/ld/st/stm1/cset/call
with call effects `SmEnv` {O,Mf,Rf,Tc}; `smIEnds`, live set is only a lower bound) and `MargM3SmLoops`
(`smFor_iends`, `smProc3_iends` = pre;for;post). WIP (NOT in lakefile, has errors): `MargM3Pow`
(power table proc; `m3pow_iter` invariant needs fixing: zero case simp, `intro` on let).
Design decided: procs (callee address = base+k, lib = several bodies, ent = ![0]):
DEC(code,n,m,ntab,ptab) pure -> 0 or rank+1 (loop of n steps, digits by 4 csets, tables: ordc-1 by csets,
N' table shifted by one column, width W=n+2: N'(t,qq)=N(t,qq-1), qq=0 -> 0, flat recurrence
cell[i+W]=cell[i-1]+4cell[i] for i>=1); POW; NTAB (zero, seed, flat loop); RHO (m = h - sum rho with
sticky bad flag; returns m or n+1); PA (units loop: setup, Din=N'(n,m+1) or 0, allpos);
PINIT (T[r]:=allpos); PB (units loop, bound F*allpos, stride; calls PASS rows loop calling DEC;
T:=T+(res-1)*stride, 0 sticky); CONV (bi[r]:=T-1 via stm1). MAIN = calls of PA,PINIT,PB,CONV.
Bounds: acc_t <= 5^t-1 (N<=5^t, ctr<=4*5^t). Old plan text: the machine program and its IEnds
proofs (planned: per-unit scratch = N table `(n+1)^2` + `5^j` table + meta cells; phase A builds
tables, Din = N n m, allpos flag; stride loop only if allpos; row loop decodes with `h2q3m3st`
steps; write -1 if any `q ≠ m`).
`h2q3m3dig`/`ordc`/`ctr`/`st`: `h2q3m3st` is the machine's per-step state `(rest, q, acc)`; theorem `h2q3m3st_word`
says that after `n` steps from the code of `w` it is `(0, cnt w, rk w)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open APSPResearch.Mix

noncomputable section

/-- The digit of `rest` at weight `pw` (greedy, at most 4). -/
def h2q3m3dig (rest pw : ℕ) : ℕ :=
  if 4*pw ≤ rest then 4 else if 3*pw ≤ rest then 3 else if 2*pw ≤ rest then 2
  else if pw ≤ rest then 1 else 0

/-- Letter code to the position in `ltrs`. -/
def h2q3m3ordc (a : ℕ) : ℕ := if a = 2 then 3 else if a = 3 then 2 else a

/-- The contribution of a non-none letter of position `ordc`, with `q` nones above, `t` below. -/
def h2q3m3ctr (t q o : ℕ) : ℕ :=
  (if 1 ≤ q then h2q3m3N t (q-1) else 0)+(o-1)*h2q3m3N t q

/-- The state after `t` steps: `(rest, q, acc)`. -/
def h2q3m3st (n code : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (code, 0, 0)
  | t+1 =>
    let s := h2q3m3st n code t
    let a := h2q3m3dig s.1 (5^(n-1-t))
    (s.1-a*5^(n-1-t), if a = 0 then s.2.1+1 else s.2.1,
      if a = 0 then s.2.2 else s.2.2+h2q3m3ctr t s.2.1 (h2q3m3ordc a))

theorem h2q3m3dig_le (r pw : ℕ) : h2q3m3dig r pw ≤ 4 := by
  unfold h2q3m3dig; split_ifs <;> omega

theorem h2q3m3dig_mul (r pw : ℕ) : h2q3m3dig r pw*pw ≤ r := by
  unfold h2q3m3dig; split_ifs <;> omega

theorem h2q3m3dig_lt (r pw : ℕ) (h : r < 5*pw) : r-h2q3m3dig r pw*pw < pw := by
  unfold h2q3m3dig; split_ifs <;> omega

theorem h2q3m3dig_scale (l r pw : ℕ) (hl : l < 5) :
    h2q3m3dig (l+5*r) (5*pw) = h2q3m3dig r pw := by
  unfold h2q3m3dig
  have h1 : 4*(5*pw) ≤ l+5*r ↔ 4*pw ≤ r := by omega
  have h2 : 3*(5*pw) ≤ l+5*r ↔ 3*pw ≤ r := by omega
  have h3 : 2*(5*pw) ≤ l+5*r ↔ 2*pw ≤ r := by omega
  have h4 : 5*pw ≤ l+5*r ↔ pw ≤ r := by omega
  simp only [h1, h2, h3, h4]

theorem h2q3m3dig_small (l : ℕ) (hl : l < 5) : h2q3m3dig l 1 = l := by
  unfold h2q3m3dig; split_ifs <;> omega

theorem h2q3m3st_succ_cons (n l c : ℕ) (hl : l < 5) (hc : c < 5^n) :
    ∀ t ≤ n, h2q3m3st (n+1) (l+5*c) t =
      ((h2q3m3st n c t).1*5+l, (h2q3m3st n c t).2) ∧ (h2q3m3st n c t).1 < 5^(n-t) := by
  intro t
  induction t with
  | zero => intro _; exact ⟨by simp [h2q3m3st]; ring, by simpa [h2q3m3st] using hc⟩
  | succ t ih =>
    intro ht
    obtain ⟨e, hlt⟩ := ih (by omega)
    have hp : 5^(n-t) = 5*5^(n-1-t) := by
      rw [show n-t = (n-1-t)+1 by omega, pow_succ]; ring
    have hq : n+1-1-t = (n-1-t)+1 := by omega
    simp only [h2q3m3st]
    rw [e, hq]
    rcases hS : h2q3m3st n c t with ⟨r, q, acc⟩
    rw [hS] at hlt
    simp only at hlt ⊢
    have h5 : 5^(n-1-t+1) = 5*5^(n-1-t) := by ring
    rw [h5, show r*5+l = l+5*r by ring, h2q3m3dig_scale _ _ _ hl]
    have hm := h2q3m3dig_mul r (5^(n-1-t))
    have hlt' : r < 5*5^(n-1-t) := by rw [← hp]; exact hlt
    have hd := h2q3m3dig_lt r _ hlt'
    refine ⟨?_, ?_⟩
    · have e2 : h2q3m3dig r (5^(n-1-t))*(5*5^(n-1-t)) = 5*(h2q3m3dig r (5^(n-1-t))*5^(n-1-t)) := by ring
      rw [e2]
      congr 1
      omega
    · rw [show n-(t+1) = n-1-t by omega]; exact hd

theorem h2q3m3_letter_lt (l : Ltr) : h2QLetter l < 5 := by
  rcases l with _ | ⟨_ | _, _ | _⟩ <;> simp [h2QLetter]

theorem h2q3m3_letter_zero (l : Ltr) : h2QLetter l = 0 ↔ l = none := by
  rcases l with _ | ⟨_ | _, _ | _⟩ <;> simp [h2QLetter]

theorem h2q3m3_ordc (l : Ltr) : h2q3m3ordc (h2QLetter l) = h2q3m3ord l := by
  rcases l with _ | ⟨_ | _, _ | _⟩ <;> simp [h2QLetter, h2q3m3ordc, h2q3m3ord, ltrs]

theorem h2q3m3_code_cons {n : ℕ} (l : Ltr) (v : Word n) :
    h2Q3WordCode (Fin.cons l v : Word (n+1)) = h2QLetter l+5*h2Q3WordCode v := by
  unfold h2Q3WordCode
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp [pow_succ, mul_comm, mul_left_comm, mul_assoc]

theorem h2q3m3_code_lt : ∀ {n : ℕ} (w : Word n), h2Q3WordCode w < 5^n
  | 0, w => by simp [h2Q3WordCode]
  | n+1, w => by
    obtain ⟨l, v, rfl⟩ : ∃ l v, w = (Fin.cons l v : Word (n+1)) :=
      ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
    rw [h2q3m3_code_cons]
    have := h2q3m3_letter_lt l
    have := h2q3m3_code_lt v
    rw [pow_succ]; omega

theorem h2q3m3st_word : ∀ {n : ℕ} (w : Word n),
    h2q3m3st n (h2Q3WordCode w) n = (0, h2q3m3cnt w, h2q3m3rk n w)
  | 0, w => by simp [h2q3m3st, h2Q3WordCode, h2q3m3cnt, privSet, h2q3m3rk]
  | n+1, w => by
    obtain ⟨l, v, rfl⟩ : ∃ l v, w = (Fin.cons l v : Word (n+1)) :=
      ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
    have ih := h2q3m3st_word v
    have hl := h2q3m3_letter_lt l
    obtain ⟨e, hlt⟩ := h2q3m3st_succ_cons n (h2QLetter l) (h2Q3WordCode v) hl
      (h2q3m3_code_lt v) n le_rfl
    rw [h2q3m3_code_cons]
    rw [ih] at e
    simp only [h2q3m3st, Nat.sub_self, pow_zero] at hlt ⊢
    rw [e]
    simp only [h2q3m3rk, h2q3m3cnt_cons, Fin.cons_zero, Fin.tail_cons, Nat.add_sub_cancel,
      zero_mul, zero_add, show n+1-1-n = 0 by omega, pow_zero, h2q3m3dig_small _ hl,
      Nat.sub_self, one_mul]
    rw [h2q3m3_ordc]
    by_cases hn : l = none
    · have := (h2q3m3_letter_zero l).mpr hn
      subst hn; simp [h2QLetter]
    · have := mt (h2q3m3_letter_zero l).mp hn
      simp [hn, this, h2q3m3ctr]; ring

/-- The profile list of a unit is the none-count list for `h - Σρ` (or empty). -/
theorem h2q3m3_prof_link (U : UnitSpec) (ρ : Fin (U.L+1) → ℕ) :
    h2Q3MProf U ρ = if ∑ d, ρ d ≤ U.h then h2q3m3prof U.n (U.h-∑ d, ρ d) else [] := by
  unfold h2Q3MProf h2q3m3prof
  split_ifs with h
  · apply List.filter_congr
    intro w _
    unfold h2q3m3cnt
    rw [Bool.decide_congr (by omega : (privSet w).card + ∑ d, ρ d = U.h ↔ (privSet w).card = U.h - ∑ d, ρ d)]
  · rw [List.filter_eq_nil_iff]
    intro w _
    rw [decide_eq_true_iff]
    omega

end

end Frontier
end APSPResearch


end

/-! ### merged from `FrontierH2_Q3_MargM3Sm` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bidx` (M3): straight-line blocks with conditional sets and calls with effects

A variant of the `Sl` blocks (`FrontierH2_Q3_CsrJobsLaySl`): registers are naturals; extra steps
`cset c x e` (`if c then x := e`) and `stm1 a e` (`mem[a] := e - 1` in `ℤ`); a call has a
result, a new memory and a new live set given by functions of its arguments and the memory.
The model's live set `r` is only a lower bound of the actual one.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Register tests. -/
inductive Cn
  | lt (a b : Expr)
  | eq (a b : Expr)

def Cn.cond : Cn → Cond
  | .lt a b => .lt a b
  | .eq a b => .eq a b

def Cn.b (ρ : ℕ → ℕ) : Cn → Bool
  | .lt a b => decide (slEv ρ a < slEv ρ b)
  | .eq a b => decide (slEv ρ a = slEv ρ b)

def Cn.ok (ρ : ℕ → ℕ) (B : ℕ) : Cn → Prop
  | .lt a b => slRok ρ B a ∧ slRok ρ B b
  | .eq a b => slRok ρ B a ∧ slRok ρ B b

def Cn.cost : Cn → ℕ
  | .lt a b => a.cost+b.cost+1
  | .eq a b => a.cost+b.cost+1

inductive Sm
  | set (x : ℕ) (e : Expr)
  | ld (x : ℕ) (a : Expr)
  | st (a e : Expr)
  | stm1 (a e : Expr)
  | cset (c : Cn) (x : ℕ) (e : Expr)
  | call (p : ℕ) (args : List Expr) (x : ℕ)

def Sm.stmt : Sm → Stmt
  | .set x e => .set x e
  | .ld x a => .set x (M a)
  | .st a e => .store a e
  | .stm1 a e => .store a (e -' k 1)
  | .cset c x e => .ite c.cond (.set x e) .skip
  | .call p args x => .call p args x

theorem Cn.cond_cost (c : Cn) : c.cond.cost = c.cost := by cases c <;> rfl

def smStmt : List Sm → Stmt
  | [] => .skip
  | s :: l => s.stmt ;; smStmt l

/-- The oracles of the calls: result, memory, live set, time. -/
structure SmEnv where
  O : ℕ → List ℕ → (ℕ → ℤ) → ℕ
  Mf : ℕ → List ℕ → (ℕ → ℤ) → (ℕ → ℤ)
  Rf : ℕ → List ℕ → Set ℤ → Set ℤ
  Tc : ℕ → List ℕ → ℕ

section Sem

variable (E : SmEnv)

def Sm.step : Sm → SlSt → SlSt
  | .set x e, s => ⟨Function.update s.ρ x (slEv s.ρ e), s.μ, s.r⟩
  | .ld x a, s => ⟨Function.update s.ρ x (s.μ (slEv s.ρ a)).toNat, s.μ, s.r⟩
  | .st a e, s => ⟨s.ρ, Function.update s.μ (slEv s.ρ a) (slEv s.ρ e), insert ((slEv s.ρ a : ℕ) : ℤ) s.r⟩
  | .stm1 a e, s => ⟨s.ρ, Function.update s.μ (slEv s.ρ a) ((slEv s.ρ e : ℤ)-1),
      insert ((slEv s.ρ a : ℕ) : ℤ) s.r⟩
  | .cset c x e, s => ⟨if c.b s.ρ then Function.update s.ρ x (slEv s.ρ e) else s.ρ, s.μ, s.r⟩
  | .call p args x, s => ⟨Function.update s.ρ x (E.O p (args.map (slEv s.ρ)) s.μ),
      E.Mf p (args.map (slEv s.ρ)) s.μ, E.Rf p (args.map (slEv s.ρ)) s.r⟩

def Sm.ok (lim : Limits) (P : Program) (d B : ℕ) : Sm → SlSt → Prop
  | .set _ e, s => slRok s.ρ B e
  | .ld _ a, s => slRok s.ρ B a ∧ slEv s.ρ a < lim.space ∧ ((slEv s.ρ a : ℕ) : ℤ) ∈ s.r ∧
      0 ≤ s.μ (slEv s.ρ a)
  | .st a e, s => slRok s.ρ B a ∧ slRok s.ρ B e ∧ slEv s.ρ a < lim.space
  | .stm1 a e, s => slRok s.ρ B a ∧ slRok s.ρ B e ∧ slEv s.ρ a < lim.space ∧ slEv s.ρ e ≤ B ∧
      1 ≤ B
  | .cset c x e, s => c.ok s.ρ B ∧ (c.b s.ρ = true → slRok s.ρ B e)
  | .call p args _, s => (∀ e ∈ args, slRok s.ρ B e) ∧ d < lim.depth ∧
      s.r ⊆ E.Rf p (args.map (slEv s.ρ)) s.r ∧ ∀ r0, s.r ⊆ r0 →
      IMeets lim P p (d+1) ((args.map (slEv s.ρ)).map (fun z : ℕ => (z : ℤ))) s.μ r0
        (E.Tc p (args.map (slEv s.ρ)))
        fun ret μ' r' => ret = ((E.O p (args.map (slEv s.ρ)) s.μ : ℕ) : ℤ) ∧
          μ' = E.Mf p (args.map (slEv s.ρ)) s.μ ∧ E.Rf p (args.map (slEv s.ρ)) s.r ⊆ r'

def Sm.cost : Sm → SlSt → ℕ
  | .set _ e, _ => e.cost+1
  | .ld _ a, _ => a.cost+2
  | .st a e, _ => a.cost+e.cost+1
  | .stm1 a e, _ => a.cost+e.cost+3
  | .cset c _ e, _ => c.cost+e.cost+2
  | .call p args _, s => (args.map Expr.cost).sum+2+E.Tc p (args.map (slEv s.ρ))

def smRun : List Sm → SlSt → SlSt
  | [], s => s
  | a :: l, s => smRun l (a.step E s)

def smOk (lim : Limits) (P : Program) (d B : ℕ) : List Sm → SlSt → Prop
  | [], _ => True
  | a :: l, s => a.ok E lim P d B s ∧ smOk lim P d B l (a.step E s)

def smCost : List Sm → SlSt → ℕ
  | [], _ => 0
  | a :: l, s => a.cost E s+smCost l (a.step E s)

end Sem

section Lemmas

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem Cn.iends_ite {σ : State} {r : Set ℤ} {ρ : ℕ → ℕ} (c : Cn) (hB : (B : ℤ) ≤ lim.word)
    (hσ : ∀ x, σ.loc x = (ρ x : ℤ)) (hc : c.ok ρ B) :
    c.cond.Safe lim σ ∧ OracleNativeConditionReads σ r c.cond ∧
      (c.cond.Holds σ ↔ c.b ρ = true) := by
  cases c with
  | lt a b =>
    have ha := slEsr (r := r) hσ hB a hc.1
    have hb := slEsr (r := r) hσ hB b hc.2
    refine ⟨⟨ha.1, hb.1⟩, ⟨ha.2.2, hb.2.2⟩, ?_⟩
    simp only [Cond.Holds, Cn.cond, Cn.b, decide_eq_true_eq, ha.2.1, hb.2.1]
    exact_mod_cast Iff.rfl
  | eq a b =>
    have ha := slEsr (r := r) hσ hB a hc.1
    have hb := slEsr (r := r) hσ hB b hc.2
    refine ⟨⟨ha.1, hb.1⟩, ⟨ha.2.2, hb.2.2⟩, ?_⟩
    simp only [Cond.Holds, Cn.cond, Cn.b, decide_eq_true_eq, ha.2.1, hb.2.1]
    exact_mod_cast Iff.rfl

theorem Sm.iends (hB : (B : ℤ) ≤ lim.word) (a : Sm) (s : SlSt) (r0 : Set ℤ) (hr : s.r ⊆ r0)
    (h : a.ok E lim P d B s) :
    IEnds lim P d a.stmt s.σ r0 (a.cost E s) fun σ' r' =>
      σ' = (a.step E s).σ ∧ (a.step E s).r ⊆ r' := by
  have hσ : ∀ x, s.σ.loc x = (s.ρ x : ℤ) := fun x => rfl
  cases a with
  | set x e =>
    have he := slEsr (r := r0) hσ hB e h
    refine IEnds.set he.1 he.2.2 (by simp [Sm.cost]) ?_
    rw [he.2.1]
    refine ⟨?_, hr⟩
    simp only [Sm.step, SlSt.σ, State.mk.injEq, and_true]
    exact update_σ_loc s x _
  | ld x a =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have ha := slEsr (r := r0) hσ hB a h1
    have hreg := slRok_reg _ _ a h1
    refine IEnds.set (e := M a) ⟨ha.1, ?_⟩ ?_ (by simp [Sm.cost]) ?_
    · rw [ha.2.1]; exact ⟨by positivity, by exact_mod_cast h2⟩
    · exact ⟨ha.2.2, by rw [ha.2.1]; exact hr h3⟩
    · have hv : (M a).val s.σ = s.μ (slEv s.ρ a) := by
        simp only [Expr.val, ha.2.1, Int.toNat_natCast]; rfl
      rw [hv]
      refine ⟨?_, hr⟩
      simp only [Sm.step, SlSt.σ, State.mk.injEq, and_true]
      funext y
      by_cases hy : y = x
      · subst hy; simp [Function.update_apply]; omega
      · simp [Function.update_apply, hy]
  | st a e =>
    obtain ⟨h1, h2, h3⟩ := h
    have ha := slEsr (r := r0) hσ hB a h1
    have he := slEsr (r := r0) hσ hB e h2
    refine IEnds.store ha.1 he.1 ?_ ha.2.2 he.2.2 (by simp [Sm.cost]) ?_
    · rw [ha.2.1]; exact ⟨by positivity, by exact_mod_cast h3⟩
    · rw [ha.2.1, he.2.1, Int.toNat_natCast]
      exact ⟨rfl, Set.insert_subset_insert hr⟩
  | stm1 a e =>
    obtain ⟨h1, h2, h3, h3', h4⟩ := h
    have ha := slEsr (r := r0) hσ hB a h1
    have he := slEsr (r := r0) hσ hB e h2
    have hb : (slEv s.ρ e : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h3') hB
    have h1' : (1 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h4) hB
    have hk : ESR lim s.σ r0 (k 1) 1 := by simpa using ESR.const (lim := lim) (σ := s.σ) (r := r0) (n := 1) h1'
    have hs := ESR.sub he hk (by rw [abs_le]; constructor <;> omega)
    refine IEnds.store ha.1 hs.1 ?_ ha.2.2 hs.2.2 (by simp [Sm.cost, Expr.cost]; omega) ?_
    · rw [ha.2.1]; exact ⟨by positivity, by exact_mod_cast h3⟩
    · rw [ha.2.1, hs.2.1, Int.toNat_natCast]
      exact ⟨rfl, Set.insert_subset_insert hr⟩
  | cset c x e =>
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hs, hrd, hh⟩ := Cn.iends_ite (r := r0) c hB hσ h1
    refine IEnds.ite hs hrd (fun ht => ?_) (fun ht => ?_) (by simp only [Sm.cost, Cn.cond_cost]; omega)
    · have hcb := hh.mp ht
      have he := slEsr (r := r0) hσ hB e (h2 hcb)
      refine IEnds.set he.1 he.2.2 ?_ ?_
      · simp only [Sm.cost, Cn.cond_cost]; omega
      · rw [he.2.1]
        refine ⟨?_, hr⟩
        simp only [Sm.step, hcb, ite_true, SlSt.σ, State.mk.injEq, and_true]
        exact update_σ_loc s x _
    · have hcb : c.b s.ρ = false := by
        cases hb : c.b s.ρ
        · rfl
        · exact absurd (hh.mpr hb) ht
      refine IEnds.skip ⟨?_, hr⟩
      simp [Sm.step, hcb, SlSt.σ]
  | call p args x =>
    obtain ⟨h1, h2, -, h3⟩ := h
    refine IEnds.call (args := args) (vals := (args.map (slEv s.ρ)).map (fun z : ℕ => (z : ℤ)))
      (T' := E.Tc p (args.map (slEv s.ρ)))
      (R := fun ret μ' r' => ret = ((E.O p (args.map (slEv s.ρ)) s.μ : ℕ) : ℤ) ∧
          μ' = E.Mf p (args.map (slEv s.ρ)) s.μ ∧ E.Rf p (args.map (slEv s.ρ)) s.r ⊆ r')
      (hp := h3 r0 hr) (fun e he => (slEsr (r := r0) hσ hB e (h1 e he)).1) ?_
      (fun e he => (slEsr (r := r0) hσ hB e (h1 e he)).2.2) h2 (by simp [Sm.cost]) ?_
    · rw [List.map_map]
      refine List.map_congr_left fun e he => ?_
      simp only [Function.comp]
      exact (slEsr (r := r0) hσ hB e (h1 e he)).2.1
    · rintro ret μ' r' ⟨rfl, rfl, hr'⟩
      refine ⟨?_, hr'⟩
      simp only [Sm.step, SlSt.σ, State.mk.injEq, and_true]
      exact update_σ_loc s x _

end Lemmas

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM3SmLoops` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bidx` (M3): counting loops and sequences over the `Sm` blocks
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def Sm.dest : Sm → Option ℕ
  | .set x _ => some x
  | .ld x _ => some x
  | .st _ _ => none
  | .stm1 _ _ => none
  | .cset _ x _ => some x
  | .call _ _ x => some x

section Loops

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem smIEnds (hB : (B : ℤ) ≤ lim.word) : ∀ (l : List Sm) (s : SlSt) (r0 : Set ℤ), s.r ⊆ r0 →
    smOk E lim P d B l s → IEnds lim P d (smStmt l) s.σ r0 (smCost E l s) fun σ' r' =>
      σ' = (smRun E l s).σ ∧ (smRun E l s).r ⊆ r'
  | [], s, r0, hr, _ => IEnds.skip ⟨rfl, hr⟩
  | a :: l, s, r0, hr, ⟨h1, h2⟩ => by
      refine IEnds.seq _ (Sm.iends E hB a s r0 hr h1) ?_ (by simp [smCost])
      rintro σ' r' ⟨rfl, hr'⟩
      refine (smIEnds hB l (a.step E s) r' hr' h2).mono (by simp [smCost]) ?_
      exact fun σ' r' h => h

theorem Sm.step_ρ_ne (a : Sm) (s : SlSt) {x : ℕ} (h : a.dest ≠ some x) :
    (a.step E s).ρ x = s.ρ x := by
  cases a <;> simp_all [Sm.dest, Sm.step, Function.update_apply, Ne.symm]
  split_ifs <;> simp_all [Function.update_apply, Ne.symm]

theorem smRun_ρ_ne : ∀ (l : List Sm) (s : SlSt) {x : ℕ}, (∀ a ∈ l, a.dest ≠ some x) →
    (smRun E l s).ρ x = s.ρ x
  | [], s, x, _ => rfl
  | a :: l, s, x, h => by
      rw [smRun, smRun_ρ_ne l _ (fun b hb => h b (by simp [hb])), Sm.step_ρ_ne E a s (h a (by simp))]

theorem smRun_append (l1 l2 : List Sm) (s : SlSt) :
    smRun E (l1 ++ l2) s = smRun E l2 (smRun E l1 s) := by
  induction l1 generalizing s with
  | nil => rfl
  | cons a l ih => simp [smRun, ih]

def smIter (body : List Sm) (i : ℕ) (s0 : SlSt) : ℕ → SlSt
  | 0 => { s0 with ρ := Function.update s0.ρ i 0 }
  | j+1 =>
    let s1 := smRun E body (smIter body i s0 j)
    { s1 with ρ := Function.update s1.ρ i (j+1) }

theorem smIter_counter (body : List Sm) (i : ℕ) (s0 : SlSt) (hb : ∀ a ∈ body, a.dest ≠ some i) :
    ∀ j, (smIter E body i s0 j).ρ i = j
  | 0 => by simp [smIter]
  | j+1 => by simp [smIter]

theorem smFor_iends (hB : (B : ℤ) ≤ lim.word) (i : ℕ) (hi : Expr) (n : ℕ) (body : List Sm)
    (s0 : SlSt) (r0 : Set ℤ) (hr0 : s0.r ⊆ r0) (hbody : ∀ a ∈ body, a.dest ≠ some i)
    (hhi : ∀ j ≤ n, slRok (smIter E body i s0 j).ρ B hi ∧ slEv (smIter E body i s0 j).ρ hi = n)
    (hok : ∀ j < n, smOk E lim P d B body (smIter E body i s0 j)) (hn : (n : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for i hi (smStmt body)) s0.σ r0
      ((∑ j ∈ Finset.range n, (hi.cost+smCost E body (smIter E body i s0 j)+7))+hi.cost+5)
      fun σ' r' => σ' = (smIter E body i s0 n).σ ∧ (smIter E body i s0 n).r ⊆ r' := by
  refine IEnds.forVar (fun j σ r => σ = (smIter E body i s0 j).σ ∧ (smIter E body i s0 j).r ⊆ r) n
    (fun j => smCost E body (smIter E body i s0 j)) ?_ ?_ ?_ ?_ hn le_rfl
  · refine ⟨?_, hr0⟩
    simp only [smIter, SlSt.σ, State.mk.injEq, and_true]
    exact (update_σ_loc s0 i 0)
  · rintro j σ r hj hc ⟨rfl, hr⟩
    refine (smIEnds E hB body _ r hr (hok j hj)).mono le_rfl ?_
    rintro σ' r' ⟨rfl, hr'⟩
    have hc' : (smRun E body (smIter E body i s0 j)).ρ i = j := by
      rw [smRun_ρ_ne E body _ hbody]; exact smIter_counter E body i s0 hbody j
    refine ⟨?_, ?_, hr'⟩
    · simpa [SlSt.σ] using congrArg (fun z : ℕ => (z : ℤ)) hc'
    · simp only [smIter, SlSt.σ, State.mk.injEq, and_true]
      exact (update_σ_loc (smRun E body (smIter E body i s0 j)) i (j+1))
  · rintro σ r _ ⟨h1, h2⟩; exact ⟨h1, h2⟩
  · rintro j σ r hj hc ⟨rfl, hr⟩
    have := slEsr (r := r) (lim := lim) (σ := (smIter E body i s0 j).σ)
      (fun x => rfl) hB hi (hhi j hj).1
    rw [(hhi j hj).2] at this
    exact ⟨this.1, this.2.1, this.2.2⟩

/-- `pre ; for ; post`. -/
theorem smProc3_iends (hB : (B : ℤ) ≤ lim.word) (pre post body : List Sm) (i : ℕ) (hi : Expr) (n : ℕ)
    (s0 : SlSt) (r0 : Set ℤ) (hr0 : s0.r ⊆ r0) (hpre : smOk E lim P d B pre s0)
    (hbody : ∀ a ∈ body, a.dest ≠ some i)
    (hhi : ∀ j ≤ n, slRok (smIter E body i (smRun E pre s0) j).ρ B hi ∧
      slEv (smIter E body i (smRun E pre s0) j).ρ hi = n)
    (hok : ∀ j < n, smOk E lim P d B body (smIter E body i (smRun E pre s0) j))
    (hpost : smOk E lim P d B post (smIter E body i (smRun E pre s0) n))
    (hn : (n : ℤ) ≤ lim.word) :
    IEnds lim P d (smStmt pre ;; (Stmt.for i hi (smStmt body) ;; smStmt post)) s0.σ r0
      (smCost E pre s0 +
        (((∑ j ∈ Finset.range n, (hi.cost+smCost E body (smIter E body i (smRun E pre s0) j)+7))+hi.cost+5) +
        smCost E post (smIter E body i (smRun E pre s0) n)))
      fun σ' r' => σ' = (smRun E post (smIter E body i (smRun E pre s0) n)).σ ∧
        (smRun E post (smIter E body i (smRun E pre s0) n)).r ⊆ r' := by
  refine IEnds.seq _ (smIEnds E hB pre s0 r0 hr0 hpre) ?_ (by omega)
  rintro σ1 r1 ⟨rfl, hr1⟩
  refine IEnds.seq _ (smFor_iends E hB i hi n body (smRun E pre s0) r1 hr1 hbody hhi hok hn) ?_
    (by omega)
  rintro σ2 r2 ⟨rfl, hr2⟩
  refine (smIEnds E hB post _ r2 hr2 hpost).mono (by omega) ?_
  exact fun _ _ h => h

end Loops

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM3Lib` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bidx` (M3): helpers for procedures `pre ; for ; post` over the `Sm` blocks
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The cells `[a, a+l)` as a set of addresses. -/
def m3cells (a l : ℕ) : Set ℤ := {z | (a : ℤ) ≤ z ∧ z < a+l}

theorem m3frame (l : List ℕ) : frame (l.map (fun z : ℕ => (z : ℤ))) = fun x => ((l.getD x 0 : ℕ) : ℤ) := by
  funext x
  simp only [frame, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[x]? <;> simp

/-- The initial state of a procedure on the arguments `l`. -/
def m3init (l : List ℕ) (μ : ℕ → ℤ) (r : Set ℤ) : SlSt := ⟨fun x => l.getD x 0, μ, r⟩

theorem m3init_σ (l : List ℕ) (μ : ℕ → ℤ) (r : Set ℤ) :
    (m3init l μ r).σ = ⟨frame (l.map (fun z : ℕ => (z : ℤ))), μ⟩ := by
  simp [m3init, SlSt.σ, m3frame]

theorem m3_ofnat_le {lim : Limits} {x : ℕ} (h : (x : ℤ) ≤ lim.word) : x ≤ lim.word.toNat := by omega

/-- The final state of `pre ; for ; post`. -/
def m3fin (E : SmEnv) (pre body post : List Sm) (i n : ℕ) (s0 : SlSt) : SlSt :=
  smRun E post (smIter E body i (smRun E pre s0) n)

/-- The cost of `pre ; for ; post`. -/
def m3cost (E : SmEnv) (pre body post : List Sm) (i : ℕ) (hi : Expr) (n : ℕ) (s0 : SlSt) : ℕ :=
  smCost E pre s0 +
    (((∑ j ∈ Finset.range n, (hi.cost+smCost E body (smIter E body i (smRun E pre s0) j)+7))+hi.cost+5) +
    smCost E post (smIter E body i (smRun E pre s0) n))

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem m3proc3_imeets {p : ℕ} (hB : (B : ℤ) ≤ lim.word) (pre post body : List Sm) (i : ℕ) (hi : Expr)
    (n : ℕ) (vals : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hp : P[p]? = some (smStmt pre ;; (Stmt.for i hi (smStmt body) ;; smStmt post)))
    (hpre : smOk E lim P d B pre (m3init vals μ r0))
    (hbody : ∀ a ∈ body, a.dest ≠ some i)
    (hhi : ∀ j ≤ n, slRok (smIter E body i (smRun E pre (m3init vals μ r0)) j).ρ B hi ∧
      slEv (smIter E body i (smRun E pre (m3init vals μ r0)) j).ρ hi = n)
    (hok : ∀ j < n, smOk E lim P d B body (smIter E body i (smRun E pre (m3init vals μ r0)) j))
    (hpost : smOk E lim P d B post (smIter E body i (smRun E pre (m3init vals μ r0)) n))
    (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d (vals.map (fun z : ℕ => (z : ℤ))) μ r0
      (m3cost E pre body post i hi n (m3init vals μ r0))
      fun ret μ' r' => ret = (((m3fin E pre body post i n (m3init vals μ r0)).ρ 0 : ℕ) : ℤ) ∧
        μ' = (m3fin E pre body post i n (m3init vals μ r0)).μ ∧
        (m3fin E pre body post i n (m3init vals μ r0)).r ⊆ r' := by
  refine IMeets.of_body hp ?_
  have h := smProc3_iends E hB pre post body i hi n (m3init vals μ r0) r0 (Set.Subset.refl _) hpre
    hbody hhi hok hpost hn
  rw [m3init_σ] at h
  refine h.mono le_rfl ?_
  rintro σ' r' ⟨rfl, hr⟩
  exact ⟨rfl, rfl, hr⟩

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_MargM3Zero` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bidx` (M3): the zeroing loop `mem[a..a+len) := 0`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Frame `[a, len, j]`. -/
def h2q3m3ZeroBody : List Sm := [.st (v 0 +' v 2) (k 0)]
def h2q3m3Zero : Stmt :=
  smStmt [] ;; (Stmt.for 2 (v 1) (smStmt h2q3m3ZeroBody) ;; smStmt [])

/-- The memory after zeroing `[a, a+j)`. -/
def m3zeroMem (μ : ℕ → ℤ) (a j : ℕ) : ℕ → ℤ :=
  fun z => if a ≤ z ∧ z < a+j then 0 else μ z

section

variable {lim : Limits} {P : Program} {d : ℕ} (E : SmEnv)

theorem m3zero_iter (a len : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ len, (smIter E h2q3m3ZeroBody 2 (smRun E [] (m3init [a, len] μ r0)) j).ρ 0 = a ∧
      (smIter E h2q3m3ZeroBody 2 (smRun E [] (m3init [a, len] μ r0)) j).ρ 1 = len ∧
      (smIter E h2q3m3ZeroBody 2 (smRun E [] (m3init [a, len] μ r0)) j).ρ 2 = j ∧
      (smIter E h2q3m3ZeroBody 2 (smRun E [] (m3init [a, len] μ r0)) j).μ = m3zeroMem μ a j ∧
      r0 ⊆ (smIter E h2q3m3ZeroBody 2 (smRun E [] (m3init [a, len] μ r0)) j).r ∧
      m3cells a j ⊆ (smIter E h2q3m3ZeroBody 2 (smRun E [] (m3init [a, len] μ r0)) j).r := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter, smRun, m3init]
    refine ⟨by simp, by simp, by simp, ?_, Set.Subset.refl _, ?_⟩
    · funext z; simp [m3zeroMem]
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      omega
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, hm, hr, hc⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E h2q3m3ZeroBody 2 (smRun E [] (m3init [a, len] μ r0)) j = s at *
    simp only [smRun, h2q3m3ZeroBody, Sm.step, slEv, Function.update_apply, h0, h1, h2]
    refine ⟨by simp, by simp, by simp, ?_, fun z hz => Set.mem_insert_of_mem _ (hr hz), ?_⟩
    · funext z
      by_cases hz : z = a+j
      · subst hz
        simp [m3zeroMem]
      · rw [Function.update_of_ne hz, hm]; simp only [m3zeroMem]
        by_cases h3 : a ≤ z ∧ z < a+(j+1)
        · rw [if_pos ⟨h3.1, by omega⟩, if_pos h3]
        · rw [if_neg (by omega), if_neg h3]
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      by_cases h : z = ((a+j : ℕ) : ℤ)
      · subst h; exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ (hc ?_)
        simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega

theorem h2q3m3Zero_cost (s0 : SlSt) (n : ℕ) :
    m3cost E [] h2q3m3ZeroBody [] 2 (v 1) n s0 = 13*n+6 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, h2q3m3ZeroBody, Finset.sum_const]
  ring

theorem h2q3m3Zero_imeets (E : SmEnv) {p : ℕ} {B : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3m3Zero)
    (a len : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hsp : a+len ≤ lim.space) (hsB : lim.space ≤ B)
    (hn : (len : ℤ) ≤ lim.word) :
    IMeets lim P p d [(a : ℤ),(len : ℤ)] μ r0 (13*len+6)
      fun ret μ' r' => ret = (a : ℤ) ∧ μ' = m3zeroMem μ a len ∧ r0 ⊆ r' ∧ m3cells a len ⊆ r' := by
  have hit := m3zero_iter E a len μ r0
  refine (m3proc3_imeets (d := d) E hB [] [] h2q3m3ZeroBody 2 (v 1) len [a, len] μ r0 hp
    ?_ ?_ ?_ ?_ ?_ hn).mono (by rw [h2q3m3Zero_cost]) ?_
  · trivial
  · simp [h2q3m3ZeroBody, Sm.dest]
  · intro j hj
    exact ⟨trivial, by simp only [slEv]; exact (hit j hj).2.1⟩
  · intro j hj
    obtain ⟨h0, h1, h2, hm, hr, hc⟩ := hit j hj.le
    generalize smIter E h2q3m3ZeroBody 2 (smRun E [] (m3init [a, len] μ r0)) j = s at h0 h1 h2 hm hr hc ⊢
    simp only [smOk, h2q3m3ZeroBody, Sm.ok, Sm.step, slRok, slEv, h0, h1, h2, and_true]
    exact ⟨⟨trivial, trivial, by omega⟩, by omega, by omega⟩
  · trivial
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, -, -, hm, hr, hc⟩ := hit len le_rfl
    simp only [m3fin, smRun] at h1 h2 h3 h0 hm hr hc
    exact ⟨by rw [h1, h0], by rw [h2, hm], hr.trans h3, hc.trans h3⟩

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierP_Cover_Catalog` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Part P-cover-2: the good-catalog phase

The phase body runs the layout prelude `pcLayoutPre` and then calls `pcCatalogMainBody`. That
procedure fills a scratch region at `tabBase`, builds the powers table and the scan context,
runs `selectorGoodCatalogConcrete` on the loaded locator matrices, stores the count at `catBase`
and writes the stripped masks after it.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

/-! ## The library -/

/-- The 26 procedures of the concrete scan, entry (`collect`) at `b`. -/
def pcScanLib (b : ℕ) : Program :=
  [selectorBuildGoodCatalogBody (b+1),
   selectorInitVisitSubsetsBody (b+2) (b+3),
   selectorSubsetSuffixBody,
   selectorVisitSubsetsBody (b+4) (b+5),
   selectorEmitMaskVisitBody (b+9) (b+8),
   selectorSubsetStepBody (b+6) (b+7),
   selectorSubsetPivotBody,
   selectorSubsetSuffixBody,
   selectorAppendMaskTagBody,
   selectorGoodCatalogVisitorBody (b+10),
   selectorGoodCandidateTestBody (b+11) (b+12),
   selectorGoodPrepareCandidateBody (b+13) (b+14) (b+15),
   selectorGoodRestrictionTestBody (b+16) (b+18),
   fillBody,
   walshSupportScatterBody,
   selectorGoodComplementBody,
   selectorGoodRestrictionBody (b+17),
   selectorGoodRestrictionRowBody,
   selectorGoodBinaryDeterminantBody (b+19),
   selectorGoodBinaryStageBody (b+20) (b+21) (b+24),
   selectorGoodBinaryPivotBody,
   selectorGoodBinaryMaybeSwapBody (b+22),
   selectorGoodBinarySwapBody (b+23),
   copyBody,
   selectorGoodBinaryEliminateBody (b+25),
   selectorGoodBinaryRowAddBody]

def pcScanLib_links {P : Program} {b : ℕ} (h : Installed P b (pcScanLib b)) :
    SelectorGoodCatalogScanLinks P b := by
  have c (i : ℕ) (hi : i < 26) : P[b+i]? = (pcScanLib b)[i]? := h i (by simpa [pcScanLib] using hi)
  exact
    { visit := b+1, init := b+2, loop := b+3, emit := b+4, step := b+5, pivot := b+6,
      suffix := b+7, sink := b+8, test := b+9
      collectCode := by simpa [pcScanLib] using c 0 (by omega)
      visitCode := by simpa [pcScanLib] using c 1 (by omega)
      initCode := by simpa [pcScanLib] using c 2 (by omega)
      loopCode := by simpa [pcScanLib] using c 3 (by omega)
      emitCode := by simpa [pcScanLib] using c 4 (by omega)
      stepCode := by simpa [pcScanLib] using c 5 (by omega)
      pivotCode := by simpa [pcScanLib] using c 6 (by omega)
      suffixCode := by simpa [pcScanLib] using c 7 (by omega)
      sinkCode := by simpa [pcScanLib] using c 8 (by omega)
      tester :=
        { tester := b+10, prepare := b+11, test := b+12, fill := b+13, scatter := b+14,
          complement := b+15, restrict := b+16, row := b+17, determinant := b+18,
          stage := b+19, find := b+20, chooseSwap := b+21, swap := b+22, copy := b+23,
          eliminate := b+24, addRow := b+25
          visitor := by simpa [pcScanLib] using c 9 (by omega)
          testerCode := by simpa [pcScanLib] using c 10 (by omega)
          prepareCode := by simpa [pcScanLib] using c 11 (by omega)
          fillCode := by simpa [pcScanLib] using c 13 (by omega)
          scatterCode := by simpa [pcScanLib] using c 14 (by omega)
          complementCode := by simpa [pcScanLib] using c 15 (by omega)
          testCode := by simpa [pcScanLib] using c 12 (by omega)
          restrictCode := by simpa [pcScanLib] using c 16 (by omega)
          rowCode := by simpa [pcScanLib] using c 17 (by omega)
          determinantCode := by simpa [pcScanLib] using c 18 (by omega)
          stageCode := by simpa [pcScanLib] using c 19 (by omega)
          findCode := by simpa [pcScanLib] using c 20 (by omega)
          chooseSwapCode := by simpa [pcScanLib] using c 21 (by omega)
          swapCode := by simpa [pcScanLib] using c 22 (by omega)
          copyCode := by simpa [pcScanLib] using c 23 (by omega)
          eliminateCode := by simpa [pcScanLib] using c 24 (by omega)
          addRowCode := by simpa [pcScanLib] using c 25 (by omega) } }

/-- The main procedure's arguments, read from the layout registers 13..21. -/
def pcCatalogArgExprs : List Expr :=
  let S := v 21
  let ctx := S +' v 14
  let sites := ctx +' k 18
  let dst := sites +' v 13
  let cursor := dst +' v 18
  [v 19,v 13,v 14,v 15,v 18,v 20,S,ctx,sites,dst,cursor,cursor +' k 1,
    v 14 +' k 18 +' v 13 +' v 18 +' k 1 +' (v 14 *' v 14 +' k 4 *' v 14)]

/-- The phase body. -/
def pcCatalogPhaseBody (b : ℕ) : Stmt :=
  .seq (pcLayoutPre (b+1)) (.call (b+6) pcCatalogArgExprs 0)

/-- The phase library, phase body at `b`. -/
def pcCatalogLib (b : ℕ) : Program :=
  [pcCatalogPhaseBody b] ++ pcLayoutLib ++
    [pcCatalogMainBody (b+7) (b+8) (b+9) (b+10) (b+36),fillBody,walshFrequencyPowersBody,
      pcCtxBody] ++ pcScanLib (b+10) ++ [pcStripBody]

/-! ## The catalog enumeration -/

theorem pcCatalogReady_of {m k : ℕ} (Mx : BinaryLocatorMatrixPair m k) {mem : ℕ → ℤ} {cat : ℕ}
    (hVals : ∀ i (hi : i < (selectorGoodCatalogPrefix (selectorGoodLocatorTag Mx)
      ((m+k).choose m)).length),
      mem (cat+1+i) = (selectorGoodCatalogPrefix (selectorGoodLocatorTag Mx) ((m+k).choose m))[i]-1) :
    ∃ blockAt : ℕ → WalshBandBlock m k,
      (∀ j < (selectorGoodLocatorFamily Mx).card, blockAt j ∈ selectorGoodLocatorFamily Mx ∧
        mem (cat+1+j) = (selectorPhysicalGoodMask (blockAt j) : ℤ)) ∧
      ∀ Q ∈ selectorGoodLocatorFamily Mx, ∃ j < (selectorGoodLocatorFamily Mx).card, blockAt j = Q := by
  classical
  set tags := selectorGoodCatalogPrefix (selectorGoodLocatorTag Mx) ((m+k).choose m) with htags
  have hLen : tags.length = (selectorGoodLocatorFamily Mx).card := selectorGoodLocatorCatalog_card Mx
  have hFind (j : ℕ) (hj : j < tags.length) :
      ∃ Q ∈ selectorGoodLocatorFamily Mx, tags[j] = (selectorPhysicalGoodMask Q : ℤ)+1 :=
    (selectorGoodCatalog_mem Mx tags[j]).mp (List.getElem_mem hj)
  let dflt : WalshBandBlock m k := ⟨(Finset.univ : Finset (Fin m)).map (Fin.castAddEmb k), by simp⟩
  let blockAt : ℕ → WalshBandBlock m k := fun j =>
    if hj : j < tags.length then Classical.choose (hFind j hj) else dflt
  have hAt (j : ℕ) (hj : j < tags.length) : blockAt j ∈ selectorGoodLocatorFamily Mx ∧
      tags[j] = (selectorPhysicalGoodMask (blockAt j) : ℤ)+1 := by
    simp only [blockAt,hj,↓reduceDIte]
    exact Classical.choose_spec (hFind j hj)
  refine ⟨blockAt,fun j hj => ?_,fun Q hQ => ?_⟩
  · rw [← hLen] at hj
    refine ⟨(hAt j hj).1,?_⟩
    rw [hVals j hj,(hAt j hj).2]
    ring
  · obtain ⟨j,hj⟩ := List.mem_iff_getElem.mp ((selectorGoodCatalog_mem Mx _).mpr ⟨Q,hQ,rfl⟩)
    obtain ⟨hj,hEq⟩ := hj
    refine ⟨j,hLen ▸ hj,selectorPhysicalGoodMask.injective ?_⟩
    have h := (hAt j hj).2.symm.trans hEq
    exact_mod_cast add_right_cancel h

/-! ## Time -/

/-- Closing a cover-phase clock: `t₁ ≤ A·(Y+1)`, `c ≤ B·N+e`, `N ≤ Y` give
`t₁+(k+c) ≤ C·(Y+1)` once `A+B+k+e ≤ C`. -/
theorem pcClockClose {t1 c k e Y N A B C : ℕ} (ht : t1 ≤ A*(Y+1)) (hc : c ≤ B*N+e) (hN : N ≤ Y)
    (hC : A+B+k+e ≤ C) : t1+(k+c) ≤ C*(Y+1) := by
  have h1 : B*N ≤ B*Y := Nat.mul_le_mul_left _ hN
  have h2 : (A+B+k+e)*(Y+1) ≤ C*(Y+1) := Nat.mul_le_mul_right _ hC
  have h3 : k ≤ k*(Y+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h4 : e ≤ e*(Y+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h5 : (A+B+k+e)*(Y+1) = A*(Y+1)+B*Y+B+k*(Y+1)+e*(Y+1) := by ring
  omega

theorem pcVisitorTime_le (n : ℕ) : selectorGoodCatalogVisitorTime n n ≤ 100000*(n+1)^3 := by
  have := selectorGoodBinaryDeterminantTime_le n
  unfold selectorGoodCatalogVisitorTime selectorGoodCandidateTestTime selectorGoodPrepareCandidateTime
    selectorGoodRestrictionTestTime selectorGoodRestrictionTime selectorGoodRestrictionRowTime
    selectorGoodComplementTime walshSupportScatterTime Light.fillTime
  nlinarith [Nat.zero_le (n*n),Nat.zero_le (n*n*n)]

theorem pcVisitorTime_mono {m k n : ℕ} (hm : m ≤ n) (hk : k ≤ n) :
    selectorGoodCatalogVisitorTime m k ≤ selectorGoodCatalogVisitorTime n n := by
  unfold selectorGoodCatalogVisitorTime selectorGoodCandidateTestTime selectorGoodPrepareCandidateTime
    selectorGoodRestrictionTestTime selectorGoodRestrictionTime selectorGoodRestrictionRowTime
    selectorGoodBinaryDeterminantTime selectorGoodBinaryStageTime selectorGoodBinaryPivotTime
    selectorGoodBinarySwapTime selectorGoodBinaryEliminateTime selectorGoodBinaryRowAddTime
    selectorGoodComplementTime walshSupportScatterTime Light.fillTime Light.copyTime
  have hmk : m+k ≤ n+n := by omega
  gcongr

theorem pcCatalogMainTime_le (m k : ℕ) :
    pcCatalogMainTime m k ≤ 200000*((m+k).choose m*(m+k+1)^3) := by
  set n := m+k
  set c := n.choose m
  have hc : 1 ≤ c := Nat.choose_pos (by omega)
  have hV : selectorGoodCatalogVisitorTime m k ≤ 100000*(n+1)^3 :=
    (pcVisitorTime_mono (by omega) (by omega)).trans (pcVisitorTime_le n)
  unfold pcCatalogMainTime selectorGoodCatalogConcreteTime pcScanLen selectorGoodCandidateScratch
  change 16*m+c*(selectorGoodCatalogVisitorTime m k+60*m+215)+100+
    13*(n+18+m+c+1+(n*n+4*n))+45*c+30*n+1000 ≤ _
  have h1 : n*n ≤ (n+1)^3 := by nlinarith
  have h2 : n+1 ≤ (n+1)^3 := by nlinarith
  have h3 : c*(n+1) ≤ c*(n+1)^3 := Nat.mul_le_mul_left _ h2
  have h4 : (n+1)^3 ≤ c*(n+1)^3 := Nat.le_mul_of_pos_left _ hc
  have h5 : c*selectorGoodCatalogVisitorTime m k ≤ c*(100000*(n+1)^3) := Nat.mul_le_mul_left _ hV
  have h6 : c ≤ c*(n+1)^3 := Nat.le_mul_of_pos_right _ (by positivity)
  have h7 : c*(m+1) ≤ c*(n+1) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

theorem pcCube_le (M : ℕ) : (M+1)^3 ≤ 8*4^M := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · norm_num
    · have h : (M+1+1)^3 ≤ 4*(M+1)^3 := by nlinarith [Nat.zero_le (M*M)]
      have h4 : 4^(M+1) = 4*4^M := by rw [pow_succ]; ring
      rw [h4]
      omega

theorem pcCatalogPhaseMainTime_le {M k n : ℕ} (hW : M+k ≤ 11*M) (h13 : (2^M)^13 ≤ 65536*n^2) :
    pcCatalogMainTime M k ≤ 2^48*n^2 := by
  have hT := pcCatalogMainTime_le M k
  have hCap : (M+k).choose M ≤ 2^(11*M) :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hW)
  have hCube : (M+k+1)^3 ≤ 1331*(8*4^M) := by
    have h1 : (M+k+1)^3 ≤ (11*(M+1))^3 := Nat.pow_le_pow_left (by omega) 3
    have h2 := pcCube_le M
    calc (M+k+1)^3 ≤ (11*(M+1))^3 := h1
      _ = 1331*(M+1)^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h2
  have hPow : 2^(11*M)*4^M = (2^M)^13 := by
    rw [show (4 : ℕ) = 2^2 by norm_num,← pow_mul,← pow_add,← pow_mul]; ring_nf
  calc pcCatalogMainTime M k ≤ 200000*((M+k).choose M*(M+k+1)^3) := hT
    _ ≤ 200000*(2^(11*M)*(1331*(8*4^M))) := by gcongr
    _ = 2129600000*(2^(11*M)*4^M) := by ring
    _ = 2129600000*(2^M)^13 := by rw [hPow]
    _ ≤ 2129600000*(65536*n^2) := Nat.mul_le_mul_left _ h13
    _ ≤ 2^48*n^2 := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)

/-- Cells used by the phase above `ptr`, through the layout and the scan scratch at `tabBase`. -/
theorem pcCatalogCells_le {n M k L1 : ℕ} (hL : L1 ≤ n+1) (hW : M+k ≤ 11*M) (h4M : 4^M ≤ 2*n)
    (h2W : 2^(M+k) ≤ (2*n)^4) :
    18*L1+(M+k)*(M+k)+1+(M+k).choose M+2^M*(M+k).choose M+
      ((M+k)+18+M+(M+k).choose M+1+((M+k)*(M+k)+4*(M+k))) ≤ 2^20*(n+1)^5 := by
  set W := M+k
  set C := W.choose M
  have hC : C ≤ 16*n^4 := (Nat.choose_le_two_pow _ _).trans (h2W.trans_eq (by ring))
  have hA : 2^M ≤ 2*n := (Nat.pow_le_pow_left (by norm_num) M).trans h4M
  have hM : M ≤ 2*n := (Nat.lt_two_pow_self).le.trans hA
  have hWn : W ≤ 22*n := by omega
  have hWW : W*W ≤ 484*(n*n) := by nlinarith
  have hAC : 2^M*C ≤ 32*n^5 := by
    calc 2^M*C ≤ (2*n)*(16*n^4) := Nat.mul_le_mul hA hC
      _ = 32*n^5 := by ring
  set N := n+1
  have hn1 : n ≤ N^5 := by
    have : N ≤ N^5 := Nat.le_self_pow (by norm_num) N
    omega
  have hn2 : n*n ≤ N^5 := by
    have : n*n ≤ N^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    exact this.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hn4 : n^4 ≤ N^5 :=
    (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hn5 : n^5 ≤ N^5 := Nat.pow_le_pow_left (by omega) 5
  have hN : 1 ≤ N^5 := Nat.one_le_pow _ _ (by omega)
  omega

theorem pcParN_le (ps : List ℕ) : parN ps+1 ≤ (ps.map (·+1)).prod := by
  cases ps with
  | nil => simp [parN]
  | cons p ps =>
    simp only [parN,List.getElem?_cons_zero,Option.getD_some,List.map_cons,List.prod_cons]
    have : 1 ≤ (ps.map (·+1)).prod := by
      apply Nat.one_le_iff_ne_zero.mpr
      simp [List.prod_eq_zero_iff]
    nlinarith

/-- The phase's need: the layout and the scan scratch, and 20 call levels. -/
def pcCatalogNeed (pars : List ℕ) : Need :=
  { word := 0, cells := 2^20*(parN pars+1)^5, depth := 20 }

theorem pcCatalogNeed_poly : PolyNeedN pcCatalogNeed := by
  refine ⟨20,5,fun ps => ?_⟩
  have h := pcParN_le ps
  have h5 : (parN ps+1)^5 ≤ (ps.map (·+1)).prod^5 := Nat.pow_le_pow_left h 5
  have h1 : 1 ≤ (parN ps+1)^5 := Nat.one_le_pow _ _ (by omega)
  simp only [pcCatalogNeed,polyBound]
  refine ⟨Nat.zero_le _,Nat.mul_le_mul_left _ h5,?_⟩
  have : 20 ≤ 2^20 := by norm_num
  nlinarith

set_option linter.unusedSimpArgs false in
/-- The main procedure's arguments from the layout registers. -/
theorem pcCatalogArgs_ok {lim : Limits} {σ : State} {mat m k cat S : ℕ}
    (h19 : σ.loc 19 = mat) (h13 : σ.loc 13 = m) (h14 : σ.loc 14 = ((m+k : ℕ) : ℤ))
    (h15 : σ.loc 15 = k) (h18 : σ.loc 18 = ((m+k).choose m : ℕ)) (h20 : σ.loc 20 = cat)
    (h21 : σ.loc 21 = S) (hRoom : S+pcScanLen m k ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 18 ≤ lim.word) :
    pcCatalogArgExprs.map (·.val σ) = pcCatalogMainArgs mat m k cat S ∧
      ∀ e ∈ pcCatalogArgExprs, e.Safe lim σ ∧ oracleNativeRegisterExpr e = true := by
  set n := m+k with hn
  set cap := n.choose m with hcap
  have e3 : pcScanLen m k = n+18+m+cap+1+(n*n+4*n) := rfl
  have e2 : selectorGoodCandidateScratch n = n*n+4*n := rfl
  have hR : ((S+pcScanLen m k : ℕ) : ℤ) ≤ lim.word := by
    have := Nat.cast_le (α := ℤ) |>.mpr hRoom
    omega
  rw [e3] at hR
  push_cast at hR
  have hnn : (0 : ℤ) ≤ (n : ℤ)*n := by positivity
  refine ⟨?_,?_⟩
  · simp only [pcCatalogArgExprs,pcCatalogMainArgs,List.map_cons,List.map_nil,Expr.val,Op.eval,
      h19,h13,h14,h15,h18,h20,h21]
    clear_value n cap
    subst hn hcap
    push_cast
    simp only [List.cons.injEq,and_true,true_and]
    simp only [selectorGoodCandidateScratch]
    push_cast
    ring
  · intro e he
    simp only [pcCatalogArgExprs,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [Expr.Safe,Expr.val,Op.eval,oracleNativeRegisterExpr,Bool.and_true,
        and_true,true_and,h19,h13,h14,h15,h18,h20,h21,abs_le] <;>
      push_cast at * <;> omega

/-! ## The phase -/

/-- The phase's time constant. -/
abbrev pcCatalogC : ℕ := 2^49

set_option maxHeartbeats 4000000 in
theorem pcCatalog_spec (base : ℕ) (P : Program) (hInst : Installed P base (pcCatalogLib base))
    (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source mem : ℕ → ℤ) (live : Set ℤ) (fr ptr : ℕ)
    (hIn : InputFacts x hp lim source mem live fr) (_hptr : freeBase x hp fr ≤ ptr)
    (hNeed : (pcCatalogNeed (foldedScratchOracleTask.pars x)).Ok lim ptr d)
    (hPre : PCLocatorsReady x hp ptr mem live) :
    ∃ body, P[base+0]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ),
        t ≤ cheapTime pcCatalogC (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body ⟨frame (coverArgVals x hp fr ptr),mem⟩ out t
          live live' ∧
        PCCatalogReady x hp ptr out.mem live' ∧
        ∀ z, (z < ptr ∨ (ptr+pcRoom x ≤ z ∧ z < pcCatBase x hp ptr)) → out.mem z = mem z := by
  -- code
  obtain ⟨hI1,hIStrip⟩ := frontierP_installed_append hInst
  obtain ⟨hI2,hIScan⟩ := frontierP_installed_append hI1
  obtain ⟨hI3,hIMain⟩ := frontierP_installed_append hI2
  obtain ⟨hI4,hILay⟩ := frontierP_installed_append hI3
  have hBody : P[base+0]? = some (pcCatalogPhaseBody base) := by simpa using hI4 0 (by simp)
  have hLay : Installed P (base+1) pcLayoutLib := by simpa using hILay
  have hM (i : ℕ) (hi : i < 4) := hIMain i (by simpa using hi)
  have hMainCode : P[base+6]? = some (pcCatalogMainBody (base+7) (base+8) (base+9) (base+10)
      (base+36)) := by simpa [pcLayoutLib] using hM 0 (by omega)
  have hFill : P[base+7]? = some fillBody := by simpa [pcLayoutLib] using hM 1 (by omega)
  have hPowCode : P[base+8]? = some walshFrequencyPowersBody := by
    simpa [pcLayoutLib] using hM 2 (by omega)
  have hCtxCode : P[base+9]? = some pcCtxBody := by simpa [pcLayoutLib] using hM 3 (by omega)
  have L : SelectorGoodCatalogScanLinks P (base+10) :=
    pcScanLib_links (by simpa [pcLayoutLib,Nat.add_assoc] using hIScan)
  have hStripCode : P[base+36]? = some pcStripBody := by
    simpa [pcLayoutLib,pcScanLib,Nat.add_assoc] using hIStrip 0 (by simp)
  refine ⟨_,hBody,?_⟩
  -- sizes
  have hs : 1 ≤ x.s := hIn.pre.2.1
  obtain ⟨_,hW11',_,h4M',h2W',_,h13',_⟩ := pcLayout_size x hp hn hs hIn.guard.2
  set M := mid x hp with hMdef
  set K := outer x hp with hKdef
  have hW11 : M+K ≤ 11*M := hW11'
  have h4M : 4^M ≤ 2*x.n := h4M'
  have h2W : 2^(M+K) ≤ (2*x.n)^4 := h2W'
  have h13 : (2^M)^13 ≤ 65536*x.n^2 := h13'
  have hWdef : pcW x hp = M+K := rfl
  have hCapdef : pcCap x hp = (M+K).choose M := rfl
  have hpn : parN (foldedScratchOracleTask.pars x) = x.n := rfl
  have hCells : ptr+2^20*(x.n+1)^5 ≤ lim.space := by
    have := hNeed.cells
    simpa [pcCatalogNeed,hpn] using this
  have hDepthN : d+20 ≤ lim.depth := by simpa [pcCatalogNeed] using hNeed.depth
  have hSpace := hIn.space
  have hL1 : Nat.log 2 x.n+1 ≤ x.n+1 := by
    have := Nat.log_le_self 2 x.n
    omega
  have hCellsLe := pcCatalogCells_le (M := M) (k := K) hL1 hW11 h4M h2W
  have hTabEq : pcTabBase x hp ptr =
      ptr+(18*(Nat.log 2 x.n+1)+(M+K)*(M+K)+1+(M+K).choose M) := by
    simp only [pcTabBase,pcCatBase,pcMatBase,pcRoom,hWdef,hCapdef]; ring
  have hScrEq : pcScrBase x hp ptr = pcTabBase x hp ptr+2^M*(M+K).choose M := rfl
  have hScrRoom : pcScrBase x hp ptr ≤ lim.space := by
    rw [hScrEq,hTabEq]
    omega
  have hScanRoom : pcTabBase x hp ptr+pcScanLen M K ≤ lim.space := by
    have e3 : pcScanLen M K = (M+K)+18+M+(M+K).choose M+1+((M+K)*(M+K)+4*(M+K)) := rfl
    rw [e3,hTabEq]
    omega
  have hWordBig : (2*x.n : ℤ)^132 ≤ lim.word := hIn.word
  have hTwo : (2 : ℤ) ≤ 2*x.n := by have : (1 : ℤ) ≤ x.n := by exact_mod_cast hn
                                    omega
  have hPowW : ((2^(M+K) : ℕ) : ℤ) ≤ lim.word := by
    have h1 : ((2^(M+K) : ℕ) : ℤ) ≤ (2*x.n : ℤ)^4 := by exact_mod_cast h2W
    have h2 : (2*x.n : ℤ)^4 ≤ (2*x.n : ℤ)^132 := pow_le_pow_right₀ (by omega) (by norm_num)
    omega
  have hSmall : (18 : ℤ) ≤ lim.word := by
    have h1 : (2 : ℤ)^132 ≤ (2*x.n : ℤ)^132 := pow_le_pow_left₀ (by norm_num) hTwo 132
    have h2 : (18 : ℤ) ≤ 2^132 := by norm_num
    omega
  -- the prelude
  obtain ⟨loc',t1,live1,ht1,hT1,hRegs⟩ := pcLayoutPre_exec (d := d) hn hLay hIn
    (loc := frame (coverArgVals x hp fr ptr)) (fun _ _ => rfl) hScrRoom (by omega)
  obtain ⟨_,h13r,h14r,h15r,_,_,h18r,h19r,h20r,h21r,_⟩ := hRegs
  -- the main call
  set mat := pcMatBase x ptr
  set cat := pcCatBase x hp ptr
  set S := pcTabBase x hp ptr
  have hMatCat : mat+(M+K)*(M+K) ≤ cat := le_rfl
  have hCatS : cat+1+(M+K).choose M ≤ S := le_rfl
  obtain ⟨hv,hArgs⟩ := pcCatalogArgs_ok (σ := ⟨loc',mem⟩) (mat := mat) (m := M) (k := K)
    (cat := cat) (S := S) h19r h13r h14r h15r h18r h20r h21r hScanRoom hSpace hSmall
  have hA : ∀ i q, mem (mat+i.val*(M+K)+q.val) = (((pcΓ x hp).1 i q).val : ℤ) := hPre.1
  have hB : ∀ i q, mem (mat+M*(M+K)+i.val*(M+K)+q.val) = (((pcΓ x hp).2 i q).val : ℤ) := hPre.2.1
  have hMeets := pcCatalogMain_meets (d := d+1) (μ := mem) (pcΓ x hp) hMainCode hFill hPowCode
    hCtxCode L hStripCode (by omega) hSpace (by omega) hPowW hMatCat hCatS hScanRoom hA hB
  obtain ⟨body',hb',σ',c,hExec,hc,hCount,hVals,hKeep⟩ := hMeets
  rw [hMainCode,Option.some.injEq] at hb'
  subst hb'
  obtain ⟨final,hTm,hSpan⟩ := pcCatalogMain_initialized (d := d+1) (pcΓ x hp) hFill hPowCode
    hCtxCode L hStripCode (by omega) hSpace (by omega) hPowW hMatCat hCatS hScanRoom hA hB
    (pcDenseSpan_mono hPre.2.2 hT1.keeps) hExec
  have hCall := OracleNativeInitializedExec.call (lim := lim) (P := P) (d := d)
    (σ := ⟨loc',mem⟩) (x := 0) (r := live1) (args := pcCatalogArgExprs)
    (fun e he => (hArgs e he).1) (fun e he => oracleNativeRegisterExpr_reads (hArgs e he).2 _ _)
    hMainCode (by omega) (by rw [hv]; exact hTm)
  have hCost : (pcCatalogArgExprs.map Expr.cost).sum = 59 := rfl
  rw [hCost] at hCall
  refine ⟨_,_,final,?_,.seq hT1 hCall,?_,?_⟩
  · -- clock
    have hMain := pcCatalogPhaseMainTime_le hW11 h13
    have hX : x.n^2 ≤ x.n^2*(Nat.log 2 x.n+1)^2 := Nat.le_mul_of_pos_right _ (by positivity)
    simp only [cheapTime,hpn] at ht1 ⊢
    exact pcClockClose (e := 0) (N := x.n^2) ht1 (by simpa using hc.trans hMain) hX (by norm_num [pcLayoutC])
  · -- the catalog
    have hLen : (selectorGoodCatalogPrefix (selectorGoodLocatorTag (pcΓ x hp))
        ((M+K).choose M)).length = pcB x hp := selectorGoodLocatorCatalog_card _
    refine ⟨?_,?_,?_⟩
    · change σ'.mem cat = _
      rw [hCount,hLen]
    · exact pcCatalogReady_of (pcΓ x hp) (mem := σ'.mem) (cat := cat) hVals
    · change oracleLightDenseSpan final cat (1+pcB x hp : ℕ)
      rw [← hLen]
      exact hSpan
  · -- frame
    intro z hz
    change σ'.mem z = mem z
    apply hKeep
    simp only [cat,pcCatBase,pcMatBase,pcRoom] at hz ⊢
    omega

/-- (P-cover-2) The good-catalog phase. -/
def pcCatalogPhase : CatalogPhase where
  lib := pcCatalogLib
  entry := 0
  C := pcCatalogC
  need := pcCatalogNeed
  need_poly := pcCatalogNeed_poly
  spec := fun base P hInst lim d x _ hp hn source mem live fr ptr hIn hptr hNeed hPre =>
    pcCatalog_spec base P hInst lim d x hp hn source mem live fr ptr hIn hptr hNeed hPre

theorem frontierPC_catalog_done : type_of% @APSPResearch.Frontier.frontierPC_catalog :=
  ⟨pcCatalogPhase⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aLocGoodLib` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `loc`: the good-table helper `lGood` (library and callee facts)

Library at `b`: `[good, pow2, choose, zero, catMain, fill, powers, ctx, scan (26), strip]`. The
callees `pow2`, `choose` and the zero loop are given as `IMeets` facts.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false

noncomputable section

/-- The argument expressions of the catalog main, from the registers `0..15` of `good`. -/
def h2q3k1lgArgs : List Expr :=
  [v 2, v 0, v 4, v 1, v 8, v 3, v 9, v 10, v 11, v 12, v 13, v 14, v 15]

/-- Registers `0 M, 1 k, 2 lc, 3 scr, 4 W, 5 tab, 6 2^W, 7 zero, 8 cap, 9 S, 10 ctx, 11 sites,
12 dst, 13 cursor, 14 fr, 15 len, 16 ret, 17 count, 18 j, 19 mask`. -/
def h2q3k1lgPre (b : ℕ) : List Sm :=
  [.set 4 (v 0 +' v 1), .set 5 (v 2 +' (v 4 *' v 4)), .call (b+1) [v 4] 6,
   .call (b+3) [v 5, v 6] 7, .call (b+2) [v 4, v 0] 8, .set 9 ((v 3 +' k 1) +' v 8),
   .set 10 (v 9 +' v 4), .set 11 (v 10 +' k 18), .set 12 (v 11 +' v 0), .set 13 (v 12 +' v 8),
   .set 14 (v 13 +' k 1),
   .set 15 ((((((v 4 +' k 18) +' v 0) +' v 8) +' k 1) +' ((v 4 *' v 4) +' (k 4 *' v 4))))]

def h2q3k1lgPre2 : List Sm := [.ld 17 (v 3)]

def h2q3k1lgLoop : List Sm := [.ld 19 ((v 3 +' k 1) +' v 18), .st (v 5 +' v 19) (k 1)]

def h2q3k1lgBody (b : ℕ) : Stmt :=
  smStmt (h2q3k1lgPre b) ;; (.call (b+4) h2q3k1lgArgs 16 ;;
    (smStmt h2q3k1lgPre2 ;; (Stmt.for 18 (v 17) (smStmt h2q3k1lgLoop) ;; smStmt [])))

def h2q3k1lgLib (b : ℕ) : Program :=
  [h2q3k1lgBody b, pcPow2Body, pcChooseBody, h2q3m3Zero,
    pcCatalogMainBody (b+5) (b+6) (b+7) (b+8) (b+34), fillBody, walshFrequencyPowersBody,
    pcCtxBody] ++ pcScanLib (b+8) ++ [pcStripBody]

theorem h2q3k1lgLib_length (b : ℕ) : (h2q3k1lgLib b).length = 35 := by
  simp [h2q3k1lgLib, pcScanLib]

/-- The oracles of the register calls. -/
def h2q3k1lgE (b : ℕ) : SmEnv where
  O p vals _ := if p = b+1 then 2^(vals.getD 0 0) else if p = b+2 then
    (vals.getD 0 0).choose (vals.getD 1 0) else vals.getD 0 0
  Mf p vals μ := if p = b+3 then m3zeroMem μ (vals.getD 0 0) (vals.getD 1 0) else μ
  Rf p vals r := if p = b+3 then r ∪ m3cells (vals.getD 0 0) (vals.getD 1 0) else r
  Tc p vals := if p = b+1 then 12*vals.getD 0 0+20 else if p = b+2 then
    vals.getD 1 0*(20*2^(vals.getD 0 0)+80)+60 else 13*vals.getD 1 0+6

section Callees

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3k1lg_pow2 {p : ℕ} (hp : P[p]? = some pcPow2Body) (e B : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (hB : (B : ℤ) ≤ lim.word) (hBe : 2^e ≤ B) (hB2 : 2 ≤ B) :
    IMeets lim P p d [(e : ℤ)] μ r (12*e+20)
      (fun ret μ' r' => ret = ((2^e : ℕ) : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  have hM : Meets lim P p d [(e : ℤ)] μ (12*e+20) (fun ret out => ret = ((2^e : ℕ) : ℤ) ∧ out = μ) :=
    Meets.of_body hp (pcPow2_ends hB hBe hB2)
  refine (IMeets.of_meets (Rl := fun _ r' => r ⊆ r') hM ?_).mono le_rfl (fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩)
  intro body out t hb he
  rw [hp, Option.some.injEq] at hb
  subst hb
  obtain ⟨r', h⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) he
    (by intro p body hp; simp at hp) (by decide) r
  exact ⟨r', h, h.keeps⟩

theorem h2q3k1lg_choose {p : ℕ} (hp : P[p]? = some pcChooseBody) (T M B : ℕ) (hMT : M ≤ T)
    (μ : ℕ → ℤ) (r : Set ℤ) (hB : (B : ℤ) ≤ lim.word) (hTB : 2^T*(T+2)+T+2 ≤ B) :
    IMeets lim P p d [(T : ℤ), (M : ℤ)] μ r (M*(20*2^T+80)+60)
      (fun ret μ' r' => ret = ((T.choose M : ℕ) : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  have hM : Meets lim P p d [(T : ℤ), (M : ℤ)] μ (M*(20*2^T+80)+60)
      (fun ret out => ret = ((T.choose M : ℕ) : ℤ) ∧ out = μ) :=
    Meets.of_body hp (pcChoose_ends hMT hB hTB)
  refine (IMeets.of_meets (Rl := fun _ r' => r ⊆ r') hM ?_).mono le_rfl (fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩)
  intro body out t hb he
  rw [hp, Option.some.injEq] at hb
  subst hb
  obtain ⟨r', h⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) he
    (by intro p body hp; simp at hp) (by decide) r
  exact ⟨r', h, h.keeps⟩

end Callees

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aLocGoodCat` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `loc`: the good-table helper `lGood` (the catalog call and the masks)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false

noncomputable section

theorem h2q3k1lg_mask_eq {M k : ℕ} (Q : WalshBandBlock M k) :
    selectorPhysicalGoodMask Q = h2q3k1aMask Q.1 := by
  change (walshWordIndex (M+k) (fun i => decide (i ∈ Q.val))).val = _
  rw [oracleLightWalshWordIndex_eq_sum]
  unfold h2q3k1aMask
  simp [Finset.sum_ite_mem]

theorem h2q3k1lg_cat_eq (M k : ℕ) :
    selectorPhysicalGoodCatalog M k = selectorGoodLocatorFamily
      (deterministicBinaryLocatorMatrices M k Finset.univ) := rfl

/-- The catalog main returns `0`. -/
theorem h2q3k1lg_ret0 {lim : Limits} {P : Program} {d t pFill pPow pCtx pScan pStrip : ℕ}
    {σ out : State}
    (h : Exec lim P d (pcCatalogMainBody pFill pPow pCtx pScan pStrip) σ out t) :
    out.loc 0 = 0 := by
  unfold pcCatalogMainBody at h
  cases h with | seq _ h
  cases h with | seq _ h
  cases h with | seq _ h
  cases h with | seq _ h
  cases h with | seq _ h
  cases h with | seq _ h
  cases h with | set hs
  simp [Expr.val]

/-- The result of the catalog main. -/
def h2q3k1lgCatR {m k : ℕ} (Mx : BinaryLocatorMatrixPair m k) (cat : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) :
    ℤ → (ℕ → ℤ) → Set ℤ → Prop :=
  fun ret μ' r' => ret = 0 ∧
    let tags := selectorGoodCatalogPrefix (selectorGoodLocatorTag Mx) ((m+k).choose m)
    μ' cat = (tags.length : ℤ) ∧ (∀ i (hi : i < tags.length), μ' (cat+1+i) = tags[i]-1) ∧
    (∀ z < cat, μ' z = μ z) ∧ oracleLightDenseSpan r' cat (1+tags.length : ℕ) ∧ r ⊆ r'

set_option maxHeartbeats 4000000 in
theorem h2q3k1lg_cat {lim : Limits} {P : Program}
    {e pCat pFill pPow pCtx pScan pStrip mat m k cat S : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (Mx : BinaryLocatorMatrixPair m k)
    (hEntry : P[pCat]? = some (pcCatalogMainBody pFill pPow pCtx pScan pStrip))
    (hFill : P[pFill]? = some fillBody) (hPowCode : P[pPow]? = some walshFrequencyPowersBody)
    (hCtxCode : P[pCtx]? = some pcCtxBody) (L : SelectorGoodCatalogScanLinks P pScan)
    (hStripCode : P[pStrip]? = some pcStripBody)
    (hDepth : e+12 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 17 ≤ lim.word)
    (hWord : ((2^(m+k) : ℕ) : ℤ) ≤ lim.word)
    (hMatCat : mat+(m+k)*(m+k) ≤ cat) (hCatS : cat+1+(m+k).choose m ≤ S)
    (hRoom : S+pcScanLen m k ≤ lim.space)
    (hA : ∀ i q, μ (mat+i.val*(m+k)+q.val) = ((Mx.1 i q).val : ℤ))
    (hB : ∀ i q, μ (mat+m*(m+k)+i.val*(m+k)+q.val) = ((Mx.2 i q).val : ℤ))
    (hMatLive : oracleLightDenseSpan r mat ((m+k)*(m+k) : ℕ)) :
    IMeets lim P pCat e ((pcCatalogMainArgs mat m k cat S)) μ r (pcCatalogMainTime m k)
      (h2q3k1lgCatR Mx cat μ r) := by
  have hM := pcCatalogMain_meets (d := e) (μ := μ) Mx hEntry hFill hPowCode hCtxCode L hStripCode
    hDepth hSpace hSmall hWord hMatCat hCatS hRoom hA hB
  obtain ⟨body, hb, σ', c, hExec, hc, hCount, hVals, hKeep⟩ := hM
  rw [hEntry, Option.some.injEq] at hb
  subst hb
  obtain ⟨final, hTm, hSpan⟩ := pcCatalogMain_initialized (d := e) (ready := r) Mx hFill hPowCode
    hCtxCode L hStripCode hDepth hSpace hSmall hWord hMatCat hCatS hRoom hA hB hMatLive hExec
  exact ⟨_, hEntry, σ', c, final, hTm, hc, h2q3k1lg_ret0 hExec, hCount, hVals, hKeep, hSpan,
    hTm.keeps⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandCatMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bCat`, the math (popcount, the sorted list as a filter)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The popcount. -/
def h2q3k1abPc (m : ℕ) : ℕ := m.bitIndices.length

theorem h2q3k1abPc_zero : h2q3k1abPc 0 = 0 := by simp [h2q3k1abPc]

theorem h2q3k1abPc_step (m : ℕ) (hm : 1 ≤ m) :
    h2q3k1abPc m = h2q3k1abPc (m - 2^(Nat.log 2 m)) + 1 := by
  set a := Nat.log 2 m with ha
  have h1 : 2^a ≤ m := Nat.pow_log_le_self 2 (by omega)
  have h2 : m < 2^(a+1) := Nat.lt_pow_succ_log_self (by norm_num) m
  set r := m - 2^a with hr
  have hrlt : r < 2^a := by rw [hr]; rw [pow_succ] at h2; omega
  have hmr : m = r + 2^a := by omega
  have hmem : ∀ i ∈ r.bitIndices, i < a := by
    intro i hi
    have := Nat.two_pow_le_of_mem_bitIndices hi
    by_contra hc
    have : 2^a ≤ 2^i := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hs : (r.bitIndices ++ [a]).SortedLT := by
    rw [List.sortedLT_iff_pairwise, List.pairwise_append]
    refine ⟨(List.sortedLT_iff_pairwise.mp (Nat.bitIndices_sorted)), by simp, ?_⟩
    intro x hx y hy; simp at hy; subst hy; exact hmem x hx
  have hsum : ((r.bitIndices ++ [a]).map (fun i => 2^i)).sum = m := by
    rw [List.map_append, List.sum_append]; simp [Nat.sum_map_two_pow_bitIndices]; omega
  have := Nat.bitIndices_sum_map_two_pow hs
  rw [hsum] at this
  unfold h2q3k1abPc; rw [this]; simp

theorem h2q3k1abPc_mask {n : ℕ} (Q : Finset (Fin n)) : h2q3k1abPc (h2q3k1aMask Q) = Q.card := by
  have hs : ((Q.map Fin.valEmbedding).sort (· ≤ ·)).SortedLT := Finset.sortedLT_sort _
  have hsum : (((Q.map Fin.valEmbedding).sort (· ≤ ·)).map (fun i => 2^i)).sum = h2q3k1aMask Q := by
    rw [((Finset.sort_perm_toList (Q.map Fin.valEmbedding) (· ≤ ·)).map _).sum_eq, Finset.sum_map_toList]
    simp [h2q3k1aMask]
  have := Nat.bitIndices_sum_map_two_pow hs
  rw [hsum] at this
  unfold h2q3k1abPc; rw [this]; simp

theorem h2q3k1ab_mask_wwi {n : ℕ} (Q : Finset (Fin n)) :
    (walshWordIndex n (fun i => decide (i ∈ Q))).val = h2q3k1aMask Q := by
  rw [oracleLightWalshWordIndex_eq_sum]
  unfold h2q3k1aMask
  simp [Finset.sum_ite_mem]

theorem h2q3k1ab_mask_lt {n : ℕ} (Q : Finset (Fin n)) : h2q3k1aMask Q < 2^n := by
  rw [← h2q3k1ab_mask_wwi]; exact (walshWordIndex n _).isLt

theorem h2q3k1ab_exists_mask {n m : ℕ} (h : m < 2^n) : ∃ Q : Finset (Fin n), h2q3k1aMask Q = m := by
  obtain ⟨b, hb⟩ := (walshWordIndex n).surjective ⟨m, h⟩
  refine ⟨Finset.univ.filter (fun i => b i = true), ?_⟩
  rw [← h2q3k1ab_mask_wwi]
  have : (fun i => decide (i ∈ Finset.univ.filter (fun i => b i = true))) = b := by
    funext i; simp
  rw [this, hb]

/-- The good predicate: a mask of popcount `M` with table entry `1`. -/
def h2q3k1abGd (M : ℕ) (mem : ℕ → ℤ) (g m : ℕ) : Prop := h2q3k1abPc m = M ∧ mem (g+m) = 1

open Classical in
def h2q3k1abSg (M : ℕ) (mem : ℕ → ℤ) (g N : ℕ) : List ℕ :=
  (List.range N).filter (fun m => decide (h2q3k1abGd M mem g m))

theorem h2q3k1ab_sorted_eq {M k g : ℕ} {mem : ℕ → ℤ}
    (H : ∀ Q : WalshBandBlock M k, mem (g+h2q3k1aMask Q.1) =
      if Q ∈ selectorPhysicalGoodCatalog M k then 1 else 0) :
    h2q3k1a2Sorted M k = h2q3k1abSg M mem g (2^(M+k)) := by
  classical
  unfold h2q3k1a2Sorted h2q3k1abSg
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ?_ ?_ ?_
  · exact (Finset.sortedLT_sort _).pairwise
  · exact (List.pairwise_lt_range).filter _ |>.imp id
  · intro a
    simp only [Finset.mem_sort, Finset.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      rw [h2q3k1lg_mask_eq]
      refine ⟨h2q3k1ab_mask_lt _, ?_, ?_⟩
      · rw [h2q3k1abPc_mask, Q.2]
      · rw [H Q, if_pos hQ]
    · rintro ⟨hlt, hpc, hm⟩
      obtain ⟨Q, hQ⟩ := h2q3k1ab_exists_mask hlt
      have hc : Q.card = M := by rw [← h2q3k1abPc_mask, hQ, hpc]
      refine ⟨⟨Q, hc⟩, ?_, by rw [h2q3k1lg_mask_eq]; exact hQ⟩
      have := H ⟨Q, hc⟩
      simp only [hQ, hm] at this
      by_contra hn
      rw [if_neg hn] at this
      exact absurd this (by norm_num)

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandCatPc` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bCat`, the popcount table procedure `pcbuild`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1ab_logstep (j : ℕ) :
    (if j+1 = 2*2^(Nat.log 2 j) then 2*2^(Nat.log 2 j) else 2^(Nat.log 2 j)) = 2^(Nat.log 2 (j+1)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  set a := Nat.log 2 j with ha
  have h1 : 2^a ≤ j := Nat.pow_log_le_self 2 (by omega)
  have h2 : j < 2^(a+1) := Nat.lt_pow_succ_log_self (by norm_num) j
  have e : 2*2^a = 2^(a+1) := by ring
  split_ifs with h
  · have h3 : j+1 = 2^(a+1) := by omega
    rw [e, h3, Nat.log_pow (by norm_num)]
  · have : Nat.log 2 (j+1) = a := by
      rw [Nat.log_eq_iff (by omega)]
      exact ⟨by omega, by omega⟩
    rw [this]

theorem h2q3k1abPc_le : ∀ m : ℕ, h2q3k1abPc m ≤ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [h2q3k1abPc_zero]
    · rw [h2q3k1abPc_step m hm]
      have h1 : 0 < 2^(Nat.log 2 m) := by positivity
      have h2 : 2^(Nat.log 2 m) ≤ m := Nat.pow_log_le_self 2 (by omega)
      have := ih (m - 2^(Nat.log 2 m)) (by omega)
      omega

/-- Frame `[rb, N, j, m, t, tmp, addr]`. -/
def h2q3k1abPcBody : List Sm :=
  [.set 3 (v 2 +' k 1), .cset (.eq (v 3) (v 4 *' k 2)) 4 (v 4 *' k 2),
   .set 6 ((v 0 +' v 3) -' v 4), .ld 5 (v 6), .set 5 (v 5 +' k 1), .st (v 0 +' v 3) (v 5)]

def h2q3k1abPcProc : Stmt :=
  smStmt [.set 4 (k 1)] ;; (Stmt.for 2 (v 1 -' k 1) (smStmt h2q3k1abPcBody) ;; smStmt [])

/-- The memory after `j` rounds. -/
def h2q3k1abPcMem (μ : ℕ → ℤ) (rb j : ℕ) : ℕ → ℤ :=
  fun z => if rb ≤ z ∧ z < rb+j then ((h2q3k1abPc (z-rb) : ℕ) : ℤ) else μ z

section

variable {lim : Limits} {P : Program} {d : ℕ} (E : SmEnv)

theorem h2q3k1ab_pc_st1 (s : SlSt) (j : ℕ) (a2 : s.ρ 2 = j) :
    Sm.step E (.set 3 (v 2 +' k 1)) s = ⟨Function.update s.ρ 3 (j+1), s.μ, s.r⟩ := by
  simp [Sm.step, slEv, a2]

theorem h2q3k1ab_pc_st2 (s : SlSt) (j : ℕ) (a4 : s.ρ 4 = 2^(Nat.log 2 j)) :
    Sm.step E (.cset (.eq (v 3) (v 4 *' k 2)) 4 (v 4 *' k 2)) ⟨Function.update s.ρ 3 (j+1), s.μ, s.r⟩ =
      ⟨Function.update (Function.update s.ρ 3 (j+1)) 4 (2^(Nat.log 2 (j+1))), s.μ, s.r⟩ := by
  have hl := h2q3k1ab_logstep j
  rw [← hl]
  by_cases hc : j+1 = 2*2^(Nat.log 2 j)
  · simp [Sm.step, Cn.b, slEv, hc, a4, mul_comm]
  · simp [Sm.step, Cn.b, slEv, hc, a4, mul_comm]

theorem h2q3k1ab_pc_st3 (s : SlSt) (j rb : ℕ) (a0 : s.ρ 0 = rb) (t' : ℕ) :
    Sm.step E (.set 6 ((v 0 +' v 3) -' v 4))
      ⟨Function.update (Function.update s.ρ 3 (j+1)) 4 t', s.μ, s.r⟩ =
      ⟨Function.update (Function.update (Function.update s.ρ 3 (j+1)) 4 t') 6 (rb+(j+1)-t'), s.μ, s.r⟩ := by
  simp [Sm.step, slEv, a0, Function.update_apply]

theorem h2q3k1ab_pc_st4 (s : SlSt) (j rb : ℕ) (t' : ℕ) :
    Sm.step E (.ld 5 (v 6))
      ⟨Function.update (Function.update (Function.update s.ρ 3 (j+1)) 4 t') 6 (rb+(j+1)-t'), s.μ, s.r⟩ =
      ⟨Function.update (Function.update (Function.update (Function.update s.ρ 3 (j+1)) 4 t') 6
        (rb+(j+1)-t')) 5 (s.μ (rb+(j+1)-t')).toNat, s.μ, s.r⟩ := by
  simp [Sm.step, slEv, Function.update_apply]

theorem h2q3k1ab_pc_body (s : SlSt) (j rb N : ℕ) (a0 : s.ρ 0 = rb)
    (a2 : s.ρ 2 = j) (a4 : s.ρ 4 = 2^(Nat.log 2 j)) :
    ∃ ρ', smRun E h2q3k1abPcBody s = ⟨ρ', Function.update s.μ (rb+(j+1))
      (((s.μ (rb+(j+1)-2^(Nat.log 2 (j+1)))).toNat+1 : ℕ) : ℤ), insert ((rb+(j+1) : ℕ) : ℤ) s.r⟩ ∧
      ρ' 0 = rb ∧ ρ' 2 = j ∧ ρ' 4 = 2^(Nat.log 2 (j+1)) ∧ (∀ x, x ≠ 3 → x ≠ 4 → x ≠ 5 → x ≠ 6 → ρ' x = s.ρ x) := by
  refine ⟨Function.update (Function.update (Function.update (Function.update (Function.update s.ρ 3 (j+1)) 4
    (2^(Nat.log 2 (j+1)))) 6 (rb+(j+1)-2^(Nat.log 2 (j+1)))) 5 ((s.μ (rb+(j+1)-2^(Nat.log 2 (j+1)))).toNat+1)) 5
    ((s.μ (rb+(j+1)-2^(Nat.log 2 (j+1)))).toNat+1), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [smRun, h2q3k1abPcBody, h2q3k1ab_pc_st1 E s j a2, h2q3k1ab_pc_st2 E s j a4,
      h2q3k1ab_pc_st3 E s j rb a0, h2q3k1ab_pc_st4 E s j rb]
    simp [Sm.step, slEv, a0, Function.update_apply]
  · simp [Function.update_apply, a0]
  · simp [Function.update_apply, a2]
  · simp [Function.update_apply]
  · intro x h3 h4 h5 h6; simp [Function.update_apply, h3, h4, h5, h6]

theorem h2q3k1ab_pc_iter (rb N : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (h0 : μ rb = 0) (hN : 1 ≤ N)
    (hr : (rb : ℤ) ∈ r0) :
    ∀ j ≤ N-1, (smIter E h2q3k1abPcBody 2 (smRun E [.set 4 (k 1)] (m3init [rb, N] μ r0)) j).ρ 0 = rb ∧
      (smIter E h2q3k1abPcBody 2 (smRun E [.set 4 (k 1)] (m3init [rb, N] μ r0)) j).ρ 1 = N ∧
      (smIter E h2q3k1abPcBody 2 (smRun E [.set 4 (k 1)] (m3init [rb, N] μ r0)) j).ρ 2 = j ∧
      (smIter E h2q3k1abPcBody 2 (smRun E [.set 4 (k 1)] (m3init [rb, N] μ r0)) j).ρ 4 = 2^(Nat.log 2 j) ∧
      (smIter E h2q3k1abPcBody 2 (smRun E [.set 4 (k 1)] (m3init [rb, N] μ r0)) j).μ =
        h2q3k1abPcMem μ rb (j+1) ∧
      r0 ⊆ (smIter E h2q3k1abPcBody 2 (smRun E [.set 4 (k 1)] (m3init [rb, N] μ r0)) j).r ∧
      m3cells rb (j+1) ⊆ (smIter E h2q3k1abPcBody 2 (smRun E [.set 4 (k 1)] (m3init [rb, N] μ r0)) j).r := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter, smRun, m3init, Sm.step, slEv]
    refine ⟨by simp, by simp, by simp, by simp [Function.update_apply], ?_, Set.Subset.refl _, ?_⟩
    · funext z; simp only [h2q3k1abPcMem]
      by_cases hz : z = rb
      · subst hz; simp [h0, h2q3k1abPc_zero]
      · rw [if_neg (by omega)]
    · intro z hz
      simp only [m3cells, Set.mem_setOf_eq] at hz
      have : z = rb := by omega
      subst this; exact hr
  | succ j ih =>
    intro hj
    obtain ⟨a0, a1, a2, a4, hm, hr1, hc⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E h2q3k1abPcBody 2 (smRun E [.set 4 (k 1)] (m3init [rb, N] μ r0)) j = s at *
    obtain ⟨ρ', hrun, b0, b2, b4, bo⟩ := h2q3k1ab_pc_body E s j rb N a0 a2 a4
    rw [hrun]
    have hpos : 0 < 2^(Nat.log 2 (j+1)) := by positivity
    have hle : 2^(Nat.log 2 (j+1)) ≤ j+1 := Nat.pow_log_le_self 2 (by omega)
    refine ⟨by simpa [b0] using b0, by simpa using (bo 1 (by omega) (by omega) (by omega) (by omega)).trans a1,
      by simp, by simpa [Function.update_apply] using b4, ?_, fun z hz => ?_, fun z hz => ?_⟩
    · funext z
      show Function.update s.μ (rb+(j+1)) _ z = _
      have hrd : s.μ (rb+(j+1)-2^(Nat.log 2 (j+1))) = ((h2q3k1abPc (j+1-2^(Nat.log 2 (j+1))) : ℕ) : ℤ) := by
        rw [hm]; unfold h2q3k1abPcMem
        rw [if_pos ⟨by omega, by omega⟩]
        have e : rb+(j+1)-2^(Nat.log 2 (j+1))-rb = j+1-2^(Nat.log 2 (j+1)) := by omega
        rw [e]
      rw [hrd, Int.toNat_natCast]
      by_cases hz : z = rb+(j+1)
      · subst hz
        simp only [Function.update_self, h2q3k1abPcMem]
        rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left,
          h2q3k1abPc_step (j+1) (by omega)]
      · rw [Function.update_of_ne hz, hm]; unfold h2q3k1abPcMem
        by_cases h3 : rb ≤ z ∧ z < rb+(j+1+1)
        · rw [if_pos ⟨h3.1, by omega⟩, if_pos h3]
        · rw [if_neg (by omega), if_neg h3]
    · exact Set.mem_insert_of_mem _ (hr1 hz)
    · simp only [m3cells, Set.mem_ofPred_eq] at hz
      by_cases h : z = ((rb+(j+1) : ℕ) : ℤ)
      · subst h; exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ (hc ?_)
        simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega

theorem h2q3k1ab_pc_ok {B : ℕ} (s : SlSt) (j rb N : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hj : j+1 ≤ N-1) (hB2 : 2*N ≤ B)
    (hsp : rb+N ≤ lim.space) (hsB : lim.space ≤ B)
    (a0 : s.ρ 0 = rb) (a2 : s.ρ 2 = j) (a4 : s.ρ 4 = 2^(Nat.log 2 j))
    (hm : s.μ = h2q3k1abPcMem μ rb (j+1)) (hc : m3cells rb (j+1) ⊆ s.r) :
    smOk E lim P d B h2q3k1abPcBody s := by
  have hpos : 0 < 2^(Nat.log 2 (j+1)) := by positivity
  have hle : 2^(Nat.log 2 (j+1)) ≤ j+1 := Nat.pow_log_le_self 2 (by omega)
  have hpos0 : 0 < 2^(Nat.log 2 j) := by positivity
  have hle0 : 2^(Nat.log 2 j) ≤ j+1 := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    · exact (Nat.pow_log_le_self 2 (by omega)).trans (by omega)
  have hrd : s.μ (rb+(j+1)-2^(Nat.log 2 (j+1))) = ((h2q3k1abPc (j+1-2^(Nat.log 2 (j+1))) : ℕ) : ℤ) := by
    rw [hm]; unfold h2q3k1abPcMem
    rw [if_pos ⟨by omega, by omega⟩]
    have e : rb+(j+1)-2^(Nat.log 2 (j+1))-rb = j+1-2^(Nat.log 2 (j+1)) := by omega
    rw [e]
  have hpl := h2q3k1abPc_le (j+1-2^(Nat.log 2 (j+1)))
  simp only [smOk, h2q3k1abPcBody, h2q3k1ab_pc_st1 E s j a2, h2q3k1ab_pc_st2 E s j a4,
    h2q3k1ab_pc_st3 E s j rb a0, h2q3k1ab_pc_st4 E s j rb]
  simp only [Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, Function.update_apply, a0, a2, a4]
  simp
  simp only [hrd, Int.toNat_natCast, Nat.cast_nonneg, and_true]
  have hmem : ((rb+(j+1)-2^(Nat.log 2 (j+1)) : ℕ) : ℤ) ∈ s.r := hc (by
    simp only [m3cells, Set.mem_ofPred_eq]; omega)
  refine ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩,
    ⟨by omega, by omega, by omega⟩, ⟨by omega, hmem⟩, ⟨by omega, by omega⟩, by omega, by omega⟩

theorem h2q3k1ab_pc_cost (rb N : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    m3cost E [.set 4 (k 1)] h2q3k1abPcBody [] 2 (v 1 -' k 1) (N-1) (m3init [rb, N] μ r0) ≤ 50*N+20 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, Cn.cost, h2q3k1abPcBody, Finset.sum_const, m3init, slEv]
  omega

theorem h2q3k1ab_pc_imeets (E : SmEnv) {p B : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3k1abPcProc)
    (rb N : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hN : 1 ≤ N) (h0 : μ rb = 0) (hr : (rb : ℤ) ∈ r0)
    (hsp : rb+N ≤ lim.space) (hsB : lim.space ≤ B) (hB2 : 2*N ≤ B) (hn : (N : ℤ) ≤ lim.word) :
    IMeets lim P p d [(rb : ℤ),(N : ℤ)] μ r0 (50*N+20)
      fun ret μ' r' => ret = (rb : ℤ) ∧ μ' = h2q3k1abPcMem μ rb N ∧ r0 ⊆ r' ∧ m3cells rb N ⊆ r' := by
  have hit := h2q3k1ab_pc_iter E rb N μ r0 h0 hN hr
  have hnn : (((N-1 : ℕ)) : ℤ) ≤ lim.word := by
    refine le_trans ?_ hn; exact_mod_cast Nat.sub_le _ _
  refine (m3proc3_imeets (d := d) E hB [.set 4 (k 1)] [] h2q3k1abPcBody 2 (v 1 -' k 1) (N-1) [rb, N] μ r0 hp
    ?_ ?_ ?_ ?_ ?_ hnn).mono (h2q3k1ab_pc_cost E rb N μ r0) ?_
  · simp only [smOk, Sm.ok, slRok, and_true]; omega
  · simp [h2q3k1abPcBody, Sm.dest]
  · intro j hj
    obtain ⟨a0, a1, a2, a4, hm, hr1, hc⟩ := hit j hj
    generalize smIter E h2q3k1abPcBody 2 (smRun E [.set 4 (k 1)] (m3init [rb, N] μ r0)) j = s at a0 a1 a2 a4 hm hr1 hc ⊢
    simp only [slRok, slEv, a1]
    exact ⟨⟨trivial, by omega, by omega, by omega⟩, trivial⟩
  · intro j hj
    obtain ⟨a0, a1, a2, a4, hm, hr1, hc⟩ := hit j hj.le
    generalize smIter E h2q3k1abPcBody 2 (smRun E [.set 4 (k 1)] (m3init [rb, N] μ r0)) j = s at a0 a1 a2 a4 hm hr1 hc ⊢
    exact h2q3k1ab_pc_ok E s j rb N μ r0 hj hB2 hsp hsB a0 a2 a4 hm hc
  · trivial
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨a0, -, -, -, hm, hr1, hc⟩ := hit (N-1) le_rfl
    simp only [m3fin, smRun] at h1 h2 h3 hm hr1 hc a0
    have e : N-1+1 = N := by omega
    rw [e] at hm hc
    exact ⟨by rw [h1, a0], by rw [h2, hm], hr1.trans h3, hc.trans h3⟩

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandCatScanDef` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bCat`, the scan procedure `scan`: code and one round
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Frame `[M, g, sb, rb, N, j, cnt, ·, pcv, x, y, a, ·, e]`: round `j` of the scan. -/
def h2q3k1abScBody : List Sm :=
  [.st (v 2 +' v 6) (k 0), .ld 8 (v 3 +' v 6), .set 9 (v 2 +' v 6),
   .cset (.eq (v 8) (v 0)) 9 (v 1 +' v 6), .ld 10 (v 9), .set 11 (v 3 +' v 6),
   .cset (.eq (v 10) (k 1)) 11 (v 2 +' v 7), .st (v 11) (v 6), .set 13 (k 0),
   .cset (.eq (v 10) (k 1)) 13 (v 7 +' k 1), .stm1 (v 3 +' v 6) (v 13),
   .cset (.eq (v 10) (k 1)) 7 (v 7 +' k 1)]

def h2q3k1abScProc : Stmt :=
  smStmt [] ;; (Stmt.for 6 (v 4) (smStmt h2q3k1abScBody) ;; smStmt [.st (v 2 -' k 1) (v 7)])

/-- The table value of a mask for the scan: the `y` of round `m`. -/
def h2q3k1abY (M : ℕ) (μ : ℕ → ℤ) (g m : ℕ) : ℕ :=
  if h2q3k1abPc m = M then (μ (g+m)).toNat else 0

/-- The memory after the writes of rounds `m < j`, from the initial memory `μ`. -/
def h2q3k1abScMem (M : ℕ) (μ : ℕ → ℤ) (g sb rb j : ℕ) : ℕ → ℤ := fun z =>
  if sb ≤ z ∧ z < sb+j then (((h2q3k1abSg M μ g j)[z-sb]?).getD 0 : ℕ)
  else if rb ≤ z ∧ z < rb+j then
    (if h2q3k1abY M μ g (z-rb) = 1 then (((h2q3k1abSg M μ g (z-rb)).length : ℕ) : ℤ) else -1)
  else μ z

section

variable (E : SmEnv)

theorem h2q3k1ab_sc_body (s : SlSt) (M g sb rb m cnt : ℕ) (a0 : s.ρ 0 = M) (a1 : s.ρ 1 = g)
    (a2 : s.ρ 2 = sb) (a3 : s.ρ 3 = rb) (a6 : s.ρ 6 = m) (a7 : s.ρ 7 = cnt)
    (hpc : s.μ (rb+m) = ((h2q3k1abPc m : ℕ) : ℤ)) (hgs : g ≠ sb) (hrs : rb ≠ sb) :
    (smRun E h2q3k1abScBody s).ρ 0 = M ∧ (smRun E h2q3k1abScBody s).ρ 1 = g ∧
    (smRun E h2q3k1abScBody s).ρ 2 = sb ∧ (smRun E h2q3k1abScBody s).ρ 3 = rb ∧
    (smRun E h2q3k1abScBody s).ρ 4 = s.ρ 4 ∧ (smRun E h2q3k1abScBody s).ρ 6 = m ∧
    (smRun E h2q3k1abScBody s).ρ 7 = (if h2q3k1abY M s.μ g m = 1 then cnt+1 else cnt) ∧
    (smRun E h2q3k1abScBody s).μ =
      (if h2q3k1abY M s.μ g m = 1 then
        Function.update (Function.update (Function.update s.μ (sb+m) 0) (sb+cnt) (m : ℤ)) (rb+m) (cnt : ℤ)
       else Function.update (Function.update s.μ (sb+m) 0) (rb+m) (-1)) ∧
    (smRun E h2q3k1abScBody s).r =
      (if h2q3k1abY M s.μ g m = 1 then insert ((rb+m : ℕ) : ℤ) (insert ((sb+cnt : ℕ) : ℤ) (insert ((sb+m : ℕ) : ℤ) s.r))
       else insert ((rb+m : ℕ) : ℤ) (insert ((rb+m : ℕ) : ℤ) (insert ((sb+m : ℕ) : ℤ) s.r))) := by
  unfold h2q3k1abY
  by_cases hp : h2q3k1abPc m = M
  · by_cases hy : (s.μ (g+m)).toNat = 1
    · simp [smRun, h2q3k1abScBody, Sm.step, slEv, Function.update_apply, Cn.b, a0, a1, a2, a3, a6, a7, hp, hy, hpc, hgs, hrs]
    · simp [smRun, h2q3k1abScBody, Sm.step, slEv, Function.update_apply, Cn.b, a0, a1, a2, a3, a6, a7, hp, hy, hpc, hgs, hrs]
  · simp [smRun, h2q3k1abScBody, Sm.step, slEv, Function.update_apply, Cn.b, a0, a1, a2, a3, a6, a7, hp, hpc, hgs, hrs]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandCatScanMem` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bCat`, the scan memory after one more round
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1ab_Y_iff (M : ℕ) (μ : ℕ → ℤ) (g j : ℕ) :
    h2q3k1abY M μ g j = 1 ↔ h2q3k1abGd M μ g j := by
  unfold h2q3k1abY h2q3k1abGd
  by_cases hp : h2q3k1abPc j = M
  · simp only [hp, if_true, true_and]; omega
  · simp [hp]

theorem h2q3k1ab_sg_succ (M : ℕ) (μ : ℕ → ℤ) (g j : ℕ) :
    h2q3k1abSg M μ g (j+1) = h2q3k1abSg M μ g j ++
      (if h2q3k1abY M μ g j = 1 then [j] else []) := by
  classical
  unfold h2q3k1abSg
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases hy : h2q3k1abY M μ g j = 1
  · have := (h2q3k1ab_Y_iff M μ g j).mp hy
    simp [hy, this]
  · have : ¬ h2q3k1abGd M μ g j := fun h => hy ((h2q3k1ab_Y_iff M μ g j).mpr h)
    simp [hy, this]

theorem h2q3k1ab_sg_len (M : ℕ) (μ : ℕ → ℤ) (g j : ℕ) : (h2q3k1abSg M μ g j).length ≤ j := by
  induction j with
  | zero => simp [h2q3k1abSg]
  | succ j ih => rw [h2q3k1ab_sg_succ]; split_ifs <;> simp <;> omega

theorem h2q3k1ab_getD_none (A : List ℕ) (i : ℕ) (h : A.length ≤ i) : (A[i]?).getD 0 = 0 := by
  rw [List.getElem?_eq_none h]; rfl

theorem h2q3k1ab_getD_snoc (A : List ℕ) (j i : ℕ) :
    ((A ++ [j])[i]?).getD 0 = if i < A.length then (A[i]?).getD 0 else if i = A.length then j else 0 := by
  by_cases h : i < A.length
  · rw [List.getElem?_append_left h, if_pos h]
  · rw [List.getElem?_append_right (by omega), if_neg h]
    by_cases h2 : i = A.length
    · subst h2; simp
    · rw [if_neg h2, List.getElem?_eq_none (by simp; omega)]; rfl

theorem h2q3k1ab_sc_mem_succ (M : ℕ) (μ : ℕ → ℤ) (g sb rb N j : ℕ) (hj : j < N) (hrb : rb = sb+N) :
    (if h2q3k1abY M μ g j = 1 then
      Function.update (Function.update (Function.update (h2q3k1abScMem M μ g sb rb j) (sb+j) 0)
        (sb+(h2q3k1abSg M μ g j).length) (j : ℤ)) (rb+j) (((h2q3k1abSg M μ g j).length : ℕ) : ℤ)
     else Function.update (Function.update (h2q3k1abScMem M μ g sb rb j) (sb+j) 0) (rb+j) (-1)) =
    h2q3k1abScMem M μ g sb rb (j+1) := by
  have hl := h2q3k1ab_sg_len M μ g j
  funext z
  by_cases hy : h2q3k1abY M μ g j = 1
  · simp only [hy, if_true, Function.update_apply]
    simp only [h2q3k1abScMem, h2q3k1ab_sg_succ, hy, if_true, h2q3k1ab_getD_snoc]
    split_ifs <;> first | omega | (simp_all; try omega) | skip
  · simp only [hy, if_false, Function.update_apply]
    simp only [h2q3k1abScMem, h2q3k1ab_sg_succ, hy, if_false, List.append_nil]
    split_ifs <;> first | omega | (simp_all; try omega) | skip

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandCatScanIter` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bCat`, the scan loop invariant
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The facts the scan needs about the initial memory. -/
structure H2q3k1abScHyp (M : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (g sb N : ℕ) : Prop where
  hN : 1 ≤ N
  hg : g+N+1 ≤ sb
  hpc : ∀ m < N, μ (sb+N+m) = ((h2q3k1abPc m : ℕ) : ℤ)
  hnn : ∀ m < N, h2q3k1abPc m = M → 0 ≤ μ (g+m)
  hlive : ∀ m < N, h2q3k1abPc m = M → ((g+m : ℕ) : ℤ) ∈ r0
  hlpc : ∀ m < N, ((sb+N+m : ℕ) : ℤ) ∈ r0

theorem h2q3k1ab_scmem_g (M : ℕ) (μ : ℕ → ℤ) (g sb rb j m : ℕ) (h : g+m < sb) (hr : sb ≤ rb) :
    h2q3k1abScMem M μ g sb rb j (g+m) = μ (g+m) := by
  unfold h2q3k1abScMem
  rw [if_neg (by omega), if_neg (by omega)]

theorem h2q3k1ab_scmem_rb (M : ℕ) (μ : ℕ → ℤ) (g sb rb j : ℕ) (hr : sb+j ≤ rb) :
    h2q3k1abScMem M μ g sb rb j (rb+j) = μ (rb+j) := by
  unfold h2q3k1abScMem
  rw [if_neg (by omega), if_neg (by omega)]

section

variable {lim : Limits} {P : Program} {d : ℕ} (E : SmEnv)

theorem h2q3k1ab_sc_iter (M g sb N : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (H : H2q3k1abScHyp M μ r0 g sb N) :
    ∀ j ≤ N, (smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) j).ρ 0 = M ∧
      (smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) j).ρ 1 = g ∧
      (smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) j).ρ 2 = sb ∧
      (smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) j).ρ 3 = sb+N ∧
      (smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) j).ρ 4 = N ∧
      (smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) j).ρ 6 = j ∧
      (smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) j).ρ 7 =
        (h2q3k1abSg M μ g j).length ∧
      (smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) j).μ =
        h2q3k1abScMem M μ g sb (sb+N) j ∧
      r0 ⊆ (smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) j).r ∧
      m3cells sb j ⊆ (smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) j).r ∧
      m3cells (sb+N) j ⊆ (smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) j).r := by
  obtain ⟨hN, hg, hpc, hnn, hlive, hlpc⟩ := H
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter, smRun, m3init]
    refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp [h2q3k1abSg], ?_,
      Set.Subset.refl _, ?_, ?_⟩
    · funext z; unfold h2q3k1abScMem; rw [if_neg (by omega), if_neg (by omega)]
    · intro z hz; simp only [m3cells, Set.mem_ofPred_eq] at hz; omega
    · intro z hz; simp only [m3cells, Set.mem_ofPred_eq] at hz; omega
  | succ j ih =>
    intro hj
    obtain ⟨a0, a1, a2, a3, a4, a6, a7, hm, hr1, hc1, hc2⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) j = s at *
    have hpcs : s.μ (sb+N+j) = ((h2q3k1abPc j : ℕ) : ℤ) := by
      rw [hm, h2q3k1ab_scmem_rb M μ g sb (sb+N) j (by omega)]; exact hpc j (by omega)
    have hgj : s.μ (g+j) = μ (g+j) := by
      rw [hm]; exact h2q3k1ab_scmem_g M μ g sb (sb+N) j j (by omega) (by omega)
    have hY : h2q3k1abY M s.μ g j = h2q3k1abY M μ g j := by
      unfold h2q3k1abY; rw [hgj]
    obtain ⟨b0, b1, b2, b3, b4, b6, b7, bm, br⟩ :=
      h2q3k1ab_sc_body E s M g sb (sb+N) j (h2q3k1abSg M μ g j).length a0 a1 a2 a3 a6 a7 hpcs (by omega) (by omega)
    rw [hY] at b7 bm br
    refine ⟨by simpa using b0, by simpa using b1, by simpa using b2, by simpa using b3,
      by simpa using b4.trans a4, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h2q3k1ab_sg_succ]
      by_cases hy : h2q3k1abY M μ g j = 1 <;> simp [Function.update_apply, b7, hy]
    · show (smRun E h2q3k1abScBody s).μ = _
      rw [bm, hm]
      exact h2q3k1ab_sc_mem_succ M μ g sb (sb+N) N j (by omega) rfl
    · show r0 ⊆ (smRun E h2q3k1abScBody s).r
      rw [br]; intro z hz; split_ifs <;> simp [hr1 hz]
    · show m3cells sb (j+1) ⊆ (smRun E h2q3k1abScBody s).r
      rw [br]; intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      by_cases h : z = ((sb+j : ℕ) : ℤ)
      · split_ifs <;> simp [h]
      · have : z ∈ m3cells sb j := by simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega
        split_ifs <;> simp [hc1 this]
    · show m3cells (sb+N) (j+1) ⊆ (smRun E h2q3k1abScBody s).r
      rw [br]; intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      by_cases h : z = ((sb+N+j : ℕ) : ℤ)
      · split_ifs <;> simp [h, add_assoc]
      · have : z ∈ m3cells (sb+N) j := by simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega
        split_ifs <;> simp [hc2 this]

theorem h2q3k1ab_sc_ok {B : ℕ} (s : SlSt) (M g sb N j : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (H : H2q3k1abScHyp M μ r0 g sb N) (hj : j < N) (hB2 : 2*N+2 ≤ B)
    (hsp : sb+N+N ≤ lim.space) (hsB : lim.space ≤ B)
    (a0 : s.ρ 0 = M) (a1 : s.ρ 1 = g) (a2 : s.ρ 2 = sb) (a3 : s.ρ 3 = sb+N) (a6 : s.ρ 6 = j)
    (a7 : s.ρ 7 = (h2q3k1abSg M μ g j).length)
    (hm : s.μ = h2q3k1abScMem M μ g sb (sb+N) j) (hr1 : r0 ⊆ s.r) :
    smOk E lim P d B h2q3k1abScBody s := by
  obtain ⟨hN, hg, hpc, hnn, hlive, hlpc⟩ := H
  have hpcs : s.μ (sb+N+j) = ((h2q3k1abPc j : ℕ) : ℤ) := by
    rw [hm, h2q3k1ab_scmem_rb M μ g sb (sb+N) j (by omega)]; exact hpc j (by omega)
  have hgj : s.μ (g+j) = μ (g+j) := by
    rw [hm]; exact h2q3k1ab_scmem_g M μ g sb (sb+N) j j (by omega) (by omega)
  have hl := h2q3k1ab_sg_len M μ g j
  have hle := h2q3k1abPc_le j
  have hN0 : N ≠ 0 := by omega
  have hg0 : g + j ≠ sb + j := by omega
  have hgs : g ≠ sb := by omega
  have h3 : (sb:ℤ)+N+j ∈ s.r := by have := hr1 (hlpc j hj); push_cast at this; exact this
  unfold h2q3k1abY at *
  by_cases hp : h2q3k1abPc j = M
  · have h1 := hnn j hj hp
    have h2 : (g:ℤ)+j ∈ s.r := by have := hr1 (hlive j hj hp); push_cast at this; exact this
    simp [smOk, h2q3k1abScBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, Function.update_apply, a0, a1, a2, a3, a6, a7, hp, hpcs, hgj, hN0, hg0, hgs]
    by_cases hy : (μ (g+j)).toNat = 1
    · simp [hy, Function.update_apply, a0, a1, a2, a3, a6, a7]
      and_intros <;> first | omega | assumption
    · simp [hy, Function.update_apply, a0, a1, a2, a3, a6, a7]
      and_intros <;> first | omega | assumption
  · simp [smOk, h2q3k1abScBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, Function.update_apply, a0, a1, a2, a3, a6, a7, hp, hpcs, hgj, hN0, hg0, hgs]
    and_intros <;> first | omega | assumption

theorem h2q3k1ab_sc_cost (M g sb N : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    m3cost E [] h2q3k1abScBody [.st (v 2 -' k 1) (v 7)] 6 (v 4) N (m3init [M, g, sb, sb+N, N] μ r0) ≤
      150*N+30 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, Cn.cost, h2q3k1abScBody, Finset.sum_const, m3init, slEv]
  omega

theorem h2q3k1ab_sc_imeets (E : SmEnv) {p B : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3k1abScProc)
    (M g sb N : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (H : H2q3k1abScHyp M μ r0 g sb N) (hsb : 1 ≤ sb)
    (hB2 : 2*N+2 ≤ B) (hsp : sb+N+N ≤ lim.space) (hsB : lim.space ≤ B) (hn : (N : ℤ) ≤ lim.word) :
    IMeets lim P p d [(M : ℤ),(g : ℤ),(sb : ℤ),((sb+N : ℕ) : ℤ),(N : ℤ)] μ r0 (150*N+30)
      fun ret μ' r' => ret = (M : ℤ) ∧ μ' = Function.update (h2q3k1abScMem M μ g sb (sb+N) N) (sb-1)
          (((h2q3k1abSg M μ g N).length : ℕ) : ℤ) ∧
        r0 ⊆ r' ∧ m3cells sb N ⊆ r' ∧ m3cells (sb+N) N ⊆ r' ∧ ((sb-1 : ℕ) : ℤ) ∈ r' := by
  have hit := h2q3k1ab_sc_iter E M g sb N μ r0 H
  have hl := h2q3k1ab_sg_len M μ g N
  have hN := H.hN
  refine (m3proc3_imeets (d := d) E hB [] [.st (v 2 -' k 1) (v 7)] h2q3k1abScBody 6 (v 4) N
    [M, g, sb, sb+N, N] μ r0 hp ?_ ?_ ?_ ?_ ?_ hn).mono (h2q3k1ab_sc_cost E M g sb N μ r0) ?_
  · trivial
  · simp [h2q3k1abScBody, Sm.dest]
  · intro j hj
    obtain ⟨a0, a1, a2, a3, a4, a6, a7, hm, hr1, hc1, hc2⟩ := hit j hj
    generalize smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) j = s at a0 a1 a2 a3 a4 a6 a7 hm hr1 hc1 hc2 ⊢
    simp [slRok, slEv, a4]
  · intro j hj
    obtain ⟨a0, a1, a2, a3, a4, a6, a7, hm, hr1, hc1, hc2⟩ := hit j hj.le
    generalize smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) j = s at a0 a1 a2 a3 a4 a6 a7 hm hr1 hc1 hc2 ⊢
    exact h2q3k1ab_sc_ok E s M g sb N j μ r0 H hj hB2 hsp hsB a0 a1 a2 a3 a6 a7 hm hr1
  · obtain ⟨a0, a1, a2, a3, a4, a6, a7, hm, hr1, hc1, hc2⟩ := hit N le_rfl
    generalize smIter E h2q3k1abScBody 6 (smRun E [] (m3init [M, g, sb, sb+N, N] μ r0)) N = s at a0 a1 a2 a3 a4 a6 a7 hm hr1 hc1 hc2 ⊢
    simp only [smOk, Sm.ok, slRok, slEv, a2, a7, and_true]
    refine ⟨⟨trivial, by omega, by omega⟩, trivial, by omega⟩
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨a0, a1, a2, a3, a4, a6, a7, hm, hr1, hc1, hc2⟩ := hit N le_rfl
    simp only [smRun] at a0 a1 a2 a3 a4 a6 a7 hm hr1 hc1 hc2
    simp only [m3fin, smRun] at h1 h2 h3
    generalize smIter E h2q3k1abScBody 6 (m3init [M, g, sb, sb+N, N] μ r0) N = s at a0 a1 a2 a3 a4 a6 a7 hm hr1 hc1 hc2 h1 h2 h3 ⊢
    simp only [Sm.step, slEv, a2, a7] at h2 h3
    refine ⟨by rw [h1]; simp [Sm.step, a0], by rw [h2, hm], hr1.trans (fun z hz => h3 (Set.mem_insert_of_mem _ hz)), ?_, ?_, ?_⟩
    · exact hc1.trans (fun z hz => h3 (Set.mem_insert_of_mem _ hz))
    · exact hc2.trans (fun z hz => h3 (Set.mem_insert_of_mem _ hz))
    · exact h3 (Set.mem_insert _ _)

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandCatFin` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bCat`, the list facts of the final catalog
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1ab_sg_congr (M : ℕ) (μ μ' : ℕ → ℤ) (g N : ℕ) (h : ∀ m < N, μ' (g+m) = μ (g+m)) :
    h2q3k1abSg M μ' g N = h2q3k1abSg M μ g N := by
  classical
  unfold h2q3k1abSg
  refine List.filter_congr fun m hm => ?_
  have hm' := List.mem_range.mp hm
  unfold h2q3k1abGd; rw [h m hm']

theorem h2q3k1ab_sg_mem (M : ℕ) (μ : ℕ → ℤ) (g N m : ℕ) :
    m ∈ h2q3k1abSg M μ g N ↔ m < N ∧ h2q3k1abGd M μ g m := by
  classical
  simp [h2q3k1abSg]

theorem h2q3k1ab_sg_lt (M : ℕ) (μ : ℕ → ℤ) (g N x : ℕ) (h : x ∈ h2q3k1abSg M μ g N) : x < N :=
  ((h2q3k1ab_sg_mem M μ g N x).mp h).1

theorem h2q3k1ab_sg_idx (M : ℕ) (μ : ℕ → ℤ) (g m : ℕ) (hy : h2q3k1abY M μ g m = 1) :
    ∀ N, m < N → (h2q3k1abSg M μ g N).idxOf m = (h2q3k1abSg M μ g m).length := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    rw [h2q3k1ab_sg_succ, if_pos hy, List.idxOf_append_of_notMem, List.idxOf_cons_self]
    · simp
    · intro hmem; have := h2q3k1ab_sg_lt M μ g m m hmem; omega
  | succ n hn ih =>
    rw [h2q3k1ab_sg_succ, List.idxOf_append_of_mem, ih]
    exact (h2q3k1ab_sg_mem M μ g n m).mpr ⟨by omega, (h2q3k1ab_Y_iff M μ g m).mp hy⟩

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandCatTopDef` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bCat`, the driver code and the oracle of its two calls
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Frame `[M, k, g, pw, out, L, pw+L, N, sb, rb, ret]`. -/
def h2q3k1abCatPre (p1 p2 : ℕ) : List Sm :=
  [.set 5 (v 0 +' v 1), .set 6 (v 3 +' v 5), .ld 7 (v 6), .set 8 (v 4 +' k 1), .set 9 (v 8 +' v 7),
   .st (v 9) (k 0), .call p1 [v 9, v 7] 10, .call p2 [v 0, v 2, v 8, v 9, v 7] 10]

def h2q3k1abCatProc (p1 p2 : ℕ) : Stmt :=
  smStmt (h2q3k1abCatPre p1 p2) ;; (Stmt.for 11 (k 0) (smStmt []) ;; smStmt [])

/-- The oracle of the calls: `p1` is `pcbuild`, anything else is `scan`. -/
def h2q3k1abCatE (p1 : ℕ) : SmEnv where
  O := fun _ args _ => args.headD 0
  Mf := fun p args μ => if p = p1 then h2q3k1abPcMem μ (args.headD 0) (args.getD 1 0) else
    Function.update (h2q3k1abScMem (args.headD 0) μ (args.getD 1 0) (args.getD 2 0) (args.getD 3 0)
      (args.getD 4 0)) (args.getD 2 0 - 1) (((h2q3k1abSg (args.headD 0) μ (args.getD 1 0) (args.getD 4 0)).length : ℕ) : ℤ)
  Rf := fun p args r => if p = p1 then r ∪ m3cells (args.headD 0) (args.getD 1 0) else
    r ∪ m3cells (args.getD 2 0) (args.getD 4 0) ∪ m3cells (args.getD 3 0) (args.getD 4 0) ∪
      {((args.getD 2 0 - 1 : ℕ) : ℤ)}
  Tc := fun p args => if p = p1 then 50*(args.getD 1 0)+20 else 150*(args.getD 4 0)+30

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandCatTop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bCat`, the driver run
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The memory after the driver. -/
def h2q3k1abCatFinal (M g out N : ℕ) (μ : ℕ → ℤ) : ℕ → ℤ :=
  let μ2 := h2q3k1abPcMem (Function.update μ (out+1+N) 0) (out+1+N) N
  Function.update (h2q3k1abScMem M μ2 g (out+1) (out+1+N) N) out
    (((h2q3k1abSg M μ2 g N).length : ℕ) : ℤ)

theorem h2q3k1ab_smOk_append {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv) :
    ∀ (l1 l2 : List Sm) (s : SlSt), smOk E lim P d B (l1 ++ l2) s ↔
      smOk E lim P d B l1 s ∧ smOk E lim P d B l2 (smRun E l1 s)
  | [], l2, s => by simp [smOk, smRun]
  | a :: l1, l2, s => by
      simp only [List.cons_append, smOk, smRun, h2q3k1ab_smOk_append E l1 l2 (a.step E s), and_assoc]

theorem h2q3k1ab_getD_upd (l : List ℕ) (v : ℕ) {n : ℕ} (hn : l.length = n) :
    Function.update (fun x => l.getD x 0) n v = fun x => (l ++ [v]).getD x 0 := by
  funext x
  by_cases hx : x = n
  · subst hx; simp [hn]
  · rw [Function.update_of_ne hx]
    by_cases h : x < l.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simp; omega)]

theorem h2q3k1ab_step_set (E : SmEnv) (l : List ℕ) (x : ℕ) (e : Expr) (hx : l.length = x) (v : ℕ)
    (hv : slEv (fun y => l.getD y 0) e = v) (μ : ℕ → ℤ) (r : Set ℤ) :
    Sm.step E (.set x e) ⟨fun y => l.getD y 0, μ, r⟩ = ⟨fun y => (l ++ [v]).getD y 0, μ, r⟩ := by
  simp only [Sm.step, hv]; rw [h2q3k1ab_getD_upd l v hx]

theorem h2q3k1ab_step_ld (E : SmEnv) (l : List ℕ) (x : ℕ) (a : Expr) (hx : l.length = x) (v : ℕ) (μ : ℕ → ℤ)
    (hv : (μ (slEv (fun y => l.getD y 0) a)).toNat = v) (r : Set ℤ) :
    Sm.step E (.ld x a) ⟨fun y => l.getD y 0, μ, r⟩ = ⟨fun y => (l ++ [v]).getD y 0, μ, r⟩ := by
  simp only [Sm.step, hv]; rw [h2q3k1ab_getD_upd l v hx]

theorem h2q3k1ab_cat_run6 (E : SmEnv) (M kk g pw out N : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hN : N = 2^(M+kk)) (hpwv : μ (pw+(M+kk)) = (N : ℤ)) :
    smRun E [.set 5 (v 0 +' v 1), .set 6 (v 3 +' v 5), .ld 7 (v 6), .set 8 (v 4 +' k 1),
      .set 9 (v 8 +' v 7), .st (v 9) (k 0)] (m3init [M, kk, g, pw, out] μ r0) =
    ⟨fun x => [M, kk, g, pw, out, M+kk, pw+(M+kk), N, out+1, out+1+N].getD x 0,
      Function.update μ (out+1+N) 0, insert ((out+1+N : ℕ) : ℤ) r0⟩ := by
  have e1 := h2q3k1ab_step_set E [M, kk, g, pw, out] 5 (v 0 +' v 1) rfl (M+kk) (by simp [slEv]) μ r0
  have e2 := h2q3k1ab_step_set E [M, kk, g, pw, out, M+kk] 6 (v 3 +' v 5) rfl (pw+(M+kk)) (by simp [slEv]) μ r0
  have e3 := h2q3k1ab_step_ld E [M, kk, g, pw, out, M+kk, pw+(M+kk)] 7 (v 6) rfl N μ
    (by simp [slEv, hpwv]) r0
  have e4 := h2q3k1ab_step_set E [M, kk, g, pw, out, M+kk, pw+(M+kk), N] 8 (v 4 +' k 1) rfl (out+1)
    (by simp [slEv]) μ r0
  have e5 := h2q3k1ab_step_set E [M, kk, g, pw, out, M+kk, pw+(M+kk), N, out+1] 9 (v 8 +' v 7) rfl (out+1+N)
    (by simp [slEv]) μ r0
  simp only [smRun, m3init]
  simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at e1 e2 e3 e4 e5
  rw [e1, e2, e3, e4, e5]
  simp [Sm.step, slEv]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3k1ab_cat_ok6 {B : ℕ} (E : SmEnv) (M kk g pw out N : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hN : N = 2^(M+kk)) (hB2 : 2*N+2 ≤ B) (hsB : lim.space ≤ B) (hsp : out+1+2*N ≤ lim.space)
    (hpw : pw+(M+kk+1) ≤ out)
    (hpwv : μ (pw+(M+kk)) = (N : ℤ)) (hpwl : ((pw+(M+kk) : ℕ) : ℤ) ∈ r0) :
    smOk E lim P d B [.set 5 (v 0 +' v 1), .set 6 (v 3 +' v 5), .ld 7 (v 6), .set 8 (v 4 +' k 1),
      .set 9 (v 8 +' v 7), .st (v 9) (k 0)] (m3init [M, kk, g, pw, out] μ r0) := by
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.one_le_two_pow
  have hL : M+kk < N := by rw [hN]; exact Nat.lt_two_pow_self
  have e1 := h2q3k1ab_step_set E [M, kk, g, pw, out] 5 (v 0 +' v 1) rfl (M+kk) (by simp [slEv]) μ r0
  have e2 := h2q3k1ab_step_set E [M, kk, g, pw, out, M+kk] 6 (v 3 +' v 5) rfl (pw+(M+kk)) (by simp [slEv]) μ r0
  have e3 := h2q3k1ab_step_ld E [M, kk, g, pw, out, M+kk, pw+(M+kk)] 7 (v 6) rfl N μ
    (by simp [slEv, hpwv]) r0
  have e4 := h2q3k1ab_step_set E [M, kk, g, pw, out, M+kk, pw+(M+kk), N] 8 (v 4 +' k 1) rfl (out+1)
    (by simp [slEv]) μ r0
  have e5 := h2q3k1ab_step_set E [M, kk, g, pw, out, M+kk, pw+(M+kk), N, out+1] 9 (v 8 +' v 7) rfl (out+1+N)
    (by simp [slEv]) μ r0
  simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at e1 e2 e3 e4 e5
  simp only [smOk, m3init, e1, e2, e3, e4, e5]
  simp [Sm.ok, slRok, slEv]
  have hl' : (pw:ℤ) + (M + kk) ∈ r0 := by have := hpwl; push_cast at this; exact this
  refine ⟨by omega, by omega, ⟨by omega, hl', by rw [hpwv]; positivity⟩, ⟨by omega, by omega⟩, by omega, by omega⟩

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandCatRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bCat`, the two calls of the driver
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1ab_cat_step1 (p1 : ℕ) (M kk g pw out N : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) :
    Sm.step (h2q3k1abCatE p1) (.call p1 [v 9, v 7] 10)
      ⟨fun x => [M, kk, g, pw, out, M+kk, pw+(M+kk), N, out+1, out+1+N].getD x 0, μ, r⟩ =
    ⟨fun x => [M, kk, g, pw, out, M+kk, pw+(M+kk), N, out+1, out+1+N, out+1+N].getD x 0,
      h2q3k1abPcMem μ (out+1+N) N, r ∪ m3cells (out+1+N) N⟩ := by
  have := h2q3k1ab_getD_upd [M, kk, g, pw, out, M+kk, pw+(M+kk), N, out+1, out+1+N] (out+1+N) (n := 10) rfl
  simp only [Sm.step, h2q3k1abCatE, List.map_cons, List.map_nil, slEv, if_true, List.headD_cons,
    List.getD_cons_succ, List.getD_cons_zero, List.getD_nil]
  simp only [List.getD_eq_getElem?_getD] at *
  simp at *
  rw [this]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3k1ab_cat_okc {B p1 p2 : ℕ} (hp12 : p1 ≠ p2) (hp1 : P[p1]? = some h2q3k1abPcProc)
    (hp2 : P[p2]? = some h2q3k1abScProc) (M kk g pw out N : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hN : N = 2^(M+kk)) (hd : d < lim.depth) (hB : (B : ℤ) ≤ lim.word)
    (hB2 : 2*N+2 ≤ B) (hsB : lim.space ≤ B) (hsp : out+1+2*N ≤ lim.space) (hg : g+N ≤ out)
    (hgn : ∀ m < N, h2q3k1abPc m = M → 0 ≤ μ (g+m))
    (hgl : ∀ m < N, h2q3k1abPc m = M → ((g+m : ℕ) : ℤ) ∈ r0) :
    smOk (h2q3k1abCatE p1) lim P d B
      [.call p1 [v 9, v 7] 10, .call p2 [v 0, v 2, v 8, v 9, v 7] 10]
      ⟨fun x => [M, kk, g, pw, out, M+kk, pw+(M+kk), N, out+1, out+1+N].getD x 0,
        Function.update μ (out+1+N) 0, insert ((out+1+N : ℕ) : ℤ) r0⟩ := by
  simp only [smOk, Sm.ok, h2q3k1ab_cat_step1]
  simp only [slRok, slEv, List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero]
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.one_le_two_pow
  have hn : (N : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : N ≤ B)) hB
  have hμrb : Function.update μ (out+1+N) 0 (out+1+N) = 0 := by simp
  refine ⟨⟨?_, hd, ?_, ?_⟩, ⟨?_, hd, ?_, ?_⟩, trivial⟩
  · intro e he; simp at he; rcases he with rfl | rfl <;> trivial
  · simp [h2q3k1abCatE]
  · intro r1 hr1
    refine (h2q3k1ab_pc_imeets (d := d+1) (h2q3k1abCatE p1) hB hp1 (out+1+N) N _ r1 hN1 hμrb
      (hr1 (Set.mem_insert _ _)) (by omega) hsB (by omega) hn).mono (by simp [h2q3k1abCatE]) ?_
    rintro ret μ' r' ⟨h1, h2, h3, h4⟩
    refine ⟨by simp [h2q3k1abCatE, h1], by simp [h2q3k1abCatE, h2], ?_⟩
    simp only [h2q3k1abCatE, if_true]
    exact Set.union_subset (hr1.trans h3) h4
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp only [h2q3k1abCatE, if_neg hp12.symm]
    exact Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)
  · intro r1 hr1
    have hpcm : ∀ m < N, h2q3k1abPcMem (Function.update μ (out+1+N) 0) (out+1+N) N (out+1+N+m) =
        ((h2q3k1abPc m : ℕ) : ℤ) := by
      intro m hm; unfold h2q3k1abPcMem; rw [if_pos ⟨by omega, by omega⟩]; congr 2; omega
    have hgm : ∀ m < N, h2q3k1abPcMem (Function.update μ (out+1+N) 0) (out+1+N) N (g+m) = μ (g+m) := by
      intro m hm; unfold h2q3k1abPcMem; rw [if_neg (by omega)]
      rw [Function.update_of_ne (by omega)]
    have H : H2q3k1abScHyp M (h2q3k1abPcMem (Function.update μ (out+1+N) 0) (out+1+N) N) r1 g (out+1) N := by
      refine ⟨hN1, by omega, fun m hm => ?_, fun m hm hp => ?_, fun m hm hp => ?_, fun m hm => ?_⟩
      · have := hpcm m hm; rw [show out+1+N+m = out+1+N+m from rfl] at this; exact this
      · rw [hgm m hm]; exact hgn m hm hp
      · exact hr1 (Or.inl (Set.mem_insert_of_mem _ (hgl m hm hp)))
      · exact hr1 (Or.inr (show ((out+1+N+m : ℕ) : ℤ) ∈ m3cells (out+1+N) N by
          simp only [m3cells, Set.mem_ofPred_eq]; push_cast; omega))
    refine (h2q3k1ab_sc_imeets (d := d+1) (h2q3k1abCatE p1) hB hp2 M g (out+1) N _ r1 H (by omega)
      (by omega) (by omega) hsB hn).mono (by simp [h2q3k1abCatE, hp12.symm]) ?_
    rintro ret μ' r' ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨by simp [h2q3k1abCatE, h1], by simp [h2q3k1abCatE, hp12.symm, h2], ?_⟩
    simp only [h2q3k1abCatE, if_neg hp12.symm, List.getD_cons_succ, List.getD_cons_zero, List.headD_cons]
    refine Set.union_subset (Set.union_subset (Set.union_subset (hr1.trans h3) h4) h5) ?_
    intro z hz; simp at hz; subst hz; exact h6

theorem h2q3k1ab_smCost_append (E : SmEnv) :
    ∀ (l1 l2 : List Sm) (s : SlSt), smCost E (l1 ++ l2) s = smCost E l1 s + smCost E l2 (smRun E l1 s)
  | [], l2, s => by simp [smCost, smRun]
  | a :: l1, l2, s => by
      simp only [List.cons_append, smCost, smRun, h2q3k1ab_smCost_append E l1 l2 (a.step E s)]; ring

theorem h2q3k1ab_cat_cost (p1 p2 : ℕ) (hp12 : p1 ≠ p2) (M kk g pw out N : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hN : N = 2^(M+kk)) (hpwv : μ (pw+(M+kk)) = (N : ℤ)) :
    smCost (h2q3k1abCatE p1) (h2q3k1abCatPre p1 p2) (m3init [M, kk, g, pw, out] μ r0) ≤ 200*N+150 := by
  have h6 := h2q3k1ab_cat_run6 (h2q3k1abCatE p1) M kk g pw out N μ r0 hN hpwv
  have := h2q3k1ab_smCost_append (h2q3k1abCatE p1)
    [.set 5 (v 0 +' v 1), .set 6 (v 3 +' v 5), .ld 7 (v 6), .set 8 (v 4 +' k 1),
      .set 9 (v 8 +' v 7), .st (v 9) (k 0)] [.call p1 [v 9, v 7] 10, .call p2 [v 0, v 2, v 8, v 9, v 7] 10]
    (m3init [M, kk, g, pw, out] μ r0)
  rw [h6] at this
  unfold h2q3k1abCatPre
  refine le_trans (le_of_eq this) ?_
  have c1 : smCost (h2q3k1abCatE p1) [.set 5 (v 0 +' v 1), .set 6 (v 3 +' v 5), .ld 7 (v 6), .set 8 (v 4 +' k 1),
      .set 9 (v 8 +' v 7), .st (v 9) (k 0)] (m3init [M, kk, g, pw, out] μ r0) = 22 := by
    simp [smCost, Sm.cost, Expr.cost]
  have c2 : smCost (h2q3k1abCatE p1) [.call p1 [v 9, v 7] 10, .call p2 [v 0, v 2, v 8, v 9, v 7] 10]
      ⟨fun x => [M, kk, g, pw, out, M+kk, pw+(M+kk), N, out+1, out+1+N].getD x 0,
        Function.update μ (out+1+N) 0, insert ((out+1+N : ℕ) : ℤ) r0⟩ = 200*N+61 := by
    simp only [smCost, Sm.cost, h2q3k1ab_cat_step1]
    simp [Expr.cost, h2q3k1abCatE, slEv, hp12.symm]
    omega
  rw [c1, c2]; omega

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandCatImeets` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bCat`, the driver as an `IMeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1ab_cat_final (p1 p2 : ℕ) (hp12 : p1 ≠ p2) (M kk g pw out N : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hN : N = 2^(M+kk)) (hpwv : μ (pw+(M+kk)) = (N : ℤ)) :
    (smRun (h2q3k1abCatE p1) (h2q3k1abCatPre p1 p2) (m3init [M, kk, g, pw, out] μ r0)).μ =
        h2q3k1abCatFinal M g out N μ ∧
    (smRun (h2q3k1abCatE p1) (h2q3k1abCatPre p1 p2) (m3init [M, kk, g, pw, out] μ r0)).r =
      insert ((out+1+N : ℕ) : ℤ) r0 ∪ m3cells (out+1+N) N ∪ m3cells (out+1) N ∪ m3cells (out+1+N) N ∪
        {((out : ℕ) : ℤ)} := by
  have h6 := h2q3k1ab_cat_run6 (h2q3k1abCatE p1) M kk g pw out N μ r0 hN hpwv
  have hh := h2q3k1ab_getD_upd [M, kk, g, pw, out, M+kk, pw+(M+kk), N, out+1, out+1+N] (out+1+N) (n := 10) rfl
  unfold h2q3k1abCatPre
  rw [show [Sm.set 5 (v 0 +' v 1), .set 6 (v 3 +' v 5), .ld 7 (v 6), .set 8 (v 4 +' k 1), .set 9 (v 8 +' v 7),
    .st (v 9) (k 0), .call p1 [v 9, v 7] 10, .call p2 [v 0, v 2, v 8, v 9, v 7] 10] =
    [.set 5 (v 0 +' v 1), .set 6 (v 3 +' v 5), .ld 7 (v 6), .set 8 (v 4 +' k 1),
      .set 9 (v 8 +' v 7), .st (v 9) (k 0)] ++ [.call p1 [v 9, v 7] 10, .call p2 [v 0, v 2, v 8, v 9, v 7] 10]
    from rfl, smRun_append, h6]
  simp only [smRun, h2q3k1ab_cat_step1]
  simp [Sm.step, h2q3k1abCatE, slEv, hp12.symm, h2q3k1abCatFinal]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3k1ab_cat_imeets {B p p1 p2 : ℕ} (hp12 : p1 ≠ p2) (hP : P[p]? = some (h2q3k1abCatProc p1 p2))
    (hp1 : P[p1]? = some h2q3k1abPcProc) (hp2 : P[p2]? = some h2q3k1abScProc)
    (M kk g pw out N : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hN : N = 2^(M+kk)) (hd : d + 1 < lim.depth) (hB : (B : ℤ) ≤ lim.word)
    (hB2 : 2*N+2 ≤ B) (hsB : lim.space ≤ B) (hsp : out+1+2*N ≤ lim.space)
    (hg : g+N ≤ out) (hpw : pw+(M+kk+1) ≤ out)
    (hpwv : μ (pw+(M+kk)) = (N : ℤ)) (hpwl : ((pw+(M+kk) : ℕ) : ℤ) ∈ r0)
    (hgn : ∀ m < N, h2q3k1abPc m = M → 0 ≤ μ (g+m))
    (hgl : ∀ m < N, h2q3k1abPc m = M → ((g+m : ℕ) : ℤ) ∈ r0) :
    IMeets lim P p d [(M : ℤ),(kk : ℤ),(g : ℤ),(pw : ℤ),(out : ℤ)] μ r0 (200*N+160)
      fun _ μ' r' => μ' = h2q3k1abCatFinal M g out N μ ∧ r0 ⊆ r' ∧ m3cells out (1+2*N) ⊆ r' := by
  have hpre : smOk (h2q3k1abCatE p1) lim P d B (h2q3k1abCatPre p1 p2) (m3init [M, kk, g, pw, out] μ r0) := by
    unfold h2q3k1abCatPre
    rw [show [Sm.set 5 (v 0 +' v 1), .set 6 (v 3 +' v 5), .ld 7 (v 6), .set 8 (v 4 +' k 1), .set 9 (v 8 +' v 7),
      .st (v 9) (k 0), .call p1 [v 9, v 7] 10, .call p2 [v 0, v 2, v 8, v 9, v 7] 10] =
      [.set 5 (v 0 +' v 1), .set 6 (v 3 +' v 5), .ld 7 (v 6), .set 8 (v 4 +' k 1),
        .set 9 (v 8 +' v 7), .st (v 9) (k 0)] ++ [.call p1 [v 9, v 7] 10, .call p2 [v 0, v 2, v 8, v 9, v 7] 10]
      from rfl, h2q3k1ab_smOk_append, h2q3k1ab_cat_run6 _ M kk g pw out N μ r0 hN hpwv]
    exact ⟨h2q3k1ab_cat_ok6 _ M kk g pw out N μ r0 hN hB2 hsB hsp hpw hpwv hpwl,
      h2q3k1ab_cat_okc hp12 hp1 hp2 M kk g pw out N μ r0 hN (by omega) hB hB2 hsB hsp hg hgn hgl⟩
  have hfin := h2q3k1ab_cat_final p1 p2 hp12 M kk g pw out N μ r0 hN hpwv
  have hcost := h2q3k1ab_cat_cost p1 p2 hp12 M kk g pw out N μ r0 hN hpwv
  have hn0 : ((0 : ℕ) : ℤ) ≤ lim.word := by
    have : (0 : ℤ) ≤ B := by positivity
    exact this.trans hB
  refine (m3proc3_imeets (d := d) (h2q3k1abCatE p1) hB (h2q3k1abCatPre p1 p2) [] [] 11 (k 0) 0
    [M, kk, g, pw, out] μ r0 hP hpre ?_ ?_ ?_ ?_ hn0).mono ?_ ?_
  · simp
  · intro j hj; simp [slRok, slEv]
  · intro j hj; omega
  · trivial
  · unfold m3cost
    simp [smCost, Expr.cost]
    omega
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    simp only [m3fin, smIter, smRun] at h2 h3
    rw [h2, hfin.1]
    refine ⟨rfl, ?_, ?_⟩
    · refine (fun z hz => h3 ?_)
      rw [hfin.2]; exact Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_insert_of_mem _ hz))))
    · intro z hz
      apply h3
      rw [hfin.2]
      simp only [m3cells, Set.mem_ofPred_eq] at hz ⊢
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, m3cells, Set.mem_ofPred_eq]
      push_cast at hz ⊢
      omega

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandCatPost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bCat`, the final memory is the catalog
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1ab_cat_post (M kk g out N : ℕ) (mem : ℕ → ℤ) (r' : Set ℤ) (hN : N = 2^(M+kk))
    (hgood : ∀ Q : WalshBandBlock M kk, mem (g+h2q3k1aMask Q.1) =
      if Q ∈ selectorPhysicalGoodCatalog M kk then 1 else 0)
    (hg : g+N ≤ out) (hc : m3cells out (1+2*N) ⊆ r') :
    (∀ y, Outside out (h2q3k1a2CatLen (M+kk)) y → h2q3k1abCatFinal M g out N mem y = mem y) ∧
      H2Q3K1a2CatAt (h2q3k1abCatFinal M g out N mem) r' M kk out := by
  set μ2 := h2q3k1abPcMem (Function.update mem (out+1+N) 0) (out+1+N) N with hμ2
  have hg2 : ∀ m < N, μ2 (g+m) = mem (g+m) := by
    intro m hm; rw [hμ2]; unfold h2q3k1abPcMem; rw [if_neg (by omega)]
    rw [Function.update_of_ne (by omega)]
  have hsg : ∀ j ≤ N, h2q3k1abSg M μ2 g j = h2q3k1abSg M mem g j := fun j hj =>
    h2q3k1ab_sg_congr M mem μ2 g j (fun m hm => hg2 m (by omega))
  have hS := h2q3k1ab_sorted_eq hgood
  rw [← hN] at hS
  have hY : ∀ m < N, h2q3k1abY M μ2 g m = h2q3k1abY M mem g m := fun m hm => by
    unfold h2q3k1abY; rw [hg2 m hm]
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.one_le_two_pow
  have hLen : h2q3k1a2CatLen (M+kk) = 1+2*N := by rw [hN]; rfl
  have hfin : h2q3k1abCatFinal M g out N mem = Function.update (h2q3k1abScMem M μ2 g (out+1) (out+1+N) N) out
      (((h2q3k1abSg M μ2 g N).length : ℕ) : ℤ) := rfl
  rw [hLen]
  refine ⟨fun y hy => ?_, ?_, ?_, ?_, ?_⟩
  · have hy' : y < out ∨ out+(1+2*N) ≤ y := hy
    have h0 : y ≠ out := by omega
    have h1 : ¬ (out+1 ≤ y ∧ y < out+1+N) := by omega
    have h2 : ¬ (out+1+N ≤ y ∧ y < out+1+N+N) := by omega
    have h3 : y ≠ out+1+N := by omega
    rw [hfin, Function.update_of_ne h0]
    simp only [h2q3k1abScMem, if_neg h1, if_neg h2, hμ2, h2q3k1abPcMem, Function.update_of_ne h3]
  · rw [hfin, Function.update_self, hsg N le_rfl, hS]
  · intro ρ hρ
    have hρN : ρ < N := lt_of_lt_of_le hρ (by rw [hS]; exact h2q3k1ab_sg_len M mem g N)
    rw [hfin, Function.update_of_ne (by omega)]
    unfold h2q3k1abScMem; rw [if_pos ⟨by omega, by omega⟩, hsg N le_rfl, hS]
    simp
  · intro m hm
    rw [← hN] at hm ⊢
    rw [hfin, Function.update_of_ne (by omega)]
    unfold h2q3k1abScMem; rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩]
    have e1 : out+1+N+m-(out+1+N) = m := by omega
    rw [e1, hY m hm, hsg m hm.le, hS]
    by_cases hy : h2q3k1abY M mem g m = 1
    · have hmem : m ∈ h2q3k1abSg M mem g N := (h2q3k1ab_sg_mem M mem g N m).mpr ⟨hm, (h2q3k1ab_Y_iff M mem g m).mp hy⟩
      rw [if_pos hy, if_pos hmem, h2q3k1ab_sg_idx M mem g m hy N hm]
    · have hmem : m ∉ h2q3k1abSg M mem g N := fun h => hy ((h2q3k1ab_Y_iff M mem g m).mpr
        ((h2q3k1ab_sg_mem M mem g N m).mp h).2)
      rw [if_neg hy, if_neg hmem]
  · intro i hi0 hi
    apply hc
    simp only [m3cells, Set.mem_ofPred_eq]
    have : i < ((h2q3k1a2CatLen (M+kk) : ℕ) : ℤ) := hi
    rw [hLen] at this
    push_cast at this ⊢
    omega

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IColsMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage, cols part: the math

* `l2wcPre S j = Σ_{i<j} C(S,i)`: the graded channel index of the first size-`j` channel.
* `l2wcLow S M j t`: the number of coordinates `< M` of the `t`-th size-`j` subset of `Fin S` in
  lexicographic order (`selectorSubsetSequence`), i.e. the number of left sites of the channel.
* `l2wcCode H side a b`: the class index `l2wKappa` of a copy whose channel has `a` left and `b`
  right sites (`opp = [a<b]` on the left side, `[b<a]` on the right side, `rem = M/2-max a b`).
* `l2wcList`: the list the class writer emits for the class `κ`.

Facts: `l2wc_copies_eq` (`copies = Σ_{j<cut} C(2M,j)·T`), `l2wc_decomp` (every rank below
`pre·T` is `(pre j+t)·T+u`), `l2wc_codeOf_eq` (the class code of copy `(pre j+t)·T+u` from the
counts of the `t`-th size-`j` subset), `l2wc_list_eq` (the emitted list of `κ = l2wKappa side opp
rem` is `l2wColsOf side opp rem`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Definitions -/

/-- `Σ_{i<j} C(S,i)`. -/
def l2wcPre (S j : ℕ) : ℕ := ∑ i ∈ Finset.range j, S.choose i

/-- The number of coordinates `< M` of the `t`-th size-`j` subset of `Fin S`. -/
def l2wcLow (S M j t : ℕ) : ℕ :=
  if hj : j ≤ S then
    ((Finset.range j).filter fun i => (selectorSubsetSequence hj t).coords i < M).card
  else 0

/-- The class code from the counts `a` (left sites) and `b` (right sites). -/
def l2wcCode (H : ℕ) (side : Bool) (a b : ℕ) : ℕ :=
  (H-1-max a b)+H*((if side then (if b < a then 1 else 0) else (if a < b then 1 else 0))+
    2*(if side then 1 else 0))

section Classes

variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)

/-- The class index of copy rank `c` on side `side`. -/
def l2wcCodeOf (side : Bool) (c : ℕ) : ℕ :=
  l2wKappa x hp side (l2wOppOf x hp plan side c) (l2wRemOf x hp plan side c)

end Classes

/-- The triples of one copy. -/
def l2wcCopyList (slab c len : ℕ) : List (ℕ × ℕ × ℕ) := (List.range len).map fun deg => (slab,c,deg)

/-- The triples of one slab of the class `κ`. -/
def l2wcSlabList (slab copies : ℕ) (code act : ℕ → ℕ) (κ : ℕ) : List (ℕ × ℕ × ℕ) :=
  ((List.range copies).filter fun c => code c == κ).flatMap fun c => l2wcCopyList slab c (act c)

/-- The list the class writer emits for the class `κ`. -/
def l2wcList (slabs copies : ℕ) (code act : ℕ → ℕ) (κ : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range slabs).flatMap fun slab => l2wcSlabList slab copies code act κ

/-- The code table of the class `κ`: `code0` below `2H`, `code1` above. -/
def l2wcCodeAt (H : ℕ) (code0 code1 : ℕ → ℕ) (κ : ℕ) : ℕ → ℕ :=
  if κ < 2*H then code0 else code1

/-- The list of the class `κ` of the class writer. -/
def l2wcClassList (H slabs copies : ℕ) (code0 code1 act : ℕ → ℕ) (κ : ℕ) : List (ℕ × ℕ × ℕ) :=
  l2wcList slabs copies (l2wcCodeAt H code0 code1 κ) act κ

/-- The offset of the class `κ`: the total length of the classes before it. -/
def l2wcOff (H slabs copies : ℕ) (code0 code1 act : ℕ → ℕ) (κ : ℕ) : ℕ :=
  ∑ i ∈ Finset.range κ, (l2wcClassList H slabs copies code0 code1 act i).length

/-! ## Statements -/

theorem l2wc_cutoff_le (M : ℕ) : selectorLowFullFoldCutoff M ≤ 2*M+1 := by
  unfold selectorLowFullFoldCutoff
  have : 2*M*8024864471460624/10^17 ≤ 2*M :=
    Nat.div_le_of_le_mul (by nlinarith)
  omega

theorem l2wc_rank_val {M cutoff sL sR : ℕ}
    (g : Fin cutoff) (k : Fin ((Fintype.card (LowRunSite M)).choose g.val))
    (l : Fin sL) (r : Fin sR) :
    (selectorLowGradedCopyRank M cutoff sL sR (selectorLowGradedChannel M cutoff ⟨g,k⟩,l,r)).val =
      ((∑ j ∈ Finset.range g.val, (Fintype.card (LowRunSite M)).choose j)+k.val)*(sL*sR)+
        (finProdFinEquiv (l,r)).val := by
  let n := Fintype.card (LowRunSite M)
  let W := sL*sR
  let v := (finProdFinEquiv (l,r)).val
  change v+W*(finSigmaFinEquiv ((selectorLowGradedChannel M cutoff).symm
    (selectorLowGradedChannel M cutoff ⟨g,k⟩))).val = _
  rw [Equiv.symm_apply_apply,finSigmaFinEquiv_apply]
  change v+W*((∑ j : Fin g.val, n.choose j.val)+k.val) = _
  rw [Fin.sum_univ_eq_sum_range]
  ring

theorem l2wc_siteRank_inl {M : ℕ} (m : Fin (Fintype.card (LowRunSite M))) (q : Fin M) :
    (selectorLowGradedSiteRank M).symm m = Sum.inl q ↔ m.val = q.val := by
  rw [Equiv.symm_apply_eq]
  simp [selectorLowGradedSiteRank,Fin.ext_iff]

theorem l2wc_siteRank_inr {M : ℕ} (m : Fin (Fintype.card (LowRunSite M))) (q : Fin M) :
    (selectorLowGradedSiteRank M).symm m = Sum.inr q ↔ m.val = M+q.val := by
  rw [Equiv.symm_apply_eq]
  simp [selectorLowGradedSiteRank,Fin.ext_iff]
  omega

theorem l2wc_seq_congr {n n' j : ℕ} (h : n = n') (hj : j ≤ n) (hj' : j ≤ n') (t : ℕ) :
    (selectorSubsetSequence hj t).coords = (selectorSubsetSequence hj' t).coords := by
  subst h; rfl

theorem l2wc_inj {j : ℕ} {a : ℕ → ℕ} (hmono : ∀ i i', i < i' → i' < j → a i < a i')
    {i i' : ℕ} (hi : i < j) (hi' : i' < j) (h : a i = a i') : i = i' := by
  rcases lt_trichotomy i i' with h'|h'|h'
  · have := hmono i i' h' hi'; omega
  · exact h'
  · have := hmono i' i h' hi; omega

theorem l2wc_count_left {M j : ℕ} (a : ℕ → ℕ) (hmono : ∀ i i', i < i' → i' < j → a i < a i')
    (ch : Finset (Fin M ⊕ Fin M)) (hl : ∀ q : Fin M, Sum.inl q ∈ ch ↔ ∃ i < j, a i = q.val) :
    (Finset.univ.filter fun q : Fin M => Sum.inl q ∈ ch).card =
      ((Finset.range j).filter fun i => a i < M).card := by
  symm
  refine Finset.card_bij (fun i hi => (⟨a i,(Finset.mem_filter.1 hi).2⟩ : Fin M)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter,Finset.mem_range] at hi
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact (hl _).2 ⟨i,hi.1,rfl⟩
  · intro i hi i' hi' h
    simp only [Finset.mem_filter,Finset.mem_range] at hi hi'
    exact l2wc_inj hmono hi.1 hi'.1 (congrArg Fin.val h)
  · intro q hq
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hq
    obtain ⟨i,hi,he⟩ := (hl q).1 hq
    exact ⟨i,by simp [hi,he,q.isLt],Fin.ext he⟩

theorem l2wc_count_right {M j : ℕ} (a : ℕ → ℕ) (hmono : ∀ i i', i < i' → i' < j → a i < a i')
    (ha : ∀ i < j, a i < M+M)
    (ch : Finset (Fin M ⊕ Fin M)) (hr : ∀ q : Fin M, Sum.inr q ∈ ch ↔ ∃ i < j, a i = M+q.val) :
    (Finset.univ.filter fun q : Fin M => Sum.inr q ∈ ch).card =
      ((Finset.range j).filter fun i => ¬ a i < M).card := by
  symm
  refine Finset.card_bij (fun i hi => (⟨a i-M,by
      have := ha i (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)
      omega⟩ : Fin M)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter,Finset.mem_range] at hi
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact (hr _).2 ⟨i,hi.1,by simp only; omega⟩
  · intro i hi i' hi' h
    simp only [Finset.mem_filter,Finset.mem_range] at hi hi'
    have h' := congrArg Fin.val h
    simp only at h'
    exact l2wc_inj hmono hi.1 hi'.1 (by omega)
  · intro q hq
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hq
    obtain ⟨i,hi,he⟩ := (hr q).1 hq
    exact ⟨i,by simp [hi,he],Fin.ext (by simp only; omega)⟩

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp}

theorem l2wc_sites (M : ℕ) : Fintype.card (LowRunSite M) = 2*M := by
  simp [LowRunSite]; ring

/-- (math) The copy count in graded form. -/
theorem l2wc_copies_eq :
    l2Copies x hp plan = l2wcPre (2*mid x hp) (selectorLowFullFoldCutoff (mid x hp))*
      (plan.shiftsL.length*plan.shiftsR.length) := by
  unfold l2Copies selectorLowChannelCardPrefix l2wcPre
  rw [l2wc_sites]

/-- (math) Every rank below `pre S cut·T` is `(pre j+t)·T+u`. -/
theorem l2wc_decomp {S cut T c : ℕ} (hc : c < l2wcPre S cut*T) :
    ∃ j < cut, ∃ t < S.choose j, ∃ u < T, c = (l2wcPre S j+t)*T+u := by
  have hT : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h|h
    · subst h; simp at hc
    · exact h
  have hg : c/T < l2wcPre S cut := by
    rw [Nat.div_lt_iff_lt_mul hT]; exact hc
  have key : ∀ m g, g < l2wcPre S m → ∃ j < m, ∃ t < S.choose j, g = l2wcPre S j+t := by
    intro m
    induction m with
    | zero => intro g hg; simp [l2wcPre] at hg
    | succ m ih =>
      intro g hg
      have e : l2wcPre S (m+1) = l2wcPre S m+S.choose m := by
        unfold l2wcPre; rw [Finset.sum_range_succ]
      by_cases h : g < l2wcPre S m
      · obtain ⟨j,hj,t,ht,rfl⟩ := ih g h
        exact ⟨j,by omega,t,ht,rfl⟩
      · exact ⟨m,by omega,g-l2wcPre S m,by omega,by omega⟩
  obtain ⟨j,hj,t,ht,he⟩ := key cut (c/T) hg
  refine ⟨j,hj,t,ht,c%T,Nat.mod_lt _ hT,?_⟩
  rw [← he]
  exact (Nat.div_add_mod' c T).symm

/-- (math) The class code of copy `(pre j+t)·T+u`. -/
theorem l2wc_codeOf_eq (side : Bool) {j t u : ℕ} (hj : j < selectorLowFullFoldCutoff (mid x hp))
    (ht : t < (2*mid x hp).choose j) (hu : u < plan.shiftsL.length*plan.shiftsR.length) :
    l2wcCodeOf x hp plan side ((l2wcPre (2*mid x hp) j+t)*(plan.shiftsL.length*plan.shiftsR.length)+u) =
      l2wcCode (mid x hp/2+1) side (l2wcLow (2*mid x hp) (mid x hp) j t)
        (j-l2wcLow (2*mid x hp) (mid x hp) j t) := by
  set M := mid x hp with hM
  set cut := selectorLowFullFoldCutoff M with hcut
  set T := plan.shiftsL.length*plan.shiftsR.length with hT
  have hS := l2wc_sites M
  have hj2 : j ≤ 2*M := by have := l2wc_cutoff_le M; omega
  have hjS : j ≤ Fintype.card (LowRunSite M) := by rw [hS]; exact hj2
  have ht' : t < (Fintype.card (LowRunSite M)).choose j := by rw [hS]; exact ht
  -- the copy rank
  let lr := (finProdFinEquiv (m := plan.shiftsL.length) (n := plan.shiftsR.length)).symm ⟨u,hu⟩
  let e : ↥(lowRunChannels M cut) × Fin plan.shiftsL.length × Fin plan.shiftsR.length :=
    (selectorLowGradedChannel M cut ⟨⟨j,hj⟩,⟨t,ht'⟩⟩,lr.1,lr.2)
  have hRank : ((l2Rank x hp plan) e).val = (l2wcPre (2*M) j+t)*T+u := by
    have h1 : (finProdFinEquiv (lr.1,lr.2)).val = u := by
      simp only [lr,Prod.mk.eta,Equiv.apply_symm_apply]
    have h2 := l2wc_rank_val (M := M) (cutoff := cut) (sL := plan.shiftsL.length)
      (sR := plan.shiftsR.length) ⟨j,hj⟩ ⟨t,ht'⟩ lr.1 lr.2
    rw [h1] at h2
    change ((selectorLowGradedCopyRank M cut plan.shiftsL.length plan.shiftsR.length) e).val = _
    rw [h2]
    unfold l2wcPre
    simp only [hS]
    rfl
  have hc : (l2wcPre (2*M) j+t)*T+u < l2Copies x hp plan := hRank ▸ ((l2Rank x hp plan) e).isLt
  have hsymm : (l2Rank x hp plan).symm ⟨_,hc⟩ = e := by
    rw [Equiv.symm_apply_eq]; exact Fin.ext hRank.symm
  -- the channel
  let sites : Fin (Fintype.card (LowRunSite M)) ≃ ↥(Finset.univ : Finset (LowRunSite M)) :=
    (selectorLowGradedSiteRank M).symm.trans
      (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)).symm
  set ch := ((l2Rank x hp plan).symm ⟨_,hc⟩).1.val with hch
  have hch' : ch = (selectorSubsetPackedRoute sites j ⟨t,ht'⟩).val := by
    rw [hch,hsymm]; rfl
  set a := (selectorSubsetSequence hjS t).coords with ha
  have hav := (selectorSubsetSequence hjS t).coords_valid
  have hmem : ∀ s, s ∈ ch ↔ ∃ i : Fin j, (selectorLowGradedSiteRank M).symm
      ⟨a i.val,hav.1 i.val i.isLt⟩ = s := by
    intro s
    rw [hch',selectorSubsetPackedRoute_mem_coords sites hjS ⟨t,ht'⟩ s]
    rfl
  have hl : ∀ q : Fin M, Sum.inl q ∈ ch ↔ ∃ i < j, a i = q.val := by
    intro q
    rw [hmem]
    simp only [l2wc_siteRank_inl]
    exact ⟨fun ⟨i,h⟩ => ⟨i.val,i.isLt,h⟩,fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩⟩
  have hr : ∀ q : Fin M, Sum.inr q ∈ ch ↔ ∃ i < j, a i = M+q.val := by
    intro q
    rw [hmem]
    simp only [l2wc_siteRank_inr]
    exact ⟨fun ⟨i,h⟩ => ⟨i.val,i.isLt,h⟩,fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩⟩
  have hmono : ∀ i i', i < i' → i' < j → a i < a i' := hav.2
  have haS : ∀ i < j, a i < M+M := fun i hi => by
    have := hav.1 i hi; change a i < Fintype.card (LowRunSite M) at this; omega
  have hA : l2wcLow (2*M) M j t = ((Finset.range j).filter fun i => a i < M).card := by
    unfold l2wcLow
    rw [dif_pos hj2,← l2wc_seq_congr hS hjS hj2]
  have hcnt : ((Finset.range j).filter fun i => a i < M).card +
      ((Finset.range j).filter fun i => ¬ a i < M).card = j := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.range j) (fun i => a i < M)
    rwa [Finset.card_range] at this
  have hL := l2wc_count_left a hmono ch hl
  have hR := l2wc_count_right a hmono haS ch hr
  rw [← hA] at hL hcnt
  set A := l2wcLow (2*M) M j t with hAdef
  have hRc : (Finset.univ.filter fun q : Fin M => Sum.inr q ∈ ch).card = j-A := by rw [hR]; exact Nat.eq_sub_of_add_eq' hcnt
  have hu0 : selectorLowChannelAxisUsed false false ch = A := by
    unfold selectorLowChannelAxisUsed; simpa [selectorLowCyclicAxis] using hL
  have hu1 : selectorLowChannelAxisUsed false true ch = j-A := by
    unfold selectorLowChannelAxisUsed; simpa [selectorLowCyclicAxis] using hRc
  have hu2 : selectorLowChannelAxisUsed true false ch = j-A := by
    unfold selectorLowChannelAxisUsed; simpa [selectorLowCyclicAxis] using hRc
  have hu3 : selectorLowChannelAxisUsed true true ch = A := by
    unfold selectorLowChannelAxisUsed; simpa [selectorLowCyclicAxis] using hL
  have hopp : ∀ side, l2wOppOf x hp plan side ((l2wcPre (2*M) j+t)*T+u) =
      selectorLowCyclicChannelAxis side ch := by
    intro side; unfold l2wOppOf; rw [dif_pos hc]
  have hrem : ∀ side, l2wRemOf x hp plan side ((l2wcPre (2*M) j+t)*T+u) =
      M/2-selectorLowChannelAxisUsed side (selectorLowCyclicChannelAxis side ch) ch := by
    intro side; unfold l2wRemOf; rw [dif_pos hc,hopp]
  clear hsymm  -- (pkg/port: omega exhausts memory in the merged context unless the unused hypotheses are cleared)
  clear hch' hmem hl hr hmono haS hcnt hL hR hRc hRank
  unfold l2wcCodeOf l2wKappa l2wcCode
  rw [hopp,hrem]
  unfold selectorLowCyclicChannelAxis
  cases side
  · rw [hu0,hu1]
    by_cases h : A < j-A
    · simp [h,hu1]; omega
    · simp [h,hu0]; omega
  · rw [hu2,hu3]
    by_cases h : j-A < A
    · simp [h,hu3]; omega
    · simp [h,hu2]; omega

/-- (math) The class index is below `4H`, and below `2H` exactly on the left side. -/
theorem l2wc_kappa_lt (side opp : Bool) {rem : ℕ} (hrem : rem ≤ mid x hp/2) :
    l2wKappa x hp side opp rem < 4*(mid x hp/2+1) ∧
      (l2wKappa x hp side opp rem < 2*(mid x hp/2+1) ↔ side = false) := by
  unfold l2wKappa
  cases side <;> cases opp <;> simp <;> constructor <;> nlinarith

/-- (math) The emitted list of `κ = l2wKappa side opp rem` is the class list. -/
theorem l2wc_list_eq (side opp : Bool) {rem : ℕ} (hrem : rem ≤ mid x hp/2) :
    l2wcList (l2wSlabs x) (l2Copies x hp plan) (l2wcCodeOf x hp plan side) (l2Active x hp plan)
      (l2wKappa x hp side opp rem) = l2wColsOf x hp plan side opp rem := by
  have key : ∀ c, (l2wcCodeOf x hp plan side c == l2wKappa x hp side opp rem) =
      (l2wOppOf x hp plan side c == opp && l2wRemOf x hp plan side c == rem) := by
    intro c
    have hr' : l2wRemOf x hp plan side c ≤ mid x hp/2 := by
      unfold l2wRemOf; split_ifs <;> omega
    unfold l2wcCodeOf l2wKappa
    generalize l2wRemOf x hp plan side c = q at hr' ⊢
    generalize l2wOppOf x hp plan side c = o
    cases side <;> cases opp <;> cases o <;> simp <;> omega
  unfold l2wcList l2wcSlabList l2wcCopyList l2wColsOf
  congr 1
  funext slab
  congr 1
  exact List.filter_congr fun c _ => key c

theorem l2wc_flatMap_length_le {α β : Type*} (l : List α) (f : α → List β) (m : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ m) : (l.flatMap f).length ≤ l.length*m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    omega

/-- (math) The length of an emitted list. -/
theorem l2wc_list_length_le (slabs copies : ℕ) (code act : ℕ → ℕ) (κ cut : ℕ)
    (hact : ∀ c < copies, act c ≤ cut) :
    (l2wcList slabs copies code act κ).length ≤ slabs*(copies*cut) := by
  have hs : ∀ slab, (l2wcSlabList slab copies code act κ).length ≤ copies*cut := by
    intro slab
    unfold l2wcSlabList
    refine (l2wc_flatMap_length_le _ _ cut fun c hc => ?_).trans
      (Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans (by simp)))
    simp only [List.mem_filter,List.mem_range] at hc
    simpa [l2wcCopyList] using hact c hc.1
  unfold l2wcList
  exact (l2wc_flatMap_length_le _ _ _ fun slab _ => hs slab).trans (by simp)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 proper: the math parts of the raw table

`frontierL2WBV_rawKey_done`: the key's cell words are naturals and its copy word is below
`4^M·sh`. `frontierL2WBV_rawPoly_done`: `16^(M+k)` is polynomial.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem frontierL2WBV_rawKey_done : type_of% @frontierL2WBV_rawKey := by
  intro ps lim x _ hp hn source plan gh mem live r fr e₀ d₁ f₁ pg fp rt e₁ so e m dk rk ns ord sb π bd D h i hi
  obtain ⟨-,-,hOut,-,-,hDir,hs,-⟩ := h
  obtain ⟨m',dk',rk',hS',-,-,-,-,-,-,-,-,-,hKeys,-⟩ := hDir
  have a := hS' 1 (by simp); have b := hs 1 (by simp)
  have c := hS' 2 (by simp); have d := hs 2 (by simp)
  simp only [List.getElem_cons_succ,List.getElem_cons_zero] at a b c d
  have e1 : m' = m := by exact_mod_cast a.symm.trans b
  have e2 : dk' = dk := by exact_mod_cast c.symm.trans d
  subst e1 e2
  obtain ⟨jw,vw,hvw,hseg⟩ := hKeys i hi
  have hlen : (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)]).length = 15 := by
    simp [l2wbColKey,l2wGroupWords]
  have hw : ∀ t (ht : t < 15), mem (dk'+15*i+t) =
      (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)])[t]'(by omega) := fun t ht =>
    hseg t (by omega)
  refine ⟨?_,?_⟩
  · intro t ht
    rw [hw t ht]
    interval_cases t <;> simp [l2wbColKey,l2wGroupWords] <;> first | exact ⟨_,rfl⟩ | (split <;> [exact ⟨1,by simp⟩; exact ⟨0,by simp⟩])
  · rcases hOut with ⟨-,hD⟩|⟨hne,hW,hG⟩
    · subst hD; exact jw.elim0
    · obtain ⟨-,h2,hshape,-⟩ := hG
      have hr := (hshape jw).2.1
      obtain ⟨ρ,s,-,-,-,hc⟩ := h2 ⟨jw,⟨0,hr⟩,⟨vw,hvw⟩⟩
      have hcol : D[jw].cols[vw] = ρ.col := hc
      refine ⟨(D[jw].cols[vw]).2.1,?_,?_⟩
      · rw [hw 11 (by omega)]
        simp only [l2wbColKey,l2wGroupWords]
        have hv' : vw < D[jw.val].cols.length := hvw
        simp [List.getElem?_eq_getElem hv']
      · rw [hcol]
        have h1 : ρ.1.1 % l2Copies x hp plan < l2Copies x hp plan := ρ.mod_lt
        have h2 : l2Copies x hp plan ≤ 4^mid x hp*(plan.shiftsL.length*plan.shiftsR.length) := by
          unfold l2Copies selectorLowChannelCardPrefix
          rw [l2wc_sites]
          exact Nat.mul_le_mul_right _ (l2wb_channelCount_le (mid x hp))
        exact lt_of_lt_of_le h1 h2

theorem rawPoly_ceil_ge (M : ℕ) : M ≤ ⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊ := by
  have h0 : ((M : ℕ) : ℝ) ≤ (10107/1000 : ℝ)*((M : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    nlinarith
  exact (Nat.cast_le (α := ℝ)).mp (h0.trans (Nat.le_ceil _))

theorem frontierL2WBV_rawPoly_done : type_of% @frontierL2WBV_rawPoly := by
  refine ⟨48,22,fun x hp => ?_⟩
  have hpb : polyBound (48) 22 (foldedScratchOracleTask.pars x) =
      2^(48)*((x.n+1)*((x.U+1)*((x.s+1)*((x.p+1)*1))))^22 := by
    unfold polyBound; rw [l2wb_pars_prod]
  rw [hpb]
  set P := (x.n+1)*((x.U+1)*((x.s+1)*((x.p+1)*1))) with hP
  set M := mid x hp with hM
  have h4 := l2wb_pow_mid_le x hp
  rw [← hM] at h4
  have hPsp : 4*(x.s*x.p)+1 ≤ 4*P := by
    have e1 : (x.s+1)*(x.p+1) ≤ P := by
      rw [hP,mul_one]
      calc (x.s+1)*(x.p+1) ≤ (x.U+1)*((x.s+1)*(x.p+1)) := Nat.le_mul_of_pos_left _ (by omega)
        _ ≤ (x.n+1)*((x.U+1)*((x.s+1)*(x.p+1))) := Nat.le_mul_of_pos_left _ (by omega)
    have : (x.s+1)*(x.p+1) = x.s*x.p+x.s+x.p+1 := by ring
    omega
  have h4P : 4^M ≤ 4*P := h4.trans hPsp
  have hC := l2wb_ceil_le M
  have hk : M+outer x hp ≤ 11*M+1 := by
    have e : outer x hp = ⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M := rfl
    have hge := rawPoly_ceil_ge M
    omega
  clear_value P M
  calc 16^(M+outer x hp) ≤ 16^(11*M+1) := Nat.pow_le_pow_right (by norm_num) hk
    _ = 16*(4^M)^22 := by
        rw [pow_succ, pow_mul, ← pow_mul 4 M 22, mul_comm M 22, pow_mul, mul_comm]
        norm_num
    _ ≤ 16*(4*P)^22 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4P _)
    _ ≤ 2^(48)*P^22 := by
        exact le_of_eq (by ring)

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2WBV_rawKey_done
#print axioms APSPResearch.Frontier.frontierL2WBV_rawPoly_done

end

/-! ### merged from `FrontierP_Cover_Assemble` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Part P-cover-5: assembly of the four cover phases

`frontierPC_assemble_done : type_of% @frontierPC_assemble`. The body calls the four phases
in order on the forwarded cover-writer frame (registers `0..12`). The first three calls write
their result to the unused register `13`, and the last call writes it to register `0`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

/-! ## Program -/

/-- Forward the 13 cover-writer registers. -/
def pcArgs : List Expr := (List.range 13).map fun i => v i

def pcBody (p1 p2 p3 p4 : ℕ) : Stmt :=
  .call p1 pcArgs 13 ;;
  .call p2 pcArgs 13 ;;
  .call p3 pcArgs 13 ;;
  .call p4 pcArgs 0

theorem pcArgs_cost : (pcArgs.map Expr.cost).sum = 13 := by
  simp [pcArgs,List.range_succ,Expr.cost]

theorem coverArgVals_length (x : OracleInst) (hp : 0 < x.p) (fr ptr : ℕ) :
    (coverArgVals x hp fr ptr).length = 13 := by
  simp [coverArgVals,foldedScratchOracleTask]

theorem pcArgs_val {x : OracleInst} {hp : 0 < x.p} {fr ptr : ℕ} {loc : ℕ → ℤ} (mem : ℕ → ℤ)
    (hloc : ∀ i < 13, loc i = frame (coverArgVals x hp fr ptr) i) :
    pcArgs.map (·.val ⟨loc,mem⟩) = coverArgVals x hp fr ptr := by
  apply List.ext_getElem
  · simp [pcArgs,coverArgVals_length]
  · intro i h1 h2
    simp only [pcArgs,List.map_map,List.getElem_map,List.getElem_range,Function.comp_apply,
      Expr.val]
    rw [hloc i (by simpa [pcArgs] using h1)]
    simp [frame,List.getElem?_eq_getElem h2]

/-! ## One phase call -/

theorem pc_phase_call {pre : ∀ (x : OracleInst) (_ : 0 < x.p), ℕ → (ℕ → ℤ) → Set ℤ → Prop}
    {post : ∀ (x : OracleInst) (_ : 0 < x.p), ℕ → (ℕ → ℤ) → Set ℤ → ℤ → Prop}
    {own : ∀ (x : OracleInst) (_ : 0 < x.p), ℕ → ℕ}
    (Φ : CoverPhase pre post own) {base : ℕ} {P : Program} (hInst : Installed P base (Φ.lib base))
    {lim : Limits} {d : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    {source mem : ℕ → ℤ} {live : Set ℤ} {fr ptr : ℕ}
    (hIn : InputFacts x hp lim source mem live fr) (hPtr : freeBase x hp fr ≤ ptr)
    (hNeed : (Φ.need (foldedScratchOracleTask.pars x)).Ok lim ptr (d+1))
    (hPre : pre x hp ptr mem live) (hDepth : d < lim.depth)
    {loc : ℕ → ℤ} (hloc : ∀ i < 13, loc i = frame (coverArgVals x hp fr ptr) i) (r : ℕ) :
    ∃ (out : State) (t : ℕ) (live' : Set ℤ),
      t ≤ cheapTime Φ.C (foldedScratchOracleTask.pars x) ∧
      OracleNativeInitializedExec lim P d (.call (base+Φ.entry) pcArgs r) ⟨loc,mem⟩
        ⟨Function.update loc r (out.loc 0),out.mem⟩ (13+2+t) live live' ∧
      post x hp ptr out.mem live' (out.loc 0) ∧
      (∀ z, (z < ptr ∨ (ptr+pcRoom x ≤ z ∧ z < own x hp ptr)) → out.mem z = mem z) := by
  obtain ⟨body,hCode,out,t,live',ht,hEx,hPost,hKeep⟩ :=
    Φ.spec base P hInst lim (d+1) x hp hn source mem live fr ptr hIn hPtr hNeed hPre
  refine ⟨out,t,live',ht,?_,hPost,hKeep⟩
  have hC := OracleNativeInitializedExec.call (lim := lim) (P := P) (d := d) (σ := ⟨loc,mem⟩)
    (x := r) (r := live) (args := pcArgs)
    (by intro e he; simp only [pcArgs,List.mem_map,List.mem_range] at he
        obtain ⟨i,_,rfl⟩ := he; simp [Expr.Safe])
    (by intro e he; simp only [pcArgs,List.mem_map,List.mem_range] at he
        obtain ⟨i,_,rfl⟩ := he; simp [OracleNativeExpressionReads])
    hCode hDepth (by rw [pcArgs_val mem hloc]; exact hEx)
  rw [pcArgs_cost] at hC
  exact hC

/-! ## Monotonicity of the phase predicates -/

theorem pcB_le_cap (x : OracleInst) (hp : 0 < x.p) : pcB x hp ≤ pcCap x hp := by
  have h := Finset.card_le_univ (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))
  rw [Fintype.card_finset_len,Fintype.card_fin] at h
  exact h

theorem PCLocatorsReady.mono {x : OracleInst} {hp : 0 < x.p} {ptr : ℕ} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} (h : PCLocatorsReady x hp ptr mem live)
    (hKeep : ∀ z, pcMatBase x ptr ≤ z → z < pcCatBase x hp ptr → mem' z = mem z)
    (hLive : live ⊆ live') : PCLocatorsReady x hp ptr mem' live' := by
  obtain ⟨h1,h2,h3⟩ := h
  have hW : pcW x hp = mid x hp+outer x hp := rfl
  refine ⟨fun i q => ?_,fun i q => ?_,fun i hi hj => hLive (h3 i hi hj)⟩
  · rw [hKeep _ (by omega) ?_]
    · exact h1 i q
    · have hi := i.isLt; have hq := q.isLt
      have : i.val*pcW x hp+q.val < pcW x hp*pcW x hp := by
        calc i.val*pcW x hp+q.val < i.val*pcW x hp+pcW x hp := by omega
          _ = (i.val+1)*pcW x hp := by ring
          _ ≤ pcW x hp*pcW x hp := Nat.mul_le_mul_right _ (by omega)
      simp only [pcCatBase]; omega
  · rw [hKeep _ (by omega) ?_]
    · exact h2 i q
    · have hi := i.isLt; have hq := q.isLt
      have : mid x hp*pcW x hp+i.val*pcW x hp+q.val < pcW x hp*pcW x hp := by
        calc mid x hp*pcW x hp+i.val*pcW x hp+q.val
            < mid x hp*pcW x hp+i.val*pcW x hp+pcW x hp := by omega
          _ = (mid x hp+i.val+1)*pcW x hp := by ring
          _ ≤ pcW x hp*pcW x hp := Nat.mul_le_mul_right _ (by omega)
      simp only [pcCatBase]; omega

theorem PCCatalogReady.mono {x : OracleInst} {hp : 0 < x.p} {ptr : ℕ} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} (h : PCCatalogReady x hp ptr mem live)
    (hKeep : ∀ z, pcCatBase x hp ptr ≤ z → z < pcTabBase x hp ptr → mem' z = mem z)
    (hLive : live ⊆ live') : PCCatalogReady x hp ptr mem' live' := by
  obtain ⟨h1,⟨blockAt,hAt,hOnto⟩,h3⟩ := h
  have hB := pcB_le_cap x hp
  refine ⟨?_,⟨blockAt,fun j hj => ?_,hOnto⟩,fun i hi hj => hLive (h3 i hi hj)⟩
  · rw [hKeep _ le_rfl (by simp only [pcTabBase]; omega)]; exact h1
  · rw [hKeep _ (by omega) (by simp only [pcTabBase]; omega)]; exact hAt j hj

/-! ## Need -/

def pcNeed (L : LocatorPhase) (Cg : CatalogPhase) (T : TablesPhase) (G : GreedyPhase)
    (pars : List ℕ) : Need where
  word := max (max (L.need pars).word (Cg.need pars).word)
    (max (T.need pars).word (G.need pars).word)
  cells := max (max (L.need pars).cells (Cg.need pars).cells)
    (max (T.need pars).cells (G.need pars).cells)
  depth := max (max (L.need pars).depth (Cg.need pars).depth)
    (max (T.need pars).depth (G.need pars).depth)+1

theorem pcNeed_poly (L : LocatorPhase) (Cg : CatalogPhase) (T : TablesPhase) (G : GreedyPhase) :
    PolyNeedN (pcNeed L Cg T G) := by
  obtain ⟨s1,k1,h1⟩ := L.need_poly
  obtain ⟨s2,k2,h2⟩ := Cg.need_poly
  obtain ⟨s3,k3,h3⟩ := T.need_poly
  obtain ⟨s4,k4,h4⟩ := G.need_poly
  let S := max (max s1 s2) (max s3 s4)
  let K := max (max k1 k2) (max k3 k4)
  refine ⟨1+S,K,fun pars => ?_⟩
  let b := polyBound S K pars
  have hb : 1 ≤ b := one_le_polyBound S K pars
  have m1 : polyBound s1 k1 pars ≤ b := polyBound_mono (by omega) (by omega) pars
  have m2 : polyBound s2 k2 pars ≤ b := polyBound_mono (by omega) (by omega) pars
  have m3 : polyBound s3 k3 pars ≤ b := polyBound_mono (by omega) (by omega) pars
  have m4 : polyBound s4 k4 pars ≤ b := polyBound_mono (by omega) (by omega) pars
  have hdouble : polyBound (1+S) K pars = 2*b := by
    rw [← polyBound_mul S 1 K pars]; norm_num; rfl
  obtain ⟨a1,a2,a3⟩ := h1 pars
  obtain ⟨b1,b2,b3⟩ := h2 pars
  obtain ⟨c1,c2,c3⟩ := h3 pars
  obtain ⟨d1,d2,d3⟩ := h4 pars
  rw [hdouble]
  refine ⟨?_,?_,?_⟩
  · show max _ _ ≤ _
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> omega
  · show max _ _ ≤ _
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> omega
  · show max _ _+1 ≤ _
    have := max_le (max_le (a3.trans m1) (b3.trans m2)) (max_le (c3.trans m3) (d3.trans m4))
    omega

/-! ## Library -/

def pcLib (L : LocatorPhase) (Cg : CatalogPhase) (T : TablesPhase) (G : GreedyPhase)
    (base : ℕ) : Program :=
  let b1 := base+1
  let b2 := b1+(L.lib b1).length
  let b3 := b2+(Cg.lib b2).length
  let b4 := b3+(T.lib b3).length
  [pcBody (b1+L.entry) (b2+Cg.entry) (b3+T.entry) (b4+G.entry)] ++
    (L.lib b1 ++ (Cg.lib b2 ++ (T.lib b3 ++ G.lib b4)))

/-! ## Spec -/

set_option maxHeartbeats 1000000 in
theorem pc_spec (L : LocatorPhase) (Cg : CatalogPhase) (T : TablesPhase) (G : GreedyPhase)
    (base : ℕ) (P : Program) (hInst : Installed P base (pcLib L Cg T G base))
    (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source mem : ℕ → ℤ) (live : Set ℤ) (fr ptr : ℕ)
    (hIn : InputFacts x hp lim source mem live fr) (hPtr : freeBase x hp fr ≤ ptr)
    (hNeed : (pcNeed L Cg T G (foldedScratchOracleTask.pars x)).Ok lim ptr d) :
    ∃ body, P[base+0]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (shifts : List ℕ),
        t ≤ cheapTime (L.C+Cg.C+T.C+G.C+60) (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body ⟨frame (coverArgVals x hp fr ptr),mem⟩ out t
          live live' ∧
        out.loc 0 = (shifts.length : ℤ) ∧
        shifts.length ≤ 2^mid x hp ∧ shifts.length ≤ 18*(Nat.log 2 x.n+1) ∧
        (∀ i : Fin shifts.length, out.mem (ptr+i.val) = (shifts.get i : ℤ) ∧
          shifts.get i < 2^mid x hp) ∧
        oracleLightDenseSpan live' ptr shifts.length ∧
        DesignCovers (mid x hp) (outer x hp)
          (shifts.map (oracleLightPhysicalRegionalDecodeShift (mid x hp))) ∧
        ∀ z < ptr, out.mem z = mem z := by
  -- installed code
  obtain ⟨hB,hR1⟩ := frontierP_installed_append hInst
  obtain ⟨hL,hR2⟩ := frontierP_installed_append hR1
  obtain ⟨hCg,hR3⟩ := frontierP_installed_append hR2
  obtain ⟨hT,hG⟩ := frontierP_installed_append hR3
  have hBody := hB 0 (by simp)
  simp only [List.getElem?_cons_zero,List.length_cons,List.length_nil] at hBody hL hCg hT hG
  refine ⟨_,hBody,?_⟩
  set pars := foldedScratchOracleTask.pars x with hpars
  -- need facts
  have hDep := hNeed.depth
  have hDepth : d < lim.depth := by simp only [pcNeed] at hDep; omega
  have okL : (L.need pars).Ok lim ptr (d+1) := hNeed.mono
    (by simp only [pcNeed]; omega) (by simp only [pcNeed]; omega) (by simp only [pcNeed]; omega)
  have okCg : (Cg.need pars).Ok lim ptr (d+1) := hNeed.mono
    (by simp only [pcNeed]; omega) (by simp only [pcNeed]; omega) (by simp only [pcNeed]; omega)
  have okT : (T.need pars).Ok lim ptr (d+1) := hNeed.mono
    (by simp only [pcNeed]; omega) (by simp only [pcNeed]; omega) (by simp only [pcNeed]; omega)
  have okG : (G.need pars).Ok lim ptr (d+1) := hNeed.mono
    (by simp only [pcNeed]; omega) (by simp only [pcNeed]; omega) (by simp only [pcNeed]; omega)
  have hloc0 : ∀ i < 13, frame (coverArgVals x hp fr ptr) i =
      frame (coverArgVals x hp fr ptr) i := fun _ _ => rfl
  have hUpd {loc : ℕ → ℤ} (h : ∀ i < 13, loc i = frame (coverArgVals x hp fr ptr) i) (r : ℤ) :
      ∀ i < 13, Function.update loc 13 r i = frame (coverArgVals x hp fr ptr) i := by
    intro i hi
    rw [Function.update_of_ne (by omega)]
    exact h i hi
  -- phase 1
  obtain ⟨o1,t1,l1,ht1,hE1,hP1,hK1⟩ :=
    pc_phase_call L hL hn hIn hPtr okL trivial hDepth hloc0 13
  have hIn1 := frontierP_inputFacts_mono hIn (fun z hz => hK1 z (Or.inl (by omega))) hE1.keeps
  -- phase 2
  obtain ⟨o2,t2,l2,ht2,hE2,hP2,hK2⟩ :=
    pc_phase_call Cg hCg hn hIn1 hPtr okCg hP1 hDepth (hUpd hloc0 _) 13
  have hIn2 := frontierP_inputFacts_mono hIn1 (fun z hz => hK2 z (Or.inl (by omega))) hE2.keeps
  have hLoc2 : PCLocatorsReady x hp ptr o2.mem l2 :=
    hP1.mono (fun z h1 h2 => hK2 z (Or.inr ⟨h1,h2⟩)) hE2.keeps
  -- phase 3
  obtain ⟨o3,t3,l3,ht3,hE3,hP3,hK3⟩ :=
    pc_phase_call T hT hn hIn2 hPtr okT ⟨hLoc2,hP2⟩ hDepth (hUpd (hUpd hloc0 _) _) 13
  have hIn3 := frontierP_inputFacts_mono hIn2 (fun z hz => hK3 z (Or.inl (by omega))) hE3.keeps
  have hCat3 : PCCatalogReady x hp ptr o3.mem l3 :=
    hP2.mono (fun z h1 h2 => hK3 z (Or.inr ⟨by simp only [pcCatBase,pcMatBase] at h1; omega,h2⟩))
      hE3.keeps
  -- phase 4
  obtain ⟨o4,t4,l4,ht4,hE4,hP4,hK4⟩ :=
    pc_phase_call G hG hn hIn3 hPtr okG ⟨hCat3,hP3⟩ hDepth (hUpd (hUpd (hUpd hloc0 _) _) _) 0
  obtain ⟨shifts,hRet,hLen,hLog,hVals,hSpan,hCov⟩ := hP4
  refine ⟨_,_,l4,shifts,?_,.seq hE1 (.seq hE2 (.seq hE3 hE4)),?_,hLen,hLog,hVals,hSpan,?_,?_⟩
  · simp only [cheapTime] at ht1 ht2 ht3 ht4 ⊢
    have hY : 1 ≤ (parN pars)^2*(Nat.log 2 (parN pars)+1)^2+1 := by omega
    nlinarith
  · simp [hRet]
  · apply frontierPC_designCovers x hp ptr o3.mem l3 shifts hCat3
    intro j hj Q hQ q
    have hB := pcB_le_cap x hp
    apply hCov j hj Q _ q
    rw [hK4 _ (Or.inr ⟨by simp only [pcCatBase,pcMatBase]; omega,
      by simp only [pcScrBase,pcTabBase,pcCatBase,pcMatBase]
         omega⟩)]
    exact hQ
  · intro z hz
    rw [hK4 z (Or.inl hz),hK3 z (Or.inl hz),hK2 z (Or.inl hz),hK1 z (Or.inl hz)]

def pcCoverWriter (L : LocatorPhase) (Cg : CatalogPhase) (T : TablesPhase) (G : GreedyPhase) :
    CoverWriter where
  lib := pcLib L Cg T G
  entry := 0
  C := L.C+Cg.C+T.C+G.C+60
  need := pcNeed L Cg T G
  need_poly := pcNeed_poly L Cg T G
  spec base P hInst lim d x _ hp hn source mem live fr ptr hIn hPtr hNeed :=
    pc_spec L Cg T G base P hInst lim d x hp hn source mem live fr ptr hIn hPtr hNeed

theorem frontierPC_assemble_done : type_of% @APSPResearch.Frontier.frontierPC_assemble := by
  rintro ⟨L⟩ ⟨Cg⟩ ⟨T⟩ ⟨G⟩
  exact ⟨pcCoverWriter L Cg T G⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierPC_assemble_done

end

/-! ### merged from `FrontierP_Cover_LocPass_Gather` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `gather` of the locator pass

Loads the assigned list of a row as the first columns of a zeroed `d×d` matrix.
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate

section Frame
variable {lim : Limits} {P : Program} {d : ℕ}

/-- A counted loop whose states keep their locals as a list. -/
theorem IEnds.forFrame {l0 : List ℤ} {μ0 : ℕ → ℤ} {r0 : Set ℤ} {i : ℕ} {hi : Expr}
    {body : Stmt} {T : ℕ} {Q : State → Set ℤ → Prop}
    (I : ℕ → List ℤ → (ℕ → ℤ) → Set ℤ → Prop) (n b : ℕ)
    (start : I 0 (setLocal l0 i 0) μ0 r0)
    (round : ∀ j l μ r, j < n → frame l i = j → I j l μ r →
      IEnds lim P d body ⟨frame l, μ⟩ r b fun σ' r' => ∃ l' μ', σ' = ⟨frame l', μ'⟩ ∧
        frame l' i = j ∧ I (j+1) (setLocal l' i ((j : ℤ)+1)) μ' r')
    (done : ∀ l μ r, I n l μ r → Q ⟨frame l, μ⟩ r)
    (bound : ∀ j l μ r, j ≤ n → I j l μ r → hi.Safe lim ⟨frame l, μ⟩ ∧
      hi.val ⟨frame l, μ⟩ = n ∧ OracleNativeExpressionReads ⟨frame l, μ⟩ r hi)
    (hn : (n : ℤ) ≤ lim.word) (hT : n*(hi.cost+b+7)+hi.cost+5 ≤ T) :
    IEnds lim P d (Stmt.for i hi body) ⟨frame l0, μ0⟩ r0 T Q := by
  refine IEnds.for (fun j σ r => ∃ l μ, σ = ⟨frame l, μ⟩ ∧ I j l μ r) n b
    ⟨_, _, by simp only [update_frame_setLocal], start⟩ ?_ ?_ ?_ hn hT
  · rintro j σ r hj hσ ⟨l, μ, rfl, hI⟩
    refine (round j l μ r hj hσ hI).mono le_rfl ?_
    rintro σ' r' ⟨l', μ', rfl, h1, h2⟩
    exact ⟨h1, _, _, by simp only [update_frame_setLocal], h2⟩
  · rintro σ r - ⟨l, μ, rfl, hI⟩
    exact done l μ r hI
  · rintro j σ r hj - ⟨l, μ, rfl, hI⟩
    exact bound j l μ r hj hI

/-- `if comp then flag := 1-flag` turns a stored flag into the complemented flag. -/
theorem IEnds.lpCompl {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ} {s : Stmt}
    {Q : State → Set ℤ → Prop} (comp f0 : Bool) (hw : 1 ≤ lim.word)
    (h3 : frame l 3 = comp.toNat) (h10 : frame l 10 = if f0 then 1 else 0) (hT : 12 ≤ T)
    (h : IEnds lim P d s ⟨frame (setLocal l 10 (if xor f0 comp then 1 else 0)), μ⟩ r (T-12) Q) :
    IEnds lim P d (.ite (v 3 =' k 1) (.set 10 (k 1 -' v 10)) .skip ;; s) ⟨frame l, μ⟩ r T Q := by
  refine IEnds.seq 12 (Q₁ := fun σ' r' =>
    σ' = ⟨frame (setLocal l 10 (if xor f0 comp then 1 else 0)), μ⟩ ∧ r' = r) ?_
    (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT
  refine IEnds.ite ⟨trivial, by simp [Expr.Safe]; omega⟩ ⟨trivial, trivial⟩ (fun hc => ?_) (fun hc => ?_)
    (by simp [Cond.cost, Expr.cost])
  · have hct : comp = true := by
      simp only [Cond.Holds, Expr.val, h3] at hc
      cases comp <;> simp_all
    subst hct
    refine IEnds.set ⟨by simp [Expr.Safe]; omega, trivial, ?_⟩ ⟨trivial, trivial⟩ (by simp [Expr.cost])
      ⟨?_, rfl⟩
    · simp only [Expr.val, Op.eval, h10]
      split <;> rw [abs_le] <;> constructor <;> omega
    · simp only [Expr.val, Op.eval, h10, ← update_frame_setLocal]
      cases f0 <;> simp
  · have hct : comp = false := by
      simp only [Cond.Holds, Expr.val, h3] at hc
      cases comp <;> simp_all
    subst hct
    refine IEnds.skip ⟨?_, rfl⟩
    simp only [Bool.xor_false, ← update_frame_setLocal, ← h10, Function.update_eq_self]

end Frame

/-! ## The gathered list, column by column -/

section Lists
variable {d W F : ℕ} (S' : Fin F → Finset (Fin W)) (T : Matrix (Fin d) (Fin W) (ZMod 2))
  (j : Fin W) (a : ℕ) (i : Fin F)

/-- Column `q` of `T`, zero out of range. -/
def lpColN (q : ℕ) : Fin d → ZMod 2 := fun t => if h : q < W then T t ⟨q, h⟩ else 0

/-- The flagged positions among the last `k` before `j`, latest first. -/
def lpG (k : ℕ) : List ℕ :=
  ((List.range' (j.val-k) k).filter fun q => lpRowFlag S' i q).reverse

/-- The list loaded after `k` rounds of the scan. -/
def lpLp (k : ℕ) : List (Fin d → ZMod 2) :=
  (if lpRowFlag S' i j.val then [locCandidate d a] else []) ++ (lpG S' j i k).map (lpColN T)

theorem lpG_succ (k : ℕ) (hk : k < j.val) :
    lpG S' j i (k+1) = lpG S' j i k ++
      (if lpRowFlag S' i (j.val-1-k) then [j.val-1-k] else []) := by
  unfold lpG
  have : j.val-(k+1) = j.val-1-k := by omega
  rw [this, List.range'_succ, show j.val-1-k+1 = j.val-k by omega]
  rw [List.filter_cons]
  split <;> simp_all

theorem lpLp_succ (k : ℕ) (hk : k < j.val) :
    lpLp S' T j a i (k+1) = lpLp S' T j a i k ++
      (if lpRowFlag S' i (j.val-1-k) then [lpColN T (j.val-1-k)] else []) := by
  unfold lpLp
  rw [lpG_succ S' j i k hk, List.map_append, List.append_assoc]
  split <;> split <;> simp

theorem lpLp_mono (k k' : ℕ) (h : k ≤ k') (hk' : k' ≤ j.val) :
    (lpLp S' T j a i k).length ≤ (lpLp S' T j a i k').length := by
  induction k' with
  | zero => rw [Nat.le_zero.mp h]
  | succ k' ih =>
    rcases Nat.lt_or_ge k (k'+1) with h' | h'
    · have := ih (by omega) (by omega)
      rw [lpLp_succ S' T j a i k' (by omega), List.length_append]
      omega
    · rw [show k = k'+1 by omega]

theorem lpLp_full : lpLp S' T j a i j.val = lpList d W F S' T j a i := by
  unfold lpLp lpG lpList locRowList
  have hflag : lpRowFlag S' i j.val = decide (j ∈ S' i) := by simp [lpRowFlag, j.isLt]
  rw [hflag]
  congr 1
  · split <;> simp_all
  · rw [Nat.sub_self, ← List.range_eq_range']
    have hmap : ((List.finRange W).take j.val).map Fin.val = List.range j.val := by
      rw [List.map_take, List.map_coe_finRange_eq_range, List.take_range, min_eq_left j.isLt.le]
    rw [← hmap, List.filter_map, List.map_reverse, List.map_map, ← List.map_reverse]
    congr 1
    · funext q; funext t; simp [lpColN, Matrix.col, Matrix.transpose, q.isLt]
    · congr 1
      apply List.filter_congr
      intro q _
      simp [lpRowFlag, q.isLt]

end Lists

/-- Writing a column after the loaded ones. -/
theorem lpGather_append {d : ℕ} {μ μ' : ℕ → ℤ} {A : ℕ} (L : List (Fin d → ZMod 2))
    (w : Fin d → ZMod 2) (hL : L.length < d)
    (h : SelectorGoodBinaryMatrixLoaded μ A (lpGatherMatrix L))
    (hw : ∀ t (ht : t < d), μ' (A+t*d+L.length) = ((w ⟨t, ht⟩).val : ℤ))
    (hrest : ∀ t < d, ∀ c < d, c ≠ L.length → μ' (A+t*d+c) = μ (A+t*d+c)) :
    SelectorGoodBinaryMatrixLoaded μ' A (lpGatherMatrix (L ++ [w])) := by
  intro t c
  by_cases hc : c.val = L.length
  · rw [hc, hw t.val t.isLt]
    simp [lpGatherMatrix, hc]
  · rw [hrest t.val t.isLt c.val c.isLt hc, h t c]
    simp only [lpGatherMatrix, List.length_append, List.length_singleton]
    by_cases hlt : c.val < L.length
    · rw [dif_pos hlt, dif_pos (by omega), List.getElem_append_left hlt]
    · rw [dif_neg hlt, dif_neg (by omega)]

theorem lpCell_ne {d t t' c c' : ℕ} (hc : c < d) (hc' : c' < d) (hne : c ≠ c') :
    t*d+c ≠ t'*d+c' := by
  intro h
  have h1 : (t*d+c) % d = c := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  have h2 : (t'*d+c') % d = c' := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc']
  rw [h] at h1
  omega

theorem lpCell_lt {d t c : ℕ} (ht : t < d) (hc : c < d) : t*d+c < d*d := by
  have : t*d+d ≤ d*d := by
    have := Nat.mul_le_mul_right d (show t+1 ≤ d from ht)
    rw [Nat.add_mul, one_mul] at this; exact this
  omega

theorem lpZMod_val (x : ℕ) : (((x % 2 : ℕ) : ZMod 2).val : ℤ) = ((x % 2 : ℕ) : ℤ) := by
  rw [ZMod.val_natCast, Nat.mod_mod]


theorem frame_setLocal_get (l : List ℤ) (x y : ℕ) (z : ℤ) :
    (setLocal l x z)[y]?.getD 0 = if y = x then z else l[y]?.getD 0 := by
  have := congrFun (update_frame_setLocal l x z) y
  simp only [frame, Function.update_apply, List.getD_eq_getElem?_getD] at this
  rw [← this]

/-- Side conditions over abstract locals. -/
macro "lq_side" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| ((try simp only [frame, List.getD_eq_getElem?_getD] at *); simp [Limits.Addr, abs_le, -abs_mul, Expr.Safe, Cond.Safe, Cond.Holds, Expr.val,
    Op.eval, OracleNativeExpressionReads, OracleNativeConditionReads, Function.update_apply,
    Expr.cost, Cond.cost, frame_setLocal_get, $ts,*] <;> omega))

section Load
variable {lim : Limits}

theorem lp_load_gives {σ : State} {e : Expr} {addr : ℕ} {z : ℤ} (he : e.Gives lim σ addr)
    (ha : addr < lim.space) (hz : σ.mem addr = z) : (M e).Gives lim σ z :=
  ⟨by simp only [M, Expr.Safe, Limits.Addr, he.1, he.2, true_and]; omega,
   by simp only [M, Expr.val, he.2, Int.toNat_natCast, hz]⟩

theorem lp_load_reads {σ : State} {r : Set ℤ} {e : Expr} {addr : ℕ}
    (hr : OracleNativeExpressionReads σ r e) (hv : e.val σ = addr) (hl : (addr : ℤ) ∈ r) :
    OracleNativeExpressionReads σ r (M e) := by
  simp only [M, OracleNativeExpressionReads]
  exact ⟨hr, hv ▸ hl⟩

end Load

/-- The column loop `for t < d: A[t*d+c] := src t`. -/
theorem lpColLoop {lim : Limits} {P : Program} {dp : ℕ} {lb : List ℤ} {μb : ℕ → ℤ}
    {r0 : Set ℤ} {ae se : Expr} {T : ℕ}
    (d A c : ℕ) (src : ℕ → ℕ) (w : ℕ → ℤ)
    (hd : frame lb 0 = d) (hdw : (d : ℤ) ≤ lim.word) (hc : c < d) (hspace : A+d*d ≤ lim.space)
    (hae : ∀ l μ (t : ℕ), t < d → frame l 11 = t → (∀ x, x ≠ 11 → frame l x = frame lb x) →
      ae.Gives lim ⟨frame l, μ⟩ (A+t*d+c) ∧ ∀ r, OracleNativeExpressionReads ⟨frame l, μ⟩ r ae)
    (hse : ∀ l μ (t : ℕ), t < d → frame l 11 = t → (∀ x, x ≠ 11 → frame l x = frame lb x) →
      se.Gives lim ⟨frame l, μ⟩ (src t) ∧ ∀ r, OracleNativeExpressionReads ⟨frame l, μ⟩ r se)
    (hsrc : ∀ t < d, src t < A ∨ A+d*d ≤ src t) (hsrcS : ∀ t < d, src t < lim.space)
    (hw : ∀ t < d, μb (src t) = w t) (hlive : ∀ t < d, ((src t : ℕ) : ℤ) ∈ r0)
    (hcost : ae.cost+(M se).cost+1 ≤ 20)
    (hT : d*(1+20+7)+1+5 ≤ T) :
    IEnds lim P dp (Stmt.for 11 (v 0) (.store ae (M se))) ⟨frame lb, μb⟩ r0 T fun σ r' =>
      ∃ l μ', σ = ⟨frame l, μ'⟩ ∧ (∀ x, x ≠ 11 → frame l x = frame lb x) ∧
        (∀ t < d, μ' (A+t*d+c) = w t) ∧ (∀ z, (∀ t < d, z ≠ A+t*d+c) → μ' z = μb z) ∧ r0 ⊆ r' := by
  have hcell : ∀ t < d, A+t*d+c < A+d*d := fun t ht => by
    have := lpCell_lt (c := c) ht hc; omega
  refine IEnds.forFrame (fun u l μ r => (∀ x, x ≠ 11 → frame l x = frame lb x) ∧
      (∀ t < u, μ (A+t*d+c) = w t) ∧ (∀ z, (∀ t < u, z ≠ A+t*d+c) → μ z = μb z) ∧ r0 ⊆ r)
    d 20 ⟨fun x hx => by rw [← update_frame_setLocal, Function.update_of_ne hx],
      fun t ht => by omega, fun z _ => rfl, le_rfl⟩ ?_ ?_ ?_ hdw (by simp [Expr.cost]; omega)
  · rintro t l μ r ht hl ⟨gl, gw, gz, gr⟩
    obtain ⟨ha1, ha2⟩ := hae l μ t ht hl gl
    obtain ⟨hs1, hs2⟩ := hse l μ t ht hl gl
    have hsv : μ (src t) = w t := by
      rw [gz _ fun t' ht' => ?_, hw t ht]
      have := hcell t' (by omega)
      rcases hsrc t ht with h1 | h1 <;> omega
    refine IEnds.storeTo (A+t*d+c) (w t) ⟨ha1, lp_load_gives hs1 (hsrcS t ht) hsv,
      by have := hcell t ht; omega⟩ (ha2 r) (lp_load_reads (hs2 r) hs1.2 (gr (hlive t ht)))
      hcost ⟨l, _, rfl, hl, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [← update_frame_setLocal, Function.update_apply, if_neg hx]
      exact gl x hx
    · intro t' ht'
      by_cases he : t' = t
      · subst he; simp
      · rw [Function.update_of_ne]
        · exact gw t' (by omega)
        · intro hh
          have : t'*d+c = t*d+c := by omega
          have : t' * d = t * d := by omega
          rcases Nat.eq_zero_or_pos d with hd0 | hd0
          · omega
          · exact he (Nat.eq_of_mul_eq_mul_right hd0 this)
    · intro z hz
      rw [Function.update_of_ne (hz t (by omega))]
      exact gz z fun t' ht' => hz t' (by omega)
    · exact gr.trans (Set.subset_insert _ _)
  · rintro l μ r ⟨gl, gw, gz, gr⟩
    exact ⟨l, μ, rfl, gl, gw, gz, gr⟩
  · rintro u l μ r hu ⟨gl, -⟩
    refine ⟨trivial, ?_, trivial⟩
    simp only [Expr.val]
    rw [gl 0 (by decide), hd]

theorem lp_cond_flag {l : List ℤ} {μ : ℕ → ℤ} {f : Bool} (h10 : frame l 10 = if f then 1 else 0) :
    Cond.Holds ⟨frame l, μ⟩ (v 10 =' k 1) ↔ f = true := by
  simp only [Cond.Holds, Expr.val]
  rw [h10]
  cases f <;> simp

theorem lp_reads_regs {σ : State} {r : Set ℤ} (args : List Expr)
    (h : args.all oracleNativeRegisterExpr = true) : ∀ e ∈ args, OracleNativeExpressionReads σ r e :=
  fun e he => reads_reg (List.all_eq_true.mp h e he)

/-- The column loop finishes a column write. -/
theorem lpColDone {d A : ℕ} {μb μ' : ℕ → ℤ} (L : List (Fin d → ZMod 2)) (w : Fin d → ZMod 2)
    (hL : L.length < d) (h : SelectorGoodBinaryMatrixLoaded μb A (lpGatherMatrix L))
    (hw : ∀ t (ht : t < d), μ' (A+t*d+L.length) = ((w ⟨t, ht⟩).val : ℤ))
    (hz : ∀ z, (∀ t < d, z ≠ A+t*d+L.length) → μ' z = μb z) :
    SelectorGoodBinaryMatrixLoaded μ' A (lpGatherMatrix (L ++ [w])) :=
  lpGather_append L w hL h hw fun t _ c hc hne => hz _ fun t' _ he => by
    have := lpCell_ne (t := t) (t' := t') hc hL hne
    omega

theorem lpCol_outside {d A z c : ℕ} (hc : c < d) (hz : z < A ∨ A+d*d ≤ z) :
    ∀ t < d, z ≠ A+t*d+c := fun t ht => by
  have := lpCell_lt ht hc; omega

/-- The gather loop invariant. -/
def lpGInv {d W F : ℕ} (S' : Fin F → Finset (Fin W)) (T : Matrix (Fin d) (Fin W) (ZMod 2))
    (j : Fin W) (a : ℕ) (i : Fin F) (rb cp dst V A : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (Lk : List (Fin d → ZMod 2)) (l : List ℤ) (μ' : ℕ → ℤ) (r' : Set ℤ) : Prop :=
  frame l 0 = d ∧ frame l 1 = W ∧ frame l 2 = rb ∧ frame l 3 = cp ∧ frame l 4 = dst ∧
    frame l 5 = j.val ∧ frame l 6 = V ∧ frame l 7 = A ∧
    frame l 9 = (Lk.length : ℤ) ∧
    SelectorGoodBinaryMatrixLoaded μ' A (lpGatherMatrix Lk) ∧
    (∀ z, (z < A ∨ A+d*d ≤ z) → μ' z = μ z) ∧ r ⊆ r' ∧ oracleLightDenseSpan r' A (d*d)

theorem lpGInv_setLocal {d W F : ℕ} {S' : Fin F → Finset (Fin W)}
    {T : Matrix (Fin d) (Fin W) (ZMod 2)} {j : Fin W} {a : ℕ} {i : Fin F} {rb cp dst V A : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} {k : List (Fin d → ZMod 2)} {l : List ℤ} {μ' : ℕ → ℤ} {r' : Set ℤ}
    {x : ℕ} (z : ℤ)
    (h : lpGInv S' T j a i rb cp dst V A μ r k l μ' r') (hx : x = 8 ∨ 9 < x) :
    lpGInv S' T j a i rb cp dst V A μ r k (setLocal l x z) μ' r' := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g9, rest⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rest⟩ <;>
    rw [← update_frame_setLocal, Function.update_of_ne (by omega)] <;> assumption

theorem lpGather_spec : LpGatherSpec := by
  refine ⟨200, ?_⟩
  intro lim P b hInst dep d W F tab dst V A comp S T j a i μ r hDep hSpace hOne hdW ha hDst hTab
    hVA hA hTabH hTabL hMat hMatL hCand hCandL hLd
  have hb : P[b+5]? = some (lpGatherBody b) := by rw [locPassLib_at hInst 5 (by norm_num)]; rfl
  have hFill : P[b+12]? = some fillBody := by rw [locPassLib_at hInst 12 (by norm_num)]; rfl
  set S' := locPassSubsets S comp with hS'
  have hjW := j.isLt
  have hiF := i.isLt
  have hiW : i.val*W+W ≤ W*F := by
    have := Nat.mul_le_mul_right W (show i.val+1 ≤ F from i.isLt)
    rw [Nat.add_mul, one_mul] at this; rw [Nat.mul_comm W F]; omega
  have hWF : W ≤ W*F := Nat.le_mul_of_pos_right _ (by omega)
  have hflag : ∀ q < W, μ (tab+i.val*W+q) = if lpRowFlag S i q then 1 else 0 :=
    fun q hq => lpTab_flag hTabH i q hq
  have hflagL : ∀ q < W, ((tab+i.val*W+q : ℕ) : ℤ) ∈ r := fun q hq => by
    have := hTabL (i.val*W+q) (by omega) (by push_cast; omega)
    push_cast at this ⊢; convert this using 1; ring
  have hlen : ∀ k ≤ j.val, (lpLp S' T j a i k).length ≤ d := fun k hk =>
    (lpLp_mono S' T j a i k j.val hk le_rfl).trans (by rw [lpLp_full]; exact hLd)
  have hdd : d*d ≤ W*W := Nat.mul_le_mul hdW hdW
  have hjd : j.val*d ≤ W*W := Nat.mul_le_mul hjW.le hdW
  have hWsq : (W+1)^2 = W*W+2*W+1 := by ring
  have hJ : j.val*(1+(30*d+80)+7)+1+5 = 30*(j.val*d)+88*j.val+6 := by ring
  have hdw : (d : ℤ) ≤ lim.word := by omega
  have hddA : (((d*d : ℕ)) : ℤ) = (d : ℤ)*(d : ℤ) := by push_cast; ring
  have hiWz : (((i.val*W : ℕ)) : ℤ) = (i.val : ℤ)*(W : ℤ) := by push_cast; ring
  refine IMeets.of_body hb ?_
  unfold lpGatherBody
  refine IEnds.callToThen (fill_imeets (d := dep+1) (dst := A) (n := d*d) (x := 0) (r := r) hFill
    hSpace (by omega)) (by lq_side []) (lp_reads_regs _ rfl) (by omega)
    (by simp [Expr.cost, fillTime]; omega) ?_
  rintro ret μ1 r1 ⟨hz1, hS1, hr1, hd1⟩
  have hμ1 : ∀ z, (z < A ∨ A+d*d ≤ z) → μ1 z = μ z := fun z hz => hS1 z hz
  refine IEnds.setToThen 0 (by lq_side []) (reads_reg rfl) (by simp [Expr.cost, fillTime]; omega) ?_
  refine IEnds.setToThen (if lpRowFlag S i j.val then 1 else 0)
    (lp_load_gives (addr := tab+i.val*W+j.val) (by lq_side []) (by omega)
      (by show μ1 _ = _; rw [hμ1 _ (by omega), hflag _ hjW]))
    (lp_load_reads (addr := tab+i.val*W+j.val) (reads_reg rfl) (by lq_side []) (hr1 (hflagL _ hjW)))
    (by simp [Expr.cost, fillTime]; omega) ?_
  refine IEnds.lpCompl comp (lpRowFlag S i j.val) hOne (by lq_side []) (by lq_side [])
    (by simp [Expr.cost, fillTime]; omega) ?_
  rw [lpRowFlag_comp S comp i j.val hjW, ← hS']
  -- column 0: the candidate
  refine IEnds.seq (4+(d*(1+20+7)+1+5)+3) (Q₁ := fun σ r' => ∃ l μ', σ = ⟨frame l, μ'⟩ ∧
      lpGInv S' T j a i (tab+i.val*W) comp.toNat dst V A μ r (lpLp S' T j a i 0) l μ' r') ?_ ?_
    (by simp [Expr.cost, fillTime]; omega)
  · have hLp0 : lpLp S' T j a i 0 = if lpRowFlag S' i j.val then [locCandidate d a] else [] := by
      simp [lpLp, lpG]
    have hLoad0 : SelectorGoodBinaryMatrixLoaded μ1 A
        (lpGatherMatrix ([] : List (Fin d → ZMod 2))) := fun t c => by
      have := lpCell_lt t.isLt c.isLt
      simp only [lpGatherMatrix, List.length_nil, Nat.not_lt_zero, dite_false, ZMod.val_zero,
        Nat.cast_zero]
      rw [add_assoc]; exact hz1 _ this
    refine IEnds.ite (by lq_side []) (condReads_reg rfl rfl).2 (fun hc => ?_) (fun hc => ?_)
      (by simp [Cond.cost, Expr.cost] <;> omega)
    · have hf : lpRowFlag S' i j.val = true :=
        (lp_cond_flag (f := lpRowFlag S' i j.val) (by
          simp only [frame, List.getD_eq_getElem?_getD]; simp [frame_setLocal_get])).mp hc
      have h0d : 0 < d := by
        have := hlen 0 (by omega); rw [hLp0, if_pos hf] at this; simp at this; omega
      refine IEnds.seq (d*(1+20+7)+1+5) (lpColLoop
        d A 0 (fun t => V+t) (fun t => ((a / 2^(d-1-t) % 2 : ℕ) : ℤ)) (by lq_side []) hdw h0d
        (by omega) (fun l μ t ht h11 hl => ⟨?_, fun _ => reads_reg rfl⟩)
        (fun l μ t ht h11 hl => ⟨?_, fun _ => reads_reg rfl⟩) (fun t ht => by omega)
        (fun t ht => by omega) (fun t ht => by rw [hμ1 _ (by omega)]; exact hCand t ht)
        (fun t ht => hr1 (by have := hCandL t (by omega) (by exact_mod_cast ht); push_cast; exact this))
        (by simp [Expr.cost]) le_rfl) ?_
        (by simp [Cond.cost, Expr.cost]; omega)
      · have := lpCell_lt ht h0d
        have h7 := hl 7 (by decide); have h0 := hl 0 (by decide)
        have hm : ((t*d : ℕ) : ℤ) = (t : ℤ)*(d : ℤ) := by push_cast; ring
        lq_side [h11, h7, h0]
      · have h6 := hl 6 (by decide)
        lq_side [h11, h6]
      · rintro σ r' ⟨l, μ', rfl, gl, gw, gz, gr⟩
        refine IEnds.setTo 1 (by lq_side []) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
        refine ⟨_, μ', rfl, ?_⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr1.trans gr,
          fun z hz hl => gr (hd1 z hz hl)⟩
        · have := gl 0 (by decide); lq_side [this]
        · have := gl 1 (by decide); lq_side [this]
        · have := gl 2 (by decide); lq_side [this]
        · have := gl 3 (by decide); lq_side [this]
        · have := gl 4 (by decide); lq_side [this]
        · have := gl 5 (by decide); lq_side [this]
        · have := gl 6 (by decide); lq_side [this]
        · have := gl 7 (by decide); lq_side [this]
        · rw [hLp0, if_pos hf]; lq_side []
        · rw [hLp0, if_pos hf]
          have := lpColDone (μb := μ1) (μ' := μ') [] (locCandidate d a) (by simpa using h0d) hLoad0
            (fun t ht => by
              simp only [List.length_nil]; rw [gw t ht]
              simp only [locCandidate]; rw [lpZMod_val])
            (fun z hz => gz z (by simpa using hz))
          simpa using this
        · intro z hz
          rw [gz z (lpCol_outside h0d hz), hμ1 z hz]
    · have hf : lpRowFlag S' i j.val = false := by
        have := (lp_cond_flag (f := lpRowFlag S' i j.val) (by
          simp only [frame, List.getD_eq_getElem?_getD]; simp [frame_setLocal_get])).not.mp hc
        simpa using this
      have hL0 : lpLp S' T j a i 0 = [] := by
        rw [hLp0, if_neg (show ¬ (lpRowFlag S' i j.val = true) by simp [hf])]
      refine IEnds.skip ⟨_, μ1, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hμ1, hr1, hd1⟩
      all_goals try rw [hL0]
      all_goals try lq_side []
      exact hLoad0
  · rintro σ r' ⟨l, μ', rfl, hI⟩
    have hT1 := hI.2.2.2.2.2.2.2.2.2.2.2.1
    refine IEnds.seq (j.val*(1+(30*d+80)+7)+1+5) (Q₁ := fun σ r'' => ∃ l μ'', σ = ⟨frame l, μ''⟩ ∧
        lpGInv S' T j a i (tab+i.val*W) comp.toNat dst V A μ r (lpLp S' T j a i j.val) l μ'' r'')
      (IEnds.forFrame (fun k => lpGInv S' T j a i (tab+i.val*W) comp.toNat dst V A μ r
          (lpLp S' T j a i k)) j.val (30*d+80)
        (lpGInv_setLocal 0 hI (by omega)) ?_ (fun l μ r h => ⟨l, μ, rfl, h⟩) ?_ (by omega)
        (by simp [Expr.cost])) ?_ (by simp [Expr.cost, fillTime]; omega)
    · rintro k l μk rk hk h12 ⟨g0, g1, g2, g3, g4, g5, g6, g7, g9, gL, gout, gr, gd⟩
      set q := j.val-1-k with hq
      have hqj : q < j.val := by omega
      have hqW : q < W := by omega
      refine IEnds.setToThen (q : ℤ) (by lq_side [g5, h12]) (reads_reg rfl)
        (by simp [Expr.cost]) ?_
      refine IEnds.setToThen (if lpRowFlag S i q then 1 else 0)
        (lp_load_gives (addr := tab+i.val*W+q) (by lq_side [g2]) (by omega)
          (by show μk _ = _; rw [gout _ (by omega), hflag _ hqW]))
        (lp_load_reads (addr := tab+i.val*W+q) (reads_reg rfl) (by lq_side [g2])
          (gr (hflagL _ hqW)))
        (by simp [Expr.cost]) ?_
      refine IEnds.lpCompl comp (lpRowFlag S i q) hOne (by lq_side [g3]) (by lq_side [])
        (by simp [Expr.cost] <;> omega) ?_
      rw [lpRowFlag_comp S comp i q hqW, ← hS']
      have hsucc := lpLp_succ S' T j a i k hk
      rw [← hq] at hsucc
      refine IEnds.ite (by lq_side []) (condReads_reg rfl rfl).2 (fun hc => ?_) (fun hc => ?_)
        (by simp [Cond.cost, Expr.cost] <;> omega)
      · have hf : lpRowFlag S' i q = true :=
          (lp_cond_flag (f := lpRowFlag S' i q) (by
            simp only [frame, List.getD_eq_getElem?_getD]; simp [frame_setLocal_get])).mp hc
        rw [if_pos hf] at hsucc
        have hlt : (lpLp S' T j a i k).length < d := by
          have := hlen (k+1) (by omega); rw [hsucc, List.length_append] at this; simp at this
          omega
        set c := (lpLp S' T j a i k).length with hcdef
        refine IEnds.seq (d*(1+20+7)+1+5) (lpColLoop d A c (fun t => dst+t*W+q)
          (fun t => if h : t < d then ((lpColN T q ⟨t, h⟩).val : ℤ) else 0) (by lq_side [g0])
          hdw hlt (by omega) (fun l μ t ht h11 hl => ⟨?_, fun _ => reads_reg rfl⟩)
          (fun l μ t ht h11 hl => ⟨?_, fun _ => reads_reg rfl⟩) (fun t ht => ?_)
          (fun t ht => ?_) (fun t ht => ?_) (fun t ht => gr (hMatL t ht q hqj))
          (by simp [Expr.cost]) le_rfl) ?_ (by simp [Cond.cost, Expr.cost]; omega)
        · have := lpCell_lt ht hlt
          have h7 := hl 7 (by decide); have h0 := hl 0 (by decide); have h9 := hl 9 (by decide)
          have hm : ((t*d : ℕ) : ℤ) = (t : ℤ)*(d : ℤ) := by push_cast; ring
          lq_side [h11, h7, h0, h9, g7, g0, g9]
        · have h4 := hl 4 (by decide); have h1 := hl 1 (by decide); have h13 := hl 13 (by decide)
          have := lpCell_lt (d := W) (show t < W by omega) hqW
          have : t*W+q < d*W := by
            have := Nat.mul_le_mul_right W (show t+1 ≤ d from ht)
            rw [Nat.add_mul, one_mul] at this; omega
          have hm : ((t*W : ℕ) : ℤ) = (t : ℤ)*(W : ℤ) := by push_cast; ring
          lq_side [h11, h4, h1, h13, g4, g1]
        · have : t*W+q < d*W := by
            have := Nat.mul_le_mul_right W (show t+1 ≤ d from ht)
            rw [Nat.add_mul, one_mul] at this; omega
          omega
        · have : t*W+q < d*W := by
            have := Nat.mul_le_mul_right W (show t+1 ≤ d from ht)
            rw [Nat.add_mul, one_mul] at this; omega
          omega
        · have : t*W+q < d*W := by
            have := Nat.mul_le_mul_right W (show t+1 ≤ d from ht)
            rw [Nat.add_mul, one_mul] at this; omega
          rw [gout _ (by omega), dif_pos ht, hMat ⟨t, ht⟩ ⟨q, hqW⟩ hqj]
          simp [lpColN, hqW]
        · rintro σ r'' ⟨l', μ', rfl, gl, gw, gz, gr'⟩
          refine IEnds.setTo ((c : ℤ)+1) (by have := gl 9 (by decide); lq_side [this, g9])
            (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
          refine ⟨_, μ', rfl, by have := gl 12 (by decide); lq_side [this, h12], ?_⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, gr.trans gr',
            fun z hz hl => gr' (gd z hz hl)⟩
          · have := gl 0 (by decide); lq_side [this, g0]
          · have := gl 1 (by decide); lq_side [this, g1]
          · have := gl 2 (by decide); lq_side [this, g2]
          · have := gl 3 (by decide); lq_side [this, g3]
          · have := gl 4 (by decide); lq_side [this, g4]
          · have := gl 5 (by decide); lq_side [this, g5]
          · have := gl 6 (by decide); lq_side [this, g6]
          · have := gl 7 (by decide); lq_side [this, g7]
          · rw [hsucc]; lq_side [hcdef]
          · rw [hsucc]
            exact lpColDone (μb := μk) _ (lpColN T q) hlt gL
              (fun t ht => by rw [← hcdef, gw t ht, dif_pos ht])
              (fun z hz => gz z (by rw [hcdef]; exact hz))
          · intro z hz
            rw [gz z (lpCol_outside hlt hz), gout z hz]
      · have hf : lpRowFlag S' i q = false := by
          have := (lp_cond_flag (f := lpRowFlag S' i q) (by
            simp only [frame, List.getD_eq_getElem?_getD]; simp [frame_setLocal_get])).not.mp hc
          simpa using this
        rw [if_neg (show ¬ (lpRowFlag S' i q = true) by simp [hf]), List.append_nil] at hsucc
        refine IEnds.skip ⟨_, μk, rfl, by lq_side [h12], ?_⟩
        rw [hsucc]
        refine lpGInv_setLocal _ ?_ (by omega)
        refine lpGInv_setLocal _ ?_ (by omega)
        refine lpGInv_setLocal _ ?_ (by omega)
        refine lpGInv_setLocal _ ?_ (by omega)
        exact ⟨g0, g1, g2, g3, g4, g5, g6, g7, g9, gL, gout, gr, gd⟩
    · rintro k l μk rk hk ⟨g0, g1, g2, g3, g4, g5, -⟩
      exact ⟨by lq_side [g5], by simp only [Expr.val]; exact g5, reads_reg rfl⟩
    · rintro σ r'' ⟨l, μ'', rfl, g0, g1, g2, g3, g4, g5, g6, g7, g9, gL, gout, gr, gd⟩
      refine IEnds.setTo 0 (by lq_side []) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
      refine ⟨by rw [← lpLp_full]; exact gL, fun z hz => gout z hz, gr, gd⟩

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierP_Cover_LocPass_Arith` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Bignum procedures of the locator pass: `add`, `shiftedAdd`, `compare`

The bodies are the existing `selectorLocatorScoreAddBody`, `selectorLocatorShiftedScoreAddBody`
and `selectorLocatorScoreCompareBody`. Their `Meets` proofs are bridged to `IMeets` with
initialized lemmas proved here, and restated on canonical binary representations (`BnHolds`).
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate

/-! ## Binary digits -/

theorem lpPrefix_digits (x len : ℕ) :
    selectorLocatorScorePrefix 2 (fun t => x / 2^t % 2) len = x % 2^len := by
  induction len with
  | zero => simp [selectorLocatorScorePrefix, Nat.mod_one]
  | succ n ih =>
    unfold selectorLocatorScorePrefix at ih ⊢
    rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ]
    ring

theorem lpPrefix_lt (f : ℕ → ℕ) (len : ℕ) (hf : ∀ t < len, f t < 2) :
    selectorLocatorScorePrefix 2 f len < 2^len :=
  selectorLocatorScorePrefix_lt 2 f len hf

theorem lpPrefix_digit (f : ℕ → ℕ) (len : ℕ) (hf : ∀ t < len, f t < 2) :
    ∀ t < len, selectorLocatorScorePrefix 2 f len / 2^t % 2 = f t := by
  induction len with
  | zero => intro t ht; omega
  | succ n ih =>
    intro t ht
    have hP := lpPrefix_lt f n (fun i hi => hf i (by omega))
    have hsplit : selectorLocatorScorePrefix 2 f (n+1) =
        selectorLocatorScorePrefix 2 f n + f n * 2^n := by
      unfold selectorLocatorScorePrefix; rw [Finset.sum_range_succ]
    rw [hsplit]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
    · obtain ⟨c, hc⟩ : ∃ c, n = t+(c+1) := ⟨n-t-1, by omega⟩
      have hpow : f n * 2^n = (f n * 2^c * 2) * 2^t := by
        rw [hc, pow_add, pow_succ]; ring
      rw [hpow, Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right,
        ih (fun i hi => hf i (by omega)) t ht]
    · rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hP, zero_add]
      exact Nat.mod_eq_of_lt (hf t ht)

/-- From the digit form of the existing specifications to `BnHolds`. -/
theorem lpBn_of_digits (μ : ℕ → ℤ) (base len : ℕ) (f : ℕ → ℕ) (hf : ∀ t < len, f t < 2)
    (hμ : ∀ t < len, μ (base+t) = (f t : ℤ)) :
    BnHolds μ base len (selectorLocatorScorePrefix 2 f len) :=
  ⟨lpPrefix_lt f len hf, fun t ht => by rw [hμ t ht, lpPrefix_digit f len hf t ht]⟩

theorem lpBn_value {μ : ℕ → ℤ} {base len x : ℕ} (h : BnHolds μ base len x) :
    selectorLocatorScorePrefix 2 (fun t => x / 2^t % 2) len = x := by
  rw [lpPrefix_digits, Nat.mod_eq_of_lt h.1]

theorem lpBn_digits {μ : ℕ → ℤ} {base len x : ℕ} (h : BnHolds μ base len x) :
    ∀ t < len, x / 2^t % 2 < 2 ∧ μ (base+t) = ((x / 2^t % 2 : ℕ) : ℤ) :=
  fun t ht => ⟨Nat.mod_lt _ (by norm_num), h.2 t ht⟩

theorem lpBn_live {r : Set ℤ} {base len : ℕ} (h : oracleLightDenseSpan r base len) :
    ∀ i < len, ((base+i : ℕ) : ℤ) ∈ r := fun i hi => by
  have := h i (by omega) (by omega); push_cast; exact this

/-! ## `add` -/

theorem lpAdd_initialized {lim : Limits} {P : Program} {d t dst src len : ℕ} {μ : ℕ → ℤ}
    {out : State} {r : Set ℤ}
    (h : Exec lim P d selectorLocatorScoreAddBody ⟨frame [dst, src, len], μ⟩ out t)
    (hD : ∀ i < len, ((dst+i : ℕ) : ℤ) ∈ r) (hS : ∀ i < len, ((src+i : ℕ) : ℤ) ∈ r) :
    ∃ r', OracleNativeInitializedExec lim P d selectorLocatorScoreAddBody
      ⟨frame [dst, src, len], μ⟩ out t r r' ∧ r ⊆ r' := by
  unfold selectorLocatorScoreAddBody at h ⊢
  cases h with | seq hFor hRet =>
  obtain ⟨ready, hT, hInv⟩ := oracleNativeFor_initialized (m := len) (r := r) (v 2) _
    (fun j σ live => σ.loc 4 = j ∧ σ.loc 0 = dst ∧ σ.loc 1 = src ∧ σ.loc 2 = len ∧ r ⊆ live)
    hFor (by simp [frame]) (by
      rintro i σ live ⟨h4, h0, h1, h2, -⟩
      exact ⟨h4, by simp [Expr.val, h2], trivial⟩) (by
      rintro j hj a b work live ⟨h4, h0, h1, h2, hr⟩ hBody
      have hDj : (v 0 +' v 4).val a ∈ live := by
        simp only [Expr.val, Op.eval, h0, h4]; exact_mod_cast hr (hD j hj)
      have hSj : (v 1 +' v 4).val a ∈ live := by
        simp only [Expr.val, Op.eval, h1, h4]; exact_mod_cast hr (hS j hj)
      have R1 : OracleNativeExpressionReads a live (M (v 0 +' v 4) +' M (v 1 +' v 4) +' v 3) :=
        ⟨⟨⟨⟨trivial, trivial⟩, hDj⟩, ⟨⟨trivial, trivial⟩, hSj⟩⟩, trivial⟩
      cases hBody with | seq h1' h2' =>
      cases h1' with | set hs1 =>
      cases h2' with
      | iteTrue hs hc h3 =>
        cases h3 with | seq h4' h5' =>
        cases h4' with | store ha he hA =>
        cases h5' with | set hs5 =>
        refine ⟨_, .seq (.set hs1 R1) (.iteTrue hs hc ⟨trivial, trivial⟩
          (.seq (.store ha he hA ⟨trivial, trivial⟩ trivial) (.set hs5 trivial))), ?_⟩
        refine ⟨by simp [Function.update_apply, Expr.val, Op.eval, h4], by
          simp [Function.update_apply, h0], by simp [Function.update_apply, h1],
          by simp [Function.update_apply, h2], hr.trans (Set.subset_insert _ _)⟩
      | iteFalse hs hc h3 =>
        cases h3 with | seq h4' h5' =>
        cases h4' with | store ha he hA =>
        cases h5' with | set hs5 =>
        refine ⟨_, .seq (.set hs1 R1) (.iteFalse hs hc ⟨trivial, trivial⟩
          (.seq (.store ha he hA ⟨trivial, trivial⟩ ⟨trivial, trivial⟩) (.set hs5 trivial))), ?_⟩
        refine ⟨by simp [Function.update_apply, Expr.val, Op.eval, h4], by
          simp [Function.update_apply, h0], by simp [Function.update_apply, h1],
          by simp [Function.update_apply, h2], hr.trans (Set.subset_insert _ _)⟩)
  cases hRet with | set hs =>
  exact ⟨ready, .seq hT (.set hs trivial), hInv.2.2.2.2⟩

theorem lpAdd_imeets {lim : Limits} {P : Program} {p d dst src len x y : ℕ} {μ : ℕ → ℤ}
    {r : Set ℤ} (hp : P[p]? = some selectorLocatorScoreAddBody)
    (hDst : dst+len ≤ lim.space) (hSrc : src+len ≤ lim.space) (hApart : Apart dst len src len)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 3 ≤ lim.word)
    (hx : BnHolds μ dst len x) (hy : BnHolds μ src len y)
    (hD : ∀ i < len, ((dst+i : ℕ) : ℤ) ∈ r) (hS : ∀ i < len, ((src+i : ℕ) : ℤ) ∈ r) :
    IMeets lim P p d [(dst : ℤ), src, len] μ r (selectorLocatorScoreAddTime len)
      fun ret μ' r' => ∃ c z : ℕ, ret = c ∧ c ≤ 1 ∧ BnHolds μ' dst len z ∧ z+2^len*c = x+y ∧
        SameOutside μ μ' dst len ∧ r ⊆ r' := by
  have hM := selectorLocatorScoreAdd_meets (d := d) (fun t => x / 2^t % 2) (fun t => y / 2^t % 2)
    hp hDst hSrc hApart hSpace hSmall (lpBn_digits hx) (lpBn_digits hy)
  refine (IMeets.of_meets (r := r) (Rl := fun _ r' => r ⊆ r') hM ?_).mono le_rfl ?_
  · intro body out t hb he
    rw [hp, Option.some.injEq] at hb
    subst hb
    exact lpAdd_initialized he hD hS
  · rintro ret μ' r' ⟨⟨hRet, hOut, hSame⟩, hr⟩
    set a : ℕ → ℕ := fun t => x / 2^t % 2
    set b' : ℕ → ℕ := fun t => y / 2^t % 2
    have hc := selectorLocatorCarry_le a b' len (fun t _ => Nat.mod_lt _ (by norm_num))
      (fun t _ => Nat.mod_lt _ (by norm_num))
    have hdig : ∀ t < len, selectorLocatorAddDigit a b' t < 2 :=
      fun t _ => Nat.mod_lt _ (by norm_num)
    refine ⟨_, _, hRet, hc, lpBn_of_digits μ' dst len _ hdig hOut, ?_, hSame, hr⟩
    have hv := selectorLocatorAdd_value a b' len
    rw [lpBn_value hx, lpBn_value hy] at hv
    exact hv

/-! ## `compare` -/

theorem lpCompare_initialized {lim : Limits} {P : Program} {d t left right len : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (h : Exec lim P d selectorLocatorScoreCompareBody ⟨frame [left, right, len], μ⟩ out t)
    (hL : ∀ i < len, ((left+i : ℕ) : ℤ) ∈ r) (hR : ∀ i < len, ((right+i : ℕ) : ℤ) ∈ r) :
    ∃ r', OracleNativeInitializedExec lim P d selectorLocatorScoreCompareBody
      ⟨frame [left, right, len], μ⟩ out t r r' ∧ r ⊆ r' := by
  unfold selectorLocatorScoreCompareBody at h ⊢
  cases h with | seq hFor hRet =>
  obtain ⟨ready, hT, hInv⟩ := oracleNativeFor_initialized (m := len) (r := r) (v 2) _
    (fun j σ live => σ.loc 4 = j ∧ σ.loc 0 = left ∧ σ.loc 1 = right ∧ σ.loc 2 = len ∧ r ⊆ live)
    hFor (by simp [frame]) (by
      rintro i σ live ⟨h4, h0, h1, h2, -⟩
      exact ⟨h4, by simp [Expr.val, h2], trivial⟩) (by
      rintro j hj a b work live ⟨h4, h0, h1, h2, hr⟩ hBody
      have hLj : (v 0 +' v 4).val a ∈ live := by
        simp only [Expr.val, Op.eval, h0, h4]; exact_mod_cast hr (hL j hj)
      have hRj : (v 1 +' v 4).val a ∈ live := by
        simp only [Expr.val, Op.eval, h1, h4]; exact_mod_cast hr (hR j hj)
      have C1 : OracleNativeConditionReads a live (M (v 0 +' v 4) <' M (v 1 +' v 4)) :=
        ⟨⟨⟨trivial, trivial⟩, hLj⟩, ⟨⟨trivial, trivial⟩, hRj⟩⟩
      have C2 : OracleNativeConditionReads a live (M (v 1 +' v 4) <' M (v 0 +' v 4)) :=
        ⟨⟨⟨trivial, trivial⟩, hRj⟩, ⟨⟨trivial, trivial⟩, hLj⟩⟩
      have hK : ∀ (b : State), (b.loc = a.loc ∨ b.loc = Function.update a.loc 3 (b.loc 3)) →
          (b.loc 4 = j ∧ b.loc 0 = left ∧ b.loc 1 = right ∧ b.loc 2 = len) := by
        rintro b (hb | hb) <;> rw [hb] <;> simp [Function.update_apply, h4, h0, h1, h2]
      cases hBody with
      | iteTrue hs hc h3 =>
        cases h3 with | set hs3 =>
        refine ⟨_, .iteTrue hs hc C1 (.set hs3 ⟨trivial, trivial⟩), ?_⟩
        refine ⟨by simp [Function.update_apply, Expr.val, Op.eval, h4], by
          simp [Function.update_apply, h0], by simp [Function.update_apply, h1],
          by simp [Function.update_apply, h2], hr⟩
      | iteFalse hs hc h3 =>
        cases h3 with
        | iteTrue hs' hc' h4' =>
          cases h4' with | set hs4 =>
          refine ⟨_, .iteFalse hs hc C1 (.iteTrue hs' hc' C2 (.set hs4 trivial)), ?_⟩
          refine ⟨by simp [Function.update_apply, Expr.val, Op.eval, h4], by
            simp [Function.update_apply, h0], by simp [Function.update_apply, h1],
            by simp [Function.update_apply, h2], hr⟩
        | iteFalse hs' hc' h4' =>
          cases h4'
          refine ⟨_, .iteFalse hs hc C1 (.iteFalse hs' hc' C2 .skip), ?_⟩
          refine ⟨by simp [Function.update_apply, Expr.val, Op.eval, h4], by
            simp [Function.update_apply, h0], by simp [Function.update_apply, h1],
            by simp [Function.update_apply, h2], hr⟩)
  cases hRet with | set hs =>
  exact ⟨ready, .seq hT (.set hs trivial), hInv.2.2.2.2⟩

theorem lpCompare_imeets {lim : Limits} {P : Program} {p d left right len x y : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} (hp : P[p]? = some selectorLocatorScoreCompareBody)
    (hLeft : left+len ≤ lim.space) (hRight : right+len ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 3 ≤ lim.word)
    (hx : BnHolds μ left len x) (hy : BnHolds μ right len y)
    (hL : ∀ i < len, ((left+i : ℕ) : ℤ) ∈ r) (hR : ∀ i < len, ((right+i : ℕ) : ℤ) ∈ r) :
    IMeets lim P p d [(left : ℤ), right, len] μ r (selectorLocatorScoreCompareTime len)
      fun ret μ' r' => ret = selectorLocatorScoreComparison x y ∧ μ' = μ ∧ r ⊆ r' := by
  have hM := selectorLocatorScoreCompare_meets (d := d) (radix := 2) (fun t => x / 2^t % 2)
    (fun t => y / 2^t % 2) hp hLeft hRight hSpace (by omega) (by omega)
    (lpBn_digits hx) (lpBn_digits hy)
  refine (IMeets.of_meets (r := r) (Rl := fun _ r' => r ⊆ r') hM ?_).mono le_rfl ?_
  · intro body out t hb he
    rw [hp, Option.some.injEq] at hb
    subst hb
    exact lpCompare_initialized he hL hR
  · rintro ret μ' r' ⟨⟨hRet, hOut⟩, hr⟩
    rw [lpBn_value hx, lpBn_value hy] at hRet
    exact ⟨hRet, hOut, hr⟩

/-! ## `shiftedAdd` -/

theorem lpBit_low (A z s t : ℕ) (ht : t < s) : (A+2^s*z)/2^t%2 = A/2^t%2 := by
  obtain ⟨c, hc⟩ : ∃ c, s = t+(c+1) := ⟨s-t-1, by omega⟩
  have : 2^s*z = (2^c*z*2)*2^t := by rw [hc, pow_add, pow_succ]; ring
  rw [this, Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]

theorem lpBit_high (A z s t : ℕ) (hA : A < 2^s) (ht : s ≤ t) :
    (A+2^s*z)/2^t%2 = z/2^(t-s)%2 := by
  have : 2^t = 2^s*2^(t-s) := by rw [← pow_add, Nat.add_sub_cancel' ht]
  rw [this, ← Nat.div_div_eq_div_mul, mul_comm (2^s) z, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt hA, zero_add]

/-- `Y[s..n) += X[0..n-s)`, as a value: `Y + 2^s·(X mod 2^(n-s))`. -/
theorem lpShiftedAdd_imeets {lim : Limits} {P : Program} {p pAdd d dst src len shift x y : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ}
    (hp : P[p]? = some (selectorLocatorShiftedScoreAddBody pAdd))
    (ha : P[pAdd]? = some selectorLocatorScoreAddBody) (hDepth : d < lim.depth)
    (hShift : shift ≤ len) (hDst : dst+len ≤ lim.space) (hSrc : src+len ≤ lim.space)
    (hApart : Apart dst len src len)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 3 ≤ lim.word)
    (hy : BnHolds μ dst len y) (hx : BnHolds μ src len x)
    (hD : ∀ i < len, ((dst+i : ℕ) : ℤ) ∈ r) (hS : ∀ i < len, ((src+i : ℕ) : ℤ) ∈ r)
    (hFit : y+2^shift*x < 2^len) :
    IMeets lim P p d [(dst : ℤ), src, len, shift] μ r (62*len+60)
      fun _ μ' r' => BnHolds μ' dst len (y+2^shift*x) ∧ SameOutside μ μ' dst len ∧ r ⊆ r' := by
  have hxs : x < 2^(len-shift) := by
    by_contra hc
    have : 2^shift*2^(len-shift) ≤ 2^shift*x := Nat.mul_le_mul_left _ (by omega)
    rw [← pow_add, Nat.add_sub_cancel' hShift] at this
    omega
  -- the suffix of `dst` from `shift`
  have hySuf : BnHolds μ (dst+shift) (len-shift) (y / 2^shift) := by
    refine ⟨?_, fun t ht => ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hShift]
      exact hy.1
    · rw [show dst+shift+t = dst+(shift+t) by omega, hy.2 (shift+t) (by omega),
        Nat.div_div_eq_div_mul, ← pow_add]
  have hxPre : BnHolds μ src (len-shift) x := ⟨hxs, fun t ht => hx.2 t (by omega)⟩
  have hAdd := lpAdd_imeets (d := d+1) (r := r) ha (by omega) (by omega)
    (by unfold Apart at *; omega) hSpace hSmall hySuf hxPre
    (fun i hi => by have := hD (shift+i) (by omega); rwa [show dst+(shift+i) = dst+shift+i by omega] at this)
    (fun i hi => hS i (by omega))
  refine IMeets.of_body hp ?_
  unfold selectorLocatorShiftedScoreAddBody
  refine IEnds.call (x := 0) (vals := [((dst+shift : ℕ) : ℤ), src, ((len-shift : ℕ) : ℤ)]) hAdd
    (by intro e he; simp at he; rcases he with rfl | rfl | rfl <;> lp_side []) ?_
    (by intro e he; simp at he; rcases he with rfl | rfl | rfl <;> exact reads_reg rfl) hDepth
    (by simp [selectorLocatorScoreAddTime, Expr.cost]; omega) ?_
  · simp [Expr.val, Op.eval, frame]; omega
  · rintro ret μ' r' ⟨c, z, -, hc, hz, hval, hSame, hr⟩
    -- no carry: the total fits
    have hylo : y = y % 2^shift + 2^shift*(y / 2^shift) := (Nat.mod_add_div y _).symm
    have hc0 : c = 0 := by
      by_contra hne
      have h1 : 2^(len-shift) ≤ y / 2^shift + x := by
        have : 2^(len-shift)*1 ≤ 2^(len-shift)*c := Nat.mul_le_mul_left _ (by omega)
        omega
      have h2 : 2^shift*2^(len-shift) ≤ 2^shift*(y/2^shift+x) := Nat.mul_le_mul_left _ h1
      rw [← pow_add, Nat.add_sub_cancel' hShift, mul_add] at h2
      have := Nat.mul_div_le y (2^shift)
      omega
    subst hc0
    simp only [mul_zero, add_zero] at hval
    have key : y+2^shift*x = y%2^shift+2^shift*z := by
      rw [hval, mul_add]; omega
    have hmod : y%2^shift < 2^shift := Nat.mod_lt _ (by positivity)
    refine ⟨⟨hFit, fun t ht => ?_⟩, fun w hw => ?_, hr⟩
    · show μ' (dst+t) = _
      rw [key]
      by_cases hts : t < shift
      · rw [hSame (dst+t) (by unfold Outside; omega), hy.2 t ht, lpBit_low _ _ _ _ hts]
        have h := lpBit_low (y%2^shift) (y/2^shift) shift t hts
        rw [← hylo] at h
        rw [h]
      · have := hz.2 (t-shift) (by omega)
        rw [show dst+shift+(t-shift) = dst+t by omega] at this
        rw [this, lpBit_high _ _ _ _ hmod (by omega)]
    · exact hSame w (by unfold Outside at *; omega)

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierP_Cover_LocPass_Term` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `mul` and `term` of the locator pass
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate

theorem lpBn_zero {μ : ℕ → ℤ} {base len : ℕ} (h : ∀ i < len, μ (base+i) = 0) :
    BnHolds μ base len 0 :=
  ⟨by positivity, fun t ht => by rw [h t ht]; simp⟩

theorem lpBn_congr {μ μ' : ℕ → ℤ} {base len x : ℕ} (h : BnHolds μ base len x)
    (he : ∀ i < len, μ' (base+i) = μ (base+i)) : BnHolds μ' base len x :=
  ⟨h.1, fun t ht => by rw [he t ht, h.2 t ht]⟩

theorem lpPow_bit (s t : ℕ) : 2^s / 2^t % 2 = if t = s then 1 else 0 := by
  rcases lt_trichotomy t s with h | rfl | h
  · obtain ⟨c, rfl⟩ : ∃ c, s = t+(c+1) := ⟨s-t-1, by omega⟩
    rw [pow_add, Nat.mul_div_cancel_left _ (by positivity), pow_succ]
    simp <;> omega
  · simp
  · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h)]; simp <;> omega

theorem lpMul_imeets {lim : Limits} {P : Program} {b : ℕ} (hInst : Installed P b (locPassLib b))
    {dep X Y n d c x : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hDep : dep+3 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 3 ≤ lim.word)
    (hcd : c < d) (hdn : d ≤ n) (hXY : X+n ≤ Y) (hY : Y+n ≤ lim.space)
    (hx : BnHolds μ X n x) (hXl : oracleLightDenseSpan r X n) (hfit : x*(2^d-2^c) < 2^n) :
    IMeets lim P (b+7) dep [(X : ℤ), Y, n, d, c] μ r (100*((d+1)*(n+1)))
      fun _ μ' r' => BnHolds μ' X n (x*(2^d-2^c)) ∧
        (∀ z, (z < X ∨ Y+n ≤ z) → μ' z = μ z) ∧ r ⊆ r' ∧ oracleLightDenseSpan r' X n := by
  have hb : P[b+7]? = some (lpMulBody b) := by rw [locPassLib_at hInst 7 (by norm_num)]; rfl
  have hFill : P[b+12]? = some fillBody := by rw [locPassLib_at hInst 12 (by norm_num)]; rfl
  have hCopy : P[b+13]? = some copyBody := by rw [locPassLib_at hInst 13 (by norm_num)]; rfl
  have hSh : P[b+9]? = some (selectorLocatorShiftedScoreAddBody (b+10)) := by
    rw [locPassLib_at hInst 9 (by norm_num)]; rfl
  have hAdd : P[b+10]? = some selectorLocatorScoreAddBody := by
    rw [locPassLib_at hInst 10 (by norm_num)]; rfl
  have hpc : 2^c ≤ 2^d := Nat.pow_le_pow_right (by norm_num) hcd.le
  have hnW : (n : ℤ) ≤ lim.word := by omega
  have hTot : 100*((d+1)*(n+1)) = 100*(d*n)+100*d+100*n+100 := by ring
  have hLoopT : (d-c)*((v 3 -' v 4).cost+(62*n+68)+7)+(v 3 -' v 4).cost+5 ≤ 62*(d*n)+78*d+8 := by
    simp only [Expr.cost]
    have : (d-c)*(1+1+1+(62*n+68)+7) ≤ d*(62*n+78) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  refine IMeets.of_body hb ?_
  unfold lpMulBody
  refine IEnds.callToThen (fill_imeets (d := dep+1) (dst := Y) (n := n) (x := 0) (r := r) hFill hSpace (by omega))
    (by lp_side []) (by intro e he; simp at he; rcases he with rfl | rfl | rfl <;> exact reads_reg rfl)
    (by omega) (by simp [Expr.cost, fillTime]; omega) ?_
  rintro ret μ1 r1 ⟨hY0, hS1, hr1, hYl⟩
  have hx1 : BnHolds μ1 X n x := lpBn_congr hx fun i hi => hS1 _ (by unfold Outside; omega)
  let val : ℕ → ℕ := fun s => x*2^c*(2^s-1)
  have hval (s : ℕ) : val (s+1) = val s + 2^(c+s)*x := by
    have h1 : 2^(s+1)-1 = (2^s-1)+2^s := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := s); omega
    simp only [val]; rw [h1, mul_add, pow_add]; ring
  have hvalle (s : ℕ) (hs : s ≤ d-c) : val s ≤ x*(2^d-2^c) := by
    have : 2^c*(2^s-1) ≤ 2^d-2^c := by
      rw [Nat.mul_sub, ← pow_add, mul_one]
      have : 2^(c+s) ≤ 2^d := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    simp only [val]; rw [mul_assoc]; exact Nat.mul_le_mul_left _ this
  have hvalend : val (d-c) = x*(2^d-2^c) := by
    simp only [val]; rw [mul_assoc, Nat.mul_sub, ← pow_add, Nat.add_sub_cancel' hcd.le, mul_one]
  let Inv : ℕ → State → Set ℤ → Prop := fun s σ r' =>
    σ.loc 0 = X ∧ σ.loc 1 = Y ∧ σ.loc 2 = n ∧ σ.loc 3 = d ∧ σ.loc 4 = c ∧
      BnHolds σ.mem Y n (val s) ∧ (∀ z, (z < Y ∨ Y+n ≤ z) → σ.mem z = μ1 z) ∧ r1 ⊆ r'
  refine IEnds.seq ((d-c)*((v 3 -' v 4).cost+(62*n+68)+7)+(v 3 -' v 4).cost+5)
    (IEnds.for (i := 6) (hi := v 3 -' v 4) (Q := fun σ r' => Inv (d-c) σ r') Inv (d-c)
      (62*n+68) ?_ ?_ (fun σ r' _ h => h) ?_ (by omega) le_rfl) ?_ ?_
  · refine ⟨by simp [frame], by simp [frame], by simp [frame], by simp [frame], by simp [frame],
      ?_, fun z _ => rfl, le_rfl⟩
    simpa [val] using lpBn_zero hY0
  · rintro s σ r' hs hc ⟨g0, g1, g2, g3, g4, gY, gk, gr⟩
    have gX : BnHolds σ.mem X n x := lpBn_congr hx1 fun i hi => gk _ (by omega)
    have hSA := lpShiftedAdd_imeets (d := dep+1) (r := r') (shift := c+s) hSh hAdd (by omega)
      (by omega) hY (by omega) (by unfold Apart; omega) hSpace hSmall gY gX
      (fun i hi => by have := gr (hYl i (by omega) (by omega)); push_cast at this ⊢; exact this)
      (fun i hi => gr (hr1 (by have := hXl i (by omega) (by omega); push_cast; exact this)))
      (by rw [← hval]; exact lt_of_le_of_lt (hvalle (s+1) (by omega)) hfit)
    refine IEnds.call (x := 5) (vals := [(Y : ℤ), X, n, ((c+s : ℕ) : ℤ)]) hSA
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> lp_side [g0, g1, g2, g4, hc])
      (by simp [Expr.val, Op.eval, g0, g1, g2, g4, hc])
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> exact reads_reg rfl)
      (by omega) (by simp [Expr.cost]; omega) ?_
    rintro ret' μ' r'' ⟨hY', hS', hr''⟩
    refine ⟨by simp [Function.update_apply, hc], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, g0]
    · simp [Function.update_apply, g1]
    · simp [Function.update_apply, g2]
    · simp [Function.update_apply, g3]
    · simp [Function.update_apply, g4]
    · rw [hval]; exact hY'
    · intro z hz; rw [← gk z hz]; exact hS' z (by unfold Outside; omega)
    · exact gr.trans hr''
  · rintro s σ r' hs hc ⟨g0, g1, g2, g3, g4, -⟩
    refine ⟨by lp_side [g3, g4], by simp [Expr.val, Op.eval, g3, g4]; omega, reads_reg rfl⟩
  · rintro σ2 r2 ⟨g0, g1, g2, g3, g4, gY, gk, gr⟩
    have hYl2 : oracleLightDenseSpan r2 Y n := fun i hi hl => gr (hYl i hi hl)
    have hCp := copy_imeets (d := dep+1) (src := Y) (dst := X) (μ := σ2.mem) (r := r2) hCopy hSpace hY (by omega)
      (by unfold Apart; omega) hYl2
    refine IEnds.seq (3+2+copyTime n) (IEnds.call (x := 5) (vals := [(Y : ℤ), X, n]) hCp
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl <;> lp_side [g0, g1, g2])
      (by simp [Expr.val, g0, g1, g2])
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl <;> exact reads_reg rfl)
      (by omega) (by simp [Expr.cost]) (Q := fun σ' r' =>
        BnHolds σ'.mem X n (x*(2^d-2^c)) ∧ (∀ z, (z < X ∨ Y+n ≤ z) → σ'.mem z = μ z) ∧
          r ⊆ r' ∧ oracleLightDenseSpan r' X n) ?_) ?_ (by simp [copyTime, Expr.cost, fillTime] at hLoopT ⊢; omega)
    · rintro ret' μ' r' ⟨hc', hS', hr', hXl'⟩
      refine ⟨⟨hfit, fun t ht => ?_⟩, fun z hz => ?_, hr1.trans (gr.trans hr'), hXl'⟩
      · show μ' (X+t) = _
        rw [hc' t ht, gY.2 t ht, hvalend]
      · show μ' z = μ z
        rw [hS' z (by unfold Outside; omega), gk z (by omega)]
        exact hS1 z (by unfold Outside; omega)
    · rintro σ3 r3 ⟨h1, h2, h3, h4⟩
      exact IEnds.set (by simp [Expr.Safe]; omega) trivial
        (by simp [Expr.cost, copyTime, fillTime] at hLoopT ⊢; omega) ⟨h1, h2, h3, h4⟩
  · simp only [Expr.cost, fillTime, List.map, List.sum_cons, List.sum_nil] at hLoopT ⊢; omega

theorem lpNum_le (d a t : ℕ) :
    ∏ u ∈ Finset.range t, (2^d-2^(a+u)) ≤ 2^(d*t) := by
  have := independentScoreNumerator_le 2 d a t true
  simpa [independentScoreNumerator] using this

theorem lpTerm_spec : LpTermSpec := by
  refine ⟨300, ?_⟩
  intro lim P b hInst dep d X Y n a r shift μ live hDep hSpace hSmall har hfit hXY hY
  have hb : P[b+6]? = some (lpTermBody b) := by rw [locPassLib_at hInst 6 (by norm_num)]; rfl
  have hFill : P[b+12]? = some fillBody := by rw [locPassLib_at hInst 12 (by norm_num)]; rfl
  have hnW : (n : ℤ) ≤ lim.word := by omega
  have hTot : 300*((d+1)*(r+1)*(n+1)) = 300*(r*((d+1)*(n+1)))+300*(d*n)+300*d+300*n+300 := by
    ring
  have hLoopT : r*((v 5).cost+(100*((d+1)*(n+1))+8+2)+7)+(v 5).cost+5 =
      100*(r*((d+1)*(n+1)))+18*r+6 := by simp only [Expr.cost]; ring
  have hrn : r ≤ r*((d+1)*(n+1)) := Nat.le_mul_of_pos_right _ (by positivity)
  refine IMeets.of_body hb ?_
  unfold lpTermBody
  refine IEnds.callToThen (fill_imeets (d := dep+1) (dst := X) (n := n) (x := 0) (r := live) hFill hSpace (by omega))
    (by lp_side []) (by intro e he; simp at he; rcases he with rfl | rfl | rfl <;> exact reads_reg rfl)
    (by omega) (by simp [Expr.cost, fillTime]; omega) ?_
  rintro ret μ1 r1 ⟨hX0, hS1, hr1, hXl⟩
  have hsn : shift < n := by nlinarith [Nat.zero_le (d*r)]
  refine IEnds.storeToThen (X+shift) 1 (by lp_side []) (reads_reg rfl) (reads_reg rfl)
    (by simp [Expr.cost, fillTime]; omega) ?_
  let val : ℕ → ℕ := fun t => 2^shift*∏ u ∈ Finset.range t, (2^d-2^(a+u))
  have hvalfit (t : ℕ) (ht : t ≤ r) : val t < 2^n := by
    have h1 : val t ≤ 2^shift*2^(d*t) := Nat.mul_le_mul_left _ (lpNum_le d a t)
    have h2 : 2^shift*2^(d*t) < 2^n := by
      rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
    omega
  let Inv : ℕ → State → Set ℤ → Prop := fun t σ r' =>
    σ.loc 0 = d ∧ σ.loc 1 = X ∧ σ.loc 2 = Y ∧ σ.loc 3 = n ∧ σ.loc 4 = a ∧ σ.loc 5 = r ∧
      BnHolds σ.mem X n (val t) ∧ (∀ z, (z < X ∨ Y+n ≤ z) → σ.mem z = μ z) ∧ live ⊆ r' ∧
      oracleLightDenseSpan r' X n
  refine IEnds.seq (r*((v 5).cost+(100*((d+1)*(n+1))+8+2)+7)+(v 5).cost+5)
    (IEnds.for (i := 8) (hi := v 5) (Q := fun σ r' => Inv r σ r') Inv r
      (100*((d+1)*(n+1))+8+2) ?_ ?_ (fun σ r' _ h => h) ?_ (by
        have : r ≤ n := by
          rcases Nat.eq_zero_or_pos r with h | h
          · omega
          · have : r ≤ d*r := Nat.le_mul_of_pos_left r (by omega)
            omega
        omega) le_rfl) ?_ ?_
  · refine ⟨by simp [frame], by simp [frame], by simp [frame], by simp [frame], by simp [frame],
      by simp [frame], ⟨?_, fun t ht => ?_⟩, fun z hz => ?_, hr1.trans (Set.subset_insert _ _),
      fun i hi hl => Set.mem_insert_of_mem _ (hXl i hi hl)⟩
    · simpa [val] using Nat.pow_lt_pow_right (by norm_num : 1 < 2) hsn
    · show Function.update μ1 (X+shift) 1 (X+t) = (((2^shift*∏ u ∈ Finset.range 0,
        (2^d-2^(a+u))) / 2^t % 2 : ℕ) : ℤ)
      simp only [Finset.range_zero, Finset.prod_empty, mul_one, lpPow_bit]
      by_cases hts : t = shift
      · subst hts; simp
      · rw [Function.update_of_ne (by intro h; apply hts; omega), hX0 t ht, if_neg hts]; simp
    · show Function.update μ1 (X+shift) 1 z = μ z
      rw [Function.update_of_ne (by omega)]
      exact hS1 z (by unfold Outside; omega)
  · rintro t σ r' ht hc ⟨g0, g1, g2, g3, g4, g5, gX, gk, gr, gl⟩
    have hdn : d ≤ n := by
      have : d ≤ d*r := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hMul := lpMul_imeets (dep := dep+1) (x := val t) (c := a+t) (r := r') hInst
      (by omega) hSpace hSmall (by omega) hdn hXY hY gX gl (by
        have : val t*(2^d-2^(a+t)) = val (t+1) := by
          simp only [val]; rw [Finset.prod_range_succ]; ring
        rw [this]; exact hvalfit (t+1) (by omega))
    refine IEnds.call (x := 7) (T' := 100*((d+1)*(n+1))) (vals := [(X : ℤ), Y, n, d, ((a+t : ℕ) : ℤ)]) hMul
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;>
        lp_side [g0, g1, g2, g3, g4, hc])
      (by simp [Expr.val, Op.eval, g0, g1, g2, g3, g4, hc])
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl)
      (by omega) (by simp [Expr.cost]; omega) ?_
    rintro ret' μ' r'' ⟨hX', hS', hr'', hXl'⟩
    refine ⟨by simp [Function.update_apply, hc], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hXl'⟩
    · simp [Function.update_apply, g0]
    · simp [Function.update_apply, g1]
    · simp [Function.update_apply, g2]
    · simp [Function.update_apply, g3]
    · simp [Function.update_apply, g4]
    · simp [Function.update_apply, g5]
    · have : val t*(2^d-2^(a+t)) = val (t+1) := by
        simp only [val]; rw [Finset.prod_range_succ]; ring
      rw [← this]; exact hX'
    · intro z hz; show μ' z = μ z; rw [hS' z hz, gk z hz]
    · exact gr.trans hr''
  · rintro t σ r' ht hc ⟨g0, g1, g2, g3, g4, g5, -⟩
    exact ⟨trivial, by simp [Expr.val, g5], trivial⟩
  · rintro σ r' ⟨g0, g1, g2, g3, g4, g5, gX, gk, gr, gl⟩
    refine IEnds.set (by simp [Expr.Safe]; omega) trivial
      (by simp only [Expr.cost, fillTime, List.map, List.sum_cons, List.sum_nil] at hLoopT ⊢; omega)
      ⟨?_, gk, gr, gl⟩
    simpa [val, independentScoreNumerator, mul_comm] using gX
  · simp only [Expr.cost, fillTime, List.map, List.sum_cons, List.sum_nil] at hLoopT ⊢
    omega

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierP_Cover_LocPass_Score` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `score` of the locator pass, from the specifications of `cand` and `row`
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate

theorem lpTab_congr {W F : ℕ} {μ μ' : ℕ → ℤ} {tab : ℕ} {S : Fin F → Finset (Fin W)}
    (h : TabHolds μ tab S) (he : ∀ x, x < tab+W*F → μ' x = μ x) : TabHolds μ' tab S := by
  intro i q
  have : i.val*W+W ≤ W*F := by
    have := Nat.mul_le_mul_right W (show i.val+1 ≤ F from i.isLt)
    rw [Nat.add_mul, one_mul] at this; rw [Nat.mul_comm W F]; omega
  rw [he _ (by have := q.isLt; omega), h i q]

theorem lpMat_congr {d W : ℕ} {μ μ' : ℕ → ℤ} {dst : ℕ} {T : Matrix (Fin d) (Fin W) (ZMod 2)}
    {j : ℕ} (h : MatPrefix μ dst T j) (he : ∀ x, x < dst+d*W → μ' x = μ x) :
    MatPrefix μ' dst T j := by
  intro t q hq
  have : t.val*W+W ≤ d*W := by
    have := Nat.mul_le_mul_right W (show t.val+1 ≤ d from t.isLt)
    rw [Nat.add_mul, one_mul] at this; exact this
  rw [he _ (by have := q.isLt; omega), h t q hq]

theorem lpCand_congr {μ μ' : ℕ → ℤ} {V d a : ℕ} (h : CandHolds μ V d a)
    (he : ∀ t < d, μ' (V+t) = μ (V+t)) : CandHolds μ' V d a := fun t ht => by
  rw [he t ht, h t ht]

/-- The row summand, extended by zero. -/
def lpScoreF (d W F : ℕ) (S' : Fin F → Finset (Fin W)) (Aflag : Fin F → Bool)
    (T : Matrix (Fin d) (Fin W) (ZMod 2)) (j : Fin W) (a : ℕ) (k : ℕ) : ℕ :=
  if h : k < F then (if Aflag ⟨k, h⟩ then lpRowTerm d W F S' T j a ⟨k, h⟩ else 0) else 0

theorem lpScoreF_sum (d W F : ℕ) (S' : Fin F → Finset (Fin W)) (Aflag : Fin F → Bool)
    (T : Matrix (Fin d) (Fin W) (ZMod 2)) (j : Fin W) (a : ℕ) :
    ∑ k ∈ Finset.range F, lpScoreF d W F S' Aflag T j a k =
      locRoundScore d W F S' Aflag T j (locCandidate d a) := by
  unfold locRoundScore
  rw [Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp [lpScoreF, i.isLt, lpRowTerm]

theorem lp_cond_reg {l : List ℤ} {μ : ℕ → ℤ} {f : Bool} {x : ℕ}
    (hx : frame l x = if f then 1 else 0) :
    Cond.Holds ⟨frame l, μ⟩ (v x =' k 1) ↔ f = true := by
  simp only [Cond.Holds, Expr.val]
  rw [hx]
  cases f <;> simp

/-- The score loop invariant. -/
def lpSInv (d W F tab act dst scr j n a : ℕ) (useAct comp : Bool) (μ : ℕ → ℤ) (r : Set ℤ)
    (f : ℕ → ℕ) (k : ℕ) (l : List ℤ) (μk : ℕ → ℤ) (rk : Set ℤ) : Prop :=
  frame l 0 = d ∧ frame l 1 = W ∧ frame l 2 = F ∧ frame l 3 = tab ∧ frame l 4 = act ∧
    frame l 5 = useAct.toNat ∧ frame l 6 = comp.toNat ∧ frame l 7 = dst ∧ frame l 8 = scr ∧
    frame l 9 = j ∧ frame l 10 = n ∧
    (∃ h z : ℕ, frame l 13 = h ∧ h ≤ k ∧ BnHolds μk (scr+n+d) n z ∧
      h*2^n+z = ∑ k' ∈ Finset.range k, f k') ∧
    CandHolds μk (scr+n) d a ∧ (∀ x, (x < scr+n ∨ scr+4*n+2*d+d*d ≤ x) → μk x = μ x) ∧
    r ⊆ rk ∧ oracleLightDenseSpan rk (scr+n) d ∧ oracleLightDenseSpan rk (scr+n+d) n

theorem lpSInv_setLocal {d W F tab act dst scr j n a : ℕ} {useAct comp : Bool} {μ : ℕ → ℤ}
    {r : Set ℤ} {f : ℕ → ℕ} {k : ℕ} {l : List ℤ} {μk : ℕ → ℤ} {rk : Set ℤ} {x : ℕ} (z : ℤ)
    (h : lpSInv d W F tab act dst scr j n a useAct comp μ r f k l μk rk)
    (hx : x = 11 ∨ x = 12 ∨ 13 < x) :
    lpSInv d W F tab act dst scr j n a useAct comp μ r f k (setLocal l x z) μk rk := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, ⟨h, z', g13, rest1⟩, rest⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨h, z', ?_, rest1⟩, rest⟩ <;>
    rw [← update_frame_setLocal, Function.update_of_ne (by omega)] <;> assumption

theorem lpScore_spec_of (hCd : LpCandSpec) (hRw : LpRowSpec) : LpScoreSpec := by
  obtain ⟨Kc, hCd⟩ := hCd
  obtain ⟨Kr, hRw⟩ := hRw
  refine ⟨Kr+Kc+200, ?_⟩
  intro lim P b hInst dep d W F tab act dst scr useAct comp S Aflag j a μ r hDep hSpace hWord
    hdW ha hDst hTab hAct hScr hTabH hTabL hUse hNoUse hMat hMatL
  have hb : P[b+2]? = some (lpScoreBody b) := by rw [locPassLib_at hInst 2 (by norm_num)]; rfl
  have hCandP : P[b+8]? = some lpCandBody := by rw [locPassLib_at hInst 8 (by norm_num)]; rfl
  have hFill : P[b+12]? = some fillBody := by rw [locPassLib_at hInst 12 (by norm_num)]; rfl
  set n := lpLimbs d W with hn
  set S' := locPassSubsets S comp with hS'
  set T := lpTarget d W F S comp Aflag with hTdef
  set Q := (W+1)^2*(n+1) with hQ
  have hjW := j.isLt
  have hLen : lpScratchLen d W = 4*n+2*d+d*d := rfl
  have hdn : d ≤ n := by
    rw [hn]; unfold lpLimbs
    rcases Nat.eq_zero_or_pos d with h | h
    · omega
    · have : d ≤ d*W := Nat.le_mul_of_pos_right _ (by omega)
      omega
  have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr (by rw [hQ]; positivity)
  have hnQ : n+1 ≤ Q := Nat.le_mul_of_pos_left _ (by positivity)
  have hdQ : (d+1)^2 ≤ Q := by
    calc (d+1)^2 ≤ (W+1)^2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ Q := Nat.le_mul_of_pos_right _ (by omega)
  have hFQ : F ≤ F*Q := Nat.le_mul_of_pos_right _ hQ1
  have hKt : (Kr+Kc+200)*((F+1)*Q) = F*(Kr*Q)+Kr*Q+Kc*(F*Q)+Kc*Q+200*(F*Q)+200*Q := by ring
  have hKcQ : Kc*(d+1)^2 ≤ Kc*Q := Nat.mul_le_mul_left _ hdQ
  have hKcFQ : 0 ≤ Kc*(F*Q) := Nat.zero_le _
  have hLoopT : F*(1+(Kr*Q+40)+7)+1+5 = F*(Kr*Q)+48*F+6 := by ring
  -- word facts
  have hX1 : 1 ≤ (W+1)^3*(F+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hpW : 2^d ≤ 2^(W+1)*((W+1)^3*(F+1)) :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hpWz : ((2^d : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hpW) hWord
  have hFw : (F : ℤ)+1 ≤ lim.word := by
    have : F+1 ≤ 2^(W+1)*((W+1)^3*(F+1)) := by
      have : F+1 ≤ (W+1)^3*(F+1) := Nat.le_mul_of_pos_left _ (by positivity)
      exact this.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have : (((F+1 : ℕ)) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast this) hWord
    push_cast at this; exact this
  have hOne : 1 ≤ lim.word := by omega
  set V := scr+n with hV
  set acc := scr+n+d with hacc
  refine IMeets.of_body hb ?_
  unfold lpScoreBody
  refine IEnds.callToThen ((hCd lim P b hInst (dep+1) d a V μ r hSpace hpWz ha (by omega)).mono
      (T' := Kc*Q) hKcQ (fun _ _ _ h => h))
    (by lq_side [hV]) (lp_reads_regs _ rfl) (by omega) (by simp [Expr.cost]; omega) ?_
  rintro ret1 μ1 r1 ⟨hC1, hS1, hr1, hV1⟩
  refine IEnds.callToThen (fill_imeets (d := dep+1) (dst := acc) (n := n) (x := 0) (r := r1) hFill
      hSpace (by omega))
    (by lq_side [hacc, hV]) (lp_reads_regs _ rfl) (by omega) (by simp [Expr.cost, fillTime]; omega) ?_
  rintro ret2 μ2 r2 ⟨hz2, hS2, hr2, hA2⟩
  refine IEnds.setToThen 0 (by lq_side []) (reads_reg rfl) (by simp [Expr.cost, fillTime]; omega) ?_
  set f := lpScoreF d W F S' Aflag T j a with hf
  have hrow (k : ℕ) (hk : k < F) : f k = if Aflag ⟨k, hk⟩ then lpRowTerm d W F S' T j a ⟨k, hk⟩ else 0 := by
    rw [hf]; unfold lpScoreF; rw [dif_pos hk]
  refine IEnds.seq (F*(1+(Kr*Q+40)+7)+1+5) (Q₁ := fun σ r' => ∃ l μ', σ = ⟨frame l, μ'⟩ ∧
      lpSInv d W F tab act dst scr j.val n a useAct comp μ r f F l μ' r')
    (IEnds.forFrame (lpSInv d W F tab act dst scr j.val n a useAct comp μ r f) F (Kr*Q+40)
      ?_ ?_ (fun l μ r h => ⟨l, μ, rfl, h⟩) ?_ (by omega) (by simp [Expr.cost])) ?_
    (by simp [Expr.cost, fillTime]; omega)
  · refine ⟨by lq_side [], by lq_side [], by lq_side [], by lq_side [], by lq_side [], by lq_side [],
      by lq_side [], by lq_side [], by lq_side [], by lq_side [], by lq_side [],
      ⟨0, 0, by lq_side [], le_rfl, ⟨by positivity, fun t ht => ?_⟩, by simp⟩, ?_, ?_, hr1.trans hr2,
      fun z hz hl => hr2 (hV1 z hz hl), hA2⟩
    · show μ2 (acc+t) = _
      rw [hz2 t ht]; simp
    · exact lpCand_congr hC1 fun t ht => by
        rw [hS2 _ (by unfold Outside; omega)]
    · intro x hx
      rw [hS2 x (by unfold Outside; omega), hS1 x (by unfold Outside; omega)]
  · rintro k l μk rk hk h14 ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, ⟨hh, z, g13, ghk, gz, gsum⟩,
      gC, gout, gr, gV, gA⟩
    set i : Fin F := ⟨k, hk⟩ with hi
    have hfl : (if Aflag i then (1 : ℤ) else 0) = if Aflag i then 1 else 0 := rfl
    have hkF : k < F := hk
    refine IEnds.setToThen 1 (by lq_side []) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
    refine IEnds.seq 10 (Q₁ := fun σ r' => σ = ⟨frame (setLocal (setLocal l 15 1) 15
        (if Aflag i then 1 else 0)), μk⟩ ∧ rk = r') ?_ ?_ (by simp [Expr.cost] <;> omega)
    · refine IEnds.ite (by lq_side [g5]) (condReads_reg rfl rfl).2 (fun hc => ?_) (fun hc => ?_)
        (by simp [Cond.cost, Expr.cost])
      · have hu : useAct = true := by
          have : frame (setLocal l 15 1) 5 = useAct.toNat := by lq_side [g5]
          simp only [Cond.Holds, Expr.val, this] at hc
          cases useAct <;> simp at hc ⊢
        obtain ⟨hU1, hU2⟩ := hUse hu
        refine IEnds.setTo (if Aflag i then 1 else 0)
          (lp_load_gives (addr := act+k) (by lq_side [g4, h14]) (by omega)
            (by show μk _ = _; rw [gout _ (by omega)]; exact hU1 i))
          (lp_load_reads (addr := act+k) (reads_reg rfl) (by lq_side [g4, h14])
            (gr (by have := hU2 k (by omega) (by exact_mod_cast hk); push_cast; exact this)))
          (by simp [Expr.cost]) ⟨rfl, rfl⟩
      · have hu : useAct = false := by
          have : frame (setLocal l 15 1) 5 = useAct.toNat := by lq_side [g5]
          simp only [Cond.Holds, Expr.val, this] at hc
          cases useAct <;> simp at hc ⊢
        refine IEnds.skip ⟨?_, rfl⟩
        rw [hNoUse hu i]
        simp only [if_true, ← update_frame_setLocal, Function.update_idem, Function.update_eq_self]
    rintro σ r' ⟨rfl, rfl⟩
    have hfs : f k = if Aflag i then lpRowTerm d W F S' T j a i else 0 := hrow k hk
    have hsum : ∑ k' ∈ Finset.range (k+1), f k' = (∑ k' ∈ Finset.range k, f k') + f k :=
      Finset.sum_range_succ _ _
    refine IEnds.ite (by lq_side []) (condReads_reg rfl rfl).2 (fun hc => ?_) (fun hc => ?_)
      (by simp [Cond.cost, Expr.cost] <;> omega)
    · have hA : Aflag i = true := (lp_cond_reg (x := 15) (f := Aflag i) (by
        simp only [frame, List.getD_eq_getElem?_getD]; simp [frame_setLocal_get])).mp hc
      have hRm := hRw lim P b hInst (dep+1) d W F tab dst scr comp S j a z Aflag i μk rk
        (by omega) hSpace hWord hdW ha hDst (by omega) hScr
        (lpTab_congr hTabH fun x hx => gout x (by omega)) (fun t h1 h2 => gr (hTabL t h1 h2))
        (lpMat_congr hMat fun x hx => gout x (by omega)) (fun t ht q hq => gr (hMatL t ht q hq))
        gC gV gz gA
      refine IEnds.callToThen (hRm.mono (T' := Kr*Q) le_rfl (fun _ _ _ h => h)) (by lq_side [g0, g1, g3, g6, g7, g8, g9, g10, h14, hi, hn])
        (lp_reads_regs _ rfl) (by omega) (by simp [Expr.cost] <;> omega) ?_
      rintro ret μ' r' ⟨c, z', hret, hc1, hz', hval, hout', hr'⟩
      refine IEnds.setTo ((hh+c : ℕ) : ℤ) (by lq_side [g13, hret]) (reads_reg rfl)
        (by simp [Expr.cost] <;> omega) ⟨_, μ', rfl, by lq_side [h14], ?_⟩
      refine ⟨by lq_side [g0], by lq_side [g1], by lq_side [g2], by lq_side [g3], by lq_side [g4],
        by lq_side [g5], by lq_side [g6], by lq_side [g7], by lq_side [g8], by lq_side [g9],
        by lq_side [g10], ⟨hh+c, z', by lq_side [], by omega, hz', ?_⟩, ?_, ?_, gr.trans hr',
        fun t h1 h2 => hr' (gV t h1 h2), fun t h1 h2 => hr' (gA t h1 h2)⟩
      · rw [hsum, hfs, if_pos hA, ← gsum]
        have : (hh+c)*2^n+z' = hh*2^n+(z'+2^n*c) := by ring
        rw [this, hval]; ring
      · exact lpCand_congr gC fun t ht => hout' _ (by omega)
      · intro x hx
        rw [hout' x (by have := hLen; omega), gout x hx]
    · have hA : Aflag i = false := by
        have := (lp_cond_reg (x := 15) (f := Aflag i) (μ := μk) (by
          simp only [frame, List.getD_eq_getElem?_getD]; simp [frame_setLocal_get])).not.mp hc
        simpa using this
      refine IEnds.skip ⟨_, μk, rfl, by lq_side [h14], ?_⟩
      refine ⟨by lq_side [g0], by lq_side [g1], by lq_side [g2], by lq_side [g3], by lq_side [g4],
        by lq_side [g5], by lq_side [g6], by lq_side [g7], by lq_side [g8], by lq_side [g9],
        by lq_side [g10], ⟨hh, z, by lq_side [g13], by omega, gz, ?_⟩, gC, gout, gr, gV, gA⟩
      rw [hsum, hfs, if_neg (by simp [hA]), ← gsum]; ring
  · rintro k l μk rk hk ⟨g0, g1, g2, -⟩
    exact ⟨by lq_side [g2], by simp only [Expr.val]; exact g2, reads_reg rfl⟩
  · rintro σ r' ⟨l, μ', rfl, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, ⟨hh, z, g13, ghk, gz, gsum⟩,
      gC, gout, gr, gV, gA⟩
    refine IEnds.set (by lq_side [g13]) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
    refine ⟨hh, z, by simp only [Expr.val, Function.update_self]; exact g13, gz, ?_, ?_, gr, ?_⟩
    · rw [gsum, lpScoreF_sum]
    · intro x hx; exact gout x (by have := hLen; omega)
    · intro t h0 ht
      by_cases hd : t < d
      · exact gV t h0 hd
      · have := gA (t-d) (by omega) (by push_cast at ht ⊢; omega)
        push_cast at this ⊢; convert this using 1; ring

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierP_Cover_LocPass_Round` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `round` of the locator pass: first maximizer over all candidates, then write column `j`
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate

/-- Two-part numbers compare lexicographically. -/
theorem lpTake_iff (bh bz hi z n : ℕ) (hbz : bz < 2^n) (hz : z < 2^n) :
    (bh < hi ∨ (hi = bh ∧ bz < z)) ↔ bh*2^n+bz < hi*2^n+z := by
  constructor
  · rintro (h | ⟨rfl, h⟩)
    · have : (bh+1)*2^n ≤ hi*2^n := Nat.mul_le_mul_right _ h
      rw [Nat.add_mul, one_mul] at this; omega
    · omega
  · intro h
    rcases Nat.lt_trichotomy bh hi with h1 | rfl | h1
    · left; exact h1
    · right; exact ⟨rfl, by omega⟩
    · have : (hi+1)*2^n ≤ bh*2^n := Nat.mul_le_mul_right _ h1
      rw [Nat.add_mul, one_mul] at this; omega

/-- A store loop `for t < d: mem[A+t*s+c] := mem[src t]` over register `ix`. -/
theorem lpColLoopG {lim : Limits} {P : Program} {dp : ℕ} {lb : List ℤ} {μb : ℕ → ℤ}
    {r0 : Set ℤ} {ae se : Expr} {T : ℕ}
    (ix d A s c : ℕ) (src : ℕ → ℕ) (w : ℕ → ℤ)
    (hd : frame lb 0 = d) (hix : ix ≠ 0) (hdw : (d : ℤ) ≤ lim.word) (hc : c < s)
    (hspace : A+d*s ≤ lim.space)
    (hae : ∀ l μ (t : ℕ), t < d → frame l ix = t → (∀ x, x ≠ ix → frame l x = frame lb x) →
      ae.Gives lim ⟨frame l, μ⟩ (A+t*s+c) ∧ ∀ r, OracleNativeExpressionReads ⟨frame l, μ⟩ r ae)
    (hse : ∀ l μ (t : ℕ), t < d → frame l ix = t → (∀ x, x ≠ ix → frame l x = frame lb x) →
      se.Gives lim ⟨frame l, μ⟩ (src t) ∧ ∀ r, OracleNativeExpressionReads ⟨frame l, μ⟩ r se)
    (hsrc : ∀ t < d, src t < A ∨ A+d*s ≤ src t) (hsrcS : ∀ t < d, src t < lim.space)
    (hw : ∀ t < d, μb (src t) = w t) (hlive : ∀ t < d, ((src t : ℕ) : ℤ) ∈ r0)
    (hcost : ae.cost+(M se).cost+1 ≤ 20)
    (hT : d*(1+20+7)+1+5 ≤ T) :
    IEnds lim P dp (Stmt.for ix (v 0) (.store ae (M se))) ⟨frame lb, μb⟩ r0 T fun σ r' =>
      ∃ l μ', σ = ⟨frame l, μ'⟩ ∧ (∀ x, x ≠ ix → frame l x = frame lb x) ∧
        (∀ t < d, μ' (A+t*s+c) = w t) ∧ (∀ z, (∀ t < d, z ≠ A+t*s+c) → μ' z = μb z) ∧
        r0 ⊆ r' ∧ (∀ t < d, ((A+t*s+c : ℕ) : ℤ) ∈ r') := by
  have hcell : ∀ t < d, A+t*s+c < A+d*s := fun t ht => by
    have := Nat.mul_le_mul_right s (show t+1 ≤ d from ht)
    rw [Nat.add_mul, one_mul] at this; omega
  have hinj : ∀ t t', t*s+c = t'*s+c → t = t' := fun t t' h => by
    have : t*s = t'*s := by omega
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · omega
    · exact Nat.eq_of_mul_eq_mul_right h0 this
  refine IEnds.forFrame (fun u l μ r => (∀ x, x ≠ ix → frame l x = frame lb x) ∧
      (∀ t < u, μ (A+t*s+c) = w t) ∧ (∀ z, (∀ t < u, z ≠ A+t*s+c) → μ z = μb z) ∧ r0 ⊆ r ∧
      (∀ t < u, ((A+t*s+c : ℕ) : ℤ) ∈ r))
    d 20 ⟨fun x hx => by rw [← update_frame_setLocal, Function.update_of_ne hx],
      fun t ht => by omega, fun z _ => rfl, le_rfl, fun t ht => by omega⟩ ?_ ?_ ?_ hdw
      (by simp [Expr.cost]; omega)
  · rintro t l μ r ht hl ⟨gl, gw, gz, gr, gli⟩
    obtain ⟨ha1, ha2⟩ := hae l μ t ht hl gl
    obtain ⟨hs1, hs2⟩ := hse l μ t ht hl gl
    have hsv : μ (src t) = w t := by
      rw [gz _ fun t' ht' => ?_, hw t ht]
      have := hcell t' (by omega)
      rcases hsrc t ht with h1 | h1 <;> omega
    refine IEnds.storeTo (A+t*s+c) (w t) ⟨ha1, lp_load_gives hs1 (hsrcS t ht) hsv,
      by have := hcell t ht; omega⟩ (ha2 r) (lp_load_reads (hs2 r) hs1.2 (gr (hlive t ht)))
      hcost ⟨l, _, rfl, hl, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [← update_frame_setLocal, Function.update_apply, if_neg hx]
      exact gl x hx
    · intro t' ht'
      by_cases he : t' = t
      · subst he; simp
      · rw [Function.update_of_ne]
        · exact gw t' (by omega)
        · intro hh
          exact he (hinj t' t (by omega))
    · intro z hz
      rw [Function.update_of_ne (hz t (by omega))]
      exact gz z fun t' ht' => hz t' (by omega)
    · exact gr.trans (Set.subset_insert _ _)
    · intro t' ht'
      by_cases he : t' = t
      · subst he; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (gli t' (by omega))
  · rintro l μ r ⟨gl, gw, gz, gr, gli⟩
    exact ⟨l, μ, rfl, gl, gw, gz, gr, gli⟩
  · rintro u l μ r hu ⟨gl, -⟩
    refine ⟨trivial, ?_, trivial⟩
    simp only [Expr.val]
    rw [gl 0 (Ne.symm hix), hd]

/-- The argmax loop invariant. -/
def lpRInv (d W F tab act dst scr j n : ℕ) (useAct comp : Bool) (μ : ℕ → ℤ) (r : Set ℤ)
    (sc : ℕ → ℕ) (k : ℕ) (l : List ℤ) (μk : ℕ → ℤ) (rk : Set ℤ) : Prop :=
  frame l 0 = d ∧ frame l 1 = W ∧ frame l 2 = F ∧ frame l 3 = tab ∧ frame l 4 = act ∧
    frame l 5 = useAct.toNat ∧ frame l 6 = comp.toNat ∧ frame l 7 = dst ∧ frame l 8 = scr ∧
    frame l 9 = j ∧ frame l 10 = n ∧ frame l 11 = ((2^d : ℕ) : ℤ) ∧
    (∃ bh ba bz : ℕ, frame l 12 = bh ∧ frame l 13 = ba ∧ ba ≤ k ∧
      (0 < k → ba < k ∧ BnHolds μk scr n bz ∧ bh*2^n+bz = sc ba ∧
        ∀ i < k, sc i ≤ sc ba ∧ (sc i = sc ba → ba ≤ i))) ∧
    (∀ x, (x < scr ∨ scr+4*n+2*d+d*d ≤ x) → μk x = μ x) ∧ r ⊆ rk

theorem lpRInv_setLocal {d W F tab act dst scr j n : ℕ} {useAct comp : Bool} {μ : ℕ → ℤ}
    {r : Set ℤ} {sc : ℕ → ℕ} {k : ℕ} {l : List ℤ} {μk : ℕ → ℤ} {rk : Set ℤ} {x : ℕ} (z : ℤ)
    (h : lpRInv d W F tab act dst scr j n useAct comp μ r sc k l μk rk) (hx : 13 < x) :
    lpRInv d W F tab act dst scr j n useAct comp μ r sc k (setLocal l x z) μk rk := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, ⟨bh, ba, bz, g12, g13, rest1⟩, rest⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨bh, ba, bz, ?_, ?_, rest1⟩, rest⟩ <;>
    rw [← update_frame_setLocal, Function.update_of_ne (by omega)] <;> assumption

set_option maxHeartbeats 1600000 in
theorem lpRound_spec_of (hCd : LpCandSpec) (hSc : LpScoreSpec) : LpRoundSpec := by
  obtain ⟨Kc, hCd⟩ := hCd
  obtain ⟨Ks, hSc⟩ := hSc
  refine ⟨Ks+Kc+1000, ?_⟩
  intro lim P b hInst dep d W F tab act dst scr useAct comp S Aflag j μ r hDep hSpace hWord
    hdW hDst hTab hAct hScr hTabH hTabL hUse hNoUse hMat hMatL hBest
  have hb : P[b+1]? = some (lpRoundBody b) := by rw [locPassLib_at hInst 1 (by norm_num)]; rfl
  have hCandP : P[b+8]? = some lpCandBody := by rw [locPassLib_at hInst 8 (by norm_num)]; rfl
  have hCmpP : P[b+11]? = some selectorLocatorScoreCompareBody := by
    rw [locPassLib_at hInst 11 (by norm_num)]; rfl
  have hCopy : P[b+13]? = some copyBody := by rw [locPassLib_at hInst 13 (by norm_num)]; rfl
  set n := lpLimbs d W with hn
  set S' := locPassSubsets S comp with hS'
  set T := lpTarget d W F S comp Aflag with hTdef
  set Q := (W+1)^2*(n+1) with hQ
  set SQ := (F+1)*Q with hSQ
  set sc : ℕ → ℕ := fun i => locRoundScore d W F S' Aflag T j (locCandidate d i) with hsc
  have hjW := j.isLt
  have hLen : lpScratchLen d W = 4*n+2*d+d*d := rfl
  have hdn : d ≤ n := by
    rw [hn]; unfold lpLimbs
    rcases Nat.eq_zero_or_pos d with h | h
    · omega
    · have : d ≤ d*W := Nat.le_mul_of_pos_right _ (by omega)
      omega
  have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr (by rw [hQ]; positivity)
  have hnQ : n+1 ≤ Q := Nat.le_mul_of_pos_left _ (by positivity)
  have hdQ : (d+1)^2 ≤ Q := by
    calc (d+1)^2 ≤ (W+1)^2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ Q := Nat.le_mul_of_pos_right _ (by omega)
  have hQSQ : Q ≤ SQ := Nat.le_mul_of_pos_left _ (by omega)
  have hP1 : 1 ≤ 2^d := Nat.one_le_two_pow
  have hPSQ : 2^d*Q ≤ 2^d*SQ := Nat.mul_le_mul_left _ hQSQ
  have hPn : 2^d*n ≤ 2^d*Q := Nat.mul_le_mul_left _ (by omega)
  have hPP : 2^d ≤ 2^d*SQ := Nat.le_mul_of_pos_right _ (by omega)
  have hKcQ : Kc*(d+1)^2 ≤ Kc*(2^d*SQ) :=
    Nat.mul_le_mul_left _ (hdQ.trans (hQSQ.trans (Nat.le_mul_of_pos_left _ (by omega))))
  have hdd : d ≤ 2^d*SQ := by
    have : d+1 ≤ (d+1)^2 := by nlinarith
    have := hQSQ.trans (Nat.le_mul_of_pos_left SQ (show 0 < 2^d by omega))
    omega
  have hKt : (Ks+Kc+1000)*(2^d*SQ) = 2^d*(Ks*SQ)+Kc*(2^d*SQ)+1000*(2^d*SQ) := by ring
  have hLoopT : 2^d*(1+(Ks*SQ+200*n+400)+7)+1+5 = 2^d*(Ks*SQ)+200*(2^d*n)+408*2^d+6 := by ring
  -- word facts
  have hX1 : 1 ≤ (W+1)^3*(F+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hpW : 2^d ≤ 2^(W+1)*((W+1)^3*(F+1)) :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hpWz : ((2^d : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hpW) hWord
  have hFour : 4 ≤ lim.word := by
    have hW1 : 1 ≤ W := by omega
    have h4 : 2^2 ≤ 2^(W+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2^2 ≤ 2^(W+1)*((W+1)^3*(F+1)) := h4.trans (Nat.le_mul_of_pos_right _ (by omega))
    have : ((2^2 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast this) hWord
    norm_num at this; omega
  set V := scr+n with hV
  set acc := scr+n+d with hacc
  refine IMeets.of_body hb ?_
  unfold lpRoundBody
  refine IEnds.setToThen 0 (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen 0 (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.seq (2^d*(1+(Ks*SQ+200*n+400)+7)+1+5) (Q₁ := fun σ r' => ∃ l μ', σ = ⟨frame l, μ'⟩ ∧
      lpRInv d W F tab act dst scr j.val n useAct comp μ r sc (2^d) l μ' r')
    (IEnds.forFrame (lpRInv d W F tab act dst scr j.val n useAct comp μ r sc) (2^d)
      (Ks*SQ+200*n+400) ?_ ?_ (fun l μ r h => ⟨l, μ, rfl, h⟩) ?_ hpWz (by simp [Expr.cost])) ?_
    (by simp [Expr.cost]; omega)
  · refine ⟨by lq_side [], by lq_side [], by lq_side [], by lq_side [], by lq_side [], by lq_side [],
      by lq_side [], by lq_side [], by lq_side [], by lq_side [], by lq_side [], by lq_side [],
      ⟨0, 0, 0, by lq_side [], by lq_side [], le_rfl, fun h => by omega⟩, fun x _ => rfl, le_rfl⟩
  · rintro k l μk rk hk h14 ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11,
      ⟨bh, ba, bz, g12, g13, gba, gmax⟩, gout, gr⟩
    have hS := (hSc lim P b hInst (dep+1) d W F tab act dst scr useAct comp S Aflag j k μk rk
      (by omega) hSpace hWord hdW hk hDst hTab hAct hScr
      (lpTab_congr hTabH fun x hx => gout x (by omega)) (fun t h1 h2 => gr (hTabL t h1 h2))
      (fun hu => ⟨fun i => by rw [gout _ (by omega)]; exact (hUse hu).1 i,
        fun t h1 h2 => gr ((hUse hu).2 t h1 h2)⟩) hNoUse
      (lpMat_congr hMat fun x hx => gout x (by omega))
      (fun t ht q hq => gr (hMatL t ht q hq))).mono (T' := Ks*SQ) le_rfl (fun _ _ _ h => h)
    refine IEnds.callToThen hS (by lq_side [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, h14, hn])
      (lp_reads_regs _ rfl) (by omega) (by simp [Expr.cost]; omega) ?_
    rintro ret μ1 r1 ⟨hi, z, hret, hz, hval, hout1, hr1, hd1⟩
    subst hret
    have hval' : hi*2^n+z = sc k := hval
    have hbest1 : 0 < k → BnHolds μ1 scr n bz := fun hk0 =>
      lpBn_congr (gmax hk0).2.1 fun t ht => hout1 _ (by omega)
    refine IEnds.setToThen 0 (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
    set tk : Prop := k = 0 ∨ sc ba < sc k with htk
    refine IEnds.seq (60+(52*n+20)) (Q₁ := fun σ r' => ∃ l', σ = ⟨frame l', μ1⟩ ∧
        (∀ x, x ≠ 16 → x ≠ 17 → frame l' x = frame (setLocal l 15 hi) x) ∧
        frame l' 16 = (if tk then 1 else 0) ∧ r1 ⊆ r') ?_ ?_ (by simp [Expr.cost]; omega)
    · refine IEnds.ite (by lq_side []) (condReads_reg rfl rfl).2 (fun hc => ?_) (fun hc => ?_)
        (by simp [Cond.cost, Expr.cost] <;> omega)
      · have hk0 : k = 0 := by
          have : frame (setLocal (setLocal l 15 hi) 16 0) 14 = k := by lq_side [h14]
          simp only [Cond.Holds, Expr.val, this] at hc; exact_mod_cast hc
        refine IEnds.setTo 1 (by lq_side []) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ⟨_, rfl,
          fun x h1 h2 => by lq_side [h1], by rw [if_pos (Or.inl hk0)]; lq_side [], le_rfl⟩
      · have hk0 : k ≠ 0 := by
          have : frame (setLocal (setLocal l 15 hi) 16 0) 14 = k := by lq_side [h14]
          simp only [Cond.Holds, Expr.val, this] at hc; exact_mod_cast hc
        obtain ⟨hbak, hbz, hbsc, hall⟩ := gmax (by omega)
        have hlt := lpTake_iff bh bz hi z n hbz.1 hz.1
        rw [hbsc, hval'] at hlt
        refine IEnds.ite (by lq_side []) (condReads_reg rfl rfl).1 (fun hc2 => ?_) (fun hc2 => ?_)
          (by simp [Cond.cost, Expr.cost]; omega)
        · have hbh : bh < hi := by
            have e12 : frame (setLocal (setLocal l 15 hi) 16 0) 12 = bh := by lq_side [g12]
            have e15 : frame (setLocal (setLocal l 15 hi) 16 0) 15 = hi := by lq_side []
            simp only [Cond.Holds, Expr.val, e12, e15] at hc2; exact_mod_cast hc2
          refine IEnds.setTo 1 (by lq_side []) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ⟨_, rfl,
            fun x h1 h2 => by lq_side [h1], ?_, le_rfl⟩
          rw [if_pos (Or.inr (hlt.mp (Or.inl hbh)))]; lq_side []
        · have hbh : ¬ bh < hi := by
            have e12 : frame (setLocal (setLocal l 15 hi) 16 0) 12 = bh := by lq_side [g12]
            have e15 : frame (setLocal (setLocal l 15 hi) 16 0) 15 = hi := by lq_side []
            simp only [Cond.Holds, Expr.val, e12, e15] at hc2; exact_mod_cast hc2
          refine IEnds.ite (by lq_side []) (condReads_reg rfl rfl).2 (fun hc3 => ?_) (fun hc3 => ?_)
            (by simp [Cond.cost, Expr.cost]; omega)
          · have hbh' : hi = bh := by
              have e12 : frame (setLocal (setLocal l 15 hi) 16 0) 12 = bh := by lq_side [g12]
              have e15 : frame (setLocal (setLocal l 15 hi) 16 0) 15 = hi := by lq_side []
              simp only [Cond.Holds, Expr.val, e12, e15] at hc3; exact_mod_cast hc3
            have hL1 : ∀ t < n, ((scr+t : ℕ) : ℤ) ∈ r1 := fun t ht => by
              have := hBest t (by omega) (by exact_mod_cast ht)
              push_cast; exact hr1 (gr this)
            have hR1 : ∀ t < n, ((acc+t : ℕ) : ℤ) ∈ r1 := fun t ht => by
              have := hd1 (d+t) (by omega) (by push_cast; omega)
              push_cast at this; convert this using 1; push_cast [hacc, hV]; ring
            have hCm := lpCompare_imeets (d := dep+1) (left := scr) (right := acc) (len := n)
              (r := r1) hCmpP (by omega) (by omega) hSpace (by omega) (hbest1 (by omega)) hz
              hL1 hR1
            refine IEnds.callToThen hCm (by lq_side [g8, g10]) (lp_reads_regs _ rfl) (by omega)
              (by simp [Expr.cost, selectorLocatorScoreCompareTime]; omega) ?_
            rintro c μ2 r2 ⟨hcmp, hμ2, hr2⟩
            subst hμ2
            refine IEnds.ite (by lq_side []) (condReads_reg rfl rfl).1 (fun hc4 => ?_)
              (fun hc4 => ?_) (by simp [Cond.cost, Expr.cost, selectorLocatorScoreCompareTime]; omega)
            · have hlt' : bz < z := by
                have e17 : frame (setLocal (setLocal (setLocal l 15 hi) 16 0) 17 c) 17 = c := by
                  simp only [frame, List.getD_eq_getElem?_getD]; simp [frame_setLocal_get]
                simp only [Cond.Holds, Expr.val, e17] at hc4
                rw [hcmp] at hc4
                unfold selectorLocatorScoreComparison at hc4
                split_ifs at hc4 with h1 h2 <;> first | exact h1 | norm_num at hc4
              refine IEnds.setTo 1 (by lq_side []) (reads_reg rfl) (by simp [Expr.cost, selectorLocatorScoreCompareTime] <;> omega) ⟨_, rfl,
                fun x h1 h2 => by lq_side [h1, h2], ?_, hr2⟩
              rw [if_pos (Or.inr (hlt.mp (Or.inr ⟨hbh', hlt'⟩)))]; lq_side []
            · have hlt' : ¬ bz < z := by
                have e17 : frame (setLocal (setLocal (setLocal l 15 hi) 16 0) 17 c) 17 = c := by
                  simp only [frame, List.getD_eq_getElem?_getD]; simp [frame_setLocal_get]
                simp only [Cond.Holds, Expr.val, e17] at hc4
                rw [hcmp] at hc4
                unfold selectorLocatorScoreComparison at hc4
                intro h; apply hc4; simp [h]
              refine IEnds.skip ⟨_, rfl, fun x h1 h2 => by lq_side [h1, h2], ?_, hr2⟩
              rw [if_neg (by
                intro h; rcases h with h | h
                · exact hk0 h
                · rcases hlt.mpr h with h' | h'
                  · exact hbh h'
                  · exact hlt' h'.2)]
              lq_side []
          · have hbh' : hi ≠ bh := by
              have e12 : frame (setLocal (setLocal l 15 hi) 16 0) 12 = bh := by lq_side [g12]
              have e15 : frame (setLocal (setLocal l 15 hi) 16 0) 15 = hi := by lq_side []
              simp only [Cond.Holds, Expr.val, e12, e15] at hc3; exact_mod_cast hc3
            refine IEnds.skip ⟨_, rfl, fun x h1 h2 => by lq_side [h1], ?_, le_rfl⟩
            rw [if_neg (by
              intro h; rcases h with h | h
              · exact hk0 h
              · rcases hlt.mpr h with h' | h'
                · exact hbh h'
                · exact hbh' h'.1)]
            lq_side []
    · rintro σ r2 ⟨l', rfl, gl', g16, hr2⟩
      have e : ∀ x, x < 16 → frame l' x = frame (setLocal l 15 hi) x :=
        fun x hx => gl' x (by omega) (by omega)
      have e0 := e 0 (by omega); have e1 := e 1 (by omega); have e2 := e 2 (by omega)
      have e3 := e 3 (by omega); have e4 := e 4 (by omega); have e5 := e 5 (by omega)
      have e6 := e 6 (by omega); have e7 := e 7 (by omega); have e8 := e 8 (by omega)
      have e9 := e 9 (by omega); have e10 := e 10 (by omega); have e11 := e 11 (by omega)
      have e12 := e 12 (by omega); have e13 := e 13 (by omega); have e14 := e 14 (by omega)
      have e15 := e 15 (by omega)
      have hframe1 : ∀ x, (x < scr ∨ scr+4*n+2*d+d*d ≤ x) → μ1 x = μ x := fun x hx => by
        rw [hout1 x (by have := hLen; omega), gout x hx]
      refine IEnds.ite (by lq_side []) (condReads_reg rfl rfl).2 (fun hc => ?_) (fun hc => ?_)
        (by simp [Cond.cost, Expr.cost] <;> omega)
      · have htk : tk := by
          simp only [Cond.Holds, Expr.val] at hc
          rw [g16] at hc
          by_contra h; rw [if_neg h] at hc; norm_num at hc
        have hCp := copy_imeets (d := dep+1) (src := acc) (dst := scr) (n := n) (r := r2) (μ := μ1) hCopy
          hSpace (by omega) (by omega) (by unfold Apart; omega) (fun t h1 h2 => hr2 (by
            have := hd1 (d+t) (by omega) (by push_cast; omega)
            push_cast at this ⊢; convert this using 1; push_cast [hacc, hV]; ring))
        refine IEnds.callToThen hCp (by lq_side [e0, e8, e10, g0, g8, g10]) (lp_reads_regs _ rfl)
          (by omega) (by simp [Expr.cost, copyTime] <;> omega) ?_
        rintro _ μ3 r3 ⟨hcp, hS3, hr3, hd3⟩
        refine IEnds.setToThen (hi : ℤ) (by lq_side [e15]) (reads_reg rfl)
          (by simp [Expr.cost, copyTime] <;> omega) ?_
        refine IEnds.setTo (k : ℤ) (by lq_side [e14, h14]) (reads_reg rfl)
          (by simp [Expr.cost, copyTime] <;> omega) ⟨_, μ3, rfl, by lq_side [e14, h14], ?_⟩
        refine ⟨by lq_side [e0, g0], by lq_side [e1, g1], by lq_side [e2, g2], by lq_side [e3, g3],
          by lq_side [e4, g4], by lq_side [e5, g5], by lq_side [e6, g6], by lq_side [e7, g7],
          by lq_side [e8, g8], by lq_side [e9, g9], by lq_side [e10, g10], by lq_side [e11, g11],
          ⟨hi, k, z, by lq_side [], by lq_side [], by omega, fun _ => ⟨by omega,
            ⟨hz.1, fun t ht => by rw [hcp t ht, hz.2 t ht]⟩, hval', fun i hi' => ?_⟩⟩,
          fun x hx => ?_, gr.trans (hr1.trans (hr2.trans hr3))⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hi' | rfl
          · have hk0 : 0 < k := by omega
            have h1 := ((gmax hk0).2.2.2 i hi').1
            have h2 : sc ba < sc k := htk.resolve_left (by omega)
            exact ⟨by omega, fun h => by omega⟩
          · exact ⟨le_rfl, fun _ => le_rfl⟩
        · rw [hS3 x (by unfold Outside; omega), hframe1 x hx]
      · have htk : ¬ tk := by
          simp only [Cond.Holds, Expr.val] at hc
          rw [g16] at hc
          intro h; rw [if_pos h] at hc; exact hc rfl
        have hk0 : 0 < k := by
          rcases Nat.eq_zero_or_pos k with h | h
          · exact absurd (Or.inl h) htk
          · exact h
        obtain ⟨hbak, -, hbsc, hall⟩ := gmax hk0
        have hle : sc k ≤ sc ba := by
          by_contra h; exact htk (Or.inr (by omega))
        refine IEnds.skip ⟨_, μ1, rfl, by lq_side [e14, h14], ?_⟩
        refine ⟨by lq_side [e0, g0], by lq_side [e1, g1], by lq_side [e2, g2], by lq_side [e3, g3],
          by lq_side [e4, g4], by lq_side [e5, g5], by lq_side [e6, g6], by lq_side [e7, g7],
          by lq_side [e8, g8], by lq_side [e9, g9], by lq_side [e10, g10], by lq_side [e11, g11],
          ⟨bh, ba, bz, by lq_side [e12, g12], by lq_side [e13, g13], by omega,
            fun _ => ⟨by omega, hbest1 hk0, hbsc, fun i hi' => ?_⟩⟩,
          hframe1, gr.trans (hr1.trans hr2)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hi' | rfl
        · exact hall i hi'
        · exact ⟨hle, fun _ => by omega⟩
  · rintro k l μk rk hk ⟨-, -, -, -, -, -, -, -, -, -, -, g11, -⟩
    exact ⟨trivial, by simp only [Expr.val]; exact g11, reads_reg rfl⟩
  · rintro σ r' ⟨l, μ', rfl, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11,
      ⟨bh, ba, bz, g12, g13, gba, gmax⟩, gout, gr⟩
    obtain ⟨hba, -, -, hall⟩ := gmax (by omega)
    have hcol : T.col j = locCandidate d ba :=
      locPassMatrix_col_eq d W F S' Aflag T j (fun q _ => rfl) ba hba (fun i hi => hall i hi)
    refine IEnds.callToThen ((hCd lim P b hInst (dep+1) d ba V μ' r' hSpace hpWz hba
        (by omega)).mono (T' := Kc*(d+1)^2) le_rfl (fun _ _ _ h => h))
      (by lq_side [g0, g13, g8, g10]) (lp_reads_regs _ rfl) (by omega)
      (by simp [Expr.cost]; omega) ?_
    rintro ret1 μc rc ⟨hC, hSc', hrc, hVl⟩
    refine IEnds.seq (d*(1+20+7)+1+5) (lpColLoopG 18 d dst W j.val (fun t => V+t)
      (fun t => ((ba / 2^(d-1-t) % 2 : ℕ) : ℤ)) (by lq_side [g0]) (by decide) (by omega) hjW
      (by omega) (fun l' μ t ht h18 hl => ⟨?_, fun _ => reads_reg rfl⟩)
      (fun l' μ t ht h18 hl => ⟨?_, fun _ => reads_reg rfl⟩) (fun t ht => Or.inr (by omega))
      (fun t ht => by omega) (fun t ht => hC t ht)
      (fun t ht => hVl t (by omega) (by exact_mod_cast ht) |> fun h => by push_cast; exact h)
      (by simp [Expr.cost]) le_rfl) ?_ (by simp [Expr.cost]; omega)
    · have h7 := hl 7 (by decide); have h1 := hl 1 (by decide); have h9 := hl 9 (by decide)
      have := Nat.mul_le_mul_right W (show t+1 ≤ d from ht)
      rw [Nat.add_mul, one_mul] at this
      have hm : ((t*W : ℕ) : ℤ) = (t : ℤ)*(W : ℤ) := by push_cast; ring
      lq_side [h18, h7, h1, h9, g7, g1, g9]
    · have h8 := hl 8 (by decide); have h10 := hl 10 (by decide)
      lq_side [h18, h8, h10, g8, g10]
    · rintro σ rf ⟨lf, μf, rfl, -, gw, gz, grf, gl⟩
      refine IEnds.setTo 0 (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
      have hrest : ∀ x, (∀ t < d, x ≠ dst+t*W+j.val) → (x < scr ∨ scr+lpScratchLen d W ≤ x) →
          μf x = μ x := fun x h1 h2 => by
        rw [gz x h1, hSc' x (by unfold Outside; omega), gout x (by omega)]
      refine ⟨fun t q hq => ?_, fun t ht q hq => ?_, fun x hx => ?_, gr.trans (hrc.trans grf)⟩
      · show μf _ = _
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | hq
        · have := Nat.mul_le_mul_right W (show t.val+1 ≤ d from t.isLt)
          rw [Nat.add_mul, one_mul] at this
          rw [hrest _ (fun t' ht' he => by
              have := lpCell_ne (t := t.val) (t' := t') q.isLt hjW (by omega)
              omega) (by omega)]
          exact hMat t q hq
        · have hqj : q = j := Fin.ext hq
          subst hqj
          rw [gw t.val t.isLt]
          have hT : T t q = locCandidate d ba t := by
            have h := congrFun hcol t
            simpa [Matrix.col] using h
          rw [hT]
          simp only [locCandidate]; rw [lpZMod_val]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | hq
        · exact grf (hrc (gr (hMatL t ht q hq)))
        · subst hq; exact gl t ht
      · have hne : ∀ t < d, x ≠ dst+t*W+j.val := fun t ht => by
          have := Nat.mul_le_mul_right W (show t+1 ≤ d from ht)
          rw [Nat.add_mul, one_mul] at this; omega
        exact hrest x hne (by omega)

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierP_Cover_LocPass_Main` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `main` of the locator pass: the column loop over `round`
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate

/-- The column loop invariant. -/
def lpMInv (d W F tab act dst scr n : ℕ) (useAct comp : Bool) (mem : ℕ → ℤ) (live : Set ℤ)
    (T : Matrix (Fin d) (Fin W) (ZMod 2)) (q : ℕ) (l : List ℤ) (μ : ℕ → ℤ) (r : Set ℤ) : Prop :=
  frame l 0 = d ∧ frame l 1 = W ∧ frame l 2 = F ∧ frame l 3 = tab ∧ frame l 4 = act ∧
    frame l 5 = useAct.toNat ∧ frame l 6 = comp.toNat ∧ frame l 7 = dst ∧ frame l 8 = scr ∧
    frame l 9 = n ∧ frame l 10 = ((2^d : ℕ) : ℤ) ∧
    MatPrefix μ dst T q ∧ MatLive r dst d W q ∧
    (∀ x, (x < dst ∨ (dst+d*W ≤ x ∧ x < scr) ∨ scr+4*n+2*d+d*d ≤ x) → μ x = mem x) ∧
    live ⊆ r ∧ oracleLightDenseSpan r scr n

theorem lpTab_congr2 {W F : ℕ} {μ μ' : ℕ → ℤ} {tab : ℕ} {S : Fin F → Finset (Fin W)}
    (h : TabHolds μ tab S) (he : ∀ x, tab ≤ x → x < tab+W*F → μ' x = μ x) : TabHolds μ' tab S := by
  intro i q
  have : i.val*W+W ≤ W*F := by
    have := Nat.mul_le_mul_right W (show i.val+1 ≤ F from i.isLt)
    rw [Nat.add_mul, one_mul] at this; rw [Nat.mul_comm W F]; omega
  rw [he _ (by omega) (by have := q.isLt; omega), h i q]

theorem lpMain_spec_of (hRd : LpRoundSpec) : LpMainSpec := by
  obtain ⟨Kr, hRd⟩ := hRd
  refine ⟨2*Kr+200, ?_⟩
  intro lim P b hInst dep d W F tab act dst scr useAct comp S A mem live hDep hSpace hWord hScr
    hdW hDst hTab hAct hTabH hTabL hUse hNoUse
  have hb : P[b+0]? = some (lpMainBody b) := by rw [locPassLib_at hInst 0 (by norm_num)]; rfl
  have hFill : P[b+12]? = some fillBody := by rw [locPassLib_at hInst 12 (by norm_num)]; rfl
  set n := lpLimbs d W with hn
  set T := lpTarget d W F S comp A with hTdef
  set Q := (W+1)^2*(n+1) with hQ
  set Y := (W+1)^6*(2^d*(F+1)) with hY
  set X := 2^d*((F+1)*Q) with hX
  have hLen : lpScratchLen d W = 4*n+2*d+d*d := rfl
  have hdW' : d*W ≤ W*W := Nat.mul_le_mul_right W hdW
  have hn1 : n+1 ≤ 2*(W+1)^2 := by
    rw [show n = d*W+1 from rfl]
    have : (W+1)^2 = W*W+2*W+1 := by ring
    omega
  have hQ2 : Q ≤ 2*(W+1)^4 := by
    rw [hQ]; calc (W+1)^2*(n+1) ≤ (W+1)^2*(2*(W+1)^2) := Nat.mul_le_mul_left _ hn1
      _ = 2*(W+1)^4 := by ring
  have hWX : W*X ≤ 2*Y := by
    rw [hX, hY]
    calc W*(2^d*((F+1)*Q)) ≤ (W+1)*(2^d*((F+1)*(2*(W+1)^4))) := by gcongr; omega
      _ = 2*((W+1)^5*(2^d*(F+1))) := by ring
      _ ≤ 2*((W+1)^6*(2^d*(F+1))) := by
        gcongr
        · omega
        · omega
  have hY1 : (W+1)^2 ≤ Y := by
    rw [hY]
    calc (W+1)^2 ≤ (W+1)^6 := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ (W+1)^6*(2^d*(F+1)) := Nat.le_mul_of_pos_right _ (by positivity)
  have hWY : W ≤ Y := by nlinarith
  have hY0 : 1 ≤ Y := le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) hY1
  have hnY : n ≤ 2*Y := by omega
  have hdY : d ≤ Y := by omega
  have hKt : (2*Kr+200)*Y = 2*(Kr*Y)+200*Y := by ring
  have hKX : W*(Kr*X) ≤ 2*(Kr*Y) := by
    calc W*(Kr*X) = Kr*(W*X) := by ring
      _ ≤ Kr*(2*Y) := Nat.mul_le_mul_left _ hWX
      _ = 2*(Kr*Y) := by ring
  have hLoopT : W*(1+(Kr*X+20)+7)+1+5 = W*(Kr*X)+28*W+6 := by ring
  -- word facts
  have hX1 : 1 ≤ (W+1)^3*(F+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hpW : 2^d ≤ 2^(W+1)*((W+1)^3*(F+1)) :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hpWz : ((2^d : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hpW) hWord
  have hWw : (W : ℤ) ≤ lim.word := by
    have : W < 2^(W+1) := Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have : W ≤ 2^(W+1)*((W+1)^3*(F+1)) := this.le.trans (Nat.le_mul_of_pos_right _ (by omega))
    have : ((W : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast this) hWord
    exact this
  have hdwz : (d : ℤ) ≤ lim.word := by omega
  have hdWz : ((d*W : ℕ) : ℤ) = (d : ℤ)*(W : ℤ) := by push_cast; ring
  have hnz : (d : ℤ)*(W : ℤ)+1 ≤ lim.word := by
    have h1 : ((n : ℕ) : ℤ) = (d : ℤ)*(W : ℤ)+1 := by
      rw [show n = d*W+1 from rfl]; push_cast; ring
    have := hLen
    omega
  have hdW0 : 0 ≤ (d : ℤ)*(W : ℤ) := by positivity
  refine IMeets.of_body hb ?_
  unfold lpMainBody
  refine IEnds.setToThen (n : ℤ) (by lq_side [hn, lpLimbs]) (reads_reg rfl)
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen 1 (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  -- pw := 2^d
  refine IEnds.seq (d*(1+4+7)+1+5) (Q₁ := fun σ r' => ∃ l, σ = ⟨frame l, mem⟩ ∧
      (∀ x, x ≠ 10 → x ≠ 11 → frame l x = frame (setLocal [(d : ℤ), W, F, tab, act,
        (useAct.toNat : ℤ), (comp.toNat : ℤ), dst, scr] 9 n) x) ∧
      frame l 10 = ((2^d : ℕ) : ℤ) ∧ live = r')
    (IEnds.forFrame (fun u l μ r' => (∀ x, x ≠ 10 → x ≠ 11 → frame l x = frame (setLocal
        [(d : ℤ), W, F, tab, act, (useAct.toNat : ℤ), (comp.toNat : ℤ), dst, scr] 9 n) x) ∧
        frame l 10 = ((2^u : ℕ) : ℤ) ∧ mem = μ ∧ live = r') d 4 ?_ ?_ ?_ ?_ hdwz
      (by simp [Expr.cost])) ?_ (by simp only [Expr.cost]; omega)
  · refine ⟨fun x h1 h2 => by
      rw [← update_frame_setLocal, Function.update_of_ne h2, ← update_frame_setLocal,
        Function.update_of_ne h1], by lq_side [], rfl, rfl⟩
  · rintro u l μ r' hu h11 ⟨gl, g10, rfl, rfl⟩
    have hpu : 2^(u+1) ≤ 2^d := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine IEnds.setTo ((2^(u+1) : ℕ) : ℤ) ⟨?_, ?_⟩ (reads_reg rfl) (by simp [Expr.cost])
      ⟨_, mem, rfl, by lq_side [h11], fun x h1 h2 => ?_, by lq_side [], rfl, rfl⟩
    · simp only [Expr.Safe, Expr.val, Op.eval, g10, true_and]
      have h2 : 2^u+2^u ≤ 2^d := by rw [pow_succ] at hpu; omega
      have h3 : (((2^u+2^u : ℕ)) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h2) hpWz
      have h4 : (0 : ℤ) ≤ 2^u := by positivity
      push_cast at h3 ⊢
      first | (rw [abs_le]; constructor <;> linarith) | (constructor <;> linarith)
    · simp only [Expr.val, Op.eval, g10]; push_cast; ring
    · rw [← update_frame_setLocal, ← update_frame_setLocal, Function.update_of_ne h2,
        Function.update_of_ne h1]
      exact gl x h1 h2
  · rintro l μ r' ⟨gl, g10, rfl, rfl⟩
    exact ⟨l, rfl, gl, g10, rfl⟩
  · rintro u l μ r' hu ⟨gl, -⟩
    refine ⟨trivial, ?_, trivial⟩
    simp only [Expr.val]
    rw [gl 0 (by decide) (by decide)]; lq_side []
  rintro σ r' ⟨l, rfl, gl, g10, rfl⟩
  have e : ∀ x, x < 10 → frame l x = frame (setLocal [(d : ℤ), W, F, tab, act,
      (useAct.toNat : ℤ), (comp.toNat : ℤ), dst, scr] 9 n) x := fun x hx => gl x (by omega) (by omega)
  have e0 := e 0 (by omega); have e1 := e 1 (by omega); have e2 := e 2 (by omega)
  have e3 := e 3 (by omega); have e4 := e 4 (by omega); have e5 := e 5 (by omega)
  have e6 := e 6 (by omega); have e7 := e 7 (by omega); have e8 := e 8 (by omega)
  have e9 := e 9 (by omega)
  refine IEnds.callToThen (fill_imeets (d := dep+1) (dst := scr) (n := n) (x := 0) (r := live)
      (μ := mem) hFill hSpace (by omega))
    (by lq_side [e8, e9]) (lp_reads_regs _ rfl) (by omega) (by simp [Expr.cost, fillTime]; omega) ?_
  rintro ret μ1 r1 ⟨-, hS1, hr1, hd1⟩
  refine IEnds.seq (W*(1+(Kr*X+20)+7)+1+5) (Q₁ := fun σ r' => ∃ l μ', σ = ⟨frame l, μ'⟩ ∧
      lpMInv d W F tab act dst scr n useAct comp mem live T W l μ' r')
    (IEnds.forFrame (lpMInv d W F tab act dst scr n useAct comp mem live T) W (Kr*X+20)
      ?_ ?_ (fun l μ r h => ⟨l, μ, rfl, h⟩) ?_ hWw (by simp [Expr.cost])) ?_
    (by simp [Expr.cost, fillTime]; omega)
  · refine ⟨by lq_side [e0], by lq_side [e1], by lq_side [e2], by lq_side [e3], by lq_side [e4],
      by lq_side [e5], by lq_side [e6], by lq_side [e7], by lq_side [e8], by lq_side [e9],
      by lq_side [g10], fun t q hq => by omega, fun t ht q hq => by omega, fun x hx => ?_, hr1,
      fun z h1 h2 => hd1 z h1 h2⟩
    exact hS1 x (by unfold Outside; omega)
  · rintro q l μq rq hq h12 ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10', gM, gML, gout, gr, gd⟩
    have hR := (hRd lim P b hInst (dep+1) d W F tab act dst scr useAct comp S A ⟨q, hq⟩ μq rq
      (by omega) hSpace hWord hdW hDst hTab hAct hScr
      (lpTab_congr2 hTabH fun x h1 h2 => gout x (by omega)) (fun t h1 h2 => gr (hTabL t h1 h2))
      (fun hu => ⟨fun i => by rw [gout _ (by have := i.isLt; omega)]; exact (hUse hu).1 i,
        fun t h1 h2 => gr ((hUse hu).2 t h1 h2)⟩) hNoUse gM gML gd).mono (T' := Kr*X) le_rfl
      (fun _ _ _ h => h)
    refine IEnds.callTo hR (by lq_side [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10', h12, hn])
      (lp_reads_regs _ rfl) (by omega) (by simp [Expr.cost] <;> omega) ?_
    rintro ret μ' r' ⟨hM', hML', hout', hr'⟩
    refine ⟨_, μ', rfl, by lq_side [h12], ?_⟩
    refine ⟨by lq_side [g0], by lq_side [g1], by lq_side [g2], by lq_side [g3], by lq_side [g4],
      by lq_side [g5], by lq_side [g6], by lq_side [g7], by lq_side [g8], by lq_side [g9],
      by lq_side [g10'], hM', hML', fun x hx => ?_, gr.trans hr', fun z h1 h2 => hr' (gd z h1 h2)⟩
    rw [hout' x (by have := hLen; omega), gout x hx]
  · rintro q l μq rq hq ⟨-, g1, -⟩
    exact ⟨trivial, by simp only [Expr.val]; exact g1, reads_reg rfl⟩
  · rintro σ r' ⟨l', μ', rfl, -, -, -, -, -, -, -, -, -, -, -, gM, gML, gout, gr, gd⟩
    refine IEnds.set (by lq_side []) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
    refine ⟨fun i q => gM i q q.isLt, fun z h1 h2 => ?_, fun z hz => gout z (by omega)⟩
    have hW0 : 0 < W := by
      rcases Nat.eq_zero_or_pos W with h | h
      · subst h; simp at h2; omega
      · exact h
    have hz : z = ((z.toNat / W * W + z.toNat % W : ℕ) : ℤ) := by
      rw [Nat.div_add_mod']; omega
    have hzl : z.toNat < d*W := by
      have : z < (d : ℤ)*(W : ℤ) := by exact_mod_cast h2
      omega
    have ht : z.toNat / W < d := by
      rw [Nat.div_lt_iff_lt_mul hW0]; exact hzl
    have := gML (z.toNat / W) ht (z.toNat % W) (Nat.mod_lt _ hW0)
    rw [hz]; push_cast at this ⊢
    convert this using 1
    ring

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierP_Cover_LocPass_Cnt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `cnt` and `cand` of the locator pass
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate

theorem lpCnt_spec : LpCntSpec := by
  refine ⟨40, ?_⟩
  intro lim P b hInst dep rb lo hi comp f μ r hSpace hOne hlh hRoom hF hLive
  have hb : P[b+4]? = some lpCntBody := by rw [locPassLib_at hInst 4 (by norm_num)]; rfl
  refine IMeets.of_body hb ?_
  unfold lpCntBody
  let cnt : ℕ → ℕ := fun j => ((Finset.Ico lo (lo+j)).filter fun q => xor (f q) comp = true).card
  have hcnt (j : ℕ) : cnt (j+1) = cnt j + (if xor (f (lo+j)) comp = true then 1 else 0) := by
    simp only [cnt]
    rw [show lo+(j+1) = (lo+j).succ by omega, Nat.Ico_succ_right_eq_insert_Ico (by omega),
      Finset.filter_insert]
    split
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp
  have hcntle (j : ℕ) : cnt j ≤ j := by
    simp only [cnt]
    calc _ ≤ (Finset.Ico lo (lo+j)).card := Finset.card_filter_le _ _
      _ = j := by simp
  have hcW : ((comp.toNat : ℕ) : ℤ) ≤ 1 := by cases comp <;> simp
  have hhW : (hi : ℤ) ≤ lim.word := by omega
  let Inv : ℕ → State → Set ℤ → Prop := fun j σ r' =>
    σ.loc 0 = rb ∧ σ.loc 1 = comp.toNat ∧ σ.loc 2 = lo ∧ σ.loc 3 = hi ∧ σ.loc 4 = cnt j ∧
      σ.mem = μ ∧ r = r'
  refine IEnds.seq 2 (IEnds.set (x := 4) (e := k 0) (by simp [Expr.Safe]; omega) trivial
    (by simp [Expr.cost]) (Q := fun σ r' => σ.loc 0 = rb ∧ σ.loc 1 = comp.toNat ∧ σ.loc 2 = lo ∧
      σ.loc 3 = hi ∧ σ.loc 4 = 0 ∧ σ.mem = μ ∧ r = r') ?_) ?_ (by omega)
  · simp [frame, Expr.val]
  rintro σ r' ⟨h0, h1, h2, h3, h4, hm, rfl⟩
  refine IEnds.seq ((hi-lo)*((v 3 -' v 2).cost+30+7)+(v 3 -' v 2).cost+5)
    (IEnds.for (i := 5) (hi := v 3 -' v 2) (Q := fun σ r' => Inv (hi-lo) σ r') Inv (hi-lo) 30
      ?_ ?_ (fun σ r' _ h => h) ?_ (by omega) le_rfl) ?_ (by simp [Expr.cost]; omega)
  · simp only [Inv, Function.update_of_ne (show (0 : ℕ) ≠ 5 by decide),
      Function.update_of_ne (show (1 : ℕ) ≠ 5 by decide), Function.update_of_ne (show (2 : ℕ) ≠ 5 by decide),
      Function.update_of_ne (show (3 : ℕ) ≠ 5 by decide), Function.update_of_ne (show (4 : ℕ) ≠ 5 by decide)]
    refine ⟨h0, h1, h2, h3, by simp [h4, cnt], hm, ?_⟩
    trivial
  · rintro j σ r' hj hc ⟨g0, g1, g2, g3, g4, gm, rfl⟩
    have hq := hF (lo+j) (by omega) (by omega)
    have hl := hLive (lo+j) (by omega) (by omega)
    have hcell : σ.mem (rb+lo+j) = if f (lo+j) then 1 else 0 := by
      rw [gm, show rb+lo+j = rb+(lo+j) by omega, hq]
    have hcj := hcntle j
    -- load the flag
    refine IEnds.seq 8 (IEnds.set (x := 6) (e := M (v 0 +' v 2 +' v 5))
      (Q := fun σ' r'' => σ'.loc = Function.update σ.loc 6 (if f (lo+j) then 1 else 0) ∧
        σ'.mem = σ.mem ∧ r = r'') ?_ ?_ (by simp [Expr.cost]) ?_) ?_ (by omega)
    · simp only [Expr.Safe, Expr.val, Op.eval, g0, g2, hc, Limits.Addr]
      refine ⟨⟨⟨trivial, trivial, by rw [abs_le]; constructor <;> omega⟩, trivial,
        by rw [abs_le]; constructor <;> omega⟩, by omega, by omega⟩
    · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, g0, g2, hc]
      refine ⟨⟨⟨trivial, trivial⟩, trivial⟩, ?_⟩
      convert hl using 1
      push_cast; ring
    · refine ⟨?_, rfl, rfl⟩
      congr 1
      simp only [Expr.val, Op.eval, g0, g2, hc]
      rw [show ((rb : ℤ)+lo+j).toNat = rb+lo+j by omega, hcell]
    rintro σ1 r1 ⟨l1, m1, rfl⟩
    have e1 : σ1.loc 1 = comp.toNat := by rw [l1, Function.update_of_ne (by decide), g1]
    have e6 : σ1.loc 6 = if f (lo+j) then 1 else 0 := by rw [l1, Function.update_self]
    -- complement
    refine IEnds.seq 10 (IEnds.ite (c := v 1 =' k 1) (s₁ := .set 6 (k 1 -' v 6)) (s₂ := .skip)
      (Q := fun σ' r'' => σ'.loc = Function.update σ1.loc 6
        (if xor (f (lo+j)) comp = true then 1 else 0) ∧ σ'.mem = σ1.mem ∧ r = r'')
      ⟨trivial, by simp [Expr.Safe]; omega⟩ ⟨trivial, trivial⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost]))
      ?_ (by omega)
    · intro hc1
      have hct : comp = true := by
        simp only [Cond.Holds, Expr.val, e1] at hc1
        cases comp <;> simp_all
      refine IEnds.set ⟨by simp [Expr.Safe]; omega, trivial, ?_⟩ ⟨trivial, trivial⟩
        (by simp [Expr.cost]) ⟨?_, rfl, rfl⟩
      · simp only [Expr.val, Op.eval, e6]
        split <;> simp <;> omega
      · simp only [Expr.val, Op.eval, e6, hct]
        congr 1
        cases f (lo+j) <;> simp
    · intro hc1
      have hct : comp = false := by
        simp only [Cond.Holds, Expr.val, e1] at hc1
        cases comp <;> simp_all
      refine IEnds.skip ⟨?_, rfl, rfl⟩
      subst hct
      simp only [Bool.xor_false]
      rw [← e6, Function.update_eq_self]
    rintro σ2 r2 ⟨l2, m2, rfl⟩
    have e4 : σ2.loc 4 = cnt j := by
      rw [l2, Function.update_of_ne (by decide), l1, Function.update_of_ne (by decide), g4]
    have e6' : σ2.loc 6 = if xor (f (lo+j)) comp = true then 1 else 0 := by
      rw [l2, Function.update_self]
    refine IEnds.set ⟨trivial, trivial, ?_⟩ ⟨trivial, trivial⟩ (by simp [Expr.cost]) ?_
    · simp only [Expr.val, Op.eval, e4, e6']
      split <;> rw [abs_le] <;> constructor <;> omega
    · refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩⟩
      · simp only [Function.update_of_ne (show (5 : ℕ) ≠ 4 by decide), l2,
          Function.update_of_ne (show (5 : ℕ) ≠ 6 by decide), l1, hc]
      · simp only [Function.update_of_ne (show (0 : ℕ) ≠ 5 by decide),
          Function.update_of_ne (show (0 : ℕ) ≠ 4 by decide), l2,
          Function.update_of_ne (show (0 : ℕ) ≠ 6 by decide), l1, g0]
      · simp only [Function.update_of_ne (show (1 : ℕ) ≠ 5 by decide),
          Function.update_of_ne (show (1 : ℕ) ≠ 4 by decide), l2,
          Function.update_of_ne (show (1 : ℕ) ≠ 6 by decide), l1, g1]
      · simp only [Function.update_of_ne (show (2 : ℕ) ≠ 5 by decide),
          Function.update_of_ne (show (2 : ℕ) ≠ 4 by decide), l2,
          Function.update_of_ne (show (2 : ℕ) ≠ 6 by decide), l1, g2]
      · simp only [Function.update_of_ne (show (3 : ℕ) ≠ 5 by decide),
          Function.update_of_ne (show (3 : ℕ) ≠ 4 by decide), l2,
          Function.update_of_ne (show (3 : ℕ) ≠ 6 by decide), l1, g3]
      · simp only [Function.update_of_ne (show (4 : ℕ) ≠ 5 by decide), Function.update_self,
          Expr.val, Op.eval, e4, e6', hcnt]
        split <;> push_cast <;> ring
      · simp only [m2, m1, gm]
  · rintro j σ r' hj hc ⟨g0, g1, g2, g3, -⟩
    refine ⟨⟨trivial, trivial, ?_⟩, ?_, ⟨trivial, trivial⟩⟩
    · simp only [Expr.val, Op.eval, g3, g2]; rw [abs_le]; constructor <;> omega
    · simp only [Expr.val, Op.eval, g3, g2]; omega
  · rintro σ r' ⟨g0, g1, g2, g3, g4, gm, rfl⟩
    refine IEnds.set trivial trivial (by simp only [Expr.cost]; omega) ⟨?_, ?_, le_rfl⟩
    · simp only [Function.update_self, Expr.val, g4, cnt]
      congr 2
      rw [Nat.add_sub_cancel' hlh]
    · simp [gm]

end Frontier
end APSPResearch

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate


theorem lp_bit_step (a e : ℕ) :
    a % 2^(e+1) = a % 2^e + 2^e*(a / 2^e % 2) ∧ a % 2^e < 2^e ∧ a / 2^e % 2 < 2 :=
  ⟨Nat.mod_pow_succ, Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by norm_num)⟩

theorem lpCand_spec : LpCandSpec := by
  refine ⟨100, ?_⟩
  intro lim P b hInst dep d a V μ r hSpace hPow ha hRoom
  have hb : P[b+8]? = some lpCandBody := by rw [locPassLib_at hInst 8 (by norm_num)]; rfl
  refine IMeets.of_body hb ?_
  unfold lpCandBody
  have hdW : (d : ℤ) ≤ lim.word := by
    have : d < 2^d := Nat.lt_two_pow_self
    omega
  have haW : (a : ℤ) ≤ lim.word := by
    have : (a : ℤ) < ((2^d : ℕ) : ℤ) := by exact_mod_cast ha
    omega
  have hTime : d*(1+(30*d+40)+7)+1+5+4 ≤ 100*(d+1)^2 := by nlinarith
  -- outer invariant
  let Inv : ℕ → State → Set ℤ → Prop := fun t σ r' =>
    σ.loc 0 = d ∧ σ.loc 1 = a ∧ σ.loc 2 = V ∧ σ.loc 3 = ((a % 2^(d-t) : ℕ) : ℤ) ∧
      (∀ u < t, σ.mem (V+u) = ((a / 2^(d-1-u) % 2 : ℕ) : ℤ)) ∧
      (∀ z, (z < V ∨ V+t ≤ z) → σ.mem z = μ z) ∧ r ⊆ r' ∧
      (∀ u < t, ((V+u : ℕ) : ℤ) ∈ r')
  refine IEnds.seq 2 (IEnds.set (x := 3) (e := v 1) trivial trivial (by simp [Expr.cost])
    (Q := fun σ r' => σ.loc 0 = d ∧ σ.loc 1 = a ∧ σ.loc 2 = V ∧ σ.loc 3 = a ∧ σ.mem = μ ∧
      r = r') (by simp [frame, Expr.val, Function.update_apply])) ?_ (by omega)
  rintro σ r' ⟨h0, h1, h2, h3, hm, rfl⟩
  refine IEnds.seq (d*((v 0).cost+(30*d+40)+7)+(v 0).cost+5)
    (IEnds.for (i := 4) (hi := v 0) (Q := fun σ r' => Inv d σ r') Inv d (30*d+40)
      ?_ ?_ (fun σ r' _ h => h) ?_ hdW le_rfl) ?_ (by simp only [Expr.cost]; omega)
  · refine ⟨by simp [h0], by simp [h1], by simp [h2], ?_, fun u hu => by omega,
      fun z _ => by simp [hm], le_rfl, fun u hu => by omega⟩
    simp [h3, Nat.mod_eq_of_lt ha]
  · rintro t σ r' ht hc ⟨g0, g1, g2, g3, gb, gk, gr, gl⟩
    set e := d-1-t with he
    have hpe : 2^e ≤ 2^d := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hde : d-t = e+1 := by omega
    obtain ⟨hsplit, hlow, hbit⟩ := lp_bit_step a e
    -- p := 1
    refine IEnds.seq 2 (IEnds.set (x := 5) (e := k 1) (by simp [Expr.Safe]; omega) trivial
      (by simp [Expr.cost]) (Q := fun σ' r'' => σ' = { σ with loc := Function.update σ.loc 5 1 } ∧
        r' = r'') ⟨by simp [Expr.val], rfl⟩) ?_ (by omega)
    rintro σ1 r1 ⟨rfl, rfl⟩
    -- inner doubling loop
    let J : ℕ → State → Set ℤ → Prop := fun u σ' r'' =>
      (∀ x, x ≠ 5 → x ≠ 6 → σ'.loc x = σ.loc x) ∧ σ'.loc 5 = ((2^u : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧
        r' = r''
    refine IEnds.seq (e*((v 0 -' k 1 -' v 4).cost+8+7)+(v 0 -' k 1 -' v 4).cost+5)
      (IEnds.for (i := 6) (hi := v 0 -' k 1 -' v 4) (Q := fun σ' r'' => J e σ' r'') J e 8
        ?_ ?_ (fun σ r' _ h => h) ?_ (by omega) le_rfl) ?_ (by simp only [Expr.cost]; omega)
    · refine ⟨fun x h5 h6 => ?_, by simp, rfl, rfl⟩
      simp [Function.update_apply, h5, h6]
    · rintro u σ' r'' hu hc' ⟨k0, k5, km, rfl⟩
      have hpu : 2^(u+1) ≤ 2^d := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpu' : ((2^u : ℕ) : ℤ)+((2^u : ℕ) : ℤ) ≤ lim.word := by
        have : 2^u+2^u ≤ 2^d := by rw [← two_mul, ← pow_succ']; exact hpu
        have : (((2^u+2^u : ℕ)) : ℤ) ≤ ((2^d : ℕ) : ℤ) := by exact_mod_cast this
        push_cast at this ⊢; push_cast at hPow; omega
      refine IEnds.set ⟨trivial, trivial, ?_⟩ ⟨trivial, trivial⟩ (by simp [Expr.cost]) ⟨?_, ?_⟩
      · simp only [Expr.val, Op.eval, k5]
        have hp0 : (0 : ℤ) ≤ (2 : ℤ)^u := by positivity
        rw [abs_le]; constructor <;> push_cast at hpu' ⊢ <;> omega
      · simp [Function.update_apply, hc']
      · refine ⟨fun x h5 h6 => ?_, ?_, km, rfl⟩
        · simp [Function.update_apply, h5, h6, k0 x h5 h6]
        · simp only [Function.update_apply]; simp [Expr.val, Op.eval, k5, pow_succ]; ring
    · rintro u σ' r'' hu hc' ⟨k0, -, -, -⟩
      have e0 := k0 0 (by decide) (by decide)
      have e4 := k0 4 (by decide) (by decide)
      refine ⟨⟨⟨trivial, by simp [Expr.Safe]; omega, ?_⟩, trivial, ?_⟩, ?_, ⟨⟨trivial, trivial⟩, trivial⟩⟩
      · simp only [Expr.val, Op.eval, e0, g0]; rw [abs_le]; constructor <;> omega
      · simp only [Expr.val, Op.eval, e0, e4, g0, hc]; rw [abs_le]; constructor <;> omega
      · simp only [Expr.val, Op.eval, e0, e4, g0, hc]; omega
    rintro σ2 r2 ⟨k0, k5, km, rfl⟩
    have e0 : σ2.loc 0 = d := by rw [k0 0 (by decide) (by decide)]; simp [g0]
    have e2 : σ2.loc 2 = V := by rw [k0 2 (by decide) (by decide)]; simp [g2]
    have e3 : σ2.loc 3 = ((a % 2^(e+1) : ℕ) : ℤ) := by
      rw [k0 3 (by decide) (by decide)]; simp [g3, hde]
    have e4 : σ2.loc 4 = t := by rw [k0 4 (by decide) (by decide)]; simp [hc]
    have hVt : V+t < lim.space := by omega
    have hcell : ∀ (bit : ℕ), bit < 2 → bit = a / 2^e % 2 →
        (∀ u < t+1, Function.update σ.mem (V+t) (bit : ℤ) (V+u) =
          ((a / 2^(d-1-u) % 2 : ℕ) : ℤ)) ∧
        (∀ z, (z < V ∨ V+(t+1) ≤ z) → Function.update σ.mem (V+t) (bit : ℤ) z = μ z) := by
      intro bit _ hbe
      refine ⟨fun u hu => ?_, fun z hz => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
        · rw [Function.update_of_ne (by omega)]; exact gb u hu
        · rw [Function.update_self, hbe]
      · rw [Function.update_of_ne (by omega)]; exact gk z (by omega)
    by_cases hlt : a % 2^e + 2^e*(a / 2^e % 2) < 2^e
    · -- bit 0
      have hb0 : a / 2^e % 2 = 0 := by
        rcases (show a / 2^e % 2 = 0 ∨ a / 2^e % 2 = 1 by omega) with h | h
        · exact h
        · rw [h] at hlt; omega
      refine IEnds.ite ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ (fun _ => ?_) (fun hn => ?_)
        (by simp [Cond.cost, Expr.cost]; omega)
      · refine IEnds.store ⟨trivial, trivial, ?_⟩ (by simp [Expr.Safe]; omega) ?_
          ⟨trivial, trivial⟩ trivial (by simp [Expr.cost]; omega) ?_
        · simp only [Expr.val, Op.eval, e2, e4]; rw [abs_le]; constructor <;> omega
        · simp only [Limits.Addr, Expr.val, Op.eval, e2, e4]; constructor <;> omega
        · have hv : ((v 2 +' v 4).val σ2).toNat = V+t := by
            simp only [Expr.val, Op.eval, e2, e4]; omega
          obtain ⟨hc1, hc2⟩ := hcell 0 (by norm_num) hb0.symm
          refine ⟨?_, ?_⟩
          · exact e4
          · refine ⟨by simp [Function.update_apply, e0, g0], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [show (4 : ℕ) = 4 from rfl]; simp [Function.update_apply, k0 1 (by decide) (by decide), g1]
            · simp [Function.update_apply, e2]
            · simp only [Function.update_apply, show (3 : ℕ) ≠ 4 from by decide, if_false, e3]
              rw [hsplit, hb0, show d-(t+1) = e by omega]; simp
            · intro u hu; simp only [hv, km, Nat.cast_zero] at hc1 ⊢; exact hc1 u hu
            · intro z hz; simp only [hv, km, Nat.cast_zero] at hc2 ⊢; exact hc2 z hz
            · exact gr.trans (Set.subset_insert _ _)
            · intro u hu
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
              · exact Set.mem_insert_of_mem _ (gl u hu)
              · simp only [Expr.val, Op.eval, e2, e4]; push_cast; exact Set.mem_insert _ _
      · exfalso; apply hn
        simp only [Cond.Holds, Expr.val, e3, k5]
        rw [hsplit]; exact_mod_cast hlt
    · -- bit 1
      have hb1 : a / 2^e % 2 = 1 := by
        rcases (show a / 2^e % 2 = 0 ∨ a / 2^e % 2 = 1 by omega) with h | h
        · rw [h] at hlt; omega
        · exact h
      refine IEnds.ite ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ (fun hy => ?_) (fun _ => ?_)
        (by simp [Cond.cost, Expr.cost]; omega)
      · exfalso
        simp only [Cond.Holds, Expr.val, e3, k5] at hy
        rw [hsplit] at hy; exact hlt (by exact_mod_cast hy)
      · refine IEnds.seq 5 (IEnds.store ⟨trivial, trivial, ?_⟩ (by simp [Expr.Safe]; omega) ?_
          ⟨trivial, trivial⟩ trivial (by simp [Expr.cost])
          (Q := fun σ' r'' => σ' = { σ2 with mem := Function.update σ2.mem (V+t) 1 } ∧
            r'' = insert ((V+t : ℕ) : ℤ) r') ⟨?_, ?_⟩) ?_ (by simp [Cond.cost, Expr.cost]; omega)
        · simp only [Expr.val, Op.eval, e2, e4]; rw [abs_le]; constructor <;> omega
        · simp only [Limits.Addr, Expr.val, Op.eval, e2, e4]; constructor <;> omega
        · congr 2; simp only [Expr.val, Op.eval, e2, e4]; omega
        · simp only [Expr.val, Op.eval, e2, e4]; push_cast; rfl
        rintro σ3 r3 ⟨rfl, rfl⟩
        obtain ⟨hc1, hc2⟩ := hcell 1 (by norm_num) hb1.symm
        refine IEnds.set ⟨trivial, trivial, ?_⟩ ⟨trivial, trivial⟩ (by simp [Expr.cost]; omega)
          ⟨?_, ?_⟩
        · simp only [Expr.val, Op.eval, e3, k5]; rw [abs_le]
          have : a % 2^(e+1) < 2^d := lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
            (Nat.pow_le_pow_right (by norm_num) (by omega))
          have h1 : ((a % 2^(e+1) : ℕ) : ℤ) < ((2^d : ℕ) : ℤ) := by exact_mod_cast this
          have h2 : ((2^e : ℕ) : ℤ) ≤ ((2^d : ℕ) : ℤ) := by exact_mod_cast hpe
          have h3 : (0 : ℤ) ≤ ((2^e : ℕ) : ℤ) := by positivity
          have h4 : (0 : ℤ) ≤ ((a % 2^(e+1) : ℕ) : ℤ) := by positivity
          constructor <;> omega
        · simp [Function.update_apply, e4]
        · refine ⟨by simp [Function.update_apply, e0], ?_, by simp [Function.update_apply, e2], ?_,
            ?_, ?_, ?_, ?_⟩
          · simp [Function.update_apply, k0 1 (by decide) (by decide), g1]
          · simp only [Function.update_apply, show (3 : ℕ) ≠ 4 from by decide, if_false,
              if_true, Expr.val, Op.eval, e3, k5]
            rw [show d-(t+1) = e by omega, hsplit, hb1]; push_cast; ring
          · intro u hu; simpa [km] using hc1 u hu
          · intro z hz; simpa [km] using hc2 z hz
          · exact gr.trans (Set.subset_insert _ _)
          · intro u hu
            rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
            · exact Set.mem_insert_of_mem _ (gl u hu)
            · exact Set.mem_insert _ _
  · rintro t σ r' ht hc ⟨g0, -⟩
    exact ⟨trivial, by simp [Expr.val, g0], trivial⟩
  · rintro σ r' ⟨g0, g1, g2, g3, gb, gk, gr, gl⟩
    refine IEnds.set (by simp [Expr.Safe]; omega) trivial (by simp only [Expr.cost]; omega) ?_
    refine ⟨fun u hu => gb u hu, fun z hz => gk z ?_, gr, fun i hi hl => ?_⟩
    · unfold Outside at hz; omega
    · have := gl i.toNat (by omega)
      simpa [show ((i.toNat : ℕ) : ℤ) = i by omega] using this

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierP_Cover_LocPass_Rank` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `rank` of the locator pass: the existing prefix-rank test with initialized runs
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate

theorem lpPrefixRank_initialized {lim : Limits} {P : Program} {d t b A n SW count : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} (hInst : Installed P b (locPassLib b))
    (hCount : count ≤ n)
    (h : Exec lim P d (selectorLocatorPrefixRankBody (b+15)) ⟨frame [A, n, SW, count], μ⟩ out t)
    (hA : oracleLightDenseSpan r A (n*n)) :
    ∃ r', OracleNativeInitializedExec lim P d (selectorLocatorPrefixRankBody (b+15))
      ⟨frame [A, n, SW, count], μ⟩ out t r r' ∧ r ⊆ r' := by
  have hStage : P[b+15]? = some (selectorGoodBinaryStageBody (b+16) (b+17) (b+19)) := by
    rw [locPassLib_at hInst 15 (by norm_num)]; rfl
  have hFind : P[b+16]? = some selectorGoodBinaryPivotBody := by
    rw [locPassLib_at hInst 16 (by norm_num)]; rfl
  have hMS : P[b+17]? = some (selectorGoodBinaryMaybeSwapBody (b+18)) := by
    rw [locPassLib_at hInst 17 (by norm_num)]; rfl
  have hSwap : P[b+18]? = some (selectorGoodBinarySwapBody (b+13)) := by
    rw [locPassLib_at hInst 18 (by norm_num)]; rfl
  have hCopy : P[b+13]? = some copyBody := by rw [locPassLib_at hInst 13 (by norm_num)]; rfl
  have hElim : P[b+19]? = some (selectorGoodBinaryEliminateBody (b+20)) := by
    rw [locPassLib_at hInst 19 (by norm_num)]; rfl
  have hRowAdd : P[b+20]? = some selectorGoodBinaryRowAddBody := by
    rw [locPassLib_at hInst 20 (by norm_num)]; rfl
  unfold selectorLocatorPrefixRankBody at h ⊢
  cases h with | seq hSet h =>
  cases h with | seq hFor hRet =>
  cases hSet with | set hs0 =>
  obtain ⟨ready, hT, hInv⟩ := oracleNativeFor_initialized (m := count) (r := r) (v 3) _
    (fun j σ live => σ.loc 5 = j ∧ σ.loc 0 = A ∧ σ.loc 1 = n ∧ σ.loc 2 = SW ∧ σ.loc 3 = count ∧
      r ⊆ live)
    hFor (by simp [frame, Function.update_apply]) (by
      rintro i σ live ⟨h5, -, -, -, h3, -⟩
      exact ⟨h5, by simp [Expr.val, h3], trivial⟩) (by
      rintro j hj a b' work live ⟨h5, h0, h1, h2, h3, hr⟩ hBody
      cases hBody with
      | iteTrue hs hc hCall =>
        cases hCall with | call hArgs hCode hDepth hRun =>
        rw [hStage, Option.some.injEq] at hCode
        subst hCode
        have hv : ([v 0, v 1, v 2, v 5] : List Expr).map (·.val a) = [(A : ℤ), n, SW, j] := by
          simp [Expr.val, h0, h1, h2, h5]
        rw [hv] at hRun
        obtain ⟨fin, hTr⟩ := oracleLightGoodBinaryStage_initialized (ready := live) hFind hMS
          hSwap hCopy hElim hRowAdd hRun
          (by intro i hi hl; simp [frame] at hl ⊢; exact hr (hA i hi (by push_cast; exact hl)))
          (by simp [frame])
          (by simp [frame]; omega)
        refine ⟨fin, .iteTrue hs hc ⟨trivial, trivial⟩
          (.call hArgs (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> trivial)
            hStage hDepth (by rw [hv]; exact hTr)), ?_⟩
        refine ⟨by simp [Function.update_apply, Expr.val, Op.eval, h5], by
          simp [Function.update_apply, h0], by simp [Function.update_apply, h1],
          by simp [Function.update_apply, h2], by simp [Function.update_apply, h3],
          hr.trans hTr.keeps⟩
      | iteFalse hs hc hSkip =>
        cases hSkip
        refine ⟨live, .iteFalse hs hc ⟨trivial, trivial⟩ .skip, ?_⟩
        refine ⟨by simp [Function.update_apply, Expr.val, Op.eval, h5], by
          simp [Function.update_apply, h0], by simp [Function.update_apply, h1],
          by simp [Function.update_apply, h2], by simp [Function.update_apply, h3], hr⟩)
  cases hRet with | set hs =>
  exact ⟨ready, .seq (.set hs0 trivial) (.seq hT (.set hs trivial)), hInv.2.2.2.2.2⟩

theorem lpRankTime_le (n count : ℕ) (h : count ≤ n) :
    selectorLocatorPrefixRankTime n count ≤ 1000*(n+1)^3 := by
  have hs : selectorGoodBinaryStageTime n+50 ≤ 1000*(n+1)^2 := by
    unfold selectorGoodBinaryStageTime selectorGoodBinaryPivotTime selectorGoodBinarySwapTime
      selectorGoodBinaryEliminateTime selectorGoodBinaryRowAddTime
    simp only [copyTime]
    nlinarith
  unfold selectorLocatorPrefixRankTime
  have := Nat.mul_le_mul h hs
  nlinarith

theorem lpRank_spec : LpRankSpec := by
  refine ⟨1000, ?_⟩
  intro lim P b hInst dep A n SW count Am μ r hDep hSpace hOne hCount hASW hSW hLoad hAl
  have hb : P[b+14]? = some (selectorLocatorPrefixRankBody (b+15)) := by
    rw [locPassLib_at hInst 14 (by norm_num)]; rfl
  have hStage : P[b+15]? = some (selectorGoodBinaryStageBody (b+16) (b+17) (b+19)) := by
    rw [locPassLib_at hInst 15 (by norm_num)]; rfl
  have hFind : P[b+16]? = some selectorGoodBinaryPivotBody := by
    rw [locPassLib_at hInst 16 (by norm_num)]; rfl
  have hMS : P[b+17]? = some (selectorGoodBinaryMaybeSwapBody (b+18)) := by
    rw [locPassLib_at hInst 17 (by norm_num)]; rfl
  have hSwap : P[b+18]? = some (selectorGoodBinarySwapBody (b+13)) := by
    rw [locPassLib_at hInst 18 (by norm_num)]; rfl
  have hCopy : P[b+13]? = some copyBody := by rw [locPassLib_at hInst 13 (by norm_num)]; rfl
  have hElim : P[b+19]? = some (selectorGoodBinaryEliminateBody (b+20)) := by
    rw [locPassLib_at hInst 19 (by norm_num)]; rfl
  have hRowAdd : P[b+20]? = some selectorGoodBinaryRowAddBody := by
    rw [locPassLib_at hInst 20 (by norm_num)]; rfl
  have hM := selectorLocatorPrefixRank_meets (d := dep) (base := A) (scratch := SW) (count := count)
    Am hb hStage hFind hMS hSwap hCopy hElim hRowAdd hCount (by omega) (by omega) hSW
    (by unfold Apart; omega) hSpace hOne hLoad
  refine (IMeets.of_meets (r := r) (Rl := fun _ r' => r ⊆ r') hM ?_).mono ?_ ?_
  · intro body out t hb' he
    rw [hb, Option.some.injEq] at hb'
    subst hb'
    exact lpPrefixRank_initialized hInst hCount he hAl
  · exact lpRankTime_le n count hCount
  · rintro ret μ' r' ⟨⟨hRet, hOut⟩, hr⟩
    refine ⟨by rcases Classical.em (SelectorLocatorPrefixIndependent Am count) with h | h <;>
      simp [hRet, h], fun z hz => hOut z (by unfold Outside; omega) (by unfold Outside; omega),
      hr⟩

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierP_Cover_LocPass_Row` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `row` of the locator pass, from the specifications of its callees
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate

theorem lpCnt_count {W F : ℕ} (S : Fin F → Finset (Fin W)) (comp : Bool) (i : Fin F)
    (lo hi : ℕ) (hhi : hi ≤ W) :
    ((Finset.Ico lo hi).filter fun q => xor (lpRowFlag S i q) comp = true).card =
      lpCount (locPassSubsets S comp) i lo hi := by
  unfold lpCount
  congr 1
  apply Finset.filter_congr
  intro q hq
  rw [lpRowFlag_comp _ _ _ _ (by simp at hq; omega)]

theorem lpCount_le {W F : ℕ} (S : Fin F → Finset (Fin W)) (i : Fin F) (lo hi : ℕ) :
    lpCount S i lo hi ≤ hi-lo := by
  unfold lpCount
  calc _ ≤ (Finset.Ico lo hi).card := Finset.card_filter_le _ _
    _ = hi-lo := Nat.card_Ico _ _

theorem lpLimbs_ge (d W : ℕ) (hd : d ≤ W) : d ≤ lpLimbs d W := by
  unfold lpLimbs
  rcases Nat.eq_zero_or_pos d with h | h
  · omega
  · have : d ≤ d*W := Nat.le_mul_of_pos_right _ (by omega)
    omega

theorem reads_regs {σ : State} {r : Set ℤ} (args : List Expr)
    (h : args.all oracleNativeRegisterExpr = true) : ∀ e ∈ args, OracleNativeExpressionReads σ r e :=
  fun e he => reads_reg (List.all_eq_true.mp h e he)

theorem lpRow_spec_of (hC : LpCntSpec) (hG : LpGatherSpec) (hR : LpRankSpec) (hT : LpTermSpec) :
    LpRowSpec := by
  obtain ⟨Kc, hC⟩ := hC
  obtain ⟨Kg, hG⟩ := hG
  obtain ⟨Kr, hR⟩ := hR
  obtain ⟨Kt, hT⟩ := hT
  refine ⟨3*Kc+Kg+Kr+Kt+400, ?_⟩
  intro lim P b hInst dep d W F tab dst scr comp S j a z Aflag i μ r hDep hSpace hWord hdW ha
    hDst hTab hScr hTabH hTabL hMat hMatL hCand hCandL hAcc hAccL
  have hb : P[b+3]? = some (lpRowBody b) := by rw [locPassLib_at hInst 3 (by norm_num)]; rfl
  have hAddP : P[b+10]? = some selectorLocatorScoreAddBody := by
    rw [locPassLib_at hInst 10 (by norm_num)]; rfl
  set n := lpLimbs d W with hn
  set S' := locPassSubsets S comp with hS'
  set T := lpTarget d W F S comp Aflag with hTdef
  set Q := (W+1)^2*(n+1) with hQ
  have hdn : d ≤ n := lpLimbs_ge d W hdW
  have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr (by rw [hQ]; positivity)
  have hWQ : W+1 ≤ Q := by
    calc W+1 ≤ (W+1)^2 := by nlinarith
      _ ≤ Q := Nat.le_mul_of_pos_right _ (by omega)
  have hW2Q : (W+1)^2 ≤ Q := Nat.le_mul_of_pos_right _ (by omega)
  have hd3Q : (d+1)^3 ≤ Q := by
    calc (d+1)^3 = (d+1)^2*(d+1) := by ring
      _ ≤ (W+1)^2*(n+1) := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)
  have hnQ : n+1 ≤ Q := Nat.le_mul_of_pos_left _ (by positivity)
  have hKQ : (3*Kc+Kg+Kr+Kt+400)*Q = 3*(Kc*Q)+Kg*Q+Kr*Q+Kt*Q+400*Q := by ring
  have hLen : lpScratchLen d W = 4*n+2*d+d*d := rfl
  have hWF : W ≤ W*F ∨ F = 0 := by
    rcases Nat.eq_zero_or_pos F with h | h
    · right; exact h
    · left; exact Nat.le_mul_of_pos_right _ h
  have hwW : (W : ℤ) ≤ lim.word := by
    have : W < 2^(W+1) := Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have : W ≤ 2^(W+1)*((W+1)^3*(F+1)) := this.le.trans (Nat.le_mul_of_pos_right _ (by positivity))
    omega
  have hFour : 4 ≤ lim.word := by
    have hW1 : 1 ≤ W := by have := j.isLt; omega
    have h4 : 2^2 ≤ 2^(W+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hX : 1 ≤ (W+1)^3*(F+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have : 2^2 ≤ 2^(W+1)*((W+1)^3*(F+1)) := h4.trans (Nat.le_mul_of_pos_right _ (by omega))
    have : ((2^2 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast this) hWord
    norm_num at this; omega
  have hSmall : 3 ≤ lim.word := by omega
  have hOne : 1 ≤ lim.word := by omega
  -- the row is in the table
  have hiW : i.val*W+W ≤ W*F := by
    have := Nat.mul_le_mul_right W (show i.val+1 ≤ F from i.isLt)
    rw [Nat.succ_mul] at this; rw [Nat.mul_comm W F]; omega
  set rb := tab+i.val*W with hrb
  have hflag : ∀ q, 0 ≤ q → q < W → μ (rb+q) = if lpRowFlag S i q then 1 else 0 := by
    intro q _ hq; rw [hrb, lpTab_flag hTabH i q hq]
  have hflagL : ∀ q, 0 ≤ q → q < W → ((rb+q : ℕ) : ℤ) ∈ r := by
    intro q _ hq
    have := hTabL (i.val*W+q) (by omega) (by push_cast; omega)
    rw [hrb]; push_cast at this ⊢; convert this using 1; ring
  -- cnt calls, restated at a common bound
  have cntSpec (lo hi : ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ W) (μ0 : ℕ → ℤ) (r0 : Set ℤ)
      (hμ0 : ∀ q, lo ≤ q → q < hi → μ0 (rb+q) = μ (rb+q)) (hr0 : r ⊆ r0) :
      IMeets lim P (b+4) (dep+1) [(rb : ℤ), (comp.toNat : ℤ), lo, hi] μ0 r0 (Kc*Q)
        fun ret μ' r' => ret = (lpCount S' i lo hi : ℤ) ∧ μ' = μ0 ∧ r0 ⊆ r' :=
    (hC lim P b hInst (dep+1) rb lo hi comp (lpRowFlag S i) μ0 r0 hSpace hOne hlh (by omega)
      (fun q h1 h2 => by rw [hμ0 q h1 h2]; exact hflag q (by omega) (by omega))
      (fun q h1 h2 => hr0 (hflagL q (by omega) (by omega)))).mono
      (Nat.mul_le_mul_left _ (by omega)) (fun ret μ' r' ⟨h1, h2, h3⟩ =>
        ⟨by rw [h1, lpCnt_count S comp i lo hi hhi], h2, h3⟩)
  -- positions
  set V := scr+n with hV
  set acc := scr+n+d with hacc
  set X := scr+2*n+d with hX
  set Y := scr+3*n+d with hY
  set A := scr+4*n+d with hA
  set SW := scr+4*n+d+d*d with hSW
  have hEnd : scr+lpScratchLen d W = SW+d := by rw [hLen]; omega
  set L := lpList d W F S' T j a i with hL
  set c1 := lpCount S' i j.val (j.val+1) with hc1
  set c2 := lpCount S' i 0 j.val with hc2
  set rr := lpCount S' i (j.val+1) W with hrr
  have hLlen : L.length = c1+c2 := lpList_length d W F S' T j a i
  have hrrle : rr ≤ W-(j.val+1) := lpCount_le S' i _ _
  have hjW := j.isLt
  have hTerm := lpRowTerm_eq d W F S' T j a i
  rw [← hL, hLlen] at hTerm
  refine IMeets.of_body hb ?_
  unfold lpRowBody
  refine IEnds.setToThen (rb : ℤ) (by lp_side [hrb]) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.callToThen (cntSpec j.val (j.val+1) (by omega) (by omega) μ r (fun _ _ _ => rfl) le_rfl)
    (by lp_side []) (reads_regs _ rfl) (by omega) (by simp [Expr.cost]; omega) ?_
  rintro ret1 μ1 r1 ⟨hret1, hμ1, hr1⟩
  subst μ1
  refine IEnds.callToThen (cntSpec 0 j.val (by omega) (by omega) μ r1 (fun _ _ _ => rfl) hr1)
    (by lp_side []) (reads_regs _ rfl) (by omega) (by simp [Expr.cost]; omega) ?_
  rintro ret2 μ2 r2 ⟨hret2, hμ2, hr2⟩
  subst μ2
  refine IEnds.callToThen (cntSpec (j.val+1) W (by omega) le_rfl μ r2 (fun _ _ _ => rfl)
      (hr1.trans hr2))
    (by lp_side []) (reads_regs _ rfl) (by omega) (by simp [Expr.cost]; omega) ?_
  rintro ret3 μ3 r3 ⟨hret3, hμ3, hr3⟩
  subst μ3
  have hr03 : r ⊆ r3 := hr1.trans (hr2.trans hr3)
  have hc1le := lpCount_le S' i j.val (j.val+1)
  have hc2le := lpCount_le S' i 0 j.val
  have hrrle' := lpCount_le S' i (j.val+1) W
  refine IEnds.setToThen ((c1+c2 : ℕ) : ℤ) (by lp_side [hret1, hret2, hc1, hc2]) (reads_reg rfl)
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.ite (by lp_side [hret3, hrr]) (condReads_reg rfl rfl).1 (fun hlt => ?_) (fun hge => ?_)
    (by simp [Cond.cost, Expr.cost]; omega)
  · -- the term vanishes
    have hlt' : d < c1+c2+rr := by
      simp [Cond.Holds, Expr.val, Op.eval, frame, hret3] at hlt; exact_mod_cast hlt
    refine IEnds.set (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost]; omega) ?_
    refine ⟨0, z, by simp, by omega, hAcc, ?_, fun x _ => rfl, hr03⟩
    rw [hTerm, if_pos hlt']; simp
  · have hge' : c1+c2+rr ≤ d := by
      simp [Cond.Holds, Expr.val, Op.eval, frame, hret3, hrr] at hge
      rw [hc1, hc2]; omega
    have hLd : L.length ≤ d := by omega
    have hGm := (hG lim P b hInst (dep+1) d W F tab dst V A comp S T j a i μ r3 (by omega) hSpace
      hOne hdW ha hDst (by omega) (by omega) (by omega) hTabH (fun k h1 h2 => hr03 (hTabL k h1 h2))
      hMat (fun t ht q hq => hr03 (hMatL t ht q hq)) hCand (fun k h1 h2 => hr03 (hCandL k h1 h2))
      hLd).mono (T' := Kg*Q) (Nat.mul_le_mul_left _ hW2Q) (fun _ _ _ h => h)
    refine IEnds.callToThen hGm (by lp_side [hrb, hV, hA]) (reads_regs _ rfl) (by omega)
      (by simp [Expr.cost]; omega) ?_
    rintro ret4 μ4 r4 ⟨hLoad, hS4, hr4, hAl⟩
    have hRm := (hR lim P b hInst (dep+1) A d SW (c1+c2) (lpGatherMatrix L) μ4 r4 (by omega) hSpace
      hOne (by omega) (by omega) (by omega) hLoad hAl).mono (T' := Kr*Q)
      (Nat.mul_le_mul_left _ hd3Q) (fun _ _ _ h => h)
    refine IEnds.callToThen hRm (by lp_side [hA, hSW, hc1, hc2]) (reads_regs _ rfl) (by omega)
      (by simp [Expr.cost]; omega) ?_
    rintro ret5 μ5 r5 ⟨hret5, hS5, hr5⟩
    have hindiff : SelectorLocatorPrefixIndependent (lpGatherMatrix L) (c1+c2) ↔
        binaryIndependent L = true := by
      rw [← hLlen]; exact lpGather_independent L hLd
    -- acc is untouched so far
    have hAcc5 : BnHolds μ5 acc n z := lpBn_congr hAcc fun t ht => by
      rw [hS5 _ (by omega), hS4 _ (by unfold Outside; omega)]
    have hframe5 : ∀ x, (x < acc ∨ SW+d ≤ x) → μ5 x = μ x := fun x hx => by
      rw [hS5 _ (by omega), hS4 _ (by unfold Outside; omega)]
    have hr05 : r ⊆ r5 := hr03.trans (hr4.trans hr5)
    refine IEnds.ite (by lp_side []) (condReads_reg rfl rfl).2 (fun hok => ?_) (fun hnok => ?_)
      (by simp [Cond.cost, Expr.cost]; omega)
    · have hind : binaryIndependent L = true := by
        have : ret5 = 1 := by simpa [Cond.Holds, Expr.val, frame] using hok
        rw [hret5] at this
        by_contra hc
        rw [if_neg (fun h => hc (hindiff.mp h))] at this
        norm_num at this
      set shift := d*(W-1-j.val)-d*rr with hshift
      have hdm : d*rr ≤ d*(W-1-j.val) := Nat.mul_le_mul_left _ (by omega)
      have hdW' : d*(W-1-j.val) ≤ d*W := Nat.mul_le_mul_left _ (by omega)
      have hfit : shift+d*rr < n := by rw [hn]; unfold lpLimbs; omega
      have hsh : (d : ℤ)*((W : ℤ)-1-(j.val : ℤ))-(d : ℤ)*(rr : ℤ) = (shift : ℤ) := by
        rw [hshift, Nat.cast_sub hdm, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
          Nat.cast_sub (by omega)]
        push_cast; ring
      have hp1 : (0 : ℤ) ≤ (d : ℤ)*((W : ℤ)-1-(j.val : ℤ)) ∧
          (d : ℤ)*((W : ℤ)-1-(j.val : ℤ)) ≤ (n : ℤ) := by
        have : ((d*(W-1-j.val) : ℕ) : ℤ) = (d : ℤ)*((W : ℤ)-1-(j.val : ℤ)) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        rw [← this]; constructor <;> [positivity; (rw [hn]; unfold lpLimbs; exact_mod_cast (by omega))]
      have hp2 : (0 : ℤ) ≤ (d : ℤ)*(rr : ℤ) ∧ (d : ℤ)*(rr : ℤ) ≤ (n : ℤ) := by
        constructor
        · positivity
        · exact_mod_cast (show d*rr ≤ n by rw [hn]; unfold lpLimbs; omega)
      have hdrQ : (d+1)*(rr+1)*(n+1) ≤ Q := by
        rw [hQ, sq]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
      have hTm := (hT lim P b hInst (dep+1) d X Y n (c1+c2) rr shift μ5 r5 (by omega) hSpace hSmall
        (by omega) hfit (by omega) (by omega)).mono (T' := Kt*Q)
        (Nat.mul_le_mul_left _ hdrQ) (fun _ _ _ h => h)
      rw [hrr] at hsh hp2
      refine IEnds.callToThen hTm (by lp_side [hX, hY, hc1, hc2, hret3, hsh]) (reads_regs _ rfl)
        (by omega) (by simp [Expr.cost]; omega) ?_
      rintro ret6 μ6 r6 ⟨hXv, hS6, hr6, hXl⟩
      have hAcc6 : BnHolds μ6 acc n z := lpBn_congr hAcc5 fun t ht => hS6 _ (by omega)
      have hAm := lpAdd_imeets (d := dep+1) (dst := acc) (src := X) (len := n) (r := r6) hAddP
        (by omega) (by omega) (by unfold Apart; omega) hSpace hSmall hAcc6 hXv
        (fun k hk => hr6 (hr05 (lpBn_live hAccL k hk))) (lpBn_live hXl)
      refine IEnds.callTo hAm (by lp_side [hacc, hX]) (reads_regs _ rfl) (by omega)
        (by simp [Expr.cost, selectorLocatorScoreAddTime]; omega) ?_
      rintro ret7 μ7 r7 ⟨c, z', hret7, hc, hz', hval, hS7, hr7⟩
      refine ⟨c, z', by simp [frame, hret7], hc, hz', ?_, fun x hx => ?_, hr05.trans (hr6.trans hr7)⟩
      · rw [hval, hTerm, if_neg (by omega), hind]
      · show μ7 x = μ x; rw [hS7 x (by unfold Outside; omega), hS6 x (by omega), hframe5 x (by omega)]
    · have hnind : binaryIndependent L = false := by
        have : ret5 ≠ 1 := by simpa [Cond.Holds, Expr.val, frame] using hnok
        rw [hret5] at this
        by_contra hc
        simp only [Bool.not_eq_false] at hc
        rw [if_pos (hindiff.mpr hc)] at this
        exact this rfl
      refine IEnds.set (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost]; omega) ?_
      refine ⟨0, z, by simp, by omega, hAcc5, ?_, fun x hx => hframe5 x (by omega), hr05⟩
      rw [hTerm, if_neg (by omega), hnind]
      simp [independentScoreNumerator]


end Frontier
end APSPResearch

end

/-! ### merged from `FrontierP_Cover_LocPass_Done` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `frontierPC_locPass`: the native locator pass exists
-/

namespace APSPResearch
namespace Frontier

theorem lpMain_spec : LpMainSpec :=
  lpMain_spec_of (lpRound_spec_of lpCand_spec (lpScore_spec_of lpCand_spec
    (lpRow_spec_of lpCnt_spec lpGather_spec lpRank_spec lpTerm_spec)))

theorem frontierPC_locPass_done : type_of% @APSPResearch.Frontier.frontierPC_locPass :=
  frontierPC_locPass_of_main lpMain_spec

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierPC_locPass_done

end

/-! ### merged from `FrontierP_Cover_LocTable` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The subset table of the locator phase

`frontierPC_locTable_done : type_of% @frontierPC_locTable`.

The phase body runs `pcLayoutPre` and then calls `locMainBody` (`FrontierP_Cover_LocMain.lean`):
it zero-fills the region from the left matrix to the end of the scan scratch, writes the scan
context at `locScr`, and visits the `M`-subsets of `Fin W` in the order of
`selectorGoodLocatorRank`, writing flag row `j` at `locTab+j·W`. The same library with the act
flag set (`FrontierP_Cover_LocAct.lean`) also writes the survivor bits at `locAct`; it then fills
only from `locTab`, keeping the left matrix.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

/-! ## The library -/

/-- The 20 procedures from the main procedure (at `b`) to the determinant's row addition. -/
def locProcs (b : ℕ) : Program :=
  [locMainBody (b+1) (b+2),
   fillBody,
   selectorInitVisitSubsetsBody (b+3) (b+4),
   selectorSubsetSuffixBody,
   selectorVisitSubsetsBody (b+5) (b+6),
   locVisitBody (b+9),
   selectorSubsetStepBody (b+7) (b+8),
   selectorSubsetPivotBody,
   selectorSubsetSuffixBody,
   selectorGoodRestrictionTestBody (b+10) (b+12),
   selectorGoodRestrictionBody (b+11),
   selectorGoodRestrictionRowBody,
   selectorGoodBinaryDeterminantBody (b+13),
   selectorGoodBinaryStageBody (b+14) (b+15) (b+18),
   selectorGoodBinaryPivotBody,
   selectorGoodBinaryMaybeSwapBody (b+16),
   selectorGoodBinarySwapBody (b+17),
   copyBody,
   selectorGoodBinaryEliminateBody (b+19),
   selectorGoodBinaryRowAddBody]

/-- The code facts of `locProcs b`. -/
structure LocProcCode (P : Program) (b : ℕ) : Prop where
  main : P[b]? = some (locMainBody (b+1) (b+2))
  fill : P[b+1]? = some fillBody
  init : P[b+2]? = some (selectorInitVisitSubsetsBody (b+3) (b+4))
  suf : P[b+3]? = some selectorSubsetSuffixBody
  loop : P[b+4]? = some (selectorVisitSubsetsBody (b+5) (b+6))
  visit : P[b+5]? = some (locVisitBody (b+9))
  step : P[b+6]? = some (selectorSubsetStepBody (b+7) (b+8))
  pivot : P[b+7]? = some selectorSubsetPivotBody
  suf2 : P[b+8]? = some selectorSubsetSuffixBody
  test : P[b+9]? = some (selectorGoodRestrictionTestBody (b+10) (b+12))
  restrict : P[b+10]? = some (selectorGoodRestrictionBody (b+11))
  row : P[b+11]? = some selectorGoodRestrictionRowBody
  det : P[b+12]? = some (selectorGoodBinaryDeterminantBody (b+13))
  stage : P[b+13]? = some (selectorGoodBinaryStageBody (b+14) (b+15) (b+18))
  find : P[b+14]? = some selectorGoodBinaryPivotBody
  maybeSwap : P[b+15]? = some (selectorGoodBinaryMaybeSwapBody (b+16))
  swap : P[b+16]? = some (selectorGoodBinarySwapBody (b+17))
  copy : P[b+17]? = some copyBody
  elim : P[b+18]? = some (selectorGoodBinaryEliminateBody (b+19))
  add : P[b+19]? = some selectorGoodBinaryRowAddBody

theorem locProcCode_of {P : Program} {b : ℕ} (h : Installed P b (locProcs b)) : LocProcCode P b := by
  have c (i : ℕ) (hi : i < 20) : P[b+i]? = (locProcs b)[i]? := h i (by simpa [locProcs] using hi)
  exact
    { main := by simpa [locProcs] using c 0 (by omega)
      fill := by simpa [locProcs] using c 1 (by omega)
      init := by simpa [locProcs] using c 2 (by omega)
      suf := by simpa [locProcs] using c 3 (by omega)
      loop := by simpa [locProcs] using c 4 (by omega)
      visit := by simpa [locProcs] using c 5 (by omega)
      step := by simpa [locProcs] using c 6 (by omega)
      pivot := by simpa [locProcs] using c 7 (by omega)
      suf2 := by simpa [locProcs] using c 8 (by omega)
      test := by simpa [locProcs] using c 9 (by omega)
      restrict := by simpa [locProcs] using c 10 (by omega)
      row := by simpa [locProcs] using c 11 (by omega)
      det := by simpa [locProcs] using c 12 (by omega)
      stage := by simpa [locProcs] using c 13 (by omega)
      find := by simpa [locProcs] using c 14 (by omega)
      maybeSwap := by simpa [locProcs] using c 15 (by omega)
      swap := by simpa [locProcs] using c 16 (by omega)
      copy := by simpa [locProcs] using c 17 (by omega)
      elim := by simpa [locProcs] using c 18 (by omega)
      add := by simpa [locProcs] using c 19 (by omega) }

def LocProcCode.links {P : Program} {b : ℕ} (C : LocProcCode P b) : LocTestLinks P (b+9) :=
  { pRestrict := b+10, pRow := b+11, pDet := b+12, pStage := b+13, pFind := b+14,
    pMaybeSwap := b+15, pSwap := b+16, pCopy := b+17, pEliminate := b+18, pAdd := b+19
    hTest := C.test, hRestrict := C.restrict, hRow := C.row, hDet := C.det, hStage := C.stage,
    hFind := C.find, hMaybeSwap := C.maybeSwap, hSwap := C.swap, hCopy := C.copy,
    hEliminate := C.elim, hAdd := C.add }

/-- The main procedure's arguments from the layout registers 13..22
(`[M,W,k,A,L,cap,matBase,catBase,tabBase,scrBase]`). Without the flag the fill starts at the
left matrix; with it, at the table. -/
def locPhaseArgs (flag : Bool) : List Expr :=
  [v 13,v 14,(if flag then v 20 else v 19),
   (if flag then (((((v 14 *' v 18) +' v 18) +' k 7) +' v 13) +' v 13) +' (v 13 *' v 13)
    else ((((((v 14 *' v 14) +' (v 14 *' v 18)) +' v 18) +' k 7) +' v 13) +' v 13) +' (v 13 *' v 13)),
   v 20,v 19,v 20 +' (v 14 *' v 18),(v 20 +' (v 14 *' v 18)) +' v 18,k flag.toNat]

def locPhaseBody (flag : Bool) (b : ℕ) : Stmt :=
  .seq (pcLayoutPre (b+1)) (.call (b+6) (locPhaseArgs flag) 0)

def locPhaseLib (flag : Bool) (b : ℕ) : Program :=
  [locPhaseBody flag b] ++ pcLayoutLib ++ locProcs (b+6)

/-- The fill length. -/
def locLen (flag : Bool) (M W cap : ℕ) : ℕ :=
  (if flag then 0 else W*W)+W*cap+cap+7+M+M+M*M

set_option linter.unusedSimpArgs false in
theorem locPhaseArgs_ok {lim : Limits} {σ : State} {M W cap mat : ℕ} (flag : Bool)
    (h13 : σ.loc 13 = M) (h14 : σ.loc 14 = W) (h18 : σ.loc 18 = cap) (h19 : σ.loc 19 = mat)
    (h20 : σ.loc 20 = ((mat+W*W : ℕ) : ℤ))
    (hRoom : mat+W*W+W*cap+cap+7+M+M*M+M ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word) :
    (locPhaseArgs flag).map (·.val σ) = locMainVals M W (if flag then mat+W*W else mat)
      (locLen flag M W cap) (mat+W*W) mat (mat+W*W+W*cap) (mat+W*W+W*cap+cap) flag ∧
      ∀ e ∈ locPhaseArgs flag, e.Safe lim σ ∧ oracleNativeRegisterExpr e = true := by
  have hR : ((mat+W*W+W*cap+cap+7+M+M*M+M : ℕ) : ℤ) ≤ lim.word := by
    have := Nat.cast_le (α := ℤ) |>.mpr hRoom
    omega
  push_cast at hR
  have hWW : (0 : ℤ) ≤ (W : ℤ)*W := by positivity
  have hWc : (0 : ℤ) ≤ (W : ℤ)*cap := by positivity
  have hMM : (0 : ℤ) ≤ (M : ℤ)*M := by positivity
  have hM : (0 : ℤ) ≤ M := by positivity
  have hc : (0 : ℤ) ≤ cap := by positivity
  have hm : (0 : ℤ) ≤ mat := by positivity
  refine ⟨?_,?_⟩
  · cases flag <;>
    simp only [locPhaseArgs,locMainVals,locLen,List.map_cons,List.map_nil,Expr.val,Op.eval,
      h13,h14,h18,h19,h20,Bool.false_eq_true,↓reduceIte,Bool.toNat_false,Bool.toNat_true] <;>
    push_cast <;> simp only [List.cons.injEq,and_true,true_and] <;> ring_nf <;> trivial
  · intro e he
    cases flag <;>
    simp only [locPhaseArgs,List.mem_cons,List.not_mem_nil,or_false,Bool.false_eq_true,
      ↓reduceIte] at he <;>
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [Expr.Safe,Expr.val,Op.eval,oracleNativeRegisterExpr,Bool.and_true,
        and_true,true_and,h13,h14,h18,h19,h20,abs_le,Bool.toNat_false,Bool.toNat_true] <;>
      push_cast at * <;> omega

/-! ## Time and cells -/

theorem locVisitTime_le (m W : ℕ) (h : m ≤ W) : locVisitTime m W+60*m+135 ≤ 100000*(W+1)^3 := by
  have hD := selectorGoodBinaryDeterminantTime_le m
  have hc : (m+1)^3 ≤ (W+1)^3 := Nat.pow_le_pow_left (by omega) 3
  unfold locVisitTime selectorGoodRestrictionTestTime selectorGoodRestrictionTime
    selectorGoodRestrictionRowTime
  nlinarith [Nat.zero_le (W*W),Nat.zero_le (W*W*W),Nat.mul_le_mul h h]

theorem locCapCube_le {M K n : ℕ} (hW : M+K ≤ 11*M) (h13 : (2^M)^13 ≤ 65536*n^2) :
    (M+K).choose M*(M+K+1)^3 ≤ 2^30*n^2 := by
  have hCap : (M+K).choose M ≤ 2^(11*M) :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hW)
  have hCube : (M+K+1)^3 ≤ 1331*(8*4^M) := by
    have h1 : (M+K+1)^3 ≤ (11*(M+1))^3 := Nat.pow_le_pow_left (by omega) 3
    have h2 := pcCube_le M
    calc (M+K+1)^3 ≤ (11*(M+1))^3 := h1
      _ = 1331*(M+1)^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h2
  have hPow : 2^(11*M)*4^M = (2^M)^13 := by
    rw [show (4 : ℕ) = 2^2 by norm_num,← pow_mul,← pow_add,← pow_mul]; ring_nf
  calc (M+K).choose M*(M+K+1)^3 ≤ 2^(11*M)*(1331*(8*4^M)) := Nat.mul_le_mul hCap hCube
    _ = 10648*(2^(11*M)*4^M) := by ring
    _ = 10648*(2^M)^13 := by rw [hPow]
    _ ≤ 10648*(65536*n^2) := Nat.mul_le_mul_left _ h13
    _ ≤ 2^30*n^2 := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)

theorem locMainTime_le {M K n : ℕ} (flag : Bool) (hW : M+K ≤ 11*M) (h13 : (2^M)^13 ≤ 65536*n^2) :
    locMainTime M (M+K) (locLen flag M (M+K) ((M+K).choose M)) ≤ 2^47*n^2+400 := by
  set W := M+K with hWdef
  set cap := W.choose M with hcap
  have hcap1 : 1 ≤ cap := Nat.choose_pos (by omega)
  have hQ := locCapCube_le hW h13
  rw [← hWdef,← hcap] at hQ
  set Q := cap*(W+1)^3 with hQdef
  have hV := locVisitTime_le M W (by omega)
  have h1 : (W+1)^3 ≤ Q := Nat.le_mul_of_pos_left _ hcap1
  have h2 : W*W ≤ (W+1)^3 := by nlinarith
  have h3 : W ≤ (W+1)^3 := by nlinarith
  have h4 : cap*W ≤ Q := Nat.mul_le_mul_left _ (by nlinarith)
  have h5 : cap ≤ Q := Nat.le_mul_of_pos_right _ (by positivity)
  have h6 : M*M ≤ W*W := Nat.mul_le_mul (by omega) (by omega)
  have h7 : cap*(locVisitTime M W+60*M+135) ≤ cap*(100000*(W+1)^3) := Nat.mul_le_mul_left _ hV
  have h8 : cap*(100000*(W+1)^3) = 100000*Q := by rw [hQdef]; ring
  have hL : locLen flag M W cap ≤ 6*Q+7 := by
    unfold locLen
    have : W*cap = cap*W := Nat.mul_comm _ _
    cases flag <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega
  have hT : locMainTime M W (locLen flag M W cap) =
      13*locLen flag M W cap+(16*M+cap*(locVisitTime M W+60*M+135)+65)+200 := rfl
  rw [hT]
  omega

theorem locEnd_le {n M K L1 : ℕ} (hL : L1 ≤ n+1) (hW : M+K ≤ 11*M) (h4M : 4^M ≤ 2*n)
    (h2W : 2^(M+K) ≤ (2*n)^4) :
    18*L1+(M+K)*(M+K)+(M+K)*(M+K).choose M+(M+K).choose M+7+M+M*M+M ≤ 2^20*(n+1)^5 := by
  set W := M+K
  set C := W.choose M
  have hC : C ≤ 16*n^4 := (Nat.choose_le_two_pow _ _).trans (h2W.trans_eq (by ring))
  have hA : 2^M ≤ 2*n := (Nat.pow_le_pow_left (by norm_num) M).trans h4M
  have hM : M ≤ 2*n := (Nat.lt_two_pow_self).le.trans hA
  have hWn : W ≤ 22*n := by omega
  have hWW : W*W ≤ 484*(n*n) := by nlinarith
  have hMM : M*M ≤ 4*(n*n) := by nlinarith
  have hWC : W*C ≤ 352*n^5 := by
    calc W*C ≤ (22*n)*(16*n^4) := Nat.mul_le_mul hWn hC
      _ = 352*n^5 := by ring
  set N := n+1
  have hn1 : n ≤ N^5 := by
    have : N ≤ N^5 := Nat.le_self_pow (by norm_num) N
    omega
  have hn2 : n*n ≤ N^5 := by
    have : n*n ≤ N^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    exact this.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hn4 : n^4 ≤ N^5 :=
    (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hn5 : n^5 ≤ N^5 := Nat.pow_le_pow_left (by omega) 5
  have hN : 1 ≤ N^5 := Nat.one_le_pow _ _ (by omega)
  omega

/-! ## The phase -/

/-- The enumeration of the `M`-subsets: the visitor order. -/
def locEnum (x : OracleInst) (hp : 0 < x.p) : Fin (pcCap x hp) → Finset (Fin (pcW x hp)) :=
  fun j => (selectorGoodLocatorRank (mid x hp) (outer x hp) j).val

theorem locMW (x : OracleInst) (hp : 0 < x.p) : mid x hp ≤ pcW x hp := Nat.le_add_right _ _

/-- The phase's time constant. -/
abbrev locC : ℕ := 2^48

set_option maxHeartbeats 8000000 in
theorem locPhase_spec (flag : Bool) (base : ℕ) (P : Program)
    (hInst : Installed P base (locPhaseLib flag base))
    (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source mem : ℕ → ℤ) (live : Set ℤ) (fr ptr : ℕ)
    (hIn : InputFacts x hp lim source mem live fr)
    (hNeed : (pcCatalogNeed (foldedScratchOracleTask.pars x)).Ok lim ptr d)
    (hLeft : flag = true → LocLeft x hp ptr mem live) :
    ∃ body, P[base+0]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ),
        t ≤ cheapTime locC (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body ⟨frame (coverArgVals x hp fr ptr),mem⟩ out t
          live live' ∧
        LocTable x hp ptr out.mem live' (locEnum x hp) ∧
        (∀ i : Fin (pcCap x hp), out.mem (locAct x hp ptr+i.val) =
          locActAt flag (pcΓ x hp).1 (locMW x hp) i.val) ∧
        oracleLightDenseSpan live' (locAct x hp ptr) (pcCap x hp) ∧
        (∀ z, z < (if flag then locTab x hp ptr else pcMatBase x ptr) → out.mem z = mem z) ∧
        live ⊆ live' := by
  -- code
  obtain ⟨hI1,hIProcs⟩ := frontierP_installed_append hInst
  obtain ⟨hI2,hILay⟩ := frontierP_installed_append hI1
  have hBody : P[base+0]? = some (locPhaseBody flag base) := by simpa using hI2 0 (by simp)
  have hLay : Installed P (base+1) pcLayoutLib := by simpa using hILay
  have C : LocProcCode P (base+6) :=
    locProcCode_of (by simpa [pcLayoutLib,Nat.add_assoc] using hIProcs)
  refine ⟨_,hBody,?_⟩
  -- sizes
  have hs : 1 ≤ x.s := hIn.pre.2.1
  obtain ⟨_,hW11',_,h4M',h2W',_,h13',_⟩ := pcLayout_size x hp hn hs hIn.guard.2
  set M := mid x hp with hMdef
  set K := outer x hp with hKdef
  have hW11 : M+K ≤ 11*M := hW11'
  have h4M : 4^M ≤ 2*x.n := h4M'
  have h2W : 2^(M+K) ≤ (2*x.n)^4 := h2W'
  have h13 : (2^M)^13 ≤ 65536*x.n^2 := h13'
  have hWdef : pcW x hp = M+K := rfl
  have hCapdef : pcCap x hp = (M+K).choose M := rfl
  set W := M+K with hW
  set cap := W.choose M with hcap
  have hpn : parN (foldedScratchOracleTask.pars x) = x.n := rfl
  have hCells : ptr+2^20*(x.n+1)^5 ≤ lim.space := by
    have := hNeed.cells
    simpa [pcCatalogNeed,hpn] using this
  have hDepthN : d+20 ≤ lim.depth := by simpa [pcCatalogNeed] using hNeed.depth
  have hSpace := hIn.space
  have hL1 : Nat.log 2 x.n+1 ≤ x.n+1 := by
    have := Nat.log_le_self 2 x.n
    omega
  have hCellsLe := pcCatalogCells_le (M := M) (k := K) hL1 hW11 h4M h2W
  have hEndLe := locEnd_le (M := M) (K := K) hL1 hW11 h4M h2W
  rw [← hW,← hcap] at hCellsLe hEndLe
  set mat := pcMatBase x ptr with hmat
  have hMatEq : mat = ptr+18*(Nat.log 2 x.n+1) := rfl
  have hTabEq : pcTabBase x hp ptr = mat+W*W+1+cap := rfl
  have hScrRoom : pcScrBase x hp ptr ≤ lim.space := by
    have hScrEq : pcScrBase x hp ptr = pcTabBase x hp ptr+2^M*cap := rfl
    rw [hScrEq,hTabEq,hMatEq]
    omega
  have hRoom : mat+W*W+W*cap+cap+7+M+M*M+M ≤ lim.space := by rw [hMatEq]; omega
  have hWordBig : (2*x.n : ℤ)^132 ≤ lim.word := hIn.word
  have hTwo : (2 : ℤ) ≤ 2*x.n := by have : (1 : ℤ) ≤ x.n := by exact_mod_cast hn
                                    omega
  have hOne : (1 : ℤ) ≤ lim.word := by
    have h1 : (2 : ℤ)^132 ≤ (2*x.n : ℤ)^132 := pow_le_pow_left₀ (by norm_num) hTwo 132
    have h2 : (1 : ℤ) ≤ 2^132 := by norm_num
    omega
  have hMW : M*W ≤ W*W := Nat.mul_le_mul_right _ (by omega)
  have Y : LocLay lim M W (mat+W*W) (mat+W*W+W*cap) mat (mat+W*W+W*cap+cap) :=
    { space := hSpace, one := hOne, mW := by omega
      wW := by have : ((W : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : W ≤ lim.space)
               omega
      matTab := by omega
      tabAct := Nat.le_of_eq (by rw [Nat.mul_comm (Nat.choose W M) W])
      actCtx := le_rfl
      room := by omega }
  -- the prelude
  obtain ⟨loc',t1,live1,ht1,hT1,hRegs⟩ := pcLayoutPre_exec (d := d) hn hLay hIn
    (loc := frame (coverArgVals x hp fr ptr)) (fun _ _ => rfl) hScrRoom (by omega)
  obtain ⟨_,h13r,h14r,_,_,_,h18r,h19r,h20r,_,_⟩ := hRegs
  have h20r' : loc' 20 = ((mat+W*W : ℕ) : ℤ) := h20r
  obtain ⟨hv,hArgs⟩ := locPhaseArgs_ok (σ := ⟨loc',mem⟩) (M := M) (W := W) (cap := cap)
    (mat := mat) flag h13r h14r h18r h19r h20r' hRoom hSpace
  -- the main call
  set start := if flag then mat+W*W else mat with hstart
  set len := locLen flag M W cap with hlen
  have hSE : start+len = mat+W*W+W*cap+cap+7+M+M*M+M := by
    rw [hstart,hlen]; unfold locLen; cases flag <;> simp only [Bool.false_eq_true,↓reduceIte] <;> ring
  have hStartLe : start ≤ mat+W*W := by rw [hstart]; cases flag <;> simp
  have hA : flag = true → mat+M*W ≤ start ∧ ∀ (i : Fin M) (q : Fin W),
      mem (mat+i.val*W+q.val) = (((pcΓ x hp).1 i q).val : ℤ) := by
    intro hf
    refine ⟨by rw [hstart,hf]; simp; omega,(hLeft hf).1⟩
  have hMeets := locMain_meets (d := d+1) (μ := mem) (start := start) (len := len) (m := M) (W := W) (A := (pcΓ x hp).1) (flag := flag) Y C.main
    C.fill C.init C.suf C.loop C.step C.pivot C.suf2 C.visit C.links (by omega) hStartLe
    (by omega) (by omega) hA
  obtain ⟨body',hb',σ',c,hExec,hc,hRows,hActs,hKeep⟩ := hMeets
  rw [C.main,Option.some.injEq] at hb'
  subst hb'
  obtain ⟨final,hTm,hSpan⟩ := locMain_initialized (d := d+1) (ready := live1) (start := start) (len := len)
    (m := M) (W := W) (A := (pcΓ x hp).1) (flag := flag) Y C.fill C.init C.suf
    C.loop C.step C.pivot C.suf2 C.visit C.links (by omega) hStartLe (by omega) (by omega) hA
    (by
      cases flag
      · exact Or.inr ⟨by simp [hstart],by simp [hstart] at hSE ⊢; omega⟩
      · exact Or.inl (pcDenseSpan_mono (hLeft rfl).2 hT1.keeps))
    hExec
  have hCall := OracleNativeInitializedExec.call (lim := lim) (P := P) (d := d)
    (σ := ⟨loc',mem⟩) (x := 0) (r := live1) (args := locPhaseArgs flag)
    (fun e he => (hArgs e he).1) (fun e he => oracleNativeRegisterExpr_reads (hArgs e he).2 _ _)
    C.main (by omega) (by rw [hv]; exact hTm)
  have hCost : ((locPhaseArgs flag).map Expr.cost).sum ≤ 100 := by cases flag <;> decide
  refine ⟨_,_,final,?_,.seq hT1 hCall,⟨fun i => (selectorGoodLocatorRank M K i).property,
    fun a b hab => (selectorGoodLocatorRank M K).injective (Subtype.ext hab),?_,?_⟩,?_,?_,?_,?_⟩
  · -- clock
    have hMain := locMainTime_le (K := K) flag hW11 h13
    have hX : x.n^2 ≤ x.n^2*(Nat.log 2 x.n+1)^2 := Nat.le_mul_of_pos_right _ (by positivity)
    simp only [cheapTime,hpn] at ht1 ⊢
    have hc' : c ≤ 2^47*x.n^2+400 := hc.trans hMain
    exact pcClockClose (e := 400) (N := x.n^2) ht1 hc' hX (by norm_num [pcLayoutC, locC]; omega)
  · -- the rows
    intro i q
    have hm := selectorGoodLocatorRank_mem (Nat.le_add_right M K) i.isLt q
    change σ'.mem (mat+W*W+i.val*W+q.val) = _
    rw [hRows i.val i.isLt q.val q.isLt]
    unfold locRow
    by_cases hq : q ∈ locEnum x hp i
    · rw [if_pos hq,if_pos (hm.mp hq)]
    · rw [if_neg hq,if_neg (fun h => hq (hm.mpr h))]
  · -- the table is live
    have := pcDenseSpan_sub hSpan (base' := mat+W*W) (len' := W*cap) hStartLe (by omega)
    convert this using 1 <;> simp [hW,hcap,pcMatBase,pcRoom] <;> ring
  · intro i
    exact hActs i.val i.isLt
  · have := pcDenseSpan_sub hSpan (base' := mat+W*W+W*cap) (len' := cap) (by omega) (by omega)
    convert this using 1 <;> simp [hW,hcap,pcMatBase,pcRoom] <;> ring
  · intro z hz
    exact hKeep z hz
  · exact hT1.keeps.trans hCall.keeps

/-- (L-1) The subset table phase: the shared library with the act flag cleared. -/
def locTablePhase : LocTablePhase where
  lib := locPhaseLib false
  entry := 0
  C := locC
  need := pcCatalogNeed
  need_poly := pcCatalogNeed_poly
  spec := fun base P hInst lim d x _ hp hn source mem live fr ptr hIn _hptr hNeed _hPre => by
    obtain ⟨body,hb,out,t,live',ht,hT,hTab,-,-,hKeep,-⟩ :=
      locPhase_spec false base P hInst lim d x hp hn source mem live fr ptr hIn hNeed
        (fun h => absurd h (by decide))
    refine ⟨body,hb,out,t,live',ht,hT,⟨_,hTab⟩,fun z hz => hKeep z ?_⟩
    simp only [Bool.false_eq_true,↓reduceIte]
    rcases hz with hz | ⟨_,hz⟩
    · exact lt_of_lt_of_le hz (Nat.le_add_right _ _)
    · exact hz

theorem frontierPC_locTable_done : type_of% @APSPResearch.Frontier.frontierPC_locTable :=
  ⟨locTablePhase⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierPC_locTable_done

end

/-! ### merged from `FrontierP_Cover_LocAct` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The survivor flags of the locator phase

`frontierPC_locAct_done : type_of% @frontierPC_locAct`.

The phase runs the library of `FrontierP_Cover_LocTable.lean` with the act flag set: the fill
starts at `locTab` (keeping the left matrix `Γ.1`), the table is rewritten with the same
enumeration, and each visit additionally runs the `M`-column restriction test of `Γ.1`
(`selectorGoodRestrictionTestBody`), storing `det ≠ 0` at `locAct+j`. `locSurvivor_iff` identifies
that bit with `locSurvivor` through `binaryIndependent_correct` and
`goodRestriction_iff_retainedIndices`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

/-- The visitor's determinant bit is the survivor predicate. -/
theorem locSurvivor_iff {M K j : ℕ} (hj : j < (M+K).choose M)
    (A : Matrix (Fin M) (Fin (M+K)) (ZMod 2)) :
    locSurvivor M K A (selectorGoodLocatorRank M K ⟨j,hj⟩).val = true ↔
      (A.submatrix id (fun t : Fin M =>
        (⟨locCo (Nat.le_add_right M K) j t,locCo_lt _ j t t.isLt⟩ : Fin (M+K)))).det ≠ 0 := by
  classical
  set s := selectorGoodLocatorRank M K ⟨j,hj⟩ with hs
  let e := selectorGoodCandidateOrder s (pcVisitorPick M K j) (pcVisitorPick_mem hj)
  have hin : ∀ t, e (.inl t) ∈ s.val := fun t => (pcVisitorPick_mem hj _).mpr ⟨t,rfl⟩
  have hout : ∀ t, e (.inr t) ∉ s.val := fun t => selectorGoodOmittedSite_omitted s t
  unfold locSurvivor
  rw [binaryIndependent_correct,← goodRestriction_iff_retainedIndices s.val e hin hout A]
  simp only [goodRestriction,decide_eq_true_eq,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  have hsel : (fun t : Fin M => e (.inl t)) = (fun t : Fin M =>
      (⟨locCo (Nat.le_add_right M K) j t,locCo_lt _ j t t.isLt⟩ : Fin (M+K))) :=
    funext fun t => Fin.ext (pcVisitorPick_val t)
  rw [← hsel]
  rfl

/-- (L-3) The survivor flags: the shared library with the act flag set. -/
def locActPhase : LocActPhase where
  lib := locPhaseLib true
  entry := 0
  C := locC
  need := pcCatalogNeed
  need_poly := pcCatalogNeed_poly
  spec := fun base P hInst lim d x _ hp hn source mem live fr ptr hIn _hptr hNeed hPre => by
    obtain ⟨_,_,hLeft⟩ := hPre
    obtain ⟨body,hb,out,t,live',ht,hT,hTab,hAct,hActLive,hKeep,hLive⟩ :=
      locPhase_spec true base P hInst lim d x hp hn source mem live fr ptr hIn hNeed
        (fun _ => hLeft)
    simp only [↓reduceIte] at hKeep
    have hTabLe : pcMatBase x ptr ≤ locTab x hp ptr := Nat.le_add_right _ _
    refine ⟨body,hb,out,t,live',ht,hT,⟨locEnum x hp,hTab,⟨fun i q => ?_,?_⟩,⟨fun i => ?_,hActLive⟩⟩,
      fun z hz => hKeep z ?_⟩
    · have hI := Nat.mul_le_mul_right (pcW x hp) (Nat.succ_le_of_lt i.isLt)
      have hMW := Nat.mul_le_mul_right (pcW x hp) (locMW x hp)
      have := q.isLt
      rw [Nat.succ_mul] at hI
      rw [hKeep _ (by simp only [locTab]; omega)]
      exact hLeft.1 i q
    · exact pcDenseSpan_mono hLeft.2 hLive
    · rw [hAct i]
      have hs := locSurvivor_iff i.isLt (pcΓ x hp).1
      simp only [locActAt,locActVal,↓reduceIte]
      change _ = if locSurvivor (mid x hp) (outer x hp) (pcΓ x hp).1
        (selectorGoodLocatorRank (mid x hp) (outer x hp) ⟨i.val,i.isLt⟩).val then 1 else 0
      by_cases hd : ((pcΓ x hp).1.submatrix id (fun t : Fin (mid x hp) =>
          (⟨locCo (Nat.le_add_right (mid x hp) (outer x hp)) i.val t,
            locCo_lt _ i.val t t.isLt⟩ : Fin (mid x hp+outer x hp)))).det = 0
      · rw [if_pos hd,if_neg (fun h => hs.mp h hd)]
      · rw [if_neg hd,if_pos (hs.mpr hd)]
    · rcases hz with hz | ⟨_,hz⟩
      · exact lt_of_lt_of_le hz ((Nat.le_add_right _ _).trans hTabLe)
      · exact lt_of_lt_of_le hz hTabLe

theorem frontierPC_locAct_done : type_of% @APSPResearch.Frontier.frontierPC_locAct :=
  ⟨locActPhase⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierPC_locAct_done

end

/-! ### merged from `FrontierP_Cover_TablesProcs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Small procedures of the tables phase
-/

namespace APSPResearch
namespace Frontier

open Light

/-- `n/2` by counting. ABI `[n]`. -/
def pcHalfBody : Stmt :=
  .set 1 (k 0) ;;
  .while (v 1 +' v 1 +' k 2 <' v 0 +' k 1) (.set 1 (v 1 +' k 1)) ;;
  .set 0 (v 1)

theorem pcHalf_meets {lim : Limits} {P : Program} {d entry n : ℕ} {μ : ℕ → ℤ}
    (hEntry : P[entry]? = some pcHalfBody) (hWord : ((n+3 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [(n : ℤ)] μ (20*n+30) (fun ret out => ret = ((n/2 : ℕ) : ℤ) ∧ out = μ) := by
  obtain ⟨h,hh⟩ : ∃ h, h = n/2 := ⟨_,rfl⟩
  rw [← hh]
  have h2 : 2*h ≤ n ∧ n < 2*h+2 := by omega
  apply Meets.of_body hEntry
  unfold pcHalfBody
  push_cast at hWord
  light_set (0 : ℤ)
  let Inv (j : ℕ) (σ : State) := σ = ⟨frame (setLocal [(n : ℤ)] 1 (j : ℤ)),μ⟩
  refine Ends.next (15*h+10) ?_ (by simp [Expr.cost]; omega)
  refine (Ends.while (lim := lim) (P := P) (d := d) Inv h (fun _ => 5) (by simp [Inv]) ?_ ?_).mono
    ?_ (fun _ h => h)
  · intro j σ hj hσ
    change σ = _ at hσ
    subst σ
    have hj2 : 2*j+2 ≤ n := by omega
    refine ⟨by light_side,by simp [Cond.Holds,Expr.val,Op.eval,frame,setLocal]; omega,?_⟩
    light_set ((j+1 : ℕ) : ℤ)
    simp only [Inv,setLocal]
  · intro σ hσ
    change σ = _ at hσ
    subst σ
    refine ⟨by light_side,by simp [Cond.Holds,Expr.val,Op.eval,frame,setLocal]; omega,?_⟩
    exact Ends.setTo (h : ℤ) ⟨by simp [frame,setLocal],rfl⟩ (by light_side) (by light_time)
  · simp [Cond.cost,Expr.cost]
    omega

theorem pcHalf_initialized {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State}
    (h : Exec lim P d pcHalfBody σ σ' t) (r : Set ℤ) :
    ∃ r', OracleNativeInitializedExec lim P d pcHalfBody σ σ' t r r' :=
  oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) h
    (by intro p body hp; simp at hp) (by decide) r

/-- The six context fields of block `b`. -/
def pcTabCtxVal (tScr powers M dst rows b c : ℕ) : ℤ :=
  if c = 0 then tScr else if c = 1 then powers else if c = 2 then M else
    if c = 3 then ((dst+M*M*b : ℕ) : ℤ) else if c = 4 then 1 else rows

/-- Write the table contexts `[tScr,powers,M,dst+M·M·b,1,rows]` for `b < blocks`.
ABI `[ctx,blocks,tScr,powers,M,dst,rows]`. -/
def pcTabCtxBody : Stmt :=
  .set 7 (v 4 *' v 4) ;;
  .for 8 (v 1)
    (.store (v 0 +' k 6 *' v 8) (v 2) ;;
     .store (v 0 +' k 6 *' v 8 +' k 1) (v 3) ;;
     .store (v 0 +' k 6 *' v 8 +' k 2) (v 4) ;;
     .store (v 0 +' k 6 *' v 8 +' k 3) (v 5 +' v 7 *' v 8) ;;
     .store (v 0 +' k 6 *' v 8 +' k 4) (k 1) ;;
     .store (v 0 +' k 6 *' v 8 +' k 5) (v 6)) ;;
  .set 0 (k 0)

theorem pcTabCtx_meets {lim : Limits} {P : Program} {d entry ctx blocks tScr powers M dst rows : ℕ}
    {μ : ℕ → ℤ} (hEntry : P[entry]? = some pcTabCtxBody)
    (hCtx : ctx+6*blocks ≤ lim.space) (hDst : dst+M*M*blocks ≤ lim.space)
    (hMM : M*M ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSix : 6 ≤ lim.word) :
    Meets lim P entry d [ctx,blocks,tScr,powers,M,dst,rows] μ (100*blocks+30)
      (fun _ out => (∀ b < blocks, ∀ c < 6, out (ctx+6*b+c) = pcTabCtxVal tScr powers M dst rows b c) ∧
        ∀ z, (z < ctx ∨ ctx+6*blocks ≤ z) → out z = μ z) := by
  apply Meets.of_body hEntry
  unfold pcTabCtxBody
  have hMMw : ((M*M : ℕ) : ℤ) ≤ lim.word := by
    have := (Nat.cast_le (α := ℤ)).mpr hMM
    omega
  push_cast at hMMw
  have hMM0 : (0 : ℤ) ≤ (M : ℤ)*M := by positivity
  have hDst' := (Nat.cast_le (α := ℤ)).mpr hDst
  push_cast at hDst'
  light_set (((M*M : ℕ) : ℤ)) using Nat.cast_mul
  let I (j : ℕ) (mem : ℕ → ℤ) := (∀ b < j, ∀ c < 6, mem (ctx+6*b+c) =
      pcTabCtxVal tScr powers M dst rows b c) ∧ ∀ z, (z < ctx ∨ ctx+6*j ≤ z) → mem z = μ z
  refine Ends.next (100*blocks+20)
    (Ends.forScratch [] I blocks 80 ⟨fun _ h => absurd h (Nat.not_lt_zero _),fun _ _ => rfl⟩ ?_ ?_
      (by intros; light_side) (by simp) (by simp) (by omega) ?_) ?_
  · intro j loc mem hj hI
    obtain ⟨hOld,hFrame⟩ := hI
    have hjb : j+1 ≤ blocks := hj
    have hMj : M*M*j+M*M ≤ M*M*blocks := by
      have := Nat.mul_le_mul_left (M*M) hjb
      rw [Nat.mul_succ] at this
      exact this
    have hz := Nat.cast_le (α := ℤ) |>.mpr hMj
    push_cast at hz
    have hz0 : (0 : ℤ) ≤ (M : ℤ)*M*j := by positivity
    light_store (ctx+6*j) (tScr : ℤ) using Nat.cast_add,Nat.cast_mul
    light_store (ctx+6*j+1) (powers : ℤ) using Nat.cast_add,Nat.cast_mul
    light_store (ctx+6*j+2) (M : ℤ) using Nat.cast_add,Nat.cast_mul
    light_store (ctx+6*j+3) ((dst+M*M*j : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul
    light_store (ctx+6*j+4) (1 : ℤ) using Nat.cast_add,Nat.cast_mul
    light_store (ctx+6*j+5) (rows : ℤ) using Nat.cast_add,Nat.cast_mul
    refine ⟨fun b hb c hc => ?_,fun z hz => ?_⟩
    · by_cases hbj : b = j
      · subst hbj
        interval_cases c <;> simp [pcTabCtxVal]
      · have hb' : b < j := by omega
        simp only [Function.update_apply]
        split_ifs <;> first | omega | exact hOld b hb' c hc
    · simp only [Function.update_apply]
      split_ifs <;> first | omega | exact hFrame z (by omega)
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · simp [Expr.cost]
    omega
  · light_time

theorem pcTabCtx_initialized {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State}
    (h : Exec lim P d pcTabCtxBody σ σ' t) (r : Set ℤ) :
    ∃ r', OracleNativeInitializedExec lim P d pcTabCtxBody σ σ' t r r' :=
  oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) h
    (by intro p body hp; simp at hp) (by decide) r

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankLRestrict` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' `bank` fill: proof of `h2Q3K_iexec_restrict`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2Q3K_iexec_restrict_done : type_of% @h2Q3K_iexec_restrict :=
  @h2Q3K_iexec_restrict

end

end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

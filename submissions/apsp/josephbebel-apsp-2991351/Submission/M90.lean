import Submission.M29
import Submission.M31
import Submission.M4
import Submission.M41
import Submission.M43
import Submission.M72
import Submission.M80
import Submission.M85
import Submission.M86
import Submission.M87
import Submission.M88

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierL2_Prep` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2-bank prep: sub-skeleton of `frontierL2B_prep`

`frontierL2B_prep_done : type_of% @frontierL2B_prep` is proved here from the named parts below.
Every part is a self-contained `sorry` with a precise contract.

## Levels (all glue proved)

1. `L2BPrep` (the target) ← `L2BCore` + `frontierL2P_charge`. The core fixes the clocks as in H2:
   `time = steps = h2Clock K N g`, `wMax = h2WMax W`, `widthMax = l2WidthMax ps.pairC`.
2. `L2BCore` ← `L2BBuilder`. The builder's postcondition `L2BBuilt` is Light-level. Glue:
   `L2BBuilt.ready`, which uses `frontierL2P_transfer` (B1) for the `LowBankReady` transfer
   clause, `frontierL2P_packed` (B1) for `packed ≤ widthMax`, and `L2BTiles.tileReady` (proved,
   the analogue of `H2Built.tileReady`) for the raw heap.

## Parts

* `frontierL2P_charge` (B4-ledger, S/M): the charge for every choice of `K W N g`. It follows from
  H2's `frontierH2_C6_charge_done` (one ordinal) and `frontierL2_envelopeCharge_done`.
* `frontierL2P_packed` (B1, S): the ragged size is at most `l2WidthMax pairC pars` for `PlanGood`.
* `frontierL2P_transfer` (B1, S/M): the layout facts `L2BLayout` plus ragged values
  `l2RaggedValue` give `LowBankReady`.
* `frontierL2P_crop` (B2, S): with disjoint covering regions and `Σ caps ≤ c` per axis, the regional
  crop is absorbed by `highWalshCrop`. With the v3 conjunct of `PlanRegional`, `c = M/2`.
* `frontierL2P_cyclicSplit` (B2, M): each channel polynomial of a regionally cropped
  `lowRunRawFactors` is the sum, over the `k` cyclic starts, of the restricted reads of the
  cyclic components of its channel root. Use `frontierL2P_crop`, `lowRunChannelRoot_contract`
  and `selectorLowCyclicCroppedChannel_read`. The physical factors
  (`physicalFullFoldRunFactors … (sourceGates := true)` = `selectorLowSourceGatedRegionalFoldFactors`)
  are an instance. Together with `selectorLowGroupedPaddedTile_coeff` (with
  `inside := (· ∈ selectorLowMixedCyclicSites …)`, `raw j := selectorLowCyclicComponent …`), each
  ragged value `l2RaggedValue c` is the sum of `k` tile values. This is the B3 coefficient identity.
* `frontierL2P_levelStartup` (B4-math, M): the generalized startup lemma, see below.
* `frontierL2P_build` (code, XL): the native builder, i.e. B1 + B2 + B3 code and the clock fit.

## B4 decision: one fixed window width, plus a per-level trade-off

All channel levels use the same window width `W = ⌊(36M+24)/25⌋ ≈ 1.44M`, so B3 has a single
`hWidth : W ≤ k` and one cyclic site family. At level `a = |channel|`, the chosen axis has used at
least `a/2` letters (`selectorLowCyclicChannelAxis_used`), so `remaining ≤ M/2-a/2` and the window
cap is `remaining·W/k`. Only at the top level does the inner dimension stay below `(4^M)^{1/5}`
(`selectorLowWindowBall_witness_le`, density 0.0461 ≤ 0.047). At lower levels the startup excess
`(4^M)^{1/2}·inner^{11/10}/2^W` is up to `2^{0.046M}`, but the level has fewer channels:
`C(2M,a)` against `lowChannelCount M ≈ 2^{0.806M}`. `frontierL2P_levelStartup` states this
trade-off for every level. Numerically (log₂ per M) the left side is at most 2.2331 at the top and
the right side is 2.2461, so a margin of 0.013M absorbs the polynomial factors.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Fixed clocks and the charge (B4-ledger) -/

/-- Bound on the ragged size `2·Σ_j active j ≤ 2·endpoints·copies·width`, where
`copies = #channels·translations` and `translations ≤ pairC·(log₂ n+1)²`. -/
def l2WidthMax (pairC : ℕ) (pars : List ℕ) : ℕ :=
  2*(h2WidthMax pars*(lowChannelCount (h2Mid pars)*(pairC*(Nat.log 2 (parN pars)+1)^2)))*
    selectorLowFullFoldCutoff (h2Mid pars)

/-- (P-charge, S/M) The bank charge for every choice of the core constants. Proof plan: the single
ordinal `b = 0` of `frontierH2_C6_charge_done 1 K W N g` bounds the first two terms and the `200`;
`h2BackTime (l2WidthMax pairC) = 30·l2WidthMax+30 ≤ lowEnvelope C` for a suitable `C`
(as in `frontierL2_readout_le_done`), and `frontierL2_envelopeCharge_done` pays it. -/
theorem frontierL2P_charge (pairC K W N : ℕ) (g : List ℕ → ℕ) :
    HighProductCharge (fun pars => h2Clock K N g pars+h2RunTime (h2WMax W pars) (h2Clock K N g pars)+
      h2BackTime (l2WidthMax pairC pars)+200) := by
  sorry

/-! ## Level 1: the core (fixed clocks) -/

/-- `L2BPrep` with the clocks fixed as in H2 and without the `charge` field. -/
structure L2BCore (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  K : ℕ
  W : ℕ
  N : ℕ
  g : List ℕ → ℕ
  need : List ℕ → Need
  need_poly : PolyNeedN need
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source mem : ℕ → ℤ) (live : Set ℤ) (fr : ℕ) (plan : Plan x hp) (stop : ℕ),
    StageInput ps x hp lim source mem live fr plan stop →
    (need (foldedScratchOracleTask.pars x)).Ok lim stop d →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (rec : ℕ),
        t ≤ h2Clock K N g (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body
          ⟨frame (slabArgVals x hp fr ++ [(stop : ℤ)]),mem⟩ out t live live' ∧
        out.loc 0 = (rec : ℤ) ∧ (∀ z < stop, out.mem z = mem z) ∧
        L2BReady x hp hn source plan lim out.mem live' stop rec
          (h2WMax W (foldedScratchOracleTask.pars x)) (h2Clock K N g (foldedScratchOracleTask.pars x))
          (l2WidthMax ps.pairC (foldedScratchOracleTask.pars x))

/-- (glue) A core and the charge give the preparation. -/
def L2BCore.toPrep {ps : PlanStage} (c : L2BCore ps) : L2BPrep ps where
  lib := c.lib
  entry := c.entry
  time := h2Clock c.K c.N c.g
  wMax := h2WMax c.W
  steps := h2Clock c.K c.N c.g
  widthMax := l2WidthMax ps.pairC
  need := c.need
  need_poly := c.need_poly
  charge := frontierL2P_charge ps.pairC c.K c.W c.N c.g
  spec := c.spec

/-! ## B1: the ragged bank layout and its values -/

section Bank

variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
  (plan : Plan x hp)

/-- Number of copies `(channel,i,j)` (as in `LowBankReady`). -/
def l2Copies : ℕ :=
  selectorLowChannelCardPrefix (Fintype.card (LowRunSite (mid x hp)))
    (plan.shiftsL.length*plan.shiftsR.length) (selectorLowFullFoldCutoff (mid x hp))

/-- Number of ragged jobs `endpoints·copies`. -/
def l2Jobs : ℕ := slabWidth x hp*l2Copies x hp plan

/-- The graded copy rank of `LowBankReady`. -/
def l2Rank := selectorLowGradedCopyRank (mid x hp) (selectorLowFullFoldCutoff (mid x hp))
  plan.shiftsL.length plan.shiftsR.length

/-- Ragged length of job `j`: `width - |channel|` of its copy. -/
def l2Active (j : ℕ) : ℕ :=
  selectorLowFullFoldCutoff (mid x hp)-
    (if hi : j%l2Copies x hp plan < l2Copies x hp plan then
      ((l2Rank x hp plan).symm ⟨j%l2Copies x hp plan,hi⟩).1.val.card else 0)

/-- Size of the ragged region. -/
def l2Packed : ℕ := selectorLowRaggedPrefix (l2Active x hp plan) (l2Jobs x hp plan)

/-- The value `LowBankReady` asks at ragged slot `selectorLowRaggedTarget active j side i`: the
degree-`i` coefficient of the channel polynomial of endpoint `j/copies`, copy `j%copies`. -/
def l2Read (j : ℕ) (side : Bool) (i : ℕ) : ℤ :=
  if hj : j%l2Copies x hp plan < l2Copies x hp plan then
    if he : j/l2Copies x hp plan < slabWidth x hp then
      (lowRunChannelPolynomial side
        (if side then
          (oracleLightPhysicalLowEndpointFactors x hp hn source plan true ⟨j/l2Copies x hp plan,he⟩
            ((l2Rank x hp plan).symm ⟨j%l2Copies x hp plan,hj⟩).2.1
            ((l2Rank x hp plan).symm ⟨j%l2Copies x hp plan,hj⟩).2.2).right
        else
          (oracleLightPhysicalLowEndpointFactors x hp hn source plan true ⟨j/l2Copies x hp plan,he⟩
            ((l2Rank x hp plan).symm ⟨j%l2Copies x hp plan,hj⟩).2.1
            ((l2Rank x hp plan).symm ⟨j%l2Copies x hp plan,hj⟩).2.2).left)
        ((l2Rank x hp plan).symm ⟨j%l2Copies x hp plan,hj⟩).1.val).coeff i
    else 0
  else 0

/-- The ragged cell values: slot `c` holds `l2Read j side i` if `c` is the target of
`(j,side,i)` (unique by `selectorLowRaggedTarget_inj`), and `0` otherwise. These are the staging
targets of the tile jobs. -/
def l2RaggedValue (c : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (l2Jobs x hp plan), ∑ side : Bool, ∑ i ∈ Finset.range (l2Active x hp plan j),
    if selectorLowRaggedTarget (l2Active x hp plan) j side i = c then
      l2Read x hp hn source plan j side i else 0

/-- (B1) The layout facts that `prep` establishes: `LowBankReady` without its ragged values, plus
the header and lengths below `rec` and apart from the ragged region. -/
def L2BLayout (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ) (hdr ragged lengths rec : ℕ) : Prop :=
  let M := mid x hp
  let endpoints := slabWidth x hp
  let sites := Fintype.card (LowRunSite M)
  let width := selectorLowFullFoldCutoff M
  let translations := plan.shiftsL.length*plan.shiftsR.length
  let copies := l2Copies x hp plan
  let jobs := l2Jobs x hp plan
  let bankLen := endpoints*(copies*(2*width))
  let dense := hdr+7
  let pas := dense+bankLen+12*endpoints+copies+width
  let packed := l2Packed x hp plan
  ragged+packed ≤ lim.space ∧ lengths+jobs ≤ lim.space ∧ pas+sites+2 ≤ lim.space ∧
  Apart ragged packed dense bankLen ∧ Apart lengths jobs dense bankLen ∧
  Seg mem hdr (oracleLightLowWorkspaceHeader endpoints copies width sites translations ragged lengths) ∧
  oracleLightDenseSpan live hdr 7 ∧
  oracleLightDenseSpan live ragged packed ∧ oracleLightDenseSpan live lengths jobs ∧
  (∀ j < jobs, mem (lengths+j) = (l2Active x hp plan j : ℤ)) ∧
  hdr+7 ≤ rec ∧ lengths+jobs ≤ rec ∧ Apart ragged packed hdr 7 ∧ Apart ragged packed lengths jobs

end Bank

/-- (P-packed, B1, S) The ragged size fits `l2WidthMax`: `active j ≤ width`,
`copies = lowChannelCount M·translations` and the pair bound of `PlanGood`. -/
theorem frontierL2P_packed (pairC : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)
    (hGood : PlanGood x hp plan pairC) :
    l2Packed x hp plan ≤ l2WidthMax pairC (foldedScratchOracleTask.pars x) := by
  sorry

/-- (P-transfer, B1, S/M) A memory with the layout facts that holds `l2RaggedValue` in the ragged
region and agrees below `rec` elsewhere is `LowBankReady`. Proof: the header and lengths are
outside the ragged region; `selectorLowRaggedTarget_lt_end` + `selectorLowRaggedPrefix_mono` put
each target below `packed`; `selectorLowRaggedTarget_inj` collapses `l2RaggedValue` to `l2Read`. -/
theorem frontierL2P_transfer {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ}
    {hdr ragged lengths rec : ℕ}
    (h : L2BLayout x hp plan lim mem live hdr ragged lengths rec) :
    ∀ (mem' : ℕ → ℤ) (live' : Set ℤ), live ⊆ live' →
      (∀ z < rec, (z < ragged ∨ ragged+l2Packed x hp plan ≤ z) → mem' z = mem z) →
      (∀ c < l2Packed x hp plan, mem' (ragged+c) = l2RaggedValue x hp hn source plan c) →
      LowBankReady x hp hn source plan lim mem' live' hdr ragged lengths := by
  sorry

/-! ## Level 2: the Light-level postcondition -/

/-- Light-level form of `H2TileReady` with arbitrary width and targets: `H2Built` with the route
certificate replaced by the contribution sums. -/
def L2BTiles (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ) (lowCut hdr wMax steps width : ℕ)
    (target : ℕ → ℤ) : Prop :=
  ∃ (w V bias lower bound total : ℕ) (jobs : ℕ → SelectorTileScheduledJob w) (base stage : ℕ)
    (init : Set ℤ),
    1 < w ∧ 12 ≤ w ∧ w ≤ wMax ∧ Light.Emod.Pre lim (2^w) V bound ∧ (2^w : ℕ)^2 ≤ V ∧
    lowCut ≤ hdr ∧ hdr+6 ≤ lower ∧ lower+2^(w-1) ≤ bias ∧ bias+2^(w-1) ≤ bound ∧
    Seg mem hdr [(bias : ℤ),bound,((2^(w-1) : ℕ) : ℤ),((2^w : ℕ) : ℤ),
      ((bias+stage : ℕ) : ℤ),(width : ℤ)] ∧
    oracleLightDenseSpan live hdr 6 ∧ 81 ≤ stage ∧ (stage : ℤ)+width < (2 : ℤ)^(w-1) ∧
    (∀ z ∈ init, ((oracleWordAddress bias z : ℕ) : ℤ) ∈ live ∧
      -(2 : ℤ)^(w-1) ≤ mem (oracleWordAddress bias z) ∧ mem (oracleWordAddress bias z) < (2 : ℤ)^(w-1)) ∧
    h2Footprint jobs total base (h2Tracked stage width) ⊆ init ∧
    SelectorTileScheduledLayout jobs base total (h2Tracked stage width) ∧
    mem (bias+100) = base ∧ mem (bias+101) = total ∧
    (∀ j < total, H2VirtualPrepared (jobs j) bias mem (base+11*j)) ∧
    (∀ c < width, mem (bias+(stage+c)) = 0) ∧
    (∀ c < width, ∑ j ∈ Finset.range total, (jobs j).contribution ((stage : ℤ)+c) = target c) ∧
    (∀ c < width, -(2 : ℤ)^(w-1) ≤ target c ∧ target c < (2 : ℤ)^(w-1)) ∧
    7+(∑ j ∈ Finset.range total, selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel) ≤ steps

/-- (proved) The Light-level heap is the raw contract. -/
theorem L2BTiles.tileReady {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ}
    {lowCut hdr wMax steps width : ℕ} {target : ℕ → ℤ}
    (h : L2BTiles lim mem live lowCut hdr wMax steps width target) :
    H2TileReady lim mem live lowCut hdr wMax steps width target := by
  obtain ⟨w,V,bias,lower,bound,total,jobs,base,stage,init,hw,hw12,hwMax,hPre,hV,hLow,hHdr,hLower,
    hBound,hSeg,hSpan,hStage,hStageTop,hInit,hFoot,hLayout,hBase,hCount,hPrep,hZero,hSum,hTarget,
    hSteps⟩ := h
  have hAddr (a : ℕ) : oracleWordAddress bias (a : ℤ) = bias+a := by
    simp only [oracleWordAddress]; omega
  refine ⟨w,V,bias,lower,bound,total,jobs,base,stage,init,hw,hw12,hwMax,hPre,hV,hLow,hHdr,hLower,
    hBound,?_,hSpan,by exact_mod_cast hStage,hStageTop,hInit,hFoot,hLayout,?_,?_,?_,?_,hSum,hTarget,
    hSteps⟩
  · have h4 : ((oracleWordAddress bias (stage : ℤ) : ℕ) : ℤ) = ((bias+stage : ℕ) : ℤ) := by
      rw [hAddr]
    rw [h4]; exact hSeg
  · have := h2RawMem_nat (w := w) (bias := bias) (mem := mem) 100
    simp only [h2BaseCell]
    rw [show ((100 : ℕ) : ℤ) = 100 from rfl] at this
    rw [this,hBase]
  · have := h2RawMem_nat (w := w) (bias := bias) (mem := mem) 101
    simp only [h2CountCell]
    rw [show ((101 : ℕ) : ℤ) = 101 from rfl] at this
    rw [this,hCount]
  · intro j hj
    have := (hPrep j hj).prepared
    push_cast at this
    exact this
  · intro c hc
    have : oracleWordAddress bias ((stage : ℤ)+(c : ℤ)) = bias+(stage+c) := by
      rw [show (stage : ℤ)+(c : ℤ) = ((stage+c : ℕ) : ℤ) by push_cast; rfl,hAddr]
    rw [this,hZero c hc]

/-- (B) What the native builder leaves: the record `[hdr,ragged]` at `rec`, the zeroed ragged
region, the layout facts (B1), and at `rec+2` the Light-level tile heap whose staging targets are
the ragged values `l2RaggedValue` (B2/B3). -/
def L2BBuilt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ) (stop rec wMax steps : ℕ) : Prop :=
  ∃ (hdr ragged lengths : ℕ),
    stop ≤ hdr ∧ stop ≤ ragged ∧ ragged+l2Packed x hp plan ≤ rec ∧
    Seg mem rec [(hdr : ℤ),(ragged : ℤ)] ∧ oracleLightDenseSpan live rec 2 ∧
    (∀ c < l2Packed x hp plan, mem (ragged+c) = 0) ∧
    L2BLayout x hp plan lim mem live hdr ragged lengths rec ∧
    L2BTiles lim mem live (rec+2) (rec+2) wMax steps (l2Packed x hp plan)
      (l2RaggedValue x hp hn source plan)

/-- (proved, from B1) The builder's postcondition gives `L2BReady`. -/
theorem L2BBuilt.ready {pairC : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ}
    {stop rec wMax steps : ℕ} (hGood : PlanGood x hp plan pairC)
    (h : L2BBuilt x hp hn source plan lim mem live stop rec wMax steps) :
    L2BReady x hp hn source plan lim mem live stop rec wMax steps
      (l2WidthMax pairC (foldedScratchOracleTask.pars x)) := by
  obtain ⟨hdr,ragged,lengths,hStopHdr,hStopRag,hRagRec,hSeg,hRecLive,hZero,hLay,hTiles⟩ := h
  have hRagLive : oracleLightDenseSpan live ragged (l2Packed x hp plan) := hLay.2.2.2.2.2.2.2.1
  exact ⟨hdr,ragged,lengths,l2Packed x hp plan,l2RaggedValue x hp hn source plan,hStopHdr,hStopRag,
    hRagRec,frontierL2P_packed pairC x hp plan hGood,hSeg,hRecLive,hZero,hRagLive,
    frontierL2P_transfer hLay,hTiles.tileReady⟩

/-- (B) The builder: `L2BCore` with the Light-level postcondition `L2BBuilt`. -/
structure L2BBuilder (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  K : ℕ
  W : ℕ
  N : ℕ
  g : List ℕ → ℕ
  need : List ℕ → Need
  need_poly : PolyNeedN need
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source mem : ℕ → ℤ) (live : Set ℤ) (fr : ℕ) (plan : Plan x hp) (stop : ℕ),
    StageInput ps x hp lim source mem live fr plan stop →
    (need (foldedScratchOracleTask.pars x)).Ok lim stop d →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (rec : ℕ),
        t ≤ h2Clock K N g (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body
          ⟨frame (slabArgVals x hp fr ++ [(stop : ℤ)]),mem⟩ out t live live' ∧
        out.loc 0 = (rec : ℤ) ∧ (∀ z < stop, out.mem z = mem z) ∧
        L2BBuilt x hp hn source plan lim out.mem live' stop rec
          (h2WMax W (foldedScratchOracleTask.pars x)) (h2Clock K N g (foldedScratchOracleTask.pars x))

/-- (glue) -/
def L2BBuilder.toCore {ps : PlanStage} (B : L2BBuilder ps) : L2BCore ps where
  lib := B.lib
  entry := B.entry
  K := B.K
  W := B.W
  N := B.N
  g := B.g
  need := B.need
  need_poly := B.need_poly
  spec base P hInst lim d x _ hp hn source mem live fr plan stop hIn hOk := by
    obtain ⟨body,hBody,out,t,live',rec,ht,hExec,hRet,hKeep,hBuilt⟩ :=
      B.spec base P hInst lim d x hp hn source mem live fr plan stop hIn hOk
    exact ⟨body,hBody,out,t,live',rec,ht,hExec,hRet,hKeep,hBuilt.ready hIn.2.2.1⟩

/-! ## B2: the crop and the cyclic split (math) -/

/-- (P-crop, B2, S) With pairwise disjoint covering regions and per-axis cap sums `≤ cN`, `≤ cO`,
the regional crop is absorbed by the global half crop. For a `PlanGood` plan the left operand uses
`(capL,capR)`, the right `(capR,capL)`, and the v3 conjunct gives `cN = cO = M/2` on both. -/
theorem frontierL2P_crop {R : Type} [Zero R] {L : ℕ} {Region : Type*} [DecidableEq Region]
    (regions : Finset Region) (sites : Region → Finset (Fin L)) (capN capO : Region → ℕ) (cN cO : ℕ)
    (hDisj : ∀ r ∈ regions, ∀ s ∈ regions, r ≠ s → Disjoint (sites r) (sites s))
    (hCover : ∀ i : Fin L, ∃ r ∈ regions, i ∈ sites r)
    (hN : ∑ r ∈ regions, capN r ≤ cN) (hO : ∑ r ∈ regions, capO r ≤ cO)
    (operand : WalshOperandWords L → R) :
    highWalshCrop cN cO (walshRegionalCrop regions sites capN capO operand) =
      walshRegionalCrop regions sites capN capO operand := by
  sorry

/-- (P-cyclicSplit, B2, M) The cyclic decomposition of a regionally cropped channel polynomial.
`W` is the window width (B4 decision: `W = ⌊(36M+24)/25⌋` at every level), `opposite` the
channel's axis and `remaining = M/2 - used` its leftover budget. Proof: `frontierL2P_crop`
(with `cN = cO = M/2`) turns `raw` into a `highWalshCrop (M/2) (M/2)` read;
`lowRunChannelRoot_contract` writes the polynomial as the outer contraction of the channel root;
`selectorLowCyclicCroppedChannel_read` splits it into the `k` components. -/
theorem frontierL2P_cyclicSplit {M k W : ℕ} [NeZero k] (hW : W ≤ k) {Region : Type*}
    [DecidableEq Region] (regions : Finset Region) (sites : Region → Finset (Fin (M+k)))
    (capL capR : Region → ℕ)
    (hDisj : ∀ r ∈ regions, ∀ s ∈ regions, r ≠ s → Disjoint (sites r) (sites s))
    (hCover : ∀ i : Fin (M+k), ∃ r ∈ regions, i ∈ sites r)
    (hL : ∑ r ∈ regions, capL r ≤ M/2) (hR : ∑ r ∈ regions, capR r ≤ M/2)
    (left right : WalshOperandWords (M+k) → ℤ) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool) (side : Bool) (channel : Finset (LowRunSite M)) :
    let cropL := walshRegionalCrop regions sites capL capR left
    let cropR := walshRegionalCrop regions sites capR capL right
    let f := lowRunRawFactors (fun a b => cropL (a,b)) (fun a b => cropR (a,b))
      QL QR normalL normalR signsL signsR
    let eL := (binaryLocatorIndex M k QL).symm
    let eR := (binaryLocatorIndex M k QR).symm
    let labelsL : Fin k → Bool × Bool := fun j => (normalL j,signsL j)
    let labelsR : Fin k → Bool × Bool := fun j => (normalR j,signsR j)
    let raw : AlignedRawHalf M k → ℤ := if side then fun a => cropR (a.1 ∘ eR,a.2 ∘ eL)
      else fun a => cropL (a.1 ∘ eL,a.2 ∘ eR)
    let labels : Fin k ⊕ Fin k → Bool × Bool :=
      if side then Sum.elim labelsR labelsL else Sum.elim labelsL labelsR
    let data := lowRunChannelRoot side raw channel
    let opposite := selectorLowCyclicChannelAxis side channel
    let remaining := M/2-selectorLowChannelAxisUsed side opposite channel
    lowRunChannelPolynomial side (if side then f.right else f.left) channel =
      ∑ start : Fin k, lowWindowRestrictedMixedRead
        (fun i => i ∈ selectorLowMixedCyclicSites hW opposite start) (remaining*W/k) labels
        (selectorLowCyclicComponent (budget := remaining) hW opposite start data) := by
  sorry

/-! ## B4: the generalized startup lemma (math) -/

/-- (P-levelStartup, B4, M) Fixed window width `W = ⌊(36M+24)/25⌋` at every channel level `a`:
the level's channel count times the startup inventory `(4^M)^{1/2}·inner^{11/10}` of its
window ball (cap `rem·W/k`, with `a+2·rem ≤ M` since the chosen axis used `≥ a/2`) is at most
`#channels·2^W`. At the top level this is `selectorLowWindowStartup_savedBits` (with
`selectorLowWindowBall_witness_le`); below it, the ball exceeds `(4^M)^{1/5}` by at most
`2^{0.046M}`, but `C(2M,a)` is smaller by a larger factor. -/
theorem frontierL2P_levelStartup : ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → ∀ a < selectorLowFullFoldCutoff M,
    ∀ rem : ℕ, a+2*rem ≤ M →
      ((2*M).choose a : ℝ)*(((4 : ℝ)^M)^(1/2 : ℝ)*
        (binaryBallVolume ((36*M+24)/25) (rem*((36*M+24)/25)/(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)) : ℝ)^
          (11/10 : ℝ)) ≤
      (lowChannelCount M : ℝ)*(2 : ℝ)^((36*M+24)/25) := by
  sorry

/-! ## B: the native builder (code) -/

/-- (P-build, XL) The native builder. Recommended internal split, mirroring H2's C5B/C5P:
* body `plan ; write ; finish ; fill ; return rec`. Reuse `h2ImageWriteBody`
  (`frontierH2C5P_write`), `h2FinishBody` (`frontierH2C5B_finish`) on the tile header at `rec+2`,
  and `fillBody` on `[ragged,ragged+packed)`;
* `plan`: B1 code (`oracleLightLowWorkspaceHeader_ends`, the lengths array `l2Active`, the
  layout of `L2BLayout`); B2 code (cyclic component roots, cf. `SelectorLowCyclicComponentRootBank`,
  `SelectorLowCyclicComponentGroupEntry`); B3 code (degree selectors `selectorLowGroupedDegreeSelector`,
  stored panels `selectorLowGroupedDegreeStored`, tile jobs in relocated form
  `H2VirtualPrepared`); the coefficient identity is `frontierL2P_cyclicSplit` +
  `selectorLowGroupedPaddedTile_coeff`; word bounds from
  `physicalFullFoldRunFactors_channel_abs_le`;
* clock: on `h2Regular` parameters the work is `≤ K·(h2Env+1)` via `frontierH2C5B_prodClock`
  (rows = coefficient requests, incidence rate `ψ < reads`), `frontierL2P_levelStartup` and
  `selectorLowCyclicComponentScheduleCharge_le`. -/
theorem frontierL2P_build (ps : PlanStage) : Nonempty (L2BBuilder ps) := by
  sorry

/-! ## Composition -/

theorem frontierL2B_prep_done : type_of% @frontierL2B_prep := fun ps =>
  let ⟨B⟩ := frontierL2P_build ps
  ⟨B.toCore.toPrep⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2B_prep_done
#print axioms APSPResearch.Frontier.L2BTiles.tileReady

end

/-! ### merged from `FrontierH1` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true


/-!
# H1: the high slab stage from a shift-pair pass

The high stage is

```
emit [v 0, …, v 13] at stop          -- the 14-word pass context, ctx := stop
call sweep [stop, #L*#R, hi]         -- oracleLightHighNativeShiftSweepBody over the pass
```

The incoming high slab is already zero (`HighStage.spec` assumes it), so no zeroing pass is run:
the clock is `O(1) + Σ_{b < pairs} (13 + passTime b)`, charged by `pass.charge` plus Q.

The proof is generic in the extra plan premise of the pass (`PairPassGen`), so it covers both the
skeleton's `PairPass` (no premise; `frontier_highStage_of_pairPass_done`) and H2's
`PairPassFixed` (region bound; `frontier_highStage_of_pairPassFixed`). The prefix-sum premise of
`PairPassFixed` is threaded through the sweep invariant `h1Pre`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

/-! ## Generic program lemmas -/

theorem h1_emit_loc {lim : Limits} {P : Program} {d a : ℕ} :
    ∀ {off : ℕ} {es : List Expr} {σ σ' : State} {t : ℕ},
      Exec lim P d (selectorArenaEmit (v a) off es) σ σ' t → σ'.loc = Function.update σ.loc 0 0
  | off, [], σ, σ', t, h => by
    simp only [selectorArenaEmit] at h
    cases h
    simp [Expr.val]
  | off, e::es, σ, σ', t, h => by
    simp only [selectorArenaEmit] at h
    cases h with
    | seq h₁ h₂ =>
      cases h₁
      have h := h1_emit_loc h₂
      exact h

theorem h1_emit_initialized {lim : Limits} {P : Program} {d a : ℕ} {es : List Expr} :
    ∀ {t start : ℕ} {σ σ' : State} {r : Set ℤ},
    Exec lim P d (selectorArenaEmit (v a) start es) σ σ' t →
    (∀ e ∈ es, oracleNativeRegisterExpr e = true) →
    ∃ r', OracleNativeInitializedExec lim P d (selectorArenaEmit (v a) start es) σ σ' t r r' ∧
      oracleLightDenseSpan r' (σ.loc a+start) es.length := by
  induction es with
  | nil =>
    intro t start σ σ' r h _
    simp only [selectorArenaEmit] at h ⊢
    cases h with
    | set hs => exact ⟨r,.set hs trivial,by intro i hi he; simp at he; omega⟩
  | cons e es ih =>
    intro t start σ σ' r h hTerms
    simp only [selectorArenaEmit] at h ⊢
    cases h with
    | seq hStore hTail =>
      cases hStore with
      | store ha he hAddr =>
        obtain ⟨r',hTail',hSpan⟩ := ih (r := insert (σ.loc a+start) r) hTail
          (fun f hf => hTerms f (List.mem_cons_of_mem _ hf))
        have hRead : OracleNativeExpressionReads σ r e := by
          have ht := hTerms e List.mem_cons_self
          clear hTerms he hTail hTail' hSpan ih
          induction e <;> simp_all [oracleNativeRegisterExpr,OracleNativeExpressionReads]
        refine ⟨r',.seq (.store ha he hAddr ⟨trivial,trivial⟩ hRead) hTail',?_⟩
        intro i hi hEnd
        by_cases hZero : i = 0
        · subst i
          apply hTail'.keeps
          simp
        · have h := hSpan (i-1) (by omega) (by simp at hEnd; omega)
          convert h using 1
          simp
          omega

/-- Existence and clock of the native shift sweep, built pass by pass. -/
theorem h1_sweep_exists {lim : Limits} {P : Program} {d pPass ctx passes hi : ℕ} {μ : ℕ → ℤ}
    (Ready : ℕ → (ℕ → ℤ) → Prop) (fuel : ℕ → ℕ)
    (hDepth : d < lim.depth) (hWord : (passes : ℤ) ≤ lim.word) (hOne : (1 : ℤ) ≤ lim.word)
    (hReady : Ready 0 μ)
    (hStep : ∀ j < passes, ∀ mem, Ready j mem → ∃ body after work, P[pPass]? = some body ∧
      Exec lim P (d+1) body ⟨frame [(ctx : ℤ),(j : ℤ),(hi : ℤ)],mem⟩ after work ∧ work ≤ fuel j ∧
      Ready (j+1) after.mem) :
    ∃ out t, Exec lim P d (oracleLightHighNativeShiftSweepBody pPass)
      ⟨frame [(ctx : ℤ),(passes : ℤ),(hi : ℤ)],μ⟩ out t ∧
      t ≤ 6+∑ j ∈ Finset.range passes, (13+fuel j) := by
  let F (j : ℕ) := ∑ b ∈ Finset.range j, (13+fuel b)
  have loop : ∀ m j (σ : State), j+m = passes → σ.loc 0 = ctx → σ.loc 1 = passes →
      σ.loc 2 = hi → σ.loc 3 = j → Ready j σ.mem →
      ∃ σ' t, Exec lim P d (.while (v 3 <' v 1) (.call pPass [v 0,v 3,v 2] 4 ;; .set 3 (v 3 +' k 1)))
        σ σ' t ∧ t+F j ≤ 4+F passes := by
    intro m
    induction m with
    | zero =>
      intro j σ hj h0 h1 h2 h3 hR
      have hjp : j = passes := by omega
      subst hjp
      refine ⟨σ,_,.whileFalse ⟨trivial,trivial⟩ ?_,?_⟩
      · simp [Cond.Holds,Expr.val,h1,h3]
      · simp [Cond.cost,Expr.cost]
    | succ m ih =>
      intro j σ hj h0 h1 h2 h3 hR
      obtain ⟨body,after,work,hP,hRun,hFuel,hNext⟩ := hStep j (by omega) σ.mem hR
      have hArgs : ([v 0,v 3,v 2].map (·.val σ)) = [(ctx : ℤ),(j : ℤ),(hi : ℤ)] := by
        simp [Expr.val,h0,h2,h3]
      let σc : State := ⟨Function.update σ.loc 4 (after.loc 0),after.mem⟩
      have hCall : Exec lim P d (.call pPass [v 0,v 3,v 2] 4) σ σc
          (([v 0,v 3,v 2].map Expr.cost).sum+2+work) :=
        .call (by simp [Expr.Safe]) hP hDepth (by rw [hArgs]; exact hRun)
      have hc3 : σc.loc 3 = j := by simp [σc,Function.update_of_ne,h3]
      have hSafe : (v 3 +' k 1).Safe lim σc := by
        refine ⟨trivial,?_,?_⟩
        · change ((1 : ℕ) : ℤ) ≤ lim.word
          simpa using hOne
        · change |σc.loc 3+((1 : ℕ) : ℤ)| ≤ lim.word
          rw [hc3,abs_of_nonneg (by positivity)]
          push_cast
          omega
      obtain ⟨σ',t',hRest,ht'⟩ := ih (j+1)
        {σc with loc := Function.update σc.loc 3 ((v 3 +' k 1).val σc)} (by omega)
        (by simp [σc,Function.update_of_ne,h0]) (by simp [σc,Function.update_of_ne,h1])
        (by simp [σc,Function.update_of_ne,h2]) (by simp [Expr.val,Op.eval,hc3]) hNext
      refine ⟨σ',_,.whileTrue ⟨trivial,trivial⟩ ?_ (.seq hCall (.set hSafe)) hRest,?_⟩
      · simp [Cond.Holds,Expr.val,h1,h3]
        omega
      · have hAdd : F (j+1) = F j+(13+fuel j) := Finset.sum_range_succ _ _
        simp only [Cond.cost,Expr.cost,List.map,List.sum_cons,List.sum_nil] at ht' ⊢
        omega
  unfold oracleLightHighNativeShiftSweepBody
  let σ0 : State := ⟨frame [(ctx : ℤ),(passes : ℤ),(hi : ℤ)],μ⟩
  have h0w : (0 : ℤ) ≤ lim.word := by omega
  obtain ⟨σ',t,hRun,ht⟩ := loop passes 0
    {σ0 with loc := Function.update σ0.loc 3 ((k 0).val σ0)} (by omega)
    (by simp [σ0,frame,Function.update_of_ne]) (by simp [σ0,frame,Function.update_of_ne])
    (by simp [σ0,frame,Function.update_of_ne]) (by simp [Expr.val]) hReady
  refine ⟨σ',_,.seq (.set (by simpa [Expr.Safe] using h0w)) hRun,?_⟩
  have hF : F 0 = 0 := by simp [F]
  have hFp : F passes = ∑ j ∈ Finset.range passes, (13+fuel j) := rfl
  simp only [Expr.cost] at ht ⊢
  omega

/-! ## Stage input transport -/

theorem h1_layout (x : OracleInst) (hp : 0 < x.p) (fr : ℕ) :
    hiBase x hp fr+slabWidth x hp+Nat.size x.s+8 = freeBase x hp fr ∧
      loBase x fr+slabWidth x hp = hiBase x hp fr ∧
      hiBase x hp fr+slabWidth x hp = powersBase x hp fr := by
  refine ⟨?_,?_,?_⟩ <;> simp only [freeBase,descBase,powersBase,hiBase] <;> ring

theorem h1_stageInput_transport {ps : PlanStage} {x : OracleInst} {hp : 0 < x.p} {lim : Limits}
    {source mem mem' : ℕ → ℤ} {live live' : Set ℤ} {fr : ℕ} {plan : Plan x hp} {stop : ℕ}
    (h : StageInput ps x hp lim source mem live fr plan stop)
    (hMem : ∀ z < stop, Outside (hiBase x hp fr) (slabWidth x hp) z → mem' z = mem z)
    (hLive : live ⊆ live') : StageInput ps x hp lim source mem' live' fr plan stop := by
  obtain ⟨hI,hPlan,hGood,hFree⟩ := h
  obtain ⟨hL1,hL2,hL3⟩ := h1_layout x hp fr
  have hSpan {b n : ℤ} (hs : oracleLightDenseSpan live b n) : oracleLightDenseSpan live' b n :=
    fun i h1 h2 => hLive (hs i h1 h2)
  refine ⟨⟨hI.pre,hI.guard,hI.input_live.trans hLive,?_,hI.word,hI.space,?_,hSpan hI.powers_live,
    hSpan hI.desc_live,hSpan hI.hi_live⟩,?_,hGood,hFree⟩
  · intro b hb
    have hb' : b < loBase x fr := hb
    rw [hMem b (by omega) (Or.inl (by omega))]
    exact hI.kept b hb
  · intro i hi
    have hi' : i < Nat.size x.s := by simpa using hi
    rw [hMem _ (by omega) (Or.inr (by omega))]
    exact hI.powers i hi
  · obtain ⟨lp,rp,rc,rg,hHdr,hLeft,hRight,hReg,hRegSeg,h6,h7,h8,h9,hSp⟩ := hPlan
    have hOut {z : ℕ} (h1 : freeBase x hp fr ≤ z) (h2 : z < stop) : mem' z = mem z :=
      hMem z h2 (Or.inr (by omega))
    refine ⟨lp,rp,rc,rg,?_,?_,?_,hReg,?_,h6,h7,h8,h9,hSpan hSp⟩
    · intro i hi
      have : i < 6 := by simpa using hi
      rw [hOut (by omega) (by omega)]
      exact hHdr i hi
    · intro i
      have := i.isLt
      rw [hOut (by omega) (by omega)]
      exact hLeft i
    · intro i
      have := i.isLt
      rw [hOut (by omega) (by omega)]
      exact hRight i
    · intro r hr i hi
      have : i < 3 := by simpa using hi
      rw [hOut (by omega) (by omega)]
      exact hRegSeg r hr i hi

/-! ## Arithmetic facts -/

theorem h1_pairs_le (x : OracleInst) (hp : 0 < x.p) (hn : 0 < x.n) (plan : Plan x hp)
    (hGuard : oracleLightPhysicalTrialFits 4 x.n x.s x.p)
    (hL : plan.shiftsL.length ≤ 2^mid x hp) (hR : plan.shiftsR.length ≤ 2^mid x hp) :
    plan.shiftsL.length*plan.shiftsR.length ≤ 2*x.n := by
  have hMid : 3*mid x hp ≤ Nat.log 2 x.n+1 := oracleLightPhysicalTrialFits_middle le_rfl hGuard
  calc _ ≤ 2^mid x hp*2^mid x hp := Nat.mul_le_mul hL hR
    _ = 2^(2*mid x hp) := by rw [← pow_add]; ring_nf
    _ ≤ 2^(Nat.log 2 x.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 2*2^(Nat.log 2 x.n) := by rw [pow_succ]; ring
    _ ≤ 2*x.n := Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hn.ne')

theorem h1_cell_lt {len R : ℕ} (q : Fin len) (r : Fin R) : q.val*R+r.val < len*R := calc
  q.val*R+r.val < q.val*R+R := Nat.add_lt_add_left r.isLt _
  _ = (q.val+1)*R := by rw [Nat.succ_mul]
  _ ≤ len*R := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt q.isLt)

theorem h1_sum_pairTerm (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (q : Fin x.len) (r : Fin (runs x hp)) :
    ∑ b ∈ Finset.range (plan.shiftsL.length*plan.shiftsR.length),
      pairTerm x hp hn source plan b q r = highValue x hp hn source plan q r := by
  rw [← Fin.sum_univ_eq_sum_range]
  have hT : ∀ b : Fin (plan.shiftsL.length*plan.shiftsR.length),
      pairTerm x hp hn source plan b.val q r =
        highTerm x hp hn source plan q (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2 r := by
    intro b
    simp [pairTerm,b.isLt]
  rw [Finset.sum_congr rfl (fun b _ => hT b)]
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun p => highTerm x hp hn source plan q p.1 p.2 r)]
  unfold highValue highTerm
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]

/-! ## The program -/

/-- The 14 context words `[v 0, …, v 13]`. -/
def h1Ctx : List Expr := (List.range 14).map v

/-- Write the pass context at `stop` (register 13) and sweep all shift pairs. The pair count
`#L*#R` is read from the stored plan header at the free cursor (register 12). -/
def h1StageBody (pSweep : ℕ) : Stmt :=
  selectorArenaEmit (v 13) 0 h1Ctx ;;
  .call pSweep [v 13,M (v 12) *' M (v 12 +' k 1),v 10] 0

/-- Stage body at `base`, the sweep at `base+1`, the pass library from `base+2`. -/
def h1Lib (pEntry : ℕ) (passLib : ℕ → Program) (base : ℕ) : Program :=
  [h1StageBody (base+1),oracleLightHighNativeShiftSweepBody (base+2+pEntry)] ++ passLib (base+2)

def h1Time (ps : PlanStage) (passTime : List ℕ → ℕ → ℕ) (pars : List ℕ) : ℕ :=
  100+∑ b ∈ Finset.range (ps.pairC*(Nat.log 2 (parN pars)+1)^2), (passTime pars b+100)

def h1Need (need : List ℕ → Need) (pars : List ℕ) : Need :=
  { word := (need pars).word, cells := 14+(need pars).cells, depth := (need pars).depth+2 }

theorem h1Need_poly {need : List ℕ → Need} (h : PolyNeedN need) : PolyNeedN (h1Need need) := by
  obtain ⟨s,k,h⟩ := h
  refine ⟨s+4,k,fun pars => ?_⟩
  have hb : 1 ≤ polyBound s k pars := one_le_polyBound s k pars
  have hdouble : polyBound (s+4) k pars = 16*polyBound s k pars := by
    rw [Nat.add_comm s 4,← polyBound_mul s 4 k pars]; norm_num
  obtain ⟨a1,a2,a3⟩ := h pars
  rw [hdouble]
  refine ⟨?_,?_,?_⟩ <;> simp only [h1Need] <;> omega

theorem h1_charge (ps : PlanStage) (passTime : List ℕ → ℕ → ℕ)
    (h : HighProductCharge (fun pars =>
      ∑ b ∈ Finset.range (ps.pairC*(Nat.log 2 (parN pars)+1)^2), (passTime pars b+100))) :
    HighProductCharge (h1Time ps passTime) :=
  ((frontier_cheapCharge_done 100).add h).mono (fun pars => by
    have : 100 ≤ cheapTime 100 pars := by
      unfold cheapTime
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    unfold h1Time
    omega)

/-! ## The sweep invariant and one pass -/

/-- Before pass `j`: memory below `stop+14` outside the high slab is as after the context
write (`mem1`), and the slab holds the prefix sum over the ordinals `< j`. -/
def h1Pre (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (fr stop : ℕ) (mem1 : ℕ → ℤ) (j : ℕ) (m : ℕ → ℤ) : Prop :=
  (∀ z < stop+14, Outside (hiBase x hp fr) (slabWidth x hp) z → m z = mem1 z) ∧
  ∀ (q : Fin x.len) (r : Fin (runs x hp)), m (hiBase x hp fr+q.val*runs x hp+r.val) =
    ∑ b' ∈ Finset.range j, pairTerm x hp hn source plan b' q r

theorem h1_passAt {ps : PlanStage} (pass : PairPass ps) {base : ℕ} {P : Program}
    (hPassInst : Installed P (base+2) (pass.lib (base+2)))
    {lim : Limits} {d : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source mem mem1 : ℕ → ℤ} {live r1 : Set ℤ} {fr : ℕ} {plan : Plan x hp} {stop : ℕ}
    (hIn : StageInput ps x hp lim source mem live fr plan stop)
    (hMem1 : ∀ z < stop, mem1 z = mem z)
    (hSeg1 : Seg mem1 stop (passContext x hp fr stop))
    (hSpan1 : oracleLightDenseSpan r1 stop 14) (hr1 : live ⊆ r1)
    (hNeed : (pass.need (foldedScratchOracleTask.pars x)).Ok lim (stop+14) (d+2))
    (j : ℕ) (hj : j < plan.shiftsL.length*plan.shiftsR.length) (m : ℕ → ℤ) (l : Set ℤ)
    (hPre : h1Pre x hp hn source plan fr stop mem1 j m) (hl : r1 ⊆ l) :
    ∃ body, P[base+2+pass.entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ),
        t ≤ pass.passTime (foldedScratchOracleTask.pars x) j ∧
        OracleNativeInitializedExec lim P (d+2) body
          ⟨frame [(stop : ℤ),(j : ℤ),(hiBase x hp fr : ℤ)],m⟩ out t l live' ∧
        h1Pre x hp hn source plan fr stop mem1 (j+1) out.mem := by
  obtain ⟨hF,hP⟩ := hPre
  obtain ⟨hL1,hL2,hL3⟩ := h1_layout x hp fr
  have hFree := hIn.2.2.2
  have hIn' : StageInput ps x hp lim source m l fr plan stop :=
    h1_stageInput_transport hIn (fun z hz hO => (hF z (by omega) hO).trans (hMem1 z hz))
      (hr1.trans hl)
  have hSegCtx : Seg m stop (passContext x hp fr stop) := by
    intro i hi
    have hi' : i < 14 := by simpa [passContext,slabArgVals,foldedScratchOracleTask] using hi
    rw [hF (stop+i) (by omega) (Or.inr (by omega))]
    exact hSeg1 i hi
  obtain ⟨body,hBody,out,t,live',ht,hExec,hFr,hVal⟩ :=
    pass.spec (base+2) P hPassInst lim (d+2) x hp hn source m l fr plan stop stop j hj hIn' hP le_rfl
      hSegCtx (fun i a b => hl (hSpan1 i a b)) (fun i a b => hl (hr1 (hIn.1.hi_live i a b))) hNeed
  refine ⟨body,hBody,out,t,live',ht,hExec,?_,?_⟩
  · intro z hz hO
    exact (hFr z hz hO).trans (hF z hz hO)
  · intro q r
    rw [hVal q r]
    exact pairTerm_prefix_succ x hp hn source plan j hj q r _ (hP q r)

/-! ## The stage -/

theorem h1_spec {ps : PlanStage} (pass : PairPass ps) :
    ∀ (base : ℕ) (P : Program), Installed P base (h1Lib pass.entry pass.lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source mem : ℕ → ℤ) (live : Set ℤ) (fr : ℕ) (plan : Plan x hp) (stop : ℕ),
    StageInput ps x hp lim source mem live fr plan stop →
    Seg mem (hiBase x hp fr) (List.replicate (slabWidth x hp) 0) →
    (h1Need pass.need (foldedScratchOracleTask.pars x)).Ok lim stop d →
    ∃ body, P[base+0]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ),
        t ≤ h1Time ps pass.passTime (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body
          ⟨frame (slabArgVals x hp fr ++ [(stop : ℤ)]),mem⟩ out t live live' ∧
        (∀ z < stop, Outside (hiBase x hp fr) (slabWidth x hp) z → out.mem z = mem z) ∧
        ∀ q r, out.mem (hiBase x hp fr+q.val*runs x hp+r.val) =
          highValue x hp hn source plan q r := by
  intro base P hInst lim d x _ hp hn source mem live fr plan stop hIn hZero hNeed
  -- installation
  have hStageCode : P[base+0]? = some (h1StageBody (base+1)) := by
    have h := hInst 0 (by simp [h1Lib])
    simpa [h1Lib] using h
  have hSweepCode : P[base+1]? = some (oracleLightHighNativeShiftSweepBody (base+2+pass.entry)) := by
    have h := hInst 1 (by simp [h1Lib])
    simpa [h1Lib] using h
  have hPassInst : Installed P (base+2) (pass.lib (base+2)) := by
    intro i hi
    have h := hInst (i+2) (by simp [h1Lib]; omega)
    rw [show base+(i+2) = base+2+i by omega] at h
    simpa [h1Lib] using h
  -- facts from the input
  obtain ⟨hI,hPlan,hGood,hFree⟩ := id hIn
  obtain ⟨hL,hR,hPairsC,_⟩ := hGood
  obtain ⟨lp,rp,rc,rg,hHdr,-,-,-,-,h6,h7,h8,h9,hSpP⟩ := hPlan
  obtain ⟨hL1,hL2,hL3⟩ := h1_layout x hp fr
  have hNc : stop+(14+(pass.need (foldedScratchOracleTask.pars x)).cells) ≤ lim.space := hNeed.cells
  have hNd : d+((pass.need (foldedScratchOracleTask.pars x)).depth+2) ≤ lim.depth := hNeed.depth
  have hNs : (lim.space : ℤ) ≤ lim.word := hNeed.space
  have hPassNeed : (pass.need (foldedScratchOracleTask.pars x)).Ok lim (stop+14) (d+2) :=
    hNeed.mono le_rfl (by simp only [h1Need]; omega) (by simp only [h1Need]; omega)
  -- word facts
  have hPairs2 := h1_pairs_le x hp hn plan hI.guard.2 hL hR
  have h2n : (2*x.n : ℕ) ≤ (2*x.n)^132 := Nat.le_self_pow (by norm_num) _
  have hWordN := hI.word
  have hPW : ((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℤ) ≤ lim.word := by
    have : ((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℤ) ≤ (((2*x.n)^132 : ℕ) : ℤ) := by
      exact_mod_cast hPairs2.trans h2n
    push_cast at this ⊢
    linarith
  have hOne : (1 : ℤ) ≤ lim.word := by
    have : ((1 : ℕ) : ℤ) ≤ (((2*x.n)^132 : ℕ) : ℤ) := by
      exact_mod_cast (show 1 ≤ 2*x.n by omega).trans h2n
    push_cast at this ⊢
    linarith
  -- the context write
  have hLen : (slabArgVals x hp fr ++ [(stop : ℤ)]).length = 14 := by
    simp [slabArgVals,foldedScratchOracleTask]
  have hLoc13 : frame (slabArgVals x hp fr ++ [(stop : ℤ)]) 13 = (stop : ℤ) := by
    simp [frame,slabArgVals,foldedScratchOracleTask]
  have hLoc12 : frame (slabArgVals x hp fr ++ [(stop : ℤ)]) 12 = (freeBase x hp fr : ℤ) := by
    simp [frame,slabArgVals,foldedScratchOracleTask]
  have hLoc10 : frame (slabArgVals x hp fr ++ [(stop : ℤ)]) 10 = (hiBase x hp fr : ℤ) := by
    simp [frame,slabArgVals,foldedScratchOracleTask]
  have hEnds := selectorArenaEmit_ends (P := P) (d := d) (slabArgVals x hp fr ++ [(stop : ℤ)])
    (v 13) stop 0 h1Ctx (slabArgVals x hp fr ++ [(stop : ℤ)]) mem (by rw [hLen]; rfl)
    (by simp [h1Ctx]; omega) hNs (fun m => ⟨trivial,hLoc13⟩) (by
      intro i hi m
      have hi' : i < 14 := by simpa [h1Ctx] using hi
      simp only [h1Ctx,List.getElem_map,List.getElem_range]
      refine ⟨trivial,?_⟩
      change List.getD _ i 0 = _
      rw [List.getD_eq_getElem _ _ (by omega)]
      rfl)
  obtain ⟨σ1,c1,hE1,hc1,hSeg1,hSame1⟩ := hEnds
  obtain ⟨r1,hI1,hSpan1⟩ := h1_emit_initialized (r := live) hE1
    (by simp [h1Ctx,oracleNativeRegisterExpr])
  have hr1 : live ⊆ r1 := hI1.keeps
  have hσ1 := h1_emit_loc hE1
  have hc1' : c1 ≤ 72 := hc1.trans (by rfl)
  have hSpan1' : oracleLightDenseSpan r1 stop 14 := by
    intro i a b
    have h := hSpan1 i a (by simpa [h1Ctx] using b)
    change frame (slabArgVals x hp fr ++ [(stop : ℤ)]) 13+((0 : ℕ) : ℤ)+i ∈ r1 at h
    rw [hLoc13] at h
    simpa using h
  have hMem1 : ∀ z < stop, σ1.mem z = mem z := fun z hz => hSame1 z (Or.inl hz)
  have hSeg1' : Seg σ1.mem stop (passContext x hp fr stop) := by
    intro i hi
    have h := hSeg1 i hi
    rw [Nat.add_zero] at h
    exact h
  have hHdr0 : mem (freeBase x hp fr) = (plan.shiftsL.length : ℤ) := by
    have h := hHdr 0 (by simp)
    simpa using h
  have hHdr1 : mem (freeBase x hp fr+1) = (plan.shiftsR.length : ℤ) := by
    have h := hHdr 1 (by simp)
    simpa using h
  have hW : slabWidth x hp = x.len*runs x hp := rfl
  have hPre0 : h1Pre x hp hn source plan fr stop σ1.mem 0 σ1.mem := by
    refine ⟨fun _ _ _ => rfl,fun q r => ?_⟩
    have hlt := h1_cell_lt q r
    rw [Finset.sum_range_zero,Nat.add_assoc,hMem1 _ (by omega)]
    have h := hZero (q.val*runs x hp+r.val) (by simpa [hW] using hlt)
    simpa using h
  -- the sweep run
  obtain ⟨out,t2,hSw,ht2⟩ := h1_sweep_exists (P := P) (d := d+1) (pPass := base+2+pass.entry)
    (ctx := stop) (passes := plan.shiftsL.length*plan.shiftsR.length) (hi := hiBase x hp fr)
    (μ := σ1.mem) (h1Pre x hp hn source plan fr stop σ1.mem)
    (pass.passTime (foldedScratchOracleTask.pars x)) (by omega) hPW hOne hPre0 (by
      intro j hj m hm
      obtain ⟨body,hB,o,t,l',ht,hE,hN⟩ := h1_passAt pass hPassInst hIn hMem1 hSeg1' hSpan1' hr1
        hPassNeed j hj m r1 hm subset_rfl
      exact ⟨body,o,t,hB,hE.exec,ht,hN⟩)
  have hSwInit : ∃ ready, OracleNativeInitializedExec lim P (d+1)
      (oracleLightHighNativeShiftSweepBody (base+2+pass.entry))
      ⟨frame [(stop : ℤ),((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℤ),(hiBase x hp fr : ℤ)],
        σ1.mem⟩ out t2 r1 ready ∧
      h1Pre x hp hn source plan fr stop σ1.mem (plan.shiftsL.length*plan.shiftsR.length) out.mem := by
    unfold oracleLightHighNativeShiftSweepBody at hSw ⊢
    let Inv : ℕ → State → Set ℤ → Prop := fun j σ l => σ.loc 0 = stop ∧
        σ.loc 1 = ((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℤ) ∧
        σ.loc 2 = hiBase x hp fr ∧ σ.loc 3 = j ∧
        h1Pre x hp hn source plan fr stop σ1.mem j σ.mem ∧ r1 ⊆ l
    have hInit : Inv 0 ⟨Function.update (frame [(stop : ℤ),
        ((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℤ),(hiBase x hp fr : ℤ)]) 3 0,σ1.mem⟩ r1 :=
      ⟨by simp [frame,Function.update_of_ne],by simp [frame,Function.update_of_ne],
        by simp [frame,Function.update_of_ne],by simp,hPre0,subset_rfl⟩
    have hShape : ∀ i state l, Inv i state l → state.loc 3 = (i : ℤ) ∧
        (v 1).val state = ((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℤ) ∧
        OracleNativeExpressionReads state l (v 1) := by
      intro i state l h
      exact ⟨h.2.2.2.1,by simpa [Expr.val] using h.2.1,trivial⟩
    have hNext : ∀ j < plan.shiftsL.length*plan.shiftsR.length, ∀ a b work l, Inv j a l →
        Exec lim P (d+1) (.call (base+2+pass.entry) [v 0,v 3,v 2] 4) a b work →
        ∃ ready, OracleNativeInitializedExec lim P (d+1) (.call (base+2+pass.entry) [v 0,v 3,v 2] 4)
          a b work l ready ∧
          Inv (j+1) ⟨Function.update b.loc 3 ((v 3 +' k 1).val b),b.mem⟩ ready := by
      intro j hj a b work l hInv hCall
      obtain ⟨h0,h1,h2,h3,hPre,hl⟩ := hInv
      cases hCall with
      | @call _ _ after _ _ _ _ subWork hArgs hCode hDepth hSub =>
      have hAv : ([v 0,v 3,v 2].map (·.val a)) = [(stop : ℤ),(j : ℤ),(hiBase x hp fr : ℤ)] := by
        simp [Expr.val,h0,h2,h3]
      rw [hAv] at hSub
      obtain ⟨body,hB,o,t,l',ht,hE,hN⟩ := h1_passAt pass hPassInst hIn hMem1 hSeg1' hSpan1' hr1
        hPassNeed j hj a.mem l hPre hl
      rw [hB,Option.some.injEq] at hCode
      subst hCode
      obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hSub hE.exec
      refine ⟨l',.call hArgs (by simp [OracleNativeExpressionReads]) hB hDepth (by rw [hAv]; exact hE),
        ?_,?_,?_,?_,hN,hl.trans hE.keeps⟩
      · simp [Function.update_of_ne,h0]
      · simp [Function.update_of_ne,h1]
      · simp [Function.update_of_ne,h2]
      · simp [Expr.val,Op.eval,h3]
    obtain ⟨ready,hTr,hInv⟩ := oracleNativeFor_initialized
      (m := plan.shiftsL.length*plan.shiftsR.length) (v 1) (.call (base+2+pass.entry) [v 0,v 3,v 2] 4)
      Inv hSw hInit hShape hNext
    exact ⟨ready,hTr,hInv.2.2.2.2.1⟩
  obtain ⟨ready,hSwI,hPreF⟩ := hSwInit
  -- the call
  have hv (i : ℕ) (hi : i ≠ 0) : σ1.loc i = frame (slabArgVals x hp fr ++ [(stop : ℤ)]) i := by
    rw [hσ1,Function.update_of_ne hi]
  have hv13 : σ1.loc 13 = stop := (hv 13 (by norm_num)).trans hLoc13
  have hv12 : σ1.loc 12 = freeBase x hp fr := (hv 12 (by norm_num)).trans hLoc12
  have hv10 : σ1.loc 10 = hiBase x hp fr := (hv 10 (by norm_num)).trans hLoc10
  have hFB0 : σ1.mem (freeBase x hp fr) = plan.shiftsL.length := (hMem1 _ (by omega)).trans hHdr0
  have hFB1 : σ1.mem (freeBase x hp fr+1) = plan.shiftsR.length := (hMem1 _ (by omega)).trans hHdr1
  have hT0 : ((freeBase x hp fr : ℤ)).toNat = freeBase x hp fr := by omega
  have hT1 : ((freeBase x hp fr : ℤ)+((1 : ℕ) : ℤ)).toNat = freeBase x hp fr+1 := by omega
  have hT1' : ((freeBase x hp fr : ℤ)+1).toNat = freeBase x hp fr+1 := by omega
  have hArgsV : ([v 13,M (v 12) *' M (v 12 +' k 1),v 10].map (·.val σ1)) =
      [(stop : ℤ),((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℤ),(hiBase x hp fr : ℤ)] := by
    simp only [List.map_cons,List.map_nil,Expr.val,Op.eval,hv13,hv12,hv10]
    rw [hT0,hT1,hFB0,hFB1,Nat.cast_mul]
  have hSafe : ∀ e ∈ [v 13,M (v 12) *' M (v 12 +' k 1),v 10], e.Safe lim σ1 := by
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    · trivial
    · have hPW' : ((plan.shiftsL.length : ℤ)*(plan.shiftsR.length : ℤ)) ≤ lim.word := by
        simpa using hPW
      simp only [Expr.Safe,Expr.val,Op.eval,Limits.Addr,hv12]
      rw [hT0,hT1,hFB0,hFB1]
      have hFBs : freeBase x hp fr+1 < lim.space := by omega
      have hFBw : ((freeBase x hp fr : ℕ) : ℤ)+1 ≤ lim.word := by
        have : ((freeBase x hp fr+1 : ℕ) : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast hFBs.le
        rw [Nat.cast_add,Nat.cast_one] at this
        linarith
      have hAbs : |((plan.shiftsL.length : ℤ)*(plan.shiftsR.length : ℤ))| ≤ lim.word := by
        rw [abs_of_nonneg (by positivity)]
        exact hPW'
      refine ⟨⟨trivial,by positivity,by exact_mod_cast (show freeBase x hp fr < lim.space by omega)⟩,
        ⟨⟨trivial,by simpa using hOne,?_⟩,by positivity,?_⟩,hAbs⟩
      · rw [abs_of_nonneg (by positivity)]
        simpa using hFBw
      · have : ((freeBase x hp fr+1 : ℕ) : ℤ) < (lim.space : ℤ) := by exact_mod_cast hFBs
        simpa using this
    · trivial
  have hReads : ∀ e ∈ [v 13,M (v 12) *' M (v 12 +' k 1),v 10],
      OracleNativeExpressionReads σ1 r1 e := by
    have hS0 := hr1 (hSpP 0 (by omega) (by omega))
    have hS1 := hr1 (hSpP 1 (by omega) (by omega))
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl
    · trivial
    · simp [OracleNativeExpressionReads,Expr.val,Op.eval,hv12]
      exact ⟨by simpa using hS0,by simpa using hS1⟩
    · trivial
  have hCost : ([v 13,M (v 12) *' M (v 12 +' k 1),v 10].map Expr.cost).sum = 9 := by
    simp [Expr.cost]
  refine ⟨h1StageBody (base+1),hStageCode,⟨Function.update σ1.loc 0 (out.loc 0),out.mem⟩,
    c1+(([v 13,M (v 12) *' M (v 12 +' k 1),v 10].map Expr.cost).sum+2+t2),ready,?_,?_,?_,?_⟩
  · have hSum : ∑ j ∈ Finset.range (plan.shiftsL.length*plan.shiftsR.length),
        (13+pass.passTime (foldedScratchOracleTask.pars x) j) ≤
        ∑ b ∈ Finset.range (ps.pairC*(Nat.log 2 x.n+1)^2),
          (pass.passTime (foldedScratchOracleTask.pars x) b+100) :=
      (Finset.sum_le_sum (fun j _ => by omega)).trans
        (Finset.sum_le_sum_of_subset (Finset.range_mono hPairsC))
    have hN : parN (foldedScratchOracleTask.pars x) = x.n := rfl
    unfold h1Time
    rw [hCost,hN]
    omega
  · unfold h1StageBody
    exact .seq hI1 (.call hSafe hReads hSweepCode (by omega) (by rw [hArgsV]; exact hSwI))
  · intro z hz hO
    rw [hPreF.1 z (by omega) hO]
    exact hMem1 z hz
  · intro q r
    rw [hPreF.2 q r]
    exact h1_sum_pairTerm x hp hn source plan q r

/-- The high stage built from a pair pass. -/
def h1HighStage {ps : PlanStage} (pass : PairPass ps) : HighStage ps where
  lib := h1Lib pass.entry pass.lib
  entry := 0
  time := h1Time ps pass.passTime
  need := h1Need pass.need
  need_poly := h1Need_poly pass.need_poly
  charge := h1_charge ps pass.passTime pass.charge
  spec := h1_spec pass

theorem frontier_highStage_of_pairPass_done :
    type_of% @APSPResearch.Frontier.frontier_highStage_of_pairPass :=
  fun _ pass => ⟨h1HighStage pass⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontier_highStage_of_pairPass_done

end

/-! ### merged from `FrontierH2_C5P_Write` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

private def wLoop : Stmt :=
  .while (v 3 <' v 1)
    (.store (v 2 +' M (v 0 +' v 3 +' v 3)) (M (v 0 +' v 3 +' v 3 +' k 1)) ;;
     .set 3 (v 3 +' k 1))

private theorem seg_img {mem : ℕ → ℤ} : ∀ (img : List (ℕ × ℤ)) (ip : ℕ),
    Seg mem ip (h2ImageWords img) → ∀ c (h : c < img.length),
      mem (ip+2*c) = ((img[c]).1 : ℤ) ∧ mem (ip+2*c+1) = (img[c]).2 := by
  intro img
  induction img with
  | nil => intro ip _ c h; simp at h
  | cons p img ih =>
    intro ip hS c h
    cases c with
    | zero =>
      have h0 := hS 0 (by simp [h2ImageWords])
      have h1 := hS 1 (by simp [h2ImageWords])
      simp [h2ImageWords] at h0 h1 ⊢
      exact ⟨h0, h1⟩
    | succ c =>
      have := ih (ip+2) (fun i hi => by
        have := hS (i+2) (by simp [h2ImageWords] at hi ⊢; omega)
        simp only [h2ImageWords, List.flatMap_cons] at this
        rw [show ip + 2 + i = ip + (i+2) by omega]
        simpa [h2ImageWords] using this) c (by simpa using h)
      rw [show ip + 2*(c+1) = ip+2+2*c by omega]
      simpa using this

private theorem w_loop {lim : Limits} {P : Program} {d ip bias : ℕ} {mem : ℕ → ℤ}
    {img : List (ℕ × ℤ)} (hSeg : Seg mem ip (h2ImageWords img))
    (hBelow : ip+2*img.length ≤ bias)
    (hFit : ∀ p ∈ img, bias+p.1 < lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hVal : ∀ p ∈ img, |p.2| ≤ lim.word) :
    ∀ n c : ℕ, c + n = img.length → ∀ r : Set ℤ,
      oracleLightDenseSpan r ip (2*img.length) →
      (∀ p ∈ img.take c, ((bias+p.1 : ℕ) : ℤ) ∈ r) →
      ∃ r' t, t ≤ 40*n+10 ∧ OracleNativeInitializedExec lim P d wLoop
        ⟨Function.update (frame [(ip : ℤ),(img.length : ℤ),(bias : ℤ)]) 3 (c : ℤ),
          h2ImageMem bias (img.take c) mem⟩
        ⟨Function.update (frame [(ip : ℤ),(img.length : ℤ),(bias : ℤ)]) 3 (img.length : ℤ),
          h2ImageMem bias img mem⟩ t r r' ∧
        ∀ p ∈ img, ((bias+p.1 : ℕ) : ℤ) ∈ r' := by
  intro n
  induction n with
  | zero =>
    intro c hc r h1 h2
    have : c = img.length := by omega
    subst this
    rw [List.take_length] at h2 ⊢
    have hE := OracleNativeInitializedExec.whileFalse (lim := lim) (P := P) (d := d)
      (σ := ⟨Function.update (frame [(ip : ℤ),(img.length : ℤ),(bias : ℤ)]) 3 (img.length : ℤ),
        h2ImageMem bias img mem⟩) (c := v 3 <' v 1)
      (s := (.store (v 2 +' M (v 0 +' v 3 +' v 3)) (M (v 0 +' v 3 +' v 3 +' k 1)) ;;
     .set 3 (v 3 +' k 1))) (r := r)
      (by simp [Cond.Safe, Expr.Safe]) (by simp [Cond.Holds, Expr.val, frame, Function.update])
      (by simp [OracleNativeConditionReads, OracleNativeExpressionReads])
    refine ⟨r, _, ?_, hE, h2⟩
    simp [Cond.cost, Expr.cost]
  | succ n ih =>
    intro c hc r h1 h2
    have hcl : c < img.length := by omega
    set p := img[c] with hp
    have hpm : p ∈ img := List.getElem_mem hcl
    have hF := hFit p hpm
    have hVp := hVal p hpm
    have hseg := seg_img img ip hSeg c hcl
    rw [← hp] at hseg
    obtain ⟨hs0, hs1⟩ := hseg
    have hip2 : ip + 2*c + 1 < bias := by omega
    have hw0 : (0:ℤ) ≤ lim.space := by positivity
    set σ : State := ⟨Function.update (frame [(ip : ℤ),(img.length : ℤ),(bias : ℤ)]) 3 (c : ℤ),
          h2ImageMem bias (img.take c) mem⟩ with hσ
    have e0 : σ.loc 0 = ip := by simp [σ, frame, Function.update]
    have e1 : σ.loc 1 = img.length := by simp [σ, frame, Function.update]
    have e2 : σ.loc 2 = bias := by simp [σ, frame, Function.update]
    have e3 : σ.loc 3 = c := by simp [σ, frame, Function.update]
    have mem0 : σ.mem (ip+2*c) = p.1 := by
      show h2ImageMem bias (img.take c) mem _ = _
      rw [h2ImageMem_of_not (fun q hq => by
        have := List.mem_of_mem_take hq
        have := List.mem_iff_getElem.mp this
        omega), hs0]
    have mem1 : σ.mem (ip+2*c+1) = p.2 := by
      show h2ImageMem bias (img.take c) mem _ = _
      rw [h2ImageMem_of_not (fun q hq => by
        have := List.mem_of_mem_take hq
        have := List.mem_iff_getElem.mp this
        omega), hs1]
    have vI : (v 0 +' v 3 +' v 3).val σ = ((ip+2*c : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, e0, e3]; ring
    have vI1 : (v 0 +' v 3 +' v 3 +' k 1).val σ = ((ip+2*c+1 : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, e0, e3]; ring
    have vA : (v 2 +' M (v 0 +' v 3 +' v 3)).val σ = ((bias+p.1 : ℕ) : ℤ) := by
      simp only [Expr.val, Op.eval]
      change σ.loc 2 + σ.mem (((v 0 +' v 3 +' v 3).val σ).toNat) = _
      rw [vI, e2]
      simp only [Int.toNat_natCast, mem0]
      push_cast; ring
    have vE : (M (v 0 +' v 3 +' v 3 +' k 1)).val σ = p.2 := by
      change σ.mem (((v 0 +' v 3 +' v 3 +' k 1).val σ).toNat) = _
      rw [vI1]; simp only [Int.toNat_natCast, mem1]
    have hspNN : ip + 2*c + 1 < lim.space := by omega
    have wI : |((ip+2*c : ℕ) : ℤ)| ≤ lim.word := by
      rw [abs_of_nonneg (by positivity)]; have : ((ip+2*c : ℕ) : ℤ) < lim.space := by exact_mod_cast (by omega)
      omega
    have wI1 : |((ip+2*c+1 : ℕ) : ℤ)| ≤ lim.word := by
      rw [abs_of_nonneg (by positivity)]; have : ((ip+2*c+1 : ℕ) : ℤ) < lim.space := by exact_mod_cast hspNN
      omega
    have wA : |((bias+p.1 : ℕ) : ℤ)| ≤ lim.word := by
      rw [abs_of_nonneg (by positivity)]; have : ((bias+p.1 : ℕ) : ℤ) < lim.space := by exact_mod_cast hF
      omega
    have sI : (v 0 +' v 3 +' v 3).Safe lim σ := by
      refine ⟨⟨trivial, trivial, ?_⟩, trivial, ?_⟩
      · simp only [Expr.val, Op.eval, e0, e3]
        rw [abs_of_nonneg (by positivity)]
        have : ((ip+2*c : ℕ) : ℤ) < lim.space := by exact_mod_cast (by omega)
        push_cast at this; omega
      · change |(v 0 +' v 3 +' v 3).val σ| ≤ lim.word
        rw [vI]; exact wI
    have sI1 : (v 0 +' v 3 +' v 3 +' k 1).Safe lim σ := by
      refine ⟨sI, ?_, ?_⟩
      · show ((1 : ℕ) : ℤ) ≤ lim.word
        have : (0:ℤ) ≤ lim.space := hw0
        have : ((ip+2*c+1 : ℕ) : ℤ) < lim.space := by exact_mod_cast hspNN
        push_cast at this; omega
      · change |(v 0 +' v 3 +' v 3 +' k 1).val σ| ≤ lim.word
        rw [vI1]; exact wI1
    have addrI : lim.Addr ((v 0 +' v 3 +' v 3).val σ) := by
      rw [vI]; constructor
      · positivity
      · exact_mod_cast (by omega)
    have addrI1 : lim.Addr ((v 0 +' v 3 +' v 3 +' k 1).val σ) := by
      rw [vI1]; constructor
      · positivity
      · exact_mod_cast hspNN
    have addrA : lim.Addr ((v 2 +' M (v 0 +' v 3 +' v 3)).val σ) := by
      rw [vA]; constructor
      · positivity
      · exact_mod_cast hF
    have sA : (v 2 +' M (v 0 +' v 3 +' v 3)).Safe lim σ := by
      refine ⟨trivial, ⟨sI, addrI⟩, ?_⟩
      simp only [Expr.val, Op.eval] at vA ⊢
      change |σ.loc 2 + σ.mem (((v 0 +' v 3 +' v 3).val σ).toNat)| ≤ lim.word
      have := vA
      change σ.loc 2 + σ.mem (((v 0 +' v 3 +' v 3).val σ).toNat) = _ at this
      rw [this]; exact wA
    have sE : (M (v 0 +' v 3 +' v 3 +' k 1)).Safe lim σ := ⟨sI1, addrI1⟩
    have rI : ((ip+2*c : ℕ) : ℤ) ∈ r := by
      simpa using h1 (2*c) (by omega) (by omega)
    have rI1 : ((ip+2*c+1 : ℕ) : ℤ) ∈ r := by
      have := h1 (2*c+1) (by omega) (by omega)
      push_cast at this ⊢
      rw [show (ip:ℤ)+2*c+1 = ip + (2*c+1) by ring]; exact this
    have hStore := OracleNativeInitializedExec.store (P := P) (d := d) (r := r) (σ := σ)
      (a := v 2 +' M (v 0 +' v 3 +' v 3)) (e := M (v 0 +' v 3 +' v 3 +' k 1)) sA sE addrA
      (by
        refine ⟨trivial, ⟨?_, ?_⟩⟩
        · simp [OracleNativeExpressionReads]
        · show _ ∈ r; rw [vI]; exact rI)
      (by
        refine ⟨by simp [OracleNativeExpressionReads], ?_⟩
        show _ ∈ r; rw [vI1]; exact rI1)
    set σ1 : State := ⟨σ.loc, Function.update σ.mem ((v 2 +' M (v 0 +' v 3 +' v 3)).val σ).toNat
      ((M (v 0 +' v 3 +' v 3 +' k 1)).val σ)⟩ with hσ1
    have e31 : σ1.loc 3 = c := e3
    have sInc : (v 3 +' k 1).Safe lim σ1 := by
      refine ⟨trivial, ?_, ?_⟩
      · show ((1 : ℕ) : ℤ) ≤ lim.word
        have : ((ip+2*c+1 : ℕ) : ℤ) < lim.space := by exact_mod_cast hspNN
        push_cast at this; omega
      · simp only [Expr.val, Op.eval]
        change |σ1.loc 3 + ((1:ℕ):ℤ)| ≤ lim.word
        rw [e31, abs_of_nonneg (by positivity)]
        have : ((ip+2*c+1 : ℕ) : ℤ) < lim.space := by exact_mod_cast hspNN
        push_cast at this ⊢; omega
    have hInc := OracleNativeInitializedExec.set (P := P) (d := d) (σ := σ1) (x := 3)
      (e := v 3 +' k 1) (r := insert ((v 2 +' M (v 0 +' v 3 +' v 3)).val σ) r) sInc (by trivial)
    have hAddrNat : ((v 2 +' M (v 0 +' v 3 +' v 3)).val σ).toNat = bias + p.1 := by
      rw [vA]; simp
    have hMem : σ1.mem = h2ImageMem bias (img.take (c+1)) mem := by
      show Function.update σ.mem _ _ = _
      rw [hAddrNat, vE, List.take_add_one, List.getElem?_eq_getElem hcl]
      simp only [Option.toList_some, h2ImageMem, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    have hEq : ({ σ1 with loc := Function.update σ1.loc 3 ((v 3 +' k 1).val σ1) } : State) =
        ⟨Function.update (frame [(ip : ℤ),(img.length : ℤ),(bias : ℤ)]) 3 ((c+1 : ℕ) : ℤ),
          h2ImageMem bias (img.take (c+1)) mem⟩ := by
      have hv : (v 3 +' k 1).val σ1 = ((c + 1 : ℕ) : ℤ) := by
        simp [Expr.val, Op.eval, e31]
      rw [hv]
      show State.mk (Function.update (Function.update (frame [(ip : ℤ),(img.length : ℤ),(bias : ℤ)]) 3 (c : ℤ)) 3 _) σ1.mem = _
      rw [hMem, Function.update_idem]
    have hTake : ∀ q ∈ img.take (c+1), ((bias+q.1 : ℕ) : ℤ) ∈ insert ((v 2 +' M (v 0 +' v 3 +' v 3)).val σ) r := by
      intro q hq
      rw [List.take_add_one, List.getElem?_eq_getElem hcl] at hq
      simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | hq
      · exact Set.mem_insert_of_mem _ (h2 q hq)
      · rw [hq, vA]; exact Set.mem_insert _ _
    obtain ⟨r'', t', ht', hRest, hAll⟩ := ih (c+1) (by omega) (insert ((v 2 +' M (v 0 +' v 3 +' v 3)).val σ) r)
      (fun i hi0 hi1 => Set.mem_insert_of_mem _ (h1 i hi0 hi1)) hTake
    rw [← hEq] at hRest
    have hCondS : (v 3 <' v 1).Safe lim σ := ⟨trivial, trivial⟩
    have hCondH : (v 3 <' v 1).Holds σ := by
      simp only [Cond.Holds, Expr.val, e3, e1]; exact_mod_cast hcl
    have h := OracleNativeInitializedExec.whileTrue (P := P) (d := d) hCondS hCondH
      (by simp [OracleNativeConditionReads, OracleNativeExpressionReads])
      (OracleNativeInitializedExec.seq hStore hInc) hRest
    refine ⟨r'', _, ?_, h, hAll⟩
    simp [Cond.cost, Expr.cost]
    omega

theorem frontierH2C5P_write_done : type_of% @APSPResearch.Frontier.frontierH2C5P_write := by
  intro lim P d ip bias mem live img hSeg hLive hBelow hFit hSpace hVal
  have hw0 : (0 : ℤ) ≤ lim.word := by
    have : (0:ℤ) ≤ lim.space := by positivity
    omega
  have hs : (Expr.const 0).Safe lim ⟨frame [(ip : ℤ),(img.length : ℤ),(bias : ℤ)],mem⟩ := by
    show ((0 : ℕ) : ℤ) ≤ lim.word
    simpa using hw0
  obtain ⟨r', t, ht, hL, hAll⟩ := w_loop (P := P) (d := d) hSeg hBelow hFit hSpace hVal
    img.length 0 (by omega) live hLive (by simp)
  have h0 : (⟨Function.update (frame [(ip : ℤ),(img.length : ℤ),(bias : ℤ)]) 3 (((0:ℕ)) : ℤ),
      h2ImageMem bias (img.take 0) mem⟩ : State) =
      { (⟨frame [(ip : ℤ),(img.length : ℤ),(bias : ℤ)],mem⟩ : State) with
        loc := Function.update (frame [(ip : ℤ),(img.length : ℤ),(bias : ℤ)]) 3
          ((Expr.const 0).val ⟨frame [(ip : ℤ),(img.length : ℤ),(bias : ℤ)],mem⟩) } := by
    simp [Expr.val, h2ImageMem]
  have hSet0 := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (x := 3)
    (σ := ⟨frame [(ip : ℤ),(img.length : ℤ),(bias : ℤ)],mem⟩) (e := Expr.const 0) (r := live) hs trivial
  rw [← h0] at hSet0
  have hs2 : (Expr.const 0).Safe lim
      (⟨Function.update (frame [(ip : ℤ),(img.length : ℤ),(bias : ℤ)]) 3 (img.length : ℤ),
        h2ImageMem bias img mem⟩ : State) := by
    show ((0 : ℕ) : ℤ) ≤ lim.word
    simpa using hw0
  have hSet2 := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (x := 0)
    (σ := ⟨Function.update (frame [(ip : ℤ),(img.length : ℤ),(bias : ℤ)]) 3 (img.length : ℤ),
        h2ImageMem bias img mem⟩) (e := Expr.const 0) (r := r') hs2 trivial
  have hExec := OracleNativeInitializedExec.seq hSet0 (OracleNativeInitializedExec.seq hL hSet2)
  refine ⟨_, _, r', ?_, hExec, rfl, hAll⟩
  simp only [h2ImageWriteTime, Expr.cost]; omega

#print axioms frontierH2C5P_write_done

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2-bank builder: sub-skeleton of `frontierL2P_build`

`frontierL2P_build_of_parts : type_of% @frontierL2P_build` is proved here from the named parts
below. The generic H2 pieces are reused as they are: the staging step
`H2QS.frontierH2Q2_stage_done` (format E2 → C), the tile stage `frontierH2C5Q_tiles_done`
(format C → D), the image writer `frontierH2C5P_write_done` and the zero fill
`frontierH2C5B_finish_done`.

## Code shape

The builder body, with frame `slabArgVals x hp fr₀ ++ [stop]` (register 13 is `stop`):

```
emit [v 0, …, v 13] at stop              -- the 14-word pass context (as in H1)
.call pLay  [k 0, v 13, v 13 +' k 14] 14  -- B1: returns the layout record `lay`
.call pRest [k 0, v 14, M (v 14)] 15      -- B2/B3 ⋙ stage ⋙ tiles: returns the tile record r'
.call pFin  [v 15 +' k 1, v 14 +' k 3] 16 -- image write, zero fill, copy the tile header
.set 0 (v 14 +' k 1)                      -- rec = lay+1
```

The record `lay` of B1 (11 words, all live):
`[fr₁, hdr, ragged, ·,·,·,·,·,·, lengths, stop]`. So `rec = lay+1` holds `[hdr,ragged]`, and the six
cells `rec+2 … rec+7` receive the copy of the first six tile header words at the end.

## Stages

`L2Stage Pre Post` is `H2QStage` without the ordinal: frame `[0,r,fr]`, the record `r'` with
`mem r' = fr'`, cells below `fr` kept, allocation in `[fr,fr+need.cells)`, clock `h2Clock K N g`.
The predicates take ghost data `L2Ghost` (the slab free pointer `fr₀`, the plan end `stop` and the
layout record `lay`), which no register carries. `L2Stage.seq` is proved.

## Parts

* `frontierL2Bd_lay` (B1 code, M/L): `l2Start ps → L2Laid ps`. Writes the low workspace header
  (`oracleLightLowWorkspaceHeader_ends`) at `hdr`, the lengths array `l2Active`, zero-fills the ragged
  region, picks a layout satisfying `L2BLayout`, and writes the record. Clock: `jobs+packed` work,
  inside `h2Clock` by `frontierL2Bd_widthEnv`.
* `frontierL2Bd_dense` (B2+B3 code and math, XL; sub-skeleton in `FrontierL2_Build_Dense.lean`):
  `L2DPre ps → L2Densed ps B` for some budget `B`. It decides the tile jobs `T`, writes format E2
  (`H2QDenseIn2`: dense `A`/`B` panels, requests and offsets, spec words), and proves `L2Facts`
  (contributions sum to `l2RaggedValue`, layout, word bounds, budget).
* `frontierL2Bd_widthEnv` (B4 math, S/M): `l2WidthMax ≤ C·(h2Env+1)` on `h2Regular` parameters.
  Used by B1 (and by B2/B3); not used by the composition.
* `frontierL2Bd_laidTransport` (S): `L2LaidAt` only reads cells below `lay+11` and grows with `live`.
* `frontierL2Bd_fin` (glue, M): the final body: image write, zero fill, header copy give `L2BBuilt`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Stages with ghost data -/

/-- Ghost data of one builder call: the slab free pointer `fr₀`, the plan end `stop` (the pass
context is at `stop`) and the record `lay` of the layout stage. -/
structure L2Ghost where
  fr₀ : ℕ
  stop : ℕ
  lay : ℕ

abbrev L2Pred : Type :=
  ∀ (_lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (_hn : 0 < x.n)
    (_source : ℕ → ℤ) (_plan : Plan x hp) (_gh : L2Ghost), (ℕ → ℤ) → Set ℤ → ℕ → ℕ → Prop

/-- A stage with frame `[0,r,fr]`: `H2QStage` without the ordinal, with ghost data. -/
structure L2Stage (Pre Post : L2Pred) where
  lib : ℕ → Program
  entry : ℕ
  K : ℕ
  N : ℕ
  g : List ℕ → ℕ
  need : List ℕ → Need
  need_poly : PolyNeedN need
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ),
    Pre lim x hp hn source plan gh mem live r fr →
    (need (foldedScratchOracleTask.pars x)).Ok lim fr d →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' fr' : ℕ),
        t ≤ h2Clock K N g (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩ out t live live' ∧
        out.loc 0 = (r' : ℤ) ∧ fr ≤ r' ∧ r' < fr' ∧
        fr' ≤ fr+(need (foldedScratchOracleTask.pars x)).cells ∧
        out.mem r' = (fr' : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < fr, out.mem z = mem z) ∧
        Post lim x hp hn source plan gh out.mem live' r' fr'

section Seq

variable {Pre Mid Post : L2Pred}

def L2Stage.seqLib (S : L2Stage Pre Mid) (T : L2Stage Mid Post) (base : ℕ) : Program :=
  [h2QSeqBody (base+1+S.entry) (base+1+(S.lib (base+1)).length+T.entry)] ++ S.lib (base+1) ++
    T.lib (base+1+(S.lib (base+1)).length)

def L2Stage.seqNeed (S : L2Stage Pre Mid) (T : L2Stage Mid Post) (pars : List ℕ) : Need :=
  { word := max (S.need pars).word (T.need pars).word,
    cells := (S.need pars).cells+(T.need pars).cells,
    depth := max (S.need pars).depth (T.need pars).depth+1 }

theorem L2Stage.seqNeed_poly (S : L2Stage Pre Mid) (T : L2Stage Mid Post) :
    PolyNeedN (S.seqNeed T) := by
  obtain ⟨s₁,k₁,h₁⟩ := S.need_poly
  obtain ⟨s₂,k₂,h₂⟩ := T.need_poly
  refine ⟨max s₁ s₂+1,max k₁ k₂,fun pars => ?_⟩
  have m₁ := polyBound_mono (le_max_left s₁ s₂) (le_max_left k₁ k₂) pars
  have m₂ := polyBound_mono (le_max_right s₁ s₂) (le_max_right k₁ k₂) pars
  have hs := h2Q_polyBound_succ (max s₁ s₂) (max k₁ k₂) pars
  have hp := h2Q_polyBound_pos (max s₁ s₂) (max k₁ k₂) pars
  obtain ⟨a₁,b₁,c₁⟩ := h₁ pars
  obtain ⟨a₂,b₂,c₂⟩ := h₂ pars
  refine ⟨?_,?_,?_⟩ <;> simp only [L2Stage.seqNeed] <;> omega

theorem L2Stage.seqLib_installed (S : L2Stage Pre Mid) (T : L2Stage Mid Post) {P : Program}
    {base : ℕ} (h : Installed P base (S.seqLib T base)) :
    P[base+0]? = some (h2QSeqBody (base+1+S.entry) (base+1+(S.lib (base+1)).length+T.entry)) ∧
    Installed P (base+1) (S.lib (base+1)) ∧
    Installed P (base+1+(S.lib (base+1)).length) (T.lib (base+1+(S.lib (base+1)).length)) := by
  refine ⟨?_,?_,?_⟩
  · have := h 0 (by simp [L2Stage.seqLib])
    rw [this]; simp [L2Stage.seqLib]
  · intro i hi
    have := h (1+i) (by simp [L2Stage.seqLib]; omega)
    rw [← Nat.add_assoc] at this
    rw [this,L2Stage.seqLib,List.append_assoc,List.getElem?_append_right (by simp)]
    simp only [List.length_singleton,Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left hi]
  · intro i hi
    have := h (1+(S.lib (base+1)).length+i) (by simp [L2Stage.seqLib]; omega)
    rw [show base+(1+(S.lib (base+1)).length+i) = base+1+(S.lib (base+1)).length+i by omega] at this
    rw [this,L2Stage.seqLib,List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append,List.length_singleton]
    congr 1
    omega

set_option maxHeartbeats 1000000 in
/-- (glue) Sequential composition of two stages. -/
def L2Stage.seq (S : L2Stage Pre Mid) (T : L2Stage Mid Post) : L2Stage Pre Post where
  lib := S.seqLib T
  entry := 0
  K := S.K+T.K+20
  N := max S.N T.N
  g pars := h2Clock S.K S.N S.g pars+h2Clock T.K T.N T.g pars+20
  need := S.seqNeed T
  need_poly := S.seqNeed_poly T
  spec base P hInst lim d x _ hp hn source plan gh mem live r fr hPre hNeed := by
    obtain ⟨hBodyP,hInstS,hInstT⟩ := S.seqLib_installed T hInst
    have hW := hNeed.word
    have hC := hNeed.cells
    have hSp := hNeed.space
    have hD := hNeed.depth
    simp only [L2Stage.seqNeed] at hW hC hD
    have hSNeed : (S.need (foldedScratchOracleTask.pars x)).Ok lim fr (d+1) :=
      ⟨le_trans (by exact_mod_cast le_max_left _ _) hW,by omega,hSp,by omega⟩
    obtain ⟨body₁,hBody₁,out₁,t₁,live₁,r₁,fr₁,ht₁,hExec₁,hRet₁,hFr₁,hR₁,hFr₁',hRec₁,hLive₁,hKeep₁,
      hPost₁⟩ := S.spec (base+1) P hInstS lim (d+1) x hp hn source plan gh mem live r fr hPre hSNeed
    have hTNeed : (T.need (foldedScratchOracleTask.pars x)).Ok lim fr₁ (d+1) :=
      ⟨le_trans (by exact_mod_cast le_max_right _ _) hW,by omega,hSp,by omega⟩
    obtain ⟨body₂,hBody₂,out₂,t₂,live₂,r₂,fr₂,ht₂,hExec₂,hRet₂,hFr₂,hR₂,hFr₂',hRec₂,hLive₂,hKeep₂,
      hPost₂⟩ := T.spec _ P hInstT lim (d+1) x hp hn source plan gh out₁.mem live₁ r₁ fr₁ hPost₁
        hTNeed
    let σ₀ : State := ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩
    let σ₁ : State := ⟨Function.update σ₀.loc 3 (out₁.loc 0),out₁.mem⟩
    let σ₂ : State := ⟨Function.update σ₁.loc 4 (out₂.loc 0),out₂.mem⟩
    have hE1 : OracleNativeInitializedExec lim P d (.call (base+1+S.entry) [v 0,v 1,v 2] 3) σ₀ σ₁
        (3+2+t₁) live live₁ := by
      refine .call (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads]) hBody₁ (by omega) ?_
      exact hExec₁
    have hLoc3 : σ₁.loc 3 = r₁ := by simp [σ₁,hRet₁]
    have hLoc0 : σ₁.loc 0 = 0 := by simp [σ₁,σ₀]
    have hE2 : OracleNativeInitializedExec lim P d
        (.call (base+1+(S.lib (base+1)).length+T.entry) [v 0,v 3,M (v 3)] 4) σ₁ σ₂
        ((([v 0,v 3,M (v 3)] : List Expr).map Expr.cost).sum+2+t₂) live₁ live₂ := by
      refine .call ?_ ?_ hBody₂ (show d < lim.depth by omega) ?_
      · intro e he
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl <;>
          simp [Expr.Safe,Expr.val,Limits.Addr,hLoc3] <;> omega
      · intro e he
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl <;>
          simp [OracleNativeExpressionReads,Expr.val,hLoc3]
        exact hLive₁
      · have hArgs : ([v 0,v 3,M (v 3)] : List Expr).map (·.val σ₁) =
            [0,(r₁ : ℤ),(fr₁ : ℤ)] := by
          simp only [List.map_cons,List.map_nil,Expr.val,hLoc3,hLoc0]
          change [0,(r₁ : ℤ),out₁.mem (r₁ : ℤ).toNat] = _
          rw [Int.toNat_natCast,hRec₁]
        rw [hArgs]
        exact hExec₂
    have hE3 : OracleNativeInitializedExec lim P d (.set 0 (v 4)) σ₂
        { σ₂ with loc := Function.update σ₂.loc 0 ((v 4).val σ₂) } (1+1) live₂ live₂ :=
      .set (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads])
    refine ⟨_,hBodyP,_,_,live₂,r₂,fr₂,?_,.seq hE1 (.seq hE2 hE3),?_,by omega,hR₂,
      by simp only [L2Stage.seqNeed]; omega,hRec₂,hLive₂,?_,hPost₂⟩
    · have hc : (([v 0,v 3,M (v 3)] : List Expr).map Expr.cost).sum ≤ 10 := by simp [Expr.cost]
      have := h2Clock_add S.K S.N T.K T.N 20 S.g T.g (foldedScratchOracleTask.pars x)
      change _ ≤ h2Clock (S.K+T.K+20) (max S.N T.N)
        (fun pars => h2Clock S.K S.N S.g pars+h2Clock T.K T.N T.g pars+20) (foldedScratchOracleTask.pars x)
      omega
    · simp [σ₂,σ₁,hRet₂,Expr.val]
    · intro z hz
      change out₂.mem z = mem z
      rw [hKeep₂ z (by omega)]
      exact hKeep₁ z hz

end Seq

/-! ## The layout record (B1) -/

/-- The facts of B1 at the layout record `lay`: the stage input and the pass context at `stop`,
the record `[·,hdr,ragged,·,·,·,·,·,·,lengths,stop]` (live), the zeroed ragged region and the
layout facts `L2BLayout` with `rec = lay+1`. Every cell it reads is below `lay+11`. -/
def L2LaidAt (ps : PlanStage) (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ) (lay : ℕ) :
    Prop :=
  StageInput ps x hp lim source mem live gh.fr₀ plan gh.stop ∧
  Seg mem gh.stop (passContext x hp gh.fr₀ gh.stop) ∧ oracleLightDenseSpan live gh.stop 14 ∧
  gh.stop+14 ≤ lay ∧ oracleLightDenseSpan live lay 11 ∧
  ∃ hdr ragged lengths : ℕ,
    mem (lay+1) = hdr ∧ mem (lay+2) = ragged ∧ mem (lay+9) = lengths ∧ mem (lay+10) = gh.stop ∧
    gh.stop+14 ≤ hdr ∧ gh.stop+14 ≤ ragged ∧ gh.stop+14 ≤ lengths ∧
    ragged+l2Packed x hp plan ≤ lay+1 ∧
    (∀ c < l2Packed x hp plan, mem (ragged+c) = 0) ∧
    L2BLayout x hp plan lim mem live hdr ragged lengths (lay+1)

/-- `L2LaidAt` does not read the six reserved cells `lay+3 … lay+8`. -/
theorem l2LaidAt_transport' {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} {lay : ℕ} (h : L2LaidAt ps lim x hp source plan gh mem live lay)
    (hSame : ∀ z < lay+11, (z < lay+3 ∨ lay+9 ≤ z) → mem' z = mem z) (hLive : live ⊆ live') :
    L2LaidAt ps lim x hp source plan gh mem' live' lay := by
  obtain ⟨hIn,hCtx,hCtxL,hStopLay,hLayL,hdr,ragged,lengths,h1,h2,h9,h10,hs1,hs2,hs3,hRag,hZero,hL⟩ := h
  have hSpan {b n : ℤ} (hs : oracleLightDenseSpan live b n) : oracleLightDenseSpan live' b n :=
    fun i h1 h2 => hLive (hs i h1 h2)
  have hS (z : ℕ) (hz : z < lay+11) (hz' : z < lay+3 ∨ lay+9 ≤ z) : mem' z = mem z := hSame z hz hz'
  dsimp only [L2BLayout] at hL
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14⟩ := hL
  refine ⟨h1_stageInput_transport hIn (fun z hz _ => hS z (by omega) (by omega)) hLive,?_,hSpan hCtxL,hStopLay,
    hSpan hLayL,hdr,ragged,lengths,by rw [hS _ (by omega) (by omega)]; exact h1,by rw [hS _ (by omega) (by omega)]; exact h2,
    by rw [hS _ (by omega) (by omega)]; exact h9,by rw [hS _ (by omega) (by omega)]; exact h10,hs1,hs2,hs3,hRag,
    fun c hc => by rw [hS _ (by omega) (by omega)]; exact hZero c hc,?_⟩
  · intro i hi
    have : i < 14 := by simpa [passContext,slabArgVals,foldedScratchOracleTask] using hi
    rw [hS _ (by omega) (by omega)]
    exact hCtx i hi
  · dsimp only [L2BLayout]
    refine ⟨a1,a2,a3,a4,a5,fun i hi => ?_,hSpan a7,hSpan a8,hSpan a9,fun j hj => ?_,a11,a12,a13,a14⟩
    · have : i < 7 := by simpa [oracleLightLowWorkspaceHeader] using hi
      rw [hS _ (by omega) (by omega)]
      exact a6 i hi
    · rw [hS _ (by omega) (by omega)]
      exact a10 j hj


/-- (S) `L2LaidAt` only reads cells below `lay+11` and grows with `live`. -/
theorem frontierL2Bd_laidTransport {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} {lay : ℕ} (h : L2LaidAt ps lim x hp source plan gh mem live lay)
    (hSame : ∀ z < lay+11, mem' z = mem z) (hLive : live ⊆ live') :
    L2LaidAt ps lim x hp source plan gh mem' live' lay :=
  l2LaidAt_transport' h (fun z hz _ => hSame z hz) hLive

/-! ## Stage predicates -/

/-- Precondition of B1: frame `[0,stop,stop+14]`, the pass context at `stop`. -/
def l2Start (ps : PlanStage) : L2Pred := fun lim x _ hp _ source plan gh mem live r fr =>
  r = gh.stop ∧ fr = r+14 ∧ StageInput ps x hp lim source mem live gh.fr₀ plan gh.stop ∧
  Seg mem gh.stop (passContext x hp gh.fr₀ gh.stop) ∧ oracleLightDenseSpan live gh.stop 14

/-- Postcondition of B1: the layout facts at its own record. -/
def L2Laid (ps : PlanStage) : L2Pred := fun lim x _ hp _ source plan gh mem live r fr =>
  L2LaidAt ps lim x hp source plan gh mem live r ∧ r+11 ≤ fr

/-- Precondition of B2/B3: the layout record is the ghost `lay`. -/
def L2DPre (ps : PlanStage) : L2Pred := fun lim x _ hp _ source plan gh mem live r fr =>
  r = gh.lay ∧ L2LaidAt ps lim x hp source plan gh mem live r ∧ r+11 ≤ fr

/-- The memory-free facts that B2/B3 prove about the jobs `T` (the analogue of `H2QFacts2`): the
staging array of width `l2Packed` at `stage`, the raw cells that the dispatcher tracks, the
contribution identity (every ragged value is the sum of the job contributions at its cell), the
target word bound and the budget. -/
def L2Facts (B : H2QBudget) (T : H2QTiles) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) : Prop :=
  12 ≤ T.w ∧ T.w ≤ h2WMax B.W (foldedScratchOracleTask.pars x) ∧ T.width = l2Packed x hp plan ∧
  128 ≤ T.stage ∧ (T.stage : ℤ)+T.width < (2 : ℤ)^(T.w-1) ∧
  (∀ z ∈ h2JobCells T.jobs T.total T.base, 128 ≤ z ∧ z ∉ h2Tracked T.stage T.width) ∧
  (∀ j < T.total, ∀ z ∈ h2PreparedCells (T.jobs j) (T.base+11*j),
    128 ≤ z ∧ (z : ℤ) ∉ h2Tracked T.stage T.width) ∧
  (∀ j < T.total, ∀ i < (T.jobs j).b.count,
    (T.jobs j).scatter.base+(T.jobs j).request i ∈ h2Tracked T.stage T.width) ∧
  SelectorTileScheduledLayout T.jobs T.base T.total (h2Tracked T.stage T.width) ∧
  (∀ c < T.width, ∑ j ∈ Finset.range T.total, (T.jobs j).contribution ((T.stage : ℤ)+c) =
    l2RaggedValue x hp hn source plan c) ∧
  (∀ c < T.width, h2QSigned T.w (l2RaggedValue x hp hn source plan c)) ∧
  7+(∑ j ∈ Finset.range T.total, selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel) ≤
    h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x) ∧
  h2QTileTime T ≤ h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x) ∧
  T.width ≤ h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x) ∧
  h2QTileCells T ≤ B.R (foldedScratchOracleTask.pars x)

/-- Postcondition of B2/B3: format E2 for jobs `T` with the L2 facts, the clock and space of the
staging step, and the layout facts carried at `lay`. -/
def L2Densed (ps : PlanStage) (B : H2QBudget) : L2Pred := fun lim x _ hp hn source plan gh mem live r fr =>
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  ∃ T : H2QTiles, H2QDenseIn2 B.menu T lim mem live r fr ∧ L2Facts B T x hp hn source plan ∧
    h2QDenseTime T ≤ h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x) ∧
    T.org+T.hi ≤ fr+B.R (foldedScratchOracleTask.pars x)

/-- After the staging step: format C. -/
def L2Routed (ps : PlanStage) (B : H2QBudget) : L2Pred := fun lim x _ hp hn source plan gh mem live r fr =>
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  ∃ T : H2QTiles, H2QTileIn B.menu T lim mem live r fr ∧ L2Facts B T x hp hn source plan

/-- After the tile stage: format D. -/
def L2Imaged (ps : PlanStage) (B : H2QBudget) : L2Pred := fun lim x _ hp hn source plan gh mem live r _ =>
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  ∃ T : H2QTiles, H2QTileOut T lim mem live r ∧ L2Facts B T x hp hn source plan

/-! ## The parts -/

/-- (B1 code, M/L) The layout stage. -/
theorem frontierL2Bd_lay (ps : PlanStage) : Nonempty (L2Stage (l2Start ps) (L2Laid ps)) := by
  sorry

/-- (B2+B3, XL) The jobs and format E2. Sub-skeleton: `FrontierL2_Build_Dense.lean`. -/
theorem frontierL2Bd_dense (ps : PlanStage) :
    ∃ B : H2QBudget, Nonempty (L2Stage (L2DPre ps) (L2Densed ps B)) := by
  sorry

/-- (B4 math, S/M) The ragged width bound inside the H2 envelope (compare
`frontierH2C5B_widthEnv`). Not used by the composition. -/
theorem frontierL2Bd_widthEnv (pairC : ℕ) : ∃ C N : ℕ, ∀ pars, h2Regular N pars →
    l2WidthMax pairC pars ≤ C*(h2Env pars+1) := by
  sorry

/-! ## The final body -/

/-- Arguments `[hdrD,dst]`: the tile header `hdrD = r'+1` (format D) and `dst = rec+2`. Writes the
image, zero-fills the raw control cells and the staging array, and copies the first six header
words to `dst`. -/
def l2FinBody (pWrite pFinish : ℕ) : Stmt :=
  .call pWrite [M (v 0 +' k 6),M (v 0 +' k 7),M (v 0)] 2 ;;
  .call pFinish [v 0] 2 ;;
  .store (v 1) (M (v 0)) ;;
  .store (v 1 +' k 1) (M (v 0 +' k 1)) ;;
  .store (v 1 +' k 2) (M (v 0 +' k 2)) ;;
  .store (v 1 +' k 3) (M (v 0 +' k 3)) ;;
  .store (v 1 +' k 4) (M (v 0 +' k 4)) ;;
  .store (v 1 +' k 5) (M (v 0 +' k 5)) ;;
  .set 0 (k 0)

/-- Clock of the final body for jobs `T`. -/
def l2FinTime (T : H2QTiles) : ℕ := h2ImageWriteTime (T.hi-T.lo+2)+h2FinishTime T.width+200

/-- `L2BBuilt` is monotone in the width bound and the dispatcher steps. -/
theorem L2BBuilt.mono {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ}
    {stop rec wMax steps wMax' steps' : ℕ}
    (h : L2BBuilt x hp hn source plan lim mem live stop rec wMax steps)
    (hw : wMax ≤ wMax') (hs : steps ≤ steps') :
    L2BBuilt x hp hn source plan lim mem live stop rec wMax' steps' := by
  obtain ⟨hdr,ragged,lengths,h1,h2,h3,h4,h5,h6,h7,hT⟩ := h
  obtain ⟨w,V,bias,lower,bound,total,jobs,base,stage,init,hw1,hw12,hwMax,hT'⟩ := hT
  refine ⟨hdr,ragged,lengths,h1,h2,h3,h4,h5,h6,h7,w,V,bias,lower,bound,total,jobs,base,stage,init,
    hw1,hw12,hwMax.trans hw,?_⟩
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20⟩ := hT'
  exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20.trans hs⟩

/-- Memory after copying the first `k` header words from `src` to `dst`. -/
def l2CopyMem (μ : ℕ → ℤ) (src dst k : ℕ) : ℕ → ℤ :=
  fun z => if dst ≤ z ∧ z < dst+k then μ (src+(z-dst)) else μ z

theorem l2CopyMem_zero (μ : ℕ → ℤ) (src dst : ℕ) : l2CopyMem μ src dst 0 = μ := by
  funext z; simp [l2CopyMem]

theorem l2CopyMem_succ (μ : ℕ → ℤ) {src dst k : ℕ} (h : dst+6 ≤ src) (hk : k < 6) :
    Function.update (l2CopyMem μ src dst k) (dst+k) (l2CopyMem μ src dst k (src+k)) =
      l2CopyMem μ src dst (k+1) := by
  funext z
  by_cases hz : z = dst+k
  · subst hz
    simp only [Function.update_self,l2CopyMem]
    rw [if_neg (by omega),if_pos (by omega)]
    congr 1; omega
  · rw [Function.update_of_ne hz]
    simp only [l2CopyMem]
    by_cases h1 : dst ≤ z ∧ z < dst+k
    · rw [if_pos h1,if_pos (by omega)]
    · rw [if_neg h1,if_neg (by omega)]

/-- One copy store. -/
theorem l2CopyStep {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ}
    {μ : ℕ → ℤ} {src dst k : ℕ} (a e : Expr) (h : dst+6 ≤ src) (hk : k < 6)
    (hMem : σ.mem = l2CopyMem μ src dst k)
    (ha : a.Safe lim σ) (haV : a.val σ = ((dst+k : ℕ) : ℤ)) (hRa : OracleNativeExpressionReads σ r a)
    (he : e.Safe lim σ) (heV : e.val σ = σ.mem (src+k)) (hRe : OracleNativeExpressionReads σ r e)
    (hDst : dst+k < lim.space) :
    OracleNativeInitializedExec lim P d (.store a e) σ ⟨σ.loc,l2CopyMem μ src dst (k+1)⟩
      (a.cost+e.cost+1) r (insert ((dst+k : ℕ) : ℤ) r) := by
  have hA : lim.Addr (a.val σ) := by
    rw [haV]; exact ⟨by omega,by exact_mod_cast hDst⟩
  have hE := OracleNativeInitializedExec.store (P := P) (d := d) (r := r) ha he hA hRa hRe
  rw [haV] at hE
  convert hE using 2
  rw [heV,hMem,Int.toNat_natCast,l2CopyMem_succ μ h hk]

/-- The copy store `mem[v1+i] := mem[v0+i]`. -/
theorem l2CopyStoreK {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ}
    {μ : ℕ → ℤ} {src dst i : ℕ} (h : dst+6 ≤ src) (hi : i < 6) (hMem : σ.mem = l2CopyMem μ src dst i)
    (h0 : σ.loc 0 = src) (h1 : σ.loc 1 = dst) (hR : ((src+i : ℕ) : ℤ) ∈ r)
    (hFit : src+6 ≤ lim.space) (hW : (lim.space : ℤ) ≤ lim.word) :
    OracleNativeInitializedExec lim P d (.store (v 1 +' k i) (M (v 0 +' k i))) σ
      ⟨σ.loc,l2CopyMem μ src dst (i+1)⟩ ((v 1 +' k i).cost+(M (v 0 +' k i)).cost+1) r
      (insert ((dst+i : ℕ) : ℤ) r) := by
  refine l2CopyStep _ _ h hi hMem ?_ ?_ (by simp [OracleNativeExpressionReads]) ?_ ?_ ?_ (by omega)
  · simp [Expr.Safe,Expr.val,Op.eval,h1]
    rw [abs_of_nonneg (by omega)]; omega
  · simp [Expr.val,Op.eval,h1]
  · simp [Expr.Safe,Expr.val,Op.eval,Limits.Addr,h0]
    refine ⟨by rw [abs_of_nonneg (by omega)]; omega,by omega,by omega⟩
  · simp only [Expr.val,Op.eval,h0]
    congr 1
  · simp only [OracleNativeExpressionReads,Expr.val,Op.eval,h0]
    exact ⟨⟨trivial,trivial⟩,by exact_mod_cast hR⟩

/-- The copy store `mem[v1] := mem[v0]`. -/
theorem l2CopyStore0 {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ}
    {μ : ℕ → ℤ} {src dst : ℕ} (h : dst+6 ≤ src) (hMem : σ.mem = l2CopyMem μ src dst 0)
    (h0 : σ.loc 0 = src) (h1 : σ.loc 1 = dst) (hR : ((src : ℕ) : ℤ) ∈ r)
    (hFit : src+6 ≤ lim.space) :
    OracleNativeInitializedExec lim P d (.store (v 1) (M (v 0))) σ
      ⟨σ.loc,l2CopyMem μ src dst 1⟩ ((v 1).cost+(M (v 0)).cost+1) r
      (insert ((dst+0 : ℕ) : ℤ) r) := by
  refine l2CopyStep _ _ h (by norm_num) hMem ?_ ?_ (by simp [OracleNativeExpressionReads]) ?_ ?_ ?_
    (by omega)
  · simp [Expr.Safe]
  · simp [Expr.val,h1]
  · simp [Expr.Safe,Expr.val,Limits.Addr,h0]
    omega
  · simp [Expr.val,h0]
  · simp only [OracleNativeExpressionReads,Expr.val,h0]
    exact ⟨trivial,hR⟩

/-- (glue, M) The final body turns format D (with the L2 facts and the carried layout) into
`L2BBuilt` at `rec = lay+1`. -/
theorem frontierL2Bd_fin {ps : PlanStage} {B : H2QBudget} {lim : Limits} {P : Program}
    {d pWrite pFinish pFill : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
    (hWrite : P[pWrite]? = some h2ImageWriteBody) (hFinish : P[pFinish]? = some (h2FinishBody pFill))
    (hFill : P[pFill]? = some fillBody) (hd : d+2 < lim.depth)
    (h : L2Imaged ps B lim x hp hn source plan gh mem live r fr) :
    ∃ (T : H2QTiles) (out : State) (t : ℕ) (live' : Set ℤ),
      L2Facts B T x hp hn source plan ∧ t ≤ l2FinTime T ∧
      OracleNativeInitializedExec lim P d (l2FinBody pWrite pFinish)
        ⟨frame [((r+1 : ℕ) : ℤ),((gh.lay+3 : ℕ) : ℤ)],mem⟩ out t live live' ∧
      (∀ z < gh.lay, out.mem z = mem z) ∧
      L2BBuilt x hp hn source plan lim out.mem live' gh.stop (gh.lay+1)
        (h2WMax B.W (foldedScratchOracleTask.pars x)) (h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x)) := by
  obtain ⟨hLaid,hLayR,T,hOut,hFacts⟩ := h
  obtain ⟨hw12,hwMax,hWidthEq,hStage128,hStageTop,hJobCells,hPrepCells,hScat,hLayout,hSum,hTarget,
    hCharge,hTile,hWidthClk,hCellsB⟩ := id hFacts
  obtain ⟨V,bias,lower,bound,ip,img,hPre,hV,hRIp,hIpLower,hLowerBias,hBiasBound,hSeg,hHdrLive,
    hImgSeg,hImgLive,hNodup,hImgRange,hReal,hJobImg,h100,h101,hLen⟩ := hOut
  have hSpaceWord : (lim.space : ℤ) ≤ lim.word := hPre.space
  have hBoundSpace : bound ≤ lim.space := by have := hPre.free; omega
  have hWordPre : (4*V+4*2^T.w+16 : ℤ) ≤ lim.word := by exact_mod_cast hPre.word
  have hHalf : 2^(T.w-1) ≤ 2^T.w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hHalfZ : (2 : ℤ)^(T.w-1) ≤ lim.word := by
    have : ((2^(T.w-1) : ℕ) : ℤ) ≤ ((2^T.w : ℕ) : ℤ) := by exact_mod_cast hHalf
    push_cast at this; omega
  have hPowZ : (2 : ℤ)^(T.w-1) = ((2^(T.w-1) : ℕ) : ℤ) := by push_cast; rfl
  have hStageTopN : T.stage+T.width < 2^(T.w-1) := by
    have : ((T.stage+T.width : ℕ) : ℤ) < ((2^(T.w-1) : ℕ) : ℤ) := by
      push_cast at hStageTop ⊢; exact hStageTop
    exact_mod_cast this
  have hSegAt (i : ℕ) (hi : i < 8) := hSeg i (by simp; omega)
  -- the image write
  obtain ⟨out₁,t₁,live₁,ht₁,hExec₁,hMem₁,hLive₁⟩ :=
    frontierH2C5P_write_done (P := P) (d := d+1) (mem := mem) (live := live) (ip := ip)
      (bias := bias) (img := img) hImgSeg hImgLive (by omega)
      (fun p hp' => by have := (hImgRange p hp').1; omega) hSpaceWord
      (fun p hp' => by
        obtain ⟨-,h1,h2⟩ := hImgRange p hp'
        rw [abs_le]; constructor <;> linarith)
  have hOut₁ (a : ℕ) (ha : a < bias) : out₁.mem a = mem a := by
    rw [hMem₁]; exact h2ImageMem_of_not (fun p _ => by omega)
  have hImgVal (p : ℕ × ℤ) (hp' : p ∈ img) : out₁.mem (bias+p.1) = p.2 := by
    rw [hMem₁]; exact h2ImageMem_of_mem hNodup hp'
  let σ₀ : State := ⟨frame [((r+1 : ℕ) : ℤ),((gh.lay+3 : ℕ) : ℤ)],mem⟩
  let σ₁ : State := ⟨Function.update σ₀.loc 2 (out₁.loc 0),out₁.mem⟩
  have hLoc0 : σ₀.loc 0 = ((r+1 : ℕ) : ℤ) := by simp [σ₀,frame]
  have hH0 : mem (r+1) = bias := by simpa using hSegAt 0 (by omega)
  have hH6 : mem (r+1+6) = ip := hSegAt 6 (by omega)
  have hH7 : mem (r+1+7) = img.length := hSegAt 7 (by omega)
  have hHdrLive' (i : ℕ) (hi8 : i < 8) : ((r+1 : ℕ) : ℤ)+i ∈ live :=
    hHdrLive i (by omega) (by exact_mod_cast hi8)
  have hE1 : OracleNativeInitializedExec lim P d
      (.call pWrite [M (v 0 +' k 6),M (v 0 +' k 7),M (v 0)] 2) σ₀ σ₁
      ((([M (v 0 +' k 6),M (v 0 +' k 7),M (v 0)] : List Expr).map Expr.cost).sum+2+t₁) live live₁ := by
    refine .call ?_ ?_ hWrite (show d < lim.depth by omega) ?_
    · intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl|rfl <;>
        simp [Expr.Safe,Expr.val,Op.eval,Limits.Addr,hLoc0] <;> (try omega) <;>
        exact ⟨⟨by omega,by rw [abs_of_nonneg (by omega)]; omega⟩,by omega,by omega⟩
    · intro e he
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
      rcases he with rfl|rfl|rfl <;>
        simp [OracleNativeExpressionReads,Expr.val,Op.eval,hLoc0]
      · exact_mod_cast hHdrLive' 6 (by omega)
      · exact_mod_cast hHdrLive' 7 (by omega)
      · simpa using hHdrLive' 0 (by omega)
    · have hArgs : ([M (v 0 +' k 6),M (v 0 +' k 7),M (v 0)] : List Expr).map (·.val σ₀) =
          [(ip : ℤ),(img.length : ℤ),(bias : ℤ)] := by
        simp only [List.map_cons,List.map_nil,Expr.val,Op.eval,hLoc0]
        have e6 : (((r+1 : ℕ) : ℤ)+(6 : ℕ)).toNat = r+1+6 := by omega
        have e7 : (((r+1 : ℕ) : ℤ)+(7 : ℕ)).toNat = r+1+7 := by omega
        change [mem (((r+1 : ℕ) : ℤ)+(6 : ℕ)).toNat,mem (((r+1 : ℕ) : ℤ)+(7 : ℕ)).toNat,
          mem (((r+1 : ℕ) : ℤ)).toNat] = _
        rw [e6,e7,hH6,hH7,Int.toNat_natCast,hH0]
      rw [hArgs]
      exact hExec₁
  -- the zero fill
  have hBias : r+1+8 ≤ bias := by omega
  have hF0 : out₁.mem (r+1) = bias := by rw [hOut₁ _ (by omega)]; exact hH0
  have hF4 : out₁.mem (r+1+4) = ((bias+T.stage : ℕ) : ℤ) := by
    rw [hOut₁ _ (by omega)]; exact hSegAt 4 (by omega)
  have hF5 : out₁.mem (r+1+5) = (T.width : ℤ) := by
    rw [hOut₁ _ (by omega)]; exact hSegAt 5 (by omega)
  obtain ⟨out₂,t₂,live₂,ht₂,hExec₂,hRet₂,hCtl,hStg,hSame⟩ :=
    frontierH2C5B_finish_done (P := P) (d := d+1) (mem := out₁.mem) (live := live₁) (hdr := r+1)
      (bias := bias) (stageL := bias+T.stage) (width := T.width) hFill (by omega) hSpaceWord hF0
      hF4 hF5 (fun i h0 h1 => hExec₁.keeps (hHdrLive i h0 (lt_trans h1 (by norm_num)))) (by omega)
      (by omega) (by omega)
  let σ₂ : State := ⟨Function.update σ₁.loc 2 (out₂.loc 0),out₂.mem⟩
  have hLoc0₁ : σ₁.loc 0 = ((r+1 : ℕ) : ℤ) := by simp [σ₁,hLoc0]
  have hE2 : OracleNativeInitializedExec lim P d (.call pFinish [v 0] 2) σ₁ σ₂ (1+2+t₂) live₁ live₂ := by
    refine .call (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads]) hFinish (by omega) ?_
    have hArgs : ([v 0] : List Expr).map (·.val σ₁) = [((r+1 : ℕ) : ℤ)] := by
      simp [Expr.val,hLoc0₁]
    rw [hArgs]
    exact hExec₂
  -- the header copy
  have hLayR' : gh.lay+11 ≤ r := hLayR
  have hCopyLo : gh.lay+3+6 ≤ r+1 := by omega
  have hSrcFit : r+1+6 ≤ lim.space := by omega
  have hLoc0₂ : σ₂.loc 0 = ((r+1 : ℕ) : ℤ) := by simp [σ₂,σ₁,hLoc0]
  have hLoc1₂ : σ₂.loc 1 = ((gh.lay+3 : ℕ) : ℤ) := by simp [σ₂,σ₁,σ₀,frame]
  have hHdr₂ (i : ℕ) (hi : i < 8) : (((r+1+i : ℕ)) : ℤ) ∈ live₂ := by
    have := hExec₂.keeps (hExec₁.keeps (hHdrLive' i hi)); push_cast at this ⊢; exact this
  let μ := out₂.mem
  let st (i : ℕ) : State := ⟨σ₂.loc,l2CopyMem μ (r+1) (gh.lay+3) i⟩
  have hSt0 : σ₂ = st 0 := by
    simp only [st,l2CopyMem_zero]; rfl
  let L : ℕ → Set ℤ := fun i => {z | ∃ c < i, z = ((gh.lay+3+c : ℕ) : ℤ)} ∪ live₂
  have hL0 : L 0 = live₂ := by simp [L]
  have hLs (i : ℕ) : insert ((gh.lay+3+i : ℕ) : ℤ) (L i) = L (i+1) := by
    ext z; simp only [L,Set.mem_insert_iff,Set.mem_union,Set.mem_setOf_eq]
    constructor
    · rintro (h|⟨c,hc,h⟩|h)
      · exact Or.inl ⟨i,by omega,h⟩
      · exact Or.inl ⟨c,by omega,h⟩
      · exact Or.inr h
    · rintro (⟨c,hc,h⟩|h)
      · by_cases hci : c = i
        · subst hci; exact Or.inl h
        · exact Or.inr (Or.inl ⟨c,by omega,h⟩)
      · exact Or.inr (Or.inr h)
  have hLsub (i : ℕ) : live₂ ⊆ L i := Set.subset_union_right
  have hStore (i : ℕ) (hi : 1 ≤ i) (hi6 : i < 6) :
      OracleNativeInitializedExec lim P d (.store (v 1 +' k i) (M (v 0 +' k i))) (st i) (st (i+1))
        ((v 1 +' k i).cost+(M (v 0 +' k i)).cost+1) (L i) (L (i+1)) := by
    rw [← hLs]
    exact l2CopyStoreK (σ := st i) (μ := μ) hCopyLo hi6 rfl hLoc0₂ hLoc1₂ (hLsub i (hHdr₂ i (by omega))) hSrcFit
      hSpaceWord
  have hStore0 : OracleNativeInitializedExec lim P d (.store (v 1) (M (v 0))) σ₂ (st 1)
      ((v 1).cost+(M (v 0)).cost+1) live₂ (L 1) := by
    rw [← hLs,hL0,hSt0]
    exact l2CopyStore0 (σ := st 0) (μ := μ) hCopyLo rfl hLoc0₂ hLoc1₂ (by simpa using hHdr₂ 0 (by omega)) hSrcFit
  have hSet : OracleNativeInitializedExec lim P d (.set 0 (k 0)) (st 6)
      { st 6 with loc := Function.update (st 6).loc 0 ((k 0).val (st 6)) } ((k 0).cost+1) (L 6) (L 6) :=
    .set (by simp [Expr.Safe]; omega) (by simp [OracleNativeExpressionReads])
  have hExec : OracleNativeInitializedExec lim P d (l2FinBody pWrite pFinish) σ₀
      { st 6 with loc := Function.update (st 6).loc 0 ((k 0).val (st 6)) } _ live (L 6) :=
    .seq hE1 (.seq hE2 (.seq hStore0 (.seq (hStore 1 le_rfl (by norm_num))
      (.seq (hStore 2 (by norm_num) (by norm_num)) (.seq (hStore 3 (by norm_num) (by norm_num))
      (.seq (hStore 4 (by norm_num) (by norm_num)) (.seq (hStore 5 (by norm_num) (by norm_num)) hSet)))))))
  -- memory facts
  have hMfar (a : ℕ) (ha : a < gh.lay+3 ∨ gh.lay+9 ≤ a) :
      l2CopyMem μ (r+1) (gh.lay+3) 6 a = out₂.mem a := by
    simp only [l2CopyMem]; rw [if_neg (by omega)]
  have hMcopy (i : ℕ) (hi : i < 6) : l2CopyMem μ (r+1) (gh.lay+3) 6 (gh.lay+3+i) = mem (r+1+i) := by
    simp only [l2CopyMem]; rw [if_pos (by omega)]
    rw [show r+1+(gh.lay+3+i-(gh.lay+3)) = r+1+i by omega]
    show out₂.mem (r+1+i) = mem (r+1+i)
    rw [hSame _ (Or.inl (by omega)),hOut₁ _ (by omega)]
  have hBelow (a : ℕ) (ha : a < bias) (ha' : a < gh.lay+3 ∨ gh.lay+9 ≤ a) :
      l2CopyMem μ (r+1) (gh.lay+3) 6 a = mem a := by
    rw [hMfar a ha',hSame a (Or.inl ha),hOut₁ a ha]
  have hLiveSub : live ⊆ L 6 := fun z hz => hLsub 6 (hExec₂.keeps (hExec₁.keeps hz))
  have hLaid' := l2LaidAt_transport' (mem' := l2CopyMem μ (r+1) (gh.lay+3) 6) hLaid
    (fun z hz hz' => hBelow z (by omega) hz') hLiveSub
  -- the image facts after the write and the fill
  have hAddrN (a : ℕ) : oracleWordAddress bias (a : ℤ) = bias+a := by
    simp only [oracleWordAddress]; omega
  have hAddr (z : ℤ) (hz : 0 ≤ z) : oracleWordAddress bias z = bias+z.toNat := by
    simp only [oracleWordAddress]; omega
  obtain ⟨hPrep₁,hB100,hB101⟩ := hReal out₁.mem hImgVal
  have hMhi (a : ℕ) (ha : bias ≤ a) : l2CopyMem μ (r+1) (gh.lay+3) 6 a = out₂.mem a :=
    hMfar a (Or.inr (by omega))
  have hFar (z : ℤ) (h128 : 128 ≤ z) (hT : z ∉ h2Tracked (T.stage : ℤ) T.width) :
      l2CopyMem μ (r+1) (gh.lay+3) 6 (oracleWordAddress bias z) = out₁.mem (oracleWordAddress bias z) := by
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ z by omega)
    rw [hAddrN,hMhi _ (by omega)]
    apply hSame
    have h128' : 128 ≤ n := by exact_mod_cast h128
    by_cases hlt : n < T.stage
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩)))
    · by_cases hge : T.stage+T.width ≤ n
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
      · exact absurd ⟨n-T.stage,by omega,by push_cast [Nat.cast_sub (show T.stage ≤ n by omega)]; ring⟩ hT
  have hPos : (0 : ℤ) < (2 : ℤ)^(T.w-1) := pow_pos (by norm_num) _
  have hTrackedInit (z : ℤ) (hz : z ∈ h2Tracked (T.stage : ℤ) T.width) :
      ((oracleWordAddress bias z : ℕ) : ℤ) ∈ L 6 ∧
        -(2 : ℤ)^(T.w-1) ≤ l2CopyMem μ (r+1) (gh.lay+3) 6 (oracleWordAddress bias z) ∧
        l2CopyMem μ (r+1) (gh.lay+3) 6 (oracleWordAddress bias z) < (2 : ℤ)^(T.w-1) := by
    obtain ⟨c,hc,rfl⟩ := hz
    have hA : oracleWordAddress bias ((T.stage : ℤ)+(c : ℤ)) = bias+T.stage+c := by
      rw [show (T.stage : ℤ)+(c : ℤ) = ((T.stage+c : ℕ) : ℤ) by push_cast; rfl,hAddrN]; omega
    rw [hA,hMhi _ (by omega),(hStg c hc).1]
    exact ⟨hLsub 6 (hStg c hc).2,by omega,hPos⟩
  have hJobInit (z : ℤ) (hz : z ∈ h2JobCells T.jobs T.total (T.base : ℤ)) :
      ((oracleWordAddress bias z : ℕ) : ℤ) ∈ L 6 ∧
        -(2 : ℤ)^(T.w-1) ≤ l2CopyMem μ (r+1) (gh.lay+3) 6 (oracleWordAddress bias z) ∧
        l2CopyMem μ (r+1) (gh.lay+3) 6 (oracleWordAddress bias z) < (2 : ℤ)^(T.w-1) := by
    obtain ⟨h128,hT⟩ := hJobCells z hz
    obtain ⟨xv,hxv⟩ := hJobImg z hz
    rw [hFar z h128 hT,hAddr z (by omega),hImgVal _ hxv]
    obtain ⟨-,h1,h2⟩ := hImgRange _ hxv
    exact ⟨hLsub 6 (hExec₂.keeps (hLive₁ _ hxv)),h1,h2⟩
  have hInit : ∀ z ∈ h2Footprint T.jobs T.total (T.base : ℤ) (h2Tracked (T.stage : ℤ) T.width),
      ((oracleWordAddress bias z : ℕ) : ℤ) ∈ L 6 ∧
        -(2 : ℤ)^(T.w-1) ≤ l2CopyMem μ (r+1) (gh.lay+3) 6 (oracleWordAddress bias z) ∧
        l2CopyMem μ (r+1) (gh.lay+3) 6 (oracleWordAddress bias z) < (2 : ℤ)^(T.w-1) := by
    have hTop := hLayout.tableTop
    have hBaseLow := hLayout.baseLower
    have hCtlInit (z : ℤ) (h0 : 0 ≤ z) (h1 : z < 128) :
        ((oracleWordAddress bias z : ℕ) : ℤ) ∈ L 6 ∧
          -(2 : ℤ)^(T.w-1) ≤ l2CopyMem μ (r+1) (gh.lay+3) 6 (oracleWordAddress bias z) ∧
          l2CopyMem μ (r+1) (gh.lay+3) 6 (oracleWordAddress bias z) < (2 : ℤ)^(T.w-1) := by
      obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le h0
      have hi : i < 128 := by exact_mod_cast h1
      rw [hAddrN,hMhi _ (by omega)]
      by_cases h100' : i = 100
      · subst h100'
        rw [hSame _ (Or.inr (Or.inl rfl)),hB100]
        obtain ⟨xv,hxv⟩ := h100
        exact ⟨hLsub 6 (hExec₂.keeps (hLive₁ _ hxv)),by omega,by omega⟩
      · by_cases h101' : i = 101
        · subst h101'
          rw [hSame _ (Or.inr (Or.inr (Or.inl rfl))),hB101]
          obtain ⟨xv,hxv⟩ := h101
          exact ⟨hLsub 6 (hExec₂.keeps (hLive₁ _ hxv)),by omega,by omega⟩
        · rw [(hCtl i hi h100' h101').1]
          exact ⟨hLsub 6 (hCtl i hi h100' h101').2,by omega,hPos⟩
    intro z hz
    rcases hz with ((hz | hz) | hz) | hz
    · exact hCtlInit z hz.1 hz.2
    · exact hJobInit z (Or.inl hz)
    · exact hTrackedInit z hz
    · obtain ⟨j,hj,hc⟩ := hz
      rcases hc with hc | hc | hc | hc | ⟨i,hi,hc | hc⟩
      · exact hJobInit z (Or.inr ⟨j,hj,Or.inl hc⟩)
      · exact hJobInit z (Or.inr ⟨j,hj,Or.inr (Or.inl hc)⟩)
      · by_cases h128 : z < 128
        · have := (T.jobs j).b.stateLower
          exact hCtlInit z (by omega) h128
        · exact hJobInit z (Or.inr ⟨j,hj,Or.inr (Or.inr (Or.inl ⟨hc.1,by omega,hc.2⟩))⟩)
      · exact hJobInit z (Or.inr ⟨j,hj,Or.inr (Or.inr (Or.inr (Or.inl hc)))⟩)
      · exact hJobInit z (Or.inr ⟨j,hj,Or.inr (Or.inr (Or.inr (Or.inr ⟨i,hi,hc⟩)))⟩)
      · subst hc; exact hTrackedInit _ (hScat j hj i hi)
  have hPrepM (j : ℕ) (hj : j < T.total) :
      H2VirtualPrepared (T.jobs j) bias (l2CopyMem μ (r+1) (gh.lay+3) 6) (T.base+11*j) := by
    refine (hPrep₁ j hj).transport (fun z hz => ?_)
    obtain ⟨h128,hT⟩ := hPrepCells j hj z hz
    have := hFar (z : ℤ) (by exact_mod_cast h128) hT
    rwa [hAddrN] at this
  refine ⟨T,_,_,L 6,hFacts,?_,hExec,fun z hz => hBelow z (by omega) (Or.inl (by omega)),?_⟩
  · have ht₁' : t₁ ≤ 40*img.length+40 := ht₁
    have ht₂' : t₂ ≤ 13*T.width+2000 := ht₂
    simp only [l2FinTime,h2ImageWriteTime,h2FinishTime,Expr.cost,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil]
    omega
  obtain ⟨-,-,-,-,hLayL',hdr,ragged,lengths,h1,h2,-,-,hs1,hs2,-,hRag,hZero,hL⟩ := hLaid'
  refine ⟨hdr,ragged,lengths,by omega,by omega,hRag,?_,?_,hZero,hL,?_⟩
  · intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    interval_cases i
    · simpa using h1
    · simpa using h2
  · intro i h0 h1'
    have := hLayL' (i+1) (by omega) (by omega)
    push_cast at this ⊢
    convert this using 1; ring
  rw [← hWidthEq]
  refine ⟨T.w,V,bias,lower,bound,T.total,T.jobs,T.base,T.stage,
    h2Footprint T.jobs T.total (T.base : ℤ) (h2Tracked (T.stage : ℤ) T.width),by omega,hw12,hwMax,
    hPre,hV,le_rfl,by omega,hLowerBias,hBiasBound,?_,?_,by omega,hStageTop,hInit,subset_rfl,hLayout,
    ?_,?_,hPrepM,?_,hSum,fun c hc => hTarget c hc,hCharge⟩
  · intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    change l2CopyMem μ (r+1) (gh.lay+3) 6 (gh.lay+1+2+i) = _
    rw [show gh.lay+1+2+i = gh.lay+3+i by omega,hMcopy i (by omega),hSeg i (by simp; omega)]
    interval_cases i <;> rfl
  · intro i h0 h1'
    have := hLayL' (i+3) (by omega) (by omega)
    push_cast at this ⊢
    convert this using 1; ring
  · change l2CopyMem μ (r+1) (gh.lay+3) 6 (bias+100) = _
    rw [hMhi _ (by omega),hSame _ (Or.inr (Or.inl rfl)),hB100]
  · change l2CopyMem μ (r+1) (gh.lay+3) 6 (bias+101) = _
    rw [hMhi _ (by omega),hSame _ (Or.inr (Or.inr (Or.inl rfl))),hB101]
  · intro c hc
    change l2CopyMem μ (r+1) (gh.lay+3) 6 (bias+(T.stage+c)) = _
    rw [hMhi _ (by omega),← Nat.add_assoc]
    exact (hStg c hc).1

/-! ## Glue: the generic steps as L2 stages -/

/-- (glue) The staging step (format E2 → C) as an L2 stage. -/
def H2QDenseLib2.toL2 (ps : PlanStage) (B : H2QBudget) (L : H2QDenseLib2 B.menu) :
    L2Stage (L2Densed ps B) (L2Routed ps B) where
  lib := L.lib
  entry := L.entry
  K := L.C*B.KB+L.C
  N := B.NB
  g pars := L.C*h2Clock B.KB B.NB B.gB pars+L.C
  need := L.need B
  need_poly := L.need_poly B
  spec base P hInst lim d x _ hp hn source plan gh mem live r fr hPre hNeed := by
    obtain ⟨hLaid,hLay,T,hIn,hFacts,hTime,hHi⟩ := hPre
    have hC := hNeed.cells
    have hD := hNeed.depth
    simp only [H2QDenseLib2.need] at hC hD
    obtain ⟨src,spc,aPtr,bPtr,reqPtr,offPtr,-,-,hRF,hSpec,hLo,hPure,-⟩ := id hIn
    have hLoHi := hPure.2.1
    obtain ⟨body,hBody,out,t,live',ht,hExec,hRet,hRec,hLive,hKeep,hOut⟩ :=
      L.spec base P hInst lim d T mem live 0 r fr hIn (by omega) (by omega) hNeed.space
    refine ⟨body,hBody,out,t,live',fr,T.org+T.lo,?_,hExec,hRet,le_rfl,by omega,?_,hRec,hLive,hKeep,
      frontierL2Bd_laidTransport hLaid (fun z hz => hKeep z (by omega)) hExec.keeps,by omega,
      T,hOut,hFacts⟩
    · have h1 : L.C*h2QDenseTime T+L.C ≤
          L.C*h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x)+L.C :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hTime) _
      exact ht.trans (h1.trans (h2Clock_affine L.C L.C B.KB B.NB B.gB _))
    · simp only [H2QDenseLib2.need]; omega

/-- (glue) The tile stage (format C → D) as an L2 stage. -/
def H2QTileLib.toL2 (ps : PlanStage) (B : H2QBudget) (L : H2QTileLib B.menu) :
    L2Stage (L2Routed ps B) (L2Imaged ps B) where
  lib := L.lib
  entry := L.entry
  K := L.C*B.KB+L.C
  N := B.NB
  g pars := L.C*h2Clock B.KB B.NB B.gB pars+L.C
  need := L.need B
  need_poly := L.need_poly B
  spec base P hInst lim d x _ hp hn source plan gh mem live r fr hPre hNeed := by
    obtain ⟨hLaid,hLay,T,hIn,hFacts⟩ := hPre
    have hTime := hFacts.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hCells := hFacts.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hC := hNeed.cells
    have hD := hNeed.depth
    simp only [H2QTileLib.need] at hC hD
    have hRF : r+9 ≤ T.spec := hIn.2.2.1
    have hSL : T.spec+20*T.total ≤ fr := hIn.2.2.2.1
    have hLoFr : T.org+T.lo = fr := hIn.2.2.2.2.1
    obtain ⟨body,hBody,out,t,live',r',fr',ht,hExec,hRet,hFr,hR,hFr',hRec,hLive,hKeep,hOut⟩ :=
      L.spec base P hInst lim d T mem live 0 r fr hIn (by omega) (by omega) hNeed.space
    refine ⟨body,hBody,out,t,live',r',fr',?_,hExec,hRet,hFr,hR,?_,hRec,hLive,hKeep,
      frontierL2Bd_laidTransport hLaid (fun z hz => hKeep z (by omega)) hExec.keeps,by omega,
      T,hOut,hFacts⟩
    · have h1 : L.C*h2QTileTime T+L.C ≤ L.C*h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x)+L.C :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hTime) _
      exact ht.trans (h1.trans (h2Clock_affine L.C L.C B.KB B.NB B.gB _))
    · simp only [H2QTileLib.need]; omega

/-! ## Composition -/

/-- The builder body, frame `slabArgVals x hp fr₀ ++ [stop]`. -/
def l2BuildBody (pLay pRest pFin : ℕ) : Stmt :=
  selectorArenaEmit (v 13) 0 h1Ctx ;;
  .call pLay [k 0,v 13,v 13 +' k 14] 14 ;;
  .call pRest [k 0,v 14,M (v 14)] 15 ;;
  .call pFin [v 15 +' k 1,v 14 +' k 3] 16 ;;
  .set 0 (v 14 +' k 1)

section Build

variable {ps : PlanStage} {B : H2QBudget}

def l2BuildLib (Lay : L2Stage (l2Start ps) (L2Laid ps)) (Rest : L2Stage (L2DPre ps) (L2Imaged ps B))
    (base : ℕ) : Program :=
  [l2BuildBody (base+5+Lay.entry) (base+5+(Lay.lib (base+5)).length+Rest.entry) (base+1),
    l2FinBody (base+2) (base+3),h2ImageWriteBody,h2FinishBody (base+4),fillBody] ++
    Lay.lib (base+5) ++ Rest.lib (base+5+(Lay.lib (base+5)).length)

def l2BuildNeed (Lay : L2Stage (l2Start ps) (L2Laid ps)) (Rest : L2Stage (L2DPre ps) (L2Imaged ps B))
    (pars : List ℕ) : Need :=
  { word := max (Lay.need pars).word (Rest.need pars).word,
    cells := 14+(Lay.need pars).cells+(Rest.need pars).cells,
    depth := max (Lay.need pars).depth (Rest.need pars).depth+4 }

theorem l2BuildNeed_poly (Lay : L2Stage (l2Start ps) (L2Laid ps))
    (Rest : L2Stage (L2DPre ps) (L2Imaged ps B)) : PolyNeedN (l2BuildNeed Lay Rest) := by
  obtain ⟨s₁,k₁,h₁⟩ := Lay.need_poly
  obtain ⟨s₂,k₂,h₂⟩ := Rest.need_poly
  refine ⟨max s₁ s₂+5,max k₁ k₂,fun pars => ?_⟩
  have m₁ := polyBound_mono (le_max_left s₁ s₂) (le_max_left k₁ k₂) pars
  have m₂ := polyBound_mono (le_max_right s₁ s₂) (le_max_right k₁ k₂) pars
  have hs' : polyBound (max s₁ s₂+5) (max k₁ k₂) pars = 32*polyBound (max s₁ s₂) (max k₁ k₂) pars := by
    unfold polyBound; rw [pow_add]; ring
  have hp := h2Q_polyBound_pos (max s₁ s₂) (max k₁ k₂) pars
  obtain ⟨a₁,b₁,c₁⟩ := h₁ pars
  obtain ⟨a₂,b₂,c₂⟩ := h₂ pars
  refine ⟨?_,?_,?_⟩ <;> simp only [l2BuildNeed] <;> omega

theorem l2BuildLib_get {Lay : L2Stage (l2Start ps) (L2Laid ps)} {Rest : L2Stage (L2DPre ps) (L2Imaged ps B)}
    {P : Program} {base : ℕ} (h : Installed P base (l2BuildLib Lay Rest base)) (i : ℕ) (hi : i < 5) :
    P[base+i]? = (l2BuildLib Lay Rest base)[i]? :=
  h i (by simp [l2BuildLib]; omega)

theorem l2BuildLib_lay {Lay : L2Stage (l2Start ps) (L2Laid ps)} {Rest : L2Stage (L2DPre ps) (L2Imaged ps B)}
    {P : Program} {base : ℕ} (h : Installed P base (l2BuildLib Lay Rest base)) :
    Installed P (base+5) (Lay.lib (base+5)) := by
  intro i hi
  have := h (5+i) (by simp [l2BuildLib]; omega)
  rw [← Nat.add_assoc] at this
  rw [this,l2BuildLib,List.append_assoc,List.getElem?_append_right (by simp)]
  simp only [List.length_cons,List.length_nil]
  rw [show 5+i-5 = i by omega,List.getElem?_append_left hi]

theorem l2BuildLib_rest {Lay : L2Stage (l2Start ps) (L2Laid ps)} {Rest : L2Stage (L2DPre ps) (L2Imaged ps B)}
    {P : Program} {base : ℕ} (h : Installed P base (l2BuildLib Lay Rest base)) :
    Installed P (base+5+(Lay.lib (base+5)).length) (Rest.lib (base+5+(Lay.lib (base+5)).length)) := by
  intro i hi
  have := h (5+(Lay.lib (base+5)).length+i) (by simp [l2BuildLib]; omega)
  rw [show base+(5+(Lay.lib (base+5)).length+i) = base+5+(Lay.lib (base+5)).length+i by omega] at this
  rw [this,l2BuildLib,List.getElem?_append_right (by simp; omega)]
  simp only [List.length_append,List.length_cons,List.length_nil]
  congr 1
  omega

theorem l2Clock_build (K₁ N₁ K₂ N₂ K₃ N₃ c : ℕ) (g₁ g₂ g₃ : List ℕ → ℕ) (pars : List ℕ) :
    h2Clock K₁ N₁ g₁ pars+h2Clock K₂ N₂ g₂ pars+53*h2Clock K₃ N₃ g₃ pars+c ≤
      h2Clock (K₁+K₂+53*K₃+c) (max (max N₁ N₂) N₃)
        (fun pars => h2Clock K₁ N₁ g₁ pars+h2Clock K₂ N₂ g₂ pars+53*h2Clock K₃ N₃ g₃ pars+c) pars := by
  classical
  by_cases hR : h2Regular (max (max N₁ N₂) N₃) pars
  · have h1 := h2Regular_mono (le_trans (le_max_left N₁ N₂) (le_max_left _ N₃)) hR
    have h2 := h2Regular_mono (le_trans (le_max_right N₁ N₂) (le_max_left _ N₃)) hR
    have h3 := h2Regular_mono (le_max_right (max N₁ N₂) N₃) hR
    simp only [h2Clock,hR,h1,h2,h3,ite_true,Nat.add_zero]
    have hpos : 1 ≤ h2Env pars+1 := by omega
    generalize h2Env pars+1 = e at *
    have : (K₁+K₂+53*K₃+c)*e = K₁*e+K₂*e+53*(K₃*e)+c*e := by ring
    rw [this]
    have : c ≤ c*e := Nat.le_mul_of_pos_right _ hpos
    omega
  · have h := Nat.le_add_left
      (h2Clock K₁ N₁ g₁ pars+h2Clock K₂ N₂ g₂ pars+53*h2Clock K₃ N₃ g₃ pars+c)
      ((K₁+K₂+53*K₃+c)*(h2Env pars+1))
    refine h.trans (le_of_eq ?_)
    simp only [h2Clock,hR,ite_false]

def l2BuildG (Lay : L2Stage (l2Start ps) (L2Laid ps)) (Rest : L2Stage (L2DPre ps) (L2Imaged ps B))
    (pars : List ℕ) : ℕ :=
  h2Clock Lay.K Lay.N Lay.g pars+h2Clock Rest.K Rest.N Rest.g pars+53*h2Clock B.KB B.NB B.gB pars+3000

set_option maxRecDepth 100000 in
theorem l2FinTime_arith {a b c e : ℕ} (h : a ≤ 40*(b+2)+40+(13*c+2000)+200) (hb : b ≤ e)
    (hc : c ≤ e) : a ≤ 53*e+2400 := by omega

set_option maxRecDepth 100000 in
theorem l2Build_arith {c1 a1 a2 a3 a4 t₁ t₂ t₃ A R E : ℕ} (hc1 : c1 ≤ 72) (h1 : a1 ≤ 10)
    (h2 : a2 ≤ 10) (h3 : a3 ≤ 10) (h4 : a4 ≤ 10) (ht₁ : t₁ ≤ A) (ht₂ : t₂ ≤ R)
    (ht₃ : t₃ ≤ 53*E+2400) :
    c1+((a1+2+t₁)+((a2+2+t₂)+((a3+2+t₃)+(a4+1)))) ≤ A+R+53*E+3000 := by omega

set_option maxHeartbeats 4000000 in
/-- (glue) The builder from the layout stage and the rest of the chain. -/
def l2Builder (Lay : L2Stage (l2Start ps) (L2Laid ps)) (Rest : L2Stage (L2DPre ps) (L2Imaged ps B)) :
    L2BBuilder ps where
  lib := l2BuildLib Lay Rest
  entry := 0
  K := Lay.K+Rest.K+53*B.KB+3000
  W := B.W
  N := max (max Lay.N Rest.N) B.NB
  g := l2BuildG Lay Rest
  need := l2BuildNeed Lay Rest
  need_poly := l2BuildNeed_poly Lay Rest
  spec base P hInst lim d x _ hp hn source mem live fr plan stop hIn hNeed := by
    set pars := foldedScratchOracleTask.pars x with hpars
    have hNW := hNeed.word
    have hNC := hNeed.cells
    have hNS := hNeed.space
    have hND := hNeed.depth
    simp only [l2BuildNeed] at hNW hNC hND
    -- code
    have hBodyP : P[base+0]? = some (l2BuildBody (base+5+Lay.entry)
        (base+5+(Lay.lib (base+5)).length+Rest.entry) (base+1)) := by
      simpa [l2BuildLib] using l2BuildLib_get hInst 0 (by omega)
    have hFinP : P[base+1]? = some (l2FinBody (base+2) (base+3)) := by
      simpa [l2BuildLib] using l2BuildLib_get hInst 1 (by omega)
    have hWriteP : P[base+2]? = some h2ImageWriteBody := by
      simpa [l2BuildLib] using l2BuildLib_get hInst 2 (by omega)
    have hFinishP : P[base+3]? = some (h2FinishBody (base+4)) := by
      simpa [l2BuildLib] using l2BuildLib_get hInst 3 (by omega)
    have hFillP : P[base+4]? = some fillBody := by
      simpa [l2BuildLib] using l2BuildLib_get hInst 4 (by omega)
    have hInstLay := l2BuildLib_lay hInst
    have hInstRest := l2BuildLib_rest hInst
    -- the context write (as in H1)
    have hLen : (slabArgVals x hp fr ++ [(stop : ℤ)]).length = 14 := by
      simp [slabArgVals,foldedScratchOracleTask]
    have hLoc13 : frame (slabArgVals x hp fr ++ [(stop : ℤ)]) 13 = (stop : ℤ) := by
      simp [frame,slabArgVals,foldedScratchOracleTask]
    have hEnds := selectorArenaEmit_ends (P := P) (d := d) (slabArgVals x hp fr ++ [(stop : ℤ)])
      (v 13) stop 0 h1Ctx (slabArgVals x hp fr ++ [(stop : ℤ)]) mem (by rw [hLen]; rfl)
      (by simp [h1Ctx]; omega) hNS (fun m => ⟨trivial,hLoc13⟩) (by
        intro i hi m
        have hi' : i < 14 := by simpa [h1Ctx] using hi
        simp only [h1Ctx,List.getElem_map,List.getElem_range]
        refine ⟨trivial,?_⟩
        change List.getD _ i 0 = _
        rw [List.getD_eq_getElem _ _ (by omega)]
        rfl)
    obtain ⟨σ1,c1,hE1,hc1,hSeg1,hSame1⟩ := hEnds
    obtain ⟨r1,hI1,hSpan1⟩ := h1_emit_initialized (r := live) hE1
      (by simp [h1Ctx,oracleNativeRegisterExpr])
    have hr1 : live ⊆ r1 := hI1.keeps
    have hσ1 := h1_emit_loc hE1
    have hc1' : c1 ≤ 72 := hc1.trans (by rfl)
    have hSpan1' : oracleLightDenseSpan r1 stop 14 := by
      intro i a b
      have h := hSpan1 i a (by simpa [h1Ctx] using b)
      change frame (slabArgVals x hp fr ++ [(stop : ℤ)]) 13+((0 : ℕ) : ℤ)+i ∈ r1 at h
      rw [hLoc13] at h
      simpa using h
    have hMem1 : ∀ z < stop, σ1.mem z = mem z := fun z hz => hSame1 z (Or.inl hz)
    have hSeg1' : Seg σ1.mem stop (passContext x hp fr stop) := by
      intro i hi
      have h := hSeg1 i hi
      rw [Nat.add_zero] at h
      exact h
    have hIn1 : StageInput ps x hp lim source σ1.mem r1 fr plan stop :=
      h1_stageInput_transport hIn (fun z hz _ => hMem1 z hz) hr1
    have hv13 : σ1.loc 13 = stop := by rw [hσ1,Function.update_of_ne (by norm_num)]; exact hLoc13
    -- B1
    let gh0 : L2Ghost := ⟨fr,stop,0⟩
    have hPre0 : l2Start ps lim x hp hn source plan gh0 σ1.mem r1 stop (stop+14) :=
      ⟨rfl,rfl,hIn1,hSeg1',hSpan1'⟩
    have hLayNeed : (Lay.need pars).Ok lim (stop+14) (d+1) :=
      ⟨le_trans (by exact_mod_cast le_max_left _ _) hNW,by omega,hNS,by omega⟩
    obtain ⟨body₁,hBody₁,out₁,t₁,live₁,r₁,fr₁,ht₁,hExec₁,hRet₁,hFr₁,hR₁,hFr₁',hRec₁,hLive₁,hKeep₁,
      hPost₁⟩ := Lay.spec (base+5) P hInstLay lim (d+1) x hp hn source plan gh0 σ1.mem r1 stop
        (stop+14) hPre0 hLayNeed
    have hFr₁'' : fr₁ ≤ stop+14+(Lay.need pars).cells := hFr₁'
    have hLay11 : r₁+11 ≤ fr₁ := hPost₁.2
    let σ2 : State := ⟨Function.update σ1.loc 14 (out₁.loc 0),out₁.mem⟩
    have hStopW : ((stop+14 : ℕ) : ℤ) ≤ lim.word := by
      have : ((stop+14 : ℕ) : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast (show stop+14 ≤ lim.space by omega)
      linarith
    have hCall1 : OracleNativeInitializedExec lim P d (.call (base+5+Lay.entry) [k 0,v 13,v 13 +' k 14] 14)
        σ1 σ2 ((([k 0,v 13,v 13 +' k 14] : List Expr).map Expr.cost).sum+2+t₁) r1 live₁ := by
      refine .call ?_ (by simp [OracleNativeExpressionReads]) hBody₁ (by omega) ?_
      · intro e he
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl <;> simp [Expr.Safe,Expr.val,Op.eval,hv13]
        · omega
        · constructor
          · omega
          · rw [abs_of_nonneg (by omega)]; push_cast at hStopW; omega
      · have hArgs : ([k 0,v 13,v 13 +' k 14] : List Expr).map (·.val σ1) =
            [0,(stop : ℤ),((stop+14 : ℕ) : ℤ)] := by
          simp [Expr.val,Op.eval,hv13]
        rw [hArgs]
        exact hExec₁
    -- B2/B3 ⋙ stage ⋙ tiles
    let gh1 : L2Ghost := ⟨fr,stop,r₁⟩
    have hPre1 : L2DPre ps lim x hp hn source plan gh1 out₁.mem live₁ r₁ fr₁ :=
      ⟨rfl,hPost₁.1,hPost₁.2⟩
    have hRestNeed : (Rest.need pars).Ok lim fr₁ (d+1) :=
      ⟨le_trans (by exact_mod_cast le_max_right _ _) hNW,by omega,hNS,by omega⟩
    obtain ⟨body₂,hBody₂,out₂,t₂,live₂,r₂,fr₂,ht₂,hExec₂,hRet₂,hFr₂,hR₂,hFr₂',hRec₂,hLive₂,hKeep₂,
      hPost₂⟩ := Rest.spec _ P hInstRest lim (d+1) x hp hn source plan gh1 out₁.mem live₁ r₁ fr₁
        hPre1 hRestNeed
    have hFr₂'' : fr₂ ≤ fr₁+(Rest.need pars).cells := hFr₂'
    let σ3 : State := ⟨Function.update σ2.loc 15 (out₂.loc 0),out₂.mem⟩
    have hLoc14 : σ2.loc 14 = r₁ := by simp [σ2,hRet₁]
    have hCall2 : OracleNativeInitializedExec lim P d
        (.call (base+5+(Lay.lib (base+5)).length+Rest.entry) [k 0,v 14,M (v 14)] 15)
        σ2 σ3 ((([k 0,v 14,M (v 14)] : List Expr).map Expr.cost).sum+2+t₂) live₁ live₂ := by
      refine .call ?_ ?_ hBody₂ (by omega) ?_
      · intro e he
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl <;> simp [Expr.Safe,Expr.val,Limits.Addr,hLoc14] <;> omega
      · intro e he
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl <;> simp [OracleNativeExpressionReads,Expr.val,hLoc14]
        exact hLive₁
      · have hArgs : ([k 0,v 14,M (v 14)] : List Expr).map (·.val σ2) = [0,(r₁ : ℤ),(fr₁ : ℤ)] := by
          simp only [List.map_cons,List.map_nil,Expr.val,hLoc14]
          change [((0 : ℕ) : ℤ),(r₁ : ℤ),out₁.mem (r₁ : ℤ).toNat] = _
          rw [Int.toNat_natCast,hRec₁]
          rfl
        rw [hArgs]
        exact hExec₂
    -- the final body
    obtain ⟨T,out₃,t₃,live₃,hFacts,ht₃,hExec₃,hKeep₃,hBuilt⟩ :=
      frontierL2Bd_fin (d := d+1) hWriteP hFinishP hFillP (by omega) hPost₂
    let σ4 : State := ⟨Function.update σ3.loc 16 (out₃.loc 0),out₃.mem⟩
    have hLoc14' : σ3.loc 14 = r₁ := by simp [σ3,hLoc14]
    have hLoc15 : σ3.loc 15 = r₂ := by simp [σ3,hRet₂]
    have hCall3 : OracleNativeInitializedExec lim P d (.call (base+1) [v 15 +' k 1,v 14 +' k 3] 16)
        σ3 σ4 ((([v 15 +' k 1,v 14 +' k 3] : List Expr).map Expr.cost).sum+2+t₃) live₂ live₃ := by
      refine .call ?_ (by simp [OracleNativeExpressionReads]) hFinP (by omega) ?_
      · intro e he
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl <;> simp [Expr.Safe,Expr.val,Op.eval,hLoc14',hLoc15] <;>
          (refine ⟨by omega,?_⟩; rw [abs_of_nonneg (by omega)]; omega)
      · have hArgs : ([v 15 +' k 1,v 14 +' k 3] : List Expr).map (·.val σ3) =
            [((r₂+1 : ℕ) : ℤ),((r₁+3 : ℕ) : ℤ)] := by
          simp [Expr.val,Op.eval,hLoc14',hLoc15]
        rw [hArgs]
        exact hExec₃
    have hLoc14'' : σ4.loc 14 = r₁ := by simp [σ4,hLoc14']
    have hCall4 : OracleNativeInitializedExec lim P d (.set 0 (v 14 +' k 1)) σ4
        { σ4 with loc := Function.update σ4.loc 0 ((v 14 +' k 1).val σ4) } ((v 14 +' k 1).cost+1)
        live₃ live₃ := by
      refine .set ?_ (by simp [OracleNativeExpressionReads])
      simp [Expr.Safe,Expr.val,Op.eval,hLoc14'']
      refine ⟨by omega,?_⟩
      rw [abs_of_nonneg (by omega)]
      omega
    -- clock facts
    have hTile : h2QTileTime T ≤ h2Clock B.KB B.NB B.gB pars := hFacts.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hWidth : T.width ≤ h2Clock B.KB B.NB B.gB pars := hFacts.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hHiLo : T.hi-T.lo ≤ h2QTileTime T := by unfold h2QTileTime; omega
    have ht₃' : t₃ ≤ 53*h2Clock B.KB B.NB B.gB pars+2400 := by
      have h3 : t₃ ≤ 40*(T.hi-T.lo+2)+40+(13*T.width+2000)+200 := ht₃
      exact l2FinTime_arith h3 (hHiLo.trans hTile) hWidth
    have hClk := l2Clock_build Lay.K Lay.N Rest.K Rest.N B.KB B.NB 3000 Lay.g Rest.g B.gB pars
    refine ⟨l2BuildBody (base+5+Lay.entry) (base+5+(Lay.lib (base+5)).length+Rest.entry) (base+1),
      hBodyP,_,_,live₃,r₁+1,?_,.seq hI1 (.seq hCall1 (.seq hCall2 (.seq hCall3 hCall4))),?_,?_,?_⟩
    · have h1c : (([k 0,v 13,v 13 +' k 14] : List Expr).map Expr.cost).sum ≤ 10 := by simp [Expr.cost]
      have h2c : (([k 0,v 14,M (v 14)] : List Expr).map Expr.cost).sum ≤ 10 := by simp [Expr.cost]
      have h3c : (([v 15 +' k 1,v 14 +' k 3] : List Expr).map Expr.cost).sum ≤ 10 := by
        simp [Expr.cost]
      have h4c : (v 14 +' k 1).cost ≤ 10 := by simp [Expr.cost]
      have ht₁' : t₁ ≤ h2Clock Lay.K Lay.N Lay.g pars := ht₁
      have ht₂' : t₂ ≤ h2Clock Rest.K Rest.N Rest.g pars := ht₂
      refine le_trans ?_ hClk
      exact l2Build_arith hc1' h1c h2c h3c h4c ht₁' ht₂' ht₃'
    · simp [Expr.val,Op.eval,hLoc14'']
    · intro z hz
      change out₃.mem z = mem z
      rw [hKeep₃ z (show z < r₁ by omega),hKeep₂ z (by omega),hKeep₁ z (by omega)]
      exact hMem1 z hz
    · refine hBuilt.mono le_rfl (h2Clock_mono (by omega)
        (le_trans (le_max_right _ _) le_rfl) ?_)
      show h2Clock B.KB B.NB B.gB pars ≤ l2BuildG Lay Rest pars
      unfold l2BuildG
      omega

end Build

/-- (composition) The builder from the parts. -/
theorem frontierL2P_build_of_parts : type_of% @frontierL2P_build := fun ps => by
  obtain ⟨Lay⟩ := frontierL2Bd_lay ps
  obtain ⟨B,⟨D⟩⟩ := frontierL2Bd_dense ps
  obtain ⟨Ls⟩ := H2QS.frontierH2Q2_stage_done B.menu
  obtain ⟨Lt⟩ := frontierH2C5Q_tiles_done B.menu
  exact ⟨l2Builder Lay (D.seq ((Ls.toL2 ps B).seq (Lt.toL2 ps B)))⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2P_build_of_parts

end

/-! ### merged from `FrontierL2_Build_Dense` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 builder, part `dense` (B2 + B3): sub-skeleton

`frontierL2Bd_dense ps : ∃ B, Nonempty (L2Stage (L2DPre ps) (L2Densed ps B))` writes format E2
for jobs `T`. It proves `L2Facts B T`. The only non-generic clause of `L2Facts` is the sum
identity `Σ_j contribution(stage+c) = l2RaggedValue c`. This file splits that identity off
through a cover certificate:

* **pieces** (definitions): for a valid ragged request `ρ = (job,side,degree)` and a cyclic
  start `s`, `l2Piece ρ s` is the right-hand side summand of `frontierL2P_cyclicSplit`
  instantiated at the request's endpoint operands. These are exactly the lets of
  `physicalFullFoldRunFactors` (source-gated) and `selectorLowSourceGatedRegionalFoldFactors`.
  The window width is `l2Win = ⌊(36M+24)/25⌋` (the B4 decision). Each piece is the degree-`i`
  coefficient of one restricted read `lowWindowRestrictedMixedRead (l2Inside ρ s) (l2Cap ρ)
  (l2Labels ρ) (l2Comp ρ s)`. `selectorLowGroupedPaddedTile_coeff` evaluates exactly this as a
  tile entry, with A = degree selector (rows: labels) and B = degree-stored panel (cols: the
  components `l2Comp`, the B2 bank).
* `L2Cover`: the scheduled entries `(t,a)` map to valid requests. Entry targets are the
  ragged slots, and the entries of each request sum to `l2Read ρ`.
* `L2DFacts`: `L2Facts` with the sum clause replaced by `L2Cover`. The bridge
  `L2DFacts.toFacts` is proved from `frontierL2D_cover`.

## Parts

| part | content | size |
|---|---|---|
| `frontierL2D_split` | `l2Read ρ = Σ_s l2Piece ρ s` (for `0 < k`, `W ≤ k`): unfold the endpoint factors, then `frontierL2P_cyclicSplit` with the `PlanRegional` facts of `PlanGood` | M |
| `frontierL2D_cover` | `L2Cover ⇒ Σ_t contribution(stage+c) = l2RaggedValue c` (regroup by request) | S/M |
| `frontierL2D_pieceTile` | a padded selector/stored tile entry whose row labels/column component are those of `(ρ,s)` has value `l2Piece ρ s` (instantiation of `selectorLowGroupedPaddedTile_coeff`) | S |
| `frontierL2D_write` | code + cost: an `L2Stage (L2DPre ps) (L2DDensed ps B)` | XL |

`frontierL2D_write` needs the concrete job family, and only then a finer split. The recommended
internal split is:
1. B2 bank stage: for every operand class (endpoints with equal bands, blocks, run and shifts
   share `l2Comp`), side, cyclic start and group key, the stored column vectors over the
   window coordinates.
2. B3: selectors (rows = endpoints of the class with that group key), request/offset lists
   (target `stage + selectorLowRaggedTarget`), and the job decision. This step writes E2 and
   proves `L2Cover` from `frontierL2D_split` and `frontierL2D_pieceTile`.
3. Cost math: `frontierL2P_levelStartup`, `frontierH2C5B_prodClock`, `frontierL2Bd_widthEnv`.
   The open risk 1 of FRONTIER_L2.md (cost from `PlanGood` alone) lives here.

Degenerate case: if `outer = 0` (that is, `mid = 0`) there are no cyclic starts, and the requests
(`cutoff 0 = 1`) must be served by jobs that are not split.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial

noncomputable section

/-! ## Pieces -/

section Pieces

variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
  (plan : Plan x hp)

/-- The window width of the B4 decision. -/
def l2Win : ℕ := (36*mid x hp+24)/25

/-- A valid ragged request `(job,side,degree)`. -/
def L2Req : Type := {ρ : ℕ × Bool × ℕ // ρ.1 < l2Jobs x hp plan ∧ ρ.2.2 < l2Active x hp plan ρ.1}

variable {x hp plan}

omit [NeZero x.p] in
theorem L2Req.copies_pos (ρ : L2Req x hp plan) : 0 < l2Copies x hp plan := by
  rcases Nat.eq_zero_or_pos (l2Copies x hp plan) with h|h
  · have := ρ.2.1; simp [l2Jobs,h] at this
  · exact h

theorem L2Req.mod_lt (ρ : L2Req x hp plan) : ρ.1.1%l2Copies x hp plan < l2Copies x hp plan :=
  Nat.mod_lt _ ρ.copies_pos

theorem L2Req.div_lt (ρ : L2Req x hp plan) : ρ.1.1/l2Copies x hp plan < slabWidth x hp :=
  (Nat.div_lt_iff_lt_mul ρ.copies_pos).2 ρ.2.1

/-- The copy `(channel,i,j)` of a request. -/
def L2Req.copy (ρ : L2Req x hp plan) :=
  (l2Rank x hp plan).symm ⟨ρ.1.1%l2Copies x hp plan,ρ.mod_lt⟩

/-- The endpoint of a request. -/
def L2Req.endpoint (ρ : L2Req x hp plan) : Fin (x.len*(2*(mid x hp+outer x hp)+1)) :=
  ⟨ρ.1.1/l2Copies x hp plan,ρ.div_lt⟩

variable (x hp plan)

/-- The operand data of the request's endpoint factor (the lets of
`physicalFullFoldRunFactors` with `sourceGates`, and of
`selectorLowSourceGatedRegionalFoldFactors`): the cropped raw operand pair, the two blocks, the
normal vectors and the signs. -/
def l2Ops (ρ : L2Req x hp plan) :
    ((WalshOperandWords (mid x hp+outer x hp) → ℤ) × (WalshOperandWords (mid x hp+outer x hp) → ℤ)) ×
    (WalshBandBlock (mid x hp) (outer x hp) × WalshBandBlock (mid x hp) (outer x hp)) ×
    ((Fin (outer x hp) → Bool) × (Fin (outer x hp) → Bool)) ×
    ((Fin (outer x hp) → Bool) × (Fin (outer x hp) → Bool)) :=
  let M := mid x hp
  let k := outer x hp
  let p := (finProdFinEquiv (m := x.len) (n := 2*(M+k)+1)).symm ρ.endpoint
  let layout := oracleUnitPackedLayout x p.1.val hp
  let run : ℤ := (p.2.val : ℤ)-((M+k : ℕ) : ℤ)
  let good := selectorPhysicalGoodCatalog M k
  let order := selectorPhysicalSortedSuffixRank good
  let width := selectorPhysicalBandWidth good
  let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
  let pos := layout.positions source hn
  let l := (finProdFinEquiv pos.1).val
  let r := (finProdFinEquiv pos.2).val
  let QL := order.symm ⟨l%width,Nat.mod_lt _ hw⟩
  let QR := order.symm ⟨r%width,Nat.mod_lt _ hw⟩
  let pair := deterministicBinaryLocatorMatrices M k Finset.univ
  let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction pair.2 QL.1.val)ᵀ *ᵥ
    walshVectorEquiv k QR.2.2)
  let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction pair.2 QR.1.val)ᵀ *ᵥ
    walshVectorEquiv k QL.2.2)
  let raw := walshRegionalSourceGatedOperands good pair.1 pair.2
    (layout.physicalWalshBand false source good order (l/width))
    (layout.physicalWalshBand true source good order (r/width))
    plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR ρ.copy.2.1 ρ.copy.2.2 run
  ⟨raw,(QL.1.val,QR.1.val),(QL.2.1,QR.2.1),(signsL,signsR)⟩

/-- The side's raw half (the `raw` let of `frontierL2P_cyclicSplit`). -/
def l2Raw (ρ : L2Req x hp plan) : AlignedRawHalf (mid x hp) (outer x hp) → ℤ :=
  let o := l2Ops x hp hn source plan ρ
  let eL := (binaryLocatorIndex (mid x hp) (outer x hp) o.2.1.1).symm
  let eR := (binaryLocatorIndex (mid x hp) (outer x hp) o.2.1.2).symm
  if ρ.1.2.1 then fun a => o.1.2 (a.1 ∘ eR,a.2 ∘ eL) else fun a => o.1.1 (a.1 ∘ eL,a.2 ∘ eR)

/-- The labels of the request (rows of the selector). -/
def l2Labels (ρ : L2Req x hp plan) : Fin (outer x hp) ⊕ Fin (outer x hp) → Bool × Bool :=
  let o := l2Ops x hp hn source plan ρ
  let labelsL : Fin (outer x hp) → Bool × Bool := fun j => (o.2.2.1.1 j,o.2.2.2.1 j)
  let labelsR : Fin (outer x hp) → Bool × Bool := fun j => (o.2.2.1.2 j,o.2.2.2.2 j)
  if ρ.1.2.1 then Sum.elim labelsR labelsL else Sum.elim labelsL labelsR

/-- The opposite axis of the request's channel. -/
def l2Opp (ρ : L2Req x hp plan) : Bool := selectorLowCyclicChannelAxis ρ.1.2.1 ρ.copy.1.val

/-- The leftover budget `M/2 - used` of the request's channel. -/
def l2Rem (ρ : L2Req x hp plan) : ℕ :=
  mid x hp/2-selectorLowChannelAxisUsed ρ.1.2.1 (l2Opp x hp plan ρ) ρ.copy.1.val

/-- The window cap of the request. -/
def l2Cap (ρ : L2Req x hp plan) : ℕ := l2Rem x hp plan ρ*l2Win x hp/outer x hp

variable [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)

/-- The window sites of cyclic start `s`. -/
def l2Inside (ρ : L2Req x hp plan) (s : Fin (outer x hp)) : Fin (outer x hp) ⊕ Fin (outer x hp) → Prop :=
  fun i => i ∈ selectorLowMixedCyclicSites hW (l2Opp x hp plan ρ) s

instance (ρ : L2Req x hp plan) (s : Fin (outer x hp)) : DecidablePred (l2Inside x hp plan hW ρ s) :=
  fun i => inferInstanceAs (Decidable (i ∈ selectorLowMixedCyclicSites hW (l2Opp x hp plan ρ) s))

/-- The cyclic component of the channel root at start `s` (a column of the B2 bank). -/
def l2Comp (ρ : L2Req x hp plan) (s : Fin (outer x hp)) : LowRunOuterLetters (outer x hp) → ℤ[X] :=
  selectorLowCyclicComponent (budget := l2Rem x hp plan ρ) hW (l2Opp x hp plan ρ) s
    (lowRunChannelRoot ρ.1.2.1 (l2Raw x hp hn source plan ρ) ρ.copy.1.val)

/-- The piece of request `ρ` at cyclic start `s`. -/
def l2Piece (ρ : L2Req x hp plan) (s : Fin (outer x hp)) : ℤ :=
  (lowWindowRestrictedMixedRead (l2Inside x hp plan hW ρ s) (l2Cap x hp plan ρ)
    (l2Labels x hp hn source plan ρ) (l2Comp x hp hn source plan hW ρ s)).coeff ρ.1.2.2

end Pieces

/-! ## The math parts -/

/-- (split, M) Each ragged read is the sum of its `k` pieces. Proof: unfold `l2Read`,
`oracleLightPhysicalLowEndpointFactors`, `physicalFullFoldRunFactors` (source-gated) and
`selectorLowSourceGatedRegionalFoldFactors`; the raw operands are `walshRegionalCrop`s
(`walshRegionalSourceGatedOperands`), so `frontierL2P_cyclicSplit` applies with the disjoint
cover and the half caps of `PlanRegional` (the last conjunct of `PlanGood`). -/
theorem frontierL2D_split {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) {plan : Plan x hp} {pairC : ℕ} (hGood : PlanGood x hp plan pairC)
    [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp) (ρ : L2Req x hp plan) :
    l2Read x hp hn source plan ρ.1.1 ρ.1.2.1 ρ.1.2.2 =
      ∑ s : Fin (outer x hp), l2Piece x hp hn source plan hW ρ s := by
  sorry

/-- The scheduled entries `(t,a)`, `a < count` of job `t`. -/
abbrev L2Entry {w : ℕ} (jobs : ℕ → SelectorTileScheduledJob w) (total : ℕ) : Type :=
  Σ t : Fin total, Fin (jobs t.val).b.count

/-- The value of a scheduled entry. -/
def l2EntryValue {w : ℕ} {jobs : ℕ → SelectorTileScheduledJob w} {total : ℕ}
    (e : L2Entry jobs total) : ℤ :=
  ((jobs e.1.val).A*(jobs e.1.val).B) ((jobs e.1.val).rows e.2.val) ((jobs e.1.val).cols e.2.val)

open Classical in
/-- The cover certificate: every scheduled entry serves one valid request, scatters to its
ragged slot, and the entries of each request sum to its read. -/
def L2Cover (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) {w : ℕ} (jobs : ℕ → SelectorTileScheduledJob w) (total stage : ℕ) : Prop :=
  ∃ req : L2Entry jobs total → L2Req x hp plan,
    (∀ e, (jobs e.1.val).scatter.base+(jobs e.1.val).request e.2.val =
      (stage : ℤ)+(selectorLowRaggedTarget (l2Active x hp plan) (req e).1.1 (req e).1.2.1
        (req e).1.2.2 : ℕ)) ∧
    ∀ ρ, ∑ e ∈ Finset.univ.filter (fun e => req e = ρ), l2EntryValue e =
      l2Read x hp hn source plan ρ.1.1 ρ.1.2.1 ρ.1.2.2

/-- (cover, S/M) The cover certificate gives the staging sums. Proof: write
`contribution (stage+c)` as the sum over entries with target `c`, group by request
(`Finset.sum_fiberwise`), and compare with the definition of `l2RaggedValue` (its triple sum
runs over exactly the valid requests). -/
theorem frontierL2D_cover {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {w : ℕ} {jobs : ℕ → SelectorTileScheduledJob w}
    {total stage : ℕ} (h : L2Cover x hp hn source plan jobs total stage) (c : ℕ) :
    ∑ j ∈ Finset.range total, (jobs j).contribution ((stage : ℤ)+c) =
      l2RaggedValue x hp hn source plan c := by
  sorry

/-- (pieceTile, S) A padded selector/stored tile evaluates pieces: if row `r` carries the
labels of `ρ`, column `j` the component of `(ρ,s)` at degree `ρ.degree`, and the group key is
the labels' key, then a scheduled entry at `(r,j)` has value `l2Piece ρ s`. Instantiate
`selectorLowGroupedPaddedTile_coeff`. -/
theorem frontierL2D_pieceTile {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    {w rows inner cols : ℕ} (J : SelectorTileScheduledJob w) (ρ : L2Req x hp plan)
    (s : Fin (outer x hp))
    (coordinate : Fin inner ≃
      LowWindowCoordinate {u // l2Inside x hp plan hW ρ s u} (l2Cap x hp plan ρ))
    (labels : Fin rows → Fin (outer x hp) ⊕ Fin (outer x hp) → Bool × Bool)
    (raw : Fin cols → LowRunOuterLetters (outer x hp) → ℤ[X]) (degree : Fin cols → ℕ)
    (hRows : rows ≤ J.p.rows^J.p.depth) (hInner : inner ≤ J.p.inner^J.p.depth)
    (hCols : cols ≤ J.p.cols^J.p.depth)
    (hA : J.A = selectorLowGroupedPaddedMatrix
      (selectorLowGroupedDegreeSelector (l2Inside x hp plan hW ρ s) (l2Cap x hp plan ρ) coordinate labels))
    (hB : J.B = selectorLowGroupedPaddedMatrix
      (selectorLowGroupedDegreeStored (l2Inside x hp plan hW ρ s) (l2Cap x hp plan ρ) coordinate
        (lowWindowMixedGroupKey (l2Inside x hp plan hW ρ s) (l2Labels x hp hn source plan ρ)) raw degree))
    (r : Fin rows) (j : Fin cols) (hLab : labels r = l2Labels x hp hn source plan ρ)
    (hRaw : raw j = l2Comp x hp hn source plan hW ρ s) (hDeg : degree j = ρ.1.2.2)
    (t : ℕ) (ht : t < J.b.count)
    (hr : J.rows t = finFunctionFinEquiv.symm (Fin.castLE hRows r))
    (hc : J.cols t = finFunctionFinEquiv.symm (Fin.castLE hCols j)) :
    (J.A*J.B) (J.rows t) (J.cols t) = l2Piece x hp hn source plan hW ρ s := by
  sorry

/-! ## The facts with the cover certificate, and the bridge -/

/-- `L2Facts` with the sum clause replaced by the cover certificate. -/
def L2DFacts (B : H2QBudget) (T : H2QTiles) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) : Prop :=
  12 ≤ T.w ∧ T.w ≤ h2WMax B.W (foldedScratchOracleTask.pars x) ∧ T.width = l2Packed x hp plan ∧
  128 ≤ T.stage ∧ (T.stage : ℤ)+T.width < (2 : ℤ)^(T.w-1) ∧
  (∀ z ∈ h2JobCells T.jobs T.total T.base, 128 ≤ z ∧ z ∉ h2Tracked T.stage T.width) ∧
  (∀ j < T.total, ∀ z ∈ h2PreparedCells (T.jobs j) (T.base+11*j),
    128 ≤ z ∧ (z : ℤ) ∉ h2Tracked T.stage T.width) ∧
  (∀ j < T.total, ∀ i < (T.jobs j).b.count,
    (T.jobs j).scatter.base+(T.jobs j).request i ∈ h2Tracked T.stage T.width) ∧
  SelectorTileScheduledLayout T.jobs T.base T.total (h2Tracked T.stage T.width) ∧
  L2Cover x hp hn source plan T.jobs T.total T.stage ∧
  (∀ c < T.width, h2QSigned T.w (l2RaggedValue x hp hn source plan c)) ∧
  7+(∑ j ∈ Finset.range T.total, selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel) ≤
    h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x) ∧
  h2QTileTime T ≤ h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x) ∧
  T.width ≤ h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x) ∧
  h2QTileCells T ≤ B.R (foldedScratchOracleTask.pars x)

/-- (glue, proved) The bridge to `L2Facts`. -/
theorem L2DFacts.toFacts {B : H2QBudget} {T : H2QTiles} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp}
    (h : L2DFacts B T x hp hn source plan) : L2Facts B T x hp hn source plan := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,fun c _ => frontierL2D_cover h10 c,h11,h12,h13,h14,h15⟩

/-- Postcondition of the dense writer, with the cover certificate. -/
def L2DDensed (ps : PlanStage) (B : H2QBudget) : L2Pred := fun lim x _ hp hn source plan gh mem live r fr =>
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  ∃ T : H2QTiles, H2QDenseIn2 B.menu T lim mem live r fr ∧ L2DFacts B T x hp hn source plan ∧
    h2QDenseTime T ≤ h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x) ∧
    T.org+T.hi ≤ fr+B.R (foldedScratchOracleTask.pars x)

/-- Weaken the postcondition of an L2 stage. -/
def L2Stage.mapPost {Pre Post Post' : L2Pred} (S : L2Stage Pre Post)
    (f : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ),
      Post lim x hp hn source plan gh mem live r fr → Post' lim x hp hn source plan gh mem live r fr) :
    L2Stage Pre Post' where
  lib := S.lib
  entry := S.entry
  K := S.K
  N := S.N
  g := S.g
  need := S.need
  need_poly := S.need_poly
  spec base P hInst lim d x _ hp hn source plan gh mem live r fr hPre hNeed := by
    obtain ⟨body,hBody,out,t,live',r',fr',ht,hExec,hRet,hFr,hR,hFr',hRec,hLive,hKeep,hPost⟩ :=
      S.spec base P hInst lim d x hp hn source plan gh mem live r fr hPre hNeed
    exact ⟨body,hBody,out,t,live',r',fr',ht,hExec,hRet,hFr,hR,hFr',hRec,hLive,hKeep,
      f lim x hp hn source plan gh out.mem live' r' fr' hPost⟩

/-! ## The code part -/

/-- (write, XL) B2 + B3 code and the cost: the bank of components, selectors, requests, job
decision, format E2, the cover certificate (from `frontierL2D_split`, `frontierL2D_pieceTile`)
and the budget. See the module doc for the recommended internal split. -/
theorem frontierL2D_write (ps : PlanStage) :
    ∃ B : H2QBudget, Nonempty (L2Stage (L2DPre ps) (L2DDensed ps B)) := by
  sorry

/-- (dense) from the parts. -/
theorem frontierL2Bd_dense_of_parts : type_of% @frontierL2Bd_dense := fun ps => by
  obtain ⟨B,⟨S⟩⟩ := frontierL2D_write ps
  refine ⟨B,⟨S.mapPost fun lim x _ hp hn source plan gh mem live r fr h => ?_⟩⟩
  obtain ⟨hLaid,hLay,T,hIn,hFacts,hTime,hHi⟩ := h
  exact ⟨hLaid,hLay,T,hIn,hFacts.toFacts,hTime,hHi⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2Bd_dense_of_parts

end

/-! ### merged from `FrontierL2_Build_WriteFam` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, pure part: the menu and the job family (definitions only)

Design notes: `FRONTIER_L2_WRITE.md`. This file has no native code and no `sorry`. Everything
in it is a definition, apart from the proved menu lemma `frontierL2W_action_exists`.

## The job family

A *group* (`L2WGroup`) is
* the slab-free operand class: the two bands, the two blocks `QL.1`, `QR.1`, and the run;
* the side, the opposite axis, the remaining budget `rem` and the cyclic start;
* the window key, stored as its anchor labels.

Endpoints `q = slab·n²+pair` with the same `pair` have the same positions. So their bands,
blocks, labels and keys agree across slabs. Only the raw operand, and with it the component,
depends on the slab. A job is a chunk of one group:
* **rows** are slab-free position codes `pair < n²` (the A side, selectors of the labels);
* **cols** are triples `(slab, copy rank, degree)` (the B side, stored component coefficients);
* **inner** is the window coordinates `LowWindowCoordinate (sites opp start) (rem·W/k)`.

Every row × col entry of a job is a requested piece (`l2wReqOf`). The tile shape is the single
menu action `l2wAction`, of shape `(11/10,1,11)`. The slabs supply the `I^{11}` columns,
because `n/s ≥ I^{11}` with a large margin.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial

noncomputable section

/-! ## 1. The menu (proved) -/

/-- The tensor-loss allowance of the low action. The read slot's margin is
`(b+phase)·7.7·10⁻⁸`, and `I^{ε} = (4^M)^{ε/5}` uses `ε/5 = 2·10⁻¹²` of it. -/
def l2wEps : ℝ := 1/10^11

/-- (proved) The fixed low action of shape `(11/10,1,11)` with rank
`≤ inner^{121/10+ε}`, from `lowIntegerSelector_exists`. -/
theorem frontierL2W_action_exists : ∃ (t : ℕ) (a : SelectorArenaMenuAction), 0 < t ∧
    a.rows = (2^11)^t ∧ a.inner = (2^10)^t ∧ a.cols = (2^110)^t ∧
    (a.rank : ℝ) ≤ ((a.inner : ℕ) : ℝ)^(121/10+l2wEps) ∧
    a.rows*a.inner ≤ a.rank ∧ a.inner*a.cols ≤ a.rank ∧ a.rows*a.cols ≤ a.rank := by
  obtain ⟨t,r,ht,hr,h1,h2,h3,⟨F⟩⟩ := lowIntegerSelector_exists l2wEps (by norm_num [l2wEps])
  exact ⟨t,⟨(2^11)^t,(2^10)^t,(2^110)^t,r,F⟩,ht,rfl,rfl,rfl,hr,h1,h2,h3⟩

/-- The low action (one fixed shape for every job; only the tensor depth varies). -/
def l2wAction : SelectorArenaMenuAction :=
  Classical.choose (Classical.choose_spec frontierL2W_action_exists)

/-- The menu of the L2 budget: one action. Every job has `action = 0`. -/
def l2wMenu : List SelectorArenaMenuAction := [l2wAction]

theorem l2wAction_spec : ∃ t : ℕ, 0 < t ∧
    l2wAction.rows = (2^11)^t ∧ l2wAction.inner = (2^10)^t ∧ l2wAction.cols = (2^110)^t ∧
    (l2wAction.rank : ℝ) ≤ ((l2wAction.inner : ℕ) : ℝ)^(121/10+l2wEps) ∧
    l2wAction.rows*l2wAction.inner ≤ l2wAction.rank ∧
    l2wAction.inner*l2wAction.cols ≤ l2wAction.rank ∧ l2wAction.rows*l2wAction.cols ≤ l2wAction.rank :=
  ⟨Classical.choose frontierL2W_action_exists,
    Classical.choose_spec (Classical.choose_spec frontierL2W_action_exists)⟩

/-! ## 2. Groups, jobs and the decoding of an entry -/

/-- A row group. `start < k`. `key` is the anchor of the window key
(`lowWindowMixedGroupAnchor`), a canonical label vector. -/
structure L2WGroup (M k : ℕ) where
  bandL : ℕ
  bandR : ℕ
  blockL : Finset (Fin (M+k))
  blockR : Finset (Fin (M+k))
  run : ℕ
  side : Bool
  opp : Bool
  rem : ℕ
  start : ℕ
  key : Fin k ⊕ Fin k → Bool × Bool

/-- One job: a chunk of a group. `rows` are position codes `< n²`, `cols` are
`(slab, copy rank, degree)`. -/
structure L2WJob (M k : ℕ) where
  grp : L2WGroup M k
  depth : ℕ
  rows : List ℕ
  cols : List (ℕ × ℕ × ℕ)

/-! ### Choice-free enumeration of the window coordinates -/

/-- Public copy of the private `selectorLowMixedCyclicEmbed` (SelectorLowCyclicWindowRead): the
`j`-th window site is `start+j` on the selected axis. -/
def l2wSiteEmbed {k width : ℕ} [NeZero k] (hWidth : width ≤ k) (opposite : Bool) (start : Fin k) :
    Fin width ↪ (Fin k ⊕ Fin k) where
  toFun j := selectorLowCyclicAxis opposite (selectorLowCyclicWindowIndex hWidth start j)
  inj' := by
    intro i j h
    have hidx := selectorLowCyclicAxis_injective opposite h
    change start+(⟨i.val,i.isLt.trans_le hWidth⟩ : Fin k) =
      start+⟨j.val,j.isLt.trans_le hWidth⟩ at hidx
    have hv := congrArg Fin.val (add_left_cancel hidx)
    exact Fin.ext hv

theorem l2wSiteEmbed_mem {k width : ℕ} [NeZero k] (hWidth : width ≤ k) (opposite : Bool)
    (start : Fin k) (j : Fin width) :
    l2wSiteEmbed hWidth opposite start j ∈ selectorLowMixedCyclicSites hWidth opposite start :=
  Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩

/-- The axis coordinate of a mixed site. -/
def l2wSiteIndex {k : ℕ} : Fin k ⊕ Fin k → Fin k
  | .inl i => i
  | .inr i => i

theorem l2wSiteIndex_axis {k : ℕ} (opposite : Bool) (i : Fin k) :
    l2wSiteIndex (selectorLowCyclicAxis opposite i) = i := by
  cases opposite <;> rfl

/-- The offset of a window site from the start. -/
theorem l2wSiteOffset_lt {k width : ℕ} [NeZero k] (hWidth : width ≤ k) (opposite : Bool)
    (start : Fin k) {u : Fin k ⊕ Fin k} (hu : u ∈ selectorLowMixedCyclicSites hWidth opposite start) :
    (l2wSiteIndex u-start).val < width := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hu
  change (l2wSiteIndex (selectorLowCyclicAxis opposite (start+(⟨j.val,j.isLt.trans_le hWidth⟩ : Fin k)))-start).val < width
  rw [l2wSiteIndex_axis,add_sub_cancel_left]
  exact j.isLt

/-- The window sites in cyclic order, with an explicit inverse (no choice). -/
def l2wSiteDecode {k width : ℕ} [NeZero k] (hWidth : width ≤ k) (opposite : Bool) (start : Fin k) :
    Fin width ≃ ↥(Finset.univ : Finset {u // u ∈ selectorLowMixedCyclicSites hWidth opposite start}) where
  toFun j := ⟨⟨l2wSiteEmbed hWidth opposite start j,l2wSiteEmbed_mem hWidth opposite start j⟩,
    Finset.mem_univ _⟩
  invFun u := ⟨(l2wSiteIndex u.val.val-start).val,l2wSiteOffset_lt hWidth opposite start u.val.prop⟩
  left_inv j := by
    apply Fin.ext
    change (l2wSiteIndex (selectorLowCyclicAxis opposite (start+(⟨j.val,j.isLt.trans_le hWidth⟩ : Fin k)))-start).val = j.val
    rw [l2wSiteIndex_axis,add_sub_cancel_left]
  right_inv u := by
    obtain ⟨⟨u,hu⟩,hu'⟩ := u
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hu
    apply Subtype.ext; apply Subtype.ext
    change selectorLowCyclicAxis opposite (start+(⟨(l2wSiteIndex (selectorLowCyclicAxis opposite
      (start+(⟨j.val,j.isLt.trans_le hWidth⟩ : Fin k)))-start).val,by omega⟩ : Fin k)) =
        selectorLowCyclicAxis opposite (start+(⟨j.val,j.isLt.trans_le hWidth⟩ : Fin k))
    congr 2
    apply Fin.ext
    simp only [l2wSiteIndex_axis,add_sub_cancel_left]

/-- Size-graded enumeration of the subsets of size `≤ cap` of a finite site type, through a
site decoding: size `j` first, then the fixed-size visitor's order (cf.
`selectorLowGradedChannel`). -/
def l2wGraded {I : Type*} [Fintype I] [DecidableEq I] {W : ℕ} (decode : Fin W ≃ ↥(Finset.univ : Finset I))
    (cap : ℕ) : (Σ j : Fin (cap+1), Fin (W.choose j.val)) ≃ LowWindowCoordinate I cap := by
  let e (j : Fin (cap+1)) := selectorSubsetPackedRoute decode j.val
  refine (Equiv.sigmaCongrRight e).trans ?_
  refine
    { toFun := fun x => ⟨x.2.val,?_⟩
      invFun := fun x => ?_
      left_inv := ?_
      right_inv := ?_ }
  · have hx := (Finset.mem_powersetCard.mp x.2.property).2
    have := x.1.isLt
    omega
  · exact ⟨⟨x.val.card,Nat.lt_succ_of_le x.property⟩,
      ⟨x.val,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩⟩
  · rintro ⟨j,s⟩
    have h : (⟨s.val.card,Nat.lt_succ_of_le (by
        have hs := (Finset.mem_powersetCard.mp s.property).2
        have := j.isLt
        omega)⟩ : Fin (cap+1)) = j :=
      Fin.ext ((Finset.mem_powersetCard.mp s.property).2)
    exact Sigma.subtype_ext h rfl
  · intro x
    exact Subtype.ext rfl

/-- The graded enumeration selects a subset of the graded size. -/
theorem l2wGraded_card {I : Type*} [Fintype I] [DecidableEq I] {W : ℕ}
    (decode : Fin W ≃ ↥(Finset.univ : Finset I)) (cap : ℕ)
    (t : Σ j : Fin (cap+1), Fin (W.choose j.val)) :
    (l2wGraded decode cap t).val.card = t.1.val :=
  (Finset.mem_powersetCard.mp (selectorSubsetPackedRoute decode t.1.val t.2).property).2

section Decode

variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
  (plan : Plan x hp)

/-- The request `(job, side, degree)` of the entry `(row, col)` of group `g`. The endpoint is
`(slab·n²+row)·runs+run`. -/
def l2wReqOf (g : L2WGroup (mid x hp) (outer x hp)) (row : ℕ) (col : ℕ × ℕ × ℕ) : ℕ × Bool × ℕ :=
  (((col.1*(x.n*x.n)+row)*runs x hp+g.run)*l2Copies x hp plan+col.2.1,g.side,col.2.2)

/-- Decode an entry to a valid request (`none` for junk). -/
def l2wDec (g : L2WGroup (mid x hp) (outer x hp)) (row : ℕ) (col : ℕ × ℕ × ℕ) :
    Option (L2Req x hp plan) :=
  let ρ := l2wReqOf x hp plan g row col
  if h : ρ.1 < l2Jobs x hp plan ∧ ρ.2.2 < l2Active x hp plan ρ.1 then some ⟨ρ,h⟩ else none

variable {x hp plan}

/-- The slab-free position code of a request. -/
def L2Req.pair (ρ : L2Req x hp plan) : ℕ :=
  ((finProdFinEquiv (m := x.len) (n := runs x hp)).symm ρ.endpoint).1.val%(x.n*x.n)

/-- The column `(slab, copy rank, degree)` of a request. -/
def L2Req.col (ρ : L2Req x hp plan) : ℕ × ℕ × ℕ :=
  (((finProdFinEquiv (m := x.len) (n := runs x hp)).symm ρ.endpoint).1.val/(x.n*x.n),
    ρ.1.1%l2Copies x hp plan,ρ.1.2.2)

variable (x hp plan)

/-- Bands and blocks of a request's endpoint (the lets of `l2Ops`). -/
def l2wGeom (ρ : L2Req x hp plan) :
    ℕ × ℕ × Finset (Fin (mid x hp+outer x hp)) × Finset (Fin (mid x hp+outer x hp)) :=
  let M := mid x hp
  let k := outer x hp
  let p := (finProdFinEquiv (m := x.len) (n := 2*(M+k)+1)).symm ρ.endpoint
  let layout := oracleUnitPackedLayout x p.1.val hp
  let good := selectorPhysicalGoodCatalog M k
  let order := selectorPhysicalSortedSuffixRank good
  let width := selectorPhysicalBandWidth good
  let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
  let pos := layout.positions source hn
  let l := (finProdFinEquiv pos.1).val
  let r := (finProdFinEquiv pos.2).val
  let QL := order.symm ⟨l%width,Nat.mod_lt _ hw⟩
  let QR := order.symm ⟨r%width,Nat.mod_lt _ hw⟩
  (l/width,r/width,QL.1.val,QR.1.val)

variable [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)

/-- The start of a group as an element of `Fin k`. -/
def l2wStart (g : L2WGroup (mid x hp) (outer x hp)) : Fin (outer x hp) :=
  ⟨g.start%outer x hp,Nat.mod_lt _ (NeZero.pos _)⟩

/-- The window sites of a group. -/
def l2wInside (g : L2WGroup (mid x hp) (outer x hp)) : Fin (outer x hp) ⊕ Fin (outer x hp) → Prop :=
  fun i => i ∈ selectorLowMixedCyclicSites hW g.opp (l2wStart x hp g)

instance (g : L2WGroup (mid x hp) (outer x hp)) : DecidablePred (l2wInside x hp hW g) :=
  fun i => inferInstanceAs (Decidable (i ∈ selectorLowMixedCyclicSites hW g.opp (l2wStart x hp g)))

/-- The window cap of a remaining budget. -/
def l2wCapOf (rem : ℕ) : ℕ := rem*l2Win x hp/outer x hp

/-- The inner dimension of a group: the window coordinates, counted by size
`Σ_{j ≤ cap} C(W,j)`. -/
def l2wInner (_hW : l2Win x hp ≤ outer x hp) (g : L2WGroup (mid x hp) (outer x hp)) : ℕ :=
  ∑ j : Fin (l2wCapOf x hp g.rem+1), (l2Win x hp).choose j.val

/-- The fixed, choice-free enumeration of the window coordinates: graded by size
(`finSigmaFinEquiv`), the subsets of one size in the order of the fixed-size visitor
(`selectorSubsetPackedRoute`), the sites in cyclic order from the start (`l2wSiteDecode`). -/
def l2wCoord (g : L2WGroup (mid x hp) (outer x hp)) :
    Fin (l2wInner x hp hW g) ≃ LowWindowCoordinate {u // l2wInside x hp hW g u} (l2wCapOf x hp g.rem) :=
  finSigmaFinEquiv.symm.trans
    (@l2wGraded {u // l2wInside x hp hW g u} (Finset.Subtype.fintype _) _ _
      (l2wSiteDecode hW g.opp (l2wStart x hp g)) (l2wCapOf x hp g.rem))

/-- The tensor depth of a group: the least `d ≥ 1` with `inner ≤ action.inner^d` (at least `1`,
as the tile fuel bound `runtimeBatchScatterFuel_logRate` needs `depth = log+1`). -/
def l2wDepth (g : L2WGroup (mid x hp) (outer x hp)) : ℕ :=
  max 1 (Nat.clog l2wAction.inner (l2wInner x hp hW g))

/-- The group of request `ρ` at start `s`. -/
def l2wGroupOf (ρ : L2Req x hp plan) (s : Fin (outer x hp)) : L2WGroup (mid x hp) (outer x hp) :=
  let geom := l2wGeom x hp hn source plan ρ
  { bandL := geom.1
    bandR := geom.2.1
    blockL := geom.2.2.1
    blockR := geom.2.2.2
    run := ((finProdFinEquiv (m := x.len) (n := runs x hp)).symm ρ.endpoint).2.val
    side := ρ.1.2.1
    opp := l2Opp x hp plan ρ
    rem := l2Rem x hp plan ρ
    start := s.val
    key := lowWindowMixedGroupAnchor (l2Inside x hp plan hW ρ s)
      (lowWindowMixedGroupKey (l2Inside x hp plan hW ρ s) (l2Labels x hp hn source plan ρ)) }

/-- The labels of entry `(row, col)` (zero for junk). -/
def l2wLabelsOf (g : L2WGroup (mid x hp) (outer x hp)) (row : ℕ) (col : ℕ × ℕ × ℕ) :
    Fin (outer x hp) ⊕ Fin (outer x hp) → Bool × Bool :=
  (l2wDec x hp plan g row col).elim (fun _ => (false,false)) (fun ρ => l2Labels x hp hn source plan ρ)

/-- The component of entry `(row, col)` at the group's start (zero for junk). -/
def l2wCompOf (g : L2WGroup (mid x hp) (outer x hp)) (row : ℕ) (col : ℕ × ℕ × ℕ) :
    LowRunOuterLetters (outer x hp) → ℤ[X] :=
  (l2wDec x hp plan g row col).elim 0 (fun ρ => l2Comp x hp hn source plan hW ρ (l2wStart x hp g))

/-- Entry `(r, c)` of the job's selector panel, padded by zero (ℕ indices, so that it does not
depend on the arena's types). Row `r` takes the labels of `(rows[r], cols[0])`. -/
def l2wAEntry (J : L2WJob (mid x hp) (outer x hp)) (r c : ℕ) : ℤ :=
  if h : r < J.rows.length ∧ c < l2wInner x hp hW J.grp then
    selectorLowGroupedDegreeSelector (l2wInside x hp hW J.grp) (l2wCapOf x hp J.grp.rem)
      (l2wCoord x hp hW J.grp)
      (fun a : Fin J.rows.length => l2wLabelsOf x hp hn source plan J.grp J.rows[a] (J.cols.headD (0,0,0)))
      ⟨r,h.1⟩ ⟨c,h.2⟩
  else 0

/-- Entry `(c, v)` of the job's stored panel, padded by zero. Column `v` stores the component
of `(rows[0], cols[v])` at degree `cols[v].2.2`. -/
def l2wBEntry (J : L2WJob (mid x hp) (outer x hp)) (c v : ℕ) : ℤ :=
  if h : c < l2wInner x hp hW J.grp ∧ v < J.cols.length then
    selectorLowGroupedDegreeStored (l2wInside x hp hW J.grp) (l2wCapOf x hp J.grp.rem)
      (l2wCoord x hp hW J.grp) (lowWindowMixedGroupKey (l2wInside x hp hW J.grp) J.grp.key)
      (fun b : Fin J.cols.length => l2wCompOf x hp hn source plan hW J.grp (J.rows.headD 0) J.cols[b])
      (fun b : Fin J.cols.length => J.cols[b].2.2) ⟨c,h.1⟩ ⟨v,h.2⟩
  else 0

/-! ## 3. Good plans and their realization -/

/-- An entry of a plan: job, row, column. -/
abbrev L2WSlot (D : List (L2WJob (mid x hp) (outer x hp))) : Type :=
  Σ j : Fin D.length, Fin D[j].rows.length × Fin D[j].cols.length

/-- (pure) A good plan:
* **exact cover**: every request and start has exactly one slot in its group, at its row and column;
* **no junk**: every slot decodes to a valid request whose group is the job's group;
* **shape**: depth `l2wDepth`, chunks no larger than the tile, nonempty;
* **grid chunking**: within a group, two row lists are equal or disjoint, and so are two column
  lists. At most one row chunk and at most one column chunk is partial. With exact cover, the
  jobs of a group are (row chunks) × (column chunks), which bounds the padding
  (`frontierL2W_panelFits`). -/
def L2WPlanGood (D : List (L2WJob (mid x hp) (outer x hp))) : Prop :=
  (∀ (ρ : L2Req x hp plan) (s : Fin (outer x hp)), ∃! e : L2WSlot x hp D,
    D[e.1].grp = l2wGroupOf x hp hn source plan hW ρ s ∧ D[e.1].rows[e.2.1] = ρ.pair ∧
      D[e.1].cols[e.2.2] = ρ.col) ∧
  (∀ e : L2WSlot x hp D, ∃ (ρ : L2Req x hp plan) (s : Fin (outer x hp)),
    ρ.1 = l2wReqOf x hp plan D[e.1].grp D[e.1].rows[e.2.1] D[e.1].cols[e.2.2] ∧
    D[e.1].grp = l2wGroupOf x hp hn source plan hW ρ s ∧ D[e.1].rows[e.2.1] = ρ.pair ∧
    D[e.1].cols[e.2.2] = ρ.col) ∧
  (∀ j : Fin D.length, D[j].depth = l2wDepth x hp hW D[j].grp ∧
    0 < D[j].rows.length ∧ D[j].rows.length ≤ l2wAction.rows^D[j].depth ∧
    0 < D[j].cols.length ∧ D[j].cols.length ≤ l2wAction.cols^D[j].depth) ∧
  (∀ i j : Fin D.length, D[i].grp = D[j].grp →
    (D[i].rows = D[j].rows ∨ D[i].rows.Disjoint D[j].rows) ∧
    (D[i].cols = D[j].cols ∨ D[i].cols.Disjoint D[j].cols) ∧
    (D[i].rows.length < l2wAction.rows^D[i].depth → D[j].rows.length < l2wAction.rows^D[j].depth →
      D[i].rows = D[j].rows) ∧
    (D[i].cols.length < l2wAction.cols^D[i].depth → D[j].cols.length < l2wAction.cols^D[j].depth →
      D[i].cols = D[j].cols))

/-- (pure) The tiles `T` realize the plan `D`: one job per plan entry, the fixed action, the
plan's depth, the dense row-major entry order `t = a·|cols|+b`, the scatter targets, and the
padded panels `l2wAEntry`/`l2wBEntry`. -/
def L2WRealizes (D : List (L2WJob (mid x hp) (outer x hp))) (T : H2QTiles) : Prop :=
  T.total = D.length ∧ ∀ j : Fin D.length,
    T.action j = 0 ∧ (T.jobs j).p.rows = l2wAction.rows ∧ (T.jobs j).p.inner = l2wAction.inner ∧
    (T.jobs j).p.cols = l2wAction.cols ∧ (T.jobs j).p.rank = l2wAction.rank ∧
    (T.jobs j).p.depth = D[j].depth ∧
    (T.jobs j).b.count = D[j].rows.length*D[j].cols.length ∧
    (∀ a b (ha : a < D[j].rows.length) (hb : b < D[j].cols.length),
      (finFunctionFinEquiv ((T.jobs j).rows (a*D[j].cols.length+b))).val = a ∧
      (finFunctionFinEquiv ((T.jobs j).cols (a*D[j].cols.length+b))).val = b ∧
        (T.jobs j).scatter.base+(T.jobs j).request (a*D[j].cols.length+b) =
          (T.stage : ℤ)+(selectorLowRaggedTarget (l2Active x hp plan)
            (l2wReqOf x hp plan D[j].grp D[j].rows[a] D[j].cols[b]).1
            (l2wReqOf x hp plan D[j].grp D[j].rows[a] D[j].cols[b]).2.1
            (l2wReqOf x hp plan D[j].grp D[j].rows[a] D[j].cols[b]).2.2 : ℕ)) ∧
    (∀ u c, (T.jobs j).A u c =
      l2wAEntry x hp hn source plan hW D[j] (finFunctionFinEquiv u).val (finFunctionFinEquiv c).val) ∧
    (∀ c v, (T.jobs j).B c v =
      l2wBEntry x hp hn source plan hW D[j] (finFunctionFinEquiv c).val (finFunctionFinEquiv v).val)

end Decode

/-- (pure) The output of the writer for one instance: either the degenerate case `k = 0` with no
jobs, or a good plan realized by `T`. -/
def L2WOut (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (T : H2QTiles) : Prop :=
  (outer x hp = 0 ∧ T.total = 0) ∨
  ∃ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp) (D : List (L2WJob (mid x hp) (outer x hp))),
    L2WPlanGood x hp hn source plan hW D ∧ L2WRealizes x hp hn source plan hW D T

/-- (pure) The plan-level output, before any tile exists (used by the native index/bank stages). -/
def L2WPlanOut (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (D : List (L2WJob (mid x hp) (outer x hp))) : Prop :=
  (outer x hp = 0 ∧ D = []) ∨
  ∃ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp), L2WPlanGood x hp hn source plan hW D

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IndexSlab` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage: slab invariance of the groups

A request's group `l2wGroupOf ρ s` depends on `ρ` only through its slab-free position code
`ρ.pair`, its run, its side and its copy rank. The slab and the degree do not enter. This is the
product structure that makes every group a rectangle `rows × cols` (used by the plan of
`frontierL2W_index` and by `frontierL2W_cover`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial

noncomputable section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

omit [NeZero x.p] in
theorem l2w_oracleFoldRows_congr {q q' : ℕ} (h : q%(x.n*x.n) = q'%(x.n*x.n)) :
    oracleFoldRows x hn q = oracleFoldRows x hn q' := by
  simp only [oracleFoldRows,oracleFoldPair,h]

/-- The position codes of an endpoint depend only on its pair. -/
theorem l2w_positions_congr {q q' : ℕ} (h : q%(x.n*x.n) = q'%(x.n*x.n)) :
    (finProdFinEquiv ((oracleUnitPackedLayout x q hp).positions source hn).1).val =
        (finProdFinEquiv ((oracleUnitPackedLayout x q' hp).positions source hn).1).val ∧
    (finProdFinEquiv ((oracleUnitPackedLayout x q hp).positions source hn).2).val =
        (finProdFinEquiv ((oracleUnitPackedLayout x q' hp).positions source hn).2).val := by
  have hr := l2w_oracleFoldRows_congr (hn := hn) h
  simp only [OraclePackedLayout.positions,oracleUnitPackedLayout,hr]
  exact ⟨rfl,rfl⟩

/-- The endpoint index `q` of a request (its slab-major position, without the run). -/
abbrev L2Req.q (ρ : L2Req x hp plan) : ℕ :=
  ((finProdFinEquiv (m := x.len) (n := runs x hp)).symm ρ.endpoint).1.val

/-- The run of a request. -/
abbrev L2Req.run (ρ : L2Req x hp plan) : ℕ :=
  ((finProdFinEquiv (m := x.len) (n := runs x hp)).symm ρ.endpoint).2.val

theorem L2Req.copy_congr {ρ ρ' : L2Req x hp plan}
    (h : ρ.1.1%l2Copies x hp plan = ρ'.1.1%l2Copies x hp plan) : ρ.copy = ρ'.copy := by
  simp only [L2Req.copy,h]

theorem l2wGeom_congr {ρ ρ' : L2Req x hp plan} (h : ρ.q%(x.n*x.n) = ρ'.q%(x.n*x.n)) :
    l2wGeom x hp hn source plan ρ = l2wGeom x hp hn source plan ρ' := by
  obtain ⟨h1,h2⟩ := l2w_positions_congr (hp := hp) (hn := hn) (source := source) h
  simp only [l2wGeom]
  rw [h1,h2]

theorem l2Labels_congr {ρ ρ' : L2Req x hp plan} (h : ρ.q%(x.n*x.n) = ρ'.q%(x.n*x.n))
    (hs : ρ.1.2.1 = ρ'.1.2.1) :
    l2Labels x hp hn source plan ρ = l2Labels x hp hn source plan ρ' := by
  obtain ⟨h1,h2⟩ := l2w_positions_congr (hp := hp) (hn := hn) (source := source) h
  simp only [l2Labels,l2Ops,hs]
  rw [h1,h2]

theorem l2Opp_congr {ρ ρ' : L2Req x hp plan} (hs : ρ.1.2.1 = ρ'.1.2.1)
    (hc : ρ.1.1%l2Copies x hp plan = ρ'.1.1%l2Copies x hp plan) :
    l2Opp x hp plan ρ = l2Opp x hp plan ρ' := by
  simp only [l2Opp,hs,L2Req.copy_congr hc]

theorem l2Rem_congr {ρ ρ' : L2Req x hp plan} (hs : ρ.1.2.1 = ρ'.1.2.1)
    (hc : ρ.1.1%l2Copies x hp plan = ρ'.1.1%l2Copies x hp plan) :
    l2Rem x hp plan ρ = l2Rem x hp plan ρ' := by
  simp only [l2Rem,l2Opp_congr hs hc,hs,L2Req.copy_congr hc]

/-- (slab invariance) The group of a request at a start depends only on its pair, run, side
and copy rank. -/
theorem l2wGroupOf_congr [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    {ρ ρ' : L2Req x hp plan} (h : ρ.q%(x.n*x.n) = ρ'.q%(x.n*x.n)) (hr : ρ.run = ρ'.run)
    (hs : ρ.1.2.1 = ρ'.1.2.1) (hc : ρ.1.1%l2Copies x hp plan = ρ'.1.1%l2Copies x hp plan)
    (s : Fin (outer x hp)) :
    l2wGroupOf x hp hn source plan hW ρ s = l2wGroupOf x hp hn source plan hW ρ' s := by
  have hg := l2wGeom_congr (hn := hn) (source := source) h
  have hl := l2Labels_congr (hn := hn) (source := source) h hs
  have ho := l2Opp_congr hs hc
  have hm := l2Rem_congr hs hc
  have hi : l2Inside x hp plan hW ρ s = l2Inside x hp plan hW ρ' s := by
    funext i; simp only [l2Inside,ho]
  simp only [l2wGroupOf,hg,hs,ho,hm,hl]
  have hk : ∀ (P Q : Fin (outer x hp) ⊕ Fin (outer x hp) → Prop) [DecidablePred P] [DecidablePred Q],
      P = Q → lowWindowMixedGroupAnchor P (lowWindowMixedGroupKey P (l2Labels x hp hn source plan ρ')) =
        lowWindowMixedGroupAnchor Q (lowWindowMixedGroupKey Q (l2Labels x hp hn source plan ρ')) := by
    intro P Q _ _ hPQ
    subst hPQ
    congr
  rw [hk _ _ hi]
  congr 1

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.l2wGroupOf_congr

end

/-! ### merged from `FrontierL2_Build_Write` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer: sub-skeleton of `frontierL2D_write`

`frontierL2D_write_of_parts : type_of% @frontierL2D_write` is proved here from the parts below.
Design and cost analysis: `FRONTIER_L2_WRITE.md`. The family and the menu (pure definitions)
are in `FrontierL2_Build_WriteFam.lean`.

## Native stages (code), in order

| part | stage | size |
|---|---|---|
| `frontierL2W_index` | `L2DPre → L2WIndexed`: positions, bands, blocks, labels and keys of every slab-free endpoint `(pair, run)`; bucket by group (CSR); chunk; write the plan `D` | M/L |
| `frontierL2W_bank` | `L2WIndexed → L2WBanked`: B2. For each cell (bands, blocks, slab, run, pair, side): the raw operand, channel roots (Yates over the `2M` inner half-sites), cyclic components, then the outer Yates transform to every key; scatter into every job's padded `B` panel | XL |
| `frontierL2W_emit` | `L2WBanked → L2WEmitted`: B3. The `A` panels (degree selectors), request/offset lists, spec words, the E2 header, `T.w`, `T.stage` | L |

## Math parts (pure)

| part | content | size |
|---|---|---|
| `frontierL2W_cover` | `L2WOut ⇒ L2Cover` (exact cover + `frontierL2D_pieceTile` + `frontierL2D_split`; group invariance of labels and components across slabs; degenerate case) | M |
| `frontierL2W_bankFits` | the B2 operation count `l2wBankWork` fits `h2Clock` (root line: exponent `3-b+φ-0.0974(b+φ)` against the read slot `3-b+0.40305(b+φ)`) | L (most uncertain) |
| `frontierL2W_panelFits` | padded `A`/`B` panels and plan words `Σ_j l2wPanelWork D[j]` fit `h2Clock` (hypothesis of bank and emit) | M/L |
| `frontierL2W_cost` | dispatch charge, dense time, tile time, width ≤ `h2Clock` (`frontierH2C5B_prodClock_done`, `frontierL2P_levelStartup_done`, the key inventory `Σ_κ 4^{2k} ≤ (n·side)²`, `slabs ≥ inner^{11}`) | L |
| `frontierL2W_signed` | ragged values fit `l2wWLow` bits | M |
| `frontierL2W_cells` | polynomial space `R` | S/M |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial

noncomputable section

/-! ## Design constants -/

/-- The former fixed `W` of the budget. The width constant is now chosen by the emit stage
(`frontierL2W_emit : ∃ W, …`): the fixed action has size `2^{Θ(t)}` with an opaque `t`, so no fixed
constant is provably enough. Kept for the stated helpers that still mention it. -/
def l2wWc : ℕ := 66

/-- The word width that the emit stage uses at least (`frontierL2W_signed` needs it). It is far
below the `Emod` ceiling `65·log₂(2n)`. -/
def l2wWLow (pars : List ℕ) : ℕ := 9*(Nat.log 2 (parN pars)+2)+64

/-- The space of one job in the region: the whole arena `[start,endAddress]` (coefficients,
metadata, both packed operands, the trace workspaces, products and reserves), the division table,
`5·count` for the request/result arrays, the ids, the offsets and the tracked accumulator, and
`39` for the descriptor row and the scatter words. The offsets are banked by start (cell
`O+s·width+c`): every ragged slot is requested by exactly `outer` entries (`l2Packed` is the
number of requests), so the banks use `outer·width = Σ count` cells in all, and the tracked
region `[stage, stage+width)` (inside `[lo, hi)`, between the batch arrays and the arenas) uses
`width ≤ Σ count` more. -/
def l2wJobCells {w : ℕ} (J : SelectorTileScheduledJob w) : ℕ :=
  (J.p.endAddress+1-J.p.start)+J.d.bits+5*J.b.count+39

/-- The region bound of the emitted tiles. -/
def l2wRegion (T : H2QTiles) : ℕ := ∑ j ∈ Finset.range T.total, l2wJobCells (T.jobs j)

/-- (code-level facts) The parts of `L2DFacts` that the emit stage establishes by construction. -/
def L2WLay (W : ℕ) (T : H2QTiles) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp) : Prop :=
  12 ≤ T.w ∧ T.w ≤ h2WMax W (foldedScratchOracleTask.pars x) ∧
  l2wWLow (foldedScratchOracleTask.pars x) ≤ T.w ∧ T.width = l2Packed x hp plan ∧
  128 ≤ T.stage ∧ (T.stage : ℤ)+T.width < (2 : ℤ)^(T.w-1) ∧
  (∀ z ∈ h2JobCells T.jobs T.total T.base, 128 ≤ z ∧ z ∉ h2Tracked T.stage T.width) ∧
  (∀ j < T.total, ∀ z ∈ h2PreparedCells (T.jobs j) (T.base+11*j),
    128 ≤ z ∧ (z : ℤ) ∉ h2Tracked T.stage T.width) ∧
  (∀ j < T.total, ∀ i < (T.jobs j).b.count,
    (T.jobs j).scatter.base+(T.jobs j).request i ∈ h2Tracked T.stage T.width) ∧
  SelectorTileScheduledLayout T.jobs T.base T.total (h2Tracked T.stage T.width) ∧
  T.hi-T.lo ≤ l2wRegion T ∧ (∀ j < T.total, (T.jobs j).d.bits ≤ T.w)

/-! ## The B2 operation count -/

/-- The B2 operation count (data-independent), per cell
`(bandL, bandR, blockL, blockR, slab, run, pair, side)`:
* `root`: the raw table on `12^{M+k}` words and the channel roots (Yates over the inner half-sites);
* `yates`: for each start, opposite axis and channel level `a`, the outer transform to every key
  (`4^{2k}/2^W` keys, `ball(W, rem·W/k)` coordinates with `2·rem ≤ M-a`), every degree, a
  `2k+1` factor for the transform depth. -/
def l2wBankWork (x : OracleInst) (hp : 0 < x.p) (plan : Plan x hp) : ℕ :=
  let M := mid x hp
  let k := outer x hp
  let W := l2Win x hp
  let good := (selectorPhysicalGoodCatalog M k).card
  let bands := x.n*oracleUnitSide x.p/selectorPhysicalBandWidth (selectorPhysicalGoodCatalog M k)+1
  let cells := bands^2*((x.n+x.s-1)/x.s)*runs x hp*(plan.shiftsL.length*plan.shiftsR.length)*2*good^2
  let root := 12^(M+k)*(2*(M+k)+1)
  let yates := k*2*(4^(2*k)/2^W+1)*
    (∑ a ∈ Finset.range (selectorLowFullFoldCutoff M),
      (2*M).choose a*binaryBallVolume W ((M-a)/2*W/k))*selectorLowFullFoldCutoff M*(2*k+1)
  cells*(root+yates)

/-- A work count fits the H2 clock for every good plan. -/
def L2WWorkFits (pairC : ℕ) (work : ∀ (x : OracleInst) (hp : 0 < x.p), Plan x hp → ℕ) : Prop :=
  ∃ (K N : ℕ) (g : List ℕ → ℕ), ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp),
    PlanGood x hp plan pairC → work x hp plan ≤ h2Clock K N g (foldedScratchOracleTask.pars x)

/-- Padded panel cells and plan words of one job: the padded `A` panel `(rows·inner)^d`, the
padded `B` panel `(inner·cols)^d`, and the row and column lists. -/
def l2wPanelWork {M k : ℕ} (J : L2WJob M k) : ℕ :=
  (l2wAction.rows*l2wAction.inner)^J.depth+(l2wAction.inner*l2wAction.cols)^J.depth+
    J.rows.length+J.cols.length

/-- The padded panels and the plan scan of every good plan fit the H2 clock. The bank
(`B` panels, scan of `D`) and the emit stage (`A` panels) consume it. -/
def L2WPanelFits (pairC : ℕ) : Prop :=
  ∃ (K N : ℕ) (g : List ℕ → ℕ), ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    (D : List (L2WJob (mid x hp) (outer x hp))),
    PlanGood x hp plan pairC → L2WPlanGood x hp hn source plan hW D →
    (D.map l2wPanelWork).sum ≤ h2Clock K N g (foldedScratchOracleTask.pars x)

/-! ## Memory formats of the intermediate stages -/

/-- Code of a key (base 4, sites in `finSumFinEquiv` order). -/
def l2wKeyCode {k : ℕ} (key : Fin k ⊕ Fin k → Bool × Bool) : ℕ :=
  ∑ i : Fin (k+k), ((if (key (finSumFinEquiv.symm i)).1 then 1 else 0)+
    (if (key (finSumFinEquiv.symm i)).2 then 2 else 0))*4^i.val

/-- The ten words of a group. -/
def l2wGroupWords {M k : ℕ} (g : L2WGroup M k) : List ℤ :=
  [(g.bandL : ℤ),(g.bandR : ℤ),(siteMask g.blockL : ℤ),(siteMask g.blockR : ℤ),(g.run : ℤ),
    (if g.side then 1 else 0),(if g.opp then 1 else 0),(g.rem : ℤ),(g.start : ℤ),(l2wKeyCode g.key : ℤ)]

/-- The plan `D` in memory at record `r` (`[fr, tab, #jobs, lay, B]`): per job an 8-word row
`[rowPtr, #rows, colPtr, #cols, depth, groupPtr, 0, 0]`, the row codes, the column triples and the
group words. Everything is live and below `fr`. `lay` is the layout record of the pass (`gh.lay`,
from which `stop = mem (lay+10)` gives the pass context) and `B` the good count `pcB x hp`, so a
later stage reaches all its inputs from its record alone. -/
def L2WPlanAt {M k : ℕ} (D : List (L2WJob M k)) (lay B : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ) :
    Prop :=
  ∃ tab : ℕ, Seg mem r [(fr : ℤ),(tab : ℤ),(D.length : ℤ),(lay : ℤ),(B : ℤ)] ∧
    oracleLightDenseSpan live r 5 ∧ r+5 ≤ tab ∧ tab+8*D.length ≤ fr ∧ oracleLightDenseSpan live tab (8*D.length) ∧
    ∀ j : Fin D.length, ∃ rp cp gp : ℕ,
      Seg mem (tab+8*j.val) [(rp : ℤ),(D[j].rows.length : ℤ),(cp : ℤ),(D[j].cols.length : ℤ),
        (D[j].depth : ℤ),(gp : ℤ),0,0] ∧
      (∀ a : Fin D[j].rows.length, mem (rp+a.val) = D[j].rows[a]) ∧
      (∀ b : Fin D[j].cols.length, Seg mem (cp+3*b.val)
        [(D[j].cols[b].1 : ℤ),(D[j].cols[b].2.1 : ℤ),(D[j].cols[b].2.2 : ℤ)]) ∧
      Seg mem gp (l2wGroupWords D[j].grp) ∧
      rp+D[j].rows.length ≤ fr ∧ cp+3*D[j].cols.length ≤ fr ∧ gp+10 ≤ fr ∧
      oracleLightDenseSpan live rp D[j].rows.length ∧ oracleLightDenseSpan live cp (3*D[j].cols.length) ∧
      oracleLightDenseSpan live gp 10

/-- After the index stage: the layout carried at `lay`, and a plan `D` at the record. -/
def L2WIndexed (ps : PlanStage) : L2Pred := fun lim x _ hp hn source plan gh mem live r fr =>
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  ∃ D : List (L2WJob (mid x hp) (outer x hp)),
    L2WPlanOut x hp hn source plan D ∧ L2WPlanAt D gh.lay (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card mem live r fr

/-- The `B` panels of a good plan in dense padded layout: panel `j` at `mem (bt+j)`. -/
def L2WPanelsAt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (D : List (L2WJob (mid x hp) (outer x hp))) (mem : ℕ → ℤ) (live : Set ℤ)
    (bt fr : ℕ) : Prop :=
  (outer x hp = 0 ∧ D = []) ∨
  ∃ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp),
    L2WPlanGood x hp hn source plan hW D ∧ bt+D.length ≤ fr ∧ oracleLightDenseSpan live bt D.length ∧
    ∀ j : Fin D.length, ∃ b : ℕ, mem (bt+j.val) = b ∧
      b+(l2wAction.inner*l2wAction.cols)^D[j].depth ≤ fr ∧
      oracleLightDenseSpan live b ((l2wAction.inner*l2wAction.cols)^D[j].depth) ∧
      ∀ (c : Fin D[j].depth → Fin l2wAction.inner) (v : Fin D[j].depth → Fin l2wAction.cols),
        mem (b+h2QDenseIndex c v) =
          l2wBEntry x hp hn source plan hW D[j] (finFunctionFinEquiv c).val (finFunctionFinEquiv v).val

/-- After the bank stage: record `[fr, planRec, bt, lay, B]` (`lay = gh.lay`, `B = pcB x hp`, the good count, written out), the
plan (kept) and the `B` panels. -/
def L2WBanked (ps : PlanStage) : L2Pred := fun lim x _ hp hn source plan gh mem live r fr =>
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  ∃ (pr bt : ℕ) (D : List (L2WJob (mid x hp) (outer x hp))),
    Seg mem r [(fr : ℤ),(pr : ℤ),(bt : ℤ),(gh.lay : ℤ),((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ)] ∧ oracleLightDenseSpan live r 5 ∧
    r+5 ≤ fr ∧ gh.lay+11 ≤ pr ∧ pr < r ∧ L2WPlanAt D gh.lay (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card mem live pr r ∧
    L2WPanelsAt x hp hn source plan D mem live bt r

/-- After the emit stage: format E2 for tiles `T` realizing the plan, with the code-level facts
(width constant `W`). -/
def L2WEmitted (ps : PlanStage) (W : ℕ) : L2Pred := fun lim x _ hp hn source plan gh mem live r fr =>
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  ∃ T : H2QTiles, H2QDenseIn2 l2wMenu T lim mem live r fr ∧ L2WOut x hp hn source plan T ∧
    L2WLay W T x hp plan

/-! ## Math parts -/

/-- (cover, M) A realized good plan gives the cover certificate. Proof: `req e` is the
decoded request of the slot of `e` (`t = a·|cols|+b`). Then:
* targets come from `L2WRealizes`;
* the entry value is `l2wAEntry*l2wBEntry`, which is `selectorLowGroupedPaddedMatrix` of the
  selector/stored panels;
* the labels and components of the representative `(rows[a], cols[0])` and `(rows[0], cols[b])`
  equal those of `(rows[a], cols[b])`, since bands, blocks, labels and keys are slab-free and
  the key anchor determines the key (`lowWindowMixedGroupAnchor_key`);
* so `frontierL2D_pieceTile_done` gives `l2Piece ρ s`;
* exact cover makes the fiber of `ρ` biject with the `k` starts, and `frontierL2D_split` sums.

When `outer = 0` there are no requests: `1 < p` makes `mid = 0` force `s = 0`, hence
`x.len = 0` and `l2Jobs = 0`. -/
theorem frontierL2W_cover {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {pairC : ℕ} (hP : 1 < x.p)
    (hGood : PlanGood x hp plan pairC) {T : H2QTiles} (h : L2WOut x hp hn source plan T) :
    L2Cover x hp hn source plan T.jobs T.total T.stage := by
  sorry

/-- (bankFits, L; the most uncertain part) The B2 work fits the clock. Exponents (log_n,
`e = b+φ`, `4^M ≍ sp`):
* cells·good² ≈ `(n·side/4^k)²·(n/s)`, since `bands·|good|·4^k ≈ n·side`;
* `12^{M+k} ≈ (4^M)^{c·log₄12}` with `c = 10.107`;
* so root ≈ `n^{3-b+φ+e(c·log₄12-2(c-1))} = n^{3-b+φ-0.09740e}`, against the read slot
  `3-b+e·reads`, `reads = 0.403054777`. This holds iff `φ ≤ 1.0020·b`, and h2Regular gives
  `φ ≤ b+10⁻¹⁴`. At `φ = b` the margin is `4·10⁻⁵`;
* yates ≤ (startup of `frontierL2W_cost`)·`inner^{-1/10}`.

Off the regular set, `g` bounds the count via `shiftsL.length, shiftsR.length ≤ 2^M`. -/
theorem frontierL2W_bankFits (pairC : ℕ) : L2WWorkFits pairC l2wBankWork := by
  sorry

/-- (panelFits, M/L) The padded panels and the plan words fit the clock. Proof: as the dense
time of `frontierL2W_cost`. `depth = clog_{a.inner} inner(g)` gives `a.inner^d ≤ a.inner·inner(g)`;
every column chunk of a group but the last is full (`cols(group) ≥ slabs ≥ a.cols^d`), and the
chunking conjunct of `L2WPlanGood` bounds the partial row chunks. So the sum is at most
`O(1)·Σ_groups (rows+a.inner^{0.1·d}·inner)·(inner·cols)·inner^{ε}`, which the
`frontierL2P_levelStartup_done` inventory fits. -/
theorem frontierL2W_panelFits (pairC : ℕ) : L2WPanelFits pairC := by
  sorry

/-- (cost, L) The clocks of `L2DFacts`/`L2DDensed`. Proof plan:
* dispatch: `frontierH2C5B_prodClock_done` with `qBits ≤ degree·log²`, rows = entries
  `= k·#requests ≤ k·l2WidthMax` at local rate `ψ < reads`;
* core fuel per job: `rank^d·poly(d) ≤ (inner_d)^{121/10+ε}`. Chunking gives
  `Σ ≤ entries·inner^{ε'} + Σ_{group,colchunk} cols·inner^{11/10+ε'}`;
* the second sum runs over all possible groups. Use `Σ_κ #keys·2^W = Σ_κ 4^{2k} ≤ (n·side)²·runs`,
  then `frontierL2P_levelStartup_done` (`C(2M,a)·(4^M)^{1/2}·ball^{11/10} ≤ #ch·2^W`), giving
  `n^{3-b}·#ch·(p/s)^{1/2}·polylog`;
* every column chunk but the last is full, because `cols(group) ≥ slabs = ⌈n/s⌉ ≥ action.cols^d`
  for `n ≥ N` (`(4^M)^{2.44} ≤ n^{0.22} ≪ n^{1-b}`);
* dense time: `Σ (rows·inner)^d+(inner·cols)^d ≤` the same two sums;
* tile time: `Σ h2QJobDescTime ≤ #jobs·(menu words + poly d)`;
* width: `frontierL2P_packed` and `frontierL2Bd_widthEnv`. -/
theorem frontierL2W_cost (pairC W : ℕ) : ∃ (KB NB : ℕ) (gB : List ℕ → ℕ),
    ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
      (plan : Plan x hp) (T : H2QTiles), 1 < x.p → PlanGood x hp plan pairC →
      L2WOut x hp hn source plan T → L2WLay W T x hp plan →
      7+(∑ j ∈ Finset.range T.total, selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel) ≤
        h2Clock KB NB gB (foldedScratchOracleTask.pars x) ∧
      h2QTileTime T ≤ h2Clock KB NB gB (foldedScratchOracleTask.pars x) ∧
      T.width ≤ h2Clock KB NB gB (foldedScratchOracleTask.pars x) ∧
      h2QDenseTime T ≤ h2Clock KB NB gB (foldedScratchOracleTask.pars x) := by
  sorry

/-- (signed, M) Every ragged value fits `l2wWLow` bits:
`|l2Read| ≤ 12^{M+k}·2^{2M}·(entry bound)` (`physicalFullFoldRunFactors_channel_abs_le`),
and `M ≤ log₂n/8+1` from `(sp)^4 ≤ n`. -/
theorem frontierL2W_signed {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {pairC : ℕ} (hGood : PlanGood x hp plan pairC)
    (hFit : (x.s*x.p)^4 ≤ x.n) {w : ℕ}
    (hw : l2wWLow (foldedScratchOracleTask.pars x) ≤ w) :
    ∀ c < l2Packed x hp plan, h2QSigned w (l2RaggedValue x hp hn source plan c) := by
  sorry

/-- (cells, S/M) A polynomial space bound for the region, the spec table and the tile stage.
Proof: `T.total ≤ entries ≤ k·l2WidthMax`, `depth ≤ log`, `count ≤ entries`, `2^w ≤ (4n)^{66}`. -/
theorem frontierL2W_cells (pairC W : ℕ) : ∃ (s k : ℕ) (R : List ℕ → ℕ) (_ : ∀ pars, R pars ≤ polyBound s k pars),
    ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
      (plan : Plan x hp) (T : H2QTiles), PlanGood x hp plan pairC →
      L2WOut x hp hn source plan T → L2WLay W T x hp plan →
      h2QTileCells T ≤ R (foldedScratchOracleTask.pars x) ∧
      9+20*T.total+l2wRegion T ≤ R (foldedScratchOracleTask.pars x) := by
  sorry

/-! ## Native parts -/

/-- (index, native M/L) Positions, classes, labels and keys of the `n²·runs` slab-free endpoints,
for both sides, both axes and all `k` starts. Then a counting sort by group, chunking, and the
plan table. Work `n²·polylog`. `l2Win ≤ outer` and the degenerate `outer = 0 ⇒ D = []` are
decided here. -/
theorem frontierL2W_index (ps : PlanStage) : Nonempty (L2Stage (L2DPre ps) (L2WIndexed ps)) := by
  sorry

/-- (bank, native XL) B2 under the work bound. Per cell: raw table, channel roots, cyclic
components, outer transform, scatter into the padded `B` panels of the cell's jobs.
`hFit` pays the per-cell arithmetic. The root term allows only `O(M+k)` steps per raw word
(`2(M+k)+1`), so `walshRawAddress` must be updated incrementally (packed XOR / Gray code), not
recomputed. `hPanel` pays zeroing the padded `B` panels and scanning `D`. -/
theorem frontierL2W_bank (ps : PlanStage) (hFit : L2WWorkFits ps.pairC l2wBankWork)
    (hPanel : L2WPanelFits ps.pairC) :
    Nonempty (L2Stage (L2WIndexed ps) (L2WBanked ps)) := by
  sorry

/-- (emit, native L) B3: selectors into the `A` panels, request lists `a·|cols|+b ↦` ragged
targets, offsets, spec words with `action = 0`, the E2 header. `T.w := l2wWLow pars` and
`T.stage` above the region. Relocation: every address inside `T` (`base`, `lo`, `hi`, `stage`, job
cells, scatter targets) is raw. Emit takes raw `lo := 128` and `T.org := fr+9+20·total-128` (E2),
where `fr` is emit's output free pointer. Emit pads it, `fr ≥ 119` (e.g. `fr := max(fr₀,119)`, with
the skipped cells inside its frame), so the subtraction is exact. `L2WOut` states no address
and needs no change. The A/B panels, request and offset lists stay at Light addresses below `fr` (`aPtr`, `bPtr`,
…). `L2WRealizes` and `L2WLay` only state raw addresses and values, so they need no shift. -/
theorem frontierL2W_emit (ps : PlanStage) (hPanel : L2WPanelFits ps.pairC) :
    ∃ W : ℕ, Nonempty (L2Stage (L2WBanked ps) (L2WEmitted ps W)) := by
  sorry

/-! ## Composition (proved) -/

/-- The budget from the cost and cells constants. -/
def l2wBudget (KB NB : ℕ) (gB : List ℕ → ℕ) (W s k : ℕ) (R : List ℕ → ℕ)
    (hR : ∀ pars, R pars ≤ polyBound s k pars) : H2QBudget :=
  ⟨l2wMenu,KB,NB,gB,W,R,s,k,hR⟩

/-- (glue) The emitted format with the math parts gives the dense postcondition. -/
theorem l2wEmitted_densed {ps : PlanStage} {KB NB : ℕ} {gB : List ℕ → ℕ} {W s k : ℕ}
    {R : List ℕ → ℕ} {hR : ∀ pars, R pars ≤ polyBound s k pars}
    (hCost : ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
      (plan : Plan x hp) (T : H2QTiles), 1 < x.p → PlanGood x hp plan ps.pairC →
      L2WOut x hp hn source plan T → L2WLay W T x hp plan →
      7+(∑ j ∈ Finset.range T.total, selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel) ≤
        h2Clock KB NB gB (foldedScratchOracleTask.pars x) ∧
      h2QTileTime T ≤ h2Clock KB NB gB (foldedScratchOracleTask.pars x) ∧
      T.width ≤ h2Clock KB NB gB (foldedScratchOracleTask.pars x) ∧
      h2QDenseTime T ≤ h2Clock KB NB gB (foldedScratchOracleTask.pars x))
    (hCells : ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
      (plan : Plan x hp) (T : H2QTiles), PlanGood x hp plan ps.pairC →
      L2WOut x hp hn source plan T → L2WLay W T x hp plan →
      h2QTileCells T ≤ R (foldedScratchOracleTask.pars x) ∧
      9+20*T.total+l2wRegion T ≤ R (foldedScratchOracleTask.pars x))
    {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {gh : L2Ghost} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
    (h : L2WEmitted ps W lim x hp hn source plan gh mem live r fr) :
    L2DDensed ps (l2wBudget KB NB gB W s k R hR) lim x hp hn source plan gh mem live r fr := by
  obtain ⟨hLaid,hLay,T,hIn,hOut,hL⟩ := h
  have hGood : PlanGood x hp plan ps.pairC := hLaid.1.2.2.1
  have hP : 1 < x.p := hLaid.1.1.guard.1.2
  obtain ⟨h12,hWMax,hWLow,hWidth,hStage,hStageW,hJob,hPrep,hTrack,hLayout,hRegion,-⟩ := id hL
  obtain ⟨hC1,hC2,hC3,hC4⟩ := hCost x hp hn source plan T hP hGood hOut hL
  obtain ⟨hR1,hR2⟩ := hCells x hp hn source plan T hGood hOut hL
  obtain ⟨src,spc,aPtr,bPtr,reqPtr,offPtr,-,-,-,hSpec,hLo,hPure,-⟩ := id hIn
  have hLoHi : T.lo ≤ T.hi := hPure.2.1
  refine ⟨hLaid,hLay,T,hIn,⟨h12,hWMax,hWidth,hStage,hStageW,hJob,hPrep,hTrack,hLayout,
    frontierL2W_cover hP hGood hOut,fun c hc => frontierL2W_signed hGood hLaid.1.1.guard.2.2 hWLow c (hWidth ▸ hc),
    hC1,hC2,hC3,hR1⟩,hC4,?_⟩
  show T.org+T.hi ≤ fr+R (foldedScratchOracleTask.pars x)
  omega

/-- (composition) `frontierL2D_write` from the parts. -/
theorem frontierL2D_write_of_parts : type_of% @APSPResearch.Frontier.frontierL2D_write := fun ps => by
  obtain ⟨W,⟨E⟩⟩ := frontierL2W_emit ps (frontierL2W_panelFits ps.pairC)
  obtain ⟨KB,NB,gB,hCost⟩ := frontierL2W_cost ps.pairC W
  obtain ⟨s,k,R,hR,hCells⟩ := frontierL2W_cells ps.pairC W
  obtain ⟨I⟩ := frontierL2W_index ps
  obtain ⟨Bk⟩ := frontierL2W_bank ps (frontierL2W_bankFits ps.pairC) (frontierL2W_panelFits ps.pairC)
  exact ⟨l2wBudget KB NB gB W s k R hR,⟨(I.seq (Bk.seq E)).mapPost
    fun _ _ _ _ _ _ _ _ _ _ _ _ h => l2wEmitted_densed hCost hCells h⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2D_write_of_parts

end

/-! ### merged from `FrontierL2_Build_Index` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage: sub-skeleton of `frontierL2W_index`

`frontierL2W_index_of_parts : type_of% @frontierL2W_index` is proved here from the parts below.

## Design

Write `M = mid`, `k = outer`, `W = l2Win`, `B = |good|`, `width = B·4^k`. An endpoint is
`q = slab·n²+pair`; positions, bands, blocks, labels and keys depend on `pair` only
(`FrontierL2_Build_IndexSlab`). A request's group (`l2wGroupOf`) is the **pair group**
`l2wPairGroup pair run side opp rem start`, where `(opp, rem)` is the *class* of the copy rank
(`l2wOppOf`, `l2wRemOf`). So every group is a rectangle:

* rows = the pairs `< n²` with the group's **signature** `l2wPairSig` (bands, block masks, key code)
  at `(side, opp, start)`;
* cols = `l2wColsOf side opp rem`, the explicit list `(slab, copy, degree)` of the class
  (slab-major, then copy, then degree).

The plan is the grid chunking `l2wGridJobs` of every group, with rows chunked by
`action.rows^d` and cols by `action.cols^d` (`l2wIxPlan`). A job's row list is a slice of the
bucket of its group, and its column list is a slice of its class list. No list is copied; the plan
table only holds pointers into these arrays.

Everything native-facing is explicit: `l2wGeomAt`, `l2wLabelsAt`, `l2wAnchorAt`, `l2wKeyAt`
mirror the lets of `l2Ops`/`l2wGeom` at a pair, with the window test `l2wInsideAt` written as
`(i+k-start) mod k < W` (no `Fin`-valued embedding). The catalog is the ascending list
`l2wSorted` of good masks (`Finset.sort`, not `equivFin`). Every stored value (bands `≤ n²`,
masks `< 2^{M+k}`, key codes `< 16^k`, copy ranks, degrees) is a function of `x`, `source` and
`plan`, hence independent of `fr`.

## Native stages (`L2Stage`s, frame `[0,r,fr]`)

| part | stage | content | size |
|---|---|---|---|
| `frontierL2WI_setup` | `L2DPre → L2WISetup` | read the pass context; call the proved locator and catalog phases (`frontierP_coverWriter_closed` parts, frame `coverArgVals fr₀ fr`) at `ptr = fr`; copy `Γ.2`; sort the `B` catalog masks (rank counting, `O(B²)`) | M |
| `frontierL2WI_pairs` | `L2WISetup → L2WIPairs` | for every pair `< n²`: the residue `μ(ab+pair) mod p`, positions `l, r`, bands `l/width`, sorted rank `(l mod width)/4^k` → mask, label bits, the GF(2) signs `(Γ.2|_{Qᶜ})ᵀ·bits`, and the key code for each `(side, opp, start)` | L |
| `frontierL2WI_cols` | `L2WIPairs → L2WICols` | per copy rank `c`: decode the channel (graded visitor), `(opp, rem)` per side, `active c` from the lengths array; the class lists `l2wColsOf` | M/L |
| `frontierL2WI_buckets` | `L2WICols → L2WIBuckets` | per `(side, opp, start)`: LSD radix sort of `[0,n²)` by the signature (`radixPass`/`countSort`, base `n²`, `O(1)` digits), then bucket offsets | L |
| `frontierL2WI_jobs` | `L2WIBuckets → L2WIOut` | decide `k = 0` / `W ≤ k`; per `(side, opp, start, bucket, run, rem)` with a nonempty class: depth `clog_{a.inner} inner(rem)`, chunk, write the group words and the 8-word job rows, then the record `[fr, tab, #jobs]` | L |

`need.word` of the jobs stage must cover the menu constants `l2wAction.rows/inner/cols`
(their exponent `t` is not explicit); `PolyNeedN` allows any constant factor.

## Math parts (pure, all **proved** in §6a, no sorry)

| part | content | size |
|---|---|---|
| `l2wGroupOf_pair` | `l2wGroupOf hW ρ s = l2wPairGroup ρ.pair ρ.run side (l2Opp ρ) (l2Rem ρ) s` | M |
| `l2wPairGroup_eq_iff` | with `(run, side, opp, rem, start)` fixed, pair groups agree iff signatures agree (`siteMask`, `l2wKeyCode` injective) | S/M |
| `l2wIxGrid_good` | `L2WIGrid items → L2WPlanGood (l2wIxPlan hW items)` (rectangles, exact cover, chunking) | M/L |
| `l2wWin_le` | `0 < k → l2Win ≤ k` | S |

`l2wIxGrid_good` targets the strengthened conjunct 4 of `L2WPlanGood` (row/column lists equal or
disjoint; partial row (column) lists equal). The glue `l2wIOut_indexed : L2WIOut ⇒ L2WIndexed` and
the composition are proved here. Open: the five native stages.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial

noncomputable section

/-! ## 1. Explicit pair-level data -/

section PairData

variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)

/-- The ascending list of the good masks (the order of `selectorPhysicalSortedSuffixRank`). -/
def l2wSorted : List ℕ :=
  ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).map selectorPhysicalGoodMask).sort

/-- The two physical suffixes of the endpoint `q` (the `QL, QR` lets of `l2Ops`). -/
def l2wSuffixAt (q : ℕ) :
    SelectorPhysicalSuffix (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)) ×
      SelectorPhysicalSuffix (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)) :=
  let M := mid x hp
  let k := outer x hp
  let layout := oracleUnitPackedLayout x q hp
  let good := selectorPhysicalGoodCatalog M k
  let order := selectorPhysicalSortedSuffixRank good
  let width := selectorPhysicalBandWidth good
  let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
  let pos := layout.positions source hn
  let l := (finProdFinEquiv pos.1).val
  let r := (finProdFinEquiv pos.2).val
  (order.symm ⟨l%width,Nat.mod_lt _ hw⟩,order.symm ⟨r%width,Nat.mod_lt _ hw⟩)

/-- Bands and blocks of the endpoint `q` (`l2wGeom` at an index). -/
def l2wGeomAt (q : ℕ) :
    ℕ × ℕ × Finset (Fin (mid x hp+outer x hp)) × Finset (Fin (mid x hp+outer x hp)) :=
  let M := mid x hp
  let k := outer x hp
  let p := q
  let layout := oracleUnitPackedLayout x p hp
  let good := selectorPhysicalGoodCatalog M k
  let order := selectorPhysicalSortedSuffixRank good
  let width := selectorPhysicalBandWidth good
  let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
  let pos := layout.positions source hn
  let l := (finProdFinEquiv pos.1).val
  let r := (finProdFinEquiv pos.2).val
  let QL := order.symm ⟨l%width,Nat.mod_lt _ hw⟩
  let QR := order.symm ⟨r%width,Nat.mod_lt _ hw⟩
  (l/width,r/width,QL.1.val,QR.1.val)

/-- The four slab-free words of the endpoint `q`: bands and block masks. -/
def l2wPairWords (q : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let g := l2wGeomAt x hp hn source q
  (g.1,g.2.1,siteMask g.2.2.1,siteMask g.2.2.2)

/-- The labels of the endpoint `q` on side `side` (`l2Labels` at an index). -/
def l2wLabelsAt (q : ℕ) (side : Bool) : Fin (outer x hp) ⊕ Fin (outer x hp) → Bool × Bool :=
  let k := outer x hp
  let QL := (l2wSuffixAt x hp hn source q).1
  let QR := (l2wSuffixAt x hp hn source q).2
  let pair := deterministicBinaryLocatorMatrices (mid x hp) k Finset.univ
  let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction pair.2 QL.1.val)ᵀ *ᵥ
    walshVectorEquiv k QR.2.2)
  let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction pair.2 QR.1.val)ᵀ *ᵥ
    walshVectorEquiv k QL.2.2)
  let labelsL : Fin k → Bool × Bool := fun j => (QL.2.1 j,signsL j)
  let labelsR : Fin k → Bool × Bool := fun j => (QR.2.1 j,signsR j)
  if side then Sum.elim labelsR labelsL else Sum.elim labelsL labelsR

/-- The window test without `Fin` arithmetic: site `i` of the selected axis is inside iff
`(i+k-start mod k) mod k < W`. -/
def l2wInsideAt (opp : Bool) (start : ℕ) : Fin (outer x hp) ⊕ Fin (outer x hp) → Bool
  | .inl i => !opp && decide ((i.val+outer x hp-start%outer x hp)%outer x hp < l2Win x hp)
  | .inr i => opp && decide ((i.val+outer x hp-start%outer x hp)%outer x hp < l2Win x hp)

/-- The anchor labels (`lowWindowMixedGroupAnchor` written out): inside the window only the
pair bit is kept, outside both labels. -/
def l2wAnchorAt (labels : Fin (outer x hp) ⊕ Fin (outer x hp) → Bool × Bool) (opp : Bool)
    (start : ℕ) : Fin (outer x hp) ⊕ Fin (outer x hp) → Bool × Bool := fun u =>
  if l2wInsideAt x hp opp start u then
    (match u with
      | .inl _ => ((labels u).1,false)
      | .inr _ => (false,(labels u).2))
  else labels u

/-- The key code of the endpoint `q` at `(side, opp, start)`. -/
def l2wKeyAt (q : ℕ) (side opp : Bool) (start : ℕ) : ℕ :=
  l2wKeyCode (l2wAnchorAt x hp (l2wLabelsAt x hp hn source q side) opp start)

/-- The bucket signature of a pair at `(side, opp, start)`. -/
def l2wPairSig (q : ℕ) (side opp : Bool) (start : ℕ) : (ℕ × ℕ × ℕ × ℕ) × ℕ :=
  (l2wPairWords x hp hn source q,l2wKeyAt x hp hn source q side opp start)

/-- The group of pair `q` with run, side, class `(opp, rem)` and start. -/
def l2wPairGroup (q run : ℕ) (side opp : Bool) (rem start : ℕ) : L2WGroup (mid x hp) (outer x hp) :=
  let geom := l2wGeomAt x hp hn source q
  { bandL := geom.1
    bandR := geom.2.1
    blockL := geom.2.2.1
    blockR := geom.2.2.2
    run := run
    side := side
    opp := opp
    rem := rem
    start := start
    key := l2wAnchorAt x hp (l2wLabelsAt x hp hn source q side) opp start }

end PairData

/-! ## 2. Copy classes and column lists -/

section Classes

variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)

/-- Number of slabs `⌈n/s⌉` (`x.len = slabs·n²`). -/
def l2wSlabs : ℕ := (x.n+x.s-1)/x.s

/-- The opposite axis of copy rank `c` on side `side` (`l2Opp`). -/
def l2wOppOf (side : Bool) (c : ℕ) : Bool :=
  if h : c < l2Copies x hp plan then
    selectorLowCyclicChannelAxis side ((l2Rank x hp plan).symm ⟨c,h⟩).1.val
  else false

/-- The remaining budget of copy rank `c` on side `side` (`l2Rem`). -/
def l2wRemOf (side : Bool) (c : ℕ) : ℕ :=
  if h : c < l2Copies x hp plan then
    mid x hp/2-selectorLowChannelAxisUsed side (l2wOppOf x hp plan side c)
      ((l2Rank x hp plan).symm ⟨c,h⟩).1.val
  else 0

/-- The column list of the class `(side, opp, rem)`: slab-major, then copy rank, then degree. -/
def l2wColsOf (side opp : Bool) (rem : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (l2wSlabs x)).flatMap fun slab =>
    ((List.range (l2Copies x hp plan)).filter fun c =>
        l2wOppOf x hp plan side c == opp && l2wRemOf x hp plan side c == rem).flatMap fun c =>
      (List.range (l2Active x hp plan c)).map fun deg => (slab,c,deg)

/-- Class index `rem+(M/2+1)·(opp+2·side)`, below `4·(M/2+1)`. -/
def l2wKappa (side opp : Bool) (rem : ℕ) : ℕ :=
  rem+(mid x hp/2+1)*((if opp then 1 else 0)+2*(if side then 1 else 0))

end Classes

/-- Index `start+k·(opp+2·side)` of `(side, opp, start)`, below `4k`. -/
def l2wTau (k : ℕ) (side opp : Bool) (start : ℕ) : ℕ :=
  start+k*((if opp then 1 else 0)+2*(if side then 1 else 0))

/-! ## 3. The plan: items and grid chunking -/

/-- One group, as the index stage finds it: the class, the start, the run, and the bucket
`rows` (its pairs). The columns are `l2wColsOf side opp rem`. -/
structure L2WIItem where
  side : Bool
  opp : Bool
  start : ℕ
  run : ℕ
  rem : ℕ
  rows : List ℕ

/-- The `c`-chunks of a list (the last one may be shorter). -/
def l2wChunks {α : Type*} (c : ℕ) (l : List α) : List (List α) :=
  (List.range ((l.length+c-1)/c)).map fun i => (l.drop (i*c)).take c

section Plan

variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
  (plan : Plan x hp)

/-- The identity of an item: class, start, run and the signature of its rows. -/
def l2wIKey (it : L2WIItem) : Bool × Bool × ℕ × ℕ × ℕ × ((ℕ × ℕ × ℕ × ℕ) × ℕ) :=
  (it.side,it.opp,it.start,it.run,it.rem,l2wPairSig x hp hn source (it.rows.headD 0) it.side it.opp it.start)

/-- (pure, choice-free) What the index stage establishes about its items:
* each item is a nonempty duplicate-free bucket: exactly the pairs `< n²` with its signature;
  its class list is nonempty, its start `< k` and its run `< runs`;
* distinct items have distinct identities;
* every `(side, opp, start, run, rem, pair)` with a nonempty class list is in some item. -/
def L2WIGrid (items : List L2WIItem) : Prop :=
  (∀ it ∈ items, it.start < outer x hp ∧ it.run < runs x hp ∧ it.rows ≠ [] ∧ it.rows.Nodup ∧
    l2wColsOf x hp plan it.side it.opp it.rem ≠ [] ∧
    ∀ q, q ∈ it.rows ↔ (q < x.n*x.n ∧
      l2wPairSig x hp hn source q it.side it.opp it.start =
        l2wPairSig x hp hn source (it.rows.headD 0) it.side it.opp it.start)) ∧
  (items.map (l2wIKey x hp hn source)).Nodup ∧
  ∀ (side opp : Bool) (start run rem q : ℕ), start < outer x hp → run < runs x hp → q < x.n*x.n →
    l2wColsOf x hp plan side opp rem ≠ [] →
    ∃ it ∈ items, it.side = side ∧ it.opp = opp ∧ it.start = start ∧ it.run = run ∧
      it.rem = rem ∧ q ∈ it.rows

variable [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)

/-- The grid chunking of one group. -/
def l2wGridJobs (g : L2WGroup (mid x hp) (outer x hp)) (rows : List ℕ) (cols : List (ℕ × ℕ × ℕ)) :
    List (L2WJob (mid x hp) (outer x hp)) :=
  let d := l2wDepth x hp hW g
  (l2wChunks (l2wAction.rows^d) rows).flatMap fun R =>
    (l2wChunks (l2wAction.cols^d) cols).map fun C => ⟨g,d,R,C⟩

/-- The plan of a list of items: item by item, row chunk by row chunk, column chunk by column
chunk. The group of an item is the pair group of its first row. -/
def l2wIxPlan (items : List L2WIItem) : List (L2WJob (mid x hp) (outer x hp)) :=
  items.flatMap fun it =>
    l2wGridJobs x hp hW
      (l2wPairGroup x hp hn source (it.rows.headD 0) it.run it.side it.opp it.rem it.start) it.rows
      (l2wColsOf x hp plan it.side it.opp it.rem)

end Plan

/-! ## 4. Memory formats of the internal stages -/

section Formats

variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
  (plan : Plan x hp)

/-- The sorted good masks at `srt`, below `top`. -/
def L2WSortedAt (mem : ℕ → ℤ) (live : Set ℤ) (srt top : ℕ) : Prop :=
  (l2wSorted x hp).length = pcB x hp ∧
  (∀ j < pcB x hp, mem (srt+j) = (((l2wSorted x hp)[j]?.getD 0 : ℕ) : ℤ)) ∧
  srt+pcB x hp ≤ top ∧ oracleLightDenseSpan live srt (pcB x hp)

/-- The outer locator matrix `Γ.2` (row-major, `k × (M+k)`) at `xi`, below `top`. -/
def L2WGammaAt (mem : ℕ → ℤ) (live : Set ℤ) (xi top : ℕ) : Prop :=
  (∀ (i : Fin (outer x hp)) (q : Fin (pcW x hp)),
    mem (xi+i.val*pcW x hp+q.val) = (((pcΓ x hp).2 i q).val : ℤ)) ∧
  xi+outer x hp*pcW x hp ≤ top ∧ oracleLightDenseSpan live xi (outer x hp*pcW x hp)

/-- Row stride of the pair table: four words and `4k` key codes. -/
def l2wPairStride : ℕ := 4+4*outer x hp

/-- The pair table at `pt`, below `top`: row `q < n²` holds `l2wPairWords q` and the key codes
`l2wKeyAt q side opp start` at offset `4+l2wTau k side opp start`. -/
def L2WPairTabAt (mem : ℕ → ℤ) (live : Set ℤ) (pt top : ℕ) : Prop :=
  (∀ q < x.n*x.n,
    Seg mem (pt+q*l2wPairStride x hp)
      [((l2wPairWords x hp hn source q).1 : ℤ),((l2wPairWords x hp hn source q).2.1 : ℤ),
        ((l2wPairWords x hp hn source q).2.2.1 : ℤ),((l2wPairWords x hp hn source q).2.2.2 : ℤ)] ∧
    ∀ (side opp : Bool) (start : ℕ), start < outer x hp →
      mem (pt+q*l2wPairStride x hp+4+l2wTau (outer x hp) side opp start) =
        (l2wKeyAt x hp hn source q side opp start : ℤ)) ∧
  pt+x.n*x.n*l2wPairStride x hp ≤ top ∧ oracleLightDenseSpan live pt (x.n*x.n*l2wPairStride x hp)

/-- The class lists at `ct`, below `top`: class `κ = l2wKappa side opp rem` has the header
`[cp, len]` at `ct+2κ` and the triples of `l2wColsOf side opp rem` at `cp`. -/
def L2WColsAt (mem : ℕ → ℤ) (live : Set ℤ) (ct top : ℕ) : Prop :=
  ct+2*(4*(mid x hp/2+1)) ≤ top ∧ oracleLightDenseSpan live ct (2*(4*(mid x hp/2+1))) ∧
  ∀ (side opp : Bool) (rem : ℕ), rem ≤ mid x hp/2 → ∃ cp : ℕ,
    Seg mem (ct+2*l2wKappa x hp side opp rem)
      [(cp : ℤ),((l2wColsOf x hp plan side opp rem).length : ℤ)] ∧
    (∀ b : Fin (l2wColsOf x hp plan side opp rem).length, Seg mem (cp+3*b.val)
      [((l2wColsOf x hp plan side opp rem)[b].1 : ℤ),((l2wColsOf x hp plan side opp rem)[b].2.1 : ℤ),
        ((l2wColsOf x hp plan side opp rem)[b].2.2 : ℤ)]) ∧
    cp+3*(l2wColsOf x hp plan side opp rem).length ≤ top ∧
    oracleLightDenseSpan live cp (3*(l2wColsOf x hp plan side opp rem).length)

/-- The buckets at `bt`, below `top`: for each `(side, opp, start)` the header `[πp, nb, op]` at
`bt+3τ`, a permutation `π` of `[0,n²)` at `πp` and offsets `off 0 = 0 < … < off nb = n²` at
`op`; the pairs of one bucket `[off b, off (b+1))` share their signature, and different
buckets have different signatures. -/
def L2WBucketsAt (mem : ℕ → ℤ) (live : Set ℤ) (bt top : ℕ) : Prop :=
  bt+3*(4*outer x hp) ≤ top ∧ oracleLightDenseSpan live bt (3*(4*outer x hp)) ∧
  ∀ (side opp : Bool) (start : ℕ), start < outer x hp →
    ∃ (πp nb op : ℕ) (π off : ℕ → ℕ),
      Seg mem (bt+3*l2wTau (outer x hp) side opp start) [(πp : ℤ),(nb : ℤ),(op : ℤ)] ∧
      (∀ i < x.n*x.n, mem (πp+i) = (π i : ℤ) ∧ π i < x.n*x.n) ∧
      (∀ i < x.n*x.n, ∀ j < x.n*x.n, π i = π j → i = j) ∧
      (∀ b ≤ nb, mem (op+b) = (off b : ℤ)) ∧
      off 0 = 0 ∧ off nb = x.n*x.n ∧ (∀ b < nb, off b < off (b+1)) ∧
      (∀ b < nb, ∀ i, off b ≤ i → i < off (b+1) →
        l2wPairSig x hp hn source (π i) side opp start =
          l2wPairSig x hp hn source (π (off b)) side opp start) ∧
      (∀ b < nb, ∀ b' < nb, b ≠ b' →
        l2wPairSig x hp hn source (π (off b)) side opp start ≠
          l2wPairSig x hp hn source (π (off b')) side opp start) ∧
      πp+x.n*x.n ≤ top ∧ op+nb+1 ≤ top ∧
      oracleLightDenseSpan live πp (x.n*x.n) ∧ oracleLightDenseSpan live op (nb+1)

end Formats

/-! ## 5. Stage predicates -/

/-- After setup: record `[fr, srt, xi, lay, B]` (`lay = gh.lay` reaches the pass context through
`stop = mem (lay+10)`; `B = pcB`), the sorted catalog and `Γ.2`. -/
def L2WISetup (ps : PlanStage) : L2Pred := fun lim x _ hp _ source plan gh mem live r fr =>
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  ∃ srt xi : ℕ, Seg mem r [(fr : ℤ),(srt : ℤ),(xi : ℤ),(gh.lay : ℤ),(pcB x hp : ℤ)] ∧
    oracleLightDenseSpan live r 5 ∧ r+5 ≤ fr ∧ gh.lay+11 ≤ srt ∧ gh.lay+11 ≤ xi ∧
    L2WSortedAt x hp mem live srt r ∧ L2WGammaAt x hp mem live xi r

/-- After the pair table: record `[fr, srt, xi, lay, B, pt]`. -/
def L2WIPairs (ps : PlanStage) : L2Pred := fun lim x _ hp hn source plan gh mem live r fr =>
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  ∃ srt xi pt : ℕ, Seg mem r [(fr : ℤ),(srt : ℤ),(xi : ℤ),(gh.lay : ℤ),(pcB x hp : ℤ),(pt : ℤ)] ∧
    oracleLightDenseSpan live r 6 ∧ r+6 ≤ fr ∧ gh.lay+11 ≤ srt ∧ gh.lay+11 ≤ xi ∧ gh.lay+11 ≤ pt ∧
    L2WSortedAt x hp mem live srt r ∧ L2WGammaAt x hp mem live xi r ∧
    L2WPairTabAt x hp hn source mem live pt r

/-- After the class lists: record `[fr, srt, xi, lay, B, pt, ct]`. -/
def L2WICols (ps : PlanStage) : L2Pred := fun lim x _ hp hn source plan gh mem live r fr =>
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  ∃ srt xi pt ct : ℕ,
    Seg mem r [(fr : ℤ),(srt : ℤ),(xi : ℤ),(gh.lay : ℤ),(pcB x hp : ℤ),(pt : ℤ),(ct : ℤ)] ∧
    oracleLightDenseSpan live r 7 ∧ r+7 ≤ fr ∧ gh.lay+11 ≤ srt ∧ gh.lay+11 ≤ xi ∧
    gh.lay+11 ≤ pt ∧ gh.lay+11 ≤ ct ∧
    L2WSortedAt x hp mem live srt r ∧ L2WGammaAt x hp mem live xi r ∧
    L2WPairTabAt x hp hn source mem live pt r ∧ L2WColsAt x hp plan mem live ct r

/-- After the buckets: record `[fr, srt, xi, lay, B, pt, ct, bt]`. -/
def L2WIBuckets (ps : PlanStage) : L2Pred := fun lim x _ hp hn source plan gh mem live r fr =>
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  ∃ srt xi pt ct bt : ℕ,
    Seg mem r [(fr : ℤ),(srt : ℤ),(xi : ℤ),(gh.lay : ℤ),(pcB x hp : ℤ),(pt : ℤ),(ct : ℤ),(bt : ℤ)] ∧
    oracleLightDenseSpan live r 8 ∧ r+8 ≤ fr ∧ gh.lay+11 ≤ srt ∧ gh.lay+11 ≤ xi ∧
    gh.lay+11 ≤ pt ∧ gh.lay+11 ≤ ct ∧ gh.lay+11 ≤ bt ∧
    L2WSortedAt x hp mem live srt r ∧ L2WGammaAt x hp mem live xi r ∧
    L2WPairTabAt x hp hn source mem live pt r ∧ L2WColsAt x hp plan mem live ct r ∧
    L2WBucketsAt x hp hn source mem live bt r

/-- The native output of the index stage: the plan of a grid of items (or no job when
`k = 0`) at the record. -/
def L2WIOut (ps : PlanStage) : L2Pred := fun lim x _ hp hn source plan gh mem live r fr =>
  L2LaidAt ps lim x hp source plan gh mem live gh.lay ∧ gh.lay+11 ≤ r ∧
  ((outer x hp = 0 ∧ L2WPlanAt ([] : List (L2WJob (mid x hp) (outer x hp))) gh.lay (pcB x hp) mem live r fr) ∨
    ∃ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp) (items : List L2WIItem),
      L2WIGrid x hp hn source plan items ∧
      L2WPlanAt (l2wIxPlan x hp hn source plan hW items) gh.lay (pcB x hp) mem live r fr)

end

end Frontier
end APSPResearch

/-! ## 6a. Proofs of the math parts -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial

noncomputable section

theorem l2wWin_le_proof {x : OracleInst} {hp : 0 < x.p} (hk : 0 < outer x hp) :
    l2Win x hp ≤ outer x hp := by
  have hM : 1 ≤ mid x hp := by
    by_contra h
    have h0 : mid x hp = 0 := by omega
    simp [outer, h0] at hk
  have hc : 10*mid x hp ≤ ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ := by
    have h1 : ((10*mid x hp : ℕ) : ℝ) ≤ (10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ) := by
      push_cast; nlinarith [(Nat.cast_nonneg (mid x hp) : (0:ℝ) ≤ _)]
    exact_mod_cast h1.trans (Nat.le_ceil _)
  show (36*mid x hp+24)/25 ≤ ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ - mid x hp
  omega

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

theorem l2w_inside_val {k : ℕ} (i s : Fin k) : (i.val+k-s.val%k)%k = (i-s).val := by
  rw [Fin.sub_def]
  simp only
  rw [Nat.mod_eq_of_lt s.isLt]
  congr 1
  omega

theorem l2w_mem_sites_iff [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp) (opp : Bool)
    (s : Fin (outer x hp)) (u : Fin (outer x hp) ⊕ Fin (outer x hp)) :
    u ∈ selectorLowMixedCyclicSites hW opp s ↔ l2wInsideAt x hp opp s.val u = true := by
  constructor
  · intro hu
    have hex : ∃ i, u = selectorLowCyclicAxis opp i ∧ (i-s).val < l2Win x hp := by
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hu
      refine ⟨s+⟨j.val,j.isLt.trans_le hW⟩,rfl,?_⟩
      rw [add_sub_cancel_left]
      exact j.isLt
    obtain ⟨i,rfl,hi⟩ := hex
    cases opp <;>
      simpa only [selectorLowCyclicAxis, l2wInsideAt, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        Bool.true_and, decide_eq_true_eq, l2w_inside_val] using hi
  · intro hu
    have key : ∀ (i : Fin (outer x hp)), (i-s).val < l2Win x hp →
        selectorLowCyclicAxis opp i ∈ selectorLowMixedCyclicSites hW opp s := by
      intro i hi
      have hm := l2wSiteEmbed_mem hW opp s ⟨(i-s).val,hi⟩
      have he : l2wSiteEmbed hW opp s ⟨(i-s).val,hi⟩ = selectorLowCyclicAxis opp i := by
        change selectorLowCyclicAxis opp (s+(⟨(i-s).val,_⟩ : Fin _)) = _
        congr 1
        rw [show (⟨(i-s).val,_⟩ : Fin (outer x hp)) = i-s from Fin.ext rfl]
        exact add_sub_cancel s i
      rwa [he] at hm
    cases u with
    | inl i =>
      cases opp
      · simp only [l2wInsideAt, Bool.not_false, Bool.true_and, decide_eq_true_eq, l2w_inside_val] at hu
        exact key i hu
      · simp [l2wInsideAt] at hu
    | inr i =>
      cases opp
      · simp [l2wInsideAt] at hu
      · simp only [l2wInsideAt, Bool.true_and, decide_eq_true_eq, l2w_inside_val] at hu
        exact key i hu

end

end Frontier
end APSPResearch

namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial
noncomputable section
variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

theorem l2w_anchor_eq {inside : Fin (outer x hp) ⊕ Fin (outer x hp) → Prop} [DecidablePred inside]
    (opp : Bool) (start : ℕ) (labels : Fin (outer x hp) ⊕ Fin (outer x hp) → Bool × Bool)
    (h : ∀ u, inside u ↔ l2wInsideAt x hp opp start u = true) :
    lowWindowMixedGroupAnchor inside (lowWindowMixedGroupKey inside labels) =
      l2wAnchorAt x hp labels opp start := by
  funext u
  simp only [lowWindowMixedGroupAnchor, lowWindowMixedGroupKey, lowWindowSplit,
    Equiv.coe_fn_symm_mk, l2wAnchorAt]
  by_cases hu : inside u
  · rw [dif_pos hu, if_pos ((h u).1 hu)]
    cases u <;> rfl
  · rw [dif_neg hu, if_neg (fun h' => hu ((h u).2 h'))]

theorem l2wGeomAt_congr {q q' : ℕ} (h : q%(x.n*x.n) = q'%(x.n*x.n)) :
    l2wGeomAt x hp hn source q = l2wGeomAt x hp hn source q' := by
  obtain ⟨h1,h2⟩ := l2w_positions_congr (hp := hp) (hn := hn) (source := source) h
  simp only [l2wGeomAt]
  rw [h1,h2]

theorem l2wSuffixAt_congr {q q' : ℕ} (h : q%(x.n*x.n) = q'%(x.n*x.n)) :
    l2wSuffixAt x hp hn source q = l2wSuffixAt x hp hn source q' := by
  obtain ⟨h1,h2⟩ := l2w_positions_congr (hp := hp) (hn := hn) (source := source) h
  simp only [l2wSuffixAt]
  rw [h1,h2]

theorem l2wGeom_eq_at (ρ : L2Req x hp plan) :
    l2wGeom x hp hn source plan ρ = l2wGeomAt x hp hn source ρ.pair :=
  (show l2wGeom x hp hn source plan ρ = l2wGeomAt x hp hn source ρ.q from rfl).trans
    (l2wGeomAt_congr (by show ρ.q%(x.n*x.n) = ρ.q%(x.n*x.n)%(x.n*x.n); rw [Nat.mod_mod]))

theorem l2Labels_eq_at (ρ : L2Req x hp plan) :
    l2Labels x hp hn source plan ρ = l2wLabelsAt x hp hn source ρ.pair ρ.1.2.1 := by
  have h0 : l2Labels x hp hn source plan ρ = l2wLabelsAt x hp hn source ρ.q ρ.1.2.1 := rfl
  have h1 : ρ.q%(x.n*x.n) = ρ.pair%(x.n*x.n) := by
    show ρ.q%(x.n*x.n) = ρ.q%(x.n*x.n)%(x.n*x.n); rw [Nat.mod_mod]
  rw [h0]
  unfold l2wLabelsAt
  rw [l2wSuffixAt_congr h1]

theorem l2wGroupOf_pair_proof [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    (ρ : L2Req x hp plan) (s : Fin (outer x hp)) :
    l2wGroupOf x hp hn source plan hW ρ s =
      l2wPairGroup x hp hn source ρ.pair ρ.run ρ.1.2.1 (l2Opp x hp plan ρ) (l2Rem x hp plan ρ) s.val := by
  have hg := l2wGeom_eq_at (hn := hn) (source := source) ρ
  have hl := l2Labels_eq_at (hn := hn) (source := source) ρ
  have hk := l2w_anchor_eq (x := x) (hp := hp) (inside := l2Inside x hp plan hW ρ s) (l2Opp x hp plan ρ) s.val
    (l2Labels x hp hn source plan ρ) (fun u => l2w_mem_sites_iff hW _ s u)
  simp only [l2wGroupOf, l2wPairGroup, hg]
  rw [hk, hl]

end
end Frontier
end APSPResearch

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2w_digits_inj {b : ℕ} (hb : 0 < b) : ∀ (m : ℕ) (d d' : Fin m → ℕ), (∀ i, d i < b) →
    (∀ i, d' i < b) → ∑ i, d i*b^i.val = ∑ i, d' i*b^i.val → d = d' := by
  intro m
  induction m with
  | zero => intro d d' _ _ _; funext i; exact i.elim0
  | succ m ih =>
    intro d d' hd hd' h
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at h
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ] at h
    have e1 : ∀ f : Fin (m+1) → ℕ, ∑ i : Fin m, f i.succ*(b^i.val*b) = b*∑ i : Fin m, f i.succ*b^i.val := by
      intro f; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1,e1] at h
    have h0 : d 0 = d' 0 := by
      have := congrArg (· % b) h
      simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hd 0),Nat.mod_eq_of_lt (hd' 0)] at this
      exact this
    have hr : ∑ i : Fin m, d i.succ*b^i.val = ∑ i : Fin m, d' i.succ*b^i.val := by
      rw [h0] at h
      exact Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel h)
    have := ih (fun i => d i.succ) (fun i => d' i.succ) (fun i => hd _) (fun i => hd' _) hr
    funext i
    refine Fin.cases h0 (fun j => ?_) i
    exact congrFun this j

theorem l2wKeyCode_inj {k : ℕ} {a b : Fin k ⊕ Fin k → Bool × Bool} (h : l2wKeyCode a = l2wKeyCode b) :
    a = b := by
  let dg : Bool × Bool → ℕ := fun p => (if p.1 then 1 else 0)+(if p.2 then 2 else 0)
  have hlt : ∀ p, dg p < 4 := by intro p; rcases p with ⟨_|_,_|_⟩ <;> simp [dg]
  have hinj : ∀ p q, dg p = dg q → p = q := by
    intro p q; rcases p with ⟨_|_,_|_⟩ <;> rcases q with ⟨_|_,_|_⟩ <;> simp [dg]
  have := l2w_digits_inj (by norm_num : 0 < 4) (k+k) (fun i => dg (a (finSumFinEquiv.symm i)))
    (fun i => dg (b (finSumFinEquiv.symm i))) (fun _ => hlt _) (fun _ => hlt _) h
  funext u
  have hu := congrFun this (finSumFinEquiv u)
  simp only [Equiv.symm_apply_apply] at hu
  exact hinj _ _ hu

theorem siteMask_inj {N : ℕ} {s t : Finset (Fin N)} (h : siteMask s = siteMask t) : s = t := by
  have e : ∀ u : Finset (Fin N), siteMask u = ∑ i : Fin N, (if i ∈ u then 1 else 0)*2^i.val := by
    intro u
    simp only [siteMask,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_ite_mem,Finset.univ_inter]
  rw [e,e] at h
  have := l2w_digits_inj (by norm_num : 0 < 2) N (fun i => if i ∈ s then 1 else 0)
    (fun i => if i ∈ t then 1 else 0) (fun i => by split_ifs <;> norm_num)
    (fun i => by split_ifs <;> norm_num) h
  ext i
  have hi := congrFun this i
  by_cases h1 : i ∈ s <;> by_cases h2 : i ∈ t <;> simp_all

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}

theorem l2wPairGroup_eq_iff_proof (q q' run : ℕ) (side opp : Bool) (rem start : ℕ) :
    l2wPairGroup x hp hn source q run side opp rem start =
        l2wPairGroup x hp hn source q' run side opp rem start ↔
      l2wPairSig x hp hn source q side opp start = l2wPairSig x hp hn source q' side opp start := by
  constructor
  · intro h
    have h1 := congrArg L2WGroup.bandL h
    have h2 := congrArg L2WGroup.bandR h
    have h3 := congrArg L2WGroup.blockL h
    have h4 := congrArg L2WGroup.blockR h
    have h5 := congrArg L2WGroup.key h
    simp only [l2wPairGroup] at h1 h2 h3 h4 h5
    simp only [l2wPairSig,l2wPairWords,l2wKeyAt,h1,h2,h3,h4,h5]
  · intro h
    simp only [l2wPairSig,l2wPairWords,l2wKeyAt,Prod.mk.injEq] at h
    obtain ⟨⟨h1,h2,h3,h4⟩,h5⟩ := h
    simp only [l2wPairGroup,h1,h2,siteMask_inj h3,siteMask_inj h4,l2wKeyCode_inj h5]

end

end Frontier
end APSPResearch

namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section

/-! ### Chunks -/

section Chunks
variable {α : Type*}

theorem l2wChunks_mem_iff {c : ℕ} (hc : 0 < c) {l R : List α} :
    R ∈ l2wChunks c l ↔ ∃ i, i*c < l.length ∧ R = (l.drop (i*c)).take c := by
  simp only [l2wChunks,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    refine ⟨i,?_,rfl⟩
    have h := (Nat.le_div_iff_mul_le hc).1 (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at h
    omega
  · rintro ⟨i,hi,rfl⟩
    refine ⟨i,?_,rfl⟩
    apply Nat.lt_of_succ_le
    apply (Nat.le_div_iff_mul_le hc).2
    rw [Nat.succ_mul]
    omega

theorem l2w_chunk_mem {c i : ℕ} {l : List α} {a : α} :
    a ∈ (l.drop (i*c)).take c ↔ ∃ m, i*c ≤ m ∧ m < i*c+c ∧ ∃ h : m < l.length, l[m] = a := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨t,ht,rfl⟩
    simp only [List.length_take,List.length_drop] at ht
    refine ⟨i*c+t,by omega,by omega,by omega,?_⟩
    simp [List.getElem_take,List.getElem_drop]
  · rintro ⟨m,h1,h2,h3,rfl⟩
    refine ⟨m-i*c,by simp only [List.length_take,List.length_drop]; omega,?_⟩
    simp only [List.getElem_take,List.getElem_drop]
    congr 1
    omega

theorem l2w_chunk_ne_nil {c i : ℕ} (hc : 0 < c) {l : List α} (h : i*c < l.length) :
    (l.drop (i*c)).take c ≠ [] := by
  intro h0
  have := congrArg List.length h0
  simp only [List.length_take,List.length_drop,List.length_nil] at this
  omega

theorem l2w_chunk_length_le {c i : ℕ} {l : List α} : ((l.drop (i*c)).take c).length ≤ c := by
  simp only [List.length_take]; omega

theorem l2w_chunk_full {c i : ℕ} {l : List α} (h : i*c+c ≤ l.length) :
    ((l.drop (i*c)).take c).length = c := by
  simp only [List.length_take,List.length_drop]; omega

theorem l2w_chunk_nodup {c i : ℕ} {l : List α} (h : l.Nodup) : ((l.drop (i*c)).take c).Nodup :=
  (h.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)

theorem l2w_chunk_unique {c i j : ℕ} (hc : 0 < c) {l : List α} (h : l.Nodup) {a : α}
    (hi : a ∈ (l.drop (i*c)).take c) (hj : a ∈ (l.drop (j*c)).take c) : i = j := by
  obtain ⟨m,m1,m2,m3,rfl⟩ := l2w_chunk_mem.1 hi
  obtain ⟨m',m1',m2',m3',he⟩ := l2w_chunk_mem.1 hj
  have hm : m' = m := (List.Nodup.getElem_inj_iff h).1 he
  subst hm
  rcases lt_trichotomy i j with hij|hij|hij
  · have := Nat.mul_le_mul_right c (Nat.succ_le_of_lt hij); rw [Nat.succ_mul] at this; omega
  · exact hij
  · have := Nat.mul_le_mul_right c (Nat.succ_le_of_lt hij); rw [Nat.succ_mul] at this; omega

theorem l2w_chunk_cover {c : ℕ} (hc : 0 < c) {l : List α} {a : α} (h : a ∈ l) :
    ∃ i, i*c < l.length ∧ a ∈ (l.drop (i*c)).take c := by
  obtain ⟨m,hm,rfl⟩ := List.mem_iff_getElem.1 h
  have h1 := Nat.div_mul_le_self m c
  have h2 := Nat.lt_div_mul_add (a := m) hc
  exact ⟨m/c,by omega,l2w_chunk_mem.2 ⟨m,h1,by omega,hm,rfl⟩⟩

theorem l2w_chunk_inj {c i j : ℕ} (hc : 0 < c) {l : List α} (h : l.Nodup) (hi : i*c < l.length)
    (he : (l.drop (i*c)).take c = (l.drop (j*c)).take c) : i = j := by
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (l2w_chunk_ne_nil hc hi)
  exact l2w_chunk_unique hc h ha (he ▸ ha)

theorem l2w_chunk_last {c i j : ℕ} {l : List α} (hi : i*c < l.length) (hj : j*c < l.length)
    (hij : i ≠ j) : i*c+c ≤ l.length ∨ j*c+c ≤ l.length := by
  rcases lt_or_gt_of_ne hij with h|h
  · have := Nat.mul_le_mul_right c (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at this; omega
  · have := Nat.mul_le_mul_right c (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at this; omega

end Chunks

end
end Frontier
end APSPResearch

namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section

section Rect
variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

theorem l2w_divmod {A c C : ℕ} (hc : c < C) : (A*C+c)/C = A ∧ (A*C+c)%C = c := by
  have hC : 0 < C := by omega
  constructor
  · rw [Nat.add_comm,Nat.add_mul_div_right _ _ hC,Nat.div_eq_of_lt hc,zero_add]
  · rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hc]

omit [NeZero x.p] in
theorem l2Active_mod (j : ℕ) : l2Active x hp plan (j%l2Copies x hp plan) = l2Active x hp plan j := by
  simp only [l2Active,Nat.mod_mod]

theorem l2wOpp_eq (ρ : L2Req x hp plan) :
    l2Opp x hp plan ρ = l2wOppOf x hp plan ρ.1.2.1 (ρ.1.1%l2Copies x hp plan) := by
  simp only [l2Opp,L2Req.copy,l2wOppOf,dif_pos ρ.mod_lt]

theorem l2wRem_eq (ρ : L2Req x hp plan) :
    l2Rem x hp plan ρ = l2wRemOf x hp plan ρ.1.2.1 (ρ.1.1%l2Copies x hp plan) := by
  simp only [l2Rem,l2wRemOf,dif_pos ρ.mod_lt,l2wOpp_eq,L2Req.copy]

theorem l2w_ep_val (ρ : L2Req x hp plan) :
    ρ.q = ρ.1.1/l2Copies x hp plan/runs x hp ∧ ρ.run = ρ.1.1/l2Copies x hp plan%runs x hp := by
  simp [L2Req.q,L2Req.run,L2Req.endpoint,finProdFinEquiv_symm_apply,Fin.coe_divNat,Fin.coe_modNat]

theorem l2w_col_mem (ρ : L2Req x hp plan) :
    ρ.col ∈ l2wColsOf x hp plan ρ.1.2.1 (l2Opp x hp plan ρ) (l2Rem x hp plan ρ) := by
  have hq : ρ.q < (x.n*x.n)*l2wSlabs x := by
    have := (((finProdFinEquiv (m := x.len) (n := runs x hp)).symm ρ.endpoint).1).isLt
    change ρ.q < x.len at this
    rw [mul_comm]; exact this
  have hc : ρ.col = (ρ.q/(x.n*x.n),ρ.1.1%l2Copies x hp plan,ρ.1.2.2) := rfl
  rw [hc]
  simp only [l2wColsOf,List.mem_flatMap,List.mem_range,List.mem_filter,List.mem_map]
  refine ⟨ρ.q/(x.n*x.n),Nat.div_lt_of_lt_mul hq,ρ.1.1%l2Copies x hp plan,⟨ρ.mod_lt,?_⟩,ρ.1.2.2,?_,rfl⟩
  · simp [l2wOpp_eq,l2wRem_eq]
  · rw [l2Active_mod]; exact ρ.2.2

theorem l2w_req_of {q run : ℕ} {side opp : Bool} {rem : ℕ} {col : ℕ × ℕ × ℕ}
    (hq : q < x.n*x.n) (hr : run < runs x hp) (hc : col ∈ l2wColsOf x hp plan side opp rem) :
    ∃ ρ : L2Req x hp plan,
      ρ.1 = (((col.1*(x.n*x.n)+q)*runs x hp+run)*l2Copies x hp plan+col.2.1,side,col.2.2) ∧
      ρ.pair = q ∧ ρ.col = col ∧ ρ.run = run ∧ ρ.1.2.1 = side ∧
      l2Opp x hp plan ρ = opp ∧ l2Rem x hp plan ρ = rem := by
  simp only [l2wColsOf,List.mem_flatMap,List.mem_range,List.mem_filter,List.mem_map] at hc
  obtain ⟨slab,hs,c,⟨hc1,hcf⟩,deg,hd,rfl⟩ := hc
  simp only [Bool.and_eq_true,beq_iff_eq] at hcf
  obtain ⟨ho,hm⟩ := hcf
  set N := x.n*x.n with hN
  set R := runs x hp with hR
  set C := l2Copies x hp plan with hCdef
  have hlen : x.len = l2wSlabs x*N := rfl
  have e1 : slab*N+q < x.len := by
    rw [hlen]
    calc slab*N+q < slab*N+N := by omega
      _ = (slab+1)*N := by ring
      _ ≤ l2wSlabs x*N := Nat.mul_le_mul_right _ hs
  have e2 : (slab*N+q)*R+run < x.len*R :=
    calc (slab*N+q)*R+run < (slab*N+q)*R+R := by omega
      _ = (slab*N+q+1)*R := by ring
      _ ≤ x.len*R := Nat.mul_le_mul_right _ e1
  have e3 : ((slab*N+q)*R+run)*C+c < l2Jobs x hp plan :=
    calc ((slab*N+q)*R+run)*C+c < ((slab*N+q)*R+run)*C+C := by omega
      _ = ((slab*N+q)*R+run+1)*C := by ring
      _ ≤ (x.len*R)*C := Nat.mul_le_mul_right _ e2
  obtain ⟨d1,m1⟩ := l2w_divmod (A := (slab*N+q)*R+run) hc1
  have hRp : run < R := hr
  obtain ⟨d2,m2⟩ := l2w_divmod (A := slab*N+q) (C := R) hRp
  obtain ⟨d3,m3⟩ := l2w_divmod (A := slab) (C := N) hq
  have hact : deg < l2Active x hp plan (((slab*N+q)*R+run)*C+c) := by
    rw [← l2Active_mod, m1]; exact hd
  let ρ : L2Req x hp plan := ⟨(((slab*N+q)*R+run)*C+c,side,deg),e3,hact⟩
  obtain ⟨hq',hr'⟩ := l2w_ep_val ρ
  refine ⟨ρ,rfl,?_,?_,?_,rfl,?_,?_⟩
  · show ρ.q%N = q
    rw [hq']; simp only [ρ]; rw [d1,d2,m3]
  · show (ρ.q/N,ρ.1.1%C,deg) = (slab,c,deg)
    rw [hq']; simp only [ρ]; rw [d1,d2,d3,m1]
  · rw [hr']; simp only [ρ]; rw [d1,m2]
  · rw [l2wOpp_eq]; simp only [ρ]; rw [m1,ho]
  · rw [l2wRem_eq]; simp only [ρ]; rw [m1,hm]

end Rect

end
end Frontier
end APSPResearch

namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section

theorem l2wColsOf_nodup {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp}
    (side opp : Bool) (rem : ℕ) : (l2wColsOf x hp plan side opp rem).Nodup := by
  unfold l2wColsOf
  rw [List.nodup_flatMap]
  refine ⟨fun slab _ => ?_,?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun c _ => List.nodup_range.map (fun a b h => by simpa using h),?_⟩
    refine (List.nodup_iff_pairwise_ne.1 (List.nodup_range.filter _)).imp ?_
    intro c c' hne t h1 h2
    simp only [List.mem_map] at h1 h2
    obtain ⟨_,_,rfl⟩ := h1
    obtain ⟨_,_,h⟩ := h2
    exact hne (congrArg (fun t => t.2.1) h).symm
  · refine (List.nodup_iff_pairwise_ne.1 List.nodup_range).imp ?_
    intro s s' hne t h1 h2
    simp only [List.mem_flatMap,List.mem_map] at h1 h2
    obtain ⟨_,_,_,_,rfl⟩ := h1
    obtain ⟨_,_,_,_,h⟩ := h2
    exact hne (congrArg (fun t => t.1) h).symm

end
end Frontier
end APSPResearch

namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section

section Grid
variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

theorem l2wAction_rows_pow_pos (d : ℕ) : 0 < l2wAction.rows^d := by
  obtain ⟨t,_,hr,-⟩ := l2wAction_spec
  rw [hr]; positivity

theorem l2wAction_cols_pow_pos (d : ℕ) : 0 < l2wAction.cols^d := by
  obtain ⟨t,_,-,-,hc,-⟩ := l2wAction_spec
  rw [hc]; positivity

variable [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)

theorem l2wGridJobs_mem {g : L2WGroup (mid x hp) (outer x hp)} {rows : List ℕ}
    {cols : List (ℕ × ℕ × ℕ)} {J : L2WJob (mid x hp) (outer x hp)} :
    J ∈ l2wGridJobs x hp hW g rows cols ↔ ∃ i i',
      i*l2wAction.rows^(l2wDepth x hp hW g) < rows.length ∧
      i'*l2wAction.cols^(l2wDepth x hp hW g) < cols.length ∧
      J = ⟨g,l2wDepth x hp hW g,
        (rows.drop (i*l2wAction.rows^(l2wDepth x hp hW g))).take (l2wAction.rows^(l2wDepth x hp hW g)),
        (cols.drop (i'*l2wAction.cols^(l2wDepth x hp hW g))).take (l2wAction.cols^(l2wDepth x hp hW g))⟩ := by
  simp only [l2wGridJobs,List.mem_flatMap,List.mem_map,l2wChunks_mem_iff (l2wAction_rows_pow_pos _),
    l2wChunks_mem_iff (l2wAction_cols_pow_pos _)]
  constructor
  · rintro ⟨R,⟨i,hi,rfl⟩,C,⟨i',hi',rfl⟩,rfl⟩
    exact ⟨i,i',hi,hi',rfl⟩
  · rintro ⟨i,i',hi,hi',rfl⟩
    exact ⟨_,⟨i,hi,rfl⟩,_,⟨i',hi',rfl⟩,rfl⟩

theorem l2wGridJobs_nodup {g : L2WGroup (mid x hp) (outer x hp)} {rows : List ℕ}
    {cols : List (ℕ × ℕ × ℕ)} (hr : rows.Nodup) (hc : cols.Nodup) :
    (l2wGridJobs x hp hW g rows cols).Nodup := by
  have hR := l2wAction_rows_pow_pos (l2wDepth x hp hW g)
  have hC := l2wAction_cols_pow_pos (l2wDepth x hp hW g)
  have hch : ∀ {α : Type} (c : ℕ) (l : List α), 0 < c → l.Nodup → (l2wChunks c l).Nodup := by
    intro α c l hc0 hl
    unfold l2wChunks
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj he
    rw [List.mem_range] at hi hj
    have hi₁ : i*c < l.length := by
      have := (Nat.le_div_iff_mul_le hc0).1 (Nat.succ_le_of_lt hi); rw [Nat.succ_mul] at this; omega
    have hj₁ : j*c < l.length := by
      have := (Nat.le_div_iff_mul_le hc0).1 (Nat.succ_le_of_lt hj); rw [Nat.succ_mul] at this; omega
    exact l2w_chunk_inj hc0 hl hi₁ he
  unfold l2wGridJobs
  simp only
  rw [List.nodup_flatMap]
  refine ⟨fun R _ => (hch _ cols hC hc).map (fun C C' h => by cases h; rfl),?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.1 (hch _ rows hR hr))
  intro R R' _ _ hne J h1 h2
  obtain ⟨C,_,rfl⟩ := List.mem_map.1 h1
  obtain ⟨C',_,h⟩ := List.mem_map.1 h2
  exact hne (congrArg L2WJob.rows h).symm

end Grid

end
end Frontier
end APSPResearch

namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section

section Main
variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)

/-- The group of an item. -/
abbrev l2wItemGroup (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (it : L2WIItem) : L2WGroup (mid x hp) (outer x hp) :=
  l2wPairGroup x hp hn source (it.rows.headD 0) it.run it.side it.opp it.rem it.start

theorem l2wIxPlan_mem {items : List L2WIItem} {J : L2WJob (mid x hp) (outer x hp)} :
    J ∈ l2wIxPlan x hp hn source plan hW items ↔ ∃ it ∈ items,
      J ∈ l2wGridJobs x hp hW (l2wItemGroup x hp hn source it) it.rows
        (l2wColsOf x hp plan it.side it.opp it.rem) := by
  simp only [l2wIxPlan,List.mem_flatMap]

theorem l2wItem_group {items : List L2WIItem} (h : L2WIGrid x hp hn source plan items)
    {it : L2WIItem} (hit : it ∈ items) {q : ℕ} (hq : q ∈ it.rows) :
    l2wPairGroup x hp hn source q it.run it.side it.opp it.rem it.start = l2wItemGroup x hp hn source it :=
  (l2wPairGroup_eq_iff_proof _ _ _ _ _ _ _).2 (((h.1 it hit).2.2.2.2.2 q).1 hq).2

theorem l2wItem_inj {items : List L2WIItem} (h : L2WIGrid x hp hn source plan items)
    {it it' : L2WIItem} (hit : it ∈ items) (hit' : it' ∈ items)
    (he : l2wItemGroup x hp hn source it = l2wItemGroup x hp hn source it') : it = it' := by
  have h1 := congrArg L2WGroup.run he
  have h2 := congrArg L2WGroup.side he
  have h3 := congrArg L2WGroup.opp he
  have h4 := congrArg L2WGroup.rem he
  have h5 := congrArg L2WGroup.start he
  simp only [l2wItemGroup,l2wPairGroup] at h1 h2 h3 h4 h5
  unfold l2wItemGroup at he
  rw [← h1,← h2,← h3,← h4,← h5] at he
  have hs := (l2wPairGroup_eq_iff_proof _ _ _ _ _ _ _).1 he
  refine List.inj_on_of_nodup_map h.2.1 hit hit' ?_
  simp only [l2wIKey,hs]
  rw [h1,h2,h3,h4,h5]

set_option maxHeartbeats 1000000 in
theorem l2wIxGrid_good_proof {items : List L2WIItem} (h : L2WIGrid x hp hn source plan items) :
    L2WPlanGood x hp hn source plan hW (l2wIxPlan x hp hn source plan hW items) := by
  set D := l2wIxPlan x hp hn source plan hW items with hD
  -- jobs of the plan
  have hmem : ∀ J, J ∈ D ↔ ∃ it ∈ items, ∃ i i',
      i*l2wAction.rows^(l2wDepth x hp hW (l2wItemGroup x hp hn source it)) < it.rows.length ∧
      i'*l2wAction.cols^(l2wDepth x hp hW (l2wItemGroup x hp hn source it)) <
        (l2wColsOf x hp plan it.side it.opp it.rem).length ∧
      J = ⟨l2wItemGroup x hp hn source it,l2wDepth x hp hW (l2wItemGroup x hp hn source it),
        (it.rows.drop (i*l2wAction.rows^(l2wDepth x hp hW (l2wItemGroup x hp hn source it)))).take
          (l2wAction.rows^(l2wDepth x hp hW (l2wItemGroup x hp hn source it))),
        ((l2wColsOf x hp plan it.side it.opp it.rem).drop
          (i'*l2wAction.cols^(l2wDepth x hp hW (l2wItemGroup x hp hn source it)))).take
          (l2wAction.cols^(l2wDepth x hp hW (l2wItemGroup x hp hn source it)))⟩ := by
    intro J
    rw [hD,l2wIxPlan_mem]
    simp only [l2wGridJobs_mem]
  -- the plan has no duplicate job
  have hnodup : D.Nodup := by
    rw [hD]
    unfold l2wIxPlan
    rw [List.nodup_flatMap]
    have hcolsNodup : ∀ it ∈ items, (l2wColsOf x hp plan it.side it.opp it.rem).Nodup := by
      intro it _
      exact l2wColsOf_nodup _ _ _
    refine ⟨fun it hit => l2wGridJobs_nodup hW (h.1 it hit).2.2.2.1 (hcolsNodup it hit),?_⟩
    have hp' := List.pairwise_map.1 (List.nodup_iff_pairwise_ne.1 h.2.1)
    refine List.Pairwise.imp_of_mem ?_ hp'
    intro it it' hit hit' hne J h1 h2
    obtain ⟨i,i',-,-,rfl⟩ := (l2wGridJobs_mem hW).1 h1
    obtain ⟨j,j',-,-,he⟩ := (l2wGridJobs_mem hW).1 h2
    have := l2wItem_inj h hit hit' (congrArg L2WJob.grp he)
    exact hne (congrArg _ this)
  have hNN : 0 < x.n*x.n := Nat.mul_pos hn hn
  refine ⟨?_,?_,?_,?_⟩
  · -- exact cover
    intro ρ s
    have hg := l2wGroupOf_pair_proof (hn := hn) (source := source) hW ρ s
    have hcol := l2w_col_mem ρ
    have hpq : ρ.pair < x.n*x.n := Nat.mod_lt _ hNN
    obtain ⟨it,hit,hs,ho,hst,hr,hm,hq⟩ := h.2.2 ρ.1.2.1 (l2Opp x hp plan ρ) s.val ρ.run
      (l2Rem x hp plan ρ) ρ.pair s.isLt (((finProdFinEquiv (m := x.len) (n := runs x hp)).symm ρ.endpoint).2).isLt
      hpq (List.ne_nil_of_mem hcol)
    have hG : l2wGroupOf x hp hn source plan hW ρ s = l2wItemGroup x hp hn source it := by
      rw [hg]
      have := l2wItem_group h hit hq
      rw [hs,ho,hst,hr,hm] at this
      exact this
    rw [← hs,← ho,← hm] at hcol
    set d := l2wDepth x hp hW (l2wItemGroup x hp hn source it)
    obtain ⟨i,hi,hiq⟩ := l2w_chunk_cover (l2wAction_rows_pow_pos d) hq
    obtain ⟨i',hi',hic⟩ := l2w_chunk_cover (l2wAction_cols_pow_pos d) hcol
    have hJ := (hmem _).2 ⟨it,hit,i,i',hi,hi',rfl⟩
    obtain ⟨j,hj,hDj⟩ := List.mem_iff_getElem.1 hJ
    have hra : ρ.pair ∈ D[j].rows := by rw [hDj]; exact hiq
    have hcb : ρ.col ∈ D[j].cols := by rw [hDj]; exact hic
    obtain ⟨a,ha,hDa⟩ := List.mem_iff_getElem.1 hra
    obtain ⟨b,hb,hDb⟩ := List.mem_iff_getElem.1 hcb
    refine ⟨⟨⟨j,hj⟩,⟨a,ha⟩,⟨b,hb⟩⟩,⟨?_,hDa,hDb⟩,?_⟩
    · show D[j].grp = _
      rw [hDj,hG]
    · rintro ⟨⟨j',hj'⟩,⟨a',ha'⟩,⟨b',hb'⟩⟩ ⟨h1,h2,h3⟩
      change D[j'].grp = _ at h1
      change D[j'].rows[a'] = _ at h2
      change D[j'].cols[b'] = _ at h3
      obtain ⟨it₂,hit₂,i₂,i₂',hi₂,hi₂',hD₂⟩ := (hmem _).1 (List.getElem_mem hj')
      have hit : it₂ = it := l2wItem_inj h hit₂ hit
        ((congrArg L2WJob.grp hD₂).symm.trans (h1.trans hG))
      subst hit
      have hr₂ : ρ.pair ∈ D[j'].rows := h2 ▸ List.getElem_mem ha'
      have hc₂ : ρ.col ∈ D[j'].cols := h3 ▸ List.getElem_mem hb'
      rw [hD₂] at hr₂ hc₂
      have e1 := l2w_chunk_unique (l2wAction_rows_pow_pos d) (h.1 it₂ hit₂).2.2.2.1 hr₂ hiq
      have e2 := l2w_chunk_unique (l2wAction_cols_pow_pos d) (l2wColsOf_nodup _ _ _) hc₂ hic
      subst e1 e2
      have hjj : j' = j := (List.Nodup.getElem_inj_iff hnodup).1 (hD₂.trans hDj.symm)
      subst hjj
      have hrn : D[j'].rows.Nodup := by
        rw [hD₂]; exact l2w_chunk_nodup (h.1 it₂ hit₂).2.2.2.1
      have hcn : D[j'].cols.Nodup := by
        rw [hD₂]; exact l2w_chunk_nodup (l2wColsOf_nodup _ _ _)
      have haa : a' = a := (List.Nodup.getElem_inj_iff hrn).1 (h2.trans hDa.symm)
      have hbb : b' = b := (List.Nodup.getElem_inj_iff hcn).1 (h3.trans hDb.symm)
      subst haa hbb
      rfl
  · -- no junk
    have key : ∀ J ∈ D, ∀ (a : Fin J.rows.length) (b : Fin J.cols.length),
        ∃ (ρ : L2Req x hp plan) (s : Fin (outer x hp)),
          ρ.1 = l2wReqOf x hp plan J.grp J.rows[a] J.cols[b] ∧
          J.grp = l2wGroupOf x hp hn source plan hW ρ s ∧ J.rows[a] = ρ.pair ∧ J.cols[b] = ρ.col := by
      intro J hJ a b
      obtain ⟨it,hit,i,i',hi,hi',rfl⟩ := (hmem _).1 hJ
      have hq : _ ∈ it.rows := List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem a.isLt))
      have hc : _ ∈ l2wColsOf x hp plan it.side it.opp it.rem :=
        List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem b.isLt))
      have hqlt := (((h.1 it hit).2.2.2.2.2 _).1 hq).1
      obtain ⟨ρ,h1,h2,h3,h4,h5,h6,h7⟩ := l2w_req_of (plan := plan) hqlt (h.1 it hit).2.1 hc
      refine ⟨ρ,⟨it.start,(h.1 it hit).1⟩,?_,?_,h2.symm,h3.symm⟩
      · rw [h1]; rfl
      · rw [l2wGroupOf_pair_proof hW,h2,h4,h5,h6,h7]
        exact (l2wItem_group h hit hq).symm
    exact fun e => key _ (List.getElem_mem _) e.2.1 e.2.2
  · -- shape
    have key : ∀ J ∈ D, J.depth = l2wDepth x hp hW J.grp ∧
        0 < J.rows.length ∧ J.rows.length ≤ l2wAction.rows^J.depth ∧
        0 < J.cols.length ∧ J.cols.length ≤ l2wAction.cols^J.depth := by
      intro J hJ
      obtain ⟨it,hit,i,i',hi,hi',rfl⟩ := (hmem _).1 hJ
      exact ⟨rfl,List.length_pos_of_ne_nil (l2w_chunk_ne_nil (l2wAction_rows_pow_pos _) hi),
        l2w_chunk_length_le,List.length_pos_of_ne_nil (l2w_chunk_ne_nil (l2wAction_cols_pow_pos _) hi'),
        l2w_chunk_length_le⟩
    exact fun j => key _ (List.getElem_mem _)
  · -- grid chunking
    have key : ∀ J ∈ D, ∀ J' ∈ D, J.grp = J'.grp →
        (J.rows = J'.rows ∨ J.rows.Disjoint J'.rows) ∧
        (J.cols = J'.cols ∨ J.cols.Disjoint J'.cols) ∧
        (J.rows.length < l2wAction.rows^J.depth → J'.rows.length < l2wAction.rows^J'.depth →
          J.rows = J'.rows) ∧
        (J.cols.length < l2wAction.cols^J.depth → J'.cols.length < l2wAction.cols^J'.depth →
          J.cols = J'.cols) := by
      intro J hJ J' hJ' hg
      obtain ⟨it,hit,i,i',hi,hi',rfl⟩ := (hmem _).1 hJ
      obtain ⟨it₂,hit₂,j,j',hj,hj',rfl⟩ := (hmem _).1 hJ'
      have e := l2wItem_inj h hit hit₂ hg
      subst e
      have hRn := (h.1 it hit).2.2.2.1
      have hCn := l2wColsOf_nodup (hp := hp) (plan := plan) it.side it.opp it.rem
      refine ⟨?_,?_,?_,?_⟩
      · by_cases hij : i = j
        · exact Or.inl (by rw [hij])
        · exact Or.inr (fun z h1 h2 => hij (l2w_chunk_unique (l2wAction_rows_pow_pos _) hRn h1 h2))
      · by_cases hij : i' = j'
        · exact Or.inl (by rw [hij])
        · exact Or.inr (fun z h1 h2 => hij (l2w_chunk_unique (l2wAction_cols_pow_pos _) hCn h1 h2))
      · intro p1 p2
        by_cases hij : i = j
        · rw [hij]
        · rcases l2w_chunk_last hi hj hij with h'|h'
          · exact absurd (l2w_chunk_full h') (Nat.ne_of_lt p1)
          · exact absurd (l2w_chunk_full h') (Nat.ne_of_lt p2)
      · intro p1 p2
        by_cases hij : i' = j'
        · rw [hij]
        · rcases l2w_chunk_last hi' hj' hij with h'|h'
          · exact absurd (l2w_chunk_full h') (Nat.ne_of_lt p1)
          · exact absurd (l2w_chunk_full h') (Nat.ne_of_lt p2)
    exact fun i j hg => key _ (List.getElem_mem _) _ (List.getElem_mem _) hg

end Main

end
end Frontier
end APSPResearch


namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial

noncomputable section

/-! ## 6. Math parts -/

/-- (S) The window fits the outer letters: `⌊(36M+24)/25⌋ ≤ ⌈10.107·M⌉-M` once `k > 0`. -/
theorem l2wWin_le {x : OracleInst} {hp : 0 < x.p} (hk : 0 < outer x hp) :
    l2Win x hp ≤ outer x hp := by
  exact l2wWin_le_proof hk

/-- (M) A request's group is the pair group of its endpoint, its run, its side and its class.
Proof: `l2wGeom ρ = l2wGeomAt ρ.q`, `l2Labels ρ = l2wLabelsAt ρ.q side` (unfolding), the slab
congruences of `FrontierL2_Build_IndexSlab` (`ρ.q mod n² = ρ.pair`), and
`lowWindowMixedGroupAnchor (l2Inside ρ s) (key labels) = l2wAnchorAt labels opp s` (the window
membership `i ∈ selectorLowMixedCyclicSites hW opp s ↔ (i-s).val < W`, `l2wSiteOffset_lt`). -/
theorem l2wGroupOf_pair {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    (ρ : L2Req x hp plan) (s : Fin (outer x hp)) :
    l2wGroupOf x hp hn source plan hW ρ s =
      l2wPairGroup x hp hn source ρ.pair ρ.run ρ.1.2.1 (l2Opp x hp plan ρ) (l2Rem x hp plan ρ) s.val := by
  exact l2wGroupOf_pair_proof hW ρ s

/-- (S/M) With run, side, class and start fixed, two pairs have the same group iff they have
the same signature. Proof: `siteMask` is injective on `Finset (Fin N)` (binary digits) and
`l2wKeyCode` is injective (base-4 digits); bands are equal by the first two words. -/
theorem l2wPairGroup_eq_iff {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} (q q' run : ℕ) (side opp : Bool) (rem start : ℕ) :
    l2wPairGroup x hp hn source q run side opp rem start =
        l2wPairGroup x hp hn source q' run side opp rem start ↔
      l2wPairSig x hp hn source q side opp start = l2wPairSig x hp hn source q' side opp start := by
  exact l2wPairGroup_eq_iff_proof q q' run side opp rem start

/-- (M/L) A grid of items gives a good plan. Proof:
* rectangle: for an item `it` with group `g` (`l2wPairGroup` of its first row),
  `(∃ ρ s, l2wGroupOf ρ s = g ∧ ρ.pair = a ∧ ρ.col = b) ↔ a ∈ it.rows ∧ b ∈ l2wColsOf …`:
  `l2wGroupOf_pair`, `l2wPairGroup_eq_iff`, and the request
  `(((slab·n²+a)·runs+run)·copies+c, side, deg)` of `b = (slab, c, deg)` (valid iff
  `b ∈ l2wColsOf`, since `x.len = slabs·n²` and `l2Active` depends on `job mod copies`);
* exact cover: the item is unique by `l2wIKey` nodup + `l2wPairGroup_eq_iff`; the slot is the chunk
  of the row index and of the column index (both lists `Nodup`);
* no junk: the decoded request of a slot is valid and has the item's group;
* shape: chunks are nonempty and of length `≤ action.rows^d` / `action.cols^d`;
* chunking: within an item, equal column chunks have equal column index, and only the last row
  chunk is partial (dually for rows). -/
theorem l2wIxGrid_good {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    {items : List L2WIItem} (h : L2WIGrid x hp hn source plan items) :
    L2WPlanGood x hp hn source plan hW (l2wIxPlan x hp hn source plan hW items) := by
  exact l2wIxGrid_good_proof hW h

/-! ## 7. Native parts -/

/-- (setup, native M) Read the pass context at `stop = mem (lay+10)`; call the proved locator
and catalog phases (`frontierPC_locators_done`, `pcCatalogPhase`; frame
`coverArgVals x hp fr₀ fr`, `InputFacts` from `L2LaidAt`) at `ptr = fr`. They leave `Γ` at
`pcMatBase` (`PCLocatorsReady`) and the masks in some order at `pcCatBase+1`
(`PCCatalogReady`); copy `Γ.2` to `xi`, sort the `B` masks by rank counting into `srt`
(`l2wSorted` is the ascending list of the catalog's masks), write the record. Clock
`cheapTime` of the two phases plus `O(B²+k(M+k))`; inside `h2Clock` through `l2LayEnv_le`. -/
theorem frontierL2WI_setup (ps : PlanStage) : Nonempty (L2Stage (L2DPre ps) (L2WISetup ps)) := by
  sorry

/-- (pairs, native L) For every pair `q < n²`: the residue `μ(ab+q) mod p` (`oraclePackedTarget`,
`cyclicRequestPosition`; the source is `Kept` below `loBase`), the positions `l, r`, the bands
`l/width`, the sorted ranks `(l mod width)/4^k` and the masks `srt[·]`, the label bits
`(l mod 4^k)/2^k`, `l mod 2^k`, the GF(2) signs (restricted column `j` is the column of `Γ.2` at the `j`-th
**largest** element of the block's complement, since `binaryLocatorIndex` uses the descending
`retainedIndices`; dotted with the other side's opposite bits), then for each `(side, opp, start)` the
key code `l2wKeyAt`. Work `O(n²·k·(M+k))`. -/
theorem frontierL2WI_pairs (ps : PlanStage) : Nonempty (L2Stage (L2WISetup ps) (L2WIPairs ps)) := by
  sorry

/-- (cols, native M/L) For every copy rank `c < copies`: channel index `c / (|shiftsL|·|shiftsR|)`,
its size group and the visitor subset (`selectorLowGradedChannel`: lexicographic subsets of
`Fin 2M`), the axis counts, hence `l2wOppOf side c` and `l2wRemOf side c`; `l2Active c` from the
lengths array of `L2BLayout`. Then the class headers and the class lists `l2wColsOf`
(slab-major). Work `O(copies·M + Σ_classes |cols|)`. -/
theorem frontierL2WI_cols (ps : PlanStage) : Nonempty (L2Stage (L2WIPairs ps) (L2WICols ps)) := by
  sorry

/-- (buckets, native L) For each `(side, opp, start)`: an LSD radix sort of `[0,n²)` by the
signature (five words; digits in base `n²`, a fixed number of passes since every word is
`≤ (2n)^{O(1)}`; `radixPass`/`countSort` with `oracleLightCountSort_initialized`), then one scan
for the bucket offsets. Work `O(k·n²)`. -/
theorem frontierL2WI_buckets (ps : PlanStage) :
    Nonempty (L2Stage (L2WICols ps) (L2WIBuckets ps)) := by
  sorry

/-- (jobs, native L) Decide `k = 0` (no job: record `[fr, tab, 0]`) or `W ≤ k` (`l2wWin_le`).
For `(side, opp, start)`, bucket `b`, run `< runs`, `rem ≤ M/2` with a nonempty class list (in
this order), emit the item `⟨side, opp, start, run, rem, π[off b, off (b+1))⟩`: the depth
`clog_{a.inner} inner(rem)` (`inner = Σ_{j ≤ rem·W/k} C(W,j)`), the ten group words of the first
row (`l2wGroupWords (l2wPairGroup …) = [words, run, side, opp, rem, start, key]`, read from the pair
table), and one 8-word row per (row chunk, column chunk) pointing into `π` and into the class
list. `L2WIGrid` holds by the bucket facts. Work `O(#groups + #jobs) ≤ O(k·l2Packed+n²·polylog)`. -/
theorem frontierL2WI_jobs (ps : PlanStage) : Nonempty (L2Stage (L2WIBuckets ps) (L2WIOut ps)) := by
  sorry

/-! ## 8. Composition (proved) -/

/-- (glue) The native output and the grid lemma give the indexed postcondition. -/
theorem l2wIOut_indexed {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {gh : L2Ghost}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
    (h : L2WIOut ps lim x hp hn source plan gh mem live r fr) :
    L2WIndexed ps lim x hp hn source plan gh mem live r fr := by
  obtain ⟨hLaid,hLay,h⟩ := h
  refine ⟨hLaid,hLay,?_⟩
  rcases h with ⟨hk,hAt⟩|⟨hk,hW,items,hGrid,hAt⟩
  · exact ⟨[],Or.inl ⟨hk,rfl⟩,hAt⟩
  · exact ⟨_,Or.inr ⟨hk,hW,l2wIxGrid_good hW hGrid⟩,hAt⟩

/-- (composition) `frontierL2W_index` from the parts. -/
theorem frontierL2W_index_of_parts : type_of% @APSPResearch.Frontier.frontierL2W_index := fun ps => by
  obtain ⟨S₁⟩ := frontierL2WI_setup ps
  obtain ⟨S₂⟩ := frontierL2WI_pairs ps
  obtain ⟨S₃⟩ := frontierL2WI_cols ps
  obtain ⟨S₄⟩ := frontierL2WI_buckets ps
  obtain ⟨S₅⟩ := frontierL2WI_jobs ps
  exact ⟨(S₁.seq (S₂.seq (S₃.seq (S₄.seq S₅)))).mapPost
    fun _ _ _ _ _ _ _ _ _ _ _ _ h => l2wIOut_indexed h⟩

/-- The final form. -/
theorem frontierL2W_index_done : type_of% @APSPResearch.Frontier.frontierL2W_index :=
  frontierL2W_index_of_parts

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierL2W_index_done
#print axioms APSPResearch.Frontier.l2wIxGrid_good
#print axioms APSPResearch.Frontier.l2wGroupOf_pair

end

/-! ### merged from `FrontierL2_Build_IBucketsMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, buckets: the pure part

* the signature code `l2wSigCode R s = (((w₀R+w₁)R+w₂)R+w₃)R+w₄` is injective on words `< R`;
* the break list `l2wBrk f j` of a function (the places `i ≤ j` where `f` changes) and the
  bucket facts of the offsets it gives when `f` is monotone.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Signature codes -/

/-- The base-`R` code of a signature. -/
def l2wSigCode (R : ℕ) (s : (ℕ × ℕ × ℕ × ℕ) × ℕ) : ℕ :=
  (((s.1.1*R+s.1.2.1)*R+s.1.2.2.1)*R+s.1.2.2.2)*R+s.2

/-- All five words of a signature are below `R`. -/
def L2wSigLt (R : ℕ) (s : (ℕ × ℕ × ℕ × ℕ) × ℕ) : Prop :=
  s.1.1 < R ∧ s.1.2.1 < R ∧ s.1.2.2.1 < R ∧ s.1.2.2.2 < R ∧ s.2 < R

theorem l2w_dm {A c R : ℕ} (hc : c < R) : (A*R+c)/R = A ∧ (A*R+c)%R = c := by
  have hR : 0 < R := by omega
  constructor
  · rw [Nat.add_comm,Nat.add_mul_div_right _ _ hR,Nat.div_eq_of_lt hc,zero_add]
  · rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hc]

theorem l2wSigCode_inj {R : ℕ} {s t : (ℕ × ℕ × ℕ × ℕ) × ℕ} (hs : L2wSigLt R s) (ht : L2wSigLt R t)
    (h : l2wSigCode R s = l2wSigCode R t) : s = t := by
  obtain ⟨⟨a0,a1,a2,a3⟩,a4⟩ := s
  obtain ⟨⟨b0,b1,b2,b3⟩,b4⟩ := t
  obtain ⟨s0,s1,s2,s3,s4⟩ := hs
  obtain ⟨t0,t1,t2,t3,t4⟩ := ht
  simp only [l2wSigCode] at h s0 s1 s2 s3 s4 t0 t1 t2 t3 t4 ⊢
  have e4 := congrArg (· % R) h
  have f4 := congrArg (· / R) h
  simp only [(l2w_dm s4).1,(l2w_dm s4).2,(l2w_dm t4).1,(l2w_dm t4).2] at e4 f4
  have e3 := congrArg (· % R) f4
  have f3 := congrArg (· / R) f4
  simp only [(l2w_dm s3).1,(l2w_dm s3).2,(l2w_dm t3).1,(l2w_dm t3).2] at e3 f3
  have e2 := congrArg (· % R) f3
  have f2 := congrArg (· / R) f3
  simp only [(l2w_dm s2).1,(l2w_dm s2).2,(l2w_dm t2).1,(l2w_dm t2).2] at e2 f2
  have e1 := congrArg (· % R) f2
  have f1 := congrArg (· / R) f2
  simp only [(l2w_dm s1).1,(l2w_dm s1).2,(l2w_dm t1).1,(l2w_dm t1).2] at e1 f1
  subst e4 e3 e2 e1 f1
  rfl

theorem l2wSigCode_lt {R : ℕ} {s : (ℕ × ℕ × ℕ × ℕ) × ℕ} (hs : L2wSigLt R s) :
    l2wSigCode R s < R^5 := by
  obtain ⟨⟨a0,a1,a2,a3⟩,a4⟩ := s
  obtain ⟨s0,s1,s2,s3,s4⟩ := hs
  simp only [l2wSigCode] at s0 s1 s2 s3 s4 ⊢
  have step : ∀ {A c m : ℕ}, A < R^m → c < R → A*R+c < R^(m+1) := by
    intro A c m hA hc
    rw [pow_succ]
    calc A*R+c < A*R+R := by omega
      _ = (A+1)*R := by ring
      _ ≤ R^m*R := Nat.mul_le_mul_right _ hA
  have h1 : a0 < R^1 := by simpa using s0
  exact step (step (step (step h1 s1) s2) s3) s4

/-! ## Word bounds -/

theorem siteMask_lt' {N : ℕ} (s : Finset (Fin N)) : siteMask s < 2^N := by
  have e : siteMask s = ∑ i : Fin N, (if i ∈ s then 1 else 0)*2^i.val := by
    simp only [siteMask,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_ite_mem,Finset.univ_inter]
  rw [e]
  calc ∑ i : Fin N, (if i ∈ s then 1 else 0)*2^i.val ≤ ∑ i : Fin N, 2^i.val :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ = ∑ i ∈ Finset.range N, 2^i := Fin.sum_univ_eq_sum_range (fun i => 2^i) N
    _ < 2^N := by
      have := Nat.geomSum_eq (le_refl 2) N
      have h2 : ∑ i ∈ Finset.range N, 2^i = 2^N-1 := by
        rw [this]; simp
      rw [h2]
      have : 0 < 2^N := by positivity
      omega

theorem l2wKeyCode_lt' {k : ℕ} (key : Fin k ⊕ Fin k → Bool × Bool) : l2wKeyCode key < 4^(k+k) := by
  unfold l2wKeyCode
  have hd : ∀ i : Fin (k+k), ((if (key (finSumFinEquiv.symm i)).1 then 1 else 0)+
      (if (key (finSumFinEquiv.symm i)).2 then 2 else 0)) ≤ 3 := by
    intro i; split_ifs <;> simp
  calc ∑ i : Fin (k+k), ((if (key (finSumFinEquiv.symm i)).1 then 1 else 0)+
        (if (key (finSumFinEquiv.symm i)).2 then 2 else 0))*4^i.val
      ≤ ∑ i : Fin (k+k), 3*4^i.val := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hd i)
    _ = ∑ i ∈ Finset.range (k+k), 3*4^i := Fin.sum_univ_eq_sum_range (fun i => 3*4^i) (k+k)
    _ < 4^(k+k) := by
      have h : ∀ m, ∑ i ∈ Finset.range m, 3*4^i = 4^m-1 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ,ih,pow_succ]
          have : 1 ≤ 4^m := Nat.one_le_pow _ _ (by norm_num)
          omega
      rw [h]
      have : 0 < 4^(k+k) := by positivity
      omega

section Words
variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}

theorem l2wGeomAt_band_lt (q : ℕ) :
    (l2wGeomAt x hp hn source q).1 < x.n*x.p ∧ (l2wGeomAt x hp hn source q).2.1 < x.n*x.p := by
  have hside : oracleUnitSide x.p ≤ x.p := (oracleUnitSide_bounds hp).2.1
  have key : ∀ a : Fin x.n × Fin (oracleUnitPackedLayout x q hp).side,
      (finProdFinEquiv a).val < x.n*x.p := by
    intro a
    have h1 := (finProdFinEquiv a).isLt
    have h2 : (oracleUnitPackedLayout x q hp).side = oracleUnitSide x.p := rfl
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ (by rw [h2]; exact hside))
  simp only [l2wGeomAt]
  exact ⟨lt_of_le_of_lt (Nat.div_le_self _ _) (key _),lt_of_le_of_lt (Nat.div_le_self _ _) (key _)⟩

/-- Every word of a pair signature is below `R` once `n·p`, `2^{M+k}` and `4^{2k}` are. -/
theorem l2wPairSig_lt {R : ℕ} (hR1 : x.n*x.p ≤ R) (hR2 : 2^(mid x hp+outer x hp) ≤ R)
    (hR3 : 4^(outer x hp+outer x hp) ≤ R) (q : ℕ) (side opp : Bool) (start : ℕ) :
    L2wSigLt R (l2wPairSig x hp hn source q side opp start) := by
  obtain ⟨h1,h2⟩ := l2wGeomAt_band_lt (hn := hn) (source := source) (hp := hp) q
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact lt_of_lt_of_le h1 hR1
  · exact lt_of_lt_of_le h2 hR1
  · exact lt_of_lt_of_le (siteMask_lt' _) hR2
  · exact lt_of_lt_of_le (siteMask_lt' _) hR2
  · exact lt_of_lt_of_le (l2wKeyCode_lt' _) hR3

end Words

/-! ## Breaks -/

section Brk

/-- The break list: `0` and the places `i ≤ j` with `f i ≠ f (i-1)`. -/
def l2wBrk (f : ℕ → ℕ) : ℕ → List ℕ
  | 0 => [0]
  | j+1 => l2wBrk f j ++ (if f (j+1) = f j then [] else [j+1])

variable {f : ℕ → ℕ}

theorem l2wBrk_succ (j : ℕ) :
    l2wBrk f (j+1) = l2wBrk f j ++ (if f (j+1) = f j then [] else [j+1]) := rfl

theorem l2wBrk_mem {j i : ℕ} : i ∈ l2wBrk f j ↔ i = 0 ∨ (1 ≤ i ∧ i ≤ j ∧ f i ≠ f (i-1)) := by
  induction j with
  | zero => simp [l2wBrk]; omega
  | succ j ih =>
    rw [l2wBrk_succ,List.mem_append,ih]
    by_cases h : f (j+1) = f j
    · simp only [h,↓reduceIte,List.not_mem_nil,or_false]
      constructor
      · rintro (h0|⟨a,b,c⟩)
        · exact Or.inl h0
        · exact Or.inr ⟨a,by omega,c⟩
      · rintro (h0|⟨a,b,c⟩)
        · exact Or.inl h0
        · refine Or.inr ⟨a,?_,c⟩
          by_contra hb
          have : i = j+1 := by omega
          subst this
          exact c (by simpa using h)
    · simp only [h,↓reduceIte,List.mem_singleton]
      constructor
      · rintro ((h0|⟨a,b,c⟩)|rfl)
        · exact Or.inl h0
        · exact Or.inr ⟨a,by omega,c⟩
        · exact Or.inr ⟨by omega,le_rfl,by simpa using h⟩
      · rintro (h0|⟨a,b,c⟩)
        · exact Or.inl (Or.inl h0)
        · by_cases hb : i ≤ j
          · exact Or.inl (Or.inr ⟨a,hb,c⟩)
          · exact Or.inr (by omega)

theorem l2wBrk_sorted (j : ℕ) : (l2wBrk f j).Pairwise (· < ·) := by
  induction j with
  | zero => simp [l2wBrk]
  | succ j ih =>
    rw [l2wBrk_succ,List.pairwise_append]
    refine ⟨ih,?_,?_⟩
    · split_ifs <;> simp
    · intro a ha b hb
      split_ifs at hb
      · simp at hb
      · simp only [List.mem_singleton] at hb
        subst hb
        rcases l2wBrk_mem.1 ha with h|⟨_,h,_⟩ <;> omega

theorem l2wBrk_le {j i : ℕ} (h : i ∈ l2wBrk f j) : i ≤ j := by
  rcases l2wBrk_mem.1 h with h|⟨_,h,_⟩ <;> omega

theorem l2wBrk_ne_nil (j : ℕ) : l2wBrk f j ≠ [] :=
  List.ne_nil_of_mem (l2wBrk_mem.2 (Or.inl rfl))

theorem l2wBrk_length_pos (j : ℕ) : 0 < (l2wBrk f j).length :=
  List.length_pos_of_ne_nil (l2wBrk_ne_nil j)

theorem l2wBrk_length_le (j : ℕ) : (l2wBrk f j).length ≤ j+1 := by
  induction j with
  | zero => simp [l2wBrk]
  | succ j ih => rw [l2wBrk_succ,List.length_append]; split_ifs <;> simp <;> omega

theorem l2wBrk_zero (j : ℕ) : (l2wBrk f j)[0]'(l2wBrk_length_pos j) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [l2wBrk_succ]
    rw [List.getElem_append_left (l2wBrk_length_pos j)]
    exact ih

theorem l2w_sorted_lt_iff {L : List ℕ} (hL : L.Pairwise (· < ·)) {a b : ℕ} (ha : a < L.length)
    (hb : b < L.length) : L[a] < L[b] ↔ a < b := by
  constructor
  · intro h
    by_contra hab
    rcases lt_or_eq_of_le (not_lt.mp hab) with h'|h'
    · exact absurd (List.pairwise_iff_getElem.1 hL b a hb ha h') (by omega)
    · subst h'; exact lt_irrefl _ h
  · intro h
    exact List.pairwise_iff_getElem.1 hL a b ha hb h

/-- The offsets of a break list `L` with end `N`. -/
def l2wOff (L : List ℕ) (N b : ℕ) : ℕ := L.getD b N

theorem l2wOff_lt_of {L : List ℕ} {N b : ℕ} (hb : b < L.length) : l2wOff L N b = L[b] := by
  unfold l2wOff; rw [List.getD_eq_getElem _ _ hb]

theorem l2wOff_len {L : List ℕ} {N : ℕ} : l2wOff L N L.length = N := by
  simp [l2wOff]

/-- The bucket facts of the breaks of a function on `[0,N)`. -/
theorem l2wBrk_facts {N : ℕ} (hN : 0 < N) :
    let L := l2wBrk f (N-1)
    l2wOff L N 0 = 0 ∧ l2wOff L N L.length = N ∧
    (∀ b < L.length, l2wOff L N b < l2wOff L N (b+1)) ∧
    (∀ b < L.length, ∀ i, l2wOff L N b ≤ i → i < l2wOff L N (b+1) → f i = f (l2wOff L N b)) := by
  intro L
  have hS : L.Pairwise (· < ·) := l2wBrk_sorted _
  have hlt : ∀ c (hc : c < L.length), L[c] < N := fun c hc =>
    lt_of_le_of_lt (l2wBrk_le (List.getElem_mem hc)) (by omega)
  have hnext : ∀ b < L.length, l2wOff L N b < l2wOff L N (b+1) := by
    intro b hb
    rw [l2wOff_lt_of hb]
    by_cases hb1 : b+1 < L.length
    · rw [l2wOff_lt_of hb1]
      exact (l2w_sorted_lt_iff hS hb hb1).2 (by omega)
    · have : b+1 = L.length := by omega
      rw [this,l2wOff_len]
      exact hlt b hb
  refine ⟨?_,l2wOff_len,hnext,?_⟩
  · rw [l2wOff_lt_of (l2wBrk_length_pos _)]
    exact l2wBrk_zero _
  · intro b hb
    -- no break strictly inside a bucket
    have hno : ∀ i, l2wOff L N b < i → i < l2wOff L N (b+1) → i ∉ L := by
      intro i h1 h2 hi
      obtain ⟨c,hc,rfl⟩ := List.mem_iff_getElem.1 hi
      rw [l2wOff_lt_of hb] at h1
      have hbc : b < c := (l2w_sorted_lt_iff hS hb hc).1 h1
      by_cases hb1 : b+1 < L.length
      · rw [l2wOff_lt_of hb1] at h2
        have := (l2w_sorted_lt_iff hS hc hb1).1 h2
        omega
      · omega
    have hend : l2wOff L N (b+1) ≤ N := by
      by_cases hb1 : b+1 < L.length
      · rw [l2wOff_lt_of hb1]; exact (hlt _ hb1).le
      · have : b+1 = L.length := by omega
        rw [this,l2wOff_len]
    intro i h1 h2
    induction i with
    | zero =>
      have : l2wOff L N b = 0 := by omega
      rw [this]
    | succ i ih =>
      by_cases he : l2wOff L N b = i+1
      · rw [he]
      · have hmem := hno (i+1) (by omega) h2
        have hfi : f (i+1) = f i := by
          by_contra hne
          exact hmem (l2wBrk_mem.2 (Or.inr ⟨by omega,by omega,by simpa using hne⟩))
        rw [hfi]
        exact ih (by omega) (by omega)

/-- With `f` monotone on `[0,N)`, different buckets have different values. -/
theorem l2wBrk_distinct {N : ℕ} (hN : 0 < N) (hmono : ∀ i j, i ≤ j → j < N → f i ≤ f j)
    {b b' : ℕ} (hb : b < (l2wBrk f (N-1)).length) (hb' : b' < (l2wBrk f (N-1)).length)
    (hne : b ≠ b') :
    f (l2wOff (l2wBrk f (N-1)) N b) ≠ f (l2wOff (l2wBrk f (N-1)) N b') := by
  set L := l2wBrk f (N-1)
  have hS : L.Pairwise (· < ·) := l2wBrk_sorted _
  have hlt : ∀ c (hc : c < L.length), L[c] < N := fun c hc =>
    lt_of_le_of_lt (l2wBrk_le (List.getElem_mem hc)) (by omega)
  have key : ∀ b b', b < b' → (hb' : b' < L.length) → (hb : b < L.length) → f L[b] < f L[b'] := by
    intro b b' h hb' hb
    have hlt' : L[b] < L[b'] := (l2w_sorted_lt_iff hS hb hb').2 h
    rcases l2wBrk_mem.1 (List.getElem_mem hb') with h0|⟨h1,_,h3⟩
    · omega
    · have m1 := hmono L[b] (L[b']-1) (by omega) (by have := hlt b' hb'; omega)
      have m2 := hmono (L[b']-1) L[b'] (by omega) (hlt b' hb')
      omega
  rw [l2wOff_lt_of hb,l2wOff_lt_of hb']
  rcases lt_or_gt_of_ne hne with h|h
  · exact (key b b' h hb' hb).ne
  · exact (key b' b h hb hb').ne'

end Brk

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IBucketsFrame` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true
set_option linter.unusedSectionVars false

/-!
# L2 index stage: transport of the index formats

Every index format only reads cells below its `top`, and grows with the live set and with
`top`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {top top' : ℕ}

theorem l2wSpan_mono {live live' : Set ℤ} {b n : ℤ} (h : oracleLightDenseSpan live b n)
    (hl : live ⊆ live') : oracleLightDenseSpan live' b n :=
  fun i h1 h2 => hl (h i h1 h2)

theorem L2WSortedAt.transport {srt : ℕ} (h : L2WSortedAt x hp mem live srt top)
    (hm : ∀ z < top, mem' z = mem z) (hl : live ⊆ live') (ht : top ≤ top') :
    L2WSortedAt x hp mem' live' srt top' := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  exact ⟨h1,fun j hj => by rw [hm _ (by omega)]; exact h2 j hj,by omega,l2wSpan_mono h4 hl⟩

theorem L2WGammaAt.transport {xi : ℕ} (h : L2WGammaAt x hp mem live xi top)
    (hm : ∀ z < top, mem' z = mem z) (hl : live ⊆ live') (ht : top ≤ top') :
    L2WGammaAt x hp mem' live' xi top' := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨fun i q => ?_,by omega,l2wSpan_mono h3 hl⟩
  have hi : i.val*pcW x hp+q.val < outer x hp*pcW x hp := by
    have := Nat.mul_le_mul_right (pcW x hp) (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at this
    have := q.isLt
    omega
  rw [show xi+i.val*pcW x hp+q.val = xi+(i.val*pcW x hp+q.val) by omega,hm _ (by omega),
    ← show xi+i.val*pcW x hp+q.val = xi+(i.val*pcW x hp+q.val) by omega]
  exact h1 i q

theorem l2wPairRow_lt {q c : ℕ} (hq : q < x.n*x.n) (hc : c < l2wPairStride x hp) :
    q*l2wPairStride x hp+c < x.n*x.n*l2wPairStride x hp := by
  have := Nat.mul_le_mul_right (l2wPairStride x hp) (Nat.succ_le_of_lt hq)
  rw [Nat.succ_mul] at this
  omega

theorem l2wTau_lt {k start : ℕ} (side opp : Bool) (hs : start < k) :
    l2wTau k side opp start < 4*k := by
  unfold l2wTau
  cases side <;> cases opp <;> simp <;> omega

theorem L2WPairTabAt.transport {pt : ℕ} (h : L2WPairTabAt x hp hn source mem live pt top)
    (hm : ∀ z < top, mem' z = mem z) (hl : live ⊆ live') (ht : top ≤ top') :
    L2WPairTabAt x hp hn source mem' live' pt top' := by
  obtain ⟨h1,h2,h3⟩ := h
  have hS : l2wPairStride x hp = 4+4*outer x hp := rfl
  refine ⟨fun q hq => ⟨fun i hi => ?_,fun side opp start hs => ?_⟩,by omega,l2wSpan_mono h3 hl⟩
  · have hi' : i < 4 := by simpa using hi
    have := l2wPairRow_lt (x := x) (hp := hp) hq (c := i) (by omega)
    rw [hm _ (by omega)]
    exact (h1 q hq).1 i hi
  · have ht := l2wTau_lt side opp hs
    have := l2wPairRow_lt (x := x) (hp := hp) hq (c := 4+l2wTau (outer x hp) side opp start)
      (by omega)
    rw [hm _ (by omega)]
    exact (h1 q hq).2 side opp start hs

theorem l2wKappa_lt {side opp : Bool} {rem : ℕ} (h : rem ≤ mid x hp/2) :
    l2wKappa x hp side opp rem < 4*(mid x hp/2+1) := by
  unfold l2wKappa
  cases side <;> cases opp <;> simp <;> omega

theorem L2WColsAt.transport {ct : ℕ} (h : L2WColsAt x hp plan mem live ct top)
    (hm : ∀ z < top, mem' z = mem z) (hl : live ⊆ live') (ht : top ≤ top') :
    L2WColsAt x hp plan mem' live' ct top' := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨by omega,l2wSpan_mono h2 hl,fun side opp rem hr => ?_⟩
  obtain ⟨cp,a1,a2,a3,a4⟩ := h3 side opp rem hr
  have hk := l2wKappa_lt (x := x) (hp := hp) (side := side) (opp := opp) hr
  refine ⟨cp,fun i hi => ?_,fun b i hi => ?_,by omega,l2wSpan_mono a4 hl⟩
  · have hi' : i < 2 := by simpa using hi
    rw [hm _ (by omega)]; exact a1 i hi
  · have hi' : i < 3 := by simpa using hi
    have := b.isLt
    rw [hm _ (by omega)]; exact a2 b i hi

theorem L2WBucketsAt.transport {bt : ℕ} (h : L2WBucketsAt x hp hn source mem live bt top)
    (hm : ∀ z < top, mem' z = mem z) (hl : live ⊆ live') (ht : top ≤ top') :
    L2WBucketsAt x hp hn source mem' live' bt top' := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨by omega,l2wSpan_mono h2 hl,fun side opp start hs => ?_⟩
  obtain ⟨πp,nb,op,π,off,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13⟩ := h3 side opp start hs
  have hτ := l2wTau_lt side opp hs (k := outer x hp)
  refine ⟨πp,nb,op,π,off,fun i hi => ?_,fun i hi => ?_,a3,fun b hb => ?_,a5,a6,a7,a8,a9,
    by omega,by omega,l2wSpan_mono a12 hl,l2wSpan_mono a13 hl⟩
  · have hi' : i < 3 := by simpa using hi
    rw [hm _ (by omega)]; exact a1 i hi
  · rw [hm _ (by omega)]; exact a2 i hi
  · rw [hm _ (by omega)]; exact a4 b hb

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BankAlloc` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2: the allocation procedure (generic run)

`l2wbAllocBody pFill c` from the frame `[r, bt]`: read `len = M(r+2)`, `tab = M(r+1)`; for each
job `j < len` read the depth `M(tab+8j+4)`, compute `c^depth`, write the pointer
`M(bt+j) := ptr j` and zero the panel `[ptr j, ptr j+c^depth)` with `fill`. Returns `ptr len`.
Here `ptr j = bt+len+Σ_{i<j} c^{ds i}` (`l2wbAPtr`).

Also: the counting loop with a per-round budget (`IEnds.forVar`).
-/

namespace APSPResearch
namespace Frontier

open Light

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## Loops with a per-round budget -/

theorem IEnds.whileVar {σ : State} {r : Set ℤ} {c : Cond} {s : Stmt} {Q : State → Set ℤ → Prop}
    (I : ℕ → State → Set ℤ → Prop) (n : ℕ) (b : ℕ → ℕ) (hI : I 0 σ r)
    (hs : ∀ i σ r, i < n → I i σ r → c.Safe lim σ ∧ c.Holds σ ∧
      OracleNativeConditionReads σ r c ∧ IEnds lim P d s σ r (b i) (I (i+1)))
    (hn : ∀ σ r, I n σ r → c.Safe lim σ ∧ ¬ c.Holds σ ∧ OracleNativeConditionReads σ r c ∧
      Q σ r) :
    IEnds lim P d (.while c s) σ r ((∑ i ∈ Finset.range n, (c.cost+1+b i))+(c.cost+1)) Q := by
  have aux : ∀ j i σ r, i+j = n → I i σ r →
      IEnds lim P d (.while c s) σ r ((∑ q ∈ Finset.range j, (c.cost+1+b (i+q)))+(c.cost+1)) Q := by
    intro j
    induction j with
    | zero =>
      intro i σ r hij hi
      obtain rfl : i = n := by omega
      obtain ⟨h1,h2,h3,h4⟩ := hn σ r hi
      exact ⟨σ,_,r,.whileFalse h1 h2 h3,by simp,h4⟩
    | succ j ih =>
      intro i σ r hij hi
      obtain ⟨h1,h2,h3,σ',k₁,r',he₁,hk₁,hi'⟩ := hs i σ r (by omega) hi
      obtain ⟨σ'',k₂,r'',he₂,hk₂,hq⟩ := ih (i+1) σ' r' (by omega) hi'
      refine ⟨σ'',_,r'',.whileTrue h1 h2 h3 he₁ he₂,?_,hq⟩
      rw [Finset.sum_range_succ']
      have e : ∑ q ∈ Finset.range j, (c.cost+1+b (i+1+q)) =
          ∑ q ∈ Finset.range j, (c.cost+1+b (i+(q+1))) :=
        Finset.sum_congr rfl fun q _ => by rw [show i+1+q = i+(q+1) by omega]
      rw [e] at hk₂
      simp only [Nat.add_zero]
      omega
  simpa using aux n 0 σ r (by omega) hI

/-- Counting loops whose round `j` takes at most `b j` steps. -/
theorem IEnds.forVar {σ : State} {r : Set ℤ} {i : ℕ} {hi : Expr} {body : Stmt} {T : ℕ}
    {Q : State → Set ℤ → Prop}
    (I : ℕ → State → Set ℤ → Prop) (n : ℕ) (b : ℕ → ℕ)
    (start : I 0 { σ with loc := Function.update σ.loc i 0 } r)
    (round : ∀ (j : ℕ) (σ : State) (r : Set ℤ), j < n → σ.loc i = j → I j σ r →
      IEnds lim P d body σ r (b j) fun σ' r' =>
        σ'.loc i = j ∧ I (j+1) { σ' with loc := Function.update σ'.loc i ((j : ℤ)+1) } r')
    (done : ∀ σ r, σ.loc i = (n : ℤ) → I n σ r → Q σ r)
    (bound : ∀ (j : ℕ) (σ : State) (r : Set ℤ), j ≤ n → σ.loc i = j → I j σ r →
      hi.Safe lim σ ∧ hi.val σ = n ∧ OracleNativeExpressionReads σ r hi)
    (hn : (n : ℤ) ≤ lim.word)
    (hT : (∑ j ∈ Finset.range n, (hi.cost+b j+7))+hi.cost+5 ≤ T) :
    IEnds lim P d (Stmt.for i hi body) σ r T Q := by
  have h0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg n) hn
  refine IEnds.seq 2 (IEnds.set (e := k 0) (by simpa using h0) trivial (by simp) (Q := fun σ' r' =>
    σ' = { σ with loc := Function.update σ.loc i 0 } ∧ r' = r) ⟨by simp [Expr.val], rfl⟩) ?_ (by omega)
  rintro σ₀ r₀ ⟨rfl, rfl⟩
  have hW := IEnds.whileVar (lim := lim) (P := P) (d := d) (c := v i <' hi)
    (s := body ;; .set i (v i +' k 1)) (Q := Q)
    (fun j σ r => σ.loc i = j ∧ I j σ r) n (fun j => b j+4) ⟨by simp, start⟩ ?_ ?_
  · refine hW.mono ?_ (fun _ _ h => h)
    simp only [Cond.cost, Expr.cost]
    have e : ∑ j ∈ Finset.range n, (1+hi.cost+1+1+(b j+4)) =
        ∑ j ∈ Finset.range n, (hi.cost+b j+7) :=
      Finset.sum_congr rfl fun j _ => by ring
    omega
  · rintro j σ r hj ⟨hc, hI⟩
    obtain ⟨hs, hv, hrd⟩ := bound j σ r hj.le hc hI
    refine ⟨⟨trivial, hs⟩, ?_, ⟨trivial, hrd⟩, ?_⟩
    · change σ.loc i < hi.val σ
      rw [hc, hv]
      exact_mod_cast hj
    · refine IEnds.seq (b j) ((round j σ r hj hc hI).mono le_rfl (fun _ _ h => h)) ?_ (by omega)
      rintro σ' r' ⟨hc', hI'⟩
      have hval : (v i +' k 1).val σ' = (j : ℤ)+1 := by simp [Expr.val, Op.eval, hc']
      have hj' : (j : ℤ)+1 ≤ n := by exact_mod_cast hj
      refine IEnds.set ⟨trivial, ?_, ?_⟩ ⟨trivial, trivial⟩ (by simp only [Expr.cost]; omega) ⟨?_, ?_⟩
      · change ((1 : ℕ) : ℤ) ≤ lim.word
        push_cast
        omega
      · change |(v i +' k 1).val σ'| ≤ lim.word
        rw [hval, abs_of_nonneg (by omega)]
        omega
      · simp [hc']
      · rw [hval]
        exact_mod_cast hI'
  · rintro σ r ⟨hc, hI⟩
    obtain ⟨hs, hv, hrd⟩ := bound n σ r le_rfl hc hI
    refine ⟨⟨trivial, hs⟩, ?_, ⟨trivial, hrd⟩, done σ r hc hI⟩
    change ¬ σ.loc i < hi.val σ
    rw [hc, hv]
    exact lt_irrefl _

/-- `x := e ; s` on an arbitrary state. -/
theorem IEnds.setThen {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (z : ℤ) (hs : e.Safe lim σ) (hv : e.val σ = z)
    (hr : OracleNativeExpressionReads σ r e) (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s { σ with loc := Function.update σ.loc x z } r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.set (Q := fun σ' r' => σ' = { σ with loc := Function.update σ.loc x z } ∧
    r' = r) hs hr le_rfl ⟨by rw [hv], rfl⟩) (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT

/-- `mem[a] := e ; s` on an arbitrary state. -/
theorem IEnds.storeThen {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (b : ℕ) (z : ℤ) (ha : a.Safe lim σ) (hav : a.val σ = b)
    (he : e.Safe lim σ) (hev : e.val σ = z) (hb : b < lim.space)
    (hra : OracleNativeExpressionReads σ r a) (hre : OracleNativeExpressionReads σ r e)
    (hT : a.cost+e.cost+1 ≤ T)
    (h : IEnds lim P d s { σ with mem := Function.update σ.mem b z } (insert (b : ℤ) r)
      (T-(a.cost+e.cost+1)) Q) :
    IEnds lim P d (.store a e ;; s) σ r T Q := by
  refine IEnds.seq _ (IEnds.store (Q := fun σ' r' => σ' = { σ with mem := Function.update σ.mem b z } ∧
    r' = insert (b : ℤ) r) ha he ?_ hra hre le_rfl ?_) (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT
  · rw [hav]; exact ⟨Int.natCast_nonneg b, by exact_mod_cast hb⟩
  · rw [hav, hev, Int.toNat_natCast]; exact ⟨rfl, rfl⟩

/-- `x := p(args) ; s` on an arbitrary state. -/
theorem IEnds.callThen {σ : State} {r : Set ℤ} {T p x : ℕ} {args : List Expr}
    {vals : List ℤ} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt}
    {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R)
    (ha : ∀ e ∈ args, e.Safe lim σ) (hv : args.map (·.val σ) = vals)
    (hra : ∀ e ∈ args, OracleNativeExpressionReads σ r e) (hd : d < lim.depth)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' →
      IEnds lim P d s ⟨Function.update σ.loc x ret, μ'⟩ r' (T-((args.map Expr.cost).sum+2+T')) Q) :
    IEnds lim P d (.call p args x ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.call (Q := fun σ' r' => ∃ ret μ', R ret μ' r' ∧
      σ' = ⟨Function.update σ.loc x ret, μ'⟩) hp ha hv hra hd le_rfl
    (fun ret μ' r' hR => ⟨ret, μ', hR, rfl⟩)) (by
      rintro _ r' ⟨ret, μ', hR, rfl⟩
      exact h ret μ' r' hR) hT

end

/-! ## The procedure -/

/-- The panel pointers: `bt+len+Σ_{i<j} c^{ds i}`. -/
def l2wbAPtr (c : ℕ) (ds : List ℕ) (bt j : ℕ) : ℕ :=
  bt+ds.length+((ds.take j).map (c^·)).sum

theorem l2wbAPtr_succ (c : ℕ) (ds : List ℕ) (bt j : ℕ) (hj : j < ds.length) :
    l2wbAPtr c ds bt (j+1) = l2wbAPtr c ds bt j+c^ds[j] := by
  unfold l2wbAPtr
  rw [List.take_add_one,List.map_append,List.sum_append,List.getElem?_eq_getElem hj]
  simp only [Option.toList_some,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  omega

theorem l2wbAPtr_mono (c : ℕ) (ds : List ℕ) (bt : ℕ) {i j : ℕ} (hij : i ≤ j) :
    l2wbAPtr c ds bt i ≤ l2wbAPtr c ds bt j := by
  unfold l2wbAPtr
  have : ((ds.take i).map (c^·)).sum ≤ ((ds.take j).map (c^·)).sum := by
    have h := List.take_append_drop i (ds.take j)
    rw [List.take_take,min_eq_left hij] at h
    conv_rhs => rw [← h]
    rw [List.map_append,List.sum_append]
    omega
  omega

theorem l2wbAPtr_le_end (c : ℕ) (ds : List ℕ) (bt j : ℕ) :
    l2wbAPtr c ds bt j ≤ bt+ds.length+(ds.map (c^·)).sum := by
  unfold l2wbAPtr
  have e : (ds.map (c^·)).sum = ((ds.take j).map (c^·)).sum+((ds.drop j).map (c^·)).sum := by
    rw [← List.sum_append,← List.map_append,List.take_append_drop]
  omega

theorem l2wb_sum_range_getD (f : ℕ → ℕ) (ds : List ℕ) :
    ∑ j ∈ Finset.range ds.length, f (ds.getD j 0) = (ds.map f).sum := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    rw [List.length_cons,Finset.sum_range_succ']
    simp only [List.getD_cons_succ,List.getD_cons_zero,List.map_cons,List.sum_cons]
    rw [ih]; ring

/-- The allocation body (frame `[r, bt]`). -/
def l2wbAllocBody (pFill c : ℕ) : Stmt :=
  .set 2 (M (v 0 +' k 2)) ;;
  .set 3 (M (v 0 +' k 1)) ;;
  .set 4 (v 1 +' v 2) ;;
  Stmt.for 5 (v 2) (
    .set 6 (M (v 3 +' k 8 *' v 5 +' k 4)) ;;
    .set 7 (k 1) ;;
    Stmt.for 8 (v 6) (.set 7 (v 7 *' k c)) ;;
    .store (v 1 +' v 5) (v 4) ;;
    .call pFill [v 4, v 7, k 0] 9 ;;
    .set 4 (v 4 +' v 7)) ;;
  .set 0 (v 4)

/-- Time of the allocation body. -/
def l2wbAllocTime (c : ℕ) (ds : List ℕ) : ℕ := (ds.map fun t => 48+12*t+13*c^t).sum+30


section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The invariant of the outer loop before round `j`. -/
def L2WBAllocInv (c : ℕ) (ds : List ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (r bt tab : ℕ) (j : ℕ)
    (σ : State) (live' : Set ℤ) : Prop :=
  σ.loc 0 = r ∧ σ.loc 1 = bt ∧ σ.loc 2 = ds.length ∧ σ.loc 3 = tab ∧
  σ.loc 4 = (l2wbAPtr c ds bt j : ℤ) ∧ live ⊆ live' ∧
  (∀ z, (z < bt ∨ (bt+j ≤ z ∧ z < bt+ds.length) ∨ l2wbAPtr c ds bt j ≤ z) → σ.mem z = mem z) ∧
  (∀ i (h : i < ds.length), i < j → σ.mem (bt+i) = (l2wbAPtr c ds bt i : ℤ) ∧
    ((bt+i : ℕ) : ℤ) ∈ live' ∧ oracleLightDenseSpan live' (l2wbAPtr c ds bt i) (c^ds[i]) ∧
    ∀ q < c^ds[i], σ.mem (l2wbAPtr c ds bt i+q) = 0)

set_option maxHeartbeats 8000000 in
/-- The power loop: `v7 := v7·c`, `v6` times, from `v7 = 1`. -/
theorem l2wbPow_iends {σ : State} {r : Set ℤ} {c t : ℕ} (hc : 1 ≤ c)
    (h6 : σ.loc 6 = t) (h7 : σ.loc 7 = 1) (hw : ((c^t : ℕ) : ℤ) ≤ lim.word) (htw : (t : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 8 (v 6) (.set 7 (v 7 *' k c))) σ r (12*t+6) fun σ' r' =>
      σ'.loc 7 = ((c^t : ℕ) : ℤ) ∧ (∀ y, y ≠ 7 → y ≠ 8 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧
        r' = r := by
  have hpow : ∀ u ≤ t, ((c^u : ℕ) : ℤ) ≤ lim.word := fun u hu =>
    le_trans (by exact_mod_cast Nat.pow_le_pow_right hc hu) hw
  refine IEnds.for (fun u σ' r' => σ'.loc 7 = ((c^u : ℕ) : ℤ) ∧
      (∀ y, y ≠ 7 → y ≠ 8 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) t 4
    ⟨by simp [h7],fun y h1 h2 => by simp [h2],rfl,rfl⟩ ?_ ?_ ?_ htw
    (by simp only [Expr.cost]; omega)
  · rintro u σ' r' hu hloc ⟨a7,aloc,amem,rfl⟩
    refine IEnds.set ⟨trivial,?_,?_⟩ ⟨trivial,trivial⟩ (by simp only [Expr.cost]; omega) ⟨?_,?_,?_,?_,rfl⟩
    · have := hpow 1 (by omega); simpa using this
    · simp only [Expr.val,Op.eval,a7]
      rw [abs_of_nonneg (by positivity)]
      have := hpow (u+1) hu
      push_cast at this ⊢; rw [pow_succ] at this; exact this
    · simp [hloc]
    · simp [Expr.val,Op.eval,a7,pow_succ]
    · intro y h1 h2
      simp [h1,h2,aloc y h1 h2]
    · simp [amem]
  · rintro σ' r' hloc ⟨a7,aloc,amem,rfl⟩
    exact ⟨a7,aloc,amem,rfl⟩
  · rintro u σ' r' hu hloc ⟨a7,aloc,amem,rfl⟩
    exact ⟨trivial,by simp [Expr.val,aloc 6 (by omega) (by omega),h6],trivial⟩

set_option maxHeartbeats 16000000 in
/-- One round of the outer loop. -/
theorem l2wbAllocRound {pFill c : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {r bt tab : ℕ} (ds : List ℕ)
    (hFill : P[pFill]? = some fillBody) (hd : d < lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hc : 2 ≤ c) (hcw : (c : ℤ) ≤ lim.word)
    (h8 : (8 : ℤ) ≤ lim.word)
    (hds : ∀ j (h : j < ds.length), mem (tab+8*j+4) = (ds[j] : ℤ) ∧ ((tab+8*j+4 : ℕ) : ℤ) ∈ live)
    (htb : tab+8*ds.length ≤ bt)
    (hspace : bt+ds.length+(ds.map (c^·)).sum ≤ lim.space)
    (j : ℕ) (σ : State) (live' : Set ℤ) (hj : j < ds.length) (h5 : σ.loc 5 = j)
    (hI : L2WBAllocInv c ds mem live r bt tab j σ live') :
    IEnds lim P d
      (.set 6 (M (v 3 +' k 8 *' v 5 +' k 4)) ;;
        .set 7 (k 1) ;;
        Stmt.for 8 (v 6) (.set 7 (v 7 *' k c)) ;;
        .store (v 1 +' v 5) (v 4) ;;
        .call pFill [v 4, v 7, k 0] 9 ;;
        .set 4 (v 4 +' v 7)) σ live' (40+12*ds.getD j 0+13*c^ds.getD j 0) fun σ' r' =>
      σ'.loc 5 = j ∧ L2WBAllocInv c ds mem live r bt tab (j+1)
        { σ' with loc := Function.update σ'.loc 5 ((j : ℤ)+1) } r' := by
  obtain ⟨i0,i1,i2,i3,i4,iL,iM,iT⟩ := hI
  rw [List.getD_eq_getElem _ _ hj]
  have hspw : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => by
    have : (z : ℤ) ≤ lim.space := by exact_mod_cast hz
    omega
  have hEnd := l2wbAPtr_le_end c ds bt (j+1)
  have hSucc := l2wbAPtr_succ c ds bt j hj
  have hP0 : bt+ds.length ≤ l2wbAPtr c ds bt j := by unfold l2wbAPtr; omega
  have hdlt : ds[j] < c^ds[j] := Nat.lt_pow_self (by omega)
  have hrow : tab+8*j+4 < bt := by omega
  -- v6 := depth
  refine IEnds.setThen (ds[j] : ℤ) ?_ ?_ ?_ (by simp only [Expr.cost]; omega) ?_
  · lp_side [i3,h5]
  · simp only [Expr.val,Op.eval,i3,h5]
    rw [show ((tab : ℤ)+((8 : ℕ) : ℤ)*(j : ℤ)+((4 : ℕ) : ℤ)).toNat = tab+8*j+4 by push_cast; omega,
      iM _ (Or.inl hrow)]
    exact (hds j hj).1
  · simp only [OracleNativeExpressionReads,Expr.val,Op.eval,i3,h5,true_and]
    have := iL (hds j hj).2
    push_cast at this ⊢; exact this
  -- v7 := 1
  refine IEnds.setThen 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) trivial
    (by simp only [Expr.cost]; omega) ?_
  -- the power loop
  refine IEnds.seq (12*ds[j]+6) (l2wbPow_iends (by omega) (by simp) (by simp)
    (hspw _ (by omega)) (hspw _ (by omega))) ?_ (by simp only [Expr.cost]; omega)
  rintro σ₂ r₂ ⟨a7,aloc,amem,rfl⟩
  simp only [Function.update_apply] at aloc
  have l0 : σ₂.loc 0 = r := by rw [aloc 0 (by omega) (by omega)]; simpa using i0
  have l1 : σ₂.loc 1 = bt := by rw [aloc 1 (by omega) (by omega)]; simpa using i1
  have l4 : σ₂.loc 4 = (l2wbAPtr c ds bt j : ℤ) := by rw [aloc 4 (by omega) (by omega)]; simpa using i4
  have l5 : σ₂.loc 5 = j := by rw [aloc 5 (by omega) (by omega)]; simpa using h5
  have l2 : σ₂.loc 2 = ds.length := by rw [aloc 2 (by omega) (by omega)]; simpa using i2
  have l3 : σ₂.loc 3 = tab := by rw [aloc 3 (by omega) (by omega)]; simpa using i3
  -- the pointer
  refine IEnds.storeThen (bt+j) (l2wbAPtr c ds bt j : ℤ) ?_ ?_ trivial l4 (by omega) ?_ trivial
    (by simp only [Expr.cost]; omega) ?_
  · lp_side [l1,l5]
  · simp [Expr.val,Op.eval,l1,l5]
  · simp [OracleNativeExpressionReads]
  -- zero the panel
  refine IEnds.callThen (fill_imeets (d := d+1) (dst := l2wbAPtr c ds bt j) (n := c^ds[j]) (x := 0)
    hFill hsw (by omega)) ?_ ?_ ?_ hd (by simp only [Expr.cost,fillTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro e he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl|rfl|rfl <;> simp [Expr.Safe] <;> omega
  · simp [Expr.val,l4,a7]
  · intro e he
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  rintro ret μ₃ r₃ ⟨hz,hso,hsub,hspan⟩
  -- the next pointer
  refine IEnds.set ⟨trivial,trivial,?_⟩ ⟨trivial,trivial⟩
    (by simp only [Expr.cost,fillTime,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ⟨?_,?_⟩
  · simp only [Expr.val,Op.eval,Function.update_apply]
    simp only [show (4 : ℕ) ≠ 9 by omega,show (7 : ℕ) ≠ 9 by omega,if_false,l4,a7]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hspw _ (by omega)
  · simp [Function.update_apply,l5]
  have hupd : ∀ z, z ≠ bt+j → (z < l2wbAPtr c ds bt j ∨ l2wbAPtr c ds bt j+c^ds[j] ≤ z) →
      μ₃ z = σ.mem z := by
    intro z h1 h2
    rw [hso z h2]; dsimp only; rw [Function.update_of_ne h1,amem]
  refine ⟨by simp [Function.update_apply,l0],by simp [Function.update_apply,l1],
    by simp [Function.update_apply,l2],by simp [Function.update_apply,l3],?_,
    iL.trans (Set.subset_insert _ _ |>.trans hsub),?_,?_⟩
  · simp only [Function.update_apply,Expr.val,Op.eval]
    simp [l4,a7,hSucc]
  · intro z hz
    change μ₃ z = mem z
    rw [hupd z (by omega) (by omega)]
    exact iM z (by omega)
  · intro i hi hij
    change μ₃ (bt+i) = _ ∧ _ ∧ _ ∧ ∀ q < c^ds[i], μ₃ (l2wbAPtr c ds bt i+q) = 0
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt|rfl
    · obtain ⟨t1,t2,t3,t4⟩ := iT i hi hlt
      have hmono := l2wbAPtr_mono c ds bt (show i+1 ≤ j by omega)
      have hs := l2wbAPtr_succ c ds bt i hi
      have hPi : bt+ds.length ≤ l2wbAPtr c ds bt i := by unfold l2wbAPtr; omega
      refine ⟨by rw [hupd _ (by omega) (by omega)]; exact t1,hsub (Set.mem_insert_of_mem _ t2),
        fun q h1 h2 => hsub (Set.mem_insert_of_mem _ (t3 q h1 h2)),fun q hq => ?_⟩
      rw [hupd _ (by omega) (by omega)]; exact t4 q hq
    · refine ⟨?_,hsub (by simp),hspan,fun q hq => ?_⟩
      · rw [hso _ (by omega)]; dsimp only; rw [Function.update_self]
      · simpa using hz q hq


set_option maxHeartbeats 16000000 in
/-- The run of the allocation body from `[r, bt]`. -/
theorem l2wbAlloc_iends {pFill c : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {r bt tab : ℕ} (ds : List ℕ)
    (hFill : P[pFill]? = some fillBody) (hd : d < lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hc : 2 ≤ c) (hcw : (c : ℤ) ≤ lim.word)
    (h8 : (8 : ℤ) ≤ lim.word)
    (hm1 : mem (r+1) = (tab : ℤ)) (hm2 : mem (r+2) = (ds.length : ℤ))
    (hl1 : ((r+1 : ℕ) : ℤ) ∈ live) (hl2 : ((r+2 : ℕ) : ℤ) ∈ live)
    (hds : ∀ j (h : j < ds.length), mem (tab+8*j+4) = (ds[j] : ℤ) ∧ ((tab+8*j+4 : ℕ) : ℤ) ∈ live)
    (hrb : r+3 ≤ bt) (htb : tab+8*ds.length ≤ bt)
    (hspace : bt+ds.length+(ds.map (c^·)).sum ≤ lim.space) :
    IEnds lim P d (l2wbAllocBody pFill c) ⟨frame [(r : ℤ),(bt : ℤ)], mem⟩ live (l2wbAllocTime c ds)
      fun σ' live' => σ'.loc 0 = (l2wbAPtr c ds bt ds.length : ℤ) ∧ live ⊆ live' ∧
        (∀ z, (z < bt ∨ l2wbAPtr c ds bt ds.length ≤ z) → σ'.mem z = mem z) ∧
        ∀ j (h : j < ds.length), σ'.mem (bt+j) = (l2wbAPtr c ds bt j : ℤ) ∧
          ((bt+j : ℕ) : ℤ) ∈ live' ∧
          oracleLightDenseSpan live' (l2wbAPtr c ds bt j) (c^ds[j]) ∧
          ∀ q < c^ds[j], σ'.mem (l2wbAPtr c ds bt j+q) = 0 := by
  have hspw : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => by
    have : (z : ℤ) ≤ lim.space := by exact_mod_cast hz
    omega
  have hE := l2wbAPtr_le_end c ds bt ds.length
  have hl1' : (r : ℤ)+1 ∈ live := by exact_mod_cast hl1
  have hl2' : (r : ℤ)+2 ∈ live := by exact_mod_cast hl2
  have hm1' : mem ((r : ℤ)+1).toNat = (tab : ℤ) := by
    rw [show ((r : ℤ)+1).toNat = r+1 by omega]; exact hm1
  have hm2' : mem ((r : ℤ)+2).toNat = (ds.length : ℤ) := by
    rw [show ((r : ℤ)+2).toNat = r+2 by omega]; exact hm2
  have hP0 : l2wbAPtr c ds bt 0 = bt+ds.length := by simp [l2wbAPtr]
  have hsum := l2wb_sum_range_getD (fun t => 48+12*t+13*c^t) ds
  unfold l2wbAllocBody l2wbAllocTime
  refine IEnds.setThen (ds.length : ℤ) (by lp_side []) (by simp [Expr.val,Op.eval,frame,hm2',hm2])
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,hl2']) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.setThen (tab : ℤ) (by lp_side []) (by simp [Expr.val,Op.eval,frame,hm1',hm1])
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,hl1']) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.setThen ((bt+ds.length : ℕ) : ℤ) (by lp_side []) (by simp [Expr.val,Op.eval,frame])
    (by simp [OracleNativeExpressionReads]) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.seq (Q₁ := L2WBAllocInv c ds mem live r bt tab ds.length)
    ((ds.map fun t => 48+12*t+13*c^t).sum+6) ?_ ?_ (by simp only [Expr.cost]; omega)
  · refine IEnds.forVar (L2WBAllocInv c ds mem live r bt tab) ds.length
      (fun j => 40+12*ds.getD j 0+13*c^ds.getD j 0) ?_ ?_ (fun σ r h h' => h') ?_
      (hspw _ (by omega)) ?_
    · refine ⟨by simp [frame],by simp [frame],by simp [frame],by simp [frame],?_,le_rfl,
        fun z _ => rfl,fun i _ h => absurd h (Nat.not_lt_zero _)⟩
      simp [frame,hP0]
    · intro j σ r' hj h5 hI
      exact l2wbAllocRound ds hFill hd hsw hc hcw h8 hds htb hspace j σ r' hj h5 hI
    · rintro j σ r' hj h5 ⟨i0,i1,i2,-⟩
      exact ⟨trivial,i2,trivial⟩
    · have e : ∑ j ∈ Finset.range ds.length, ((v 2).cost+(40+12*ds.getD j 0+13*c^ds.getD j 0)+7) =
          ∑ j ∈ Finset.range ds.length, (fun t => 48+12*t+13*c^t) (ds.getD j 0) :=
        Finset.sum_congr rfl fun j _ => by simp only [Expr.cost]; ring
      rw [e,hsum]; simp only [Expr.cost]; omega
  · rintro σ r' ⟨i0,i1,i2,i3,i4,iL,iM,iT⟩
    refine IEnds.set trivial trivial (by simp only [Expr.cost]; omega) ⟨?_,iL,fun z hz => ?_,
      fun j hj => ?_⟩
    · simp [Expr.val,i4]
    · exact iM z (by omega)
    · exact iT j hj hj

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IBucketsCode` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, buckets: code and callee bridges

The body `l2wbkBody b` runs from `[0,r,fr]` (record `[fr,srt,xi,lay,B,pt,ct]` at `r`):

* prelude: `lay`, `stop = M(lay+10)`, `n = M(stop)`, `N = n²`, `pt`, `M = clog₄(s·p)`,
  `k = ⌈10.107M⌉-M`, `S = 4+4k`, `b = clog₂(2n)` (doubling), `T = 80b`, the layout
  `pow = fr | bt = pow+T | dig = bt+12k | P0 = dig+N·T | regions of Z = 3N+4 cells`, the powers
  `pow[j] = 2^j` for `j < T`, and `R = 2^{16b}`;
* for each `τ < 4k`: the bits of the code `c(q) = l2wSigCode R (words q, key q τ)` of every pair
  into `dig`, the binary radix sort into `perm τ = P0+τ·Z`, the breaks of `i ↦ c(π i)` into
  `off τ = perm τ+2N+3`, and the header `[perm τ, nb, off τ]` at `bt+3τ`;
* the record `[r'+8, srt, xi, lay, B, pt, ct, bt]` at `r' = P0+4k·Z`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## Code -/

/-- The row base of pair `q`: `pt+q·S`. -/
def l2wbkRow (qe : Expr) : Expr := v 7 +' qe *' v 10

/-- The code of pair `q` at `τ = v 17`, with `R = v 16`. -/
def l2wbkCE (qe : Expr) : Expr :=
  ((((M (l2wbkRow qe +' k 0) *' v 16 +' M (l2wbkRow qe +' k 1)) *' v 16 +' M (l2wbkRow qe +' k 2)) *' v 16 +'
    M (l2wbkRow qe +' k 3)) *' v 16 +' M (l2wbkRow qe +' k 4 +' v 17))

/-- The prelude. -/
def l2wbkPre (b : ℕ) : Stmt :=
  .set 3 (M (v 1 +' k 3)) ;;
  .set 4 (M (v 3 +' k 10)) ;;
  .set 5 (M (v 4)) ;;
  .set 6 (v 5 *' v 5) ;;
  .set 7 (M (v 1 +' k 5)) ;;
  .call (b+1) [M (v 4 +' k 5),M (v 4 +' k 6)] 8 ;;
  .call (b+2) [v 8] 9 ;;
  .set 9 (v 9 -' v 8) ;;
  .set 10 (k 4 +' k 4 *' v 9) ;;
  .set 11 (k 1) ;;
  .set 12 (k 0) ;;
  .while (v 11 <' v 5 +' v 5) (.set 11 (v 11 +' v 11) ;; .set 12 (v 12 +' k 1)) ;;
  .set 13 (k 80 *' v 12) ;;
  .set 26 (v 2 +' v 13) ;;
  .set 27 (v 26 +' k 12 *' v 9) ;;
  .set 21 (v 27 +' v 6 *' v 13) ;;
  .set 22 (k 3 *' v 6 +' k 4) ;;
  .set 14 (k 1) ;;
  Stmt.for 15 (v 13) (.store (v 2 +' v 15) (v 14) ;; .set 14 (v 14 +' v 14)) ;;
  .set 16 (M (v 2 +' k 16 *' v 12))

/-- The code loop: the bits of `c(q)` for every pair. -/
def l2wbkCodes (b : ℕ) : Stmt :=
  Stmt.for 18 (v 6) (.call (b+3) [l2wbkCE (v 18),v 2,v 27 +' v 18 *' v 13,v 13] 19)

/-- The break scan over the sorted list at `v 20`, offsets at `v 23`, count in `v 24`. -/
def l2wbkScanStep : Stmt :=
  .ite (l2wbkCE (M (v 20 +' v 25 +' k 1)) =' l2wbkCE (M (v 20 +' v 25))) .skip
    (.store (v 23 +' v 24) (v 25 +' k 1) ;; .set 24 (v 24 +' k 1))

def l2wbkScan : Stmt :=
  .store (v 23) (k 0) ;;
  .set 24 (k 1) ;;
  Stmt.for 25 (v 6 -' k 1) l2wbkScanStep ;;
  .store (v 23 +' v 24) (v 6)

/-- The header of round `τ = v 17`. -/
def l2wbkHdr : Stmt :=
  .store (v 26 +' k 3 *' v 17) (v 20) ;;
  .store (v 26 +' k 3 *' v 17 +' k 1) (v 24) ;;
  .store (v 26 +' k 3 *' v 17 +' k 2) (v 23)

/-- One round `τ = v 17`. -/
def l2wbkRound (b : ℕ) : Stmt :=
  l2wbkCodes b ;;
  .set 20 (v 21 +' v 17 *' v 22) ;;
  .call (b+4) [v 6,v 27,v 13,v 20 +' v 6 +' v 6,k 0,v 20] 19 ;;
  .set 23 (v 20 +' v 6 +' v 6 +' k 3) ;;
  l2wbkScan ;;
  l2wbkHdr

/-- The record. -/
def l2wbkPost : Stmt :=
  .set 28 (v 21 +' k 4 *' v 9 *' v 22) ;;
  .store (v 28) (v 28 +' k 8) ;;
  .store (v 28 +' k 1) (M (v 1 +' k 1)) ;;
  .store (v 28 +' k 2) (M (v 1 +' k 2)) ;;
  .store (v 28 +' k 3) (v 3) ;;
  .store (v 28 +' k 4) (M (v 1 +' k 4)) ;;
  .store (v 28 +' k 5) (v 7) ;;
  .store (v 28 +' k 6) (M (v 1 +' k 6)) ;;
  .store (v 28 +' k 7) (v 26) ;;
  .set 0 (v 28)

def l2wbkBody (b : ℕ) : Stmt :=
  l2wbkPre b ;; Stmt.for 17 (k 4 *' v 9) (l2wbkRound b) ;; l2wbkPost

def l2wbkLib (b : ℕ) : Program :=
  [l2wbkBody b,pcClog4Body,pcCeilBody,walshPackedSelectorBitsBody,
    selectorGoodCatalogRadixBody (b+5) (b+6),countSortBody,copyBody]

theorem l2wbkLib_get {P : Program} {b : ℕ} (h : Installed P b (l2wbkLib b)) :
    P[b+0]? = some (l2wbkBody b) ∧ P[b+1]? = some pcClog4Body ∧ P[b+2]? = some pcCeilBody ∧
    P[b+3]? = some walshPackedSelectorBitsBody ∧
    P[b+4]? = some (selectorGoodCatalogRadixBody (b+5) (b+6)) ∧
    P[b+5]? = some countSortBody ∧ P[b+6]? = some copyBody := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
  · rw [h _ (by simp [l2wbkLib])]; rfl

/-! ## Callee bridges -/

section Bridges

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2wbk_ceil_imeets {p M T B : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hP : P[p]? = some pcCeilBody)
    (hB : (B : ℤ) ≤ lim.word) (hT : ∀ j, j < T ↔ 1000*j < 10107*M)
    (hBT : 1000*T+1000 ≤ B) (hBN : 10107*M ≤ B) (hB1 : 10107 ≤ B) :
    IMeets lim P p d [(M : ℤ)] μ r (10*T+20)
      (fun ret μ' r' => ret = (T : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  have hM : Meets lim P p d [(M : ℤ)] μ (10*T+20) (fun ret μ' => ret = (T : ℤ) ∧ μ' = μ) :=
    ⟨_,hP,pcCeil_ends hB hT hBT hBN hB1⟩
  refine (IMeets.of_meets (Rl := fun _ r' => r ⊆ r') hM ?_).mono le_rfl
    (fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩)
  intro body out t hb he
  rw [hP,Option.some.injEq] at hb
  subst hb
  obtain ⟨r',h⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) he
    (by intro p b h; simp at h) pcLayout_noHeap.2.1 r
  exact ⟨r',h,h.keeps⟩

theorem l2wbk_bits_imeets {p powers dst T : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (w : Fin T → Bool)
    (hP : P[p]? = some walshPackedSelectorBitsBody)
    (hPowers : ∀ i < T, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPowLive : OracleWalshInitializedRange r powers T)
    (hRegion : powers+T ≤ lim.space) (hDst : dst+T ≤ lim.space)
    (hApart : Apart powers T dst T) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) (hBound : ((2^T : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [((walshWordIndex T w).val : ℤ),(powers : ℤ),(dst : ℤ),(T : ℤ)] μ r
      (walshPackedSelectorBitsTime T) (fun _ μ' r' =>
        (∀ i : Fin T, μ' (dst+i.val) = walshLocatorBitWord (w i)) ∧ SameOutside μ μ' dst T ∧
        r ⊆ r' ∧ OracleWalshInitializedRange r' dst T) := by
  have hM := walshPackedSelectorBits_meets (d := d) w hP hPowers hRegion hDst hApart hSpace hOne hBound
  refine (IMeets.of_meets (Rl := fun _ r' => r ⊆ r' ∧ OracleWalshInitializedRange r' dst T)
    hM ?_).mono le_rfl (fun _ _ _ h => ⟨h.1.2.1,h.1.2.2,h.2.1,h.2.2⟩)
  intro body out t hb he
  rw [hP,Option.some.injEq] at hb
  subst hb
  obtain ⟨r',h,hl⟩ := oracleLightWalshPackedSelectorBits_initialized (r := r) he
    (by simpa [frame] using hPowLive)
  exact ⟨r',h,h.keeps,by simpa [frame] using hl⟩

theorem l2wbk_radix_imeets {p pCount pCopy n digits bits cnt perm : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (word : ℕ → Fin bits → Bool)
    (he : P[p]? = some (selectorGoodCatalogRadixBody pCount pCopy))
    (hc : P[pCount]? = some countSortBody) (hp : P[pCopy]? = some copyBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hTwo : 2 ≤ lim.word) (hBits : (bits : ℤ) ≤ lim.word)
    (hDigits : digits+n*bits ≤ perm) (hCnt : perm+2*n ≤ cnt)
    (hRoom : cnt+3 ≤ lim.space)
    (hData : ∀ i < n, ∀ j : Fin bits, μ (digits+i*bits+j.val) = if word i j then 1 else 0)
    (hLive : ∀ i < n, ∀ j : Fin bits, ((digits+i*bits+j.val : ℕ) : ℤ) ∈ r) :
    IMeets lim P p d [(n : ℤ),(digits : ℤ),(bits : ℤ),(cnt : ℤ),0,(perm : ℤ)] μ r
      (selectorGoodCatalogRadixTime n bits) (fun _ μ' r' =>
        (∃ π : List ℕ, π.Perm (List.range n) ∧ SegN μ' perm π ∧
          (π.map (fun i => (walshWordIndex bits (word i)).val)).Pairwise (· ≤ ·)) ∧
        (∀ z < perm, μ' z = μ z) ∧ r ⊆ r' ∧ OracleWalshInitializedRange r' perm n) := by
  have hM := selectorGoodCatalogRadix_meets (cnt := cnt) (perm := perm) word he hc hp hDepth hSpace
    hTwo hBits hDigits hCnt hRoom hData
  refine (IMeets.of_meets (Rl := fun _ r' => r ⊆ r' ∧ OracleWalshInitializedRange r' perm n)
    hM ?_).mono le_rfl ?_
  · intro body out t hb hex
    rw [he,Option.some.injEq] at hb
    subst hb
    obtain ⟨final,h,hl,-⟩ := oracleLightGoodCatalogRadix_initialized (ready := r) word hc hp hRoom
      hSpace hDigits hCnt hBits hLive hData hex
    exact ⟨final,h,h.keeps,hl⟩
  · rintro _ μ' r' ⟨⟨-,π,h1,h2,h3,h4⟩,h5,h6⟩
    exact ⟨⟨π,h1,h2,h3⟩,h4,h5,h6⟩

end Bridges

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_IBucketsExpr` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, buckets: expressions

`ESR lim σ r e z`: the expression `e` is safe in `σ`, has value `z` and reads only live cells.
Compositional rules, and the code expression `l2wbkCE`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- Safe, with value `z`, reading live cells. -/
def ESR (lim : Limits) (σ : State) (r : Set ℤ) (e : Expr) (z : ℤ) : Prop :=
  e.Safe lim σ ∧ e.val σ = z ∧ OracleNativeExpressionReads σ r e

section ESR

variable {lim : Limits} {σ : State} {r : Set ℤ}

theorem ESR.var {x : ℕ} {z : ℤ} (h : σ.loc x = z) : ESR lim σ r (v x) z :=
  ⟨trivial,h,trivial⟩

theorem ESR.const {n : ℕ} (h : (n : ℤ) ≤ lim.word) : ESR lim σ r (k n) n :=
  ⟨h,rfl,trivial⟩

theorem ESR.add {a b : Expr} {za zb : ℤ} (ha : ESR lim σ r a za) (hb : ESR lim σ r b zb)
    (h : |za+zb| ≤ lim.word) : ESR lim σ r (a +' b) (za+zb) := by
  obtain ⟨a1,a2,a3⟩ := ha
  obtain ⟨b1,b2,b3⟩ := hb
  refine ⟨⟨a1,b1,?_⟩,?_,⟨a3,b3⟩⟩
  · simp only [Op.eval,a2,b2]; exact h
  · simp only [Expr.val,Op.eval,a2,b2]

theorem ESR.sub {a b : Expr} {za zb : ℤ} (ha : ESR lim σ r a za) (hb : ESR lim σ r b zb)
    (h : |za-zb| ≤ lim.word) : ESR lim σ r (a -' b) (za-zb) := by
  obtain ⟨a1,a2,a3⟩ := ha
  obtain ⟨b1,b2,b3⟩ := hb
  refine ⟨⟨a1,b1,?_⟩,?_,⟨a3,b3⟩⟩
  · simp only [Op.eval,a2,b2]; exact h
  · simp only [Expr.val,Op.eval,a2,b2]

theorem ESR.mul {a b : Expr} {za zb : ℤ} (ha : ESR lim σ r a za) (hb : ESR lim σ r b zb)
    (h : |za*zb| ≤ lim.word) : ESR lim σ r (a *' b) (za*zb) := by
  obtain ⟨a1,a2,a3⟩ := ha
  obtain ⟨b1,b2,b3⟩ := hb
  refine ⟨⟨a1,b1,?_⟩,?_,⟨a3,b3⟩⟩
  · simp only [Op.eval,a2,b2]; exact h
  · simp only [Expr.val,Op.eval,a2,b2]

/-- Natural-number forms. -/
theorem ESR.addN {a b : Expr} {za zb : ℕ} (ha : ESR lim σ r a za) (hb : ESR lim σ r b zb)
    (h : ((za+zb : ℕ) : ℤ) ≤ lim.word) : ESR lim σ r (a +' b) ((za+zb : ℕ) : ℤ) := by
  have := ESR.add ha hb (by rw [abs_of_nonneg (by positivity)]; push_cast at h; exact h)
  push_cast; exact this

theorem ESR.mulN {a b : Expr} {za zb : ℕ} (ha : ESR lim σ r a za) (hb : ESR lim σ r b zb)
    (h : ((za*zb : ℕ) : ℤ) ≤ lim.word) : ESR lim σ r (a *' b) ((za*zb : ℕ) : ℤ) := by
  have := ESR.mul ha hb (by rw [abs_of_nonneg (by positivity)]; push_cast at h; exact h)
  push_cast; exact this

theorem ESR.subN {a b : Expr} {za zb : ℕ} (ha : ESR lim σ r a za) (hb : ESR lim σ r b zb)
    (hle : zb ≤ za) (h : (za : ℤ) ≤ lim.word) : ESR lim σ r (a -' b) ((za-zb : ℕ) : ℤ) := by
  have := ESR.sub ha hb (by rw [abs_of_nonneg (by omega)]; omega)
  rw [Nat.cast_sub hle]; exact this

theorem ESR.load {a : Expr} {z : ℕ} {w : ℤ} (ha : ESR lim σ r a z) (hz : z < lim.space)
    (hm : σ.mem z = w) (hl : (z : ℤ) ∈ r) : ESR lim σ r (M a) w := by
  obtain ⟨a1,a2,a3⟩ := ha
  refine ⟨⟨a1,?_⟩,?_,⟨a3,?_⟩⟩
  · rw [a2]; exact ⟨by positivity,by exact_mod_cast hz⟩
  · simp only [Expr.val,a2,Int.toNat_natCast,hm]
  · rw [a2]; exact hl

theorem ESR.mono {e : Expr} {z : ℤ} {r' : Set ℤ} (h : ESR lim σ r e z) (hr : r ⊆ r') :
    ESR lim σ r' e z :=
  ⟨h.1,h.2.1,h.2.2.mono hr⟩

end ESR

/-! ## The configuration of a run -/

/-- The scalars of a run of the buckets body. -/
structure L2wbkCfg where
  r : ℕ
  fr : ℕ
  lay : ℕ
  stop : ℕ
  n : ℕ
  pt : ℕ
  M : ℕ
  k : ℕ
  b : ℕ

namespace L2wbkCfg

variable (c : L2wbkCfg)

def N : ℕ := c.n*c.n
def S : ℕ := 4+4*c.k
def T : ℕ := 80*c.b
def R : ℕ := 2^(16*c.b)
def bt : ℕ := c.fr+c.T
def dig : ℕ := c.bt+12*c.k
def P0 : ℕ := c.dig+c.N*c.T
def Z : ℕ := 3*c.N+4
def perm (τ : ℕ) : ℕ := c.P0+τ*c.Z
def off (τ : ℕ) : ℕ := c.perm τ+2*c.N+3
def top : ℕ := c.P0+4*c.k*c.Z

/-- The registers that hold the scalars. -/
def Regs (σ : State) : Prop :=
  σ.loc 1 = c.r ∧ σ.loc 2 = c.fr ∧ σ.loc 3 = c.lay ∧ σ.loc 4 = c.stop ∧ σ.loc 5 = c.n ∧
  σ.loc 6 = c.N ∧ σ.loc 7 = c.pt ∧ σ.loc 8 = c.M ∧ σ.loc 9 = c.k ∧ σ.loc 10 = c.S ∧
  σ.loc 12 = c.b ∧ σ.loc 13 = c.T ∧ σ.loc 16 = c.R ∧ σ.loc 21 = c.P0 ∧ σ.loc 22 = c.Z ∧
  σ.loc 26 = c.bt ∧ σ.loc 27 = c.dig

/-- The scalar registers. -/
def regSet : List ℕ := [1,2,3,4,5,6,7,8,9,10,12,13,16,21,22,26,27]

theorem Regs.update {c : L2wbkCfg} {σ : State} (h : c.Regs σ) {x : ℕ} (hx : x ∉ regSet) (z : ℤ) :
    c.Regs { σ with loc := Function.update σ.loc x z } := by
  simp only [regSet,List.mem_cons,List.not_mem_nil,or_false,not_or] at hx
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h12,h13,h16,h21,h22,h26,h27⟩ := h
  simp only [Regs,Function.update_apply]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    (rw [if_neg (by omega)]; assumption)

theorem Regs.mem {c : L2wbkCfg} {σ : State} (h : c.Regs σ) (μ : ℕ → ℤ) :
    c.Regs { σ with mem := μ } := h

theorem Regs.of_loc {c : L2wbkCfg} {σ σ' : State} (h : c.Regs σ)
    (hl : ∀ y ∈ regSet, σ'.loc y = σ.loc y) : c.Regs σ' := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h12,h13,h16,h21,h22,h26,h27⟩ := h
  simp only [regSet,List.mem_cons,List.not_mem_nil,or_false] at hl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    (rw [hl _ (by simp)]; assumption)

/-- Size facts of a run. -/
structure Ok (lim : Limits) : Prop where
  space : (lim.space : ℤ) ≤ lim.word
  room : c.top+8 ≤ lim.space
  pow : ((2^c.T : ℕ) : ℤ) ≤ lim.word
  n1 : 1 ≤ c.n
  b1 : 1 ≤ c.b
  tab : c.pt+c.N*c.S ≤ c.fr
  big : (10000 : ℤ) ≤ lim.word

/-- The pair table: every used cell is live, nonnegative and below `R`. -/
def TabOk (μ : ℕ → ℤ) (live : Set ℤ) : Prop :=
  ∀ q < c.N, ∀ j < c.S, 0 ≤ μ (c.pt+q*c.S+j) ∧ μ (c.pt+q*c.S+j) < c.R ∧
    ((c.pt+q*c.S+j : ℕ) : ℤ) ∈ live

/-- The table word `j` of pair `q`. -/
def wd (μ : ℕ → ℤ) (q j : ℕ) : ℕ := (μ (c.pt+q*c.S+j)).toNat

/-- The code of pair `q` in round `τ`. -/
def cd (μ : ℕ → ℤ) (τ q : ℕ) : ℕ :=
  l2wSigCode c.R ((c.wd μ q 0,c.wd μ q 1,c.wd μ q 2,c.wd μ q 3),c.wd μ q (4+τ))

theorem T_eq : c.T = 5*(16*c.b) := by unfold T; ring

theorem R_pow5 : c.R^5 = 2^c.T := by
  unfold R; rw [← pow_mul,T_eq]; ring_nf

theorem R_pos : 0 < c.R := by unfold R; positivity

theorem R_le_pow : c.R ≤ 2^c.T := by
  rw [← R_pow5]
  have := c.R_pos
  calc c.R = c.R^1 := (pow_one _).symm
    _ ≤ c.R^5 := Nat.pow_le_pow_right this (by norm_num)

theorem cd_lt {μ : ℕ → ℤ} {live : Set ℤ} (h : c.TabOk μ live) {τ q : ℕ} (hτ : τ < 4*c.k)
    (hq : q < c.N) : c.cd μ τ q < 2^c.T := by
  rw [← R_pow5]
  apply l2wSigCode_lt
  have hw : ∀ j < c.S, c.wd μ q j < c.R := by
    intro j hj
    obtain ⟨h1,h2,_⟩ := h q hq j hj
    unfold wd
    have := c.R_pos
    omega
  have hS : c.S = 4+4*c.k := rfl
  exact ⟨hw 0 (by omega),hw 1 (by omega),hw 2 (by omega),hw 3 (by omega),hw _ (by omega)⟩

end L2wbkCfg

/-! ## The code expression -/

section CE

variable {lim : Limits} {σ : State} {r : Set ℤ} {c : L2wbkCfg} {μ : ℕ → ℤ} {live : Set ℤ}

theorem l2wbk_row_esr {qe : Expr} {q j : ℕ} (hR : c.Regs σ) (hq : ESR lim σ r qe q)
    (hqN : q < c.N) (hj : j < c.S) (ok : c.Ok lim) :
    ESR lim σ r (l2wbkRow qe +' k j) ((c.pt+q*c.S+j : ℕ) : ℤ) := by
  have hrow := Nat.mul_le_mul_right c.S (Nat.succ_le_of_lt hqN)
  rw [Nat.succ_mul] at hrow
  have hsp := ok.space
  have hroom := ok.room
  have htab := ok.tab
  have hfr : c.fr ≤ c.top := by
    simp only [L2wbkCfg.top,L2wbkCfg.P0,L2wbkCfg.dig,L2wbkCfg.bt]; omega
  have hle : ((c.pt+q*c.S+j : ℕ) : ℤ) ≤ lim.word := by
    have : c.pt+q*c.S+j ≤ lim.space := by omega
    have : ((c.pt+q*c.S+j : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
    omega
  have h1 : ESR lim σ r (qe *' v 10) ((q*c.S : ℕ) : ℤ) :=
    ESR.mulN hq (ESR.var hR.2.2.2.2.2.2.2.2.2.1) (by
      have : ((q*c.S : ℕ) : ℤ) ≤ ((c.pt+q*c.S+j : ℕ) : ℤ) := by exact_mod_cast (by omega)
      omega)
  have h2 : ESR lim σ r (l2wbkRow qe) ((c.pt+q*c.S : ℕ) : ℤ) :=
    ESR.addN (ESR.var hR.2.2.2.2.2.2.1) h1 (by
      have : ((c.pt+q*c.S : ℕ) : ℤ) ≤ ((c.pt+q*c.S+j : ℕ) : ℤ) := by exact_mod_cast (by omega)
      omega)
  have hjw : (j : ℤ) ≤ lim.word := by
    have : ((j : ℕ) : ℤ) ≤ ((c.pt+q*c.S+j : ℕ) : ℤ) := by exact_mod_cast (by omega)
    omega
  exact ESR.addN h2 (ESR.const hjw) hle

theorem l2wbk_load_esr {qe : Expr} {q j : ℕ} (hR : c.Regs σ) (hq : ESR lim σ r qe q)
    (hqN : q < c.N) (hj : j < c.S) (ok : c.Ok lim) (tab : c.TabOk μ live)
    (hmem : ∀ z < c.fr, σ.mem z = μ z) (hlive : live ⊆ r) :
    ESR lim σ r (M (l2wbkRow qe +' k j)) (c.wd μ q j : ℤ) := by
  have hrow := Nat.mul_le_mul_right c.S (Nat.succ_le_of_lt hqN)
  rw [Nat.succ_mul] at hrow
  have htab := ok.tab
  have hroom := ok.room
  have hfr : c.fr ≤ c.top := by
    simp only [L2wbkCfg.top,L2wbkCfg.P0,L2wbkCfg.dig,L2wbkCfg.bt]; omega
  obtain ⟨t1,_,t3⟩ := tab q hqN j hj
  refine ESR.load (l2wbk_row_esr hR hq hqN hj ok) (by omega) ?_ (hlive t3)
  rw [hmem _ (by omega)]
  unfold L2wbkCfg.wd
  omega

theorem l2wbk_key_esr {qe : Expr} {q τ : ℕ} (hR : c.Regs σ) (h17 : σ.loc 17 = τ)
    (hτ : τ < 4*c.k) (hq : ESR lim σ r qe q)
    (hqN : q < c.N) (ok : c.Ok lim) (tab : c.TabOk μ live)
    (hmem : ∀ z < c.fr, σ.mem z = μ z) (hlive : live ⊆ r) :
    ESR lim σ r (M (l2wbkRow qe +' k 4 +' v 17)) (c.wd μ q (4+τ) : ℤ) := by
  have hrow := Nat.mul_le_mul_right c.S (Nat.succ_le_of_lt hqN)
  rw [Nat.succ_mul] at hrow
  have htab := ok.tab
  have hroom := ok.room
  have hsp := ok.space
  have hS : c.S = 4+4*c.k := rfl
  have hfr : c.fr ≤ c.top := by
    simp only [L2wbkCfg.top,L2wbkCfg.P0,L2wbkCfg.dig,L2wbkCfg.bt]; omega
  obtain ⟨t1,_,t3⟩ := tab q hqN (4+τ) (by omega)
  have h4 := l2wbk_row_esr (j := 4) hR hq hqN (by omega) ok
  have hle : ((c.pt+q*c.S+(4+τ) : ℕ) : ℤ) ≤ lim.word := by
    have : c.pt+q*c.S+(4+τ) ≤ lim.space := by omega
    have : ((c.pt+q*c.S+(4+τ) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
    omega
  have h5 : ESR lim σ r (l2wbkRow qe +' k 4 +' v 17) ((c.pt+q*c.S+(4+τ) : ℕ) : ℤ) := by
    have := ESR.addN h4 (ESR.var (r := r) (lim := lim) h17) (by
      rw [show c.pt+q*c.S+4+τ = c.pt+q*c.S+(4+τ) by omega]; exact hle)
    rwa [show c.pt+q*c.S+4+τ = c.pt+q*c.S+(4+τ) by omega] at this
  refine ESR.load h5 (by omega) ?_ (hlive t3)
  rw [hmem _ (by omega)]
  unfold L2wbkCfg.wd
  omega

/-- The code expression of pair `q` in round `τ`. -/
theorem l2wbkCE_esr {qe : Expr} {q τ : ℕ} (hR : c.Regs σ) (h17 : σ.loc 17 = τ)
    (hτ : τ < 4*c.k) (hq : ESR lim σ r qe q)
    (hqN : q < c.N) (ok : c.Ok lim) (tab : c.TabOk μ live)
    (hmem : ∀ z < c.fr, σ.mem z = μ z) (hlive : live ⊆ r) :
    ESR lim σ r (l2wbkCE qe) (c.cd μ τ q : ℤ) := by
  have hS : c.S = 4+4*c.k := rfl
  have hw : ∀ j < c.S, c.wd μ q j < c.R := by
    intro j hj
    obtain ⟨h1,h2,_⟩ := tab q hqN j hj
    unfold L2wbkCfg.wd
    have := c.R_pos
    omega
  have hR5 : ((c.R^5 : ℕ) : ℤ) ≤ lim.word := by rw [c.R_pow5]; exact ok.pow
  have hRv : ESR lim σ r (v 16) (c.R : ℤ) := ESR.var hR.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRp := c.R_pos
  -- bounds: A·R+w < R^(m+1)
  have step : ∀ {A w m : ℕ}, A < c.R^m → w < c.R → A*c.R+w < c.R^(m+1) := by
    intro A w m hA hw'
    rw [pow_succ]
    calc A*c.R+w < A*c.R+c.R := by omega
      _ = (A+1)*c.R := by ring
      _ ≤ c.R^m*c.R := Nat.mul_le_mul_right _ hA
  have hle5 : ∀ m ≤ 5, ((c.R^m : ℕ) : ℤ) ≤ lim.word := fun m hm =>
    le_trans (by exact_mod_cast Nat.pow_le_pow_right hRp hm) hR5
  have L0 := l2wbk_load_esr (j := 0) hR hq hqN (by omega) ok tab hmem hlive
  have L1 := l2wbk_load_esr (j := 1) hR hq hqN (by omega) ok tab hmem hlive
  have L2 := l2wbk_load_esr (j := 2) hR hq hqN (by omega) ok tab hmem hlive
  have L3 := l2wbk_load_esr (j := 3) hR hq hqN (by omega) ok tab hmem hlive
  have L4 := l2wbk_key_esr hR h17 hτ hq hqN ok tab hmem hlive
  set w0 := c.wd μ q 0
  set w1 := c.wd μ q 1
  set w2 := c.wd μ q 2
  set w3 := c.wd μ q 3
  set w4 := c.wd μ q (4+τ)
  have b0 : w0 < c.R^1 := by simpa using hw 0 (by omega)
  have b1 := step b0 (hw 1 (by omega))
  have b2 := step b1 (hw 2 (by omega))
  have b3 := step b2 (hw 3 (by omega))
  have b4 := step b3 (hw (4+τ) (by omega))
  have hlt : ∀ {a m : ℕ}, a < c.R^m → m ≤ 5 → ((a : ℕ) : ℤ) ≤ lim.word := fun {a m} ha hm =>
    le_trans (by exact_mod_cast ha.le) (hle5 m hm)
  have E1 := ESR.mulN L0 hRv (hlt (lt_of_le_of_lt (Nat.le_add_right _ 0) (step b0 hRp)) (by norm_num))
  have E2 := ESR.addN E1 L1 (hlt b1 (by norm_num))
  have E3 := ESR.mulN E2 hRv (hlt (lt_of_le_of_lt (Nat.le_add_right _ 0) (step b1 hRp)) (by norm_num))
  have E4 := ESR.addN E3 L2 (hlt b2 (by norm_num))
  have E5 := ESR.mulN E4 hRv (hlt (lt_of_le_of_lt (Nat.le_add_right _ 0) (step b2 hRp)) (by norm_num))
  have E6 := ESR.addN E5 L3 (hlt b3 (by norm_num))
  have E7 := ESR.mulN E6 hRv (hlt (lt_of_le_of_lt (Nat.le_add_right _ 0) (step b3 hRp)) (by norm_num))
  have E8 := ESR.addN E7 L4 (hlt b4 (by norm_num))
  exact E8

end CE

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsLaySl` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): straight-line blocks

A small framework that turns straight-line code (`set`, `ld`, `st`, `call`) into one lemma
`h2q3cjlSl_iends`: the registers are tracked as a function `ρ : ℕ → ℕ` (all registers hold naturals),
the memory `μ`, the live set `r`; `slRun` is the semantic run, `slOk` the side conditions (word
bounds `≤ B`, addresses, live cells, the calls' contracts), `slCost` the time. Calls are described
by an oracle `O p vals` (the result) and `Tc p vals` (the time); the callee is assumed to neither
change the memory nor the live set.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The natural value of a register-only expression. -/
def slEv (ρ : ℕ → ℕ) : Expr → ℕ
  | .const n => n
  | .var x => ρ x
  | .op .add a b => slEv ρ a + slEv ρ b
  | .op .sub a b => slEv ρ a - slEv ρ b
  | .op .mul a b => slEv ρ a * slEv ρ b
  | .load _ => 0

/-- The side conditions of a register-only expression: every operation's result is `≤ B`
(subtraction does not truncate). -/
def slRok (ρ : ℕ → ℕ) (B : ℕ) : Expr → Prop
  | .const n => n ≤ B
  | .var _ => True
  | .op .add a b => slRok ρ B a ∧ slRok ρ B b ∧ slEv ρ a + slEv ρ b ≤ B
  | .op .sub a b => slRok ρ B a ∧ slRok ρ B b ∧ slEv ρ b ≤ slEv ρ a ∧
      slEv ρ a - slEv ρ b ≤ B
  | .op .mul a b => slRok ρ B a ∧ slRok ρ B b ∧ slEv ρ a * slEv ρ b ≤ B
  | .load _ => False

theorem slRok_reg (ρ : ℕ → ℕ) (B : ℕ) : ∀ e : Expr, slRok ρ B e → oracleNativeRegisterExpr e = true
  | .const _, _ => rfl
  | .var _, _ => rfl
  | .op .add a b, h => by
      simp only [oracleNativeRegisterExpr, Bool.and_eq_true]
      exact ⟨slRok_reg ρ B a h.1, slRok_reg ρ B b h.2.1⟩
  | .op .sub a b, h => by
      simp only [oracleNativeRegisterExpr, Bool.and_eq_true]
      exact ⟨slRok_reg ρ B a h.1, slRok_reg ρ B b h.2.1⟩
  | .op .mul a b, h => by
      simp only [oracleNativeRegisterExpr, Bool.and_eq_true]
      exact ⟨slRok_reg ρ B a h.1, slRok_reg ρ B b h.2.1⟩
  | .load _, h => h.elim

theorem slEsr {lim : Limits} {σ : State} {r : Set ℤ} {ρ : ℕ → ℕ} {B : ℕ}
    (hσ : ∀ x, σ.loc x = (ρ x : ℤ)) (hB : (B : ℤ) ≤ lim.word) :
    ∀ e : Expr, slRok ρ B e → ESR lim σ r e (slEv ρ e : ℕ)
  | .const n, h => by
      have := ESR.const (lim := lim) (σ := σ) (r := r) (n := n) (le_trans (by exact_mod_cast h) hB)
      simpa [slEv] using this
  | .var x, _ => by simpa [slEv] using ESR.var (lim := lim) (r := r) (hσ x)
  | .op .add a b, h => by
      have := ESR.addN (slEsr (r := r) hσ hB a h.1) (slEsr (r := r) hσ hB b h.2.1)
        (le_trans (by exact_mod_cast h.2.2) hB)
      simpa [slEv] using this
  | .op .sub a b, h => by
      have ha := slEsr (r := r) hσ hB a h.1
      have hb := slEsr (r := r) hσ hB b h.2.1
      have := ESR.sub ha hb (by
        rw [← Nat.cast_sub h.2.2.1, abs_of_nonneg (by positivity)]
        exact le_trans (by exact_mod_cast h.2.2.2) hB)
      rw [← Nat.cast_sub h.2.2.1] at this
      simpa [slEv] using this
  | .op .mul a b, h => by
      have := ESR.mulN (slEsr (r := r) hσ hB a h.1) (slEsr (r := r) hσ hB b h.2.1)
        (le_trans (by exact_mod_cast h.2.2) hB)
      simpa [slEv] using this
  | .load _, h => h.elim

/-- The configuration of a straight-line run. -/
structure SlSt where
  ρ : ℕ → ℕ
  μ : ℕ → ℤ
  r : Set ℤ

def SlSt.σ (s : SlSt) : State := ⟨fun x => (s.ρ x : ℤ), s.μ⟩

/-- Straight-line steps. -/
inductive Sl
  | set (x : ℕ) (e : Expr)
  | ld (x : ℕ) (a : Expr)
  | st (a e : Expr)
  | call (p : ℕ) (args : List Expr) (x : ℕ)

def Sl.stmt : Sl → Stmt
  | .set x e => .set x e
  | .ld x a => .set x (M a)
  | .st a e => .store a e
  | .call p args x => .call p args x

/-- The block `l` as a statement. -/
def slStmt : List Sl → Stmt
  | [] => .skip
  | s :: l => s.stmt ;; slStmt l

section Sem

variable (O : ℕ → List ℕ → ℕ) (Tc : ℕ → List ℕ → ℕ)

def Sl.step : Sl → SlSt → SlSt
  | .set x e, s => ⟨Function.update s.ρ x (slEv s.ρ e), s.μ, s.r⟩
  | .ld x a, s => ⟨Function.update s.ρ x (s.μ (slEv s.ρ a)).toNat, s.μ, s.r⟩
  | .st a e, s => ⟨s.ρ, Function.update s.μ (slEv s.ρ a) (slEv s.ρ e), insert ((slEv s.ρ a : ℕ) : ℤ) s.r⟩
  | .call p args x, s => ⟨Function.update s.ρ x (O p (args.map (slEv s.ρ))), s.μ, s.r⟩

def Sl.ok (lim : Limits) (P : Program) (d B : ℕ) : Sl → SlSt → Prop
  | .set _ e, s => slRok s.ρ B e
  | .ld _ a, s => slRok s.ρ B a ∧ slEv s.ρ a < lim.space ∧ ((slEv s.ρ a : ℕ) : ℤ) ∈ s.r ∧ 0 ≤ s.μ (slEv s.ρ a)
  | .st a e, s => slRok s.ρ B a ∧ slRok s.ρ B e ∧ slEv s.ρ a < lim.space
  | .call p args _, s => (∀ e ∈ args, slRok s.ρ B e) ∧ d < lim.depth ∧
      IMeets lim P p (d+1) ((args.map (slEv s.ρ)).map (fun z : ℕ => (z : ℤ))) s.μ s.r
        (Tc p (args.map (slEv s.ρ)))
        fun ret μ' r' => ret = ((O p (args.map (slEv s.ρ)) : ℕ) : ℤ) ∧ μ' = s.μ ∧ r' = s.r

def Sl.cost : Sl → SlSt → ℕ
  | .set _ e, _ => e.cost+1
  | .ld _ a, _ => a.cost+2
  | .st a e, _ => a.cost+e.cost+1
  | .call p args _, s => (args.map Expr.cost).sum+2+Tc p (args.map (slEv s.ρ))

def slRun : List Sl → SlSt → SlSt
  | [], s => s
  | a :: l, s => slRun l (a.step O s)

def slOk (lim : Limits) (P : Program) (d B : ℕ) : List Sl → SlSt → Prop
  | [], _ => True
  | a :: l, s => a.ok O Tc lim P d B s ∧ slOk lim P d B l (a.step O s)

def slCost : List Sl → SlSt → ℕ
  | [], _ => 0
  | a :: l, s => a.cost Tc s+slCost l (a.step O s)

end Sem

section Lemmas

variable {lim : Limits} {P : Program} {d B : ℕ} (O : ℕ → List ℕ → ℕ) (Tc : ℕ → List ℕ → ℕ)

theorem SlSt.σ_loc (s : SlSt) (x : ℕ) : s.σ.loc x = (s.ρ x : ℤ) := rfl

theorem update_σ_loc (s : SlSt) (x : ℕ) (z : ℕ) :
    Function.update s.σ.loc x (z : ℤ) = fun y => ((Function.update s.ρ x z y : ℕ) : ℤ) := by
  funext y; by_cases h : y = x <;> simp [Function.update_apply, h, SlSt.σ]

theorem Sl.iends (hB : (B : ℤ) ≤ lim.word) (a : Sl) (s : SlSt) (h : a.ok O Tc lim P d B s) :
    IEnds lim P d a.stmt s.σ s.r (a.cost Tc s) fun σ' r' => σ' = (a.step O s).σ ∧ r' = (a.step O s).r := by
  have hσ : ∀ x, s.σ.loc x = (s.ρ x : ℤ) := fun x => rfl
  cases a with
  | set x e =>
    have he := slEsr (r := s.r) hσ hB e h
    refine IEnds.set he.1 he.2.2 (by simp [Sl.cost]) ?_
    rw [he.2.1]
    refine ⟨?_, rfl⟩
    simp only [Sl.step, SlSt.σ, State.mk.injEq, and_true]
    exact update_σ_loc s x _
  | ld x a =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have ha := slEsr (r := s.r) hσ hB a h1
    have hreg := slRok_reg _ _ a h1
    refine IEnds.set (e := M a) ⟨ha.1, ?_⟩ ?_ (by simp [Sl.cost]) ?_
    · rw [ha.2.1]; exact ⟨by positivity, by exact_mod_cast h2⟩
    · exact ⟨ha.2.2, by rw [ha.2.1]; exact h3⟩
    · have hv : (M a).val s.σ = s.μ (slEv s.ρ a) := by
        simp only [Expr.val, ha.2.1, Int.toNat_natCast]; rfl
      rw [hv]
      refine ⟨?_, rfl⟩
      simp only [Sl.step, SlSt.σ, State.mk.injEq, and_true]
      funext y
      by_cases hy : y = x
      · subst hy; simp [Function.update_apply]; omega
      · simp [Function.update_apply, hy]
  | st a e =>
    obtain ⟨h1, h2, h3⟩ := h
    have ha := slEsr (r := s.r) hσ hB a h1
    have he := slEsr (r := s.r) hσ hB e h2
    refine IEnds.store ha.1 he.1 ?_ ha.2.2 he.2.2 (by simp [Sl.cost]) ?_
    · rw [ha.2.1]; exact ⟨by positivity, by exact_mod_cast h3⟩
    · rw [ha.2.1, he.2.1, Int.toNat_natCast]
      exact ⟨rfl, rfl⟩
  | call p args x =>
    obtain ⟨h1, h2, h3⟩ := h
    refine IEnds.call (args := args) (vals := (args.map (slEv s.ρ)).map (fun z : ℕ => (z : ℤ)))
      (T' := Tc p (args.map (slEv s.ρ))) h3 (fun e he => (slEsr (r := s.r) hσ hB e (h1 e he)).1) ?_
      (fun e he => (slEsr (r := s.r) hσ hB e (h1 e he)).2.2) h2 (by simp [Sl.cost]) ?_
    · rw [List.map_map]
      refine List.map_congr_left fun e he => ?_
      simp only [Function.comp]
      exact (slEsr (r := s.r) hσ hB e (h1 e he)).2.1
    · rintro ret μ' r' ⟨rfl, rfl, rfl⟩
      refine ⟨?_, rfl⟩
      simp only [Sl.step, SlSt.σ, State.mk.injEq, and_true]
      exact update_σ_loc s x _

theorem slIEnds (hB : (B : ℤ) ≤ lim.word) : ∀ (l : List Sl) (s : SlSt), slOk O Tc lim P d B l s →
    IEnds lim P d (slStmt l) s.σ s.r (slCost O Tc l s) fun σ' r' =>
      σ' = (slRun O l s).σ ∧ r' = (slRun O l s).r
  | [], s, _ => IEnds.skip ⟨rfl, rfl⟩
  | a :: l, s, ⟨h1, h2⟩ => by
      refine IEnds.seq _ (Sl.iends O Tc hB a s h1) ?_ (by simp [slCost])
      rintro σ' r' ⟨rfl, rfl⟩
      refine (slIEnds hB l (a.step O s) h2).mono (by simp [slCost]) ?_
      exact fun σ' r' h => h

end Lemmas

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrJobsLaySlLoops` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): counting loops over straight-line blocks
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The register a step writes. -/
def Sl.dest : Sl → Option ℕ
  | .set x _ => some x
  | .ld x _ => some x
  | .st _ _ => none
  | .call _ _ x => some x

section Loops

variable {lim : Limits} {P : Program} {d B : ℕ} (O : ℕ → List ℕ → ℕ) (Tc : ℕ → List ℕ → ℕ)

theorem Sl.step_ρ_ne (a : Sl) (s : SlSt) {x : ℕ} (h : a.dest ≠ some x) :
    (a.step O s).ρ x = s.ρ x := by
  cases a <;> simp_all [Sl.dest, Sl.step, Function.update_apply, Ne.symm]

theorem slRun_ρ_ne : ∀ (l : List Sl) (s : SlSt) {x : ℕ}, (∀ a ∈ l, a.dest ≠ some x) →
    (slRun O l s).ρ x = s.ρ x
  | [], s, x, _ => rfl
  | a :: l, s, x, h => by
      rw [slRun, slRun_ρ_ne l _ (fun b hb => h b (by simp [hb])), Sl.step_ρ_ne O a s (h a (by simp))]

/-- The state after `j` rounds of the loop over `body` with counter `i`, before the increment of
round `j` (counter `= j`). -/
def slIter (body : List Sl) (i : ℕ) (s0 : SlSt) : ℕ → SlSt
  | 0 => { s0 with ρ := Function.update s0.ρ i 0 }
  | j+1 =>
    let s1 := slRun O body (slIter body i s0 j)
    { s1 with ρ := Function.update s1.ρ i (j+1) }

theorem slIter_counter (body : List Sl) (i : ℕ) (s0 : SlSt) (hb : ∀ a ∈ body, a.dest ≠ some i) :
    ∀ j, (slIter O body i s0 j).ρ i = j
  | 0 => by simp [slIter]
  | j+1 => by simp [slIter]

theorem slFor_iends (hB : (B : ℤ) ≤ lim.word) (i : ℕ) (hi : Expr) (n : ℕ) (body : List Sl)
    (s0 : SlSt) (hbody : ∀ a ∈ body, a.dest ≠ some i)
    (hhi : ∀ j ≤ n, slRok (slIter O body i s0 j).ρ B hi ∧ slEv (slIter O body i s0 j).ρ hi = n)
    (hok : ∀ j < n, slOk O Tc lim P d B body (slIter O body i s0 j)) (hn : (n : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for i hi (slStmt body)) s0.σ s0.r
      ((∑ j ∈ Finset.range n, (hi.cost+slCost O Tc body (slIter O body i s0 j)+7))+hi.cost+5)
      fun σ' r' => σ' = (slIter O body i s0 n).σ ∧ r' = (slIter O body i s0 n).r := by
  refine IEnds.forVar (fun j σ r => σ = (slIter O body i s0 j).σ ∧ r = (slIter O body i s0 j).r) n
    (fun j => slCost O Tc body (slIter O body i s0 j)) ?_ ?_ ?_ ?_ hn le_rfl
  · refine ⟨?_, rfl⟩
    simp only [slIter, SlSt.σ, State.mk.injEq, and_true]
    exact (update_σ_loc s0 i 0)
  · rintro j σ r hj hc ⟨rfl, rfl⟩
    refine (slIEnds O Tc hB body _ (hok j hj)).mono le_rfl ?_
    rintro σ' r' ⟨rfl, rfl⟩
    have hc' : (slRun O body (slIter O body i s0 j)).ρ i = j := by
      rw [slRun_ρ_ne O body _ hbody]; exact slIter_counter O body i s0 hbody j
    refine ⟨?_, ?_, rfl⟩
    · simpa [SlSt.σ] using congrArg (fun z : ℕ => (z : ℤ)) hc'
    · simp only [slIter, SlSt.σ, State.mk.injEq, and_true]
      exact (update_σ_loc (slRun O body (slIter O body i s0 j)) i (j+1))
  · rintro σ r _ ⟨h1, h2⟩; exact ⟨h1, h2⟩
  · rintro j σ r hj hc ⟨rfl, rfl⟩
    have := slEsr (r := (slIter O body i s0 j).r) (lim := lim) (σ := (slIter O body i s0 j).σ)
      (fun x => rfl) hB hi (hhi j hj).1
    rw [(hhi j hj).2] at this
    exact ⟨this.1, this.2.1, this.2.2⟩

end Loops

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_MixLocal_Proofs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Proofs of the local unit parts of `FrontierH2_MixLocal`

`catalog_length_le`, `unitSys_correct` and `unitSys_keys_le`.
-/

namespace APSPResearch.Mix

open APSP.PriceCertificate
open scoped BigOperators
open Classical

noncomputable section

namespace UnitSpec

variable (U : UnitSpec)

theorem finRange_toFinset_card : (List.finRange U.n).toFinset.card = U.n := by
  simp

theorem catalog_spec (t : ℕ) (ht : U.sizes t ≤ U.h) :
    ((U.catalog t).length : ℝ) ≤ ((U.n : ℝ)+2)^t *
      ((U.n.choose (U.sizes t) : ℝ) / U.h.choose (U.sizes t)) ∧
    (∀ path ∈ U.catalog t, path.1.card = U.sizes t ∧ path.2.length = t ∧
      (path.1 :: path.2).IsChain (fun child parent => parent ⊆ child)) := by
  have h := buildNestedMaskCatalog_spec (List.finRange U.n) (List.nodup_finRange U.n) U.h
    (by rw [finRange_toFinset_card]; exact U.hh) U.sizes U.hzero U.hmono t ht
  dsimp only at h
  rw [U.finRange_toFinset_card] at h
  exact ⟨h.1, fun path hp => (h.2.1 path hp).2⟩

/-- Levels of a catalog history are nested. -/
theorem histLevel_mono {t : ℕ} (ht : U.sizes t ≤ U.h) {fp : Hist U.n} (hfp : fp ∈ U.catalog t)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ t) : histLevel t fp a ⊆ histLevel t fp b := by
  obtain ⟨_, hlen, hchain⟩ := (U.catalog_spec t ht).2 fp hfp
  have hpw := (List.isChain_iff_pairwise.mp hchain)
  rw [List.pairwise_iff_getElem] at hpw
  have hl : ∀ c ≤ t, histLevel t fp c = (fp.1 :: fp.2).getD (t - c) ∅ := by
    intro c hc
    unfold histLevel
    split_ifs with h
    · subst h; simp
    · have : t - c = (t - 1 - c) + 1 := by omega
      rw [this]; simp
  rw [hl a (hab.trans hb), hl b hb]
  have hlen' : (fp.1 :: fp.2).length = t + 1 := by simp [hlen]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
  simp only [Option.getD_some]
  rcases Nat.eq_or_lt_of_le hab with h | h
  · subst h; exact le_rfl
  · exact hpw (t - b) (t - a) (by omega) (by omega) (by omega)

theorem fullPath_spec {q : Word U.n} {fp : Hist U.n} (h : U.fullPath q = some fp) :
    fp ∈ U.catalog U.L ∧ fp.1 ⊆ privSet q := by
  unfold fullPath findMaskHistory at h
  exact ⟨List.mem_of_find?_eq_some h, of_decide_eq_true (List.find?_some (p := fun path : Hist U.n => decide (path.1 ⊆ privSet q)) h)⟩

theorem histLevel_top {t : ℕ} (fp : Hist U.n) : histLevel t fp t = fp.1 := by
  simp [histLevel]

theorem shell_eq {q : Word U.n} {fp : Hist U.n} (h : U.fullPath q = some fp)
    (d : Fin (U.L+1)) : U.shell q d = if d.val < U.L then
      histLevel U.L fp (d.val+1) \ histLevel U.L fp d.val else privSet q \ histLevel U.L fp U.L := by
  unfold shell
  rw [h, histLevel_top]

/-- Shell `d` lies inside level `d+1` (or the private set) and avoids level `d`. -/
theorem shell_sub_priv {q : Word U.n} {fp : Hist U.n} (h : U.fullPath q = some fp)
    (d : Fin (U.L+1)) : U.shell q d ⊆ privSet q := by
  obtain ⟨hmem, hsub⟩ := U.fullPath_spec h
  rw [U.shell_eq h]
  split_ifs with hd
  · refine Finset.sdiff_subset.trans ((U.histLevel_mono U.hsize hmem (by omega) le_rfl).trans ?_)
    rw [histLevel_top]; exact hsub
  · exact Finset.sdiff_subset

theorem shell_disj_level {q : Word U.n} {fp : Hist U.n} (h : U.fullPath q = some fp)
    (d : Fin (U.L+1)) {t : ℕ} (ht : t ≤ d.val) : Disjoint (U.shell q d) (histLevel U.L fp t) := by
  obtain ⟨hmem, -⟩ := U.fullPath_spec h
  rw [U.shell_eq h]
  split_ifs with hd
  · exact Finset.disjoint_of_subset_right (U.histLevel_mono U.hsize hmem ht hd.le)
      Finset.sdiff_disjoint
  · have hdL : d.val = U.L := by omega
    rw [hdL] at ht
    exact Finset.disjoint_of_subset_right (U.histLevel_mono U.hsize hmem ht le_rfl)
      Finset.sdiff_disjoint

theorem shell_sub_level {q : Word U.n} {fp : Hist U.n} (h : U.fullPath q = some fp)
    (d : Fin (U.L+1)) {t : ℕ} (hdt : d.val < t) (ht : t ≤ U.L) :
    U.shell q d ⊆ histLevel U.L fp t := by
  obtain ⟨hmem, -⟩ := U.fullPath_spec h
  simp only [U.shell_eq h, show d.val < U.L by omega, ↓reduceIte]
  exact Finset.sdiff_subset.trans (U.histLevel_mono U.hsize hmem (by omega) ht)

theorem exists_step (f : ℕ → Finset (Fin U.n)) (i : Fin U.n) (j : ℕ) :
    ∀ L, j ≤ L → i ∉ f j → i ∈ f L → ∃ d, j ≤ d ∧ d < L ∧ i ∉ f d ∧ i ∈ f (d+1) := by
  intro L
  induction L with
  | zero =>
    intro hj h1 h2
    obtain rfl : j = 0 := by omega
    exact absurd h2 h1
  | succ L ih =>
    intro hj h1 h2
    rcases Nat.eq_or_lt_of_le hj with rfl | hj'
    · exact absurd h2 h1
    by_cases hL : i ∈ f L
    · obtain ⟨d, h3, h4, h5, h6⟩ := ih (by omega) h1 hL
      exact ⟨d, h3, by omega, h5, h6⟩
    · exact ⟨L, by omega, by omega, hL, h2⟩

/-- Private sites outside level `j` split along the shells `d ≥ j`. -/
theorem card_eq_sum_shell {q : Word U.n} {fp : Hist U.n} (h : U.fullPath q = some fp)
    (P : Fin U.n → Prop) [DecidablePred P] (j : ℕ) (hj : j ≤ U.L)
    (hP : ∀ i, P i → i ∈ privSet q ∧ i ∉ histLevel U.L fp j) :
    (Finset.univ.filter P).card = ∑ d : Fin (U.L+1), ((U.shell q d).filter P).card := by
  have hU : Finset.univ.filter P =
      (Finset.univ : Finset (Fin (U.L+1))).biUnion fun d => (U.shell q d).filter P := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hi
      obtain ⟨hpriv, hj'⟩ := hP i hi
      by_cases hL : i ∈ histLevel U.L fp U.L
      · obtain ⟨d, h1, h2, h3, h4⟩ := U.exists_step (histLevel U.L fp) i j U.L hj hj' hL
        refine ⟨⟨d, by omega⟩, ?_, hi⟩
        rw [U.shell_eq h]
        simp only [show d < U.L from h2, ↓reduceIte, Finset.mem_sdiff]
        exact ⟨h4, h3⟩
      · refine ⟨Fin.last _, ?_, hi⟩
        rw [U.shell_eq h]
        simp only [Fin.val_last, lt_irrefl, ↓reduceIte, Finset.mem_sdiff]
        exact ⟨hpriv, hL⟩
    · rintro ⟨d, -, hd⟩; exact hd
  rw [hU, Finset.card_biUnion]
  intro d1 _ d2 _ hne
  apply Finset.disjoint_filter_filter
  have key : ∀ a b : Fin (U.L+1), a.val < b.val → Disjoint (U.shell q a) (U.shell q b) := by
    intro a b hab
    exact Finset.disjoint_of_subset_left (U.shell_sub_level h a (t := a.val+1) (by omega)
      (by omega)) (U.shell_disj_level h b (t := a.val+1) (by omega)).symm
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · exact key _ _ hlt
  · exact (key _ _ hlt).symm

end UnitSpec

theorem UnitSpec.catalog_length_le_done : type_of% @UnitSpec.catalog_length_le := by
  intro U t ht
  exact (U.catalog_spec t ht).1

theorem histLevel_trunc {n : ℕ} (fp : Hist n) {L j t : ℕ} (htj : t ≤ j) (hjL : j ≤ L) :
    histLevel j (histTrunc L j fp) t = histLevel L fp t := by
  unfold histLevel histTrunc
  by_cases ht : t = j
  · subst ht; simp; rfl
  · have htL : t ≠ L := by omega
    simp only [ht, htL, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_drop]
    congr 2
    omega

namespace UnitAct

variable {U : UnitSpec} (A : UnitAct U)

theorem prefix_fullPath {q : Word U.n} {p : A.Pre} (hp : A.prefixIdx q = some p) :
    ∃ fp, U.fullPath q = some fp := by
  unfold prefixIdx at hp
  cases h : U.fullPath q with
  | none => rw [h] at hp; simp at hp
  | some fp => exact ⟨fp, rfl⟩

theorem pre_eq {q : Word U.n} {p : A.Pre} {fp : Hist U.n} (hp : A.prefixIdx q = some p)
    (hfp : U.fullPath q = some fp) : A.pre p = histTrunc U.L A.j fp := by
  unfold prefixIdx at hp
  rw [hfp, Option.bind_some] at hp
  exact (List.finIdxOf?_eq_some_iff.mp hp).1

theorem erased_eq {q : Word U.n} {p : A.Pre} {fp : Hist U.n} (hp : A.prefixIdx q = some p)
    (hfp : U.fullPath q = some fp) : A.erased p = histLevel U.L fp A.j := by
  unfold erased; rw [A.pre_eq hp hfp]; rfl

theorem pshell_eq {q : Word U.n} {p : A.Pre} {fp : Hist U.n} (hp : A.prefixIdx q = some p)
    (hfp : U.fullPath q = some fp) (d : Fin (U.L+1)) (hd : d.val < A.j) :
    A.pshell p d = U.shell q d := by
  unfold pshell
  rw [A.pre_eq hp hfp, histLevel_trunc _ (by omega) A.hj, histLevel_trunc _ (by omega) A.hj,
    U.shell_eq hfp]
  have : d.val < U.L := by have := A.hj; omega
  simp only [this, ↓reduceIte]

theorem erased_sub_priv {q : Word U.n} {p : A.Pre} {fp : Hist U.n}
    (hp : A.prefixIdx q = some p) (hfp : U.fullPath q = some fp) :
    A.erased p ⊆ privSet q := by
  obtain ⟨hmem, hsub⟩ := U.fullPath_spec hfp
  rw [A.erased_eq hp hfp]
  refine (U.histLevel_mono U.hsize hmem A.hj le_rfl).trans ?_
  rw [UnitSpec.histLevel_top]; exact hsub

theorem shell_disj_erased {q : Word U.n} {p : A.Pre} {fp : Hist U.n}
    (hp : A.prefixIdx q = some p) (hfp : U.fullPath q = some fp) (d : Fin (U.L+1))
    (hd : A.j ≤ d.val) : ∀ i ∈ U.shell q d, i ∉ A.erased p := by
  intro i hi he
  rw [A.erased_eq hp hfp] at he
  exact Finset.disjoint_left.mp (U.shell_disj_level hfp d hd) hi he

theorem rawKey_fst (p : A.Pre) (b : Word U.n) (i : Fin U.n) :
    (A.rawKey p b).1 i = if i ∈ A.erased p then none else b i := rfl

theorem resolved_visible {q : Word U.n} {p : A.Pre} {fp : Hist U.n}
    (hp : A.prefixIdx q = some p) (hfp : U.fullPath q = some fp) (d : Fin (U.L+1))
    (hd : A.j ≤ d.val) (b : Word U.n) :
    resolvedIn (U.shell q d) (A.rawKey p b).1 = resolvedIn (U.shell q d) b := by
  unfold resolvedIn
  congr 1
  apply Finset.filter_congr
  intro i hi
  simp only [rawKey_fst, A.shell_disj_erased hp hfp d hd i hi, ↓reduceIte]

/-- `ω` above `γ`: resolved sites split into those of `γ` and the added ones. -/
theorem resolved_split (s : Finset (Fin U.n)) (γ ω : Word U.n)
    (h : ∀ i l, γ i = some l → ω i = some l) :
    resolvedIn s ω = resolvedIn s γ + (s.filter fun i => γ i = none ∧ ω i ≠ none).card := by
  unfold resolvedIn
  rw [← Finset.card_filter_add_card_filter_not (s := s.filter fun i => ω i ≠ none)
    (fun i => γ i ≠ none), Finset.filter_filter, Finset.filter_filter]
  congr 2
  · apply Finset.filter_congr
    intro i _
    constructor
    · exact fun h' => h'.2
    · intro hg
      refine ⟨?_, hg⟩
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hg
      rw [h i l hl]; simp
  · apply Finset.filter_congr
    intro i _
    tauto

/-- The key decides the incidence. -/
theorem keyInc_iff (ρ : Fin (U.L+1) → ℕ) {q : Word U.n} {p : A.Pre}
    (hp : A.prefixIdx q = some p) (b : Word U.n) :
    A.KeyInc ρ p q (A.rawKey p b) ↔ U.Inc ρ q b := by
  obtain ⟨fp, hfp⟩ := A.prefix_fullPath hp
  have hpriv := A.erased_sub_priv hp hfp
  unfold KeyInc UnitSpec.Inc
  constructor
  · rintro ⟨h1, h2, h3, -, h5, h6⟩
    refine ⟨h1, h2, ?_, ?_⟩
    · intro i l hl
      have hi : i ∉ A.erased p := by
        intro he
        have := hpriv he
        simp [privSet, hl] at this
      have := h3 i hi l hl
      simpa only [rawKey_fst, hi, ↓reduceIte] using this
    · funext d
      by_cases hd : d.val < A.j
      · have := h5 d hd
        simp only [rawKey, hd, ↓reduceIte] at this
        rw [← this, A.pshell_eq hp hfp d hd]; rfl
      · have := h6 d (by omega)
        rw [A.resolved_visible hp hfp d (by omega)] at this
        exact this
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
    · intro i hi l hl
      simp only [rawKey_fst, hi, ↓reduceIte]; exact h3 i l hl
    · intro i hi
      simp only [rawKey_fst, hi, ↓reduceIte]
    · intro d hd
      simp only [rawKey, hd, ↓reduceIte]
      rw [A.pshell_eq hp hfp d hd, ← h4]; rfl
    · intro d hd
      rw [A.resolved_visible hp hfp d hd, ← h4]; rfl

theorem ownerG_eq_some_iff (S : A.Sample) (q b : Word U.n) (p : A.Pre) (ω : A.Smp S p) :
    A.ownerG S q b = some ⟨p, ω⟩ ↔
      A.prefixIdx q = some p ∧ A.firstOwner S p q (A.rawKey p b).1 = some ω.1 := by
  unfold ownerG
  split
  · rename_i hp; simp [hp]
  · rename_i p' hp
    split
    · rename_i hf; simp only [hp, Option.some.injEq, reduceCtorEq, false_iff]
      rintro ⟨rfl, h⟩; rw [hf] at h; simp at h
    · rename_i ω' hf
      simp only [hp, Option.some.injEq]
      constructor
      · intro h
        cases h
        exact ⟨rfl, hf⟩
      · rintro ⟨rfl, h2⟩
        rw [hf] at h2
        cases h2
        rfl

end UnitAct

theorem UnitAct.unitSys_correct_done : type_of% @UnitAct.unitSys_correct := by
  intro U A ρ S hcov _hshape
  refine ⟨?_, ?_, ?_⟩
  · intro q b hinc
    obtain ⟨p, hp, ω, hω, helig⟩ := hcov q b hinc
    obtain ⟨fp, hfp⟩ := A.prefix_fullPath hp
    have hsome : (A.firstOwner S p q (A.rawKey p b).1).isSome :=
      List.find?_isSome.mpr ⟨ω, hω, decide_eq_true helig⟩
    obtain ⟨ω', hω'⟩ := Option.isSome_iff_exists.mp hsome
    have hmem : ω' ∈ S p := List.mem_of_find?_eq_some hω'
    have hel : A.Eligible p q (A.rawKey p b).1 ω' :=
      of_decide_eq_true (List.find?_some (p := fun ω => decide (A.Eligible p q (A.rawKey p b).1 ω)) hω')
    have howner : (A.unitSys ρ S).owner q b = some ⟨p, ⟨ω', List.mem_toFinset.mpr hmem⟩⟩ :=
      (A.ownerG_eq_some_iff S q b p _).mpr ⟨hp, hω'⟩
    rw [howner]
    show A.KeyFits ρ p ω' (A.rawKey p b)
    refine ⟨fun i hi => ⟨by simp [UnitAct.rawKey_fst, hi], hel.1 i hi⟩, hel.2.1, ?_, ?_, ?_⟩
    · rw [U.card_eq_sum_shell hfp _ A.j A.hj]
      · apply Finset.sum_congr rfl
        intro d _
        by_cases hd : A.j ≤ d.val
        · exact hel.2.2 d hd
        · rw [A.hw d (by omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i hi ⟨_, h2⟩
          have hs := U.shell_sub_level hfp d (t := A.j) (by omega) A.hj hi
          rw [← A.erased_eq hp hfp] at hs
          exact h2 (hel.1 i hs)
      · rintro i ⟨h1, h2⟩
        have hi : i ∉ A.erased p := fun he => h2 (hel.1 i he)
        refine ⟨?_, by rwa [← A.erased_eq hp hfp]⟩
        simp only [UnitAct.rawKey_fst, hi, ↓reduceIte] at h1
        simp only [privSet, Finset.mem_filter, Finset.mem_univ, true_and]
        cases hq : q i with
        | none => rfl
        | some l => rw [hinc.2.2.1 i l hq] at h1; exact absurd h1 (by simp)
    · intro d hd
      simp only [UnitAct.rawKey, hd, ↓reduceIte]
      rw [A.pshell_eq hp hfp d hd]
      exact congrFun hinc.2.2.2 d
    · intro d hd
      simp [UnitAct.rawKey, show ¬ d.val < A.j by omega]
  · rintro q g b hc
    rcases g with _ | ⟨p, ω⟩
    · exact hc.elim
    · have hkey : (A.unitSys ρ S).key (some ⟨p, ω⟩) b = some ⟨A.rawKey p b, hc⟩ := by
        simp only [UnitAct.unitSys]; exact dif_pos hc
      rw [hkey]
      show (∃ p' ω', (some ⟨p, ω⟩ : A.Grp S) = some ⟨p', ω'⟩ ∧ A.prefixIdx q = some p' ∧
          A.KeyInc ρ p' q (A.rawKey p b) ∧ A.firstOwner S p' q (A.rawKey p b).1 = some ω'.1) ↔
        U.Inc ρ q b ∧ A.ownerG S q b = some ⟨p, ω⟩
      rw [A.ownerG_eq_some_iff]
      constructor
      · rintro ⟨p', ω', heq, h1, h2, h3⟩
        cases heq
        exact ⟨(A.keyInc_iff ρ h1 b).mp h2, h1, h3⟩
      · rintro ⟨hi, h1, h3⟩
        exact ⟨p, ω, rfl, h1, (A.keyInc_iff ρ h1 b).mpr hi, h3⟩
  · rintro q g (_ | ⟨κ, hκ⟩) hs
    · exact hs.elim
    · obtain ⟨p, ω, rfl, hp, hki, hfo⟩ := hs
      obtain ⟨fp, hfp⟩ := A.prefix_fullPath hp
      have hel : A.Eligible p q κ.1 ω.1 :=
        of_decide_eq_true (List.find?_some (p := fun ω => decide (A.Eligible p q κ.1 ω)) hfo)
      change (some ⟨p, ω⟩ : A.Grp S) ∈ (match A.prefixIdx q with
        | none => ∅
        | some p => (Finset.univ.filter fun ω : A.Smp S p => A.RouteOK ρ p q ω.1).image
            fun ω => (some ⟨p, ω⟩ : A.Grp S))
      rw [hp]
      refine Finset.mem_image.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      refine ⟨hel.1, ?_, ?_⟩
      · intro i l hl
        have hi : i ∉ A.erased p := by
          intro he
          have := A.erased_sub_priv hp hfp he
          simp [privSet, hl] at this
        exact hel.2.1 i l (hki.2.2.1 i hi l hl)
      · intro d hd
        rw [UnitAct.resolved_split _ κ.1 ω.1 hel.2.1, hki.2.2.2.2.2 d hd, hel.2.2 d hd]


namespace UnitAct

variable {U : UnitSpec} (A : UnitAct U)

/-- A fitting key is fixed by the set of `ω`'s ordinary sites it unresolves. -/
theorem keyFits_eq {ρ : Fin (U.L+1) → ℕ} {p : A.Pre} {ω : Word U.n} {κ : RawKey U}
    (h : A.KeyFits ρ p ω κ) :
    κ = (fun i => if κ.1 i = none ∧ ω i ≠ none then none else ω i,
      fun d => if d.val < A.j then ⟨ρ d % (U.n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩ else 0) := by
  obtain ⟨-, h2, -, h4, h5⟩ := h
  refine Prod.ext (funext fun i => ?_) (funext fun d => ?_)
  · dsimp only
    cases hk : κ.1 i with
    | none =>
      by_cases hw : ω i = none
      · simp [hw]
      · simp [hw]
    | some l => simp [h2 i l hk]
  · dsimp only
    by_cases hd : d.val < A.j
    · simp only [hd, ↓reduceIte]
      apply Fin.ext
      rw [h4 d hd]
      have := (κ.2 d).isLt
      rw [h4 d hd] at this
      simp [Nat.mod_eq_of_lt this]
    · simp only [hd, ↓reduceIte]
      exact h5 d (by omega)

theorem card_keyFits_le (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) (ω : Word U.n) :
    Fintype.card {κ : RawKey U // A.KeyFits ρ p ω κ} ≤ (ordSet ω).card.choose A.wsum := by
  let T : Finset (Finset (Fin U.n)) := (ordSet ω).powersetCard A.wsum
  let f : {κ : RawKey U // A.KeyFits ρ p ω κ} → T := fun κ =>
    ⟨Finset.univ.filter fun i => κ.1.1 i = none ∧ ω i ≠ none, by
      refine Finset.mem_powersetCard.mpr ⟨?_, κ.2.2.2.1⟩
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [ordSet, hi.2]⟩
  have hf : Function.Injective f := by
    intro κ κ' he
    have he' : ∀ i, (κ.1.1 i = none ∧ ω i ≠ none) ↔ (κ'.1.1 i = none ∧ ω i ≠ none) := by
      intro i
      have := congrArg (fun t : T => i ∈ t.1) he
      simpa [f] using this
    apply Subtype.ext
    rw [A.keyFits_eq κ.2, A.keyFits_eq κ'.2]
    refine Prod.ext (funext fun i => ?_) rfl
    dsimp only
    by_cases hc : κ.1.1 i = none ∧ ω i ≠ none
    · have hc' := (he' i).mp hc
      simp only [hc, hc']
    · have hc' : ¬(κ'.1.1 i = none ∧ ω i ≠ none) := fun h => hc ((he' i).mpr h)
      simp only [hc, hc', ↓reduceIte]
  calc Fintype.card {κ : RawKey U // A.KeyFits ρ p ω κ} ≤ Fintype.card T :=
        Fintype.card_le_of_injective f hf
    _ = _ := by rw [Fintype.card_coe, Finset.card_powersetCard]

end UnitAct

theorem UnitAct.unitSys_keys_le_done : type_of% @UnitAct.unitSys_keys_le := by
  intro U A ρ S hshape p ω hω
  have hc := A.card_keyFits_le ρ p ω
  rw [((hshape p ω hω).2 : (ordSet ω).card = _)] at hc
  have : (A.unitSys ρ S).keys (some ⟨p, ⟨ω, List.mem_toFinset.mpr hω⟩⟩ : A.Grp S) =
      Fintype.card {κ : RawKey U // A.KeyFits ρ p ω κ} + 1 := by
    unfold MixSys.keys
    convert Fintype.card_option (α := {κ : RawKey U // A.KeyFits ρ p ω κ})
    rfl
  rw [this]
  omega

end
end APSPResearch.Mix

#print axioms APSPResearch.Mix.UnitSpec.catalog_length_le_done
#print axioms APSPResearch.Mix.UnitAct.unitSys_correct_done
#print axioms APSPResearch.Mix.UnitAct.unitSys_keys_le_done

end

/-! ### merged from `FrontierH2_MixLocal_Proofs2` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The table volume of a local unit system (corrected statement)

`UnitAct.unitSys_volume_le` is false as stated: `unitSys_volume_le_false` refutes it
(the junk group's key is not absorbed when every copy count equals `Cmax`).
`UnitAct.unitSys_volume_le_fixed` proves the corrected bound: `+ 1` on the right, and the
hypothesis `wsum ≤ pout` replaced by `∀ d, ρ d ≤ shellSize d`.
-/

namespace APSPResearch.Mix

open APSP.PriceCertificate
open scoped BigOperators
open Classical

noncomputable section

/-- Words with exactly the private set `X`. -/
theorem fiber_card_le {n : ℕ} (X : Finset (Fin n)) :
    (Finset.univ.filter fun γ : Word n => ∀ i, γ i = none ↔ i ∈ X).card ≤ 4^(n - X.card) := by
  let f : Word n → ({i // i ∉ X} → Bool × Bool) := fun γ i => (γ i.1).getD (false, false)
  have hinj : Set.InjOn f (Finset.univ.filter fun γ : Word n => ∀ i, γ i = none ↔ i ∈ X) := by
    intro γ hγ γ' hγ' he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hγ hγ'
    funext i
    by_cases hi : i ∈ X
    · rw [(hγ i).mpr hi, (hγ' i).mpr hi]
    · have h1 := congrFun he ⟨i, hi⟩
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (fun h => hi ((hγ i).mp h))
      obtain ⟨a', ha'⟩ := Option.ne_none_iff_exists'.mp (fun h => hi ((hγ' i).mp h))
      simp only [f, ha, ha', Option.getD_some] at h1
      rw [ha, ha', h1]
  calc _ ≤ (Finset.univ : Finset ({i // i ∉ X} → Bool × Bool)).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    _ = 4^(n - X.card) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
          Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]

/-- Words private on `E` with exactly `k` further private sites. -/
theorem outside_card_le {n : ℕ} (E : Finset (Fin n)) (k : ℕ) :
    (Finset.univ.filter fun γ : Word n => (∀ i ∈ E, γ i = none) ∧
      (Finset.univ.filter fun i => i ∉ E ∧ γ i = none).card = k).card ≤
      (n - E.card).choose k * 4^(n - E.card - k) := by
  have hsub : (Finset.univ.filter fun γ : Word n => (∀ i ∈ E, γ i = none) ∧
      (Finset.univ.filter fun i => i ∉ E ∧ γ i = none).card = k) ⊆
      (Eᶜ.powersetCard k).biUnion fun T =>
        Finset.univ.filter fun γ : Word n => ∀ i, γ i = none ↔ i ∈ E ∪ T := by
    intro γ hγ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨Finset.univ.filter fun i => i ∉ E ∧ γ i = none, ⟨?_, hγ.2⟩, ?_⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_compl.mpr hi.1
    · intro i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; by_cases hi : i ∈ E
        · exact Or.inl hi
        · exact Or.inr ⟨hi, h⟩
      · rintro (h | h)
        · exact hγ.1 i h
        · exact h.2
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  have hT : ∀ T ∈ Eᶜ.powersetCard k, (Finset.univ.filter fun γ : Word n =>
      ∀ i, γ i = none ↔ i ∈ E ∪ T).card ≤ 4^(n - E.card - k) := by
    intro T hT
    obtain ⟨hTs, hTc⟩ := Finset.mem_powersetCard.mp hT
    refine (fiber_card_le _).trans_eq ?_
    rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right hTs
      disjoint_compl_right), hTc, Nat.sub_add_eq]
  refine (Finset.sum_le_sum hT).trans_eq ?_
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
    smul_eq_mul]

/-- Telescoping the cumulative sizes. -/
theorem sum_range_steps (f : ℕ → ℕ) (hf : Monotone f) (j : ℕ) :
    ∀ m, ∑ d ∈ Finset.range m, (if j ≤ d then f (d+1) - f d else 0) = f m - f j := by
  intro m
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have := hf (Nat.zero_le j); omega
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 := hf (show m ≤ m+1 by omega)
    split_ifs with h
    · have := hf h; omega
    · have := hf (show m+1 ≤ j by omega); omega

namespace UnitSpec

variable (U : UnitSpec)

theorem sum_shellSize (j : ℕ) (hj : j ≤ U.L) :
    ∑ d : Fin (U.L+1), (if j ≤ d.val then U.shellSize d else 0) = U.h - U.sizes j := by
  rw [Fin.sum_univ_castSucc]
  have hlast : (if j ≤ (Fin.last U.L).val then U.shellSize (Fin.last U.L) else 0) =
      U.h - U.sizes U.L := by
    simp [shellSize, hj]
  have hcast : ∑ d : Fin U.L, (if j ≤ (Fin.castSucc d).val then U.shellSize (Fin.castSucc d)
      else 0) = ∑ d ∈ Finset.range U.L, (if j ≤ d then U.sizes (d+1) - U.sizes d else 0) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro d _
    simp [shellSize, d.isLt]
  rw [hlast, hcast, sum_range_steps _ U.hmono]
  have := U.hmono hj
  have := U.hsize
  omega

theorem shellSize_le (d : Fin (U.L+1)) : U.shellSize d ≤ U.n := by
  unfold shellSize
  have := U.hh
  have := U.hsize
  split_ifs with hd
  · have := U.hmono (show d.val+1 ≤ U.L by omega); omega
  · omega

end UnitSpec

namespace UnitAct

variable {U : UnitSpec} (A : UnitAct U)

theorem erased_card (p : A.Pre) : (A.erased p).card = U.sizes A.j :=
  ((U.catalog_spec A.j ((U.hmono A.hj).trans U.hsize)).2 _ (List.get_mem _ _)).1

theorem keys_some (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) (p : A.Pre) (ω : A.Smp S p) :
    (A.unitSys ρ S).keys (some ⟨p, ω⟩ : A.Grp S) =
      Fintype.card {κ : RawKey U // A.KeyFits ρ p ω.1 κ} + 1 := by
  unfold MixSys.keys
  convert Fintype.card_option (α := {κ : RawKey U // A.KeyFits ρ p ω.1 κ})
  rfl

theorem keys_none (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) :
    (A.unitSys ρ S).keys (none : A.Grp S) = 1 := by
  unfold MixSys.keys
  convert Fintype.card_option (α := {κ : RawKey U // False})
  · rfl
  · simp

theorem wsum_eq : A.wsum = ∑ d : Fin (U.L+1), (if A.j ≤ d.val then A.w d else 0) := by
  unfold wsum
  apply Finset.sum_congr rfl
  intro d _
  split_ifs with h
  · rfl
  · exact A.hw d (by omega)

/-- Every shaped sampled word has a fitting key. -/
theorem exists_keyFits (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) (hshape : A.Shaped ρ S)
    (hρ : ∀ d, ρ d ≤ U.shellSize d) (p : A.Pre) (ω : Word U.n) (hω : ω ∈ S p) :
    ∃ κ, A.KeyFits ρ p ω κ := by
  obtain ⟨hE, hord⟩ := hshape p ω hω
  have hle : A.wsum ≤ (ordSet ω).card := by
    rw [hord, A.wsum_eq]
    refine le_add_left (Finset.sum_le_sum fun d _ => ?_)
    split_ifs <;> omega
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hle
  refine ⟨(fun i => if i ∈ T then none else ω i,
    fun d => if d.val < A.j then ⟨ρ d, Nat.lt_succ_of_le ((hρ d).trans (U.shellSize_le d))⟩
      else 0), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := hE i hi
    simp [this]
  · intro i l hl
    dsimp only at hl
    split_ifs at hl
    exact hl
  · show _ = A.wsum
    rw [← hTc]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      by_contra hi
      simp only [hi, ↓reduceIte] at h1
      exact h2 h1
    · intro hi
      have := hT hi
      simp only [ordSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
      simp [hi, this]
  · intro d hd
    simp [hd]
  · intro d hd
    simp [show ¬ d.val < A.j by omega]

/-- A fitting key of a shaped word has `pout` private sites outside the erased mask. -/
theorem keyFits_outside (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) (hshape : A.Shaped ρ S)
    (hρ : ∀ d, ρ d ≤ U.shellSize d) (p : A.Pre) (ω : Word U.n) (hω : ω ∈ S p)
    {κ : RawKey U} (h : A.KeyFits ρ p ω κ) :
    (Finset.univ.filter fun i => i ∉ A.erased p ∧ κ.1 i = none).card = A.pout ρ := by
  obtain ⟨hE, hord⟩ := hshape p ω hω
  obtain ⟨h1, h2, h3, -, -⟩ := h
  let E := A.erased p
  let Nκ := Finset.univ.filter fun i => κ.1 i = none
  let Nω := Finset.univ.filter fun i => ω i = none
  let T := Finset.univ.filter fun i => κ.1 i = none ∧ ω i ≠ none
  have hsplit : Nκ = Nω ∪ T := by
    ext i
    simp only [Nκ, Nω, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hk; by_cases hw : ω i = none
      · exact Or.inl hw
      · exact Or.inr ⟨hk, hw⟩
    · rintro (hw | ⟨hk, -⟩)
      · cases hk : κ.1 i with
        | none => rfl
        | some l => rw [h2 i l hk] at hw; exact absurd hw (by simp)
      · exact hk
  have hdisj : Disjoint Nω T := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Nω, T, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    exact hi'.2 hi
  have hNκ : Nκ.card = Nω.card + A.wsum := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    exact congrArg _ h3
  have hNω : Nω.card + (ordSet ω).card = U.n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin U.n)))
      (fun i => ω i = none)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hEsub : E ⊆ Nκ := by
    intro i hi
    simp only [Nκ, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (h1 i hi).1
  have hset : (Finset.univ.filter fun i => i ∉ A.erased p ∧ κ.1 i = none) = Nκ \ E := by
    ext i
    simp only [Nκ, E, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hordE : (ordSet ω).card ≤ U.n - U.sizes A.j := by
    have hsub : ordSet ω ⊆ Eᶜ := by
      intro i hi
      simp only [ordSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_compl.mpr fun he => hi (hE i he)
    have := Finset.card_le_card hsub
    rwa [Finset.card_compl, Fintype.card_fin, A.erased_card p] at this
  let R := ∑ d : Fin (U.L+1), (if A.j ≤ d.val then ρ d else 0)
  have hsumRW : (∑ d : Fin (U.L+1), if A.j ≤ d.val then ρ d + A.w d else 0) = R + A.wsum := by
    rw [A.wsum_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    split_ifs <;> simp
  have hpout : A.pout ρ + R = U.h - U.sizes A.j := by
    rw [← U.sum_shellSize A.j A.hj]
    unfold pout
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    split_ifs
    · have := hρ d; omega
    · rfl
  rw [hset, Finset.card_sdiff_of_subset hEsub, hNκ, A.erased_card p]
  rw [hsumRW] at hord
  have := U.hh
  omega

/-- (corrected `unitSys_volume_le`) -/
theorem unitSys_volume_le_fixed (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) (hshape : A.Shaped ρ S)
    (hρ : ∀ d, ρ d ≤ U.shellSize d) (Cmax : ℕ) (hcopy : ∀ p κ, A.copyCount ρ S p κ ≤ Cmax) :
    (∑ g : A.Grp S, (A.unitSys ρ S).keys g) ≤
      2 * (U.catalog A.j).length *
        (((U.n-U.sizes A.j).choose (A.pout ρ)) * 4^(U.n-U.sizes A.j-A.pout ρ)) * Cmax + 1 := by
  set out := ((U.n-U.sizes A.j).choose (A.pout ρ)) * 4^(U.n-U.sizes A.j-A.pout ρ) with hout
  have hKp : ∀ p : A.Pre, (Finset.univ.filter fun κ : RawKey U =>
      ∃ ω ∈ S p, A.KeyFits ρ p ω κ).card ≤ out := by
    intro p
    have hb := outside_card_le (A.erased p) (A.pout ρ)
    rw [A.erased_card p] at hb
    refine le_trans (Finset.card_le_card_of_injOn (fun κ : RawKey U => κ.1) ?_ ?_) hb
    · intro κ hκ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hκ
      obtain ⟨ω, hω, hf⟩ := hκ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨fun i hi => (hf.1 i hi).1, A.keyFits_outside ρ S hshape hρ p ω hω hf⟩
    · intro κ hκ κ' hκ' he
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hκ hκ'
      obtain ⟨ω, -, hf⟩ := hκ
      obtain ⟨ω', -, hf'⟩ := hκ'
      have e1 := congrArg Prod.snd (A.keyFits_eq hf)
      have e2 := congrArg Prod.snd (A.keyFits_eq hf')
      exact Prod.ext he (e1.trans e2.symm)
  have hcs : ∀ p : A.Pre, ∑ κ : RawKey U, A.copyCount ρ S p κ ≤ out * Cmax := by
    intro p
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun κ : RawKey U =>
      ∃ ω ∈ S p, A.KeyFits ρ p ω κ))]
    · refine (Finset.sum_le_card_nsmul _ _ Cmax fun κ _ => hcopy p κ).trans ?_
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hKp p)
    · intro κ _ hκ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and] at hκ
      unfold copyCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ω hω
      exact hκ ω (List.mem_toFinset.mp hω)
  have hF : ∀ p : A.Pre, ∑ ω : A.Smp S p, Fintype.card {κ : RawKey U // A.KeyFits ρ p ω.1 κ} =
      ∑ κ : RawKey U, A.copyCount ρ S p κ := by
    intro p
    unfold copyCount
    simp only [Fintype.card_subtype, Finset.card_filter]
    rw [Finset.sum_coe_sort (S p).toFinset
      (fun ω => ∑ κ : RawKey U, if A.KeyFits ρ p ω κ then 1 else 0), Finset.sum_comm]
  have hone : ∀ (p : A.Pre) (ω : A.Smp S p),
      1 ≤ Fintype.card {κ : RawKey U // A.KeyFits ρ p ω.1 κ} := by
    intro p ω
    obtain ⟨κ, hκ⟩ := A.exists_keyFits ρ S hshape hρ p ω.1 (List.mem_toFinset.mp ω.2)
    exact Fintype.card_pos_iff.mpr ⟨⟨κ, hκ⟩⟩
  let kf : A.Grp S → ℕ := fun g => (A.unitSys ρ S).keys g
  show ∑ g, kf g ≤ _
  rw [Fintype.sum_option, Fintype.sum_sigma]
  have hnone : kf none = 1 := A.keys_none ρ S
  rw [hnone]
  calc 1 + ∑ p : A.Pre, ∑ ω : A.Smp S p, kf (some ⟨p, ω⟩)
      ≤ 1 + ∑ p : A.Pre, ∑ ω : A.Smp S p, 2 * Fintype.card {κ : RawKey U // A.KeyFits ρ p ω.1 κ} := by
        gcongr with p _ ω _
        show (A.unitSys ρ S).keys (some ⟨p, ω⟩ : A.Grp S) ≤ _
        rw [A.keys_some]
        have := hone p ω
        omega
    _ = 1 + ∑ p : A.Pre, 2 * ∑ κ : RawKey U, A.copyCount ρ S p κ := by
        congr 1
        apply Finset.sum_congr rfl
        intro p _
        rw [← Finset.mul_sum, hF]
    _ ≤ 1 + ∑ _p : A.Pre, 2 * (out * Cmax) := by
        gcongr with p _
        exact hcs p
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

/-- Lower bound: every sampled word is a group with at least two keys. -/
theorem keys_sum_ge (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) (hshape : A.Shaped ρ S)
    (hρ : ∀ d, ρ d ≤ U.shellSize d) :
    1 + 2 * ∑ p : A.Pre, (S p).toFinset.card ≤ ∑ g : A.Grp S, (A.unitSys ρ S).keys g := by
  let kf : A.Grp S → ℕ := fun g => (A.unitSys ρ S).keys g
  show _ ≤ ∑ g, kf g
  rw [Fintype.sum_option, Fintype.sum_sigma]
  have hnone : kf none = 1 := A.keys_none ρ S
  rw [hnone, Finset.mul_sum]
  gcongr with p _
  have : (S p).toFinset.card = ∑ _ω : A.Smp S p, 1 := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_coe]
  rw [this, Finset.mul_sum]
  gcongr with ω _
  show 2 * 1 ≤ (A.unitSys ρ S).keys (some ⟨p, ω⟩ : A.Grp S)
  rw [A.keys_some]
  obtain ⟨κ, hκ⟩ := A.exists_keyFits ρ S hshape hρ p ω.1 (List.mem_toFinset.mp ω.2)
  have := Fintype.card_pos_iff.mpr ⟨(⟨κ, hκ⟩ : {κ : RawKey U // A.KeyFits ρ p ω.1 κ})⟩
  omega

end UnitAct


/-! ## Counterexample to the stated `unitSys_volume_le`

One site, `h = 1`, no levels (`L = 0`), depth `j = 0`, `w = 0`, `ρ = 0`, and the sample of the
single prefix is the all-private word. Then `pout = 1`, the right side is
`2 · 1 · (C(1,1)·4^0) · 1 = 2`, while the groups are the junk group (1 key) and the sampled word
(the junk key plus its one fitting key), so the left side is `3`. -/

def cexU : UnitSpec where
  n := 1
  h := 1
  L := 0
  sizes _ := 0
  hzero := rfl
  hmono _ _ _ := le_rfl
  hsize := Nat.zero_le _
  hh := le_rfl

def cexA : UnitAct cexU where
  j := 0
  hj := le_rfl
  w _ := 0
  hw _ _ := rfl

def cexS : cexA.Sample := fun _ => [fun _ => none]

/-- The original (commit a8764c6) statement of `unitSys_volume_le` is false. -/
theorem unitSys_volume_le_false : ¬ (∀ {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ)
    (S : A.Sample), A.Shaped ρ S → A.wsum ≤ A.pout ρ → ∀ (Cmax : ℕ),
    (∀ p κ, A.copyCount ρ S p κ ≤ Cmax) →
    (∑ g : A.Grp S, (A.unitSys ρ S).keys g) ≤
      2 * (U.catalog A.j).length *
        (((U.n-U.sizes A.j).choose (A.pout ρ)) * 4^(U.n-U.sizes A.j-A.pout ρ)) * Cmax) := by
  intro H
  have hshape : cexA.Shaped (fun _ => 0) cexS := by
    intro p ω hω
    simp only [cexS, List.mem_singleton] at hω
    subst hω
    refine ⟨fun _ _ => rfl, ?_⟩
    have h0 : (ordSet (fun _ : Fin cexU.n => (none : Ltr))).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ h => h rfl)
    rw [h0]
    simp [cexU, cexA]
  have hlen : (cexU.catalog cexA.j).length = 1 := rfl
  have hpout : cexA.pout (fun _ => 0) = 1 := by
    simp [UnitAct.pout, UnitSpec.shellSize, cexU, cexA]
    rfl
  have hcopy : ∀ p κ, cexA.copyCount (fun _ => 0) cexS p κ ≤ 1 := by
    intro p κ
    unfold UnitAct.copyCount
    refine (Finset.card_filter_le _ _).trans ?_
    simp [cexS]
  have hup := H cexA (fun _ => 0) cexS hshape (by simp [UnitAct.wsum, cexA]) 1 hcopy
  have hlow := cexA.keys_sum_ge (fun _ => 0) cexS hshape (fun _ => Nat.zero_le _)
  have hrhs : 2 * (cexU.catalog cexA.j).length *
      (((cexU.n - cexU.sizes cexA.j).choose (cexA.pout fun _ => 0)) *
        4 ^ (cexU.n - cexU.sizes cexA.j - cexA.pout fun _ => 0)) * 1 = 2 := by
    rw [hlen, hpout]; rfl
  rw [hrhs] at hup
  have hS : ∑ p : cexA.Pre, (cexS p).toFinset.card = 1 := by
    have : Fintype.card cexA.Pre = 1 := by
      simp only [UnitAct.Pre, Fintype.card_fin]; exact hlen
    simp [cexS, this]
  rw [hS] at hlow
  omega

theorem UnitAct.unitSys_volume_le_done : type_of% @UnitAct.unitSys_volume_le :=
  @UnitAct.unitSys_volume_le_fixed

end
end APSPResearch.Mix

#print axioms APSPResearch.Mix.UnitAct.unitSys_volume_le_fixed
#print axioms APSPResearch.Mix.unitSys_volume_le_false
#print axioms APSPResearch.Mix.UnitAct.unitSys_volume_le_done

end

/-! ### merged from `FrontierH2_Mix_Balance` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The partition-balancing lemma of `FrontierH2_Mix`

`balancedPartitions_exists` is **false as stated** at `N = 0`, `F ≥ 2`: the bound
`parts.length ≤ 0^(F-1) = 0` forces an empty family, but the empty query (`m = 0`) still needs a
balanced partition (`balancedPartitions_exists_false`).

The corrected statement adds `0 < N` (`balancedPartitions_exists_of_pos`); equivalently the bound
`max 1 N ^ (F-1)` holds for every `N` (`balancedPartitions_exists_max`).

The family is **explicit and computable**: `balFam F (List.finRange N)` (recursive cyclic-window
splitting). For a part `l` (a duplicate-free list) of length `n`, the window side of start
`s < max 1 n` is `(l.rotate s).take ⌊n⌊F/2⌋/F⌋` and gets units `< ⌊F/2⌋`; the rest gets the
others. The facts are `balFam_length_le`, `balFam_sizes` and `balFam_balanced`.
-/

namespace APSPResearch.Mix

open scoped BigOperators

section Window

variable {α : Type*}

theorem countP_take_rotate (p : α → Bool) (l : List α) (hn : 0 < l.length) (s : ℕ) :
    ∀ w, w ≤ l.length → ((l.rotate s).take w).countP p =
      ∑ j ∈ Finset.range w, if p (l[(s + j) % l.length]'(Nat.mod_lt _ hn)) then 1 else 0 := by
  intro w
  induction w with
  | zero => intro _; simp
  | succ w ih =>
    intro hw
    have hw' : w < (l.rotate s).length := by rw [List.length_rotate]; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hw', Option.toList_some, List.countP_append,
      ih (by omega), Finset.sum_range_succ, List.getElem_rotate]
    simp only [Nat.add_comm w s, List.countP_cons, List.countP_nil, Nat.zero_add]

theorem sum_range_shift (n : ℕ) (H : ℕ → ℕ) (hH : ∀ i, H (i % n) = H i) (j : ℕ) :
    ∑ s ∈ Finset.range n, H (s + j) = ∑ s ∈ Finset.range n, H s := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ (fun s => H (s + j)) n
    have h2 := Finset.sum_range_succ' (fun s => H (s + j)) n
    have h3 : H (n + j) = H (0 + j) := by rw [← hH (n+j), ← hH (0+j)]; simp
    have h4 : ∑ s ∈ Finset.range n, H (s + (j+1)) = ∑ s ∈ Finset.range n, H (s + 1 + j) :=
      Finset.sum_congr rfl fun s _ => by rw [Nat.add_right_comm, Nat.add_assoc]
    omega

theorem ivt_step (c : ℕ → ℕ) (hc : ∀ s, c (s+1) ≤ c s + 1 ∧ c s ≤ c (s+1) + 1) (t i : ℕ) :
    ∀ d, (c i ≤ t ∧ t ≤ c (i+d)) ∨ (t ≤ c i ∧ c (i+d) ≤ t) → ∃ s, i ≤ s ∧ s ≤ i+d ∧ c s = t := by
  intro d
  induction d with
  | zero => intro h; simp only [Nat.add_zero] at h; exact ⟨i, le_rfl, le_rfl, by omega⟩
  | succ d ih =>
    intro h
    have := hc (i+d)
    by_cases h' : (c i ≤ t ∧ t ≤ c (i+d)) ∨ (t ≤ c i ∧ c (i+d) ≤ t)
    · obtain ⟨s, h1, h2, h3⟩ := ih h'
      exact ⟨s, h1, by omega, h3⟩
    · exact ⟨i+(d+1), by omega, le_rfl, by rw [← Nat.add_assoc] at h ⊢; omega⟩

theorem window_arith_lo (n k a F : ℕ) (hF : 0 < F) (hk : k ≤ n) (ht : 1 ≤ k * a / F) :
    n * (k * a / F - 1) < k * (n * a / F) := by
  have e1 := Nat.div_add_mod (n*a) F
  have e2 := Nat.div_add_mod (k*a) F
  have r1 := Nat.mod_lt (n*a) hF
  have r2 := Nat.mod_lt (k*a) hF
  set w := n * a / F
  set t := k * a / F
  set q1 := n*a % F
  set q2 := k*a % F
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp [t] at ht
    · exact h
  have hsub : n * (t - 1) + n = n * t := by
    rw [← Nat.mul_succ]; congr 1; omega
  -- F*(n*t) = n*(k*a) - n*q2 and F*(k*w) = k*(n*a) - k*q1
  have key : F * (n * t) < F * (k * w + n) := by
    have a1 : F * (n * t) + n * q2 = n * (k * a) := by rw [← e2]; ring
    have a2 : F * (k * w) + k * q1 = k * (n * a) := by rw [← e1]; ring
    have a3 : k * q1 < k * F := Nat.mul_lt_mul_of_pos_left r1 hk1
    have a4 : k * F ≤ n * F := Nat.mul_le_mul_right F hk
    nlinarith
  have := Nat.lt_of_mul_lt_mul_left key
  omega

theorem window_arith_hi (n k a F : ℕ) (hF : 0 < F) (hn : 0 < n) :
    k * (n * a / F) < n * (k * a / F + 1) := by
  have e1 := Nat.div_add_mod (n*a) F
  have e2 := Nat.div_add_mod (k*a) F
  have r2 := Nat.mod_lt (k*a) hF
  set w := n * a / F
  set t := k * a / F
  set q1 := n*a % F
  set q2 := k*a % F
  have key : F * (k * w) < F * (n * (t + 1)) := by
    have a1 : F * (n * (t+1)) + n * q2 = n * (k * a) + n * F := by rw [← e2]; ring
    have a2 : F * (k * w) + k * q1 = k * (n * a) := by rw [← e1]; ring
    have a3 : n * q2 < n * F := Nat.mul_lt_mul_of_pos_left r2 hn
    nlinarith
  exact Nat.lt_of_mul_lt_mul_left key

/-- **Discrete intermediate value.** Some cyclic window of length `⌊n a/F⌋` of a list of length
`n` holds exactly `⌊k a/F⌋` of its `k` elements satisfying `p`. -/
theorem window_exists (p : α → Bool) (l : List α) (a F : ℕ) (haF : a ≤ F) (hF : 0 < F) :
    ∃ s < max 1 l.length,
      ((l.rotate s).take (l.length * a / F)).countP p = l.countP p * a / F := by
  rcases Nat.eq_zero_or_pos l.length with hn | hn
  · have : l = [] := List.length_eq_zero_iff.mp hn
    subst this; exact ⟨0, by simp, by simp⟩
  set n := l.length with hn_def
  set w := n * a / F with hw_def
  set k := l.countP p with hk_def
  set t := k * a / F with ht_def
  have hwn : w ≤ n := Nat.div_le_of_le_mul (by rw [Nat.mul_comm n a]; exact Nat.mul_le_mul_right n haF)
  have hkn : k ≤ n := List.countP_le_length
  let G : ℕ → ℕ := fun i => if p (l[i % n]'(Nat.mod_lt _ hn)) then 1 else 0
  have hGper : ∀ i, G (i % n) = G i := by intro i; simp only [G, Nat.mod_mod]
  have hG1 : ∀ i, G i ≤ 1 := by intro i; simp only [G]; split_ifs <;> omega
  let c : ℕ → ℕ := fun s => ((l.rotate s).take w).countP p
  have hc : ∀ s, c s = ∑ j ∈ Finset.range w, G (s + j) := fun s =>
    countP_take_rotate p l hn s w hwn
  have hk : k = ∑ i ∈ Finset.range n, G i := by
    have := countP_take_rotate p l hn 0 n le_rfl
    simp only [List.rotate_zero, Nat.zero_add] at this
    rw [hk_def, ← this, hn_def, List.take_length]
  have hsum : ∑ s ∈ Finset.range n, c s = w * k := by
    simp only [hc]
    rw [Finset.sum_comm]
    have : ∀ j ∈ Finset.range w, ∑ s ∈ Finset.range n, G (s + j) = k := fun j _ => by
      rw [sum_range_shift n G hGper j, hk]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hstep : ∀ s, c (s+1) ≤ c s + 1 ∧ c s ≤ c (s+1) + 1 := by
    intro s
    have h1 := Finset.sum_range_succ (fun j => G (s + j)) w
    have h2 := Finset.sum_range_succ' (fun j => G (s + j)) w
    have h3 : c (s+1) = ∑ j ∈ Finset.range w, G (s + (j+1)) := by
      rw [hc]; exact Finset.sum_congr rfl fun j _ => by rw [Nat.add_assoc, Nat.add_comm 1 j]
    have h4 := hc s
    have := hG1 s
    have := hG1 (s + w)
    simp only [Nat.add_zero] at h1 h2
    omega
  -- some window has at least `t`
  have hhi : ∃ i < n, t ≤ c i := by
    by_contra hcon
    push Not at hcon
    rcases Nat.eq_zero_or_pos t with ht0 | ht0
    · obtain := hcon 0 hn; omega
    have hle : ∑ s ∈ Finset.range n, c s ≤ ∑ _s ∈ Finset.range n, (t - 1) :=
      Finset.sum_le_sum fun s hs => by have := hcon s (Finset.mem_range.mp hs); omega
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, hsum] at hle
    have := window_arith_lo n k a F hF hkn ht0
    rw [← hw_def, ← ht_def] at this
    rw [Nat.mul_comm w k] at hle
    omega
  have hlo : ∃ j < n, c j ≤ t := by
    by_contra hcon
    push Not at hcon
    have hle : ∑ _s ∈ Finset.range n, (t + 1) ≤ ∑ s ∈ Finset.range n, c s :=
      Finset.sum_le_sum fun s hs => hcon s (Finset.mem_range.mp hs)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, hsum] at hle
    have := window_arith_hi n k a F hF hn
    rw [← hw_def, ← ht_def] at this
    rw [Nat.mul_comm w k] at hle
    omega
  obtain ⟨i, hi, hci⟩ := hhi
  obtain ⟨j, hj, hcj⟩ := hlo
  have hmax : max 1 n = n := by omega
  rcases le_total i j with hij | hij
  · obtain ⟨s, h1, h2, h3⟩ := ivt_step c hstep t i (j - i)
      (Or.inr ⟨hci, by rw [Nat.add_sub_cancel' hij]; exact hcj⟩)
    exact ⟨s, by omega, h3⟩
  · obtain ⟨s, h1, h2, h3⟩ := ivt_step c hstep t j (i - j)
      (Or.inl ⟨hcj, by rw [Nat.add_sub_cancel' hij]; exact hci⟩)
    exact ⟨s, by omega, h3⟩

end Window

section Family

variable {α : Type*} [DecidableEq α]

/-- Join two partitions: the window `W` gets units `< F/2` (from `τ1`), the rest gets units
`≥ F/2` (from `τ2`). -/
def joinPart {F : ℕ} (W : List α) (τ1 : α → Fin (F/2)) (τ2 : α → Fin (F - F/2)) : α → Fin F :=
  fun x => if x ∈ W then ⟨(τ1 x).val, by have := (τ1 x).isLt; omega⟩
    else ⟨F/2 + (τ2 x).val, by have := (τ2 x).isLt; omega⟩

/-- **The explicit partition family** of a part `l` into `F` units: recursive cyclic-window
splitting. Computable. -/
def balFam (F : ℕ) (l : List α) : List (α → Fin F) :=
  if h1 : F ≤ 1 then
    if h0 : F = 0 then [] else [fun _ => ⟨0, by omega⟩]
  else
    (List.range (max 1 l.length)).flatMap fun s =>
      (balFam (F/2) ((l.rotate s).take (l.length*(F/2)/F))).flatMap fun τ1 =>
        (balFam (F - F/2) ((l.rotate s).drop (l.length*(F/2)/F))).map fun τ2 =>
          joinPart ((l.rotate s).take (l.length*(F/2)/F)) τ1 τ2
termination_by F
decreasing_by all_goals omega

theorem balFam_one (l : List α) : balFam 1 l = [fun _ => ⟨0, by omega⟩] := by
  rw [balFam]; simp

theorem balFam_ge_two {F : ℕ} (hF : 2 ≤ F) (l : List α) : balFam F l =
    (List.range (max 1 l.length)).flatMap fun s =>
      (balFam (F/2) ((l.rotate s).take (l.length*(F/2)/F))).flatMap fun τ1 =>
        (balFam (F - F/2) ((l.rotate s).drop (l.length*(F/2)/F))).map fun τ2 =>
          joinPart ((l.rotate s).take (l.length*(F/2)/F)) τ1 τ2 := by
  rw [balFam, dif_neg (by omega)]

theorem propShare_one (m f : ℕ) : propShare m 1 f = m := by
  rw [propShare]; simp

theorem propShare_ge_two {F : ℕ} (hF : 2 ≤ F) (m f : ℕ) : propShare m F f =
    if f < F/2 then propShare (m*(F/2)/F) (F/2) f
    else propShare (m-m*(F/2)/F) (F-F/2) (f-F/2) := by
  rw [propShare, dif_neg (by omega)]

theorem countP_joinPart {F : ℕ} (hF : 2 ≤ F) (l : List α) (hl : l.Nodup) (s w : ℕ)
    (p : α → Bool) (τ1 : α → Fin (F/2)) (τ2 : α → Fin (F - F/2)) (f : Fin F) :
    l.countP (fun x => p x && decide (joinPart ((l.rotate s).take w) τ1 τ2 x = f)) =
      if h : f.val < F/2 then
        ((l.rotate s).take w).countP (fun x => p x && decide (τ1 x = ⟨f.val, h⟩))
      else ((l.rotate s).drop w).countP
        (fun x => p x && decide (τ2 x = ⟨f.val - F/2, by have := f.isLt; omega⟩)) := by
  have hnd : ((l.rotate s).take w ++ (l.rotate s).drop w).Nodup := by
    rw [List.take_append_drop]; exact (List.rotate_perm l s).nodup_iff.mpr hl
  have hdisj : ∀ x ∈ (l.rotate s).drop w, x ∉ (l.rotate s).take w := by
    intro x hx hx'
    exact List.disjoint_of_nodup_append hnd hx' hx
  rw [← (List.rotate_perm l s).countP_eq, ← List.take_append_drop w (l.rotate s),
    List.countP_append]
  simp only [List.take_append_drop]
  split_ifs with h
  · have hz : ∀ x ∈ (l.rotate s).drop w,
        ¬ (p x && decide (joinPart ((l.rotate s).take w) τ1 τ2 x = f)) = true := by
      intro x hx
      simp only [joinPart, if_neg (hdisj x hx), Bool.and_eq_true, decide_eq_true_eq,
        Fin.ext_iff, not_and]
      intro _; omega
    rw [List.countP_eq_zero.mpr hz, Nat.add_zero]
    apply List.countP_congr
    intro x hx
    simp only [joinPart, if_pos hx, Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff]
  · have hz : ∀ x ∈ (l.rotate s).take w,
        ¬ (p x && decide (joinPart ((l.rotate s).take w) τ1 τ2 x = f)) = true := by
      intro x hx
      simp only [joinPart, if_pos hx, Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff, not_and]
      intro _; have := (τ1 x).isLt; omega
    rw [List.countP_eq_zero.mpr hz, Nat.zero_add]
    apply List.countP_congr
    intro x hx
    simp only [joinPart, if_neg (hdisj x hx), Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff]
    exact and_congr_right fun _ => by omega

theorem mem_balFam {F : ℕ} (hF : 2 ≤ F) (l : List α) {s : ℕ} (hs : s < max 1 l.length)
    {τ1 τ2} (h1 : τ1 ∈ balFam (F/2) ((l.rotate s).take (l.length*(F/2)/F)))
    (h2 : τ2 ∈ balFam (F - F/2) ((l.rotate s).drop (l.length*(F/2)/F))) :
    joinPart ((l.rotate s).take (l.length*(F/2)/F)) τ1 τ2 ∈ balFam F l := by
  rw [balFam_ge_two hF, List.mem_flatMap]
  exact ⟨s, List.mem_range.mpr hs, List.mem_flatMap.mpr ⟨τ1, h1, List.mem_map.mpr ⟨τ2, h2, rfl⟩⟩⟩

theorem mem_balFam_iff {F : ℕ} (hF : 2 ≤ F) (l : List α) (τ : α → Fin F) :
    τ ∈ balFam F l ↔ ∃ s < max 1 l.length, ∃ τ1 ∈ balFam (F/2) ((l.rotate s).take (l.length*(F/2)/F)),
      ∃ τ2 ∈ balFam (F - F/2) ((l.rotate s).drop (l.length*(F/2)/F)),
        joinPart ((l.rotate s).take (l.length*(F/2)/F)) τ1 τ2 = τ := by
  rw [balFam_ge_two hF]
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]

omit [DecidableEq α] in
theorem take_rotate_length (l : List α) (s : ℕ) {F : ℕ} (hF : 0 < F) :
    ((l.rotate s).take (l.length*(F/2)/F)).length = l.length*(F/2)/F := by
  rw [List.length_take, List.length_rotate]
  apply min_eq_left
  exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.div_le_self _ _))

omit [DecidableEq α] in
theorem drop_rotate_length (l : List α) (s w : ℕ) :
    ((l.rotate s).drop w).length = l.length - w := by
  rw [List.length_drop, List.length_rotate]

/-- Unit sizes of every member of the family. -/
theorem balFam_sizes (F : ℕ) (hF : 0 < F) : ∀ (l : List α), l.Nodup → ∀ τ ∈ balFam F l,
    ∀ f : Fin F, l.countP (fun x => decide (τ x = f)) = propShare l.length F f.val := by
  induction F using Nat.strong_induction_on with
  | _ F ih =>
  intro l hl τ hτ f
  rcases Nat.lt_or_ge F 2 with hF2 | hF2
  · obtain rfl : F = 1 := by omega
    rw [balFam_one, List.mem_singleton] at hτ
    subst hτ
    rw [propShare_one, ← show l.countP (fun _ => true) = l.length from congrFun List.countP_true l]
    apply List.countP_congr; intro x _; simp [Fin.ext_iff]
  obtain ⟨s, hs, τ1, h1, τ2, h2, rfl⟩ := (mem_balFam_iff hF2 l τ).mp hτ
  have e := countP_joinPart hF2 l hl s (l.length*(F/2)/F) (fun _ => true) τ1 τ2 f
  simp only [Bool.true_and] at e
  rw [e, propShare_ge_two hF2]
  have hr := (List.rotate_perm l s).nodup_iff.mpr hl
  split_ifs with h
  · rw [ih (F/2) (by omega) (by omega) _ (hr.sublist (List.take_sublist _ _)) τ1 h1,
      take_rotate_length l s (by omega)]
  · rw [ih (F - F/2) (by omega) (by omega) _ (hr.sublist (List.drop_sublist _ _)) τ2 h2,
      drop_rotate_length]

/-- Every query is exactly balanced in some member of the family. -/
theorem balFam_balanced (F : ℕ) (hF : 0 < F) : ∀ (l : List α), l.Nodup → ∀ p : α → Bool,
    ∃ τ ∈ balFam F l, ∀ f : Fin F,
      l.countP (fun x => p x && decide (τ x = f)) = propShare (l.countP p) F f.val := by
  induction F using Nat.strong_induction_on with
  | _ F ih =>
  intro l hl p
  rcases Nat.lt_or_ge F 2 with hF2 | hF2
  · obtain rfl : F = 1 := by omega
    refine ⟨_, by rw [balFam_one]; exact List.mem_singleton_self _, fun f => ?_⟩
    rw [propShare_one]
    apply List.countP_congr; intro x _; simp [Fin.ext_iff]
  obtain ⟨s, hs, hwin⟩ := window_exists p l (F/2) F (Nat.div_le_self _ _) (by omega)
  have hr := (List.rotate_perm l s).nodup_iff.mpr hl
  obtain ⟨τ1, h1, hb1⟩ := ih (F/2) (by omega) (by omega) _
    (hr.sublist (List.take_sublist (l.length*(F/2)/F) _)) p
  obtain ⟨τ2, h2, hb2⟩ := ih (F - F/2) (by omega) (by omega) _
    (hr.sublist (List.drop_sublist (l.length*(F/2)/F) _)) p
  refine ⟨_, mem_balFam hF2 l hs h1 h2, fun f => ?_⟩
  rw [countP_joinPart hF2 l hl, propShare_ge_two hF2]
  have hsplit : l.countP p = ((l.rotate s).take (l.length*(F/2)/F)).countP p +
      ((l.rotate s).drop (l.length*(F/2)/F)).countP p := by
    rw [← List.countP_append, List.take_append_drop, (List.rotate_perm l s).countP_eq]
  split_ifs with h
  · rw [hb1, hwin]
  · rw [hb2]; congr 1; omega

/-- Size of the family. -/
theorem balFam_length_le (F : ℕ) (hF : 0 < F) : ∀ (l : List α),
    (balFam F l).length ≤ max 1 l.length ^ (F-1) := by
  induction F using Nat.strong_induction_on with
  | _ F ih =>
  intro l
  rcases Nat.lt_or_ge F 2 with hF2 | hF2
  · obtain rfl : F = 1 := by omega
    simp [balFam_one]
  set M := max 1 l.length
  have hM : 1 ≤ M := le_max_left _ _
  have hbound : ∀ s ∈ List.range M,
      ((balFam (F/2) ((l.rotate s).take (l.length*(F/2)/F))).flatMap fun τ1 =>
        (balFam (F - F/2) ((l.rotate s).drop (l.length*(F/2)/F))).map fun τ2 =>
          joinPart ((l.rotate s).take (l.length*(F/2)/F)) τ1 τ2).length ≤
        M ^ (F/2 - 1) * M ^ (F - F/2 - 1) := by
    intro s _
    rw [List.length_flatMap]
    simp only [List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]
    apply Nat.mul_le_mul
    · refine (ih (F/2) (by omega) (by omega) _).trans (Nat.pow_le_pow_left ?_ _)
      rw [take_rotate_length l s (by omega)]
      exact max_le_max le_rfl
        (Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.div_le_self _ _)))
    · refine (ih (F - F/2) (by omega) (by omega) _).trans (Nat.pow_le_pow_left ?_ _)
      rw [drop_rotate_length]
      exact max_le_max le_rfl (Nat.sub_le _ _)
  rw [balFam_ge_two hF2, List.length_flatMap]
  have := List.sum_le_card_nsmul _ (M ^ (F/2 - 1) * M ^ (F - F/2 - 1)) (by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    exact hbound s hs)
  rw [List.length_map, List.length_range, smul_eq_mul] at this
  refine this.trans (le_of_eq ?_)
  rw [← pow_add, ← pow_succ']
  congr 1; omega

end Family

section Stub

theorem card_filter_univ_eq_countP {N : ℕ} (P : Fin N → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = (List.finRange N).countP (fun x => decide (P x)) := by
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
  congr 1; ext x; simp

/-- **The explicit family on `N` sites** has the three properties, for every `N`. -/
theorem balFam_finRange_spec (N F : ℕ) (hF : 0 < F) :
    ((balFam F (List.finRange N)).length : ℝ) ≤ (max 1 N : ℝ)^(F-1) ∧
      (∀ τ ∈ balFam F (List.finRange N), ∀ f : Fin F,
        (Finset.univ.filter fun i => τ i = f).card = propShare N F f.val) ∧
      ∀ Q : Finset (Fin N), ∃ τ ∈ balFam F (List.finRange N), ∀ f : Fin F,
        (Q.filter fun i => τ i = f).card = propShare Q.card F f.val := by
  refine ⟨?_, fun τ hτ f => ?_, fun Q => ?_⟩
  · have h := balFam_length_le F hF (List.finRange N)
    rw [List.length_finRange] at h
    have : ((max 1 N : ℕ) : ℝ) = max 1 (N : ℝ) := by push_cast; rfl
    rw [← this]; exact_mod_cast h
  · rw [card_filter_univ_eq_countP, balFam_sizes F hF _ (List.nodup_finRange N) τ hτ f,
      List.length_finRange]
  · obtain ⟨τ, hτ, hb⟩ := balFam_balanced F hF (List.finRange N) (List.nodup_finRange N)
      (fun x => decide (x ∈ Q))
    refine ⟨τ, hτ, fun f => ?_⟩
    have e1 : Q.filter (fun i => τ i = f) = Finset.univ.filter (fun i => i ∈ Q ∧ τ i = f) := by
      ext; simp
    have e2 : Q = Finset.univ.filter (fun i => i ∈ Q) := by ext; simp
    rw [e1, card_filter_univ_eq_countP, e2, card_filter_univ_eq_countP, ← hb f]
    apply List.countP_congr; intro x _; simp

/-- The original stub `balancedPartitions_exists` (bound `N^(F-1)`) is false at `N = 0`, `F = 2`,
`m = 0`: the bound forces no partitions, but the empty query needs one. -/
theorem balancedPartitions_exists_false : ¬ ∀ (N F m : ℕ), 0 < F → m ≤ N →
    ∃ parts : List (Fin N → Fin F), (parts.length : ℝ) ≤ (N : ℝ)^(F-1) ∧
      (∀ τ ∈ parts, ∀ f : Fin F,
        (Finset.univ.filter fun i => τ i = f).card = propShare N F f.val) ∧
      ∀ Q : Finset (Fin N), Q.card = m → ∃ τ ∈ parts, ∀ f : Fin F,
        (Q.filter fun i => τ i = f).card = propShare m F f.val := by
  intro h
  obtain ⟨parts, hlen, -, hbal⟩ := h 0 2 0 (by norm_num) le_rfl
  have : parts = [] := by
    norm_num at hlen; exact hlen
  subst this
  obtain ⟨τ, hτ, -⟩ := hbal ∅ rfl
  simp at hτ

/-- **Corrected statement (all `N`)**, closing the stub `balancedPartitions_exists_max` of
`FrontierH2_Mix`: the bound is `max 1 N ^ (F-1)`. -/
theorem balancedPartitions_exists_max_done : type_of% @balancedPartitions_exists_max := by
  intro N F m hF _hm
  obtain ⟨h1, h2, h3⟩ := balFam_finRange_spec N F hF
  exact ⟨_, h1, h2, fun Q hQ => hQ ▸ h3 Q⟩

/-- **Corrected statement (stub form)**: `balancedPartitions_exists` with `0 < N`. The witness
is the explicit `balFam F (List.finRange N)`. -/
theorem balancedPartitions_exists_of_pos (N F m : ℕ) (hN : 0 < N) (hF : 0 < F) (hm : m ≤ N) :
    ∃ parts : List (Fin N → Fin F), (parts.length : ℝ) ≤ (N : ℝ)^(F-1) ∧
      (∀ τ ∈ parts, ∀ f : Fin F,
        (Finset.univ.filter fun i => τ i = f).card = propShare N F f.val) ∧
      ∀ Q : Finset (Fin N), Q.card = m → ∃ τ ∈ parts, ∀ f : Fin F,
        (Q.filter fun i => τ i = f).card = propShare m F f.val := by
  have h1 : (max 1 N : ℝ) = N := max_eq_right (by exact_mod_cast hN)
  simpa [h1] using balancedPartitions_exists_max_done N F m hF hm

end Stub

end APSPResearch.Mix

#print axioms APSPResearch.Mix.balFam_finRange_spec
#print axioms APSPResearch.Mix.balancedPartitions_exists_false
#print axioms APSPResearch.Mix.balancedPartitions_exists_max_done
#print axioms APSPResearch.Mix.balancedPartitions_exists_of_pos

end

/-! ### merged from `FrontierH2_MixLocal_SampleBase` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Base facts for the deterministic sampler of `unitSample_exists`

* `UnitAct.ShapedW`: the routed shape of one word. These are the sampler's candidates.
* `UnitSpec.histLevel_card'`, `UnitSpec.shell_card'`: catalog levels and query shells have
  their catalog sizes. They copy `FrontierH2_Mix_BalanceShell`, so that this file does not
  import `FrontierH2_Mix`.
-/

namespace APSPResearch.Mix

open APSP.PriceCertificate
open scoped BigOperators

namespace UnitSpec

variable (U : UnitSpec)

/-- Every level of a depth-`t` catalog history has its catalog size. -/
theorem histLevel_card' : ∀ t, t ≤ U.L → ∀ fp ∈ U.catalog t, ∀ r ≤ t,
    (histLevel t fp r).card = U.sizes r := by
  intro t
  induction t with
  | zero =>
    intro _ fp hfp r hr
    obtain rfl : r = 0 := by omega
    simp only [catalog, buildNestedMaskCatalog, List.mem_singleton] at hfp
    subst hfp
    simp [histLevel, U.hzero]
  | succ t ih =>
    intro ht fp hfp r hr
    have hsz : U.sizes (t+1) ≤ U.h := (U.hmono ht).trans U.hsize
    rcases Nat.eq_or_lt_of_le hr with rfl | hr'
    · rw [histLevel_top]
      exact ((U.catalog_spec (t+1) hsz).2 fp hfp).1
    have hfp' := hfp
    simp only [catalog, buildNestedMaskCatalog, List.mem_flatMap, List.mem_map] at hfp'
    obtain ⟨parent, hpar, child, -, rfl⟩ := hfp'
    have hlev : histLevel (t+1) (child, parent.1 :: parent.2) r = histLevel t parent r := by
      unfold histLevel
      rw [if_neg (by omega)]
      by_cases hrt : r = t
      · subst hrt; simp
      · rw [if_neg hrt]
        have : t + 1 - 1 - r = (t - 1 - r) + 1 := by omega
        rw [this]; simp
    rw [hlev]
    exact ih (by omega) parent hpar r (by omega)

/-- Shells of a query with `h` private sites and a history have the catalog sizes. -/
theorem shell_card' {q : Word U.n} {fp : Hist U.n} (hq : (privSet q).card = U.h)
    (hfp : U.fullPath q = some fp) (d : Fin (U.L+1)) :
    (U.shell q d).card = U.shellSize d := by
  obtain ⟨hmem, hsub⟩ := U.fullPath_spec hfp
  rw [U.shell_eq hfp]
  unfold shellSize
  split_ifs with hd
  · rw [Finset.card_sdiff_of_subset (U.histLevel_mono U.hsize hmem (Nat.le_succ _) hd),
      U.histLevel_card' U.L le_rfl fp hmem _ hd, U.histLevel_card' U.L le_rfl fp hmem _ (by omega)]
  · rw [histLevel_top, Finset.card_sdiff_of_subset hsub, hq,
      ← U.histLevel_top (t := U.L) fp, U.histLevel_card' U.L le_rfl fp hmem _ le_rfl]

end UnitSpec

namespace UnitAct

variable {U : UnitSpec} (A : UnitAct U)

/-- The routed shape of one owner word of prefix `p` (the condition of `Shaped`). -/
def ShapedW (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) (ω : Word U.n) : Prop :=
  (∀ i ∈ A.erased p, ω i = none) ∧
    (ordSet ω).card = (U.n-U.h) + ∑ d : Fin (U.L+1), if A.j ≤ d.val then ρ d + A.w d else 0

instance (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) (ω : Word U.n) : Decidable (A.ShapedW ρ p ω) := by
  unfold ShapedW; infer_instance

instance (p : A.Pre) (q γ ω : Word U.n) : Decidable (A.Eligible p q γ ω) := by
  unfold Eligible; infer_instance

instance (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) (ω : Word U.n) (κ : RawKey U) :
    Decidable (A.KeyFits ρ p ω κ) := by
  unfold KeyFits; infer_instance

instance (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) (q ω : Word U.n) : Decidable (A.RouteOK ρ p q ω) := by
  unfold RouteOK MixDescends; infer_instance

end UnitAct

instance (U : UnitSpec) (ρ : Fin (U.L+1) → ℕ) (q b : Word U.n) : Decidable (U.Inc ρ q b) := by
  unfold UnitSpec.Inc MixDescends; infer_instance

end APSPResearch.Mix

end

/-! ### merged from `FrontierH2_C5Q_PassFrame` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem frontierH2C5Q_passFrame_proof {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b ctx : ℕ}
    {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    (h : H2QCtxOk ps lim x hp hn source plan b mem live ctx)
    (hSame : ∀ z < ctx+14, mem' z = mem z) (hLive : live ⊆ live') :
    H2QCtxOk ps lim x hp hn source plan b mem' live' ctx := by
  obtain ⟨fr0, stop, hIn, hSum, hStop, hSeg, hSpan, hInit⟩ := h
  have hFree : freeBase x hp fr0 ≤ stop := hIn.2.2.2
  obtain ⟨hL1,hL2,hL3⟩ := h1_layout x hp fr0
  refine ⟨fr0, stop, ?_, ?_, hStop, ?_, ?_, hInit.mono hLive⟩
  · exact h1_stageInput_transport hIn
      (fun z hz _ => hSame z (by omega)) hLive
  · intro q r
    have hlt : hiBase x hp fr0+q.val*runs x hp+r.val < hiBase x hp fr0+slabWidth x hp := by
      have := q.2; have := r.2
      simp only [slabWidth]
      nlinarith [q.2, r.2, Nat.succ_le_of_lt q.2]
    rw [hSame _ (by omega)]
    exact hSum q r
  · intro i hi
    have hi' : i < 14 := by simpa [passContext,slabArgVals,foldedScratchOracleTask] using hi
    rw [hSame (ctx+i) (by omega)]
    exact hSeg i hi
  · exact fun i a b => hLive (hSpan i a b)

theorem frontierH2C5Q_passFrame_done : type_of% @APSPResearch.Frontier.frontierH2C5Q_passFrame :=
  @frontierH2C5Q_passFrame_proof

#print axioms frontierH2C5Q_passFrame_proof

end
end Frontier
end APSPResearch
end

-- ported by pkg/scripts/port.py

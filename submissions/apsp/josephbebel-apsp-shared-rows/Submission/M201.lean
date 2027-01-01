module

public import Submission.M110
public import Submission.M115
public import Submission.M119
public import Submission.M13
public import Submission.M131
public import Submission.M139
public import Submission.M145
public import Submission.M166
public import Submission.M171
public import Submission.M172
public import Submission.M188
public import Submission.M196
public meta import Submission.M3
public import Submission.M72
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-!
# Shared-rows 2.8532298: the core RAM, main-body context and the S5 → S6 state
(`ModSr2LayCoreRamSeg2State`)

* `Sr2lcmCx S L`: the fixed data of one run of the main body `sr2lcmMBody`: the kind `K`, the slack
  `η` (with `hη`), the constant `K0` (from `K.famOK`), the instance, the input memory `μ0`, its
  CSR, the pool map and the tally addresses. Derived: `X.fam`, `X.kc` (kind cells), `X.args` (the
  `16 + m` argument words of the body), `X.lc` (the local slots), `X.cls0 φ`, `X.Good φ`,
  `X.Smax`, and the layout offsets `X.offPH`, `X.offBB φ`, `X.offT2 φ`, `X.offTE φ` (from `TUP`).
* `Sr2lcmS5 X σ φ FEND CLS EEND`: the state after S5 (before S6), with the layout
  `FR = TUP + 4`, `OUT = FR + nd`, `EDG = FEND + 1`, `HB = EEND`.
  `Sr2lcmSt5 X σ := ∃ φ FEND CLS EEND, Sr2lcmS5 X σ φ FEND CLS EEND`.

## The segment lemmas S6–S9 (shapes)

Run data `G : Sr2lcmS2R` (`R I lim dp needC CC needD CD εD TC TD Lb cells`), program
`Sr2lcmS2R.P X G = (X.K.ram X.η X.hη X.hηm).P ++ G.R`, hypotheses `H : Sr2lcmS2Hyp X G`
(`ModSr2LayCoreRamSeg2S6`). Each lemma is
`Ends G.lim (Sr2lcmS2R.P X G) G.dp (segment) σ (time) post`:

| lemma | file | from | segment | time | to |
|---|---|---|---|---|---|
| `sr2lcmSeg6_ends H h5` | `…Seg2S6` | `Sr2lcmS5 X σ φ FEND CLS EEND` | `sr2lcmMS6 G.I X.K.m L.np X.K0` | `sr2lcmS2T6 G.TC X.N = TC + 14·(log2 N + 1) + 50` | `∃ ξ PH, Sr2lcmS6 X G σ' φ ξ FEND CLS PH` |
| `sr2lcmSeg7_ends H h6` | `…Seg2S78` | `Sr2lcmS6 …` | `sr2lcmMS7 G.I X.K.m` | `G.TD + 25` | `Sr2lcmS7 X G σ' φ ξ CLS PH` |
| `sr2lcmSeg8_ends H h7` | `…Seg2S78` | `Sr2lcmS7 …` | `sr2lcmMS8 G.I X.K.m` | `Ttu N es + m + 30` | `∃ TUP2 TEND, Sr2lcmS8 X G σ' φ ξ TUP2 TEND` |
| `sr2lcmSeg9_ends H h8` | `…Seg2S9` | `Sr2lcmS8 …` | `sr2lcmMS9 G.I X.K.m` | `sr2lcmS2T9 G.Lb = 16·(1 + 16·Lb) + 17` | `Sr2lcmPost X.K X.η X.N X.es X.inst X.csr X.π X.BUCKETS X.TUP G.cells G.lim.word (σ'.loc 0) σ'.mem` |
| `sr2lcmSeg69_ends H h5` | `…Seg2S9` | `Sr2lcmSt5 X σ` | `S6 ;; S7 ;; S8 ;; S9` | `sr2lcmS2T69 X G` (the sum) | the `Sr2lcmPost` above |
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The fixed data of one run of the main body. -/
structure Sr2lcmCx (S : Sr2NodeSpec) (L : Sr2LaySpec) where
  K : Sr2lcKindData S L
  η : ℚ
  hη : 0 < η
  K0 : ℕ
  N : ℕ
  es : List ℕ
  numR : ℕ
  numI : ℕ
  numJ : ℕ
  w : ℕ
  nP : ℕ
  inst : SrListInst numR numI numJ w
  μ0 : ℕ → ℤ
  csr : SrListCsr inst μ0
  π : Fin numJ → Fin nP
  POOL : ℕ
  SLOTS : ℕ
  BUCKETS : ℕ
  TUP : ℕ
  /-- The slack is at most the kind's `ηmax` (the kind procedures exist there). -/
  hηm : η ≤ K.ηmax
  /-- The size is past the kind procedures' threshold. -/
  hN0 : (K.ram η hη hηm).N0 ≤ N

namespace Sr2lcmCx

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (X : Sr2lcmCx S L)

/-- The frame family of the run. -/
abbrev fam : Sr2lcFam X.numR X.numJ X.w X.nP :=
  X.K.fam X.η X.N X.es X.inst X.π (Sr2lcRd.ofCsr X.csr)

/-- The kind procedures' need. -/
abbrev kneed : Need := (X.K.ram X.η X.hη X.hηm).need [X.N, X.numR, X.numI, X.numJ, 2 ^ X.w]

/-- The kind procedures' cells. -/
abbrev kc : ℕ := X.kneed.cells

/-- The argument words of the main body (`16 + m` of them). -/
abbrev args : List ℤ :=
  [(X.N : ℤ), (X.numR : ℤ), (X.numI : ℤ), (X.numJ : ℤ), ((2 ^ X.w : ℕ) : ℤ)] ++
    sr2stCsrArgs X.csr ++ [(X.nP : ℤ), (X.POOL : ℤ), (X.SLOTS : ℤ), (X.BUCKETS : ℤ), (X.TUP : ℤ)] ++
    X.es.map (fun e : ℕ => (e : ℤ))

/-- The local slots of the body. -/
abbrev lc : Sr2lcmML := ⟨16 + X.K.m⟩

/-- The class list written by `wEdges` (the tuples at zero phases). -/
abbrev cls0 (φ : Fin X.fam.nd → Fin X.fam.rad) : List (ℕ × List ℕ) :=
  (X.fam.tups φ sr2lcξ0).map fun c => (c.pop, c.sig)

/-- A good frame index. -/
abbrev Good (φ : Fin X.fam.nd → Fin X.fam.rad) : Prop := X.fam.pe (sr2lcDigits φ) ≤ X.fam.peB

/-- The signature bound computed by S6. -/
abbrev Smax : ℕ := X.K0 * (Nat.log2 X.N + 1)

/-- Layout bound: `PH ≤ TUP + offPH`. -/
abbrev offPH : ℕ := 4 + X.fam.nd + 2 * X.kc + 1 + X.numR * X.numJ * 2 ^ X.w * 2 ^ X.w

/-- Layout bound: `BB ≤ TUP + offBB φ`. -/
abbrev offBB (φ : Fin X.fam.nd → Fin X.fam.rad) : ℕ := X.offPH + (X.fam.frame φ).nCls

/-- Layout bound: `TUP2 ≤ TUP + offT2 φ`. -/
abbrev offT2 (φ : Fin X.fam.nd → Fin X.fam.rad) : ℕ :=
  X.offBB φ + 1 + 16 * (X.fam.tups φ sr2lcξ0).length

/-- Layout bound: `TEND ≤ TUP + offTE φ`. -/
abbrev offTE (φ : Fin X.fam.nd → Fin X.fam.rad) : ℕ := X.offT2 φ + X.kc

end Sr2lcmCx

/-- **The state after S5** (before S6). Layout: `FR = TUP + 4`, `OUT = FR + nd`, frame in
`[OUT, FEND)`, `EDG = FEND + 1`, edge/class tables in `[EDG, EEND)` with the class table at `CLS`,
histograms at `HB = EEND`. Memory below `TUP` is the input memory `μ0`. -/
structure Sr2lcmS5 {S : Sr2NodeSpec} {L : Sr2LaySpec} (X : Sr2lcmCx S L) (σ : State)
    (φ : Fin X.fam.nd → Fin X.fam.rad) (FEND CLS EEND : ℕ) : Prop where
  good : X.Good φ
  loc : Sr2lcmALoc X.args (16 + X.K.m) σ.loc
  lnd : σ.loc X.lc.nd = (X.fam.nd : ℤ)
  lrad : σ.loc X.lc.rad = (X.fam.rad : ℤ)
  lsi : σ.loc X.lc.si = (X.fam.si : ℤ)
  lnPv : σ.loc X.lc.nPv = (X.fam.nPv : ℤ)
  lFR : σ.loc X.lc.FR = ((X.TUP + 4 : ℕ) : ℤ)
  lOUT : σ.loc X.lc.OUT = ((X.TUP + 4 + X.fam.nd : ℕ) : ℤ)
  lFEND : σ.loc X.lc.FEND = (FEND : ℤ)
  lEDG : σ.loc X.lc.EDG = ((FEND + 1 : ℕ) : ℤ)
  lEEND : σ.loc X.lc.EEND = (EEND : ℤ)
  lCLS : σ.loc X.lc.CLS = (CLS : ℤ)
  lHB : σ.loc X.lc.HB = (EEND : ℤ)
  hFEND : X.TUP + 4 + X.fam.nd ≤ FEND
  hFEND' : FEND ≤ X.TUP + 4 + X.fam.nd + X.kc
  hCLS : FEND + 1 ≤ CLS
  hEEND : CLS ≤ EEND
  hEEND' : EEND ≤ FEND + 1 + X.kc
  dig : Sr2lcDigitsAt σ.mem (X.TUP + 4) (sr2lcDigits φ)
  frame : Sr2lcFrameLoc σ.mem (X.TUP + 4 + X.fam.nd) FEND X.K.menu (X.fam.frame φ)
  edges : Sr2lcEdgesLoc σ.mem (FEND + 1) CLS L.nb EEND X.inst (X.fam.pv X.π) (X.fam.frame φ)
    (X.fam.etup φ) (X.cls0 φ)
  hist : Sr2lcmHistAt σ.mem EEND X.inst (Sr2lcRd.ofCsr X.csr)
  keep : ∀ a < X.TUP, σ.mem a = X.μ0 a

/-- The state after S5, existentially. -/
def Sr2lcmSt5 {S : Sr2NodeSpec} {L : Sr2LaySpec} (X : Sr2lcmCx S L) (σ : State) : Prop :=
  ∃ (φ : Fin X.fam.nd → Fin X.fam.rad) (FEND CLS EEND : ℕ), Sr2lcmS5 X σ φ FEND CLS EEND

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
# Shared-rows 2.8532298: the core RAM, segments S1–S2 of the main body (`ModSr2LayCoreRamSeg1`)

Segment lemmas for `sr2lcmMBody` (`ModSr2LayCoreRamBody`). S3–S5 and the composed S1–S5 lemma
are in `ModSr2LayCoreRamSeg1b`.

## Shapes (for the assembly and the S6–S9 segments)

* **Context.** `X : Sr2lcmCx S L` (`ModSr2LayCoreRamSeg2State`, shared with S6–S9), and the run data
  `G : Sr2lcmS1R`: program `P`, indices `I : Sr2lcmMIdx` and `iPe` (the estimator, called by the
  selection body), `lim`, `dp` (the body's depth), and the H data `εH needH CH KH`.
* **Hypotheses** `H : Sr2lcmS1Hyp X G`: `es.length = K.m`; `Sr2TallyPre` at `(μ0, TUP)`; some
  `Sr2lcFamOK` of `X.fam`; the callee specs as `Meets` facts on `G.P` (`Sr2lcmDimsSpec`,
  `Sr2lcmPeSpec`, `Sr2lcmFrSpec`, `Sr2lcmEdSpec`: the `Sr2lcKindRam` field shapes with `P ++ R`
  replaced by `P`, with the `K.ram η hη` need and times; `Sr2lcmHSpec`: the inner statement of
  `sr2lcmH_hist` at `tiles = K.tiles η`); the selection body `sr2lcmASelBody iPe m` at `I.iSel`;
  `2 ≤ N`; bounds `space ≤ word`, `16 ≤ word`, `rad ≤ word`, kind and H need word ≤ word,
  `dp + 2 + kneed.depth ≤ depth`, `dp + 1 + needH.depth ≤ depth`, and
  `space : TUP + 4 + nd + 2·kc + 1 + hc ≤ lim.space` (`hc = (needH ps).cells`).
* **States** (Prop structures on `σ : State`, cumulative):
  * `Sr2lcmSg1 X σ`: args locals `Sr2lcmALoc X.args (16+m)`, slots `nd rad si nPv FR`, `keep`
    (memory below `TUP` is `μ0`).
  * `Sr2lcmSg2 X φ σ`: + `X.Good φ`, digits of `φ` at `TUP + 4`.
  * `Sr2lcmSg3 X φ FEND σ`: + slots `OUT = TUP+4+nd`, `FEND`; bounds; `Sr2lcFrameLoc`.
  * `Sr2lcmSg4 X φ FEND CLS EEND σ`: + slots `EDG = FEND+1`, `EEND`, `CLS`; bounds; `Sr2lcEdgesLoc`.
* **Segment lemmas** (`m = K.m`, all at `Ends G.lim G.P G.dp`):
  * `sr2lcmSeg1_ends H hA hμ : Ends … (sr2lcmMS1 G.I m) σ (sr2lcmT1 X G) (Sr2lcmSg1 X)`
    from `Sr2lcmALoc X.args (16+m) σ.loc`, `σ.mem = μ0`. `T1 = Tdm + m + 39`.
  * `sr2lcmSeg2_ends H h1 : … (sr2lcmMS2 G.I m) σ (sr2lcmT2 X G) (fun σ' => ∃ φ, Sr2lcmSg2 X φ σ')`,
    `T2 = sr2lcmASelSteps nd rad Tpe m + m + 22`.
  * `sr2lcmSeg3_ends H h2 : … (sr2lcmMS3 G.I m) σ (sr2lcmT3 X G) (fun σ' => ∃ FEND, Sr2lcmSg3 X φ FEND σ')`,
    `T3 = Tfr + m + 22`.
  * `sr2lcmSeg4_ends H h3 : … (sr2lcmMS4 G.I m) σ (sr2lcmT4 X G)
      (fun σ' => ∃ CLS EEND, Sr2lcmSg4 X φ FEND CLS EEND σ')`, `T4 = Ted + m + 26`.
  * `sr2lcmSeg5_ends H h4 : … (sr2lcmMS5 G.I m) σ (sr2lcmT5 X G) (fun σ' => Sr2lcmS5 X σ' φ FEND CLS EEND)`,
    `T5 = TH + 20`, `TH = ⌊H bound at X.fam.tile⌋₊` (`sr2lcmTH`).
  * `sr2lcmSeg15_ends H hA hμ hrest : Ends … (S1 ;; S2 ;; S3 ;; S4 ;; S5 ;; rest) σ0 (sr2lcmT15 X G + T') Q`
    given `hrest : ∀ σ, Sr2lcmSt5 X σ → Ends … rest σ T' Q`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Callee specifications on a program -/

/-- The kind's `dims` at index `i` of `P` (the `Sr2lcKindRam.dims` shape). -/
def Sr2lcmDimsSpec (S : Sr2NodeSpec) (η : ℚ) (fam : Sr2lcFamMap) (need : List ℕ → Need)
    (Tdm : ℕ → List ℕ → ℕ) (N0 : ℕ) (P : Program) (i : ℕ) : Prop :=
  ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS OUT : ℕ),
      N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUT →
      (need [N, numR, numI, numJ, 2 ^ w]).Ok lim OUT dp →
      Meets lim P i dp
        (sr2lcArgs csr N nP POOL SLOTS ++ [(OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
        (Tdm N es)
        (fun _ μ' => μ' OUT = ((fam N es inst π (Sr2lcRd.ofCsr csr)).nd : ℤ) ∧
          μ' (OUT + 1) = ((fam N es inst π (Sr2lcRd.ofCsr csr)).rad : ℤ) ∧
          μ' (OUT + 2) = ((fam N es inst π (Sr2lcRd.ofCsr csr)).si : ℤ) ∧
          μ' (OUT + 3) = ((fam N es inst π (Sr2lcRd.ofCsr csr)).nPv : ℤ) ∧
          ∀ a < OUT, μ' a = μ a)

/-- The kind's estimator `pe` at index `i` of `P`. -/
def Sr2lcmPeSpec (S : Sr2NodeSpec) (η : ℚ) (fam : Sr2lcFamMap) (need : List ℕ → Need)
    (Tpe : ℕ → List ℕ → ℕ) (N0 : ℕ) (P : Program) (i : ℕ) : Prop :=
  ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS FR BASE : ℕ) (pre : List ℕ),
      N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
      pre.length ≤ (fam N es inst π (Sr2lcRd.ofCsr csr)).nd →
      (∀ x ∈ pre, x < (fam N es inst π (Sr2lcRd.ofCsr csr)).rad) →
      Sr2lcDigitsAt μ FR pre → FR + (fam N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ BASE →
      (need [N, numR, numI, numJ, 2 ^ w]).Ok lim BASE dp →
      Meets lim P i dp
        (sr2lcArgs csr N nP POOL SLOTS ++ [(pre.length : ℤ), (FR : ℤ), (BASE : ℤ)] ++
          es.map (fun e : ℕ => (e : ℤ))) μ
        (Tpe N es)
        (fun res μ' => res = ((fam N es inst π (Sr2lcRd.ofCsr csr)).pe pre : ℤ) ∧
          ∀ a < BASE, μ' a = μ a)

/-- The kind's `wFrame` at index `i` of `P`. -/
def Sr2lcmFrSpec (S : Sr2NodeSpec) (η : ℚ) (menu : List (List IncFactor × ℕ)) (fam : Sr2lcFamMap)
    (need : List ℕ → Need) (Tfr : ℕ → List ℕ → ℕ) (N0 : ℕ) (P : Program) (i : ℕ) : Prop :=
  ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS FR OUT : ℕ)
      (φ : Fin (fam N es inst π (Sr2lcRd.ofCsr csr)).nd →
        Fin (fam N es inst π (Sr2lcRd.ofCsr csr)).rad),
      N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUT →
      (fam N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤
        (fam N es inst π (Sr2lcRd.ofCsr csr)).peB →
      Sr2lcDigitsAt μ FR (sr2lcDigits φ) → FR + (fam N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ OUT →
      (need [N, numR, numI, numJ, 2 ^ w]).Ok lim OUT dp →
      Meets lim P i dp
        (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)] ++
          es.map (fun e : ℕ => (e : ℤ))) μ
        (Tfr N es)
        (fun res μ' => ∃ END : ℕ, res = (END : ℤ) ∧ OUT ≤ END ∧
          END ≤ OUT + (need [N, numR, numI, numJ, 2 ^ w]).cells ∧
          Sr2lcFrameLoc μ' OUT END menu ((fam N es inst π (Sr2lcRd.ofCsr csr)).frame φ) ∧
          ∀ a < OUT, μ' a = μ a)

/-- The kind's `wEdges` at index `i` of `P`. -/
def Sr2lcmEdSpec (S : Sr2NodeSpec) (L : Sr2LaySpec) (η : ℚ) (fam : Sr2lcFamMap)
    (need : List ℕ → Need) (Ted : ℕ → List ℕ → ℕ) (N0 : ℕ) (P : Program) (i : ℕ) : Prop :=
  ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS FR OUTC EDG : ℕ)
      (φ : Fin (fam N es inst π (Sr2lcRd.ofCsr csr)).nd →
        Fin (fam N es inst π (Sr2lcRd.ofCsr csr)).rad),
      N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUTC →
      (fam N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤
        (fam N es inst π (Sr2lcRd.ofCsr csr)).peB →
      Sr2lcDigitsAt μ FR (sr2lcDigits φ) →
      FR + (fam N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ OUTC → OUTC < EDG →
      (need [N, numR, numI, numJ, 2 ^ w]).Ok lim EDG dp →
      Meets lim P i dp
        (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
          es.map (fun e : ℕ => (e : ℤ))) μ
        (Ted N es)
        (fun res μ' => ∃ CLS END : ℕ, res = (END : ℤ) ∧ μ' OUTC = (CLS : ℤ) ∧ EDG ≤ CLS ∧
          CLS ≤ END ∧ END ≤ EDG + (need [N, numR, numI, numJ, 2 ^ w]).cells ∧
          Sr2lcEdgesLoc μ' EDG CLS L.nb END inst
            ((fam N es inst π (Sr2lcRd.ofCsr csr)).pv π)
            ((fam N es inst π (Sr2lcRd.ofCsr csr)).frame φ)
            ((fam N es inst π (Sr2lcRd.ofCsr csr)).etup φ)
            (((fam N es inst π (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0).map fun c => (c.pop, c.sig)) ∧
          (∀ a < EDG, a ≠ OUTC → μ' a = μ a))

/-- The histogram procedure at index `i` of `P` (the inner statement of `sr2lcmH_hist`). -/
def Sr2lcmHSpec (P : Program) (i : ℕ) (tiles : List (ℚ × ℚ × ℚ)) (ε : ℝ) (need : List ℕ → Need)
    (C : ℝ) (K : ℕ) : Prop :=
  ∀ (lim : Limits) (dp N numR numI numJ w nP : ℕ)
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
      Meets lim P i dp (sr2lcArgs csr N nP POOL SLOTS ++ [(HB : ℤ), (si : ℤ)]) μ T
        (fun _ μ' => Sr2lcmHistAt μ' HB inst (Sr2lcRd.ofCsr csr) ∧ ∀ a < HB, μ' a = μ a)

/-! ## 2. Run data, hypotheses, states, times -/

/-- The run data of the segments S1–S5 (not part of `Sr2lcmCx`). -/
structure Sr2lcmS1R where
  P : Program
  I : Sr2lcmMIdx
  iPe : ℕ
  lim : Limits
  dp : ℕ
  εH : ℝ
  needH : List ℕ → Need
  CH : ℝ
  KH : ℕ

variable {S : Sr2NodeSpec} {L : Sr2LaySpec}

/-- The need parameters. -/
abbrev sr2lcmPs (X : Sr2lcmCx S L) : List ℕ := [X.N, X.numR, X.numI, X.numJ, 2 ^ X.w]

/-- **Hypotheses** of the segments S1–S5. -/
structure Sr2lcmS1Hyp (X : Sr2lcmCx S L) (G : Sr2lcmS1R) : Prop where
  hes : X.es.length = X.K.m
  pre : Sr2TallyPre S X.η X.N X.es X.inst X.μ0 X.csr G.lim X.π X.POOL X.SLOTS X.BUCKETS X.TUP
  ok : ∃ (η' : ℚ) (C0 : ℝ) (K0 : ℕ),
    Sr2lcFamOK S L X.K.menu X.N X.es η' C0 K0 X.inst X.π (Sr2lcRd.ofCsr X.csr) X.fam
  dims : Sr2lcmDimsSpec S X.η (X.K.fam X.η) (X.K.ram X.η X.hη X.hηm).need (X.K.ram X.η X.hη X.hηm).Tdm
    (X.K.ram X.η X.hη X.hηm).N0 G.P G.I.iDims
  pe : Sr2lcmPeSpec S X.η (X.K.fam X.η) (X.K.ram X.η X.hη X.hηm).need (X.K.ram X.η X.hη X.hηm).Tpe
    (X.K.ram X.η X.hη X.hηm).N0 G.P G.iPe
  fr : Sr2lcmFrSpec S X.η X.K.menu (X.K.fam X.η) (X.K.ram X.η X.hη X.hηm).need
    (X.K.ram X.η X.hη X.hηm).Tfr (X.K.ram X.η X.hη X.hηm).N0 G.P G.I.iFr
  ed : Sr2lcmEdSpec S L X.η (X.K.fam X.η) (X.K.ram X.η X.hη X.hηm).need (X.K.ram X.η X.hη X.hηm).Ted
    (X.K.ram X.η X.hη X.hηm).N0 G.P G.I.iEd
  hist : Sr2lcmHSpec G.P G.I.iH (X.K.tiles X.η) G.εH G.needH G.CH G.KH
  sel : G.P[G.I.iSel]? = some (sr2lcmASelBody G.iPe X.K.m)
  N2 : 2 ≤ X.N
  sw : (G.lim.space : ℤ) ≤ G.lim.word
  w16 : (16 : ℤ) ≤ G.lim.word
  rad : (X.fam.rad : ℤ) ≤ G.lim.word
  kword : (X.kneed.word : ℤ) ≤ G.lim.word
  kdepth : G.dp + 2 + X.kneed.depth ≤ G.lim.depth
  hword : ((G.needH (sr2lcmPs X)).word : ℤ) ≤ G.lim.word
  hdepth : G.dp + 1 + (G.needH (sr2lcmPs X)).depth ≤ G.lim.depth
  space : X.TUP + 4 + X.fam.nd + 2 * X.kc + 1 + (G.needH (sr2lcmPs X)).cells ≤ G.lim.space

/-- After S1. -/
structure Sr2lcmSg1 (X : Sr2lcmCx S L) (σ : State) : Prop where
  loc : Sr2lcmALoc X.args (16 + X.K.m) σ.loc
  lnd : σ.loc X.lc.nd = (X.fam.nd : ℤ)
  lrad : σ.loc X.lc.rad = (X.fam.rad : ℤ)
  lsi : σ.loc X.lc.si = (X.fam.si : ℤ)
  lnPv : σ.loc X.lc.nPv = (X.fam.nPv : ℤ)
  lFR : σ.loc X.lc.FR = ((X.TUP + 4 : ℕ) : ℤ)
  keep : ∀ a < X.TUP, σ.mem a = X.μ0 a

/-- After S2: a good `φ` at `FR = TUP + 4`. -/
structure Sr2lcmSg2 (X : Sr2lcmCx S L) (φ : Fin X.fam.nd → Fin X.fam.rad) (σ : State) : Prop
    extends Sr2lcmSg1 X σ where
  good : X.Good φ
  dig : Sr2lcDigitsAt σ.mem (X.TUP + 4) (sr2lcDigits φ)

/-- After S3: the frame in `[OUT, FEND)`. -/
structure Sr2lcmSg3 (X : Sr2lcmCx S L) (φ : Fin X.fam.nd → Fin X.fam.rad) (FEND : ℕ)
    (σ : State) : Prop extends Sr2lcmSg2 X φ σ where
  lOUT : σ.loc X.lc.OUT = ((X.TUP + 4 + X.fam.nd : ℕ) : ℤ)
  lFEND : σ.loc X.lc.FEND = (FEND : ℤ)
  hFEND : X.TUP + 4 + X.fam.nd ≤ FEND
  hFEND' : FEND ≤ X.TUP + 4 + X.fam.nd + X.kc
  frame : Sr2lcFrameLoc σ.mem (X.TUP + 4 + X.fam.nd) FEND X.K.menu (X.fam.frame φ)

/-- After S4: the edge and class tables in `[EDG, EEND)`, `EDG = FEND + 1`. -/
structure Sr2lcmSg4 (X : Sr2lcmCx S L) (φ : Fin X.fam.nd → Fin X.fam.rad) (FEND CLS EEND : ℕ)
    (σ : State) : Prop extends Sr2lcmSg3 X φ FEND σ where
  lEDG : σ.loc X.lc.EDG = ((FEND + 1 : ℕ) : ℤ)
  lEEND : σ.loc X.lc.EEND = (EEND : ℤ)
  lCLS : σ.loc X.lc.CLS = (CLS : ℤ)
  hCLS : FEND + 1 ≤ CLS
  hEEND : CLS ≤ EEND
  hEEND' : EEND ≤ FEND + 1 + X.kc
  edges : Sr2lcEdgesLoc σ.mem (FEND + 1) CLS L.nb EEND X.inst (X.fam.pv X.π) (X.fam.frame φ)
    (X.fam.etup φ) (X.cls0 φ)

/-- S1 time. -/
def sr2lcmT1 (X : Sr2lcmCx S L) : ℕ := (X.K.ram X.η X.hη X.hηm).Tdm X.N X.es + X.K.m + 39
/-- S2 time. -/
def sr2lcmT2 (X : Sr2lcmCx S L) : ℕ :=
  sr2lcmASelSteps X.fam.nd X.fam.rad ((X.K.ram X.η X.hη X.hηm).Tpe X.N X.es) X.K.m + X.K.m + 22
/-- S3 time. -/
def sr2lcmT3 (X : Sr2lcmCx S L) : ℕ := (X.K.ram X.η X.hη X.hηm).Tfr X.N X.es + X.K.m + 22
/-- S4 time. -/
def sr2lcmT4 (X : Sr2lcmCx S L) : ℕ := (X.K.ram X.η X.hη X.hηm).Ted X.N X.es + X.K.m + 26
/-- The H bound at the family's tile, as a natural number. -/
noncomputable def sr2lcmTH (X : Sr2lcmCx S L) (G : Sr2lcmS1R) : ℕ :=
  ⌊G.CH * (Real.log X.N + 1) ^ G.KH *
    ((X.N : ℝ) ^ (matrixCurve (X.fam.tile.1 : ℝ) (X.fam.tile.2.1 : ℝ) (X.fam.tile.2.2 : ℝ) +
        G.εH) * (((2 ^ X.w : ℕ) : ℝ) + 1) ^ (1 + G.εH) +
      ((X.numR * X.numJ * (X.w + 1) * 2 ^ X.w : ℕ) : ℝ))⌋₊
/-- S5 time. -/
noncomputable def sr2lcmT5 (X : Sr2lcmCx S L) (G : Sr2lcmS1R) : ℕ := sr2lcmTH X G + 20
/-- S1–S5 time. -/
noncomputable def sr2lcmT15 (X : Sr2lcmCx S L) (G : Sr2lcmS1R) : ℕ :=
  sr2lcmT1 X + sr2lcmT2 X + sr2lcmT3 X + sr2lcmT4 X + sr2lcmT5 X G

/-! ## 3. Basic facts -/

section Basic

variable {X : Sr2lcmCx S L} {G : Sr2lcmS1R}

/-- The tally preconditions as `Sr2lcPre` at `μ0`. -/
lemma sr2lcmS1_pre0 (H : Sr2lcmS1Hyp X G) :
    Sr2lcPre S X.η X.N X.es X.inst X.μ0 X.csr G.lim X.π X.POOL X.SLOTS X.TUP :=
  ⟨H.pre.dom, H.pre.size, H.pre.ord, H.pre.pool, H.pre.room, H.pre.pool_below⟩

/-- The kind need at a base. -/
lemma sr2lcmS1_kok (H : Sr2lcmS1Hyp X G) {B d : ℕ} (hB : B + X.kc ≤ G.lim.space)
    (hd : d + X.kneed.depth ≤ G.lim.depth) :
    ((X.K.ram X.η X.hη X.hηm).need [X.N, X.numR, X.numI, X.numJ, 2 ^ X.w]).Ok G.lim B d :=
  ⟨H.kword, hB, H.sw, hd⟩

lemma sr2lcmS1_base (_H : Sr2lcmS1Hyp X G) {loc : ℕ → ℤ}
    (hA : Sr2lcmALoc X.args (16 + X.K.m) loc) (μ : ℕ → ℤ) :
    sr2lcmMBase.map (·.val ⟨loc, μ⟩) = sr2lcArgs X.csr X.N X.nP X.POOL X.SLOTS := by
  have hl : (sr2lcArgs X.csr X.N X.nP X.POOL X.SLOTS).length = 14 := by
    simp [sr2lcArgs, sr2stCsrArgs]
  refine sr2lcmM_base_val hl fun q hq => ?_
  show loc q = _
  rw [hA q (by omega)]
  interval_cases q <;> rfl

lemma sr2lcmS1_es (H : Sr2lcmS1Hyp X G) {loc : ℕ → ℤ}
    (hA : Sr2lcmALoc X.args (16 + X.K.m) loc) (μ : ℕ → ℤ) :
    (sr2lcmMEs X.K.m).map (·.val ⟨loc, μ⟩) = X.es.map (fun e : ℕ => (e : ℤ)) := by
  refine sr2lcmM_es_val (by simp [H.hes]) fun q hq => ?_
  show loc (16 + q) = _
  rw [hA (16 + q) (by omega)]
  simp only [Sr2lcmCx.args]
  rw [List.getD_eq_getElem _ _ (by simp [sr2stCsrArgs, H.hes]; omega),
    List.getElem_append_right (by simp [sr2stCsrArgs])]
  congr 1; simp [sr2stCsrArgs]

lemma sr2lcmS1_tup {loc : ℕ → ℤ} (hA : Sr2lcmALoc X.args (16 + X.K.m) loc) :
    loc 15 = (X.TUP : ℤ) := by
  rw [hA 15 (by omega)]
  rfl

/-- Values of a call's argument list `base ++ mid ++ es`. -/
lemma sr2lcmS1_argsVal (H : Sr2lcmS1Hyp X G) {loc : ℕ → ℤ}
    (hA : Sr2lcmALoc X.args (16 + X.K.m) loc) (μ : ℕ → ℤ) (mid : List Expr) :
    (sr2lcmMBase ++ mid ++ sr2lcmMEs X.K.m).map (·.val ⟨loc, μ⟩) =
      sr2lcArgs X.csr X.N X.nP X.POOL X.SLOTS ++ mid.map (·.val ⟨loc, μ⟩) ++
        X.es.map (fun e : ℕ => (e : ℤ)) := by
  rw [List.map_append, List.map_append, sr2lcmS1_base H hA, sr2lcmS1_es H hA]

end Basic

lemma sr2lcmS1_argsCost (m : ℕ) (mid : List Expr) :
    ((sr2lcmMBase ++ mid ++ sr2lcmMEs m).map Expr.cost).sum =
      14 + (mid.map Expr.cost).sum + m := by
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append, sr2lcmM_base_cost,
    sr2lcmM_es_cost]

lemma sr2lcmS1_argsSafe {lim : Limits} {σ : State} {m : ℕ} {mid : List Expr}
    (h : ∀ e ∈ mid, e.Safe lim σ) : ∀ e ∈ sr2lcmMBase ++ mid ++ sr2lcmMEs m, e.Safe lim σ := by
  intro e he
  simp only [List.mem_append] at he
  rcases he with (he | he) | he
  · exact sr2lcmM_base_safe e he
  · exact h e he
  · exact sr2lcmM_es_safe e he

/-! ## 4. Exact-time rules -/

section Rules

variable {lim : Limits} {P : Program} {d : ℕ}

theorem sr2lcmS_callThen {p x c Tc T : ℕ} {args : List Expr} {vals : List ℤ}
    {loc μ : ℕ → ℤ} {R : ℤ → (ℕ → ℤ) → Prop} {s : Stmt} {Q : State → Prop}
    (hp : Meets lim P p (d + 1) vals μ Tc R)
    (ha : (∀ e ∈ args, e.Safe lim ⟨loc, μ⟩) ∧ args.map (·.val ⟨loc, μ⟩) = vals)
    (hc : (args.map Expr.cost).sum = c) (hd : d < lim.depth)
    (h : ∀ r μ', R r μ' → Ends lim P d s ⟨Function.update loc x r, μ'⟩ T Q) :
    Ends lim P d (.call p args x ;; s) ⟨loc, μ⟩ (c + 2 + Tc + T) Q :=
  Ends.callThen hp (fun r μ' hR => (h r μ' hR).mono (by omega) fun _ h => h) ha hd (by omega)

theorem sr2lcmS_callLast {p x c Tc : ℕ} {args : List Expr} {vals : List ℤ}
    {loc μ : ℕ → ℤ} {R : ℤ → (ℕ → ℤ) → Prop} {Q : State → Prop}
    (hp : Meets lim P p (d + 1) vals μ Tc R)
    (ha : (∀ e ∈ args, e.Safe lim ⟨loc, μ⟩) ∧ args.map (·.val ⟨loc, μ⟩) = vals)
    (hc : (args.map Expr.cost).sum = c) (hd : d < lim.depth)
    (h : ∀ r μ', R r μ' → Q ⟨Function.update loc x r, μ'⟩) :
    Ends lim P d (.call p args x) ⟨loc, μ⟩ (c + 2 + Tc) Q :=
  Ends.callLast hp h ha hd (by omega)

theorem sr2lcmS_setThen {loc μ : ℕ → ℤ} {T x : ℕ} {e : Expr} {s : Stmt} {Q : State → Prop}
    (hs : e.Safe lim ⟨loc, μ⟩)
    (h : Ends lim P d s ⟨Function.update loc x (e.val ⟨loc, μ⟩), μ⟩ T Q) :
    Ends lim P d (.set x e ;; s) ⟨loc, μ⟩ (e.cost + 1 + T) Q :=
  Ends.setThen (h.mono (by omega) fun _ h => h) hs (by omega)

theorem sr2lcmS_setLast {loc μ : ℕ → ℤ} {x : ℕ} {e : Expr} {Q : State → Prop}
    (hs : e.Safe lim ⟨loc, μ⟩) (h : Q ⟨Function.update loc x (e.val ⟨loc, μ⟩), μ⟩) :
    Ends lim P d (.set x e) ⟨loc, μ⟩ (e.cost + 1) Q :=
  Ends.setLast h hs le_rfl

theorem sr2lcmS_setThenV {loc μ : ℕ → ℤ} {T x : ℕ} {e : Expr} {s : Stmt} {Q : State → Prop}
    (z : ℤ) (hv : e.val ⟨loc, μ⟩ = z) (hs : e.Safe lim ⟨loc, μ⟩)
    (h : Ends lim P d s ⟨Function.update loc x z, μ⟩ T Q) :
    Ends lim P d (.set x e ;; s) ⟨loc, μ⟩ (e.cost + 1 + T) Q :=
  sr2lcmS_setThen hs (hv ▸ h)

theorem sr2lcmS_setLastV {loc μ : ℕ → ℤ} {x : ℕ} {e : Expr} {Q : State → Prop}
    (z : ℤ) (hv : e.val ⟨loc, μ⟩ = z) (hs : e.Safe lim ⟨loc, μ⟩)
    (h : Q ⟨Function.update loc x z, μ⟩) :
    Ends lim P d (.set x e) ⟨loc, μ⟩ (e.cost + 1) Q :=
  sr2lcmS_setLast hs (hv ▸ h)

end Rules

/-! ## 5. S1: dimensions -/

section Seg1

variable {X : Sr2lcmCx S L} {G : Sr2lcmS1R}

theorem sr2lcmSeg1_ends (H : Sr2lcmS1Hyp X G) {σ : State}
    (hA : Sr2lcmALoc X.args (16 + X.K.m) σ.loc) (hμ : σ.mem = X.μ0) :
    Ends G.lim G.P G.dp (sr2lcmMS1 G.I X.K.m) σ (sr2lcmT1 X) (Sr2lcmSg1 X) := by
  obtain ⟨loc, μ⟩ := σ
  simp only at hA hμ
  subst hμ
  have hsp := H.space
  have hsw := H.sw
  have h16 := H.w16
  have hkd := H.kdepth
  have h15 := sr2lcmS1_tup hA
  have hd := H.dims G.lim (G.dp + 1) X.N X.es X.numR X.numI X.numJ X.w X.nP X.inst X.μ0 X.csr X.π
    X.POOL X.SLOTS X.TUP X.hN0 (sr2lcmS1_pre0 H) (sr2lcmS1_kok H (by omega) (by omega))
  unfold sr2lcmMS1
  have hT : sr2lcmT1 X =
      (14 + 1 + X.K.m) + 2 + (X.K.ram X.η X.hη X.hηm).Tdm X.N X.es + (3 + (5 + (5 + (5 + 4)))) := by
    unfold sr2lcmT1; omega
  rw [hT]
  refine sr2lcmS_callThen hd ⟨sr2lcmS1_argsSafe (by simp), by
      rw [sr2lcmS1_argsVal H hA]; simp [Expr.val, h15]⟩
    (by rw [sr2lcmS1_argsCost]; simp [Expr.cost]) (by omega) ?_
  rintro r μ1 ⟨e0, e1, e2, e3, hk⟩
  have hTs : X.TUP + 4 ≤ G.lim.space := by omega
  have hne : ∀ q, q < 16 + X.K.m → q ≠ 16 + X.K.m + 18 ∧ q ≠ 16 + X.K.m ∧
      q ≠ 16 + X.K.m + 1 ∧ q ≠ 16 + X.K.m + 2 ∧ q ≠ 16 + X.K.m + 19 ∧
      q ≠ 16 + X.K.m + 3 := fun q hq => by omega
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hne 15 (by omega)
  have hTw : (X.TUP : ℤ) + 4 ≤ G.lim.word := by omega
  simp only [Sr2lcmML.nd, Sr2lcmML.rad, Sr2lcmML.si, Sr2lcmML.nPv, Sr2lcmML.FR, Sr2lcmML.dummy]
  have c1 : ((X.TUP : ℤ) + 1).toNat = X.TUP + 1 := by omega
  have c2 : ((X.TUP : ℤ) + 2).toNat = X.TUP + 2 := by omega
  have c3 : ((X.TUP : ℤ) + 3).toNat = X.TUP + 3 := by omega
  refine sr2lcmS_setThenV (X.fam.nd : ℤ) (by simp [Expr.val, h15, e0])
    (by simp [Expr.Safe, Limits.Addr, h15]; omega) ?_
  refine sr2lcmS_setThenV (X.fam.rad : ℤ)
    (by simp [Expr.val, Op.eval, Function.update_of_ne n2, h15, c1, e1])
    (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, abs_le, Function.update_of_ne n2, h15]
        omega) ?_
  refine sr2lcmS_setThenV (X.fam.si : ℤ)
    (by simp [Expr.val, Op.eval, Function.update_of_ne n2, Function.update_of_ne n3, h15, c2, e2])
    (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, abs_le, Function.update_of_ne n2,
          Function.update_of_ne n3, h15]
        omega) ?_
  refine sr2lcmS_setThenV (X.fam.nPv : ℤ)
    (by simp [Expr.val, Op.eval, Function.update_of_ne n2, Function.update_of_ne n3,
          Function.update_of_ne n4, h15, c3, e3])
    (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, abs_le, Function.update_of_ne n2,
          Function.update_of_ne n3, Function.update_of_ne n4, h15]
        omega) ?_
  refine sr2lcmS_setLastV ((X.TUP + 4 : ℕ) : ℤ)
    (by simp [Expr.val, Op.eval, Function.update_of_ne n2, Function.update_of_ne n3,
          Function.update_of_ne n4, h15])
    (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, Function.update_of_ne n2,
          Function.update_of_ne n3, Function.update_of_ne n4, h15]
        omega) ?_
  refine ⟨fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, hk⟩
  · obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hne q hq
    simp only [Function.update_of_ne m1, Function.update_of_ne m2, Function.update_of_ne m3,
      Function.update_of_ne m4, Function.update_of_ne m5, Function.update_of_ne m6]
    exact hA q hq
  all_goals simp [Sr2lcmML.nd, Sr2lcmML.rad, Sr2lcmML.si, Sr2lcmML.nPv,
    Sr2lcmML.FR]

end Seg1

/-! ## 6. Moving the states along local and memory changes -/

section Move

variable {X : Sr2lcmCx S L}

lemma sr2lcmSg1_move {loc loc' μ μ' : ℕ → ℤ} (h : Sr2lcmSg1 X ⟨loc, μ⟩)
    (hl : ∀ q, (q < 16 + X.K.m + 4 ∨ q = 16 + X.K.m + 19) → loc' q = loc q)
    (hm : ∀ a < X.TUP, μ' a = μ a) : Sr2lcmSg1 X ⟨loc', μ'⟩ where
  loc q hq := (hl q (Or.inl (by omega))).trans (h.loc q hq)
  lnd := (hl (16 + X.K.m) (Or.inl (by omega))).trans h.lnd
  lrad := (hl (16 + X.K.m + 1) (Or.inl (by omega))).trans h.lrad
  lsi := (hl (16 + X.K.m + 2) (Or.inl (by omega))).trans h.lsi
  lnPv := (hl (16 + X.K.m + 19) (Or.inr rfl)).trans h.lnPv
  lFR := (hl (16 + X.K.m + 3) (Or.inl (by omega))).trans h.lFR
  keep a ha := (hm a ha).trans (h.keep a ha)

lemma sr2lcmSg2_move {φ : Fin X.fam.nd → Fin X.fam.rad} {loc loc' μ μ' : ℕ → ℤ}
    (h : Sr2lcmSg2 X φ ⟨loc, μ⟩)
    (hl : ∀ q, (q < 16 + X.K.m + 4 ∨ q = 16 + X.K.m + 19) → loc' q = loc q)
    (hm : ∀ a < X.TUP + 4 + X.fam.nd, μ' a = μ a) : Sr2lcmSg2 X φ ⟨loc', μ'⟩ where
  toSr2lcmSg1 := sr2lcmSg1_move h.toSr2lcmSg1 hl fun a ha => hm a (by omega)
  good := h.good
  dig s hs := by
    have hs' : s < X.fam.nd := by simpa [sr2lcDigits] using hs
    show μ' _ = _
    rw [hm _ (by omega)]
    exact h.dig s hs

lemma sr2lcmSg3_move {φ : Fin X.fam.nd → Fin X.fam.rad} {FEND : ℕ} {loc loc' μ μ' : ℕ → ℤ}
    (h : Sr2lcmSg3 X φ FEND ⟨loc, μ⟩)
    (hl : ∀ q, (q < 16 + X.K.m + 6 ∨ q = 16 + X.K.m + 19) → loc' q = loc q)
    (hm : ∀ a < FEND, μ' a = μ a) : Sr2lcmSg3 X φ FEND ⟨loc', μ'⟩ where
  toSr2lcmSg2 := sr2lcmSg2_move h.toSr2lcmSg2
    (fun q hq => hl q (by omega)) fun a ha => hm a (by have := h.hFEND; omega)
  lOUT := (hl (16 + X.K.m + 4) (Or.inl (by omega))).trans h.lOUT
  lFEND := (hl (16 + X.K.m + 5) (Or.inl (by omega))).trans h.lFEND
  hFEND := h.hFEND
  hFEND' := h.hFEND'
  frame μ'' h'' := h.frame μ'' fun a h1 h2 => (h'' a h1 h2).trans (hm a h2)

lemma sr2lcmSg4_move {φ : Fin X.fam.nd → Fin X.fam.rad} {FEND CLS EEND : ℕ}
    {loc loc' μ μ' : ℕ → ℤ} (h : Sr2lcmSg4 X φ FEND CLS EEND ⟨loc, μ⟩)
    (hl : ∀ q, (q < 16 + X.K.m + 9 ∨ q = 16 + X.K.m + 19) → loc' q = loc q)
    (hm : ∀ a < EEND, μ' a = μ a) : Sr2lcmSg4 X φ FEND CLS EEND ⟨loc', μ'⟩ where
  toSr2lcmSg3 := sr2lcmSg3_move h.toSr2lcmSg3
    (fun q hq => hl q (by omega)) fun a ha => hm a (by have := h.hCLS; have := h.hEEND; omega)
  lEDG := (hl (16 + X.K.m + 6) (Or.inl (by omega))).trans h.lEDG
  lEEND := (hl (16 + X.K.m + 7) (Or.inl (by omega))).trans h.lEEND
  lCLS := (hl (16 + X.K.m + 8) (Or.inl (by omega))).trans h.lCLS
  hCLS := h.hCLS
  hEEND := h.hEEND
  hEEND' := h.hEEND'
  edges μ'' h'' := h.edges μ'' fun a h1 h2 => (h'' a h1 h2).trans (hm a h2)

end Move

/-! ## 7. S2: frame selection -/

section Seg2

variable {X : Sr2lcmCx S L} {G : Sr2lcmS1R}

theorem sr2lcmSeg2_ends (H : Sr2lcmS1Hyp X G) {σ : State} (h1 : Sr2lcmSg1 X σ) :
    Ends G.lim G.P G.dp (sr2lcmMS2 G.I X.K.m) σ (sr2lcmT2 X)
      (fun σ' => ∃ φ, Sr2lcmSg2 X φ σ') := by
  obtain ⟨loc, μ⟩ := σ
  obtain ⟨η', C0, K0, hok⟩ := H.ok
  have hsp := H.space
  have hsw := H.sw
  have h16 := H.w16
  have hkd := H.kdepth
  have hA := h1.loc
  have lnd : loc (16 + X.K.m) = (X.fam.nd : ℤ) := h1.lnd
  have lrad : loc (16 + X.K.m + 1) = (X.fam.rad : ℤ) := h1.lrad
  have lFR : loc (16 + X.K.m + 3) = ((X.TUP + 4 : ℕ) : ℤ) := h1.lFR
  have hl14 : (sr2lcArgs X.csr X.N X.nP X.POOL X.SLOTS).length = 14 := by
    simp [sr2lcArgs, sr2stCsrArgs]
  have HA : Sr2lcmAHyp G.lim G.P (G.dp + 1) G.iPe X.K.m (sr2lcArgs X.csr X.N X.nP X.POOL X.SLOTS)
      (X.es.map fun e : ℕ => (e : ℤ)) X.fam.nd X.fam.rad (X.TUP + 4) (X.TUP + 4 + X.fam.nd)
      ((X.K.ram X.η X.hη X.hηm).Tpe X.N X.es) X.fam.pe μ :=
    { hA0 := hl14
      hes := by simp [H.hes]
      rad_pos := fun hnd => by
        obtain ⟨d, hd, -⟩ := hok.pe_step [] (by simpa using hnd) (by simp)
        omega
      hFR := le_rfl
      hsp := by omega
      hsw := hsw
      hrad := H.rad
      hone := by omega
      hdp := by omega
      pe_call := fun μ' pre hkeep hlen hdig hdg => by
        have hb : ∀ a < X.TUP, μ' a = X.μ0 a := fun a ha =>
          (hkeep a (by omega) (Or.inl (by omega))).trans (h1.keep a ha)
        have hP' := sr2lcmPreMove_pre (sr2lcmS1_pre0 H) hb (show X.TUP ≤ X.TUP + 4 + X.fam.nd by omega)
        exact H.pe G.lim (G.dp + 1 + 1) X.N X.es X.numR X.numI X.numJ X.w X.nP X.inst μ'
          (sr2lcmPreMove (sr2lcmS1_pre0 H) hb) X.π X.POOL X.SLOTS (X.TUP + 4)
          (X.TUP + 4 + X.fam.nd) pre X.hN0 hP' hlen hdig hdg le_rfl
          (sr2lcmS1_kok H (by omega) (by omega))
      step := hok.pe_step }
  have hM := sr2lcmASel_meets HA H.sel
  unfold sr2lcmMS2
  simp only [Sr2lcmML.nd, Sr2lcmML.rad, Sr2lcmML.FR, Sr2lcmML.dummy]
  have hT : sr2lcmT2 X = (14 + (1 + 1 + 1 + (1 + 1 + 1)) + X.K.m) + 2 +
      sr2lcmASelSteps X.fam.nd X.fam.rad ((X.K.ram X.η X.hη X.hηm).Tpe X.N X.es) X.K.m := by
    unfold sr2lcmT2; omega
  rw [hT]
  refine sr2lcmS_callLast hM ⟨sr2lcmS1_argsSafe ?_, ?_⟩ (by rw [sr2lcmS1_argsCost]; simp [Expr.cost])
    (by omega) ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · trivial
    · refine ⟨trivial, trivial, ?_⟩
      simp only [Expr.val, Op.eval, lFR, lnd, abs_le]
      push_cast; constructor <;> omega
  · rw [sr2lcmS1_argsVal H hA]
    simp only [sr2lcmAArgs, List.map_cons, List.map_nil, Expr.val, Op.eval, lFR, lnd, lrad]
    push_cast; rfl
  · rintro r μ' ⟨pre, hlen, hdig, hpe, hk, hdg⟩
    obtain ⟨φ, rfl⟩ := sr2lcmA_phi hlen hdig
    refine ⟨φ, ?_⟩
    have hne : ∀ q, (q < 16 + X.K.m + 4 ∨ q = 16 + X.K.m + 19) →
        Function.update loc (16 + X.K.m + 18) r q = loc q := fun q hq =>
      Function.update_of_ne (by omega) _ _
    exact
      { toSr2lcmSg1 := sr2lcmSg1_move h1 hne fun a ha => hk a (by omega) (Or.inl (by omega))
        good := hpe.trans hok.pe_init
        dig := hdg }

end Seg2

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
# Shared-rows 2.8532298: the core RAM, segments S3–S5 of the main body (`ModSr2LayCoreRamSeg1b`)

S3 (frame), S4 (edge and class tables), S5 (histograms), and the composed S1–S5 lemma
`sr2lcmSeg15_ends`. Shapes: see the header of `ModSr2LayCoreRamSeg1`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {X : Sr2lcmCx S L} {G : Sr2lcmS1R}

/-! ## S3: the frame -/

theorem sr2lcmSeg3_ends (H : Sr2lcmS1Hyp X G) {φ : Fin X.fam.nd → Fin X.fam.rad} {σ : State}
    (h2 : Sr2lcmSg2 X φ σ) :
    Ends G.lim G.P G.dp (sr2lcmMS3 G.I X.K.m) σ (sr2lcmT3 X)
      (fun σ' => ∃ FEND, Sr2lcmSg3 X φ FEND σ') := by
  obtain ⟨loc, μ⟩ := σ
  have hsp := H.space
  have hsw := H.sw
  have h16 := H.w16
  have hkd := H.kdepth
  have hA := h2.loc
  have lnd : loc (16 + X.K.m) = (X.fam.nd : ℤ) := h2.lnd
  have lFR : loc (16 + X.K.m + 3) = ((X.TUP + 4 : ℕ) : ℤ) := h2.lFR
  have hb : ∀ a < X.TUP, μ a = X.μ0 a := h2.keep
  have hP' := sr2lcmPreMove_pre (sr2lcmS1_pre0 H) hb (show X.TUP ≤ X.TUP + 4 + X.fam.nd by omega)
  have hM := H.fr G.lim (G.dp + 1) X.N X.es X.numR X.numI X.numJ X.w X.nP X.inst μ
    (sr2lcmPreMove (sr2lcmS1_pre0 H) hb) X.π X.POOL X.SLOTS (X.TUP + 4) (X.TUP + 4 + X.fam.nd) φ
    X.hN0 hP' h2.good h2.dig le_rfl (sr2lcmS1_kok H (by omega) (by omega))
  unfold sr2lcmMS3
  simp only [Sr2lcmML.nd, Sr2lcmML.FR, Sr2lcmML.OUT, Sr2lcmML.FEND]
  have hT : sr2lcmT3 X = (1 + 1 + 1) + 1 + ((14 + (1 + 1) + X.K.m) + 2 + (X.K.ram X.η X.hη X.hηm).Tfr X.N X.es) := by
    unfold sr2lcmT3; omega
  rw [hT]
  refine sr2lcmS_setThenV ((X.TUP + 4 + X.fam.nd : ℕ) : ℤ)
    (by simp only [Expr.val, Op.eval, lFR, lnd]; push_cast; ring)
    ⟨trivial, trivial, by simp only [Expr.val, Op.eval, lFR, lnd, abs_le]; push_cast; constructor <;> omega⟩ ?_
  refine sr2lcmS_callLast hM ⟨sr2lcmS1_argsSafe (by simp), ?_⟩
    (by rw [sr2lcmS1_argsCost]; simp [Expr.cost]) (by omega) ?_
  · rw [sr2lcmS1_argsVal H (fun q hq => (Function.update_of_ne (by omega) _ _).trans (hA q hq))]
    simp [Expr.val, lFR]
    rfl
  · rintro r μ' ⟨END, rfl, hge, hle, hfr, hk⟩
    refine ⟨END, ?_⟩
    exact
      { toSr2lcmSg2 := sr2lcmSg2_move h2 (fun q hq => by
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]) hk
        lOUT := by
          show Function.update _ _ _ (16 + X.K.m + 4) = _
          rw [Function.update_of_ne (by omega), Function.update_self]
        lFEND := Function.update_self _ _ _
        hFEND := hge
        hFEND' := hle
        frame := hfr }

/-! ## S4: the edge and class tables -/

theorem sr2lcmSeg4_ends (H : Sr2lcmS1Hyp X G) {φ : Fin X.fam.nd → Fin X.fam.rad} {FEND : ℕ}
    {σ : State} (h3 : Sr2lcmSg3 X φ FEND σ) :
    Ends G.lim G.P G.dp (sr2lcmMS4 G.I X.K.m) σ (sr2lcmT4 X)
      (fun σ' => ∃ CLS EEND, Sr2lcmSg4 X φ FEND CLS EEND σ') := by
  obtain ⟨loc, μ⟩ := σ
  have hsp := H.space
  have hsw := H.sw
  have h16 := H.w16
  have hkd := H.kdepth
  have hA := h3.loc
  have hF1 := h3.hFEND
  have hF2 := h3.hFEND'
  have lFR : loc (16 + X.K.m + 3) = ((X.TUP + 4 : ℕ) : ℤ) := h3.lFR
  have lFEND : loc (16 + X.K.m + 5) = (FEND : ℤ) := h3.lFEND
  have hb : ∀ a < X.TUP, μ a = X.μ0 a := h3.keep
  have hP' := sr2lcmPreMove_pre (sr2lcmS1_pre0 H) hb (show X.TUP ≤ FEND by omega)
  have hM := H.ed G.lim (G.dp + 1) X.N X.es X.numR X.numI X.numJ X.w X.nP X.inst μ
    (sr2lcmPreMove (sr2lcmS1_pre0 H) hb) X.π X.POOL X.SLOTS (X.TUP + 4) FEND (FEND + 1) φ
    X.hN0 hP' h3.good h3.dig (show X.TUP + 4 + X.fam.nd ≤ FEND by omega) (by omega) (sr2lcmS1_kok H (by omega) (by omega))
  unfold sr2lcmMS4
  simp only [Sr2lcmML.FR, Sr2lcmML.FEND, Sr2lcmML.EDG, Sr2lcmML.EEND, Sr2lcmML.CLS]
  have hT : sr2lcmT4 X = (1 + 1 + 1) + 1 + (((14 + (1 + 1 + 1) + X.K.m) + 2 +
      (X.K.ram X.η X.hη X.hηm).Ted X.N X.es) + ((1 + 1) + 1)) := by
    unfold sr2lcmT4; omega
  rw [hT]
  refine sr2lcmS_setThenV ((FEND + 1 : ℕ) : ℤ)
    (by simp only [Expr.val, Op.eval, lFEND]; push_cast; ring)
    ⟨trivial, by simp [Expr.Safe]; omega, by
      simp only [Expr.val, Op.eval, lFEND, abs_le]; push_cast; constructor <;> omega⟩ ?_
  have n5 : 16 + X.K.m + 5 ≠ 16 + X.K.m + 6 := by omega
  refine sr2lcmS_callThen hM ⟨sr2lcmS1_argsSafe (by simp), ?_⟩
    (by rw [sr2lcmS1_argsCost]; simp [Expr.cost]) (by omega) ?_
  · rw [sr2lcmS1_argsVal H (fun q hq => (Function.update_of_ne (by omega) _ _).trans (hA q hq))]
    simp [Expr.val, lFR, lFEND]
    rfl
  · rintro r μ' ⟨CLS, EEND, rfl, hcl, hge, hle, hEE, hed, hk⟩
    have n5' : 16 + X.K.m + 5 ≠ 16 + X.K.m + 7 := by omega
    have l5 : Function.update (Function.update loc (16 + X.K.m + 6) ((FEND + 1 : ℕ) : ℤ))
        (16 + X.K.m + 7) (EEND : ℤ) (16 + X.K.m + 5) = (FEND : ℤ) := by
      rw [Function.update_of_ne n5', Function.update_of_ne n5, lFEND]
    refine sr2lcmS_setLastV (CLS : ℤ) (by simp only [Expr.val, l5, Int.toNat_natCast, hcl])
      ⟨trivial, by simp only [Expr.val, l5, Limits.Addr]; constructor <;> omega⟩ ?_
    refine ⟨CLS, EEND, ?_⟩
    have hm : ∀ a < FEND, μ' a = μ a := fun a ha => hk a (by omega) (by omega)
    exact
      { toSr2lcmSg3 := sr2lcmSg3_move h3 (fun q hq => by
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]) hm
        lEDG := by
          show Function.update _ _ _ (16 + X.K.m + 6) = _
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_self]
        lEEND := by
          show Function.update _ _ _ (16 + X.K.m + 7) = _
          rw [Function.update_of_ne (by omega), Function.update_self]
        lCLS := Function.update_self _ _ _
        hCLS := hge
        hEEND := hle
        hEEND' := hEE
        edges := hed }

/-! ## S5: the histograms -/

theorem sr2lcmSeg5_ends (H : Sr2lcmS1Hyp X G) {φ : Fin X.fam.nd → Fin X.fam.rad}
    {FEND CLS EEND : ℕ} {σ : State} (h4 : Sr2lcmSg4 X φ FEND CLS EEND σ) :
    Ends G.lim G.P G.dp (sr2lcmMS5 G.I X.K.m) σ (sr2lcmT5 X G)
      (fun σ' => Sr2lcmS5 X σ' φ FEND CLS EEND) := by
  obtain ⟨loc, μ⟩ := σ
  obtain ⟨η', C0, K0, hok⟩ := H.ok
  have hsp := H.space
  have hsw := H.sw
  have hhd := H.hdepth
  have hA := h4.loc
  have hF1 := h4.hFEND
  have hF2 := h4.hFEND'
  have hE1 := h4.hCLS
  have hE2 := h4.hEEND
  have hE3 := h4.hEEND'
  have lsi : loc (16 + X.K.m + 2) = (X.fam.si : ℤ) := h4.lsi
  have lEEND : loc (16 + X.K.m + 7) = (EEND : ℤ) := h4.lEEND
  have hb : ∀ a < X.TUP, μ a = X.μ0 a := h4.keep
  have hP' := sr2lcmPreMove_pre (sr2lcmS1_pre0 H) hb (show X.TUP ≤ EEND by omega)
  -- the tile
  have htile := X.K.tile_at X.η X.N X.es X.inst X.π (Sr2lcRd.ofCsr X.csr)
  have hsi : X.fam.si < (X.K.tiles X.η).length := (List.getElem?_eq_some_iff.1 htile).1
  have hts : (X.K.tiles X.η)[X.fam.si] = X.fam.tile := (List.getElem?_eq_some_iff.1 htile).2
  obtain ⟨hR, hI, hJ, -⟩ := hok.hist
  have hBase : Sr2lcmBase (sr2lcmPreMove (sr2lcmS1_pre0 H) hb) G.lim X.π X.POOL EEND :=
    ⟨hP'.room, hP'.pool.1, hP'.pool_below⟩
  obtain ⟨TH, hTH, hM⟩ := H.hist G.lim (G.dp + 1) X.N X.numR X.numI X.numJ X.w X.nP X.inst μ
    (sr2lcmPreMove (sr2lcmS1_pre0 H) hb) X.π X.POOL X.SLOTS EEND X.fam.si hsi H.N2
    (by rw [hts]; exact hR) (by rw [hts]; exact hI) (by rw [hts]; exact hJ) hBase
    ⟨H.hword, by unfold sr2lcmPs at hsp; omega, hsw, by unfold sr2lcmPs at hhd; omega⟩
  rw [hts] at hTH
  have hTH' : TH ≤ sr2lcmTH X G := Nat.le_floor hTH
  have hM' := hM.mono_time hTH'
  unfold sr2lcmMS5
  simp only [Sr2lcmML.si, Sr2lcmML.HB, Sr2lcmML.EEND, Sr2lcmML.dummy]
  have hT : sr2lcmT5 X G = (0 + 1 + 1) + ((14 + (1 + 1)) + 2 + sr2lcmTH X G) := by
    unfold sr2lcmT5; omega
  rw [hT]
  refine sr2lcmS_setThenV (EEND : ℤ) (by simp only [Expr.val, lEEND]) trivial ?_
  refine sr2lcmS_callLast hM' ⟨?_, ?_⟩ ?_ (by omega) ?_
  · intro e he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | rfl | rfl
    · exact sr2lcmM_base_safe e he
    · trivial
    · trivial
  · rw [List.map_append, sr2lcmS1_base H (fun q hq => (Function.update_of_ne (by omega) _ _).trans
      (hA q hq))]
    simp [Expr.val, lsi]
    rfl
  · rw [List.map_append, List.sum_append, sr2lcmM_base_cost]; simp [Expr.cost]
  · rintro r μ' ⟨hh, hk⟩
    have h4' := sr2lcmSg4_move h4 (loc' := Function.update (Function.update loc (16 + X.K.m + 9)
        (EEND : ℤ)) (16 + X.K.m + 18) r) (μ' := μ') (fun q hq => by
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]) hk
    exact
      { good := h4'.good
        loc := h4'.loc
        lnd := h4'.lnd
        lrad := h4'.lrad
        lsi := h4'.lsi
        lnPv := h4'.lnPv
        lFR := h4'.lFR
        lOUT := h4'.lOUT
        lFEND := h4'.lFEND
        lEDG := h4'.lEDG
        lEEND := h4'.lEEND
        lCLS := h4'.lCLS
        lHB := by
          show Function.update _ _ _ (16 + X.K.m + 9) = _
          rw [Function.update_of_ne (by omega), Function.update_self]
        hFEND := h4'.hFEND
        hFEND' := h4'.hFEND'
        hCLS := h4'.hCLS
        hEEND := h4'.hEEND
        hEEND' := h4'.hEEND'
        dig := h4'.dig
        frame := h4'.frame
        edges := h4'.edges
        hist := hh
        keep := h4'.keep }

/-! ## S1–S5 composed -/

/-- **Segments S1–S5**, followed by the rest of the body. -/
theorem sr2lcmSeg15_ends (H : Sr2lcmS1Hyp X G) {σ : State}
    (hA : Sr2lcmALoc X.args (16 + X.K.m) σ.loc) (hμ : σ.mem = X.μ0) {rest : Stmt} {T' : ℕ}
    {Q : State → Prop} (hrest : ∀ σ', Sr2lcmSt5 X σ' → Ends G.lim G.P G.dp rest σ' T' Q) :
    Ends G.lim G.P G.dp
      (sr2lcmMS1 G.I X.K.m ;; sr2lcmMS2 G.I X.K.m ;; sr2lcmMS3 G.I X.K.m ;;
        sr2lcmMS4 G.I X.K.m ;; sr2lcmMS5 G.I X.K.m ;; rest) σ (sr2lcmT15 X G + T') Q := by
  unfold sr2lcmT15
  refine Ends.seq (sr2lcmT1 X) (sr2lcmT2 X + sr2lcmT3 X + sr2lcmT4 X + sr2lcmT5 X G + T') ?_
    (by omega)
  refine (sr2lcmSeg1_ends H hA hμ).mono le_rfl fun σ1 h1 => ?_
  refine Ends.seq (sr2lcmT2 X) (sr2lcmT3 X + sr2lcmT4 X + sr2lcmT5 X G + T') ?_ (by omega)
  refine (sr2lcmSeg2_ends H h1).mono le_rfl fun σ2 ⟨φ, h2⟩ => ?_
  refine Ends.seq (sr2lcmT3 X) (sr2lcmT4 X + sr2lcmT5 X G + T') ?_ (by omega)
  refine (sr2lcmSeg3_ends H h2).mono le_rfl fun σ3 ⟨FEND, h3⟩ => ?_
  refine Ends.seq (sr2lcmT4 X) (sr2lcmT5 X G + T') ?_ (by omega)
  refine (sr2lcmSeg4_ends H h3).mono le_rfl fun σ4 ⟨CLS, EEND, h4⟩ => ?_
  refine Ends.seq (sr2lcmT5 X G) T' ?_ (by omega)
  exact (sr2lcmSeg5_ends H h4).mono le_rfl fun σ5 h5 => hrest σ5 ⟨φ, FEND, CLS, EEND, h5⟩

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
# Shared-rows 2.8532298: the core RAM, helper lemmas for segments S6–S9
(`ModSr2LayCoreRamSeg2Lem`)

* Size facts read off the `…Loc` predicates (`sr2lcmS2_frameLoc_len`, `sr2lcmS2_edges_cls`).
* Transport of the `…Loc` predicates along agreement on their regions.
* The argument words of the main body (`sr2lcmS2_loc_*`, `sr2lcmS2_base_val`, …).
* The doubling loop of S6 (`sr2lcmS2_dbl`).
* `Sr2lcPre` at the input memory, from `Sr2TallyPre`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Sizes from the `Loc` predicates -/

lemma sr2lcmS2_frameAt_nOut {numR numJ nP : ℕ} {μ : ℕ → ℤ} {OUT : ℕ}
    {menu : List (List IncFactor × ℕ)} {F : Sr2lcFrame numR numJ nP}
    (h : Sr2lcFrameAt μ OUT menu F) : μ (OUT + 11) = (F.nOut : ℤ) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h11, -⟩ := h
  exact h11

lemma sr2lcmS2_frameAt_nCls {numR numJ nP : ℕ} {μ : ℕ → ℤ} {OUT : ℕ}
    {menu : List (List IncFactor × ℕ)} {F : Sr2lcFrame numR numJ nP}
    (h : Sr2lcFrameAt μ OUT menu F) : μ (OUT + 9) = (F.nCls : ℤ) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h9, -⟩ := h
  exact h9

/-- A stored frame takes at least its 12 header words. -/
lemma sr2lcmS2_frameLoc_len {numR numJ nP : ℕ} {μ : ℕ → ℤ} {OUT END : ℕ}
    {menu : List (List IncFactor × ℕ)} {F : Sr2lcFrame numR numJ nP}
    (h : Sr2lcFrameLoc μ OUT END menu F) : OUT + 12 ≤ END := by
  by_contra hlt
  rw [not_le] at hlt
  have h1 := sr2lcmS2_frameAt_nOut (h μ fun _ _ _ => rfl)
  have h2 := sr2lcmS2_frameAt_nOut (h (Function.update μ (OUT + 11) (μ (OUT + 11) + 1))
    fun a _ ha2 => by rw [Function.update_of_ne (by omega)])
  rw [Function.update_self] at h2
  omega

lemma sr2lcmS2_frameLoc_nCls {numR numJ nP : ℕ} {μ : ℕ → ℤ} {OUT END : ℕ}
    {menu : List (List IncFactor × ℕ)} {F : Sr2lcFrame numR numJ nP}
    (h : Sr2lcFrameLoc μ OUT END menu F) : μ (OUT + 9) = (F.nCls : ℤ) :=
  sr2lcmS2_frameAt_nCls (h μ fun _ _ _ => rfl)

lemma sr2lcmS2_edgesAt_cls {numR numI numJ w nP : ℕ} {μ : ℕ → ℤ} {EDG CLS nb : ℕ}
    {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP}
    {etup : Sr2lcEdge numR numJ nP → ℕ} {cls : List (ℕ × List ℕ)}
    (h : Sr2lcEdgesAt μ EDG CLS nb inst π F etup cls) : μ CLS = (cls.length : ℤ) := by
  obtain ⟨_, _, _, _, _, h5, -⟩ := h
  exact h5

/-- The class count is stored inside the region. -/
lemma sr2lcmS2_edges_cls {numR numI numJ w nP : ℕ} {μ : ℕ → ℤ} {EDG CLS nb END : ℕ}
    {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP}
    {etup : Sr2lcEdge numR numJ nP → ℕ} {cls : List (ℕ × List ℕ)}
    (h : Sr2lcEdgesLoc μ EDG CLS nb END inst π F etup cls) (_hc : EDG ≤ CLS) :
    μ CLS = (cls.length : ℤ) ∧ CLS < END := by
  have h1 := sr2lcmS2_edgesAt_cls (h μ fun _ _ _ => rfl)
  refine ⟨h1, ?_⟩
  by_contra hlt
  rw [not_lt] at hlt
  have h2 := sr2lcmS2_edgesAt_cls (h (Function.update μ CLS (μ CLS + 1))
    fun a _ ha2 => by rw [Function.update_of_ne (by omega)])
  rw [Function.update_self] at h2
  omega

/-! ## 2. Transport along agreement -/

lemma sr2lcmS2_frameLoc_move {numR numJ nP : ℕ} {μ μ' : ℕ → ℤ} {OUT END : ℕ}
    {menu : List (List IncFactor × ℕ)} {F : Sr2lcFrame numR numJ nP}
    (h : Sr2lcFrameLoc μ OUT END menu F) (hag : ∀ a, OUT ≤ a → a < END → μ' a = μ a) :
    Sr2lcFrameLoc μ' OUT END menu F :=
  fun μ'' h'' => h μ'' fun a h1 h2 => (h'' a h1 h2).trans (hag a h1 h2)



lemma sr2lcmS2_dig_move {μ μ' : ℕ → ℤ} {FR : ℕ} {ds : List ℕ} (h : Sr2lcDigitsAt μ FR ds)
    (hag : ∀ a, FR ≤ a → a < FR + ds.length → μ' a = μ a) : Sr2lcDigitsAt μ' FR ds :=
  fun s hs => (hag _ (by omega) (by omega)).trans (h s hs)

lemma sr2lcmS2_phases_move {w : ℕ} {μ μ' : ℕ → ℤ} {PH n : ℕ} {ξ : ℕ → ZMod (2 ^ w)}
    (h : Sr2lcPhasesAt μ PH n ξ) (hag : ∀ a, PH ≤ a → a < PH + n → μ' a = μ a) :
    Sr2lcPhasesAt μ' PH n ξ :=
  fun c hc => (hag _ (by omega) (by omega)).trans (h c hc)

lemma sr2lcmS2_digits_len {nd rad : ℕ} (φ : Fin nd → Fin rad) : (sr2lcDigits φ).length = nd := by
  simp [sr2lcDigits]

/-! ## 3. The argument words -/

section Args

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (X : Sr2lcmCx S L)

lemma sr2lcmS2_args_getD_lt (q : ℕ) (hq : q < 14) :
    X.args.getD q 0 = (sr2lcArgs X.csr X.N X.nP X.POOL X.SLOTS).getD q 0 := by
  simp only [Sr2lcmCx.args, sr2lcArgs, List.getD_eq_getElem?_getD]
  interval_cases q <;> simp [sr2stCsrArgs]

lemma sr2lcmS2_args_14 : X.args.getD 14 0 = (X.BUCKETS : ℤ) := by
  simp [Sr2lcmCx.args, sr2stCsrArgs]

lemma sr2lcmS2_args_15 : X.args.getD 15 0 = (X.TUP : ℤ) := by
  simp [Sr2lcmCx.args, sr2stCsrArgs]

lemma sr2lcmS2_args_es (q : ℕ) (hq : q < X.es.length) :
    X.args.getD (16 + q) 0 = (X.es[q] : ℤ) := by
  simp only [Sr2lcmCx.args, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp [sr2stCsrArgs])]
  simp [sr2stCsrArgs, hq]

variable {X}

lemma sr2lcmS2_base_val {σ : State} (hloc : Sr2lcmALoc X.args (16 + X.K.m) σ.loc) :
    sr2lcmMBase.map (·.val σ) = sr2lcArgs X.csr X.N X.nP X.POOL X.SLOTS := by
  have hlen : (sr2lcArgs X.csr X.N X.nP X.POOL X.SLOTS).length = 14 := by
    simp [sr2lcArgs, sr2stCsrArgs]
  refine sr2lcmM_base_val hlen fun q hq => ?_
  rw [hloc q (by omega), sr2lcmS2_args_getD_lt X q hq, List.getD_eq_getElem _ _ (by omega)]

lemma sr2lcmS2_baseV_val {σ : State} (hloc : Sr2lcmALoc X.args (16 + X.K.m) σ.loc) {iv nPv : ℕ}
    (hiv : σ.loc iv = (nPv : ℤ)) :
    (sr2lcmMBaseV iv).map (·.val σ) = sr2lcArgs X.csr X.N nPv X.POOL X.SLOTS := by
  have e : ∀ q, q < 14 → q ≠ 11 → σ.loc q = (sr2lcArgs X.csr X.N nPv X.POOL X.SLOTS).getD q 0 := by
    intro q hq h11
    rw [hloc q (by omega), sr2lcmS2_args_getD_lt X q hq]
    simp only [sr2lcArgs, sr2stCsrArgs, List.getD_eq_getElem?_getD]
    interval_cases q <;> first | rfl | exact absurd rfl h11
  simp only [sr2lcmMBaseV, List.map_append, List.map_map, List.map_cons, List.map_nil]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, Function.comp_apply, Expr.val]
  rw [e 0 (by omega) (by omega), e 1 (by omega) (by omega), e 2 (by omega) (by omega),
    e 3 (by omega) (by omega), e 4 (by omega) (by omega), e 5 (by omega) (by omega),
    e 6 (by omega) (by omega), e 7 (by omega) (by omega), e 8 (by omega) (by omega),
    e 9 (by omega) (by omega), e 10 (by omega) (by omega), e 12 (by omega) (by omega),
    e 13 (by omega) (by omega), hiv]
  simp [sr2lcArgs, sr2stCsrArgs]

lemma sr2lcmS2_es_val {σ : State} (hes : X.es.length = X.K.m)
    (hloc : Sr2lcmALoc X.args (16 + X.K.m) σ.loc) :
    (sr2lcmMEs X.K.m).map (·.val σ) = X.es.map (fun e : ℕ => (e : ℤ)) :=
  sr2lcmM_es_val (by simp [hes]) fun q hq => by
    rw [hloc (16 + q) (by omega), sr2lcmS2_args_es X q (by omega)]
    simp

lemma sr2lcmS2_loc0 {σ : State} (hloc : Sr2lcmALoc X.args (16 + X.K.m) σ.loc) :
    σ.loc 0 = (X.N : ℤ) := by
  rw [hloc 0 (by omega)]; simp [Sr2lcmCx.args]

lemma sr2lcmS2_loc1 {σ : State} (hloc : Sr2lcmALoc X.args (16 + X.K.m) σ.loc) :
    σ.loc 1 = (X.numR : ℤ) := by
  rw [hloc 1 (by omega)]; simp [Sr2lcmCx.args]

lemma sr2lcmS2_loc3 {σ : State} (hloc : Sr2lcmALoc X.args (16 + X.K.m) σ.loc) :
    σ.loc 3 = (X.numJ : ℤ) := by
  rw [hloc 3 (by omega)]; simp [Sr2lcmCx.args]

lemma sr2lcmS2_loc4 {σ : State} (hloc : Sr2lcmALoc X.args (16 + X.K.m) σ.loc) :
    σ.loc 4 = ((2 ^ X.w : ℕ) : ℤ) := by
  rw [hloc 4 (by omega)]; simp [Sr2lcmCx.args]

lemma sr2lcmS2_loc14 {σ : State} (hloc : Sr2lcmALoc X.args (16 + X.K.m) σ.loc) :
    σ.loc 14 = (X.BUCKETS : ℤ) := by
  rw [hloc 14 (by omega), sr2lcmS2_args_14]

lemma sr2lcmS2_loc15 {σ : State} (hloc : Sr2lcmALoc X.args (16 + X.K.m) σ.loc) :
    σ.loc 15 = (X.TUP : ℤ) := by
  rw [hloc 15 (by omega), sr2lcmS2_args_15]

end Args

/-! ## 4. The doubling loop of S6 -/

theorem sr2lcmS2_dbl {lim : Limits} {P : Program} {d : ℕ} {loc mem : ℕ → ℤ} (xI SI : ℕ)
    (hxS : xI ≠ SI) (hx0 : xI ≠ 0) (hS0 : SI ≠ 0) {N K0 : ℕ} (hN : 1 ≤ N)
    (h0 : loc 0 = (N : ℤ)) (hx : loc xI = 1) (hS : loc SI = 0)
    (hw : ((2 * N + 2 + K0 * (Nat.log2 N + 1) + K0 : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d (.while (v xI <' v 0 +' k 1) (.set xI (v xI +' v xI) ;; .set SI (v SI +' k K0)))
      ⟨loc, mem⟩ (14 * (Nat.log2 N + 1) + 6)
      (fun σ' => σ'.mem = mem ∧ σ'.loc SI = ((K0 * (Nat.log2 N + 1) : ℕ) : ℤ) ∧
        ∀ q, q ≠ xI → q ≠ SI → σ'.loc q = loc q) := by
  have hpow : 2 ^ (Nat.log2 N + 1) ≤ 2 * N := by
    have := Nat.log2_self_le (n := N) (by omega)
    rw [pow_succ]; omega
  have hlt : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
  have hw1 : (1 : ℤ) ≤ lim.word := by
    have : ((1 : ℕ) : ℤ) ≤ ((2 * N + 2 + K0 * (Nat.log2 N + 1) + K0 : ℕ) : ℤ) := by
      exact_mod_cast (by omega)
    push_cast at this; omega
  have hwN : ((N + 1 : ℕ) : ℤ) ≤ lim.word := by
    have : ((N + 1 : ℕ) : ℤ) ≤ ((2 * N + 2 + K0 * (Nat.log2 N + 1) + K0 : ℕ) : ℤ) := by
      exact_mod_cast (by omega)
    omega
  refine Ends.whileConst (fun i σ => σ.mem = mem ∧ σ.loc xI = ((2 ^ i : ℕ) : ℤ) ∧
      σ.loc SI = ((K0 * i : ℕ) : ℤ) ∧ ∀ q, q ≠ xI → q ≠ SI → σ.loc q = loc q)
    (Nat.log2 N + 1) 8 ⟨rfl, by simp [hx], by simp [hS], fun _ _ _ => rfl⟩ ?_ ?_ ?_
  · rintro i ⟨loc', mem'⟩ hi ⟨hm, hxi, hSi, hq⟩
    simp only at hm hxi hSi hq
    have h0' : loc' 0 = (N : ℤ) := by rw [hq 0 (Ne.symm hx0) (Ne.symm hS0), h0]
    have hpi : 2 ^ i ≤ N := by
      have := Nat.log2_self_le (n := N) (by omega)
      exact (Nat.pow_le_pow_right (by omega) (by omega)).trans this
    have hpi' : 2 ^ (i + 1) ≤ 2 ^ (Nat.log2 N + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hKi : K0 * (i + 1) ≤ K0 * (Nat.log2 N + 1) := Nat.mul_le_mul_left _ (by omega)
    refine ⟨⟨trivial, trivial, ?_, ?_⟩, ?_, ?_⟩
    · show ((1 : ℕ) : ℤ) ≤ lim.word
      simpa using hw1
    · show |loc' 0 + ((1 : ℕ) : ℤ)| ≤ lim.word
      rw [h0', abs_le]; push_cast at hwN ⊢; constructor <;> omega
    · show loc' xI < loc' 0 + ((1 : ℕ) : ℤ)
      rw [hxi, h0']; exact_mod_cast (by omega : 2 ^ i < N + 1)
    · refine Ends.seq 4 4 (Ends.set ?_ le_rfl (Ends.set ?_ le_rfl ⟨?_, ?_, ?_, ?_⟩)) (by omega)
      · refine ⟨trivial, trivial, ?_⟩
        show |loc' xI + loc' xI| ≤ lim.word
        have e : loc' xI + loc' xI = ((2 ^ i + 2 ^ i : ℕ) : ℤ) := by rw [hxi]; push_cast; ring
        have h2 : ((2 ^ i + 2 ^ i : ℕ) : ℤ) ≤ ((2 * N + 2 + K0 * (Nat.log2 N + 1) + K0 : ℕ) : ℤ) := by
          have : 2 ^ i + 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ]; ring
          exact_mod_cast (by omega)
        rw [e, abs_of_nonneg (by positivity)]
        exact h2.trans hw
      · refine ⟨trivial, ?_, ?_⟩
        · show ((K0 : ℕ) : ℤ) ≤ lim.word
          have : ((K0 : ℕ) : ℤ) ≤ ((2 * N + 2 + K0 * (Nat.log2 N + 1) + K0 : ℕ) : ℤ) := by
            exact_mod_cast (by omega)
          omega
        · have e : Op.eval Op.add ((v SI).val ⟨Function.update loc' xI ((v xI +' v xI).val
              ⟨loc', mem'⟩), mem'⟩) ((k K0).val ⟨Function.update loc' xI ((v xI +' v xI).val
              ⟨loc', mem'⟩), mem'⟩) = ((K0 * i + K0 : ℕ) : ℤ) := by
            simp only [Expr.val, Op.eval, Function.update_of_ne (Ne.symm hxS), hSi]; push_cast; ring
          rw [e, abs_of_nonneg (by positivity)]
          have : ((K0 * i + K0 : ℕ) : ℤ) ≤ ((2 * N + 2 + K0 * (Nat.log2 N + 1) + K0 : ℕ) : ℤ) := by
            exact_mod_cast (by nlinarith)
          exact this.trans hw
      · exact hm
      · simp only [Function.update_of_ne hxS, Function.update_self, Expr.val, Op.eval, hxi]
        push_cast; ring
      · simp only [Function.update_self, Expr.val, Op.eval, Function.update_of_ne (Ne.symm hxS), hSi]
        push_cast; ring
      · intro q h1 h2
        simp only [Function.update_of_ne h1, Function.update_of_ne h2]
        exact hq q h1 h2
  · rintro ⟨loc', mem'⟩ ⟨hm, hxi, hSi, hq⟩
    simp only at hm hxi hSi hq
    have h0' : loc' 0 = (N : ℤ) := by rw [hq 0 (Ne.symm hx0) (Ne.symm hS0), h0]
    refine ⟨⟨trivial, trivial, ?_, ?_⟩, ?_, hm, hSi, hq⟩
    · show ((1 : ℕ) : ℤ) ≤ lim.word
      simpa using hw1
    · show |loc' 0 + ((1 : ℕ) : ℤ)| ≤ lim.word
      rw [h0', abs_le]; push_cast at hwN ⊢; constructor <;> omega
    · show ¬ (loc' xI < loc' 0 + ((1 : ℕ) : ℤ))
      rw [hxi, h0', not_lt]
      have : ((N + 1 : ℕ) : ℤ) ≤ ((2 ^ (Nat.log2 N + 1) : ℕ) : ℤ) := by exact_mod_cast hlt
      simpa using this
  · simp [Cond.cost, Expr.cost]; omega

/-! ## 5. The core preconditions at the input memory -/

lemma sr2lcmS2_pre0 {S : Sr2NodeSpec} {η : ℚ} {N : ℕ} {es : List ℕ} {numR numI numJ w nP : ℕ}
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} {csr : SrListCsr inst μ} {lim : Limits}
    {π : Fin numJ → Fin nP} {POOL SLOTS BUCKETS TUP : ℕ}
    (h : Sr2TallyPre S η N es inst μ csr lim π POOL SLOTS BUCKETS TUP) :
    Sr2lcPre S η N es inst μ csr lim π POOL SLOTS TUP :=
  ⟨h.dom, h.size, h.ord, h.pool, h.room, h.pool_below⟩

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
# Shared-rows 2.8532298: the core RAM, segment S6 (`ModSr2LayCoreRamSeg2S6`)

The run data `Sr2lcmS2R` and the hypotheses `Sr2lcmS2Hyp X G` of segments S6–S9, and S6 itself:
`PH := HB + numR·numJ·2^w·2^w`, `nCls := μ (OUT + 9)`, the doubling loop for `Smax`, and the
phase call (C).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The run data of segments S6–S9. The program is `(K.ram η hη).P ++ R`. -/
structure Sr2lcmS2R where
  R : Program
  I : Sr2lcmMIdx
  lim : Limits
  dp : ℕ
  needC : List ℕ → Need
  CC : ℝ
  needD : List ℕ → Need
  CD : ℝ
  εD : ℝ
  TC : ℕ
  TD : ℕ
  Lb : ℕ
  cells : ℕ

/-- The program of the run. -/
abbrev Sr2lcmS2R.P {S : Sr2NodeSpec} {L : Sr2LaySpec} (X : Sr2lcmCx S L) (G : Sr2lcmS2R) :
    Program :=
  (X.K.ram X.η X.hη X.hηm).P ++ G.R

noncomputable abbrev sr2lcmS2BoundC {S : Sr2NodeSpec} {L : Sr2LaySpec} (X : Sr2lcmCx S L)
    (CC : ℝ) (rd : Sr2lcRd X.numI X.w) (F : Sr2lcFrame X.numR X.numJ X.fam.nPv)
    (cls : List (ℕ × List ℕ)) : ℝ :=
  CC * ((sr2lcWork X.inst (X.fam.pv X.π) rd F cls.length : ℝ) +
    (F.nCls : ℝ) + ((L.np * (X.Smax + 1) ^ L.nb : ℕ) : ℝ) +
    ((L.np * (X.Smax + 1) ^ L.nb : ℕ) : ℝ) *
      ((X.w + Nat.log2 (X.N * X.numR * X.numI * X.numJ + 1) + 1 : ℕ) : ℝ))

noncomputable abbrev sr2lcmS2BoundD {S : Sr2NodeSpec} {L : Sr2LaySpec} (X : Sr2lcmCx S L)
    (CD ε : ℝ) (rd : Sr2lcRd X.numI X.w) (F : Sr2lcFrame X.numR X.numJ X.fam.nPv) : ℝ :=
  CD * ((sr2lcWork X.inst (fun j => Fin.castLE X.fam.hPv (X.π j)) rd F 0 : ℝ) +
    (F.nOut : ℝ) * (incSize F.dims F.t (2 * 2 ^ X.w) : ℝ) +
    (F.nOut : ℝ) * (2 : ℝ) ^ ((((F.ent.2 * F.t : ℕ) : ℝ)) * (incMixPrice F.ent.1 + ε)) *
      (((2 * 2 ^ X.w : ℕ) : ℝ) + 1) ^ (1 + ε))

def Sr2lcmS2HypC {S : Sr2NodeSpec} {L : Sr2LaySpec} (X : Sr2lcmCx S L) (P : Program) (iC : ℕ)
    (lim : Limits) (dp : ℕ) (needC : List ℕ → Need) (CC : ℝ) : Prop :=
  ∀ (μ : ℕ → ℤ) (csr : SrListCsr X.inst μ) (OUT FEND EDG CLS EEND HB BASE : ℕ)
    (F : Sr2lcFrame X.numR X.numJ X.fam.nPv) (etup : Sr2lcEdge X.numR X.numJ X.fam.nPv → ℕ)
    (cls : List (ℕ × List ℕ)),
    Sr2lcmBase csr lim (X.fam.pv X.π) X.POOL BASE →
    Sr2lcFrameOK X.K.menu X.inst (X.fam.pv X.π) F →
    Sr2lcFrameLoc μ OUT FEND X.K.menu F → FEND ≤ BASE →
    Sr2lcEdgesLoc μ EDG CLS L.nb EEND X.inst (X.fam.pv X.π) F etup cls → EEND ≤ BASE →
    Sr2lcmHistAt μ HB X.inst (Sr2lcRd.ofCsr csr) →
    HB + X.numR * X.numJ * (X.w + 1) * 2 ^ X.w ≤ BASE →
    F.nCls ≤ X.N ^ X.K0 → X.fam.nPv ≤ X.N ^ X.K0 →
    (∀ κ ∈ cls, κ.1 < L.np ∧ ∀ σ ∈ κ.2, σ ≤ X.Smax) →
    (needC [X.N, X.numR, X.numI, X.numJ, 2 ^ X.w, L.np, X.Smax]).Ok lim BASE dp →
    ∃ T : ℕ, (T : ℝ) ≤ sr2lcmS2BoundC X CC (Sr2lcRd.ofCsr csr) F cls ∧
      Meets lim P iC dp
        (sr2lcArgs csr X.N X.fam.nPv X.POOL X.SLOTS ++
          [(OUT : ℤ), (EDG : ℤ), (CLS : ℤ), (HB : ℤ), (BASE : ℤ), (L.np : ℤ), (X.Smax : ℤ)]) μ T
        (fun _ μ' => ∃ ξ : ℕ → ZMod (2 ^ X.w), Sr2lcPhasesAt μ' BASE F.nCls ξ ∧
          Sr2lcPhaseGood X.inst (X.fam.pv X.π) F (Sr2lcRd.ofCsr csr) etup cls ξ
            (2 * cls.dedup.length * (X.w + 1)) ∧
          ∀ a < BASE, μ' a = μ a)

def Sr2lcmS2HypD {S : Sr2NodeSpec} {L : Sr2LaySpec} (X : Sr2lcmCx S L) (P : Program) (iD : ℕ)
    (lim : Limits) (dp : ℕ) (needD : List ℕ → Need) (CD ε : ℝ) : Prop :=
  ∀ (μ : ℕ → ℤ) (csr : SrListCsr X.inst μ) (OUT FEND PH BASE : ℕ)
    (F : Sr2lcFrame X.numR X.numJ X.fam.nPv) (ξ : ℕ → ZMod (2 ^ X.w)),
    Sr2lcmBase csr lim X.π X.POOL BASE →
    (∀ a, (sr2stIn csr a ∨ (X.POOL ≤ a ∧ a < X.POOL + X.numJ)) →
      a < X.BUCKETS ∨ X.BUCKETS + 3 * (csr.eOff X.numR * X.nP) ≤ a) →
    X.BUCKETS + 3 * (csr.eOff X.numR * X.nP) ≤ OUT →
    Sr2lcFrameOK X.K.menu X.inst (fun j => Fin.castLE X.fam.hPv (X.π j)) F →
    Sr2lcFrameLoc μ OUT FEND X.K.menu F → FEND ≤ PH →
    Sr2lcPhasesAt μ PH F.nCls ξ → PH + F.nCls ≤ BASE →
    F.ent.2 * F.t ≤ X.K0 * (Nat.log2 X.N + 1) → F.t ≤ X.K0 * (Nat.log2 X.N + 1) →
    X.numR * X.numJ ≤ 2 ^ (F.ent.2 * F.t * X.K0) → X.nP ≤ X.numJ + 1 →
    X.fam.nPv ≤ X.N ^ X.K0 → F.nOut ≤ X.N ^ X.K0 → F.nCls ≤ X.N ^ X.K0 →
    (needD [X.N, X.numR, X.numI, X.numJ, 2 ^ X.w]).Ok lim BASE dp →
    ∃ T : ℕ, (T : ℝ) ≤ sr2lcmS2BoundD X CD ε (Sr2lcRd.ofCsr csr) F ∧
      Meets lim P iD dp
        (sr2lcArgs csr X.N X.nP X.POOL X.SLOTS ++
          [(X.BUCKETS : ℤ), (OUT : ℤ), (PH : ℤ), (BASE : ℤ), (X.fam.nPv : ℤ)]) μ T
        (fun _ μ' =>
          (∀ (v : Fin X.numR) (p : ℕ), csr.eOff v.val ≤ p → p < csr.eOff (v.val + 1) →
            ∀ a : Fin X.nP, Sr2Buckets μ' X.BUCKETS X.nP p a.val
              ((sr2stCnt X.inst X.π v (csr.eI p) (csr.eD p) a +
                (sr2lcFor X.inst (fun j => Fin.castLE X.fam.hPv (X.π j)) F ξ v (csr.eI p)
                  (csr.eD p) (Fin.castLE X.fam.hPv a)).card : ℕ) : ℤ)
              ((sr2stSum X.inst X.π v (csr.eI p) (csr.eD p) a +
                ∑ q ∈ sr2lcFor X.inst (fun j => Fin.castLE X.fam.hPv (X.π j)) F ξ v (csr.eI p)
                  (csr.eD p) (Fin.castLE X.fam.hPv a), q.2.1.val : ℕ) : ℤ)) ∧
          (∀ p < csr.eOff X.numR, ∀ a : Fin X.nP,
            μ' (X.BUCKETS + 3 * (p * X.nP + a.val) + 1) ≤ lim.word ∧
              μ' (X.BUCKETS + 3 * (p * X.nP + a.val) + 2) ≤ lim.word) ∧
          ∀ a < BASE, (a < X.BUCKETS ∨ X.BUCKETS + 3 * (csr.eOff X.numR * X.nP) ≤ a) →
            μ' a = μ a)

/-- **Hypotheses of segments S6–S9.** -/
structure Sr2lcmS2Hyp {S : Sr2NodeSpec} {L : Sr2LaySpec} (X : Sr2lcmCx S L) (G : Sr2lcmS2R) :
    Prop where
  ok : ∃ (η' : ℚ) (C0 : ℝ), Sr2lcFamOK S L X.K.menu X.N X.es η' C0 X.K0 X.inst X.π
    (Sr2lcRd.ofCsr X.csr) X.fam
  pre : Sr2TallyPre S X.η X.N X.es X.inst X.μ0 X.csr G.lim X.π X.POOL X.SLOTS X.BUCKETS X.TUP
  hN : 1 ≤ X.N
  hes : X.es.length = X.K.m
  iTu : G.I.iTu = (X.K.ram X.η X.hη X.hηm).iTups
  hC : Sr2lcmS2HypC X (Sr2lcmS2R.P X G) G.I.iC G.lim (G.dp + 1) G.needC G.CC
  hD : Sr2lcmS2HypD X (Sr2lcmS2R.P X G) G.I.iD G.lim (G.dp + 1) G.needD G.CD G.εD
  hCopy : (Sr2lcmS2R.P X G)[G.I.iCopy]? = some sr2lcmECopyBody
  hTC : ∀ φ, X.Good φ → sr2lcmS2BoundC X G.CC (Sr2lcRd.ofCsr X.csr) (X.fam.frame φ) (X.cls0 φ) ≤
    (G.TC : ℝ)
  hTD : ∀ φ, X.Good φ → sr2lcmS2BoundD X G.CD G.εD (Sr2lcRd.ofCsr X.csr) (X.fam.frame φ) ≤
    (G.TD : ℝ)
  hLb : ∀ φ, X.Good φ → (X.fam.tups φ sr2lcξ0).length ≤ G.Lb
  dp : G.dp < G.lim.depth
  Cw : ((G.needC [X.N, X.numR, X.numI, X.numJ, 2 ^ X.w, L.np, X.Smax]).word : ℤ) ≤ G.lim.word
  Cd : G.dp + 1 + (G.needC [X.N, X.numR, X.numI, X.numJ, 2 ^ X.w, L.np, X.Smax]).depth ≤
    G.lim.depth
  Dw : ((G.needD [X.N, X.numR, X.numI, X.numJ, 2 ^ X.w]).word : ℤ) ≤ G.lim.word
  Dd : G.dp + 1 + (G.needD [X.N, X.numR, X.numI, X.numJ, 2 ^ X.w]).depth ≤ G.lim.depth
  Kw : (X.kneed.word : ℤ) ≤ G.lim.word
  Kd : G.dp + 1 + X.kneed.depth ≤ G.lim.depth
  sw : (G.lim.space : ℤ) ≤ G.lim.word
  word : ((2 * X.N + 2 + X.Smax + X.K0 + L.np + 16 : ℕ) : ℤ) ≤ G.lim.word
  spC : X.TUP + X.offPH + (G.needC [X.N, X.numR, X.numI, X.numJ, 2 ^ X.w, L.np, X.Smax]).cells ≤
    G.lim.space
  spD : ∀ φ, X.Good φ →
    X.TUP + X.offBB φ + (G.needD [X.N, X.numR, X.numI, X.numJ, 2 ^ X.w]).cells ≤ G.lim.space
  spTE : ∀ σ φ FEND CLS EEND, Sr2lcmS5 X σ φ FEND CLS EEND → X.TUP + X.offTE φ ≤ G.lim.space
  cellsTE : ∀ σ φ FEND CLS EEND, Sr2lcmS5 X σ φ FEND CLS EEND → X.offTE φ ≤ G.cells

/-- **The state after S6.** Phases `ξ` at `PH`, good for the class tests. -/
structure Sr2lcmS6 {S : Sr2NodeSpec} {L : Sr2LaySpec} (X : Sr2lcmCx S L) (G : Sr2lcmS2R)
    (σ : State) (φ : Fin X.fam.nd → Fin X.fam.rad) (ξ : ℕ → ZMod (2 ^ X.w))
    (FEND CLS PH : ℕ) : Prop where
  good : X.Good φ
  loc : Sr2lcmALoc X.args (16 + X.K.m) σ.loc
  lnPv : σ.loc X.lc.nPv = (X.fam.nPv : ℤ)
  lFR : σ.loc X.lc.FR = ((X.TUP + 4 : ℕ) : ℤ)
  lOUT : σ.loc X.lc.OUT = ((X.TUP + 4 + X.fam.nd : ℕ) : ℤ)
  lCLS : σ.loc X.lc.CLS = (CLS : ℤ)
  lPH : σ.loc X.lc.PH = (PH : ℤ)
  lnCls : σ.loc X.lc.nCls = ((X.fam.frame φ).nCls : ℤ)
  hFEND : X.TUP + 4 + X.fam.nd ≤ FEND
  hFC : FEND < CLS
  hCP : CLS < PH
  hPH : PH ≤ X.TUP + X.offPH
  spTE : X.TUP + X.offTE φ ≤ G.lim.space
  cellsTE : X.offTE φ ≤ G.cells
  dig : Sr2lcDigitsAt σ.mem (X.TUP + 4) (sr2lcDigits φ)
  frame : Sr2lcFrameLoc σ.mem (X.TUP + 4 + X.fam.nd) FEND X.K.menu (X.fam.frame φ)
  mCLS : σ.mem CLS = ((X.fam.tups φ sr2lcξ0).length : ℤ)
  phases : Sr2lcPhasesAt σ.mem PH (X.fam.frame φ).nCls ξ
  pgood : Sr2lcPhaseGood X.inst (X.fam.pv X.π) (X.fam.frame φ) (Sr2lcRd.ofCsr X.csr)
    (X.fam.etup φ) (X.cls0 φ) ξ (2 * (X.cls0 φ).dedup.length * (X.w + 1))
  keep : ∀ a < X.TUP, σ.mem a = X.μ0 a

/-- The time of S6. -/
def sr2lcmS2T6 (TC N : ℕ) : ℕ := TC + 14 * (Nat.log2 N + 1) + 50

/-- `|x| ≤ word` for a natural below the space. -/
lemma sr2lcmS2_abs_nat {lim : Limits} {a : ℕ} (h : a ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    |(a : ℤ)| ≤ lim.word := by
  rw [abs_of_nonneg (by positivity)]; exact (by exact_mod_cast h : (a : ℤ) ≤ lim.space).trans hsw

lemma sr2lcmS2_argsC_cost (iv a b c d e np s : ℕ) :
    ((sr2lcmMBaseV iv ++ [v a, v b, v c, v d, v e, k np, v s]).map Expr.cost).sum = 21 := by
  simp [sr2lcmMBaseV, List.range_succ, Expr.cost]

/-- **Segment S6.** From the state after S5: `PH`, `nCls`, `Smax`, and the phases at `PH`. -/
theorem sr2lcmSeg6_ends {S : Sr2NodeSpec} {L : Sr2LaySpec} {X : Sr2lcmCx S L} {G : Sr2lcmS2R}
    (H : Sr2lcmS2Hyp X G) {σ : State} {φ : Fin X.fam.nd → Fin X.fam.rad} {FEND CLS EEND : ℕ}
    (h5 : Sr2lcmS5 X σ φ FEND CLS EEND) :
    Ends G.lim (Sr2lcmS2R.P X G) G.dp (sr2lcmMS6 G.I X.K.m L.np X.K0) σ (sr2lcmS2T6 G.TC X.N)
      (fun σ' => ∃ ξ PH, Sr2lcmS6 X G σ' φ ξ FEND CLS PH) := by
  obtain ⟨loc, mem⟩ := σ
  obtain ⟨η', C0, hok⟩ := H.ok
  have hspTE := H.spTE _ _ _ _ _ h5
  have hcellsTE := H.cellsTE _ _ _ _ _ h5
  have hloc := h5.loc
  have hg := h5.good
  simp only at hloc
  -- the layout
  set m := X.K.m with hm
  have lnPv : loc (16 + m + 19) = (X.fam.nPv : ℤ) := h5.lnPv
  have lFR : loc (16 + m + 3) = ((X.TUP + 4 : ℕ) : ℤ) := h5.lFR
  have lOUT : loc (16 + m + 4) = ((X.TUP + 4 + X.fam.nd : ℕ) : ℤ) := h5.lOUT
  have lEDG : loc (16 + m + 6) = ((FEND + 1 : ℕ) : ℤ) := h5.lEDG
  have lCLS : loc (16 + m + 8) = (CLS : ℤ) := h5.lCLS
  have lHB : loc (16 + m + 9) = (EEND : ℤ) := h5.lHB
  have l0 := sr2lcmS2_loc0 (σ := ⟨loc, mem⟩) hloc
  have l1 := sr2lcmS2_loc1 (σ := ⟨loc, mem⟩) hloc
  have l3 := sr2lcmS2_loc3 (σ := ⟨loc, mem⟩) hloc
  have l4 := sr2lcmS2_loc4 (σ := ⟨loc, mem⟩) hloc
  simp only at l0 l1 l3 l4
  have hF12 := sr2lcmS2_frameLoc_len h5.frame
  obtain ⟨hmCLS, hCE⟩ := sr2lcmS2_edges_cls h5.edges h5.hCLS
  have hnCls := sr2lcmS2_frameLoc_nCls h5.frame
  have hFEND' := h5.hFEND'
  have hEEND' := h5.hEEND'
  have hCLS1 := h5.hCLS
  obtain ⟨A, hA⟩ : ∃ A, X.numR * X.numJ = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, A * 2 ^ X.w = B := ⟨_, rfl⟩
  obtain ⟨Cq, hCq⟩ : ∃ Cq, B * 2 ^ X.w = Cq := ⟨_, rfl⟩
  have hAB : A ≤ B := by rw [← hB]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hBC : B ≤ Cq := by rw [← hCq]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hoff : X.offPH = 4 + X.fam.nd + 2 * X.kc + 1 + Cq := by
    simp only [Sr2lcmCx.offPH, hA, hB, hCq]
  obtain ⟨PH, hPH⟩ : ∃ PH, EEND + Cq = PH := ⟨_, rfl⟩
  have hPHo : PH ≤ X.TUP + X.offPH := by omega
  have hspC := H.spC
  have hsw := H.sw
  have hword := H.word
  have hPHs : PH ≤ G.lim.space := by omega
  have hw16 : ((16 : ℕ) : ℤ) ≤ G.lim.word := le_trans (by exact_mod_cast (by omega)) hword
  have hnp : ((L.np : ℕ) : ℤ) ≤ G.lim.word := le_trans (by exact_mod_cast (by omega)) hword
  have hHB : EEND + X.numR * X.numJ * (X.w + 1) * 2 ^ X.w ≤ PH := by
    have hw1 : X.w + 1 ≤ 2 ^ X.w := Nat.lt_two_pow_self
    have : A * (X.w + 1) * 2 ^ X.w ≤ Cq := by
      rw [← hCq, ← hB]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw1)
    rw [hA]; omega
  have eA : (↑X.numR * ↑X.numJ : ℤ) = (A : ℤ) := by rw [← hA]; push_cast; ring
  have eB : (↑X.numR * ↑X.numJ * ((2 ^ X.w : ℕ) : ℤ) : ℤ) = (B : ℤ) := by
    rw [← hB, ← hA]; push_cast; ring
  have eC : (↑X.numR * ↑X.numJ * ((2 ^ X.w : ℕ) : ℤ) * ((2 ^ X.w : ℕ) : ℤ) : ℤ) = (Cq : ℤ) := by
    rw [← hCq, ← hB, ← hA]; push_cast; ring
  -- the program
  simp only [sr2lcmMS6, Sr2lcmML.PH, Sr2lcmML.HB, Sr2lcmML.nCls, Sr2lcmML.OUT, Sr2lcmML.Smax,
    Sr2lcmML.x, Sr2lcmML.nPv, Sr2lcmML.EDG, Sr2lcmML.CLS, Sr2lcmML.dummy]
  -- the loop and the call, from the locals after the four assignments
  suffices hrest : ∀ loc4 : ℕ → ℤ, (∀ q, q < 16 + m + 10 ∨ 16 + m + 13 < q → loc4 q = loc q) →
      loc4 (16 + m + 10) = (PH : ℤ) → loc4 (16 + m + 11) = ((X.fam.frame φ).nCls : ℤ) →
      loc4 (16 + m + 12) = 0 → loc4 (16 + m + 13) = 1 →
      Ends G.lim (Sr2lcmS2R.P X G) G.dp
        (.while (v (16 + m + 13) <' v 0 +' k 1)
          (.set (16 + m + 13) (v (16 + m + 13) +' v (16 + m + 13)) ;;
            .set (16 + m + 12) (v (16 + m + 12) +' k X.K0)) ;;
         .call G.I.iC (sr2lcmMBaseV (16 + m + 19) ++ [v (16 + m + 4), v (16 + m + 6),
            v (16 + m + 8), v (16 + m + 9), v (16 + m + 10), k L.np, v (16 + m + 12)])
          (16 + m + 18))
        ⟨loc4, mem⟩ (G.TC + 14 * (Nat.log2 X.N + 1) + 31)
        (fun σ' => ∃ ξ PH, Sr2lcmS6 X G σ' φ ξ FEND CLS PH) by
    have ev1 : (v (16 + m + 9) +' v 1 *' v 3 *' v 4 *' v 4).val ⟨loc, mem⟩ = (PH : ℤ) := by
      simp only [Expr.val, Op.eval, lHB, l1, l3, l4]; rw [eC, ← hPH]; push_cast; ring
    refine Ends.setThen ?_ ?_ (by simp only [Expr.cost, sr2lcmS2T6]; omega)
    rotate_left
    · refine ⟨trivial, ⟨⟨⟨trivial, trivial, ?_⟩, trivial, ?_⟩, trivial, ?_⟩, ?_⟩
      · simp only [Expr.val, Op.eval, l1, l3]; rw [eA]
        exact sr2lcmS2_abs_nat (a := A) (by omega) hsw
      · simp only [Expr.val, Op.eval, l1, l3, l4]; rw [eB]
        exact sr2lcmS2_abs_nat (a := B) (by omega) hsw
      · simp only [Expr.val, Op.eval, l1, l3, l4]; rw [eC]
        exact sr2lcmS2_abs_nat (a := Cq) (by omega) hsw
      · show |Expr.val _ (v (16 + m + 9) +' v 1 *' v 3 *' v 4 *' v 4)| ≤ _
        rw [ev1]; exact sr2lcmS2_abs_nat hPHs hsw
    rw [ev1]
    have ev2 : (Expr.load (v (16 + m + 4) +' k 9)).val
        ⟨Function.update loc (16 + m + 10) (PH : ℤ), mem⟩ = ((X.fam.frame φ).nCls : ℤ) := by
      simp only [Expr.val, Op.eval, Function.update_of_ne (show 16 + m + 4 ≠ 16 + m + 10 by omega),
        lOUT]
      rw [show ((X.TUP + 4 + X.fam.nd : ℕ) : ℤ) + ((9 : ℕ) : ℤ) =
        ((X.TUP + 4 + X.fam.nd + 9 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
      exact hnCls
    refine Ends.setThen ?_ ?_ (by simp only [Expr.cost, sr2lcmS2T6]; omega)
    rotate_left
    · refine ⟨⟨trivial, le_trans (by exact_mod_cast (by omega)) hw16, ?_⟩, ?_⟩
      · simp only [Expr.val, Op.eval,
          Function.update_of_ne (show 16 + m + 4 ≠ 16 + m + 10 by omega), lOUT]
        exact_mod_cast sr2lcmS2_abs_nat (a := X.TUP + 4 + X.fam.nd + 9) (by omega) hsw
      · simp only [Expr.val, Op.eval,
          Function.update_of_ne (show 16 + m + 4 ≠ 16 + m + 10 by omega), lOUT, Limits.Addr]
        constructor <;> push_cast <;> omega
    rw [ev2]
    refine Ends.setThen (Ends.setThen ((hrest _ ?_ ?_ ?_ ?_ ?_).mono ?_ fun _ h => h) ?_
      (by simp only [Expr.cost, sr2lcmS2T6]; omega)) ?_ (by simp only [Expr.cost, sr2lcmS2T6]; omega)
    · intro q hq
      simp only [Expr.val]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · simp only [Expr.val]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
    · simp only [Expr.val]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]
    · simp only [Expr.val]
      rw [Function.update_of_ne (by omega), Function.update_self]; rfl
    · simp only [Expr.val, Function.update_self]; rfl
    · simp only [sr2lcmS2T6, Expr.cost]; omega
    · exact le_trans (by exact_mod_cast (by omega)) hw16
    · exact le_trans (by exact_mod_cast (by omega)) hw16
  intro loc4 h4 h4PH h4nC h4S h4x
  have hdbl := sr2lcmS2_dbl (lim := G.lim) (P := Sr2lcmS2R.P X G) (d := G.dp) (mem := mem)
    (16 + m + 13) (16 + m + 12) (by omega) (by omega) (by omega) (K0 := X.K0) H.hN
    (by rw [h4 0 (by omega), l0]) h4x h4S
    (le_trans (by exact_mod_cast (by simp only [Sr2lcmCx.Smax]; omega)) hword)
  refine Ends.pieceThen hdbl ?_ (by omega)
  rintro ⟨loc', mem'⟩ ⟨hmm, hS', hq'⟩
  simp only at hmm hS' hq'
  subst mem'
  have h' : ∀ q, q < 16 + m + 12 ∨ 16 + m + 13 < q → loc' q = loc4 q := fun q hq =>
    hq' q (by omega) (by omega)
  have hloc' : Sr2lcmALoc X.args (16 + X.K.m) loc' := fun q hq => by
    rw [h' q (by omega), h4 q (by omega)]; exact hloc q hq
  -- the call
  have hP0 := sr2lcmS2_pre0 H.pre
  have hkeep : ∀ a < X.TUP, mem a = X.μ0 a := h5.keep
  have hPre := sr2lcmPreMove_pre hP0 hkeep (show X.TUP ≤ PH by omega)
  have hbase : Sr2lcmBase (sr2lcmPreMove hP0 hkeep) G.lim (X.fam.pv X.π) X.POOL PH :=
    ⟨hPre.room, fun j => by rw [hPre.pool.1 j]; simp [Sr2lcFam.pv], hPre.pool_below⟩
  have hcls : ∀ κ ∈ X.cls0 φ, κ.1 < L.np ∧ ∀ σ ∈ κ.2, σ ≤ X.Smax := by
    intro κ hκ
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hκ
    exact ⟨hok.pop_lt φ hg _ c hc, hok.sig_le φ hg _ c hc⟩
  obtain ⟨T, hTb, hM⟩ := H.hC mem (sr2lcmPreMove hP0 hkeep) (X.TUP + 4 + X.fam.nd) FEND
    (FEND + 1) CLS EEND EEND PH (X.fam.frame φ) (X.fam.etup φ) (X.cls0 φ) hbase
    (hok.frame φ hg) h5.frame (by omega) h5.edges (by omega) h5.hist hHB
    (hok.sz.2.2.1 φ hg).1 hok.sz.2.2.2 hcls ⟨H.Cw, by omega, hsw, H.Cd⟩
  have hTT : T ≤ G.TC := by
    have := hTb.trans (H.hTC φ hg); exact_mod_cast this
  have v4 : loc' (16 + m + 4) = ((X.TUP + 4 + X.fam.nd : ℕ) : ℤ) := by
    rw [h' _ (by omega), h4 _ (by omega), lOUT]
  have v6 : loc' (16 + m + 6) = ((FEND + 1 : ℕ) : ℤ) := by
    rw [h' _ (by omega), h4 _ (by omega), lEDG]
  have v8 : loc' (16 + m + 8) = (CLS : ℤ) := by
    rw [h' _ (by omega), h4 _ (by omega), lCLS]
  have v9 : loc' (16 + m + 9) = (EEND : ℤ) := by
    rw [h' _ (by omega), h4 _ (by omega), lHB]
  have v10 : loc' (16 + m + 10) = (PH : ℤ) := by
    rw [h' _ (by omega), h4PH]
  have v11 : loc' (16 + m + 11) = ((X.fam.frame φ).nCls : ℤ) := by
    rw [h' _ (by omega), h4nC]
  have v19 : loc' (16 + m + 19) = (X.fam.nPv : ℤ) := by
    rw [h' _ (by omega), h4 _ (by omega), lnPv]
  refine Ends.callLast (hM.mono_time hTT) ?_ ⟨?_, ?_⟩ H.dp ?_
  · rintro r μ' ⟨ξ, hph, hpg, hkeep'⟩
    have u : ∀ q, q ≠ 16 + m + 18 → Function.update loc' (16 + m + 18) r q = loc' q :=
      fun q hq => Function.update_of_ne hq _ _
    refine ⟨ξ, PH,
      { good := hg
        loc := fun q hq => by
          show Function.update loc' (16 + m + 18) r q = _
          rw [u q (by omega)]; exact hloc' q hq
        lnPv := by show Function.update loc' (16 + m + 18) r (16 + m + 19) = _; rw [u _ (by omega), v19]
        lFR := by
          show Function.update loc' (16 + m + 18) r (16 + m + 3) = _
          rw [u _ (by omega), h' _ (by omega), h4 _ (by omega), lFR]
        lOUT := by show Function.update loc' (16 + m + 18) r (16 + m + 4) = _; rw [u _ (by omega), v4]
        lCLS := by show Function.update loc' (16 + m + 18) r (16 + m + 8) = _; rw [u _ (by omega), v8]
        lPH := by show Function.update loc' (16 + m + 18) r (16 + m + 10) = _; rw [u _ (by omega), v10]
        lnCls := by
          show Function.update loc' (16 + m + 18) r (16 + m + 11) = _; rw [u _ (by omega), v11]
        hFEND := h5.hFEND
        hFC := by omega
        hCP := by omega
        hPH := hPHo
        spTE := hspTE
        cellsTE := hcellsTE
        dig := sr2lcmS2_dig_move h5.dig fun a _ h2 => by
          rw [sr2lcmS2_digits_len] at h2; exact hkeep' a (by omega)
        frame := sr2lcmS2_frameLoc_move h5.frame fun a _ h2 => hkeep' a (by omega)
        mCLS := by
          show μ' CLS = _
          rw [hkeep' CLS (by omega)]; rw [show mem CLS = _ from hmCLS]; simp [Sr2lcmCx.cls0]
        phases := hph
        pgood := hpg
        keep := fun a ha => (hkeep' a (by omega)).trans (hkeep a ha) }⟩
  · intro e he
    simp only [sr2lcmMBaseV, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with (⟨q, -, rfl⟩ | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | trivial | exact hnp
  · rw [List.map_append, sr2lcmS2_baseV_val (σ := ⟨loc', mem⟩) hloc' v19]
    simp only [List.map_cons, List.map_nil, Expr.val, v4, v6, v8, v9, v10, hS']
    rfl
  · rw [sr2lcmS2_argsC_cost]; omega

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
# Shared-rows 2.8532298: the core RAM, segments S7 and S8 (`ModSr2LayCoreRamSeg2S78`)

* S7: `BB := PH + nCls`, then the bins call (D): the buckets hold own plus foreign.
* S8: `lenT := μ CLS`, `TUP2 := BB + 1 + 16·lenT`, then the kind's `wTups` at `TUP2`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The bucket post of the bins step, at the run's frame `φ` and phases `ξ`. -/
def Sr2lcmS2Buck {S : Sr2NodeSpec} {L : Sr2LaySpec} (X : Sr2lcmCx S L) (lim : Limits)
    (φ : Fin X.fam.nd → Fin X.fam.rad) (ξ : ℕ → ZMod (2 ^ X.w)) (μ' : ℕ → ℤ) : Prop :=
  (∀ (v : Fin X.numR) (p : ℕ), X.csr.eOff v.val ≤ p → p < X.csr.eOff (v.val + 1) →
    ∀ a : Fin X.nP, Sr2Buckets μ' X.BUCKETS X.nP p a.val
      ((sr2stCnt X.inst X.π v (X.csr.eI p) (X.csr.eD p) a +
        (sr2lcFor X.inst (X.fam.pv X.π) (X.fam.frame φ) ξ v (X.csr.eI p) (X.csr.eD p)
          (X.fam.box a)).card : ℕ) : ℤ)
      ((sr2stSum X.inst X.π v (X.csr.eI p) (X.csr.eD p) a +
        ∑ q ∈ sr2lcFor X.inst (X.fam.pv X.π) (X.fam.frame φ) ξ v (X.csr.eI p) (X.csr.eD p)
          (X.fam.box a), q.2.1.val : ℕ) : ℤ)) ∧
  (∀ p < X.csr.eOff X.numR, ∀ a : Fin X.nP,
    μ' (X.BUCKETS + 3 * (p * X.nP + a.val) + 1) ≤ lim.word ∧
      μ' (X.BUCKETS + 3 * (p * X.nP + a.val) + 2) ≤ lim.word)

/-- The bucket region. -/
abbrev Sr2lcmS2Out {S : Sr2NodeSpec} {L : Sr2LaySpec} (X : Sr2lcmCx S L) (a : ℕ) : Prop :=
  a < X.BUCKETS ∨ X.BUCKETS + 3 * (X.csr.eOff X.numR * X.nP) ≤ a

lemma sr2lcmS2Buck_move {S : Sr2NodeSpec} {L : Sr2LaySpec} {X : Sr2lcmCx S L} {lim : Limits}
    {φ : Fin X.fam.nd → Fin X.fam.rad} {ξ : ℕ → ZMod (2 ^ X.w)} {μ μ' : ℕ → ℤ}
    (h : Sr2lcmS2Buck X lim φ ξ μ) (hag : ∀ a < X.TUP, μ' a = μ a)
    (hb : X.BUCKETS + 3 * (X.csr.eOff X.numR * X.nP) ≤ X.TUP) : Sr2lcmS2Buck X lim φ ξ μ' := by
  obtain ⟨h1, h2⟩ := h
  have hlt : ∀ p < X.csr.eOff X.numR, ∀ a : Fin X.nP, X.BUCKETS + 3 * (p * X.nP + a.val) + 2 <
      X.TUP := by
    intro p hp a
    have : (p * X.nP + a.val) + 1 ≤ X.csr.eOff X.numR * X.nP := by
      have := a.isLt
      calc p * X.nP + a.val + 1 ≤ p * X.nP + X.nP := by omega
        _ = (p + 1) * X.nP := by ring
        _ ≤ X.csr.eOff X.numR * X.nP := Nat.mul_le_mul_right _ hp
    omega
  have hle : ∀ (v : Fin X.numR) (p : ℕ), p < X.csr.eOff (v.val + 1) → p < X.csr.eOff X.numR := by
    intro v p hp
    have hmono : ∀ i j, i ≤ j → j ≤ X.numR → X.csr.eOff i ≤ X.csr.eOff j := by
      intro i j hij hj
      induction j, hij using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih => exact (ih (by omega)).trans (X.csr.heOff_mono j (by omega))
    exact lt_of_lt_of_le hp (hmono _ _ (by omega) (by omega))
  refine ⟨fun v p h1' h2' a => ?_, fun p hp a => ?_⟩
  · obtain ⟨e0, e1, e2⟩ := h1 v p h1' h2' a
    have := hlt p (hle v p h2') a
    refine ⟨?_, ?_, ?_⟩
    · rw [hag _ (by omega)]; exact e0
    · rw [hag _ (by omega)]; exact e1
    · rw [hag _ (by omega)]; exact e2
  · have := hlt p hp a
    rw [hag _ (by omega), hag _ (by omega)]
    exact h2 p hp a

/-- **The state after S7.** -/
structure Sr2lcmS7 {S : Sr2NodeSpec} {L : Sr2LaySpec} (X : Sr2lcmCx S L) (G : Sr2lcmS2R)
    (σ : State) (φ : Fin X.fam.nd → Fin X.fam.rad) (ξ : ℕ → ZMod (2 ^ X.w)) (CLS PH : ℕ) :
    Prop where
  good : X.Good φ
  loc : Sr2lcmALoc X.args (16 + X.K.m) σ.loc
  lFR : σ.loc X.lc.FR = ((X.TUP + 4 : ℕ) : ℤ)
  lCLS : σ.loc X.lc.CLS = (CLS : ℤ)
  lPH : σ.loc X.lc.PH = (PH : ℤ)
  lBB : σ.loc X.lc.BB = ((PH + (X.fam.frame φ).nCls : ℕ) : ℤ)
  hFC : X.TUP + 4 + X.fam.nd < CLS
  hCP : CLS < PH
  hPH : PH ≤ X.TUP + X.offPH
  spTE : X.TUP + X.offTE φ ≤ G.lim.space
  cellsTE : X.offTE φ ≤ G.cells
  dig : Sr2lcDigitsAt σ.mem (X.TUP + 4) (sr2lcDigits φ)
  mCLS : σ.mem CLS = ((X.fam.tups φ sr2lcξ0).length : ℤ)
  phases : Sr2lcPhasesAt σ.mem PH (X.fam.frame φ).nCls ξ
  pgood : Sr2lcPhaseGood X.inst (X.fam.pv X.π) (X.fam.frame φ) (Sr2lcRd.ofCsr X.csr)
    (X.fam.etup φ) (X.cls0 φ) ξ (2 * (X.cls0 φ).dedup.length * (X.w + 1))
  buck : Sr2lcmS2Buck X G.lim φ ξ σ.mem
  keep : ∀ a < X.TUP, Sr2lcmS2Out X a → σ.mem a = X.μ0 a

lemma sr2lcmS2_argsD_cost (a b c d e : ℕ) :
    ((sr2lcmMBase ++ [v a, v b, v c, v d, v e]).map Expr.cost).sum = 19 := by
  simp [sr2lcmMBase, List.range_succ, Expr.cost]

lemma sr2lcmS2_argsT_cost (a b c m : ℕ) :
    ((sr2lcmMBase ++ [v a, v b, v c] ++ sr2lcmMEs m).map Expr.cost).sum = 17 + m := by
  rw [List.map_append, List.sum_append, sr2lcmM_es_cost]
  simp [sr2lcmMBase, List.range_succ, Expr.cost]

/-- **Segment S7.** The bins call. -/
theorem sr2lcmSeg7_ends {S : Sr2NodeSpec} {L : Sr2LaySpec} {X : Sr2lcmCx S L} {G : Sr2lcmS2R}
    (H : Sr2lcmS2Hyp X G) {σ : State} {φ : Fin X.fam.nd → Fin X.fam.rad}
    {ξ : ℕ → ZMod (2 ^ X.w)} {FEND CLS PH : ℕ} (h6 : Sr2lcmS6 X G σ φ ξ FEND CLS PH) :
    Ends G.lim (Sr2lcmS2R.P X G) G.dp (sr2lcmMS7 G.I X.K.m) σ (G.TD + 25)
      (fun σ' => Sr2lcmS7 X G σ' φ ξ CLS PH) := by
  obtain ⟨loc, mem⟩ := σ
  obtain ⟨η', C0, hok⟩ := H.ok
  have hloc := h6.loc
  have hg := h6.good
  simp only at hloc
  set m := X.K.m with hm
  have lnPv : loc (16 + m + 19) = (X.fam.nPv : ℤ) := h6.lnPv
  have lFR : loc (16 + m + 3) = ((X.TUP + 4 : ℕ) : ℤ) := h6.lFR
  have lOUT : loc (16 + m + 4) = ((X.TUP + 4 + X.fam.nd : ℕ) : ℤ) := h6.lOUT
  have lCLS : loc (16 + m + 8) = (CLS : ℤ) := h6.lCLS
  have lPH : loc (16 + m + 10) = (PH : ℤ) := h6.lPH
  have lnC : loc (16 + m + 11) = ((X.fam.frame φ).nCls : ℤ) := h6.lnCls
  have l14 := sr2lcmS2_loc14 (σ := ⟨loc, mem⟩) hloc
  simp only at l14
  have hFEND := h6.hFEND
  have hFC := h6.hFC
  have hCP := h6.hCP
  have hPH := h6.hPH
  have hsw := H.sw
  have hspD := H.spD φ hg
  have hBBs : PH + (X.fam.frame φ).nCls ≤ G.lim.space := by
    simp only [Sr2lcmCx.offBB] at hspD; omega
  have hbb := H.pre.buck_below
  simp only [sr2lcmMS7, Sr2lcmML.BB, Sr2lcmML.PH, Sr2lcmML.nCls, Sr2lcmML.OUT, Sr2lcmML.nPv,
    Sr2lcmML.dummy]
  have ev : (v (16 + m + 10) +' v (16 + m + 11)).val ⟨loc, mem⟩ =
      ((PH + (X.fam.frame φ).nCls : ℕ) : ℤ) := by
    simp only [Expr.val, Op.eval, lPH, lnC]; push_cast; ring
  refine Ends.setThen ?_ ⟨trivial, trivial, by
    simp only [Expr.val, Op.eval, lPH, lnC]
    exact_mod_cast sr2lcmS2_abs_nat (a := PH + (X.fam.frame φ).nCls) hBBs hsw⟩
    (by simp only [Expr.cost]; omega)
  rw [ev]
  set BB := PH + (X.fam.frame φ).nCls with hBB
  set loc1 := Function.update loc (16 + m + 14) (BB : ℤ) with hl1def
  have u : ∀ q, q ≠ 16 + m + 14 → loc1 q = loc q := fun q hq => Function.update_of_ne hq _ _
  have hloc1 : Sr2lcmALoc X.args (16 + X.K.m) loc1 := fun q hq => by
    rw [u q (by omega)]; exact hloc q hq
  -- the call
  have hP0 := sr2lcmS2_pre0 H.pre
  have hkeep : ∀ a < X.TUP, mem a = X.μ0 a := h6.keep
  have hPre := sr2lcmPreMove_pre hP0 hkeep (show X.TUP ≤ BB by omega)
  have hbase : Sr2lcmBase (sr2lcmPreMove hP0 hkeep) G.lim X.π X.POOL BB :=
    ⟨hPre.room, hPre.pool.1, hPre.pool_below⟩
  have hDspace : BB + (G.needD [X.N, X.numR, X.numI, X.numJ, 2 ^ X.w]).cells ≤ G.lim.space := by
    simp only [Sr2lcmCx.offBB] at hspD; omega
  obtain ⟨T, hTb, hM⟩ := H.hD mem (sr2lcmPreMove hP0 hkeep) (X.TUP + 4 + X.fam.nd) FEND PH BB
    (X.fam.frame φ) ξ hbase H.pre.buck_disj (le_trans hbb (by omega)) (hok.frame φ hg) h6.frame (by omega)
    h6.phases le_rfl (hok.tlog φ hg) (hok.tsz φ hg).1 (hok.tsz φ hg).2 H.pre.pool.2.2.2.2.1
    hok.sz.2.2.2 (hok.sz.2.2.1 φ hg).2.1 (hok.sz.2.2.1 φ hg).1 ⟨H.Dw, hDspace, hsw, H.Dd⟩
  have hTT : T ≤ G.TD := by
    have := hTb.trans (H.hTD φ hg); exact_mod_cast this
  refine Ends.callLast (hM.mono_time hTT) ?_ ⟨fun e he => ?_, ?_⟩ H.dp ?_
  · rintro r μ' ⟨hbk, hbw, hkeep'⟩
    have u' : ∀ q, q ≠ 16 + m + 18 → q ≠ 16 + m + 14 → Function.update loc1 (16 + m + 18) r q = loc q :=
      fun q hq hq' => by rw [Function.update_of_ne hq, u q hq']
    have hout : ∀ a, X.TUP ≤ a → (a < X.BUCKETS ∨
        X.BUCKETS + 3 * ((sr2lcmPreMove hP0 hkeep).eOff X.numR * X.nP) ≤ a) :=
      fun a ha => Or.inr (le_trans hbb ha)
    have hdigs := sr2lcmS2_digits_len φ
    exact
      { good := hg
        loc := fun q hq => by
          show Function.update loc1 (16 + m + 18) r q = _
          rw [Function.update_of_ne (by omega)]; exact hloc1 q hq
        lFR := by show Function.update loc1 (16 + m + 18) r (16 + m + 3) = _; rw [u' _ (by omega) (by omega), lFR]
        lCLS := by show Function.update loc1 (16 + m + 18) r (16 + m + 8) = _; rw [u' _ (by omega) (by omega), lCLS]
        lPH := by show Function.update loc1 (16 + m + 18) r (16 + m + 10) = _; rw [u' _ (by omega) (by omega), lPH]
        lBB := by
          show Function.update loc1 (16 + m + 18) r (16 + m + 14) = _
          rw [Function.update_of_ne (by omega), hl1def, Function.update_self]
        hFC := by omega
        hCP := hCP
        hPH := hPH
        spTE := h6.spTE
        cellsTE := h6.cellsTE
        dig := sr2lcmS2_dig_move h6.dig fun a h1 h2 => by
          rw [hdigs] at h2; exact hkeep' a (by omega) (hout a (by omega))
        mCLS := by
          show μ' CLS = _
          rw [hkeep' CLS (by omega) (hout CLS (by omega))]; exact h6.mCLS
        phases := sr2lcmS2_phases_move h6.phases fun a h1 h2 => hkeep' a (by omega) (hout a (by omega))
        pgood := h6.pgood
        buck := ⟨hbk, hbw⟩
        keep := fun a ha hout => (hkeep' a (by omega) hout).trans (hkeep a ha) }
  · simp only [sr2lcmMBase, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with ⟨q, -, rfl⟩ | rfl | rfl | rfl | rfl | rfl <;> trivial
  · rw [List.map_append, sr2lcmS2_base_val (σ := ⟨loc1, mem⟩) hloc1]
    simp only [List.map_cons, List.map_nil, Expr.val]
    rw [u 14 (by omega), u (16 + m + 4) (by omega), u (16 + m + 10) (by omega),
      u (16 + m + 19) (by omega), l14, lOUT, lPH, lnPv, hl1def, Function.update_self]
    rfl
  · rw [sr2lcmS2_argsD_cost]; simp only [Expr.cost]; omega

/-- **The state after S8.** -/
structure Sr2lcmS8 {S : Sr2NodeSpec} {L : Sr2LaySpec} (X : Sr2lcmCx S L) (G : Sr2lcmS2R)
    (σ : State) (φ : Fin X.fam.nd → Fin X.fam.rad) (ξ : ℕ → ZMod (2 ^ X.w)) (TUP2 TEND : ℕ) :
    Prop where
  good : X.Good φ
  loc : Sr2lcmALoc X.args (16 + X.K.m) σ.loc
  llen : σ.loc X.lc.lenT = ((X.fam.tups φ sr2lcξ0).length : ℤ)
  lTUP2 : σ.loc X.lc.TUP2 = (TUP2 : ℤ)
  lTEND : σ.loc X.lc.TEND = (TEND : ℤ)
  hT2 : X.TUP + 1 + 16 * (X.fam.tups φ sr2lcξ0).length ≤ TUP2
  hT2' : TUP2 ≤ TEND
  hTE : TEND ≤ X.TUP + X.offTE φ
  spTE : X.TUP + X.offTE φ ≤ G.lim.space
  cellsTE : X.offTE φ ≤ G.cells
  tups : Sr2TupMemLoc σ.mem TUP2 TEND (X.fam.tups φ ξ)
  pgood : Sr2lcPhaseGood X.inst (X.fam.pv X.π) (X.fam.frame φ) (Sr2lcRd.ofCsr X.csr)
    (X.fam.etup φ) (X.cls0 φ) ξ (2 * (X.cls0 φ).dedup.length * (X.w + 1))
  buck : Sr2lcmS2Buck X G.lim φ ξ σ.mem
  keep : ∀ a < X.TUP, Sr2lcmS2Out X a → σ.mem a = X.μ0 a

lemma sr2lcmS2_safe_vars {lim : Limits} {σ : State} {l : List Expr}
    (h : ∀ e ∈ l, ∃ x, e = v x) : ∀ e ∈ l, e.Safe lim σ := by
  intro e he
  obtain ⟨x, rfl⟩ := h e he
  trivial

/-- **Segment S8.** The tuple system at `TUP2`. -/
theorem sr2lcmSeg8_ends {S : Sr2NodeSpec} {L : Sr2LaySpec} {X : Sr2lcmCx S L} {G : Sr2lcmS2R}
    (H : Sr2lcmS2Hyp X G) {σ : State} {φ : Fin X.fam.nd → Fin X.fam.rad}
    {ξ : ℕ → ZMod (2 ^ X.w)} {CLS PH : ℕ} (h7 : Sr2lcmS7 X G σ φ ξ CLS PH) :
    Ends G.lim (Sr2lcmS2R.P X G) G.dp (sr2lcmMS8 G.I X.K.m) σ
      ((X.K.ram X.η X.hη X.hηm).Ttu X.N X.es + X.K.m + 30)
      (fun σ' => ∃ TUP2 TEND, Sr2lcmS8 X G σ' φ ξ TUP2 TEND) := by
  obtain ⟨loc, mem⟩ := σ
  have hloc := h7.loc
  have hg := h7.good
  simp only at hloc
  set m := X.K.m with hm
  set len := (X.fam.tups φ sr2lcξ0).length with hlen
  have lFR : loc (16 + m + 3) = ((X.TUP + 4 : ℕ) : ℤ) := h7.lFR
  have lCLS : loc (16 + m + 8) = (CLS : ℤ) := h7.lCLS
  have lPH : loc (16 + m + 10) = (PH : ℤ) := h7.lPH
  have lBB : loc (16 + m + 14) = ((PH + (X.fam.frame φ).nCls : ℕ) : ℤ) := h7.lBB
  have hFC := h7.hFC
  have hCP := h7.hCP
  have hPH := h7.hPH
  have hsw := H.sw
  have hword := H.word
  have hspTE := h7.spTE
  have hbb := H.pre.buck_below
  set BB := PH + (X.fam.frame φ).nCls with hBB
  have hTE : X.TUP + X.offPH + (X.fam.frame φ).nCls + 1 + 16 * len + X.kc ≤ G.lim.space := by
    simpa only [Sr2lcmCx.offTE, Sr2lcmCx.offT2, Sr2lcmCx.offBB, Nat.add_assoc] using hspTE
  have hw16 : ((16 : ℕ) : ℤ) ≤ G.lim.word := le_trans (by exact_mod_cast (by omega)) hword
  simp only [sr2lcmMS8, Sr2lcmML.lenT, Sr2lcmML.CLS, Sr2lcmML.TUP2, Sr2lcmML.BB, Sr2lcmML.FR,
    Sr2lcmML.PH, Sr2lcmML.TEND]
  rw [H.iTu]
  have ev1 : (Expr.load (v (16 + m + 8))).val ⟨loc, mem⟩ = (len : ℤ) := by
    simp only [Expr.val, lCLS, Int.toNat_natCast]; exact h7.mCLS
  refine Ends.setThen ?_ ⟨trivial, by
    simp only [Expr.val, lCLS, Limits.Addr]; constructor <;> push_cast <;> omega⟩
    (by simp only [Expr.cost]; omega)
  rw [ev1]
  set loc1 := Function.update loc (16 + m + 15) (len : ℤ) with hl1def
  have u1 : ∀ q, q ≠ 16 + m + 15 → loc1 q = loc q := fun q hq => Function.update_of_ne hq _ _
  have l1len : loc1 (16 + m + 15) = (len : ℤ) := by rw [hl1def, Function.update_self]
  set TUP2 := BB + 1 + 16 * len with hTUP2
  have ev2 : (v (16 + m + 14) +' k 1 +' k 16 *' v (16 + m + 15)).val ⟨loc1, mem⟩ = (TUP2 : ℤ) := by
    simp only [Expr.val, Op.eval, u1 _ (show 16 + m + 14 ≠ 16 + m + 15 by omega), lBB, l1len]
    rw [hTUP2]; push_cast; ring
  refine Ends.setThen ?_ ?_ (by simp only [Expr.cost]; omega)
  rotate_left
  · refine ⟨⟨trivial, le_trans (by exact_mod_cast (by omega)) hw16, ?_⟩,
      ⟨le_trans (by exact_mod_cast (by omega)) hw16, trivial, ?_⟩, ?_⟩
    · simp only [Expr.val, Op.eval, u1 _ (show 16 + m + 14 ≠ 16 + m + 15 by omega), lBB]
      exact_mod_cast sr2lcmS2_abs_nat (a := BB + 1) (by omega) hsw
    · simp only [Expr.val, Op.eval, l1len]
      exact_mod_cast sr2lcmS2_abs_nat (a := 16 * len) (by omega) hsw
    · show |Expr.val _ (v (16 + m + 14) +' k 1 +' k 16 *' v (16 + m + 15))| ≤ _
      rw [ev2]; exact sr2lcmS2_abs_nat (by omega) hsw
  rw [ev2]
  set loc2 := Function.update loc1 (16 + m + 16) (TUP2 : ℤ) with hl2def
  have u2 : ∀ q, q ≠ 16 + m + 15 → q ≠ 16 + m + 16 → loc2 q = loc q := fun q h1 h2 => by
    rw [hl2def, Function.update_of_ne h2, u1 q h1]
  have hloc2 : Sr2lcmALoc X.args (16 + X.K.m) loc2 := fun q hq => by
    rw [u2 q (by omega) (by omega)]; exact hloc q hq
  -- the call
  have hP0 := sr2lcmS2_pre0 H.pre
  have hag : ∀ a, sr2stIn X.csr a → mem a = X.μ0 a := fun a ha =>
    h7.keep a (H.pre.room.below a ha) (H.pre.buck_disj a (Or.inl ha))
  have hpool : ∀ a, X.POOL ≤ a → a < X.POOL + X.numJ → mem a = X.μ0 a := fun a h1 h2 =>
    h7.keep a (by have := H.pre.pool_below; omega) (H.pre.buck_disj a (Or.inr ⟨h1, h2⟩))
  have hPre := sr2lcmPreMoveR_pre hP0 hag hpool (show X.TUP ≤ TUP2 by omega)
  have hdigs := sr2lcmS2_digits_len φ
  have hM := (X.K.ram X.η X.hη X.hηm).wTups G.R G.lim (G.dp + 1) X.N X.es X.numR X.numI X.numJ X.w X.nP
    X.inst mem (sr2lcmPreMoveR X.csr hag) X.π X.POOL X.SLOTS (X.TUP + 4) PH TUP2 φ ξ X.hN0 hPre hg
    h7.dig (show X.TUP + 4 + X.fam.nd ≤ TUP2 by omega) h7.phases
    (show PH + (X.fam.frame φ).nCls ≤ TUP2 by omega)
    ⟨H.Kw, show TUP2 + X.kc ≤ G.lim.space by omega, hsw, H.Kd⟩
  refine Ends.callLast hM ?_ ⟨sr2lcmS2_safe_vars ?_, ?_⟩ H.dp ?_
  · rintro r μ' ⟨TEND, rfl, h1, h2, htup, hkeep'⟩
    have u3 : ∀ q, q ≠ 16 + m + 15 → q ≠ 16 + m + 16 → q ≠ 16 + m + 17 →
        Function.update loc2 (16 + m + 17) (TEND : ℤ) q = loc q := fun q h1 h2 h3 => by
      rw [Function.update_of_ne h3, u2 q h1 h2]
    refine ⟨TUP2, TEND,
      { good := hg
        loc := fun q hq => by
          show Function.update loc2 (16 + m + 17) (TEND : ℤ) q = _
          rw [u3 q (by omega) (by omega) (by omega)]; exact hloc q hq
        llen := by
          show Function.update loc2 (16 + m + 17) (TEND : ℤ) (16 + m + 15) = _
          rw [Function.update_of_ne (by omega), hl2def, Function.update_of_ne (by omega), l1len]
        lTUP2 := by
          show Function.update loc2 (16 + m + 17) (TEND : ℤ) (16 + m + 16) = _
          rw [Function.update_of_ne (by omega), hl2def, Function.update_self]
        lTEND := by
          show Function.update loc2 (16 + m + 17) (TEND : ℤ) (16 + m + 17) = _
          rw [Function.update_self]
        hT2 := by omega
        hT2' := h1
        hTE := by
          have : TEND ≤ TUP2 + X.kc := h2
          simp only [Sr2lcmCx.offTE, Sr2lcmCx.offT2, Sr2lcmCx.offBB]; omega
        spTE := hspTE
        cellsTE := h7.cellsTE
        tups := htup
        pgood := h7.pgood
        buck := sr2lcmS2Buck_move h7.buck (fun a ha => hkeep' a (by omega)) hbb
        keep := fun a ha hout => (hkeep' a (by omega)).trans (h7.keep a ha hout) }⟩
  · simp only [sr2lcmMBase, sr2lcmMEs, List.mem_append, List.mem_map, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false]
    rintro e (((⟨a, -, rfl⟩ | rfl | rfl | rfl)) | ⟨a, -, rfl⟩) <;> exact ⟨_, rfl⟩
  · rw [List.map_append, List.map_append, sr2lcmS2_base_val (σ := ⟨loc2, mem⟩) hloc2,
      sr2lcmS2_es_val (σ := ⟨loc2, mem⟩) H.hes hloc2]
    simp only [List.map_cons, List.map_nil, Expr.val]
    rw [u2 _ (by omega) (by omega), u2 _ (by omega) (by omega), hl2def, Function.update_self,
      lFR, lPH]
    rfl
  · rw [sr2lcmS2_argsT_cost]; simp only [Expr.cost]; omega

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
# Shared-rows 2.8532298: the core RAM, segment S9 and S6–S9 composed (`ModSr2LayCoreRamSeg2S9`)

* S9: copy the `1 + 16·len` header words from `TUP2` down to `TUP`, then return `TEND`. The post
  is the RAM post `Sr2lcmPost`.
* `sr2lcmSeg69_ends`: S6 ;; S7 ;; S8 ;; S9 from the state after S5.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The time of S9. -/
def sr2lcmS2T9 (Lb : ℕ) : ℕ := 16 * (1 + 16 * Lb) + 17

/-- **Segment S9.** -/
theorem sr2lcmSeg9_ends {S : Sr2NodeSpec} {L : Sr2LaySpec} {X : Sr2lcmCx S L} {G : Sr2lcmS2R}
    (H : Sr2lcmS2Hyp X G) {σ : State} {φ : Fin X.fam.nd → Fin X.fam.rad}
    {ξ : ℕ → ZMod (2 ^ X.w)} {TUP2 TEND : ℕ} (h8 : Sr2lcmS8 X G σ φ ξ TUP2 TEND) :
    Ends G.lim (Sr2lcmS2R.P X G) G.dp (sr2lcmMS9 G.I X.K.m) σ (sr2lcmS2T9 G.Lb)
      (fun σ' => Sr2lcmPost X.K X.η X.N X.es X.inst X.csr X.π X.BUCKETS X.TUP G.cells G.lim.word
        (σ'.loc 0) σ'.mem) := by
  obtain ⟨loc, mem⟩ := σ
  obtain ⟨η', C0, hok⟩ := H.ok
  have hloc := h8.loc
  have hg := h8.good
  simp only at hloc
  set m := X.K.m with hm
  set len := (X.fam.tups φ sr2lcξ0).length with hlen
  have hlenξ : (X.fam.tups φ ξ).length = len := by
    have := congrArg List.length (hok.shape φ hg ξ)
    simpa using this
  have llen : loc (16 + m + 15) = (len : ℤ) := h8.llen
  have lTUP2 : loc (16 + m + 16) = (TUP2 : ℤ) := h8.lTUP2
  have lTEND : loc (16 + m + 17) = (TEND : ℤ) := h8.lTEND
  have l15 := sr2lcmS2_loc15 (σ := ⟨loc, mem⟩) hloc
  simp only at l15
  have hT2 := h8.hT2
  have hT2' := h8.hT2'
  have hTE := h8.hTE
  have hspTE := h8.spTE
  have hcellsTE := h8.cellsTE
  have hsw := H.sw
  have hword := H.word
  have hbb := H.pre.buck_below
  have hw16 : ((16 : ℕ) : ℤ) ≤ G.lim.word := le_trans (by exact_mod_cast (by omega)) hword
  have hmem := sr2lcmE_memLoc_len h8.tups
  rw [hlenξ] at hmem
  have hLb : len ≤ G.Lb := H.hLb φ hg
  have hcopy := (sr2lcmECopy_meets (lim := G.lim) (P := Sr2lcmS2R.P X G) (p := G.I.iCopy)
    (dp := G.dp + 1) H.hCopy (μ := mem) (SRC := TUP2) (DST := X.TUP) (n := 1 + 16 * len)
    (by omega) (by omega) hsw).mono_time (T' := 16 * (1 + 16 * G.Lb) + 6) (by omega)
  simp only [sr2lcmMS9, Sr2lcmML.TUP2, Sr2lcmML.lenT, Sr2lcmML.dummy, Sr2lcmML.TEND]
  refine Ends.callThen hcopy ?_ ⟨?_, ?_⟩ H.dp ?_
  · rintro r μf ⟨hcp, hkp⟩
    refine Ends.setLast ?_ trivial ?_
    · simp only [Expr.val, Function.update_self]
      rw [Function.update_of_ne (by omega), lTEND]
      refine ⟨TEND, φ, ξ, hg, h8.pgood, rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Sr2lcmCx.offTE] at hTE hcellsTE; omega
      · refine sr2lcmE_memLoc_move h8.tups (by rw [hlenξ]; omega)
          (fun a h1 _ => hkp a (Or.inr (by omega))) (fun x hx => ?_)
        rw [hlenξ] at hx
        exact hcp x hx
      · exact (sr2lcmS2Buck_move h8.buck (fun a ha => hkp a (Or.inl ha)) hbb).1
      · exact (sr2lcmS2Buck_move h8.buck (fun a ha => hkp a (Or.inl ha)) hbb).2
      · intro a ha hout
        rw [hkp a (Or.inl ha)]
        exact h8.keep a ha hout
    · simp only [sr2lcmS2T9, Expr.cost, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil]; omega
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · trivial
    · trivial
    · refine ⟨le_trans (by exact_mod_cast (by omega)) hw16,
        ⟨hw16, trivial, ?_⟩, ?_⟩
      · simp only [Expr.val, Op.eval, llen]
        exact_mod_cast sr2lcmS2_abs_nat (a := 16 * len) (by omega) hsw
      · simp only [Expr.val, Op.eval, llen]
        exact_mod_cast sr2lcmS2_abs_nat (a := 1 + 16 * len) (by omega) hsw
  · simp only [List.map_cons, List.map_nil, Expr.val, Op.eval, lTUP2, l15, llen]
    push_cast; ring_nf
  · simp only [sr2lcmS2T9, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-- The time of S6–S9. -/
def sr2lcmS2T69 {S : Sr2NodeSpec} {L : Sr2LaySpec} (X : Sr2lcmCx S L) (G : Sr2lcmS2R) : ℕ :=
  sr2lcmS2T6 G.TC X.N + (G.TD + 25) + ((X.K.ram X.η X.hη X.hηm).Ttu X.N X.es + X.K.m + 30) +
    sr2lcmS2T9 G.Lb

/-- **Segments S6–S9**, from the state after S5 to the RAM post. -/
theorem sr2lcmSeg69_ends {S : Sr2NodeSpec} {L : Sr2LaySpec} {X : Sr2lcmCx S L} {G : Sr2lcmS2R}
    (H : Sr2lcmS2Hyp X G) {σ : State} (h5 : Sr2lcmSt5 X σ) :
    Ends G.lim (Sr2lcmS2R.P X G) G.dp
      (sr2lcmMS6 G.I X.K.m L.np X.K0 ;; sr2lcmMS7 G.I X.K.m ;; sr2lcmMS8 G.I X.K.m ;;
        sr2lcmMS9 G.I X.K.m) σ (sr2lcmS2T69 X G)
      (fun σ' => Sr2lcmPost X.K X.η X.N X.es X.inst X.csr X.π X.BUCKETS X.TUP G.cells G.lim.word
        (σ'.loc 0) σ'.mem) := by
  obtain ⟨φ, FEND, CLS, EEND, h5⟩ := h5
  refine Ends.pieceThen (sr2lcmSeg6_ends H h5) ?_ (by simp only [sr2lcmS2T69]; omega)
  rintro σ6 ⟨ξ, PH, h6⟩
  refine Ends.pieceThen (sr2lcmSeg7_ends H h6) ?_ (by simp only [sr2lcmS2T69]; omega)
  intro σ7 h7
  refine Ends.pieceThen (sr2lcmSeg8_ends H h7) ?_ (by simp only [sr2lcmS2T69]; omega)
  rintro σ8 ⟨TUP2, TEND, h8⟩
  exact (sr2lcmSeg9_ends H h8).mono (by simp only [sr2lcmS2T69]; omega) fun _ h => h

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
# Shared-rows 2.8532298: the core RAM, cost arithmetic (`ModSr2LayCoreRamMainCost`)

The cost of `sr2lcm_ram`. All sub-procedure times are bounded by `Ctot (log N + 1)^Kt N^{r + ε}`,
with `r = F − d + kη η`, through `Sr2lcFamOK` (work, hist, isize, price, tlog, sz), the kind
cost, and the order bound `2^w ≤ 32 N^{Wn}`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Elementary bounds -/

/-- `2^w ≤ 32 N^{Wn}` under a bounded nominal order. -/
theorem sr2lcmK_two_pow_w {N w Wn : ℕ} {wo : ℚ} (hN : 1 ≤ N) (hord : Sr2TightOrd N wo w)
    (hW : wo ≤ Wn) : 2 ^ w ≤ 32 * N ^ Wn := by
  set d := srDyadicExpExact (Nat.log2 N) wo
  have hd : d ≤ Nat.log2 N * Wn := by
    rcases le_or_gt wo 0 with h0 | h0
    · have hd0 : d = 0 := by
        simp only [d, srDyadicExpExact]
        have : wo.num.toNat = 0 := Int.toNat_eq_zero.mpr (Rat.num_nonpos.mpr h0)
        simp [this]
      omega
    · have h1 := srDyadicExpExact_le_mul (Nat.log2 N) h0.le
      have h2 : (d : ℝ) ≤ (Nat.log2 N : ℝ) * Wn :=
        h1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hW) (by positivity))
      exact_mod_cast h2
  have h2d : 2 ^ d ≤ N ^ Wn := by
    calc 2 ^ d ≤ 2 ^ (Nat.log2 N * Wn) := Nat.pow_le_pow_right (by norm_num) hd
      _ = (2 ^ Nat.log2 N) ^ Wn := by rw [pow_mul]
      _ ≤ N ^ Wn := Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _
  have h := hord.2
  unfold srExpSizeExact at h
  calc 2 ^ w ≤ 32 * 2 ^ d := h
    _ ≤ 32 * N ^ Wn := Nat.mul_le_mul_left _ h2d

/-- `x^e ≤ c (N^e)^{Wn}` for `x ≤ c N^{Wn}`, `1 ≤ c`, `0 ≤ e ≤ 1`. -/
theorem sr2lcmK_rpow_small {N : ℕ} (hN : 1 ≤ N) {x c : ℝ} {Wn : ℕ} (hx0 : 0 ≤ x) (hc : 1 ≤ c)
    (hx : x ≤ c * (N : ℝ) ^ Wn) {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    x ^ e ≤ c * ((N : ℝ) ^ e) ^ Wn := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  calc x ^ e ≤ (c * (N : ℝ) ^ Wn) ^ e := Real.rpow_le_rpow hx0 hx he0
    _ = c ^ e * ((N : ℝ) ^ Wn) ^ e := Real.mul_rpow (by linarith) (by positivity)
    _ ≤ c * ((N : ℝ) ^ e) ^ Wn := by
        have h1 : c ^ e ≤ c := by
          calc c ^ e ≤ c ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc he1
            _ = c := Real.rpow_one c
        have h2 : ((N : ℝ) ^ Wn) ^ e = ((N : ℝ) ^ e) ^ Wn := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            ← Real.rpow_mul (by positivity), mul_comm]
        rw [h2]
        exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- The histogram-product factor: `N^{mc+e} (x+1)^{1+e} ≤ 128 (N^{mc} x) (N^e)^{Wn+1}`. -/
theorem sr2lcmK_hist_rpow {N : ℕ} (hN : 1 ≤ N) {x mc : ℝ} {Wn : ℕ} (hx1 : 1 ≤ x)
    (hx : x ≤ 32 * (N : ℝ) ^ Wn) {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    (N : ℝ) ^ (mc + e) * (x + 1) ^ (1 + e) ≤
      128 * ((N : ℝ) ^ mc * x) * ((N : ℝ) ^ e) ^ (Wn + 1) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (x + 1) ^ (1 + e) ≤ (2 * x) ^ (1 + e) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have h2 : (2 * x) ^ (1 + e) = (2 * x) * (2 * x) ^ e := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]
  have h3 : (2 * x) ^ e ≤ 64 * ((N : ℝ) ^ e) ^ Wn :=
    sr2lcmK_rpow_small hN (by linarith) (by norm_num) (by linarith) he0 he1
  have hNe : 0 ≤ (N : ℝ) ^ e := by positivity
  have hNm : 0 ≤ (N : ℝ) ^ mc := by positivity
  have h13 : (x + 1) ^ (1 + e) ≤ (2 * x) * (64 * ((N : ℝ) ^ e) ^ Wn) :=
    h1.trans (h2 ▸ mul_le_mul_of_nonneg_left h3 (by linarith))
  rw [Real.rpow_add hN0]
  calc (N : ℝ) ^ mc * (N : ℝ) ^ e * (x + 1) ^ (1 + e)
      ≤ (N : ℝ) ^ mc * (N : ℝ) ^ e * ((2 * x) * (64 * ((N : ℝ) ^ e) ^ Wn)) :=
        mul_le_mul_of_nonneg_left h13 (by positivity)
    _ = 128 * ((N : ℝ) ^ mc * x) * ((N : ℝ) ^ e) ^ (Wn + 1) := by ring

/-- The product-price factor: `2^{a(p+e)} (2x+1)^{1+e} ≤ 288 · 2^{K0} (2^{ap} x) (N^e)^{K0+Wn}`
for `a ≤ K0 (log₂ N + 1)`. -/
theorem sr2lcmK_price_rpow {N : ℕ} (hN : 1 ≤ N) {x p : ℝ} {Wn K0 a : ℕ} (hx1 : 1 ≤ x)
    (hx : x ≤ 32 * (N : ℝ) ^ Wn) (ha : a ≤ K0 * (Nat.log2 N + 1)) {e : ℝ} (he0 : 0 ≤ e)
    (he1 : e ≤ 1) :
    (2 : ℝ) ^ ((a : ℝ) * (p + e)) * (2 * x + 1) ^ (1 + e) ≤
      288 * 2 ^ K0 * ((2 : ℝ) ^ ((a : ℝ) * p) * x) * ((N : ℝ) ^ e) ^ (K0 + Wn) := by
  have h1 : (2 * x + 1) ^ (1 + e) ≤ (3 * x) ^ (1 + e) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have h2 : (3 * x) ^ (1 + e) = (3 * x) * (3 * x) ^ e := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]
  have h3 : (3 * x) ^ e ≤ 96 * ((N : ℝ) ^ e) ^ Wn :=
    sr2lcmK_rpow_small hN (by linarith) (by norm_num) (by linarith) he0 he1
  have h13 : (2 * x + 1) ^ (1 + e) ≤ (3 * x) * (96 * ((N : ℝ) ^ e) ^ Wn) :=
    h1.trans (h2 ▸ mul_le_mul_of_nonneg_left h3 (by linarith))
  -- 2^{a e} ≤ 2^{K0} (N^e)^{K0}
  have h2a : ((2 ^ a : ℕ) : ℝ) ≤ 2 ^ K0 * (N : ℝ) ^ K0 := by
    have : 2 ^ a ≤ 2 ^ K0 * N ^ K0 := by
      calc 2 ^ a ≤ 2 ^ (K0 * (Nat.log2 N + 1)) := Nat.pow_le_pow_right (by norm_num) ha
        _ = (2 * 2 ^ Nat.log2 N) ^ K0 := by rw [mul_comm K0, pow_mul, pow_succ, mul_comm]
        _ ≤ (2 * N) ^ K0 := Nat.pow_le_pow_left (by
            have := Nat.log2_self_le (show N ≠ 0 by omega); omega) _
        _ = 2 ^ K0 * N ^ K0 := mul_pow _ _ _
    exact_mod_cast this
  have h4 : (2 : ℝ) ^ ((a : ℝ) * e) ≤ 2 ^ K0 * ((N : ℝ) ^ e) ^ K0 := by
    have hc : (1 : ℝ) ≤ 2 ^ K0 := one_le_pow₀ (by norm_num)
    have := sr2lcmK_rpow_small hN (x := ((2 ^ a : ℕ) : ℝ)) (by positivity) hc h2a he0 he1
    have e1 : (((2 ^ a : ℕ) : ℝ)) ^ e = (2 : ℝ) ^ ((a : ℝ) * e) := by
      rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]; push_cast; rfl
    rwa [e1] at this
  have hsplit : (2 : ℝ) ^ ((a : ℝ) * (p + e)) =
      (2 : ℝ) ^ ((a : ℝ) * p) * (2 : ℝ) ^ ((a : ℝ) * e) := by
    rw [mul_add, Real.rpow_add (by norm_num)]
  rw [hsplit]
  have hp0 : 0 ≤ (2 : ℝ) ^ ((a : ℝ) * p) := by positivity
  have hNe : 0 ≤ (N : ℝ) ^ e := by positivity
  calc (2 : ℝ) ^ ((a : ℝ) * p) * (2 : ℝ) ^ ((a : ℝ) * e) * (2 * x + 1) ^ (1 + e)
      ≤ (2 : ℝ) ^ ((a : ℝ) * p) * (2 ^ K0 * ((N : ℝ) ^ e) ^ K0) *
          ((3 * x) * (96 * ((N : ℝ) ^ e) ^ Wn)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h4 hp0) h13 (by positivity) (by positivity)
    _ = 288 * 2 ^ K0 * ((2 : ℝ) ^ ((a : ℝ) * p) * x) * ((N : ℝ) ^ e) ^ (K0 + Wn) := by
        rw [pow_add]; ring

/-! ## 2. Polylogarithmic factors -/

/-- `Smax + 1 = K0 (log₂ N + 1) + 1 ≤ (2 K0 + 1)(log N + 1)`. -/
theorem sr2lcmK_smax {N : ℕ} (hN : 1 ≤ N) (K0 : ℕ) :
    ((K0 * (Nat.log2 N + 1) + 1 : ℕ) : ℝ) ≤ (2 * K0 + 1) * (Real.log N + 1) := by
  have hl := sr2lcPh_log2_le hN
  have hlN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  push_cast
  have hK : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
  nlinarith

/-- The class-table size `np (Smax + 1)^nb ≤ np (2K0+1)^nb (log N + 1)^nb`. -/
theorem sr2lcmK_qtab {N : ℕ} (hN : 1 ≤ N) (K0 np nb : ℕ) :
    ((np * (K0 * (Nat.log2 N + 1) + 1) ^ nb : ℕ) : ℝ) ≤
      (np * (2 * K0 + 1) ^ nb : ℝ) * (Real.log N + 1) ^ nb := by
  have h := sr2lcmK_smax hN K0
  have h0 : (0 : ℝ) ≤ ((K0 * (Nat.log2 N + 1) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hp := pow_le_pow_left₀ h0 h nb
  push_cast at hp ⊢
  rw [mul_pow] at hp
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)

/-- The word-length factor of the phase greedy:
`w + log₂(N numR numI numJ + 1) + 1 ≤ (14 + 2Wn + 4 K0 B)(log N + 1) W`, for `numR ≤ W`,
`numJ ≤ W` when `numR ≥ 1`, `numI ≤ BC^t`, `BC ≤ B`, `t ≤ K0 (log₂ N + 1)` and `1 ≤ W`. -/
theorem sr2lcmK_logw {N w Wn numR numI numJ BC B t K0 : ℕ} {W : ℝ} (hN : 1 ≤ N)
    (hw : (w : ℝ) + 1 ≤ (6 + 2 * Wn) * (Real.log N + 1)) (hW1 : 1 ≤ W) (hR : (numR : ℝ) ≤ W)
    (hJ : 1 ≤ numR → (numJ : ℝ) ≤ W) (hI : numI ≤ BC ^ t) (hBC : BC ≤ B)
    (ht : t ≤ K0 * (Nat.log2 N + 1)) :
    ((w + Nat.log2 (N * numR * numI * numJ + 1) + 1 : ℕ) : ℝ) ≤
      (14 + 2 * Wn + 4 * K0 * B) * (Real.log N + 1) * W := by
  have hlN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hl2 := sr2lcPh_log2_le hN
  set Lg := Real.log (N : ℝ) + 1 with hLg
  have hLg1 : 1 ≤ Lg := by linarith
  have hK : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hWn : (0 : ℝ) ≤ Wn := Nat.cast_nonneg _
  -- the log term
  have hlog : (Nat.log2 (N * numR * numI * numJ + 1) : ℝ) ≤
      2 + 2 * Lg + 4 * W + 4 * K0 * B * Lg := by
    rcases Nat.eq_zero_or_pos (numR * numI * numJ) with h0 | hpos
    · have : N * numR * numI * numJ = 0 := by
        rw [mul_assoc, mul_assoc, ← mul_assoc numR]; simp [h0]
      rw [this]
      have : Nat.log2 (0 + 1) = 0 := by decide
      rw [this]; push_cast
      have : 0 ≤ (K0 : ℝ) * B * Lg := by positivity
      linarith
    · have hR1 : 1 ≤ numR := by
        rcases Nat.eq_zero_or_pos numR with h | h
        · simp [h] at hpos
        · exact h
      have hI1 : 1 ≤ numI := by
        rcases Nat.eq_zero_or_pos numI with h | h
        · simp [h] at hpos
        · exact h
      have hJ1 : 1 ≤ numJ := by
        rcases Nat.eq_zero_or_pos numJ with h | h
        · simp [h] at hpos
        · exact h
      have hx := sr2lcPh_log2_le (N := N * numR * numI * numJ + 1) (by omega)
      have hxle : ((N * numR * numI * numJ + 1 : ℕ) : ℝ) ≤
          2 * (N : ℝ) * numR * numI * numJ := by
        have h1 : 1 ≤ N * numR * numI * numJ := by
          have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hN hR1) hI1) hJ1
          simpa using this
        have : N * numR * numI * numJ + 1 ≤ 2 * N * numR * numI * numJ := by
          have e : 2 * N * numR * numI * numJ = 2 * (N * numR * numI * numJ) := by ring
          omega
        exact_mod_cast this
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      have hR0 : (0 : ℝ) < numR := by exact_mod_cast hR1
      have hI0 : (0 : ℝ) < numI := by exact_mod_cast hI1
      have hJ0 : (0 : ℝ) < numJ := by exact_mod_cast hJ1
      have hlogx : Real.log ((N * numR * numI * numJ + 1 : ℕ) : ℝ) ≤
          Real.log 2 + Real.log N + Real.log numR + Real.log numI + Real.log numJ := by
        refine (Real.log_le_log (by positivity) hxle).trans (le_of_eq ?_)
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
          (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity)]
      have h2 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9; linarith
      have hlR : Real.log numR ≤ W := (Real.log_le_sub_one_of_pos hR0).trans (by linarith)
      have hlJ : Real.log numJ ≤ W :=
        (Real.log_le_sub_one_of_pos hJ0).trans (by linarith [hJ hR1])
      have hlI : Real.log numI ≤ t * B := by
        rcases Nat.eq_zero_or_pos t with ht0 | ht0
        · subst ht0
          simp at hI
          have : numI = 1 := by omega
          subst this; simp
        have hBC1 : 1 ≤ BC := by
          rcases Nat.eq_zero_or_pos BC with h | h
          · subst h; rw [zero_pow (by omega)] at hI; omega
          · exact h
        have hIBC : (numI : ℝ) ≤ (BC : ℝ) ^ t := by exact_mod_cast hI
        have := Real.log_le_log hI0 hIBC
        rw [Real.log_pow] at this
        refine this.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        have hBC0 : (0 : ℝ) < BC := by exact_mod_cast hBC1
        refine (Real.log_le_sub_one_of_pos hBC0).trans ?_
        have : (BC : ℝ) ≤ B := by exact_mod_cast hBC
        linarith
      have htB : (t : ℝ) * B ≤ 2 * K0 * B * Lg := by
        have ht' : (t : ℝ) ≤ K0 * ((Nat.log2 N : ℝ) + 1) := by exact_mod_cast ht
        have : (t : ℝ) ≤ 2 * K0 * Lg := by nlinarith
        nlinarith
      have := hx.trans (mul_le_mul_of_nonneg_left hlogx (by norm_num))
      nlinarith
  push_cast
  have hW' : 0 ≤ W := by linarith
  have hLW : Lg ≤ Lg * W := by nlinarith
  have hWL : W ≤ Lg * W := by nlinarith
  have h1L : 1 ≤ Lg * W := by nlinarith
  have hc1 : (6 + 2 * (Wn : ℝ)) * Lg ≤ (6 + 2 * (Wn : ℝ)) * (Lg * W) :=
    mul_le_mul_of_nonneg_left hLW (by positivity)
  have hc2 : 4 * (K0 : ℝ) * B * Lg ≤ 4 * (K0 : ℝ) * B * (Lg * W) :=
    mul_le_mul_of_nonneg_left hLW (by positivity)
  have e : (14 + 2 * (Wn : ℝ) + 4 * K0 * B) * Lg * W =
      (6 + 2 * (Wn : ℝ)) * (Lg * W) + 4 * (K0 : ℝ) * B * (Lg * W) + 8 * (Lg * W) := by ring
  rw [e]
  linarith

/-! ## 3. Absorbing into one budget -/

/-- `c Lg^k X E^j ≤ c Lg^K X E^J` for `k ≤ K`, `j ≤ J`. -/
theorem sr2lcmK_absorb {Lg X E c : ℝ} {k K j J : ℕ} (hLg : 1 ≤ Lg) (hE : 1 ≤ E) (hX : 0 ≤ X)
    (hc : 0 ≤ c) (hk : k ≤ K) (hj : j ≤ J) :
    c * Lg ^ k * X * E ^ j ≤ c * Lg ^ K * X * E ^ J := by
  have h1 : Lg ^ k ≤ Lg ^ K := pow_le_pow_right₀ hLg hk
  have h2 : E ^ j ≤ E ^ J := pow_le_pow_right₀ hE hj
  have h3 : 0 ≤ Lg ^ k := by positivity
  have h4 : 0 ≤ E ^ j := by positivity
  have := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hc) hX) h2 h4
    (by positivity)
  exact this

/-- The histogram piece. -/
theorem sr2lcmK_pieceH {N : ℕ} (hN : 1 ≤ N) {x mc P fold CH Lg e : ℝ} {Wn KH : ℕ} (hx1 : 1 ≤ x)
    (hx : x ≤ 32 * (N : ℝ) ^ Wn) (he0 : 0 ≤ e) (he1 : e ≤ 1) (hCH : 0 ≤ CH) (hLg : 0 ≤ Lg)
    (hmc : (N : ℝ) ^ mc * x ≤ P) (hfold : fold ≤ P) :
    CH * Lg ^ KH * ((N : ℝ) ^ (mc + e) * (x + 1) ^ (1 + e) + fold) ≤
      129 * CH * Lg ^ KH * P * ((N : ℝ) ^ e) ^ (Wn + 1) := by
  have h := sr2lcmK_hist_rpow hN (mc := mc) hx1 hx he0 he1
  have hE : 1 ≤ ((N : ℝ) ^ e) ^ (Wn + 1) :=
    one_le_pow₀ (Real.one_le_rpow (by exact_mod_cast hN) he0)
  have hP : 0 ≤ P := le_trans (by positivity) hmc
  have h2 : (N : ℝ) ^ (mc + e) * (x + 1) ^ (1 + e) + fold ≤ 129 * P * ((N : ℝ) ^ e) ^ (Wn + 1) := by
    have : 128 * ((N : ℝ) ^ mc * x) * ((N : ℝ) ^ e) ^ (Wn + 1) ≤
        128 * P * ((N : ℝ) ^ e) ^ (Wn + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have : fold ≤ P * ((N : ℝ) ^ e) ^ (Wn + 1) := hfold.trans (le_mul_of_one_le_right hP hE)
    linarith
  calc CH * Lg ^ KH * ((N : ℝ) ^ (mc + e) * (x + 1) ^ (1 + e) + fold)
      ≤ CH * Lg ^ KH * (129 * P * ((N : ℝ) ^ e) ^ (Wn + 1)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 129 * CH * Lg ^ KH * P * ((N : ℝ) ^ e) ^ (Wn + 1) := by ring

/-- The phase piece. -/
theorem sr2lcmK_pieceC {CC Wk nCls Q Lw P W cQ cL Lg : ℝ} {nb : ℕ} (hCC : 0 ≤ CC)
    (hLg : 1 ≤ Lg) (hW1 : 1 ≤ W) (hWP : W ≤ P) (hWk : Wk ≤ W) (hn : nCls ≤ W) (hQ0 : 0 ≤ Q)
    (hQ : Q ≤ cQ * Lg ^ nb) (hL0 : 0 ≤ Lw) (hL : Lw ≤ cL * Lg * W) (hcL : 0 ≤ cL) :
    CC * (Wk + nCls + Q + Q * Lw) ≤ CC * (2 + cQ + cQ * cL) * Lg ^ (nb + 1) * P := by
  have hcQ : 0 ≤ cQ * Lg ^ nb := hQ0.trans hQ
  have hLn : 1 ≤ Lg ^ nb := one_le_pow₀ hLg
  have hcQ' : 0 ≤ cQ := by
    by_contra h; push Not at h
    have : cQ * Lg ^ nb < 0 := mul_neg_of_neg_of_pos h (by linarith)
    linarith
  have hP1 : 1 ≤ P := by linarith
  have hM : 1 ≤ Lg ^ (nb + 1) * P := by
    have : 1 ≤ Lg ^ (nb + 1) := one_le_pow₀ hLg
    nlinarith
  have h1 : Wk + nCls ≤ 2 * (Lg ^ (nb + 1) * P) := by
    have : W ≤ Lg ^ (nb + 1) * P := by
      have : 1 ≤ Lg ^ (nb + 1) := one_le_pow₀ hLg
      nlinarith
    linarith
  have h2 : Q ≤ cQ * (Lg ^ (nb + 1) * P) := by
    refine hQ.trans (mul_le_mul_of_nonneg_left ?_ hcQ')
    have : Lg ^ nb ≤ Lg ^ (nb + 1) := pow_le_pow_right₀ hLg (by omega)
    nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ Lg) (nb + 1)]
  have h3 : Q * Lw ≤ cQ * cL * (Lg ^ (nb + 1) * P) := by
    have h0 := mul_le_mul hQ hL hL0 hcQ
    have hb : Lg ^ nb * Lg * W ≤ Lg ^ (nb + 1) * P := by
      rw [← pow_succ]
      exact mul_le_mul_of_nonneg_left hWP (by positivity)
    calc Q * Lw ≤ cQ * Lg ^ nb * (cL * Lg * W) := h0
      _ = cQ * cL * (Lg ^ nb * Lg * W) := by ring
      _ ≤ cQ * cL * (Lg ^ (nb + 1) * P) := mul_le_mul_of_nonneg_left hb (by positivity)
  have : Wk + nCls + Q + Q * Lw ≤ (2 + cQ + cQ * cL) * (Lg ^ (nb + 1) * P) := by
    nlinarith
  calc CC * (Wk + nCls + Q + Q * Lw) ≤ CC * ((2 + cQ + cQ * cL) * (Lg ^ (nb + 1) * P)) :=
        mul_le_mul_of_nonneg_left this hCC
    _ = _ := by ring

/-- The bins piece. -/
theorem sr2lcmK_pieceD {N : ℕ} (hN : 1 ≤ N) {x p W0 Is nO CD P e : ℝ} {Wn K0 a : ℕ}
    (hx1 : 1 ≤ x) (hx : x ≤ 32 * (N : ℝ) ^ Wn) (ha : a ≤ K0 * (Nat.log2 N + 1)) (he0 : 0 ≤ e)
    (he1 : e ≤ 1) (hCD : 0 ≤ CD) (hnO : 0 ≤ nO) (hW0 : W0 ≤ P) (hIs : Is ≤ P)
    (hpr : nO * (2 : ℝ) ^ ((a : ℝ) * p) * x ≤ P) :
    CD * (W0 + Is + nO * (2 : ℝ) ^ ((a : ℝ) * (p + e)) * (2 * x + 1) ^ (1 + e)) ≤
      CD * (2 + 288 * 2 ^ K0) * P * ((N : ℝ) ^ e) ^ (K0 + Wn) := by
  have h := sr2lcmK_price_rpow hN (p := p) hx1 hx ha he0 he1
  have hE : 1 ≤ ((N : ℝ) ^ e) ^ (K0 + Wn) :=
    one_le_pow₀ (Real.one_le_rpow (by exact_mod_cast hN) he0)
  have hP : 0 ≤ P := le_trans (by positivity) hpr
  have h3 : nO * (2 : ℝ) ^ ((a : ℝ) * (p + e)) * (2 * x + 1) ^ (1 + e) ≤
      288 * 2 ^ K0 * P * ((N : ℝ) ^ e) ^ (K0 + Wn) := by
    have h0 := mul_le_mul_of_nonneg_left h hnO
    calc nO * (2 : ℝ) ^ ((a : ℝ) * (p + e)) * (2 * x + 1) ^ (1 + e)
        = nO * ((2 : ℝ) ^ ((a : ℝ) * (p + e)) * (2 * x + 1) ^ (1 + e)) := by ring
      _ ≤ nO * (288 * 2 ^ K0 * ((2 : ℝ) ^ ((a : ℝ) * p) * x) * ((N : ℝ) ^ e) ^ (K0 + Wn)) := h0
      _ = 288 * 2 ^ K0 * (nO * (2 : ℝ) ^ ((a : ℝ) * p) * x) * ((N : ℝ) ^ e) ^ (K0 + Wn) := by
          ring
      _ ≤ 288 * 2 ^ K0 * P * ((N : ℝ) ^ e) ^ (K0 + Wn) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpr (by positivity))
            (by positivity)
  have h4 : W0 + Is ≤ 2 * P * ((N : ℝ) ^ e) ^ (K0 + Wn) := by nlinarith
  calc CD * (W0 + Is + nO * (2 : ℝ) ^ ((a : ℝ) * (p + e)) * (2 * x + 1) ^ (1 + e))
      ≤ CD * (2 * P * ((N : ℝ) ^ e) ^ (K0 + Wn) + 288 * 2 ^ K0 * P * ((N : ℝ) ^ e) ^ (K0 + Wn)) :=
        mul_le_mul_of_nonneg_left (by linarith) hCD
    _ = _ := by ring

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
# Shared-rows 2.8532298: the core RAM, cost of the pieces on an instance
(`ModSr2LayCoreRamMainCostI`)

From `Sr2lcFamOK` at a good frame index, the times of the histogram (H), phase (C) and bins (D)
sub-procedures are within uniform bounds `c (log N + 1)^k P (N^e)^j`, with
`P = sr2lcPow C0 K0 N r`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. The work count -/

section Work
variable {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
  (rd : Sr2lcRd numI w) (F : Sr2lcFrame numR numJ nP)

theorem sr2lcmK_work_one (nT : ℕ) : 1 ≤ sr2lcWork inst π rd F nT := by
  unfold sr2lcWork
  have : 1 ≤ (rd.eOff numR + 1) * (nP + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

theorem sr2lcmK_work_rows (nT : ℕ) : numR * (numJ + nP) ≤ sr2lcWork inst π rd F nT := by
  unfold sr2lcWork; omega

theorem sr2lcmK_work_nT (nT : ℕ) : nT ≤ sr2lcWork inst π rd F nT := by
  unfold sr2lcWork; omega

theorem sr2lcmK_work_mono (nT : ℕ) : sr2lcWork inst π rd F 0 ≤ sr2lcWork inst π rd F nT := by
  unfold sr2lcWork; omega

theorem sr2lcmK_work_fold (nT : ℕ) :
    numR * numJ * (w + 1) * 2 ^ w ≤ sr2lcWork inst π rd F nT := by
  unfold sr2lcWork
  have : numR * numJ * (w + 1) * 2 ^ w ≤
      (w + 1) * 2 ^ w * (numR * numJ + ∑ x ∈ sr2lcEdges inst π F, (inst.L x.1 x.2.1).card) := by
    have : numR * numJ * (w + 1) * 2 ^ w = (w + 1) * 2 ^ w * (numR * numJ) := by ring
    rw [this]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  omega

theorem sr2lcmK_work_R (hnP : 1 ≤ nP) (nT : ℕ) : numR ≤ sr2lcWork inst π rd F nT := by
  refine le_trans ?_ (sr2lcmK_work_rows inst π rd F nT)
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem sr2lcmK_work_J (hR : 1 ≤ numR) (nT : ℕ) : numJ ≤ sr2lcWork inst π rd F nT := by
  refine le_trans ?_ (sr2lcmK_work_rows inst π rd F nT)
  calc numJ ≤ numJ + nP := Nat.le_add_right _ _
    _ ≤ numR * (numJ + nP) := Nat.le_mul_of_pos_left _ hR

theorem sr2lcmK_work_RP (nT : ℕ) : numR * nP ≤ sr2lcWork inst π rd F nT := by
  refine le_trans ?_ (sr2lcmK_work_rows inst π rd F nT)
  exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

end Work

/-! ## 2. The kind part -/

/-- Selection plus the four kind calls, against the kind cost term. -/
theorem sr2lcmK_kind (nd rad Tpe m Tdm Tfr Ted Ttu : ℕ) (hrad : 1 ≤ rad) :
    sr2lcmASelSteps nd rad Tpe m + Tdm + Tfr + Ted + Ttu ≤
      (m + 52) * (nd * rad * (Tpe + 1) + Tdm + Tfr + Ted + Ttu) + 6 := by
  unfold sr2lcmASelSteps
  have h1 : nd * (rad * (Tpe + m + 44) + 8) ≤ (m + 52) * (nd * rad * (Tpe + 1)) := by
    have : nd * (rad * (Tpe + m + 44) + 8) ≤ nd * (rad * ((m + 52) * (Tpe + 1))) := by
      apply Nat.mul_le_mul_left
      have : rad * (Tpe + m + 44) + 8 ≤ rad * (Tpe + m + 44) + rad * 8 := by omega
      refine this.trans ?_
      rw [← Nat.mul_add]
      apply Nat.mul_le_mul_left
      nlinarith
    refine this.trans (le_of_eq ?_)
    ring
  have h2 : Tdm + Tfr + Ted + Ttu ≤ (m + 52) * (Tdm + Tfr + Ted + Ttu) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have : (m + 52) * (nd * rad * (Tpe + 1) + Tdm + Tfr + Ted + Ttu) =
      (m + 52) * (nd * rad * (Tpe + 1)) + (m + 52) * (Tdm + Tfr + Ted + Ttu) := by ring
  omega

/-! ## 3. The pieces at a good frame index -/

section Pieces
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {menu : List (List IncFactor × ℕ)} {N : ℕ}
  {es : List ℕ} {η' : ℚ} {C0 : ℝ} {K0 : ℕ} {numR numI numJ w nP : ℕ}
  {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP} {rd : Sr2lcRd numI w}
  {fam : Sr2lcFam numR numJ w nP}

/-- The base budget `P = C0 (log N + 1)^K0 N^{F − d + η'}`. -/
noncomputable abbrev sr2lcmKP (S : Sr2NodeSpec) (C0 : ℝ) (K0 N : ℕ) (es : List ℕ) (η' : ℚ) : ℝ :=
  sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + η')

theorem sr2lcmK_workP (hok : Sr2lcFamOK S L menu N es η' C0 K0 inst π rd fam)
    (φ : Fin fam.nd → Fin fam.rad) (hφ : fam.pe (sr2lcDigits φ) ≤ fam.peB) :
    (sr2lcWork inst (fam.pv π) rd (fam.frame φ) (fam.tups φ sr2lcξ0).length : ℝ) ≤
      sr2lcmKP S C0 K0 N es η' :=
  hok.work φ hφ

theorem sr2lcmK_P_one (hok : Sr2lcFamOK S L menu N es η' C0 K0 inst π rd fam)
    (φ : Fin fam.nd → Fin fam.rad) (hφ : fam.pe (sr2lcDigits φ) ≤ fam.peB) :
    1 ≤ sr2lcmKP S C0 K0 N es η' := by
  have h1 : (1 : ℝ) ≤ (sr2lcWork inst (fam.pv π) rd (fam.frame φ) (fam.tups φ sr2lcξ0).length : ℝ) := by
    exact_mod_cast sr2lcmK_work_one inst (fam.pv π) rd (fam.frame φ) _
  exact h1.trans (sr2lcmK_workP hok φ hφ)

/-- The tuple count is within `P`. -/
theorem sr2lcmK_lenP (hok : Sr2lcFamOK S L menu N es η' C0 K0 inst π rd fam)
    (φ : Fin fam.nd → Fin fam.rad) (hφ : fam.pe (sr2lcDigits φ) ≤ fam.peB) :
    ((fam.tups φ sr2lcξ0).length : ℝ) ≤ sr2lcmKP S C0 K0 N es η' := by
  have : ((fam.tups φ sr2lcξ0).length : ℝ) ≤
      (sr2lcWork inst (fam.pv π) rd (fam.frame φ) (fam.tups φ sr2lcξ0).length : ℝ) := by
    exact_mod_cast sr2lcmK_work_nT inst (fam.pv π) rd (fam.frame φ) _
  exact this.trans (sr2lcmK_workP hok φ hφ)

/-- **(H) piece.** -/
theorem sr2lcmK_instH (hok : Sr2lcFamOK S L menu N es η' C0 K0 inst π rd fam) (hN : 1 ≤ N)
    {Wn : ℕ} (hx : 2 ^ w ≤ 32 * N ^ Wn) {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) {CH : ℝ}
    (hCH : 0 ≤ CH) (KH : ℕ) (φ : Fin fam.nd → Fin fam.rad)
    (hφ : fam.pe (sr2lcDigits φ) ≤ fam.peB) :
    CH * (Real.log N + 1) ^ KH *
        ((N : ℝ) ^ (matrixCurve (fam.tile.1 : ℝ) (fam.tile.2.1 : ℝ) (fam.tile.2.2 : ℝ) + e) *
            (((2 ^ w : ℕ) : ℝ) + 1) ^ (1 + e) +
          ((numR * numJ * (w + 1) * 2 ^ w : ℕ) : ℝ)) ≤
      129 * CH * (Real.log N + 1) ^ KH * sr2lcmKP S C0 K0 N es η' * ((N : ℝ) ^ e) ^ (Wn + 1) := by
  have hlN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hx' : ((2 ^ w : ℕ) : ℝ) ≤ 32 * (N : ℝ) ^ Wn := by exact_mod_cast hx
  have hx1 : (1 : ℝ) ≤ ((2 ^ w : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  refine sr2lcmK_pieceH hN hx1 hx' he0 he1 hCH (by linarith) ?_ ?_
  · have := hok.hist.2.2.2
    push_cast
    exact this
  · have : ((numR * numJ * (w + 1) * 2 ^ w : ℕ) : ℝ) ≤
        (sr2lcWork inst (fam.pv π) rd (fam.frame φ) (fam.tups φ sr2lcξ0).length : ℝ) := by
      exact_mod_cast sr2lcmK_work_fold inst (fam.pv π) rd (fam.frame φ) _
    exact this.trans (sr2lcmK_workP hok φ hφ)

/-- **(C) piece.** -/
theorem sr2lcmK_instC (hok : Sr2lcFamOK S L menu N es η' C0 K0 inst π rd fam) (hN : 1 ≤ N)
    (hnP : 1 ≤ nP) {Wn : ℕ} (hw : (w : ℝ) + 1 ≤ (6 + 2 * Wn) * (Real.log N + 1)) {Bm : ℕ}
    (hBm : ∀ s ∈ menu, (incMixDims s.1 s.2).BC ≤ Bm) {CC : ℝ} (hCC : 0 ≤ CC)
    (φ : Fin fam.nd → Fin fam.rad) (hφ : fam.pe (sr2lcDigits φ) ≤ fam.peB) :
    CC * ((sr2lcWork inst (fam.pv π) rd (fam.frame φ)
          ((fam.tups φ sr2lcξ0).map fun c => (c.pop, c.sig)).length : ℝ) +
        ((fam.frame φ).nCls : ℝ) + ((L.np * (K0 * (Nat.log2 N + 1) + 1) ^ L.nb : ℕ) : ℝ) +
        ((L.np * (K0 * (Nat.log2 N + 1) + 1) ^ L.nb : ℕ) : ℝ) *
          ((w + Nat.log2 (N * numR * numI * numJ + 1) + 1 : ℕ) : ℝ)) ≤
      CC * (2 + (L.np * (2 * K0 + 1) ^ L.nb : ℝ) +
          (L.np * (2 * K0 + 1) ^ L.nb : ℝ) * (14 + 2 * Wn + 4 * K0 * Bm)) *
        (Real.log N + 1) ^ (L.nb + 1) * sr2lcmKP S C0 K0 N es η' := by
  have hlN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  set F := fam.frame φ with hF
  set W : ℝ := (sr2lcWork inst (fam.pv π) rd F (fam.tups φ sr2lcξ0).length : ℝ) with hWdef
  have hnPv : 1 ≤ fam.nPv := hnP.trans fam.hPv
  have hW1 : (1 : ℝ) ≤ W := by rw [hWdef]; exact_mod_cast sr2lcmK_work_one inst (fam.pv π) rd F _
  have hWP : W ≤ sr2lcmKP S C0 K0 N es η' := sr2lcmK_workP hok φ hφ
  have hFok := hok.frame φ hφ
  have htsz := (hok.tsz φ hφ).1
  have hnCls : ((F.nCls : ℕ) : ℝ) ≤ W := by
    have h1 := ((hok.sz.2.2.1 φ hφ).2.2)
    have h2 := sr2lcmK_work_RP inst (fam.pv π) rd F (fam.tups φ sr2lcξ0).length
    rw [hWdef]; exact_mod_cast h1.trans h2
  refine sr2lcmK_pieceC hCC (by linarith) hW1 hWP (le_of_eq (by simp [hWdef])) hnCls
    (Nat.cast_nonneg _) (sr2lcmK_qtab hN K0 L.np L.nb) (Nat.cast_nonneg _) ?_ (by positivity)
  refine sr2lcmK_logw hN hw hW1 ?_ ?_ hFok.nI (hBm _ hFok.ent) htsz
  · rw [hWdef]; exact_mod_cast sr2lcmK_work_R inst (fam.pv π) rd F hnPv _
  · intro hR; rw [hWdef]; exact_mod_cast sr2lcmK_work_J inst (fam.pv π) rd F hR _

/-- **(D) piece.** -/
theorem sr2lcmK_instD (hok : Sr2lcFamOK S L menu N es η' C0 K0 inst π rd fam) (hN : 1 ≤ N)
    {Wn : ℕ} (hx : 2 ^ w ≤ 32 * N ^ Wn) {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) {CD : ℝ}
    (hCD : 0 ≤ CD) (φ : Fin fam.nd → Fin fam.rad) (hφ : fam.pe (sr2lcDigits φ) ≤ fam.peB) :
    CD * ((sr2lcWork inst (fam.pv π) rd (fam.frame φ) 0 : ℝ) +
        ((fam.frame φ).nOut : ℝ) *
          (incSize (fam.frame φ).dims (fam.frame φ).t (2 * 2 ^ w) : ℝ) +
        ((fam.frame φ).nOut : ℝ) * (2 : ℝ) ^ (((((fam.frame φ).ent.2 * (fam.frame φ).t : ℕ)) : ℝ) *
          (incMixPrice (fam.frame φ).ent.1 + e)) * (((2 * 2 ^ w : ℕ) : ℝ) + 1) ^ (1 + e)) ≤
      CD * (2 + 288 * 2 ^ K0) * sr2lcmKP S C0 K0 N es η' * ((N : ℝ) ^ e) ^ (K0 + Wn) := by
  have hx' : (2 : ℝ) ^ w ≤ 32 * (N : ℝ) ^ Wn := by exact_mod_cast hx
  have hx1 : (1 : ℝ) ≤ (2 : ℝ) ^ w := one_le_pow₀ (by norm_num)
  have hc : (((2 * 2 ^ w : ℕ) : ℝ) + 1) = 2 * (2 : ℝ) ^ w + 1 := by push_cast; ring
  rw [hc]
  refine sr2lcmK_pieceD hN hx1 hx' (hok.tlog φ hφ) he0 he1 hCD (Nat.cast_nonneg _) ?_
    (hok.isize φ hφ) (hok.price φ hφ)
  have : (sr2lcWork inst (fam.pv π) rd (fam.frame φ) 0 : ℝ) ≤
      (sr2lcWork inst (fam.pv π) rd (fam.frame φ) (fam.tups φ sr2lcξ0).length : ℝ) := by
    exact_mod_cast sr2lcmK_work_mono inst (fam.pv π) rd (fam.frame φ) _
  exact this.trans (sr2lcmK_workP hok φ hφ)

end Pieces

/-! ## 4. The total -/

/-- The total constant. -/
noncomputable def sr2lcmKCtot (m : ℕ) (Ck C0 CH cC CD : ℝ) (K0 A : ℕ) : ℝ :=
  (m + 52) * Ck + C0 * (8 + 129 * CH + cC + CD * (2 + 288 * 2 ^ K0) + 3 * A)

/-- **The total cost.** The body time against `Ctot (log N + 1)^Kt N^{r + (K0+Wn+1) e}`. -/
theorem sr2lcmK_total {N : ℕ} (hN : 1 ≤ N) {r : ℚ} {C0 Ck CH cC CD e : ℝ}
    {K0 Kk KH nb m A Wn : ℕ} (he0 : 0 ≤ e) (hC0 : 0 ≤ C0) (hCk : 0 ≤ Ck) (hCH : 0 ≤ CH)
    (hcC : 0 ≤ cC) (hCD : 0 ≤ CD) (hP1 : 1 ≤ sr2lcPow C0 K0 N r)
    {T Tkind : ℕ} {TH TC TD Lb : ℝ}
    (hT : (T : ℝ) ≤ (m + 52) * (Tkind : ℝ) + 6 + TH + TC + TD +
      A * ((Nat.log2 N : ℝ) + 2 + Lb))
    (hk : (Tkind : ℝ) ≤ sr2lcPow Ck Kk N r)
    (hH : TH ≤ 129 * CH * (Real.log N + 1) ^ KH * sr2lcPow C0 K0 N r * ((N : ℝ) ^ e) ^ (Wn + 1))
    (hC : TC ≤ cC * (Real.log N + 1) ^ (nb + 1) * sr2lcPow C0 K0 N r + 1)
    (hD : TD ≤ CD * (2 + 288 * 2 ^ K0) * sr2lcPow C0 K0 N r * ((N : ℝ) ^ e) ^ (K0 + Wn) + 1)
    (hLb : Lb ≤ sr2lcPow C0 K0 N r) :
    (T : ℝ) ≤ sr2lcmKCtot m Ck C0 CH cC CD K0 A * (Real.log N + 1) ^ (K0 + Kk + KH + nb + 1) *
      (N : ℝ) ^ ((r : ℝ) + ((K0 + Wn + 1 : ℕ) : ℝ) * e) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hlN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  set Lg := Real.log (N : ℝ) + 1 with hLg
  have hLg1 : 1 ≤ Lg := by linarith
  set X := (N : ℝ) ^ ((r : ℚ) : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  set E := (N : ℝ) ^ e with hE
  have hE1 : 1 ≤ E := Real.one_le_rpow hN1 he0
  set Kt := K0 + Kk + KH + nb + 1 with hKt
  set J := K0 + Wn + 1 with hJ
  have hPdef : sr2lcPow C0 K0 N r = C0 * Lg ^ K0 * X := rfl
  have hPk : sr2lcPow Ck Kk N r = Ck * Lg ^ Kk * X := rfl
  set M := Lg ^ Kt * X * E ^ J with hM
  have hgoal : (N : ℝ) ^ ((r : ℝ) + ((K0 + Wn + 1 : ℕ) : ℝ) * e) = X * E ^ J := by
    rw [Real.rpow_add hN0, hX, hE, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le, mul_comm e]
  rw [hgoal]
  -- each piece against `c · M`
  have ab : ∀ (c : ℝ) (k j : ℕ), 0 ≤ c → k ≤ Kt → j ≤ J → c * Lg ^ k * X * E ^ j ≤ c * M := by
    intro c k j hc hk hj
    have := sr2lcmK_absorb (X := X) hLg1 hE1 hX0 hc hk hj
    rw [hM]; linarith [this]
  have hM0 : 0 ≤ M := by positivity
  have hPM : sr2lcPow C0 K0 N r ≤ C0 * M := by
    have := ab C0 K0 0 hC0 (by omega) (by omega)
    rw [hPdef]; simpa using this
  have hP1M : 1 ≤ C0 * M := hP1.trans hPM
  have h1 : (m + 52) * (Tkind : ℝ) ≤ (m + 52) * Ck * M := by
    have := ab Ck Kk 0 hCk (by omega) (by omega)
    have h' : (Tkind : ℝ) ≤ Ck * M := by rw [hPk] at hk; simpa using hk.trans (by simpa using this)
    have : (0 : ℝ) ≤ m + 52 := by positivity
    nlinarith
  have h2 : TH ≤ 129 * CH * C0 * M := by
    refine hH.trans ?_
    have := ab (129 * CH * C0) (KH + K0) (Wn + 1) (by positivity) (by omega) (by omega)
    rw [hPdef]
    refine le_of_eq_of_le ?_ this
    rw [pow_add]; ring
  have h3 : TC ≤ cC * C0 * M + 1 := by
    refine hC.trans ?_
    have := ab (cC * C0) (nb + 1 + K0) 0 (by positivity) (by omega) (by omega)
    rw [hPdef]
    have e' : cC * Lg ^ (nb + 1) * (C0 * Lg ^ K0 * X) = cC * C0 * Lg ^ (nb + 1 + K0) * X * E ^ 0 := by
      rw [pow_add]; ring
    linarith
  have h4 : TD ≤ CD * (2 + 288 * 2 ^ K0) * C0 * M + 1 := by
    refine hD.trans ?_
    have := ab (CD * (2 + 288 * 2 ^ K0) * C0) K0 (K0 + Wn) (by positivity) (by omega) (by omega)
    rw [hPdef]
    have e' : CD * (2 + 288 * 2 ^ K0) * (C0 * Lg ^ K0 * X) * E ^ (K0 + Wn) =
        CD * (2 + 288 * 2 ^ K0) * C0 * Lg ^ K0 * X * E ^ (K0 + Wn) := by ring
    linarith
  have h5 : (A : ℝ) * ((Nat.log2 N : ℝ) + 2 + Lb) ≤ 3 * A * C0 * M := by
    have hl2 := sr2lcPh_log2_le hN
    have hP0 : 1 ≤ sr2lcPow C0 K0 N r := hP1
    have hLP : Lg * sr2lcPow C0 K0 N r ≤ C0 * M := by
      have := ab C0 (K0 + 1) 0 hC0 (by omega) (by omega)
      rw [hPdef]
      have e' : Lg * (C0 * Lg ^ K0 * X) = C0 * Lg ^ (K0 + 1) * X * E ^ 0 := by ring
      linarith
    have : (Nat.log2 N : ℝ) + 2 + Lb ≤ 3 * (C0 * M) := by
      have : Lg ≤ Lg * sr2lcPow C0 K0 N r := le_mul_of_one_le_right (by linarith) hP0
      have : sr2lcPow C0 K0 N r ≤ Lg * sr2lcPow C0 K0 N r :=
        le_mul_of_one_le_left (by linarith) hLg1
      linarith
    have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    nlinarith
  have hsum : (T : ℝ) ≤ sr2lcmKCtot m Ck C0 CH cC CD K0 A * M := by
    have e' : sr2lcmKCtot m Ck C0 CH cC CD K0 A * M = (m + 52) * Ck * M + 8 * (C0 * M) +
        129 * CH * C0 * M + cC * C0 * M + CD * (2 + 288 * 2 ^ K0) * C0 * M +
        3 * A * C0 * M := by
      unfold sr2lcmKCtot; ring
    rw [e']
    linarith
  calc (T : ℝ) ≤ sr2lcmKCtot m Ck C0 CH cC CD K0 A * M := hsum
    _ = _ := by rw [hM]; ring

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
# Shared-rows 2.8532298: the core RAM, program assembly (`ModSr2LayCoreRamMainAsm`)

The program of `sr2lcm_ram`:
`Q0 = Kp ++ [body, sel, copy]`, `Q1 = Q0 ⊲ PH`, `Q2 = Q1 ⊲ PC`, `Q3 = Q2 ⊲ PD` (`⊲` is
`Program.behind`), with the kind's procedures `Kp` first, so that their specifications (stated on
`Kp ++ R'`) apply with `R'` the rest.

Also: the class count is at most the kind's cells (`sr2lcmM_len_kc`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. The class count against the kind's cells -/

/-- The last class entry is stored inside the edge region, so `#classes ≤ END − CLS`. -/
lemma sr2lcmM_cls_len {numR numI numJ w nP : ℕ} {μ : ℕ → ℤ} {EDG CLS nb END : ℕ}
    {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP}
    {etup : Sr2lcEdge numR numJ nP → ℕ} {cls : List (ℕ × List ℕ)}
    (h : Sr2lcEdgesLoc μ EDG CLS nb END inst π F etup cls) (_hc : EDG ≤ CLS) :
    cls.length ≤ END - CLS := by
  rcases Nat.eq_zero_or_pos cls.length with h0 | hpos
  · omega
  set τ := cls.length - 1 with hτ
  have hτl : τ < cls.length := by omega
  set a := CLS + 1 + (1 + nb) * τ with ha
  have key : a < END := by
    by_contra hlt
    rw [not_lt] at hlt
    have get : ∀ μ'' : ℕ → ℤ, Sr2lcEdgesAt μ'' EDG CLS nb inst π F etup cls →
        μ'' a = ((cls[τ]'hτl).1 : ℤ) := by
      intro μ'' hA
      obtain ⟨_, _, _, _, _, _, h7⟩ := hA
      exact (h7 τ hτl).1
    have h1 := get μ (h μ fun _ _ _ => rfl)
    have h2 := get (Function.update μ a (μ a + 1)) (h _ fun b _ hb => by
      rw [Function.update_of_ne (by omega)])
    rw [Function.update_self] at h2
    omega
  have : τ ≤ (1 + nb) * τ := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- At the state after S5, the tuple count is at most the kind's cells. -/
lemma sr2lcmM_len_kc {S : Sr2NodeSpec} {L : Sr2LaySpec} {X : Sr2lcmCx S L} {σ : State}
    {φ : Fin X.fam.nd → Fin X.fam.rad} {FEND CLS EEND : ℕ} (h : Sr2lcmS5 X σ φ FEND CLS EEND) :
    (X.fam.tups φ sr2lcξ0).length ≤ X.kc := by
  have := sr2lcmM_cls_len h.edges h.hCLS
  have h2 : (X.cls0 φ).length = (X.fam.tups φ sr2lcξ0).length := List.length_map _
  have := h.hEEND'
  have := h.hCLS
  omega

/-! ## 2. Relocation -/

theorem sr2lcmM_meets_prefix {lim : Limits} {A B : Program} (hAB : A <+: B) {p d T : ℕ}
    {vals : List ℤ} {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (h : Meets lim A p d vals μ T post) (R : Program) : Meets lim (B ++ R) p d vals μ T post := by
  obtain ⟨t, rfl⟩ := hAB
  rw [List.append_assoc]
  exact h.append _

theorem sr2lcmM_meets_behind {lim : Limits} {Q P : Program} {p d T : ℕ}
    {vals : List ℤ} {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (h : Meets lim (P ++ []) p d vals μ T post) :
    Meets lim (Program.behind Q P) (p + Q.length) d vals μ T post := by
  obtain ⟨body, hget, hE⟩ := h
  rw [List.append_nil] at hget hE
  exact ⟨body.shift Q.length, Program.getElem?_behind_right Q hget, hE.shift Q⟩

/-! ## 3. The program -/

structure Sr2lcmMProg where
  Kp : Program
  iDims : ℕ
  iPe : ℕ
  iFr : ℕ
  iEd : ℕ
  iTu : ℕ
  PH : Program
  iH0 : ℕ
  PC : Program
  iC0 : ℕ
  PD : Program
  iD0 : ℕ

namespace Sr2lcmMProg
variable (G : Sr2lcmMProg)

/-- The procedure indices of the main body. -/
def idx : Sr2lcmMIdx where
  iDims := G.iDims
  iSel := G.Kp.length + 1
  iFr := G.iFr
  iEd := G.iEd
  iH := G.iH0 + (G.Kp.length + 3)
  iC := G.iC0 + (G.Kp.length + 3 + G.PH.length)
  iD := G.iD0 + (G.Kp.length + 3 + G.PH.length + G.PC.length)
  iTu := G.iTu
  iCopy := G.Kp.length + 2

/-- `Q0 = Kp ++ [body, sel, copy]`. -/
def Q0 (m np K0 : ℕ) : Program :=
  G.Kp ++ [sr2lcmMBody G.idx m np K0, sr2lcmASelBody G.iPe m, sr2lcmECopyBody]

def Q1 (m np K0 : ℕ) : Program := Program.behind (G.Q0 m np K0) G.PH
def Q2 (m np K0 : ℕ) : Program := Program.behind (G.Q1 m np K0) G.PC
/-- The whole program. -/
def Q3 (m np K0 : ℕ) : Program := Program.behind (G.Q2 m np K0) G.PD

/-- The part after the kind's procedures. -/
def tailP (m np K0 : ℕ) : Program :=
  [sr2lcmMBody G.idx m np K0, sr2lcmASelBody G.iPe m, sr2lcmECopyBody] ++
    G.PH.map (Stmt.shift (G.Kp.length + 3)) ++
    G.PC.map (Stmt.shift (G.Kp.length + 3 + G.PH.length)) ++
    G.PD.map (Stmt.shift (G.Kp.length + 3 + G.PH.length + G.PC.length))

theorem Q0_len (m np K0 : ℕ) : (G.Q0 m np K0).length = G.Kp.length + 3 := by
  simp [Q0]

theorem Q1_len (m np K0 : ℕ) : (G.Q1 m np K0).length = G.Kp.length + 3 + G.PH.length := by
  simp [Q1, Program.behind, Q0_len]

theorem Q2_len (m np K0 : ℕ) :
    (G.Q2 m np K0).length = G.Kp.length + 3 + G.PH.length + G.PC.length := by
  simp [Q2, Program.behind, Q1_len]

theorem Q3_eq (m np K0 : ℕ) : G.Q3 m np K0 = G.Kp ++ G.tailP m np K0 := by
  have e3 : G.Q3 m np K0 = G.Q2 m np K0 ++
      G.PD.map (Stmt.shift (G.Kp.length + 3 + G.PH.length + G.PC.length)) := by
    rw [Q3, Program.behind, Q2_len]
  have e2 : G.Q2 m np K0 = G.Q1 m np K0 ++
      G.PC.map (Stmt.shift (G.Kp.length + 3 + G.PH.length)) := by
    rw [Q2, Program.behind, Q1_len]
  have e1 : G.Q1 m np K0 = G.Q0 m np K0 ++ G.PH.map (Stmt.shift (G.Kp.length + 3)) := by
    rw [Q1, Program.behind, Q0_len]
  rw [e3, e2, e1]
  simp [Q0, tailP, List.append_assoc]

theorem Q3_get_body (m np K0 : ℕ) (R : Program) :
    (G.Q3 m np K0 ++ R)[G.Kp.length]? = some (sr2lcmMBody G.idx m np K0) := by
  rw [Q3_eq, List.append_assoc, List.getElem?_append_right (le_refl _)]
  simp [tailP]

theorem Q3_get_sel (m np K0 : ℕ) (R : Program) :
    (G.Q3 m np K0 ++ R)[G.idx.iSel]? = some (sr2lcmASelBody G.iPe m) := by
  rw [Q3_eq, List.append_assoc, show G.idx.iSel = G.Kp.length + 1 from rfl,
    List.getElem?_append_right (by omega)]
  simp [tailP]

theorem Q3_get_copy (m np K0 : ℕ) (R : Program) :
    (G.Q3 m np K0 ++ R)[G.idx.iCopy]? = some sr2lcmECopyBody := by
  rw [Q3_eq, List.append_assoc, show G.idx.iCopy = G.Kp.length + 2 from rfl,
    List.getElem?_append_right (by omega)]
  simp [tailP]

theorem Q1_prefix (m np K0 : ℕ) : G.Q1 m np K0 <+: G.Q3 m np K0 := by
  simp only [Q3, Q2, Program.behind]
  exact (List.prefix_append _ _).trans (List.prefix_append _ _)

theorem Q2_prefix (m np K0 : ℕ) : G.Q2 m np K0 <+: G.Q3 m np K0 := by
  simp only [Q3, Program.behind]
  exact List.prefix_append _ _

theorem meets_H {m np K0 : ℕ} {lim : Limits} {d T : ℕ} {vals : List ℤ} {μ : ℕ → ℤ}
    {post : ℤ → (ℕ → ℤ) → Prop} (h : Meets lim (G.PH ++ []) G.iH0 d vals μ T post)
    (R : Program) : Meets lim (G.Q3 m np K0 ++ R) G.idx.iH d vals μ T post := by
  have := sr2lcmM_meets_behind (Q := G.Q0 m np K0) h
  rw [Q0_len] at this
  exact sr2lcmM_meets_prefix (G.Q1_prefix m np K0) this R

theorem meets_C {m np K0 : ℕ} {lim : Limits} {d T : ℕ} {vals : List ℤ} {μ : ℕ → ℤ}
    {post : ℤ → (ℕ → ℤ) → Prop} (h : Meets lim (G.PC ++ []) G.iC0 d vals μ T post)
    (R : Program) : Meets lim (G.Q3 m np K0 ++ R) G.idx.iC d vals μ T post := by
  have := sr2lcmM_meets_behind (Q := G.Q1 m np K0) h
  rw [Q1_len] at this
  exact sr2lcmM_meets_prefix (G.Q2_prefix m np K0) this R

theorem meets_D {m np K0 : ℕ} {lim : Limits} {d T : ℕ} {vals : List ℤ} {μ : ℕ → ℤ}
    {post : ℤ → (ℕ → ℤ) → Prop} (h : Meets lim (G.PD ++ []) G.iD0 d vals μ T post)
    (R : Program) : Meets lim (G.Q3 m np K0 ++ R) G.idx.iD d vals μ T post := by
  have := sr2lcmM_meets_behind (Q := G.Q2 m np K0) h
  rw [Q2_len] at this
  have e : G.Q3 m np K0 ++ R = Program.behind (G.Q2 m np K0) G.PD ++ R := rfl
  rw [e]
  exact this.append R

end Sr2lcmMProg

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
# Shared-rows 2.8532298: the core RAM, the need envelope (`ModSr2LayCoreRamMainNeed`)

One bound `B` for word, cells and depth at `[N, numR, numI, numJ, 2^w]`: the layout
(`4 + nd + 2·kc + 1 + numR·numJ·4^w + nCls + 1 + 16·len + kc`, with `nd, nCls ≤ N^K0` and
`len ≤ kc`), every callee need (kind, H, C at `[…, np, Smax]`, D), and the words the body forms.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The total of a need. -/
def sr2lcmNTot (n : Need) : ℕ := n.word + n.cells + n.depth

/-- The bound `B`. -/
def sr2lcmNB (kneed needH needC needD : List ℕ → Need) (K0 np : ℕ) (ps : List ℕ) : ℕ :=
  64 + 3 * ps.getD 0 0 + K0 * (ps.getD 0 0 + 1) + K0 + np + 2 * ps.getD 0 0 ^ K0 +
    ps.getD 1 0 * ps.getD 3 0 * ps.getD 4 0 * ps.getD 4 0 + 20 * sr2lcmNTot (kneed ps) +
    sr2lcmNTot (needH ps) +
    sr2lcmNTot (needC [ps.getD 0 0, ps.getD 1 0, ps.getD 2 0, ps.getD 3 0, ps.getD 4 0, np,
      K0 * (Nat.log2 (ps.getD 0 0) + 1)]) +
    sr2lcmNTot (needD ps)

/-- **The need** of the core RAM. -/
def sr2lcmNeed (kneed needH needC needD : List ℕ → Need) (K0 np : ℕ) (ps : List ℕ) : Need :=
  let B := sr2lcmNB kneed needH needC needD K0 np ps
  { word := B, cells := B, depth := B }

theorem sr2lcmN_getD_le (ps : List ℕ) (i : ℕ) : ps.getD i 0 + 1 ≤ (ps.map (· + 1)).prod := by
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

theorem sr2lcmN_tot_le {n : List ℕ → Need} {s k : ℕ}
    (h : ∀ ps, (n ps).word ≤ polyBound s k ps ∧ (n ps).cells ≤ polyBound s k ps ∧
      (n ps).depth ≤ polyBound s k ps) (ps : List ℕ) :
    sr2lcmNTot (n ps) ≤ 3 * 2 ^ s * (ps.map (· + 1)).prod ^ k := by
  obtain ⟨h1, h2, h3⟩ := h ps
  unfold sr2lcmNTot
  simp only [polyBound] at h1 h2 h3
  nlinarith

theorem sr2lcmNeed_poly {kneed needH needC needD : List ℕ → Need} (hk : PolyNeedN kneed)
    (hH : PolyNeedN needH) (hC : PolyNeedN needC) (hD : PolyNeedN needD) (K0 np : ℕ) :
    PolyNeedN (sr2lcmNeed kneed needH needC needD K0 np) := by
  obtain ⟨sk, kk, hk⟩ := hk
  obtain ⟨sH, kH, hH⟩ := hH
  obtain ⟨sC, kC, hC⟩ := hC
  obtain ⟨sD, kD, hD⟩ := hD
  set KA := kk + kH + 2 * kC + kD + K0 + 4 with hKA
  set cC := 3 * 2 ^ sC * ((np + 1) * (K0 + 1)) ^ kC with hcC
  set Ct := 64 + 3 + 2 * K0 + np + 2 + 1 + 60 * 2 ^ sk + 3 * 2 ^ sH + cC + 3 * 2 ^ sD with hCt
  refine ⟨Ct, KA, fun ps => ?_⟩
  set U := (ps.map (· + 1)).prod with hU
  have hU1 : 1 ≤ U := by have := Light.one_le_polyBound 0 1 ps; simpa [polyBound] using this
  have hg : ∀ i, ps.getD i 0 + 1 ≤ U := sr2lcmN_getD_le ps
  have hPK : ∀ a, a ≤ KA → U ^ a ≤ U ^ KA := fun a ha => Nat.pow_le_pow_right hU1 ha
  have hpb : polyBound Ct KA ps = 2 ^ Ct * U ^ KA := rfl
  have hCt2 : Ct ≤ 2 ^ Ct := (Nat.lt_two_pow_self).le
  set N := ps.getD 0 0 with hN
  -- the terms
  have t1 : 3 * N + K0 * (N + 1) + K0 ≤ (3 + 2 * K0) * U ^ KA := by
    have := hg 0
    have h1 : U ≤ U ^ KA := by
      calc U = U ^ 1 := (pow_one U).symm
        _ ≤ U ^ KA := hPK 1 (by omega)
    nlinarith
  have t2 : 2 * N ^ K0 ≤ 2 * U ^ KA := by
    have : N ^ K0 ≤ U ^ K0 := Nat.pow_le_pow_left (by have := hg 0; omega) _
    have := hPK K0 (by omega)
    omega
  have t3 : ps.getD 1 0 * ps.getD 3 0 * ps.getD 4 0 * ps.getD 4 0 ≤ U ^ KA := by
    have h1 := hg 1; have h3 := hg 3; have h4 := hg 4
    have : ps.getD 1 0 * ps.getD 3 0 * ps.getD 4 0 * ps.getD 4 0 ≤ U * U * U * U := by
      gcongr <;> omega
    refine this.trans (le_of_eq_of_le (by ring) (hPK 4 (by omega)))
  have t4 : 20 * sr2lcmNTot (kneed ps) ≤ 60 * 2 ^ sk * U ^ KA := by
    have h0 := sr2lcmN_tot_le hk ps
    rw [← hU] at h0
    have := Nat.mul_le_mul_left (3 * 2 ^ sk) (hPK kk (by omega))
    nlinarith
  have t5 : sr2lcmNTot (needH ps) ≤ 3 * 2 ^ sH * U ^ KA := by
    have h0 := sr2lcmN_tot_le hH ps
    rw [← hU] at h0
    have := Nat.mul_le_mul_left (3 * 2 ^ sH) (hPK kH (by omega))
    nlinarith
  have t7 : sr2lcmNTot (needD ps) ≤ 3 * 2 ^ sD * U ^ KA := by
    have h0 := sr2lcmN_tot_le hD ps
    rw [← hU] at h0
    have := Nat.mul_le_mul_left (3 * 2 ^ sD) (hPK kD (by omega))
    nlinarith
  have t6 : sr2lcmNTot (needC [N, ps.getD 1 0, ps.getD 2 0, ps.getD 3 0, ps.getD 4 0, np,
      K0 * (Nat.log2 N + 1)]) ≤ cC * U ^ KA := by
    have h := sr2lcmN_tot_le hC [N, ps.getD 1 0, ps.getD 2 0, ps.getD 3 0, ps.getD 4 0, np,
      K0 * (Nat.log2 N + 1)]
    refine h.trans ?_
    have hprod : ([N, ps.getD 1 0, ps.getD 2 0, ps.getD 3 0, ps.getD 4 0, np,
        K0 * (Nat.log2 N + 1)].map (· + 1)).prod ≤ ((np + 1) * (K0 + 1)) * U ^ 2 := by
      have hpre : (N + 1) * ((ps.getD 1 0 + 1) * ((ps.getD 2 0 + 1) * ((ps.getD 3 0 + 1) *
          (ps.getD 4 0 + 1)))) ≤ U := by
        rw [hU, hN]
        rcases ps with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, rest⟩⟩⟩⟩⟩
        · simp
        · simp
        · simp
        · simp
        · simp
        · have hrp : 1 ≤ (rest.map (· + 1)).prod := by
            have := Light.one_le_polyBound 0 1 rest; simpa [polyBound] using this
          simp only [List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.prod_cons]
          have e : (a0 + 1) * ((a1 + 1) * ((a2 + 1) * ((a3 + 1) * ((a4 + 1) *
              (rest.map (· + 1)).prod)))) = ((a0 + 1) * ((a1 + 1) * ((a2 + 1) * ((a3 + 1) *
              (a4 + 1))))) * (rest.map (· + 1)).prod := by ring
          rw [e]
          exact Nat.le_mul_of_pos_right _ hrp
      have hS : K0 * (Nat.log2 N + 1) + 1 ≤ (K0 + 1) * U := by
        have h1 : Nat.log2 N + 1 ≤ U := (Nat.add_le_add_right (Nat.log2_le_self N) 1).trans (hg 0)
        have h2 : K0 * (Nat.log2 N + 1) ≤ K0 * U := Nat.mul_le_mul_left _ h1
        have h3 : (K0 + 1) * U = K0 * U + U := by ring
        omega
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      calc (N + 1) * ((ps.getD 1 0 + 1) * ((ps.getD 2 0 + 1) * ((ps.getD 3 0 + 1) *
            ((ps.getD 4 0 + 1) * ((np + 1) * (K0 * (Nat.log2 N + 1) + 1))))))
          = ((N + 1) * ((ps.getD 1 0 + 1) * ((ps.getD 2 0 + 1) * ((ps.getD 3 0 + 1) *
            (ps.getD 4 0 + 1))))) * ((np + 1) * (K0 * (Nat.log2 N + 1) + 1)) := by ring
        _ ≤ U * ((np + 1) * ((K0 + 1) * U)) := by gcongr
        _ = ((np + 1) * (K0 + 1)) * U ^ 2 := by ring
    calc 3 * 2 ^ sC * ([N, ps.getD 1 0, ps.getD 2 0, ps.getD 3 0, ps.getD 4 0, np,
          K0 * (Nat.log2 N + 1)].map (· + 1)).prod ^ kC
        ≤ 3 * 2 ^ sC * (((np + 1) * (K0 + 1)) * U ^ 2) ^ kC :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hprod _)
      _ = cC * U ^ (2 * kC) := by rw [hcC, mul_pow, ← pow_mul]; ring
      _ ≤ cC * U ^ KA := Nat.mul_le_mul_left _ (hPK _ (by omega))
  have hB : sr2lcmNB kneed needH needC needD K0 np ps ≤ polyBound Ct KA ps := by
    rw [hpb]
    have hUK : 1 ≤ U ^ KA := Nat.one_le_pow _ _ hU1
    have : sr2lcmNB kneed needH needC needD K0 np ps ≤ Ct * U ^ KA := by
      unfold sr2lcmNB
      try rw [← hN]
      have e : Ct * U ^ KA = 64 * U ^ KA + (3 + 2 * K0) * U ^ KA + np * U ^ KA + 2 * U ^ KA +
          U ^ KA + 60 * 2 ^ sk * U ^ KA + 3 * 2 ^ sH * U ^ KA + cC * U ^ KA +
          3 * 2 ^ sD * U ^ KA := by rw [hCt]; ring
      have hnp : np ≤ np * U ^ KA := Nat.le_mul_of_pos_right _ hUK
      rw [e]
      linarith
    exact this.trans (Nat.mul_le_mul_right _ hCt2)
  exact ⟨hB, hB, hB⟩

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
# Shared-rows 2.8532298: the core RAM, proved (`ModSr2LayCoreRamMain`)
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The bound `B` of the need at the call parameters. -/
lemma sr2lcmM_B_eq (kneed needH needC needD : List ℕ → Need) (K0 np N a b c Q : ℕ) :
    sr2lcmNB kneed needH needC needD K0 np [N, a, b, c, Q] =
      64 + 3 * N + K0 * (N + 1) + K0 + np + 2 * N ^ K0 + a * c * Q * Q +
        20 * sr2lcmNTot (kneed [N, a, b, c, Q]) + sr2lcmNTot (needH [N, a, b, c, Q]) +
        sr2lcmNTot (needC [N, a, b, c, Q, np, K0 * (Nat.log2 N + 1)]) +
        sr2lcmNTot (needD [N, a, b, c, Q]) := rfl

/-- The time of the body against the cost pieces. -/
lemma sr2lcmM_time (m nd rad Tpe Tdm Tfr Ted Ttu TH TC TD Lb N : ℕ) (hrad : 1 ≤ rad) :
    (Tdm + m + 39) + (sr2lcmASelSteps nd rad Tpe m + m + 22) + (Tfr + m + 22) + (Ted + m + 26) +
        (TH + 20) +
      ((TC + 14 * (Nat.log2 N + 1) + 50) + (TD + 25) + (Ttu + m + 30) + (16 * (1 + 16 * Lb) + 17)) ≤
      (m + 52) * (nd * rad * (Tpe + 1) + Tdm + Tfr + Ted + Ttu) + 6 + TH + TC + TD +
        (5 * m + 256) * (Nat.log2 N + 2 + Lb) := by
  have h := sr2lcmK_kind nd rad Tpe m Tdm Tfr Ted Ttu hrad
  have e : (5 * m + 256) * (Nat.log2 N + 2 + Lb) =
      (5 * m + 256) * Nat.log2 N + (10 * m + 512) + (5 * m + 256) * Lb := by ring
  have h1 : 14 * Nat.log2 N ≤ (5 * m + 256) * Nat.log2 N := Nat.mul_le_mul_right _ (by omega)
  have h2 : 256 * Lb ≤ (5 * m + 256) * Lb := Nat.mul_le_mul_right _ (by omega)
  omega

/-! ## 1. The run on one instance -/

section Run
variable {S : Sr2NodeSpec} {L : Sr2LaySpec}

/-- The program data of a run. -/
def sr2lcmMG (X : Sr2lcmCx S L) (PH : Program) (iH0 : ℕ) (PC : Program) (iC0 : ℕ) (PD : Program)
    (iD0 : ℕ) : Sr2lcmMProg :=
  ⟨(X.K.ram X.η X.hη X.hηm).P, (X.K.ram X.η X.hη X.hηm).iDims, (X.K.ram X.η X.hη X.hηm).iPe,
    (X.K.ram X.η X.hη X.hηm).iFrame, (X.K.ram X.η X.hη X.hηm).iEdges, (X.K.ram X.η X.hη X.hηm).iTups, PH, iH0, PC,
    iC0, PD, iD0⟩

/-- The need bound of a run. -/
abbrev sr2lcmMBX (X : Sr2lcmCx S L) (needH needC needD : List ℕ → Need) : ℕ :=
  sr2lcmNB (X.K.ram X.η X.hη X.hηm).need needH needC needD X.K0 L.np (sr2lcmPs X)

/-- The facts the need bound gives. -/
structure Sr2lcmMBF (X : Sr2lcmCx S L) (needH needC needD : List ℕ → Need) (lim : Limits)
    (dp : ℕ) : Prop where
  word : ((sr2lcmMBX X needH needC needD : ℕ) : ℤ) ≤ lim.word
  cells : X.TUP + sr2lcmMBX X needH needC needD ≤ lim.space
  space : (lim.space : ℤ) ≤ lim.word
  depth : dp + sr2lcmMBX X needH needC needD ≤ lim.depth

lemma sr2lcmMBF.of_ok {X : Sr2lcmCx S L} {needH needC needD : List ℕ → Need} {lim : Limits}
    {dp : ℕ}
    (h : (sr2lcmNeed (X.K.ram X.η X.hη X.hηm).need needH needC needD X.K0 L.np (sr2lcmPs X)).Ok lim
      X.TUP dp) : Sr2lcmMBF X needH needC needD lim dp :=
  ⟨h.word, h.cells, h.space, h.depth⟩

/-- The pieces of the need bound. -/
lemma sr2lcmMBX_ge (X : Sr2lcmCx S L) (needH needC needD : List ℕ → Need) :
    64 + 3 * X.N + X.K0 * (X.N + 1) + X.K0 + L.np + 2 * X.N ^ X.K0 +
        X.numR * X.numJ * 2 ^ X.w * 2 ^ X.w + 20 * sr2lcmNTot X.kneed +
        sr2lcmNTot (needH (sr2lcmPs X)) +
        sr2lcmNTot (needC [X.N, X.numR, X.numI, X.numJ, 2 ^ X.w, L.np, X.Smax]) +
        sr2lcmNTot (needD (sr2lcmPs X)) ≤ sr2lcmMBX X needH needC needD :=
  le_of_eq (sr2lcmM_B_eq _ _ _ _ _ _ _ _ _ _ _).symm

/-- The program of a run equals `Kp ++ (tailP ++ R)`. -/
lemma sr2lcmM_Q3 (X : Sr2lcmCx S L) (PH : Program) (iH0 : ℕ) (PC : Program) (iC0 : ℕ)
    (PD : Program) (iD0 : ℕ) (R : Program) :
    (sr2lcmMG X PH iH0 PC iC0 PD iD0).Q3 X.K.m L.np X.K0 ++ R =
      (X.K.ram X.η X.hη X.hηm).P ++ ((sr2lcmMG X PH iH0 PC iC0 PD iD0).tailP X.K.m L.np X.K0 ++ R) := by
  rw [Sr2lcmMProg.Q3_eq, List.append_assoc]; rfl

/-- **The hypotheses of S1–S5** on a run. -/
theorem sr2lcmM_hyp1 (X : Sr2lcmCx S L) (PH : Program) (iH0 : ℕ) (PC : Program) (iC0 : ℕ)
    (PD : Program) (iD0 : ℕ) (R : Program) (lim : Limits) (dp : ℕ) (e : ℝ)
    (needH needC needD : List ℕ → Need) (CH : ℝ) (KH : ℕ) {η' : ℚ} {C0 : ℝ}
    (hes : X.es.length = X.K.m)
    (hpre : Sr2TallyPre S X.η X.N X.es X.inst X.μ0 X.csr lim X.π X.POOL X.SLOTS X.BUCKETS X.TUP)
    (hok : Sr2lcFamOK S L X.K.menu X.N X.es η' C0 X.K0 X.inst X.π (Sr2lcRd.ofCsr X.csr) X.fam)
    (hH : Sr2lcmHSpec (PH ++ []) iH0 (X.K.tiles X.η) e needH CH KH) (hN2 : 2 ≤ X.N)
    (hB : Sr2lcmMBF X needH needC needD lim dp) :
    Sr2lcmS1Hyp X ⟨(X.K.ram X.η X.hη X.hηm).P ++
        ((sr2lcmMG X PH iH0 PC iC0 PD iD0).tailP X.K.m L.np X.K0 ++ R),
      (sr2lcmMG X PH iH0 PC iC0 PD iD0).idx, (X.K.ram X.η X.hη X.hηm).iPe, lim, dp, e, needH, CH, KH⟩ := by
  set G := sr2lcmMG X PH iH0 PC iC0 PD iD0 with hG
  have hge := sr2lcmMBX_ge X needH needC needD
  have hBw := hB.word
  have hBc := hB.cells
  have hBd := hB.depth
  simp only [sr2lcmNTot] at hge
  have hnd := hok.sz.1
  have hrad := hok.sz.2.1
  have hNK : X.N ^ X.K0 ≤ X.N ^ X.K0 := le_rfl
  refine
    { hes := hes
      pre := hpre
      ok := ⟨η', C0, X.K0, hok⟩
      dims := (X.K.ram X.η X.hη X.hηm).dims _
      pe := (X.K.ram X.η X.hη X.hηm).pe _
      fr := (X.K.ram X.η X.hη X.hηm).wFrame _
      ed := (X.K.ram X.η X.hη X.hηm).wEdges _
      hist := ?_
      sel := ?_
      N2 := hN2
      sw := hB.space
      w16 := ?_
      rad := ?_
      kword := ?_
      kdepth := ?_
      hword := ?_
      hdepth := ?_
      space := ?_ }
  · intro lim' dp' N numR numI numJ w nP inst μ csr π POOL SLOTS HB si hsi h1 h2 h3 h4 h5 h6
    obtain ⟨T, hT, hM⟩ := hH lim' dp' N numR numI numJ w nP inst μ csr π POOL SLOTS HB si hsi h1 h2
      h3 h4 h5 h6
    refine ⟨T, hT, ?_⟩
    have := G.meets_H (m := X.K.m) (np := L.np) (K0 := X.K0) hM R
    rwa [hG, sr2lcmM_Q3] at this
  · have := G.Q3_get_sel X.K.m L.np X.K0 R
    rwa [hG, sr2lcmM_Q3] at this
  · have : (16 : ℤ) ≤ (sr2lcmMBX X needH needC needD : ℤ) := by exact_mod_cast (by omega)
    exact this.trans hBw
  · have : (X.fam.rad : ℤ) ≤ (sr2lcmMBX X needH needC needD : ℤ) := by exact_mod_cast (by omega)
    exact this.trans hBw
  · have : (X.kneed.word : ℤ) ≤ (sr2lcmMBX X needH needC needD : ℤ) := by exact_mod_cast (by omega)
    exact this.trans hBw
  · show dp + 2 + X.kneed.depth ≤ lim.depth
    omega
  · have : ((needH (sr2lcmPs X)).word : ℤ) ≤ (sr2lcmMBX X needH needC needD : ℤ) := by
      exact_mod_cast (by omega)
    exact this.trans hBw
  · show dp + 1 + (needH (sr2lcmPs X)).depth ≤ lim.depth
    omega
  · show X.TUP + 4 + X.fam.nd + 2 * X.kneed.cells + 1 + (needH (sr2lcmPs X)).cells ≤ lim.space
    omega

/-- **The hypotheses of S6–S9** on a run. -/
theorem sr2lcmM_hyp2 (X : Sr2lcmCx S L) (PH : Program) (iH0 : ℕ) (PC : Program) (iC0 : ℕ)
    (PD : Program) (iD0 : ℕ) (R : Program) (lim : Limits) (dp : ℕ) (e : ℝ)
    (needH needC needD : List ℕ → Need) (CC CD : ℝ) (TC TD Lb : ℕ) {η' : ℚ} {C0 : ℝ}
    (hes : X.es.length = X.K.m)
    (hpre : Sr2TallyPre S X.η X.N X.es X.inst X.μ0 X.csr lim X.π X.POOL X.SLOTS X.BUCKETS X.TUP)
    (hok : Sr2lcFamOK S L X.K.menu X.N X.es η' C0 X.K0 X.inst X.π (Sr2lcRd.ofCsr X.csr) X.fam)
    (hN1 : 1 ≤ X.N)
    (hC : Sr2lcmS2HypC X (PC ++ []) iC0 lim (dp + 1) needC CC)
    (hD : Sr2lcmS2HypD X (PD ++ []) iD0 lim (dp + 1) needD CD e)
    (hTC : ∀ φ, X.Good φ →
      sr2lcmS2BoundC X CC (Sr2lcRd.ofCsr X.csr) (X.fam.frame φ) (X.cls0 φ) ≤ (TC : ℝ))
    (hTD : ∀ φ, X.Good φ →
      sr2lcmS2BoundD X CD e (Sr2lcRd.ofCsr X.csr) (X.fam.frame φ) ≤ (TD : ℝ))
    (hLb : ∀ φ, X.Good φ → (X.fam.tups φ sr2lcξ0).length ≤ Lb)
    (hB : Sr2lcmMBF X needH needC needD lim dp) :
    Sr2lcmS2Hyp X ⟨(sr2lcmMG X PH iH0 PC iC0 PD iD0).tailP X.K.m L.np X.K0 ++ R,
      (sr2lcmMG X PH iH0 PC iC0 PD iD0).idx, lim, dp, needC, CC, needD, CD, e, TC, TD, Lb,
      sr2lcmMBX X needH needC needD⟩ := by
  set G := sr2lcmMG X PH iH0 PC iC0 PD iD0 with hG
  have hge := sr2lcmMBX_ge X needH needC needD
  have hBw := hB.word
  have hBc := hB.cells
  have hBd := hB.depth
  simp only [sr2lcmNTot, sr2lcmPs] at hge
  have hnd := hok.sz.1
  have hS : X.Smax ≤ X.K0 * (X.N + 1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log2_le_self _) 1)
  have hwB : ∀ x : ℕ, x ≤ sr2lcmMBX X needH needC needD → (x : ℤ) ≤ lim.word := fun x hx =>
    (by exact_mod_cast hx : (x : ℤ) ≤ (sr2lcmMBX X needH needC needD : ℤ)).trans hBw
  refine
    { ok := ⟨η', C0, hok⟩
      pre := hpre
      hN := hN1
      hes := hes
      iTu := rfl
      hC := ?_
      hD := ?_
      hCopy := ?_
      hTC := hTC
      hTD := hTD
      hLb := hLb
      dp := by dsimp only; omega
      Cw := by dsimp only; exact hwB _ (by omega)
      Cd := by dsimp only; omega
      Dw := by dsimp only; exact hwB _ (by omega)
      Dd := by dsimp only; omega
      Kw := by dsimp only; exact hwB _ (by show X.kneed.word ≤ _; omega)
      Kd := by dsimp only; show dp + 1 + X.kneed.depth ≤ lim.depth; omega
      sw := hB.space
      word := by dsimp only; exact hwB _ (by omega)
      spC := by dsimp only; show X.TUP + (4 + X.fam.nd + 2 * X.kneed.cells + 1 +
          X.numR * X.numJ * 2 ^ X.w * 2 ^ X.w) + _ ≤ _; omega
      spD := ?_
      spTE := ?_
      cellsTE := ?_ }
  · intro μ csr OUT FEND EDG CLS EEND HB BASE F etup cls h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    obtain ⟨T, hT, hM⟩ := hC μ csr OUT FEND EDG CLS EEND HB BASE F etup cls h1 h2 h3 h4 h5 h6 h7
      h8 h9 h10 h11 h12
    refine ⟨T, hT, ?_⟩
    have := G.meets_C (m := X.K.m) (np := L.np) (K0 := X.K0) hM R
    rwa [hG, sr2lcmM_Q3] at this
  · intro μ csr OUT FEND PH BASE F ξ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
    obtain ⟨T, hT, hM⟩ := hD μ csr OUT FEND PH BASE F ξ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
      h14 h15 h16
    refine ⟨T, hT, ?_⟩
    have := G.meets_D (m := X.K.m) (np := L.np) (K0 := X.K0) hM R
    rwa [hG, sr2lcmM_Q3] at this
  · have := G.Q3_get_copy X.K.m L.np X.K0 R
    rwa [hG, sr2lcmM_Q3] at this
  · intro φ hφ
    have := (hok.sz.2.2.1 φ hφ).1
    dsimp only
    show X.TUP + (4 + X.fam.nd + 2 * X.kneed.cells + 1 + X.numR * X.numJ * 2 ^ X.w * 2 ^ X.w +
      (X.fam.frame φ).nCls) + _ ≤ _
    omega
  · intro σ φ FEND CLS EEND h5
    have := (hok.sz.2.2.1 φ h5.good).1
    have hlk : (X.fam.tups φ sr2lcξ0).length ≤ X.kneed.cells := sr2lcmM_len_kc h5
    dsimp only
    show X.TUP + (4 + X.fam.nd + 2 * X.kneed.cells + 1 + X.numR * X.numJ * 2 ^ X.w * 2 ^ X.w +
      (X.fam.frame φ).nCls + 1 + 16 * (X.fam.tups φ sr2lcξ0).length + X.kneed.cells) ≤ _
    omega
  · intro σ φ FEND CLS EEND h5
    have := (hok.sz.2.2.1 φ h5.good).1
    have hlk : (X.fam.tups φ sr2lcξ0).length ≤ X.kneed.cells := sr2lcmM_len_kc h5
    dsimp only
    show 4 + X.fam.nd + 2 * X.kneed.cells + 1 + X.numR * X.numJ * 2 ^ X.w * 2 ^ X.w +
      (X.fam.frame φ).nCls + 1 + 16 * (X.fam.tups φ sr2lcξ0).length + X.kneed.cells ≤ _
    omega

/-- **The run**: the main body meets the raw post. -/
theorem sr2lcmM_meets (X : Sr2lcmCx S L) (PH : Program) (iH0 : ℕ) (PC : Program) (iC0 : ℕ)
    (PD : Program) (iD0 : ℕ) (R : Program) (lim : Limits) (dp : ℕ) (e : ℝ)
    (needH needC needD : List ℕ → Need) (CH : ℝ) (KH : ℕ) (CC CD : ℝ) (TC TD Lb : ℕ)
    (H1 : Sr2lcmS1Hyp X ⟨(X.K.ram X.η X.hη X.hηm).P ++
        ((sr2lcmMG X PH iH0 PC iC0 PD iD0).tailP X.K.m L.np X.K0 ++ R),
      (sr2lcmMG X PH iH0 PC iC0 PD iD0).idx, (X.K.ram X.η X.hη X.hηm).iPe, lim, dp, e, needH, CH, KH⟩)
    (H2 : Sr2lcmS2Hyp X ⟨(sr2lcmMG X PH iH0 PC iC0 PD iD0).tailP X.K.m L.np X.K0 ++ R,
      (sr2lcmMG X PH iH0 PC iC0 PD iD0).idx, lim, dp, needC, CC, needD, CD, e, TC, TD, Lb,
      sr2lcmMBX X needH needC needD⟩) :
    Meets lim ((sr2lcmMG X PH iH0 PC iC0 PD iD0).Q3 X.K.m L.np X.K0 ++ R)
      (X.K.ram X.η X.hη X.hηm).P.length dp X.args X.μ0
      (sr2lcmT15 X ⟨(X.K.ram X.η X.hη X.hηm).P ++
          ((sr2lcmMG X PH iH0 PC iC0 PD iD0).tailP X.K.m L.np X.K0 ++ R),
        (sr2lcmMG X PH iH0 PC iC0 PD iD0).idx, (X.K.ram X.η X.hη X.hηm).iPe, lim, dp, e, needH, CH,
        KH⟩ +
        sr2lcmS2T69 X ⟨(sr2lcmMG X PH iH0 PC iC0 PD iD0).tailP X.K.m L.np X.K0 ++ R,
          (sr2lcmMG X PH iH0 PC iC0 PD iD0).idx, lim, dp, needC, CC, needD, CD, e, TC, TD, Lb,
          sr2lcmMBX X needH needC needD⟩)
      (fun res μ' => Sr2lcmPost X.K X.η X.N X.es X.inst X.csr X.π X.BUCKETS X.TUP
        (sr2lcmMBX X needH needC needD) lim.word res μ') := by
  have hget := (sr2lcmMG X PH iH0 PC iC0 PD iD0).Q3_get_body X.K.m L.np X.K0 R
  rw [sr2lcmM_Q3] at hget ⊢
  refine Meets.of_body hget ?_
  unfold sr2lcmMBody
  exact sr2lcmSeg15_ends H1 (fun _ _ => rfl) rfl fun σ' h5 => sr2lcmSeg69_ends H2 h5

end Run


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
# Shared-rows 2.8532298: one cyclic product on a donor sub-list (`ModSr2LayCoreRamSub`)

Proves `sr2lcmD_callSub` (`ModSr2LayCoreRamStubs`): `srCyclicMenuCall_ends` with the CSR of the
full instance `instC` and the product of any instance `inst` that agrees with `instC` on the
listed donors (same `T`, same `L` on the donors, donors exactly the nonempty `inst.L`). The
program is unchanged (`srPackCyclicMenuBody` with its four helpers); only the proofs change:
* `sr2lcsPack_ends_masked`: the pack, with the `X` step from `sr2lcsX_ends` (`ModSr2LayCoreRamSubX`),
  which reads `L` only at listed donors, so its time counts `Σ_{donors} |instC.L|`;
* `sr2lcsCall_ends_pres_masked`: pack → native → extract, with the preservation clause below
  `ROW_QUOT` (copied from `srCyclicMenuCall_ends_pres_masked`).
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

private lemma sr2lcsY_coord_eq (nAB nABU r : ℕ) :
    r / nABU / nAB = r / (nAB * nABU) ∧
    (r / nABU % nAB) * nABU + r % nABU = r % (nAB * nABU) := by
  constructor
  · rw [Nat.div_div_eq_div_mul, mul_comm]
  · have h1 := Nat.div_add_mod r nABU
    have h2 := Nat.div_add_mod (r / nABU) nAB
    have h3 := Nat.div_add_mod r (nAB * nABU)
    have hdiv : r / (nAB * nABU) = r / nABU / nAB := by rw [Nat.div_div_eq_div_mul, mul_comm]
    rw [hdiv] at h3
    have h4 : nAB * nABU * (r / nABU / nAB) + ((r / nABU % nAB) * nABU + r % nABU) = r := by
      have : nAB * nABU * (r / nABU / nAB) + (r / nABU % nAB) * nABU =
          nABU * (nAB * (r / nABU / nAB) + r / nABU % nAB) := by ring
      rw [← add_assoc, this, h2, h1]
    omega

set_option maxHeartbeats 1200000 in
/-- **Exact Masked Light-RAM Specification of `srPackCyclicMenuBody`**:
packs `Φ_OUT`, `X_OUT`, `Y_OUT` in `O(|X| + |Y| + |Φ| + |L| + numI * nMid + nRow + nMid)` steps
(**ZERO `RW_IN`**, **ZERO `allSols`**) and discharges `IncProdInst.Pre` for `srCyclicMenuIncInstMasked`,
skipping `(i, j)` with `eyMask i j = false` (encoded as `ar.T_TAB[i * nJ + j] = -1`). -/
theorem sr2lcsPack_ends_masked {lim : Limits} {Prog : Program}
    {dp iDivMod iCopy iPackX iPackY nB numI nJ w nP nBin nRow nMid nR nQueries Bd : ℕ}
    (s : List IncFactor × ℕ) (t : ℕ) (Φ_block : List ℤ)
    {instC : SrListInst nB numI nJ w} {μ : ℕ → ℤ} (inst : SrListInst nB numI nJ w)
    (eyMask : Fin numI → Fin nJ → Bool)
    (csr : SrListCsr instC μ)
    (hL_val : ∀ p < csr.lOff (nB * nJ), 0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (pool : Fin nJ → Fin nP)
    (pointBin : Fin nB × Fin nP → Fin nBin)
    (pointFullRow : Fin nB × Fin nP → Fin nRow)
    (pointPhase : Fin nB × Fin nP → ZMod (2 ^ w))
    (leftMiddle : Fin nB → Fin nJ → Fin nMid)
    (decodeMid : Fin nMid → Option (Fin nJ))
    (donors : List (Fin nB × Fin nJ)) (hnd : donors.Nodup)
    (hen : ∀ bj : Fin nB × Fin nJ, bj ∈ donors ↔ (inst.L bj.1 bj.2).Nonempty)
    (hL' : ∀ bj ∈ donors, inst.L bj.1 bj.2 = instC.L bj.1 bj.2)
    (ar : SrCyclicPackArena nB numI nJ w nP nBin nRow nMid nR nQueries donors.length (csr.lOff (nB * nJ))
      (incMixDims s.1 s.2) t lim.space)
    (hLV_eq : csr.L_VAL = ar.L_VAL) (hLO_eq : csr.L_OFF = ar.L_OFF)
    (hT : ∀ (i : Fin numI) (j : Fin nJ),
      μ (ar.T_TAB + i.val * nJ + j.val) = if eyMask i j then ((inst.T i j).val : ℤ) else -1)
    (hDivMod : Prog[iDivMod]? = some srDivModTabBody)
    (hCopy : Prog[iCopy]? = some srCopyArrBody)
    (hPackX : Prog[iPackX]? = some srPackCyclicXBody)
    (hPackY : Prog[iPackY]? = some srPackCyclicYBody)
    (hdp : dp < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word) (hw4 : (4 : ℤ) ≤ lim.word)
    (hQ2_w : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hBd_ge1 : 1 ≤ Bd) (hBd_w : (Bd : ℤ) ≤ lim.word)
    (hd_pos : 0 < (incMixDims s.1 s.2).BC ^ t ∧ 0 < (incMixDims s.1 s.2).AB ^ t ∧
      0 < (incMixDims s.1 s.2).AC ^ t ∧ 0 < (incMixDims s.1 s.2).ACU ^ t ∧
      0 < (incMixDims s.1 s.2).ABU ^ t ∧ 0 < (incMixDims s.1 s.2).CU ^ t)
    (hnI : numI ≤ (incMixDims s.1 s.2).BC ^ t)
    (hnBin : nBin ≤ (incMixDims s.1 s.2).ACU ^ t)
    (hnMid : nMid ≤ (incMixDims s.1 s.2).AB ^ t * (incMixDims s.1 s.2).ABU ^ t)
    (hnRow : nRow ≤ (incMixDims s.1 s.2).AC ^ t * (incMixDims s.1 s.2).CU ^ t)
    (hsplit : IncPhiSplit (incMixUs s.1 s.2) (incMixDims s.1 s.2) Φ_block)
    (hlenΦ : Φ_block.length = (incMixDims s.1 s.2).ACU * (incMixDims s.1 s.2).ABU * (incMixDims s.1 s.2).CU)
    (hbinΦ : ∀ v ∈ Φ_block, v = 0 ∨ v = 1)
    (hPOOL : ∀ j : Fin nJ, μ (ar.POOL + j.val) = ((pool j).val : ℤ))
    (hPB : ∀ (b : Fin nB) (a : Fin nP), μ (ar.POINT_BIN + b.val * nP + a.val) = ((pointBin (b, a)).val : ℤ))
    (hPR : ∀ (b : Fin nB) (a : Fin nP), μ (ar.POINT_ROW + b.val * nP + a.val) = ((pointFullRow (b, a)).val : ℤ))
    (hPP : ∀ (b : Fin nB) (a : Fin nP), μ (ar.POINT_PHASE + b.val * nP + a.val) = ((pointPhase (b, a)).val : ℤ))
    (hLM : ∀ (b : Fin nB) (j : Fin nJ), μ (ar.LEFT_MID + b.val * nJ + j.val) = ((leftMiddle b j).val : ℤ))
    (hDON : ∀ k (hk : k < donors.length),
      μ (ar.DONORS + 2 * k) = ((donors[k]'hk).1.val : ℤ) ∧ μ (ar.DONORS + 2 * k + 1) = ((donors[k]'hk).2.val : ℤ))
    (hDEC : ∀ mid : Fin nMid, μ (ar.DECODE + mid.val) = match decodeMid mid with | some j => (j.val : ℤ) | none => -1)
    (hPHI : Seg μ ar.PHI_IN Φ_block)
    (hCU_w : ((incMixDims s.1 s.2).CU ^ t : ℤ) ≤ lim.word)
    (hABU_w : ((incMixDims s.1 s.2).ABU ^ t : ℤ) ≤ lim.word)
    (hbdX : ∀ ac (bin : Fin nBin) (mid : Fin nMid) (e₁ : ℕ),
      (srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
        ((incMixDims s.1 s.2).CU ^ t) ac bin mid e₁).1 ≤ Bd ∧
      (srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
        ((incMixDims s.1 s.2).CU ^ t) ac bin mid e₁).2 ≤ Bd) :
    let d := incMixDims s.1 s.2
    let Q : ℕ := 2 ^ w
    let x := srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase leftMiddle
      decodeMid Bd ar.PHI_OUT ar.X_OUT ar.Y_OUT ar.Z_OUT
    Ends lim Prog dp (srPackCyclicMenuBody iDivMod iCopy iPackX iPackY)
      ⟨frame [(nRow : ℤ), nMid, numI, nP, nJ, Q, donors.length,
              d.BC ^ t, d.AB ^ t, d.AC ^ t, d.ACU ^ t, d.ABU ^ t, d.CU ^ t,
              d.ACU * d.ABU * d.CU,
              ar.POOL, ar.POINT_BIN, ar.POINT_ROW, ar.POINT_PHASE,
              ar.L_VAL, ar.L_OFF, ar.LEFT_MID, ar.DONORS, ar.DECODE, ar.T_TAB, ar.PHI_IN,
              ar.ROW_QUOT, ar.ROW_REM, ar.MID_QUOT, ar.MID_REM, ar.PHI_OUT, ar.X_OUT, ar.Y_OUT], μ⟩
      (srPackCyclicMenuSteps d t w nRow nMid numI donors.length ((donors.map fun bj => (instC.L bj.1 bj.2).card).sum)) fun σ =>
        σ.loc 0 = ((d.BC ^ t * d.AB ^ t * d.ABU ^ t * (2 * Q) : ℕ) : ℤ) ∧
        x.Pre σ.mem ar.ipFr ∧
        (∀ row < nRow, σ.mem (ar.ROW_QUOT + row) = ((row / x.nCU : ℕ) : ℤ) ∧
          σ.mem (ar.ROW_REM + row) = ((row % x.nCU : ℕ) : ℤ)) ∧
        (∀ a, a < ar.ROW_QUOT ∨ ar.Z_OUT ≤ a → σ.mem a = μ a) := by
  dsimp only; unfold srPackCyclicMenuBody srPackCyclicMenuSteps
  let d := incMixDims s.1 s.2
  let Q := 2 ^ w; have hQ_pos : 0 < Q := Nat.two_pow_pos w
  let nBC := d.BC ^ t; let nAB := d.AB ^ t; let nAC := d.AC ^ t
  let nACU := d.ACU ^ t; let nABU := d.ABU ^ t; let nCU := d.CU ^ t
  let lenΦ := d.ACU * d.ABU * d.CU
  let x := srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase leftMiddle
    decodeMid Bd ar.PHI_OUT ar.X_OUT ar.Y_OUT ar.Z_OUT
  have o1 := ar.ho1; have o2 := ar.ho2; have o3 := ar.ho3; have o4 := ar.ho4
  have o5 : ar.PHI_OUT + lenΦ ≤ ar.X_OUT := ar.ho5
  have o6 : ar.X_OUT + nAB * nAC * nACU * nABU * (2 * Q) ≤ ar.Y_OUT := ar.ho6
  have o7 : ar.Y_OUT + nBC * nAB * nABU * (2 * Q) ≤ ar.Z_OUT := ar.ho7
  have o8 : ar.Z_OUT + nBC * nAC * nACU * nCU * (4 * Q - 1) ≤ ar.ipFr := ar.ho8
  have o9 := ar.ho9; have o10 := ar.ho10
  have iP := ar.hin_P; have iPB := ar.hin_PB; have iPR := ar.hin_PR; have iPP := ar.hin_PP
  have iLV := ar.hin_LV; have iLO := ar.hin_LO; have iLM := ar.hin_LM; have iDON := ar.hin_DON
  have iDEC := ar.hin_DEC; have iT := ar.hin_T; have iPHI : ar.PHI_IN + lenΦ ≤ ar.ROW_QUOT := ar.hin_PHI
  -- 1. ROW_QUOT, ROW_REM
  have m1 : Meets lim Prog iDivMod (dp + 1) [(nRow : ℤ), nCU, ar.ROW_QUOT, ar.ROW_REM] μ
      (srDivModTabSteps nRow) fun res μ1 =>
        res = (nRow : ℤ) ∧
        (∀ i < nRow, μ1 (ar.ROW_QUOT + i) = ((i / nCU : ℕ) : ℤ) ∧ μ1 (ar.ROW_REM + i) = ((i % nCU : ℕ) : ℤ)) ∧
        (∀ a, (a < ar.ROW_QUOT ∨ ar.ROW_QUOT + nRow ≤ a) → (a < ar.ROW_REM ∨ ar.ROW_REM + nRow ≤ a) → μ1 a = μ a) :=
    Meets.of_body hDivMod (srDivModTab_ends hd_pos.2.2.2.2.2 hsw (by exact_mod_cast hCU_w) (by omega) (by omega) (by omega))
  refine Ends.callThen m1 ?_ (by simp [Expr.Safe, Expr.val, frame, nCU, d]) hdp
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  rintro _ μ1 ⟨_, hR1, hp1⟩
  -- 2. MID_QUOT, MID_REM
  have m2 : Meets lim Prog iDivMod (dp + 1) [(nMid : ℤ), nABU, ar.MID_QUOT, ar.MID_REM] μ1
      (srDivModTabSteps nMid) fun res μ2 =>
        res = (nMid : ℤ) ∧
        (∀ i < nMid, μ2 (ar.MID_QUOT + i) = ((i / nABU : ℕ) : ℤ) ∧ μ2 (ar.MID_REM + i) = ((i % nABU : ℕ) : ℤ)) ∧
        (∀ a, (a < ar.MID_QUOT ∨ ar.MID_QUOT + nMid ≤ a) → (a < ar.MID_REM ∨ ar.MID_REM + nMid ≤ a) → μ2 a = μ1 a) :=
    Meets.of_body hDivMod (srDivModTab_ends hd_pos.2.2.2.2.1 hsw (by exact_mod_cast hABU_w) (by omega) (by omega) (by omega))
  refine Ends.callThen m2 ?_ (by simp [Expr.Safe, Expr.val, frame, nABU, d]) hdp
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  rintro _ μ2 ⟨_, hM2, hp2⟩
  -- 3. Copy PHI_IN -> PHI_OUT
  have m3 : Meets lim Prog iCopy (dp + 1) [(lenΦ : ℤ), ar.PHI_IN, ar.PHI_OUT] μ2
      (srCopyArrSteps lenΦ) fun res μ3 =>
        res = (lenΦ : ℤ) ∧ (∀ i < lenΦ, μ3 (ar.PHI_OUT + i) = μ2 (ar.PHI_IN + i)) ∧
        (∀ a, a < ar.PHI_OUT ∨ ar.PHI_OUT + lenΦ ≤ a → μ3 a = μ2 a) :=
    Meets.of_body hCopy (srCopyArr_ends (by omega) (by omega) hsw (fun a _ _ => by omega))
  refine Ends.callThen m3 ?_ (by simp [Expr.Safe, Expr.val, frame, lenΦ, d]) hdp
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; dsimp only [d, lenΦ]; omega)
  rintro _ μ3 ⟨_, hPhi3, hp3⟩
  have hlt3 : ∀ a, a < ar.ROW_QUOT → μ3 a = μ a := fun a ha => by
    rw [hp3 a (by omega), hp2 a (by omega) (by omega), hp1 a (by omega) (by omega)]
  -- 4. Pack X_OUT
  have m4 : Meets lim Prog iPackX (dp + 1)
      [(nAB : ℤ), nAC, nACU, nABU, Q, nP, nJ, donors.length,
       ar.POOL, ar.POINT_BIN, ar.POINT_ROW, ar.POINT_PHASE,
       ar.L_VAL, ar.L_OFF, ar.LEFT_MID, ar.DONORS,
       ar.ROW_QUOT, ar.MID_QUOT, ar.MID_REM, ar.X_OUT] μ3
      (srPackCyclicXSteps nAB nAC nACU nABU Q donors.length ((donors.map fun bj => (instC.L bj.1 bj.2).card).sum)) fun res μ4 =>
        res = ((nAB * nAC * nACU * nABU * (2 * Q) : ℕ) : ℤ) ∧
        (∀ ab < nAB, ∀ ac < nAC, ∀ acu < nACU, ∀ abu < nABU, ∀ e₁ < Q,
          let idx := (((ab * nAC + ac) * nACU + acu) * nABU + abu) * (2 * Q) + 2 * e₁
          (μ4 (ar.X_OUT + idx), μ4 (ar.X_OUT + idx + 1)) =
            if h : acu < nBin ∧ ab * nABU + abu < nMid then
              srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
                nCU ac ⟨acu, h.1⟩ ⟨ab * nABU + abu, h.2⟩ e₁
            else (0, 0)) ∧
        (∀ a, a < ar.X_OUT ∨ ar.X_OUT + nAB * nAC * nACU * nABU * (2 * Q) ≤ a → μ4 a = μ3 a) := by
    have h4 := sr2lcsX_ends (Prog := Prog) (dp := dp + 1) (nCU := nCU) (μ := μ3)
      (POOL := ar.POOL) (POINT_BIN := ar.POINT_BIN) (POINT_ROW := ar.POINT_ROW)
      (POINT_PHASE := ar.POINT_PHASE) (LEFT_MID := ar.LEFT_MID) (DONORS := ar.DONORS)
      (ROW_QUOT := ar.ROW_QUOT) (MID_QUOT := ar.MID_QUOT) (MID_REM := ar.MID_REM) (X_OUT := ar.X_OUT) csr inst
      (fun p hp => hlt3 _ (by omega))
      (fun idx hidx => by rw [hlt3 _ (by omega)]; exact csr.hlOff_mem idx hidx)
      hL_val
      pool pointBin pointFullRow pointPhase leftMiddle donors hnd hen hL'
      hd_pos.2.1 hd_pos.2.2.1 hd_pos.2.2.2.1 hd_pos.2.2.2.2.1 hd_pos.2.2.2.2.2 hnBin hnMid hnRow
      (fun j => by have := j.isLt; rw [hlt3 _ (by omega)]; exact hPOOL j)
      (fun b a => by have hba : b.val * nP + a.val < nB * nP := by have := Nat.mul_le_mul_right nP b.isLt; rw [Nat.succ_mul] at this; have := a.isLt; omega
                     rw [hlt3 _ (by omega)]; exact hPB b a)
      (fun b a => by have hba : b.val * nP + a.val < nB * nP := by have := Nat.mul_le_mul_right nP b.isLt; rw [Nat.succ_mul] at this; have := a.isLt; omega
                     rw [hlt3 _ (by omega)]; exact hPR b a)
      (fun b a => by have hba : b.val * nP + a.val < nB * nP := by have := Nat.mul_le_mul_right nP b.isLt; rw [Nat.succ_mul] at this; have := a.isLt; omega
                     rw [hlt3 _ (by omega)]; exact hPP b a)
      (fun b j => by have hbj : b.val * nJ + j.val < nB * nJ := by have := Nat.mul_le_mul_right nJ b.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega
                     rw [hlt3 _ (by omega)]; exact hLM b j)
      (fun k hk => by rw [hlt3 _ (by omega), hlt3 _ (by omega)]; exact hDON k hk)
      (fun row hr => by rw [hp3 _ (by omega), hp2 _ (by omega) (by omega)]; exact (hR1 row hr).1)
      (fun mid hm => by rw [hp3 _ (by omega)]; exact (hM2 mid hm).1)
      (fun mid hm => by rw [hp3 _ (by omega)]; exact (hM2 mid hm).2)
      hsw (by omega) hQ2_w (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by have := ar.ho6; omega)
      (fun a ha1 ha2 => by omega)
      (fun ac bin mid e₁ => ⟨le_trans (hbdX ac bin mid e₁).1 hBd_w, le_trans (hbdX ac bin mid e₁).2 hBd_w⟩)
    rw [hLV_eq, hLO_eq] at h4
    exact Meets.of_body hPackX h4
  refine Ends.callThen m4 ?_ (by simp [Expr.Safe, Expr.val, frame, nAB, nAC, nACU, nABU, Q, d]) hdp
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; dsimp only [d, nAB, nAC, nACU, nABU, lenΦ, Q]; omega)
  rintro _ μ4 ⟨_, hX4, hp4⟩
  have hlt4 : ∀ a, a < ar.ROW_QUOT → μ4 a = μ a := fun a ha => by rw [hp4 a (by omega), hlt3 a ha]
  -- 5. Pack Y_OUT
  have m5 : Meets lim Prog iPackY (dp + 1)
      [(numI : ℤ), nBC, nAB, nABU, Q, nMid, nJ, ar.DECODE, ar.T_TAB, ar.Y_OUT] μ4
      (srPackCyclicYSteps nBC nAB nABU Q numI nMid) fun res μ5 =>
        res = ((nBC * nAB * nABU * (2 * Q) : ℕ) : ℤ) ∧
        (∀ k < nBC * nAB * nABU * (2 * Q),
          let e := k % (2 * Q); let r := k / (2 * Q)
          let mid := r % (nAB * nABU); let bc := r / (nAB * nABU)
          μ5 (ar.Y_OUT + k) =
            if h : bc < numI ∧ mid < nMid then
              match decodeMid ⟨mid, h.2⟩ with
              | some j => if eyMask ⟨bc, h.1⟩ j = true ∧ e = 2 * (inst.T ⟨bc, h.1⟩ j).val then 1 else 0
              | none => 0
            else 0) ∧
        (∀ a, a < ar.Y_OUT ∨ ar.Y_OUT + nBC * nAB * nABU * (2 * Q) ≤ a → μ5 a = μ4 a) :=
    Meets.of_body hPackY (srPackCyclicY_ends_masked (dp := dp + 1) (inst := inst) eyMask decodeMid
      hd_pos.1 hd_pos.2.1 hd_pos.2.2.2.2.1 hnI hnMid
      (fun mid => by have := mid.isLt; rw [hlt4 _ (by omega)]; exact hDEC mid)
      (fun i j => by have hij : i.val * nJ + j.val < numI * nJ := by have := Nat.mul_le_mul_right nJ i.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega
                     rw [hlt4 _ (by omega)]; exact hT i j)
      hsw (by omega) hQ2_w (by omega) (by omega) (by dsimp only [Q] at o7; omega) (fun a ha1 ha2 => by omega))
  refine Ends.callLast m5 ?_ (by simp [Expr.Safe, Expr.val, frame, nBC, nAB, nABU, Q, d]) hdp
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; dsimp only [d, nBC, nAB, nAC, nACU, nABU, lenΦ, Q]; omega)
  rintro rY μ5 ⟨hrY, hY5, hp5⟩
  refine ⟨hrY, ?_, fun row hrow => ?_, fun a ha => by
    dsimp only
    rw [hp5 a (by omega), hp4 a (by omega), hp3 a (by omega),
        hp2 a (by omega) (by omega), hp1 a (by omega) (by omega)]⟩
  · -- Discharge x.Pre μ5 ar.ipFr
    refine ⟨by dsimp only [x, srCyclicMenuIncInstMasked]; omega, hsplit, hlenΦ,
      by simp [srCyclicMenuIncInstMasked, IncProdInst.lenX, IncProdInst.nAB, IncProdInst.nAC, IncProdInst.nACU, IncProdInst.nABU],
      by simp [srCyclicMenuIncInstMasked, IncProdInst.lenY, IncProdInst.nBC, IncProdInst.nAB, IncProdInst.nABU],
      hbinΦ, ?_, ?_, ?_, ?_, ?_,
      by simpa [x, srCyclicMenuIncInstMasked, IncProdInst.lenΦ] using (by omega : ar.PHI_OUT + lenΦ ≤ ar.Z_OUT),
      by simpa [x, srCyclicMenuIncInstMasked, IncProdInst.lenX, IncProdInst.nAB, IncProdInst.nAC, IncProdInst.nACU, IncProdInst.nABU] using (by omega : ar.X_OUT + nAB * nAC * nACU * nABU * (2 * Q) ≤ ar.Z_OUT),
      by simpa [x, srCyclicMenuIncInstMasked, IncProdInst.lenY, IncProdInst.nBC, IncProdInst.nAB, IncProdInst.nABU] using (by omega : ar.Y_OUT + nBC * nAB * nABU * (2 * Q) ≤ ar.Z_OUT),
      by have h2L : 2 * (2 * 2 ^ w) - 1 = 4 * 2 ^ w - 1 := by omega
         simpa [x, srCyclicMenuIncInstMasked, IncProdInst.lenZ, IncProdInst.nBC, IncProdInst.nAC, IncProdInst.nACU, IncProdInst.nCU, h2L] using ar.ho8⟩
    · intro i hi
      have hi' : i < lenΦ := by dsimp only [lenΦ, d]; rw [← hlenΦ]; exact hi
      change μ5 (ar.PHI_OUT + i) = Φ_block[i]'hi
      rw [hp5 _ (by omega), hp4 _ (by omega), hPhi3 i hi',
          hp2 _ (by omega) (by omega), hp1 _ (by omega) (by omega)]
      exact hPHI i hi
    · intro k hk
      have hk' : k < nAB * nAC * nACU * nABU * (2 * Q) := by simpa [x, srCyclicMenuIncInstMasked] using hk
      change μ5 (ar.X_OUT + k) = _
      rw [hp5 _ (by omega)]
      let e := k % (2 * Q); let r := k / (2 * Q); let e₁ := e / 2; let ch := e % 2
      let abu := r % nABU; let r1 := r / nABU; let acu := r1 % nACU; let r2 := r1 / nACU
      let ac := r2 % nAC; let ab := r2 / nAC
      have he : e < 2 * Q := Nat.mod_lt _ (by omega)
      have he₁ : e₁ < Q := by omega
      have habu : abu < nABU := Nat.mod_lt _ hd_pos.2.2.2.2.1
      have hacu : acu < nACU := Nat.mod_lt _ hd_pos.2.2.2.1
      have hac : ac < nAC := Nat.mod_lt _ hd_pos.2.2.1
      have hab : ab < nAB := by
        have hr : r < nAB * nAC * nACU * nABU := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hk')
        have hr1 : r1 < nAB * nAC * nACU := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hr)
        have hr2 : r2 < nAB * nAC := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hr1)
        exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hr2)
      have hk_eq : (((ab * nAC + ac) * nACU + acu) * nABU + abu) * (2 * Q) + (2 * e₁ + ch) = k := by
        have h1 : ab * nAC + ac = r2 := Nat.div_add_mod' r2 nAC
        have h2 : r2 * nACU + acu = r1 := Nat.div_add_mod' r1 nACU
        have h3 : r1 * nABU + abu = r := Nat.div_add_mod' r nABU
        have h4 : r * (2 * Q) + e = k := Nat.div_add_mod' k (2 * Q)
        have h5 : 2 * e₁ + ch = e := Nat.div_add_mod e 2
        rw [h1, h2, h3, h5, h4]
      have hval := hX4 ab hab ac hac acu hacu abu habu e₁ he₁
      simp only [srCyclicMenuIncInstMasked, List.getElem_map, List.getElem_range]
      change μ4 (ar.X_OUT + k) =
        if h : acu < nBin ∧ ab * nABU + abu < nMid then
          let val := srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle nCU ac ⟨acu, h.1⟩ ⟨ab * nABU + abu, h.2⟩ e₁
          if ch = 0 then val.1 else val.2
        else 0
      rcases (by omega : ch = 0 ∨ ch = 1) with hch | hch
      · have haddr : ar.X_OUT + k = ar.X_OUT + ((((ab * nAC + ac) * nACU + acu) * nABU + abu) * (2 * Q) + 2 * e₁) := by omega
        have hf := congrArg Prod.fst hval; dsimp only at hf
        rw [haddr, hf, hch]; by_cases hc : acu < nBin ∧ ab * nABU + abu < nMid <;> simp [hc]
      · have haddr : ar.X_OUT + k = ar.X_OUT + ((((ab * nAC + ac) * nACU + acu) * nABU + abu) * (2 * Q) + 2 * e₁) + 1 := by omega
        have hs := congrArg Prod.snd hval; dsimp only at hs
        rw [haddr, hs, hch]; by_cases hc : acu < nBin ∧ ab * nABU + abu < nMid <;> simp [hc]
    · intro k hk
      have hk' : k < nBC * nAB * nABU * (2 * Q) := by simpa [x, srCyclicMenuIncInstMasked] using hk
      change μ5 (ar.Y_OUT + k) = _
      rw [hY5 k hk']
      have hcoord := sr2lcsY_coord_eq ((incMixDims s.1 s.2).AB ^ t) ((incMixDims s.1 s.2).ABU ^ t) (k / (2 * 2 ^ w))
      simp only [srCyclicMenuIncInstMasked, List.getElem_map, List.getElem_range]
      dsimp only [nAB, nABU, d, Q]
      simp only [hcoord.1, hcoord.2]; rfl
    · intro v hv
      simp only [srCyclicMenuIncInstMasked, List.mem_map, List.mem_range] at hv
      rcases hv with ⟨k, _, rfl⟩
      split_ifs with h1 h2
      · rw [abs_of_nonneg (srCyclicLeftEntry_nonneg inst pool pointBin pointFullRow pointPhase leftMiddle _ _ _ _ _).1]
        exact (hbdX _ _ _ _).1
      · rw [abs_of_nonneg (srCyclicLeftEntry_nonneg inst pool pointBin pointFullRow pointPhase leftMiddle _ _ _ _ _).2]
        exact (hbdX _ _ _ _).2
      · simp
    · intro v hv
      simp only [srCyclicMenuIncInstMasked, List.mem_map, List.mem_range] at hv
      rcases hv with ⟨k, _, rfl⟩
      split_ifs with h1
      · split
        · split_ifs <;> simp
          exact_mod_cast hBd_ge1
        · simp
      · simp
  · dsimp only
    rw [hp5 _ (by omega), hp4 _ (by omega), hp3 _ (by omega), hp2 _ (by omega) (by omega)]
    rw [hp5 _ (by omega), hp4 _ (by omega), hp3 _ (by omega), hp2 _ (by omega) (by omega)]
    exact hR1 row hrow

set_option maxHeartbeats 1200000 in
/-- Masked preservation version of `srCyclicMenuCall_ends_masked`: additionally guarantees
`∀ a, a < ar.ROW_QUOT → σ.mem a = μ a`. -/
theorem sr2lcsCall_ends_pres_masked {lim : Limits} {P_IP R : Program}
    {dp iPack iIP iExtract iDivMod iCopy iPackX iPackY : ℕ}
    {T_IP : List ℕ → ℕ} {need_IP : List ℕ → Need}
    (hIP : SolvesN incProdTask P_IP iIP T_IP need_IP)
    {nB numI nJ w nP nBin nRow nMid nR nQueries Bd : ℕ}
    (s : List IncFactor × ℕ) (t : ℕ) (Φ_block : List ℤ)
    {instC : SrListInst nB numI nJ w} {μ : ℕ → ℤ} (inst : SrListInst nB numI nJ w)
    (eyMask : Fin numI → Fin nJ → Bool)
    (csr : SrListCsr instC μ)
    (hL_val : ∀ p < csr.lOff (nB * nJ), 0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (pool : Fin nJ → Fin nP)
    (pointBin : Fin nB × Fin nP → Fin nBin)
    (pointFullRow : Fin nB × Fin nP → Fin nRow)
    (pointPhase : Fin nB × Fin nP → ZMod (2 ^ w))
    (leftMiddle : Fin nB → Fin nJ → Fin nMid)
    (decodeMid : Fin nMid → Option (Fin nJ))
    (readBlock : Fin nR → Fin nB) (readI : Fin nR → Fin numI) (readD : Fin nR → ZMod (2 ^ w))
    (qRead : Fin nQueries → Fin nR) (qPool : Fin nQueries → Fin nP)
    (donors : List (Fin nB × Fin nJ)) (hnd : donors.Nodup)
    (hen : ∀ bj : Fin nB × Fin nJ, bj ∈ donors ↔ (inst.L bj.1 bj.2).Nonempty)
    (hL' : ∀ bj ∈ donors, inst.L bj.1 bj.2 = instC.L bj.1 bj.2)
    (ar : SrCyclicPackArena nB numI nJ w nP nBin nRow nMid nR nQueries donors.length (csr.lOff (nB * nJ))
      (incMixDims s.1 s.2) t lim.space)
    (hLV_eq : csr.L_VAL = ar.L_VAL) (hLO_eq : csr.L_OFF = ar.L_OFF)
    (hT : ∀ (i : Fin numI) (j : Fin nJ),
      μ (ar.T_TAB + i.val * nJ + j.val) = if eyMask i j then ((inst.T i j).val : ℤ) else -1)
    (hPack : (P_IP ++ R)[iPack]? = some (srPackCyclicMenuBody iDivMod iCopy iPackX iPackY))
    (hExtract : (P_IP ++ R)[iExtract]? = some srExtractCyclicZBody)
    (hDivMod : (P_IP ++ R)[iDivMod]? = some srDivModTabBody)
    (hCopy : (P_IP ++ R)[iCopy]? = some srCopyArrBody)
    (hPackX : (P_IP ++ R)[iPackX]? = some srPackCyclicXBody)
    (hPackY : (P_IP ++ R)[iPackY]? = some srPackCyclicYBody)
    (hdp : dp + 1 < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word) (hw4 : (4 : ℤ) ≤ lim.word)
    (hQ4_w : ((4 * 2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hBd_ge1 : 1 ≤ Bd) (hBd_w : (Bd : ℤ) ≤ lim.word)
    (hd_pos : 0 < (incMixDims s.1 s.2).BC ^ t ∧ 0 < (incMixDims s.1 s.2).AB ^ t ∧
      0 < (incMixDims s.1 s.2).AC ^ t ∧ 0 < (incMixDims s.1 s.2).ACU ^ t ∧
      0 < (incMixDims s.1 s.2).ABU ^ t ∧ 0 < (incMixDims s.1 s.2).CU ^ t)
    (hnI : numI ≤ (incMixDims s.1 s.2).BC ^ t)
    (hnBin : nBin ≤ (incMixDims s.1 s.2).ACU ^ t)
    (hnMid : nMid ≤ (incMixDims s.1 s.2).AB ^ t * (incMixDims s.1 s.2).ABU ^ t)
    (hnRow : nRow ≤ (incMixDims s.1 s.2).AC ^ t * (incMixDims s.1 s.2).CU ^ t)
    (hsplit : IncPhiSplit (incMixUs s.1 s.2) (incMixDims s.1 s.2) Φ_block)
    (hlenΦ : Φ_block.length = (incMixDims s.1 s.2).ACU * (incMixDims s.1 s.2).ABU * (incMixDims s.1 s.2).CU)
    (hbinΦ : ∀ v ∈ Φ_block, v = 0 ∨ v = 1)
    (hPOOL : ∀ j : Fin nJ, μ (ar.POOL + j.val) = ((pool j).val : ℤ))
    (hPB : ∀ (b : Fin nB) (a : Fin nP), μ (ar.POINT_BIN + b.val * nP + a.val) = ((pointBin (b, a)).val : ℤ))
    (hPR : ∀ (b : Fin nB) (a : Fin nP), μ (ar.POINT_ROW + b.val * nP + a.val) = ((pointFullRow (b, a)).val : ℤ))
    (hPP : ∀ (b : Fin nB) (a : Fin nP), μ (ar.POINT_PHASE + b.val * nP + a.val) = ((pointPhase (b, a)).val : ℤ))
    (hLM : ∀ (b : Fin nB) (j : Fin nJ), μ (ar.LEFT_MID + b.val * nJ + j.val) = ((leftMiddle b j).val : ℤ))
    (hDON : ∀ k (hk : k < donors.length),
      μ (ar.DONORS + 2 * k) = ((donors[k]'hk).1.val : ℤ) ∧ μ (ar.DONORS + 2 * k + 1) = ((donors[k]'hk).2.val : ℤ))
    (hDEC : ∀ mid : Fin nMid, μ (ar.DECODE + mid.val) = match decodeMid mid with | some j => (j.val : ℤ) | none => -1)
    (hQR : ∀ q : Fin nQueries, μ (ar.Q_READ + q.val) = ((qRead q).val : ℤ))
    (hQP : ∀ q : Fin nQueries, μ (ar.Q_POOL + q.val) = ((qPool q).val : ℤ))
    (hRB : ∀ r : Fin nR, μ (ar.READ_BLK + r.val) = ((readBlock r).val : ℤ))
    (hRI : ∀ r : Fin nR, μ (ar.READ_I + r.val) = ((readI r).val : ℤ))
    (hRD : ∀ r : Fin nR, μ (ar.READ_D + r.val) = ((readD r).val : ℤ))
    (hPHI : Seg μ ar.PHI_IN Φ_block)
    (hCU_w : ((incMixDims s.1 s.2).CU ^ t : ℤ) ≤ lim.word)
    (hABU_w : ((incMixDims s.1 s.2).ABU ^ t : ℤ) ≤ lim.word)
    (hbdX : ∀ ac (bin : Fin nBin) (mid : Fin nMid) (e₁ : ℕ),
      (srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
        ((incMixDims s.1 s.2).CU ^ t) ac bin mid e₁).1 ≤ Bd ∧
      (srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
        ((incMixDims s.1 s.2).CU ^ t) ac bin mid e₁).2 ≤ Bd)
    (hwb_ans : ∀ q : Fin nQueries,
      let x := srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase leftMiddle
        decodeMid Bd ar.PHI_OUT ar.X_OUT ar.Y_OUT ar.Z_OUT
      let ans := srCyclicRawAnswer x pointBin pointFullRow pointPhase readBlock readI readD (qRead q) (qPool q)
      |ans.1| ≤ lim.word ∧ |ans.2| ≤ lim.word)
    (hneed : (need_IP (incProdTask.pars
      (srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase leftMiddle
        decodeMid Bd ar.PHI_OUT ar.X_OUT ar.Y_OUT ar.Z_OUT))).Ok lim ar.ipFr (dp + 1)) :
    let d := incMixDims s.1 s.2
    let Q : ℕ := 2 ^ w
    let x := srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase leftMiddle
      decodeMid Bd ar.PHI_OUT ar.X_OUT ar.Y_OUT ar.Z_OUT
    Ends lim (P_IP ++ R) dp (srCyclicMenuCallBody iPack iIP iExtract)
      ⟨frame [(nRow : ℤ), nMid, numI, nP, nJ, Q, donors.length,
              d.BC ^ t, d.AB ^ t, d.AC ^ t, d.ACU ^ t, d.ABU ^ t, d.CU ^ t,
              d.ACU * d.ABU * d.CU,
              ar.POOL, ar.POINT_BIN, ar.POINT_ROW, ar.POINT_PHASE,
              ar.L_VAL, ar.L_OFF, ar.LEFT_MID, ar.DONORS, ar.DECODE, ar.T_TAB, ar.PHI_IN,
              ar.ROW_QUOT, ar.ROW_REM, ar.MID_QUOT, ar.MID_REM, ar.PHI_OUT, ar.X_OUT, ar.Y_OUT,
              d.BC, d.AB, d.AC, d.ACU, d.ABU, d.CU, t, Bd, ar.Z_OUT, ar.ipFr, ar.RAW_OUT,
              nQueries, ar.Q_READ, ar.Q_POOL, ar.READ_BLK, ar.READ_I, ar.READ_D], μ⟩
      (srCyclicMenuCallSteps d t w nRow nMid numI donors.length ((donors.map fun bj => (instC.L bj.1 bj.2).card).sum) nQueries (T_IP (incProdTask.pars x)))
      fun σ =>
        σ.loc 0 = (nQueries : ℤ) ∧
        (∀ q : Fin nQueries,
          let ans := srCyclicRawAnswer x pointBin pointFullRow pointPhase readBlock readI readD (qRead q) (qPool q)
          σ.mem (ar.RAW_OUT + 2 * q.val) = ans.1 ∧ σ.mem (ar.RAW_OUT + 2 * q.val + 1) = ans.2) ∧
        (∀ a, a < ar.ROW_QUOT → σ.mem a = μ a) := by
  dsimp only; unfold srCyclicMenuCallBody srCyclicMenuCallSteps
  let d := incMixDims s.1 s.2; let Q := 2 ^ w
  let x := srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase leftMiddle
    decodeMid Bd ar.PHI_OUT ar.X_OUT ar.Y_OUT ar.Z_OUT
  let packArgs : List ℤ := [(nRow : ℤ), nMid, numI, nP, nJ, Q, donors.length,
    d.BC ^ t, d.AB ^ t, d.AC ^ t, d.ACU ^ t, d.ABU ^ t, d.CU ^ t, d.ACU * d.ABU * d.CU,
    ar.POOL, ar.POINT_BIN, ar.POINT_ROW, ar.POINT_PHASE,
    ar.L_VAL, ar.L_OFF, ar.LEFT_MID, ar.DONORS, ar.DECODE, ar.T_TAB, ar.PHI_IN,
    ar.ROW_QUOT, ar.ROW_REM, ar.MID_QUOT, ar.MID_REM, ar.PHI_OUT, ar.X_OUT, ar.Y_OUT]
  let initL : List ℤ := packArgs ++ [(d.BC : ℤ), d.AB, d.AC, d.ACU, d.ABU, d.CU, t, Bd, ar.Z_OUT, ar.ipFr, ar.RAW_OUT,
    nQueries, ar.Q_READ, ar.Q_POOL, ar.READ_BLK, ar.READ_I, ar.READ_D]
  have mPack : Meets lim (P_IP ++ R) iPack (dp + 1) packArgs μ
      (srPackCyclicMenuSteps d t w nRow nMid numI donors.length ((donors.map fun bj => (instC.L bj.1 bj.2).card).sum)) fun res μ1 =>
        res = ((d.BC ^ t * d.AB ^ t * d.ABU ^ t * (2 * Q) : ℕ) : ℤ) ∧
        x.Pre μ1 ar.ipFr ∧
        (∀ row < nRow, μ1 (ar.ROW_QUOT + row) = ((row / x.nCU : ℕ) : ℤ) ∧
          μ1 (ar.ROW_REM + row) = ((row % x.nCU : ℕ) : ℤ)) ∧
        (∀ a, a < ar.ROW_QUOT ∨ ar.Z_OUT ≤ a → μ1 a = μ a) :=
    Meets.of_body hPack (sr2lcsPack_ends_masked (dp := dp + 1) s t Φ_block inst eyMask csr hL_val pool
      pointBin pointFullRow pointPhase leftMiddle decodeMid donors hnd hen hL' ar hLV_eq hLO_eq hT
      hDivMod hCopy hPackX hPackY hdp hsw hw4 (by omega) hBd_ge1 hBd_w hd_pos hnI hnBin hnMid hnRow
      hsplit hlenΦ hbinΦ hPOOL hPB hPR hPP hLM hDON hDEC hPHI hCU_w hABU_w hbdX)
  have hpack_eval : (((List.range 32).map Expr.var).map (·.val ⟨frame initL, μ⟩)) = packArgs := by
    simp [initL, packArgs, frame, Expr.val, List.range_succ]
  have hpack_safe : ∀ e ∈ (List.range 32).map Expr.var, e.Safe lim ⟨frame initL, μ⟩ := by
    intro e he; simp only [List.mem_map] at he; rcases he with ⟨_, _, rfl⟩; trivial
  have hpack_cost : (((List.range 32).map Expr.var).map Expr.cost).sum = 32 := by decide
  refine Ends.callThen mPack ?_ ⟨hpack_safe, hpack_eval⟩ (by omega) (by rw [hpack_cost]; dsimp only [d]; omega)
  rintro rP μ1 ⟨_, hPre1, hR1, hpres1⟩
  have mIP : Meets lim (P_IP ++ R) iIP (dp + 1) (incProdTask.args x ++ [(ar.ipFr : ℤ)]) μ1
      (T_IP (incProdTask.pars x)) fun r μ2 => incProdTask.Post x μ1 ar.ipFr r μ2 :=
    hIP.meets R (μ := μ1) x hPre1 hneed
  have hIP_eval : ([v 32, v 33, v 34, v 35, v 36, v 37, v 38, k 2 *' v 5, v 39, v 29, v 30, v 31, v 40, v 41].map
      (·.val ⟨Function.update (frame initL) 49 rP, μ1⟩)) = incProdTask.args x ++ [(ar.ipFr : ℤ)] := by
    simp [initL, packArgs, frame, Expr.val, Op.eval, incProdTask, x, srCyclicMenuIncInstMasked, d, Q]
  have hIP_safe : ∀ e ∈ [v 32, v 33, v 34, v 35, v 36, v 37, v 38, k 2 *' v 5, v 39, v 29, v 30, v 31, v 40, v 41],
      e.Safe lim ⟨Function.update (frame initL) 49 rP, μ1⟩ := by
    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      try trivial
    simp [initL, packArgs, frame, Expr.Safe, Expr.val, Op.eval, Q]; push_cast at hQ4_w; omega
  refine Ends.callThen mIP ?_ ⟨hIP_safe, hIP_eval⟩ (by omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; dsimp only [d, x]; omega)
  rintro rIP μ2 ⟨hZ2, hpres2⟩
  have hlt2 : ∀ a, a < ar.ROW_QUOT → μ2 a = μ a := fun a ha => by
    have := ar.ho1; have := ar.ho2; have := ar.ho3; have := ar.ho4
    have := ar.ho5; have := ar.ho6; have := ar.ho7; have := ar.ho8
    rw [hpres2 a ⟨by omega, Or.inl (by change a < ar.Z_OUT; omega)⟩, hpres1 a (Or.inl ha)]
  have hR2 : ∀ row < nRow, μ2 (ar.ROW_QUOT + row) = ((row / x.nCU : ℕ) : ℤ) ∧
      μ2 (ar.ROW_REM + row) = ((row % x.nCU : ℕ) : ℤ) := fun row hrow => by
    have o1 := ar.ho1; have o2 := ar.ho2; have o3 := ar.ho3; have o4 := ar.ho4
    have o5 := ar.ho5; have o6 := ar.ho6; have o7 := ar.ho7; have o8 := ar.ho8
    rw [hpres2 _ ⟨by omega, Or.inl (by change ar.ROW_QUOT + row < ar.Z_OUT; omega)⟩,
        hpres2 _ ⟨by omega, Or.inl (by change ar.ROW_REM + row < ar.Z_OUT; omega)⟩]
    exact hR1 row hrow
  have hZ_sp : ar.Z_OUT + x.lenZ ≤ lim.space := by
    have h2L : 2 * (2 * 2 ^ w) - 1 = 4 * 2 ^ w - 1 := by omega
    have hlenZ : x.lenZ = (incMixDims s.1 s.2).BC ^ t * (incMixDims s.1 s.2).AC ^ t *
        (incMixDims s.1 s.2).ACU ^ t * (incMixDims s.1 s.2).CU ^ t * (4 * 2 ^ w - 1) := by
      simp [IncProdInst.lenZ, IncProdInst.nBC, IncProdInst.nAC, IncProdInst.nACU, IncProdInst.nCU, x, srCyclicMenuIncInstMasked, h2L]
    have := ar.ho8; have := ar.ho9; have := ar.ho10; omega
  have mExt : Meets lim (P_IP ++ R) iExtract (dp + 1)
      [(nQueries : ℤ), x.nAC, x.nACU, x.nCU, Q, nP,
       ar.Q_READ, ar.Q_POOL, ar.READ_BLK, ar.READ_I, ar.READ_D,
       ar.POINT_BIN, ar.POINT_ROW, ar.POINT_PHASE, ar.ROW_QUOT, ar.ROW_REM, ar.Z_OUT, ar.RAW_OUT] μ2
      (srExtractCyclicZSteps nQueries) fun res μ3 =>
        res = (nQueries : ℤ) ∧
        (∀ q : Fin nQueries,
          let ans := srCyclicRawAnswer x pointBin pointFullRow pointPhase readBlock readI readD (qRead q) (qPool q)
          μ3 (ar.RAW_OUT + 2 * q.val) = ans.1 ∧ μ3 (ar.RAW_OUT + 2 * q.val + 1) = ans.2) ∧
        (∀ a, a < ar.RAW_OUT ∨ ar.RAW_OUT + 2 * nQueries ≤ a → μ3 a = μ2 a) :=
    Meets.of_body hExtract (srExtractCyclicZ_ends (dp := dp + 1) x rfl pointBin pointFullRow pointPhase
      readBlock readI readD qRead qPool hnI hnBin hnRow hd_pos.2.2.2.2.2 hZ2
      (fun q => by have := q.isLt; have := ar.hin_QR; rw [hlt2 _ (by omega)]; exact hQR q)
      (fun q => by have := q.isLt; have := ar.hin_QP; rw [hlt2 _ (by omega)]; exact hQP q)
      (fun r => by have := r.isLt; have := ar.hin_RB; rw [hlt2 _ (by omega)]; exact hRB r)
      (fun r => by have := r.isLt; have := ar.hin_RI; rw [hlt2 _ (by omega)]; exact hRI r)
      (fun r => by have := r.isLt; have := ar.hin_RD; rw [hlt2 _ (by omega)]; exact hRD r)
      (fun b a => by have hba : b.val * nP + a.val < nB * nP := by have := Nat.mul_le_mul_right nP b.isLt; rw [Nat.succ_mul] at this; have := a.isLt; omega
                     have := ar.hin_PB; rw [hlt2 _ (by omega)]; exact hPB b a)
      (fun b a => by have hba : b.val * nP + a.val < nB * nP := by have := Nat.mul_le_mul_right nP b.isLt; rw [Nat.succ_mul] at this; have := a.isLt; omega
                     have := ar.hin_PR; rw [hlt2 _ (by omega)]; exact hPR b a)
      (fun b a => by have hba : b.val * nP + a.val < nB * nP := by have := Nat.mul_le_mul_right nP b.isLt; rw [Nat.succ_mul] at this; have := a.isLt; omega
                     have := ar.hin_PP; rw [hlt2 _ (by omega)]; exact hPP b a)
      (fun row hrow => (hR2 row hrow).1)
      (fun row hrow => (hR2 row hrow).2)
      hsw hw4 hQ4_w
      (by have := ar.hin_QR; have := ar.ho1; have := ar.ho2; have := ar.ho3; have := ar.ho4; have := ar.ho5; have := ar.ho6; have := ar.ho7; have := ar.ho8; have := ar.ho9; have := ar.ho10; omega)
      (by have := ar.hin_QP; have := ar.ho1; have := ar.ho2; have := ar.ho3; have := ar.ho4; have := ar.ho5; have := ar.ho6; have := ar.ho7; have := ar.ho8; have := ar.ho9; have := ar.ho10; omega)
      (by have := ar.hin_RB; have := ar.ho1; have := ar.ho2; have := ar.ho3; have := ar.ho4; have := ar.ho5; have := ar.ho6; have := ar.ho7; have := ar.ho8; have := ar.ho9; have := ar.ho10; omega)
      (by have := ar.hin_RI; have := ar.ho1; have := ar.ho2; have := ar.ho3; have := ar.ho4; have := ar.ho5; have := ar.ho6; have := ar.ho7; have := ar.ho8; have := ar.ho9; have := ar.ho10; omega)
      (by have := ar.hin_RD; have := ar.ho1; have := ar.ho2; have := ar.ho3; have := ar.ho4; have := ar.ho5; have := ar.ho6; have := ar.ho7; have := ar.ho8; have := ar.ho9; have := ar.ho10; omega)
      (by have := ar.hin_PB; have := ar.ho1; have := ar.ho2; have := ar.ho3; have := ar.ho4; have := ar.ho5; have := ar.ho6; have := ar.ho7; have := ar.ho8; have := ar.ho9; have := ar.ho10; omega)
      (by have := ar.hin_PR; have := ar.ho1; have := ar.ho2; have := ar.ho3; have := ar.ho4; have := ar.ho5; have := ar.ho6; have := ar.ho7; have := ar.ho8; have := ar.ho9; have := ar.ho10; omega)
      (by have := ar.hin_PP; have := ar.ho1; have := ar.ho2; have := ar.ho3; have := ar.ho4; have := ar.ho5; have := ar.ho6; have := ar.ho7; have := ar.ho8; have := ar.ho9; have := ar.ho10; omega)
      (by have := ar.ho1; have := ar.ho2; have := ar.ho3; have := ar.ho4; have := ar.ho5; have := ar.ho6; have := ar.ho7; have := ar.ho8; have := ar.ho9; have := ar.ho10; omega)
      (by have := ar.ho2; have := ar.ho3; have := ar.ho4; have := ar.ho5; have := ar.ho6; have := ar.ho7; have := ar.ho8; have := ar.ho9; have := ar.ho10; omega)
      hZ_sp ar.ho10
      (fun a ha1 ha2 => by
        have := ar.hin_QR; have := ar.hin_QP; have := ar.hin_RB; have := ar.hin_RI; have := ar.hin_RD
        have := ar.hin_PB; have := ar.hin_PR; have := ar.hin_PP
        have := ar.ho1; have := ar.ho2; have := ar.ho3; have := ar.ho4; have := ar.ho5
        have := ar.ho6; have := ar.ho7; have := ar.ho8; have := ar.ho9; have := ar.ho10
        have h2L : 2 * (2 * 2 ^ w) - 1 = 4 * 2 ^ w - 1 := by omega
        have hlenZ : x.lenZ = (incMixDims s.1 s.2).BC ^ t * (incMixDims s.1 s.2).AC ^ t *
            (incMixDims s.1 s.2).ACU ^ t * (incMixDims s.1 s.2).CU ^ t * (4 * 2 ^ w - 1) := by
          simp [IncProdInst.lenZ, IncProdInst.nBC, IncProdInst.nAC, IncProdInst.nACU, IncProdInst.nCU, x, srCyclicMenuIncInstMasked, h2L]
        omega)
      hwb_ans)
  refine Ends.callLast mExt ?_
    (by simp [frame, Expr.Safe, Expr.val, x, srCyclicMenuIncInstMasked, IncProdInst.nAC, IncProdInst.nACU, IncProdInst.nCU, Q])
    (by omega) (by rw [hpack_cost]; simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; dsimp only [d, x]; omega)
  rintro rE μ3 ⟨hrE, hRAW3, hpres3⟩
  refine ⟨by simpa using hrE, hRAW3, fun a ha => ?_⟩
  dsimp only
  have := ar.ho1; have := ar.ho2; have := ar.ho3; have := ar.ho4; have := ar.ho5
  have := ar.ho6; have := ar.ho7; have := ar.ho8; have := ar.ho9
  rw [hpres3 a (Or.inl (by omega)), hlt2 a ha]

/-- **`sr2lcmD_callSub` proved.** The pack is `srPackCyclicMenuBody` with its four helpers at
`iH, iH + 1, iH + 2, iH + 3`. -/
theorem sr2lcmD_callSub_done : stub_pi% @sr2lcmD_callSub.stmt := by
  refine ⟨fun iH => srPackCyclicMenuBody iH (iH + 1) (iH + 2) (iH + 3),
    [srDivModTabBody, srCopyArrBody, srPackCyclicXBody, srPackCyclicYBody], ?_⟩
  intro lim P_IP R dp iPack iIP iExtract iH T_IP need_IP hIP nB numI nJ w nP nBin nRow nMid nR
    nQueries Bd s t Φ_block inst μ csr inst' hT' hL_val pool pointBin pointFullRow pointPhase
    leftMiddle decodeMid readBlock readI readD qRead qPool donors hnd hen hL' ar hLV hLO hTe hPack
    hHelp hExtract hdp hsw hw4 hQ4 hBd1 hBdw hdpos hnI hnBin hnMid hnRow hsplit hlenΦ hbinΦ hPOOL
    hPB hPR hPP hLM hDON hDEC hQR hQP hRB hRI hRD hPHI hCU hABU hbdX hwb hneed
  have h0 := hHelp 0 (by simp); have h1 := hHelp 1 (by simp)
  have h2 := hHelp 2 (by simp); have h3 := hHelp 3 (by simp)
  simp only [add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
  exact sr2lcsCall_ends_pres_masked hIP s t Φ_block inst' (fun _ _ => true) csr hL_val pool
    pointBin pointFullRow pointPhase leftMiddle decodeMid readBlock readI readD qRead qPool donors
    hnd hen hL' ar hLV hLO
    (fun i j => by rw [← hTe, csr.hT i j, hT']; simp)
    hPack hExtract h0 h1 h2 h3 hdp hsw hw4 hQ4 hBd1 hBdw hdpos hnI hnBin hnMid hnRow hsplit hlenΦ
    hbinΦ hPOOL hPB hPR hPP hLM hDON hDEC hQR hQP hRB hRI hRD hPHI hCU hABU hbdX hwb hneed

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
# S1a: one round of the band loop (`ModSr2StepNodeIter`)
-/

namespace APSPResearch.Modular.SharedRows

open Light

section iter

/-- Step-count side goals of the loop round. -/
macro "sr2nl_time" : tactic =>
  `(tactic| (simp only [Expr.cost, Cond.cost, List.map_cons, List.map_nil, List.map_append,
    List.sum_cons, List.sum_nil, List.sum_append, sr2nl_esArgs_cost]; omega))

variable {lim : Limits} {P : Program} {dp iB iBand CB m : ℕ} {numR numI numJ w s : ℕ}
  {inst : SrListInst numR numI numJ w} {mask : Fin numI → Fin numJ → Bool} {μ0 : ℕ → ℤ}
  {csr0 : SrListCsr inst μ0} {N Kd0 EY_MASK H SOLS_OUT Bb : ℕ} {es : List ℕ}
  {stepsB : ℕ → ℕ → ℕ}

/-- Steps of round `j`. -/
def sr2nlB (CB m numR numI numJ eTot lTot : ℕ) (stepsB : ℕ → ℕ → ℕ) (reads hi : ℕ) : ℕ :=
  CB * (numI * numJ + numR * numJ + eTot + lTot + numR + 1) + stepsB reads hi + m + 80

lemma sr2nl_args_get {N numR numI numJ w s EY_MASK H Kd0 SOLS_OUT Bb SCRB : ℕ} {es : List ℕ}
    {numR' numI' numJ' w' : ℕ} {inst' : SrListInst numR' numI' numJ' w'} {μ' : ℕ → ℤ}
    (csr : SrListCsr inst' μ') :
    let A := sr2nlArgs N numR numI numJ w s (sr2stCsrArgs csr) EY_MASK H Kd0 SOLS_OUT Bb SCRB es
    A.getD 0 0 = N ∧ A.getD 1 0 = numR ∧ A.getD 2 0 = numI ∧ A.getD 3 0 = numJ ∧
    A.getD 4 0 = ((2 ^ w : ℕ) : ℤ) ∧ A.getD 5 0 = ((2 ^ (w + s) : ℕ) : ℤ) ∧
    A.getD 6 0 = ((2 ^ s : ℕ) : ℤ) ∧ A.getD 7 0 = csr.T_TAB ∧ A.getD 8 0 = csr.E_OFF ∧
    A.getD 9 0 = csr.E_I ∧ A.getD 10 0 = csr.E_D ∧ A.getD 11 0 = csr.L_OFF ∧
    A.getD 12 0 = csr.L_VAL ∧ A.getD 13 0 = EY_MASK ∧ A.getD 14 0 = H ∧ A.getD 15 0 = Kd0 ∧
    A.getD 16 0 = SOLS_OUT ∧ A.getD 17 0 = Bb ∧ A.getD 18 0 = SCRB ∧
    ∀ q, A.getD (19 + q) 0 = (es.map (fun e : ℕ => (e : ℤ))).getD q 0 := by
  intro A
  simp only [A, sr2nlArgs, sr2stCsrArgs, List.cons_append, List.nil_append, List.getD_cons_succ,
    List.getD_cons_zero, true_and]
  intro q
  rw [show 19 + q = q + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
    by omega]
  simp only [List.getD_cons_succ]

lemma sr2nl_csrArgs_eq {numR numI numJ w' : ℕ} {inst' : SrListInst numR numI numJ w'}
    {μ : ℕ → ℤ} (csr : SrListCsr inst' μ) {adr : List ℕ}
    (h : [csr.T_TAB, csr.E_OFF, csr.E_I, csr.E_D, csr.L_OFF, csr.L_VAL] = adr) :
    sr2stCsrArgs csr = adr.map (fun a : ℕ => (a : ℤ)) := by
  subst h; rfl

lemma sr2nl_hist_lt {numR numI Q v i d : ℕ} (hv : v < numR) (hi : i < numI) (hd : d < Q) :
    (v * numI + i) * Q + d < numR * numI * Q := by
  have h1 := sr2ma_cell_lt hv hi
  have : (v * numI + i + 1) * Q ≤ numR * numI * Q := Nat.mul_le_mul_right Q h1
  rw [Nat.succ_mul] at this; omega

lemma sr2nl_vars_safe {lim : Limits} {σ : State} (l : List ℕ) :
    ∀ e ∈ l.map (fun x => v x), e.Safe lim σ := by
  intro e he
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp he
  trivial


set_option maxHeartbeats 4000000 in
/-- **One round of the band loop.** -/
theorem sr2nl_iter_ends
    (Hy : Sr2nlHyp lim P dp iB iBand CB m s inst mask μ0 csr0 N Kd0 EY_MASK H SOLS_OUT Bb es
      stepsB)
    {j : ℕ} (hj : j < sr2nlN Kd0 numJ) {σ : State}
    (hI : sr2nlInv m s inst mask csr0 N Kd0 EY_MASK H SOLS_OUT Bb es j σ) :
    Ends lim P dp (sr2nlIter iB iBand m) σ
      (sr2nlB CB m numR numI numJ (csr0.eOff numR) (csr0.lOff (numR * numJ)) stepsB
        (sr2nbReads inst mask (sr2nlLo Kd0 j) (sr2nlHi Kd0 j)) (sr2nlHi Kd0 j))
      (sr2nlInv m s inst mask csr0 N Kd0 EY_MASK H SOLS_OUT Bb es (j + 1)) := by
  obtain ⟨loc, μ⟩ := σ
  obtain ⟨Lacc, L, hBel, hSeg, hfr⟩ := hI
  have hn := sr2nlN_spec (numJ := numJ) Hy.hK
  have hmin : min j (sr2nlN Kd0 numJ - 1) = j := by omega
  rw [hmin] at L
  simp only [hj, ite_true] at L
  have hs := Hy.hs
  have hsw := Hy.sw
  have hsp := Hy.space
  have hout := Hy.outB
  have hIlen : Lacc.length ≤ (srListSolsMasked inst mask).card := sr2nbBelow_length_le inst mask hBel
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18,
    ges⟩ := sr2nl_args_get (N := N) (numR := numR) (numI := numI) (numJ := numJ) (w := w) (s := s)
      (EY_MASK := EY_MASK) (H := H) (Kd0 := Kd0) (SOLS_OUT := SOLS_OUT) (Bb := Bb)
      (SCRB := Bb + sr2nbSize numR numI numJ (csr0.eOff numR) (csr0.lOff (numR * numJ)))
      (es := es) csr0
  have x0 : loc 0 = N := by rw [L.args 0 (by omega), g0]
  have x1 : loc 1 = numR := by rw [L.args 1 (by omega), g1]
  have x2 : loc 2 = numI := by rw [L.args 2 (by omega), g2]
  have x3 : loc 3 = numJ := by rw [L.args 3 (by omega), g3]
  have x4 : loc 4 = ((2 ^ w : ℕ) : ℤ) := by rw [L.args 4 (by omega), g4]
  have x5 : loc 5 = ((2 ^ (w + s) : ℕ) : ℤ) := by rw [L.args 5 (by omega), g5]
  have x6 : loc 6 = ((2 ^ s : ℕ) : ℤ) := by rw [L.args 6 (by omega), g6]
  have x7 : loc 7 = csr0.T_TAB := by rw [L.args 7 (by omega), g7]
  have x8 : loc 8 = csr0.E_OFF := by rw [L.args 8 (by omega), g8]
  have x9 : loc 9 = csr0.E_I := by rw [L.args 9 (by omega), g9]
  have x10 : loc 10 = csr0.E_D := by rw [L.args 10 (by omega), g10]
  have x11 : loc 11 = csr0.L_OFF := by rw [L.args 11 (by omega), g11]
  have x12 : loc 12 = csr0.L_VAL := by rw [L.args 12 (by omega), g12]
  have x13 : loc 13 = EY_MASK := by rw [L.args 13 (by omega), g13]
  have x14 : loc 14 = H := by rw [L.args 14 (by omega), g14]
  have x16 : loc 16 = SOLS_OUT := by rw [L.args 16 (by omega), g16]
  have x17 : loc 17 = Bb := by rw [L.args 17 (by omega), g17]
  have x18 : loc 18 = ((Bb + sr2nbSize numR numI numJ (csr0.eOff numR)
      (csr0.lOff (numR * numJ)) : ℕ) : ℤ) := by rw [L.args 18 (by omega), g18]
  have xes : ∀ q < m, loc (19 + q) = (es.map (fun e : ℕ => (e : ℤ))).getD q 0 := fun q hq => by
    rw [L.args (19 + q) (by omega), ges]
  have xc := L.cnt
  have xlo := L.lo
  have xhi := L.hi
  have xdn := L.dn
  -- the inputs are unchanged at `μ`
  have hμ0 : ∀ a, (sr2stIn csr0 a ∨ (EY_MASK ≤ a ∧ a < EY_MASK + numI * numJ) ∨
      (H ≤ a ∧ a < H + numR * numI * 2 ^ w + numR * numI * 2 ^ (w + s))) → μ a = μ0 a :=
    fun a ha => by
      obtain ⟨h1, h2⟩ := Hy.inB a ha
      exact hfr a h1 (h2.imp_right fun h => le_trans (by omega) h)
  let csr : SrListCsr inst μ := sr2nlCsrMove csr0 fun a ha => hμ0 a (Or.inl ha)
  have hmask' : ∀ (i : Fin numI) (j : Fin numJ),
      μ (EY_MASK + i.val * numJ + j.val) = if mask i j then 1 else 0 := fun i j => by
    rw [hμ0 _ (Or.inr (Or.inl ⟨by omega, by have := sr2ma_cell_lt i.isLt j.isLt; omega⟩))]
    exact Hy.hmask i j
  have hhist' : ∀ (v' : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)),
      μ (H + (v'.val * numI + i.val) * 2 ^ w + d.val) = (srReqDegHist inst mask v' i d : ℤ) :=
    fun v' i d => by
      rw [hμ0 _ (Or.inr (Or.inr ⟨by omega, by
        have := sr2nl_hist_lt v'.isLt i.isLt (ZMod.val_lt d); omega⟩))]
      exact Hy.hhist v' i d
  have hlohi : sr2nlLo Kd0 j ≤ sr2nlHi Kd0 j + 1 := sr2nl_lo_le_hi Kd0 j Hy.hK
  have hhiw := Hy.hiw j hj
  unfold sr2nlIter sr2nlB
  refine Ends.callThen (Hy.bld j hj μ csr rfl rfl (fun a ha => ha) hmask' hhist') ?_
    ⟨sr2nl_vars_safe [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19 + m + 1, 19 + m + 2, 17], ?_⟩
    Hy.depth ?_
  rotate_left
  · simp only [List.map_cons, List.map_nil, Expr.val, x1, x2, x3, x4, x6, x7, x8, x9, x10, x11,
      x12, x13, x14, x17, xlo, xhi, sr2stCsrArgs, csr, sr2nlCsrMove, List.cons_append,
      List.nil_append]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega
  intro r μ1 hpost
  obtain ⟨csr', haddr, he', hl', hlr, hfr1⟩ := hpost
  have L1 := L.upd4 r
  set c := 19 + m with hc
  have hcard := sr2nb_acc_card_le hs inst mask hlohi hBel
  have hOUT : SOLS_OUT + 5 * Lacc.length + 5 * (srListSols (sr2nlBand s inst mask Kd0 j)).card
      ≤ Bb := by
    have : 5 * (Lacc.length + (srListSols (sr2nlBand s inst mask Kd0 j)).card) ≤
        5 * (srListSolsMasked inst mask).card := Nat.mul_le_mul_left 5 hcard
    omega
  have hBw : ((Bb : ℕ) : ℤ) ≤ lim.word := by
    have : (Bb : ℤ) ≤ lim.space := by exact_mod_cast le_trans (Nat.le_add_right _ _) hsp
    omega
  have gOUT : SrGives lim ⟨Function.update loc (c + 4) r, μ1⟩ (v 16 +' k 5 *' v c)
      ((SOLS_OUT + 5 * Lacc.length : ℕ) : ℤ) :=
    sr_gv_addN (sr_gv_var (L1.args 16 (by omega) ▸ g16))
      (sr_gv_mulN (sr_gv_const Hy.w5) (sr_gv_var L1.cnt) (by push_cast at hBw ⊢; omega))
      (by push_cast at hBw ⊢; omega)
  have hHBw : (((H + numR * numI * 2 ^ w : ℕ)) : ℤ) ≤ lim.word := by
    have := Hy.hHB
    have : ((H + numR * numI * 2 ^ w : ℕ) : ℤ) ≤ lim.space := by
      exact_mod_cast le_trans (by omega) (le_trans (Nat.le_add_right Bb _) hsp)
    omega
  have hRI : numR * numI ≤ numR * numI * 2 ^ w := Nat.le_mul_of_pos_right _ (by positivity)
  have gHB : SrGives lim ⟨Function.update loc (c + 4) r, μ1⟩ (v 14 +' v 1 *' v 2 *' v 4)
      ((H + numR * numI * 2 ^ w : ℕ) : ℤ) :=
    sr_gv_addN (sr_gv_var (L1.args 14 (by omega) ▸ g14))
      (sr_gv_mulN (sr_gv_mulN (sr_gv_var (L1.args 1 (by omega) ▸ g1))
        (sr_gv_var (L1.args 2 (by omega) ▸ g2)) (by push_cast at hHBw ⊢; nlinarith))
        (sr_gv_var (L1.args 4 (by omega) ▸ g4)) (by push_cast at hHBw ⊢; nlinarith)) hHBw
  have hargs1 : ∀ e ∈ ([v 0, v 1, v 2, v 3, v 5, v (c + 5), v (c + 6), v (c + 7), v (c + 8),
      v (c + 9), v (c + 10), v (c + 2), v 14 +' v 1 *' v 2 *' v 4, v 16 +' k 5 *' v c, v 18] ++
        sr2nlEsArgs m),
      e.Safe lim ⟨Function.update loc (c + 4) r, μ1⟩ := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl
      all_goals first | trivial | exact gOUT.1 | exact gHB.1
    · exact sr2nl_esArgs_safe m e he
  have hadr : sr2stCsrArgs csr' = (sr2nbAddr numR numI numJ (csr0.eOff numR) Bb).map
      (fun a : ℕ => (a : ℤ)) := sr2nl_csrArgs_eq csr' haddr
  have hOUT2 : SOLS_OUT + 5 * Lacc.length + 5 * (srListSols (sr2nlBand s inst mask Kd0 j)).card
      ≤ SOLS_OUT + 5 * (srListSolsMasked inst mask).card := by
    have : 5 * (Lacc.length + (srListSols (sr2nlBand s inst mask Kd0 j)).card) ≤
        5 * (srListSolsMasked inst mask).card := Nat.mul_le_mul_left 5 hcard
    omega
  have hHBc : ∀ (v' : Fin numR) (i : Fin numI) (x : ZMod (2 ^ (w + s))),
      μ1 (H + numR * numI * 2 ^ w + (v'.val * numI + i.val) * 2 ^ (w + s) + x.val) =
        μ0 (H + numR * numI * 2 ^ w + (v'.val * numI + i.val) * 2 ^ (w + s) + x.val) := by
    intro v' i x
    have hlt := sr2nl_hist_lt v'.isLt i.isLt (ZMod.val_lt x)
    have hin := Hy.inB (H + numR * numI * 2 ^ w + (v'.val * numI + i.val) * 2 ^ (w + s) + x.val)
      (Or.inr (Or.inr ⟨by omega, by omega⟩))
    rw [hfr1 _ (Or.inl hin.1)]
    exact hμ0 _ (Or.inr (Or.inr ⟨by omega, by omega⟩))
  have hbdeg1 : ∀ (v' : Fin numR) (i : Fin numI) (x : ZMod (2 ^ (w + s))),
      (sr2stDeg (sr2nlBand s inst mask Kd0 j) v' i x : ℤ) ≤
        μ1 (H + numR * numI * 2 ^ w + (v'.val * numI + i.val) * 2 ^ (w + s) + x.val) :=
    fun v' i x => by rw [hHBc]; exact Hy.hbdeg v' i x
  have hbsum1 : ∀ (v' : Fin numR) (i : Fin numI),
      ∑ x : ZMod (2 ^ (w + s)),
        μ1 (H + numR * numI * 2 ^ w + (v'.val * numI + i.val) * 2 ^ (w + s) + x.val) ≤
        ((sr2nlBand s inst mask Kd0 j).capB : ℤ) := fun v' i => by
    simp only [hHBc]
    have := Hy.hbsum v' i
    simpa [sr2nlBand, sr2maInst, sr2nbInst] using this
  refine Ends.callThen (Hy.band j hj μ1 csr' (SOLS_OUT + 5 * Lacc.length) haddr hlr he' hl' hOUT
    (by omega) hOUT2 hbdeg1 hbsum1)
    ?_ ⟨hargs1, ?_⟩ Hy.depth ?_
  rotate_left
  · rw [List.map_append, sr2nl_esArgs_val Hy.hm fun q hq =>
      (L1.args (19 + q) (by omega)).trans (ges q)]
    rw [hadr]
    have a5 := L1.adr 0 (by omega); have a6 := L1.adr 1 (by omega)
    have a7 := L1.adr 2 (by omega); have a8 := L1.adr 3 (by omega)
    have a9 := L1.adr 4 (by omega); have a10 := L1.adr 5 (by omega)
    simp only [sr2nbAddr, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at a5 a6 a7 a8 a9 a10
    simp only [List.map_cons, List.map_nil, Expr.val, L1.args 0 (by omega), L1.args 1 (by omega),
      L1.args 2 (by omega), L1.args 3 (by omega), L1.args 5 (by omega), L1.args 18 (by omega),
      g0, g1, g2, g3, g5, g18, L1.hi, sr2nbAddr, List.cons_append, List.nil_append,
      List.append_assoc]
    rw [show c + 5 + 0 = c + 5 by omega] at a5
    rw [a5, show c + 6 = c + 5 + 1 by omega, a6, show c + 7 = c + 5 + 2 by omega, a7,
      show c + 8 = c + 5 + 3 by omega, a8, show c + 9 = c + 5 + 4 by omega, a9,
      show c + 10 = c + 5 + 5 by omega, a10]
    have := gOUT.2
    have hb := gHB.2
    simp only [Expr.val] at this
    simp only [Expr.val, L1.args 1 (by omega), L1.args 2 (by omega), g1, g2] at hb
    rw [this, hb]
  · rw [List.map_append, List.sum_append, sr2nl_esArgs_cost]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
    rw [sr2nb_reads_adapt inst mask _ _ csr'] at *
    omega
  intro r2 μ2 hpost2
  obtain ⟨outList, hnd, hfs, hr2, hseg2, hfr2⟩ := hpost2
  have L2 := L1.upd4 r2
  have hcov2 : ∀ u, u ∈ outList ↔ u ∈ srListSols (sr2nlBand s inst mask Kd0 j) := by
    intro u; rw [← List.mem_toFinset, hfs, sr2nl_masked_all]
  have hBel' := sr2nbBelow_append hs inst mask hlohi hBel hnd hcov2
  have hlen2 : outList.length = (srListSols (sr2nlBand s inst mask Kd0 j)).card := by
    rw [← List.toFinset_card_of_nodup hnd, hfs, sr2nl_masked_all]
  -- memory facts
  have hfrA : ∀ a < Bb, (a < SOLS_OUT ∨ SOLS_OUT + 5 * (Lacc.length + outList.length) ≤ a) →
      μ2 a = μ0 a := by
    intro a ha hor
    have hsc : a < Bb + sr2nbSize numR numI numJ (csr0.eOff numR) (csr0.lOff (numR * numJ)) := by
      omega
    rw [hfr2 a hsc (by omega), hfr1 a (Or.inl ha)]
    exact hfr a ha (by omega)
  have hSeg' : Seg μ2 SOLS_OUT ((Lacc ++ outList).flatMap srSolWords) := by
    rw [List.flatMap_append]
    refine sr2nl_seg_append ?_ ?_
    · refine Seg.congr hSeg fun i hi => ?_
      rw [srSolWords_flatMap_length] at hi
      have h1 : SOLS_OUT + i < Bb := by omega
      rw [hfr2 _ (by omega) (Or.inl (by omega)), hfr1 _ (Or.inl h1)]
    · rw [srSolWords_flatMap_length]; exact hseg2
  have hcntw : (((Lacc.length + outList.length : ℕ) : ℤ)) ≤ lim.word := by
    have := sr2nbBelow_length_le inst mask hBel'
    simp only [List.length_append] at this
    have : (Bb : ℤ) ≤ lim.space := by exact_mod_cast le_trans (Nat.le_add_right _ _) hsp
    push_cast at *; omega
  refine sr_setThen ((Lacc.length + outList.length : ℕ) : ℤ) ?_
    (sr_gv_addN (sr_gv_var L2.cnt) (sr_gv_var (by simp [hr2])) hcntw) (by sr2nl_time)
  have L3 := L2.updCnt (Lacc.length + outList.length)
  have hfin : ∀ (loc' : ℕ → ℤ), Sr2nlLoc
      (sr2nlArgs N numR numI numJ w s (sr2stCsrArgs csr0) EY_MASK H Kd0 SOLS_OUT Bb
        (Bb + sr2nbSize numR numI numJ (csr0.eOff numR) (csr0.lOff (numR * numJ))) es) (19 + m)
      (sr2nbAddr numR numI numJ (csr0.eOff numR) Bb) (Lacc ++ outList).length
      (sr2nlLo Kd0 (min (j + 1) (sr2nlN Kd0 numJ - 1)))
      (sr2nlHi Kd0 (min (j + 1) (sr2nlN Kd0 numJ - 1)))
      (if j + 1 < sr2nlN Kd0 numJ then 0 else 1) loc' →
      sr2nlInv m s inst mask csr0 N Kd0 EY_MASK H SOLS_OUT Bb es (j + 1) ⟨loc', μ2⟩ :=
    fun loc' hL => ⟨Lacc ++ outList, hL, hBel', hSeg', by
      intro a ha hor; simp only [List.length_append] at hor; exact hfrA a ha hor⟩
  refine Ends.iteLast (fun hlt => ?_) (fun hge => ?_) ⟨trivial, trivial⟩ (by sr2nl_time)
  · -- another band follows
    have hlt' : sr2nlHi Kd0 j < numJ := by
      simp only [Cond.Holds, Expr.val, Function.update_apply] at hlt
      have h2 := L3.hi; have h3 := L3.args 3 (by omega)
      simp only [Function.update_apply] at h2 h3
      rw [h2, h3, g3] at hlt; exact_mod_cast hlt
    have hj1 : j + 1 < sr2nlN Kd0 numJ := by
      by_contra hcon
      have : j = sr2nlN Kd0 numJ - 1 := by omega
      rw [this] at hlt'; omega
    have hmin1 : min (j + 1) (sr2nlN Kd0 numJ - 1) = j + 1 := by omega
    refine sr_setThen ((sr2nlHi Kd0 j + 1 : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var L3.hi) (sr_gv_const (by omega)) (by push_cast at hhiw ⊢; omega))
      (by sr2nl_time)
    have L4 := L3.updLo (sr2nlHi Kd0 j + 1)
    refine sr_set ((sr2nlHi Kd0 (j + 1) : ℕ) : ℤ) ?_
      (by
        have e2 : sr2nlHi Kd0 (j + 1) = sr2nlHi Kd0 j + sr2nlHi Kd0 j := by
          simp only [sr2nlHi, pow_succ]; ring
        rw [e2]
        exact sr_gv_addN (sr_gv_var L4.hi) (sr_gv_var L4.hi) (by push_cast at hhiw ⊢; omega))
      (by sr2nl_time)
    have L5 := L4.updHi (sr2nlHi Kd0 (j + 1))
    refine hfin _ ?_
    rw [hmin1, if_pos hj1, List.length_append]
    simpa [sr2nlLo, if_pos hj] using L5
  · -- last band
    have hge' : numJ ≤ sr2nlHi Kd0 j := by
      simp only [Cond.Holds, Expr.val, Function.update_apply] at hge
      have h2 := L3.hi; have h3 := L3.args 3 (by omega)
      simp only [Function.update_apply] at h2 h3
      rw [h2, h3, g3] at hge; exact_mod_cast not_lt.mp hge
    have hjn : j = sr2nlN Kd0 numJ - 1 := by
      by_contra hcon
      have := hn.2.2 j (by omega); omega
    have hmin1 : min (j + 1) (sr2nlN Kd0 numJ - 1) = j := by omega
    refine sr_set ((1 : ℕ) : ℤ) ?_ (sr_gv_const (by omega)) (by sr2nl_time)
    have L4 := L3.updDn 1
    refine hfin _ ?_
    rw [hmin1, if_neg (by omega), List.length_append]
    exact L4


/-- Steps of the band loop procedure. -/
def sr2nlT (CB m numR numI numJ eTot lTot : ℕ) (stepsB : ℕ → ℕ → ℕ) (reads hi : ℕ → ℕ) (n : ℕ) :
    ℕ :=
  ∑ j ∈ Finset.range n, (3 + 1 + sr2nlB CB m numR numI numJ eTot lTot stepsB (reads j) (hi j)) + 80

theorem sr2nl_lo_last {Kd0 numJ : ℕ} (hK : 1 ≤ Kd0) : numJ < sr2nlLo Kd0 (sr2nlN Kd0 numJ) := by
  have hn := sr2nlN_spec (numJ := numJ) hK
  obtain ⟨n', hn'⟩ : ∃ n', sr2nlN Kd0 numJ = n' + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hn.1).symm⟩
  rw [hn'] at hn ⊢
  simp only [Nat.add_sub_cancel] at hn
  simp only [sr2nlLo]; omega

set_option maxHeartbeats 4000000 in
/-- **The band loop.** -/
theorem sr2nl_meets {iL : ℕ}
    (Hy : Sr2nlHyp lim P dp iB iBand CB m s inst mask μ0 csr0 N Kd0 EY_MASK H SOLS_OUT Bb es
      stepsB)
    (hp : P[iL]? = some (sr2nlBody iB iBand m)) :
    Meets lim P iL dp
      (sr2nlArgs N numR numI numJ w s (sr2stCsrArgs csr0) EY_MASK H Kd0 SOLS_OUT Bb
        (Bb + sr2nbSize numR numI numJ (csr0.eOff numR) (csr0.lOff (numR * numJ))) es) μ0
      (sr2nlT CB m numR numI numJ (csr0.eOff numR) (csr0.lOff (numR * numJ)) stepsB
        (fun j => sr2nbReads inst mask (sr2nlLo Kd0 j) (sr2nlHi Kd0 j)) (sr2nlHi Kd0)
        (sr2nlN Kd0 numJ))
      (fun res μ' => ∃ Lacc : List (SrSol numR numI numJ (w + s)),
        Sr2nbBelow inst mask (sr2nlLo Kd0 (sr2nlN Kd0 numJ)) Lacc ∧ res = Lacc.length ∧
        Seg μ' SOLS_OUT (Lacc.flatMap srSolWords) ∧
        ∀ a < Bb, (a < SOLS_OUT ∨ SOLS_OUT + 5 * Lacc.length ≤ a) → μ' a = μ0 a) := by
  refine Meets.of_body hp ?_
  have hn := sr2nlN_spec (numJ := numJ) Hy.hK
  have hsw := Hy.sw
  have hsp := Hy.space
  set A := sr2nlArgs N numR numI numJ w s (sr2stCsrArgs csr0) EY_MASK H Kd0 SOLS_OUT Bb
    (Bb + sr2nbSize numR numI numJ (csr0.eOff numR) (csr0.lOff (numR * numJ))) es with hA
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18,
    ges⟩ := sr2nl_args_get (N := N) (numR := numR) (numI := numI) (numJ := numJ) (w := w) (s := s)
      (EY_MASK := EY_MASK) (H := H) (Kd0 := Kd0) (SOLS_OUT := SOLS_OUT) (Bb := Bb)
      (SCRB := Bb + sr2nbSize numR numI numJ (csr0.eOff numR) (csr0.lOff (numR * numJ)))
      (es := es) csr0
  rw [← hA] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 ges
  set eTot := csr0.eOff numR with heTot
  set lTot := csr0.lOff (numR * numJ) with hlTot
  have hEo : csr0.E_OFF + numR < Bb :=
    (Hy.inB (csr0.E_OFF + numR) (Or.inl (Or.inr (Or.inl ⟨by omega, by omega⟩)))).1
  have hBsp : Bb ≤ lim.space := le_trans (Nat.le_add_right Bb _) hsp
  have hspw : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx => by
    have : (x : ℤ) ≤ lim.space := by exact_mod_cast hx
    omega
  have hSZ : sr2nbSize numR numI numJ eTot lTot =
      numI * numJ + (numR + 1) + eTot + eTot + (numR * numJ + 1) + lTot := rfl
  have hfA : ∀ q, frame A q = A.getD q 0 := fun q => rfl
  have hsz : Bb + numI * numJ + numR + 1 + eTot + eTot + numR * numJ + 1 ≤ lim.space := by
    have := hsp; rw [hSZ] at this; omega
  have hw : ∀ x : ℕ, x ≤ Bb + numI * numJ + numR + 1 + eTot + eTot + numR * numJ + 1 →
      ((x : ℕ) : ℤ) ≤ lim.word := fun x hx => hspw x (by omega)
  have hRJ : numR * numJ ≤ numR * numJ := le_rfl
  have hcc : (v (19 + m + 3) <' k 1).cost = 3 := rfl
  unfold sr2nlBody
  -- eTot
  refine sr_setThen (eTot : ℤ) ?_
    (sr_gv_load (sr_gv_addN (sr_gv_var ((hfA 8).trans g8)) (sr_gv_var ((hfA 1).trans g1))
      (hspw _ (by omega))) (by omega) (csr0.heOff_mem numR le_rfl))
    (by simp only [sr2nlT, Expr.cost]; omega)
  refine sr_setThen ((Bb : ℕ) : ℤ) ?_
    (sr_gv_var (by simp only [Function.update_apply, hfA]; split_ifs <;> first | omega | exact g17 | rfl)) (by simp only [sr2nlT, Expr.cost]; omega)
  refine sr_setThen ((Bb + numI * numJ : ℕ) : ℤ) ?_
    (sr_gv_addN (sr_gv_var (by simp only [Function.update_apply, hfA]; split_ifs <;> first | omega | exact g17 | rfl))
      (sr_gv_mulN (sr_gv_var (by simp only [Function.update_apply, hfA]; split_ifs <;> first | omega | exact g2 | rfl))
        (sr_gv_var (by simp only [Function.update_apply, hfA]; split_ifs <;> first | omega | exact g3 | rfl)) (hw _ (by omega)))
      (hw _ (by omega)))
    (by simp only [sr2nlT, Expr.cost]; omega)
  refine sr_setThen ((Bb + numI * numJ + numR + 1 : ℕ) : ℤ) ?_
    (sr_gv_addN (sr_gv_addN (sr_gv_var (by simp only [Function.update_apply]; split_ifs <;> first | omega | rfl))
        (sr_gv_var (by simp only [Function.update_apply, hfA]; split_ifs <;> first | omega | exact g1 | rfl)) (hw _ (by omega)))
      (sr_gv_const (hw 1 (by omega))) (hw _ (by omega)))
    (by simp only [sr2nlT, Expr.cost]; omega)
  refine sr_setThen ((Bb + numI * numJ + numR + 1 + eTot : ℕ) : ℤ) ?_
    (sr_gv_addN (sr_gv_var (by simp only [Function.update_apply]; split_ifs <;> first | omega | rfl))
        (sr_gv_var (by simp only [Function.update_apply]; split_ifs <;> first | omega | rfl)) (hw _ (by omega)))
    (by simp only [sr2nlT, Expr.cost]; omega)
  refine sr_setThen ((Bb + numI * numJ + numR + 1 + eTot + eTot : ℕ) : ℤ) ?_
    (sr_gv_addN (sr_gv_var (by simp only [Function.update_apply]; split_ifs <;> first | omega | rfl))
        (sr_gv_var (by simp only [Function.update_apply]; split_ifs <;> first | omega | rfl)) (hw _ (by omega)))
    (by simp only [sr2nlT, Expr.cost]; omega)
  refine sr_setThen ((Bb + numI * numJ + numR + 1 + eTot + eTot + numR * numJ + 1 : ℕ) : ℤ) ?_
    (sr_gv_addN (sr_gv_addN (sr_gv_var (by simp only [Function.update_apply]; split_ifs <;> first | omega | rfl))
        (sr_gv_mulN (sr_gv_var (by simp only [Function.update_apply, hfA]; split_ifs <;> first | omega | exact g1 | rfl))
          (sr_gv_var (by simp only [Function.update_apply, hfA]; split_ifs <;> first | omega | exact g3 | rfl)) (hw _ (by omega)))
        (hw _ (by omega)))
      (sr_gv_const (hw 1 (by omega))) (hw _ le_rfl))
    (by simp only [sr2nlT, Expr.cost]; omega)
  refine sr_setThen ((0 : ℕ) : ℤ) ?_ (sr_gv_const (hw 0 (by omega)))
    (by simp only [sr2nlT, Expr.cost]; omega)
  refine sr_setThen ((0 : ℕ) : ℤ) ?_ (sr_gv_const (hw 0 (by omega)))
    (by simp only [sr2nlT, Expr.cost]; omega)
  refine sr_setThen ((Kd0 : ℕ) : ℤ) ?_ (sr_gv_var (by simp only [Function.update_apply, hfA]; split_ifs <;> first | omega | exact g15 | rfl))
    (by simp only [sr2nlT, Expr.cost]; omega)
  refine sr_setThen ((0 : ℕ) : ℤ) ?_ (sr_gv_const (hw 0 (by omega)))
    (by simp only [sr2nlT, Expr.cost]; omega)
  have hlo0 : sr2nlLo Kd0 0 = 0 := rfl
  have hhi0 : sr2nlHi Kd0 0 = Kd0 := by simp [sr2nlHi]
  refine Ends.seq _ 2 (Ends.while
    (sr2nlInv m s inst mask csr0 N Kd0 EY_MASK H SOLS_OUT Bb es) (sr2nlN Kd0 numJ)
    (fun j => sr2nlB CB m numR numI numJ eTot lTot stepsB
      (sr2nbReads inst mask (sr2nlLo Kd0 j) (sr2nlHi Kd0 j)) (sr2nlHi Kd0 j)) ?_ ?_ ?_) ?_
  · -- start
    refine ⟨[], ⟨fun q hq => ?_, ?_, ?_, ?_, ?_, fun q hq => ?_⟩, sr2nbBelow_nil inst mask,
      fun i hi => by simp at hi, fun a _ _ => rfl⟩
    · simp only [Function.update_apply, hfA]; split_ifs <;> first | omega | rfl
    · simp only [Function.update_apply]; split_ifs <;> first | omega | rfl
    · rw [show min 0 (sr2nlN Kd0 numJ - 1) = 0 by omega, hlo0]
      simp only [Function.update_apply]; split_ifs <;> first | omega | rfl
    · rw [show min 0 (sr2nlN Kd0 numJ - 1) = 0 by omega, hhi0]
      simp only [Function.update_apply]; split_ifs <;> first | omega | rfl
    · rw [if_pos (by omega)]
      simp only [Function.update_apply]; split_ifs <;> first | omega | rfl
    · interval_cases q <;>
        simp only [Function.update_apply, sr2nbAddr, List.getD_cons_zero, List.getD_cons_succ] <;>
        split_ifs <;> first | omega | (push_cast; ring)
  · intro j σ hj hI
    obtain ⟨Lacc, L, -⟩ := id hI
    have hdn := L.dn
    rw [if_pos hj] at hdn
    refine ⟨⟨trivial, (sr_gv_const (hw 1 (by omega))).1⟩, ?_,
      sr2nl_iter_ends Hy hj hI⟩
    simp only [Cond.Holds, Expr.val, hdn]; norm_num
  · intro σ hI
    obtain ⟨Lacc, L, hBel, hSeg, hfr⟩ := hI
    have hdn := L.dn
    rw [if_neg (lt_irrefl _)] at hdn
    refine ⟨⟨trivial, (sr_gv_const (hw 1 (by omega))).1⟩, ?_, ?_⟩
    · simp only [Cond.Holds, Expr.val, hdn]; norm_num
    · obtain ⟨loc, μ⟩ := σ
      refine sr_set ((Lacc.length : ℕ) : ℤ) ?_ (sr_gv_var L.cnt) (by simp [Expr.cost])
      exact ⟨Lacc, hBel, by simp, hSeg, hfr⟩
  · simp only [hcc, sr2nlT, Expr.cost]; omega

end iter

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
# S1a: the node entry procedure (`ModSr2StepNodeEntry`)

Program text of the `SrNodeRate2` entry and its arithmetic helpers.

Entry args (the `SrNodeRate2` layout): `0 N, 1 numR, 2 numI, 3 numJ, 4 Q = 2^w, 5 T_TAB, 6 E_OFF,
7 E_I, 8 E_D, 9 L_OFF, 10 L_VAL, 11 EY_MASK, 12 SOLS_OUT, 13 SCRATCH`, then `es` at `14 + q`.
Locals from `c = 14 + m`:

* `c+0` `ew` (dyadic `w` exponent), `c+1` `eB`, `c+2` `w` (`log2 Q`), `c+3` `w'`, `c+4` `h = 2^{w'-w}`,
  `c+5` `Q' = 2^{w'}`, `c+6` `d = eB - ew`, `c+7` `Kd0`, `c+8` loop counter, `c+9` `H`, `c+10` `Bb`,
  `c+11` `SCRB`, `c+12` `eTot`, `c+13` `lTot`, `c+14` call result scratch, `c+15` `cnt`,
  `c+16` `HB`.

Memory: the 7 spec words at `SCRATCH`, the histogram at `H = SCRATCH + 7` (`numR numI Q` cells),
the band degree table at `HB = H + numR numI Q` (`numR numI Q'` cells, then `numR Q` scratch),
the band CSR at `Bb = HB + numR numI Q' + numR Q` (`sr2nbSize` cells), and everything else (band
scratch, then the halving table of the output pass) from `SCRB = Bb + sz`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The forwarded parameters of the entry. -/
def sr2neEsArgs (m : ℕ) : List Expr := (List.range m).map fun q => v (14 + q)

/-- `log2` of a power of two at `c+2` (counter `c+8`, power in `c+14`). -/
def sr2neLog (c : ℕ) : Stmt :=
  .set (c + 2) (k 0) ;;
  .set (c + 14) (k 1) ;;
  .while (v (c + 14) <' v 4)
    (.set (c + 14) (v (c + 14) +' v (c + 14)) ;; .set (c + 2) (v (c + 2) +' k 1))

/-- `w' = max(w+1, ew)`, `h = 2^{w'-w}`, `Q' = Q h`. -/
def sr2neShift (c : ℕ) : Stmt :=
  .ite (v (c + 2) +' k 1 <' v c) (.set (c + 3) (v c)) (.set (c + 3) (v (c + 2) +' k 1)) ;;
  .set (c + 4) (k 1) ;;
  .set (c + 8) (v (c + 2)) ;;
  .while (v (c + 8) <' v (c + 3))
    (.set (c + 4) (v (c + 4) +' v (c + 4)) ;; .set (c + 8) (v (c + 8) +' k 1)) ;;
  .set (c + 5) (v 4 *' v (c + 4))

/-- `Kd0 = 2^{min(d, k*)}` with `d = eB - ew` (truncated) and `k*` the first `k` with
`numJ < 2^k`. -/
def sr2neKd (c : ℕ) : Stmt :=
  .ite (v c <' v (c + 1)) (.set (c + 6) (v (c + 1) -' v c)) (.set (c + 6) (k 0)) ;;
  .set (c + 7) (k 1) ;;
  .set (c + 8) (k 0) ;;
  .while (v (c + 8) <' v (c + 6))
    (.ite (v 3 <' v (c + 7)) (.set (c + 8) (v (c + 6)))
      (.set (c + 7) (v (c + 7) +' v (c + 7)) ;; .set (c + 8) (v (c + 8) +' k 1)))

/-- **Entry body.** `iS` spec, `iH` histogram, `iHB` band degree table, `iL` band loop,
`iD` output pass. -/
def sr2neBody (iS iH iHB iL iD m : ℕ) : Stmt :=
  .call iS ([v 0, v 13] ++ sr2neEsArgs m) (14 + m + 14) ;;
  .set (14 + m) (M (v 13 +' k 5)) ;;
  .set (14 + m + 1) (M (v 13 +' k 2)) ;;
  sr2neLog (14 + m) ;;
  sr2neShift (14 + m) ;;
  sr2neKd (14 + m) ;;
  .set (14 + m + 9) (v 13 +' k 7) ;;
  .call iH
    ([v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v (14 + m + 9)] ++
      sr2neEsArgs m) (14 + m + 14) ;;
  .set (14 + m + 16) (v (14 + m + 9) +' v 1 *' v 2 *' v 4) ;;
  .call iHB [v 1, v 2, v 3, v 4, v (14 + m + 4), v 5, v 6, v 7, v 8, v 9, v 10, v (14 + m + 9),
    v (14 + m + 16)] (14 + m + 14) ;;
  .set (14 + m + 10) (v (14 + m + 16) +' v 1 *' v 2 *' v (14 + m + 5) +' v 1 *' v 4) ;;
  .set (14 + m + 12) (M (v 6 +' v 1)) ;;
  .set (14 + m + 13) (M (v 9 +' v 1 *' v 3)) ;;
  .set (14 + m + 11)
    (v (14 + m + 10) +' v 2 *' v 3 +' v 1 +' k 1 +' v (14 + m + 12) +' v (14 + m + 12) +'
      v 1 *' v 3 +' k 1 +' v (14 + m + 13)) ;;
  .call iL
    ([v 0, v 1, v 2, v 3, v 4, v (14 + m + 5), v (14 + m + 4), v 5, v 6, v 7, v 8, v 9, v 10,
      v 11, v (14 + m + 9), v (14 + m + 7), v 12, v (14 + m + 10), v (14 + m + 11)] ++
      sr2neEsArgs m) (14 + m + 15) ;;
  .call iD [v 12, v (14 + m + 15), v (14 + m + 4), v 4, v (14 + m + 11)] (14 + m + 14) ;;
  .set 0 (v (14 + m + 15))

/-! ## Arithmetic helpers -/

/-- Locals frame: `loc'` agrees with `loc` off the listed slots. -/
def Sr2neFr (loc loc' : ℕ → ℤ) (xs : List ℕ) : Prop := ∀ q, q ∉ xs → loc' q = loc q

lemma sr2neFr_upd {loc loc' : ℕ → ℤ} {xs : List ℕ} {x : ℕ} {val : ℤ} (h : Sr2neFr loc loc' xs)
    (hx : x ∈ xs) : Sr2neFr loc (Function.update loc' x val) xs := fun q hq => by
  rw [Function.update_of_ne (by rintro rfl; exact hq hx)]; exact h q hq

set_option maxHeartbeats 1000000 in
/-- `log2` of `Q = 2^w`. -/
theorem sr2ne_log_ends {lim : Limits} {P : Program} {d c w : ℕ} {loc μ : ℕ → ℤ}
    (h4 : loc 4 = ((2 ^ w : ℕ) : ℤ)) (hc : 4 < c) (hw : ((2 ^ w : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d (sr2neLog c) ⟨loc, μ⟩ (12 * w + 8) fun σ =>
      σ.mem = μ ∧ σ.loc (c + 2) = w ∧ Sr2neFr loc σ.loc [c + 2, c + 14] := by
  have hw1 : (1 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.one_le_two_pow) hw
  have hww : (w : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (Nat.lt_two_pow_self).le) hw
  unfold sr2neLog
  refine sr_setThen ((0 : ℕ) : ℤ) ?_ (sr_gv_const (by omega)) (by simp [Expr.cost])
  refine sr_setThen ((1 : ℕ) : ℤ) ?_ (sr_gv_const (by omega)) (by simp [Expr.cost])
  let I : ℕ → State → Prop := fun i σ => σ.mem = μ ∧ σ.loc (c + 14) = ((2 ^ i : ℕ) : ℤ) ∧
    σ.loc (c + 2) = (i : ℤ) ∧ Sr2neFr loc σ.loc [c + 2, c + 14]
  refine (Ends.while (c := v (c + 14) <' v 4) I w (fun _ => 8) ?_ ?_ ?_).mono
    (by simp [Cond.cost, Expr.cost]; omega) fun _ h => h
  · refine ⟨rfl, by simp, by simp, ?_⟩
    exact sr2neFr_upd (sr2neFr_upd (fun _ _ => rfl) (by simp)) (by simp)
  · rintro i ⟨loc', μ'⟩ hi ⟨hm, hp, ht, hfr⟩
    simp only at hm hp ht hfr
    have h4' : loc' 4 = ((2 ^ w : ℕ) : ℤ) := by rw [hfr 4 (by simp; omega), h4]
    have hlt : 2 ^ i < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) hi
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, hp, h4']; exact_mod_cast hlt, ?_⟩
    have hle : 2 ^ (i + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hi
    refine sr_setThen ((2 ^ (i + 1) : ℕ) : ℤ) ?_ (by
      rw [pow_succ, mul_two]
      exact sr_gv_addN (sr_gv_var hp) (sr_gv_var hp) (by rw [← mul_two, ← pow_succ]; omega))
      (by simp [Expr.cost])
    refine sr_set ((i + 1 : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by
        rw [Function.update_of_ne (by omega)]; exact ht)) (sr_gv_const (by omega))
        (by have : i + 1 ≤ w := hi; push_cast; omega)) (by simp [Expr.cost])
    refine ⟨hm, by simp [Function.update_apply], by simp [Function.update_apply], ?_⟩
    exact sr2neFr_upd (sr2neFr_upd hfr (by simp)) (by simp)
  · rintro ⟨loc', μ'⟩ ⟨hm, hp, ht, hfr⟩
    simp only at hm hp ht hfr
    have h4' : loc' 4 = ((2 ^ w : ℕ) : ℤ) := by rw [hfr 4 (by simp; omega), h4]
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, hp, h4']; simp, hm, ht, hfr⟩

set_option maxHeartbeats 1000000 in
/-- `w' = max(w+1, ew)`, `h = 2^{w'-w}`, `Q' = 2^{w'}`. -/
theorem sr2ne_shift_ends {lim : Limits} {P : Program} {d c w ew : ℕ} {loc μ : ℕ → ℤ}
    (h4 : loc 4 = ((2 ^ w : ℕ) : ℤ)) (h0 : loc c = (ew : ℤ)) (h2 : loc (c + 2) = (w : ℤ))
    (hc : 4 < c) (hw : ((2 ^ max (w + 1) ew : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d (sr2neShift c) ⟨loc, μ⟩ (12 * (max (w + 1) ew - w) + 30) fun σ =>
      σ.mem = μ ∧ σ.loc (c + 3) = (max (w + 1) ew : ℕ) ∧
      σ.loc (c + 4) = ((2 ^ (max (w + 1) ew - w) : ℕ) : ℤ) ∧
      σ.loc (c + 5) = ((2 ^ max (w + 1) ew : ℕ) : ℤ) ∧
      Sr2neFr loc σ.loc [c + 3, c + 4, c + 5, c + 8] := by
  set w' := max (w + 1) ew with hw'
  have hww' : w + 1 ≤ w' := le_max_left _ _
  have hew : ew ≤ w' := le_max_right _ _
  have hlt' : w' < 2 ^ w' := Nat.lt_two_pow_self
  have hsm : ((w' + 1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hlt') hw
  unfold sr2neShift
  have hS : (Expr.op Op.add (v (c + 2)) (k 1)).Safe lim ⟨loc, μ⟩ := by
    refine ⟨trivial, (sr_gv_const (by omega)).1, ?_⟩
    simp only [Op.eval, Expr.val, h2]; rw [abs_of_nonneg (by positivity)]; push_cast at hsm ⊢
    omega
  refine Ends.seq 10 (12 * (w' - w) + 20)
    (Ends.mono (Q := fun σ => σ = ⟨Function.update loc (c + 3) (w' : ℤ), μ⟩)
    (Ends.ite 4 ⟨hS, trivial⟩ (fun hlt => ?_) (fun hge => ?_) (by simp [Cond.cost, Expr.cost]))
    le_rfl fun σ hσ => ?_) (by omega)
  · refine sr_set (w' : ℤ) rfl (sr_gv_var (by
      rw [h0]; simp only [Cond.Holds, Expr.val, Op.eval, h2, h0] at hlt; congr 1; omega))
      (by simp [Expr.cost])
  · refine sr_set ((w + 1 : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var h2) (sr_gv_const (by omega)) (by omega)) (by simp [Expr.cost])
    rw [show ((w + 1 : ℕ) : ℤ) = (w' : ℤ) by
      simp only [Cond.Holds, Expr.val, Op.eval, h2, h0] at hge; push_cast; omega]
  subst hσ
  have hfr0 : Sr2neFr loc (Function.update loc (c + 3) (w' : ℤ)) [c + 3, c + 4, c + 5, c + 8] :=
    sr2neFr_upd (fun _ _ => rfl) (by simp)
  refine sr_setThen ((1 : ℕ) : ℤ) ?_ (sr_gv_const (by omega)) (by simp [Expr.cost])
  refine sr_setThen (w : ℤ) ?_ (sr_gv_var (by simp [Function.update_apply, h2])) (by simp [Expr.cost])
  let I : ℕ → State → Prop := fun i σ => σ.mem = μ ∧ σ.loc (c + 3) = (w' : ℤ) ∧
    σ.loc (c + 4) = ((2 ^ i : ℕ) : ℤ) ∧ σ.loc (c + 8) = ((w + i : ℕ) : ℤ) ∧
    Sr2neFr loc σ.loc [c + 3, c + 4, c + 5, c + 8]
  have hpw : ∀ i ≤ w' - w, 2 ^ i ≤ 2 ^ w' := fun i hi => Nat.pow_le_pow_right (by norm_num) (by omega)
  refine Ends.seq (12 * (w' - w) + 4) 4 (Ends.mono (Ends.while (c := v (c + 8) <' v (c + 3)) I
    (w' - w) (fun _ => 8) ?_ ?_ (fun σ hI => ?_)) (by simp [Cond.cost, Expr.cost]; omega)
    fun σ h => h) (by simp only [Expr.cost]; omega)
  · refine ⟨rfl, by simp [Function.update_apply], by simp, by simp, ?_⟩
    exact sr2neFr_upd (sr2neFr_upd hfr0 (by simp)) (by simp)
  · rintro i ⟨loc', μ'⟩ hi ⟨hm, h3, hp, ht, hfr⟩
    simp only at hm h3 hp ht hfr
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h3, ht]; push_cast; omega, ?_⟩
    have hle := hpw (i + 1) (by omega)
    refine sr_setThen ((2 ^ (i + 1) : ℕ) : ℤ) ?_ (by
      rw [pow_succ, mul_two]
      exact sr_gv_addN (sr_gv_var hp) (sr_gv_var hp) (by
        rw [← mul_two, ← pow_succ]; push_cast at hw ⊢
        have : (2 : ℤ) ^ (i + 1) ≤ 2 ^ w' := by exact_mod_cast hle
        omega))
      (by simp [Expr.cost])
    refine sr_set ((w + (i + 1) : ℕ) : ℤ) ?_ (by
      rw [show w + (i + 1) = (w + i) + 1 by omega]
      exact sr_gv_addN (sr_gv_var (by rw [Function.update_of_ne (by omega)]; exact ht))
        (sr_gv_const (by omega)) (by push_cast at hsm ⊢; omega)) (by simp [Expr.cost])
    refine ⟨hm, by simp [Function.update_apply, h3], by simp [Function.update_apply],
      by simp [Function.update_apply], ?_⟩
    exact sr2neFr_upd (sr2neFr_upd hfr (by simp)) (by simp)
  · obtain ⟨loc', μ'⟩ := σ
    obtain ⟨hm, h3, hp, ht, hfr⟩ := hI
    simp only at hm h3 hp ht hfr
    have h4' : loc' 4 = ((2 ^ w : ℕ) : ℤ) := by rw [hfr 4 (by simp; omega), h4]
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h3, ht]; push_cast; omega, ?_⟩
    have hmul : 2 ^ w * 2 ^ (w' - w) = 2 ^ w' := by rw [← pow_add]; congr 1; omega
    refine sr_set ((2 ^ w * 2 ^ (w' - w) : ℕ) : ℤ) ?_
      (sr_gv_mulN (sr_gv_var h4') (sr_gv_var hp) (by rw [hmul]; exact hw)) (by simp [Expr.cost])
    rw [hmul]
    refine ⟨hm, by simp [Function.update_apply, h3], by simp [Function.update_apply, hp],
      by simp, ?_⟩
    exact sr2neFr_upd hfr (by simp)

lemma sr2ne_two_pow_size_le (n : ℕ) : 2 ^ Nat.size n ≤ 2 * n + 1 := by
  rcases h : Nat.size n with _ | k
  · simp
  · have : ¬ n < 2 ^ k := fun hk => by have := Nat.size_le.mpr hk; omega
    rw [pow_succ]; omega


/-- The base band width: `Kd0 = 2^{min(eB - ew, size numJ)}`. -/
def sr2neKd0 (ew eB numJ : ℕ) : ℕ := 2 ^ min (eB - ew) (Nat.size numJ)

set_option maxHeartbeats 2000000 in
/-- The capped doubling loop computing `Kd0`. -/
theorem sr2ne_kd_ends {lim : Limits} {P : Program} {d c ew eB numJ : ℕ} {loc μ : ℕ → ℤ}
    (h0 : loc c = (ew : ℤ)) (h1 : loc (c + 1) = (eB : ℤ)) (h3 : loc 3 = (numJ : ℤ))
    (hc : 3 < c) (hB : (eB : ℤ) ≤ lim.word) (hJ : ((2 * numJ + 1 : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d (sr2neKd c) ⟨loc, μ⟩ (16 * min (eB - ew) (Nat.size numJ) + 40) fun σ =>
      σ.mem = μ ∧ σ.loc (c + 6) = ((eB - ew : ℕ) : ℤ) ∧
      σ.loc (c + 7) = (sr2neKd0 ew eB numJ : ℤ) ∧ Sr2neFr loc σ.loc [c + 6, c + 7, c + 8] := by
  set D := eB - ew with hD
  set K := min D (Nat.size numJ) with hK
  have hKs : 2 ^ K ≤ 2 * numJ + 1 :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)) (sr2ne_two_pow_size_le numJ)
  have hDw : (D : ℤ) ≤ lim.word := by omega
  have hw1 : (1 : ℤ) ≤ lim.word := by push_cast at hJ; omega
  unfold sr2neKd
  refine Ends.seq 8 (16 * K + 32)
    (Ends.mono (Q := fun σ => σ = ⟨Function.update loc (c + 6) (D : ℤ), μ⟩)
    (Ends.ite 4 ⟨trivial, trivial⟩ (fun hlt => ?_) (fun hge => ?_) (by simp [Cond.cost, Expr.cost]))
    le_rfl fun σ hσ => ?_) (by omega)
  · simp only [Cond.Holds, Expr.val, h0, h1] at hlt
    exact sr_set (D : ℤ) rfl (sr_gv_subN (sr_gv_var h1) (sr_gv_var h0) (by omega) hDw)
      (by simp [Expr.cost])
  · simp only [Cond.Holds, Expr.val, h0, h1] at hge
    refine sr_set ((0 : ℕ) : ℤ) ?_ (sr_gv_const (by omega)) (by simp [Expr.cost])
    rw [show D = 0 by omega]
  subst hσ
  have hfr0 : Sr2neFr loc (Function.update loc (c + 6) (D : ℤ)) [c + 6, c + 7, c + 8] :=
    sr2neFr_upd (fun _ _ => rfl) (by simp)
  refine sr_setThen ((1 : ℕ) : ℤ) ?_ (sr_gv_const (by omega)) (by simp [Expr.cost])
  refine sr_setThen ((0 : ℕ) : ℤ) ?_ (sr_gv_const (by omega)) (by simp [Expr.cost])
  let n := K + if K < D then 1 else 0
  let I : ℕ → State → Prop := fun i σ => σ.mem = μ ∧ σ.loc (c + 6) = (D : ℤ) ∧
    σ.loc (c + 7) = ((2 ^ min i K : ℕ) : ℤ) ∧ σ.loc (c + 8) = ((if i ≤ K then i else D : ℕ) : ℤ) ∧
    Sr2neFr loc σ.loc [c + 6, c + 7, c + 8]
  have hKD : K ≤ D := min_le_left _ _
  have hKS : K ≤ Nat.size numJ := min_le_right _ _
  have hKor : K = D ∨ K = Nat.size numJ := by
    rcases le_total D (Nat.size numJ) with h | h
    · left; exact min_eq_left h
    · right; exact min_eq_right h
  have hncase : (K < D ∧ n = K + 1) ∨ (¬ K < D ∧ n = K) := by
    by_cases hh : K < D
    · left; exact ⟨hh, by simp only [n, if_pos hh]⟩
    · right; exact ⟨hh, by simp only [n, if_neg hh, Nat.add_zero]⟩
  have hn1 : n ≤ K + 1 := by omega
  have hnK : K ≤ n := by omega
  clear_value n
  refine Ends.mono (Ends.while (c := v (c + 8) <' v (c + 6)) I n (fun _ => 12) ?_ ?_ ?_)
    (by simp only [Cond.cost, Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
        omega) fun σ h => h
  · refine ⟨rfl, by simp [Function.update_apply], by simp [Function.update_apply],
      by simp [Function.update_apply], ?_⟩
    exact sr2neFr_upd (sr2neFr_upd hfr0 (by simp)) (by simp)
  · rintro i ⟨loc', μ'⟩ hi ⟨hm, h6, h7, h8, hfr⟩
    simp only at hm h6 h7 h8 hfr
    have h3' : loc' 3 = (numJ : ℤ) := by
      rw [hfr 3 (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; refine ⟨?_, ?_, ?_⟩ <;> omega), h3]
    have hin : i ≤ K := by omega
    rw [if_pos hin] at h8
    rw [min_eq_left hin] at h7
    have hiD : i < D := by omega
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h6, h8]; exact_mod_cast hiD, ?_⟩
    refine Ends.ite 8 ⟨trivial, trivial⟩ (fun hbig => ?_) (fun hsmall => ?_)
      (by simp [Cond.cost, Expr.cost])
    · -- `numJ < 2^i`: then `i = K = size numJ`, exit
      simp only [Cond.Holds, Expr.val, h3', h7] at hbig
      have hsz : Nat.size numJ ≤ i := Nat.size_le.mpr (by exact_mod_cast hbig)
      have hiK : i = K := by omega
      refine sr_set (D : ℤ) ?_ (sr_gv_var h6) (by simp [Expr.cost])
      refine ⟨hm, by simp [Function.update_apply, h6], ?_, ?_, sr2neFr_upd hfr (by simp)⟩
      · show Function.update loc' (c + 8) (D : ℤ) (c + 7) = _
        rw [Function.update_of_ne (by omega), h7, min_eq_right (by omega), hiK]
      · show Function.update loc' (c + 8) (D : ℤ) (c + 8) = _
        rw [Function.update_self, if_neg (by omega)]
    · simp only [Cond.Holds, Expr.val, h3', h7, not_lt] at hsmall
      have hsz : i < Nat.size numJ := by
        by_contra hc
        have := Nat.size_le.mp (not_lt.mp hc)
        have : (numJ : ℤ) < ((2 ^ i : ℕ) : ℤ) := by exact_mod_cast this
        omega
      have hiK : i < K := by rw [hK]; exact lt_min hiD hsz
      have hle : 2 ^ (i + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hiK
      refine sr_setThen ((2 ^ (i + 1) : ℕ) : ℤ) ?_ (by
        rw [pow_succ, mul_two]
        exact sr_gv_addN (sr_gv_var h7) (sr_gv_var h7) (by
          rw [← mul_two, ← pow_succ]; push_cast at hJ ⊢
          have : (2 : ℤ) ^ (i + 1) ≤ 2 ^ K := by exact_mod_cast hle
          have : (2 : ℤ) ^ K ≤ 2 * numJ + 1 := by exact_mod_cast hKs
          omega))
        (by simp [Expr.cost])
      refine sr_set ((i + 1 : ℕ) : ℤ) ?_
        (sr_gv_addN (sr_gv_var (by rw [Function.update_of_ne (by omega)]; exact h8))
          (sr_gv_const (by omega)) (by push_cast; omega)) (by simp [Expr.cost])
      refine ⟨hm, by simp [Function.update_apply, h6], ?_, ?_, ?_⟩
      · show Function.update (Function.update loc' (c + 7) _) (c + 8) _ (c + 7) = _
        rw [Function.update_of_ne (by omega), Function.update_self, min_eq_left (by omega)]
      · show Function.update (Function.update loc' (c + 7) _) (c + 8) _ (c + 8) = _
        rw [Function.update_self, if_pos (by omega)]
      · exact sr2neFr_upd (sr2neFr_upd hfr (by simp)) (by simp)
  · rintro ⟨loc', μ'⟩ ⟨hm, h6, h7, h8, hfr⟩
    simp only at hm h6 h7 h8 hfr
    rw [min_eq_right hnK] at h7
    refine ⟨⟨trivial, trivial⟩, ?_, hm, h6, by show loc' (c + 7) = _; rw [h7]; rfl, hfr⟩
    simp only [Cond.Holds, Expr.val, h6, h8, not_lt]
    split_ifs at h8 <;> push_cast at h8 ⊢ <;> omega

/-! ## Size facts -/

/-- **Size-eta.** If `log₂N · η ≥ 3`, one `η` of slack absorbs the factor `4` of `Sr2NodePre`. -/
theorem sr2ne_size_eta {N : ℕ} {r η : ℚ} (hr : 0 ≤ r) (hη : 0 ≤ η)
    (hL : 3 ≤ (Nat.log2 N : ℚ) * η) : 4 * srExpSizeExact N r ≤ srExpSizeExact N (r + η) := by
  unfold srExpSizeExact
  have h1 := srDyadicExpExact_le_mul (Nat.log2 N) hr
  have h2 := srDyadicExpExact_ge_sub (Nat.log2 N) (add_nonneg hr hη)
  have hL' : (3 : ℝ) ≤ (Nat.log2 N : ℝ) * (η : ℝ) := by exact_mod_cast hL
  have hk : srDyadicExpExact (Nat.log2 N) r + 2 ≤ srDyadicExpExact (Nat.log2 N) (r + η) := by
    have : ((srDyadicExpExact (Nat.log2 N) r + 2 : ℕ) : ℝ) ≤
        (srDyadicExpExact (Nat.log2 N) (r + η) : ℝ) := by
      push_cast at h2 ⊢; nlinarith
    exact_mod_cast this
  calc 4 * 2 ^ srDyadicExpExact (Nat.log2 N) r = 2 ^ (srDyadicExpExact (Nat.log2 N) r + 2) := by
        rw [pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hk

/-- **Tight order** of the adapted instance `w' = max(w+1, ew)`. -/
theorem sr2ne_tight {N w : ℕ} {wo : ℚ} (hw : 2 ^ w ≤ 16 * srExpSizeExact N wo) :
    Sr2TightOrd N wo (max (w + 1) (srDyadicExpExact (Nat.log2 N) wo)) := by
  unfold Sr2TightOrd srExpSizeExact at *
  set ew := srDyadicExpExact (Nat.log2 N) wo
  constructor
  · exact Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  · rcases le_total (w + 1) ew with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h, pow_succ]; omega

/-! ## Band sums -/

section bands

variable {numR numI numJ w : ℕ}

/-- The bands are disjoint: their masked solution counts sum to at most `I`. -/
theorem sr2ne_band_sum {s : ℕ} (hs : 1 ≤ s) (inst : SrListInst numR numI numJ w)
    (mask : Fin numI → Fin numJ → Bool) {Kd0 : ℕ} (hK : 1 ≤ Kd0) (n : ℕ) :
    ∑ j ∈ Finset.range n, (srListSolsMasked
        (sr2nbInst inst (srReqDegHist inst mask) (sr2nlLo Kd0 j) (sr2nlHi Kd0 j)) mask).card ≤
      (srListSolsMasked inst mask).card := by
  have claim : ∀ n, ∃ L : List (SrSol numR numI numJ (w + s)),
      Sr2nbBelow inst mask (sr2nlLo Kd0 n) L ∧ L.length = ∑ j ∈ Finset.range n, (srListSolsMasked
        (sr2nbInst inst (srReqDegHist inst mask) (sr2nlLo Kd0 j) (sr2nlHi Kd0 j)) mask).card := by
    intro n
    induction n with
    | zero => exact ⟨[], sr2nbBelow_nil inst mask, by simp⟩
    | succ j ih =>
      obtain ⟨L, hL, hlen⟩ := ih
      let L₂ := (srListSols (sr2nlBand s inst mask Kd0 j)).toList
      refine ⟨L ++ L₂, sr2nbBelow_append hs inst mask (sr2nl_lo_le_hi Kd0 j hK) hL
        (Finset.nodup_toList _) (fun u => Finset.mem_toList), ?_⟩
      rw [List.length_append, hlen, Finset.sum_range_succ, Finset.length_toList,
        sr2nb_band_card hs]
  obtain ⟨L, hL, hlen⟩ := claim n
  rw [← hlen]; exact sr2nbBelow_length_le inst mask hL

/-- **Band work.** `Σ_j reads_j · hi_j ≤ eTot · Kd0 + 2 I`. -/
theorem sr2ne_band_work {μ : ℕ → ℤ} (inst : SrListInst numR numI numJ w)
    (mask : Fin numI → Fin numJ → Bool) (csr : SrListCsr inst μ) {Kd0 : ℕ} (hK : 1 ≤ Kd0)
    (n : ℕ) :
    ∑ j ∈ Finset.range n, sr2nbReads inst mask (sr2nlLo Kd0 j) (sr2nlHi Kd0 j) * sr2nlHi Kd0 j ≤
      csr.eOff numR * Kd0 + 2 * (srListSolsMasked inst mask).card := by
  have hsum := sr2ne_band_sum (s := 1) le_rfl inst mask hK n
  set bc : ℕ → ℕ := fun j => (srListSolsMasked
    (sr2nbInst inst (srReqDegHist inst mask) (sr2nlLo Kd0 j) (sr2nlHi Kd0 j)) mask).card
  have hterm : ∀ j, sr2nbReads inst mask (sr2nlLo Kd0 j) (sr2nlHi Kd0 j) * sr2nlHi Kd0 j ≤
      (if j = 0 then csr.eOff numR * Kd0 else 0) + 2 * bc j := by
    intro j
    rcases j with _ | j
    · simp only [ite_true]
      have h1 := sr2nb_reads_le inst mask (sr2nlLo Kd0 0) (sr2nlHi Kd0 0) csr
      have : sr2nlHi Kd0 0 = Kd0 := by simp [sr2nlHi]
      rw [this] at h1 ⊢
      exact le_add_right (Nat.mul_le_mul_right Kd0 h1)
    · simp only [Nat.succ_ne_zero, ite_false, zero_add]
      have h1 := sr2nb_reads_mul_le inst mask (sr2nlLo Kd0 (j + 1)) (sr2nlHi Kd0 (j + 1))
      have h2 : sr2nlHi Kd0 (j + 1) ≤ 2 * sr2nlLo Kd0 (j + 1) := by
        simp only [sr2nlLo, sr2nlHi, pow_succ]; nlinarith
      calc _ ≤ sr2nbReads inst mask (sr2nlLo Kd0 (j + 1)) (sr2nlHi Kd0 (j + 1)) *
            (2 * sr2nlLo Kd0 (j + 1)) := Nat.mul_le_mul_left _ h2
        _ = 2 * (sr2nlLo Kd0 (j + 1) *
            sr2nbReads inst mask (sr2nlLo Kd0 (j + 1)) (sr2nlHi Kd0 (j + 1))) := by ring
        _ ≤ 2 * bc (j + 1) := Nat.mul_le_mul_left 2 h1
  calc _ ≤ ∑ j ∈ Finset.range n, ((if j = 0 then csr.eOff numR * Kd0 else 0) + 2 * bc j) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = ∑ j ∈ Finset.range n, (if j = 0 then csr.eOff numR * Kd0 else 0) +
        2 * ∑ j ∈ Finset.range n, bc j := by rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ csr.eOff numR * Kd0 + 2 * (srListSolsMasked inst mask).card := by
        gcongr
        · rw [Finset.sum_ite_eq']; split_ifs <;> simp
/-- The number of bands is at most `size numJ + 1`. -/
theorem sr2ne_nbands_le {Kd0 numJ : ℕ} (hK : 1 ≤ Kd0) : sr2nlN Kd0 numJ ≤ Nat.size numJ + 1 := by
  have hn := sr2nlN_spec (numJ := numJ) hK
  by_contra hc
  have h := hn.2.2 (sr2nlN Kd0 numJ - 2) (by omega)
  have h2 : 2 ^ (sr2nlN Kd0 numJ - 2) ≤ numJ := by
    have : 2 ^ (sr2nlN Kd0 numJ - 2) ≤ Kd0 * 2 ^ (sr2nlN Kd0 numJ - 2) :=
      Nat.le_mul_of_pos_left _ hK
    simp only [sr2nlHi] at h; omega
  have := Nat.lt_size.mpr h2
  omega

end bands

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
# S1a: the entry procedure as a `Meets` (`ModSr2StepNodeRun`)

`sr2ne_meets`: the entry body `sr2neBody` (spec call, `log`/`shift`/`Kd0`, histogram, band degree
table, band loop, output pass) meets `sr2fsPost`, given the callee specifications collected in
`Sr2neHyp` (stated at the memories the entry produces: the CSR moved along the frames).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Arguments -/

/-- The entry arguments (the `SrNodeRate2` layout). -/
def sr2neArgs (N numR numI numJ w : ℕ) (csrArgs : List ℤ) (EY_MASK SOLS_OUT SCRATCH : ℕ)
    (es : List ℕ) : List ℤ :=
  [(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ)] ++ csrArgs ++
    [(EY_MASK : ℤ), (SOLS_OUT : ℤ), (SCRATCH : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))

lemma sr2ne_args_get {N numR numI numJ w EY_MASK SOLS_OUT SCRATCH : ℕ} {es : List ℕ}
    {numR' numI' numJ' w' : ℕ} {inst' : SrListInst numR' numI' numJ' w'} {μ' : ℕ → ℤ}
    (csr : SrListCsr inst' μ') :
    let A := sr2neArgs N numR numI numJ w (sr2stCsrArgs csr) EY_MASK SOLS_OUT SCRATCH es
    A.getD 0 0 = N ∧ A.getD 1 0 = numR ∧ A.getD 2 0 = numI ∧ A.getD 3 0 = numJ ∧
    A.getD 4 0 = ((2 ^ w : ℕ) : ℤ) ∧ A.getD 5 0 = csr.T_TAB ∧ A.getD 6 0 = csr.E_OFF ∧
    A.getD 7 0 = csr.E_I ∧ A.getD 8 0 = csr.E_D ∧ A.getD 9 0 = csr.L_OFF ∧
    A.getD 10 0 = csr.L_VAL ∧ A.getD 11 0 = EY_MASK ∧ A.getD 12 0 = SOLS_OUT ∧
    A.getD 13 0 = SCRATCH ∧
    ∀ q, A.getD (14 + q) 0 = (es.map (fun e : ℕ => (e : ℤ))).getD q 0 := by
  intro A
  simp only [A, sr2neArgs, sr2stCsrArgs, List.cons_append, List.nil_append, List.getD_cons_succ,
    List.getD_cons_zero, true_and]
  intro q
  rw [show 14 + q = q + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  simp only [List.getD_cons_succ]

lemma sr2ne_esArgs_safe {lim : Limits} {σ : State} (m : ℕ) :
    ∀ e ∈ sr2neEsArgs m, e.Safe lim σ := by
  intro e he
  simp only [sr2neEsArgs, List.mem_map, List.mem_range] at he
  obtain ⟨q, -, rfl⟩ := he
  trivial

lemma sr2ne_esArgs_val {σ : State} {m : ℕ} {es : List ℕ} (hm : es.length = m)
    (h : ∀ q < m, σ.loc (14 + q) = (es.map (fun e : ℕ => (e : ℤ))).getD q 0) :
    (sr2neEsArgs m).map (·.val σ) = es.map (fun e : ℕ => (e : ℤ)) := by
  apply List.ext_getElem
  · simp [sr2neEsArgs, hm]
  · intro q h1 h2
    simp only [sr2neEsArgs, List.map_map, List.getElem_map, List.getElem_range,
      Function.comp_apply, Expr.val]
    have hq : q < m := by simpa [sr2neEsArgs] using h1
    rw [h q hq, List.getD_eq_getElem _ _ h2, List.getElem_map]

lemma sr2ne_esArgs_cost (m : ℕ) : ((sr2neEsArgs m).map Expr.cost).sum = m := by
  have : (Expr.cost ∘ fun q => v (14 + q)) = fun _ => 1 := by funext q; rfl
  simp [sr2neEsArgs, this]

lemma sr2ne_vars_safe {lim : Limits} {σ : State} (l : List ℕ) :
    ∀ e ∈ l.map (fun x => v x), e.Safe lim σ := by
  intro e he
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp he
  trivial

lemma sr2neFr_get {loc loc' : ℕ → ℤ} {xs : List ℕ} (h : Sr2neFr loc loc' xs) {q : ℕ}
    (hq : ∀ x ∈ xs, x ≠ q) : loc' q = loc q := h q fun hm => hq q hm rfl

/-! ## 2. Layout -/

/-- `HB = SCRATCH + 7 + numR numI 2^w`. -/
abbrev sr2neHB (SCRATCH numR numI w : ℕ) : ℕ := SCRATCH + 7 + numR * numI * 2 ^ w

/-- `Bb = HB + numR numI 2^{w+s} + numR 2^w`. -/
abbrev sr2neBb (SCRATCH numR numI w s : ℕ) : ℕ :=
  sr2neHB SCRATCH numR numI w + numR * numI * 2 ^ (w + s) + numR * 2 ^ w

/-! ## 3. Hypotheses -/

/-- What the entry needs from its callees and the caller, at the memories it produces. -/
structure Sr2neHyp (lim : Limits) (P : Program) (dp iS iH iHB iL iD iB iBand CB m : ℕ)
    (N : ℕ) (es : List ℕ) {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (mask : Fin numI → Fin numJ → Bool) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (EY_MASK SOLS_OUT SCRATCH : ℕ) (exps : List ℤ) (ew eB s Kd0 : ℕ)
    (Tsp Th Thb : ℕ) (stepsB : ℕ → ℕ → ℕ) : Prop where
  hpL : P[iL]? = some (sr2nlBody iB iBand m)
  hpD : P[iD]? = some sr2maDownBody
  hm : es.length = m
  hs : w + s = max (w + 1) ew
  hKd : Kd0 = sr2neKd0 ew eB numJ
  hmask : ∀ (i : Fin numI) (j : Fin numJ),
    μ (EY_MASK + i.val * numJ + j.val) = if mask i j then 1 else 0
  inS : ∀ a, (sr2stIn csr a ∨ (EY_MASK ≤ a ∧ a < EY_MASK + numI * numJ)) →
    a < SCRATCH ∧ (a < SOLS_OUT ∨ SOLS_OUT + 5 * (srListSolsMasked inst mask).card ≤ a)
  outS : SOLS_OUT + 5 * (srListSolsMasked inst mask).card ≤ SCRATCH
  hex5 : exps.getD 5 0 = ew
  hex2 : exps.getD 2 0 = eB
  hexl : 7 ≤ exps.length
  sw : (lim.space : ℤ) ≤ lim.word
  space : sr2neBb SCRATCH numR numI w s +
    sr2nbSize numR numI numJ (csr.eOff numR) (csr.lOff (numR * numJ)) + 2 ^ (w + s) ≤ lim.space
  wQ : ((2 ^ (w + s) + 5 : ℕ) : ℤ) ≤ lim.word
  weB : (eB : ℤ) ≤ lim.word
  wJ : ((2 * numJ + 1 : ℕ) : ℤ) ≤ lim.word
  w5 : (5 : ℤ) ≤ lim.word
  depth : dp + 1 < lim.depth
  spec : Meets lim P iS (dp + 1) ([(N : ℤ), (SCRATCH : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
    Tsp (fun _ μ' => Seg μ' SCRATCH exps ∧ ∀ a < SCRATCH, μ' a = μ a)
  hist : ∀ (μ1 : ℕ → ℤ) (h1 : ∀ a, sr2stIn csr a → μ1 a = μ a),
    (∀ (i : Fin numI) (j : Fin numJ),
      μ1 (EY_MASK + i.val * numJ + j.val) = if mask i j then 1 else 0) →
    Meets lim P iH (dp + 1)
      ([(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ)] ++
        sr2stCsrArgs (sr2nlCsrMove csr h1) ++ [(EY_MASK : ℤ), ((SCRATCH + 7 : ℕ) : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ))) μ1 Th
      (fun _ μ' =>
        (∀ (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)),
          μ' (SCRATCH + 7 + (v.val * numI + i.val) * 2 ^ w + d.val) =
            (srReqDegHist inst mask v i d : ℤ)) ∧
        ∀ a < SCRATCH + 7, μ' a = μ1 a)
  hband : ∀ (μ2 : ℕ → ℤ) (h2 : ∀ a, sr2stIn csr a → μ2 a = μ a),
    (∀ (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)),
      μ2 (SCRATCH + 7 + (v.val * numI + i.val) * 2 ^ w + d.val) =
        (srReqDegHist inst mask v i d : ℤ)) →
    Meets lim P iHB (dp + 1)
      ([(numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ), ((2 ^ s : ℕ) : ℤ)] ++
        sr2stCsrArgs (sr2nlCsrMove csr h2) ++
        [((SCRATCH + 7 : ℕ) : ℤ), ((sr2neHB SCRATCH numR numI w : ℕ) : ℤ)]) μ2 Thb
      (fun _ μ' =>
        (∀ (v : Fin numR) (i : Fin numI) (x : ZMod (2 ^ (w + s))),
          (sr2stDeg (sr2maInst inst mask s) v i x : ℤ) ≤
            μ' (sr2neHB SCRATCH numR numI w + (v.val * numI + i.val) * 2 ^ (w + s) + x.val)) ∧
        (∀ (v : Fin numR) (i : Fin numI),
          ∑ x : ZMod (2 ^ (w + s)),
            μ' (sr2neHB SCRATCH numR numI w + (v.val * numI + i.val) * 2 ^ (w + s) + x.val) ≤
            2 * (inst.capB : ℤ)) ∧
        ∀ a, (a < sr2neHB SCRATCH numR numI w ∨
          sr2neHB SCRATCH numR numI w + numR * numI * 2 ^ (w + s) + numR * 2 ^ w ≤ a) →
          μ' a = μ2 a)
  loop : ∀ (μ3 : ℕ → ℤ) (h3 : ∀ a, sr2stIn csr a → μ3 a = μ a),
    (∀ (i : Fin numI) (j : Fin numJ),
      μ3 (EY_MASK + i.val * numJ + j.val) = if mask i j then 1 else 0) →
    (∀ (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)),
      μ3 (SCRATCH + 7 + (v.val * numI + i.val) * 2 ^ w + d.val) =
        (srReqDegHist inst mask v i d : ℤ)) →
    (∀ (v : Fin numR) (i : Fin numI) (x : ZMod (2 ^ (w + s))),
      (sr2stDeg (sr2maInst inst mask s) v i x : ℤ) ≤
        μ3 (SCRATCH + 7 + numR * numI * 2 ^ w + (v.val * numI + i.val) * 2 ^ (w + s) + x.val)) →
    (∀ (v : Fin numR) (i : Fin numI),
      ∑ x : ZMod (2 ^ (w + s)),
        μ3 (SCRATCH + 7 + numR * numI * 2 ^ w + (v.val * numI + i.val) * 2 ^ (w + s) + x.val) ≤
        2 * (inst.capB : ℤ)) →
    Sr2nlHyp lim P (dp + 1) iB iBand CB m s inst mask μ3 (sr2nlCsrMove csr h3) N Kd0 EY_MASK
      (SCRATCH + 7) SOLS_OUT (sr2neBb SCRATCH numR numI w s) es stepsB

/-- Steps of the entry. -/
def sr2neT (m w s ew eB numJ Tsp Th Thb TL I : ℕ) : ℕ :=
  Tsp + Th + Thb + TL + sr2maDownSteps (2 ^ w) I + 12 * w + 12 * s +
    16 * min (eB - ew) (Nat.size numJ) + 3 * m + 300

/-! ## 4. The entry -/

section run

variable {lim : Limits} {P : Program} {dp iS iH iHB iL iD iB iBand CB m : ℕ} {N : ℕ}
  {es : List ℕ} {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
  {mask : Fin numI → Fin numJ → Bool} {μ : ℕ → ℤ} {csr : SrListCsr inst μ}
  {EY_MASK SOLS_OUT SCRATCH : ℕ} {exps : List ℤ} {ew eB s Kd0 Tsp Th Thb : ℕ}
  {stepsB : ℕ → ℕ → ℕ}

set_option maxHeartbeats 16000000 in
/-- **The entry procedure.** -/
theorem sr2ne_meets {iE : ℕ}
    (Hy : Sr2neHyp lim P dp iS iH iHB iL iD iB iBand CB m N es inst mask μ csr EY_MASK SOLS_OUT
      SCRATCH exps ew eB s Kd0 Tsp Th Thb stepsB)
    (hp : P[iE]? = some (sr2neBody iS iH iHB iL iD m)) :
    Meets lim P iE dp
      (sr2neArgs N numR numI numJ w (sr2stCsrArgs csr) EY_MASK SOLS_OUT SCRATCH es) μ
      (sr2neT m w s ew eB numJ Tsp Th Thb
        (sr2nlT CB m numR numI numJ (csr.eOff numR) (csr.lOff (numR * numJ)) stepsB
          (fun j => sr2nbReads inst mask (sr2nlLo Kd0 j) (sr2nlHi Kd0 j)) (sr2nlHi Kd0)
          (sr2nlN Kd0 numJ))
        (srListSolsMasked inst mask).card)
      (sr2fsPost inst mask SOLS_OUT SCRATCH μ) := by
  refine Meets.of_body hp ?_
  unfold sr2neT
  set A := sr2neArgs N numR numI numJ w (sr2stCsrArgs csr) EY_MASK SOLS_OUT SCRATCH es with hA
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, ges⟩ :=
    sr2ne_args_get (N := N) (numR := numR) (numI := numI) (numJ := numJ) (w := w)
      (EY_MASK := EY_MASK) (SOLS_OUT := SOLS_OUT) (SCRATCH := SCRATCH) (es := es) csr
  rw [← hA] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 ges
  unfold sr2neBody
  set c := 14 + m with hc
  set I := (srListSolsMasked inst mask).card with hI
  set eTot := csr.eOff numR with heTot
  set lTot := csr.lOff (numR * numJ) with hlTot
  set TL := sr2nlT CB m numR numI numJ eTot lTot stepsB
    (fun j => sr2nbReads inst mask (sr2nlLo Kd0 j) (sr2nlHi Kd0 j)) (sr2nlHi Kd0)
    (sr2nlN Kd0 numJ) with hTL
  have hsw := Hy.sw
  have hdep := Hy.depth
  have hsp := Hy.space
  have hout := Hy.outS
  have hwQ := Hy.wQ
  have hs1 : 1 ≤ s := by have := Hy.hs; omega
  have hsmax : max (w + 1) ew - w = s := by rw [← Hy.hs]; omega
  have hSZ : sr2nbSize numR numI numJ eTot lTot =
      numI * numJ + (numR + 1) + eTot + eTot + (numR * numJ + 1) + lTot := rfl
  simp only [sr2neBb, sr2neHB, hSZ] at hsp
  have hQs : 2 ^ w ≤ 2 ^ (w + s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hQ1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hRI : numR * numI ≤ numR * numI * 2 ^ w := Nat.le_mul_of_pos_right _ (by omega)
  have hRIs : numR * numI * 2 ^ w ≤ numR * numI * 2 ^ (w + s) := Nat.mul_le_mul_left _ hQs
  have hR1 : numR ≤ numR * 2 ^ w := Nat.le_mul_of_pos_right _ (by omega)
  have hspw : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx => by
    have : (x : ℤ) ≤ lim.space := by exact_mod_cast hx
    omega
  have hEo : csr.E_OFF + numR < SCRATCH :=
    (Hy.inS (csr.E_OFF + numR) (Or.inl (Or.inr (Or.inl ⟨by omega, by omega⟩)))).1
  have hLo : csr.L_OFF + numR * numJ < SCRATCH :=
    (Hy.inS (csr.L_OFF + numR * numJ)
      (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))).1
  have hfA : ∀ q, frame A q = A.getD q 0 := fun q => rfl
  -- 1. the spec call
  refine Ends.callThen Hy.spec ?_ ⟨?_, ?_⟩ (by omega) ?_
  rotate_left
  · intro e he
    rcases List.mem_append.mp he with he | he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> trivial
    · exact sr2ne_esArgs_safe m e he
  · rw [List.map_append, sr2ne_esArgs_val Hy.hm (fun q hq => (hfA _).trans (ges q))]
    simp only [List.map_cons, List.map_nil, Expr.val, hfA, g0, g13, List.cons_append,
      List.nil_append]
  · rw [List.map_append, List.sum_append, sr2ne_esArgs_cost]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, sr2neT]
    omega
  rintro r1 μ1 ⟨hseg1, hfr1⟩
  rw [List.map_append, List.sum_append, sr2ne_esArgs_cost]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
  set loc1 := Function.update (frame A) (c + 14) r1 with hloc1
  have a1 : ∀ q < c, loc1 q = A.getD q 0 := fun q hq => by
    rw [hloc1, Function.update_of_ne (by omega)]; rfl
  have hμ1 : ∀ a < SCRATCH, μ1 a = μ a := hfr1
  have hexl := Hy.hexl
  have hex : ∀ q < 7, μ1 (SCRATCH + q) = exps.getD q 0 := fun q hq => by
    rw [hseg1 q (by omega), List.getD_eq_getElem _ _ (by omega)]
  -- 2. `ew`, `eB`
  have hSc5 : SCRATCH + 5 < lim.space := by omega
  refine sr_setThen (ew : ℤ) ?_
    (sr_gv_load (sr_gv_addN (sr_gv_var ((a1 13 (by omega)).trans g13))
      (sr_gv_const (c := 5) (hspw 5 (by omega))) (hspw _ hSc5.le)) hSc5
      ((hex 5 (by omega)).trans (by rw [Hy.hex5])))
    (by simp only [Expr.cost]; omega)
  refine sr_setThen (eB : ℤ) ?_
    (sr_gv_load (sr_gv_addN (sr_gv_var (by
        rw [Function.update_of_ne (by omega)]; exact (a1 13 (by omega)).trans g13))
      (sr_gv_const (c := 2) (hspw 2 (by omega))) (hspw _ (by omega))) (by omega)
      ((hex 2 (by omega)).trans (by rw [Hy.hex2])))
    (by simp only [Expr.cost]; omega)
  set loc2 := Function.update (Function.update loc1 c (ew : ℤ)) (c + 1) (eB : ℤ) with hloc2
  have a2 : ∀ q < c, loc2 q = A.getD q 0 := fun q hq => by
    rw [hloc2, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact a1 q hq
  have a2c : loc2 c = (ew : ℤ) := by
    rw [hloc2, Function.update_of_ne (by omega), Function.update_self]
  have a2c1 : loc2 (c + 1) = (eB : ℤ) := by rw [hloc2, Function.update_self]
  -- 3. `log2 Q`
  have hwQw : ((2 ^ w : ℕ) : ℤ) ≤ lim.word := by push_cast at hwQ ⊢; have : (2 : ℤ) ^ w ≤ 2 ^ (w + s) := by exact_mod_cast hQs
                                                 omega
  refine sr_next (12 * w + 8) (sr2ne_log_ends (c := c) ((a2 4 (by omega)).trans g4) (by omega)
    hwQw) (by simp only [Expr.cost]; omega) ?_
  rintro ⟨loc3, μ3'⟩ ⟨hm3, h3w, hfr3⟩
  simp only at hm3 h3w hfr3
  subst μ3'
  have a3 : ∀ q < c, loc3 q = A.getD q 0 := fun q hq => by
    rw [sr2neFr_get hfr3 (by simp; omega)]; exact a2 q hq
  have a3c : loc3 c = (ew : ℤ) := by rw [sr2neFr_get hfr3 (by simp)]; exact a2c
  -- 4. `w'`, `h`, `Q'`
  have hwQ' : ((2 ^ max (w + 1) ew : ℕ) : ℤ) ≤ lim.word := by
    rw [← Hy.hs]; push_cast at hwQ ⊢; omega
  refine sr_next (12 * (max (w + 1) ew - w) + 30) (sr2ne_shift_ends (c := c)
    ((a3 4 (by omega)).trans g4) a3c h3w (by omega) hwQ') (by rw [hsmax]; simp only [Expr.cost]; omega) ?_
  rintro ⟨loc4, μ4'⟩ ⟨hm4, h43, h44, h45, hfr4⟩
  simp only at hm4 h43 h44 h45 hfr4
  subst μ4'
  rw [hsmax] at h44
  rw [← Hy.hs] at h43 h45
  have a4 : ∀ q < c, loc4 q = A.getD q 0 := fun q hq => by
    rw [sr2neFr_get hfr4 (by simp; omega)]; exact a3 q hq
  have a4c : loc4 c = (ew : ℤ) := by rw [sr2neFr_get hfr4 (by simp)]; exact a3c
  have a4c1 : loc4 (c + 1) = (eB : ℤ) := by
    rw [sr2neFr_get hfr4 (by simp), sr2neFr_get hfr3 (by simp)]; exact a2c1
  -- 5. `Kd0`
  refine sr_next (16 * min (eB - ew) (Nat.size numJ) + 40) (sr2ne_kd_ends (c := c) a4c a4c1
    ((a4 3 (by omega)).trans g3) (by omega) Hy.weB Hy.wJ) (by simp only [Expr.cost, hsmax]; omega) ?_
  rintro ⟨loc5, μ5'⟩ ⟨hm5, -, h57, hfr5⟩
  simp only at hm5 h57 hfr5
  subst μ5'
  rw [← Hy.hKd] at h57
  have a5 : ∀ q < c, loc5 q = A.getD q 0 := fun q hq => by
    rw [sr2neFr_get hfr5 (by simp; omega)]; exact a4 q hq
  have a5c4 : loc5 (c + 4) = ((2 ^ s : ℕ) : ℤ) := by rw [sr2neFr_get hfr5 (by simp)]; exact h44
  have a5c5 : loc5 (c + 5) = ((2 ^ (w + s) : ℕ) : ℤ) := by
    rw [sr2neFr_get hfr5 (by simp)]; exact h45
  -- 6. `H`
  refine sr_setThen ((SCRATCH + 7 : ℕ) : ℤ) ?_
    (sr_gv_addN (sr_gv_var ((a5 13 (by omega)).trans g13)) (sr_gv_const (hspw 7 (by omega)))
      (hspw _ (by omega)))
    (by simp only [Expr.cost]; omega)
  set loc6 := Function.update loc5 (c + 9) ((SCRATCH + 7 : ℕ) : ℤ) with hloc6
  have a6 : ∀ q < c, loc6 q = A.getD q 0 := fun q hq => by
    rw [hloc6, Function.update_of_ne (by omega)]; exact a5 q hq
  -- 7. the histogram
  have h1m : ∀ a, sr2stIn csr a → μ1 a = μ a := fun a ha => hμ1 a (Hy.inS a (Or.inl ha)).1
  have hmask1 : ∀ (i : Fin numI) (j : Fin numJ),
      μ1 (EY_MASK + i.val * numJ + j.val) = if mask i j then 1 else 0 := fun i j => by
    have hlt := sr2ma_cell_lt i.isLt j.isLt
    rw [hμ1 _ (Hy.inS _ (Or.inr ⟨by omega, by omega⟩)).1]; exact Hy.hmask i j
  refine Ends.callThen (Hy.hist μ1 h1m hmask1) ?_ ⟨?_, ?_⟩ (by omega) ?_
  rotate_left
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact sr2ne_vars_safe [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, c + 9] e he
    · exact sr2ne_esArgs_safe m e he
  · rw [List.map_append, sr2ne_esArgs_val Hy.hm (fun q hq => by
      show loc6 (14 + q) = _
      exact (a6 (14 + q) (by omega)).trans (ges q))]
    have a6c9 : loc6 (c + 9) = ((SCRATCH + 7 : ℕ) : ℤ) := by rw [hloc6, Function.update_self]
    simp only [List.map_cons, List.map_nil, Expr.val, a6 0 (by omega), a6 1 (by omega),
      a6 2 (by omega), a6 3 (by omega), a6 4 (by omega), a6 5 (by omega), a6 6 (by omega),
      a6 7 (by omega), a6 8 (by omega), a6 9 (by omega), a6 10 (by omega), a6 11 (by omega),
      g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, a6c9,
      sr2nlCsrMove, sr2stCsrArgs, List.cons_append, List.nil_append, List.append_assoc]
  · rw [List.map_append, List.sum_append, sr2ne_esArgs_cost]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, sr2neT]
    omega
  rintro r2 μ2 ⟨hH2, hfr2⟩
  rw [List.map_append, List.sum_append, sr2ne_esArgs_cost]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
  set loc7 := Function.update loc6 (c + 14) r2 with hloc7
  have a7 : ∀ q < c, loc7 q = A.getD q 0 := fun q hq => by
    rw [hloc7, Function.update_of_ne (by omega)]; exact a6 q hq
  have a7c9 : loc7 (c + 9) = ((SCRATCH + 7 : ℕ) : ℤ) := by
    rw [hloc7, Function.update_of_ne (by omega), hloc6, Function.update_self]
  have hμ2 : ∀ a < SCRATCH, μ2 a = μ a := fun a ha => by rw [hfr2 a (by omega)]; exact hμ1 a ha
  -- 8. `HB`
  set HB := SCRATCH + 7 + numR * numI * 2 ^ w with hHB
  refine sr_setThen ((HB : ℕ) : ℤ) ?_
    (sr_gv_addN (sr_gv_var a7c9)
      (sr_gv_mulN (sr_gv_mulN (sr_gv_var ((a7 1 (by omega)).trans g1))
        (sr_gv_var ((a7 2 (by omega)).trans g2)) (hspw _ (by omega)))
        (sr_gv_var ((a7 4 (by omega)).trans g4)) (hspw _ (by omega))) (hspw _ (by omega)))
    (by simp only [Expr.cost]; omega)
  set loc8 := Function.update loc7 (c + 16) ((HB : ℕ) : ℤ) with hloc8
  have a8 : ∀ q < c, loc8 q = A.getD q 0 := fun q hq => by
    rw [hloc8, Function.update_of_ne (by omega)]; exact a7 q hq
  -- 9. the band degree table
  have h2m : ∀ a, sr2stIn csr a → μ2 a = μ a := fun a ha => hμ2 a (Hy.inS a (Or.inl ha)).1
  refine Ends.callThen (Hy.hband μ2 h2m hH2) ?_ ⟨?_, ?_⟩ (by omega) ?_
  rotate_left
  · exact sr2ne_vars_safe [1, 2, 3, 4, c + 4, 5, 6, 7, 8, 9, 10, c + 9, c + 16]
  · have e4 : loc8 (c + 4) = ((2 ^ s : ℕ) : ℤ) := by
      rw [hloc8, Function.update_of_ne (by omega), hloc7, Function.update_of_ne (by omega),
        hloc6, Function.update_of_ne (by omega)]; exact a5c4
    have e9 : loc8 (c + 9) = ((SCRATCH + 7 : ℕ) : ℤ) := by
      rw [hloc8, Function.update_of_ne (by omega)]; exact a7c9
    have e16 : loc8 (c + 16) = ((HB : ℕ) : ℤ) := by rw [hloc8, Function.update_self]
    simp only [List.map_cons, List.map_nil, Expr.val, a8 1 (by omega), a8 2 (by omega),
      a8 3 (by omega), a8 4 (by omega), a8 5 (by omega), a8 6 (by omega), a8 7 (by omega),
      a8 8 (by omega), a8 9 (by omega), a8 10 (by omega), g1, g2, g3, g4, g5, g6, g7, g8, g9,
      g10, e4, e9, e16, sr2nlCsrMove, sr2stCsrArgs,
      List.cons_append, List.nil_append, sr2neHB]
    try rfl
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, sr2neT]
    omega
  rintro r3 μ3 ⟨hbdeg3, hbsum3, hfr3'⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
  set loc9 := Function.update loc8 (c + 14) r3 with hloc9
  have a9 : ∀ q < c, loc9 q = A.getD q 0 := fun q hq => by
    rw [hloc9, Function.update_of_ne (by omega)]; exact a8 q hq
  have hμ3H : ∀ a < HB, μ3 a = μ2 a := fun a ha => hfr3' a (Or.inl ha)
  have hμ3 : ∀ a < SCRATCH, μ3 a = μ a := fun a ha => by
    rw [hμ3H a (by omega)]; exact hμ2 a ha
  -- 10. `Bb`, `eTot`, `lTot`, `SCRB`
  set Bb := HB + numR * numI * 2 ^ (w + s) + numR * 2 ^ w with hBb
  have e9c16 : loc9 (c + 16) = ((HB : ℕ) : ℤ) := by
    rw [hloc9, Function.update_of_ne (by omega), hloc8, Function.update_self]
  have e9c5 : loc9 (c + 5) = ((2 ^ (w + s) : ℕ) : ℤ) := by
    rw [hloc9, Function.update_of_ne (by omega), hloc8, Function.update_of_ne (by omega),
      hloc7, Function.update_of_ne (by omega), hloc6, Function.update_of_ne (by omega)]
    exact a5c5
  refine sr_setThen ((Bb : ℕ) : ℤ) ?_
    (sr_gv_addN (sr_gv_addN (sr_gv_var e9c16)
      (sr_gv_mulN (sr_gv_mulN (sr_gv_var ((a9 1 (by omega)).trans g1))
        (sr_gv_var ((a9 2 (by omega)).trans g2)) (hspw _ (by omega)))
        (sr_gv_var e9c5) (hspw _ (by omega))) (hspw _ (by omega)))
      (sr_gv_mulN (sr_gv_var ((a9 1 (by omega)).trans g1)) (sr_gv_var ((a9 4 (by omega)).trans g4))
        (hspw _ (by omega))) (hspw _ (by omega)))
    (by simp only [Expr.cost]; omega)
  set loc10 := Function.update loc9 (c + 10) ((Bb : ℕ) : ℤ) with hloc10
  have a10 : ∀ q < c, loc10 q = A.getD q 0 := fun q hq => by
    rw [hloc10, Function.update_of_ne (by omega)]; exact a9 q hq
  refine sr_setThen (eTot : ℤ) ?_
    (sr_gv_load (sr_gv_addN (sr_gv_var ((a10 6 (by omega)).trans g6))
      (sr_gv_var ((a10 1 (by omega)).trans g1)) (hspw _ (by omega))) (by omega)
      (by show μ3 _ = _; rw [hμ3 _ hEo]; exact csr.heOff_mem numR le_rfl))
    (by simp only [Expr.cost]; omega)
  set loc11 := Function.update loc10 (c + 12) (eTot : ℤ) with hloc11
  have a11 : ∀ q < c, loc11 q = A.getD q 0 := fun q hq => by
    rw [hloc11, Function.update_of_ne (by omega)]; exact a10 q hq
  refine sr_setThen (lTot : ℤ) ?_
    (sr_gv_load (sr_gv_addN (sr_gv_var ((a11 9 (by omega)).trans g9))
      (sr_gv_mulN (sr_gv_var ((a11 1 (by omega)).trans g1))
        (sr_gv_var ((a11 3 (by omega)).trans g3)) (hspw _ (by omega))) (hspw _ (by omega)))
      (by omega)
      (by show μ3 _ = _; rw [hμ3 _ hLo]; exact csr.hlOff_mem _ le_rfl))
    (by simp only [Expr.cost]; omega)
  set loc12 := Function.update loc11 (c + 13) (lTot : ℤ) with hloc12
  have a12 : ∀ q < c, loc12 q = A.getD q 0 := fun q hq => by
    rw [hloc12, Function.update_of_ne (by omega)]; exact a11 q hq
  have e12c10 : loc12 (c + 10) = ((Bb : ℕ) : ℤ) := by
    rw [hloc12, Function.update_of_ne (by omega), hloc11, Function.update_of_ne (by omega),
      hloc10, Function.update_self]
  have e12c12 : loc12 (c + 12) = ((eTot : ℕ) : ℤ) := by
    rw [hloc12, Function.update_of_ne (by omega), hloc11, Function.update_self]
  have e12c13 : loc12 (c + 13) = ((lTot : ℕ) : ℤ) := by rw [hloc12, Function.update_self]
  set SCRB := Bb + sr2nbSize numR numI numJ eTot lTot with hSCRB
  have hSCRBe : SCRB = Bb + numI * numJ + numR + 1 + eTot + eTot + numR * numJ + 1 + lTot := by
    rw [hSCRB, hSZ]; ring
  have hSCs : SCRATCH < SCRB := by rw [hSCRBe, hBb, hHB]; omega
  have hw' : ∀ x : ℕ, x ≤ SCRB → ((x : ℕ) : ℤ) ≤ lim.word := fun x hx => hspw x (by omega)
  refine sr_setThen ((SCRB : ℕ) : ℤ) ?_
    (by
      rw [hSCRBe]
      exact sr_gv_addN (sr_gv_addN (sr_gv_addN (sr_gv_addN (sr_gv_addN (sr_gv_addN
        (sr_gv_addN (sr_gv_addN (sr_gv_var e12c10)
          (sr_gv_mulN (sr_gv_var ((a12 2 (by omega)).trans g2))
            (sr_gv_var ((a12 3 (by omega)).trans g3)) (hw' _ (by omega))) (hw' _ (by omega)))
          (sr_gv_var ((a12 1 (by omega)).trans g1)) (hw' _ (by omega)))
          (sr_gv_const (hw' 1 (by omega))) (hw' _ (by omega)))
          (sr_gv_var e12c12) (hw' _ (by omega)))
          (sr_gv_var e12c12) (hw' _ (by omega)))
          (sr_gv_mulN (sr_gv_var ((a12 1 (by omega)).trans g1))
            (sr_gv_var ((a12 3 (by omega)).trans g3)) (hw' _ (by omega))) (hw' _ (by omega)))
          (sr_gv_const (hw' 1 (by omega))) (hw' _ (by omega)))
          (sr_gv_var e12c13) (hw' _ (by omega)))
    (by simp only [Expr.cost]; omega)
  set loc13 := Function.update loc12 (c + 11) ((SCRB : ℕ) : ℤ) with hloc13
  have a13 : ∀ q < c, loc13 q = A.getD q 0 := fun q hq => by
    rw [hloc13, Function.update_of_ne (by omega)]; exact a12 q hq
  -- 11. the band loop
  have h3m : ∀ a, sr2stIn csr a → μ3 a = μ a := fun a ha => hμ3 a (Hy.inS a (Or.inl ha)).1
  have hmask3 : ∀ (i : Fin numI) (j : Fin numJ),
      μ3 (EY_MASK + i.val * numJ + j.val) = if mask i j then 1 else 0 := fun i j => by
    have hlt := sr2ma_cell_lt i.isLt j.isLt
    rw [hμ3 _ (Hy.inS _ (Or.inr ⟨by omega, by omega⟩)).1]; exact Hy.hmask i j
  have hhist3 : ∀ (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)),
      μ3 (SCRATCH + 7 + (v.val * numI + i.val) * 2 ^ w + d.val) =
        (srReqDegHist inst mask v i d : ℤ) := fun v' i d => by
    have := sr2nl_hist_lt v'.isLt i.isLt (ZMod.val_lt d)
    rw [hμ3H _ (by omega)]; exact hH2 v' i d
  have Hl := Hy.loop μ3 h3m hmask3 hhist3 hbdeg3 hbsum3
  have hML := sr2nl_meets Hl Hy.hpL
  simp only [sr2nlCsrMove_eOff, sr2nlCsrMove_lOff, sr2nlCsrMove_args] at hML
  rw [← heTot, ← hlTot, ← hTL] at hML
  have u4 : loc13 (c + 4) = ((2 ^ s : ℕ) : ℤ) := by
    simp only [hloc13, hloc12, hloc11, hloc10, hloc9, hloc8, hloc7, hloc6]
    repeat rw [Function.update_of_ne (by omega)]
    exact a5c4
  have u5 : loc13 (c + 5) = ((2 ^ (w + s) : ℕ) : ℤ) := by
    simp only [hloc13, hloc12, hloc11, hloc10, hloc9, hloc8, hloc7, hloc6]
    repeat rw [Function.update_of_ne (by omega)]
    exact a5c5
  have u7 : loc13 (c + 7) = ((Kd0 : ℕ) : ℤ) := by
    simp only [hloc13, hloc12, hloc11, hloc10, hloc9, hloc8, hloc7, hloc6]
    repeat rw [Function.update_of_ne (by omega)]
    exact h57
  have u9 : loc13 (c + 9) = ((SCRATCH + 7 : ℕ) : ℤ) := by
    simp only [hloc13, hloc12, hloc11, hloc10, hloc9, hloc8, hloc7]
    repeat rw [Function.update_of_ne (by omega)]
    rw [hloc6, Function.update_self]
  have u10 : loc13 (c + 10) = ((Bb : ℕ) : ℤ) := by
    simp only [hloc13, hloc12, hloc11]
    repeat rw [Function.update_of_ne (by omega)]
    rw [hloc10, Function.update_self]
  have u11 : loc13 (c + 11) = ((SCRB : ℕ) : ℤ) := by rw [hloc13, Function.update_self]
  refine Ends.callThen hML ?_ ⟨?_, ?_⟩ (by omega) ?_
  rotate_left
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact sr2ne_vars_safe [0, 1, 2, 3, 4, c + 5, c + 4, 5, 6, 7, 8, 9, 10, 11, c + 9, c + 7, 12,
        c + 10, c + 11] e he
    · exact sr2ne_esArgs_safe m e he
  · rw [List.map_append, sr2ne_esArgs_val Hy.hm (fun q hq => by
      show loc13 (14 + q) = _
      exact (a13 (14 + q) (by omega)).trans (ges q))]
    simp only [List.map_cons, List.map_nil, Expr.val, a13 0 (by omega), a13 1 (by omega),
      a13 2 (by omega), a13 3 (by omega), a13 4 (by omega), a13 5 (by omega), a13 6 (by omega),
      a13 7 (by omega), a13 8 (by omega), a13 9 (by omega), a13 10 (by omega),
      a13 11 (by omega), a13 12 (by omega), g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12,
      u4, u5, u7, u9, u10, u11, sr2nlArgs, sr2stCsrArgs, List.cons_append, List.nil_append,
      List.append_assoc]
    rfl
  · rw [List.map_append, List.sum_append, sr2ne_esArgs_cost]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
    omega
  rintro r4 μ4 ⟨Lacc, hBel, hres, hseg4, hfr4⟩
  rw [List.map_append, List.sum_append, sr2ne_esArgs_cost]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
  -- 12. the output pass
  have hfin := sr2nbBelow_final hs1 inst mask (sr2nl_lo_last Hl.hK) hBel
  have hLlen := sr2nbBelow_length_le inst mask hBel
  have hD := sr2maDown_meets_need (p := iD) (dd := dp + 1) (fr := SCRB) Hy.hpD hseg4 hfin.2.2
    (by omega) ⟨by simp only [sr2maDownNeed]; exact hwQ, by simp only [sr2maDownNeed]; omega,
      hsw, by simp only [sr2maDownNeed]; omega⟩
  have hTD : sr2maDownSteps (2 ^ w) Lacc.length ≤ sr2maDownSteps (2 ^ w) I := by
    unfold sr2maDownSteps; omega
  set loc14 := Function.update loc13 (c + 15) r4 with hloc14
  refine Ends.callThen hD ?_ ⟨sr2ne_vars_safe [12, c + 15, c + 4, 4, c + 11], ?_⟩ (by omega) ?_
  rotate_left
  · have b12 : loc14 12 = (SOLS_OUT : ℤ) := by
      rw [hloc14, Function.update_of_ne (by omega)]; exact (a13 12 (by omega)).trans g12
    have b4 : loc14 4 = ((2 ^ w : ℕ) : ℤ) := by
      rw [hloc14, Function.update_of_ne (by omega)]; exact (a13 4 (by omega)).trans g4
    have b15 : loc14 (c + 15) = (Lacc.length : ℤ) := by rw [hloc14, Function.update_self, hres]
    have bc4 : loc14 (c + 4) = ((2 ^ s : ℕ) : ℤ) := by
      rw [hloc14, Function.update_of_ne (by omega)]; exact u4
    have bc11 : loc14 (c + 11) = ((SCRB : ℕ) : ℤ) := by
      rw [hloc14, Function.update_of_ne (by omega)]; exact u11
    simp only [List.map_cons, List.map_nil, Expr.val, b12, b4, b15, bc4, bc11]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
    omega
  rintro r5 μ5 ⟨-, hseg5, hfr5⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
  refine sr_set (Lacc.length : ℤ) ?_ (sr_gv_var (by
      rw [Function.update_of_ne (by omega), hloc14, Function.update_self, hres]))
    (by simp only [Expr.cost]; omega)
  refine ⟨Lacc.map (sr2maSolDown s), hfin.1, hfin.2.1, by simp, by simpa using hseg5, ?_⟩
  intro a ha hor
  rw [List.length_map] at hor
  show μ5 a = μ a
  have hBs : SCRATCH < Bb := by rw [hBb, hHB]; omega
  have hBs' : SCRATCH < sr2neBb SCRATCH numR numI w s := hBs
  rw [hfr5 a hor (Or.inl (by omega)), hfr4 a (by omega) hor]
  exact hμ3 a ha

end run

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
# S1a: arithmetic for the node driver (`ModSr2StepNodeLink`)

Bounds used when the entry hypotheses `Sr2neHyp`/`Sr2nlHyp` are built from the contracts:
`lOff ≤ k 2^w`, the factor-8 size slack, `Kd0` and band ends `≤ 2 numJ + 1`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- `L` offsets are bounded by `k · 2^w` (each list has at most `2^w` keys). -/
theorem sr2nk_lOff_le {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) : ∀ k ≤ numR * numJ, csr.lOff k ≤ k * 2 ^ w := by
  intro k hk
  induction k with
  | zero => simp [csr.hlOff_zero]
  | succ k ih =>
    have h1 := ih (by omega)
    have hJ : 0 < numJ := by
      rcases Nat.eq_zero_or_pos numJ with h | h
      · simp [h] at hk
      · exact h
    have hv : k / numJ < numR := by
      rw [Nat.div_lt_iff_lt_mul hJ]; nlinarith [Nat.mul_comm numR numJ]
    have hj : k % numJ < numJ := Nat.mod_lt _ hJ
    have hkk : (k / numJ) * numJ + k % numJ = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k numJ
    have h2 := csr.hl_len ⟨k / numJ, hv⟩ ⟨k % numJ, hj⟩
    simp only [hkk] at h2
    have h3 := csr.hlOff_mono k (by omega)
    rw [Nat.succ_mul]; omega

/-- **Size slack, factor 8.** If `log₂N · η ≥ 4`, one `η` absorbs a factor `8`. -/
theorem sr2nk_size8 {N : ℕ} {r η : ℚ} (hr : 0 ≤ r) (hη : 0 ≤ η)
    (hL : 4 ≤ (Nat.log2 N : ℚ) * η) : 8 * srExpSizeExact N r ≤ srExpSizeExact N (r + η) := by
  unfold srExpSizeExact
  have h1 := srDyadicExpExact_le_mul (Nat.log2 N) hr
  have h2 := srDyadicExpExact_ge_sub (Nat.log2 N) (add_nonneg hr hη)
  have hL' : (4 : ℝ) ≤ (Nat.log2 N : ℝ) * (η : ℝ) := by exact_mod_cast hL
  have hk : srDyadicExpExact (Nat.log2 N) r + 3 ≤ srDyadicExpExact (Nat.log2 N) (r + η) := by
    have : ((srDyadicExpExact (Nat.log2 N) r + 3 : ℕ) : ℝ) ≤
        (srDyadicExpExact (Nat.log2 N) (r + η) : ℝ) := by
      push_cast at h2 ⊢; nlinarith
    exact_mod_cast this
  calc 8 * 2 ^ srDyadicExpExact (Nat.log2 N) r = 2 ^ (srDyadicExpExact (Nat.log2 N) r + 3) := by
        rw [pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hk

theorem sr2nk_kd0_pos (ew eB numJ : ℕ) : 1 ≤ sr2neKd0 ew eB numJ := Nat.one_le_two_pow

theorem sr2nk_kd0_le (ew eB numJ : ℕ) : sr2neKd0 ew eB numJ ≤ 2 * numJ + 1 :=
  le_trans (Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)) (sr2ne_two_pow_size_le numJ)

/-- Every band end is at most `2 numJ + 1`. -/
theorem sr2nk_hi_le {Kd0 numJ : ℕ} (hK : 1 ≤ Kd0) (hK2 : Kd0 ≤ 2 * numJ + 1) {j : ℕ}
    (hj : j < sr2nlN Kd0 numJ) : sr2nlHi Kd0 j ≤ 2 * numJ + 1 := by
  have hn := sr2nlN_spec (numJ := numJ) hK
  rcases Nat.lt_or_ge j (sr2nlN Kd0 numJ - 1) with h | h
  · have := hn.2.2 j h; omega
  · rcases j with _ | j
    · simp [sr2nlHi]; exact hK2
    · have := hn.2.2 j (by omega)
      have e : sr2nlHi Kd0 (j + 1) = 2 * sr2nlHi Kd0 j := by simp only [sr2nlHi, pow_succ]; ring
      omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
`sr2st_node_of_band_done` (`ModSr2StepNode`) proves its time bound from `sr2nr_rate`: the entry
time `sr2neT …` (spec call, histogram, band degree table, the band loop, the output pass) is at
most the node cost `sr2fsCost C K ε N st wo d I` for `N ≥ N1`. Prove it as
`sr2nr_rate_done : type_of% @sr2nr_rate` in a new file.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option linter.unusedVariables false in
/-- **S1a-R. Rate of the node driver.** -/
def sr2nr_rate.stmt {S : Sr2NodeSpec} {L : Sr2LaySpec} (hset : Sr2StepSetup S L)
    (hF : Sr2StepFBound S) (hbd : Sr2DomBd S) {ε : ℝ} (hε : 0 < ε) (m Cs Ks : ℕ)
    (stH : ℕ → List ℕ → ℕ) (Ch : ℝ) (Kh N0h : ℕ)
    (hRH : ∀ (N : ℕ) (es : List ℕ), N0h ≤ N → S.dom (es.map (srExchRate N)) →
      (stH N es : ℝ) ≤ sr2stBudget S Ch Kh (ε / 2) N (es.map (srExchRate N)))
    (Chb CB : ℕ) (stB : ℕ → List ℕ → ℕ → ℕ → ℕ) (Cb : ℝ) (Kb N0b : ℕ)
    (hRB : ∀ (N : ℕ) (es : List ℕ) (nReads Kd : ℕ), N0b ≤ N → S.dom (es.map (srExchRate N)) →
      (stB N es nReads Kd : ℝ) ≤
        (1 + (nReads : ℝ) * Kd /
            (N : ℝ) ^ (((sr2fsF (S.st (es.map (srExchRate N))) -
              S.w (es.map (srExchRate N)) : ℚ) : ℝ))) *
          sr2stBudget S Cb Kb (ε / 2) N (es.map (srExchRate N))) (_ :
    ∃ (C : ℝ) (K N1 : ℕ), 0 ≤ C ∧
      ∀ (N : ℕ) (es : List ℕ) (numR numI numJ w : ℕ) (inst : SrListInst numR numI numJ w)
        (mask : Fin numI → Fin numJ → Bool) (μ : ℕ → ℤ) (csr : SrListCsr inst μ),
        N1 ≤ N → S.dom (es.map (srExchRate N)) → es.length = m →
        Sr2NodePre N (S.st (es.map (srExchRate N))) (S.w (es.map (srExchRate N)))
          numR numI numJ w inst →
        let ew := srDyadicExpExact (Nat.log2 N) (S.w (es.map (srExchRate N)))
        let eB := srDyadicExpExact (Nat.log2 N) (S.st (es.map (srExchRate N))).B
        let s := max (w + 1) ew - w
        let Kd0 := sr2neKd0 ew eB numJ
        ((sr2neT m w s ew eB numJ (Cs * (Nat.log2 N + es.sum + 2) ^ Ks) (stH N es)
            (Chb * (numR * numI * 2 ^ (w + s) + numR * 2 ^ w + numR * numJ +
              csr.lOff (numR * numJ) + 1))
            (sr2nlT CB m numR numI numJ (csr.eOff numR) (csr.lOff (numR * numJ)) (stB N es)
              (fun j => sr2nbReads inst mask (sr2nlLo Kd0 j) (sr2nlHi Kd0 j)) (sr2nlHi Kd0)
              (sr2nlN Kd0 numJ))
            (srListSolsMasked inst mask).card : ℕ) : ℝ) ≤
          sr2fsCost C K ε N (S.st (es.map (srExchRate N))) (S.w (es.map (srExchRate N)))
            (S.d (es.map (srExchRate N))) (srListSolsMasked inst mask).card) :
    Prop := True

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# S1a: the node driver (`ModSr2StepNode`)

Program: own procedures `[entry, band loop, output pass]`, then (`Program.behind`) the spec
program, the histogram, the band degree table, the band builder, the band solver.
Need: the envelope `srPolyNeedEnv sE kE` at `[N, numR, numI, numJ, 2^w]`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Program and linking -/

/-- Own procedures: entry `0`, band loop `1`, output pass `2`. -/
def sr2nOwn (iS iH iHB iB iBand m : ℕ) : Program :=
  [sr2neBody iS iH iHB 1 2 m, sr2nlBody iB iBand m, sr2maDownBody]

/-- The node program. -/
def sr2nProg (m : ℕ) (Ps Ph Phb Pb Pd : Program) (iS iH iHB iB iBand : ℕ) : Program :=
  Program.behind (Program.behind (Program.behind (Program.behind (Program.behind
    (sr2nOwn (iS + 3) (iH + (3 + Ps.length)) (iHB + (3 + Ps.length + Ph.length))
      (iB + (3 + Ps.length + Ph.length + Phb.length))
      (iBand + (3 + Ps.length + Ph.length + Phb.length + Pb.length)) m) Ps) Ph) Phb) Pb) Pd

theorem sr2n_behind_len (Q P : Program) : (Program.behind Q P).length = Q.length + P.length := by
  simp [Program.behind]

theorem sr2n_pre (A X : Program) : A <+: Program.behind A X := by
  unfold Program.behind; exact List.prefix_append _ _

theorem sr2n_link {lim : Limits} {Q X B : Program} (hQB : Program.behind Q X <+: B) {i d T : ℕ}
    {vals : List ℤ} {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (h : Meets lim (X ++ []) i d vals μ T post) (R : Program) :
    Meets lim (B ++ R) (i + Q.length) d vals μ T post :=
  sr2cd_meets_prefix hQB (sr2cd_meets_behind h) R

/-! ## 2. Need arithmetic -/


theorem sr2n_U_facts (N R I J Q : ℕ) :
    let U := (N + 1) * ((R + 1) * ((I + 1) * ((J + 1) * (Q + 1))))
    1 ≤ U ∧ N + 1 ≤ U ∧ R + 1 ≤ U ∧ I + 1 ≤ U ∧ J + 1 ≤ U ∧ Q + 1 ≤ U ∧ R * I * Q ≤ U ∧
      R * J * Q ≤ U ∧ I * J ≤ U ∧ R * J ≤ U ∧ R * Q ≤ U ∧ R * I ≤ U := by
  intro U
  have hm : ∀ a b c d : ℕ, a ≤ c → b ≤ d → a * b ≤ c * d := fun a b c d => Nat.mul_le_mul
  refine ⟨Nat.one_le_iff_ne_zero.2 (by positivity), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc N + 1 ≤ (N + 1) * ((R + 1) * ((I + 1) * ((J + 1) * (Q + 1)))) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = U := rfl
  · calc R + 1 ≤ (R + 1) * ((N + 1) * ((I + 1) * ((J + 1) * (Q + 1)))) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = U := by simp only [U]; ring
  · calc I + 1 ≤ (I + 1) * ((N + 1) * ((R + 1) * ((J + 1) * (Q + 1)))) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = U := by simp only [U]; ring
  · calc J + 1 ≤ (J + 1) * ((N + 1) * ((R + 1) * ((I + 1) * (Q + 1)))) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = U := by simp only [U]; ring
  · calc Q + 1 ≤ (Q + 1) * ((N + 1) * ((R + 1) * ((I + 1) * (J + 1)))) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = U := by simp only [U]; ring
  · simp only [U]
    calc R * I * Q ≤ (R + 1) * (I + 1) * (Q + 1) := hm _ _ _ _ (hm _ _ _ _ (by omega) (by omega)) (by omega)
      _ ≤ (N + 1) * (J + 1) * ((R + 1) * (I + 1) * (Q + 1)) := Nat.le_mul_of_pos_left _ (by positivity)
      _ = U := by simp only [U]; ring
  · simp only [U]
    calc R * J * Q ≤ (R + 1) * (J + 1) * (Q + 1) := hm _ _ _ _ (hm _ _ _ _ (by omega) (by omega)) (by omega)
      _ ≤ (N + 1) * (I + 1) * ((R + 1) * (J + 1) * (Q + 1)) := Nat.le_mul_of_pos_left _ (by positivity)
      _ = U := by simp only [U]; ring
  · simp only [U]
    calc I * J ≤ (I + 1) * (J + 1) := hm _ _ _ _ (by omega) (by omega)
      _ ≤ (N + 1) * (R + 1) * (Q + 1) * ((I + 1) * (J + 1)) := Nat.le_mul_of_pos_left _ (by positivity)
      _ = U := by simp only [U]; ring
  · simp only [U]
    calc R * J ≤ (R + 1) * (J + 1) := hm _ _ _ _ (by omega) (by omega)
      _ ≤ (N + 1) * (I + 1) * (Q + 1) * ((R + 1) * (J + 1)) := Nat.le_mul_of_pos_left _ (by positivity)
      _ = U := by simp only [U]; ring
  · simp only [U]
    calc R * Q ≤ (R + 1) * (Q + 1) := hm _ _ _ _ (by omega) (by omega)
      _ ≤ (N + 1) * (I + 1) * (J + 1) * ((R + 1) * (Q + 1)) := Nat.le_mul_of_pos_left _ (by positivity)
      _ = U := by simp only [U]; ring
  · simp only [U]
    calc R * I ≤ (R + 1) * (I + 1) := hm _ _ _ _ (by omega) (by omega)
      _ ≤ (N + 1) * (J + 1) * (Q + 1) * ((R + 1) * (I + 1)) := Nat.le_mul_of_pos_left _ (by positivity)
      _ = U := by simp only [U]; ring

theorem sr2n_polyBound5 (s k N R I J Q : ℕ) :
    polyBound s k [N, R, I, J, Q] =
      2 ^ s * ((N + 1) * ((R + 1) * ((I + 1) * ((J + 1) * (Q + 1))))) ^ k := by
  simp [polyBound]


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
# S1a-R: arithmetic for the node-driver rate (`ModSr2StepNodeRateLem`)

Real-number helpers for `sr2nr_rate_done` (`ModSr2StepNodeRate`): `log₂ N ≤ 2 log N`, exact
sizes as powers `N^r`, products of powers, and the final absorption of all pieces of the entry
time into `C (log N + 1)^K (1 + Q) N^{F − d} N^ε`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- `log₂ N ≤ 2 log N`. -/
theorem sr2nrL_log2_le {N : ℕ} (hN : 1 ≤ N) : (Nat.log2 N : ℝ) ≤ 2 * Real.log N := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hnatlog : (Nat.log2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
    have h2L : ((2 ^ Nat.log2 N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.log2_self_le (by omega)
    have hlog := Real.log_le_log (by positivity) h2L
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
    exact (le_div_iff₀ hlog2_pos).mpr hlog
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  refine hnatlog.trans ?_
  rw [div_le_iff₀ hlog2_pos]
  nlinarith

/-- Monotonicity of `N^a` in the exponent. -/
theorem sr2nrL_mono {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (h : a ≤ b) :
    (N : ℝ) ^ a ≤ (N : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) h

/-- `1 ≤ N^a` for `0 ≤ a`. -/
theorem sr2nrL_one_le {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (h : 0 ≤ a) : 1 ≤ (N : ℝ) ^ a :=
  Real.one_le_rpow (by exact_mod_cast hN) h

/-- A size bound `x ≤ c · 2^{⌊log₂N · r⌋}` as a power bound. -/
theorem sr2nrL_size {N : ℕ} (hN : 1 ≤ N) {r : ℚ} (hr : 0 ≤ r) {x c : ℕ}
    (hx : x ≤ c * srExpSizeExact N r) : (x : ℝ) ≤ c * (N : ℝ) ^ (r : ℝ) := by
  have h1 : (x : ℝ) ≤ (c : ℝ) * (srExpSizeExact N r : ℝ) := by exact_mod_cast hx
  exact h1.trans (mul_le_mul_of_nonneg_left (srExpSizeExact_le_rpow hN hr) (by positivity))

/-- Product of two power bounds. -/
theorem sr2nrL_mul {N : ℕ} (hN : 1 ≤ N) {x y c1 c2 a b e : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hx : x ≤ c1 * (N : ℝ) ^ a) (hy : y ≤ c2 * (N : ℝ) ^ b) (he : a + b ≤ e) :
    x * y ≤ c1 * c2 * (N : ℝ) ^ e := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hab : (N : ℝ) ^ a * (N : ℝ) ^ b ≤ (N : ℝ) ^ e := by
    rw [← Real.rpow_add hN0]; exact sr2nrL_mono hN he
  calc x * y ≤ (c1 * (N : ℝ) ^ a) * (c2 * (N : ℝ) ^ b) :=
        mul_le_mul hx hy hy0 (by positivity)
    _ = c1 * c2 * ((N : ℝ) ^ a * (N : ℝ) ^ b) := by ring
    _ ≤ c1 * c2 * (N : ℝ) ^ e := mul_le_mul_of_nonneg_left hab (by positivity)

/-- **Final absorption.** The six pieces of the entry time (spec, histogram, degree table, band
loop, output pass, constant overhead) fit `C Λ^K (1 + Q) M E`. -/
theorem sr2nrL_combine {Λ M E E2 Q n Tsp Th Thb TL Dn Ms a1 Ch Cb Chb CB mm : ℝ} {Ks Kh Kb : ℕ}
    (hΛ : 1 ≤ Λ) (hM : 1 ≤ M) (hE2 : 1 ≤ E2) (hEE : E2 ≤ E) (hQ : 0 ≤ Q) (hn0 : 0 ≤ n)
    (hn : n ≤ 6 * Λ) (ha1 : 0 ≤ a1) (hCh : 0 ≤ Ch) (hCb : 0 ≤ Cb) (hChb : 0 ≤ Chb)
    (hCB : 0 ≤ CB) (hm : 0 ≤ mm)
    (h1 : Tsp ≤ a1 * Λ ^ Ks)
    (h2 : Th ≤ Ch * Λ ^ Kh * M * E2)
    (h3 : Thb ≤ Chb * (1000 * M))
    (h4 : TL ≤ n * (CB * (1000 * M) + mm + 84) + (n + 128 + 2 * Q) * (Cb * Λ ^ Kb * M * E2) + 80)
    (h5 : Dn ≤ 340 * M + 40 * Q * M + 20)
    (h6 : Ms ≤ (532 + 3 * mm) * M) :
    Tsp + Th + Thb + TL + Dn + Ms ≤
      (a1 + Ch + 134 * Cb + 1000 * Chb + 6000 * CB + 10 * mm + 2000) *
        Λ ^ (Ks + Kh + Kb + 1) * (1 + Q) * (M * E) := by
  set P := Λ ^ (Ks + Kh + Kb + 1) with hP
  set V := (1 + Q) * (M * E) with hV
  have hΛ0 : 0 ≤ Λ := by linarith
  have hE : 1 ≤ E := by linarith
  have hPΛ : ∀ j ≤ Ks + Kh + Kb + 1, Λ ^ j ≤ P := fun j hj => pow_le_pow_right₀ hΛ hj
  have hP1 : 1 ≤ P := one_le_pow₀ hΛ
  have hME : M ≤ M * E := le_mul_of_one_le_right (by linarith) hE
  have hME2 : M * E2 ≤ M * E := mul_le_mul_of_nonneg_left hEE (by linarith)
  have hV1 : M * E ≤ V := le_mul_of_one_le_left (by positivity) (by linarith)
  have hVQ : M * E2 + Q * (M * E2) ≤ V := by
    have : Q * (M * E2) ≤ Q * (M * E) := mul_le_mul_of_nonneg_left hME2 hQ
    rw [hV]; linarith
  have hVM : M + Q * M ≤ V := by
    have : Q * M ≤ Q * (M * E) := mul_le_mul_of_nonneg_left hME hQ
    rw [hV]; linarith
  have hM1V : 1 ≤ V := by linarith
  have hPV : P ≤ P * V := le_mul_of_one_le_right (by linarith) hM1V
  have hPV0 : 0 ≤ P * V := by positivity
  -- the atoms
  have f1 : Λ ^ Ks ≤ P * V := (hPΛ Ks (by omega)).trans hPV
  have f2 : Λ ^ Kh * M * E2 ≤ P * V := by
    have := mul_le_mul (hPΛ Kh (by omega)) (hME2.trans hV1) (by positivity) (by linarith)
    calc Λ ^ Kh * M * E2 = Λ ^ Kh * (M * E2) := by ring
      _ ≤ P * V := this
  have f3 : M ≤ P * V := by
    have := mul_le_mul hP1 (hME.trans hV1) (by linarith) (by linarith); linarith
  have f4 : Λ * M ≤ P * V := by
    have := mul_le_mul (hPΛ 1 (by omega)) (hME.trans hV1) (by linarith) (by linarith)
    simpa using this
  have f5 : Λ ≤ P * V := (by simpa using hPΛ 1 (by omega) : Λ ≤ P).trans hPV
  have f6 : 1 ≤ P * V := hP1.trans hPV
  have f7 : (n + 128 + 2 * Q) * (Λ ^ Kb * M * E2) ≤ 134 * (P * V) := by
    have hk1 : Λ ^ Kb * Λ ≤ P := by rw [← pow_succ]; exact hPΛ _ (by omega)
    have hk0 : Λ ^ Kb ≤ P := hPΛ _ (by omega)
    have hb0 : 0 ≤ Λ ^ Kb := by positivity
    have hn' : n * Λ ^ Kb ≤ 6 * P := by
      have := mul_le_mul_of_nonneg_right hn hb0; linarith
    have hQk : Q * Λ ^ Kb ≤ Q * P := mul_le_mul_of_nonneg_left hk0 hQ
    have hQP : 0 ≤ Q * P := by positivity
    have hc : (n + 128 + 2 * Q) * Λ ^ Kb ≤ 134 * P * (1 + Q) := by linarith
    have hME20 : 0 ≤ M * E2 := by positivity
    calc (n + 128 + 2 * Q) * (Λ ^ Kb * M * E2) = ((n + 128 + 2 * Q) * Λ ^ Kb) * (M * E2) := by
          ring
      _ ≤ (134 * P * (1 + Q)) * (M * E2) := mul_le_mul_of_nonneg_right hc hME20
      _ = 134 * P * (M * E2 + Q * (M * E2)) := by ring
      _ ≤ 134 * P * V := mul_le_mul_of_nonneg_left hVQ (by positivity)
      _ = 134 * (P * V) := by ring
  have f8 : M + Q * M ≤ P * V := by
    have := mul_le_mul hP1 hVM (by positivity) (by linarith); linarith
  -- the pieces
  have g1 : Tsp ≤ a1 * (P * V) := h1.trans (mul_le_mul_of_nonneg_left f1 ha1)
  have g2 : Th ≤ Ch * (P * V) := by
    have := mul_le_mul_of_nonneg_left f2 hCh
    calc Th ≤ Ch * Λ ^ Kh * M * E2 := h2
      _ = Ch * (Λ ^ Kh * M * E2) := by ring
      _ ≤ _ := this
  have g3 : Thb ≤ 1000 * Chb * (P * V) := by
    have := mul_le_mul_of_nonneg_left f3 hChb; linarith
  have g4 : TL ≤ (6000 * CB + 6 * mm + 504 + 134 * Cb + 80) * (P * V) := by
    have e1 : n * (CB * (1000 * M)) ≤ 6000 * CB * (Λ * M) := by
      have := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ CB * (1000 * M)); linarith
    have e2 : n * (mm + 84) ≤ 6 * (mm + 84) * Λ := by
      have := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ mm + 84); linarith
    have e3 := mul_le_mul_of_nonneg_left f4 (by positivity : 0 ≤ 6000 * CB)
    have e4 := mul_le_mul_of_nonneg_left f5 (by positivity : 0 ≤ 6 * (mm + 84))
    have e5 : (n + 128 + 2 * Q) * (Cb * Λ ^ Kb * M * E2) ≤ 134 * Cb * (P * V) := by
      have := mul_le_mul_of_nonneg_left f7 hCb
      calc (n + 128 + 2 * Q) * (Cb * Λ ^ Kb * M * E2) =
            Cb * ((n + 128 + 2 * Q) * (Λ ^ Kb * M * E2)) := by ring
        _ ≤ Cb * (134 * (P * V)) := this
        _ = _ := by ring
    linarith
  have g5 : Dn ≤ 360 * (P * V) := by
    have : 0 ≤ Q * M := by positivity
    linarith
  have g6 : Ms ≤ (532 + 3 * mm) * (P * V) := by
    have := mul_le_mul_of_nonneg_left f3 (by positivity : 0 ≤ 532 + 3 * mm); linarith
  have : Tsp + Th + Thb + TL + Dn + Ms ≤
      (a1 + Ch + 134 * Cb + 1000 * Chb + 6000 * CB + 10 * mm + 2000) * (P * V) := by
    have := mul_le_mul_of_nonneg_left f6 hm
    linarith
  calc _ ≤ _ := this
    _ = _ := by rw [hV]; ring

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
# S1a-R: the rate of the node driver (`ModSr2StepNodeRate`)

`sr2nr_rate_done : type_of% @sr2nr_rate`: the entry time `sr2neT …` is at most the node cost
`sr2fsCost C K ε N st wo d I` for `N ≥ N1`.

Pieces (with `M = N^{F−d}`, `D = N^{F−wo}`, `Q = I / D`, `Λ = log N + 1`):
* spec `Cs (log₂N + Σes + 2)^{Ks} ≤ Cs (2(mc + 2))^{Ks} Λ^{Ks}` (`Sr2DomBd`);
* histogram `≤ Ch⁺ Λ^{Kh} M N^{ε/2}`;
* degree table `Chb (numR numI 2^{w+s} + …) ≤ 1000 Chb M` and builder `≤ 1000 CB M` per band
  (`Sr2StateInv.setup_costs`: `R + A + wo, R + B + wo, A + B < F − d`);
* bands `Σ stB ≤ (n + 128 + 2Q) Cb⁺ Λ^{Kb} M N^{ε/2}` with `n ≤ 6Λ` and `eTot Kd0 ≤ 128 D`;
* output pass `20·2^w + 40 I + 20 ≤ 340 M + 40 Q M + 20` (`d < wo`), overhead `≤ (532 + 3m) M`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The band loop time, split: per-band overhead, band solver calls, final `80`. -/
theorem sr2nr_nlT_eq (CB m numR numI numJ eTot lTot : ℕ) (stepsB : ℕ → ℕ → ℕ)
    (reads hi : ℕ → ℕ) (n : ℕ) :
    sr2nlT CB m numR numI numJ eTot lTot stepsB reads hi n =
      n * (CB * (numI * numJ + numR * numJ + eTot + lTot + numR + 1) + m + 84) +
        ∑ j ∈ Finset.range n, stepsB (reads j) (hi j) + 80 := by
  unfold sr2nlT sr2nlB
  have e : ∀ j, 3 + 1 + (CB * (numI * numJ + numR * numJ + eTot + lTot + numR + 1) +
      stepsB (reads j) (hi j) + m + 80) =
      (CB * (numI * numJ + numR * numJ + eTot + lTot + numR + 1) + m + 84) +
        stepsB (reads j) (hi j) := fun j => by ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-- `eOff numR ≤ numR · capA`. -/
theorem sr2nr_eOff_le {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) : ∀ k ≤ numR, csr.eOff k ≤ k * inst.capA := by
  intro k hk
  induction k with
  | zero => simp [csr.heOff_zero]
  | succ k ih =>
    have h1 := ih (by omega)
    have h2 := csr.row_eLen_le ⟨k, by omega⟩
    have h3 := csr.heOff_mono k (by omega)
    simp only at h2
    rw [Nat.succ_mul]; omega

/-- A budget at `e` with the constant made nonnegative and the power split. -/
theorem sr2nr_budget_le (S : Sr2NodeSpec) (C : ℝ) (K : ℕ) (e : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (xs : List ℚ) :
    sr2stBudget S C K e N xs ≤
      max C 0 * (Real.log N + 1) ^ K *
        (N : ℝ) ^ (((sr2fsF (S.st xs) - S.d xs : ℚ) : ℝ)) * (N : ℝ) ^ e := by
  unfold sr2stBudget
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Real.rpow_add hN0]
  have hl : 0 ≤ (Real.log N + 1) ^ K := by
    have := Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N); positivity
  have hp : 0 ≤ (Real.log N + 1) ^ K * ((N : ℝ) ^ (((sr2fsF (S.st xs) - S.d xs : ℚ) : ℝ)) *
      (N : ℝ) ^ e) := by positivity
  have := mul_le_mul_of_nonneg_right (le_max_left C 0) hp
  calc _ = C * ((Real.log N + 1) ^ K * ((N : ℝ) ^ (((sr2fsF (S.st xs) - S.d xs : ℚ) : ℝ)) *
        (N : ℝ) ^ e)) := by ring
    _ ≤ _ := this
    _ = _ := by ring

/-- Band sum: `Σ_j f_j ≤ (n + W/D) Bud` when `f_j ≤ (1 + r_j h_j / D) Bud`, `Σ r_j h_j ≤ W`. -/
theorem sr2nr_bands {n : ℕ} {f r h : ℕ → ℕ} {D Bud W : ℝ} (hD : 0 < D) (hB : 0 ≤ Bud)
    (hf : ∀ j, (f j : ℝ) ≤ (1 + (r j : ℝ) * (h j : ℝ) / D) * Bud)
    (hW : ((∑ j ∈ Finset.range n, r j * h j : ℕ) : ℝ) ≤ W) :
    ((∑ j ∈ Finset.range n, f j : ℕ) : ℝ) ≤ (n + W / D) * Bud := by
  push_cast at hW ⊢
  calc ∑ j ∈ Finset.range n, (f j : ℝ) ≤
        ∑ j ∈ Finset.range n, (1 + (r j : ℝ) * (h j : ℝ) / D) * Bud :=
        Finset.sum_le_sum fun j _ => hf j
    _ = (n + (∑ j ∈ Finset.range n, (r j : ℝ) * (h j : ℝ)) / D) * Bud := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_div]; simp
    _ ≤ (n + W / D) * Bud := by
        gcongr

/-- The entry time, cast and split into its pieces. -/
theorem sr2nr_neT_cast (m w s ew eB numJ a b c d I : ℕ) :
    ((sr2neT m w s ew eB numJ a b c d I : ℕ) : ℝ) =
      (a : ℝ) + b + c + d + ((sr2maDownSteps (2 ^ w) I : ℕ) : ℝ) +
        ((12 * w + 12 * s + 16 * min (eB - ew) (Nat.size numJ) + 3 * m + 300 : ℕ) : ℝ) := by
  unfold sr2neT; push_cast; ring

/-- Cast of the degree-table time. -/
theorem sr2nr_castT (Chb nR nI nJ lT a b : ℕ) :
    ((Chb * (nR * nI * 2 ^ a + nR * 2 ^ b + nR * nJ + lT + 1) : ℕ) : ℝ) =
      (Chb : ℝ) * ((nR : ℝ) * nI * (2 : ℝ) ^ a + nR * (2 : ℝ) ^ b + nR * nJ + lT + 1) := by
  push_cast; ring

/-- Cast of the band-loop time (after `sr2nr_nlT_eq`). -/
theorem sr2nr_castL (n CB nI nJ nR eT lT m x : ℕ) :
    ((n * (CB * (nI * nJ + nR * nJ + eT + lT + nR + 1) + m + 84) + x + 80 : ℕ) : ℝ) =
      (n : ℝ) * ((CB : ℝ) * ((nI : ℝ) * nJ + nR * nJ + eT + lT + nR + 1) + m + 84) + x + 80 := by
  push_cast; ring

/-- Cast of the overhead. -/
theorem sr2nr_castM (w s mn m : ℕ) :
    ((12 * w + 12 * s + 16 * mn + 3 * m + 300 : ℕ) : ℝ) =
      12 * (w : ℝ) + 12 * s + 16 * mn + 3 * m + 300 := by
  push_cast; ring

/-- Cast of the output pass. -/
theorem sr2nr_castD (w I : ℕ) :
    ((sr2maDownSteps (2 ^ w) I : ℕ) : ℝ) = 20 * (2 : ℝ) ^ w + 40 * (I : ℝ) + 20 := by
  unfold sr2maDownSteps; push_cast; ring

set_option maxHeartbeats 1000000 in
/-- **S1a-R. Rate of the node driver.** -/
theorem sr2nr_rate_done : stub_pi% @sr2nr_rate.stmt := by
  intro S L hset hF hbd ε hε m Cs Ks stH Ch Kh N0h hRH Chb CB stB Cb Kb N0b hRB
  obtain ⟨c, hc⟩ : ∃ c : ℕ, ∀ xs, S.dom xs → ∀ x ∈ xs, x ≤ c := by
    obtain ⟨B, hB⟩ := hbd
    exact ⟨⌈B⌉₊, fun xs hxs x hx => le_trans (hB xs hxs x hx) (Nat.le_ceil B)⟩
  refine ⟨((Cs : ℝ) * (2 * ((m : ℝ) * c + 2)) ^ Ks) + max Ch 0 + 134 * max Cb 0 +
    1000 * (Chb : ℝ) + 6000 * (CB : ℝ) + 10 * (m : ℝ) + 2000, Ks + Kh + Kb + 1,
    max (max N0h N0b) 1, by positivity, ?_⟩
  intro N es numR numI numJ w inst mask μ csr hN hdom hlen hpre ew eB s Kd0
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNh : N0h ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNb : N0b ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  -- rational facts of the state
  obtain ⟨par, t, ht, hinv⟩ := hset _ hdom
  have hσ : (0 : ℚ) < sr2LSlack := by sr2_slack
  obtain ⟨-, cRBkw, cRAw, cRA, cRB, cAB, cGR, -⟩ := hinv.setup_costs hσ ht
  obtain ⟨hd0, hk0, hdkw, hw3, hA34, hB34⟩ := hinv.strict hσ
  have hX0 := hinv.X_nonneg
  have hXw := hinv.X_le
  have hG0 := hinv.G_nonneg
  have hGw := hinv.G_lt
  have hF3 := hF _ hdom
  simp only [sr2fsF] at hF3
  set xs := es.map (srExchRate N) with hxs
  set st := S.st xs with hst
  set wo := S.w xs with hwo
  set dd := S.d xs with hdd
  have hR0 : 0 ≤ st.R := by linarith
  have hA0 : 0 ≤ st.A := by linarith
  have hB0 : 0 ≤ st.B := by linarith
  have hwo0 : 0 ≤ wo := le_trans hX0 hXw
  -- power helpers
  have hq : ∀ a b e : ℚ, a + b ≤ e → ((a : ℚ) : ℝ) + ((b : ℚ) : ℝ) ≤ ((e : ℚ) : ℝ) :=
    fun a b e h => by exact_mod_cast h
  have hpm : ∀ a b : ℚ, a ≤ b → (N : ℝ) ^ ((a : ℚ) : ℝ) ≤ (N : ℝ) ^ ((b : ℚ) : ℝ) :=
    fun a b h => sr2nrL_mono hN1 (by exact_mod_cast h)
  have hmul : ∀ a b : ℚ, (N : ℝ) ^ ((a : ℚ) : ℝ) * (N : ℝ) ^ ((b : ℚ) : ℝ) =
      (N : ℝ) ^ (((a + b : ℚ)) : ℝ) := fun a b => by rw [← Real.rpow_add hN0, Rat.cast_add]
  have hp0 : ∀ a : ℚ, 0 < (N : ℝ) ^ ((a : ℚ) : ℝ) := fun a => Real.rpow_pos_of_pos hN0 _
  set M := (N : ℝ) ^ (((sr2fsF st - dd : ℚ)) : ℝ) with hM
  set D := (N : ℝ) ^ (((sr2fsF st - wo : ℚ)) : ℝ) with hD
  have hFd : ∀ a : ℚ, a ≤ sr2fsF st - dd → (N : ℝ) ^ ((a : ℚ) : ℝ) ≤ M := fun a h => hpm _ _ h
  have hM1 : 1 ≤ M := sr2nrL_one_le hN1 (by
    have : (0 : ℚ) ≤ sr2fsF st - dd := by simp only [sr2fsF]; linarith
    exact_mod_cast this)
  have hDM : D ≤ M := hpm _ _ (by linarith)
  have hD0 : 0 < D := hp0 _
  -- sizes as powers
  obtain ⟨pR, pI, pJ, pcA, -, pw⟩ := hpre
  have sR : (numR : ℝ) ≤ 4 * (N : ℝ) ^ ((st.R : ℚ) : ℝ) := by
    have := sr2nrL_size hN1 hR0 pR; exact_mod_cast this
  have sI : (numI : ℝ) ≤ 4 * (N : ℝ) ^ ((st.A : ℚ) : ℝ) := by
    have h := pI.trans (Nat.mul_le_mul_left 4
      (srExpSizeExact_mono N (by linarith) (by linarith : st.A - st.X ≤ st.A)))
    have := sr2nrL_size hN1 hA0 h; exact_mod_cast this
  have sJ : (numJ : ℝ) ≤ 4 * (N : ℝ) ^ ((st.B : ℚ) : ℝ) := by
    have h := pJ.trans (Nat.mul_le_mul_left 4
      (srExpSizeExact_mono N (by linarith) (by linarith : st.B - st.G ≤ st.B)))
    have := sr2nrL_size hN1 hB0 h; exact_mod_cast this
  have scA : (inst.capA : ℝ) ≤ 4 * (N : ℝ) ^ ((st.A : ℚ) : ℝ) := by
    have := sr2nrL_size hN1 hA0 pcA; exact_mod_cast this
  have sw : ((2 ^ w : ℕ) : ℝ) ≤ 16 * (N : ℝ) ^ ((wo : ℚ) : ℝ) := by
    have := sr2nrL_size hN1 hwo0 pw; exact_mod_cast this
  have sew : ((2 ^ ew : ℕ) : ℝ) ≤ (N : ℝ) ^ ((wo : ℚ) : ℝ) := srExpSizeExact_le_rpow hN1 hwo0
  have sew' : (N : ℝ) ^ ((wo : ℚ) : ℝ) ≤ 4 * ((2 ^ ew : ℕ) : ℝ) := by
    have h := srExpSizeExact_ge_rpow hN1 hwo0
    have h4 : (2 : ℝ) ^ ((wo : ℝ) + 1) ≤ 4 := by
      have : (2 : ℝ) ^ ((wo : ℝ) + 1) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have h3 : ((wo : ℚ) : ℝ) < ((1 / 3 : ℚ) : ℝ) := Rat.cast_lt.mpr hw3
          norm_num at h3
          linarith)
      rwa [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] at this
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((wo : ℝ) + 1) := by positivity
    rw [one_div, inv_mul_le_iff₀ hpos] at h
    have h2 : (srExpSizeExact N wo : ℝ) = ((2 ^ ew : ℕ) : ℝ) := rfl
    rw [h2] at h
    have : 0 ≤ ((2 ^ ew : ℕ) : ℝ) := by positivity
    nlinarith
  have seB : ((2 ^ eB : ℕ) : ℝ) ≤ (N : ℝ) ^ ((st.B : ℚ) : ℝ) := srExpSizeExact_le_rpow hN1 hB0
  -- natural-number facts
  have n_ws : 2 ^ (w + s) ≤ 2 * 2 ^ w + 2 ^ ew := by
    have hws : w + s = max (w + 1) ew := Nat.add_sub_cancel' (le_max_of_le_left (by omega))
    rw [hws]
    rcases le_total (w + 1) ew with h | h
    · rw [max_eq_right h]; exact Nat.le_add_left _ _
    · rw [max_eq_left h, pow_succ]; exact le_trans (le_of_eq (by ring)) (Nat.le_add_right _ _)
  have n_eTot : csr.eOff numR ≤ numR * inst.capA := sr2nr_eOff_le csr numR le_rfl
  have n_lTot : csr.lOff (numR * numJ) ≤ numR * numJ * 2 ^ w := sr2nk_lOff_le csr _ le_rfl
  have n_kd : Kd0 * 2 ^ ew ≤ 2 ^ eB + 2 ^ ew := by
    have hK : Kd0 ≤ 2 ^ (eB - ew) := Nat.pow_le_pow_right (by norm_num) (min_le_left _ _)
    have := Nat.mul_le_mul_right (2 ^ ew) hK
    rw [← pow_add] at this
    rcases le_total ew eB with h | h
    · rw [Nat.sub_add_cancel h] at this; exact this.trans (Nat.le_add_right _ _)
    · rw [Nat.sub_eq_zero_of_le h, zero_add] at this; exact this.trans (Nat.le_add_left _ _)
  have n_work := sr2ne_band_work inst mask csr (sr2nk_kd0_pos ew eB numJ) (sr2nlN Kd0 numJ)
  have n_nb : sr2nlN Kd0 numJ ≤ Nat.size numJ + 1 := sr2ne_nbands_le (sr2nk_kd0_pos ew eB numJ)
  have n_size : Nat.size numJ ≤ srDyadicExpExact (Nat.log2 N) (st.B - st.G) + 3 := by
    apply Nat.size_le.mpr
    have : srExpSizeExact N (st.B - st.G) = 2 ^ srDyadicExpExact (Nat.log2 N) (st.B - st.G) := rfl
    rw [this] at pJ
    have := Nat.one_le_two_pow (n := srDyadicExpExact (Nat.log2 N) (st.B - st.G))
    rw [pow_add]; omega
  have n_w : w ≤ 2 ^ w := Nat.lt_two_pow_self.le
  have n_s : s ≤ ew + 1 := by
    show max (w + 1) ew - w ≤ ew + 1
    rcases le_total (w + 1) ew with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have n_ew : ew ≤ 2 ^ ew := Nat.lt_two_pow_self.le
  have n_min : min (eB - ew) (Nat.size numJ) ≤ 2 ^ eB := by
    have : eB < 2 ^ eB := Nat.lt_two_pow_self
    have := min_le_left (eB - ew) (Nat.size numJ); omega
  push_cast at sw sew sew' seB
  -- products of sizes, against `M`
  have hNe : ∀ a : ℚ, 0 ≤ (N : ℝ) ^ ((a : ℚ) : ℝ) := fun a => (hp0 a).le
  have t_ws : (2 : ℝ) ^ (w + s) ≤ 33 * (N : ℝ) ^ ((wo : ℚ) : ℝ) := by
    have : (2 : ℝ) ^ (w + s) ≤ 2 * (2 : ℝ) ^ w + (2 : ℝ) ^ ew := by exact_mod_cast n_ws
    linarith
  have t_RI := sr2nrL_mul hN1 (by positivity) (by positivity) (by norm_num) (by norm_num) sR sI
    (hq _ _ _ le_rfl)
  have t_RIws := sr2nrL_mul hN1 (by positivity) (by positivity) (by norm_num) (by norm_num) t_RI
    t_ws (hq _ _ _ le_rfl)
  have t_Rw := sr2nrL_mul hN1 (by positivity) (by positivity) (by norm_num) (by norm_num) sR sw
    (hq _ _ _ le_rfl)
  have t_RJ := sr2nrL_mul hN1 (by positivity) (by positivity) (by norm_num) (by norm_num) sR sJ
    (hq _ _ _ le_rfl)
  have t_IJ := sr2nrL_mul hN1 (by positivity) (by positivity) (by norm_num) (by norm_num) sI sJ
    (hq _ _ _ le_rfl)
  have t_RJw := sr2nrL_mul hN1 (by positivity) (by positivity) (by norm_num) (by norm_num) t_RJ
    sw (hq _ _ _ le_rfl)
  have t_RcA := sr2nrL_mul hN1 (by positivity) (by positivity) (by norm_num) (by norm_num) sR scA
    (hq _ _ _ le_rfl)
  have hFdF : ∀ a : ℚ, a ≤ st.R + st.A + st.B - dd → (N : ℝ) ^ ((a : ℚ) : ℝ) ≤ M :=
    fun a h => hFd a (by simp only [sr2fsF]; exact h)
  have m_RIws := hFdF (st.R + st.A + wo) (by linarith)
  have m_Rw := hFdF (st.R + wo) (by linarith)
  have m_RJ := hFdF (st.R + st.B) (by linarith)
  have m_IJ := hFdF (st.A + st.B) (by linarith)
  have m_RJw := hFdF (st.R + st.B + wo) (by linarith)
  have m_RA := hFdF (st.R + st.A) (by linarith)
  have m_R := hFdF st.R (by linarith)
  have m_wo := hFdF wo (by linarith)
  have m_B := hFdF st.B (by linarith)
  have r_lTot : (csr.lOff (numR * numJ) : ℝ) ≤ (numR : ℝ) * numJ * (2 : ℝ) ^ w := by
    exact_mod_cast n_lTot
  have r_eTot : (csr.eOff numR : ℝ) ≤ (numR : ℝ) * inst.capA := by exact_mod_cast n_eTot
  have b_l : (csr.lOff (numR * numJ) : ℝ) ≤ 256 * M := by linarith only [r_lTot, t_RJw, m_RJw]
  have b_e : (csr.eOff numR : ℝ) ≤ 16 * M := by linarith only [r_eTot, t_RcA, m_RA]
  have b_tab : (numR : ℝ) * numI * (2 : ℝ) ^ (w + s) + numR * (2 : ℝ) ^ w + numR * numJ +
      csr.lOff (numR * numJ) + 1 ≤ 1000 * M := by
    linarith only [t_RIws, m_RIws, t_Rw, m_Rw, t_RJ, m_RJ, b_l, hM1]
  have b_bld : (numI : ℝ) * numJ + numR * numJ + csr.eOff numR + csr.lOff (numR * numJ) + numR +
      1 ≤ 1000 * M := by
    linarith only [t_IJ, m_IJ, t_RJ, m_RJ, b_e, b_l, sR, m_R, hM1]
  -- the band reads: `eTot · Kd0 ≤ 128 D`
  have b_eK : (csr.eOff numR : ℝ) * (Kd0 : ℝ) ≤ 128 * D := by
    have e2 : (Kd0 : ℝ) * (2 : ℝ) ^ ew ≤ 2 * (N : ℝ) ^ ((st.B : ℚ) : ℝ) := by
      have h1 : (Kd0 : ℝ) * (2 : ℝ) ^ ew ≤ (2 : ℝ) ^ eB + (2 : ℝ) ^ ew := by exact_mod_cast n_kd
      have h2 := hpm wo st.B (by linarith)
      linarith only [h1, h2, seB, sew]
    have hDwo : D * (N : ℝ) ^ ((wo : ℚ) : ℝ) =
        (N : ℝ) ^ ((st.R + st.A : ℚ) : ℝ) * (N : ℝ) ^ ((st.B : ℚ) : ℝ) := by
      rw [hD, hmul, hmul]; congr 2; simp only [sr2fsF]; ring
    have e0 : 0 ≤ (csr.eOff numR : ℝ) * (Kd0 : ℝ) := by positivity
    have key : (csr.eOff numR : ℝ) * (Kd0 : ℝ) * (N : ℝ) ^ ((wo : ℚ) : ℝ) ≤
        128 * D * (N : ℝ) ^ ((wo : ℚ) : ℝ) := by
      calc (csr.eOff numR : ℝ) * (Kd0 : ℝ) * (N : ℝ) ^ ((wo : ℚ) : ℝ) ≤
            (csr.eOff numR : ℝ) * (Kd0 : ℝ) * (4 * (2 : ℝ) ^ ew) :=
            mul_le_mul_of_nonneg_left sew' e0
        _ = 4 * (csr.eOff numR : ℝ) * ((Kd0 : ℝ) * (2 : ℝ) ^ ew) := by ring
        _ ≤ 4 * (16 * (N : ℝ) ^ ((st.R + st.A : ℚ) : ℝ)) * (2 * (N : ℝ) ^ ((st.B : ℚ) : ℝ)) := by
            have := hNe (st.R + st.A)
            gcongr
            · linarith only [r_eTot, t_RcA]
        _ = 128 * (D * (N : ℝ) ^ ((wo : ℚ) : ℝ)) := by rw [hDwo]; ring
        _ = 128 * D * (N : ℝ) ^ ((wo : ℚ) : ℝ) := by ring
    exact le_of_mul_le_mul_right key (hp0 wo)
  -- the number of bands
  set Λ := Real.log (N : ℝ) + 1 with hΛ
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNr
  have hΛ1 : 1 ≤ Λ := by linarith
  have hlog2 := sr2nrL_log2_le hN1
  have b_n : ((sr2nlN Kd0 numJ : ℕ) : ℝ) ≤ 6 * Λ := by
    have hBG0 : 0 ≤ st.B - st.G := by linarith
    have h1 := srDyadicExpExact_le_mul (Nat.log2 N) hBG0
    have h3 : ((st.B - st.G : ℚ) : ℝ) ≤ 3 := by
      have : st.B - st.G ≤ 3 := by linarith
      exact_mod_cast this
    have h4 : (Nat.log2 N : ℝ) * ((st.B - st.G : ℚ) : ℝ) ≤ (Nat.log2 N : ℝ) * 3 :=
      mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    have h5 : ((sr2nlN Kd0 numJ : ℕ) : ℝ) ≤
        (srDyadicExpExact (Nat.log2 N) (st.B - st.G) : ℝ) + 4 := by
      have : sr2nlN Kd0 numJ ≤ srDyadicExpExact (Nat.log2 N) (st.B - st.G) + 4 := by omega
      exact_mod_cast this
    linarith only [h1, h4, h5, hlog2, hΛ, hlogN]
  -- the spec call
  have hes : ∀ e ∈ es, e ≤ c * (Nat.log2 N + 1) := by
    intro e he
    have h := hc xs hdom (srExchRate N e) (List.mem_map_of_mem he)
    unfold srExchRate at h
    have hL0 : (0 : ℚ) ≤ (Nat.log2 N : ℚ) := Nat.cast_nonneg _
    have hpos : (0 : ℚ) < max 1 (Nat.log2 N : ℚ) := lt_max_of_lt_left one_pos
    rw [div_le_iff₀ hpos] at h
    have : (e : ℚ) ≤ c * ((Nat.log2 N : ℚ) + 1) :=
      h.trans (mul_le_mul_of_nonneg_left (max_le (by linarith) (by linarith)) (Nat.cast_nonneg _))
    exact_mod_cast this
  have hsum : es.sum ≤ m * (c * (Nat.log2 N + 1)) := by
    have := List.sum_le_card_nsmul es _ hes
    rwa [hlen, smul_eq_mul] at this
  have hbase : Nat.log2 N + es.sum + 2 ≤ (m * c + 2) * (Nat.log2 N + 1) := by
    have e : (m * c + 2) * (Nat.log2 N + 1) = m * (c * (Nat.log2 N + 1)) + 2 * Nat.log2 N + 2 := by
      ring
    omega
  have b_sp : ((Cs * (Nat.log2 N + es.sum + 2) ^ Ks : ℕ) : ℝ) ≤
      (Cs : ℝ) * (2 * ((m : ℝ) * c + 2)) ^ Ks * Λ ^ Ks := by
    have h1 : ((Nat.log2 N + es.sum + 2 : ℕ) : ℝ) ≤ 2 * ((m : ℝ) * c + 2) * Λ := by
      have h0 : ((Nat.log2 N + es.sum + 2 : ℕ) : ℝ) ≤ ((m : ℝ) * c + 2) * ((Nat.log2 N : ℝ) + 1) := by
        exact_mod_cast hbase
      have hm0 : 0 ≤ (m : ℝ) * c + 2 := by positivity
      have : ((m : ℝ) * c + 2) * ((Nat.log2 N : ℝ) + 1) ≤ ((m : ℝ) * c + 2) * (2 * Λ) :=
        mul_le_mul_of_nonneg_left (by linarith only [hlog2, hΛ, hlogN]) hm0
      linarith only [h0, this]
    rw [Nat.cast_mul, Nat.cast_pow]
    calc (Cs : ℝ) * ((Nat.log2 N + es.sum + 2 : ℕ) : ℝ) ^ Ks ≤
          (Cs : ℝ) * (2 * ((m : ℝ) * c + 2) * Λ) ^ Ks := by gcongr
      _ = _ := by rw [mul_pow]; ring
  -- assembly
  have hE2 : 1 ≤ (N : ℝ) ^ (ε / 2) := sr2nrL_one_le hN1 (by linarith)
  have hEE : (N : ℝ) ^ (ε / 2) ≤ (N : ℝ) ^ ε := sr2nrL_mono hN1 (by linarith)
  set I := (srListSolsMasked inst mask).card with hI
  have hQ0 : 0 ≤ (I : ℝ) / D := div_nonneg (Nat.cast_nonneg _) hD0.le
  have hBud0 : 0 ≤ max Cb 0 * Λ ^ Kb * M * (N : ℝ) ^ (ε / 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (le_max_right _ _) (by positivity)) (by linarith))
      (by linarith)
  unfold sr2fsCost
  rw [Real.rpow_add hN0, sr2nr_neT_cast]
  refine sr2nrL_combine (n := ((sr2nlN Kd0 numJ : ℕ) : ℝ)) (E2 := (N : ℝ) ^ (ε / 2)) hΛ1 hM1 hE2
    hEE hQ0 (Nat.cast_nonneg _) b_n (by positivity) (le_max_right _ _) (le_max_right _ _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) b_sp ?_ ?_ ?_ ?_ ?_
  · exact (hRH N es hNh hdom).trans (sr2nr_budget_le S Ch Kh (ε / 2) hN1 xs)
  · rw [sr2nr_castT]
    exact mul_le_mul_of_nonneg_left b_tab (Nat.cast_nonneg _)
  · rw [sr2nr_nlT_eq]
    have hbandj : ∀ j, (stB N es (sr2nbReads inst mask (sr2nlLo Kd0 j) (sr2nlHi Kd0 j))
        (sr2nlHi Kd0 j) : ℝ) ≤
        (1 + (sr2nbReads inst mask (sr2nlLo Kd0 j) (sr2nlHi Kd0 j) : ℝ) *
          (sr2nlHi Kd0 j : ℝ) / D) * (max Cb 0 * Λ ^ Kb * M * (N : ℝ) ^ (ε / 2)) := by
      intro j
      refine (hRB N es _ _ hNb hdom).trans (mul_le_mul_of_nonneg_left
        (sr2nr_budget_le S Cb Kb (ε / 2) hN1 xs) ?_)
      exact add_nonneg zero_le_one (div_nonneg (by positivity) hD0.le)
    have hW : ((∑ j ∈ Finset.range (sr2nlN Kd0 numJ),
        sr2nbReads inst mask (sr2nlLo Kd0 j) (sr2nlHi Kd0 j) * sr2nlHi Kd0 j : ℕ) : ℝ) ≤
        (csr.eOff numR : ℝ) * (Kd0 : ℝ) + 2 * (I : ℝ) := by exact_mod_cast n_work
    have hb := sr2nr_bands (f := fun j => stB N es
      (sr2nbReads inst mask (sr2nlLo Kd0 j) (sr2nlHi Kd0 j)) (sr2nlHi Kd0 j)) hD0 hBud0 hbandj hW
    beta_reduce at hb
    have hWD : ((csr.eOff numR : ℝ) * (Kd0 : ℝ) + 2 * (I : ℝ)) / D ≤ 128 + 2 * ((I : ℝ) / D) := by
      rw [add_div]
      have h1 : (csr.eOff numR : ℝ) * (Kd0 : ℝ) / D ≤ 128 := (div_le_iff₀ hD0).mpr b_eK
      have h2 : 2 * (I : ℝ) / D = 2 * ((I : ℝ) / D) := by ring
      linarith only [h1, h2]
    have hWn := mul_le_mul_of_nonneg_left b_bld (Nat.cast_nonneg CB : (0 : ℝ) ≤ CB)
    have hn0 : (0 : ℝ) ≤ (sr2nlN Kd0 numJ : ℝ) := Nat.cast_nonneg _
    have hfin := mul_le_mul_of_nonneg_right
      (by linarith only [hWD] : (sr2nlN Kd0 numJ : ℝ) + ((csr.eOff numR : ℝ) * (Kd0 : ℝ) +
        2 * (I : ℝ)) / D ≤ (sr2nlN Kd0 numJ : ℝ) + 128 + 2 * ((I : ℝ) / D)) hBud0
    have hnW := mul_le_mul_of_nonneg_left hWn hn0
    rw [sr2nr_castL]
    linarith only [hb, hfin, hnW]
  · rw [sr2nr_castD]
    have hI' : (I : ℝ) = (I : ℝ) / D * D := by field_simp
    have h1 : (I : ℝ) / D * D ≤ (I : ℝ) / D * M := mul_le_mul_of_nonneg_left hDM hQ0
    linarith only [sw, m_wo, hI', h1, hM1]
  · rw [sr2nr_castM]
    have r_w : (w : ℝ) ≤ (2 : ℝ) ^ w := by exact_mod_cast n_w
    have r_s : (s : ℝ) ≤ ew + 1 := by exact_mod_cast n_s
    have r_ew : (ew : ℝ) ≤ (2 : ℝ) ^ ew := by exact_mod_cast n_ew
    have r_min : ((min (eB - ew) (Nat.size numJ) : ℕ) : ℝ) ≤ (2 : ℝ) ^ eB := by
      exact_mod_cast n_min
    have hmM : (m : ℝ) ≤ m * M := le_mul_of_one_le_right (Nat.cast_nonneg _) hM1
    linarith only [r_w, r_s, r_ew, r_min, sw, sew, seB, m_wo, m_B, hM1, hmM]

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
# S1a-H: polynomial need of the tiled histogram (`ModSr2StepNodeHistNeed`)

`PolyNeedN (sr2nhmNeed need_IP)` from `PolyNeedN need_IP`: the incidence-product parameters
`sr2nhlPars τ Q` at `τ = sr2nhTau R I J` are bounded by `2^τ ≤ R + 1` (`sr2nhk_side`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2nhn_incSize (τ Q : ℕ) : incSize ⟨2, 2, 2, 1, 1, 1⟩ τ Q ≤ 4 * 4 ^ τ * Q + 1 := by
  simp only [incSize, one_pow, mul_one]
  have e : (2 : ℕ) ^ τ * 2 ^ τ = 4 ^ τ := by rw [← mul_pow]; norm_num
  rw [e]
  have : 4 ^ τ * (2 * Q - 1) ≤ 4 ^ τ * (2 * Q) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  nlinarith

/-- The product of the incidence-product parameters. -/
theorem sr2nhn_pars_prod (τ Q : ℕ) :
    ((sr2nhlPars τ Q).map (· + 1)).prod =
      3456 * ((τ + 1) * (Q + 1) * (incSize ⟨2, 2, 2, 1, 1, 1⟩ τ Q + 1)) := by
  simp only [sr2nhlPars, incUsPars, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  ring

theorem sr2nhn_pars_le {τ Q U : ℕ} (hτ : 2 ^ τ ≤ U) (hQ : Q + 1 ≤ U) :
    ((sr2nhlPars τ Q).map (· + 1)).prod≤ 20736 * U ^ 5 := by
  rw [sr2nhn_pars_prod]
  have hτ1 : τ + 1 ≤ U := (Nat.lt_two_pow_self (n := τ)).trans_le hτ
  have h4 : 4 ^ τ ≤ U * U := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * τ = τ + τ by ring, pow_add]
    exact Nat.mul_le_mul hτ hτ
  have hs := sr2nhn_incSize τ Q
  have hU : 1 ≤ U := (Nat.one_le_two_pow).trans hτ
  have hs' : incSize ⟨2, 2, 2, 1, 1, 1⟩ τ Q + 1 ≤ 6 * (U * U * U) := by
    have : 4 * 4 ^ τ * Q ≤ 4 * (U * U) * U := by gcongr; omega
    have : 1 ≤ U * U * U := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  calc 3456 * ((τ + 1) * (Q + 1) * (incSize ⟨2, 2, 2, 1, 1, 1⟩ τ Q + 1))
      ≤ 3456 * (U * U * (6 * (U * U * U))) := by gcongr
    _ = 20736 * U ^ 5 := by ring

/-- **The need is polynomial.** -/
theorem sr2nhn_poly {need_IP : List ℕ → Need} (hIP : PolyNeedN need_IP) :
    PolyNeedN (sr2nhmNeed need_IP) := by
  obtain ⟨s, k, hk⟩ := hIP
  set KA := 5 * k + 4 with hKA
  set c := 2 ^ s * 20736 ^ k with hc
  set Ct := 2000 + 3 * c with hCt
  refine ⟨Ct, KA, fun ps => ?_⟩
  set U := (ps.map (· + 1)).prod with hU
  have hU1 : 1 ≤ U := by have := Light.one_le_polyBound 0 1 ps; simpa [polyBound] using this
  have hg : ∀ i, ps.getD i 0 + 1 ≤ U := sr2lcmN_getD_le ps
  have hPK : ∀ a, a ≤ KA → U ^ a ≤ U ^ KA := fun a ha => Nat.pow_le_pow_right hU1 ha
  have hpb : polyBound Ct KA ps = 2 ^ Ct * U ^ KA := rfl
  have hCt2 : Ct ≤ 2 ^ Ct := (Nat.lt_two_pow_self).le
  set R := ps.getD 1 0
  set I := ps.getD 2 0
  set J := ps.getD 3 0
  set Q := ps.getD 4 0
  have hR : R + 1 ≤ U := hg 1
  have hI : I + 1 ≤ U := hg 2
  have hJ : J + 1 ≤ U := hg 3
  have hQ : Q + 1 ≤ U := hg 4
  obtain ⟨-, hsm, -⟩ := sr2nhk_side R I J
  have hτ : 2 ^ sr2nhTau R I J ≤ U := hsm.trans (by omega)
  have hP := sr2nhn_pars_le hτ hQ
  -- the callee need
  have hn : ∀ x, x ≤ polyBound s k (sr2nhlPars (sr2nhTau R I J) Q) → x ≤ c * U ^ KA := by
    intro x hx
    refine hx.trans ?_
    simp only [polyBound]
    calc 2 ^ s * ((sr2nhlPars (sr2nhTau R I J) Q).map (· + 1)).prod ^ k
        ≤ 2 ^ s * (20736 * U ^ 5) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP _)
      _ = c * U ^ (5 * k) := by rw [hc, mul_pow, ← pow_mul]; ring
      _ ≤ c * U ^ KA := Nat.mul_le_mul_left _ (hPK _ (by omega))
  obtain ⟨n1, n2, n3⟩ := hk (sr2nhlPars (sr2nhTau R I J) Q)
  have w1 := hn _ n1; have w2 := hn _ n2; have w3 := hn _ n3
  have hUK : 1 ≤ U ^ KA := Nat.one_le_pow _ _ hU1
  have hU2 : U ^ 2 ≤ U ^ KA := hPK 2 (by omega)
  have hU4 : U ^ 4 ≤ U ^ KA := hPK 4 (by omega)
  have hU1' : U ≤ U ^ KA := by simpa using hPK 1 (by omega)
  have hW : sr2nhcW R I J Q ≤ 1100 * U ^ KA := by
    unfold sr2nhcW
    have : R + I + J + 4 ≤ 4 * U := by omega
    have : (R + I + J + 4) ^ 2 ≤ (4 * U) ^ 2 := Nat.pow_le_pow_left this 2
    have : (4 * U) ^ 2 = 16 * U ^ 2 := by ring
    omega
  have hL : sr2nhcLay R I J Q ≤ 17 * U ^ KA := by
    unfold sr2nhcLay
    have h1 : (R + 1) * (I + 1) * (J + 1) * Q ≤ U * U * U * U := by gcongr <;> omega
    have h2 : U * U * U * U = U ^ 4 := by ring
    calc 16 * ((R + 1) * (I + 1) * (J + 1)) * Q + 1 = 16 * ((R + 1) * (I + 1) * (J + 1) * Q) + 1 := by
          ring
      _ ≤ 16 * U ^ 4 + 1 := by rw [← h2]; omega
      _ ≤ 17 * U ^ KA := by omega
  have hB : ∀ x, x ≤ 1100 * U ^ KA + c * U ^ KA → x ≤ polyBound Ct KA ps := by
    intro x hx
    rw [hpb]
    refine hx.trans ?_
    have : 1100 * U ^ KA + c * U ^ KA ≤ Ct * U ^ KA := by
      rw [hCt]; nlinarith
    exact this.trans (Nat.mul_le_mul_right _ hCt2)
  simp only [sr2nhmNeed]
  refine ⟨hB _ (show sr2nhcW R I J Q + (need_IP (sr2nhlPars (sr2nhTau R I J) Q)).word ≤ _ by omega),
    hB _ (show sr2nhcLay R I J Q + (need_IP (sr2nhlPars (sr2nhTau R I J) Q)).cells ≤ _ by omega),
    hB _ (show (need_IP (sr2nhlPars (sr2nhTau R I J) Q)).depth + 3 ≤ _ by omega)⟩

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
# S1a-H: the histogram rate (`ModSr2StepNodeHistDone`)

`sr2nh_hist_rate_done : type_of% @sr2nh_hist_rate`. The steps are the supremum of
`sr2nhcSteps T_IP R I J Q + 20` over the sizes `Sr2NodePre` allows (`sr2nhdBox`); each tuple costs
at most `3·36125·(40000 + 60 C)·N^{F−d+ε}` (`sr2nhk_real`, then one tile-shape term per side,
`sr2nhr_term`, `sr2nhr_exp`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- `m^{-p} ≤ a^{-p} + b^{-p} + c^{-p}` for `m = min(R, I, J) + 1`. -/
theorem sr2nhd_min (R I J : ℕ) {p : ℝ} :
    (((min (min R I) J : ℕ) : ℝ) + 1) ^ (-p) ≤
      ((R : ℝ) + 1) ^ (-p) + ((I : ℝ) + 1) ^ (-p) + ((J : ℝ) + 1) ^ (-p) := by
  have h1 : 0 ≤ ((R : ℝ) + 1) ^ (-p) := by positivity
  have h2 : 0 ≤ ((I : ℝ) + 1) ^ (-p) := by positivity
  have h3 : 0 ≤ ((J : ℝ) + 1) ^ (-p) := by positivity
  rcases min_choice (min R I) J with hm | hm <;> rw [hm]
  · rcases min_choice R I with hm' | hm' <;> rw [hm'] <;> linarith
  · linarith

/-- One tile shape: `u v t·u^{-p}·q^{1+e} ≤ 36125 N^E`. -/
theorem sr2nhd_shape {N x y z w0 u v t qq p e E : ℝ} (hN : 1 ≤ N) (hu : 1 ≤ u)
    (hu' : u ≤ 5 * N ^ x) (hv : 1 ≤ v) (hv' : v ≤ 5 * N ^ y) (ht : 1 ≤ t) (ht' : t ≤ 5 * N ^ z)
    (hq : 1 ≤ qq) (hq' : qq ≤ 17 * N ^ w0) (hp0 : 0 ≤ 1 - p) (hp1 : 1 - p ≤ 1) (he : 0 ≤ e)
    (he1 : e ≤ 1) (hE : x * (1 - p) + y + z + w0 * (1 + e) ≤ E) :
    u * v * t * u ^ (-p) * qq ^ (1 + e) ≤ 36125 * N ^ E := by
  have hu0 : 0 < u := by linarith
  have e1 : u * v * t * u ^ (-p) * qq ^ (1 + e) = u ^ (1 - p) * v * t * qq ^ (1 + e) := by
    rw [sub_eq_add_neg, Real.rpow_add hu0, Real.rpow_one]; ring
  rw [e1]
  refine (sr2nhr_term hN hu hu' hv hv' ht ht' hq hq' hp0 hp1 he he1).trans ?_
  gcongr

/-- The sum of the three shapes. -/
theorem sr2nhd_tuple {N r ax bg w0 p e E : ℝ} {R I J Q : ℕ} (hN : 1 ≤ N)
    (hR : (R : ℝ) + 1 ≤ 5 * N ^ r) (hI : (I : ℝ) + 1 ≤ 5 * N ^ ax) (hJ : (J : ℝ) + 1 ≤ 5 * N ^ bg)
    (hQ : (Q : ℝ) + 1 ≤ 17 * N ^ w0) (hp0 : 0 ≤ 1 - p) (hp1 : 1 - p ≤ 1) (he : 0 ≤ e)
    (he1 : e ≤ 1)
    (hER : r * (1 - p) + ax + bg + w0 * (1 + e) ≤ E)
    (hEI : ax * (1 - p) + r + bg + w0 * (1 + e) ≤ E)
    (hEJ : bg * (1 - p) + r + ax + w0 * (1 + e) ≤ E) :
    ((R : ℝ) + 1) * ((I : ℝ) + 1) * ((J : ℝ) + 1) * (((min (min R I) J : ℕ) : ℝ) + 1) ^ (-p) *
      ((Q : ℝ) + 1) ^ (1 + e) ≤ 3 * 36125 * N ^ E := by
  have ha : (1 : ℝ) ≤ (R : ℝ) + 1 := by simp
  have hb : (1 : ℝ) ≤ (I : ℝ) + 1 := by simp
  have hc : (1 : ℝ) ≤ (J : ℝ) + 1 := by simp
  have hq : (1 : ℝ) ≤ (Q : ℝ) + 1 := by simp
  have s1 := sr2nhd_shape hN ha hR hb hI hc hJ hq hQ hp0 hp1 he he1 hER
  have s2 := sr2nhd_shape hN hb hI ha hR hc hJ hq hQ hp0 hp1 he he1 hEI
  have s3 := sr2nhd_shape hN hc hJ ha hR hb hI hq hQ hp0 hp1 he he1 hEJ
  have hm := sr2nhd_min R I J (p := p)
  have h0 : 0 ≤ ((R : ℝ) + 1) * ((I : ℝ) + 1) * ((J : ℝ) + 1) * ((Q : ℝ) + 1) ^ (1 + e) := by
    positivity
  calc ((R : ℝ) + 1) * ((I : ℝ) + 1) * ((J : ℝ) + 1) * (((min (min R I) J : ℕ) : ℝ) + 1) ^ (-p) *
        ((Q : ℝ) + 1) ^ (1 + e)
      = (((R : ℝ) + 1) * ((I : ℝ) + 1) * ((J : ℝ) + 1) * ((Q : ℝ) + 1) ^ (1 + e)) *
        (((min (min R I) J : ℕ) : ℝ) + 1) ^ (-p) := by ring
    _ ≤ (((R : ℝ) + 1) * ((I : ℝ) + 1) * ((J : ℝ) + 1) * ((Q : ℝ) + 1) ^ (1 + e)) *
        (((R : ℝ) + 1) ^ (-p) + ((I : ℝ) + 1) ^ (-p) + ((J : ℝ) + 1) ^ (-p)) :=
        mul_le_mul_of_nonneg_left hm h0
    _ = ((R : ℝ) + 1) * ((I : ℝ) + 1) * ((J : ℝ) + 1) * ((R : ℝ) + 1) ^ (-p) * ((Q : ℝ) + 1) ^ (1 + e) +
        ((I : ℝ) + 1) * ((R : ℝ) + 1) * ((J : ℝ) + 1) * ((I : ℝ) + 1) ^ (-p) * ((Q : ℝ) + 1) ^ (1 + e) +
        ((J : ℝ) + 1) * ((R : ℝ) + 1) * ((I : ℝ) + 1) * ((J : ℝ) + 1) ^ (-p) *
          ((Q : ℝ) + 1) ^ (1 + e) := by ring
    _ ≤ 3 * 36125 * N ^ E := by linarith

/-- A size of a node call in reals. -/
theorem sr2nhd_size {N n c : ℕ} {r : ℚ} (hN : 1 ≤ N) (hr : 0 ≤ r)
    (h : n ≤ c * srExpSizeExact N r) : (n : ℝ) + 1 ≤ ((c : ℝ) + 1) * (N : ℝ) ^ (r : ℝ) := by
  have h1 : (n : ℝ) ≤ (c : ℝ) * (srExpSizeExact N r : ℝ) := by exact_mod_cast h
  have h2 : (1 : ℝ) ≤ (srExpSizeExact N r : ℝ) := by exact_mod_cast srExpSizeExact_pos N r
  have h3 := srExpSizeExact_le_rpow hN hr
  have hc : (0 : ℝ) ≤ c := by positivity
  nlinarith

/-- **Per-tuple rate.** -/
theorem sr2nhd_rate {T_IP : List ℕ → ℕ} {C ε ε' : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (he0 : 0 ≤ ε')
    (he1 : ε' ≤ 1 / 4) (he2 : ε' ≤ ε / 3)
    (hT : ∀ τ Q : ℕ, (T_IP (sr2nhlPars τ Q) : ℝ) ≤
      C * (2 : ℝ) ^ ((τ : ℝ) * (9 / 4 + ε')) * ((Q : ℝ) + 1) ^ (1 + ε'))
    {s : Sr2Lists} {parent w d k t : ℚ} (hinv : Sr2StateInv sr2LSlack s parent w d k t)
    (ht : 0 ≤ t) {N R I J Q : ℕ} (hN : 1 ≤ N) (hR : R ≤ 4 * srExpSizeExact N s.R)
    (hI : I ≤ 4 * srExpSizeExact N (s.A - s.X)) (hJ : J ≤ 4 * srExpSizeExact N (s.B - s.G))
    (hQ : Q ≤ 16 * srExpSizeExact N w) :
    ((sr2nhcSteps T_IP R I J Q + 20 : ℕ) : ℝ) ≤
      (3 * 36125 * (40000 + 60 * C) + 20) * (N : ℝ) ^ (((sr2fsF s - d : ℚ) : ℝ) + ε) := by
  obtain ⟨c1, -, -, c4, -, -, c7, -⟩ := hinv.setup_costs sr2LSlack_pos ht
  obtain ⟨hd, hk, hdkw, hw3, hA, hB⟩ := hinv.strict sr2LSlack_pos
  have hX0 := hinv.X_nonneg; have hXw := hinv.X_le
  have hG0 := hinv.G_nonneg; have hGw := hinv.G_lt
  have qR : 0 ≤ s.R := by linarith
  have qI : 0 ≤ s.A - s.X := by linarith
  have qJ : 0 ≤ s.B - s.G := by linarith
  have qw : 0 ≤ w := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have zR := sr2nhd_size hN qR hR
  have zI := sr2nhd_size hN qI hI
  have zJ := sr2nhd_size hN qJ hJ
  have zQ := sr2nhd_size hN qw hQ
  push_cast at zR zI zJ zQ
  norm_num at zR zI zJ zQ
  -- the exponents
  have rset : ((s.R + s.A + s.B - s.X - s.G - 3 / 4 * min (min s.R (s.A - s.X)) (s.B - s.G) + w
      : ℚ) : ℝ) < ((s.R + s.A + s.B - d : ℚ) : ℝ) := by exact_mod_cast c1
  push_cast at rset
  have rX0 : (0 : ℝ) ≤ s.X := by exact_mod_cast hX0
  have rG0 : (0 : ℝ) ≤ s.G := by exact_mod_cast hG0
  have rd : (0 : ℝ) < d := by exact_mod_cast hd
  have rdw : (d : ℝ) < w := by exact_mod_cast (show d < w by linarith)
  have rw3 : (w : ℝ) < 1 / 3 := by
    have := (Rat.cast_lt (K := ℝ)).mpr hw3; push_cast at this; linarith
  have rR0 : (0 : ℝ) ≤ s.R := by exact_mod_cast qR
  have rI0 : (0 : ℝ) ≤ (s.A : ℝ) - s.X := by exact_mod_cast qI
  have rJ0 : (0 : ℝ) ≤ (s.B : ℝ) - s.G := by exact_mod_cast qJ
  set j : ℝ := min (min (s.R : ℝ) ((s.A : ℝ) - s.X)) ((s.B : ℝ) - s.G) with hj
  have hj0 : 0 ≤ j := le_min (le_min rR0 rI0) rJ0
  have hjR : j ≤ s.R := (min_le_left _ _).trans (min_le_left _ _)
  have hjI : j ≤ (s.A : ℝ) - s.X := (min_le_left _ _).trans (min_le_right _ _)
  have hjJ : j ≤ (s.B : ℝ) - s.G := min_le_right _ _
  have hset' : (s.R : ℝ) + s.A + s.B - s.X - s.G - 3 / 4 * j + w < s.R + s.A + s.B - d := rset
  have eE : ((sr2fsF s - d : ℚ) : ℝ) + ε = (s.R : ℝ) + s.A + s.B - d + ε := by
    simp only [sr2fsF]; push_cast; ring
  have x1 := sr2nhr_exp rX0 rG0 rd rdw rw3 hj0 hjR hset' hε he0 he1 he2
  have x2 := sr2nhr_exp rX0 rG0 rd rdw rw3 hj0 hjI hset' hε he0 he1 he2
  have x3 := sr2nhr_exp rX0 rG0 rd rdw rw3 hj0 hjJ hset' hε he0 he1 he2
  set E : ℝ := ((sr2fsF s - d : ℚ) : ℝ) + ε with hE
  have hE0 : 0 ≤ E := by
    have : ((s.R + s.A : ℚ) : ℝ) < ((s.R + s.A + s.B - d : ℚ) : ℝ) := by
      exact_mod_cast (show s.R + s.A < s.R + s.A + s.B - d by linarith)
    push_cast at this
    have := (Rat.cast_lt (K := ℝ)).mpr hA
    push_cast at this
    linarith
  set p : ℝ := 3 / 4 - ε' with hp
  have hp0 : 0 ≤ 1 - p := by linarith
  have hp1 : 1 - p ≤ 1 := by linarith
  have tup := sr2nhd_tuple (r := (s.R : ℝ)) (ax := (s.A : ℝ) - s.X) (bg := (s.B : ℝ) - s.G)
    (w0 := (w : ℝ)) (p := p) (e := ε') (E := E) (R := R) (I := I) (J := J) (Q := Q) hN1 zR zI zJ zQ
    hp0 hp1 he0 (by linarith)
    (by rw [eE]; have : (s.R : ℝ) * (1 - p) = s.R * (1 / 4 + ε') := by rw [hp]; ring
        rw [this]; linarith)
    (by rw [eE]; have : ((s.A : ℝ) - s.X) * (1 - p) = ((s.A : ℝ) - s.X) * (1 / 4 + ε') := by
          rw [hp]; ring
        rw [this]; linarith)
    (by rw [eE]; have : ((s.B : ℝ) - s.G) * (1 - p) = ((s.B : ℝ) - s.G) * (1 / 4 + ε') := by
          rw [hp]; ring
        rw [this]; linarith)
  have hreal := sr2nhk_real hC he0 he1 hT R I J Q
  have hNE : 1 ≤ (N : ℝ) ^ E := Real.one_le_rpow hN1 hE0
  have hK : 0 ≤ 40000 + 60 * C := by linarith
  push_cast
  calc (sr2nhcSteps T_IP R I J Q : ℝ) + 20
      ≤ (40000 + 60 * C) * (((R : ℝ) + 1) * ((I : ℝ) + 1) * ((J : ℝ) + 1) *
          (((min (min R I) J : ℕ) : ℝ) + 1) ^ (-p) * ((Q : ℝ) + 1) ^ (1 + ε')) + 20 := by
        rw [hp]; linarith
    _ ≤ (40000 + 60 * C) * (3 * 36125 * (N : ℝ) ^ E) + 20 * (N : ℝ) ^ E := by
        gcongr; linarith
    _ = (3 * 36125 * (40000 + 60 * C) + 20) * (N : ℝ) ^ E := by ring

/-- The size tuples `(numR, numI, numJ, 2^w)` that `Sr2NodePre` allows. -/
def sr2nhdBox (N : ℕ) (s : Sr2Lists) (wo : ℚ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  Finset.range (4 * srExpSizeExact N s.R + 1) ×ˢ
    (Finset.range (4 * srExpSizeExact N (s.A - s.X) + 1) ×ˢ
      (Finset.range (4 * srExpSizeExact N (s.B - s.G) + 1) ×ˢ
        Finset.range (16 * srExpSizeExact N wo + 1)))

/-- **S1a-H. Masked read-degree histogram**, proved. -/
theorem sr2nh_hist_rate_done : stub_pi% @sr2nh_hist_rate.stmt := by
  intro S L m _har _hspec hset ε hε
  set ε' : ℝ := min (1 / 4) (ε / 3) with hε'
  have he0 : 0 < ε' := lt_min (by norm_num) (by linarith)
  have he1 : ε' ≤ 1 / 4 := min_le_left _ _
  have he2 : ε' ≤ ε / 3 := min_le_right _ _
  obtain ⟨P_IP, iIP, T_IP, need_IP, hIP, hNeed, C, hC, hT⟩ := sr2nhk_ip he0
  let f : ℕ × ℕ × ℕ × ℕ → ℕ := fun t => sr2nhcSteps T_IP t.1 t.2.1 t.2.2.1 t.2.2.2 + 20
  refine ⟨1, P_IP ++ sr2nhmTail P_IP.length iIP, P_IP.length + 5,
    fun N es => (sr2nhdBox N (S.st (es.map (srExchRate N))) (S.w (es.map (srExchRate N)))).sup f,
    sr2nhmNeed need_IP, 3 * 36125 * (40000 + 60 * C) + 20, 0, le_rfl, by positivity,
    sr2nhn_poly hNeed, ?_, ?_⟩
  · intro R lim dp N es numR numI numJ w inst eyMask μ csr EY H _hN _hdom hpre hEY hbelow hok
    obtain ⟨h1, h2, h3, -, -, h6⟩ := hpre
    refine Meets.mono (sr2nhm_meets hIP R lim dp N es inst eyMask μ csr EY H hEY hbelow hok) ?_
      (fun _ _ h => h)
    exact Finset.le_sup (f := f) (b := (numR, numI, numJ, 2 ^ w))
      (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h1), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h2), Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h3), Finset.mem_range.mpr (Nat.lt_succ_of_le h6)⟩⟩⟩)
  · intro N es hN hdom
    obtain ⟨parent, t, ht, hinv⟩ := hset _ hdom
    have hne : (sr2nhdBox N (S.st (es.map (srExchRate N))) (S.w (es.map (srExchRate N)))).Nonempty :=
      ⟨(0, 0, 0, 0), by simp [sr2nhdBox]⟩
    obtain ⟨b, hb, hbe⟩ := Finset.exists_mem_eq_sup _ hne f
    simp only [hbe, sr2stBudget, pow_zero, mul_one]
    obtain ⟨b1, b2, b3, b4⟩ := b
    simp only [sr2nhdBox, Finset.mem_product, Finset.mem_range] at hb
    exact sr2nhd_rate (R := b1) (I := b2) (J := b3) (Q := b4) hC hε he0.le he1 he2 hT hinv ht hN
      (by omega) (by omega) (by omega)
      (by omega)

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
# Shared-rows 2.8532298: phase greedy, edge records and bucket lists (`ModSr2LayCoreRamPhaseRec`)

`sr2lcpRecBody iK`: one pass over the edge table. For edge `p = (v', j, v, a, τ)` it writes the
record `EA[6p ..] = (ca, cb, qlo, qhi, HBr, wt)` with `ca = PCL[v·nP + a]`,
`cb = PCL[v'·nP + POOL[j]]`, `qlo/qhi = LOFF[v'·numJ + j (+1)]`, `HBr = HB + (v·numJ + j)·WQ` and
`wt = W[key(cls[τ])]` (`0` if `τ ≥ |cls|`), then pushes `p` on the list of `m = max(ca, cb)`:
`NXT[p] := HEAD[m]; HEAD[m] := p`.
Args `[0 EDG, 1 CLS, 2 nb, 3 np, 4 B, 5 PCL, 6 nP, 7 POOL, 8 LOFF, 9 numJ, 10 HB, 11 WQ, 12 W,
13 EA, 14 HEAD, 15 NXT]`; temps `16 p, 17 base, 18 v', 19 j, 20 v, 21 a, 22 τ, 23 ca, 24 cb,
25 6p + EA, 26 wt, 27 key, 28 m, 29 idx`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## Bucket lists -/

/-- The edges `p < n` with `f p = c`, newest first. -/
def sr2lcpBk (f : ℕ → ℕ) (n c : ℕ) : List ℕ := ((List.range n).filter (fun p => f p = c)).reverse

theorem sr2lcpBk_succ (f : ℕ → ℕ) (n c : ℕ) :
    sr2lcpBk f (n + 1) c = if f n = c then n :: sr2lcpBk f n c else sr2lcpBk f n c := by
  unfold sr2lcpBk
  rw [List.range_succ, List.filter_append, List.reverse_append]
  by_cases h : f n = c <;> simp [h]

theorem sr2lcpBk_mem (f : ℕ → ℕ) (n c p : ℕ) : p ∈ sr2lcpBk f n c ↔ p < n ∧ f p = c := by
  simp [sr2lcpBk]

theorem sr2lcpBk_nodup (f : ℕ → ℕ) (n c : ℕ) : (sr2lcpBk f n c).Nodup := by
  unfold sr2lcpBk
  exact List.nodup_reverse.mpr ((List.nodup_range).filter _)

/-! ## Part A: the record words 0–4 -/

def sr2lcpRecA : Stmt :=
  .set 17 (v 0 +' k 1 +' k 5 *' v 16) ;;
  .set 18 (M (v 17)) ;; .set 19 (M (v 17 +' k 1)) ;; .set 20 (M (v 17 +' k 2)) ;;
  .set 21 (M (v 17 +' k 3)) ;; .set 22 (M (v 17 +' k 4)) ;;
  .set 25 (v 13 +' k 6 *' v 16) ;;
  .set 23 (M (v 5 +' v 20 *' v 6 +' v 21)) ;;
  .set 24 (M (v 5 +' v 18 *' v 6 +' M (v 7 +' v 19))) ;;
  .store (v 25) (v 23) ;;
  .store (v 25 +' k 1) (v 24) ;;
  .set 29 (v 8 +' v 18 *' v 9 +' v 19) ;;
  .store (v 25 +' k 2) (M (v 29)) ;;
  .store (v 25 +' k 3) (M (v 29 +' k 1)) ;;
  .store (v 25 +' k 4) (v 10 +' (v 20 *' v 9 +' v 19) *' v 11)

set_option maxHeartbeats 2000000 in
theorem sr2lcpRecA_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ}
    {EDG PCL nP POOL LOFF numJ HB WQ EA p : ℕ} {vp j vr a τ ca cb pj qlo qhi : ℕ}
    (h0 : loc 0 = EDG) (h5 : loc 5 = PCL) (h6 : loc 6 = nP) (h7 : loc 7 = POOL) (h8 : loc 8 = LOFF)
    (h9 : loc 9 = numJ) (h10 : loc 10 = HB) (h11 : loc 11 = WQ) (h13 : loc 13 = EA)
    (h16 : loc 16 = p)
    (m0 : μ (EDG + 1 + 5 * p) = vp) (m1 : μ (EDG + 1 + 5 * p + 1) = j)
    (m2 : μ (EDG + 1 + 5 * p + 2) = vr) (m3 : μ (EDG + 1 + 5 * p + 3) = a)
    (m4 : μ (EDG + 1 + 5 * p + 4) = τ)
    (mca : μ (PCL + vr * nP + a) = ca) (mpj : μ (POOL + j) = pj)
    (mcb : μ (PCL + vp * nP + pj) = cb)
    (mlo : μ (LOFF + vp * numJ + j) = qlo) (mhi : μ (LOFF + vp * numJ + j + 1) = qhi)
    (bE : EDG + 1 + 5 * p + 5 ≤ EA) (bA : PCL + vr * nP + a < EA) (bP : POOL + j < EA)
    (bB : PCL + vp * nP + pj < EA) (bL : LOFF + vp * numJ + j + 1 < EA)
    (bJ : vr * numJ + j ≤ lim.space) (bH : HB + (vr * numJ + j) * WQ ≤ lim.space) (bEA : EA + 6 * p + 6 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h6w : (6 : ℤ) ≤ lim.word) :
    Ends lim P d sr2lcpRecA ⟨loc, μ⟩ 200 fun σ =>
      (∀ r, r < 17 → σ.loc r = loc r) ∧ σ.loc 22 = τ ∧ σ.loc 23 = ca ∧ σ.loc 24 = cb ∧
      σ.loc 25 = ((EA + 6 * p : ℕ) : ℤ) ∧
      σ.mem (EA + 6 * p) = ca ∧ σ.mem (EA + 6 * p + 1) = cb ∧ σ.mem (EA + 6 * p + 2) = qlo ∧
      σ.mem (EA + 6 * p + 3) = qhi ∧ σ.mem (EA + 6 * p + 4) = ((HB + (vr * numJ + j) * WQ : ℕ) : ℤ) ∧
      ∀ b, (b < EA + 6 * p ∨ EA + 6 * p + 5 ≤ b) → σ.mem b = μ b := by
  unfold sr2lcpRecA
  have hle : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hsw
  have hc : ∀ c : ℕ, c ≤ 6 → ((c : ℕ) : ℤ) ≤ lim.word := fun c hc => by
    have : ((c : ℕ) : ℤ) ≤ 6 := by exact_mod_cast hc
    omega
  refine sr_setThen ((EDG + 1 + 5 * p : ℕ) : ℤ) ?_
    (sr_gv_addN (sr_gv_addN (sr_gv_var h0) (sr_gv_const (c := 1) (hc 1 (by omega)))
      (hle _ (by omega)))
      (sr_gv_mulN (a := 5) (b := p) (sr_gv_const (hc 5 (by omega))) (sr_gv_var h16)
        (hle _ (by omega))) (hle _ (by omega))) (by light_time)
  set l1 := Function.update loc 17 ((EDG + 1 + 5 * p : ℕ) : ℤ) with hl1
  have g17 : ∀ c : ℕ, c ≤ 4 → SrGives lim ⟨l1, μ⟩ (v 17 +' k c) ((EDG + 1 + 5 * p + c : ℕ) : ℤ) :=
    fun c hc' => sr_gv_addN (a := EDG + 1 + 5 * p) (sr_gv_var (by simp [hl1]))
      (sr_gv_const (hc c (by omega))) (hle _ (by omega))
  refine sr_setThen (vp : ℤ) ?_ (sr_gv_load (sr_gv_var (w := ((EDG + 1 + 5 * p : ℕ) : ℤ))
    (by simp [hl1])) (by omega) m0) (by light_time)
  set l2 := Function.update l1 18 (vp : ℤ) with hl2
  have g17' : ∀ c : ℕ, c ≤ 4 → SrGives lim ⟨l2, μ⟩ (v 17 +' k c) ((EDG + 1 + 5 * p + c : ℕ) : ℤ) :=
    fun c hc' => sr_gv_addN (a := EDG + 1 + 5 * p) (sr_gv_var (by simp [hl2, hl1]))
      (sr_gv_const (hc c (by omega))) (hle _ (by omega))
  refine sr_setThen (j : ℤ) ?_ (sr_gv_load (g17' 1 (by omega)) (by omega) (by
    show μ _ = _; exact m1)) (by light_time)
  set l3 := Function.update l2 19 (j : ℤ) with hl3
  have g17'' : ∀ c : ℕ, c ≤ 4 → SrGives lim ⟨l3, μ⟩ (v 17 +' k c) ((EDG + 1 + 5 * p + c : ℕ) : ℤ) :=
    fun c hc' => sr_gv_addN (a := EDG + 1 + 5 * p) (sr_gv_var (by simp [hl3, hl2, hl1]))
      (sr_gv_const (hc c (by omega))) (hle _ (by omega))
  refine sr_setThen (vr : ℤ) ?_ (sr_gv_load (g17'' 2 (by omega)) (by omega) (by
    show μ _ = _; exact m2)) (by light_time)
  set l4 := Function.update l3 20 (vr : ℤ) with hl4
  refine sr_setThen (a : ℤ) ?_ (sr_gv_load (sr_gv_addN (a := EDG + 1 + 5 * p)
    (sr_gv_var (by simp [hl4, hl3, hl2, hl1])) (sr_gv_const (c := 3) (hc 3 (by omega)))
    (hle _ (by omega))) (by omega) (by show μ _ = _; exact m3)) (by light_time)
  set l5 := Function.update l4 21 (a : ℤ) with hl5
  refine sr_setThen (τ : ℤ) ?_ (sr_gv_load (sr_gv_addN (a := EDG + 1 + 5 * p)
    (sr_gv_var (by simp [hl5, hl4, hl3, hl2, hl1])) (sr_gv_const (c := 4) (hc 4 (by omega)))
    (hle _ (by omega))) (by omega) (by show μ _ = _; exact m4)) (by light_time)
  set l6 := Function.update l5 22 (τ : ℤ) with hl6
  refine sr_setThen ((EA + 6 * p : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var (by simp [hl6, hl5, hl4, hl3,
    hl2, hl1, h13])) (sr_gv_mulN (a := 6) (b := p) (sr_gv_const (hc 6 (by omega)))
      (sr_gv_var (by simp [hl6, hl5, hl4, hl3, hl2, hl1, h16])) (hle _ (by omega)))
    (hle _ (by omega))) (by light_time)
  set l7 := Function.update l6 25 ((EA + 6 * p : ℕ) : ℤ) with hl7
  have e5 : l7 5 = PCL := by simp [hl7, hl6, hl5, hl4, hl3, hl2, hl1, h5]
  have e6 : l7 6 = nP := by simp [hl7, hl6, hl5, hl4, hl3, hl2, hl1, h6]
  have e7 : l7 7 = POOL := by simp [hl7, hl6, hl5, hl4, hl3, hl2, hl1, h7]
  have e18 : l7 18 = vp := by simp [hl7, hl6, hl5, hl4, hl3, hl2]
  have e19 : l7 19 = j := by simp [hl7, hl6, hl5, hl4, hl3]
  have e20 : l7 20 = vr := by simp [hl7, hl6, hl5, hl4]
  have e21 : l7 21 = a := by simp [hl7, hl6, hl5]
  refine sr_setThen (ca : ℤ) ?_ (sr_gv_load (sr_gv_addN (sr_gv_addN (sr_gv_var e5)
    (sr_gv_mulN (sr_gv_var e20) (sr_gv_var e6) (hle _ (by omega))) (hle _ (by omega)))
    (sr_gv_var e21) (hle _ (by omega))) (by omega) mca) (by light_time)
  set l8 := Function.update l7 23 (ca : ℤ) with hl8
  refine sr_setThen (cb : ℤ) ?_ (sr_gv_load (sr_gv_addN (sr_gv_addN
    (sr_gv_var (by simp [hl8, e5]))
    (sr_gv_mulN (sr_gv_var (by simp [hl8, e18])) (sr_gv_var (by simp [hl8, e6])) (hle _ (by omega)))
      (hle _ (by omega)))
    (sr_gv_load (sr_gv_addN (sr_gv_var (by simp [hl8, e7])) (sr_gv_var (by simp [hl8, e19]))
      (hle _ (by omega))) (by omega) mpj) (hle _ (by omega))) (by omega) mcb) (by light_time)
  set l9 := Function.update l8 24 (cb : ℤ) with hl9
  have g25 : SrGives lim ⟨l9, μ⟩ (v 25) ((EA + 6 * p : ℕ) : ℤ) := sr_gv_var (by simp [hl9, hl8, hl7])
  refine sr_storeThen (EA + 6 * p) (ca : ℤ) ?_ ⟨g25, sr_gv_var (by simp [hl9, hl8]), by omega⟩
    (by light_time)
  set μ1 := Function.update μ (EA + 6 * p) (ca : ℤ) with hμ1
  refine sr_storeThen (EA + 6 * p + 1) (cb : ℤ) ?_ ⟨sr_gv_addN (sr_gv_var (by simp [hl9, hl8, hl7]))
    (sr_gv_const (c := 1) (hc 1 (by omega))) (hle _ (by omega)), sr_gv_var (by simp [hl9]),
    by omega⟩ (by light_time)
  set μ2 := Function.update μ1 (EA + 6 * p + 1) (cb : ℤ) with hμ2
  have hlow2 : ∀ b, b < EA → μ2 b = μ b := fun b hb => by
    rw [hμ2, hμ1, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  refine sr_setThen ((LOFF + vp * numJ + j : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_addN
    (sr_gv_var (by simp [hl9, hl8, hl7, hl6, hl5, hl4, hl3, hl2, hl1, h8]))
    (sr_gv_mulN (sr_gv_var (by simp [hl9, hl8, e18])) (sr_gv_var (by simp [hl9, hl8, hl7, hl6, hl5,
      hl4, hl3, hl2, hl1, h9])) (hle _ (by omega))) (hle _ (by omega)))
    (sr_gv_var (by simp [hl9, hl8, e19])) (hle _ (by omega))) (by light_time)
  set l10 := Function.update l9 29 ((LOFF + vp * numJ + j : ℕ) : ℤ) with hl10
  have g25' : ∀ c : ℕ, c ≤ 4 → SrGives lim ⟨l10, μ2⟩ (v 25 +' k c) ((EA + 6 * p + c : ℕ) : ℤ) :=
    fun c hc' => sr_gv_addN (a := EA + 6 * p) (sr_gv_var (by simp [hl10, hl9, hl8, hl7]))
      (sr_gv_const (hc c (by omega))) (hle _ (by omega))
  refine sr_storeThen (EA + 6 * p + 2) (qlo : ℤ) ?_ ⟨g25' 2 (by omega), sr_gv_load
    (a := LOFF + vp * numJ + j) (sr_gv_var (by simp [hl10])) (by omega) (by show μ2 _ = _; rw [hlow2 _ (by omega)]; exact mlo),
    by omega⟩ (by light_time)
  set μ3 := Function.update μ2 (EA + 6 * p + 2) (qlo : ℤ) with hμ3
  refine sr_storeThen (EA + 6 * p + 3) (qhi : ℤ) ?_ ⟨g25' 3 (by omega), sr_gv_load
    (sr_gv_addN (a := LOFF + vp * numJ + j) (sr_gv_var (by simp [hl10]))
      (sr_gv_const (c := 1) (hc 1 (by omega))) (hle _ (by omega))) (by omega)
    (by show μ3 _ = _; rw [hμ3, Function.update_of_ne (by omega), hlow2 _ (by omega)]; exact mhi),
    by omega⟩ (by light_time)
  set μ4 := Function.update μ3 (EA + 6 * p + 3) (qhi : ℤ) with hμ4
  have hHBle : (vr * numJ + j) * WQ ≤ lim.space := by omega
  refine sr_store (EA + 6 * p + 4) ((HB + (vr * numJ + j) * WQ : ℕ) : ℤ) ?_ ⟨g25' 4 (by omega),
    sr_gv_addN (sr_gv_var (by simp [hl10, hl9, hl8, hl7, hl6, hl5, hl4, hl3, hl2, hl1, h10]))
      (sr_gv_mulN (sr_gv_addN (sr_gv_mulN (sr_gv_var (by simp [hl10, hl9, hl8, e20]))
        (sr_gv_var (by simp [hl10, hl9, hl8, hl7, hl6, hl5, hl4, hl3, hl2, hl1, h9]))
        (hle _ (by omega)))
        (sr_gv_var (by simp [hl10, hl9, hl8, e19])) (hle _ bJ))
        (sr_gv_var (by simp [hl10, hl9, hl8, hl7, hl6, hl5, hl4, hl3, hl2, hl1, h11]))
        (hle _ hHBle)) (hle _ (by omega)), by omega⟩ (by light_time)
  refine ⟨fun r hr => ?_, by simp [hl10, hl9, hl8, hl7, hl6], by simp [hl10, hl9, hl8],
    by simp [hl10, hl9], by simp [hl10, hl9, hl8, hl7], ?_, ?_, ?_, ?_, by simp, fun b hb => ?_⟩
  · simp [hl10, hl9, hl8, hl7, hl6, hl5, hl4, hl3, hl2, hl1, Function.update_of_ne (show r ≠ 17 by omega),
      Function.update_of_ne (show r ≠ 18 by omega), Function.update_of_ne (show r ≠ 19 by omega),
      Function.update_of_ne (show r ≠ 20 by omega), Function.update_of_ne (show r ≠ 21 by omega),
      Function.update_of_ne (show r ≠ 22 by omega), Function.update_of_ne (show r ≠ 23 by omega),
      Function.update_of_ne (show r ≠ 24 by omega), Function.update_of_ne (show r ≠ 25 by omega),
      Function.update_of_ne (show r ≠ 29 by omega)]
  · simp only [hμ4, hμ3, hμ2, hμ1]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  · simp only [hμ4, hμ3, hμ2]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_self]
  · simp only [hμ4, hμ3]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  · simp only [hμ4]
    rw [Function.update_of_ne (by omega), Function.update_self]
  · simp only [hμ4, hμ3, hμ2, hμ1]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]

/-! ## Part B: the weight word -/

def sr2lcpRecB (iK : ℕ) : Stmt :=
  .ite (v 22 <' M (v 1))
    (.call iK [v 1 +' k 1 +' (k 1 +' v 2) *' v 22, v 2, v 3, v 4] 27 ;; .set 26 (M (v 12 +' v 27)))
    (.set 26 (k 0)) ;;
  .store (v 25 +' k 5) (v 26)

/-- The weight of tuple index `τ`: `W[key(cls[τ])]`, `0` outside the class table. -/
def sr2lcpRecWt (np B : ℕ) (Wv : ℕ → ℕ) (cls : List (ℕ × List ℕ)) (τ : ℕ) : ℕ :=
  ((cls[τ]?).map fun κ => Wv (sr2lcpKeyOf np B κ)).getD 0

set_option maxHeartbeats 2000000 in
theorem sr2lcpRecB_ends {lim : Limits} {P : Program} {d iK : ℕ} {loc μ : ℕ → ℤ}
    {CLS nb np B W e τ : ℕ} (cls : List (ℕ × List ℕ)) (Wv : ℕ → ℕ)
    (hPK : P[iK]? = some sr2lcpKeyBody)
    (h1 : loc 1 = CLS) (h2 : loc 2 = nb) (h3 : loc 3 = np) (h4 : loc 4 = B) (h12 : loc 12 = W)
    (h22 : loc 22 = τ) (h25 : loc 25 = e)
    (hC : μ CLS = (cls.length : ℤ))
    (hCq : ∀ τ (hτ : τ < cls.length), μ (CLS + 1 + (1 + nb) * τ) = ((cls[τ]).1 : ℤ) ∧
      (cls[τ]).2.length = nb ∧
      ∀ r (hr : r < (cls[τ]).2.length), μ (CLS + 1 + (1 + nb) * τ + 1 + r) = ((cls[τ]).2[r] : ℤ))
    (hcb : ∀ κ ∈ cls, κ.1 < np ∧ ∀ s ∈ κ.2, s < B) (hB : 1 < B)
    (hW : ∀ kk < np * B ^ nb, μ (W + kk) = (Wv kk : ℤ))
    (hCsp : CLS + 1 + (1 + nb) * cls.length ≤ lim.space) (hWsp : W + np * B ^ nb ≤ lim.space)
    (heW : e + 5 < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (h6w : (6 : ℤ) ≤ lim.word)
    (hwk : ((np * B ^ (nb + 1) : ℕ) : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Ends lim P d (sr2lcpRecB iK) ⟨loc, μ⟩ (sr2lcpKeyTime nb + 60) fun σ =>
      (∀ r, r ≠ 26 → r ≠ 27 → σ.loc r = loc r) ∧
      σ.mem (e + 5) = (sr2lcpRecWt np B Wv cls τ : ℤ) ∧
      ∀ b, b ≠ e + 5 → σ.mem b = μ b := by
  unfold sr2lcpRecB
  have hle : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hsw
  have hc : ∀ c : ℕ, c ≤ 6 → ((c : ℕ) : ℤ) ≤ lim.word := fun c hc => by
    have : ((c : ℕ) : ℤ) ≤ 6 := by exact_mod_cast hc
    omega
  have hCs : CLS < lim.space := by omega
  refine sr_next (Q1 := fun σ => (∀ r, r ≠ 26 → r ≠ 27 → σ.loc r = loc r) ∧
      σ.loc 26 = (sr2lcpRecWt np B Wv cls τ : ℤ) ∧ σ.mem = μ) (sr2lcpKeyTime nb + 50)
    (Ends.ite (sr2lcpKeyTime nb + 40) ⟨trivial, ⟨trivial, by simp [h1]; try omega,
        by simp [h1]; try omega⟩⟩ (fun hcnd => ?_) (fun hcnd => ?_) (by light_time))
    (by omega) ?_
  · have hτ : τ < cls.length := by
      simp [Cond.Holds, Expr.val, h1, h22, hC] at hcnd; exact_mod_cast hcnd
    set κ := cls[τ] with hκ
    have hκm : κ ∈ cls := List.getElem_mem hτ
    obtain ⟨hpop, hdig⟩ := hcb κ hκm
    obtain ⟨c0, clen, cdig⟩ := hCq τ hτ
    rw [← hκ] at c0 clen cdig
    have hCB : CLS + 1 + (1 + nb) * τ + 1 + nb ≤ CLS + 1 + (1 + nb) * cls.length := by
      have : (1 + nb) * τ + (1 + nb) ≤ (1 + nb) * cls.length := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hτ
      omega
    have hKM := sr2lcpKey_meets (lim := lim) (P := P) (d := d + 1) (iK := iK) (μ := μ)
      (CB := CLS + 1 + (1 + nb) * τ) (nb := nb) (np := np) (B := B) κ hPK clen hpop hB hdig c0
      (fun r hr => by
        have := cdig r (by omega)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact this)
      (by omega) hsw hwk
    have gCB : SrGives lim ⟨loc, μ⟩ (v 1 +' k 1 +' (k 1 +' v 2) *' v 22)
        ((CLS + 1 + (1 + nb) * τ : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_addN (sr_gv_var h1) (sr_gv_const (c := 1) (hc 1 (by omega)))
        (hle _ (by omega)))
        (sr_gv_mulN (sr_gv_addN (sr_gv_const (c := 1) (hc 1 (by omega))) (sr_gv_var h2)
          (hle _ (by omega))) (sr_gv_var h22) (hle _ (by omega))) (hle _ (by omega))
    refine Ends.callThen hKM (fun r μ' hR => ?_)
      ⟨by simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨gCB.1, (sr_gv_var (w := (nb : ℤ)) h2).1, (sr_gv_var (w := (np : ℤ)) h3).1,
            (sr_gv_var (w := (B : ℤ)) h4).1⟩,
       by simp only [List.map_cons, List.map_nil, gCB.2]
          simp [Expr.val, h2, h3, h4]⟩ (by omega)
      (by simp only [List.map_cons, List.map_nil, Expr.cost, List.sum_cons, List.sum_nil]; omega)
    obtain ⟨hr, hμ'⟩ := hR
    subst hr hμ'
    set key := sr2lcpKeyOf np B κ with hkey
    have hkNK : key < np * B ^ nb := by
      have := sr2lcp_keyOf_lt (np := np) (B := B) (κ := κ) hpop hB hdig
      rw [clen] at this; exact this
    have hwt : sr2lcpRecWt np B Wv cls τ = Wv key := by
      simp [sr2lcpRecWt, List.getElem?_eq_getElem hτ, hκ, hkey]
    refine sr_set ((Wv key : ℕ) : ℤ) ⟨fun r h26 h27 => ?_, by simp [hwt], rfl⟩
      (sr_gv_load (sr_gv_addN (a := W) (b := key) (sr_gv_var (by simp [Function.update_of_ne
        (show (12 : ℕ) ≠ 27 by omega), h12])) (sr_gv_var (by simp)) (hle _ (by omega)))
        (by omega) (hW key hkNK)) (by light_time)
    simp [Function.update_of_ne h26, Function.update_of_ne h27]
  · have hτ : ¬ τ < cls.length := by
      intro h; apply hcnd
      simp [Cond.Holds, Expr.val, h1, h22, hC]; exact_mod_cast h
    have hwt : sr2lcpRecWt np B Wv cls τ = 0 := by
      simp [sr2lcpRecWt, List.getElem?_eq_none (by omega : cls.length ≤ τ)]
    refine sr_set ((0 : ℕ) : ℤ) ⟨fun r h26 h27 => ?_, by simp [hwt], rfl⟩
      (sr_gv_const (hc 0 (by omega))) (by light_time)
    simp [Function.update_of_ne h26]
  · rintro ⟨l1, μ1⟩ ⟨hl, h26, hm⟩
    dsimp only at hl h26 hm
    subst μ1
    refine sr_store (e + 5) _ ⟨fun r h26 h27 => hl r h26 h27, by simp, fun b hb => by
        simp [Function.update_of_ne hb]⟩
      ⟨sr_gv_addN (a := e) (sr_gv_var (by rw [hl 25 (by omega) (by omega), h25]))
        (sr_gv_const (c := 5) (hc 5 (by omega))) (hle _ (by omega)), sr_gv_var h26, heW⟩
      (by light_time)

/-! ## Part C: the bucket push -/

def sr2lcpRecC : Stmt :=
  .ite (v 23 <' v 24) (.set 28 (v 24)) (.set 28 (v 23)) ;;
  .store (v 15 +' v 16) (M (v 14 +' v 28)) ;;
  .store (v 14 +' v 28) (v 16)

set_option maxHeartbeats 1000000 in
theorem sr2lcpRecC_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ}
    {HEAD NXT p ca cb : ℕ}
    (h14 : loc 14 = HEAD) (h15 : loc 15 = NXT) (h16 : loc 16 = p) (h23 : loc 23 = ca)
    (h24 : loc 24 = cb)
    (hH : HEAD + max ca cb < lim.space) (hN : NXT + p < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    Ends lim P d sr2lcpRecC ⟨loc, μ⟩ 30 fun σ =>
      (∀ r, r ≠ 28 → σ.loc r = loc r) ∧
      σ.mem = Function.update (Function.update μ (NXT + p) (μ (HEAD + max ca cb)))
        (HEAD + max ca cb) (p : ℤ) := by
  unfold sr2lcpRecC
  have hle : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hsw
  refine sr_next (Q1 := fun σ => σ.loc = Function.update loc 28 ((max ca cb : ℕ) : ℤ) ∧ σ.mem = μ) 10
    (Ends.ite 3 ⟨trivial, trivial⟩ (fun hcnd => ?_) (fun hcnd => ?_) (by light_time))
    (by omega) ?_
  · have : ca < cb := by simp [Cond.Holds, Expr.val, h23, h24] at hcnd; exact_mod_cast hcnd
    exact sr_set (cb : ℤ) ⟨by rw [max_eq_right this.le], rfl⟩ (sr_gv_var h24) (by light_time)
  · have : cb ≤ ca := by
      simp [Cond.Holds, Expr.val, h23, h24] at hcnd; exact_mod_cast hcnd
    exact sr_set (ca : ℤ) ⟨by rw [max_eq_left this], rfl⟩ (sr_gv_var h23) (by light_time)
  · rintro ⟨l1, μ1⟩ ⟨hl, hm⟩
    dsimp only at hl hm
    subst l1 μ1
    have gH : SrGives lim ⟨Function.update loc 28 ((max ca cb : ℕ) : ℤ), μ⟩ (v 14 +' v 28)
        ((HEAD + max ca cb : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var (by simp [h14])) (sr_gv_var (by simp)) (hle _ (by omega))
    refine sr_storeThen (NXT + p) (μ (HEAD + max ca cb)) ?_
      ⟨sr_gv_addN (sr_gv_var (by simp [h15])) (sr_gv_var (by simp [h16])) (hle _ (by omega)),
        sr_gv_load gH (by omega) rfl, hN⟩ (by light_time)
    refine sr_store (HEAD + max ca cb) (p : ℤ) ⟨fun r hr => by simp [Function.update_of_ne hr], rfl⟩
      ⟨sr_gv_addN (sr_gv_var (by simp [h14])) (sr_gv_var (by simp)) (hle _ (by omega)),
        sr_gv_var (by simp [h16]), hH⟩ (by light_time)

/-! ## The pass -/

def sr2lcpRecBody (iK : ℕ) : Stmt :=
  Stmt.for 16 (M (v 0)) (sr2lcpRecA ;; sr2lcpRecB iK ;; sr2lcpRecC)

/-- Time of the pass. -/
def sr2lcpRecTime (nb E : ℕ) : ℕ := E * (sr2lcpKeyTime nb + 300) + 10

/-- The later class of edge `p`. -/
def sr2lcpRecMx {numR numJ nP : ℕ} (pcl : Fin numR × Fin nP → ℕ) (π : Fin numJ → Fin nP)
    (lst : List (Sr2lcEdge numR numJ nP)) (p : ℕ) : ℕ :=
  if hp : p < lst.length then max (pcl (lst[p].2.2.1, lst[p].2.2.2)) (pcl (lst[p].1, π lst[p].2.1))
  else 0

/-- The record of edge `q`. -/
def Sr2lcpRecOK {numR numJ nP : ℕ} (μ : ℕ → ℤ) (EA numJ' HB WQ np B : ℕ) (pcl : Fin numR × Fin nP → ℕ)
    (π : Fin numJ → Fin nP) (lo : ℕ → ℕ) (Wv : ℕ → ℕ) (etup : Sr2lcEdge numR numJ nP → ℕ)
    (cls : List (ℕ × List ℕ)) (x : Sr2lcEdge numR numJ nP) (q : ℕ) : Prop :=
  μ (EA + 6 * q) = (pcl (x.2.2.1, x.2.2.2) : ℤ) ∧ μ (EA + 6 * q + 1) = (pcl (x.1, π x.2.1) : ℤ) ∧
    μ (EA + 6 * q + 2) = (lo (x.1.val * numJ' + x.2.1.val) : ℤ) ∧
    μ (EA + 6 * q + 3) = (lo (x.1.val * numJ' + x.2.1.val + 1) : ℤ) ∧
    μ (EA + 6 * q + 4) = ((HB + (x.2.2.1.val * numJ' + x.2.1.val) * WQ : ℕ) : ℤ) ∧
    μ (EA + 6 * q + 5) = (sr2lcpRecWt np B Wv cls (etup x) : ℤ)

set_option maxHeartbeats 4000000 in
theorem sr2lcpRec_meets {numR numJ nP : ℕ} {lim : Limits} {P : Program} {d iR iK : ℕ} {μ : ℕ → ℤ}
    {EDG CLS nb np B PCL POOL LOFF HB WQ W EA HEAD NXT V : ℕ}
    (etup : Sr2lcEdge numR numJ nP → ℕ) (cls : List (ℕ × List ℕ))
    (lst : List (Sr2lcEdge numR numJ nP)) (pcl : Fin numR × Fin nP → ℕ) (π : Fin numJ → Fin nP)
    (lo : ℕ → ℕ) (Wv : ℕ → ℕ)
    (hP : P[iR]? = some (sr2lcpRecBody iK)) (hPK : P[iK]? = some sr2lcpKeyBody)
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
    (hW : ∀ kk < np * B ^ nb, μ (W + kk) = (Wv kk : ℤ))
    (hpcl : ∀ (vr : Fin numR) (a : Fin nP), μ (PCL + vr.val * nP + a.val) = (pcl (vr, a) : ℤ) ∧
      PCL + vr.val * nP + a.val < EA)
    (hpclV : ∀ x ∈ lst, pcl (x.2.2.1, x.2.2.2) < V ∧ pcl (x.1, π x.2.1) < V)
    (hpool : ∀ j : Fin numJ, μ (POOL + j.val) = ((π j).val : ℤ))
    (hlo : ∀ idx ≤ numR * numJ, μ (LOFF + idx) = (lo idx : ℤ))
    (hhead : ∀ c < V, μ (HEAD + c) = -1)
    (hHEAD : HEAD = EA + 6 * lst.length) (hNXT : NXT = HEAD + V)
    (bE : EDG + 1 + 5 * lst.length ≤ EA) (bC : CLS + 1 + (1 + nb) * cls.length ≤ EA)
    (bP : POOL + numJ ≤ EA) (bL : LOFF + numR * numJ + 1 ≤ EA)
    (bW : W + np * B ^ nb ≤ EA ∨ NXT + lst.length ≤ W)
    (hspN : NXT + lst.length ≤ lim.space) (hspW : W + np * B ^ nb ≤ lim.space)
    (hspH : HB + numR * numJ * WQ ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h6w : (6 : ℤ) ≤ lim.word)
    (hwk : ((np * B ^ (nb + 1) : ℕ) : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Meets lim P iR d [(EDG : ℤ), (CLS : ℤ), (nb : ℤ), (np : ℤ), (B : ℤ), (PCL : ℤ), (nP : ℤ),
        (POOL : ℤ), (LOFF : ℤ), (numJ : ℤ), (HB : ℤ), (WQ : ℤ), (W : ℤ), (EA : ℤ), (HEAD : ℤ),
        (NXT : ℤ)] μ (sr2lcpRecTime nb lst.length) fun _ μ' =>
      (∀ q (hq : q < lst.length), Sr2lcpRecOK μ' EA numJ HB WQ np B pcl π lo Wv etup cls lst[q] q) ∧
      (∀ c < V, Sr2lcpLL μ' NXT (μ' (HEAD + c)) (sr2lcpBk (sr2lcpRecMx pcl π lst) lst.length c)) ∧
      ∀ b, (b < EA ∨ NXT + lst.length ≤ b) → μ' b = μ b := by
  refine Meets.of_body hP ?_
  unfold sr2lcpRecBody sr2lcpRecTime
  set E := lst.length with hEdef
  set f := sr2lcpRecMx pcl π lst with hf
  set args : List ℤ := [(EDG : ℤ), (CLS : ℤ), (nb : ℤ), (np : ℤ), (B : ℤ), (PCL : ℤ), (nP : ℤ),
    (POOL : ℤ), (LOFF : ℤ), (numJ : ℤ), (HB : ℤ), (WQ : ℤ), (W : ℤ), (EA : ℤ), (HEAD : ℤ),
    (NXT : ℤ)] with hargs
  have hle : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hsw
  let I (j : ℕ) (σ : State) : Prop :=
    (∀ r < 16, σ.loc r = frame args r) ∧
    (∀ q (hq : q < E), q < j → Sr2lcpRecOK σ.mem EA numJ HB WQ np B pcl π lo Wv etup cls lst[q] q) ∧
    (∀ c < V, Sr2lcpLL σ.mem NXT (σ.mem (HEAD + c)) (sr2lcpBk f j c)) ∧
    ∀ b, (b < EA ∨ NXT + E ≤ b) → σ.mem b = μ b
  have hEs : E ≤ lim.space := by omega
  refine Ends.for I E (sr2lcpKeyTime nb + 290)
    ⟨fun r hr => by simp [Function.update_of_ne (show r ≠ 16 by omega)], fun q _ hq => absurd hq (by omega),
     fun c hc => by simp [sr2lcpBk, hhead c hc, Sr2lcpLL], fun _ _ => rfl⟩ ?_
    (fun σ _ h => ⟨fun q hq => h.2.1 q hq hq, h.2.2.1, h.2.2.2⟩) ?_ (hle _ hEs) (by
      simp only [Expr.cost]
      have := Nat.mul_le_mul_left E (show 1 + 1 + (sr2lcpKeyTime nb + 290) + 7 ≤ sr2lcpKeyTime nb + 300
        by omega)
      generalize sr2lcpKeyTime nb = K at this ⊢
      clear * - this
      nlinarith)
  · rintro j ⟨lj, μj⟩ hj h16 ⟨hl, hrec, hll, hout⟩
    dsimp only at hl hrec hll hout h16
    have hmj : ∀ b < EA, μj b = μ b := fun b hb => hout b (Or.inl hb)
    have e : ∀ r (hr : r < 16), lj r = args.getD r 0 := fun r hr => hl r hr
    have e0 : lj 0 = EDG := by simpa [hargs] using e 0 (by omega)
    have e1 : lj 1 = CLS := by simpa [hargs] using e 1 (by omega)
    have e2 : lj 2 = nb := by simpa [hargs] using e 2 (by omega)
    have e3 : lj 3 = np := by simpa [hargs] using e 3 (by omega)
    have e4 : lj 4 = B := by simpa [hargs] using e 4 (by omega)
    have e5 : lj 5 = PCL := by simpa [hargs] using e 5 (by omega)
    have e6 : lj 6 = nP := by simpa [hargs] using e 6 (by omega)
    have e7 : lj 7 = POOL := by simpa [hargs] using e 7 (by omega)
    have e8 : lj 8 = LOFF := by simpa [hargs] using e 8 (by omega)
    have e9 : lj 9 = numJ := by simpa [hargs] using e 9 (by omega)
    have e10 : lj 10 = HB := by simpa [hargs] using e 10 (by omega)
    have e11 : lj 11 = WQ := by simpa [hargs] using e 11 (by omega)
    have e12 : lj 12 = W := by simpa [hargs] using e 12 (by omega)
    have e13 : lj 13 = EA := by simpa [hargs] using e 13 (by omega)
    have e14 : lj 14 = HEAD := by simpa [hargs] using e 14 (by omega)
    have e15 : lj 15 = NXT := by simpa [hargs] using e 15 (by omega)
    set x := lst[j] with hx
    obtain ⟨m0, m1, m2, m3, m4⟩ := hEq j hj
    rw [← hx] at m0 m1 m2 m3 m4
    have hvr := x.2.2.1.isLt
    have hvp := x.1.isLt
    have hjn := x.2.1.isLt
    have hxm : x ∈ lst := List.getElem_mem hj
    obtain ⟨hca, hcb'⟩ := hpclV x hxm
    obtain ⟨mca, bA⟩ := hpcl x.2.2.1 x.2.2.2
    obtain ⟨mcb, bB⟩ := hpcl x.1 (π x.2.1)
    have hidx : x.1.val * numJ + x.2.1.val + 1 ≤ numR * numJ := by nlinarith
    have hidx' : x.2.2.1.val * numJ + x.2.1.val + 1 ≤ numR * numJ := by nlinarith
    have hHBj : HB + (x.2.2.1.val * numJ + x.2.1.val) * WQ ≤ lim.space := by
      have := Nat.mul_le_mul_right WQ hidx'
      have h2 : (x.2.2.1.val * numJ + x.2.1.val) * WQ ≤ numR * numJ * WQ := by nlinarith
      omega
    have hA := sr2lcpRecA_ends (P := P) (d := d) (loc := lj) (μ := μj)
      (vp := x.1.val) (j := x.2.1.val) (vr := x.2.2.1.val) (a := x.2.2.2.val) (τ := etup x)
      (ca := pcl (x.2.2.1, x.2.2.2)) (cb := pcl (x.1, π x.2.1)) (pj := (π x.2.1).val)
      (qlo := lo (x.1.val * numJ + x.2.1.val)) (qhi := lo (x.1.val * numJ + x.2.1.val + 1))
      e0 e5 e6 e7 e8 e9 e10 e11 e13 h16
      (by rw [hmj _ (by omega), m0]) (by rw [hmj _ (by omega), m1])
      (by rw [hmj _ (by omega), m2]) (by rw [hmj _ (by omega), m3])
      (by rw [hmj _ (by omega), m4]) (by rw [hmj _ bA, mca])
      (by rw [hmj _ (by omega), hpool x.2.1]) (by rw [hmj _ bB, mcb])
      (by rw [hmj _ (by omega), show LOFF + x.1.val * numJ + x.2.1.val =
            LOFF + (x.1.val * numJ + x.2.1.val) by ring, hlo _ (by omega)])
      (by rw [hmj _ (by omega), show LOFF + x.1.val * numJ + x.2.1.val + 1 =
            LOFF + (x.1.val * numJ + x.2.1.val + 1) by ring, hlo _ hidx])
      (by omega) bA (by omega) bB (by omega) (by nlinarith) hHBj (by omega) hsw h6w
    refine sr_next 200 hA (by omega) ?_
    rintro ⟨la, μa⟩ ⟨ha, ha22, ha23, ha24, ha25, ma0, ma1, ma2, ma3, ma4, maout⟩
    dsimp only at ha ha22 ha23 ha24 ha25 ma0 ma1 ma2 ma3 ma4 maout
    have hma : ∀ b, (b < EA ∨ EA + 6 * E ≤ b) → μa b = μj b := fun b hb => maout b (by
      rcases hb with hb | hb
      · left; omega
      · right; have : 6 * j + 6 ≤ 6 * E := by omega
        omega)
    have hB' := sr2lcpRecB_ends (P := P) (d := d) (iK := iK) (loc := la) (μ := μa)
      (CLS := CLS) (nb := nb) (np := np) (B := B) (W := W) (e := EA + 6 * j) (τ := etup x)
      cls Wv hPK (by rw [ha 1 (by omega), e1]) (by rw [ha 2 (by omega), e2])
      (by rw [ha 3 (by omega), e3]) (by rw [ha 4 (by omega), e4]) (by rw [ha 12 (by omega), e12])
      ha22 ha25 (by rw [hma _ (Or.inl (by omega)), hmj _ (by omega), hC])
      (fun τ hτ => by
        obtain ⟨c0, c1, c2⟩ := hCq τ hτ
        have hτb : (1 + nb) * τ + (1 + nb) ≤ (1 + nb) * cls.length := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hτ
        refine ⟨by rw [hma _ (Or.inl (by omega)), hmj _ (by omega), c0], c1, fun r hr => ?_⟩
        rw [hma _ (Or.inl (by omega)), hmj _ (by omega), c2 r hr])
      hcb hB (fun kk hk => by
        rw [hma _ (by omega), hout _ (by omega), hW kk hk])
      (by omega) hspW (by omega) hsw h6w hwk (by omega)
    refine sr_next (sr2lcpKeyTime nb + 60) hB' (by omega) ?_
    rintro ⟨lb, μb⟩ ⟨hlb, mb5, mbout⟩
    dsimp only at hlb mb5 mbout
    have hmb : ∀ b, (b < EA ∨ EA + 6 * E ≤ b) → μb b = μj b := fun b hb => by
      rw [mbout b (by rcases hb with hb | hb <;> omega), hma b hb]
    have hm : f j = max (pcl (x.2.2.1, x.2.2.2)) (pcl (x.1, π x.2.1)) := by
      show sr2lcpRecMx pcl π lst j = _
      unfold sr2lcpRecMx; rw [dite_cond_eq_true (eq_true hj)]
    have hmV : max (pcl (x.2.2.1, x.2.2.2)) (pcl (x.1, π x.2.1)) < V := max_lt hca hcb'
    have hC' := sr2lcpRecC_ends (P := P) (d := d) (loc := lb) (μ := μb) (HEAD := HEAD) (NXT := NXT)
      (p := j) (ca := pcl (x.2.2.1, x.2.2.2)) (cb := pcl (x.1, π x.2.1))
      (by rw [hlb 14 (by omega) (by omega), ha 14 (by omega), e14])
      (by rw [hlb 15 (by omega) (by omega), ha 15 (by omega), e15])
      (by rw [hlb 16 (by omega) (by omega), ha 16 (by omega), h16])
      (by rw [hlb 23 (by omega) (by omega), ha23]) (by rw [hlb 24 (by omega) (by omega), ha24])
      (by omega) (by omega) hsw
    refine (hC'.mono (by omega) ?_)
    rintro ⟨lc, μc⟩ ⟨hlc, hmc⟩
    dsimp only at hlc hmc
    set m := max (pcl (x.2.2.1, x.2.2.2)) (pcl (x.1, π x.2.1)) with hmdef
    have hlc' : ∀ r, r < 17 → lc r = lj r := fun r hr => by
      rw [hlc r (by omega), hlb r (by omega) (by omega), ha r hr]
    have hmc' : ∀ b, b ≠ NXT + j → b ≠ HEAD + m → μc b = μb b := fun b h1 h2 => by
      rw [hmc, Function.update_of_ne h2, Function.update_of_ne h1]
    refine ⟨by show lc 16 = _; rw [hlc' 16 (by omega), h16], fun r hr => ?_, fun q hq hqj => ?_, fun c hc => ?_,
      fun b hb => ?_⟩
    · simp only
      rw [Function.update_of_ne (by omega), hlc' r (by omega)]; exact hl r hr
    · -- records
      simp only
      have hb6 : ∀ i, i < 6 → μc (EA + 6 * q + i) = μb (EA + 6 * q + i) := fun i hi =>
        hmc' _ (by omega) (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hqj with hqj | rfl
      · obtain ⟨r0, r1, r2, r3, r4, r5⟩ := hrec q hq hqj
        have hk : ∀ i, i < 6 → μc (EA + 6 * q + i) = μj (EA + 6 * q + i) := fun i hi => by
          rw [hb6 i hi, mbout _ (by omega), maout _ (by omega)]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · have := hk 0 (by omega); simp only [Nat.add_zero] at this; rw [this, r0]
        · rw [hk 1 (by omega), r1]
        · rw [hk 2 (by omega), r2]
        · rw [hk 3 (by omega), r3]
        · rw [hk 4 (by omega), r4]
        · rw [hk 5 (by omega), r5]
      · rw [← hx]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · have := hb6 0 (by omega); simp only [Nat.add_zero] at this
          rw [this, mbout _ (by omega), ma0]
        · rw [hb6 1 (by omega), mbout _ (by omega), ma1]
        · rw [hb6 2 (by omega), mbout _ (by omega), ma2]
        · rw [hb6 3 (by omega), mbout _ (by omega), ma3]
        · rw [hb6 4 (by omega), mbout _ (by omega), ma4]
        · rw [hb6 5 (by omega), mb5]
    · -- lists
      simp only
      have hN : ∀ q, q < j → μc (NXT + q) = μj (NXT + q) := fun q hq => by
        rw [hmc' _ (by omega) (by omega), hmb _ (Or.inr (by omega))]
      rw [sr2lcpBk_succ, hm]
      have hcongr := fun h l (hl : ∀ q ∈ l, q < j) (hL : Sr2lcpLL μj NXT h l) =>
        Sr2lcpLL.congr (μ := μj) (μ' := μc) h l (fun q hq => hN q (hl q hq)) hL
      have hbk : ∀ q ∈ sr2lcpBk f j c, q < j := fun q hq => ((sr2lcpBk_mem f j c q).mp hq).1
      by_cases hmc0 : m = c
      · rw [if_pos hmc0]
        subst hmc0
        refine ⟨by rw [hmc, Function.update_self], ?_⟩
        have hv : μc (NXT + j) = μj (HEAD + m) := by
          rw [hmc, Function.update_of_ne (by omega), Function.update_self, hmb _ (Or.inr (by omega))]
        rw [hv]
        exact hcongr _ _ hbk (hll m hc)
      · rw [if_neg hmc0]
        rw [hmc' _ (by omega) (by omega), hmb _ (Or.inr (by omega))]
        exact hcongr _ _ hbk (hll c hc)
    · simp only
      rw [hmc' _ (by omega) (by omega), hmb _ (by omega)]; exact hout b hb
  · rintro j ⟨lj, μj⟩ _ _ ⟨hl, _, _, hout⟩
    dsimp only at hl hout
    have e0 : lj 0 = EDG := by simpa [hargs] using hl 0 (by omega)
    exact ⟨⟨trivial, by simp [Expr.val, e0], by simp [Expr.val, e0]; omega⟩,
      by simp [Expr.val, e0, hout EDG (Or.inl (by omega)), hE]⟩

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
# Shared-rows 2.8532298: phase greedy, the table passes (`ModSr2LayCoreRamPhaseMid`)

`sr2lcpMid_ends`: after the prefix, `sr2lcpDrvMid` fills `KT` with zeros, adds the class candidate
totals (`sr2lcpAcc_meets`), computes the class weights (`sr2lcpWt_meets`), fills `HEAD` with `−1`
and writes the edge records and bucket lists (`sr2lcpRec_meets`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Time of the table passes. -/
def sr2lcpMidTime (nb NK nCls E L : ℕ) : ℕ :=
  20 * NK + 20 * nCls + sr2lcpAccTime nb E + sr2lcpWtTime NK L + sr2lcpRecTime nb E + 400

/-- The class totals after the candidate pass. -/
def sr2lcpKtf {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (rd : Sr2lcRd numI w)
    (np B : ℕ) (etup : Sr2lcEdge numR numJ nP → ℕ) (cls : List (ℕ × List ℕ))
    (lst : List (Sr2lcEdge numR numJ nP)) (kk : ℕ) : ℕ :=
  sr2lcpKT np B etup cls lst (sr2lcpCandE inst rd) lst.length kk

/-- `L = clog₂ max KT`. -/
def sr2lcpLw {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (rd : Sr2lcRd numI w)
    (np B NK : ℕ) (etup : Sr2lcEdge numR numJ nP → ℕ) (cls : List (ℕ × List ℕ))
    (lst : List (Sr2lcEdge numR numJ nP)) : ℕ :=
  Nat.clog 2 (sr2lcpMax (sr2lcpKtf inst rd np B etup cls lst) NK)

/-- The class weight table. -/
def sr2lcpWv {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (rd : Sr2lcRd numI w)
    (np B NK : ℕ) (etup : Sr2lcEdge numR numJ nP → ℕ) (cls : List (ℕ × List ℕ))
    (lst : List (Sr2lcEdge numR numJ nP)) (kk : ℕ) : ℕ :=
  2 ^ (sr2lcpLw inst rd np B NK etup cls lst - Nat.clog 2 (sr2lcpKtf inst rd np B etup cls lst kk))

set_option maxHeartbeats 8000000 in
theorem sr2lcpMid_ends {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) {lim : Limits} {P : Program} {dp iF iA iW iR iK : ℕ}
    {args : List ℤ} {l : ℕ → ℤ}
    {EDG CLS HB np nb B NK nCls PCL BUF RED wr WQ EA HEAD NXT KT W QUOT POOL : ℕ}
    (etup : Sr2lcEdge numR numJ nP → ℕ) (cls : List (ℕ × List ℕ))
    (lst : List (Sr2lcEdge numR numJ nP)) (pcl : Fin numR × Fin nP → ℕ) (π : Fin numJ → Fin nP)
    (hF : P[iF]? = some sr2lcpFillBody) (hA : P[iA]? = some (sr2lcpAccBody iK))
    (hW : P[iW]? = some sr2lcpWtBody) (hR : P[iR]? = some (sr2lcpRecBody iK))
    (hK : P[iK]? = some sr2lcpKeyBody)
    (hreg : Sr2lcpRegs l args B NK nCls PCL lst.length BUF RED wr WQ EA HEAD NXT KT W QUOT)
    (a3 : frame args 3 = numJ) (a6 : frame args 6 = csr.E_OFF) (a9 : frame args 9 = csr.L_OFF)
    (a11 : frame args 11 = nP) (a12 : frame args 12 = POOL) (a15 : frame args 15 = EDG)
    (a16 : frame args 16 = CLS) (a17 : frame args 17 = HB) (a19 : frame args 19 = np)
    (hHEAD : HEAD = EA + 6 * lst.length) (hNXT : NXT = HEAD + nCls) (hKT : KT = NXT + lst.length)
    (hWd : W = KT + NK) (hQUOT : QUOT = W + NK) (hNK : NK = np * B ^ nb)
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
    (hpcl : ∀ (vr : Fin numR) (a : Fin nP), μ (PCL + vr.val * nP + a.val) = (pcl (vr, a) : ℤ) ∧
      PCL + vr.val * nP + a.val < EA)
    (hpclV : ∀ x ∈ lst, pcl (x.2.2.1, x.2.2.2) < nCls ∧ pcl (x.1, π x.2.1) < nCls)
    (hpool : ∀ j : Fin numJ, μ (POOL + j.val) = ((π j).val : ℤ))
    (hlr : ∀ p < csr.lOff (numR * numJ),
      0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (hnd : lst.Nodup)
    (bE : EDG + 1 + 5 * lst.length ≤ EA) (bC : CLS + 1 + (1 + nb) * cls.length ≤ EA)
    (bP : POOL + numJ ≤ EA) (hin : ∀ a, sr2stIn csr a → a < EA)
    (hspQ : QUOT ≤ lim.space) (hspH : HB + numR * numJ * WQ ≤ lim.space)
    (hEsp : csr.eOff numR ≤ lim.space) (hLsp : csr.lOff (numR * numJ) ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h6w : (6 : ℤ) ≤ lim.word) (hnbw : (nb : ℤ) ≤ lim.word)
    (hwk : ((np * B ^ (nb + 1) : ℕ) : ℤ) ≤ lim.word)
    (hwc : ((∑ x ∈ lst.toFinset, sr2lcpCandE inst (Sr2lcRd.ofCsr csr) x : ℕ) : ℤ) ≤ lim.word)
    (hwD : ((2 ^ sr2lcpLw inst (Sr2lcRd.ofCsr csr) np B NK etup cls lst : ℕ) : ℤ) ≤ lim.word)
    (hd : dp + 2 < lim.depth) :
    Ends lim P dp (sr2lcpDrvMid nb iF iA iW iR) ⟨l, μ⟩
      (sr2lcpMidTime nb NK nCls lst.length (sr2lcpLw inst (Sr2lcRd.ofCsr csr) np B NK etup cls lst))
      fun σ =>
      Sr2lcpRegs σ.loc args B NK nCls PCL lst.length BUF RED wr WQ EA HEAD NXT KT W QUOT ∧
      (∀ q (hq : q < lst.length), Sr2lcpRecOK σ.mem EA numJ HB WQ np B pcl π csr.lOff
        (sr2lcpWv inst (Sr2lcRd.ofCsr csr) np B NK etup cls lst) etup cls lst[q] q) ∧
      (∀ c < nCls, Sr2lcpLL σ.mem NXT (σ.mem (HEAD + c))
        (sr2lcpBk (sr2lcpRecMx pcl π lst) lst.length c)) ∧
      ∀ a, (a < EA ∨ QUOT ≤ a) → σ.mem a = μ a := by
  unfold sr2lcpDrvMid sr2lcpMidTime
  set E := lst.length with hEdef
  set rd := Sr2lcRd.ofCsr csr with hrd
  set kt := sr2lcpKtf inst rd np B etup cls lst with hktd
  set L := sr2lcpLw inst rd np B NK etup cls lst with hLd
  set Wv := sr2lcpWv inst rd np B NK etup cls lst with hWv
  have hle : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hsw
  have g : ∀ r (hr : r < 21) (z : ℤ), frame args r = z → l r = z := fun r hr z h =>
    (hreg.arg r hr).trans h
  -- 1. KT := 0
  have hM1 := sr2lcpFill_meets (lim := lim) (P := P) (d := dp + 1) (iF := iF) (μ := μ) (A := KT)
    (n := NK) (c := 0) hF (by omega) hsw (by simp; exact le_trans (by norm_num) h6w)
  refine Ends.callThen hM1 (fun r μ1 ⟨hk1, ho1⟩ => ?_) ⟨by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨trivial, trivial, by simp [Expr.Safe]; omega⟩,
    by simp [Expr.val, hreg.r35, hreg.r22]⟩ (by omega) (by light_time)
  have hreg1 := hreg.upd (x := 38) (by omega) r
  have bL : csr.L_OFF + numR * numJ + 1 ≤ EA := by
    have := hin (csr.L_OFF + numR * numJ) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
    omega
  have bO : csr.E_OFF + numR + 1 ≤ EA := by
    have := hin (csr.E_OFF + numR) (Or.inr (Or.inl ⟨by omega, by omega⟩))
    omega
  have m1 : ∀ a, a < EA → μ1 a = μ a := fun a ha => ho1 a (Or.inl (by omega))
  have hmv1 : ∀ a, sr2stIn csr a → μ1 a = μ a := fun a ha => m1 a (hin a ha)
  set csr1 := sr2nlCsrMove csr hmv1 with hcsr1
  have hlr1 : ∀ p < csr1.lOff (numR * numJ),
      0 ≤ μ1 (csr1.L_VAL + p) ∧ μ1 (csr1.L_VAL + p) < ((2 ^ w : ℕ) : ℤ) := fun p hp => by
    have hp' : p < csr.lOff (numR * numJ) := hp
    rw [show csr1.L_VAL = csr.L_VAL from rfl, hmv1 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨by omega, by omega⟩)))))]
    exact hlr p hp'
  have hM2 := sr2lcpAcc_meets (lim := lim) (P := P) (d := dp + 1) (iA := iA) (iK := iK) (μ := μ1)
    (EDG := EDG) (CLS := CLS) (nb := nb) (np := np) (B := B) (KT := KT)
    csr1 etup cls lst (fun _ => 0) hA hK hlr1 (by rw [m1 _ (by omega), hE])
    (fun q hq => by
      obtain ⟨e0, e1, e2, e3, e4⟩ := hEq q hq
      refine ⟨by rw [m1 _ (by omega), e0], by rw [m1 _ (by omega), e1], by rw [m1 _ (by omega), e2],
        by rw [m1 _ (by omega), e3], by rw [m1 _ (by omega), e4]⟩)
    (by rw [m1 _ (by omega), hC])
    (fun τ hτ => by
      obtain ⟨c0, c1, c2⟩ := hCq τ hτ
      have hτb : (1 + nb) * τ + (1 + nb) ≤ (1 + nb) * cls.length := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hτ
      exact ⟨by rw [m1 _ (by omega), c0], c1, fun r hr => by rw [m1 _ (by omega), c2 r hr]⟩)
    hcb hB (fun kk hk => by rw [← hNK] at hk; rw [hk1 kk hk]; simp)
    ⟨by omega, by omega, show csr.E_OFF + numR + 1 ≤ KT by omega,
      show csr.L_OFF + numR * numJ + 1 ≤ KT by omega⟩
    (by rw [← hNK]; omega) hsw hwk (fun kk _ => by rw [Nat.zero_add]; exact hwc) hnd hEsp hLsp (by omega)
  rw [← hNK] at hM2
  refine Ends.callThen hM2 (fun r2 μ2 ⟨hk2, ho2⟩ => ?_) ⟨by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨trivial, trivial, by simp [Expr.Safe]; exact hnbw, trivial, trivial, trivial, trivial,
        trivial, trivial⟩,
    by simp [Expr.val, Function.update_of_ne, hreg.r35, hreg.r21,
      g 15 (by omega) _ a15, g 16 (by omega) _ a16, g 19 (by omega) _ a19, g 6 (by omega) _ a6,
      g 9 (by omega) _ a9, g 3 (by omega) _ a3]; exact ⟨rfl, rfl⟩⟩ (by omega) (by light_time)
  have hreg2 := hreg1.upd (x := 38) (by omega) r2
  have m2 : ∀ a, (a < EA ∨ W ≤ a) → μ2 a = μ a := fun a ha => by
    rw [ho2 a (by omega), ho1 a (by omega)]
  -- 3. weights
  have hktv : ∀ kk < NK, μ2 (KT + kk) = (kt kk : ℤ) := fun kk hk => by
    rw [hk2 kk hk, Nat.zero_add]; rfl
  have hM3 := sr2lcpWt_meets (lim := lim) (P := P) (d := dp + 1) (iW := iW) (μ := μ2) (KT := KT)
    (W := W) (NK := NK) kt hW hktv (Or.inl (by omega)) (by omega) (by omega) hsw
    (le_trans (by norm_num) h6w) hwD
  rw [show Nat.clog 2 (sr2lcpMax kt NK) = L from rfl] at hM3
  refine Ends.callThen hM3 (fun r3 μ3 ⟨_, hw3, ho3⟩ => ?_) ⟨by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨trivial, trivial, trivial⟩,
    by simp [Expr.val, Function.update_of_ne, hreg.r35, hreg.r36, hreg.r22]⟩ (by omega)
    (by light_time)
  have hreg3 := hreg2.upd (x := 39) (by omega) r3
  have m3 : ∀ a, (a < EA ∨ QUOT ≤ a) → μ3 a = μ a := fun a ha => by
    rw [ho3 a (by omega), m2 a (by omega)]
  -- 4. HEAD := −1
  have hM4 := sr2lcpFill_meets (lim := lim) (P := P) (d := dp + 1) (iF := iF) (μ := μ3) (A := HEAD)
    (n := nCls) (c := -1) hF (by omega) hsw (by simp; exact le_trans (by norm_num) h6w)
  refine Ends.callThen hM4 (fun r4 μ4 ⟨hh4, ho4⟩ => ?_) ⟨by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨trivial, trivial, ⟨by simp [Expr.Safe] <;> omega, by simp [Expr.Safe] <;> omega, ?_⟩⟩
      simp [Op.eval, Expr.val]; exact le_trans (by norm_num) h6w,
    by simp [Expr.val, Op.eval, Function.update_of_ne, hreg.r33, hreg.r24]⟩ (by omega)
    (by light_time)
  have hreg4 := hreg3.upd (x := 38) (by omega) r4
  have m4 : ∀ a, (a < EA ∨ W ≤ a) → μ4 a = μ3 a := fun a ha => ho4 a (by omega)
  -- 5. records and buckets
  have hM5 := sr2lcpRec_meets (lim := lim) (P := P) (d := dp + 1) (iR := iR) (iK := iK) (μ := μ4)
    (EDG := EDG) (CLS := CLS) (nb := nb) (np := np) (B := B) (PCL := PCL) (POOL := POOL)
    (LOFF := csr.L_OFF) (HB := HB) (WQ := WQ) (W := W) (EA := EA) (HEAD := HEAD) (NXT := NXT)
    (V := nCls) etup cls lst pcl π csr.lOff Wv hR hK
    (by rw [m4 _ (by omega), m3 _ (by omega), hE])
    (fun q hq => by
      obtain ⟨e0, e1, e2, e3, e4⟩ := hEq q hq
      refine ⟨by rw [m4 _ (by omega), m3 _ (by omega), e0], by rw [m4 _ (by omega), m3 _ (by omega), e1],
        by rw [m4 _ (by omega), m3 _ (by omega), e2], by rw [m4 _ (by omega), m3 _ (by omega), e3],
        by rw [m4 _ (by omega), m3 _ (by omega), e4]⟩)
    (by rw [m4 _ (by omega), m3 _ (by omega), hC])
    (fun τ hτ => by
      obtain ⟨c0, c1, c2⟩ := hCq τ hτ
      have hτb : (1 + nb) * τ + (1 + nb) ≤ (1 + nb) * cls.length := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hτ
      exact ⟨by rw [m4 _ (by omega), m3 _ (by omega), c0], c1,
        fun r hr => by rw [m4 _ (by omega), m3 _ (by omega), c2 r hr]⟩)
    hcb hB (fun kk hk => by rw [← hNK] at hk; rw [m4 _ (by omega), hw3 kk hk]; rfl)
    (fun vr a => by
      obtain ⟨h1, h2⟩ := hpcl vr a
      exact ⟨by rw [m4 _ (by omega), m3 _ (by omega), h1], h2⟩)
    hpclV (fun j => by rw [m4 _ (by omega), m3 _ (by omega), hpool j])
    (fun idx hidx => by rw [m4 _ (by omega), m3 _ (by omega), csr.hlOff_mem idx hidx])
    (fun c hc => hh4 c hc) hHEAD hNXT bE bC bP bL (Or.inr (by omega)) (by omega)
    (by rw [← hNK]; omega) hspH hsw h6w hwk (by omega)
  refine Ends.callLast hM5 (fun r5 μ5 ⟨hrec, hll, ho5⟩ => ⟨hreg4.upd (x := 38) (by omega) r5, hrec,
      hll, fun a ha => by show μ5 a = μ a; rw [ho5 a (by omega), m4 a (by omega), m3 a ha]⟩) ⟨by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨trivial, trivial, by simp [Expr.Safe]; exact hnbw, trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩,
    by simp [Expr.val, Function.update_of_ne, hreg.r21, hreg.r25, hreg.r31, hreg.r36, hreg.r32,
      hreg.r33, hreg.r34, g 15 (by omega) _ a15, g 16 (by omega) _ a16, g 19 (by omega) _ a19,
      g 11 (by omega) _ a11, g 12 (by omega) _ a12, g 9 (by omega) _ a9, g 3 (by omega) _ a3,
      g 17 (by omega) _ a17]⟩ (by omega) (by light_time)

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
# Shared-rows 2.8532298: phase greedy, the class loop call and counting (`ModSr2LayCoreRamPhaseEnd`)

* `sr2lcpEnd_ends`: the last part of the driver, the class loop `sr2lcpGBody` and the return.
* Counting lemmas for the assembly: bucket sums (`sr2lcpBk_sum_le`), the class totals as
  candidate masses (`sr2lcp_kt_key`), the table sum of the phase edges (`sr2lcp_tab_eq`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 2000000 in
theorem sr2lcpEnd_ends {V Q E : ℕ} [NeZero Q] {lim : Limits} {P : Program} {dp iG iPE : ℕ}
    {args : List ℤ} {l μ : ℕ → ℤ}
    {B NK PCL BUF RED wr WQ EA HEAD NXT KT W QUOT PH LV : ℕ}
    (edges : Fin E → PhaseEdge V Q) (qlo qhi HBr wt eT : ℕ → ℕ) (bk : ℕ → List ℕ)
    (hG : P[iG]? = some (sr2lcpGBody iPE))
    (hreg : Sr2lcpRegs l args B NK V PCL E BUF RED wr WQ EA HEAD NXT KT W QUOT)
    (a4 : frame args 4 = Q) (a10 : frame args 10 = LV) (a18 : frame args 18 = PH)
    (hbk : Sr2lcpBuckets μ HEAD NXT edges bk)
    (hEA : Sr2lcpEA μ EA edges qlo qhi HBr wt)
    (hdEA : EA + 6 * E ≤ BUF ∨ BUF + Q ≤ EA) (hdN : NXT + E ≤ BUF ∨ BUF + Q ≤ NXT)
    (hdP : PH + V ≤ BUF ∨ BUF + Q ≤ PH)
    (hdEAP : EA + 6 * E ≤ PH ∨ PH + V ≤ EA) (hdNP : NXT + E ≤ PH ∨ PH + V ≤ NXT)
    (hdH : HEAD + V ≤ PH ∨ PH + V ≤ HEAD) (hdHB : HEAD + V ≤ BUF ∨ BUF + Q ≤ HEAD)
    (hspE : EA + 6 * E ≤ lim.space) (hspP : PH + V ≤ lim.space) (hspN : NXT + E ≤ lim.space)
    (hspH : HEAD + V ≤ lim.space) (hspB : BUF + Q ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h6w : (6 : ℤ) ≤ lim.word)
    (hPE : Sr2lcpPESpec lim P iPE edges wr BUF RED LV qlo qhi HBr wt eT
      (sr2lcpFrz μ PH V BUF Q))
    (htab : (phaseTableSum edges : ℤ) ≤ lim.word)
    (hd : dp + 1 < lim.depth) :
    Ends lim P dp (sr2lcpDrvEnd iG) ⟨l, μ⟩ (sr2lcpGTime Q V bk eT + 40) fun σ =>
      (∀ c (hc : c < V), σ.mem (PH + c) = ((greedyPhase edges ⟨c, hc⟩).val : ℤ)) ∧
      ∀ a, (a < PH ∨ PH + V ≤ a) → (a < BUF ∨ BUF + Q ≤ a) → σ.mem a = μ a := by
  unfold sr2lcpDrvEnd
  have hGE := sr2lcpG_ends (lim := lim) (P := P) (d := dp + 1) (μ := μ) edges iPE (w := wr)
    (PH := PH) (HEAD := HEAD) (NXT := NXT) (BUF := BUF) (EA := EA) (LV := LV) (RED := RED)
    qlo qhi HBr wt eT (sr2lcpFrz μ PH V BUF Q) bk hbk hEA (fun _ _ _ => rfl)
    (fun μ' μ'' h1 h2 => sr2lcp_frzG μ PH V BUF Q μ' μ'' h1 h2) hdEA hdN hdP hdEAP hdNP hdH hdHB
    hspE hspP hspN hspH hspB hsw h6w hPE htab (by omega)
  have hM := Meets.of_body (Q := fun _ μ' =>
    (∀ c (hc : c < V), μ' (PH + c) = ((greedyPhase edges ⟨c, hc⟩).val : ℤ)) ∧
      ∀ a, (a < PH ∨ PH + V ≤ a) → (a < BUF ∨ BUF + Q ≤ a) → μ' a = μ a) hG hGE
  have g : ∀ r (hr : r < 21) (z : ℤ), frame args r = z → l r = z := fun r hr z h =>
    (hreg.arg r hr).trans h
  refine Ends.callThen hM (fun r μ' hR => ?_) ⟨by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩,
    by simp [Expr.val, hreg.r24, hreg.r30, hreg.r33, hreg.r34, hreg.r28, hreg.r32, hreg.r29,
      g 4 (by omega) _ a4, g 10 (by omega) _ a10, g 18 (by omega) _ a18]⟩ (by omega)
    (by light_time)
  exact sr_set ((0 : ℕ) : ℤ) hR (sr_gv_const (by simpa using le_trans (by norm_num) h6w))
    (by light_time)

/-! ## Counting -/

theorem sr2lcp_listSum_getD (l : List ℕ) (h : ℕ → ℕ) :
    ∑ i ∈ Finset.range l.length, h (l.getD i 0) = (l.map h).sum := by
  rw [Finset.sum_range, ← Fin.sum_univ_fun_getElem l h]
  exact Finset.sum_congr rfl fun i _ => by rw [List.getD_eq_getElem _ _ i.isLt]

theorem sr2lcpBk_mapSum (f : ℕ → ℕ) (n c : ℕ) (h : ℕ → ℕ) :
    ((sr2lcpBk f n c).map h).sum = ∑ p ∈ (Finset.range n).filter (fun p => f p = c), h p := by
  unfold sr2lcpBk
  rw [List.map_reverse, List.sum_reverse, ← List.sum_toFinset _ ((List.nodup_range).filter _)]
  congr 1
  ext p; simp

theorem sr2lcpBk_sum_le (f : ℕ → ℕ) (n V : ℕ) (h : ℕ → ℕ) :
    ∑ c ∈ Finset.range V, ((sr2lcpBk f n c).map h).sum ≤ ∑ p ∈ Finset.range n, h p := by
  simp only [sr2lcpBk_mapSum]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.range n).filter (fun p => f p < V))
    (t := Finset.range V) (g := f) (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2) h
  have heq : ∀ c ∈ Finset.range V, ∑ p ∈ (Finset.range n).filter (fun p => f p = c), h p =
      ∑ p ∈ ((Finset.range n).filter (fun p => f p < V)).filter (fun p => f p = c), h p := by
    intro c hc
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; exact Finset.mem_range.mp hc⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  rw [Finset.sum_congr rfl heq, hfib]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem sr2lcpGTime_le (f : ℕ → ℕ) (n V Q : ℕ) (eT : ℕ → ℕ) :
    sr2lcpGTime Q V (sr2lcpBk f n) eT ≤
      40 * V + 10 + ∑ p ∈ Finset.range n, (eT p + 44 * Q + 181) := by
  unfold sr2lcpGTime
  have h1 : ∀ c ∈ Finset.range V, (if sr2lcpBk f n c = [] then 40 else
      44 * Q + 100 + ∑ i ∈ Finset.range (sr2lcpBk f n c).length,
        (eT ((sr2lcpBk f n c).getD i 0) + 81)) ≤
      40 + ((sr2lcpBk f n c).map fun p => eT p + 44 * Q + 181).sum := by
    intro c _
    split_ifs with hc
    · omega
    · rw [sr2lcp_listSum_getD (sr2lcpBk f n c) (fun p => eT p + 81)]
      obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil hc
      rw [ht]
      simp only [List.map_cons, List.sum_cons]
      have : (t.map fun p => eT p + 81).sum ≤ (t.map fun p => eT p + 44 * Q + 181).sum :=
        List.sum_le_sum (fun p _ => by omega)
      omega
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at h2
  have h3 := sr2lcpBk_sum_le f n V (fun p => eT p + 44 * Q + 181)
  omega

/-- A sum over the positions of a duplicate-free edge list is the sum over its edge set. -/
theorem sr2lcp_sum_pos {α : Type} [DecidableEq α] (lst : List α) (hnd : lst.Nodup) (h : α → ℕ) :
    ∑ p ∈ Finset.range lst.length, (if hp : p < lst.length then h lst[p] else 0) =
      ∑ x ∈ lst.toFinset, h x := by
  rw [List.sum_toFinset _ hnd, Finset.sum_range, ← Fin.sum_univ_fun_getElem lst h]
  exact Finset.sum_congr rfl fun i _ => by rw [dif_pos i.isLt]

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
# Shared-rows 2.8532298: phase greedy, counting for the assembly (`ModSr2LayCoreRamPhaseCnt`)

* `sr2lcp_kt_key`: the class total at the key of a class is its candidate mass.
* `sr2lcp_tab_eq`: the table sum of the phase edges.
* Size bounds: `sr2lcp_candE_le`, `sr2lcp_len_le`, `sr2lcp_tot_le`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {numR numI numJ w nP : ℕ}

theorem sr2lcp_kt_key {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP}
    {F : Sr2lcFrame numR numJ nP} (rd : Sr2lcRd numI w) (etup : Sr2lcEdge numR numJ nP → ℕ)
    (cls : List (ℕ × List ℕ)) (lst : List (Sr2lcEdge numR numJ nP)) (hnd : lst.Nodup)
    (hset : lst.toFinset = sr2lcEdges inst π F) {np B nb : ℕ}
    (hcb : ∀ κ ∈ cls, κ.1 < np ∧ (∀ s ∈ κ.2, s < B) ∧ κ.2.length = nb) (hB : 1 < B)
    (κ : ℕ × List ℕ) (hκ : κ ∈ cls) :
    sr2lcpKtf inst rd np B etup cls lst (sr2lcpKeyOf np B κ) =
      sr2lcpCandK inst π F rd etup cls κ := by
  unfold sr2lcpKtf sr2lcpKT
  have hcond : ∀ x : Sr2lcEdge numR numJ nP,
      (etup x < cls.length ∧ sr2lcpKeyE np B etup cls x = sr2lcpKeyOf np B κ) ↔
        cls[etup x]? = some κ := by
    intro x
    constructor
    · rintro ⟨hτ, hk⟩
      have hm := List.getElem_mem hτ
      obtain ⟨a1, a2, a3⟩ := hcb _ hm
      obtain ⟨b1, b2, b3⟩ := hcb κ hκ
      have hk' : sr2lcpKeyOf np B cls[etup x] = sr2lcpKeyOf np B κ := by
        simpa [sr2lcpKeyE, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hτ] using hk
      rw [List.getElem?_eq_getElem hτ, sr2lcp_keyOf_inj a1 b1 hB a2 b2 (a3.trans b3.symm) hk']
    · intro h
      obtain ⟨hτ, _⟩ := List.getElem?_eq_some_iff.mp h
      exact ⟨hτ, by simp [sr2lcpKeyE, List.getD_eq_getElem?_getD, h]⟩
  have hc : ∀ p ∈ Finset.range lst.length,
      (if hp : p < lst.length then (if etup lst[p] < cls.length ∧
        sr2lcpKeyE np B etup cls lst[p] = sr2lcpKeyOf np B κ then sr2lcpCandE inst rd lst[p] else 0)
        else 0) =
      (if hp : p < lst.length then (fun x => if cls[etup x]? = some κ then sr2lcpCandE inst rd x
        else 0) lst[p] else 0) := by
    intro p _
    by_cases hp : p < lst.length
    · simp only [dif_pos hp]
      by_cases h : cls[etup lst[p]]? = some κ
      · rw [if_pos ((hcond _).mpr h), if_pos h]
      · rw [if_neg (fun h' => h ((hcond _).mp h')), if_neg h]
    · simp only [dif_neg hp]
  rw [Finset.sum_congr rfl hc, sr2lcp_sum_pos lst hnd
    (fun x => if cls[etup x]? = some κ then sr2lcpCandE inst rd x else 0), hset,
    ← Finset.sum_filter]
  unfold sr2lcpCandK sr2lcCand
  exact (sr2lcp_cls_sum (inst := inst) (π := π) (F := F) etup cls κ (sr2lcpCandE inst rd)).symm

theorem sr2lcp_tab_eq {menu : List (List IncFactor × ℕ)} {inst : SrListInst numR numI numJ w}
    {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP} (hF : Sr2lcFrameOK menu inst π F)
    (rd : Sr2lcRd numI w) (wt : Sr2lcEdge numR numJ nP → ℕ)
    (lst : List (Sr2lcEdge numR numJ nP)) (hnd : lst.Nodup)
    (hset : lst.toFinset = sr2lcEdges inst π F) (hsub : ∀ x ∈ lst, x ∈ sr2lcEdges inst π F) :
    phaseTableSum (sr2lcpEdges hF rd wt lst hsub) =
      2 ^ w * ((w + 1) * ∑ x ∈ sr2lcEdges inst π F, wt x * sr2lcpCandE inst rd x) := by
  have hlist : ∀ f : Sr2lcEdge numR numJ nP → ℕ,
      ∑ e : Fin lst.length, f lst[e] = ∑ x ∈ sr2lcEdges inst π F, f x := by
    intro f; refine (Fin.sum_univ_fun_getElem lst f).trans ?_; rw [← hset, List.sum_toFinset _ hnd]
  unfold phaseTableSum
  rw [Finset.mul_sum, Finset.mul_sum,
    ← hlist (fun x => 2 ^ w * ((w + 1) * (wt x * sr2lcpCandE inst rd x)))]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [sr2lcpEdges, sr2lcpCost, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ j : Fin (w + 1), ∑ d : Fin (2 ^ w), wt lst[e] * (2 ^ j.val * sr2lcpIncAt inst rd lst[e]
      j.val (Nat.lt_succ_iff.mp j.isLt) ((d.val : ℕ) : ZMod (2 ^ w))) =
      wt lst[e] * (2 ^ w * sr2lcpCandE inst rd lst[e]) := by
    intro j; rw [← Finset.mul_sum, ← Finset.mul_sum, sr2lcp_sum_inc]
  rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

theorem sr2lcp_candE_le {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (x : Sr2lcEdge numR numJ nP) :
    sr2lcpCandE inst (Sr2lcRd.ofCsr csr) x ≤ numI * 2 ^ w * 2 ^ w := by
  unfold sr2lcpCandE
  have h1 := sr2lchB_row csr x.2.2.1
  have h2 : (inst.L x.1 x.2.1).card ≤ 2 ^ w := by
    have := Finset.card_le_univ (inst.L x.1 x.2.1)
    simpa [ZMod.card] using this
  exact Nat.mul_le_mul h1 h2

theorem sr2lcp_len_le (lst : List (Sr2lcEdge numR numJ nP)) (hnd : lst.Nodup) :
    lst.length ≤ numR * numJ * numR * nP := by
  have := List.Nodup.length_le_card hnd
  simp only [Fintype.card_prod, Fintype.card_fin] at this
  calc lst.length ≤ numR * (numJ * (numR * nP)) := this
    _ = numR * numJ * numR * nP := by ring

theorem sr2lcp_tot_le {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (lst : List (Sr2lcEdge numR numJ nP)) :
    ∑ x ∈ lst.toFinset, sr2lcpCandE inst (Sr2lcRd.ofCsr csr) x ≤
      lst.length * (numI * 2 ^ w * 2 ^ w) := by
  calc ∑ x ∈ lst.toFinset, sr2lcpCandE inst (Sr2lcRd.ofCsr csr) x
      ≤ ∑ _x ∈ lst.toFinset, numI * 2 ^ w * 2 ^ w :=
        Finset.sum_le_sum fun x _ => sr2lcp_candE_le csr x
    _ = lst.toFinset.card * (numI * 2 ^ w * 2 ^ w) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (List.toFinset_card_le lst)

/-- Every class total is at most the total candidate count. -/
theorem sr2lcp_kt_le_tot {inst : SrListInst numR numI numJ w} (rd : Sr2lcRd numI w) (np B : ℕ)
    (etup : Sr2lcEdge numR numJ nP → ℕ) (cls : List (ℕ × List ℕ))
    (lst : List (Sr2lcEdge numR numJ nP)) (hnd : lst.Nodup) (kk : ℕ) :
    sr2lcpKtf inst rd np B etup cls lst kk ≤ ∑ x ∈ lst.toFinset, sr2lcpCandE inst rd x := by
  unfold sr2lcpKtf sr2lcpKT
  rw [← sr2lcp_sum_pos lst hnd]
  exact Finset.sum_le_sum fun p _ => by split_ifs <;> simp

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
# Shared-rows 2.8532298: phase greedy, time bounds (`ModSr2LayCoreRamPhaseTime`)

* `sr2lcpT_L`: the weight exponent `L = clog₂ (max class total)` is at most
  `(K0 + 6) (w + log₂ (N numR numI numJ + 1) + 1)`. When it is positive there is an edge, so
  there are two classes, `N^{K0} ≥ 2`, and every size is at most `N numR numI numJ`.
* `sr2lcpT_G`: the class loop time is `O(V + (w + 1) 2^w Σ |L|)`.
* `sr2lcpT_le`: the whole driver time against the work term.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lcpT_L (K0 w N R I J nP V E tot m : ℕ) (hm : m ≤ tot)
    (ht : tot ≤ E * (I * 2 ^ w * 2 ^ w)) (hE : E ≤ R * J * R * nP)
    (hpos : 0 < E → 2 ≤ V ∧ 1 ≤ R ∧ 1 ≤ J) (hV : V ≤ N ^ K0) (hP : nP ≤ N ^ K0) :
    Nat.clog 2 m ≤ (K0 + 6) * (w + Nat.log2 (N * R * I * J + 1) + 1) := by
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · rw [Nat.clog_of_right_le_one (by omega)]; exact Nat.zero_le _
  have hE0 : 0 < E := by
    rcases Nat.eq_zero_or_pos E with h | h
    · rw [h, zero_mul] at ht; omega
    · exact h
  have hI0 : 1 ≤ I := by
    rcases Nat.eq_zero_or_pos I with h | h
    · rw [h] at ht; simp at ht; omega
    · exact h
  obtain ⟨hV2, hR1, hJ1⟩ := hpos hE0
  have hN2 : 2 ≤ N := by
    rcases Nat.lt_or_ge N 2 with h | h
    · interval_cases N
      · rcases Nat.eq_zero_or_pos K0 with hk | hk
        · subst hk; simp at hV; omega
        · rw [zero_pow (by omega)] at hV; omega
      · simp at hV; omega
    · exact h
  set X := N * R * I * J + 1 with hX
  set ℓ := Nat.log2 X with hℓ
  have hXl : X < 2 ^ (ℓ + 1) := Nat.lt_log2_self
  have hRIJ : 1 ≤ R * I * J := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hNX : N ≤ X := by
    have : N * 1 ≤ N * (R * I * J) := Nat.mul_le_mul_left _ hRIJ
    rw [hX, show N * R * I * J = N * (R * I * J) by ring]; omega
  have hRX : R ≤ X := by
    have : R * 1 ≤ R * (N * I * J) := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr
      (by positivity))
    rw [hX, show N * R * I * J = R * (N * I * J) by ring]; omega
  have hIX : I ≤ X := by
    have : I * 1 ≤ I * (N * R * J) := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr
      (by positivity))
    rw [hX, show N * R * I * J = I * (N * R * J) by ring]; omega
  have hJX : J ≤ X := by
    have : J * 1 ≤ J * (N * R * I) := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr
      (by positivity))
    rw [hX, show N * R * I * J = J * (N * R * I) by ring]; omega
  have hPX : nP ≤ X ^ K0 := hP.trans (Nat.pow_le_pow_left hNX K0)
  have h1 : R * J * R * nP * I ≤ X ^ (K0 + 4) := by
    calc R * J * R * nP * I ≤ X * X * X * X ^ K0 * X :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hRX hJX) hRX) hPX) hIX
      _ = X ^ (K0 + 4) := by ring
  have h2 : X ^ (K0 + 4) ≤ 2 ^ ((ℓ + 1) * (K0 + 4)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hXl.le _
  have h3 : tot ≤ 2 ^ ((ℓ + 1) * (K0 + 4) + 2 * w) := by
    calc tot ≤ E * (I * 2 ^ w * 2 ^ w) := ht
      _ ≤ (R * J * R * nP) * (I * 2 ^ w * 2 ^ w) := Nat.mul_le_mul_right _ hE
      _ = (R * J * R * nP * I) * 2 ^ (2 * w) := by ring
      _ ≤ 2 ^ ((ℓ + 1) * (K0 + 4)) * 2 ^ (2 * w) := Nat.mul_le_mul_right _ (h1.trans h2)
      _ = 2 ^ ((ℓ + 1) * (K0 + 4) + 2 * w) := by rw [pow_add]
  have h4 := Nat.clog_le_of_le_pow (b := 2) (hm.trans h3)
  refine h4.trans ?_
  nlinarith

theorem sr2lcpT_G {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (hlr : ∀ p < csr.lOff (numR * numJ),
      0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP} (V : ℕ) (f : ℕ → ℕ)
    (lst : List (Sr2lcEdge numR numJ nP)) (hnd : lst.Nodup)
    (hset : lst.toFinset = sr2lcEdges inst π F) :
    sr2lcpGTime (2 ^ w) V (sr2lcpBk f lst.length)
        (fun p => sr2lcpPETime w (sr2lcpQlo csr lst p) (sr2lcpQhi csr lst p)) ≤
      40 * V + 10 + 345 * ((w + 1) * 2 ^ w *
        ∑ x ∈ sr2lcEdges inst π F, (inst.L x.1 x.2.1).card) := by
  refine (sr2lcpGTime_le f lst.length V (2 ^ w) _).trans ?_
  set A := (w + 1) * 2 ^ w with hA
  have hQ : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hA1 : 2 ^ w ≤ A := Nat.le_mul_of_pos_left _ (by omega)
  have hterm : ∀ p ∈ Finset.range lst.length,
      sr2lcpPETime w (sr2lcpQlo csr lst p) (sr2lcpQhi csr lst p) + 44 * 2 ^ w + 181 ≤
        345 * A * (if hp : p < lst.length then (inst.L lst[p].1 lst[p].2.1).card else 0) := by
    intro p hp
    have hp' := Finset.mem_range.mp hp
    rw [dif_pos hp']
    unfold sr2lcpPETime
    simp only [sr2lcpQlo, sr2lcpQhi, dif_pos hp']
    rw [← sr2lcp_card_L csr hlr]
    have hmem : lst[p] ∈ sr2lcEdges inst π F := by
      rw [← hset]; exact List.mem_toFinset.mpr (List.getElem_mem hp')
    have hc : 1 ≤ (inst.L lst[p].1 lst[p].2.1).card :=
      (Finset.mem_filter.mp hmem).2.1.card_pos
    set c := (inst.L lst[p].1 lst[p].2.1).card
    have hK : (w + 1) * (30 * 2 ^ w + 40) + 44 ≤ 114 * A := by
      rw [hA]; nlinarith
    have h1 : c * ((w + 1) * (30 * 2 ^ w + 40) + 44) ≤ c * (114 * A) := Nat.mul_le_mul_left _ hK
    have h2 : A ≤ A * c := Nat.le_mul_of_pos_right _ hc
    have e1 : c * (114 * A) = 114 * (A * c) := by ring
    have e2 : 345 * A * c = 345 * (A * c) := by ring
    omega
  have hs := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, sr2lcp_sum_pos lst hnd (fun x => (inst.L x.1 x.2.1).card), hset] at hs
  have e : 345 * A * ∑ x ∈ sr2lcEdges inst π F, (inst.L x.1 x.2.1).card =
    345 * (A * ∑ x ∈ sr2lcEdges inst π F, (inst.L x.1 x.2.1).card) := by ring
  omega

theorem sr2lcpT_le (nb K0 w E V NK NKs L Gt SL lg work : ℕ) (hE : E ≤ SL)
    (hSL : 0 < E → 1 ≤ SL) (hG : Gt ≤ 40 * V + 10 + 345 * ((w + 1) * 2 ^ w * SL))
    (hL : L ≤ (K0 + 6) * lg) (hLNK : 0 < L → 1 ≤ NK) (hNK : NK ≤ 2 ^ nb * NKs)
    (hW : 1 + (w + 1) * 2 ^ w * SL ≤ work) :
    sr2lcpPreTime nb w E + sr2lcpMidTime nb NK V E L + Gt + 40 ≤
      (2 ^ nb * (120 * nb + 25 * K0 + 2200)) * (work + V + NKs + NKs * lg) := by
  set Cc := 2 ^ nb * (120 * nb + 25 * K0 + 2200) with hCc
  set A := (w + 1) * 2 ^ w with hA
  have hM : 1 ≤ 2 ^ nb := Nat.one_le_two_pow
  have hQ : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hA1 : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hASL : SL ≤ A * SL := Nat.le_mul_of_pos_left _ hA1
  have hPre : sr2lcpPreTime nb w E ≤ 20 * nb + 300 + 390 * (A * SL) := by
    unfold sr2lcpPreTime sr2lcpRedTime
    split_ifs with h
    · have h1 := hSL h
      have h2 : A ≤ A * SL := Nat.le_mul_of_pos_right _ h1
      have h3 : (w + 1) * (150 * 2 ^ w + 100) ≤ 250 * A := by rw [hA]; nlinarith
      have h4 : w ≤ A := by rw [hA]; nlinarith
      omega
    · omega
  have hEw : E ≤ work := by omega
  have hMid : sr2lcpMidTime nb NK V E L ≤ 20 * NK + 20 * V + 15 * (NK * L) + 120 * NK +
      10 * (NK * L) + (100 * nb + 550) * work + 490 := by
    unfold sr2lcpMidTime sr2lcpAccTime sr2lcpWtTime sr2lcpRecTime sr2lcpKeyTime
    have e1 : E * (50 * nb + 50 + 150) ≤ work * (50 * nb + 200) := Nat.mul_le_mul hEw (by omega)
    have e2 : E * (50 * nb + 50 + 300) ≤ work * (50 * nb + 350) := Nat.mul_le_mul hEw (by omega)
    have e3 : NK * (15 * L + 120) = 15 * (NK * L) + 120 * NK := by ring
    have e4 : L ≤ NK * L := by
      rcases Nat.eq_zero_or_pos L with h | h
      · rw [h]; simp
      · exact Nat.le_mul_of_pos_left _ (hLNK h)
    have e5 : work * (50 * nb + 200) + work * (50 * nb + 350) = (100 * nb + 550) * work := by ring
    omega
  have hNL : NK * L ≤ (2 ^ nb * (K0 + 6)) * (NKs * lg) := by
    calc NK * L ≤ (2 ^ nb * NKs) * ((K0 + 6) * lg) := Nat.mul_le_mul hNK hL
      _ = (2 ^ nb * (K0 + 6)) * (NKs * lg) := by ring
  have c1 : (100 * nb + 550) * work + 490 + 735 * (A * SL) + 20 * nb + 360 ≤ Cc * work := by
    have k1 : 20 * nb + 850 ≤ (20 * nb + 850) * work := Nat.le_mul_of_pos_right _ (by omega)
    have k2 : (120 * nb + 25 * K0 + 2200) * work ≤ Cc * work :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hM)
    have k3 : (120 * nb + 25 * K0 + 2200) * work = 120 * (nb * work) + 25 * (K0 * work) +
      2200 * work := by ring
    have k4 : (100 * nb + 550) * work = 100 * (nb * work) + 550 * work := by ring
    have k5 : (20 * nb + 850) * work = 20 * (nb * work) + 850 * work := by ring
    omega
  have c2 : 60 * V ≤ Cc * V := Nat.mul_le_mul_right _ (by
    have : 2200 ≤ 120 * nb + 25 * K0 + 2200 := by omega
    have := Nat.mul_le_mul hM this; omega)
  have c3 : 140 * (2 ^ nb * NKs) ≤ Cc * NKs := by
    have : 2 ^ nb * 140 ≤ Cc := Nat.mul_le_mul_left _ (by omega)
    have := Nat.mul_le_mul_right NKs this
    have e : 2 ^ nb * 140 * NKs = 140 * (2 ^ nb * NKs) := by ring
    omega
  have c4 : 25 * ((2 ^ nb * (K0 + 6)) * (NKs * lg)) ≤ Cc * (NKs * lg) := by
    have : 25 * (2 ^ nb * (K0 + 6)) ≤ Cc := by
      rw [hCc, show 25 * (2 ^ nb * (K0 + 6)) = 2 ^ nb * (25 * K0 + 150) by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    have := Nat.mul_le_mul_right (NKs * lg) this
    rw [mul_assoc] at this; exact this
  rw [mul_add, mul_add, mul_add]
  have hNK' : 20 * NK + 120 * NK ≤ 140 * (2 ^ nb * NKs) := by omega
  omega

end APSPResearch.Modular.SharedRows

end
end

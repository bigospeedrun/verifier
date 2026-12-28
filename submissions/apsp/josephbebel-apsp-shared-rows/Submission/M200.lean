module

public import Submission.M13
public import Submission.M147
public import Submission.M152
public import Submission.M172
public import Submission.M188
public import Submission.M189
import all Submission.M189
public import Submission.M195
import all Submission.M195
public import Submission.M198
public import Submission.M199
public import Submission.M201
public meta import Submission.M3
public import Submission.M346
public import Submission.M348
public import Submission.M35
public import Submission.M354
public import Submission.M357
public import Submission.M359
public import Submission.M361
public import Submission.M363
public import Submission.M369
public import Submission.M67
public import Submission.M72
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
# Projected wTups: the adapter data (`ModSr2LayVisKindProjRamTuAdDone`)

Prefix `sr2lvkptad`. **`sr2lvkptf_adapter_done_of`**: the adapter data `sr2lvkptf_adapter`
(ModSr2LayVisKindProjRamTuStubs) from `sr2lkrta_adapter_data` (code, spec, polynomial bound),
`sr2lkrtaN_cost` (the cost, ModSr2LayKindRamLibTupsAdN5) and the real-exponent budget `hbud`
(`sr2lkrtaN_budget`, AdN2).
`TAu η N es = (nb + 22)^4 · 30000000 · Λ^4 · sr2lkrtaNbShape`, `Λ = lc (log₂ N + 1)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **The `sr2lvkpPar` widths do not depend on the tag words.** Each field is a `rfl` against a
word-free right side, so the kernel never compares two tag-word functions (the former
`hRb := le_rfl` and `change … sr2lkrtaNShape (sr2lvkpefG0 …) …` made the kernel compare
`sr2lvkpWord … φ` with `fun _ => 0`: 42 s and +4.5 GB). -/
theorem sr2lvkptad_par_widths (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (word word' : ℕ → ℕ) :
    (sr2lvkpPar L W η N es word).nK = (sr2lvkpPar L W η N es word').nK ∧
      (sr2lvkpPar L W η N es word).FF = (sr2lvkpPar L W η N es word').FF ∧
      (sr2lvkpPar L W η N es word).FO = (sr2lvkpPar L W η N es word').FO ∧
      (sr2lvkpPar L W η N es word).MF = (sr2lvkpPar L W η N es word').MF ∧
      (sr2lvkpPar L W η N es word).MO = (sr2lvkpPar L W η N es word').MO := by
  have hK : ∀ w : ℕ → ℕ, (sr2lvkpPar L W η N es w).nK = (sr2lvkpGd L W N es).nK := fun _ => rfl
  have hNF : ∀ w : ℕ → ℕ, (sr2lvkpPar L W η N es w).NF = (sr2lvkpGd L W N es).NF := fun _ => rfl
  have hFF : ∀ w : ℕ → ℕ, (sr2lvkpPar L W η N es w).FF = (sr2lvkpGd L W N es).FF := fun _ => rfl
  have hNO : ∀ w : ℕ → ℕ, (sr2lvkpPar L W η N es w).NO = (sr2lvkpGd L W N es).NO +
      sr2lvkpT L W η N es *
        sr2lvkpRepW L W η N es (fun g => (sr2lvkpLAB L W g).1 + (sr2lvkpLAB L W g).2.1) :=
    fun _ => rfl
  have hFO : ∀ w : ℕ → ℕ, (sr2lvkpPar L W η N es w).FO = (sr2lvkpGd L W N es).FO +
      sr2lvkpT L W η N es * sr2lvkpRepW L W η N es (sr2lvkpFc L W) := fun _ => rfl
  refine ⟨(hK _).trans (hK _).symm, (hFF _).trans (hFF _).symm, (hFO _).trans (hFO _).symm, ?_, ?_⟩
  · simp only [Sr2lvgPar.MF, hNF, hFF]
  · simp only [Sr2lvgPar.MO, hNO, hFO]

/-- The slot bound used in the shape. -/
noncomputable def sr2lvkptadSLb (S : Sr2NodeSpec) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  srExpSizeExact N ((S.w (es.map (srExchRate N))) - (S.st (es.map (srExchRate N))).G + η) + 1

/-- The time bound of the adapter. -/
noncomputable def sr2lvkptadTAu (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  (L.nb + 22) ^ 4 * (30000000 * (sr2lvkpefLc L W η * (Nat.log2 N + 1)) ^ 4 *
    sr2lkrtaNbShape S L W η N es (sr2lvkptadSLb S η N es))

set_option maxHeartbeats 16000000 in
/-- **The cost of the adapter at the contract's instances.** -/
theorem sr2lvkptad_cost {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {η : ℚ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (N : ℕ) (es : List ℕ)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    (numR numI numJ w nP capA capB : ℕ) (hN : 1 ≤ N) (hdom : S.dom (es.map (srExchRate N)))
    (hR : numR ≤ sr2lvkpefSA S η N es)
    (hI : numI ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).A -
      (S.st (es.map (srExchRate N))).X + η))
    (hJ : numJ ≤ sr2lvkpefSB S η N es) (hP : nP ≤ numJ + 1)
    (hCA : capA ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).A + η))
    (hW2 : 2 ^ w ≤ 32 * srExpSizeExact N (S.w (es.map (srExchRate N))))
    (hSl : numJ ≤ nP * srExpSizeExact N ((S.w (es.map (srExchRate N))) -
      (S.st (es.map (srExchRate N))).G + η)) :
    sr2lkrtaMTA (sr2lvkpaeG L W η N es φ) L.nb (sr2lvkptuWb L W η N es numR numJ nP) numR numI
        numJ nP w capA capB ≤ sr2lvkptadTAu S L W η N es := by
  have hdom' : S.dom (sr2lvkdXs N es) := hdom
  have hok := sr2lvkpi_par_ok L W η N es (sr2lvkpWord L W η N es φ)
  obtain ⟨hwb, hn⟩ := sr2lvkptu_wb L W η N es numR numJ nP φ
  obtain ⟨hu, hwu⟩ := sr2lvkptad_u hL hset hW hη hη1 hN hdom hR hJ hP hW2
  have hnR : numR ≤ 2 ^ sr2lvkptuWb L W η N es numR numJ nP := by omega
  have hnJ : numJ ≤ 2 ^ sr2lvkptuWb L W η N es numR numJ nP := by omega
  have hSLb : sr2lvgSL numJ nP ≤ sr2lvkptadSLb S η N es := by
    unfold sr2lvgSL sr2lvkptadSLb
    have := Nat.div_le_of_le_mul hSl
    omega
  have h1 : ∀ r : ℚ, 1 ≤ srExpSizeExact N r := fun r => Nat.one_le_two_pow
  obtain ⟨hgK, hgFF, hgFO, hgMF, hgMO⟩ :=
    sr2lvkptad_par_widths L W η N es (sr2lvkpWord L W η N es φ) fun _ => 0
  have hRb : sr2lvkpefSA S η N es + 2 ^ ((sr2lvkpaeG L W η N es φ).MF +
      (sr2lvkpaeG L W η N es φ).MO) ≤
        sr2lvkpefSA S η N es + 2 ^ ((sr2lvkpefG0 L W η N es).MF + (sr2lvkpefG0 L W η N es).MO) :=
    le_of_eq (by rw [hgMF, hgMO])
  have hShape : ∀ a b c d e f h : ℕ, sr2lkrtaNShape (sr2lvkpaeG L W η N es φ) a b c d e f h =
      sr2lkrtaNShape (sr2lvkpefG0 L W η N es) a b c d e f h := fun a b c d e f h => by
    simp only [sr2lkrtaNShape, hgK, hgFF, hgFO]
  have hc := sr2lkrtaN_cost (g := sr2lvkpaeG L W η N es φ) hok (nb := L.nb)
    (Wb := sr2lvkptuWb L W η N es numR numJ nP) (numR := numR) (numI := numI) (numJ := numJ)
    (nP := nP) (w := w) (capA := capA) (capB := capB)
    (u := (L.nb + 22) * (sr2lvkpefLc L W η * (Nat.log2 N + 1)))
    (SA := sr2lvkpefSA S η N es) (SI := srExpSizeExact N ((S.st (es.map (srExchRate N))).A -
      (S.st (es.map (srExchRate N))).X + η)) (SB := sr2lvkpefSB S η N es)
    (SCA := srExpSizeExact N ((S.st (es.map (srExchRate N))).A + η))
    (SW := 32 * srExpSizeExact N (S.w (es.map (srExchRate N))))
    (Rb := sr2lvkpefSA S η N es + 2 ^ ((sr2lvkpefG0 L W η N es).MF + (sr2lvkpefG0 L W η N es).MO))
    (SLb := sr2lvkptadSLb S η N es)
    (by omega) hu hwu hnR hnJ hR hI hJ hP hCA hW2 hRb hSLb (h1 _) (h1 _) (h1 _) (h1 _)
    (by unfold sr2lvkptadSLb; omega)
  refine hc.trans (le_of_eq ?_)
  unfold sr2lvkptadTAu sr2lkrtaNbShape
  rw [hShape]
  ring

/-- The slot bound is at most `2 N^(w - G + η)`. -/
theorem sr2lvkptad_slb {S : Sr2NodeSpec} {L : Sr2LaySpec} (hset : Sr2StepSetup S L) {η : ℚ}
    (hη : 0 ≤ η) (N : ℕ) (es : List ℕ) (hdom : S.dom (es.map (srExchRate N))) (hN : 1 ≤ N) :
    (sr2lvkptadSLb S η N es : ℝ) ≤ 2 * (N : ℝ) ^ (((S.w (es.map (srExchRate N)) -
      (S.st (es.map (srExchRate N))).G + η : ℚ)) : ℝ) := by
  obtain ⟨parent, t, -, inv⟩ := hset _ hdom
  have h0 : (0 : ℚ) ≤ S.w (es.map (srExchRate N)) - (S.st (es.map (srExchRate N))).G + η := by
    have := inv.G_lt; linarith
  have h1 := srExpSizeExact_le_rpow hN h0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (1 : ℝ) ≤ (N : ℝ) ^ (((S.w (es.map (srExchRate N)) -
      (S.st (es.map (srExchRate N))).G + η : ℚ)) : ℝ) :=
    Real.one_le_rpow hN1 (by exact_mod_cast h0)
  unfold sr2lvkptadSLb
  rw [Nat.cast_add, Nat.cast_one]
  linarith

/-- **The polylog shape of `TAu`** (conjunct 4). -/
theorem sr2lvkptad_shape {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {η : ℚ} (hη : 0 < η)
    (hηm : η ≤ sr2LSlack ^ 2 / 16) :
    ∃ cA N1 : ℕ, ∀ (N : ℕ) (es : List ℕ), N1 ≤ N → S.dom (es.map (srExchRate N)) →
      ((sr2lvkptadTAu S L W η N es : ℕ) : ℝ) ≤ (cA : ℝ) *
        ((sr2lvkpefLc L W η * (Nat.log2 N + 1) : ℕ) : ℝ) ^ 4 *
        (N : ℝ) ^ ((sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
          (sr2lvkpKη L W : ℚ) * η : ℚ) : ℝ) := by
  obtain ⟨C0, hC0, hpad⟩ := sr2lvkptad_pad hL hset hF hW hη.le hηm
  obtain ⟨cA, N1, h⟩ := sr2lkrtaN_budget hL hset hF hW hη hηm (sr2LSlack / 2) C0
    (by have := sr2LSlack_pos; positivity) (by sr2_slack) hC0 hpad
    (sr2lvkptadSLb S η) (fun N es => sr2lvkpefLc L W η * (Nat.log2 N + 1)) 2
    (fun N es hdom hN => sr2lvkptad_slb hset hη.le N es hdom hN) (fun _ _ _ _ => le_rfl)
  refine ⟨(L.nb + 22) ^ 4 * cA, N1, fun N es hN hdom => ?_⟩
  obtain ⟨-, hb⟩ := h N es hN hdom
  have e : ((sr2lvkptadTAu S L W η N es : ℕ) : ℝ) = (((L.nb + 22) ^ 4 : ℕ) : ℝ) *
      ((30000000 * (sr2lvkpefLc L W η * (Nat.log2 N + 1)) ^ 4 *
        sr2lkrtaNbShape S L W η N es (sr2lvkptadSLb S η N es) : ℕ) : ℝ) := by
    unfold sr2lvkptadTAu; push_cast; ring
  rw [e]
  calc _ ≤ (((L.nb + 22) ^ 4 : ℕ) : ℝ) * ((cA : ℝ) *
        ((sr2lvkpefLc L W η * (Nat.log2 N + 1) : ℕ) : ℝ) ^ 4 *
        (N : ℝ) ^ ((sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
          (sr2lvkpKη L W : ℚ) * η : ℚ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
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
# S1a: the node driver, assembled (`ModSr2StepNodeDone`)

`sr2st_node_of_band_done : type_of% @sr2st_node_of_band`, from the entry `sr2ne_meets`
(`ModSr2StepNodeRun`), the callees `sr2nb_build_done`, `sr2nb_hist_band_done`, `sr2nr_rate_done`
(`ModSr2StepNodeRate`) and `sr2nh_hist_rate_done` (`ModSr2StepNodeHistDone`).

1. The callee specifications as named propositions (bodies of the contracts).
2. `sr2nd_loop`: the loop hypotheses `Sr2nlHyp` from the builder and band specifications.
3. `sr2nd_hyp`: the entry hypotheses `Sr2neHyp`.
4. The need envelope.
5. The final theorem.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Callee specifications -/

/-- Body of `Sr2NbBuildOK`. -/
def Sr2ndBuildSpec (P : Program) (i C : ℕ) : Prop :=
  ∀ (R : Program) (lim : Limits) (dp : ℕ) (numR numI numJ w : ℕ)
    (inst : SrListInst numR numI numJ w) (eyMask : Fin numI → Fin numJ → Bool) (μ : ℕ → ℤ)
    (csr : SrListCsr inst μ) (EY_MASK H s lo hi B : ℕ),
    1 ≤ s →
    (∀ (i : Fin numI) (j : Fin numJ),
      μ (EY_MASK + i.val * numJ + j.val) = if eyMask i j then 1 else 0) →
    (∀ (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)),
      μ (H + (v.val * numI + i.val) * 2 ^ w + d.val) = (srReqDegHist inst eyMask v i d : ℤ)) →
    (∀ a, (sr2stIn csr a ∨ (EY_MASK ≤ a ∧ a < EY_MASK + numI * numJ) ∨
      (H ≤ a ∧ a < H + numR * numI * 2 ^ w)) → a < B) →
    B + sr2nbSize numR numI numJ (csr.eOff numR) (csr.lOff (numR * numJ)) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → ((2 ^ (w + s) : ℕ) : ℤ) ≤ lim.word → (hi : ℤ) ≤ lim.word →
    dp < lim.depth →
    Meets lim (P ++ R) i dp
      ([(numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ), ((2 ^ s : ℕ) : ℤ)] ++
        sr2stCsrArgs csr ++ [(EY_MASK : ℤ), (H : ℤ), (lo : ℤ), (hi : ℤ), (B : ℤ)]) μ
      (C * (numI * numJ + numR * numJ + csr.eOff numR + csr.lOff (numR * numJ) + numR + 1))
      (fun _ μ' =>
        ∃ csr' : SrListCsr (sr2maInst (sr2nbInst inst (srReqDegHist inst eyMask) lo hi) eyMask s) μ',
          [csr'.T_TAB, csr'.E_OFF, csr'.E_I, csr'.E_D, csr'.L_OFF, csr'.L_VAL] =
            sr2nbAddr numR numI numJ (csr.eOff numR) B ∧
          csr'.eOff numR ≤ csr.eOff numR ∧ csr'.lOff (numR * numJ) ≤ csr.lOff (numR * numJ) ∧
          (∀ p < csr'.lOff (numR * numJ),
            0 ≤ μ' (csr'.L_VAL + p) ∧ μ' (csr'.L_VAL + p) < 2 ^ (w + s)) ∧
          ∀ a, (a < B ∨ B + sr2nbSize numR numI numJ (csr.eOff numR) (csr.lOff (numR * numJ)) ≤ a) →
            μ' a = μ a)

/-- First conjunct of `Sr2BandRate` (the band solver's correctness). -/
def Sr2ndBandSpec (S : Sr2NodeSpec) (η : ℚ) (N0 : ℕ) (P : Program) (i : ℕ)
    (steps : ℕ → List ℕ → ℕ → ℕ → ℕ) (need : List ℕ → Need) : Prop :=
  ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (Kd HIST SOLS_OUT SCRATCH : ℕ),
    N0 ≤ N → S.dom (es.map (srExchRate N)) →
    Sr2SizeEta N (S.st (es.map (srExchRate N))) η inst →
    Sr2TightOrd N (S.w (es.map (srExchRate N))) w →
    (∀ v i e, e ∈ inst.E v i → sr2stDeg inst v i e ≤ Kd) →
    (∀ (v : Fin numR) (i : Fin numI) (x : ZMod (2 ^ w)),
      (sr2stDeg inst v i x : ℤ) ≤ μ (HIST + (v.val * numI + i.val) * 2 ^ w + x.val)) →
    (∀ (v : Fin numR) (i : Fin numI),
      ∑ x : ZMod (2 ^ w), μ (HIST + (v.val * numI + i.val) * 2 ^ w + x.val) ≤ (inst.capB : ℤ)) →
    HIST + numR * numI * 2 ^ w ≤ SCRATCH →
    (∀ a, HIST ≤ a → a < HIST + numR * numI * 2 ^ w →
      a < SOLS_OUT ∨ SOLS_OUT + 5 * (srListSolsMasked inst sr2stAll).card ≤ a) →
    (need [N, numR, numI, numJ, 2 ^ w]).Ok lim SCRATCH dp →
    Sr2Room csr lim SCRATCH →
    SOLS_OUT + 5 * (srListSolsMasked inst sr2stAll).card ≤ SCRATCH →
    (∀ a, sr2stIn csr a →
      a < SOLS_OUT ∨ SOLS_OUT + 5 * (srListSolsMasked inst sr2stAll).card ≤ a) →
    Meets lim (P ++ R) i dp
      ([(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ)] ++ sr2stCsrArgs csr ++
        [(Kd : ℤ), (HIST : ℤ), (SOLS_OUT : ℤ), (SCRATCH : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
      (steps N es (csr.eOff numR) Kd) (sr2fsPost inst sr2stAll SOLS_OUT SCRATCH μ)

/-- Body of `Sr2SpecImpl`. -/
def Sr2ndSpecSpec (S : Sr2NodeSpec) (m : ℕ) (P : Program) (i C K : ℕ) (need : List ℕ → Need) :
    Prop :=
  ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (OUT : ℕ) (μ : ℕ → ℤ),
    es.length = m → S.dom (es.map (srExchRate N)) →
    (need [N]).Ok lim OUT dp →
    Meets lim (P ++ R) i dp ([(N : ℤ), (OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
      (C * (Nat.log2 N + es.sum + 2) ^ K)
      (fun _ μ' => Seg μ' OUT (sr2stSpecExps S N es) ∧ ∀ a < OUT, μ' a = μ a)

/-- First conjunct of `Sr2NhHistRate`. -/
def Sr2ndHistSpec (S : Sr2NodeSpec) (N0 : ℕ) (P : Program) (i : ℕ) (steps : ℕ → List ℕ → ℕ)
    (need : List ℕ → Need) : Prop :=
  ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w : ℕ)
    (inst : SrListInst numR numI numJ w) (eyMask : Fin numI → Fin numJ → Bool) (μ : ℕ → ℤ)
    (csr : SrListCsr inst μ) (EY_MASK H : ℕ),
    N0 ≤ N → S.dom (es.map (srExchRate N)) →
    Sr2NodePre N (S.st (es.map (srExchRate N))) (S.w (es.map (srExchRate N)))
      numR numI numJ w inst →
    (∀ (i : Fin numI) (j : Fin numJ),
      μ (EY_MASK + i.val * numJ + j.val) = if eyMask i j then 1 else 0) →
    (∀ a, (sr2stIn csr a ∨ (EY_MASK ≤ a ∧ a < EY_MASK + numI * numJ)) → a < H) →
    (need [N, numR, numI, numJ, 2 ^ w]).Ok lim (H + numR * numI * 2 ^ w) dp →
    Meets lim (P ++ R) i dp
      ([(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ)] ++ sr2stCsrArgs csr ++
        [(EY_MASK : ℤ), (H : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
      (steps N es)
      (fun _ μ' =>
        (∀ (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)),
          μ' (H + (v.val * numI + i.val) * 2 ^ w + d.val) =
            (srReqDegHist inst eyMask v i d : ℤ)) ∧
        ∀ a < H, μ' a = μ a)

/-- Body of `Sr2NbHistOK`. -/
def Sr2ndHBSpec (P : Program) (i C : ℕ) : Prop :=
  ∀ (R : Program) (lim : Limits) (dp : ℕ) (numR numI numJ w : ℕ)
    (inst : SrListInst numR numI numJ w) (mask : Fin numI → Fin numJ → Bool) (μ : ℕ → ℤ)
    (csr : SrListCsr inst μ) (H HB s : ℕ),
    1 ≤ s →
    (∀ (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)),
      μ (H + (v.val * numI + i.val) * 2 ^ w + d.val) = (srReqDegHist inst mask v i d : ℤ)) →
    (∀ a, (sr2stIn csr a ∨ (H ≤ a ∧ a < H + numR * numI * 2 ^ w)) → a < HB) →
    HB + numR * numI * 2 ^ (w + s) + numR * 2 ^ w ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → ((2 ^ (w + s) : ℕ) : ℤ) ≤ lim.word → (numJ : ℤ) ≤ lim.word →
    dp < lim.depth →
    Meets lim (P ++ R) i dp
      ([(numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ), ((2 ^ s : ℕ) : ℤ)] ++
        sr2stCsrArgs csr ++ [(H : ℤ), (HB : ℤ)]) μ
      (C * (numR * numI * 2 ^ (w + s) + numR * 2 ^ w + numR * numJ + csr.lOff (numR * numJ) + 1))
      (fun _ μ' =>
        (∀ (v : Fin numR) (i : Fin numI) (x : ZMod (2 ^ (w + s))),
          (sr2stDeg (sr2maInst inst mask s) v i x : ℤ) ≤
            μ' (HB + (v.val * numI + i.val) * 2 ^ (w + s) + x.val)) ∧
        (∀ (v : Fin numR) (i : Fin numI),
          ∑ x : ZMod (2 ^ (w + s)), μ' (HB + (v.val * numI + i.val) * 2 ^ (w + s) + x.val) ≤
            2 * (inst.capB : ℤ)) ∧
        ∀ a, (a < HB ∨ HB + numR * numI * 2 ^ (w + s) + numR * 2 ^ w ≤ a) → μ' a = μ a)

/-! ## 2. The loop hypotheses -/

section loop

variable {S : Sr2NodeSpec} {η : ℚ} {N0b : ℕ} {Pb Pd Qb Qd B : Program} {ib id CB : ℕ}
  {stB : ℕ → List ℕ → ℕ → ℕ → ℕ} {needB : List ℕ → Need}
  {lim : Limits} {d m : ℕ} {numR numI numJ w s : ℕ}
  {inst : SrListInst numR numI numJ w} {mask : Fin numI → Fin numJ → Bool} {μ0 : ℕ → ℤ}
  {csr0 : SrListCsr inst μ0} {N Kd0 EY_MASK H SOLS_OUT Bb : ℕ} {es : List ℕ}

set_option maxHeartbeats 4000000 in
theorem sr2nd_loop (hbS : Sr2ndBuildSpec Pb ib CB) (hdS : Sr2ndBandSpec S η N0b Pd id stB needB)
    (hQb : Program.behind Qb Pb <+: B) (hQd : Program.behind Qd Pd <+: B) (R : Program)
    (hs : 1 ≤ s) (hK : 1 ≤ Kd0) (hK2 : Kd0 ≤ 2 * numJ + 1) (hm : es.length = m)
    (hmask : ∀ (i : Fin numI) (j : Fin numJ),
      μ0 (EY_MASK + i.val * numJ + j.val) = if mask i j then 1 else 0)
    (hhist : ∀ (v : Fin numR) (i : Fin numI) (d : ZMod (2 ^ w)),
      μ0 (H + (v.val * numI + i.val) * 2 ^ w + d.val) = (srReqDegHist inst mask v i d : ℤ))
    (inB : ∀ a, (sr2stIn csr0 a ∨ (EY_MASK ≤ a ∧ a < EY_MASK + numI * numJ) ∨
      (H ≤ a ∧ a < H + numR * numI * 2 ^ w + numR * numI * 2 ^ (w + s))) →
      a < Bb ∧ (a < SOLS_OUT ∨ SOLS_OUT + 5 * (srListSolsMasked inst mask).card ≤ a))
    (hHB : H + numR * numI * 2 ^ w + numR * numI * 2 ^ (w + s) ≤ Bb)
    (hbdeg : ∀ (v : Fin numR) (i : Fin numI) (x : ZMod (2 ^ (w + s))),
      (sr2stDeg (sr2maInst inst mask s) v i x : ℤ) ≤
        μ0 (H + numR * numI * 2 ^ w + (v.val * numI + i.val) * 2 ^ (w + s) + x.val))
    (hbsum : ∀ (v : Fin numR) (i : Fin numI),
      ∑ x : ZMod (2 ^ (w + s)),
        μ0 (H + numR * numI * 2 ^ w + (v.val * numI + i.val) * 2 ^ (w + s) + x.val) ≤
        2 * (inst.capB : ℤ))
    (outB : SOLS_OUT + 5 * (srListSolsMasked inst mask).card ≤ Bb)
    (hsent : Bb + sr2nbSize numR numI numJ (csr0.eOff numR) (csr0.lOff (numR * numJ)) +
      2 ^ (w + s + 1) ≤ lim.space)
    (sw : (lim.space : ℤ) ≤ lim.word) (w5 : (5 : ℤ) ≤ lim.word)
    (wJ : ((4 * numJ + 3 : ℕ) : ℤ) ≤ lim.word)
    (wQ : ((2 ^ (w + s) : ℕ) : ℤ) ≤ lim.word)
    (hdep : d + 2 ≤ lim.depth)
    (hN0 : N0b ≤ N) (hdom : S.dom (es.map (srExchRate N)))
    (hzR : numR ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η))
    (hzI : numI ≤ srExpSizeExact N
      ((S.st (es.map (srExchRate N))).A - (S.st (es.map (srExchRate N))).X + η))
    (hzJ : numJ ≤ srExpSizeExact N
      ((S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η))
    (hzA : inst.capA ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).A + η))
    (hzB : 2 * inst.capB ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B + η))
    (htight : Sr2TightOrd N (S.w (es.map (srExchRate N))) (w + s))
    (hneed : (needB [N, numR, numI, numJ, 2 ^ (w + s)]).Ok lim
      (Bb + sr2nbSize numR numI numJ (csr0.eOff numR) (csr0.lOff (numR * numJ))) (d + 1)) :
    Sr2nlHyp lim (B ++ R) d (ib + Qb.length) (id + Qd.length) CB m s inst mask μ0 csr0 N Kd0
      EY_MASK H SOLS_OUT Bb es (stB N es) := by
  have hsp : Bb + sr2nbSize numR numI numJ (csr0.eOff numR) (csr0.lOff (numR * numJ)) ≤
      lim.space := by
    have : 0 < 2 ^ (w + s + 1) := Nat.two_pow_pos _
    omega
  have hhi : ∀ j < sr2nlN Kd0 numJ, sr2nlHi Kd0 j ≤ 2 * numJ + 1 := fun j hj =>
    sr2nk_hi_le hK hK2 hj
  refine ⟨hs, hK, hm, hmask, hhist, inB, hHB, hbdeg, hbsum, outB, hsp, sw, w5, ?_, by omega,
    ?_, ?_⟩
  · intro j hj
    have := hhi j hj
    have : ((2 * sr2nlHi Kd0 j + 1 : ℕ) : ℤ) ≤ ((4 * numJ + 3 : ℕ) : ℤ) := by
      exact_mod_cast (by omega)
    omega
  · -- the builder
    intro j hj μ csr heO hlO hin hmk hH
    have h1 := hbS [] lim (d + 1) numR numI numJ w inst mask μ csr EY_MASK H s
      (sr2nlLo Kd0 j) (sr2nlHi Kd0 j) Bb hs hmk hH
      (fun a ha => by
        rcases ha with ha | ha | ha
        · exact (inB a (Or.inl (hin a ha))).1
        · exact (inB a (Or.inr (Or.inl ha))).1
        · exact (inB a (Or.inr (Or.inr ⟨ha.1, by omega⟩))).1)
      (by rw [heO, hlO]; exact hsp) sw wQ
      (by
        have := hhi j hj
        have : ((sr2nlHi Kd0 j : ℕ) : ℤ) ≤ ((4 * numJ + 3 : ℕ) : ℤ) := by
          exact_mod_cast (by omega)
        omega)
      (by omega)
    have h2 := sr2n_link hQb h1 R
    rw [heO, hlO] at h2
    exact h2
  · -- the band solver
    intro j hj μ csr' OUT hadr hlr heO hlO hout hSO hout2 hdeg hsum
    set SCR := Bb + sr2nbSize numR numI numJ (csr0.eOff numR) (csr0.lOff (numR * numJ)) with hSCR
    have hma := sr2nl_masked_all (sr2nlBand s inst mask Kd0 j)
    simp only [List.cons.injEq, sr2nbAddr] at hadr
    obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := hadr
    have hSZ : sr2nbSize numR numI numJ (csr0.eOff numR) (csr0.lOff (numR * numJ)) =
        numI * numJ + (numR + 1) + csr0.eOff numR + csr0.eOff numR + (numR * numJ + 1) +
          csr0.lOff (numR * numJ) := rfl
    have hin' : ∀ a, sr2stIn csr' a → Bb ≤ a ∧ a < SCR := by
      intro a ha
      simp only [sr2stIn] at ha
      omega
    have h1 := hdS [] lim (d + 1) N es numR numI numJ (w + s) (sr2nlBand s inst mask Kd0 j) μ csr'
      (sr2nlHi Kd0 j) (H + numR * numI * 2 ^ w) OUT SCR hN0 hdom
      ⟨hzR, hzI, hzJ, hzA, hzB⟩ htight
      (fun v i e he => sr2nb_deg_le hs inst mask _ _ v i e he) hdeg hsum
      (by omega)
      (fun a ha1 ha2 => by
        rw [hma]
        rcases (inB a (Or.inr (Or.inr ⟨by omega, by omega⟩))).2 with h | h
        · left; omega
        · right; omega)
      hneed
      ⟨fun a ha => (hin' a ha).2, by
        rw [pow_succ] at hsent ⊢
        omega, hlr⟩
      (by rw [hma]; omega)
      (fun a ha => by
        have := (hin' a ha).1
        rw [hma]; right; omega)
    have h2 := sr2n_link hQd h1 R
    rw [sr2nb_reads_adapt] at h2
    exact h2

end loop

/-! ## 3. The entry hypotheses -/

section entry

variable {S : Sr2NodeSpec} {η : ℚ} {m N0h N0b : ℕ}
  {Ps Ph Phb Pb Pd Qs Qh Qhb Qb Qd B : Program} {iS0 iH0 iHB0 ib id Cs Ks CHB CB : ℕ}
  {stH : ℕ → List ℕ → ℕ} {stB : ℕ → List ℕ → ℕ → ℕ → ℕ} {needS needH needB : List ℕ → Need}
  {lim : Limits} {dp : ℕ} {numR numI numJ w s : ℕ}
  {inst : SrListInst numR numI numJ w} {mask : Fin numI → Fin numJ → Bool} {μ : ℕ → ℤ}
  {csr : SrListCsr inst μ} {N ew eB Kd0 EY_MASK SOLS_OUT SCRATCH : ℕ} {es : List ℕ}

set_option maxHeartbeats 4000000 in
theorem sr2nd_hyp (hsS : Sr2ndSpecSpec S m Ps iS0 Cs Ks needS)
    (hhS : Sr2ndHistSpec S N0h Ph iH0 stH needH) (hhbS : Sr2ndHBSpec Phb iHB0 CHB)
    (hbS : Sr2ndBuildSpec Pb ib CB) (hdS : Sr2ndBandSpec S η N0b Pd id stB needB)
    (hQs : Program.behind Qs Ps <+: B) (hQh : Program.behind Qh Ph <+: B)
    (hQhb : Program.behind Qhb Phb <+: B)
    (hQb : Program.behind Qb Pb <+: B) (hQd : Program.behind Qd Pd <+: B) (R : Program)
    (hpL : (B ++ R)[1]? = some (sr2nlBody (ib + Qb.length) (id + Qd.length) m))
    (hpD : (B ++ R)[2]? = some sr2maDownBody)
    (hm : es.length = m) (hN0h : N0h ≤ N) (hN0b : N0b ≤ N) (hdom : S.dom (es.map (srExchRate N)))
    (hpre : Sr2NodePre N (S.st (es.map (srExchRate N))) (S.w (es.map (srExchRate N)))
      numR numI numJ w inst)
    (hs : w + s = max (w + 1) ew)
    (hew : ew = srDyadicExpExact (Nat.log2 N) (S.w (es.map (srExchRate N))))
    (heB : eB = srDyadicExpExact (Nat.log2 N) (S.st (es.map (srExchRate N))).B)
    (hKd : Kd0 = sr2neKd0 ew eB numJ)
    (hmask : ∀ (i : Fin numI) (j : Fin numJ),
      μ (EY_MASK + i.val * numJ + j.val) = if mask i j then 1 else 0)
    (inS : ∀ a, (sr2stIn csr a ∨ (EY_MASK ≤ a ∧ a < EY_MASK + numI * numJ)) →
      a < SCRATCH ∧ (a < SOLS_OUT ∨ SOLS_OUT + 5 * (srListSolsMasked inst mask).card ≤ a))
    (outS : SOLS_OUT + 5 * (srListSolsMasked inst mask).card ≤ SCRATCH)
    (sw : (lim.space : ℤ) ≤ lim.word)
    (hsent : sr2neBb SCRATCH numR numI w s +
      sr2nbSize numR numI numJ (csr.eOff numR) (csr.lOff (numR * numJ)) + 2 ^ (w + s + 1) ≤
        lim.space)
    (wQ : ((2 ^ (w + s) + 5 : ℕ) : ℤ) ≤ lim.word) (weB : (eB : ℤ) ≤ lim.word)
    (wJ : ((4 * numJ + 3 : ℕ) : ℤ) ≤ lim.word)
    (hdep : dp + 3 ≤ lim.depth)
    (hzR : numR ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η))
    (hzI : numI ≤ srExpSizeExact N
      ((S.st (es.map (srExchRate N))).A - (S.st (es.map (srExchRate N))).X + η))
    (hzJ : numJ ≤ srExpSizeExact N
      ((S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η))
    (hzA : inst.capA ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).A + η))
    (hzB : 2 * inst.capB ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B + η))
    (htight : Sr2TightOrd N (S.w (es.map (srExchRate N))) (w + s))
    (hnS : (needS [N]).Ok lim SCRATCH (dp + 1))
    (hnH : (needH [N, numR, numI, numJ, 2 ^ w]).Ok lim (SCRATCH + 7 + numR * numI * 2 ^ w)
      (dp + 1))
    (hnB : (needB [N, numR, numI, numJ, 2 ^ (w + s)]).Ok lim
      (sr2neBb SCRATCH numR numI w s +
        sr2nbSize numR numI numJ (csr.eOff numR) (csr.lOff (numR * numJ))) (dp + 2)) :
    Sr2neHyp lim (B ++ R) dp (iS0 + Qs.length) (iH0 + Qh.length) (iHB0 + Qhb.length) 1 2
      (ib + Qb.length) (id + Qd.length) CB m N es inst mask μ csr EY_MASK SOLS_OUT SCRATCH
      (sr2stSpecExps S N es) ew eB s Kd0 (Cs * (Nat.log2 N + es.sum + 2) ^ Ks) (stH N es)
      (CHB * (numR * numI * 2 ^ (w + s) + numR * 2 ^ w + numR * numJ +
        csr.lOff (numR * numJ) + 1)) (stB N es) := by
  have hs1 : 1 ≤ s := by omega
  have hK : 1 ≤ Kd0 := hKd ▸ sr2nk_kd0_pos ew eB numJ
  have hK2 : Kd0 ≤ 2 * numJ + 1 := hKd ▸ sr2nk_kd0_le ew eB numJ
  have hSZ : sr2nbSize numR numI numJ (csr.eOff numR) (csr.lOff (numR * numJ)) =
      numI * numJ + (numR + 1) + csr.eOff numR + csr.eOff numR + (numR * numJ + 1) +
        csr.lOff (numR * numJ) := rfl
  have hQs' : 2 ^ w ≤ 2 ^ (w + s) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hRIs : numR * numI * 2 ^ w ≤ numR * numI * 2 ^ (w + s) := Nat.mul_le_mul_left _ hQs'
  have hsp2 : 2 ^ (w + s) ≤ 2 ^ (w + s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [sr2neBb, sr2neHB] at hsent hnB
  have hwQ1 : ((2 ^ (w + s) : ℕ) : ℤ) ≤ lim.word := by push_cast at wQ ⊢; omega
  have hwJ : (numJ : ℤ) ≤ lim.word := by push_cast at wJ; omega
  refine ⟨hpL, hpD, hm, hs, hKd, hmask, inS, outS, ?_, ?_, ?_, sw, ?_, wQ, weB,
    by push_cast at wJ ⊢; omega, by push_cast at wJ; omega, by omega, ?_, ?_, ?_, ?_⟩
  · simp [sr2stSpecExps, hew]
  · simp [sr2stSpecExps, heB]
  · simp [sr2stSpecExps]
  · simp only [sr2neBb, sr2neHB]; omega
  · -- spec
    exact sr2n_link hQs (hsS [] lim (dp + 1) N es SCRATCH μ hm hdom hnS) R
  · -- histogram
    intro μ1 h1 hmk
    exact sr2n_link hQh (hhS [] lim (dp + 1) N es numR numI numJ w inst mask μ1
      (sr2nlCsrMove csr h1) EY_MASK (SCRATCH + 7) hN0h hdom hpre hmk
      (fun a ha => by have := (inS a ha).1; omega) hnH) R
  · -- band degree table
    intro μ2 h2 hH
    exact sr2n_link hQhb (hhbS [] lim (dp + 1) numR numI numJ w inst mask μ2
      (sr2nlCsrMove csr h2) (SCRATCH + 7) (sr2neHB SCRATCH numR numI w) s hs1 hH
      (fun a ha => by
        rcases ha with ha | ha
        · have := (inS a (Or.inl ha)).1; simp only [sr2neHB]; omega
        · simp only [sr2neHB]; omega)
      (by simp only [sr2neHB]; omega) sw hwQ1 hwJ (by omega)) R
  · -- the loop
    intro μ3 h3 hmk hH hbd hbs
    refine sr2nd_loop (S := S) (η := η) hbS hdS hQb hQd R hs1 hK hK2 hm hmk hH ?_ ?_ hbd hbs
      (by simp only [sr2neBb, sr2neHB]; omega) ?_ sw (by push_cast at wQ; omega) wJ hwQ1
      (by omega) hN0b hdom hzR hzI hzJ hzA hzB htight ?_
    · intro a ha
      rcases ha with ha | ha | ha
      · have := inS a (Or.inl ha); simp only [sr2neBb, sr2neHB]; exact ⟨by omega, this.2⟩
      · have := inS a (Or.inr ha); simp only [sr2neBb, sr2neHB]; exact ⟨by omega, this.2⟩
      · simp only [sr2neBb, sr2neHB]; exact ⟨by omega, Or.inr (by omega)⟩
    · simp only [sr2neBb, sr2neHB]; omega
    · simp only [sr2neBb, sr2neHB, sr2nlCsrMove_eOff, sr2nlCsrMove_lOff]; omega
    · simpa only [sr2neBb, sr2neHB, sr2nlCsrMove_eOff, sr2nlCsrMove_lOff,
        show dp + 1 + 1 = dp + 2 from rfl] using hnB

end entry

/-! ## 4. The need envelope -/

/-- The envelope need `2^s U^k` in every field. -/
def sr2ndEnv (s k : ℕ) (ps : List ℕ) : Need :=
  { word := polyBound s k ps, cells := polyBound s k ps, depth := polyBound s k ps }

theorem sr2ndEnv_poly (s k : ℕ) : PolyNeedN (sr2ndEnv s k) :=
  ⟨s, k, fun _ => ⟨le_rfl, le_rfl, le_rfl⟩⟩

theorem sr2nd_G_le {N R I J Q Q' eT lT : ℕ} (hQ' : Q' ≤ 2 * Q + N) (heT : eT ≤ R * (I * Q))
    (hlT : lT ≤ R * J * Q) :
    7 + R * I * Q + R * I * Q' + R * Q + (I * J + (R + 1) + eT + eT + (R * J + 1) + lT) +
        2 * Q' + 5 + 3 * N + 4 * J + 3 ≤
      64 * ((N + 1) * ((R + 1) * ((I + 1) * ((J + 1) * (Q + 1))))) ^ 2 := by
  obtain ⟨h1, hN, hR, hI, hJ, hQ, hRIQ, hRJQ, hIJ, hRJ, hRQ, hRI⟩ := sr2n_U_facts N R I J Q
  set U := (N + 1) * ((R + 1) * ((I + 1) * ((J + 1) * (Q + 1))))
  have hQ'U : Q' ≤ 3 * U := by omega
  have e1 : R * I * Q' ≤ U * (3 * U) := Nat.mul_le_mul hRI hQ'U
  have e2 : R * (I * Q) = R * I * Q := by ring
  have hU2 : U ≤ U ^ 2 := by nlinarith
  nlinarith

set_option maxHeartbeats 4000000 in
theorem sr2nd_need {sS kS sH kH sB kB : ℕ} {needS needH needB : List ℕ → Need}
    (hS : ∀ ps, (needS ps).word ≤ polyBound sS kS ps ∧ (needS ps).cells ≤ polyBound sS kS ps ∧
      (needS ps).depth ≤ polyBound sS kS ps)
    (hH : ∀ ps, (needH ps).word ≤ polyBound sH kH ps ∧ (needH ps).cells ≤ polyBound sH kH ps ∧
      (needH ps).depth ≤ polyBound sH kH ps)
    (hB : ∀ ps, (needB ps).word ≤ polyBound sB kB ps ∧ (needB ps).cells ≤ polyBound sB kB ps ∧
      (needB ps).depth ≤ polyBound sB kB ps)
    {lim : Limits} {dp N R I J w s eT lT eB SCRATCH : ℕ}
    (hQ' : 2 ^ (w + s) ≤ 2 * 2 ^ w + N) (heT : eT ≤ R * (I * 2 ^ w)) (hlT : lT ≤ R * J * 2 ^ w)
    (heB : eB ≤ 3 * N)
    (hok : (sr2ndEnv (sS + sH + sB + 2 * kB + 8) (kS + kH + 2 * kB + 2)
      [N, R, I, J, 2 ^ w]).Ok lim SCRATCH dp) :
    (lim.space : ℤ) ≤ lim.word ∧
    sr2neBb SCRATCH R I w s + sr2nbSize R I J eT lT + 2 ^ (w + s + 1) ≤ lim.space ∧
    ((2 ^ (w + s) + 5 : ℕ) : ℤ) ≤ lim.word ∧ (eB : ℤ) ≤ lim.word ∧
    ((4 * J + 3 : ℕ) : ℤ) ≤ lim.word ∧ dp + 3 ≤ lim.depth ∧
    (needS [N]).Ok lim SCRATCH (dp + 1) ∧
    (needH [N, R, I, J, 2 ^ w]).Ok lim (SCRATCH + 7 + R * I * 2 ^ w) (dp + 1) ∧
    (needB [N, R, I, J, 2 ^ (w + s)]).Ok lim
      (sr2neBb SCRATCH R I w s + sr2nbSize R I J eT lT) (dp + 2) := by
  obtain ⟨h1, hN, hR, hI, hJ, hQ, hRIQ, hRJQ, hIJ, hRJ, hRQ, hRI⟩ :=
    sr2n_U_facts N R I J (2 ^ w)
  have hG := sr2nd_G_le hQ' heT hlT
  have hSZ : sr2nbSize R I J eT lT = I * J + (R + 1) + eT + eT + (R * J + 1) + lT := rfl
  have hsucc : 2 ^ (w + s + 1) = 2 * 2 ^ (w + s) := by rw [pow_succ]; ring
  simp only [sr2neBb, sr2neHB, hSZ, hsucc]
  set Q := 2 ^ w with hQdef
  set Q' := 2 ^ (w + s) with hQ'def
  set U := (N + 1) * ((R + 1) * ((I + 1) * ((J + 1) * (Q + 1)))) with hU
  set kE := kS + kH + 2 * kB + 2 with hkE
  set V := U ^ kE with hV
  set a := 2 ^ (sS + sH + sB + 2 * kB) with ha
  have hP : polyBound (sS + sH + sB + 2 * kB + 8) kE [N, R, I, J, Q] = a * V * 256 := by
    rw [sr2n_polyBound5, ← hU, ← hV, pow_add, ← ha, Nat.mul_right_comm]; rfl
  obtain ⟨hw, hc, hsp, hd⟩ := hok
  simp only [sr2ndEnv, hP] at hw hc hd
  have hV1 : 1 ≤ V := Nat.one_le_pow _ _ h1
  have hU2 : U ^ 2 ≤ V := Nat.pow_le_pow_right h1 (by omega)
  have ha1 : 1 ≤ a := Nat.one_le_two_pow
  have hVa : V ≤ a * V := Nat.le_mul_of_pos_left _ ha1
  -- the three callee needs are at most `a V`
  have hMS : polyBound sS kS [N] ≤ a * V := by
    simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
      ((Nat.pow_le_pow_left hN kS).trans (Nat.pow_le_pow_right h1 (by omega)))
  have hMH : polyBound sH kH [N, R, I, J, Q] ≤ a * V := by
    rw [sr2n_polyBound5]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
      (Nat.pow_le_pow_right h1 (by omega))
  have hMB : polyBound sB kB [N, R, I, J, Q'] ≤ a * V := by
    rw [sr2n_polyBound5]
    clear_value U
    have hQU : Q ≤ Q * U := Nat.le_mul_of_pos_right _ h1
    have hQ'U : Q' + 1 ≤ (Q + 1) * (3 * U) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_left_comm]; omega
    have hprod : (N + 1) * ((R + 1) * ((I + 1) * ((J + 1) * (Q' + 1)))) ≤ 4 * U ^ 2 := by
      calc (N + 1) * ((R + 1) * ((I + 1) * ((J + 1) * (Q' + 1))))
          ≤ (N + 1) * ((R + 1) * ((I + 1) * ((J + 1) * ((Q + 1) * (3 * U))))) := by gcongr
        _ = 3 * U ^ 2 := by rw [sr2pk_mul5_comm, ← hU]; ring
        _ ≤ 4 * U ^ 2 := by omega
    calc 2 ^ sB * ((N + 1) * ((R + 1) * ((I + 1) * ((J + 1) * (Q' + 1))))) ^ kB
        ≤ 2 ^ (sB + 2 * kB) * U ^ (2 * kB) := sr2pk_pow_le (a := 2) hprod
      _ ≤ a * V := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
          (Nat.pow_le_pow_right h1 (by omega))
  obtain ⟨sw1, sc1, sd1⟩ := hS [N]
  obtain ⟨hw1, hc1, hd1⟩ := hH [N, R, I, J, Q]
  obtain ⟨bw1, bc1, bd1⟩ := hB [N, R, I, J, Q']
  clear_value a V kE U Q' Q
  have hG' : 64 * U ^ 2 ≤ 64 * (a * V) := by omega
  have hspw : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx => by
    have : (x : ℤ) ≤ lim.space := by exact_mod_cast hx
    omega
  have hwd : ∀ x : ℕ, x ≤ a * V → (x : ℤ) ≤ lim.word := fun x hx => by
    have : (x : ℤ) ≤ ((a * V * 256 : ℕ) : ℤ) := by exact_mod_cast (by omega)
    omega
  refine ⟨hsp, by omega, hspw _ (by omega), hspw _ (by omega), hspw _ (by omega), by omega,
    ⟨hwd _ (by omega), by omega, hsp, by omega⟩, ⟨hwd _ (by omega), by omega, hsp, by omega⟩,
    ⟨hwd _ (by omega), by omega, hsp, by omega⟩⟩

/-! ## 5. The node driver -/

set_option maxHeartbeats 8000000 in
/-- **S1a. Node driver, outer part.** -/
theorem sr2st_node_of_band_done : stub_pi% @sr2st_node_of_band.stmt := by
  intro S L m har hspec hset hF hbd h ε hε
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨N0h, Ph, iH0, stH, needH, Ch, Kh, -, -, hpH, hhS, hRH⟩ :=
    sr2nh_hist_rate_done har hspec hset (ε / 2) hε2
  obtain ⟨Ps, iS0, Cs, Ks, needS, hpS, hsS⟩ := hspec
  obtain ⟨Phb, iHB0, CHB, hhbS⟩ := sr2nb_hist_band_done
  obtain ⟨Pb, ib, CB, hbS⟩ := sr2nb_build_done
  obtain ⟨η, N0b, Pd, iD0, stB, needB, Cb, Kb, hη, -, -, hpB, hdS, hRB⟩ := h (ε / 2) hε2
  obtain ⟨C, K, N1, hC, hrate⟩ :=
    sr2nr_rate_done hset hF hbd hε m Cs Ks stH Ch Kh N0h hRH CHB CB stB Cb Kb N0b hRB
  obtain ⟨sS, kS, hSb⟩ := hpS
  obtain ⟨sH, kH, hHb⟩ := hpH
  obtain ⟨sB, kB, hBb⟩ := hpB
  set T := ⌈(4 : ℚ) / η⌉₊ with hTdef
  refine ⟨max (max N0h N0b) (max N1 (2 ^ T)), sr2nProg m Ps Ph Phb Pb Pd iS0 iH0 iHB0 ib iD0, 0,
    fun N es I => ⌊sr2fsCost C K ε N (S.st (es.map (srExchRate N))) (S.w (es.map (srExchRate N)))
      (S.d (es.map (srExchRate N))) I⌋₊,
    sr2ndEnv (sS + sH + sB + 2 * kB + 8) (kS + kH + 2 * kB + 2), C, K,
    le_trans Nat.one_le_two_pow (le_trans (le_max_right _ _) (le_max_right _ _)), hC,
    sr2ndEnv_poly _ _, ?_, ?_⟩
  · intro R lim dp N es numR numI numJ w inst eyMask T_TAB E_OFF E_I E_D L_OFF L_VAL EY_MASK
      SOLS_OUT SCRATCH μ csr hN hdom hpre hT1 hE1 hEI hED hLO hLV hmask hneed hs1 hs2 hs3 hs4 hs5
      hs6 hs7 hs8 hs9 hdisj
    subst hT1 hE1 hEI hED hLO hLV
    rw [sr2nb_red_eq]
    have hNh : N0h ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
    have hNb : N0b ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
    have hN1 : N1 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
    have hN2 : 2 ^ T ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
    have hN0 : N ≠ 0 := by have := @Nat.one_le_two_pow T; omega
    have hm : es.length = m := by simpa using har _ hdom
    obtain ⟨parent, t, ht, hinv⟩ := hset _ hdom
    have hσ : (0 : ℚ) < sr2LSlack := by sr2_slack
    have hwo0 : 0 ≤ S.w (es.map (srExchRate N)) := le_trans hinv.X_nonneg hinv.X_le
    have hwo1 : S.w (es.map (srExchRate N)) ≤ 1 := by have := hinv.w_lt; linarith
    have hR0 : 0 ≤ (S.st (es.map (srExchRate N))).R := by
      have := hinv.RG; have := hinv.G_lt; have := hinv.w_lt; linarith
    have hAX : 0 ≤ (S.st (es.map (srExchRate N))).A - (S.st (es.map (srExchRate N))).X := by
      have := hinv.A_gt; have := hinv.X_le; have := hinv.w_lt; linarith
    have hBG : 0 ≤ (S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G := by
      have := hinv.B_gt; have := hinv.G_lt; have := hinv.w_lt; linarith
    have hA0 : 0 ≤ (S.st (es.map (srExchRate N))).A := by have := hinv.A_gt; linarith
    have hB0 : 0 ≤ (S.st (es.map (srExchRate N))).B := by have := hinv.B_gt; linarith
    have hB3 : (S.st (es.map (srExchRate N))).B ≤ 3 := by
      have := hF _ hdom; unfold sr2fsF at this; linarith
    have hlog : T ≤ Nat.log2 N := (Nat.le_log2 hN0).2 hN2
    have hL4 : (4 : ℚ) ≤ (Nat.log2 N : ℚ) * η := by
      have h1 : (4 : ℚ) / η ≤ T := Nat.le_ceil _
      have h2 : (T : ℚ) ≤ Nat.log2 N := by exact_mod_cast hlog
      rw [div_le_iff₀ hη] at h1
      nlinarith
    have hL3 : (3 : ℚ) ≤ (Nat.log2 N : ℚ) * η := by linarith
    set ew := srDyadicExpExact (Nat.log2 N) (S.w (es.map (srExchRate N))) with hew
    set eB := srDyadicExpExact (Nat.log2 N) (S.st (es.map (srExchRate N))).B with heB
    set s := max (w + 1) ew - w with hsdef
    set Kd0 := sr2neKd0 ew eB numJ with hKd
    have hs : w + s = max (w + 1) ew := by omega
    have hLN : Nat.log2 N ≤ N := Nat.log2_le_self N
    have hew_le : ew ≤ Nat.log2 N := by
      have h1 := srDyadicExpExact_le_mul (Nat.log2 N) hwo0
      have h2 : ((S.w (es.map (srExchRate N)) : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hwo1
      have h3 : (0 : ℝ) ≤ (Nat.log2 N : ℝ) := Nat.cast_nonneg _
      have : (ew : ℝ) ≤ (Nat.log2 N : ℝ) := by nlinarith
      exact_mod_cast this
    have h2ew : 2 ^ ew ≤ N :=
      (Nat.pow_le_pow_right (by norm_num) hew_le).trans (Nat.log2_self_le hN0)
    have hQ' : 2 ^ (w + s) ≤ 2 * 2 ^ w + N := by
      rw [hs]
      rcases le_total (w + 1) ew with hh | hh
      · rw [max_eq_right hh]; omega
      · rw [max_eq_left hh, pow_succ]; omega
    have heB3 : eB ≤ 3 * N := by
      have h1 := srDyadicExpExact_le_mul (Nat.log2 N) hB0
      have h2 : (((S.st (es.map (srExchRate N))).B : ℚ) : ℝ) ≤ 3 := by exact_mod_cast hB3
      have h3 : (0 : ℝ) ≤ (Nat.log2 N : ℝ) := Nat.cast_nonneg _
      have h4 : (Nat.log2 N : ℝ) ≤ N := by exact_mod_cast hLN
      have : (eB : ℝ) ≤ 3 * (N : ℝ) := by nlinarith
      exact_mod_cast this
    have heT := sr2stT_eOff_le csr numR le_rfl
    have hlT := sr2nk_lOff_le csr (numR * numJ) le_rfl
    obtain ⟨sw, hsent, wQ, weB, wJ, hdep, hnS, hnH, hnB⟩ :=
      sr2nd_need (eB := eB) hSb hHb hBb hQ' heT hlT heB3 hneed
    obtain ⟨pR, pI, pJ, pA, pB, pw⟩ := hpre
    have hzB : 2 * inst.capB ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B + η) := by
      have := sr2nk_size8 hB0 hη.le hL4; omega
    have htight : Sr2TightOrd N (S.w (es.map (srExchRate N))) (w + s) := by
      rw [hs]; exact sr2ne_tight pw
    set own := sr2nOwn (iS0 + 3) (iH0 + (3 + Ps.length)) (iHB0 + (3 + Ps.length + Ph.length))
      (ib + (3 + Ps.length + Ph.length + Phb.length))
      (iD0 + (3 + Ps.length + Ph.length + Phb.length + Pb.length)) m with hown
    have l1 : own.length = 3 := rfl
    have l2 : (Program.behind own Ps).length = 3 + Ps.length := by rw [sr2n_behind_len, l1]
    have l3 : (Program.behind (Program.behind own Ps) Ph).length = 3 + Ps.length + Ph.length := by
      rw [sr2n_behind_len, l2]
    have l4 : (Program.behind (Program.behind (Program.behind own Ps) Ph) Phb).length =
        3 + Ps.length + Ph.length + Phb.length := by rw [sr2n_behind_len, l3]
    have l5 : (Program.behind (Program.behind (Program.behind (Program.behind own Ps) Ph) Phb)
        Pb).length = 3 + Ps.length + Ph.length + Phb.length + Pb.length := by
      rw [sr2n_behind_len, l4]
    have p4 := sr2n_pre (Program.behind (Program.behind (Program.behind (Program.behind own Ps)
      Ph) Phb) Pb) Pd
    have p3 := (sr2n_pre (Program.behind (Program.behind (Program.behind own Ps) Ph) Phb) Pb).trans p4
    have p2 := (sr2n_pre (Program.behind (Program.behind own Ps) Ph) Phb).trans p3
    have p1 := (sr2n_pre (Program.behind own Ps) Ph).trans p2
    have hpL : (sr2nProg m Ps Ph Phb Pb Pd iS0 iH0 iHB0 ib iD0 ++ R)[1]? =
        some (sr2nlBody (ib + (Program.behind (Program.behind (Program.behind own Ps) Ph)
          Phb).length) (iD0 + (Program.behind (Program.behind (Program.behind
            (Program.behind own Ps) Ph) Phb) Pb).length) m) := by
      rw [l4, l5]; rfl
    have hpD : (sr2nProg m Ps Ph Phb Pb Pd iS0 iH0 iHB0 ib iD0 ++ R)[2]? =
        some sr2maDownBody := rfl
    have inS : ∀ a, (sr2stIn csr a ∨ (EY_MASK ≤ a ∧ a < EY_MASK + numI * numJ)) →
        a < SCRATCH ∧ (a < SOLS_OUT ∨ SOLS_OUT + 5 * (srListSolsMasked inst eyMask).card ≤ a) := by
      intro a ha
      simp only [sr2stIn] at ha
      refine ⟨by rcases ha with (h | h | h | h | h | h) | h <;> omega, hdisj a (by clear * - ha; tauto)⟩
    have Hy := sr2nd_hyp (Qs := own) (Qh := Program.behind own Ps)
      (Qhb := Program.behind (Program.behind own Ps) Ph) (s := s)
      hsS hhS hhbS hbS hdS p1 p2 p3 p4 (List.prefix_refl _) R hpL hpD hm hNh hNb hdom ⟨pR, pI, pJ, pA, pB, pw⟩ hs
      hew heB hKd hmask inS hs9 sw hsent wQ weB wJ hdep
      (pR.trans (sr2ne_size_eta hR0 hη.le hL3)) (pI.trans (sr2ne_size_eta hAX hη.le hL3))
      (pJ.trans (sr2ne_size_eta hBG hη.le hL3)) (pA.trans (sr2ne_size_eta hA0 hη.le hL3)) hzB
      htight hnS hnH hnB
    rw [l1, l2, l3, l4, l5] at Hy
    have hp0 : (sr2nProg m Ps Ph Phb Pb Pd iS0 iH0 iHB0 ib iD0 ++ R)[0]? =
        some (sr2neBody (iS0 + 3) (iH0 + (3 + Ps.length)) (iHB0 + (3 + Ps.length + Ph.length))
          1 2 m) := rfl
    have hr := hrate N es numR numI numJ w inst eyMask μ csr hN1 hdom hm ⟨pR, pI, pJ, pA, pB, pw⟩
    exact (sr2ne_meets Hy hp0).mono_time (Nat.le_floor hr)
  · intro N es I hN hdom
    have hN2 : 2 ^ T ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
    have hN1 : (1 : ℝ) ≤ N := by have := @Nat.one_le_two_pow T; exact_mod_cast (by omega)
    apply Nat.floor_le
    unfold sr2fsCost
    have hlog := Real.log_nonneg hN1
    have hNp : (0 : ℝ) < N := by linarith
    apply mul_nonneg (mul_nonneg (mul_nonneg hC (pow_nonneg (by linarith) _)) _)
      (Real.rpow_nonneg hNp.le _)
    have := Real.rpow_nonneg hNp.le (((sr2fsF (S.st (es.map (srExchRate N))) -
      S.w (es.map (srExchRate N)) : ℚ) : ℝ))
    have : (0 : ℝ) ≤ (I : ℝ) / (N : ℝ) ^ (((sr2fsF (S.st (es.map (srExchRate N))) -
      S.w (es.map (srExchRate N)) : ℚ) : ℝ)) := div_nonneg (Nat.cast_nonneg _) this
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

namespace APSPResearch.Modular.SharedRows
open Light

theorem sr2lvkpaffc_low {x l : ℕ} (hl : 1 ≤ l) (hx : Nat.log2 x ≤ l) :
    sr2lkrfdLowT x ≤ 1100 * (l * l) := by
  unfold sr2lkrfdLowT
  have := Nat.mul_le_mul hx hx
  nlinarith

theorem sr2lvkpaffc_shr {x l : ℕ} (hl : 1 ≤ l) (hx : Nat.log2 x ≤ l) :
    sr2lkrfdShrT x ≤ 5000 * (l * (l * l)) := by
  have h := sr2lvkpaffc_low hl hx
  unfold sr2lkrfdShrT
  have h1 := Nat.mul_le_mul (show Nat.log2 x + 1 ≤ 2 * l by omega)
    (show sr2lkrfdLowT x + 90 * Nat.log2 x + 700 ≤ 1100 * (l * l) + 90 * l + 700 by omega)
  have h2 : l ≤ l * l := Nat.le_mul_of_pos_left l hl
  have h3 : l * l ≤ l * (l * l) := Nat.le_mul_of_pos_left _ hl
  nlinarith

theorem sr2lvkpaffc_ld {x y l : ℕ} (hl : 1 ≤ l) (hx : Nat.log2 x ≤ l) (hy : Nat.log2 y ≤ l) :
    sr2lnkrexmLdT x y ≤ 4000 * (l * l) := by
  unfold sr2lnkrexmLdT srLog2Steps
  have h1 := Nat.mul_le_mul (show Nat.log2 x + 2 ≤ 3 * l by omega)
    (show 30 * Nat.log2 x + 700 ≤ 730 * l by omega)
  have h2 : l ≤ l * l := Nat.le_mul_of_pos_left l hl
  nlinarith

theorem sr2lvkpaffc_dPt {Rs : List Sr2IncRec} {X KB M ci nb l : ℕ} (hl : 1 ≤ l)
    (hX : Nat.log2 X ≤ l) (hKB : KB ≤ l) (hM : M ≤ l) (h2M : 2 ^ M ≤ l)
    (hrr : sr2lkrfrTT Rs ≤ l) (hpre : sr2lkrfrPreT Rs ≤ l) (hci : ci ≤ l * l) :
    sr2lvkpfrdPtT Rs X KB M ci nb KB (sr2lvkpfrdFinT M) ≤ 30000 * (l * (l * l)) := by
  have h := sr2lvkpaffc_low hl hX
  have hd : ci / nb ≤ ci := Nat.div_le_self _ _
  unfold sr2lvkpfrdPtT sr2lkrfdEncDT sr2lvkpfrdDigT sr2lvkpfrdFinT srDivNatSteps
  have h1 : KB * (400 + 100 * M + (500 + sr2lkrfdLowT X + 30 * KB + 30 * 2 ^ M +
      sr2lkrfrPreT Rs) + 229) ≤ l * (400 + 100 * l + (500 + 1100 * (l * l) + 30 * l + 30 * l + l) +
        229) := Nat.mul_le_mul hKB (by omega)
  have h2 : l ≤ l * l := Nat.le_mul_of_pos_left l hl
  have h3 : l * l ≤ l * (l * l) := Nat.le_mul_of_pos_left _ hl
  nlinarith

theorem sr2lvkpaffc_pT {Rs : List Sr2IncRec} {X KB M ci nb l : ℕ} (hl : 1 ≤ l)
    (hX : Nat.log2 X ≤ l) (hKB : KB ≤ l) (hM : M ≤ l) (h2M : 2 ^ M ≤ l)
    (hrr : sr2lkrfrTT Rs ≤ l) (hpre : sr2lkrfrPreT Rs ≤ l) (hord : sr2lkrfrOrdT Rs ≤ l)
    (hnk : sr2lvkpfrnKM M ≤ l) (hci : ci ≤ l * l) :
    sr2lvkpfrpT Rs X KB M ci nb KB ≤ 30000 * (l * (l * l)) := by
  have h := sr2lvkpaffc_low hl hX
  have hd : ci / nb ≤ ci := Nat.div_le_self _ _
  unfold sr2lvkpfrpT sr2lkrfdEncDT sr2lvkpfrnDigT srDivNatSteps
  have h1 : KB * (3000 + 3 * sr2lkrfdLowT X + 90 * KB + 120 * 2 ^ M + sr2lkrfrPreT Rs +
      sr2lkrfrOrdT Rs + 300 * M + 60 * sr2lvkpfrnKM M + 229) ≤
      l * (3000 + 3 * (1100 * (l * l)) + 90 * l + 120 * l + l + l + 300 * l + 60 * l + 229) :=
    Nat.mul_le_mul hKB (by omega)
  have h2 : l ≤ l * l := Nat.le_mul_of_pos_left l hl
  have h3 : l * l ≤ l * (l * l) := Nat.le_mul_of_pos_left _ hl
  nlinarith

theorem sr2lvkpaffc_f2 {n1 n2 nc tE U l : ℕ} (hl : 1 ≤ l) (hU : n1 * n2 ≤ U) (hnc : nc ≤ l * l)
    (ht : tE ≤ 30000 * (l * (l * l))) :
    sr2lkrf2T n1 n2 nc tE ≤ 32000 * (l * (l * (l * (l * l))) * U) + 30 := by
  unfold sr2lkrf2T sr2lakrfxT
  have h1 := Nat.mul_le_mul hnc (show tE + 120 ≤ 30000 * (l * (l * l)) + 120 * (l * (l * l)) by
    have : l ≤ l * (l * l) := by
      have h2 : l ≤ l * l := Nat.le_mul_of_pos_left l hl
      exact h2.trans (Nat.le_mul_of_pos_left _ hl)
    have h3 : 1 ≤ l * (l * l) := by nlinarith
    omega)
  have h4 : l * (l * l) ≤ l * (l * (l * (l * l))) := by
    have := Nat.le_mul_of_pos_left (l * l) hl
    nlinarith
  have h5 : l * l * (30000 * (l * (l * l)) + 120 * (l * (l * l))) + 90 ≤
      32000 * (l * (l * (l * (l * l)))) := by
    have : 1 ≤ l * (l * (l * (l * l))) := by nlinarith
    nlinarith
  have h6 := Nat.mul_le_mul hU (show nc * (tE + 120) + 10 + 80 ≤ 32000 * (l * (l * (l * (l * l)))) by
    omega)
  calc _ ≤ U * (32000 * (l * (l * (l * (l * l))))) + 30 := Nat.add_le_add_right h6 _
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
theorem sr2lvkpaffc_ccbT (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) {A B l : ℕ} (hl : 1 ≤ l)
    (hX : Nat.log2 (sr2lvkpfrccbX L W η N es A (B + 1)) ≤ l) (hB : Nat.log2 B ≤ l)
    (hB1 : Nat.log2 (B + 1) ≤ l) (hKB : sr2lvkpfrccbKB L W η N es ≤ l)
    (hM : sr2lvkpfrccbM L W ≤ l) (h2M : 2 ^ sr2lvkpfrccbM L W ≤ l)
    (hrr : sr2lkrfrTT (sr2lvkpfrmtRs L W) ≤ l) (hpre : sr2lkrfrPreT (sr2lvkpfrmtRs L W) ≤ l)
    (hord : sr2lkrfrOrdT (sr2lvkpfrmtRs L W) ≤ l) (hnk : sr2lvkpfrnKM (sr2lvkpfrccbM L W) ≤ l)
    (htn : sr2lvkpT L W η N es * L.nb ≤ l * l) (hNF : (sr2lvkpGd L W N es).NF ≤ l) :
    sr2lvkpfrccbT L W η N es A B (B + 1) ≤
      300000 * (l * (l * (l * (l * l))) * ((A + 1) * (B + 1))) := by
  have tA : sr2lvkpfrccbTA L W η N es A (B + 1) ≤ 30000 * (l * (l * l)) :=
    sr2lvkpaffc_dPt hl hX hKB hM h2M hrr hpre htn
  have tB : sr2lvkpfrccbTB L W η N es A (B + 1) ≤ 30000 * (l * (l * l)) :=
    sr2lvkpaffc_pT hl hX hKB hM h2M hrr hpre hord hnk htn
  have s1 := sr2lvkpaffc_shr hl hX
  have s2 := sr2lvkpaffc_shr hl hB1
  have s3 := sr2lvkpaffc_low hl hX
  have s4 := sr2lvkpaffc_low hl hB1
  have s5 := sr2lvkpaffc_ld hl hB hB1
  have h2 : l ≤ l * l := Nat.le_mul_of_pos_left l hl
  have h3 : l * l ≤ l * (l * l) := Nat.le_mul_of_pos_left _ hl
  have tO : sr2lvkpfrccbTO L W η N es A (B + 1) ≤ 30000 * (l * (l * l)) := by
    unfold sr2lvkpfrccbTO sr2lvkpfrsOutT; omega
  have tR : sr2lvkpfrccbTR L W η N es A (B + 1) ≤ 30000 * (l * (l * l)) := by
    unfold sr2lvkpfrccbTR; omega
  have tM : sr2lvkpfrccbTM L W η N es B (B + 1) ≤ 30000 * (l * (l * l)) := by
    unfold sr2lvkpfrccbTM sr2lvkpfrsMpT; omega
  have hU1 : A * (B + 1) ≤ (A + 1) * (B + 1) := Nat.mul_le_mul_right _ (by omega)
  have hU2 : A * B ≤ (A + 1) * (B + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hU3 : 1 ≤ (A + 1) * (B + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hl5 : 1 ≤ l * (l * (l * (l * l))) := by nlinarith
  have hnt : sr2lvkpT L W η N es * L.nb ≤ l * l := htn
  have f1 := sr2lvkpaffc_f2 hl hU1 htn tA
  have f3 := sr2lvkpaffc_f2 hl hU2 htn tB
  have f4 := sr2lvkpaffc_f2 hl hU1 (show 1 ≤ l * l by nlinarith) tO
  have f5 := sr2lvkpaffc_f2 hl hU1 (show 1 ≤ l * l by nlinarith) tR
  have f6 := sr2lvkpaffc_f2 hl hU1 (show 1 ≤ l * l by nlinarith) (show 200 ≤ 30000 * (l * (l * l)) by nlinarith)
  have f7 := sr2lvkpaffc_f2 hl hU2 (show 1 ≤ l * l by nlinarith) tM
  have hP : 1 ≤ l * (l * (l * (l * l))) * ((A + 1) * (B + 1)) := by nlinarith
  unfold sr2lvkpfrccbT sr2lvkpfrccT
  omega

theorem sr2lvkpaffc_hd (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) {A B l : ℕ} (hl : 1 ≤ l) (hA : Nat.log2 A ≤ l) (hB1 : Nat.log2 (B + 1) ≤ l)
    (hNF : (sr2lvkpGd L W N es).NF ≤ l) (hNOd : (sr2lvkpGd L W N es).NO ≤ l)
    (hFOd : (sr2lvkpGd L W N es).FO ≤ l) (hKr : sr2lvkpNKr L W η N es ≤ l) (hnb : L.nb ≤ l)
    (e0 : sr2lvkpT L W η N es * (sr2lvkpfrhdET L W 0).getD (sr2lvkpfrqKey L W η N es) 0 ≤ l * l)
    (e1 : sr2lvkpT L W η N es * (sr2lvkpfrhdET L W 1).getD (sr2lvkpfrqKey L W η N es) 0 ≤ l * l)
    (e2 : sr2lvkpT L W η N es * (sr2lvkpfrhdET L W 2).getD (sr2lvkpfrqKey L W η N es) 0 ≤ l * l)
    (hlen : (sr2lvkpfrhdET L W 0).length + (sr2lvkpfrhdET L W 1).length +
      (sr2lvkpfrhdET L W 2).length + (sr2lvkpfrqLT L W).length ≤ l) :
    sr2lvkpfrhdTI L W η N es 0 (B + 1) B A ≤ 30000 * (l * (l * l)) := by
  have s1 := sr2lvkpaffc_shr hl hA
  have s2 := sr2lvkpaffc_shr hl hB1
  have h2 : l ≤ l * l := Nat.le_mul_of_pos_left l hl
  have h3 : l * l ≤ l * (l * l) := Nat.le_mul_of_pos_left _ hl
  have hd : B / (B + 1) = 0 := Nat.div_eq_of_lt (by omega)
  unfold sr2lvkpfrhdTI sr2lvkpfrhdInst Sr2lvkpfrhdIn.tm Sr2lvkpfrhdIn.hdTb sr2lkrfdEncDT
    srDivNatSteps
  simp only [hd]
  nlinarith

theorem sr2lvkpaffc_cd {A B t nb LP l : ℕ} (hl : 1 ≤ l) (ht : t ≤ l) (hnb : nb ≤ l) :
    sr2lvkpfrcdT A B (B + 1) t nb LP ≤ 1000 * (l * l * ((A + 1) * (B + 1))) + 17 * LP + 200 := by
  have h2 : l ≤ l * l := Nat.le_mul_of_pos_left l hl
  have hT : sr2lkrfhT t nb ≤ 50 * (l * l) := by
    unfold sr2lkrfhT
    have := Nat.mul_le_mul ht (show 20 * nb + 24 ≤ 44 * l by omega)
    nlinarith
  have hU1 : A * (B + 1) ≤ (A + 1) * (B + 1) := Nat.mul_le_mul_right _ (by omega)
  have hU2 : A * B ≤ (A + 1) * (B + 1) := Nat.mul_le_mul (by omega) (by omega)
  have g1 : sr2lkrftT (A * (B + 1)) t nb ≤ (A * (B + 1)) * (80 * (l * l)) + 6 := by
    unfold sr2lkrftT
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
  have g2 : sr2lkrftT (A * B) t nb ≤ (A * B) * (80 * (l * l)) + 6 := by
    unfold sr2lkrftT
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
  have k1 := Nat.mul_le_mul_right (80 * (l * l)) hU1
  have k2 := Nat.mul_le_mul_right (80 * (l * l)) hU2
  have k3 : 1 ≤ (A + 1) * (B + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold sr2lvkpfrcdT sr2lkrfwT
  have : A * (B + 1) + A * B ≤ 2 * ((A + 1) * (B + 1)) := by omega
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

namespace APSPResearch.Modular.SharedRows
open Light

theorem sr2lvkpaffc_sum {gi ls fw bp fxv cc cd LP B l U Q T2 G LU LU2 l3 U2 : ℕ}
    (hgi : gi ≤ 4000 * G) (hG : G ≤ Q * T2) (hls : ls ≤ 65 * l) (hfw : fw ≤ 20000 * U2)
    (hU2 : U2 ≤ 4 * LU + 2 * U) (hbp : bp ≤ l) (hfx : fxv ≤ 240000 * l3 + 480 * B + 970)
    (hl3 : l3 ≤ Q * U) (hcc : cc ≤ 300000 * (Q * U)) (hcd : cd ≤ 1000 * LU2 + 17 * LP + 200)
    (hLU : LU ≤ Q * U) (hLU2 : LU2 ≤ Q * U) (hLP : LP ≤ l) (hl : l ≤ Q * U) (hB : B ≤ U)
    (hQ : 1 ≤ Q) (hUQ : U ≤ Q * U) (hQU : 1 ≤ Q * U) :
    gi + ls + fw + 200 + bp + fxv + cc + 3000 + cd + 50 ≤ 1000000 * (Q * (U + T2)) := by
  have : Q * (U + T2) = Q * U + Q * T2 := mul_add _ _ _
  omega

set_option maxHeartbeats 8000000 in
theorem sr2lvkpaffc_T (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (N : ℕ) (es : List ℕ) {l : ℕ} (hl : 1 ≤ l)
    (h1 : (sr2lvkpGd L W N es).nK ≤ l) (h2 : (sr2lvkpruList L W).length ≤ l) (h3 : L.nb ≤ l)
    (h4 : (sr2lvkpGd L W N es).Bt + 1 ≤ l) (h5 : (sr2lvkpGd L W N es).nc + 1 ≤ l)
    (h6 : sr2lvkpT L W η N es ≤ l) (h7 : sr2lvkpgiYm L W ≤ l) (h8 : sr2lvkpgiAm L W ≤ l)
    (h9 : sr2lvkpgiLm L W ≤ l) (h10 : sr2lvkpgiKm L W η N es ≤ l)
    (h11 : sr2lvkpgiW L W η N es ≤ l) (h12 : (sr2lvkpGd L W N es).NF ≤ l)
    (h13 : sr2lvkpgiNO L W η N es ≤ l) (h14 : (sr2lvkpgiD L W η N es).p0 L.nb ≤ l)
    (hA : Nat.log2 (sr2lvkpefSA S η N es) ≤ l) (hB : Nat.log2 (sr2lvkpefSB S η N es) ≤ l)
    (hB1 : Nat.log2 (sr2lvkpefSB S η N es + 1) ≤ l)
    (hX : Nat.log2 (sr2lvkpfrccbX L W η N es (sr2lvkpefSA S η N es) (sr2lvkpefSB S η N es + 1)) ≤ l)
    (hWs : Nat.log2 (sr2lvkpefSA S η N es + sr2lvkpefSB S η N es + (sr2lvkpefSB S η N es + 1) + 1) ≤ l)
    (hKB : sr2lvkpfrccbKB L W η N es ≤ l) (hM : sr2lvkpfrccbM L W ≤ l)
    (h2M : 2 ^ sr2lvkpfrccbM L W ≤ l) (hrr : sr2lkrfrTT (sr2lvkpfrmtRs L W) ≤ l)
    (hpre : sr2lkrfrPreT (sr2lvkpfrmtRs L W) ≤ l) (hord : sr2lkrfrOrdT (sr2lvkpfrmtRs L W) ≤ l)
    (hnk : sr2lvkpfrnKM (sr2lvkpfrccbM L W) ≤ l) (hbp : sr2lvkpfrbpT L W ≤ l)
    (hLP : sr2lvkpfrbpLP L W ≤ l) (htn : sr2lvkpT L W η N es * L.nb ≤ l * l)
    (hNOd : (sr2lvkpGd L W N es).NO ≤ l) (hFOd : (sr2lvkpGd L W N es).FO ≤ l)
    (hKr : sr2lvkpNKr L W η N es ≤ l)
    (e0 : sr2lvkpT L W η N es * (sr2lvkpfrhdET L W 0).getD (sr2lvkpfrqKey L W η N es) 0 ≤ l * l)
    (e1 : sr2lvkpT L W η N es * (sr2lvkpfrhdET L W 1).getD (sr2lvkpfrqKey L W η N es) 0 ≤ l * l)
    (e2 : sr2lvkpT L W η N es * (sr2lvkpfrhdET L W 2).getD (sr2lvkpfrqKey L W η N es) 0 ≤ l * l)
    (hlen : (sr2lvkpfrhdET L W 0).length + (sr2lvkpfrhdET L W 1).length +
      (sr2lvkpfrhdET L W 2).length + (sr2lvkpfrqLT L W).length ≤ l) :
    sr2lvkpaffT S L W η N es ≤ 1000000 * (l * (l * (l * (l * l))) *
      ((sr2lvkpefSA S η N es + 1) * (sr2lvkpefSB S η N es + 1) +
        2 ^ (sr2lvkpGd L W N es).nK * 2 ^ (sr2lvkpGd L W N es).nK)) := by
  have hnT : 1 ≤ 2 ^ (sr2lvkpGd L W N es).nK := Nat.one_le_two_pow
  have hg := sr2lvkpef_gpT_le hl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hnT
  have egi : sr2lvkpgiT L W η N es = sr2lvkpgpT (sr2lvkpGd L W N es).nK (sr2lvkpruList L W).length
      L.nb (sr2lvkpGd L W N es).Bt (sr2lvkpGd L W N es).nc (sr2lvkpT L W η N es) (sr2lvkpgiYm L W)
      (sr2lvkpgiAm L W) (sr2lvkpgiLm L W) (sr2lvkpgiKm L W η N es) (sr2lvkpgiW L W η N es)
      (sr2lvkpGd L W N es).NF (sr2lvkpgiNO L W η N es) (2 ^ (sr2lvkpGd L W N es).nK)
      ((sr2lvkpGd L W N es).Bt + 1) ((sr2lvkpgiD L W η N es).p0 L.nb) := rfl
  rw [← egi] at hg
  obtain ⟨A, hAd⟩ : ∃ x, x = sr2lvkpefSA S η N es := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ x, x = sr2lvkpefSB S η N es := ⟨_, rfl⟩
  obtain ⟨nT, hnTd⟩ : ∃ x, x = 2 ^ (sr2lvkpGd L W N es).nK := ⟨_, rfl⟩
  simp only [← hAd, ← hBd] at hA hB hB1 hX hWs
  rw [← hnTd] at hg hnT ⊢
  rw [← hAd, ← hBd]
  have tcc := sr2lvkpaffc_ccbT L W η N es (A := A) (B := B) hl hX hB hB1 hKB hM h2M hrr hpre hord hnk
    htn h12
  have thd := sr2lvkpaffc_hd L W η N es (A := A) (B := B) hl hA hB1 h12 hNOd hFOd hKr h3 e0 e1 e2 hlen
  have tcd := sr2lvkpaffc_cd (A := A) (B := B) (t := sr2lvkpT L W η N es) (nb := L.nb)
    (LP := sr2lvkpfrbpLP L W) hl h6 h3
  have tfw := sr2lvkdacf_fw_le A B ((sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).NF +
    sr2lvkpgiNO L W η N es + Nat.log2 (A + B + (B + 1) + 1) + 1)
  have hW0 : (sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).NF + sr2lvkpgiNO L W η N es +
      Nat.log2 (A + B + (B + 1) + 1) + 1 + 1 ≤ 4 * l + 2 := by omega
  have tfw2 := Nat.mul_le_mul_left ((A + 1) * (B + 1)) (show _ ≤ 4 * l + 2 from hW0)
  have hU3 : 1 ≤ (A + 1) * (B + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hl2 : l ≤ l * l := Nat.le_mul_of_pos_left l hl
  have hl3 : l * l ≤ l * (l * l) := Nat.le_mul_of_pos_left _ hl
  have hl4 : l * (l * l) ≤ l * (l * (l * l)) := Nat.le_mul_of_pos_left _ hl
  have hl5 : l * (l * (l * l)) ≤ l * (l * (l * (l * l))) := Nat.le_mul_of_pos_left _ hl
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = l * (l * (l * (l * l))) := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by rw [hQ]; nlinarith
  have hQ2 : l * (l * (l * l)) ≤ Q := by rw [hQ]; exact hl5
  have hQ3 : l * (l * l) ≤ Q := by rw [hQ]; exact hl4.trans hl5
  have hQ4 : l * l ≤ Q := hl3.trans hQ3
  have hQ5 : l ≤ Q := hl2.trans hQ4
  have hQU : Q ≤ Q * ((A + 1) * (B + 1)) := Nat.le_mul_of_pos_right _ hU3
  have hQU1 : l * (l * (l * l)) * ((A + 1) * (B + 1)) ≤ Q * ((A + 1) * (B + 1)) :=
    Nat.mul_le_mul_right _ hQ2
  have hQn : Q * (nT * nT) ≤ Q * ((A + 1) * (B + 1) + nT * nT) := by
    apply Nat.mul_le_mul_left; omega
  have hQm : Q * ((A + 1) * (B + 1)) ≤ Q * ((A + 1) * (B + 1) + nT * nT) := by
    apply Nat.mul_le_mul_left; omega
  have hgQ : l * (l * (l * l)) * (nT * nT) ≤ Q * (nT * nT) := Nat.mul_le_mul_right _ hQ2
  have hQQ : 1 ≤ Q * ((A + 1) * (B + 1)) := by nlinarith
  have s1 : srLog2Steps (A + B + (B + 1) + 1) ≤ 65 * l := by unfold srLog2Steps; omega
  have s2 : sr2lakrfxT 8 (sr2lvkpfrhdTI L W η N es 0 (B + 1) B A + 60 * B) ≤
      240000 * (l * (l * l)) + 480 * B + 970 := by
    unfold sr2lakrfxT; omega
  have hB' : B ≤ (A + 1) * (B + 1) := by nlinarith
  have tl : l * ((A + 1) * (B + 1)) ≤ Q * ((A + 1) * (B + 1)) := Nat.mul_le_mul_right _ hQ5
  have tl3 : l * (l * l) ≤ Q * ((A + 1) * (B + 1)) := hQ3.trans hQU
  have tl2 : l * l * ((A + 1) * (B + 1)) ≤ Q * ((A + 1) * (B + 1)) := Nat.mul_le_mul_right _ hQ4
  have tl1 : l ≤ Q * ((A + 1) * (B + 1)) := hQ5.trans hQU
  have tl0 : l * l ≤ Q * ((A + 1) * (B + 1)) := hQ4.trans hQU
  have hl1' : l ≤ Q * ((A + 1) * (B + 1)) := hQ5.trans hQU
  have e1 : (A + 1) * (B + 1) * (4 * l + 2) = 4 * (l * ((A + 1) * (B + 1))) + 2 * ((A + 1) * (B + 1)) := by ring
  rw [← hQ] at tcc
  have hUQ : (A + 1) * (B + 1) ≤ Q * ((A + 1) * (B + 1)) := by
    have := Nat.le_mul_of_pos_left ((A + 1) * (B + 1)) hQ1; exact this
  have hU2 : (A + 1) * (B + 1) * ((sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).NF +
      sr2lvkpgiNO L W η N es + Nat.log2 (A + B + (B + 1) + 1) + 1 + 1) ≤
      4 * (l * ((A + 1) * (B + 1))) + 2 * ((A + 1) * (B + 1)) := by
    rw [← e1]; exact tfw2
  have key := sr2lvkpaffc_sum (gi := sr2lvkpgiT L W η N es) (ls := srLog2Steps (A + B + (B + 1) + 1))
    (fw := sr2lvkdwbFwT A B ((sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).NF +
      sr2lvkpgiNO L W η N es + Nat.log2 (A + B + (B + 1) + 1) + 1))
    (bp := sr2lvkpfrbpT L W) (fxv := sr2lakrfxT 8 (sr2lvkpfrhdTI L W η N es 0 (B + 1) B A + 60 * B))
    (cc := sr2lvkpfrccbT L W η N es A B (B + 1))
    (cd := sr2lvkpfrcdT A B (B + 1) (sr2lvkpT L W η N es) L.nb (sr2lvkpfrbpLP L W))
    (LP := sr2lvkpfrbpLP L W) (B := B) (l := l) (U := (A + 1) * (B + 1)) (Q := Q) (T2 := nT * nT)
    (G := l * (l * (l * l)) * (nT * nT)) (LU := l * ((A + 1) * (B + 1)))
    (LU2 := l * l * ((A + 1) * (B + 1))) (l3 := l * (l * l))
    (U2 := (A + 1) * (B + 1) * ((sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).NF +
      sr2lvkpgiNO L W η N es + Nat.log2 (A + B + (B + 1) + 1) + 1 + 1))
    (by omega) hgQ s1 tfw hU2 hbp s2 tl3 tcc tcd tl tl2 hLP hl1' hB' hQ1 hUQ hQQ
  unfold sr2lvkpaffT
  simp only [← hAd, ← hBd]
  rw [← hQ]
  exact key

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
open Light Finset

theorem sr2lvkpaffc_lg {x e : ℕ} (h : x < 2 ^ e) : Nat.log2 x ≤ e := by
  by_cases hx : x = 0
  · simp [hx]
  · exact ((Nat.log2_lt hx).2 h).le

noncomputable def sr2lvkpaffCy (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℕ :=
  sr2lvkpfrbpT L W + sr2lvkpfrbpLP L W + sr2lvkpfrccbM L W + 2 ^ sr2lvkpfrccbM L W +
    sr2lkrfrTT (sr2lvkpfrmtRs L W) + sr2lkrfrPreT (sr2lvkpfrmtRs L W) +
    sr2lkrfrOrdT (sr2lvkpfrmtRs L W) + sr2lvkpfrnKM (sr2lvkpfrccbM L W) +
    ((sr2lvkpfrhdET L W 0).length + (sr2lvkpfrhdET L W 1).length +
      (sr2lvkpfrhdET L W 2).length + (sr2lvkpfrqLT L W).length) +
    sr2lvkpaffCe L W + sr2lvkpaffC1c L W + sr2lvkdB L W + 100

noncomputable def sr2lvkpaffLc (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) : ℕ :=
  2 * sr2lvkpefA L W η + sr2lvkpaffAA L W η + sr2lvkdecsC0 L + sr2lvkpefCd L W +
    sr2lvkpaffCy L W + 20

theorem sr2lvkpaffc_KB {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es)) :
    sr2lvkpfrccbKB L W η N es ≤ sr2lvkpaffAA L W η * (Nat.log2 N + 1) := by
  obtain ⟨hK, hNF, hNO, hW', hB, hc, ht, hFO, hFFO, hp0, hp2, hp3, hKm⟩ :=
    sr2lvkpef_lin2 hL W hη hdom
  have hKB := sr2lvkpaff_KB_le L W η N es
  have eNO : sr2lvkpgiNO L W η N es = (sr2lvkpGd L W N es).NO +
      sr2lvkpT L W η N es * (sr2lvkpgiD L W η N es).p0 L.nb := rfl
  have eFO : (sr2lvkpefG0 L W η N es).FO = (sr2lvkpGd L W N es).FO +
      sr2lvkpT L W η N es * sr2lvkpRepW L W η N es (sr2lvkpFc L W) := rfl
  have eFF : (sr2lvkpefG0 L W η N es).FF = (sr2lvkpGd L W N es).FF := rfl
  have hNKr : sr2lvkpNKr L W η N es ≤ (sr2lvkpGd L W N es).nK := Nat.sub_le _ _
  have hC1 : sr2lvkpaffC1 L W η N es = sr2lvkpaffC1c L W := rfl
  obtain ⟨a, ha⟩ : ∃ x, x = sr2lvkpefA L W η := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ x, x = Nat.log2 N + 1 := ⟨_, rfl⟩
  obtain ⟨aa, haa⟩ : ∃ x, x = sr2lvkpaffAA L W η := ⟨_, rfl⟩
  obtain ⟨C1, hC1d⟩ : ∃ x, x = sr2lvkpaffC1c L W := ⟨_, rfl⟩
  obtain ⟨Ce, hCed⟩ : ∃ x, x = sr2lvkpaffCe L W := ⟨_, rfl⟩
  obtain ⟨ND, hNDd⟩ : ∃ x, x = L.nb * sr2lvkdB L W := ⟨_, rfl⟩
  rw [← haa]
  rw [← ha, ← hn] at hK hNF hNO hW' hB hc ht hFO hFFO
  rw [← hn]
  rw [hC1, ← hC1d, ← hNDd] at hKB
  have haa' : aa = a * C1 + a * Ce + 5 * a + C1 + ND + 1 := by
    rw [haa]; unfold sr2lvkpaffAA; rw [← ha, ← hC1d, ← hCed, ← hNDd]; ring
  have hn1 : 1 ≤ n := by omega
  have h1 : (sr2lvkpT L W η N es + 1) * C1 ≤ (a * n + 1) * C1 :=
    Nat.mul_le_mul_right _ (by omega)
  have e1 : (a * n + 1) * C1 = a * C1 * n + C1 := by ring
  have e2 : aa * n = a * C1 * n + a * Ce * n + 5 * (a * n) + C1 * n + ND * n + n := by
    rw [haa']; ring
  have f1 : C1 ≤ C1 * n := Nat.le_mul_of_pos_right _ hn1
  have f2 : ND ≤ ND * n := Nat.le_mul_of_pos_right _ hn1
  have f3 : 0 ≤ a * Ce * n := Nat.zero_le _
  omega

theorem sr2lvkpaffc_Cy_ge (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) :
    sr2lvkpfrbpT L W ≤ sr2lvkpaffCy L W ∧ sr2lvkpfrbpLP L W ≤ sr2lvkpaffCy L W ∧
    sr2lvkpfrccbM L W ≤ sr2lvkpaffCy L W ∧ 2 ^ sr2lvkpfrccbM L W ≤ sr2lvkpaffCy L W ∧
    sr2lkrfrTT (sr2lvkpfrmtRs L W) ≤ sr2lvkpaffCy L W ∧
    sr2lkrfrPreT (sr2lvkpfrmtRs L W) ≤ sr2lvkpaffCy L W ∧
    sr2lkrfrOrdT (sr2lvkpfrmtRs L W) ≤ sr2lvkpaffCy L W ∧
    sr2lvkpfrnKM (sr2lvkpfrccbM L W) ≤ sr2lvkpaffCy L W ∧
    (sr2lvkpfrhdET L W 0).length + (sr2lvkpfrhdET L W 1).length +
      (sr2lvkpfrhdET L W 2).length + (sr2lvkpfrqLT L W).length ≤ sr2lvkpaffCy L W ∧
    sr2lvkpaffCe L W ≤ sr2lvkpaffCy L W := by
  unfold sr2lvkpaffCy
  generalize 2 ^ sr2lvkpfrccbM L W = x
  omega

set_option maxHeartbeats 8000000 in
theorem sr2lvkpaffc_l {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    {η : ℚ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {N : ℕ} {es : List ℕ} (hN : 1 ≤ N)
    (hdom : S.dom (sr2lvkdXs N es)) :
    sr2lvkpaffT S L W η N es ≤ 1000000 * (sr2lvkpaffLc L W η * (Nat.log2 N + 1) *
      (sr2lvkpaffLc L W η * (Nat.log2 N + 1) * (sr2lvkpaffLc L W η * (Nat.log2 N + 1) *
        (sr2lvkpaffLc L W η * (Nat.log2 N + 1) * (sr2lvkpaffLc L W η * (Nat.log2 N + 1))))) *
      ((sr2lvkpefSA S η N es + 1) * (sr2lvkpefSB S η N es + 1) +
        2 ^ (sr2lvkpGd L W N es).nK * 2 ^ (sr2lvkpGd L W N es).nK)) := by
  obtain ⟨hK, hNF, hNO, hW', hB, hc, ht, hFO, hFFO, hp0, hp2, hp3, hKm⟩ :=
    sr2lvkpef_lin2 hL W hη0 hdom
  obtain ⟨hCc, cR, cP, cM, cY, cA, cN⟩ := sr2lvkpef_Cd L W
  have hLm := sr2lvkpef_Lm L W
  obtain ⟨r1, r2, r3, r4⟩ := sr2lvkdecs_rates hL hW hdom hη0 hη1
  have hA := sr2lvkdecs_size_le hN r1 r2
  have hBs := sr2lvkdecs_size_le hN r3 r4
  change sr2lvkpefSA S η N es ≤ _ at hA
  change sr2lvkpefSB S η N es ≤ _ at hBs
  have hKB := sr2lvkpaffc_KB hL W hη0 hdom
  have hNOe : (sr2lvkpPar L W η N es fun _ => 0).NO = sr2lvkpgiNO L W η N es :=
    (congrArg Sr2lvgPar.NO (sr2lvkpgi_par L W η N es (fun _ => 0))).symm
  have eNO : sr2lvkpgiNO L W η N es = (sr2lvkpGd L W N es).NO +
      sr2lvkpT L W η N es * (sr2lvkpgiD L W η N es).p0 L.nb := rfl
  have hNKr : sr2lvkpNKr L W η N es ≤ (sr2lvkpGd L W N es).nK := Nat.sub_le _ _
  have eFO : (sr2lvkpefG0 L W η N es).FO = (sr2lvkpGd L W N es).FO +
      sr2lvkpT L W η N es * sr2lvkpRepW L W η N es (sr2lvkpFc L W) := rfl
  have gET0 := sr2lvkpaff_getD_le (sr2lvkpfrhdET L W 0) (sr2lvkpfrqKey L W η N es)
  have gET1 := sr2lvkpaff_getD_le (sr2lvkpfrhdET L W 1) (sr2lvkpfrqKey L W η N es)
  have gET2 := sr2lvkpaff_getD_le (sr2lvkpfrhdET L W 2) (sr2lvkpfrqKey L W η N es)
  obtain ⟨cbp, cLP, cM', c2M, crr, cpre, cord, cnk, clen, cCe⟩ := sr2lvkpaffc_Cy_ge L W
  obtain ⟨a, ha⟩ : ∃ x, x = sr2lvkpefA L W η := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ x, x = Nat.log2 N + 1 := ⟨_, rfl⟩
  obtain ⟨lc, hlc⟩ : ∃ x, x = sr2lvkpaffLc L W η := ⟨_, rfl⟩
  obtain ⟨aa, haa⟩ : ∃ x, x = sr2lvkpaffAA L W η := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ x, x = sr2lvkdecsC0 L := ⟨_, rfl⟩
  obtain ⟨Cd, hCdd⟩ : ∃ x, x = sr2lvkpefCd L W := ⟨_, rfl⟩
  obtain ⟨Cy, hCyd⟩ : ∃ x, x = sr2lvkpaffCy L W := ⟨_, rfl⟩
  have hlc' : lc = 2 * a + aa + c0 + Cd + Cy + 20 := by
    rw [hlc]; unfold sr2lvkpaffLc; rw [← ha, ← haa, ← hc0, ← hCdd, ← hCyd]
  rw [← hlc, ← hn]
  rw [← ha, ← hn] at hK hNF hNO hW' hB hc ht hFO hFFO
  rw [← haa, ← hn] at hKB
  rw [← hc0] at hA hBs
  rw [← hCdd] at hCc cR cP cM cY cA cN
  rw [← hCyd] at cbp cLP cM' c2M crr cpre cord cnk clen cCe
  have hn1 : 1 ≤ n := by omega
  have hlcp : 1 ≤ lc := by omega
  have hl : 1 ≤ lc * n := Nat.mul_pos hlcp hn1
  have k1 : ∀ {x c : ℕ}, x ≤ c * n → c ≤ lc → x ≤ lc * n := fun hx hc =>
    hx.trans (Nat.mul_le_mul_right _ hc)
  have k0 : ∀ {x : ℕ}, x ≤ lc → x ≤ lc * n := fun hx =>
    hx.trans (Nat.le_mul_of_pos_right _ hn1)
  have hN2 : N < 2 ^ n := hn ▸ Nat.lt_log2_self
  have hP : N ^ c0 ≤ 2 ^ (n * c0) := by rw [pow_mul]; exact Nat.pow_le_pow_left hN2.le _
  obtain ⟨m, hm⟩ : ∃ x, x = 2 ^ (n * c0) := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by rw [hm]; exact Nat.one_le_two_pow
  have hAm : sr2lvkpefSA S η N es ≤ m := hA.trans (hm ▸ hP)
  have hBm : sr2lvkpefSB S η N es ≤ m := hBs.trans (hm ▸ hP)
  have e1 : n * c0 = c0 * n := mul_comm _ _
  have hlA : Nat.log2 (sr2lvkpefSA S η N es) ≤ lc * n := by
    refine (sr2lvkpaffc_lg (e := n * c0 + 1) ?_).trans (k1 (c := c0 + 1) (by rw [Nat.add_mul]; omega) (by omega))
    rw [pow_succ, ← hm]; omega
  have hlB : Nat.log2 (sr2lvkpefSB S η N es) ≤ lc * n := by
    refine (sr2lvkpaffc_lg (e := n * c0 + 1) ?_).trans (k1 (c := c0 + 1) (by rw [Nat.add_mul]; omega) (by omega))
    rw [pow_succ, ← hm]; omega
  have hlB1 : Nat.log2 (sr2lvkpefSB S η N es + 1) ≤ lc * n := by
    refine (sr2lvkpaffc_lg (e := n * c0 + 2) ?_).trans (k1 (c := c0 + 2) (by rw [Nat.add_mul]; omega) (by omega))
    rw [pow_add, ← hm]; omega
  have hlWs : Nat.log2 (sr2lvkpefSA S η N es + sr2lvkpefSB S η N es +
      (sr2lvkpefSB S η N es + 1) + 1) ≤ lc * n := by
    refine (sr2lvkpaffc_lg (e := n * c0 + 3) ?_).trans (k1 (c := c0 + 3) (by rw [Nat.add_mul]; omega) (by omega))
    rw [pow_add, ← hm]; omega
  have hlX : Nat.log2 (sr2lvkpfrccbX L W η N es (sr2lvkpefSA S η N es) (sr2lvkpefSB S η N es + 1)) ≤
      lc * n := by
    have hfg : 1 ≤ 2 ^ (sr2lvkpGd L W N es).NF * 2 ^ sr2lvkpgiNO L W η N es * m :=
      Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) hm1
    have hX1 : sr2lvkpfrccbX L W η N es (sr2lvkpefSA S η N es) (sr2lvkpefSB S η N es + 1) <
        2 ^ ((sr2lvkpGd L W N es).NF + sr2lvkpgiNO L W η N es + n * c0 + 4) := by
      unfold sr2lvkpfrccbX
      rw [hNOe]
      obtain ⟨f, hf⟩ : ∃ x, x = 2 ^ (sr2lvkpGd L W N es).NF := ⟨_, rfl⟩
      obtain ⟨g, hg⟩ : ∃ x, x = 2 ^ sr2lvkpgiNO L W η N es := ⟨_, rfl⟩
      rw [← hf, ← hg] at hfg ⊢
      have ef : 2 ^ ((sr2lvkpGd L W N es).NF + sr2lvkpgiNO L W η N es + n * c0 + 4) =
          16 * (f * g * m) := by rw [hf, hg, hm]; ring
      rw [ef]
      have hf1 : 1 ≤ f := by rw [hf]; exact Nat.one_le_two_pow
      have hg1 : 1 ≤ g := by rw [hg]; exact Nat.one_le_two_pow
      have a1 : f * (sr2lvkpefSB S η N es + 1 + 1) ≤ f * (3 * m) := Nat.mul_le_mul_left _ (by omega)
      have a2 : g * (sr2lvkpefSA S η N es + 1) ≤ g * (2 * m) := Nat.mul_le_mul_left _ (by omega)
      have a3 : f * (3 * m) ≤ 3 * (f * g * m) := by nlinarith
      have a4 : g * (2 * m) ≤ 2 * (f * g * m) := by nlinarith
      have a5' : m ≤ f * g * m := Nat.le_mul_of_pos_left m (Nat.mul_pos hf1 hg1)
      have a5 : sr2lvkpefSB S η N es + 1 ≤ 2 * (f * g * m) := by omega
      omega
    refine (sr2lvkpaffc_lg hX1).trans (k1 (c := 2 * a + c0 + 4) ?_ (by omega))
    have : (2 * a + c0 + 4) * n = 2 * (a * n) + c0 * n + 4 * n := by ring
    omega
  have hKBl : sr2lvkpfrccbKB L W η N es ≤ lc * n := k1 hKB (by omega)
  have ht2 : sr2lvkpT L W η N es ≤ lc * n := k1 ht (by omega)
  have hnb : L.nb ≤ lc * n := k0 (by omega)
  have hCeD := sr2lvkpaff_getD_le
  have hCe0 : sr2lvkpfrhLM (sr2lvkpfrhdET L W 0) ≤ lc := by
    have : sr2lvkpaffCe L W = sr2lvkpfrhLM (sr2lvkpfrhdET L W 0) + sr2lvkpfrhLM (sr2lvkpfrhdET L W 1) +
      sr2lvkpfrhLM (sr2lvkpfrhdET L W 2) := rfl
    omega
  have hCe1 : sr2lvkpfrhLM (sr2lvkpfrhdET L W 1) ≤ lc := by
    have : sr2lvkpaffCe L W = sr2lvkpfrhLM (sr2lvkpfrhdET L W 0) + sr2lvkpfrhLM (sr2lvkpfrhdET L W 1) +
      sr2lvkpfrhLM (sr2lvkpfrhdET L W 2) := rfl
    omega
  have hCe2 : sr2lvkpfrhLM (sr2lvkpfrhdET L W 2) ≤ lc := by
    have : sr2lvkpaffCe L W = sr2lvkpfrhLM (sr2lvkpfrhdET L W 0) + sr2lvkpfrhLM (sr2lvkpfrhdET L W 1) +
      sr2lvkpfrhLM (sr2lvkpfrhdET L W 2) := rfl
    omega
  have hlcn : lc ≤ lc * n := Nat.le_mul_of_pos_right _ hn1
  refine sr2lvkpaffc_T S L W η N es (l := lc * n) hl (k1 hK (by omega)) (k0 (by omega)) hnb
    (k1 (c := a + 1) (by rw [Nat.add_mul]; omega) (by omega))
    (k1 (c := a + 1) (by rw [Nat.add_mul]; omega) (by omega)) ht2
    (k0 (by have := (Nat.lt_two_pow_self (n := sr2lvkpgiYm L W)).le; omega))
    (k0 (by have := (Nat.lt_two_pow_self (n := sr2lvkpgiAm L W)).le; omega))
    (k0 (by omega)) (k0 (by omega)) (k1 hW' (by omega)) (k1 hNF (by omega)) (k1 hNO (by omega))
    (k0 (by omega)) hlA hlB hlB1 hlX hlWs hKBl (k0 (by omega)) (k0 (by omega)) (k0 (by omega))
    (k0 (by omega)) (k0 (by omega)) (k0 (by omega)) (k0 (by omega)) (k0 (by omega))
    (Nat.mul_le_mul ht2 hnb) (k1 (c := a) (by omega) (by omega)) (k1 (c := a) (by omega) (by omega))
    (k1 (c := a) (by omega) (by omega))
    (((Nat.mul_le_mul ht2 ((gET0.trans hCe0).trans hlcn))))
    (((Nat.mul_le_mul ht2 ((gET1.trans hCe1).trans hlcn))))
    (((Nat.mul_le_mul ht2 ((gET2.trans hCe2).trans hlcn)))) (k0 (by omega))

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
open Light Finset

set_option maxHeartbeats 8000000 in
/-- **The cost of the wFrame time.** -/
theorem sr2lvkpaff_cost {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) :
    Sr2lvkpaCost S L W (sr2lvkpaffT S L W) := by
  intro η hη hηm
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hη1 : η ≤ 1 := by
    have : sr2LSlack ^ 2 / 16 ≤ 1 := by sr2_slack
    linarith
  obtain ⟨lc, hlc⟩ : ∃ x, x = sr2lvkpaffLc L W η := ⟨_, rfl⟩
  refine ⟨1, 5000000 * (4 * (lc : ℝ)) ^ 5, 5, by positivity, fun N es hN hdom => ?_⟩
  have hN1 : 1 ≤ N := hN
  have hdom' : S.dom (sr2lvkdXs N es) := hdom
  have hTn := sr2lvkpaffc_l hL hW hη.le hη1 hN1 hdom'
  rw [← hlc] at hTn
  obtain ⟨parent, t, -, inv⟩ := hset _ hdom'
  obtain ⟨r1, -, r3, -⟩ := sr2lvkdecs_rates hL hW hdom' hη.le hη1
  have fA := srExpSizeExact_le_rpow hN1 r1
  have fB := srExpSizeExact_le_rpow hN1 r3
  have fT := sr2lvkdecs_nT hL hW hN1 hdom'
  set xs := sr2lvkdXs N es with hxs
  set st := S.st xs with hst
  have hk0 : 0 ≤ L.k xs := by have := inv.k_pos; linarith
  have hx0 : 0 ≤ st.B - S.w xs - L.k xs := by
    have := inv.B_gt; have := inv.dk; have := inv.w_lt; have := inv.d_pos; linarith
  have hKe : (16 : ℚ) ≤ sr2lvkpKη L W := by
    have : 16 ≤ sr2lvkpKη L W := by unfold sr2lvkpKη; omega
    exact_mod_cast this
  obtain ⟨E, hEd⟩ : ∃ x : ℚ, x = sr2fsF st - S.d xs + (sr2lvkpKη L W : ℚ) * η := ⟨_, rfl⟩
  have hKη : 2 * η ≤ (sr2lvkpKη L W : ℚ) * η := by nlinarith
  have hE1 : st.R + η + (st.B - st.G + η) + L.k xs ≤ E := by
    rw [hEd]; unfold sr2fsF
    have := inv.A_gt; have := inv.dk; have := inv.w_lt; have := inv.G_nonneg; linarith
  have hE2 : L.k xs + L.k xs + (st.B - S.w xs - L.k xs) ≤ E := by
    rw [hEd]; unfold sr2fsF
    have := inv.A_gt; have := inv.dk; have := inv.w_lt; have := inv.RXG; have := inv.X_le
    have := inv.G_lt; linarith
  have hgoal : sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
      (sr2lvkpKη L W : ℚ) * η = E := hEd.symm
  rw [hgoal]
  obtain ⟨A, hAd⟩ : ∃ x, x = sr2lvkpefSA S η N es := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ x, x = sr2lvkpefSB S η N es := ⟨_, rfl⟩
  obtain ⟨nT, hnTd⟩ : ∃ x, x = 2 ^ (sr2lvkpGd L W N es).nK := ⟨_, rfl⟩
  obtain ⟨Lr, hLr⟩ : ∃ x : ℝ, x = Real.log (N : ℝ) + 1 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ x : ℝ, x = (N : ℝ) ^ ((E : ℚ) : ℝ) := ⟨_, rfl⟩
  rw [← hAd, ← hBd, ← hnTd] at hTn
  replace fA : (A : ℝ) ≤ (N : ℝ) ^ ((st.R + η : ℚ) : ℝ) := by rw [hAd]; exact fA
  replace fB : (B : ℝ) ≤ (N : ℝ) ^ ((st.B - st.G + η : ℚ) : ℝ) := by rw [hBd]; exact fB
  have fT' : (nT : ℝ) ≤ (N : ℝ) ^ ((L.k xs : ℚ) : ℝ) := by rw [hnTd]; exact_mod_cast fT
  have hA1 : (1 : ℝ) ≤ A := by rw [hAd]; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ sr2lvkpefSA S η N es)
  have hB1 : (1 : ℝ) ≤ B := by rw [hBd]; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ sr2lvkpefSB S η N es)
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hLr1 : 1 ≤ Lr := by have := Real.log_nonneg hN1r; rw [hLr]; linarith
  have hAB : (((A : ℝ) + 1) * ((B : ℝ) + 1)) ≤ 4 * P := by
    have h1 : (A : ℝ) + 1 ≤ 2 * (N : ℝ) ^ ((st.R + η : ℚ) : ℝ) := by linarith
    have h2 : (B : ℝ) + 1 ≤ 2 * (N : ℝ) ^ ((st.B - st.G + η : ℚ) : ℝ) := by linarith
    have := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h3 := sr2lvkdecs_rpow_mul hN1 (st.R + η) (st.B - st.G + η)
    have h4 := sr2lvkdecs_rpow_le hN1 (show st.R + η + (st.B - st.G + η) ≤ E by linarith)
    rw [hP]
    nlinarith
  have hTT : (nT : ℝ) * nT ≤ P := by
    have := mul_le_mul fT' fT' (by positivity) (by positivity)
    rw [sr2lvkdecs_rpow_mul hN1] at this
    rw [hP]; exact this.trans (sr2lvkdecs_rpow_le hN1 (by linarith))
  have hn4 : ((Nat.log2 N : ℕ) : ℝ) + 1 ≤ 4 * Lr := by rw [hLr]; exact sr2lvkdecs_log2 hN1
  have hlc0 : (0 : ℝ) ≤ lc := Nat.cast_nonneg _
  have hΛ : ((lc : ℝ) * ((Nat.log2 N : ℝ) + 1)) ≤ 4 * lc * Lr := by nlinarith
  have hΛ0 : (0 : ℝ) ≤ (lc : ℝ) * ((Nat.log2 N : ℝ) + 1) := by positivity
  have hΛ5 : ((lc : ℝ) * ((Nat.log2 N : ℝ) + 1)) ^ 5 ≤ (4 * lc * Lr) ^ 5 :=
    pow_le_pow_left₀ hΛ0 hΛ 5
  have hTr : ((sr2lvkpaffT S L W η N es : ℕ) : ℝ) ≤ 1000000 * (((lc : ℝ) * ((Nat.log2 N : ℝ) + 1)) ^ 5 *
      (((A : ℝ) + 1) * ((B : ℝ) + 1) + (nT : ℝ) * nT)) := by
    have : ((sr2lvkpaffT S L W η N es : ℕ) : ℝ) ≤ ((1000000 * (lc * (Nat.log2 N + 1) *
      (lc * (Nat.log2 N + 1) * (lc * (Nat.log2 N + 1) * (lc * (Nat.log2 N + 1) *
        (lc * (Nat.log2 N + 1))))) * ((A + 1) * (B + 1) + nT * nT)) : ℕ) : ℝ) := by
      exact_mod_cast hTn
    refine this.trans (le_of_eq ?_)
    push_cast; ring
  have hs : (A + 1 : ℝ) * (B + 1) + nT * nT ≤ 5 * P := by linarith
  have hL5 : 0 ≤ Lr ^ 5 := by positivity
  have hfin : ((lc : ℝ) * ((Nat.log2 N : ℝ) + 1)) ^ 5 * (((A : ℝ) + 1) * ((B : ℝ) + 1) + (nT : ℝ) * nT) ≤
      (4 * lc * Lr) ^ 5 * (5 * P) :=
    mul_le_mul hΛ5 hs (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) A) (Nat.cast_nonneg (α := ℝ) B), Nat.cast_nonneg (α := ℝ) A, Nat.cast_nonneg (α := ℝ) B, mul_nonneg (Nat.cast_nonneg (α := ℝ) nT) (Nat.cast_nonneg (α := ℝ) nT)]) (by positivity)
  refine hTr.trans ?_
  unfold sr2lcPow
  rw [← hP, ← hLr]
  have e : (4 * (lc : ℝ) * Lr) ^ 5 = (4 * (lc : ℝ)) ^ 5 * Lr ^ 5 := by ring
  rw [e] at hfin
  nlinarith

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2lvkpaff`.
(`sr2lvkpaff_cost` is proved in FitQ; it was modelled on `sr2lvkpef_cost`, EdFitH; the shape is
`sr2lvkpaffT ≤ C Λ^m (A·B + nT² + A + B + 1)`: giT ≤ 4000 l⁴ nT² (`sr2lvkpef_gpT_le`), the dense
writer `sr2lvkdacf_fw_le`, pieces C/D/header `(A+1)(B+1)·polylog` with the atoms of FitD).
When FitJ's `sr2lvkpaff_cells` and this cost are proved, re-point FrP: replace `sr2lvkpa_frfit` by
`sr2lvkpaff_frfit` in `sr2lvkpa_fr_done` (ModSr2LayVisKindProjRamFrP) and import this file there.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lvkpaff_frfit (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S)
    (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S) (W : Fin L.nb → Sr2VisWord)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
    (hproj : ∃ j, (W j).proj ≠ none) :
    ∃ (need : ℚ → List ℕ → Need) (T : ℚ → ℕ → List ℕ → ℕ) (c0 d0 N0 : ℚ → ℕ),
      (∀ η : ℚ, 0 < η → PolyNeedN (need η)) ∧
      (∀ η : ℚ, 0 < η → η ≤ sr2LSlack ^ 2 / 16 →
        Sr2lvkpaFrFits S L W η (need η) (T η) (c0 η) (d0 η) (N0 η)) ∧
      Sr2lvkpaCost S L W T :=
  ⟨sr2lvkpaffNeed L W, sr2lvkpaffT S L W, fun _ => 16 + sr2lvkpfrbpLP L W, fun _ => 2,
    fun _ => sr2lvkpaffN0 L W, fun η _ => sr2lvkpaff_need_poly L W η,
    fun η hη _ => sr2lvkpaff_fits hL hW hη.le, sr2lvkpaff_cost hL hset hF hW⟩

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
# Projected wFrame: the package (`ModSr2LayVisKindProjRamFrP`)

Prefix `sr2lvkpa`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- A run in a smaller space is a run in the full space (and keeps the cells above it). -/
theorem sr2lvkpft_restrict {lim : Limits} {P : Program} {p d S T : ℕ} {vals : List ℤ}
    {μ : ℕ → ℤ} {R : ℤ → (ℕ → ℤ) → Prop} (hS : S ≤ lim.space)
    (h : Meets { lim with space := S } P p d vals μ T R) :
    Meets lim P p d vals μ T fun r μ' => R r μ' ∧ ∀ a, S ≤ a → μ' a = μ a := by
  obtain ⟨body, hb, σ', c, he, hc, hR, hk⟩ := Frontier.Meets.space_frame hS h
  exact ⟨body, hb, σ', c, he, hc, hR, hk⟩

set_option maxHeartbeats 4000000 in
/-- **The wFrame contract** from an arithmetic bundle. -/
theorem sr2lvkpa_fr_meets {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {m : ℕ} (har : Sr2Arity S m)
    {η : ℚ} {need : List ℕ → Need} {T : ℕ → List ℕ → ℕ} {c0 d0 N0 : ℕ}
    (X : Sr2lvkpaFrFits S L W η need T c0 d0 N0) (P : Program) (base : ℕ)
    (hP : ∀ j < (sr2lvkpftCode L W m base).length, P[base + j]? = (sr2lvkpftCode L W m base)[j]?)
    (c d : ℕ) (hc : c0 ≤ c) (hd : d0 ≤ d) :
    Sr2lvkpaWFrame S L W η P base (sr2lvkprpNp L.nb) c d (sr2lvkpRamPar S L W η) need T N0 := by
  intro R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUT φ hN0 hpre hpe hdig
    hFR hseg hneed
  have hm : es.length = m := by simpa using har _ hpre.dom
  obtain ⟨hpa, -⟩ := hpre.pool
  obtain ⟨Sp, hSp, hdep, hP0, hlimG, hAr, hT⟩ :=
    X lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUT c d φ hc hd hN0 hpre hpe
      hFR hneed
  have hBig : sr2lvkpBig L W (sr2lvkpMB L W) := sr2lvkpb_big L W hW
  have hQ : ∀ i < 89, (P ++ R)[base + i]? = (sr2lvkpftCode L W m base)[i]? := fun i hi => by
    have hl := sr2lvkpft_code_len L W m base
    have hPi := hP i (by omega)
    have hlt : base + i < P.length := by
      by_contra hc'
      push_neg at hc'
      rw [List.getElem?_eq_none hc', List.getElem?_eq_getElem (by omega)] at hPi
      simp at hPi
    rw [List.getElem?_append_left hlt, hPi]
  have hbd : OUT ≤ OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) := Nat.le_add_right _ _
  have hcore := sr2lvkpft_core (S := S) hW hBig (lim := { lim with space := Sp }) (Q := P ++ R)
    (b := base) (dp := dp) (m := m) (SLOTS := SLOTS) hQ (by simpa using hdep) csr es hm φ hseg hdig
    hlimG hpa (by have := hpre.pool_below; omega) hP0 hAr
  refine (sr2lvkpft_restrict hSp hcore).mono hT ?_
  rintro r μ' ⟨⟨END, h1, h2, h3, h4, h5⟩, -⟩
  exact ⟨END, h1, h2, h3, h4, h5⟩

/-- **The wFrame package.** -/
theorem sr2lvkpa_fr_done : stub_pi% @sr2lvkpa_fr.stmt := by
  intro S L hL hset m har hF hlam hbd W hW hcap hproj
  obtain ⟨need, T, c0, d0, N0, hneed, hfit, hcost⟩ :=
    sr2lvkpaff_frfit S L hL hset har hF hlam hbd W hW hcap hproj
  exact ⟨{ code := fun _ base => sr2lvkpftCode L W m base
           c0 := c0, d0 := d0, T := T, need := need, hneed := hneed, cost := hcost, N0 := N0
           meets := fun η P base hη hηm hP c d hc hd =>
             sr2lvkpa_fr_meets hW har (hfit η hη hηm) P base hP c d hc hd }⟩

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
# Dense wTups: the real-exponent shape bound (`ModSr2LayVisKindDenseRamTuD4`)

Prefix `sr2lvkdtuD`. `sr2lvkdtuD_shape_abs`: the six monomials of `sr2lkrtaNShapeA` are at most
`44 · N^E` once each factor is at most its power of `N` and the six exponent sums are at most `E`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

set_option maxHeartbeats 8000000 in
theorem sr2lvkdtuD_shape_abs {N : ℕ} (hN : 1 ≤ N) {SA SB SI SCA SW Rb SLb nT s : ℕ}
    {pA pB pI pC pW pL pK pS E : ℚ}
    (fA : (SA : ℝ) ≤ 1 * (N : ℝ) ^ (pA : ℝ)) (fB : (SB : ℝ) ≤ 1 * (N : ℝ) ^ (pB : ℝ))
    (fI : (SI : ℝ) ≤ 1 * (N : ℝ) ^ (pI : ℝ)) (fC : (SCA : ℝ) ≤ 1 * (N : ℝ) ^ (pC : ℝ))
    (fW : (SW : ℝ) ≤ 32 * (N : ℝ) ^ (pW : ℝ)) (fL : (SLb : ℝ) ≤ 2 * (N : ℝ) ^ (pL : ℝ))
    (fR : (Rb : ℝ) ≤ 2 * (N : ℝ) ^ (pA : ℝ))
    (fK : (nT : ℝ) ≤ 1 * (N : ℝ) ^ (pK : ℝ)) (fS : (s : ℝ) ≤ 1 * (N : ℝ) ^ (pS : ℝ))
    (h1 : pA + pB + pK + pW ≤ E) (h2 : pI + pB + pK ≤ E) (h3 : pA + pB + pK ≤ E)
    (h4a : pI + pL + pS + pK + pK ≤ E) (h4b : pA + pL + pS + pK + pK ≤ E)
    (h5 : pC + pA + pK + pK ≤ E) (h6 : pK + pK + pS ≤ E) :
    ((sr2lkrtaNShapeA nT s SA SI SB SCA SW Rb SLb : ℕ) : ℝ) ≤ 44 * (N : ℝ) ^ (E : ℝ) := by
  have z : ∀ x : ℕ, (0 : ℝ) ≤ x := fun x => Nat.cast_nonneg _
  have m := fun {x y : ℝ} {c1 c2 : ℝ} {p q : ℚ} (hc1 : 0 ≤ c1) (hy0 : 0 ≤ y) (hc2 : 0 ≤ c2)
    (hx : x ≤ c1 * (N : ℝ) ^ ((p : ℚ) : ℝ)) (hy : y ≤ c2 * (N : ℝ) ^ ((q : ℚ) : ℝ)) =>
    sr2lkrtaNb_m2 hN hc1 hy0 hc2 hx hy
  have mc := fun {x c : ℝ} {p q : ℚ} (hc : 0 ≤ c) (h : x ≤ c * (N : ℝ) ^ ((p : ℚ) : ℝ))
    (hpq : p ≤ q) => sr2lkrtaNb_mc hN hc h hpq
  -- m1 = SA SB nT SW
  have a1 := m (by norm_num) (z SB) (by norm_num) fA fB
  have a2 := m (by norm_num) (z nT) (by norm_num) a1 fK
  have a3 := m (by norm_num) (z SW) (by norm_num) a2 fW
  have b1 := m (by norm_num) (z SB) (by norm_num) fI fB
  have b2 := m (by norm_num) (z nT) (by norm_num) b1 fK
  have c1 := m (by norm_num) (z SB) (by norm_num) fR fB
  have c2 := m (by norm_num) (z nT) (by norm_num) c1 fK
  -- m4
  have d0 : ((SI + Rb : ℕ) : ℝ) ≤ 1 * (N : ℝ) ^ (pI : ℝ) + 2 * (N : ℝ) ^ (pA : ℝ) := by
    push_cast; linarith
  have d1 := m (by norm_num) (z SLb) (by norm_num) fI fL
  have d1' := m (by norm_num) (z SLb) (by norm_num) fR fL
  have d2 := m (by norm_num) (z s) (by norm_num) d1 fS
  have d2' := m (by norm_num) (z s) (by norm_num) d1' fS
  have d3 := m (by norm_num) (z nT) (by norm_num) d2 fK
  have d3' := m (by norm_num) (z nT) (by norm_num) d2' fK
  have d4 := m (by norm_num) (z nT) (by norm_num) d3 fK
  have d4' := m (by norm_num) (z nT) (by norm_num) d3' fK
  -- m5
  have e1 := m (by norm_num) (z Rb) (by norm_num) fC fR
  have e2 := m (by norm_num) (z nT) (by norm_num) e1 fK
  have e3 := m (by norm_num) (z nT) (by norm_num) e2 fK
  -- m6
  have f1 := m (by norm_num) (z nT) (by norm_num) fK fK
  have f2 := m (by norm_num) (z s) (by norm_num) f1 fS
  have g1 := mc (by norm_num) a3 (show pA + pB + pK + pW ≤ E from h1)
  have g2 := mc (by norm_num) b2 h2
  have g3 := mc (by norm_num) c2 h3
  have g4 := mc (by norm_num) d4 h4a
  have g4' := mc (by norm_num) d4' h4b
  have g5 := mc (by norm_num) e3 h5
  have g6 := mc (by norm_num) f2 h6
  have hP : 0 ≤ (N : ℝ) ^ (E : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold sr2lkrtaNShapeA
  push_cast
  nlinarith [g1, g2, g3, g4, g4', g5, g6]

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
# Dense wTups: the adapter time at the contract's instances (`ModSr2LayVisKindDenseRamTuD2`)

Prefix `sr2lvkdtuD`. `sr2lvkdtuDTAu`: an instance-free (φ-free) bound of the adapter time
`sr2lkrtaMTA`, `30000000 · u⁴ · sr2lkrtaNShape` (`sr2lkrtaN_cost`), with `u` an explicit
(valid for every `N`, including `0`) bound of `4 Wb + nb + 14` and `w`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The width bound `Wb` at the size bounds. -/
noncomputable def sr2lvkdtuDWm (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  (sr2lvkdGeoOf L W N es).nK + (sr2lvkdGeoOf L W N es).Bt +
    Nat.log2 (sr2lvkdtuDSA S η N es + sr2lvkdtuDSB S η N es + (sr2lvkdtuDSB S η N es + 1)) + 1

/-- The word-size size `SW`. -/
noncomputable def sr2lvkdtuDSW (S : Sr2NodeSpec) (N : ℕ) (es : List ℕ) : ℕ :=
  32 * srExpSizeExact N (S.w (sr2lvkdXs N es))

/-- The adapter width `u`. -/
noncomputable def sr2lvkdtuDu (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  4 * sr2lvkdtuDWm S L W η N es + L.nb + 14 + Nat.log2 (sr2lvkdtuDSW S N es)

/-- The slot bound. -/
noncomputable def sr2lvkdtuDSLb (S : Sr2NodeSpec) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  srExpSizeExact N (S.w (sr2lvkdXs N es) - (S.st (sr2lvkdXs N es)).G + η) + 1

/-- The row bound `Rb = SA + 2^(MF + MO)`. -/
noncomputable def sr2lvkdtuDRb (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lvkdtuDSA S η N es + 2 ^ (((sr2lvkdGeoOf L W N es).NF - (sr2lvkdGeoOf L W N es).FF) +
    ((sr2lvkdGeoOf L W N es).NO - (sr2lvkdGeoOf L W N es).FO))

/-- **The adapter time bound** (φ-free). -/
noncomputable def sr2lvkdtuDTAu (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  30000000 * sr2lvkdtuDu S L W η N es ^ 4 *
    sr2lkrtaNShape ((sr2lvkdGeoOf L W N es).par (fun _ => 0)) (sr2lvkdtuDSA S η N es)
      (srExpSizeExact N ((S.st (sr2lvkdXs N es)).A - (S.st (sr2lvkdXs N es)).X + η))
      (sr2lvkdtuDSB S η N es) (srExpSizeExact N ((S.st (sr2lvkdXs N es)).A + η))
      (sr2lvkdtuDSW S N es) (sr2lvkdtuDRb S L W η N es) (sr2lvkdtuDSLb S η N es)

set_option maxHeartbeats 8000000 in
/-- **The cost of the adapter at the contract's instances.** -/
theorem sr2lvkdtuD_cost {S : Sr2NodeSpec} {L : Sr2LaySpec} (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (N : ℕ) (es : List ℕ)
    (φ : Fin ((sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt) → Fin 2)
    (numR numI numJ w nP capA capB : ℕ)
    (hR : numR ≤ sr2lvkdtuDSA S η N es)
    (hI : numI ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).A -
      (S.st (es.map (srExchRate N))).X + η))
    (hJ : numJ ≤ sr2lvkdtuDSB S η N es) (hP : nP ≤ numJ + 1)
    (hCA : capA ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).A + η))
    (hW2 : 2 ^ w ≤ 32 * srExpSizeExact N (S.w (es.map (srExchRate N))))
    (hSl : numJ ≤ nP * srExpSizeExact N ((S.w (es.map (srExchRate N))) -
      (S.st (es.map (srExchRate N))).G + η)) :
    sr2lkrtaMTA ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)) L.nb
        (sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) numR numI numJ nP w capA capB ≤
      sr2lvkdtuDTAu S L W η N es := by
  have hok : ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)).OK := (sr2lvkdGeoOf L W N es).par_ok _
  have hn1 : numR + numJ + nP < 2 ^ (Nat.log2 (numR + numJ + nP) + 1) := Nat.lt_log2_self
  have hn2 : 2 ^ (Nat.log2 (numR + numJ + nP) + 1) ≤ 2 ^ sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP :=
    Nat.pow_le_pow_right (by norm_num) (by unfold sr2lvkdwfWb; omega)
  have hwb : (sr2lvkdGeoOf L W N es).nK + (sr2lvkdGeoOf L W N es).NF + (sr2lvkdGeoOf L W N es).NO ≤ sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP := by
    unfold sr2lvkdwfWb; show _ ≤ (sr2lvkdGeoOf L W N es).nK + ((sr2lvkdGeoOf L W N es).NF + (sr2lvkdGeoOf L W N es).NO) + _ + 1; omega
  have hlg := sr2lvkdwb_log2_mono (show numR + numJ + nP ≤ sr2lvkdtuDSA S η N es +
    sr2lvkdtuDSB S η N es + (sr2lvkdtuDSB S η N es + 1) by omega)
  have hu : 4 * sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP + L.nb + 14 ≤ sr2lvkdtuDu S L W η N es := by
    unfold sr2lvkdtuDu sr2lvkdtuDWm sr2lvkdwfWb; omega
  have h1 : ∀ r : ℚ, 1 ≤ srExpSizeExact N r := fun r => Nat.one_le_two_pow
  have hSW1 : 1 ≤ sr2lvkdtuDSW S N es := by unfold sr2lvkdtuDSW; have := h1 (S.w (sr2lvkdXs N es)); omega
  have hwu : w ≤ sr2lvkdtuDu S L W η N es := by
    have : w ≤ Nat.log2 (sr2lvkdtuDSW S N es) :=
      (Nat.le_log2 (by omega)).2 hW2
    unfold sr2lvkdtuDu; omega
  have hSLb : sr2lvgSL numJ nP ≤ sr2lvkdtuDSLb S η N es := by
    unfold sr2lvgSL sr2lvkdtuDSLb sr2lvkdXs
    have := Nat.div_le_of_le_mul hSl
    omega
  have hc := sr2lkrtaN_cost (g := (sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)) hok (nb := L.nb)
    (Wb := sr2lvkdwfWb (sr2lvkdGeoOf L W N es) numR numJ nP) (numR := numR) (numI := numI) (numJ := numJ)
    (nP := nP) (w := w) (capA := capA) (capB := capB)
    (u := sr2lvkdtuDu S L W η N es) (SA := sr2lvkdtuDSA S η N es)
    (SI := srExpSizeExact N ((S.st (sr2lvkdXs N es)).A - (S.st (sr2lvkdXs N es)).X + η))
    (SB := sr2lvkdtuDSB S η N es) (SCA := srExpSizeExact N ((S.st (sr2lvkdXs N es)).A + η))
    (SW := sr2lvkdtuDSW S N es) (Rb := sr2lvkdtuDRb S L W η N es)
    (SLb := sr2lvkdtuDSLb S η N es)
    hwb hu hwu (by omega) (by omega) hR hI hJ hP hCA hW2 le_rfl hSLb (h1 _) (h1 _) (h1 _) (h1 _)
    (by unfold sr2lvkdtuDSLb; omega)
  refine hc.trans (le_of_eq ?_)
  rfl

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
# Dense wTups: the cost (`ModSr2LayVisKindDenseRamTuD5`)

Prefix `sr2lvkdtuD`. `sr2lvkdtuD_shape`: the adapter shape at the dense geometry is at most `44 N^E`
(`E = F − d + kη η`), from `Sr2StateInv` (aggregate), `room`, `sr2lvkdtuD_ffo`, `sr2lvkdtuD_mm`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

set_option maxHeartbeats 16000000 in
/-- **The shape bound.** -/
theorem sr2lvkdtuD_shape {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {η : ℚ} (hη : 0 < η)
    (hη1 : η ≤ 1) {N : ℕ} {es : List ℕ} (hN : 1 ≤ N) (hdom : S.dom (sr2lvkdXs N es)) :
    ((sr2lkrtaNShape ((sr2lvkdGeoOf L W N es).par (fun _ => 0)) (sr2lvkdtuDSA S η N es)
      (srExpSizeExact N ((S.st (sr2lvkdXs N es)).A - (S.st (sr2lvkdXs N es)).X + η))
      (sr2lvkdtuDSB S η N es) (srExpSizeExact N ((S.st (sr2lvkdXs N es)).A + η))
      (sr2lvkdtuDSW S N es) (sr2lvkdtuDRb S L W η N es) (sr2lvkdtuDSLb S η N es) : ℕ) : ℝ) ≤
      44 * (N : ℝ) ^ ((sr2lvkdamE S L W η N es : ℚ) : ℝ) := by
  obtain ⟨parent, t, ht, inv⟩ := hset _ hdom
  obtain ⟨r1, -, r3, -⟩ := sr2lvkdecs_rates hL hW hdom hη.le hη1
  have hc := sr2lvkdtuD_Bwk_nonneg hL hW hdom
  have hk0 := sr2lvkdecx_k_nonneg hL hW hdom
  have hKe : (16 : ℚ) ≤ sr2lvkdKeta L W := by
    have : 16 ≤ sr2lvkdKeta L W := by unfold sr2lvkdKeta; omega
    exact_mod_cast this
  have hKη : 16 * η ≤ (sr2lvkdKeta L W : ℚ) * η := mul_le_mul_of_nonneg_right hKe hη.le
  have hE : sr2lvkdamE S L W η N es = (S.st (sr2lvkdXs N es)).R + (S.st (sr2lvkdXs N es)).A +
      (S.st (sr2lvkdXs N es)).B - S.d (sr2lvkdXs N es) + sr2lvkdKeta L W * η := rfl
  have iX := inv.X_nonneg; have iXw := inv.X_le; have iG := inv.G_nonneg; have iGw := inv.G_lt
  have iDK := inv.dk; have iK := inv.k_pos; have iD := inv.d_pos; have iW := inv.w_lt
  have iA := inv.A_gt; have iB := inv.B_gt; have iRG := inv.RG; have iRXG := inv.RXG
  have hσ := sr2LSlack_pos
  have hR0 : 0 ≤ (S.st (sr2lvkdXs N es)).R := by linarith
  have hw0 : 0 ≤ S.w (sr2lvkdXs N es) := by linarith
  have hAX : 0 ≤ (S.st (sr2lvkdXs N es)).A - (S.st (sr2lvkdXs N es)).X + η := by linarith
  have hA0 : 0 ≤ (S.st (sr2lvkdXs N es)).A + η := by linarith
  have hL0 : 0 ≤ S.w (sr2lvkdXs N es) - (S.st (sr2lvkdXs N es)).G + η := by linarith
  have fA := srExpSizeExact_le_rpow hN r1
  have fB := srExpSizeExact_le_rpow hN r3
  have fI := srExpSizeExact_le_rpow hN hAX
  have fC := srExpSizeExact_le_rpow hN hA0
  have fW0 := srExpSizeExact_le_rpow hN hw0
  have fL0 := srExpSizeExact_le_rpow hN hL0
  have fK := sr2lvkdecs_nT hL hW hN hdom
  have fS := sr2lvkdtuD_ffo hL hW hdom hN
  have fM := sr2lvkdtuD_mm hL hW hdom hN
  have fR1 : (1 : ℝ) ≤ (N : ℝ) ^ (((S.w (sr2lvkdXs N es) - (S.st (sr2lvkdXs N es)).G + η : ℚ)) : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by exact_mod_cast hL0)
  have fRR : (N : ℝ) ^ (((S.st (sr2lvkdXs N es)).R : ℚ) : ℝ) ≤
      (N : ℝ) ^ (((S.st (sr2lvkdXs N es)).R + η : ℚ) : ℝ) :=
    sr2lvkdecs_rpow_le hN (by linarith)
  have hsh : sr2lkrtaNShape ((sr2lvkdGeoOf L W N es).par (fun _ => 0)) (sr2lvkdtuDSA S η N es)
      (srExpSizeExact N ((S.st (sr2lvkdXs N es)).A - (S.st (sr2lvkdXs N es)).X + η))
      (sr2lvkdtuDSB S η N es) (srExpSizeExact N ((S.st (sr2lvkdXs N es)).A + η))
      (sr2lvkdtuDSW S N es) (sr2lvkdtuDRb S L W η N es) (sr2lvkdtuDSLb S η N es) =
      sr2lkrtaNShapeA (2 ^ (sr2lvkdGeoOf L W N es).nK)
        (2 ^ ((sr2lvkdGeoOf L W N es).FF + (sr2lvkdGeoOf L W N es).FO)) (sr2lvkdtuDSA S η N es)
      (srExpSizeExact N ((S.st (sr2lvkdXs N es)).A - (S.st (sr2lvkdXs N es)).X + η))
      (sr2lvkdtuDSB S η N es) (srExpSizeExact N ((S.st (sr2lvkdXs N es)).A + η))
      (sr2lvkdtuDSW S N es) (sr2lvkdtuDRb S L W η N es) (sr2lvkdtuDSLb S η N es) := rfl
  rw [hsh]
  refine sr2lvkdtuD_shape_abs hN (E := sr2lvkdamE S L W η N es)
    (pA := (S.st (sr2lvkdXs N es)).R + η)
    (pB := (S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η)
    (pI := (S.st (sr2lvkdXs N es)).A - (S.st (sr2lvkdXs N es)).X + η)
    (pC := (S.st (sr2lvkdXs N es)).A + η) (pW := S.w (sr2lvkdXs N es))
    (pL := S.w (sr2lvkdXs N es) - (S.st (sr2lvkdXs N es)).G + η) (pK := L.k (sr2lvkdXs N es))
    (pS := (S.st (sr2lvkdXs N es)).B - S.w (sr2lvkdXs N es) - L.k (sr2lvkdXs N es))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [one_mul]; exact fA
  · rw [one_mul]; exact fB
  · rw [one_mul]; exact fI
  · rw [one_mul]; exact fC
  · unfold sr2lvkdtuDSW; push_cast at fW0 ⊢; linarith
  · unfold sr2lvkdtuDSLb; push_cast at fL0 fR1 ⊢; linarith
  · unfold sr2lvkdtuDRb; push_cast
    have : (((2 ^ (((sr2lvkdGeoOf L W N es).NF - (sr2lvkdGeoOf L W N es).FF) +
      ((sr2lvkdGeoOf L W N es).NO - (sr2lvkdGeoOf L W N es).FO)) : ℕ) : ℝ)) ≤ _ := fM
    unfold sr2lvkdtuDSA; push_cast at this fA fRR ⊢; linarith
  · rw [one_mul]; exact fK
  · rw [one_mul]; exact fS
  all_goals (rw [hE]; push_cast; nlinarith)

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
# Dense wTups: the polylog cost (`ModSr2LayVisKindDenseRamTuD6`)

Prefix `sr2lvkdtuD`. **`sr2lvkdtuD_costs`**: `sr2lvkdtuDT ≤ sr2lcPow C 4 N (sr2lvkdamE …)` for `N ≥ 1`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lvkdtuD_E_ge {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {η : ℚ} (hη : 0 < η)
    {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es)) :
    2 * L.k (sr2lvkdXs N es) ≤ sr2lvkdamE S L W η N es := by
  obtain ⟨parent, t, ht, inv⟩ := hset _ hdom
  have hKe : (16 : ℚ) ≤ sr2lvkdKeta L W := by
    have : 16 ≤ sr2lvkdKeta L W := by unfold sr2lvkdKeta; omega
    exact_mod_cast this
  have hKη : 16 * η ≤ (sr2lvkdKeta L W : ℚ) * η := mul_le_mul_of_nonneg_right hKe hη.le
  have hE : sr2lvkdamE S L W η N es = (S.st (sr2lvkdXs N es)).R + (S.st (sr2lvkdXs N es)).A +
      (S.st (sr2lvkdXs N es)).B - S.d (sr2lvkdXs N es) + sr2lvkdKeta L W * η := rfl
  have := inv.X_nonneg; have := inv.X_le; have := inv.G_nonneg; have := inv.G_lt
  have := inv.dk; have := inv.k_pos; have := inv.d_pos; have := inv.w_lt; have := inv.A_gt
  have := inv.B_gt; have := inv.RG; have := sr2LSlack_pos
  rw [hE]; nlinarith

theorem sr2lvkdtuD_fin {a cu m Lr P q Sh : ℝ} (ha : 0 ≤ a) (hcu : 0 ≤ cu) (hm0 : 0 ≤ m)
    (hm : m ≤ 4 * Lr) (hLr1 : 1 ≤ Lr) (hP1 : 1 ≤ P) (hq0 : 0 ≤ q) (hq : q ≤ P) (hSh0 : 0 ≤ Sh)
    (hSh : Sh ≤ 44 * P) :
    2000 * ((a * m) ^ 3 * q) + (30 * (a * m) + 35) + 30000000 * (cu * m) ^ 4 * Sh + 150 ≤
      (2000 * (4 * a) ^ 3 + 120 * a + 35 + 30000000 * 44 * (4 * cu) ^ 4 + 150) * Lr ^ 4 * P := by
  have hLr0 : 0 ≤ Lr := by linarith
  have hL4 : Lr ≤ Lr ^ 4 := by
    calc Lr = Lr ^ 1 := (pow_one _).symm
      _ ≤ Lr ^ 4 := pow_le_pow_right₀ hLr1 (by norm_num)
  have hL41 : 1 ≤ Lr ^ 4 := one_le_pow₀ hLr1
  have s1 : (a * m) ^ 3 ≤ (4 * a) ^ 3 * Lr ^ 4 :=
    calc (a * m) ^ 3 ≤ (a * (4 * Lr)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hm ha) 3
      _ = (4 * a) ^ 3 * Lr ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLr1 (by norm_num)) (by positivity)
  have t1 := mul_le_mul s1 hq (by assumption) (by positivity)
  have hcu4 : (cu * m) ^ 4 ≤ (4 * cu) ^ 4 * Lr ^ 4 :=
    calc (cu * m) ^ 4 ≤ (cu * (4 * Lr)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hm hcu) 4
      _ = _ := by ring
  have t3 := mul_le_mul hcu4 hSh hSh0 (by positivity)
  have t2a : a * m ≤ 4 * a * Lr := by nlinarith
  have t2b : a * Lr ≤ a * Lr ^ 4 := mul_le_mul_of_nonneg_left hL4 ha
  have t2c : (120 * a + 35) * Lr ^ 4 ≤ (120 * a + 35) * Lr ^ 4 * P :=
    le_mul_of_one_le_right (by positivity) hP1
  have t4 : 150 ≤ 150 * Lr ^ 4 * P := by nlinarith
  have e1 : 30000000 * (cu * m) ^ 4 * Sh ≤ 30000000 * 44 * (4 * cu) ^ 4 * Lr ^ 4 * P := by nlinarith
  nlinarith [t1, e1, t2a, t2b, t2c, t4]

set_option maxHeartbeats 16000000 in
/-- **The cost.** -/
theorem sr2lvkdtuD_costs {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {η : ℚ} (hη : 0 < η)
    (hη1 : η ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (es : List ℕ), 1 ≤ N → S.dom (es.map (srExchRate N)) →
      ((sr2lvkdtuDT S L W η (sr2lvkdtuDTAu S L W η) N es : ℕ) : ℝ) ≤
        sr2lcPow C 4 N (sr2lvkdamE S L W η N es) := by
  refine ⟨2000 * (4 * (sr2lvkdecsCL L W : ℝ)) ^ 3 + 120 * (sr2lvkdecsCL L W : ℝ) + 35 +
    30000000 * 44 * (4 * ((4 * sr2lvkdecsCL L W + L.nb + 25 : ℕ) : ℝ)) ^ 4 + 150, by positivity,
    fun N es hN hdom => ?_⟩
  have hdom' : S.dom (sr2lvkdXs N es) := hdom
  have hΛ := sr2lvkdecs_lam hL hW hN hdom' hη.le hη1
  have hSh := sr2lvkdtuD_shape hL hset hW hη hη1 hN hdom'
  have hE2 := sr2lvkdtuD_E_ge hL hset hW hη hdom'
  have fK := sr2lvkdecs_nT hL hW hN hdom'
  obtain ⟨r1, r2, r3, r4⟩ := sr2lvkdecs_rates hL hW hdom' hη.le hη1
  have hwb : 0 ≤ S.w (sr2lvkdXs N es) := by
    obtain ⟨parent, t, ht, inv⟩ := hset _ hdom'
    have := inv.X_nonneg; have := inv.X_le; linarith
  have hw1 : S.w (sr2lvkdXs N es) ≤ ((1 : ℕ) : ℚ) := by
    obtain ⟨parent, t, ht, inv⟩ := hset _ hdom'
    have := inv.w_lt; have := sr2LSlack_pos; push_cast; linarith
  have hSW := sr2lvkdecs_size_le hN hwb hw1
  -- naturals
  obtain ⟨n, hn⟩ : ∃ x, x = Nat.log2 N := ⟨_, rfl⟩
  obtain ⟨CL, hCL⟩ : ∃ x, x = sr2lvkdecsCL L W := ⟨_, rfl⟩
  have hN2 : N < 2 ^ (n + 1) := hn ▸ Nat.lt_log2_self
  have hSWlt : sr2lvkdtuDSW S N es < 2 ^ (n + 6) := by
    unfold sr2lvkdtuDSW
    have : srExpSizeExact N (S.w (sr2lvkdXs N es)) ≤ N := by simpa using hSW
    have h2 : 2 ^ (n + 6) = 32 * 2 ^ (n + 1) := by rw [show n + 6 = (n + 1) + 5 by ring, pow_add]; ring
    omega
  have hlgW : Nat.log2 (sr2lvkdtuDSW S N es) < n + 6 := (Nat.log2_lt (by
    unfold sr2lvkdtuDSW
    have h1 : 1 ≤ srExpSizeExact N (S.w (sr2lvkdXs N es)) := Nat.one_le_two_pow
    omega)).2 hSWlt
  unfold sr2lvkdecbpL sr2lvkdecbpLg at hΛ
  rw [← hn, ← hCL] at hΛ
  have hWm : sr2lvkdtuDWm S L W η N es ≤ CL * (n + 1) + 1 := by
    unfold sr2lvkdtuDWm sr2lvkdtuDSA sr2lvkdtuDSB; omega
  have hu : sr2lvkdtuDu S L W η N es ≤ (4 * CL + L.nb + 25) * (n + 1) := by
    unfold sr2lvkdtuDu
    have e : (4 * CL + L.nb + 25) * (n + 1) = 4 * (CL * (n + 1)) + (L.nb + 25) * (n + 1) := by ring
    have : n + (L.nb + 25) ≤ (L.nb + 25) * (n + 1) := by nlinarith [Nat.zero_le L.nb]
    omega
  have hLg : sr2lvkdecbpLg (sr2lvkdGeoOf L W N es) ≤ CL * (n + 1) := by
    unfold sr2lvkdecbpLg; omega
  have hgp := sr2lvkdecbp_gp_le (sr2lvkdGeoOf L W N es)
  have hlg2 : Nat.log2 (sr2lvkdtuDSA S η N es + sr2lvkdtuDSB S η N es +
      (sr2lvkdtuDSB S η N es + 1)) ≤ CL * (n + 1) := by
    unfold sr2lvkdtuDSA sr2lvkdtuDSB; omega
  have hk0 := sr2lvkdecx_k_nonneg hL hW hdom'
  have hE0 : 0 ≤ sr2lvkdamE S L W η N es := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨P, hP⟩ : ∃ x : ℝ, x = (N : ℝ) ^ ((sr2lvkdamE S L W η N es : ℚ) : ℝ) := ⟨_, rfl⟩
  have hP1 : 1 ≤ P := by rw [hP]; exact Real.one_le_rpow hN1 (by exact_mod_cast hE0)
  have hnT2 : ((sr2lvkdGeoOf L W N es).nT : ℝ) * ((sr2lvkdGeoOf L W N es).nT : ℝ) ≤ P := by
    have := mul_le_mul fK fK (by positivity) (by positivity)
    rw [sr2lvkdecs_rpow_mul hN] at this
    rw [hP]; exact this.trans (sr2lvkdecs_rpow_le hN (by linarith))
  obtain ⟨Lr, hLr⟩ : ∃ x : ℝ, x = Real.log (N : ℝ) + 1 := ⟨_, rfl⟩
  have hLr1 : 1 ≤ Lr := by have := Real.log_nonneg hN1; rw [hLr]; linarith
  have hm : ((n : ℝ) + 1) ≤ 4 * Lr := by
    have := sr2lvkdecs_log2 hN
    rw [hLr, hn]; exact this
  -- the nat bound
  have hTn : sr2lvkdtuDT S L W η (sr2lvkdtuDTAu S L W η) N es ≤
      2000 * ((CL * (n + 1)) ^ 3 * ((sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).nT)) +
        (30 * (CL * (n + 1)) + 35) +
        30000000 * ((4 * CL + L.nb + 25) * (n + 1)) ^ 4 *
          sr2lkrtaNShape ((sr2lvkdGeoOf L W N es).par (fun _ => 0)) (sr2lvkdtuDSA S η N es)
            (srExpSizeExact N ((S.st (sr2lvkdXs N es)).A - (S.st (sr2lvkdXs N es)).X + η))
            (sr2lvkdtuDSB S η N es) (srExpSizeExact N ((S.st (sr2lvkdXs N es)).A + η))
            (sr2lvkdtuDSW S N es) (sr2lvkdtuDRb S L W η N es) (sr2lvkdtuDSLb S η N es) + 150 := by
    unfold sr2lvkdtuDT sr2lvkdtuDTAu
    have h1 : sr2lvkdgpT (sr2lvkdGeoOf L W N es) ≤
        2000 * ((CL * (n + 1)) ^ 3 * ((sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).nT)) :=
      hgp.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hLg 3)))
    have h2 : srLog2Steps (sr2lvkdtuDSA S η N es + sr2lvkdtuDSB S η N es +
        (sr2lvkdtuDSB S η N es + 1)) ≤ 30 * (CL * (n + 1)) + 35 := by
      unfold srLog2Steps; omega
    have h3 : sr2lvkdtuDu S L W η N es ^ 4 ≤ ((4 * CL + L.nb + 25) * (n + 1)) ^ 4 :=
      Nat.pow_le_pow_left hu 4
    have h4 := Nat.mul_le_mul_left 30000000 h3
    have h5 := Nat.mul_le_mul_right
      (sr2lkrtaNShape ((sr2lvkdGeoOf L W N es).par (fun _ => 0)) (sr2lvkdtuDSA S η N es)
            (srExpSizeExact N ((S.st (sr2lvkdXs N es)).A - (S.st (sr2lvkdXs N es)).X + η))
            (sr2lvkdtuDSB S η N es) (srExpSizeExact N ((S.st (sr2lvkdXs N es)).A + η))
            (sr2lvkdtuDSW S N es) (sr2lvkdtuDRb S L W η N es) (sr2lvkdtuDSLb S η N es)) h4
    omega
  have hTr := (Nat.cast_le (α := ℝ)).2 hTn
  push_cast at hTr
  obtain ⟨Sh, hSd⟩ : ∃ x : ℝ, x = ((sr2lkrtaNShape ((sr2lvkdGeoOf L W N es).par (fun _ => 0))
    (sr2lvkdtuDSA S η N es)
    (srExpSizeExact N ((S.st (sr2lvkdXs N es)).A - (S.st (sr2lvkdXs N es)).X + η))
    (sr2lvkdtuDSB S η N es) (srExpSizeExact N ((S.st (sr2lvkdXs N es)).A + η))
    (sr2lvkdtuDSW S N es) (sr2lvkdtuDRb S L W η N es) (sr2lvkdtuDSLb S η N es) : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hP] at hSh
  have hSh0 : 0 ≤ Sh := by rw [hSd]; exact Nat.cast_nonneg _
  have hSh' : Sh ≤ 44 * P := by rw [hSd]; exact hSh
  have hTr : ((sr2lvkdtuDT S L W η (sr2lvkdtuDTAu S L W η) N es : ℕ) : ℝ) ≤
      2000 * ((((CL : ℕ) : ℝ) * ((n : ℝ) + 1)) ^ 3 * (((sr2lvkdGeoOf L W N es).nT : ℝ) *
        ((sr2lvkdGeoOf L W N es).nT : ℝ))) + (30 * (((CL : ℕ) : ℝ) * ((n : ℝ) + 1)) + 35) +
        30000000 * ((((4 * CL + L.nb + 25 : ℕ)) : ℝ) * ((n : ℝ) + 1)) ^ 4 * Sh + 150 := by
    rw [hSd]; exact_mod_cast hTn
  unfold sr2lcPow
  rw [← hP, ← hLr, ← hCL]
  have := sr2lvkdtuD_fin (a := (CL : ℝ)) (cu := ((4 * CL + L.nb + 25 : ℕ) : ℝ)) (m := (n : ℝ) + 1)
    (Lr := Lr) (P := P) (q := ((sr2lvkdGeoOf L W N es).nT : ℝ) * ((sr2lvkdGeoOf L W N es).nT : ℝ))
    (Sh := Sh) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) hm hLr1 hP1
    (by positivity) hnT2 hSh0 hSh'
  refine hTr.trans (this.trans (le_of_eq ?_))
  rw [hCL]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Light
/-- **The dense wTups run-bundle data** (the placeholder `sr2lvkdtu_run`, proved). -/
theorem sr2lvkdtu_run_done : stub_pi% @sr2lvkdtu_run.stmt := by
  intro S L hL hset m har hlam hbd W hW hcap hdense
  obtain ⟨-, cE, kE, -, hP⟩ := sr2lkrta_adapter_data
  refine ⟨fun _ _ b => sr2lkrtaMCode (b + 13), fun η => sr2lvkdtuDNeed L W η cE kE,
    fun η => sr2lvkdtuDT S L W η (sr2lvkdtuDTAu S L W η), fun _ => sr2lvkptfC0 L cE kE,
    fun _ => sr2lvkdtuDD0 L W kE, fun η _ => sr2lvkdtuD_need_poly L W η cE kE, ?_, ?_⟩
  · intro η hη hη1
    refine sr2lvkdtuD_run hL hη (TA := fun g nb Wb numR numI numJ nP w capA capB =>
        sr2lkrtaMTA g nb Wb numR numI numJ nP w capA capB)
      (EB := fun g nb _Wb numR numI numJ nP w capA capB => sr2lkrtaMEB g nb numR numI numJ nP w capA capB)
      (Scr := fun g nb Wb numR _numI numJ nP _w _capA _capB => sr2lkrtaMScr g nb Wb numR numJ nP)
      (cE := cE) (kE := kE) ?_ hP (sr2lvkdtuDTAu S L W η) ?_
    · intro Q nl base hAt lim d
      exact sr2lkrta_reloc (lim := lim) (Q := Q) (b := base + 13) (d := d) hAt.2.2.2
    · intro N es φ numR numI numJ w nP capA capB hdom hR hI hJ hP' hCA hCB hW2 hSl
      exact sr2lvkdtuD_cost W η N es φ numR numI numJ w nP capA capB hR hI hJ hP' hCA hW2 hSl
  · intro η hη hη1
    obtain ⟨C, hC, h⟩ := sr2lvkdtuD_costs hL hset hW hη hη1
    exact ⟨1, C, 4, hC, fun N es hN hdom => h N es hN hdom⟩
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
/-- **The dense wTups package.** -/
theorem sr2lvkdam_tu_done : stub_pi% @sr2lvkdam_tu.stmt := by
  intro S L hL hset m har hlam hbd W hW hcap hdense
  obtain ⟨adc, need, T, c0, d0, hneed, hrun, hcost⟩ :=
    sr2lvkdtu_run_done S L hL hset har hlam hbd W hW hcap hdense
  exact sr2lvkdtu_of_run hL W har adc need T c0 d0 hneed hrun hcost
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
theorem sr2lvkd_ram_done : stub_pi% @sr2lvkd_ram.stmt := by
  intro S L hL hset m har hlam hbd W hW hcap hdense
  obtain ⟨Pl, il, CL, KL, needL, hpl, hl⟩ := sr2lvkdk_lam hlam
  obtain ⟨QP⟩ := sr2lvkdam_pe_done S L hL hset har hlam hbd W hW hcap hdense
  obtain ⟨QE⟩ := sr2lvkdam_ed_done S L hL hset har hlam hbd W hW hcap hdense
  obtain ⟨QT⟩ := sr2lvkdam_tu_done S L hL hset har hlam hbd W hW hcap hdense
  let I : Sr2lvkdamIn S L W m := ⟨Pl, il, CL, KL, needL, hpl, hl, QP, QE, QT⟩
  exact ⟨{ ram := fun η hη hη1 => (sr2lvkdamParts hL har I η hη hη1).kindRam m har
           cost := fun η hη hη1 => sr2lvkdam_parts_cost hL hset har hbd I η hη hη1
             (sr2lvkdam_frcost_done S L hL hset W hW hcap hdense η hη hη1) }⟩
end APSPResearch.Modular.SharedRows

end
end

section

set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true
@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Finset Light
section Inst
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
  (hF : Sr2StepFBound S) {W : Fin L.nb → Sr2VisWord}
  (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
  (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
  (hdense : ∀ j, (W j).proj = none)
end Inst
/-- **The math half** of the dense visible kind. -/
noncomputable def sr2lvkda_math (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (W : Fin L.nb → Sr2VisWord)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
    (hdense : ∀ j, (W j).proj = none) :
    Sr2lvkpMath S L (sr2lvkdMenu L W) (sr2lvkdFam S L W) where
  kη := sr2lvkdKeta L W
  tiles := sr2lvkphTl
  tiles_pos := sr2lvkph_pos
  famOK := by
    intro η hη hη1
    obtain ⟨Np, Cp, Kp, -, hCp, hpe⟩ :=
      sr2lvkd_pe_final_done S L hL hset hF W hW hcap hdense η hη hη1
    set c := ⌈(3 : ℚ) / η⌉₊
    refine ⟨max (max (2 ^ (sr2lvkdK L W * sr2lvkdM L W)) (2 ^ c)) (max Np 2),
      9 * sr2lvkdpC L W + 391 + 32 + Cp, sr2lvkdaK0 L W η Kp, ?_, ?_, ?_⟩
    · exact le_trans (by norm_num) (le_max_right _ _ |>.trans (le_max_right _ _))
    · have : 0 ≤ sr2lvkdpC L W := by unfold sr2lvkdpC; positivity
      positivity
    intro lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hpre
    have hN2 : 2 ≤ N := le_trans (le_max_right _ _ |>.trans (le_max_right _ _)) hN
    have hKM : 2 ^ (sr2lvkdK L W * sr2lvkdM L W) ≤ N :=
      le_trans (le_max_left _ _ |>.trans (le_max_left _ _)) hN
    have hc : 2 ^ c ≤ N := le_trans (le_max_right _ _ |>.trans (le_max_left _ _)) hN
    have hNp : Np ≤ N := le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) hN
    have hN1 : 1 ≤ N := by omega
    have hηn : (3 : ℚ) ≤ Nat.log2 N * η := by
      have h1 : c ≤ Nat.log2 N := (Nat.le_log2 (by omega)).2 hc
      have h2 : (3 : ℚ) / η ≤ c := Nat.le_ceil _
      have h3 : (c : ℚ) ≤ Nat.log2 N := by exact_mod_cast h1
      rw [div_le_iff₀ hη] at h2
      nlinarith
    have hceil : ∀ (x : ℝ) (k : ℕ), ⌈x⌉₊ ≤ k → x ≤ k := fun x k h =>
      (Nat.le_ceil x).trans (by exact_mod_cast h)
    have hpC : 0 ≤ sr2lvkdpC L W := by unfold sr2lvkdpC; positivity
    refine sr2lvkda_famOK hL hset hF hW hcap hdense hη hN2 hKM hηn hpre
      (C0 := 9 * sr2lvkdpC L W + 391 + 32 + Cp) (K0 := sr2lvkdaK0 L W η Kp) (by linarith)
      (by unfold sr2lvkdaK0; omega)
      (hceil _ _ (by unfold sr2lvkdaK0; omega)) (hceil _ _ (by unfold sr2lvkdaK0; omega))
      (hceil _ _ (by unfold sr2lvkdaK0; omega)) (hceil _ _ (by unfold sr2lvkdaK0; omega))
      (by unfold sr2lvkdaK0; omega) ?_
    intro φ hφ p hp α hα
    exact (hpe lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hNp hpre φ hφ p hp α
      hα).trans (sr2lvkph_pow_mono hN1 (by linarith) hCp (by unfold sr2lvkdaK0; omega) _)
  tile_at := fun η _ _ _ _ _ _ _ _ _ _ => sr2lvkph_at η _ _ _
/-- **Visible kind data, all words unprojected.** -/
theorem sr2lvkd_data_done : stub_pi% @sr2lvkd_data.stmt := by
  intro S L hL hset m har hF hlam hbd W hW hcap hdense
  exact sr2lvkp_data_of_parts har (sr2lvkdm_menu_ok L W)
    (sr2lvkda_math S L hL hset hF W hW hcap hdense)
    (sr2lvkd_ram_done S L hL hset har hlam hbd W hW hcap hdense).some
end APSPResearch.Modular.SharedRows

end
end

section

set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true
@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Light
/-- **The adapter data** (the placeholder `sr2lvkptf_adapter`, proved). -/
theorem sr2lvkptf_adapter_done : stub_pi% @sr2lvkptf_adapter.stmt := by
  intro S L hL hset hF W hW
  obtain ⟨adc, cE, kE, hS, hP⟩ := sr2lkrta_adapter_data
  refine ⟨adc,
    (fun g nb Wb numR numI numJ nP w capA capB => sr2lkrtaMTA g nb Wb numR numI numJ nP w capA capB),
    (fun g nb _Wb numR numI numJ nP w capA capB => sr2lkrtaMEB g nb numR numI numJ nP w capA capB),
    (fun g nb Wb numR _numI numJ nP _w _capA _capB => sr2lkrtaMScr g nb Wb numR numJ nP),
    cE, kE, fun η N es => sr2lvkptadTAu S L W η N es, hS, hP, ?_, ?_⟩
  · intro η hη hη1 N es φ numR numI numJ w nP capA capB hN hdom hR hI hJ hP' hCA hCB hW2 hSl
    exact sr2lvkptad_cost hL hset hW hη hη1 N es φ numR numI numJ w nP capA capB hN hdom hR hI hJ
      hP' hCA hW2 hSl
  · intro η hη hηm
    exact sr2lvkptad_shape hL hset hF hW hη hηm
end APSPResearch.Modular.SharedRows

end
end

section

set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true
@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Light
/-- **wTups run bundle.** -/
theorem sr2lvkpa_turun (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S)
    (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S) (W : Fin L.nb → Sr2VisWord)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
    (hproj : ∃ j, (W j).proj ≠ none) :
    ∃ (adc : ℚ → ℕ → List Stmt) (need : ℚ → List ℕ → Need)
      (T : ℚ → ℕ → List ℕ → ℕ) (c0 d0 N0 : ℚ → ℕ),
      (∀ η : ℚ, 0 < η → PolyNeedN (need η)) ∧
      (∀ η : ℚ, 0 < η → η ≤ sr2LSlack ^ 2 / 16 →
        Sr2lvkpaTuRun S L W η (adc η) (need η) (T η) (c0 η) (d0 η) (N0 η)) ∧
      Sr2lvkpaCost S L W T := by
  obtain ⟨adc, TA, EB, Scr, cE, kE, TAu, hS, hP, hTA, hshape⟩ :=
    sr2lvkptf_adapter_done hL hset hF W hW
  refine ⟨fun _ => adc, fun η => sr2lvkptfNeed L W η cE kE,
    fun η N es => sr2lvkpefT S L W η N es + TAu η N es + 30, fun _ => sr2lvkptfC0 L cE kE,
    fun η => sr2lvkptfD0 L W η kE, fun _ => 1, fun η _ => sr2lvkptf_need_poly L W η cE kE,
    fun η hη hηm => sr2lvkptf_run hL hW hη.le
      (hηm.trans (by sr2_slack)) hS hP (TAu η)
      (hTA η hη.le (hηm.trans (by sr2_slack))), ?_⟩
  have h1 : Sr2lvkpaCost S L W (fun η N es => sr2lvkpefT S L W η N es + 0 + 30) := by
    refine sr2lvkptf_cost_gen hL hset hF hW _ fun η hη hηm => ?_
    exact sr2lvkptf_T_shape hL hW hη hηm (fun _ _ _ => 0) 0 0 0
      (fun N es _ _ => Nat.zero_le _)
  have h3 := sr2lvkptf_cost_add h1 hshape
  have e : (fun (η : ℚ) (N : ℕ) (es : List ℕ) => sr2lvkpefT S L W η N es + TAu η N es + 30) =
      fun η N es => (sr2lvkpefT S L W η N es + 0 + 30) + TAu η N es := by
    funext η N es; omega
  rw [e]; exact h3
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
/-- **The projected wTups package.** -/
theorem sr2lvkpa_tu_done : stub_pi% @sr2lvkpa_tu.stmt := by
  intro S L hL hset m har hF hlam hbd W hW hcap hproj
  obtain ⟨adc, need, T, c0, d0, N0, hneed, hrun, hcost⟩ :=
    sr2lvkpa_turun S L hL hset har hF hlam hbd W hW hcap hproj
  exact sr2lvkpa_tu_of_run har adc need T c0 d0 N0 hneed hrun hcost
end APSPResearch.Modular.SharedRows

end
end

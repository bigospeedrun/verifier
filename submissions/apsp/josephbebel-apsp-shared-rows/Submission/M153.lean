module

public import Submission.M126
public import Submission.M131
public import Submission.M136
public import Submission.M138
public import Submission.M141
public import Submission.M145
public import Submission.M146
public import Submission.M151
public import Submission.M155
public import Submission.M156
public import Submission.M157
public import Submission.M158
public import Submission.M160
public meta import Submission.M3
public import Submission.M67
public import Submission.M72
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-!
# Nested RAM for the structured permutation family selected by the estimator

Both writers use the same permutation and the same proof of its structure.
Supply the edge package to the tuple writer so it can reuse the edge program.
-/

namespace APSPResearch.Modular.SharedRows

/-- The remaining tuple implementation required by the nested construction. -/
def Sr2lnkraTuHom : Prop :=
  ∀ {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
    (_hset : Sr2StepSetup S L) {m : ℕ} (_har : Sr2Arity S m) (_hF : Sr2StepFBound S)
    (_hlam : Sr2LamImpl S L m) (_hbd : Sr2DomBd S) (nc : ℕ) (_hnc : 0 < nc)
    (om : Sr2lnkxOm L nc) (_hom : Sr2lnkxOmOK L nc om)
    (_QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)),
    Nonempty (Sr2lnkraPkg S L nc (Sr2lnkraTuC S L hk hL nc om))

theorem sr2lnkr_ram_of_hom (tu : Sr2lnkraTuHom) (S : Sr2NodeSpec) (L : Sr2LaySpec)
    (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
    {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S) (hlam : Sr2LamImpl S L m)
    (hbd : Sr2DomBd S) (nc : ℕ) (hnc : 0 < nc) (om : Sr2lnkxOm L nc)
    (hom : Sr2lnkxOmOK L nc om) :
    Nonempty (Sr2lnkRam S L (sr2lnkpN L nc)
      (sr2lnkFamOf hk hL nc om (sr2lnkiLab hk hL nc om) (sr2lnkiEst hk hL nc S om) (sr2lnkhT S))
      (sr2lnkwKeta L) (sr2lnkEmax L)) := by
  obtain ⟨Pl, il, CL, KL, needL, hpl, hl⟩ := sr2lvkdk_lam hlam
  obtain ⟨QP⟩ := sr2lnkra_pe_done S L hk hL hset har hF hlam hbd nc hnc om
  obtain ⟨QF⟩ := sr2lnkra_fr_done S L hk hL hset har hF hlam hbd nc hnc om
  obtain ⟨QE⟩ := sr2lnkra_ed_done_of S L hk hL hset har hF hlam hbd nc hnc om hom
  obtain ⟨QT⟩ := tu hk hL hset har hF hlam hbd nc hnc om hom QE
  let I : Sr2lnkraIn S L hk hL nc om m := ⟨Pl, il, CL, KL, needL, hpl, hl, QP, QF, QE, QT⟩
  exact ⟨{ ram := fun η hη hηm => (sr2lnkraParts har I η hη hηm).kindRam m har
           cost := fun η hη hηm => sr2lnkra_parts_cost hset har hbd I η hη hηm }⟩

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
# Nested kind RAM, wTups package: the instance theorem of `Sr2lnkrtTuSzTightD` (`ModSr2LayNestedKindRamTuAsSZ9e`)

Prefix `sr2lnkrtTuAsSZI`. Agent SZ9.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The common constant of the remaining counts. -/
noncomputable def sr2lnkrtTuAsSZIM (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℕ :=
  sr2lnkrtTuAsSZHM L nc η + ⌈sr2lnkwCg (sr2lnkwPr L) nc η⌉₊ +
    sr2lnkreWn3 L nc * (2 * sr2lnkvKt L η * (L.nb * (L.nb * sr2lnkB L))) + L.nb + 1

section Inst

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (hset : Sr2StepSetup S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (hnc : 0 < nc) {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lnkEmax L) {N : ℕ}
  (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
  {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  {csr : SrListCsr inst μ} {lim : Light.Limits} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}
  (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE)
  (rd : Sr2lcRd numI w)
  (φ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es) →
    Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es))
  (hom : Sr2lnkxOmOK L nc om)

include hk hL hset om hnc hη hηm hN hpre hom

set_option maxHeartbeats 16000000 in
/-- **The remaining counts fit** (`Sr2lnkrtTuSzTightD`). -/
theorem sr2lnkrtTuAsSZI_tightD {z : Sr2lnkrtTuSz}
    (hzI : z.nI = sr2lnktNI (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es))
    (hzJ : z.totJ = sr2lnkrtTuXpV (sr2lnkiLab hk hL nc om η N es inst π rd φ).cJ (fun _ => 1)
      (sr2lnkiLab hk hL nc om η N es inst π rd φ).nT)
    (hzT : z.nT = (sr2lnkiLab hk hL nc om η N es inst π rd φ).nT)
    (hzW : z.nW ≤ 3 * (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) :
    Sr2lnkrtTuSzTightD N (sr2lnkraE S L η N es) (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ) ^ 7) z numR numJ numI
      (sr2lcEdges inst (fun j => Fin.castLE (le_max_left _ _) (π j))
        (sr2lnkdFrame L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es (numR := numR) π φ)).card
      (csr.eOff numR) (csr.lOff (numR * numJ))
      ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) * numR)
      ((sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es)) L.nb
      (sr2lnkrtTuFiIB (sr2lnkiLab hk hL nc om η N es inst π rd φ)
        (sr2lnkiLab hk hL nc om η N es inst π rd φ).nT) inst.capA := by
  have hdom := hpre.dom
  have hη0 : 0 ≤ η := hη.le
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  have hcap := sr2lnkp_caps hk hL nc
  obtain ⟨parent, tt, htt, hinv⟩ := hset _ hdom
  have hC := sr2lnkrtTuAsSZH_tightC hk hL hset nc om hnc hη hηm hN hpre rd φ hom hzI hzJ
  obtain ⟨hnT1, hJ1⟩ := sr2lnkrtTuAsSZI_nat hk hL nc om hnc hη0 hN hpre rd φ hom
  set M := sr2lnkrtTuAsSZIM L nc η with hMdef
  have hM : 1 ≤ M := by unfold sr2lnkrtTuAsSZIM at hMdef; omega
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) ≤ M := by linarith
  have hHM : sr2lnkrtTuAsSZHM L nc η ≤ M := by unfold sr2lnkrtTuAsSZIM at hMdef; omega
  have hcM : ∀ c : ℝ, ∀ n : ℕ, c ≤ n → n ≤ M → c ≤ M := fun c n h1 h2 => h1.trans (by exact_mod_cast h2)
  have hHM' : ∀ c : ℝ, ∀ n : ℕ, c ≤ n → n ≤ sr2lnkrtTuAsSZHM L nc η → c ≤ M :=
    fun c n h1 h2 => hcM c n h1 (h2.trans hHM)
  have hCk : sr2lnkwCk L nc η ≤ M := hHM' _ _ (Nat.le_ceil _) (by unfold sr2lnkrtTuAsSZHM; omega)
  have hCh : sr2lnkwCg (sr2lnktsHc L) nc η ≤ M := hHM' _ _ (Nat.le_ceil _) (by unfold sr2lnkrtTuAsSZHM; omega)
  have hCo : sr2lnkwCg (sr2lnkrtTuAsSZGOr L) nc η ≤ M :=
    hHM' _ _ (Nat.le_ceil _) (by unfold sr2lnkrtTuAsSZHM; omega)
  have hCp : sr2lnkwCg (sr2lnkwPr L) nc η ≤ M :=
    hcM _ _ (Nat.le_ceil _) (by unfold sr2lnkrtTuAsSZIM at hMdef; omega)
  have aT := sr2lnkrtTuAsSZH_ofle hN1 (sr2lnkw_nTag_bound hk hL hcap hnc hη0 hN om hdom) hCk hM0
  have aI := sr2lnkrtTuAsSZH_ofle hN1 (sr2lnkrtTuAsSZG_nInd_bound hk hL hcap hnc hη0 hN om hdom) hCh hM0
  have aOM := sr2lnkrtTuAsSZH_ofle hN1 (sr2lnkrtTuAsSZG_OM_bound hk hL hnc hη0 hN hdom) hCo hM0
  have aPA := sr2lnkrtTuAsSZH_ofle hN1 (sr2lnkw_PA_bound hk hL hcap hnc hη0 hN om hdom) hCp hM0
  obtain ⟨-, -, -, -, -, -, hS0, hSz⟩ := hpre.pool
  have hs0 : (0 : ℚ) ≤ S.w (es.map (srExchRate N)) - (S.st (es.map (srExchRate N))).G + η := by
    have := hinv.G_lt; linarith
  have aSL : SZB N SLOTS M 0 (S.w (es.map (srExchRate N)) - (S.st (es.map (srExchRate N))).G + η) := by
    refine sr2lnkrtTuAsSZH_ofle hN1 (C := 1) ?_ hMr hM0
    unfold sr2lcPow
    simp only [pow_zero, one_mul, mul_one]
    exact (by exact_mod_cast hSz : (SLOTS : ℝ) ≤ (srExpSizeExact N _ : ℝ)).trans
      (srExpSizeExact_le_rpow hN1 hs0)
  -- instance sizes
  have hσ0 := sr2LSlack_pos
  have hR0 : (0 : ℚ) ≤ (S.st (es.map (srExchRate N))).R + η := by
    have := hinv.RG; have := hinv.G_lt; have := hinv.w_lt; linarith
  have hB0 : (0 : ℚ) ≤ (S.st (es.map (srExchRate N))).B + η := by have := hinv.B_gt; linarith
  have hA0 : (0 : ℚ) ≤ (S.st (es.map (srExchRate N))).A + η := by have := hinv.A_gt; linarith
  have hI0 : (0 : ℚ) ≤ (S.st (es.map (srExchRate N))).A - (S.st (es.map (srExchRate N))).X + η := by
    have := hinv.A_gt; have := hinv.X_le; have := hinv.w_lt; linarith
  have hJ0 : (0 : ℚ) ≤ (S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η := by
    have := hinv.B_gt; have := hinv.G_lt; have := hinv.w_lt; linarith
  have inst1 : ∀ {x : ℕ} {e : ℚ}, 0 ≤ e → x ≤ srExpSizeExact N e → SZB N x M 0 e := fun {x e} he hx => by
    refine sr2lnkrtTuAsSZH_ofle hN1 (C := 1) ?_ hMr hM0
    unfold sr2lcPow
    simp only [pow_zero, one_mul, mul_one]
    exact (Nat.cast_le.2 hx).trans (srExpSizeExact_le_rpow hN1 he)
  have aNR := inst1 hR0 hpre.size.1
  have aNI := inst1 hI0 hpre.size.2.1
  have aNJ := inst1 hJ0 hpre.size.2.2.1
  have aCA := inst1 hA0 hpre.size.2.2.2.1
  have aCB := inst1 hB0 hpre.size.2.2.2.2
  -- the polylog atoms
  have hKc := sr2lnkrpa_Kc hk hL nc om hnc hη0 hN hpre
  have hnBle := sr2lnkre_nBlk_le hk hL nc om η N es hKc
  have htl := sr2lnkrpa_t hk hL nc om hnc hη0 hN hpre
  set nB := (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es) with hnB
  have hnB1 : nB ≤ (sr2lnkvKt L η * (Nat.log2 N + 1)) * (L.nb * (L.nb * sr2lnkB L)) :=
    hnBle.trans (Nat.mul_le_mul_right _ htl)
  have hpos1 := sr2lnkre_npos_le hk hL nc om η N es
  have hl2 := sr2lcPh_log2_le hN1
  have hlogN : (0 : ℝ) ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  have hX0 : (0 : ℝ) ≤ (sr2lnkvKt L η : ℝ) * ((L.nb : ℝ) * ((L.nb : ℝ) * (sr2lnkB L : ℝ))) := by positivity
  have anB : SZB N nB M 1 0 := by
    refine sr2lnkrtTuAsSZH_ofle hN1 (C := ((2 * sr2lnkvKt L η * (L.nb * (L.nb * sr2lnkB L)) : ℕ) : ℝ)) ?_ ?_ hM0
    · unfold sr2lcPow
      have h2 : (nB : ℝ) ≤ ((sr2lnkvKt L η * (Nat.log2 N + 1)) * (L.nb * (L.nb * sr2lnkB L)) : ℕ) := by
        exact_mod_cast hnB1
      push_cast at h2 ⊢
      simp only [Rat.cast_zero, Real.rpow_zero, mul_one, pow_one]
      nlinarith
    · have hW1 : 1 ≤ sr2lnkreWn3 L nc := by unfold sr2lnkreWn3; omega
      have h1 : 2 * sr2lnkvKt L η * (L.nb * (L.nb * sr2lnkB L)) ≤
          sr2lnkreWn3 L nc * (2 * sr2lnkvKt L η * (L.nb * (L.nb * sr2lnkB L))) := Nat.le_mul_of_pos_left _ hW1
      have h2 : sr2lnkreWn3 L nc * (2 * sr2lnkvKt L η * (L.nb * (L.nb * sr2lnkB L))) ≤ M := by
        rw [hMdef]; unfold sr2lnkrtTuAsSZIM; omega
      exact_mod_cast h1.trans h2
  have aPos : SZB N ((sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es)) M 1 0 := by
    refine sr2lnkrtTuAsSZH_ofle hN1 (C := ((sr2lnkreWn3 L nc * (2 * sr2lnkvKt L η * (L.nb * (L.nb * sr2lnkB L))) : ℕ) : ℝ)) ?_ ?_ hM0
    · unfold sr2lcPow
      have h2 : ((sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es) : ℝ) ≤
          ((sr2lnkreWn3 L nc * ((sr2lnkvKt L η * (Nat.log2 N + 1)) * (L.nb * (L.nb * sr2lnkB L))) : ℕ) : ℝ) := by
        exact_mod_cast hpos1.trans (Nat.mul_le_mul_left _ hnB1)
      push_cast at h2 ⊢
      simp only [Rat.cast_zero, Real.rpow_zero, mul_one, pow_one]
      have hW : (0 : ℝ) ≤ (sr2lnkreWn3 L nc : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg hW hX0]
    · exact_mod_cast (by unfold sr2lnkrtTuAsSZIM at hMdef; omega :
        sr2lnkreWn3 L nc * (2 * sr2lnkvKt L η * (L.nb * (L.nb * sr2lnkB L))) ≤ M)
  -- exponent arithmetic (as SZ8f)
  obtain ⟨hKk, hηδ, hKv⟩ := sr2lnkrtTuAsSZ_eta_small hk hL hη hηm
  have hSlt := sr2lnkrtTuAsSZG_mix_S_lt hk hL hnc hdom
  have hmixO := sr2lnkrtTuAsSZG_mixO hL hdom
  have hhc := fun j => sr2lnkts_h_cnt hk hL nc j
  have hrates := sr2lnkrtTuAsSZG_rates hk hL hnc
  have hm0 : 0 ≤ L.mix (es.map (srExchRate N)) (sr2lnktsHc L) :=
    sr2lnkrtTuAsSZH_mix_nonneg hL hdom fun j => (hhc j).1
  have hmk : L.mix (es.map (srExchRate N)) (sr2lnktsHc L) ≤ L.k (es.map (srExchRate N)) :=
    sr2lnkrtTuAsSZH_mix_mono hL hdom (c' := fun j => sr2stBlockK (L.blk j)) fun j => (hhc j).2.1
  have hKgI : sr2lnkwKg (sr2lnktsHc L) ≤ sr2lnkwKk L :=
    sr2lnkrtTuAsSZG_Kg_le (sr2lnktsHc L) (fun j => sr2stBlockK (L.blk j)) (fun j => (hhc j).1)
      (fun j => (hhc j).2.1) (sr2lnksDel_pos hk hL).le
  have hKgO := sr2lnkrtTuAsSZG_Kg_O_le hk hL hnc
  have hσ1 : sr2LSlack ≤ 1 / 100 := by sr2_slack
  have hq : ∀ K : ℕ, 0 ≤ (K : ℚ) * η := fun K => mul_nonneg (Nat.cast_nonneg _) hη0
  have hmulle : ∀ K K' : ℕ, K ≤ K' → (K : ℚ) * η ≤ (K' : ℚ) * η := fun K K' h =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) hη0
  have key := sr2lnkrtTuAsSZI_arith (S.st (es.map (srExchRate N))).A (S.st (es.map (srExchRate N))).B
    (S.st (es.map (srExchRate N))).R (S.st (es.map (srExchRate N))).G (S.st (es.map (srExchRate N))).X
    (S.d (es.map (srExchRate N))) (S.w (es.map (srExchRate N))) (L.k (es.map (srExchRate N)))
    (L.mix (es.map (srExchRate N)) (sr2lnktsHc L)) tt η sr2LSlack ((sr2lnkzKq L : ℚ) * η)
    ((sr2lnkwKk L : ℚ) * η) ((sr2lnkwKg (sr2lnkwPr L) : ℚ) * η) ((sr2lnkwKr L : ℚ) * η)
    ((sr2lnkwKg (sr2lnktsHc L) : ℚ) * η) ((sr2lnkwKg (sr2lnkrtTuAsSZGOr L) : ℚ) * η) hσ0 hσ1 hinv.dk hinv.k_pos
    hinv.d_pos hinv.w_lt hinv.A_gt hinv.B_gt hinv.RG htt hinv.G_nonneg hinv.G_lt hinv.X_nonneg hinv.X_le
    (by have := hinv.RXG; linarith) hη (hq _) (hq _) (hq _) (hq _) (hq _) (hq _)
    hKk (by have := hmulle _ _ hKgI; linarith) (hmulle _ _ hKgO) hm0 hmk
  have hE : sr2lnkraE S L η N es = (S.st (es.map (srExchRate N))).R + (S.st (es.map (srExchRate N))).A +
      (S.st (es.map (srExchRate N))).B - S.d (es.map (srExchRate N)) +
      (((sr2lnkzKq L : ℚ) * η) + ((sr2lnkwKk L : ℚ) * η) + ((sr2lnkwKg (sr2lnkwPr L) : ℚ) * η) + 9 * η +
        ((sr2lnkwKr L : ℚ) * η)) := by
    unfold sr2lnkraE sr2lnkwKeta
    push_cast
    simp only [sr2fsF]
    ring
  obtain ⟨e0, e1a, e1b, e2a, e2b, e4, e5, e6, e7, e8, e9, e10, e11, e12, ha0, hr0, hb0, hnj0, hni0, hpa0⟩ := key
  -- nat facts
  have hEdge : (sr2lcEdges inst (fun j => Fin.castLE (le_max_left _ _) (π j))
        (sr2lnkdFrame L (sr2lnkpN L nc) nc hcap om η N es (numR := numR) π φ)).card ≤
      (sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om).nTag (sr2lnksT L nc η N es) *
        (numR * inst.capB) := by
    have hkey := sr2lnkw_keycls L hcap η N es om (numR := numR) π φ
    exact (sr2lnkti_edges_card inst _ _).trans (sr2lnkw_edges_le inst _ _ _ hkey)
  have hEr : csr.eOff numR ≤ numR * inst.capA := csr.eOff_le numR le_rfl
  have hLv : csr.lOff (numR * numJ) ≤ numR * inst.capB := sr2cpd_lOff_le_capB csr hpre.room.lrange
  have hGb : L.nb ≤ M := by unfold sr2lnkrtTuAsSZIM at hMdef; omega
  have hU : ((sr2lnkrtTuFiIB (sr2lnkiLab hk hL nc om η N es inst π rd φ)
        (sr2lnkiLab hk hL nc om η N es inst π rd φ).nT : ℕ) : ℝ) ≤
      sr2lcPow (24 * (M : ℝ) ^ 6) 0 N (sr2lnkraE S L η N es - (S.st (es.map (srExchRate N))).A - η) := by
    refine hC.eRec.trans (sr2lnkrtTuAsSZI_pow_mono hN1 ?_ 0 _)
    have : (sr2lnkrtTuAsSZHM L nc η : ℝ) ≤ M := by exact_mod_cast hHM
    have h1 : (1 : ℝ) ≤ sr2lnkrtTuAsSZHM L nc η := by
      have : 1 ≤ sr2lnkrtTuAsSZHM L nc η := by unfold sr2lnkrtTuAsSZHM; omega
      exact_mod_cast this
    have := pow_le_pow_left₀ (by linarith) this 6
    linarith
  refine sr2lnkrtTuAsSZI_tightD_of_atoms hN1 hM aT aI aSL aNR aCB aCA aNI aNJ aPA aOM anB (z := z)
    aPos hGb (by rw [hzT, hzJ]; exact hnT1) (by rw [hzJ]; exact hJ1) hzW hEdge hEr hLv le_rfl le_rfl le_rfl le_rfl
    hU le_rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (rw [hE]; linarith [hmixO]) | (rw [hE]; nlinarith [hmixO])
    | linarith [hq (sr2lnkwKk L), hq (sr2lnkwKg (sr2lnkwPr L)), hq (sr2lnkzKq L), hq (sr2lnkwKr L),
        hq (sr2lnkwKg (sr2lnktsHc L)), hq (sr2lnkwKg (sr2lnkrtTuAsSZGOr L)), hinv.k_pos, hinv.dk, hinv.w_lt]

end Inst

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: the whole count bundle (`ModSr2LayNestedKindRamTuAsSZ9f`)

Prefix `sr2lnkrtTuAsSZI`. Agent SZ9. `Sr2lnkrtTuSzTightAll`: the four size structures in one `Prop`, and its instance theorem
`sr2lnkrtTuAsSZI_all`.
-/

namespace APSPResearch.Modular.SharedRows

/-- **All counts of the package time, one structure.** Each part has its own constant (`24 M^6` resp. `24 M^7`). -/
structure Sr2lnkrtTuSzTightAll (N : ℕ) (E Ee : ℚ) (z : Sr2lnkrtTuSz) (C1 C3 C4 : ℝ)
    (nU nSE nSL numR numJ numI nEd nEr nLv nCls nPos nGb nUb capA : ℕ) (eRec : ℕ) : Prop where
  /-- SZ1: `totW * nI`, `totW * nW`, `totN * nW`, `totJ`, `nInv`, `nMK`. -/
  tight : Sr2lnkrtTuSzTight N E C1 z.totW z.totN z.totJ z.nI z.nW z.nInv z.nMK
  /-- SZ6: `nU`, `nSE`, `nSL`. -/
  tightB : Sr2lnkrtTuSzTightB N E C1 nU nSE nSL
  /-- SZ8: `nI * totJ`, `nE * nLm`, E records. -/
  tightC : Sr2lnkrtTuSzTightC N E Ee C3 z nEd eRec
  /-- SZ9: `nT`, `numI * totJ`, `numI * nT`, edge/sig positions, class/table sizes, `mE`. -/
  tightD : Sr2lnkrtTuSzTightD N E C4 z numR numJ numI nEd nEr nLv nCls nPos nGb nUb capA

section Inst

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (hset : Sr2StepSetup S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (hnc : 0 < nc) {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lnkEmax L) {N : ℕ}
  (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
  {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  {csr : SrListCsr inst μ} {lim : Light.Limits} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}
  (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE)
  (rd : Sr2lcRd numI w)
  (φ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es) →
    Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es))
  (hom : Sr2lnkxOmOK L nc om)
  {cn : ℕ → ℕ} {nE nB nI nF nPv nTg : ℕ}

include hk hL hset om hnc hη hηm hN hpre hom

set_option maxHeartbeats 16000000 in
/-- **The whole bundle at the instance.** `z = sr2lnkrtTuAsPSz lab cn nE nB nI nF numJ nP nPv nTg`; hypotheses as SZ1h. -/
theorem sr2lnkrtTuAsSZI_all
    (hcn : ∀ τ, cn τ ≤ 2 ^ (sr2lnktNS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
      ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
      (sr2lnkreY hk hL nc om η N es φ)
      (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
        ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
        (sr2lnkreY hk hL nc om η N es φ) inst
        (fun j => (Fin.castLE (le_max_left _ _) (π j) :
          Fin (sr2lnkdNPv L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es nP)))
        (sr2lnkdFrame L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es (numR := numR) π φ)
        τ).1
      (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
        ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
        (sr2lnkreY hk hL nc om η N es φ) inst
        (fun j => (Fin.castLE (le_max_left _ _) (π j) :
          Fin (sr2lnkdNPv L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es nP)))
        (sr2lnkdFrame L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es (numR := numR) π φ)
        τ).2.1
      (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
        ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
        (sr2lnkreY hk hL nc om η N es φ) inst
        (fun j => (Fin.castLE (le_max_left _ _) (π j) :
          Fin (sr2lnkdNPv L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es nP)))
        (sr2lnkdFrame L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es (numR := numR) π φ)
        τ).2.2.1).card)
    (hnB : nB = (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es))
    (hnF : nF = (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es))
    (hnI : nI = sr2lnktNI (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es))
    (hnPv : nPv = max nP ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es))) :
    let lab := sr2lnkiLab hk hL nc om η N es inst π rd φ
    let z := sr2lnkrtTuAsPSz lab cn nE nB nI nF numJ nP nPv nTg
    Sr2lnkrtTuSzTightAll N (sr2lnkraE S L η N es)
      (sr2lnkraE S L η N es - (S.st (es.map (srExchRate N))).A - η) z
      (24 * (sr2lnkrtTuAsSZM L nc η : ℝ) ^ 6) (24 * (sr2lnkrtTuAsSZHM L nc η : ℝ) ^ 6)
      (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ) ^ 7)
      (sr2lnkrtTuFiIB lab lab.nT) (sr2lnkrtTuFeRB lab lab.nT) (sr2lnkrtTuFeSB lab lab.nT)
      numR numJ numI
      (sr2lcEdges inst (fun j => Fin.castLE (le_max_left _ _) (π j))
        (sr2lnkdFrame L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es (numR := numR) π φ)).card
      (csr.eOff numR) (csr.lOff (numR * numJ))
      ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) * numR)
      ((sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es)) L.nb
      (sr2lnkrtTuFiIB lab lab.nT) inst.capA (sr2lnkrtTuFiIB lab lab.nT) := by
  intro lab z
  have hzI : z.nI = sr2lnktNI (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) := hnI
  have hzJ : z.totJ = sr2lnkrtTuXpV lab.cJ (fun _ => 1) lab.nT := rfl
  have hzW : z.nW ≤ 3 * (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es) := by
    show 3 * nB ≤ _
    rw [hnB]
  exact ⟨sr2lnkrtTuAsSZ_tight hk hL hset nc om hnc hη hηm hN hpre rd φ hcn hnB hnF hnI hnPv,
    sr2lnkrtTuAsSZF_tightB_inst hk hL hset nc om hnc hη hηm hN hpre rd φ,
    sr2lnkrtTuAsSZH_tightC hk hL hset nc om hnc hη hηm hN hpre rd φ hom hzI hzJ,
    sr2lnkrtTuAsSZI_tightD hk hL hset nc om hnc hη hηm hN hpre rd φ hom hzI hzJ rfl hzW⟩

end Inst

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
# TP5a: the numeric fields `hZ`, `hQ` of the wTups package (`ModSr2LayNestedKindRamTuAsTP5a`)

Prefix `sr2lnkrtTuAsTP5`. Agent TP5, 2026-12-24.

## Statements (all proved here unless marked)
* `sr2lnkrtTuAsTP5_cnt` : `0<=C, 1<=N, 0<=E, K<=1, c<=9, (n:R) <= sr2lcPow C K N E -> c*n+1 <= Zc C N E * Y1 N`.
* `sr2lnkrtTuAsTP5_Zc_le` : `(Zc+1 : R) <= (9C+102) * N^E`;  `_Zc_ge : 100 <= Zc`.
* `sr2lnkrtTuAsTP5_Qmul` : `Q0 <= cq (log N+1)^K -> Y1 * Q0 <= 2 cq (log N+1)^(K+1)`.
* `sr2lnkrtTuAsTP5_Q0poly` : `Ysz <= csz (log N+1)^k -> Q0 Ysz <= 400000 (csz+2)^3 (log N+1)^(3k)`, `Q0 Y := 400000 (Y+2)^3`.
* `sr2lnkrtTuAsTP5_env` : with `B <= Y`, every TT1a/TT1b/TW2b envelope inequality holds for `Q := Q0 Y` given the polylog times `<= Y`
  (`D.t* <= Y`, `ENB7Tw <= 60000 (Y+1)^3`, `ENB12Td <= 70000 (Y+1)^3`, `SgMT2 <= Y`, `qe <= Y`).
* `sr2lnkrtTuAsTP5_logZ` : `E <= Eb -> Nat.log 2 (Zc * Y1) + 1 <= Cn + Eb (log2 N + 1) + log2 N + 3` (for TP1b's `Nat.log 2 Z + 1 <= Q`).
* `sr2lnkrtTuAsTP5_Q` : the combination (see the statement below).
-/

namespace APSPResearch.Modular.SharedRows

/-- `Y1 N >= log N + 1`, `<= 2 (log N + 1)`. -/
def sr2lnkrtTuAsTP5Y (N : ℕ) : ℕ := Nat.log2 N + 2

/-- The count envelope (pure `N^E`). -/
noncomputable def sr2lnkrtTuAsTP5Zc (C : ℝ) (N : ℕ) (E : ℚ) : ℕ := ⌈(9 * C + 100) * (N : ℝ) ^ ((E : ℚ) : ℝ)⌉₊

/-- The uniform polylog envelope from a size bound `Y`. -/
def sr2lnkrtTuAsTP5Q0 (Y : ℕ) : ℕ := 400000 * (Y + 2) ^ 3

theorem sr2lnkrtTuAsTP5_logY {N : ℕ} (hN : 1 ≤ N) :
    Real.log N + 1 ≤ (sr2lnkrtTuAsTP5Y N : ℝ) ∧ (sr2lnkrtTuAsTP5Y N : ℝ) ≤ 2 * (Real.log N + 1) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h4 := Real.log_two_lt_d9
  have h6 := Real.log_two_gt_d9
  have hL : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  unfold sr2lnkrtTuAsTP5Y
  rw [Nat.log2_eq_log_two]
  constructor
  · have h1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have h2 : (N : ℝ) < 2 ^ (Nat.log 2 N + 1) := by exact_mod_cast h1
    have h3 := Real.log_lt_log hN0 h2
    rw [Real.log_pow] at h3
    push_cast at h3 ⊢
    have h5 : (0 : ℝ) ≤ (Nat.log 2 N : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have h1 : 2 ^ (Nat.log 2 N) ≤ N := Nat.pow_log_le_self 2 (by omega)
    have h2 : ((2 : ℝ)) ^ (Nat.log 2 N) ≤ (N : ℝ) := by exact_mod_cast h1
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    push_cast at h3 ⊢
    have h5 : (0 : ℝ) ≤ (Nat.log 2 N : ℝ) := Nat.cast_nonneg _
    nlinarith

theorem sr2lnkrtTuAsTP5_cnt {C : ℝ} {K c n N : ℕ} {E : ℚ} (hC : 0 ≤ C) (hN : 1 ≤ N) (hE : 0 ≤ E)
    (hK : K ≤ 1) (hc : c ≤ 9) (h : (n : ℝ) ≤ sr2lcPow C K N E) :
    c * n + 1 ≤ sr2lnkrtTuAsTP5Zc C N E * sr2lnkrtTuAsTP5Y N := by
  have hp : (1 : ℝ) ≤ (N : ℝ) ^ ((E : ℚ) : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by exact_mod_cast hE)
  have hL : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hY := (sr2lnkrtTuAsTP5_logY hN).1
  have hZ : (9 * C + 100) * (N : ℝ) ^ ((E : ℚ) : ℝ) ≤ (sr2lnkrtTuAsTP5Zc C N E : ℝ) := Nat.le_ceil _
  unfold sr2lcPow at h
  generalize (N : ℝ) ^ ((E : ℚ) : ℝ) = p at hp h hZ
  have hK' : (Real.log N + 1) ^ K ≤ Real.log N + 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hK with rfl | rfl
    · simp; linarith
    · simp
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hcr : (c : ℝ) ≤ 9 := by exact_mod_cast hc
  have h2 : C * (Real.log N + 1) ^ K * p ≤ C * (Real.log N + 1) * p := by gcongr
  have h3 : (c : ℝ) * n ≤ 9 * (C * (Real.log N + 1) * p) := by nlinarith
  have hq : 1 ≤ p * (Real.log N + 1) := by nlinarith
  have e : (9 * C + 100) * p * (Real.log N + 1) = 9 * (C * (Real.log N + 1) * p) + 100 * (p * (Real.log N + 1)) := by ring
  have h4 : (9 * C + 100) * p * (Real.log N + 1) ≤ (sr2lnkrtTuAsTP5Zc C N E : ℝ) * (sr2lnkrtTuAsTP5Y N : ℝ) :=
    mul_le_mul hZ hY (by linarith) (Nat.cast_nonneg _)
  have : ((c * n + 1 : ℕ) : ℝ) ≤ ((sr2lnkrtTuAsTP5Zc C N E * sr2lnkrtTuAsTP5Y N : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast this

theorem sr2lnkrtTuAsTP5_Zc_le {C : ℝ} {N : ℕ} {E : ℚ} (hC : 0 ≤ C) (hN : 1 ≤ N) (hE : 0 ≤ E) :
    ((sr2lnkrtTuAsTP5Zc C N E + 1 : ℕ) : ℝ) ≤ (9 * C + 102) * (N : ℝ) ^ ((E : ℚ) : ℝ) := by
  have hp : (1 : ℝ) ≤ (N : ℝ) ^ ((E : ℚ) : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by exact_mod_cast hE)
  have h := Nat.ceil_lt_add_one (a := (9 * C + 100) * (N : ℝ) ^ ((E : ℚ) : ℝ)) (by positivity)
  unfold sr2lnkrtTuAsTP5Zc
  push_cast
  generalize (N : ℝ) ^ ((E : ℚ) : ℝ) = p at hp h ⊢
  nlinarith

theorem sr2lnkrtTuAsTP5_Zc_ge {C : ℝ} {N : ℕ} {E : ℚ} (hC : 0 ≤ C) (hN : 1 ≤ N) (hE : 0 ≤ E) :
    100 ≤ sr2lnkrtTuAsTP5Zc C N E := by
  have hp : (1 : ℝ) ≤ (N : ℝ) ^ ((E : ℚ) : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by exact_mod_cast hE)
  have h : (9 * C + 100) * (N : ℝ) ^ ((E : ℚ) : ℝ) ≤ (sr2lnkrtTuAsTP5Zc C N E : ℝ) := Nat.le_ceil _
  have : (100 : ℝ) ≤ (sr2lnkrtTuAsTP5Zc C N E : ℝ) := by
    generalize (N : ℝ) ^ ((E : ℚ) : ℝ) = p at hp h
    nlinarith
  exact_mod_cast this

theorem sr2lnkrtTuAsTP5_big_ge {C : ℝ} {N : ℕ} {E : ℚ} (hC : 0 ≤ C) (hN : 1 ≤ N) (hE : 0 ≤ E) :
    200 ≤ sr2lnkrtTuAsTP5Zc C N E * sr2lnkrtTuAsTP5Y N := by
  have h1 := sr2lnkrtTuAsTP5_Zc_ge hC hN hE
  have h2 : 2 ≤ sr2lnkrtTuAsTP5Y N := by unfold sr2lnkrtTuAsTP5Y; omega
  nlinarith

theorem sr2lnkrtTuAsTP5_Qmul {Q0 N K : ℕ} {cq : ℝ} (hN : 1 ≤ N) (_hcq : 0 ≤ cq)
    (h : (Q0 : ℝ) ≤ cq * (Real.log N + 1) ^ K) :
    ((sr2lnkrtTuAsTP5Y N * Q0 : ℕ) : ℝ) ≤ (2 * cq) * (Real.log N + 1) ^ (K + 1) := by
  have hY := (sr2lnkrtTuAsTP5_logY hN).2
  have hL : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  push_cast
  calc (sr2lnkrtTuAsTP5Y N : ℝ) * Q0 ≤ (2 * (Real.log N + 1)) * (cq * (Real.log N + 1) ^ K) :=
        mul_le_mul hY h (Nat.cast_nonneg _) (by linarith)
    _ = _ := by ring

theorem sr2lnkrtTuAsTP5_Q0poly {Ysz N k : ℕ} {csz : ℝ} (hN : 1 ≤ N) (_hc : 0 ≤ csz)
    (h : (Ysz : ℝ) ≤ csz * (Real.log N + 1) ^ k) :
    ((sr2lnkrtTuAsTP5Q0 Ysz : ℕ) : ℝ) ≤ (400000 * (csz + 2) ^ 3) * (Real.log N + 1) ^ (3 * k) := by
  have hL : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hu : (1 : ℝ) ≤ (Real.log N + 1) ^ k := one_le_pow₀ (by linarith)
  unfold sr2lnkrtTuAsTP5Q0
  push_cast
  have h1 : (Ysz : ℝ) + 2 ≤ (csz + 2) * (Real.log N + 1) ^ k := by nlinarith
  have h0 : (0 : ℝ) ≤ (Ysz : ℝ) + 2 := by positivity
  have h2 : ((Ysz : ℝ) + 2) ^ 3 ≤ ((csz + 2) * (Real.log N + 1) ^ k) ^ 3 := by gcongr
  calc 400000 * ((Ysz : ℝ) + 2) ^ 3 ≤ 400000 * (((csz + 2) * (Real.log N + 1) ^ k) ^ 3) := by gcongr
    _ = _ := by rw [mul_pow, ← pow_mul, mul_comm k 3]; ring



theorem sr2lnkrtTuAsTP5_logZ {C : ℝ} {N Eb Cn : ℕ} {E : ℚ} (hC : 0 ≤ C) (hN : 1 ≤ N) (hE : 0 ≤ E) (hEb : E ≤ Eb)
    (hCn : 9 * C + 102 ≤ Cn) :
    Nat.log 2 (sr2lnkrtTuAsTP5Zc C N E * sr2lnkrtTuAsTP5Y N) + 1 ≤ Cn + Eb * (Nat.log2 N + 1) + Nat.log2 N + 3 := by
  have hp : (N : ℝ) ^ ((E : ℚ) : ℝ) ≤ (N : ℝ) ^ ((Eb : ℚ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by exact_mod_cast hEb)
  have hp1 : (1 : ℝ) ≤ (N : ℝ) ^ ((E : ℚ) : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by exact_mod_cast hE)
  have hpe : (N : ℝ) ^ ((Eb : ℚ) : ℝ) = ((N ^ Eb : ℕ) : ℝ) := by
    rw [show (((Eb : ℕ) : ℚ) : ℝ) = ((Eb : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]; push_cast; rfl
  have hZ := sr2lnkrtTuAsTP5_Zc_le hC hN hE
  have h1 : sr2lnkrtTuAsTP5Zc C N E ≤ Cn * N ^ Eb := by
    have : ((sr2lnkrtTuAsTP5Zc C N E : ℕ) : ℝ) ≤ ((Cn * N ^ Eb : ℕ) : ℝ) := by
      push_cast at hpe hZ hp ⊢
      rw [← hpe]
      generalize (N : ℝ) ^ ((E : ℚ) : ℝ) = p at hp hp1 hZ
      generalize (N : ℝ) ^ ((Eb : ℚ) : ℝ) = p' at hp hZ ⊢
      nlinarith
    exact_mod_cast this
  have hL : N ≤ 2 ^ (Nat.log2 N + 1) := by
    rw [Nat.log2_eq_log_two]; exact (Nat.lt_pow_succ_log_self (by norm_num) N).le
  have hCn2 : Cn ≤ 2 ^ Cn := (Nat.lt_two_pow_self).le
  have hN2 : N ^ Eb ≤ 2 ^ ((Nat.log2 N + 1) * Eb) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hL Eb
  have hY2 : sr2lnkrtTuAsTP5Y N ≤ 2 ^ (Nat.log2 N + 2) := by
    unfold sr2lnkrtTuAsTP5Y; exact (Nat.lt_two_pow_self).le
  have hle : sr2lnkrtTuAsTP5Zc C N E * sr2lnkrtTuAsTP5Y N ≤ 2 ^ (Cn + (Nat.log2 N + 1) * Eb + (Nat.log2 N + 2)) := by
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (hCn2) hN2 |> (h1.trans)) hY2
  have := Nat.log_mono_right (b := 2) hle
  rw [Nat.log_pow (by norm_num)] at this
  nlinarith

theorem sr2lnkrtTuAsTP5_powmono {C C' : ℝ} {K N : ℕ} {E : ℚ} (h : C ≤ C') (hN : 1 ≤ N) :
    sr2lcPow C K N E ≤ sr2lcPow C' K N E := by
  have hL : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  unfold sr2lcPow
  have : (0 : ℝ) ≤ (Real.log N + 1) ^ K * (N : ℝ) ^ ((E : ℚ) : ℝ) := by positivity
  nlinarith

/-- **(A) All the counts of the time lemmas, from the SZ9 bundle.** `Zb = Zc * Y1` with the constant `Cs = C1 + C3 + C4`.
Each line `X + 1 <= Zb` (monotone: any `X' <= X`, `c*X' <= ...` follows). -/
theorem sr2lnkrtTuAsTP5_counts {N : ℕ} {E Ee : ℚ} {z : Sr2lnkrtTuSz} {C1 C3 C4 : ℝ}
    {nU nSE nSL numR numJ numI nEd nEr nLv nCls nPos nGb nUb capA eRec : ℕ}
    (hN : 1 ≤ N) (hE : 0 ≤ E) (h1 : 0 ≤ C1) (h3 : 0 ≤ C3) (h4 : 0 ≤ C4)
    (T : Sr2lnkrtTuSzTightAll N E Ee z C1 C3 C4 nU nSE nSL numR numJ numI nEd nEr nLv nCls nPos nGb nUb capA eRec) :
    let Zb := sr2lnkrtTuAsTP5Zc (C1 + C3 + C4) N E * sr2lnkrtTuAsTP5Y N
    200 ≤ Zb ∧ z.nT + 1 ≤ Zb ∧ 8 * z.nT + 1 ≤ Zb ∧
    (∀ n, n ≤ nEd → 9 * n + 1 ≤ Zb) ∧ (∀ n, n ≤ nEd → n * z.nW + 1 ≤ Zb) ∧
    (∀ n, n ≤ nEr → n + 1 ≤ Zb) ∧ (∀ n, n ≤ nLv → n + 1 ≤ Zb) ∧ nCls + 1 + 1 ≤ Zb ∧ numR + 2 + 1 ≤ Zb ∧
    numR * numJ + 3 + 1 ≤ Zb ∧ numJ + 1 + 1 ≤ Zb ∧ (numJ + 1) * numI + 1 ≤ Zb ∧
    numI * z.nT + 1 ≤ Zb ∧ numI * z.totJ + 1 ≤ Zb ∧
    (∀ n p, n ≤ nEd → p ≤ nPos → n * (p + 1) + 1 ≤ Zb) ∧
    (∀ g p, g ≤ nGb → p ≤ nPos → g * z.nT * (p + 1) + 1 ≤ Zb) ∧
    (∀ m, m ≤ nUb * capA → m + 1 ≤ Zb) ∧
    z.totW * z.nI + 1 ≤ Zb ∧ z.totW * z.nW + 1 ≤ Zb ∧ z.totN * z.nW + 1 ≤ Zb ∧ z.totJ + 1 ≤ Zb ∧ z.nInv + 1 ≤ Zb ∧
    z.nMK + 1 ≤ Zb ∧ 4 * nU + 1 ≤ Zb ∧ nSE + 1 ≤ Zb ∧ nSL + 1 ≤ Zb ∧ z.nI * z.totJ + 1 ≤ Zb ∧
    (∀ nE nLm, nE ≤ nEd → nLm ≤ z.nI → nE * nLm + 1 ≤ Zb) := by
  intro Zb
  have hC : 0 ≤ C1 + C3 + C4 := by linarith
  have key : ∀ {K c n : ℕ} {C : ℝ}, C ≤ C1 + C3 + C4 → K ≤ 1 → c ≤ 9 → (n : ℝ) ≤ sr2lcPow C K N E → c * n + 1 ≤ Zb :=
    fun hC' hK hc h => sr2lnkrtTuAsTP5_cnt hC hN hE hK hc (h.trans (sr2lnkrtTuAsTP5_powmono hC' hN))
  have k1 : ∀ {K n : ℕ} {C : ℝ}, C ≤ C1 + C3 + C4 → K ≤ 1 → (n : ℝ) ≤ sr2lcPow C K N E → n + 1 ≤ Zb :=
    fun hC' hK h => by simpa using key (c := 1) hC' hK (by norm_num) h
  have a1 : C1 ≤ C1 + C3 + C4 := by linarith
  have a3 : C3 ≤ C1 + C3 + C4 := by linarith
  have a4 : C4 ≤ C1 + C3 + C4 := by linarith
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := T.tight
  obtain ⟨b1, b2, b3⟩ := T.tightB
  obtain ⟨c1, c2, c3⟩ := T.tightC
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16⟩ := T.tightD
  have z0 : (0 : ℕ) ≤ 1 := by norm_num
  have z1 : (1 : ℕ) ≤ 1 := le_refl _
  refine ⟨sr2lnkrtTuAsTP5_big_ge hC hN hE, k1 a4 z0 d1, key a4 z0 (by norm_num) d1,
    fun n hn => key a4 z0 (by norm_num) (d4 n hn), fun n hn => k1 a4 z1 (d14 n hn),
    fun n hn => k1 a4 z0 (d5 n hn), fun n hn => k1 a4 z0 (d6 n hn), k1 a4 z0 d7, k1 a4 z0 d8, k1 a4 z0 d9, k1 a4 z0 d10,
    k1 a4 z0 d11, k1 a4 z0 d2, k1 a4 z0 d3, fun n p hn hp => k1 a4 z1 (d12 n p hn hp),
    fun g p hg hp => k1 a4 z1 (d13 g p hg hp), fun m hm => k1 a4 z0 (d16 m hm),
    k1 a1 z0 t1, k1 a1 z1 t2, k1 a1 z1 t3, k1 a1 z0 t4, k1 a1 z0 t5, k1 a1 z0 t6,
    key (c := 4) a1 z0 (by norm_num) b1, k1 a1 z0 b2, k1 a1 z0 b3, k1 a3 z0 c1,
    fun nE nLm h h' => k1 a3 z0 (c2 nE nLm h h')⟩


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# TP6a: the IB-stage time bound and the back-end `fin` block (`ModSr2LayNestedKindRamTuAsTP6a`)

Prefix `sr2lnkrtTuAsTP6`. Agent TP6, 2026-12-24.

## (1) `Tib` (IB stage = tail record `sr2lnkrtTuAsG3_itm`, time `s.T = KT hv.length (4*nU) (IpT hv.length nU nT 500 1500)`; NOT TQ3c)
`sr2lnkrtTuAsTP6_ib`: for `Tib = sr2lnkrtTuKT K (4*nU) (sr2lnkrtTuIpT K nU nT 500 1500)`, `K = hv.length (= 99 or so)`:
`Lib + 2 + Tib ≤ (Z+1) * sr2lnkrtTuAsTP5Q0 Y`  hypotheses `4*nU ≤ Z` (TP5 `_counts`: `4*nU+1 ≤ Zb`), `K ≤ Y`, `Lib ≤ Y` (`Lib = jsIB.length`),
`Nat.log2 (4*nU+4) ≤ Y`, `Nat.log2 nT ≤ Y`. With `Z := Zb = Zc*Y1`, `Q0 Y` of TP5 it is `Lib+2+Tib ≤ (Zb+1)*Q0`, i.e. `cI = 1`: TP4's `TM.hB` constant 6 becomes 7
(`Tb`: `jsB.length+2+Tb ≤ 6 X`, IB: `≤ 1 X`; `X = (Zb+1)*Q0 ≤ X0`, `sr2lnkrtTuAsTP6_hB`).

## (2) the back-end block `fin`
`fin := sr2lnkrtTuAsTP6Fin fl pBe jsBe = sr2lnkrtTuAsTDPSets fl ;; sr2lnkrtTuAsTDCall pBe jsBe` (`fl : List (ℕ × Expr)`: sets of the back-end argument locals `jsBe`).
`sr2lnkrtTuAsTP6_fin_meets`: given at `loc'` (the locals after the tail) and the memory `μ'`: a target valuation `tgt` with `loc' x = tgt x` on `known`, the
set obligations `sr2lnkrtTuAsTDPOk lim tgt μ' fl known` (variables known, `Safe`, value = `tgt j`), every `j ∈ jsBe` is in `fl.map Prod.fst ++ known`,
`hm : Meets lim P' pBe (d+1) (jsBe.map tgt) μ' Tbe Pbe` (from `sr2lnkrtTuBe_meets`, see `sr2lnkrtTuAsTP6_be_hm`), `hpost : ∀ r μ'', Pbe r μ'' → R r μ''`,
`d < lim.depth`:  `Ends lim P' d fin ⟨loc', μ'⟩ (sr2lnkrtTuAsTDPCost fl + (jsBe.length + 2 + Tbe)) (fun σ => R (σ.loc 0) σ.mem)`.
So `Tfin = PCost fl + (jsBe.length+2+Tbe)`, i.e. `TP4Time.hFin` needs `PCost fl + jsBe.length + 2 ≤ cF * X0` (`sr2lnkrtTuAsTP6_hFin`).
`sr2lnkrtTuAsTP6_hfin`: the `Sr2lnkrtTuAsTP4BackEnd.hfin` shape, from a per-run data function `FD`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

/-! ### (1) the IB stage time -/




/-! ### (2) the back-end block -/

/-- The code after the tail. -/
def sr2lnkrtTuAsTP6Fin (fl : List (ℕ × Expr)) (pBe : ℕ) (jsBe : List ℕ) : Stmt :=
  sr2lnkrtTuAsTDPSets fl ;; sr2lnkrtTuAsTDCall pBe jsBe

theorem sr2lnkrtTuAsTP6_fin_meets {lim : Limits} {P' : Program} {d pBe Tbe : ℕ} {fl : List (ℕ × Expr)} {jsBe known : List ℕ}
    {loc' tgt μ' : ℕ → ℤ} {Pbe : ℤ → (ℕ → ℤ) → Prop} {R : ℤ → (ℕ → ℤ) → Prop}
    (hg : ∀ x ∈ known, loc' x = tgt x) (hok : sr2lnkrtTuAsTDPOk lim tgt μ' fl known)
    (hjs : ∀ j ∈ jsBe, j ∈ fl.map Prod.fst ++ known)
    (hm : Meets lim P' pBe (d + 1) (jsBe.map tgt) μ' Tbe Pbe) (hpost : ∀ r μ'', Pbe r μ'' → R r μ'')
    (hd : d < lim.depth) :
    Ends lim P' d (sr2lnkrtTuAsTP6Fin fl pBe jsBe) ⟨loc', μ'⟩ (sr2lnkrtTuAsTDPCost fl + (jsBe.length + 2 + Tbe))
      (fun σ => R (σ.loc 0) σ.mem) := by
  unfold sr2lnkrtTuAsTP6Fin
  refine Ends.seq _ _ (sr2lnkrtTuAsTD_sets (tgt := tgt) fl known loc' _ hg hok ?_) le_rfl
  intro loc'' h1 h2
  have hl : Sr2lnkrtTuAsTDLocs loc'' jsBe (jsBe.map tgt) := by
    unfold Sr2lnkrtTuAsTDLocs
    refine List.map_congr_left fun j hj => ?_
    exact h1 j (hjs j hj)
  exact sr2lnkrtTuAsTD_last hl hm hd (fun r μ'' h => by simpa using hpost r μ'' h)


/-- The back-end `Meets` at the argument list `jsBe.map tgt` (= `sr2lnkrtTuBeA ..`), code placed by `sr2lnkrtTuAsPBe_at`. -/
theorem sr2lnkrtTuAsTP6_be_hm {numR numI numJ w nPv : ℕ} {lim : Limits} {P : Program} {pBe d : ℕ}
    (hat : ∀ k < 22, P[pBe + k]? = (sr2lnkrtTuAsPBeBlk pBe)[k]?)
    (hd : d + 1 + 4 < lim.depth) (hS : Std lim) {μ : ℕ → ℤ}
    {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ} {csr : SrListCsr inst μ0}
    {π : Fin numJ → Fin nPv} {F : Sr2lcFrame numR numJ nPv} {rd : Sr2lcRd numI w}
    {ξ ψ : ℕ → ZMod (2 ^ w)} {lab : Sr2ltmLab numR numJ nPv} {nP : ℕ}
    {nU ITM EOX EI ED RECE nSE nX nEr : ℕ} {it : ℕ → ℕ → ℕ}
    {nE EDG LOFF LVAL numJ' PH nSL : ℕ} {ed : ℕ → ℕ → ℕ} {lo hi : ℕ → ℕ} {lv ph : ℕ → ℤ}
    {ent : List (Sr2lcEdge numR numJ nPv × ℕ × ℕ × ℕ)} {TT TUP sT : ℕ} {RB SB JOF SIG : ℕ → ℕ}
    (hin : Sr2lnkrtTuBeIn lim μ csr π F rd ξ ψ lab nP nU ITM EOX EI ED RECE nSE nX nEr it
      nE EDG LOFF LVAL numJ' PH nSL ed lo hi lv ph ent TT TUP sT RB SB JOF SIG)
    (hsp : sr2lnkrtTuTlFr (sr2lnkrtTuBeF0 RECE (sr2lnkrtTuElList rd it nU).length nSE
      (sr2lnkrtTuLlList csr π F ξ ψ ent).length nSL) numI lab.cR lab.cJ lab.nT ≤ lim.space)
    {jsBe : List ℕ} {tgt : ℕ → ℤ}
    (hargs : jsBe.map tgt = sr2lnkrtTuBeA nU ITM EOX EI ED (2 ^ w) RECE nSE nE EDG LOFF LVAL numJ' PH nSL
        lab.nT TT TUP numI (numJ + 1) sT) :
    Meets lim P pBe (d + 1) (jsBe.map tgt) μ
      (sr2lnkrtTuBeT nU (sr2lnkrtTuElList rd it nU).length nSE nE
        (sr2lnkrtTuLlList csr π F ξ ψ ent).length nSL numI lab.cR lab.cJ lab.nT)
      fun r μ' =>
        r = (sr2lnkrtTuTlFr (sr2lnkrtTuBeF0 RECE (sr2lnkrtTuElList rd it nU).length nSE
          (sr2lnkrtTuLlList csr π F ξ ψ ent).length nSL) numI lab.cR lab.cJ lab.nT : ℤ) ∧
        TUP ≤ sr2lnkrtTuTlFr (sr2lnkrtTuBeF0 RECE (sr2lnkrtTuElList rd it nU).length nSE
          (sr2lnkrtTuLlList csr π F ξ ψ ent).length nSL) numI lab.cR lab.cJ lab.nT ∧
        (∀ a < TUP, μ' a = μ a) ∧
        Sr2TupMemLoc μ' TUP (sr2lnkrtTuTlFr (sr2lnkrtTuBeF0 RECE
          (sr2lnkrtTuElList rd it nU).length nSE (sr2lnkrtTuLlList csr π F ξ ψ ent).length nSL)
          numI lab.cR lab.cJ lab.nT) (sr2ltmTups inst π F rd ξ lab nP) := by
  rw [hargs]
  have A := sr2lnkrtTuAsPBe_at hat
  exact sr2lnkrtTuBe_meets A.hp A.hEp A.hEa A.hEb A.hEg A.hEs A.hEm A.hsort A.hF A.hGp A.hPsd A.hSc A.hGa A.hSc2
    A.hLp A.hLa A.hRecs A.hE A.hTl A.hTw A.hTcp A.hSh hd hS hin hsp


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
# WP7a: the back end `BE : BackEnd` (`ModSr2LayNestedKindRamTuAsWP7a`)

Prefix `sr2lnkrtTuAsWP7`. Agent WP7, 2026-12-24.

## EXACT STATEMENTS (layer 1, this file)
* `sr2lnkrtTuAsWP7E c lw i : Expr` (`i < 21`): the set expression of back-end argument `i` over the tail-end locals
  (N-uniform: only the numerals `c` (frame base), `lw` (local holding `2^w`); no N-dependent constant).
  `sr2lnkrtTuAsWP7Fl c kb lw : List (ℕ × Expr) := (List.range 21).map fun i => (kb + i, E i)`, `sr2lnkrtTuAsWP7Js kb := (List.range 21).map (kb + ·)`
  (`kb >= c + 170`, e.g. `kb = K + 528` or any free block: nothing after the tail reads these locals).
* the argument map (= `sr2lnkrtTuBeA`, order `nU ITM EOX EI ED W RECE nSE nE EDG LOFF LVAL numJ' PH nSL nT TT TUP numI numJ+1 sT`):
  `0 v(c+151)=FiIB; 1 v(c+153)=itm.A; 2 v(c+144)=ox.A; 3 v(c+142)=ei.A; 4 v(c+143)=ed.A; 5 v lw = 2^w; 6 v(c+19)=RECE:=EDG(Ed out base);
   7 load(v(c+35)+v(c+26)) = OW[nT] = FeRB lab nT; 8 v(c+27)=nE; 9 v(c+159)=etA; 10 v(c+148)=lo.A; 11 v(c+149)=lv'.A; 12 v(c+1)=numJ;
   13 v(c+147)=ph.A; 14 load(v(c+141)+v(c+26)) = Sb[nT] = FeSB lab nT; 15 v(c+26)=nT; 16 v(c+152)=tt.A; 17 v(c+23)=TUP; 18 v(c+162)=numI;
   19 v(c+1)+1 = numJ+1; 20 v(c+145)=st.A`.
* `sr2lnkrtTuAsWP7Fact` (Prop structure, one run at the tail end `loc' μ'`): the 21 local/memory facts, `hin` (`∃ ed lo hi lv ph RB SB JOF SIG, Sr2lnkrtTuBeIn ..`,
  supplier: `sr2lnkrtTuBeIn_of`, BI5), `hR` (Pbe -> R).
* `sr2lnkrtTuAsWP7Res` (Prop structure): `hat` (code placement of the 22-block at `pBe`), `hd4`, `hS`, `hsp`, `hkb`, `fact : ∀ loc, TD12Out .. -> ∀ loc' .. -> Fact`.
* `sr2lnkrtTuAsWP7_be (W : Res ..) : Sr2lnkrtTuAsTP4BackEnd .. (sr2lnkrtTuAsTP6Fin (Fl c kb lw) pBe (Js kb)) (PCost fl + (21 + 2 + BeT ..)) (fun σ => R (σ.loc 0) σ.mem)`.
* `sr2lnkrtTuAsWP7_cost : PCost (Fl c kb lw) <= 100` (so `TM.hFin` needs `PCost fl + 21 + 2 <= cF * X0`, true with `cF >= 125` and `1 <= X0`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

/-! ### The set expressions -/

/-- Argument `i` of the back end as an expression over the tail-end locals (`c` = frame base, `lw` = local of `2^w`). -/
def sr2lnkrtTuAsWP7E (c lw : ℕ) : ℕ → Expr
  | 0 => v (c + 151)
  | 1 => v (c + 153)
  | 2 => v (c + 144)
  | 3 => v (c + 142)
  | 4 => v (c + 143)
  | 5 => v lw
  | 6 => v (c + 19)
  | 7 => Expr.load (v (c + 35) +' v (c + 26))
  | 8 => v (c + 27)
  | 9 => v (c + 159)
  | 10 => v (c + 148)
  | 11 => v (c + 149)
  | 12 => v (c + 1)
  | 13 => v (c + 147)
  | 14 => Expr.load (v (c + 141) +' v (c + 26))
  | 15 => v (c + 26)
  | 16 => v (c + 152)
  | 17 => v (c + 23)
  | 18 => v (c + 162)
  | 19 => v (c + 1) +' k 1
  | 20 => v (c + 145)
  | _ => k 0

/-- The 21 sets (destinations `kb .. kb+20`). -/
def sr2lnkrtTuAsWP7Fl (c kb lw : ℕ) : List (ℕ × Expr) :=
  (List.range 21).map fun i => (kb + i, sr2lnkrtTuAsWP7E c lw i)

/-- The argument locals. -/
def sr2lnkrtTuAsWP7Js (kb : ℕ) : List ℕ := (List.range 21).map fun i => kb + i

theorem sr2lnkrtTuAsWP7_js_len (kb : ℕ) : (sr2lnkrtTuAsWP7Js kb).length = 21 := by
  simp [sr2lnkrtTuAsWP7Js]

theorem sr2lnkrtTuAsWP7_cost (c kb lw : ℕ) : sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsWP7Fl c kb lw) ≤ 100 := by
  simp [sr2lnkrtTuAsWP7Fl, List.range_succ, sr2lnkrtTuAsWP7E, sr2lnkrtTuAsTDPCost, Expr.cost]

theorem sr2lnkrtTuAsWP7_vars (c lw : ℕ) (hlw : lw < c + 170) (i : ℕ) (hi : i < 21) :
    ∀ x ∈ sr2lnkrtTuAsTDPVars (sr2lnkrtTuAsWP7E c lw i), x < c + 170 := by
  intro x hx
  interval_cases i <;> simp [sr2lnkrtTuAsWP7E, sr2lnkrtTuAsTDPVars] at hx <;> omega

/-! ### The back-end data -/

section be

variable {numR numI numJ w nPv : ℕ}

/-- `TEND` of the back end. -/
def sr2lnkrtTuAsWP7Tend {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0)
    (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) (ξ ψ : ℕ → ZMod (2 ^ w))
    (lab : Sr2ltmLab numR numJ nPv) (nU RECE nSE nSL : ℕ) (it : ℕ → ℕ → ℕ)
    (ent : List (Sr2lcEdge numR numJ nPv × ℕ × ℕ × ℕ)) : ℕ :=
  sr2lnkrtTuTlFr (sr2lnkrtTuBeF0 RECE (sr2lnkrtTuElList rd it nU).length nSE
    (sr2lnkrtTuLlList csr π F ξ ψ ent).length nSL) numI lab.cR lab.cJ lab.nT

/-- The time of the back end. -/
def sr2lnkrtTuAsWP7Tbe {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0)
    (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) (ξ ψ : ℕ → ZMod (2 ^ w))
    (lab : Sr2ltmLab numR numJ nPv) (nU nSE nE nSL : ℕ) (it : ℕ → ℕ → ℕ)
    (ent : List (Sr2lcEdge numR numJ nPv × ℕ × ℕ × ℕ)) : ℕ :=
  sr2lnkrtTuBeT nU (sr2lnkrtTuElList rd it nU).length nSE nE (sr2lnkrtTuLlList csr π F ξ ψ ent).length nSL
    numI lab.cR lab.cJ lab.nT

variable {lim : Limits} {P' : Program} {d : ℕ} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
    (csr : SrListCsr inst μ0) (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w)
    (ξ ψ : ℕ → ZMod (2 ^ w)) (lab : Sr2ltmLab numR numJ nPv) (nP : ℕ)
    (nU ITM EOX EI ED RECE nSE nX nEr : ℕ) (it : ℕ → ℕ → ℕ) (nE EDG LOFF LVAL numJ' PH nSL : ℕ)
    (ent : List (Sr2lcEdge numR numJ nPv × ℕ × ℕ × ℕ)) (TT TUP sT : ℕ)

/-- **One run at the tail end** (`loc'`, `μ'`): the local/memory facts feeding the 21 sets, the front-end tables `hin`,
and the passage from the back-end post to the contract post `R`. -/
structure Sr2lnkrtTuAsWP7Fact (c lw : ℕ) (loc' μ' : ℕ → ℤ) (R : ℤ → (ℕ → ℤ) → Prop) : Prop where
  l0 : loc' (c + 151) = (nU : ℤ)
  l1 : loc' (c + 153) = (ITM : ℤ)
  l2 : loc' (c + 144) = (EOX : ℤ)
  l3 : loc' (c + 142) = (EI : ℤ)
  l4 : loc' (c + 143) = (ED : ℤ)
  l5 : loc' lw = ((2 ^ w : ℕ) : ℤ)
  l6 : loc' (c + 19) = (RECE : ℤ)
  /-- `nSE = OW[nT]`: the sum `Σ cR` read from the prefix table `OW` -/
  l7 : |loc' (c + 35) + loc' (c + 26)| ≤ lim.word ∧ lim.Addr (loc' (c + 35) + loc' (c + 26)) ∧
    μ' (loc' (c + 35) + loc' (c + 26)).toNat = (nSE : ℤ)
  l8 : loc' (c + 27) = (nE : ℤ)
  l9 : loc' (c + 159) = (EDG : ℤ)
  l10 : loc' (c + 148) = (LOFF : ℤ)
  l11 : loc' (c + 149) = (LVAL : ℤ)
  l12 : loc' (c + 1) = (numJ' : ℤ)
  l13 : loc' (c + 147) = (PH : ℤ)
  /-- `nSL = Sb[nT]`: the sum `Σ cR cJ` read from the slot-base table -/
  l14 : |loc' (c + 141) + loc' (c + 26)| ≤ lim.word ∧ lim.Addr (loc' (c + 141) + loc' (c + 26)) ∧
    μ' (loc' (c + 141) + loc' (c + 26)).toNat = (nSL : ℤ)
  l15 : loc' (c + 26) = (lab.nT : ℤ)
  l16 : loc' (c + 152) = (TT : ℤ)
  l17 : loc' (c + 23) = (TUP : ℤ)
  l18 : loc' (c + 162) = (numI : ℤ)
  /-- `numJ + 1` (the local `c+1` is `numJ'`; the BeA entry is `numJ + 1`) -/
  l19 : numJ' = numJ ∧ 1 ≤ lim.word ∧ |(numJ' : ℤ) + 1| ≤ lim.word
  l20 : loc' (c + 145) = (sT : ℤ)
  /-- the front-end tables (supplier `sr2lnkrtTuBeIn_of`) -/
  hin : ∃ (ed : ℕ → ℕ → ℕ) (lo hi : ℕ → ℕ) (lv ph : ℕ → ℤ) (RB SB JOF SIG : ℕ → ℕ),
    Sr2lnkrtTuBeIn lim μ' csr π F rd ξ ψ lab nP nU ITM EOX EI ED RECE nSE nX nEr it
      nE EDG LOFF LVAL numJ' PH nSL ed lo hi lv ph ent TT TUP sT RB SB JOF SIG
  /-- the contract post follows from the back-end post -/
  hR : ∀ (r : ℤ) (μ'' : ℕ → ℤ),
    (r = (sr2lnkrtTuAsWP7Tend csr π F rd ξ ψ lab nU RECE nSE nSL it ent : ℕ) ∧
      TUP ≤ sr2lnkrtTuAsWP7Tend csr π F rd ξ ψ lab nU RECE nSE nSL it ent ∧ (∀ a < TUP, μ'' a = μ' a) ∧
      Sr2TupMemLoc μ'' TUP (sr2lnkrtTuAsWP7Tend csr π F rd ξ ψ lab nU RECE nSE nSL it ent)
        (sr2ltmTups inst π F rd ξ lab nP)) → R r μ''

/-- The tail-end tgt valuation. -/
def sr2lnkrtTuAsWP7Tgt (kb : ℕ) (vals : List ℤ) (loc' : ℕ → ℤ) : ℕ → ℤ :=
  fun x => if kb ≤ x ∧ x < kb + 21 then vals.getD (x - kb) 0 else loc' x

/-- The argument values. -/
def sr2lnkrtTuAsWP7Vals (nU ITM EOX EI ED w RECE nSE nE EDG LOFF LVAL numJ' PH nSL nT TT TUP numI numJ sT : ℕ) : List ℤ :=
  sr2lnkrtTuBeA nU ITM EOX EI ED w RECE nSE nE EDG LOFF LVAL numJ' PH nSL nT TT TUP numI (numJ + 1) sT

/-- **The residual bundle of the back end** (one named structure for the tail-end facts). -/
structure Sr2lnkrtTuAsWP7Res {numR2 numJ2 nPv2 : ℕ} (c kb lw pBe jFR jPOOL jPB K PB D B0 E : ℕ) (μ : ℕ → ℤ)
    (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz) (pl : Sr2lnkrtTuTLPl numR2 numJ2 nPv2) (done0 : List Sr2lnkrtTuChATab)
    (R : ℤ → (ℕ → ℤ) → Prop) : Prop where
  hat : ∀ k < 22, P'[pBe + k]? = (sr2lnkrtTuAsPBeBlk pBe)[k]?
  hd4 : d + 1 + 4 < lim.depth
  hS : Std lim
  hsp : sr2lnkrtTuTlFr (sr2lnkrtTuBeF0 RECE (sr2lnkrtTuElList rd it nU).length nSE
      (sr2lnkrtTuLlList csr π F ξ ψ ent).length nSL) numI lab.cR lab.cJ lab.nT ≤ lim.space
  hkb : c + 170 ≤ kb
  hlw : lw < c + 170
  fact : ∀ loc : ℕ → ℤ, Sr2lnkrtTuAsTD12Out c jFR jPOOL jPB K PB loc h z B0 pl →
    ∀ loc' : ℕ → ℤ, (∀ x, x ≠ 0 → loc' x = loc x) → ∀ μ', Sr2lnkrtTuExt PB D B0 E μ μ' →
      Sr2lnkrtTuChACHolds μ' (sr2lnkrtTuAsTMDone h z B0 pl done0) →
      (∀ x < pl.nLm * pl.nE + 1, μ' (pl.rz.A + x) =
        sr2lnkrtTuSvC (sr2lnkrtTuGsAd (sr2lnkrtTuAsTLRowOf pl) pl.nLm pl.nE)
          (fun i => ((sr2lnkrtTuAsTLRowOf pl i 2 : ℕ) : ℤ)) (fun _ => 0) pl.nE x) →
      Sr2lnkrtTuAsWP7Fact (lim := lim) csr π F rd ξ ψ lab nP nU ITM EOX EI ED RECE nSE nX nEr it nE EDG LOFF LVAL numJ' PH nSL ent
        TT TUP sT c lw loc' μ' R

theorem sr2lnkrtTuAsWP7_E_ok {c lw : ℕ} {loc' μ' : ℕ → ℤ} {R : ℤ → (ℕ → ℤ) → Prop}
    (hF : Sr2lnkrtTuAsWP7Fact (lim := lim) csr π F rd ξ ψ lab nP nU ITM EOX EI ED RECE nSE nX nEr it nE EDG LOFF LVAL
      numJ' PH nSL ent TT TUP sT c lw loc' μ' R) :
    ∀ i < 21, (sr2lnkrtTuAsWP7E c lw i).Safe lim ⟨loc', μ'⟩ ∧
      (sr2lnkrtTuAsWP7E c lw i).val ⟨loc', μ'⟩ =
        (sr2lnkrtTuAsWP7Vals nU ITM EOX EI ED (2 ^ w) RECE nSE nE EDG LOFF LVAL numJ' PH nSL lab.nT TT TUP numI numJ sT).getD i 0 := by
  intro i hi
  obtain ⟨a7, b7, c7⟩ := hF.l7
  obtain ⟨a14, b14, c14⟩ := hF.l14
  obtain ⟨e19, w1, w19⟩ := hF.l19
  rw [hF.l15] at a7 b7 c7 a14 b14 c14
  subst e19
  interval_cases i <;>
    simp [sr2lnkrtTuAsWP7E, sr2lnkrtTuAsWP7Vals, sr2lnkrtTuBeA, Expr.Safe, Expr.val, Op.eval, hF.l0, hF.l1, hF.l2,
      hF.l3, hF.l4, hF.l5, hF.l6, hF.l8, hF.l9, hF.l10, hF.l11, hF.l12, hF.l13, hF.l15, hF.l16, hF.l17, hF.l18, hF.l20,
      a7, b7, c7, a14, b14, c14, w1, w19]

/-- Generic: the set obligations from a pointwise statement (variables in a base list). -/
theorem sr2lnkrtTuAsWP7_pok {lim : Limits} {tgt μ : ℕ → ℤ} (known0 : List ℕ) :
    ∀ (fl : List (ℕ × Expr)) (known : List ℕ), (∀ x ∈ known0, x ∈ known) →
      (∀ p ∈ fl, ∀ x ∈ sr2lnkrtTuAsTDPVars p.2, x ∈ known0) →
      (∀ p ∈ fl, p.2.Safe lim ⟨tgt, μ⟩ ∧ p.2.val ⟨tgt, μ⟩ = tgt p.1) →
      sr2lnkrtTuAsTDPOk lim tgt μ fl known
  | [], _, _, _, _ => trivial
  | (j, e) :: l, known, hk, hv, hs => by
    refine ⟨fun x hx => hk x (hv (j, e) (by simp) x hx), (hs (j, e) (by simp)).1, (hs (j, e) (by simp)).2, ?_⟩
    exact sr2lnkrtTuAsWP7_pok known0 l (j :: known) (fun x hx => List.mem_cons_of_mem _ (hk x hx))
      (fun p hp => hv p (List.mem_cons_of_mem _ hp)) (fun p hp => hs p (List.mem_cons_of_mem _ hp))

theorem sr2lnkrtTuAsWP7_tgt_js (kb : ℕ) (vals : List ℤ) (loc' : ℕ → ℤ) (hl : vals.length = 21) :
    (sr2lnkrtTuAsWP7Js kb).map (sr2lnkrtTuAsWP7Tgt kb vals loc') = vals := by
  apply List.ext_getElem
  · simp [sr2lnkrtTuAsWP7Js, hl]
  · intro n h1 h2
    have hn : n < 21 := by simpa [sr2lnkrtTuAsWP7Js] using h1
    simp [sr2lnkrtTuAsWP7Js, sr2lnkrtTuAsWP7Tgt, hn]
    rw [List.getElem?_eq_getElem h2]; rfl


theorem sr2lnkrtTuAsWP7_hR_of (B : ℕ) (tups : List (Sr2Tup numR numJ w nP)) (μinit μ' : ℕ → ℤ)
    (hB : sr2lnkrtTuAsWP7Tend csr π F rd ξ ψ lab nU RECE nSE nSL it ent ≤ B)
    (htups : tups = sr2ltmTups inst π F rd ξ lab nP) (hlow : ∀ a < TUP, μ' a = μinit a) :
    ∀ (r : ℤ) (μ'' : ℕ → ℤ),
      (r = (sr2lnkrtTuAsWP7Tend csr π F rd ξ ψ lab nU RECE nSE nSL it ent : ℕ) ∧
        TUP ≤ sr2lnkrtTuAsWP7Tend csr π F rd ξ ψ lab nU RECE nSE nSL it ent ∧ (∀ a < TUP, μ'' a = μ' a) ∧
        Sr2TupMemLoc μ'' TUP (sr2lnkrtTuAsWP7Tend csr π F rd ξ ψ lab nU RECE nSE nSL it ent)
          (sr2ltmTups inst π F rd ξ lab nP)) →
      ∃ TEND : ℕ, r = (TEND : ℤ) ∧ TUP ≤ TEND ∧ TEND ≤ B ∧ Sr2TupMemLoc μ'' TUP TEND tups ∧
        ∀ a < TUP, μ'' a = μinit a := by
  intro r μ'' ⟨h1, h2, h3, h4⟩
  exact ⟨_, h1, h2, hB, htups ▸ h4, fun a ha => (h3 a ha).trans (hlow a ha)⟩

end be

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
# WP7b-a: tail-end local facts and the primed back-end bundle (`ModSr2LayNestedKindRamTuAsWP7ba`)

Prefix `sr2lnkrtTuAsWP7b`. Agent WP7b, 2026-12-24.

## FINDINGS (READ FIRST; verified by reading TD12a, TD13a, TD15a, TP13d, TP15c, TP16b/d)
* `c+19 = EDG`: the loader sets `c+19 := v(17+ne) -' bnd_ed` (= the Ed OUT base = `jL - bnd_ed`; `TP16Tgt`). It is an INPUT local of TD5/TD13/TD15 (`hlE : loc (c+19) = EDG`) and
  preserved by TD15/TP13 frames (`i = c+19`). The Ed edge cells are consumed earlier into `etA`/`pl.etA` (local `c+159`). So `RECE := EDG` is right, `E <= RECE` is the space budget.
* `c+35` = `OWa` (`TD12Pre.ow : loc (c+35) = pl.OWa`), the table `(pl.OWa, pl.nOW = nT+1, pl.ow) ∈ done0` (`TM1.mOW`, `nOWe`), `NU5c: ∀ τ ≤ nT, pl.ow τ = off τ`.
  `c+141` = `pl.sbA` (`TD12Pre.sbA`), the stage `TLRpk z B0 sbP sbA CRa CJa cr cj` of `TLL1` (length `z.nT+1`, values `XpV cr cj i = Σ_{j<i} cr j cj j`).
  `c+27 = pl.nE`, `c+26 = h.nT`, `c+1 = pl.st.nJ`, and all other `l*` locals are `TD12Pre` fields (`c+142..153,159`).
* `lw := 4` (`2^w`, the 5th arg of `sr2lcArgs`): `TP16Tgt` leaves locals `< c` untouched, `TP16Fin` does not zero it (`sb >= c+163`).
* **PROBLEM 1 (needs a change by main, in `TP4BackEnd`/`TP15BackEnd`/`TP15_pro_ends`'s `htail`/`TP15_meets`)**: `TP4BackEnd.hfin` only knows `TD12Out ..` for `loc`; the source locals `c+35, c+26, ...` of the back-end
  sets are NOT determined by `TD12Out` (it only pins the `K`-block and the GY locals). The pre-facts `Sr2lnkrtTuAsTD12Pre c loc h B0 pl` ARE available at the `htail` call (`htail` already receives `hPre`;
  `TP15_meets` drops it with `_`) and `c+19, c+23, c+162, lw` are inputs preserved by the frames. FIX (this file, primed): `Sr2lnkrtTuAsWP7bBackEnd` = `TP4BackEnd` whose `hfin` takes two extra hypotheses
  `Sr2lnkrtTuAsTD12Pre c loc h B0 pl` and `Sr2lnkrtTuAsWP7bLoc c lw loc RECE TUP numI w`. In `sr2lnkrtTuAsTP15_meets` use
  `(fun loc' μ4 hOut _ hPre hExt hCh => ... SY.BE.hfin loc' hOut hPre (hLoc loc') ...)` with `hLoc` below (`_loc_of`). The primed `Res` field is `BE : Sr2lnkrtTuAsWP7bBackEnd ..`.
* `Sr2lnkrtTuAsWP7bLoc` at the htail locals `loc'` follows from the loader post `loc0 = TP16Fin ..` (`_loader`) and `loc' x = loc0 x` for `x ∈ [4, c+19, c+23, c+162]` (`_loc_of`), the TP13 frame
  (`i<c ∨ i=c+19 ∨ c+23<=i<c+25 ∨ c+85<=i` of `sr2lnkrtTuAsTP13a`), plus disjointness of the later set blocks (TD7a QU sets `c+151..160`, TD12 sets `K..`) from `c+162`: MAIN: supply `hkeep`.

## EXACT STATEMENTS
* `Sr2lnkrtTuAsWP7bLoc c lw loc RECE TUP numI w` (4 equations), `_loader` (from `loc0 = TP16Fin c ne np bnd sb a r`), `_loc_of` (transfer).
* `Sr2lnkrtTuAsWP7bBackEnd` and `_hfin'` (the primed `TP6_hfin`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

/-- The tail-end locals that are not `TD12Pre` fields: `lw = 2^w`, `c+19 = RECE` (Ed out base), `c+23 = TUP`, `c+162 = numI`. -/
structure Sr2lnkrtTuAsWP7bLoc (c lw : ℕ) (loc : ℕ → ℤ) (RECE TUP numI w : ℕ) : Prop where
  lw2 : loc lw = ((2 ^ w : ℕ) : ℤ)
  e19 : loc (c + 19) = (RECE : ℤ)
  tup : loc (c + 23) = (TUP : ℤ)
  nI : loc (c + 162) = (numI : ℤ)

/-- The loader post `TP16Fin` satisfies `Loc` (`lw = 4`, args `a 4 = 2^w`, `a 2 = numI`, `a 16 = TUP`, `a (17+ne) - bnd = RECE`). -/
theorem sr2lnkrtTuAsWP7b_loader {c ne np bnd sb RECE TUP numI w : ℕ} {a : ℕ → ℤ} {r : ℤ}
    (hc : 17 + ne < c) (hsb : c + 163 ≤ sb)
    (h4 : a 4 = ((2 ^ w : ℕ) : ℤ)) (h2 : a 2 = (numI : ℤ)) (h16 : a 16 = (TUP : ℤ))
    (hR : a (17 + ne) - (bnd : ℤ) = (RECE : ℤ)) :
    Sr2lnkrtTuAsWP7bLoc c 4 (sr2lnkrtTuAsTP16Fin c ne np bnd sb a r) RECE TUP numI w := by
  have hF : ∀ x, x < sb ∨ sb + np ≤ x → x ≠ 0 → sr2lnkrtTuAsTP16Fin c ne np bnd sb a r x = sr2lnkrtTuAsTP16Tgt c ne np bnd a x := by
    intro x hx hx0
    unfold sr2lnkrtTuAsTP16Fin
    have : ¬ (sb ≤ x ∧ x < sb + np) := by omega
    simp [this, Function.update_of_ne hx0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hF 4 (by omega) (by omega), sr2lnkrtTuAsTP16Tgt_lt (by omega)]; exact h4
  · rw [hF (c + 19) (by omega) (by omega)]
    unfold sr2lnkrtTuAsTP16Tgt
    simp only [show c + 19 ≠ c + 24 by omega, show c + 19 ≠ c by omega, show c + 19 ≠ c + 1 by omega, show c + 19 ≠ c + 2 by omega,
      show c + 19 ≠ c + 3 by omega, show c + 19 ≠ c + 23 by omega, show c + 19 ≠ c + 125 by omega, show c + 19 ≠ c + 126 by omega,
      show c + 19 ≠ c + 127 by omega, show c + 19 ≠ c + 128 by omega, show c + 19 ≠ c + 129 by omega, show c + 19 ≠ c + 130 by omega,
      show c + 19 ≠ c + 131 by omega, show c + 19 ≠ c + 132 by omega, show c + 19 ≠ c + 162 by omega, ite_false, ite_true]
    exact hR
  · rw [hF (c + 23) (by omega) (by omega)]
    unfold sr2lnkrtTuAsTP16Tgt
    simp only [show c + 23 ≠ c + 24 by omega, show c + 23 ≠ c by omega, show c + 23 ≠ c + 1 by omega, show c + 23 ≠ c + 2 by omega,
      show c + 23 ≠ c + 3 by omega, ite_false, ite_true]
    exact h16
  · rw [hF (c + 162) (by omega) (by omega)]
    unfold sr2lnkrtTuAsTP16Tgt
    simp only [show c + 162 ≠ c + 24 by omega, show c + 162 ≠ c by omega, show c + 162 ≠ c + 1 by omega, show c + 162 ≠ c + 2 by omega,
      show c + 162 ≠ c + 3 by omega, show c + 162 ≠ c + 23 by omega, show c + 162 ≠ c + 125 by omega, show c + 162 ≠ c + 126 by omega,
      show c + 162 ≠ c + 127 by omega, show c + 162 ≠ c + 128 by omega, show c + 162 ≠ c + 129 by omega, show c + 162 ≠ c + 130 by omega,
      show c + 162 ≠ c + 131 by omega, show c + 162 ≠ c + 132 by omega, ite_false, ite_true]
    exact h2

/-- Transfer of `Loc` along the frame (`loc' x = loc0 x` for the four locals). -/
theorem sr2lnkrtTuAsWP7b_loc_of {c lw RECE TUP numI w : ℕ} {loc0 loc' : ℕ → ℤ}
    (h0 : Sr2lnkrtTuAsWP7bLoc c lw loc0 RECE TUP numI w)
    (hk : loc' lw = loc0 lw ∧ loc' (c + 19) = loc0 (c + 19) ∧ loc' (c + 23) = loc0 (c + 23) ∧ loc' (c + 162) = loc0 (c + 162)) :
    Sr2lnkrtTuAsWP7bLoc c lw loc' RECE TUP numI w :=
  ⟨hk.1.trans h0.lw2, hk.2.1.trans h0.e19, hk.2.2.1.trans h0.tup, hk.2.2.2.trans h0.nI⟩

/-- **The primed back-end bundle**: `TP4BackEnd` with `hfin` also given `TD12Pre` and `Loc` at the post-set-block locals `loc`. -/
structure Sr2lnkrtTuAsWP7bBackEnd {numR numJ nPv : ℕ} (lim : Limits) (P' : Program) (d : ℕ) (μ : ℕ → ℤ)
    (c jFR jPOOL jPB K PB D B0 E lw RECE TUP numI w : ℕ) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) (done0 : List Sr2lnkrtTuChATab) (fin : Stmt) (Tfin : ℕ)
    (Q : State → Prop) : Prop where
  hfin : ∀ loc : ℕ → ℤ, Sr2lnkrtTuAsTD12Out c jFR jPOOL jPB K PB loc h z B0 pl →
    Sr2lnkrtTuAsTD12Pre c loc h B0 pl → Sr2lnkrtTuAsWP7bLoc c lw loc RECE TUP numI w →
    ∀ loc' : ℕ → ℤ, (∀ x, x ≠ 0 → loc' x = loc x) → ∀ μ', Sr2lnkrtTuExt PB D B0 E μ μ' →
      Sr2lnkrtTuChACHolds μ' (sr2lnkrtTuAsTMDone h z B0 pl done0) →
      (∀ x < pl.nLm * pl.nE + 1, μ' (pl.rz.A + x) =
        sr2lnkrtTuSvC (sr2lnkrtTuGsAd (sr2lnkrtTuAsTLRowOf pl) pl.nLm pl.nE)
          (fun i => ((sr2lnkrtTuAsTLRowOf pl i 2 : ℕ) : ℤ)) (fun _ => 0) pl.nE x) →
      Ends lim P' d fin ⟨loc', μ'⟩ Tfin Q

/-- The primed `sr2lnkrtTuAsTP6_hfin`. -/
theorem sr2lnkrtTuAsWP7b_hfin' {numR numJ nPv : ℕ} {lim : Limits} {P' : Program} {d : ℕ} {μ : ℕ → ℤ}
    {c jFR jPOOL jPB K PB D B0 E lw RECE TUP numI w : ℕ} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz}
    {pl : Sr2lnkrtTuTLPl numR numJ nPv} {done0 : List Sr2lnkrtTuChATab}
    {fl : List (ℕ × Expr)} {pBe Tbe : ℕ} {jsBe : List ℕ} {R : ℤ → (ℕ → ℤ) → Prop}
    (hd : d < lim.depth)
    (FD : ∀ loc : ℕ → ℤ, Sr2lnkrtTuAsTD12Out c jFR jPOOL jPB K PB loc h z B0 pl →
      Sr2lnkrtTuAsTD12Pre c loc h B0 pl → Sr2lnkrtTuAsWP7bLoc c lw loc RECE TUP numI w →
      ∀ loc' : ℕ → ℤ, (∀ x, x ≠ 0 → loc' x = loc x) → ∀ μ', Sr2lnkrtTuExt PB D B0 E μ μ' →
      Sr2lnkrtTuChACHolds μ' (sr2lnkrtTuAsTMDone h z B0 pl done0) →
      (∀ x < pl.nLm * pl.nE + 1, μ' (pl.rz.A + x) =
        sr2lnkrtTuSvC (sr2lnkrtTuGsAd (sr2lnkrtTuAsTLRowOf pl) pl.nLm pl.nE)
          (fun i => ((sr2lnkrtTuAsTLRowOf pl i 2 : ℕ) : ℤ)) (fun _ => 0) pl.nE x) →
      ∃ (tgt : ℕ → ℤ) (known : List ℕ) (Pbe : ℤ → (ℕ → ℤ) → Prop),
        (∀ x ∈ known, loc' x = tgt x) ∧ sr2lnkrtTuAsTDPOk lim tgt μ' fl known ∧
        (∀ j ∈ jsBe, j ∈ fl.map Prod.fst ++ known) ∧
        Meets lim P' pBe (d + 1) (jsBe.map tgt) μ' Tbe Pbe ∧ (∀ r μ'', Pbe r μ'' → R r μ'')) :
    Sr2lnkrtTuAsWP7bBackEnd lim P' d μ c jFR jPOOL jPB K PB D B0 E lw RECE TUP numI w h z pl done0
      (sr2lnkrtTuAsTP6Fin fl pBe jsBe) (sr2lnkrtTuAsTDPCost fl + (jsBe.length + 2 + Tbe))
      (fun σ => R (σ.loc 0) σ.mem) :=
  ⟨fun loc hOut hPre hL loc' hc μ' hx hh hfa => by
    obtain ⟨tgt, known, Pbe, hg, hok, hjs, hm, hp⟩ := FD loc hOut hPre hL loc' hc μ' hx hh hfa
    exact sr2lnkrtTuAsTP6_fin_meets hg hok hjs hm hp hd⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

/-- TP15's `Rest` with the IB `nT+1` set (`K3`) before the IB call; the IB call locals are `WP1cJsIB c K3 jPB`. -/
def sr2lnkrtTuAsWP1cRest (Wc c M pdiv ppv pO pFr pB pIB K K2 K3 jPB jPOOL : ℕ) (jsFr jsB : List ℕ)
    (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn) (tailS : Stmt) : Stmt :=
  sr2lnkrtTuAsTDQPro c M pdiv ppv pO ;; (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTP12Sets c K2) ;;
      (sr2lnkrtTuAsTDCall pFr jsFr ;;
      (sr2lnkrtTuAsTDQP2 (c + 25) ;; (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTP13BSets c jPOOL K3) ;;
      (sr2lnkrtTuAsTDCall pB jsB ;; (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc) ;;
      (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsWP1cIBSet c K3 Wc) ;;
      (sr2lnkrtTuAsTDCall pIB (sr2lnkrtTuAsWP1cJsIB c K3 jPB) ;; (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTDQUSets c u.nGc) ;;
      (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTD12Sets c K) ;; tailS))))))))))

/-- The loader of the package (TP16d). -/
abbrev sr2lnkrtTuAsWP1cLd (c iE ne np cE dE sb : ℕ) : Stmt := sr2lnkrtTuAsTP16Ld c iE ne np cE dE sb

/-- **The prologue bundle** (all hypotheses of `sr2lnkrtTuAsWP1c_meets`). -/
structure Sr2lnkrtTuAsWP1cPro
    (lim : Limits)
    (P' : Program)
    (d : ℕ)
    (μ loc : ℕ → ℤ)
    (Wc c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv : ℕ)
    (ePV : Sr2lnkrexE)
    (EDG nE CLS nT TUP N B0 : ℕ)
    (z : Sr2lnkrtTuSz)
    (pFr pB pIB : ℕ)
    (Tfr Tb Tib : ℕ)
    (Mfr Mb Mt Mu : (ℕ → ℤ) → Prop)
    (q : Sr2lnkrtTuAsTDQTIn)
    (FiIB : ℕ)
    (u : Sr2lnkrtTuAsTDQUIn)
    (PB D E : ℕ)
    (done0 : List Sr2lnkrtTuChATab)
    (numR' numJ' nPv' : ℕ)
    (jFR jPOOL jPB K FR POOL : ℕ)
    (h : Sr2lnkrtTuHv)
    (pl : Sr2lnkrtTuTLPl numR' numJ' nPv')
    (K2 K3 hb : ℕ)
    (Q0 : Sr2lnkrtTuAsTLFDat)
    (qf : ℕ → ℕ)
    : Prop where
  hpd : P'[pdiv]? = some (sr2lnkrtTuAsTDPDivBody iDiv iPow iLog)
  hpp : P'[ppv]? = some (sr2lnkrexBody 3 2 iDiv iPow iLog ePV)
  hdiv : P'[iDiv]? = some srDivNatBody
  hpow : P'[iPow]? = some paPow2Body
  hlog : P'[iLog]? = some srLog2Body
  h2 : μ (P + (M + 2)) = t
  h3 : μ (P + (M + 3)) = Kc
  h9 : μ (P + (M + 9)) = nTg
  h11 : μ (P + (M + 11)) = nF
  h14 : μ (P + (M + 14)) = nB
  hpa : μ (P + 3) = PA
  hs : P + (M + 14) < lim.space
  hw0 : ((P + (M + 14) : ℕ) : ℤ) ≤ lim.word
  hwt : (t : ℤ) ≤ lim.word
  hwK : (Kc : ℤ) ≤ lim.word
  hwT : (nTg : ℤ) ≤ lim.word
  hwF : (nF : ℤ) ≤ lim.word
  hwB : ((3 * nB : ℕ) : ℤ) ≤ lim.word
  hwA : (PA : ℤ) ≤ lim.word
  hnF : 1 ≤ nF
  hnP : 1 ≤ nP
  hPA : 1 ≤ PA
  hnJ : (numJ : ℤ) ≤ lim.word
  hnPw : (nP : ℤ) ≤ lim.word
  hpO : (pO : ℤ) ≤ lim.word
  hScr : (Scr : ℤ) ≤ lim.word
  hW1 : ((16 * (nTg + nF + 2) : ℕ) : ℤ) ≤ lim.word
  hW2 : ((16 * (numJ + nP + 2) : ℕ) : ℤ) ≤ lim.word
  hw1 : (((numJ / nP + 1) * PA : ℕ) : ℤ) ≤ lim.word
  hw2 : ((nF * (nTg / nF) : ℕ) : ℤ) ≤ lim.word
  hw3 : ((numJ / nP + 1 : ℕ) : ℤ) ≤ lim.word
  hw4 : (2 : ℤ) ≤ lim.word
  hsp : Scr + (3 + sr2lnkrtTuAsTDPDivD) ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hd : d + 1 < lim.depth
  hG : ∀ μ'' : ℕ → ℤ, (∀ a < Scr, μ'' a = μ a) → Sr2lnkrexG lim.word lim.space Scr Dpv (sr2lnkrtEdIn Scr [(P : ℤ), t, Scr] μ'') ePV [P, t, Scr] PV Tpv
  hD : 3 + sr2lnkrexDep ePV ≤ Dpv
  /-- WP1e: the division window lies in the PV window -/
  hDdiv : 3 + sr2lnkrtTuAsTDPDivD ≤ Dpv
  hspP : Scr + Dpv ≤ lim.space
  hin : ∀ i < 4, loc (c + i) = (sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA).getD i 0
  hz1 : z.nT = nT
  hz2 : z.nE = nE
  hz3 : z.nW = 3 * nB
  hz7 : z.nInv = (numJ / nP + 1) * PA
  hz8 : z.nI = nTg / nF
  hz9 : z.nMK = nF * (nTg / nF)
  hB0 : B0 = TUP + 1 + 16 * nT
  hwL : (sr2lnkrtTuLayEnd B0 z : ℤ) ≤ lim.word
  h16 : (16 : ℤ) ≤ lim.word
  hlE : loc (c + 19) = EDG
  hlU : loc (c + 23) = TUP
  hlN : loc (c + 24) = N
  h1 : 1 ≤ EDG
  hEs : EDG < lim.space
  hCs : CLS < lim.space
  hw1' : (1 : ℤ) ≤ lim.word
  hwE : (EDG : ℤ) ≤ lim.word
  hE : μ EDG = nE
  hC : μ (EDG - 1) = CLS
  hT : μ CLS = nT
  hwnE : (nE : ℤ) ≤ lim.word
  hwC : (CLS : ℤ) ≤ lim.word
  hwT' : (nT : ℤ) ≤ lim.word
  hEDs : EDG < Scr
  hCLSs : CLS < Scr
  c0 : 0 < c
  /-- WP1e: needed for `hkeep` (local 4 lies below the base `c`) -/
  hc4 : 4 < c
  hMfr : ∀ μ1 : ℕ → ℤ, (∀ a, (a < Scr ∨ Scr + Dpv ≤ a) → μ1 a = μ a) → Mfr μ1
  hMb : ∀ μ2, Mb μ2 → μ2 (sr2lnkrtTuLayOW B0 + z.nT) = z.totW ∧ μ2 (sr2lnkrtTuLayON B0 z + z.nT) = z.totN ∧ μ2 (sr2lnkrtTuLayOJ B0 z + z.nT) = z.totJ
  hspO : sr2lnkrtTuLayOJ B0 z + z.nT < lim.space
  hIB : ∀ μ3, Mt μ3 → ∀ args : List ℤ, Sr2lnkrtTuAsWP8IBArgs q.ibA (nT + 1) B0 PB [q.ibA, pl.CRa, q.nlA] args →
    Meets lim P' pIB (d + 1) args μ3 Tib (fun r μ4 => r = 0 ∧ Mu μ4)
  hqJ : q.numJ = numJ
  hqK : q.Kc = Kc
  hqG : q.nTg = nTg
  hqP : q.PA = PA
  hqI : q.nI = nTg / nF
  hqT : q.nT = z.nT
  hqE : q.nE = z.nE
  hqOJ : q.OJ = sr2lnkrtTuLayOJ B0 z
  hqJO : q.JOF = sr2lnkrtTuLayJOF B0 z
  hqV : q.VOF = sr2lnkrtTuLayVOF B0 z
  hqR : q.RCL = sr2lnkrtTuLayRCL B0 z
  hqEnd : q.End = sr2lnkrtTuLayEnd B0 z
  hin0 : ∀ k ∈ [125, 126, 127, 128, 129, 130, 131, 132, 162], loc (c + k) = sr2lnkrtTuAsTDQTVals q k
  hzI : ∀ x, c + 85 ≤ x → x < c + 170 → (∀ k ∈ [125, 126, 127, 128, 129, 130, 131, 132, 162], x ≠ c + k) → loc x = 0
  hwT0 : (q.sigA : ℤ) ≤ lim.word
  hwT1 : ((q.EO + q.numR : ℕ) : ℤ) ≤ lim.word
  hwT2 : ((q.LO + q.numRJ : ℕ) : ℤ) ≤ lim.word
  hwD : (q.DD : ℤ) ≤ lim.word
  hnGq0 : (q.nGc : ℤ) ≤ lim.word
  hW3 : ((3 * q.Wc : ℕ) : ℤ) ≤ lim.word
  hnI : (q.numJ : ℤ) + 1 ≤ lim.word
  hs1 : q.EO + q.numR < lim.space
  hs2 : q.LO + q.numRJ < lim.space
  hMt : ∀ μ3, Mt μ3 → μ3 (q.EO + q.numR) = q.psEIc ∧ μ3 (q.LO + q.numRJ) = q.lvN
  hu : u = ⟨q.nTg, q.nI, q.nT, q.nE, q.nGc, q.sigA, q.ibA, FiIB, q.lamB⟩
  hwu : ((u.rzA + (u.nI * u.nE + 1) : ℕ) : ℤ) ≤ lim.word
  hnGu : (u.nGc : ℤ) ≤ lim.word
  hsu : u.ibA + u.nT < lim.space
  hwau : ((u.ibA + u.nT : ℕ) : ℤ) ≤ lim.word
  hibu : u.ibA + u.nT ≤ u.sigA
  hMu : ∀ μ4, Mu μ4 → μ4 (u.ibA + u.nT) = u.FiIB ∧ Sr2lnkrtTuExt PB D B0 E μ μ4 ∧ Sr2lnkrtTuChACHolds μ4 done0
  hhdef : h = { sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR with ex := sr2lnkrtTuAsWP1cEx Wc pl.ID z N nE EDG CLS (nTg / nF) nP pO q u }
  hzg : z.nTg = nTg
  hFRv : loc jFR = FR
  hPOv : loc jPOOL = POOL
  hPBv : loc jPB = PB
  hjF : 0 < jFR ∧ (jFR < c ∨ c + 170 ≤ jFR)
  hjO : 0 < jPOOL ∧ (jPOOL < c ∨ c + 170 ≤ jPOOL)
  hjB : 0 < jPB ∧ (jPB < c ∨ c + 170 ≤ jPB)
  hK : c + 170 ≤ K
  hFK : jFR < K
  hOK : jPOOL < K
  hBK : jPB < K
  hTie : Sr2lnkrtTuAsTD12Pre c (sr2lnkrtTuAsASMIIdeal c q u B0 (sr2lnkrtTuLayOW B0) pl.ID pl.CRa pl.CJa) h B0 pl
  hK2 : c + 170 ≤ K2
  hK3 : c + 170 ≤ K3
  hjK2 : jFR < K2 ∧ jPOOL < K2 ∧ jPB < K2
  hjK3 : jFR < K3 ∧ jPOOL < K3 ∧ jPB < K3
  hzS : ∀ i < 30, i ∉ sr2lnkrtTuAsTDQKnown → loc (c + 55 + i) = 0
  hbL0 : ∀ i < 30, 0 ≤ (sr2lnkrtTuAsTDPLayVals B0 (sr2lnkrtTuAsTP13z0 z)).getD i 0 ∧ (sr2lnkrtTuAsTDPLayVals B0 (sr2lnkrtTuAsTP13z0 z)).getD i 0 + 16 ≤ lim.word
  hbCh : ((sr2lnkrtTuChAE B0 z : ℕ) : ℤ) ≤ lim.word
  hbIW : ((z.nI * z.totW : ℕ) : ℤ) ≤ lim.word
  hbJ : (z.totJ : ℤ) ≤ lim.word
  hFr : ∀ μ1, Mfr μ1 → ∀ args : List ℤ, Sr2lnkrtTuAsTP12FrOk PB B0 EDG (sr2lnkrtTuAsTP13z0 z) (sr2lnkrtTuAsTLFL B0 (sr2lnkrtTuAsTP13z0 z) (sr2lnkrtTuAsTP13h0 B0 z P t Kc FR nF nB PV PA numJ nP EDG POOL q.numR (sr2lnkrtTuAsTP13Ex0 N nE EDG CLS (nTg / nF) nP pO)) hb Q0 qf) args → Meets lim P' pFr (d + 1) args μ1 Tfr (fun r μ2 => r = 0 ∧ Mb μ2)
  hB : ∀ μ2, Mb μ2 → ∀ args : List ℤ, Sr2lnkrtTuAsTP12BOk PB B0 z (sr2lnkrtTuAsTP13hB B0 z P t Kc FR nF nB PV PA numJ nP EDG POOL q.numR (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z))) numJ nP PA POOL args → Meets lim P' pB (d + 1) args μ2 Tb (fun r μ3 => r = 0 ∧ Mt μ3)
  hbA : ∀ i < 19, 0 ≤ (sr2lnkrtTuAsTDPA19 P numJ nP Scr t Kc nTg nF nB PA PV).getD i 0 ∧ (sr2lnkrtTuAsTDPA19 P numJ nP Scr t Kc nTg nF nB PA PV).getD i 0 + 16 ≤ lim.word
  hbX : (EDG : ℤ) + 16 ≤ lim.word ∧ (nE : ℤ) + 16 ≤ lim.word ∧ (CLS : ℤ) + 16 ≤ lim.word ∧ (nT : ℤ) + 16 ≤ lim.word ∧ (TUP : ℤ) + 16 ≤ lim.word ∧ (N : ℤ) + 16 ≤ lim.word
  hwWc : (Wc : ℤ) ≤ lim.word
  hbNW : ((z.nW * Wc : ℕ) : ℤ) + 16 ≤ lim.word
  /-- ASM-I: the ID address `DWE + nE*nW` and the CRa/CJa relations (c+54, c+61, c+62 overwrite in the IB set block) -/
  hID : (pl.ID : ℤ) = (sr2lnkrtTuAsTDPLayVals B0 z).getD 20 0 + (sr2lnkrtTuAsTDPLayVals B0 z).getD 2 0 * (sr2lnkrtTuAsTDPLayVals B0 z).getD 3 0
  hCR : pl.CRa = pl.ID + (nT + 1)
  hCJ : pl.CJa = pl.ID + (3 * nT + 1)
  hbID : (pl.ID : ℤ) + (5 * (nT : ℤ) + 2) + 16 ≤ lim.word
  hbL : ∀ i < 30, 0 ≤ (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 ∧ (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 + 16 ≤ lim.word
  hbEx : ∀ i, i ≠ 13 → i ≠ 14 → i ≠ 16 → i ≠ 17 → ((sr2lnkrtTuAsTDQEx N nE EDG CLS (nTg / nF) nP pO q u i : ℕ) : ℤ) + 16 ≤ lim.word
  hbT : ∀ k, k ≠ 126 → k ≠ 128 → k ≠ 129 → k ≠ 69 → k ≠ 71 → k ≠ 72 → 0 ≤ sr2lnkrtTuAsTDQTVals q k ∧ sr2lnkrtTuAsTDQTVals q k + 16 ≤ lim.word
  hbU : ∀ k, 0 ≤ sr2lnkrtTuAsTDQUVals u k ∧ sr2lnkrtTuAsTDQUVals u k + 16 ≤ lim.word
  p1 : ((q.nGc * q.nT : ℕ) : ℤ) ≤ lim.word
  p2 : ((8 * q.nT : ℕ) : ℤ) ≤ lim.word
  p3 : ((4 * u.FiIB : ℕ) : ℤ) ≤ lim.word
  p4 : ((8 * q.nE : ℕ) : ℤ) ≤ lim.word
  p5 : ((9 * q.nE : ℕ) : ℤ) ≤ lim.word
  p6 : ((q.nI * q.nE + 1 : ℕ) : ℤ) ≤ lim.word


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

/-- The sound front-start predicate (main's decision A): `μ1` agrees with `μ` outside the PV scratch window. -/
def sr2lnkrtTuAsWP1cMfrDef (μ : ℕ → ℤ) (Scr Dpv : ℕ) : (ℕ → ℤ) → Prop :=
  fun μ1 => ∀ a, (a < Scr ∨ Scr + Dpv ≤ a) → μ1 a = μ a

/-- **ALL residuals of one run of the wTups body** (TP4's `Sys` adapted to the TP13 prologue and the concrete loader).
`Ld` is concrete (`TP15Ld`); `hld` is its correctness statement (TP16). -/
structure Sr2lnkrtTuAsWP1cRes (lim : Limits) (P' : Program) (d : ℕ) (μ0 : ℕ → ℤ) (args : List ℤ)
    (R : ℤ → (ℕ → ℤ) → Prop) (T0 i : ℕ) : Type where
  /-- `Γ.nktW`, the program numeral of the `ex 54` set -/
  Wc : ℕ
  loc : ℕ → ℤ
  μ1 : ℕ → ℤ
  c : ℕ
  M : ℕ
  P : ℕ
  numJ : ℕ
  nP : ℕ
  pO : ℕ
  Scr : ℕ
  t : ℕ
  Kc : ℕ
  nTg : ℕ
  nF : ℕ
  nB : ℕ
  PA : ℕ
  PV : ℕ
  pdiv : ℕ
  ppv : ℕ
  iDiv : ℕ
  iPow : ℕ
  iLog : ℕ
  Dpv : ℕ
  Tpv : ℕ
  ePV : Sr2lnkrexE
  EDG : ℕ
  nE : ℕ
  CLS : ℕ
  nT : ℕ
  TUP : ℕ
  N : ℕ
  B0 : ℕ
  z : Sr2lnkrtTuSz
  pFr : ℕ
  pB : ℕ
  pIB : ℕ
  Tfr : ℕ
  Tb : ℕ
  Tib : ℕ
  Mfr : (ℕ → ℤ) → Prop
  Mb : (ℕ → ℤ) → Prop
  Mt : (ℕ → ℤ) → Prop
  Mu : (ℕ → ℤ) → Prop
  q : Sr2lnkrtTuAsTDQTIn
  FiIB : ℕ
  u : Sr2lnkrtTuAsTDQUIn
  PB : ℕ
  D : ℕ
  E : ℕ
  done0 : List Sr2lnkrtTuChATab
  numR' : ℕ
  numJ' : ℕ
  nPv' : ℕ
  jFR : ℕ
  jPOOL : ℕ
  jPB : ℕ
  K : ℕ
  FR : ℕ
  POOL : ℕ
  h : Sr2lnkrtTuHv
  pl : Sr2lnkrtTuTLPl numR' numJ' nPv'
  K2 : ℕ
  K3 : ℕ
  hb : ℕ
  Q0d : Sr2lnkrtTuAsTLFDat
  qf : ℕ → ℕ
  Zb : ℕ
  Λ : Sr2lnkrexrL
  ks : ℕ → ℕ
  dg : ℕ → ℕ
  Dm : ℕ
  pS : ℕ
  pG : ℕ
  fin : Stmt
  Tld : ℕ
  Tfin : ℕ
  cP : ℕ
  cF : ℕ
  Zc : ℕ
  Y1 : ℕ
  Q0 : ℕ
  nU : ℕ
  mE : ℕ
  nSE : ℕ
  nE2 : ℕ
  mL : ℕ
  nSL : ℕ
  nI : ℕ
  nT2 : ℕ
  cR : ℕ → ℕ
  cJ : ℕ → ℕ
  /-- loader parameters (`ne = es.length`, `np`, wEdges bound constants) -/
  iE : ℕ
  ne : ℕ
  np : ℕ
  cE : ℕ
  dE : ℕ
  sb : ℕ
  /-- WP7b back-end data: `RECE` (Ed out base, local `c+19`), `numI` (`c+162`), `w` (`lw = 4` holds `2^w`) -/
  RECE : ℕ
  numI : ℕ
  w : ℕ
  /-- the IB-stage input tables (`Mt` carries `ChACHolds μ3 doneIB`) -/
  doneIB : List Sr2lnkrtTuChATab
  /-- dummy placed lists and tail index lists of the uniform tail statement -/
  Lp1 : List Sr2lnkrtTuChAStg
  Lp2 : List Sr2lnkrtTuChAStg
  J1 : List (List ℕ)
  /-- **loader correctness** (TP16): see the TP15a docstring -/
  hld : Ends lim P' d (sr2lnkrtTuAsWP1cLd c iE ne np cE dE sb) ⟨Light.frame args, μ0⟩ Tld (fun σ => σ = ⟨loc, μ1⟩)
  hcode : P'[i]? = some (sr2lnkrtTuAsWP1cLd c iE ne np cE dE sb ;; sr2lnkrtTuAsWP1cRest Wc c M pdiv ppv pO pFr pB pIB K K2 K3 jPB jPOOL
    (sr2lnkrtTuAsTP15JsFr c jFR jPOOL jPB K2 B0 P t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q)
    (sr2lnkrtTuAsTP15JsB c jFR jPOOL jPB K3 B0 P t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q) q u
    (sr2lnkrtTuAsTP15TailS pS pG Lp1 Lp2 J1 (sr2lnkrtTuAsTD12JS K)
      (sr2lnkrtTuAsTD11J c jFR jPOOL jPB K sr2lnkrtTuAsTD11KdL2 26) (sr2lnkrtTuAsTD12JG c jFR jPOOL jPB K) fin))
  /-- the tail equation (`TP15_tail_eq` hypotheses) -/
  hp1 : (sr2lnkrtTuTLL1 h z B0 pl).map Sr2lnkrtTuChAStg.p = Lp1.map Sr2lnkrtTuChAStg.p
  hp2 : (sr2lnkrtTuTLL2 B0 pl).map Sr2lnkrtTuChAStg.p = Lp2.map Sr2lnkrtTuChAStg.p
  hJ1 : J1 = sr2lnkrtTuAsTD11J c jFR jPOOL jPB K (sr2lnkrtTuAsTD11KdL1 h pl) 0
  PR : Sr2lnkrtTuAsWP1cPro lim P' d μ1 loc Wc c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv ePV EDG nE CLS nT TUP N B0 z pFr pB pIB Tfr Tb Tib Mfr Mb Mt Mu q FiIB u PB D E done0 numR' numJ' nPv' jFR jPOOL jPB K FR POOL h pl K2 K3 hb Q0d qf
  TL : Sr2lnkrtTuAsTP15Tail lim P' d h z PB D B0 E Zb μ1 done0 Λ ks dg Dm pl pS pG
  BE : Sr2lnkrtTuAsWP7bBackEnd lim P' d μ1 c jFR jPOOL jPB K PB D B0 E 4 RECE TUP numI w h z pl done0 fin Tfin
    (fun σ => R (σ.loc 0) σ.mem)
  /-- `Mt` carries the IB input tables -/
  mtIn : ∀ μ3, Mt μ3 → Sr2lnkrtTuChACHolds μ3 doneIB
  /-- scratch window `[Scr, Scr+Dpv)` lies in `[PB, PB+D)` (`Scr = PB + np`); WP4 supplies (used by WP8's `hFo`) -/
  hDpv : np + Dpv ≤ D
  /-- `TP14`'s depth premise `hd4` -/
  hd4 : d + 4 < lim.depth
  /-- the tail-end locals of the loader post (`WP7b_loader` instance) -/
  hLoc0 : Sr2lnkrtTuAsWP7bLoc c 4 loc RECE TUP numI w
  BC : Sr2lnkrtTuAsTP15BeCount nU mE nSE nE2 mL nSL nI nT2 (Zc * Y1) Q0 cR cJ
  hY1 : 1 ≤ Y1
  TM : Sr2lnkrtTuAsTP15Time (Tld + sr2lnkrtTuAsTP4Tpro nTg nF numJ nP Tpv + 3180)
    ((sr2lnkrtTuAsTP15JsFr c jFR jPOOL jPB K2 B0 P t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q).length + 2 + Tfr)
    (((sr2lnkrtTuAsTP15JsB c jFR jPOOL jPB K3 B0 P t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q).length + 2 + Tb) +
      ((sr2lnkrtTuAsWP1cJsIB c K3 jPB).length + 2 + Tib)) (sr2lnkrtTuAsTMT PB h z B0 pl Tfin) Tfin
    (sr2lnkrtTuBeT nU mE nSE nE2 mL nSL nI cR cJ nT2) ((Zc + 1) * (Y1 * Q0)) cP cF
  habs : (cP + cF + 102648) * ((Zc + 1) * (Y1 * Q0)) ≤ T0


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
# WP7b-b: the BI5 hypothesis bundle, the tail-end facts and the primed `Res` (`ModSr2LayNestedKindRamTuAsWP7bb`)

Prefix `sr2lnkrtTuAsWP7b`. Agent WP7b, 2026-12-24.

## EXACT STATEMENTS
* `Sr2lnkrtTuAsWP7bBI` : the hypotheses of `sr2lnkrtTuBeIn_of` (BI5) that are NOT derived here, as one structure (field names = BI5 binder names). `hh` (= `ChACHolds` from the run, `AsBITabs = TMDone` by `rfl`), `hRzn` (from `hLay.2`),
  `hpost` (the scatter hypothesis `hfa`) are derived in `_hin`. SOURCES of the fields:
  - `hLay, hER, hTUP, hnT, hox, hst, hphc, hloc, hlvc, hDUMJ, hSG, hRz, hpop, hcr, hcj, hOW(+ow nT), hsigLen, hSigV` : placement ties of `pl` (NU5 `AsNU5Pl` ties, `NU9` `num.lay`/`tt`/`sig`, WP5 `PL1`): `hLay = Num.lay`; `hER` = `E + 1 = EDG` space budget (WP4); `hTUP` from `B0 = TUP+1+16 nT`.
  - `hxq hX hOK hun hmonoS hnL hcls hψ` : sorted listing (sort contract `sr2lnkrtTuSort`, NU5/NU10, `Sr2ltmLabOK`).
  - `hRzn` etc numerics `hIW h2W hRw hnI hItW hshlt hshR hR0W hedW hsmall` : WP4 word bounds (`≤ lim.word` via `need.word`), `hshR` lab/shift tie (NU10 `_itm`).
  - `hcols` : chain-B JOF cells (TT1b / TQ3c post).
* `_hin` : `BI -> ChACHolds (TMDone) -> scatter -> ∃ ed lo hi lv ph RB SB JOF SIG, BeIn ..` (the `hin` field of the Fact).
* `Sr2lnkrtTuAsWP7bAddr` : address/word bounds for the two loads `OW[nT]`, `Sb[nT]`.
* `_fact` : `TD12Pre`, `Loc`, frame, `BI`, `Addr`, table facts => `Sr2lnkrtTuAsWP7Fact` for the concrete BI5 instantiation.
* `Sr2lnkrtTuAsWP7bSpace` = the fields `hat hd4 hS hsp hkb hlw` of `Sr2lnkrtTuAsWP7bRes` (WP4: `hsp : TlFr .. <= lim.space`; code placement `hat` from WP1) and `hB : Tend <= TUP + bnd` (argument of `_hR`). They stay fields/hypotheses.
* `Sr2lnkrtTuAsWP7bRes`, `sr2lnkrtTuAsWP7b_be'` : primed `Res` (`fact` additionally takes `TD12Pre` and `Loc` at `loc`) and the primed `BE : Sr2lnkrtTuAsWP7bBackEnd` (needs `d+1+4 < depth`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

section bi

variable {numR numI numJ w nPv : ℕ}

/-- The BI5 hypotheses not derived in `_hin` (see the file docstring for sources). -/
structure Sr2lnkrtTuAsWP7bBI (lim : Limits) {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
    (csr : SrListCsr inst μ0) (rd : Sr2lcRd numI w) (ξ ψ : ℕ → ZMod (2 ^ w))
    (h : Sr2lnkrtTuHv) (B0 E RECE TUP : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) (xs : ℕ → Sr2lcEdge numR numJ nPv) (μ : ℕ → ℤ) : Prop where
  hLay : Sr2lnkrtTuTLLay h B0 E pl
  hER : E ≤ RECE
  hTUP : TUP + 1 + 16 * pl.lab.nT ≤ B0 + sr2lnkrtTuLayK
  hnT : h.nT = pl.lab.nT
  hox : pl.ox.nJ = numR + 1
  hst : pl.st.nJ = numJ ∧ pl.psST.c = numI
  hphc : pl.ph.nC = pl.cZ ∧ pl.cZ + 1 ≤ pl.psPH.c
  hloc : pl.lo.nC = numR * numJ + 1 ∧ pl.psLO.c = numR * numJ + 3
  hlvc : pl.lv'.nC = csr.lOff (numR * numJ) ∧ csr.lOff (numR * numJ) ≤ pl.psLV.c
  hDUMJ : pl.DUMJ = numR * numJ + 1
  hSG : pl.tt.SG = pl.sig.A
  hyEI : ∀ q < pl.psEI.c, pl.ei.y q = (rd.eI q).val
  hyED : ∀ q < pl.psEI.c, pl.ed.y q = (rd.eD q).val
  hyOX : ∀ f ≤ numR, pl.ox.y 0 f = rd.eOff f
  hySt : ∀ (i : Fin numI) (j : Fin numJ), pl.st.y i.val j.val = (inst.T i j).val
  hyLO : ∀ p ≤ numR * numJ, (pl.lo.y p : ℤ) = μ0 (csr.L_OFF + p)
  hyLV : ∀ p < csr.lOff (numR * numJ), (pl.lv'.y p : ℤ) = μ0 (csr.L_VAL + p)
  hyPH : ∀ c < pl.cZ, pl.ph.y c = (ξ c).val
  hEoffM : ∀ x < numR, rd.eOff x ≤ rd.eOff (x + 1)
  hEoffB : ∀ x ≤ numR, rd.eOff x ≤ pl.psEI.c
  h0 : rd.eOff 0 = 0
  hLR : Sr2lkrtLR csr
  hxq : ∀ q < pl.nE, pl.ER[q]? = some (xs q)
  hX : Sr2lnkrtTuFeX inst pl.π pl.F pl.lab xs pl.nE
  hOK : Sr2ltmLabOK inst pl.π pl.F pl.lab
  hun : ∀ τ, pl.lab.un τ = true
  hmonoS : ∀ q q', q ≤ q' → q' < pl.nE → sr2lnkrtTuFeK pl.lab (xs q) ≤ sr2lnkrtTuFeK pl.lab (xs q')
  hnL : ∀ x ∈ sr2lcEdges inst pl.π pl.F, pl.lab.nLab (pl.lab.etup x) ≤ pl.nLm
  hcls : ∀ q < pl.nE, (pl.F.cls ((xs q).1, pl.π (xs q).2.1)).val < pl.cZ
  hψ : ψ pl.cZ = 0
  hRz : pl.R0 = pl.rz.A
  hIW : ((numI * 2 ^ w : ℕ) : ℤ) ≤ lim.word
  h2W : 2 * ((2 ^ w : ℕ) : ℤ) ≤ lim.word
  hRw : (numR : ℤ) ≤ lim.word ∧ (numJ : ℤ) ≤ lim.word
  hnI : (numI : ℤ) ≤ lim.word
  hItW : ∀ u < sr2lnkrtTuFiIB pl.lab pl.lab.nT, ∀ f < 4, (sr2lnkrtTuFiIt pl.lab pl.sh pl.lab.nT u f : ℤ) ≤ lim.word
  hshlt : ∀ τ ρ g, pl.sh τ ρ g < 2 ^ w
  hshR : ∀ τ < pl.lab.nT, ∀ ρ < pl.lab.cR τ, ∀ g < pl.lab.nLab τ, (pl.lab.vOf τ ρ g).isSome →
    ((pl.sh τ ρ g : ℕ) : ZMod (2 ^ w)) = sr2ltmShR ξ pl.lab τ ρ g
  hR0W : ∀ q < pl.nE, ((pl.R0 + pl.nLm * q : ℕ) : ℤ) ≤ lim.word
  hedW : ∀ q < pl.nE, ∀ f < 9, ((sr2lnkrtTuAsBIed pl q f : ℕ) : ℤ) ≤ lim.word
  hpop : ∀ τ < pl.lab.nT, pl.lab.pop τ = (if (if pl.bb τ then 1 else 0) = 0 then pl.tt.pIn else pl.tt.pOut)
  hcr : ∀ τ < pl.lab.nT, pl.cr τ = pl.lab.cR τ
  hcj : ∀ τ < pl.lab.nT, pl.cj τ = pl.lab.cJ τ
  hOW : ∀ τ < pl.lab.nT, pl.ow τ = sr2lnkrtTuFeRB pl.lab τ
  hsigLen : ∀ τ < pl.lab.nT, (pl.lab.sig τ).length = pl.sig.nG
  hSigV : ∀ τ < pl.lab.nT, ∀ f < pl.sig.nG,
    ((Finset.range pl.sig.N).filter fun p => (pl.sig.Pm τ p && !(if pl.bb τ then pl.sig.E' τ p else pl.sig.T τ p)) &&
      decide ((p / pl.sig.DD) % pl.sig.nG = f)).card = (pl.lab.sig τ).getD f 0
  hsmall : ∀ τ < pl.lab.nT, (pl.lab.pop τ : ℤ) ≤ lim.word ∧ ((pl.lab.sig τ).length : ℤ) ≤ lim.word
  hcols : ∀ τ < pl.lab.nT, TUP + 1 + 16 * pl.lab.nT ≤ pl.tt.JB + pl.oj τ ∧
    pl.tt.JB + pl.oj τ + pl.lab.cJ τ ≤ RECE ∧
    ∀ j < pl.lab.cJ τ, μ (pl.tt.JB + pl.oj τ + j) = (((pl.lab.jOf τ j).elim 0 fun j => j.val + 1 : ℕ) : ℤ)


/-- The `hin` field of the Fact for the concrete BI5 instantiation. -/
theorem sr2lnkrtTuAsWP7b_hin {lim : Limits} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
    (csr : SrListCsr inst μ0) (rd : Sr2lcRd numI w) (ξ ψ : ℕ → ZMod (2 ^ w))
    (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz) (B0 E RECE TUP : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) (xs : ℕ → Sr2lcEdge numR numJ nPv)
    (done0 : List Sr2lnkrtTuChATab) (μ' : ℕ → ℤ)
    (BI : Sr2lnkrtTuAsWP7bBI lim csr rd ξ ψ h B0 E RECE TUP pl xs μ')
    (hh : Sr2lnkrtTuChACHolds μ' (sr2lnkrtTuAsTMDone h z B0 pl done0))
    (hfa : ∀ x < pl.nLm * pl.nE + 1, μ' (pl.rz.A + x) =
      sr2lnkrtTuSvC (sr2lnkrtTuGsAd (sr2lnkrtTuAsTLRowOf pl) pl.nLm pl.nE)
        (fun i => ((sr2lnkrtTuAsTLRowOf pl i 2 : ℕ) : ℤ)) (fun _ => 0) pl.nE x) :
    ∃ (ed : ℕ → ℕ → ℕ) (lo hi : ℕ → ℕ) (lv ph : ℕ → ℤ) (RB SB JOF SIG : ℕ → ℕ),
      Sr2lnkrtTuBeIn lim μ' csr pl.π pl.F rd ξ ψ pl.lab pl.nP
        (sr2lnkrtTuFiIB pl.lab pl.lab.nT) pl.itm.A pl.ox.A pl.ei.A pl.ed.A RECE
        (sr2lnkrtTuFeRB pl.lab pl.lab.nT) (numR + 1) pl.psEI.c (sr2lnkrtTuFiIt pl.lab pl.sh pl.lab.nT)
        pl.nE pl.etA pl.lo.A pl.lv'.A numJ pl.ph.A (sr2lnkrtTuFeSB pl.lab pl.lab.nT) ed lo hi lv ph
        (sr2lnkrtTuFeEnt pl.lab xs pl.nE pl.R0 pl.nLm pl.cZ) pl.tt.A TUP pl.st.A RB SB JOF SIG := by
  have hRzn : pl.rz.A + (pl.nLm * pl.nE + 1) ≤ E :=
    (BI.hLay.2 (pl.rz.A, pl.nLm * pl.nE + 1) (by simp [sr2lnkrtTuTLSlots])).2
  refine ⟨_, _, _, _, _, _, _, _, _, sr2lnkrtTuBeIn_of csr rd ξ ψ h z B0 E RECE TUP pl xs done0 μ' hh BI.hLay BI.hER BI.hTUP
    BI.hnT BI.hox BI.hst BI.hphc BI.hloc BI.hlvc BI.hDUMJ BI.hSG BI.hyEI BI.hyED BI.hyOX BI.hySt BI.hyLO BI.hyLV BI.hyPH
    BI.hEoffM BI.hEoffB BI.h0 BI.hLR BI.hxq BI.hX BI.hOK BI.hun BI.hmonoS BI.hnL BI.hcls BI.hψ BI.hRz hRzn
    (by rw [BI.hRz]; exact hfa) BI.hIW BI.h2W BI.hRw BI.hnI BI.hItW BI.hshlt BI.hshR BI.hR0W BI.hedW BI.hpop BI.hcr BI.hcj
    BI.hOW BI.hsigLen BI.hSigV BI.hsmall BI.hcols⟩


/-- **The tail-end facts** (the `Sr2lnkrtTuAsWP7Fact` of the concrete BI5 instantiation). -/
theorem sr2lnkrtTuAsWP7b_fact {lim : Limits} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
    (csr : SrListCsr inst μ0) (rd : Sr2lcRd numI w) (ξ ψ : ℕ → ZMod (2 ^ w))
    (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz) (B0 E RECE TUP c lw : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) (xs : ℕ → Sr2lcEdge numR numJ nPv)
    (done0 : List Sr2lnkrtTuChATab) (loc loc' μ' : ℕ → ℤ) {R : ℤ → (ℕ → ℤ) → Prop}
    (hpre : Sr2lnkrtTuAsTD12Pre c loc h B0 pl) (hL : Sr2lnkrtTuAsWP7bLoc c lw loc' RECE TUP numI w)
    (hfr : ∀ x, x ≠ 0 → loc' x = loc x)
    (BI : Sr2lnkrtTuAsWP7bBI lim csr rd ξ ψ h B0 E RECE TUP pl xs μ')
    (hh : Sr2lnkrtTuChACHolds μ' (sr2lnkrtTuAsTMDone h z B0 pl done0))
    (hfa : ∀ x < pl.nLm * pl.nE + 1, μ' (pl.rz.A + x) =
      sr2lnkrtTuSvC (sr2lnkrtTuGsAd (sr2lnkrtTuAsTLRowOf pl) pl.nLm pl.nE)
        (fun i => ((sr2lnkrtTuAsTLRowOf pl i 2 : ℕ) : ℤ)) (fun _ => 0) pl.nE x)
    -- the OW table
    (hmOW : (pl.OWa, pl.nOW, pl.ow) ∈ done0) (hnOW : pl.nOW = h.nT + 1)
    (howT : pl.ow pl.lab.nT = sr2lnkrtTuFeRB pl.lab pl.lab.nT)
    -- the SB table (stage `TLRpk` has `z.nT + 1` cells)
    (hzT : z.nT = h.nT)
    (hA7 : |(pl.OWa : ℤ) + (pl.lab.nT : ℤ)| ≤ lim.word ∧ lim.Addr ((pl.OWa : ℤ) + (pl.lab.nT : ℤ)))
    (hA14 : |(pl.sbA : ℤ) + (pl.lab.nT : ℤ)| ≤ lim.word ∧ lim.Addr ((pl.sbA : ℤ) + (pl.lab.nT : ℤ)))
    (hw19 : 1 ≤ lim.word ∧ |(numJ : ℤ) + 1| ≤ lim.word)
    (hRfld : ∀ (r : ℤ) (μ'' : ℕ → ℤ),
      (r = (sr2lnkrtTuAsWP7Tend csr pl.π pl.F rd ξ ψ pl.lab (sr2lnkrtTuFiIB pl.lab pl.lab.nT) RECE
          (sr2lnkrtTuFeRB pl.lab pl.lab.nT) (sr2lnkrtTuFeSB pl.lab pl.lab.nT) (sr2lnkrtTuFiIt pl.lab pl.sh pl.lab.nT)
          (sr2lnkrtTuFeEnt pl.lab xs pl.nE pl.R0 pl.nLm pl.cZ) : ℕ) ∧
        TUP ≤ sr2lnkrtTuAsWP7Tend csr pl.π pl.F rd ξ ψ pl.lab (sr2lnkrtTuFiIB pl.lab pl.lab.nT) RECE
          (sr2lnkrtTuFeRB pl.lab pl.lab.nT) (sr2lnkrtTuFeSB pl.lab pl.lab.nT) (sr2lnkrtTuFiIt pl.lab pl.sh pl.lab.nT)
          (sr2lnkrtTuFeEnt pl.lab xs pl.nE pl.R0 pl.nLm pl.cZ) ∧ (∀ a < TUP, μ'' a = μ' a) ∧
        Sr2TupMemLoc μ'' TUP (sr2lnkrtTuAsWP7Tend csr pl.π pl.F rd ξ ψ pl.lab (sr2lnkrtTuFiIB pl.lab pl.lab.nT) RECE
          (sr2lnkrtTuFeRB pl.lab pl.lab.nT) (sr2lnkrtTuFeSB pl.lab pl.lab.nT) (sr2lnkrtTuFiIt pl.lab pl.sh pl.lab.nT)
          (sr2lnkrtTuFeEnt pl.lab xs pl.nE pl.R0 pl.nLm pl.cZ))
          (sr2ltmTups inst pl.π pl.F rd ξ pl.lab pl.nP)) → R r μ'') :
    Sr2lnkrtTuAsWP7Fact (lim := lim) csr pl.π pl.F rd ξ ψ pl.lab pl.nP
      (sr2lnkrtTuFiIB pl.lab pl.lab.nT) pl.itm.A pl.ox.A pl.ei.A pl.ed.A RECE
      (sr2lnkrtTuFeRB pl.lab pl.lab.nT) (numR + 1) pl.psEI.c (sr2lnkrtTuFiIt pl.lab pl.sh pl.lab.nT)
      pl.nE pl.etA pl.lo.A pl.lv'.A numJ pl.ph.A (sr2lnkrtTuFeSB pl.lab pl.lab.nT)
      (sr2lnkrtTuFeEnt pl.lab xs pl.nE pl.R0 pl.nLm pl.cZ) pl.tt.A TUP pl.st.A c lw loc' μ' R := by
  have hn : h.nT = pl.lab.nT := BI.hnT
  have g : ∀ x, x ≠ 0 → loc' x = loc x := hfr
  -- OW cell
  have cOW : μ' (pl.OWa + pl.lab.nT) = (pl.ow pl.lab.nT : ℤ) :=
    hh _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ hmOW))) pl.lab.nT (by show pl.lab.nT < pl.nOW; omega)
  -- SB cell
  have cSB : μ' (pl.sbA + pl.lab.nT) = ((sr2lnkrtTuFeSB pl.lab pl.lab.nT : ℕ) : ℤ) := by
    have hs : sr2lnkrtTuAsTLRpk z B0 pl.sbP pl.sbA pl.CRa pl.CJa pl.cr pl.cj ∈ (sr2lnkrtTuTLL1 h z B0 pl).dropLast := by
      simp [sr2lnkrtTuTLL1, List.dropLast]
    have this : μ' (pl.sbA + pl.lab.nT) = _ := sr2lnkrtTuAsBI_cell (done := sr2lnkrtTuAsTMDone h z B0 pl done0) hh
      (s := sr2lnkrtTuAsTLRpk z B0 pl.sbP pl.sbA pl.CRa pl.CJa pl.cr pl.cj)
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_reverse.2 hs, rfl⟩))))
      (i := pl.lab.nT) (by simp [sr2lnkrtTuAsTLRpk]; omega)
    rw [this]
    simp only [sr2lnkrtTuAsTLRpk, sr2lnkrtTuXpV, sr2lnkrtTuFeSB]
    push_cast
    exact (Finset.sum_congr rfl fun τ hτ => by
      have := Finset.mem_range.1 hτ
      rw [BI.hcr τ this, BI.hcj τ this])
  refine ⟨?_, ?_, ?_, ?_, ?_, hL.lw2, hL.e19, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hL.tup, hL.nI, ?_, ?_, ?_, hRfld⟩
  · rw [g _ (by omega), hpre.fiib, hn]
  · rw [g _ (by omega), hpre.itmA]
  · rw [g _ (by omega), hpre.oxA]
  · rw [g _ (by omega), hpre.eiA]
  · rw [g _ (by omega), hpre.edA]
  · rw [g _ (by omega), g _ (by omega), hpre.ow, hpre.nT, hn]
    refine ⟨by simpa using hA7.1, by simpa using hA7.2, ?_⟩
    have : ((pl.OWa : ℤ) + (pl.lab.nT : ℤ)) = ((pl.OWa + pl.lab.nT : ℕ) : ℤ) := by push_cast; rfl
    rw [this, Int.toNat_natCast, cOW, howT]
  · rw [g _ (by omega), hpre.nE]
  · rw [g _ (by omega), hpre.etA]
  · rw [g _ (by omega), hpre.loA]
  · rw [g _ (by omega), hpre.lvA]
  · rw [g _ (by omega), hpre.numJ, BI.hst.1]
  · rw [g _ (by omega), hpre.phA]
  · rw [g _ (by omega), g _ (by omega), hpre.sbA, hpre.nT, hn]
    refine ⟨by simpa using hA14.1, by simpa using hA14.2, ?_⟩
    have : ((pl.sbA : ℤ) + (pl.lab.nT : ℤ)) = ((pl.sbA + pl.lab.nT : ℕ) : ℤ) := by push_cast; rfl
    rw [this, Int.toNat_natCast, cSB]
  · rw [g _ (by omega), hpre.nT, hn]
  · rw [g _ (by omega), hpre.ttA]
  · exact ⟨rfl, hw19⟩
  · rw [g _ (by omega), hpre.stA]
  · exact sr2lnkrtTuAsWP7b_hin csr rd ξ ψ h z B0 E RECE TUP pl xs done0 μ' BI hh hfa


theorem sr2lnkrtTuAsWP7b_hR {lim : Limits} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
    (csr : SrListCsr inst μ0) (rd : Sr2lcRd numI w) (ξ ψ : ℕ → ZMod (2 ^ w))
    (RECE TUP B : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) (xs : ℕ → Sr2lcEdge numR numJ nPv) (tups : List (Sr2Tup numR numJ w pl.nP))
    (μinit μ' : ℕ → ℤ) {R : ℤ → (ℕ → ℤ) → Prop}
    (hB : sr2lnkrtTuAsWP7Tend csr pl.π pl.F rd ξ ψ pl.lab (sr2lnkrtTuFiIB pl.lab pl.lab.nT) RECE
          (sr2lnkrtTuFeRB pl.lab pl.lab.nT) (sr2lnkrtTuFeSB pl.lab pl.lab.nT) (sr2lnkrtTuFiIt pl.lab pl.sh pl.lab.nT)
          (sr2lnkrtTuFeEnt pl.lab xs pl.nE pl.R0 pl.nLm pl.cZ) ≤ B)
    (htups : tups = sr2ltmTups inst pl.π pl.F rd ξ pl.lab pl.nP) (hlow : ∀ a < TUP, μ' a = μinit a)
    (hRp : ∀ (r : ℤ) (μ'' : ℕ → ℤ), (∃ TEND : ℕ, r = (TEND : ℤ) ∧ TUP ≤ TEND ∧ TEND ≤ B ∧
      Sr2TupMemLoc μ'' TUP TEND tups ∧ ∀ a < TUP, μ'' a = μinit a) → R r μ'') :
    ∀ (r : ℤ) (μ'' : ℕ → ℤ),
      (r = (sr2lnkrtTuAsWP7Tend csr pl.π pl.F rd ξ ψ pl.lab (sr2lnkrtTuFiIB pl.lab pl.lab.nT) RECE
          (sr2lnkrtTuFeRB pl.lab pl.lab.nT) (sr2lnkrtTuFeSB pl.lab pl.lab.nT) (sr2lnkrtTuFiIt pl.lab pl.sh pl.lab.nT)
          (sr2lnkrtTuFeEnt pl.lab xs pl.nE pl.R0 pl.nLm pl.cZ) : ℕ) ∧
        TUP ≤ sr2lnkrtTuAsWP7Tend csr pl.π pl.F rd ξ ψ pl.lab (sr2lnkrtTuFiIB pl.lab pl.lab.nT) RECE
          (sr2lnkrtTuFeRB pl.lab pl.lab.nT) (sr2lnkrtTuFeSB pl.lab pl.lab.nT) (sr2lnkrtTuFiIt pl.lab pl.sh pl.lab.nT)
          (sr2lnkrtTuFeEnt pl.lab xs pl.nE pl.R0 pl.nLm pl.cZ) ∧ (∀ a < TUP, μ'' a = μ' a) ∧
        Sr2TupMemLoc μ'' TUP (sr2lnkrtTuAsWP7Tend csr pl.π pl.F rd ξ ψ pl.lab (sr2lnkrtTuFiIB pl.lab pl.lab.nT) RECE
          (sr2lnkrtTuFeRB pl.lab pl.lab.nT) (sr2lnkrtTuFeSB pl.lab pl.lab.nT) (sr2lnkrtTuFiIt pl.lab pl.sh pl.lab.nT)
          (sr2lnkrtTuFeEnt pl.lab xs pl.nE pl.R0 pl.nLm pl.cZ))
          (sr2ltmTups inst pl.π pl.F rd ξ pl.lab pl.nP)) → R r μ'' := fun r μ'' hr =>
  hRp r μ'' (sr2lnkrtTuAsWP7_hR_of (csr := csr) (π := pl.π) (F := pl.F) (rd := rd) (ξ := ξ) (ψ := ψ) (lab := pl.lab)
    (nP := pl.nP) (nU := sr2lnkrtTuFiIB pl.lab pl.lab.nT) (RECE := RECE) (nSE := sr2lnkrtTuFeRB pl.lab pl.lab.nT)
    (nSL := sr2lnkrtTuFeSB pl.lab pl.lab.nT) (it := sr2lnkrtTuFiIt pl.lab pl.sh pl.lab.nT)
    (ent := sr2lnkrtTuFeEnt pl.lab xs pl.nE pl.R0 pl.nLm pl.cZ) (TUP := TUP) B tups μinit μ' hB htups hlow r μ'' hr)

end bi

section be

variable {numR numI numJ w nPv : ℕ}

variable {lim : Limits} {P' : Program} {d : ℕ} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
    (csr : SrListCsr inst μ0) (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w)
    (ξ ψ : ℕ → ZMod (2 ^ w)) (lab : Sr2ltmLab numR numJ nPv) (nP : ℕ)
    (nU ITM EOX EI ED RECE nSE nX nEr : ℕ) (it : ℕ → ℕ → ℕ) (nE EDG LOFF LVAL numJ' PH nSL : ℕ)
    (ent : List (Sr2lcEdge numR numJ nPv × ℕ × ℕ × ℕ)) (TT TUP sT : ℕ)

/-- **The residual bundle of the back end** (one named structure for the tail-end facts). -/
structure Sr2lnkrtTuAsWP7bRes {numR2 numJ2 nPv2 : ℕ} (c kb lw pBe jFR jPOOL jPB K PB D B0 E : ℕ) (μ : ℕ → ℤ)
    (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz) (pl : Sr2lnkrtTuTLPl numR2 numJ2 nPv2) (done0 : List Sr2lnkrtTuChATab)
    (R : ℤ → (ℕ → ℤ) → Prop) : Prop where
  hat : ∀ k < 22, P'[pBe + k]? = (sr2lnkrtTuAsPBeBlk pBe)[k]?
  hd4 : d + 1 + 4 < lim.depth
  hS : Std lim
  hsp : sr2lnkrtTuTlFr (sr2lnkrtTuBeF0 RECE (sr2lnkrtTuElList rd it nU).length nSE
      (sr2lnkrtTuLlList csr π F ξ ψ ent).length nSL) numI lab.cR lab.cJ lab.nT ≤ lim.space
  hkb : c + 170 ≤ kb
  hlw : lw < c + 170
  fact : ∀ loc : ℕ → ℤ, Sr2lnkrtTuAsTD12Out c jFR jPOOL jPB K PB loc h z B0 pl →
    Sr2lnkrtTuAsTD12Pre c loc h B0 pl → Sr2lnkrtTuAsWP7bLoc c lw loc RECE TUP numI w →
    ∀ loc' : ℕ → ℤ, (∀ x, x ≠ 0 → loc' x = loc x) → ∀ μ', Sr2lnkrtTuExt PB D B0 E μ μ' →
      Sr2lnkrtTuChACHolds μ' (sr2lnkrtTuAsTMDone h z B0 pl done0) →
      (∀ x < pl.nLm * pl.nE + 1, μ' (pl.rz.A + x) =
        sr2lnkrtTuSvC (sr2lnkrtTuGsAd (sr2lnkrtTuAsTLRowOf pl) pl.nLm pl.nE)
          (fun i => ((sr2lnkrtTuAsTLRowOf pl i 2 : ℕ) : ℤ)) (fun _ => 0) pl.nE x) →
      Sr2lnkrtTuAsWP7Fact (lim := lim) csr π F rd ξ ψ lab nP nU ITM EOX EI ED RECE nSE nX nEr it nE EDG LOFF LVAL numJ' PH nSL ent
        TT TUP sT c lw loc' μ' R

/-- **`BE : BackEnd`** for the concrete `fin`. -/
theorem sr2lnkrtTuAsWP7b_be' {numR2 numJ2 nPv2 : ℕ} {c kb lw pBe jFR jPOOL jPB K PB D B0 E : ℕ} {μ : ℕ → ℤ}
    {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {pl : Sr2lnkrtTuTLPl numR2 numJ2 nPv2} {done0 : List Sr2lnkrtTuChATab}
    {R : ℤ → (ℕ → ℤ) → Prop}
    (W : Sr2lnkrtTuAsWP7bRes (lim := lim) (P' := P') (d := d) csr π F rd ξ ψ lab nP nU ITM EOX EI ED RECE nSE nX nEr it nE EDG
      LOFF LVAL numJ' PH nSL ent TT TUP sT c kb lw pBe jFR jPOOL jPB K PB D B0 E μ h z pl done0 R) :
    Sr2lnkrtTuAsWP7bBackEnd lim P' d μ c jFR jPOOL jPB K PB D B0 E lw RECE TUP numI w h z pl done0
      (sr2lnkrtTuAsTP6Fin (sr2lnkrtTuAsWP7Fl c kb lw) pBe (sr2lnkrtTuAsWP7Js kb))
      (sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsWP7Fl c kb lw) +
        ((sr2lnkrtTuAsWP7Js kb).length + 2 + sr2lnkrtTuAsWP7Tbe csr π F rd ξ ψ lab nU nSE nE nSL it ent))
      (fun σ => R (σ.loc 0) σ.mem) := by
  have hd4 := W.hd4
  have hkb := W.hkb
  refine sr2lnkrtTuAsWP7b_hfin' (by omega) ?_
  intro loc hOut hPre hLoc loc' hc μ' hx hh hfa
  have hF := W.fact loc hOut hPre hLoc loc' hc μ' hx hh hfa
  obtain ⟨ed, lo, hi, lv, ph, RB, SB, JOF, SIG, hin⟩ := hF.hin
  set vals := sr2lnkrtTuAsWP7Vals nU ITM EOX EI ED (2 ^ w) RECE nSE nE EDG LOFF LVAL numJ' PH nSL lab.nT TT TUP numI numJ sT
    with hvals
  have hvl : vals.length = 21 := by simp [hvals, sr2lnkrtTuAsWP7Vals, sr2lnkrtTuBeA]
  set tgt := sr2lnkrtTuAsWP7Tgt kb vals loc' with htgt
  have htg : ∀ i < 21, tgt (kb + i) = vals.getD i 0 := by
    intro i hi
    simp only [htgt, sr2lnkrtTuAsWP7Tgt]
    have h1 : kb ≤ kb + i ∧ kb + i < kb + 21 := And.intro (by omega) (by omega)
    simp [h1]
  have hEok := sr2lnkrtTuAsWP7_E_ok csr π F rd ξ ψ lab nP nU ITM EOX EI ED RECE nSE nX nEr it nE EDG LOFF LVAL numJ' PH nSL ent
    TT TUP sT hF
  have hlt : ∀ x < c + 170, tgt x = loc' x := by
    intro x hx
    simp only [htgt, sr2lnkrtTuAsWP7Tgt]
    have h1 : ¬ (kb ≤ x ∧ x < kb + 21) := by omega
    simp [h1]
  have hm := sr2lnkrtTuAsTP6_be_hm (numR := numR) (numI := numI) (numJ := numJ) (w := w) (nPv := nPv) (lim := lim) (P := P') (pBe := pBe)
    (d := d) W.hat (by omega) W.hS (μ := μ') (inst := inst) (csr := csr) (π := π) (F := F) (rd := rd) (ξ := ξ) (ψ := ψ) (lab := lab)
    (nP := nP) hin W.hsp (jsBe := sr2lnkrtTuAsWP7Js kb) (tgt := tgt) (by rw [sr2lnkrtTuAsWP7_tgt_js kb vals loc' hvl]; rfl)
  refine ⟨tgt, List.range (c + 170), _, fun x hx => (hlt x (List.mem_range.1 hx)).symm, ?_, ?_, hm, ?_⟩
  · refine sr2lnkrtTuAsWP7_pok (List.range (c + 170)) _ _ (fun x hx => hx) ?_ ?_
    · intro p hp x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (by simpa [sr2lnkrtTuAsWP7Fl] using hp : p ∈ (List.range 21).map fun i => (kb + i, sr2lnkrtTuAsWP7E c lw i))
      exact List.mem_range.2 (sr2lnkrtTuAsWP7_vars c lw W.hlw i (List.mem_range.1 hi) x hx)
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (by simpa [sr2lnkrtTuAsWP7Fl] using hp : p ∈ (List.range 21).map fun i => (kb + i, sr2lnkrtTuAsWP7E c lw i))
      have hi' := List.mem_range.1 hi
      obtain ⟨hs1, hv1⟩ := hEok i hi'
      have hcg : ∀ x ∈ sr2lnkrtTuAsTDPVars (sr2lnkrtTuAsWP7E c lw i), tgt x = loc' x := fun x hx =>
        hlt x (sr2lnkrtTuAsWP7_vars c lw W.hlw i hi' x hx)
      refine ⟨sr2lnkrtTuAsTDP_safe_congr hcg hs1, ?_⟩
      show (sr2lnkrtTuAsWP7E c lw i).val ⟨tgt, μ'⟩ = tgt (kb + i)
      rw [sr2lnkrtTuAsTDP_val_congr hcg, hv1, htg i hi']
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
    exact List.mem_append_left _ (List.mem_map.2 ⟨(kb + i, sr2lnkrtTuAsWP7E c lw i), List.mem_map.2 ⟨i, hi, rfl⟩, rfl⟩)
  · intro r μ'' hr
    exact hF.hR r μ'' hr


end be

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
# Nested kind RAM, wTups package: numeric atoms and the copy stages `eiN edN phN loN lvN oxN stN` (`ModSr2LayNestedKindRamTuAsNU2a`)

Prefix `sr2lnkrtTuAsNU2`. Agent NU2.

* `Sr2lnkrtTuAsNU2At`: the atoms (all `8 * count <= Zb`) from the SZ9 counts `Sr2lnkrtTuSzTightD` and `hZ0 : 8 * sr2lcPow C 0 N E <= Zb` (`_at_of`).
* `_cpMk`, `_stMk`: `Sr2lnkrtTuTLCp` / `Sr2lnkrtTuTLSt` from numbers; the loader region is `Src + n <= B0 <= space` (package hypothesis `hloc`).
* `_eiN _edN _phN _loN _lvN _oxN _stN`: the seven stage records from the CSR (`hμ0` from `SrListCsr` fields).
* `_slot`: `hA` from `Sr2lnkrtTuTLLay` slot membership.

## PACKAGE HYPOTHESES (classification; exact statements)
* `hloc`: every input region lies below `B0` and `B0 <= lim.space`: `csr.E_I + eOff numR <= B0`, `csr.E_D + eOff numR <= B0`, `phSrc + nCls <= B0`, `csr.L_OFF + numR*numJ + 1 <= B0`,
  `csr.L_VAL + lOff (numR*numJ) <= B0`, `csr.E_OFF + numR + 1 <= B0`, `csr.T_TAB + numI * numJ <= B0` (Sr2Room / Sr2PoolIn).
* `hw : 2 ^ w <= Zb` (values of `eD`, `ξ`, `T`, `L` are `< 2^w`): NOT derivable from the SZ9 counts (`Sr2TightOrd`: `2^w <= 32 * srExpSizeExact`).
* `hLnn : ∀ p < lOff (numR*numJ), 0 <= μ0 (L_VAL + p)`: FINDING 3 IS NOT PROVABLE from `hl_mem_iff` (a negative cell never equals an `l.val`, the iff is unaffected). Package hypothesis.
* DESIGN CHANGE needed in NU1a `sr2lnkrtTuAsNU1Pl00` (unguarded values are not `<= Zb` for ALL index `i`): `ox.y := fun _ j => if j <= numR then csr.eOff j else 0`,
  `lo.y := fun j => if j <= numR*numJ then csr.lOff j else 0`, `lv'.y := fun p => if p < lOff (numR*numJ) then (μ0 (L_VAL+p)).toNat else 0`. The lemmas here take `y` generic with `hy` on the live range and `hyW`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The atoms (`8 *` count `<= Zb`). -/
structure Sr2lnkrtTuAsNU2At (Zb : ℕ) (z : Sr2lnkrtTuSz) (numR numJ numI nEr nLv nCls : ℕ) : Prop where
  one : 1 ≤ Zb
  nT : 8 * z.nT ≤ Zb
  nEr : 8 * nEr ≤ Zb
  nLv : 8 * nLv ≤ Zb
  nCls : 8 * (nCls + 1) ≤ Zb
  numR2 : 8 * (numR + 2) ≤ Zb
  numRJ : 8 * (numR * numJ + 3) ≤ Zb
  numJ1 : 8 * (numJ + 1) ≤ Zb
  stIJ : 8 * ((numJ + 1) * numI) ≤ Zb

theorem sr2lnkrtTuAsNU2_at_of {N : ℕ} {E : ℚ} {C : ℝ} {z : Sr2lnkrtTuSz} {numR numJ numI nEd nEr nLv nCls nPos nGb nUb capA Zb : ℕ}
    (D : Sr2lnkrtTuSzTightD N E C z numR numJ numI nEd nEr nLv nCls nPos nGb nUb capA)
    (hZ0 : 8 * sr2lcPow C 0 N E ≤ (Zb : ℝ)) :
    Sr2lnkrtTuAsNU2At Zb z numR numJ numI nEr nLv nCls := by
  have key : ∀ x : ℕ, (x : ℝ) ≤ sr2lcPow C 0 N E → 8 * x ≤ Zb := fun x hx => by
    have : (8 * x : ℝ) ≤ Zb := by linarith
    exact_mod_cast this
  exact ⟨by have := key 1 (by simpa using D.one); omega, key _ D.nT, key _ (D.nEr _ le_rfl), key _ (D.nLv _ le_rfl),
    key _ D.nCls, key _ D.numR2, key _ D.numRJ, key _ D.numJ1, key _ D.stIJ⟩


/-- `Sr2lnkrtTuTLCp` from numbers (loader region below `B0`). -/
theorem sr2lnkrtTuAsNU2_cpMk {lim : Limits} {PB D B0 E Zb : ℕ} {μ0 : ℕ → ℤ} {p A nb Src nI nC : ℕ} {y : ℕ → ℕ}
    (hA : B0 + sr2lnkrtTuLayK ≤ A ∧ A + nI ≤ E) (hnb : nI ≤ nb) (hnb1 : 1 ≤ nb) (hnbZ : nb ≤ Zb) (hnI : nI ≤ Zb)
    (hnCI : nC ≤ nI) (hloc : Src + nC ≤ B0) (hB0 : B0 ≤ lim.space)
    (hμ : ∀ i < nC, μ0 (Src + i) = (y i : ℤ)) (hyW : ∀ i, y i ≤ Zb) :
    Sr2lnkrtTuTLCp lim PB D B0 E Zb μ0 p A nb Src nI nC y :=
  ⟨hA, hnb, hnb1, hnbZ, hnI, hnCI, ⟨by omega, Or.inl hloc⟩, hμ, hyW⟩

/-- `Sr2lnkrtTuTLSt` from numbers. -/
theorem sr2lnkrtTuAsNU2_stMk {lim : Limits} {PB D B0 E Zb : ℕ} {μ0 : ℕ → ℤ} {p A nb Tt nJ nI : ℕ} {y : ℕ → ℕ → ℕ}
    (hA : B0 + sr2lnkrtTuLayK ≤ A ∧ A + (nJ + 1) * nI ≤ E) (hnb : (nJ + 1) * nI ≤ nb) (hnbd : nJ + 1 ≤ nb)
    (hnbZ : nb ≤ Zb) (hnI : nI ≤ Zb) (hnJ : nJ ≤ Zb) (hnIJ : nI * nJ ≤ Zb) (hloc : Tt + nI * nJ ≤ B0)
    (hB0 : B0 ≤ lim.space) (hμ : ∀ i < nI, ∀ j < nJ, μ0 (Tt + (i * nJ + j)) = (y i j : ℤ)) (hyW : ∀ i j, y i j ≤ Zb) :
    Sr2lnkrtTuTLSt lim PB D B0 E Zb μ0 p A nb Tt nJ nI y :=
  ⟨hA, hnb, hnbd, hnbZ, hnI, hnJ, hnIJ, ⟨by omega, Or.inl hloc⟩, hμ, hyW⟩

section Csr

variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0)
  {lim : Limits} {PB D B0 E Zb : ℕ} {z : Sr2lnkrtTuSz} {p A : ℕ}

/-- `ei`: the CSR source indices. -/
theorem sr2lnkrtTuAsNU2_eiN (At : Sr2lnkrtTuAsNU2At Zb z numR numJ numI (csr.eOff numR) nLv nCls)
    (hA : B0 + sr2lnkrtTuLayK ≤ A ∧ A + csr.eOff numR ≤ E) (hloc : csr.E_I + csr.eOff numR ≤ B0) (hB0 : B0 ≤ lim.space)
    (hnI : numI ≤ Zb) :
    Sr2lnkrtTuTLCp lim PB D B0 E Zb μ0 p A Zb csr.E_I (csr.eOff numR) (csr.eOff numR) (fun q => (csr.eI q).val) :=
  sr2lnkrtTuAsNU2_cpMk hA (by have := At.nEr; omega) At.one le_rfl (by have := At.nEr; omega) le_rfl hloc hB0
    (fun i hi => by simp [(csr.he_mem i hi).1]) (fun q => by have := (csr.eI q).isLt; omega)

/-- `ed`: the CSR distances (`2^w <= Zb`). -/
theorem sr2lnkrtTuAsNU2_edN (At : Sr2lnkrtTuAsNU2At Zb z numR numJ numI (csr.eOff numR) nLv nCls)
    (hA : B0 + sr2lnkrtTuLayK ≤ A ∧ A + csr.eOff numR ≤ E) (hloc : csr.E_D + csr.eOff numR ≤ B0) (hB0 : B0 ≤ lim.space)
    (hw : 2 ^ w ≤ Zb) :
    Sr2lnkrtTuTLCp lim PB D B0 E Zb μ0 p A Zb csr.E_D (csr.eOff numR) (csr.eOff numR) (fun q => (csr.eD q).val) :=
  sr2lnkrtTuAsNU2_cpMk hA (by have := At.nEr; omega) At.one le_rfl (by have := At.nEr; omega) le_rfl hloc hB0
    (fun i hi => by simp [(csr.he_mem i hi).2])
    (fun q => by
      have h1 : (csr.eD q).val < 2 ^ w := by
        have := ZMod.val_lt (csr.eD q); simpa using this
      omega)

/-- `ph`: the phases `ξ` (source `phSrc`, `nCls` cells from the memory `μ0`, as a loader fact). -/
theorem sr2lnkrtTuAsNU2_phN {nCls phSrc : ℕ} {ξ : ℕ → ZMod (2 ^ w)}
    (At : Sr2lnkrtTuAsNU2At Zb z numR numJ numI nEr nLv nCls)
    (hA : B0 + sr2lnkrtTuLayK ≤ A ∧ A + (nCls + 1) ≤ E) (hloc : phSrc + nCls ≤ B0) (hB0 : B0 ≤ lim.space)
    (hw : 2 ^ w ≤ Zb) (hμ : ∀ i < nCls, μ0 (phSrc + i) = (((ξ i).val : ℕ) : ℤ)) :
    Sr2lnkrtTuTLCp lim PB D B0 E Zb μ0 p A Zb phSrc (nCls + 1) nCls (fun c => (ξ c).val) :=
  sr2lnkrtTuAsNU2_cpMk hA (by have := At.nCls; omega) At.one le_rfl (by have := At.nCls; omega) (by omega) hloc hB0 hμ
    (fun c => by
      have h1 : (ξ c).val < 2 ^ w := by
        have := ZMod.val_lt (ξ c); simpa using this
      omega)

/-- `lo`: the offsets `lOff` (guarded `y`). -/
theorem sr2lnkrtTuAsNU2_loN {y : ℕ → ℕ} (At : Sr2lnkrtTuAsNU2At Zb z numR numJ numI nEr nLv nCls)
    (hA : B0 + sr2lnkrtTuLayK ≤ A ∧ A + (numR * numJ + 3) ≤ E) (hloc : csr.L_OFF + (numR * numJ + 1) ≤ B0) (hB0 : B0 ≤ lim.space)
    (hy : ∀ j ≤ numR * numJ, y j = csr.lOff j) (hyW : ∀ j, y j ≤ Zb) :
    Sr2lnkrtTuTLCp lim PB D B0 E Zb μ0 p A Zb csr.L_OFF (numR * numJ + 3) (numR * numJ + 1) y :=
  sr2lnkrtTuAsNU2_cpMk hA (by have := At.numRJ; omega) At.one le_rfl (by have := At.numRJ; omega) (by omega) hloc hB0
    (fun i hi => by rw [hy i (by omega)]; exact csr.hlOff_mem i (by omega)) hyW

/-- `lv'`: the sorted values `L_VAL` (guarded `y`; `hLnn` is the package hypothesis of finding 3). -/
theorem sr2lnkrtTuAsNU2_lvN {y : ℕ → ℕ} (At : Sr2lnkrtTuAsNU2At Zb z numR numJ numI nEr (csr.lOff (numR * numJ)) nCls)
    (hA : B0 + sr2lnkrtTuLayK ≤ A ∧ A + csr.lOff (numR * numJ) ≤ E) (hloc : csr.L_VAL + csr.lOff (numR * numJ) ≤ B0)
    (hB0 : B0 ≤ lim.space) (hLnn : ∀ q < csr.lOff (numR * numJ), 0 ≤ μ0 (csr.L_VAL + q))
    (hy : ∀ q < csr.lOff (numR * numJ), y q = (μ0 (csr.L_VAL + q)).toNat) (hyW : ∀ q, y q ≤ Zb) :
    Sr2lnkrtTuTLCp lim PB D B0 E Zb μ0 p A Zb csr.L_VAL (csr.lOff (numR * numJ)) (csr.lOff (numR * numJ)) y :=
  sr2lnkrtTuAsNU2_cpMk hA (by have := At.nLv; omega) At.one le_rfl (by have := At.nLv; omega) le_rfl hloc hB0
    (fun i hi => by rw [hy i hi]; exact (Int.toNat_of_nonneg (hLnn i hi)).symm) hyW

/-- `ox`: the offsets `eOff` as a one-row table (guarded `y`). -/
theorem sr2lnkrtTuAsNU2_oxN {y : ℕ → ℕ → ℕ} (At : Sr2lnkrtTuAsNU2At Zb z numR numJ numI nEr nLv nCls)
    (hA : B0 + sr2lnkrtTuLayK ≤ A ∧ A + (numR + 1 + 1) ≤ E) (hloc : csr.E_OFF + (numR + 1) ≤ B0) (hB0 : B0 ≤ lim.space)
    (hy : ∀ i j, j ≤ numR → y i j = csr.eOff j) (hyW : ∀ i j, y i j ≤ Zb) :
    Sr2lnkrtTuTLSt lim PB D B0 E Zb μ0 p A Zb csr.E_OFF (numR + 1) 1 y :=
  sr2lnkrtTuAsNU2_stMk (by simpa using hA) (by have := At.numR2; omega) (by have := At.numR2; omega) le_rfl At.one
    (by have := At.numR2; omega) (by have := At.numR2; omega) (by omega) hB0
    (fun i hi j hj => by
      have : i = 0 := by omega
      subst this
      rw [hy 0 j (by omega)]; simpa using csr.heOff_mem j (by omega)) hyW

/-- `st`: the input table `T` (`hloc : T_TAB + numI * numJ <= B0`). -/
theorem sr2lnkrtTuAsNU2_stN (At : Sr2lnkrtTuAsNU2At Zb z numR numJ numI nEr nLv nCls)
    (hA : B0 + sr2lnkrtTuLayK ≤ A ∧ A + (numJ + 1) * numI ≤ E) (hloc : csr.T_TAB + numI * numJ ≤ B0) (hB0 : B0 ≤ lim.space)
    (hw : 2 ^ w ≤ Zb) :
    Sr2lnkrtTuTLSt lim PB D B0 E Zb μ0 p A Zb csr.T_TAB numJ numI
      (fun i j => if hij : i < numI ∧ j < numJ then (inst.T ⟨i, hij.1⟩ ⟨j, hij.2⟩).val else 0) := by
  have hIJ : numI * numJ ≤ (numJ + 1) * numI := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm numI numJ]; omega
  have hI : numI ≤ (numJ + 1) * numI := by rw [Nat.add_mul, Nat.one_mul]; omega
  have h8 := At.stIJ
  have h9 := At.numJ1
  refine sr2lnkrtTuAsNU2_stMk hA (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) hloc hB0 ?_ ?_
  · intro i hi j hj
    rw [dif_pos (And.intro hi hj)]
    have := csr.hT ⟨i, hi⟩ ⟨j, hj⟩
    simpa [Nat.mul_comm, Nat.add_assoc] using this
  · intro i j
    split_ifs with hij
    · have h1 := ZMod.val_lt (inst.T ⟨i, hij.1⟩ ⟨j, hij.2⟩)
      have h2 : (inst.T ⟨i, hij.1⟩ ⟨j, hij.2⟩).val < 2 ^ w := by simpa using h1
      omega
    · omega

end Csr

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
# Nested kind RAM, wTups package: numeric parts of `ps0..ps6 nl tt` (`ModSr2LayNestedKindRamTuAsNU2b`)

Prefix `sr2lnkrtTuAsNU2`. Agent NU2.

* `_psC`/`_ps`: `Sr2lnkrtTuTLPs` from `Pr`, `c <= Zb`, package hypothesis `hZsp : 2 * Zb <= lim.space` (NOT in the SZ9 counts), slot `hAr`.
* `_ps1C`: the `c = 1` stores `Sr2lnkrtTuTMPsC` (`n * 1 <= E <= PB <= space`).
* `_nl`: `Sr2lnkrtTuTLNl` numerics (`nb = Zb`, `nT <= Zb`, `cbf` 0/1).
* `_tt`: `Sr2lnkrtTuTLTT` with `nb = Zb`; package hypotheses: arrays bounded for ALL `τ` (`hcrW hcjW hojW howW hsbW hcbW`), `hpIn hpOut`, `hJB hSG : <= lim.space`, `nG * nT <= Zb` (`D.sigCnt`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsNU2_psC {lim : Limits} {Zb c : ℕ} (hZsp : 2 * Zb ≤ lim.space) (hc : c ≤ Zb) : 2 * c ≤ lim.space := by omega

theorem sr2lnkrtTuAsNU2_ps {lim : Limits} {P : Program} {D B0 E Zb p A c sc : ℕ}
    (Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK p (.mul (.v 2) (.v (3 + sc))))
    (hc : c ≤ Zb) (hZsp : 2 * Zb ≤ lim.space) (hAr : B0 + sr2lnkrtTuLayK ≤ A ∧ A + 2 ≤ E) :
    Sr2lnkrtTuTLPs lim P D B0 E Zb p A 2 c sc :=
  ⟨Pr, hc, sr2lnkrtTuAsNU2_psC hZsp hc, hAr⟩

theorem sr2lnkrtTuAsNU2_ps1C {lim : Limits} {P : Program} {D B0 E Zb PB p A n : ℕ} (hEPB : E ≤ PB) (hsp : PB + D ≤ lim.space)
    (one : 1 ≤ Zb)
    (Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK p (.mul (.v 2) (.c 1)))
    (hAr : B0 + sr2lnkrtTuLayK ≤ A ∧ A + n ≤ E) : Sr2lnkrtTuTMPsC lim P D B0 E Zb p A n 1 :=
  ⟨Pr, one, by omega, hAr⟩

theorem sr2lnkrtTuAsNU2_nl {lim : Limits} {P : Program} {h : Sr2lnkrtTuHv} {D B0 E Zb p A nI Cb sCb snI : ℕ} {bb : ℕ → Bool}
    (Pr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlNlE sr2lnkrtTuLayK sCb snI)))
    (hAr : B0 + sr2lnkrtTuLayK ≤ A ∧ A + h.nT ≤ E) (hnT : h.nT ≤ Zb) (one : 1 ≤ Zb) (hnI : nI ≤ Zb) :
    Sr2lnkrtTuTLNl lim P h D B0 E Zb p A Zb nI Cb h.nT sCb snI (fun τ => if bb τ then 1 else 0) :=
  ⟨Pr, hAr, hnT, one, le_rfl, hnI, le_rfl, fun τ => by split_ifs <;> omega⟩

theorem sr2lnkrtTuAsNU2_tt {lim : Limits} {P : Program} {h : Sr2lnkrtTuHv} {D B0 E Zb : ℕ}
    {p A pIn pOut JB SG nG Cb Cr Cj Oj Ow Sb nCb nCr nCj nOj nOw nSb sCb sCr sCj sJB sOj sSG sOw sSb : ℕ}
    {cb cr cj oj ow sb : ℕ → ℕ}
    (Pr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK p (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuTlTTE sr2lnkrtTuLayK pIn pOut nG sCb sCr sCj sJB sOj sSG sOw sSb)))
    (hAr : B0 + sr2lnkrtTuLayK ≤ A ∧ A + 8 * h.nT ≤ E) (h8 : 8 * h.nT ≤ Zb) (hnT1 : 1 ≤ h.nT)
    (hnCb : h.nT ≤ nCb) (hnCr : h.nT ≤ nCr) (hnCj : h.nT ≤ nCj) (hnOj : h.nT ≤ nOj) (hnOw : h.nT ≤ nOw) (hnSb : h.nT ≤ nSb)
    (hcbW : ∀ τ, cb τ ≤ Zb) (hcrW : ∀ τ, cr τ ≤ Zb) (hcjW : ∀ τ, cj τ ≤ Zb) (hojW : ∀ τ, oj τ ≤ Zb)
    (howW : ∀ τ, ow τ ≤ Zb) (hsbW : ∀ τ, sb τ ≤ Zb) (hpIn : pIn ≤ Zb) (hpOut : pOut ≤ Zb)
    (hJB : JB ≤ lim.space) (hSG : SG ≤ lim.space) (hGT : nG * h.nT ≤ Zb) :
    Sr2lnkrtTuTLTT lim P h D B0 E Zb p A Zb pIn pOut JB SG nG Cb Cr Cj Oj Ow Sb nCb nCr nCj nOj nOw nSb
      sCb sCr sCj sJB sOj sSG sOw sSb cb cr cj oj ow sb := by
  have hnG : nG ≤ Zb := le_trans (Nat.le_mul_of_pos_right _ hnT1) hGT
  have hτ : ∀ τ < h.nT, τ * nG ≤ Zb := fun τ hτ => by
    have : τ * nG ≤ h.nT * nG := Nat.mul_le_mul_right _ hτ.le
    rw [Nat.mul_comm h.nT nG] at this
    omega
  refine ⟨Pr, hAr, h8, by omega, by omega, le_rfl, hnCb, hnCr, hnCj, hnOj, hnOw, hnSb, hcbW, hcrW, hcjW, hojW, howW, hsbW,
    hpIn, hpOut, hJB, hSG, hnG, ?_, ?_, ?_⟩
  · intro τ _; have := hojW τ; omega
  · intro τ hτ'; have := hτ τ hτ'; omega
  · exact hτ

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
# Nested kind RAM, wTups package: the SHIFTED placement (1-cell gap after the NL slot) (`ModSr2LayNestedKindRamTuAsNU2c`)

Prefix `sr2lnkrtTuAsNU2`. Agent NU2.

## WHY
`Sr2lnkrtTuTLPk.hYr` for the `ib` stage (`Y = nlA`, `A = ibA`, `nY = nT`, reads `nT + 1` cells) requires `nlA + (nT + 1) <= ibA`; the TP2 bump placement has `ibA = nlA + nT`: FALSE.
Fix (new file, TP2/PL1/NU1 untouched): `sr2lnkrtTuAsNU2Shift q` adds 1 to every address of slots `k >= 8` (`ibA sbA ei.A .. rz.A`); the slot LIST shape of `TLSlots` is unchanged
(NL slot stays `(nlA, h.nT)`, so TM1's `_slots` / stage records are untouched); there is one unused cell between slot 7 and 8.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {numR numJ nPv : ℕ}

/-- Add one to every address of slots `k >= 8`. -/
def sr2lnkrtTuAsNU2Shift (q : Sr2lnkrtTuTLPl numR numJ nPv) : Sr2lnkrtTuTLPl numR numJ nPv :=
  { q with
    ibA := q.ibA + 1
    sbA := q.sbA + 1
    ei := { q.ei with A := q.ei.A + 1 }
    ed := { q.ed with A := q.ed.A + 1 }
    ox := { q.ox with A := q.ox.A + 1 }
    st := { q.st with A := q.st.A + 1 }
    ph := { q.ph with A := q.ph.A + 1 }
    lo := { q.lo with A := q.lo.A + 1 }
    lv' := { q.lv' with A := q.lv'.A + 1 }
    sig := { q.sig with A := q.sig.A + 1 }
    tt := { q.tt with A := q.tt.A + 1 }
    itm := { q.itm with A := q.itm.A + 1 }
    eg := { q.eg with A := q.eg.A + 1 }
    er := { q.er with A := q.er.A + 1 }
    en := { q.en with A := q.en.A + 1 }
    ec := { q.ec with A := q.ec.A + 1 }
    hdSr := { q.hdSr with A := q.hdSr.A + 1 }
    srA := q.srA + 1
    ws := q.ws + 1
    hdEt := { q.hdEt with A := q.hdEt.A + 1 }
    etA := q.etA + 1
    hdGs := { q.hdGs with A := q.hdGs.A + 1 }
    gsA := q.gsA + 1
    rz := { q.rz with A := q.rz.A + 1 } }

/-- The shifted bump address. -/
def sr2lnkrtTuAsNU2Ad (h : Sr2lnkrtTuHv) (pl0 : Sr2lnkrtTuTLPl numR numJ nPv) (S0 k : ℕ) : ℕ :=
  sr2lnkrtTuAsTP2Ad h pl0 S0 k + (if 8 ≤ k then 1 else 0)

theorem sr2lnkrtTuAsNU2_slots_shift (h : Sr2lnkrtTuHv) (pl0 : Sr2lnkrtTuTLPl numR numJ nPv) (S0 : ℕ) :
    sr2lnkrtTuTLSlots h (sr2lnkrtTuAsNU2Shift (sr2lnkrtTuAsTP2Place h pl0 S0)) =
      (List.range 32).map fun k => (sr2lnkrtTuAsNU2Ad h pl0 S0 k, (sr2lnkrtTuAsTP2Lens h pl0).getD k 0) := by
  simp [sr2lnkrtTuTLSlots, sr2lnkrtTuAsNU2Shift, sr2lnkrtTuAsTP2Place, sr2lnkrtTuAsTP2Lens, List.range_succ,
    sr2lnkrtTuAsNU2Ad, sr2lnkrtTuAsTP2Ad]

theorem sr2lnkrtTuAsNU2_chain (S0 : ℕ) (Ls : List ℕ) :
    List.Chain' (fun a b : ℕ × ℕ => a.1 + a.2 ≤ b.1)
      ((List.range Ls.length).map fun k => (S0 + (Ls.take k).sum + (if 8 ≤ k then 1 else 0), Ls.getD k 0)) := by
  show List.IsChain _ _
  rw [List.isChain_map]
  cases hl : Ls.length with
  | zero => simp
  | succ n =>
    rw [List.isChain_range_succ]
    intro m hm
    simp only
    have h1 : (Ls.take (m + 1)).sum = (Ls.take m).sum + Ls.getD m 0 := by
      rw [List.take_succ]
      have : m < Ls.length := by omega
      simp [List.getD_eq_getElem?_getD, this]
    simp only [Nat.succ_eq_add_one]
    split_ifs <;> omega

theorem sr2lnkrtTuAsNU2Lens_getD7 (h : Sr2lnkrtTuHv) (pl0 : Sr2lnkrtTuTLPl numR numJ nPv) :
    (sr2lnkrtTuAsTP2Lens h pl0).getD 7 0 = h.nT := by
  simp [sr2lnkrtTuAsTP2Lens, sr2lnkrtTuTLSlots]

/-- **The `ib` fix**: `nlA + (nT + 1) <= ibA`. -/
theorem sr2lnkrtTuAsNU2_hYr (h : Sr2lnkrtTuHv) (pl0 : Sr2lnkrtTuTLPl numR numJ nPv) (S0 : ℕ) :
    let q := sr2lnkrtTuAsNU2Shift (sr2lnkrtTuAsTP2Place h pl0 S0)
    q.nlA + (h.nT + 1) ≤ q.ibA := by
  have hl := sr2lnkrtTuAsTP2Lens_len h pl0
  have h7 := sr2lnkrtTuAsNU2Lens_getD7 h pl0
  have h1 : ((sr2lnkrtTuAsTP2Lens h pl0).take 8).sum = ((sr2lnkrtTuAsTP2Lens h pl0).take 7).sum + (sr2lnkrtTuAsTP2Lens h pl0).getD 7 0 := by
    rw [List.take_succ]
    have : 7 < (sr2lnkrtTuAsTP2Lens h pl0).length := by omega
    simp [List.getD_eq_getElem?_getD, this]
  rw [h7] at h1
  simp only [sr2lnkrtTuAsNU2Shift, sr2lnkrtTuAsTP2Place, sr2lnkrtTuAsTP2Ad]
  omega

theorem sr2lnkrtTuAsNU2_lay (h : Sr2lnkrtTuHv) (pl0 : Sr2lnkrtTuTLPl numR numJ nPv) {S0 B0 E : ℕ}
    (hS : B0 + sr2lnkrtTuLayK ≤ S0) (hE : S0 + sr2lnkrtTuAsTP2Total h pl0 + 1 ≤ E) :
    Sr2lnkrtTuTLLay h B0 E (sr2lnkrtTuAsNU2Shift (sr2lnkrtTuAsTP2Place h pl0 S0)) := by
  have hlen := sr2lnkrtTuAsTP2Lens_len h pl0
  rw [Sr2lnkrtTuTLLay, sr2lnkrtTuAsNU2_slots_shift]
  refine ⟨?_, ?_⟩
  · have := sr2lnkrtTuAsNU2_chain S0 (sr2lnkrtTuAsTP2Lens h pl0)
    rw [hlen] at this
    exact this
  · intro s hs
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hs
    have hk' : k < 32 := List.mem_range.1 hk
    have := sr2lnkrtTuAsTP2_bump_le S0 (sr2lnkrtTuAsTP2Lens h pl0) (k := k) (by omega)
    unfold sr2lnkrtTuAsTP2Total at hE
    unfold sr2lnkrtTuAsNU2Ad sr2lnkrtTuAsTP2Ad
    simp only
    split_ifs <;> omega

theorem sr2lnkrtTuAsNU2_lt (h : Sr2lnkrtTuHv) (pl0 : Sr2lnkrtTuTLPl numR numJ nPv) {S0 E : ℕ}
    (hE : S0 + sr2lnkrtTuAsTP2Total h pl0 + 1 ≤ E) :
    ∀ s ∈ sr2lnkrtTuTLSlots h (sr2lnkrtTuAsNU2Shift (sr2lnkrtTuAsTP2Place h pl0 S0)), S0 ≤ s.1 ∧ s.1 + s.2 ≤ E := by
  intro s hs
  rw [sr2lnkrtTuAsNU2_slots_shift] at hs
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hs
  have hk' : k < 32 := List.mem_range.1 hk
  have := sr2lnkrtTuAsTP2_bump_le S0 (sr2lnkrtTuAsTP2Lens h pl0) (k := k) (by have := sr2lnkrtTuAsTP2Lens_len h pl0; omega)
  unfold sr2lnkrtTuAsTP2Total at hE
  unfold sr2lnkrtTuAsNU2Ad sr2lnkrtTuAsTP2Ad
  simp only
  split_ifs <;> omega

/-- **PL1Pl with the shift** (shift, then the two address-dependent fixes). -/
def sr2lnkrtTuAsNU2Pl1 (h : Sr2lnkrtTuHv) (pl0 : Sr2lnkrtTuTLPl numR numJ nPv) (S0 : ℕ) : Sr2lnkrtTuTLPl numR numJ nPv :=
  let q := sr2lnkrtTuAsNU2Shift (sr2lnkrtTuAsTP2Place h pl0 S0)
  { q with
    tt := { q.tt with SG := q.sig.A }
    itm := { q.itm with hv := [q.ibA, h.nT, q.sbA, q.nlA, q.nI, q.itm.VOF, q.itm.RCL, q.itm.PH] } }

theorem sr2lnkrtTuAsNU2Pl1_slots (h : Sr2lnkrtTuHv) (pl0 : Sr2lnkrtTuTLPl numR numJ nPv) (S0 : ℕ) :
    sr2lnkrtTuTLSlots h (sr2lnkrtTuAsNU2Pl1 h pl0 S0) = sr2lnkrtTuTLSlots h (sr2lnkrtTuAsNU2Shift (sr2lnkrtTuAsTP2Place h pl0 S0)) := by
  simp only [sr2lnkrtTuAsNU2Pl1, sr2lnkrtTuTLSlots]

/-- The bundle (TP2Plc with the extra cell). -/
structure Sr2lnkrtTuAsNU2Plc (h : Sr2lnkrtTuHv) (pl0 : Sr2lnkrtTuTLPl numR numJ nPv) (S0 B0 E PB D space Zb : ℕ) : Prop where
  hS : B0 + sr2lnkrtTuLayK ≤ S0
  hE : S0 + sr2lnkrtTuAsTP2Total h pl0 + 1 ≤ E
  hEPB : E ≤ PB
  hsp : PB + D ≤ space
  hTot : sr2lnkrtTuAsTP2Total h pl0 + 1 ≤ 83 * Zb




/-- `d0d`: every `done0` table ends before `S0`, hence before every slot. -/
theorem sr2lnkrtTuAsNU2_d0d (h : Sr2lnkrtTuHv) (pl0 : Sr2lnkrtTuTLPl numR numJ nPv) (B0 : ℕ) (z : Sr2lnkrtTuSz)
    (done0 : List Sr2lnkrtTuChATab) {E : ℕ}
    (hE : sr2lnkrtTuAsPL1S0 B0 z done0 + sr2lnkrtTuAsTP2Total h pl0 + 1 ≤ E) :
    ∀ t ∈ done0, ∀ s ∈ sr2lnkrtTuTLSlots h (sr2lnkrtTuAsNU2Pl1 h pl0 (sr2lnkrtTuAsPL1S0 B0 z done0)),
      t.1 + t.2.1 ≤ s.1 ∨ s.1 + s.2 ≤ t.1 := by
  intro t ht s hs
  left
  rw [sr2lnkrtTuAsNU2Pl1_slots] at hs
  have h1 := sr2lnkrtTuAsPL1_S0_done B0 z done0 t ht
  have h2 := (sr2lnkrtTuAsNU2_lt h pl0 hE s hs).1
  omega

theorem sr2lnkrtTuAsNU2_d0b (h : Sr2lnkrtTuHv) (pl0 : Sr2lnkrtTuTLPl numR numJ nPv) (B0 : ℕ) (z : Sr2lnkrtTuSz)
    (done0 : List Sr2lnkrtTuChATab) {E : ℕ}
    (hE : sr2lnkrtTuAsPL1S0 B0 z done0 + sr2lnkrtTuAsTP2Total h pl0 + 1 ≤ E)
    (hlow : ∀ t ∈ done0, B0 + sr2lnkrtTuLayK ≤ t.1) :
    ∀ t ∈ done0, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E := by
  intro t ht
  have := sr2lnkrtTuAsPL1_S0_done B0 z done0 t ht
  exact ⟨hlow t ht, by omega⟩

end

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


namespace APSPResearch.Modular.SharedRows

open Light

section

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)

/-- **The shifted final placement** (replaces `sr2lnkrtTuAsNU1Pl`). -/
def sr2lnkrtTuAsNU2Pl {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
    (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
    (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
    (vofB rclB : ℕ → ℕ → ℕ → ℕ) (S0 : ℕ) : Sr2lnkrtTuTLPl numR numJ nPv :=
  sr2lnkrtTuAsNU1Fix h nP (sr2lnkrtTuAsNU2Pl1 h
    (sr2lnkrtTuAsPL1Pl0 Z t fp inst π F h z B0 pIn pOut nP lst qf off pj ER xq a1q PHa
      (sr2lnkrtTuAsNU1Pl00 Z t fp inst π F cfg h z csr ξ pIn pOut nP ER xq a1q vofB rclB)) S0)

variable {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
  (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
  (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
  (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
  (vofB rclB : ℕ → ℕ → ℕ → ℕ) (S0 : ℕ)

theorem sr2lnkrtTuAsNU2_Pl_slots :
    sr2lnkrtTuTLSlots h (sr2lnkrtTuAsNU2Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0) =
    sr2lnkrtTuTLSlots h (sr2lnkrtTuAsNU2Shift (sr2lnkrtTuAsTP2Place h
      (sr2lnkrtTuAsPL1Pl0 Z t fp inst π F h z B0 pIn pOut nP lst qf off pj ER xq a1q PHa
        (sr2lnkrtTuAsNU1Pl00 Z t fp inst π F cfg h z csr ξ pIn pOut nP ER xq a1q vofB rclB)) S0)) := by
  unfold sr2lnkrtTuAsNU2Pl
  rw [sr2lnkrtTuAsNU1Fix_slots _ _ _ (by
    simp [sr2lnkrtTuAsNU2Pl1, sr2lnkrtTuAsNU2Shift, sr2lnkrtTuAsTP2Place, sr2lnkrtTuAsPL1Pl0, sr2lnkrtTuAsNU1Pl00, sr2lnkrtTuSrHd])]
  exact sr2lnkrtTuAsNU2Pl1_slots _ _ _

/-- **`lay` of `Sr2lnkrtTuNum`** for the shifted placement. -/
theorem sr2lnkrtTuAsNU2_Pl_lay {E : ℕ} (hS : B0 + sr2lnkrtTuLayK ≤ S0)
    (hE : S0 + sr2lnkrtTuAsTP2Total h
      (sr2lnkrtTuAsPL1Pl0 Z t fp inst π F h z B0 pIn pOut nP lst qf off pj ER xq a1q PHa
        (sr2lnkrtTuAsNU1Pl00 Z t fp inst π F cfg h z csr ξ pIn pOut nP ER xq a1q vofB rclB)) + 1 ≤ E) :
    Sr2lnkrtTuTLLay h B0 E (sr2lnkrtTuAsNU2Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0) := by
  have := sr2lnkrtTuAsNU2_lay h
    (sr2lnkrtTuAsPL1Pl0 Z t fp inst π F h z B0 pIn pOut nP lst qf off pj ER xq a1q PHa
      (sr2lnkrtTuAsNU1Pl00 Z t fp inst π F cfg h z csr ξ pIn pOut nP ER xq a1q vofB rclB)) hS hE
  unfold Sr2lnkrtTuTLLay at this ⊢
  rw [sr2lnkrtTuAsNU2_Pl_slots]
  exact this

/-- The `hYr` of the `ib` stage in the final placement. -/
theorem sr2lnkrtTuAsNU2_Pl_hYr :
    let pl := sr2lnkrtTuAsNU2Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0
    pl.nlA + (h.nT + 1) ≤ pl.ibA := by
  intro pl
  exact sr2lnkrtTuAsNU2_hYr h
    (sr2lnkrtTuAsPL1Pl0 Z t fp inst π F h z B0 pIn pOut nP lst qf off pj ER xq a1q PHa
      (sr2lnkrtTuAsNU1Pl00 Z t fp inst π F cfg h z csr ξ pIn pOut nP ER xq a1q vofB rclB)) S0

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
# Nested kind RAM, wTups package: the `sig` stage numerics and mask rules (`ModSr2LayNestedKindRamTuAsNU5a`)

Prefix `sr2lnkrtTuAsNU5`. Agent NU5.

* `_nxB_congr`, `_pfq_congr`: change the value function of a position-builder rule on the live range `p < m`, `τ < mb`.
* `_hT0 _hE0 _hP6`: the three mask rules of `Sr2lnkrtTuTLSig` from the chain-A mask numerics (`Sr2lnkrtTuChAMkT/E`, the SAME structures as the front chain)
  and `Sr2lnkrtTuCtx.frame`; the value function `vT/vE/vP` is generic with the bridge `hv* : v τ p = NxMkV ...` (`ChAInstB _tv/_ev` give the set indicator).
* `_sigNum`: `znG znGT zN zDD` from `Sr2lnkrtTuSzTightD.sigCnt/nPos` and `hZ1 : sr2lcPow C 1 N E <= Zb`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

theorem sr2lnkrtTuAsNU5_nxB_congr {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {eS : ℕ → ℕ → Sr2lnkrexE} {env : List ℕ}
    {m : ℕ} {val val' : ℕ → ℕ} {t : ℕ} (h : Sr2lnkrtTuNxB W S PB D ν eS env m val t)
    (hv : ∀ p < m, val p = val' p) : Sr2lnkrtTuNxB W S PB D ν eS env m val' t := fun xs p hp => by
  rw [← hv p hp]; exact h xs p hp

theorem sr2lnkrtTuAsNU5_pfq_congr {PB D A n H K : ℕ} {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {m dv : ℕ} {off : ℕ → ℕ}
    {pf : ℕ → List ℕ} {W : ℤ} {S : ℕ} {eS : ℕ → ℕ → Sr2lnkrexE} {N t : ℕ} {v v' : ℕ → ℕ → ℕ}
    (h : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf
      fun ν τ _ _ env => Sr2lnkrtTuNxB W S PB D ν eS env N (v τ) t)
    (hv : ∀ τ < m, ∀ p < N, v τ p = v' τ p) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf
      fun ν τ _ _ env => Sr2lnkrtTuNxB W S PB D ν eS env N (v' τ) t := by
  unfold Sr2lnkrtTuPfQ Sr2lnkrtTuBqSQ at h ⊢
  intro ν h1 h2 τ hτ ρ hρ f hf xs hE
  exact sr2lnkrtTuAsNU5_nxB_congr (h ν h1 h2 τ hτ ρ hρ f hf xs hE) (hv τ hτ)

section Masks

variable {lim : Limits} {Λ : Sr2lnkrexrL} {PB D B0 E : ℕ} {μ0 : ℕ → ℤ} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
  (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
  {A ID nG : ℕ} {done : List Sr2lnkrtTuChATab}

include C

/-- **`hT0` of `Sr2lnkrtTuTLSig`.** -/
theorem sr2lnkrtTuAsNU5_hT0 {FT : Sr2lnkrexrF} {xv κv lv : ℕ → ℕ} {bb : ℕ → Bool}
    {Tab Meta WM0 WM1 : List ℕ} {J Wm Rm M Wn mk X wm wm0 wm1 : ℕ}
    (NT : Sr2lnkrtTuChAMkT lim.word Λ FT h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT xv κv Tab Meta WM0 WM1 J Wm Rm M Wn mk X wm wm0 wm1)
    (hA : B0 ≤ A ∧ A + nG * h.nT ≤ E) (hH : B0 + sr2lnkrtTuLayK ≤ E)
    {vT : ℕ → ℕ → ℕ}
    (hv : ∀ τ < h.nT, ∀ p < mk, vT τ p = sr2lnkrtTuNxMkV ks Wn Λ.G h.Kc p
      (sr2lnkrtTuNxTW0 Tab Meta WM0 Wn Λ.G h.Kc h.nTg h.nF h.nB (xv τ) (κv τ) dg p)
      (sr2lnkrtTuNxTW1 Tab Meta WM1 FT Λ h.t h.Kc ks Wn (xv τ) p)) :
    ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D A (nG * h.nT) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h ID h.nT nG) μ h.nT nG (fun c => c)
        (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
        fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν
          (sr2lnkrtTuNxTB Tab Meta WM0 WM1 FT Λ Wn (3 + sr2lnkrtTuSlFR) (3 + sr2lnkrtTuSlnT) (3 + sr2lnkrtTuSlnF)
            (3 + sr2lnkrtTuSlnB) (7 + sr2lnkrtTuLayK) (8 + sr2lnkrtTuLayK)) env mk (vT τ)
          (sr2lnkrtTuNxMkT (sr2lnkrtTuNxT0T WM0.length wm0
              (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm))
            (sr2lnkrtTuNxT1T WM1.length wm1 (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
              (15 + 80 + sr2lnkrexeTDL X (FT.bs Λ h.t h.Kc ks).prod (h.t * Λ.G * h.Kc * FT.nk)
                FT.wl.length wm)) Wm Wn mk) := by
  intro μ hx _
  have Fm := C.frame hx hA ⟨le_rfl, hH⟩ ID h.nT nG
  exact sr2lnkrtTuAsNU5_pfq_congr (NT.rule4 Fm (fun τ => if bb τ then 1 else 0) lv)
    (fun τ hτ p hp => (hv τ hτ p hp).symm)

/-- **`hP6` of `Sr2lnkrtTuTLSig`** (the structure with `xv, κv := lv, k1`). -/
theorem sr2lnkrtTuAsNU5_hP6 {FT : Sr2lnkrexrF} {xv κv lv dw k1 : ℕ → ℕ} {bb : ℕ → Bool}
    {Tab Meta WM0 WM1 : List ℕ} {J Wm Rm M Wn mk X wm wm0 wm1 : ℕ}
    (NP : Sr2lnkrtTuChAMkT lim.word Λ FT h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT lv k1 Tab Meta WM0 WM1 J Wm Rm M Wn mk X wm wm0 wm1)
    (hA : B0 ≤ A ∧ A + nG * h.nT ≤ E) (hH : B0 + sr2lnkrtTuLayK ≤ E)
    {vP : ℕ → ℕ → ℕ}
    (hv : ∀ τ < h.nT, ∀ p < mk, vP τ p = sr2lnkrtTuNxMkV ks Wn Λ.G h.Kc p
      (sr2lnkrtTuNxTW0 Tab Meta WM0 Wn Λ.G h.Kc h.nTg h.nF h.nB (lv τ) (k1 τ) dg p)
      (sr2lnkrtTuNxTW1 Tab Meta WM1 FT Λ h.t h.Kc ks Wn (lv τ) p)) :
    ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D A (nG * h.nT) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h ID h.nT nG) μ h.nT nG (fun c => c)
        (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ, dw τ, k1 τ])
        fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν
          (sr2lnkrtTuNxTB Tab Meta WM0 WM1 FT Λ Wn (3 + sr2lnkrtTuSlFR) (3 + sr2lnkrtTuSlnT) (3 + sr2lnkrtTuSlnF)
            (3 + sr2lnkrtTuSlnB) (10 + sr2lnkrtTuLayK) (12 + sr2lnkrtTuLayK)) env mk (vP τ)
          (sr2lnkrtTuNxMkT (sr2lnkrtTuNxT0T WM0.length wm0
              (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm))
            (sr2lnkrtTuNxT1T WM1.length wm1 (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
              (15 + 80 + sr2lnkrexeTDL X (FT.bs Λ h.t h.Kc ks).prod (h.t * Λ.G * h.Kc * FT.nk)
                FT.wl.length wm)) Wm Wn mk) := by
  intro μ hx _
  have Fm := C.frame hx hA ⟨le_rfl, hH⟩ ID h.nT nG
  exact sr2lnkrtTuAsNU5_pfq_congr (NP.rule6 Fm xv κv (fun τ => if bb τ then 1 else 0) dw)
    (fun τ hτ p hp => (hv τ hτ p hp).symm)

/-- **`hE0` of `Sr2lnkrtTuTLSig`.** -/
theorem sr2lnkrtTuAsNU5_hE0 {FF : Sr2lnkrexrF} {xv κv lv : ℕ → ℕ} {bb : ℕ → Bool}
    {Tab Meta WM0 WM1 HY : List ℕ} {J Wm Rm M Wn mk X wm wm0 wm1 wy : ℕ}
    (NE : Sr2lnkrtTuChAMkE lim.word Λ FF h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT κv Tab Meta WM0 WM1 HY J Wm Rm M Wn mk X wm wm0 wm1 wy)
    (hA : B0 ≤ A ∧ A + nG * h.nT ≤ E) (hH : B0 + sr2lnkrtTuLayK ≤ E)
    {vE : ℕ → ℕ → ℕ}
    (hv : ∀ τ < h.nT, ∀ p < mk, vE τ p = sr2lnkrtTuNxMkV ks Wn Λ.G h.Kc p
      (sr2lnkrtTuNxEW0 Tab Meta WM0 Wn Λ.G h.Kc h.nTg h.nF h.nB (κv τ) dg p)
      (sr2lnkrtTuNxEW1 Tab Meta WM1 HY FF Λ h.t h.Kc ks Wn (κv τ) p)) :
    ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D A (nG * h.nT) B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h ID h.nT nG) μ h.nT nG (fun c => c)
        (fun τ => [xv τ, κv τ, if bb τ then 1 else 0, lv τ])
        fun ν τ _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν
          (sr2lnkrtTuNxEB Tab Meta WM0 WM1 HY FF Λ Wn (3 + sr2lnkrtTuSlFR) (3 + sr2lnkrtTuSlnT) (3 + sr2lnkrtTuSlnF)
            (3 + sr2lnkrtTuSlnB) (8 + sr2lnkrtTuLayK)) env mk (vE τ)
          (sr2lnkrtTuNxMkT (sr2lnkrtTuNxE0T WM0.length wm0
              (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm))
            (sr2lnkrtTuNxT1T WM1.length wm1 (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
              (15 + 80 + sr2lnkrexeTDL X (FF.bs Λ h.t h.Kc ks).prod (h.t * Λ.G * h.Kc * FF.nk)
                FF.wl.length wm + 15 * HY.length + 30 * wy + 600)) Wm Wn mk) := by
  intro μ hx _
  have Fm := C.frame hx hA ⟨le_rfl, hH⟩ ID h.nT nG
  exact sr2lnkrtTuAsNU5_pfq_congr (NE.rule4 Fm xv (fun τ => if bb τ then 1 else 0) lv)
    (fun τ hτ p hp => (hv τ hτ p hp).symm)

end Masks


section Num

/-- **`znG znGT zN`** from the SZ9 counts (`sigCnt`) and `hZ1 : sr2lcPow C 1 N E <= Zb` (package hypothesis, the `K = 1` analogue of `hZ0`). -/
theorem sr2lnkrtTuAsNU5_sigNum {N : ℕ} {E : ℚ} {C : ℝ} {z : Sr2lnkrtTuSz}
    {numR numJ numI nEd nEr nLv nCls nPos nGb nUb capA Zb : ℕ}
    (D : Sr2lnkrtTuSzTightD N E C z numR numJ numI nEd nEr nLv nCls nPos nGb nUb capA)
    (hZ1 : sr2lcPow C 1 N E ≤ (Zb : ℝ)) {nG : ℕ} (hnG : 1 ≤ nG) (hnGb : nG ≤ nGb) (hnT : 1 ≤ z.nT) :
    nG ≤ Zb ∧ nG * z.nT ≤ Zb ∧ nPos ≤ Zb := by
  have key : ∀ g p : ℕ, g ≤ nGb → p ≤ nPos → g * z.nT * (p + 1) ≤ Zb := fun g p hg hp => by
    have := le_trans (D.sigCnt g p hg hp) hZ1
    exact_mod_cast this
  have h1 := key nG 0 hnGb (Nat.zero_le _)
  have h2 := key 1 nPos (le_trans hnG hnGb) le_rfl
  have h3 : nG ≤ nG * z.nT := Nat.le_mul_of_pos_right _ hnT
  have h4 : nPos + 1 ≤ 1 * z.nT * (nPos + 1) := by
    rw [Nat.one_mul]; exact Nat.le_mul_of_pos_left _ hnT
  refine ⟨?_, ?_, ?_⟩
  · simp at h1; omega
  · simpa using h1
  · omega

/-- `DD = nktW * 3 * Kc` is `>= 1` and at most the position count `N = t * G * Kc * 3 * nktW` (`1 <= t * G`). -/
theorem sr2lnkrtTuAsNU5_dd {W Kc t G : ℕ} (hW : 1 ≤ W) (hK : 1 ≤ Kc) (htG : 1 ≤ t * G) :
    1 ≤ W * 3 * Kc ∧ W * 3 * Kc ≤ t * G * Kc * 3 * W := by
  refine ⟨?_, ?_⟩
  · have : 1 ≤ W * 3 := by omega
    exact Nat.mul_pos this hK
  · have e : t * G * Kc * 3 * W = (t * G) * (W * 3 * Kc) := by ring
    rw [e]; exact Nat.le_mul_of_pos_left _ htG


/-- `bb` as `0/1`. -/
theorem sr2lnkrtTuAsNU5_bb {Zb : ℕ} (one : 1 ≤ Zb) (bb : ℕ → Bool) : ∀ τ, (if bb τ then 1 else 0 : ℕ) ≤ Zb :=
  fun τ => by split_ifs <;> omega

end Num

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: the corrected placement `sr2lnkrtTuAsNU5Pl` (`ModSr2LayNestedKindRamTuAsNU5b`)

Prefix `sr2lnkrtTuAsNU5`. Agent NU5.
`sr2lnkrtTuAsNU5Pl` = `sr2lnkrtTuAsNU2Pl` with (1) GUARDED `y` functions (`ox.y lo.y lv'.y`: `0` outside the live range, so `hyW : ∀ i, y i <= Zb`),
(2) the `tt` arrays `cr cj` guarded by `τ < nT`, `oj ow` by `τ <= nT`, (3) `itm.hv := [ibA, nT, OWa, nlA, nI, VOF, RCL, PH]` (RB := the OW table, main-approved fix).
`_ties`: the value of every non-address field (re-run of NU1c `_ties` at the new placement).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)
  {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
  (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
  (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
  (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
  (vofB rclB : ℕ → ℕ → ℕ → ℕ) (S0 : ℕ)

/-- **T6 fix.** The sig-stage T mask at a tuple: the lab set `Tgt κ` where it is used (`b = false`), and at `b = true` (unused junk) the
set the builder really computes, `Tgt (tag A_rep)` of the representative edge (`lst[qf τ]`). -/
def sr2lnkrtTuAsNU5_sT (lst : List (Sr2lcEdge numR numJ nPv)) (qf : ℕ → ℕ) (τ p : ℕ) : Bool :=
  if sr2lnkrtTuAsTQbb Z t fp inst π F τ then
    decide (p ∈ Γ.nktTgt fp t (Γ.tag t (sr2lnkrtTuAsTLBA lst qf τ)))
  else sr2lnkrtTuAsTQT Z t fp inst π F τ p

/-- **T6 fix.** The sig-stage E mask: `env κ` where used (`b = true`); at `b = false` the junk the builder computes, `env (famIx (tag A_rep))`. -/
def sr2lnkrtTuAsNU5_sE (lst : List (Sr2lcEdge numR numJ nPv)) (qf : ℕ → ℕ) (τ p : ℕ) : Bool :=
  if sr2lnkrtTuAsTQbb Z t fp inst π F τ then sr2lnkrtTuAsTQE Z t fp inst π F τ p
  else decide (p ∈ (sr2lnktYOf Z t fp).env (Z.famIx t (Γ.tag t (sr2lnkrtTuAsTLBA lst qf τ))))

/-- **The corrected final placement.** -/
def sr2lnkrtTuAsNU5Pl : Sr2lnkrtTuTLPl numR numJ nPv :=
  let pl := sr2lnkrtTuAsNU2Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0
  { pl with
    cr := fun τ => if τ < h.nT then pl.cr τ else 0
    cj := fun τ => if τ < h.nT then pl.cj τ else 0
    oj := fun τ => if τ ≤ h.nT then pl.oj τ else 0
    ow := fun τ => if τ ≤ h.nT then pl.ow τ else 0
    ox := { pl.ox with y := fun _ j => if j ≤ numR then csr.eOff j else 0 }
    lo := { pl.lo with y := fun j => if j ≤ numR * numJ then csr.lOff j else 0 }
    lv' := { pl.lv' with y := fun p => if p < csr.lOff (numR * numJ) then (μ0 (csr.L_VAL + p)).toNat else 0 }
    itm := { pl.itm with hv := [pl.ibA, h.nT, pl.OWa, pl.nlA, pl.nI, pl.itm.VOF, pl.itm.RCL, pl.itm.PH] }
    sig := { pl.sig with
      T := sr2lnkrtTuAsNU5_sT Z t fp inst π F lst qf
      E' := sr2lnkrtTuAsNU5_sE Z t fp inst π F lst qf
      vT := fun τ p => if sr2lnkrtTuAsNU5_sT Z t fp inst π F lst qf τ p then 1 else 0
      vE := fun τ p => if sr2lnkrtTuAsNU5_sE Z t fp inst π F lst qf τ p then 1 else 0 } }

theorem sr2lnkrtTuAsNU5_ties :
    let pl := sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0
    (pl.nE) = (z.nE) ∧
    (pl.nI) = (h.nI) ∧
    (pl.nLm) = (h.nI) ∧
    (pl.cZ) = (F.nCls) ∧
    (pl.DUMJ) = (numR * numJ + 1) ∧
    (pl.Bd) = (cfg.Zb + h.nT * (numR * numJ)) ∧
    (pl.R0) = (pl.rz.A) ∧
    (pl.psEI.c) = (csr.eOff numR) ∧
    (pl.psPH.c) = (F.nCls + 1) ∧
    (pl.psLO.c) = (numR * numJ + 3) ∧
    (pl.psLV.c) = (csr.lOff (numR * numJ)) ∧
    (pl.psST.c) = (numI) ∧
    (pl.psEI.p) = (sr2lnkrtTuAsNU1P cfg.hb 0) ∧
    (pl.psPH.p) = (sr2lnkrtTuAsNU1P cfg.hb 1) ∧
    (pl.psLO.p) = (sr2lnkrtTuAsNU1P cfg.hb 2) ∧
    (pl.psLV.p) = (sr2lnkrtTuAsNU1P cfg.hb 3) ∧
    (pl.psST.p) = (sr2lnkrtTuAsNU1P cfg.hb 4) ∧
    (pl.psOX.p) = (sr2lnkrtTuAsNU1P cfg.hb 5) ∧
    (pl.psID.p) = (sr2lnkrtTuAsNU1P cfg.hb 6) ∧
    (pl.nlP) = (sr2lnkrtTuAsNU1P cfg.hb 7) ∧
    (pl.ibP) = (sr2lnkrtTuAsNU1P cfg.hb 8) ∧
    (pl.sbP) = (sr2lnkrtTuAsNU1P cfg.hb 9) ∧
    (pl.nlNb) = (cfg.Zb) ∧
    (pl.ei.p) = (sr2lnkrtTuAsNU1P cfg.hb 10) ∧
    (pl.ei.nb) = (cfg.Zb) ∧
    (pl.ed.p) = (sr2lnkrtTuAsNU1P cfg.hb 11) ∧
    (pl.ed.nb) = (cfg.Zb) ∧
    (pl.ox.p) = (sr2lnkrtTuAsNU1P cfg.hb 12) ∧
    (pl.ox.nb) = (cfg.Zb) ∧
    (pl.st.p) = (sr2lnkrtTuAsNU1P cfg.hb 13) ∧
    (pl.st.nb) = (cfg.Zb) ∧
    (pl.ph.p) = (sr2lnkrtTuAsNU1P cfg.hb 14) ∧
    (pl.ph.nb) = (cfg.Zb) ∧
    (pl.lo.p) = (sr2lnkrtTuAsNU1P cfg.hb 15) ∧
    (pl.lo.nb) = (cfg.Zb) ∧
    (pl.lv'.p) = (sr2lnkrtTuAsNU1P cfg.hb 16) ∧
    (pl.lv'.nb) = (cfg.Zb) ∧
    (pl.tt.p) = (sr2lnkrtTuAsNU1P cfg.hb 18) ∧
    (pl.tt.nb) = (cfg.Zb) ∧
    (pl.ei.Src) = (csr.E_I) ∧
    (pl.ei.nC) = (csr.eOff numR) ∧
    (pl.ei.y) = (fun q => (csr.eI q).val) ∧
    (pl.ed.Src) = (csr.E_D) ∧
    (pl.ed.nC) = (csr.eOff numR) ∧
    (pl.ed.y) = (fun q => (csr.eD q).val) ∧
    (pl.ph.Src) = (cfg.phSrc) ∧
    (pl.ph.nC) = (F.nCls) ∧
    (pl.ph.y) = (fun c => (ξ c).val) ∧
    (pl.lo.Src) = (csr.L_OFF) ∧
    (pl.lo.nC) = (numR * numJ + 1) ∧
    (pl.lo.y) = (fun j => if j ≤ numR * numJ then csr.lOff j else 0) ∧
    (pl.lv'.Src) = (csr.L_VAL) ∧
    (pl.lv'.nC) = (csr.lOff (numR * numJ)) ∧
    (pl.lv'.y) = (fun p => if p < csr.lOff (numR * numJ) then (μ0 (csr.L_VAL + p)).toNat else 0) ∧
    (pl.ox.Tt) = (csr.E_OFF) ∧
    (pl.ox.nJ) = (numR + 1) ∧
    (pl.ox.y) = (fun _ j => if j ≤ numR then csr.eOff j else 0) ∧
    (pl.st.Tt) = (csr.T_TAB) ∧
    (pl.st.nJ) = (numJ) ∧
    (pl.sig.p) = (sr2lnkrtTuAsNU1P cfg.hb 17) ∧
    (pl.sig.N) = (Γ.nktNPos t) ∧
    (pl.sig.DD) = (Γ.nktW * 3 * Γ.Kc) ∧
    (pl.sig.Q) = (Γ.nktNPos t / (Γ.nktW * 3 * Γ.Kc)) ∧
    (pl.sig.tT) = (cfg.tT) ∧
    (pl.sig.tE) = (cfg.tE) ∧
    (pl.sig.tP) = (cfg.tP) ∧
    (pl.sig.eT) = (cfg.eT) ∧
    (pl.sig.eE) = (cfg.eE) ∧
    (pl.sig.eP) = (cfg.eP) ∧
    (pl.sig.vT) = (fun τ p => if sr2lnkrtTuAsNU5_sT Z t fp inst π F lst qf τ p then 1 else 0) ∧
    (pl.sig.vE) = (fun τ p => if sr2lnkrtTuAsNU5_sE Z t fp inst π F lst qf τ p then 1 else 0) ∧
    (pl.sig.vP) = (fun τ p => if sr2lnkrtTuAsTQP Z t fp inst π F τ p then 1 else 0) ∧
    (pl.itm.p) = (sr2lnkrtTuAsNU1P cfg.hb 19) ∧
    (pl.itm.nV) = (h.nI * z.totW) ∧
    (pl.itm.nR) = (h.nI * z.totW) ∧
    (pl.itm.vofv) = (sr2lnkrtTuAsNU1Flat (sr2lnkrtTuFeRB pl.lab) h.nT h.nI vofB) ∧
    (pl.itm.rclv) = (sr2lnkrtTuAsNU1Flat (sr2lnkrtTuFeRB pl.lab) h.nT h.nI rclB) ∧
    (pl.eg.p) = (sr2lnkrtTuAsNU1P cfg.hb 20) ∧
    (pl.eg.body) = (cfg.bEg) ∧
    (pl.eg.tb) = (cfg.tbEg) ∧
    (pl.eg.te) = (fun q => pl.lab.etup (xq q)) ∧
    (pl.er.p) = (sr2lnkrtTuAsNU1P cfg.hb 21) ∧
    (pl.er.body) = (cfg.bEr) ∧
    (pl.er.tb) = (cfg.tbEr) ∧
    (pl.er.te) = (fun q => pl.lab.etup (xq q)) ∧
    (pl.en.p) = (sr2lnkrtTuAsNU1P cfg.hb 22) ∧
    (pl.en.body) = (cfg.bEn) ∧
    (pl.en.tb) = (cfg.tbEn) ∧
    (pl.en.te) = (fun q => pl.lab.etup (xq q)) ∧
    (pl.ec.p) = (sr2lnkrtTuAsNU1P cfg.hb 23) ∧
    (pl.ec.body) = (cfg.bEc) ∧
    (pl.ec.tb) = (cfg.tbEc) ∧
    (pl.ec.te) = (fun q => pl.lab.etup (xq q)) ∧
    (pl.eg.V) = (fun q => pl.lab.eg (xq q)) ∧
    (pl.er.V) = (fun q => pl.lab.erow (xq q)) ∧
    (pl.en.V) = (fun q => pl.lab.ename (xq q)) ∧
    (pl.ec.V) = (fun q => (F.cls ((xq q).1, π (xq q).2.1)).val) ∧
    (pl.hdSr.p) = (sr2lnkrtTuAsNU1P cfg.hb 24) ∧
    (pl.srP) = (sr2lnkrtTuAsNU1P cfg.hb 25) ∧
    (pl.hdEt.p) = (sr2lnkrtTuAsNU1P cfg.hb 27) ∧
    (pl.etP) = (sr2lnkrtTuAsNU1P cfg.hb 28) ∧
    (pl.hdGs.p) = (sr2lnkrtTuAsNU1P cfg.hb 29) ∧
    (pl.gsP) = (sr2lnkrtTuAsNU1P cfg.hb 30) ∧
    (pl.rz.p) = (sr2lnkrtTuAsNU1P cfg.hb 31) ∧
    (pl.hdSrL) = (sr2lnkrtTuSrHd h.EDGE h.POOL h.DWE h.nW pl.eg.A pl.er.A pl.en.A pl.ec.A pl.CRa pl.CJa pl.sbA numR numJ nP) ∧
    (pl.sh) = (fun τ ρ g => if (pl.lab.vOf τ ρ g).isSome then (sr2ltmShR ξ pl.lab τ ρ g).val else 0) ∧
    (pl.itm.hv) = ([pl.ibA, h.nT, pl.OWa, pl.nlA, pl.nI, pl.itm.VOF, pl.itm.RCL, pl.itm.PH]) := by
  intro pl
  repeat' constructor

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
# Nested kind RAM, wTups package: layout and table ties of `sr2lnkrtTuAsNU5Pl` (`ModSr2LayNestedKindRamTuAsNU5c`)

Prefix `sr2lnkrtTuAsNU5`. Agent NU5. `_slots`, `_lay`, `_d0d`, `_d0b` (re-run of NU1d/NU2c for the corrected placement), `_tabs` (address and pointwise ties for `sr2lnkrtTuAsNU1_holds`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)
  {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
  (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
  (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
  (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
  (vofB rclB : ℕ → ℕ → ℕ → ℕ) (S0 : ℕ)

theorem sr2lnkrtTuAsNU5_slots :
    sr2lnkrtTuTLSlots h (sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0) =
    sr2lnkrtTuTLSlots h (sr2lnkrtTuAsNU2Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0) := by
  simp only [sr2lnkrtTuAsNU5Pl, sr2lnkrtTuTLSlots]

theorem sr2lnkrtTuAsNU5_lay {E : ℕ} (hS : B0 + sr2lnkrtTuLayK ≤ S0)
    (hE : S0 + sr2lnkrtTuAsTP2Total h
      (sr2lnkrtTuAsPL1Pl0 Z t fp inst π F h z B0 pIn pOut nP lst qf off pj ER xq a1q PHa
        (sr2lnkrtTuAsNU1Pl00 Z t fp inst π F cfg h z csr ξ pIn pOut nP ER xq a1q vofB rclB)) + 1 ≤ E) :
    Sr2lnkrtTuTLLay h B0 E (sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0) := by
  have := sr2lnkrtTuAsNU2_Pl_lay Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0 hS hE
  unfold Sr2lnkrtTuTLLay at this ⊢
  rw [sr2lnkrtTuAsNU5_slots]; exact this

theorem sr2lnkrtTuAsNU5_hYr :
    let pl := sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0
    pl.nlA + (h.nT + 1) ≤ pl.ibA :=
  sr2lnkrtTuAsNU2_Pl_hYr Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0

variable (done0 : List Sr2lnkrtTuChATab)

theorem sr2lnkrtTuAsNU5_d0d {E : ℕ}
    (hE : sr2lnkrtTuAsPL1S0 B0 z done0 + sr2lnkrtTuAsTP2Total h
      (sr2lnkrtTuAsPL1Pl0 Z t fp inst π F h z B0 pIn pOut nP lst qf off pj ER xq a1q PHa
        (sr2lnkrtTuAsNU1Pl00 Z t fp inst π F cfg h z csr ξ pIn pOut nP ER xq a1q vofB rclB)) + 1 ≤ E) :
    ∀ t' ∈ done0, ∀ s ∈ sr2lnkrtTuTLSlots h (sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB
      (sr2lnkrtTuAsPL1S0 B0 z done0)), t'.1 + t'.2.1 ≤ s.1 ∨ s.1 + s.2 ≤ t'.1 := by
  rw [sr2lnkrtTuAsNU5_slots, sr2lnkrtTuAsNU2_Pl_slots, ← sr2lnkrtTuAsNU2Pl1_slots]
  exact sr2lnkrtTuAsNU2_d0d h _ B0 z done0 hE

theorem sr2lnkrtTuAsNU5_d0b {E : ℕ}
    (hE : sr2lnkrtTuAsPL1S0 B0 z done0 + sr2lnkrtTuAsTP2Total h
      (sr2lnkrtTuAsPL1Pl0 Z t fp inst π F h z B0 pIn pOut nP lst qf off pj ER xq a1q PHa
        (sr2lnkrtTuAsNU1Pl00 Z t fp inst π F cfg h z csr ξ pIn pOut nP ER xq a1q vofB rclB)) + 1 ≤ E)
    (hlow : ∀ t' ∈ done0, B0 + sr2lnkrtTuLayK ≤ t'.1) :
    ∀ t' ∈ done0, B0 + sr2lnkrtTuLayK ≤ t'.1 ∧ t'.1 + t'.2.1 ≤ E :=
  sr2lnkrtTuAsNU2_d0b h _ B0 z done0 hE hlow

/-- **Ties for `sr2lnkrtTuAsNU1_holds`** (addresses and pointwise values at the corrected placement). -/
theorem sr2lnkrtTuAsNU5_tabs :
    let lab := sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP
    let pl := sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0
    pl.ID = sr2lnkrtTuChAID B0 z ∧ (pl.CRa = sr2lnkrtTuChACR B0 z ∧ pl.nCR = z.nT) ∧
    (pl.CJa = sr2lnkrtTuChACJ B0 z ∧ pl.nCJ = z.nT) ∧
    (pl.OJa = sr2lnkrtTuLayOJ B0 z ∧ pl.nOJ = z.nT + 1) ∧ (pl.OWa = sr2lnkrtTuLayOW B0 ∧ pl.nOW = z.nT + 1) ∧
    (∀ τ < h.nT, pl.cr τ = lab.cR τ) ∧ (∀ τ < h.nT, pl.cj τ = lab.cJ τ) ∧
    (∀ τ ≤ h.nT, pl.oj τ = pj τ) ∧ (∀ τ ≤ h.nT, pl.ow τ = off τ) ∧
    pl.xv = sr2lnkrtTuAsTLBXv Z t lst qf ∧ pl.κv = sr2lnkrtTuAsTLBKv Z t lst qf ∧
    pl.lv = sr2lnkrtTuAsTLBLv Z t π lst qf ∧ pl.k1 = sr2lnkrtTuAsTLBK1 Z t π lst qf ∧
    pl.dw = (fun i => sr2lnkrtTuLayDWE B0 z + qf i * z.nW) ∧ pl.bb = sr2lnkrtTuAsTQbb Z t fp inst π F ∧ pl.lab = lab := by
  intro lab pl
  refine ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro τ hτ; simp [pl, sr2lnkrtTuAsNU5Pl, hτ, sr2lnkrtTuAsNU2Pl, sr2lnkrtTuAsNU2Pl1, sr2lnkrtTuAsNU2Shift,
      sr2lnkrtTuAsTP2Place, sr2lnkrtTuAsPL1Pl0, sr2lnkrtTuAsNU1Fix, sr2lnkrtTuAsNU1Pl00, lab]
  · intro τ hτ; simp [pl, sr2lnkrtTuAsNU5Pl, hτ, sr2lnkrtTuAsNU2Pl, sr2lnkrtTuAsNU2Pl1, sr2lnkrtTuAsNU2Shift,
      sr2lnkrtTuAsTP2Place, sr2lnkrtTuAsPL1Pl0, sr2lnkrtTuAsNU1Fix, sr2lnkrtTuAsNU1Pl00, lab]
  · intro τ hτ; simp [pl, sr2lnkrtTuAsNU5Pl, hτ, sr2lnkrtTuAsNU2Pl, sr2lnkrtTuAsNU2Pl1, sr2lnkrtTuAsNU2Shift,
      sr2lnkrtTuAsTP2Place, sr2lnkrtTuAsPL1Pl0, sr2lnkrtTuAsNU1Fix, sr2lnkrtTuAsNU1Pl00]
  · intro τ hτ; simp [pl, sr2lnkrtTuAsNU5Pl, hτ, sr2lnkrtTuAsNU2Pl, sr2lnkrtTuAsNU2Pl1, sr2lnkrtTuAsNU2Shift,
      sr2lnkrtTuAsTP2Place, sr2lnkrtTuAsPL1Pl0, sr2lnkrtTuAsNU1Fix, sr2lnkrtTuAsNU1Pl00]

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


namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- Decoding of the flattened chain-B row functions. -/
theorem sr2lnkrtTuAsNU5_flat {off : ℕ → ℕ} {nT nI : ℕ} (hmono : Monotone off) (hnI : 0 < nI) {τ ρ g : ℕ}
    (hτ : τ < nT) (hρ : ρ < off (τ + 1) - off τ) (hg : g < nI) (f : ℕ → ℕ → ℕ → ℕ) :
    sr2lnkrtTuAsNU1Flat off nT nI f ((off τ + ρ) * nI + g) = f τ ρ g := by
  unfold sr2lnkrtTuAsNU1Flat
  have e1 : ((off τ + ρ) * nI + g) / nI = off τ + ρ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hnI, Nat.div_eq_of_lt hg]; simp
  have e2 : ((off τ + ρ) * nI + g) % nI = g := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg]
  rw [e1, e2]
  have hfg : Nat.findGreatest (fun τ' => off τ' ≤ off τ + ρ) nT = τ := by
    rw [Nat.findGreatest_eq_iff]
    refine ⟨hτ.le, fun _ => by omega, fun k hk hkn => ?_⟩
    have := hmono (show τ + 1 ≤ k by omega)
    omega
  rw [hfg]; simp

/-- The flat index of a live item is `< nI * totW`. -/
theorem sr2lnkrtTuAsNU5_idx_lt {off : ℕ → ℕ} {nT nI tot : ℕ} (hmono : Monotone off) (htot : off nT = tot)
    {τ ρ g : ℕ} (hτ : τ < nT) (hρ : ρ < off (τ + 1) - off τ) (hg : g < nI) :
    (off τ + ρ) * nI + g < nI * tot := by
  have h1 : off τ + ρ + 1 ≤ tot := by
    have := hmono (show τ + 1 ≤ nT by omega); omega
  have : (off τ + ρ + 1) * nI ≤ tot * nI := Nat.mul_le_mul_right _ h1
  nlinarith

/-- `FeRB` is the OW table: `off 0 = 0`, `off (τ+1) = off τ + cr τ`, `cr = cR`. -/
theorem sr2lnkrtTuAsNU5_off_eq_RB {numR numJ nPv nT : ℕ} {lab : Sr2ltmLab numR numJ nPv} {off cr : ℕ → ℕ}
    (h0 : off 0 = 0) (hs : ∀ τ < nT, off (τ + 1) = off τ + cr τ) (hc : ∀ τ < nT, cr τ = lab.cR τ) :
    ∀ τ ≤ nT, off τ = sr2lnkrtTuFeRB lab τ := by
  intro τ
  induction τ with
  | zero => intro _; simp [sr2lnkrtTuFeRB, h0]
  | succ n ih =>
    intro hn
    rw [hs n (by omega), ih (by omega), hc n (by omega), sr2lnkrtTuFe_RB_succ]

/-- The NL table value. -/
theorem sr2lnkrtTuAsNU5_nlv {numR numJ nPv : ℕ} (h : Sr2lnkrtTuHv) (pl : Sr2lnkrtTuTLPl numR numJ nPv) {τ : ℕ} (hτ : τ < h.nT) :
    sr2lnkrtTuAsTMNlv h pl τ = if pl.bb τ then pl.nI else 1 := by
  unfold sr2lnkrtTuAsTMNlv
  have := sr2lnkrtTuBqS_val (off := fun c => c) (fun a b hab => hab) (m := h.nT) (dv := 1) (τ := τ) (ρ := 0) (f := 0) hτ
    (by simp) (by omega) (fun τ _ _ => sr2lnkrtTuTlNlV pl.nI (sr2lnkrtTuAsTMBbf pl) τ)
  simp only [Nat.add_zero, Nat.mul_one] at this
  rw [this]
  unfold sr2lnkrtTuTlNlV sr2lnkrtTuAsTMBbf
  cases pl.bb τ <;> simp

/-- `ibv c = FiIB lab c` for `c <= nT`. -/
theorem sr2lnkrtTuAsNU5_ibv {numR numJ nPv : ℕ} (h : Sr2lnkrtTuHv) (pl : Sr2lnkrtTuTLPl numR numJ nPv)
    (hcr : ∀ τ < h.nT, pl.cr τ = pl.lab.cR τ)
    (hnl : ∀ τ < h.nT, pl.lab.nLab τ = if pl.bb τ then pl.nI else 1) :
    ∀ c ≤ h.nT, sr2lnkrtTuXpV pl.cr (sr2lnkrtTuAsTMNlv h pl) c = sr2lnkrtTuFiIB pl.lab c := by
  intro c hc
  unfold sr2lnkrtTuXpV sr2lnkrtTuFiIB
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < h.nT := by have := Finset.mem_range.1 hj; omega
  rw [hcr j hj', sr2lnkrtTuAsNU5_nlv h pl hj', hnl j hj']

/-- The `hv` header facts of `Sr2lnkrtTuTLItm` from the list shape. -/
theorem sr2lnkrtTuAsNU5_hv {IB nT RB NL nI VOF RCL PH : ℕ} {hv : List ℕ}
    (e : hv = [IB, nT, RB, NL, nI, VOF, RCL, PH]) :
    hv.length = 8 ∧ hv.getD 0 0 = IB ∧ hv.getD 1 0 = nT ∧ hv.getD 2 0 = RB ∧ hv.getD 3 0 = NL ∧ hv.getD 4 0 = nI ∧
      hv.getD 5 0 = VOF ∧ hv.getD 6 0 = RCL ∧ hv.getD 7 0 = PH := by
  subst e; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `hvW`: every header word is `<= S + Zb`. -/
theorem sr2lnkrtTuAsNU5_hvW {IB nT RB NL nI VOF RCL PH M : ℕ} {hv : List ℕ}
    (e : hv = [IB, nT, RB, NL, nI, VOF, RCL, PH])
    (h0 : IB ≤ M) (h1 : nT ≤ M) (h2 : RB ≤ M) (h3 : NL ≤ M) (h4 : nI ≤ M) (h5 : VOF ≤ M) (h6 : RCL ≤ M) (h7 : PH ≤ M) :
    ∀ s < hv.length, hv.getD s 0 ≤ M := by
  subst e
  intro s hs
  simp only [List.length_cons, List.length_nil] at hs
  interval_cases s <;> simpa

/-- `hvof` of the live range. -/
theorem sr2lnkrtTuAsNU5_hvof {numR numJ nPv : ℕ} {lab : Sr2ltmLab numR numJ nPv} {nT nI nV Zb S : ℕ} {vofB : ℕ → ℕ → ℕ → ℕ}
    (hnI : 0 < nI) (hnLab : ∀ τ < nT, lab.nLab τ ≤ nI)
    (htot : sr2lnkrtTuFeRB lab nT * nI ≤ nV) (hRBnI : nV + nI + sr2lnkrtTuFeRB lab nT + nT + 1 ≤ S + 4000 * Zb)
    (hvofB : ∀ τ < nT, ∀ ρ < lab.cR τ, ∀ g < lab.nLab τ, vofB τ ρ g = (lab.vOf τ ρ g).elim 0 (fun v => v.val + 1)) :
    ∀ τ < nT, ∀ ρ < lab.cR τ, ∀ g < lab.nLab τ,
      (sr2lnkrtTuFeRB lab τ + ρ) * nI + g < nV ∧
      sr2lnkrtTuAsNU1Flat (sr2lnkrtTuFeRB lab) nT nI vofB ((sr2lnkrtTuFeRB lab τ + ρ) * nI + g) =
        (lab.vOf τ ρ g).elim 0 (fun v => v.val + 1) ∧
      (sr2lnkrtTuFeRB lab τ + ρ) * nI + g + nI + ρ + sr2lnkrtTuFeRB lab τ + τ + 1 ≤ S + 4000 * Zb := by
  intro τ hτ ρ hρ g hg
  have hmono : Monotone (sr2lnkrtTuFeRB lab) := fun a b hab => sum_le_sum_of_subset (range_subset_range.2 hab)
  have hρ' : ρ < sr2lnkrtTuFeRB lab (τ + 1) - sr2lnkrtTuFeRB lab τ := by
    rw [sr2lnkrtTuFe_RB_succ]; omega
  have hgI := lt_of_lt_of_le hg (hnLab τ hτ)
  have hlt := sr2lnkrtTuAsNU5_idx_lt hmono rfl hτ hρ' hgI
  have hRB : sr2lnkrtTuFeRB lab τ + lab.cR τ ≤ sr2lnkrtTuFeRB lab nT := sr2lnkrtTuFe_RB_le hτ
  refine ⟨by have hc := Nat.mul_comm nI (sr2lnkrtTuFeRB lab nT); omega, ?_, ?_⟩
  · rw [sr2lnkrtTuAsNU5_flat hmono hnI hτ hρ' hgI]; exact hvofB τ hτ ρ hρ g hg
  · have h1 : (sr2lnkrtTuFeRB lab τ + ρ) * nI + g < nV := by have hc := Nat.mul_comm nI (sr2lnkrtTuFeRB lab nT); omega
    omega

/-- `hrcl` of the live range with `phv := ξ.val` and `sh` the NU1 shift table. -/
theorem sr2lnkrtTuAsNU5_hrcl {numR numJ nPv w : ℕ} {lab : Sr2ltmLab numR numJ nPv} {nT nI nR nPh : ℕ}
    {rclB : ℕ → ℕ → ℕ → ℕ} {ξ : ℕ → ZMod (2 ^ w)} {sh : ℕ → ℕ → ℕ → ℕ}
    (hnI : 0 < nI) (hnLab : ∀ τ < nT, lab.nLab τ ≤ nI) (htot : sr2lnkrtTuFeRB lab nT * nI ≤ nR)
    (hsh : ∀ τ ρ g, sh τ ρ g = if (lab.vOf τ ρ g).isSome then (sr2ltmShR ξ lab τ ρ g).val else 0)
    (hun : ∀ τ, lab.un τ = true)
    (hrclB : ∀ τ < nT, ∀ ρ < lab.cR τ, ∀ g < lab.nLab τ, (lab.vOf τ ρ g).isSome →
      rclB τ ρ g = lab.rcl τ ρ g ∧ lab.rcl τ ρ g < nPh) :
    ∀ τ < nT, ∀ ρ < lab.cR τ, ∀ g < lab.nLab τ, (lab.vOf τ ρ g).elim 0 (fun v => v.val + 1) ≠ 0 →
      ∃ r, (sr2lnkrtTuFeRB lab τ + ρ) * nI + g < nR ∧
        sr2lnkrtTuAsNU1Flat (sr2lnkrtTuFeRB lab) nT nI rclB ((sr2lnkrtTuFeRB lab τ + ρ) * nI + g) = r ∧
        r < nPh ∧ (fun c => (ξ c).val) r = sh τ ρ g := by
  intro τ hτ ρ hρ g hg hne
  have hmono : Monotone (sr2lnkrtTuFeRB lab) := fun a b hab => sum_le_sum_of_subset (range_subset_range.2 hab)
  have hρ' : ρ < sr2lnkrtTuFeRB lab (τ + 1) - sr2lnkrtTuFeRB lab τ := by
    rw [sr2lnkrtTuFe_RB_succ]; omega
  have hgI := lt_of_lt_of_le hg (hnLab τ hτ)
  have hlt := sr2lnkrtTuAsNU5_idx_lt hmono rfl hτ hρ' hgI
  have hsome : (lab.vOf τ ρ g).isSome := by
    cases hv : lab.vOf τ ρ g with
    | none => simp [hv] at hne
    | some v => simp
  obtain ⟨e1, e2⟩ := hrclB τ hτ ρ hρ g hg hsome
  refine ⟨lab.rcl τ ρ g, by have hc := Nat.mul_comm nI (sr2lnkrtTuFeRB lab nT); omega, ?_, e2, ?_⟩
  · rw [sr2lnkrtTuAsNU5_flat hmono hnI hτ hρ' hgI]; exact e1
  · simp only [hsh, hsome, if_true, sr2ltmShR, hun]

/-- `hsh0`. -/
theorem sr2lnkrtTuAsNU5_hsh0 {numR numJ nPv w : ℕ} {lab : Sr2ltmLab numR numJ nPv} {ξ : ℕ → ZMod (2 ^ w)}
    {sh : ℕ → ℕ → ℕ → ℕ}
    (hsh : ∀ τ ρ g, sh τ ρ g = if (lab.vOf τ ρ g).isSome then (sr2ltmShR ξ lab τ ρ g).val else 0) :
    ∀ τ ρ g, (lab.vOf τ ρ g).elim 0 (fun v => v.val + 1) = 0 → sh τ ρ g = 0 := by
  intro τ ρ g h0
  rw [hsh]
  cases hv : lab.vOf τ ρ g with
  | none => simp
  | some v => simp [hv] at h0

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
# Nested kind RAM, wTups package: guards, `tt` arrays, `itm` assembly (`ModSr2LayNestedKindRamTuAsNU5e`)

Prefix `sr2lnkrtTuAsNU5`. Agent NU5.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section Guards

variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0) {Zb : ℕ}

theorem sr2lnkrtTuAsNU5_eOff_le {j : ℕ} (hj : j ≤ numR) : csr.eOff j ≤ csr.eOff numR := by
  have : ∀ k, j ≤ k → k ≤ numR → csr.eOff j ≤ csr.eOff k := by
    intro k hjk
    induction k, hjk using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ k hk ih => intro hk1; exact le_trans (ih (by omega)) (csr.heOff_mono k (by omega))
  exact this numR hj le_rfl

/-- `ox.y` guarded: live values and `<= Zb` everywhere (`hZ : eOff numR <= Zb`). -/
theorem sr2lnkrtTuAsNU5_oxY (hZ : csr.eOff numR ≤ Zb) :
    (∀ i j, j ≤ numR → (fun (_ j : ℕ) => if j ≤ numR then csr.eOff j else 0) i j = csr.eOff j) ∧
    ∀ i j, (fun (_ j : ℕ) => if j ≤ numR then csr.eOff j else 0) i j ≤ Zb := by
  refine ⟨fun i j hj => by simp [hj], fun i j => ?_⟩
  by_cases hj : j ≤ numR
  · simp only [hj, if_true]; exact le_trans (sr2lnkrtTuAsNU5_eOff_le csr hj) hZ
  · simp [hj]

/-- `lo.y` guarded (`hZ : lOff (numR*numJ) <= Zb`). -/
theorem sr2lnkrtTuAsNU5_loY (hZ : csr.lOff (numR * numJ) ≤ Zb) :
    (∀ j ≤ numR * numJ, (fun j : ℕ => if j ≤ numR * numJ then csr.lOff j else 0) j = csr.lOff j) ∧
    ∀ j, (fun j : ℕ => if j ≤ numR * numJ then csr.lOff j else 0) j ≤ Zb := by
  refine ⟨fun j hj => by simp [hj], fun j => ?_⟩
  by_cases hj : j ≤ numR * numJ
  · simp only [hj, if_true]; exact le_trans (csr.lOff_mono_le hj le_rfl) hZ
  · simp [hj]

/-- `lv'.y` guarded (package hypothesis `hLw`: the sorted values are `<= Zb`, e.g. `< 2^w <= Zb`). -/
theorem sr2lnkrtTuAsNU5_lvY (hLw : ∀ p < csr.lOff (numR * numJ), (μ0 (csr.L_VAL + p)).toNat ≤ Zb) :
    (∀ p < csr.lOff (numR * numJ), (fun p : ℕ => if p < csr.lOff (numR * numJ) then (μ0 (csr.L_VAL + p)).toNat else 0) p =
      (μ0 (csr.L_VAL + p)).toNat) ∧
    ∀ p, (fun p : ℕ => if p < csr.lOff (numR * numJ) then (μ0 (csr.L_VAL + p)).toNat else 0) p ≤ Zb := by
  refine ⟨fun p hp => by simp [hp], fun p => ?_⟩
  by_cases hp : p < csr.lOff (numR * numJ)
  · simp only [hp, if_true]; exact hLw p hp
  · simp [hp]

end Guards

/-- Bound of a guarded product table: `SB = XpV (guarded cr) (guarded cj)` is `<= Zb` at every index
(`hS : Σ_{j<nT} cR*cJ <= Zb`, the SZ6 count `nSL`). -/
theorem sr2lnkrtTuAsNU5_sb_le {a b : ℕ → ℕ} {nT Zb : ℕ} (hS : ∑ j ∈ range nT, a j * b j ≤ Zb) (i : ℕ) :
    sr2lnkrtTuXpV (fun τ => if τ < nT then a τ else 0) (fun τ => if τ < nT then b τ else 0) i ≤ Zb := by
  unfold sr2lnkrtTuXpV
  calc ∑ j ∈ range i, (if j < nT then a j else 0) * (if j < nT then b j else 0)
      = ∑ j ∈ range i, if j < nT then a j * b j else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j < nT <;> simp [hj]
    _ = ∑ j ∈ (range i).filter (· < nT), a j * b j := (Finset.sum_filter _ _).symm
    _ ≤ ∑ j ∈ range nT, a j * b j := by
        refine Finset.sum_le_sum_of_subset ?_
        intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; exact hj.2
    _ ≤ Zb := hS

/-- Guarded array `<= Zb` from the live bound. -/
theorem sr2lnkrtTuAsNU5_guard_le {a : ℕ → ℕ} {n Zb : ℕ} (h : ∀ τ < n, a τ ≤ Zb) :
    ∀ τ, (if τ < n then a τ else 0) ≤ Zb := fun τ => by
  by_cases hτ : τ < n
  · simp only [hτ, if_true]; exact h τ hτ
  · simp [hτ]


/-- `cR τ`, `FeRB τ` `<= Zb` from the total `FeRB nT <= Zb`. -/
theorem sr2lnkrtTuAsNU5_RB_le {numR numJ nPv : ℕ} {lab : Sr2ltmLab numR numJ nPv} {nT Zb : ℕ}
    (h : sr2lnkrtTuFeRB lab nT ≤ Zb) :
    (∀ τ ≤ nT, sr2lnkrtTuFeRB lab τ ≤ Zb) ∧ (∀ τ < nT, lab.cR τ ≤ Zb) := by
  have hm : ∀ τ ≤ nT, sr2lnkrtTuFeRB lab τ ≤ sr2lnkrtTuFeRB lab nT := fun τ hτ =>
    sum_le_sum_of_subset (range_subset_range.2 hτ)
  refine ⟨fun τ hτ => le_trans (hm τ hτ) h, fun τ hτ => ?_⟩
  have := sr2lnkrtTuFe_RB_le (lab := lab) hτ
  omega

/-- `cJ τ <= Zb` from `FeSB nT <= Zb` and `1 <= cR τ`. -/
theorem sr2lnkrtTuAsNU5_cJ_le {numR numJ nPv : ℕ} {lab : Sr2ltmLab numR numJ nPv} {nT Zb : ℕ}
    (h : sr2lnkrtTuFeSB lab nT ≤ Zb) (hc : ∀ τ < nT, 1 ≤ lab.cR τ) : ∀ τ < nT, lab.cJ τ ≤ Zb := by
  intro τ hτ
  have h1 := sr2lnkrtTuFe_SB_le (lab := lab) hτ
  have h2 : lab.cJ τ ≤ lab.cR τ * lab.cJ τ := Nat.le_mul_of_pos_left _ (hc τ hτ)
  omega

/-- **`itm` assembly** (the derived fields; `vofv rclv phv` and their live-range rules are inputs, see `_hvof _hrcl _hsh0`). -/
theorem sr2lnkrtTuAsNU5_itmMk {lim : Limits} {P : Program} {numR numJ nPv : ℕ} {lab : Sr2ltmLab numR numJ nPv}
    {sh : ℕ → ℕ → ℕ → ℕ} {D B0 E Zb p A : ℕ} {hv : List ℕ} {nI VOF RCL PH nT nU IB RB NL nIB nRB nNL nV nR nPh : ℕ}
    {ibv rbv nlv vofv rclv phv : ℕ → ℕ}
    (Pr : sr2lnkrtTuAsG2Pr P D hv.length p (sr2lnkrtTuIpE hv.length (sr2lnkrtTuTlItE2 hv.length 4 5) (sr2lnkrtTuTlItE3 hv.length 4 5 6 7)))
    (hnU : sr2lnkrtTuFiIB lab nT = nU) (hAr : B0 + hv.length ≤ A ∧ A + 4 * nU ≤ E)
    (e : hv = [IB, nT, RB, NL, nI, VOF, RCL, PH]) (hvl : hv.length ≤ sr2lnkrtTuLayK)
    (hvW : IB ≤ lim.space + Zb ∧ nT ≤ lim.space + Zb ∧ RB ≤ lim.space + Zb ∧ NL ≤ lim.space + Zb ∧ nI ≤ lim.space + Zb ∧
      VOF ≤ lim.space + Zb ∧ RCL ≤ lim.space + Zb ∧ PH ≤ lim.space + Zb)
    (znT : nT ≤ Zb) (znU : nU ≤ Zb) (zRB : sr2lnkrtTuFeRB lab nT ≤ Zb)
    (hnIB : nT + 1 ≤ nIB) (hnRB : nT ≤ nRB) (hnNL : nT ≤ nNL)
    (hibv : ∀ c ≤ nT, ibv c = sr2lnkrtTuFiIB lab c) (hrbv : ∀ τ < nT, rbv τ = sr2lnkrtTuFeRB lab τ)
    (hnlv : ∀ τ < nT, nlv τ = lab.nLab τ) (hnlW : ∀ τ < nT, nlv τ ≤ Zb)
    (hvofW : ∀ i, vofv i ≤ Zb) (hrclW : ∀ i, rclv i ≤ Zb) (hphW : ∀ i, phv i ≤ Zb)
    (hvof : ∀ τ < nT, ∀ ρ < lab.cR τ, ∀ g < lab.nLab τ,
      (sr2lnkrtTuFeRB lab τ + ρ) * nI + g < nV ∧
      vofv ((sr2lnkrtTuFeRB lab τ + ρ) * nI + g) = (lab.vOf τ ρ g).elim 0 (fun v => v.val + 1) ∧
      (sr2lnkrtTuFeRB lab τ + ρ) * nI + g + nI + ρ + sr2lnkrtTuFeRB lab τ + τ + 1 ≤ lim.space + 4000 * Zb)
    (hrcl : ∀ τ < nT, ∀ ρ < lab.cR τ, ∀ g < lab.nLab τ, (lab.vOf τ ρ g).elim 0 (fun v => v.val + 1) ≠ 0 →
      ∃ r, (sr2lnkrtTuFeRB lab τ + ρ) * nI + g < nR ∧ rclv ((sr2lnkrtTuFeRB lab τ + ρ) * nI + g) = r ∧
        r < nPh ∧ phv r = sh τ ρ g)
    (hsh0 : ∀ τ < nT, ∀ ρ < lab.cR τ, ∀ g < lab.nLab τ, (lab.vOf τ ρ g).elim 0 (fun v => v.val + 1) = 0 → sh τ ρ g = 0) :
    Sr2lnkrtTuTLItm lim P lab sh D B0 E Zb p A hv nI VOF RCL PH nT nU IB RB NL nIB nRB nNL nV nR nPh ibv rbv nlv vofv rclv phv := by
  obtain ⟨hl, h0, h1, h2, h3, h4, h5, h6, h7⟩ := sr2lnkrtTuAsNU5_hv e
  have hmono : ∀ τ ≤ nT, sr2lnkrtTuFeRB lab τ ≤ sr2lnkrtTuFeRB lab nT := fun τ hτ =>
    sum_le_sum_of_subset (range_subset_range.2 hτ)
  have hmonoI : ∀ τ ≤ nT, sr2lnkrtTuFiIB lab τ ≤ sr2lnkrtTuFiIB lab nT := fun τ hτ =>
    sum_le_sum_of_subset (range_subset_range.2 hτ)
  refine ⟨Pr, hnU, hAr, hvl, by omega, h4, h5, h6, h7, h1, h0, h2, h3,
    sr2lnkrtTuAsNU5_hvW e hvW.1 hvW.2.1 hvW.2.2.1 hvW.2.2.2.1 hvW.2.2.2.2.1 hvW.2.2.2.2.2.1 hvW.2.2.2.2.2.2.1
      hvW.2.2.2.2.2.2.2, znT, znU, zRB, fun τ hτ => le_trans (hmono τ hτ.le) zRB, hnIB, hnRB, hnNL, hibv, hrbv, hnlv,
    fun c hc => by rw [hibv c hc]; exact le_trans (hmonoI c hc) (by rw [hnU]; exact znU), hnlW, hvofW, hrclW, hphW,
    hvof, hrcl, hsh0⟩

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
# Nested kind RAM, wTups package: the copy-stage records `eiN edN oxN stN phN loN lvN`, `nl`, from lower-level hypotheses (`ModSr2LayNestedKindRamTuAsNU7a`)

Prefix `sr2lnkrtTuAsNU7`. Agent NU7. Lemmas `sr2lnkrtTuAsNU7_<field>_of : <lower hyps> -> <exact field type of Sr2lnkrtTuNum>` at `pl = sr2lnkrtTuAsNU5Pl ..`
(`hpl : pl = NU5Pl ..`, then `subst`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

section

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)
  {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
  (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
  (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
  (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
  (vofB rclB : ℕ → ℕ → ℕ → ℕ)
  (lim : Limits) (PB D E Zb S0 : ℕ)
  (pl : Sr2lnkrtTuTLPl numR numJ nPv)

/-- `ei`. -/
theorem sr2lnkrtTuAsNU7_eiN_of
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0)
    (hZb : cfg.Zb = Zb)
    (hAr : ∀ s ∈ sr2lnkrtTuTLSlots h pl, B0 + sr2lnkrtTuLayK ≤ s.1 ∧ s.1 + s.2 ≤ E)
    (At : Sr2lnkrtTuAsNU2At Zb z numR numJ numI (csr.eOff numR) (csr.lOff (numR * numJ)) F.nCls)
    (hloc : csr.E_I + csr.eOff numR ≤ B0) (hB0 : B0 ≤ lim.space) (hnI : numI ≤ Zb) {PB D : ℕ} :
    Sr2lnkrtTuTLCp lim PB D B0 E Zb μ0 pl.ei.p pl.ei.A pl.ei.nb pl.ei.Src pl.psEI.c pl.psEI.c pl.ei.y := by
  have hA := hAr (pl.ei.A, pl.psEI.c) (by simp [sr2lnkrtTuTLSlots])
  subst hpl
  subst hZb
  exact sr2lnkrtTuAsNU2_eiN csr At hA hloc hB0 hnI

/-- `ed`. -/
theorem sr2lnkrtTuAsNU7_edN_of
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0)
    (hZb : cfg.Zb = Zb)
    (hAr : ∀ s ∈ sr2lnkrtTuTLSlots h pl, B0 + sr2lnkrtTuLayK ≤ s.1 ∧ s.1 + s.2 ≤ E)
    (At : Sr2lnkrtTuAsNU2At Zb z numR numJ numI (csr.eOff numR) (csr.lOff (numR * numJ)) F.nCls)
    (hloc : csr.E_D + csr.eOff numR ≤ B0) (hB0 : B0 ≤ lim.space) (hw : 2 ^ w ≤ Zb) {PB D : ℕ} :
    Sr2lnkrtTuTLCp lim PB D B0 E Zb μ0 pl.ed.p pl.ed.A pl.ed.nb pl.ed.Src pl.psEI.c pl.psEI.c pl.ed.y := by
  have hA := hAr (pl.ed.A, pl.psEI.c) (by simp [sr2lnkrtTuTLSlots])
  subst hpl
  subst hZb
  exact sr2lnkrtTuAsNU2_edN csr At hA hloc hB0 hw

/-- `ph`. -/
theorem sr2lnkrtTuAsNU7_phN_of
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0)
    (hZb : cfg.Zb = Zb)
    (hAr : ∀ s ∈ sr2lnkrtTuTLSlots h pl, B0 + sr2lnkrtTuLayK ≤ s.1 ∧ s.1 + s.2 ≤ E)
    (At : Sr2lnkrtTuAsNU2At Zb z numR numJ numI (csr.eOff numR) (csr.lOff (numR * numJ)) F.nCls)
    (hloc : cfg.phSrc + F.nCls ≤ B0) (hB0 : B0 ≤ lim.space) (hw : 2 ^ w ≤ Zb)
    (hμ : ∀ i < F.nCls, μ0 (cfg.phSrc + i) = (((ξ i).val : ℕ) : ℤ)) {PB D : ℕ} :
    Sr2lnkrtTuTLCp lim PB D B0 E Zb μ0 pl.ph.p pl.ph.A pl.ph.nb pl.ph.Src pl.psPH.c pl.ph.nC pl.ph.y := by
  have hA := hAr (pl.ph.A, pl.psPH.c) (by simp [sr2lnkrtTuTLSlots])
  subst hpl
  subst hZb
  exact sr2lnkrtTuAsNU2_phN At hA hloc hB0 hw hμ

/-- `lo`. -/
theorem sr2lnkrtTuAsNU7_loN_of
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0)
    (hZb : cfg.Zb = Zb)
    (hAr : ∀ s ∈ sr2lnkrtTuTLSlots h pl, B0 + sr2lnkrtTuLayK ≤ s.1 ∧ s.1 + s.2 ≤ E)
    (At : Sr2lnkrtTuAsNU2At Zb z numR numJ numI (csr.eOff numR) (csr.lOff (numR * numJ)) F.nCls)
    (hloc : csr.L_OFF + (numR * numJ + 1) ≤ B0) (hB0 : B0 ≤ lim.space) (hZl : csr.lOff (numR * numJ) ≤ Zb) {PB D : ℕ} :
    Sr2lnkrtTuTLCp lim PB D B0 E Zb μ0 pl.lo.p pl.lo.A pl.lo.nb pl.lo.Src pl.psLO.c pl.lo.nC pl.lo.y := by
  have hA := hAr (pl.lo.A, pl.psLO.c) (by simp [sr2lnkrtTuTLSlots])
  subst hpl
  subst hZb
  have hy := sr2lnkrtTuAsNU5_loY csr hZl
  exact sr2lnkrtTuAsNU2_loN csr At hA hloc hB0 hy.1 hy.2

/-- `lv'`. -/
theorem sr2lnkrtTuAsNU7_lvN_of
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0)
    (hZb : cfg.Zb = Zb)
    (hAr : ∀ s ∈ sr2lnkrtTuTLSlots h pl, B0 + sr2lnkrtTuLayK ≤ s.1 ∧ s.1 + s.2 ≤ E)
    (At : Sr2lnkrtTuAsNU2At Zb z numR numJ numI (csr.eOff numR) (csr.lOff (numR * numJ)) F.nCls)
    (hloc : csr.L_VAL + csr.lOff (numR * numJ) ≤ B0) (hB0 : B0 ≤ lim.space)
    (hLnn : ∀ q < csr.lOff (numR * numJ), 0 ≤ μ0 (csr.L_VAL + q))
    (hLw : ∀ p < csr.lOff (numR * numJ), (μ0 (csr.L_VAL + p)).toNat ≤ Zb) {PB D : ℕ} :
    Sr2lnkrtTuTLCp lim PB D B0 E Zb μ0 pl.lv'.p pl.lv'.A pl.lv'.nb pl.lv'.Src pl.psLV.c pl.lv'.nC pl.lv'.y := by
  have hA := hAr (pl.lv'.A, pl.psLV.c) (by simp [sr2lnkrtTuTLSlots])
  subst hpl
  subst hZb
  have hy := sr2lnkrtTuAsNU5_lvY (csr := csr) hLw
  exact sr2lnkrtTuAsNU2_lvN csr At hA hloc hB0 hLnn hy.1 hy.2

/-- `ox`. -/
theorem sr2lnkrtTuAsNU7_oxN_of
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0)
    (hZb : cfg.Zb = Zb)
    (hAr : ∀ s ∈ sr2lnkrtTuTLSlots h pl, B0 + sr2lnkrtTuLayK ≤ s.1 ∧ s.1 + s.2 ≤ E)
    (At : Sr2lnkrtTuAsNU2At Zb z numR numJ numI (csr.eOff numR) (csr.lOff (numR * numJ)) F.nCls)
    (hloc : csr.E_OFF + (numR + 1) ≤ B0) (hB0 : B0 ≤ lim.space) (hZe : csr.eOff numR ≤ Zb) {PB D : ℕ} :
    Sr2lnkrtTuTLSt lim PB D B0 E Zb μ0 pl.ox.p pl.ox.A pl.ox.nb pl.ox.Tt pl.ox.nJ 1 pl.ox.y := by
  have hA := hAr (pl.ox.A, pl.ox.nJ + 1) (by simp [sr2lnkrtTuTLSlots])
  subst hpl
  subst hZb
  have hy := sr2lnkrtTuAsNU5_oxY csr hZe
  exact sr2lnkrtTuAsNU2_oxN csr At hA hloc hB0 hy.1 hy.2

/-- `st`. -/
theorem sr2lnkrtTuAsNU7_stN_of
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0)
    (hZb : cfg.Zb = Zb)
    (hAr : ∀ s ∈ sr2lnkrtTuTLSlots h pl, B0 + sr2lnkrtTuLayK ≤ s.1 ∧ s.1 + s.2 ≤ E)
    (At : Sr2lnkrtTuAsNU2At Zb z numR numJ numI (csr.eOff numR) (csr.lOff (numR * numJ)) F.nCls)
    (hloc : csr.T_TAB + numI * numJ ≤ B0) (hB0 : B0 ≤ lim.space) (hw : 2 ^ w ≤ Zb) {PB D : ℕ} :
    Sr2lnkrtTuTLSt lim PB D B0 E Zb μ0 pl.st.p pl.st.A pl.st.nb pl.st.Tt pl.st.nJ pl.psST.c pl.st.y := by
  have hA := hAr (pl.st.A, (pl.st.nJ + 1) * pl.psST.c) (by simp [sr2lnkrtTuTLSlots])
  subst hpl
  subst hZb
  exact sr2lnkrtTuAsNU2_stN csr At hA hloc hB0 hw

/-- `nl` (`nlv` is the slot tie `h.ex 4 = pl.nI`, kept as a hypothesis). -/
theorem sr2lnkrtTuAsNU7_nl_of {P : Program} {D : ℕ}
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0)
    (hZb : cfg.Zb = Zb)
    (hAr : ∀ s ∈ sr2lnkrtTuTLSlots h pl, B0 + sr2lnkrtTuLayK ≤ s.1 ∧ s.1 + s.2 ≤ E)
    (Pr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.nlP (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuTlNlE sr2lnkrtTuLayK sr2lnkrtTuSlCb (sr2lnkrtTuSlEx 4))))
    (hnT : h.nT ≤ Zb) (one : 1 ≤ Zb) (hnI : pl.nI ≤ Zb) :
    Sr2lnkrtTuTLNl lim P h D B0 E Zb pl.nlP pl.nlA pl.nlNb pl.nI h.Cb h.nT sr2lnkrtTuSlCb (sr2lnkrtTuSlEx 4)
      (sr2lnkrtTuAsTMBbf pl) := by
  have hA := hAr (pl.nlA, h.nT) (by simp [sr2lnkrtTuTLSlots])
  subst hpl
  subst hZb
  exact sr2lnkrtTuAsNU2_nl (bb := (sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0).bb) Pr hA hnT one hnI

/-- `tt`. -/
theorem sr2lnkrtTuAsNU7_tt_of {P : Program} {D : ℕ}
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0)
    (hZb : cfg.Zb = Zb)
    (hAr : ∀ s ∈ sr2lnkrtTuTLSlots h pl, B0 + sr2lnkrtTuLayK ≤ s.1 ∧ s.1 + s.2 ≤ E)
    (Pr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.tt.p (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuTlTTE sr2lnkrtTuLayK pl.tt.pIn pl.tt.pOut pl.sig.nG sr2lnkrtTuSlCb (sr2lnkrtTuSlEx 6) (sr2lnkrtTuSlEx 7)
        (sr2lnkrtTuSlEx 10) (sr2lnkrtTuSlEx 8) (sr2lnkrtTuSlEx 11) sr2lnkrtTuSlO (sr2lnkrtTuSlEx 9))))
    (hz : h.nT = z.nT) (h8 : 8 * h.nT ≤ Zb) (hnT1 : 1 ≤ h.nT) (one : 1 ≤ Zb)
    (hRB : sr2lnkrtTuFeRB pl.lab h.nT ≤ Zb) (hSB : sr2lnkrtTuFeSB pl.lab h.nT ≤ Zb)
    (hc1 : ∀ τ < h.nT, 1 ≤ pl.lab.cR τ)
    (hpj : ∀ τ ≤ h.nT, pj τ ≤ Zb) (hoff : ∀ τ ≤ h.nT, off τ ≤ Zb)
    (hpIn : pl.tt.pIn ≤ Zb) (hpOut : pl.tt.pOut ≤ Zb) (hJB : pl.tt.JB ≤ lim.space) (hSG : pl.tt.SG ≤ lim.space)
    (hGT : pl.sig.nG * h.nT ≤ Zb) :
    Sr2lnkrtTuTLTT lim P h D B0 E Zb pl.tt.p pl.tt.A pl.tt.nb pl.tt.pIn pl.tt.pOut pl.tt.JB pl.tt.SG pl.sig.nG h.Cb
      pl.CRa pl.CJa pl.OJa pl.OWa pl.sbA h.nT pl.nCR pl.nCJ pl.nOJ pl.nOW (h.nT + 1) sr2lnkrtTuSlCb (sr2lnkrtTuSlEx 6)
      (sr2lnkrtTuSlEx 7) (sr2lnkrtTuSlEx 10) (sr2lnkrtTuSlEx 8) (sr2lnkrtTuSlEx 11) sr2lnkrtTuSlO (sr2lnkrtTuSlEx 9)
      (sr2lnkrtTuAsTMBbf pl) pl.cr pl.cj pl.oj pl.ow (sr2lnkrtTuXpV pl.cr pl.cj) := by
  have hA := hAr (pl.tt.A, 8 * h.nT) (by simp [sr2lnkrtTuTLSlots])
  have tabs := sr2lnkrtTuAsNU5_tabs Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0
  rw [← hpl] at tabs
  obtain ⟨-, ⟨-, hnCR⟩, ⟨-, hnCJ⟩, ⟨-, hnOJ⟩, ⟨-, hnOW⟩, hcr, hcj, hoj, how, -, -, -, -, -, -, hlab⟩ := tabs
  rw [hlab] at hRB hSB hc1
  have hRBle := sr2lnkrtTuAsNU5_RB_le hRB
  have hcJle := sr2lnkrtTuAsNU5_cJ_le hSB hc1
  subst hpl
  subst hZb
  have hcrF : (sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0).cr =
      fun τ => if τ < h.nT then (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).cR τ else 0 := by
    funext τ
    by_cases hτ : τ < h.nT
    · rw [hcr τ hτ]; simp [hτ]
    · simp [sr2lnkrtTuAsNU5Pl, hτ]
  have hcjF : (sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0).cj =
      fun τ => if τ < h.nT then (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).cJ τ else 0 := by
    funext τ
    by_cases hτ : τ < h.nT
    · rw [hcj τ hτ]; simp [hτ]
    · simp [sr2lnkrtTuAsNU5Pl, hτ]
  refine sr2lnkrtTuAsNU2_tt Pr hA h8 hnT1 le_rfl ?_ ?_ ?_ ?_ (by omega) ?_ ?_ ?_ ?_ ?_ ?_ hpIn hpOut hJB hSG hGT
  · rw [hnCR, hz]
  · rw [hnCJ, hz]
  · rw [hnOJ, hz]; omega
  · rw [hnOW, hz]; omega
  · intro τ; unfold sr2lnkrtTuAsTMBbf; split_ifs <;> omega
  · intro τ; rw [hcrF]; exact sr2lnkrtTuAsNU5_guard_le hRBle.2 τ
  · intro τ; rw [hcjF]; exact sr2lnkrtTuAsNU5_guard_le hcJle τ
  · intro τ
    by_cases hτ : τ ≤ h.nT
    · rw [hoj τ hτ]; exact hpj τ hτ
    · simp [sr2lnkrtTuAsNU5Pl, hτ]
  · intro τ
    by_cases hτ : τ ≤ h.nT
    · rw [how τ hτ]; exact hoff τ hτ
    · simp [sr2lnkrtTuAsNU5Pl, hτ]
  · intro i; rw [hcrF, hcjF]; exact sr2lnkrtTuAsNU5_sb_le hSB i

/-- the ChA table block lies below `ChAE`: `CRa + (nT+1) <= ChAE` and `CJa + (nT+1) <= ChAE`. -/
theorem sr2lnkrtTuAsNU7_ch_lt (B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuChACR B0 z + (z.nT + 1) ≤ sr2lnkrtTuChAE B0 z ∧ sr2lnkrtTuChACJ B0 z + (z.nT + 1) ≤ sr2lnkrtTuChAE B0 z := by
  have hc := sr2lnkrtTuLay_mono B0 z
  have hWBe : sr2lnkrtTuLayWB B0 z = sr2lnkrtTuLayDWE B0 z + z.nE * z.nW + (5 * z.nT + 2) := rfl
  simp only [sr2lnkrtTuChAE, sr2lnkrtTuChAONES, sr2lnkrtTuChACJ, sr2lnkrtTuChACN, sr2lnkrtTuChACR, sr2lnkrtTuChAID]
  omega

theorem sr2lnkrtTuAsNU7_xpv_succ (f g : ℕ → ℕ) (n : ℕ) : sr2lnkrtTuXpV f g (n + 1) = sr2lnkrtTuXpV f g n + f n * g n := by
  unfold sr2lnkrtTuXpV; rw [Finset.sum_range_succ]

/-- `sb`. `hge`: every placed slot starts at or after `S0` (`PL1_slots_ge`), `hS0 : ChAE <= S0` (`PL1S0 = max (ChAE + nTg) ..`). -/
theorem sr2lnkrtTuAsNU7_sb_of {P : Program} {D : ℕ}
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0)
    (hAr : ∀ s ∈ sr2lnkrtTuTLSlots h pl, B0 + sr2lnkrtTuLayK ≤ s.1 ∧ s.1 + s.2 ≤ E)
    (hge : ∀ s ∈ sr2lnkrtTuTLSlots h pl, S0 ≤ s.1) (hS0 : sr2lnkrtTuChAE B0 z ≤ S0)
    (Pr : sr2lnkrtTuAsG2Pr P D 3 pl.sbP sr2lnkrtTuXpE)
    (hz : h.nT = z.nT)
    (hRB : sr2lnkrtTuFeRB pl.lab h.nT ≤ Zb) (hSB : sr2lnkrtTuFeSB pl.lab h.nT ≤ Zb)
    (hc1 : ∀ τ < h.nT, 1 ≤ pl.lab.cR τ) :
    Sr2lnkrtTuTLPk lim P z D B0 E Zb pl.sbP pl.sbA pl.CRa pl.CJa pl.nCR pl.nCJ pl.cr pl.cj := by
  have hA := hAr (pl.sbA, h.nT + 1) (by simp [sr2lnkrtTuTLSlots])
  have hg := hge (pl.sbA, h.nT + 1) (by simp [sr2lnkrtTuTLSlots])
  have tabs := sr2lnkrtTuAsNU5_tabs Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0
  rw [← hpl] at tabs
  obtain ⟨-, ⟨hCR, hnCR⟩, ⟨hCJ, hnCJ⟩, -, -, hcr, hcj, -, -, -, -, -, -, -, -, hlab⟩ := tabs
  rw [hlab] at hRB hSB hc1
  have hRBle := sr2lnkrtTuAsNU5_RB_le hRB
  have hcJle := sr2lnkrtTuAsNU5_cJ_le hSB hc1
  have hch := sr2lnkrtTuAsNU7_ch_lt B0 z
  rw [← hCR, ← hCJ] at hch
  simp only at hA hg
  subst hpl
  have hcrF : (sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0).cr =
      fun τ => if τ < h.nT then (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).cR τ else 0 := by
    funext τ
    by_cases hτ : τ < h.nT
    · rw [hcr τ hτ]; simp [hτ]
    · simp [sr2lnkrtTuAsNU5Pl, hτ]
  have hcjF : (sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0).cj =
      fun τ => if τ < h.nT then (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).cJ τ else 0 := by
    funext τ
    by_cases hτ : τ < h.nT
    · rw [hcj τ hτ]; simp [hτ]
    · simp [sr2lnkrtTuAsNU5Pl, hτ]
  refine ⟨Pr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hz]; exact ⟨by omega, hA.2⟩
  · rw [← hz]; refine ⟨by omega, Or.inl (by omega)⟩
  · rw [← hz]; refine ⟨by omega, Or.inl (by omega)⟩
  · rw [hnCR]
  · rw [hnCJ]
  · intro j; rw [hcrF]; exact sr2lnkrtTuAsNU5_guard_le hRBle.2 j
  · intro j; rw [hcjF]; exact sr2lnkrtTuAsNU5_guard_le hcJle j
  · rw [hcrF, hcjF]; exact sr2lnkrtTuAsNU5_sb_le hSB _

/-- `ib` (`hYr` from the +1 gap of the shifted placement, `NU5_hYr`). -/
theorem sr2lnkrtTuAsNU7_ib_of {P : Program} {D : ℕ}
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0)
    (hAr : ∀ s ∈ sr2lnkrtTuTLSlots h pl, B0 + sr2lnkrtTuLayK ≤ s.1 ∧ s.1 + s.2 ≤ E)
    (hge : ∀ s ∈ sr2lnkrtTuTLSlots h pl, S0 ≤ s.1) (hS0 : sr2lnkrtTuChAE B0 z ≤ S0)
    (Pr : sr2lnkrtTuAsG2Pr P D 3 pl.ibP sr2lnkrtTuXpE)
    (hz : h.nT = z.nT) (one : 1 ≤ Zb) (hnI : pl.nI ≤ Zb)
    (hRB : sr2lnkrtTuFeRB pl.lab h.nT ≤ Zb) (hIB : sr2lnkrtTuFiIB pl.lab h.nT ≤ Zb)
    (hnl : ∀ τ < h.nT, pl.lab.nLab τ = if pl.bb τ then pl.nI else 1) :
    Sr2lnkrtTuTLPk lim P z D B0 E Zb pl.ibP pl.ibA pl.CRa pl.nlA pl.nCR h.nT pl.cr (sr2lnkrtTuAsTMNlv h pl) := by
  have hA := hAr (pl.ibA, h.nT + 1) (by simp [sr2lnkrtTuTLSlots])
  have hg := hge (pl.ibA, h.nT + 1) (by simp [sr2lnkrtTuTLSlots])
  have tabs := sr2lnkrtTuAsNU5_tabs Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0
  rw [← hpl] at tabs
  obtain ⟨-, ⟨hCR, hnCR⟩, -, -, -, hcr, -, -, -, -, -, -, -, -, -, hlab⟩ := tabs
  rw [hlab] at hRB hIB hnl
  have hRBle := sr2lnkrtTuAsNU5_RB_le hRB
  have hch := (sr2lnkrtTuAsNU7_ch_lt B0 z).1
  rw [← hCR] at hch
  have hy := sr2lnkrtTuAsNU5_hYr Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0
  rw [← hpl] at hy
  have hibv := sr2lnkrtTuAsNU5_ibv h pl (fun τ hτ => by rw [hcr τ hτ, hlab]) (fun τ hτ => by rw [hlab]; exact hnl τ hτ)
  simp only at hA hg
  have hcr0 : pl.cr h.nT = 0 := by
    subst hpl; simp [sr2lnkrtTuAsNU5Pl]
  have hcrF : pl.cr = fun τ => if τ < h.nT then (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).cR τ else 0 := by
    funext τ
    by_cases hτ : τ < h.nT
    · rw [hcr τ hτ]; simp [hτ]
    · subst hpl; simp [sr2lnkrtTuAsNU5Pl, hτ]
  refine ⟨Pr, ?_, ?_, ⟨by rw [← hz]; omega, Or.inl (by rw [← hz]; exact hy)⟩, ?_, hz.ge, ?_, ?_, ?_⟩
  · rw [← hz]; exact ⟨by omega, hA.2⟩
  · rw [← hz]; refine ⟨by omega, Or.inl (by omega)⟩
  · rw [hnCR]
  · intro j; rw [hcrF]; exact sr2lnkrtTuAsNU5_guard_le hRBle.2 j
  · intro j
    unfold sr2lnkrtTuAsTMNlv sr2lnkrtTuBqSVal
    dsimp only
    unfold sr2lnkrtTuTlNlV
    split_ifs <;> omega
  · rw [← hz, sr2lnkrtTuAsNU7_xpv_succ, hcr0, Nat.zero_mul, Nat.add_zero, hibv _ le_rfl, hlab]
    exact hIB

section Sig

/-- **`sig`.** Package hypotheses (exact): the chain-A mask records `NT NE NP` (front chain at `mb := h.nT`), the times/rules
`heT htT heE htE heP htP` (the placement's `cfg.eT cfg.tT ..` equal the chain's `NxTB/NxMkT ..` objects), `hmk* : mk = N`, the value bridges `hv*`,
`hxW hκW hlW h1W` (`_col` + `nTag/nFam <= Zb`), `hdW`, `hnT : 1 <= nT`, `hnG`, `znG znGT zN` (`_sigNum`), `htG : 1 <= t*G`, `hWpos`, `hKc`, and the writer lemma `Pr`. -/
theorem sr2lnkrtTuAsNU7_sig_of {P : Program} {PB D : ℕ} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm) (done : List Sr2lnkrtTuChATab)
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0)
    (hAr : ∀ s ∈ sr2lnkrtTuTLSlots h pl, B0 + sr2lnkrtTuLayK ≤ s.1 ∧ s.1 + s.2 ≤ E)
    (Pr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.sig.p (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuTlSgB sr2lnkrtTuLayK (sr2lnkrtTuSlEx 54) (sr2lnkrtTuSlEx 24) pl.sig.eT pl.sig.eE pl.sig.eP pl.sig.nG))))
    (hnT : 1 ≤ h.nT) (hnG : 1 ≤ pl.sig.nG) (znG : pl.sig.nG ≤ Zb) (znGT : pl.sig.nG * h.nT ≤ Zb) (zN : pl.sig.N ≤ Zb)
    (htG : 1 ≤ t * sr2lnklG ent) (hWpos : 1 ≤ Γ.nktW) (hKc : 1 ≤ Γ.Kc) (one : 1 ≤ Zb)
    (hxW : ∀ τ, pl.xv τ ≤ Zb) (hκW : ∀ τ, pl.κv τ ≤ Zb) (hlW : ∀ τ, pl.lv τ ≤ Zb) (hdW : ∀ τ, pl.dw τ ≤ lim.space)
    (h1W : ∀ τ, pl.k1 τ ≤ Zb)
    -- the T mask
    {FT : Sr2lnkrexrF} {TabT MetaT WM0T WM1T : List ℕ} {JT WmT RmT MT WnT mkT XT wmT wm0T wm1T : ℕ}
    (NT : Sr2lnkrtTuChAMkT lim.word Λ FT h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.xv pl.κv TabT MetaT WM0T WM1T JT WmT RmT MT WnT mkT XT wmT wm0T wm1T)
    (hmkT : mkT = pl.sig.N)
    (heT : pl.sig.eT = sr2lnkrtTuNxTB TabT MetaT WM0T WM1T FT Λ WnT (3 + sr2lnkrtTuSlFR) (3 + sr2lnkrtTuSlnT) (3 + sr2lnkrtTuSlnF)
            (3 + sr2lnkrtTuSlnB) (7 + sr2lnkrtTuLayK) (8 + sr2lnkrtTuLayK))
    (htT : pl.sig.tT = sr2lnkrtTuNxMkT (sr2lnkrtTuNxT0T WM0T.length wm0T
              (sr2lnkrtEdXTET TabT.length MetaT.length Dm RmT))
            (sr2lnkrtTuNxT1T WM1T.length wm1T (sr2lnkrtEdXTET TabT.length MetaT.length Dm RmT)
              (15 + 80 + sr2lnkrexeTDL XT (FT.bs Λ h.t h.Kc ks).prod (h.t * Λ.G * h.Kc * FT.nk)
                FT.wl.length wmT)) WmT WnT mkT)
    (hvT : ∀ τ < h.nT, ∀ p < mkT, pl.sig.vT τ p = sr2lnkrtTuNxMkV ks WnT Λ.G h.Kc p
      (sr2lnkrtTuNxTW0 TabT MetaT WM0T WnT Λ.G h.Kc h.nTg h.nF h.nB (pl.xv τ) (pl.κv τ) dg p)
      (sr2lnkrtTuNxTW1 TabT MetaT WM1T FT Λ h.t h.Kc ks WnT (pl.xv τ) p))
    -- the P mask
    {FP : Sr2lnkrexrF} {TabP MetaP WM0P WM1P : List ℕ} {JP WmP RmP MP WnP mkP XP wmP wm0P wm1P : ℕ}
    (NP : Sr2lnkrtTuChAMkT lim.word Λ FP h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.lv pl.k1 TabP MetaP WM0P WM1P JP WmP RmP MP WnP mkP XP wmP wm0P wm1P)
    (hmkP : mkP = pl.sig.N)
    (heP : pl.sig.eP = sr2lnkrtTuNxTB TabP MetaP WM0P WM1P FP Λ WnP (3 + sr2lnkrtTuSlFR) (3 + sr2lnkrtTuSlnT) (3 + sr2lnkrtTuSlnF)
            (3 + sr2lnkrtTuSlnB) (10 + sr2lnkrtTuLayK) (12 + sr2lnkrtTuLayK))
    (htP : pl.sig.tP = sr2lnkrtTuNxMkT (sr2lnkrtTuNxT0T WM0P.length wm0P
              (sr2lnkrtEdXTET TabP.length MetaP.length Dm RmP))
            (sr2lnkrtTuNxT1T WM1P.length wm1P (sr2lnkrtEdXTET TabP.length MetaP.length Dm RmP)
              (15 + 80 + sr2lnkrexeTDL XP (FP.bs Λ h.t h.Kc ks).prod (h.t * Λ.G * h.Kc * FP.nk)
                FP.wl.length wmP)) WmP WnP mkP)
    (hvP : ∀ τ < h.nT, ∀ p < mkP, pl.sig.vP τ p = sr2lnkrtTuNxMkV ks WnP Λ.G h.Kc p
      (sr2lnkrtTuNxTW0 TabP MetaP WM0P WnP Λ.G h.Kc h.nTg h.nF h.nB (pl.lv τ) (pl.k1 τ) dg p)
      (sr2lnkrtTuNxTW1 TabP MetaP WM1P FP Λ h.t h.Kc ks WnP (pl.lv τ) p))
    -- the E mask
    {FE : Sr2lnkrexrF} {TabE MetaE WM0E WM1E HYE : List ℕ} {JE WmE RmE ME WnE mkE XE wmE wm0E wm1E wyE : ℕ}
    (NE : Sr2lnkrtTuChAMkE lim.word Λ FE h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.κv TabE MetaE WM0E WM1E HYE JE WmE RmE ME WnE mkE XE wmE wm0E wm1E wyE)
    (hmkE : mkE = pl.sig.N)
    (heE : pl.sig.eE = sr2lnkrtTuNxEB TabE MetaE WM0E WM1E HYE FE Λ WnE (3 + sr2lnkrtTuSlFR) (3 + sr2lnkrtTuSlnT) (3 + sr2lnkrtTuSlnF)
            (3 + sr2lnkrtTuSlnB) (8 + sr2lnkrtTuLayK))
    (htE : pl.sig.tE = sr2lnkrtTuNxMkT (sr2lnkrtTuNxE0T WM0E.length wm0E
              (sr2lnkrtEdXTET TabE.length MetaE.length Dm RmE))
            (sr2lnkrtTuNxT1T WM1E.length wm1E (sr2lnkrtEdXTET TabE.length MetaE.length Dm RmE)
              (15 + 80 + sr2lnkrexeTDL XE (FE.bs Λ h.t h.Kc ks).prod (h.t * Λ.G * h.Kc * FE.nk)
                FE.wl.length wmE + 15 * HYE.length + 30 * wyE + 600)) WmE WnE mkE)
    (hvE : ∀ τ < h.nT, ∀ p < mkE, pl.sig.vE τ p = sr2lnkrtTuNxMkV ks WnE Λ.G h.Kc p
      (sr2lnkrtTuNxEW0 TabE MetaE WM0E WnE Λ.G h.Kc h.nTg h.nF h.nB (pl.κv τ) dg p)
      (sr2lnkrtTuNxEW1 TabE MetaE WM1E HYE FE Λ h.t h.Kc ks WnE (pl.κv τ) p)) :
    Sr2lnkrtTuTLSig lim P h PB D B0 E Zb μ0 pl.sig.p pl.sig.A pl.ID pl.sig.nG pl.sig.N pl.sig.DD pl.sig.Q pl.sig.tT pl.sig.tE
      pl.sig.tP (sr2lnkrtTuSlEx 54) (sr2lnkrtTuSlEx 24) pl.sig.eT pl.sig.eE pl.sig.eP pl.xv pl.κv pl.lv pl.dw pl.k1 pl.bb pl.sig.T
      pl.sig.E' pl.sig.Pm pl.sig.vT pl.sig.vE pl.sig.vP done := by
  have hA := hAr (pl.sig.A, pl.sig.nG * h.nT) (by simp [sr2lnkrtTuTLSlots])
  have hA' : B0 ≤ pl.sig.A ∧ pl.sig.A + pl.sig.nG * h.nT ≤ E := ⟨by omega, hA.2⟩
  have hH : B0 + sr2lnkrtTuLayK ≤ E := by omega
  have hT0 := sr2lnkrtTuAsNU5_hT0 (done := done) (ID := pl.ID) (bb := pl.bb) (lv := pl.lv) C NT hA' hH (vT := pl.sig.vT) hvT
  have hE0 := sr2lnkrtTuAsNU5_hE0 (done := done) (ID := pl.ID) (bb := pl.bb) (xv := pl.xv) (lv := pl.lv) C NE hA' hH (vE := pl.sig.vE) hvE
  have hP6 := sr2lnkrtTuAsNU5_hP6 (done := done) (ID := pl.ID) (bb := pl.bb) (xv := pl.xv) (κv := pl.κv) (dw := pl.dw) C NP hA' hH (vP := pl.sig.vP) hvP
  rw [← heT, ← htT, hmkT] at hT0
  rw [← heE, ← htE, hmkE] at hE0
  rw [← heP, ← htP, hmkP] at hP6
  have hNP : pl.sig.N = t * sr2lnklG ent * Γ.Kc * 3 * Γ.nktW := by rw [hpl]; rfl
  have hdd := sr2lnkrtTuAsNU5_dd hWpos hKc htG
  have hDD : pl.sig.DD = Γ.nktW * 3 * Γ.Kc := by rw [hpl]; rfl
  rw [← hNP, ← hDD] at hdd
  refine ⟨Pr, hA, hnT, hnG, znG, znGT, zN, by omega, hdd.1, ?_, hxW, hκW, sr2lnkrtTuAsNU5_bb one _, hlW, hdW, h1W,
    hT0, hE0, hP6, ?_, ?_, ?_⟩
  · subst hpl; exact le_rfl
  · intro τ _ p _; subst hpl; rfl
  · intro τ _ p _; subst hpl; rfl
  · intro τ _ p _; subst hpl; rfl

end Sig

section Itm

/-- The phase table at stage 14. Its last cell is a zero sentinel. -/
def sr2lnkrtTuAsNU7Phase (n : ℕ) (f : ℕ → ℕ) : ℕ → ℕ :=
  sr2lnkrtTuBqSVal (fun c => c * (n + 1)) 1 1 (fun _ ρ _ => if ρ < n then f ρ else 0)

theorem sr2lnkrtTuAsNU7Phase_read {n i : ℕ} (hi : i ≤ n) (f : ℕ → ℕ) :
    sr2lnkrtTuAsNU7Phase n f i = if i < n then f i else 0 :=
  sr2lnkrtTuAsG2_val1 (off := fun c => c * (n + 1)) (nI := n + 1)
    (fun _ _ h => Nat.mul_le_mul_right _ h) (by simp) (by simp) (Nat.lt_succ_of_le hi)
    (fun j => if j < n then f j else 0)

theorem sr2lnkrtTuAsNU7Phase_bound {n b : ℕ} {f : ℕ → ℕ} (hf : ∀ i, f i ≤ b) :
    ∀ i, sr2lnkrtTuAsNU7Phase n f i ≤ b := by
  intro i
  unfold sr2lnkrtTuAsNU7Phase sr2lnkrtTuBqSVal
  dsimp only
  split
  · exact hf _
  · exact Nat.zero_le _

/-- **`itm`** with the stage 14 copy available on entry to stage 19. Package hypotheses: the writer lemma `Pr`; `hES : E <= lim.space`; `hd0b` (done0 tables lie in `[.., E]`) with the three memberships;
`hmOW : (pl.OWa, ..) ∈ done0`; `hnI hnT hnU hRB` numeric bounds; `hnl` (`nLab = if bb then nI else 1`), `hnLab : nLab <= nI`, `htot htotR`, `hS4000`, `hvofB hrclB` (chain-B tables on the live range), `hvofBW hrclBW` (`<= Zb` everywhere),
`hw : 2^w <= Zb`, `hun : ∀ τ, lab.un τ = true`, `hcr1 : 0 = off 0`, `hoffS : off (τ+1) = off τ + cR τ`, `hnTpos`. -/
theorem sr2lnkrtTuAsNU7_itm_of {P : Program} {D : ℕ} {done0 : List Sr2lnkrtTuChATab}
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0)
    (hAr : ∀ s ∈ sr2lnkrtTuTLSlots h pl, B0 + sr2lnkrtTuLayK ≤ s.1 ∧ s.1 + s.2 ≤ E)
    (hES : E ≤ lim.space) (hd0b : ∀ t' ∈ done0, B0 + sr2lnkrtTuLayK ≤ t'.1 ∧ t'.1 + t'.2.1 ≤ E)
    (hmOW : (pl.OWa, pl.nOW, pl.ow) ∈ done0)
    (hmV : (pl.itm.VOF, pl.itm.nV, pl.itm.vofv) ∈ done0) (hmR : (pl.itm.RCL, pl.itm.nR, pl.itm.rclv) ∈ done0)
    (hmP : pl.itm.PH = pl.ph.A)
    (Pr : sr2lnkrtTuAsG2Pr P D pl.itm.hv.length pl.itm.p (sr2lnkrtTuIpE pl.itm.hv.length (sr2lnkrtTuTlItE2 pl.itm.hv.length 4 5)
      (sr2lnkrtTuTlItE3 pl.itm.hv.length 4 5 6 7)))
    (hnT : h.nT ≤ Zb) (one : 1 ≤ Zb) (hnI : 0 < pl.nI) (hnIZ : pl.nI ≤ Zb)
    (znU : sr2lnkrtTuFiIB pl.lab h.nT ≤ Zb) (zRB : sr2lnkrtTuFeRB pl.lab h.nT ≤ Zb)
    (hnl : ∀ τ < h.nT, pl.lab.nLab τ = if pl.bb τ then pl.nI else 1) (hnLab : ∀ τ < h.nT, pl.lab.nLab τ ≤ pl.nI)
    (htot : sr2lnkrtTuFeRB pl.lab h.nT * pl.nI ≤ pl.itm.nV) (htotR : sr2lnkrtTuFeRB pl.lab h.nT * pl.nI ≤ pl.itm.nR)
    (hS4000 : pl.itm.nV + pl.nI + sr2lnkrtTuFeRB pl.lab h.nT + h.nT + 1 ≤ lim.space + 4000 * Zb)
    (hvofB : ∀ τ < h.nT, ∀ ρ < pl.lab.cR τ, ∀ g < pl.lab.nLab τ, vofB τ ρ g = (pl.lab.vOf τ ρ g).elim 0 (fun v => v.val + 1))
    (hrclB : ∀ τ < h.nT, ∀ ρ < pl.lab.cR τ, ∀ g < pl.lab.nLab τ, (pl.lab.vOf τ ρ g).isSome →
      rclB τ ρ g = pl.lab.rcl τ ρ g ∧ pl.lab.rcl τ ρ g < F.nCls)
    (hvofBW : ∀ τ ρ g, vofB τ ρ g ≤ Zb) (hrclBW : ∀ τ ρ g, rclB τ ρ g ≤ Zb) (hw : 2 ^ w ≤ Zb)
    (hun : ∀ τ, pl.lab.un τ = true) (hoff0 : off 0 = 0) (hoffS : ∀ τ < h.nT, off (τ + 1) = off τ + pl.lab.cR τ) :
    ∃ nPh phv, Sr2lnkrtTuTLItm lim P pl.lab pl.sh D B0 E Zb pl.itm.p pl.itm.A pl.itm.hv pl.nI pl.itm.VOF pl.itm.RCL
      pl.itm.PH h.nT (sr2lnkrtTuFiIB pl.lab h.nT) pl.ibA pl.OWa pl.nlA (h.nT + 1) (h.nT + 1) h.nT pl.itm.nV pl.itm.nR nPh
      (sr2lnkrtTuXpV pl.cr (sr2lnkrtTuAsTMNlv h pl)) pl.ow (sr2lnkrtTuAsTMNlv h pl)
      pl.itm.vofv pl.itm.rclv phv ∧
    (pl.itm.VOF, pl.itm.nV, pl.itm.vofv) ∈ done0 ∧ (pl.itm.RCL, pl.itm.nR, pl.itm.rclv) ∈ done0 ∧
    (pl.itm.PH, nPh, phv) ∈ sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 19 done0 := by
  have hA := hAr (pl.itm.A, 4 * sr2lnkrtTuFiIB pl.lab h.nT) (by simp [sr2lnkrtTuTLSlots])
  have hAib := hAr (pl.ibA, h.nT + 1) (by simp [sr2lnkrtTuTLSlots])
  have hAnl := hAr (pl.nlA, h.nT) (by simp [sr2lnkrtTuTLSlots])
  simp only at hA hAib hAnl
  have hOW := hd0b _ hmOW
  have hV := hd0b _ hmV
  have hR := hd0b _ hmR
  have hP := hAr (pl.ph.A, pl.psPH.c) (by simp [sr2lnkrtTuTLSlots])
  have hmCopy : (pl.itm.PH, F.nCls + 1, sr2lnkrtTuAsNU7Phase F.nCls (fun c => (ξ c).val)) ∈
      sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 19 done0 := by
    rw [hmP]
    have hm := sr2lnkrtTuAsTM_memIdx (L := sr2lnkrtTuTLL1 h z B0 pl) (done0 := done0)
      (show 14 < 19 by decide) (by simp [sr2lnkrtTuTLL1])
    subst hpl
    exact hm
  simp only at hOW hV hR hP
  have tabs := sr2lnkrtTuAsNU5_tabs Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0
  rw [← hpl] at tabs
  obtain ⟨-, -, -, -, -, hcr, -, -, how, -, -, -, -, -, -, hlab⟩ := tabs
  have hcr' : ∀ τ < h.nT, pl.cr τ = pl.lab.cR τ := fun τ hτ => by rw [hcr τ hτ, hlab]
  have hoffRB := sr2lnkrtTuAsNU5_off_eq_RB (nT := h.nT) (cr := pl.cr) hoff0
    (fun τ hτ => by rw [hcr' τ hτ]; exact hoffS τ hτ) hcr'
  have hibv := sr2lnkrtTuAsNU5_ibv h pl hcr' hnl
  have hshe : ∀ τ ρ g, pl.sh τ ρ g = if (pl.lab.vOf τ ρ g).isSome then (sr2ltmShR ξ pl.lab τ ρ g).val else 0 := by
    intro τ ρ g; subst hpl; rfl
  have hv8 : pl.itm.hv = [pl.ibA, h.nT, pl.OWa, pl.nlA, pl.nI, pl.itm.VOF, pl.itm.RCL, pl.itm.PH] := by
    subst hpl; rfl
  have hvl : pl.itm.hv.length ≤ sr2lnkrtTuLayK := by rw [hv8]; simp [sr2lnkrtTuLayK]
  have hvofW : ∀ i, pl.itm.vofv i ≤ Zb := by
    intro i; have : pl.itm.vofv = sr2lnkrtTuAsNU1Flat (sr2lnkrtTuFeRB pl.lab) h.nT h.nI vofB := by subst hpl; rfl
    rw [this]; exact hvofBW _ _ _
  have hrclW : ∀ i, pl.itm.rclv i ≤ Zb := by
    intro i; have : pl.itm.rclv = sr2lnkrtTuAsNU1Flat (sr2lnkrtTuFeRB pl.lab) h.nT h.nI rclB := by subst hpl; rfl
    rw [this]; exact hrclBW _ _ _
  have hphW : ∀ i, (fun c => (ξ c).val) i ≤ Zb := by
    intro i
    have h1 : (ξ i).val < 2 ^ w := by have := ZMod.val_lt (ξ i); simpa using this
    simp only; omega
  have hmono : ∀ τ ≤ h.nT, sr2lnkrtTuFeRB pl.lab τ ≤ sr2lnkrtTuFeRB pl.lab h.nT := fun τ hτ =>
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hτ)
  have hnlW : ∀ τ < h.nT, sr2lnkrtTuAsTMNlv h pl τ ≤ Zb := by
    intro τ hτ; rw [sr2lnkrtTuAsNU5_nlv h pl hτ]; split_ifs <;> omega
  refine ⟨F.nCls + 1, sr2lnkrtTuAsNU7Phase F.nCls (fun c => (ξ c).val), ?_, hmV, hmR, hmCopy⟩
  have hvofE : pl.itm.vofv = sr2lnkrtTuAsNU1Flat (sr2lnkrtTuFeRB pl.lab) h.nT pl.nI vofB := by subst hpl; rfl
  have hrclE : pl.itm.rclv = sr2lnkrtTuAsNU1Flat (sr2lnkrtTuFeRB pl.lab) h.nT pl.nI rclB := by subst hpl; rfl
  refine sr2lnkrtTuAsNU5_itmMk (nU := sr2lnkrtTuFiIB pl.lab h.nT) (IB := pl.ibA) (RB := pl.OWa) (NL := pl.nlA)
    (rbv := pl.ow) (nlv := sr2lnkrtTuAsTMNlv h pl) Pr rfl ⟨by omega, hA.2⟩ hv8 hvl
    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩ hnT znU zRB le_rfl (by omega) le_rfl
    (fun c hc => hibv c hc) (fun τ hτ => by rw [how τ hτ.le, hoffRB τ hτ.le])
    (fun τ hτ => by rw [sr2lnkrtTuAsNU5_nlv h pl hτ, hnl τ hτ]) hnlW hvofW hrclW (sr2lnkrtTuAsNU7Phase_bound hphW) ?_ ?_ ?_
  · rw [hvofE]
    exact sr2lnkrtTuAsNU5_hvof hnI hnLab htot hS4000 hvofB
  · rw [hrclE]
    intro τ hτ ρ hρ g hg ha
    obtain ⟨r, he, hr, hl, hs⟩ :=
      sr2lnkrtTuAsNU5_hrcl hnI hnLab htotR hshe hun hrclB τ hτ ρ hρ g hg ha
    refine ⟨r, he, hr, Nat.lt_succ_of_lt hl, ?_⟩
    rw [sr2lnkrtTuAsNU7Phase_read hl.le, if_pos hl]
    exact hs
  · intro τ _ ρ _ g _; exact sr2lnkrtTuAsNU5_hsh0 hshe τ ρ g

end Itm

/-- **`G`**. Derived: `one`, `hKE` (from any slot), `hnTz`, `znT`, `znI` (from `At` and `pl.nI = h.nI`). Package hypotheses: `hW hsp hd hEPB hHv` (loader/word facts). -/
theorem sr2lnkrtTuAsNU7_G_of {d PB D : ℕ}
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0)
    (hAr : ∀ s ∈ sr2lnkrtTuTLSlots h pl, B0 + sr2lnkrtTuLayK ≤ s.1 ∧ s.1 + s.2 ≤ E)
    (At : Sr2lnkrtTuAsNU2At Zb z numR numJ numI (csr.eOff numR) (csr.lOff (numR * numJ)) F.nCls)
    (hz : h.nT = z.nT) (hnI : pl.nI ≤ Zb)
    (hW : ((lim.space + 4000 * Zb : ℕ) : ℤ) ≤ lim.word) (hsp : PB + D ≤ lim.space) (hd : d + 3 < lim.depth)
    (hEPB : E ≤ PB)
    (hHv : ∀ s, 3 ≤ s → s < sr2lnkrtTuLayK → sr2lnkrtTuHvf h 0 0 0 s ≤ lim.space + 4000 * Zb) :
    Sr2lnkrtTuTLG lim h z d PB D B0 E Zb := by
  have hA := hAr (pl.psEI.A, 2) (by simp [sr2lnkrtTuTLSlots])
  have hnIe : pl.nI = h.nI := by subst hpl; rfl
  have h8 := At.nT
  have h1 := At.one
  exact ⟨by omega, hW, hsp, hd, by simp only at hA; omega, hEPB, hz, by omega, by omega, hHv⟩

end

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: instantiation of `Sr2lnkrtTuNum` at `sr2lnkrtTuAsNU5Pl` (`ModSr2LayNestedKindRamTuAsNU6a`)

Prefix `sr2lnkrtTuAsNU6`. Agent NU6.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)
  {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
  (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
  (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
  (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
  (vofB rclB : ℕ → ℕ → ℕ → ℕ)
  (lim : Limits) (P : Program) (d PB D E Zb : ℕ) (done0 : List Sr2lnkrtTuChATab)
  (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) (pS pG : ℕ)
  (pl : Sr2lnkrtTuTLPl numR numJ nPv)

/-- **The package hypotheses of the instantiation.** -/
structure Sr2lnkrtTuAsNU6Hyp : Prop where
  hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB
    (sr2lnkrtTuAsPL1S0 B0 z done0)
  hz : h.nT = z.nT
  hsub : ∀ t' ∈ sr2lnkrtTuAsNU1Tabs h pl, t' ∈ done0
  hS : B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuAsPL1S0 B0 z done0
  hE : sr2lnkrtTuAsPL1S0 B0 z done0 + sr2lnkrtTuAsTP2Total h
      (sr2lnkrtTuAsPL1Pl0 Z t fp inst π F h z B0 pIn pOut nP lst qf off pj ER xq a1q PHa
        (sr2lnkrtTuAsNU1Pl00 Z t fp inst π F cfg h z csr ξ pIn pOut nP ER xq a1q vofB rclB)) + 1 ≤ E
  hlow : ∀ t' ∈ done0, B0 + sr2lnkrtTuLayK ≤ t'.1
  hZsp : 2 * Zb ≤ lim.space
  one : 1 ≤ Zb
  ps0Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psEI.p (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 43)))
  ps0c : pl.psEI.c ≤ Zb
  ps1Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psPH.p (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 44)))
  ps1c : pl.psPH.c ≤ Zb
  ps2Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psLO.p (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 45)))
  ps2c : pl.psLO.c ≤ Zb
  ps3Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psLV.p (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 46)))
  ps3c : pl.psLV.c ≤ Zb
  ps4Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psST.p (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 25)))
  ps4c : pl.psST.c ≤ Zb
  ps5Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psOX.p (.mul (.v 2) (.c 1))
  ps6Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psID.p (.mul (.v 2) (.c 1))
  G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb
  C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm
  ps0v : h.ex 43 = pl.psEI.c
  ps1v : h.ex 44 = pl.psPH.c
  ps2v : h.ex 45 = pl.psLO.c
  ps3v : h.ex 46 = pl.psLV.c
  ps4v : h.ex 25 = pl.psST.c
  nl : Sr2lnkrtTuTLNl lim P h D B0 E Zb pl.nlP pl.nlA pl.nlNb pl.nI h.Cb h.nT sr2lnkrtTuSlCb (sr2lnkrtTuSlEx 4) (sr2lnkrtTuAsTMBbf pl)
  nlv : h.ex 4 = pl.nI
  ib : Sr2lnkrtTuTLPk lim P z D B0 E Zb pl.ibP pl.ibA pl.CRa pl.nlA pl.nCR h.nT pl.cr (sr2lnkrtTuAsTMNlv h pl)
  sb : Sr2lnkrtTuTLPk lim P z D B0 E Zb pl.sbP pl.sbA pl.CRa pl.CJa pl.nCR pl.nCJ pl.cr pl.cj
  eiPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.ei.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCpE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 16)))
  eiv : h.ex 16 = pl.ei.Src
  eiN : Sr2lnkrtTuTLCp lim PB D B0 E Zb μ0 pl.ei.p pl.ei.A pl.ei.nb pl.ei.Src pl.psEI.c pl.psEI.c pl.ei.y
  edPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.ed.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCpE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 17)))
  edv : h.ex 17 = pl.ed.Src
  edN : Sr2lnkrtTuTLCp lim PB D B0 E Zb μ0 pl.ed.p pl.ed.A pl.ed.nb pl.ed.Src pl.psEI.c pl.psEI.c pl.ed.y
  oxPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.ox.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlSTE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 41) (sr2lnkrtTuSlEx 42)))
  oxv : h.ex 41 = pl.ox.Tt ∧ h.ex 42 = pl.ox.nJ
  oxN : Sr2lnkrtTuTLSt lim PB D B0 E Zb μ0 pl.ox.p pl.ox.A pl.ox.nb pl.ox.Tt pl.ox.nJ 1 pl.ox.y
  stPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.st.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlSTE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 14) (sr2lnkrtTuSlEx 15)))
  stv : h.ex 14 = pl.st.Tt ∧ h.ex 15 = pl.st.nJ
  stN : Sr2lnkrtTuTLSt lim PB D B0 E Zb μ0 pl.st.p pl.st.A pl.st.nb pl.st.Tt pl.st.nJ pl.psST.c pl.st.y
  phPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.ph.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCzE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 18) (sr2lnkrtTuSlEx 21)))
  phv : h.ex 18 = pl.ph.Src ∧ h.ex 21 = pl.ph.nC
  phN : Sr2lnkrtTuTLCp lim PB D B0 E Zb μ0 pl.ph.p pl.ph.A pl.ph.nb pl.ph.Src pl.psPH.c pl.ph.nC pl.ph.y
  loPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.lo.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCzE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 19) (sr2lnkrtTuSlEx 22)))
  lov : h.ex 19 = pl.lo.Src ∧ h.ex 22 = pl.lo.nC
  loN : Sr2lnkrtTuTLCp lim PB D B0 E Zb μ0 pl.lo.p pl.lo.A pl.lo.nb pl.lo.Src pl.psLO.c pl.lo.nC pl.lo.y
  lvPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.lv'.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCzE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 20) (sr2lnkrtTuSlEx 23)))
  lvv : h.ex 20 = pl.lv'.Src ∧ h.ex 23 = pl.lv'.nC
  lvN : Sr2lnkrtTuTLCp lim PB D B0 E Zb μ0 pl.lv'.p pl.lv'.A pl.lv'.nb pl.lv'.Src pl.psLV.c pl.lv'.nC pl.lv'.y
  sig : Sr2lnkrtTuTLSig lim P h PB D B0 E Zb μ0 pl.sig.p pl.sig.A pl.ID pl.sig.nG pl.sig.N pl.sig.DD pl.sig.Q pl.sig.tT pl.sig.tE
    pl.sig.tP (sr2lnkrtTuSlEx 54) (sr2lnkrtTuSlEx 24) pl.sig.eT pl.sig.eE pl.sig.eP pl.xv pl.κv pl.lv pl.dw pl.k1 pl.bb pl.sig.T pl.sig.E' pl.sig.Pm pl.sig.vT
    pl.sig.vE pl.sig.vP (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 17 done0)
  sigv : h.ex 54 = pl.sig.N ∧ h.ex 24 = pl.sig.DD
  tt : Sr2lnkrtTuTLTT lim P h D B0 E Zb pl.tt.p pl.tt.A pl.tt.nb pl.tt.pIn pl.tt.pOut pl.tt.JB pl.tt.SG pl.sig.nG h.Cb
    pl.CRa pl.CJa pl.OJa pl.OWa pl.sbA h.nT pl.nCR pl.nCJ pl.nOJ pl.nOW (h.nT + 1) sr2lnkrtTuSlCb (sr2lnkrtTuSlEx 6) (sr2lnkrtTuSlEx 7) (sr2lnkrtTuSlEx 10) (sr2lnkrtTuSlEx 8)
    (sr2lnkrtTuSlEx 11) sr2lnkrtTuSlO (sr2lnkrtTuSlEx 9) (sr2lnkrtTuAsTMBbf pl) pl.cr pl.cj
    pl.oj pl.ow (sr2lnkrtTuXpV pl.cr pl.cj)
  ttv : h.ex 6 = pl.CRa ∧ h.ex 7 = pl.CJa ∧ h.ex 8 = pl.OJa ∧ h.ex 9 = pl.sbA ∧ h.ex 10 = pl.tt.JB ∧
    h.ex 11 = pl.tt.SG ∧ h.O = pl.OWa
  itm : ∃ nPh phv, Sr2lnkrtTuTLItm lim P pl.lab pl.sh D B0 E Zb pl.itm.p pl.itm.A pl.itm.hv pl.nI pl.itm.VOF pl.itm.RCL
      pl.itm.PH h.nT (sr2lnkrtTuFiIB pl.lab h.nT) pl.ibA pl.OWa pl.nlA (h.nT + 1) (h.nT + 1) h.nT pl.itm.nV pl.itm.nR nPh
      (sr2lnkrtTuXpV pl.cr (sr2lnkrtTuAsTMNlv h pl)) pl.ow (sr2lnkrtTuAsTMNlv h pl)
      pl.itm.vofv pl.itm.rclv phv ∧
    (pl.itm.VOF, pl.itm.nV, pl.itm.vofv) ∈ done0 ∧ (pl.itm.RCL, pl.itm.nR, pl.itm.rclv) ∈ done0 ∧
    (pl.itm.PH, nPh, phv) ∈ sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 19 done0
  eg : Sr2lnkrtTuTLEd lim P h PB D B0 E Zb μ0 pl.eg.p pl.eg.A pl.psID.A pl.nE pl.eg.body pl.eg.V pl.eg.tb pl.eg.te
    (fun q => pl.xv (pl.eg.te q)) (fun q => pl.κv (pl.eg.te q)) (fun q => sr2lnkrtTuAsTMBbf pl (pl.eg.te q))
    (fun q => pl.lv (pl.eg.te q)) (fun q => pl.k1 (pl.eg.te q)) (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 20 done0)
  er : Sr2lnkrtTuTLEd lim P h PB D B0 E Zb μ0 pl.er.p pl.er.A pl.psID.A pl.nE pl.er.body pl.er.V pl.er.tb pl.er.te
    (fun q => pl.xv (pl.er.te q)) (fun q => pl.κv (pl.er.te q)) (fun q => sr2lnkrtTuAsTMBbf pl (pl.er.te q))
    (fun q => pl.lv (pl.er.te q)) (fun q => pl.k1 (pl.er.te q)) (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 21 done0)
  en : Sr2lnkrtTuTLEd lim P h PB D B0 E Zb μ0 pl.en.p pl.en.A pl.psID.A pl.nE pl.en.body pl.en.V pl.en.tb pl.en.te
    (fun q => pl.xv (pl.en.te q)) (fun q => pl.κv (pl.en.te q)) (fun q => sr2lnkrtTuAsTMBbf pl (pl.en.te q))
    (fun q => pl.lv (pl.en.te q)) (fun q => pl.k1 (pl.en.te q)) (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 22 done0)
  ec : Sr2lnkrtTuTLEd lim P h PB D B0 E Zb μ0 pl.ec.p pl.ec.A pl.psID.A pl.nE pl.ec.body pl.ec.V pl.ec.tb pl.ec.te
    (fun q => pl.xv (pl.ec.te q)) (fun q => pl.κv (pl.ec.te q)) (fun q => sr2lnkrtTuAsTMBbf pl (pl.ec.te q))
    (fun q => pl.lv (pl.ec.te q)) (fun q => pl.k1 (pl.ec.te q)) (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 23 done0)
  hdSr : Sr2lnkrtTuNU4Hd P D B0 E pl.hdSr.p pl.hdSr.A sr2lnkrtTuAsTD4bHdSrW
  hdSrv : sr2lnkrtTuAsTD4bHdSrW.map (sr2lnkrtTuHvf h 0 0 0) = pl.hdSrL
  sr : Sr2lnkrtTuTLSr lim P pl.lab pl.π pl.F PB D B0 E μ0 pl.srP pl.srA pl.nE pl.hdSr.A h.EDGE h.POOL h.DWE h.nW pl.eg.A
    pl.er.A pl.en.A pl.ec.A pl.CRa pl.CJa pl.sbA pl.nP pl.Bd pl.xq pl.a1q (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 25 done0)
  -- the sort
  hpS : P[pS]? = some APSPResearch.Frontier.h2q3sSortBody
  hStd : Std lim
  hER : APSPResearch.Frontier.h2Q3NSorted (sr2lnkrtTuAsTMRows pl) =
    pl.ER.map fun e => (sr2lnkrtTuEwRow pl.lab pl.π pl.F pl.nP e).map fun v : ℕ => (v : ℤ)
  -- L2 stages
  hdEt : Sr2lnkrtTuNU4Hd P D B0 E pl.hdEt.p pl.hdEt.A sr2lnkrtTuAsTD4bHdEtW
  hdEtv : sr2lnkrtTuAsTD4bHdEtW.map (sr2lnkrtTuHvf h 0 0 0) = sr2lnkrtTuAsTLHdEt pl
  et : Sr2lnkrtTuTLEt lim P (sr2lnkrtTuEwRow pl.lab pl.π pl.F pl.nP) pl.ER D B0 E Zb pl.etP pl.etA pl.nE pl.hdEt.A pl.srA
    pl.R0 pl.nLm pl.cZ pl.DUMJ
  hdGs : Sr2lnkrtTuNU4Hd P D B0 E pl.hdGs.p pl.hdGs.A sr2lnkrtTuAsTD4bHdGsW
  hdGsv : sr2lnkrtTuAsTD4bHdGsW.map (sr2lnkrtTuHvf h 0 0 0) = sr2lnkrtTuAsTLHdGs pl
  gsSt : Sr2lnkrtTuTLGsSt lim P (sr2lnkrtTuEwRow pl.lab pl.π pl.F pl.nP) pl.ER D B0 E Zb pl.gsP pl.gsA pl.nE pl.hdGs.A pl.srA
    pl.nLm
  rz : Sr2lnkrtTuTLRz P D B0 E pl.rz.p pl.rz.A (pl.nLm * pl.nE + 1)
  -- the RPB scatter
  gsSc : ∃ q₁ q₂ iDiv iPow iLog, P[pG]? = some (sr2lnkrtTuSvBody q₁ q₂) ∧
    P[q₁]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuGsAdE) ∧
    P[q₂]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuGsRvE) ∧ P[iDiv]? = some srDivNatBody ∧
    P[iPow]? = some paPow2Body ∧ P[iLog]? = some srLog2Body ∧ 3 + sr2lnkrexDep sr2lnkrtTuGsAdE ≤ D ∧
    3 + sr2lnkrexDep sr2lnkrtTuGsRvE ≤ D


end

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: the minimal hypothesis structure `Sr2lnkrtTuAsNU9Hyp` (`ModSr2LayNestedKindRamTuAsNU9a`)

Prefix `sr2lnkrtTuAsNU9`. Agent NU9. Theorem `sr2lnkrtTuAsNU9_num` is in `ModSr2LayNestedKindRamTuAsNU9b`.
-/

set_option autoImplicit false

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

section

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)
  {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
  (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
  (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
  (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
  (vofB rclB : ℕ → ℕ → ℕ → ℕ)
  (lim : Limits) (P : Program) (d PB D E Zb : ℕ) (done0 : List Sr2lnkrtTuChATab)
  (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) (pS pG : ℕ)
  (pl : Sr2lnkrtTuTLPl numR numJ nPv)

/-- **The minimal package hypotheses of `sr2lnkrtTuAsNU9_num`** (checklist in the file docstring). -/
structure Sr2lnkrtTuAsNU9Hyp : Type where
  hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0)
  hz : h.nT = z.nT
  hsub : ∀ t' ∈ sr2lnkrtTuAsNU1Tabs h pl, t' ∈ done0
  hS : B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuAsPL1S0 B0 z done0
  hE : sr2lnkrtTuAsPL1S0 B0 z done0 + sr2lnkrtTuAsTP2Total h (sr2lnkrtTuAsPL1Pl0 Z t fp inst π F h z B0 pIn pOut nP lst qf off pj ER xq a1q PHa (sr2lnkrtTuAsNU1Pl00 Z t fp inst π F cfg h z csr ξ pIn pOut nP ER xq a1q vofB rclB)) + 1 ≤ E
  hlow : ∀ t' ∈ done0, B0 + sr2lnkrtTuLayK ≤ t'.1
  hZsp : 2 * Zb ≤ lim.space
  ps0Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psEI.p (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 43)))
  ps1Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psPH.p (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 44)))
  ps2Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psLO.p (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 45)))
  ps3Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psLV.p (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 46)))
  ps4Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psST.p (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 25)))
  ps5Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psOX.p (.mul (.v 2) (.c 1))
  ps6Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psID.p (.mul (.v 2) (.c 1))
  C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm
  ps0v : h.ex 43 = pl.psEI.c
  ps1v : h.ex 44 = pl.psPH.c
  ps2v : h.ex 45 = pl.psLO.c
  ps3v : h.ex 46 = pl.psLV.c
  ps4v : h.ex 25 = pl.psST.c
  nlv : h.ex 4 = pl.nI
  eiPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.ei.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCpE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 16)))
  eiv : h.ex 16 = pl.ei.Src
  edPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.ed.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCpE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 17)))
  edv : h.ex 17 = pl.ed.Src
  oxPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.ox.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlSTE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 41) (sr2lnkrtTuSlEx 42)))
  oxv : h.ex 41 = pl.ox.Tt ∧ h.ex 42 = pl.ox.nJ
  stPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.st.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlSTE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 14) (sr2lnkrtTuSlEx 15)))
  stv : h.ex 14 = pl.st.Tt ∧ h.ex 15 = pl.st.nJ
  phPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.ph.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCzE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 18) (sr2lnkrtTuSlEx 21)))
  phv : h.ex 18 = pl.ph.Src ∧ h.ex 21 = pl.ph.nC
  loPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.lo.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCzE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 19) (sr2lnkrtTuSlEx 22)))
  lov : h.ex 19 = pl.lo.Src ∧ h.ex 22 = pl.lo.nC
  lvPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.lv'.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCzE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 20) (sr2lnkrtTuSlEx 23)))
  lvv : h.ex 20 = pl.lv'.Src ∧ h.ex 23 = pl.lv'.nC
  sigv : h.ex 54 = pl.sig.N ∧ h.ex 24 = pl.sig.DD
  ttv : h.ex 6 = pl.CRa ∧ h.ex 7 = pl.CJa ∧ h.ex 8 = pl.OJa ∧ h.ex 9 = pl.sbA ∧ h.ex 10 = pl.tt.JB ∧ h.ex 11 = pl.tt.SG ∧ h.O = pl.OWa
  hStd : Std lim
  SZN : ℕ
  SZE : ℚ
  SZEe : ℚ
  SZC1 : ℝ
  SZC3 : ℝ
  SZC4 : ℝ
  SZnU : ℕ
  SZnSE : ℕ
  SZnSL : ℕ
  SZnEd : ℕ
  SZnPos : ℕ
  SZnGb : ℕ
  SZnUb : ℕ
  SZcapA : ℕ
  SZeRec : ℕ
  SZ : Sr2lnkrtTuSzTightAll SZN SZE SZEe z SZC1 SZC3 SZC4 SZnU SZnSE SZnSL numR numJ numI SZnEd (csr.eOff numR) (csr.lOff (numR * numJ)) F.nCls SZnPos SZnGb SZnUb SZcapA SZeRec
  hZ0 : 8 * sr2lcPow SZC4 0 SZN SZE ≤ (Zb : ℝ)
  hnEd : 9 * pl.nE ≤ SZnEd
  hnIeq : h.nI = numI
  hZ1 : sr2lcPow SZC4 1 SZN SZE ≤ (Zb : ℝ)
  hZ0c : sr2lcPow SZC3 0 SZN SZE ≤ (Zb : ℝ)
  hnGb : pl.sig.nG ≤ SZnGb
  hNpos : pl.sig.N ≤ SZnPos
  hnIz : h.nI ≤ z.nI
  hZb : cfg.Zb = Zb
  ei_hloc : csr.E_I + csr.eOff numR ≤ B0
  ed_hloc : csr.E_D + csr.eOff numR ≤ B0
  hw : 2 ^ w ≤ Zb
  ph_hloc : cfg.phSrc + F.nCls ≤ B0
  hμ : ∀ i < F.nCls, μ0 (cfg.phSrc + i) = (((ξ i).val : ℕ) : ℤ)
  lo_hloc : csr.L_OFF + (numR * numJ + 1) ≤ B0
  lv_hloc : csr.L_VAL + csr.lOff (numR * numJ) ≤ B0
  hLnn : ∀ q < csr.lOff (numR * numJ), 0 ≤ μ0 (csr.L_VAL + q)
  hLw : ∀ p < csr.lOff (numR * numJ), (μ0 (csr.L_VAL + p)).toNat ≤ Zb
  ox_hloc : csr.E_OFF + (numR + 1) ≤ B0
  st_hloc : csr.T_TAB + numI * numJ ≤ B0
  nl_Pr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.nlP (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlNlE sr2lnkrtTuLayK sr2lnkrtTuSlCb (sr2lnkrtTuSlEx 4)))
  tt_Pr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.tt.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlTTE sr2lnkrtTuLayK pl.tt.pIn pl.tt.pOut pl.sig.nG sr2lnkrtTuSlCb (sr2lnkrtTuSlEx 6) (sr2lnkrtTuSlEx 7) (sr2lnkrtTuSlEx 10) (sr2lnkrtTuSlEx 8) (sr2lnkrtTuSlEx 11) sr2lnkrtTuSlO (sr2lnkrtTuSlEx 9)))
  hnT1 : 1 ≤ h.nT
  hRB : sr2lnkrtTuFeRB pl.lab h.nT ≤ Zb
  hSB : sr2lnkrtTuFeSB pl.lab h.nT ≤ Zb
  hc1 : ∀ τ < h.nT, 1 ≤ pl.lab.cR τ
  hpj : ∀ τ ≤ h.nT, pj τ ≤ Zb
  hoff : ∀ τ ≤ h.nT, off τ ≤ Zb
  hpIn : pl.tt.pIn ≤ Zb
  hpOut : pl.tt.pOut ≤ Zb
  hJB : pl.tt.JB ≤ lim.space
  hSG : pl.tt.SG ≤ lim.space
  sb_Pr : sr2lnkrtTuAsG2Pr P D 3 pl.sbP sr2lnkrtTuXpE
  ib_Pr : sr2lnkrtTuAsG2Pr P D 3 pl.ibP sr2lnkrtTuXpE
  hIB : sr2lnkrtTuFiIB pl.lab h.nT ≤ Zb
  hnl : ∀ τ < h.nT, pl.lab.nLab τ = if pl.bb τ then pl.nI else 1
  sig_Pr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.sig.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1) (sr2lnkrtTuTlSgB sr2lnkrtTuLayK (sr2lnkrtTuSlEx 54) (sr2lnkrtTuSlEx 24) pl.sig.eT pl.sig.eE pl.sig.eP pl.sig.nG)))
  hnG : 1 ≤ pl.sig.nG
  htG : 1 ≤ t * sr2lnklG ent
  hWpos : 1 ≤ Γ.nktW
  hKc : 1 ≤ Γ.Kc
  hxW : ∀ τ, pl.xv τ ≤ Zb
  hκW : ∀ τ, pl.κv τ ≤ Zb
  hlW : ∀ τ, pl.lv τ ≤ Zb
  hdW : ∀ τ, pl.dw τ ≤ lim.space
  h1W : ∀ τ, pl.k1 τ ≤ Zb
  sig_FT : Sr2lnkrexrF
  sig_TabT : List ℕ
  sig_MetaT : List ℕ
  sig_WM0T : List ℕ
  sig_WM1T : List ℕ
  sig_JT : ℕ
  sig_WmT : ℕ
  sig_RmT : ℕ
  sig_MT : ℕ
  sig_WnT : ℕ
  sig_mkT : ℕ
  sig_XT : ℕ
  sig_wmT : ℕ
  sig_wm0T : ℕ
  sig_wm1T : ℕ
  sig_NT : Sr2lnkrtTuChAMkT lim.word Λ sig_FT h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.xv pl.κv sig_TabT sig_MetaT sig_WM0T sig_WM1T sig_JT sig_WmT sig_RmT sig_MT sig_WnT sig_mkT sig_XT sig_wmT sig_wm0T sig_wm1T
  hmkT : sig_mkT = pl.sig.N
  heT : pl.sig.eT = sr2lnkrtTuNxTB sig_TabT sig_MetaT sig_WM0T sig_WM1T sig_FT Λ sig_WnT (3 + sr2lnkrtTuSlFR) (3 + sr2lnkrtTuSlnT) (3 + sr2lnkrtTuSlnF) (3 + sr2lnkrtTuSlnB) (7 + sr2lnkrtTuLayK) (8 + sr2lnkrtTuLayK)
  htT : pl.sig.tT = sr2lnkrtTuNxMkT (sr2lnkrtTuNxT0T sig_WM0T.length sig_wm0T (sr2lnkrtEdXTET sig_TabT.length sig_MetaT.length Dm sig_RmT)) (sr2lnkrtTuNxT1T sig_WM1T.length sig_wm1T (sr2lnkrtEdXTET sig_TabT.length sig_MetaT.length Dm sig_RmT) (15 + 80 + sr2lnkrexeTDL sig_XT (sig_FT.bs Λ h.t h.Kc ks).prod (h.t * Λ.G * h.Kc * sig_FT.nk) sig_FT.wl.length sig_wmT)) sig_WmT sig_WnT sig_mkT
  hvT : ∀ τ < h.nT, ∀ p < sig_mkT, pl.sig.vT τ p = sr2lnkrtTuNxMkV ks sig_WnT Λ.G h.Kc p (sr2lnkrtTuNxTW0 sig_TabT sig_MetaT sig_WM0T sig_WnT Λ.G h.Kc h.nTg h.nF h.nB (pl.xv τ) (pl.κv τ) dg p) (sr2lnkrtTuNxTW1 sig_TabT sig_MetaT sig_WM1T sig_FT Λ h.t h.Kc ks sig_WnT (pl.xv τ) p)
  sig_FP : Sr2lnkrexrF
  sig_TabP : List ℕ
  sig_MetaP : List ℕ
  sig_WM0P : List ℕ
  sig_WM1P : List ℕ
  sig_JP : ℕ
  sig_WmP : ℕ
  sig_RmP : ℕ
  sig_MP : ℕ
  sig_WnP : ℕ
  sig_mkP : ℕ
  sig_XP : ℕ
  sig_wmP : ℕ
  sig_wm0P : ℕ
  sig_wm1P : ℕ
  sig_NP : Sr2lnkrtTuChAMkT lim.word Λ sig_FP h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.lv pl.k1 sig_TabP sig_MetaP sig_WM0P sig_WM1P sig_JP sig_WmP sig_RmP sig_MP sig_WnP sig_mkP sig_XP sig_wmP sig_wm0P sig_wm1P
  hmkP : sig_mkP = pl.sig.N
  heP : pl.sig.eP = sr2lnkrtTuNxTB sig_TabP sig_MetaP sig_WM0P sig_WM1P sig_FP Λ sig_WnP (3 + sr2lnkrtTuSlFR) (3 + sr2lnkrtTuSlnT) (3 + sr2lnkrtTuSlnF) (3 + sr2lnkrtTuSlnB) (10 + sr2lnkrtTuLayK) (12 + sr2lnkrtTuLayK)
  htP : pl.sig.tP = sr2lnkrtTuNxMkT (sr2lnkrtTuNxT0T sig_WM0P.length sig_wm0P (sr2lnkrtEdXTET sig_TabP.length sig_MetaP.length Dm sig_RmP)) (sr2lnkrtTuNxT1T sig_WM1P.length sig_wm1P (sr2lnkrtEdXTET sig_TabP.length sig_MetaP.length Dm sig_RmP) (15 + 80 + sr2lnkrexeTDL sig_XP (sig_FP.bs Λ h.t h.Kc ks).prod (h.t * Λ.G * h.Kc * sig_FP.nk) sig_FP.wl.length sig_wmP)) sig_WmP sig_WnP sig_mkP
  hvP : ∀ τ < h.nT, ∀ p < sig_mkP, pl.sig.vP τ p = sr2lnkrtTuNxMkV ks sig_WnP Λ.G h.Kc p (sr2lnkrtTuNxTW0 sig_TabP sig_MetaP sig_WM0P sig_WnP Λ.G h.Kc h.nTg h.nF h.nB (pl.lv τ) (pl.k1 τ) dg p) (sr2lnkrtTuNxTW1 sig_TabP sig_MetaP sig_WM1P sig_FP Λ h.t h.Kc ks sig_WnP (pl.lv τ) p)
  sig_FE : Sr2lnkrexrF
  sig_TabE : List ℕ
  sig_MetaE : List ℕ
  sig_WM0E : List ℕ
  sig_WM1E : List ℕ
  sig_HYE : List ℕ
  sig_JE : ℕ
  sig_WmE : ℕ
  sig_RmE : ℕ
  sig_ME : ℕ
  sig_WnE : ℕ
  sig_mkE : ℕ
  sig_XE : ℕ
  sig_wmE : ℕ
  sig_wm0E : ℕ
  sig_wm1E : ℕ
  sig_wyE : ℕ
  sig_NE : Sr2lnkrtTuChAMkE lim.word Λ sig_FE h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.κv sig_TabE sig_MetaE sig_WM0E sig_WM1E sig_HYE sig_JE sig_WmE sig_RmE sig_ME sig_WnE sig_mkE sig_XE sig_wmE sig_wm0E sig_wm1E sig_wyE
  hmkE : sig_mkE = pl.sig.N
  heE : pl.sig.eE = sr2lnkrtTuNxEB sig_TabE sig_MetaE sig_WM0E sig_WM1E sig_HYE sig_FE Λ sig_WnE (3 + sr2lnkrtTuSlFR) (3 + sr2lnkrtTuSlnT) (3 + sr2lnkrtTuSlnF) (3 + sr2lnkrtTuSlnB) (8 + sr2lnkrtTuLayK)
  htE : pl.sig.tE = sr2lnkrtTuNxMkT (sr2lnkrtTuNxE0T sig_WM0E.length sig_wm0E (sr2lnkrtEdXTET sig_TabE.length sig_MetaE.length Dm sig_RmE)) (sr2lnkrtTuNxT1T sig_WM1E.length sig_wm1E (sr2lnkrtEdXTET sig_TabE.length sig_MetaE.length Dm sig_RmE) (15 + 80 + sr2lnkrexeTDL sig_XE (sig_FE.bs Λ h.t h.Kc ks).prod (h.t * Λ.G * h.Kc * sig_FE.nk) sig_FE.wl.length sig_wmE + 15 * sig_HYE.length + 30 * sig_wyE + 600)) sig_WmE sig_WnE sig_mkE
  hvE : ∀ τ < h.nT, ∀ p < sig_mkE, pl.sig.vE τ p = sr2lnkrtTuNxMkV ks sig_WnE Λ.G h.Kc p (sr2lnkrtTuNxEW0 sig_TabE sig_MetaE sig_WM0E sig_WnE Λ.G h.Kc h.nTg h.nF h.nB (pl.κv τ) dg p) (sr2lnkrtTuNxEW1 sig_TabE sig_MetaE sig_WM1E sig_HYE sig_FE Λ h.t h.Kc ks sig_WnE (pl.κv τ) p)
  hES : E ≤ lim.space
  hmV : (pl.itm.VOF, pl.itm.nV, pl.itm.vofv) ∈ done0
  hmR : (pl.itm.RCL, pl.itm.nR, pl.itm.rclv) ∈ done0
  hmP : pl.itm.PH = pl.ph.A
  itm_Pr : sr2lnkrtTuAsG2Pr P D pl.itm.hv.length pl.itm.p (sr2lnkrtTuIpE pl.itm.hv.length (sr2lnkrtTuTlItE2 pl.itm.hv.length 4 5) (sr2lnkrtTuTlItE3 pl.itm.hv.length 4 5 6 7))
  hnI : 0 < pl.nI
  znU : sr2lnkrtTuFiIB pl.lab h.nT ≤ Zb
  zRB : sr2lnkrtTuFeRB pl.lab h.nT ≤ Zb
  hnLab : ∀ τ < h.nT, pl.lab.nLab τ ≤ pl.nI
  htot : sr2lnkrtTuFeRB pl.lab h.nT * pl.nI ≤ pl.itm.nV
  htotR : sr2lnkrtTuFeRB pl.lab h.nT * pl.nI ≤ pl.itm.nR
  hS4000 : pl.itm.nV + pl.nI + sr2lnkrtTuFeRB pl.lab h.nT + h.nT + 1 ≤ lim.space + 4000 * Zb
  hvofB : ∀ τ < h.nT, ∀ ρ < pl.lab.cR τ, ∀ g < pl.lab.nLab τ, vofB τ ρ g = (pl.lab.vOf τ ρ g).elim 0 (fun v => v.val + 1)
  hrclB : ∀ τ < h.nT, ∀ ρ < pl.lab.cR τ, ∀ g < pl.lab.nLab τ, (pl.lab.vOf τ ρ g).isSome → rclB τ ρ g = pl.lab.rcl τ ρ g ∧ pl.lab.rcl τ ρ g < F.nCls
  hvofBW : ∀ τ ρ g, vofB τ ρ g ≤ Zb
  hrclBW : ∀ τ ρ g, rclB τ ρ g ≤ Zb
  hun : ∀ τ, pl.lab.un τ = true
  hoff0 : off 0 = 0
  hoffS : ∀ τ < h.nT, off (τ + 1) = off τ + pl.lab.cR τ
  hW : ((lim.space + 4000 * Zb : ℕ) : ℤ) ≤ lim.word
  hBW : ((lim.space + (Zb + h.nT * (numR * numJ)) : ℕ) : ℤ) ≤ lim.word
  hsp : PB + D ≤ lim.space
  hd : d + 3 < lim.depth
  hEPB : E ≤ PB
  hHv : ∀ s, 3 ≤ s → s < sr2lnkrtTuLayK → sr2lnkrtTuHvf h 0 0 0 s ≤ lim.space + 4000 * Zb
  ec_FT : Sr2lnkrexrF
  ec_FA : Sr2lnkrexrF
  ec_wm : ℕ
  ec_X : ℕ
  w8 : ℕ → ℕ → ℕ
  hbody : cfg.bEc = sr2lnkrtTuAsNU8ClB sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlPA ec_FT ec_FA Λ
  htb : cfg.tbEc = sr2lnkrtTuAsNU8ClT h.t Λ h.Kc ec_FT ec_FA ec_wm ec_X ks
  hPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.ec.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlEdP sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlCx sr2lnkrtTuSlCk sr2lnkrtTuSlCb sr2lnkrtTuSlCl sr2lnkrtTuSlDWE sr2lnkrtTuSlnW sr2lnkrtTuSlCk1 pl.ec.body))
  hDW : h.DWE + pl.nE * h.nW ≤ lim.space
  S : Sr2lnkrtTuAsNU3Src PB B0 E μ0 h pl.nE w8
  hw1 : ∀ q < pl.nE, w8 q 1 = (xq q).1.val
  hw5 : ∀ q < pl.nE, w8 q 5 = (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q)
  hwb : ∀ q < pl.nE, w8 q 1 ≤ Zb
  hxqE : ∀ q < pl.nE, xq q ∈ sr2lcEdges inst π F
  hrep : ∀ q < pl.nE, sr2lnkrtTuAsTLBRep Z t fp inst π F lst pIn pOut nP qf ((sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q))
  hxqT : ∀ q, (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q) < h.nT
  hXb : ∀ τ < h.nT, pl.xv τ ≤ Zb
  hKb : ∀ τ < h.nT, pl.κv τ ≤ Zb
  hBb : ∀ τ < h.nT, sr2lnkrtTuAsTMBbf pl τ ≤ Zb
  hLb : ∀ τ < h.nT, pl.lv τ ≤ Zb
  h1b : ∀ τ < h.nT, pl.k1 τ ≤ Zb
  hth : h.t = t
  hT : ec_FT.nk = 2
  hA : ec_FA.nk = 5
  hbA : ec_FA.bs Λ h.t h.Kc ks = sr2lnkrtEdStBA (Γ := Γ) t
  hbT : ec_FT.bs Λ h.t h.Kc ks = sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Z.rT
  hMl : ∀ q < pl.nE, sr2lnkrtEdTtL ec_FT ec_FA Λ h.t h.Kc ks (pl.lv (pl.ec.te q)) + h.PA * w8 q 1 + h.PA + w8 q 1 + q + 2 ≤ lim.space + 4000 * Zb
  hlX : ∀ q < pl.nE, pl.lv (pl.ec.te q) ≤ ec_X
  hwA : ∀ y ∈ ec_FA.wl, y ≤ ec_wm
  hwT : ∀ y ∈ ec_FT.wl, y ≤ ec_wm
  ec_hW : ((16 * sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t ec_FA.wl.length ec_FT.wl.length ec_wm (ec_FA.bs Λ h.t h.Kc ks).prod (ec_FT.bs Λ h.t h.Kc ks).prod ec_X : ℕ) : ℤ) ≤ lim.word
  hPA : h.PA = Γ.PA t
  hcls : ∀ x : Sr2lcEdge numR numJ nPv, (F.cls (x.1, π x.2.1)).val = Γ.tag t (π x.2.1).val + Γ.PA t * x.1.val
  eg_FT : Sr2lnkrexrF
  eg_FA : Sr2lnkrexrF
  eg_wm : ℕ
  eg_X : ℕ
  eg_HY : List ℕ
  eg_hbody : cfg.bEg = sr2lnkrtTuAsTWEgB sr2lnkrtTuLayK sr2lnkrtTuSlEDGE eg_FT eg_FA eg_HY Λ
  eg_htb : cfg.tbEg = sr2lnkrtTuAsTWInT (h.t * Λ.G * h.Kc * 2) (h.t * Λ.G * h.Kc * 5) eg_FA.wl.length eg_FT.wl.length eg_wm eg_X (eg_FA.bs Λ h.t h.Kc ks).prod eg_HY.length + 400
  eg_hPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.eg.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlEdP sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlCx sr2lnkrtTuSlCk sr2lnkrtTuSlCb sr2lnkrtTuSlCl sr2lnkrtTuSlDWE sr2lnkrtTuSlnW sr2lnkrtTuSlCk1 pl.eg.body))
  hw4 : ∀ q < pl.nE, w8 q 4 = (xq q).2.2.2.val
  eg_hwb : ∀ q < pl.nE, w8 q 4 ≤ Zb
  eg_hKc : h.Kc = Γ.Kc
  hG : Λ.G = sr2lnklG ent
  hFT : eg_FT.bs Λ t h.Kc ks = sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 (sr2lnktRI Z)
  hFA : eg_FA.bs Λ t h.Kc ks = sr2lnkrtEdStBA (Γ := Γ) t
  hHY : ∀ i, eg_HY.getD (i / 2 / Γ.Kc % sr2lnklG ent * 2 + i % 2) 0 = if i % 2 = 0 then Z.hi (i / 2 / Γ.Kc % sr2lnklG ent) else Z.yi (i / 2 / Γ.Kc % sr2lnklG ent)
  eg_hT : eg_FT.nk = 2
  eg_hA : eg_FA.nk = 5
  haX : ∀ q < pl.nE, w8 q 4 ≤ eg_X
  eg_hwA : ∀ y ∈ eg_FA.wl, y ≤ eg_wm
  eg_hwT : ∀ y ∈ eg_FT.wl, y ≤ eg_wm
  hwY : ∀ y ∈ eg_HY, y ≤ eg_wm
  hW16 : ((16 * ((eg_FA.bs Λ h.t h.Kc ks).prod + 2 ^ eg_wm + 2) : ℕ) : ℤ) ≤ lim.word
  eg_hW : ((16 * (sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t eg_FA.wl.length eg_FT.wl.length eg_wm (eg_FA.bs Λ h.t h.Kc ks).prod (eg_FT.bs Λ h.t h.Kc ks).prod eg_X + eg_HY.length) : ℕ) : ℤ) ≤ lim.word
  er_X : ℕ
  er_N8 : ℕ
  er_PV8 : ℕ
  er_Cb8 : ℕ
  er_Y8 : ℕ
  er_sPV8 : ℕ
  er_sN8 : ℕ
  er_tS8 : ℕ
  er_tF8 : ℕ
  er_eS8 : ℕ → ℕ → Sr2lnkrexE
  er_eF8 : ℕ → ℕ → Sr2lnkrexE
  er_rs8 : ℕ → ℕ → Bool
  er_fb8 : ℕ → ℕ → Bool
  er_hbody : cfg.bEr = sr2lnkrtTuTlErB sr2lnkrtTuLayK sr2lnkrtTuSlEDGE er_sPV8 er_sN8 er_eS8 er_eF8
  er_htb : cfg.tbEr = sr2lnkrtTuNxErT er_N8 er_tS8 er_tF8 er_Cb8 er_X er_Y8 + 405
  er_hPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.er.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlEdP sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlCx sr2lnkrtTuSlCk sr2lnkrtTuSlCb sr2lnkrtTuSlCl sr2lnkrtTuSlDWE sr2lnkrtTuSlnW sr2lnkrtTuSlCk1 pl.er.body))
  hsN : er_sN8 < sr2lnkrtTuLayK
  hvN : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 er_sN8 = er_N8
  hsP : er_sPV8 < sr2lnkrtTuLayK
  er_hvP : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 er_sPV8 = er_PV8
  hRS : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 21 done0) → Sr2lnkrtTuPfQ PB D pl.er.A pl.nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h pl.psID.A pl.nE 1) μ pl.nE 1 (fun c => c) (fun q => [pl.xv (pl.er.te q), pl.κv (pl.er.te q), sr2lnkrtTuAsTMBbf pl (pl.er.te q), pl.lv (pl.er.te q), h.DWE + q * h.nW, pl.k1 (pl.er.te q)]) fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν er_eS8 env er_N8 (fun p => if er_rs8 q p then 1 else 0) er_tS8
  hF : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 21 done0) → Sr2lnkrtTuPfQ PB D pl.er.A pl.nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h pl.psID.A pl.nE 1) μ pl.nE 1 (fun c => c) (fun q => [pl.xv (pl.er.te q), pl.κv (pl.er.te q), sr2lnkrtTuAsTMBbf pl (pl.er.te q), pl.lv (pl.er.te q), h.DWE + q * h.nW, pl.k1 (pl.er.te q)]) fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν er_eF8 env er_N8 (fun p => if er_fb8 q p then 1 else 0) er_tF8
  hCb : ∀ q < pl.nE, ((Finset.range er_N8).filter fun p => er_rs8 q p).card ≤ er_Cb8
  hX : ∀ q < pl.nE, w8 q 1 ≤ er_X
  hP1 : 1 ≤ er_PV8
  hY : er_PV8 ≤ er_Y8
  er_hW : (sr2lnkrtTuNxErB er_N8 er_Cb8 er_X er_Y8 : ℤ) ≤ lim.word
  hNW : (er_N8 : ℤ) ≤ lim.word
  hPV : er_PV8 = Γ.PV t
  hSm : ∀ q < pl.nE, ∀ p, p ∈ sr2lnktRS Γ t fp (sr2lnktYOf Z t fp) (sr2lnktB Γ (sr2lnktYOf Z t fp) (Γ.tag t (π (xq q).2.1).val) (Γ.tag t (xq q).2.2.2.val)) (Γ.tag t (π (xq q).2.1).val) (sr2lnktK Γ (sr2lnktYOf Z t fp) (Γ.tag t (π (xq q).2.1).val) (Γ.tag t (xq q).2.2.2.val)) ↔ p < er_N8 ∧ er_rs8 q p = true
  hfm : ∀ q < pl.nE, ∀ p < er_N8, er_fb8 q p = Γ.nktBit fp t (xq q).1.val (π (xq q).2.1).val p
  en_X : ℕ
  en_N8 : ℕ
  en_nP8 : ℕ
  en_nJ8 : ℕ
  en_PA8 : ℕ
  en_nPv8 : ℕ
  en_Cb8 : ℕ
  en_Y8 : ℕ
  en_sPOOL8 : ℕ
  en_sPA8 : ℕ
  en_snPv8 : ℕ
  en_sN8 : ℕ
  en_snP8 : ℕ
  en_snJ8 : ℕ
  en_tS8 : ℕ
  en_tF8 : ℕ
  en_eS8 : ℕ → ℕ → Sr2lnkrexE
  en_eF8 : ℕ → ℕ → Sr2lnkrexE
  en_rs8 : ℕ → ℕ → Bool
  en_fb8 : ℕ → ℕ → Bool
  en_a18 : ℕ → ℕ
  en_hbody : cfg.bEn = sr2lnkrtTuTlEnB sr2lnkrtTuLayK sr2lnkrtTuSlEDGE en_sPOOL8 en_sPA8 en_snPv8 en_sN8 en_snP8 en_snJ8 en_eS8 en_eF8
  en_htb : cfg.tbEn = sr2lnkrtTuNxEnT en_N8 en_tS8 en_tF8 en_X en_Y8 + 815
  en_hPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.en.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlEdP sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlCx sr2lnkrtTuSlCk sr2lnkrtTuSlCb sr2lnkrtTuSlCl sr2lnkrtTuSlDWE sr2lnkrtTuSlnW sr2lnkrtTuSlCk1 pl.en.body))
  hw2 : ∀ q < pl.nE, w8 q 2 = (xq q).2.1.val
  en_hwb : ∀ q < pl.nE, w8 q 2 ≤ Zb
  hsN' : en_sN8 < sr2lnkrtTuLayK
  hvN' : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 en_sN8 = en_N8
  hsP' : en_snP8 < sr2lnkrtTuLayK
  hvP' : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 en_snP8 = en_nP8
  hsJ' : en_snJ8 < sr2lnkrtTuLayK
  hvJ' : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 en_snJ8 = en_nJ8
  hsO : en_sPOOL8 < sr2lnkrtTuLayK
  hvO : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 en_sPOOL8 = h.POOL
  hsA : en_sPA8 < sr2lnkrtTuLayK
  hvA : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 en_sPA8 = en_PA8
  en_hsN : en_snPv8 < sr2lnkrtTuLayK
  en_hvN : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 en_snPv8 = en_nPv8
  hPool : ∀ q < pl.nE, (h.POOL + w8 q 2 < B0 ∨ E ≤ h.POOL + w8 q 2) ∧ h.POOL + w8 q 2 < PB ∧ μ0 (h.POOL + w8 q 2) = (en_a18 q : ℤ)
  ha1b : ∀ q < pl.nE, en_a18 q ≤ Zb
  en_hRS : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 22 done0) → Sr2lnkrtTuPfQ PB D pl.en.A pl.nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h pl.psID.A pl.nE 1) μ pl.nE 1 (fun c => c) (fun q => [pl.xv (pl.en.te q), pl.κv (pl.en.te q), sr2lnkrtTuAsTMBbf pl (pl.en.te q), pl.lv (pl.en.te q), h.DWE + q * h.nW, pl.k1 (pl.en.te q)]) fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν en_eS8 env en_N8 (fun p => if en_rs8 q p then 1 else 0) en_tS8
  en_hF : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 22 done0) → Sr2lnkrtTuPfQ PB D pl.en.A pl.nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h pl.psID.A pl.nE 1) μ pl.nE 1 (fun c => c) (fun q => [pl.xv (pl.en.te q), pl.κv (pl.en.te q), sr2lnkrtTuAsTMBbf pl (pl.en.te q), pl.lv (pl.en.te q), h.DWE + q * h.nW, pl.k1 (pl.en.te q)]) fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν en_eF8 env en_N8 (fun p => if en_fb8 q p then 1 else 0) en_tF8
  en_hCb : ∀ q < pl.nE, ((Finset.range en_N8).filter fun p => en_rs8 q p).card ≤ en_Cb8
  hj : ∀ q < pl.nE, w8 q 2 ≤ en_X
  hJ : en_nJ8 ≤ en_X
  ha : ∀ q < pl.nE, en_a18 q ≤ en_X
  hPv : en_nPv8 ≤ en_X
  hnP1 : 1 ≤ en_nP8
  hnP : en_nP8 ≤ en_Y8
  hPA1 : 1 ≤ en_PA8
  en_hPA : en_PA8 ≤ en_Y8
  en_hW : (sr2lnkrtTuNxEnB en_N8 en_Cb8 en_X en_Y8 : ℤ) ≤ lim.word
  en_hNW : (en_N8 : ℤ) ≤ lim.word
  hnPW : (en_nP8 : ℤ) ≤ lim.word
  hnJW : (en_nJ8 : ℤ) ≤ lim.word
  hnP8 : en_nP8 = nP
  hnJ8 : en_nJ8 = numJ
  hPA8 : en_PA8 = Γ.PA t
  hnPv8 : en_nPv8 = nPv
  ha1 : ∀ q < pl.nE, en_a18 q = (π (xq q).2.1).val
  en_hSm : ∀ q < pl.nE, ∀ p, p ∈ sr2lnktNS Γ t fp (sr2lnktYOf Z t fp) (sr2lnktB Γ (sr2lnktYOf Z t fp) (Γ.tag t (π (xq q).2.1).val) (Γ.tag t (xq q).2.2.2.val)) (Γ.tag t (π (xq q).2.1).val) (sr2lnktK Γ (sr2lnktYOf Z t fp) (Γ.tag t (π (xq q).2.1).val) (Γ.tag t (xq q).2.2.2.val)) ↔ p < en_N8 ∧ en_rs8 q p = true
  en_hfm : ∀ q < pl.nE, ∀ p < en_N8, en_fb8 q p = Γ.nktBit fp t (xq q).1.val (π (xq q).2.1).val p
  sr_w : ℕ → ℕ → ℕ
  sr_hPr : Sr2lnkrtTuTLPrF P D pl.srP sr2lnkrtTuSrE
  hHr : B0 ≤ pl.hdSr.A ∧ pl.hdSr.A ≤ E
  hnB : 16 * (8 * pl.nE + 10) ≤ pl.Bd
  sr_hdW : ∀ a ∈ pl.hdSrL, a ≤ lim.space + Zb
  hnCR : h.nT ≤ pl.nCR
  hnCJ : h.nT ≤ pl.nCJ
  hxt : ∀ q < pl.nE, pl.lab.etup (pl.xq q) < h.nT
  sr_S : Sr2lnkrtTuAsNU3Src PB B0 E μ0 h pl.nE sr_w
  sr_hw : ∀ q < pl.nE, ∀ f < 5, sr_w q (f + 1) = ([(pl.xq q).1.val, (pl.xq q).2.1.val, (pl.xq q).2.2.1.val, (pl.xq q).2.2.2.val, pl.lab.etup (pl.xq q)] : List ℕ).getD f 0
  hpool0 : ∀ j < numJ, μ0 (h.POOL + j) = (sr2lnkrtTuJiPv pl.π j : ℤ) ∧ h.POOL + j < PB ∧ (h.POOL + j < B0 ∨ E ≤ h.POOL + j)
  sr_ha1 : ∀ q < pl.nE, pl.a1q q = sr2lnkrtTuJiPv pl.π (pl.xq q).2.1.val
  hbK : ∀ q < pl.nE, sr2lnkrtTuFeK pl.lab (pl.xq q) ≤ pl.Bd ∧ 1 ≤ numJ
  hbv : ∀ q < pl.nE, pl.lab.eg (pl.xq q) ≤ pl.Bd ∧ (pl.F.cls ((pl.xq q).1, pl.π (pl.xq q).2.1)).val ≤ pl.Bd ∧ pl.lab.erow (pl.xq q) ≤ pl.Bd ∧ pl.lab.ename (pl.xq q) ≤ pl.Bd ∧ pl.a1q q ≤ pl.Bd ∧ h.DWE + q * h.nW ≤ lim.space ∧ pl.lab.cR (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ pl.lab.cJ (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ numR ≤ pl.Bd ∧ pl.nP ≤ pl.Bd ∧ numJ ≤ pl.Bd ∧ nPv ≤ pl.Bd ∧ h.nW ≤ pl.Bd
  hbS : ∀ q < pl.nE, sr2lnkrtTuFeSB pl.lab (pl.lab.etup (pl.xq q)) + pl.lab.cR (pl.lab.etup (pl.xq q)) * pl.lab.cJ (pl.lab.etup (pl.xq q)) ≤ pl.Bd
  hdSr_Pr : Sr2lnkrtTuTLPrF P D pl.hdSr.p (sr2lnkrtTuAsTD4bHdE 0 sr2lnkrtTuAsTD4bHdSrW)
  e47 : h.ex 47 = pl.eg.A
  e48 : h.ex 48 = pl.er.A
  e49 : h.ex 49 = pl.en.A
  e50 : h.ex 50 = pl.ec.A
  e6 : h.ex 6 = pl.CRa
  e7 : h.ex 7 = pl.CJa
  e9 : h.ex 9 = pl.sbA
  enR : h.nR = numR
  e15 : h.ex 15 = numJ
  e29 : h.ex 29 = pl.nP
  hdEt_Pr : Sr2lnkrtTuTLPrF P D pl.hdEt.p (sr2lnkrtTuAsTD4bHdE 0 sr2lnkrtTuAsTD4bHdEtW)
  hdGs_Pr : Sr2lnkrtTuTLPrF P D pl.hdGs.p (sr2lnkrtTuAsTD4bHdE 0 sr2lnkrtTuAsTD4bHdGsW)
  e1 : h.ex 51 = pl.srA
  e2 : h.ex 52 = pl.R0
  e3 : h.ex 4 = pl.nLm
  e4 : h.ex 21 = pl.cZ
  e5 : h.ex 22 = pl.DUMJ
  hdGsv_e2 : h.ex 53 = pl.gsA
  hdGsv_e4 : h.ex 1 = pl.nE
  hER : pl.ER = sr2lnkrtTuAsNU4ER pl.lab pl.π pl.F pl.nP pl.xq pl.nE
  hK : ∀ c < pl.nE, sr2lnkrtTuFeK pl.lab (pl.xq c) ≤ pl.Bd
  hg : ∀ c < pl.nE, pl.lab.eg (pl.xq c) ≤ pl.Bd
  hrow_hnP : pl.nP ≤ Zb
  hs : ∀ c < pl.nE, sr2lnkrtTuEwS1 pl.lab (pl.xq c) ≤ Zb
  hc : ∀ c < pl.nE, (pl.F.cls ((pl.xq c).1, pl.π (pl.xq c).2.1)).val ≤ pl.Bd
  rz_Pr : Sr2lnkrtTuTLPrF P D pl.rz.p (.c 0)
  gsSt_Pr : Sr2lnkrtTuTLPrF P D pl.gsP sr2lnkrtTuGsStE
  et_Pr : Sr2lnkrtTuTLPrF P D pl.etP sr2lnkrtTuEtE
  hpS_nl : ℕ
  hb : ∀ k < 1, P[pS + k]? = (sr2lnkrtTuAsHBlk hpS_nl .sort pS)[k]?
  gsSc_nl : ℕ
  hlib : Sr2lnkrtTuAsHLib P gsSc_nl
  gsSc_hb : ∀ k < 3, P[pG + k]? = (sr2lnkrtTuAsHBlk gsSc_nl (.sv3 sr2lnkrtTuGsAdE sr2lnkrtTuGsRvE) pG)[k]?
  h1 : 3 + sr2lnkrexDep sr2lnkrtTuGsAdE ≤ D
  h2 : 3 + sr2lnkrexDep sr2lnkrtTuGsRvE ≤ D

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
# WP7c-a: the structural and lab/sig ties of the BI hypotheses of the concrete placement (`ModSr2LayNestedKindRamTuAsWP7ca`)

Prefix `sr2lnkrtTuAsWP7c`. Agent WP7c, 2026-12-24.

All lemmas are at the concrete placement `pl := sr2lnkrtTuAsNU5Pl ..` (the `hpl` of `Sr2lnkrtTuAsNU9Hyp`).

## TABLE: field of `Sr2lnkrtTuAsWP7bBI` (and extras) -> source or residual
Legend: `ties` = `sr2lnkrtTuAsWP7c_ties` (rfl at `NU5Pl`); `lab` = `sr2lnkrtTuAsWP7c_lab` (here, via TBI1 lemmas); `csr` = `sr2lnkrtTuAsWP7c_csr`; `sort` = WP7cb; `BI` = WP7cc assembly.
| field | source |
| `hLay` | NU5 `_lay` from NU9Hyp `hS hE` (WP7cc) |
| `hER : E <= RECE` | RESIDUAL Word field `hER` (space budget `E + 1 = EDG`, WP4) |
| `hTUP` | `hB0 : B0 = TUP + 1 + 16 * nT` (rfl for the TP17 numerals) and `LayK >= 0` (WP7cc) |
| `hnT : h.nT = lab.nT` | NU9Hyp `hz : h.nT = z.nT` + `hzlab : z.nT = lab.nT` (rfl for `TP17z`) (WP7cc) |
| `hox hst hphc hloc hlvc hDUMJ hSG` | ties (rfl) |
| `hyEI hyED hyOX hySt hyLO hyLV hyPH` | ties / csr (`hyLV` uses NU9Hyp `hLnn`) |
| `hEoffM : Monotone rd.eOff` | NOT DERIVABLE for `rd = Sr2lcRd.ofCsr csr` (`csr.heOff_mono` only for `v < numR`). Used by BI5 only for `x < numR` (line `hEoffM (by omega)` in the `hmon` goal). STAGED: kept as a Misc hypothesis `hEoffM`; MAIN: weaken BI5/WP7bBI to `hEoffM : forall x < numR, rd.eOff x <= rd.eOff (x+1)`. |
| `hEoffB h0` | csr (`NU5_eOff_le`, `heOff_zero`) |
| `hLR : Sr2lkrtLR csr` | csr (`hLnn` + `hl_mem_iff` bounds) |
| `hxq hmonoS` | sort (WP7cb): from the Misc hypothesis `hsort : List.Sorted` of the listing `xq` by `TlSortRow` (NU4ER is the insertion sort; the listing `xq` IS the sorted one, BI5 `hxq`) |
| `hX` | sort: `FeX` = `mem` (NU9Hyp `hxqE`) + `all` + `dep` (residual Misc `hXall hXdep`: every edge is some `xq q`; the child row/name depend only on tuple/donor: `sr2lnkti_lab_ok`/NU3 listing) |
| `hun` | NU9Hyp `hun` |
| `hnL` | sort: `lab.nLab (etup x) <= nI` (NU9Hyp `hnLab`, `hxt` through `hXall`) and `nLm = nI` (ties) |
| `hcls` | `Fin.isLt` of the class (`F.cls ..` is `Fin nCls`) |
| `hψ` | CHOICE `ψ := sr2lnkrtTuAsWP7cPsi ξ nCls` (zero from `nCls` on); `sr2ltmTups` does not use `ψ` |
| `hRz` | ties (`R0 = rz.A`) |
| `hIW h2W hRw hnI hItW hR0W hedW hsmall` | Word structure `Sr2lnkrtTuAsWP7cWord` (for WP4b) |
| `hshlt hshR` | lab (here: `ZMod.val_lt`, `ZMod.natCast_zmod_val`) |
| `hpop hsigLen hSigV` | lab (TBI1 `_sigV`, `_sigLen`; set ties `Pm/E'/T` are `rfl`/`sr2lnktQ`; `nktG` bridge as TlSg `hG`) |
| `hcr hcj` | NU5 `_tabs` (WP7cc) |
| `hOW` and `howT` | NU5 `_tabs` (`ow = off` for `tau <= nT`) + NU9Hyp `hoff0 hoffS` + NU5d `_off_eq_RB` (here: `_ow`) |
| `hcols` | RESIDUAL Misc (chain-B JOF post, TBI1 `_cols` is the bridge: needs `(LayJOF B0 z, totJ, vJ) in done0`, `oj` steps, `hjv`) |
| `hmOW hnOW` | TM1 `mOW` `nOWe` (WP7cc: `hnOW` from NU5 `_tabs` `nOW = z.nT + 1` and `hz`; `hmOW` residual Misc if TM1 gives only the list) |
| `hzT : z.nT = h.nT` | NU9Hyp `hz` |
| `hA7 hA14` | Word structure (address bounds `OWa + nT`, `sbA + nT` `<= word`); `lim.Addr` from the layout `hLay` slots and `E <= space` |
| `hw19` | Word structure |
| `hkeep` | WP7cb (here: the frame lemma `_hkeep`) |
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)
  {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
  (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
  (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
  (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
  (vofB rclB : ℕ → ℕ → ℕ → ℕ) (S0 : ℕ)

/-- **Structural ties** of the concrete placement (all `rfl`). -/
theorem sr2lnkrtTuAsWP7c_ties :
    let pl := sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0
    pl.ox.nJ = numR + 1 ∧ (pl.st.nJ = numJ ∧ pl.psST.c = numI) ∧
    (pl.ph.nC = pl.cZ ∧ pl.cZ + 1 ≤ pl.psPH.c) ∧
    (pl.lo.nC = numR * numJ + 1 ∧ pl.psLO.c = numR * numJ + 3) ∧
    (pl.lv'.nC = csr.lOff (numR * numJ) ∧ csr.lOff (numR * numJ) ≤ pl.psLV.c) ∧
    pl.DUMJ = numR * numJ + 1 ∧ pl.tt.SG = pl.sig.A ∧ pl.R0 = pl.rz.A ∧
    (∀ q < pl.psEI.c, pl.ei.y q = ((Sr2lcRd.ofCsr csr).eI q).val) ∧
    (∀ q < pl.psEI.c, pl.ed.y q = ((Sr2lcRd.ofCsr csr).eD q).val) ∧
    (∀ f ≤ numR, pl.ox.y 0 f = (Sr2lcRd.ofCsr csr).eOff f) ∧
    (∀ (i : Fin numI) (j : Fin numJ), pl.st.y i.val j.val = (inst.T i j).val) ∧
    (∀ c < pl.cZ, pl.ph.y c = (ξ c).val) ∧
    (∀ q < pl.nE, (pl.F.cls ((pl.xq q).1, pl.π (pl.xq q).2.1)).val < pl.cZ) ∧
    pl.nLm = h.nI ∧ pl.nI = h.nI := by
  intro pl
  refine ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, ?_⟩, ⟨rfl, rfl⟩, ⟨rfl, le_rfl⟩, rfl, ?_, rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_,
    fun _ _ => rfl, ?_, rfl, rfl⟩
  · exact le_of_eq rfl
  · rfl
  · intro f hf
    show (if f ≤ numR then csr.eOff f else 0) = csr.eOff f
    rw [if_pos hf]
  · intro i j
    show (if hij : i.val < numI ∧ j.val < numJ then (inst.T ⟨i.val, hij.1⟩ ⟨j.val, hij.2⟩).val else 0) = _
    rw [dif_pos ⟨i.isLt, j.isLt⟩]
  · intro q _
    exact (pl.F.cls _).isLt

theorem sr2lnkrtTuAsWP7c_popAux (pIn pOut : ℕ) (b : Bool) :
    (if b = true then pOut else pIn) = if (if b = true then 1 else 0) = 0 then pIn else pOut := by
  cases b <;> simp

theorem sr2lnkrtTuAsWP7c_qAux (b : Bool) (A B : Finset ℕ) (p : ℕ) :
    (if b = true then decide (p ∈ A) else decide (p ∈ B)) = decide (p ∈ (if b then A else B)) := by
  cases b <;> simp

/-- **The lab bridges** at the concrete placement: `hpop`, `hsigLen`, `hSigV` (TBI1 lemmas with the `rfl` set ties). -/
theorem sr2lnkrtTuAsWP7c_lab :
    let pl := sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0
    (∀ τ < pl.lab.nT, pl.lab.pop τ = (if (if pl.bb τ then 1 else 0) = 0 then pl.tt.pIn else pl.tt.pOut)) ∧
    (∀ τ < pl.lab.nT, (pl.lab.sig τ).length = pl.sig.nG) ∧
    (∀ τ < pl.lab.nT, ∀ f < pl.sig.nG,
      ((Finset.range pl.sig.N).filter fun p => (pl.sig.Pm τ p && !(if pl.bb τ then pl.sig.E' τ p else pl.sig.T τ p)) &&
        decide ((p / pl.sig.DD) % pl.sig.nG = f)).card = (pl.lab.sig τ).getD f 0) ∧
    (∀ τ < pl.lab.nT, ((pl.lab.sig τ).length : ℤ) = (pl.sig.nG : ℤ)) := by
  intro pl
  have hsigl : ∀ τ < pl.lab.nT, pl.lab.sig τ = sr2lnktSig Γ t fp (sr2lnktYOf Z t fp)
      (sr2lnktTr Γ t fp (sr2lnktYOf Z t fp) inst π F τ).1
      (sr2lnktTr Γ t fp (sr2lnktYOf Z t fp) inst π F τ).2.1 (sr2lnktTr Γ t fp (sr2lnktYOf Z t fp) inst π F τ).2.2.1 :=
    fun τ _ => rfl
  have hlen : ∀ τ < pl.lab.nT, (pl.lab.sig τ).length = pl.sig.nG := fun τ hτ => by
    rw [hsigl τ hτ]
    exact sr2lnkrtTuAsTBI_sigLen Γ t fp (sr2lnktYOf Z t fp) _ _ _ _ rfl
  refine ⟨?_, hlen, ?_, fun τ hτ => by rw [hlen τ hτ]⟩
  · intro τ hτ
    show (if (sr2lnktTr Γ t fp (sr2lnktYOf Z t fp) inst π F τ).1 then pOut else pIn) =
      (if (if sr2lnkrtTuAsTQbb Z t fp inst π F τ then 1 else 0) = 0 then pIn else pOut)
    unfold sr2lnkrtTuAsTQbb
    exact sr2lnkrtTuAsWP7c_popAux pIn pOut _
  · intro τ hτ f hf
    rw [hsigl τ hτ]
    refine sr2lnkrtTuAsTBI_sigV Γ t fp (sr2lnktYOf Z t fp) _ _ _ _ _ _ _ rfl hf ?_ ?_ ?_ ?_
    · exact sr2lnkrtEdZs_tgt_sub Γ t fp _
    · intro p _
      unfold Sr2lnklGeo.nktG
      show _ = (p / (Γ.nktW * 3 * Γ.Kc)) % sr2lnklG ent
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_assoc]
    · intro p _; rfl
    · intro p _
      show (if sr2lnkrtTuAsTQbb Z t fp inst π F τ then sr2lnkrtTuAsNU5_sE Z t fp inst π F lst qf τ p
        else sr2lnkrtTuAsNU5_sT Z t fp inst π F lst qf τ p) = _
      have e : (if sr2lnkrtTuAsTQbb Z t fp inst π F τ then sr2lnkrtTuAsNU5_sE Z t fp inst π F lst qf τ p
          else sr2lnkrtTuAsNU5_sT Z t fp inst π F lst qf τ p) =
          (if sr2lnkrtTuAsTQbb Z t fp inst π F τ then
            decide (p ∈ (sr2lnktYOf Z t fp).env (sr2lnktTr Γ t fp (sr2lnktYOf Z t fp) inst π F τ).2.2.1) else
            decide (p ∈ Γ.nktTgt fp t (sr2lnktTr Γ t fp (sr2lnktYOf Z t fp) inst π F τ).2.2.1)) := by
        unfold sr2lnkrtTuAsNU5_sE sr2lnkrtTuAsNU5_sT sr2lnkrtTuAsTQE sr2lnkrtTuAsTQT
        cases sr2lnkrtTuAsTQbb Z t fp inst π F τ <;> simp
      rw [e]
      unfold sr2lnkrtTuAsTQbb sr2lnktQ
      exact sr2lnkrtTuAsWP7c_qAux _ _ _ _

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
# WP7c-b: CSR, OW/offset, shift, sorted-listing facts and `hkeep` (`ModSr2LayNestedKindRamTuAsWP7cb`)

Prefix `sr2lnkrtTuAsWP7c`. Agent WP7c, 2026-12-24. See the TABLE in `ModSr2LayNestedKindRamTuAsWP7ca`.

## EXACT STATEMENTS
* `_ow` : `hcr hcj`, `hOW` and `howT` (`pl.ow τ = FeRB lab τ` for `τ <= nT`), `nOW`/`OWa` ties; from `hoff0 hoffS` (NU9Hyp) and NU5 `_tabs`.
* `_sh` : `hshlt hshR`.
* `_psi`, `_hpsi` : the choice `ψ := fun c => if c < nCls then ξ c else 0` and `hψ`.
* `_xq`, `_mono`, `_nL` : `hxq hmonoS hnL` from the sortedness of the listing `xq` by `TlSortRow` and `FeX.all`.
* `_hkeep` : the four locals `4, c+19, c+23, c+162` are unchanged from the loader post to the htail locals (chain lemma over the
  `TD15` frames `hF1 hTf hUf` and the TD12 block frame `hV`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)
  {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
  (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
  (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
  (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
  (vofB rclB : ℕ → ℕ → ℕ → ℕ) (S0 : ℕ)

/-- **CSR value functions**: `hyLO hyLV hEoffB h0` (given `Sr2lkrtLR csr`). -/
theorem sr2lnkrtTuAsWP7c_csr (hlr : Sr2lkrtLR csr) :
    let pl := sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0
    (∀ p ≤ numR * numJ, (pl.lo.y p : ℤ) = μ0 (csr.L_OFF + p)) ∧
    (∀ p < csr.lOff (numR * numJ), (pl.lv'.y p : ℤ) = μ0 (csr.L_VAL + p)) ∧
    (∀ x ≤ numR, (Sr2lcRd.ofCsr csr).eOff x ≤ pl.psEI.c) ∧ (Sr2lcRd.ofCsr csr).eOff 0 = 0 := by
  intro pl
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun x hx => ?_, csr.heOff_zero⟩
  · show ((if p ≤ numR * numJ then csr.lOff p else 0 : ℕ) : ℤ) = _
    rw [if_pos hp]; exact (csr.hlOff_mem p hp).symm
  · show (((if p < csr.lOff (numR * numJ) then (μ0 (csr.L_VAL + p)).toNat else 0 : ℕ)) : ℤ) = _
    rw [if_pos hp]; exact Int.toNat_of_nonneg (hlr p hp).1
  · exact sr2lnkrtTuAsNU5_eOff_le csr hx

/-- **`hcr hcj hOW howT`** and the `OW` table ties, from the NU5 tabs and the offset recursion of NU9Hyp. -/
theorem sr2lnkrtTuAsWP7c_ow
    (hn : h.nT = (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).nT)
    (hoff0 : off 0 = 0)
    (hoffS : ∀ τ < h.nT, off (τ + 1) = off τ + (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).cR τ) :
    let pl := sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0
    (∀ τ < pl.lab.nT, pl.cr τ = pl.lab.cR τ) ∧ (∀ τ < pl.lab.nT, pl.cj τ = pl.lab.cJ τ) ∧
    (∀ τ ≤ pl.lab.nT, pl.ow τ = sr2lnkrtTuFeRB pl.lab τ) ∧ (pl.OWa = sr2lnkrtTuLayOW B0 ∧ pl.nOW = z.nT + 1) := by
  intro pl
  have tabs := sr2lnkrtTuAsNU5_tabs Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0
  have hl : pl.lab = sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP := rfl
  have hn' : h.nT = pl.lab.nT := hn
  refine ⟨fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_, tabs.2.2.2.2.1⟩
  · have := tabs.2.2.2.2.2.1 τ (by omega); rw [this]; rfl
  · have := tabs.2.2.2.2.2.2.1 τ (by omega); rw [this]; rfl
  · have e := tabs.2.2.2.2.2.2.2.2.1 τ (by omega)
    rw [e]
    exact sr2lnkrtTuAsNU5_off_eq_RB (nT := pl.lab.nT) (cr := fun τ => pl.lab.cR τ) hoff0
      (fun τ hτ => hoffS τ (by omega)) (fun _ _ => rfl) τ hτ

/-- **`hshlt hshR`**. -/
theorem sr2lnkrtTuAsWP7c_sh :
    let pl := sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0
    (∀ τ ρ g, pl.sh τ ρ g < 2 ^ w) ∧
    (∀ τ < pl.lab.nT, ∀ ρ < pl.lab.cR τ, ∀ g < pl.lab.nLab τ, (pl.lab.vOf τ ρ g).isSome →
      ((pl.sh τ ρ g : ℕ) : ZMod (2 ^ w)) = sr2ltmShR ξ pl.lab τ ρ g) := by
  intro pl
  refine ⟨fun τ ρ g => ?_, fun τ _ ρ _ g _ hs => ?_⟩
  · show (if (pl.lab.vOf τ ρ g).isSome then (sr2ltmShR ξ pl.lab τ ρ g).val else 0) < 2 ^ w
    split_ifs
    · exact ZMod.val_lt _
    · positivity
  · show (((if (pl.lab.vOf τ ρ g).isSome then (sr2ltmShR ξ pl.lab τ ρ g).val else 0 : ℕ)) : ZMod (2 ^ w)) = _
    rw [if_pos hs]
    exact ZMod.natCast_zmod_val _

end

section sorted

variable {numR numI numJ w nPv : ℕ}

theorem sr2lnkrtTuAsWP7c_headLe {a b : ℤ} {l l' : List ℤ} (h : a :: l ≤ b :: l') : a ≤ b := by
  by_contra hc
  have hc' : b < a := lt_of_not_ge hc
  exact absurd h (not_le.2 (show b :: l' < a :: l from List.Lex.rel hc'))




/-- The phase function `ψ`: `ξ` below `nCls`, zero from `nCls` on (`sr2ltmTups` does not depend on `ψ`). -/
def sr2lnkrtTuAsWP7cPsi {w : ℕ} (ξ : ℕ → ZMod (2 ^ w)) (nCls : ℕ) : ℕ → ZMod (2 ^ w) :=
  fun c => if c < nCls then ξ c else 0

theorem sr2lnkrtTuAsWP7c_hpsi {w : ℕ} (ξ : ℕ → ZMod (2 ^ w)) (nCls : ℕ) :
    sr2lnkrtTuAsWP7cPsi ξ nCls nCls = 0 := by
  simp [sr2lnkrtTuAsWP7cPsi]

end sorted

section keep


end keep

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
# WP7e-a: ER-indexed sorted listing and the JOF columns residual (`ModSr2LayNestedKindRamTuAsWP7ea`)

Prefix `sr2lnkrtTuAsWP7e`. Agent WP7e, 2026-12-24.

## DESIGN DECISION (task item 1)
BI5 hypotheses that use the listing: `hxq hX hmonoS hcls` and the output `FeEnt pl.lab (listing) ..` (also `hrow` inside the proof).
ALL of them are "sorted-row" uses (they identify `pl.ER[q]` = `TLRowOf pl q` with a named edge); BI5 never uses the loader-order
columns (those live in `NU9Hyp`, `pl.xq`, the sort-input stage `TLRsr`, which BI5 never reads cells of). So BI5 / TBI2 / WP7bb
(`Sr2lnkrtTuAsWP7bBI`, `_hin`, `_fact`, `_hR`) now take an extra listing `xs : ℕ → Sr2lcEdge ..` (placed right after `pl`), replacing
every `pl.xq` in them (statement-only change, proof bodies unchanged).
In the assembly `xs := sr2lnkrtTuAsWP7eXs pl` is **ER-indexed**: `xs q = pl.ER[q]` (default `pl.xq q` beyond the length). This is
better than WP7d's `xs = (Sorted lst)[q]`: NO order/idempotence/`lst` argument is needed. `pl.ER = NU4ER .. pl.xq nE` (NU9Hyp `hER`) is
`insertionSort` of `map pl.xq (range nE)`, hence
* `hxq` : by definition (`ER.length = nE`),
* `hmonoS` : `pairwise_insertionSort` (sorted by `TlSortRow`) + head of the row,
* `hX.mem` : `ER ~ map xq (range nE)` and NU9Hyp `hxqE`; `hX.all` : same perm + Misc `hXall` (loader listing covers all edges);
  `hX.dep` : Misc `hXdep` (= WP7d `_dep`),
* `hcls` : `Fin.isLt`; `hnL` : from `Sr2ltmLabOK.lt` (`etup x < nT`) + NU9Hyp `hnLab`, no listing at all.
So the Misc field `hsort` is DROPPED (false/unneeded); `hXall` (loader-order listing covers every edge: Ed post `lst.toFinset = edges`)
stays a Misc residual about `pl.xq`.

## hcols (task item 3)
`hmJ` (the JOF table `(LayJOF B0 z, totJ, vJ)` in `done0`), `vJ`, `hjv` (cell values = `jOf`) are NOT in NU9Hyp / NU1Tabs (the JOF
stage is chain-B's last store: `ChBPost.hJOF : μ (LayJOF + (pj τ + j)) = jofv τ j`; no tie `jofv = jOf` exists anywhere), and the
offset recursion `pj (τ+1) = pj τ + cj τ`, `pj nT = totJ` lives in the chain-A post (`ChAPost.pjStep pjEnd`) which NU9Hyp does not
carry (only `hpj : pj τ <= Zb`). So these are the residual fields of `Sr2lnkrtTuAsWP7eCols` (incl. `hh`, the run's `ChACHolds`, the
same one given to `_hin`); `hJB` is `rfl`-ish (PL1 `tt.JB`), `hnT`/`hTUP` come from `Par`. Theorem `sr2lnkrtTuAsWP7e_cols`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

section xs

variable {numR numI numJ w nPv : ℕ}

/-- The ER-indexed listing (`pl.xq q` beyond the length: junk). -/
def sr2lnkrtTuAsWP7eXs (pl : Sr2lnkrtTuTLPl numR numJ nPv) (q : ℕ) : Sr2lcEdge numR numJ nPv :=
  if hq : q < pl.ER.length then pl.ER[q] else pl.xq q

theorem sr2lnkrtTuAsWP7e_len (pl : Sr2lnkrtTuTLPl numR numJ nPv)
    (hER : pl.ER = sr2lnkrtTuAsNU4ER pl.lab pl.π pl.F pl.nP pl.xq pl.nE) : pl.ER.length = pl.nE := by
  rw [hER]; unfold sr2lnkrtTuAsNU4ER; simp [List.length_insertionSort]

theorem sr2lnkrtTuAsWP7e_perm (pl : Sr2lnkrtTuTLPl numR numJ nPv)
    (hER : pl.ER = sr2lnkrtTuAsNU4ER pl.lab pl.π pl.F pl.nP pl.xq pl.nE) :
    ∀ x, x ∈ pl.ER ↔ ∃ q < pl.nE, pl.xq q = x := by
  intro x
  rw [hER]; unfold sr2lnkrtTuAsNU4ER
  rw [(List.perm_insertionSort _ _).mem_iff]
  simp [List.mem_map, List.mem_range]

theorem sr2lnkrtTuAsWP7e_xs_get (pl : Sr2lnkrtTuTLPl numR numJ nPv)
    (hER : pl.ER = sr2lnkrtTuAsNU4ER pl.lab pl.π pl.F pl.nP pl.xq pl.nE) {q : ℕ} (hq : q < pl.nE) :
    sr2lnkrtTuAsWP7eXs pl q = pl.ER[q]'(by rw [sr2lnkrtTuAsWP7e_len pl hER]; exact hq) := by
  unfold sr2lnkrtTuAsWP7eXs
  rw [dif_pos (by rw [sr2lnkrtTuAsWP7e_len pl hER]; exact hq)]

/-- **`hxq`**. -/
theorem sr2lnkrtTuAsWP7e_hxq (pl : Sr2lnkrtTuTLPl numR numJ nPv)
    (hER : pl.ER = sr2lnkrtTuAsNU4ER pl.lab pl.π pl.F pl.nP pl.xq pl.nE) :
    ∀ q < pl.nE, pl.ER[q]? = some (sr2lnkrtTuAsWP7eXs pl q) := by
  intro q hq
  rw [sr2lnkrtTuAsWP7e_xs_get pl hER hq]
  exact List.getElem?_eq_getElem _

/-- **`hmonoS`** (head of the sort row = the group key). -/
theorem sr2lnkrtTuAsWP7e_mono (pl : Sr2lnkrtTuTLPl numR numJ nPv)
    (hER : pl.ER = sr2lnkrtTuAsNU4ER pl.lab pl.π pl.F pl.nP pl.xq pl.nE) :
    ∀ q q', q ≤ q' → q' < pl.nE →
      sr2lnkrtTuFeK pl.lab (sr2lnkrtTuAsWP7eXs pl q) ≤ sr2lnkrtTuFeK pl.lab (sr2lnkrtTuAsWP7eXs pl q') := by
  intro q q' hqq hq'
  have hpw : List.Pairwise (fun a b => sr2lnkrtTuTlSortRow pl.lab pl.π pl.F pl.nP a ≤ sr2lnkrtTuTlSortRow pl.lab pl.π pl.F pl.nP b)
      pl.ER := by
    rw [hER]; unfold sr2lnkrtTuAsNU4ER
    have : Std.Total (fun a b : Sr2lcEdge numR numJ nPv =>
        sr2lnkrtTuTlSortRow pl.lab pl.π pl.F pl.nP a ≤ sr2lnkrtTuTlSortRow pl.lab pl.π pl.F pl.nP b) := ⟨fun a b => le_total _ _⟩
    have : IsTrans (Sr2lcEdge numR numJ nPv) (fun a b : Sr2lcEdge numR numJ nPv =>
        sr2lnkrtTuTlSortRow pl.lab pl.π pl.F pl.nP a ≤ sr2lnkrtTuTlSortRow pl.lab pl.π pl.F pl.nP b) := ⟨fun a b c => le_trans⟩
    exact List.pairwise_insertionSort _ _
  have hs : sr2lnkrtTuTlSortRow pl.lab pl.π pl.F pl.nP (sr2lnkrtTuAsWP7eXs pl q) ≤
      sr2lnkrtTuTlSortRow pl.lab pl.π pl.F pl.nP (sr2lnkrtTuAsWP7eXs pl q') := by
    have hl := sr2lnkrtTuAsWP7e_len pl hER
    rw [sr2lnkrtTuAsWP7e_xs_get pl hER (by omega), sr2lnkrtTuAsWP7e_xs_get pl hER hq']
    rcases hqq.eq_or_lt with h | h
    · subst h; exact le_rfl
    · exact List.pairwise_iff_getElem.1 hpw q q' _ _ h
  have := sr2lnkrtTuAsWP7c_headLe hs
  simpa [sr2lnkrtTuTlSortRow, sr2lnkrtTuAsWP7c_headLe] using this

/-- **`hX`** for the ER-indexed listing. -/
theorem sr2lnkrtTuAsWP7e_hX {inst : SrListInst numR numI numJ w} (pl : Sr2lnkrtTuTLPl numR numJ nPv)
    (hER : pl.ER = sr2lnkrtTuAsNU4ER pl.lab pl.π pl.F pl.nP pl.xq pl.nE)
    (hxqE : ∀ q < pl.nE, pl.xq q ∈ sr2lcEdges inst pl.π pl.F)
    (hXall : ∀ x ∈ sr2lcEdges inst pl.π pl.F, ∃ q < pl.nE, pl.xq q = x)
    (hXdep : ∀ x ∈ sr2lcEdges inst pl.π pl.F, ∀ y ∈ sr2lcEdges inst pl.π pl.F, pl.lab.etup x = pl.lab.etup y →
      x.1 = y.1 → x.2.1 = y.2.1 → pl.lab.erow x = pl.lab.erow y ∧ pl.lab.ename x = pl.lab.ename y) :
    Sr2lnkrtTuFeX inst pl.π pl.F pl.lab (sr2lnkrtTuAsWP7eXs pl) pl.nE := by
  have hl := sr2lnkrtTuAsWP7e_len pl hER
  refine ⟨fun q hq => ?_, fun x hx => ?_, hXdep⟩
  · rw [sr2lnkrtTuAsWP7e_xs_get pl hER hq]
    obtain ⟨i, hi, he⟩ := (sr2lnkrtTuAsWP7e_perm pl hER _).1 (List.getElem_mem _)
    rw [← he]; exact hxqE i hi
  · obtain ⟨q0, hq0, rfl⟩ := hXall x hx
    have hm : pl.xq q0 ∈ pl.ER := (sr2lnkrtTuAsWP7e_perm pl hER _).2 ⟨q0, hq0, rfl⟩
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
    have hi' : i < pl.nE := by rw [← hl]; exact hi
    exact ⟨i, hi', by rw [sr2lnkrtTuAsWP7e_xs_get pl hER hi']; exact he⟩

/-- **`hnL`** from the lab facts only. -/
theorem sr2lnkrtTuAsWP7e_nL {inst : SrListInst numR numI numJ w} (h : Sr2lnkrtTuHv) (pl : Sr2lnkrtTuTLPl numR numJ nPv)
    (hOK : Sr2ltmLabOK inst pl.π pl.F pl.lab) (hnT : h.nT = pl.lab.nT)
    (hnLab : ∀ τ < h.nT, pl.lab.nLab τ ≤ pl.nI) (hnLm : pl.nLm = pl.nI) :
    ∀ x ∈ sr2lcEdges inst pl.π pl.F, pl.lab.nLab (pl.lab.etup x) ≤ pl.nLm := by
  intro x hx
  rw [hnLm]; exact hnLab _ (by rw [hnT]; exact (hOK.lt x hx).1)

end xs

section cols

variable {numR numJ nPv : ℕ}

/-- **The residual JOF-column facts** (exact premises of `sr2lnkrtTuAsTBI_cols` not derivable from NU9Hyp / NU1Tabs). -/
structure Sr2lnkrtTuAsWP7eCols (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz) (B0 RECE : ℕ)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) (μ : ℕ → ℤ) (done0 : List Sr2lnkrtTuChATab) : Type where
  hh : Sr2lnkrtTuChACHolds μ (sr2lnkrtTuAsBITabs h z B0 pl done0)
  vJ : ℕ → ℕ
  hmJ : (sr2lnkrtTuLayJOF B0 z, z.totJ, vJ) ∈ done0
  hpjS : ∀ τ < pl.lab.nT, pl.oj (τ + 1) = pl.oj τ + pl.lab.cJ τ
  hpjE : pl.oj pl.lab.nT = z.totJ
  hEnd : sr2lnkrtTuLayEnd B0 z ≤ RECE
  hjv : ∀ τ < pl.lab.nT, ∀ j < pl.lab.cJ τ, vJ (pl.oj τ + j) = (pl.lab.jOf τ j).elim 0 fun j => j.val + 1

theorem sr2lnkrtTuAsWP7e_cols {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {B0 RECE TUP : ℕ}
    {pl : Sr2lnkrtTuTLPl numR numJ nPv} {μ : ℕ → ℤ} {done0 : List Sr2lnkrtTuChATab}
    (C : Sr2lnkrtTuAsWP7eCols h z B0 RECE pl μ done0) (hJB : pl.tt.JB = sr2lnkrtTuLayJOF B0 z)
    (hzT : z.nT = pl.lab.nT) (hTUP : TUP + 1 + 16 * pl.lab.nT ≤ B0 + sr2lnkrtTuLayK) :
    ∀ τ < pl.lab.nT, TUP + 1 + 16 * pl.lab.nT ≤ pl.tt.JB + pl.oj τ ∧
      pl.tt.JB + pl.oj τ + pl.lab.cJ τ ≤ RECE ∧
      ∀ j < pl.lab.cJ τ, μ (pl.tt.JB + pl.oj τ + j) = (((pl.lab.jOf τ j).elim 0 fun j => j.val + 1 : ℕ) : ℤ) :=
  sr2lnkrtTuAsTBI_cols pl.lab z B0 TUP RECE pl.tt.JB pl.oj μ (sr2lnkrtTuAsBITabs h z B0 pl done0) C.hh C.vJ
    (sr2lnkrtTuAsBI_memDone0 C.hmJ) hJB hzT hTUP C.hpjS C.hpjE C.hEnd C.hjv

end cols

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# ASM-E a: bucket B9 (WP7 back-end) statements (`ModSr2LayNestedKindRamTuAsASMEa`)

Prefix `sr2lnkrtTuAsASME`. Tag E.

## Inputs asked of other buckets
* **Bucket S (`mtIn`/`doneIB`)**: `Sr2lnkrtTuAsASMEDoneIB B0 E z h done0 off pj rclv vofv inv0 jofv`: `done0` (and `doneIB`) contains the four chain-B tables
  RCL `(LayRCL, nI*totW, BqSVal off nT nI rclv)`, VOF (same with `vofv`), INV `(LayINV, nInv, inv0)`, JOF `(LayJOF, totJ, BqSVal pj nT 1 (fun τ ρ _ => jofv τ ρ))`,
  each with `B0 + LayK <= t.1` and `t.1 + t.2.1 <= E` (`d0b`); `d0d` (disjoint from `TLSlots`) is the generic `Num.d0d` over all of `done0`.
  Holds of these tables from `ChBPost` (`hRCL hVOF hINV hJOF` + `BqS_val`) is S's job.
* **Bucket P**: `Sr2lnkrtTuAsWP7cWord lim pl numI w` (WP7cc, verbatim): hIW h2W hRw hnI hItW hR0W hedW hpInW hpOutW hnGW hA7 hA14 hw19; plain `<= lim.word` bounds.
* **Bucket L**: `E = ChAE`, `E + 1 = EDG`, `RECE = EDG`; `off`/`pj` the concrete prefix sums of `lab.cR`/`lab.cJ`; `jofv := ChBFrJofV (ChBFrInv π nPJ) ..`.

## Proved
`sr2lnkrtTuAsASME_cols`: `Sr2lnkrtTuAsWP7eCols` from DoneIB + ChBPost + ties (`oj = pj` on `<= nT`, `lab.cJ = cj`, `jofv = jOf` from `ChBLab_jof`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

/-- The chain-B tables required in `done0`. -/
structure Sr2lnkrtTuAsASMEDoneIB (B0 E : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (done0 : List Sr2lnkrtTuChATab)
    (off pj : ℕ → ℕ) (rclv vofv : ℕ → ℕ → ℕ → ℕ) (inv0 : ℕ → ℕ) (jofv : ℕ → ℕ → ℕ) : Prop where
  mRCL : (sr2lnkrtTuLayRCL B0 z, z.nI * z.totW, sr2lnkrtTuBqSVal off h.nT h.nI rclv) ∈ done0
  mVOF : (sr2lnkrtTuLayVOF B0 z, z.nI * z.totW, sr2lnkrtTuBqSVal off h.nT h.nI vofv) ∈ done0
  mINV : (sr2lnkrtTuLayINV B0 z, z.nInv, inv0) ∈ done0
  mJOF : (sr2lnkrtTuLayJOF B0 z, z.totJ, sr2lnkrtTuBqSVal pj h.nT 1 (fun τ ρ _ => jofv τ ρ)) ∈ done0
  d0b : ∀ t ∈ [(sr2lnkrtTuLayRCL B0 z, z.nI * z.totW), (sr2lnkrtTuLayVOF B0 z, z.nI * z.totW),
      (sr2lnkrtTuLayINV B0 z, z.nInv), (sr2lnkrtTuLayJOF B0 z, z.totJ)],
    B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2 ≤ E

section cols

variable {numR numJ nPv : ℕ}


end cols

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
# ASM-S2: bucket B6 residual records and `mtIn` Holds (`ModSr2LayNestedKindRamTuAsASMS2a`)

Prefix `sr2lnkrtTuAsASMS2`. Agent S2, 2026-12-24. Re-states the (short) S wrappers of `ASMSa` (not imported: unbuilt) and uses `ASMEa` (E).

## Proved here
* `_tab`: generic block-decoded table Holds: from the block-cell facts `μ (A + ((off τ + ρ) * dv + f)) = V τ ρ f`
  to `∀ i < off m * dv, μ (A + i) = BqSVal off m dv V i`.
* `B4Tabs`, `_holdsB4`: `ChACHolds μ3 (B4Tabs ..)` for the four chain-B tables RCL, VOF, INV, JOF, from `Sr2lnkrtTuChBPost`
  (`hRCL hVOF hINV hJOF`; the tables are exactly the memberships of `Sr2lnkrtTuAsASMEDoneIB`).
* `_holds_doneIB`: `ChACHolds μ3 doneIB` from `doneIB ⊆ Tf ++ B4Tabs`, `Holds μ3 Tf` (`Tf` = the front tables; for the 11 tables of
  `NU1Tabs` this is `sr2lnkrtTuAsNU1_holds` from `ChBPost.A` + the ID cells `hID`) and `ChBPost`.
* `_mtIn`: the `TP14BRes.mtIn` field from `ChBPost` + that Holds fact (`WP8_Mt_of_post`).
* `Sr2lnkrtTuAsASMS2Out` (the B6 Out fields of `WP1cRes.PR`: `hMfr hMb hspO hIB hMt hMu mtIn hFr hB`) and
  `sr2lnkrtTuAsASMS2_B6`: `Out` from the ONE residual structure `Sr2lnkrtTuAsASMS2Res`.

## Residual structure `Sr2lnkrtTuAsASMS2Res`
* `R0`, `R1 : Sr2lnkrtTuAsTP14Res ..` with `ex := TP13Ex0 N nE EDG CLS (nTg/nF) nP pO` resp. `TP13ExB .. (ChAE B0 z)`, `SL = numJ/nP+1, AO = 2, nPv = PA`,
  `Mfr := WP1cMfrDef μ Scr Dpv`, `Mb := WP8Mb Mfr PB D B0 E (LayHv ..) z`, `Mt := WP8Mt Mfr PB D B0 E doneIB`.
  The `fr`/`b` fields (about 200 each) come from the run hypotheses, the WP5a/c/d bundles, WP8/TP14 lemmas; `R1.b.mtIn` is `_mtIn` from `_holds_doneIB`.
* the IB stage record `hS : ChAStuff ..` (`sr2lnkrtTuAsG3_itm` / TP6 `_ib`) with the ties `s.A = q.ibA, s.n = nT+1, s.H = B0, s.hv = [q.ibA,CRa,q.nlA], s.p = pIB`, `hd0`, `hcell`, `hT`;
* the cells of `hMt`: `μ (q.EO + q.numR) = q.psEIc`, `μ (q.LO + q.numRJ) = q.lvN` with `XzO` and outside-the-layout side conditions (loader/NU2 facts).
Hypotheses of `_B6` (not residual): `Scr = PB + np`, `np + Dpv ≤ D`, `ChAE B0 z ≤ lim.space`, `pFr = hb + 61`.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch.Modular.SharedRows

open Light

/-- Holds of a block-decoded table. -/
theorem sr2lnkrtTuAsASMS2_tab {μ : ℕ → ℤ} {A m dv total : ℕ} {off : ℕ → ℕ} (hmono : Monotone off) (h0 : off 0 = 0)
    (hn : total = off m * dv) (V : ℕ → ℕ → ℕ → ℕ)
    (hcell : ∀ τ < m, ∀ ρ < off (τ + 1) - off τ, ∀ f < dv, μ (A + ((off τ + ρ) * dv + f)) = (V τ ρ f : ℕ)) :
    ∀ i < total, μ (A + i) = (sr2lnkrtTuBqSVal off m dv V i : ℕ) := by
  intro i hi
  have hdv : 0 < dv := by
    rcases Nat.eq_zero_or_pos dv with h | h
    · subst h; simp at hn; omega
    · exact h
  have hg : i / dv < off m := (Nat.div_lt_iff_lt_mul hdv).2 (by rw [hn] at hi; exact hi)
  obtain ⟨h1, h2, h3⟩ := sr2lnkrtTuDc_spec h0 hg
  obtain ⟨τ, ρ, f, hτ, hρ, hf, e⟩ : ∃ τ ρ f, τ < m ∧ ρ < off (τ + 1) - off τ ∧ f < dv ∧ i = (off τ + ρ) * dv + f := by
    refine ⟨_, i / dv - off (sr2lnkrtTuDcT off m (i / dv)), i % dv, h1, by omega, Nat.mod_lt _ hdv, ?_⟩
    have : off (sr2lnkrtTuDcT off m (i / dv)) + (i / dv - off (sr2lnkrtTuDcT off m (i / dv))) = i / dv := by omega
    rw [this]; exact (Nat.div_add_mod' i dv).symm
  subst e
  rw [sr2lnkrtTuBqS_val hmono hτ hρ hf V]
  exact hcell τ hτ ρ hρ f hf

/-- The four chain-B tables (RCL, VOF, INV, JOF), as in `Sr2lnkrtTuAsASMEDoneIB`. -/
def sr2lnkrtTuAsASMS2B4Tabs (B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (off pj : ℕ → ℕ)
    (rclv vofv : ℕ → ℕ → ℕ → ℕ) (inv0 : ℕ → ℕ) (jofv : ℕ → ℕ → ℕ) : List Sr2lnkrtTuChATab :=
  [(sr2lnkrtTuLayRCL B0 z, z.nI * z.totW, sr2lnkrtTuBqSVal off h.nT h.nI rclv),
   (sr2lnkrtTuLayVOF B0 z, z.nI * z.totW, sr2lnkrtTuBqSVal off h.nT h.nI vofv),
   (sr2lnkrtTuLayINV B0 z, z.nInv, inv0),
   (sr2lnkrtTuLayJOF B0 z, z.totJ, sr2lnkrtTuBqSVal pj h.nT 1 (fun τ ρ _ => jofv τ ρ))]

/-- **Holds of the four chain-B tables** from the chain-B post. -/
theorem sr2lnkrtTuAsASMS2_holdsB4 {PB D B0 E : ℕ} {μ0 μ : ℕ → ℤ} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz}
    {off noff pj : ℕ → ℕ} {qf xv κv bv lv dw k1 : ℕ → ℕ} {mkT mkX : ℕ → ℕ → ℕ}
    {wd nd : ℕ → ℕ → ℕ → ℕ → ℕ} {cr cn cj : ℕ → ℕ} {rclv vofv : ℕ → ℕ → ℕ → ℕ} {inv0 : ℕ → ℕ} {jofv : ℕ → ℕ → ℕ}
    (hP : Sr2lnkrtTuChBPost PB D B0 E μ0 μ h z off noff pj qf xv κv bv lv dw k1 mkT mkX wd nd cr cn cj rclv vofv inv0 jofv) :
    Sr2lnkrtTuChACHolds μ (sr2lnkrtTuAsASMS2B4Tabs B0 z h off pj rclv vofv inv0 jofv) := by
  have hA := hP.A
  obtain ⟨-, hnT, hnI⟩ := hA.lay
  have hnIW : z.nI * z.totW = off h.nT * h.nI := by rw [hA.offEnd, hnI, Nat.mul_comm]
  intro t ht i hi
  simp only [sr2lnkrtTuAsASMS2B4Tabs, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> simp only at hi ⊢
  · exact sr2lnkrtTuAsASMS2_tab hA.offMono hA.off0 hnIW _ hP.hRCL i hi
  · exact sr2lnkrtTuAsASMS2_tab hA.offMono hA.off0 hnIW _ hP.hVOF i hi
  · exact hP.hINV i hi
  · exact sr2lnkrtTuAsASMS2_tab (m := h.nT) (dv := 1) hA.pjMono hA.pj0 (by rw [hA.pjEnd]; simp) _
      (fun τ hτ ρ hρ f hf => by
        have := hP.hJOF τ hτ ρ hρ
        have hf0 : f = 0 := by omega
        subst hf0; simpa using this) i hi

/-- `Holds μ3 doneIB` from `doneIB ⊆ Tf ++ B4Tabs`, the front tables `Tf` and the chain-B post. -/
theorem sr2lnkrtTuAsASMS2_holds_doneIB {μ : ℕ → ℤ} {doneIB Tf B4 : List Sr2lnkrtTuChATab}
    (hsub : ∀ t ∈ doneIB, t ∈ Tf ∨ t ∈ B4) (hf : Sr2lnkrtTuChACHolds μ Tf) (hb : Sr2lnkrtTuChACHolds μ B4) :
    Sr2lnkrtTuChACHolds μ doneIB := by
  intro t ht i hi
  rcases hsub t ht with h | h
  · exact hf t h i hi
  · exact hb t h i hi

/-- **The `TP14BRes.mtIn` field**: `ChBPost` + the Holds fact give `Mt`. -/
theorem sr2lnkrtTuAsASMS2_mtIn {Mfr : (ℕ → ℤ) → Prop} {PB D B0 E : ℕ} {doneIB : List Sr2lnkrtTuChATab}
    {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {μ1 μ3 : ℕ → ℤ} (hm : Mfr μ1)
    {off noff pj qf xv κv bv lv dw k1 : ℕ → ℕ} {mkT mkX : ℕ → ℕ → ℕ}
    {wd nd : ℕ → ℕ → ℕ → ℕ → ℕ} {cr cn cj : ℕ → ℕ} {rclv vofv : ℕ → ℕ → ℕ → ℕ} {inv0 : ℕ → ℕ} {jofv : ℕ → ℕ → ℕ}
    {Tf : List Sr2lnkrtTuChATab}
    (hP : Sr2lnkrtTuChBPost PB D B0 E μ1 μ3 h z off noff pj qf xv κv bv lv dw k1 mkT mkX wd nd cr cn cj rclv vofv inv0 jofv)
    (hsub : ∀ t ∈ doneIB, t ∈ Tf ∨ t ∈ sr2lnkrtTuAsASMS2B4Tabs B0 z h off pj rclv vofv inv0 jofv)
    (hf : Sr2lnkrtTuChACHolds μ3 Tf) :
    sr2lnkrtTuAsWP8Mt Mfr PB D B0 E doneIB μ3 :=
  sr2lnkrtTuAsWP8_Mt_of_post hm hP (sr2lnkrtTuAsASMS2_holds_doneIB hsub hf (sr2lnkrtTuAsASMS2_holdsB4 hP))



/-- `hspO` from `ChAE B0 z ≤ lim.space`. -/
theorem sr2lnkrtTuAsASMS2_hspO (B0 : ℕ) (z : Sr2lnkrtTuSz) {space : ℕ} (h : sr2lnkrtTuChAE B0 z ≤ space) :
    sr2lnkrtTuLayOJ B0 z + z.nT < space := by
  unfold sr2lnkrtTuChAE sr2lnkrtTuLayEnd sr2lnkrtTuLayJOF sr2lnkrtTuLayINV sr2lnkrtTuLayVOF sr2lnkrtTuLayRCL
    sr2lnkrtTuLayMKX sr2lnkrtTuLayMKT sr2lnkrtTuLayNB sr2lnkrtTuLayWB sr2lnkrtTuLayDWE sr2lnkrtTuLayCk1 sr2lnkrtTuLayCd
    sr2lnkrtTuLayCl sr2lnkrtTuLayCb sr2lnkrtTuLayCk sr2lnkrtTuLayCx sr2lnkrtTuLayREP sr2lnkrtTuLayOJ sr2lnkrtTuLayON sr2lnkrtTuLayOW sr2lnkrtTuLayH at h
  unfold sr2lnkrtTuLayOJ sr2lnkrtTuLayON sr2lnkrtTuLayOW sr2lnkrtTuLayH
  omega

/-- **The B6 Out fields** of `WP1cRes.PR` (verbatim field types of `Sr2lnkrtTuAsWP1cPro`). -/
structure Sr2lnkrtTuAsASMS2Out (lim : Limits) (P' : Program) (d : ℕ) (μ : ℕ → ℤ)
    (Scr Dpv P FR numJ nP pO t Kc nTg nF nB PA PV EDG nE CLS nT N B0 : ℕ) (z : Sr2lnkrtTuSz)
    (pFr pB pIB Tfr Tb Tib : ℕ) (Mfr Mb Mt Mu : (ℕ → ℤ) → Prop) (q : Sr2lnkrtTuAsTDQTIn) (FiIB : ℕ)
    (u : Sr2lnkrtTuAsTDQUIn) (PB D E : ℕ) (done0 doneIB : List Sr2lnkrtTuChATab) (POOL hb CRa : ℕ)
    (Q0 : Sr2lnkrtTuAsTLFDat) (qf : ℕ → ℕ) : Prop where
  hMfr : ∀ μ1 : ℕ → ℤ, (∀ a, (a < Scr ∨ Scr + Dpv ≤ a) → μ1 a = μ a) → Mfr μ1
  hMb : ∀ μ2, Mb μ2 → μ2 (sr2lnkrtTuLayOW B0 + z.nT) = z.totW ∧ μ2 (sr2lnkrtTuLayON B0 z + z.nT) = z.totN ∧ μ2 (sr2lnkrtTuLayOJ B0 z + z.nT) = z.totJ
  hspO : sr2lnkrtTuLayOJ B0 z + z.nT < lim.space
  hIB : ∀ μ3, Mt μ3 → ∀ args : List ℤ, Sr2lnkrtTuAsWP8IBArgs q.ibA (nT + 1) B0 PB [q.ibA, CRa, q.nlA] args →
    Meets lim P' pIB (d + 1) args μ3 Tib (fun r μ4 => r = 0 ∧ Mu μ4)
  hMt : ∀ μ3, Mt μ3 → μ3 (q.EO + q.numR) = q.psEIc ∧ μ3 (q.LO + q.numRJ) = q.lvN
  hMu : ∀ μ4, Mu μ4 → μ4 (u.ibA + u.nT) = u.FiIB ∧ Sr2lnkrtTuExt PB D B0 E μ μ4 ∧ Sr2lnkrtTuChACHolds μ4 done0
  mtIn : ∀ μ3, Mt μ3 → Sr2lnkrtTuChACHolds μ3 doneIB
  hFr : ∀ μ1, Mfr μ1 → ∀ args : List ℤ, Sr2lnkrtTuAsTP12FrOk PB B0 EDG (sr2lnkrtTuAsTP13z0 z) (sr2lnkrtTuAsTLFL B0 (sr2lnkrtTuAsTP13z0 z) (sr2lnkrtTuAsTP13h0 B0 z P t Kc FR nF nB PV PA numJ nP EDG POOL q.numR (sr2lnkrtTuAsTP13Ex0 N nE EDG CLS (nTg / nF) nP pO)) hb Q0 qf) args → Meets lim P' pFr (d + 1) args μ1 Tfr (fun r μ2 => r = 0 ∧ Mb μ2)
  hB : ∀ μ2, Mb μ2 → ∀ args : List ℤ, Sr2lnkrtTuAsTP12BOk PB B0 z (sr2lnkrtTuAsTP13hB B0 z P t Kc FR nF nB PV PA numJ nP EDG POOL q.numR (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z))) numJ nP PA POOL args → Meets lim P' pB (d + 1) args μ2 Tb (fun r μ3 => r = 0 ∧ Mt μ3)

/-- **The residual structure of B6** (everything not derivable from finished packages; exact terms). -/
structure Sr2lnkrtTuAsASMS2Res {W : ℤ} {S Zb : ℕ} {Ds : List Sr2lnkrexE} (lim : Limits) (P' : Program) (d pB PB D B0 E : ℕ)
    (z : Sr2lnkrtTuSz) (P t Kc FR nF nB PV PA EDG POOL numJ nP N nE CLS nTg pO : ℕ) (tau : ℕ → ℕ)
    (Q0 : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ : ℕ → ℤ) (Scr Dpv : ℕ) (q : Sr2lnkrtTuAsTDQTIn)
    (u : Sr2lnkrtTuAsTDQUIn) (doneIB done0 : List Sr2lnkrtTuChATab) (nT pIB Tfr Tb Tib CRa : ℕ) : Type where
  R0 : Sr2lnkrtTuAsTP14Res W S Zb Ds lim P' d pB PB D B0 E z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR numJ nP
    (sr2lnkrtTuAsTP13Ex0 N nE EDG CLS (nTg / nF) nP pO) tau Q0 hb (sr2lnkrtTuAsWP1cMfrDef μ Scr Dpv)
    (sr2lnkrtTuAsWP8Mb (sr2lnkrtTuAsWP1cMfrDef μ Scr Dpv) PB D B0 E (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR) z)
    (sr2lnkrtTuAsWP8Mt (sr2lnkrtTuAsWP1cMfrDef μ Scr Dpv) PB D B0 E doneIB) Tfr Tb
  R1 : Sr2lnkrtTuAsTP14Res W S Zb Ds lim P' d pB PB D B0 E z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR numJ nP
    (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z)) tau Q0 hb (sr2lnkrtTuAsWP1cMfrDef μ Scr Dpv)
    (sr2lnkrtTuAsWP8Mb (sr2lnkrtTuAsWP1cMfrDef μ Scr Dpv) PB D B0 E (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR) z)
    (sr2lnkrtTuAsWP8Mt (sr2lnkrtTuAsWP1cMfrDef μ Scr Dpv) PB D B0 E doneIB) Tfr Tb
  s : Sr2lnkrtTuChAStg
  hS : Sr2lnkrtTuChAStuff lim P' d PB D B0 E μ s doneIB
  hd0 : ∀ t ∈ done0, t = sr2lnkrtTuChACTab s ∨ t ∈ doneIB
  hcell : ∃ i < s.n, s.A + i = u.ibA + u.nT ∧ (s.val i : ℤ) = u.FiIB
  hT : s.T ≤ Tib
  hsA : s.A = q.ibA
  hsn : s.n = nT + 1
  hsH : s.H = B0
  hsv : s.hv = [q.ibA, CRa, q.nlA]
  hsp : s.p = pIB
  eEO : μ (q.EO + q.numR) = q.psEIc
  xEO : sr2lnkrtTuXzO PB D (q.EO + q.numR)
  yEO : q.EO + q.numR < B0 ∨ E ≤ q.EO + q.numR
  eLO : μ (q.LO + q.numRJ) = q.lvN
  xLO : sr2lnkrtTuXzO PB D (q.LO + q.numRJ)
  yLO : q.LO + q.numRJ < B0 ∨ E ≤ q.LO + q.numRJ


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
# ASM-R1: chain-B record `R1 : Sr2lnkrtTuAsTP14Res` of bucket S2 (`ModSr2LayNestedKindRamTuAsASMR1a`)

Prefix `sr2lnkrtTuAsASMR1`. Agent R1, 2026-12-24. Imports `ASMS2a` (uses `_mtIn`) and `TP14j`.

## Derived (no field): `hd4` (hyp `hd`), `hlim hword` (hyps `hS hW`), `hh hzW hzN hzJ hnbE hnbOE` (hyps of the builder, `rfl` at
`h := LayHv ..`, `totW := z.totW`, `nb := h.nI*totW+h.nI`, `nbO := totJ+1`), `hSL` (hyp `SL = numJ/nP+1`, `sr2lvgSL` is that by `rfl`), `hSL1 hAO1` (hyps `SL = numJ/nP+1`, `AO = 2`),
`hoffW hoffJ hMK` and `N'` (from `fr.hW fr.hJ fr.hMK fr.N` via `ht hKc` rewriting; `b` has the `fr` record at the same `μ1`), `hpost` (`Mb`), `mbIn`, `mtIn` (`ASMS2_mtIn` from the new fields `Tf hsub hf`).
Run data are PARAMETERS of `Sr2lnkrtTuAsASMR1Res`: `S0 L hk hL nc om η hnc hη N es numI w inst h totW totN totJ nb nbO` (from the run binders; `h := LayHv ..`).

## RESIDUAL FIELDS BY PRODUCER (the fields of `Sr2lnkrtTuAsASMR1Res`; none known FALSE)
Front record `fr μ1 (hm : Mfr μ1)` (33 fields), at `ex := TP13ExB ..`:
* word/space (bucket P: `ASMPb`/`ASMPa`, WP4d `_word/_atoms/_layout`): `hex hnE C` (`Λ ks dg Dm` data), `N : FNum` (SZ9 atoms, `WP5b_atoms`).
* Z/WP6c time: `hT : TLT .. ≤ Tfr`.
* E choice (B11): `hE : E = ChAE B0 z`.
* program/placement (WP1d_program, WP1_place; bucket P/T3): `sp nl hnl hlib Bb hP hDs hfxbd` (the front helper list `TP14H` at `hb`).
* loader cells (WP2 post / bucket L): `hhas hed` (edge tags cells at `μ1`, via `Mfr` agreement with `μ`).
* instance/decoder (bucket T2 `Dd`): `hW hN hJ` (= `XpV Q.cr/cn/cj 1 nT = z.totW/totN/totJ`), `hnW hMK` (z ties `hz*`, TP17 rfl ties).
* stage records (TF*/TQ*/GX*/GL*/EN*/ChB* chain stage lemmas; `TP14Stg`): `R0 R1 h15 h16 h17 h18 h19 hprov`.
Back record `b μ1 μ2 (hm) (hp : Post μ1 μ2)` (~100 fields):
* instance data (run/bucket L): `hN` (`PK.hN0`), `hdom` (`Sr2lcPre`), `π F lst φ` (`φ`: the run `φ`; `F lst`: `sr2lnkraFam` frame/edges, bucket T2), `nE nI hz hnF FTl OTl hFTn hOTn hFTg hOTg`.
* decoder (bucket T2 `Dd` / canonical `Q0` with `hQx..hQmk hcrL hcjL hcnL`: rfl once `Q0` is the canonical `TLFDat` built from `lst π F φ`), `hmkTq`.
* ties (B1: `hz*`, WP1c rfl ties): `hPV hAO hnInv hZb ht hKc`.
* word/space (bucket P): `hsp hsw hexS hLS hLK hPV1 hnP`, `C dg`, `B A` (BNum / B4At: `WP4d_atoms`, `sr2lnkrtTuAsB4_at_pow`), `lamx T1 hLamT hT1Z`.
* program (WP1d_program; NU9 P bucket; depth `hDR hDV hDZ hDJ1 hDJ2 hDO <= D` from WP4): `pR fpR qR pV fpV qV pZ fpZ qZ pJ q1 q2 pO fpO qO iDiv iPow iLog hpR hfpR hqR hpV hfpV hqV hdiv hpow hlog hpZ hfpZ hqZ hpJ hq1 hq2 hpO hfpO hqO hbody`.
* memory (loader `Mfr`, `μ1` = actual memory off `[Scr, Scr+Dpv)`): `hpool0` (POOL cells), `hLμ` (`μ2 (ex 37 + i) = lamx i`: Lam cells, front stage output).
* time (Z/WP6c, TT1b `sr2lnkrtTuAsTT_rcl/_vof/_jof` + TQ3a/d): `hT : chain-B time <= Tb` (RCL+VOF+INV0+INV+JOF; TT1b gives `<= (Z+1)*Q` per part).
* `mtIn` supply: `Tf` (front tables, `NU1Tabs` via `sr2lnkrtTuAsNU1_holds`), `hsub : doneIB ⊆ Tf ++ B4Tabs`, `hf : ChBPost -> ChACHolds μ3 Tf`.
Builder hypotheses (not fields; all concrete in S2): `hd : d+4 < lim.depth`, `hS : lim.space = S`, `hW : lim.word = W`, `hSLe`, `hAOe`, and the `hh hzW hzN hzJ hnbE hnbOE` ties.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

namespace APSPResearch.Modular.SharedRows

open Light

/-- The chain-A postcondition with the TP14 data (`Q`, `qf`) at start `μ1` and end `μ2`. -/
def sr2lnkrtTuAsASMR1Post (PB D B0 E : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (μ1 μ2 : ℕ → ℤ) : Prop :=
  ∃ qf : ℕ → ℕ, (∀ τ < z.nT, qf τ < z.nE ∧ tau (qf τ) = τ) ∧ (∀ τ, z.nT ≤ τ → qf τ = 0) ∧ (∀ τ < z.nT, (qf τ : ℤ) = sr2lnkrtTuAsASMCQf0 tau z.nE τ) ∧
        Sr2lnkrtTuChAPost PB D B0 E μ1 μ2 h z
          (sr2lnkrtTuXpV Q.cr fun _ => 1) (sr2lnkrtTuXpV Q.cn fun _ => 1) (sr2lnkrtTuXpV Q.cj fun _ => 1)
          qf (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) (Q.k1 qf) (Q.mkT qf) (Q.mkX qf)
          (fun τ ρ β k => Q.wV qf τ ρ (3 * β + k)) (fun τ ρ β k => Q.nV qf τ ρ (3 * β + k))
          Q.cr Q.cn Q.cj ∧ (∀ c ≤ z.nT, μ2 (sr2lnkrtTuChAID B0 z + c) = (c : ℤ)) ∧
        Sr2lnkrtTuChACHolds μ2 (sr2lnkrtTuChAFinTabs B0 z (Q.dweV qf) (Q.wV qf) (Q.nV qf) qf (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) (Q.k1 qf) Q.cr Q.cn Q.cj (Q.mkT qf) (Q.mkX qf))

/-- **`Mb`, Q-specific form** (replaces `WP8Mb`, whose data is existential and cannot be matched to `Q`). -/
def sr2lnkrtTuAsASMR1Mb (Mfr : (ℕ → ℤ) → Prop) (PB D B0 E : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (μ2 : ℕ → ℤ) : Prop :=
  ∃ μ1, Mfr μ1 ∧ sr2lnkrtTuAsASMR1Post PB D B0 E z h tau Q μ1 μ2

/-- Front residuals (`TP14FrRes` minus `hlim hword`, which are `rfl`/hypotheses of the builder). -/
structure Sr2lnkrtTuAsASMR1FrRes (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ0 : ℕ → ℤ) (Tfr : ℕ) : Type where
  hex : ∀ i < 64, ((ex i : ℕ) : ℤ) ≤ W
  N : Sr2lnkrtTuFNum W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds
  hE : E = sr2lnkrtTuChAE B0 z
  hhas : ∀ τ < z.nT, ∃ i < z.nE, tau i = τ
  sp : Sr2lnkrtTuAsHSpec
  nl : ℕ
  hnl : nl = sp.nl
  hlib : Sr2lnkrtTuAsHLib P nl
  Bb : Stmt
  hP : ∀ j < (sr2lnkrtTuAsTP14H sp hb (sr2lnkrtTuAsTP14FBody PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q) Bb).length, P[hb + j]? = (sr2lnkrtTuAsTP14H sp hb (sr2lnkrtTuAsTP14FBody PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q) Bb)[j]?
  hnE : z.nE ≤ lim.space
  hed : ∀ i < z.nE, (EDGE + 1 + 5 * i + 4 < B0 ∨ E ≤ EDGE + 1 + 5 * i + 4) ∧
      EDGE + 1 + 5 * i + 4 < PB ∧ μ0 (EDGE + 1 + 5 * i + 4) = (tau i : ℤ) ∧ tau i < z.nT
  hW : sr2lnkrtTuXpV Q.cr (fun _ => 1) z.nT = z.totW
  hN : sr2lnkrtTuXpV Q.cn (fun _ => 1) z.nT = z.totN
  hJ : sr2lnkrtTuXpV Q.cj (fun _ => 1) z.nT = z.totJ
  hnW : z.nW = 3 * nB
  hMK : z.nMK = nF * z.nI
  Λ : Sr2lnkrexrL
  ks : ℕ → ℕ
  dg : ℕ → ℕ
  Dm : ℕ
  C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ks dg Dm
  hDs : ∀ (i : ℕ) (hi : i < 19) {hl : ℕ} {e : Sr2lnkrexE},
      (sr2lnkrtTuAsHFrontShs sp.fx)[i]'(by rw [sr2lnkrtTuAsHFrontShs_len]; exact hi) = .s3 hl e → e ∈ Ds
  hfxbd : sp.fx.bd = sr2lnkrtTuPtDE sr2lnkrtTuSlDWE sr2lnkrtTuSlnW (3 + sr2lnkrtTuLayK)
  R0 : Sr2lnkrtTuAsTP14Stg lim S Zb PB D B0 (sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z)) μ0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks
  R1 : Sr2lnkrtTuAsTP14Stg lim S Zb PB D B0 E μ0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks
  h15 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsDwe B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 14) (Q.dweV qf) Q.tDw) (sr2lnkrtTuAsTLFIPre B0 z Q qf 15)
  h16 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsWb B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 15) Q.cr (Q.wV qf) Q.nbW Q.tWb) (sr2lnkrtTuAsTLFIPre B0 z Q qf 16)
  h17 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsNb B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 16) Q.cn (Q.nV qf) Q.nbN Q.tNb) (sr2lnkrtTuAsTLFIPre B0 z Q qf 17)
  h18 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsMkx B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 17) (Q.mkX qf) Q.tMkx) (sr2lnkrtTuAsTLFIPre B0 z Q qf 18)
  h19 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsMkt B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 18) (Q.mkT qf) Q.tMkt) (sr2lnkrtTuAsTLFIPre B0 z Q qf 19)
  hprov : ∀ (qf0 : ℕ → ℕ) (args : List ℤ), Sr2lnkrtTuAsTP12FrOk PB B0 EDGE (sr2lnkrtTuAsTP10z0 z) (sr2lnkrtTuAsTLFL B0 (sr2lnkrtTuAsTP10z0 z) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf0) args →
    ∀ qf, ∀ i < 515, sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q + i ∉
        (sr2lnkrtTuAsTP11fl (sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)).map Prod.fst →
      frame args (sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q + i) =
        (sr2lnkrtTuAsTP11Flat PB (List.drop 14 (sr2lnkrtTuAsTLFL B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf))).getD i 0
  hT : ((sr2lake3sStArgs (sr2lnkrtTuLayREP B0 z) z.nE B0 PB [EDGE]).length + 2 + sr2lnkrtTuQrT z.nE +
        sr2lnkrtTuAsTLT PB (sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTP11fl (sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)) +
          sr2lnkrtTuAsTLT PB 2 (sr2lnkrtTuAsTP14Lp2 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)) (sr2lnkrtTuAsTP14Lp1 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)) ≤ Tfr

/-- Back-end residuals (`TP14BRes` with the run data as parameters, minus the derivable fields; `mtIn` replaced by `Tf/hsub/hf`). -/
structure Sr2lnkrtTuAsASMR1BRes (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (Tb : ℕ) (μ1 μ2 : ℕ → ℤ) (S0 : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ) (hnc : 0 < nc) (hη : 0 ≤ η) (numI : ℕ) (w : ℕ) (inst : SrListInst numR numI numJ w) (h : Sr2lnkrtTuHv) (totW : ℕ) (totN : ℕ) (totJ : ℕ) (nb : ℕ) (nbO : ℕ) (doneIB : List Sr2lnkrtTuChATab) : Type where
  hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N
  hdom : S0.dom (es.map (srExchRate N))
  π : Fin numJ → Fin nPv
  F : Sr2lcFrame numR numJ nPv
  lst : List (Sr2lcEdge numR numJ nPv)
  φ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es) →
      Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es)
  pR : ℕ
  fpR : ℕ
  qR : ℕ
  pV : ℕ
  fpV : ℕ
  qV : ℕ
  pZ : ℕ
  fpZ : ℕ
  qZ : ℕ
  pJ : ℕ
  q1 : ℕ
  q2 : ℕ
  pO : ℕ
  fpO : ℕ
  qO : ℕ
  iDiv : ℕ
  iPow : ℕ
  iLog : ℕ
  nE : ℕ
  nI : ℕ
  hz : z = (sr2lnkrtTuAsPSz (sr2lnktLab (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F 0 (L.np - 1) nP) Q.cn nE nB nI nF numJ nP nPv ((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es)))
  hPV : PV = (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es)
  hAO : AO = sr2lnktAO (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) nPv
  dg : ℕ → ℕ
  C : Sr2lnkrtTuCtx (sr2lnkrtTuAsASMΛt L) lim.word lim.space PB D B0 E μ1 h (sr2lnkreΓ hk hL nc om η N es).ks dg (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es))
  hsp : PB + D ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hcrL : Q.cr = ((sr2lnktLab (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F 0 (L.np - 1) nP)).cR
  hcjL : Q.cj = ((sr2lnktLab (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F 0 (L.np - 1) nP)).cJ
  hcnL : ∀ τ < h.nT, Q.cn τ = 2 ^ (sr2lnktNS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card
  hnF : nF = (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es)
  FTl : List ℕ
  OTl : List ℕ
  hFTn : FTl.length = L.nb
  hOTn : OTl.length = L.nb
  hFTg : ∀ g < L.nb, FTl.getD g 0 = (sr2lnkreΓ hk hL nc om η N es).fT g
  hOTg : ∀ g < L.nb, OTl.getD g 0 = (sr2lnkreΓ hk hL nc om η N es).oT g
  B : Sr2lnkrtTuBNum W S Zb (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc) h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) FTl OTl totW totN totJ numJ nP nPv
  A : Sr2lnkrtTuAsB4At (N ^ sr2lnkrtTuAsTSK L nc om η) (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc) h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) FTl OTl totW totN totJ numJ nP nPv
  hZb : Zb = 4 * (N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3
  hPV1 : 1 ≤ h.PV
  lamx : ℕ → ℕ
  T1 : ℕ
  hLamT : ∀ i, lamx i ≤ T1
  hT1Z : T1 ≤ Zb
  hexS : ∀ i < 64, ex i ≤ S
  hLS : ex 37 + h.nTg ≤ lim.space
  hLK : Sr2lnkrtTuKeep PB D (sr2lnkrtTuLayRCL B0 z) (h.nI * sr2lnkrtTuXpV Q.cr (fun _ => 1) h.nT) B0 sr2lnkrtTuLayK (ex 37) h.nTg
  hQx : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Q.xv qf = sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf
  hQk : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Q.κv qf = sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf
  hQb : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Q.bv qf = sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf
  hQl : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Q.lv qf = sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf
  hQ1 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Q.k1 qf = sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf
  hQw : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → ∀ τ < h.nT, ∀ ρ < (sr2lnkrtTuXpV Q.cr fun _ => 1) (τ + 1) - (sr2lnkrtTuXpV Q.cr fun _ => 1) τ, ∀ β < h.nB, ∀ k < 3,
      Q.wV qf τ ρ (3 * β + k) = sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ)) τ ρ (3 * β + k)
  hQn : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → ∀ τ < h.nT, ∀ ρ < (sr2lnkrtTuXpV Q.cn fun _ => 1) (τ + 1) - (sr2lnkrtTuXpV Q.cn fun _ => 1) τ, ∀ β < h.nB, ∀ k < 3,
      Q.nV qf τ ρ (3 * β + k) = sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ)) τ ρ (3 * β + k)
  hQmk : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → ∀ κ g, Q.mkX qf κ g = (sr2lnkreZ hk hL nc om η N es).tagIx (sr2lnksT L nc η N es) (sr2lnktMk (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) κ g)
  hmkTq : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → ∀ i < h.nF * h.nI, sr2lnkrtTuChB8Fl h.nI (Q.mkT qf) i ≤ T1
  hpR : P[pR]? = some (sr2lake3sStBody fpR (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI).length)
  hfpR : P[fpR]? = some (sr2lake3FillBody qR)
  hqR : P[qR]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsGLRclE (sr2lnkrtTuAsENB9Row (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc))))))
  hpV : P[pV]? = some (sr2lake3sStBody fpV (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI).length)
  hfpV : P[fpV]? = some (sr2lake3FillBody qV)
  hqV : P[qV]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuChBVofE (sr2lnkrtTuAsENB9Row (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc))))))
  hdiv : P[iDiv]? = some srDivNatBody
  hpow : P[iPow]? = some paPow2Body
  hlog : P[iLog]? = some srLog2Body
  hDR : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsGLRclE (sr2lnkrtTuAsENB9Row (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc))))) ≤ D
  hDV : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuChBVofE (sr2lnkrtTuAsENB9Row (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc))))) ≤ D
  hnInv : z.nInv = (numJ / nP + 1) * nPv
  hpZ : P[pZ]? = some (sr2lake3sStBody fpZ 4)
  hfpZ : P[fpZ]? = some (sr2lake3FillBody qZ)
  hqZ : P[qZ]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (.c 0))
  hDZ : 3 + sr2lnkrexDep (.c 0) ≤ D
  hpJ : P[pJ]? = some (sr2lnkrtTuSvBody q1 q2)
  hq1 : P[q1]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuJiAdE)
  hq2 : P[q2]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuJiValE)
  hDJ1 : 3 + sr2lnkrexDep sr2lnkrtTuJiAdE ≤ D
  hDJ2 : 3 + sr2lnkrexDep sr2lnkrtTuJiValE ≤ D
  hnP : 1 ≤ nP
  hpool0 : ∀ j < numJ, μ1 (POOL + j) = (sr2lnkrtTuJiPv π j : ℤ) ∧ POOL + j < PB ∧
      (POOL + j < B0 ∨ E ≤ POOL + j)
  hpO : P[pO]? = some (sr2lake3sStBody fpO (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) (sr2lnkrtTuLayOJ B0 z) h.nT 1).length)
  hfpO : P[fpO]? = some (sr2lake3FillBody qO)
  hqO : P[qO]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsTPChBJofE (sr2lnkrtTuAsENDpIE (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrtTuAsASMΛt L) FTl OTl sr2lnkrtTuLayK sr2lnkrtTuSlFR sr2lnkrtTuSlnT
          sr2lnkrtTuSlnF sr2lnkrtTuSlnB sr2lnkrtTuSlNB sr2lnkrtTuSlNO sr2lnkrtTuSlnW sr2lnkrtTuSlPA sr2lnkrtTuSlSL
          sr2lnkrtTuSlAO)))))
  hDO : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsTPChBJofE (sr2lnkrtTuAsENDpIE (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrtTuAsASMΛt L) FTl OTl sr2lnkrtTuLayK sr2lnkrtTuSlFR sr2lnkrtTuSlnT
          sr2lnkrtTuSlnF sr2lnkrtTuSlnB sr2lnkrtTuSlNB sr2lnkrtTuSlNO sr2lnkrtTuSlnW sr2lnkrtTuSlPA sr2lnkrtTuSlSL
          sr2lnkrtTuSlAO)))) ≤ D
  hbody : P[pB]? = some (sr2lnkrtTuAsTP14BBody pR pV pZ pJ pO)
  ht : sr2lnksT L nc η N es = t
  hKc : (sr2lnkreΓ hk hL nc om η N es).Kc = Kc
  hLμ : ∀ i < h.nTg, μ2 (ex 37 + i) = (lamx i : ℤ)
  hT : ((sr2lake3sStArgs (sr2lnkrtTuLayRCL B0 z) (h.nI * (sr2lnkrtTuXpV Q.cr fun _ => 1) h.nT) B0 PB (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI)).length + 2 +
        sr2lnkrtTuAsENGTR (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreTbR L nc) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) nb Zb (sr2lnkrtTuXpV Q.cr fun _ => 1) +
      ((sr2lake3sStArgs (sr2lnkrtTuLayVOF B0 z) (h.nI * (sr2lnkrtTuXpV Q.cr fun _ => 1) h.nT) B0 PB (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI)).length + 2 +
        sr2lnkrtTuAsENBFrTV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreTbR L nc) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) nb Zb (sr2lnkrtTuXpV Q.cr fun _ => 1) +
      ((sr2lake3sStArgs (sr2lnkrtTuLayINV B0 z) ((numJ / nP + 1) * nPv) B0 PB [POOL, numJ, nP, nPv]).length + 2 +
        sr2lnkrtTuChBInvZT ((numJ / nP + 1) * nPv) +
      (([(sr2lnkrtTuLayINV B0 z : ℤ), (numJ : ℤ), (B0 : ℤ), (PB : ℤ)] : List ℤ).length + 2 +
        sr2lnkrtTuXsT numJ (sr2lnkrtTuJiAdT numJ nP) +
      ((sr2lake3sStArgs (sr2lnkrtTuLayJOF B0 z) (1 * (sr2lnkrtTuXpV Q.cj fun _ => 1) h.nT) B0 PB (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) (sr2lnkrtTuLayOJ B0 z) h.nT 1)).length
        + 2 + sr2lnkrtTuAsENBFrTO (sr2lnkrtTuAsASMΛt L) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) FTl OTl h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreTbR L nc) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) nbO Zb (sr2lnkrtTuXpV Q.cj fun _ => 1) + 2))))) ≤ Tb
  Tf : List Sr2lnkrtTuChATab
  hsub : ∀ qf : ℕ → ℕ, ∀ t ∈ doneIB, t ∈ Tf ∨ t ∈ sr2lnkrtTuAsASMS2B4Tabs B0 z h (sr2lnkrtTuXpV Q.cr fun _ => 1) (sr2lnkrtTuXpV Q.cj fun _ => 1) (sr2lnkrtTuAsGL4RclV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks dg (Q.mkT qf) (Q.mkX qf) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card) (sr2lnkrtTuXpV Q.cr fun _ => 1) lamx) (sr2lnkrtTuChBFrVofV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks dg (Q.mkX qf) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card) (sr2lnkrtTuXpV Q.cr fun _ => 1)) (sr2lnkrtTuChBFrInv π nP) (sr2lnkrtTuChBFrJofV (sr2lnkrtTuChBFrInv π nP) (sr2lnkrtTuAsASMΛt L) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) FTl OTl h (sr2lnkreΓ hk hL nc om η N es).ks dg (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)))
  hf : ∀ (μ3 : ℕ → ℤ), (∃ qf : ℕ → ℕ, (∀ τ < z.nT, qf τ < z.nE ∧ tau (qf τ) = τ) ∧ (∀ τ, z.nT ≤ τ → qf τ = 0) ∧ Sr2lnkrtTuChBPost PB D B0 E μ1 μ3 h z (sr2lnkrtTuXpV Q.cr fun _ => 1) (sr2lnkrtTuXpV Q.cn fun _ => 1) (sr2lnkrtTuXpV Q.cj fun _ => 1) qf (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (Q.mkT qf) (Q.mkX qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) (fun τ ρ β k => sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) Q.cr Q.cn Q.cj
        (sr2lnkrtTuAsGL4RclV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks dg (Q.mkT qf) (Q.mkX qf) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card) (sr2lnkrtTuXpV Q.cr fun _ => 1) lamx)
        (sr2lnkrtTuChBFrVofV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks dg (Q.mkX qf) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card) (sr2lnkrtTuXpV Q.cr fun _ => 1))
        (sr2lnkrtTuChBFrInv π nP)
        (sr2lnkrtTuChBFrJofV (sr2lnkrtTuChBFrInv π nP) (sr2lnkrtTuAsASMΛt L) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) FTl OTl h (sr2lnkreΓ hk hL nc om η N es).ks dg (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k))) ∧ sr2lnkrtTuAsASMCFr PB B0 z μ2 μ3 ∧ (∀ τ < h.nT, μ2 (h.REP + τ) = (qf τ : ℤ))) → Sr2lnkrtTuChACHolds μ3 Tf

/-- **The residual structure of R1** (chain-B record of S2). -/
structure Sr2lnkrtTuAsASMR1Res (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (Mfr : (ℕ → ℤ) → Prop) (Tfr Tb : ℕ) (S0 : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ) (hnc : 0 < nc) (hη : 0 ≤ η) (numI : ℕ) (w : ℕ) (inst : SrListInst numR numI numJ w) (h : Sr2lnkrtTuHv) (totW : ℕ) (totN : ℕ) (totJ : ℕ) (nb : ℕ) (nbO : ℕ) (doneIB : List Sr2lnkrtTuChATab) : Type where
  fr : ∀ μ1, Mfr μ1 → Sr2lnkrtTuAsASMR1FrRes W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb μ1 Tfr
  b : ∀ μ1 μ2, Mfr μ1 → sr2lnkrtTuAsASMR1Post PB D B0 E z h tau Q μ1 μ2 → Sr2lnkrtTuAsASMR1BRes W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb Tb μ1 μ2 S0 L hk hL nc om η N es hnc hη numI w inst h totW totN totJ nb nbO doneIB

/-- **R1**: the chain-B `TP14Res` (with the Q-specific `Mb`, `Mt := WP8Mt`) from the residual structure. -/
def sr2lnkrtTuAsASMR1_R1 {W : ℤ} {S : ℕ} {Zb : ℕ} {Ds : List Sr2lnkrexE} {lim : Limits} {P : Program} {d : ℕ} {pB : ℕ} {PB : ℕ} {D : ℕ} {B0 : ℕ} {E : ℕ} {z : Sr2lnkrtTuSz} {P0 : ℕ} {t : ℕ} {Kc : ℕ} {FR : ℕ} {nF : ℕ} {nB : ℕ} {PV : ℕ} {PA : ℕ} {SL : ℕ} {AO : ℕ} {nPv : ℕ} {EDGE : ℕ} {POOL : ℕ} {numR : ℕ} {numJ : ℕ} {nP : ℕ} {ex : ℕ → ℕ} {tau : ℕ → ℕ} {Q : Sr2lnkrtTuAsTLFDat} {hb : ℕ} {Mfr : (ℕ → ℤ) → Prop} {Tfr Tb : ℕ}  {S0 : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested} {hL : Sr2LaySpecOK S0 L} {nc : ℕ} {om : Sr2lnkxOm L nc} {η : ℚ} {N : ℕ} {es : List ℕ} {hnc : 0 < nc} {hη : 0 ≤ η} {numI : ℕ} {w : ℕ} {inst : SrListInst numR numI numJ w} {h : Sr2lnkrtTuHv} {totW : ℕ} {totN : ℕ} {totJ : ℕ} {nb : ℕ} {nbO : ℕ} {doneIB : List Sr2lnkrtTuChATab}
    (hd : d + 4 < lim.depth) (hS : lim.space = S) (hW : lim.word = W) (hSLe : SL = numJ / nP + 1) (hAOe : AO = 2) (hh : h = (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR)) (hzW : z.totW = totW) (hzN : z.totN = totN) (hzJ : z.totJ = totJ) (hnbE : nb = h.nI * totW + h.nI) (hnbOE : nbO = totJ + 1)
    (RS : Sr2lnkrtTuAsASMR1Res W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb Mfr Tfr Tb S0 L hk hL nc om η N es hnc hη numI w inst h totW totN totJ nb nbO doneIB) :
    Sr2lnkrtTuAsASMCRes W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb Mfr
      (sr2lnkrtTuAsASMR1Mb Mfr PB D B0 E z (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) tau Q) (sr2lnkrtTuAsWP8Mt Mfr PB D B0 E doneIB) Tfr Tb where
  hd4 := hd
  fr := fun μ1 hm => by
    have f := RS.fr μ1 hm
    exact { hex := f.hex, N := f.N, hlim := hS, hword := hW, hE := f.hE, hhas := f.hhas, sp := f.sp, nl := f.nl, hnl := f.hnl, hlib := f.hlib, Bb := f.Bb, hP := f.hP, hnE := f.hnE, hed := f.hed, hW := f.hW, hN := f.hN, hJ := f.hJ, hnW := f.hnW, hMK := f.hMK, Λ := f.Λ, ks := f.ks, dg := f.dg, Dm := f.Dm, C := f.C, hDs := f.hDs, hfxbd := f.hfxbd, R0 := f.R0, R1 := f.R1, h15 := f.h15, h16 := f.h16, h17 := f.h17, h18 := f.h18, h19 := f.h19, hprov := f.hprov, hT := f.hT }
  mbIn := fun μ1 μ2 hm hp => ⟨μ1, hm, hp⟩
  b := fun μ2 ⟨μ1, hm, hp⟩ => by
    have hp' : sr2lnkrtTuAsASMR1Post PB D B0 E z h tau Q μ1 μ2 := by rw [hh]; exact hp
    have b := RS.b μ1 μ2 hm hp'
    exact ⟨μ1, hm, ⟨{ S0 := S0, L := L, hk := hk, hL := hL, nc := nc, om := om, η := η, N := N, es := es, hnc := hnc, hη := hη, hN := b.hN, hdom := b.hdom, numI := numI, w := w, inst := inst, π := b.π, F := b.F, lst := b.lst, φ := b.φ, pR := b.pR, fpR := b.fpR, qR := b.qR, pV := b.pV, fpV := b.fpV, qV := b.qV, pZ := b.pZ, fpZ := b.fpZ, qZ := b.qZ, pJ := b.pJ, q1 := b.q1, q2 := b.q2, pO := b.pO, fpO := b.fpO, qO := b.qO, iDiv := b.iDiv, iPow := b.iPow, iLog := b.iLog, h := h, nE := b.nE, nI := b.nI, hz := b.hz, hPV := b.hPV, hSL := hSLe, hAO := b.hAO, dg := b.dg, C := b.C, hsp := b.hsp, hsw := b.hsw, hcrL := b.hcrL, hcjL := b.hcjL, hcnL := b.hcnL, hnF := b.hnF, FTl := b.FTl, OTl := b.OTl, hFTn := b.hFTn, hOTn := b.hOTn, hFTg := b.hFTg, hOTg := b.hOTg, totW := totW, totN := totN, totJ := totJ, hlim := hS, hword := hW, hzW := hzW, hzN := hzN, hzJ := hzJ, nb := nb, nbO := nbO, hnbE := hnbE, hnbOE := hnbOE, B := b.B, A := b.A, hZb := b.hZb, N' := by rw [b.ht, b.hKc]; exact (RS.fr μ1 hm).N, hPV1 := b.hPV1, hSL1 := by rw [hh]; show 1 ≤ SL; rw [hSLe]; exact Nat.le_add_left 1 _, hAO1 := by rw [hh]; show 1 ≤ AO; rw [hAOe]; norm_num, lamx := b.lamx, T1 := b.T1, hLamT := b.hLamT, hT1Z := b.hT1Z, hexS := b.hexS, hLS := b.hLS, hLK := b.hLK, hMK := (RS.fr μ1 hm).hMK, hQx := b.hQx, hQk := b.hQk, hQb := b.hQb, hQl := b.hQl, hQ1 := b.hQ1, hQw := b.hQw, hQn := b.hQn, hQmk := b.hQmk, hmkTq := b.hmkTq, hpR := b.hpR, hfpR := b.hfpR, hqR := b.hqR, hpV := b.hpV, hfpV := b.hfpV, hqV := b.hqV, hdiv := b.hdiv, hpow := b.hpow, hlog := b.hlog, hDR := b.hDR, hDV := b.hDV, hnInv := b.hnInv, hpZ := b.hpZ, hfpZ := b.hfpZ, hqZ := b.hqZ, hDZ := b.hDZ, hpJ := b.hpJ, hq1 := b.hq1, hq2 := b.hq2, hDJ1 := b.hDJ1, hDJ2 := b.hDJ2, hnP := b.hnP, hpool0 := b.hpool0, hpO := b.hpO, hfpO := b.hfpO, hqO := b.hqO, hDO := b.hDO, hbody := b.hbody, hh := hh, ht := b.ht, hKc := b.hKc, hoffW := by rw [hh]; exact (RS.fr μ1 hm).hW, hoffJ := by rw [hh]; exact (RS.fr μ1 hm).hJ, hLμ := b.hLμ, hpost := (by obtain ⟨qf, a1, a2, -, a4, -⟩ := hp'; exact ⟨qf, a1, a2, a4⟩), hT := b.hT, mtIn := fun μ3 hP => hP.elim fun qf hq => sr2lnkrtTuAsASMS2_mtIn hm hq.2.2.1 (b.hsub qf) (b.hf μ3 hP) }⟩⟩

/-- The Q-specific `Mb` implies the existential `WP8Mb`. -/
theorem sr2lnkrtTuAsASMR1_Mb_to_WP8Mb {Mfr : (ℕ → ℤ) → Prop} {PB D B0 E : ℕ} {z : Sr2lnkrtTuSz} {h : Sr2lnkrtTuHv}
    {tau : ℕ → ℕ} {Q : Sr2lnkrtTuAsTLFDat} {μ2 : ℕ → ℤ} (hm : sr2lnkrtTuAsASMR1Mb Mfr PB D B0 E z h tau Q μ2) :
    sr2lnkrtTuAsWP8Mb Mfr PB D B0 E h z μ2 := by
  obtain ⟨μ1, hm1, qf, -, -, -, hp, -⟩ := hm
  exact sr2lnkrtTuAsWP8_Mb_of_post hm1 hp

/-- **`hMb` for the Q-specific `Mb`** (use in `Sr2lnkrtTuAsASMS2Out.hMb` in place of `WP8_hMb_lay`). -/
theorem sr2lnkrtTuAsASMR1_hMb {Mfr : (ℕ → ℤ) → Prop} {PB D B0 E : ℕ} (z : Sr2lnkrtTuSz)
    (P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) :
    ∀ μ2, sr2lnkrtTuAsASMR1Mb Mfr PB D B0 E z (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) tau Q μ2 →
      μ2 (sr2lnkrtTuLayOW B0 + z.nT) = z.totW ∧ μ2 (sr2lnkrtTuLayON B0 z + z.nT) = z.totN ∧
        μ2 (sr2lnkrtTuLayOJ B0 z + z.nT) = z.totJ :=
  fun _ hm => sr2lnkrtTuAsWP8_hMb_lay z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR _ (sr2lnkrtTuAsASMR1_Mb_to_WP8Mb hm)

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
# TP16e: `hvals` and the instantiation of the Ed contract (`ModSr2LayNestedKindRamTuAsTP16e`)

Prefix `sr2lnkrtTuAsTP16`. Agent TP16, 2026-12-24.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsTP16_hvals (c ne np bnd : ℕ) (hc : 17 + ne < c) (A : List ℤ) (hA : A.length = 14)
    (FR PH TUP : ℤ) (esL : List ℤ) (hes : esL.length = ne) (jL : ℤ) :
    (sr2lnkrtTuAsTP15LdJs c ne).map
      (sr2lnkrtTuAsTP16Tgt c ne np bnd (frame (A ++ [FR, PH, TUP] ++ esL ++ [jL]))) =
      A ++ [FR, jL - bnd - 1, jL - bnd] ++ esL ++ [jL] := by
  set args := A ++ [FR, PH, TUP] ++ esL ++ [jL] with hargs
  have hA' : ∀ i (h : i < 14), frame args i = A[i] := by
    intro i h
    simp only [frame, hargs, List.append_assoc]
    rw [List.getD_append _ _ _ _ (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < A.length)]
  have hF : frame args 14 = FR := by
    simp only [frame, hargs, List.append_assoc]
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp [hA]
  have hargs' : args = (A ++ [FR, PH, TUP]) ++ (esL ++ [jL]) := by simp [hargs]
  have hpre : (A ++ [FR, PH, TUP]).length = 17 := by simp [hA]
  have hsh : ∀ i, frame args (17 + i) = (esL ++ [jL]).getD i 0 := by
    intro i
    simp only [frame]
    rw [hargs', List.getD_append_right _ _ _ _ (by omega), hpre]
    congr 1; omega
  have hE : ∀ i (h : i < ne), frame args (17 + i) = esL[i] := by
    intro i h
    rw [hsh, List.getD_append _ _ _ _ (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < esL.length)]
  have hJ : frame args (17 + ne) = jL := by
    rw [hsh, List.getD_append_right _ _ _ _ (by omega)]
    simp [hes]
  have hlt : ∀ x, x < c → sr2lnkrtTuAsTP16Tgt c ne np bnd (frame args) x = frame args x :=
    fun x hx => sr2lnkrtTuAsTP16Tgt_lt hx
  have k24 : sr2lnkrtTuAsTP16Tgt c ne np bnd (frame args) (c + 24) = frame args 0 := by
    unfold sr2lnkrtTuAsTP16Tgt; rw [if_pos rfl]
  have k20 : sr2lnkrtTuAsTP16Tgt c ne np bnd (frame args) (c + 20) = jL - bnd - 1 := by
    unfold sr2lnkrtTuAsTP16Tgt
    repeat rw [if_neg (by omega)]
    rw [if_pos rfl, hJ]
  have k19 : sr2lnkrtTuAsTP16Tgt c ne np bnd (frame args) (c + 19) = jL - bnd := by
    unfold sr2lnkrtTuAsTP16Tgt
    repeat rw [if_neg (by omega)]
    rw [if_pos rfl, hJ]
  simp only [sr2lnkrtTuAsTP15LdJs, List.map_append, List.map_cons, List.map_nil, k24, k20, k19,
    hlt (17 + ne) hc, hJ, hF, hlt 14 (by omega)]
  have h1 : (List.range' 1 13).map (sr2lnkrtTuAsTP16Tgt c ne np bnd (frame args)) =
      (List.range' 1 13).map (frame args) :=
    List.map_congr_left fun x hx => hlt x (by simp [List.mem_range'] at hx; omega)
  have h2 : (List.range' 17 ne).map (sr2lnkrtTuAsTP16Tgt c ne np bnd (frame args)) = esL := by
    rw [List.map_congr_left (g := frame args) fun x hx => hlt x (by simp [List.mem_range'] at hx; omega)]
    apply List.ext_getElem (by simp [hes])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range']
    rw [Nat.one_mul]
    exact hE i (by simpa using h1)
  rw [h1, h2]
  have h3 : A = frame args 0 :: (List.range' 1 13).map (frame args) := by
    apply List.ext_getElem (by simp [hA])
    intro i h1 h2
    rcases i with _ | i
    · simp; exact (hA' 0 (by omega)).symm
    · simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_range']
      rw [← hA' (i + 1) (by omega)]; congr 1; omega
  conv_rhs => rw [h3]
  simp


/-- The Tu bound dominates the Ed bound by one cell when `c ≥ cE + 1`, `d ≥ dE`. -/
theorem sr2lnkrtTuAsTP16_bnd_ge (cE dE c d : ℕ) (ps : List ℕ) (hc : cE + 1 ≤ c) (hd : dE ≤ d) :
    sr2lkrwBnd cE dE ps + 1 ≤ sr2lkrwBnd c d ps := by
  unfold sr2lkrwBnd
  have hS : 1 ≤ sr2lkrwSum ps := by unfold sr2lkrwSum; omega
  have h1 : sr2lkrwSum ps ^ dE ≤ sr2lkrwSum ps ^ d := Nat.pow_le_pow_right hS hd
  have h2 : 1 ≤ sr2lkrwSum ps ^ dE := Nat.one_le_pow _ _ hS
  calc cE * sr2lkrwSum ps ^ dE + 1 ≤ cE * sr2lkrwSum ps ^ dE + sr2lkrwSum ps ^ dE := by omega
    _ = (cE + 1) * sr2lkrwSum ps ^ dE := by ring
    _ ≤ c * sr2lkrwSum ps ^ d := Nat.mul_le_mul hc h1

/-- `Sr2lcPre` at a larger base. -/
theorem sr2lnkrtTuAsTP16_pre_mono {numR numI numJ w nP : ℕ} {S : Sr2NodeSpec} {η : ℚ} {N : ℕ} {es : List ℕ}
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} {csr : SrListCsr inst μ} {lim : Limits}
    {π : Fin numJ → Fin nP} {POOL SLOTS B B' : ℕ} (h : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS B)
    (hB : B ≤ B') : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS B' where
  dom := h.dom
  size := h.size
  ord := h.ord
  pool := h.pool
  room := ⟨fun a ha => lt_of_lt_of_le (h.room.below a ha) hB, h.room.sentinel, h.room.lrange⟩
  pool_below := le_trans h.pool_below hB


/-- **The Ed call from the Tu hypotheses.** `hEdC` is `Sr2lnkraEdC` at the Ed package constants `(cE, dE)`; the Tu call has base
`TUP`, bound `bndT = sr2lkrwBnd c d Ps` with `bndE + 1 ≤ bndT` (`c ≥ cE + 1`, `d ≥ dE`, `sr2lnkrtTuAsTP16_bnd_ge`).
`hneed`: the Tu `need` dominates the Ed `need` at the address `jL + np`:
`(need_tu Ps).Ok lim (TUP + bndT + np) dp → (need_ed Ps).Ok lim (TUP + bndT + np) dp`. -/
theorem sr2lnkrtTuAsTP16_hEd_of {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested} {hL : Sr2LaySpecOK S L}
    {nc : ℕ} {om : Sr2lnkxOm L nc} {η : ℚ} {Q : Program} {iE np cE dE c d : ℕ} {parOf : ℕ → List ℕ → List ℤ}
    {needE needT : List ℕ → Need} {Ted : ℕ → List ℕ → ℕ} {N0E : ℕ}
    (hEdC : Sr2lnkraEdC S L hk hL nc om η Q iE np cE dE parOf needE Ted N0E)
    (hc : cE + 1 ≤ c) (hd : dE ≤ d)
    (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ) (inst : SrListInst numR numI numJ w)
    (μ : ℕ → ℤ) (csr : SrListCsr inst μ) (π : Fin numJ → Fin nP) (POOL SLOTS FR TUP : ℕ)
    (φ : Fin (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).rad)
    (hN0 : N0E ≤ N) (hPre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS TUP)
    (hpe : (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤
      (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).peB)
    (hdig : Sr2lcDigitsAt μ FR (sr2lcDigits φ))
    (hFR : FR + (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ TUP)
    (hSeg : Seg μ (TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) (parOf N es))
    (hOk : (needT (sr2lkrwPs N numR numI numJ w)).Ok lim
      (TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + np) dp)
    (EDG OUTC : ℕ)
    (hEDG : EDG = TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) - sr2lkrwBnd cE dE (sr2lkrwPs N numR numI numJ w))
    (hOUTC : OUTC = EDG - 1)
    (hneed : ∀ A, (needT (sr2lkrwPs N numR numI numJ w)).Ok lim A dp →
      (needE (sr2lkrwPs N numR numI numJ w)).Ok lim A dp) :
    Meets lim Q iE dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++
          [((TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ)]) μ (Ted N es)
      (fun res μ' => ∃ CLS END : ℕ, res = (END : ℤ) ∧ μ' OUTC = (CLS : ℤ) ∧ EDG ≤ CLS ∧
        CLS ≤ END ∧ END ≤ TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) ∧
        Sr2lcEdgesLoc μ' EDG CLS L.nb END inst
          ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
          ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).frame φ)
          ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).etup φ)
          (((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).tups φ
            sr2lcξ0).map fun c => (c.pop, c.sig)) ∧
        (∀ a < EDG, a ≠ OUTC → μ' a = μ a)) := by
  have hge := sr2lnkrtTuAsTP16_bnd_ge cE dE c d (sr2lkrwPs N numR numI numJ w) hc hd
  have hE : EDG + sr2lkrwBnd cE dE (sr2lkrwPs N numR numI numJ w) =
      TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) := by omega
  have := hEdC lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUTC EDG φ hN0
    (sr2lnkrtTuAsTP16_pre_mono hPre (by omega)) hpe hdig (by omega) (by omega)
    (by rw [hE]; exact hSeg) (by rw [hE]; exact hneed _ hOk)
  rw [hE] at this
  exact this



/-- The numeric hypotheses of `_hld` from the Tu `needC.Ok` at `jL + np` (depth `d + 1`) and the constants `c0 := cE+1`, `d0 := dE+1`. -/
theorem sr2lnkrtTuAsTP16_nums {lim : Limits} {nd : Need} {TUP np cE dE c d dd : ℕ} {ps : List ℕ}
    (hc : cE + 1 ≤ c) (hd : dE + 1 ≤ d)
    (hOk : nd.Ok lim (TUP + sr2lkrwBnd c d ps + np) (dd + 1)) :
    sr2lkrwBnd cE dE ps + 1 ≤ TUP + sr2lkrwBnd c d ps ∧ TUP + sr2lkrwBnd c d ps + np ≤ lim.space ∧
      (lim.space : ℤ) ≤ lim.word ∧ dd < lim.depth ∧
      (((cE + 1) * sr2lkrwSum ps ^ (dE + 1) : ℕ) : ℤ) ≤ lim.word := by
  have hge := sr2lnkrtTuAsTP16_bnd_ge cE dE c d ps hc (by omega)
  have h1 := hOk.cells
  have h2 := hOk.space
  have h3 := hOk.depth
  have hS : 1 ≤ sr2lkrwSum ps := by unfold sr2lkrwSum; omega
  have hw : (cE + 1) * sr2lkrwSum ps ^ (dE + 1) ≤ sr2lkrwBnd c d ps := by
    unfold sr2lkrwBnd
    exact Nat.mul_le_mul hc (Nat.pow_le_pow_right hS hd)
  refine ⟨by omega, by omega, h2, by omega, ?_⟩
  have : (cE + 1) * sr2lkrwSum ps ^ (dE + 1) ≤ lim.space := by omega
  exact le_trans (by exact_mod_cast this) h2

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
# WP4a: the polynomial need of the Tu package (`ModSr2LayNestedKindRamTuAsWP4a`)

Prefix `sr2lnkrtTuAsWP4`. Agent WP4, 2026-12-24.

## The statement
`need_tu eta ps := sr2lnkraAdd (needE eta ps) (WP4Own s k ps)` with `WP4Own s k ps = <polyBound s k ps, polyBound s k ps, polyBound s k ps>`
(componentwise sum, so `Ok` of the Tu need gives `Ok` of the Ed need at the same `A dp`: `WP4_ok_ed`, exactly the `hneed` premise of `sr2lnkrtTuAsTP16_hEd_of`).
`hneed : PolyNeedN` is `sr2lnkra_poly_add` (Ed's `sr2lnkreNeed_poly`) + `WP4_own_poly`.
Constants: `c0 := cE+1`, `d0 := max (dE+1) dZ` where `dZ` is the exponent making the layout fit (SPACE BUDGET), `N0 := max N0_ed N0_tu`.
From `(need_tu ps).Ok lim A dp` we get (`WP4_ok_own`): `polyBound s k ps <= lim.word`, `A + polyBound s k ps <= lim.space`, `lim.space <= lim.word`, `dp + polyBound s k ps <= lim.depth`.

## Table: inequality / polynomial bound / source lemma
| inequality | polynomial bound | source |
| per-value word `v <= lim.word`, `v` a count or product of `j` counts | `v <= Zb^j <= polyBound (j*s1) (j*k1) ps` | `WP4_Zb_le` (`Zb = Zc*Y1 <= polyBound s1 k1 ps`), `WP4_pow_le`, TP5_counts |
| group keys `hK hbK hbv hbS hg` (`nT*numR*numJ`) | `lim.word` via `polyBound (3 s1) (3 k1)` | `WP4_word_of_le` |
| `hnB 128 nE`, `hw 2^w <= Zb`, `hZa` | constants times `Zb`; `2^w` is `ps[4]` (so `<= polyBound 0 1 ps`) | `WP4_Zb_le`, `WP4_ps4_le` |
| address facts `hs hsp hspP hspO hEs hCs hEDs hCLSs hs1 hs2 hsu hibu hS hE hlow hZsp hEPB hJB hSG hDW` | `A + polyBound <= space` with `A = PB + np` (fr), layout end `<= PB`, so `layout + 4000 Zb <= bnd_tu` | `WP4_ok_own`, `WP4_budget` |
| `hW : S + 4000 Zb <= lim.word` | with `S := PB` (NOT `lim.space`): `PB + np + polyBound <= space <= word` and `4000 Zb <= polyBound` | `WP4_hW_of` |
| depth `hd : dp+1 < depth`, `hd4`, NU9 `d+3<depth` | `dp + polyBound <= depth`, `polyBound s k ps >= 2^s >= 8` | `WP4_depth` |
| SPACE BUDGET `bnd_tu >= bnd_ed + Lay + 16 nT + 1` | `c S^d`, `c>=cE+1`, `d>=d0`: `Lay <= polyBound-ish <= S^d0` | `WP4_budget` (numeric core) |
STOP items for main: (1) NU9Hyp `hW : lim.space + 4000*Zb <= lim.word` is FALSE from `Need.Ok` (only `space <= word`, take `lim.word = lim.space`); use `S := PB` (or any `S <= PB + np`) instead.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

/-- The Tu-own polynomial part. -/
def sr2lnkrtTuAsWP4Own (s k : ℕ) (ps : List ℕ) : Need :=
  ⟨polyBound s k ps, polyBound s k ps, polyBound s k ps⟩

/-- The Tu need: Ed's need plus the own polynomial. -/
def sr2lnkrtTuAsWP4Need (needE : List ℕ → Need) (s k : ℕ) (ps : List ℕ) : Need :=
  sr2lnkraAdd (needE ps) (sr2lnkrtTuAsWP4Own s k ps)

theorem sr2lnkrtTuAsWP4_own_poly (s k : ℕ) : PolyNeedN (sr2lnkrtTuAsWP4Own s k) :=
  ⟨s, k, fun ps => ⟨le_rfl, le_rfl, le_rfl⟩⟩

theorem sr2lnkrtTuAsWP4_hneed {needE : List ℕ → Need} (h : PolyNeedN needE) (s k : ℕ) :
    PolyNeedN (sr2lnkrtTuAsWP4Need needE s k) :=
  sr2lnkra_poly_add h (sr2lnkrtTuAsWP4_own_poly s k)

/-- `Ok` of the Tu need gives `Ok` of the Ed need (the `hneed` premise of `sr2lnkrtTuAsTP16_hEd_of`). -/
theorem sr2lnkrtTuAsWP4_ok_ed {needE : List ℕ → Need} {s k : ℕ} {ps : List ℕ} :
    ∀ (lim : Limits) (A dp : ℕ), (sr2lnkrtTuAsWP4Need needE s k ps).Ok lim A dp → (needE ps).Ok lim A dp :=
  fun _ _ _ h => sr2lnkra_ok_left h

theorem sr2lnkrtTuAsWP4_ok_own {needE : List ℕ → Need} {s k : ℕ} {ps : List ℕ} {lim : Limits} {A dp : ℕ}
    (h : (sr2lnkrtTuAsWP4Need needE s k ps).Ok lim A dp) :
    (polyBound s k ps : ℤ) ≤ lim.word ∧ A + polyBound s k ps ≤ lim.space ∧ (lim.space : ℤ) ≤ lim.word ∧
      dp + polyBound s k ps ≤ lim.depth := by
  have h' := sr2lnkra_ok_right h
  exact ⟨h'.word, h'.cells, h'.space, h'.depth⟩

/-- A value below the polynomial is a word. -/
theorem sr2lnkrtTuAsWP4_word_of_le {needE : List ℕ → Need} {s k : ℕ} {ps : List ℕ} {lim : Limits} {A dp v : ℕ}
    (h : (sr2lnkrtTuAsWP4Need needE s k ps).Ok lim A dp) (hv : v ≤ polyBound s k ps) : (v : ℤ) ≤ lim.word :=
  le_trans (by exact_mod_cast hv) (sr2lnkrtTuAsWP4_ok_own h).1



theorem sr2lnkrtTuAsWP4_pb_ge (s k : ℕ) (ps : List ℕ) : 2 ^ s ≤ polyBound s k ps := by
  have := Light.one_le_polyBound 0 1 ps
  unfold polyBound at *
  simp only [pow_zero, one_mul, pow_one] at this
  calc 2 ^ s = 2 ^ s * 1 := (Nat.mul_one _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ this)

/-- Depth: `dp + 5 < depth` (`s ≥ 3`). -/
theorem sr2lnkrtTuAsWP4_depth {needE : List ℕ → Need} {s k : ℕ} {ps : List ℕ} {lim : Limits} {A dp : ℕ}
    (h : (sr2lnkrtTuAsWP4Need needE s k ps).Ok lim A dp) (hs : 3 ≤ s) : dp + 5 < lim.depth := by
  obtain ⟨_, _, _, h4⟩ := sr2lnkrtTuAsWP4_ok_own h
  have h8 : 8 ≤ 2 ^ s := by
    calc 8 = 2 ^ 3 := rfl
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have := sr2lnkrtTuAsWP4_pb_ge s k ps
  omega

/-- Powers of a polynomial bound. -/
theorem sr2lnkrtTuAsWP4_pow_le {x s k : ℕ} (j : ℕ) {ps : List ℕ} (h : x ≤ polyBound s k ps) :
    x ^ j ≤ polyBound (s * j) (k * j) ps := by
  unfold polyBound at *
  calc x ^ j ≤ (2 ^ s * ((ps.map (· + 1)).prod) ^ k) ^ j := Nat.pow_le_pow_left h j
    _ = 2 ^ (s * j) * ((ps.map (· + 1)).prod) ^ (k * j) := by rw [mul_pow, ← pow_mul, ← pow_mul]

/-- The parameter `2^w` is the 5th parameter: `<= polyBound 0 1 ps`. -/
theorem sr2lnkrtTuAsWP4_ps_le (N numR numI numJ w : ℕ) :
    N ≤ polyBound 0 1 (sr2lkrwPs N numR numI numJ w) ∧ 2 ^ w ≤ polyBound 0 1 (sr2lkrwPs N numR numI numJ w) := by
  simp only [polyBound, sr2lkrwPs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, pow_zero, one_mul, pow_one]
  have e1 : (N + 1) * ((numR + 1) * ((numI + 1) * ((numJ + 1) * ((2 ^ w + 1) * 1)))) =
      (N + 1) * ((numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1)))) := by ring
  have e2 : (N + 1) * ((numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1)))) =
      (2 ^ w + 1) * ((N + 1) * (numR + 1) * (numI + 1) * (numJ + 1)) := by ring
  rw [e1]
  have pos : 0 < (numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1))) := by positivity
  have pos2 : 0 < (N + 1) * (numR + 1) * (numI + 1) * (numJ + 1) := by positivity
  constructor
  · have := Nat.le_mul_of_pos_right (N + 1) pos
    omega
  · rw [e2]
    have := Nat.le_mul_of_pos_right (2 ^ w + 1) pos2
    omega

/-- **`Zb <= polyBound`.** `Zb = Zc * Y1` with `Zc = ceil((9C+100) N^E)`, `E <= Eb`, `9C+102 <= Cn <= 2^s`. -/
theorem sr2lnkrtTuAsWP4_Zb_le {C : ℝ} {N Eb Cn s numR numI numJ w : ℕ} {E : ℚ} (hC : 0 ≤ C) (hN : 1 ≤ N) (hE : 0 ≤ E)
    (hEb : E ≤ Eb) (hCn : 9 * C + 102 ≤ Cn) (hs : Cn ≤ 2 ^ s) :
    sr2lnkrtTuAsTP5Zc C N E * sr2lnkrtTuAsTP5Y N ≤ polyBound s (Eb + 1) (sr2lkrwPs N numR numI numJ w) := by
  have hp : (N : ℝ) ^ ((E : ℚ) : ℝ) ≤ (N : ℝ) ^ ((Eb : ℚ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by exact_mod_cast hEb)
  have hp1 : (1 : ℝ) ≤ (N : ℝ) ^ ((E : ℚ) : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by exact_mod_cast hE)
  have hpe : (N : ℝ) ^ ((Eb : ℚ) : ℝ) = ((N ^ Eb : ℕ) : ℝ) := by
    rw [show (((Eb : ℕ) : ℚ) : ℝ) = ((Eb : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]; push_cast; rfl
  have hZ := sr2lnkrtTuAsTP5_Zc_le hC hN hE
  have h1 : sr2lnkrtTuAsTP5Zc C N E ≤ Cn * N ^ Eb := by
    have : ((sr2lnkrtTuAsTP5Zc C N E : ℕ) : ℝ) ≤ ((Cn * N ^ Eb : ℕ) : ℝ) := by
      push_cast at hpe hZ hp ⊢
      rw [← hpe]
      generalize (N : ℝ) ^ ((E : ℚ) : ℝ) = p at hp hp1 hZ
      generalize (N : ℝ) ^ ((Eb : ℚ) : ℝ) = p' at hp hZ ⊢
      nlinarith
    exact_mod_cast this
  have hY : sr2lnkrtTuAsTP5Y N ≤ N + 1 := by
    unfold sr2lnkrtTuAsTP5Y
    have : Nat.log2 N < N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · omega
      · rw [Nat.log2_eq_log_two]; exact Nat.log_lt_self 2 (by omega)
    omega
  have hpr : N + 1 ≤ ((sr2lkrwPs N numR numI numJ w).map (· + 1)).prod := by
    simp only [sr2lkrwPs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have pos : 0 < (numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1))) := by positivity
    exact Nat.le_mul_of_pos_right (N + 1) pos
  have hNp : N ^ Eb ≤ (N + 1) ^ Eb := Nat.pow_le_pow_left (by omega) _
  have h3 : sr2lnkrtTuAsTP5Zc C N E * sr2lnkrtTuAsTP5Y N ≤ Cn * ((N + 1) ^ Eb * (N + 1)) :=
    calc _ ≤ (Cn * N ^ Eb) * (N + 1) := Nat.mul_le_mul h1 hY
      _ ≤ (Cn * (N + 1) ^ Eb) * (N + 1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hNp) le_rfl
      _ = _ := by ring
  have h4 : (N + 1) ^ Eb * (N + 1) = (N + 1) ^ (Eb + 1) := by ring
  rw [h4] at h3
  unfold polyBound
  calc _ ≤ Cn * (N + 1) ^ (Eb + 1) := h3
    _ ≤ 2 ^ s * ((sr2lkrwPs N numR numI numJ w).map (· + 1)).prod ^ (Eb + 1) :=
      Nat.mul_le_mul hs (Nat.pow_le_pow_left hpr _)

/-- `prod (p+1) <= (sum + 1)^5` for the five parameters. -/
theorem sr2lnkrtTuAsWP4_prod_le (ps : List ℕ) (h5 : ps.length = 5) :
    (ps.map (· + 1)).prod ≤ sr2lkrwSum ps ^ 5 := by
  match ps, h5 with
  | [a, b, c, d, e], _ =>
    simp only [sr2lkrwSum, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    exact sr2pk_prod5_le a b c d e

theorem sr2lnkrtTuAsWP4_pb_le_S (s k : ℕ) (N numR numI numJ w : ℕ) :
    polyBound s k (sr2lkrwPs N numR numI numJ w) ≤ 2 ^ s * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ (5 * k) := by
  unfold polyBound
  have := sr2lnkrtTuAsWP4_prod_le (sr2lkrwPs N numR numI numJ w) rfl
  calc _ ≤ 2 ^ s * (sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ 5) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this k)
    _ = _ := by rw [← pow_mul, mul_comm 5 k]

/-- **SPACE BUDGET (numeric core).** If the layout `X` is below the polynomial `polyBound s k ps`, `1 <= N`, and
`c >= cE + 1`, `d >= max (dE + 1) (5k + s + 1)`, then `bnd_tu >= bnd_ed + X + 1` (in particular `+ 16 nT + 1` once
`16 nT <= X`). -/
theorem sr2lnkrtTuAsWP4_budget {cE dE c d s k X N numR numI numJ w : ℕ} (hN : 1 ≤ N)
    (hX : X ≤ polyBound s k (sr2lkrwPs N numR numI numJ w)) (hc : cE + 1 ≤ c) (hd1 : dE + 1 ≤ d)
    (hd2 : 5 * k + s + 1 ≤ d) :
    sr2lkrwBnd cE dE (sr2lkrwPs N numR numI numJ w) + X + 1 ≤ sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) := by
  set S := sr2lkrwSum (sr2lkrwPs N numR numI numJ w) with hSdef
  have hS2 : 2 ≤ S := by
    have : S = N + numR + numI + numJ + 2 ^ w + 1 := rfl
    have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    omega
  have hb := sr2lnkrtTuAsWP4_pb_le_S s k N numR numI numJ w
  rw [← hSdef] at hb
  have h1 : S ^ dE ≤ S ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ s * S ^ (5 * k) + 1 ≤ S ^ d := by
    have e : S ^ d = S ^ (5 * k + s + 1) * S ^ (d - (5 * k + s + 1)) := by rw [← pow_add]; congr 1; omega
    have h3 : 1 ≤ S ^ (d - (5 * k + s + 1)) := Nat.one_le_pow _ _ (by omega)
    have h4 : 2 ^ s ≤ S ^ s := Nat.pow_le_pow_left hS2 s
    have h5 : S ^ (5 * k + s + 1) = S ^ (5 * k) * S ^ s * S := by ring
    have h6 : 1 ≤ S ^ (5 * k) := Nat.one_le_pow _ _ (by omega)
    have h7 : 2 ^ s * S ^ (5 * k) ≤ S ^ (5 * k) * S ^ s := by rw [mul_comm]; exact Nat.mul_le_mul_left _ h4
    have h8 : S ^ (5 * k) * S ^ s * 2 ≤ S ^ (5 * k + s + 1) := by
      rw [h5]; exact Nat.mul_le_mul_left _ hS2
    have h9 : 1 ≤ S ^ (5 * k) * S ^ s := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
    calc 2 ^ s * S ^ (5 * k) + 1 ≤ S ^ (5 * k + s + 1) := by omega
      _ ≤ S ^ (5 * k + s + 1) * S ^ (d - (5 * k + s + 1)) := Nat.le_mul_of_pos_right _ h3
      _ = _ := e.symm
  unfold sr2lkrwBnd
  rw [← hSdef]
  have h10 : cE * S ^ dE ≤ cE * S ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have h11 : (cE + 1) * S ^ d ≤ c * S ^ d := Nat.mul_le_mul_right _ hc
  have : (cE + 1) * S ^ d = cE * S ^ d + S ^ d := by ring
  omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# WP4b: the constants and the generic word machinery (`ModSr2LayNestedKindRamTuAsWP4ba`)

Prefix `sr2lnkrtTuAsWP4b`. Agent WP4b, 2026-12-24.

## FIXED CONSTANTS (all depend only on `L nc eta`; defined below)
* `C := 24 M^6 + 24 HM^6 + 24 IM^7` (the SZ9 constant `C1+C3+C4` of `sr2lnkrtTuAsSZI_all`, `M = SZM`, `HM = SZHM`, `IM = SZIM`).
* `Cn := ceil (9 C + 102)`; `Eb := ceil (3 + sr2lnkwKeta L * eta)`.  `E = sr2lnkraE S L eta N es` satisfies `0 <= E <= Eb`
  (`sr2lnkre_exps`: `R + eta <= E <= 3 + Keta*eta`, `0 <= R + eta`; no `S.d >= 0` needed).
* `s1 := Cn`, `k1 := Eb + 1`: `Zb = Zc*Y1 <= polyBound s1 k1 ps` (`WP4_Zb_le`, since `Cn <= 2^Cn`).
* `cB := Wn3 * IM` (a polylog count `nB`-like is `<= M (log N + 1)`, so `2^(count) <= 2^cB (2N)^cB`).
* `jM := 12` (the largest power of `Zb` in any field; products of up to 3 counts, the `(X+1)*((X+1)*2^Cb+X)` shape has degree 2 in `Zb` times `2^Cb <= N^cB`-ish).
* `s := jM * (Cn + 32 + 2*cB)`, `k := jM * (Eb + 1 + cB)`.  These are the `s k` of `sr2lnkrtTuAsWP4Need needE s k`.
* word slack base `S0 = PB + D` (main's update): the single word fact `PB + D + 4000 Zb <= lim.word` is `WP4b_hW_lim0` below,
  from `Need.Ok lim (PB+np) dp` provided `D <= np + polyBound s0 k0 ps` and `Zb <= polyBound s1 k1 ps`, `s >= max s0 (s1+12) + 1`, `k >= max k0 k1`.
-/

set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

noncomputable def sr2lnkrtTuAsWP4bC (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℝ :=
  24 * (sr2lnkrtTuAsSZM L nc η : ℝ) ^ 6 + 24 * (sr2lnkrtTuAsSZHM L nc η : ℝ) ^ 6 + 24 * (sr2lnkrtTuAsSZIM L nc η : ℝ) ^ 7

noncomputable def sr2lnkrtTuAsWP4bCn (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℕ := ⌈9 * sr2lnkrtTuAsWP4bC L nc η + 102⌉₊

noncomputable def sr2lnkrtTuAsWP4bEb (L : Sr2LaySpec) (η : ℚ) : ℕ := ⌈(3 : ℚ) + sr2lnkwKeta L * η⌉₊

noncomputable def sr2lnkrtTuAsWP4bcB (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℕ := sr2lnkreWn3 L nc * sr2lnkrtTuAsSZIM L nc η

def sr2lnkrtTuAsWP4bjM : ℕ := 12

noncomputable def sr2lnkrtTuAsWP4bs (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℕ :=
  sr2lnkrtTuAsWP4bjM * (sr2lnkrtTuAsWP4bCn L nc η + 32 + 2 * sr2lnkrtTuAsWP4bcB L nc η)

noncomputable def sr2lnkrtTuAsWP4bk (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℕ :=
  sr2lnkrtTuAsWP4bjM * (sr2lnkrtTuAsWP4bEb L η + 1 + sr2lnkrtTuAsWP4bcB L nc η)

theorem sr2lnkrtTuAsWP4b_Eb_ge (L : Sr2LaySpec) (η : ℚ) {E : ℚ} (h : E ≤ 3 + sr2lnkwKeta L * η) :
    E ≤ (sr2lnkrtTuAsWP4bEb L η : ℕ) :=
  h.trans (Nat.le_ceil _)

theorem sr2lnkrtTuAsWP4b_Cn_ge (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) :
    9 * sr2lnkrtTuAsWP4bC L nc η + 102 ≤ (sr2lnkrtTuAsWP4bCn L nc η : ℝ) := Nat.le_ceil _

theorem sr2lnkrtTuAsWP4b_Cn_le (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) :
    sr2lnkrtTuAsWP4bCn L nc η ≤ 2 ^ sr2lnkrtTuAsWP4bCn L nc η := (Nat.lt_two_pow_self).le

/-- Monotone in `s` and `k`. -/
theorem sr2lnkrtTuAsWP4b_pb_mono {s s' k k' : ℕ} (ps : List ℕ) (hs : s ≤ s') (hk : k ≤ k') :
    polyBound s k ps ≤ polyBound s' k' ps := by
  unfold polyBound
  have h1 : 1 ≤ (ps.map (· + 1)).prod := by
    have := Light.one_le_polyBound 0 1 ps
    unfold polyBound at this
    simpa using this
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hs) (Nat.pow_le_pow_right h1 hk)

theorem sr2lnkrtTuAsWP4b_pb_add (s k : ℕ) (ps : List ℕ) :
    polyBound s k ps + polyBound s k ps = polyBound (s + 1) k ps := by
  unfold polyBound; rw [pow_succ]; ring

theorem sr2lnkrtTuAsWP4b_pb_mul_const (c j s k : ℕ) (ps : List ℕ) (hc : c ≤ 2 ^ j) :
    c * polyBound s k ps ≤ polyBound (s + j) k ps := by
  unfold polyBound; rw [pow_add]
  calc c * (2 ^ s * _) = (c * 2 ^ s) * _ := by ring
    _ ≤ (2 ^ s * 2 ^ j) * _ := Nat.mul_le_mul_right _ (by nlinarith [Nat.mul_le_mul_left (2 ^ s) hc])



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
# Nested kind RAM, wTups package: concrete cfg and `hcls` (`ModSr2LayNestedKindRamTuAsNU11a`)

Prefix `sr2lnkrtTuAsNU11`. Agent NU11.

## NU9 fields taken (statements as in `Sr2lnkrtTuAsNU9Hyp`, NU9a)
CFG (9): `hZb : cfg.Zb = Zb`; `hbody : cfg.bEc = NU8ClB K sEDGE sPA ec_FT ec_FA Λ`; `htb : cfg.tbEc = NU8ClT h.t Λ h.Kc ec_FT ec_FA ec_wm ec_X ks`;
`eg_hbody : cfg.bEg = TWEgB K sEDGE eg_FT eg_FA eg_HY Λ`; `eg_htb : cfg.tbEg = TWInT .. + 400`; `er_hbody : cfg.bEr = TlErB K sEDGE er_sPV8 er_sN8 er_eS8 er_eF8`;
`er_htb : cfg.tbEr = NxErT .. + 405`; `en_hbody : cfg.bEn = TlEnB ..`; `en_htb : cfg.tbEn = NxEnT .. + 815`.
`hcls : ∀ x, (F.cls (x.1, π x.2.1)).val = Γ.tag t (π x.2.1).val + Γ.PA t * x.1.val`.
-/

set_option autoImplicit false

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

/-- Data the concrete cfg is built from. -/
structure Sr2lnkrtTuAsNU11CfgD where
  hb : ℕ
  Zb : ℕ
  phSrc : ℕ
  ec_FT : Sr2lnkrexrF
  ec_FA : Sr2lnkrexrF
  ec_wm : ℕ
  ec_X : ℕ
  eg_FT : Sr2lnkrexrF
  eg_FA : Sr2lnkrexrF
  eg_wm : ℕ
  eg_X : ℕ
  eg_HY : List ℕ
  er_X : ℕ
  er_N8 : ℕ
  er_Cb8 : ℕ
  er_Y8 : ℕ
  er_sPV8 : ℕ
  er_sN8 : ℕ
  er_tS8 : ℕ
  er_tF8 : ℕ
  er_eS8 : ℕ → ℕ → Sr2lnkrexE
  er_eF8 : ℕ → ℕ → Sr2lnkrexE
  en_X : ℕ
  en_N8 : ℕ
  en_Y8 : ℕ
  en_sPOOL8 : ℕ
  en_sPA8 : ℕ
  en_snPv8 : ℕ
  en_sN8 : ℕ
  en_snP8 : ℕ
  en_snJ8 : ℕ
  en_tS8 : ℕ
  en_tF8 : ℕ
  en_eS8 : ℕ → ℕ → Sr2lnkrexE
  en_eF8 : ℕ → ℕ → Sr2lnkrexE

/-- Data of the three `sig` stage tables (`T`, `P`, `E`). -/
structure Sr2lnkrtTuAsNU11SigD where
  sig_FT : Sr2lnkrexrF
  sig_TabT : List ℕ
  sig_MetaT : List ℕ
  sig_WM0T : List ℕ
  sig_WM1T : List ℕ
  sig_WmT : ℕ
  sig_RmT : ℕ
  sig_WnT : ℕ
  sig_mkT : ℕ
  sig_XT : ℕ
  sig_wmT : ℕ
  sig_wm0T : ℕ
  sig_wm1T : ℕ
  sig_FP : Sr2lnkrexrF
  sig_TabP : List ℕ
  sig_MetaP : List ℕ
  sig_WM0P : List ℕ
  sig_WM1P : List ℕ
  sig_WmP : ℕ
  sig_RmP : ℕ
  sig_WnP : ℕ
  sig_mkP : ℕ
  sig_XP : ℕ
  sig_wmP : ℕ
  sig_wm0P : ℕ
  sig_wm1P : ℕ
  sig_FE : Sr2lnkrexrF
  sig_TabE : List ℕ
  sig_MetaE : List ℕ
  sig_WM0E : List ℕ
  sig_WM1E : List ℕ
  sig_WmE : ℕ
  sig_RmE : ℕ
  sig_WnE : ℕ
  sig_mkE : ℕ
  sig_XE : ℕ
  sig_wmE : ℕ
  sig_wm0E : ℕ
  sig_wm1E : ℕ
  sig_HYE : List ℕ
  sig_wyE : ℕ

/-- The concrete cfg. -/
def sr2lnkrtTuAsNU11_cfg (d : Sr2lnkrtTuAsNU11CfgD) (sd : Sr2lnkrtTuAsNU11SigD) (Dm : ℕ) (h : Sr2lnkrtTuHv) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ) :
    Sr2lnkrtTuAsNU1Cfg where
  hb := d.hb
  Zb := d.Zb
  phSrc := d.phSrc
  bEg := sr2lnkrtTuAsTWEgB sr2lnkrtTuLayK sr2lnkrtTuSlEDGE d.eg_FT d.eg_FA d.eg_HY Λ
  bEr := sr2lnkrtTuTlErB sr2lnkrtTuLayK sr2lnkrtTuSlEDGE d.er_sPV8 d.er_sN8 d.er_eS8 d.er_eF8
  bEn := sr2lnkrtTuTlEnB sr2lnkrtTuLayK sr2lnkrtTuSlEDGE d.en_sPOOL8 d.en_sPA8 d.en_snPv8 d.en_sN8 d.en_snP8 d.en_snJ8 d.en_eS8 d.en_eF8
  tbEg := sr2lnkrtTuAsTWInT (h.t * Λ.G * h.Kc * 2) (h.t * Λ.G * h.Kc * 5) d.eg_FA.wl.length d.eg_FT.wl.length d.eg_wm d.eg_X (d.eg_FA.bs Λ h.t h.Kc ks).prod d.eg_HY.length + 400
  tbEr := sr2lnkrtTuNxErT d.er_N8 d.er_tS8 d.er_tF8 d.er_Cb8 d.er_X d.er_Y8 + 405
  tbEn := sr2lnkrtTuNxEnT d.en_N8 d.en_tS8 d.en_tF8 d.en_X d.en_Y8 + 815
  bEc := sr2lnkrtTuAsNU8ClB sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlPA d.ec_FT d.ec_FA Λ
  tbEc := sr2lnkrtTuAsNU8ClT h.t Λ h.Kc d.ec_FT d.ec_FA d.ec_wm d.ec_X ks
  eT := sr2lnkrtTuNxTB sd.sig_TabT sd.sig_MetaT sd.sig_WM0T sd.sig_WM1T sd.sig_FT Λ sd.sig_WnT (3 + sr2lnkrtTuSlFR) (3 + sr2lnkrtTuSlnT) (3 + sr2lnkrtTuSlnF) (3 + sr2lnkrtTuSlnB) (7 + sr2lnkrtTuLayK) (8 + sr2lnkrtTuLayK)
  eE := sr2lnkrtTuNxEB sd.sig_TabE sd.sig_MetaE sd.sig_WM0E sd.sig_WM1E sd.sig_HYE sd.sig_FE Λ sd.sig_WnE (3 + sr2lnkrtTuSlFR) (3 + sr2lnkrtTuSlnT) (3 + sr2lnkrtTuSlnF) (3 + sr2lnkrtTuSlnB) (8 + sr2lnkrtTuLayK)
  eP := sr2lnkrtTuNxTB sd.sig_TabP sd.sig_MetaP sd.sig_WM0P sd.sig_WM1P sd.sig_FP Λ sd.sig_WnP (3 + sr2lnkrtTuSlFR) (3 + sr2lnkrtTuSlnT) (3 + sr2lnkrtTuSlnF) (3 + sr2lnkrtTuSlnB) (10 + sr2lnkrtTuLayK) (12 + sr2lnkrtTuLayK)
  tT := sr2lnkrtTuNxMkT (sr2lnkrtTuNxT0T sd.sig_WM0T.length sd.sig_wm0T (sr2lnkrtEdXTET sd.sig_TabT.length sd.sig_MetaT.length Dm sd.sig_RmT)) (sr2lnkrtTuNxT1T sd.sig_WM1T.length sd.sig_wm1T (sr2lnkrtEdXTET sd.sig_TabT.length sd.sig_MetaT.length Dm sd.sig_RmT) (15 + 80 + sr2lnkrexeTDL sd.sig_XT (sd.sig_FT.bs Λ h.t h.Kc ks).prod (h.t * Λ.G * h.Kc * sd.sig_FT.nk) sd.sig_FT.wl.length sd.sig_wmT)) sd.sig_WmT sd.sig_WnT sd.sig_mkT
  tE := sr2lnkrtTuNxMkT (sr2lnkrtTuNxE0T sd.sig_WM0E.length sd.sig_wm0E (sr2lnkrtEdXTET sd.sig_TabE.length sd.sig_MetaE.length Dm sd.sig_RmE)) (sr2lnkrtTuNxT1T sd.sig_WM1E.length sd.sig_wm1E (sr2lnkrtEdXTET sd.sig_TabE.length sd.sig_MetaE.length Dm sd.sig_RmE) (15 + 80 + sr2lnkrexeTDL sd.sig_XE (sd.sig_FE.bs Λ h.t h.Kc ks).prod (h.t * Λ.G * h.Kc * sd.sig_FE.nk) sd.sig_FE.wl.length sd.sig_wmE + 15 * sd.sig_HYE.length + 30 * sd.sig_wyE + 600)) sd.sig_WmE sd.sig_WnE sd.sig_mkE
  tP := sr2lnkrtTuNxMkT (sr2lnkrtTuNxT0T sd.sig_WM0P.length sd.sig_wm0P (sr2lnkrtEdXTET sd.sig_TabP.length sd.sig_MetaP.length Dm sd.sig_RmP)) (sr2lnkrtTuNxT1T sd.sig_WM1P.length sd.sig_wm1P (sr2lnkrtEdXTET sd.sig_TabP.length sd.sig_MetaP.length Dm sd.sig_RmP) (15 + 80 + sr2lnkrexeTDL sd.sig_XP (sd.sig_FP.bs Λ h.t h.Kc ks).prod (h.t * Λ.G * h.Kc * sd.sig_FP.nk) sd.sig_FP.wl.length sd.sig_wmP)) sd.sig_WmP sd.sig_WnP sd.sig_mkP

section
variable (d : Sr2lnkrtTuAsNU11CfgD) (sd : Sr2lnkrtTuAsNU11SigD) (Dm : ℕ) (h : Sr2lnkrtTuHv) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ)



end

/-- `hcls` for the nested frame (`F := sr2lnkfFrame (Γ.addr ..) φs`). -/
theorem sr2lnkrtTuAsNU11_hcls {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {numR numJ nP nPv : ℕ} (π : Fin numJ → Fin nPv) (φs : ℕ → ℕ → ℕ → ℕ → ℤ)
    (F : Sr2lcFrame numR numJ nPv) (hF : F = sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) φs)
    (x : Sr2lcEdge numR numJ nPv) :
    (F.cls (x.1, π x.2.1)).val = Γ.tag t (π x.2.1).val + Γ.PA t * x.1.val := by
  subst hF; exact sr2lnkrtTuNx_cls_eq Γ t fp π φs x

/-- Concrete radix family from a width function. -/
def sr2lnkrtTuAsNU11_famOf (G nk : ℕ) (w : ℕ → ℕ → ℕ) : Sr2lnkrexrF :=
  ⟨nk, List.ofFn fun i : Fin (G * nk) => w (i.val / nk) (i.val % nk)⟩

theorem sr2lnkrtTuAsNU11_famOf_w (G nk : ℕ) (w : ℕ → ℕ → ℕ) {g q : ℕ} (hg : g < G) (hq : q < nk) :
    (sr2lnkrtTuAsNU11_famOf G nk w).w g q = w g q := by
  have hlt : g * nk + q < G * nk := by
    have : (g + 1) * nk ≤ G * nk := Nat.mul_le_mul_right _ hg
    nlinarith
  have hnk : 0 < nk := by omega
  unfold Sr2lnkrexrF.w sr2lnkrtTuAsNU11_famOf
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  have h1 : (g * nk + q) / nk = g := by
    rw [Nat.mul_comm, Nat.mul_add_div hnk, Nat.div_eq_of_lt hq]; simp
  have h2 : (g * nk + q) % nk = q := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hq
  simp [hlt, h1, h2]

/-- The radix list of the concrete family. -/
theorem sr2lnkrtTuAsNU11_famOf_bs (G nk : ℕ) (w : ℕ → ℕ → ℕ) (Λ : Sr2lnkrexrL) (hG : Λ.G = G)
    (t Kc : ℕ) (ks : ℕ → ℕ) :
    (sr2lnkrtTuAsNU11_famOf G nk w).bs Λ t Kc ks = sr2lnklBs t G Kc nk (sr2lnklR ks w) := by
  unfold Sr2lnkrexrF.bs
  rw [hG]
  show sr2lnklBs t G Kc nk (sr2lnklR ks (sr2lnkrtTuAsNU11_famOf G nk w).w) = _
  unfold sr2lnklBs
  apply List.ofFn_inj'.mpr
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext i
  have hi := i.2
  have hGp : 0 < G := by
    rcases Nat.eq_zero_or_pos G with h0 | h0
    · subst h0; simp at hi
    · exact h0
  have hnk : 0 < nk := by
    rcases Nat.eq_zero_or_pos nk with h0 | h0
    · subst h0; simp at hi
    · exact h0
  simp only [sr2lnklR]
  rw [sr2lnkrtTuAsNU11_famOf_w G nk w (Nat.mod_lt _ hGp) (Nat.mod_lt _ hnk)]


/-- Maximum of a width list. -/
def sr2lnkrtTuAsNU11_mx (l : List ℕ) : ℕ := l.foldr max 0

theorem sr2lnkrtTuAsNU11_le_mx {l : List ℕ} {y : ℕ} (hy : y ∈ l) : y ≤ sr2lnkrtTuAsNU11_mx l := by
  induction l with
  | nil => simp at hy
  | cons a l ih =>
    unfold sr2lnkrtTuAsNU11_mx at *
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_max_left _ _
    · exact le_trans (ih hy) (le_max_right _ _)

section
variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (Z : Sr2lnkdSplit Γ)

/-- ECL/EGL decoder families (FA, ec FT, eg FT) as concrete radix families. -/
def sr2lnkrtTuAsNU11_FA : Sr2lnkrexrF := sr2lnkrtTuAsNU11_famOf (sr2lnklG ent) 5 Γ.wA
def sr2lnkrtTuAsNU11_ecFT : Sr2lnkrexrF :=
  sr2lnkrtTuAsNU11_famOf (sr2lnklG ent) 2 fun g q => if q = 0 then Γ.tg g else Γ.ch g
def sr2lnkrtTuAsNU11_egFT : Sr2lnkrexrF := sr2lnkrtTuAsNU11_famOf (sr2lnklG ent) 2 (sr2lnktWI Z)
/-- The `hi/yi` table of the EGL body (`eg_HY`). -/
def sr2lnkrtTuAsNU11_HY : List ℕ := (sr2lnkrtTuAsNU11_egFT Γ Z).wl
/-- A common width bound (`ec_wm`, `eg_wm`). -/
def sr2lnkrtTuAsNU11_wm : ℕ :=
  sr2lnkrtTuAsNU11_mx ((sr2lnkrtTuAsNU11_FA Γ).wl ++ (sr2lnkrtTuAsNU11_ecFT Γ).wl ++ (sr2lnkrtTuAsNU11_egFT Γ Z).wl)

variable (t Kc : ℕ) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ)


/-- `hbA`/`hFA` (needs `Λ.G = G` and `ks = Γ.ks`). -/
theorem sr2lnkrtTuAsNU11_hbA (hG : Λ.G = sr2lnklG ent) (hks : ks = Γ.ks) (hKc : Kc = Γ.Kc) :
    (sr2lnkrtTuAsNU11_FA Γ).bs Λ t Kc ks = sr2lnkrtEdStBA (Γ := Γ) t := by
  subst hks hKc
  unfold sr2lnkrtTuAsNU11_FA
  rw [sr2lnkrtTuAsNU11_famOf_bs _ _ _ _ hG]
  rfl

theorem sr2lnkrtTuAsNU11_hbT (hG : Λ.G = sr2lnklG ent) (hks : ks = Γ.ks) (hKc : Kc = Γ.Kc) :
    (sr2lnkrtTuAsNU11_ecFT Γ).bs Λ t Kc ks = sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Z.rT := by
  subst hks hKc
  unfold sr2lnkrtTuAsNU11_ecFT
  rw [sr2lnkrtTuAsNU11_famOf_bs _ _ _ _ hG]
  rfl

theorem sr2lnkrtTuAsNU11_hFT (hG : Λ.G = sr2lnklG ent) (hks : ks = Γ.ks) (hKc : Kc = Γ.Kc) :
    (sr2lnkrtTuAsNU11_egFT Γ Z).bs Λ t Kc ks = sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 (sr2lnktRI Z) := by
  subst hks hKc
  unfold sr2lnkrtTuAsNU11_egFT
  rw [sr2lnkrtTuAsNU11_famOf_bs _ _ _ _ hG]
  rfl

theorem sr2lnkrtTuAsNU11_hwA : ∀ y ∈ (sr2lnkrtTuAsNU11_FA Γ).wl, y ≤ sr2lnkrtTuAsNU11_wm Γ Z := fun y hy =>
  sr2lnkrtTuAsNU11_le_mx (by simp [hy])
theorem sr2lnkrtTuAsNU11_hwT : ∀ y ∈ (sr2lnkrtTuAsNU11_ecFT Γ).wl, y ≤ sr2lnkrtTuAsNU11_wm Γ Z := fun y hy =>
  sr2lnkrtTuAsNU11_le_mx (by simp [hy])
theorem sr2lnkrtTuAsNU11_eg_hwT : ∀ y ∈ (sr2lnkrtTuAsNU11_egFT Γ Z).wl, y ≤ sr2lnkrtTuAsNU11_wm Γ Z := fun y hy =>
  sr2lnkrtTuAsNU11_le_mx (by simp [hy])
theorem sr2lnkrtTuAsNU11_hwY : ∀ y ∈ sr2lnkrtTuAsNU11_HY Γ Z, y ≤ sr2lnkrtTuAsNU11_wm Γ Z :=
  sr2lnkrtTuAsNU11_eg_hwT Γ Z

theorem sr2lnkrtTuAsNU11_hHY (hGp : 0 < sr2lnklG ent) (i : ℕ) :
    (sr2lnkrtTuAsNU11_HY Γ Z).getD (i / 2 / Γ.Kc % sr2lnklG ent * 2 + i % 2) 0 =
      if i % 2 = 0 then Z.hi (i / 2 / Γ.Kc % sr2lnklG ent) else Z.yi (i / 2 / Γ.Kc % sr2lnklG ent) := by
  have := sr2lnkrtTuAsNU11_famOf_w (sr2lnklG ent) 2 (sr2lnktWI Z) (Nat.mod_lt (i / 2 / Γ.Kc) hGp) (Nat.mod_lt i (by norm_num : 0 < 2))
  unfold Sr2lnkrexrF.w at this
  unfold sr2lnkrtTuAsNU11_HY sr2lnkrtTuAsNU11_egFT
  exact this.trans rfl

end

section Masks
variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numJ nPv : ℕ} (π : Fin numJ → Fin nPv) (xq : ℕ → Sr2lcEdge numR numJ nPv)

/-- The decided row-mask `er_rs8` (child row bits `RS`). -/
def sr2lnkrtTuAsNU11_rs8 : ℕ → ℕ → Bool := fun q p =>
  decide (p ∈ sr2lnktRS Γ t fp (sr2lnktYOf Z t fp)
    (sr2lnktB Γ (sr2lnktYOf Z t fp) (Γ.tag t (π (xq q).2.1).val) (Γ.tag t (xq q).2.2.2.val))
    (Γ.tag t (π (xq q).2.1).val)
    (sr2lnktK Γ (sr2lnktYOf Z t fp) (Γ.tag t (π (xq q).2.1).val) (Γ.tag t (xq q).2.2.2.val)))

/-- The decided name-bit mask `er_fb8`. -/
def sr2lnkrtTuAsNU11_fb8 : ℕ → ℕ → Bool := fun q p =>
  Γ.nktBit fp t (xq q).1.val (π (xq q).2.1).val p

/-- `hSm` for `er_rs8 := rs8`, `er_N8 = Γ.nktNPos t`. -/
theorem sr2lnkrtTuAsNU11_hSm (N : ℕ) (hN : N = Γ.nktNPos t) (nE : ℕ) :
    ∀ q < nE, ∀ p, p ∈ sr2lnktRS Γ t fp (sr2lnktYOf Z t fp) (sr2lnktB Γ (sr2lnktYOf Z t fp) (Γ.tag t (π (xq q).2.1).val) (Γ.tag t (xq q).2.2.2.val)) (Γ.tag t (π (xq q).2.1).val) (sr2lnktK Γ (sr2lnktYOf Z t fp) (Γ.tag t (π (xq q).2.1).val) (Γ.tag t (xq q).2.2.2.val)) ↔ p < N ∧ sr2lnkrtTuAsNU11_rs8 Γ Z t fp π xq q p = true := by
  intro q _ p
  unfold sr2lnkrtTuAsNU11_rs8
  rw [decide_eq_true_iff]
  constructor
  · intro hp
    refine ⟨?_, hp⟩
    have h1 : p ∈ Γ.nktTgt fp t _ := (Finset.mem_inter.mp hp).2
    have := sr2lnkrtEdZs_tgt_sub Γ t fp _ h1
    rw [hN]; exact Finset.mem_range.mp this
  · exact fun h => h.2


end Masks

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
# TP17a: source map of `Sr2lnkrtTuAsTP15Res` and the first data layer (`ModSr2LayNestedKindRamTuAsTP17a`)

Prefix `sr2lnkrtTuAsTP17`. Agent TP17, 2026-12-24. Read-only survey (A) then data definitions with `rfl` ties (B).

## 0. Structural findings (read before the table)
F1 (real gap, WP1) `pdiv ppv` are NOT in `TP15H sp hb` (= `Lay sp.nl hb shapes`, length `100 + TailSz`): `Pro.hpd : P'[pdiv]? = some (TDPDivBody ..)` and `hpp : P'[ppv]? = some (sr2lnkrexBody 3 2 iDiv iPow iLog ePV)`
  have no placement. `Sr2lnkraAt Q nl i hb body H` only gives the three libs (`iLog = nl, iDiv = nl+1, iPow = nl+2`), the body and `H`. Fix: `H := TP15H sp hb ++ [pdivBody, ppvBody]` (indices `hb+100+TailSz`, `+1`; `hP` locator lemmas of TP14a take `hP` over
  the list, so they extend by `List.getElem?_append`).
F2 (real gap, WP1) the loader hard-codes the embedded wEdges call at index `nl + 7` (`TP15Ld`). Nothing places `QE.body` / `QE.H` there: `Sr2lnkraAt` for Tu only covers Tu's own `body` and `H`. TD2a section 6A says Tu's `H` must contain the Ed block
  (`obtain QE := sr2lnkra_ed ..`; `QE.body` at index `iE`, `QE.H eta nl hbE np` at `hbE`, and `Sr2lnkraAt Q nl iE hbE ..` is then a hypothesis to re-derive for the embedded copy). So `H := QE.body :: QE.H .. ++ TP15H ..`, `Ld` must call
  `iE = hb` (not `nl+7`) and all Tu helper indices shift by `1 + |QE.H|` (`TP15H sp (hb+1+LE)`). `LE` depends only on `(eta, nl, hbE, np)`. Needs: a decision in main, then `TP15Ld`/`Spec` re-parametrised by `iE`.
F4 the Tu `meets` is for ALL `c >= c0, d >= d0` and every `lim` with `Need.Ok`; no assumption `N >= N1` beyond `N0 <= N`. All counts/word facts below must be derived for `N >= N0` with `N0 := max(N1 of hZ, hQ, SZ9, Ed)`.
F5 `hneed : PolyNeedN (need eta)`: `need.word` is ANY polynomial in the param list `ps = sr2lkrwPs N numR numI numJ w`, so every per-value word bound whose value is a product of counts
  (group key `(tau*numR+v')*numJ+j`, `128 nE`, `nI*totW`, ...) is TRUE with `need.word := polyBound s k ps` of large degree. These are NOT false; they are not SZ9 counts (log-corrected `Zb` bounds), they are dominated by
  `(Zc*Y1)^k` hence by a poly in `N` (counts `<= sr2lcPow C K N E`, `ps` entries `<= poly N`). Hard rule: per-value `S' + C*Zb <= word` (never sums of distinct bases).

The final theorem is
  `sr2lnkra_tu_done_of (hom : Sr2lnkxOmOK L nc om) : Nonempty (Sr2lnkraPkg ..)`; `hom` feeds `sr2lnkrtTuAsSZI_all` (SZ9f) in WP5b/WP6 and nowhere else.
F1/F2 DEFINED here: `sr2lnkrtTuAsTP17H Eb HE sp hb pdivB ppvB = Eb :: HE ++ TP15H sp (hb+1+HE.length) ++ [pdivB, ppvB]` with indices `iE = hb`, `hbE = hb+1`, `hbT = hb+1+LE` (TP15H's own `hb`),
`pdiv = hbT + 100 + TailSz`, `ppv = pdiv + 1`; `sr2lnkrtTuAsTP17_loc` turns `hP` over the whole list into the location facts (Ed body, Ed helpers, `TP15H` block, pdiv, ppv).
TP15/TP16 adaptation: in `Res` use TP16's loader: `Ld := sr2lnkrtTuAsTP16Ld c iE ne np cE dE sb` (`iE = hb`, `sb >= c+163`, locals `[sb, sb+np)` otherwise unused, `np = sr2lnkrmNp L.nb nX`), `Tld := TP16Time ..`, `loc := TP16Fin .. r`,
`mu1 := TP16Mem jL np mu0 mu'`, `hld := sr2lnkrtTuAsTP16_hld` (needs `hEd : Meets lim P' iE (d+1) valsE mu0 Ted R`; Tu constants `c0 := cE+1`, `d0 := dE`).
The Ed copy needs `Sr2lnkraAt Q nl iE hbE QE.body QE.H` re-derived (`Q[nl..nl+2]` from Tu's `Sr2lnkraAt`, body/H from `TP17_loc`).

## A. FIELD-BY-FIELD SOURCE MAP  (WP = work package, section C)

### A1. Data fields of `Sr2lnkrtTuAsTP15Res` (all defined, not proved)
`c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv ePV EDG nE CLS nT TUP N B0 z pFr pB pIB jsIB Tfr Tb Tib Mfr Mb Mt Mu q FiIB u PB D E done0 numR' numJ' nPv' jFR jPOOL jPB K FR POOL h pl K2 K3 hb Q0d qf Zb Lam ks dg Dm pS pG fin Tld Tfin cP cF Zc Y1 Q0 nU mE nSE nE2 mL nSL nI nT2 cR cJ nl ne np cE dE Lp1 Lp2 J1 loc mu1`
* constants chosen by us (numerals, defined by `rfl`; WP1): `c K K2 K3 jFR=14 jPOOL=12 jPB=17+ne pdiv ppv pFr=hb+? pB=hb+77 pIB=hb+? pS pG iDiv=nl+1 iPow=nl+2 iLog=nl M Scr pO Dpv jsIB Lp1 Lp2 J1 fin`.
* instance-derived defs (Part B here): `PB := TUP + bnd_tu` (`= P = jPB value`), `B0 := TUP + 1 + 16*nT`, `z := sr2lnkrtTuAsPSz lab cn nE nB (nTg/nF) nF numJ nP PA nTg`, `q := TP17q ..`, `u := TP17u q FiIB`, `h := TP17h ..`, `FiIB`.
* loaded from memory after the loader (WP2): `t Kc nTg nF nB PA PV EDG nE CLS nT` (cells `mu1 (P+(M+k))` of `Seg mu0 PB (parOf N es)`, resp. Ed post cells).
* NU9 data: `Lam ks dg Dm pS pG pl Zb cR cJ` = the `Sr2lnkrtTuAsNU9Hyp` data arguments (`Zb := Zc*Y1`), `done0` = TD13 ideal done list (`sr2lnkrtTuAsTD13Ideal`).
* time/count data: `Zc Y1 Q0` = TP5 (`sr2lnkrtTuAsTP5Zc (C1+C3+C4) N E`, `TP5Y N`, `TP5Q0 Ysz`), `cP cF` constants, `nU mE nSE nE2 mL nSL nI nT2 cR cJ` = SZ9 counts, `Tfr Tb Tib Tfin Tld Tpv` = the time bounds produced by the stage `Meets`.

### A2. `Sr2lnkrtTuAsTP15Pro` (137 fields), by group
(P) program location: `hdiv hpow hlog` (i, `Sr2lnkraAt`); `hpd hpp` (iv, F1/WP1).
(H) header cells `h2 h3 h9 h11 h14 hpa`: (i)+(iv): value of `Seg mu1 P (parOf N es)` entries = `sr2lnkraPar L nc eta nX ssX` (`sr2lnkrfPB_vals`, `sr2lnkrv_out`); needs F3. WP2.
(W) word bounds of loaded values `hw0 hwt hwK hwT hwF hwB hwA hnJ hnPw hpO hScr hW1 hW2 hw1 hw2 hw3 hw4 hsw hwL h16 hw1' hwE hwnE hwC hwT' hwT0 hwT1 hwT2 hwD hnGq0 hW3 hwu hnGu hwau hbA hbX hbL hbL0 hbEx hbT hbU hbCh hbIW hbJ p1..p6`:
  (i)+(iii): `Need.Ok lim (PB+np) dp` gives `need.word <= lim.word`, `PB + np + need.cells <= lim.space`, `lim.space <= lim.word` (`hsw` = `Need.Ok.space`). Each value `v <= polynomial in ps`. WP4 (iv: define `need.word` once as `polyBound s k ps` and prove each bound by a single lemma `value <= polyBound`; counts from SZ9 with `hZ0` give `v <= (Zc*Y1)^j`). `hw4 h16 hw1'`: constants, `need.word >= 16`.
(S) space bounds `hs hsp hspP hspO hEs hCs hEDs hCLSs hs1 hs2 hsu hibu`: addresses `<= jL <= lim.space`; (i)+(iii) from `Need.Ok.cells` (cells >= layout size `poly`) and F3/Ed post (`EDG < Scr`, `CLS < Scr`: from `EDG = jL - bnd_ed`, `Sr2lcEdgesLoc`). WP4. `hd : d+1 < depth` (and TP14's `hd4`): `need.depth`, `d >= d0` (WP4).
`c0 : 0 < c` rfl (numeral).
(G) `hG hD hspP`: the `ePV` evaluation (`Sr2lnkrexG` of the PV expression over the param block, `Dpv >= 3 + sr2lnkrexDep ePV`): (iv) WP3 (analog of EdDn14b/EdDn19a wEdges; build with `Sr2lnkrexG.{c,v,add,mul,..}` rules, `Tpv` polylog (TP5 needs `Tp0 <= cP*X0`)).
(L) local frame facts `hin hin0 hzI hzS hlE hlU hlN hFRv hPOv hPBv hz*`: (iii)+(i): the loader post (`hld`, TP16) states `loc (c+i)`; `hin`/`hin0` = `TDPRdVals`/`TDQTVals` definitions + `hqJ..` ties; `hzI hzS` need `c > |args|` (`c := 18+ne` numeral, loader leaves zeros). WP2 (with TP16).
(Z) size ties `hz1 hz2 hz3 hz7 hz8 hz9 hzg hB0`: (iii) `rfl` in Part B (`sr2lnkrtTuAsTP17_ties`).
(Q) q/u ties `hqJ hqK hqG hqP hqI hqT hqE hqOJ hqJO hqV hqR hqEnd hu hhdef`: (iii) `rfl` in Part B (`TP17q TP17u TP17h`). `hin0 hqV..`: `TDQTVals q k` from the loader cells `c+125..132, c+162` WP2.
`hnE : nE = mu EDG`.
(M) memory predicates `hMfr hMb hMt hMu hspO hMfr`: `Mfr := frame untouched` etc. defined by us (WP8): `hMfr` (memory below `Scr` unchanged = `Mfr`), `hMb` (`mu(OW+nT) = totW ..` from the front `Meets` post), `hMt` (cells `EO+numR`, `LO+numRJ` = TD2/TD6 values: from Ed post + loader), `hMu` (`Ext PB D B0 E mu mu4`, `ChACHolds`: IB stage post).
(F) `hFr hB` (stage Meets): TP14 (front, `TP14_front`, GX11, `hd4`); B stage (TP14/TQ3c, `TP15BBody`); `hIB`: IB stage `Meets` (TP6 `_ib` time, `sr2lnkrtTuAsG3_itm` record; (iii) for time, WP8 for the `Meets`).
(K) frame/proc numerals `hjF hjO hjB hK hFK hOK hBK hK2 hK3 hjK2 hjK3 hbIW c0`: (iii) numerals + `omega`/`decide` (WP1; `c+170 <= K`, `14 < K`, ...). `hTie : TD12Pre c (TD13Ideal c q u B0 OW) h B0 pl`: (iii)/(iv) `TD13a` `ideal_pre` + `pl` fixed by NU9 (`pl = sr2lnkrtTuAsNU5Pl ..`): ties `PL1S0`; WP5.
(X) `hb hbL0 hbCh hbA hbX hbL ..`: see (W).
`hbIW hbJ hbCh`: (W).

### A3. Bundles
`TL : Tail ..` (field `num`): (ii) `sr2lnkrtTuAsNU9_num H : Sr2lnkrtTuNum ..` with `H : Sr2lnkrtTuAsNU9Hyp` (387 fields, see A4). WP5.
`BE : BackEnd` (`hfin`): (iii) TP6 `sr2lnkrtTuAsTP6_hfin` / `_fin_meets` / `_be_hm` (`sr2lnkrtTuBe_meets`, BI5 `Sr2lnkrtTuBeIn`) with (iv): `fl` (the 21 back-end arg sets, as expressions over tail-end locals), `Sr2lnkrtTuBeIn` instance, `hsp`, `hpost : Pbe -> R` (TEND, `Sr2TupMemLoc`, memory below `TUP`). WP7.
`BC : BeCount nU mE nSE nE2 mL nSL nI nT2 (Zc*Y1) Q0 cR cJ`: (iii)+(ii) `h1..h11 <= Z` = `TP5_counts` conclusions with `Zb = Zc*Y1` (`h8 h9 h10 h11` from SZ9 `tightD.numIJ numInT`, `sr2lnkrtTuAsSZI_all`); `hQ : Nat.log 2 Z + 1 <= Q` = `TP5_logZ` (`E <= Eb`, `Cn >= 9C+102`). WP6.
`TM : Time ..` (`hP hF hB hM hFin hX`): `hP : Tld + Tpro + 3020 <= cP*X0` ((iv): `Tpro = TP4Tpro nTg nF numJ nP Tpv` poly-log + `Tpv`, `Tld <= Ted + O(ne)`, `Ted <= QE.cost` which is `<= C N^E (log N+1)^K`, absorb in `Zc*Q0` by taking `Ysz >= (log N+1)^K`); `hF` TT1a `_front_total`; `hB` TT1b `_chainB_total` + TP6 `_ib` (`_hB`, constant 7); `hM : Tt <= 40*X0 + Tfin` TW2b + TT1 `_total`; `hFin` TP6 `_hFin`; `hX : 1 <= X0`. WP6.
`habs : (cP+cF+102648)*((Zc+1)*(Y1*Q0)) <= T0` with `T0 = (Z+1)*Q`, `Z = Zc`, `Q = Y1*Q0` (TP3 fields): equality by choice `Q := (cP+cF+102648)*Y1*Q0` (absorb; TP3 `hQ` via `TP5_Qmul` x constant); (iii) arithmetic. `hY1 : 1 <= Y1`: (iii) `TP5Y N = log2 N + 2`.
`hcode, hp1 hp2 hJ1`: `hcode`: (iv) program placement = `Q[i]? = some body`, `body := Ld ;; Rest ..` by definition (rfl-ish; `Sr2lnkraAt` gives `Q[i]? = some body`), with `Ld` `Rest` args from F1/F2. `hp1 hp2` (TP15 `_Lp_p`, TP14 `Lp1/Lp2`: `.p` equalities, (iii) rfl-like), `hJ1` (rfl by defining `J1`).
`hld`: TP16 (loader correctness; blocked by F3).

### A4. `Sr2lnkrtTuAsNU9Hyp` (387 fields) by bucket
* PROLOGUE 49: `sr2lnkrtTuAsTD16_ties` (33 fields, built) + `_hvf_ex` (16 `Hvf` fields); remaining `hnIeq : h.nI = numI`: tie `nTg/nF = numI` NOT derivable from `Ex` (TD16 table). Is it TRUE? the Tu instance has `nI = Y.nInd = nTg/nF` vs `numI` (csr count); TD9 says they differ: so `hnIeq` must be replaced (NU10 `_itm` note: "NO hnIeq; nI <= z.nI").  STOP-AND-ASK item for main if NU9 really needs `h.nI = numI` (false in general).
WP5.
* CFG 9: NU11a `Sr2lnkrtTuAsNU11CfgD`, `sr2lnkrtTuAsNU11_cfg`, `_hZb _hbody _htb _eg_* _er_* _en_*` all `rfl` (built).
* PROGRAM 38: records `*Pr, hPr`, `hStd`, `hb hlib h1 h2`: program-block placement (`AsH_loc_tail`, `sr2lnkrtTuAsH2` locators, `TP14a _loc_*`, `sr2lnkrtTuAsTP14_pr/_rep`, `H3 _tail_pr`) from `hP` over `H`. (iii)/(iv): WP1 (the placement lemmas for the tail stages `_tail_pr j` need `sp.tail` instances = `TS` constructors of AsH4).
* LOADER/PACKAGE 44: `C : Sr2lnkrtTuCtx` (from `Need.Ok`, `Seg`, loader memory), `hsub hS hE hlow hZsp hsp hW hd hEPB hHv hw1.. hpool0 hPool hloc hLnn hLw hmu`, `hz`: WP5 (mixed: `hS hE hlow` are layout inequalities `B0+LayK <= PL1S0 <= ... + Total + 1 <= E` with `E = EDG-1`: (iv) space accounting `E` vs `need.cells` and `c0 d0` choice: SPACE BUDGET LEMMA).
* LAB/NUMERIC/DECODER 224: NU10a (`_dims _nPv _fin_le _psz _sums _itm _off _cols _edge`, taken: `hRB zRB hSB hIB znU htot htotR hS4000 hoff hpj hxW hκW hlW h1W hXb hKb hLb h1b hBb hnT1 hxt hnCR hnCJ hs hwb en_hwb eg_hwb ha1b hc hnl..`), NU11a (`hcls`, `_famOf _FA _ecFT _egFT _HY _wm hA hT hbA hbT hFT hFA hwA hwT hwY hHY`, `_hSm _hfm`).

NU10 NOT DERIVED (and status):
| field | status |
| `hw : 2^w <= Zb` | TRUE if `E >= wo`: `Sr2TightOrd N wo w` gives `2^w <= 32 N^wo`, `wo <= 1` (`sr2bd2_w_le`); need `1 <= E` or `Zc >= 32 N` (`E = sr2lnkraE` numeric: check `E >= 1`; margin claims in SZ9 cover counts only). (iv) small, WP5b. |
| `hpIn hpOut : pl.tt.pIn/pOut <= Zb` | TRUE: `pIn,pOut` = cell addresses of the J-offset tables `<= lim.space`... NOT `<= Zb`; confirm what NU9 needs (count or word): if count, `pIn = pj-offset <= totJ <= Zb` (NU10 `_off` hpj). WP5b. |
| `hrow_hnP : pl.nP <= Zb`, `hnP`, `hnE1 : 1 <= pl.nE` | `nP` = nPv-count: `nP <= nPv <= z.nInv <= Zb` (TRUE, `tight.nInv`); `1 <= nE`: instance with an edge: follows from `nT >= 1`? (NOT derivable if nE = 0; check `Sr2lcPre` / `numR >= 1`; if nE = 0 the writer outputs nothing; then NU9 must be weakened: ASK MAIN). |
| `hK hbK hbv hbS hg` (group key `(tau*numR+v')*numJ+j`) | TRUE but a product of three counts (`nT * numR * numJ`): word bound by `need.word` (F5): `<= Zb^3` and `3`-fold products of `Zb <= poly`. NOT a Zb bound: change NU9 field to `<= lim.word` / provide `need.word >= (Zc*Y1)^3`. If NU9 needs `<= Zb` it is FALSE in general (`Zb ~ N^E`, key ~ `N^{3E}`); report to NU9 owner: replace by word bound (hbS, hbv are address bounds into `lim.space`). |
| `hnB : 128*nE <= word` etc. | TRUE via `need.word` (F5). |
| `hnG htG hWpos hKc` (concrete geometry `1 <= nG`, `1 <= t*G`, `1 <= nktW`, `1 <= Kc`) | TRUE: positivity of the instance (`Sr2LaySpecOK`, `hL`): (iv) small; from `hL`. |
| `hJB hSG hDW` (addresses `<= lim.space`) | TRUE by layout: `Need.Ok.cells` + `jL = PB`; (iv) = SPACE BUDGET LEMMA (WP4). |
| decoder/mask fields (`hRS hF en_hRS en_hF`, `er_N8 = nktNPos`, `hvT hvP hvE`, `sig_NT sig_NP sig_NE`, `hCb`, `ec_hW eg_hW er_hW`, `ec_X er_X en_X`, en facts) | TRUE, mask-builder `Sr2lnkrtTuPfQ` + value ties: (iv) NU11 follow-up, WP5a. |
| `hZa : sr2lcPow SZC1 0 SZN SZE <= Zb` (NEW atom) | TRUE by choosing `Zb := Zc*Y1 >= Zc` with `Zc >= (9C1+100) N^E` (TP5 `_big_ge`): needs `SZC1 <= C` with C := C1+C3+C4 (the TP5 choice). (iii) `TP5_big_ge`. |
Nothing found FALSE. Items needing a decision from main: `hnIeq` (F: `h.nI = numI` is false in general; NU10 already avoids it), the key bounds (must be `word` not `Zb`), `hnE1` (instances with no edge), F1/F2/F3.

## C. WORK PACKAGES (<= 8, self-contained)
WP1 CODE LAYOUT AND PLACEMENT (medium, ~600 lines, deps: TP16 loader; blocks WP2/5): `H := TP17H` (defined here), loader `TP16Ld` with `iE`; define all numerals `c K K2 K3 jFR jPOOL jPB pdiv ppv pFr pB pIB pS pG iDiv iPow iLog M Scr pO Dpv jsIB Lp1 Lp2 J1 fin`; prove `hpd hpp hdiv hpow hlog hcode hp1 hp2 hJ1 hjF hjO hjB hK hFK hOK hBK hK2 hK3 hjK2 hjK3 c0 hzI(consts)`, the Tu-owned `PROGRAM` bucket of NU9 (38) from `Sr2lnkraAt` via TP14a `_loc_*`, `AsH3 _tail_pr`.
WP2 PARAM BLOCK, LOADER MEMORY, Ed POST (medium-large, deps WP1, TP16): `hld` (TP16), `h2 h3 h9 h11 h14 hpa hin hin0 hzS hzI hlE hlU hlN hFRv hPOv hPBv hE hC hT h1 hnF hnP hPA hnI hMt`: read `Seg` cells (`sr2lnkraPar`, `sr2lnkrfPB_vals`), `Sr2lcEdgesLoc` from Ed post, and `TDQTVals` from `Sr2lcPre` csr fields.
WP3 PV EXPRESSION (small-medium, ~300 lines, deps none): choose `ePV`, `Dpv`, `Tpv`; prove `hG hD hspP` (`Sr2lnkrexG` calculus, `PeExG`), `Tpv <= polylog` for `TP4Tpro`.
WP4 WORD/SPACE/DEPTH NEED (large, ~500 lines, deps WP2 data defs): define `need eta ps` (`polyBound`), `c0 d0`, `N0`; prove every (W) and (S) field and `hd hd4 hsw hwL ...`, the SPACE BUDGET LEMMA (`E = EDG-1 >= TUP-region`: `bnd_tu > bnd_ed + layout + 16 nT + 1`; `hS hE hlow hZsp hsp hW hEPB hJB hSG hDW`), `PolyNeedN` (`hneed`), `hnB hnG ..` positivity.
WP5 NU9 HYPOTHESIS ASSEMBLY (largest, split 5a/5b): 5a = LAB/NUMERIC/DECODER decoder side (NU11 follow-ups: mask `hRS hF`, value ties, `ec_/eg_/er_/en_` word bounds) ; 5b = SZ9/LOADER/PACKAGE (`SZ` from `sr2lnkrtTuAsSZI_all`, `hZ0 hZ1 hZ0c hZa`, `hnEd hnGb hNpos hnIz`, `C : Sr2lnkrtTuCtx`, `hw hpIn hpOut hnP hnE1 hrow_hnP`, `hnIeq`-decision), PROLOGUE via `TD16_ties` + `_hvf_ex`; output `TL.num := sr2lnkrtTuAsNU9_num Hyp`, `hTie`.
WP6 TIME AND COUNTS (medium, ~500 lines, deps WP3 `Tpv`, WP5 counts): `BC` (`TP5_counts`, `_logZ`), `TM` (combine TT1a/TT1b/TW2b/TP6 `_ib _hB _hFin`), `habs`, `hY1`, `Ysz` choice including `Ted`/`Tld` envelope; the TP3 Parts fields `Z Q hZ hQ`.
WP7 BACK END (medium, deps WP5 pl): `BE` via TP6 `_hfin`: `fl`, `jsBe`, `tgt`, `Sr2lnkrtTuBeIn`, `hpost` (`Sr2TupMemLoc`, `TEND <= TUP + bnd`).
WP8 STAGE MEMORY INVARIANTS (medium, deps TP14 `hFr hB`, WP1): predicates `Mfr Mb Mt Mu`, `hMfr hMb hMt hMu hspO hIB hqV..` (IB stage `Meets` from `sr2lnkrtTuAsG3_itm`, `Tib` via TP6 `_ib`), `Ext PB D B0 E`, `ChACHolds done0`.
Final assembly (after WPs), statement `sr2lnkra_tu_done_of (hom : Sr2lnkxOmOK L nc om)`: `Sr2lnkrtTuAsTP3Parts` instance (`body := Ld ;; Rest ..`, `H`, `c0 d0 need hneed N0 Z := Zc Q := Y1*Q0'*cst`, `meets` = intro binders, build `Res`, `TP15_meets`), then `sr2lnkra_tu_of_parts`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

/-! ### (B) Layer 1: the instance data records, with `rfl` ties -/

/-- The `q` record of the prologue, from the instance sizes and the loader-read addresses. -/
def sr2lnkrtTuAsTP17q (B0 : ℕ) (z : Sr2lnkrtTuSz) (numR numJ nF Kc PA nTg TS EO EI ED LO LV PH psEIc lvN nGc Wc nIc : ℕ) :
    Sr2lnkrtTuAsTDQTIn where
  numR := numR
  numJ := numJ
  nI := nTg / nF
  nT := z.nT
  nE := z.nE
  Kc := Kc
  PA := PA
  End := sr2lnkrtTuLayEnd B0 z
  OJ := sr2lnkrtTuLayOJ B0 z
  JOF := sr2lnkrtTuLayJOF B0 z
  VOF := sr2lnkrtTuLayVOF B0 z
  RCL := sr2lnkrtTuLayRCL B0 z
  TS := TS
  EO := EO
  EI := EI
  ED := ED
  LO := LO
  LV := LV
  PH := PH
  psEIc := psEIc
  lvN := lvN
  nGc := nGc
  Wc := Wc
  nTg := nTg
  nIc := nIc

/-- The `u` record of the IB/tail stage. -/
def sr2lnkrtTuAsTP17u (q : Sr2lnkrtTuAsTDQTIn) (FiIB : ℕ) : Sr2lnkrtTuAsTDQUIn :=
  ⟨q.nTg, q.nI, q.nT, q.nE, q.nGc, q.sigA, q.ibA, FiIB, q.lamB⟩


/-- The size record of the instance (TP5/SZ9 convention: `nI := nTg/nF`, `nMK := nF*nI`). -/
def sr2lnkrtTuAsTP17z {numR numJ nPv : ℕ} (lab : Sr2ltmLab numR numJ nPv) (cn : ℕ → ℕ)
    (nE nB nF numJ' nP PA nTg : ℕ) : Sr2lnkrtTuSz :=
  sr2lnkrtTuAsPSz lab cn nE nB (nTg / nF) nF numJ' nP PA nTg

section ties
variable {numR numJ nPv : ℕ} (lab : Sr2ltmLab numR numJ nPv) (cn : ℕ → ℕ)
  (nE nB nF numJ' nP PA nTg : ℕ)

/-- The `z`-ties of `Sr2lnkrtTuAsTP15Pro` (`hz1 hz2 hz3 hz7 hz8 hz9 hzg`), all definitional. -/
theorem sr2lnkrtTuAsTP17_zties :
    (sr2lnkrtTuAsTP17z lab cn nE nB nF numJ' nP PA nTg).nT = lab.nT ∧
    (sr2lnkrtTuAsTP17z lab cn nE nB nF numJ' nP PA nTg).nE = nE ∧
    (sr2lnkrtTuAsTP17z lab cn nE nB nF numJ' nP PA nTg).nW = 3 * nB ∧
    (sr2lnkrtTuAsTP17z lab cn nE nB nF numJ' nP PA nTg).nInv = (numJ' / nP + 1) * PA ∧
    (sr2lnkrtTuAsTP17z lab cn nE nB nF numJ' nP PA nTg).nI = nTg / nF ∧
    (sr2lnkrtTuAsTP17z lab cn nE nB nF numJ' nP PA nTg).nMK = nF * (nTg / nF) ∧
    (sr2lnkrtTuAsTP17z lab cn nE nB nF numJ' nP PA nTg).nTg = nTg :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ties



/-! ### F1/F2: the combined helper list -/

/-- Combined `H`: embedded Ed body and helpers, the (shifted) TP15 block, then `pdiv`, `ppv`. -/
def sr2lnkrtTuAsTP17H (Eb : Stmt) (HE : List Stmt) (sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) (pdivB ppvB : Stmt) : List Stmt :=
  Eb :: (HE ++ (sr2lnkrtTuAsTP15H sp (hb + 1 + HE.length) ++ [pdivB, ppvB]))

theorem sr2lnkrtTuAsTP17_get {α : Type} (e a b : α) (HE A : List α) :
    (e :: (HE ++ (A ++ [a, b])))[0]? = some e ∧
    (∀ j < HE.length, (e :: (HE ++ (A ++ [a, b])))[1 + j]? = HE[j]?) ∧
    (∀ j < A.length, (e :: (HE ++ (A ++ [a, b])))[1 + HE.length + j]? = A[j]?) ∧
    (e :: (HE ++ (A ++ [a, b])))[1 + HE.length + A.length]? = some a ∧
    (e :: (HE ++ (A ++ [a, b])))[1 + HE.length + A.length + 1]? = some b := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [Nat.add_comm, List.getElem?_cons_succ, List.getElem?_append_left hj]
  · intro j hj
    rw [show 1 + HE.length + j = (HE.length + j) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hj]
  · rw [show 1 + HE.length + A.length = (HE.length + A.length) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by omega), show HE.length + A.length - HE.length = A.length by omega,
      List.getElem?_append_right (by omega)]
    simp
  · rw [show 1 + HE.length + A.length + 1 = (HE.length + A.length + 1) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by omega), show HE.length + A.length + 1 - HE.length = A.length + 1 by omega,
      List.getElem?_append_right (by omega)]
    simp

/-- Locations from the placement of the whole list. -/
theorem sr2lnkrtTuAsTP17_loc {P : Program} {Eb pdivB ppvB : Stmt} {HE : List Stmt} {sp : Sr2lnkrtTuAsHSpec} {hb : ℕ}
    (hP : ∀ j < (sr2lnkrtTuAsTP17H Eb HE sp hb pdivB ppvB).length,
      P[hb + j]? = (sr2lnkrtTuAsTP17H Eb HE sp hb pdivB ppvB)[j]?) :
    P[hb]? = some Eb ∧ (∀ j < HE.length, P[hb + 1 + j]? = HE[j]?) ∧
    (∀ j < (sr2lnkrtTuAsTP15H sp (hb + 1 + HE.length)).length,
      P[(hb + 1 + HE.length) + j]? = (sr2lnkrtTuAsTP15H sp (hb + 1 + HE.length))[j]?) ∧
    P[hb + 1 + HE.length + (sr2lnkrtTuAsTP15H sp (hb + 1 + HE.length)).length]? = some pdivB ∧
    P[hb + 1 + HE.length + (sr2lnkrtTuAsTP15H sp (hb + 1 + HE.length)).length + 1]? = some ppvB := by
  have hl : (sr2lnkrtTuAsTP17H Eb HE sp hb pdivB ppvB).length =
      1 + HE.length + (sr2lnkrtTuAsTP15H sp (hb + 1 + HE.length)).length + 2 := by
    simp [sr2lnkrtTuAsTP17H]; omega
  obtain ⟨g0, g1, g2, g3, g4⟩ := sr2lnkrtTuAsTP17_get Eb pdivB ppvB HE (sr2lnkrtTuAsTP15H sp (hb + 1 + HE.length))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := hP 0 (by omega); rw [Nat.add_zero] at this; rw [this]; exact g0
  · intro j hj
    have := hP (1 + j) (by omega)
    rw [show hb + 1 + j = hb + (1 + j) by omega, this]; exact g1 j hj
  · intro j hj
    have := hP (1 + HE.length + j) (by omega)
    rw [show hb + 1 + HE.length + j = hb + (1 + HE.length + j) by omega, this]; exact g2 j hj
  · have := hP (1 + HE.length + (sr2lnkrtTuAsTP15H sp (hb + 1 + HE.length)).length) (by omega)
    rw [show hb + 1 + HE.length + (sr2lnkrtTuAsTP15H sp (hb + 1 + HE.length)).length =
      hb + (1 + HE.length + (sr2lnkrtTuAsTP15H sp (hb + 1 + HE.length)).length) by omega, this]; exact g3
  · have := hP (1 + HE.length + (sr2lnkrtTuAsTP15H sp (hb + 1 + HE.length)).length + 1) (by omega)
    rw [show hb + 1 + HE.length + (sr2lnkrtTuAsTP15H sp (hb + 1 + HE.length)).length + 1 =
      hb + (1 + HE.length + (sr2lnkrtTuAsTP15H sp (hb + 1 + HE.length)).length + 1) by omega, this]; exact g4

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# WP1a: the numerals of the Tu run (code layout), `ModSr2LayNestedKindRamTuAsWP1a`

Prefix `sr2lnkrtTuAsWP1`. Agent WP1, 2026-12-24. All names are stable; everything is a plain `def` of the loader/layout parameters, so ties are `rfl`/`omega`.

Parameters: `ne = es.length`, `hT` = the TP15H base (`hT = hb + 1 + HE.length`, `hb` = index of `QE.body` = `iE`), `tsz = sr2lnkrtTuAsHTailSz sp.tail`, `nl` (libraries `iLog = nl, iDiv = nl+1, iPow = nl+2`), `nb = L.nb`.
* frame: `c = 18 + ne` (`17 + ne < c`: the last arg local `jL = 17 + ne` is below the local frame), `sb = c + 170` (loader save block `[sb, sb+np)`, `>= c + 163`),
  `K = K2 = K3 = c + 170` (the flat constant blocks `K + 16 i + f` of TD12/TP12/TP13B sets; they are written after the loader, `K >= c+170`).
* `jFR = 14`, `jPOOL = 12`, `jPB = 17 + ne` (= `jL`, the last argument local = `PB`).
* procedure indices: `pFr = hT + 61`, `pB = hT + 77`, `pO = hT + 74` (the `pO` of the B chain, slot 13), `pIB = NU1P hT 8` (the IB = `pl.ibP` stage, tail block 8; the prologue calls it before the tail),
  `pS = NU1P hT 26` (sort), `pG = NU1P hT 32` (scatter), `pdiv = hT + 100 + tsz`, `ppv = pdiv + 1`.
* `M = sr2lnkrmM nb`, `Scr = jL + np` (data), `Dpv = 3 + sr2lnkrexDep ePV` (WP3's `ePV`; `hD` is `le_rfl`), `Lp1 = Lp hT 0 26`, `Lp2 = Lp hT 27 5` (dummy placed lists with `.p = NU1P hT j`),
  `J1 = TD11J .. (KdL1 h pl) 0` (so `hJ1` is `rfl`), `fin = call pBe aBe`.
OPEN: `jsIB` (the IB call = tail stage 8 of kind `pk`: `[A, n, H, PB, A, X, Y]` with `n = nT + 1`; the QTSets block sets no local holding `nT + 1`): to be decided with WP8.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

def sr2lnkrtTuAsWP1c (ne : ℕ) : ℕ := 18 + ne
def sr2lnkrtTuAsWP1sb (ne : ℕ) : ℕ := sr2lnkrtTuAsWP1c ne + 170
def sr2lnkrtTuAsWP1K (ne : ℕ) : ℕ := sr2lnkrtTuAsWP1c ne + 170
def sr2lnkrtTuAsWP1K2 (ne : ℕ) : ℕ := sr2lnkrtTuAsWP1c ne + 170
def sr2lnkrtTuAsWP1K3 (ne : ℕ) : ℕ := sr2lnkrtTuAsWP1c ne + 170
def sr2lnkrtTuAsWP1jFR : ℕ := 14
def sr2lnkrtTuAsWP1jPOOL : ℕ := 12
def sr2lnkrtTuAsWP1jPB (ne : ℕ) : ℕ := 17 + ne
def sr2lnkrtTuAsWP1pFr (hT : ℕ) : ℕ := hT + 61
def sr2lnkrtTuAsWP1pB (hT : ℕ) : ℕ := hT + 77
def sr2lnkrtTuAsWP1pIB (hT : ℕ) : ℕ := sr2lnkrtTuAsNU1P hT 8
def sr2lnkrtTuAsWP1pS (hT : ℕ) : ℕ := sr2lnkrtTuAsNU1pS hT
def sr2lnkrtTuAsWP1pG (hT : ℕ) : ℕ := sr2lnkrtTuAsNU1pG hT
def sr2lnkrtTuAsWP1pdiv (hT tsz : ℕ) : ℕ := hT + 100 + tsz
def sr2lnkrtTuAsWP1ppv (hT tsz : ℕ) : ℕ := hT + 100 + tsz + 1

/-- Dummy placed stage records `j = lo, .., lo+n-1` of the tail list (only `.p = NU1P hT j` is meaningful). -/
def sr2lnkrtTuAsWP1Lp (hT lo n : ℕ) : List Sr2lnkrtTuChAStg :=
  (List.range' lo n).map fun j => ⟨sr2lnkrtTuAsNU1P hT j, 0, 0, 0, [], fun _ => 0, 0⟩

def sr2lnkrtTuAsWP1Lp1 (hT : ℕ) : List Sr2lnkrtTuChAStg := sr2lnkrtTuAsWP1Lp hT 0 26
def sr2lnkrtTuAsWP1Lp2 (hT : ℕ) : List Sr2lnkrtTuChAStg := sr2lnkrtTuAsWP1Lp hT 27 5

def sr2lnkrtTuAsWP1J1 {numR numJ nPv : ℕ} (c jFR jPOOL jPB K : ℕ) (h : Sr2lnkrtTuHv)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) : List (List ℕ) :=
  sr2lnkrtTuAsTD11J c jFR jPOOL jPB K (sr2lnkrtTuAsTD11KdL1 h pl) 0





theorem sr2lnkrtTuAsWP1_c0 (ne : ℕ) : 0 < sr2lnkrtTuAsWP1c ne := by simp [sr2lnkrtTuAsWP1c]



theorem sr2lnkrtTuAsWP1_hjF (ne : ℕ) : 0 < sr2lnkrtTuAsWP1jFR ∧
    (sr2lnkrtTuAsWP1jFR < sr2lnkrtTuAsWP1c ne ∨ sr2lnkrtTuAsWP1c ne + 170 ≤ sr2lnkrtTuAsWP1jFR) := by
  simp [sr2lnkrtTuAsWP1jFR, sr2lnkrtTuAsWP1c]; omega

theorem sr2lnkrtTuAsWP1_hjO (ne : ℕ) : 0 < sr2lnkrtTuAsWP1jPOOL ∧
    (sr2lnkrtTuAsWP1jPOOL < sr2lnkrtTuAsWP1c ne ∨ sr2lnkrtTuAsWP1c ne + 170 ≤ sr2lnkrtTuAsWP1jPOOL) := by
  simp [sr2lnkrtTuAsWP1jPOOL, sr2lnkrtTuAsWP1c]; omega

theorem sr2lnkrtTuAsWP1_hjB (ne : ℕ) : 0 < sr2lnkrtTuAsWP1jPB ne ∧
    (sr2lnkrtTuAsWP1jPB ne < sr2lnkrtTuAsWP1c ne ∨ sr2lnkrtTuAsWP1c ne + 170 ≤ sr2lnkrtTuAsWP1jPB ne) := by
  simp [sr2lnkrtTuAsWP1jPB, sr2lnkrtTuAsWP1c]

theorem sr2lnkrtTuAsWP1_hK (ne : ℕ) : sr2lnkrtTuAsWP1c ne + 170 ≤ sr2lnkrtTuAsWP1K ne := le_rfl
theorem sr2lnkrtTuAsWP1_hK2 (ne : ℕ) : sr2lnkrtTuAsWP1c ne + 170 ≤ sr2lnkrtTuAsWP1K2 ne := le_rfl
theorem sr2lnkrtTuAsWP1_hK3 (ne : ℕ) : sr2lnkrtTuAsWP1c ne + 170 ≤ sr2lnkrtTuAsWP1K3 ne := le_rfl

theorem sr2lnkrtTuAsWP1_hFK (ne : ℕ) : sr2lnkrtTuAsWP1jFR < sr2lnkrtTuAsWP1K ne := by
  simp [sr2lnkrtTuAsWP1jFR, sr2lnkrtTuAsWP1K, sr2lnkrtTuAsWP1c]
theorem sr2lnkrtTuAsWP1_hOK (ne : ℕ) : sr2lnkrtTuAsWP1jPOOL < sr2lnkrtTuAsWP1K ne := by
  simp [sr2lnkrtTuAsWP1jPOOL, sr2lnkrtTuAsWP1K, sr2lnkrtTuAsWP1c]
theorem sr2lnkrtTuAsWP1_hBK (ne : ℕ) : sr2lnkrtTuAsWP1jPB ne < sr2lnkrtTuAsWP1K ne := by
  simp [sr2lnkrtTuAsWP1jPB, sr2lnkrtTuAsWP1K, sr2lnkrtTuAsWP1c]; omega

theorem sr2lnkrtTuAsWP1_hjK2 (ne : ℕ) : sr2lnkrtTuAsWP1jFR < sr2lnkrtTuAsWP1K2 ne ∧
    sr2lnkrtTuAsWP1jPOOL < sr2lnkrtTuAsWP1K2 ne ∧ sr2lnkrtTuAsWP1jPB ne < sr2lnkrtTuAsWP1K2 ne := by
  simp [sr2lnkrtTuAsWP1jFR, sr2lnkrtTuAsWP1jPOOL, sr2lnkrtTuAsWP1jPB, sr2lnkrtTuAsWP1K2, sr2lnkrtTuAsWP1c]; omega

theorem sr2lnkrtTuAsWP1_hjK3 (ne : ℕ) : sr2lnkrtTuAsWP1jFR < sr2lnkrtTuAsWP1K3 ne ∧
    sr2lnkrtTuAsWP1jPOOL < sr2lnkrtTuAsWP1K3 ne ∧ sr2lnkrtTuAsWP1jPB ne < sr2lnkrtTuAsWP1K3 ne := by
  simp [sr2lnkrtTuAsWP1jFR, sr2lnkrtTuAsWP1jPOOL, sr2lnkrtTuAsWP1jPB, sr2lnkrtTuAsWP1K3, sr2lnkrtTuAsWP1c]; omega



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
# WP3b: the PV expression `ePV`, `Dpv`, `Tpv` and `hG hD hspP` (`ModSr2LayNestedKindRamTuAsWP3b`)

Prefix `sr2lnkrtTuAsWP3`. Agent WP3, 2026-12-24.

## Statements
* `sr2lnkrtTuAsWP3E L nc : Sr2lnkrexE` (`ePV`): N-uniform code (depends only on `L nc`). Env `[P, t, Scr]` is extended by four zero
  lets (levels 3..6), then `P` (7), `t` (8), `Kc := mem[P + (M+3)]` (9) (the levels `lP lt lK = 7 8 9` of `sr2lnkreΛ`), then
  `sr2lnkrtEdSgPV (sr2lnkreFV L nc) (sr2lnkreΛ L) 10` = product of the V-radix list.
* `sr2lnkrtTuAsWP3Dpv := 23` and `sr2lnkrtTuAsWP3_hD : 3 + sr2lnkrexDep (E L nc) <= 23`.
* `sr2lnkrtTuAsWP3Tpv L nc t Kc wm := sr2lnkrfdPvT FV Λ t Kc wm + 300`.
* `sr2lnkrtTuAsWP3_hG`: the `hG` field of `Sr2lnkrtTuAsTP15Pro` with `PV := (FV.bs Λ t Kc ks).prod` (`= Γ.PV t` by `rfl` after
  `hbV` as in EdDn13a), `Dpv := 23`, `Tpv := WP3Tpv`. Hypotheses: memory cells below `Scr` (`Kc` at `P+(M+3)`, `ks g` at
  `P+(M+32+g)`), `P + (M+32) + L.nb <= Scr <= lim.space <= lim.word`, `ks g <= Kc`, `0 < Kc`, `Sr2lnkrfdPvB lim.word FV Λ t Kc ks wm`
  (word bound `B.hW`, widths `B.hw`).
* `sr2lnkrtTuAsWP3_hspP` is the numeral fact `Scr + 23 <= lim.space` (from `Need.cells`, WP4).
* `sr2lnkrtTuAsWP3_Tpv_le`: `n, wm, len <= Y -> Tpv <= 3000 (Y+1)^2` with `n = t G Kc nk`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE Light

/-- **`ePV`**. -/
def sr2lnkrtTuAsWP3E (L : Sr2LaySpec) (nc : ℕ) : Sr2lnkrexE :=
  .lett (.c 0) (.lett (.c 0) (.lett (.c 0) (.lett (.c 0) (.lett (.v 0) (.lett (.v 1)
    (.lett (.ld (.add (.v 0) (.c (sr2lnkrmM L.nb + 3))))
      (sr2lnkrtEdSgPV (sr2lnkreFV L nc) (sr2lnkreΛ L) 10)))))))

/-- `Dpv`. -/
def sr2lnkrtTuAsWP3Dpv : ℕ := 23

theorem sr2lnkrtTuAsWP3_hD (L : Sr2LaySpec) (nc : ℕ) :
    3 + sr2lnkrexDep (sr2lnkrtTuAsWP3E L nc) ≤ sr2lnkrtTuAsWP3Dpv := by
  unfold sr2lnkrtTuAsWP3Dpv
  have : sr2lnkrexDep (sr2lnkrtTuAsWP3E L nc) ≤ 20 := by
    simp [sr2lnkrtTuAsWP3E, sr2lnkrexDep, sr2lnkrtEdSgPV, sr2lnkrexrR, sr2lnkrexmMd, Sr2lnkrexrL.nE]
  omega

/-- `Tpv`. -/
def sr2lnkrtTuAsWP3Tpv (L : Sr2LaySpec) (nc t Kc wm : ℕ) : ℕ :=
  sr2lnkrfdPvT (sr2lnkreFV L nc) (sr2lnkreΛ L) t Kc wm + 300

/-- `Tpv` is quadratic in the sizes. -/
theorem sr2lnkrtTuAsWP3_Tpv_le (L : Sr2LaySpec) (nc t Kc wm Y : ℕ)
    (hn' : t * (sr2lnkreΛ L).G * Kc * (sr2lnkreFV L nc).nk ≤ Y)
    (hw : wm ≤ Y) (hl : (sr2lnkreFV L nc).wl.length ≤ Y) :
    sr2lnkrtTuAsWP3Tpv L nc t Kc wm ≤ 3000 * (Y + 1) ^ 2 := by
  unfold sr2lnkrtTuAsWP3Tpv sr2lnkrfdPvT sr2lnkrtEdSgPVT sr2lnkrexrTR
  generalize t * (sr2lnkreΛ L).G * Kc * (sr2lnkreFV L nc).nk = n at hn' ⊢
  generalize (sr2lnkreFV L nc).wl.length = len at hl ⊢
  have h1 : n * (2000 + 200 * n + 30 * wm + 15 * len + 100) ≤ Y * (2100 + 245 * Y) :=
    Nat.mul_le_mul hn' (by omega)
  nlinarith

/-- `PV` of the stage is the geometry's `PV t` (as in EdDn13a). -/
theorem sr2lnkrtTuAsWP3_pv_eq {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
    (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ) (t : ℕ) :
    ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod =
      (sr2lnkreΓ hk hL nc om η N es).PV t := by
  have hbV := sr2lnkre_FV_bs hk hL nc om η N es t
  rw [hbV]; rfl

namespace Sr2lnkrexG

open Sr2lnkrexG

/-- **`hG`**. -/
theorem sr2lnkrtTuAsWP3_hG {L : Sr2LaySpec} {nc : ℕ} {lim : Limits} {μ : ℕ → ℤ} {P t Kc Scr wm : ℕ}
    {ks : ℕ → ℕ}
    (h3 : μ (P + (sr2lnkrmM L.nb + 3)) = Kc)
    (hks : ∀ g < L.nb, μ (P + (sr2lnkrmM L.nb + 32 + g)) = ks g)
    (hksle : ∀ g < L.nb, ks g ≤ Kc) (hKc : 0 < Kc)
    (hS : P + (sr2lnkrmM L.nb + 32) + L.nb ≤ Scr) (hSp : Scr ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (B : Sr2lnkrfdPvB lim.word (sr2lnkreFV L nc) (sr2lnkreΛ L) t Kc ks wm) :
    ∀ μ'' : ℕ → ℤ, (∀ a < Scr, μ'' a = μ a) →
      Sr2lnkrexG lim.word lim.space Scr sr2lnkrtTuAsWP3Dpv (sr2lnkrtEdIn Scr [(P : ℤ), t, Scr] μ'')
        (sr2lnkrtTuAsWP3E L nc) [P, t, Scr] ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod
        (sr2lnkrtTuAsWP3Tpv L nc t Kc wm) := by
  intro μ'' hμ
  set ν := sr2lnkrtEdIn Scr [(P : ℤ), t, Scr] μ'' with hν
  have hνa : ∀ a < Scr, ν a = μ a := by
    intro a ha
    simp only [hν, sr2lnkrtEdIn, sr2lnkrtEdInN]
    rw [if_neg (by omega), hμ a ha]
  have hW := B.hW
  have hWn : ∀ a : ℕ, a ≤ sr2lnkrexrB (t * (sr2lnkreΛ L).G * Kc * (sr2lnkreFV L nc).nk) Kc (sr2lnkreΛ L).G
      (sr2lnkreFV L nc).nk (sr2lnkreFV L nc).wl.length wm + t * (sr2lnkreΛ L).G * Kc * (sr2lnkreFV L nc).nk +
      t * (sr2lnkreΛ L).G * Kc + t * (sr2lnkreΛ L).G + t +
      ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) t Kc ks).prod → (a : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hW
  have hSW : ∀ a : ℕ, a ≤ lim.space → (a : ℤ) ≤ lim.word := fun a ha => le_trans (by exact_mod_cast ha) hsw
  have hGG : (sr2lnkreΛ L).G = L.nb := rfl
  have hlP : (sr2lnkreΛ L).lP = 7 := rfl
  have hlt : (sr2lnkreΛ L).lt = 8 := rfl
  have hlK : (sr2lnkreΛ L).lK = 9 := rfl
  have hKO : (sr2lnkreΛ L).kOff = sr2lnkrmM L.nb + 32 := rfl
  have hB0 : sr2lnkrexrB (t * (sr2lnkreΛ L).G * Kc * (sr2lnkreFV L nc).nk) Kc (sr2lnkreΛ L).G
      (sr2lnkreFV L nc).nk (sr2lnkreFV L nc).wl.length wm ≥ Kc + 8 := by
    unfold sr2lnkrexrB; generalize 2 ^ wm = p; omega
  have hKW : (Kc : ℤ) ≤ lim.word := hWn Kc (by omega)
  have htW : (t : ℤ) ≤ lim.word := hWn t (by omega)
  have h0W : (0 : ℤ) ≤ lim.word := hWn 0 (by omega)
  have hPS : P < Scr := by omega
  have hPW : (P : ℤ) ≤ lim.word := hSW P (by omega)
  have hcell : ν (P + (sr2lnkrmM L.nb + 3)) = Kc := by rw [hνa _ (by omega)]; exact h3
  unfold sr2lnkrtTuAsWP3E
  have g1 : Sr2lnkrexG lim.word lim.space Scr sr2lnkrtTuAsWP3Dpv ν (.c 0) [P, t, Scr] 0 10 := c h0W
  have g2 : Sr2lnkrexG lim.word lim.space Scr sr2lnkrtTuAsWP3Dpv ν (.c 0) ([P, t, Scr] ++ [0]) 0 10 := c h0W
  have g3 : Sr2lnkrexG lim.word lim.space Scr sr2lnkrtTuAsWP3Dpv ν (.c 0) ([P, t, Scr] ++ [0] ++ [0]) 0 10 := c h0W
  have g4 : Sr2lnkrexG lim.word lim.space Scr sr2lnkrtTuAsWP3Dpv ν (.c 0) ([P, t, Scr] ++ [0] ++ [0] ++ [0]) 0 10 :=
    c h0W
  have g5 : Sr2lnkrexG lim.word lim.space Scr sr2lnkrtTuAsWP3Dpv ν (.v 0)
      ([P, t, Scr] ++ [0] ++ [0] ++ [0] ++ [0]) P 15 := vat (by simp) (by simp) hPW
  have g6 : Sr2lnkrexG lim.word lim.space Scr sr2lnkrtTuAsWP3Dpv ν (.v 1)
      ([P, t, Scr] ++ [0] ++ [0] ++ [0] ++ [0] ++ [P]) t 15 := vat (by simp) (by simp) htW
  have g7a : Sr2lnkrexG lim.word lim.space Scr sr2lnkrtTuAsWP3Dpv ν (.v 0)
      ([P, t, Scr] ++ [0] ++ [0] ++ [0] ++ [0] ++ [P] ++ [t]) P 15 := vat (by simp) (by simp) hPW
  have g7b : Sr2lnkrexG lim.word lim.space Scr sr2lnkrtTuAsWP3Dpv ν (.c (sr2lnkrmM L.nb + 3))
      ([P, t, Scr] ++ [0] ++ [0] ++ [0] ++ [0] ++ [P] ++ [t]) (sr2lnkrmM L.nb + 3) 10 :=
    c (hSW _ (by omega))
  have g7 : Sr2lnkrexG lim.word lim.space Scr sr2lnkrtTuAsWP3Dpv ν
      (.ld (.add (.v 0) (.c (sr2lnkrmM L.nb + 3))))
      ([P, t, Scr] ++ [0] ++ [0] ++ [0] ++ [0] ++ [P] ++ [t]) Kc _ :=
    ldv (add g7a g7b (hSW _ (by omega))) (by omega) (Or.inl (by omega)) hcell hKW
  have H : Sr2lnkrwp3H (sr2lnkreΛ L) lim.word lim.space Scr sr2lnkrtTuAsWP3Dpv ν
      ([P, t, Scr] ++ [0] ++ [0] ++ [0] ++ [0] ++ [P] ++ [t] ++ [Kc]) P t Kc ks := {
    lP := by rw [hlP]; simp
    lt := by rw [hlt]; simp
    lK := by rw [hlK]; simp
    vP := by rw [hlP]; simp
    vt := by rw [hlt]; simp
    vK := by rw [hlK]; simp
    hks := fun g hg => by
      rw [hνa _ (by rw [hGG] at hg; show P + (sr2lnkrmM L.nb + 32 + g) < Scr; omega)]
      have := hks g hg
      simpa [sr2lnkreΛ, Nat.add_assoc] using this
    kS := by show P + (sr2lnkrmM L.nb + 32) + L.nb ≤ lim.space; omega
    kB := by show P + (sr2lnkrmM L.nb + 32) + L.nb ≤ Scr; omega
    Kc0 := hKc
    ksle := fun g hg => hksle g hg
    SW := hsw }
  have pv := sr2lnkrwp3_pv (F := sr2lnkreFV L nc) (Λ := sr2lnkreΛ L) H (ℓ := 10) (wm := wm)
    (by simp) B.hw B.hW
  have all := lett g1 (lett g2 (lett g3 (lett g4 (lett g5 (lett g6 (lett g7 pv))))))
  refine all.mono ?_
  unfold sr2lnkrtTuAsWP3Tpv sr2lnkrfdPvT
  omega

end Sr2lnkrexG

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
# ASM-C j: the ID cells after chain B (`ModSr2LayNestedKindRamTuAsASMCj`)

`sr2lnkrtTuAsASMC_hID3`: from the chain-B frame `ASMCFr PB B0 z μ2 μ3` and the ID cells at `μ2` (`Sr2lnkrtTuAsASMCID`) to the ID cells at `μ3`
(the hypothesis `hID` of `sr2lnkrtTuAsNU1_holds`). Needs `ChAE B0 z ≤ PB`.
-/

set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsASMC_hID3 {PB B0 : ℕ} {z : Sr2lnkrtTuSz} {μ2 μ3 : ℕ → ℤ}
    (hEPB : sr2lnkrtTuChAE B0 z ≤ PB) (hF : sr2lnkrtTuAsASMCFr PB B0 z μ2 μ3)
    (hI : ∀ c ≤ z.nT, μ2 (sr2lnkrtTuChAID B0 z + c) = (c : ℤ)) :
    ∀ c ≤ z.nT, μ3 (sr2lnkrtTuChAID B0 z + c) = (c : ℤ) := by
  intro c hc
  have lay := sr2lnkrtTuLay_mono B0 z
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩ := lay
  have hE := sr2lnkrtTuChAE_eq B0 z
  have eON : sr2lnkrtTuChAID B0 z = sr2lnkrtTuLayDWE B0 z + z.nE * z.nW := rfl
  have eRCL : sr2lnkrtTuLayRCL B0 z = sr2lnkrtTuLayMKX B0 z + z.nMK := rfl
  have eCk : sr2lnkrtTuLayCk B0 z = sr2lnkrtTuLayCx B0 z + z.nT := rfl
  have eCb : sr2lnkrtTuLayCb B0 z = sr2lnkrtTuLayCk B0 z + z.nT := rfl
  have eCl : sr2lnkrtTuLayCl B0 z = sr2lnkrtTuLayCb B0 z + z.nT := rfl
  have eCd : sr2lnkrtTuLayCd B0 z = sr2lnkrtTuLayCl B0 z + z.nT := rfl
  have eCk1 : sr2lnkrtTuLayCk1 B0 z = sr2lnkrtTuLayCd B0 z + z.nT := rfl
  have eCR : sr2lnkrtTuChACR B0 z = sr2lnkrtTuChAID B0 z + (z.nT + 1) := rfl
  have eCN : sr2lnkrtTuChACN B0 z = sr2lnkrtTuChACR B0 z + z.nT := rfl
  have eCJ : sr2lnkrtTuChACJ B0 z = sr2lnkrtTuChACN B0 z + z.nT := rfl
  have eONES : sr2lnkrtTuChAONES B0 z = sr2lnkrtTuChACJ B0 z + z.nT := rfl
  have hCJE : sr2lnkrtTuChAONES B0 z + (z.nT + 1) = sr2lnkrtTuLayWB B0 z := by
    simp only [sr2lnkrtTuChAONES, sr2lnkrtTuChACJ, sr2lnkrtTuChACN, sr2lnkrtTuChACR, sr2lnkrtTuChAID, sr2lnkrtTuLayWB]; ring
  have hEnd : sr2lnkrtTuLayWB B0 z ≤ sr2lnkrtTuLayEnd B0 z := by
    have := m8; have := m9; have := m10; have := m11; have := m12; have := m13; have := m14; have := m15
    omega
  rw [hF (sr2lnkrtTuChAID B0 z + c) (by omega) (by omega) (Or.inl (by omega))]
  exact hI c hc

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
# ASM bucket G, part b: `gap_rest` (`ModSr2LayNestedKindRamTuAsASMGb`)

Prefix `sr2lnkrtTuAsASMG`. Agent G, 2026-12-24.

`sr2lnkrtTuAsASMG_rest_core` : for a `WP1cRes` `SY` with the numeral pins of `gap_rest` AND three EXTRA pins (see below),
`sr2lnkrtTuAsASMRestOf SY = sr2lnkrtTuAsASMGRestC W0 G0 m nb hT tsz` (explicit, N-free).
`sr2lnkrtTuAsASMG_rest` is the `∃ R` form of `gap_rest` (same binders as ASMa plus the pins `hW hq1 hq2`; `spf` replaces `Classical.choose gap_sp`).

## EXTRA PINS (the statement of `gap_rest` is NOT provable without them: `Wc`, `q.Wc`, `q.nGc` are free numerals of the record, only bounded by `lim.word`)
`SY.Wc = W0`, `SY.q.Wc = W0`, `SY.q.nGc = G0`, `SY.pO = pO0` (= `L.np - 1`, the POPULATION index, NOT a program index) (`u.nGc = q.nGc` is `PR.hu`), with `W0 = Γ.nktW`, `G0 = pl.sig.nG` family constants (functions of `(L, nc)`).
The assembler's `gap_res` BUILDS `SY` so it sets these fields; `body := Ld ;; GRestC W0 G0 ..` then needs `W0 G0` fixed as functions of `(L, nc)` (`WP5da` `hWc : Wc = Γ.nktW`).
`fin` convention (DECISION, recorded): `SY.fin = TP6Fin (WP7Fl SY.c (SY.K + 528) 4) (SY.hb + 78 + TailSz tail) (WP7Js (SY.K + 528))`, i.e. `kb = K + 528`, `lw = 4`; WP1cc `BE` and WP7 must use exactly this.
Also used: `J1` is pinned through `PR.hTie.itmHv` (`pl.itm.hv` has length 8) and `hJ1`; `JsFr/JsB` depend on `B0 z h numJ nP nPv POOL` only through `Kd` constructor shapes (`Jk_sh`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch.Modular.SharedRows

open Light

/-- Forget the numbers of a `Kd` (keep the constructor and the length of a `raw`). -/
def sr2lnkrtTuAsASMGsh : Sr2lnkrtTuAsTD11Kd → Sr2lnkrtTuAsTD11Kd
  | .hv _ _ _ => .hv 0 0 0
  | .nil => .nil
  | .pk _ _ => .pk 0 0
  | .raw w => .raw (w.map fun _ => 0)

theorem sr2lnkrtTuAsASMG_Jk_sh (c jFR jPOOL jPB K i : ℕ) (k : Sr2lnkrtTuAsTD11Kd) :
    sr2lnkrtTuAsTD11Jk c jFR jPOOL jPB K i (sr2lnkrtTuAsASMGsh k) = sr2lnkrtTuAsTD11Jk c jFR jPOOL jPB K i k := by
  cases k <;> simp [sr2lnkrtTuAsASMGsh, sr2lnkrtTuAsTD11Jk]

theorem sr2lnkrtTuAsASMG_J_sh (c jFR jPOOL jPB K : ℕ) (ks : List Sr2lnkrtTuAsTD11Kd) :
    ∀ i, sr2lnkrtTuAsTD11J c jFR jPOOL jPB K ks i =
      sr2lnkrtTuAsTD11J c jFR jPOOL jPB K (ks.map sr2lnkrtTuAsASMGsh) i := by
  induction ks with
  | nil => intro i; rfl
  | cons k ks ih =>
    intro i
    simp only [sr2lnkrtTuAsTD11J, List.map_cons, sr2lnkrtTuAsASMG_Jk_sh, ih (i + 1)]

def sr2lnkrtTuAsASMGKdFr : List Sr2lnkrtTuAsTD11Kd :=
  [.hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0,
   .pk 0 0, .pk 0 0, .pk 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0]

def sr2lnkrtTuAsASMGKdB : List Sr2lnkrtTuAsTD11Kd := [.hv 0 0 0, .hv 0 0 0, .raw [0, 0, 0, 0], .nil, .hv 0 0 0]

def sr2lnkrtTuAsASMGKdL1 : List Sr2lnkrtTuAsTD11Kd :=
  [.hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .pk 0 0, .pk 0 0,
   .hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0,
   .raw [0, 0, 0, 0, 0, 0, 0, 0], .hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .hv 0 0 0, .nil, .nil]

def sr2lnkrtTuAsASMGJsFr (c jFR jPOOL jPB K2 : ℕ) : List ℕ :=
  c :: ([c + 38, c + 27, c + 25, jPB, c + 19] ++ (sr2lnkrtTuAsTD11J c jFR jPOOL jPB K2 sr2lnkrtTuAsASMGKdFr 0).flatten)

def sr2lnkrtTuAsASMGJsB (c jFR jPOOL jPB K3 : ℕ) : List ℕ :=
  c :: (sr2lnkrtTuAsTD11J c jFR jPOOL jPB K3 sr2lnkrtTuAsASMGKdB 0).flatten

theorem sr2lnkrtTuAsASMG_JsFr_eq (c jFR jPOOL jPB K2 B0 P t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO : ℕ)
    (z : Sr2lnkrtTuSz) (q : Sr2lnkrtTuAsTDQTIn) :
    sr2lnkrtTuAsTP15JsFr c jFR jPOOL jPB K2 B0 P t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q =
      sr2lnkrtTuAsASMGJsFr c jFR jPOOL jPB K2 := by
  unfold sr2lnkrtTuAsTP15JsFr sr2lnkrtTuAsTP12FrJs sr2lnkrtTuAsASMGJsFr
  rw [sr2lnkrtTuAsASMG_J_sh]
  congr 4

theorem sr2lnkrtTuAsASMG_JsB_eq (c jFR jPOOL jPB K3 B0 P t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO : ℕ)
    (z : Sr2lnkrtTuSz) (q : Sr2lnkrtTuAsTDQTIn) :
    sr2lnkrtTuAsTP15JsB c jFR jPOOL jPB K3 B0 P t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q =
      sr2lnkrtTuAsASMGJsB c jFR jPOOL jPB K3 := by
  unfold sr2lnkrtTuAsTP15JsB sr2lnkrtTuAsTP12BJs sr2lnkrtTuAsASMGJsB
  rw [sr2lnkrtTuAsASMG_J_sh]
  congr 4

theorem sr2lnkrtTuAsASMG_J1_eq {numR numJ nPv : ℕ} (c jFR jPOOL jPB K : ℕ) (h : Sr2lnkrtTuHv)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv)
    (hi : pl.itm.hv = [pl.ibA, h.nT, pl.OWa, pl.nlA, pl.nI, pl.itm.VOF, pl.itm.RCL, pl.itm.PH]) :
    sr2lnkrtTuAsTD11J c jFR jPOOL jPB K (sr2lnkrtTuAsTD11KdL1 h pl) 0 =
      sr2lnkrtTuAsTD11J c jFR jPOOL jPB K sr2lnkrtTuAsASMGKdL1 0 := by
  rw [sr2lnkrtTuAsASMG_J_sh]
  congr 1
  unfold sr2lnkrtTuAsTD11KdL1
  simp only [List.map_cons, List.map_nil, sr2lnkrtTuAsASMGsh, hi]
  rfl

/-- The canonical numerals of `q`, `u` (only `nGc`, `Wc` matter to `Rest`). -/
def sr2lnkrtTuAsASMGq (G0 W0 : ℕ) : Sr2lnkrtTuAsTDQTIn :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, G0, W0, 0, 0⟩

def sr2lnkrtTuAsASMGu (G0 : ℕ) : Sr2lnkrtTuAsTDQUIn := ⟨0, 0, 0, 0, G0, 0, 0, 0, 0⟩





/-- Data-independent lengths of the call-argument lists (`Lfr Lb Lib` of `WP6cSz`): the canonical lists have constant length. -/
theorem sr2lnkrtTuAsASMG_len_Fr (c a b d K : ℕ) :
    (sr2lnkrtTuAsASMGJsFr c a b d K).length = (sr2lnkrtTuAsASMGJsFr 0 0 0 0 0).length := by
  simp [sr2lnkrtTuAsASMGJsFr, sr2lnkrtTuAsASMGKdFr, sr2lnkrtTuAsTD11J, sr2lnkrtTuAsTD11Jk, sr2lnkrtTuAsTD8Js]

theorem sr2lnkrtTuAsASMG_len_B (c a b d K : ℕ) :
    (sr2lnkrtTuAsASMGJsB c a b d K).length = (sr2lnkrtTuAsASMGJsB 0 0 0 0 0).length := by
  simp [sr2lnkrtTuAsASMGJsB, sr2lnkrtTuAsASMGKdB, sr2lnkrtTuAsTD11J, sr2lnkrtTuAsTD11Jk, sr2lnkrtTuAsTD8Js]

theorem sr2lnkrtTuAsASMG_len_IB (c K3 jPB : ℕ) : (sr2lnkrtTuAsWP1cJsIB c K3 jPB).length = 7 := rfl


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
# WP6a: time and count side, generic layer (`ModSr2LayNestedKindRamTuAsWP6a`)

Prefix `sr2lnkrtTuAsWP6`. Agent WP6, 2026-12-24.

## TABLE (item -> time expression -> bound lemma); `Zc = TP5Zc C N E`, `Y1 = TP5Y N`, `Q0 = TP5Q0 Ysz`, `X0 = (Zc+1)*(Y1*Q0)`
* `hY1 : 1 <= Y1`                           `WP6_hY1`
* TP3 `hZ` (Z := Zc)                         `WP6_hZ`   (from `TP5_Zc_le`)
* TP3 `hQ` (Q := cT*(Y1*Q0 Ysz))             `WP6_hQ`   (`TP5_Qmul`, `TP5_Q0poly`; hyp: `Ysz <= csz (log N+1)^k`)
* `habs`                                     `WP6_habs` (`cT := cP+cF+102648`)
* `BC` (BeCount, Z := Zc*Y1, Q := Q0)        `WP6_BC`   (from `TP5_counts` lines and `TP5_logZ`)
* `Tld = TP16Time <= Ted + 15 np + ne + 300`   `WP6_Tld_le`
* `Ted <= ceil(Ce) * X0`                      `WP6_Ted_abs` (same exponent E as Tu; hyp `Y1^K <= Q0`)
* `Tpro <= c * Q0`                            `WP6_Tpro_le`
* `TM`                                        `WP6_TM` (component bounds -> `Sr2lnkrtTuAsTP4Time`), components in WP6b
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsWP6_hY1 (N : ℕ) : 1 ≤ sr2lnkrtTuAsTP5Y N := by
  unfold sr2lnkrtTuAsTP5Y; omega

theorem sr2lnkrtTuAsWP6_hZ {C : ℝ} {Pd : ℕ → List ℕ → Prop} {Ef : ℕ → List ℕ → ℚ} (hC : 0 ≤ C)
    (hE : ∀ N es, Pd N es → 0 ≤ Ef N es) :
    ∃ (N1 : ℕ) (cz : ℝ), 0 ≤ cz ∧ ∀ N es, N1 ≤ N → Pd N es →
      ((sr2lnkrtTuAsTP5Zc C N (Ef N es) + 1 : ℕ) : ℝ) ≤ cz * (N : ℝ) ^ ((Ef N es : ℚ) : ℝ) :=
  ⟨1, 9 * C + 102, by positivity, fun N es hN hP => sr2lnkrtTuAsTP5_Zc_le hC hN (hE N es hP)⟩

theorem sr2lnkrtTuAsWP6_hQ {Pd : ℕ → List ℕ → Prop} {Ysz : ℕ → List ℕ → ℕ} {csz : ℝ} {k cT N1 : ℕ}
    (hc : 0 ≤ csz)
    (hY : ∀ N es, N1 ≤ N → Pd N es → (Ysz N es : ℝ) ≤ csz * (Real.log N + 1) ^ k) :
    ∃ cq : ℝ, 0 ≤ cq ∧ ∀ N es, max 1 N1 ≤ N → Pd N es →
      ((cT * (sr2lnkrtTuAsTP5Y N * sr2lnkrtTuAsTP5Q0 (Ysz N es)) : ℕ) : ℝ) ≤ cq * (Real.log N + 1) ^ (3 * k + 1) := by
  refine ⟨cT * (2 * (400000 * (csz + 2) ^ 3)), by positivity, fun N es hN hP => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have h1 := sr2lnkrtTuAsTP5_Q0poly hN1 hc (hY N es (le_trans (le_max_right _ _) hN) hP)
  have h2 := sr2lnkrtTuAsTP5_Qmul hN1 (by positivity) h1
  push_cast at h2 ⊢
  calc (cT : ℝ) * ((sr2lnkrtTuAsTP5Y N : ℝ) * (sr2lnkrtTuAsTP5Q0 (Ysz N es) : ℝ))
      ≤ (cT : ℝ) * ((2 * (400000 * (csz + 2) ^ 3)) * (Real.log N + 1) ^ (3 * k + 1)) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = _ := by ring

theorem sr2lnkrtTuAsWP6_habs (cP cF Zc Y1 Q0 : ℕ) :
    (cP + cF + 102648) * ((Zc + 1) * (Y1 * Q0)) ≤ (Zc + 1) * ((cP + cF + 102648) * (Y1 * Q0)) :=
  le_of_eq (by ring)

/-- The Ed time is absorbed (same exponent `E`; `Y1^K <= Q0`). -/
theorem sr2lnkrtTuAsWP6_Ted_abs {Ted K N Q0 : ℕ} {C Ce : ℝ} {E : ℚ} (hC : 0 ≤ C) (hCe : 0 ≤ Ce) (hN : 1 ≤ N)
    (hE : 0 ≤ E) (hT : (Ted : ℝ) ≤ sr2lcPow Ce K N E) (hQ : sr2lnkrtTuAsTP5Y N ^ K ≤ Q0) :
    Ted ≤ ⌈Ce⌉₊ * ((sr2lnkrtTuAsTP5Zc C N E + 1) * (sr2lnkrtTuAsTP5Y N * Q0)) := by
  have hp : (1 : ℝ) ≤ (N : ℝ) ^ ((E : ℚ) : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by exact_mod_cast hE)
  have hL : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hY := (sr2lnkrtTuAsTP5_logY hN).1
  have hZ : (9 * C + 100) * (N : ℝ) ^ ((E : ℚ) : ℝ) ≤ (sr2lnkrtTuAsTP5Zc C N E : ℝ) := Nat.le_ceil _
  have hLK : (Real.log N + 1) ^ K ≤ (Q0 : ℝ) := by
    calc (Real.log N + 1) ^ K ≤ (sr2lnkrtTuAsTP5Y N : ℝ) ^ K := by gcongr
      _ ≤ _ := by exact_mod_cast hQ
  unfold sr2lcPow at hT
  have hpZ : (N : ℝ) ^ ((E : ℚ) : ℝ) ≤ (sr2lnkrtTuAsTP5Zc C N E : ℝ) := by nlinarith
  have hc : Ce ≤ (⌈Ce⌉₊ : ℝ) := Nat.le_ceil _
  have hY1 := sr2lnkrtTuAsWP6_hY1 N
  have step : (Ted : ℝ) ≤ (⌈Ce⌉₊ : ℝ) * ((sr2lnkrtTuAsTP5Zc C N E : ℝ) * Q0) := by
    calc (Ted : ℝ) ≤ Ce * (Real.log N + 1) ^ K * (N : ℝ) ^ ((E : ℚ) : ℝ) := hT
      _ ≤ (⌈Ce⌉₊ : ℝ) * (Q0 : ℝ) * (sr2lnkrtTuAsTP5Zc C N E : ℝ) := by gcongr
      _ = _ := by ring
  have step2 : (sr2lnkrtTuAsTP5Zc C N E) * Q0 ≤ (sr2lnkrtTuAsTP5Zc C N E + 1) * (sr2lnkrtTuAsTP5Y N * Q0) := by
    nlinarith [Nat.zero_le (sr2lnkrtTuAsTP5Zc C N E * Q0), Nat.zero_le Q0, Nat.zero_le (sr2lnkrtTuAsTP5Zc C N E)]
  have : (Ted : ℝ) ≤ ((⌈Ce⌉₊ * ((sr2lnkrtTuAsTP5Zc C N E + 1) * (sr2lnkrtTuAsTP5Y N * Q0)) : ℕ) : ℝ) := by
    refine step.trans ?_
    have step3 : ((sr2lnkrtTuAsTP5Zc C N E * Q0 : ℕ) : ℝ) ≤
        (((sr2lnkrtTuAsTP5Zc C N E + 1) * (sr2lnkrtTuAsTP5Y N * Q0) : ℕ) : ℝ) := by exact_mod_cast step2
    have := mul_le_mul_of_nonneg_left step3 (Nat.cast_nonneg ⌈Ce⌉₊ : (0:ℝ) ≤ (⌈Ce⌉₊ : ℝ))
    push_cast at this ⊢
    linarith
  exact_mod_cast this

/-- `Tld` (TP16Time) is `Ted` plus a size-linear constant. -/
theorem sr2lnkrtTuAsWP6_cost_map {α : Type} (l : List α) (f : α → ℕ × Expr) (m : ℕ)
    (h : ∀ a, (f a).2.cost ≤ m) : sr2lnkrtTuAsTDPCost (l.map f) ≤ l.length * (m + 1) := by
  induction l with
  | nil => simp [sr2lnkrtTuAsTDPCost]
  | cons a l ih =>
    simp only [List.map_cons, sr2lnkrtTuAsTDPCost, List.length_cons]
    have := h a
    nlinarith

theorem sr2lnkrtTuAsWP6_Tld_le (c ne np cE dE sb Ted : ℕ) :
    sr2lnkrtTuAsTP16Time c ne np cE dE sb Ted ≤ Ted + 15 * np + ne + 300 + (sr2lkrwPolyE cE dE).cost := by
  have hs : sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTP15LdSets c ne np cE dE) ≤ 200 + (sr2lkrwPolyE cE dE).cost := by
    simp [sr2lnkrtTuAsTP15LdSets, sr2lnkrtTuAsTDPCost, Expr.cost, v]
    omega
  have hv : sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTP16Save (17 + ne) sb np) ≤ 8 * np := by
    unfold sr2lnkrtTuAsTP16Save
    have := sr2lnkrtTuAsWP6_cost_map (List.range np) (fun i => (sb + i, Expr.load (v (17 + ne) +' k i))) 6
      (fun a => by simp [Expr.cost, v])
    simp only [List.length_range] at this
    omega
  have hz : sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTP16Zero sb np) ≤ 2 * np := by
    unfold sr2lnkrtTuAsTP16Zero
    have := sr2lnkrtTuAsWP6_cost_map (List.range np) (fun i => (sb + i, k 0)) 1
      (fun a => by simp [Expr.cost])
    simp only [List.length_range] at this
    omega
  unfold sr2lnkrtTuAsTP16Time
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
# WP6b: `Tpro`, `hP`, `BC`, `TM` assembly (`ModSr2LayNestedKindRamTuAsWP6b`)

Prefix `sr2lnkrtTuAsWP6`. Agent WP6, 2026-12-24.

NOTE (hB constant): `TP15Time.hB` has constant 6 for `B chain + IB`, but TT1b gives `6 X1` for B alone and TP6 `_ib` `1 X1` for IB (7 total).
FIX WITHOUT CHANGING ANY STRUCTURE: take `Res.Q0 := Q0r Y := 2 * TP5Q0 Y` (`WP6Q0`); then `X0 = (Zc+1)(Y1*Q0r) >= 2*X1` with `X1 = (Zc*Y1+1)*TP5Q0 Y`
and every component bound `<= k * X1` becomes `<= k * X0 / 2`. `WP6_TM` takes exactly this shape (`hX : 2*X1 <= X0`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

/-- The `Q0` field of `Res`: twice the TP5 envelope. -/
def sr2lnkrtTuAsWP6Q0 (Y : ℕ) : ℕ := 2 * sr2lnkrtTuAsTP5Q0 Y

theorem sr2lnkrtTuAsWP6_Q0_ge (Y : ℕ) : 800000 ≤ sr2lnkrtTuAsWP6Q0 Y ∧ Y ≤ sr2lnkrtTuAsWP6Q0 Y ∧
    sr2lnkrtTuAsTP5Q0 Y ≤ sr2lnkrtTuAsWP6Q0 Y := by
  unfold sr2lnkrtTuAsWP6Q0 sr2lnkrtTuAsTP5Q0
  have h1 : Y + 2 ≤ (Y + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
  have h2 : 2 ^ 3 ≤ (Y + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  refine ⟨by omega, by omega, by omega⟩

theorem sr2lnkrtTuAsWP6_hQ' {Pd : ℕ → List ℕ → Prop} {Ysz : ℕ → List ℕ → ℕ} {csz : ℝ} {k cT N1 : ℕ}
    (hc : 0 ≤ csz)
    (hY : ∀ N es, N1 ≤ N → Pd N es → (Ysz N es : ℝ) ≤ csz * (Real.log N + 1) ^ k) :
    ∃ cq : ℝ, 0 ≤ cq ∧ ∀ N es, max 1 N1 ≤ N → Pd N es →
      ((cT * (sr2lnkrtTuAsTP5Y N * sr2lnkrtTuAsWP6Q0 (Ysz N es)) : ℕ) : ℝ) ≤ cq * (Real.log N + 1) ^ (3 * k + 1) := by
  obtain ⟨cq, hcq, h⟩ := sr2lnkrtTuAsWP6_hQ (cT := 2 * cT) (Pd := Pd) hc hY
  refine ⟨cq, hcq, fun N es hN hP => ?_⟩
  have := h N es hN hP
  have e : cT * (sr2lnkrtTuAsTP5Y N * sr2lnkrtTuAsWP6Q0 (Ysz N es)) = 2 * cT * (sr2lnkrtTuAsTP5Y N * sr2lnkrtTuAsTP5Q0 (Ysz N es)) := by
    unfold sr2lnkrtTuAsWP6Q0; ring
  rw [e]; exact this

/-- The prologue arithmetic time is `<= TP5Q0 Y`. -/
theorem sr2lnkrtTuAsWP6_Tpro_le {nTg nF numJ nP Tpv Y : ℕ} (h1 : Nat.log2 nTg ≤ Y) (h2 : Nat.log2 nF ≤ Y)
    (h3 : Nat.log2 numJ ≤ Y) (h4 : Nat.log2 nP ≤ Y) (hT : Tpv ≤ 3000 * (Y + 1) ^ 2) :
    sr2lnkrtTuAsTP4Tpro nTg nF numJ nP Tpv ≤ sr2lnkrtTuAsTP5Q0 Y := by
  unfold sr2lnkrtTuAsTP4Tpro sr2lnkrtTuAsTP5Q0 sr2lnkrexmLdT srLog2Steps
  generalize Nat.log2 nTg = a at *
  generalize Nat.log2 nF = b at *
  generalize Nat.log2 numJ = c at *
  generalize Nat.log2 nP = e at *
  have e1 : (a + 2) * (30 * a + 700) ≤ 700 * (Y + 2) ^ 2 := by
    have : (a + 2) * (30 * a + 700) ≤ (Y + 2) * (30 * Y + 700) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have e2 : (c + 2) * (30 * c + 700) ≤ 700 * (Y + 2) ^ 2 := by
    have : (c + 2) * (30 * c + 700) ≤ (Y + 2) * (30 * Y + 700) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have e3 : (Y + 1) ^ 2 ≤ (Y + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have e4 : (Y + 2) ^ 2 ≤ (Y + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have e5 : Y + 2 ≤ (Y + 2) ^ 2 := by nlinarith
  have e6 : 2 ^ 2 ≤ (Y + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  generalize (Y + 2) ^ 2 = u at *
  generalize (Y + 2) ^ 3 = w at *
  generalize (Y + 1) ^ 2 = x at *
  omega

theorem sr2lnkrtTuAsWP6_X0_ge {Zc Y1 Q0 : ℕ} (hY1 : 1 ≤ Y1) : Q0 ≤ (Zc + 1) * (Y1 * Q0) := by
  calc Q0 = 1 * (1 * Q0) := by ring
    _ ≤ (Zc + 1) * (Y1 * Q0) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hY1 le_rfl)

/-- `TM.hP`: loader + prologue + 3060. Hyps: `Ted <= ced * X0` (`Ted_abs`), `ne np <= Y`, `Tpro <= TP5Q0 Y`, `Q0r = WP6Q0 Y`. -/
theorem sr2lnkrtTuAsWP6_hP {c ne np cE dE sb Ted Tpro Y Zc Y1 ced : ℕ} (hY1 : 1 ≤ Y1)
    (hTed : Ted ≤ ced * ((Zc + 1) * (Y1 * sr2lnkrtTuAsWP6Q0 Y))) (hne : ne ≤ Y) (hnp : np ≤ Y) (hpe : (sr2lkrwPolyE cE dE).cost ≤ Y)
    (hPr : Tpro ≤ sr2lnkrtTuAsTP5Q0 Y) :
    sr2lnkrtTuAsTP16Time c ne np cE dE sb Ted + Tpro + 3060 ≤ (ced + 20) * ((Zc + 1) * (Y1 * sr2lnkrtTuAsWP6Q0 Y)) := by
  have hl := sr2lnkrtTuAsWP6_Tld_le c ne np cE dE sb Ted
  obtain ⟨g1, g2, g3⟩ := sr2lnkrtTuAsWP6_Q0_ge Y
  have hX := sr2lnkrtTuAsWP6_X0_ge (Zc := Zc) (Q0 := sr2lnkrtTuAsWP6Q0 Y) hY1
  generalize (Zc + 1) * (Y1 * sr2lnkrtTuAsWP6Q0 Y) = X at *
  generalize sr2lnkrtTuAsWP6Q0 Y = Q at *
  have : (ced + 20) * X = ced * X + 20 * X := Nat.add_mul ced 20 X
  generalize ced * X = a at *
  omega

/-- The `BeCount` (`BC`) from the counts `<= Zb` and `TP5_logZ`. -/
theorem sr2lnkrtTuAsWP6_BC {C : ℝ} {N Eb Cn : ℕ} {E : ℚ} {nU mE nSE nE mL nSL nI nT Q0 : ℕ} {cR cJ : ℕ → ℕ}
    (hC : 0 ≤ C) (hN : 1 ≤ N) (hE : 0 ≤ E) (hEb : E ≤ Eb) (hCn : 9 * C + 102 ≤ Cn)
    (hQ0 : Cn + Eb * (Nat.log2 N + 1) + Nat.log2 N + 3 ≤ Q0)
    (h1 : nU ≤ sr2lnkrtTuAsTP5Zc C N E * sr2lnkrtTuAsTP5Y N) (h2 : mE ≤ sr2lnkrtTuAsTP5Zc C N E * sr2lnkrtTuAsTP5Y N)
    (h3 : nSE ≤ sr2lnkrtTuAsTP5Zc C N E * sr2lnkrtTuAsTP5Y N) (h4 : nE ≤ sr2lnkrtTuAsTP5Zc C N E * sr2lnkrtTuAsTP5Y N)
    (h5 : mL ≤ sr2lnkrtTuAsTP5Zc C N E * sr2lnkrtTuAsTP5Y N) (h6 : nSL ≤ sr2lnkrtTuAsTP5Zc C N E * sr2lnkrtTuAsTP5Y N)
    (h7 : nT ≤ sr2lnkrtTuAsTP5Zc C N E * sr2lnkrtTuAsTP5Y N)
    (h8 : nI * ∑ τ ∈ Finset.range nT, cJ τ ≤ sr2lnkrtTuAsTP5Zc C N E * sr2lnkrtTuAsTP5Y N)
    (h9 : nI * nT ≤ sr2lnkrtTuAsTP5Zc C N E * sr2lnkrtTuAsTP5Y N)
    (h10 : ∑ τ ∈ Finset.range nT, cR τ ≤ sr2lnkrtTuAsTP5Zc C N E * sr2lnkrtTuAsTP5Y N)
    (h11 : ∑ τ ∈ Finset.range nT, cR τ * cJ τ ≤ sr2lnkrtTuAsTP5Zc C N E * sr2lnkrtTuAsTP5Y N) :
    Sr2lnkrtTuAsTP4BeCount nU mE nSE nE mL nSL nI nT (sr2lnkrtTuAsTP5Zc C N E * sr2lnkrtTuAsTP5Y N) Q0 cR cJ :=
  ⟨(sr2lnkrtTuAsTP5_logZ hC hN hE hEb hCn).trans hQ0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩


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
# WP6ca: the polylog size `Ysz` and the envelope with `log2 (B+1) <= Y` (`ModSr2LayNestedKindRamTuAsWP6ca`)

Prefix `sr2lnkrtTuAsWP6c`. Agent WP6c, 2026-12-24.

## Statements
* `sr2lnkrtTuAsWP6cSz` : the 26 FREE polylog sizes/times (front-record times `tX..tMkt`, `sg = SgMT2`, `qe`, `Kk` (stage constant `K` of `KT`), `Lfr Lb Lib`
  (lengths of the call-argument lists = family constants), `Tpv`, `ne`, `np`, `pe = (PolyE cE dE).cost`, `s7 s12` (max of the TT1c premises for `ENB7Tw`, `ENB12Td`)).
* `sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz := sum sz.items + 4 * LZ + Y1^Ke` with `LZ = Cn + Eb*(log2 N+1) + log2 N + 3` (TP5_logZ bound for `log2 Zb`) and `Y1 = TP5Y N`;
  `_Ysz_ge` (every free item `<= Ysz`), `_LZ_le`, `_yk_le`, `_Ysz_poly` (`Ysz <= c * (log N+1)^(k+Ke+1)` if each free item `<= csz (log N+1)^k`).
* `_log2_le`: counts `m <= 4*Zb` have `log2 m <= LZ+1` (so `log2 (4 nU+4)`, `log2 nT`, `log2 (Zb+1)`, ... are `<= Ysz`).
* `_env`: TP5_env with the size hypothesis `Nat.log2 (B+1) <= Y` instead of `B <= Y` (so that `B := Zb` works: only `Qb B` and `log B` enter).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

structure sr2lnkrtTuAsWP6cSz where
  tX : ℕ
  tK : ℕ
  tB : ℕ
  tL : ℕ
  tK1 : ℕ
  tR : ℕ
  tN : ℕ
  tJ : ℕ
  tDw : ℕ
  tWb : ℕ
  tNb : ℕ
  tMkx : ℕ
  tMkt : ℕ
  sg : ℕ
  qe : ℕ
  Kk : ℕ
  Lfr : ℕ
  Lb : ℕ
  Lib : ℕ
  Tpv : ℕ
  ne : ℕ
  np : ℕ
  pe : ℕ
  s7 : ℕ
  s12 : ℕ

def sr2lnkrtTuAsWP6cSz.items (sz : sr2lnkrtTuAsWP6cSz) : List ℕ := [sz.tX, sz.tK, sz.tB, sz.tL, sz.tK1, sz.tR, sz.tN, sz.tJ, sz.tDw, sz.tWb, sz.tNb, sz.tMkx, sz.tMkt, sz.sg, sz.qe, sz.Kk, sz.Lfr, sz.Lb, sz.Lib, sz.Tpv, sz.ne, sz.np, sz.pe, sz.s7, sz.s12]

def sr2lnkrtTuAsWP6c_LZ (Cn Eb N : ℕ) : ℕ := Cn + Eb * (Nat.log2 N + 1) + Nat.log2 N + 3

/-- **THE polylog size.** -/
def sr2lnkrtTuAsWP6c_Ysz (Cn Eb Ke N : ℕ) (sz : sr2lnkrtTuAsWP6cSz) : ℕ :=
  sz.tX + sz.tK + sz.tB + sz.tL + sz.tK1 + sz.tR + sz.tN + sz.tJ + sz.tDw + sz.tWb + sz.tNb + sz.tMkx + sz.tMkt + sz.sg + sz.qe + sz.Kk + sz.Lfr + sz.Lb + sz.Lib + sz.Tpv + sz.ne + sz.np + sz.pe + sz.s7 + sz.s12 + 4 * sr2lnkrtTuAsWP6c_LZ Cn Eb N + sr2lnkrtTuAsTP5Y N ^ Ke

theorem sr2lnkrtTuAsWP6c_Ysz_ge {Cn Eb Ke N : ℕ} {sz : sr2lnkrtTuAsWP6cSz} {x : ℕ} (hx : x ∈ sz.items) :
    x ≤ sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz := by
  simp only [sr2lnkrtTuAsWP6cSz.items, List.mem_cons, List.not_mem_nil, or_false] at hx
  unfold sr2lnkrtTuAsWP6c_Ysz
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem sr2lnkrtTuAsWP6c_LZ_le {Cn Eb Ke N : ℕ} {sz : sr2lnkrtTuAsWP6cSz} :
    4 * sr2lnkrtTuAsWP6c_LZ Cn Eb N ≤ sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz := by
  unfold sr2lnkrtTuAsWP6c_Ysz; omega

theorem sr2lnkrtTuAsWP6c_yk_le {Cn Eb Ke N : ℕ} {sz : sr2lnkrtTuAsWP6cSz} :
    sr2lnkrtTuAsTP5Y N ^ Ke ≤ sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz := by
  unfold sr2lnkrtTuAsWP6c_Ysz; omega

theorem sr2lnkrtTuAsWP6c_Ysz_poly {Cn Eb Ke N k : ℕ} {sz : sr2lnkrtTuAsWP6cSz} {csz : ℝ} (hc : 0 ≤ csz) (hN : 1 ≤ N)
    (hsz : ∀ x ∈ sz.items, (x : ℝ) ≤ csz * (Real.log N + 1) ^ k) :
    (sr2lnkrtTuAsWP6c_Ysz Cn Eb Ke N sz : ℝ) ≤
      (26 * csz + 8 * ((Cn : ℝ) + Eb + 2) + 2 ^ Ke) * (Real.log N + 1) ^ (k + Ke + 1) := by
  have hL : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  obtain ⟨hY1, hY2⟩ := sr2lnkrtTuAsTP5_logY hN
  set u : ℝ := Real.log N + 1 with hu
  have hu1 : 1 ≤ u := by linarith
  have hpk : u ^ k ≤ u ^ (k + Ke + 1) := pow_le_pow_right₀ hu1 (by omega)
  have hp1 : u ≤ u ^ (k + Ke + 1) := by
    simpa using pow_le_pow_right₀ hu1 (show 1 ≤ k + Ke + 1 by omega)
  have hY : (sr2lnkrtTuAsTP5Y N : ℝ) = (Nat.log2 N : ℝ) + 2 := by unfold sr2lnkrtTuAsTP5Y; push_cast; ring
  have hlog0 : (0 : ℝ) ≤ (Nat.log2 N : ℝ) := Nat.cast_nonneg _
  have hcn : (0 : ℝ) ≤ (Cn : ℝ) + Eb + 2 := by positivity
  have hLZ : (sr2lnkrtTuAsWP6c_LZ Cn Eb N : ℝ) ≤ ((Cn : ℝ) + Eb + 2) * (sr2lnkrtTuAsTP5Y N : ℝ) := by
    unfold sr2lnkrtTuAsWP6c_LZ
    push_cast
    rw [hY]
    nlinarith [Nat.cast_nonneg (α := ℝ) Cn, Nat.cast_nonneg (α := ℝ) Eb, mul_nonneg (Nat.cast_nonneg (α := ℝ) Eb) hlog0,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) Cn) hlog0]
  have hLZ2 : (4 * (sr2lnkrtTuAsWP6c_LZ Cn Eb N : ℝ)) ≤ 8 * (((Cn : ℝ) + Eb + 2) * u ^ (k + Ke + 1)) := by
    have h1 := mul_le_mul_of_nonneg_left hY2 hcn
    have h2 := mul_le_mul_of_nonneg_left hp1 hcn
    nlinarith
  have hyk : (sr2lnkrtTuAsTP5Y N : ℝ) ^ Ke ≤ 2 ^ Ke * u ^ (k + Ke + 1) := by
    calc (sr2lnkrtTuAsTP5Y N : ℝ) ^ Ke ≤ (2 * u) ^ Ke := pow_le_pow_left₀ (Nat.cast_nonneg _) hY2 _
      _ = 2 ^ Ke * u ^ Ke := by rw [mul_pow]
      _ ≤ 2 ^ Ke * u ^ (k + Ke + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_right₀ hu1 (by omega)
  have hitems : ∀ x ∈ sz.items, (x : ℝ) ≤ csz * u ^ (k + Ke + 1) := fun x hx =>
    (hsz x hx).trans (mul_le_mul_of_nonneg_left hpk hc)
  have i0 := hitems sz.tX (by simp [sr2lnkrtTuAsWP6cSz.items])
  have i1 := hitems sz.tK (by simp [sr2lnkrtTuAsWP6cSz.items])
  have i2 := hitems sz.tB (by simp [sr2lnkrtTuAsWP6cSz.items])
  have i3 := hitems sz.tL (by simp [sr2lnkrtTuAsWP6cSz.items])
  have i4 := hitems sz.tK1 (by simp [sr2lnkrtTuAsWP6cSz.items])
  have i5 := hitems sz.tR (by simp [sr2lnkrtTuAsWP6cSz.items])
  have i6 := hitems sz.tN (by simp [sr2lnkrtTuAsWP6cSz.items])
  have i7 := hitems sz.tJ (by simp [sr2lnkrtTuAsWP6cSz.items])
  have i8 := hitems sz.tDw (by simp [sr2lnkrtTuAsWP6cSz.items])
  have i9 := hitems sz.tWb (by simp [sr2lnkrtTuAsWP6cSz.items])
  have i10 := hitems sz.tNb (by simp [sr2lnkrtTuAsWP6cSz.items])
  have i11 := hitems sz.tMkx (by simp [sr2lnkrtTuAsWP6cSz.items])
  have i12 := hitems sz.tMkt (by simp [sr2lnkrtTuAsWP6cSz.items])
  have i13 := hitems sz.sg (by simp [sr2lnkrtTuAsWP6cSz.items])
  have i14 := hitems sz.qe (by simp [sr2lnkrtTuAsWP6cSz.items])
  have i15 := hitems sz.Kk (by simp [sr2lnkrtTuAsWP6cSz.items])
  have i16 := hitems sz.Lfr (by simp [sr2lnkrtTuAsWP6cSz.items])
  have i17 := hitems sz.Lb (by simp [sr2lnkrtTuAsWP6cSz.items])
  have i18 := hitems sz.Lib (by simp [sr2lnkrtTuAsWP6cSz.items])
  have i19 := hitems sz.Tpv (by simp [sr2lnkrtTuAsWP6cSz.items])
  have i20 := hitems sz.ne (by simp [sr2lnkrtTuAsWP6cSz.items])
  have i21 := hitems sz.np (by simp [sr2lnkrtTuAsWP6cSz.items])
  have i22 := hitems sz.pe (by simp [sr2lnkrtTuAsWP6cSz.items])
  have i23 := hitems sz.s7 (by simp [sr2lnkrtTuAsWP6cSz.items])
  have i24 := hitems sz.s12 (by simp [sr2lnkrtTuAsWP6cSz.items])
  unfold sr2lnkrtTuAsWP6c_Ysz
  push_cast
  have hz : 0 ≤ csz * u ^ (k + Ke + 1) := by positivity
  linarith [hz, hLZ2, hyk]

/-- Counts `m <= 4 * Zb` have `log2 m <= LZ + 1`, where `LZ` bounds `Nat.log 2 Zb + 1` (`TP5_logZ`). -/
theorem sr2lnkrtTuAsWP6c_log2_le {Zb m LZ : ℕ} (hZ : 1 ≤ Zb) (hm : m ≤ 4 * Zb) (hL : Nat.log 2 Zb + 1 ≤ LZ) :
    Nat.log2 m ≤ LZ + 1 := by
  rw [Nat.log2_eq_log_two]
  have h1 : Nat.log 2 m ≤ Nat.log 2 (Zb * 2 * 2) := Nat.log_mono_right (by omega)
  rw [Nat.log_mul_base (by norm_num) (by omega), Nat.log_mul_base (by norm_num) (by omega)] at h1
  omega

theorem sr2lnkrtTuAsWP6c_envfacts {Y B : ℕ} (hB : Nat.log2 (B + 1) ≤ Y) :
    sr2lnkrtTuAsTWQb B ≤ 4500 * (Y + 2) ^ 3 ∧ Nat.log 2 B + 1 ≤ (Y + 2) ^ 3 ∧ Y ≤ (Y + 2) ^ 3 ∧
      8 ≤ (Y + 2) ^ 3 ∧ (Y + 1) ^ 3 ≤ (Y + 2) ^ 3 := by
  have h1 := sr2lnkrtTuAsTWQb_le B
  have h3 : Nat.log 2 B ≤ Nat.log 2 (B + 1) := Nat.log_mono_right (by omega)
  have h3' : Nat.log 2 (B + 1) = Nat.log2 (B + 1) := (Nat.log2_eq_log_two).symm
  have h4 : (Nat.log2 (B + 1) + 1) ^ 2 ≤ (Y + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h5 : (Y + 2) ^ 2 ≤ (Y + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h6 : (Y + 2) ^ 1 ≤ (Y + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h7 : (Y + 1) ^ 3 ≤ (Y + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h8 : 2 ^ 3 ≤ (Y + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  simp only [pow_one] at h6
  refine ⟨?_, ?_, ?_, ?_, h7⟩
  · calc _ ≤ _ := h1
      _ ≤ 4500 * (Y + 2) ^ 2 := Nat.mul_le_mul_left _ h4
      _ ≤ _ := Nat.mul_le_mul_left _ h5
  · omega
  · omega
  · omega

/-- TP5_env with `Nat.log2 (B+1) <= Y` (so `B := Zb` is allowed). -/
theorem sr2lnkrtTuAsWP6c_env {Y B : ℕ} (hB : Nat.log2 (B + 1) ≤ Y) :
    9800 ≤ sr2lnkrtTuAsTP5Q0 Y ∧ 800 ≤ sr2lnkrtTuAsTP5Q0 Y ∧ 2 * sr2lnkrtTuAsTWQb B + 1600 ≤ sr2lnkrtTuAsTP5Q0 Y ∧
    (∀ t, t ≤ Y → t + 9200 ≤ sr2lnkrtTuAsTP5Q0 Y) ∧
    (∀ t, t ≤ Y → sr2lnkrtTuAsTWQb B + t + 11000 ≤ sr2lnkrtTuAsTP5Q0 Y) ∧
    (∀ B7, B7 ≤ 60000 * (Y + 1) ^ 3 → sr2lnkrtTuAsTWQb B + B7 + 11000 ≤ sr2lnkrtTuAsTP5Q0 Y ∧
      sr2lnkrtTuAsTWQb B + 2 * B7 + 12000 ≤ sr2lnkrtTuAsTP5Q0 Y) ∧
    (∀ B12, B12 ≤ 70000 * (Y + 1) ^ 3 → 2 * sr2lnkrtTuAsTWQb B + 2 * B12 + 12180 ≤ sr2lnkrtTuAsTP5Q0 Y) ∧
    (∀ sg qe, sg ≤ Y → qe ≤ Y → 2 * sr2lnkrtTuAsTWQb B + sg + qe + 20000 + 4500 * (Nat.log 2 B + 1) ≤ sr2lnkrtTuAsTP5Q0 Y) ∧
    (∀ m, m ≤ Y → m + 1 ≤ sr2lnkrtTuAsTP5Q0 Y) := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := sr2lnkrtTuAsWP6c_envfacts hB
  unfold sr2lnkrtTuAsTP5Q0
  generalize sr2lnkrtTuAsTWQb B = q at f1 ⊢
  generalize (Y + 2) ^ 3 = W at f1 f2 f3 f4 f5 ⊢
  generalize (Y + 1) ^ 3 = V at f5 ⊢
  refine ⟨by omega, by omega, by omega, fun t ht => by omega, fun t ht => by omega, fun b hb => ⟨by omega, by omega⟩,
    fun b hb => by omega, fun sg qe h1 h2 => by omega, fun m hm => by omega⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# WP6cb: the stage-time lemmas at `Z := Zb`, `B := Zb`, `Q := TP5Q0 Y` (`ModSr2LayNestedKindRamTuAsWP6cb`)

Prefix `sr2lnkrtTuAsWP6c`. Agent WP6c, 2026-12-24.

`Zb` is ANY nat with `Nat.log2 (Zb+1) <= Y` (in the assembly `Zb = Zc*Y1`, `Y = Ysz`, from `TP5_logZ` + `_log2_le`); the size bound `B` of the TT lemmas is taken to be `Zb` itself
(every size `nT, numJ, nPJ, nbW, nbN, nb, nbO, 9 nE + 8, ..` is a count `<= Zb`; only `Qb B` and `log2 B` enter, `_env`).
Conclusions are `<= k * ((Zb+1) * TP5Q0 Y)`, i.e. `k * X1`.
* `_front` : TT1a `_front_total` (`22 X1`); hyps: counts `<= Zb`, the 13 front times `<= Y`.
* `_chain` : TT1b `_chainB_total` (`6 X1`); hyps: counts `<= Zb`, `ENB7Tw <= 60000 (Y+1)^3`, `ENB12Td <= 70000 (Y+1)^3` (TT1c `_B7Tw_le/_B12Td_le` at `Y`).
* `_tmt` : TW2b `_tmt_le` (`40 X1 + Tfin`); hyps: counts `<= Zb`, `SgMT2 <= Y`, `qe <= Y`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

/-- The front-stage time expression of TT1a. -/
def sr2lnkrtTuAsWP6cTfrE (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (hb REP EDGE : ℕ) (D : Sr2lnkrtTuAsTLFDat) : ℕ :=
  (sr2lake3sStArgs REP z.nE B0 PB [EDGE]).length + 2 + sr2lnkrtTuQrT z.nE +
      sr2lnkrtTuChACT PB (sr2lnkrtTuAsTLFL B0 z h hb D (fun _ => 0))

/-- The chain-B time expression of TT1b. -/
def sr2lnkrtTuAsWP6cTbE (Λ : Sr2lnkrexrL) (FV FT : Sr2lnkrexrF) (Tab Meta : List ℕ) (h : Sr2lnkrtTuHv)
    (ks : ℕ → ℕ) (Dm Rm Wm wm wmV nb BR : ℕ) (FA : Sr2lnkrexrF) (FTl OTl : List ℕ) (wf BQ nbO : ℕ) (off pj : ℕ → ℕ)
    (AR AV AZ AO HR HV HZ HO PB B0 numJ nPJ nPv POOL : ℕ) (hvR hvV hvO : List ℕ) : ℕ :=
  (sr2lake3sStArgs AR (h.nI * off h.nT) HR PB hvR).length + 2 +
        sr2lnkrtTuAsENGTR Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV nb BR off +
      ((sr2lake3sStArgs AV (h.nI * off h.nT) HV PB hvV).length + 2 +
        sr2lnkrtTuAsENBFrTV Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV nb BR off +
      ((sr2lake3sStArgs AZ ((numJ / nPJ + 1) * nPv) HZ PB [POOL, numJ, nPJ, nPv]).length + 2 +
        sr2lnkrtTuChBInvZT ((numJ / nPJ + 1) * nPv) +
      (([(AZ : ℤ), (numJ : ℤ), (B0 : ℤ), (PB : ℤ)] : List ℤ).length + 2 +
        sr2lnkrtTuXsT numJ (sr2lnkrtTuJiAdT numJ nPJ) +
      ((sr2lake3sStArgs AO (1 * pj h.nT) HO PB hvO).length + 2 +
        sr2lnkrtTuAsENBFrTO Λ FA FT Tab Meta FTl OTl h ks Dm Rm Wm wm wmV wf nbO BQ pj + 2))))

theorem sr2lnkrtTuAsWP6c_front (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (hb REP EDGE : ℕ) (D : Sr2lnkrtTuAsTLFDat)
    {Zb Y : ℕ} (hlog : Nat.log2 (Zb + 1) ≤ Y) (hnT : h.nT = z.nT) (hB : z.nT ≤ Zb) (hbW : D.nbW ≤ Zb) (hbN : D.nbN ≤ Zb)
    (hz1 : z.nT + 1 ≤ Zb) (hnE : z.nE ≤ Zb) (hdwe : z.nE * z.nW ≤ Zb) (hwb : z.nW * z.totW ≤ Zb) (hnb : z.nW * z.totN ≤ Zb)
    (hmk : z.nMK ≤ Zb)
    (htX : D.tX ≤ Y) (htK : D.tK ≤ Y) (htB : D.tB ≤ Y) (htL : D.tL ≤ Y) (htK1 : D.tK1 ≤ Y)
    (htDw : D.tDw ≤ Y) (htMkx : D.tMkx ≤ Y) (htMkt : D.tMkt ≤ Y)
    (htR : D.tR ≤ Y) (htN : D.tN ≤ Y) (htJ : D.tJ ≤ Y) (htWb : D.tWb ≤ Y) (htNb : D.tNb ≤ Y) :
    sr2lnkrtTuAsWP6cTfrE PB B0 z h hb REP EDGE D ≤ 22 * ((Zb + 1) * sr2lnkrtTuAsTP5Q0 Y) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := sr2lnkrtTuAsWP6c_env (B := Zb) hlog
  exact sr2lnkrtTuAsTT_front_total PB B0 z h hb REP EDGE D (B := Zb) (Z := Zb) (Q := sr2lnkrtTuAsTP5Q0 Y) hnT hB hbW hbN hz1 hnE hdwe hwb hnb hmk e1
    (e4 _ htX) (e4 _ htK) (e4 _ htB) (e4 _ htL) (e4 _ htK1) (e4 _ htDw) (e4 _ htMkx) (e4 _ htMkt)
    (e5 _ htR) (e5 _ htN) (e5 _ htJ) (e5 _ htWb) (e5 _ htNb)

theorem sr2lnkrtTuAsWP6c_chain (Λ : Sr2lnkrexrL) (FV FT : Sr2lnkrexrF) (Tab Meta : List ℕ) (h : Sr2lnkrtTuHv)
    (ks : ℕ → ℕ) (Dm Rm Wm wm wmV nb BR : ℕ) (FA : Sr2lnkrexrF) (FTl OTl : List ℕ) (wf BQ nbO : ℕ) (off pj : ℕ → ℕ)
    {AR AV AZ AO HR HV HZ HO PB B0 numJ nPJ nPv POOL : ℕ} {hvR hvV hvO : List ℕ}
    (hlR : hvR.length = 99) (hlV : hvV.length = 99) (hlO : hvO.length = 99) {Zb Y : ℕ}
    (hlog : Nat.log2 (Zb + 1) ≤ Y)
    (hB7 : sr2lnkrtTuAsENB7Tw Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV BR ≤ 60000 * (Y + 1) ^ 3)
    (hB12 : sr2lnkrtTuAsENB12Td Λ FA FT Tab Meta FTl OTl h ks Dm Rm Wm wm wmV wf BQ ≤ 70000 * (Y + 1) ^ 3)
    (hnb : nb ≤ Zb) (hnbO : nbO ≤ Zb) (hnT : h.nT ≤ Zb) (hnJ : numJ ≤ Zb) (hnP : nPJ ≤ Zb) (hBQ : BQ ≤ Zb + 1)
    (hcR : h.nI * off h.nT ≤ Zb) (hcZ : (numJ / nPJ + 1) * nPv ≤ Zb) (hcJ1 : numJ + 1 ≤ Zb) (hcO : 1 * pj h.nT ≤ Zb) :
    sr2lnkrtTuAsWP6cTbE Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV nb BR FA FTl OTl wf BQ nbO off pj AR AV AZ AO HR HV HZ HO PB B0 numJ nPJ nPv POOL hvR hvV hvO ≤
      6 * ((Zb + 1) * sr2lnkrtTuAsTP5Q0 Y) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := sr2lnkrtTuAsWP6c_env (B := Zb) hlog
  obtain ⟨q1, q2⟩ := e6 _ le_rfl
  exact sr2lnkrtTuAsTT_chainB_total Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV nb BR FA FTl OTl wf BQ nbO off pj hlR hlV hlO
    (B := Zb) (Z := Zb) (Q := sr2lnkrtTuAsTP5Q0 Y) hB7 hB12 hnb hnbO hnT hnJ hnP hBQ hcR hcZ hcJ1 hcO e2 q1 q2 e3 (e7 _ le_rfl)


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
# WP1b: program placement (`ModSr2LayNestedKindRamTuAsWP1b`)

Prefix `sr2lnkrtTuAsWP1`. Agent WP1, 2026-12-24.

`WP1_place`: from `hAt : Sr2lnkraAt Q nl i hb body (TP17H Eb HE sp hb pdivB ppvB)` the facts: libraries, `Q[i] = body`, the Ed placement `Sr2lnkraAt Q nl hb (hb+1) Eb HE` (`iE = hb`),
`hP` over `TP15H sp hT` (`hT = hb + 1 + HE.length`), `Q[hT+61] = FBody`, `Q[hT+77] = BBody`, `Q[pdiv] = pdivB`, `Q[ppv] = ppvB` with `pdiv = hT + 100 + HTailSz sp.tail`.
IB local: `WP1ibX c = c + 161` holds `nT + 1`; `WP1IBSet c = .set (c+161) (v (c+26) +' k 1)`; `WP1jsIB c jPB = [c+140, c+161, c+25, jPB, c+140, c+61, c+139]`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light


/-- Locator for the tail of the primed list `TP14H`/`TP15H` (copy of `AsH2_loc_tail`). -/
theorem sr2lnkrtTuAsWP1_loc_tail (sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) {P : Program} {F B : Stmt}
    (hP : ∀ j < (sr2lnkrtTuAsTP14H sp hb F B).length, P[hb + j]? = (sr2lnkrtTuAsTP14H sp hb F B)[j]?) (j : ℕ)
    (hj : j < sp.tail.length) : ∀ k < sr2lnkrtTuAsHSz sp.tail[j].sh,
      P[hb + 78 + sr2lnkrtTuAsHTailOff sp.tail j + k]? =
        (sr2lnkrtTuAsHBlk sp.nl sp.tail[j].sh (hb + 78 + sr2lnkrtTuAsHTailOff sp.tail j))[k]? := by
  have hj' : j < (sp.tail.map (·.sh)).length := by simpa using hj
  have hs : sr2lnkrtTuAsTP14Sh sp F B =
      (((Sr2lnkrtTuAsHSh.sv4 sr2lnkrtTuRpAE (.v 2)) :: (sr2lnkrtTuAsHFrontShs sp.fx ++
        Sr2lnkrtTuAsHSh.proc F :: (sr2lnkrtTuAsHBShs sp.bx ++ [Sr2lnkrtTuAsHSh.proc B]))) ++ (sp.tail.map (·.sh)).take j) ++
      sp.tail[j].sh :: ((sp.tail.map (·.sh)).drop (j + 1) ++ [.be]) := by
    unfold sr2lnkrtTuAsTP14Sh
    rw [sr2lnkrtTuAsH_append_split (sp.tail.map (·.sh)) [.be] j hj']
    simp [List.append_assoc]
  have hsum : ((((Sr2lnkrtTuAsHSh.sv4 sr2lnkrtTuRpAE (.v 2)) :: (sr2lnkrtTuAsHFrontShs sp.fx ++
        Sr2lnkrtTuAsHSh.proc F :: (sr2lnkrtTuAsHBShs sp.bx ++ [Sr2lnkrtTuAsHSh.proc B]))) ++ (sp.tail.map (·.sh)).take j).map sr2lnkrtTuAsHSz).sum =
      78 + sr2lnkrtTuAsHTailOff sp.tail j := by
    rw [List.map_append, List.sum_append, sr2lnkrtTuAsHTailOff, ← List.map_take, List.map_map]
    simp [sr2lnkrtTuAsHFrontShs_sz, sr2lnkrtTuAsHBShs_sz, sr2lnkrtTuAsHSz, List.sum_replicate]
    rfl
  have := sr2lnkrtTuAsH_split_loc hs hP
  rw [hsum] at this
  intro k hk
  have := this k hk
  rwa [← Nat.add_assoc] at this

section place
variable {Q : Program} {nl i hb : ℕ} {body Eb pdivB ppvB : Stmt} {HE : List Stmt} {sp : Sr2lnkrtTuAsHSpec}

theorem sr2lnkrtTuAsWP1_place
    (hAt : Sr2lnkraAt Q nl i hb body (sr2lnkrtTuAsTP17H Eb HE sp hb pdivB ppvB)) :
    Q[nl]? = some srLog2Body ∧ Q[nl + 1]? = some srDivNatBody ∧ Q[nl + 2]? = some paPow2Body ∧
    Q[i]? = some body ∧
    Sr2lnkraAt Q nl hb (hb + 1) Eb HE ∧
    (∀ j < (sr2lnkrtTuAsTP15H sp (hb + 1 + HE.length)).length,
      Q[(hb + 1 + HE.length) + j]? = (sr2lnkrtTuAsTP15H sp (hb + 1 + HE.length))[j]?) ∧
    Q[(hb + 1 + HE.length) + 61]? = some (sr2lnkrtTuAsTP15FBody (hb + 1 + HE.length)) ∧
    Q[(hb + 1 + HE.length) + 77]? = some (sr2lnkrtTuAsTP15BBody (hb + 1 + HE.length)) ∧
    Q[sr2lnkrtTuAsWP1pdiv (hb + 1 + HE.length) (sr2lnkrtTuAsHTailSz sp.tail)]? = some pdivB ∧
    Q[sr2lnkrtTuAsWP1ppv (hb + 1 + HE.length) (sr2lnkrtTuAsHTailSz sp.tail)]? = some ppvB := by
  obtain ⟨hl1, hl2, hl3, hi, hH⟩ := hAt
  obtain ⟨l0, l1, l2, l3, l4⟩ := sr2lnkrtTuAsTP17_loc hH
  have hlen := sr2lnkrtTuAsTP15H_len sp (hb + 1 + HE.length)
  refine ⟨hl1, hl2, hl3, hi, ⟨hl1, hl2, hl3, ?_, ?_⟩, l2, ?_, ?_, ?_, ?_⟩
  · simpa using l0
  · intro j hj
    exact l1 j hj
  · exact sr2lnkrtTuAsTP14_loc_pF sp _ l2
  · exact sr2lnkrtTuAsTP14_loc_pB sp _ l2
  · have := l3; rw [hlen] at this
    unfold sr2lnkrtTuAsWP1pdiv
    rw [show hb + 1 + HE.length + 100 + sr2lnkrtTuAsHTailSz sp.tail =
      hb + 1 + HE.length + (100 + sr2lnkrtTuAsHTailSz sp.tail) by omega]
    exact this
  · have := l4; rw [hlen] at this
    unfold sr2lnkrtTuAsWP1ppv
    rw [show hb + 1 + HE.length + 100 + sr2lnkrtTuAsHTailSz sp.tail + 1 =
      hb + 1 + HE.length + (100 + sr2lnkrtTuAsHTailSz sp.tail) + 1 by omega]
    exact this

end place

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# ASM bucket C: the chain-A data `Lc`, `hOk`, `doneIB`, `hHolds` (`ModSr2LayNestedKindRamTuAsASMCa`)

Prefix `sr2lnkrtTuAsASMC`. Agent C, 2026-12-24.

## EXACT STATEMENTS (what the assembler gets)
Let `FR : Sr2lnkrtTuAsTP14FrRes W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb μ0 Tfr`
(the `fr` field of `Sr2lnkrtTuAsTP14Res`; `hE : E = ChAE B0 z`), `qf` with `hv : TFBV z tau qf` (exists: `FR.hhas`).
* `Lc := sr2lnkrtTuAsTLFL B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf`
  (the 19 stages `sId .. sMkt`, NO `sIB`: see DEVIATION 1).
  Then `Data.hdone hOk` (ASMLa) gives `∀ t ∈ Lc.map ChACTab, t.1 + t.2.1 ≤ ChAE B0 z`.
* `hHolds : ChACHolds μ3 doneIB` for every `μ3` with `Mt μ3`, where `doneIB ⊇ Lc.map ChACTab ++ [REP tab] ++ B4Tabs`
  (`ASMS2_holds_doneIB`, `ASMS2_holdsB4`).
* IB record `s` + `hS`: see the residual structure.

## DEVIATIONS / FOUND PROBLEMS (message main)
1. `sIB` at the head of `Lc` is wrong: `hS : ChAStuff .. s doneIB` is the IB stage run AFTER chains A and B (`doneIB` contains the chain-B tables), while
   `ChAC_ok (sIB :: ..)` would need its `Stuff` at `done = [REP]`. `hd0 : ∀ t ∈ done0, t = ChACTab s ∨ t ∈ doneIB` is satisfied by `done0 = Lc.map ChACTab` with
   `Lc` the 19 front stages as soon as `Lc.map ChACTab ⊆ doneIB` (and `s` not in `done0`). `hdone` only needs table positions, so `Lc` = front 19 is right.
2. **qf UNIQUENESS (blocks `mtIn`/`hHolds`, true but not stated anywhere).** `doneIB` is ONE fixed list (tables `DWE`, `Cx..Ck1`, `WB`, `NB`, `RCL..`, with values depending on `qf`),
   but `Mb := WP8Mb ..` only says `∃ qf, ChAPost .. qf ..`; `ChAPost` does not pin `qf` (only `μ2 (REP+τ) = qf τ`, and different runs `μ1` with `Mfr μ1`
   could in principle give different `qf`). `TP14BRes.mtIn` (`ChBPost .. qf .. → Mt μ3`, `Mt ∋ Holds μ3 doneIB`) therefore needs `qf = qf₀` for the fixed `qf₀` of `doneIB`.
   FIX (true: the scatter loop `sr2lnkrtTuChAQz_sv` has the closed-form post `sr2lnkrtTuSvC`, last write wins): a canonical `qf₀ τ := last i < nE with tau i = τ`
   (`tau i = μ (EDGE+1+5i+4)`, cells `< PB` so common to all `μ1` with `Mfr μ1`), a strengthened REP post `μ' (REP+τ) = qf₀ τ`
   (new copy of `ChARep_meets` from `ChAQz_sv`'s post) carried through `TP14FrRes.hrep`-to `Sr2lnkrtTuChAPost` as a NEW field `hqfc : ∀ τ < h.nT, qf τ = qfc μ0 τ`
   (or in `WP8Mb`: `Mb μ2 → ∀ τ < nT, μ2 (REP + τ) = qf₀ τ`, which is all `mtIn` needs: then `qf τ = qf₀ τ` on `τ < nT`, and the tables only use `τ < nT`).
3. **ID cells (`hID` of `NU1_holds`)** are NOT in `ChAPost`, hence not in `Mb`: `hID : ∀ c ≤ h.nT, μ3 (ChAID B0 z + c) = c` (written by stage `sId`; it is in the
   chain tail's `Holds (L.reverse.map ChACTab ++ done)` at the front end, but `ChAFin_post` drops it). FIX: add `hID` as a field of `Sr2lnkrtTuChAPost`
   (`ChAEnd`), proved in `ChAFin_post` from the `Holds` of `FinTabs` (the ID table is in `FinTabs`), and preserved by chain B (disjoint from its writes: it already
   proves the other `ChAPost` cells at `μ3` for `ChBPost.A`). Alternatively put `hID` into `WP8Mb`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 16000000

namespace APSPResearch.Modular.SharedRows

open Light

/-- **`hOk`**: the chain hypothesis of the 19 front stages `Lc` at `E = ChAE B0 z`, from the `TP14FrRes` fields (verbatim `TP14d` `hok2` call). -/
theorem sr2lnkrtTuAsASMC_hOk {W : ℤ} {S Zb : ℕ} {Ds : List Sr2lnkrexE} {lim : Limits} {P : Program}
    {d pB PB D B0 E : ℕ} {z : Sr2lnkrtTuSz} {P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP : ℕ}
    {ex tau : ℕ → ℕ} {Q : Sr2lnkrtTuAsTLFDat} {hb : ℕ} {μ0 : ℕ → ℤ} {Tfr : ℕ}
    (fr : Sr2lnkrtTuAsTP14FrRes W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb μ0 Tfr)
    (hd : d + 1 + 3 < lim.depth) {qf : ℕ → ℕ} (hv : sr2lnkrtTuAsTFBV z tau qf) :
    Sr2lnkrtTuChAC_ok lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFL B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf)
      [(sr2lnkrtTuLayREP B0 z, z.nT, qf)] := by
  have R1 := fr.R1
  exact sr2lnkrtTuAsTP14_okAt ex fr.hex fr.N fr.hlim fr.hword fr.hE hd fr.C Q fr.sp hb fr.hnl fr.hlib fr.hP fr.hDs fr.hfxbd
    (fun τ hτ => (hv.1 τ hτ).1) hv.2 (R1.CD qf hv) (R1.hcx qf hv) (R1.hck qf hv) (R1.hcb qf hv) (R1.hcl qf hv) (R1.hc1 qf hv)
    (R1.hxZ qf hv) (R1.hκZ qf hv) (R1.hbZ qf hv) (R1.hlZ qf hv) (R1.h1Z qf hv)
    (R1.VR qf) (R1.VN qf) (R1.VJ qf) (R1.hVR qf hv) (R1.hVN qf hv) (R1.hVJ qf hv)
    (R1.hbR qf hv) (R1.hbN qf hv) (R1.hbJ qf hv) R1.hcrZ R1.hcnZ R1.hcjZ R1.hsR R1.hsN R1.hsJ
    (fr.h15 qf hv) (fr.h16 qf hv) (fr.h17 qf hv) (fr.h18 qf hv) (fr.h19 qf hv)




end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: the PROLOGUE bucket of `Sr2lnkrtTuAsNU9Hyp` from the header `Ex` (`ModSr2LayNestedKindRamTuAsTD16a`)

Prefix `sr2lnkrtTuAsTD16`. Agent TD16, 2026-12-24.

## The exact list (NU9 field -> header slot of `Ex N nE EDG CLS nI nP pO q u` -> value; `h = {LayHv .. with ex := Ex ..}`)
`Ex`: 0 N, 1 nE, 2 EDG, 3 CLS, 4 nI(= nTg/nF), 5 q.nGc, 6 q.Cr, 7 q.Cj, 8 q.OJ, 9 q.sbA, 10 q.JOF, 11 q.sigA, 13 pO, 14 q.TS, 15 q.numJ, 16 q.EI, 17 q.ED,
18 q.PH, 19 q.LO, 20 q.LV, 21 q.cZ, 22 q.numRJ+1, 23 q.lvN, 24 q.DD, 25 q.nIc, 29 nP, 41 q.EO, 42 q.numR+1, 43 q.psEIc, 44 q.cZ+1, 45 q.numRJ+3, 46 q.lvN,
47 u.egA, 48 u.erA, 49 u.enA, 50 u.ecA, 51 u.srA, 52 u.rzA, 53 u.gsA.
| NU9 field | slot(s) | value = pl-field (TIE needed: q/u expression = pl field) |
| ps0v | 43 | q.psEIc = pl.psEI.c |
| ps1v | 44 | q.cZ + 1 = pl.psPH.c |
| ps2v | 45 | q.numRJ + 3 = pl.psLO.c |
| ps3v | 46 | q.lvN = pl.psLV.c |
| ps4v | 25 | q.nIc = pl.psST.c  (= numI; NOT q.nI) |
| nlv, e3 | 4 | nTg/nF = pl.nI ; pl.nLm = pl.nI (Pre.nLm) |
| eiv, edv | 16, 17 | q.EI = pl.ei.Src, q.ED = pl.ed.Src |
| oxv | 41, 42 | q.EO = pl.ox.Tt, q.numR+1 = pl.ox.nJ |
| stv | 14, 15 | q.TS = pl.st.Tt, q.numJ = pl.st.nJ |
| phv | 18, 21 | q.PH = pl.ph.Src, q.cZ = pl.ph.nC |
| lov | 19, 22 | q.LO = pl.lo.Src, q.numRJ+1 = pl.lo.nC |
| lvv | 20, 23 | q.LV = pl.lv'.Src, q.lvN = pl.lv'.nC |
| sigv | 0, 24 | N = pl.sig.N, q.DD = pl.sig.DD |
| ttv | 6..11, h.O | q.Cr = pl.CRa, q.Cj = pl.CJa, q.OJ = pl.OJa, q.sbA = pl.sbA, q.JOF = pl.tt.JB, q.sigA = pl.tt.SG, `LayOW B0 = pl.OWa` (h.O = LayOW B0) |
| e6 e7 e9 | 6 7 9 | q.Cr = pl.CRa, q.Cj = pl.CJa, q.sbA = pl.sbA |
| e15, enR | 15, h.nR | q.numJ = numJ ; q.numR = numR (h.nR = q.numR from LayHv) |
| e29 | 29 | nP = pl.nP |
| e47..e50 | 47..50 | u.egA = pl.eg.A, u.erA = pl.er.A, u.enA = pl.en.A, u.ecA = pl.ec.A |
| e1 e2 | 51, 52 | u.srA = pl.srA, u.rzA = pl.R0 (R0 = rz.A) |
| e4, e5 | 21, 22 | q.cZ = pl.cZ ; q.numRJ + 1 = pl.DUMJ |
| hdGsv_e2, hdGsv_e4 | 53, 1 | u.gsA = pl.gsA ; nE = pl.nE |
| hnIeq | h.nI | `h.nI = z.nI = nTg/nF` (LayHv, hz8); needs the TIE `nTg / nF = numI`. NOT a consequence of `Ex`: TD9 states `q.nIc = numI` is "NOT nI = nTg/nF". |
| hsN hvN hsP er_hvP hsN' hvN' hsP' hvP' hsJ' hvJ' hsO hvO hsA hvA en_hsN en_hvN (16) | slot index chosen by cfg | `Hvf h off m dv s = <value>`: definitional once the datum (`er_N8 ..`) is DEFINED as `Hvf h .. s`; `_hvf_ex : Hvf h off m dv (35+i) = h.ex i` (i < 64) and `_hvf_lt` give the Ex-slots; header slots (POOL = 23, PA = 16, nPv = 20, PV = 13) are `rfl`. |
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {numR numJ nPv : ℕ}

/-- The tie hypotheses (q/u fields = placement fields); all `Prop`s, each is one `Pre`/program equality. -/
structure Sr2lnkrtTuAsTD16Tie (N nE nI nP numR numJ : ℕ) (B0 : ℕ) (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) : Prop where
  psEIc : q.psEIc = pl.psEI.c
  psPH : q.cZ + 1 = pl.psPH.c
  psLO : q.numRJ + 3 = pl.psLO.c
  psLV : q.lvN = pl.psLV.c
  psST : q.nIc = pl.psST.c
  nI : nI = pl.nI
  nLm : pl.nLm = pl.nI
  EI : q.EI = pl.ei.Src
  ED : q.ED = pl.ed.Src
  EO : q.EO = pl.ox.Tt
  oxJ : q.numR + 1 = pl.ox.nJ
  TS : q.TS = pl.st.Tt
  stJ : q.numJ = pl.st.nJ
  PH : q.PH = pl.ph.Src
  phC : q.cZ = pl.ph.nC
  LO : q.LO = pl.lo.Src
  loC : q.numRJ + 1 = pl.lo.nC
  LV : q.LV = pl.lv'.Src
  lvC : q.lvN = pl.lv'.nC
  N : N = pl.sig.N
  DD : q.DD = pl.sig.DD
  Cr : q.Cr = pl.CRa
  Cj : q.Cj = pl.CJa
  OJ : q.OJ = pl.OJa
  sbA : q.sbA = pl.sbA
  JOF : q.JOF = pl.tt.JB
  sigA : q.sigA = pl.tt.SG
  ow : sr2lnkrtTuLayOW B0 = pl.OWa
  qR : q.numR = numR
  qJ : q.numJ = numJ
  nP : nP = pl.nP
  egA : u.egA = pl.eg.A
  erA : u.erA = pl.er.A
  enA : u.enA = pl.en.A
  ecA : u.ecA = pl.ec.A
  srA : u.srA = pl.srA
  rzA : u.rzA = pl.R0
  gsA : u.gsA = pl.gsA
  nE : nE = pl.nE
  cZ : q.cZ = pl.cZ
  DUMJ : q.numRJ + 1 = pl.DUMJ

/-- The 33 non-`Hvf` PROLOGUE facts of `Sr2lnkrtTuAsNU9Hyp` (names as in NU9a). -/
structure Sr2lnkrtTuAsTD16Out (h : Sr2lnkrtTuHv) (numR numJ numI : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) : Prop where
  ps0v : h.ex 43 = pl.psEI.c
  ps1v : h.ex 44 = pl.psPH.c
  ps2v : h.ex 45 = pl.psLO.c
  ps3v : h.ex 46 = pl.psLV.c
  ps4v : h.ex 25 = pl.psST.c
  nlv : h.ex 4 = pl.nI
  eiv : h.ex 16 = pl.ei.Src
  edv : h.ex 17 = pl.ed.Src
  oxv : h.ex 41 = pl.ox.Tt ∧ h.ex 42 = pl.ox.nJ
  stv : h.ex 14 = pl.st.Tt ∧ h.ex 15 = pl.st.nJ
  phv : h.ex 18 = pl.ph.Src ∧ h.ex 21 = pl.ph.nC
  lov : h.ex 19 = pl.lo.Src ∧ h.ex 22 = pl.lo.nC
  lvv : h.ex 20 = pl.lv'.Src ∧ h.ex 23 = pl.lv'.nC
  sigv : h.ex 54 = pl.sig.N ∧ h.ex 24 = pl.sig.DD
  ttv : h.ex 6 = pl.CRa ∧ h.ex 7 = pl.CJa ∧ h.ex 8 = pl.OJa ∧ h.ex 9 = pl.sbA ∧ h.ex 10 = pl.tt.JB ∧ h.ex 11 = pl.tt.SG ∧ h.O = pl.OWa
  hnIeq : h.nI = numI
  e47 : h.ex 47 = pl.eg.A
  e48 : h.ex 48 = pl.er.A
  e49 : h.ex 49 = pl.en.A
  e50 : h.ex 50 = pl.ec.A
  e6 : h.ex 6 = pl.CRa
  e7 : h.ex 7 = pl.CJa
  e9 : h.ex 9 = pl.sbA
  enR : h.nR = numR
  e15 : h.ex 15 = numJ
  e29 : h.ex 29 = pl.nP
  e1 : h.ex 51 = pl.srA
  e2 : h.ex 52 = pl.R0
  e3 : h.ex 4 = pl.nLm
  e4 : h.ex 21 = pl.cZ
  e5 : h.ex 22 = pl.DUMJ
  hdGsv_e2 : h.ex 53 = pl.gsA
  hdGsv_e4 : h.ex 1 = pl.nE



end

end APSPResearch.Modular.SharedRows

end
end

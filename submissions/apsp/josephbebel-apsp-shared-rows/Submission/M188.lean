module

public import Submission.M10
public import Submission.M110
public import Submission.M128
public import Submission.M129
public import Submission.M13
public import Submission.M131
public import Submission.M139
public import Submission.M140
public import Submission.M142
public import Submission.M147
public import Submission.M152
public import Submission.M167
public import Submission.M171
public meta import Submission.M3
public import Submission.M49
public import Submission.M54
public import Submission.M72
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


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
# Shared-rows 2.8532298: folded histograms, the product (`ModSr2LayCoreRamHistCore`)

`sr2lchCoreBody`: `Φ := [1]`, pack the dense rectangular demand instance (`srPackRectDemHistBody`,
all-ones mask, `Bd = 1`), run the incidence-product native, extract `H_DEM` (`srExtractRectFoldBody`).
Same route as `srNodeStepHistDriver_ends` (demand half), with `Bd = 1` (the `X` entries are `0/1`)
and the extracted values bounded by `numI` instead of `capA`.

Layout (all above `HD`): `HD` (`numR·numJ·Q`), …, `EY` (`numI·numJ` ones), `PHI = EY + numI·numJ`,
`X = PHI + 1`, `Y = X + nAB·nAC·Q`, `Z = Y + nBC·nAB·Q`, `fr ≥ Z + nBC·nAC·(2Q − 1)`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light


theorem sr2lch_dims1 (rExp iExp jExp : ℚ) (M : ℕ) :
    (incMixDims [IncFactor.dense rExp iExp jExp 1] M).ACU = 1 ∧
    (incMixDims [IncFactor.dense rExp iExp jExp 1] M).ABU = 1 ∧
    (incMixDims [IncFactor.dense rExp iExp jExp 1] M).CU = 1 := by
  simp [incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow]

theorem sr2lch_dims_pos (rExp iExp jExp : ℚ) (M t : ℕ) :
    1 ≤ (incMixDims [IncFactor.dense rExp iExp jExp 1] M).BC ^ t := by
  simp only [incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow,
    List.foldr_cons, List.foldr_nil, pow_one, mul_one]
  exact Nat.one_le_pow _ _ Nat.one_le_two_pow

/-- The `X` entries of the demand instance are `0/1`. -/
theorem sr2lch_card_neg_le {w : ℕ} (s : Finset (ZMod (2 ^ w))) (e : ℕ) :
    (s.filter fun d => (-d).val = e).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  simp only [Finset.mem_filter] at ha hb
  have : -a = -b := ZMod.val_injective _ (ha.2.trans hb.2.symm)
  exact neg_inj.mp this

/-- **Extraction with the `numI` bound** (copy of `srExtractRectDemHist_ends`, all-ones mask). -/
theorem sr2lchExtract_ends {lim : Limits} {Prog : Program}
    {dp numR numI numJ w M t Bd PHI X_OUT Y_OUT Z_OUT H_DEM : ℕ} {rExp iExp jExp : ℚ}
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (hR : numR ≤ (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t)
    (hI : numI ≤ (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t)
    (hJ : numJ ≤ (incMixDims [IncFactor.dense rExp iExp jExp 1] M).BC ^ t)
    (hsegZ : Seg μ Z_OUT (incProdList (srRectDemHistInst rExp iExp jExp M t inst sr2lchAll Bd PHI
      X_OUT Y_OUT Z_OUT)))
    (hsp_Z : Z_OUT + (incMixDims [IncFactor.dense rExp iExp jExp 1] M).BC ^ t *
      (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t * (2 * 2 ^ w - 1) ≤ lim.space)
    (hsp_H : H_DEM + numR * numJ * 2 ^ w ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw2Q : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hnI : (numI : ℤ) ≤ lim.word)
    (hdisj : ∀ a, H_DEM ≤ a → a < H_DEM + numR * numJ * 2 ^ w →
      a < Z_OUT ∨ Z_OUT + (incMixDims [IncFactor.dense rExp iExp jExp 1] M).BC ^ t *
        (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t * (2 * 2 ^ w - 1) ≤ a) :
    Ends lim Prog dp srExtractRectFoldBody
      ⟨frame [(numR : ℤ), numJ, ((incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t : ℕ),
        ((2 ^ w : ℕ) : ℤ), Z_OUT, H_DEM], μ⟩
      (srExtractRectFoldSteps numR numJ (2 ^ w)) fun σ =>
        σ.loc 0 = ((numR * numJ * 2 ^ w : ℕ) : ℤ) ∧
        (∀ (v : Fin numR) (j : Fin numJ) (δ : ZMod (2 ^ w)),
          σ.mem (H_DEM + (v.val * numJ + j.val) * 2 ^ w + δ.val) =
            (srDemHist inst sr2lchAll w v j δ : ℤ)) ∧
        (∀ a, a < H_DEM ∨ H_DEM + numR * numJ * 2 ^ w ≤ a → σ.mem a = μ a) := by
  set x := srRectDemHistInst rExp iExp jExp M t inst sr2lchAll Bd PHI X_OUT Y_OUT Z_OUT
  have hlenZ : (incProdList x).length =
      (incMixDims [IncFactor.dense rExp iExp jExp 1] M).BC ^ t *
      (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t * (2 * 2 ^ w - 1) := by
    simp [x, incProdList, IncProdInst.lenZ, IncProdInst.nBC, IncProdInst.nAC, IncProdInst.nACU,
      IncProdInst.nCU, srRectDemHistInst, incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul,
      incDimsPow]
  have hfold : ∀ (v : Fin numR) (j : Fin numJ) (δ : ZMod (2 ^ w)),
      (incProdList x).getD ((j.val * x.nAC + v.val) * (2 * 2 ^ w - 1) + δ.val) 0 +
        (if δ.val + 2 ^ w < 2 * 2 ^ w - 1 then
          (incProdList x).getD ((j.val * x.nAC + v.val) * (2 * 2 ^ w - 1) + δ.val + 2 ^ w) 0
        else 0) =
      (srDemHist inst sr2lchAll w v j δ : ℤ) :=
    fun v j δ => (srRectDemHistInst_eq_demHist rExp iExp jExp M t inst sr2lchAll Bd PHI X_OUT Y_OUT
      Z_OUT hR hI hJ v j δ).2
  refine (srExtractRectFold_ends (Nat.one_le_two_pow) (sr2lch_dims_pos rExp iExp jExp M t) hR hJ
    hlenZ hsegZ hsp_Z hsp_H hsw hw2Q hdisj
    (fun a ha b hb δ hδ => by
      have hδ_eq : ((δ : ZMod (2 ^ w)).val) = δ := ZMod.val_natCast_of_lt hδ
      have hf := hfold ⟨a, ha⟩ ⟨b, hb⟩ (δ : ZMod (2 ^ w))
      rw [hδ_eq] at hf
      have hnAC_eq : x.nAC = (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t := rfl
      rw [hnAC_eq] at hf
      rw [hf, abs_of_nonneg (Int.natCast_nonneg _)]
      exact le_trans (by exact_mod_cast sr2lchM_dem_le inst ⟨a, ha⟩ ⟨b, hb⟩ (δ : ZMod (2 ^ w)))
        hnI)).mono le_rfl ?_
  rintro σ ⟨h0, hmem, hpres⟩
  refine ⟨h0, fun v j δ => ?_, hpres⟩
  rw [hmem v.val v.isLt j.val j.isLt δ.val (ZMod.val_lt δ)]; exact hfold v j δ

/-- The product. Args `0 numR, 1 numI, 2 numJ, 3 Q, 4 t, 5 d.BC, 6 d.AB, 7 d.AC, 8 nBC, 9 nAB,
10 nAC, 11 T_TAB, 12 E_OFF, 13 E_I, 14 E_D, 15 EY, 16 PHI, 17 X, 18 Y, 19 Z, 20 HD, 21 fr`. -/
def sr2lchCoreBody (iPack iIP iExt : ℕ) : Stmt :=
  .store (v 16) (k 1) ;;
  .call iPack [v 0, v 1, v 2, v 10, v 9, v 8, v 3, v 11, v 12, v 13, v 14, v 15, v 17, v 18] 22 ;;
  .call iIP [v 5, v 6, v 7, k 1, k 1, k 1, v 4, v 3, k 1, v 16, v 17, v 18, v 19, v 21] 22 ;;
  .call iExt [v 0, v 2, v 10, v 3, v 19, v 20] 22 ;;
  .set 0 (k 0)

def sr2lchCoreSteps (numR numI numJ nAC nAB nBC Q totalE TIP : ℕ) : ℕ :=
  srPackRectDemHistSteps numR numI numJ nAC nAB nBC Q totalE + TIP +
    srExtractRectFoldSteps numR numJ Q + 80

/-- The demand instance of the layout. -/
def sr2lchX {numR numI numJ w : ℕ} (rExp iExp jExp : ℚ) (M t : ℕ)
    (inst : SrListInst numR numI numJ w) (EY : ℕ) : IncProdInst :=
  let d := incMixDims [IncFactor.dense rExp iExp jExp 1] M
  let PHI := EY + numI * numJ
  let X := PHI + 1
  let Y := X + d.AB ^ t * d.AC ^ t * 2 ^ w
  let Z := Y + d.BC ^ t * d.AB ^ t * 2 ^ w
  srRectDemHistInst rExp iExp jExp M t inst sr2lchAll 1 PHI X Y Z

/-- End of the layout. -/
def sr2lchTop (numI numJ w nAC nAB nBC EY : ℕ) : ℕ :=
  EY + numI * numJ + 1 + nAB * nAC * 2 ^ w + nBC * nAB * 2 ^ w + nBC * nAC * (2 * 2 ^ w - 1)

set_option maxHeartbeats 3200000 in
theorem sr2lchCore_ends {lim : Limits} {P : Program}
    {dp iPack iIP iExt numR numI numJ w M t HD EY fr : ℕ} {rExp iExp jExp : ℚ}
    {T_IP : List ℕ → ℕ} {need_IP : List ℕ → Need}
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ)
    (hPack : P[iPack]? = some srPackRectDemHistBody)
    (hExt : P[iExt]? = some srExtractRectFoldBody)
    (hIP : ∀ (x : IncProdInst) (μ' : ℕ → ℤ) (fr' : ℕ),
      incProdTask.Pre x μ' fr' → (need_IP (incProdTask.pars x)).Ok lim fr' (dp + 1) →
      Meets lim P iIP (dp + 1) (incProdTask.args x ++ [(fr' : ℤ)]) μ' (T_IP (incProdTask.pars x))
        (incProdTask.Post x μ' fr'))
    (hR : numR ≤ (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t)
    (hI : numI ≤ (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t)
    (hJ : numJ ≤ (incMixDims [IncFactor.dense rExp iExp jExp 1] M).BC ^ t)
    (hbelow : ∀ a, sr2stIn csr a → a < HD)
    (hTe : csr.T_TAB + numI * numJ ≤ HD) (hE0 : csr.E_OFF + numR + 1 ≤ HD)
    (hE1 : csr.E_I + csr.eOff numR ≤ HD) (hE2 : csr.E_D + csr.eOff numR ≤ HD)
    (hHD : HD + numR * numJ * 2 ^ w ≤ EY)
    (hEY : ∀ q < numI * numJ, μ (EY + q) = 1)
    (hfr : sr2lchTop numI numJ w ((incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ t)
      ((incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ t)
      ((incMixDims [IncFactor.dense rExp iExp jExp 1] M).BC ^ t) EY ≤ fr)
    (hsp : fr ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw2Q : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word) (hnI : (numI : ℤ) ≤ lim.word)
    (hok : (need_IP (incProdTask.pars (sr2lchX rExp iExp jExp M t inst EY))).Ok lim fr (dp + 1)) :
    let d := incMixDims [IncFactor.dense rExp iExp jExp 1] M
    let nAC : ℕ := d.AC ^ t; let nAB : ℕ := d.AB ^ t; let nBC : ℕ := d.BC ^ t
    let Q : ℕ := 2 ^ w
    let PHI := EY + numI * numJ
    let X := PHI + 1
    let Y := X + nAB * nAC * Q
    let Z := Y + nBC * nAB * Q
    Ends lim P dp (sr2lchCoreBody iPack iIP iExt)
      ⟨frame [(numR : ℤ), (numI : ℤ), (numJ : ℤ), (Q : ℤ), (t : ℤ), (d.BC : ℤ), (d.AB : ℤ),
        (d.AC : ℤ), (nBC : ℤ), (nAB : ℤ), (nAC : ℤ), (csr.T_TAB : ℤ), (csr.E_OFF : ℤ),
        (csr.E_I : ℤ), (csr.E_D : ℤ), (EY : ℤ), (PHI : ℤ), (X : ℤ), (Y : ℤ), (Z : ℤ), (HD : ℤ),
        (fr : ℤ)], μ⟩
      (sr2lchCoreSteps numR numI numJ nAC nAB nBC Q (csr.eOff numR)
        (T_IP (incProdTask.pars (sr2lchX rExp iExp jExp M t inst EY)))) fun σ =>
        σ.loc 0 = 0 ∧
        (∀ (v : Fin numR) (j : Fin numJ) (δ : ZMod (2 ^ w)),
          σ.mem (HD + (v.val * numJ + j.val) * Q + δ.val) = (srDemHist inst sr2lchAll w v j δ : ℤ)) ∧
        ∀ a < HD, σ.mem a = μ a := by
  intro d nAC nAB nBC Q PHI X Y Z
  have hd1 := sr2lch_dims1 rExp iExp jExp M
  have hQ1 : 1 ≤ Q := Nat.one_le_two_pow
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  have hdp : dp + 1 ≤ lim.depth := by have := hok.depth; omega
  have hlenZ2 : nBC * nAC * (2 * Q - 1) ≤ nBC * nAC * (2 * Q) :=
    Nat.mul_le_mul_left _ (by omega)
  unfold sr2lchTop at hfr
  change EY + numI * numJ + 1 + nAB * nAC * Q + nBC * nAB * Q + nBC * nAC * (2 * Q - 1) ≤ fr
    at hfr
  have hZ : Z = EY + numI * numJ + 1 + nAB * nAC * Q + nBC * nAB * Q := rfl
  have hYd : Y = EY + numI * numJ + 1 + nAB * nAC * Q := rfl
  have hXd : X = EY + numI * numJ + 1 := rfl
  have hPd : PHI = EY + numI * numJ := rfl
  have hlow : ∀ a, sr2stIn csr a → a < HD := hbelow
  have hspT : csr.T_TAB + numI * numJ ≤ lim.space := by omega
  have hspE0 : csr.E_OFF + numR + 1 ≤ lim.space := by omega
  have hspE1 : csr.E_I + csr.eOff numR ≤ lim.space := by omega
  have hspE2 : csr.E_D + csr.eOff numR ≤ lim.space := by omega
  unfold sr2lchCoreBody sr2lchCoreSteps
  set l0 : ℕ → ℤ := frame [(numR : ℤ), (numI : ℤ), (numJ : ℤ), (Q : ℤ), (t : ℤ), (d.BC : ℤ),
    (d.AB : ℤ), (d.AC : ℤ), (nBC : ℤ), (nAB : ℤ), (nAC : ℤ), (csr.T_TAB : ℤ), (csr.E_OFF : ℤ),
    (csr.E_I : ℤ), (csr.E_D : ℤ), (EY : ℤ), (PHI : ℤ), (X : ℤ), (Y : ℤ), (Z : ℤ), (HD : ℤ),
    (fr : ℤ)] with hl0
  -- Step 1: Φ = [1]
  refine sr_storeThen PHI 1 ?_
    ⟨sr_gv_var (by simp [hl0, frame]), sr_gv_const (c := 1) hw1, by omega⟩
    (by simp only [Expr.cost]; omega)
  set μ1 := Function.update μ PHI 1 with hμ1
  have hpres1 : ∀ a, a ≠ PHI → μ1 a = μ a := fun a ha => Function.update_of_ne ha _ _
  have hcsr1 : ∀ a, sr2stIn csr a → μ1 a = μ a := fun a ha => hpres1 a (by
    have := hlow a ha; omega)
  set csr1 := sr2nlCsrMove csr hcsr1 with hcsr1d
  have c1T : csr1.T_TAB = csr.T_TAB := rfl
  have c1E0 : csr1.E_OFF = csr.E_OFF := rfl
  have c1E1 : csr1.E_I = csr.E_I := rfl
  have c1E2 : csr1.E_D = csr.E_D := rfl
  have c1eO : csr1.eOff = csr.eOff := rfl
  have hEY1 : ∀ (i : Fin numI) (j : Fin numJ),
      μ1 (EY + i.val * numJ + j.val) = if sr2lchAll i j then 1 else 0 := by
    intro i j
    have hij : i.val * numJ + j.val < numI * numJ := by
      have := Nat.mul_le_mul_right numJ i.isLt; rw [Nat.succ_mul] at this; omega
    rw [hpres1 _ (by omega), Nat.add_assoc, hEY _ hij]; rfl
  -- Step 2: pack
  have hEndsPack := srPackRectDemHist_ends (Prog := P) (dp := dp + 1) (Bd := 1) (PHI := PHI)
    (Z_OUT := Z) (X_OUT := X) (Y_OUT := Y) csr1 hEY1 hR hI hJ
    ⟨by rw [c1T]; exact hspT, by rw [c1E0]; exact hspE0, by rw [c1E1, c1eO]; exact hspE1,
      by rw [c1E2, c1eO]; exact hspE2, by omega⟩
    (by change X + nAB * nAC * Q ≤ lim.space; omega)
    (by change Y + nBC * nAB * Q ≤ lim.space; omega) hsw hw1
    (fun a ha1 _ => ⟨Or.inr (by rw [c1T]; omega), Or.inr (by rw [c1E0]; omega),
      Or.inr (by rw [c1E1, c1eO]; omega), Or.inr (by rw [c1E2, c1eO]; omega), Or.inr (by omega)⟩)
    (fun a ha1 _ => ⟨Or.inr (by rw [c1T]; omega), Or.inr (by omega),
      Or.inr (by change X + nAB * nAC * Q ≤ a; omega)⟩)
  have hMPack : Meets lim P iPack (dp + 1)
      [(numR : ℤ), numI, numJ, nAC, nAB, nBC, Q,
       csr.T_TAB, csr.E_OFF, csr.E_I, csr.E_D, EY, X, Y] μ1
      (srPackRectDemHistSteps numR numI numJ nAC nAB nBC Q (csr.eOff numR))
      (fun r μ' => r = 0 ∧ Seg μ' X (sr2lchX rExp iExp jExp M t inst EY).X ∧
        Seg μ' Y (sr2lchX rExp iExp jExp M t inst EY).Y ∧
        ∀ a, (a < X ∨ X + nAB * nAC * Q ≤ a) → (a < Y ∨ Y + nBC * nAB * Q ≤ a) → μ' a = μ1 a) :=
    Meets.of_body hPack hEndsPack
  refine Ends.callThen hMPack ?_ (by simp [Expr.Safe, Expr.val, hl0, frame, Q]) (by omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  rintro r2 μ2 ⟨_, hsegX, hsegY, hpres2⟩
  -- Step 3: the product
  set xD := sr2lchX rExp iExp jExp M t inst EY with hxD
  have hPre : incProdTask.Pre xD μ2 fr :=
    { L_pos := hQ1, split := srRectDemHistInst_split _ _ _ _ _ _ _ _ _ _ _ _,
      lenΦ := by simp [xD, sr2lchX, IncProdInst.lenΦ, srRectDemHistInst, hd1.1, hd1.2.1, hd1.2.2],
      lenX := by
        simp [xD, sr2lchX, IncProdInst.lenX, IncProdInst.nAB, IncProdInst.nAC, IncProdInst.nABU,
          IncProdInst.nACU, srRectDemHistInst, hd1.1, hd1.2.1]
      lenY := by
        simp [xD, sr2lchX, IncProdInst.lenY, IncProdInst.nBC, IncProdInst.nAB, IncProdInst.nABU,
          IncProdInst.nCU, srRectDemHistInst, hd1.2.1, hd1.2.2]
      binΦ := by simp [xD, sr2lchX, srRectDemHistInst],
      segΦ := fun k hk => by
        have hk0 : k = 0 := by simp [xD, sr2lchX, srRectDemHistInst] at hk; omega
        subst hk0
        simp only [xD, sr2lchX, srRectDemHistInst, add_zero, List.getElem_cons_zero]
        rw [hpres2 PHI (Or.inl (by omega)) (Or.inl (by omega))]
        exact Function.update_self _ _ _,
      segX := hsegX, segY := hsegY,
      bdX := fun v hv => by
        simp only [xD, sr2lchX, srRectDemHistInst, List.mem_map, List.mem_range] at hv
        rcases hv with ⟨idx, _, rfl⟩
        split_ifs with h
        · rw [abs_of_nonneg (Int.natCast_nonneg _)]
          exact_mod_cast sr2lch_card_neg_le _ _
        · simp,
      bdY := fun v hv => by
        simp only [xD, sr2lchX, srRectDemHistInst, List.mem_map, List.mem_range] at hv
        rcases hv with ⟨idx, _, rfl⟩
        split_ifs <;> simp [xD, sr2lchX, srRectDemHistInst],
      belowΦ := by
        simp [xD, sr2lchX, IncProdInst.lenΦ, srRectDemHistInst, hd1.1, hd1.2.1, hd1.2.2]; omega,
      belowX := by
        simp [xD, sr2lchX, IncProdInst.lenX, IncProdInst.nAB, IncProdInst.nAC, IncProdInst.nABU,
          IncProdInst.nACU, srRectDemHistInst, hd1.1, hd1.2.1]
        try (change X + nAB * nAC * Q ≤ Z; omega),
      belowY := by
        simp [xD, sr2lchX, IncProdInst.lenY, IncProdInst.nBC, IncProdInst.nAB, IncProdInst.nABU,
          IncProdInst.nCU, srRectDemHistInst, hd1.2.1, hd1.2.2]
        try (change Y + nBC * nAB * Q ≤ Z; omega),
      belowZ := by
        simp [xD, sr2lchX, IncProdInst.lenZ, IncProdInst.nBC, IncProdInst.nAC, IncProdInst.nACU,
          IncProdInst.nCU, srRectDemHistInst, hd1.1, hd1.2.2]
        change Z + nBC * nAC * (2 * Q - 1) ≤ fr; omega }
  have hArgs : [v 5, v 6, v 7, k 1, k 1, k 1, v 4, v 3, k 1, v 16, v 17, v 18, v 19, v 21].map
      (Expr.val ⟨Function.update l0 22 r2, μ2⟩) = incProdTask.args xD ++ [(fr : ℤ)] := by
    simp [hl0, frame, incProdTask, xD, sr2lchX, srRectDemHistInst, d, Q, hd1.1, hd1.2.1,
      hd1.2.2, PHI, X, Y, Z, nAB, nAC, nBC]
  have hMIP := hIP xD μ2 fr hPre hok
  rw [← hArgs] at hMIP
  refine Ends.callThen hMIP ?_ ⟨by simp [Expr.Safe, hw1], rfl⟩ (by omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  rintro r3 μ3 ⟨hsegZ, hkept3⟩
  -- Step 4: extract
  have hEndsExt := sr2lchExtract_ends (Prog := P) (dp := dp + 1) (Bd := 1) (PHI := PHI)
    (X_OUT := X) (Y_OUT := Y) (Z_OUT := Z) (H_DEM := HD) (inst := inst) (μ := μ3) hR hI hJ hsegZ
    (by change Z + nBC * nAC * (2 * Q - 1) ≤ lim.space; omega) (by omega) hsw hw2Q hnI
    (fun a _ ha2 => Or.inl (by change a < Z; omega))
  have hMExt : Meets lim P iExt (dp + 1) [(numR : ℤ), numJ, (nAC : ℕ), (Q : ℤ), Z, HD] μ3
      (srExtractRectFoldSteps numR numJ Q)
      (fun r μ' => r = ((numR * numJ * Q : ℕ) : ℤ) ∧
        (∀ (v : Fin numR) (j : Fin numJ) (δ : ZMod (2 ^ w)),
          μ' (HD + (v.val * numJ + j.val) * Q + δ.val) = (srDemHist inst sr2lchAll w v j δ : ℤ)) ∧
        ∀ a, a < HD ∨ HD + numR * numJ * Q ≤ a → μ' a = μ3 a) :=
    Meets.of_body hExt hEndsExt
  refine Ends.callThen hMExt ?_ (by simp [Expr.Safe, Expr.val, hl0, frame, Q]) (by omega)
    (by simp only [List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  rintro r4 μ4 ⟨_, hH4, hpres4⟩
  refine Ends.setLast ?_ (by light_side) (by light_time)
  refine ⟨by simp, hH4, fun a ha => ?_⟩
  show μ4 a = μ a
  have hlZ : xD.lenZ = nBC * nAC * (2 * Q - 1) := by
    simp [xD, sr2lchX, IncProdInst.lenZ, IncProdInst.nBC, IncProdInst.nAC, IncProdInst.nACU,
      IncProdInst.nCU, srRectDemHistInst, hd1.1, hd1.2.2, nBC, nAC, d, Q]
  rw [hpres4 a (Or.inl ha), hkept3 a ⟨by omega, by rw [hlZ]; left; show a < Z; omega⟩,
    hpres2 a (Or.inl (by omega)) (Or.inl (by omega)), hpres1 a (by omega)]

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
# Shared-rows 2.8532298: folded histograms, driver fragments (`ModSr2LayCoreRamHistDrv`)
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## Tile table -/

/-- The table chain: if `si = n + m` set registers `16..19` to the entry `m`. -/
def sr2lchTab : List (ℕ × ℕ × ℕ × ℕ) → ℕ → Stmt
  | [], _ => .skip
  | e :: es, n => .ite (v 15 =' k n)
      (.set 16 (k e.1) ;; .set 17 (k e.2.1) ;; .set 18 (k e.2.2.1) ;; .set 19 (k e.2.2.2))
      (sr2lchTab es (n + 1))

/-- The locals after the table. -/
def sr2lchTabLoc (loc : ℕ → ℤ) (e : ℕ × ℕ × ℕ × ℕ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update (Function.update loc 16 e.1) 17 e.2.1) 18
    e.2.2.1) 19 e.2.2.2

theorem sr2lchTab_ends {lim : Limits} {P : Program} {d : ℕ} :
    ∀ (es : List (ℕ × ℕ × ℕ × ℕ)) (n m : ℕ) (hm : m < es.length) (loc μ : ℕ → ℤ),
      loc 15 = ((n + m : ℕ) : ℤ) →
      (∀ e ∈ es, (e.1 : ℤ) ≤ lim.word ∧ (e.2.1 : ℤ) ≤ lim.word ∧ (e.2.2.1 : ℤ) ≤ lim.word ∧
        (e.2.2.2 : ℤ) ≤ lim.word) →
      (∀ c < n + es.length, (c : ℤ) ≤ lim.word) →
      Ends lim P d (sr2lchTab es n) ⟨loc, μ⟩ (5 * es.length + 10) fun σ =>
        σ.loc = sr2lchTabLoc loc es[m] ∧ σ.mem = μ
  | [], _, _, hm, _, _, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | e :: es, n, m, hm, loc, μ, h15, hw, hc => by
    have hwe := hw e (List.mem_cons_self ..)
    refine Ends.ite (5 * es.length + 10) ⟨trivial, (sr_gv_const (c := n) (hc n (by simp))).1⟩
      ?_ ?_ (by simp [Cond.cost, Expr.cost]; omega)
    · intro hh
      have hm0 : m = 0 := by
        have : ((n + m : ℕ) : ℤ) = n := by simpa [Cond.Holds, Expr.val, h15] using hh
        omega
      subst hm0
      refine sr_setThen _ ?_ (sr_gv_const hwe.1) (by simp [Expr.cost])
      refine sr_setThen _ ?_ (sr_gv_const hwe.2.1) (by simp [Expr.cost])
      refine sr_setThen _ ?_ (sr_gv_const hwe.2.2.1) (by simp [Expr.cost])
      refine sr_set _ ⟨rfl, rfl⟩ (sr_gv_const hwe.2.2.2) (by simp [Expr.cost])
    · intro hh
      have hm0 : m ≠ 0 := by
        rintro rfl; apply hh; simp [Cond.Holds, Expr.val, h15]
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have := sr2lchTab_ends (lim := lim) (P := P) (d := d) es (n + 1) m' (by simpa using hm) loc μ (by rw [h15]; push_cast; ring)
        (fun e' he' => hw e' (List.mem_cons_of_mem _ he'))
        (fun c hc' => hc c (by simp; omega))
      exact this.mono (by omega) fun σ h => by simpa using h

/-! ## The `t` loop -/

/-- `t := 0, pw := 1, nAC := nAB := nBC := 1; while pw ≤ N: multiply`. Registers: `0 N, 16 PM,
17 dAC, 18 dAB, 19 dBC, 20 t, 21 pw, 22 nAC, 23 nAB, 24 nBC`. -/
def sr2lchTLoop : Stmt :=
  .set 20 (k 0) ;; .set 21 (k 1) ;; .set 22 (k 1) ;; .set 23 (k 1) ;; .set 24 (k 1) ;;
  .while (v 21 <' v 0 +' k 1)
    (.set 21 (v 21 *' v 16) ;; .set 22 (v 22 *' v 17) ;; .set 23 (v 23 *' v 18) ;;
     .set 24 (v 24 *' v 19) ;; .set 20 (v 20 +' k 1))

def sr2lchTLoc (loc : ℕ → ℤ) (PM a b c j : ℕ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update (Function.update (Function.update loc 20 j)
    21 (PM ^ j : ℕ)) 22 (a ^ j : ℕ)) 23 (b ^ j : ℕ)) 24 (c ^ j : ℕ)

theorem sr2lchTLoc_zero (loc : ℕ → ℤ) (PM a b c : ℕ) :
    sr2lchTLoc loc PM a b c 0 = Function.update (Function.update (Function.update (Function.update
      (Function.update loc 20 0) 21 1) 22 1) 23 1) 24 1 := by
  simp [sr2lchTLoc]

theorem sr2lchTLoc_step (loc : ℕ → ℤ) (PM a b c j : ℕ) :
    Function.update (Function.update (Function.update (Function.update (Function.update
      (sr2lchTLoc loc PM a b c j) 21 (PM ^ (j + 1) : ℕ)) 22 (a ^ (j + 1) : ℕ)) 23
      (b ^ (j + 1) : ℕ)) 24 (c ^ (j + 1) : ℕ)) 20 ((j + 1 : ℕ) : ℤ) =
    sr2lchTLoc loc PM a b c (j + 1) := by
  funext x
  simp only [sr2lchTLoc, Function.update_apply]
  split_ifs <;> simp_all

theorem sr2lchTLoop_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ}
    {N PM a b c : ℕ} (hPM : 2 ≤ PM) (hN1 : 1 ≤ N) (h0 : loc 0 = N) (h16 : loc 16 = PM)
    (h17 : loc 17 = a) (h18 : loc 18 = b) (h19 : loc 19 = c)
    (hw : ∀ j ≤ Nat.log PM N + 1, ((PM ^ j : ℕ) : ℤ) ≤ lim.word ∧ ((a ^ j : ℕ) : ℤ) ≤ lim.word ∧
      ((b ^ j : ℕ) : ℤ) ≤ lim.word ∧ ((c ^ j : ℕ) : ℤ) ≤ lim.word)
    (hN : ((N + 1 : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d sr2lchTLoop ⟨loc, μ⟩ (30 * (Nat.log PM N + 1) + 30) fun σ =>
      σ.loc = sr2lchTLoc loc PM a b c (Nat.log PM N + 1) ∧ σ.mem = μ := by
  set n := Nat.log PM N + 1 with hn
  have hlow : ∀ j < n, PM ^ j ≤ N := fun j hj =>
    le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_log_le_self PM (by omega))
  have hhi : N < PM ^ n := Nat.lt_pow_succ_log_self (by omega) N
  have hw1 : (1 : ℤ) ≤ lim.word := by push_cast at hN; omega
  unfold sr2lchTLoop
  refine sr_setThen 0 ?_ (sr_gv_const (c := 0) (by omega)) (by simp [Expr.cost])
  refine sr_setThen 1 ?_ (sr_gv_const (c := 1) hw1) (by simp [Expr.cost])
  refine sr_setThen 1 ?_ (sr_gv_const (c := 1) hw1) (by simp [Expr.cost])
  refine sr_setThen 1 ?_ (sr_gv_const (c := 1) hw1) (by simp [Expr.cost])
  refine sr_setThen 1 ?_ (sr_gv_const (c := 1) hw1) (by simp [Expr.cost])
  rw [← sr2lchTLoc_zero]
  let I (j : ℕ) (σ : State) : Prop := σ.loc = sr2lchTLoc loc PM a b c j ∧ σ.mem = μ
  have hNc : SrGives lim ⟨sr2lchTLoc loc PM a b c 0, μ⟩ (v 0) (N : ℤ) := sr_gv_var (by
    simp [sr2lchTLoc, h0])
  refine Ends.whileConst I n 20 ⟨rfl, rfl⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost]; omega)
  · rintro j ⟨loc', μ'⟩ hj ⟨hl, hm⟩
    dsimp only at hl hm
    subst hl; subst μ'
    have g0 : SrGives lim ⟨sr2lchTLoc loc PM a b c j, μ⟩ (v 0 +' k 1) ((N + 1 : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var (by simp [sr2lchTLoc, h0])) (sr_gv_const (c := 1) hw1) hN
    refine ⟨⟨trivial, g0.1⟩, ?_, ?_⟩
    · show Expr.val _ (v 21) < Expr.val _ (v 0 +' k 1)
      rw [g0.2]; simp only [Expr.val, sr2lchTLoc, Function.update_apply]; simp
      exact_mod_cast hlow j hj
    obtain ⟨w1, w2, w3, w4⟩ := hw (j + 1) (by omega)
    refine sr_setThen ((PM ^ (j + 1) : ℕ) : ℤ) ?_ (sr2lchGvEq (sr_gv_mulN (sr_gv_var (w := ((PM ^ j : ℕ) : ℤ)) (by
      simp [sr2lchTLoc])) (sr_gv_var (w := ((PM : ℕ) : ℤ)) (by simp [sr2lchTLoc, h16])) (by rw [← pow_succ]; exact w1))
      (by rw [pow_succ])) (by simp [Expr.cost])
    refine sr_setThen ((a ^ (j + 1) : ℕ) : ℤ) ?_ (sr2lchGvEq (sr_gv_mulN (sr_gv_var (w := ((a ^ j : ℕ) : ℤ)) (by
      simp [sr2lchTLoc])) (sr_gv_var (w := ((a : ℕ) : ℤ)) (by simp [sr2lchTLoc, h17])) (by rw [← pow_succ]; exact w2))
      (by rw [pow_succ])) (by simp [Expr.cost])
    refine sr_setThen ((b ^ (j + 1) : ℕ) : ℤ) ?_ (sr2lchGvEq (sr_gv_mulN (sr_gv_var (w := ((b ^ j : ℕ) : ℤ)) (by
      simp [sr2lchTLoc])) (sr_gv_var (w := ((b : ℕ) : ℤ)) (by simp [sr2lchTLoc, h18])) (by rw [← pow_succ]; exact w3))
      (by rw [pow_succ])) (by simp [Expr.cost])
    refine sr_setThen ((c ^ (j + 1) : ℕ) : ℤ) ?_ (sr2lchGvEq (sr_gv_mulN (sr_gv_var (w := ((c ^ j : ℕ) : ℤ)) (by
      simp [sr2lchTLoc])) (sr_gv_var (w := ((c : ℕ) : ℤ)) (by simp [sr2lchTLoc, h19])) (by rw [← pow_succ]; exact w4))
      (by rw [pow_succ])) (by simp [Expr.cost])
    refine sr_set ((j + 1 : ℕ) : ℤ) ⟨sr2lchTLoc_step loc PM a b c j, rfl⟩
      (sr_gv_addN (sr_gv_var (w := ((j : ℕ) : ℤ)) (by simp [sr2lchTLoc])) (sr_gv_const (c := 1) hw1) (by
        have : ((j + 1 : ℕ) : ℤ) ≤ ((N + 1 : ℕ) : ℤ) := by
          have := hlow j hj
          have : j < PM ^ j := Nat.lt_pow_self (by omega)
          push_cast; omega
        omega)) (by simp [Expr.cost])
  · rintro ⟨loc', μ'⟩ ⟨hl, hm⟩
    dsimp only at hl hm
    subst hl; subst μ'
    have g0 : SrGives lim ⟨sr2lchTLoc loc PM a b c n, μ⟩ (v 0 +' k 1) ((N + 1 : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var (by simp [sr2lchTLoc, h0])) (sr_gv_const (c := 1) hw1) hN
    refine ⟨⟨trivial, g0.1⟩, ?_, rfl, rfl⟩
    show ¬ Expr.val _ (v 21) < Expr.val _ (v 0 +' k 1)
    rw [g0.2]; simp only [Expr.val, sr2lchTLoc, Function.update_apply]; simp
    exact_mod_cast hhi

/-! ## The all-ones mask -/

/-- `for q < numI·numJ: EY[q] := 1`. Registers `2 numI, 3 numJ, 31 q, 33 EY`. -/
def sr2lchEYFill : Stmt := Stmt.for 31 (v 2 *' v 3) (.store (v 33 +' v 31) (k 1))

theorem sr2lchEYFill_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ}
    {nI nJ EY : ℕ} (h2 : loc 2 = nI) (h3 : loc 3 = nJ) (h33 : loc 33 = EY)
    (hsp : EY + nI * nJ ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Ends lim P d sr2lchEYFill ⟨loc, μ⟩ (20 * (nI * nJ) + 10) fun σ =>
      σ.loc = Function.update loc 31 ((nI * nJ : ℕ) : ℤ) ∧ (∀ q < nI * nJ, σ.mem (EY + q) = 1) ∧
      ∀ a, (a < EY ∨ EY + nI * nJ ≤ a) → σ.mem a = μ a := by
  have hsp' : ∀ n : ℕ, n ≤ lim.space → (n : ℤ) ≤ lim.word := fun n hn => by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast hn
    omega
  let I (j : ℕ) (μ' : ℕ → ℤ) : Prop :=
    (∀ q < j, μ' (EY + q) = 1) ∧ ∀ a, (a < EY ∨ EY + j ≤ a) → μ' a = μ a
  refine Ends.forMem I (nI * nJ) 8 ⟨fun q hq => absurd hq (Nat.not_lt_zero _), fun _ _ => rfl⟩
    ?_ ?_ ?_ (hsp' _ (by omega)) (by light_time)
  · intro j μ' hj ⟨hz, hout⟩
    set lj := Function.update loc 31 (j : ℤ) with hlj
    have gA : SrGives lim ⟨lj, μ'⟩ (v 33 +' v 31) ((EY + j : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var (by simp [hlj, h33])) (sr_gv_var (by simp [hlj])) (hsp' _ (by omega))
    refine sr_store (EY + j) 1 ?_ ⟨gA, sr_gv_const (c := 1) (by have := hsp' (EY + j) (by omega); omega), by omega⟩
      (by simp [Expr.cost])
    refine ⟨rfl, fun q hq => ?_, fun a ha => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
      · dsimp only; rw [Function.update_of_ne (by omega)]; exact hz q hq
      · simp
    · dsimp only; rw [Function.update_of_ne (by omega)]; exact hout a (by omega)
  · intro μ' hI; exact ⟨rfl, hI⟩
  · intro j μ' _ _
    exact (sr_gv_mulN (sr_gv_var (by simp [h2])) (sr_gv_var (by simp [h3])) (hsp' _ (by omega)))

/-! ## `(w + 1)·Q` -/

/-- `S := 0; p := 1; while p ≤ Q: S += Q, p *= 2`. Registers `4 Q, 29 S, 30 p`. -/
def sr2lchSLoop : Stmt :=
  .set 29 (k 0) ;; .set 30 (k 1) ;;
  .while (v 30 <' v 4 +' k 1) (.set 29 (v 29 +' v 4) ;; .set 30 (v 30 *' k 2))

theorem sr2lchSLoop_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ} {w : ℕ}
    (h4 : loc 4 = ((2 ^ w : ℕ) : ℤ)) (hS : (((w + 1) * 2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (h2Q : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d sr2lchSLoop ⟨loc, μ⟩ (20 * (w + 1) + 20) fun σ =>
      σ.loc = Function.update (Function.update loc 29 (((w + 1) * 2 ^ w : ℕ) : ℤ)) 30
        ((2 ^ (w + 1) : ℕ) : ℤ) ∧ σ.mem = μ := by
  have hw1 : (1 : ℤ) ≤ lim.word := by
    have : (1 : ℤ) ≤ ((2 * 2 ^ w : ℕ) : ℤ) := by
      exact_mod_cast (by have := Nat.one_le_two_pow (n := w); omega : 1 ≤ 2 * 2 ^ w)
    omega
  unfold sr2lchSLoop
  refine sr_setThen 0 ?_ (sr_gv_const (c := 0) (by omega)) (by simp [Expr.cost])
  refine sr_setThen 1 ?_ (sr_gv_const (c := 1) hw1) (by simp [Expr.cost])
  let I (j : ℕ) (σ : State) : Prop :=
    σ.loc = Function.update (Function.update loc 29 ((j * 2 ^ w : ℕ) : ℤ)) 30 ((2 ^ j : ℕ) : ℤ) ∧
      σ.mem = μ
  have hQ1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have gC : ∀ l : ℕ → ℤ, l 4 = ((2 ^ w : ℕ) : ℤ) →
      SrGives lim ⟨l, μ⟩ (v 4 +' k 1) ((2 ^ w + 1 : ℕ) : ℤ) := fun l hl =>
    sr_gv_addN (sr_gv_var hl) (sr_gv_const (c := 1) hw1) (by push_cast at h2Q ⊢; omega)
  refine Ends.whileConst I (w + 1) 10 ⟨by simp, rfl⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost]; omega)
  · rintro j ⟨loc', μ'⟩ hj ⟨hl, hm⟩
    dsimp only at hl hm
    subst hl; subst μ'
    have hpj : 2 ^ j ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
    have g := gC (Function.update (Function.update loc 29 ((j * 2 ^ w : ℕ) : ℤ)) 30
      ((2 ^ j : ℕ) : ℤ)) (by simp [h4])
    refine ⟨⟨trivial, g.1⟩, ?_, ?_⟩
    · show Expr.val _ (v 30) < Expr.val _ (v 4 +' k 1)
      rw [g.2]; simp only [Expr.val, Function.update_self]
      exact_mod_cast Nat.lt_succ_of_le hpj
    refine sr_setThen (((j + 1) * 2 ^ w : ℕ) : ℤ) ?_ (sr2lchGvEq (sr_gv_addN
      (sr_gv_var (w := ((j * 2 ^ w : ℕ) : ℤ)) (by simp)) (sr_gv_var (w := ((2 ^ w : ℕ) : ℤ))
        (by simp [h4])) (by
          have : (j * 2 ^ w + 2 ^ w : ℕ) ≤ (w + 1) * 2 ^ w := by nlinarith
          exact le_trans (by exact_mod_cast this) hS)) (by push_cast; ring))
      (by simp [Expr.cost])
    refine sr_set ((2 ^ (j + 1) : ℕ) : ℤ) ⟨?_, rfl⟩ (sr2lchGvEq (sr_gv_mulN
      (sr_gv_var (w := ((2 ^ j : ℕ) : ℤ)) (by simp)) (sr_gv_const (c := 2) (by omega))
        (le_trans (by exact_mod_cast (show 2 ^ j * 2 ≤ 2 * 2 ^ w by omega)) h2Q))
      (by rw [pow_succ])) (by simp [Expr.cost])
    funext x; simp only [Function.update_apply]; split_ifs <;> simp_all
  · rintro ⟨loc', μ'⟩ ⟨hl, hm⟩
    dsimp only at hl hm
    subst hl; subst μ'
    have g := gC (Function.update (Function.update loc 29 (((w + 1) * 2 ^ w : ℕ) : ℤ)) 30
      ((2 ^ (w + 1) : ℕ) : ℤ)) (by simp [h4])
    refine ⟨⟨trivial, g.1⟩, ?_, rfl, rfl⟩
    show ¬ Expr.val _ (v 30) < Expr.val _ (v 4 +' k 1)
    rw [g.2]; simp only [Expr.val, Function.update_self]
    have : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [pow_succ]; ring
    have h1w := Nat.one_le_two_pow (n := w)
    rw [this]; exact_mod_cast (show ¬ (2 * 2 ^ w < 2 ^ w + 1) by omega)

/-! ## Empty CSR regions -/

/-- The CSR with the pointers of empty `T`, `E_I`, `E_D` regions set to `0`. -/
def sr2lchSan {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) : SrListCsr inst μ where
  T_TAB := if numI * numJ = 0 then 0 else csr.T_TAB
  E_OFF := csr.E_OFF
  E_I := if csr.eOff numR = 0 then 0 else csr.E_I
  E_D := if csr.eOff numR = 0 then 0 else csr.E_D
  L_OFF := csr.L_OFF
  L_VAL := csr.L_VAL
  eOff := csr.eOff
  eI := csr.eI
  eD := csr.eD
  lOff := csr.lOff
  hT := fun i j => by
    have : numI * numJ ≠ 0 := Nat.mul_ne_zero (by have := i.isLt; omega) (by have := j.isLt; omega)
    rw [if_neg this]; exact csr.hT i j
  heOff_zero := csr.heOff_zero
  heOff_mono := csr.heOff_mono
  heOff_mem := csr.heOff_mem
  he_mem := fun p hp => by
    rw [if_neg (by omega), if_neg (by omega)]; exact csr.he_mem p hp
  he_sound := csr.he_sound
  he_nodup := csr.he_nodup
  he_complete := csr.he_complete
  hlOff_zero := csr.hlOff_zero
  hlOff_mono := csr.hlOff_mono
  hlOff_mem := csr.hlOff_mem
  hl_len := csr.hl_len
  hl_sorted := csr.hl_sorted
  hl_mem_iff := csr.hl_mem_iff

theorem sr2lchSan_in {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (a : ℕ) : sr2stIn (sr2lchSan csr) a → sr2stIn csr a := by
  unfold sr2stIn sr2lchSan
  simp only
  intro h
  rcases h with h | h | h | h | h | h
  · by_cases h0 : numI * numJ = 0
    · rw [if_pos h0] at h; omega
    · rw [if_neg h0] at h; exact Or.inl h
  · exact Or.inr (Or.inl h)
  · by_cases h0 : csr.eOff numR = 0
    · rw [if_pos h0] at h; omega
    · rw [if_neg h0] at h; exact Or.inr (Or.inr (Or.inl h))
  · by_cases h0 : csr.eOff numR = 0
    · rw [if_pos h0] at h; omega
    · rw [if_neg h0] at h; exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

theorem sr2lchSan_bounds {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) {H : ℕ} (h : ∀ a, sr2stIn csr a → a < H) :
    (sr2lchSan csr).T_TAB + numI * numJ ≤ H ∧ (sr2lchSan csr).E_OFF + numR + 1 ≤ H ∧
    (sr2lchSan csr).E_I + csr.eOff numR ≤ H ∧ (sr2lchSan csr).E_D + csr.eOff numR ≤ H := by
  unfold sr2lchSan; simp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · split_ifs with h0
    · omega
    · have := h (csr.T_TAB + numI * numJ - 1) (Or.inl ⟨by omega, by omega⟩); omega
  · have := h (csr.E_OFF + numR) (Or.inr (Or.inl ⟨by omega, by omega⟩)); omega
  · split_ifs with h0
    · omega
    · have := h (csr.E_I + csr.eOff numR - 1) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      omega
  · split_ifs with h0
    · omega
    · have := h (csr.E_D + csr.eOff numR - 1)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
      omega

/-- Sanitizing. Registers `1 numR, 2 numI, 3 numJ, 5 T_TAB, 6 E_OFF, 7 E_I, 8 E_D`; writes
`25 T', 28 eOff numR, 26 E_I', 27 E_D'`. -/
def sr2lchSanBody : Stmt :=
  .ite (v 2 *' v 3 =' k 0) (.set 25 (k 0)) (.set 25 (v 5)) ;;
  .set 28 (M (v 6 +' v 1)) ;;
  .ite (v 28 =' k 0) (.set 26 (k 0) ;; .set 27 (k 0)) (.set 26 (v 7) ;; .set 27 (v 8))

def sr2lchSanLoc {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (loc : ℕ → ℤ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update (Function.update loc 25
    ((sr2lchSan csr).T_TAB : ℤ)) 28 (csr.eOff numR : ℤ)) 26 ((sr2lchSan csr).E_I : ℤ)) 27
    ((sr2lchSan csr).E_D : ℤ)

theorem sr2lchSan_ends {lim : Limits} {P : Program} {d : ℕ} {loc : ℕ → ℤ}
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (h1 : loc 1 = numR) (h2 : loc 2 = numI) (h3 : loc 3 = numJ)
    (h5 : loc 5 = csr.T_TAB) (h6 : loc 6 = csr.E_OFF) (h7 : loc 7 = csr.E_I)
    (h8 : loc 8 = csr.E_D) (hsp : csr.E_OFF + numR < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hIJ : ((numI * numJ : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d sr2lchSanBody ⟨loc, μ⟩ 40 fun σ => σ.loc = sr2lchSanLoc csr loc ∧ σ.mem = μ := by
  have hsp' : ∀ n : ℕ, n ≤ lim.space → (n : ℤ) ≤ lim.word := fun n hn => by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast hn
    omega
  have hw0 : (0 : ℤ) ≤ lim.word := by have := hsp' 0 (Nat.zero_le _); simpa using this
  unfold sr2lchSanBody
  have gIJ : SrGives lim ⟨loc, μ⟩ (v 2 *' v 3) ((numI * numJ : ℕ) : ℤ) :=
    sr_gv_mulN (sr_gv_var (by simp [h2])) (sr_gv_var (by simp [h3])) hIJ
  refine sr_next 8 (Q1 := fun σ => σ.loc = Function.update loc 25 ((sr2lchSan csr).T_TAB : ℤ) ∧
    σ.mem = μ) ?_ (by norm_num) ?_
  · refine Ends.ite 2 ⟨gIJ.1, (sr_gv_const (c := 0) hw0).1⟩ (fun hh => ?_) (fun hh => ?_)
      (by simp [Cond.cost, Expr.cost])
    · have h0 : numI * numJ = 0 := by
        have : ((numI * numJ : ℕ) : ℤ) = 0 := by
          have := hh; simp only [Cond.Holds] at this; rw [gIJ.2] at this; simpa using this
        exact_mod_cast this
      exact sr_set 0 ⟨by simp [sr2lchSan, h0], rfl⟩ (sr_gv_const (c := 0) hw0) (by simp [Expr.cost])
    · have h0 : numI * numJ ≠ 0 := by
        intro h0; apply hh; simp only [Cond.Holds]; rw [gIJ.2]; simp [h0]
      exact sr_set _ ⟨by simp [sr2lchSan, h0], rfl⟩ (sr_gv_var (μ := μ) h5) (by simp [Expr.cost])
  rintro ⟨l1, m1⟩ ⟨hl1, hm1⟩
  dsimp only at hl1 hm1
  subst hl1; subst m1
  have gE : SrGives lim ⟨Function.update loc 25 ((sr2lchSan csr).T_TAB : ℤ), μ⟩ (M (v 6 +' v 1))
      (csr.eOff numR : ℤ) :=
    sr_gv_load (sr_gv_addN (sr_gv_var (by simp [h6])) (sr_gv_var (by simp [h1]))
      (hsp' _ (by omega))) hsp (csr.heOff_mem numR le_rfl)
  refine sr_setThen _ ?_ gE (by simp [Expr.cost])
  set l2 := Function.update (Function.update loc 25 ((sr2lchSan csr).T_TAB : ℤ)) 28
    (csr.eOff numR : ℤ) with hl2
  have g28 : SrGives lim ⟨l2, μ⟩ (v 28) (csr.eOff numR : ℤ) := sr_gv_var (by simp [hl2])
  refine Ends.ite 4 ⟨g28.1, (sr_gv_const (c := 0) hw0).1⟩ (fun hh => ?_) (fun hh => ?_)
    (by simp [Cond.cost, Expr.cost])
  · have h0 : csr.eOff numR = 0 := by
      have : ((csr.eOff numR : ℕ) : ℤ) = 0 := by
        have := hh; simp only [Cond.Holds] at this; rw [g28.2] at this; simpa using this
      exact_mod_cast this
    refine sr_setThen 0 ?_ (sr_gv_const (c := 0) hw0) (by simp [Expr.cost])
    exact sr_set 0 ⟨by simp [sr2lchSanLoc, sr2lchSan, h0, hl2], rfl⟩ (sr_gv_const (c := 0) hw0)
      (by simp [Expr.cost])
  · have h0 : csr.eOff numR ≠ 0 := by
      intro h0; apply hh; simp only [Cond.Holds]; rw [g28.2]; simp [h0]
    refine sr_setThen _ ?_ (sr_gv_var (μ := μ) (by simp [hl2, h7] : l2 7 = (csr.E_I : ℤ)))
      (by simp [Expr.cost])
    exact sr_set _ ⟨by simp [sr2lchSanLoc, sr2lchSan, h0, hl2], rfl⟩
      (sr_gv_var (μ := μ) (by simp [hl2, h8] : Function.update l2 26 (csr.E_I : ℤ) 8 = (csr.E_D : ℤ)))
      (by simp [Expr.cost])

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
# Shared-rows 2.8532298: folded histograms, the driver (`ModSr2LayCoreRamHistRun`)
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-- The fold of the demand histogram is the folded read histogram. -/
theorem sr2lch_fold_hist {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μc : ℕ → ℤ} (csr : SrListCsr inst μc) {μ : ℕ → ℤ} {src : ℕ} (v : Fin numR) (j : Fin numJ)
    (hsrc : ∀ δ : ZMod (2 ^ w), μ (src + δ.val) = (srDemHist inst sr2lchAll w v j δ : ℤ))
    (j₀ : ℕ) (hj : j₀ ≤ w) (x : ZMod (2 ^ j₀)) :
    sr2lchFoldV μ src (2 ^ j₀) (2 ^ w) x.val = (sr2lcmHist inst (Sr2lcRd.ofCsr csr) v j j₀ hj x : ℤ) := by
  haveI : NeZero (2 ^ w) := ⟨by positivity⟩
  haveI : NeZero (2 ^ j₀) := ⟨by positivity⟩
  rw [sr2lchM_hist_eq csr v j j₀ hj x]
  push_cast
  unfold sr2lchFoldV
  refine Finset.sum_nbij' (fun δ => (δ : ZMod (2 ^ w))) (fun δ => δ.val) ?_ ?_ ?_ ?_ ?_
  · intro δ _; exact Finset.mem_univ _
  · intro δ _; exact Finset.mem_range.mpr (ZMod.val_lt δ)
  · intro δ hδ
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hδ)
  · intro δ _; exact ZMod.natCast_zmod_val δ
  · intro δ hδ
    have hδ' := Finset.mem_range.mp hδ
    have hv : ((δ : ZMod (2 ^ w))).val = δ := ZMod.val_natCast_of_lt hδ'
    have hc : sr2lchCur (2 ^ j₀) δ = (reduceMod hj (-(δ : ZMod (2 ^ w)))).val := by
      rw [sr2lchM_negmod, hv]; rfl
    have hiff : sr2lchCur (2 ^ j₀) δ = x.val ↔ reduceMod hj (-(δ : ZMod (2 ^ w))) = x := by
      rw [hc]; exact ⟨fun h => ZMod.val_injective _ h, fun h => by rw [h]⟩
    by_cases h : reduceMod hj (-(δ : ZMod (2 ^ w))) = x
    · rw [if_pos (hiff.mpr h), if_pos h]
      have := hsrc (δ : ZMod (2 ^ w)); rw [hv] at this; exact this
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

/-- Decoding an offset of the `H_DEM` grid. -/
theorem sr2lch_decode {numR numJ Q d : ℕ} (hQ : 0 < Q) (hd : d < numR * numJ * Q) :
    ∃ (v : Fin numR) (j : Fin numJ) (δ : ℕ), δ < Q ∧ d = (v.val * numJ + j.val) * Q + δ := by
  have hg : d / Q < numR * numJ := by rw [Nat.div_lt_iff_lt_mul hQ]; exact hd
  have hJ : 0 < numJ := by
    rcases Nat.eq_zero_or_pos numJ with h | h
    · simp [h] at hg
    · exact h
  refine ⟨⟨d / Q / numJ, by rw [Nat.div_lt_iff_lt_mul hJ]; exact hg⟩, ⟨d / Q % numJ,
    Nat.mod_lt _ hJ⟩, d % Q, Nat.mod_lt _ hQ, ?_⟩
  simp only
  have h1 := Nat.div_add_mod (d / Q) numJ
  have h2 := Nat.div_add_mod d Q
  calc d = Q * (d / Q) + d % Q := h2.symm
    _ = (d / Q / numJ * numJ + d / Q % numJ) * Q + d % Q := by
      rw [mul_comm (d / Q / numJ) numJ, h1, mul_comm]

/-- Layout of the driver. -/
def sr2lchHD (HB numR numJ w : ℕ) : ℕ := HB + numR * numJ * ((w + 1) * 2 ^ w)
def sr2lchEYa (HB numR numJ w : ℕ) : ℕ := sr2lchHD HB numR numJ w + numR * numJ * 2 ^ w
def sr2lchFr (numI numJ w nAC nAB nBC EY : ℕ) : ℕ :=
  EY + numI * numJ + 1 + nAB * nAC * 2 ^ w + nBC * nAB * 2 ^ w + 2 * nBC * nAC * 2 ^ w

/-- The driver. Args `sr2lcArgs ++ [HB, si]` (`0 N … 4 Q, 5..10 CSR, 14 HB, 15 si`). -/
def sr2lchDrvBody (tab : List (ℕ × ℕ × ℕ × ℕ)) (iCore iFA : ℕ) : Stmt :=
  sr2lchTab tab 0 ;; sr2lchTLoop ;; sr2lchSanBody ;; sr2lchSLoop ;;
  .set 32 (v 14 +' v 1 *' v 3 *' v 29) ;;
  .set 33 (v 32 +' v 1 *' v 3 *' v 4) ;;
  .set 36 (v 33 +' v 2 *' v 3) ;;
  .set 37 (v 36 +' k 1) ;;
  .set 38 (v 37 +' v 23 *' v 22 *' v 4) ;;
  .set 39 (v 38 +' v 24 *' v 23 *' v 4) ;;
  .set 34 (v 39 +' k 2 *' v 24 *' v 22 *' v 4) ;;
  sr2lchEYFill ;;
  .call iCore [v 1, v 2, v 3, v 4, v 20, v 19, v 18, v 17, v 24, v 23, v 22, v 25, v 6, v 26, v 27,
    v 33, v 36, v 37, v 38, v 39, v 32, v 34] 35 ;;
  .call iFA [v 32, v 14, v 4, v 1 *' v 3] 35 ;;
  .set 0 (k 0)

def sr2lchDrvSteps (len n w numR numI numJ nAC nAB nBC totalE TIP : ℕ) : ℕ :=
  (5 * len + 10) + (30 * n + 30) + 40 + (20 * (w + 1) + 20) + 100 + (20 * (numI * numJ) + 10) +
    (24 + sr2lchCoreSteps numR numI numJ nAC nAB nBC (2 ^ w) totalE TIP) +
    (10 + sr2lchFoldAllSteps (numR * numJ) w (2 ^ w)) + 2

set_option maxHeartbeats 8000000 in
theorem sr2lchDrv_ends {lim : Limits} {P : Program} {dp iCore iFA iF iPack iIP iExt : ℕ}
    {T_IP : List ℕ → ℕ} {need_IP : List ℕ → Need}
    {N numR numI numJ w nP POOL SLOTS HB si M : ℕ} {rExp iExp jExp : ℚ}
    (tab : List (ℕ × ℕ × ℕ × ℕ)) {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ)
    (hCore : P[iCore]? = some (sr2lchCoreBody iPack iIP iExt))
    (hFA : P[iFA]? = some (sr2lchFoldAllBody iF)) (hF : P[iF]? = some sr2lchFold1Body)
    (hPack : P[iPack]? = some srPackRectDemHistBody)
    (hExt : P[iExt]? = some srExtractRectFoldBody)
    (hIP : ∀ (x : IncProdInst) (μ' : ℕ → ℤ) (fr' : ℕ),
      incProdTask.Pre x μ' fr' → (need_IP (incProdTask.pars x)).Ok lim fr' (dp + 2) →
      Meets lim P iIP (dp + 2) (incProdTask.args x ++ [(fr' : ℤ)]) μ' (T_IP (incProdTask.pars x))
        (incProdTask.Post x μ' fr'))
    (hsi : si < tab.length)
    (htab : tab[si] = (2 ^ M, (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC,
      (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB,
      (incMixDims [IncFactor.dense rExp iExp jExp 1] M).BC))
    (hM : 1 ≤ M) (hN1 : 1 ≤ N)
    (hR : numR ≤ (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ (Nat.log (2 ^ M) N + 1))
    (hI : numI ≤ (incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ (Nat.log (2 ^ M) N + 1))
    (hJ : numJ ≤ (incMixDims [IncFactor.dense rExp iExp jExp 1] M).BC ^ (Nat.log (2 ^ M) N + 1))
    (hbelow : ∀ a, sr2stIn csr a → a < HB)
    (hsp : sr2lchFr numI numJ w
      ((incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ (Nat.log (2 ^ M) N + 1))
      ((incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ (Nat.log (2 ^ M) N + 1))
      ((incMixDims [IncFactor.dense rExp iExp jExp 1] M).BC ^ (Nat.log (2 ^ M) N + 1))
      (sr2lchEYa HB numR numJ w) ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hN : ((N + 1 : ℕ) : ℤ) ≤ lim.word)
    (hpow : ∀ j ≤ Nat.log (2 ^ M) N + 1, (((2 ^ M) ^ j : ℕ) : ℤ) ≤ lim.word ∧
      (((incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ j : ℕ) : ℤ) ≤ lim.word ∧
      (((incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ j : ℕ) : ℤ) ≤ lim.word ∧
      (((incMixDims [IncFactor.dense rExp iExp jExp 1] M).BC ^ j : ℕ) : ℤ) ≤ lim.word)
    (htabw : ∀ e ∈ tab, (e.1 : ℤ) ≤ lim.word ∧ (e.2.1 : ℤ) ≤ lim.word ∧ (e.2.2.1 : ℤ) ≤ lim.word ∧
      (e.2.2.2 : ℤ) ≤ lim.word) (hlen : (tab.length : ℤ) ≤ lim.word)
    (hS : (((w + 1) * 2 ^ w : ℕ) : ℤ) ≤ lim.word) (h2Q : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hnI : (numI : ℤ) ≤ lim.word) (hQB : ((2 ^ w * numI : ℕ) : ℤ) ≤ lim.word)
    (hnG : ((numR * numJ : ℕ) : ℤ) ≤ lim.word) (hIJ : ((numI * numJ : ℕ) : ℤ) ≤ lim.word)
    (hok : (need_IP (incProdTask.pars (sr2lchX rExp iExp jExp M (Nat.log (2 ^ M) N + 1) inst
      (sr2lchEYa HB numR numJ w)))).Ok lim
      (sr2lchFr numI numJ w
        ((incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ (Nat.log (2 ^ M) N + 1))
        ((incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ (Nat.log (2 ^ M) N + 1))
        ((incMixDims [IncFactor.dense rExp iExp jExp 1] M).BC ^ (Nat.log (2 ^ M) N + 1))
        (sr2lchEYa HB numR numJ w)) (dp + 2)) :
    Ends lim P dp (sr2lchDrvBody tab iCore iFA)
      ⟨frame (sr2lcArgs csr N nP POOL SLOTS ++ [(HB : ℤ), (si : ℤ)]), μ⟩
      (sr2lchDrvSteps tab.length (Nat.log (2 ^ M) N + 1) w numR numI numJ
        ((incMixDims [IncFactor.dense rExp iExp jExp 1] M).AC ^ (Nat.log (2 ^ M) N + 1))
        ((incMixDims [IncFactor.dense rExp iExp jExp 1] M).AB ^ (Nat.log (2 ^ M) N + 1))
        ((incMixDims [IncFactor.dense rExp iExp jExp 1] M).BC ^ (Nat.log (2 ^ M) N + 1))
        (csr.eOff numR)
        (T_IP (incProdTask.pars (sr2lchX rExp iExp jExp M (Nat.log (2 ^ M) N + 1) inst
          (sr2lchEYa HB numR numJ w))))) fun σ =>
      Sr2lcmHistAt σ.mem HB inst (Sr2lcRd.ofCsr csr) ∧ ∀ a < HB, σ.mem a = μ a := by
  set d := incMixDims [IncFactor.dense rExp iExp jExp 1] M with hd
  set n := Nat.log (2 ^ M) N + 1 with hn
  set nAC := d.AC ^ n with hnAC
  set nAB := d.AB ^ n with hnAB
  set nBC := d.BC ^ n with hnBC
  set HD := sr2lchHD HB numR numJ w with hHD
  set EY := sr2lchEYa HB numR numJ w with hEY
  set fr := sr2lchFr numI numJ w nAC nAB nBC EY with hfr
  have hQ1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have eHD : HD = HB + numR * numJ * ((w + 1) * (2 ^ w)) := rfl
  have eEY : EY = HD + numR * numJ * (2 ^ w) := rfl
  have efr : fr = EY + numI * numJ + 1 + nAB * nAC * (2 ^ w) + nBC * nAB * (2 ^ w) + 2 * nBC * nAC * (2 ^ w) := rfl
  have hspw : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx => by
    have : (x : ℤ) ≤ lim.space := by exact_mod_cast hx
    omega
  unfold sr2lchDrvBody sr2lchDrvSteps
  set l0 : ℕ → ℤ := frame (sr2lcArgs csr N nP POOL SLOTS ++ [(HB : ℤ), (si : ℤ)]) with hl0
  have r : ∀ i, l0 i = ([(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w) : ℤ), (csr.T_TAB : ℤ),
      (csr.E_OFF : ℤ), (csr.E_I : ℤ), (csr.E_D : ℤ), (csr.L_OFF : ℤ), (csr.L_VAL : ℤ), (nP : ℤ),
      (POOL : ℤ), (SLOTS : ℤ), (HB : ℤ), (si : ℤ)].getD i 0) := fun i => by
    simp [hl0, sr2lcArgs, sr2stCsrArgs, frame]
  have r0 : l0 0 = N := by simp [r]
  have r1 : l0 1 = numR := by simp [r]
  have r2 : l0 2 = numI := by simp [r]
  have r3 : l0 3 = numJ := by simp [r]
  have r4 : l0 4 = (((2 ^ w) : ℕ) : ℤ) := by simp [r]
  have r5 : l0 5 = csr.T_TAB := by simp [r]
  have r6 : l0 6 = csr.E_OFF := by simp [r]
  have r7 : l0 7 = csr.E_I := by simp [r]
  have r8 : l0 8 = csr.E_D := by simp [r]
  have r14 : l0 14 = HB := by simp [r]
  have r15 : l0 15 = ((0 + si : ℕ) : ℤ) := by simp [r]
  have hEsp : csr.E_OFF + numR < HB := hbelow _ (Or.inr (Or.inl ⟨by omega, by omega⟩))
  have hHBsp : HB ≤ lim.space := by
    have : HB ≤ fr := by rw [efr, eEY, eHD]; omega
    omega
  -- 1. table
  refine sr_next (5 * tab.length + 10) (Q1 := fun σ => σ.loc = sr2lchTabLoc l0 tab[si] ∧
    σ.mem = μ) (sr2lchTab_ends tab 0 si hsi l0 μ r15 htabw (fun c hc => by
      have : (c : ℤ) ≤ tab.length := by exact_mod_cast (by omega : c ≤ tab.length)
      omega)) (by omega) ?_
  rintro ⟨l1, m1⟩ ⟨hl1, hm1⟩
  dsimp only at hl1 hm1
  subst hl1; subst m1
  rw [htab]
  -- 2. t loop
  refine sr_next (30 * n + 30) (Q1 := fun σ => σ.loc = sr2lchTLoc (sr2lchTabLoc l0
    (2 ^ M, d.AC, d.AB, d.BC)) (2 ^ M) d.AC d.AB d.BC n ∧ σ.mem = μ)
    (sr2lchTLoop_ends (le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hM))
      hN1
      (by simp [sr2lchTabLoc, r0]) (by simp [sr2lchTabLoc]) (by simp [sr2lchTabLoc])
      (by simp [sr2lchTabLoc]) (by simp [sr2lchTabLoc]) hpow hN) (by omega) ?_
  rintro ⟨l2, m2⟩ ⟨hl2, hm2⟩
  dsimp only at hl2 hm2
  subst hl2; subst m2
  set L2 := sr2lchTLoc (sr2lchTabLoc l0 (2 ^ M, d.AC, d.AB, d.BC)) (2 ^ M) d.AC d.AB d.BC n
    with hL2
  have s : ∀ i, i < 16 → L2 i = l0 i := fun i hi => by
    simp only [hL2, sr2lchTLoc, sr2lchTabLoc, Function.update_apply]
    split_ifs <;> omega
  -- 3. sanitize
  refine sr_next 40 (Q1 := fun σ => σ.loc = sr2lchSanLoc csr L2 ∧ σ.mem = μ)
    (sr2lchSan_ends csr (by rw [s 1 (by norm_num), r1]) (by rw [s 2 (by norm_num), r2])
      (by rw [s 3 (by norm_num), r3]) (by rw [s 5 (by norm_num), r5])
      (by rw [s 6 (by norm_num), r6]) (by rw [s 7 (by norm_num), r7])
      (by rw [s 8 (by norm_num), r8]) (by omega) hsw hIJ) (by omega) ?_
  rintro ⟨l3, m3⟩ ⟨hl3, hm3⟩
  dsimp only at hl3 hm3
  subst hl3; subst m3
  -- 4. (w + 1) (2 ^ w)
  refine sr_next (20 * (w + 1) + 20) (Q1 := fun σ => σ.loc = Function.update (Function.update
    (sr2lchSanLoc csr L2) 29 (((w + 1) * 2 ^ w : ℕ) : ℤ)) 30 ((2 ^ (w + 1) : ℕ) : ℤ) ∧ σ.mem = μ)
    (sr2lchSLoop_ends (by simp [sr2lchSanLoc, s 4 (by norm_num), r4]) hS h2Q) (by omega) ?_
  rintro ⟨l4, m4⟩ ⟨hl4, hm4⟩
  dsimp only at hl4 hm4
  subst hl4; subst m4
  set L4 := Function.update (Function.update (sr2lchSanLoc csr L2) 29
    (((w + 1) * 2 ^ w : ℕ) : ℤ)) 30 ((2 ^ (w + 1) : ℕ) : ℤ) with hL4
  have t : ∀ i, i < 16 → L4 i = l0 i := fun i hi => by
    rw [← s i hi]; simp only [hL4, sr2lchSanLoc, Function.update_apply]
    split_ifs <;> first | omega | rfl
  have u : ∀ i, i ≠ 30 → L4 i = (if i = 29 then (((w + 1) * 2 ^ w : ℕ) : ℤ) else
      sr2lchSanLoc csr L2 i) := fun i hi => by
    simp only [hL4, Function.update_apply]; split_ifs <;> first | omega | rfl
  have q1 : L4 1 = numR := by rw [t 1 (by norm_num), r1]
  have q2 : L4 2 = numI := by rw [t 2 (by norm_num), r2]
  have q3 : L4 3 = numJ := by rw [t 3 (by norm_num), r3]
  have q4 : L4 4 = (((2 ^ w) : ℕ) : ℤ) := by rw [t 4 (by norm_num), r4]
  have q6 : L4 6 = csr.E_OFF := by rw [t 6 (by norm_num), r6]
  have q14 : L4 14 = HB := by rw [t 14 (by norm_num), r14]
  have q29 : L4 29 = (((w + 1) * (2 ^ w) : ℕ) : ℤ) := by rw [u _ (by norm_num)]; simp
  have q17 : L4 17 = d.AC := by rw [u _ (by norm_num)]; simp [sr2lchSanLoc, hL2, sr2lchTLoc, sr2lchTabLoc]
  have q18 : L4 18 = d.AB := by rw [u _ (by norm_num)]; simp [sr2lchSanLoc, hL2, sr2lchTLoc, sr2lchTabLoc]
  have q19 : L4 19 = d.BC := by rw [u _ (by norm_num)]; simp [sr2lchSanLoc, hL2, sr2lchTLoc, sr2lchTabLoc]
  have q20 : L4 20 = n := by rw [u _ (by norm_num)]; simp [sr2lchSanLoc, hL2, sr2lchTLoc, sr2lchTabLoc]
  have q22 : L4 22 = ((nAC : ℕ) : ℤ) := by rw [u _ (by norm_num)]; simp [sr2lchSanLoc, hL2, sr2lchTLoc, sr2lchTabLoc, hnAC]
  have q23 : L4 23 = ((nAB : ℕ) : ℤ) := by rw [u _ (by norm_num)]; simp [sr2lchSanLoc, hL2, sr2lchTLoc, sr2lchTabLoc, hnAB]
  have q24 : L4 24 = ((nBC : ℕ) : ℤ) := by rw [u _ (by norm_num)]; simp [sr2lchSanLoc, hL2, sr2lchTLoc, sr2lchTabLoc, hnBC]
  have q25 : L4 25 = (sr2lchSan csr).T_TAB := by rw [u _ (by norm_num)]; simp [sr2lchSanLoc]
  have q26 : L4 26 = (sr2lchSan csr).E_I := by rw [u _ (by norm_num)]; simp [sr2lchSanLoc]
  have q27 : L4 27 = (sr2lchSan csr).E_D := by rw [u _ (by norm_num)]; simp [sr2lchSanLoc]
  have hfrsp : fr ≤ lim.space := hsp
  have hEYfr : EY + numI * numJ ≤ fr := by rw [efr]; omega
  have hHDEY : HD + numR * numJ * (2 ^ w) = EY := rfl
  have hHBHD : HB + numR * numJ * ((w + 1) * (2 ^ w)) = HD := rfl
  -- 5. the layout registers
  have gv : ∀ (l : ℕ → ℤ) (i a : ℕ), l i = (a : ℤ) → SrGives lim ⟨l, μ⟩ (v i) (a : ℤ) :=
    fun l i a h => sr_gv_var h
  have hAC1 : 1 ≤ nAC := by
    rw [hnAC]; refine Nat.one_le_pow _ _ ?_
    simp only [hd, incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow,
      List.foldr_cons, List.foldr_nil, pow_one, mul_one]
    exact Nat.one_le_two_pow
  have hm1 : nAB * nAC ≤ nAB * nAC * 2 ^ w := Nat.le_mul_of_pos_right _ hQ1
  have hm2 : nBC * nAB ≤ nBC * nAB * 2 ^ w := Nat.le_mul_of_pos_right _ hQ1
  have hm3 : 2 * nBC * nAC ≤ 2 * nBC * nAC * 2 ^ w := Nat.le_mul_of_pos_right _ hQ1
  have hm4 : 2 * nBC ≤ 2 * nBC * nAC := Nat.le_mul_of_pos_right _ hAC1
  have hm5 : numR * numJ ≤ numR * numJ * 2 ^ w := Nat.le_mul_of_pos_right _ hQ1
  refine sr_setThen (HD : ℤ) ?_ (sr2lchGvEq (sr_gv_addN (gv _ 14 HB q14) (sr_gv_mulN (sr_gv_mulN
    (gv _ 1 numR q1) (gv _ 3 numJ q3) hnG) (gv _ 29 _ q29) (hspw _ (by omega)))
    (hspw _ (by omega))) rfl) (by simp only [Expr.cost]; omega)
  refine sr_setThen (EY : ℤ) ?_ (sr2lchGvEq (sr_gv_addN (gv _ 32 HD (by simp))
    (sr_gv_mulN (sr_gv_mulN (gv _ 1 numR (by simp [q1])) (gv _ 3 numJ (by simp [q3])) hnG)
      (gv _ 4 (2 ^ w) (by simp [q4])) (hspw _ (by omega))) (hspw _ (by omega))) rfl)
    (by simp only [Expr.cost]; omega)
  refine sr_setThen ((EY + numI * numJ : ℕ) : ℤ) ?_ (sr_gv_addN (gv _ 33 EY (by simp))
    (sr_gv_mulN (gv _ 2 numI (by simp [q2])) (gv _ 3 numJ (by simp [q3])) hIJ)
    (hspw _ (by omega))) (by simp only [Expr.cost]; omega)
  refine sr_setThen ((EY + numI * numJ + 1 : ℕ) : ℤ) ?_ (sr_gv_addN
    (gv _ 36 (EY + numI * numJ) (by simp))
    (sr_gv_const (c := 1) (by have := hspw 1 (by omega); omega)) (hspw _ (by omega)))
    (by simp only [Expr.cost]; omega)
  refine sr_setThen ((EY + numI * numJ + 1 + nAB * nAC * 2 ^ w : ℕ) : ℤ) ?_ (sr_gv_addN
    (gv _ 37 (EY + numI * numJ + 1) (by simp))
    (sr_gv_mulN (sr_gv_mulN (gv _ 23 nAB (by simp [q23])) (gv _ 22 nAC (by simp [q22]))
      (hspw _ (by omega))) (gv _ 4 (2 ^ w) (by simp [q4])) (hspw _ (by omega)))
    (hspw _ (by omega))) (by simp only [Expr.cost]; omega)
  refine sr_setThen ((EY + numI * numJ + 1 + nAB * nAC * 2 ^ w + nBC * nAB * 2 ^ w : ℕ) : ℤ) ?_
    (sr_gv_addN (gv _ 38 (EY + numI * numJ + 1 + nAB * nAC * 2 ^ w) (by simp))
      (sr_gv_mulN (sr_gv_mulN (gv _ 24 nBC (by simp [q24])) (gv _ 23 nAB (by simp [q23]))
        (hspw _ (by omega))) (gv _ 4 (2 ^ w) (by simp [q4])) (hspw _ (by omega)))
      (hspw _ (by omega))) (by simp only [Expr.cost]; omega)
  refine sr_setThen (fr : ℤ) ?_ (sr2lchGvEq (sr_gv_addN
    (gv _ 39 (EY + numI * numJ + 1 + nAB * nAC * 2 ^ w + nBC * nAB * 2 ^ w) (by simp))
    (sr_gv_mulN (sr_gv_mulN (sr_gv_mulN (sr_gv_const (c := 2) (by have := hspw 2 (by omega); omega))
      (gv _ 24 nBC (by simp [q24])) (hspw _ (by omega))) (gv _ 22 nAC (by simp [q22]))
      (hspw _ (by omega))) (gv _ 4 (2 ^ w) (by simp [q4])) (hspw _ (by omega)))
    (hspw _ (by omega))) rfl) (by simp only [Expr.cost]; omega)
  -- 6. the mask
  refine sr_next (20 * (numI * numJ) + 10)
    (sr2lchEYFill_ends (nI := numI) (nJ := numJ) (EY := EY) (by simp [q2]) (by simp [q3])
      (by simp) (by omega) hsw) (by simp only [Expr.cost]; omega) ?_
  rintro ⟨l6, μ6⟩ ⟨hl6, hones, hout6⟩
  dsimp only at hl6 hones hout6
  subst hl6
  -- 7. the product
  have hmove : ∀ a, sr2stIn (sr2lchSan csr) a → μ6 a = μ a := fun a ha =>
    hout6 a (Or.inl (by have := hbelow a (sr2lchSan_in csr a ha); omega))
  set csrM := sr2nlCsrMove (sr2lchSan csr) hmove with hcsrM
  obtain ⟨hb1, hb2, hb3, hb4⟩ := sr2lchSan_bounds csr hbelow
  have hSanE : (sr2lchSan csr).eOff = csr.eOff := rfl
  have hfrtop : sr2lchTop numI numJ w nAC nAB nBC EY ≤ fr := by
    unfold sr2lchTop
    have : nBC * nAC * (2 * 2 ^ w - 1) ≤ 2 * nBC * nAC * 2 ^ w :=
      calc nBC * nAC * (2 * 2 ^ w - 1) ≤ nBC * nAC * (2 * 2 ^ w) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * nBC * nAC * 2 ^ w := by ring
    rw [efr]; omega
  have hCE := sr2lchCore_ends (P := P) (dp := dp + 1) (iPack := iPack) (iIP := iIP) (iExt := iExt)
    (M := M) (t := n) (HD := HD) (EY := EY) (fr := fr) (rExp := rExp) (iExp := iExp)
    (jExp := jExp) (T_IP := T_IP) (need_IP := need_IP) csrM hPack hExt hIP hR hI hJ
    (fun a ha => by have := hbelow a (sr2lchSan_in csr a ha); omega)
    (by simp only [hcsrM, sr2nlCsrMove]; omega) (by simp only [hcsrM, sr2nlCsrMove]; omega)
    (by simp only [hcsrM, sr2nlCsrMove_eOff, hSanE]; simp only [sr2nlCsrMove]; omega)
    (by simp only [hcsrM, sr2nlCsrMove_eOff, hSanE]; simp only [sr2nlCsrMove]; omega)
    (le_of_eq hHDEY) hones hfrtop hsp hsw h2Q hnI hok
  dsimp only at hCE
  have hdp : dp + 2 ≤ lim.depth := by have := hok.depth; omega
  have hMC : Meets lim P iCore (dp + 1)
      [(numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ), (n : ℤ), (d.BC : ℤ), (d.AB : ℤ),
        (d.AC : ℤ), (nBC : ℤ), (nAB : ℤ), (nAC : ℤ), ((sr2lchSan csr).T_TAB : ℤ), (csr.E_OFF : ℤ),
        ((sr2lchSan csr).E_I : ℤ), ((sr2lchSan csr).E_D : ℤ), (EY : ℤ),
        ((EY + numI * numJ : ℕ) : ℤ), ((EY + numI * numJ + 1 : ℕ) : ℤ),
        ((EY + numI * numJ + 1 + nAB * nAC * 2 ^ w : ℕ) : ℤ),
        ((EY + numI * numJ + 1 + nAB * nAC * 2 ^ w + nBC * nAB * 2 ^ w : ℕ) : ℤ), (HD : ℤ), (fr : ℤ)]
      μ6 (sr2lchCoreSteps numR numI numJ nAC nAB nBC (2 ^ w) (csr.eOff numR)
        (T_IP (incProdTask.pars (sr2lchX rExp iExp jExp M n inst EY))))
      (fun r m => r = 0 ∧
        (∀ (v : Fin numR) (j : Fin numJ) (δ : ZMod (2 ^ w)),
          m (HD + (v.val * numJ + j.val) * 2 ^ w + δ.val) = (srDemHist inst sr2lchAll w v j δ : ℤ)) ∧
        ∀ a < HD, m a = μ6 a) :=
    Meets.of_body hCore hCE
  refine Ends.callThen hMC ?_ ⟨?_, ?_⟩ (by omega) (by
    simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  rotate_left
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Expr.Safe]
  · simp [Expr.val, Function.update_apply, q1, q2, q3, q4, q6, q17, q18, q19, q20, q22, q23, q24,
      q25, q26, q27]
  rintro r μ7 ⟨-, hdem, hout7⟩
  -- 8. the folds
  have hFA2 := sr2lchFoldAll_ends (P := P) (d := dp + 1) (μ := μ7) (iF := iF) (HD := HD) (HB := HB)
    (w := w) (nG := numR * numJ) (B := numI) hF (by omega) (by omega) (by omega)
    (Or.inr (le_of_eq hHBHD)) hsw h2Q (fun δ hδ => by
      obtain ⟨v, j, δ', hδ', rfl⟩ := sr2lch_decode (Nat.one_le_two_pow) hδ
      have h1 := hdem v j (δ' : ZMod (2 ^ w))
      rw [ZMod.val_natCast_of_lt hδ'] at h1
      rw [← Nat.add_assoc, h1]
      exact ⟨by positivity, by exact_mod_cast sr2lchM_dem_le inst v j _⟩) hQB hnG
  have hMF : Meets lim P iFA (dp + 1) [(HD : ℤ), (HB : ℤ), ((2 ^ w : ℕ) : ℤ), ((numR * numJ : ℕ) : ℤ)]
      μ7 (sr2lchFoldAllSteps (numR * numJ) w (2 ^ w)) (fun r m => r = 0 ∧
        (∀ g < numR * numJ, ∀ j ≤ w, ∀ x < 2 ^ j,
          m (HB + (g * (w + 1) + j) * 2 ^ w + x) = sr2lchFoldV μ7 (HD + g * 2 ^ w) (2 ^ j) (2 ^ w) x) ∧
        ∀ a, (a < HB ∨ HB + numR * numJ * ((w + 1) * 2 ^ w) ≤ a) → m a = μ7 a) :=
    Meets.of_body hFA hFA2
  refine Ends.callThen hMF ?_ ⟨?_, ?_⟩ (by omega) (by
    simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  rotate_left
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · simp [Expr.Safe]
    · simp [Expr.Safe]
    · simp [Expr.Safe]
    · exact (sr_gv_mulN (gv _ 1 numR (by simp [Function.update_apply, q1]))
        (gv _ 3 numJ (by simp [Function.update_apply, q3])) hnG).1
  · simp [Expr.val, Function.update_apply, q1, q3, q4, q14]
  rintro r2 μ8 ⟨-, hfold, hout8⟩
  refine sr_set 0 ⟨?_, ?_⟩ (sr_gv_const (c := 0) (by have := hspw 0 (by omega); omega))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *; omega)
  · intro v j j₀ hj x
    have hg : v.val * numJ + j.val < numR * numJ := by
      have hv := v.isLt; have hj' := j.isLt
      calc v.val * numJ + j.val < v.val * numJ + numJ := by omega
        _ = (v.val + 1) * numJ := by ring
        _ ≤ numR * numJ := Nat.mul_le_mul_right _ hv
    have h1 := hfold _ hg j₀ hj x.val (ZMod.val_lt x)
    simp only at h1 ⊢
    rw [h1]
    refine sr2lch_fold_hist csr v j (fun δ => ?_) j₀ hj x
    exact hdem v j δ
  · intro a ha
    simp only
    rw [hout8 a (Or.inl ha), hout7 a (by omega), hout6 a (Or.inl (by omega))]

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
# Shared-rows 2.8532298: folded histograms, size bounds (`ModSr2LayCoreRamHistBd`)

Sizes of the dense rectangular block `[dense r i j 1]` at block size `M = srRectBlockM r i j`
and tensor power `n = log_{2^M} N + 1`: the instance sizes fit (`sr2lchB_cover`), the block
side `(2^M)^n ≤ 2^M N` (`sr2lchB_side`), the block powers are real powers of the side
(`sr2lchB_rpow`), and the CSR has at most `numR numI 2^w` entries (`sr2lchB_eOff_le`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lchB_dims (rExp iExp jExp : ℚ) (M : ℕ) :
    incMixDims [IncFactor.dense rExp iExp jExp 1] M =
      ⟨2 ^ ⌊(M : ℚ) * jExp⌋₊, 2 ^ ⌊(M : ℚ) * iExp⌋₊, 2 ^ ⌊(M : ℚ) * rExp⌋₊, 1, 1, 1⟩ := by
  simp [incMixDims, IncFactor.dims1, IncFactor.mult, incDimsMul, incDimsPow]

theorem sr2lchB_us (rExp iExp jExp : ℚ) (M : ℕ) :
    incUsPars (incMixUs [IncFactor.dense rExp iExp jExp 1] M) = [1, 1, 1] := by
  simp [incUsPars, incMixUs, IncFactor.dims1, IncFactor.mult, incDimsPow]

theorem sr2lchB_floor {q : ℚ} {M : ℕ} (hM : 1 ≤ M) (hq : 0 < q) (hdvd : q.den ∣ M) :
    ((⌊(M : ℚ) * q⌋₊ : ℕ) : ℚ) = (M : ℚ) * q ∧ 1 ≤ ⌊(M : ℚ) * q⌋₊ := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk_pos : 0 < k := by
    by_contra h0; have : k = 0 := by omega
    subst this; simp at hM
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  have hprod : ((q.den * k : ℕ) : ℚ) * q = ((k * q.num.toNat : ℕ) : ℚ) := by
    have hnum_eq : (q.num : ℚ) = (q.num.toNat : ℚ) := by
      have : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
      exact_mod_cast this.symm
    have hmul : (q.den : ℚ) * q = (q.num.toNat : ℚ) := by
      rw [← hnum_eq, mul_comm, Rat.mul_den_eq_num]
    push_cast
    calc (q.den : ℚ) * (k : ℚ) * q = (k : ℚ) * ((q.den : ℚ) * q) := by ring
      _ = (k : ℚ) * (q.num.toNat : ℚ) := by rw [hmul]
  rw [hprod, Nat.floor_natCast]
  refine ⟨rfl, Nat.mul_pos hk_pos (by omega)⟩

/-- The three exponents of the block are exact. -/
theorem sr2lchB_floor3 {rExp iExp jExp : ℚ} (hr : 0 < rExp) (hi : 0 < iExp) (hj : 0 < jExp) :
    let M := srRectBlockM rExp iExp jExp
    (((⌊(M : ℚ) * rExp⌋₊ : ℕ) : ℝ) = (M : ℝ) * (rExp : ℝ)) ∧
    (((⌊(M : ℚ) * iExp⌋₊ : ℕ) : ℝ) = (M : ℝ) * (iExp : ℝ)) ∧
    (((⌊(M : ℚ) * jExp⌋₊ : ℕ) : ℝ) = (M : ℝ) * (jExp : ℝ)) := by
  intro M
  have hM : 1 ≤ M := srRectBlockM_pos rExp iExp jExp
  have cR := (sr2lchB_floor hM hr ⟨iExp.den * jExp.den, by simp only [M, srRectBlockM]; ring⟩).1
  have cI := (sr2lchB_floor hM hi ⟨rExp.den * jExp.den, by simp only [M, srRectBlockM]; ring⟩).1
  have cJ := (sr2lchB_floor hM hj ⟨rExp.den * iExp.den, by simp only [M, srRectBlockM]; ring⟩).1
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg (fun x : ℚ => (x : ℝ)) cR; push_cast at this; exact this
  · have := congrArg (fun x : ℚ => (x : ℝ)) cI; push_cast at this; exact this
  · have := congrArg (fun x : ℚ => (x : ℝ)) cJ; push_cast at this; exact this

/-- The block side: `(2^M)^n ≤ 2^M N`. -/
theorem sr2lchB_side {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    (2 ^ M) ^ (Nat.log (2 ^ M) N + 1) ≤ 2 ^ M * N := by
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))

/-- `N < (2^M)^n`. -/
theorem sr2lchB_lt {M N : ℕ} (hM : 1 ≤ M) :
    N < (2 ^ M) ^ (Nat.log (2 ^ M) N + 1) :=
  Nat.lt_pow_succ_log_self (by
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM) N

/-- A block power is a real power of the side. -/
theorem sr2lchB_rpow {q : ℚ} {M a n : ℕ} (ha : ((a : ℕ) : ℝ) = (M : ℝ) * (q : ℝ)) :
    (((2 ^ a) ^ n : ℕ) : ℝ) = ((((2 ^ M) ^ n : ℕ) : ℝ)) ^ (q : ℝ) := by
  rw [← pow_mul, ← pow_mul]
  push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  push_cast
  rw [ha]; ring

/-- The instance sizes fit in the block powers. -/
theorem sr2lchB_cover {q : ℚ} {M a N : ℕ} (hM : 1 ≤ M) (hq : 0 ≤ q)
    (ha : ((a : ℕ) : ℝ) = (M : ℝ) * (q : ℝ)) (hN : 1 ≤ N) :
    srExpSizeExact N q ≤ (2 ^ a) ^ (Nat.log (2 ^ M) N + 1) := by
  set n := Nat.log (2 ^ M) N + 1
  unfold srExpSizeExact
  rw [← pow_mul]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have hlt : N < 2 ^ (M * n) := by rw [pow_mul]; exact sr2lchB_lt hM
  have hlog : Nat.log2 N < M * n := (Nat.log2_lt (by omega)).mpr hlt
  have h1 := srDyadicExpExact_le_mul (Nat.log2 N) hq
  have h2 : ((Nat.log2 N : ℕ) : ℝ) ≤ ((M * n : ℕ) : ℝ) := by exact_mod_cast hlog.le
  have hqR : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h3 : ((srDyadicExpExact (Nat.log2 N) q : ℕ) : ℝ) ≤ ((a * n : ℕ) : ℝ) := by
    push_cast at h2 ⊢
    rw [ha]
    calc ((srDyadicExpExact (Nat.log2 N) q : ℕ) : ℝ) ≤ (Nat.log2 N : ℝ) * (q : ℝ) := h1
      _ ≤ ((M : ℝ) * (n : ℝ)) * (q : ℝ) := mul_le_mul_of_nonneg_right h2 hqR
      _ = (M : ℝ) * (q : ℝ) * (n : ℝ) := by ring
  exact_mod_cast h3

/-- The CSR has at most `numI 2^w` entries per row. -/
theorem sr2lchB_row {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) (v : Fin numR) :
    csr.eOff (v.val + 1) - csr.eOff v.val ≤ numI * 2 ^ w := by
  have hle : csr.eOff (v.val + 1) - csr.eOff v.val ≤
      (Finset.univ : Finset (Fin numI × ZMod (2 ^ w))).card := by
    let rng := Finset.Ico (csr.eOff v.val) (csr.eOff (v.val + 1))
    have hcard_rng : rng.card = csr.eOff (v.val + 1) - csr.eOff v.val := Nat.card_Ico _ _
    rw [← hcard_rng]
    refine Finset.card_le_card_of_injOn (fun p => (csr.eI p, csr.eD p)) ?_ ?_
    · intro p _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_Ico.mp hp₁ with ⟨h1, h2⟩
      rcases Finset.mem_Ico.mp hp₂ with ⟨h3, h4⟩
      exact csr.he_nodup v p₁ p₂ h1 h2 h3 h4 (congrArg Prod.fst heq) (congrArg Prod.snd heq)
  haveI : NeZero (2 ^ w) := ⟨by positivity⟩
  simpa [Finset.card_univ, Fintype.card_prod, ZMod.card] using hle

theorem sr2lchB_eOff_le {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) :
    ∀ k ≤ numR, csr.eOff k ≤ k * (numI * 2 ^ w) := by
  intro k hk
  induction k with
  | zero => rw [csr.heOff_zero]; simp
  | succ k ih =>
    have hle := ih (Nat.le_of_succ_le hk)
    have hrow := sr2lchB_row csr ⟨k, hk⟩
    dsimp only at hrow
    have hmono := csr.heOff_mono k hk
    have hmul : (k + 1) * (numI * 2 ^ w) = k * (numI * 2 ^ w) + numI * 2 ^ w := Nat.succ_mul _ _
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
# Shared-rows 2.8532298: folded histograms, the need (`ModSr2LayCoreRamHistNeed`)

`sr2lchNeed tiles needIP [N, numR, numI, numJ, Q]`: words, cells and depth for the driver over
all tiles at once (sums over the tiles), and `sr2lchNeed_poly : PolyNeedN needIP →
PolyNeedN (sr2lchNeed tiles needIP)`, through `Sr2lchPoly` (bounded by `c U^e`,
`U = Π (p + 1)`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## Polynomial bounds in `U = Π (p + 1)` -/

def sr2lchP_U (ps : List ℕ) : ℕ := (ps.map (· + 1)).prod

def Sr2lchPoly (f : List ℕ → ℕ) : Prop := ∃ c e : ℕ, ∀ ps, f ps ≤ c * sr2lchP_U ps ^ e

theorem sr2lchP_U_pos (ps : List ℕ) : 1 ≤ sr2lchP_U ps := by
  unfold sr2lchP_U
  induction ps with
  | nil => simp
  | cons p ps ih => simp only [List.map_cons, List.prod_cons]; nlinarith

theorem sr2lchP_U_getD (ps : List ℕ) (i : ℕ) : ps.getD i 0 + 1 ≤ sr2lchP_U ps := by
  induction ps generalizing i with
  | nil => simp [sr2lchP_U]
  | cons p ps ih =>
    have h1 := sr2lchP_U_pos ps
    unfold sr2lchP_U at *
    simp only [List.map_cons, List.prod_cons]
    cases i with
    | zero => simp; nlinarith
    | succ i => have := ih i; simp only [List.getD_cons_succ]; nlinarith

theorem sr2lchP_const (c : ℕ) : Sr2lchPoly fun _ => c := ⟨c, 0, fun _ => by simp⟩

theorem sr2lchP_getD (i : ℕ) : Sr2lchPoly fun ps => ps.getD i 0 :=
  ⟨1, 1, fun ps => by
    have := sr2lchP_U_getD ps i
    simp only [List.getD_eq_getElem?_getD, one_mul, pow_one] at this ⊢; omega⟩

theorem sr2lchP_mono_e {ps : List ℕ} {e e' : ℕ} (h : e ≤ e') :
    sr2lchP_U ps ^ e ≤ sr2lchP_U ps ^ e' :=
  Nat.pow_le_pow_right (sr2lchP_U_pos ps) h

theorem sr2lchP_add {f g : List ℕ → ℕ} (hf : Sr2lchPoly f) (hg : Sr2lchPoly g) :
    Sr2lchPoly fun ps => f ps + g ps := by
  obtain ⟨c1, e1, h1⟩ := hf
  obtain ⟨c2, e2, h2⟩ := hg
  refine ⟨c1 + c2, e1 + e2, fun ps => ?_⟩
  have a1 := sr2lchP_mono_e (ps := ps) (Nat.le_add_right e1 e2)
  have a2 := sr2lchP_mono_e (ps := ps) (Nat.le_add_left e2 e1)
  calc f ps + g ps ≤ c1 * sr2lchP_U ps ^ e1 + c2 * sr2lchP_U ps ^ e2 := Nat.add_le_add (h1 ps) (h2 ps)
    _ ≤ c1 * sr2lchP_U ps ^ (e1 + e2) + c2 * sr2lchP_U ps ^ (e1 + e2) := by gcongr
    _ = (c1 + c2) * sr2lchP_U ps ^ (e1 + e2) := by ring

theorem sr2lchP_mul {f g : List ℕ → ℕ} (hf : Sr2lchPoly f) (hg : Sr2lchPoly g) :
    Sr2lchPoly fun ps => f ps * g ps := by
  obtain ⟨c1, e1, h1⟩ := hf
  obtain ⟨c2, e2, h2⟩ := hg
  refine ⟨c1 * c2, e1 + e2, fun ps => ?_⟩
  calc f ps * g ps ≤ (c1 * sr2lchP_U ps ^ e1) * (c2 * sr2lchP_U ps ^ e2) :=
        Nat.mul_le_mul (h1 ps) (h2 ps)
    _ = c1 * c2 * sr2lchP_U ps ^ (e1 + e2) := by ring

theorem sr2lchP_pow {f : List ℕ → ℕ} (hf : Sr2lchPoly f) (k : ℕ) :
    Sr2lchPoly fun ps => f ps ^ k := by
  induction k with
  | zero => simpa using sr2lchP_const 1
  | succ k ih => simpa [pow_succ] using sr2lchP_mul ih hf

theorem sr2lchP_mono {f g : List ℕ → ℕ} (h : ∀ ps, f ps ≤ g ps) (hg : Sr2lchPoly g) :
    Sr2lchPoly f := by
  obtain ⟨c, e, hc⟩ := hg
  exact ⟨c, e, fun ps => (h ps).trans (hc ps)⟩

theorem sr2lchP_sum {α : Type} (l : List α) (F : α → List ℕ → ℕ)
    (h : ∀ a ∈ l, Sr2lchPoly (F a)) : Sr2lchPoly fun ps => (l.map fun a => F a ps).sum := by
  induction l with
  | nil => simpa using sr2lchP_const 0
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact sr2lchP_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem sr2lchP_polyBound {f : List ℕ → ℕ} (hf : Sr2lchPoly f) :
    ∃ s k : ℕ, ∀ ps, f ps ≤ polyBound s k ps := by
  obtain ⟨c, e, h⟩ := hf
  refine ⟨c, e, fun ps => (h ps).trans ?_⟩
  unfold polyBound
  exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le

/-- `polyBound` of a polynomial list is polynomial. -/
theorem sr2lchP_of_polyBound (s k : ℕ) {g : List ℕ → List ℕ}
    (hg : Sr2lchPoly fun ps => ((g ps).map (· + 1)).prod) :
    Sr2lchPoly fun ps => polyBound s k (g ps) := by
  unfold polyBound
  exact sr2lchP_mul (sr2lchP_const _) (sr2lchP_pow hg k)

theorem sr2lchP_needN {need : List ℕ → Need} (hw : Sr2lchPoly fun ps => (need ps).word)
    (hc : Sr2lchPoly fun ps => (need ps).cells) (hd : Sr2lchPoly fun ps => (need ps).depth) :
    PolyNeedN need := by
  obtain ⟨c1, e1, h1⟩ := hw
  obtain ⟨c2, e2, h2⟩ := hc
  obtain ⟨c3, e3, h3⟩ := hd
  refine ⟨c1 + c2 + c3, e1 + e2 + e3, fun ps => ?_⟩
  have hU := sr2lchP_U_pos ps
  have k1 : ∀ c e, c ≤ c1 + c2 + c3 → e ≤ e1 + e2 + e3 →
      c * sr2lchP_U ps ^ e ≤ polyBound (c1 + c2 + c3) (e1 + e2 + e3) ps := fun c e hc he => by
    unfold polyBound
    exact Nat.mul_le_mul ((Nat.lt_two_pow_self).le.trans' hc |>.trans (le_refl _))
      (sr2lchP_mono_e he)
  exact ⟨(h1 ps).trans (k1 _ _ (by omega) (by omega)), (h2 ps).trans (k1 _ _ (by omega) (by omega)),
    (h3 ps).trans (k1 _ _ (by omega) (by omega))⟩

/-! ## The block quantities of a tile -/

def sr2lchMt (s : ℚ × ℚ × ℚ) : ℕ := srRectBlockM s.1 s.2.1 s.2.2
def sr2lchNt (s : ℚ × ℚ × ℚ) (N : ℕ) : ℕ := Nat.log (2 ^ sr2lchMt s) N + 1
def sr2lchDt (s : ℚ × ℚ × ℚ) : ShareDims :=
  incMixDims [IncFactor.dense s.1 s.2.1 s.2.2 1] (sr2lchMt s)

def sr2lchPars (s : ℚ × ℚ × ℚ) (N Q : ℕ) : List ℕ :=
  [(sr2lchDt s).BC, (sr2lchDt s).AB, (sr2lchDt s).AC, (sr2lchDt s).ACU, (sr2lchDt s).ABU,
    (sr2lchDt s).CU, sr2lchNt s N, Q, 1, incSize (sr2lchDt s) (sr2lchNt s N) Q] ++
    incUsPars (incMixUs [IncFactor.dense s.1 s.2.1 s.2.2 1] (sr2lchMt s))

def sr2lchWordT (s : ℚ × ℚ × ℚ) (N : ℕ) : ℕ :=
  (2 ^ sr2lchMt s) ^ sr2lchNt s N + (sr2lchDt s).AC ^ sr2lchNt s N +
    (sr2lchDt s).AB ^ sr2lchNt s N + (sr2lchDt s).BC ^ sr2lchNt s N + 2 ^ sr2lchMt s +
    (sr2lchDt s).AC + (sr2lchDt s).AB + (sr2lchDt s).BC

def sr2lchCellsT (s : ℚ × ℚ × ℚ) (N numR numI numJ Q : ℕ) : ℕ :=
  numR * numJ * (Q * Q + Q) + numI * numJ + 1 +
    (sr2lchDt s).AB ^ sr2lchNt s N * (sr2lchDt s).AC ^ sr2lchNt s N * Q +
    (sr2lchDt s).BC ^ sr2lchNt s N * (sr2lchDt s).AB ^ sr2lchNt s N * Q +
    2 * (sr2lchDt s).BC ^ sr2lchNt s N * (sr2lchDt s).AC ^ sr2lchNt s N * Q

/-- The need of the driver over all tiles. -/
def sr2lchNeed (tiles : List (ℚ × ℚ × ℚ)) (needIP : List ℕ → Need) (ps : List ℕ) : Need where
  word := ps.getD 0 0 + 1 + tiles.length + ps.getD 4 0 * ps.getD 4 0 + 2 * ps.getD 4 0 +
    ps.getD 2 0 + ps.getD 4 0 * ps.getD 2 0 + ps.getD 1 0 * ps.getD 3 0 +
    ps.getD 2 0 * ps.getD 3 0 +
    (tiles.map fun s => sr2lchWordT s (ps.getD 0 0) +
      sr2lchCellsT s (ps.getD 0 0) (ps.getD 1 0) (ps.getD 2 0) (ps.getD 3 0) (ps.getD 4 0) +
      (needIP (sr2lchPars s (ps.getD 0 0) (ps.getD 4 0))).word).sum
  cells := (tiles.map fun s =>
    sr2lchCellsT s (ps.getD 0 0) (ps.getD 1 0) (ps.getD 2 0) (ps.getD 3 0) (ps.getD 4 0) +
      (needIP (sr2lchPars s (ps.getD 0 0) (ps.getD 4 0))).cells).sum
  depth := 2 + (tiles.map fun s => (needIP (sr2lchPars s (ps.getD 0 0) (ps.getD 4 0))).depth).sum

/-! ## Polynomial bounds of the block quantities -/

theorem sr2lchP_Mt_pos (s : ℚ × ℚ × ℚ) : 1 ≤ sr2lchMt s := srRectBlockM_pos _ _ _

theorem sr2lchP_side' {M N : ℕ} (hM : 1 ≤ M) :
    (2 ^ M) ^ (Nat.log (2 ^ M) N + 1) ≤ 2 ^ M * (N + 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact (sr2lchB_side hM hN).trans (Nat.mul_le_mul_left _ (by omega))

theorem sr2lchP_dpow (s : ℚ × ℚ × ℚ) (a : ℕ) :
    Sr2lchPoly fun ps => (2 ^ a) ^ sr2lchNt s (ps.getD 0 0) := by
  have hM := sr2lchP_Mt_pos s
  refine sr2lchP_mono (g := fun ps => (2 ^ sr2lchMt s * (ps.getD 0 0 + 1)) ^ a) (fun ps => ?_)
    (sr2lchP_pow (sr2lchP_mul (sr2lchP_const _) (sr2lchP_add (sr2lchP_getD 0) (sr2lchP_const 1))) a)
  unfold sr2lchNt
  set n := Nat.log (2 ^ sr2lchMt s) (ps.getD 0 0) + 1
  calc (2 ^ a) ^ n = 2 ^ (a * n) := by rw [← pow_mul]
    _ ≤ 2 ^ (sr2lchMt s * n * a) := Nat.pow_le_pow_right (by norm_num) (by
        have : a * n ≤ sr2lchMt s * n * a := by
          calc a * n = 1 * n * a := by ring
            _ ≤ sr2lchMt s * n * a := by gcongr
        exact this)
    _ = ((2 ^ sr2lchMt s) ^ n) ^ a := by rw [← pow_mul, ← pow_mul, Nat.mul_assoc]
    _ ≤ (2 ^ sr2lchMt s * (ps.getD 0 0 + 1)) ^ a := Nat.pow_le_pow_left (sr2lchP_side' hM) a

theorem sr2lchP_dims (s : ℚ × ℚ × ℚ) :
    (∃ a, (sr2lchDt s).AC = 2 ^ a) ∧ (∃ a, (sr2lchDt s).AB = 2 ^ a) ∧
      (∃ a, (sr2lchDt s).BC = 2 ^ a) ∧ (sr2lchDt s).ACU = 1 ∧ (sr2lchDt s).ABU = 1 ∧
      (sr2lchDt s).CU = 1 := by
  simp only [sr2lchDt, sr2lchB_dims]
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial, trivial, trivial⟩

theorem sr2lchP_nt (s : ℚ × ℚ × ℚ) : Sr2lchPoly fun ps => sr2lchNt s (ps.getD 0 0) :=
  sr2lchP_mono (g := fun ps => ps.getD 0 0 + 1) (fun ps => by
      unfold sr2lchNt; have := Nat.log_le_self (2 ^ sr2lchMt s) (ps.getD 0 0); omega)
    (sr2lchP_add (sr2lchP_getD 0) (sr2lchP_const 1))

theorem sr2lchP_AC (s : ℚ × ℚ × ℚ) :
    Sr2lchPoly fun ps => (sr2lchDt s).AC ^ sr2lchNt s (ps.getD 0 0) := by
  obtain ⟨⟨a, ha⟩, -⟩ := sr2lchP_dims s; rw [ha]; exact sr2lchP_dpow s a
theorem sr2lchP_AB (s : ℚ × ℚ × ℚ) :
    Sr2lchPoly fun ps => (sr2lchDt s).AB ^ sr2lchNt s (ps.getD 0 0) := by
  obtain ⟨-, ⟨a, ha⟩, -⟩ := sr2lchP_dims s; rw [ha]; exact sr2lchP_dpow s a
theorem sr2lchP_BC (s : ℚ × ℚ × ℚ) :
    Sr2lchPoly fun ps => (sr2lchDt s).BC ^ sr2lchNt s (ps.getD 0 0) := by
  obtain ⟨-, -, ⟨a, ha⟩, -⟩ := sr2lchP_dims s; rw [ha]; exact sr2lchP_dpow s a

theorem sr2lchP_cells (s : ℚ × ℚ × ℚ) :
    Sr2lchPoly fun ps => sr2lchCellsT s (ps.getD 0 0) (ps.getD 1 0) (ps.getD 2 0) (ps.getD 3 0)
      (ps.getD 4 0) := by
  unfold sr2lchCellsT
  have g := sr2lchP_getD
  have c := sr2lchP_const
  refine sr2lchP_add (sr2lchP_add (sr2lchP_add (sr2lchP_add (sr2lchP_add ?_ ?_) (c 1)) ?_) ?_) ?_
  · exact sr2lchP_mul (sr2lchP_mul (g 1) (g 3)) (sr2lchP_add (sr2lchP_mul (g 4) (g 4)) (g 4))
  · exact sr2lchP_mul (g 2) (g 3)
  · exact sr2lchP_mul (sr2lchP_mul (sr2lchP_AB s) (sr2lchP_AC s)) (g 4)
  · exact sr2lchP_mul (sr2lchP_mul (sr2lchP_BC s) (sr2lchP_AB s)) (g 4)
  · exact sr2lchP_mul (sr2lchP_mul (sr2lchP_mul (c 2) (sr2lchP_BC s)) (sr2lchP_AC s)) (g 4)

theorem sr2lchP_word (s : ℚ × ℚ × ℚ) : Sr2lchPoly fun ps => sr2lchWordT s (ps.getD 0 0) := by
  unfold sr2lchWordT
  have c := sr2lchP_const
  exact sr2lchP_add (sr2lchP_add (sr2lchP_add (sr2lchP_add (sr2lchP_add (sr2lchP_add
    (sr2lchP_add (sr2lchP_dpow s _) (sr2lchP_AC s)) (sr2lchP_AB s)) (sr2lchP_BC s)) (c _))
    (c _)) (c _)) (c _)

theorem sr2lchP_pars (s : ℚ × ℚ × ℚ) :
    Sr2lchPoly fun ps => ((sr2lchPars s (ps.getD 0 0) (ps.getD 4 0)).map (· + 1)).prod := by
  obtain ⟨-, -, -, hACU, hABU, hCU⟩ := sr2lchP_dims s
  have hus : incUsPars (incMixUs [IncFactor.dense s.1 s.2.1 s.2.2 1] (sr2lchMt s)) = [1, 1, 1] :=
    sr2lchB_us _ _ _ _
  have c := sr2lchP_const
  have hsz : Sr2lchPoly fun ps => incSize (sr2lchDt s) (sr2lchNt s (ps.getD 0 0)) (ps.getD 4 0) := by
    unfold incSize
    rw [hACU, hABU, hCU]
    simp only [one_pow, mul_one]
    refine sr2lchP_mono (g := fun ps => 1 +
      (sr2lchDt s).AB ^ sr2lchNt s (ps.getD 0 0) * (sr2lchDt s).AC ^ sr2lchNt s (ps.getD 0 0) *
        ps.getD 4 0 +
      (sr2lchDt s).BC ^ sr2lchNt s (ps.getD 0 0) * (sr2lchDt s).AB ^ sr2lchNt s (ps.getD 0 0) *
        ps.getD 4 0 +
      (sr2lchDt s).BC ^ sr2lchNt s (ps.getD 0 0) * (sr2lchDt s).AC ^ sr2lchNt s (ps.getD 0 0) *
        (2 * ps.getD 4 0)) (fun ps => by gcongr; omega) ?_
    exact sr2lchP_add (sr2lchP_add (sr2lchP_add (c 1)
      (sr2lchP_mul (sr2lchP_mul (sr2lchP_AB s) (sr2lchP_AC s)) (sr2lchP_getD 4)))
      (sr2lchP_mul (sr2lchP_mul (sr2lchP_BC s) (sr2lchP_AB s)) (sr2lchP_getD 4)))
      (sr2lchP_mul (sr2lchP_mul (sr2lchP_BC s) (sr2lchP_AC s)) (sr2lchP_mul (c 2) (sr2lchP_getD 4)))
  unfold sr2lchPars
  rw [hus, hACU, hABU, hCU]
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  obtain ⟨⟨a1, h1⟩, ⟨a2, h2⟩, ⟨a3, h3⟩, -⟩ := sr2lchP_dims s
  have p1 := sr2lchP_add (sr2lchP_nt s) (c 1)
  have p2 := sr2lchP_add (sr2lchP_getD 4) (c 1)
  have p3 := sr2lchP_add hsz (c 1)
  exact sr2lchP_mul (c _) (sr2lchP_mul (c _) (sr2lchP_mul (c _) (sr2lchP_mul (c _)
    (sr2lchP_mul (c _) (sr2lchP_mul (c _) (sr2lchP_mul p1 (sr2lchP_mul p2 (sr2lchP_mul (c _)
      (sr2lchP_mul p3 (sr2lchP_mul (c _) (sr2lchP_mul (c _) (c _))))))))))))

theorem sr2lchNeed_poly (tiles : List (ℚ × ℚ × ℚ)) {needIP : List ℕ → Need}
    (h : PolyNeedN needIP) : PolyNeedN (sr2lchNeed tiles needIP) := by
  obtain ⟨s1, k1, hIP⟩ := h
  have g := sr2lchP_getD
  have c := sr2lchP_const
  have pw : ∀ s : ℚ × ℚ × ℚ,
      Sr2lchPoly fun ps => (needIP (sr2lchPars s (ps.getD 0 0) (ps.getD 4 0))).word := fun s =>
    sr2lchP_mono (fun ps => (hIP _).1) (sr2lchP_of_polyBound s1 k1 (sr2lchP_pars s))
  have pc : ∀ s : ℚ × ℚ × ℚ,
      Sr2lchPoly fun ps => (needIP (sr2lchPars s (ps.getD 0 0) (ps.getD 4 0))).cells := fun s =>
    sr2lchP_mono (fun ps => (hIP _).2.1) (sr2lchP_of_polyBound s1 k1 (sr2lchP_pars s))
  have pd : ∀ s : ℚ × ℚ × ℚ,
      Sr2lchPoly fun ps => (needIP (sr2lchPars s (ps.getD 0 0) (ps.getD 4 0))).depth := fun s =>
    sr2lchP_mono (fun ps => (hIP _).2.2) (sr2lchP_of_polyBound s1 k1 (sr2lchP_pars s))
  refine sr2lchP_needN ?_ ?_ ?_
  · simp only [sr2lchNeed]
    refine sr2lchP_add ?_ (sr2lchP_sum tiles _ fun s _ =>
      sr2lchP_add (sr2lchP_add (sr2lchP_word s) (sr2lchP_cells s)) (pw s))
    exact sr2lchP_add (sr2lchP_add (sr2lchP_add (sr2lchP_add (sr2lchP_add (sr2lchP_add
      (sr2lchP_add (sr2lchP_add (g 0) (c 1)) (c _)) (sr2lchP_mul (g 4) (g 4)))
      (sr2lchP_mul (c 2) (g 4))) (g 2)) (sr2lchP_mul (g 4) (g 2))) (sr2lchP_mul (g 1) (g 3)))
      (sr2lchP_mul (g 2) (g 3))
  · simp only [sr2lchNeed]
    exact sr2lchP_sum tiles _ fun s _ => sr2lchP_add (sr2lchP_cells s) (pc s)
  · simp only [sr2lchNeed]
    exact sr2lchP_add (c 2) (sr2lchP_sum tiles _ fun s _ => pd s)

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
# Shared-rows 2.8532298, outer-bin loop: the need (`ModSr2LayCoreRamBinsNeed`)

`sr2lbNeed menu needIP K0 [N, numR, numI, numJ, Q]`: words and cells cover, for every menu
entry, the size monomials `sr2lbnSz` (sizes and layout of the main body at any `t ≤ T`,
`T = K0 (log2 N + 1)`), and the native's need summed over the entries and over `t ≤ T`.
`sr2lbNeed_poly : PolyNeedN needIP → PolyNeedN (sr2lbNeed menu needIP K0)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-- The largest tensor power. -/
def sr2lbnT (K0 N : ℕ) : ℕ := K0 * (Nat.log2 N + 1)

/-- The native's parameters at entry `s`, power `t`, `Q = 2^w` and `Bd`. -/
def sr2lbnPars (s : List IncFactor × ℕ) (t Q Bd : ℕ) : List ℕ :=
  [(incMixDims s.1 s.2).BC, (incMixDims s.1 s.2).AB, (incMixDims s.1 s.2).AC,
    (incMixDims s.1 s.2).ACU, (incMixDims s.1 s.2).ABU, (incMixDims s.1 s.2).CU, t, 2 * Q, Bd,
    incSize (incMixDims s.1 s.2) t (2 * Q)] ++ incUsPars (incMixUs s.1 s.2)

/-- The size monomials of entry `s`. -/
def sr2lbnSz (s : List IncFactor × ℕ) (K0 N R I J Q : ℕ) : ℕ :=
  let D := incMixDims s.1 s.2
  let T := sr2lbnT K0 N
  let NK := N ^ K0
  R * NK + R * I * Q * (J + 1) + R * I * Q + NK + R * J + R * (J + 1) + R + I * J + J * J +
    R * J * J + J + Q + D.ACU * D.ABU * D.CU + (D.BC + D.AB + D.AC + D.ACU + D.ABU + D.CU) +
    ((D.BC + 1) ^ T + (D.AB + 1) ^ T + (D.AC + 1) ^ T + (D.ACU + 1) ^ T + (D.ABU + 1) ^ T +
      (D.CU + 1) ^ T) +
    (D.AB + 1) ^ T * (D.ABU + 1) ^ T + (D.AC + 1) ^ T * (D.CU + 1) ^ T +
    (D.AB + 1) ^ T * (D.AC + 1) ^ T * (D.ACU + 1) ^ T * (D.ABU + 1) ^ T * (2 * Q) +
    (D.BC + 1) ^ T * (D.AB + 1) ^ T * (D.ABU + 1) ^ T * (2 * Q) +
    (D.BC + 1) ^ T * (D.AC + 1) ^ T * (D.ACU + 1) ^ T * (D.CU + 1) ^ T * (4 * Q) +
    NK * (D.ACU + 1) ^ T + 10

/-- The native's need over the entries and `t ≤ T`. -/
def sr2lbnIP (menu : List (List IncFactor × ℕ)) (needIP : List ℕ → Need) (sel : Need → ℕ)
    (K0 N R J Q : ℕ) : ℕ :=
  (menu.map fun s => ∑ t ∈ Finset.range (sr2lbnT K0 N + 1),
    sel (needIP (sr2lbnPars s t Q (max 1 (R * J))))).sum

/-- **The need of `sr2lcmD_bins`.** -/
def sr2lbNeed (menu : List (List IncFactor × ℕ)) (needIP : List ℕ → Need) (K0 : ℕ)
    (ps : List ℕ) : Need where
  word := menu.length + 100 * (menu.map fun s => sr2lbnSz s K0 (ps.getD 0 0) (ps.getD 1 0)
      (ps.getD 2 0) (ps.getD 3 0) (ps.getD 4 0)).sum +
    sr2lbnIP menu needIP Need.word K0 (ps.getD 0 0) (ps.getD 1 0) (ps.getD 3 0) (ps.getD 4 0)
  cells := 100 * (menu.map fun s => sr2lbnSz s K0 (ps.getD 0 0) (ps.getD 1 0)
      (ps.getD 2 0) (ps.getD 3 0) (ps.getD 4 0)).sum +
    sr2lbnIP menu needIP Need.cells K0 (ps.getD 0 0) (ps.getD 1 0) (ps.getD 3 0) (ps.getD 4 0)
  depth := 6 +
    sr2lbnIP menu needIP Need.depth K0 (ps.getD 0 0) (ps.getD 1 0) (ps.getD 3 0) (ps.getD 4 0)

/-! ## Polynomiality -/

theorem sr2lbn_log (N : ℕ) : 2 ^ (Nat.log2 N + 1) ≤ 2 * (N + 1) := by
  rw [pow_succ]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have := Nat.log2_self_le (n := N) (by omega)
    omega

theorem sr2lbnP_epow (K0 a : ℕ) : Sr2lchPoly fun ps => a ^ sr2lbnT K0 (ps.getD 0 0) := by
  refine sr2lchP_mono (g := fun ps => (2 * (ps.getD 0 0 + 1)) ^ (a * K0)) (fun ps => ?_)
    (sr2lchP_pow (sr2lchP_mul (sr2lchP_const 2) (sr2lchP_add (sr2lchP_getD 0) (sr2lchP_const 1)))
      _)
  unfold sr2lbnT
  set N := ps.getD 0 0
  have ha : a ≤ 2 ^ a := (Nat.lt_two_pow_self).le
  calc a ^ (K0 * (Nat.log2 N + 1)) ≤ (2 ^ a) ^ (K0 * (Nat.log2 N + 1)) := Nat.pow_le_pow_left ha _
    _ = (2 ^ (Nat.log2 N + 1)) ^ (a * K0) := by rw [← pow_mul, ← pow_mul]; ring_nf
    _ ≤ (2 * (N + 1)) ^ (a * K0) := Nat.pow_le_pow_left (sr2lbn_log N) _

theorem sr2lbnP_T (K0 : ℕ) : Sr2lchPoly fun ps => sr2lbnT K0 (ps.getD 0 0) := by
  refine sr2lchP_mono (g := fun ps => K0 * (ps.getD 0 0 + 1)) (fun ps => ?_)
    (sr2lchP_mul (sr2lchP_const _) (sr2lchP_add (sr2lchP_getD 0) (sr2lchP_const 1)))
  unfold sr2lbnT
  have := Nat.log2_le_self (ps.getD 0 0)
  exact Nat.mul_le_mul_left _ (by omega)

/-- Polynomial combinators, applied structurally. -/
macro "sr2lbn_poly" K0:term : tactic =>
  `(tactic| repeat' (first
    | exact sr2lbnP_epow $K0 _
    | exact sr2lbnP_T $K0
    | exact sr2lchP_getD _
    | exact sr2lchP_const _
    | apply sr2lchP_add
    | apply sr2lchP_mul
    | apply sr2lchP_pow))

theorem sr2lbnP_sz (K0 : ℕ) (s : List IncFactor × ℕ) :
    Sr2lchPoly fun ps => sr2lbnSz s K0 (ps.getD 0 0) (ps.getD 1 0) (ps.getD 2 0) (ps.getD 3 0)
      (ps.getD 4 0) := by
  unfold sr2lbnSz
  sr2lbn_poly K0

/-- A sum over `t ≤ g` of terms bounded uniformly. -/
theorem sr2lbnP_rsum {g : List ℕ → ℕ} (hg : Sr2lchPoly g) {f : ℕ → List ℕ → ℕ}
    {B : List ℕ → ℕ} (hB : Sr2lchPoly B) (hf : ∀ ps, ∀ t ≤ g ps, f t ps ≤ B ps) :
    Sr2lchPoly fun ps => ∑ t ∈ Finset.range (g ps + 1), f t ps := by
  refine sr2lchP_mono (g := fun ps => (g ps + 1) * B ps) (fun ps => ?_)
    (sr2lchP_mul (sr2lchP_add hg (sr2lchP_const 1)) hB)
  calc ∑ t ∈ Finset.range (g ps + 1), f t ps ≤ ∑ _t ∈ Finset.range (g ps + 1), B ps :=
        Finset.sum_le_sum fun t ht => hf ps t (by simp at ht; omega)
    _ = (g ps + 1) * B ps := by simp

/-- `incSize` at `t ≤ T`. -/
def sr2lbnSB (D : ShareDims) (T Q : ℕ) : ℕ :=
  D.ACU * D.ABU * D.CU + (D.AB + 1) ^ T * (D.AC + 1) ^ T * (D.ACU + 1) ^ T * (D.ABU + 1) ^ T * (2 * Q) +
    (D.BC + 1) ^ T * (D.AB + 1) ^ T * (D.ABU + 1) ^ T * (2 * Q) +
    (D.BC + 1) ^ T * (D.AC + 1) ^ T * (D.ACU + 1) ^ T * (D.CU + 1) ^ T * (2 * (2 * Q))

theorem sr2lbn_pw {a t T : ℕ} (h : t ≤ T) : a ^ t ≤ (a + 1) ^ T :=
  (Nat.pow_le_pow_left (Nat.le_succ a) t).trans (Nat.pow_le_pow_right (by omega) h)

theorem sr2lbn_size_le (D : ShareDims) {t T : ℕ} (h : t ≤ T) (Q : ℕ) :
    incSize D t (2 * Q) ≤ sr2lbnSB D T Q := by
  unfold incSize sr2lbnSB
  have a1 := sr2lbn_pw (a := D.BC) h
  have a2 := sr2lbn_pw (a := D.AB) h
  have a3 := sr2lbn_pw (a := D.AC) h
  have a4 := sr2lbn_pw (a := D.ACU) h
  have a5 := sr2lbn_pw (a := D.ABU) h
  have a6 := sr2lbn_pw (a := D.CU) h
  gcongr
  omega

/-- The uniform bound of the parameter product. -/
def sr2lbnUB (s : List IncFactor × ℕ) (T Q RJ : ℕ) : ℕ :=
  (([(incMixDims s.1 s.2).BC, (incMixDims s.1 s.2).AB, (incMixDims s.1 s.2).AC,
    (incMixDims s.1 s.2).ACU, (incMixDims s.1 s.2).ABU, (incMixDims s.1 s.2).CU, T, 2 * Q,
    RJ + 1, sr2lbnSB (incMixDims s.1 s.2) T Q] ++ incUsPars (incMixUs s.1 s.2)).map (· + 1)).prod

theorem sr2lbn_pars_le (s : List IncFactor × ℕ) {t T : ℕ} (h : t ≤ T) (Q RJ : ℕ) :
    ((sr2lbnPars s t Q (max 1 RJ)).map (· + 1)).prod ≤ sr2lbnUB s T Q RJ := by
  unfold sr2lbnPars sr2lbnUB
  simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons]
  have h1 := sr2lbn_size_le (incMixDims s.1 s.2) h Q
  have h2 : max 1 RJ ≤ RJ + 1 := by omega
  gcongr

theorem sr2lbnP_UB (K0 : ℕ) (s : List IncFactor × ℕ) :
    Sr2lchPoly fun ps => sr2lbnUB s (sr2lbnT K0 (ps.getD 0 0)) (ps.getD 4 0)
      (ps.getD 1 0 * ps.getD 3 0) := by
  unfold sr2lbnUB sr2lbnSB
  simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons, List.map_nil,
    List.prod_nil]
  sr2lbn_poly K0

theorem sr2lbnP_IP (menu : List (List IncFactor × ℕ)) {needIP : List ℕ → Need}
    (h : PolyNeedN needIP) (K0 : ℕ) (sel : Need → ℕ)
    (hsel : ∀ ps, sel (needIP ps) ≤ polyBound h.choose h.choose_spec.choose ps) :
    Sr2lchPoly fun ps => sr2lbnIP menu needIP sel K0 (ps.getD 0 0) (ps.getD 1 0) (ps.getD 3 0)
      (ps.getD 4 0) := by
  unfold sr2lbnIP
  refine sr2lchP_sum menu _ fun s _ => ?_
  refine sr2lbnP_rsum (sr2lbnP_T K0) (B := fun ps => 2 ^ h.choose *
    sr2lbnUB s (sr2lbnT K0 (ps.getD 0 0)) (ps.getD 4 0) (ps.getD 1 0 * ps.getD 3 0) ^
      h.choose_spec.choose) (sr2lchP_mul (sr2lchP_const _) (sr2lchP_pow (sr2lbnP_UB K0 s) _))
    fun ps t ht => (hsel _).trans ?_
  unfold polyBound
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (sr2lbn_pars_le s ht _ _) _)

theorem sr2lbNeed_poly (menu : List (List IncFactor × ℕ)) {needIP : List ℕ → Need}
    (h : PolyNeedN needIP) (K0 : ℕ) : PolyNeedN (sr2lbNeed menu needIP K0) := by
  have hs := h.choose_spec.choose_spec
  have psz := sr2lchP_sum menu _ fun s _ => sr2lbnP_sz K0 s
  refine sr2lchP_needN ?_ ?_ ?_
  · exact sr2lchP_add (sr2lchP_add (sr2lchP_const _) (sr2lchP_mul (sr2lchP_const _) psz))
      (sr2lbnP_IP menu h K0 Need.word fun ps => (hs ps).1)
  · exact sr2lchP_add (sr2lchP_mul (sr2lchP_const _) psz)
      (sr2lbnP_IP menu h K0 Need.cells fun ps => (hs ps).2.1)
  · exact sr2lchP_add (sr2lchP_const _) (sr2lbnP_IP menu h K0 Need.depth fun ps => (hs ps).2.2)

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
# W16(a) affine kind RAM, class tests: the sum of one code (`ModSr2LayAffineKindRamQBCode`)

Prefix `sr2lakqb`. For one base tuple `τ` (labels `< labS`), integer block coefficients `a`
(`a_β = u_{blkTy β} · d`, or `0` beyond the types), `d ≥ 1` and `Σ_β Sh β ≤ d · E`:

**`sr2lakqb_code`**: `(sr2lakqdS lay a d E (sr2lakqbLaw lay τ pre) : ℚ) =
meanQ(2^E · 2^{−⌊Σ_g u_g σ_g⌋}, pre) · Π_β BDen β`.

Steps: the part laws (`sr2lakqb_LB_eq`), the convolution (`sr2lakqb_Law_eq`), the sum law
(`sr2lakqg_law_done`) and the exponent identity (`sr2lakqb_pow_eq`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Code

variable (lay : Sr2lakLay) (pre : List ℕ) (τ : Sr2lagTb) (a : ℕ → ℤ)

/-- The part of block `β` at a digit vector. -/
def sr2lakqbXp (β : ℕ) (φ : Sr2lakDig lay) : ℕ := sr2lakqdX lay a β (sr2lakqbSig lay τ β φ)

variable (hJ : lay.JT ≤ lay.dX + lay.SP) (hR : τ.lsR < lay.labS) (hD : τ.lsD < lay.labS)
  (hlen : pre.length ≤ sr2lagND lay) (hlt : ∀ x ∈ pre, x < sr2lagRad lay)

include hJ hR hD hlen hlt

/-- The law of the part of block `β`. -/
theorem sr2lakqb_LB_eq {β : ℕ} (hβ : β < lay.nB) (t : ℕ) :
    (sr2lakqdLB lay a (fun β σ => sr2lakqbLaw lay τ pre β σ) β t : ℚ) =
      sr2lakrMeanQ (fun φ => if sr2lakqbXp lay τ a β φ = t then (1 : ℚ) else 0) pre *
        (sr2lakqBDen lay β : ℚ) := by
  unfold sr2lakqdLB
  push_cast
  have h1 : ∀ σ ∈ range (sr2lakqdSp lay β + 1),
      ((if sr2lakqdX lay a β σ = t then (sr2lakqbLaw lay τ pre β σ : ℚ) else 0)) =
        sr2lakrMeanQ (fun φ => (if sr2lakqdX lay a β σ = t then (1 : ℚ) else 0) *
          (if sr2lakqbSig lay τ β φ = σ then (1 : ℚ) else 0)) pre * (sr2lakqBDen lay β : ℚ) := by
    intro σ _
    rw [sr2lakqg_mean_smul, sr2lakqb_law_eq lay pre τ hJ hβ hR hD hlen hlt σ]
    split_ifs <;> ring
  rw [sum_congr rfl h1, ← sum_mul, ← sr2lakqg_mean_sum]
  congr 2
  funext φ
  have hle := sr2lakqb_sig_le lay τ β φ
  rw [sum_eq_single (sr2lakqbSig lay τ β φ)]
  · simp only [if_true, mul_one]
    rfl
  · intro σ _ hne
    rw [if_neg (Ne.symm hne), mul_zero]
  · intro h
    exact absurd (mem_range.2 (by unfold sr2lakqdSp; omega)) h

/-- The convolution of the part laws. -/
theorem sr2lakqb_Law_eq (j : ℕ) (hj : j ≤ lay.nB) (x : ℕ) :
    (sr2lakqdLaw (sr2lakqdLB lay a (fun β σ => sr2lakqbLaw lay τ pre β σ)) j x : ℚ) =
      sr2lakqgLaw (sr2lakqbXp lay τ a) pre j x * ∏ β ∈ range j, (sr2lakqBDen lay β : ℚ) := by
  induction j generalizing x with
  | zero =>
    simp only [sr2lakqdLaw, sr2lakqgLaw, prod_range_zero, mul_one]
    split_ifs <;> simp
  | succ j ih =>
    simp only [sr2lakqdLaw, sr2lakqgLaw]
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun t _ => ?_
    rw [ih (by omega), sr2lakqb_LB_eq lay pre τ a hJ hR hD hlen hlt (by omega), prod_range_succ]
    ring


omit hlen hlt in
/-- The weighted exponent in block form: `d · Σ_g u_g σ_g = Σ_β a_β σ_β`. -/
theorem sr2lakqb_exp_eq (u : ℕ → ℚ) (d : ℕ)
    (ha : ∀ β < lay.nB, (a β : ℚ) = if lay.blkTy β < lay.nTy then u (lay.blkTy β) * d else 0)
    (φ : Sr2lakDig lay) :
    (d : ℚ) * sr2lattExp u φ τ = ∑ β ∈ range lay.nB, (a β : ℚ) * (sr2lakqbSig lay τ β φ : ℚ) := by
  unfold sr2lattExp
  have hs : ∀ g, (sr2lagSigG φ τ g : ℚ) =
      ∑ β ∈ range lay.nB, if lay.blkTy β = g then (sr2lakqbSig lay τ β φ : ℚ) else 0 := by
    intro g
    rw [sr2lsty_sigG_eq]
    push_cast
    refine sum_congr rfl fun β _ => ?_
    split_ifs <;> simp [sr2lakqbSig]
  simp_rw [hs, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun β hβ => ?_
  rw [ha β (mem_range.1 hβ)]
  have : ∀ g ∈ range lay.nTy, (d : ℚ) * (u g * (if lay.blkTy β = g then
      (sr2lakqbSig lay τ β φ : ℚ) else 0)) =
      if lay.blkTy β = g then (d : ℚ) * (u (lay.blkTy β) * (sr2lakqbSig lay τ β φ : ℚ)) else 0 := by
    intro g _
    split_ifs with h
    · rw [h]
    · ring
  rw [sum_congr rfl this, sum_ite_eq]
  split_ifs with h1 h2 h2
  · ring
  · exact absurd (mem_range.1 h1) h2
  · exact absurd (mem_range.2 h2) h1
  · ring

omit hlen hlt in
theorem sr2lakqb_X_int (β : ℕ) (φ : Sr2lakDig lay) :
    (sr2lakqbXp lay τ a β φ : ℤ) =
      (sr2lakqdSh lay a β : ℤ) - a β * (sr2lakqbSig lay τ β φ : ℤ) := by
  unfold sr2lakqbXp sr2lakqdX
  apply Int.toNat_of_nonneg
  have hle := sr2lakqb_sig_le lay τ β φ
  unfold sr2lakqdSh sr2lakqdSp
  have h1 : a β * (sr2lakqbSig lay τ β φ : ℤ) ≤ |a β| * (sr2lakqbSig lay τ β φ : ℤ) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have h2 : |a β| * (sr2lakqbSig lay τ β φ : ℤ) ≤
      |a β| * ((17 * ((lay.ty β).nF + (lay.ty β).nO) : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (abs_nonneg _)
  push_cast at h2 ⊢
  linarith

omit hlen hlt in
theorem sr2lakqb_X_le (β : ℕ) (φ : Sr2lakDig lay) :
    sr2lakqbXp lay τ a β φ ≤ 2 * sr2lakqdSh lay a β := by
  have h := sr2lakqb_X_int lay τ a hJ hR hD β φ
  have hle := sr2lakqb_sig_le lay τ β φ
  have h1 : -(|a β| * (sr2lakqbSig lay τ β φ : ℤ)) ≤ a β * (sr2lakqbSig lay τ β φ : ℤ) := by
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_abs_le _) (by positivity)
  have h2 : |a β| * (sr2lakqbSig lay τ β φ : ℤ) ≤
      |a β| * ((17 * ((lay.ty β).nF + (lay.ty β).nO) : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (abs_nonneg _)
  have h3 : (sr2lakqdSh lay a β : ℤ) = |a β| * ((17 * ((lay.ty β).nF + (lay.ty β).nO) : ℕ) : ℤ) := by
    unfold sr2lakqdSh sr2lakqdSp; push_cast; rfl
  have : (sr2lakqbXp lay τ a β φ : ℤ) ≤ 2 * (sr2lakqdSh lay a β : ℤ) := by linarith
  exact_mod_cast this

omit hlen hlt in
/-- **The exponent identity**: `2^{⌈(D0 + Σ X)/d⌉} = 2^E · 2^{−⌊Σ_g u_g σ_g⌋}`. -/
theorem sr2lakqb_pow_eq (u : ℕ → ℚ) (d E : ℕ) (hd : 0 < d)
    (ha : ∀ β < lay.nB, (a β : ℚ) = if lay.blkTy β < lay.nTy then u (lay.blkTy β) * d else 0)
    (hE : ∑ β ∈ range lay.nB, sr2lakqdSh lay a β ≤ d * E) (φ : Sr2lakDig lay) :
    (2 : ℚ) ^ sr2lakqdE d (sr2lakqdD0 lay a d E) (∑ β ∈ range lay.nB, sr2lakqbXp lay τ a β φ) =
      2 ^ E * sr2lattF u φ τ := by
  set n := sr2lakqdD0 lay a d E + ∑ β ∈ range lay.nB, sr2lakqbXp lay τ a β φ with hn
  set e := sr2lakqdE d (sr2lakqdD0 lay a d E) (∑ β ∈ range lay.nB, sr2lakqbXp lay τ a β φ) with he
  have he' : e = (n + d - 1) / d := rfl
  have hXs : ((∑ β ∈ range lay.nB, sr2lakqbXp lay τ a β φ : ℕ) : ℚ) =
      (∑ β ∈ range lay.nB, sr2lakqdSh lay a β : ℕ) -
        ∑ β ∈ range lay.nB, (a β : ℚ) * (sr2lakqbSig lay τ β φ : ℚ) := by
    push_cast
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun β _ => ?_
    have := sr2lakqb_X_int lay τ a hJ hR hD β φ
    have : ((sr2lakqbXp lay τ a β φ : ℤ) : ℚ) =
        (((sr2lakqdSh lay a β : ℤ) - a β * (sr2lakqbSig lay τ β φ : ℤ) : ℤ) : ℚ) := by rw [this]
    push_cast at this
    exact this
  have hExp := sr2lakqb_exp_eq lay τ a hJ hR hD u d ha φ
  have hD0 : (sr2lakqdD0 lay a d E : ℚ) = (d : ℚ) * E - (∑ β ∈ range lay.nB, sr2lakqdSh lay a β : ℕ) := by
    unfold sr2lakqdD0
    rw [Nat.cast_sub hE]; push_cast; ring
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have hnq : (n : ℚ) = d * E - d * sr2lattExp u φ τ := by
    rw [hn, Nat.cast_add, hD0, hXs, hExp]; ring
  have hExpq : sr2lattExp u φ τ = E - n / d := by
    rw [hnq]; field_simp; ring
  -- Nat bounds on the ceiling
  have h1 : (n + d - 1) / d * d ≤ n + d - 1 := Nat.div_mul_le_self _ _
  have h2 : n + d - 1 < (n + d - 1) / d * d + d := Nat.lt_div_mul_add hd
  rw [← he'] at h1 h2
  have h1' : n ≤ e * d := by omega
  have h2' : e * d < n + d := by omega
  have q1 : (n : ℚ) ≤ e * d := by exact_mod_cast h1'
  have q2 : (e : ℚ) * d < n + d := by exact_mod_cast h2'
  have hfl : ⌊sr2lattExp u φ τ⌋ = (E : ℤ) - e := by
    rw [Int.floor_eq_iff, hExpq]
    push_cast
    constructor
    · rw [sub_le_sub_iff_left, div_le_iff₀ hdq]; linarith
    · have : (e : ℚ) - 1 < n / d := by rw [lt_div_iff₀ hdq]; linarith
      linarith
  unfold sr2lattF
  rw [hfl, neg_sub, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, zpow_natCast]
  field_simp

/-- **The sum of one code** (E4a + E4b + the cross-block convolution). -/
theorem sr2lakqb_code (u : ℕ → ℚ) (d E : ℕ) (hd : 0 < d)
    (ha : ∀ β < lay.nB, (a β : ℚ) = if lay.blkTy β < lay.nTy then u (lay.blkTy β) * d else 0)
    (hE : ∑ β ∈ range lay.nB, sr2lakqdSh lay a β ≤ d * E) :
    (sr2lakqdS lay a d E (fun β σ => sr2lakqbLaw lay τ pre β σ) : ℚ) =
      sr2lakrMeanQ (fun φ : Sr2lakDig lay => 2 ^ E * sr2lattF u φ τ) pre *
        ∏ β ∈ range lay.nB, (sr2lakqBDen lay β : ℚ) := by
  have hlaw := sr2lakqg_law_done (sr2lakqb_rad_pos lay) pre hlen hlt lay.nB
    (sr2lakqbSB lay pre τ)
    (fun j hj k hk hne => sr2lakqb_sb_disj lay pre τ hJ hR hD hj hk hne)
    (sr2lakqbXp lay τ a)
    (fun j hj φ ψ h => by
      unfold sr2lakqbXp
      rw [sr2lakqb_dep lay pre τ hJ hj hR hD hlen hlt φ ψ h])
    (fun s => (2 : ℚ) ^ sr2lakqdE d (sr2lakqdD0 lay a d E) s) (sr2lakqdXM lay a)
    (fun φ => by
      unfold sr2lakqdXM
      exact sum_le_sum fun β _ => sr2lakqb_X_le lay τ a hJ hR hD β φ)
  have hpt : (fun φ => (2 : ℚ) ^ sr2lakqdE d (sr2lakqdD0 lay a d E)
      (∑ β ∈ range lay.nB, sr2lakqbXp lay τ a β φ)) = fun φ : Sr2lakDig lay => 2 ^ E * sr2lattF u φ τ :=
    funext fun φ => sr2lakqb_pow_eq lay τ a hJ hR hD u d E hd ha hE φ
  rw [hpt] at hlaw
  rw [hlaw, sum_mul]
  unfold sr2lakqdS
  push_cast
  refine sum_congr rfl fun x _ => ?_
  rw [sr2lakqb_Law_eq lay pre τ a hJ hR hD hlen hlt lay.nB le_rfl x]
  ring

end Code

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
# W16(a) affine kind RAM, class tests: the exact integer value (`ModSr2LayAffineKindRamQBInt`)

Prefix `sr2lakqb`.

* **`sr2lakqb_valC_eq`**: `(sr2lakqdValC sr2lakqbLaw L n p η N es inst π pre : ℚ) =
  meanQ(cls_p, pre) · CDen` (no hypothesis on `p`);
* **`sr2lakqc_int_done : type_of% @sr2lakqc_int`**.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Int

variable (L : Sr2LaySpec) (p : ℕ)

theorem sr2lakqb_den_pos : 0 < sr2lakqdDen L p :=
  prod_pos fun g _ => (sr2laktrU L p g).den_pos

/-- `a_g = u_g · d` exactly for `g < nb`. -/
theorem sr2lakqb_A_eq {g : ℕ} (hg : g < L.nb) :
    (sr2lakqdA L p g : ℚ) = sr2laktrU L p g * (sr2lakqdDen L p : ℚ) := by
  unfold sr2lakqdA
  have hdvd : (sr2laktrU L p g).den ∣ sr2lakqdDen L p :=
    dvd_prod_of_mem _ (mem_range.2 hg)
  obtain ⟨k, hk⟩ := hdvd
  have hx : sr2laktrU L p g * (sr2lakqdDen L p : ℚ) = (((sr2laktrU L p g).num * k : ℤ) : ℚ) := by
    rw [hk]; push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  rw [hx, Int.floor_intCast]

variable (lay : Sr2lakLay) (hnTy : lay.nTy = L.nb)
include hnTy

theorem sr2lakqb_AB_eq {β : ℕ} :
    (sr2lakqdAB L p lay β : ℚ) =
      if lay.blkTy β < lay.nTy then sr2laktrU L p (lay.blkTy β) * (sr2lakqdDen L p : ℕ) else 0 := by
  unfold sr2lakqdAB
  split_ifs with h
  · exact sr2lakqb_A_eq L p (hnTy ▸ h)
  · simp

theorem sr2lakqb_Sh_le :
    ∑ β ∈ range lay.nB, sr2lakqdSh lay (sr2lakqdAB L p lay) β ≤
      sr2lakqdDen L p * sr2lakqEmax lay (sr2laktrU L p) := by
  unfold sr2lakqEmax
  rw [mul_sum]
  refine sum_le_sum fun β _ => ?_
  have h := sr2lakqb_AB_eq L p lay hnTy (β := β)
  have hd : (0 : ℚ) < sr2lakqdDen L p := by exact_mod_cast sr2lakqb_den_pos L p
  have key : ((sr2lakqdAB L p lay β).natAbs : ℚ) ≤
      (sr2lakqdDen L p : ℚ) * (⌈|sr2laktrU L p (lay.blkTy β)|⌉₊ : ℚ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, h]
    split_ifs
    · rw [abs_mul, abs_of_pos hd, mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) hd.le
    · simp only [abs_zero]; positivity
  have key' : (sr2lakqdAB L p lay β).natAbs ≤
      sr2lakqdDen L p * ⌈|sr2laktrU L p (lay.blkTy β)|⌉₊ := by exact_mod_cast key
  calc sr2lakqdSh lay (sr2lakqdAB L p lay) β
      = (sr2lakqdAB L p lay β).natAbs * sr2lakqdSp lay β := rfl
    _ ≤ (sr2lakqdDen L p * ⌈|sr2laktrU L p (lay.blkTy β)|⌉₊) * sr2lakqdSp lay β :=
      Nat.mul_le_mul_right _ key'
    _ = _ := by unfold sr2lakqdSp; ring

end Int

section Main

variable (L : Sr2LaySpec) (n p : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)
  {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
  (pre : List ℕ)

theorem sr2lakqb_tbOf_lab {lay : Sr2lakLay} {c : ℕ} (hc : c < sr2lagNTb lay) :
    (sr2lagTbOf lay c).lsR < lay.labS ∧ (sr2lagTbOf lay c).lsD < lay.labS := by
  unfold sr2lagNTb at hc
  have hS : 0 < lay.labS := by
    rcases Nat.eq_zero_or_pos lay.labS with h | h
    · rw [h] at hc; simp at hc
    · exact h
  refine ⟨Nat.mod_lt _ hS, ?_⟩
  show c / 17 ^ lay.dZ / 17 ^ lay.dX / lay.labT / lay.labS / lay.labT < lay.labS
  simp only [Nat.div_div_eq_div_mul]
  have hP : lay.labS * lay.labT * lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ =
      lay.labS * (17 ^ lay.dZ * 17 ^ lay.dX * lay.labT * lay.labS * lay.labT) := by ring
  rw [hP] at hc
  have hQ : 0 < 17 ^ lay.dZ * 17 ^ lay.dX * lay.labT * lay.labS * lay.labT :=
    Nat.pos_of_ne_zero fun h => by rw [h] at hc; simp at hc
  rw [Nat.div_lt_iff_lt_mul hQ]
  exact lt_of_lt_of_eq hc (by ring)

/-- **The class value is exact.** -/
theorem sr2lakqb_valC_eq (hlen : pre.length ≤ sr2lagND (sr2lakLay L n η N es))
    (hlt : ∀ x ∈ pre, x < sr2lagRad (sr2lakLay L n η N es)) :
    ((sr2lakqdValC sr2lakqbLaw L n p η N es inst π pre : ℕ) : ℚ) =
      sr2lakrMeanQ (sr2lattCls (lay := sr2lakLay L n η N es) (sr2laktrU L p)
          (sr2lattW (sr2lakLay L n η N es) inst π) p) pre *
        (sr2lakqCDen (sr2lakLay L n η N es) (sr2laktrU L p) (max 1 (sr2lattMuTot inst)) : ℚ) := by
  set lay := sr2lakLay L n η N es with hlay
  have hnTy : lay.nTy = L.nb := rfl
  have hJ : lay.JT ≤ lay.dX + lay.SP := sr2lakrj_JT_le L n η N es
  have hd := sr2lakqb_den_pos L p
  have hE := sr2lakqb_Sh_le L p lay hnTy
  have ha : ∀ β < lay.nB, (sr2lakqdAB L p lay β : ℚ) =
      if lay.blkTy β < lay.nTy then sr2laktrU L p (lay.blkTy β) * (sr2lakqdDen L p : ℕ) else 0 :=
    fun β _ => sr2lakqb_AB_eq L p lay hnTy
  set M := max 1 (sr2lattMuTot inst) with hM
  have hMpos : (0 : ℚ) < M := by exact_mod_cast (show 0 < M by omega)
  unfold sr2lakqdValC sr2lakqdV sr2lakqCDen sr2lattCls
  rw [← hlay, ← hM]
  push_cast
  -- the mean of a finite sum
  rw [show (fun φ : Sr2lakDig lay => ∑ c ∈ range (sr2lagNTb lay),
      if sr2lattIn lay p c then sr2lattW lay inst π (sr2lagTbOf lay c) *
        sr2lattF (sr2laktrU L p) φ (sr2lagTbOf lay c) else 0) =
      fun φ => ∑ c ∈ range (sr2lagNTb lay), (if sr2lattIn lay p c then
        sr2lattW lay inst π (sr2lagTbOf lay c) else 0) * sr2lattF (sr2laktrU L p) φ (sr2lagTbOf lay c)
      from funext fun φ => sum_congr rfl fun c _ => by split_ifs <;> simp]
  rw [sr2lakqg_mean_sum, sum_mul]
  refine sum_congr rfl fun c hc => ?_
  have hlab := sr2lakqb_tbOf_lab (mem_range.1 hc)
  rw [sr2lakqg_mean_smul]
  split_ifs with hin
  · have hcode := sr2lakqb_code lay pre (sr2lagTbOf lay c) (sr2lakqdAB L p lay) hJ hlab.1 hlab.2
      hlen hlt (sr2laktrU L p) (sr2lakqdDen L p) (sr2lakqEmax lay (sr2laktrU L p)) hd ha hE
    rw [show (fun β σ => sr2lakqbLaw lay (sr2lagTbOf lay c) pre β σ) =
      sr2lakqbLaw lay (sr2lagTbOf lay c) pre from rfl] at hcode
    rw [hcode]
    have hmean : sr2lakrMeanQ (fun φ : Sr2lakDig lay => 2 ^ sr2lakqEmax lay (sr2laktrU L p) *
        sr2lattF (sr2laktrU L p) φ (sr2lagTbOf lay c)) pre =
        2 ^ sr2lakqEmax lay (sr2laktrU L p) *
          sr2lakrMeanQ (fun φ : Sr2lakDig lay => sr2lattF (sr2laktrU L p) φ (sr2lagTbOf lay c)) pre :=
      sr2lakqg_mean_smul _ _ _
    rw [hmean]
    unfold sr2lattW
    rw [← hM]
    field_simp
    push_cast
    ring
  · ring

/-- **`sr2lakqc_int`**: the class value numerator is exactly `meanQ(cls_p, pre) · CDen`. -/
theorem sr2lakqc_int_done : stub_pi% @sr2lakqc_int.stmt := by
  intro S L n η N es _hη _hdom p _hp numR numI numJ w nP inst π pre hlen hlt
  have h := sr2lakqb_valC_eq L n p η N es inst π pre hlen hlt
  rw [← h]
  congr 1
  unfold sr2lakqValC sr2lakqA
  rw [← h, Nat.floor_natCast]

end Main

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
# Projected visible kind RAM: the wTups consumer core (`ModSr2LayVisKindProjRamTuC`)

Prefix `sr2lvkptu`. The front block `sr2lvkptuCodeA L W m b` (28 procedures, entry `b`): the top
body, the inner body, the G library (`sr2lvkpglLib`, at `b + 2`) and `srLog2Body` (at `b + 27`).
The tuple adapter (`sr2lkrtaBody`, ModSr2LayKindRamLibTupsAd*) is called at `b + 28`; the package
places its code there.

The inner body (args: the 14 `sr2lcArgs`, then `PB, FR, PH, TUP`): `PG := PB + np`; the G
procedure writes the full projected geometry at `PG` and returns `SCR = PG + len`;
`Wb := nK + NF + NO + log₂(numR + numJ + nP + 1) + 1` (`sr2lvkptuWb`); then the adapter
is called with `sr2lcArgs ++ [PH, TUP, PG, Wb, SCR]`.

**`sr2lvkptu_core`** takes the adapter as a hypothesis `hA` (any memory that agrees with the input
outside `[PG, PG + len)` and holds the geometry there): the package derives `hA` from
`sr2lkrta_meets`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The top body. Args `0 N, 1 numR, 2 numI, 3 numJ, 4 2^w, 5–10 csr, 11 nP, 12 POOL, 13 SLOTS,
14 FR, 15 PH, 16 TUP, 17… es, 17+m PB`: forwards to the inner body. -/
def sr2lvkptuTop (m iIn : ℕ) : Stmt :=
  .call iIn [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13,
    v (17 + m), v 14, v 15, v 16] 0

/-- The inner body. Args `0–13` the `sr2lcArgs`, `14 PB, 15 FR, 16 PH, 17 TUP`;
locals `18 PG, 19 SCR, 20 Wb`. -/
def sr2lvkptuBody (np iG iLg iA : ℕ) : Stmt :=
  .set 18 (v 14 +' k np) ;;
  .call iG [v 14, v 15, v 18] 19 ;;
  .call iLg [v 1 +' v 3 +' v 11 +' k 1] 20 ;;
  .set 20 (M (v 18) +' M (v 18 +' k 1) +' M (v 18 +' k 3) +' v 20 +' k 1) ;;
  .call iA [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13,
    v 16, v 17, v 18, v 20, v 19] 0

/-- **The wTups front block** (entry `b`, 28 procedures; the adapter goes at `b + 28`). -/
noncomputable def sr2lvkptuCodeA (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (m b : ℕ) :
    List Stmt :=
  [sr2lvkptuTop m (b + 1), sr2lvkptuBody (sr2lvkprpNp L.nb) (b + 2) (b + 27) (b + 28)] ++
    sr2lvkpglLib L W (b + 2) ++ [srLog2Body]

theorem sr2lvkptu_codeA_len (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (m b : ℕ) :
    (sr2lvkptuCodeA L W m b).length = 28 := by
  simp [sr2lvkptuCodeA, sr2lvkpglLib]

/-- The width of the projected wTups core: `nK + NF + NO + log₂(numR + numJ + nP + 1) + 1`
(so `numR, numJ, nP < 2^Wb`). -/
noncomputable def sr2lvkptuWb (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (numR numJ nP : ℕ) : ℕ :=
  (sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).NF + sr2lvkpgiNO L W η N es +
    Nat.log2 (numR + numJ + nP + 1) + 1

/-- The explicit form of `sr2lcArgs ++ [PH, TUP, PG, Wb, SCR]` (the adapter's arguments). -/
def sr2lvkptuAArgs {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (N nP POOL SLOTS PH TUP PG Wb SCR : ℕ) : List ℤ :=
  [(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ), (csr.T_TAB : ℤ),
    (csr.E_OFF : ℤ), (csr.E_I : ℤ), (csr.E_D : ℤ), (csr.L_OFF : ℤ), (csr.L_VAL : ℤ), (nP : ℤ),
    (POOL : ℤ), (SLOTS : ℤ), (PH : ℤ), (TUP : ℤ), (PG : ℤ), (Wb : ℤ), (SCR : ℤ)]

theorem sr2lvkptu_aargs {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) (N nP POOL SLOTS PH TUP PG Wb SCR : ℕ) :
    sr2lvkptuAArgs csr N nP POOL SLOTS PH TUP PG Wb SCR =
      sr2lcArgs csr N nP POOL SLOTS ++
        [(PH : ℤ), (TUP : ℤ), (PG : ℤ), (Wb : ℤ), (SCR : ℤ)] := rfl

/-- **The adapter hypothesis** at the projected geometry: from any memory `μ'` that agrees with
`μ` outside `[PG, PG + len)` and holds the geometry (and its table addresses) at `PG`, the
procedure at `iA` writes the tuple system `tups` in `[TUP, TEND)`, `TEND ≤ PB`, within time `TA`,
keeping the cells below `TUP`. -/
def Sr2lvkptuAd (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)
    (lim : Limits) (Q : Program) (iA d : ℕ) {numR numI numJ w nP : ℕ}
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    (POOL SLOTS PH TUP PB : ℕ)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    (tups : List (Sr2Tup numR numJ w nP)) (TA : ℕ) : Prop :=
  ∀ μ' : ℕ → ℤ,
    (∀ a, a < PB + sr2lvkprpNp L.nb ∨ PB + sr2lvkprpNp L.nb + sr2lvkpgiLen L W η N es ≤ a →
      μ' a = μ a) →
    Sr2lkrlParLoc μ' (PB + sr2lvkprpNp L.nb)
      (PB + sr2lvkprpNp L.nb + sr2lvkpgiLen L W η N es) (sr2lvkpaeG L W η N es φ)
      (sr2lvkpaeS L W η N es φ) L.nb →
    Sr2lvkpgpTabs μ' (PB + sr2lvkprpNp L.nb) (2 ^ (sr2lvkpGd L W N es).nK)
      (sr2lvkpGd L W N es).NF (sr2lvkpgiNO L W η N es) (sr2lvkpgiW L W η N es) →
    Meets lim Q iA d
      (sr2lvkptuAArgs csr N nP POOL SLOTS PH TUP (PB + sr2lvkprpNp L.nb)
        (sr2lvkptuWb L W η N es numR numJ nP)
        (PB + sr2lvkprpNp L.nb + sr2lvkpgiLen L W η N es)) μ' TA
      (fun res μ'' => ∃ TEND : ℕ, res = (TEND : ℤ) ∧ TUP ≤ TEND ∧ TEND ≤ PB ∧
        Sr2TupMemLoc μ'' TUP TEND tups ∧ ∀ a < TUP, μ'' a = μ' a)

/-- The time of the core (without the top's forwarding). -/
noncomputable def sr2lvkptuT (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (numR numJ nP TA : ℕ) : ℕ :=
  sr2lvkpgiT L W η N es + srLog2Steps (numR + numJ + nP + 1) + TA + 100

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- The wTups inner body. -/
theorem sr2lvkptu_inner {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
    {η : ℚ} {N : ℕ} {lim : Limits} {Q : Program} {b dp m : ℕ}
    (hQ : ∀ i < 28, Q[b + i]? = (sr2lvkptuCodeA L W m b)[i]?) (hd : dp + 11 < lim.depth)
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {POOL SLOTS FR PH TUP PB TA : ℕ} (es : List ℕ)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    {tups : List (Sr2Tup numR numJ w nP)}
    (hdig : Sr2lcDigitsAt μ FR (sr2lcDigits φ)) (hTP : TUP ≤ PB)
    (hseg : Seg μ PB (sr2lvkpRamPar S L W η N es))
    (hlimG : Sr2lvkpgiLim lim L W η N es PB FR (PB + sr2lvkprpNp L.nb))
    (hsp : PB + sr2lvkprpNp L.nb + sr2lvkpgiLen L W η N es ≤ lim.space)
    (hword : (((2 * sr2lvkptuWb L W η N es numR numJ nP + 3) *
      2 ^ (2 * sr2lvkptuWb L W η N es numR numJ nP + 2) : ℕ) : ℤ) + lim.space ≤ lim.word)
    (hA : Sr2lvkptuAd L W η N es lim Q (b + 28) (dp + 1) csr POOL SLOTS PH TUP PB φ tups TA) :
    Meets lim Q (b + 1) dp
      [(N : ℤ), (numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ), (csr.T_TAB : ℤ),
        (csr.E_OFF : ℤ), (csr.E_I : ℤ), (csr.E_D : ℤ), (csr.L_OFF : ℤ), (csr.L_VAL : ℤ),
        (nP : ℤ), (POOL : ℤ), (SLOTS : ℤ), (PB : ℤ), (FR : ℤ), (PH : ℤ), (TUP : ℤ)] μ
      (sr2lvkptuT L W η N es numR numJ nP TA)
      (fun res μ' => ∃ TEND : ℕ, res = (TEND : ℤ) ∧ TUP ≤ TEND ∧ TEND ≤ PB ∧
        Sr2TupMemLoc μ' TUP TEND tups ∧ ∀ a < TUP, μ' a = μ a) := by
  have gQ : ∀ i (hi : i < 28), Q[b + i]? = some ((sr2lvkptuCodeA L W m b)[i]'(by
      rw [sr2lvkptu_codeA_len]; exact hi)) :=
    fun i hi => by rw [hQ i hi, List.getElem?_eq_getElem]
  have q0 : Q[b + 1]? = some (sr2lvkptuBody (sr2lvkprpNp L.nb) (b + 2) (b + 27) (b + 28)) :=
    gQ 1 (by norm_num)
  have qG : ∀ i < 25, Q[b + 2 + i]? = (sr2lvkpglLib L W (b + 2))[i]? := fun i hi => by
    rw [show b + 2 + i = b + (2 + i) by omega, hQ _ (by omega)]
    unfold sr2lvkptuCodeA
    rw [List.append_assoc, List.getElem?_append_right (by simp),
      List.getElem?_append_left (by simp [sr2lvkpglLib]; omega)]
    simp
  have qLg : Q[b + 27]? = some srLog2Body := by
    rw [hQ 27 (by norm_num)]; simp [sr2lvkptuCodeA, sr2lvkpglLib]
  -- names
  set g := sr2lvkpaeG L W η N es φ with hg
  obtain ⟨hgNO, hgK, hgF⟩ := sr2lvkpae_gNO L W η N es φ
  rw [← hg] at hgNO hgK hgF
  obtain ⟨PG, hPG⟩ : ∃ x, x = PB + sr2lvkprpNp L.nb := ⟨_, rfl⟩
  rw [← hPG] at hlimG hsp
  obtain ⟨Wb, hWb⟩ : ∃ x, x = sr2lvkptuWb L W η N es numR numJ nP := ⟨_, rfl⟩
  rw [← hWb] at hword
  obtain ⟨len, hlen⟩ : ∃ x, x = sr2lvkpgiLen L W η N es := ⟨_, rfl⟩
  rw [← hlen] at hsp
  unfold Sr2lvkptuAd at hA
  rw [← hPG, ← hWb, ← hlen, ← hg] at hA
  have hspz : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hsw : (lim.space : ℤ) ≤ lim.word := by
    have : (0 : ℤ) ≤ (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) := Nat.cast_nonneg _
    linarith
  refine Meets.of_body q0 ?_
  unfold sr2lvkptuBody sr2lvkptuT
  -- PG
  have hPGz : (PG : ℤ) = PB + ((sr2lvkprpNp L.nb : ℕ) : ℤ) := by rw [hPG]; push_cast; ring
  have hPBw : (PB : ℤ) + ((sr2lvkprpNp L.nb : ℕ) : ℤ) ≤ lim.word := by
    have : (PB : ℤ) + ((sr2lvkprpNp L.nb : ℕ) : ℤ) ≤ lim.space := by
      exact_mod_cast (show PB + sr2lvkprpNp L.nb ≤ lim.space by omega)
    linarith
  light_set (PG : ℤ) using hPGz, hPBw
  -- the geometry
  have hGl := sr2lvkpgl_meets (P := Q) (b := b + 2) (d := dp + 1) qG (by omega) φ hseg hdig hlimG
  rw [← hlen] at hGl
  light_call hGl with r1 μ1 ⟨rfl, hPL, hk1, hTabs⟩
  have hk1' : ∀ a < PG, μ1 a = μ a := fun a ha => hk1 a (Or.inl ha)
  -- log2
  obtain ⟨n0, hn0⟩ : ∃ x, x = numR + numJ + nP + 1 := ⟨_, rfl⟩
  have eWb : Wb = g.nK + g.NF + g.NO + Nat.log2 n0 + 1 := by
    rw [hWb, hn0, hgNO, hgK, hgF]; rfl
  have hn0lt : n0 < 2 ^ (Nat.log2 n0 + 1) := Nat.lt_log2_self
  have h2W : 2 ^ (Nat.log2 n0 + 1) ≤ 2 ^ Wb := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hBig : 2 ^ (Wb + 1) ≤ (2 * Wb + 3) * 2 ^ (2 * Wb + 2) :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hn0z : ((2 * n0 + 2 : ℕ) : ℤ) ≤ lim.word := by
    have e1 : 2 * n0 + 2 ≤ 2 ^ (Wb + 1) := by rw [pow_succ]; omega
    have : ((2 * n0 + 2 : ℕ) : ℤ) ≤ (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by
      exact_mod_cast e1.trans hBig
    linarith
  have hLg := srLog2_meets (lim := lim) (P := Q) (d := dp + 1) (n := n0) (μ := μ1) qLg
    (by rw [hn0]; omega) hn0z
  have hn0e : ((numR : ℤ) + numJ + nP + 1) = (n0 : ℤ) := by rw [hn0]; push_cast; ring
  have hT0 : (srLog2Steps n0 : ℤ) = (srLog2Steps (1 + numR + numJ + nP) : ℤ) := by
    rw [hn0]; congr 2; omega
  light_call hLg using hn0e, hT0 with r2 μ2 ⟨rfl, rfl⟩
  -- Wb
  obtain ⟨SFT, SOT, RFT, ROT, SIGT, a0, a1, -, a3, -⟩ := hPL.at
  replace a0 : μ2 PG = (g.nK : ℤ) := a0
  replace a1 : μ2 (PG + 1) = (g.NF : ℤ) := a1
  replace a3 : μ2 (PG + 3) = (g.NO : ℤ) := a3
  have l0 := sr2lvkpae_ld (μ := μ2) (a := (PG : ℤ)) (b := PG) rfl a0
  have l1 := sr2lvkpae_ld (μ := μ2) (a := (PG : ℤ) + 1) (b := PG + 1) (by push_cast; ring) a1
  have l3 := sr2lvkpae_ld (μ := μ2) (a := (PG : ℤ) + 3) (b := PG + 3) (by push_cast; ring) a3
  have hWbz : (Wb : ℤ) = (g.nK : ℤ) + g.NF + g.NO + (Nat.log2 n0 : ℤ) + 1 := by
    rw [eWb]; push_cast; ring
  have hWbw : (Wb : ℤ) ≤ lim.word := by
    have : ((Wb : ℕ) : ℤ) ≤ (((2 * Wb + 3) * 2 ^ (2 * Wb + 2) : ℕ) : ℤ) := by
      exact_mod_cast (show Wb ≤ (2 * Wb + 3) * 2 ^ (2 * Wb + 2) by
        have : Wb < 2 ^ (2 * Wb + 2) := lt_of_lt_of_le Nat.lt_two_pow_self
          (Nat.pow_le_pow_right (by norm_num) (by omega))
        nlinarith)
    linarith
  have hLen : len = 11 + sr2lvkdtlTT (2 ^ (sr2lvkpGd L W N es).nK) (sr2lvkpGd L W N es).NF
      (sr2lvkpgiNO L W η N es) + sr2lvkpgiW L W η N es +
      2 ^ (sr2lvkpGd L W N es).nK * 2 ^ (sr2lvkpGd L W N es).nK * L.nb +
      (sr2lvkpruList L W).length + sr2lvkpraLen L.nb +
      ((sr2lvkpGd L W N es).Bt + 1) * ((sr2lvkpGd L W N es).Bt + 1) +
      sr2lvkpgiW L W η N es := by rw [hlen]; rfl
  have h11 : 11 ≤ len := by rw [hLen]; omega
  have hPG1 : (PG : ℤ) + 1 < lim.space := by exact_mod_cast (show PG + 1 < lim.space by omega)
  have hPG3 : (PG : ℤ) + 3 < lim.space := by exact_mod_cast (show PG + 3 < lim.space by omega)
  have hPG0 : (PG : ℤ) < lim.space := by exact_mod_cast (show PG < lim.space by omega)
  light_set (Wb : ℤ) using l0, l1, l3, a0, a1, a3, hWbz, hPG0, hPG1, hPG3, hWbw
  -- the adapter
  have hAd := hA μ2 hk1 hPL hTabs
  unfold sr2lvkptuAArgs at hAd
  light_call hAd with r3 μ3 ⟨TEND, hr3, hT1, hT2, hloc, hk3⟩
  exact ⟨TEND, hr3, hT1, hT2, hloc, fun a ha => (hk3 a ha).trans (hk1' a (by omega))⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- **The wTups core.** -/
theorem sr2lvkptu_core {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
    {η : ℚ} {N : ℕ} {lim : Limits} {Q : Program} {b dp m : ℕ}
    (hQ : ∀ i < 28, Q[b + i]? = (sr2lvkptuCodeA L W m b)[i]?) (hd : dp + 12 < lim.depth)
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {POOL SLOTS FR PH TUP PB TA : ℕ} (es : List ℕ) (hm : es.length = m)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    {tups : List (Sr2Tup numR numJ w nP)}
    (hdig : Sr2lcDigitsAt μ FR (sr2lcDigits φ)) (hTP : TUP ≤ PB)
    (hseg : Seg μ PB (sr2lvkpRamPar S L W η N es))
    (hlimG : Sr2lvkpgiLim lim L W η N es PB FR (PB + sr2lvkprpNp L.nb))
    (hsp : PB + sr2lvkprpNp L.nb + sr2lvkpgiLen L W η N es ≤ lim.space)
    (hword : (((2 * sr2lvkptuWb L W η N es numR numJ nP + 3) *
      2 ^ (2 * sr2lvkptuWb L W η N es numR numJ nP + 2) : ℕ) : ℤ) + lim.space ≤ lim.word)
    (hA : Sr2lvkptuAd L W η N es lim Q (b + 28) (dp + 2) csr POOL SLOTS PH TUP PB φ tups TA) :
    Meets lim Q b dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (PH : ℤ), (TUP : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [((PB : ℕ) : ℤ)]) μ
      (sr2lvkptuT L W η N es numR numJ nP TA + 50)
      (fun res μ' => ∃ TEND : ℕ, res = (TEND : ℤ) ∧ TUP ≤ TEND ∧ TEND ≤ PB ∧
        Sr2TupMemLoc μ' TUP TEND tups ∧ ∀ a < TUP, μ' a = μ a) := by
  have hin := sr2lvkptu_inner (S := S) (lim := lim) (Q := Q) (b := b) (dp := dp + 1) (m := m)
    hQ (by omega) csr es φ hdig hTP hseg hlimG hsp hword hA
  have q0 : Q[b]? = some (sr2lvkptuTop m (b + 1)) := by
    have h0 := hQ 0 (by norm_num)
    simpa [sr2lvkptuCodeA] using h0
  refine Meets.of_body q0 ?_
  unfold sr2lvkptuTop
  set vals := sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (PH : ℤ), (TUP : ℤ)] ++
    es.map (fun e : ℕ => (e : ℤ)) ++ [((PB : ℕ) : ℤ)] with hvals
  have h14 := sr2lkrw_args_len csr N nP POOL SLOTS
  have fA : ∀ i < 14, frame vals i = (sr2lcArgs csr N nP POOL SLOTS).getD i 0 := fun i hi => by
    simp only [hvals, frame, List.getD_eq_getElem?_getD]
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_left (by omega)]
  have hFR' : frame vals 14 = (FR : ℤ) := by
    simp only [hvals, frame, List.getD_eq_getElem?_getD]
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega), h14]
    simp
  have hPH : frame vals 15 = (PH : ℤ) := by
    simp only [hvals, frame, List.getD_eq_getElem?_getD]
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega), h14]
    simp
  have hTU : frame vals 16 = (TUP : ℤ) := by
    simp only [hvals, frame, List.getD_eq_getElem?_getD]
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega), h14]
    simp
  have hPBv : frame vals (17 + m) = (PB : ℤ) := by
    simp only [frame, List.getD_eq_getElem?_getD]
    rw [hvals, List.getElem?_append_right (by simp [h14, hm]; omega)]
    simp [h14, hm]
    rw [show 17 + m - (14 + (m + 1 + 1 + 1)) = 0 by omega]; rfl
  have f0 : frame vals 0 = (N : ℤ) := by rw [fA 0 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have g0 : vals[0]?.getD 0 = (N : ℤ) := by simpa [frame] using f0
  have f1 : frame vals 1 = (numR : ℤ) := by rw [fA 1 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have g1 : vals[1]?.getD 0 = (numR : ℤ) := by simpa [frame] using f1
  have f2 : frame vals 2 = (numI : ℤ) := by rw [fA 2 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have g2 : vals[2]?.getD 0 = (numI : ℤ) := by simpa [frame] using f2
  have f3 : frame vals 3 = (numJ : ℤ) := by rw [fA 3 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have g3 : vals[3]?.getD 0 = (numJ : ℤ) := by simpa [frame] using f3
  have f4 : frame vals 4 = ((2 ^ w : ℕ) : ℤ) := by rw [fA 4 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have g4 : vals[4]?.getD 0 = ((2 ^ w : ℕ) : ℤ) := by simpa [frame] using f4
  have f5 : frame vals 5 = (csr.T_TAB : ℤ) := by rw [fA 5 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have g5 : vals[5]?.getD 0 = (csr.T_TAB : ℤ) := by simpa [frame] using f5
  have f6 : frame vals 6 = (csr.E_OFF : ℤ) := by rw [fA 6 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have g6 : vals[6]?.getD 0 = (csr.E_OFF : ℤ) := by simpa [frame] using f6
  have f7 : frame vals 7 = (csr.E_I : ℤ) := by rw [fA 7 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have g7 : vals[7]?.getD 0 = (csr.E_I : ℤ) := by simpa [frame] using f7
  have f8 : frame vals 8 = (csr.E_D : ℤ) := by rw [fA 8 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have g8 : vals[8]?.getD 0 = (csr.E_D : ℤ) := by simpa [frame] using f8
  have f9 : frame vals 9 = (csr.L_OFF : ℤ) := by rw [fA 9 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have g9 : vals[9]?.getD 0 = (csr.L_OFF : ℤ) := by simpa [frame] using f9
  have f10 : frame vals 10 = (csr.L_VAL : ℤ) := by rw [fA 10 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have g10 : vals[10]?.getD 0 = (csr.L_VAL : ℤ) := by simpa [frame] using f10
  have f11 : frame vals 11 = (nP : ℤ) := by rw [fA 11 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have g11 : vals[11]?.getD 0 = (nP : ℤ) := by simpa [frame] using f11
  have f12 : frame vals 12 = (POOL : ℤ) := by rw [fA 12 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have g12 : vals[12]?.getD 0 = (POOL : ℤ) := by simpa [frame] using f12
  have f13 : frame vals 13 = (SLOTS : ℤ) := by rw [fA 13 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have g13 : vals[13]?.getD 0 = (SLOTS : ℤ) := by simpa [frame] using f13
  have hPBv2 : vals[17 + m]?.getD 0 = (PB : ℤ) := by simpa [frame] using hPBv
  have ghFR : vals[14]?.getD 0 = (FR : ℤ) := by simpa [frame] using hFR'
  have ghPH : vals[15]?.getD 0 = (PH : ℤ) := by simpa [frame] using hPH
  have ghTU : vals[16]?.getD 0 = (TUP : ℤ) := by simpa [frame] using hTU
  light_head
  refine Ends.callToThen hin ?_ ?_ ?_ ?_
  · rintro r μ' hpost; light_skip; exact hpost
  · light_side [hPBv, hPBv2, hFR', hPH, hTU, ghFR, ghPH, ghTU, f0, g0, f1, g1, f2, g2, f3, g3, f4, g4, f5, g5, f6, g6, f7, g7, f8, g8, f9, g9, f10, g10, f11, g11, f12, g12, f13, g13]
  · omega
  · light_time [hPBv, hPBv2, hFR', hPH, hTU, ghFR, ghPH, ghTU, f0, g0, f1, g1, f2, g2, f3, g3, f4, g4, f5, g5, f6, g6, f7, g7, f8, g8, f9, g9, f10, g10, f11, g11, f12, g12, f13, g13]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2lvkpa`. The assembly of `sr2lvkp_ram` (ModSr2LayVisKindProjRamAsm) builds one
`Sr2lkrwParts S L (sr2lvkpMenu L W) η (sr2lvkpFam S L W η)` per `0 < η ≤ σ²/16` from
* the param procedure and `dims` (ModSr2LayVisKindProjRamProg: program `sr2lvkprmP … Cs`,
  `iPar = |Pl| + 3`, `iDm = |Pl| + 4`, block `sr2lvkpRamPar S L W η`, `np = sr2lvkprpNp L.nb`);
* four **packages** `Sr2lvkpaPkg` (below), for `pe`, `wFrame`, `wEdges` and `wTups`.

**A package** is relocatable code: `code η base` is a list of procedures meant to sit at indices
`base, base + 1, …` of the program (entry at `base`; calls inside it use indices relative to
`base`, so the code carries its own copies of helpers). Its `meets` gives the field contract of
`Sr2lkrwParts` for **any** program that holds the code at `base`, for every output bound
`c (Σ ps + 1)^d` with `c ≥ c0 η`, `d ≥ d0 η`, at the param block `sr2lvkpRamPar S L W η`
(`np = sr2lvkprpNp L.nb`), with the package's own consumer need `need η` (it is summed with the
other packages' needs; `Need.Ok` of the sum gives `Ok` of each summand) and time `T η`.

The contracts `Sr2lvkpaPeF/FrF/EdF/TuF` are literally the `pe`/`wFrame`/`wEdges`/`wTups` fields of
`Sr2lkrwParts` at the projected family (including the ignored `N0 ≤ N` binder).

**Costs.** `Sr2lvkpaCost` (wFrame, wEdges, wTups): `T η N es ≤ N^{F − d + kη η}` polylog,
`kη = sr2lvkpKη L W`, for `0 < η ≤ σ²/16`. `Sr2lvkpaPeCost` (pe): `nd · rad · (T η N es + 1) + 1 ≤
N^{F − d + kη η}` polylog (the per-call overheads `Tpar + O(d + m)` are polylog and are absorbed by
the assembly).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The projected family at `η`. -/
noncomputable abbrev sr2lvkpaFam (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (η : ℚ) : Sr2lcFamMap :=
  sr2lvkpFam S L W η

/-- **The `pe` contract** (the `pe` field of `Sr2lkrwParts` at the projected family). -/
def Sr2lvkpaPe (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (P : Program) (iPe : ℕ) (np : ℕ) (c d : ℕ) (parOf : ℕ → List ℕ → List ℤ)
    (needC : List ℕ → Need) (Tpe : ℕ → List ℕ → ℕ) (N0 : ℕ) : Prop :=
  ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (POOL SLOTS FR BASE : ℕ) (pre : List ℕ),
    N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
    pre.length ≤ (sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).nd →
    (∀ x ∈ pre, x < (sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).rad) →
    Sr2lcDigitsAt μ FR pre → FR + (sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ BASE →
    Seg μ (BASE + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) (parOf N es) →
    (needC (sr2lkrwPs N numR numI numJ w)).Ok lim
      (BASE + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + np) dp →
    Meets lim (P ++ R) iPe dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(pre.length : ℤ), (FR : ℤ), (BASE : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++
          [((BASE + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ)]) μ
      (Tpe N es)
      (fun res μ' => res = ((sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).pe pre : ℤ) ∧
        ∀ a < BASE, μ' a = μ a)

/-- **The `wFrame` contract** (the `wFrame` field of `Sr2lkrwParts` at the projected family). -/
def Sr2lvkpaWFrame (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (P : Program) (iFr : ℕ) (np : ℕ) (c d : ℕ) (parOf : ℕ → List ℕ → List ℤ)
    (needC : List ℕ → Need) (Tfr : ℕ → List ℕ → ℕ) (N0 : ℕ) : Prop :=
  ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (POOL SLOTS FR OUT : ℕ)
    (φ : Fin (sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).rad),
    N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUT →
    (sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤
      (sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).peB →
    Sr2lcDigitsAt μ FR (sr2lcDigits φ) →
    FR + (sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ OUT →
    Seg μ (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) (parOf N es) →
    (needC (sr2lkrwPs N numR numI numJ w)).Ok lim
      (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + np) dp →
    Meets lim (P ++ R) iFr dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUT : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++
          [((OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ)]) μ
      (Tfr N es)
      (fun res μ' => ∃ END : ℕ, res = (END : ℤ) ∧ OUT ≤ END ∧
        END ≤ OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) ∧
        Sr2lcFrameLoc μ' OUT END (sr2lvkpMenu L W)
          ((sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).frame φ) ∧
        ∀ a < OUT, μ' a = μ a)

/-- **The `wEdges` contract** (the `wEdges` field of `Sr2lkrwParts` at the projected family). -/
def Sr2lvkpaWEdges (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (P : Program) (iEd : ℕ) (np : ℕ) (c d : ℕ) (parOf : ℕ → List ℕ → List ℤ)
    (needC : List ℕ → Need) (Ted : ℕ → List ℕ → ℕ) (N0 : ℕ) : Prop :=
  ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (POOL SLOTS FR OUTC EDG : ℕ)
    (φ : Fin (sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).rad),
    N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUTC →
    (sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤
      (sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).peB →
    Sr2lcDigitsAt μ FR (sr2lcDigits φ) →
    FR + (sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ OUTC → OUTC < EDG →
    Seg μ (EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) (parOf N es) →
    (needC (sr2lkrwPs N numR numI numJ w)).Ok lim
      (EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + np) dp →
    Meets lim (P ++ R) iEd dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++
          [((EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ)]) μ
      (Ted N es)
      (fun res μ' => ∃ CLS END : ℕ, res = (END : ℤ) ∧ μ' OUTC = (CLS : ℤ) ∧ EDG ≤ CLS ∧
        CLS ≤ END ∧ END ≤ EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) ∧
        Sr2lcEdgesLoc μ' EDG CLS L.nb END inst
          ((sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
          ((sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).frame φ)
          ((sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).etup φ)
          (((sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0).map
            fun c => (c.pop, c.sig)) ∧
        (∀ a < EDG, a ≠ OUTC → μ' a = μ a))

/-- **The `wTups` contract** (the `wTups` field of `Sr2lkrwParts` at the projected family). -/
def Sr2lvkpaWTups (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (P : Program) (iTu : ℕ) (np : ℕ) (c d : ℕ) (parOf : ℕ → List ℕ → List ℤ)
    (needC : List ℕ → Need) (Ttu : ℕ → List ℕ → ℕ) (N0 : ℕ) : Prop :=
  ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (POOL SLOTS FR PH TUP : ℕ)
    (φ : Fin (sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).rad)
    (ξ : ℕ → ZMod (2 ^ w)),
    N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS TUP →
    (sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤
      (sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).peB →
    Sr2lcDigitsAt μ FR (sr2lcDigits φ) →
    FR + (sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ TUP →
    Sr2lcPhasesAt μ PH ((sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).frame φ).nCls ξ →
    PH + ((sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).frame φ).nCls ≤ TUP →
    Seg μ (TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) (parOf N es) →
    (needC (sr2lkrwPs N numR numI numJ w)).Ok lim
      (TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + np) dp →
    Meets lim (P ++ R) iTu dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (PH : ℤ), (TUP : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++
          [((TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ)]) μ
      (Ttu N es)
      (fun res μ' => ∃ TEND : ℕ, res = (TEND : ℤ) ∧ TUP ≤ TEND ∧
        TEND ≤ TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) ∧
        Sr2TupMemLoc μ' TUP TEND
          ((sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).tups φ ξ) ∧
        ∀ a < TUP, μ' a = μ a)

/-- The shape of a field contract: `(η, P, index, np, c, d, parOf, needC, T, N0)`. -/
abbrev Sr2lvkpaField :=
  ℚ → Program → ℕ → ℕ → ℕ → ℕ → (ℕ → List ℕ → List ℤ) → (List ℕ → Need) → (ℕ → List ℕ → ℕ) →
    ℕ → Prop

/-- The cost budget `N^{F − d + kη η}` of a consumer time (wFrame, wEdges, wTups). -/
def Sr2lvkpaCost (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (T : ℚ → ℕ → List ℕ → ℕ) : Prop :=
  ∀ η : ℚ, 0 < η → η ≤ sr2LSlack ^ 2 / 16 → ∃ (N0 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧
    ∀ (N : ℕ) (es : List ℕ), N0 ≤ N → S.dom (es.map (srExchRate N)) →
      ((T η N es : ℕ) : ℝ) ≤ sr2lcPow C K N (sr2fsF (S.st (es.map (srExchRate N))) -
        S.d (es.map (srExchRate N)) + sr2lvkpKη L W * η)

/-- The cost budget of the pe time: `nd · rad · (T + 1) + 1 ≤ N^{F − d + kη η}` (polylog; the
`+ 1` lets the assembly absorb the polylog per-call overheads even when `nd · rad = 0`). -/
def Sr2lvkpaPeCost (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (T : ℚ → ℕ → List ℕ → ℕ) : Prop :=
  ∀ η : ℚ, 0 < η → η ≤ sr2LSlack ^ 2 / 16 → ∃ (N0 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧
    ∀ (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
      (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w), N0 ≤ N → S.dom (es.map (srExchRate N)) →
      (((sr2lvkpaFam S L W η N es inst π rd).nd * (sr2lvkpaFam S L W η N es inst π rd).rad *
          (T η N es + 1) + 1 : ℕ) : ℝ) ≤
        sr2lcPow C K N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
          sr2lvkpKη L W * η)

/-- **A package** for the field contract `F` with cost predicate `Cst`. -/
structure Sr2lvkpaPkg (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (F : Sr2lvkpaField) (Cst : (ℚ → ℕ → List ℕ → ℕ) → Prop) where
  code : ℚ → ℕ → List Stmt
  c0 : ℚ → ℕ
  d0 : ℚ → ℕ
  T : ℚ → ℕ → List ℕ → ℕ
  need : ℚ → List ℕ → Need
  hneed : ∀ η : ℚ, 0 < η → PolyNeedN (need η)
  cost : Cst T
  /-- Size threshold at `η` (the contract is claimed for `N0 η ≤ N`). -/
  N0 : ℚ → ℕ
  meets : ∀ (η : ℚ) (P : Program) (base : ℕ), 0 < η → η ≤ sr2LSlack ^ 2 / 16 →
    (∀ j < (code η base).length, P[base + j]? = (code η base)[j]?) →
    ∀ c d : ℕ, c0 η ≤ c → d0 η ≤ d →
      F η P base (sr2lvkprpNp L.nb) c d (sr2lvkpRamPar S L W η) (need η) (T η) (N0 η)

/-- The four field contracts at `(S, L, W)`. -/
abbrev sr2lvkpaPeF (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) :
    Sr2lvkpaField :=
  fun η P i np c d parOf needC T N0 => Sr2lvkpaPe S L W η P i np c d parOf needC T N0

abbrev sr2lvkpaFrF (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) :
    Sr2lvkpaField :=
  fun η P i np c d parOf needC T N0 => Sr2lvkpaWFrame S L W η P i np c d parOf needC T N0

abbrev sr2lvkpaEdF (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) :
    Sr2lvkpaField :=
  fun η P i np c d parOf needC T N0 => Sr2lvkpaWEdges S L W η P i np c d parOf needC T N0

abbrev sr2lvkpaTuF (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) :
    Sr2lvkpaField :=
  fun η P i np c d parOf needC T N0 => Sr2lvkpaWTups S L W η P i np c d parOf needC T N0

section Stubs

variable (S : Sr2NodeSpec) (L : Sr2LaySpec)

set_option linter.unusedVariables false in
def sr2lvkpa_pe.stmt (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) {m : ℕ}
    (har : Sr2Arity S m) (hF : Sr2StepFBound S) (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S)
    (W : Fin L.nb → Sr2VisWord)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
    (hproj : ∃ j, (W j).proj ≠ none) (_ :
    Nonempty (Sr2lvkpaPkg S L W (sr2lvkpaPeF S L W) (Sr2lvkpaPeCost S L W))) :
    Prop := True

set_option linter.unusedVariables false in
def sr2lvkpa_fr.stmt (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) {m : ℕ}
    (har : Sr2Arity S m) (hF : Sr2StepFBound S) (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S)
    (W : Fin L.nb → Sr2VisWord)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
    (hproj : ∃ j, (W j).proj ≠ none) (_ :
    Nonempty (Sr2lvkpaPkg S L W (sr2lvkpaFrF S L W) (Sr2lvkpaCost S L W))) :
    Prop := True

set_option linter.unusedVariables false in
def sr2lvkpa_ed.stmt (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) {m : ℕ}
    (har : Sr2Arity S m) (hF : Sr2StepFBound S) (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S)
    (W : Fin L.nb → Sr2VisWord)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
    (hproj : ∃ j, (W j).proj ≠ none) (_ :
    Nonempty (Sr2lvkpaPkg S L W (sr2lvkpaEdF S L W) (Sr2lvkpaCost S L W))) :
    Prop := True

set_option linter.unusedVariables false in
def sr2lvkpa_tu.stmt (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) {m : ℕ}
    (har : Sr2Arity S m) (hF : Sr2StepFBound S) (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S)
    (W : Fin L.nb → Sr2VisWord)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
    (hproj : ∃ j, (W j).proj ≠ none) (_ :
    Nonempty (Sr2lvkpaPkg S L W (sr2lvkpaTuF S L W) (Sr2lvkpaCost S L W))) :
    Prop := True

set_option linter.unusedVariables false in
def sr2lvkpa_tpar.stmt (hL : Sr2LaySpecOK S L) {m : ℕ} (har : Sr2Arity S m) (hbd : Sr2DomBd S)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) (CL KL c : ℕ) (_ :
    ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ (N : ℕ) (es : List ℕ), 1 ≤ N →
      S.dom (es.map (srExchRate N)) →
      ((sr2lvkprqT L W η m CL KL N es + c : ℕ) : ℝ) ≤ sr2lcPow C K N 0) :
    Prop := True

end Stubs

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
# Projected visible kind RAM: wTups bridges (`ModSr2LayVisKindProjRamTuB`)

Prefix `sr2lvkptu`. Facts the wTups package needs to call the tuple adapter on the memory after
the G procedure:
* `sr2lvkptuCsr`: a list CSR stays a CSR (same addresses and data) in a memory that agrees on its
  input regions (`sr2stIn`); `sr2lvkptu_room`: so does `Sr2Room`;
* `sr2lvkptu_tups`: the projected family's tuple system in the adapter's form.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}

/-- **A CSR in a memory that agrees on its input regions.** -/
def sr2lvkptuCsr (csr : SrListCsr inst μ) {μ' : ℕ → ℤ}
    (hag : ∀ a, sr2stIn csr a → μ' a = μ a) : SrListCsr inst μ' where
  T_TAB := csr.T_TAB
  E_OFF := csr.E_OFF
  E_I := csr.E_I
  E_D := csr.E_D
  L_OFF := csr.L_OFF
  L_VAL := csr.L_VAL
  eOff := csr.eOff
  eI := csr.eI
  eD := csr.eD
  lOff := csr.lOff
  hT := fun i j => by
    have hij : i.val * numJ + j.val < numI * numJ := by
      have := Nat.mul_le_mul_right numJ i.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega
    rw [hag _ (Or.inl ⟨by omega, by omega⟩)]; exact csr.hT i j
  heOff_zero := csr.heOff_zero
  heOff_mono := csr.heOff_mono
  heOff_mem := fun v hv =>
    (hag _ (Or.inr (Or.inl ⟨by omega, by omega⟩))).trans (csr.heOff_mem v hv)
  he_mem := fun p hp =>
    ⟨(hag _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))).trans (csr.he_mem p hp).1,
      (hag _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))).trans
        (csr.he_mem p hp).2⟩
  he_sound := csr.he_sound
  he_nodup := csr.he_nodup
  he_complete := csr.he_complete
  hlOff_zero := csr.hlOff_zero
  hlOff_mono := csr.hlOff_mono
  hlOff_mem := fun idx hidx =>
    (hag _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))).trans
      (csr.hlOff_mem idx hidx)
  hl_len := csr.hl_len
  hl_sorted := fun v j p₁ p₂ h1 h2 h3 => by
    have hvj : v.val * numJ + j.val + 1 ≤ numR * numJ := by
      have := Nat.mul_le_mul_right numJ v.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega
    have ht := csr.lOff_mono_le hvj le_rfl
    rw [hag _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))),
      hag _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))]
    exact csr.hl_sorted v j p₁ p₂ h1 h2 h3
  hl_mem_iff := fun v j l => by
    rw [csr.hl_mem_iff v j l]
    have hvj : v.val * numJ + j.val + 1 ≤ numR * numJ := by
      have := Nat.mul_le_mul_right numJ v.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega
    have ht := csr.lOff_mono_le hvj le_rfl
    constructor <;> rintro ⟨p, h1, h2, h3⟩ <;> refine ⟨p, h1, h2, ?_⟩
    · rwa [hag _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))]
    · rwa [hag _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))] at h3




@[simp] theorem sr2lvkptu_csr_L_OFF (csr : SrListCsr inst μ) {μ' : ℕ → ℤ}
    (hag : ∀ a, sr2stIn csr a → μ' a = μ a) : (sr2lvkptuCsr csr hag).L_OFF = csr.L_OFF := rfl



/-- **The projected tuple system in the adapter's form** (the dense labelling `sr2lvlLab` of the
full geometry `sr2lvkpaeG`, pair values `sr2lvkpaeS`). -/
theorem sr2lvkptu_tups (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (N : ℕ) (es : List ℕ) {nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (rd : Sr2lcRd numI w)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    (ξ : ℕ → ZMod (2 ^ w)) :
    (sr2lvkpaFam S L W η N es inst π rd).tups φ ξ =
      if h : 0 < numR ∧ 0 < numJ then
        sr2lvtTups inst π (sr2lvkpFrameOf L W η N es π φ) rd ξ
          (sr2lvlLab (sr2lvkpaeG L W η N es φ) (sr2lvkpaeS L W η N es φ) π ⟨0, h.1⟩ ⟨0, h.2⟩)
      else [] := rfl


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
# Projected visible kind RAM: wTups glue arithmetic (`ModSr2LayVisKindProjRamTuG`)

Prefix `sr2lvkptu`. Facts for calling the tuple adapter at the projected geometry
`g = sr2lvkpaeG L W η N es φ` with the edge width `Wb = sr2lvkptuWb L W η N es numR numJ nP`:
* `sr2lvkptu_wb`: `nK + NF + NO ≤ Wb`, `numR + numJ + nP + 1 < 2^Wb`;
* `sr2lvkptu_tabs`: the table addresses at `PG + 5 … PG + 9` and their extents inside
  `[PG, PG + len)` (the `h5 … h9`, `h11`, `hTB` premises of the edge writer).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- **The width bounds.** -/
theorem sr2lvkptu_wb (numR numJ nP : ℕ)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2) :
    (sr2lvkpaeG L W η N es φ).nK + (sr2lvkpaeG L W η N es φ).NF +
        (sr2lvkpaeG L W η N es φ).NO + 1 ≤ sr2lvkptuWb L W η N es numR numJ nP ∧
      numR + numJ + nP + 1 < 2 ^ sr2lvkptuWb L W η N es numR numJ nP := by
  obtain ⟨hgNO, hgK, hgF⟩ := sr2lvkpae_gNO L W η N es φ
  have h1 : numR + numJ + nP + 1 < 2 ^ (Nat.log2 (numR + numJ + nP + 1) + 1) :=
    Nat.lt_log2_self
  have h2 : 2 ^ (Nat.log2 (numR + numJ + nP + 1) + 1) ≤ 2 ^ sr2lvkptuWb L W η N es numR numJ nP :=
    Nat.pow_le_pow_right (by norm_num) (by unfold sr2lvkptuWb; omega)
  refine ⟨?_, by omega⟩
  rw [hgNO, hgK, hgF]; unfold sr2lvkptuWb; omega

/-- **The table addresses** of the stored geometry. -/
theorem sr2lvkptu_tabs {μ : ℕ → ℤ} {PG : ℕ}
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    (hT : Sr2lvkpgpTabs μ PG (2 ^ (sr2lvkpGd L W N es).nK) (sr2lvkpGd L W N es).NF
      (sr2lvkpgiNO L W η N es) (sr2lvkpgiW L W η N es)) :
    μ (PG + 5) = ((PG + 11 : ℕ) : ℤ) ∧
      μ (PG + 6) = ((PG + 11 + 2 ^ (sr2lvkpGd L W N es).nK * (sr2lvkpGd L W N es).NF : ℕ) : ℤ) ∧
      μ (PG + 7) = ((PG + 11 + 2 ^ (sr2lvkpGd L W N es).nK * (sr2lvkpGd L W N es).NF +
        2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpgiNO L W η N es : ℕ) : ℤ) ∧
      μ (PG + 8) = ((PG + 11 + 2 ^ (sr2lvkpGd L W N es).nK * (sr2lvkpGd L W N es).NF +
        2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpgiNO L W η N es +
        2 ^ (sr2lvkpGd L W N es).nK * (sr2lvkpGd L W N es).NF : ℕ) : ℤ) ∧
      μ (PG + 9) = ((PG + 11 + sr2lvkdtlTT (2 ^ (sr2lvkpGd L W N es).nK)
        (sr2lvkpGd L W N es).NF (sr2lvkpgiNO L W η N es) + sr2lvkpgiW L W η N es : ℕ) : ℤ) ∧
      PG + 11 ≤ PG + sr2lvkpgiLen L W η N es ∧
      (PG + 11 + 2 ^ (sr2lvkpaeG L W η N es φ).nK * (sr2lvkpaeG L W η N es φ).NF ≤
          PG + sr2lvkpgiLen L W η N es ∧
        PG + 11 + 2 ^ (sr2lvkpGd L W N es).nK * (sr2lvkpGd L W N es).NF +
            2 ^ (sr2lvkpaeG L W η N es φ).nK * (sr2lvkpaeG L W η N es φ).NO ≤
          PG + sr2lvkpgiLen L W η N es ∧
        PG + 11 + 2 ^ (sr2lvkpGd L W N es).nK * (sr2lvkpGd L W N es).NF +
            2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpgiNO L W η N es +
            2 ^ (sr2lvkpaeG L W η N es φ).nK * (sr2lvkpaeG L W η N es φ).NF ≤
          PG + sr2lvkpgiLen L W η N es ∧
        PG + 11 + 2 ^ (sr2lvkpGd L W N es).nK * (sr2lvkpGd L W N es).NF +
            2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpgiNO L W η N es +
            2 ^ (sr2lvkpGd L W N es).nK * (sr2lvkpGd L W N es).NF +
            2 ^ (sr2lvkpaeG L W η N es φ).nK * (sr2lvkpaeG L W η N es φ).NO ≤
          PG + sr2lvkpgiLen L W η N es ∧
        PG + 11 + sr2lvkdtlTT (2 ^ (sr2lvkpGd L W N es).nK) (sr2lvkpGd L W N es).NF
            (sr2lvkpgiNO L W η N es) + sr2lvkpgiW L W η N es +
            2 ^ (sr2lvkpaeG L W η N es φ).nK * 2 ^ (sr2lvkpaeG L W η N es φ).nK * L.nb ≤
          PG + sr2lvkpgiLen L W η N es) := by
  obtain ⟨t5, t6, t7, t8, t9⟩ := hT
  obtain ⟨hgNO, hgK, hgF⟩ := sr2lvkpae_gNO L W η N es φ
  have hLen : sr2lvkpgiLen L W η N es = 11 + sr2lvkdtlTT (2 ^ (sr2lvkpGd L W N es).nK)
      (sr2lvkpGd L W N es).NF (sr2lvkpgiNO L W η N es) + sr2lvkpgiW L W η N es +
      2 ^ (sr2lvkpGd L W N es).nK * 2 ^ (sr2lvkpGd L W N es).nK * L.nb +
      (sr2lvkpruList L W).length + sr2lvkpraLen L.nb +
      ((sr2lvkpGd L W N es).Bt + 1) * ((sr2lvkpGd L W N es).Bt + 1) +
      sr2lvkpgiW L W η N es := rfl
  have hTT : sr2lvkdtlTT (2 ^ (sr2lvkpGd L W N es).nK) (sr2lvkpGd L W N es).NF
      (sr2lvkpgiNO L W η N es) = 2 * (2 ^ (sr2lvkpGd L W N es).nK * (sr2lvkpGd L W N es).NF) +
        2 * (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpgiNO L W η N es) := rfl
  refine ⟨t5, t6, t7, t8, t9, by rw [hLen]; omega, ?_⟩
  rw [hgK, hgF, hgNO, hLen, hTT]
  omega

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
# Shared-rows 2.8532298: the point data of the projected frame (`ModSr2LayVisKindProjPts`)

Step 3 (second half) of `sr2lvkp_math` (prefix `sr2lvkpp`): `Sr2lakPtsOK` for the point data
`Sr2lvkpfDat.pts` of `sr2lvkpDat`, and the soundness of the projected sparse frame
(`sr2lvkpp_frame_ok`, from `sr2lakf_ok`).

* `sr2lvkpp_src`: the bits of a point's cell word at its own cell table are the pool's cell
  sources (rank lemma `sr2lvkpi_rank`), so
* `inc`: the donor's own cell word is a name of its key (string = the tag word's cell digit);
* `dec`: outer bin, middle prefix and keys determine the donor: tag from the low bits and the
  chunks (`sr2lvkpChunkBits ≤ nK`), omitted sources from the dense sources and the cells, then
  `pool_eq` and the slot.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Pts

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- **Cell sources**: a point's cell word, read at its tag's cell table, is the pool's cell
sources. -/
theorem sr2lvkpp_src (word : ℕ → ℕ) {s g c : ℕ}
    (hq : Sr2lvkpcIs (sr2lvkpT L W η N es) L.nb (sr2lvkpIsP L W) (sr2lvkpKk L W η N es) (s, g, c))
    (v a : ℕ) :
    sr2lvkpfSrcOf ((sr2lvkpCellsOf L W η N es).cellSet ((sr2lvkpPar L W η N es word).tag a)
        (word ((sr2lvkpPar L W η N es word).tag a)) s g c)
      ((sr2lvkpDat L W η N es word).yN v a s g c) =
      a / 2 ^ ((sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).FF +
        (sr2lvkpCellsOf L W η N es).ro s g c) % 2 ^ sr2lvkpFc L W g := by
  set C := sr2lvkpCellsOf L W η N es
  set par := sr2lvkpPar L W η N es word
  set l := par.tag a
  set T := C.cellSet l (word l) s g c with hT
  obtain ⟨hTs0, hTc0⟩ := sr2lvkpi_cellSet L W η N es l (word l) s g c
  have hTs : T ⊆ range (C.Lc g) := hTs0
  have hTc : T.card = sr2lvkpFc L W g := hTc0
  have hP : sr2lvkpIsP L W g = true := hq.2.2.1
  apply Nat.eq_of_testBit_eq
  intro r
  unfold sr2lvkpfSrcOf sr2lvgPack
  rw [sr2lvg_enc_testBit, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, hTc]
  by_cases hr : r < sr2lvkpFc L W g
  · simp only [hr, decide_true, Bool.true_and]
    obtain ⟨hu, hrk⟩ := sr2lvg_unrank_mem (S := T) (r := r) (by rw [hTc]; exact hr)
    set u := sr2lvgUnrank T r
    have huL : u < C.Lc g := mem_range.1 (hTs hu)
    have hy : ((sr2lvkpDat L W η N es word).yN v a s g c).testBit u =
        par.ow l v a ((sr2lvkpGd L W N es).NO + C.oc s g c + u) := by
      have hPd : (sr2lvkpDat L W η N es word).C.isP g = true := hP
      have huL' : u < (sr2lvkpDat L W η N es word).C.Lc g := huL
      unfold Sr2lvkpfDat.yN
      rw [if_pos hPd, sr2lvg_enc_testBit, decide_eq_true huL', Bool.true_and]
      rfl
    rw [hy]
    have hmem : (sr2lvkpGd L W N es).NO + C.oc s g c + u ∈ par.SO l := by
      show _ ∈ (sr2lvkpGd L W N es).SO (word l) ∪ _
      refine mem_union_right _ ?_
      rw [sr2lvkpi_projSO]
      refine (sr2lvkpc_U_mem (fun q _ => (sr2lvkpi_cellSet L W η N es l (word l) _ _ _).1)).2
        ⟨(s, g, c), hq, u, hu, ?_⟩
      rw [sr2lvkpi_oc]; ring
    have hrank := sr2lvkpi_rank L W η N es word l hq hu
    unfold Sr2lvgPar.ow
    rw [if_pos hmem, hrank, hrk]
    unfold Sr2lvgPar.sbit
    congr 1
    show (sr2lvkpGd L W N es).nK + ((sr2lvkpGd L W N es).FF + (C.ro s g c + r)) = _
    omega
  · simp [hr]

/-- The record of a projected group has the cell names as its incidence lists. -/
theorem sr2lvkpp_names {g : ℕ} (hP : sr2lvkpIsP L W g = true) {key y : ℕ}
    (hk : key < sr2lvkpfNKey (sr2lvkpCellsOf L W η N es) g)
    (hy : y < 2 ^ (sr2lvkpCellsOf L W η N es).LA g * 2 ^ (sr2lvkpCellsOf L W η N es).LB g)
    (hn : sr2lvkpfIsName (sr2lvkpCellsOf L W η N es) g key y = true) :
    y ∈ (sr2lvkpfRec (sr2lvkpCellsOf L W η N es) g).names key := by
  have hR : (sr2lvkpfRec (sr2lvkpCellsOf L W η N es) g).names key =
      (sr2lvkpfAdj (sr2lvkpCellsOf L W η N es) g).getD key [] := by
    simp [sr2lvkpfRec, sr2lvkpCellsOf, hP, sr2ifOfPerm, Sr2IncRec.names]
  rw [hR, ((sr2lvkpl_adj _ g).2 ⟨key, hk⟩ y)]
  refine ⟨⟨y, hy⟩, ?_, rfl⟩
  simp only [sr2lvkpfNames, mem_filter, mem_univ, true_and]
  exact hn

/-- **`Sr2lakPtsOK`** for the projected point data. -/
theorem sr2lvkpp_ptsOK {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (word : ℕ → ℕ)
    (hdec : ∀ j j' : Fin numJ, π j = π j' → j.val / nP = j'.val / nP → j = j')
    (hchunk : sr2lvkpChunkBits L W η N es ≤ (sr2lvkpGd L W N es).nK) :
    Sr2lakPtsOK inst π (sr2lvkpEnt L W η N es) (sr2lvkpT L W η N es)
      (sr2lvkpfLoc (sr2lvkpCellsOf L W η N es) (sr2lvkpKk L W η N es) (sr2lvkpAbu L W))
      ((sr2lvkpDat L W η N es word).pts numR numJ nP π) := by
  set d := sr2lvkpDat L W η N es word with hd
  set C := sr2lvkpCellsOf L W η N es with hC
  have hlen := sr2lvkpl_us_len L W η N es
  constructor
  · intro v j _ s hs g hg c hc
    rw [hlen] at hg
    show d.yN v.val (π j).val s g c < _ ∧ d.keyN (π j).val s g c < _ ∧ _
    cases hP : sr2lvkpIsP L W g
    · have h0 := sr2lvkpm_yN_dense d (g := g) hP v.val (π j).val s c
      have hR : (sr2lvkpfLoc C (sr2lvkpKk L W η N es) (sr2lvkpAbu L W)).R g = sr2lvkpfTriv :=
        sr2lvkpm_rec_dense C hP
      have e1 : (d.pts numR numJ nP π).y (v, π j) s g c = 0 := h0.1
      have e2 : (d.pts numR numJ nP π).key v j s g c = 0 := h0.2
      rw [h0.1, h0.2, hR, e1, e2]
      refine ⟨by simp [sr2lvkpfTriv], by simp [sr2lvkpfTriv], ?_⟩
      simp [sr2lvkpfTriv, Sr2IncRec.names]
    · have hq : Sr2lvkpcIs (sr2lvkpT L W η N es) L.nb (sr2lvkpIsP L W) (sr2lvkpKk L W η N es)
          (s, g, c) := ⟨hs, hg, hP, hc⟩
      obtain ⟨rA, rB, -, rK⟩ := sr2lvkpl_rec_P C (g := g) hP
      have hR : (sr2lvkpfLoc C (sr2lvkpKk L W η N es) (sr2lvkpAbu L W)).R g = sr2lvkpfRec C g :=
        rfl
      rw [hR, rA, rB, rK]
      have hy : d.yN v.val (π j).val s g c < 2 ^ C.LA g * 2 ^ C.LB g := by
        rw [← pow_add]; exact d.yN_lt _ _ _ _ _
      have hk := sr2lvkpm_key_lt d (g := g) hP (π j).val s c
      refine ⟨hy, hk, sr2lvkpp_names L W η N es hP hk hy ?_⟩
      have k1 : d.keyN (π j).val s g c / 2 ^ C.fc g = C.chunk (d.par.tag (π j).val) s g c :=
        (sr2lvkpm_key_split d (g := g) hP (π j).val s c).1
      have k2 : d.keyN (π j).val s g c % 2 ^ C.fc g = (π j).val / 2 ^ ((sr2lvkpGd L W N es).nK +
          (sr2lvkpGd L W N es).FF + C.ro s g c) % 2 ^ sr2lvkpFc L W g :=
        (sr2lvkpm_key_split d (g := g) hP (π j).val s c).2
      unfold sr2lvkpfIsName
      refine List.any_eq_true.2 ⟨C.str (word (d.par.tag (π j).val)) s g c,
        List.mem_range.2 (Nat.mod_lt _ (by positivity)), beq_iff_eq.2 ?_⟩
      show sr2lvkpfSrcOf (C.tab g (d.keyN (π j).val s g c / 2 ^ C.fc g)
        (C.str (word (d.par.tag (π j).val)) s g c)) (d.yN v.val (π j).val s g c) =
          d.keyN (π j).val s g c % 2 ^ C.fc g
      rw [k1, k2]
      exact sr2lvkpp_src L W η N es word hq v.val (π j).val
  · intro v₁ v₂ j₁ j₂ _ _ ho hm hk
    set a₁ := (π j₁).val
    set a₂ := (π j₂).val
    have hOK := sr2lvkpi_par_ok L W η N es word
    -- outer bin
    have ho' : d.outerN nP v₁.val a₁ = d.outerN nP v₂.val a₂ := ho
    obtain ⟨hb, -⟩ := (d.outerN_iff nP _ _ _ _ (π j₁).2 (π j₂).2).1 ho'
    -- middle prefix
    have hm' : d.mpreN (sr2lvgSL numJ nP) (j₁.val / nP) a₁ =
        d.mpreN (sr2lvgSL numJ nP) (j₂.val / nP) a₂ := hm
    unfold Sr2lvkpfDat.mpreN at hm'
    obtain ⟨hsl, hm2⟩ := (sr2lvkpk_split (sr2lvg_slot_lt j₁) (sr2lvg_slot_lt j₂)).1 hm'
    obtain ⟨hdS, hlow⟩ := (sr2lvkpk_split (Nat.mod_lt _ (by positivity))
      (Nat.mod_lt _ (by positivity))).1 hm2
    -- keys
    have hkey : ∀ q, Sr2lvkpcIs (sr2lvkpT L W η N es) L.nb (sr2lvkpIsP L W)
        (sr2lvkpKk L W η N es) q →
        C.chunk (d.par.tag a₁) q.1 q.2.1 q.2.2 = C.chunk (d.par.tag a₂) q.1 q.2.1 q.2.2 ∧
        a₁ / 2 ^ (d.par.nK + d.par.FF + C.ro q.1 q.2.1 q.2.2) % 2 ^ C.fc q.2.1 =
          a₂ / 2 ^ (d.par.nK + d.par.FF + C.ro q.1 q.2.1 q.2.2) % 2 ^ C.fc q.2.1 := by
      rintro ⟨s, g, c⟩ ⟨hs, hg, hP, hc⟩
      have e : d.keyN a₁ s g c = d.keyN a₂ s g c := hk s hs g (by rw [hlen]; exact hg) c hc
      have k1 : d.keyN a₁ s g c / 2 ^ C.fc g = C.chunk (d.par.tag a₁) s g c :=
        (sr2lvkpm_key_split d (g := g) hP a₁ s c).1
      have k3 : d.keyN a₂ s g c / 2 ^ C.fc g = C.chunk (d.par.tag a₂) s g c :=
        (sr2lvkpm_key_split d (g := g) hP a₂ s c).1
      have k2 : d.keyN a₁ s g c % 2 ^ C.fc g =
          a₁ / 2 ^ (d.par.nK + d.par.FF + C.ro s g c) % 2 ^ C.fc g :=
        (sr2lvkpm_key_split d (g := g) hP a₁ s c).2
      have k4 : d.keyN a₂ s g c % 2 ^ C.fc g =
          a₂ / 2 ^ (d.par.nK + d.par.FF + C.ro s g c) % 2 ^ C.fc g :=
        (sr2lvkpm_key_split d (g := g) hP a₂ s c).2
      exact ⟨by rw [← k1, ← k3, e], by rw [← k2, ← k4, e]⟩
    -- the tag
    have hnK : d.par.nK = (sr2lvkpGd L W N es).nK := rfl
    have hNKr : d.nKr + sr2lvkpChunkBits L W η N es = d.par.nK := by
      show (sr2lvkpGd L W N es).nK - sr2lvkpChunkBits L W η N es + _ = _
      rw [hnK]; omega
    have hCB : sr2lvkpChunkBits L W η N es = sr2lvkpT L W η N es *
        sr2lvkpcRep L.nb (sr2lvkpIsP L W) (sr2lvkpKk L W η N es) (sr2lvkpYc L W) := rfl
    have htag : d.par.tag a₁ = d.par.tag a₂ := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < d.nKr
      · have := congrArg (fun x => x.testBit i) hlow
        simpa [Nat.testBit_mod_two_pow, hi] using this
      by_cases hi' : i < d.par.nK
      · obtain ⟨⟨s, g, c⟩, hq, i', hi'', he⟩ :=
          sr2lvkpc_tile (t := sr2lvkpT L W η N es) (H := L.nb) (P := sr2lvkpIsP L W)
            (kk := sr2lvkpKk L W η N es) (sr2lvkpYc L W)
            (show i - d.nKr < _ by rw [← hCB]; omega)
        have := congrArg (fun x => x.testBit i') (hkey _ hq).1
        simp only [Sr2lvkpfCells.chunk, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow] at this
        have hyc : C.yc g = sr2lvkpYc L W g := rfl
        rw [hyc] at this
        simp only [hi'', decide_true, Bool.true_and] at this
        rw [sr2lvkpi_ko] at this
        simp only at he
        rwa [show i' + (sr2lvkpNKr L W η N es + sr2lvkpcOff L.nb (sr2lvkpIsP L W)
          (sr2lvkpKk L W η N es) (sr2lvkpYc L W) s g c) = i by
            have : d.nKr = sr2lvkpNKr L W η N es := rfl
            omega] at this
      · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (d.par.tag_lt a₁)
            (Nat.pow_le_pow_right two_pos (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (d.par.tag_lt a₂)
            (Nat.pow_le_pow_right two_pos (by omega)))]
    -- the omitted sources
    have hFO : d.par.FO = (sr2lvkpGd L W N es).FO + sr2lvkpT L W η N es *
        sr2lvkpcRep L.nb (sr2lvkpIsP L W) (sr2lvkpKk L W η N es) (sr2lvkpFc L W) := rfl
    have hFOd : d.FOd = (sr2lvkpGd L W N es).FO := rfl
    have homS : d.par.omS a₁ = d.par.omS a₂ := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Sr2lvgPar.omS, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
      by_cases hi : i < d.FOd
      · have := congrArg (fun x => x.testBit i) hdS
        simp only [Sr2lvkpfDat.dS, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, hi,
          decide_true, Bool.true_and] at this
        rw [this]
      by_cases hi' : i < d.par.FO
      · obtain ⟨⟨s, g, c⟩, hq, i', hi'', he⟩ :=
          sr2lvkpc_tile (t := sr2lvkpT L W η N es) (H := L.nb) (P := sr2lvkpIsP L W)
            (kk := sr2lvkpKk L W η N es) (sr2lvkpFc L W)
            (show i - d.FOd < _ by rw [hFOd]; rw [hFO] at hi'; omega)
        have := congrArg (fun x => x.testBit i') (hkey _ hq).2
        simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow] at this
        have hfc : C.fc g = sr2lvkpFc L W g := rfl
        rw [hfc] at this
        simp only [hi'', decide_true, Bool.true_and] at this
        rw [sr2lvkpi_ro] at this
        simp only at he
        simp only [hi', decide_true, Bool.true_and]
        rwa [show i' + (d.par.nK + d.par.FF + ((sr2lvkpGd L W N es).FO +
          sr2lvkpcOff L.nb (sr2lvkpIsP L W) (sr2lvkpKk L W η N es) (sr2lvkpFc L W) s g c)) =
            i + (d.par.nK + d.par.FF) by rw [← hFOd]; omega] at this
      · simp [hi']
    have ha : a₁ = a₂ := d.par.pool_eq hOK hb htag homS
    exact hdec j₁ j₂ (Fin.ext ha) hsl

/-- **Same keys** (step 1), under the visible core guards. -/
theorem sr2lvkpp_same (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2) :
    Sr2lvkpxSame (sr2lvgFrame (sr2lvkpPar L W η N es (sr2lvkpWord L W η N es φ))
        (sr2lvkpEnt L W η N es) (sr2lvkpT L W η N es) (numR := numR) π)
      (sr2lvkpFrameOf L W η N es π φ) :=
  sr2lvkpi_same L W η N es hW (sr2lvkpb_big L W hW) π φ

/-- **Soundness of the projected sparse frame** (step 3), given the menu entry, the size bounds
and the chunk room (step 6). -/
theorem sr2lvkpp_frame_ok (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    {numR numI numJ w nP : ℕ} {menu : List (List IncFactor × ℕ)}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    (hent : sr2lvkpEnt L W η N es ∈ menu)
    (hI : numI ≤ (incMixDims (sr2lvkpEnt L W η N es).1 (sr2lvkpEnt L W η N es).2).BC ^
      sr2lvkpT L W η N es)
    (hRP : 2 ^ (sr2lvkpGd L W N es).NO ≤
      (incMixDims (sr2lvkpEnt L W η N es).1 (sr2lvkpEnt L W η N es).2).AC ^ sr2lvkpT L W η N es)
    (hMP : sr2lvgSL numJ nP * (2 ^ (sr2lvkpGd L W N es).FO * 2 ^ sr2lvkpNKr L W η N es) ≤
      (incMixDims (sr2lvkpEnt L W η N es).1 (sr2lvkpEnt L W η N es).2).AB ^ sr2lvkpT L W η N es)
    (hdec : ∀ j j' : Fin numJ, π j = π j' → j.val / nP = j'.val / nP → j = j')
    (hchunk : sr2lvkpChunkBits L W η N es ≤ (sr2lvkpGd L W N es).nK) :
    Sr2lcFrameOK menu inst π (sr2lvkpFrameOf L W η N es π φ) :=
  sr2lakf_ok hent hI hRP hMP (sr2lvkpl_locOK L W η N es hW (sr2lvkpb_big L W hW))
    (sr2lvkpp_ptsOK L W η N es inst π _ hdec hchunk)

end Pts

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
# Shared-rows 2.8532298: the projected visible family, structural fields (`ModSr2LayVisKindProjOK`)

For `fam = sr2lvkpFamAt S L W η N es inst π rd` (prefix `sr2lvkpo`), the analogue of the dense
`ModSr2LayVisKindFamOK`:
* `sr2lvkpo_pv`, `sr2lvkpo_box`, `sr2lvkpo_rad`;
* `sr2lvkpo_pe_step`, `sr2lvkpo_pe_init`, `sr2lvkpo_pe_le`;
* `sr2lvkpo_tup`: the tuple fields `shape`, `exact_cnt`, `exact_sum`, `etup_lt`, `inc`,
  `pre_ne`, `epre_lt`, `cand ≤ capA · lMass`, `pop = 0` and `sig = sr2lvkpSig …` (step 4: the
  dense labelling facts `sr2lvl_lab_ok` moved to the sparse frame by `sr2lvkpm_lab_xfer`);
* `sr2lvkpo_keycls`: key classes have at most `2^{nK}` points;
* `sr2lvkpo_frame`: the frame field modulo the frame hypotheses of `sr2lvkpp_frame_ok`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
  (es : List ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
  (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)

theorem sr2lvkpo_pv : (sr2lvkpFamAt S L W η N es inst π rd).pv π = π := rfl


theorem sr2lvkpo_rad : 0 < (sr2lvkpFamAt S L W η N es inst π rd).rad := two_pos

theorem sr2lvkpo_pe_step (pre : List ℕ)
    (hlen : pre.length < (sr2lvkpFamAt S L W η N es inst π rd).nd)
    (hlt : ∀ x ∈ pre, x < (sr2lvkpFamAt S L W η N es inst π rd).rad) :
    ∃ d < (sr2lvkpFamAt S L W η N es inst π rd).rad,
      (sr2lvkpFamAt S L W η N es inst π rd).pe (pre ++ [d]) ≤
        (sr2lvkpFamAt S L W η N es inst π rd).pe pre :=
  sr2lvkpe_peC_step _ _ _ pre hlen hlt

theorem sr2lvkpo_pe_init :
    (sr2lvkpFamAt S L W η N es inst π rd).pe [] ≤ (sr2lvkpFamAt S L W η N es inst π rd).peB :=
  le_rfl

theorem sr2lvkpo_pe_le (pre : List ℕ) :
    (sr2lvkpFamAt S L W η N es inst π rd).pe pre ≤ L.na 0 + 1 := by
  have := sr2lvkpe_peC_le (nT := 2 ^ (sr2lvkpGd L W N es).nK) (Bt := sr2lvkpBt L W η N es)
    (D := 1) (range (L.na 0)) (fun l₁ l₂ => (sr2lvkpWq S L W η N es inst π l₁ l₂ : ℝ))
    (fun α l₁ l₂ X₁ X₂ => (sr2lvkpTq L W η N es α l₁ l₂ X₁ X₂ : ℝ)) pre
  rw [card_range, one_mul] at this
  exact this

/-- A good frame for the capped estimator is good for the estimator. -/
theorem sr2lvkpo_good {pre : List ℕ}
    (h : (sr2lvkpFamAt S L W η N es inst π rd).pe pre ≤ (sr2lvkpFamAt S L W η N es inst π rd).peB) :
    sr2lvkpePe (2 ^ (sr2lvkpGd L W N es).nK) (sr2lvkpBt L W η N es) 1 (range (L.na 0))
        (fun l₁ l₂ => (sr2lvkpWq S L W η N es inst π l₁ l₂ : ℝ))
        (fun α l₁ l₂ X₁ X₂ => (sr2lvkpTq L W η N es α l₁ l₂ X₁ X₂ : ℝ)) pre ≤
      sr2lvkpePe (2 ^ (sr2lvkpGd L W N es).nK) (sr2lvkpBt L W η N es) 1 (range (L.na 0))
        (fun l₁ l₂ => (sr2lvkpWq S L W η N es inst π l₁ l₂ : ℝ))
        (fun α l₁ l₂ X₁ X₂ => (sr2lvkpTq L W η N es α l₁ l₂ X₁ X₂ : ℝ)) [] :=
  sr2lvkpe_peC_good _ _ _ h

/-- The frame of digit vector `φ`. -/
theorem sr2lvkpo_frame_eq (φ) : (sr2lvkpFamAt S L W η N es inst π rd).frame φ =
    sr2lvkpFrameOf L W η N es (numR := numR) π φ := rfl

/-- **The frame field**, modulo the frame hypotheses. -/
theorem sr2lvkpo_frame (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    {menu : List (List IncFactor × ℕ)}
    (hdec : ∀ j j' : Fin numJ, π j = π j' → j.val / nP = j'.val / nP → j = j')
    (hent : sr2lvkpEnt L W η N es ∈ menu)
    (hI : numI ≤ (incMixDims (sr2lvkpEnt L W η N es).1 (sr2lvkpEnt L W η N es).2).BC ^
      sr2lvkpT L W η N es)
    (hRP : 2 ^ (sr2lvkpGd L W N es).NO ≤
      (incMixDims (sr2lvkpEnt L W η N es).1 (sr2lvkpEnt L W η N es).2).AC ^ sr2lvkpT L W η N es)
    (hMP : sr2lvgSL numJ nP * (2 ^ (sr2lvkpGd L W N es).FO * 2 ^ sr2lvkpNKr L W η N es) ≤
      (incMixDims (sr2lvkpEnt L W η N es).1 (sr2lvkpEnt L W η N es).2).AB ^ sr2lvkpT L W η N es)
    (hchunk : sr2lvkpChunkBits L W η N es ≤ (sr2lvkpGd L W N es).nK) (φ) :
    Sr2lcFrameOK menu inst ((sr2lvkpFamAt S L W η N es inst π rd).pv π)
      ((sr2lvkpFamAt S L W η N es inst π rd).frame φ) := by
  rw [sr2lvkpo_pv, sr2lvkpo_frame_eq]
  exact sr2lvkpp_frame_ok L W η N es hW inst π φ hent hI hRP hMP hdec hchunk

/-- **Key classes** of the sparse frame have at most `2^{nK}` points. -/
theorem sr2lvkpo_keycls (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (φ : Fin (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) → Fin 2)
    (D : Fin numR × Fin nP) :
    (univ.filter fun P =>
      ((sr2lvkpFamAt S L W η N es inst π rd).frame φ).bin P =
          ((sr2lvkpFamAt S L W η N es inst π rd).frame φ).bin D ∧
        ((sr2lvkpFamAt S L W η N es inst π rd).frame φ).row P =
          ((sr2lvkpFamAt S L W η N es inst π rd).frame φ).row D).card ≤
      2 ^ (sr2lvkpGd L W N es).nK := by
  exact (sr2lvkpm_keycls_xfer (sr2lvkpp_same L W η N es hW π φ) D).le.trans
    (sr2lvl_keycls π _ (sr2lvkpi_par_ok L W η N es _) _ _ D)

/-- **The tuple fields** of the projected visible family at every frame. -/
theorem sr2lvkpo_tup (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hdec : ∀ j j' : Fin numJ, π j = π j' → j.val / nP = j'.val / nP → j = j')
    (hmono : ∀ v < numR, rd.eOff v ≤ rd.eOff (v + 1)) (φ) :
    let fam := sr2lvkpFamAt S L W η N es inst π rd
    (∀ ξ, (fam.tups φ ξ).map sr2lcShape = (fam.tups φ sr2lcξ0).map sr2lcShape) ∧
    (∀ ξ (v : Fin numR) (p : ℕ), rd.eOff v.val ≤ p → p < rd.eOff (v.val + 1) → ∀ a : Fin nP,
      sr2stFCnt (fam.tups φ ξ) p a =
        (sr2lcFor inst (fam.pv π) (fam.frame φ) ξ v (rd.eI p) (rd.eD p) (fam.box a)).card) ∧
    (∀ ξ (v : Fin numR) (p : ℕ), rd.eOff v.val ≤ p → p < rd.eOff (v.val + 1) → ∀ a : Fin nP,
      sr2stFSum (fam.tups φ ξ) p a =
        ∑ q ∈ sr2lcFor inst (fam.pv π) (fam.frame φ) ξ v (rd.eI p) (rd.eD p) (fam.box a),
          q.2.1.val) ∧
    (∀ x ∈ sr2lcEdges inst (fam.pv π) (fam.frame φ), fam.etup φ x < (fam.tups φ sr2lcξ0).length) ∧
    (∀ ξ τ (hτ : τ < (fam.tups φ ξ).length) (w' : ℕ) (hw : w' ≤ w),
      ((fam.tups φ ξ)[τ]).redI w' hw ≤
        sr2lcInc inst (fam.pv π) (fam.frame φ) rd ξ (fam.etup φ) τ w' hw) ∧
    (∀ ξ, ∀ c ∈ fam.tups φ ξ,
      (∀ ρ i' e, e ∈ c.ti.E ρ i' → (c.ePre ρ i' e).Nonempty) ∧
        (∀ ρ j' l, l ∈ c.ti.L ρ j' → (c.lPre ρ j' l).Nonempty)) ∧
    (∀ ξ, ∀ c ∈ fam.tups φ ξ, ∀ ρ i' e, ∀ q ∈ c.ePre ρ i' e, q.1 < rd.eOff numR) ∧
    (∀ τ (hτ : τ < (fam.tups φ sr2lcξ0).length),
      sr2lcCand inst (fam.pv π) (fam.frame φ) rd (fam.etup φ) τ ≤
        ((fam.tups φ sr2lcξ0)[τ]).ti.capA * ((fam.tups φ sr2lcξ0)[τ]).lMass) ∧
    (∀ ξ, ∀ c ∈ fam.tups φ ξ, c.pop = 0 ∧ ∃ l₁ l₂,
      c.sig = sr2lvkpSig L W η N es l₁ (sr2lvkpWord L W η N es φ l₁) l₂
        (sr2lvkpWord L W η N es φ l₂)) := by
  intro fam
  by_cases h : 0 < numR ∧ 0 < numJ
  · set g := sr2lvkpPar L W η N es (sr2lvkpWord L W η N es φ)
    set G := sr2lvkpFrameOf L W η N es (numR := numR) π φ
    set lab := sr2lvkpLabOf L W η N es π ⟨0, h.1⟩ ⟨0, h.2⟩ φ
    have htups : ∀ ξ, fam.tups φ ξ = sr2lvtTups inst π G rd ξ lab := fun ξ => dif_pos h
    have hetup : fam.etup φ = lab.etup := funext fun x => dif_pos h
    obtain ⟨hl0, hr0⟩ := sr2lvl_lab_ok inst π g (sr2lvkpi_par_ok L W η N es _)
      (sr2lvkpEnt L W η N es) (sr2lvkpT L W η N es)
      (fun l₁ l₂ => sr2lvkpSig L W η N es l₁ (sr2lvkpWord L W η N es φ l₁) l₂
        (sr2lvkpWord L W η N es φ l₂)) ⟨0, h.1⟩ ⟨0, h.2⟩ hdec
    obtain ⟨hl, hr⟩ := sr2lvkpm_lab_xfer inst π (sr2lvkpp_same L W η N es hW π φ) lab hl0 hr0
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := sr2lvkdt_ok inst π G rd lab hl hr hmono
    have hget : ∀ ξ τ (hτ : τ < (fam.tups φ ξ).length), (fam.tups φ ξ)[τ] =
        (sr2lvtTups inst π G rd ξ lab)[τ]'(htups ξ ▸ hτ) :=
      fun ξ τ hτ => List.getElem_of_eq (htups ξ) hτ
    refine ⟨fun ξ => by rw [htups, htups]; exact h1 ξ, fun ξ => by rw [htups]; exact h2 ξ,
      fun ξ => by rw [htups]; exact h3 ξ, fun x hx => by rw [htups, hetup]; exact h4 x hx,
      fun ξ τ hτ w' hw => by rw [hget, hetup]; exact h5 ξ τ _ w' hw,
      fun ξ c hc => h6 ξ c (htups ξ ▸ hc), fun ξ c hc => h7 ξ c (htups ξ ▸ hc),
      fun τ hτ => by rw [hget, hetup]; exact h8 τ _, fun ξ c hc => ?_⟩
    obtain ⟨τ, -, rfl⟩ := sr2lvt_mem inst π _ rd ξ lab (htups ξ ▸ hc)
    exact ⟨rfl, _, _, rfl⟩
  · have htups : ∀ ξ, fam.tups φ ξ = [] := fun ξ => dif_neg h
    have hnone : ∀ (v : Fin numR) (j : Fin numJ), False := fun v j => h ⟨v.pos, j.pos⟩
    simp only [htups]
    refine ⟨fun _ => by simp, fun ξ v p _ _ a => ?_, fun ξ v p _ _ a => ?_, fun x _ => ?_,
      fun ξ τ hτ => absurd hτ (by simp), fun ξ c hc => absurd hc (by simp),
      fun ξ c hc => absurd hc (by simp), fun τ hτ => absurd hτ (by simp),
      fun ξ c hc => absurd hc (by simp)⟩
    · rw [card_eq_zero.2 (eq_empty_of_forall_notMem fun q _ => hnone v q.2.1)]; rfl
    · rw [sum_eq_zero fun q _ => (hnone v q.2.1).elim]; rfl
    · exact (hnone x.1 x.2.1).elim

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
# Shared-rows 2.8532298: assembly of `Sr2lcFamOK` for the projected family (`ModSr2LayVisKindProjAsm`)

Prefix `sr2lvkpo` (continued from ModSr2LayVisKindProjOK). For `fam = sr2lvkpFamAt S L W η N es
inst π rd` and FamOK slack `η'`:
* `Sr2lvkpoRest`: the fields not proved structurally: the frame hypotheses of
  `sr2lvkpo_frame` (menu entry, `hI`, `hRP`, `hMP`, `hchunk`), `price`, `tlog`, `tsz`, `isize`,
  `work`, `pe_final`, the sizes `sz`, the key bound `2^{nK} ≤ N^{k+η'}`, `na 0 + 1 ≤ N^{K0}`
  (`pe_word`), the candidate bound `capA · lMass ≤ N^{η'} ω`, and the crossing facts `sig_le`,
  `child_R`, `child_G` stated for **every** crossing vector `sr2lvkpSig … l₁ X₁ l₂ X₂`, plus
  `sizes`.
* `sr2lvkpo_famOK`: `Sr2lcFamOK` from `Sr2lvkpoRest`, the `hist` field, `hdec`, `hmono` and
  `0 < L.np`. Proved here: `rad_pos`, `frame`, `keycls`, the tuple fields (`sr2lvkpo_tup`),
  `cand`, `pop_lt`, `sig_len`, `sig_le`, `child_R`, `child_G`, `pe_step`, `pe_init`, `pe_word`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Asm

variable (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
  (es : List ℕ) (η' : ℚ) (C0 : ℝ) (K0 : ℕ) {numR numI numJ w nP : ℕ}
  (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)

local notation "𝔽" => sr2lvkpFamAt S L W η N es inst π rd

/-- **The remaining fields** of the projected family on one instance. -/
structure Sr2lvkpoRest : Prop where
  ent : sr2lvkpEnt L W η N es ∈ sr2lvkpMenu L W
  hI : numI ≤ (incMixDims (sr2lvkpEnt L W η N es).1 (sr2lvkpEnt L W η N es).2).BC ^
    sr2lvkpT L W η N es
  hRP : 2 ^ (sr2lvkpGd L W N es).NO ≤
    (incMixDims (sr2lvkpEnt L W η N es).1 (sr2lvkpEnt L W η N es).2).AC ^ sr2lvkpT L W η N es
  hMP : sr2lvgSL numJ nP * (2 ^ (sr2lvkpGd L W N es).FO * 2 ^ sr2lvkpNKr L W η N es) ≤
    (incMixDims (sr2lvkpEnt L W η N es).1 (sr2lvkpEnt L W η N es).2).AB ^ sr2lvkpT L W η N es
  hchunk : sr2lvkpChunkBits L W η N es ≤ (sr2lvkpGd L W N es).nK
  price : ∀ φ, (𝔽).pe (sr2lcDigits φ) ≤ (𝔽).peB →
    (((𝔽).frame φ).nOut : ℝ) * (2 : ℝ) ^ (((((𝔽).frame φ).ent.2 * ((𝔽).frame φ).t : ℕ) : ℝ) *
      incMixPrice ((𝔽).frame φ).ent.1) * (2 : ℝ) ^ w ≤
    sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + η')
  tlog : ∀ φ, (𝔽).pe (sr2lcDigits φ) ≤ (𝔽).peB →
    ((𝔽).frame φ).ent.2 * ((𝔽).frame φ).t ≤ K0 * (Nat.log2 N + 1)
  tsz : ∀ φ, (𝔽).pe (sr2lcDigits φ) ≤ (𝔽).peB → ((𝔽).frame φ).t ≤ K0 * (Nat.log2 N + 1) ∧
    numR * numJ ≤ 2 ^ (((𝔽).frame φ).ent.2 * ((𝔽).frame φ).t * K0)
  isize : ∀ φ, (𝔽).pe (sr2lcDigits φ) ≤ (𝔽).peB →
    (((𝔽).frame φ).nOut : ℝ) * (incSize ((𝔽).frame φ).dims ((𝔽).frame φ).t (2 * 2 ^ w) : ℝ) ≤
    sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + η')
  work : ∀ φ, (𝔽).pe (sr2lcDigits φ) ≤ (𝔽).peB →
    (sr2lcWork inst ((𝔽).pv π) rd ((𝔽).frame φ) ((𝔽).tups φ sr2lcξ0).length : ℝ) ≤
    sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + η')
  key : ((2 ^ (sr2lvkpGd L W N es).nK : ℕ) : ℝ) ≤
    sr2lcPow C0 K0 N (L.k (es.map (srExchRate N)) + sr2LSlack / 4 + η')
  cand : ∀ φ, (𝔽).pe (sr2lcDigits φ) ≤ (𝔽).peB → ∀ τ (hτ : τ < ((𝔽).tups φ sr2lcξ0).length),
    ((((𝔽).tups φ sr2lcξ0)[τ].ti.capA * ((𝔽).tups φ sr2lcξ0)[τ].lMass : ℕ) : ℝ) ≤
      sr2lcPow C0 K0 N (sr2LSlack / 4 + η') *
        sr2stOmega N (sr2stChild S L N es (((𝔽).tups φ sr2lcξ0)[τ]).sig
          (((𝔽).tups φ sr2lcξ0)[τ]).pop false) (((𝔽).tups φ sr2lcξ0)[τ])
  sig_le : ∀ l₁ X₁ l₂ X₂, ∀ σ ∈ sr2lvkpSig L W η N es l₁ X₁ l₂ X₂, σ ≤ K0 * (Nat.log2 N + 1)
  child_R : ∀ l₁ X₁ l₂ X₂, 0 ≤ (sr2stChild S L N es (sr2lvkpSig L W η N es l₁ X₁ l₂ X₂) 0 false).R
  child_G : ∀ l₁ X₁ l₂ X₂,
    (sr2stChild S L N es (sr2lvkpSig L W η N es l₁ X₁ l₂ X₂) 0 false).G ≤
        (sr2stChild S L N es (sr2lvkpSig L W η N es l₁ X₁ l₂ X₂) 0 false).B ∧
      (sr2stChild S L N es (sr2lvkpSig L W η N es l₁ X₁ l₂ X₂) 0 false).G ≤
        (sr2stChild S L N es (sr2lvkpSig L W η N es l₁ X₁ l₂ X₂) 0 false).A
  sizes : ∀ φ, (𝔽).pe (sr2lcDigits φ) ≤ (𝔽).peB → ∀ ξ, ∀ c ∈ (𝔽).tups φ ξ,
    let cs := sr2stChild S L N es c.sig c.pop false
    c.cI ≤ srExpSizeExact N (cs.A - cs.X + sr2LSlack / 4 + η') ∧
      c.cJ ≤ srExpSizeExact N (cs.B - cs.G + sr2LSlack / 4 + η') ∧
      c.ti.capA ≤ srExpSizeExact N (cs.A + sr2LSlack / 4 + η')
  word : L.na 0 + 1 ≤ N ^ K0
  sz : (𝔽).nd ≤ N ^ K0 ∧ (𝔽).rad ≤ N ^ K0 ∧ (∀ φ, (𝔽).pe (sr2lcDigits φ) ≤ (𝔽).peB →
      (((𝔽).frame φ).nCls ≤ N ^ K0 ∧ ((𝔽).frame φ).nOut ≤ N ^ K0 ∧
        ((𝔽).frame φ).nCls ≤ numR * (𝔽).nPv)) ∧ (𝔽).nPv ≤ N ^ K0
  /-- With the fixed slack `σ/4` of `Sr2lcFamOK.pe_final` (`sr2lcPow_keycls_le` from `+ η'`). -/
  pe_final : ∀ φ, (𝔽).pe (sr2lcDigits φ) ≤ (𝔽).peB → ∀ p < L.np, ∀ α < L.na p,
    sr2lcMoment S L N es ((𝔽).tups φ sr2lcξ0) p α ≤
      sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) -
        L.gain p α (es.map (srExchRate N)) + sr2LSlack / 4 + η')

/-- The crossing vector has one entry per block. -/
theorem sr2lvkpo_sig_len (l₁ X₁ l₂ X₂ : ℕ) :
    (sr2lvkpSig L W η N es l₁ X₁ l₂ X₂).length = L.nb := by
  simp [sr2lvkpSig]

/-- **Assembly of `Sr2lcFamOK`** for the projected family. -/
theorem sr2lvkpo_famOK (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hdec : ∀ j j' : Fin numJ, π j = π j' → j.val / nP = j'.val / nP → j = j')
    (hmono : ∀ v < numR, rd.eOff v ≤ rd.eOff (v + 1)) (hnp : 0 < L.np)
    (hhist : numR ≤ srExpSizeExact N (𝔽).tile.1 ∧ numI ≤ srExpSizeExact N (𝔽).tile.2.1 ∧
      numJ ≤ srExpSizeExact N (𝔽).tile.2.2 ∧
      (N : ℝ) ^ (matrixCurve ((𝔽).tile.1 : ℝ) ((𝔽).tile.2.1 : ℝ) ((𝔽).tile.2.2 : ℝ)) *
          (2 : ℝ) ^ w ≤
        sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
          η'))
    (R : Sr2lvkpoRest S L W η N es η' C0 K0 inst π rd) :
    Sr2lcFamOK S L (sr2lvkpMenu L W) N es η' C0 K0 inst π rd (𝔽) := by
  have ht := fun φ => sr2lvkpo_tup S L W η N es inst π rd hW hdec hmono φ
  have hsig : ∀ φ ξ, ∀ c ∈ (𝔽).tups φ ξ, c.pop = 0 ∧ ∃ l₁ X₁ l₂ X₂,
      c.sig = sr2lvkpSig L W η N es l₁ X₁ l₂ X₂ := by
    intro φ ξ c hc
    obtain ⟨h0, l₁, l₂, h⟩ := (ht φ).2.2.2.2.2.2.2.2 ξ c hc
    exact ⟨h0, l₁, _, l₂, _, h⟩
  exact {
    rad_pos := sr2lvkpo_rad S L W η N es inst π rd
    frame := fun φ _ => sr2lvkpo_frame S L W η N es inst π rd hW hdec R.ent R.hI R.hRP R.hMP
      R.hchunk φ
    price := R.price
    tlog := R.tlog
    tsz := R.tsz
    hist := hhist
    isize := R.isize
    keycls := fun φ _ D => by
      refine le_trans ?_ R.key
      exact_mod_cast sr2lvkpo_keycls S L W η N es inst π rd hW φ D
    shape := fun φ _ => (ht φ).1
    exact_cnt := fun φ _ => (ht φ).2.1
    exact_sum := fun φ _ => (ht φ).2.2.1
    etup_lt := fun φ _ => (ht φ).2.2.2.1
    inc := fun φ _ => (ht φ).2.2.2.2.1
    cand := fun φ hφ τ hτ => by
      refine le_trans ?_ (R.cand φ hφ τ hτ)
      exact_mod_cast (ht φ).2.2.2.2.2.2.2.1 τ hτ
    work := R.work
    pop_lt := fun φ _ ξ c hc => by rw [(hsig φ ξ c hc).1]; exact hnp
    sig_len := fun φ _ ξ c hc => by
      obtain ⟨-, l₁, X₁, l₂, X₂, h⟩ := hsig φ ξ c hc
      rw [h]; exact sr2lvkpo_sig_len L W η N es l₁ X₁ l₂ X₂
    sig_le := fun φ _ ξ c hc => by
      obtain ⟨-, l₁, X₁, l₂, X₂, h⟩ := hsig φ ξ c hc
      rw [h]; exact R.sig_le l₁ X₁ l₂ X₂
    child_R := fun φ _ ξ c hc => by
      obtain ⟨h0, l₁, X₁, l₂, X₂, h⟩ := hsig φ ξ c hc
      rw [h, h0]; exact R.child_R l₁ X₁ l₂ X₂
    child_G := fun φ _ ξ c hc => by
      obtain ⟨h0, l₁, X₁, l₂, X₂, h⟩ := hsig φ ξ c hc
      rw [h, h0]; exact R.child_G l₁ X₁ l₂ X₂
    pre_ne := fun φ _ => (ht φ).2.2.2.2.2.1
    sizes := R.sizes
    epre_lt := fun φ _ => (ht φ).2.2.2.2.2.2.1
    pe_step := sr2lvkpo_pe_step S L W η N es inst π rd
    pe_init := sr2lvkpo_pe_init S L W η N es inst π rd
    pe_word := fun pre => (sr2lvkpo_pe_le S L W η N es inst π rd pre).trans R.word
    sz := R.sz
    pe_final := R.pe_final }

end Asm

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
`ηmax = σ²/16`: the projected cells are one per tensor copy and the copies grow with
`Lr = n(1 + η/σ)`, so the chunk bits (`≈ Lr Σ λ y ≤ Lr (k − σ)`) fit into `nK = ⌊k n⌋` and the
crossing excess `cap · η/σ` stays below the `hL.cross` slack only for `η ≲ σ²` (main approved
the `ηmax` restriction of `famOK`, 2026-12-22).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The largest slack at which the projected family is used. -/
def sr2lvkpEtaMax : ℚ := sr2LSlack ^ 2 / 16

theorem sr2lvkpEtaMax_pos : 0 < sr2lvkpEtaMax := by
  have := sr2LSlack_pos; unfold sr2lvkpEtaMax; positivity

set_option linter.unusedVariables false in
def sr2lvkpo_rest.stmt (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S)
    (W : Fin L.nb → Sr2VisWord)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
    (hproj : ∃ j, (W j).proj ≠ none) (η : ℚ) (hη : 0 < η) (hηmax : η ≤ sr2lvkpEtaMax) (_ :
    ∃ (N0 : ℕ) (C0 : ℝ) (K0 : ℕ), 1 ≤ N0 ∧ 32 ≤ C0 ∧
      ∀ (lim : Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
        (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
        (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ),
        N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
        Sr2lvkpoRest S L W η N es (sr2lvkpKη L W * η) C0 K0 inst π (Sr2lcRd.ofCsr csr)) :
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
# Shared-rows 2.8532298: histogram tiles of the visible families (`ModSr2LayVisKindProjHist`)

Prefix `sr2lvkph`. Both visible families (dense `sr2lvkdFamAt`, projected `sr2lvkpFamAt`) use
the tile index `sr2lvkdSi η` and tile `sr2lvkdTile η` of the rates `sr2lvkdHist S η N es =
(R + η, A − X + η, B − G + η)`, on the grid `{((i+1)s, (j+1)s, (k+1)s) : i, j, k ≤ ⌈5/s⌉}`
(`s = sr2lvkdStep η`). Here:
* `sr2lvkphTl η`: the grid as a list in mixed radix (`List.ofFn`), `sr2lvkph_pos` (`tiles_pos`),
  `sr2lvkph_at` (`tile_at`: `(sr2lvkphTl η)[sr2lvkdSi η r i c]? = some (sr2lvkdTile η r i c)`);
* `sr2lvkph_hist`: the `hist` field at the tile of `sr2lvkdHist`, at slack `kη η` (`kη ≥ 9`),
  constants `C0 ≥ 32`, any `K0`, from `Sr2StepSetup` (`Sr2StateInv.setup_costs`),
  `Sr2StepFBound` (rates ≤ 3, inside the grid), `Sr2SizeEta` and `Sr2TightOrd`
  (the curve bound is `sr2lhc_matrixCurve_le`).
(The same argument as the nested `ModSr2LayNestedKindHist`, on the visible grid definitions.)
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. The grid -/

/-- Decode a mixed-radix index. -/
def sr2lvkphDec (η : ℚ) (k : ℕ) : ℚ × ℚ × ℚ :=
  (sr2lvkdVal η (k / (sr2lvkdCap η + 1) / (sr2lvkdCap η + 1)),
    sr2lvkdVal η (k / (sr2lvkdCap η + 1) % (sr2lvkdCap η + 1)),
    sr2lvkdVal η (k % (sr2lvkdCap η + 1)))

/-- **The visible tiles** at slack `η`. -/
def sr2lvkphTl (η : ℚ) : List (ℚ × ℚ × ℚ) :=
  List.ofFn fun k : Fin ((sr2lvkdCap η + 1) ^ 3) => sr2lvkphDec η k

theorem sr2lvkph_step_pos (η : ℚ) : 0 < sr2lvkdStep η := by
  unfold sr2lvkdStep; split_ifs with h
  · exact h
  · norm_num

theorem sr2lvkph_idx_lt (η x : ℚ) : sr2lvkdIdx η x < sr2lvkdCap η + 1 :=
  Nat.lt_succ_of_le (min_le_right _ _)

theorem sr2lvkph_val_pos (η : ℚ) (i : ℕ) : 0 < sr2lvkdVal η i :=
  mul_pos (by positivity) (sr2lvkph_step_pos η)

theorem sr2lvkph_pos (η : ℚ) : ∀ s ∈ sr2lvkphTl η, 0 < s.1 ∧ 0 < s.2.1 ∧ 0 < s.2.2 := by
  intro s hs
  obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hs
  exact ⟨sr2lvkph_val_pos _ _, sr2lvkph_val_pos _ _, sr2lvkph_val_pos _ _⟩

theorem sr2lvkph_si_lt (η r i c : ℚ) : sr2lvkdSi η r i c < (sr2lvkdCap η + 1) ^ 3 := by
  unfold sr2lvkdSi
  set m := sr2lvkdCap η + 1
  have ha := sr2lvkph_idx_lt η r
  have hb := sr2lvkph_idx_lt η i
  have hc := sr2lvkph_idx_lt η c
  set a := sr2lvkdIdx η r
  set b := sr2lvkdIdx η i
  set d := sr2lvkdIdx η c
  have h1 : a * m + b < m * m := by
    calc a * m + b < a * m + m := by omega
      _ = (a + 1) * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right _ ha
  have h2 : (a * m + b) * m + d < m * m * m := by
    calc (a * m + b) * m + d < (a * m + b) * m + m := by omega
      _ = (a * m + b + 1) * m := by ring
      _ ≤ m * m * m := Nat.mul_le_mul_right _ h1
  calc (a * m + b) * m + d < m * m * m := h2
    _ = m ^ 3 := by ring

theorem sr2lvkph_dec_si (η r i c : ℚ) :
    sr2lvkphDec η (sr2lvkdSi η r i c) = sr2lvkdTile η r i c := by
  unfold sr2lvkphDec sr2lvkdSi sr2lvkdTile
  set m := sr2lvkdCap η + 1
  have hb := sr2lvkph_idx_lt η i
  have hc := sr2lvkph_idx_lt η c
  set a := sr2lvkdIdx η r
  set b := sr2lvkdIdx η i
  set d := sr2lvkdIdx η c
  have hm : 0 < m := by omega
  have e1 : ((a * m + b) * m + d) / m = a * m + b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hc, zero_add]
  have e2 : (a * m + b) / m = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hb, zero_add]
  have e3 : (a * m + b) % m = b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  have e4 : ((a * m + b) * m + d) % m = d := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  rw [e1, e2, e3, e4]

/-- **`tile_at`**: the tile index points at the tile. -/
theorem sr2lvkph_at (η r i c : ℚ) :
    (sr2lvkphTl η)[sr2lvkdSi η r i c]? = some (sr2lvkdTile η r i c) := by
  have h : sr2lvkdSi η r i c < (sr2lvkphTl η).length := by
    rw [sr2lvkphTl, List.length_ofFn]; exact sr2lvkph_si_lt η r i c
  rw [List.getElem?_eq_getElem h]
  simp only [sr2lvkphTl, List.getElem_ofFn, sr2lvkph_dec_si]

/-- The rounded value: `x ≤ Val (Idx x) ≤ x + 2η` for `0 ≤ x ≤ 5 + η`, `η > 0`. -/
theorem sr2lvkph_val_idx {η x : ℚ} (hη : 0 < η) (hx0 : 0 ≤ x) (hx5 : x ≤ 5 + η) :
    x ≤ sr2lvkdVal η (sr2lvkdIdx η x) ∧ sr2lvkdVal η (sr2lvkdIdx η x) ≤ x + 2 * η := by
  have hs : sr2lvkdStep η = η := by simp [sr2lvkdStep, hη]
  unfold sr2lvkdVal sr2lvkdIdx
  rw [hs]
  have hcap : sr2lvkdCap η = ⌈5 / η⌉₊ := by unfold sr2lvkdCap; rw [hs]
  rw [hcap]
  have hxη : 0 ≤ x / η := div_nonneg hx0 hη.le
  have hc1 : x / η ≤ (⌈x / η⌉₊ : ℚ) := Nat.le_ceil _
  have hc2 : (⌈x / η⌉₊ : ℚ) < x / η + 1 := Nat.ceil_lt_add_one hxη
  have hd : x / η * η = x := div_mul_cancel₀ x hη.ne'
  rcases le_total ⌈x / η⌉₊ ⌈5 / η⌉₊ with h | h
  · rw [min_eq_left h]
    constructor
    · have := mul_le_mul_of_nonneg_right hc1 hη.le
      nlinarith
    · have := mul_le_mul_of_nonneg_right hc2.le hη.le
      nlinarith
  · rw [min_eq_right h]
    have h5 : 5 / η ≤ (⌈5 / η⌉₊ : ℚ) := Nat.le_ceil _
    have hd5 : 5 / η * η = 5 := div_mul_cancel₀ 5 hη.ne'
    have hh : (⌈5 / η⌉₊ : ℚ) ≤ ⌈x / η⌉₊ := by exact_mod_cast h
    constructor
    · have := mul_le_mul_of_nonneg_right h5 hη.le
      nlinarith
    · have := mul_le_mul_of_nonneg_right (hh.trans hc2.le) hη.le
      nlinarith

/-! ## 2. The `hist` field -/

/-- `C (log N + 1)^K N^r` grows with `C` and `K` (`N ≥ 1`). -/
theorem sr2lvkph_pow_mono {C C' : ℝ} {K K' N : ℕ} (hN : 1 ≤ N) (hC : C ≤ C') (hC0 : 0 ≤ C)
    (hK : K ≤ K') (r : ℚ) : sr2lcPow C K N r ≤ sr2lcPow C' K' N r := by
  unfold sr2lcPow
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : (0 : ℝ) ≤ Real.log N := Real.log_nonneg hNR
  have h1 : (1 : ℝ) ≤ Real.log N + 1 := by linarith
  have hp : (Real.log N + 1) ^ K ≤ (Real.log N + 1) ^ K' := pow_le_pow_right₀ h1 hK
  have hNr : (0 : ℝ) ≤ (N : ℝ) ^ ((r : ℚ) : ℝ) := Real.rpow_nonneg (by linarith) _
  have hpK : (0 : ℝ) ≤ (Real.log N + 1) ^ K := by positivity
  gcongr
  linarith

/-- **The `hist` field** of the visible families at the grid tiles. -/
theorem sr2lvkph_hist {S : Sr2NodeSpec} {L : Sr2LaySpec} (hset : Sr2StepSetup S L)
    (hF : Sr2StepFBound S) {η : ℚ} (hη : 0 < η) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ}
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    (hdom : S.dom (es.map (srExchRate N)))
    (hsz : Sr2SizeEta N (S.st (es.map (srExchRate N))) η inst)
    (hord : Sr2TightOrd N (S.w (es.map (srExchRate N))) w) {kη : ℕ} (hk : 9 ≤ kη)
    {C0 : ℝ} (hC0 : 32 ≤ C0) (K0 : ℕ) :
    let H := sr2lvkdHist S η N es
    let tl := sr2lvkdTile η H.1 H.2.1 H.2.2
    numR ≤ srExpSizeExact N tl.1 ∧ numI ≤ srExpSizeExact N tl.2.1 ∧
    numJ ≤ srExpSizeExact N tl.2.2 ∧
    (N : ℝ) ^ (matrixCurve (tl.1 : ℝ) (tl.2.1 : ℝ) (tl.2.2 : ℝ)) * (2 : ℝ) ^ w ≤
      sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
        (kη : ℚ) * η) := by
  intro H tl
  set xs := es.map (srExchRate N)
  set s := S.st xs with hsdef
  obtain ⟨parent, t, ht, hinv⟩ := hset xs hdom
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hc := (hinv.setup_costs hσ ht).1
  have hFle := hF xs hdom
  have := hinv.X_nonneg; have := hinv.X_le; have := hinv.G_nonneg; have := hinv.G_lt
  have := hinv.w_lt; have := hinv.A_gt; have := hinv.B_gt; have := hinv.RG
  have hR0 : 0 ≤ s.R := by linarith
  simp only [sr2fsF] at hFle hc ⊢
  have hr1 := sr2lvkph_val_idx hη (x := s.R + η) (by linarith) (by linarith)
  have hr2 := sr2lvkph_val_idx hη (x := s.A - s.X + η) (by linarith) (by linarith)
  have hr3 := sr2lvkph_val_idx hη (x := s.B - s.G + η) (by linarith) (by linarith)
  have htl : tl = (sr2lvkdVal η (sr2lvkdIdx η (s.R + η)),
      sr2lvkdVal η (sr2lvkdIdx η (s.A - s.X + η)), sr2lvkdVal η (sr2lvkdIdx η (s.B - s.G + η))) :=
    rfl
  rw [htl]
  set a := sr2lvkdVal η (sr2lvkdIdx η (s.R + η))
  set b := sr2lvkdVal η (sr2lvkdIdx η (s.A - s.X + η))
  set c := sr2lvkdVal η (sr2lvkdIdx η (s.B - s.G + η))
  refine ⟨hsz.1.trans (srExpSizeExact_mono N (by linarith) hr1.1),
    hsz.2.1.trans (srExpSizeExact_mono N (by linarith) hr2.1),
    hsz.2.2.1.trans (srExpSizeExact_mono N (by linarith) hr3.1), ?_⟩
  have ha : (0 : ℝ) < a := by exact_mod_cast sr2lvkph_val_pos η _
  have hb : (0 : ℝ) < b := by exact_mod_cast sr2lvkph_val_pos η _
  have hcc : (0 : ℝ) < c := by exact_mod_cast sr2lvkph_val_pos η _
  have hcurve := sr2lhc_matrixCurve_le ha hb hcc
  have hηR : (0 : ℝ) ≤ η := by exact_mod_cast hη.le
  have hR1 : (s.R : ℝ) ≤ a := by
    have : ((s.R + η : ℚ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hr1.1
    push_cast at this; linarith
  have hR2 : ((s.A - s.X : ℚ) : ℝ) ≤ b := by
    have : ((s.A - s.X + η : ℚ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hr2.1
    push_cast at this ⊢; linarith
  have hR3 : ((s.B - s.G : ℚ) : ℝ) ≤ c := by
    have : ((s.B - s.G + η : ℚ) : ℝ) ≤ (c : ℝ) := by exact_mod_cast hr3.1
    push_cast at this ⊢; linarith
  have hU1 : (a : ℝ) ≤ s.R + 3 * η := by
    have : (a : ℝ) ≤ ((s.R + η + 2 * η : ℚ) : ℝ) := by exact_mod_cast hr1.2
    push_cast at this; linarith
  have hU2 : (b : ℝ) ≤ ((s.A - s.X : ℚ) : ℝ) + 3 * η := by
    have : (b : ℝ) ≤ ((s.A - s.X + η + 2 * η : ℚ) : ℝ) := by exact_mod_cast hr2.2
    push_cast at this ⊢; linarith
  have hU3 : (c : ℝ) ≤ ((s.B - s.G : ℚ) : ℝ) + 3 * η := by
    have : (c : ℝ) ≤ ((s.B - s.G + η + 2 * η : ℚ) : ℝ) := by exact_mod_cast hr3.2
    push_cast at this ⊢; linarith
  have hmin0 : min (s.R : ℝ) (min ((s.A - s.X : ℚ) : ℝ) ((s.B - s.G : ℚ) : ℝ)) ≤
      min (a : ℝ) (min (b : ℝ) c) := min_le_min hR1 (min_le_min hR2 hR3)
  have hcR : ((s.R + s.A + s.B - s.X - s.G - 3 / 4 * min (min s.R (s.A - s.X)) (s.B - s.G) +
      S.w xs : ℚ) : ℝ) < ((s.R + s.A + s.B - S.d xs : ℚ) : ℝ) := by exact_mod_cast hc
  have hmin : ((min (min s.R (s.A - s.X)) (s.B - s.G) : ℚ) : ℝ) =
      min (s.R : ℝ) (min ((s.A - s.X : ℚ) : ℝ) ((s.B - s.G : ℚ) : ℝ)) := by
    push_cast; rw [min_assoc]
  rw [Rat.cast_add, Rat.cast_sub, Rat.cast_sub, Rat.cast_mul, hmin] at hcR
  have hwo : 0 ≤ S.w xs := by linarith
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have h2w : (2 : ℝ) ^ w ≤ 32 * (N : ℝ) ^ ((S.w xs : ℚ) : ℝ) := by
    have h1 : ((2 ^ w : ℕ) : ℝ) ≤ ((32 * srExpSizeExact N (S.w xs) : ℕ) : ℝ) := by
      exact_mod_cast hord.2
    have h2 := srExpSizeExact_le_rpow hN hwo
    push_cast at h1; linarith
  set E : ℝ := (a : ℝ) + b + c - 3 / 4 * min (a : ℝ) (min (b : ℝ) c) with hE
  have hexp : E + ((S.w xs : ℚ) : ℝ) ≤
      (((s.R + s.A + s.B - S.d xs + (kη : ℚ) * η : ℚ)) : ℝ) := by
    have hk' : (9 : ℝ) ≤ kη := by exact_mod_cast hk
    have : (9 : ℝ) * η ≤ kη * η := mul_le_mul_of_nonneg_right hk' hηR
    push_cast at hcR hU1 hU2 hU3 hmin0 ⊢
    linarith
  refine le_trans ?_ (sr2lvkph_pow_mono hN hC0 (by norm_num) (Nat.zero_le K0) _)
  unfold sr2lcPow
  rw [pow_zero, mul_one]
  calc (N : ℝ) ^ matrixCurve (a : ℝ) (b : ℝ) (c : ℝ) * (2 : ℝ) ^ w
      ≤ (N : ℝ) ^ E * (32 * (N : ℝ) ^ ((S.w xs : ℚ) : ℝ)) :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le hNR hcurve) h2w (by positivity)
          (by positivity)
    _ = 32 * (N : ℝ) ^ (E + ((S.w xs : ℚ) : ℝ)) := by rw [Real.rpow_add hNpos]; ring
    _ ≤ 32 * (N : ℝ) ^ (((s.R + s.A + s.B - S.d xs + (kη : ℚ) * η : ℚ)) : ℝ) := by
        gcongr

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
# Shared-rows 2.8532298: the math half of the projected visible kind (`ModSr2LayVisKindProjMathDone`)

Prefix `sr2lvkpo`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- `kη ≥ 16`. -/
theorem sr2lvkpo_keta_ge (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : 16 ≤ sr2lvkpKη L W := by
  unfold sr2lvkpKη; omega

/-- Some block exists, so the layout has a population. -/
theorem sr2lvkpo_np_pos {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (j : Fin L.nb) : 0 < L.np := by
  rw [← hL.np j]
  unfold sr2stBlockPops
  split <;> (try split) <;> simp

/-- **`Sr2lcFamOK` of the projected family** on one instance, from the remaining fields. -/
theorem sr2lvkpo_famOK_pre {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hproj : ∃ j, (W j).proj ≠ none) {η : ℚ} (hη : 0 < η) {C0 : ℝ} (hC0 : 32 ≤ C0) {K0 : ℕ}
    {lim : Limits} {N : ℕ} (hN : 1 ≤ N) {es : List ℕ} {numR numI numJ w nP : ℕ}
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} {csr : SrListCsr inst μ}
    {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE)
    (R : Sr2lvkpoRest S L W η N es (sr2lvkpKη L W * η) C0 K0 inst π (Sr2lcRd.ofCsr csr)) :
    Sr2lcFamOK S L (sr2lvkpMenu L W) N es (sr2lvkpKη L W * η) C0 K0 inst π
      (Sr2lcRd.ofCsr csr) (sr2lvkpFam S L W η N es inst π (Sr2lcRd.ofCsr csr)) := by
  obtain ⟨j, -⟩ := hproj
  have hk : 9 ≤ sr2lvkpKη L W := by have := sr2lvkpo_keta_ge L W; omega
  exact sr2lvkpo_famOK S L W η N es _ C0 K0 inst π (Sr2lcRd.ofCsr csr) hW hpre.pool.2.1
    (fun v hv => csr.heOff_mono v hv) (sr2lvkpo_np_pos hL j)
    (sr2lvkph_hist hset hF hη hN hpre.dom hpre.size hpre.ord hk hC0 K0) R

/-- **The key bound**: `2^{nK} ≤ N^{k + σ/4 + η'}` (`nK = ⌊k log₂ N⌋`). -/
theorem sr2lvkpo_key {L : Sr2LaySpec} (W : Fin L.nb → Sr2VisWord) {N : ℕ} (hN : 1 ≤ N)
    (es : List ℕ) (hk : 0 ≤ L.k (es.map (srExchRate N))) {η' : ℚ} (hη' : 0 ≤ η') {C0 : ℝ}
    (hC0 : 1 ≤ C0) (K0 : ℕ) :
    ((2 ^ (sr2lvkpGd L W N es).nK : ℕ) : ℝ) ≤
      sr2lcPow C0 K0 N (L.k (es.map (srExchRate N)) + sr2LSlack / 4 + η') := by
  set k := L.k (es.map (srExchRate N))
  have hσ := sr2LSlack_pos
  have hnK : (sr2lvkpGd L W N es).nK = ⌊k * (Nat.log2 N : ℚ)⌋₊ := rfl
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2N : (2 : ℝ) ^ (Nat.log2 N) ≤ (N : ℝ) := by exact_mod_cast Nat.log2_self_le (by omega)
  have hfl : ((⌊k * (Nat.log2 N : ℚ)⌋₊ : ℕ) : ℝ) ≤ (k : ℝ) * (Nat.log2 N : ℝ) := by
    have := Nat.floor_le (mul_nonneg hk (Nat.cast_nonneg (Nat.log2 N) : (0 : ℚ) ≤ Nat.log2 N))
    exact_mod_cast this
  have hkR : (0 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : ((2 ^ (sr2lvkpGd L W N es).nK : ℕ) : ℝ) ≤ (N : ℝ) ^ ((k : ℝ)) := by
    rw [hnK]
    push_cast
    calc (2 : ℝ) ^ ⌊k * (Nat.log2 N : ℚ)⌋₊ = (2 : ℝ) ^ ((⌊k * (Nat.log2 N : ℚ)⌋₊ : ℕ) : ℝ) :=
          (Real.rpow_natCast _ _).symm
      _ ≤ (2 : ℝ) ^ ((k : ℝ) * (Nat.log2 N : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl
      _ = ((2 : ℝ) ^ (Nat.log2 N)) ^ (k : ℝ) := by
          rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ ≤ (N : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow (by positivity) h2N hkR
  have h2 : (N : ℝ) ^ (k : ℝ) ≤ (N : ℝ) ^ (((k + sr2LSlack / 4 + η' : ℚ)) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hNR
      (by exact_mod_cast (by linarith : k ≤ k + sr2LSlack / 4 + η'))
  have hlog : (1 : ℝ) ≤ (Real.log N + 1) ^ K0 :=
    one_le_pow₀ (by linarith [Real.log_nonneg hNR])
  unfold sr2lcPow
  have hNk : (0 : ℝ) ≤ (N : ℝ) ^ (((k + sr2LSlack / 4 + η' : ℚ)) : ℝ) := Real.rpow_nonneg (by linarith) _
  calc ((2 ^ (sr2lvkpGd L W N es).nK : ℕ) : ℝ) ≤ 1 * 1 * (N : ℝ) ^ (((k + sr2LSlack / 4 + η' : ℚ)) : ℝ) := by
        rw [one_mul, one_mul]; exact h1.trans h2
    _ ≤ C0 * (Real.log N + 1) ^ K0 * (N : ℝ) ^ (((k + sr2LSlack / 4 + η' : ℚ)) : ℝ) := by gcongr



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: the remaining fields of the projected family, in groups (`ModSr2LayVisKindProjRestParts`)

Prefix `sr2lvkpr`. Definitions only: the fields of `Sr2lvkpoRest`
(ModSr2LayVisKindProjAsm) split into four groups, each taking only the constants it needs:
* `Sr2lvkprFrame`: the frame hypotheses `ent`, `hI`, `hRP`, `hMP`, `hchunk` (no constants);
* `Sr2lvkprCross`: `sig_le`, `child_R`, `child_G`, `sizes` (`K0` only);
* `Sr2lvkprCost`: `price`, `tlog`, `tsz`, `isize`, `work`, `sz`, `cand` (`C0`, `K0`);
* `Sr2lvkprPe`: `pe_final` (`C0`, `K0`).
The remaining two fields (`key`, `word`) are proved directly in ModSr2LayVisKindProjRestDone.
Every group is monotone in `C0 ≥ 0` and `K0` (`…_mono`, `N ≥ 1`), so the per-group constants
combine by `max`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Parts

/-- **The frame hypotheses** of the projected family on one instance. -/
structure Sr2lvkprFrame (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (η' : ℚ) (C0 : ℝ) (K0 : ℕ) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w) :
    Prop where
  ent : sr2lvkpEnt L W η N es ∈ sr2lvkpMenu L W
  hI : numI ≤ (incMixDims (sr2lvkpEnt L W η N es).1 (sr2lvkpEnt L W η N es).2).BC ^
    sr2lvkpT L W η N es
  hRP : 2 ^ (sr2lvkpGd L W N es).NO ≤
    (incMixDims (sr2lvkpEnt L W η N es).1 (sr2lvkpEnt L W η N es).2).AC ^ sr2lvkpT L W η N es
  hMP : sr2lvgSL numJ nP * (2 ^ (sr2lvkpGd L W N es).FO * 2 ^ sr2lvkpNKr L W η N es) ≤
    (incMixDims (sr2lvkpEnt L W η N es).1 (sr2lvkpEnt L W η N es).2).AB ^ sr2lvkpT L W η N es
  hchunk : sr2lvkpChunkBits L W η N es ≤ (sr2lvkpGd L W N es).nK

/-- **The crossing fields** of the projected family on one instance. -/
structure Sr2lvkprCross (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (η' : ℚ) (C0 : ℝ) (K0 : ℕ) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w) :
    Prop where
  sig_le : ∀ l₁ X₁ l₂ X₂, ∀ σ ∈ sr2lvkpSig L W η N es l₁ X₁ l₂ X₂, σ ≤ K0 * (Nat.log2 N + 1)
  child_R : ∀ l₁ X₁ l₂ X₂, 0 ≤ (sr2stChild S L N es (sr2lvkpSig L W η N es l₁ X₁ l₂ X₂) 0 false).R
  child_G : ∀ l₁ X₁ l₂ X₂,
    (sr2stChild S L N es (sr2lvkpSig L W η N es l₁ X₁ l₂ X₂) 0 false).G ≤
        (sr2stChild S L N es (sr2lvkpSig L W η N es l₁ X₁ l₂ X₂) 0 false).B ∧
      (sr2stChild S L N es (sr2lvkpSig L W η N es l₁ X₁ l₂ X₂) 0 false).G ≤
        (sr2stChild S L N es (sr2lvkpSig L W η N es l₁ X₁ l₂ X₂) 0 false).A
  sizes : ∀ φ, (sr2lvkpFamAt S L W η N es inst π rd).pe (sr2lcDigits φ) ≤ (sr2lvkpFamAt S L W η N es inst π rd).peB → ∀ ξ, ∀ c ∈ (sr2lvkpFamAt S L W η N es inst π rd).tups φ ξ,
    let cs := sr2stChild S L N es c.sig c.pop false
    c.cI ≤ srExpSizeExact N (cs.A - cs.X + η') ∧ c.cJ ≤ srExpSizeExact N (cs.B - cs.G + η') ∧
      c.ti.capA ≤ srExpSizeExact N (cs.A + η')

/-- **The cost fields** of the projected family on one instance. -/
structure Sr2lvkprCost (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (η' : ℚ) (C0 : ℝ) (K0 : ℕ) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w) :
    Prop where
  price : ∀ φ, (sr2lvkpFamAt S L W η N es inst π rd).pe (sr2lcDigits φ) ≤ (sr2lvkpFamAt S L W η N es inst π rd).peB →
    (((sr2lvkpFamAt S L W η N es inst π rd).frame φ).nOut : ℝ) * (2 : ℝ) ^ (((((sr2lvkpFamAt S L W η N es inst π rd).frame φ).ent.2 * ((sr2lvkpFamAt S L W η N es inst π rd).frame φ).t : ℕ) : ℝ) *
      incMixPrice ((sr2lvkpFamAt S L W η N es inst π rd).frame φ).ent.1) * (2 : ℝ) ^ w ≤
    sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + η')
  tlog : ∀ φ, (sr2lvkpFamAt S L W η N es inst π rd).pe (sr2lcDigits φ) ≤ (sr2lvkpFamAt S L W η N es inst π rd).peB →
    ((sr2lvkpFamAt S L W η N es inst π rd).frame φ).ent.2 * ((sr2lvkpFamAt S L W η N es inst π rd).frame φ).t ≤ K0 * (Nat.log2 N + 1)
  tsz : ∀ φ, (sr2lvkpFamAt S L W η N es inst π rd).pe (sr2lcDigits φ) ≤ (sr2lvkpFamAt S L W η N es inst π rd).peB → ((sr2lvkpFamAt S L W η N es inst π rd).frame φ).t ≤ K0 * (Nat.log2 N + 1) ∧
    numR * numJ ≤ 2 ^ (((sr2lvkpFamAt S L W η N es inst π rd).frame φ).ent.2 * ((sr2lvkpFamAt S L W η N es inst π rd).frame φ).t * K0)
  isize : ∀ φ, (sr2lvkpFamAt S L W η N es inst π rd).pe (sr2lcDigits φ) ≤ (sr2lvkpFamAt S L W η N es inst π rd).peB →
    (((sr2lvkpFamAt S L W η N es inst π rd).frame φ).nOut : ℝ) * (incSize ((sr2lvkpFamAt S L W η N es inst π rd).frame φ).dims ((sr2lvkpFamAt S L W η N es inst π rd).frame φ).t (2 * 2 ^ w) : ℝ) ≤
    sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + η')
  work : ∀ φ, (sr2lvkpFamAt S L W η N es inst π rd).pe (sr2lcDigits φ) ≤ (sr2lvkpFamAt S L W η N es inst π rd).peB →
    (sr2lcWork inst ((sr2lvkpFamAt S L W η N es inst π rd).pv π) rd ((sr2lvkpFamAt S L W η N es inst π rd).frame φ) ((sr2lvkpFamAt S L W η N es inst π rd).tups φ sr2lcξ0).length : ℝ) ≤
    sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + η')
  sz : (sr2lvkpFamAt S L W η N es inst π rd).nd ≤ N ^ K0 ∧ (sr2lvkpFamAt S L W η N es inst π rd).rad ≤ N ^ K0 ∧ (∀ φ, (sr2lvkpFamAt S L W η N es inst π rd).pe (sr2lcDigits φ) ≤ (sr2lvkpFamAt S L W η N es inst π rd).peB →
      (((sr2lvkpFamAt S L W η N es inst π rd).frame φ).nCls ≤ N ^ K0 ∧ ((sr2lvkpFamAt S L W η N es inst π rd).frame φ).nOut ≤ N ^ K0 ∧
        ((sr2lvkpFamAt S L W η N es inst π rd).frame φ).nCls ≤ numR * (sr2lvkpFamAt S L W η N es inst π rd).nPv)) ∧ (sr2lvkpFamAt S L W η N es inst π rd).nPv ≤ N ^ K0
  cand : ∀ φ, (sr2lvkpFamAt S L W η N es inst π rd).pe (sr2lcDigits φ) ≤ (sr2lvkpFamAt S L W η N es inst π rd).peB → ∀ τ (hτ : τ < ((sr2lvkpFamAt S L W η N es inst π rd).tups φ sr2lcξ0).length),
    ((((sr2lvkpFamAt S L W η N es inst π rd).tups φ sr2lcξ0)[τ].ti.capA * ((sr2lvkpFamAt S L W η N es inst π rd).tups φ sr2lcξ0)[τ].lMass : ℕ) : ℝ) ≤
      sr2lcPow C0 K0 N η' *
        sr2stOmega N (sr2stChild S L N es (((sr2lvkpFamAt S L W η N es inst π rd).tups φ sr2lcξ0)[τ]).sig
          (((sr2lvkpFamAt S L W η N es inst π rd).tups φ sr2lcξ0)[τ]).pop false) (((sr2lvkpFamAt S L W η N es inst π rd).tups φ sr2lcξ0)[τ])

/-- **The final moment field** of the projected family on one instance, at the core's slack
`σ/4 + η'` (main-approved 2026-12-22: the projected cells lose `Θ(n/M)` bits, paid by `σ/4`). -/
structure Sr2lvkprPe (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (η' : ℚ) (C0 : ℝ) (K0 : ℕ) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w) :
    Prop where
  pe_final : ∀ φ, (sr2lvkpFamAt S L W η N es inst π rd).pe (sr2lcDigits φ) ≤ (sr2lvkpFamAt S L W η N es inst π rd).peB → ∀ p < L.np, ∀ α < L.na p,
    sr2lcMoment S L N es ((sr2lvkpFamAt S L W η N es inst π rd).tups φ sr2lcξ0) p α ≤
      sr2lcPow C0 K0 N (sr2fsF (S.st (es.map (srExchRate N))) -
        L.gain p α (es.map (srExchRate N)) + sr2LSlack / 4 + η')

end Parts

/-! ## Monotonicity in the constants -/

section Mono

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ} {N : ℕ}
  {es : List ℕ} {η' : ℚ} {C0 C1 : ℝ} {K0 K1 : ℕ} {numR numI numJ w nP : ℕ}
  {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP} {rd : Sr2lcRd numI w}

theorem sr2lvkpr_log_mono (hK : K0 ≤ K1) {x : ℕ} (h : x ≤ K0 * (Nat.log2 N + 1)) :
    x ≤ K1 * (Nat.log2 N + 1) :=
  h.trans (Nat.mul_le_mul_right _ hK)

theorem sr2lvkpr_npow_mono (hN : 1 ≤ N) (hK : K0 ≤ K1) {x : ℕ} (h : x ≤ N ^ K0) : x ≤ N ^ K1 :=
  h.trans (Nat.pow_le_pow_right hN hK)

theorem Sr2lvkprCross.mono (h : Sr2lvkprCross S L W η N es η' C0 K0 inst π rd) (hK : K0 ≤ K1) :
    Sr2lvkprCross S L W η N es η' C0 K1 inst π rd where
  sig_le l₁ X₁ l₂ X₂ σ hσ := sr2lvkpr_log_mono hK (h.sig_le l₁ X₁ l₂ X₂ σ hσ)
  child_R := h.child_R
  child_G := h.child_G
  sizes := h.sizes

theorem Sr2lvkprCost.mono (h : Sr2lvkprCost S L W η N es η' C0 K0 inst π rd) (hN : 1 ≤ N)
    (hC0 : 0 ≤ C0) (hC : C0 ≤ C1) (hK : K0 ≤ K1) :
    Sr2lvkprCost S L W η N es η' C1 K1 inst π rd where
  price φ hφ := (h.price φ hφ).trans (sr2lvkph_pow_mono hN hC hC0 hK _)
  tlog φ hφ := sr2lvkpr_log_mono hK (h.tlog φ hφ)
  tsz φ hφ := ⟨sr2lvkpr_log_mono hK (h.tsz φ hφ).1,
    (h.tsz φ hφ).2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hK))⟩
  isize φ hφ := (h.isize φ hφ).trans (sr2lvkph_pow_mono hN hC hC0 hK _)
  work φ hφ := (h.work φ hφ).trans (sr2lvkph_pow_mono hN hC hC0 hK _)
  sz := by
    obtain ⟨a, b, c, d⟩ := h.sz
    exact ⟨sr2lvkpr_npow_mono hN hK a, sr2lvkpr_npow_mono hN hK b, fun φ hφ =>
      ⟨sr2lvkpr_npow_mono hN hK (c φ hφ).1, sr2lvkpr_npow_mono hN hK (c φ hφ).2.1, (c φ hφ).2.2⟩,
      sr2lvkpr_npow_mono hN hK d⟩
  cand φ hφ τ hτ := (h.cand φ hφ τ hτ).trans (mul_le_mul_of_nonneg_right
    (sr2lvkph_pow_mono hN hC hC0 hK _) (by unfold sr2stOmega; positivity))

theorem Sr2lvkprPe.mono (h : Sr2lvkprPe S L W η N es η' C0 K0 inst π rd) (hN : 1 ≤ N)
    (hC0 : 0 ≤ C0) (hC : C0 ≤ C1) (hK : K0 ≤ K1) :
    Sr2lvkprPe S L W η N es η' C1 K1 inst π rd where
  pe_final φ hφ p hp α hα := (h.pe_final φ hφ p hp α hα).trans
    (sr2lvkph_pow_mono hN hC hC0 hK _)

end Mono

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
# Shared-rows 2.8532298: the dense visible family, frame dimensions (`ModSr2LayVisKindFamDims`)

Prefix `sr2lvkdd`. With every word unprojected, block `j`'s template is the dense factor
`(l_j, u_j, c_j) = (R_j + o_j − m_j, w_j − G_j + o_j + k_j, A_j − X_j)` of its product
`P_j = sr2lvkdProd L W j`, and the entry's dimensions are `2^{Σ_j k_j ⌊M c_j⌋}` etc.
(`sr2lvkdd_dims`; `M c_j` is an integer, `sr2lvkdd_floor_eq`). The coverage of the grouping gives
`n (mix ρ + η) + 2 nb + 4 ≤ t Σ_j k_j M ρ_j` for every rate vector `ρ ≥ 0` with `mix ρ ≥ σ`
(`sr2lvkdd_core`), whence the three dimension bounds of `sr2lvkdo_frame`:
* `sr2lvkdd_hI`: `numI ≤ BC^t`;
* `sr2lvkdd_hM`: `SL · 2^{FO + nK} ≤ AB^t`;
* `sr2lvkdd_hR`: `2^{NO} (⌊numR / 2^{MF+MO}⌋ + 1) ≤ AC^t`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Dense templates and their dimensions -/

/-- An unprojected word's factor is the dense shape of its product. -/
theorem sr2lvkdd_factor_eq (W : Sr2VisWord) (hW : W.proj = none) (s : Sr2Lists) (w d : ℚ)
    (k : ℕ) : sr2lvcFactor W s w d k =
      .dense (W.prod s w d).l (W.prod s w d).u (W.prod s w d).c k := by
  have hg : (W.prod s w d).gate = none := by simp [Sr2VisWord.prod, hW]
  unfold sr2lvcFactor
  split
  · rename_i h; rw [hg] at h; simp at h
  · rfl

/-- Dimensions of a list of dense factors. -/
theorem sr2lvkdd_mix_dims (M : ℕ) : ∀ {H : ℕ} (l u c : Fin H → ℚ) (ks : Fin H → ℕ),
    incMixDims (List.ofFn fun i => IncFactor.dense (l i) (u i) (c i) (ks i)) M =
      ⟨2 ^ ∑ i, ks i * ⌊(M : ℚ) * c i⌋₊, 2 ^ ∑ i, ks i * ⌊(M : ℚ) * u i⌋₊,
        2 ^ ∑ i, ks i * ⌊(M : ℚ) * l i⌋₊, 1, 1, 1⟩
  | 0, l, u, c, ks => by simp [incMixDims]
  | H + 1, l, u, c, ks => by
    rw [List.ofFn_succ]
    have ih := sr2lvkdd_mix_dims M (fun i => l i.succ) (fun i => u i.succ) (fun i => c i.succ)
      (fun i => ks i.succ)
    change incDimsMul (incDimsPow ((IncFactor.dense (l 0) (u 0) (c 0) (ks 0)).dims1 M)
      (IncFactor.dense (l 0) (u 0) (c 0) (ks 0)).mult) (incMixDims _ M) = _
    rw [ih]
    simp only [incDimsMul, incDimsPow, IncFactor.dims1, IncFactor.mult, Fin.sum_univ_succ,
      pow_add, ← pow_mul, one_pow, mul_one, mul_comm (ks 0)]

/-- `M q` is a natural number when `den q ∣ M`. -/
theorem sr2lvkdd_floor_eq {M : ℕ} {q : ℚ} (hq : 0 ≤ q) (hd : q.den ∣ M) :
    ((⌊(M : ℚ) * q⌋₊ : ℕ) : ℚ) = M * q := by
  obtain ⟨a, rfl⟩ := hd
  have hnum : ((q.num.toNat : ℕ) : ℚ) = q.num := by
    have : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
    exact_mod_cast this
  have e : ((q.den * a : ℕ) : ℚ) * q = ((a * q.num.toNat : ℕ) : ℚ) := by
    push_cast
    rw [hnum, ← Rat.mul_den_eq_num]
    ring
  rw [e, Nat.floor_natCast]

section Block

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)

/-- The base `M` is a multiple of every axis denominator. -/
theorem sr2lvkdd_den_dvd (j : Fin L.nb) :
    (sr2lvkdProd L W j).l.den ∣ sr2lvkdM L W ∧ (sr2lvkdProd L W j).u.den ∣ sr2lvkdM L W ∧
      (sr2lvkdProd L W j).c.den ∣ sr2lvkdM L W := by
  have h : (sr2lvkdProd L W j).l.den * (sr2lvkdProd L W j).u.den * (sr2lvkdProd L W j).c.den ∣
      sr2lvkdM L W := Finset.dvd_prod_of_mem _ (mem_univ j)
  exact ⟨(dvd_mul_of_dvd_left (dvd_mul_right _ _) _).trans h,
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _).trans h, (dvd_mul_left _ _).trans h⟩

/-- **The entry's dimensions** (all words unprojected). -/
theorem sr2lvkdd_dims (hdense : ∀ j, (W j).proj = none) (ks : Fin L.nb → ℕ) :
    incMixDims (sr2itFactors (sr2lvkdTy L W) ks) (sr2lvkdM L W) =
      ⟨2 ^ ∑ j, ks j * ⌊(sr2lvkdM L W : ℚ) * (sr2lvkdProd L W j).c⌋₊,
        2 ^ ∑ j, ks j * ⌊(sr2lvkdM L W : ℚ) * (sr2lvkdProd L W j).u⌋₊,
        2 ^ ∑ j, ks j * ⌊(sr2lvkdM L W : ℚ) * (sr2lvkdProd L W j).l⌋₊, 1, 1, 1⟩ := by
  have e : sr2itFactors (sr2lvkdTy L W) ks = List.ofFn fun j =>
      IncFactor.dense (sr2lvkdProd L W j).l (sr2lvkdProd L W j).u (sr2lvkdProd L W j).c (ks j) := by
    unfold sr2itFactors
    congr 1
    funext j
    rw [sr2lvkdTy, sr2lvkdd_factor_eq _ (hdense j)]
    simp [sr2itScale, sr2lvkdProd]
  rw [e, sr2lvkdd_mix_dims]

end Block

/-! ## 2. The coverage core -/

/-- **Coverage core**: for rates `ρ_j ≥ 0` with integer counts `cnt_j = M ρ_j` and mixed rate
`≥ σ`, `n (mix ρ + η) + 2 nb + 4 ≤ t Σ_j k_j cnt_j`. -/
theorem sr2lvkdd_core {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es))
    (hLr : (sr2lvkdK L W : ℝ) * sr2lvkdM L W ≤ sr2lvkdLr L η N)
    (ρ : Fin L.nb → ℚ) (hρ : ∀ j, 0 ≤ ρ j) (cnt : Fin L.nb → ℕ)
    (hc : ∀ j, (cnt j : ℚ) = sr2lvkdM L W * ρ j)
    (hr : sr2LSlack ≤ L.mix (sr2lvkdXs N es) ρ) :
    ((Nat.log2 N : ℕ) : ℝ) * ((L.mix (sr2lvkdXs N es) ρ + η : ℚ) : ℝ) + (2 * L.nb + 4) ≤
      ((sr2lvkdT L W η N es * ∑ j, sr2lvkdKs L W η N es j * cnt j : ℕ) : ℝ) := by
  obtain ⟨-, -, hcov, -⟩ := sr2lvkdm_group hL W hdom hLr (fun _ => 0) (fun _ => le_rfl)
  set xs := sr2lvkdXs N es
  set t := sr2lvkdT L W η N es
  set ks := sr2lvkdKs L W η N es
  set M := sr2lvkdM L W
  set Lr := sr2lvkdLr L η N
  -- `Lr · mix ρ ≤ t Σ k_j cnt_j`
  have h1 : Lr * ((L.mix xs ρ : ℚ) : ℝ) ≤ ((t * ∑ j, ks j * cnt j : ℕ) : ℝ) := by
    unfold Sr2LaySpec.mix
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj := mul_le_mul_of_nonneg_right (hcov j) (by exact_mod_cast hρ j : (0 : ℝ) ≤ ρ j)
    have hcj : (cnt j : ℝ) = M * ρ j := by exact_mod_cast hc j
    push_cast at hj
    rw [hcj]
    nlinarith
  refine le_trans ?_ h1
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  set r := L.mix xs ρ
  set n : ℕ := Nat.log2 N
  have hq : 1 ≤ r / sr2LSlack := by rw [le_div_iff₀ hσ]; linarith
  have hLr_eq : Lr * (r : ℝ) = (((n : ℚ) * r + ((n : ℚ) * η + (2 * L.nb + 4)) * (r / sr2LSlack) : ℚ) : ℝ) := by
    simp only [Lr, sr2lvkdLr, ← Rat.cast_mul]
    congr 1
    field_simp
    ring
  rw [hLr_eq]
  have hnη : (0 : ℚ) ≤ n * η := mul_nonneg (Nat.cast_nonneg _) hη
  have key : (n : ℚ) * (r + η) + (2 * L.nb + 4) ≤
      (n : ℚ) * r + ((n : ℚ) * η + (2 * L.nb + 4)) * (r / sr2LSlack) := by
    have h0 : (0 : ℚ) ≤ (n : ℚ) * η + (2 * L.nb + 4) := by positivity
    nlinarith
  have := (Rat.cast_le (K := ℝ)).mpr key
  push_cast at this ⊢
  linarith

/-! ## 3. Mixtures -/

theorem sr2lvkdd_mix_sub (L : Sr2LaySpec) (xs : List ℚ) (f g : Fin L.nb → ℚ) :
    L.mix xs f - L.mix xs g = L.mix xs fun j => f j - g j := by
  unfold Sr2LaySpec.mix
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sr2lvkdd_mix_add (L : Sr2LaySpec) (xs : List ℚ) (f g : Fin L.nb → ℚ) :
    L.mix xs f + L.mix xs g = L.mix xs fun j => f j + g j := by
  unfold Sr2LaySpec.mix
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sr2lvkdd_mix_ge {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {xs : List ℚ}
    (hdom : S.dom xs) (ρ : Fin L.nb → ℚ) {c : ℚ} (hc : ∀ j, c ≤ ρ j) : c ≤ L.mix xs ρ := by
  unfold Sr2LaySpec.mix
  calc c = ∑ j, L.lam xs j * c := by rw [← Finset.sum_mul, hL.lam_sum xs hdom, one_mul]
    _ ≤ ∑ j, L.lam xs j * ρ j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc j) (hL.lam_nonneg xs hdom j)

/-- `Σ_j ⌊λ_j a_j n⌋ ≤ n · mix a` for `a ≥ 0`. -/
theorem sr2lvkdd_floor_sum_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {xs : List ℚ} (hdom : S.dom xs) (n : ℕ) (a : Fin L.nb → ℚ) (ha : ∀ j, 0 ≤ a j) :
    ((∑ j, ⌊L.lam xs j * a j * (n : ℚ)⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) * ((L.mix xs a : ℚ) : ℝ) := by
  have h : ((∑ j, ⌊L.lam xs j * a j * (n : ℚ)⌋₊ : ℕ) : ℚ) ≤ (n : ℚ) * L.mix xs a := by
    push_cast
    unfold Sr2LaySpec.mix
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => (Nat.floor_le ?_).trans (le_of_eq (by ring))
    exact mul_nonneg (mul_nonneg (hL.lam_nonneg xs hdom j) (ha j)) (Nat.cast_nonneg _)
  exact_mod_cast h

/-- `n · mix a − nb ≤ Σ_j ⌊λ_j a_j n⌋`. -/
theorem sr2lvkdd_floor_sum_ge (L : Sr2LaySpec) (xs : List ℚ) (n : ℕ) (a : Fin L.nb → ℚ) :
    (n : ℝ) * ((L.mix xs a : ℚ) : ℝ) - L.nb ≤ ((∑ j, ⌊L.lam xs j * a j * (n : ℚ)⌋₊ : ℕ) : ℝ) := by
  have h : (n : ℚ) * L.mix xs a - L.nb ≤ ((∑ j, ⌊L.lam xs j * a j * (n : ℚ)⌋₊ : ℕ) : ℚ) := by
    push_cast
    unfold Sr2LaySpec.mix
    rw [Finset.mul_sum]
    have : (L.nb : ℚ) = ∑ _j : Fin L.nb, (1 : ℚ) := by simp
    rw [this, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have := Nat.lt_floor_add_one (L.lam xs j * a j * (n : ℚ))
    linarith
  exact_mod_cast h

/-! ## 4. The three dimension bounds -/

section Axes

variable {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
  (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
include hW

theorem sr2lvkdd_u (j : Fin L.nb) : sr2LSlack ≤ (sr2lvkdProd L W j).u := (hW j).product.u_pos

theorem sr2lvkdd_c (j : Fin L.nb) : sr2LSlack ≤ (sr2lvkdProd L W j).c := by
  have h1 : sr2LSlack ≤ (sr2lvkdProd L W j).u := (hW j).product.u_pos
  have h2 : sr2LSlack ≤ (sr2lvkdProd L W j).c - (sr2lvkdProd L W j).u := (hW j).product.u_lt_c
  linarith [sr2LSlack_pos]

theorem sr2lvkdd_l (j : Fin L.nb) : sr2LSlack ≤ (sr2lvkdProd L W j).l := by
  have h1 : sr2LSlack ≤ (sr2lvkdProd L W j).u := (hW j).product.u_pos
  have h2 : sr2LSlack ≤ (sr2lvkdProd L W j).l - (sr2lvkdProd L W j).u := (hW j).product.u_lt_l
  linarith [sr2LSlack_pos]

end Axes

/-- The entry's dimension record. -/
theorem sr2lvkdd_ent_dims (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (hdense : ∀ j, (W j).proj = none) (η : ℚ) (N : ℕ) (es : List ℕ) :
    incMixDims (sr2lvkdEnt L W η N es).1 (sr2lvkdEnt L W η N es).2 =
      ⟨2 ^ ∑ j, sr2lvkdKs L W η N es j * ⌊(sr2lvkdM L W : ℚ) * (sr2lvkdProd L W j).c⌋₊,
        2 ^ ∑ j, sr2lvkdKs L W η N es j * ⌊(sr2lvkdM L W : ℚ) * (sr2lvkdProd L W j).u⌋₊,
        2 ^ ∑ j, sr2lvkdKs L W η N es j * ⌊(sr2lvkdM L W : ℚ) * (sr2lvkdProd L W j).l⌋₊,
        1, 1, 1⟩ :=
  sr2lvkdd_dims L W hdense _

section Dims

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
  {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
  (hdense : ∀ j, (W j).proj = none) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
  (hdom : S.dom (sr2lvkdXs N es))
  (hLr : (sr2lvkdK L W : ℝ) * sr2lvkdM L W ≤ sr2lvkdLr L η N)
include hL hW hdense hη hdom hLr

omit hW hdense in
/-- The axis exponent of the entry: `n (mix ax + η) + 2 nb + 4 ≤ t Σ_j k_j ⌊M ax_j⌋`. -/
theorem sr2lvkdd_axis (ax : Sr2ProductRec → ℚ) (hax : ∀ j, sr2LSlack ≤ ax (sr2lvkdProd L W j))
    (hden : ∀ j, (ax (sr2lvkdProd L W j)).den ∣ sr2lvkdM L W) :
    ((Nat.log2 N : ℕ) : ℝ) * ((L.mix (sr2lvkdXs N es) (fun j => ax (sr2lvkdProd L W j)) + η : ℚ) : ℝ)
        + (2 * L.nb + 4) ≤
      ((∑ j, sr2lvkdKs L W η N es j * ⌊(sr2lvkdM L W : ℚ) * ax (sr2lvkdProd L W j)⌋₊) *
        sr2lvkdT L W η N es : ℕ) := by
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have := sr2lvkdd_core hL W hη hdom hLr (fun j => ax (sr2lvkdProd L W j))
    (fun j => hσ.le.trans (hax j)) _
    (fun j => sr2lvkdd_floor_eq (hσ.le.trans (hax j)) (hden j))
    (sr2lvkdd_mix_ge hL hdom _ hax)
  rw [mul_comm (∑ j, _)]
  exact this

/-- **`numI ≤ BC^t`.** -/
theorem sr2lvkdd_hI {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    (hsz : Sr2SizeEta N (S.st (sr2lvkdXs N es)) η inst) :
    numI ≤ (incMixDims (sr2lvkdEnt L W η N es).1 (sr2lvkdEnt L W η N es).2).BC ^
      sr2lvkdT L W η N es := by
  refine hsz.2.1.trans ?_
  rw [sr2lvkdd_ent_dims L W hdense, ← pow_mul]
  unfold srExpSizeExact
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have hmix : (S.st (sr2lvkdXs N es)).A - (S.st (sr2lvkdXs N es)).X =
      L.mix (sr2lvkdXs N es) (fun j => (sr2lvkdProd L W j).c) := by
    rw [hL.st _ hdom]
    exact sr2lvkdd_mix_sub L _ _ _
  rw [hmix]
  have hax := sr2lvkdd_axis hL hη hdom hLr Sr2ProductRec.c (sr2lvkdd_c hW)
    (fun j => (sr2lvkdd_den_dvd L W j).2.2)
  have h0 : (0 : ℚ) ≤ L.mix (sr2lvkdXs N es) (fun j => (sr2lvkdProd L W j).c) + η := by
    have := sr2lvkdd_mix_ge hL hdom _ (sr2lvkdd_c hW); linarith [sr2LSlack_pos]
  have h1 := srDyadicExpExact_le_mul (Nat.log2 N) h0
  have : ((srDyadicExpExact (Nat.log2 N)
      (L.mix (sr2lvkdXs N es) (fun j => (sr2lvkdProd L W j).c) + η) : ℕ) : ℝ) ≤
      ((∑ j, sr2lvkdKs L W η N es j * ⌊(sr2lvkdM L W : ℚ) * (sr2lvkdProd L W j).c⌋₊) *
        sr2lvkdT L W η N es : ℕ) := by
    refine h1.trans (le_trans ?_ hax); simp only [Sr2ProductRec.c]; push_cast; linarith
  exact_mod_cast this

omit hL hdense hη hdom hLr in
/-- `L.k` is the mixture of the word key rates. -/
theorem sr2lvkdd_k (xs : List ℚ) : L.k xs = L.mix xs (fun j => (W j).k) := by
  unfold Sr2LaySpec.k
  congr 1
  funext j
  exact (hW j).key

include hset in
/-- **`SL · 2^{FO + nK} ≤ AB^t`.** -/
theorem sr2lvkdd_hM {numJ nP SLOTS : ℕ} (hJ : numJ ≤ nP * SLOTS) (hS0 : 0 < SLOTS)
    (hS : SLOTS ≤ srExpSizeExact N (S.w (sr2lvkdXs N es) - (S.st (sr2lvkdXs N es)).G + η)) :
    sr2lvgSL numJ nP * 2 ^ ((sr2lvkdGeoOf L W N es).FO + (sr2lvkdGeoOf L W N es).nK) ≤
      (incMixDims (sr2lvkdEnt L W η N es).1 (sr2lvkdEnt L W η N es).2).AB ^
        sr2lvkdT L W η N es := by
  set xs := sr2lvkdXs N es
  set n := Nat.log2 N
  obtain ⟨_, _, _, hinv⟩ := hset xs hdom
  set E := srDyadicExpExact n (S.w xs - (S.st xs).G + η)
  have hSL : sr2lvgSL numJ nP ≤ 2 ^ (E + 1) := by
    unfold sr2lvgSL
    have h1 : numJ / nP ≤ SLOTS := Nat.div_le_of_le_mul hJ
    have h2 : SLOTS ≤ 2 ^ E := hS
    rw [pow_succ]; omega
  rw [sr2lvkdd_ent_dims L W hdense, ← pow_mul]
  refine (Nat.mul_le_mul_right _ hSL).trans ?_
  rw [← pow_add]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have hax := sr2lvkdd_axis hL hη hdom hLr Sr2ProductRec.u (sr2lvkdd_u hW)
    (fun j => (sr2lvkdd_den_dvd L W j).2.1)
  have hG := hinv.G_lt
  have hk0 := hinv.k_pos
  have h0 : (0 : ℚ) ≤ S.w xs - (S.st xs).G + η := by linarith
  have hE := srDyadicExpExact_le_mul n h0
  have hFO := sr2lvkdd_floor_sum_le hL hdom n (fun j => (W j).o) fun j => by
    rcases (hW j).o_pos with h | h
    · rw [h]
    · linarith [sr2LSlack_pos]
  have hnK : ((⌊L.k xs * (n : ℚ)⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) * ((L.k xs : ℚ) : ℝ) := by
    have : ((⌊L.k xs * (n : ℚ)⌋₊ : ℕ) : ℚ) ≤ n * L.k xs := by
      rw [mul_comm]; exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (by linarith [sr2LSlack_pos]))
    exact_mod_cast this
  have hmix : S.w xs - (S.st xs).G + L.mix xs (fun j => (W j).o) + L.k xs =
      L.mix xs (fun j => (sr2lvkdProd L W j).u) := by
    rw [sr2lvkdd_k hW, hL.w _ hdom, hL.st _ hdom]
    simp only [Sr2LaySpec.mix, Sr2LaySpec.st, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [sr2lvkdProd, Sr2VisWord.prod, Sr2ProductRec.u]
    ring
  have hmixR := congrArg (Rat.cast (K := ℝ)) hmix
  have : ((E + 1 + ((sr2lvkdGeoOf L W N es).FO + (sr2lvkdGeoOf L W N es).nK) : ℕ) : ℝ) ≤
      ((∑ j, sr2lvkdKs L W η N es j * ⌊(sr2lvkdM L W : ℚ) * (sr2lvkdProd L W j).u⌋₊) *
        sr2lvkdT L W η N es : ℕ) := by
    refine le_trans ?_ hax
    simp only [Sr2lvkdGeo.FO, sr2lvkdGeoOf]
    push_cast at hE hFO hnK hmixR ⊢
    have hnb : (0 : ℝ) ≤ L.nb := Nat.cast_nonneg _
    nlinarith
  exact_mod_cast this

/-- **`2^{NO} (⌊numR / 2^{MF+MO}⌋ + 1) ≤ AC^t`.** -/
theorem sr2lvkdd_hR {numR : ℕ}
    (hR : numR ≤ srExpSizeExact N ((S.st (sr2lvkdXs N es)).R + η)) :
    2 ^ (sr2lvkdGeoOf L W N es).NO *
        (numR / 2 ^ ((sr2lvkdGeoOf L W N es).NF - (sr2lvkdGeoOf L W N es).FF +
          ((sr2lvkdGeoOf L W N es).NO - (sr2lvkdGeoOf L W N es).FO)) + 1) ≤
      (incMixDims (sr2lvkdEnt L W η N es).1 (sr2lvkdEnt L W η N es).2).AC ^
        sr2lvkdT L W η N es := by
  set xs := sr2lvkdXs N es
  set n := Nat.log2 N
  set G := sr2lvkdGeoOf L W N es
  have hNF : G.NF - G.FF = ∑ j, G.mF j := by
    simp only [Sr2lvkdGeo.NF, Sr2lvkdGeo.FF, Sr2lvkdGeo.wF, Finset.sum_add_distrib]; omega
  have hNO : G.NO - G.FO = ∑ j, G.mO j := by
    simp only [Sr2lvkdGeo.NO, Sr2lvkdGeo.FO, Sr2lvkdGeo.wO, Finset.sum_add_distrib]; omega
  have hNO' : G.NO = ∑ j, G.mO j + ∑ j, G.fO j := by
    simp only [Sr2lvkdGeo.NO, Sr2lvkdGeo.wO, Finset.sum_add_distrib]
  rw [hNF, hNO]
  set a := ∑ j, G.mF j + ∑ j, G.mO j
  set E := srDyadicExpExact n ((S.st xs).R + η)
  have hdiv : numR / 2 ^ a + 1 ≤ 2 ^ (E - a + 1) := by
    have hR' : numR ≤ 2 ^ E := hR
    have h1 : numR ≤ 2 ^ a * 2 ^ (E - a) := by
      rw [← pow_add]
      exact hR'.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 := Nat.div_le_of_le_mul h1
    have h3 : 1 ≤ 2 ^ (E - a) := Nat.one_le_two_pow
    rw [pow_succ]; omega
  rw [sr2lvkdd_ent_dims L W hdense, ← pow_mul]
  refine (Nat.mul_le_mul_left _ hdiv).trans ?_
  rw [← pow_add]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have hax := sr2lvkdd_axis hL hη hdom hLr Sr2ProductRec.l (sr2lvkdd_l hW)
    (fun j => (sr2lvkdd_den_dvd L W j).1)
  have hσ := sr2LSlack_pos
  have hRm : ∀ j, 0 ≤ (L.blk j).s.R - (W j).m := fun j => by linarith [(hW j).n_pos]
  have hm : ∀ j, 0 ≤ (W j).m := fun j => by linarith [(hW j).m_pos]
  have ho : ∀ j, 0 ≤ (W j).o := fun j => by
    rcases (hW j).o_pos with h | h
    · rw [h]
    · linarith
  have hRmix : (S.st xs).R = L.mix xs (fun j => (W j).m) +
      L.mix xs (fun j => (L.blk j).s.R - (W j).m) := by
    rw [hL.st _ hdom, sr2lvkdd_mix_add]
    simp only [Sr2LaySpec.st]
    congr 1; funext j; ring
  have hlmix : L.mix xs (fun j => (sr2lvkdProd L W j).l) =
      L.mix xs (fun j => (L.blk j).s.R - (W j).m) + L.mix xs (fun j => (W j).o) := by
    rw [sr2lvkdd_mix_add]
    congr 1; funext j
    simp only [sr2lvkdProd, Sr2VisWord.prod, Sr2ProductRec.l]
    ring
  have hR0 : (0 : ℚ) ≤ (S.st xs).R + η := by
    have := sr2lvkdd_mix_ge hL hdom _ hm
    have := sr2lvkdd_mix_ge hL hdom _ hRm
    linarith
  have hE := srDyadicExpExact_le_mul n hR0
  have hmO := sr2lvkdd_floor_sum_le hL hdom n _ hRm
  have hfO := sr2lvkdd_floor_sum_le hL hdom n _ ho
  have hmF := sr2lvkdd_floor_sum_ge L xs n (fun j => (W j).m)
  have hmO' := sr2lvkdd_floor_sum_ge L xs n (fun j => (L.blk j).s.R - (W j).m)
  have hRmixR := congrArg (Rat.cast (K := ℝ)) hRmix
  have hlmixR := congrArg (Rat.cast (K := ℝ)) hlmix
  have hsub : ((E - a : ℕ) : ℝ) ≤ max 0 ((E : ℝ) - a) := by
    rcases le_total E a with h | h
    · rw [Nat.sub_eq_zero_of_le h]; simp
    · rw [Nat.cast_sub h]; exact le_max_right _ _
  have hnη : (0 : ℝ) ≤ (n : ℝ) * (η : ℝ) := mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hη)
  have : ((G.NO + (E - a + 1) : ℕ) : ℝ) ≤
      ((∑ j, sr2lvkdKs L W η N es j * ⌊(sr2lvkdM L W : ℚ) * (sr2lvkdProd L W j).l⌋₊) *
        sr2lvkdT L W η N es : ℕ) := by
    refine le_trans ?_ hax
    rw [hNO']
    have hmF' : ((∑ j, G.mF j : ℕ) : ℝ) = ((∑ j, ⌊L.lam xs j * (W j).m * (n : ℚ)⌋₊ : ℕ) : ℝ) := rfl
    have hmO'' : ((∑ j, G.mO j : ℕ) : ℝ) =
        ((∑ j, ⌊L.lam xs j * ((L.blk j).s.R - (W j).m) * (n : ℚ)⌋₊ : ℕ) : ℝ) := rfl
    have hfO' : ((∑ j, G.fO j : ℕ) : ℝ) = ((∑ j, ⌊L.lam xs j * (W j).o * (n : ℚ)⌋₊ : ℕ) : ℝ) := rfl
    have ha : (a : ℝ) = ((∑ j, G.mF j : ℕ) : ℝ) + ((∑ j, G.mO j : ℕ) : ℝ) := by
      simp only [a]; push_cast; rfl
    push_cast at hE hmO hfO hmF hmO' hRmixR hlmixR hsub ha hmF' hmO'' hfO' ⊢
    have hnb : (0 : ℝ) ≤ L.nb := Nat.cast_nonneg _
    rcases le_total ((E : ℝ) - a) 0 with h | h
    · rw [max_eq_left h] at hsub
      nlinarith
    · rw [max_eq_right h] at hsub
      nlinarith
  exact_mod_cast this

end Dims

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: grouping and the menu entry of the projected family (`ModSr2LayVisKindProjRestFrame`)

Prefix `sr2lvkprf`. The projected copies are the grouping `sr2lvkpg_group` of the weights
`lam_j = λ_j c'_j` (`c'_j = A_j − X_j` for projected blocks, `1` otherwise), whose sum is at
least `σ` (every `c'_j ≥ σ`). Hence, once `K · MB ≤ σ log₂ N`:
* `sr2lvkprf_group`: `t > 0`, `ks_j ≤ B = 2K + nb`, coverage `lam_j Lr ≤ t ks_j MB`, and the
  cost line;
* `sr2lvkprf_ent`: the `ent` field (the entry is on the menu `sr2lvkpMenu`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- `σ ≤ A_j − X_j` for every block. -/
theorem sr2lvkprf_c_ge {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) (j : Fin L.nb) :
    sr2LSlack ≤ (L.blk j).s.A - (L.blk j).s.X :=
  sr2lvkdd_c hW j

/-- The copy multiplier `c'_j` is at least `σ`. -/
theorem sr2lvkprf_mult_ge {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) (j : Fin L.nb) :
    sr2LSlack ≤ (if sr2lvkpIsP L W j.val then (L.blk j).s.A - (L.blk j).s.X else 1) := by
  split
  · exact sr2lvkprf_c_ge hW j
  · sr2_slack

theorem sr2lvkprf_lam_nonneg {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es)) (j : Fin L.nb) :
    0 ≤ sr2lvkpLam L W N es j :=
  mul_nonneg (hL.lam_nonneg _ hdom j) (sr2LSlack_pos.le.trans (sr2lvkprf_mult_ge hW j))

/-- `Σ lam ≥ σ`. -/
theorem sr2lvkprf_sum_ge {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es)) :
    sr2LSlack ≤ ∑ j, sr2lvkpLam L W N es j := by
  calc sr2LSlack = ∑ j, L.lam (sr2lvkdXs N es) j * sr2LSlack := by
        rw [← Finset.sum_mul, hL.lam_sum _ hdom, one_mul]
    _ ≤ ∑ j, sr2lvkpLam L W N es j := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (sr2lvkprf_mult_ge hW j) (hL.lam_nonneg _ hdom j)

/-- `log₂ N ≤ Lr` for `η ≥ 0`. -/
theorem sr2lvkprf_Lr_ge (L : Sr2LaySpec) {η : ℚ} (hη : 0 ≤ η) (N : ℕ) :
    ((Nat.log2 N : ℕ) : ℝ) ≤ sr2lvkdLr L η N := by
  unfold sr2lvkdLr
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have h : ((Nat.log2 N : ℕ) : ℚ) ≤
      (Nat.log2 N : ℚ) * (1 + η / sr2LSlack) + (2 * L.nb + 4) / sr2LSlack := by
    have h1 : 0 ≤ η / sr2LSlack := div_nonneg hη hσ.le
    have h2 : (0 : ℚ) ≤ (2 * L.nb + 4) / sr2LSlack := by positivity
    have h3 : (0 : ℚ) ≤ (Nat.log2 N : ℚ) := Nat.cast_nonneg _
    nlinarith
  exact_mod_cast h

/-- **The grouping of the projected copies.** -/
theorem sr2lvkprf_group {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))
    (hN : ((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℝ) ≤ (sr2LSlack : ℝ) * (Nat.log2 N : ℕ))
    (c : Fin L.nb → ℝ) (hc : ∀ j, 0 ≤ c j) :
    0 < sr2lvkpT L W η N es ∧ (∀ j, sr2lvkpKs L W η N es j ≤ sr2lvkdB L W) ∧
      (∀ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ) * sr2lvkdLr L η N ≤
        ((sr2lvkpT L W η N es * sr2lvkpKs L W η N es j * sr2lvkpMB L W : ℕ) : ℝ)) ∧
      (sr2lvkpMB L W : ℝ) * (sr2lvkpT L W η N es * ∑ j, (sr2lvkpKs L W η N es j : ℝ) * c j) ≤
        sr2lvkdLr L η N * ∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ) * c j +
          (∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ)) * sr2lvkdLr L η N / sr2lvkdK L W *
            ∑ j, c j +
          sr2lvkpMB L W * (1 + L.nb / sr2lvkdK L W) * ∑ j, c j := by
  have hlam : ∀ j, (0 : ℝ) ≤ ((sr2lvkpLam L W N es j : ℚ) : ℝ) := fun j => by
    exact_mod_cast sr2lvkprf_lam_nonneg hL hW hdom j
  have hsum := sr2lvkprf_sum_ge hL hW hdom (N := N) (es := es)
  have hsumR : (sr2LSlack : ℝ) ≤ ∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ) := by
    rw [← Rat.cast_sum]; exact_mod_cast hsum
  have hσ : (0 : ℝ) < (sr2LSlack : ℝ) := by exact_mod_cast sr2LSlack_pos
  have hMB : 0 < sr2lvkpMB L W := by
    unfold sr2lvkpMB; exact Nat.mul_pos (sr2lvkpb_M0_pos L W) (by positivity)
  have hLr := sr2lvkprf_Lr_ge L hη N
  have hLr' : ((sr2lvkdK L W : ℕ) : ℝ) * (sr2lvkpMB L W : ℕ) ≤
      (∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ)) * sr2lvkdLr L η N := by
    have h0 : (0 : ℝ) ≤ ((Nat.log2 N : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at hN
    calc _ ≤ (sr2LSlack : ℝ) * (Nat.log2 N : ℕ) := by exact_mod_cast hN
      _ ≤ _ := mul_le_mul hsumR hLr h0 (hσ.le.trans hsumR)
  exact sr2lvkpg_group _ hlam (hσ.trans_le hsumR) rfl hMB (sr2lvkdm_K_pos L W) hLr' c hc

/-- **The `ent` field**: the entry of an instance is on the projected menu. -/
theorem sr2lvkprf_ent {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))
    (hN : ((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℝ) ≤ (sr2LSlack : ℝ) * (Nat.log2 N : ℕ)) :
    sr2lvkpEnt L W η N es ∈ sr2lvkpMenu L W :=
  sr2itMenu_mem _ _ (sr2lvkprf_group hL hW hη hdom hN (fun _ => 0) (fun _ => le_rfl)).2.1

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
# Shared-rows 2.8532298: frame dimensions of the projected family (`ModSr2LayVisKindProjRestDims`)

Prefix `sr2lvkprd`. The entry `sr2lvkpEnt` mixes dense templates (unprojected blocks:
`(l, u, c) = (R − m + o, w − G + o + k, A − X)`) and sparse projected templates
(`BC = 2^M`, `AB = 2^{M (w − G + k − y)/c}`, `AC = 1`, `sr2lvkpd_dims1`). At the projected base
`MB` (a multiple of the dense base and of the sparse-axis denominators `sr2lvkpDp`) all these
exponents are exact. Each component of the entry is `2^{Σ_j ks_j e_j}` (`sr2lvkprd_ent_comp`),
and the coverage `lam_j Lr ≤ t ks_j MB` of the grouping gives
`Lr · Σ_j lam_j q_j ≤ t Σ_j ks_j e_j` for exact exponents `e_j = MB q_j` (`sr2lvkprd_cov`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- Components of a list of factors: products of the copies' components. -/
theorem sr2lvkprd_mix (M : ℕ) : ∀ {H : ℕ} (fs : Fin H → IncFactor),
    incMixDims (List.ofFn fs) M =
      ⟨∏ i, ((fs i).dims1 M).BC ^ (fs i).mult, ∏ i, ((fs i).dims1 M).AB ^ (fs i).mult,
        ∏ i, ((fs i).dims1 M).AC ^ (fs i).mult, ∏ i, ((fs i).dims1 M).ACU ^ (fs i).mult,
        ∏ i, ((fs i).dims1 M).ABU ^ (fs i).mult, ∏ i, ((fs i).dims1 M).CU ^ (fs i).mult⟩
  | 0, fs => by simp [incMixDims]
  | H + 1, fs => by
    rw [List.ofFn_succ]
    have ih := sr2lvkprd_mix M (fun i => fs i.succ)
    change incDimsMul (incDimsPow ((fs 0).dims1 M) (fs 0).mult) (incMixDims _ M) = _
    rw [ih]
    simp only [incDimsMul, incDimsPow, Fin.prod_univ_succ]

section Blocks

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)

/-- An unprojected (dense-template) block's template is its dense product shape. -/
theorem sr2lvkprd_ty_dense (j : Fin L.nb) (h : sr2lvkpIsP L W j.val = false) :
    sr2lvkdTy L W j = .dense (sr2lvkdProd L W j).l (sr2lvkdProd L W j).u
      (sr2lvkdProd L W j).c 1 := by
  unfold sr2lvkpIsP at h
  rw [dif_pos j.2] at h
  simp only [Fin.eta] at h
  revert h
  unfold sr2lvkdTy sr2lvcFactor
  split <;> simp [sr2lvkpIsPF, sr2lvkdProd]

/-- `MB` is a multiple of the dense base. -/
theorem sr2lvkprd_dvd_M : sr2lvkdM L W ∣ sr2lvkpMB L W := by
  unfold sr2lvkpMB sr2lvkpM0
  exact Dvd.dvd.mul_right (Dvd.intro _ rfl) _

/-- `MB` is a multiple of the sparse-axis denominators of every block. -/
theorem sr2lvkprd_dvd_Dp (j : Fin L.nb) :
    ((sr2lvkpProjYA L W j.val).1 / sr2lvkpCq L j.val).den ∣ sr2lvkpMB L W ∧
      (((L.blk j).w - (L.blk j).s.G + (W j).k - (sr2lvkpProjYA L W j.val).1) /
        sr2lvkpCq L j.val).den ∣ sr2lvkpMB L W := by
  have h : ((sr2lvkpProjYA L W j.val).1 / sr2lvkpCq L j.val).den *
      (((L.blk j).w - (L.blk j).s.G + (W j).k - (sr2lvkpProjYA L W j.val).1) /
        sr2lvkpCq L j.val).den ∣ sr2lvkpMB L W := by
    refine (Finset.dvd_prod_of_mem (fun i : Fin L.nb =>
      ((sr2lvkpProjYA L W i.val).1 / sr2lvkpCq L i.val).den *
        (((L.blk i).w - (L.blk i).s.G + (W i).k - (sr2lvkpProjYA L W i.val).1) /
          sr2lvkpCq L i.val).den) (mem_univ j)).trans ?_
    unfold sr2lvkpMB sr2lvkpM0
    exact Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _
  exact ⟨(Dvd.intro _ rfl).trans h, (Dvd.intro_left _ rfl).trans h⟩

/-- `⌊MB q⌋ = MB q` when `den q ∣ MB`. -/
theorem sr2lvkprd_exact {q : ℚ} (hq : 0 ≤ q) (hd : q.den ∣ sr2lvkpMB L W) :
    ((⌊(sr2lvkpMB L W : ℚ) * q⌋₊ : ℕ) : ℚ) = sr2lvkpMB L W * q :=
  sr2lvkdd_floor_eq hq hd

/-- Components of the entry: `∏_j (component of template j)^{ks_j}`. -/
theorem sr2lvkprd_ent (η : ℚ) (N : ℕ) (es : List ℕ) :
    incMixDims (sr2lvkpEnt L W η N es).1 (sr2lvkpEnt L W η N es).2 =
      ⟨∏ j, ((sr2lvkdTy L W j).dims1 (sr2lvkpMB L W)).BC ^ sr2lvkpKs L W η N es j,
        ∏ j, ((sr2lvkdTy L W j).dims1 (sr2lvkpMB L W)).AB ^ sr2lvkpKs L W η N es j,
        ∏ j, ((sr2lvkdTy L W j).dims1 (sr2lvkpMB L W)).AC ^ sr2lvkpKs L W η N es j,
        ∏ j, ((sr2lvkdTy L W j).dims1 (sr2lvkpMB L W)).ACU ^ sr2lvkpKs L W η N es j,
        ∏ j, ((sr2lvkdTy L W j).dims1 (sr2lvkpMB L W)).ABU ^ sr2lvkpKs L W η N es j,
        ∏ j, ((sr2lvkdTy L W j).dims1 (sr2lvkpMB L W)).CU ^ sr2lvkpKs L W η N es j⟩ := by
  have hm : ∀ j, (sr2lvkdTy L W j).mult = 1 := fun j => sr2lvkpd_mult _ _ _ _ 1
  simp only [sr2lvkpEnt, sr2itFactors, sr2lvkprd_mix, sr2itScale_dims1, sr2itScale_mult, hm,
    mul_one]

end Blocks

/-- `(∏_j (2^{e_j})^{k_j})^t = 2^{t Σ_j k_j e_j}`. -/
theorem sr2lvkprd_pow {H : ℕ} (e k : Fin H → ℕ) (t : ℕ) :
    (∏ j, (2 ^ e j) ^ k j) ^ t = 2 ^ (t * ∑ j, k j * e j) := by
  have h : ∀ j ∈ (univ : Finset (Fin H)), (2 ^ e j) ^ k j = 2 ^ (k j * e j) := fun j _ => by
    rw [← pow_mul, mul_comm]
  rw [Finset.prod_congr rfl h, Finset.prod_pow_eq_pow_sum, ← pow_mul, mul_comm]


/-! ## Per-copy exponents -/

section Rates

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)

/-- Per-unit `BC` rate of template `j`: `1` (projected, axes divided by `c`) or `c`. -/
noncomputable def sr2lvkprdQBC (j : Fin L.nb) : ℚ :=
  if sr2lvkpIsP L W j.val then 1 else (sr2lvkdProd L W j).c

/-- Per-unit `AB` rate of template `j`: `(w − G + k − y)/c` (projected) or `u`. -/
noncomputable def sr2lvkprdQAB (j : Fin L.nb) : ℚ :=
  if sr2lvkpIsP L W j.val then
    ((L.blk j).w - (L.blk j).s.G + (W j).k - (sr2lvkpProjYA L W j.val).1) / sr2lvkpCq L j.val
  else (sr2lvkdProd L W j).u

/-- Per-unit `AC` rate of template `j`: `0` (projected) or `l`. -/
noncomputable def sr2lvkprdQAC (j : Fin L.nb) : ℚ :=
  if sr2lvkpIsP L W j.val then 0 else (sr2lvkdProd L W j).l

theorem sr2lvkprd_dimsP (M : ℕ) (j : Fin L.nb) (h : sr2lvkpIsP L W j.val = true) :
    ((sr2lvkdTy L W j).dims1 M).BC = 2 ^ ⌊(M : ℚ) * sr2lvkprdQBC L W j⌋₊ ∧
      ((sr2lvkdTy L W j).dims1 M).AB = 2 ^ ⌊(M : ℚ) * sr2lvkprdQAB L W j⌋₊ ∧
      ((sr2lvkdTy L W j).dims1 M).AC = 2 ^ ⌊(M : ℚ) * sr2lvkprdQAC L W j⌋₊ := by
  obtain ⟨b, hb, hd⟩ := sr2lvkpl_isP L W j.2 h
  simp only [Fin.eta] at hb hd
  have hD := sr2lvkpd_dims1 (W j) (L.blk j).s (L.blk j).w (L.blk j).d 1 M hb hd
  have hya := sr2lvkpl_ya L W j.2 (by simpa only [Fin.eta] using hb)
  have hcq := sr2lvkpl_cq L j.2
  simp only [Fin.eta] at hcq
  simp only [sr2lvkprdQBC, sr2lvkprdQAB, sr2lvkprdQAC, h, if_true, sr2lvkdTy, hD, hya, hcq,
    mul_one, mul_zero, Nat.floor_natCast, Nat.floor_zero, pow_zero]
  exact ⟨trivial, trivial, trivial⟩

theorem sr2lvkprd_dimsD (M : ℕ) (j : Fin L.nb) (h : sr2lvkpIsP L W j.val = false) :
    ((sr2lvkdTy L W j).dims1 M).BC = 2 ^ ⌊(M : ℚ) * sr2lvkprdQBC L W j⌋₊ ∧
      ((sr2lvkdTy L W j).dims1 M).AB = 2 ^ ⌊(M : ℚ) * sr2lvkprdQAB L W j⌋₊ ∧
      ((sr2lvkdTy L W j).dims1 M).AC = 2 ^ ⌊(M : ℚ) * sr2lvkprdQAC L W j⌋₊ := by
  rw [sr2lvkprd_ty_dense L W j h]
  simp only [sr2lvkprdQBC, sr2lvkprdQAB, sr2lvkprdQAC, h, IncFactor.dims1]
  exact ⟨rfl, rfl, rfl⟩

theorem sr2lvkprd_dims (M : ℕ) (j : Fin L.nb) :
    ((sr2lvkdTy L W j).dims1 M).BC = 2 ^ ⌊(M : ℚ) * sr2lvkprdQBC L W j⌋₊ ∧
      ((sr2lvkdTy L W j).dims1 M).AB = 2 ^ ⌊(M : ℚ) * sr2lvkprdQAB L W j⌋₊ ∧
      ((sr2lvkdTy L W j).dims1 M).AC = 2 ^ ⌊(M : ℚ) * sr2lvkprdQAC L W j⌋₊ := by
  cases h : sr2lvkpIsP L W j.val
  · exact sr2lvkprd_dimsD L W M j h
  · exact sr2lvkprd_dimsP L W M j h

end Rates

/-- **Coverage of exact exponents**: `Lr Σ_j lam_j q_j ≤ t Σ_j ks_j ⌊MB q_j⌋`. -/
theorem sr2lvkprd_cov {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))
    (hN : ((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℝ) ≤ (sr2LSlack : ℝ) * (Nat.log2 N : ℕ))
    (q : Fin L.nb → ℚ) (hq : ∀ j, 0 ≤ q j) (hd : ∀ j, (q j).den ∣ sr2lvkpMB L W) :
    sr2lvkdLr L η N * ((∑ j, sr2lvkpLam L W N es j * q j : ℚ) : ℝ) ≤
      ((sr2lvkpT L W η N es * ∑ j, sr2lvkpKs L W η N es j *
        ⌊(sr2lvkpMB L W : ℚ) * q j⌋₊ : ℕ) : ℝ) := by
  obtain ⟨-, -, hcov, -⟩ := sr2lvkprf_group hL hW hη hdom hN (fun _ => 0) (fun _ => le_rfl)
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have he : ((⌊(sr2lvkpMB L W : ℚ) * q j⌋₊ : ℕ) : ℝ) = (sr2lvkpMB L W : ℝ) * (q j : ℝ) := by
    exact_mod_cast sr2lvkprd_exact L W (hq j) (hd j)
  rw [he]
  have hj := mul_le_mul_of_nonneg_right (hcov j) (by exact_mod_cast hq j : (0 : ℝ) ≤ q j)
  push_cast at hj
  nlinarith


/-! ## The frame dimension bounds -/

section Bounds

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
  {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
  {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))
  (hN : ((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℝ) ≤ (sr2LSlack : ℝ) * (Nat.log2 N : ℕ))
include hL hW hη hdom hN

omit hL hη hdom hN in
theorem sr2lvkprd_qBC_nonneg (j : Fin L.nb) : 0 ≤ sr2lvkprdQBC L W j := by
  unfold sr2lvkprdQBC; split
  · norm_num
  · exact sr2LSlack_pos.le.trans (sr2lvkdd_c hW j)

omit hL hW hη hdom hN in
theorem sr2lvkprd_qBC_den (j : Fin L.nb) : (sr2lvkprdQBC L W j).den ∣ sr2lvkpMB L W := by
  unfold sr2lvkprdQBC; split
  · simp
  · exact (sr2lvkdd_den_dvd L W j).2.2.trans (sr2lvkprd_dvd_M L W)

omit hL hW hη hdom hN in
theorem sr2lvkprd_lamBC (N : ℕ) (es : List ℕ) (j : Fin L.nb) :
    sr2lvkpLam L W N es j * sr2lvkprdQBC L W j =
      L.lam (sr2lvkdXs N es) j * ((L.blk j).s.A - (L.blk j).s.X) := by
  unfold sr2lvkpLam sr2lvkprdQBC
  split
  · ring
  · rw [mul_one]; rfl

omit hW hη hN in
theorem sr2lvkprd_sumBC :
    ∑ j, sr2lvkpLam L W N es j * sr2lvkprdQBC L W j =
      (S.st (sr2lvkdXs N es)).A - (S.st (sr2lvkdXs N es)).X := by
  simp only [sr2lvkprd_lamBC]
  rw [hL.st _ hdom]
  simp only [Sr2LaySpec.st, Sr2LaySpec.mix, ← Finset.sum_sub_distrib, mul_sub]

/-- **`numI ≤ BC^t`.** -/
theorem sr2lvkprd_hI {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    (hsz : Sr2SizeEta N (S.st (sr2lvkdXs N es)) η inst) :
    numI ≤ (incMixDims (sr2lvkpEnt L W η N es).1 (sr2lvkpEnt L W η N es).2).BC ^
      sr2lvkpT L W η N es := by
  refine hsz.2.1.trans ?_
  have hBC : ∀ j, ((sr2lvkdTy L W j).dims1 (sr2lvkpMB L W)).BC =
      2 ^ ⌊(sr2lvkpMB L W : ℚ) * sr2lvkprdQBC L W j⌋₊ := fun j => (sr2lvkprd_dims L W _ j).1
  rw [sr2lvkprd_ent]
  simp only [hBC]
  rw [sr2lvkprd_pow]
  unfold srExpSizeExact
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have hcov := sr2lvkprd_cov hL hW hη hdom hN _ (sr2lvkprd_qBC_nonneg hW)
    (sr2lvkprd_qBC_den (W := W))
  rw [sr2lvkprd_sumBC hL hdom] at hcov
  set a := (S.st (sr2lvkdXs N es)).A - (S.st (sr2lvkdXs N es)).X
  have ha : sr2LSlack ≤ a := by
    have e : a = L.mix (sr2lvkdXs N es) fun j => (L.blk j).s.A - (L.blk j).s.X := by
      simp only [a, hL.st _ hdom, Sr2LaySpec.st, Sr2LaySpec.mix, ← Finset.sum_sub_distrib,
        mul_sub]
    rw [e]; exact sr2lvkdd_mix_ge hL hdom _ (sr2lvkprf_c_ge hW)
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have h0 : (0 : ℚ) ≤ a + η := by linarith
  have h1 := srDyadicExpExact_le_mul (Nat.log2 N) h0
  set n : ℕ := Nat.log2 N
  have key : (n : ℚ) * (a + η) ≤
      ((n : ℚ) * (1 + η / sr2LSlack) + (2 * L.nb + 4) / sr2LSlack) * a := by
    have hq : 1 ≤ a / sr2LSlack := by rw [le_div_iff₀ hσ]; linarith
    have e : (n : ℚ) * (1 + η / sr2LSlack) * a = n * a + n * η * (a / sr2LSlack) := by
      field_simp
    have h2 : (0 : ℚ) ≤ (2 * L.nb + 4) / sr2LSlack * a := by
      have : (0 : ℚ) ≤ (2 * L.nb + 4) / sr2LSlack := by positivity
      nlinarith
    have h3 : (0 : ℚ) ≤ n * η := mul_nonneg (Nat.cast_nonneg _) hη
    nlinarith
  have keyR := (Rat.cast_le (K := ℝ)).mpr key
  have hLr : sr2lvkdLr L η N * (a : ℝ) =
      ((((n : ℚ) * (1 + η / sr2LSlack) + (2 * L.nb + 4) / sr2LSlack) * a : ℚ) : ℝ) := by
    unfold sr2lvkdLr; push_cast; ring
  have : ((srDyadicExpExact n (a + η) : ℕ) : ℝ) ≤
      ((sr2lvkpT L W η N es * ∑ j, sr2lvkpKs L W η N es j *
        ⌊(sr2lvkpMB L W : ℚ) * sr2lvkprdQBC L W j⌋₊ : ℕ) : ℝ) := by
    refine h1.trans (le_trans ?_ (hLr ▸ hcov))
    push_cast at keyR ⊢
    linarith
  exact_mod_cast this


omit hL hη hdom hN in
theorem sr2lvkprd_qAC_nonneg (j : Fin L.nb) : 0 ≤ sr2lvkprdQAC L W j := by
  unfold sr2lvkprdQAC; split
  · exact le_rfl
  · exact sr2LSlack_pos.le.trans (sr2lvkdd_l hW j)

omit hL hW hη hdom hN in
theorem sr2lvkprd_qAC_den (j : Fin L.nb) : (sr2lvkprdQAC L W j).den ∣ sr2lvkpMB L W := by
  unfold sr2lvkprdQAC; split
  · simp
  · exact (sr2lvkdd_den_dvd L W j).1.trans (sr2lvkprd_dvd_M L W)

omit hN in
/-- Per block: the dense omitted widths fit into the `AC` exponent rate. -/
theorem sr2lvkprd_NO_j (j : Fin L.nb) :
    (((sr2lvkpGd L W N es).mO j + (sr2lvkpGd L W N es).fO j : ℕ) : ℝ) ≤
      sr2lvkdLr L η N * ((sr2lvkpLam L W N es j * sr2lvkprdQAC L W j : ℚ) : ℝ) := by
  cases h : sr2lvkpIsP L W j.val
  · have hm : (sr2lvkpGd L W N es).mO j =
        ⌊L.lam (sr2lvkdXs N es) j * ((L.blk j).s.R - (W j).m) * (Nat.log2 N : ℚ)⌋₊ := by
      simp [sr2lvkpGd, h, sr2lvkdGeoOf]
    have hf : (sr2lvkpGd L W N es).fO j =
        ⌊L.lam (sr2lvkdXs N es) j * (W j).o * (Nat.log2 N : ℚ)⌋₊ := by
      simp [sr2lvkpGd, h, sr2lvkdGeoOf]
    have hlam : sr2lvkpLam L W N es j = L.lam (sr2lvkdXs N es) j := by
      simp [sr2lvkpLam, h]
    have hq : sr2lvkprdQAC L W j = (L.blk j).s.R - (W j).m + (W j).o := by
      simp only [sr2lvkprdQAC, h, Bool.false_eq_true, if_false, sr2lvkdProd, Sr2VisWord.prod,
        Sr2ProductRec.l]
      ring
    rw [hm, hf, hlam, hq]
    have hlam0 := hL.lam_nonneg _ hdom j
    have hRm : 0 ≤ (L.blk j).s.R - (W j).m := by linarith [(hW j).n_pos, sr2LSlack_pos]
    have ho : 0 ≤ (W j).o := by
      rcases (hW j).o_pos with h | h
      · rw [h]
      · linarith [sr2LSlack_pos]
    have hn : (0 : ℚ) ≤ (Nat.log2 N : ℚ) := Nat.cast_nonneg _
    have h1 := Nat.floor_le (mul_nonneg (mul_nonneg hlam0 hRm) hn)
    have h2 := Nat.floor_le (mul_nonneg (mul_nonneg hlam0 ho) hn)
    have hLr := sr2lvkprf_Lr_ge L hη N
    have hx : (0 : ℝ) ≤ ((L.lam (sr2lvkdXs N es) j * ((L.blk j).s.R - (W j).m + (W j).o) : ℚ) : ℝ) := by
      have : (0 : ℚ) ≤ L.lam (sr2lvkdXs N es) j * ((L.blk j).s.R - (W j).m + (W j).o) :=
        mul_nonneg hlam0 (by linarith)
      exact_mod_cast this
    have key : (((⌊L.lam (sr2lvkdXs N es) j * ((L.blk j).s.R - (W j).m) * (Nat.log2 N : ℚ)⌋₊ +
        ⌊L.lam (sr2lvkdXs N es) j * (W j).o * (Nat.log2 N : ℚ)⌋₊ : ℕ) : ℚ)) ≤
        (Nat.log2 N : ℚ) * (L.lam (sr2lvkdXs N es) j * ((L.blk j).s.R - (W j).m + (W j).o)) := by
      push_cast; nlinarith
    have keyR := (Rat.cast_le (K := ℝ)).mpr key
    push_cast at keyR hx ⊢
    nlinarith
  · have hm : (sr2lvkpGd L W N es).mO j = 0 := by simp [sr2lvkpGd, h]
    have hf : (sr2lvkpGd L W N es).fO j = 0 := by simp [sr2lvkpGd, h]
    have hq : sr2lvkprdQAC L W j = 0 := by simp [sr2lvkprdQAC, h]
    rw [hm, hf, hq]
    simp

omit hN in
theorem sr2lvkprd_NO_le :
    ((sr2lvkpGd L W N es).NO : ℝ) ≤
      sr2lvkdLr L η N * ((∑ j, sr2lvkpLam L W N es j * sr2lvkprdQAC L W j : ℚ) : ℝ) := by
  have e : (sr2lvkpGd L W N es).NO =
      ∑ j, ((sr2lvkpGd L W N es).mO j + (sr2lvkpGd L W N es).fO j) := rfl
  rw [e]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have := sr2lvkprd_NO_j hL hW hη hdom j
  push_cast at this
  exact this

/-- **`2^{NO} ≤ AC^t`** (dense omitted sections into the dense rows). -/
theorem sr2lvkprd_hRP :
    2 ^ (sr2lvkpGd L W N es).NO ≤
      (incMixDims (sr2lvkpEnt L W η N es).1 (sr2lvkpEnt L W η N es).2).AC ^
        sr2lvkpT L W η N es := by
  have hAC : ∀ j, ((sr2lvkdTy L W j).dims1 (sr2lvkpMB L W)).AC =
      2 ^ ⌊(sr2lvkpMB L W : ℚ) * sr2lvkprdQAC L W j⌋₊ := fun j => (sr2lvkprd_dims L W _ j).2.2
  rw [sr2lvkprd_ent]
  simp only [hAC]
  rw [sr2lvkprd_pow]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  have hcov := sr2lvkprd_cov hL hW hη hdom hN _ (sr2lvkprd_qAC_nonneg hW)
    (sr2lvkprd_qAC_den (W := W))
  exact_mod_cast (sr2lvkprd_NO_le hL hW hη hdom).trans hcov

end Bounds


/-! ## Chunk bits and the middle bound -/

/-- Per-unit chunk rate of block `j`: `y/c` (projected) or `0`. -/
noncomputable def sr2lvkprdQY (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (j : Fin L.nb) : ℚ :=
  if sr2lvkpIsP L W j.val then (sr2lvkpProjYA L W j.val).1 / sr2lvkpCq L j.val else 0

/-- **The chunk bits are `⌊MB y/c⌋`** for a projected block at a large base. -/
theorem sr2lvkprd_yc_eq {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) {g : ℕ} (h : g < L.nb)
    (hP : sr2lvkpIsP L W g = true) :
    sr2lvkpYc L W g = sr2lvkpBits L W g (sr2lvkpProjYA L W g).1 := by
  obtain ⟨b, hb, hd⟩ := sr2lvkpl_isP L W h hP
  have hc := sr2lvkpl_cq_pos L W hBig h hP
  obtain ⟨-, hy, he, hoe, -, -⟩ := (hW ⟨g, h⟩).menu b hb
  have hσ : (0 : ℚ) < sr2LSlack := by sr2_slack
  have hLAB : sr2lvkpLAB L W g = _ := sr2lvkpl_lab L W h hb hd (sr2lvkpMB L W)
  have hbits : ∀ x, sr2lvkpBits L W g x = ⌊(sr2lvkpMB L W : ℚ) * (x / sr2lvkpCq L g)⌋₊ := by
    intro x; unfold sr2lvkpBits; rw [sr2lvkpl_bits L h]
  have hya := sr2lvkpl_ya L W h hb
  unfold sr2lvkpYc
  refine min_eq_left ?_
  unfold sr2lvkpFc sr2lvkpAc
  rw [hya, hbits, hbits, hLAB]
  simp only
  set M : ℚ := (sr2lvkpMB L W : ℚ)
  have hM : (0 : ℚ) ≤ M := Nat.cast_nonneg _
  have h1 := sr2lvkpl_floor_add (x := M * (((W ⟨g, h⟩).o - b.extra) / sr2lvkpCq L g))
    (y := M * (b.extra / sr2lvkpCq L g))
    (z := M * (((W ⟨g, h⟩).o - b.extra + b.extra) / sr2lvkpCq L g))
    (by apply mul_nonneg hM; apply div_nonneg <;> linarith)
    (by apply mul_nonneg hM; apply div_nonneg <;> linarith)
    (by rw [← mul_add, ← add_div])
  have h2 := sr2lvkpl_floor_add (x := M * (((W ⟨g, h⟩).o - b.extra + b.extra) / sr2lvkpCq L g))
    (y := M * (b.y / sr2lvkpCq L g)) (z := M * (((W ⟨g, h⟩).o + b.y) / sr2lvkpCq L g))
    (by apply mul_nonneg hM; apply div_nonneg <;> linarith)
    (by apply mul_nonneg hM; apply div_nonneg <;> linarith)
    (by rw [← mul_add, ← add_div]; ring_nf; exact le_rfl)
  have := min_le_right ⌊M * (((L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m + b.extra) /
    sr2lvkpCq L g)⌋₊ (⌊M * (b.extra / sr2lvkpCq L g)⌋₊ - sr2lvkpDelta L W g)
  have hδ := (hBig g h hP).1
  rw [sr2lvkpl_ya L W h hb, sr2lvkpl_bits L h] at hδ
  dsimp only at hδ
  have hδ' : sr2lvkpDelta L W g ≤ ⌊M * (b.extra / sr2lvkpCq L g)⌋₊ := hδ
  omega


section Middle

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
  {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
  {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))
  (hN : ((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℝ) ≤ (sr2LSlack : ℝ) * (Nat.log2 N : ℕ))
include hL hW hη hdom hN

omit hL hη hdom hN in
theorem sr2lvkprd_qY_nonneg (j : Fin L.nb) : 0 ≤ sr2lvkprdQY L W j := by
  unfold sr2lvkprdQY; split
  · rename_i hP
    obtain ⟨b, hb, -⟩ := sr2lvkpl_isP L W j.2 hP
    obtain ⟨-, hy, -, -, -, -⟩ := (hW ⟨j.val, j.2⟩).menu b hb
    rw [sr2lvkpl_ya L W j.2 hb, sr2lvkpl_cq L j.2]
    have := sr2lvkprf_c_ge hW ⟨j.val, j.2⟩
    exact div_nonneg (by linarith [sr2LSlack_pos]) (by linarith [sr2LSlack_pos])
  · exact le_rfl

omit hL hW hη hdom hN in
theorem sr2lvkprd_qY_den (j : Fin L.nb) : (sr2lvkprdQY L W j).den ∣ sr2lvkpMB L W := by
  unfold sr2lvkprdQY; split
  · exact (sr2lvkprd_dvd_Dp L W j).1
  · simp

omit hL hη hdom hN in
theorem sr2lvkprd_qAB_nonneg (j : Fin L.nb) : 0 ≤ sr2lvkprdQAB L W j := by
  unfold sr2lvkprdQAB; split
  · rename_i hP
    obtain ⟨b, hb, -⟩ := sr2lvkpl_isP L W j.2 hP
    simp only [Fin.eta] at hb
    obtain ⟨-, -, -, -, hky, -⟩ := (hW j).menu b hb
    have hG := (hW j).state.G_lt
    rw [sr2lvkpl_ya L W j.2 (by simpa only [Fin.eta] using hb), sr2lvkpl_cq L j.2]
    simp only [Fin.eta]
    have := sr2lvkprf_c_ge hW j
    exact div_nonneg (by linarith [sr2LSlack_pos]) (by linarith [sr2LSlack_pos])
  · exact sr2LSlack_pos.le.trans (sr2lvkdd_u hW j)

omit hL hW hη hdom hN in
theorem sr2lvkprd_qAB_den (j : Fin L.nb) : (sr2lvkprdQAB L W j).den ∣ sr2lvkpMB L W := by
  unfold sr2lvkprdQAB; split
  · exact (sr2lvkprd_dvd_Dp L W j).2
  · exact (sr2lvkdd_den_dvd L W j).2.1.trans (sr2lvkprd_dvd_M L W)

omit hL hη hdom hN in
/-- Per block: `lam (qAB + qY) = λ (w − G + k + D)`, `D = o` for dense blocks and `0` for
projected ones. -/
theorem sr2lvkprd_lamAB (j : Fin L.nb) :
    sr2lvkpLam L W N es j * (sr2lvkprdQAB L W j + sr2lvkprdQY L W j) =
      L.lam (sr2lvkdXs N es) j * ((L.blk j).w - (L.blk j).s.G + (W j).k +
        (if sr2lvkpIsP L W j.val then 0 else (W j).o)) := by
  unfold sr2lvkpLam sr2lvkprdQAB sr2lvkprdQY
  split
  · rw [sr2lvkpl_cq L j.2]
    simp only [Fin.eta]
    have hc := sr2lvkprf_c_ge hW j
    have hc0 : (L.blk j).s.A - (L.blk j).s.X ≠ 0 := by linarith [sr2LSlack_pos]
    field_simp
    ring
  · simp only [sr2lvkdProd, Sr2VisWord.prod, Sr2ProductRec.u]
    ring

omit hη hN in
theorem sr2lvkprd_sumAB :
    ∑ j, sr2lvkpLam L W N es j * (sr2lvkprdQAB L W j + sr2lvkprdQY L W j) =
      S.w (sr2lvkdXs N es) - (S.st (sr2lvkdXs N es)).G + L.k (sr2lvkdXs N es) +
        ∑ j, L.lam (sr2lvkdXs N es) j * (if sr2lvkpIsP L W j.val then 0 else (W j).o) := by
  simp only [sr2lvkprd_lamAB hW]
  rw [hL.w _ hdom, hL.st _ hdom, sr2lvkdd_k hW]
  simp only [Sr2LaySpec.st, Sr2LaySpec.mix, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

omit hη hN in
theorem sr2lvkprd_FO_le :
    ((sr2lvkpGd L W N es).FO : ℝ) ≤ (Nat.log2 N : ℝ) *
      ((∑ j, L.lam (sr2lvkdXs N es) j * (if sr2lvkpIsP L W j.val then 0 else (W j).o) : ℚ) : ℝ) := by
  have e : (sr2lvkpGd L W N es).FO = ∑ j, (sr2lvkpGd L W N es).fO j := rfl
  rw [e]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  cases h : sr2lvkpIsP L W j.val
  · have hf : (sr2lvkpGd L W N es).fO j =
        ⌊L.lam (sr2lvkdXs N es) j * (W j).o * (Nat.log2 N : ℚ)⌋₊ := by
      simp [sr2lvkpGd, h, sr2lvkdGeoOf]
    rw [hf]
    simp only [Bool.false_eq_true, if_false]
    have ho : 0 ≤ (W j).o := by
      rcases (hW j).o_pos with h | h
      · rw [h]
      · linarith [sr2LSlack_pos]
    have := Nat.floor_le (mul_nonneg (mul_nonneg (hL.lam_nonneg _ hdom j) ho)
      (Nat.cast_nonneg (Nat.log2 N) : (0 : ℚ) ≤ Nat.log2 N))
    have hR := (Rat.cast_le (K := ℝ)).mpr this
    push_cast at hR ⊢
    linarith
  · have hf : (sr2lvkpGd L W N es).fO j = 0 := by simp [sr2lvkpGd, h]
    rw [hf]; simp

end Middle


/-- **The chunk bits** `ChunkBits = t Σ_j ks_j ⌊MB qY_j⌋` at a large base. -/
theorem sr2lvkprd_CB {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) (η : ℚ) (N : ℕ) (es : List ℕ) :
    sr2lvkpChunkBits L W η N es = sr2lvkpT L W η N es *
      ∑ j, sr2lvkpKs L W η N es j * ⌊(sr2lvkpMB L W : ℚ) * sr2lvkprdQY L W j⌋₊ := by
  unfold sr2lvkpChunkBits sr2lvkpRepW
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases h : sr2lvkpIsP L W j.val
  · simp [sr2lvkprdQY, h]
  · have hk : sr2lvkpKk L W η N es j.val = sr2lvkpKs L W η N es j := by
      simp [sr2lvkpKk, j.2]
    rw [if_pos rfl, hk, sr2lvkprd_yc_eq hW hBig j.2 h]
    simp only [sr2lvkprdQY, h, if_true]
    unfold sr2lvkpBits
    rw [sr2lvkpl_bits L j.2]

section MP

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
  {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
  {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))
  (hN : ((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℝ) ≤ (sr2LSlack : ℝ) * (Nat.log2 N : ℕ))
include hL hW hη hdom hN

/-- **`SL · 2^{FO} · 2^{nKr} ≤ AB^t`** (slot, dense omitted sources and the low tag bits into
the middle), given the chunk bound. -/
theorem sr2lvkprd_hMP (hBig : sr2lvkpBig L W (sr2lvkpMB L W))
    (hchunk : sr2lvkpChunkBits L W η N es ≤ (sr2lvkpGd L W N es).nK)
    (hG : (S.st (sr2lvkdXs N es)).G < S.w (sr2lvkdXs N es))
    (hk : sr2LSlack ≤ L.k (sr2lvkdXs N es))
    {numJ nP SLOTS : ℕ} (hJ : numJ ≤ nP * SLOTS)
    (hS : SLOTS ≤ srExpSizeExact N (S.w (sr2lvkdXs N es) - (S.st (sr2lvkdXs N es)).G + η)) :
    sr2lvgSL numJ nP * (2 ^ (sr2lvkpGd L W N es).FO * 2 ^ sr2lvkpNKr L W η N es) ≤
      (incMixDims (sr2lvkpEnt L W η N es).1 (sr2lvkpEnt L W η N es).2).AB ^
        sr2lvkpT L W η N es := by
  set xs := sr2lvkdXs N es
  set n := Nat.log2 N
  set E := srDyadicExpExact n (S.w xs - (S.st xs).G + η)
  have hSL : sr2lvgSL numJ nP ≤ 2 ^ (E + 1) := by
    unfold sr2lvgSL
    have h1 : numJ / nP ≤ SLOTS := Nat.div_le_of_le_mul hJ
    have h2 : SLOTS ≤ 2 ^ E := hS
    have h3 : 1 ≤ 2 ^ E := Nat.one_le_two_pow
    rw [pow_succ]; omega
  have hAB : ∀ j, ((sr2lvkdTy L W j).dims1 (sr2lvkpMB L W)).AB =
      2 ^ ⌊(sr2lvkpMB L W : ℚ) * sr2lvkprdQAB L W j⌋₊ := fun j => (sr2lvkprd_dims L W _ j).2.1
  rw [sr2lvkprd_ent]
  simp only [hAB]
  rw [sr2lvkprd_pow]
  set R := sr2lvkpT L W η N es * ∑ j, sr2lvkpKs L W η N es j *
    ⌊(sr2lvkpMB L W : ℚ) * sr2lvkprdQAB L W j⌋₊
  have hCB := sr2lvkprd_CB hW hBig η N es
  set CB := sr2lvkpChunkBits L W η N es
  have hcovAB := sr2lvkprd_cov hL hW hη hdom hN _ (sr2lvkprd_qAB_nonneg hW)
    (sr2lvkprd_qAB_den (W := W))
  change _ ≤ ((R : ℕ) : ℝ) at hcovAB
  have hcovY := sr2lvkprd_cov hL hW hη hdom hN _ (sr2lvkprd_qY_nonneg hW)
    (sr2lvkprd_qY_den (W := W))
  rw [← hCB] at hcovY
  have hsum := sr2lvkprd_sumAB hL hW hdom (N := N) (es := es)
  have hFO := sr2lvkprd_FO_le hL hW hdom (N := N) (es := es)
  set D := ∑ j, L.lam xs j * (if sr2lvkpIsP L W j.val then 0 else (W j).o)
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => mul_nonneg (hL.lam_nonneg _ hdom j) (by
    split
    · exact le_rfl
    · rcases (hW j).o_pos with h | h
      · rw [h]
      · linarith [sr2LSlack_pos])
  set X := S.w xs - (S.st xs).G + L.k xs + D
  have hX : sr2LSlack ≤ X := by simp only [X]; linarith
  have hsplit : ∑ j, sr2lvkpLam L W N es j * sr2lvkprdQAB L W j +
      ∑ j, sr2lvkpLam L W N es j * sr2lvkprdQY L W j = X := by
    rw [← Finset.sum_add_distrib]; simp only [← mul_add]; exact hsum
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hE := srDyadicExpExact_le_mul n (show (0 : ℚ) ≤ S.w xs - (S.st xs).G + η by linarith)
  have hnK : (((sr2lvkpGd L W N es).nK : ℕ) : ℚ) ≤ n * L.k xs := by
    have e : (sr2lvkpGd L W N es).nK = ⌊L.k xs * (n : ℚ)⌋₊ := rfl
    rw [e, mul_comm]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have key : (n : ℚ) * (S.w xs - (S.st xs).G + η) + 1 + n * D + n * L.k xs ≤
      ((n : ℚ) * (1 + η / sr2LSlack) + (2 * L.nb + 4) / sr2LSlack) * X := by
    have hq : 1 ≤ X / sr2LSlack := by rw [le_div_iff₀ hσ]; linarith
    have e : ((n : ℚ) * (1 + η / sr2LSlack) + (2 * L.nb + 4) / sr2LSlack) * X =
        n * X + n * η * (X / sr2LSlack) + (2 * L.nb + 4) * (X / sr2LSlack) := by
      field_simp
    have h3 : (0 : ℚ) ≤ n * η := mul_nonneg (Nat.cast_nonneg _) hη
    have h4 : (0 : ℚ) ≤ L.nb := Nat.cast_nonneg _
    rw [e]
    simp only [X]
    nlinarith
  have keyR := (Rat.cast_le (K := ℝ)).mpr key
  have hLr : sr2lvkdLr L η N * (X : ℝ) =
      ((((n : ℚ) * (1 + η / sr2LSlack) + (2 * L.nb + 4) / sr2LSlack) * X : ℚ) : ℝ) := by
    unfold sr2lvkdLr; push_cast; ring
  have hsplitR := congrArg (Rat.cast (K := ℝ)) hsplit
  have hnKR := (Rat.cast_le (K := ℝ)).mpr hnK
  have hreal : ((E + 1 + (sr2lvkpGd L W N es).FO + (sr2lvkpGd L W N es).nK : ℕ) : ℝ) ≤
      ((R + CB : ℕ) : ℝ) := by
    push_cast at hsplitR hnKR keyR hE hcovAB hcovY ⊢
    have hm : sr2lvkdLr L η N * (X : ℝ) ≤ (R : ℝ) + (CB : ℝ) := by
      rw [← hsplitR, mul_add]; exact add_le_add hcovAB hcovY
    rw [hLr] at hm
    push_cast at hm
    nlinarith
  have hnat : E + 1 + (sr2lvkpGd L W N es).FO + (sr2lvkpGd L W N es).nK ≤ R + CB := by
    exact_mod_cast hreal
  have hNKr : sr2lvkpNKr L W η N es = (sr2lvkpGd L W N es).nK - CB := rfl
  calc sr2lvgSL numJ nP * (2 ^ (sr2lvkpGd L W N es).FO * 2 ^ sr2lvkpNKr L W η N es)
      ≤ 2 ^ (E + 1) * (2 ^ (sr2lvkpGd L W N es).FO * 2 ^ sr2lvkpNKr L W η N es) :=
        Nat.mul_le_mul_right _ hSL
    _ = 2 ^ (E + 1 + (sr2lvkpGd L W N es).FO + sr2lvkpNKr L W η N es) := by
        simp only [pow_add]; ring
    _ ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) (by rw [hNKr]; omega)

end MP


/-! ## The chunk bound -/

/-- A template's price is at least its chunk rate. -/
theorem sr2lvkprd_price_ge {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) (j : Fin L.nb) :
    ((sr2lvkprdQY L W j : ℚ) : ℝ) ≤ (sr2lvkdTy L W j).price := by
  have hl := sr2lvkdd_l hW j
  have hu := sr2lvkdd_u hW j
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  cases h : sr2lvkpIsP L W j.val
  · rw [sr2lvkprd_ty_dense L W j h]
    have hq : sr2lvkprdQY L W j = 0 := by simp [sr2lvkprdQY, h]
    rw [hq]
    simp only [IncFactor.price, Nat.cast_one, one_mul, Rat.cast_zero]
    have := (pair_le_matrixCurve ((sr2lvkdProd L W j).l : ℝ) ((sr2lvkdProd L W j).u : ℝ)
      ((sr2lvkdProd L W j).c : ℝ) (by exact_mod_cast hσ.trans_le hl)
      (by exact_mod_cast hσ.trans_le hu)
      (by exact_mod_cast hσ.trans_le (sr2lvkdd_c hW j))).1
    have h1 : (0 : ℝ) ≤ ((sr2lvkdProd L W j).l : ℝ) := by exact_mod_cast (hσ.trans_le hl).le
    have h2 : (0 : ℝ) ≤ ((sr2lvkdProd L W j).u : ℝ) := by exact_mod_cast (hσ.trans_le hu).le
    linarith
  · obtain ⟨b, hb, hd⟩ := sr2lvkpl_isP L W j.2 h
    simp only [Fin.eta] at hb hd
    obtain ⟨-, -, -, -, hky, -⟩ := (hW j).menu b hb
    have hG := (hW j).state.G_lt
    have ho : 0 ≤ (W j).o := by
      rcases (hW j).o_pos with h | h
      · rw [h]
      · linarith
    have hT : sr2lvkdTy L W j = .sparse ((sr2lvkdProd L W j).axes
        ⟨(L.blk j).s.R - (W j).m + (W j).o, (W j).o + b.y, (W j).o - b.extra, b.fan⟩) 1 :=
      sr2lvkpd_factor (W j) (L.blk j).s (L.blk j).w (L.blk j).d 1 hb hd
    have hgate := sr2lvkpd_gate (W j) (L.blk j).s (L.blk j).w (L.blk j).d hb
    have hV : ((sr2lvkdProd L W j).axes
        ⟨(L.blk j).s.R - (W j).m + (W j).o, (W j).o + b.y, (W j).o - b.extra, b.fan⟩).Valid := by
      rcases (hW j).product.kind with ⟨hd', -⟩ | ⟨-, g, hg, hv, -⟩
      · exact absurd hd' (by rw [hd]; simp)
      · have : g = ⟨(L.blk j).s.R - (W j).m + (W j).o, (W j).o + b.y, (W j).o - b.extra,
            b.fan⟩ := by
          have := hg.symm.trans hgate
          exact Option.some_injective _ this
        rw [← this]; exact hv
    have hpr := hV.2.2.2.2.2
    rw [hT]
    have hq : sr2lvkprdQY L W j = b.y / ((L.blk j).s.A - (L.blk j).s.X) := by
      simp only [sr2lvkprdQY, h, if_true]
      rw [sr2lvkpl_ya L W j.2 (by simpa only [Fin.eta] using hb), sr2lvkpl_cq L j.2]
    rw [hq]
    simp only [IncFactor.price, Nat.cast_one, one_mul]
    have hc := sr2lvkdd_c hW j
    have hcpos : (0 : ℚ) < (sr2lvkdProd L W j).c := hσ.trans_le hc
    have hc' : (sr2lvkdProd L W j).c = (L.blk j).s.A - (L.blk j).s.X := rfl
    have hu' : (sr2lvkdProd L W j).u = (L.blk j).w - (L.blk j).s.G + (W j).o + (W j).k := by
      simp only [sr2lvkdProd, Sr2VisWord.prod, Sr2ProductRec.u]; ring
    have key : b.y / ((L.blk j).s.A - (L.blk j).s.X) ≤
        ((sr2lvkdProd L W j).axes ⟨(L.blk j).s.R - (W j).m + (W j).o, (W j).o + b.y,
          (W j).o - b.extra, b.fan⟩).price := by
      refine le_trans ?_ ((le_max_left _ _).trans hpr)
      simp only [Sr2ProductRec.axes]
      rw [← hc', ← add_div]
      apply div_le_div_of_nonneg_right _ hcpos.le
      linarith
    exact_mod_cast key


section Chunk

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
  {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
  {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))
  (hN : ((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℝ) ≤ (sr2LSlack : ℝ) * (Nat.log2 N : ℕ))
include hL hW hη hdom hN

omit hη hN in
/-- `Σ_j lam_j qY_j ≤ k − σ` (menu: `y ≤ k − σ`; dense blocks: `0 ≤ k − σ`). -/
theorem sr2lvkprd_sumY_le :
    ∑ j, sr2lvkpLam L W N es j * sr2lvkprdQY L W j ≤ L.k (sr2lvkdXs N es) - sr2LSlack := by
  have e : L.k (sr2lvkdXs N es) - sr2LSlack =
      ∑ j, L.lam (sr2lvkdXs N es) j * ((W j).k - sr2LSlack) := by
    rw [sr2lvkdd_k hW]
    simp only [Sr2LaySpec.mix, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hL.lam_sum _ hdom, one_mul]
  rw [e]
  refine Finset.sum_le_sum fun j _ => ?_
  have hlam0 := hL.lam_nonneg _ hdom j
  have hk := (hW j).state.k_pos
  unfold sr2lvkpLam sr2lvkprdQY
  split
  · rename_i hP
    obtain ⟨b, hb, -⟩ := sr2lvkpl_isP L W j.2 hP
    simp only [Fin.eta] at hb
    obtain ⟨-, -, -, -, hky, -⟩ := (hW j).menu b hb
    rw [sr2lvkpl_ya L W j.2 (by simpa only [Fin.eta] using hb), sr2lvkpl_cq L j.2]
    simp only [Fin.eta]
    have hc := sr2lvkprf_c_ge hW j
    have hc0 : (L.blk j).s.A - (L.blk j).s.X ≠ 0 := by linarith [sr2LSlack_pos]
    rw [mul_assoc, mul_div_cancel₀ _ hc0]
    exact mul_le_mul_of_nonneg_left (by linarith) hlam0
  · simp only [mul_zero]
    exact mul_nonneg hlam0 (by linarith)

/-- **The chunk bound** `ChunkBits ≤ nK`, for `η ≤ σ²/16`, `k ≤ 1/3`, `Σ lam ≤ 3` and
`n = log₂ N` large. -/
theorem sr2lvkprd_hchunk (hBig : sr2lvkpBig L W (sr2lvkpMB L W))
    (hηm : η ≤ sr2LSlack ^ 2 / 16) (hk3 : L.k (sr2lvkdXs N es) ≤ 1 / 3)
    (hΛ : ∑ j, sr2lvkpLam L W N es j ≤ 3)
    (hn : (2 * L.nb + 4) / sr2LSlack + sr2lvkpMB L W * (1 + L.nb) * ∑ j, sr2lvkprdQY L W j + 1 ≤
      sr2LSlack / 8 * (Nat.log2 N : ℚ)) :
    sr2lvkpChunkBits L W η N es ≤ (sr2lvkpGd L W N es).nK := by
  set n := Nat.log2 N
  set xs := sr2lvkdXs N es
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hσ1 : sr2LSlack ≤ 1 := by sr2_slack
  have hqY := sr2lvkprd_qY_nonneg hW (L := L)
  obtain ⟨-, -, -, hcost⟩ := sr2lvkprf_group hL hW hη hdom hN
    (fun j => ((sr2lvkprdQY L W j : ℚ) : ℝ)) (fun j => by exact_mod_cast hqY j)
  have hCB := sr2lvkprd_CB hW hBig η N es
  -- the chunk bits as a real
  have hCBR : (sr2lvkpChunkBits L W η N es : ℝ) = (sr2lvkpMB L W : ℝ) *
      (sr2lvkpT L W η N es * ∑ j, (sr2lvkpKs L W η N es j : ℝ) * ((sr2lvkprdQY L W j : ℚ) : ℝ)) := by
    rw [hCB]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have he : ((⌊(sr2lvkpMB L W : ℚ) * sr2lvkprdQY L W j⌋₊ : ℕ) : ℝ) =
        (sr2lvkpMB L W : ℝ) * ((sr2lvkprdQY L W j : ℚ) : ℝ) := by
      exact_mod_cast sr2lvkprd_exact L W (hqY j) (sr2lvkprd_qY_den j)
    rw [he]; ring
  rw [← hCBR] at hcost
  -- the price bound `Q ≤ σ K / 4`
  set Q : ℚ := ∑ j, sr2lvkprdQY L W j
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun j _ => hqY j
  have hQP : (Q : ℝ) ≤ ∑ j, (sr2lvkdTy L W j).price := by
    simp only [Q]; push_cast
    exact Finset.sum_le_sum fun j _ => sr2lvkprd_price_ge hW j
  have hK : 4 * (∑ j, (sr2lvkdTy L W j).price) / (sr2LSlack : ℝ) + 1 ≤ (sr2lvkdK L W : ℝ) := by
    unfold sr2lvkdK; push_cast
    linarith [Nat.le_ceil (4 * (∑ j, (sr2lvkdTy L W j).price) / (sr2LSlack : ℝ))]
  have hσR : (0 : ℝ) < (sr2LSlack : ℝ) := by exact_mod_cast hσ
  have hK1 : (1 : ℝ) ≤ sr2lvkdK L W := by
    have : (0 : ℝ) ≤ 4 * (∑ j, (sr2lvkdTy L W j).price) / (sr2LSlack : ℝ) := by
      apply div_nonneg _ hσR.le
      linarith [(show (0 : ℝ) ≤ Q by exact_mod_cast hQ0)]
    linarith
  have hQK : (Q : ℝ) / sr2lvkdK L W ≤ (sr2LSlack : ℝ) / 4 := by
    rw [div_le_iff₀ (by linarith)]
    have : 4 * (Q : ℝ) ≤ (sr2LSlack : ℝ) * sr2lvkdK L W := by
      have h1 := mul_le_mul_of_nonneg_left hK hσR.le
      rw [mul_add, mul_div_cancel₀ _ hσR.ne'] at h1
      nlinarith
    linarith
  -- the pieces
  set Lr := sr2lvkdLr L η N
  have hLr0 : (0 : ℝ) ≤ Lr := (Nat.cast_nonneg _).trans (sr2lvkprf_Lr_ge L hη N)
  set Λ : ℝ := ∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ)
  have hΛR : Λ ≤ 3 := by simp only [Λ]; rw [← Rat.cast_sum]; exact_mod_cast hΛ
  have hY := sr2lvkprd_sumY_le hL hW hdom (N := N) (es := es)
  have hYR : ∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ) * ((sr2lvkprdQY L W j : ℚ) : ℝ) ≤
      ((L.k xs - sr2LSlack : ℚ) : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr hY; push_cast at this ⊢; exact this
  have hQsum : (∑ j, ((sr2lvkprdQY L W j : ℚ) : ℝ)) = (Q : ℝ) := by simp only [Q]; push_cast; rfl
  rw [hQsum] at hcost
  have t1 : Λ * Lr / sr2lvkdK L W * (Q : ℝ) ≤ 3 * Lr * ((sr2LSlack : ℝ) / 4) := by
    have : Λ * Lr / sr2lvkdK L W * (Q : ℝ) = Λ * Lr * ((Q : ℝ) / sr2lvkdK L W) := by ring
    rw [this]
    have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg fun j _ => by
      exact_mod_cast sr2lvkprf_lam_nonneg hL hW hdom j
    have hQK0 : 0 ≤ (Q : ℝ) / sr2lvkdK L W := div_nonneg (by exact_mod_cast hQ0) (by linarith)
    calc Λ * Lr * ((Q : ℝ) / sr2lvkdK L W) ≤ 3 * Lr * ((Q : ℝ) / sr2lvkdK L W) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΛR hLr0) hQK0
      _ ≤ _ := mul_le_mul_of_nonneg_left hQK (by linarith)
  have t2 : (sr2lvkpMB L W : ℝ) * (1 + L.nb / sr2lvkdK L W) * (Q : ℝ) ≤
      (sr2lvkpMB L W : ℝ) * (1 + L.nb) * (Q : ℝ) := by
    have : (L.nb : ℝ) / sr2lvkdK L W ≤ L.nb := div_le_self (Nat.cast_nonneg _) hK1
    have hQR : (0 : ℝ) ≤ Q := by exact_mod_cast hQ0
    have hM0 : (0 : ℝ) ≤ sr2lvkpMB L W := Nat.cast_nonneg _
    gcongr
  have t3 : Lr * ∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ) * ((sr2lvkprdQY L W j : ℚ) : ℝ) ≤
      Lr * ((L.k xs - sr2LSlack : ℚ) : ℝ) := mul_le_mul_of_nonneg_left hYR hLr0
  -- `Lr (k − σ/4) ≤ n k − (11/48) n σ + c0/3`
  have hk0 : sr2LSlack ≤ L.k xs := by
    have := sr2lvkdd_mix_ge hL hdom _ (fun j => (hW j).state.k_pos)
    rw [sr2lvkdd_k hW]; exact this
  have key : ((n : ℚ) * (1 + η / sr2LSlack) + (2 * L.nb + 4) / sr2LSlack) *
      (L.k xs - sr2LSlack / 4) ≤ n * L.k xs - 11 / 48 * n * sr2LSlack +
        (2 * L.nb + 4) / sr2LSlack := by
    have hη' : η / sr2LSlack ≤ sr2LSlack / 16 := by
      rw [div_le_iff₀ hσ]; nlinarith
    have hηs : 0 ≤ η / sr2LSlack := div_nonneg hη hσ.le
    have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg _
    have hc0 : (0 : ℚ) ≤ (2 * L.nb + 4) / sr2LSlack := by positivity
    have a1 : (n : ℚ) * (η / sr2LSlack) * (L.k xs - sr2LSlack / 4) ≤
        n * (sr2LSlack / 16) * (1 / 3) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hη' hn0) (by linarith) (by linarith)
      positivity
    have a2 : (2 * L.nb + 4) / sr2LSlack * (L.k xs - sr2LSlack / 4) ≤
        (2 * L.nb + 4) / sr2LSlack * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) hc0
    nlinarith
  have keyR := (Rat.cast_le (K := ℝ)).mpr key
  have hnR := (Rat.cast_le (K := ℝ)).mpr hn
  have hLrq : Lr = (((n : ℚ) * (1 + η / sr2LSlack) + (2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) := rfl
  have hfin : ((sr2lvkpChunkBits L W η N es : ℕ) : ℝ) ≤ ((L.k xs * n : ℚ) : ℝ) := by
    have h3 : Lr * ((L.k xs - sr2LSlack : ℚ) : ℝ) + 3 * Lr * ((sr2LSlack : ℝ) / 4) =
        Lr * ((L.k xs - sr2LSlack / 4 : ℚ) : ℝ) := by push_cast; ring
    rw [hLrq] at h3
    push_cast at keyR hnR h3 hcost t1 t2 t3 ⊢
    rw [hLrq] at hcost t1 t3
    push_cast at hcost t1 t3
    nlinarith
  have hfinQ : ((sr2lvkpChunkBits L W η N es : ℕ) : ℚ) ≤ L.k xs * n := by exact_mod_cast hfin
  exact Nat.le_floor hfinQ

end Chunk

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Each has the hypotheses of `sr2lvkpo_rest` and gives its group
at FamOK slack `kη η` (`kη = sr2lvkpKη L W`) for all `N ≥ N0`, with its own constants:
* `sr2lvkpr_frame`: `ent`, `hI`, `hRP`, `hMP`, `hchunk` (menu items 2–3);
* `sr2lvkpr_cross`: `sig_le`, `child_R`, `child_G`, `sizes` (item 4);
* `sr2lvkpr_cost`: `price`, `tlog`, `tsz`, `isize`, `work`, `sz`, `cand` (items 2, 4, 5);
* `sr2lvkpr_pe`: `pe_final` (item 6).
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option linter.unusedVariables false in
def sr2lvkpr_frame.stmt (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S)
    (W : Fin L.nb → Sr2VisWord)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
    (hproj : ∃ j, (W j).proj ≠ none) (η : ℚ) (hη : 0 < η) (hηmax : η ≤ sr2lvkpEtaMax) (_ :
    ∃ N0 : ℕ, 1 ≤ N0 ∧
      ∀ (lim : Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
        (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
        (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ),
        N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
        Sr2lvkprFrame S L W η N es (sr2lvkpKη L W * η) 0 0 inst π (Sr2lcRd.ofCsr csr)) :
    Prop := True

set_option linter.unusedVariables false in
def sr2lvkpr_cross.stmt (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S)
    (W : Fin L.nb → Sr2VisWord)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
    (hproj : ∃ j, (W j).proj ≠ none) (η : ℚ) (hη : 0 < η) (hηmax : η ≤ sr2lvkpEtaMax) (_ :
    ∃ (N0 K0 : ℕ), 1 ≤ N0 ∧
      ∀ (lim : Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
        (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
        (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ),
        N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
        Sr2lvkprCross S L W η N es (sr2lvkpKη L W * η) 0 K0 inst π (Sr2lcRd.ofCsr csr)) :
    Prop := True

set_option linter.unusedVariables false in
def sr2lvkpr_cost.stmt (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S)
    (W : Fin L.nb → Sr2VisWord)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
    (hproj : ∃ j, (W j).proj ≠ none) (η : ℚ) (hη : 0 < η) (hηmax : η ≤ sr2lvkpEtaMax) (_ :
    ∃ (N0 : ℕ) (C0 : ℝ) (K0 : ℕ), 1 ≤ N0 ∧ 0 ≤ C0 ∧
      ∀ (lim : Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
        (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
        (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ),
        N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
        Sr2lvkprCost S L W η N es (sr2lvkpKη L W * η) C0 K0 inst π (Sr2lcRd.ofCsr csr)) :
    Prop := True

set_option linter.unusedVariables false in
def sr2lvkpr_pe.stmt (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S)
    (W : Fin L.nb → Sr2VisWord)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
    (hproj : ∃ j, (W j).proj ≠ none) (η : ℚ) (hη : 0 < η) (hηmax : η ≤ sr2lvkpEtaMax) (_ :
    ∃ (N0 : ℕ) (C0 : ℝ) (K0 : ℕ), 1 ≤ N0 ∧ 0 ≤ C0 ∧
      ∀ (lim : Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
        (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
        (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ),
        N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
        Sr2lvkprPe S L W η N es (sr2lvkpKη L W * η) C0 K0 inst π (Sr2lcRd.ofCsr csr)) :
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
# Shared-rows 2.8532298: the frame hypotheses of the projected family (`ModSr2LayVisKindProjRestFrameDone`)

Prefix `sr2lvkprg`. **`sr2lvkpr_frame_done : type_of% @sr2lvkpr_frame`**: for
`log₂ N ≥ m0` (`N0 = 2^{m0}`), the fields `ent` (`sr2lvkprf_ent`), `hI`, `hRP`, `hMP`, `hchunk`
(ModSr2LayVisKindProjRestDims). The instance facts: `k ≤ 1/3` and `G < w` (`Sr2StateInv` of the
setup), `Σ lam ≤ A − X + 1 ≤ 3` (`F ≤ 3`, `B ≥ 3/4`, `R + G ≥ 2/3`, `w ≤ 1/3`), the pool bounds
and `Sr2SizeEta` from `Sr2lcPre`, `η ≤ σ²/16`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- `Σ lam ≤ 3`. -/
theorem sr2lvkprg_lam_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es)) : ∑ j, sr2lvkpLam L W N es j ≤ 3 := by
  set xs := sr2lvkdXs N es
  obtain ⟨_, t, ht, hinv⟩ := hset xs hdom
  have hF3 := hF xs hdom
  unfold sr2fsF at hF3
  have hAX : ∑ j, sr2lvkpLam L W N es j ≤ (S.st xs).A - (S.st xs).X + 1 := by
    have e : (S.st xs).A - (S.st xs).X + 1 =
        ∑ j, L.lam xs j * ((L.blk j).s.A - (L.blk j).s.X + 1) := by
      rw [hL.st _ hdom]
      simp only [Sr2LaySpec.st, Sr2LaySpec.mix, mul_add, mul_sub, mul_one,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, hL.lam_sum _ hdom]
    rw [e]
    refine Finset.sum_le_sum fun j _ => ?_
    unfold sr2lvkpLam
    have hlam0 := hL.lam_nonneg _ hdom j
    have hc := sr2lvkprf_c_ge hW j
    have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
    split
    · exact mul_le_mul_of_nonneg_left (by linarith) hlam0
    · exact mul_le_mul_of_nonneg_left (by linarith) hlam0
  have := hinv.B_gt
  have := hinv.RG
  have := hinv.G_lt
  have := hinv.w_lt
  have := hinv.X_nonneg
  have := sr2LSlack_pos
  linarith

/-- `k ≤ 1/3`. -/
theorem sr2lvkprg_k_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hset : Sr2StepSetup S L) {N : ℕ}
    {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es)) : L.k (sr2lvkdXs N es) ≤ 1 / 3 := by
  obtain ⟨_, _, _, hinv⟩ := hset _ hdom
  have := hinv.dk
  have := hinv.w_lt
  have := hinv.d_pos
  have := sr2LSlack_pos
  linarith

/-- **The frame hypotheses of the projected family.** -/
theorem sr2lvkpr_frame_done : stub_pi% @sr2lvkpr_frame.stmt := by
  intro S L hL hset m har hF W hW hcap hproj η hη hηmax
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  set Q : ℚ := ∑ j, sr2lvkprdQY L W j
  set T1 : ℚ := (sr2lvkdK L W * sr2lvkpMB L W : ℕ) / sr2LSlack
  set T2 : ℚ := 8 / sr2LSlack *
    ((2 * L.nb + 4) / sr2LSlack + sr2lvkpMB L W * (1 + L.nb) * Q + 1)
  set m0 := ⌈T1⌉₊ + ⌈T2⌉₊
  refine ⟨2 ^ m0, Nat.one_le_two_pow, ?_⟩
  intro lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hpre
  have hN0 : N ≠ 0 := by have := Nat.one_le_two_pow (n := m0); omega
  have hlog : m0 ≤ Nat.log2 N := (Nat.le_log2 hN0).2 hN
  set n := Nat.log2 N
  have hn1 : T1 ≤ (n : ℚ) := (Nat.le_ceil T1).trans (by exact_mod_cast (by omega : ⌈T1⌉₊ ≤ n))
  have hn2 : T2 ≤ (n : ℚ) := (Nat.le_ceil T2).trans (by exact_mod_cast (by omega : ⌈T2⌉₊ ≤ n))
  have hdom : S.dom (sr2lvkdXs N es) := hpre.dom
  have hNK : ((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℝ) ≤ (sr2LSlack : ℝ) * (n : ℕ) := by
    have : ((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℚ) ≤ sr2LSlack * n := by
      have := (div_le_iff₀ hσ).1 hn1
      linarith
    exact_mod_cast this
  have hn : (2 * L.nb + 4) / sr2LSlack + sr2lvkpMB L W * (1 + L.nb) * Q + 1 ≤
      sr2LSlack / 8 * (n : ℚ) := by
    have h8 : (0 : ℚ) < 8 / sr2LSlack := by positivity
    have := hn2
    simp only [T2] at this
    have e : sr2LSlack / 8 * (8 / sr2LSlack) = 1 := by field_simp
    nlinarith
  have hBig := sr2lvkpb_big L W hW
  have hηm : η ≤ sr2LSlack ^ 2 / 16 := hηmax
  have hchunk := sr2lvkprd_hchunk hL hW hη.le hdom hNK hBig hηm (sr2lvkprg_k_le hset hdom)
    (sr2lvkprg_lam_le hL hset hF hW hdom) hn
  obtain ⟨_, _, _, hinv⟩ := hset _ hdom
  obtain ⟨-, -, hJ, -, -, -, -, hS⟩ := hpre.pool
  exact {
    ent := sr2lvkprf_ent hL hW hη.le hdom hNK
    hI := sr2lvkprd_hI hL hW hη.le hdom hNK hpre.size
    hRP := sr2lvkprd_hRP hL hW hη.le hdom hNK
    hMP := sr2lvkprd_hMP hL hW hη.le hdom hNK hBig hchunk hinv.G_lt hinv.k_pos hJ hS
    hchunk := hchunk }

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
# Shared-rows 2.8532298: the dense visible family, the price ledger (`ModSr2LayVisKindFamPrice`)

Prefix `sr2lvkdp`. Per block (all words unprojected) the template's price is the rational
`q_j = l_j + c_j + srDense(l_j, u_j, c_j)` (`sr2lvkdp_price_eq`, = `matrixCurve`), and the ledger
gives `b_j + w_j + q_j + σ ≤ F_j − d_j` (`sr2lvkdp_block`), mixed into
`mix(b + w + q) + σ ≤ F − d` (`sr2lvkdp_mix`).
* `sr2lvkdp_bits`: `M t · price(entry) ≤ n (mix q + σ/4) + n η (Σq + 1)/σ + C_q`;
* `sr2lvkdp_nOut`: outer bins `≤ 2^X`, `X ≤ n (mix b + η) + 2 nb + 2` (uses `room`);
* `sr2lvkdp_Keta_ge`: `1 + (Σq + 1)/σ ≤ sr2lvkdKeta L W`;
* **`sr2lvkdp_price`**: the FamOK `price` field at slack `kη η`, constant `sr2lvkdpC L W`, any `K0`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The rational dense price of block `j`. -/
def sr2lvkdpQ (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (j : Fin L.nb) : ℚ :=
  (sr2lvkdProd L W j).l + (sr2lvkdProd L W j).c +
    srDense (sr2lvkdProd L W j).l (sr2lvkdProd L W j).u (sr2lvkdProd L W j).c

section Block

variable {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
  (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
  (hdense : ∀ j, (W j).proj = none)
include hW hdense

theorem sr2lvkdp_isDense (j : Fin L.nb) : (sr2lvkdProd L W j).isDense = true ∧
    srDenseValid (sr2lvkdProd L W j).l (sr2lvkdProd L W j).u (sr2lvkdProd L W j).c = true := by
  have hg : (sr2lvkdProd L W j).gate = none := by
    simp [sr2lvkdProd, Sr2VisWord.prod, hdense j]
  rcases (hW j).product.kind with h | ⟨-, g, hg', -⟩
  · exact h
  · change (sr2lvkdProd L W j).gate = some g at hg'
    rw [hg] at hg'; exact absurd hg' (by simp)

/-- The template's price is `q_j`. -/
theorem sr2lvkdp_price_eq (j : Fin L.nb) :
    (sr2lvkdTy L W j).price = ((sr2lvkdpQ L W j : ℚ) : ℝ) := by
  rw [sr2lvkdTy, sr2lvkdd_factor_eq _ (hdense j)]
  simp only [IncFactor.price, Nat.cast_one, one_mul]
  exact ((srDense_eq_matrixCurve (sr2lvkdp_isDense hW hdense j).2).1).symm

omit hdense in
theorem sr2lvkdp_Q_ge (j : Fin L.nb) :
    (sr2lvkdProd L W j).l + (sr2lvkdProd L W j).c ≤ sr2lvkdpQ L W j := by
  unfold sr2lvkdpQ srDense
  have hl := sr2lvkdd_l hW j; have hu := sr2lvkdd_u hW j; have hc := sr2lvkdd_c hW j
  have hσ := sr2LSlack_pos
  have : 0 ≤ (max 0 ((sr2lvkdProd L W j).u * ((sr2lvkdProd L W j).l + (sr2lvkdProd L W j).c) -
      (sr2lvkdProd L W j).l * (sr2lvkdProd L W j).c) *
      max 0 ((sr2lvkdProd L W j).u * ((sr2lvkdProd L W j).l + (sr2lvkdProd L W j).c) -
      (sr2lvkdProd L W j).l * (sr2lvkdProd L W j).c)) /
      (4 * (sr2lvkdProd L W j).l * (sr2lvkdProd L W j).u * (sr2lvkdProd L W j).c) := by
    apply div_nonneg (mul_self_nonneg _)
    have : 0 < (sr2lvkdProd L W j).l := by linarith
    have : 0 < (sr2lvkdProd L W j).u := by linarith
    have : 0 < (sr2lvkdProd L W j).c := by linarith
    positivity
  linarith

omit hdense in
theorem sr2lvkdp_Q_nonneg (j : Fin L.nb) : 0 ≤ sr2lvkdpQ L W j := by
  have := sr2lvkdp_Q_ge hW j
  have := sr2lvkdd_l hW j; have := sr2lvkdd_c hW j; have := sr2LSlack_pos
  linarith

/-- **The block ledger**: `b_j + w_j + q_j + σ ≤ F_j − d_j`. -/
theorem sr2lvkdp_block (j : Fin L.nb) :
    (sr2lvkdProd L W j).b + (L.blk j).w + sr2lvkdpQ L W j + sr2LSlack ≤
      sr2fsF (L.blk j).s - (L.blk j).d := by
  have hb := (hW j).product.budget_le
  have hd := (sr2lvkdp_isDense hW hdense j).1
  change (sr2lvkdProd L W j).b + (sr2lvkdProd L W j).w + sr2LPrice (sr2lvkdProd L W j) +
    sr2LSlack ≤ (sr2lvkdProd L W j).F - (sr2lvkdProd L W j).d at hb
  simp only [sr2LPrice, hd, ite_true, Sr2ProductRec.dense] at hb
  simpa [sr2lvkdpQ, sr2lvkdProd, Sr2VisWord.prod, Sr2ProductRec.F, sr2fsF] using hb

end Block

/-- **The mixed ledger**: `mix(b + w + q) + σ ≤ F − d`. -/
theorem sr2lvkdp_mix {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hdense : ∀ j, (W j).proj = none) {xs : List ℚ} (hxs : S.dom xs) :
    L.mix xs (fun j => (sr2lvkdProd L W j).b + (L.blk j).w + sr2lvkdpQ L W j) + sr2LSlack ≤
      sr2fsF (S.st xs) - S.d xs := by
  have hlam := hL.lam_sum xs hxs
  have hd := hL.d xs hxs
  rw [hL.st xs hxs]
  have hF : sr2fsF (L.st xs) = L.mix xs fun j => sr2fsF (L.blk j).s := by
    simp only [sr2fsF, Sr2LaySpec.st, Sr2LaySpec.mix, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hσ : sr2LSlack = L.mix xs fun _ => sr2LSlack := by
    simp only [Sr2LaySpec.mix, ← Finset.sum_mul, hlam, one_mul]
  have hle : L.mix xs (fun j => (sr2lvkdProd L W j).b + (L.blk j).w + sr2lvkdpQ L W j) +
      L.mix xs (fun _ => sr2LSlack) ≤
      L.mix xs (fun j => sr2fsF (L.blk j).s) - L.mix xs (fun j => (L.blk j).d) := by
    rw [sr2lvkdd_mix_add, sr2lvkdd_mix_sub]
    unfold Sr2LaySpec.mix
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (by linarith [sr2lvkdp_block hW hdense j]) (hL.lam_nonneg xs hxs j)
  rw [hF]
  rw [← hσ] at hle
  linarith

/-- The price constant `C_q = (2nb + 4)(Σq + 1)/σ + M (1 + nb) Σq`. -/
noncomputable def sr2lvkdpCq (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℝ :=
  (2 * L.nb + 4) * ((∑ j, (sr2lvkdpQ L W j : ℝ)) + 1) / (sr2LSlack : ℝ) +
    sr2lvkdM L W * (1 + L.nb) * ∑ j, (sr2lvkdpQ L W j : ℝ)

/-- **Price bits of the entry**: `M t · price ≤ n (mix q + σ/4) + n η (Σq + 1)/σ + C_q`. -/
theorem sr2lvkdp_bits {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hdense : ∀ j, (W j).proj = none) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es))
    (hLr : (sr2lvkdK L W : ℝ) * sr2lvkdM L W ≤ sr2lvkdLr L η N) :
    (((sr2lvkdEnt L W η N es).2 * sr2lvkdT L W η N es : ℕ) : ℝ) *
        incMixPrice (sr2lvkdEnt L W η N es).1 ≤
      (Nat.log2 N : ℝ) * (((L.mix (sr2lvkdXs N es) (sr2lvkdpQ L W) : ℚ) : ℝ) + (sr2LSlack : ℝ) / 4) +
        (Nat.log2 N : ℝ) * η * ((∑ j, (sr2lvkdpQ L W j : ℝ)) + 1) / (sr2LSlack : ℝ) +
        sr2lvkdpCq L W := by
  set xs := sr2lvkdXs N es
  set q : Fin L.nb → ℝ := fun j => (sr2lvkdpQ L W j : ℝ)
  have hq : ∀ j, 0 ≤ q j := fun j => by
    simp only [q]; exact_mod_cast sr2lvkdp_Q_nonneg hW j
  obtain ⟨-, -, -, hcost⟩ := sr2lvkdm_group hL W hdom hLr q hq
  have hprice : incMixPrice (sr2lvkdEnt L W η N es).1 =
      ∑ j, (sr2lvkdKs L W η N es j : ℝ) * q j := by
    simp only [sr2lvkdEnt, sr2itFactors_price, q, sr2lvkdp_price_eq hW hdense]
  rw [hprice]
  have hσ : (0 : ℝ) < (sr2LSlack : ℝ) := by exact_mod_cast sr2LSlack_pos
  have hσ1 : (sr2LSlack : ℝ) ≤ 1 := by sr2_slack
  set Q := ∑ j, q j
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun j _ => hq j
  have hK1 : (1 : ℝ) ≤ sr2lvkdK L W := by exact_mod_cast sr2lvkdm_K_pos L W
  have hK : 4 * Q ≤ (sr2LSlack : ℝ) * sr2lvkdK L W := by
    have h1 : 4 * (∑ j, (sr2lvkdTy L W j).price) / (sr2LSlack : ℝ) ≤ sr2lvkdK L W := by
      unfold sr2lvkdK; push_cast; exact (Nat.le_ceil _).trans (by linarith)
    have e : ∑ j, (sr2lvkdTy L W j).price = Q := by
      simp only [Q, q, sr2lvkdp_price_eq hW hdense]
    rw [e, div_le_iff₀ hσ] at h1; linarith
  have hlam1 : ∀ j, ((L.lam xs j : ℚ) : ℝ) ≤ 1 := fun j => by
    have h := Finset.single_le_sum (f := fun i => L.lam xs i) (fun i _ => hL.lam_nonneg xs hdom i)
      (mem_univ j)
    rw [hL.lam_sum xs hdom] at h; exact_mod_cast h
  have hmix : ((L.mix xs (sr2lvkdpQ L W) : ℚ) : ℝ) = ∑ j, ((L.lam xs j : ℚ) : ℝ) * q j := by
    unfold Sr2LaySpec.mix; push_cast; rfl
  have hmixQ : ∑ j, ((L.lam xs j : ℚ) : ℝ) * q j ≤ Q :=
    Finset.sum_le_sum fun j _ => by nlinarith [hq j, hlam1 j]
  have hmix0 : 0 ≤ ∑ j, ((L.lam xs j : ℚ) : ℝ) * q j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by exact_mod_cast hL.lam_nonneg xs hdom j) (hq j)
  rw [hmix]
  set mq := ∑ j, ((L.lam xs j : ℚ) : ℝ) * q j
  have hent : ((sr2lvkdEnt L W η N es).2 * sr2lvkdT L W η N es : ℕ) = sr2lvkdM L W *
      sr2lvkdT L W η N es := rfl
  rw [hent]
  push_cast
  have hLrE : sr2lvkdLr L η N = (Nat.log2 N : ℝ) * (1 + (η : ℝ) / sr2LSlack) +
      (2 * L.nb + 4) / sr2LSlack := by
    unfold sr2lvkdLr; push_cast; ring
  rw [hLrE] at hcost
  have hKQ : Q / sr2lvkdK L W ≤ (sr2LSlack : ℝ) / 4 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hnbK : (L.nb : ℝ) / sr2lvkdK L W ≤ L.nb := div_le_self (Nat.cast_nonneg _) hK1
  have hn : (0 : ℝ) ≤ Nat.log2 N := Nat.cast_nonneg _
  have hηR : (0 : ℝ) ≤ η := by exact_mod_cast hη
  set n : ℝ := (Nat.log2 N : ℝ)
  set Lr := n * (1 + (η : ℝ) / sr2LSlack) + (2 * L.nb + 4) / sr2LSlack
  have hLr0 : 0 ≤ Lr := by positivity
  have h2 : Lr / sr2lvkdK L W * Q ≤ Lr * (sr2LSlack / 4) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hKQ hLr0
  have h3 : (sr2lvkdM L W : ℝ) * (1 + L.nb / sr2lvkdK L W) * Q ≤
      sr2lvkdM L W * (1 + L.nb) * Q := by
    have : (0 : ℝ) ≤ sr2lvkdM L W := Nat.cast_nonneg _
    gcongr
  have h4 : Lr * (mq + sr2LSlack / 4) ≤ n * (mq + sr2LSlack / 4) +
      n * η * (Q + 1) / sr2LSlack + (2 * L.nb + 4) * (Q + 1) / sr2LSlack := by
    have e : Lr * (mq + sr2LSlack / 4) = n * (mq + sr2LSlack / 4) +
        (n * η + (2 * L.nb + 4)) * (mq + sr2LSlack / 4) / sr2LSlack := by
      simp only [Lr]; field_simp; ring
    rw [e]
    have h5 : (n * η + (2 * L.nb + 4)) * (mq + sr2LSlack / 4) ≤
        (n * η + (2 * L.nb + 4)) * (Q + 1) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h6 := div_le_div_of_nonneg_right h5 hσ.le
    have e2 : (n * η + (2 * L.nb + 4)) * (Q + 1) / sr2LSlack =
        n * η * (Q + 1) / sr2LSlack + (2 * L.nb + 4) * (Q + 1) / sr2LSlack := by ring
    linarith
  unfold sr2lvkdpCq
  have e3 : (sr2lvkdM L W : ℝ) * (sr2lvkdT L W η N es * ∑ j, (sr2lvkdKs L W η N es j : ℝ) * q j) =
      (sr2lvkdM L W : ℝ) * sr2lvkdT L W η N es * ∑ j, (sr2lvkdKs L W η N es j : ℝ) * q j := by
    ring
  rw [← e3]
  nlinarith

/-- **Outer bins**: `nOut = 2^{NF} (⌊nP / 2^{nK+FF+FO}⌋ + 1) ≤ 2^X` with
`X ≤ n (mix b + η) + 2 nb + 2`, `b_j = B_j − w_j − k_j + m_j − o_j`. -/
theorem sr2lvkdp_nOut {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {η : ℚ} (hη : 0 ≤ η)
    {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es)) {nP : ℕ}
    (hP : nP ≤ srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - S.w (sr2lvkdXs N es) + η)) :
    ∃ X : ℕ, 2 ^ (sr2lvkdGeoOf L W N es).NF * (nP / 2 ^ ((sr2lvkdGeoOf L W N es).nK +
        (sr2lvkdGeoOf L W N es).FF + (sr2lvkdGeoOf L W N es).FO) + 1) ≤ 2 ^ X ∧
      (X : ℝ) ≤ (Nat.log2 N : ℝ) * (((L.mix (sr2lvkdXs N es)
        (fun j => (sr2lvkdProd L W j).b) : ℚ) : ℝ) + η) + (2 * L.nb + 2) := by
  set xs := sr2lvkdXs N es
  set n := Nat.log2 N
  set G := sr2lvkdGeoOf L W N es
  obtain ⟨_, _, _, hinv⟩ := hset xs hdom
  set s := G.nK + G.FF + G.FO
  set E := srDyadicExpExact n ((S.st xs).B - S.w xs + η)
  refine ⟨G.NF + (E - s + 1), ?_, ?_⟩
  · rw [show 2 ^ (G.NF + (E - s + 1)) = 2 ^ G.NF * 2 ^ (E - s + 1) from pow_add _ _ _]
    refine Nat.mul_le_mul_left _ ?_
    have hP' : nP ≤ 2 ^ E := hP
    have h1 : nP ≤ 2 ^ s * 2 ^ (E - s) := by
      rw [← pow_add]; exact hP'.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 := Nat.div_le_of_le_mul h1
    have h3 : 1 ≤ 2 ^ (E - s) := Nat.one_le_two_pow
    rw [pow_succ]; omega
  · have hσ := sr2LSlack_pos
    have hB0 : (0 : ℚ) ≤ (S.st xs).B - S.w xs + η := by
      have := hinv.B_gt; have := hinv.w_lt; linarith
    have hE := srDyadicExpExact_le_mul n hB0
    have hm : ∀ j, 0 ≤ (W j).m := fun j => by linarith [(hW j).m_pos]
    have hf : ∀ j, 0 ≤ (W j).f := fun j => by linarith [(hW j).f_pos]
    have hmF := sr2lvkdd_floor_sum_le hL hdom n _ hm
    have hfF := sr2lvkdd_floor_sum_le hL hdom n _ hf
    have hfF' := sr2lvkdd_floor_sum_ge L xs n (fun j => (W j).f)
    have hfO' := sr2lvkdd_floor_sum_ge L xs n (fun j => (W j).o)
    have hnK : (n : ℝ) * ((L.k xs : ℚ) : ℝ) - 1 ≤ ((⌊L.k xs * (n : ℚ)⌋₊ : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one (L.k xs * (n : ℚ))
      have h : (n : ℚ) * L.k xs - 1 ≤ ((⌊L.k xs * (n : ℚ)⌋₊ : ℕ) : ℚ) := by linarith
      exact_mod_cast h
    have hNF : G.NF = ∑ j, ⌊L.lam xs j * (W j).m * (n : ℚ)⌋₊ +
        ∑ j, ⌊L.lam xs j * (W j).f * (n : ℚ)⌋₊ := by
      simp only [G, Sr2lvkdGeo.NF, Sr2lvkdGeo.wF, sr2lvkdGeoOf, Finset.sum_add_distrib]; rfl
    have hs : (s : ℝ) = ((⌊L.k xs * (n : ℚ)⌋₊ : ℕ) : ℝ) +
        ((∑ j, ⌊L.lam xs j * (W j).f * (n : ℚ)⌋₊ : ℕ) : ℝ) +
        ((∑ j, ⌊L.lam xs j * (W j).o * (n : ℚ)⌋₊ : ℕ) : ℝ) := by
      simp only [s, G, Sr2lvkdGeo.FF, Sr2lvkdGeo.FO, sr2lvkdGeoOf]; push_cast; rfl
    -- the mixed rates
    have hbmix : L.mix xs (fun j => (sr2lvkdProd L W j).b) = (S.st xs).B - S.w xs - L.k xs +
        L.mix xs (fun j => (W j).m) - L.mix xs (fun j => (W j).o) := by
      rw [sr2lvkdd_k hW, hL.w _ hdom, hL.st _ hdom]
      simp only [Sr2LaySpec.mix, Sr2LaySpec.st, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [sr2lvkdProd, Sr2VisWord.prod, Sr2ProductRec.b]
      ring
    have hroom : L.mix xs (fun j => (W j).m) + L.mix xs (fun j => (W j).f) ≤
        L.mix xs (fun j => (sr2lvkdProd L W j).b) := by
      rw [sr2lvkdd_mix_add]
      unfold Sr2LaySpec.mix
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hL.lam_nonneg xs hdom j)
      have := (hW j).room
      simp only [sr2lvkdProd, Sr2VisWord.prod, Sr2ProductRec.b]
      linarith
    have hbR := congrArg (Rat.cast (K := ℝ)) hbmix
    have hroomR : ((L.mix xs (fun j => (W j).m) : ℚ) : ℝ) +
        ((L.mix xs (fun j => (W j).f) : ℚ) : ℝ) ≤
        ((L.mix xs (fun j => (sr2lvkdProd L W j).b) : ℚ) : ℝ) := by exact_mod_cast hroom
    have hηR : (0 : ℝ) ≤ (n : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hη)
    have hnb : (0 : ℝ) ≤ L.nb := Nat.cast_nonneg _
    rw [hNF]
    push_cast at hE hbR hmF hfF hfF' hfO' hnK hs hroomR ⊢
    have hsub : ((E - s : ℕ) : ℝ) ≤ max 0 ((E : ℝ) - s) := by
      rcases le_total E s with h | h
      · rw [Nat.sub_eq_zero_of_le h]; simp
      · rw [Nat.cast_sub h]; exact le_max_right _ _
    rcases le_total ((E : ℝ) - s) 0 with h | h
    · rw [max_eq_left h] at hsub; nlinarith
    · rw [max_eq_right h] at hsub; nlinarith

/-- `2^{n r} ≤ N^r` for `n = log₂ N`, `r ≥ 0`. -/
theorem sr2lvkdp_two_rpow_le {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : 0 ≤ r) :
    (2 : ℝ) ^ ((Nat.log2 N : ℝ) * r) ≤ (N : ℝ) ^ r := by
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have h : ((2 ^ Nat.log2 N : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.log2_self_le (by omega)
  push_cast at h
  exact Real.rpow_le_rpow (by positivity) h hr

/-- The price constant of the field: `C = 32 · 2^{2 nb + 2 + C_q}`. -/
noncomputable def sr2lvkdpC (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℝ :=
  32 * (2 : ℝ) ^ ((2 * L.nb + 2 : ℝ) + sr2lvkdpCq L W)

theorem sr2lvkdp_Keta_ge (L : Sr2LaySpec) {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hdense : ∀ j, (W j).proj = none) :
    1 + ((∑ j, (sr2lvkdpQ L W j : ℝ)) + 1) / (sr2LSlack : ℝ) ≤ sr2lvkdKeta L W := by
  have hσ : (0 : ℝ) < (sr2LSlack : ℝ) := by exact_mod_cast sr2LSlack_pos
  have hσ1 : (sr2LSlack : ℝ) ≤ 1 := by sr2_slack
  have e : ∑ j, |(sr2lvkdTy L W j).price| = ∑ j, (sr2lvkdpQ L W j : ℝ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sr2lvkdp_price_eq hW hdense, abs_of_nonneg (by exact_mod_cast sr2lvkdp_Q_nonneg hW j)]
  have h1 : ((∑ j, (sr2lvkdpQ L W j : ℝ)) + 4) / (sr2LSlack : ℝ) ≤ sr2lvkdKeta L W := by
    unfold sr2lvkdKeta; rw [← e]; push_cast
    exact (Nat.le_ceil _).trans (by linarith)
  have h2 : 1 + ((∑ j, (sr2lvkdpQ L W j : ℝ)) + 1) / (sr2LSlack : ℝ) ≤
      ((∑ j, (sr2lvkdpQ L W j : ℝ)) + 4) / (sr2LSlack : ℝ) := by
    have e2 : ((∑ j, (sr2lvkdpQ L W j : ℝ)) + 4) / (sr2LSlack : ℝ) =
        ((∑ j, (sr2lvkdpQ L W j : ℝ)) + 1) / (sr2LSlack : ℝ) + 3 / (sr2LSlack : ℝ) := by ring
    have e3 : 1 ≤ 3 / (sr2LSlack : ℝ) := by rw [le_div_iff₀ hσ]; linarith
    linarith
  linarith

/-- **The price field** of the dense visible family (any `K0`). -/
theorem sr2lvkdp_price {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hdense : ∀ j, (W j).proj = none) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es))
    (hLr : (sr2lvkdK L W : ℝ) * sr2lvkdM L W ≤ sr2lvkdLr L η N)
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (rd : Sr2lcRd numI w)
    (hP : nP ≤ srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - S.w (sr2lvkdXs N es) + η))
    (hord : Sr2TightOrd N (S.w (sr2lvkdXs N es)) w) (K0 : ℕ) (φ) :
    (((sr2lvkdFamAt S L W η N es inst π rd).frame φ).nOut : ℝ) *
        (2 : ℝ) ^ (((((sr2lvkdFamAt S L W η N es inst π rd).frame φ).ent.2 *
          ((sr2lvkdFamAt S L W η N es inst π rd).frame φ).t : ℕ) : ℝ) *
          incMixPrice ((sr2lvkdFamAt S L W η N es inst π rd).frame φ).ent.1) * (2 : ℝ) ^ w ≤
      sr2lcPow (sr2lvkdpC L W) K0 N (sr2fsF (S.st (sr2lvkdXs N es)) - S.d (sr2lvkdXs N es) +
        (sr2lvkdKeta L W : ℚ) * η) := by
  set xs := sr2lvkdXs N es
  set n := Nat.log2 N
  set G := sr2lvkdGeoOf L W N es
  obtain ⟨X, hX, hXb⟩ := sr2lvkdp_nOut hL hset hW hη hdom hP
  have hbits := sr2lvkdp_bits hL hW hdense hη hdom hLr (es := es)
  have hOut : (((sr2lvkdFamAt S L W η N es inst π rd).frame φ).nOut : ℝ) ≤ (2 : ℝ) ^ (X : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast hX
  change (((sr2lvkdFamAt S L W η N es inst π rd).frame φ).nOut : ℝ) *
      (2 : ℝ) ^ ((((sr2lvkdEnt L W η N es).2 * sr2lvkdT L W η N es : ℕ) : ℝ) *
        incMixPrice (sr2lvkdEnt L W η N es).1) * (2 : ℝ) ^ w ≤ _
  set P := (((sr2lvkdEnt L W η N es).2 * sr2lvkdT L W η N es : ℕ) : ℝ) *
    incMixPrice (sr2lvkdEnt L W η N es).1
  obtain ⟨_, _, _, hinv⟩ := hset xs hdom
  have hw0 : (0 : ℚ) ≤ S.w xs := by have := hinv.X_le; have := hinv.X_nonneg; linarith
  have hEw := srDyadicExpExact_le_mul n hw0
  have h2w : (2 : ℝ) ^ w ≤ 32 * (2 : ℝ) ^ ((n : ℝ) * (S.w xs : ℝ)) := by
    have h := hord.2
    have h' : ((2 ^ w : ℕ) : ℝ) ≤ 32 * ((2 ^ srDyadicExpExact n (S.w xs) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    refine h'.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hEw
  -- exponent arithmetic
  have hσ : (0 : ℝ) < (sr2LSlack : ℝ) := by exact_mod_cast sr2LSlack_pos
  have hled := sr2lvkdp_mix hL hW hdense hdom
  have hsplit : L.mix xs (fun j => (sr2lvkdProd L W j).b + (L.blk j).w + sr2lvkdpQ L W j) =
      L.mix xs (fun j => (sr2lvkdProd L W j).b) + S.w xs + L.mix xs (sr2lvkdpQ L W) := by
    rw [hL.w _ hdom, sr2lvkdd_mix_add, sr2lvkdd_mix_add]
  rw [hsplit] at hled
  have hledR := (Rat.cast_le (K := ℝ)).mpr hled
  push_cast at hledR
  have hK := sr2lvkdp_Keta_ge L hW hdense
  have hηR : (0 : ℝ) ≤ η := by exact_mod_cast hη
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  set r : ℝ := ((sr2fsF (S.st xs) - S.d xs + (sr2lvkdKeta L W : ℚ) * η : ℚ) : ℝ)
  have hr0 : 0 ≤ r := by
    simp only [r]; push_cast
    have := (mul_nonneg (Nat.cast_nonneg (sr2lvkdKeta L W)) hηR)
    have hq0 : (0 : ℝ) ≤ ((L.mix xs (sr2lvkdpQ L W) : ℚ) : ℝ) := by
      exact_mod_cast sr2lvkdd_mix_ge hL hdom _ (sr2lvkdp_Q_nonneg hW)
    have hb0 : (0 : ℝ) ≤ ((L.mix xs (fun j => (sr2lvkdProd L W j).b) : ℚ) : ℝ) := by
      have : sr2LSlack ≤ L.mix xs (fun j => (sr2lvkdProd L W j).b) :=
        sr2lvkdd_mix_ge hL hdom _ (fun j => (hW j).product.b_pos)
      have := sr2LSlack_pos
      exact_mod_cast (by linarith : (0 : ℚ) ≤ L.mix xs (fun j => (sr2lvkdProd L W j).b))
    have : (0 : ℝ) ≤ (S.w xs : ℝ) := by exact_mod_cast hw0
    linarith
  have hexp : (X : ℝ) + P + (n : ℝ) * (S.w xs : ℝ) ≤
      ((2 * L.nb + 2 : ℝ) + sr2lvkdpCq L W) + (n : ℝ) * r := by
    have hnη : (n : ℝ) * η * ((∑ j, (sr2lvkdpQ L W j : ℝ)) + 1) / (sr2LSlack : ℝ) + n * η ≤
        n * ((sr2lvkdKeta L W : ℝ) * η) := by
      have e : (n : ℝ) * η * ((∑ j, (sr2lvkdpQ L W j : ℝ)) + 1) / (sr2LSlack : ℝ) + n * η =
          n * η * (1 + ((∑ j, (sr2lvkdpQ L W j : ℝ)) + 1) / (sr2LSlack : ℝ)) := by ring
      rw [e, mul_assoc, mul_comm (η : ℝ)]
      have := mul_nonneg hn hηR
      nlinarith
    simp only [r]; push_cast
    have hnσ : 0 ≤ (n : ℝ) * (sr2LSlack : ℝ) := mul_nonneg hn hσ.le
    nlinarith
  calc (((sr2lvkdFamAt S L W η N es inst π rd).frame φ).nOut : ℝ) * (2 : ℝ) ^ P * (2 : ℝ) ^ w
      ≤ (2 : ℝ) ^ (X : ℝ) * (2 : ℝ) ^ P * (32 * (2 : ℝ) ^ ((n : ℝ) * (S.w xs : ℝ))) := by
        gcongr
    _ = 32 * (2 : ℝ) ^ ((X : ℝ) + P + (n : ℝ) * (S.w xs : ℝ)) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]; ring
    _ ≤ 32 * (2 : ℝ) ^ (((2 * L.nb + 2 : ℝ) + sr2lvkdpCq L W) + (n : ℝ) * r) := by
        gcongr; norm_num
    _ = sr2lvkdpC L W * (2 : ℝ) ^ ((n : ℝ) * r) := by
        rw [Real.rpow_add (by norm_num)]; unfold sr2lvkdpC; ring
    _ ≤ sr2lvkdpC L W * (N : ℝ) ^ r := by
        gcongr
        · unfold sr2lvkdpC; positivity
        · exact sr2lvkdp_two_rpow_le hN hr0
    _ ≤ sr2lcPow (sr2lvkdpC L W) K0 N (sr2fsF (S.st xs) - S.d xs + (sr2lvkdKeta L W : ℚ) * η) := by
        unfold sr2lcPow
        have hC : 0 ≤ sr2lvkdpC L W := by unfold sr2lvkdpC; positivity
        have hlog : (1 : ℝ) ≤ (Real.log (N : ℝ) + 1) ^ K0 := one_le_pow₀ (by
          have := Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N); linarith)
        have hNr : 0 ≤ (N : ℝ) ^ r := by positivity
        calc sr2lvkdpC L W * (N : ℝ) ^ r = sr2lvkdpC L W * 1 * (N : ℝ) ^ r := by ring
          _ ≤ _ := by gcongr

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
# Shared-rows 2.8532298: the dense visible family, size fields (`ModSr2LayVisKindFamSize`)

Prefix `sr2lvkds`. For `fam = sr2lvkdFamAt S L W η N es inst π rd` (all words unprojected):
* `sr2lvkds_hLr`: the grouping hypothesis `K·M ≤ Lr` once `K·M ≤ log₂ N` (`η ≥ 0`);
* `sr2lvkds_isize`: the `isize` field, constant `9 · sr2lvkdpC L W` (every array of the product
  is a pair of axes, `≤ l + c ≤ q`, so `incSize ≤ 9 · 2^{price bits} · 2^w`);
* `sr2lvkds_tlog`, `sr2lvkds_tsz`: `M t ≤ Lr + M nb` and `n ≤ nb · B · M t`;
* `sr2lvkds_keycls`: key classes `≤ 2^{nK} ≤ N^k`;
* `sr2lvkds_sz`: digits, radix, classes, outer bins, pool box `≤ N^{K0}`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Generic size helpers -/

/-- `2^a ≤ N^K` when `a ≤ log₂ N · K`. -/
theorem sr2lvkds_two_pow_le {N a K : ℕ} (hN : 1 ≤ N) (h : a ≤ Nat.log2 N * K) :
    2 ^ a ≤ N ^ K := by
  refine (Nat.pow_le_pow_right two_pos h).trans ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) K




/-! ## 2. The grouping hypothesis -/

/-- **`K·M ≤ Lr`** once `K·M ≤ log₂ N`. -/
theorem sr2lvkds_hLr (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) {N : ℕ}
    (h : sr2lvkdK L W * sr2lvkdM L W ≤ Nat.log2 N) :
    (sr2lvkdK L W : ℝ) * sr2lvkdM L W ≤ sr2lvkdLr L η N := by
  have h1 : ((sr2lvkdK L W * sr2lvkdM L W : ℕ) : ℝ) ≤ (Nat.log2 N : ℝ) := by exact_mod_cast h
  push_cast at h1
  unfold sr2lvkdLr
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have h2 : (Nat.log2 N : ℚ) ≤ (Nat.log2 N : ℚ) * (1 + η / sr2LSlack) +
      (2 * L.nb + 4) / sr2LSlack := by
    have : 0 ≤ (Nat.log2 N : ℚ) * (η / sr2LSlack) := by positivity
    have : 0 ≤ (2 * (L.nb : ℚ) + 4) / sr2LSlack := by positivity
    nlinarith
  have h3 : ((Nat.log2 N : ℚ) : ℝ) ≤ (((Nat.log2 N : ℚ) * (1 + η / sr2LSlack) +
      (2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) := by exact_mod_cast h2
  push_cast at h3 ⊢
  linarith

/-- `N0 = 2^{K M}` gives the grouping hypothesis. -/
theorem sr2lvkds_hLr_of {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {N : ℕ}
    (hN : 2 ^ (sr2lvkdK L W * sr2lvkdM L W) ≤ N) :
    sr2lvkdK L W * sr2lvkdM L W ≤ Nat.log2 N := by
  have hN0 : N ≠ 0 := by have := Nat.one_le_two_pow (n := sr2lvkdK L W * sr2lvkdM L W); omega
  exact (Nat.le_log2 hN0).2 hN

/-! ## 3. The `isize` field -/

/-- Two axes with `a + b ≤ q` cost at most the price bits. -/
theorem sr2lvkds_pair_le {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hdense : ∀ j, (W j).proj = none) (η : ℚ) (N : ℕ) (es : List ℕ) (a b : Fin L.nb → ℚ)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (hab : ∀ j, a j + b j ≤ sr2lvkdpQ L W j) :
    (((∑ j, sr2lvkdKs L W η N es j * ⌊(sr2lvkdM L W : ℚ) * a j⌋₊ +
        ∑ j, sr2lvkdKs L W η N es j * ⌊(sr2lvkdM L W : ℚ) * b j⌋₊) * sr2lvkdT L W η N es : ℕ) : ℝ) ≤
      (((sr2lvkdEnt L W η N es).2 * sr2lvkdT L W η N es : ℕ) : ℝ) *
        incMixPrice (sr2lvkdEnt L W η N es).1 := by
  have hprice : incMixPrice (sr2lvkdEnt L W η N es).1 =
      ∑ j, (sr2lvkdKs L W η N es j : ℝ) * ((sr2lvkdpQ L W j : ℚ) : ℝ) := by
    simp only [sr2lvkdEnt, sr2itFactors_price, sr2lvkdp_price_eq hW hdense]
  rw [hprice]
  have hM : (0 : ℝ) ≤ sr2lvkdM L W := Nat.cast_nonneg _
  have hMq : (0 : ℚ) ≤ sr2lvkdM L W := Nat.cast_nonneg _
  have key : ∀ j, ((sr2lvkdKs L W η N es j * ⌊(sr2lvkdM L W : ℚ) * a j⌋₊ +
      sr2lvkdKs L W η N es j * ⌊(sr2lvkdM L W : ℚ) * b j⌋₊ : ℕ) : ℝ) ≤
      (sr2lvkdM L W : ℝ) * ((sr2lvkdKs L W η N es j : ℝ) * ((sr2lvkdpQ L W j : ℚ) : ℝ)) := by
    intro j
    have h1 : ((⌊(sr2lvkdM L W : ℚ) * a j⌋₊ : ℕ) : ℚ) ≤ (sr2lvkdM L W : ℚ) * a j :=
      Nat.floor_le (mul_nonneg hMq (ha j))
    have h2 : ((⌊(sr2lvkdM L W : ℚ) * b j⌋₊ : ℕ) : ℚ) ≤ (sr2lvkdM L W : ℚ) * b j :=
      Nat.floor_le (mul_nonneg hMq (hb j))
    have h3 := hab j
    have h4 : ((⌊(sr2lvkdM L W : ℚ) * a j⌋₊ : ℕ) : ℚ) + ((⌊(sr2lvkdM L W : ℚ) * b j⌋₊ : ℕ) : ℚ) ≤
        (sr2lvkdM L W : ℚ) * sr2lvkdpQ L W j := by nlinarith
    have h5 : ((((⌊(sr2lvkdM L W : ℚ) * a j⌋₊ : ℕ) : ℚ) + ((⌊(sr2lvkdM L W : ℚ) * b j⌋₊ : ℕ) : ℚ) : ℚ) : ℝ) ≤
        (((sr2lvkdM L W : ℚ) * sr2lvkdpQ L W j : ℚ) : ℝ) := by exact_mod_cast h4
    push_cast at h5 ⊢
    have hk : (0 : ℝ) ≤ sr2lvkdKs L W η N es j := Nat.cast_nonneg _
    nlinarith
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin L.nb))) => key j
  rw [← Finset.mul_sum] at hsum
  push_cast at hsum ⊢
  rw [← Finset.sum_add_distrib]
  have ht : (0 : ℝ) ≤ sr2lvkdT L W η N es := Nat.cast_nonneg _
  have e : ((sr2lvkdEnt L W η N es).2 : ℝ) = sr2lvkdM L W := rfl
  rw [e]
  nlinarith

/-- **The `isize` field** of the dense visible family, constant `9 · sr2lvkdpC L W`. -/
theorem sr2lvkds_isize {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hdense : ∀ j, (W j).proj = none) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es))
    (hLr : (sr2lvkdK L W : ℝ) * sr2lvkdM L W ≤ sr2lvkdLr L η N)
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (rd : Sr2lcRd numI w)
    (hP : nP ≤ srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - S.w (sr2lvkdXs N es) + η))
    (hord : Sr2TightOrd N (S.w (sr2lvkdXs N es)) w) (K0 : ℕ) (φ) :
    (((sr2lvkdFamAt S L W η N es inst π rd).frame φ).nOut : ℝ) *
        (incSize ((sr2lvkdFamAt S L W η N es inst π rd).frame φ).dims
          ((sr2lvkdFamAt S L W η N es inst π rd).frame φ).t (2 * 2 ^ w) : ℝ) ≤
      sr2lcPow (9 * sr2lvkdpC L W) K0 N (sr2fsF (S.st (sr2lvkdXs N es)) - S.d (sr2lvkdXs N es) +
        (sr2lvkdKeta L W : ℚ) * η) := by
  have hprice := sr2lvkdp_price hL hset hW hdense hη hN hdom hLr inst π rd hP hord K0 φ
  set F := (sr2lvkdFamAt S L W η N es inst π rd).frame φ with hFd
  have hent : F.ent = sr2lvkdEnt L W η N es := rfl
  have ht : F.t = sr2lvkdT L W η N es := rfl
  set P : ℝ := ((F.ent.2 * F.t : ℕ) : ℝ) * incMixPrice F.ent.1 with hPd
  have hdims : F.dims = ⟨2 ^ ∑ j, sr2lvkdKs L W η N es j * ⌊(sr2lvkdM L W : ℚ) * (sr2lvkdProd L W j).c⌋₊,
      2 ^ ∑ j, sr2lvkdKs L W η N es j * ⌊(sr2lvkdM L W : ℚ) * (sr2lvkdProd L W j).u⌋₊,
      2 ^ ∑ j, sr2lvkdKs L W η N es j * ⌊(sr2lvkdM L W : ℚ) * (sr2lvkdProd L W j).l⌋₊,
      1, 1, 1⟩ := by
    change incMixDims F.ent.1 F.ent.2 = _
    rw [hent]; exact sr2lvkdd_ent_dims L W hdense η N es
  set Ec := ∑ j, sr2lvkdKs L W η N es j * ⌊(sr2lvkdM L W : ℚ) * (sr2lvkdProd L W j).c⌋₊
  set Eu := ∑ j, sr2lvkdKs L W η N es j * ⌊(sr2lvkdM L W : ℚ) * (sr2lvkdProd L W j).u⌋₊
  set El := ∑ j, sr2lvkdKs L W η N es j * ⌊(sr2lvkdM L W : ℚ) * (sr2lvkdProd L W j).l⌋₊
  have hσ := sr2LSlack_pos
  have hl := sr2lvkdd_l hW; have hu := sr2lvkdd_u hW; have hc := sr2lvkdd_c hW
  have hq := sr2lvkdp_Q_ge hW
  have hul : ∀ j, sr2LSlack ≤ (sr2lvkdProd L W j).l - (sr2lvkdProd L W j).u :=
    fun j => (hW j).product.u_lt_l
  have huc : ∀ j, sr2LSlack ≤ (sr2lvkdProd L W j).c - (sr2lvkdProd L W j).u :=
    fun j => (hW j).product.u_lt_c
  have hP1 := sr2lvkds_pair_le hW hdense η N es (fun j => (sr2lvkdProd L W j).u)
    (fun j => (sr2lvkdProd L W j).l) (fun j => by linarith [hu j]) (fun j => by linarith [hl j])
    (fun j => by have := hq j; have := huc j; linarith)
  have hP2 := sr2lvkds_pair_le hW hdense η N es (fun j => (sr2lvkdProd L W j).c)
    (fun j => (sr2lvkdProd L W j).u) (fun j => by linarith [hc j]) (fun j => by linarith [hu j])
    (fun j => by have := hq j; have := hul j; linarith)
  have hP3 := sr2lvkds_pair_le hW hdense η N es (fun j => (sr2lvkdProd L W j).c)
    (fun j => (sr2lvkdProd L W j).l) (fun j => by linarith [hc j]) (fun j => by linarith [hl j])
    (fun j => by have := hq j; linarith)
  have hpow : ∀ e : ℕ, (e : ℝ) ≤ P → (2 : ℝ) ^ e ≤ (2 : ℝ) ^ P := fun e he => by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he
  have hX1 : (2 : ℝ) ^ ((Eu + El) * sr2lvkdT L W η N es) ≤ (2 : ℝ) ^ P := hpow _ hP1
  have hX2 : (2 : ℝ) ^ ((Ec + Eu) * sr2lvkdT L W η N es) ≤ (2 : ℝ) ^ P := hpow _ hP2
  have hX3 : (2 : ℝ) ^ ((Ec + El) * sr2lvkdT L W η N es) ≤ (2 : ℝ) ^ P := hpow _ hP3
  have hP0 : (1 : ℝ) ≤ (2 : ℝ) ^ P :=
    Real.one_le_rpow (by norm_num) ((Nat.cast_nonneg _).trans hP1)
  have hsize : (incSize F.dims F.t (2 * 2 ^ w) : ℝ) ≤ 9 * (2 : ℝ) ^ P * (2 : ℝ) ^ w := by
    have e : ∀ a b T : ℕ, (2 ^ a) ^ T * (2 ^ b) ^ T = 2 ^ ((a + b) * T) := fun a b T => by
      rw [← pow_mul, ← pow_mul, ← pow_add, add_mul]
    have hn : incSize F.dims F.t (2 * 2 ^ w) ≤
        1 + 2 ^ ((Eu + El) * sr2lvkdT L W η N es) * (2 * 2 ^ w) +
          2 ^ ((Ec + Eu) * sr2lvkdT L W η N es) * (2 * 2 ^ w) +
          2 ^ ((Ec + El) * sr2lvkdT L W η N es) * (2 * (2 * 2 ^ w)) := by
      rw [hdims, ht]; unfold incSize; simp only [one_pow, mul_one]
      rw [e, e, e]
      gcongr
      exact Nat.sub_le _ _
    have hnR : (incSize F.dims F.t (2 * 2 ^ w) : ℝ) ≤
        1 + (2 : ℝ) ^ ((Eu + El) * sr2lvkdT L W η N es) * (2 * 2 ^ w) +
          (2 : ℝ) ^ ((Ec + Eu) * sr2lvkdT L W η N es) * (2 * 2 ^ w) +
          (2 : ℝ) ^ ((Ec + El) * sr2lvkdT L W η N es) * (2 * (2 * 2 ^ w)) := by
      exact_mod_cast hn
    have hw1 : (1 : ℝ) ≤ (2 : ℝ) ^ w := one_le_pow₀ (by norm_num)
    have hw0 : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ w := by positivity
    have m1 := mul_le_mul_of_nonneg_right hX1 hw0
    have m2 := mul_le_mul_of_nonneg_right hX2 hw0
    have m3 := mul_le_mul_of_nonneg_right hX3 (by positivity : (0 : ℝ) ≤ 2 * (2 * (2 : ℝ) ^ w))
    have m4 : (1 : ℝ) ≤ (2 : ℝ) ^ P * (2 : ℝ) ^ w := one_le_mul_of_one_le_of_one_le hP0 hw1
    nlinarith
  have hO : (0 : ℝ) ≤ (F.nOut : ℝ) := Nat.cast_nonneg _
  have hw0 : (0 : ℝ) ≤ (2 : ℝ) ^ w := by positivity
  calc (F.nOut : ℝ) * (incSize F.dims F.t (2 * 2 ^ w) : ℝ)
      ≤ (F.nOut : ℝ) * (9 * (2 : ℝ) ^ P * (2 : ℝ) ^ w) := mul_le_mul_of_nonneg_left hsize hO
    _ = 9 * ((F.nOut : ℝ) * (2 : ℝ) ^ P * (2 : ℝ) ^ w) := by ring
    _ ≤ 9 * sr2lcPow (sr2lvkdpC L W) K0 N (sr2fsF (S.st (sr2lvkdXs N es)) -
          S.d (sr2lvkdXs N es) + (sr2lvkdKeta L W : ℚ) * η) := by gcongr
    _ = _ := by unfold sr2lcPow; ring

/-! ## 4. `tlog` and `tsz` -/

/-- A mixture is at most the sum of absolute values. -/
theorem sr2lvkds_mix_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {xs : List ℚ}
    (hdom : S.dom xs) (a : Fin L.nb → ℚ) : L.mix xs a ≤ ∑ j, |a j| := by
  unfold Sr2LaySpec.mix
  refine Finset.sum_le_sum fun j _ => ?_
  have h0 := hL.lam_nonneg xs hdom j
  have h1 : L.lam xs j ≤ 1 := by
    have h := Finset.single_le_sum (f := fun i => L.lam xs i)
      (fun i _ => hL.lam_nonneg xs hdom i) (mem_univ j)
    rw [hL.lam_sum xs hdom] at h; exact h
  calc L.lam xs j * a j ≤ L.lam xs j * |a j| := mul_le_mul_of_nonneg_left (le_abs_self _) h0
    _ ≤ 1 * |a j| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = |a j| := one_mul _

theorem sr2lvkds_Lr_ge (L : Sr2LaySpec) {η : ℚ} (hη : 0 ≤ η) (N : ℕ) :
    (Nat.log2 N : ℝ) ≤ sr2lvkdLr L η N := by
  have h := sr2lvkds_hLr L (W := fun _ => ⟨0, 0, 0, 0, none, []⟩) hη (N := N)
  unfold sr2lvkdLr
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have h2 : (Nat.log2 N : ℚ) ≤ (Nat.log2 N : ℚ) * (1 + η / sr2LSlack) +
      (2 * L.nb + 4) / sr2LSlack := by
    have : 0 ≤ (Nat.log2 N : ℚ) * (η / sr2LSlack) := mul_nonneg (Nat.cast_nonneg _) (div_nonneg hη hσ.le)
    have : 0 ≤ (2 * (L.nb : ℚ) + 4) / sr2LSlack := div_nonneg (by positivity) hσ.le
    nlinarith
  exact_mod_cast h2

/-- `M t ≤ Lr + M nb`. -/
theorem sr2lvkds_Mt_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es)) :
    ((sr2lvkdM L W * sr2lvkdT L W η N es : ℕ) : ℝ) ≤
      sr2lvkdLr L η N + sr2lvkdM L W * L.nb := by
  have hM : (0 : ℝ) < sr2lvkdM L W := by exact_mod_cast sr2lvkdm_M_pos L W
  have hLr0 : 0 ≤ sr2lvkdLr L η N := (Nat.cast_nonneg _).trans (sr2lvkds_Lr_ge L hη N)
  have ht : sr2lvkdT L W η N es ≤ ∑ j, sr2lvkdNs L W η N es j := Nat.div_le_self _ _
  have hlam : ∀ j, (0 : ℝ) ≤ ((L.lam (sr2lvkdXs N es) j : ℚ) : ℝ) := fun j => by
    exact_mod_cast hL.lam_nonneg _ hdom j
  have hns : ∀ j, (sr2lvkdNs L W η N es j : ℝ) ≤
      ((L.lam (sr2lvkdXs N es) j : ℚ) : ℝ) * sr2lvkdLr L η N / sr2lvkdM L W + 1 := fun j => by
    unfold sr2lvkdNs sr2lnkNs
    exact (Nat.ceil_lt_add_one (by have := hlam j; positivity)).le
  have hsum : ∑ j, (((L.lam (sr2lvkdXs N es) j : ℚ) : ℝ) * sr2lvkdLr L η N / sr2lvkdM L W + 1) =
      sr2lvkdLr L η N / sr2lvkdM L W + L.nb := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Rat.cast_sum,
      hL.lam_sum _ hdom]
    simp
  have h1 : (sr2lvkdT L W η N es : ℝ) ≤ sr2lvkdLr L η N / sr2lvkdM L W + L.nb := by
    calc (sr2lvkdT L W η N es : ℝ) ≤ ((∑ j, sr2lvkdNs L W η N es j : ℕ) : ℝ) := by exact_mod_cast ht
      _ = ∑ j, (sr2lvkdNs L W η N es j : ℝ) := by push_cast; rfl
      _ ≤ _ := (Finset.sum_le_sum fun j _ => hns j).trans hsum.le
  push_cast
  calc (sr2lvkdM L W : ℝ) * sr2lvkdT L W η N es
      ≤ (sr2lvkdM L W : ℝ) * (sr2lvkdLr L η N / sr2lvkdM L W + L.nb) :=
        mul_le_mul_of_nonneg_left h1 hM.le
    _ = _ := by field_simp

/-- **The `tlog` field.** -/
theorem sr2lvkds_tlog {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es)) {K0 : ℕ}
    (hK : (1 + (η : ℝ) / sr2LSlack) + (2 * L.nb + 4) / sr2LSlack +
      sr2lvkdM L W * L.nb ≤ K0) :
    sr2lvkdM L W * sr2lvkdT L W η N es ≤ K0 * (Nat.log2 N + 1) := by
  have h := sr2lvkds_Mt_le hL W hη hdom
  have hσ : (0 : ℝ) < sr2LSlack := by exact_mod_cast sr2LSlack_pos
  have hηR : (0 : ℝ) ≤ η := by exact_mod_cast hη
  have hLrE : sr2lvkdLr L η N = (Nat.log2 N : ℝ) * (1 + (η : ℝ) / sr2LSlack) +
      (2 * L.nb + 4) / sr2LSlack := by
    unfold sr2lvkdLr; push_cast; ring
  rw [hLrE] at h
  have ha : 0 ≤ (η : ℝ) / sr2LSlack := div_nonneg hηR hσ.le
  have hb : 0 ≤ (2 * (L.nb : ℝ) + 4) / sr2LSlack := div_nonneg (by positivity) hσ.le
  have hc : 0 ≤ (sr2lvkdM L W : ℝ) * L.nb := by positivity
  have h1 : 1 + (η : ℝ) / sr2LSlack ≤ K0 := by linarith
  have h2 : (2 * (L.nb : ℝ) + 4) / sr2LSlack + sr2lvkdM L W * L.nb ≤ K0 := by linarith
  have hn : (0 : ℝ) ≤ Nat.log2 N := Nat.cast_nonneg _
  have h3 : (Nat.log2 N : ℝ) * (1 + (η : ℝ) / sr2LSlack) ≤ (Nat.log2 N : ℝ) * K0 :=
    mul_le_mul_of_nonneg_left h1 hn
  have : ((sr2lvkdM L W * sr2lvkdT L W η N es : ℕ) : ℝ) ≤ ((K0 * (Nat.log2 N + 1) : ℕ) : ℝ) := by
    push_cast at h ⊢; nlinarith
  exact_mod_cast this

/-- **The `tsz` field.** -/
theorem sr2lvkds_tsz {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es))
    (hLr : (sr2lvkdK L W : ℝ) * sr2lvkdM L W ≤ sr2lvkdLr L η N)
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    (hsz : Sr2SizeEta N (S.st (sr2lvkdXs N es)) η inst) {K0 : ℕ}
    (hK : (1 + (η : ℝ) / sr2LSlack) + (2 * L.nb + 4) / sr2LSlack +
      sr2lvkdM L W * L.nb ≤ K0)
    (hK2 : (L.nb * sr2lvkdB L W : ℝ) * (3 + 2 * η) ≤ K0) :
    sr2lvkdT L W η N es ≤ K0 * (Nat.log2 N + 1) ∧
      numR * numJ ≤ 2 ^ (sr2lvkdM L W * sr2lvkdT L W η N es * K0) := by
  have htl := sr2lvkds_tlog hL W hη hdom hK
  have hM1 : 1 ≤ sr2lvkdM L W := sr2lvkdm_M_pos L W
  refine ⟨(Nat.le_mul_of_pos_left _ hM1).trans htl, ?_⟩
  set xs := sr2lvkdXs N es
  set n := Nat.log2 N
  obtain ⟨_, _, _, hinv⟩ := hset xs hdom
  have hFle := hF xs hdom
  simp only [sr2fsF] at hFle
  have := hinv.X_nonneg; have := hinv.G_nonneg; have := hinv.G_lt; have := hinv.w_lt
  have := hinv.A_gt; have := hinv.B_gt; have := hinv.RG; have := hinv.X_le
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hR0 : (0 : ℚ) ≤ (S.st xs).R + η := by linarith
  have hB0 : (0 : ℚ) ≤ (S.st xs).B - (S.st xs).G + η := by linarith
  have hd1 := srDyadicExpExact_le_mul n hR0
  have hd2 := srDyadicExpExact_le_mul n hB0
  obtain ⟨_, hks, hcov, _⟩ := sr2lvkdm_group hL W hdom hLr (fun _ => 0) (fun _ => le_rfl)
  -- `n ≤ Lr ≤ nb B M t`
  have hcovS : sr2lvkdLr L η N ≤ (L.nb * sr2lvkdB L W : ℝ) *
      ((sr2lvkdM L W * sr2lvkdT L W η N es : ℕ) : ℝ) := by
    have e : sr2lvkdLr L η N = ∑ j, ((L.lam xs j : ℚ) : ℝ) * sr2lvkdLr L η N := by
      rw [← Finset.sum_mul, ← Rat.cast_sum, hL.lam_sum _ hdom]; simp
    rw [e]
    calc ∑ j, ((L.lam xs j : ℚ) : ℝ) * sr2lvkdLr L η N
        ≤ ∑ _j : Fin L.nb, (sr2lvkdB L W : ℝ) * ((sr2lvkdM L W * sr2lvkdT L W η N es : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun j _ => (hcov j).trans ?_
          have : sr2lvkdT L W η N es * sr2lvkdKs L W η N es j * sr2lvkdM L W ≤
              sr2lvkdB L W * (sr2lvkdM L W * sr2lvkdT L W η N es) := by
            calc _ = sr2lvkdKs L W η N es j * (sr2lvkdM L W * sr2lvkdT L W η N es) := by ring
              _ ≤ _ := Nat.mul_le_mul_right _ (hks j)
          exact_mod_cast this
      _ = _ := by simp; ring
  have hn := sr2lvkds_Lr_ge L hη N
  set Mt : ℝ := ((sr2lvkdM L W * sr2lvkdT L W η N es : ℕ) : ℝ)
  have hMt : 0 ≤ Mt := Nat.cast_nonneg _
  have hηR : (0 : ℝ) ≤ η := by exact_mod_cast hη
  have hrate : ((S.st xs).R : ℝ) + η + (((S.st xs).B : ℝ) - (S.st xs).G + η) ≤ 3 + 2 * η := by
    have : (S.st xs).R + η + ((S.st xs).B - (S.st xs).G + η) ≤ 3 + 2 * η := by linarith
    exact_mod_cast this
  have hexp : ((srDyadicExpExact n ((S.st xs).R + η) + srDyadicExpExact n ((S.st xs).B -
      (S.st xs).G + η) : ℕ) : ℝ) ≤ ((sr2lvkdM L W * sr2lvkdT L W η N es * K0 : ℕ) : ℝ) := by
    push_cast at hd1 hd2 hrate ⊢
    have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have h1 : (n : ℝ) * ((S.st xs).R + η) + n * ((S.st xs).B - (S.st xs).G + η) ≤
        n * (3 + 2 * η) := by nlinarith
    have h2 : (n : ℝ) * (3 + 2 * η) ≤ (L.nb * sr2lvkdB L W : ℝ) * Mt * (3 + 2 * η) := by
      have : (0 : ℝ) ≤ 3 + 2 * η := by linarith
      nlinarith
    have h3 : (L.nb * sr2lvkdB L W : ℝ) * Mt * (3 + 2 * η) ≤ Mt * K0 := by nlinarith
    simp only [Mt] at h2 h3; push_cast at h2 h3
    nlinarith
  have hexpN : srDyadicExpExact n ((S.st xs).R + η) + srDyadicExpExact n ((S.st xs).B -
      (S.st xs).G + η) ≤ sr2lvkdM L W * sr2lvkdT L W η N es * K0 := by exact_mod_cast hexp
  calc numR * numJ ≤ srExpSizeExact N ((S.st xs).R + η) *
        srExpSizeExact N ((S.st xs).B - (S.st xs).G + η) := Nat.mul_le_mul hsz.1 hsz.2.2.1
    _ = 2 ^ (srDyadicExpExact n ((S.st xs).R + η) + srDyadicExpExact n ((S.st xs).B -
        (S.st xs).G + η)) := by unfold srExpSizeExact; rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hexpN

/-! ## 5. `keycls` -/

/-- **The `keycls` field.** -/
theorem sr2lvkds_keycls (S : Sr2NodeSpec) {L : Sr2LaySpec} (hset : Sr2StepSetup S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es)) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)
    {C0 : ℝ} (hC : 1 ≤ C0) (K0 : ℕ) (φ)
    (D : Fin numR × Fin (sr2lvkdFamAt S L W η N es inst π rd).nPv) :
    (((Finset.univ.filter fun P =>
        ((sr2lvkdFamAt S L W η N es inst π rd).frame φ).bin P =
          ((sr2lvkdFamAt S L W η N es inst π rd).frame φ).bin D ∧
        ((sr2lvkdFamAt S L W η N es inst π rd).frame φ).row P =
          ((sr2lvkdFamAt S L W η N es inst π rd).frame φ).row D).card : ℕ) : ℝ) ≤
      sr2lcPow C0 K0 N (L.k (es.map (srExchRate N)) + η) := by
  set G := sr2lvkdGeoOf L W N es
  have hc := sr2lvl_keycls π (G.par (sr2lveWordN φ)) (G.par_ok _) (sr2lvkdEnt L W η N es)
    (sr2lvkdT L W η N es) D
  set xs := sr2lvkdXs N es
  obtain ⟨_, _, _, hinv⟩ := hset xs hdom
  have hk0 : (0 : ℚ) ≤ L.k xs := by have := hinv.k_pos; have := sr2LSlack_pos; linarith
  have hnK : ((G.par (sr2lveWordN φ)).nK : ℝ) ≤ (Nat.log2 N : ℝ) * ((L.k xs : ℚ) : ℝ) := by
    have h := Nat.floor_le (mul_nonneg hk0 (Nat.cast_nonneg (Nat.log2 N) : (0 : ℚ) ≤ Nat.log2 N))
    have h' : ((⌊L.k xs * (Nat.log2 N : ℚ)⌋₊ : ℕ) : ℝ) ≤ ((L.k xs * (Nat.log2 N : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    change ((⌊L.k xs * (Nat.log2 N : ℚ)⌋₊ : ℕ) : ℝ) ≤ _
    linarith
  have hkR : (0 : ℝ) ≤ ((L.k xs : ℚ) : ℝ) := by exact_mod_cast hk0
  have h1 : (2 : ℝ) ^ ((G.par (sr2lveWordN φ)).nK) ≤ (N : ℝ) ^ ((L.k xs : ℚ) : ℝ) := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hnK).trans
      (sr2lvkdp_two_rpow_le hN hkR)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (N : ℝ) ^ ((L.k xs : ℚ) : ℝ) ≤ (N : ℝ) ^ (((L.k xs + η : ℚ)) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith [(by exact_mod_cast hη : (0 : ℝ) ≤ η)])
  have h3 : (N : ℝ) ^ (((L.k xs + η : ℚ)) : ℝ) ≤ sr2lcPow C0 K0 N (L.k xs + η) := by
    unfold sr2lcPow
    have hlog : (1 : ℝ) ≤ (Real.log (N : ℝ) + 1) ^ K0 :=
      one_le_pow₀ (by linarith [Real.log_nonneg hN1])
    have : (0 : ℝ) ≤ (N : ℝ) ^ (((L.k xs + η : ℚ)) : ℝ) := by positivity
    nlinarith [mul_le_mul hC hlog zero_le_one (by linarith)]
  have hc' : (((Finset.univ.filter fun P =>
        ((sr2lvkdFamAt S L W η N es inst π rd).frame φ).bin P =
          ((sr2lvkdFamAt S L W η N es inst π rd).frame φ).bin D ∧
        ((sr2lvkdFamAt S L W η N es inst π rd).frame φ).row P =
          ((sr2lvkdFamAt S L W η N es inst π rd).frame φ).row D).card : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((G.par (sr2lveWordN φ)).nK) := by exact_mod_cast hc
  exact hc'.trans (h1.trans (h2.trans h3))

/-! ## 6. `sz` -/

/-- The geometry constant `Σ_j (|m| + |f| + |R − m| + |o| + |b|)`. -/
noncomputable def sr2lvkdsCw (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℝ :=
  ((∑ j, (|(W j).m| + |(W j).f| + |(L.blk j).s.R - (W j).m| + |(W j).o| +
    |(sr2lvkdProd L W j).b|) : ℚ) : ℝ)

theorem sr2lvkds_two_pow_le' {N e K0 : ℕ} (hN : 1 ≤ N) (h : (e : ℝ) ≤ (Nat.log2 N : ℝ) * K0) :
    2 ^ e ≤ N ^ K0 :=
  sr2lvkds_two_pow_le hN (by exact_mod_cast h)

theorem sr2lvkds_floor_le_abs {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {xs : List ℚ} (hdom : S.dom xs) (n : ℕ) (a : Fin L.nb → ℚ) (ha : ∀ j, 0 ≤ a j) :
    ((∑ j, ⌊L.lam xs j * a j * (n : ℚ)⌋₊ : ℕ) : ℝ) ≤ (n : ℝ) * ((∑ j, |a j| : ℚ) : ℝ) :=
  (sr2lvkdd_floor_sum_le hL hdom n a ha).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast sr2lvkds_mix_le hL hdom a) (Nat.cast_nonneg _))

/-- **The `sz` field** (at every digit vector). -/
theorem sr2lvkds_sz {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {η : ℚ} (hη : 0 ≤ η)
    {N : ℕ} (hN : 2 ≤ N) {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (rd : Sr2lcRd numI w) (hsz : Sr2SizeEta N (S.st (sr2lvkdXs N es)) η inst)
    (hP : nP ≤ srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - S.w (sr2lvkdXs N es) + η))
    {K0 : ℕ} (hK : sr2lvkdsCw L W + 2 * L.nb + 6 + 2 * (η : ℝ) ≤ K0) :
    (sr2lvkdFamAt S L W η N es inst π rd).nd ≤ N ^ K0 ∧
      (sr2lvkdFamAt S L W η N es inst π rd).rad ≤ N ^ K0 ∧
      (∀ φ, (((sr2lvkdFamAt S L W η N es inst π rd).frame φ).nCls ≤ N ^ K0 ∧
        ((sr2lvkdFamAt S L W η N es inst π rd).frame φ).nOut ≤ N ^ K0 ∧
        ((sr2lvkdFamAt S L W η N es inst π rd).frame φ).nCls ≤
          numR * (sr2lvkdFamAt S L W η N es inst π rd).nPv)) ∧
      (sr2lvkdFamAt S L W η N es inst π rd).nPv ≤ N ^ K0 := by
  set xs := sr2lvkdXs N es
  set n := Nat.log2 N
  set G := sr2lvkdGeoOf L W N es
  have hN1 : 1 ≤ N := by omega
  have hn1 : 1 ≤ n := (Nat.le_log2 (by omega)).2 (by simpa using hN)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨_, _, _, hinv⟩ := hset xs hdom
  have hFle := hF xs hdom
  simp only [sr2fsF] at hFle
  have := hinv.X_nonneg; have := hinv.G_nonneg; have := hinv.G_lt; have := hinv.w_lt
  have := hinv.A_gt; have := hinv.B_gt; have := hinv.RG; have := hinv.X_le; have := hinv.dk
  have := hinv.k_pos; have := hinv.d_pos
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hηR : (0 : ℝ) ≤ η := by exact_mod_cast hη
  have hab : ∀ j, (0 : ℚ) ≤ |(W j).m| + |(W j).f| + |(L.blk j).s.R - (W j).m| + |(W j).o| +
      |(sr2lvkdProd L W j).b| := fun j => by positivity
  have hCw : 0 ≤ sr2lvkdsCw L W := by
    unfold sr2lvkdsCw; exact_mod_cast Finset.sum_nonneg fun j _ => hab j
  have hnb : (0 : ℝ) ≤ L.nb := Nat.cast_nonneg _
  have hle : ∀ x : ℝ, x ≤ K0 → (n : ℝ) * x ≤ n * K0 := fun x hx =>
    mul_le_mul_of_nonneg_left hx (by positivity)
  -- the pool and row exponents
  have hR0 : (0 : ℚ) ≤ (S.st xs).R + η := by linarith
  have hP0 : (0 : ℚ) ≤ (S.st xs).B - S.w xs + η := by linarith
  have hd1 := srDyadicExpExact_le_mul n hR0
  have hdP := srDyadicExpExact_le_mul n hP0
  have hRB : (((S.st xs).R + η : ℚ) : ℝ) + (((S.st xs).B - S.w xs + η : ℚ) : ℝ) ≤ 3 + 2 * η := by
    have : (S.st xs).R + η + ((S.st xs).B - S.w xs + η) ≤ 3 + 2 * η := by linarith
    exact_mod_cast this
  have hPB : (((S.st xs).B - S.w xs + η : ℚ) : ℝ) ≤ 3 + 2 * η := by
    have : (S.st xs).B - S.w xs + η ≤ 3 + 2 * η := by linarith
    exact_mod_cast this
  have hnP : nP ≤ N ^ K0 :=
    hP.trans (sr2lvkds_two_pow_le' hN1 (hdP.trans (hle _ (by linarith))))
  have hCls : numR * nP ≤ N ^ K0 := by
    refine (Nat.mul_le_mul hsz.1 hP).trans ?_
    unfold srExpSizeExact; rw [← pow_add]
    apply sr2lvkds_two_pow_le' hN1
    have h1 := mul_le_mul_of_nonneg_left hRB (by positivity : (0 : ℝ) ≤ n)
    have h2 := hle (3 + 2 * η) (by linarith)
    push_cast
    linarith
  -- outer bins
  obtain ⟨X, hX, hXb⟩ := sr2lvkdp_nOut hL hset hW hη hdom hP
  have hbmix : ((L.mix xs (fun j => (sr2lvkdProd L W j).b) : ℚ) : ℝ) ≤ sr2lvkdsCw L W := by
    have h1 := sr2lvkds_mix_le hL hdom (fun j => (sr2lvkdProd L W j).b)
    have h2 : ∑ j, |(sr2lvkdProd L W j).b| ≤ ∑ j, (|(W j).m| + |(W j).f| +
        |(L.blk j).s.R - (W j).m| + |(W j).o| + |(sr2lvkdProd L W j).b|) :=
      Finset.sum_le_sum fun j _ => by
        have := abs_nonneg (W j).m; have := abs_nonneg (W j).f; have := abs_nonneg (W j).o
        have := abs_nonneg ((L.blk j).s.R - (W j).m); linarith
    unfold sr2lvkdsCw; exact_mod_cast h1.trans h2
  have hOut : 2 ^ X ≤ N ^ K0 := by
    apply sr2lvkds_two_pow_le' hN1
    have h1 := hle (sr2lvkdsCw L W + η + (2 * L.nb + 2)) (by linarith)
    have h2 : (n : ℝ) * (((L.mix xs (fun j => (sr2lvkdProd L W j).b) : ℚ) : ℝ) + η) ≤
        n * (sr2lvkdsCw L W + η) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : (2 * (L.nb : ℝ) + 2) ≤ n * (2 * L.nb + 2) := by nlinarith
    nlinarith
  -- digits
  have hk1 : L.k xs ≤ 1 := by linarith
  have hk0 : (0 : ℚ) ≤ L.k xs := by linarith
  have hnK : (G.nK : ℝ) ≤ n := by
    have h := Nat.floor_le (mul_nonneg hk0 (Nat.cast_nonneg n : (0 : ℚ) ≤ n))
    have h' : ((⌊L.k xs * (n : ℚ)⌋₊ : ℕ) : ℚ) ≤ n := h.trans (by nlinarith)
    change ((⌊L.k xs * (n : ℚ)⌋₊ : ℕ) : ℝ) ≤ n
    exact_mod_cast h'
  have hm : ∀ j, 0 ≤ (W j).m := fun j => by linarith [(hW j).m_pos]
  have hf : ∀ j, 0 ≤ (W j).f := fun j => by linarith [(hW j).f_pos]
  have hr : ∀ j, 0 ≤ (L.blk j).s.R - (W j).m := fun j => by linarith [(hW j).n_pos]
  have ho : ∀ j, 0 ≤ (W j).o := fun j => by
    rcases (hW j).o_pos with h | h
    · rw [h]
    · linarith
  have hNFO : G.NF + G.NO = ∑ j, ⌊L.lam xs j * (W j).m * (n : ℚ)⌋₊ +
      ∑ j, ⌊L.lam xs j * (W j).f * (n : ℚ)⌋₊ +
      (∑ j, ⌊L.lam xs j * ((L.blk j).s.R - (W j).m) * (n : ℚ)⌋₊ +
        ∑ j, ⌊L.lam xs j * (W j).o * (n : ℚ)⌋₊) := by
    simp only [G, Sr2lvkdGeo.NF, Sr2lvkdGeo.NO, Sr2lvkdGeo.wF, Sr2lvkdGeo.wO, sr2lvkdGeoOf,
      Finset.sum_add_distrib]
    rfl
  have e1 := sr2lvkds_floor_le_abs hL hdom n _ hm
  have e2 := sr2lvkds_floor_le_abs hL hdom n _ hf
  have e3 := sr2lvkds_floor_le_abs hL hdom n _ hr
  have e4 := sr2lvkds_floor_le_abs hL hdom n _ ho
  have hsum4 : ((∑ j, |(W j).m| : ℚ) : ℝ) + ((∑ j, |(W j).f| : ℚ) : ℝ) +
      ((∑ j, |(L.blk j).s.R - (W j).m| : ℚ) : ℝ) + ((∑ j, |(W j).o| : ℚ) : ℝ) ≤
      sr2lvkdsCw L W := by
    have h : (∑ j, |(W j).m| : ℚ) + (∑ j, |(W j).f|) + (∑ j, |(L.blk j).s.R - (W j).m|) +
        (∑ j, |(W j).o|) ≤ ∑ j, (|(W j).m| + |(W j).f| + |(L.blk j).s.R - (W j).m| + |(W j).o| +
          |(sr2lvkdProd L W j).b|) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => by have := abs_nonneg (sr2lvkdProd L W j).b; linarith
    unfold sr2lvkdsCw; exact_mod_cast h
  have hnd : G.nT * G.Bt ≤ N ^ K0 := by
    calc G.nT * G.Bt ≤ 2 ^ G.nK * 2 ^ (G.NF + G.NO) :=
          Nat.mul_le_mul_left _ (Nat.lt_two_pow_self).le
      _ = 2 ^ (G.nK + (G.NF + G.NO)) := (pow_add _ _ _).symm
      _ ≤ N ^ K0 := by
          apply sr2lvkds_two_pow_le' hN1
          rw [hNFO]; simp only [Nat.cast_add]
          have h1 := hle (1 + sr2lvkdsCw L W) (by linarith)
          have h2 := mul_le_mul_of_nonneg_left hsum4 (by positivity : (0 : ℝ) ≤ n)
          nlinarith
  have hrad : 2 ≤ N ^ K0 := by
    have : 2 ^ 1 ≤ N ^ K0 := sr2lvkds_two_pow_le' hN1 (by
      push_cast; have := hle 1 (by linarith); linarith)
    simpa using this
  exact ⟨hnd, hrad, fun φ => ⟨hCls, hX.trans hOut, le_rfl⟩, hnP⟩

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
# Shared-rows 2.8532298: the dense visible family, child fields (`ModSr2LayVisKindFamChild`)

Prefix `sr2lvkdc`. For `fam = sr2lvkdFamAt S L W η N es inst π rd` (all words unprojected):
every tuple has population `0` and crossing list `G.sig X₁ X₂` (`sr2lvkdc_mem`, `sr2lvkdc_tup`).
* the child of population `0` is `(R − σ/n, A, B − k, X, G + σ/n)` (`sr2lvkdc_child`);
* `σ_j ≤ min(mF, fF) + min(mO, fO)` (`sr2lvkdc_sigJ_le`), so `Σσ ≤ n R` (`child_R`) and
  `Σσ ≤ n mix cap` with `G + cap ≤ A` (`Sr2LaySpecOK.cross`, `hcap`) and `G + cap ≤ B − k`
  (`G < w`, `room`) (`child_G`);
* `pop_lt`, `sig_len`, `sig_le`;
* `sizes`: `cI = numI`, `capA ≤ inst.capA`, and the child names
  `cJ = SL · 2^{FF + FO − σ} (⌊nP / 2^{nK + FF + FO}⌋ + 1) ≤ N^{B − k − G − σ/n + η'}`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. The child state -/

theorem sr2lvkdc_pop {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) (j : Fin L.nb) :
    L.pop j 0 = (W j).pop := by
  unfold Sr2LaySpec.pop; rw [(hW j).pops]; rfl

theorem sr2lvkdc_np {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) : 0 < L.np := by
  have h := hL.np ⟨0, hL.nb_pos⟩
  rw [(hW _).pops] at h
  simp at h; omega

theorem sr2lvkdc_mix_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {xs : List ℚ} (hdom : S.dom xs) {f g : Fin L.nb → ℚ} (h : ∀ j, f j ≤ g j) :
    L.mix xs f ≤ L.mix xs g :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hL.lam_nonneg xs hdom j)

/-- **The child of a dense visible tuple** (population `0`, unswapped). -/
theorem sr2lvkdc_child {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) (N : ℕ) (es σs : List ℕ) :
    (sr2stChild S L N es σs 0 false).R =
        (S.st (es.map (srExchRate N))).R - srExchRate N σs.sum ∧
      (sr2stChild S L N es σs 0 false).A = (S.st (es.map (srExchRate N))).A ∧
      (sr2stChild S L N es σs 0 false).B =
        (S.st (es.map (srExchRate N))).B - L.k (es.map (srExchRate N)) ∧
      (sr2stChild S L N es σs 0 false).X = (S.st (es.map (srExchRate N))).X ∧
      (sr2stChild S L N es σs 0 false).G =
        (S.st (es.map (srExchRate N))).G + srExchRate N σs.sum := by
  have hk := sr2lvkdd_k hW (es.map (srExchRate N))
  have h0 : L.mix (es.map (srExchRate N)) (fun _ => (0 : ℚ)) = 0 := by simp [Sr2LaySpec.mix]
  simp only [sr2stChild, Sr2Lists.child, sr2lvkdc_pop hW, Sr2VisWord.pop, Bool.false_eq_true,
    ite_false, h0, ← hk]
  exact ⟨by ring, by ring, by ring, by ring, trivial⟩

/-! ## 2. Crossing counts -/

/-- **Per-block crossings**: `σ_j ≤ min(mF, fF) + min(mO, fO)`. -/
theorem sr2lvkdc_sigJ_le {nb : ℕ} (G : Sr2lvkdGeo nb) (X₁ X₂ : ℕ) (j : Fin nb) :
    G.sigJ X₁ X₂ j ≤ min (G.mF j) (G.fF j) + min (G.mO j) (G.fO j) := by
  have key : ∀ (A B : Finset ℕ) (m f : ℕ), A ⊆ range (m + f) → A.card = f →
      B ⊆ range (m + f) → B.card = f → (A \ B).card ≤ min m f := by
    intro A B m f hA hAc hB hBc
    refine le_min ?_ ?_
    · have h1 : A \ B ⊆ range (m + f) \ B := sdiff_subset_sdiff hA le_rfl
      have h2 := card_sdiff_add_card_eq_card hB
      have := card_le_card h1
      rw [card_range] at h2; omega
    · exact (card_le_card sdiff_subset).trans hAc.le
  obtain ⟨hF1, hF1c⟩ := G.secF_mem X₁ j
  obtain ⟨hF2, hF2c⟩ := G.secF_mem X₂ j
  obtain ⟨hO1, hO1c⟩ := G.secO_mem X₁ j
  obtain ⟨hO2, hO2c⟩ := G.secO_mem X₂ j
  exact Nat.add_le_add (key _ _ _ _ hF1 hF1c hF2 hF2c) (key _ _ _ _ hO1 hO1c hO2 hO2c)

/-- The crossing cap of a word. -/
def sr2lvkdcCap (s : Sr2Lists) (W : Sr2VisWord) : ℚ :=
  min W.m W.f + (if W.o = 0 then 0 else min (s.R - W.m) W.o)

section Cross

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {W : Fin L.nb → Sr2VisWord}
  (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {N : ℕ} {es : List ℕ}
  (hdom : S.dom (sr2lvkdXs N es))
include hL hW hdom

/-- `Σ_j σ_j ≤ n R`. -/
theorem sr2lvkdc_sum_R (X₁ X₂ : ℕ) :
    (((sr2lvkdGeoOf L W N es).sig X₁ X₂).sum : ℚ) ≤
      (Nat.log2 N : ℚ) * (S.st (sr2lvkdXs N es)).R := by
  set G := sr2lvkdGeoOf L W N es
  set xs := sr2lvkdXs N es
  set n := Nat.log2 N
  have hm : ∀ j, 0 ≤ (W j).m := fun j => by linarith [(hW j).m_pos, sr2LSlack_pos]
  have hr : ∀ j, 0 ≤ (L.blk j).s.R - (W j).m := fun j => by
    linarith [(hW j).n_pos, sr2LSlack_pos]
  have e1 := sr2lvkdd_floor_sum_le hL hdom n _ hm
  have e2 := sr2lvkdd_floor_sum_le hL hdom n _ hr
  have hle : (G.sig X₁ X₂).sum ≤ ∑ j, ⌊L.lam xs j * (W j).m * (n : ℚ)⌋₊ +
      ∑ j, ⌊L.lam xs j * ((L.blk j).s.R - (W j).m) * (n : ℚ)⌋₊ := by
    simp only [Sr2lvkdGeo.sig, List.sum_ofFn, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => (sr2lvkdc_sigJ_le G X₁ X₂ j).trans ?_
    exact Nat.add_le_add (min_le_left _ _) (min_le_left _ _)
  have hR : L.mix xs (fun j => (W j).m) + L.mix xs (fun j => (L.blk j).s.R - (W j).m) =
      (S.st xs).R := by
    rw [sr2lvkdd_mix_add, hL.st _ hdom]
    simp only [Sr2LaySpec.st, Sr2LaySpec.mix]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hleR : (((G.sig X₁ X₂).sum : ℕ) : ℝ) ≤ (n : ℝ) * (((S.st xs).R : ℚ) : ℝ) := by
    have h1 : (((G.sig X₁ X₂).sum : ℕ) : ℝ) ≤ ((∑ j, ⌊L.lam xs j * (W j).m * (n : ℚ)⌋₊ : ℕ) : ℝ) +
        ((∑ j, ⌊L.lam xs j * ((L.blk j).s.R - (W j).m) * (n : ℚ)⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast hle
    rw [← hR]; push_cast at e1 e2 h1 ⊢; nlinarith
  exact_mod_cast hleR

/-- `Σ_j σ_j ≤ n mix cap`. -/
theorem sr2lvkdc_sum_cap (X₁ X₂ : ℕ) :
    (((sr2lvkdGeoOf L W N es).sig X₁ X₂).sum : ℚ) ≤
      (Nat.log2 N : ℚ) * L.mix (sr2lvkdXs N es) (fun j => sr2lvkdcCap (L.blk j).s (W j)) := by
  set G := sr2lvkdGeoOf L W N es
  set xs := sr2lvkdXs N es
  set n := Nat.log2 N
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg _
  have hfl : ∀ x : ℚ, 0 ≤ x → ((⌊x⌋₊ : ℕ) : ℚ) ≤ x := fun x hx => Nat.floor_le hx
  have hper : ∀ j, ((G.sigJ X₁ X₂ j : ℕ) : ℚ) ≤
      n * (L.lam xs j * sr2lvkdcCap (L.blk j).s (W j)) := by
    intro j
    have hl := hL.lam_nonneg xs hdom j
    have hm : 0 ≤ (W j).m := by linarith [(hW j).m_pos, sr2LSlack_pos]
    have hf : 0 ≤ (W j).f := by linarith [(hW j).f_pos, sr2LSlack_pos]
    have hr : 0 ≤ (L.blk j).s.R - (W j).m := by linarith [(hW j).n_pos, sr2LSlack_pos]
    have hσ := sr2lvkdc_sigJ_le G X₁ X₂ j
    have hσ' : ((G.sigJ X₁ X₂ j : ℕ) : ℚ) ≤ ((min (G.mF j) (G.fF j) : ℕ) : ℚ) +
        ((min (G.mO j) (G.fO j) : ℕ) : ℚ) := by exact_mod_cast hσ
    have hmF : ((G.mF j : ℕ) : ℚ) ≤ L.lam xs j * (W j).m * n := hfl _ (by positivity)
    have hfF : ((G.fF j : ℕ) : ℚ) ≤ L.lam xs j * (W j).f * n := hfl _ (by positivity)
    have hmO : ((G.mO j : ℕ) : ℚ) ≤ L.lam xs j * ((L.blk j).s.R - (W j).m) * n :=
      hfl _ (by positivity)
    have h1 : ((min (G.mF j) (G.fF j) : ℕ) : ℚ) ≤ n * (L.lam xs j * min (W j).m (W j).f) := by
      rw [Nat.cast_min]
      rcases le_total (W j).m (W j).f with h | h
      · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
      · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith)
    have h2 : ((min (G.mO j) (G.fO j) : ℕ) : ℚ) ≤ n * (L.lam xs j *
        (if (W j).o = 0 then 0 else min ((L.blk j).s.R - (W j).m) (W j).o)) := by
      rw [Nat.cast_min]
      split_ifs with ho
      · have : G.fO j = 0 := by
          change ⌊L.lam xs j * (W j).o * (n : ℚ)⌋₊ = 0
          rw [ho]; simp
        rw [this]; simp
      · have ho' : 0 ≤ (W j).o := by
          rcases (hW j).o_pos with h | h
          · exact absurd h ho
          · linarith [sr2LSlack_pos]
        have hfO : ((G.fO j : ℕ) : ℚ) ≤ L.lam xs j * (W j).o * n := hfl _ (by positivity)
        rcases le_total ((L.blk j).s.R - (W j).m) (W j).o with h | h
        · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
        · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith)
    unfold sr2lvkdcCap
    linarith
  have h := Finset.sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin L.nb))) => hper j
  rw [← Finset.mul_sum] at h
  simp only [Sr2lvkdGeo.sig, List.sum_ofFn]
  push_cast
  exact h

/-- Per block, `G + cap ≤ A` and `G + cap ≤ B − k`. -/
theorem sr2lvkdc_cap_le
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j)) :
    (S.st (sr2lvkdXs N es)).G + L.mix (sr2lvkdXs N es) (fun j => sr2lvkdcCap (L.blk j).s (W j)) ≤
        (S.st (sr2lvkdXs N es)).A ∧
      (S.st (sr2lvkdXs N es)).G + L.mix (sr2lvkdXs N es) (fun j => sr2lvkdcCap (L.blk j).s (W j)) ≤
        (S.st (sr2lvkdXs N es)).B - L.k (sr2lvkdXs N es) := by
  set xs := sr2lvkdXs N es
  have hG : (S.st xs).G = L.mix xs (fun j => (L.blk j).s.G) := by rw [hL.st _ hdom]; rfl
  have hA : (S.st xs).A = L.mix xs (fun j => (L.blk j).s.A) := by rw [hL.st _ hdom]; rfl
  have hB : (S.st xs).B = L.mix xs (fun j => (L.blk j).s.B) := by rw [hL.st _ hdom]; rfl
  rw [hG, hA, hB, sr2lvkdd_k hW, sr2lvkdd_mix_add, sr2lvkdd_mix_sub]
  refine ⟨sr2lvkdc_mix_le hL hdom fun j => ?_, sr2lvkdc_mix_le hL hdom fun j => ?_⟩
  · have h1 := hcap j; have h2 := hL.cross j; have := sr2LSlack_pos
    unfold sr2lvkdcCap; linarith
  · have h1 := (hW j).state.G_lt; have h2 := (hW j).room; have := sr2LSlack_pos
    have hc : sr2lvkdcCap (L.blk j).s (W j) ≤ (W j).f + (W j).o := by
      unfold sr2lvkdcCap
      have := min_le_right (W j).m (W j).f
      split_ifs with ho
      · rw [ho]; linarith
      · have := min_le_right ((L.blk j).s.R - (W j).m) (W j).o; linarith
    linarith

end Cross


/-! ## 3. Child names -/

/-- The name count as a power of two. -/
theorem sr2lvkdc_cJ_pow {nb : ℕ} (G : Sr2lvkdGeo nb) (word : ℕ → ℕ) (l₁ l₂ : ℕ)
    {numJ nP SLOTS ES EP : ℕ} (hJ : numJ ≤ nP * SLOTS) (hS : SLOTS ≤ 2 ^ ES) (hP : nP ≤ 2 ^ EP) :
    sr2lvgSL numJ nP * (G.par word).nNmP nP l₁ l₂ ≤
      2 ^ (ES + 1 + (G.FF + G.FO - (G.sig (word l₁) (word l₂)).sum) +
        (EP - (G.nK + G.FF + G.FO) + 1)) ∧
      (G.sig (word l₁) (word l₂)).sum ≤ G.FF + G.FO := by
  have h1 := card_sdiff_add_card_inter (G.SF (word l₁)) (G.SF (word l₂))
  have h2 := card_sdiff_add_card_inter (G.SO (word l₁)) (G.SO (word l₂))
  rw [G.SF_card] at h1; rw [G.SO_card] at h2
  have hσ : (G.SF (word l₁) \ G.SF (word l₂)).card + (G.SO (word l₁) \ G.SO (word l₂)).card =
      (G.sig (word l₁) (word l₂)).sum := G.sigma_eq word l₁ l₂
  have hb : ((G.par word).bF l₁ l₂).card + ((G.par word).bO l₁ l₂).card =
      G.FF + G.FO - (G.sig (word l₁) (word l₂)).sum := by
    change (G.SF (word l₁) ∩ G.SF (word l₂)).card + (G.SO (word l₁) ∩ G.SO (word l₂)).card = _
    omega
  set g := G.par word
  refine ⟨?_, by omega⟩
  have hSL : sr2lvgSL numJ nP ≤ 2 ^ (ES + 1) := by
    unfold sr2lvgSL
    have h1 : numJ / nP ≤ SLOTS := Nat.div_le_of_le_mul hJ
    have := Nat.one_le_two_pow (n := ES)
    rw [pow_succ]; omega
  have hU : g.unS nP + 1 ≤ 2 ^ (EP - (G.nK + G.FF + G.FO) + 1) := by
    change nP / 2 ^ (G.nK + G.FF + G.FO) + 1 ≤ _
    set s := G.nK + G.FF + G.FO
    have h1 : nP ≤ 2 ^ s * 2 ^ (EP - s) := by
      rw [← pow_add]; exact hP.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 := Nat.div_le_of_le_mul h1
    have h3 : 1 ≤ 2 ^ (EP - s) := Nat.one_le_two_pow
    rw [pow_succ]; omega
  unfold Sr2lvgPar.nNmP
  calc sr2lvgSL numJ nP * (2 ^ (g.bF l₁ l₂).card * (2 ^ (g.bO l₁ l₂).card * (g.unS nP + 1)))
      ≤ 2 ^ (ES + 1) * (2 ^ (g.bF l₁ l₂).card * (2 ^ (g.bO l₁ l₂).card *
          2 ^ (EP - (G.nK + G.FF + G.FO) + 1))) := by gcongr
    _ = _ := by rw [← hb]; simp only [← pow_add]; ring_nf

section Names

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
  {W : Fin L.nb → Sr2VisWord}
  (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {N : ℕ} {es : List ℕ}
  (hdom : S.dom (sr2lvkdXs N es))
  (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
include hL hset hW hdom hcap

/-- `G + σ/n ≤ A` and `G + σ/n ≤ B − k` (`n ≥ 1`, or no crossings). -/
theorem sr2lvkdc_G_le (X₁ X₂ : ℕ) :
    (S.st (sr2lvkdXs N es)).G + srExchRate N ((sr2lvkdGeoOf L W N es).sig X₁ X₂).sum ≤
        (S.st (sr2lvkdXs N es)).A ∧
      (S.st (sr2lvkdXs N es)).G + srExchRate N ((sr2lvkdGeoOf L W N es).sig X₁ X₂).sum ≤
        (S.st (sr2lvkdXs N es)).B - L.k (sr2lvkdXs N es) := by
  have h1 := sr2lvkdc_sum_cap hL hW hdom X₁ X₂
  obtain ⟨hA, hB⟩ := sr2lvkdc_cap_le hL hW hdom hcap
  have hc0 : 0 ≤ L.mix (sr2lvkdXs N es) (fun j => sr2lvkdcCap (L.blk j).s (W j)) :=
    sr2lvkdd_mix_ge hL hdom _ fun j => by
      unfold sr2lvkdcCap
      have := (hW j).m_pos; have := (hW j).f_pos; have := (hW j).n_pos; have := sr2LSlack_pos
      have : 0 ≤ min (W j).m (W j).f := le_min (by linarith) (by linarith)
      split_ifs with ho
      · linarith
      · have : 0 ≤ (W j).o := by
          rcases (hW j).o_pos with h | h
          · exact absurd h ho
          · linarith
        have : 0 ≤ min ((L.blk j).s.R - (W j).m) (W j).o := le_min (by linarith) this
        linarith
  have hx : srExchRate N ((sr2lvkdGeoOf L W N es).sig X₁ X₂).sum ≤
      L.mix (sr2lvkdXs N es) (fun j => sr2lvkdcCap (L.blk j).s (W j)) := by
    unfold srExchRate
    have hm : (0 : ℚ) < max 1 (Nat.log2 N : ℚ) := lt_max_of_lt_left one_pos
    rw [div_le_iff₀ hm]
    have : (Nat.log2 N : ℚ) ≤ max 1 (Nat.log2 N : ℚ) := le_max_right _ _
    nlinarith
  exact ⟨by linarith, by linarith⟩

/-- **Child names**: `cJ ≤ N^{B − k − G − σ/n + η'}` once `3 ≤ n η` and `3 η ≤ η'`. -/
theorem sr2lvkdc_cJ {η η' : ℚ} (hη : 0 ≤ η) (hηη : 3 * η ≤ η') (hn1 : 1 ≤ Nat.log2 N)
    (hηn : (3 : ℚ) ≤ Nat.log2 N * η) {numJ nP SLOTS : ℕ} (hJ : numJ ≤ nP * SLOTS)
    (hS : SLOTS ≤ srExpSizeExact N (S.w (sr2lvkdXs N es) - (S.st (sr2lvkdXs N es)).G + η))
    (hP : nP ≤ srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - S.w (sr2lvkdXs N es) + η))
    (word : ℕ → ℕ) (l₁ l₂ : ℕ) :
    sr2lvgSL numJ nP * ((sr2lvkdGeoOf L W N es).par word).nNmP nP l₁ l₂ ≤
      srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - L.k (sr2lvkdXs N es) -
        ((S.st (sr2lvkdXs N es)).G +
          srExchRate N ((sr2lvkdGeoOf L W N es).sig (word l₁) (word l₂)).sum) + η') := by
  set xs := sr2lvkdXs N es
  set n := Nat.log2 N
  set G := sr2lvkdGeoOf L W N es
  set σ := (G.sig (word l₁) (word l₂)).sum
  obtain ⟨_, _, _, hinv⟩ := hset xs hdom
  have := hinv.G_lt; have := hinv.w_lt; have := hinv.B_gt; have := hinv.G_nonneg
  have := hinv.k_pos; have := hinv.dk; have := hinv.d_pos
  have hσs := sr2LSlack_pos
  have h0S : (0 : ℚ) ≤ S.w xs - (S.st xs).G + η := by linarith
  have h0P : (0 : ℚ) ≤ (S.st xs).B - S.w xs + η := by linarith
  have hES := srDyadicExpExact_le_mul n h0S
  have hEP := srDyadicExpExact_le_mul n h0P
  set ES := srDyadicExpExact n (S.w xs - (S.st xs).G + η)
  set EP := srDyadicExpExact n ((S.st xs).B - S.w xs + η)
  obtain ⟨hpow, hσle⟩ := sr2lvkdc_cJ_pow G word l₁ l₂ (ES := ES) (EP := EP) hJ hS hP
  have hσdef : (G.sig (word l₁) (word l₂)).sum = σ := rfl
  rw [hσdef] at hpow hσle
  refine hpow.trans ?_
  unfold srExpSizeExact
  refine Nat.pow_le_pow_right (by norm_num) ?_
  obtain ⟨-, hGB⟩ := sr2lvkdc_G_le hL hset hW hdom hcap (word l₁) (word l₂)
  have hr0 : 0 ≤ (S.st xs).B - L.k xs - ((S.st xs).G + srExchRate N σ) + η' := by linarith
  rw [srDyadicExpExact_ge_iff _ _ hr0]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hx : (srExchRate N σ : ℝ) * n = σ := by
    unfold srExchRate
    have : max 1 (n : ℚ) = n := max_eq_right (by exact_mod_cast hn1)
    rw [this]; push_cast; field_simp
  -- exponent bounds
  have hf : ∀ j, 0 ≤ (W j).f := fun j => by linarith [(hW j).f_pos]
  have ho : ∀ j, 0 ≤ (W j).o := fun j => by
    rcases (hW j).o_pos with h | h
    · rw [h]
    · linarith
  have hFF := sr2lvkdd_floor_sum_le hL hdom n _ hf
  have hFO := sr2lvkdd_floor_sum_le hL hdom n _ ho
  have hk0 : (0 : ℚ) ≤ L.k xs := by linarith
  have hnK : (n : ℝ) * ((L.k xs : ℚ) : ℝ) - 1 ≤ ((⌊L.k xs * (n : ℚ)⌋₊ : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (L.k xs * (n : ℚ))
    have h : (n : ℚ) * L.k xs - 1 ≤ ((⌊L.k xs * (n : ℚ)⌋₊ : ℕ) : ℚ) := by linarith
    exact_mod_cast h
  have hroom : L.mix xs (fun j => (W j).f) + L.mix xs (fun j => (W j).o) ≤
      (S.st xs).B - S.w xs - L.k xs := by
    have hB : (S.st xs).B = L.mix xs (fun j => (L.blk j).s.B) := by rw [hL.st _ hdom]; rfl
    rw [hB, hL.w _ hdom, sr2lvkdd_k hW, sr2lvkdd_mix_add, sr2lvkdd_mix_sub, sr2lvkdd_mix_sub]
    exact sr2lvkdc_mix_le hL hdom fun j => by linarith [(hW j).room]
  have hroomR : ((L.mix xs (fun j => (W j).f) : ℚ) : ℝ) + ((L.mix xs (fun j => (W j).o) : ℚ) : ℝ) ≤
      (((S.st xs).B : ℚ) : ℝ) - ((S.w xs : ℚ) : ℝ) - ((L.k xs : ℚ) : ℝ) := by exact_mod_cast hroom
  have hηnR : (3 : ℝ) ≤ n * (η : ℝ) := by exact_mod_cast hηn
  have hηηR : 3 * (η : ℝ) ≤ η' := by exact_mod_cast hηη
  have hFFe : (G.FF : ℝ) = ((∑ j, ⌊L.lam xs j * (W j).f * (n : ℚ)⌋₊ : ℕ) : ℝ) := rfl
  have hFOe : (G.FO : ℝ) = ((∑ j, ⌊L.lam xs j * (W j).o * (n : ℚ)⌋₊ : ℕ) : ℝ) := rfl
  have hnKe : (G.nK : ℝ) = ((⌊L.k xs * (n : ℚ)⌋₊ : ℕ) : ℝ) := rfl
  rw [← hFFe] at hFF; rw [← hFOe] at hFO; rw [← hnKe] at hnK
  have hnn : (0 : ℝ) ≤ n := by positivity
  push_cast
  rw [Nat.cast_sub hσle]
  push_cast
  have hmul : (n : ℝ) * ((((S.st xs).B : ℚ) : ℝ) - ((L.k xs : ℚ) : ℝ) -
      ((((S.st xs).G : ℚ) : ℝ) + (srExchRate N σ : ℝ)) + (η' : ℝ)) =
      n * ((((S.st xs).B : ℚ) : ℝ) - ((L.k xs : ℚ) : ℝ) - (((S.st xs).G : ℚ) : ℝ) + η') - σ := by
    rw [← hx]; ring
  rw [hmul]
  push_cast at hES hEP
  have p1 := mul_le_mul_of_nonneg_left hroomR hnn
  have p2 := mul_le_mul_of_nonneg_left hηηR hnn
  rcases le_total EP (G.nK + G.FF + G.FO) with h | h
  · rw [Nat.sub_eq_zero_of_le h]
    push_cast
    nlinarith
  · rw [Nat.cast_sub h]
    push_cast
    nlinarith

end Names


/-! ## 4. The child fields of the family -/

/-- The tuples of the dense visible family. -/
theorem sr2lvkdc_mem (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w) (φ) (ξ : ℕ → ZMod (2 ^ w))
    {c : Sr2Tup numR numJ w nP} (hc : c ∈ (sr2lvkdFamAt S L W η N es inst π rd).tups φ ξ) :
    c.pop = 0 ∧ c.cI = numI ∧ c.ti.capA = sr2lvtCapA rd numR ∧
      ∃ l₁ l₂, c.sig = (sr2lvkdGeoOf L W N es).sig (sr2lveWordN φ l₁) (sr2lveWordN φ l₂) ∧
        c.cJ = sr2lvgSL numJ nP *
          ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)).nNmP nP l₁ l₂ := by
  by_cases h : 0 < numR ∧ 0 < numJ
  · have ht : (sr2lvkdFamAt S L W η N es inst π rd).tups φ ξ = sr2lvtTups inst π
        (sr2lvgFrame ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ)) (sr2lvkdEnt L W η N es)
          (sr2lvkdT L W η N es) (numR := numR) π) rd ξ
        (sr2lvlLab ((sr2lvkdGeoOf L W N es).par (sr2lveWordN φ))
          (fun l₁ l₂ => (sr2lvkdGeoOf L W N es).sig (sr2lveWordN φ l₁) (sr2lveWordN φ l₂))
          π ⟨0, h.1⟩ ⟨0, h.2⟩) := dif_pos h
    rw [ht] at hc
    obtain ⟨τ, -, rfl⟩ := sr2lvt_mem inst π _ rd ξ _ hc
    exact ⟨rfl, rfl, rfl, _, _, rfl, rfl⟩
  · have ht : (sr2lvkdFamAt S L W η N es inst π rd).tups φ ξ = [] := dif_neg h
    rw [ht] at hc; simp at hc

theorem sr2lvkdc_capA {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) : sr2lvtCapA (Sr2lcRd.ofCsr csr) numR ≤ inst.capA :=
  Finset.sup_le fun v _ => csr.row_eLen_le v

/-- **The child fields** `pop_lt`, `sig_len`, `sig_le`, `child_R`, `child_G`, `sizes` of the
dense visible family at slack `η' ≥ 3η` (`3 ≤ n η`, `N ≥ 2`). -/
theorem sr2lvkdc_fields {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
    {η η' : ℚ} (hη : 0 ≤ η) (hηη : 3 * η ≤ η') {N : ℕ} (hN : 2 ≤ N)
    (hηn : (3 : ℚ) ≤ Nat.log2 N * η) {es : List ℕ} (hdom : S.dom (es.map (srExchRate N)))
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (π : Fin numJ → Fin nP) {SLOTS : ℕ}
    (hsz : Sr2SizeEta N (S.st (es.map (srExchRate N))) η inst) (hJ : numJ ≤ nP * SLOTS)
    (hS : SLOTS ≤ srExpSizeExact N (S.w (es.map (srExchRate N)) -
      (S.st (es.map (srExchRate N))).G + η))
    (hP : nP ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B -
      S.w (es.map (srExchRate N)) + η))
    {K0 : ℕ} (hK : ((∑ j, |(W j).f| : ℚ) : ℝ) + ((∑ j, |(W j).o| : ℚ) : ℝ) ≤ K0)
    (φ) (ξ : ℕ → ZMod (2 ^ w)) :
    ∀ c ∈ (sr2lvkdFamAt S L W η N es inst π (Sr2lcRd.ofCsr csr)).tups φ ξ,
      c.pop < L.np ∧ c.sig.length = L.nb ∧ (∀ σ ∈ c.sig, σ ≤ K0 * (Nat.log2 N + 1)) ∧
      0 ≤ (sr2stChild S L N es c.sig c.pop false).R ∧
      ((sr2stChild S L N es c.sig c.pop false).G ≤ (sr2stChild S L N es c.sig c.pop false).B ∧
        (sr2stChild S L N es c.sig c.pop false).G ≤ (sr2stChild S L N es c.sig c.pop false).A) ∧
      (c.cI ≤ srExpSizeExact N ((sr2stChild S L N es c.sig c.pop false).A -
          (sr2stChild S L N es c.sig c.pop false).X + η') ∧
        c.cJ ≤ srExpSizeExact N ((sr2stChild S L N es c.sig c.pop false).B -
          (sr2stChild S L N es c.sig c.pop false).G + η') ∧
        c.ti.capA ≤ srExpSizeExact N ((sr2stChild S L N es c.sig c.pop false).A + η')) := by
  intro c hc
  obtain ⟨hpop, hcI, hcA, l₁, l₂, hsig, hcJ⟩ := sr2lvkdc_mem S L W η N es inst π _ φ ξ hc
  set xs := es.map (srExchRate N)
  set n := Nat.log2 N
  set G := sr2lvkdGeoOf L W N es
  have hdom' : S.dom (sr2lvkdXs N es) := hdom
  obtain ⟨hR', hA', hB', hX', hG'⟩ := sr2lvkdc_child (S := S) hW N es c.sig
  rw [hpop, hR', hA', hB', hX', hG', hsig]
  obtain ⟨_, _, _, hinv⟩ := hset xs hdom
  have := hinv.X_nonneg; have := hinv.G_nonneg; have := hinv.G_lt; have := hinv.w_lt
  have := hinv.A_gt; have := hinv.B_gt; have := hinv.RG; have := hinv.X_le
  have hσs := sr2LSlack_pos
  have hn1 : 1 ≤ n := (Nat.le_log2 (by omega)).2 (by simpa using hN)
  have hη' : η ≤ η' := by linarith
  refine ⟨hpop ▸ sr2lvkdc_np hL hW, G.sig_length _ _, ?_, ?_, ?_, ?_⟩
  · -- sig_le
    intro σ hσ
    simp only [Sr2lvkdGeo.sig, List.mem_ofFn] at hσ
    obtain ⟨j, rfl⟩ := hσ
    have h1 := sr2lvkdc_sigJ_le G (sr2lveWordN φ l₁) (sr2lveWordN φ l₂) j
    have h2 : G.fF j ≤ G.FF := Finset.single_le_sum (f := G.fF) (fun _ _ => Nat.zero_le _)
      (mem_univ j)
    have h3 : G.fO j ≤ G.FO := Finset.single_le_sum (f := G.fO) (fun _ _ => Nat.zero_le _)
      (mem_univ j)
    have hf : ∀ j, 0 ≤ (W j).f := fun j => by linarith [(hW j).f_pos]
    have ho : ∀ j, 0 ≤ (W j).o := fun j => by
      rcases (hW j).o_pos with h | h
      · rw [h]
      · linarith
    have e1 := sr2lvkds_floor_le_abs hL hdom n _ hf
    have e2 := sr2lvkds_floor_le_abs hL hdom n _ ho
    have hle : G.sigJ (sr2lveWordN φ l₁) (sr2lveWordN φ l₂) j ≤ G.FF + G.FO :=
      h1.trans (Nat.add_le_add ((min_le_right _ _).trans h2) ((min_le_right _ _).trans h3))
    have hleR : ((G.FF + G.FO : ℕ) : ℝ) ≤ ((K0 * (n + 1) : ℕ) : ℝ) := by
      have hFFe : (G.FF : ℝ) = ((∑ j, ⌊L.lam xs j * (W j).f * (n : ℚ)⌋₊ : ℕ) : ℝ) := rfl
      have hFOe : (G.FO : ℝ) = ((∑ j, ⌊L.lam xs j * (W j).o * (n : ℚ)⌋₊ : ℕ) : ℝ) := rfl
      rw [← hFFe] at e1; rw [← hFOe] at e2
      have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hK hnn
      have : (0 : ℝ) ≤ K0 := Nat.cast_nonneg _
      push_cast
      nlinarith
    exact hle.trans (by exact_mod_cast hleR)
  · -- child_R
    have h1 := sr2lvkdc_sum_R hL hW hdom' (sr2lveWordN φ l₁) (sr2lveWordN φ l₂)
    have hx : ∀ k : ℕ, srExchRate N k = (k : ℚ) / n := fun k => by
      unfold srExchRate; rw [max_eq_right (by exact_mod_cast hn1)]
    rw [hx, sub_nonneg, div_le_iff₀ (by exact_mod_cast hn1)]
    have : (n : ℚ) * (S.st xs).R = (S.st xs).R * n := mul_comm _ _
    change _ ≤ (Nat.log2 N : ℚ) * (S.st xs).R at h1
    linarith
  · -- child_G
    obtain ⟨hA, hB⟩ := sr2lvkdc_G_le hL hset hW hdom' hcap (sr2lveWordN φ l₁) (sr2lveWordN φ l₂)
    exact ⟨hB, hA⟩
  · -- sizes
    refine ⟨?_, ?_, ?_⟩
    · rw [hcI]
      exact hsz.2.1.trans (srExpSizeExact_mono _ (by linarith) (by linarith))
    · rw [hcJ]
      exact sr2lvkdc_cJ hL hset hW hdom' hcap hη hηη hn1 hηn hJ hS hP _ l₁ l₂
    · rw [hcA]
      exact (sr2lvkdc_capA csr).trans (hsz.2.2.2.1.trans
        (srExpSizeExact_mono _ (by linarith) (by linarith)))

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
# Shared-rows 2.8532298: crossing counts of the projected family (`ModSr2LayVisKindProjRestCross`)

Prefix `sr2lvkprx`. A projected block `j` crosses in its fixed section (at most `min(mF, fF)`,
as for dense blocks) and in its table cells. A cell's table entries are `fc`-subsets of
`LA + LB` slots, so one cell crosses at most `min(LA − ac, fc) ≤ M capO/c + δ + 1`, where
`capO = min(R − m, o)` (`sr2lvkprx_cell`). Since `δ + 1 ≤ M σ/(4c)` (`sr2lvkpBig`), that is at most
`M (capO + σ/4)/c`, and over the `t · ks_j ≤ Ns_j + t` copies it is at most
`λ_j Lr (capO + σ/4) + t M (capO + σ/4)/c` (`sr2lvkprx_block`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- An `f`-subset of `m + f` slots minus another misses at most `min m f` slots. -/
theorem sr2lvkprx_sdiff_le {A B : Finset ℕ} {m f : ℕ} (hA : A ⊆ range (m + f)) (hAc : A.card = f)
    (hB : B ⊆ range (m + f)) (hBc : B.card = f) : (A \ B).card ≤ min m f := by
  refine le_min ?_ ?_
  · have h1 : A \ B ⊆ range (m + f) \ B := sdiff_subset_sdiff hA le_rfl
    have h2 := card_sdiff_add_card_eq_card hB
    have := card_le_card h1
    rw [card_range] at h2; omega
  · exact (card_le_card sdiff_subset).trans hAc.le

section Cell

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- **One cell's crossings**: `≤ M min(R − m, o)/c + δ + 1`. -/
theorem sr2lvkprx_cell (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) {g : ℕ} (h : g < L.nb)
    (hP : sr2lvkpIsP L W g = true) (l₁ X₁ l₂ X₂ s c : ℕ) :
    ((((sr2lvkpCellsOf L W η N es).cellSet l₁ X₁ s g c \
        (sr2lvkpCellsOf L W η N es).cellSet l₂ X₂ s g c).card : ℕ) : ℚ) ≤
      (sr2lvkpMB L W : ℚ) * (min ((L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m) (W ⟨g, h⟩).o /
        sr2lvkpCq L g) + sr2lvkpDelta L W g + 1 := by
  obtain ⟨h1s, h1c⟩ := sr2lvkpi_cellSet L W η N es l₁ X₁ s g c
  obtain ⟨h2s, h2c⟩ := sr2lvkpi_cellSet L W η N es l₂ X₂ s g c
  have hac := (sr2lvkpl_fc_le L W hW hBig h hP).2
  have hLc : (sr2lvkpCellsOf L W η N es).Lc g =
      ((sr2lvkpLAB L W g).1 - sr2lvkpAc L W g) + sr2lvkpFc L W g := by
    change (sr2lvkpLAB L W g).1 + (sr2lvkpLAB L W g).2.1 = _
    unfold sr2lvkpFc; omega
  rw [hLc] at h1s h2s
  have hk := sr2lvkprx_sdiff_le h1s h1c h2s h2c
  obtain ⟨b, hb, hd⟩ := sr2lvkpl_isP L W h hP
  have hc := sr2lvkpl_cq_pos L W hBig h hP
  obtain ⟨-, hy, he, hoe, -, -⟩ := (hW ⟨g, h⟩).menu b hb
  have hn := (hW ⟨g, h⟩).n_pos
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hδ := (hBig g h hP).1
  rw [sr2lvkpl_ya L W h hb, sr2lvkpl_bits L h] at hδ
  dsimp only at hδ
  have hLAB : sr2lvkpLAB L W g = _ := sr2lvkpl_lab L W h hb hd (sr2lvkpMB L W)
  have hbits : sr2lvkpBits L W g (sr2lvkpProjYA L W g).2 =
      ⌊(sr2lvkpMB L W : ℚ) * (b.extra / sr2lvkpCq L g)⌋₊ := by
    unfold sr2lvkpBits; rw [sr2lvkpl_ya L W h hb, sr2lvkpl_bits L h]
  set M : ℚ := (sr2lvkpMB L W : ℚ)
  set cq := sr2lvkpCq L g
  set R := (L.blk ⟨g, h⟩).s.R
  set mm := (W ⟨g, h⟩).m
  set o := (W ⟨g, h⟩).o
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hdiv : ∀ x : ℚ, 0 ≤ x → 0 ≤ M * (x / cq) := fun x hx =>
    mul_nonneg hM (div_nonneg hx hc.le)
  set LA := ⌊M * ((R - mm + b.extra) / cq)⌋₊
  set LB := ⌊M * ((o - b.extra) / cq)⌋₊
  set be := ⌊M * (b.extra / cq)⌋₊
  have hAc : sr2lvkpAc L W g = min LA (be - sr2lvkpDelta L W g) := by
    unfold sr2lvkpAc; rw [hbits, hLAB]
  have hFc : sr2lvkpFc L W g = LB + sr2lvkpAc L W g := by
    unfold sr2lvkpFc; rw [hLAB]
  have hLA1 : (sr2lvkpLAB L W g).1 = LA := by rw [hLAB]
  rw [hLA1] at hk
  have hδ' : sr2lvkpDelta L W g ≤ be := hδ
  -- the two bounds
  have hLB : (LB : ℚ) ≤ M * ((o - b.extra) / cq) := Nat.floor_le (hdiv _ (by linarith))
  have hbe : (be : ℚ) ≤ M * (b.extra / cq) := Nat.floor_le (hdiv _ (by linarith))
  have hbe1 : M * (b.extra / cq) < be + 1 := Nat.lt_floor_add_one _
  have hLA : (LA : ℚ) ≤ M * ((R - mm + b.extra) / cq) := Nat.floor_le (hdiv _ (by linarith))
  have hb1 : ((sr2lvkpFc L W g : ℕ) : ℚ) ≤ M * (o / cq) := by
    rw [hFc, hAc]
    have : min LA (be - sr2lvkpDelta L W g) ≤ be := (min_le_right _ _).trans (Nat.sub_le _ _)
    have : ((min LA (be - sr2lvkpDelta L W g) : ℕ) : ℚ) ≤ be := by exact_mod_cast this
    have e : M * (o / cq) = M * ((o - b.extra) / cq) + M * (b.extra / cq) := by ring
    rw [Nat.cast_add]; linarith
  have hb2 : (((LA - sr2lvkpAc L W g : ℕ) : ℕ) : ℚ) ≤
      M * ((R - mm) / cq) + sr2lvkpDelta L W g + 1 := by
    rw [hAc]
    rcases le_total LA (be - sr2lvkpDelta L W g) with hm | hm
    · rw [min_eq_left hm, Nat.sub_self]
      have : 0 ≤ M * ((R - mm) / cq) := hdiv _ (by linarith)
      have : (0 : ℚ) ≤ (sr2lvkpDelta L W g : ℚ) := Nat.cast_nonneg _
      rw [Nat.cast_zero]; linarith
    · rw [min_eq_right hm]
      have e1 : LA - (be - sr2lvkpDelta L W g) + be = LA + sr2lvkpDelta L W g := by omega
      have e2 : ((LA - (be - sr2lvkpDelta L W g) : ℕ) : ℚ) =
          (LA : ℚ) + sr2lvkpDelta L W g - be := by
        have : ((LA - (be - sr2lvkpDelta L W g) + be : ℕ) : ℚ) =
            ((LA + sr2lvkpDelta L W g : ℕ) : ℚ) := by rw [e1]
        push_cast at this; linarith
      rw [e2]
      have e : M * ((R - mm + b.extra) / cq) = M * ((R - mm) / cq) + M * (b.extra / cq) := by
        ring
      linarith
  have hk' : (((sr2lvkpCellsOf L W η N es).cellSet l₁ X₁ s g c \
        (sr2lvkpCellsOf L W η N es).cellSet l₂ X₂ s g c).card : ℚ) ≤
      min (((LA - sr2lvkpAc L W g : ℕ) : ℚ)) ((sr2lvkpFc L W g : ℕ) : ℚ) := by
    have := hk
    rw [← Nat.cast_min]; exact_mod_cast this
  refine hk'.trans ?_
  have hδ0 : (0 : ℚ) ≤ sr2lvkpDelta L W g := Nat.cast_nonneg _
  rcases le_total (R - mm) o with ho | ho
  · rw [min_eq_left ho]; exact (min_le_left _ _).trans hb2
  · rw [min_eq_right ho]; exact (min_le_right _ _).trans (by linarith)

/-- `δ + 1 ≤ M σ/(4c)` at a large base. -/
theorem sr2lvkprx_delta (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) {g : ℕ} (h : g < L.nb)
    (hP : sr2lvkpIsP L W g = true) :
    (sr2lvkpDelta L W g : ℚ) + 1 ≤ (sr2lvkpMB L W : ℚ) * (sr2LSlack / 4 / sr2lvkpCq L g) := by
  have h2 := sr2lvkp_big_four hBig g h hP
  have hl : (0 : ℚ) ≤ Nat.log 2 (L.na 0 + 1) := Nat.cast_nonneg _
  have e : (sr2lvkpMB L W : ℚ) * (sr2LSlack / 4 / sr2lvkpCq L g) =
      (sr2lvkpMB L W : ℚ) * (sr2LSlack / sr2lvkpCq L g) / 4 := by ring
  rw [e]
  change (4 * (sr2lvkpDelta L W g : ℚ) + 2 * Nat.log 2 (L.na 0 + 1) + 64 : ℚ) ≤ _ at h2
  linarith

/-- **One cell, with `δ` absorbed**: `≤ M (min(R − m, o) + σ/4)/c`. -/
theorem sr2lvkprx_cell' (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) {g : ℕ} (h : g < L.nb)
    (hP : sr2lvkpIsP L W g = true) (l₁ X₁ l₂ X₂ s c : ℕ) :
    ((((sr2lvkpCellsOf L W η N es).cellSet l₁ X₁ s g c \
        (sr2lvkpCellsOf L W η N es).cellSet l₂ X₂ s g c).card : ℕ) : ℚ) ≤
      (sr2lvkpMB L W : ℚ) * ((min ((L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m) (W ⟨g, h⟩).o +
        sr2LSlack / 4) / sr2lvkpCq L g) := by
  have h1 := sr2lvkprx_cell L W η N es hW hBig h hP l₁ X₁ l₂ X₂ s c
  have h2 := sr2lvkprx_delta L W hBig h hP
  have e : (sr2lvkpMB L W : ℚ) * ((min ((L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m) (W ⟨g, h⟩).o +
        sr2LSlack / 4) / sr2lvkpCq L g) =
      (sr2lvkpMB L W : ℚ) * (min ((L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m) (W ⟨g, h⟩).o /
        sr2lvkpCq L g) + (sr2lvkpMB L W : ℚ) * (sr2LSlack / 4 / sr2lvkpCq L g) := by ring
  linarith

/-- **A cell's slots**: `fc ≤ M (o + σ/4)/c`. -/
theorem sr2lvkprx_fc (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) {g : ℕ} (h : g < L.nb)
    (hP : sr2lvkpIsP L W g = true) :
    ((sr2lvkpFc L W g : ℕ) : ℚ) ≤
      (sr2lvkpMB L W : ℚ) * (((W ⟨g, h⟩).o + sr2LSlack / 4) / sr2lvkpCq L g) := by
  obtain ⟨b, hb, hd⟩ := sr2lvkpl_isP L W h hP
  have hc := sr2lvkpl_cq_pos L W hBig h hP
  obtain ⟨-, hy, he, hoe, -, -⟩ := (hW ⟨g, h⟩).menu b hb
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hLAB : sr2lvkpLAB L W g = _ := sr2lvkpl_lab L W h hb hd (sr2lvkpMB L W)
  have hbits : sr2lvkpBits L W g (sr2lvkpProjYA L W g).2 =
      ⌊(sr2lvkpMB L W : ℚ) * (b.extra / sr2lvkpCq L g)⌋₊ := by
    unfold sr2lvkpBits; rw [sr2lvkpl_ya L W h hb, sr2lvkpl_bits L h]
  set M : ℚ := (sr2lvkpMB L W : ℚ)
  set cq := sr2lvkpCq L g
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hdiv : ∀ x : ℚ, 0 ≤ x → 0 ≤ M * (x / cq) := fun x hx =>
    mul_nonneg hM (div_nonneg hx hc.le)
  have hLB : (⌊M * (((W ⟨g, h⟩).o - b.extra) / cq)⌋₊ : ℚ) ≤
      M * (((W ⟨g, h⟩).o - b.extra) / cq) := Nat.floor_le (hdiv _ (by linarith))
  have hbe : (⌊M * (b.extra / cq)⌋₊ : ℚ) ≤ M * (b.extra / cq) :=
    Nat.floor_le (hdiv _ (by linarith))
  have hFc : sr2lvkpFc L W g ≤ ⌊M * (((W ⟨g, h⟩).o - b.extra) / cq)⌋₊ +
      ⌊M * (b.extra / cq)⌋₊ := by
    unfold sr2lvkpFc sr2lvkpAc
    rw [hbits, hLAB]
    simp only
    have := min_le_right ⌊M * (((L.blk ⟨g, h⟩).s.R - (W ⟨g, h⟩).m + b.extra) / cq)⌋₊
      (⌊M * (b.extra / cq)⌋₊ - sr2lvkpDelta L W g)
    omega
  have hFc' : ((sr2lvkpFc L W g : ℕ) : ℚ) ≤ ((⌊M * (((W ⟨g, h⟩).o - b.extra) / cq)⌋₊ +
      ⌊M * (b.extra / cq)⌋₊ : ℕ) : ℚ) := by exact_mod_cast hFc
  push_cast at hFc'
  have e : M * (((W ⟨g, h⟩).o + sr2LSlack / 4) / cq) =
      M * (((W ⟨g, h⟩).o - b.extra) / cq) + M * (b.extra / cq) + M * (sr2LSlack / 4 / cq) := by
    ring
  have : 0 ≤ M * (sr2LSlack / 4 / cq) := hdiv _ (by linarith)
  linarith

end Cell

/-- `t ⌈n/t⌉ + 1 ≤ n + t` (`t ≥ 1`). -/
theorem sr2lvkprx_copies_le {t : ℕ} (ht : 0 < t) (n : ℕ) : t * sr2itCopies t n + 1 ≤ n + t := by
  unfold sr2itCopies
  have := Nat.div_mul_le_self (n + t - 1) t
  rw [Nat.mul_comm]; omega

theorem sr2lvkprx_MB_pos (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : 0 < sr2lvkpMB L W := by
  unfold sr2lvkpMB; exact Nat.mul_pos (sr2lvkpb_M0_pos L W) (by positivity)

theorem sr2lvkprx_Lr_nonneg (L : Sr2LaySpec) {η : ℚ} (hη : 0 ≤ η) (N : ℕ) :
    0 ≤ sr2lvkdLr L η N := by
  unfold sr2lvkdLr
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have : (0 : ℚ) ≤ (Nat.log2 N : ℚ) * (1 + η / sr2LSlack) + (2 * L.nb + 4) / sr2LSlack := by
    positivity
  exact_mod_cast this

/-- **Price of a projected template**: `2 (o + σ/4)/c ≤ price` (Valid axes: `price ≥ (l + u)/c`,
`l = R − m + o ≥ o + σ`, `u = w − G + o + k ≥ o`). -/
theorem sr2lvkprx_price_ge {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) (j : Fin L.nb)
    (hP : sr2lvkpIsP L W j.val = true) :
    (((2 * (((W j).o + sr2LSlack / 4) / sr2lvkpCq L j.val)) : ℚ) : ℝ) ≤
      (sr2lvkdTy L W j).price := by
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  obtain ⟨b, hb, hd⟩ := sr2lvkpl_isP L W j.2 hP
  simp only [Fin.eta] at hb hd
  have hG := (hW j).state.G_lt
  have hk := (hW j).state.k_pos
  have hn := (hW j).n_pos
  have hT : sr2lvkdTy L W j = .sparse ((sr2lvkdProd L W j).axes
      ⟨(L.blk j).s.R - (W j).m + (W j).o, (W j).o + b.y, (W j).o - b.extra, b.fan⟩) 1 :=
    sr2lvkpd_factor (W j) (L.blk j).s (L.blk j).w (L.blk j).d 1 hb hd
  have hgate := sr2lvkpd_gate (W j) (L.blk j).s (L.blk j).w (L.blk j).d hb
  have hV : ((sr2lvkdProd L W j).axes
      ⟨(L.blk j).s.R - (W j).m + (W j).o, (W j).o + b.y, (W j).o - b.extra, b.fan⟩).Valid := by
    rcases (hW j).product.kind with ⟨hd', -⟩ | ⟨-, g, hg, hv, -⟩
    · exact absurd hd' (by rw [hd]; simp)
    · have : g = ⟨(L.blk j).s.R - (W j).m + (W j).o, (W j).o + b.y, (W j).o - b.extra,
          b.fan⟩ := by
        have := hg.symm.trans hgate
        exact Option.some_injective _ this
      rw [← this]; exact hv
  have hpr := hV.2.2.2.2.2
  rw [hT]
  simp only [IncFactor.price, Nat.cast_one, one_mul]
  have hc := sr2lvkdd_c hW j
  have hcpos : (0 : ℚ) < (sr2lvkdProd L W j).c := hσ.trans_le hc
  have hc' : (sr2lvkdProd L W j).c = (L.blk j).s.A - (L.blk j).s.X := rfl
  have hcq : sr2lvkpCq L j.val = (L.blk j).s.A - (L.blk j).s.X := sr2lvkpl_cq L j.2
  have hu' : (sr2lvkdProd L W j).u = (L.blk j).w - (L.blk j).s.G + (W j).o + (W j).k := by
    simp only [sr2lvkdProd, Sr2VisWord.prod, Sr2ProductRec.u]; ring
  have hl' : (sr2lvkdProd L W j).l = (L.blk j).s.R + (W j).o - (W j).m := by
    simp only [sr2lvkdProd, Sr2VisWord.prod, Sr2ProductRec.l]; ring
  have key : 2 * (((W j).o + sr2LSlack / 4) / sr2lvkpCq L j.val) ≤
      ((sr2lvkdProd L W j).axes ⟨(L.blk j).s.R - (W j).m + (W j).o, (W j).o + b.y,
        (W j).o - b.extra, b.fan⟩).price := by
    refine le_trans ?_ ((le_max_left _ _).trans hpr)
    simp only [Sr2ProductRec.axes]
    rw [hcq, ← hc', ← add_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hcpos.le
    rw [hu', hl']
    linarith
  exact_mod_cast key

/-- Template prices are nonnegative. -/
theorem sr2lvkprx_price_nonneg {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) (j : Fin L.nb) :
    0 ≤ (sr2lvkdTy L W j).price := by
  have h1 := sr2lvkprd_price_ge hW j
  have h2 : (0 : ℝ) ≤ ((sr2lvkprdQY L W j : ℚ) : ℝ) := by
    exact_mod_cast sr2lvkprd_qY_nonneg hW j
  linarith

/-- `Σ_j price_j ≤ K σ/4`. -/
theorem sr2lvkprx_sum_price (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) :
    ∑ j, (sr2lvkdTy L W j).price ≤ (sr2lvkdK L W : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 4 := by
  have hσ : (0 : ℝ) < ((sr2LSlack : ℚ) : ℝ) := by exact_mod_cast sr2LSlack_pos
  unfold sr2lvkdK
  have := Nat.le_ceil (4 * (∑ j, (sr2lvkdTy L W j).price) / ((sr2LSlack : ℚ) : ℝ))
  rw [div_le_iff₀ hσ] at this
  push_cast
  nlinarith

section Block

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
  {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
  {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))
include hL hW hη hdom

/-- **A projected block's cells**: if every cell contributes at most `M Y/c`, the block's cells
contribute at most `λ Lr Y + t M Y/c`. -/
theorem sr2lvkprx_block (j : Fin L.nb) (hP : sr2lvkpIsP L W j.val = true) {Y : ℚ} (hY : 0 ≤ Y)
    (F : ℕ → ℕ → ℕ)
    (hF : ∀ s c, (F s c : ℚ) ≤ (sr2lvkpMB L W : ℚ) * (Y / sr2lvkpCq L j.val)) :
    (((∑ s ∈ range (sr2lvkpT L W η N es), ∑ c ∈ range (sr2lvkpKk L W η N es j.val), F s c : ℕ)
      : ℝ)) ≤ ((L.lam (sr2lvkdXs N es) j : ℚ) : ℝ) * sr2lvkdLr L η N * (Y : ℝ) +
        (sr2lvkpT L W η N es : ℝ) * (sr2lvkpMB L W : ℝ) * ((Y / sr2lvkpCq L j.val : ℚ) : ℝ) := by
  set t := sr2lvkpT L W η N es
  set M := sr2lvkpMB L W
  have hMpos : (0 : ℝ) < M := by exact_mod_cast sr2lvkprx_MB_pos L W
  have hcq : sr2lvkpCq L j.val = (L.blk j).s.A - (L.blk j).s.X := by
    rw [sr2lvkpl_cq L j.2]
  have hc : sr2LSlack ≤ sr2lvkpCq L j.val := hcq ▸ sr2lvkprf_c_ge hW j
  have hcpos : (0 : ℚ) < sr2lvkpCq L j.val := sr2LSlack_pos.trans_le hc
  have hKk : sr2lvkpKk L W η N es j.val = sr2lvkpKs L W η N es j := by
    simp [sr2lvkpKk, j.2]
  rw [hKk]
  set k := sr2lvkpKs L W η N es j
  have hsum : (∑ s ∈ range t, ∑ c ∈ range k, F s c : ℕ) ≤ t * k * ⌊(M : ℚ) * (Y / sr2lvkpCq L j.val)⌋₊ := by
    have : ∀ s c, F s c ≤ ⌊(M : ℚ) * (Y / sr2lvkpCq L j.val)⌋₊ := fun s c =>
      Nat.le_floor (hF s c)
    calc (∑ s ∈ range t, ∑ c ∈ range k, F s c : ℕ)
        ≤ ∑ s ∈ range t, ∑ c ∈ range k, ⌊(M : ℚ) * (Y / sr2lvkpCq L j.val)⌋₊ :=
          sum_le_sum fun s _ => sum_le_sum fun c _ => this s c
      _ = t * k * ⌊(M : ℚ) * (Y / sr2lvkpCq L j.val)⌋₊ := by simp [mul_assoc]
  have hfl : ((⌊(M : ℚ) * (Y / sr2lvkpCq L j.val)⌋₊ : ℕ) : ℝ) ≤
      (M : ℝ) * ((Y / sr2lvkpCq L j.val : ℚ) : ℝ) := by
    have := Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (div_nonneg hY hcpos.le))
    exact_mod_cast this
  have hNs : (sr2lvkpNs L W η N es j : ℝ) ≤
      ((sr2lvkpLam L W N es j : ℚ) : ℝ) * sr2lvkdLr L η N / M + 1 := by
    unfold sr2lvkpNs sr2lnkNs
    have h0 : 0 ≤ ((sr2lvkpLam L W N es j : ℚ) : ℝ) * sr2lvkdLr L η N / M := by
      have := sr2lvkprf_lam_nonneg hL hW hdom j
      have := sr2lvkprx_Lr_nonneg L hη N
      positivity
    exact (Nat.ceil_lt_add_one h0).le
  have hlam : sr2lvkpLam L W N es j = L.lam (sr2lvkdXs N es) j * sr2lvkpCq L j.val := by
    simp [sr2lvkpLam, hP, hcq]
  have hY0 : (0 : ℝ) ≤ (M : ℝ) * ((Y / sr2lvkpCq L j.val : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ Y / sr2lvkpCq L j.val := div_nonneg hY hcpos.le
    have : (0 : ℝ) ≤ ((Y / sr2lvkpCq L j.val : ℚ) : ℝ) := by exact_mod_cast this
    positivity
  have hsumR : (((∑ s ∈ range t, ∑ c ∈ range k, F s c : ℕ)) : ℝ) ≤
      ((t * k : ℕ) : ℝ) * ((⌊(M : ℚ) * (Y / sr2lvkpCq L j.val)⌋₊ : ℕ) : ℝ) := by
    rw [← Nat.cast_mul]; exact_mod_cast hsum
  have hkey : ((t * k : ℕ) : ℝ) * ((M : ℝ) * ((Y / sr2lvkpCq L j.val : ℚ) : ℝ)) ≤
      ((L.lam (sr2lvkdXs N es) j : ℚ) : ℝ) * sr2lvkdLr L η N * (Y : ℝ) +
        (t : ℝ) * M * ((Y / sr2lvkpCq L j.val : ℚ) : ℝ) := by
    have h1 : ((t * k : ℕ) : ℝ) ≤ ((sr2lvkpLam L W N es j : ℚ) : ℝ) * sr2lvkdLr L η N / M + t := by
      rcases Nat.eq_zero_or_pos t with ht | ht
      · have h0 : 0 ≤ ((sr2lvkpLam L W N es j : ℚ) : ℝ) * sr2lvkdLr L η N / M := by
          have := sr2lvkprf_lam_nonneg hL hW hdom j
          have : (0 : ℝ) ≤ ((sr2lvkpLam L W N es j : ℚ) : ℝ) := by exact_mod_cast this
          have := sr2lvkprx_Lr_nonneg L hη N
          positivity
        rw [ht]; simp; linarith
      · have htk : ((t * k + 1 : ℕ) : ℝ) ≤ ((sr2lvkpNs L W η N es j + t : ℕ) : ℝ) := by
          exact_mod_cast sr2lvkprx_copies_le ht _
        push_cast at htk ⊢
        linarith
    calc ((t * k : ℕ) : ℝ) * ((M : ℝ) * ((Y / sr2lvkpCq L j.val : ℚ) : ℝ))
        ≤ (((sr2lvkpLam L W N es j : ℚ) : ℝ) * sr2lvkdLr L η N / M + t) *
            ((M : ℝ) * ((Y / sr2lvkpCq L j.val : ℚ) : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 hY0
      _ = _ := by
          rw [hlam]
          have hc0 : ((sr2lvkpCq L j.val : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hcpos.ne'
          push_cast
          field_simp
  calc _ ≤ ((t * k : ℕ) : ℝ) * ((⌊(M : ℚ) * (Y / sr2lvkpCq L j.val)⌋₊ : ℕ) : ℝ) := hsumR
    _ ≤ ((t * k : ℕ) : ℝ) * ((M : ℝ) * ((Y / sr2lvkpCq L j.val : ℚ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg _)
    _ ≤ _ := hkey

/-- **All projected cells**: if every cell of block `j` contributes at most `M (x_j + σ/4)/c_j`
with `0 ≤ x_j ≤ o_j`, all projected cells contribute at most
`Lr Σ_P λ_j (x_j + σ/4) + (Lr Σ lam + nb M) σ/8`. -/
theorem sr2lvkprx_total (x : Fin L.nb → ℚ) (hx0 : ∀ j, 0 ≤ x j) (hxo : ∀ j, x j ≤ (W j).o)
    (F : Fin L.nb → ℕ → ℕ → ℕ)
    (hF : ∀ j, sr2lvkpIsP L W j.val = true → ∀ s c,
      (F j s c : ℚ) ≤ (sr2lvkpMB L W : ℚ) * ((x j + sr2LSlack / 4) / sr2lvkpCq L j.val)) :
    ∑ j, (if sr2lvkpIsP L W j.val then
        (((∑ s ∈ range (sr2lvkpT L W η N es), ∑ c ∈ range (sr2lvkpKk L W η N es j.val),
          F j s c : ℕ)) : ℝ) else 0) ≤
      sr2lvkdLr L η N * ∑ j, (if sr2lvkpIsP L W j.val then
          ((L.lam (sr2lvkdXs N es) j * (x j + sr2LSlack / 4) : ℚ) : ℝ) else 0) +
        (sr2lvkdLr L η N * ∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ) + L.nb * sr2lvkpMB L W) *
          ((sr2LSlack : ℚ) : ℝ) / 8 := by
  set t := sr2lvkpT L W η N es
  set M := sr2lvkpMB L W
  set Lr := sr2lvkdLr L η N
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hσR : (0 : ℝ) < ((sr2LSlack : ℚ) : ℝ) := by exact_mod_cast hσ
  have hMpos : (0 : ℝ) < M := by exact_mod_cast sr2lvkprx_MB_pos L W
  have hLr0 : 0 ≤ Lr := sr2lvkprx_Lr_nonneg L hη N
  -- termwise
  have hterm : ∀ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
        (((∑ s ∈ range t, ∑ c ∈ range (sr2lvkpKk L W η N es j.val), F j s c : ℕ)) : ℝ) else 0) ≤
      Lr * (if sr2lvkpIsP L W j.val then
          ((L.lam (sr2lvkdXs N es) j * (x j + sr2LSlack / 4) : ℚ) : ℝ) else 0) +
        (t : ℝ) * M * ((sr2lvkdTy L W j).price / 2) := by
    intro j
    have hp0 := sr2lvkprx_price_nonneg hW j
    have ht0 : (0 : ℝ) ≤ (t : ℝ) * M := by positivity
    split
    · rename_i hP
      have hY : 0 ≤ x j + sr2LSlack / 4 := by linarith [hx0 j]
      have hb := sr2lvkprx_block hL hW hη hdom j hP hY (F j) (hF j hP)
      have hpr := sr2lvkprx_price_ge hW j hP
      have hcq : (0 : ℚ) < sr2lvkpCq L j.val := by
        rw [sr2lvkpl_cq L j.2]; exact hσ.trans_le (sr2lvkprf_c_ge hW j)
      have hY' : (((x j + sr2LSlack / 4) / sr2lvkpCq L j.val : ℚ) : ℝ) ≤
          (sr2lvkdTy L W j).price / 2 := by
        have : (x j + sr2LSlack / 4) / sr2lvkpCq L j.val ≤
            ((W j).o + sr2LSlack / 4) / sr2lvkpCq L j.val :=
          div_le_div_of_nonneg_right (by linarith [hxo j]) hcq.le
        have : (((x j + sr2LSlack / 4) / sr2lvkpCq L j.val : ℚ) : ℝ) ≤
            (((((W j).o + sr2LSlack / 4) / sr2lvkpCq L j.val) : ℚ) : ℝ) := by exact_mod_cast this
        push_cast at hpr this ⊢
        linarith
      have e : ((L.lam (sr2lvkdXs N es) j : ℚ) : ℝ) * Lr * ((x j + sr2LSlack / 4 : ℚ) : ℝ) =
          Lr * ((L.lam (sr2lvkdXs N es) j * (x j + sr2LSlack / 4) : ℚ) : ℝ) := by
        push_cast; ring
      have := mul_le_mul_of_nonneg_left hY' ht0
      linarith
    · have : 0 ≤ (t : ℝ) * M * ((sr2lvkdTy L W j).price / 2) := by positivity
      simp only [mul_zero, zero_add]; exact this
  refine (sum_le_sum fun j _ => hterm j).trans ?_
  -- the grouping overshoot
  have hK : (0 : ℝ) < sr2lvkdK L W := by unfold sr2lvkdK; positivity
  have htK : (t : ℝ) * sr2lvkdK L W ≤ ∑ j, (sr2lvkpNs L W η N es j : ℝ) := by
    have := sr2itRep_le_div (sr2lvkdK L W) (∑ j, sr2lvkpNs L W η N es j)
    rw [le_div_iff₀ hK] at this
    push_cast at this; exact this
  have hNs : ∑ j, (sr2lvkpNs L W η N es j : ℝ) * M ≤
      Lr * ∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ) + L.nb * M := by
    calc ∑ j, (sr2lvkpNs L W η N es j : ℝ) * M
        ≤ ∑ j : Fin L.nb, (Lr * ((sr2lvkpLam L W N es j : ℚ) : ℝ) + M) := by
          refine sum_le_sum fun j _ => ?_
          unfold sr2lvkpNs sr2lnkNs
          have h0 : 0 ≤ ((sr2lvkpLam L W N es j : ℚ) : ℝ) * Lr / M := by
            have := sr2lvkprf_lam_nonneg hL hW hdom j
            have : (0 : ℝ) ≤ ((sr2lvkpLam L W N es j : ℚ) : ℝ) := by exact_mod_cast this
            positivity
          have h1 := (Nat.ceil_lt_add_one h0).le
          have e : (((sr2lvkpLam L W N es j : ℚ) : ℝ) * Lr / M + 1) * M =
              Lr * ((sr2lvkpLam L W N es j : ℚ) : ℝ) + M := by
            rw [add_mul, div_mul_cancel₀ _ hMpos.ne']; ring
          calc (⌈((sr2lvkpLam L W N es j : ℚ) : ℝ) * Lr / M⌉₊ : ℝ) * M
              ≤ (((sr2lvkpLam L W N es j : ℚ) : ℝ) * Lr / M + 1) * M :=
                mul_le_mul_of_nonneg_right h1 hMpos.le
            _ = _ := e
      _ = Lr * ∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ) + L.nb * M := by
          rw [sum_add_distrib, ← mul_sum]; simp
  have hP := sr2lvkprx_sum_price L W
  have hsum : (t : ℝ) * M * (∑ j, (sr2lvkdTy L W j).price) / 2 ≤
      (Lr * ∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ) + L.nb * M) * ((sr2LSlack : ℚ) : ℝ) / 8 := by
    have ht0 : (0 : ℝ) ≤ (t : ℝ) * M := by positivity
    have h1 : (t : ℝ) * M * (∑ j, (sr2lvkdTy L W j).price) ≤
        (t : ℝ) * M * ((sr2lvkdK L W : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 4) :=
      mul_le_mul_of_nonneg_left hP ht0
    have h2 : (t : ℝ) * sr2lvkdK L W * M ≤ ∑ j, (sr2lvkpNs L W η N es j : ℝ) * M := by
      rw [← sum_mul]; exact mul_le_mul_of_nonneg_right htK hMpos.le
    nlinarith
  have e : ∑ j, (t : ℝ) * M * ((sr2lvkdTy L W j).price / 2) =
      (t : ℝ) * M * (∑ j, (sr2lvkdTy L W j).price) / 2 := by
    rw [← mul_sum, ← sum_div]; ring
  rw [sum_add_distrib, ← mul_sum, e]
  linarith

end Block

/-! ## The crossing sum -/

/-- The omitted cap of block `j` (`0` if `o = 0`). -/
def sr2lvkprxCapO (s : Sr2Lists) (W : Sr2VisWord) : ℚ :=
  if W.o = 0 then 0 else min (s.R - W.m) W.o

section Sum

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
  {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
  {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))
include hL hW hdom

omit hη in
/-- **Fixed and dense crossings** of block `j`: `≤ n λ (min(m, f) + [dense] capO)`. -/
theorem sr2lvkprx_gd_j (X₁ X₂ : ℕ) (j : Fin L.nb) :
    (((sr2lvkpGd L W N es).sigJ X₁ X₂ j : ℕ) : ℚ) ≤
      (Nat.log2 N : ℚ) * (L.lam (sr2lvkdXs N es) j *
        (min (W j).m (W j).f + if sr2lvkpIsP L W j.val then 0 else
          sr2lvkprxCapO (L.blk j).s (W j))) := by
  set G := sr2lvkpGd L W N es
  set lam := L.lam (sr2lvkdXs N es) j
  set n : ℚ := (Nat.log2 N : ℚ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hl : 0 ≤ lam := hL.lam_nonneg _ hdom j
  have hσ := sr2LSlack_pos
  have hm : 0 ≤ (W j).m := by linarith [(hW j).m_pos]
  have hf : 0 ≤ (W j).f := by linarith [(hW j).f_pos]
  have hr : 0 ≤ (L.blk j).s.R - (W j).m := by linarith [(hW j).n_pos]
  have ho : 0 ≤ (W j).o := by
    rcases (hW j).o_pos with h | h
    · rw [h]
    · linarith
  have h1 := sr2lvkdc_sigJ_le G X₁ X₂ j
  have h1' : ((G.sigJ X₁ X₂ j : ℕ) : ℚ) ≤ ((min (G.mF j) (G.fF j) : ℕ) : ℚ) +
      ((min (G.mO j) (G.fO j) : ℕ) : ℚ) := by exact_mod_cast h1
  have hfl : ∀ x : ℚ, 0 ≤ x → ((⌊x⌋₊ : ℕ) : ℚ) ≤ x := fun x hx => Nat.floor_le hx
  have hmF : ((G.mF j : ℕ) : ℚ) ≤ n * (lam * (W j).m) := by
    have : G.mF j = ⌊lam * (W j).m * n⌋₊ := rfl
    rw [this]; refine (hfl _ (by positivity)).trans (le_of_eq (by ring))
  have hfF : ((G.fF j : ℕ) : ℚ) ≤ n * (lam * (W j).f) := by
    have : G.fF j = ⌊lam * (W j).f * n⌋₊ := rfl
    rw [this]; refine (hfl _ (by positivity)).trans (le_of_eq (by ring))
  have hF : ((min (G.mF j) (G.fF j) : ℕ) : ℚ) ≤ n * (lam * min (W j).m (W j).f) := by
    rw [Nat.cast_min, mul_min_of_nonneg _ _ hl, mul_min_of_nonneg _ _ hn]
    exact min_le_min hmF hfF
  have hO : ((min (G.mO j) (G.fO j) : ℕ) : ℚ) ≤ n * (lam * (if sr2lvkpIsP L W j.val then 0 else
      sr2lvkprxCapO (L.blk j).s (W j))) := by
    cases hP : sr2lvkpIsP L W j.val
    · have hmO : G.mO j = ⌊lam * ((L.blk j).s.R - (W j).m) * n⌋₊ := by
        change (if sr2lvkpIsP L W j.val then 0 else
          ⌊L.lam (sr2lvkdXs N es) j * ((L.blk j).s.R - (W j).m) * (Nat.log2 N : ℚ)⌋₊) = _
        rw [hP]; rfl
      have hfO : G.fO j = ⌊lam * (W j).o * n⌋₊ := by
        change (if sr2lvkpIsP L W j.val then 0 else
          ⌊L.lam (sr2lvkdXs N es) j * (W j).o * (Nat.log2 N : ℚ)⌋₊) = _
        rw [hP]; rfl
      simp only [Bool.false_eq_true, if_false, sr2lvkprxCapO]
      split_ifs with h0
      · rw [hfO, h0]; simp
      · rw [Nat.cast_min, hmO, hfO, mul_min_of_nonneg _ _ hl, mul_min_of_nonneg _ _ hn]
        refine min_le_min ((hfl _ (by positivity)).trans (le_of_eq (by ring)))
          ((hfl _ (by positivity)).trans (le_of_eq (by ring)))
    · have hmO : G.mO j = 0 := by simp [G, sr2lvkpGd, hP]
      simp [hmO]
  have e : n * (lam * (min (W j).m (W j).f + if sr2lvkpIsP L W j.val then 0 else
      sr2lvkprxCapO (L.blk j).s (W j))) = n * (lam * min (W j).m (W j).f) +
        n * (lam * (if sr2lvkpIsP L W j.val then 0 else sr2lvkprxCapO (L.blk j).s (W j))) := by
    ring
  rw [e]; linarith

include hη in
/-- **The crossing sum** of the projected family: fixed/dense crossings plus all cells. -/
theorem sr2lvkprx_sig_sum (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) (l₁ X₁ l₂ X₂ : ℕ) :
    (((sr2lvkpSig L W η N es l₁ X₁ l₂ X₂).sum : ℕ) : ℝ) ≤
      (((Nat.log2 N : ℚ) * ∑ j, L.lam (sr2lvkdXs N es) j * (min (W j).m (W j).f +
          if sr2lvkpIsP L W j.val then 0 else sr2lvkprxCapO (L.blk j).s (W j)) : ℚ) : ℝ) +
      (sr2lvkdLr L η N * ∑ j, (if sr2lvkpIsP L W j.val then
          ((L.lam (sr2lvkdXs N es) j * (min ((L.blk j).s.R - (W j).m) (W j).o +
            sr2LSlack / 4) : ℚ) : ℝ) else 0) +
        (sr2lvkdLr L η N * ∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ) + L.nb * sr2lvkpMB L W) *
          ((sr2LSlack : ℚ) : ℝ) / 8) := by
  have e : (sr2lvkpSig L W η N es l₁ X₁ l₂ X₂).sum =
      ∑ j, sr2lvkpSigJ L W η N es l₁ X₁ l₂ X₂ j := by
    simp [sr2lvkpSig, List.sum_ofFn]
  rw [e]
  have hσ := sr2LSlack_pos
  have hx0 : ∀ j : Fin L.nb, 0 ≤ min ((L.blk j).s.R - (W j).m) (W j).o := fun j => by
    have := (hW j).n_pos
    have : 0 ≤ (W j).o := by
      rcases (hW j).o_pos with h | h
      · rw [h]
      · linarith
    exact le_min (by linarith) this
  have hT := sr2lvkprx_total hL hW hη hdom (fun j => min ((L.blk j).s.R - (W j).m) (W j).o) hx0
    (fun j => min_le_right _ _)
    (fun j s c => ((sr2lvkpCellsOf L W η N es).cellSet l₁ X₁ s j.val c \
      (sr2lvkpCellsOf L W η N es).cellSet l₂ X₂ s j.val c).card)
    (fun j hP s c => by
      have := sr2lvkprx_cell' L W η N es hW hBig j.2 hP l₁ X₁ l₂ X₂ s c
      simpa only [Fin.eta] using this)
  have hG : ∀ j : Fin L.nb, (((sr2lvkpGd L W N es).sigJ X₁ X₂ j : ℕ) : ℝ) ≤
      (((Nat.log2 N : ℚ) * (L.lam (sr2lvkdXs N es) j * (min (W j).m (W j).f +
        if sr2lvkpIsP L W j.val then 0 else sr2lvkprxCapO (L.blk j).s (W j))) : ℚ) : ℝ) :=
    fun j => by exact_mod_cast sr2lvkprx_gd_j hL hW hdom X₁ X₂ j
  have hsplit : ((∑ j, sr2lvkpSigJ L W η N es l₁ X₁ l₂ X₂ j : ℕ) : ℝ) =
      ∑ j : Fin L.nb, (((sr2lvkpGd L W N es).sigJ X₁ X₂ j : ℕ) : ℝ) +
        ∑ j : Fin L.nb, (if sr2lvkpIsP L W j.val then
          (((∑ s ∈ range (sr2lvkpT L W η N es), ∑ c ∈ range (sr2lvkpKk L W η N es j.val),
            ((sr2lvkpCellsOf L W η N es).cellSet l₁ X₁ s j.val c \
              (sr2lvkpCellsOf L W η N es).cellSet l₂ X₂ s j.val c).card : ℕ)) : ℝ) else 0) := by
    rw [Nat.cast_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold sr2lvkpSigJ
    cases hP : sr2lvkpIsP L W j.val <;>
      simp only [hP, Bool.false_eq_true, if_true, if_false, Nat.cast_add, Nat.cast_zero, add_zero]
  rw [hsplit]
  have hG' := sum_le_sum fun j (_ : j ∈ univ) => hG j
  rw [← Rat.cast_sum, ← mul_sum] at hG'
  linarith

end Sum

/-- **The excess arithmetic**: with `a = η/σ ≤ σ/16`, `Lr = n(1 + a) + c0`, `P ≤ 2`, `Q ≤ 1`,
`Λ ≤ 3`, the cell overshoot `(Lr − n) P + Lr (σ/4) Q + (Lr Λ + D) σ/8` is at most `σ n` once
`16 (3 c0 + D σ/8) ≤ 3 σ n`. -/
theorem sr2lvkprx_excess {n σ a c0 P Q Λ D : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 16) (ha0 : 0 ≤ a)
    (ha : a ≤ σ / 16) (hn : 0 ≤ n) (hc0 : 0 ≤ c0) (hP0 : 0 ≤ P) (hP : P ≤ 2) (hQ0 : 0 ≤ Q)
    (hQ : Q ≤ 1) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ 3) (hD : 0 ≤ D)
    (hbig : 16 * (3 * c0 + D * σ / 8) ≤ 3 * σ * n) :
    (n * a + c0) * P + (n * (1 + a) + c0) * (σ / 4) * Q + ((n * (1 + a) + c0) * Λ + D) * σ / 8 ≤
      σ * n := by
  set Lr := n * (1 + a) + c0
  have hLr : 0 ≤ Lr := by positivity
  have h1 : (n * a + c0) * P ≤ 2 * (n * a) + 2 * c0 := by
    have hna : 0 ≤ n * a + c0 := by positivity
    calc (n * a + c0) * P ≤ (n * a + c0) * 2 := mul_le_mul_of_nonneg_left hP hna
      _ = _ := by ring
  have h1' : 2 * (n * a) ≤ n * σ / 8 := by nlinarith
  have h2 : Lr * (σ / 4) * Q ≤ Lr * (σ / 4) := by
    have : 0 ≤ Lr * (σ / 4) := by positivity
    nlinarith
  have h3 : (Lr * Λ + D) * σ / 8 ≤ (3 * Lr + D) * σ / 8 := by
    have h := mul_le_mul_of_nonneg_left hΛ hLr
    have e : (3 * Lr + D) * σ / 8 - (Lr * Λ + D) * σ / 8 = (Lr * 3 - Lr * Λ) * (σ / 8) := by ring
    have : 0 ≤ (Lr * 3 - Lr * Λ) * (σ / 8) := mul_nonneg (by linarith) (by positivity)
    linarith
  have h4 : Lr * (σ / 4) + (3 * Lr + D) * σ / 8 = Lr * σ * (5 / 8) + D * σ / 8 := by ring
  have h5 : Lr * σ * (5 / 8) ≤ n * σ * (5 / 8) * (257 / 256) + c0 := by
    have : n * a ≤ n * (1 / 256) := by nlinarith
    have : c0 * σ * (5 / 8) ≤ c0 := by nlinarith
    have e : Lr * σ * (5 / 8) = n * σ * (5 / 8) + n * a * σ * (5 / 8) + c0 * σ * (5 / 8) := by
      simp only [Lr]; ring
    nlinarith
  nlinarith

section Sum2

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
  {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
  {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))
include hL hset hW hdom

omit hη in
/-- `Σ_j λ_j o_j ≤ 2` (room, `F ≤ 3`, the setup estimate). -/
theorem sr2lvkprx_mix_o (hF : Sr2StepFBound S) :
    ∑ j, L.lam (sr2lvkdXs N es) j * (W j).o ≤ 2 := by
  set xs := sr2lvkdXs N es
  obtain ⟨_, t, ht, hinv⟩ := hset xs hdom
  have hF3 := hF xs hdom
  unfold sr2fsF at hF3
  have hσ := sr2LSlack_pos
  have hroom : ∑ j, L.lam xs j * (W j).o ≤ (S.st xs).B := by
    have hB : (S.st xs).B = ∑ j, L.lam xs j * (L.blk j).s.B := by
      rw [hL.st _ hdom]; rfl
    rw [hB]
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hL.lam_nonneg _ hdom j)
    have := (hW j).room
    have := (hW j).f_pos
    have := (hW j).state.k_pos
    have := (hW j).state.G_lt
    have := (hW j).state.G_nonneg
    linarith
  have := hinv.B_gt; have := hinv.A_gt; have := hinv.RG; have := hinv.G_lt; have := hinv.w_lt
  linarith

/-- **Crossings against the cap**: `Σσ ≤ n Σ_j λ_j cap_j + σ n` once
`16 (3 c0 + nb M σ/8) ≤ 3 σ n` (`c0 = (2 nb + 4)/σ`). -/
theorem sr2lvkprx_sig_cap (hF : Sr2StepFBound S) (hη : 0 ≤ η)
    (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) (hηm : η ≤ sr2LSlack ^ 2 / 16)
    (hn : 16 * (3 * (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) +
      (L.nb * sr2lvkpMB L W : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 8) ≤
        3 * ((sr2LSlack : ℚ) : ℝ) * (Nat.log2 N : ℝ))
    (l₁ X₁ l₂ X₂ : ℕ) :
    (((sr2lvkpSig L W η N es l₁ X₁ l₂ X₂).sum : ℕ) : ℝ) ≤
      (((Nat.log2 N : ℚ) * ∑ j, L.lam (sr2lvkdXs N es) j * sr2lvkdcCap (L.blk j).s (W j) : ℚ) : ℝ) +
        ((sr2LSlack : ℚ) : ℝ) * (Nat.log2 N : ℝ) := by
  set xs := sr2lvkdXs N es
  set σ : ℚ := sr2LSlack
  have hσ : (0 : ℚ) < σ := sr2LSlack_pos
  have hσ1 : σ ≤ 1 / 16 := by simp only [σ]; sr2_slack
  have h0 := sr2lvkprx_sig_sum hL hW hη hdom hBig l₁ X₁ l₂ X₂
  set x : Fin L.nb → ℚ := fun j => min ((L.blk j).s.R - (W j).m) (W j).o
  set P : ℚ := ∑ j, if sr2lvkpIsP L W j.val then L.lam xs j * x j else 0
  set Q : ℚ := ∑ j, if sr2lvkpIsP L W j.val then L.lam xs j else 0
  have hl : ∀ j, 0 ≤ L.lam xs j := fun j => hL.lam_nonneg _ hdom j
  have ho : ∀ j, 0 ≤ (W j).o := fun j => by
    rcases (hW j).o_pos with h | h
    · rw [h]
    · linarith
  have hx0 : ∀ j, 0 ≤ x j := fun j => le_min (by linarith [(hW j).n_pos]) (ho j)
  -- (i) the caps
  have hi : ∑ j, L.lam xs j * (min (W j).m (W j).f +
      (if sr2lvkpIsP L W j.val then 0 else sr2lvkprxCapO (L.blk j).s (W j))) + P =
      ∑ j, L.lam xs j * sr2lvkdcCap (L.blk j).s (W j) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    cases hP : sr2lvkpIsP L W j.val
    · simp only [hP, Bool.false_eq_true, if_false, add_zero, sr2lvkprxCapO, sr2lvkdcCap]
    · obtain ⟨b, hb, -⟩ := sr2lvkpl_isP L W j.2 hP
      simp only [Fin.eta] at hb
      obtain ⟨-, -, he, hoe, -, -⟩ := (hW j).menu b hb
      have ho0 : (W j).o ≠ 0 := by intro h; rw [h] at hoe; linarith
      simp only [hP, if_true, add_zero, sr2lvkdcCap, ho0, if_false, x]
      ring
  -- (ii) the projected sum
  have hii : ∑ j, (if sr2lvkpIsP L W j.val then
      ((L.lam xs j * (min ((L.blk j).s.R - (W j).m) (W j).o + σ / 4) : ℚ) : ℝ) else 0) =
      (P : ℝ) + ((σ : ℚ) : ℝ) / 4 * (Q : ℝ) := by
    simp only [P, Q, Rat.cast_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    cases hP : sr2lvkpIsP L W j.val
    · simp
    · simp only [if_true, x]; push_cast; ring
  have hP0 : 0 ≤ P := sum_nonneg fun j _ => by
    split
    · exact mul_nonneg (hl j) (hx0 j)
    · exact le_rfl
  have hP2 : P ≤ 2 := by
    refine le_trans (sum_le_sum fun j _ => ?_) (sr2lvkprx_mix_o hL hset hW hdom hF)
    split
    · exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hl j)
    · exact mul_nonneg (hl j) (ho j)
  have hQ0 : 0 ≤ Q := sum_nonneg fun j _ => by
    split
    · exact hl j
    · exact le_rfl
  have hQ1 : Q ≤ 1 := by
    rw [← hL.lam_sum _ hdom]
    refine sum_le_sum fun j _ => ?_
    split
    · exact le_rfl
    · exact hl j
  have hΛ := sr2lvkprg_lam_le hL hset hF hW hdom
  have hΛ0 : 0 ≤ ∑ j, sr2lvkpLam L W N es j :=
    sum_nonneg fun j _ => sr2lvkprf_lam_nonneg hL hW hdom j
  have hΛR : ∑ j, ((sr2lvkpLam L W N es j : ℚ) : ℝ) = ((∑ j, sr2lvkpLam L W N es j : ℚ) : ℝ) := by
    push_cast; rfl
  have hLr : sr2lvkdLr L η N = (Nat.log2 N : ℝ) * (1 + ((η / σ : ℚ) : ℝ)) +
      (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) := by
    unfold sr2lvkdLr; push_cast; ring
  have ha : η / σ ≤ σ / 16 := by
    rw [div_le_iff₀ hσ]; nlinarith
  have hexc := sr2lvkprx_excess (n := (Nat.log2 N : ℝ)) (a := ((η / σ : ℚ) : ℝ))
    (c0 := (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ)) (P := (P : ℝ)) (Q := (Q : ℝ))
    (Λ := ((∑ j, sr2lvkpLam L W N es j : ℚ) : ℝ)) (D := (L.nb * sr2lvkpMB L W : ℝ))
    (σ := ((σ : ℚ) : ℝ)) (by exact_mod_cast hσ)
    (by rw [show (1 / 16 : ℝ) = ((1 / 16 : ℚ) : ℝ) by norm_num]; exact_mod_cast hσ1)
    (by exact_mod_cast div_nonneg hη hσ.le) (by push_cast; exact_mod_cast ha)
    (Nat.cast_nonneg _) (by have : (0 : ℚ) ≤ (2 * L.nb + 4) / sr2LSlack := by positivity
                            exact_mod_cast this)
    (by exact_mod_cast hP0) (by exact_mod_cast hP2) (by exact_mod_cast hQ0)
    (by exact_mod_cast hQ1) (by exact_mod_cast hΛ0) (by exact_mod_cast hΛ) (by positivity) hn
  rw [hii, hΛR, hLr] at h0
  have hiR : (((Nat.log2 N : ℚ) * ∑ j, L.lam xs j * (min (W j).m (W j).f +
      (if sr2lvkpIsP L W j.val then 0 else sr2lvkprxCapO (L.blk j).s (W j))) : ℚ) : ℝ) =
      (((Nat.log2 N : ℚ) * ∑ j, L.lam xs j * sr2lvkdcCap (L.blk j).s (W j) : ℚ) : ℝ) -
        (Nat.log2 N : ℝ) * (P : ℝ) := by
    rw [← hi]; push_cast; ring
  rw [hiR] at h0
  linarith

omit hset hdom in
/-- Per block: `cap + σ ≤ R`, `G + cap + σ ≤ A`, `G + cap + σ ≤ B − k`. -/
theorem sr2lvkprx_cap_blk
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j)) (j : Fin L.nb) :
    sr2lvkdcCap (L.blk j).s (W j) + sr2LSlack ≤ (L.blk j).s.R ∧
      (L.blk j).s.G + sr2lvkdcCap (L.blk j).s (W j) + sr2LSlack ≤ (L.blk j).s.A ∧
      (L.blk j).s.G + sr2lvkdcCap (L.blk j).s (W j) + sr2LSlack ≤ (L.blk j).s.B - (W j).k := by
  have hmg := (hW j).margin
  have hroom := (hW j).room
  have hG := (hW j).state.G_lt
  have hσ := sr2LSlack_pos
  have ho : 0 ≤ (W j).o := by
    rcases (hW j).o_pos with h | h
    · rw [h]
    · linarith
  have hc1 : sr2lvkdcCap (L.blk j).s (W j) ≤ (W j).m + (W j).o := by
    unfold sr2lvkdcCap
    have := min_le_left (W j).m (W j).f
    split_ifs
    · linarith
    · have := min_le_right ((L.blk j).s.R - (W j).m) (W j).o; linarith
  have hc2 : sr2lvkdcCap (L.blk j).s (W j) ≤ (W j).f + (W j).o := by
    unfold sr2lvkdcCap
    have := min_le_right (W j).m (W j).f
    split_ifs
    · linarith
    · have := min_le_right ((L.blk j).s.R - (W j).m) (W j).o; linarith
  refine ⟨by linarith, ?_, by linarith⟩
  have := hcap j; have := hL.cross j
  unfold sr2lvkdcCap; linarith

/-- **`child_R` and `child_G`** of a projected tuple. -/
theorem sr2lvkprx_child (hF : Sr2StepFBound S) (hη : 0 ≤ η)
    (hBig : sr2lvkpBig L W (sr2lvkpMB L W)) (hηm : η ≤ sr2LSlack ^ 2 / 16)
    (hn : 16 * (3 * (((2 * L.nb + 4) / sr2LSlack : ℚ) : ℝ) +
      (L.nb * sr2lvkpMB L W : ℝ) * ((sr2LSlack : ℚ) : ℝ) / 8) ≤
        3 * ((sr2LSlack : ℚ) : ℝ) * (Nat.log2 N : ℝ))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j)) (hN : 2 ≤ N)
    (l₁ X₁ l₂ X₂ : ℕ) :
    0 ≤ (sr2stChild S L N es (sr2lvkpSig L W η N es l₁ X₁ l₂ X₂) 0 false).R ∧
      ((sr2stChild S L N es (sr2lvkpSig L W η N es l₁ X₁ l₂ X₂) 0 false).G ≤
          (sr2stChild S L N es (sr2lvkpSig L W η N es l₁ X₁ l₂ X₂) 0 false).B ∧
        (sr2stChild S L N es (sr2lvkpSig L W η N es l₁ X₁ l₂ X₂) 0 false).G ≤
          (sr2stChild S L N es (sr2lvkpSig L W η N es l₁ X₁ l₂ X₂) 0 false).A) := by
  set σs := sr2lvkpSig L W η N es l₁ X₁ l₂ X₂
  set xs := sr2lvkdXs N es
  obtain ⟨hR', hA', hB', -, hG'⟩ := sr2lvkdc_child (S := S) hW N es σs
  rw [hR', hA', hB', hG']
  change 0 ≤ (S.st xs).R - _ ∧ ((S.st xs).G + _ ≤ (S.st xs).B - L.k xs ∧ (S.st xs).G + _ ≤ (S.st xs).A)
  have hsum := sr2lvkprx_sig_cap hL hset hW hdom hF hη hBig hηm hn l₁ X₁ l₂ X₂
  set n := Nat.log2 N
  have hn1 : 1 ≤ n := (Nat.le_log2 (by omega)).2 (by simpa using hN)
  have hsumQ : ((σs.sum : ℕ) : ℚ) ≤ (n : ℚ) * ∑ j, L.lam xs j * sr2lvkdcCap (L.blk j).s (W j) +
      sr2LSlack * n := by
    have : ((σs.sum : ℕ) : ℝ) ≤ (((n : ℚ) * ∑ j, L.lam xs j * sr2lvkdcCap (L.blk j).s (W j) +
        sr2LSlack * n : ℚ) : ℝ) := by push_cast at hsum ⊢; exact hsum
    exact_mod_cast this
  have hrate : srExchRate N σs.sum ≤ ∑ j, L.lam xs j * sr2lvkdcCap (L.blk j).s (W j) + sr2LSlack := by
    unfold srExchRate
    have hm : max 1 (n : ℚ) = n := max_eq_right (by exact_mod_cast hn1)
    rw [hm, div_le_iff₀ (by exact_mod_cast hn1)]
    linarith
  have hl : ∀ j, 0 ≤ L.lam xs j := fun j => hL.lam_nonneg _ hdom j
  have hsl : ∑ j, L.lam xs j * sr2LSlack = sr2LSlack := by
    rw [← sum_mul, hL.lam_sum _ hdom, one_mul]
  have hR : (S.st xs).R = ∑ j, L.lam xs j * (L.blk j).s.R := by rw [hL.st _ hdom]; rfl
  have hA : (S.st xs).A = ∑ j, L.lam xs j * (L.blk j).s.A := by rw [hL.st _ hdom]; rfl
  have hB : (S.st xs).B = ∑ j, L.lam xs j * (L.blk j).s.B := by rw [hL.st _ hdom]; rfl
  have hG : (S.st xs).G = ∑ j, L.lam xs j * (L.blk j).s.G := by rw [hL.st _ hdom]; rfl
  have hk : L.k xs = ∑ j, L.lam xs j * (W j).k := by rw [sr2lvkdd_k hW]; rfl
  have s1 : ∑ j, L.lam xs j * sr2lvkdcCap (L.blk j).s (W j) + sr2LSlack ≤ (S.st xs).R := by
    rw [hR, ← hsl, ← sum_add_distrib]
    exact sum_le_sum fun j _ => by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (sr2lvkprx_cap_blk hL hW hcap j).1 (hl j)
  have s2 : (S.st xs).G + (∑ j, L.lam xs j * sr2lvkdcCap (L.blk j).s (W j) + sr2LSlack) ≤
      (S.st xs).A := by
    rw [hA, hG, ← hsl, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun j _ => by
      rw [← mul_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith [(sr2lvkprx_cap_blk hL hW hcap j).2.1]) (hl j)
  have s3 : (S.st xs).G + (∑ j, L.lam xs j * sr2lvkdcCap (L.blk j).s (W j) + sr2LSlack) ≤
      (S.st xs).B - L.k xs := by
    rw [hB, hG, hk, ← hsl, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_le_sum fun j _ => by
      rw [← mul_add, ← mul_add, ← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith [(sr2lvkprx_cap_blk hL hW hcap j).2.2]) (hl j)
  refine ⟨by linarith, by linarith, by linarith⟩

end Sum2

end APSPResearch.Modular.SharedRows

end
end

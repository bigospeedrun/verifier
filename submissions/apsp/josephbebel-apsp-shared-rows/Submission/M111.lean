module

public import Submission.M104
public import Submission.M109
public import Submission.M110
public import Submission.M112
public meta import Submission.M3
public import Submission.M34
public import Submission.M35
public import Submission.M39
public import Submission.M54
public import Submission.M72
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-!
# Stage 1 Primary Contact-Geometry Price Bound & Unconditional 45-Call Schedule (`ModSrPrimaryPriceDone`)

1. `srPrimaryAxes_contactPriceTestOK : SrContactPriceTestOK srPrimaryAxes`
2. `srPrimaryAxes_incRank_le`: asymptotic rank bound for `srPrimaryAxes` via `srContact_incRank_le`.
3. `srAllContact_incProdRate_done`: unconditional `IncProdRate (srAllContactMenu Ms)` for all 45 calls.
4. `srContactSchedule_root_solved_done`: unconditional root modular-listing theorem (0 hypotheses).
-/

namespace APSPResearch
namespace Modular

open Classical SrIval Ck SrPriceFan SharedRows

/-! ## §1. Algebraic Bridge from `ModSrContactSound` to `ModSrContactBridge` -/

private abbrev srSig (z0 z1 z2 : ℝ) : ℕ → ℝ :=
  fun k => match k with | 0 => z0 | 1 => z1 | 2 => z2 | _ => 0








/-! ## §2. Stage 1 Primary Contact-Geometry Price Test & Asymptotic Rank Bound -/




/-! ## §3. Unconditional 45-Call `IncProdRate` (`srAllContact_incProdRate_done`) -/









/-! ## §4. Completely Unconditional Root 6-Family Schedule Theorem -/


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
# Shared-Rows Light-RAM `ThreeKeyProducer` Table Builder & Menu-Shape Bridge (`ModSrRuntimeProducer`)

1. **Array Helpers (`srCopyArrBody`/`srCopyArr_ends`, `srFillIdBody`/`srFillId_ends`)**.
2. **Light-RAM `ThreeKeyProducer` Table Builder (`srBuildThreeKeyTabsBody` /
   `srBuildThreeKeyTabs_ends` / `srThreeKeyMem_of_builtTabs`)**:
   Constructs `SLOT`, `POINT_BIN`, `POINT_ROW`, `POINT_PHASE`, `LEFT_MID`, `DECODE`, `READ_BLK`,
   `Q_READ`, `Q_POOL`, `READ_TAB`, `Q_TAB`, `DONORS`, `RIGHT_W` in Light-RAM from `SrListCsr` +
   `POOL` (`srApplyPoolLayoutBody`) + `PHASE` (`srMultiPhaseBody`) + layout inputs, proving all
   `ThreeKeyProducer` invariants (`pool_slot_inj`, `decode`, `route`, per-item soundness) and
   `SrThreeKeyMem`.
3.
-/

namespace APSPResearch.Modular.SharedRows

open Light
open scoped BigOperators

/-! ## 1. Contiguous Copy & Identity-Fill Primitives -/

/-- Copy `len` words from `SRC[0..len)` to `DST[0..len)` (`O(len)` steps). -/
def srCopyArrBody : Stmt :=
  .set 3 (k 0) ;;
  .while (v 3 <' v 0) (.store (v 2 +' v 3) (M (v 1 +' v 3)) ;; .set 3 (v 3 +' k 1)) ;;
  .set 0 (v 0)

def srCopyArrSteps (len : ℕ) : ℕ := 26 * len + 20

/-- Fill `DST[i] := i` for `i < len` (`O(len)` steps; builds `READ_TAB` and `Q_TAB`). -/
def srFillIdBody : Stmt :=
  .set 2 (k 0) ;;
  .while (v 2 <' v 0) (.store (v 1 +' v 2) (v 2) ;; .set 2 (v 2 +' k 1)) ;;
  .set 0 (v 0)

def srFillIdSteps (len : ℕ) : ℕ := 20 * len + 20

lemma srCopyArr_ends {lim : Limits} {Prog : Program} {dp len SRC DST : ℕ} {μ : ℕ → ℤ}
    (hsp_s : SRC + len ≤ lim.space) (hsp_d : DST + len ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hdisj : ∀ a, SRC ≤ a → a < SRC + len → a < DST ∨ DST + len ≤ a) :
    Ends lim Prog dp srCopyArrBody ⟨frame [(len : ℤ), SRC, DST], μ⟩ (srCopyArrSteps len) fun σ =>
      σ.loc 0 = (len : ℤ) ∧ (∀ i < len, σ.mem (DST + i) = μ (SRC + i)) ∧
      (∀ a, a < DST ∨ DST + len ≤ a → σ.mem a = μ a) := by
  unfold srCopyArrBody srCopyArrSteps
  let initL : List ℤ := [(len : ℤ), SRC, DST]
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  let I (i : ℕ) (σ : State) : Prop :=
    i ≤ len ∧ (∀ r < 3, σ.loc r = frame initL r) ∧ σ.loc 3 = (i : ℤ) ∧
    (∀ j < i, σ.mem (DST + j) = μ (SRC + j)) ∧ (∀ a, a < DST ∨ DST + i ≤ a → σ.mem a = μ a)
  refine sr_next (len * 24 + 6) ((Ends.while (Q := I len) I len (fun _ => 20) ?_ ?_ ?_).mono (by
      have hcc : (v 3 <' v 0).cost = 3 := rfl
      simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega) (fun _ h => h)) (by light_time) ?_
  · exact ⟨Nat.zero_le _, fun r hr => by simp [initL, Function.update_of_ne (by omega : r ≠ 3)], by simp, fun _ h => by omega, fun _ _ => rfl⟩
  · intro i ⟨loci, μi⟩ hi ⟨_, hloc, h3, hdone, hpres⟩; dsimp only at hloc h3 hdone hpres
    have h0i : loci 0 = (len : ℤ) := by simpa [initL, frame] using hloc 0 (by omega)
    have h1i : loci 1 = (SRC : ℤ) := by simpa [initL, frame] using hloc 1 (by omega)
    have h2i : loci 2 = (DST : ℤ) := by simpa [initL, frame] using hloc 2 (by omega)
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h3, h0i]; omega, ?_⟩
    have hmS : μi (SRC + i) = μ (SRC + i) := hpres _ (by have := hdisj (SRC + i) (by omega) (by omega); omega)
    refine sr_storeThen (DST + i) (μ (SRC + i)) ?_
      ⟨sr_gv_addN (sr_gv_var h2i) (sr_gv_var h3) (by omega),
       sr_gv_load (sr_gv_addN (sr_gv_var h1i) (sr_gv_var h3) (by omega)) (by omega) hmS, by omega⟩ (by light_time)
    refine sr_set ((i + 1 : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var h3) (sr_gv_const (c := 1) (by omega)) (by omega)) (by light_time)
    refine ⟨hi, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 3), hloc r hr], by simp,
      fun j hj => by dsimp only; by_cases hji : j = i
                     · subst hji; simp
                     · rw [Function.update_of_ne (by omega)]; exact hdone j (by omega),
      fun a ha => by dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres a (by omega)⟩
  · intro ⟨locf, μf⟩ hI; have ⟨_, hloc, h3, _, _⟩ := hI; dsimp only at hloc h3
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h3, show locf 0 = (len : ℤ) by simpa [initL, frame] using hloc 0 (by omega)]; omega, hI⟩
  · rintro ⟨locf, μf⟩ ⟨_, hloc, _, hdone, hpres⟩; dsimp only at hloc hdone hpres
    refine sr_set (len : ℤ) ⟨by simp, hdone, hpres⟩
      (sr_gv_var (by simpa [initL, frame] using hloc 0 (by omega))) (by simp only [Expr.cost]; omega)

lemma srFillId_ends {lim : Limits} {Prog : Program} {dp len DST : ℕ} {μ : ℕ → ℤ}
    (hsp_d : DST + len ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Ends lim Prog dp srFillIdBody ⟨frame [(len : ℤ), DST], μ⟩ (srFillIdSteps len) fun σ =>
      σ.loc 0 = (len : ℤ) ∧ (∀ i < len, σ.mem (DST + i) = (i : ℤ)) ∧
      (∀ a, a < DST ∨ DST + len ≤ a → σ.mem a = μ a) := by
  unfold srFillIdBody srFillIdSteps
  let initL : List ℤ := [(len : ℤ), DST]
  refine sr_setThen (0 : ℤ) ?_ (sr_gv_const (c := 0) (by omega)) (by light_time)
  let I (i : ℕ) (σ : State) : Prop :=
    i ≤ len ∧ (∀ r < 2, σ.loc r = frame initL r) ∧ σ.loc 2 = (i : ℤ) ∧
    (∀ j < i, σ.mem (DST + j) = (j : ℤ)) ∧ (∀ a, a < DST ∨ DST + i ≤ a → σ.mem a = μ a)
  refine sr_next (len * 18 + 6) ((Ends.while (Q := I len) I len (fun _ => 14) ?_ ?_ ?_).mono (by
      have hcc : (v 2 <' v 0).cost = 3 := rfl
      simp only [hcc, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega) (fun _ h => h)) (by light_time) ?_
  · exact ⟨Nat.zero_le _, fun r hr => by simp [initL, Function.update_of_ne (by omega : r ≠ 2)], by simp, fun _ h => by omega, fun _ _ => rfl⟩
  · intro i ⟨loci, μi⟩ hi ⟨_, hloc, h2, hdone, hpres⟩; dsimp only at hloc h2 hdone hpres
    have h0i : loci 0 = (len : ℤ) := by simpa [initL, frame] using hloc 0 (by omega)
    have h1i : loci 1 = (DST : ℤ) := by simpa [initL, frame] using hloc 1 (by omega)
    refine ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h2, h0i]; omega, ?_⟩
    refine sr_storeThen (DST + i) (i : ℤ) ?_ ⟨sr_gv_addN (sr_gv_var h1i) (sr_gv_var h2) (by omega), sr_gv_var h2, by omega⟩ (by light_time)
    refine sr_set ((i + 1 : ℕ) : ℤ) ?_ (sr_gv_addN (sr_gv_var h2) (sr_gv_const (c := 1) (by omega)) (by omega)) (by light_time)
    refine ⟨hi, fun r hr => by simp [Function.update_of_ne (by omega : r ≠ 2), hloc r hr], by simp,
      fun j hj => by dsimp only; by_cases hji : j = i
                     · subst hji; simp
                     · rw [Function.update_of_ne (by omega)]; exact hdone j (by omega),
      fun a ha => by dsimp only; rw [Function.update_of_ne (by omega)]; exact hpres a (by omega)⟩
  · intro ⟨locf, μf⟩ hI; have ⟨_, hloc, h2, _, _⟩ := hI; dsimp only at hloc h2
    exact ⟨⟨trivial, trivial⟩, by simp only [Cond.Holds, Expr.val, h2, show locf 0 = (len : ℤ) by simpa [initL, frame] using hloc 0 (by omega)]; omega, hI⟩
  · rintro ⟨locf, μf⟩ ⟨_, hloc, _, hdone, hpres⟩; dsimp only at hloc hdone hpres
    refine sr_set (len : ℤ) ⟨by simp, hdone, hpres⟩
      (sr_gv_var (by simpa [initL, frame] using hloc 0 (by omega))) (by simp only [Expr.cost]; omega)

/-! ## 2. Combined Light-RAM Table Builder (`srBuildThreeKeyTabsBody` + `srBuildThreeKeyTabs_ends`) -/

/-- **Combined Light-RAM `ThreeKeyProducer` Table Builder (`srBuildThreeKeyTabsBody`)**:
orchestrates `iCopy` (`srCopyArrBody`), `iFillId` (`srFillIdBody`), `iFillQ` (`srFillQReadPoolBody`),
`iSlot` (`srBuildSlotBody`), and `iDonDec` (`srBuildDonorsDecodeBody`) to construct all 13 tables:
`SLOT`, `POINT_BIN`, `POINT_ROW`, `POINT_PHASE`, `LEFT_MID`, `DECODE`, `READ_BLK`, `Q_READ`,
`Q_POOL`, `READ_TAB`, `Q_TAB`, `DONORS`, `RIGHT_W`, returning `nDonors` in `v 0`. -/
def srBuildThreeKeyTabsBody (iCopy iFillId iFillQ iSlot iDonDec : ℕ) : Stmt :=
  .call iSlot [v 2, v 1, v 8, v 9, v 16] 29 ;;
  .call iCopy [v 0 *' v 2, v 10, v 17] 29 ;;
  .call iCopy [v 0 *' v 2, v 11, v 18] 29 ;;
  .call iCopy [v 0 *' v 2, v 12, v 19] 29 ;;
  .call iCopy [v 0 *' v 1, v 13, v 20] 29 ;;
  .call iCopy [v 5, v 14, v 22] 29 ;;
  .call iCopy [v 5 *' v 1 *' v 6, v 15, v 28] 29 ;;
  .call iFillId [v 5, v 25] 29 ;;
  .call iFillId [v 5 *' v 2, v 26] 29 ;;
  .call iFillQ [v 5, v 2, v 23, v 24] 29 ;;
  .call iDonDec [v 0, v 1, v 2, v 3, v 4, v 7, v 8, v 17, v 20, v 27, v 21] 0

/-- Total step budget for `srBuildThreeKeyTabsBody`. -/
def srBuildThreeKeyTabsSteps (nB nJ nP nBin nMid nR qPh : ℕ) : ℕ :=
  srBuildSlotSteps nP nJ + 3 * srCopyArrSteps (nB * nP) + srCopyArrSteps (nB * nJ) +
  srCopyArrSteps nR + srCopyArrSteps (nR * nJ * (qPh + 1)) +
  srFillIdSteps nR + srFillIdSteps (nR * nP) + srFillQReadPoolSteps nR nP +
  srBuildDonorsDecodeSteps nBin nMid nB nJ + 200

/-- Contiguous non-overlapping output arena for `srBuildThreeKeyTabsBody` (all input buffers lie
below `POOL_CNT`, and the 14 scratch/output arrays lie sequentially in `[POOL_CNT, lim.space)`). -/
structure SrTabsArena (nB nJ nP nBin nMid nR qPh limSp : ℕ) where
  L_OFF : ℕ
  POOL : ℕ
  BIN_IN : ℕ
  ROW_IN : ℕ
  PHASE_IN : ℕ
  MID_IN : ℕ
  RBLK_IN : ℕ
  RW_IN : ℕ
  POOL_CNT : ℕ
  SLOT : ℕ
  POINT_BIN : ℕ
  POINT_ROW : ℕ
  POINT_PHASE : ℕ
  LEFT_MID : ℕ
  DECODE : ℕ
  READ_BLK : ℕ
  Q_READ : ℕ
  Q_POOL : ℕ
  READ_TAB : ℕ
  Q_TAB : ℕ
  DONORS : ℕ
  RIGHT_W : ℕ
  hin_lo : L_OFF + nB * nJ + 1 ≤ POOL_CNT
  hin_p : POOL + nJ ≤ POOL_CNT
  hin_bin : BIN_IN + nB * nP ≤ POOL_CNT
  hin_row : ROW_IN + nB * nP ≤ POOL_CNT
  hin_ph : PHASE_IN + nB * nP ≤ POOL_CNT
  hin_mid : MID_IN + nB * nJ ≤ POOL_CNT
  hin_rb : RBLK_IN + nR ≤ POOL_CNT
  hin_rw : RW_IN + nR * nJ * (qPh + 1) ≤ POOL_CNT
  ho1 : POOL_CNT + nP ≤ SLOT
  ho2 : SLOT + nJ ≤ POINT_BIN
  ho3 : POINT_BIN + nB * nP ≤ POINT_ROW
  ho4 : POINT_ROW + nB * nP ≤ POINT_PHASE
  ho5 : POINT_PHASE + nB * nP ≤ LEFT_MID
  ho6 : LEFT_MID + nB * nJ ≤ READ_BLK
  ho7 : READ_BLK + nR ≤ RIGHT_W
  ho8 : RIGHT_W + nR * nJ * (qPh + 1) ≤ READ_TAB
  ho9 : READ_TAB + nR ≤ Q_TAB
  ho10 : Q_TAB + nR * nP ≤ Q_READ
  ho11 : Q_READ + nR * nP ≤ Q_POOL
  ho12 : Q_POOL + nR * nP ≤ DONORS
  ho13 : DONORS + 4 * (nB * nJ) ≤ DECODE
  ho14 : DECODE + nBin * nMid ≤ limSp

set_option maxHeartbeats 1200000 in
/-- **Deliverable 2a: Exact Light-RAM Specification of `srBuildThreeKeyTabsBody`**:
builds ALL 13 `ThreeKeyProducer` tables (`SLOT`, `POINT_BIN`, `POINT_ROW`, `POINT_PHASE`,
`LEFT_MID`, `DECODE`, `READ_BLK`, `Q_READ`, `Q_POOL`, `READ_TAB`, `Q_TAB`, `DONORS`, `RIGHT_W`)
in Light-RAM from `SrListCsr` + `POOL` + `PHASE` + layout inputs, proving every table invariant
for `P = srBuildThreeKeyProducer ...` (hence `pool_slot_inj`, `decode_leftMiddle`, `route_leftMiddle`). -/
theorem srBuildThreeKeyTabs_ends {lim : Limits} {Prog : Program}
    {dp iCopy iFillId iFillQ iSlot iDonDec nB numI nJ w nP nS nBin nRow nMid nR qPh : ℕ}
    {inst : SrListInst nB numI nJ w} {μ : ℕ → ℤ}
    (ar : SrTabsArena nB nJ nP nBin nMid nR qPh lim.space)
    (csr : SrListCsr inst μ) (hLOFF : csr.L_OFF = ar.L_OFF)
    (hL_val : ∀ p < csr.lOff (nB * nJ), 0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (hLV_in : csr.L_VAL + csr.lOff (nB * nJ) ≤ ar.POOL_CNT)
    (hT_in : csr.T_TAB + numI * nJ ≤ ar.POOL_CNT)
    (hEO_in : csr.E_OFF + nB + 1 ≤ ar.POOL_CNT)
    (hEI_in : csr.E_I + csr.eOff nB ≤ ar.POOL_CNT)
    (hED_in : csr.E_D + csr.eOff nB ≤ ar.POOL_CNT)
    (pool : Fin nJ → Fin nP)
    (hcap : ∀ a : Fin nP, (Finset.univ.filter fun j : Fin nJ => pool j = a).card ≤ nS)
    (pointBin : Fin nB × Fin nP → Fin nBin) (pointRow : Fin nB × Fin nP → Fin nRow)
    (pointPhase : Fin nB × Fin nP → ZMod (qPh + 1)) (leftMid : Fin nB → Fin nJ → Fin nMid)
    (hsound : SrLayoutSound inst pool pointBin pointRow leftMid)
    (readBlock : Fin nR → Fin nB) (rightW : Fin nR → Fin nJ → ZMod (qPh + 1) → ℤ)
    (hCopy : Prog[iCopy]? = some srCopyArrBody) (hFillId : Prog[iFillId]? = some srFillIdBody)
    (hFillQ : Prog[iFillQ]? = some srFillQReadPoolBody) (hSlot : Prog[iSlot]? = some srBuildSlotBody)
    (hDonDec : Prog[iDonDec]? = some srBuildDonorsDecodeBody)
    (hdp : dp < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word) (hw4 : (4 : ℤ) ≤ lim.word)
    (hnB_w : (nB : ℤ) ≤ lim.word) (hnR_w : (nR : ℤ) ≤ lim.word) (hnRJ_w : ((nR * nJ : ℕ) : ℤ) ≤ lim.word)
    (hPOOL : ∀ j : Fin nJ, μ (ar.POOL + j.val) = ((pool j).val : ℤ))
    (hBIN : ∀ (b : Fin nB) (a : Fin nP), μ (ar.BIN_IN + (b.val * nP + a.val)) = ((pointBin (b, a)).val : ℤ))
    (hROW : ∀ (b : Fin nB) (a : Fin nP), μ (ar.ROW_IN + (b.val * nP + a.val)) = ((pointRow (b, a)).val : ℤ))
    (hPH : ∀ (b : Fin nB) (a : Fin nP), μ (ar.PHASE_IN + (b.val * nP + a.val)) = ((pointPhase (b, a)).val : ℤ))
    (hMID : ∀ (b : Fin nB) (j : Fin nJ), μ (ar.MID_IN + (b.val * nJ + j.val)) = ((leftMid b j).val : ℤ))
    (hRB : ∀ r : Fin nR, μ (ar.RBLK_IN + r.val) = ((readBlock r).val : ℤ))
    (hRW : ∀ (r : Fin nR) (j : Fin nJ) (ph : ZMod (qPh + 1)),
      μ (ar.RW_IN + ((r.val * nJ + j.val) * (qPh + 1) + ph.val)) = rightW r j ph) :
    let P := srBuildThreeKeyProducer inst pool hcap pointBin pointRow pointPhase leftMid hsound readBlock rightW
    Ends lim Prog dp (srBuildThreeKeyTabsBody iCopy iFillId iFillQ iSlot iDonDec)
      ⟨frame [(nB : ℤ), nJ, nP, nBin, nMid, nR, (qPh + 1 : ℕ),
              ar.L_OFF, ar.POOL, ar.POOL_CNT, ar.BIN_IN, ar.ROW_IN, ar.PHASE_IN, ar.MID_IN,
              ar.RBLK_IN, ar.RW_IN, ar.SLOT, ar.POINT_BIN, ar.POINT_ROW, ar.POINT_PHASE,
              ar.LEFT_MID, ar.DECODE, ar.READ_BLK, ar.Q_READ, ar.Q_POOL, ar.READ_TAB,
              ar.Q_TAB, ar.DONORS, ar.RIGHT_W], μ⟩
      (srBuildThreeKeyTabsSteps nB nJ nP nBin nMid nR qPh) fun σ =>
        σ.loc 0 = ((srEnabledDonors inst).length : ℤ) ∧
        (∀ j : Fin nJ, σ.mem (ar.SLOT + j.val) = ((P.slot j).val : ℤ)) ∧
        (∀ (b : Fin nB) (a : Fin nP), σ.mem (ar.POINT_BIN + b.val * nP + a.val) = ((P.pointBin (b, a)).val : ℤ)) ∧
        (∀ (b : Fin nB) (a : Fin nP), σ.mem (ar.POINT_ROW + b.val * nP + a.val) = ((P.pointFullRow (b, a)).val : ℤ)) ∧
        (∀ (b : Fin nB) (a : Fin nP), σ.mem (ar.POINT_PHASE + b.val * nP + a.val) = ((P.pointPhase (b, a)).val : ℤ)) ∧
        (∀ (b : Fin nB) (j : Fin nJ), σ.mem (ar.LEFT_MID + b.val * nJ + j.val) = ((P.leftMiddle b j).val : ℤ)) ∧
        (∀ (bin : Fin nBin) (mid : Fin nMid),
          σ.mem (ar.DECODE + bin.val * nMid + mid.val) = match P.decode bin mid with | some j => (j.val : ℤ) | none => -1) ∧
        (∀ r : Fin nR, σ.mem (ar.READ_BLK + r.val) = ((P.readBlock r).val : ℤ)) ∧
        (∀ (r : Fin nR) (a : Fin nP),
          σ.mem (ar.Q_READ + (r.val * nP + a.val)) = (r.val : ℤ) ∧
          σ.mem (ar.Q_POOL + (r.val * nP + a.val)) = (a.val : ℤ)) ∧
        (∀ r : Fin nR, σ.mem (ar.READ_TAB + r.val) = (r.val : ℤ)) ∧
        (∀ q : Fin (nR * nP), σ.mem (ar.Q_TAB + q.val) = (q.val : ℤ)) ∧
        (∀ idx (hk : idx < (srEnabledDonors inst).length),
          let bj := (srEnabledDonors inst)[idx]'hk
          σ.mem (ar.DONORS + 4 * idx) = (bj.1.val : ℤ) ∧ σ.mem (ar.DONORS + 4 * idx + 1) = (bj.2.val : ℤ) ∧
          σ.mem (ar.DONORS + 4 * idx + 2) = (P.donorVal bj.1 bj.2).1 ∧
          σ.mem (ar.DONORS + 4 * idx + 3) = (P.donorVal bj.1 bj.2).2) ∧
        (∀ (r : Fin nR) (j : Fin nJ) (ph : ZMod (qPh + 1)),
          σ.mem (ar.RIGHT_W + (r.val * nJ + j.val) * (qPh + 1) + ph.val) = rightW r j ph) ∧
        (∀ x, x < ar.POOL_CNT → σ.mem x = μ x) := by
  dsimp only; unfold srBuildThreeKeyTabsBody srBuildThreeKeyTabsSteps
  have h1 := ar.hin_lo; have h2 := ar.hin_p; have h3 := ar.hin_bin; have h4 := ar.hin_row
  have h5 := ar.hin_ph; have h6 := ar.hin_mid; have h7 := ar.hin_rb; have h8 := ar.hin_rw
  have o1 := ar.ho1; have o2 := ar.ho2; have o3 := ar.ho3; have o4 := ar.ho4; have o5 := ar.ho5
  have o6 := ar.ho6; have o7 := ar.ho7; have o8 := ar.ho8; have o9 := ar.ho9; have o10 := ar.ho10
  have o11 := ar.ho11; have o12 := ar.ho12; have o13 := ar.ho13; have o14 := ar.ho14
  -- 1. srBuildSlotBody
  have m1 : Meets lim Prog iSlot (dp + 1) [(nP : ℤ), nJ, ar.POOL, ar.POOL_CNT, ar.SLOT] μ (srBuildSlotSteps nP nJ)
      fun res μ1 => res = (nJ : ℤ) ∧ (∀ j : Fin nJ, μ1 (ar.SLOT + j.val) = ((srPoolSlot pool hcap j).val : ℤ)) ∧
        (∀ x, (x < ar.POOL_CNT ∨ ar.POOL_CNT + nP ≤ x) → (x < ar.SLOT ∨ ar.SLOT + nJ ≤ x) → μ1 x = μ x) :=
    Meets.of_body hSlot (srBuildSlot_ends pool hcap hPOOL (by omega) (by omega) (by omega) hsw (fun a => by omega))
  refine Ends.callThen m1 ?_ (by simp [Expr.Safe, Expr.val, frame]) hdp (by simp [Expr.cost]; omega)
  rintro _ μ1 ⟨_, hS1, hp1⟩
  -- 2. Copy POINT_BIN
  have m2 : Meets lim Prog iCopy (dp + 1) [((nB * nP : ℕ) : ℤ), ar.BIN_IN, ar.POINT_BIN] μ1 (srCopyArrSteps (nB * nP))
      fun res μ2 => res = ((nB * nP : ℕ) : ℤ) ∧ (∀ i < nB * nP, μ2 (ar.POINT_BIN + i) = μ1 (ar.BIN_IN + i)) ∧
        (∀ x, x < ar.POINT_BIN ∨ ar.POINT_BIN + nB * nP ≤ x → μ2 x = μ1 x) :=
    Meets.of_body hCopy (srCopyArr_ends (by omega) (by omega) hsw (fun a _ _ => by omega))
  refine Ends.callThen m2 ?_ (by simp [Expr.Safe, Expr.val, Op.eval, frame]; omega) hdp (by simp [Expr.cost]; omega)
  rintro _ μ2 ⟨_, hPB2, hp2⟩
  -- 3. Copy POINT_ROW
  have m3 : Meets lim Prog iCopy (dp + 1) [((nB * nP : ℕ) : ℤ), ar.ROW_IN, ar.POINT_ROW] μ2 (srCopyArrSteps (nB * nP))
      fun res μ3 => res = ((nB * nP : ℕ) : ℤ) ∧ (∀ i < nB * nP, μ3 (ar.POINT_ROW + i) = μ2 (ar.ROW_IN + i)) ∧
        (∀ x, x < ar.POINT_ROW ∨ ar.POINT_ROW + nB * nP ≤ x → μ3 x = μ2 x) :=
    Meets.of_body hCopy (srCopyArr_ends (by omega) (by omega) hsw (fun a _ _ => by omega))
  refine Ends.callThen m3 ?_ (by simp [Expr.Safe, Expr.val, Op.eval, frame]; omega) hdp (by simp [Expr.cost]; omega)
  rintro _ μ3 ⟨_, hPR3, hp3⟩
  -- 4. Copy POINT_PHASE
  have m4 : Meets lim Prog iCopy (dp + 1) [((nB * nP : ℕ) : ℤ), ar.PHASE_IN, ar.POINT_PHASE] μ3 (srCopyArrSteps (nB * nP))
      fun res μ4 => res = ((nB * nP : ℕ) : ℤ) ∧ (∀ i < nB * nP, μ4 (ar.POINT_PHASE + i) = μ3 (ar.PHASE_IN + i)) ∧
        (∀ x, x < ar.POINT_PHASE ∨ ar.POINT_PHASE + nB * nP ≤ x → μ4 x = μ3 x) :=
    Meets.of_body hCopy (srCopyArr_ends (by omega) (by omega) hsw (fun a _ _ => by omega))
  refine Ends.callThen m4 ?_ (by simp [Expr.Safe, Expr.val, Op.eval, frame]; omega) hdp (by simp [Expr.cost]; omega)
  rintro _ μ4 ⟨_, hPP4, hp4⟩
  -- 5. Copy LEFT_MID
  have m5 : Meets lim Prog iCopy (dp + 1) [((nB * nJ : ℕ) : ℤ), ar.MID_IN, ar.LEFT_MID] μ4 (srCopyArrSteps (nB * nJ))
      fun res μ5 => res = ((nB * nJ : ℕ) : ℤ) ∧ (∀ i < nB * nJ, μ5 (ar.LEFT_MID + i) = μ4 (ar.MID_IN + i)) ∧
        (∀ x, x < ar.LEFT_MID ∨ ar.LEFT_MID + nB * nJ ≤ x → μ5 x = μ4 x) :=
    Meets.of_body hCopy (srCopyArr_ends (by omega) (by omega) hsw (fun a _ _ => by omega))
  refine Ends.callThen m5 ?_ (by simp [Expr.Safe, Expr.val, Op.eval, frame]; omega) hdp (by simp [Expr.cost]; omega)
  rintro _ μ5 ⟨_, hLM5, hp5⟩
  -- 6. Copy READ_BLK
  have m6 : Meets lim Prog iCopy (dp + 1) [(nR : ℤ), ar.RBLK_IN, ar.READ_BLK] μ5 (srCopyArrSteps nR)
      fun res μ6 => res = (nR : ℤ) ∧ (∀ i < nR, μ6 (ar.READ_BLK + i) = μ5 (ar.RBLK_IN + i)) ∧
        (∀ x, x < ar.READ_BLK ∨ ar.READ_BLK + nR ≤ x → μ6 x = μ5 x) :=
    Meets.of_body hCopy (srCopyArr_ends (by omega) (by omega) hsw (fun a _ _ => by omega))
  refine Ends.callThen m6 ?_ (by simp [Expr.Safe, Expr.val, frame]) hdp (by simp [Expr.cost]; omega)
  rintro _ μ6 ⟨_, hRB6, hp6⟩
  -- 7. Copy RIGHT_W
  have m7 : Meets lim Prog iCopy (dp + 1) [((nR * nJ * (qPh + 1) : ℕ) : ℤ), ar.RW_IN, ar.RIGHT_W] μ6 (srCopyArrSteps (nR * nJ * (qPh + 1)))
      fun res μ7 => res = ((nR * nJ * (qPh + 1) : ℕ) : ℤ) ∧ (∀ i < nR * nJ * (qPh + 1), μ7 (ar.RIGHT_W + i) = μ6 (ar.RW_IN + i)) ∧
        (∀ x, x < ar.RIGHT_W ∨ ar.RIGHT_W + nR * nJ * (qPh + 1) ≤ x → μ7 x = μ6 x) :=
    Meets.of_body hCopy (srCopyArr_ends (by omega) (by omega) hsw (fun a _ _ => by omega))
  refine Ends.callThen m7 ?_
    (by have heq : (nR : ℤ) * (nJ : ℤ) * ((qPh : ℤ) + 1) = ((nR * nJ * (qPh + 1) : ℕ) : ℤ) := by push_cast; ring
        have habs : |(qPh : ℤ) + 1| = (qPh : ℤ) + 1 := abs_of_nonneg (by positivity)
        have hle1 : (nR : ℤ) * (nJ : ℤ) ≤ lim.word := by exact_mod_cast hnRJ_w
        have hle2 : ((nR * nJ * (qPh + 1) : ℕ) : ℤ) ≤ lim.word := by omega
        simp [Expr.Safe, Expr.val, Op.eval, frame, habs]
        rw [heq]; omega) hdp (by simp [Expr.cost]; omega)
  rintro _ μ7 ⟨_, hRW7, hp7⟩
  -- 8. Fill READ_TAB
  have m8 : Meets lim Prog iFillId (dp + 1) [(nR : ℤ), ar.READ_TAB] μ7 (srFillIdSteps nR)
      fun res μ8 => res = (nR : ℤ) ∧ (∀ i < nR, μ8 (ar.READ_TAB + i) = (i : ℤ)) ∧
        (∀ x, x < ar.READ_TAB ∨ ar.READ_TAB + nR ≤ x → μ8 x = μ7 x) :=
    Meets.of_body hFillId (srFillId_ends (by omega) hsw)
  refine Ends.callThen m8 ?_ (by simp [Expr.Safe, Expr.val, frame]) hdp (by simp [Expr.cost]; omega)
  rintro _ μ8 ⟨_, hRT8, hp8⟩
  -- 9. Fill Q_TAB
  have m9 : Meets lim Prog iFillId (dp + 1) [((nR * nP : ℕ) : ℤ), ar.Q_TAB] μ8 (srFillIdSteps (nR * nP))
      fun res μ9 => res = ((nR * nP : ℕ) : ℤ) ∧ (∀ i < nR * nP, μ9 (ar.Q_TAB + i) = (i : ℤ)) ∧
        (∀ x, x < ar.Q_TAB ∨ ar.Q_TAB + nR * nP ≤ x → μ9 x = μ8 x) :=
    Meets.of_body hFillId (srFillId_ends (by omega) hsw)
  refine Ends.callThen m9 ?_ (by simp [Expr.Safe, Expr.val, Op.eval, frame]; omega) hdp (by simp [Expr.cost]; omega)
  rintro _ μ9 ⟨_, hQT9, hp9⟩
  -- 10. Fill Q_READ & Q_POOL
  have m10 : Meets lim Prog iFillQ (dp + 1) [(nR : ℤ), nP, ar.Q_READ, ar.Q_POOL] μ9 (srFillQReadPoolSteps nR nP)
      fun res μ10 => res = ((nR * nP : ℕ) : ℤ) ∧ (∀ (r : Fin nR) (a : Fin nP), μ10 (ar.Q_READ + (r.val * nP + a.val)) = (r.val : ℤ) ∧
          μ10 (ar.Q_POOL + (r.val * nP + a.val)) = (a.val : ℤ)) ∧
        (∀ x, (x < ar.Q_READ ∨ ar.Q_READ + nR * nP ≤ x) → (x < ar.Q_POOL ∨ ar.Q_POOL + nR * nP ≤ x) → μ10 x = μ9 x) :=
    Meets.of_body hFillQ (srFillQReadPool_ends (by omega) (by omega) hnR_w hsw (fun a _ => by omega))
  refine Ends.callThen m10 ?_ (by simp [Expr.Safe, Expr.val, frame]) hdp (by simp [Expr.cost]; omega)
  rintro _ μ10 ⟨_, hQRP10, hp10⟩
  -- Preserve inputs `< ar.POOL_CNT` into `μ10`
  have hlt10 : ∀ x, x < ar.POOL_CNT → μ10 x = μ x := fun x hx => by
    rw [hp10 x (by omega) (by omega), hp9 x (by omega), hp8 x (by omega), hp7 x (by omega), hp6 x (by omega),
      hp5 x (by omega), hp4 x (by omega), hp3 x (by omega), hp2 x (by omega), hp1 x (by omega) (by omega)]
  have hPB10 : ∀ (b : Fin nB) (a : Fin nP), μ10 (ar.POINT_BIN + b.val * nP + a.val) = ((pointBin (b, a)).val : ℤ) := fun b a => by
    have hba : b.val * nP + a.val < nB * nP := by have := Nat.mul_le_mul_right nP b.isLt; rw [Nat.succ_mul] at this; have := a.isLt; omega
    rw [add_assoc, hp10 _ (by omega) (by omega), hp9 _ (by omega), hp8 _ (by omega), hp7 _ (by omega), hp6 _ (by omega),
      hp5 _ (by omega), hp4 _ (by omega), hp3 _ (by omega), hPB2 _ hba, hp1 _ (by omega) (by omega)]; exact hBIN b a
  have hLM10 : ∀ (b : Fin nB) (j : Fin nJ), μ10 (ar.LEFT_MID + b.val * nJ + j.val) = ((leftMid b j).val : ℤ) := fun b j => by
    have hbj : b.val * nJ + j.val < nB * nJ := by have := Nat.mul_le_mul_right nJ b.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega
    rw [add_assoc, hp10 _ (by omega) (by omega), hp9 _ (by omega), hp8 _ (by omega), hp7 _ (by omega), hp6 _ (by omega),
      hLM5 _ hbj, hp4 _ (by omega), hp3 _ (by omega), hp2 _ (by omega), hp1 _ (by omega) (by omega)]; exact hMID b j
  let csr10 : SrListCsr inst μ10 := {
    T_TAB := csr.T_TAB, E_OFF := csr.E_OFF, E_I := csr.E_I, E_D := csr.E_D, L_OFF := csr.L_OFF, L_VAL := csr.L_VAL
    eOff := csr.eOff, eI := csr.eI, eD := csr.eD, lOff := csr.lOff
    hT := fun i j => by
      have hij : i.val * nJ + j.val < numI * nJ := by have := Nat.mul_le_mul_right nJ i.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega
      rw [hlt10 _ (by omega)]; exact csr.hT i j
    heOff_zero := csr.heOff_zero, heOff_mono := csr.heOff_mono
    heOff_mem := fun v hv => by rw [hlt10 _ (by omega)]; exact csr.heOff_mem v hv
    he_mem := fun p hp => by rw [hlt10 _ (by omega), hlt10 _ (by omega)]; exact csr.he_mem p hp
    he_sound := csr.he_sound, he_nodup := csr.he_nodup, he_complete := csr.he_complete
    hlOff_zero := csr.hlOff_zero, hlOff_mono := csr.hlOff_mono
    hlOff_mem := fun idx hidx => by rw [hlt10 _ (by omega)]; exact csr.hlOff_mem idx hidx
    hl_len := csr.hl_len
    hl_sorted := fun v j p₁ p₂ h1 h2 h3 => by
      have hp_lt : ∀ p < csr.lOff (v.val * nJ + j.val + 1), p < csr.lOff (nB * nJ) := by
        intro p hp
        have hvj : v.val * nJ + j.val + 1 ≤ nB * nJ := by have := Nat.mul_le_mul_right nJ v.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega
        have hlOff_le : ∀ a b, a ≤ b → b ≤ nB * nJ → csr.lOff a ≤ csr.lOff b := by
          intro a b hab hb; induction b with
          | zero => rw [Nat.eq_zero_of_le_zero hab]
          | succ b ih => rcases Nat.eq_or_lt_of_le hab with rfl | hlt
                         · exact le_rfl
                         · exact le_trans (ih (by omega) (by omega)) (csr.hlOff_mono b (by omega))
        exact lt_of_lt_of_le hp (hlOff_le _ _ hvj le_rfl)
      rw [hlt10 _ (by have := hp_lt p₁ (lt_trans h2 h3); omega), hlt10 _ (by have := hp_lt p₂ h3; omega)]
      exact csr.hl_sorted v j p₁ p₂ h1 h2 h3
    hl_mem_iff := fun v j l => by
      rw [csr.hl_mem_iff v j l]; constructor <;> rintro ⟨p, h1, h2, h3⟩ <;> refine ⟨p, h1, h2, ?_⟩
      · have hvj : v.val * nJ + j.val + 1 ≤ nB * nJ := by have := Nat.mul_le_mul_right nJ v.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega
        have hlOff_le : ∀ a b, a ≤ b → b ≤ nB * nJ → csr.lOff a ≤ csr.lOff b := by
          intro a b hab hb; induction b with
          | zero => rw [Nat.eq_zero_of_le_zero hab]
          | succ b ih => rcases Nat.eq_or_lt_of_le hab with rfl | hlt
                         · exact le_rfl
                         · exact le_trans (ih (by omega) (by omega)) (csr.hlOff_mono b (by omega))
        have hp_lt : p < csr.lOff (nB * nJ) := lt_of_lt_of_le h2 (hlOff_le _ _ hvj le_rfl)
        rw [hlt10 _ (by omega)]; exact h3
      · have hvj : v.val * nJ + j.val + 1 ≤ nB * nJ := by have := Nat.mul_le_mul_right nJ v.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega
        have hlOff_le : ∀ a b, a ≤ b → b ≤ nB * nJ → csr.lOff a ≤ csr.lOff b := by
          intro a b hab hb; induction b with
          | zero => rw [Nat.eq_zero_of_le_zero hab]
          | succ b ih => rcases Nat.eq_or_lt_of_le hab with rfl | hlt
                         · exact le_rfl
                         · exact le_trans (ih (by omega) (by omega)) (csr.hlOff_mono b (by omega))
        have hp_lt : p < csr.lOff (nB * nJ) := lt_of_lt_of_le h2 (hlOff_le _ _ hvj le_rfl)
        rwa [hlt10 _ (by omega)] at h3 }
  -- 11. Build DONORS & DECODE
  have m11 : Meets lim Prog iDonDec (dp + 1)
      [(nB : ℤ), nJ, nP, nBin, nMid, ar.L_OFF, ar.POOL, ar.POINT_BIN, ar.LEFT_MID, ar.DONORS, ar.DECODE] μ10
      (srBuildDonorsDecodeSteps nBin nMid nB nJ) fun res μ11 =>
        res = ((srEnabledDonors inst).length : ℤ) ∧
        (∀ idx (hk : idx < (srEnabledDonors inst).length),
          let bj := (srEnabledDonors inst)[idx]'hk
          μ11 (ar.DONORS + 4 * idx) = (bj.1.val : ℤ) ∧ μ11 (ar.DONORS + 4 * idx + 1) = (bj.2.val : ℤ) ∧
          μ11 (ar.DONORS + 4 * idx + 2) = 1 ∧ μ11 (ar.DONORS + 4 * idx + 3) = (bj.2.val : ℤ)) ∧
        (∀ (bin : Fin nBin) (mid : Fin nMid),
          μ11 (ar.DECODE + bin.val * nMid + mid.val) =
            match srDecodeFn inst pool pointBin leftMid bin mid with | some j => (j.val : ℤ) | none => -1) ∧
        (∀ x, (x < ar.DONORS ∨ ar.DONORS + 4 * (nB * nJ) ≤ x) →
              (x < ar.DECODE ∨ ar.DECODE + nBin * nMid ≤ x) → μ11 x = μ10 x) :=
    Meets.of_body hDonDec (srBuildDonorsDecode_ends csr10 hLOFF
      (fun p hp => by dsimp only [csr10] at hp ⊢; rw [hlt10 _ (by omega)]; exact hL_val p hp)
      pool pointBin pointRow leftMid hsound
      (fun j => by have := j.isLt; rw [hlt10 _ (by omega)]; exact hPOOL j)
      hPB10 hLM10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hnB_w hsw hw4 (fun a => by omega))
  refine Ends.callLast m11 ?_ (by simp [Expr.Safe, Expr.val, frame]) hdp (by simp [Expr.cost]; omega)
  rintro res μ11 ⟨hres, hDON11, hDEC11, hp11⟩
  dsimp only
  refine ⟨by simpa using hres,
    fun j => by have := j.isLt; rw [hp11 _ (by omega) (by omega), hp10 _ (by omega) (by omega), hp9 _ (by omega), hp8 _ (by omega), hp7 _ (by omega), hp6 _ (by omega), hp5 _ (by omega), hp4 _ (by omega), hp3 _ (by omega), hp2 _ (by omega)]; exact hS1 j,
    fun b a => by have hba : b.val * nP + a.val < nB * nP := by have := Nat.mul_le_mul_right nP b.isLt; rw [Nat.succ_mul] at this; have := a.isLt; omega
                  rw [hp11 _ (by omega) (by omega)]; exact hPB10 b a,
    fun b a => by have hba : b.val * nP + a.val < nB * nP := by have := Nat.mul_le_mul_right nP b.isLt; rw [Nat.succ_mul] at this; have := a.isLt; omega
                  rw [add_assoc, hp11 _ (by omega) (by omega), hp10 _ (by omega) (by omega), hp9 _ (by omega), hp8 _ (by omega), hp7 _ (by omega), hp6 _ (by omega), hp5 _ (by omega), hp4 _ (by omega), hPR3 _ hba, hp2 _ (by omega), hp1 _ (by omega) (by omega)]; exact hROW b a,
    fun b a => by have hba : b.val * nP + a.val < nB * nP := by have := Nat.mul_le_mul_right nP b.isLt; rw [Nat.succ_mul] at this; have := a.isLt; omega
                  rw [add_assoc, hp11 _ (by omega) (by omega), hp10 _ (by omega) (by omega), hp9 _ (by omega), hp8 _ (by omega), hp7 _ (by omega), hp6 _ (by omega), hp5 _ (by omega), hPP4 _ hba, hp3 _ (by omega), hp2 _ (by omega), hp1 _ (by omega) (by omega)]; exact hPH b a,
    fun b j => by have hbj : b.val * nJ + j.val < nB * nJ := by have := Nat.mul_le_mul_right nJ b.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega
                  rw [hp11 _ (by omega) (by omega)]; exact hLM10 b j,
    hDEC11,
    fun r => by have := r.isLt; rw [hp11 _ (by omega) (by omega), hp10 _ (by omega) (by omega), hp9 _ (by omega), hp8 _ (by omega), hp7 _ (by omega), hRB6 _ r.isLt, hp5 _ (by omega), hp4 _ (by omega), hp3 _ (by omega), hp2 _ (by omega), hp1 _ (by omega) (by omega)]; exact hRB r,
    fun r a => by have hra : r.val * nP + a.val < nR * nP := by have := Nat.mul_le_mul_right nP r.isLt; rw [Nat.succ_mul] at this; have := a.isLt; omega
                  rw [hp11 _ (by omega) (by omega), hp11 _ (by omega) (by omega)]; exact hQRP10 r a,
    fun r => by have := r.isLt; rw [hp11 _ (by omega) (by omega), hp10 _ (by omega) (by omega), hp9 _ (by omega), hRT8 _ r.isLt],
    fun q => by have := q.isLt; rw [hp11 _ (by omega) (by omega), hp10 _ (by omega) (by omega), hQT9 _ q.isLt],
    hDON11,
    fun r j ph => by
      have hrj : r.val * nJ + j.val < nR * nJ := by have := Nat.mul_le_mul_right nJ r.isLt; rw [Nat.succ_mul] at this; have := j.isLt; omega
      have hrjp : (r.val * nJ + j.val) * (qPh + 1) + ph.val < nR * nJ * (qPh + 1) := by have := Nat.mul_le_mul_right (qPh + 1) hrj; rw [Nat.succ_mul] at this; have := ZMod.val_lt ph; omega
      rw [add_assoc, hp11 _ (by omega) (by omega), hp10 _ (by omega) (by omega), hp9 _ (by omega), hp8 _ (by omega), hRW7 _ hrjp, hp6 _ (by omega), hp5 _ (by omega), hp4 _ (by omega), hp3 _ (by omega), hp2 _ (by omega), hp1 _ (by omega) (by omega)]; exact hRW r j ph,
    fun x hx => by rw [hp11 x (by omega) (by omega), hlt10 x hx]⟩


/-! ## 3. Menu-Shape Bridge (`srMenuIncInst` + `srThreeKey_matches_contactMenu`) -/

local instance {Block Pool Slot J Bin FullRow Mid Read Phase M : Type*}
    [AddCommGroup M] [AddCommGroup Phase]
    (P : ThreeKeyProducer Block Pool Slot J Bin FullRow Mid Read Phase M)
    (b : Block) (j : J) : Decidable (P.enabled b j) := P.decEnabled (b, j)

/-- Left-array `X` entry accumulated over enabled donors `(b, j)` landing at `(bin, mid)` with
outer row digit `ac = pointFullRow / nCU`. -/
def srMenuLeftEntry {nB nP nS nJ nBin nRow nMid nR qPh : ℕ}
    (P : ThreeKeyProducer (Fin nB) (Fin nP) (Fin nS) (Fin nJ) (Fin nBin) (Fin nRow) (Fin nMid)
      (Fin nR) (ZMod (qPh + 1)) (ℤ × ℤ))
    (nCU ac : ℕ) (bin : Fin nBin) (mid : Fin nMid) : ℤ × ℤ :=
  ∑ bj ∈ Finset.univ.filter (fun bj : Fin nB × Fin nJ =>
      P.enabled bj.1 bj.2 ∧ P.pointBin (bj.1, P.pool bj.2) = bin ∧
      (P.pointFullRow (bj.1, P.pool bj.2)).val / nCU = ac ∧ P.leftMiddle bj.1 bj.2 = mid),
    P.donorVal bj.1 bj.2

/-- Exact `IncProdInst` packing a `ThreeKeyProducer` `P` into the exact menu shape
`d = incMixDims s.1 s.2`, `us = incMixUs s.1 s.2`, tensor power `t`, `L = 2`, covering both
sparse contact calls (`s ∈ srAllContactMenu Ms`) and dense matrix-multiply calls
(`s = ([.dense l w c 1], M)`). -/
def srMenuIncInst {nB nP nS nJ nBin nRow nMid nR qPh nQueries : ℕ}
    (s : List IncFactor × ℕ) (t : ℕ) (Φ_block : List ℤ)
    (P : ThreeKeyProducer (Fin nB) (Fin nP) (Fin nS) (Fin nJ) (Fin nBin) (Fin nRow) (Fin nMid)
      (Fin nR) (ZMod (qPh + 1)) (ℤ × ℤ))
    (rightW : Fin nR → Fin nJ → ZMod (qPh + 1) → ℤ)
    (qRead : Fin nQueries → Fin nR) (qPool : Fin nQueries → Fin nP)
    (Bd PHI X_OUT Y_OUT Z_OUT : ℕ) : IncProdInst :=
  let d := incMixDims s.1 s.2
  let nAB := d.AB ^ t; let nAC := d.AC ^ t; let nACU := d.ACU ^ t
  let nABU := d.ABU ^ t; let nCU := d.CU ^ t; let nBC := d.BC ^ t
  { d := d, us := incMixUs s.1 s.2, t := t, L := 2, Bd := Bd
    f := PHI, a := X_OUT, b := Y_OUT, c := Z_OUT, Φ := Φ_block
    X := (List.range (nAB * nAC * nACU * nABU * 2)).map fun k =>
      let e := k % 2; let r := k / 2
      let abu := r % nABU; let r1 := r / nABU
      let acu := r1 % nACU; let r2 := r1 / nACU
      let ac := r2 % nAC; let ab := r2 / nAC
      let mid := ab * nABU + abu
      if h : acu < nBin ∧ mid < nMid then
        let val := srMenuLeftEntry P nCU ac ⟨acu, h.1⟩ ⟨mid, h.2⟩
        if e = 0 then val.1 else val.2
      else 0
    Y := (List.range (nBC * nAB * nABU * 2)).map fun k =>
      let e := k % 2; let r := k / 2
      let abu := r % nABU; let r1 := r / nABU
      let ab := r1 % nAB; let bc := r1 / nAB
      let mid := ab * nABU + abu
      if h : bc < nQueries ∧ mid < nMid ∧ e = 0 then
        let qF : Fin nQueries := ⟨bc, h.1⟩
        let rd := qRead qF; let a := qPool qF; let pR := (P.readBlock rd, a)
        match P.decode (P.pointBin pR) ⟨mid, h.2.1⟩ with
        | some j => rightW rd j (P.pointPhase pR)
        | none => 0
      else 0 }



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
# Shared-Rows Menu-Shape `IncProdInst` Sub-Packers (`ModSrMenuIncSub`)

1. **`srDivModTabBody` / `srDivModTab_ends`**:
   Division-free `O(n)` builder of `QUOT[i] = i / d`, `REM[i] = i % d` for `i < n` (`d > 0`).
2. **`srPackMenuXBody` / `srPackMenuX_ends`**:
   Zeroes `X_OUT[0 .. nAB * nAC * nACU * nABU * 2)` and scatters `nDonors` enabled donor
   records `[b, j, dCnt, dSum]` using `ROW_QUOT`, `MID_QUOT`, `MID_REM` into `X_OUT` in
   `O(|X| + |donors|)` steps, matching `(srMenuIncInst ...).X`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

local instance {Block Pool Slot J Bin FullRow Mid Read Phase M : Type*}
    [AddCommGroup M] [AddCommGroup Phase]
    (P : ThreeKeyProducer Block Pool Slot J Bin FullRow Mid Read Phase M)
    (b : Block) (j : J) : Decidable (P.enabled b j) := P.decEnabled (b, j)

/-! ## 1. Division-Free Quotient & Remainder Table Builder (`srDivModTabBody`) -/

/-- Builds `QUOT[i] = i / d` and `REM[i] = i % d` for `i < n` (`d > 0`) without division.
Args (`0..3`): `0: n`, `1: d`, `2: QUOT`, `3: REM`. Temps: `4: i`, `5: q`, `6: r`. -/
def srDivModTabBody : Stmt :=
  .set 4 (k 0) ;;
  .set 5 (k 0) ;;
  .set 6 (k 0) ;;
  .while (v 4 <' v 0)
    (.store (v 2 +' v 4) (v 5) ;;
     .store (v 3 +' v 4) (v 6) ;;
     .set 6 (v 6 +' k 1) ;;
     .ite (v 6 =' v 1)
       (.set 6 (k 0) ;; .set 5 (v 5 +' k 1))
       .skip ;;
     .set 4 (v 4 +' k 1)) ;;
  .set 0 (v 0)

def srDivModTabSteps (n : ℕ) : ℕ := 50 * n + 40

set_option maxHeartbeats 1200000 in
/-- Exact Light-RAM specification of `srDivModTabBody` in `O(n)` steps. -/
theorem srDivModTab_ends {lim : Limits} {Prog : Program} {dp n d QUOT REM : ℕ} {μ : ℕ → ℤ}
    (hd : 0 < d) (hsw : (lim.space : ℤ) ≤ lim.word) (hd_w : (d : ℤ) ≤ lim.word)
    (hQ_sp : QUOT + n ≤ lim.space) (hR_sp : REM + n ≤ lim.space)
    (hdisj : QUOT + n ≤ REM ∨ REM + n ≤ QUOT) :
    Ends lim Prog dp srDivModTabBody ⟨frame [(n : ℤ), d, QUOT, REM], μ⟩ (srDivModTabSteps n) fun σ =>
      σ.loc 0 = (n : ℤ) ∧
      (∀ i < n, σ.mem (QUOT + i) = ((i / d : ℕ) : ℤ) ∧ σ.mem (REM + i) = ((i % d : ℕ) : ℤ)) ∧
      (∀ a, (a < QUOT ∨ QUOT + n ≤ a) → (a < REM ∨ REM + n ≤ a) → σ.mem a = μ a) := by
  unfold srDivModTabBody srDivModTabSteps
  let initL : List ℤ := [(n : ℤ), d, QUOT, REM]
  refine sr_setToThen (0 : ℤ) ?_ (by simp [Expr.Safe, Expr.val]; omega) (by simp only [Expr.cost]; omega)
  refine sr_setToThen (0 : ℤ) ?_ (by simp [Expr.Safe, Expr.val]; omega) (by simp only [Expr.cost]; omega)
  refine sr_setToThen (0 : ℤ) ?_ (by simp [Expr.Safe, Expr.val]; omega) (by simp only [Expr.cost]; omega)
  let I (i : ℕ) (σ : State) : Prop :=
    i ≤ n ∧ (∀ reg < 4, σ.loc reg = frame initL reg) ∧
    σ.loc 4 = (i : ℤ) ∧ σ.loc 5 = ((i / d : ℕ) : ℤ) ∧ σ.loc 6 = ((i % d : ℕ) : ℤ) ∧
    (∀ j < i, σ.mem (QUOT + j) = ((j / d : ℕ) : ℤ) ∧ σ.mem (REM + j) = ((j % d : ℕ) : ℤ)) ∧
    (∀ a, (a < QUOT ∨ QUOT + i ≤ a) → (a < REM ∨ REM + i ≤ a) → σ.mem a = μ a)
  refine Ends.pieceThen (T₁ := n * (3 + 1 + 42) + (3 + 1)) (R := I n)
    (Ends.whileConst I n 42 ?s ?r ?d (by simp [Cond.cost, Expr.cost])) ?_
    (by simp only [Expr.cost]; omega)
  case s =>
    exact ⟨Nat.zero_le _, fun r hr => by
        simp [initL, Function.update_of_ne (by omega : r ≠ 6),
          Function.update_of_ne (by omega : r ≠ 5), Function.update_of_ne (by omega : r ≠ 4)],
      by simp, by simp [Nat.zero_div], by simp [Nat.zero_mod],
      fun _ h => by omega, fun _ _ _ => rfl⟩
  case r =>
    intro i ⟨loci, μi⟩ hi ⟨_, hloc, h4, h5, h6, hdone, hpres⟩
    dsimp only at hloc h4 h5 h6 hdone hpres
    have h0i : loci 0 = (n : ℤ) := by simpa [initL, frame] using hloc 0 (by omega)
    have h1i : loci 1 = (d : ℤ) := by simpa [initL, frame] using hloc 1 (by omega)
    have h2i : loci 2 = (QUOT : ℤ) := by simpa [initL, frame] using hloc 2 (by omega)
    have h3i : loci 3 = (REM : ℤ) := by simpa [initL, frame] using hloc 3 (by omega)
    have hq_le : i / d ≤ i := Nat.div_le_self i d
    have hr_lt : i % d < d := Nat.mod_lt i hd
    refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h4, h0i]; omega, ?_⟩
    refine sr_storeToThen (QUOT + i) ((i / d : ℕ) : ℤ) ?_
      (by simp [Expr.Safe, Expr.val, Op.eval, h2i, h4, h5, abs_le]; omega) (by simp only [Expr.cost]; omega)
    refine sr_storeToThen (REM + i) ((i % d : ℕ) : ℤ) ?_
      (by simp [Expr.Safe, Expr.val, Op.eval, h3i, h4, h6, abs_le]; omega) (by simp only [Expr.cost]; omega)
    set μ2 := Function.update (Function.update μi (QUOT + i) ((i / d : ℕ) : ℤ)) (REM + i) ((i % d : ℕ) : ℤ)
    refine sr_setToThen ((i % d + 1 : ℕ) : ℤ) ?_
      ⟨by simp [Expr.Safe, Expr.val, Op.eval, h6, abs_le]; omega,
       by simp [Expr.val, Op.eval, h6]⟩ (by simp only [Expr.cost]; omega)
    set l1 := Function.update loci 6 ((i % d + 1 : ℕ) : ℤ)
    have hdiv_succ : (i + 1) / d = if i % d + 1 = d then i / d + 1 else i / d := by
      have hdecomp : i + 1 = d * (i / d) + (i % d + 1) := by have := Nat.div_add_mod i d; omega
      split_ifs with heq
      · have h1 : i + 1 = d * (i / d + 1) := by rw [Nat.mul_succ]; omega
        rw [h1, Nat.mul_div_right _ hd]
      · have hlt : i % d + 1 < d := by omega
        have h1 : (d * (i / d) + (i % d + 1)) / d = i / d + (i % d + 1) / d := Nat.mul_add_div hd _ _
        rw [hdecomp, h1, Nat.div_eq_of_lt hlt, add_zero]
    have hmod_succ : (i + 1) % d = if i % d + 1 = d then 0 else i % d + 1 := by
      have hdecomp : i + 1 = d * (i / d) + (i % d + 1) := by have := Nat.div_add_mod i d; omega
      split_ifs with heq
      · have h1 : i + 1 = d * (i / d + 1) := by rw [Nat.mul_succ]; omega
        rw [h1, Nat.mul_mod_right]
      · rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    refine Ends.pieceThen (T₁ := 16) (R := fun σ =>
      σ.mem = μ2 ∧ (∀ reg < 5, σ.loc reg = loci reg) ∧
      σ.loc 5 = (((i + 1) / d : ℕ) : ℤ) ∧ σ.loc 6 = (((i + 1) % d : ℕ) : ℤ)) ?_ ?_
      (by simp only [Expr.cost]; omega)
    · refine Ends.iteLast (fun heq => ?_) (fun hne => ?_)
        (by simp [Cond.Safe, Expr.Safe]) (by simp only [Cond.cost, Expr.cost]; omega)
      · have heq' : i % d + 1 = d := by
          simp [l1, Cond.Holds, Expr.val, h1i] at heq; omega
        refine sr_setToThen (0 : ℤ) ?_ (by simp [Expr.Safe, Expr.val]; omega) (by simp only [Cond.cost, Expr.cost]; omega)
        have hq_nn : (0 : ℤ) ≤ ((i / d : ℕ) : ℤ) := Int.natCast_nonneg _
        have hq_le_z : ((i / d : ℕ) : ℤ) ≤ (i : ℤ) := by exact_mod_cast hq_le
        refine Ends.setLast ?_
          (by simp only [l1, Expr.Safe, Expr.val, Op.eval, Function.update_apply,
                show (5 : ℕ) ≠ 6 by decide, ↓reduceIte, h5, abs_le, true_and]; omega)
          (by simp only [Cond.cost, Expr.cost]; omega)
        refine ⟨rfl, fun r hr => by
            dsimp only
            simp [l1, Function.update_of_ne (by omega : r ≠ 5), Function.update_of_ne (by omega : r ≠ 6)],
          by simp [l1, Expr.val, Op.eval, h5, hdiv_succ, heq'],
          by simp [hmod_succ, heq']⟩
      · have hne' : i % d + 1 ≠ d := fun h => hne (by simp [l1, Cond.Holds, Expr.val, h1i, h])
        exact Ends.skip ⟨rfl, fun r hr => by simp [l1, Function.update_of_ne (by omega : r ≠ 6)],
          by simp [l1, h5, hdiv_succ, hne'], by simp [l1, hmod_succ, hne']⟩
    rintro ⟨l2, μ2'⟩ ⟨hμ2', hl2, hl2_5, hl2_6⟩; dsimp only at hμ2' hl2 hl2_5 hl2_6; subst μ2'
    have h4_2 : l2 4 = (i : ℤ) := (hl2 4 (by omega)).trans h4
    refine Ends.setLast ?_
      (by simp [Expr.Safe, Expr.val, Op.eval, h4_2, abs_le]; omega) (by simp only [Expr.cost]; omega)
    refine ⟨by omega,
      fun r hr => by dsimp only; rw [Function.update_of_ne (by omega : r ≠ 4), hl2 r (by omega), hloc r hr],
      by simp [Expr.val, Op.eval, h4_2],
      by dsimp only; rw [Function.update_of_ne (by omega : (5 : ℕ) ≠ 4)]; exact hl2_5,
      by dsimp only; rw [Function.update_of_ne (by omega : (6 : ℕ) ≠ 4)]; exact hl2_6,
      fun j hj => by
        dsimp only [μ2]
        by_cases hji : j = i
        · subst hji
          exact ⟨by rw [Function.update_of_ne (by omega), Function.update_self],
                 by rw [Function.update_self]⟩
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hdone j (by omega),
      fun a ha1 ha2 => by
        dsimp only [μ2]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hpres a (by omega) (by omega)⟩
  case d =>
    intro ⟨locf, μf⟩ hI
    have ⟨_, hloc, h4, _, _, _, _⟩ := hI; dsimp only at hloc h4
    have h0f : locf 0 = (n : ℤ) := by simpa [initL, frame] using hloc 0 (by omega)
    exact ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, Expr.val, h4, h0f], hI⟩
  rintro ⟨locf, μf⟩ ⟨_, hlocf, _, _, _, hdonef, hpresf⟩
  dsimp only at hlocf hdonef hpresf
  have h0f : locf 0 = (n : ℤ) := by simpa [initL, frame] using hlocf 0 (by omega)
  refine Ends.setLast ?_ (by simp [Expr.Safe]) (by simp only [Expr.cost]; omega)
  exact ⟨by simp [Expr.val, h0f], hdonef, hpresf⟩

/-! ## 2. Menu-Shape Left-Array `X` Packer (`srPackMenuXBody`) -/

/-- **Menu-Shape Left-Array `X` Packer (`srPackMenuXBody`)**:
zeroes `X_OUT[0 .. nAB * nAC * nACU * nABU * 2)` and accumulates `nDonors` enabled donor
records `[b, j, dCnt, dSum]` using `ROW_QUOT`, `MID_QUOT`, `MID_REM` into `X_OUT` in
`O(|X| + |donors|)` steps.
Args (`0..15`): `0: nAB`, `1: nAC`, `2: nACU`, `3: nABU`, `4: nP`, `5: nJ`, `6: nDonors`,
`7: POOL`, `8: POINT_BIN`, `9: POINT_ROW`, `10: LEFT_MID`, `11: DONORS`,
`12: ROW_QUOT`, `13: MID_QUOT`, `14: MID_REM`, `15: X_OUT`. -/
def srPackMenuXBody : Stmt :=
  .set 16 (v 0 *' v 1 *' v 2 *' v 3 *' k 2) ;;
  .set 17 (k 0) ;;
  .while (v 17 <' v 16)
    (.store (v 15 +' v 17) (k 0) ;;
     .set 17 (v 17 +' k 1)) ;;
  .set 17 (k 0) ;;
  .while (v 17 <' v 6)
    (.set 18 (v 11 +' k 4 *' v 17) ;;
     .set 19 (M (v 18)) ;;
     .set 20 (M (v 18 +' k 1)) ;;
     .set 21 (M (v 18 +' k 2)) ;;
     .set 22 (M (v 18 +' k 3)) ;;
     .set 23 (M (v 7 +' v 20)) ;;
     .set 24 (v 19 *' v 4 +' v 23) ;;
     .set 25 (M (v 8 +' v 24)) ;;
     .set 26 (M (v 9 +' v 24)) ;;
     .set 27 (M (v 10 +' v 19 *' v 5 +' v 20)) ;;
     .set 28 (M (v 12 +' v 26)) ;;
     .set 29 (M (v 13 +' v 27)) ;;
     .set 30 (M (v 14 +' v 27)) ;;
     .set 31 (v 15 +' ((((v 29 *' v 1 +' v 28) *' v 2 +' v 25) *' v 3 +' v 30) *' k 2)) ;;
     .store (v 31) (M (v 31) +' v 21) ;;
     .store (v 31 +' k 1) (M (v 31 +' k 1) +' v 22) ;;
     .set 17 (v 17 +' k 1)) ;;
  .set 0 (v 16)

def srPackMenuXSteps (nAB nAC nACU nABU nDonors : ℕ) : ℕ :=
  30 * (nAB * nAC * nACU * nABU * 2) + 220 * nDonors + 80

/-- Prefix sum of enabled donors landing at menu-shape left coordinate `(ac, acu, ab, abu)`. -/
def srMenuDonorPref {nB nP nS nJ nBin nRow nMid nR qPh : ℕ}
    (P : ThreeKeyProducer (Fin nB) (Fin nP) (Fin nS) (Fin nJ) (Fin nBin) (Fin nRow) (Fin nMid)
      (Fin nR) (ZMod (qPh + 1)) (ℤ × ℤ))
    (nCU nABU : ℕ) (donors : List (Fin nB × Fin nJ)) (k : ℕ) (ac acu ab abu : ℕ) : ℤ × ℤ :=
  ((donors.take k).filter fun bj =>
    (P.pointBin (bj.1, P.pool bj.2)).val = acu ∧
    (P.pointFullRow (bj.1, P.pool bj.2)).val / nCU = ac ∧
    (P.leftMiddle bj.1 bj.2).val / nABU = ab ∧
    (P.leftMiddle bj.1 bj.2).val % nABU = abu).foldl
      (fun acc bj => acc + P.donorVal bj.1 bj.2) 0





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
# Shared-Rows Cyclic-Monomial `IncProdInst` Pure-Math Engine (`ModSrCyclicThreeKeyMath`)

1. `srInstSolSet`: exact solution set of `inst : SrListInst nB numI nJ w` per read `r`.
2. `srCyclicLeftEntry`, `srCyclicMenuIncInst`: `IncProdInst` at `L = 2 * 2^w` with
   - `X` storing `(count, sum)` interleaved at degrees `(2 * e₁, 2 * e₁ + 1)` for `e₁ = (-l + ξ_D).val`,
   - `Y` storing monomial `1` at degree `2 * T[i, j].val` for `bc = i < numI` and `decodeMid mid = some j`.
3. `srCyclicRawAnswer`, `srCyclicForeignTupleSum`, `srCyclicRawAnswer_eq_runSum`,
   `srCyclicRawAnswer_eq_own_add_foreign`: proves that summing the two lifts `target = (d + ξ_P).val`
   and (when `target + 1 < 2^w`) `target + 2^w` reproduces
   `((bucketCount (srInstSolSet ...) p r a : ℤ), (bucketSum (srInstSolSet ...) p r a : ℤ)) + ∑ τ, srCyclicForeignTupleSum ... τ r a`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-- Exact solution set of `inst : SrListInst nB numI nJ w` for read `r = (readBlock r, readI r, readD r)`:
all `j.val` such that `∃ l ∈ inst.L (readBlock r) j, readD r + l = inst.T (readI r) j`. -/
def srInstSolSet {nB numI nJ w nR : ℕ}
    (inst : SrListInst nB numI nJ w)
    (readBlock : Fin nR → Fin nB) (readI : Fin nR → Fin numI) (readD : Fin nR → ZMod (2 ^ w))
    (r : Fin nR) : Finset ℕ :=
  (Finset.univ.filter fun j : Fin nJ =>
    inst.T (readI r) j - readD r ∈ inst.L (readBlock r) j).image Fin.val

/-- `eyMask`-filtered exact solution set of `inst : SrListInst nB numI nJ w` for read `r`:
all `j.val` such that `eyMask (readI r) j = true` and `inst.T (readI r) j - readD r ∈ inst.L (readBlock r) j`. -/
def srInstSolSetMasked {nB numI nJ w nR : ℕ}
    (inst : SrListInst nB numI nJ w)
    (eyMask : Fin numI → Fin nJ → Bool)
    (readBlock : Fin nR → Fin nB) (readI : Fin nR → Fin numI) (readD : Fin nR → ZMod (2 ^ w))
    (r : Fin nR) : Finset ℕ :=
  (Finset.univ.filter fun j : Fin nJ =>
    eyMask (readI r) j = true ∧
    inst.T (readI r) j - readD r ∈ inst.L (readBlock r) j).image Fin.val

lemma srInstSolSetMasked_true {nB numI nJ w nR : ℕ}
    (inst : SrListInst nB numI nJ w)
    (readBlock : Fin nR → Fin nB) (readI : Fin nR → Fin numI) (readD : Fin nR → ZMod (2 ^ w)) :
    srInstSolSetMasked inst (fun _ _ => true) readBlock readI readD =
      srInstSolSet inst readBlock readI readD := by
  ext r u; simp [srInstSolSetMasked, srInstSolSet]

/-- Division-free addition in `ZMod (2 ^ w)` on `.val ∈ [0, 2 ^ w)`. -/
lemma srZModAddVal {w : ℕ} (a b : ZMod (2 ^ w)) :
    (a + b).val = if a.val + b.val < 2 ^ w then a.val + b.val else a.val + b.val - 2 ^ w := by
  have ha : a.val < 2 ^ w := ZMod.val_lt a
  have hb : b.val < 2 ^ w := ZMod.val_lt b
  rw [ZMod.val_add]
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have hlt2 : a.val + b.val - 2 ^ w < 2 ^ w := by omega
    have h1 : (a.val + b.val) % 2 ^ w = (a.val + b.val - 2 ^ w) % 2 ^ w := by
      have hdecomp : a.val + b.val = (a.val + b.val - 2 ^ w) + 2 ^ w := by omega
      conv_lhs => rw [hdecomp, Nat.add_mod_right]
    rw [h1, Nat.mod_eq_of_lt hlt2]

/-- Exact two-lift characterization of cyclic addition in `ZMod (2 ^ w)`:
`a + b = t ↔ a.val + b.val = t.val ∨ (t.val + 1 < 2 ^ w ∧ a.val + b.val = t.val + 2 ^ w)`. -/
lemma zmod_add_val_eq_lift {w : ℕ} (a b t : ZMod (2 ^ w)) :
    a + b = t ↔
      a.val + b.val = t.val ∨ (t.val + 1 < 2 ^ w ∧ a.val + b.val = t.val + 2 ^ w) := by
  have hQ : 0 < 2 ^ w := Nat.two_pow_pos w
  have ha : a.val < 2 ^ w := ZMod.val_lt a
  have hb : b.val < 2 ^ w := ZMod.val_lt b
  have ht : t.val < 2 ^ w := ZMod.val_lt t
  rw [← (ZMod.val_injective (2 ^ w)).eq_iff, srZModAddVal]
  split_ifs with hlt <;> omega

/-- Left-array cyclic entry accumulated over enabled donors `(b, j)` landing at `(bin, ac, mid)`
and donor residues `l ∈ L(b, j)` with `(-l + ξ_D).val = e₁`. -/
def srCyclicLeftEntry {nB numI nJ w nP nBin nRow nMid : ℕ}
    (inst : SrListInst nB numI nJ w)
    (pool : Fin nJ → Fin nP)
    (pointBin : Fin nB × Fin nP → Fin nBin)
    (pointFullRow : Fin nB × Fin nP → Fin nRow)
    (pointPhase : Fin nB × Fin nP → ZMod (2 ^ w))
    (leftMiddle : Fin nB → Fin nJ → Fin nMid)
    (nCU ac : ℕ) (bin : Fin nBin) (mid : Fin nMid) (e₁ : ℕ) : ℤ × ℤ :=
  ∑ bj ∈ Finset.univ.filter (fun bj : Fin nB × Fin nJ =>
      (inst.L bj.1 bj.2).Nonempty ∧
      pointBin (bj.1, pool bj.2) = bin ∧
      (pointFullRow (bj.1, pool bj.2)).val / nCU = ac ∧
      leftMiddle bj.1 bj.2 = mid),
    ∑ _l ∈ (inst.L bj.1 bj.2).filter (fun l => (-l + pointPhase (bj.1, pool bj.2)).val = e₁),
      ((1 : ℤ), (bj.2.val : ℤ))

lemma srCyclicLeftEntry_nonneg {nB numI nJ w nP nBin nRow nMid : ℕ}
    (inst : SrListInst nB numI nJ w) (pool : Fin nJ → Fin nP)
    (pointBin : Fin nB × Fin nP → Fin nBin) (pointFullRow : Fin nB × Fin nP → Fin nRow)
    (pointPhase : Fin nB × Fin nP → ZMod (2 ^ w)) (leftMiddle : Fin nB → Fin nJ → Fin nMid)
    (nCU ac : ℕ) (bin : Fin nBin) (mid : Fin nMid) (e₁ : ℕ) :
    0 ≤ (srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle nCU ac bin mid e₁).1 ∧
    0 ≤ (srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle nCU ac bin mid e₁).2 := by
  unfold srCyclicLeftEntry
  constructor
  · rw [Prod.fst_sum]; refine Finset.sum_nonneg fun _ _ => ?_
    rw [Prod.fst_sum]; exact Finset.sum_nonneg fun _ _ => by norm_num
  · rw [Prod.snd_sum]; refine Finset.sum_nonneg fun _ _ => ?_
    rw [Prod.snd_sum]; exact Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _

/-- `eyMask`-filtered cyclic-monomial `IncProdInst` (`L = 2 * 2^w`):
- `X` stores `(count, sum)` interleaved at degrees `(2 * e₁, 2 * e₁ + 1)` for `e₁ = (-l + ξ_D).val`.
- `Y` stores monomial `1` at degree `2 * T[i, j].val` for `bc = i < numI`, `decodeMid mid = some j`,
  and `eyMask i j = true`.
ZERO `RW_IN`, ZERO `allSols` oracle! -/
def srCyclicMenuIncInstMasked {nB numI nJ w nP nBin nRow nMid : ℕ}
    (s : List IncFactor × ℕ) (t : ℕ) (Φ_block : List ℤ)
    (inst : SrListInst nB numI nJ w)
    (eyMask : Fin numI → Fin nJ → Bool)
    (pool : Fin nJ → Fin nP)
    (pointBin : Fin nB × Fin nP → Fin nBin)
    (pointFullRow : Fin nB × Fin nP → Fin nRow)
    (pointPhase : Fin nB × Fin nP → ZMod (2 ^ w))
    (leftMiddle : Fin nB → Fin nJ → Fin nMid)
    (decodeMid : Fin nMid → Option (Fin nJ))
    (Bd PHI X_OUT Y_OUT Z_OUT : ℕ) : IncProdInst :=
  let d := incMixDims s.1 s.2
  let Q := 2 ^ w
  let L := 2 * Q
  let nAB := d.AB ^ t; let nAC := d.AC ^ t; let nACU := d.ACU ^ t
  let nABU := d.ABU ^ t; let nCU := d.CU ^ t; let nBC := d.BC ^ t
  { d := d, us := incMixUs s.1 s.2, t := t, L := L, Bd := Bd
    f := PHI, a := X_OUT, b := Y_OUT, c := Z_OUT, Φ := Φ_block
    X := (List.range (nAB * nAC * nACU * nABU * L)).map fun k =>
      let e := k % L; let r := k / L
      let e₁ := e / 2; let ch := e % 2
      let abu := r % nABU; let r1 := r / nABU
      let acu := r1 % nACU; let r2 := r1 / nACU
      let ac := r2 % nAC; let ab := r2 / nAC
      let mid := ab * nABU + abu
      if h : acu < nBin ∧ mid < nMid then
        let val := srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
          nCU ac ⟨acu, h.1⟩ ⟨mid, h.2⟩ e₁
        if ch = 0 then val.1 else val.2
      else 0
    Y := (List.range (nBC * nAB * nABU * L)).map fun k =>
      let e := k % L; let r := k / L
      let abu := r % nABU; let r1 := r / nABU
      let ab := r1 % nAB; let bc := r1 / nAB
      let mid := ab * nABU + abu
      if h : bc < numI ∧ mid < nMid then
        match decodeMid ⟨mid, h.2⟩ with
        | some j => if eyMask ⟨bc, h.1⟩ j = true ∧ e = 2 * (inst.T ⟨bc, h.1⟩ j).val then 1 else 0
        | none => 0
      else 0 }

/-- Cyclic-monomial `IncProdInst` (`L = 2 * 2^w`) with trivial mask `eyMask := fun _ _ => true`. -/
def srCyclicMenuIncInst {nB numI nJ w nP nBin nRow nMid : ℕ}
    (s : List IncFactor × ℕ) (t : ℕ) (Φ_block : List ℤ)
    (inst : SrListInst nB numI nJ w)
    (pool : Fin nJ → Fin nP)
    (pointBin : Fin nB × Fin nP → Fin nBin)
    (pointFullRow : Fin nB × Fin nP → Fin nRow)
    (pointPhase : Fin nB × Fin nP → ZMod (2 ^ w))
    (leftMiddle : Fin nB → Fin nJ → Fin nMid)
    (decodeMid : Fin nMid → Option (Fin nJ))
    (Bd PHI X_OUT Y_OUT Z_OUT : ℕ) : IncProdInst :=
  srCyclicMenuIncInstMasked s t Φ_block inst (fun _ _ => true) pool pointBin pointFullRow pointPhase
    leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT

/-- Raw cyclic product answer extracted from `incProdList x` by summing the two lifts
`target = (d + ξ_P).val` and (when `target + 1 < 2^w`) `target + 2^w`. -/
def srCyclicRawAnswer {nB numI w nP nBin nRow nR : ℕ}
    (x : IncProdInst)
    (pointBin : Fin nB × Fin nP → Fin nBin)
    (pointFullRow : Fin nB × Fin nP → Fin nRow)
    (pointPhase : Fin nB × Fin nP → ZMod (2 ^ w))
    (readBlock : Fin nR → Fin nB) (readI : Fin nR → Fin numI) (readD : Fin nR → ZMod (2 ^ w))
    (r : Fin nR) (a : Fin nP) : ℤ × ℤ :=
  let Q := 2 ^ w
  let pR := (readBlock r, a)
  let bin := pointBin pR; let row := pointFullRow pR
  let pos := ((((readI r).val * x.nAC + row.val / x.nCU) * x.nACU + bin.val) * x.nCU +
    row.val % x.nCU) * (4 * Q - 1)
  let target := (readD r + pointPhase pR).val
  let lift1 := ((incProdList x).getD (pos + 2 * target) 0,
                (incProdList x).getD (pos + 2 * target + 1) 0)
  let lift2 := if target + 1 < Q then
                 ((incProdList x).getD (pos + 2 * (target + Q)) 0,
                  (incProdList x).getD (pos + 2 * (target + Q) + 1) 0)
               else (0, 0)
  lift1 + lift2


/-- `eyMask`-filtered foreign donor contribution accepted by chosen-transporter tuple `τ` for
query `(r, a)` under the cyclic-monomial phase shift `d + (l - ξ_D + ξ_P) = T[i, j]`. -/
def srCyclicForeignTupleSumMasked {nB numI nJ w nP nR : ℕ}
    {X K U V Inv Lbl : Type*}
    [AddCommGroup X] [Fintype X] [DecidableEq X] [LinearOrder X]
    [AddCommGroup K] [Fintype K] [DecidableEq K] [LinearOrder K]
    [DecidableEq U] [LinearOrder U] [DecidableEq V] [LinearOrder V]
    [DecidableEq Inv] [DecidableEq Lbl]
    (inst : SrListInst nB numI nJ w)
    (eyMask : Fin numI → Fin nJ → Bool)
    (pool : Fin nJ → Fin nP)
    (pointPhase : Fin nB × Fin nP → ZMod (2 ^ w))
    (readBlock : Fin nR → Fin nB) (readI : Fin nR → Fin numI) (readD : Fin nR → ZMod (2 ^ w))
    (A : TransporterAction X K U V) (toPhys : Fin nB × Fin nP → PhysPoint Inv Lbl U V)
    (τ : TransporterTuple Lbl X K) (r : Fin nR) (a : Fin nP) : ℤ × ℤ :=
  ∑ bj ∈ Finset.univ.filter (fun bj : Fin nB × Fin nJ =>
      eyMask (readI r) bj.2 = true ∧
      (inst.L bj.1 bj.2).Nonempty ∧
      accepts A τ (toPhys (bj.1, pool bj.2)) (toPhys (readBlock r, a))),
    ∑ _l ∈ (inst.L bj.1 bj.2).filter (fun l =>
        readD r + (l - pointPhase (bj.1, pool bj.2) + pointPhase (readBlock r, a)) =
          inst.T (readI r) bj.2),
      ((1 : ℤ), (bj.2.val : ℤ))


set_option maxHeartbeats 1200000 in
/-- Exact evaluation of `incProdCoeff` of `srCyclicMenuIncInstMasked` at any lift `e < 2 * 2^w - 1`. -/
private lemma srCyclicMenuIncInstMasked_coeff_eq {nB numI nJ w nP nBin nRow nMid : ℕ}
    (s : List IncFactor × ℕ) (t : ℕ) (Φ_block : List ℤ)
    (inst : SrListInst nB numI nJ w)
    (eyMask : Fin numI → Fin nJ → Bool)
    (pool : Fin nJ → Fin nP)
    (pointBin : Fin nB × Fin nP → Fin nBin)
    (pointFullRow : Fin nB × Fin nP → Fin nRow)
    (pointPhase : Fin nB × Fin nP → ZMod (2 ^ w))
    (leftMiddle : Fin nB → Fin nJ → Fin nMid)
    (decodeMid : Fin nMid → Option (Fin nJ))
    (route : Fin nBin → Fin nMid → Option (Fin nRow))
    (hdec_lm : ∀ b j, (inst.L b j).Nonempty → decodeMid (leftMiddle b j) = some j)
    (hroute_lm : ∀ b j, (inst.L b j).Nonempty →
      route (pointBin (b, pool j)) (leftMiddle b j) = some (pointFullRow (b, pool j)))
    (Bd PHI X_OUT Y_OUT Z_OUT : ℕ)
    (hnI : numI ≤ (incMixDims s.1 s.2).BC ^ t)
    (hnBin : nBin ≤ (incMixDims s.1 s.2).ACU ^ t)
    (hnMid : nMid ≤ (incMixDims s.1 s.2).AB ^ t * (incMixDims s.1 s.2).ABU ^ t)
    (hnRow : nRow ≤ (incMixDims s.1 s.2).AC ^ t * (incMixDims s.1 s.2).CU ^ t)
    (hnABU_pos : 0 < (incMixDims s.1 s.2).ABU ^ t)
    (hnCU_pos : 0 < (incMixDims s.1 s.2).CU ^ t)
    (hΦ_route :
      let x := srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase
        leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT
      let nABU := (incMixDims s.1 s.2).ABU ^ t; let nCU := (incMixDims s.1 s.2).CU ^ t
      ∀ (bin : Fin nBin) (row : Fin nRow) (mid : Fin nMid),
        (route bin mid = some row → incPhi x bin.val (mid.val % nABU) (row.val % nCU) = 1) ∧
        (incPhi x bin.val (mid.val % nABU) (row.val % nCU) ≠ 0 →
          ∀ b j, (inst.L b j).Nonempty → pointBin (b, pool j) = bin → leftMiddle b j = mid →
            (pointFullRow (b, pool j)).val / nCU = row.val / nCU → pointFullRow (b, pool j) = row))
    (i : Fin numI) (bin : Fin nBin) (row : Fin nRow) (e : ℕ) (he : e < 2 * 2 ^ w - 1) :
    let x := srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase
      leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT
    let ac := row.val / x.nCU; let cu := row.val % x.nCU
    (incProdCoeff x i.val ac bin.val cu (2 * e),
     incProdCoeff x i.val ac bin.val cu (2 * e + 1)) =
      ∑ bj ∈ Finset.univ.filter (fun bj : Fin nB × Fin nJ =>
          eyMask i bj.2 = true ∧
          (inst.L bj.1 bj.2).Nonempty ∧
          pointBin (bj.1, pool bj.2) = bin ∧ pointFullRow (bj.1, pool bj.2) = row),
        ∑ _l ∈ (inst.L bj.1 bj.2).filter (fun l =>
            (-l + pointPhase (bj.1, pool bj.2)).val + (inst.T i bj.2).val = e),
          ((1 : ℤ), (bj.2.val : ℤ)) := by
  dsimp only
  set x := srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase
    leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT
  let Q := 2 ^ w
  have hQ_pos : 0 < Q := Nat.two_pow_pos w
  have hxABU_pos : 0 < x.nABU := hnABU_pos
  have hxCU_pos : 0 < x.nCU := hnCU_pos
  have hL_eq : x.L = 2 * Q := rfl
  set ac := row.val / x.nCU; set cu := row.val % x.nCU
  have hi_lt : i.val < x.nBC := lt_of_lt_of_le i.isLt hnI
  have hbin_lt : bin.val < x.nACU := lt_of_lt_of_le bin.isLt hnBin
  have hac_lt : ac < x.nAC := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_of_lt_of_le row.isLt hnRow)
  have hcu_lt : cu < x.nCU := Nat.mod_lt _ hxCU_pos
  have hX_eq : ∀ ab < x.nAB, ∀ abu < x.nABU, ∀ e' < 2 * Q,
      x.X.getD ((((ab * x.nAC + ac) * x.nACU + bin.val) * x.nABU + abu) * (2 * Q) + e') 0 =
        if h : ab * x.nABU + abu < nMid then
          let val := srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
            x.nCU ac bin ⟨ab * x.nABU + abu, h⟩ (e' / 2)
          if e' % 2 = 0 then val.1 else val.2
        else 0 := by
    intro ab hab abu habu e' he'
    have h1 : ab * x.nAC + ac < x.nAB * x.nAC := by have := Nat.mul_le_mul_right x.nAC hab; rw [Nat.succ_mul] at this; omega
    have h2 : (ab * x.nAC + ac) * x.nACU + bin.val < x.nAB * x.nAC * x.nACU := by have := Nat.mul_le_mul_right x.nACU h1; rw [Nat.succ_mul] at this; omega
    have h3 : ((ab * x.nAC + ac) * x.nACU + bin.val) * x.nABU + abu < x.nAB * x.nAC * x.nACU * x.nABU := by
      have := Nat.mul_le_mul_right x.nABU h2; rw [Nat.succ_mul] at this; omega
    have hidx : ((((ab * x.nAC + ac) * x.nACU + bin.val) * x.nABU + abu) * (2 * Q) + e') <
        x.nAB * x.nAC * x.nACU * x.nABU * (2 * Q) := by
      have := Nat.mul_le_mul_right (2 * Q) h3; rw [Nat.succ_mul] at this; omega
    have hmL : ((((ab * x.nAC + ac) * x.nACU + bin.val) * x.nABU + abu) * (2 * Q) + e') % (2 * Q) = e' := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he']
    have hdL : ((((ab * x.nAC + ac) * x.nACU + bin.val) * x.nABU + abu) * (2 * Q) + e') / (2 * Q) =
        ((ab * x.nAC + ac) * x.nACU + bin.val) * x.nABU + abu := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt he', add_zero]
    have hmABU : (((ab * x.nAC + ac) * x.nACU + bin.val) * x.nABU + abu) % x.nABU = abu := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt habu]
    have hdABU : (((ab * x.nAC + ac) * x.nACU + bin.val) * x.nABU + abu) / x.nABU = (ab * x.nAC + ac) * x.nACU + bin.val := by
      rw [mul_comm, Nat.mul_add_div hxABU_pos, Nat.div_eq_of_lt habu, add_zero]
    have hmACU : ((ab * x.nAC + ac) * x.nACU + bin.val) % x.nACU = bin.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hbin_lt]
    have hdACU : ((ab * x.nAC + ac) * x.nACU + bin.val) / x.nACU = ab * x.nAC + ac := by
      rw [mul_comm, Nat.mul_add_div (by omega : 0 < x.nACU), Nat.div_eq_of_lt hbin_lt, add_zero]
    have hmAC : (ab * x.nAC + ac) % x.nAC = ac := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hac_lt]
    have hdAC : (ab * x.nAC + ac) / x.nAC = ab := by
      rw [mul_comm, Nat.mul_add_div (by omega : 0 < x.nAC), Nat.div_eq_of_lt hac_lt, add_zero]
    have hX_def : x.X = (List.range (x.nAB * x.nAC * x.nACU * x.nABU * (2 * Q))).map fun k =>
        let e := k % (2 * Q); let r := k / (2 * Q); let e₁ := e / 2; let ch := e % 2
        let abu := r % x.nABU; let r1 := r / x.nABU; let acu := r1 % x.nACU; let r2 := r1 / x.nACU
        let ac := r2 % x.nAC; let ab := r2 / x.nAC; let mid := ab * x.nABU + abu
        if h : acu < nBin ∧ mid < nMid then
          let val := srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
            x.nCU ac ⟨acu, h.1⟩ ⟨mid, h.2⟩ e₁
          if ch = 0 then val.1 else val.2
        else 0 := rfl
    rw [hX_def, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx]
    simp only [Option.map_some, Option.getD_some, hmL, hdL, hmABU, hdABU, hmACU, hdACU, hmAC, hdAC,
      bin.isLt, true_and, Fin.eta]
  have hY_eq : ∀ ab < x.nAB, ∀ abu < x.nABU, ∀ e' < 2 * Q,
      x.Y.getD (((i.val * x.nAB + ab) * x.nABU + abu) * (2 * Q) + e') 0 =
        if h : ab * x.nABU + abu < nMid then
          match decodeMid ⟨ab * x.nABU + abu, h⟩ with
          | some j => if eyMask i j = true ∧ e' = 2 * (inst.T i j).val then 1 else 0
          | none => 0
        else 0 := by
    intro ab hab abu habu e' he'
    have h1 : i.val * x.nAB + ab < x.nBC * x.nAB := by have := Nat.mul_le_mul_right x.nAB hi_lt; rw [Nat.succ_mul] at this; omega
    have h2 : (i.val * x.nAB + ab) * x.nABU + abu < x.nBC * x.nAB * x.nABU := by
      have := Nat.mul_le_mul_right x.nABU h1; rw [Nat.succ_mul] at this; omega
    have hidx : ((i.val * x.nAB + ab) * x.nABU + abu) * (2 * Q) + e' < x.nBC * x.nAB * x.nABU * (2 * Q) := by
      have := Nat.mul_le_mul_right (2 * Q) h2; rw [Nat.succ_mul] at this; omega
    have hmL : (((i.val * x.nAB + ab) * x.nABU + abu) * (2 * Q) + e') % (2 * Q) = e' := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he']
    have hdL : (((i.val * x.nAB + ab) * x.nABU + abu) * (2 * Q) + e') / (2 * Q) = (i.val * x.nAB + ab) * x.nABU + abu := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt he', add_zero]
    have hmABU : ((i.val * x.nAB + ab) * x.nABU + abu) % x.nABU = abu := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt habu]
    have hdABU : ((i.val * x.nAB + ab) * x.nABU + abu) / x.nABU = i.val * x.nAB + ab := by
      rw [mul_comm, Nat.mul_add_div hxABU_pos, Nat.div_eq_of_lt habu, add_zero]
    have hmAB : (i.val * x.nAB + ab) % x.nAB = ab := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hab]
    have hdAB : (i.val * x.nAB + ab) / x.nAB = i.val := by
      rw [mul_comm, Nat.mul_add_div (by omega : 0 < x.nAB), Nat.div_eq_of_lt hab, add_zero]
    have hY_def : x.Y = (List.range (x.nBC * x.nAB * x.nABU * (2 * Q))).map fun k =>
        let e := k % (2 * Q); let r := k / (2 * Q); let abu := r % x.nABU; let r1 := r / x.nABU
        let ab := r1 % x.nAB; let bc := r1 / x.nAB; let mid := ab * x.nABU + abu
        if h : bc < numI ∧ mid < nMid then
          match decodeMid ⟨mid, h.2⟩ with
          | some j => if eyMask ⟨bc, h.1⟩ j = true ∧ e = 2 * (inst.T ⟨bc, h.1⟩ j).val then 1 else 0
          | none => 0
        else 0 := rfl
    rw [hY_def, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx]
    simp only [Option.map_some, Option.getD_some, hmL, hdL, hmABU, hdABU, hmAB, hdAB, i.isLt, true_and, Fin.eta]
  have hconv : ∀ ab < x.nAB, ∀ abu < x.nABU,
      (∑ e₁ ∈ Finset.range x.L,
        (if e₁ ≤ 2 * e ∧ 2 * e - e₁ < x.L then
          x.X.getD ((((ab * x.nAC + ac) * x.nACU + bin.val) * x.nABU + abu) * x.L + e₁) 0 *
            x.Y.getD (((i.val * x.nAB + ab) * x.nABU + abu) * x.L + (2 * e - e₁)) 0 else 0),
       ∑ e₁ ∈ Finset.range x.L,
        (if e₁ ≤ 2 * e + 1 ∧ 2 * e + 1 - e₁ < x.L then
          x.X.getD ((((ab * x.nAC + ac) * x.nACU + bin.val) * x.nABU + abu) * x.L + e₁) 0 *
            x.Y.getD (((i.val * x.nAB + ab) * x.nABU + abu) * x.L + (2 * e + 1 - e₁)) 0 else 0)) =
      if h : ab * x.nABU + abu < nMid then
        match decodeMid ⟨ab * x.nABU + abu, h⟩ with
        | some j =>
          if eyMask i j = true ∧ (inst.T i j).val ≤ e ∧ e - (inst.T i j).val < Q then
            srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
              x.nCU ac bin ⟨ab * x.nABU + abu, h⟩ (e - (inst.T i j).val)
          else (0, 0)
        | none => (0, 0)
      else (0, 0) := by
    intro ab hab abu habu
    rw [hL_eq]
    by_cases hm : ab * x.nABU + abu < nMid
    · simp only [hm, ↓reduceDIte]
      cases hdec : decodeMid ⟨ab * x.nABU + abu, hm⟩ with
      | none =>
        ext <;> dsimp only <;>
        · refine Finset.sum_eq_zero fun e₁ _ => ?_
          split_ifs with hc
          · rw [hY_eq ab hab abu habu _ hc.2]; simp [hm, hdec]
          · rfl
      | some j =>
        let tj := (inst.T i j).val
        have htj : tj < Q := ZMod.val_lt _
        by_cases hmask : eyMask i j = true
        · by_cases hrange : (inst.T i j).val ≤ e ∧ e - (inst.T i j).val < Q
          · simp only [hmask, hrange, and_self, ↓reduceIte]
            ext <;> dsimp only
            · rw [Finset.sum_eq_single (2 * (e - tj))]
              · have hlt1 : 2 * (e - tj) < 2 * Q := by dsimp only [tj]; omega
                have hsub : 2 * e - 2 * (e - tj) = 2 * tj := by dsimp only [tj]; omega
                simp only [show 2 * (e - tj) ≤ 2 * e by dsimp only [tj]; omega, hsub, show 2 * tj < 2 * Q by omega, and_self, ↓reduceIte]
                rw [hX_eq ab hab abu habu _ hlt1, hY_eq ab hab abu habu _ (by omega)]
                simp [hm, hdec, hmask, Nat.mul_div_right _ (by omega : 0 < 2), tj]
              · intro e₁ he₁ hne; rw [Finset.mem_range] at he₁
                split_ifs with hc
                · rw [hY_eq ab hab abu habu _ hc.2]; simp only [hm, ↓reduceDIte, hdec]
                  simp [hmask, show 2 * e - e₁ ≠ 2 * tj by dsimp only [tj] at *; omega, tj]
                · rfl
              · intro hnot; exact absurd (Finset.mem_range.mpr (by dsimp only [tj]; omega)) hnot
            · rw [Finset.sum_eq_single (2 * (e - tj) + 1)]
              · have hlt1 : 2 * (e - tj) + 1 < 2 * Q := by dsimp only [tj]; omega
                have hsub : 2 * e + 1 - (2 * (e - tj) + 1) = 2 * tj := by dsimp only [tj]; omega
                simp only [show 2 * (e - tj) + 1 ≤ 2 * e + 1 by dsimp only [tj]; omega, hsub, show 2 * tj < 2 * Q by omega, and_self, ↓reduceIte]
                rw [hX_eq ab hab abu habu _ hlt1, hY_eq ab hab abu habu _ (by omega)]
                simp [hm, hdec, hmask, show (2 * (e - tj) + 1) / 2 = e - tj by omega, show (2 * (e - tj) + 1) % 2 = 1 by omega, tj]
              · intro e₁ he₁ hne; rw [Finset.mem_range] at he₁
                split_ifs with hc
                · rw [hY_eq ab hab abu habu _ hc.2]; simp only [hm, ↓reduceDIte, hdec]
                  simp [hmask, show 2 * e + 1 - e₁ ≠ 2 * tj by dsimp only [tj] at *; omega, tj]
                · rfl
              · intro hnot; exact absurd (Finset.mem_range.mpr (by dsimp only [tj]; omega)) hnot
          · simp only [hmask, hrange, true_and, ↓reduceIte]
            ext <;> dsimp only <;>
            · refine Finset.sum_eq_zero fun e₁ he₁ => ?_
              rw [Finset.mem_range] at he₁
              split_ifs with hc
              · rw [hY_eq ab hab abu habu _ hc.2]; simp only [hm, ↓reduceDIte, hdec]
                split_ifs with hteq
                · dsimp only [tj] at htj; omega
                · simp
              · rfl
        · simp only [hmask, false_and, ↓reduceIte]
          ext <;> dsimp only <;>
          · refine Finset.sum_eq_zero fun e₁ _ => ?_
            split_ifs with hc
            · rw [hY_eq ab hab abu habu _ hc.2]; simp [hm, hdec, hmask]
            · rfl
    · simp only [hm, ↓reduceDIte]
      ext <;> dsimp only <;>
      · refine Finset.sum_eq_zero fun e₁ _ => ?_
        split_ifs with hc
        · rw [hY_eq ab hab abu habu _ hc.2]; simp [hm]
        · rfl
  unfold incProdCoeff
  have hpair : ∀ (f : ℕ → ℕ → ℤ × ℤ),
      (∑ ab ∈ Finset.range x.nAB, ∑ abu ∈ Finset.range x.nABU, (f ab abu).1,
       ∑ ab ∈ Finset.range x.nAB, ∑ abu ∈ Finset.range x.nABU, (f ab abu).2) =
      ∑ ab ∈ Finset.range x.nAB, ∑ abu ∈ Finset.range x.nABU, f ab abu := fun f => by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  have hstep1 :
      (∑ ab ∈ Finset.range x.nAB, ∑ abu ∈ Finset.range x.nABU,
        incPhi x bin.val abu cu * ∑ e₁ ∈ Finset.range x.L,
          (if e₁ ≤ 2 * e ∧ 2 * e - e₁ < x.L then
            x.X.getD ((((ab * x.nAC + ac) * x.nACU + bin.val) * x.nABU + abu) * x.L + e₁) 0 *
              x.Y.getD (((i.val * x.nAB + ab) * x.nABU + abu) * x.L + (2 * e - e₁)) 0 else 0),
       ∑ ab ∈ Finset.range x.nAB, ∑ abu ∈ Finset.range x.nABU,
        incPhi x bin.val abu cu * ∑ e₁ ∈ Finset.range x.L,
          (if e₁ ≤ 2 * e + 1 ∧ 2 * e + 1 - e₁ < x.L then
            x.X.getD ((((ab * x.nAC + ac) * x.nACU + bin.val) * x.nABU + abu) * x.L + e₁) 0 *
              x.Y.getD (((i.val * x.nAB + ab) * x.nABU + abu) * x.L + (2 * e + 1 - e₁)) 0 else 0)) =
      ∑ ab ∈ Finset.range x.nAB, ∑ abu ∈ Finset.range x.nABU,
        (if h : ab * x.nABU + abu < nMid then
          match decodeMid ⟨ab * x.nABU + abu, h⟩ with
          | some j =>
            if eyMask i j = true ∧ (inst.T i j).val ≤ e ∧ e - (inst.T i j).val < Q then
              let val := srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
                x.nCU ac bin ⟨ab * x.nABU + abu, h⟩ (e - (inst.T i j).val)
              (incPhi x bin.val abu cu * val.1, incPhi x bin.val abu cu * val.2)
            else (0, 0)
          | none => (0, 0)
        else (0, 0)) := by
    rw [← hpair]; ext <;> dsimp only <;>
      refine Finset.sum_congr rfl fun ab hab => Finset.sum_congr rfl fun abu habu => ?_
    · rw [Finset.mem_range] at hab habu
      have hc := congrArg Prod.fst (hconv ab hab abu habu); dsimp only at hc; rw [hc]
      by_cases hm : ab * x.nABU + abu < nMid
      · simp only [hm, ↓reduceDIte]; cases decodeMid ⟨ab * x.nABU + abu, hm⟩ <;> simp; split_ifs <;> simp
      · simp [hm]
    · rw [Finset.mem_range] at hab habu
      have hc := congrArg Prod.snd (hconv ab hab abu habu); dsimp only at hc; rw [hc]
      by_cases hm : ab * x.nABU + abu < nMid
      · simp only [hm, ↓reduceDIte]; cases decodeMid ⟨ab * x.nABU + abu, hm⟩ <;> simp; split_ifs <;> simp
      · simp [hm]
  rw [hstep1]
  have hflat : ∀ g : ℕ → ℤ × ℤ,
      ∑ ab ∈ Finset.range x.nAB, ∑ abu ∈ Finset.range x.nABU, g (ab * x.nABU + abu) =
      ∑ m ∈ Finset.range (x.nAB * x.nABU), g m := fun g => by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => p.1 * x.nABU + p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp; rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      rw [Finset.mem_range] at h1 h2 ⊢; have := Nat.mul_le_mul_right x.nABU h1; rw [Nat.succ_mul] at this; omega
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_product.mp hp₁ with ⟨_, h1b⟩; rcases Finset.mem_product.mp hp₂ with ⟨_, h2b⟩
      rw [Finset.mem_range] at h1b h2b
      exact Prod.ext
        (by have := congrArg (· / x.nABU) heq; simpa [mul_comm _ x.nABU, Nat.mul_add_div hxABU_pos, Nat.div_eq_of_lt h1b, Nat.div_eq_of_lt h2b] using this)
        (by have := congrArg (· % x.nABU) heq; simpa [mul_comm _ x.nABU, Nat.mul_add_mod, Nat.mod_eq_of_lt h1b, Nat.mod_eq_of_lt h2b] using this)
    · intro m hm; rw [Finset.mem_range] at hm
      exact ⟨(m / x.nABU, m % x.nABU), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm)),
        Finset.mem_range.mpr (Nat.mod_lt _ hxABU_pos)⟩, by rw [mul_comm, Nat.div_add_mod]⟩
  have hrew : (∑ ab ∈ Finset.range x.nAB, ∑ abu ∈ Finset.range x.nABU,
        if h : ab * x.nABU + abu < nMid then
          match decodeMid ⟨ab * x.nABU + abu, h⟩ with
          | some j =>
            if eyMask i j = true ∧ (inst.T i j).val ≤ e ∧ e - (inst.T i j).val < Q then
              let val := srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
                x.nCU ac bin ⟨ab * x.nABU + abu, h⟩ (e - (inst.T i j).val)
              (incPhi x bin.val abu cu * val.1, incPhi x bin.val abu cu * val.2)
            else (0, 0)
          | none => (0, 0)
        else (0, 0)) =
      ∑ m : Fin nMid,
        match decodeMid m with
        | some j =>
          if eyMask i j = true ∧ (inst.T i j).val ≤ e ∧ e - (inst.T i j).val < Q then
            let val := srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
              x.nCU ac bin m (e - (inst.T i j).val)
            (incPhi x bin.val (m.val % x.nABU) cu * val.1, incPhi x bin.val (m.val % x.nABU) cu * val.2)
          else (0, 0)
        | none => (0, 0) := by
    have h1 : (∑ ab ∈ Finset.range x.nAB, ∑ abu ∈ Finset.range x.nABU,
        if h : ab * x.nABU + abu < nMid then
          match decodeMid ⟨ab * x.nABU + abu, h⟩ with
          | some j =>
            if eyMask i j = true ∧ (inst.T i j).val ≤ e ∧ e - (inst.T i j).val < Q then
              let val := srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
                x.nCU ac bin ⟨ab * x.nABU + abu, h⟩ (e - (inst.T i j).val)
              (incPhi x bin.val abu cu * val.1, incPhi x bin.val abu cu * val.2)
            else (0, 0)
          | none => (0, 0)
        else (0, 0)) =
      ∑ ab ∈ Finset.range x.nAB, ∑ abu ∈ Finset.range x.nABU,
        (fun m => if h : m < nMid then
          match decodeMid ⟨m, h⟩ with
          | some j =>
            if eyMask i j = true ∧ (inst.T i j).val ≤ e ∧ e - (inst.T i j).val < Q then
              let val := srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
                x.nCU ac bin ⟨m, h⟩ (e - (inst.T i j).val)
              (incPhi x bin.val (m % x.nABU) cu * val.1, incPhi x bin.val (m % x.nABU) cu * val.2)
            else (0, 0)
          | none => (0, 0)
        else (0, 0)) (ab * x.nABU + abu) := by
      refine Finset.sum_congr rfl fun ab _ => Finset.sum_congr rfl fun abu habu => ?_
      rw [Finset.mem_range] at habu
      simp only [show (ab * x.nABU + abu) % x.nABU = abu by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt habu]]
    rw [h1]
    rw [hflat (fun m => if h : m < nMid then
          match decodeMid ⟨m, h⟩ with
          | some j =>
            if eyMask i j = true ∧ (inst.T i j).val ≤ e ∧ e - (inst.T i j).val < Q then
              let val := srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
                x.nCU ac bin ⟨m, h⟩ (e - (inst.T i j).val)
              (incPhi x bin.val (m % x.nABU) cu * val.1, incPhi x bin.val (m % x.nABU) cu * val.2)
            else (0, 0)
          | none => (0, 0)
        else (0, 0))]
    have hnMid' : nMid ≤ x.nAB * x.nABU := hnMid
    rw [← Finset.sum_subset (Finset.range_mono hnMid')
      (fun m _ hm => by rw [Finset.mem_range] at hm; simp [hm])]
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun m _ => by simp [m.isLt]
  rw [hrew]
  have hmid_fiber : ∀ mid : Fin nMid,
      (match decodeMid mid with
      | some j =>
        if eyMask i j = true ∧ (inst.T i j).val ≤ e ∧ e - (inst.T i j).val < Q then
          let val := srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
            x.nCU ac bin mid (e - (inst.T i j).val)
          (incPhi x bin.val (mid.val % x.nABU) cu * val.1, incPhi x bin.val (mid.val % x.nABU) cu * val.2)
        else (0, 0)
      | none => (0, 0)) =
      ∑ bj ∈ (Finset.univ.filter (fun bj : Fin nB × Fin nJ =>
          eyMask i bj.2 = true ∧
          (inst.L bj.1 bj.2).Nonempty ∧
          pointBin (bj.1, pool bj.2) = bin ∧ pointFullRow (bj.1, pool bj.2) = row)).filter
          (fun bj : Fin nB × Fin nJ => leftMiddle bj.1 bj.2 = mid),
        ∑ _l ∈ (inst.L bj.1 bj.2).filter (fun l =>
            (-l + pointPhase (bj.1, pool bj.2)).val + (inst.T i bj.2).val = e),
          ((1 : ℤ), (bj.2.val : ℤ)) := by
    intro mid
    have hr_spec := hΦ_route bin row mid
    by_cases hrt : route bin mid = some row
    · have hphi1 : incPhi x bin.val (mid.val % x.nABU) cu = 1 := hr_spec.1 hrt
      cases hdec : decodeMid mid with
      | none =>
        symm; refine Finset.sum_eq_zero fun bj hbj => ?_
        have h1 := Finset.mem_filter.mp hbj; have h2 := (Finset.mem_filter.mp h1.1).2
        have hd := hdec_lm bj.1 bj.2 h2.2.1; rw [h1.2, hdec] at hd; exact absurd hd (by simp)
      | some j =>
        by_cases hmask : eyMask i j = true
        · have hS_eq : Finset.univ.filter (fun bj : Fin nB × Fin nJ =>
                (inst.L bj.1 bj.2).Nonempty ∧ pointBin (bj.1, pool bj.2) = bin ∧
                (pointFullRow (bj.1, pool bj.2)).val / x.nCU = ac ∧ leftMiddle bj.1 bj.2 = mid) =
              (Finset.univ.filter (fun bj : Fin nB × Fin nJ =>
                eyMask i bj.2 = true ∧ (inst.L bj.1 bj.2).Nonempty ∧ pointBin (bj.1, pool bj.2) = bin ∧
                pointFullRow (bj.1, pool bj.2) = row)).filter (fun bj => leftMiddle bj.1 bj.2 = mid) := by
            rw [Finset.filter_filter]; ext bj; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hen, hpb, _, hlm⟩
              have hr := hroute_lm bj.1 bj.2 hen; rw [hpb, hlm, hrt] at hr
              have hjeq : bj.2 = j := by have hd := hdec_lm bj.1 bj.2 hen; rw [hlm, hdec] at hd; exact (Option.some.inj hd).symm
              exact ⟨⟨hjeq ▸ hmask, hen, hpb, (Option.some.inj hr).symm⟩, hlm⟩
            · rintro ⟨⟨_, hen, hpb, hpr⟩, hlm⟩; exact ⟨hen, hpb, by rw [hpr], hlm⟩
          by_cases hrange : (inst.T i j).val ≤ e ∧ e - (inst.T i j).val < Q
          · simp only [hmask, hrange, and_self, ↓reduceIte, hphi1, one_mul]
            unfold srCyclicLeftEntry; rw [hS_eq]
            refine Finset.sum_congr rfl fun bj hbj => ?_
            have h1 := Finset.mem_filter.mp hbj; have h2 := (Finset.mem_filter.mp h1.1).2
            have hjeq : bj.2 = j := by have hd := hdec_lm bj.1 bj.2 h2.2.1; rw [h1.2, hdec] at hd; exact (Option.some.inj hd).symm
            rw [hjeq]; refine Finset.sum_congr ?_ fun _ _ => rfl
            ext l; simp only [Finset.mem_filter]
            exact ⟨fun ⟨hl, heq⟩ => ⟨hl, by omega⟩, fun ⟨hl, heq⟩ => ⟨hl, by omega⟩⟩
          · simp only [hmask, hrange, true_and, ↓reduceIte]
            symm; refine Finset.sum_eq_zero fun bj hbj => ?_
            have h1 := Finset.mem_filter.mp hbj; have h2 := (Finset.mem_filter.mp h1.1).2
            have hjeq : bj.2 = j := by have hd := hdec_lm bj.1 bj.2 h2.2.1; rw [h1.2, hdec] at hd; exact (Option.some.inj hd).symm
            rw [hjeq]; refine Finset.sum_eq_zero fun l hl => ?_
            have hle := (Finset.mem_filter.mp hl).2; have hlt := ZMod.val_lt (-l + pointPhase (bj.1, pool j)); omega
        · simp only [hmask, false_and, ↓reduceIte]
          symm; refine Finset.sum_eq_zero fun bj hbj => ?_
          have h1 := Finset.mem_filter.mp hbj; have h2 := (Finset.mem_filter.mp h1.1).2
          have hjeq : bj.2 = j := by have hd := hdec_lm bj.1 bj.2 h2.2.1; rw [h1.2, hdec] at hd; exact (Option.some.inj hd).symm
          exact absurd (hjeq ▸ h2.1) hmask
    · have hRHS0 : ∑ bj ∈ (Finset.univ.filter (fun bj : Fin nB × Fin nJ =>
            eyMask i bj.2 = true ∧
            (inst.L bj.1 bj.2).Nonempty ∧
            pointBin (bj.1, pool bj.2) = bin ∧ pointFullRow (bj.1, pool bj.2) = row)).filter
            (fun bj : Fin nB × Fin nJ => leftMiddle bj.1 bj.2 = mid),
          ∑ _l ∈ (inst.L bj.1 bj.2).filter (fun l =>
              (-l + pointPhase (bj.1, pool bj.2)).val + (inst.T i bj.2).val = e),
            ((1 : ℤ), (bj.2.val : ℤ)) = (0, 0) := by
        refine Finset.sum_eq_zero fun bj hbj => ?_
        have h1 := Finset.mem_filter.mp hbj; have h2 := (Finset.mem_filter.mp h1.1).2
        have hr := hroute_lm bj.1 bj.2 h2.2.1; rw [h2.2.2.1, h1.2, h2.2.2.2] at hr; exact absurd hr hrt
      rw [hRHS0]
      by_cases hphi0 : incPhi x bin.val (mid.val % x.nABU) cu = 0
      · cases decodeMid mid with | none => rfl | some j => dsimp only; split_ifs <;> simp [hphi0]
      · cases decodeMid mid with
        | none => rfl
        | some j =>
          dsimp only; split_ifs
          · have hzero : srCyclicLeftEntry inst pool pointBin pointFullRow pointPhase leftMiddle
                x.nCU ac bin mid (e - (inst.T i j).val) = (0, 0) := by
              unfold srCyclicLeftEntry; refine Finset.sum_eq_zero fun bj hbj => ?_
              rcases (Finset.mem_filter.mp hbj).2 with ⟨hen, hpb, hac_eq, hlm⟩
              have hrow_eq := hr_spec.2 hphi0 bj.1 bj.2 hen hpb hlm hac_eq
              have hr := hroute_lm bj.1 bj.2 hen; rw [hpb, hlm, hrow_eq] at hr; exact absurd hr hrt
            simp [hzero]
          · rfl
  refine (Finset.sum_congr rfl fun mid _ => hmid_fiber mid).trans ?_
  exact Finset.sum_fiberwise_of_maps_to
    (f := fun bj : Fin nB × Fin nJ => ∑ _l ∈ (inst.L bj.1 bj.2).filter (fun l =>
      (-l + pointPhase (bj.1, pool bj.2)).val + (inst.T i bj.2).val = e), ((1 : ℤ), (bj.2.val : ℤ)))
    (g := fun bj : Fin nB × Fin nJ => leftMiddle bj.1 bj.2) (fun _ _ => Finset.mem_univ _)

set_option maxHeartbeats 1200000 in
/-- **Exact Masked Run-Sum Theorem (`srCyclicRawAnswer_eq_runSum_masked`)**:
summing the two lifts `target` and `target + Q` of `srCyclicMenuIncInstMasked` equals the exact sum
over all enabled `(b, j)` with `eyMask (readI r) j = true` in the same `(bin, row)` run and
`l ∈ L(b, j)` satisfying `d + (l - ξ_D + ξ_P) = T[i, j]` in `ZMod (2 ^ w)`. -/
theorem srCyclicRawAnswer_eq_runSum_masked {nB numI nJ w nP nBin nRow nMid nR : ℕ}
    (s : List IncFactor × ℕ) (t : ℕ) (Φ_block : List ℤ)
    (inst : SrListInst nB numI nJ w)
    (eyMask : Fin numI → Fin nJ → Bool)
    (pool : Fin nJ → Fin nP)
    (pointBin : Fin nB × Fin nP → Fin nBin)
    (pointFullRow : Fin nB × Fin nP → Fin nRow)
    (pointPhase : Fin nB × Fin nP → ZMod (2 ^ w))
    (leftMiddle : Fin nB → Fin nJ → Fin nMid)
    (decodeMid : Fin nMid → Option (Fin nJ))
    (route : Fin nBin → Fin nMid → Option (Fin nRow))
    (hdec_lm : ∀ b j, (inst.L b j).Nonempty → decodeMid (leftMiddle b j) = some j)
    (hroute_lm : ∀ b j, (inst.L b j).Nonempty →
      route (pointBin (b, pool j)) (leftMiddle b j) = some (pointFullRow (b, pool j)))
    (readBlock : Fin nR → Fin nB) (readI : Fin nR → Fin numI) (readD : Fin nR → ZMod (2 ^ w))
    (Bd PHI X_OUT Y_OUT Z_OUT : ℕ)
    (hnI : numI ≤ (incMixDims s.1 s.2).BC ^ t)
    (hnBin : nBin ≤ (incMixDims s.1 s.2).ACU ^ t)
    (hnMid : nMid ≤ (incMixDims s.1 s.2).AB ^ t * (incMixDims s.1 s.2).ABU ^ t)
    (hnRow : nRow ≤ (incMixDims s.1 s.2).AC ^ t * (incMixDims s.1 s.2).CU ^ t)
    (hnABU_pos : 0 < (incMixDims s.1 s.2).ABU ^ t)
    (hnCU_pos : 0 < (incMixDims s.1 s.2).CU ^ t)
    (hΦ_route :
      let x := srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase
        leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT
      let nABU := (incMixDims s.1 s.2).ABU ^ t; let nCU := (incMixDims s.1 s.2).CU ^ t
      ∀ (bin : Fin nBin) (row : Fin nRow) (mid : Fin nMid),
        (route bin mid = some row → incPhi x bin.val (mid.val % nABU) (row.val % nCU) = 1) ∧
        (incPhi x bin.val (mid.val % nABU) (row.val % nCU) ≠ 0 →
          ∀ b j, (inst.L b j).Nonempty → pointBin (b, pool j) = bin → leftMiddle b j = mid →
            (pointFullRow (b, pool j)).val / nCU = row.val / nCU → pointFullRow (b, pool j) = row))
    (r : Fin nR) (a : Fin nP) :
    let x := srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase
      leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT
    srCyclicRawAnswer x pointBin pointFullRow pointPhase readBlock readI readD r a =
      ∑ bj ∈ Finset.univ.filter (fun bj : Fin nB × Fin nJ =>
          eyMask (readI r) bj.2 = true ∧
          (inst.L bj.1 bj.2).Nonempty ∧
          pointBin (bj.1, pool bj.2) = pointBin (readBlock r, a) ∧
          pointFullRow (bj.1, pool bj.2) = pointFullRow (readBlock r, a)),
        ∑ _l ∈ (inst.L bj.1 bj.2).filter (fun l =>
            readD r + (l - pointPhase (bj.1, pool bj.2) + pointPhase (readBlock r, a)) =
              inst.T (readI r) bj.2),
          ((1 : ℤ), (bj.2.val : ℤ)) := by
  dsimp only
  set x := srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase
    leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT
  let Q := 2 ^ w
  have hQ_pos : 0 < Q := Nat.two_pow_pos w
  have hxCU_pos : 0 < x.nCU := hnCU_pos
  set pR := (readBlock r, a)
  set bin := pointBin pR; set row := pointFullRow pR
  set ac := row.val / x.nCU; set cu := row.val % x.nCU
  set pos := ((((readI r).val * x.nAC + ac) * x.nACU + bin.val) * x.nCU + cu) * (4 * Q - 1)
  set target := (readD r + pointPhase pR).val
  have htarget_lt : target < Q := ZMod.val_lt _
  have hi_lt : (readI r).val < x.nBC := lt_of_lt_of_le (readI r).isLt hnI
  have hbin_lt : bin.val < x.nACU := lt_of_lt_of_le bin.isLt hnBin
  have hac_lt : ac < x.nAC := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_of_lt_of_le row.isLt hnRow)
  have hcu_lt : cu < x.nCU := Nat.mod_lt _ hxCU_pos
  have hflat_lt : (((readI r).val * x.nAC + ac) * x.nACU + bin.val) * x.nCU + cu <
      x.nBC * x.nAC * x.nACU * x.nCU := by
    have h1 : (readI r).val * x.nAC + ac < x.nBC * x.nAC := by have := Nat.mul_le_mul_right x.nAC hi_lt; rw [Nat.succ_mul] at this; omega
    have h2 : ((readI r).val * x.nAC + ac) * x.nACU + bin.val < x.nBC * x.nAC * x.nACU := by
      have := Nat.mul_le_mul_right x.nACU h1; rw [Nat.succ_mul] at this; omega
    have h3 := Nat.mul_le_mul_right x.nCU h2; rw [Nat.succ_mul] at h3; omega
  have h2L : 2 * x.L - 1 = 4 * Q - 1 := by simp [x, srCyclicMenuIncInstMasked, Q]; omega
  have hgetZ : ∀ e' < 4 * Q - 1,
      (incProdList x).getD (pos + e') 0 = incProdCoeff x (readI r).val ac bin.val cu e' := by
    intro e' he'
    have hlenZ : x.lenZ = x.nBC * x.nAC * x.nACU * x.nCU * (4 * Q - 1) := by simp [IncProdInst.lenZ, h2L]
    have hk_lt : pos + e' < x.lenZ := by
      rw [hlenZ]; have := Nat.mul_le_mul_right (4 * Q - 1) hflat_lt; rw [Nat.succ_mul] at this; omega
    have hm : (pos + e') % (4 * Q - 1) = e' := by dsimp only [pos]; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he']
    have hd : (pos + e') / (4 * Q - 1) = (((readI r).val * x.nAC + ac) * x.nACU + bin.val) * x.nCU + cu := by
      dsimp only [pos]; rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt he', add_zero]
    have hmCU : ((((readI r).val * x.nAC + ac) * x.nACU + bin.val) * x.nCU + cu) % x.nCU = cu := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hcu_lt]
    have hdCU : ((((readI r).val * x.nAC + ac) * x.nACU + bin.val) * x.nCU + cu) / x.nCU =
        ((readI r).val * x.nAC + ac) * x.nACU + bin.val := by
      rw [mul_comm, Nat.mul_add_div hxCU_pos, Nat.div_eq_of_lt hcu_lt, add_zero]
    have hmACU : (((readI r).val * x.nAC + ac) * x.nACU + bin.val) % x.nACU = bin.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hbin_lt]
    have hdACU : (((readI r).val * x.nAC + ac) * x.nACU + bin.val) / x.nACU = (readI r).val * x.nAC + ac := by
      rw [mul_comm, Nat.mul_add_div (by omega : 0 < x.nACU), Nat.div_eq_of_lt hbin_lt, add_zero]
    have hmAC : ((readI r).val * x.nAC + ac) % x.nAC = ac := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hac_lt]
    have hdAC : ((readI r).val * x.nAC + ac) / x.nAC = (readI r).val := by
      rw [mul_comm, Nat.mul_add_div (by omega : 0 < x.nAC), Nat.div_eq_of_lt hac_lt, add_zero]
    simp only [incProdList, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk_lt,
      Option.map_some, Option.getD_some, h2L, hm, hd, hmCU, hdCU, hmACU, hdACU, hmAC, hdAC]
  unfold srCyclicRawAnswer
  dsimp only [Q, pR, bin, row, ac, cu, pos, target]
  have hL1 : ((incProdList x).getD (pos + 2 * target) 0,
              (incProdList x).getD (pos + 2 * target + 1) 0) =
      ∑ bj ∈ Finset.univ.filter (fun bj : Fin nB × Fin nJ =>
          eyMask (readI r) bj.2 = true ∧
          (inst.L bj.1 bj.2).Nonempty ∧
          pointBin (bj.1, pool bj.2) = bin ∧ pointFullRow (bj.1, pool bj.2) = row),
        ∑ _l ∈ (inst.L bj.1 bj.2).filter (fun l =>
            (-l + pointPhase (bj.1, pool bj.2)).val + (inst.T (readI r) bj.2).val = target),
          ((1 : ℤ), (bj.2.val : ℤ)) := by
    rw [hgetZ (2 * target) (by omega), show pos + 2 * target + 1 = pos + (2 * target + 1) by omega,
        hgetZ (2 * target + 1) (by omega)]
    exact srCyclicMenuIncInstMasked_coeff_eq s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase
      leftMiddle decodeMid route hdec_lm hroute_lm Bd PHI X_OUT Y_OUT Z_OUT
      hnI hnBin hnMid hnRow hnABU_pos hnCU_pos hΦ_route (readI r) bin row target (by omega)
  have hL2 : (if target + 1 < Q then
                ((incProdList x).getD (pos + 2 * (target + Q)) 0,
                 (incProdList x).getD (pos + 2 * (target + Q) + 1) 0)
              else (0, 0)) =
      ∑ bj ∈ Finset.univ.filter (fun bj : Fin nB × Fin nJ =>
          eyMask (readI r) bj.2 = true ∧
          (inst.L bj.1 bj.2).Nonempty ∧
          pointBin (bj.1, pool bj.2) = bin ∧ pointFullRow (bj.1, pool bj.2) = row),
        ∑ _l ∈ (inst.L bj.1 bj.2).filter (fun l =>
            target + 1 < Q ∧
            (-l + pointPhase (bj.1, pool bj.2)).val + (inst.T (readI r) bj.2).val = target + Q),
          ((1 : ℤ), (bj.2.val : ℤ)) := by
    split_ifs with ht2
    · rw [hgetZ (2 * (target + Q)) (by omega),
          show pos + 2 * (target + Q) + 1 = pos + (2 * (target + Q) + 1) by omega,
          hgetZ (2 * (target + Q) + 1) (by omega)]
      have hc := srCyclicMenuIncInstMasked_coeff_eq s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase
        leftMiddle decodeMid route hdec_lm hroute_lm Bd PHI X_OUT Y_OUT Z_OUT
        hnI hnBin hnMid hnRow hnABU_pos hnCU_pos hΦ_route (readI r) bin row (target + Q) (by omega)
      rw [hc]
      refine Finset.sum_congr rfl fun bj _ => Finset.sum_congr ?_ fun _ _ => rfl
      ext l; simp [ht2]
    · symm; refine Finset.sum_eq_zero fun bj _ => Finset.sum_eq_zero fun l hl => ?_
      exact absurd (Finset.mem_filter.mp hl).2.1 ht2
  rw [hL1, hL2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun bj _ => ?_
  rw [← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext l; simp only [Finset.mem_union, Finset.mem_filter]
    have hiff : (-l + pointPhase (bj.1, pool bj.2)) + inst.T (readI r) bj.2 = readD r + pointPhase pR ↔
        readD r + (l - pointPhase (bj.1, pool bj.2) + pointPhase pR) = inst.T (readI r) bj.2 := by
      constructor <;> intro h
      · calc readD r + (l - pointPhase (bj.1, pool bj.2) + pointPhase pR)
            = (readD r + pointPhase pR) - (-l + pointPhase (bj.1, pool bj.2)) := by abel
          _ = inst.T (readI r) bj.2 := by rw [← h]; abel
      · calc (-l + pointPhase (bj.1, pool bj.2)) + inst.T (readI r) bj.2
            = (-l + pointPhase (bj.1, pool bj.2)) + (readD r + (l - pointPhase (bj.1, pool bj.2) + pointPhase pR)) := by rw [h]
          _ = readD r + pointPhase pR := by abel
    have hlift := zmod_add_val_eq_lift (-l + pointPhase (bj.1, pool bj.2)) (inst.T (readI r) bj.2)
      (readD r + pointPhase pR)
    tauto
  · rw [Finset.disjoint_filter]; intro l _ h1 h2; omega


/-- **Deliverable 1 (Masked) — Pure-Math Cyclic-Monomial Own + Foreign Decomposition
(`srCyclicRawAnswer_eq_own_add_foreign_masked`)**:
evaluating `srCyclicMenuIncInstMasked` at `(target, target + Q)` equals:
`((bucketCount (srInstSolSetMasked ...) p r a : ℤ), (bucketSum (srInstSolSetMasked ...) p r a : ℤ)) + ∑ τ, srCyclicForeignTupleSumMasked ... τ r a`
with **ZERO `allSols` oracle** and **ZERO `RW_IN`**. -/
theorem srCyclicRawAnswer_eq_own_add_foreign_masked {nB numI nJ w nP nBin nRow nMid nR : ℕ}
    {X K U V Inv Lbl : Type*}
    [AddCommGroup X] [Fintype X] [DecidableEq X] [LinearOrder X]
    [AddCommGroup K] [Fintype K] [DecidableEq K] [LinearOrder K]
    [DecidableEq U] [LinearOrder U] [DecidableEq V] [LinearOrder V]
    [DecidableEq Inv] [DecidableEq Lbl] [Fintype Lbl]
    (s : List IncFactor × ℕ) (t : ℕ) (Φ_block : List ℤ)
    (inst : SrListInst nB numI nJ w)
    (eyMask : Fin numI → Fin nJ → Bool)
    (pool : Fin nJ → Fin nP) (p : ℕ → Fin nP) (hp : ∀ j : Fin nJ, p j.val = pool j)
    (pointBin : Fin nB × Fin nP → Fin nBin)
    (pointFullRow : Fin nB × Fin nP → Fin nRow)
    (pointPhase : Fin nB × Fin nP → ZMod (2 ^ w))
    (leftMiddle : Fin nB → Fin nJ → Fin nMid)
    (decodeMid : Fin nMid → Option (Fin nJ))
    (route : Fin nBin → Fin nMid → Option (Fin nRow))
    (hdec_lm : ∀ b j, (inst.L b j).Nonempty → decodeMid (leftMiddle b j) = some j)
    (hroute_lm : ∀ b j, (inst.L b j).Nonempty →
      route (pointBin (b, pool j)) (leftMiddle b j) = some (pointFullRow (b, pool j)))
    (readBlock : Fin nR → Fin nB) (readI : Fin nR → Fin numI) (readD : Fin nR → ZMod (2 ^ w))
    (Bd PHI X_OUT Y_OUT Z_OUT : ℕ)
    (hnI : numI ≤ (incMixDims s.1 s.2).BC ^ t)
    (hnBin : nBin ≤ (incMixDims s.1 s.2).ACU ^ t)
    (hnMid : nMid ≤ (incMixDims s.1 s.2).AB ^ t * (incMixDims s.1 s.2).ABU ^ t)
    (hnRow : nRow ≤ (incMixDims s.1 s.2).AC ^ t * (incMixDims s.1 s.2).CU ^ t)
    (hnABU_pos : 0 < (incMixDims s.1 s.2).ABU ^ t)
    (hnCU_pos : 0 < (incMixDims s.1 s.2).CU ^ t)
    (hΦ_route :
      let x := srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase
        leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT
      let nABU := (incMixDims s.1 s.2).ABU ^ t; let nCU := (incMixDims s.1 s.2).CU ^ t
      ∀ (bin : Fin nBin) (row : Fin nRow) (mid : Fin nMid),
        (route bin mid = some row → incPhi x bin.val (mid.val % nABU) (row.val % nCU) = 1) ∧
        (incPhi x bin.val (mid.val % nABU) (row.val % nCU) ≠ 0 →
          ∀ b j, (inst.L b j).Nonempty → pointBin (b, pool j) = bin → leftMiddle b j = mid →
            (pointFullRow (b, pool j)).val / nCU = row.val / nCU → pointFullRow (b, pool j) = row))
    (A : TransporterAction X K U V) (toPhys : Fin nB × Fin nP → PhysPoint Inv Lbl U V)
    (h_inj : Function.Injective toPhys)
    (h_run_iff_key : ∀ p₁ p₂,
      (pointBin p₁ = pointBin p₂ ∧ pointFullRow p₁ = pointFullRow p₂) ↔
        sameKey A (toPhys p₁) (toPhys p₂))
    (r : Fin nR) (a : Fin nP) :
    let x := srCyclicMenuIncInstMasked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase
      leftMiddle decodeMid Bd PHI X_OUT Y_OUT Z_OUT
    srCyclicRawAnswer x pointBin pointFullRow pointPhase readBlock readI readD r a =
      ((bucketCount (srInstSolSetMasked inst eyMask readBlock readI readD) p r a : ℤ),
       (bucketSum (srInstSolSetMasked inst eyMask readBlock readI readD) p r a : ℤ)) +
      ∑ τ : TransporterTuple Lbl X K,
        srCyclicForeignTupleSumMasked inst eyMask pool pointPhase readBlock readI readD A toPhys τ r a := by
  dsimp only
  rw [srCyclicRawAnswer_eq_runSum_masked s t Φ_block inst eyMask pool pointBin pointFullRow pointPhase
    leftMiddle decodeMid route hdec_lm hroute_lm readBlock readI readD Bd PHI X_OUT Y_OUT Z_OUT
    hnI hnBin hnMid hnRow hnABU_pos hnCU_pos hΦ_route r a]
  set pR := (readBlock r, a)
  set f : Fin nB × Fin nJ → ℤ × ℤ := fun bj =>
    ∑ _l ∈ (inst.L bj.1 bj.2).filter (fun l =>
        readD r + (l - pointPhase (bj.1, pool bj.2) + pointPhase pR) = inst.T (readI r) bj.2),
      ((1 : ℤ), (bj.2.val : ℤ))
  set S_run := Finset.univ.filter (fun bj : Fin nB × Fin nJ =>
    eyMask (readI r) bj.2 = true ∧
    (inst.L bj.1 bj.2).Nonempty ∧
    pointBin (bj.1, pool bj.2) = pointBin pR ∧ pointFullRow (bj.1, pool bj.2) = pointFullRow pR)
  rw [(Finset.sum_filter_add_sum_filter_not S_run
    (fun bj : Fin nB × Fin nJ => (bj.1, pool bj.2) = pR) f).symm]
  congr 1
  · have hown1 : ∑ bj ∈ S_run.filter (fun bj => (bj.1, pool bj.2) = pR), f bj =
        ∑ j ∈ Finset.univ.filter (fun j : Fin nJ =>
            pool j = a ∧ eyMask (readI r) j = true ∧
            inst.T (readI r) j - readD r ∈ inst.L (readBlock r) j),
          ((1 : ℤ), (j.val : ℤ)) := by
      have hsub : ∑ bj ∈ S_run.filter (fun bj => (bj.1, pool bj.2) = pR), f bj =
          ∑ j ∈ Finset.univ.filter (fun j : Fin nJ =>
              eyMask (readI r) j = true ∧ (inst.L (readBlock r) j).Nonempty ∧ pool j = a),
            f (readBlock r, j) := by
        refine Finset.sum_bij (fun bj _ => bj.2) ?_ ?_ ?_ ?_
        · intro bj hbj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_run, pR, Prod.mk.injEq] at hbj ⊢
          exact ⟨hbj.1.1, hbj.2.1 ▸ hbj.1.2.1, hbj.2.2⟩
        · intro bj₁ hbj₁ bj₂ hbj₂ hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_run, pR, Prod.mk.injEq] at hbj₁ hbj₂
          exact Prod.ext (hbj₁.2.1.trans hbj₂.2.1.symm) hj
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨(readBlock r, j), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1, hj.2.1, by simp [pR, hj.2.2]⟩, Prod.ext rfl hj.2.2⟩, rfl⟩
        · rintro ⟨b, j⟩ hbj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_run, pR, Prod.mk.injEq] at hbj
          rw [hbj.2.1]
      rw [hsub]
      have hterm : ∀ j : Fin nJ, pool j = a →
          f (readBlock r, j) =
            if inst.T (readI r) j - readD r ∈ inst.L (readBlock r) j then ((1 : ℤ), (j.val : ℤ)) else 0 := by
        intro j hpa; dsimp only [f, pR]; rw [hpa]
        have hfilt_eq : (inst.L (readBlock r) j).filter (fun l =>
              readD r + (l - pointPhase (readBlock r, a) + pointPhase (readBlock r, a)) = inst.T (readI r) j) =
            if inst.T (readI r) j - readD r ∈ inst.L (readBlock r) j then {inst.T (readI r) j - readD r} else ∅ := by
          split_ifs with hmem
          · ext l; simp only [Finset.mem_filter, Finset.mem_singleton, sub_add_cancel]
            exact ⟨fun ⟨_, heq⟩ => eq_sub_of_add_eq' heq, fun heq => ⟨heq ▸ hmem, by rw [heq, add_sub_cancel]⟩⟩
          · ext l; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, sub_add_cancel]
            intro hl heq; exact hmem ((eq_sub_of_add_eq' heq) ▸ hl)
        rw [hfilt_eq]; split_ifs <;> simp
      have hrew2 : ∑ j ∈ Finset.univ.filter (fun j : Fin nJ =>
              eyMask (readI r) j = true ∧ (inst.L (readBlock r) j).Nonempty ∧ pool j = a),
            f (readBlock r, j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin nJ =>
              eyMask (readI r) j = true ∧ (inst.L (readBlock r) j).Nonempty ∧ pool j = a),
            if inst.T (readI r) j - readD r ∈ inst.L (readBlock r) j then ((1 : ℤ), (j.val : ℤ)) else 0 :=
        Finset.sum_congr rfl fun j hj => hterm j (Finset.mem_filter.mp hj).2.2.2
      rw [hrew2, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨hmask, _, hpa⟩, hm⟩ => ⟨hpa, hmask, hm⟩, fun ⟨hpa, hmask, hm⟩ => ⟨⟨hmask, ⟨_, hm⟩, hpa⟩, hm⟩⟩
    rw [hown1]; unfold bucketCount bucketSum srInstSolSetMasked
    have hfilt_img :
        ((Finset.univ.filter fun j : Fin nJ =>
            eyMask (readI r) j = true ∧
            inst.T (readI r) j - readD r ∈ inst.L (readBlock r) j).image Fin.val).filter (fun u => p u = a) =
        (Finset.univ.filter fun j : Fin nJ =>
            pool j = a ∧ eyMask (readI r) j = true ∧
            inst.T (readI r) j - readD r ∈ inst.L (readBlock r) j).image Fin.val := by
      ext u; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, ⟨hmask, hj⟩, rfl⟩, hpu⟩; exact ⟨j, ⟨(hp j).symm.trans hpu, hmask, hj⟩, rfl⟩
      · rintro ⟨j, ⟨hpa, hmask, hj⟩, rfl⟩; exact ⟨⟨j, ⟨hmask, hj⟩, rfl⟩, (hp j).trans hpa⟩
    rw [hfilt_img, Finset.card_image_of_injective _ Fin.val_injective,
        Finset.sum_image (fun _ _ _ _ h => Fin.val_injective h)]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  · unfold srCyclicForeignTupleSumMasked
    calc
      ∑ bj ∈ S_run.filter (fun bj => ¬ (bj.1, pool bj.2) = pR), f bj
          = ∑ bj ∈ S_run.filter (fun bj => ¬ (bj.1, pool bj.2) = pR),
              ∑ τ : TransporterTuple Lbl X K,
                if accepts A τ (toPhys (bj.1, pool bj.2)) (toPhys pR) then f bj else 0 := by
            refine Finset.sum_congr rfl fun bj hbj => ?_
            have h1 := Finset.mem_filter.mp hbj; have h2 := (Finset.mem_filter.mp h1.1).2
            have hfp : isForeignPair A (toPhys (bj.1, pool bj.2)) (toPhys pR) :=
              ⟨(h_run_iff_key _ _).mp h2.2.2, fun h => h1.2 (h_inj h)⟩
            rcases (isForeignPair_iff_existsUnique_accepts A _ _).mp hfp with ⟨τ₀, hτ₀, huniq⟩
            rw [Finset.sum_eq_single τ₀]
            · simp [hτ₀]
            · intro τ _ hne; simp [show ¬ accepts A τ _ _ from fun h => hne (huniq τ h)]
            · intro hnot; exact absurd (Finset.mem_univ τ₀) hnot
      _ = ∑ τ : TransporterTuple Lbl X K,
            ∑ bj ∈ S_run.filter (fun bj => ¬ (bj.1, pool bj.2) = pR),
              if accepts A τ (toPhys (bj.1, pool bj.2)) (toPhys pR) then f bj else 0 := Finset.sum_comm
      _ = ∑ τ : TransporterTuple Lbl X K,
            ∑ bj ∈ Finset.univ.filter (fun bj : Fin nB × Fin nJ =>
                eyMask (readI r) bj.2 = true ∧
                (inst.L bj.1 bj.2).Nonempty ∧ accepts A τ (toPhys (bj.1, pool bj.2)) (toPhys pR)),
              f bj := by
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
            ext bj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_run]
            exact ⟨fun h => ⟨h.1.1.1, h.1.1.2.1, h.2⟩, fun h =>
              let hfp := accepts_imp_isForeignPair A h.2.2
              ⟨⟨⟨h.1, h.2.1, (h_run_iff_key _ _).mpr hfp.1⟩, fun he => hfp.2 (congrArg toPhys he)⟩, h.2.2⟩⟩


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows Concrete Per-Cut Parameter Sizing & Dimension Bounds (`ModSrPerCutParamsSub`)

1.
2. **Exact Dimension Bounds (`srPerCutParams_dims_ok`)**:
   Proves for all sufficiently large `n ≥ N₀` (with `n^srP ≤ q ≤ 4 * n^srP` and
   `K ≤ (κ + 1) * n^(1 - srP) * (log n + 1)^κ`) and `M ≥ 50`:
   - `2^B + N / nS ≤ nP_phys`
   - `nBin ≤ d.ACU ^ t`
   - `nMid ≤ d.AB ^ t * d.ABU ^ t`
   - `nRow ≤ d.AC ^ t * d.CU ^ t`
   - `R * nP_phys ≤ d.BC ^ t`
   where `d = incMixDims s.1 s.2` for `s = ([.sparse srPrimaryAxes 1], M) ∈ srAllContactMenu [M]`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Filter

/-! ## 1. Exact Rational Bounds on `srPrimaryAxes` & Menu Membership -/





/-! ## 2. Concrete Per-Cut Parameters (`SrPerCutParams`, `srComputePerCutParams`) -/

/-- Concrete per-cut parameter bundle at sub-block scale `N = srSubN n` for the primary
mask-section layout (`ModSrRuntimeLayoutBuild`) and `incProdTask` menu call `srPrimaryAxes`. -/
structure SrPerCutParams where
  n       : ℕ
  q       : ℕ
  K       : ℕ
  M       : ℕ
  N       : ℕ
  nA      : ℕ
  nB_orb  : ℕ
  qX      : ℕ
  qK      : ℕ
  numI    : ℕ
  nS      : ℕ
  nABU    : ℕ
  qPh     : ℕ
  B       : ℕ
  nP_phys : ℕ
  nBin    : ℕ
  nMid    : ℕ
  nRow    : ℕ
  R       : ℕ
  L_bits  : ℕ
  nRounds : ℕ
  s       : List IncFactor × ℕ
  t       : ℕ




/-! ## 3. Asymptotic Helpers (Polylog vs `rpow`, `ShareDims.ofAxes` Lower Bounds) -/








/-! ## 4. Exact Dimension Bounds (`srPerCutParams_dims_ok`) -/


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows Layer Glue Subroutines (`ModSrLayerGlueSub`)

1. **Determinism & Conjunction (`srExec_det`, `srEnds_conj`)**:
   Big-step determinism of `Light.Exec` and conjunction of `Light.Ends` specifications.
2. **6-Arg Multi-Phase Adapter (`srMultiPhase6Body` + `srMultiPhase6_ends`)**:
   Bridges `srNonRootLayerBody`'s 6-arg `iRotPhase`/`iTestPhase` slots (`[V, Q, m, TESTS_DESC,
   PHASE_OUT, BUF]`) to `srMultiPhaseBody`'s 7-arg convention (`arg 4 = 0`).
3.
4. **Dynamic 67-Word `NDESC` Builder (`srWriteNonRootDescBody` + `srWriteNonRootDesc_ends`)**:
   Copies a 67-word non-root layer descriptor from `DESC_TAB[67 * idx .. 67 * idx + 66]` into
   `NDESC[0..66]` in `O(1)` (`≤ 1800`) steps, preserving all memory outside `[NDESC, NDESC + 67)`.
5. **Frame Preservation for `srReduceOrderBody` (`srReduceOrder_pres`, `srReduceOrder_ends_pres`)**:
   Augments `srReduceOrder_ends` with preservation of all memory outside its 5 output/scratch
   arrays (`T_OUT`, `ED_OUT`, `L_OFF_OUT`, `L_VAL_OUT`, `SEEN`).
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Light-RAM Determinism & Conjunction (`srExec_det`, `srEnds_conj`) -/



/-! ## 2. 6-Arg Adapter for `srMultiPhaseBody` (`srMultiPhase6Body`) -/




/-! ## 3. `iRecov` 5-Arg Adapter (`srRecovAdapterBody` + `srRecovAdapter_ends`) -/

/-- Stride of the recovery context block `RECOV_CTX` (17 words: `0..15` are the 16 arguments of
`srOracleFreeRecoveryLoopBody`, and word `16` stores `READ_TAB` metadata). -/
def srRecovCtxStride : ℕ := 17




/-- Extract the 16-word argument list for `srOracleFreeRecoveryLoopBody` from a 17-word
recovery context `ctx : Fin srRecovCtxStride → ℤ`. -/
def srRecovCtxSlice (ctx : Fin srRecovCtxStride → ℤ) : List ℤ :=
  (List.range 16).map fun j => if hj : j < srRecovCtxStride then ctx ⟨j, hj⟩ else 0



/-- Pure candidate list obtained by expanding `known : List (Fin R × ℕ)` through
`readTriple : Fin R → Fin numR × Fin numI × ZMod (2 ^ w)` (with `u < numJ` for `(r, u) ∈ known`). -/
def srExpandKnown {numR numI numJ w R : ℕ}
    (readTriple : Fin R → Fin numR × Fin numI × ZMod (2 ^ w))
    (known : List (Fin R × ℕ))
    (hlt : ∀ q ∈ known, q.2 < numJ) :
    List (Fin numR × Fin numI × ZMod (2 ^ w) × Fin numJ) :=
  known.attach.map fun ⟨q, hq⟩ =>
    let t := readTriple q.1
    (t.1, t.2.1, t.2.2, ⟨q.2, hlt q hq⟩)





/-! ## 4. Frame Preservation for `srReduceOrderBody` (`srReduceOrder_ends_pres`) -/



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows Complete Light-RAM Layer & Family Glue (`ModSrLayerGlue`)

1. **Dynamic 67-Word `NDESC` Builder (`srWriteNonRootDescBody` + `srWriteNonRootDesc_ends`)**:
   Copies a 67-word non-root descriptor from `DESC_TAB[67 * idx .. 67 * idx + 66]` into
   `NDESC[0..66]` in `O(1)` (`1800`) steps, preserving all memory outside `[NDESC, NDESC + 67)`.
2. **Concrete `SrNonRootLayerSpec` Discharger (`SrNonRootConcreteInput` +
   `srDischargeNonRootLayerSpec` + `srNonRootLayer_concrete_ends`)**:
   Discharges all 9 stage contracts (`hHist .. hRecov`) of `SrNonRootLayerSpec` from the verified
   Light-RAM subroutines (`iDenseMM`, `srDyadicBandBody`, `srTwoCapPackBody`, `srMultiPhase6Body`,
   `srCyclicBalanceBody`, `srRowSplitBody`, `srReduceOrderBody`, `srMultiPhase6Body`,
   `srRecovAdapterBody`), yielding exact duplicate-free `srListSols inst` recovery via
   `srNonRootLayer_ends`.
3. **Dyadic-Band / Batch Loop (`srBatchBandLoopBody` + `srBatchBandLoop_ends`)**:
   Loops `srNonRootLayerBody` over all dyadic bands `b = 0..maxB` (from `srDyadicBandBody`) and
   all `B` batches per non-empty band (from `srTwoCapPackBody`), dynamically building each
   67-word `NDESC` via `srWriteNonRootDescBody` and accumulating exact solution counts.
4.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Dynamic 67-Word `NDESC` Builder (`srWriteNonRootDescBody`) -/

/-- **Dynamic 67-Word `NDESC` Builder (`srWriteNonRootDescBody`)**:
copies the 67-word non-root layer descriptor for linear batch index `idx` from
`DESC_TAB[67 * idx .. 67 * idx + 66]` into `NDESC[0..66]`, returning `NDESC` in `v 0`.
Args (`0..2`): `0: DESC_TAB`, `1: idx`, `2: NDESC`. Scratch: `3: srcBase`, `4: j`. -/
def srWriteNonRootDescBody : Stmt :=
  .set 3 (v 0 +' k srNonRootDescStride *' v 1) ;;
  .set 4 (k 0) ;;
  .while (v 4 <' k srNonRootDescStride)
    (.store (v 2 +' v 4) (M (v 3 +' v 4)) ;;
     .set 4 (v 4 +' k 1)) ;;
  .set 0 (v 2)



/-! ## 2. Concrete `SrNonRootLayerSpec` Discharger (`srDischargeNonRootLayerSpec`) -/

structure SrNonRootConcreteInput (lim : Limits) (Prog : Program)
    (dp iDenseMM iMultiPhase iRecovLoop : ℕ)
    {numR numI numJ w' w : ℕ} (hw : w' ≤ w)
    (inst : SrListInst numR numI numJ w) (NDESC : ℕ) (μ : ℕ → ℤ) where
  (tHist tRecovLoop : ℕ)
  (nReqs maxB DEG BAND BAND_CNT : ℕ)
  deg : ℕ → ℕ
  (rowCap reqCap ROW_REQS ROW_GRP GRP_OFF : ℕ)
  rowReqs : ℕ → ℕ
  (rotV rotQ rotM ROT_DESC ROT_OUT ROT_BUF : ℕ)
  [hRotQ_nz : NeZero rotQ]
  rotEb : Fin rotM → ℕ
  rotTests : (b : Fin rotM) → Fin (rotEb b) → PhaseEdge rotV rotQ
  (nItems mBal WT BUCKET_OF LOAD : ℕ)
  wt : ℕ → ℕ
  (capSplit ORIG_ROW NEW_L_OFF MOD_TAB T_OUT ED_OUT L_OFF_OUT L_VAL_OUT SEEN : ℕ)
  (testV testQ testM TEST_DESC TEST_OUT TEST_BUF : ℕ)
  [hTestQ_nz : NeZero testQ]
  testEb : Fin testM → ℕ
  testTests : (b : Fin testM) → Fin (testEb b) → PhaseEdge testV testQ
  (R nKnown RECOV_CTX KNOWN READ_TAB CANDS POW2 SOLS_OUT : ℕ)
  recovCtx : Fin srRecovCtxStride → ℤ
  allSols : Fin R → Finset ℕ
  readTriple : Fin R → Fin numR × Fin numI × ZMod (2 ^ w)
  desc : Fin srNonRootDescStride → ℤ
  hdesc_sp : NDESC + srNonRootDescStride ≤ lim.space
  hdesc_mem : ∀ j : Fin srNonRootDescStride, μ (NDESC + j.val) = desc j
  Keep : (ℕ → ℤ) → Prop
  hKeep_ndesc : ∀ μ', Keep μ' → ∀ j : Fin srNonRootDescStride, μ' (NDESC + j.val) = desc j
  hKeep_csr : ∀ μ', Keep μ' → SrListCsr inst μ'
  hKeep_rotIn : ∀ μ', Keep μ' → SrMultiPhaseInput μ' rotV rotQ rotM ROT_DESC ROT_OUT ROT_BUF rotTests
  hKeep_testIn : ∀ μ', Keep μ' → SrMultiPhaseInput μ' testV testQ testM TEST_DESC TEST_OUT TEST_BUF testTests
  hKeep_deg : ∀ μ', Keep μ' → ∀ r < nReqs, μ' (DEG + r) = (deg r : ℤ)
  hKeep_reqs : ∀ μ', Keep μ' → ∀ row < numR, μ' (ROW_REQS + row) = (rowReqs row : ℤ)
  hKeep_wt : ∀ μ', Keep μ' → ∀ idx < nItems, μ' (WT + idx) = (wt idx : ℤ)
  hKeep_mod : ∀ μ', Keep μ' → ∀ x < 2 ^ w, μ' (MOD_TAB + x) = ((x % 2 ^ w' : ℕ) : ℤ)
  hKeep_seen : ∀ μ', Keep μ' → ∀ r < 2 ^ w', μ' (SEEN + r) = 0
  hKeep_lv : ∀ μ' (hK : Keep μ'), ∀ p < (hKeep_csr μ' hK).lOff (numR * numJ),
    0 ≤ μ' ((hKeep_csr μ' hK).L_VAL + p) ∧ (μ' ((hKeep_csr μ' hK).L_VAL + p)).toNat < 2 ^ w
  hKeep_ctx : ∀ μ', Keep μ' → ∀ j : Fin srRecovCtxStride, μ' (RECOV_CTX + j.val) = recovCtx j
  hHist : Meets lim Prog iDenseMM (dp + 1) (srDescSlice desc 0 6) μ tHist fun _ μ1 => Keep μ1
  hKeep_band : ∀ μ1 μ2, Keep μ1 → (∀ a, (a < BAND ∨ BAND + nReqs ≤ a) → (a < BAND_CNT ∨ BAND_CNT + maxB + 1 ≤ a) → μ2 a = μ1 a) → Keep μ2
  hKeep_pack : ∀ μ2 μ3, Keep μ2 → (∀ a, (a < ROW_GRP ∨ ROW_GRP + numR ≤ a) → (a < GRP_OFF ∨ GRP_OFF + numR + 1 ≤ a) → μ3 a = μ2 a) → Keep μ3
  hKeep_rot : ∀ μ3 μ4, Keep μ3 → (∀ a, (a < ROT_OUT ∨ ROT_OUT + rotV ≤ a) → (a < ROT_BUF ∨ ROT_BUF + rotQ ≤ a) → μ4 a = μ3 a) → Keep μ4
  hKeep_bal : ∀ μ4 μ5, Keep μ4 → (∀ a, (a < BUCKET_OF ∨ BUCKET_OF + nItems ≤ a) → (a < LOAD ∨ LOAD + mBal ≤ a) → μ5 a = μ4 a) → Keep μ5
  hKeep_split : ∀ μ5 μ6 (hK : Keep μ5),
    (∀ a, (a < ORIG_ROW ∨ ORIG_ROW + (numR * numJ + (hKeep_csr μ5 hK).lOff (numR * numJ)) ≤ a) →
          (a < NEW_L_OFF ∨ NEW_L_OFF + (numR * numJ + (hKeep_csr μ5 hK).lOff (numR * numJ)) + 1 ≤ a) → μ6 a = μ5 a) → Keep μ6
  hKeep_red : ∀ μ6 μ7 (hK : Keep μ6),
    (∀ a, ¬ ((T_OUT ≤ a ∧ a < T_OUT + numI * numJ) ∨ (ED_OUT ≤ a ∧ a < ED_OUT + (hKeep_csr μ6 hK).eOff numR) ∨
             (L_OFF_OUT ≤ a ∧ a < L_OFF_OUT + numR * numJ + 1) ∨
             (L_VAL_OUT ≤ a ∧ a < L_VAL_OUT + (hKeep_csr μ6 hK).lOff (numR * numJ)) ∨
             (SEEN ≤ a ∧ a < SEEN + 2 ^ w')) → μ7 a = μ6 a) → Keep μ7
  hKeep_test : ∀ μ7 μ8, Keep μ7 → (∀ a, (a < TEST_OUT ∨ TEST_OUT + testV ≤ a) → (a < TEST_BUF ∨ TEST_BUF + testQ ≤ a) → μ8 a = μ7 a) → Keep μ8
  hKeep_cands : ∀ μa μb, Keep μa → (∀ a, a < CANDS ∨ CANDS + 4 * nKnown ≤ a → μb a = μa a) → Keep μb
  hSlice_band : srDescSlice desc 6 5 = [(nReqs : ℤ), maxB, DEG, BAND, BAND_CNT]
  hSlice_pack : srDescSlice desc 11 6 = [(numR : ℤ), rowCap, reqCap, ROW_REQS, ROW_GRP, GRP_OFF]
  hSlice_rot : srDescSlice desc 17 6 = [(rotV : ℤ), rotQ, rotM, ROT_DESC, ROT_OUT, ROT_BUF]
  hSlice_bal : srDescSlice desc 23 5 = [(nItems : ℤ), mBal, WT, BUCKET_OF, LOAD]
  hSlice_split : ∀ μ' (hK : Keep μ'), srDescSlice desc 28 5 = [((numR * numJ : ℕ) : ℤ), capSplit, (hKeep_csr μ' hK).L_OFF, ORIG_ROW, NEW_L_OFF]
  hSlice_red : ∀ μ' (hK : Keep μ'), let csr := hKeep_csr μ' hK
    srDescSlice desc 33 14 = [((numI * numJ : ℕ) : ℤ), csr.eOff numR, ((numR * numJ : ℕ) : ℤ), (2 ^ w' : ℕ),
      MOD_TAB, csr.T_TAB, T_OUT, csr.E_D, ED_OUT, csr.L_OFF, csr.L_VAL, L_OFF_OUT, L_VAL_OUT, SEEN]
  hSlice_test : srDescSlice desc 47 6 = [(testV : ℤ), testQ, testM, TEST_DESC, TEST_OUT, TEST_BUF]
  hSlice_recov : srDescSlice desc 53 5 = [(RECOV_CTX : ℤ), KNOWN, READ_TAB, CANDS, R]
  hSlice_lift : ∀ μ' (hK : Keep μ'), let csr := hKeep_csr μ' hK
    srDescSlice desc 58 9 = [(numJ : ℤ), (2 ^ w : ℕ), (w + 1 : ℕ), csr.T_TAB, csr.L_OFF, csr.L_VAL, POW2, CANDS, SOLS_OUT]
  hdeg_lt : ∀ r < nReqs, deg r < 2 ^ maxB
  hpos_caps : 0 < rowCap ∧ 0 < reqCap ∧ 0 < mBal ∧ 0 < capSplit
  hsp_base :
    DEG + nReqs ≤ lim.space ∧ BAND + nReqs ≤ lim.space ∧ BAND_CNT + maxB + 1 ≤ lim.space ∧
    ROW_REQS + numR ≤ lim.space ∧ ROW_GRP + numR ≤ lim.space ∧ GRP_OFF + numR + 1 ≤ lim.space ∧
    ROT_DESC + 4 * rotM ≤ lim.space ∧ ROT_OUT + rotV ≤ lim.space ∧ ROT_BUF + rotQ ≤ lim.space ∧
    WT + nItems ≤ lim.space ∧ BUCKET_OF + nItems ≤ lim.space ∧ LOAD + mBal ≤ lim.space ∧
    MOD_TAB + 2 ^ w ≤ lim.space ∧ T_OUT + numI * numJ ≤ lim.space ∧ SEEN + 2 ^ w' ≤ lim.space ∧
    TEST_DESC + 4 * testM ≤ lim.space ∧ TEST_OUT + testV ≤ lim.space ∧ TEST_BUF + testQ ≤ lim.space ∧
    RECOV_CTX + srRecovCtxStride ≤ lim.space ∧ KNOWN + 2 * nKnown ≤ lim.space ∧
    READ_TAB + 3 * R ≤ lim.space ∧ CANDS + 4 * nKnown ≤ lim.space ∧
    POW2 + (w + 1) ≤ lim.space ∧ SOLS_OUT + 5 * nKnown ≤ lim.space
  hsp_csr : ∀ μ' (hK : Keep μ'),
    let csr := hKeep_csr μ' hK
    csr.T_TAB + numI * numJ ≤ lim.space ∧
    csr.E_D + csr.eOff numR ≤ lim.space ∧ ED_OUT + csr.eOff numR ≤ lim.space ∧
    csr.L_OFF + numR * numJ + 1 ≤ lim.space ∧
    csr.L_VAL + csr.lOff (numR * numJ) + 2 ^ (w + 1) ≤ lim.space ∧
    L_OFF_OUT + numR * numJ + 1 ≤ lim.space ∧ L_VAL_OUT + csr.lOff (numR * numJ) ≤ lim.space ∧
    ORIG_ROW + (numR * numJ + csr.lOff (numR * numJ)) ≤ lim.space ∧
    NEW_L_OFF + (numR * numJ + csr.lOff (numR * numJ)) + 1 ≤ lim.space ∧
    ((csr.lOff (numR * numJ) + capSplit : ℕ) : ℤ) ≤ lim.word
  hsp_phase : ∀ μ' (hK : Keep μ'),
    (∀ b : Fin rotM, (hKeep_rotIn μ' hK).OFF b + rotV + 1 ≤ lim.space ∧
      (hKeep_rotIn μ' hK).EDG b + 2 * rotEb b ≤ lim.space ∧
      (hKeep_rotIn μ' hK).COST b + rotEb b * rotQ ≤ lim.space) ∧
    (∀ b : Fin testM, (hKeep_testIn μ' hK).OFF b + testV + 1 ≤ lim.space ∧
      (hKeep_testIn μ' hK).EDG b + 2 * testEb b ≤ lim.space ∧
      (hKeep_testIn μ' hK).COST b + testEb b * testQ ≤ lim.space)
  hwords :
    ((2 ^ (maxB + 1) : ℕ) : ℤ) ≤ lim.word ∧
    ((∑ row ∈ Finset.range numR, rowReqs row : ℕ) : ℤ) ≤ lim.word ∧
    (2 * rotQ : ℤ) ≤ lim.word ∧ (phaseTableSum (multiTestCombinedEdges rotTests) : ℤ) ≤ lim.word ∧
    ((∑ idx ∈ Finset.range nItems, wt idx : ℕ) : ℤ) ≤ lim.word ∧
    (2 * testQ : ℤ) ≤ lim.word ∧ (phaseTableSum (multiTestCombinedEdges testTests) : ℤ) ≤ lim.word
  hdisj_base :
    (DEG + nReqs ≤ BAND ∨ BAND + nReqs ≤ DEG) ∧ (DEG + nReqs ≤ BAND_CNT ∨ BAND_CNT + maxB + 1 ≤ DEG) ∧
    (BAND + nReqs ≤ BAND_CNT ∨ BAND_CNT + maxB + 1 ≤ BAND) ∧ (ROW_REQS + numR ≤ ROW_GRP ∨ ROW_GRP + numR ≤ ROW_REQS) ∧
    (ROW_REQS + numR ≤ GRP_OFF ∨ GRP_OFF + numR + 1 ≤ ROW_REQS) ∧ (ROW_GRP + numR ≤ GRP_OFF ∨ GRP_OFF + numR + 1 ≤ ROW_GRP) ∧
    (ROT_OUT + rotV ≤ ROT_BUF ∨ ROT_BUF + rotQ ≤ ROT_OUT) ∧ (WT + nItems ≤ BUCKET_OF ∨ BUCKET_OF + nItems ≤ WT) ∧
    (WT + nItems ≤ LOAD ∨ LOAD + mBal ≤ WT) ∧ (BUCKET_OF + nItems ≤ LOAD ∨ LOAD + mBal ≤ BUCKET_OF) ∧
    (TEST_OUT + testV ≤ TEST_BUF ∨ TEST_BUF + testQ ≤ TEST_OUT) ∧
    (CANDS + 4 * nKnown ≤ KNOWN ∨ KNOWN + 2 * nKnown ≤ CANDS) ∧ (CANDS + 4 * nKnown ≤ READ_TAB ∨ READ_TAB + 3 * R ≤ CANDS)
  hdisj_csr : ∀ μ' (hK : Keep μ'), let csr := hKeep_csr μ' hK
    (csr.L_OFF + numR * numJ + 1 ≤ ORIG_ROW ∨ ORIG_ROW + (numR * numJ + csr.lOff (numR * numJ)) ≤ csr.L_OFF) ∧
    (csr.L_OFF + numR * numJ + 1 ≤ NEW_L_OFF ∨ NEW_L_OFF + (numR * numJ + csr.lOff (numR * numJ)) + 1 ≤ csr.L_OFF) ∧
    (ORIG_ROW + (numR * numJ + csr.lOff (numR * numJ)) ≤ NEW_L_OFF ∨ NEW_L_OFF + (numR * numJ + csr.lOff (numR * numJ)) + 1 ≤ ORIG_ROW) ∧
    (let inR (a : ℕ) := (csr.T_TAB ≤ a ∧ a < csr.T_TAB + numI * numJ) ∨ (csr.E_D ≤ a ∧ a < csr.E_D + csr.eOff numR) ∨
        (csr.L_OFF ≤ a ∧ a < csr.L_OFF + numR * numJ + 1) ∨ (csr.L_VAL ≤ a ∧ a < csr.L_VAL + csr.lOff (numR * numJ)) ∨ (MOD_TAB ≤ a ∧ a < MOD_TAB + 2 ^ w)
     let rT (a : ℕ) := T_OUT ≤ a ∧ a < T_OUT + numI * numJ; let rE (a : ℕ) := ED_OUT ≤ a ∧ a < ED_OUT + csr.eOff numR
     let rLo (a : ℕ) := L_OFF_OUT ≤ a ∧ a < L_OFF_OUT + numR * numJ + 1; let rLv (a : ℕ) := L_VAL_OUT ≤ a ∧ a < L_VAL_OUT + csr.lOff (numR * numJ)
     let rS (a : ℕ) := SEEN ≤ a ∧ a < SEEN + 2 ^ w'
     ∀ a, ¬ (inR a ∧ (rT a ∨ rE a ∨ rLo a ∨ rLv a ∨ rS a)) ∧ ¬ (rT a ∧ (rE a ∨ rLo a ∨ rLv a ∨ rS a)) ∧
          ¬ (rE a ∧ (rLo a ∨ rLv a ∨ rS a)) ∧ ¬ (rLo a ∧ (rLv a ∨ rS a)) ∧ ¬ (rLv a ∧ rS a)) ∧
    (∀ a, POW2 ≤ a → a < POW2 + (w + 1) → (a < csr.T_TAB ∨ csr.T_TAB + numI * numJ ≤ a) ∧
      (a < csr.L_OFF ∨ csr.L_OFF + numR * numJ + 1 ≤ a) ∧ (a < csr.L_VAL ∨ csr.L_VAL + csr.lOff (numR * numJ) ≤ a) ∧
      (a < CANDS ∨ CANDS + 4 * nKnown ≤ a) ∧ (a < SOLS_OUT ∨ SOLS_OUT + 5 * nKnown ≤ a)) ∧
    (∀ a, SOLS_OUT ≤ a → a < SOLS_OUT + 5 * nKnown → (a < csr.T_TAB ∨ csr.T_TAB + numI * numJ ≤ a) ∧
      (a < csr.L_OFF ∨ csr.L_OFF + numR * numJ + 1 ≤ a) ∧ (a < csr.L_VAL ∨ csr.L_VAL + csr.lOff (numR * numJ) ≤ a) ∧
      (a < CANDS ∨ CANDS + 4 * nKnown ≤ a))
  hinj_rt : Function.Injective readTriple
  hread_E : ∀ r : Fin R, (readTriple r).2.2 ∈ inst.E (readTriple r).1 (readTriple r).2.1
  hsols_lt : ∀ (r : Fin R) (u : ℕ), u ∈ allSols r → u < numJ
  hsols_cov : ∀ s ∈ srListSols inst, ∃ r : Fin R, readTriple r = (s.v, s.i, s.d) ∧ s.j.val ∈ allSols r
  hRecovLoop : ∀ μ8, Keep μ8 →
    Meets lim Prog iRecovLoop (dp + 2) (srRecovCtxSlice recovCtx) μ8 tRecovLoop fun res μ9 =>
      Keep μ9 ∧ (∀ r : Fin R, μ9 (READ_TAB + 3 * r.val) = ((readTriple r).1.val : ℤ) ∧
        μ9 (READ_TAB + 3 * r.val + 1) = ((readTriple r).2.1.val : ℤ) ∧ μ9 (READ_TAB + 3 * r.val + 2) = ((readTriple r).2.2.val : ℤ)) ∧
      ∃ known : List (Fin R × ℕ), known.Nodup ∧ (∀ (r : Fin R) (u : ℕ), (r, u) ∈ known ↔ u ∈ allSols r) ∧
        known.length = nKnown ∧ res = (nKnown : ℤ) ∧
        (∀ j (hj : j < known.length), μ9 (KNOWN + 2 * j) = ((known[j]'hj).1.val : ℤ) ∧ μ9 (KNOWN + 2 * j + 1) = ((known[j]'hj).2 : ℤ))
  (tSplitBound tRedBound : ℕ)
  htSplit_ge : ∀ μ' (hK : Keep μ'), srRowSplitSteps (numR * numJ) ((hKeep_csr μ' hK).lOff (numR * numJ)) ≤ tSplitBound
  htRed_ge : ∀ μ' (hK : Keep μ'), srReduceOrderSteps (numI * numJ) ((hKeep_csr μ' hK).eOff numR) (numR * numJ) ((hKeep_csr μ' hK).lOff (numR * numJ)) ≤ tRedBound
  cands : List (Fin numR × Fin numI × ZMod (2 ^ w) × Fin numJ)
  hcands_eq : ∀ known (hlt : ∀ q ∈ known, q.2 < numJ), known.Nodup → (∀ (r : Fin R) (u : ℕ), (r, u) ∈ known ↔ u ∈ allSols r) →
    known.length = nKnown → srExpandKnown readTriple known hlt = cands



/-! ## 3. Dyadic-Band / Batch Loop (`srBatchBandLoopBody` + `srBatchBandLoop_ends`) -/






/-! ## 4. Concrete 6 Family Handlers (`srFamHandlerBody` & `srFamilyDispatch_concrete_ends`) -/

/-- Exact duplicate-free `srListSols inst` emission postcondition for `SOLS_OUT`. -/
abbrev SrSolPost {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w) (SOLS_OUT : ℕ)
    (res : ℤ) (μ' : ℕ → ℤ) : Prop :=
  ∃ outList : List (SrSol numR numI numJ w),
    outList.Nodup ∧ outList.toFinset = srListSols inst ∧
    res = (outList.length : ℤ) ∧ Seg μ' SOLS_OUT (outList.flatMap srSolWords)







end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows Concrete Mask-Section `TransporterAction` & Pure-Math Layout (`ModSrRuntimeLayoutSub`)

1. **Concrete Mask-Section `TransporterAction` (`srMaskAction`)**:
   Additive coset-fiber action `(x, k) · (u, v)` on `Fin (nA * (qX + 1)) × Fin (nB_orb * (qK + 1))`
   with exact closed-form `canonA`, `canonX`, `canonB`, `canonK`.
2. **Concrete Physical-Point Layout & `ThreeKeyProducer` Soundness**:
   `srMaskToPhys`, `srMaskPointBin`, `srMaskPointRow`, `srMaskLeftMid`, `srMaskPhiBlock`,
   `srReBase`, proving:
   - `srMaskToPhys_inj` (`Function.Injective toPhys`)
   - `srMask_sameRun_iff_sameKey` (`sameRun ↔ sameKey`)
   - `srMaskLayoutSound` (`SrLayoutSound`)
   - `srMaskPhiBlock_incPhiSplit_single` (`IncPhiSplit`)
   - `srMask_hΦ_route` (`hΦ_route` for `srMenuIncInst_rawProductAnswer`)
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Concrete Mask-Section `TransporterAction` (`srMaskAction`) -/







/-! ## 2. Concrete Physical-Point Layout, `SrLayoutSound`, `IncPhiSplit`, and `hΦ_route` -/















/-! ## 3. Concrete Read/Query Encoders, `SrRunCsr`, and `RBLK_IN`/`RW_IN` Builder -/











/-- CSR representation of a `(bin, fullRow)` run partition of `Fin V` into `nRuns` runs,
where points within each run are pairwise distinct. -/
structure SrRunCsr (V nRuns : ℕ) where
  runOff : ℕ → ℕ
  hOff0 : runOff 0 = 0
  hOffMono : ∀ r < nRuns, runOff r ≤ runOff (r + 1)
  runPts : Fin (runOff nRuns) → Fin V
  hDistinct : ∀ (r : Fin nRuns) (i j : Fin (runOff nRuns)),
    runOff r.val ≤ i.val → i.val < runOff (r.val + 1) →
    runOff r.val ≤ j.val → j.val < runOff (r.val + 1) →
    i ≠ j → runPts i ≠ runPts j



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-Rows Dense Matrix-Multiply Sub-Procedures (`ModSrMenuIncDenseSub`)

1. **`srDenseMMInst`, `srDenseMMInst_split`, `srDenseMMInst_eq_matmul`**:
   Exact `IncProdInst` (`L = 1`, `Φ = [1]`, `ACU = ABU = CU = 1`) for dense rectangular
   matrix multiplication `A (mA × kAB)` by `B (kAB × nB)` embedded in `([.dense l w c 1], M)`.
2. **`srDenseTransposePackBody` / `srDenseTransposePack_ends`**:
   Shared zero-pad + transpose packer (`DST[c * padRows + r] := SRC[r * cols + c]`) used for
   both `A → X_OUT` and `B → Y_OUT` in `O(padCols * padRows + rows * cols)` steps.
3. **`srDenseExtractCBody` / `srDenseExtractC_ends`**:
   Extracts column-major `Z_OUT[j * nAC + i]` into row-major `C_OUT[i * nB + j]` in
   `O(mA * nB)` steps.
4. **`SrDenseMMArena`**:
   Sequential non-overlapping memory arena for `srDenseMMBody`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators
open Light

/-! ## 1. Pure-Math Bridge: Dense Matrix Multiplication ↔ `IncProdInst` -/




/-! ## 2. Shared Transpose-and-Pad Matrix Packer (`srDenseTransposePackBody`) -/




/-! ## 3. Dense MM Output Extractor (`srDenseExtractCBody`) & Arena -/




/-- Sequential non-overlapping arena for `srDenseMMBody`. -/
structure SrDenseMMArena (mA kAB nB : ℕ) (d : ShareDims) (t limSp : ℕ) where
  A_IN : ℕ
  B_IN : ℕ
  PHI_OUT : ℕ
  X_OUT : ℕ
  Y_OUT : ℕ
  Z_OUT : ℕ
  ipFr : ℕ
  C_OUT : ℕ
  hinA : A_IN + mA * kAB ≤ PHI_OUT
  hinB : B_IN + kAB * nB ≤ PHI_OUT
  ho1 : PHI_OUT + 1 ≤ X_OUT
  ho2 : X_OUT + d.AB ^ t * d.AC ^ t ≤ Y_OUT
  ho3 : Y_OUT + d.BC ^ t * d.AB ^ t ≤ Z_OUT
  ho4 : Z_OUT + d.BC ^ t * d.AC ^ t ≤ ipFr
  ho5 : ipFr ≤ C_OUT
  ho6 : C_OUT + mA * nB ≤ limSp

end APSPResearch.Modular.SharedRows

end
end

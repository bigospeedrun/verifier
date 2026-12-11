import Submission.M4
import Submission.M6
import Submission.M64
import Submission.M75
import Submission.M85
import Submission.M86
import Submission.M87
import Submission.M88
import Submission.M90
import Submission.M91
import Submission.M92
import Submission.M93
import Submission.M94
import Submission.M95
import Submission.M98
import Submission.M99

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierL2_Build_BKVecRawBandsFwht` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw bands: `L2WBVBandFwht`

The driver reads `M, k` from the two words before the table, computes `S = 4^M` and
`C = 2^k·B`, and runs the `k` in-place stage rounds of `l2wbvFwhtLoop`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem l2wbv_pcB_le (x : OracleInst) (hp : 0 < x.p) [NeZero x.p] :
    pcB x hp ≤ 2^(mid x hp+outer x hp) := by
  unfold pcB
  refine (Finset.card_le_univ _).trans ?_
  refine (Fintype.card_subtype_le _).trans ?_
  simp

theorem l2wbv_pcB_pos (x : OracleInst) (hp : 0 < x.p) [NeZero x.p] : 1 ≤ pcB x hp := by
  have h := selectorPhysicalGoodCatalog_density (mid x hp) (outer x hp)
  have hc : (1 : ℝ) ≤ ((mid x hp+outer x hp).choose (mid x hp) : ℕ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have : (0 : ℝ) < ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℕ) := by
    exact lt_of_lt_of_le (mul_pos (by norm_num) (lt_of_lt_of_le one_pos hc)) h
  have h2 : 0 < (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card := by exact_mod_cast this
  exact h2

/-- Frame `[lay, bt, B, g, M, k, S, C, width, …]`. -/
def l2wbvFwhtBody (pStage : ℕ) : Stmt :=
  .set 4 (M (v 1 -' k 2)) ;; .set 5 (M (v 1 -' k 1)) ;;
  .set 6 (k 1) ;; Stmt.for 9 (v 4) (.set 6 (v 6 *' k 4)) ;;
  .set 7 (k 1) ;; Stmt.for 9 (v 5) (.set 7 (v 7 *' k 2)) ;;
  .set 7 (v 7 *' v 2) ;; .set 8 (v 6) ;;
  l2wbvFwhtLoop pStage ;;
  .set 0 (k 0)

def l2wbvFwhtLib (base : ℕ) : Program :=
  [l2wbvFwhtBody (base+1),walshButterflyStageBody (base+2),walshButterflyBlockBody]

/-- The time and size arithmetic. -/
theorem l2wbv_fwht_arith (M kk B : ℕ) (hB : B ≤ 2^(M+kk)) (hB1 : 1 ≤ B) :
    let Tsz := 2^kk*B*2^kk*4^M
    Tsz ≤ 12^(M+kk) ∧ Tsz ≤ 16^(M+kk) ∧ (kk+1)*Tsz ≤ 12^(M+kk)*(2*(M+kk)+1) ∧
    (M+kk+1)*(M+kk+1) ≤ 12^(M+kk)*(2*(M+kk)+1) ∧ kk*(1+(74*Tsz+30*kk+200)+7) ≤
      400*(12^(M+kk)*(2*(M+kk)+1)) ∧ 4^M ≤ Tsz ∧ 2^kk ≤ Tsz := by
  intro Tsz
  have e4 : (4:ℕ)^kk = 2^kk*2^kk := by rw [← mul_pow]; norm_num
  have hT : Tsz = B*(4^kk*4^M) := by simp only [Tsz]; rw [e4]; ring
  have h8 : Tsz ≤ 8^(M+kk) := by
    rw [hT]
    calc B*(4^kk*4^M) ≤ 2^(M+kk)*(4^kk*4^M) := Nat.mul_le_mul_right _ hB
      _ = 2^(M+kk)*4^(M+kk) := by rw [pow_add (4:ℕ) M kk]; ring
      _ = 8^(M+kk) := by rw [← mul_pow]; norm_num
  have h812 : 8^(M+kk) ≤ 12^(M+kk) := Nat.pow_le_pow_left (by norm_num) _
  have h1216 : 12^(M+kk) ≤ 16^(M+kk) := Nat.pow_le_pow_left (by norm_num) _
  have hT12 : Tsz ≤ 12^(M+kk) := h8.trans h812
  have hL : M+kk < 12^(M+kk) := Nat.lt_pow_self (by norm_num)
  have hA : (kk+1)*Tsz ≤ 12^(M+kk)*(2*(M+kk)+1) := by
    calc (kk+1)*Tsz ≤ (2*(M+kk)+1)*12^(M+kk) := Nat.mul_le_mul (by omega) hT12
      _ = _ := by ring
  have hB2 : (M+kk+1)*(M+kk+1) ≤ 12^(M+kk)*(2*(M+kk)+1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hkk : kk*Tsz ≤ 12^(M+kk)*(2*(M+kk)+1) := le_trans (Nat.mul_le_mul_right _ (by omega)) hA
  have hkk2 : kk*kk ≤ 12^(M+kk)*(2*(M+kk)+1) := le_trans (Nat.mul_le_mul (by omega) (by omega)) hB2
  have hkk1 : kk ≤ 12^(M+kk)*(2*(M+kk)+1) := by
    calc kk ≤ 12^(M+kk) := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨hT12,h8.trans (h812.trans h1216),hA,hB2,?_,?_,?_⟩
  · have : kk*(1+(74*Tsz+30*kk+200)+7) = 74*(kk*Tsz)+30*(kk*kk)+208*kk := by ring
    rw [this]; omega
  · calc 4^M = 1*1*4^M := by ring
      _ ≤ 2^kk*B*2^kk*4^M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul Nat.one_le_two_pow hB1) Nat.one_le_two_pow) le_rfl
  · calc 2^kk = 2^kk*1*1*1 := by ring
      _ ≤ 2^kk*B*2^kk*4^M := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hB1) Nat.one_le_two_pow) (Nat.one_le_pow _ _ (by norm_num))

theorem l2wbv_idx_decode (M k : ℕ) (c f h : ℕ) (hf : f < 2^k) (hh : h < 4^M) :
    l2wbvBandIdx (c/2^k) ((walshWordIndex k).symm ⟨c%2^k,Nat.mod_lt _ (by positivity)⟩)
      ((walshWordIndex k).symm ⟨f,hf⟩)
      ((walshWordIndex M).symm ⟨h%2^M,Nat.mod_lt _ (by positivity)⟩,
        (walshWordIndex M).symm ⟨h/2^M%2^M,Nat.mod_lt _ (by positivity)⟩) = (c*2^k+f)*4^M+h := by
  unfold l2wbvBandIdx l2wbvWI
  simp only [Equiv.apply_symm_apply]
  have e4 : (4:ℕ)^M = 2^M*2^M := by rw [← mul_pow]; norm_num
  have h1 : h/2^M < 2^M := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [e4] at hh; linarith
  rw [Nat.mod_eq_of_lt h1]
  have hc := Nat.div_add_mod c (2^k)
  have hh2 := Nat.div_add_mod h (2^M)
  rw [show (c/2^k*2^k+c%2^k) = c from by rw [Nat.mul_comm]; exact hc]
  rw [show h%2^M+2^M*(h/2^M) = h from by omega]

theorem l2wbvFwhtLib_installed {P : Program} {base : ℕ} (h : Installed P base (l2wbvFwhtLib base)) :
    P[base+0]? = some (l2wbvFwhtBody (base+1)) ∧
    P[base+1]? = some (walshButterflyStageBody (base+2)) ∧
    P[base+2]? = some walshButterflyBlockBody := by
  refine ⟨?_,?_,?_⟩
  · rw [h 0 (by simp [l2wbvFwhtLib])]; simp [l2wbvFwhtLib]
  · rw [h 1 (by simp [l2wbvFwhtLib])]; simp [l2wbvFwhtLib]
  · rw [h 2 (by simp [l2wbvFwhtLib])]; simp [l2wbvFwhtLib]

def l2wbvFwhtS : ℕ := (frontierL2WBV_rawPoly_done).choose
def l2wbvFwhtK : ℕ := (frontierL2WBV_rawPoly_done).choose_spec.choose

theorem l2wbvFwht_poly (x : OracleInst) (hp : 0 < x.p) :
    16^(mid x hp+outer x hp) ≤ polyBound l2wbvFwhtS l2wbvFwhtK (foldedScratchOracleTask.pars x) :=
  (frontierL2WBV_rawPoly_done).choose_spec.choose_spec x hp

theorem l2wbvFwht_word (x : OracleInst) (hp : 0 < x.p) :
    128*16^(mid x hp+outer x hp) ≤
      polyBound (l2wbvFwhtS+7) l2wbvFwhtK (foldedScratchOracleTask.pars x) := by
  have h := l2wbvFwht_poly x hp
  have e : polyBound (l2wbvFwhtS+7) l2wbvFwhtK (foldedScratchOracleTask.pars x) =
      polyBound l2wbvFwhtS l2wbvFwhtK (foldedScratchOracleTask.pars x)*128 := by
    unfold polyBound; ring
  rw [e]; omega

set_option hygiene false in
local macro "MM" : term => `(mid x hp)
set_option hygiene false in
local macro "KK" : term => `(outer x hp)
set_option hygiene false in
local macro "BB" : term => `(pcB x hp)

set_option maxHeartbeats 64000000 in
theorem l2wbvFwht_spec (ps : PlanStage) (base : ℕ) (P : Program)
    (hInst : Installed P base (l2wbvFwhtLib base))
    (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
    (vt : ℕ → (Fin (outer x hp) → Bool) → (Fin (outer x hp) → Bool) → FoldMiddle (mid x hp) → ℤ)
    (bt f g : ℕ)
    (hTab : L2WBVSrcTabAt x hp vt 1 mem live bt f) (hMeta : L2WBVMetaAt x hp mem live bt)
    (hfg : f ≤ g) (hDep : d+3 ≤ lim.depth) (hSp : g+0 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hWd : ((polyBound (l2wbvFwhtS+7) l2wbvFwhtK (foldedScratchOracleTask.pars x) : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P (base+0) d [(gh.lay : ℤ),(bt : ℤ),(pcB x hp : ℤ),(g : ℤ)]
      mem live (500*l2wbvRootLine x hp)
      fun ret μ' live' => ret = 0 ∧ live ⊆ live' ∧
        (∀ z, (z < bt ∨ f ≤ z) → μ' z = mem z) ∧
        L2WBVSrcTabAt x hp
          (fun ρ nb fq h => ∑ a : Fin (outer x hp) → Bool, binaryWalsh a fq * vt ρ nb a h)
          (2^outer x hp) μ' live' bt f := by
  obtain ⟨hb0,hb1,hb2⟩ := l2wbvFwhtLib_installed hInst
  obtain ⟨hfit,hhdr,hspan,hbd,hval⟩ := hTab
  obtain ⟨h2,hm,hk,lm,lk⟩ := hMeta
  have hd : d < lim.depth := by omega
  have hB1 : 1 ≤ BB := l2wbv_pcB_pos x hp
  have hBle : BB ≤ 2^(MM+KK) := l2wbv_pcB_le x hp
  have hwd := l2wbvFwht_word x hp
  have hRL : l2wbvRootLine x hp = 12^(MM+KK)*(2*(MM+KK)+1) := rfl
  obtain ⟨ar1,ar2,ar3,ar4,ar5,ar6,ar7⟩ := l2wbv_fwht_arith MM KK BB hBle hB1
  have hsize : l2wbvBandSize x hp = 2^KK*BB*2^KK*4^MM := by
    unfold l2wbvBandSize
    have e4 : (4:ℕ)^KK = 2^KK*2^KK := by rw [← mul_pow]; norm_num
    rw [e4]; ring
  set Tsz := 2^KK*BB*2^KK*4^MM with hTsz
  have hbtT : bt+1+Tsz ≤ lim.space := by rw [← hsize]; omega
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hW128 : ∀ z : ℕ, z ≤ 128*16^(MM+KK) → (z : ℤ) ≤ lim.word :=
    fun z hz => le_trans (by exact_mod_cast hz.trans hwd) hWd
  have h16 : 1 ≤ 16^(MM+KK) := Nat.one_le_pow _ _ (by norm_num)
  have hWc : ∀ z : ℕ, z ≤ 128 → (z : ℤ) ≤ lim.word := fun z hz => hW128 z (hz.trans (Nat.le_mul_of_pos_right _ h16))
  have hL16 : MM+KK < 16^(MM+KK) := Nat.lt_pow_self (by norm_num)
  have h12 : 12^(MM+KK) ≤ 16^(MM+KK) := Nat.pow_le_pow_left (by norm_num) _
  have h121 : 1 ≤ 12^(MM+KK) := Nat.one_le_pow _ _ (by norm_num)
  have hRLg : 2*(MM+KK)+1 ≤ l2wbvRootLine x hp := by
    rw [hRL]; exact Nat.le_mul_of_pos_left _ h121
  have hCT : 2^KK*BB ≤ Tsz := by
    rw [hTsz]; exact Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _) |>.trans' (Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _))
  have hkT : KK ≤ 16^(MM+KK) := (Nat.le_add_left _ _).trans hL16.le
  have hMT : MM ≤ 16^(MM+KK) := (Nat.le_add_right _ _).trans hL16.le
  refine IMeets.of_body hb0 ?_
  unfold l2wbvFwhtBody
  have f0 : (⟨frame [(gh.lay : ℤ),(bt : ℤ),(BB : ℤ),(g : ℤ)],mem⟩ : State).loc 0 = ((gh.lay : ℕ) : ℤ) := by
    simp [frame]
  have f1 : (⟨frame [(gh.lay : ℤ),(bt : ℤ),(BB : ℤ),(g : ℤ)],mem⟩ : State).loc 1 = ((bt : ℕ) : ℤ) := by
    simp [frame]
  have f2 : (⟨frame [(gh.lay : ℤ),(bt : ℤ),(BB : ℤ),(g : ℤ)],mem⟩ : State).loc 2 = ((BB : ℕ) : ℤ) := by
    simp [frame]
  -- `4 := MM`
  refine IEnds.setG (x := 4) (ESR.load (w := (MM : ℤ)) (ESR.subN (ESR.var f1) (ESR.const (n := 2) (hWc 2 (by norm_num)))
    (by first | omega_lite | omega) (hW _ (by first | omega_lite | omega))) (by first | omega_lite | omega) (by exact hm) lm)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; first | omega_lite | omega)
    fun σ1 a1 o1 n1 => ?_
  -- `5 := k`
  refine IEnds.setG (x := 5) (ESR.load (w := (KK : ℤ)) (ESR.subN (ESR.var ((o1 1 (by first | omega_lite | omega)).trans f1))
    (ESR.const (n := 1) (hWc 1 (by norm_num))) (by first | omega_lite | omega) (hW _ (by first | omega_lite | omega))) (by first | omega_lite | omega) (by rw [n1]; exact hk) lk)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; first | omega_lite | omega)
    fun σ2 a2 o2 n2 => ?_
  -- `6 := 4^MM`
  refine IEnds.setG (x := 6) (ESR.const (n := 1) (hWc 1 (by norm_num)))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; first | omega_lite | omega)
    fun σ3 a3 o3 n3 => ?_
  have a34 : σ3.loc 4 = (MM : ℤ) := (o3 4 (by first | omega_lite | omega)).trans ((o2 4 (by first | omega_lite | omega)).trans a1)
  refine IEnds.seq _ (l2wbr_pow_iends (lim := lim) (P := P) (d := d) (r := live) (i := 9) (a := 6) (c := 4)
    (t := MM) (hi := v 4) (by norm_num) (by norm_num) (by rw [a3]; simp)
    (fun τ hm ho => ESR.var ((ho 4 (by first | omega_lite | omega) (by first | omega_lite | omega)).trans a34))
    (hW _ (by first | omega_lite | omega)) (hW128 _ (by first | omega_lite | omega))) ?_
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; first | omega_lite | omega)
  rintro σ4 r4 ⟨b6,b9,bo4,bm4,hr4⟩
  subst r4
  -- `7 := 2^k`
  refine IEnds.setG (x := 7) (ESR.const (n := 1) (hWc 1 (by norm_num)))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; first | omega_lite | omega)
    fun σ5 a5 o5 n5 => ?_
  have a55 : σ5.loc 5 = (KK : ℤ) :=
    (o5 5 (by first | omega_lite | omega)).trans ((bo4 5 (by first | omega_lite | omega) (by first | omega_lite | omega)).trans ((o3 5 (by first | omega_lite | omega)).trans a2))
  refine IEnds.seq _ (l2wbr_pow_iends (lim := lim) (P := P) (d := d) (r := live) (i := 9) (a := 7) (c := 2)
    (t := KK) (hi := v 5) (by norm_num) (by norm_num) (by rw [a5]; simp)
    (fun τ hm ho => ESR.var ((ho 5 (by first | omega_lite | omega) (by first | omega_lite | omega)).trans a55))
    (hW _ (by first | omega_lite | omega)) (hW128 _ (by first | omega_lite | omega))) ?_
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; first | omega_lite | omega)
  rintro σ6 r6 ⟨b7,b9',bo6,bm6,hr6⟩
  subst r6
  have l1_6 : σ6.loc 1 = (bt : ℤ) := (bo6 1 (by first | omega_lite | omega) (by first | omega_lite | omega)).trans ((o5 1 (by first | omega_lite | omega)).trans
    ((bo4 1 (by first | omega_lite | omega) (by first | omega_lite | omega)).trans ((o3 1 (by first | omega_lite | omega)).trans ((o2 1 (by first | omega_lite | omega)).trans
    ((o1 1 (by first | omega_lite | omega)).trans f1)))))
  have l2_6 : σ6.loc 2 = (BB : ℤ) := (bo6 2 (by first | omega_lite | omega) (by first | omega_lite | omega)).trans ((o5 2 (by first | omega_lite | omega)).trans
    ((bo4 2 (by first | omega_lite | omega) (by first | omega_lite | omega)).trans ((o3 2 (by first | omega_lite | omega)).trans ((o2 2 (by first | omega_lite | omega)).trans
    ((o1 2 (by first | omega_lite | omega)).trans f2)))))
  have l5_6 : σ6.loc 5 = (KK : ℤ) := (bo6 5 (by first | omega_lite | omega) (by first | omega_lite | omega)).trans a55
  have l6_6 : σ6.loc 6 = ((4^MM : ℕ) : ℤ) := (bo6 6 (by first | omega_lite | omega) (by first | omega_lite | omega)).trans ((o5 6 (by first | omega_lite | omega)).trans b6)
  have m6 : σ6.mem = mem := by rw [bm6,n5,bm4,n3,n2,n1]
  -- `7 := 2^k·BB`
  refine IEnds.setG (x := 7) (ESR.mulN (ESR.var b7) (ESR.var l2_6) (hW _ (by first | omega_lite | omega)))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; first | omega_lite | omega)
    fun σ7 a7 o7 n7 => ?_
  -- `8 := 4^MM`
  refine IEnds.setG (x := 8) (ESR.var ((o7 6 (by first | omega_lite | omega)).trans l6_6))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; first | omega_lite | omega)
    fun σ8 a8 o8 n8 => ?_
  have m8 : σ8.mem = mem := by rw [n8,n7,m6]
  have l1_8 : σ8.loc 1 = (bt : ℤ) := (o8 1 (by first | omega_lite | omega)).trans ((o7 1 (by first | omega_lite | omega)).trans l1_6)
  have l5_8 : σ8.loc 5 = (KK : ℤ) := (o8 5 (by first | omega_lite | omega)).trans ((o7 5 (by first | omega_lite | omega)).trans l5_6)
  have l7_8 : σ8.loc 7 = ((2^KK*BB : ℕ) : ℤ) := (o8 7 (by first | omega_lite | omega)).trans a7
  have hCpos : 0 < 2^KK*BB := by positivity
  have hSpos : 0 < 4^MM := by positivity
  have hloopT : KK*(1+(74*(2^KK*BB*2^KK*4^MM)+30*KK+200)+7)+1+5 ≤ 400*l2wbvRootLine x hp+6 := by
    rw [hRL]; rw [hTsz] at ar5; exact Nat.add_le_add_right ar5 6
  -- the initial semantics
  have hsem0 : FwhtSem (bt+1) KK (4^MM) (2^KK*BB) (l2wbvInp MM KK vt) 0 σ8.mem := by
    rw [m8]
    refine fwhtSem_initial ?_
    intro c hc f hf hh hhS
    have hρ : c/2^KK < BB := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [Nat.mul_comm]; exact hc
    have := hval (c/2^KK) hρ ((walshWordIndex KK).symm ⟨c%2^KK,Nat.mod_lt _ (by positivity)⟩)
      ((walshWordIndex KK).symm ⟨f,hf⟩)
      ((walshWordIndex MM).symm ⟨hh%2^MM,Nat.mod_lt _ (by positivity)⟩,
        (walshWordIndex MM).symm ⟨hh/2^MM%2^MM,Nat.mod_lt _ (by positivity)⟩)
    rw [l2wbv_idx_decode MM KK c f hh hf hhS] at this
    unfold l2wbvInp
    rw [dif_pos hf,show bt+1+(c*2^KK+f)*4^MM+hh = bt+1+((c*2^KK+f)*4^MM+hh) by ring]
    exact this
  have hbd1 : ∀ i < 2^KK*BB*2^KK*4^MM, |σ8.mem (bt+1+i)| ≤ 1 := by
    intro i hi; rw [m8]; exact hbd i (by rw [hsize]; exact hi)
  have hrange : OracleWalshInitializedRange live ((bt+1 : ℕ) : ℤ) ((2^KK*BB*2^KK*4^MM : ℕ) : ℤ) := by
    intro i h0 hi
    have hi' : i < ((l2wbvBandSize x hp : ℕ) : ℤ) := by rw [hsize]; exact hi
    have := hspan (i+1) (by first | omega_lite | omega) (by push_cast at hi' ⊢; linarith)
    rw [show ((bt+1 : ℕ) : ℤ)+i = (bt : ℤ)+(i+1) by push_cast; ring]
    exact this
  refine IEnds.seq _ (l2wbv_fwht_loop (lim := lim) (P := P) (d := d) (pStage := base+1) (pBlock := base+2)
    hb1 hb2 (by first | omega_lite | omega) (σ := σ8) (r := live) bt KK (4^MM) (2^KK*BB) (l2wbvInp MM KK vt) hSpos hCpos
    l1_8 l5_8 l7_8 a8 hsem0 hbd1 hrange (by first | omega_lite | omega) hsw (hW _ (by first | omega_lite | omega)) (hW _ (by first | omega_lite | omega))) ?_
    (by simp only [l2wbvFwhtLoop,Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at *; first | omega_lite | omega)
  rintro σL rL ⟨hsemL,hbdL,hfrL,hrL⟩
  subst rL
  refine IEnds.l2wbrSetJ (x := 0) (ESR.const (n := 0) (hWc 0 (by norm_num)))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; first | omega_lite | omega)
    fun σF aF oF nF => ?_
  have hfrF : ∀ z, (z < bt+1 ∨ bt+1+Tsz ≤ z) → σF.mem z = mem z := by
    intro z hz; rw [nF,hfrL z hz,m8]
  refine ⟨by simpa using aF,fun z hz => hz,fun z hz => hfrF z (by first | omega_lite | omega),?_⟩
  refine ⟨hfit,?_,hspan,?_,?_⟩
  · rw [hfrF bt (Or.inl (by first | omega_lite | omega))]; exact hhdr
  · intro c hc
    rw [nF]; exact hbdL c (by rw [hsize] at hc; exact hc)
  · intro ρ hρ nb fq h
    have hnb := (walshWordIndex KK nb).isLt
    have hfq := (walshWordIndex KK fq).isLt
    have h1 := (walshWordIndex MM h.1).isLt
    have h2 := (walshWordIndex MM h.2).isLt
    have e4 : (4:ℕ)^MM = 2^MM*2^MM := by rw [← mul_pow]; norm_num
    have hhh : (walshWordIndex MM h.1).val+2^MM*(walshWordIndex MM h.2).val < 4^MM := by
      rw [e4]
      have := Nat.mul_le_mul_left (2^MM) (show (walshWordIndex MM h.2).val+1 ≤ 2^MM from h2)
      have e : 2^MM*((walshWordIndex MM h.2).val+1) = 2^MM*(walshWordIndex MM h.2).val+2^MM := by ring
      clear * - this e h1; omega
    have hc : ρ*2^KK+(walshWordIndex KK nb).val < 2^KK*BB := by
      have := Nat.mul_le_mul_right (2^KK) (show ρ+1 ≤ BB from hρ)
      have e : (ρ+1)*2^KK = ρ*2^KK+2^KK := by ring
      have e2 : 2^KK*BB = BB*2^KK := Nat.mul_comm _ _
      clear * - this e e2 hnb; omega
    have hh := hsemL (ρ*2^KK+(walshWordIndex KK nb).val) hc (walshWordIndex KK fq).val hfq
      ((walshWordIndex MM h.1).val+2^MM*(walshWordIndex MM h.2).val) hhh
    rw [Nat.div_eq_of_lt hfq,Nat.mod_eq_of_lt hfq,l2wbvInp_final] at hh
    rw [nF]
    unfold l2wbvBandIdx
    simp only [l2wbvWI]
    rw [show bt+1+(((ρ*2^KK+(walshWordIndex KK nb).val)*2^KK+(walshWordIndex KK fq).val)*4^MM+
      ((walshWordIndex MM h.1).val+2^MM*(walshWordIndex MM h.2).val)) =
      bt+1+((ρ*2^KK+(walshWordIndex KK nb).val)*2^KK+(walshWordIndex KK fq).val)*4^MM+
      ((walshWordIndex MM h.1).val+2^MM*(walshWordIndex MM h.2).val) by ring,hh]
    exact Finset.sum_congr rfl fun a _ => by rw [l2wbvInp_idx]

/-- (part Fwht) The in-place strided Walsh transform of the band table. -/
def l2wbvBandFwht (ps : PlanStage) : L2WBVBandFwht ps where
  lib := l2wbvFwhtLib
  entry := 0
  C := 500
  depth := 3
  scratch := fun _ => 0
  scratch_poly := ⟨0,0,fun _ => Nat.zero_le _⟩
  word := fun pars => polyBound (l2wbvFwhtS+7) l2wbvFwhtK pars
  word_poly := ⟨l2wbvFwhtS+7,l2wbvFwhtK,fun _ => le_rfl⟩
  spec := by
    intro base P hInst lim d x _ hp source plan gh mem live vt bt f g _ _ hTab hMeta hfg hDep hSp hsw hWd
    exact l2wbvFwht_spec ps base P hInst lim d x hp source plan gh mem live vt bt f g hTab hMeta hfg
      hDep hSp hsw hWd

theorem frontierL2WBV_bandFwht_done (ps : PlanStage) : Nonempty (L2WBVBandFwht ps) :=
  ⟨l2wbvBandFwht ps⟩

#print axioms frontierL2WBV_bandFwht_done

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandFwht` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bFwht`

STATUS NOTES (band stubs, prefix `h2q3k1ab_`; files `FrontierH2_Q3_DictBankL1aBand*`):
* `…BandFwhtRun`: copy of `l2wbv_fwht_loop` with the table at `g` (allows `g = 0`).
* `…BandFwht`: the driver and `h2q3k1ab_bFwht_done` (PROVED, bq-confirmed, axioms clean).
* NOT STARTED (design notes). bCat: no L2 proc to reuse; write three phases by hand with `IEnds.for`
  (pc table by doubling in the rank slots `out+1+2^L+m`, using `pw`; then one scan that zeroes
  `sorted[m]`, tests `pc[m]=M` BEFORE reading `g[m]` (g is arbitrary off M-sets), writes sorted, rank, minus one;
  then `mem out := cnt`). Math: `h2q3k1lg_mask_eq` (L1aLocGoodCat) links `selectorPhysicalGoodMask` to
  `h2q3k1aMask`; sorted = filter of `List.range` via `List.eq_of_perm_of_sorted`; `pc` via
  `Nat.bitIndices`. All `2^L+1` rank/sorted cells must end live (dense span), so zero sorted[m] in the scan.
  bGate/bSrc/bTop: not started; need the PlanStored plan-layout reads feeding `GRd` inputs of
  `l2gOuter_imeets` (GRd for pw, sorted masks, Gamma rows `g1`, region bit rows `rb`, caps `cp` stride 3,
  shifts `sp`) -- the shim is the bulk of the work.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

theorem h2q3k1ab_bits_eq {n : ℕ} (b : Fin n → Bool) : h2q3k1aBits b = (walshWordIndex n b).val := by
  unfold h2q3k1aBits walshWordIndex
  simp only [Equiv.trans_apply, Equiv.arrowCongr_apply, finFunctionFinEquiv_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : b i <;> simp [h, finTwoEquiv]

theorem h2q3k1ab_final (k : ℕ) (inp : ℕ → ℤ) (fq : Fin k → Bool) :
    wbvN k inp 0 (walshWordIndex k fq).val =
      ∑ a : Fin k → Bool, binaryWalsh a fq * inp (walshWordIndex k a).val := by
  unfold wbvN
  rw [dif_pos (walshWordIndex k fq).isLt]
  unfold walshBlockValue walshAddressValue
  have := walshButterfly_get k (fun x => inp (0*2^k+(walshWordIndex k x).val)) fq
  simpa using this

/-- Frame `[M, k, B, g]`. -/
def h2q3k1abFwhtBody (pStage : ℕ) : Stmt :=
  .ite (.lt (k 0) (v 2))
    (.set 4 (v 0) ;; .set 5 (v 1) ;; .set 6 (k 1) ;; Stmt.for 9 (v 4) (.set 6 (v 6 *' k 4)) ;;
      .set 7 (k 1) ;; Stmt.for 9 (v 5) (.set 7 (v 7 *' k 2)) ;; .set 7 (v 7 *' v 2) ;;
      .set 8 (v 6) ;; .set 1 (v 3) ;; h2q3k1abFLoop pStage) .skip

def h2q3k1abFwhtLib (base : ℕ) : Program :=
  [h2q3k1abFwhtBody (base+1), walshButterflyStageBody (base+2), walshButterflyBlockBody]


theorem h2q3k1abFwhtLib_installed {P : Program} {base : ℕ} (h : Installed P base (h2q3k1abFwhtLib base)) :
    P[base+0]? = some (h2q3k1abFwhtBody (base+1)) ∧
    P[base+1]? = some (walshButterflyStageBody (base+2)) ∧
    P[base+2]? = some walshButterflyBlockBody := by
  refine ⟨?_,?_,?_⟩
  · rw [h 0 (by simp [h2q3k1abFwhtLib])]; simp [h2q3k1abFwhtLib]
  · rw [h 1 (by simp [h2q3k1abFwhtLib])]; simp [h2q3k1abFwhtLib]
  · rw [h 2 (by simp [h2q3k1abFwhtLib])]; simp [h2q3k1abFwhtLib]

set_option maxHeartbeats 8000000 in
theorem h2q3k1ab_fwht_spec (base : ℕ) (P : Program)
    (hInst : Installed P base (h2q3k1abFwhtLib base)) (lim : Limits) (d M kk B g : ℕ)
    (vv : WalshBandTransform ℤ M kk) (mem : ℕ → ℤ) (live : Set ℤ)
    (hStd : Std lim) (hd : d+4 ≤ lim.depth) (hw : ((2^kk*(B*4^(M+kk)+1) : ℕ) : ℤ) ≤ lim.word)
    (hB : B = (h2q3k1a2Sorted M kk).length) (hT : H2Q3K1a2RTabAt mem live M kk B vv 1 g)
    (hsp : g+B*4^(M+kk) ≤ lim.space) :
    IMeets lim P base d [(M : ℤ),(kk : ℤ),(B : ℤ),(g : ℤ)] mem live (500*((kk+1)*(B*4^(M+kk)+1)))
      (fun _ μ' r' => (∀ y, Outside g (B*4^(M+kk)) y → μ' y = mem y) ∧ live ⊆ r' ∧
        H2Q3K1a2RTabAt μ' r' M kk B (walshTransformBand vv) (2^kk) g) := by
  obtain ⟨hb0,hb1,hb2⟩ := h2q3k1abFwhtLib_installed hInst
  obtain ⟨hsw, h100⟩ := hStd
  obtain ⟨hA, hbd, hspan⟩ := hT
  refine IMeets.of_body hb0 ?_
  unfold h2q3k1abFwhtBody
  have f0 : (⟨frame [(M : ℤ),(kk : ℤ),(B : ℤ),(g : ℤ)],mem⟩ : State).loc 0 = (M : ℤ) := by simp [frame]
  have f1 : (⟨frame [(M : ℤ),(kk : ℤ),(B : ℤ),(g : ℤ)],mem⟩ : State).loc 1 = (kk : ℤ) := by simp [frame]
  have f2 : (⟨frame [(M : ℤ),(kk : ℤ),(B : ℤ),(g : ℤ)],mem⟩ : State).loc 2 = (B : ℤ) := by simp [frame]
  have f3 : (⟨frame [(M : ℤ),(kk : ℤ),(B : ℤ),(g : ℤ)],mem⟩ : State).loc 3 = (g : ℤ) := by simp [frame]
  have hwd : ((2^kk*(B*4^(M+kk)+1) : ℕ) : ℤ) ≤ lim.word := hw
  have hW0 : (0 : ℤ) ≤ lim.word := by omega
  have hWc : ∀ z : ℕ, z ≤ 100 → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) h100
  have hT4 : B*4^(M+kk) = 2^kk*B*2^kk*4^M := by
    have e4 : (4:ℕ)^(M+kk) = 4^M*(2^kk*2^kk) := by rw [pow_add, show (4:ℕ)^kk = 2^kk*2^kk by rw [← mul_pow]; norm_num]
    rw [e4]; ring
  by_cases hB0 : B = 0
  · subst hB0
    have hnil : h2q3k1a2Sorted M kk = [] := List.length_eq_zero_iff.mp hB.symm
    have c0 : ESR lim ⟨frame [(M : ℤ),(kk : ℤ),((0:ℕ) : ℤ),(g : ℤ)],mem⟩ live (k 0) ((0 : ℕ) : ℤ) :=
      ESR.const (n := 0) hW0
    have c2 := ESR.var (lim := lim) (σ := (⟨frame [(M : ℤ),(kk : ℤ),((0:ℕ) : ℤ),(g : ℤ)],mem⟩ : State))
      (r := live) (x := 2) f2
    refine IEnds.ite (c := .lt (k 0) (v 2)) ⟨c0.1, c2.1⟩ ⟨c0.2.2, c2.2.2⟩ (fun h => ?_) (fun h => ?_)
      (by simp [Cond.cost, Expr.cost]; omega)
    · simp only [Cond.Holds, c0.2.1, c2.2.1] at h; omega
    · refine IEnds.skip ⟨fun y _ => rfl, fun z hz => hz, ?_, ?_, ?_⟩
      · intro Q hQ ρ hρ; rw [hnil] at hρ; simp at hρ
      · intro t ht; simp at ht
      · intro i h0 h1; simp at h1; omega
  have hBpos : 0 < B := Nat.pos_of_ne_zero hB0
  have h4pos : 0 < 4^M := by positivity
  have h4k : 1 ≤ 4^kk := Nat.one_le_pow _ _ (by norm_num)
  have h4M : 4^M ≤ B*4^(M+kk) := by
    calc 4^M = 1*(4^M*1) := by ring
      _ ≤ B*(4^M*4^kk) := Nat.mul_le_mul hBpos (Nat.mul_le_mul le_rfl h4k)
      _ = B*4^(M+kk) := by rw [pow_add]
  have h2kT : 2^kk ≤ 2^kk*(B*4^(M+kk)+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hTT : B*4^(M+kk) ≤ 2^kk*(B*4^(M+kk)+1) := by
    calc B*4^(M+kk) ≤ 1*(B*4^(M+kk)+1) := by omega
      _ ≤ 2^kk*(B*4^(M+kk)+1) := Nat.mul_le_mul (Nat.one_le_two_pow) le_rfl
  have hWb : ∀ z : ℕ, z ≤ 2^kk*(B*4^(M+kk)+1) → (z : ℤ) ≤ lim.word :=
    fun z hz => le_trans (by exact_mod_cast hz) hw
  have hMlt : M < 4^M := Nat.lt_pow_self (by norm_num)
  have hklt : kk < 2^kk := Nat.lt_two_pow_self
  have hlen : ((2^kk*B*2^kk*4^M : ℕ) : ℤ) = (B : ℤ)*4^(M+kk) := by
    have := congrArg (Nat.cast : ℕ → ℤ) hT4
    push_cast at this ⊢; linarith
  have c0 : ESR lim ⟨frame [(M : ℤ),(kk : ℤ),(B : ℤ),(g : ℤ)],mem⟩ live (k 0) ((0 : ℕ) : ℤ) :=
    ESR.const (n := 0) hW0
  have c2 := ESR.var (lim := lim) (σ := (⟨frame [(M : ℤ),(kk : ℤ),(B : ℤ),(g : ℤ)],mem⟩ : State))
    (r := live) (x := 2) f2
  have hkT : kk ≤ B*4^(M+kk) := by
    have : kk < 4^kk := Nat.lt_pow_self (by norm_num)
    calc kk ≤ 4^kk := this.le
      _ ≤ 1*(4^M*4^kk) := by rw [one_mul]; exact Nat.le_mul_of_pos_left _ h4pos
      _ ≤ B*(4^M*4^kk) := Nat.mul_le_mul hBpos le_rfl
      _ = B*4^(M+kk) := by rw [pow_add]
  obtain ⟨X, hXd⟩ : ∃ X, X = (kk+1)*(B*4^(M+kk)+1) := ⟨_, rfl⟩
  rw [← hXd]
  have hX1 : B*4^(M+kk)+1 ≤ X := by rw [hXd]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hX2 : kk*(B*4^(M+kk)) ≤ X := by
    rw [hXd]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hX3 : kk*kk ≤ kk*(B*4^(M+kk)) := Nat.mul_le_mul le_rfl hkT
  have hMX : M ≤ X := by omega
  have hkX : kk ≤ X := by omega
  refine IEnds.ite (c := .lt (k 0) (v 2)) ⟨c0.1, c2.1⟩ ⟨c0.2.2, c2.2.2⟩ (fun h => ?_) (fun h => ?_)
    (by simp [Cond.cost, Expr.cost]; omega)
  swap
  · simp only [Cond.Holds] at h; rw [c0.2.1, c2.2.1] at h; omega
  refine IEnds.setG (x := 4) (ESR.var f0) (by simp [Expr.cost]; omega) fun σ1 a1 o1 n1 => ?_
  refine IEnds.setG (x := 5) (ESR.var ((o1 1 (by omega)).trans f1)) (by simp [Expr.cost]; omega)
    fun σ2 a2 o2 n2 => ?_
  refine IEnds.setG (x := 6) (ESR.const (n := 1) (hWc 1 (by norm_num))) (by simp [Expr.cost]; omega)
    fun σ3 a3 o3 n3 => ?_
  have a34 : σ3.loc 4 = (M : ℤ) := (o3 4 (by omega)).trans ((o2 4 (by omega)).trans a1)
  refine IEnds.seq _ (l2wbr_pow_iends (lim := lim) (P := P) (d := d) (r := live) (i := 9) (a := 6) (c := 4)
    (t := M) (hi := v 4) (by norm_num) (by norm_num) (by rw [a3]; simp)
    (fun τ hm ho => ESR.var ((ho 4 (by omega) (by omega)).trans a34))
    (hWb _ (h4M.trans hTT |> fun h => by simpa using h)) (hWb _ (by omega))) ?_
    (by simp [Expr.cost]; omega)
  rintro σ4 r4 ⟨b6,b9,bo4,bm4,hr4⟩
  subst r4
  refine IEnds.setG (x := 7) (ESR.const (n := 1) (hWc 1 (by norm_num))) (by simp [Expr.cost]; omega)
    fun σ5 a5 o5 n5 => ?_
  have a55 : σ5.loc 5 = (kk : ℤ) :=
    (o5 5 (by omega)).trans ((bo4 5 (by omega) (by omega)).trans ((o3 5 (by omega)).trans a2))
  refine IEnds.seq _ (l2wbr_pow_iends (lim := lim) (P := P) (d := d) (r := live) (i := 9) (a := 7) (c := 2)
    (t := kk) (hi := v 5) (by norm_num) (by norm_num) (by rw [a5]; simp)
    (fun τ hm ho => ESR.var ((ho 5 (by omega) (by omega)).trans a55))
    (hWb _ h2kT) (hWb _ (by omega))) ?_ (by simp [Expr.cost]; omega)
  rintro σ6 r6 ⟨b7,b9',bo6,bm6,hr6⟩
  subst r6
  have l1_6 : σ6.loc 1 = (kk : ℤ) := (bo6 1 (by omega) (by omega)).trans ((o5 1 (by omega)).trans
    ((bo4 1 (by omega) (by omega)).trans ((o3 1 (by omega)).trans ((o2 1 (by omega)).trans
    ((o1 1 (by omega)).trans f1)))))
  have l2_6 : σ6.loc 2 = (B : ℤ) := (bo6 2 (by omega) (by omega)).trans ((o5 2 (by omega)).trans
    ((bo4 2 (by omega) (by omega)).trans ((o3 2 (by omega)).trans ((o2 2 (by omega)).trans
    ((o1 2 (by omega)).trans f2)))))
  have l3_6 : σ6.loc 3 = (g : ℤ) := (bo6 3 (by omega) (by omega)).trans ((o5 3 (by omega)).trans
    ((bo4 3 (by omega) (by omega)).trans ((o3 3 (by omega)).trans ((o2 3 (by omega)).trans
    ((o1 3 (by omega)).trans f3)))))
  have l5_6 : σ6.loc 5 = (kk : ℤ) := (bo6 5 (by omega) (by omega)).trans a55
  have l6_6 : σ6.loc 6 = ((4^M : ℕ) : ℤ) := (bo6 6 (by omega) (by omega)).trans ((o5 6 (by omega)).trans b6)
  have m6 : σ6.mem = mem := by rw [bm6,n5,bm4,n3,n2,n1]
  refine IEnds.setG (x := 7) (ESR.mulN (ESR.var b7) (ESR.var l2_6) (hWb _ (by
    calc 2^kk*B ≤ 2^kk*(B*4^(M+kk)) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)))) (by simp [Expr.cost]; omega)
    fun σ7 a7 o7 n7 => ?_
  refine IEnds.setG (x := 8) (ESR.var ((o7 6 (by omega)).trans l6_6)) (by simp [Expr.cost]; omega)
    fun σ8 a8 o8 n8 => ?_
  refine IEnds.setG (x := 1) (ESR.var ((o8 3 (by omega)).trans ((o7 3 (by omega)).trans l3_6)))
    (by simp [Expr.cost]; omega) fun σ9 a9 o9 n9 => ?_
  have m9 : σ9.mem = mem := by rw [n9,n8,n7,m6]
  have l5_9 : σ9.loc 5 = (kk : ℤ) := (o9 5 (by omega)).trans ((o8 5 (by omega)).trans ((o7 5 (by omega)).trans l5_6))
  have l7_9 : σ9.loc 7 = ((2^kk*B : ℕ) : ℤ) := (o9 7 (by omega)).trans ((o8 7 (by omega)).trans a7)
  have l8_9 : σ9.loc 8 = ((4^M : ℕ) : ℤ) := (o9 8 (by omega)).trans a8
  have l1_9 : σ9.loc 1 = (g : ℤ) := a9
  have hCpos : 0 < 2^kk*B := by positivity
  set inp : ℕ → ℕ → ℕ → ℤ := fun c h f => mem (g+(c*2^kk+f)*4^M+h) with hinp
  have hsem0 : FwhtSem g kk (4^M) (2^kk*B) inp 0 σ9.mem := by
    rw [m9]; exact fwhtSem_initial (fun c hc f hf h hh => rfl)
  have hbd1 : ∀ i < 2^kk*B*2^kk*4^M, |σ9.mem (g+i)| ≤ 1 := by
    intro i hi; rw [m9]; simpa using hbd i (by rw [hT4]; exact hi)
  have hrange : OracleWalshInitializedRange live ((g : ℕ) : ℤ) ((2^kk*B*2^kk*4^M : ℕ) : ℤ) := by
    intro i h0 hi; exact hspan i h0 (by rw [hlen] at hi; exact hi)
  have hTw : ((2^kk*B*2^kk*4^M : ℕ) : ℤ) ≤ lim.word := hWb _ (by rw [← hT4]; exact hTT)
  have hloop := (h2q3k1ab_floop (lim := lim) (P := P) (d := d) (pStage := base+1) (pBlock := base+2)
    hb1 hb2 (by omega) (σ := σ9) (r := live) g kk (4^M) (2^kk*B) inp h4pos hCpos
    l1_9 l5_9 l7_9 l8_9 hsem0 hbd1 hrange (by rw [← hT4]; exact hsp) hsw hTw (hWb _ h2kT))
  refine IEnds.mono hloop (by
      have e : kk*(1+(74*(2^kk*B*2^kk*4^M)+30*kk+200)+7)+1+5 =
          74*(kk*(B*4^(M+kk)))+30*(kk*kk)+208*kk+6 := by rw [← hT4]; ring
      rw [e]; simp only [Expr.cost, Cond.cost]; omega) ?_
  rintro σL rL ⟨hsemL,hbdL,hfrL,hrL⟩
  subst rL
  refine ⟨fun y hy => ?_, fun z hz => hz, ?_, ?_, hspan⟩
  · rw [hfrL y (by unfold Outside at hy; rw [hT4] at hy; omega), m9]
  · intro Q hQ ρ hρ nb a h
    have hρB : ρ < B := by rw [hB]; exact (List.getElem?_eq_some_iff.mp hρ).1
    have hnb := (walshWordIndex kk nb).isLt
    have hfq := (walshWordIndex kk a).isLt
    have h1 := (walshWordIndex M h.1).isLt
    have h2 := (walshWordIndex M h.2).isLt
    have e4 : (4:ℕ)^M = 2^M*2^M := by rw [← mul_pow]; norm_num
    have hhh : (walshWordIndex M h.1).val+2^M*(walshWordIndex M h.2).val < 4^M := by
      rw [e4]
      have := Nat.mul_le_mul_left (2^M) (show (walshWordIndex M h.2).val+1 ≤ 2^M from h2)
      rw [Nat.mul_add, Nat.mul_one] at this
      clear * - this h1; omega
    have hc : ρ*2^kk+(walshWordIndex kk nb).val < 2^kk*B := by
      have := Nat.mul_le_mul_right (2^kk) (show ρ+1 ≤ B from hρB)
      have h3 := (walshWordIndex kk nb).isLt
      rw [Nat.add_mul, Nat.one_mul] at this
      rw [Nat.mul_comm (2^kk) B]
      clear * - this h3; omega
    have hh := hsemL (ρ*2^kk+(walshWordIndex kk nb).val) hc (walshWordIndex kk a).val hfq
      ((walshWordIndex M h.1).val+2^M*(walshWordIndex M h.2).val) hhh
    rw [Nat.div_eq_of_lt hfq, Nat.mod_eq_of_lt hfq, h2q3k1ab_final] at hh
    have eidx : g + h2q3k1a2RIdx ρ nb a h = g+((ρ*2^kk+(walshWordIndex kk nb).val)*2^kk+
        (walshWordIndex kk a).val)*4^M+((walshWordIndex M h.1).val+2^M*(walshWordIndex M h.2).val) := by
      unfold h2q3k1a2RIdx; simp only [h2q3k1ab_bits_eq]; ring
    rw [eidx, hh]
    unfold walshTransformBand
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [← hA Q hQ ρ hρ nb a' h]
    congr 1
    show mem _ = mem _
    congr 1
    unfold h2q3k1a2RIdx; simp only [h2q3k1ab_bits_eq]; ring
  · intro t ht
    simpa using hbdL t (by rw [hT4] at ht; exact ht)

/-- (B-3) `h2Q3K1a2_bFwht`. -/
theorem h2q3k1ab_bFwht_done : type_of% @h2Q3K1a2_bFwht :=
  ⟨500, ⟨fun A => h2q3k1abFwhtLib A.a3, 3, fun _ => rfl, ![0], fun A P b hown hinst _ => by
    have hb : A.a3 = b := by simpa using hown 0
    subst hb
    intro lim d M k B g v mem live hStd hd hw hB hT hsp
    exact h2q3k1ab_fwht_spec A.a3 P hinst lim d M k B g v mem live hStd hd hw hB hT hsp⟩⟩

#print axioms h2q3k1ab_bFwht_done

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aBandCat` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2Q3K1a2_bCat`

STATUS: `h2q3k1ab_bCat_done` (see below). Files `…BandCat{Math,Pc,ScanDef,ScanMem,ScanIter,Fin,TopDef,Top,
Run,Imeets,Post}`: the popcount procedure `pcbuild` (single loop, `t = 2^⌊log m⌋`, `pc[m] = pc[m - t] + 1`),
the scan (zero `sorted[m]`, read `g[m]` only through a conditional address into the zeroed slot, junk
store into `rank[m]`), and the driver (two `Sm.call`s).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

def h2q3k1abCatLib (base : ℕ) : Program :=
  [h2q3k1abCatProc (base+1) (base+2), h2q3k1abPcProc, h2q3k1abScProc]

theorem h2q3k1abCatLib_installed {P : Program} {base : ℕ} (h : Installed P base (h2q3k1abCatLib base)) :
    P[base+0]? = some (h2q3k1abCatProc (base+1) (base+2)) ∧ P[base+1]? = some h2q3k1abPcProc ∧
    P[base+2]? = some h2q3k1abScProc := by
  refine ⟨?_, ?_, ?_⟩
  · rw [h 0 (by simp [h2q3k1abCatLib])]; simp [h2q3k1abCatLib]
  · rw [h 1 (by simp [h2q3k1abCatLib])]; simp [h2q3k1abCatLib]
  · rw [h 2 (by simp [h2q3k1abCatLib])]; simp [h2q3k1abCatLib]

theorem h2q3k1ab_cat_spec (base : ℕ) (P : Program) (hInst : Installed P base (h2q3k1abCatLib base))
    (lim : Limits) (d M kk g pw out : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (hStd : Std lim)
    (hd : d+4 ≤ lim.depth) (hw : ((2^(M+kk+1) : ℕ) : ℤ) ≤ lim.word)
    (hgood : ∀ Q : WalshBandBlock M kk, mem (g+h2q3k1aMask Q.1) =
      if Q ∈ selectorPhysicalGoodCatalog M kk then 1 else 0)
    (hgs : oracleLightDenseSpan live g (2^(M+kk))) (hseg : Seg mem pw (powList 2 (M+kk+1)))
    (hps : oracleLightDenseSpan live pw (M+kk+1)) (hg : g+2^(M+kk) ≤ out) (hpw : pw+(M+kk+1) ≤ out)
    (hsp : out+h2q3k1a2CatLen (M+kk) ≤ lim.space) :
    IMeets lim P base d [(M : ℤ),(kk : ℤ),(g : ℤ),(pw : ℤ),(out : ℤ)] mem live
      (400*((M+kk+1)*2^(M+kk)))
      (fun _ μ' r' => (∀ y, Outside out (h2q3k1a2CatLen (M+kk)) y → μ' y = mem y) ∧ live ⊆ r' ∧
        H2Q3K1a2CatAt μ' r' M kk out) := by
  obtain ⟨hb0, hb1, hb2⟩ := h2q3k1abCatLib_installed hInst
  obtain ⟨hsw, h100⟩ := hStd
  set N := 2^(M+kk) with hN
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hLen : h2q3k1a2CatLen (M+kk) = 1+2*N := rfl
  rw [hLen] at hsp
  have hw2 : 2*N ≤ lim.word := by
    have : 2^(M+kk+1) = 2*N := by rw [hN]; ring
    rw [this] at hw; push_cast at hw; exact_mod_cast hw
  have hwnn : (0 : ℤ) ≤ lim.word := by omega
  have hB : ((lim.word.toNat : ℕ) : ℤ) ≤ lim.word := by omega
  have hspw : ((lim.space : ℕ) : ℤ) ≤ lim.word := hsw
  have hL : M+kk < N := Nat.lt_two_pow_self
  have hpwv : mem (pw+(M+kk)) = (N : ℤ) := by
    have := hseg (M+kk) (by simp [powList])
    rw [this]; simp [powList, hN]
  have hpwl : ((pw+(M+kk) : ℕ) : ℤ) ∈ live := by
    have := hps (M+kk) (by positivity) (by push_cast; omega)
    push_cast at this ⊢; exact this
  have hgn : ∀ m < N, h2q3k1abPc m = M → 0 ≤ mem (g+m) := by
    intro m hm hpc
    obtain ⟨Q, hQ⟩ := h2q3k1ab_exists_mask (n := M+kk) hm
    have hc : Q.card = M := by rw [← h2q3k1abPc_mask, hQ, hpc]
    have := hgood ⟨Q, hc⟩
    simp only [hQ] at this
    rw [this]; split_ifs <;> norm_num
  have hgl : ∀ m < N, h2q3k1abPc m = M → ((g+m : ℕ) : ℤ) ∈ live := by
    intro m hm _
    have := hgs m (by positivity) (by exact_mod_cast hm)
    push_cast at this ⊢; exact this
  have hbig : 2*N+2 ≤ lim.word.toNat := by omega
  refine (h2q3k1ab_cat_imeets (B := lim.word.toNat) (p := base) (p1 := base+1) (p2 := base+2) (by omega) hb0 hb1 hb2
    M kk g pw out N mem live rfl (by omega) hB hbig (by omega) (by omega) hg hpw hpwv hpwl hgn hgl).mono ?_ ?_
  · have : N ≤ (M+kk+1)*N := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨hf, hca⟩ := h2q3k1ab_cat_post M kk g out N mem r' rfl hgood hg h3
    refine ⟨?_, h2, ?_⟩
    · intro y hy; rw [h1]; exact hf y hy
    · rw [h1]; exact hca

/-- (B-1) `h2Q3K1a2_bCat`. -/
theorem h2q3k1ab_bCat_done : type_of% @h2Q3K1a2_bCat :=
  ⟨400, ⟨fun A => h2q3k1abCatLib A.a1, 3, fun _ => rfl, ![0], fun A P b hown hinst _ => by
    have hb : A.a1 = b := by simpa using hown 0
    subst hb
    intro lim d M kk g pw out mem live hStd hd hw hgood hgs hseg hps hg hpw hsp
    exact h2q3k1ab_cat_spec A.a1 P hinst lim d M kk g pw out mem live hStd hd hw hgood hgs hseg hps hg hpw hsp⟩⟩

#print axioms h2q3k1ab_bCat_done

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawBandsSrcMath` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw bands: pure math of the band source (part Src)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The leaf value from `(j, col)` and the middle code `mc` (`ss = slab·s`). -/
def l2wbvLeafV (n inner p side ss : ℕ) (R : ℕ → ℤ) (right : Bool) (j col mc : ℕ) : ℤ :=
  if j < n ∧ mc/p < inner then
    if right then
      (if ((mc%p : ℕ) : ℤ) = (-R (n*n+(j*n+(ss+mc/p)))-((side*col : ℕ) : ℤ))%(p : ℤ) then 1 else 0)
    else
      (if ((mc%p : ℕ) : ℤ) = (R (j*n+(ss+mc/p))+(col : ℤ))%(p : ℤ) then 1 else 0)
  else 0

theorem l2wbv_side_dvd (x : OracleInst) (hp : 0 < x.p) (hs : 1 ≤ x.s) :
    Nat.clog 4 x.p ≤ outer x hp := by
  refine le_trans ?_ (l2bk_outer_bounds x hp).1
  show Nat.clog 4 x.p ≤ Nat.clog 4 (x.s*x.p)
  exact Nat.clog_mono_right 4 (Nat.le_mul_of_pos_left _ hs)

theorem l2wbv_side_dvd_W (x : OracleInst) (hp : 0 < x.p) (hs : 1 ≤ x.s) :
    oracleUnitSide x.p ∣ pcB x hp*4^outer x hp := by
  have h := l2wbv_side_dvd x hp hs
  refine Dvd.dvd.mul_left ?_ _
  unfold oracleUnitSide
  have : (4:ℕ)^outer x hp = 2^(2*outer x hp) := by rw [pow_mul]; norm_num
  rw [this]
  exact Nat.pow_dvd_pow 2 (by omega)

theorem l2wbvSrcVal_eq_leaf (x : OracleInst) (hp : 0 < x.p) (hs : 1 ≤ x.s) (R : ℕ → ℤ)
    (slab : ℕ) (right : Bool) (band ρ : ℕ) (nb a : Fin (outer x hp) → Bool)
    (h : FoldMiddle (mid x hp)) :
    l2wbvSrcVal x hp R slab right band ρ nb a h =
      l2wbvLeafV x.n (min x.s (x.n-slab*x.s)) x.p (oracleUnitSide x.p) (slab*x.s) R right
        (band*((pcB x hp*4^outer x hp)/oracleUnitSide x.p)+
          (l2wbvWI a+2^outer x hp*(l2wbvWI nb+2^outer x hp*ρ))/oracleUnitSide x.p)
        ((l2wbvWI a+2^outer x hp*(l2wbvWI nb+2^outer x hp*ρ))%oracleUnitSide x.p)
        (l2wbvWI h.2+2^mid x hp*l2wbvWI h.1) := by
  obtain ⟨W',hW'⟩ := l2wbv_side_dvd_W x hp hs
  have hside : 0 < oracleUnitSide x.p := by unfold oracleUnitSide; positivity
  set side := oracleUnitSide x.p with hsd
  set t := l2wbvWI a+2^outer x hp*(l2wbvWI nb+2^outer x hp*ρ) with ht
  set mc := l2wbvWI h.2+2^mid x hp*l2wbvWI h.1 with hmc
  have hWd : (pcB x hp*4^outer x hp)/side = W' := by
    rw [hW']; exact Nat.mul_div_cancel_left _ hside
  have hr : band*(pcB x hp*4^outer x hp)+t = side*(band*W')+t := by rw [hW']; ring
  have hq : (band*(pcB x hp*4^outer x hp)+t)/side = band*W'+t/side := by
    rw [hr,Nat.mul_add_div hside]
  have hm : (band*(pcB x hp*4^outer x hp)+t)%side = t%side := by
    rw [hr,Nat.mul_add_mod]
  have hrn : (band*(pcB x hp*4^outer x hp)+t < x.n*side) ↔ (band*W'+t/side < x.n) := by
    rw [← hq,Nat.div_lt_iff_lt_mul hside]
  have hmq : (mc < min x.s (x.n-slab*x.s)*x.p) ↔ (mc/x.p < min x.s (x.n-slab*x.s)) := by
    rw [Nat.div_lt_iff_lt_mul hp]
  unfold l2wbvSrcVal l2wbvLeafV
  simp only [← hsd,← ht,← hmc]
  rw [hWd]
  simp only [hrn,hmq,hq,hm]

theorem l2wbvSrcVal_s0 (x : OracleInst) (hp : 0 < x.p) (hs : x.s = 0) (R : ℕ → ℤ) (slab : ℕ)
    (right : Bool) (band ρ : ℕ) (nb a : Fin (outer x hp) → Bool) (h : FoldMiddle (mid x hp)) :
    l2wbvSrcVal x hp R slab right band ρ nb a h = 0 := by
  unfold l2wbvSrcVal
  simp [hs]

theorem l2wbvSrcVal_band (x : OracleInst) (hp : 0 < x.p) (hB : 1 ≤ pcB x hp) (R : ℕ → ℤ)
    (slab : ℕ) (right : Bool) (band ρ : ℕ) (nb a : Fin (outer x hp) → Bool)
    (h : FoldMiddle (mid x hp)) (hb : x.n*oracleUnitSide x.p ≤ band) :
    l2wbvSrcVal x hp R slab right band ρ nb a h = 0 := by
  unfold l2wbvSrcVal
  have h1 : band ≤ band*(pcB x hp*4^outer x hp) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos hB (by positivity))
  have : ¬ band*(pcB x hp*4^outer x hp)+(l2wbvWI a+2^outer x hp*(l2wbvWI nb+2^outer x hp*ρ)) <
      x.n*oracleUnitSide x.p := by omega
  simp [this]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawBandsSrcLeaf` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw bands: the leaf of the band source (part Src)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

section Rules

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.l2wbvLt {σ : State} {r : Set ℤ} {T : ℕ} {a b : Expr} {za zb : ℤ} {s₁ s₂ : Stmt}
    {Q : State → Set ℤ → Prop} (ha : ESR lim σ r a za) (hb : ESR lim σ r b zb)
    (hT : (Cond.lt a b).cost+1 ≤ T)
    (h₁ : za < zb → IEnds lim P d s₁ σ r (T-((Cond.lt a b).cost+1)) Q)
    (h₂ : ¬ za < zb → IEnds lim P d s₂ σ r (T-((Cond.lt a b).cost+1)) Q) :
    IEnds lim P d (.ite (.lt a b) s₁ s₂) σ r T Q := by
  refine IEnds.ite ⟨ha.1,hb.1⟩ ⟨ha.2.2,hb.2.2⟩ (fun h => h₁ ?_) (fun h => h₂ ?_) hT
  · simpa [Cond.Holds,ha.2.1,hb.2.1] using h
  · simpa [Cond.Holds,ha.2.1,hb.2.1] using h

theorem IEnds.l2wbvEq {σ : State} {r : Set ℤ} {T : ℕ} {a b : Expr} {za zb : ℤ} {s₁ s₂ : Stmt}
    {Q : State → Set ℤ → Prop} (ha : ESR lim σ r a za) (hb : ESR lim σ r b zb)
    (hT : (Cond.eq a b).cost+1 ≤ T)
    (h₁ : za = zb → IEnds lim P d s₁ σ r (T-((Cond.eq a b).cost+1)) Q)
    (h₂ : ¬ za = zb → IEnds lim P d s₂ σ r (T-((Cond.eq a b).cost+1)) Q) :
    IEnds lim P d (.ite (.eq a b) s₁ s₂) σ r T Q := by
  refine IEnds.ite ⟨ha.1,hb.1⟩ ⟨ha.2.2,hb.2.2⟩ (fun h => h₁ ?_) (fun h => h₂ ?_) hT
  · simpa [Cond.Holds,ha.2.1,hb.2.1] using h
  · simpa [Cond.Holds,ha.2.1,hb.2.1] using h

end Rules

theorem l2wbv_negmod_nat (y p : ℕ) (hp : 0 < p) :
    (-(y:ℤ)) % (p:ℤ) = (((if y%p=0 then 0 else p-y%p : ℕ)) : ℤ) := by
  have hp' : (0:ℤ) < p := by exact_mod_cast hp
  have hlt := Nat.mod_lt y hp
  split_ifs with h
  · have : (p:ℤ) ∣ y := by exact_mod_cast Nat.dvd_of_mod_eq_zero h
    have : (p:ℤ) ∣ -(y:ℤ) := (dvd_neg).mpr this
    simpa using Int.emod_eq_zero_of_dvd this
  · have e : (y:ℤ) = p*(y/p : ℕ) + (y%p : ℕ) := by exact_mod_cast (Nat.div_add_mod y p).symm
    have : (-(y:ℤ)) = (p:ℤ)*(-((y/p : ℕ):ℤ)-1) + ((p-y%p : ℕ):ℤ) := by
      rw [Nat.cast_sub hlt.le]; push_cast at e ⊢; linarith
    rw [this, Int.mul_add_emod_self_left]
    exact Int.emod_eq_of_lt (by positivity) (by
      have : 0 < y%p := Nat.pos_of_ne_zero h
      omega)

/-- The leaf: `[j,col,tt,z,n,p,mu,ss,inner,rt1,off,neg] ↦ 0/1`. -/
def l2wbvLeafBody (pDiv : ℕ) : Stmt :=
  .ite (.lt (v 0) (v 4))
    (.ite (.lt (v 2) (v 8))
      (.set 12 (v 7 +' v 2) ;; .set 13 (v 0 *' v 4 +' v 12) ;;
       .set 14 (M (v 9 +' v 10 +' v 13)) ;; .set 15 (v 14 +' v 6 *' v 1) ;;
       .call pDiv [v 15, v 5] 16 ;; .set 17 (v 15 -' v 5 *' v 16) ;;
       .ite (.eq (v 11) (k 1))
         (.ite (.eq (v 17) (k 0)) (.set 18 (k 0)) (.set 18 (v 5 -' v 17)))
         (.set 18 (v 17)) ;;
       .ite (.eq (v 3) (v 18)) (.set 0 (k 1)) (.set 0 (k 0)))
      (.set 0 (k 0)))
    (.set 0 (k 0))

set_option maxHeartbeats 16000000 in
theorem l2wbv_leaf_imeets {lim : Limits} {P : Program} {d pL pD : ℕ}
    (hL : P[pL]? = some (l2wbvLeafBody pD)) (hD : P[pD]? = some l2wbvDivBody) (hd : d+1 < lim.depth)
    {μ : ℕ → ℤ} {r : Set ℤ} (R : ℕ → ℤ) (right : Bool) (j col tt z n p mu ss inner rt1 off neg side mc : ℕ)
    (hp : 0 < p) (hz : z < p) (hmc1 : mc/p = tt) (hmc2 : mc%p = z)
    (hmu : mu = if right then side else 1) (hoff : off = if right then n*n else 0)
    (hneg : neg = if right then 1 else 0) (hmuc : mu*col < 4*p)
    (hss : j < n → tt < inner → ss+inner ≤ n)
    (hR : ∀ i < 2*(n*n), ((rt1+i : ℕ) : ℤ) ∈ r ∧ μ (rt1+i) = R i ∧ ∃ Rn : ℕ, R i = Rn ∧ Rn < p)
    (hsp : rt1+2*(n*n) ≤ lim.space)
    (hW : ((rt1+2*(n*n)+6*p+16 : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P pL d [(j : ℤ),col,tt,z,n,p,mu,ss,inner,rt1,off,neg] μ r 400
      fun ret μ' r' =>
        ret = l2wbvLeafV n inner p side ss R right j col mc ∧ μ' = μ ∧ r' = r := by
  refine IMeets.of_body hL ?_
  unfold l2wbvLeafBody
  have hWn : ∀ m : ℕ, m ≤ rt1+2*(n*n)+6*p+16 → (m : ℤ) ≤ lim.word :=
    fun m hm => le_trans (by exact_mod_cast hm) hW
  have hnn : n ≤ n*n ∨ n = 0 := by
    rcases Nat.eq_zero_or_pos n with h|h
    · exact Or.inr h
    · exact Or.inl (Nat.le_mul_of_pos_left _ h)
  set σ0 : State := ⟨frame [(j : ℤ),col,tt,z,n,p,mu,ss,inner,rt1,off,neg],μ⟩ with hσ0
  have f0 : σ0.loc 0 = (j : ℤ) := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = (col : ℤ) := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = (tt : ℤ) := by simp [hσ0,frame]
  have f3 : σ0.loc 3 = (z : ℤ) := by simp [hσ0,frame]
  have f4 : σ0.loc 4 = (n : ℤ) := by simp [hσ0,frame]
  have f5 : σ0.loc 5 = (p : ℤ) := by simp [hσ0,frame]
  have f6 : σ0.loc 6 = (mu : ℤ) := by simp [hσ0,frame]
  have f7 : σ0.loc 7 = (ss : ℤ) := by simp [hσ0,frame]
  have f8 : σ0.loc 8 = (inner : ℤ) := by simp [hσ0,frame]
  have f9 : σ0.loc 9 = (rt1 : ℤ) := by simp [hσ0,frame]
  have f10 : σ0.loc 10 = (off : ℤ) := by simp [hσ0,frame]
  have f11 : σ0.loc 11 = (neg : ℤ) := by simp [hσ0,frame]
  have hzero : ¬ (j < n ∧ tt < inner) → l2wbvLeafV n inner p side ss R right j col mc = 0 := by
    intro h
    unfold l2wbvLeafV
    rw [if_neg (by rw [hmc1]; exact h)]
  have fin0 : ∀ (σ : State) (r' : Set ℤ) (Q0 : ℤ), Q0 = 0 → ESR lim σ r' (k 0) 0 := fun σ r' _ _ =>
    ESR.const (n := 0) (by simpa using hWn 0 (by omega))
  refine IEnds.l2wbvLt (ESR.var f0) (ESR.var f4) (by simp [Cond.cost,Expr.cost]) (fun hj => ?_) (fun hj => ?_)
  swap
  · refine IEnds.l2wbrSetJ (x := 0) (ESR.const (n := 0) (hWn 0 (by omega)))
      (by simp [Cond.cost,Expr.cost]) fun σ' a' o' n' => ⟨?_,n',rfl⟩
    rw [a',hzero (by intro h; exact hj (by exact_mod_cast h.1))]; simp
  have hj' : j < n := by exact_mod_cast hj
  refine IEnds.l2wbvLt (ESR.var f2) (ESR.var f8) (by simp [Cond.cost,Expr.cost]) (fun hj2 => ?_) (fun hj2 => ?_)
  swap
  · refine IEnds.l2wbrSetJ (x := 0) (ESR.const (n := 0) (hWn 0 (by omega)))
      (by simp [Cond.cost,Expr.cost]) fun σ' a' o' n' => ⟨?_,n',rfl⟩
    rw [a',hzero (by intro h; exact hj2 (by exact_mod_cast h.2))]; simp
  have htt : tt < inner := by exact_mod_cast hj2
  have hssn : ss+tt < n := by have := hss hj' htt; omega
  have hnn1 : 1 ≤ n := by omega
  have hnn2 : n ≤ n*n := Nat.le_mul_of_pos_left _ hnn1
  have hidx : j*n+(ss+tt) < n*n := by
    have : (j+1)*n ≤ n*n := Nat.mul_le_mul_right _ hj'
    nlinarith
  have hlive : ∀ i < 2*(n*n), ((rt1+i : ℕ) : ℤ) ∈ r := fun i hi => (hR i hi).1
  -- `12 := ss+tt`
  refine IEnds.setG (x := 12) (ESR.addN (ESR.var f7) (ESR.var f2) (hWn _ (by omega)))
    (by simp [Cond.cost,Expr.cost]) fun σ1 a1 o1 n1 => ?_
  have m1 : σ1.mem = μ := n1
  -- `13 := j*n+(ss+tt)`
  refine IEnds.setG (x := 13) (ESR.addN (ESR.mulN (ESR.var ((o1 0 (by omega)).trans f0))
    (ESR.var ((o1 4 (by omega)).trans f4)) (hWn _ (by nlinarith))) (ESR.var a1) (hWn _ (by omega)))
    (by simp [Cond.cost,Expr.cost]) fun σ2 a2 o2 n2 => ?_
  have m2 : σ2.mem = μ := n2.trans m1
  -- `14 := R`
  have hi2 : off+(j*n+(ss+tt)) < 2*(n*n) := by
    rw [hoff]; split_ifs <;> omega
  obtain ⟨-,hμR,Rn,hRR,hRp⟩ := hR _ hi2
  have hRn : μ (rt1+(off+(j*n+(ss+tt)))) = Rn := hμR.trans hRR
  have hadr : ESR lim σ2 r (v 9 +' v 10 +' v 13) (((rt1+off+(j*n+(ss+tt)) : ℕ) : ℤ)) :=
    ESR.addN (ESR.addN (ESR.var ((o2 9 (by omega)).trans ((o1 9 (by omega)).trans f9)))
      (ESR.var ((o2 10 (by omega)).trans ((o1 10 (by omega)).trans f10))) (hWn _ (by omega)))
      (ESR.var a2) (hWn _ (by omega))
  have hadr' : rt1+off+(j*n+(ss+tt)) = rt1+(off+(j*n+(ss+tt))) := by omega
  refine IEnds.setG (x := 14) (ESR.load (w := (Rn : ℤ)) hadr (by omega)
    (by rw [m2,hadr']; exact hRn) (by rw [hadr']; exact hlive _ hi2))
    (by simp [Cond.cost,Expr.cost]) fun σ3 a3 o3 n3 => ?_
  have m3 : σ3.mem = μ := n3.trans m2
  have hy5 : Rn+mu*col < 5*p := by omega
  -- `15 := R+mu*col`
  have l6 : σ3.loc 6 = (mu : ℤ) := (o3 6 (by omega)).trans ((o2 6 (by omega)).trans ((o1 6 (by omega)).trans f6))
  have l1 : σ3.loc 1 = (col : ℤ) := (o3 1 (by omega)).trans ((o2 1 (by omega)).trans ((o1 1 (by omega)).trans f1))
  have hmw : mu*col ≤ 4*p := hmuc.le
  refine IEnds.setG (x := 15) (ESR.addN (ESR.var a3) (ESR.mulN (ESR.var l6) (ESR.var l1) (hWn _ (by omega)))
    (hWn _ (by omega))) (by simp [Cond.cost,Expr.cost]) fun σ4 a4 o4 n4 => ?_
  have m4 : σ4.mem = μ := n4.trans m3
  have l5 : σ4.loc 5 = (p : ℤ) := (o4 5 (by omega)).trans ((o3 5 (by omega)).trans ((o2 5 (by omega)).trans
    ((o1 5 (by omega)).trans f5)))
  -- `16 := (R+mu*col)/p`
  have hq4 : (Rn+mu*col)/p ≤ 4 := by
    have : (Rn+mu*col)/p < 5 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    omega
  have hD' := l2wbv_div_imeets (lim := lim) (P := P) (d := d+1) (μ := σ4.mem) (r := r) (a := Rn+mu*col)
    (dv := p) hD (hWn _ (by omega))
  refine IEnds.callG (x := 16) hD' (.cons (ESR.var a4) (.cons (ESR.var l5) .nil)) (by omega)
    (by simp [Cond.cost,Expr.cost,l2wbvDivTime]; omega) fun ret μ' r' ⟨hret,hμ',hr'⟩ σ5 a5 o5 n5 => ?_
  subst r'
  have m5 : σ5.mem = μ := by rw [n5,hμ',m4]
  have a15 : σ5.loc 15 = ((Rn+mu*col : ℕ) : ℤ) := (o5 15 (by omega)).trans a4
  have l5' : σ5.loc 5 = (p : ℤ) := (o5 5 (by omega)).trans l5
  -- `17 := y mod p`
  have hle : p*((Rn+mu*col)/p) ≤ Rn+mu*col := Nat.mul_div_le _ _
  have hpq : p*((Rn+mu*col)/p) ≤ 5*p := by nlinarith
  refine IEnds.setG (x := 17) ((ESR.subN (ESR.var a15) (ESR.mulN (ESR.var l5') (ESR.var (a5.trans hret))
    (hWn _ (by omega))) hle (hWn _ (by omega))).l2wbrTo (z' := (((Rn+mu*col)%p : ℕ) : ℤ))
    (by rw [← Nat.mod_eq_sub_mul_div])) (by simp [Cond.cost,Expr.cost,l2wbvDivTime]; omega) fun σ6 a6 o6 n6 => ?_
  have m6 : σ6.mem = μ := n6.trans m5
  have l11 : σ6.loc 11 = ((if right then 1 else 0 : ℕ) : ℤ) := by
    rw [(o6 11 (by omega)).trans ((o5 11 (by omega)).trans ((o4 11 (by omega)).trans ((o3 11 (by omega)).trans
      ((o2 11 (by omega)).trans ((o1 11 (by omega)).trans f11))))),hneg]
  have l3 : σ6.loc 3 = (z : ℤ) := (o6 3 (by omega)).trans ((o5 3 (by omega)).trans ((o4 3 (by omega)).trans
    ((o3 3 (by omega)).trans ((o2 3 (by omega)).trans ((o1 3 (by omega)).trans f3)))))
  have l5'' : σ6.loc 5 = (p : ℤ) := (o6 5 (by omega)).trans l5'
  have hym : (Rn+mu*col)%p < p := Nat.mod_lt _ hp
  set ym := (Rn+mu*col)%p with hymdef
  set tg : ℕ := if right then (if ym = 0 then 0 else p-ym) else ym with htg
  have hVv : l2wbvLeafV n inner p side ss R right j col mc =
      if (z : ℤ) = (tg : ℤ) then 1 else 0 := by
    unfold l2wbvLeafV
    rw [if_pos ⟨hj',by rw [hmc1]; exact htt⟩,hmc1,hmc2]
    cases right
    · simp only [Bool.false_eq_true,if_false] at hoff hmu htg ⊢
      have : R (j*n+(ss+tt)) = Rn := by simpa [hoff] using hRR
      simp only [this]
      have e : ((Rn : ℤ)+(col : ℤ)) % (p : ℤ) = ((ym : ℕ) : ℤ) := by
        rw [hymdef,hmu]; push_cast; simp
      simp only [e,htg]
    · simp only [if_true] at hoff hmu htg ⊢
      have : R (n*n+(j*n+(ss+tt))) = Rn := by simpa [hoff] using hRR
      simp only [this]
      have e : (-(Rn : ℤ)-((side*col : ℕ) : ℤ)) % (p : ℤ) = ((tg : ℕ) : ℤ) := by
        have : (-(Rn : ℤ)-((side*col : ℕ) : ℤ)) = -(((Rn+mu*col : ℕ)) : ℤ) := by
          rw [hmu]; push_cast; try ring
        rw [this,l2wbv_negmod_nat _ _ hp,htg]
        try simp
      simp only [e]
  have step18 : IEnds lim P d (.ite (.eq (v 11) (k 1))
         (.ite (.eq (v 17) (k 0)) (.set 18 (k 0)) (.set 18 (v 5 -' v 17)))
         (.set 18 (v 17))) σ6 r 100
      (fun σ' r' => σ'.loc 18 = (tg : ℤ) ∧ σ'.loc 3 = (z : ℤ) ∧ σ'.mem = μ ∧ r' = r) := by
    refine IEnds.l2wbvEq (ESR.var l11) (ESR.const (n := 1) (hWn _ (by omega)))
      (by simp [Cond.cost,Expr.cost]) (fun he => ?_) (fun he => ?_)
    · have hr : right = true := by
        cases right
        · simp at he
        · rfl
      subst hr
      refine IEnds.l2wbvEq (ESR.var a6) (ESR.const (n := 0) (hWn _ (by omega)))
        (by simp [Cond.cost,Expr.cost]) (fun he0 => ?_) (fun he0 => ?_)
      · have : ym = 0 := by simpa using he0
        refine IEnds.l2wbrSetJ (x := 18) (ESR.const (n := 0) (hWn _ (by omega)))
          (by simp [Cond.cost,Expr.cost]) fun σ' a' o' n' => ⟨?_,(o' 3 (by omega)).trans l3,n'.trans m6,rfl⟩
        rw [a',htg]; simp [this]
      · have : ym ≠ 0 := by intro h; apply he0; simp [h]
        refine IEnds.l2wbrSetJ (x := 18) ((ESR.subN (ESR.var l5'') (ESR.var a6) (by omega) (hWn _ (by omega))))
          (by simp [Cond.cost,Expr.cost]) fun σ' a' o' n' => ⟨?_,(o' 3 (by omega)).trans l3,n'.trans m6,rfl⟩
        rw [a',htg]; simp [this]
    · have hr : right = false := by
        cases right
        · rfl
        · simp at he
      subst hr
      refine IEnds.l2wbrSetJ (x := 18) (ESR.var a6)
        (by simp [Cond.cost,Expr.cost]) fun σ' a' o' n' => ⟨?_,(o' 3 (by omega)).trans l3,n'.trans m6,rfl⟩
      rw [a',htg]; simp
  refine IEnds.seq 100 step18 ?_ (by simp [Cond.cost,Expr.cost,l2wbvDivTime]; omega)
  rintro σ7 r7 ⟨b18,b3,bm,hr7⟩
  subst hr7
  refine IEnds.l2wbvEq (ESR.var b3) (ESR.var b18) (by simp [Cond.cost,Expr.cost,l2wbvDivTime]; omega)
    (fun he => ?_) (fun he => ?_)
  · refine IEnds.l2wbrSetJ (x := 0) (ESR.const (n := 1) (hWn _ (by omega)))
      (by simp [Cond.cost,Expr.cost,l2wbvDivTime]; omega) fun σ' a' o' n' => ⟨?_,n'.trans bm,rfl⟩
    rw [a',hVv,if_pos (by exact_mod_cast he)]; simp
  · refine IEnds.l2wbrSetJ (x := 0) (ESR.const (n := 0) (hWn _ (by omega)))
      (by simp [Cond.cost,Expr.cost,l2wbvDivTime]; omega) fun σ' a' o' n' => ⟨?_,n'.trans bm,rfl⟩
    rw [a',hVv,if_neg (by exact_mod_cast he)]; simp

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawBandsSrcDefs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw bands: the band source (part Src), shared definitions
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The guarded start row. -/
def srcJ0 (n side c k B band : ℕ) : ℕ :=
  if c ≤ k ∧ band < n*side then band*(B*2^(2*k-c)) else n

def srcSS (n s slab : ℕ) : ℕ := if slab < n then slab*s else 0

def srcInner (n s slab : ℕ) : ℕ := if slab < n ∧ slab*s < n then min s (n-slab*s) else 0

/-- The block leaf values. -/
def srcV (n p side ss inner : ℕ) (R : ℕ → ℤ) (right : Bool) (j0 side' t m : ℕ) : ℤ :=
  l2wbvLeafV n inner p side ss R right (j0+t/side') (t%side') m

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawBandsSrcBlock` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw bands: one block of the band source (part Src)

For one `(j, col)` the block writes the `S² = 4^M` words of the middle codes `mc = lo·S+hi`
at `AT + lo + S·hi` (the middle layout is transposed), with the odometer `(tt, z) = (mc/p, mc%p)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- The data of one block. -/
structure BlkD where
  right : Bool
  n : ℕ
  p : ℕ
  mu : ℕ
  ss : ℕ
  inner : ℕ
  rt1 : ℕ
  off : ℕ
  neg : ℕ
  S : ℕ
  AT : ℕ
  j : ℕ
  col : ℕ
  side : ℕ
  R : ℕ → ℤ

def BlkD.V (D : BlkD) (m : ℕ) : ℤ := l2wbvLeafV D.n D.inner D.p D.side D.ss D.R D.right D.j D.col m

/-- The block code. Locals: `0 j, 1 col, 2 AT, 3 n, 4 p, 5 mu, 6 ss, 7 inner, 8 rt1, 9 off, 10 neg,
11 S`; `13 tt, 14 z, 15 lo, 16 hi, 18 value`. -/
def l2wbvBlockBody (pLeaf : ℕ) : Stmt :=
  .set 13 (k 0) ;; .set 14 (k 0) ;;
  Stmt.for 15 (v 11) (
    Stmt.for 16 (v 11) (
      .call pLeaf [v 0,v 1,v 13,v 14,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10] 18 ;;
      .store (v 2 +' v 15 +' v 11 *' v 16) (v 18) ;;
      .set 14 (v 14 +' k 1) ;;
      .ite (.eq (v 14) (v 4)) (.set 14 (k 0) ;; .set 13 (v 13 +' k 1)) .skip)) ;;
  .set 0 (k 0)

/-- The invariant after `m` words. -/
def BlkInv (D : BlkD) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (m : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  r0 ⊆ r ∧ (∀ z, (z < D.AT ∨ D.AT+D.S*D.S ≤ z) → σ.mem z = μ0 z) ∧
  (∀ m' < m, ((D.AT+m'/D.S+D.S*(m'%D.S) : ℕ) : ℤ) ∈ r ∧
    σ.mem (D.AT+m'/D.S+D.S*(m'%D.S)) = D.V m') ∧
  σ.loc 0 = D.j ∧ σ.loc 1 = D.col ∧ σ.loc 2 = D.AT ∧ σ.loc 3 = D.n ∧ σ.loc 4 = D.p ∧
  σ.loc 5 = D.mu ∧ σ.loc 6 = D.ss ∧ σ.loc 7 = D.inner ∧ σ.loc 8 = D.rt1 ∧ σ.loc 9 = D.off ∧
  σ.loc 10 = D.neg ∧ σ.loc 11 = D.S ∧ σ.loc 13 = ((m/D.p : ℕ) : ℤ) ∧ σ.loc 14 = ((m%D.p : ℕ) : ℤ)

/-- The static hypotheses of a block. -/
structure BlkOK (lim : Limits) (D : BlkD) (μ0 : ℕ → ℤ) (r0 : Set ℤ) : Prop where
  hp : 0 < D.p
  hmu : D.mu = if D.right then D.side else 1
  hoff : D.off = if D.right then D.n*D.n else 0
  hneg : D.neg = if D.right then 1 else 0
  hmuc : D.mu*D.col < 4*D.p
  hss : D.j < D.n → ∀ tt, tt < D.inner → D.ss+D.inner ≤ D.n
  hS : 0 < D.S
  hSp : D.AT+D.S*D.S ≤ lim.space
  hRlt : D.rt1+2*(D.n*D.n) ≤ D.AT
  hW : ((D.AT+D.S*D.S+6*D.p+16 : ℕ) : ℤ) ≤ lim.word
  hR0 : ∀ i < 2*(D.n*D.n), ((D.rt1+i : ℕ) : ℤ) ∈ r0 ∧ μ0 (D.rt1+i) = D.R i ∧
    ∃ Rn : ℕ, D.R i = Rn ∧ Rn < D.p

theorem blk_odo (m p : ℕ) (hp : 0 < p) :
    (m%p+1 = p → (m+1)/p = m/p+1 ∧ (m+1)%p = 0) ∧
    (m%p+1 ≠ p → (m+1)/p = m/p ∧ (m+1)%p = m%p+1) := by
  have h1 := Nat.mod_lt m hp
  have h2 := Nat.div_add_mod m p
  set q := m/p
  set z := m%p
  have e : m+1 = p*q+(z+1) := by omega
  constructor
  · intro h
    rw [e,h,Nat.mul_add_div hp,Nat.div_self hp,Nat.mul_add_mod_self_left,Nat.mod_self]
    simp
  · intro h
    have h3 : z+1 < p := by omega
    rw [e,Nat.mul_add_div hp,Nat.div_eq_of_lt h3,Nat.mul_add_mod,Nat.mod_eq_of_lt h3]
    simp

theorem blk_addr_inj (S a b a' b' : ℕ) (ha : a < S) (ha' : a' < S) (h : a'+S*b' = a+S*b) :
    a' = a ∧ b' = b := by
  have hS : 0 < S := by omega
  have e1 : (a'+S*b')/S = b' := by
    rw [Nat.add_mul_div_left _ _ hS,Nat.div_eq_of_lt ha']; simp
  have e2 : (a+S*b)/S = b := by
    rw [Nat.add_mul_div_left _ _ hS,Nat.div_eq_of_lt ha]; simp
  have hb : b' = b := by rw [← e1,← e2,h]
  subst hb
  exact ⟨by omega,rfl⟩

theorem blk_mdecomp (S lo h : ℕ) (hh : h < S) : (lo*S+h)/S = lo ∧ (lo*S+h)%S = h := by
  have hS : 0 < S := by omega
  refine ⟨?_,?_⟩
  · rw [Nat.mul_comm,Nat.mul_add_div hS,Nat.div_eq_of_lt hh]; simp
  · rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hh]

set_option maxHeartbeats 16000000 in
theorem l2wbv_block_round {lim : Limits} {P : Program} {d pLeaf pDiv : ℕ}
    (hL : P[pLeaf]? = some (l2wbvLeafBody pDiv)) (hD : P[pDiv]? = some l2wbvDivBody)
    (hd : d+2 < lim.depth) {D : BlkD} {μ0 : ℕ → ℤ} {r0 : Set ℤ} (K : BlkOK lim D μ0 r0)
    (lo h : ℕ) (hlo : lo < D.S) (hh : h < D.S) (σ : State) (r : Set ℤ)
    (hl15 : σ.loc 15 = lo) (hl16 : σ.loc 16 = h) (hI : BlkInv D μ0 r0 (lo*D.S+h) σ r) :
    IEnds lim P d
      (.call pLeaf [v 0,v 1,v 13,v 14,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10] 18 ;;
        .store (v 2 +' v 15 +' v 11 *' v 16) (v 18) ;;
        .set 14 (v 14 +' k 1) ;;
        .ite (.eq (v 14) (v 4)) (.set 14 (k 0) ;; .set 13 (v 13 +' k 1)) .skip) σ r 600
      (fun σ' r' => BlkInv D μ0 r0 (lo*D.S+h+1) σ' r' ∧ σ'.loc 15 = lo ∧ σ'.loc 16 = h) := by
  obtain ⟨hr0,hfr,hdone,l0,l1,l2,l3,l4,l5,l6,l7,l8,l9,l10,l11,l13,l14⟩ := hI
  have hp := K.hp
  have hSS : D.S*D.S ≤ D.S*D.S := le_rfl
  set m := lo*D.S+h with hm
  obtain ⟨hm1,hm2⟩ := blk_mdecomp D.S lo h hh
  have hmS : m < D.S*D.S := by
    have : (lo+1)*D.S ≤ D.S*D.S := Nat.mul_le_mul_right _ hlo
    have e : (lo+1)*D.S = lo*D.S + D.S := by ring
    omega
  have hWn : ∀ z : ℕ, z ≤ D.AT+D.S*D.S+6*D.p+16 → (z : ℤ) ≤ lim.word :=
    fun z hz => le_trans (by exact_mod_cast hz) K.hW
  have hRn : ∀ i < 2*(D.n*D.n), ((D.rt1+i : ℕ) : ℤ) ∈ r ∧ σ.mem (D.rt1+i) = D.R i ∧
      ∃ Rn : ℕ, D.R i = Rn ∧ Rn < D.p := by
    intro i hi
    obtain ⟨a,b,c⟩ := K.hR0 i hi
    exact ⟨hr0 a,by rw [hfr _ (Or.inl (by have := K.hRlt; omega))]; exact b,c⟩
  have hLeaf := l2wbv_leaf_imeets (lim := lim) (P := P) (d := d+1) (pL := pLeaf) (pD := pDiv) hL hD
    (by omega) (μ := σ.mem) (r := r) D.R D.right D.j D.col (m/D.p) (m%D.p) D.n D.p D.mu D.ss D.inner
    D.rt1 D.off D.neg D.side m hp (Nat.mod_lt _ hp) rfl rfl K.hmu K.hoff K.hneg K.hmuc
    (fun hj htt => K.hss hj _ htt) hRn (by have := K.hRlt; have := K.hSp; omega)
    (hWn _ (by have := K.hRlt; omega))
  refine IEnds.callG (x := 18) hLeaf
    (.cons (ESR.var l0) (.cons (ESR.var l1) (.cons (ESR.var l13) (.cons (ESR.var l14)
    (.cons (ESR.var l3) (.cons (ESR.var l4) (.cons (ESR.var l5) (.cons (ESR.var l6)
    (.cons (ESR.var l7) (.cons (ESR.var l8) (.cons (ESR.var l9) (.cons (ESR.var l10) .nil))))))))))))
    (by omega) (by simp [Expr.cost]) fun ret μ' r' ⟨hret,hμ',hr'⟩ σ1 a1 o1 n1 => ?_
  subst r'
  have m1 : σ1.mem = σ.mem := by rw [n1,hμ']
  have hbd : D.AT+lo+D.S*h < D.AT+D.S*D.S := by
    have : (h+1)*D.S ≤ D.S*D.S := Nat.mul_le_mul_right _ hh
    have e : (h+1)*D.S = D.S*h + D.S := by ring
    omega
  have hbl : D.AT ≤ D.AT+lo+D.S*h := by omega
  have hVm : σ1.loc 18 = D.V m := a1.trans hret
  have hdone : ∀ σ' : State, σ'.mem (D.AT+lo+D.S*h) = D.V m →
      (∀ y, y ≠ D.AT+lo+D.S*h → σ'.mem y = σ.mem y) →
      (∀ y, y ≠ 13 → y ≠ 14 → y ≠ 18 → σ'.loc y = σ.loc y) →
      σ'.loc 13 = (((m+1)/D.p : ℕ) : ℤ) → σ'.loc 14 = (((m+1)%D.p : ℕ) : ℤ) →
      BlkInv D μ0 r0 (m+1) σ' (insert ((D.AT+lo+D.S*h : ℕ) : ℤ) r) ∧ σ'.loc 15 = lo ∧ σ'.loc 16 = h := by
    intro σ' hmb hmo hlo' h13 h14
    refine ⟨⟨hr0.trans (Set.subset_insert _ _),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,h13,h14⟩,?_,?_⟩
    · intro z hz
      rw [hmo z (by omega),hfr z hz]
    · intro m' hm'
      by_cases hmm : m' = m
      · subst hmm
        rw [hm1,hm2]
        exact ⟨Set.mem_insert _ _,hmb⟩
      · have hm'' : m' < m := by omega
        have hm'S : m' < D.S*D.S := by omega
        have hne : D.AT+m'/D.S+D.S*(m'%D.S) ≠ D.AT+lo+D.S*h := by
          intro heq
          have hlt : m'/D.S < D.S := (Nat.div_lt_iff_lt_mul K.hS).mpr hm'S
          obtain ⟨e1,e2⟩ := blk_addr_inj D.S lo h (m'/D.S) (m'%D.S) hlo hlt (by omega)
          apply hmm
          have := Nat.div_add_mod m' D.S
          rw [e1,e2] at this
          rw [← this,hm]; ring
        obtain ⟨hmem,hval⟩ := hdone m' hm''
        exact ⟨Set.mem_insert_of_mem _ hmem,by rw [hmo _ hne]; exact hval⟩
    · exact (hlo' 0 (by omega) (by omega) (by omega)).trans l0
    · exact (hlo' 1 (by omega) (by omega) (by omega)).trans l1
    · exact (hlo' 2 (by omega) (by omega) (by omega)).trans l2
    · exact (hlo' 3 (by omega) (by omega) (by omega)).trans l3
    · exact (hlo' 4 (by omega) (by omega) (by omega)).trans l4
    · exact (hlo' 5 (by omega) (by omega) (by omega)).trans l5
    · exact (hlo' 6 (by omega) (by omega) (by omega)).trans l6
    · exact (hlo' 7 (by omega) (by omega) (by omega)).trans l7
    · exact (hlo' 8 (by omega) (by omega) (by omega)).trans l8
    · exact (hlo' 9 (by omega) (by omega) (by omega)).trans l9
    · exact (hlo' 10 (by omega) (by omega) (by omega)).trans l10
    · exact (hlo' 11 (by omega) (by omega) (by omega)).trans l11
    · exact (hlo' 15 (by omega) (by omega) (by omega)).trans hl15
    · exact (hlo' 16 (by omega) (by omega) (by omega)).trans hl16
  have hSh : D.S*h ≤ D.S*D.S := Nat.mul_le_mul_left _ hh.le
  have hmp : m%D.p < D.p := Nat.mod_lt m hp
  have hmd : m/D.p ≤ m := Nat.div_le_self _ _
  have l2' : σ1.loc 2 = (D.AT : ℤ) := (o1 2 (by omega)).trans l2
  have l15' : σ1.loc 15 = (lo : ℤ) := (o1 15 (by omega)).trans hl15
  have l11' : σ1.loc 11 = (D.S : ℤ) := (o1 11 (by omega)).trans l11
  have l16' : σ1.loc 16 = (h : ℤ) := (o1 16 (by omega)).trans hl16
  have l14' : σ1.loc 14 = ((m%D.p : ℕ) : ℤ) := (o1 14 (by omega)).trans l14
  have l13' : σ1.loc 13 = ((m/D.p : ℕ) : ℤ) := (o1 13 (by omega)).trans l13
  have l4' : σ1.loc 4 = (D.p : ℤ) := (o1 4 (by omega)).trans l4
  refine IEnds.storeG (b := D.AT+lo+D.S*h) (z := D.V m)
    (ESR.addN (ESR.addN (ESR.var l2') (ESR.var l15') (hWn _ (by omega)))
      (ESR.mulN (ESR.var l11') (ESR.var l16') (hWn _ (by omega))) (hWn _ (by omega)))
    (ESR.var hVm) (by have := K.hSp; omega) (by simp [Expr.cost]) fun σ2 hl2 hm2 ho2 => ?_
  have hlo2 : ∀ y, σ2.loc y = σ1.loc y := fun y => congrFun hl2 y
  have hmo2 : ∀ y, y ≠ D.AT+lo+D.S*h → σ2.mem y = σ.mem y := fun y hy => (ho2 y hy).trans (by rw [m1])
  refine IEnds.setG (x := 14) (ESR.addN (ESR.var ((hlo2 14).trans l14')) (ESR.const (n := 1) (hWn _ (by omega)))
    (hWn _ (by omega))) (by simp [Expr.cost]) fun σ3 a3 o3 n3 => ?_
  have hmo3 : ∀ y, y ≠ D.AT+lo+D.S*h → σ3.mem y = σ.mem y := fun y hy => by rw [n3]; exact hmo2 y hy
  have hmb3 : σ3.mem (D.AT+lo+D.S*h) = D.V m := by rw [n3]; exact hm2
  have l13'' : σ3.loc 13 = ((m/D.p : ℕ) : ℤ) := (o3 13 (by omega)).trans ((hlo2 13).trans l13')
  have l4'' : σ3.loc 4 = (D.p : ℤ) := (o3 4 (by omega)).trans ((hlo2 4).trans l4')
  have odo := blk_odo m D.p hp
  refine IEnds.l2wbvEq (ESR.var a3) (ESR.var l4'') (by simp [Cond.cost,Expr.cost])
    (fun he => ?_) (fun he => ?_)
  · have he' : m%D.p+1 = D.p := by exact_mod_cast he
    obtain ⟨odo1,odo2⟩ := odo.1 he'
    refine IEnds.setG (x := 14) (ESR.const (n := 0) (hWn _ (by omega))) (by simp [Cond.cost,Expr.cost])
      fun σ4 a4 o4 n4 => ?_
    refine IEnds.l2wbrSetJ (x := 13) (ESR.addN (ESR.var ((o4 13 (by omega)).trans l13''))
      (ESR.const (n := 1) (hWn _ (by omega))) (hWn _ (by omega))) (by simp [Cond.cost,Expr.cost])
      fun σ5 a5 o5 n5 => ?_
    refine hdone σ5 (by rw [n5,n4]; exact hmb3) (fun y hy => by rw [n5,n4]; exact hmo3 y hy)
      (fun y h13 h14 h18 => (o5 y h13).trans ((o4 y h14).trans ((o3 y h14).trans ((hlo2 y).trans (o1 y h18)))))
      (by rw [a5,odo1]) (by rw [(o5 14 (by omega)).trans a4,odo2]; try simp)
  · have he' : m%D.p+1 ≠ D.p := fun h' => he (by exact_mod_cast h')
    obtain ⟨odo1,odo2⟩ := odo.2 he'
    refine IEnds.skip (hdone σ3 hmb3 hmo3 (fun y h13 h14 h18 => (o3 y h14).trans ((hlo2 y).trans (o1 y h18)))
      (by rw [l13'',odo1]) (by rw [a3,odo2]))

theorem blkInv_update {D : BlkD} {μ0 : ℕ → ℤ} {r0 : Set ℤ} {m : ℕ} {σ : State} {r : Set ℤ}
    (x : ℕ) (hx : x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 3 ∧ x ≠ 4 ∧ x ≠ 5 ∧ x ≠ 6 ∧ x ≠ 7 ∧ x ≠ 8 ∧ x ≠ 9 ∧
      x ≠ 10 ∧ x ≠ 11 ∧ x ≠ 13 ∧ x ≠ 14) (c : ℤ) (h : BlkInv D μ0 r0 m σ r) :
    BlkInv D μ0 r0 m { σ with loc := Function.update σ.loc x c } r := by
  obtain ⟨a1,a2,a3,l0,l1,l2,l3,l4,l5,l6,l7,l8,l9,l10,l11,l13,l14⟩ := h
  obtain ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x13,x14⟩ := hx
  refine ⟨a1,a2,a3,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp [Function.update_apply, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l13, l14,
      x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x13, x14, Ne.symm x0, Ne.symm x1, Ne.symm x2,
      Ne.symm x3, Ne.symm x4, Ne.symm x5, Ne.symm x6, Ne.symm x7, Ne.symm x8, Ne.symm x9, Ne.symm x10,
      Ne.symm x11, Ne.symm x13, Ne.symm x14]

/-- The inner loop over `hi`. -/
theorem l2wbv_block_inner {lim : Limits} {P : Program} {d pLeaf pDiv : ℕ}
    (hL : P[pLeaf]? = some (l2wbvLeafBody pDiv)) (hD : P[pDiv]? = some l2wbvDivBody)
    (hd : d+2 < lim.depth) {D : BlkD} {μ0 : ℕ → ℤ} {r0 : Set ℤ} (K : BlkOK lim D μ0 r0)
    (lo : ℕ) (hlo : lo < D.S) (σ : State) (r : Set ℤ) (hI : BlkInv D μ0 r0 (lo*D.S) σ r)
    (hl15 : σ.loc 15 = lo) :
    IEnds lim P d
      (Stmt.for 16 (v 11)
        (.call pLeaf [v 0,v 1,v 13,v 14,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10] 18 ;;
        .store (v 2 +' v 15 +' v 11 *' v 16) (v 18) ;;
        .set 14 (v 14 +' k 1) ;;
        .ite (.eq (v 14) (v 4)) (.set 14 (k 0) ;; .set 13 (v 13 +' k 1)) .skip)) σ r (608*D.S+6)
      (fun σ' r' => BlkInv D μ0 r0 ((lo+1)*D.S) σ' r' ∧ σ'.loc 15 = lo) := by
  have hWn : ∀ z : ℕ, z ≤ D.AT+D.S*D.S+6*D.p+16 → (z : ℤ) ≤ lim.word :=
    fun z hz => le_trans (by exact_mod_cast hz) K.hW
  have hSS : D.S ≤ D.S*D.S := Nat.le_mul_of_pos_left _ K.hS
  refine IEnds.for (fun h σ r => BlkInv D μ0 r0 (lo*D.S+h) σ r ∧ σ.loc 15 = lo) D.S 600 ?_ ?_ ?_ ?_
    (hWn _ (by omega)) (by simp [Expr.cost]; omega)
  · exact ⟨blkInv_update 16 (by omega) _ hI,by simpa using hl15⟩
  · intro h σ' r' hh hl16 ⟨hI',hl15'⟩
    refine (l2wbv_block_round hL hD hd K lo h hlo hh σ' r' hl15' hl16 hI').mono le_rfl ?_
    rintro σ'' r'' ⟨hI'',a15,a16⟩
    exact ⟨a16,blkInv_update 16 (by omega) _ hI'',by simpa using a15⟩
  · intro σ' r' _ ⟨hI',hl15'⟩
    exact ⟨by rw [show (lo+1)*D.S = lo*D.S+D.S by ring]; exact hI',hl15'⟩
  · intro h σ' r' hh hl16 ⟨hI',hl15'⟩
    obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,l11,-,-⟩ := hI'
    exact ESR.var l11

/-- The outer loop over `lo`. -/
theorem l2wbv_block_outer {lim : Limits} {P : Program} {d pLeaf pDiv : ℕ}
    (hL : P[pLeaf]? = some (l2wbvLeafBody pDiv)) (hD : P[pDiv]? = some l2wbvDivBody)
    (hd : d+2 < lim.depth) {D : BlkD} {μ0 : ℕ → ℤ} {r0 : Set ℤ} (K : BlkOK lim D μ0 r0)
    (σ : State) (r : Set ℤ) (hI : BlkInv D μ0 r0 0 σ r) :
    IEnds lim P d
      (Stmt.for 15 (v 11) (Stmt.for 16 (v 11)
        (.call pLeaf [v 0,v 1,v 13,v 14,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10] 18 ;;
        .store (v 2 +' v 15 +' v 11 *' v 16) (v 18) ;;
        .set 14 (v 14 +' k 1) ;;
        .ite (.eq (v 14) (v 4)) (.set 14 (k 0) ;; .set 13 (v 13 +' k 1)) .skip))) σ r
      (608*(D.S*D.S)+14*D.S+6)
      (fun σ' r' => BlkInv D μ0 r0 (D.S*D.S) σ' r') := by
  have hWn : ∀ z : ℕ, z ≤ D.AT+D.S*D.S+6*D.p+16 → (z : ℤ) ≤ lim.word :=
    fun z hz => le_trans (by exact_mod_cast hz) K.hW
  have hSS : D.S ≤ D.S*D.S := Nat.le_mul_of_pos_left _ K.hS
  refine IEnds.for (fun lo σ r => BlkInv D μ0 r0 (lo*D.S) σ r) D.S (608*D.S+6) ?_ ?_ ?_ ?_
    (hWn _ (by omega)) (by simp [Expr.cost]; nlinarith)
  · have := blkInv_update 15 (by omega) 0 hI
    simpa using this
  · intro lo σ' r' hlo hl15 hI'
    refine (l2wbv_block_inner hL hD hd K lo hlo σ' r' hI' hl15).mono le_rfl ?_
    rintro σ'' r'' ⟨hI'',a15⟩
    exact ⟨a15,blkInv_update 15 (by omega) _ hI''⟩
  · intro σ' r' _ hI'
    exact hI'
  · intro lo σ' r' hlo hl15 hI'
    obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,l11,-,-⟩ := hI'
    exact ESR.var l11

set_option maxHeartbeats 16000000 in
/-- The block procedure. -/
theorem l2wbv_block_imeets {lim : Limits} {P : Program} {d pBlk pLeaf pDiv : ℕ}
    (hB : P[pBlk]? = some (l2wbvBlockBody pLeaf))
    (hL : P[pLeaf]? = some (l2wbvLeafBody pDiv)) (hD : P[pDiv]? = some l2wbvDivBody)
    (hd : d+2 < lim.depth) {D : BlkD} {μ0 : ℕ → ℤ} {r0 : Set ℤ} (K : BlkOK lim D μ0 r0) :
    IMeets lim P pBlk d [(D.j : ℤ),D.col,D.AT,D.n,D.p,D.mu,D.ss,D.inner,D.rt1,D.off,D.neg,D.S]
      μ0 r0 (640*(D.S*D.S)+40)
      fun ret μ' r' => ret = 0 ∧ r0 ⊆ r' ∧ (∀ z, (z < D.AT ∨ D.AT+D.S*D.S ≤ z) → μ' z = μ0 z) ∧
        ∀ m < D.S*D.S, ((D.AT+m/D.S+D.S*(m%D.S) : ℕ) : ℤ) ∈ r' ∧
          μ' (D.AT+m/D.S+D.S*(m%D.S)) = D.V m := by
  refine IMeets.of_body hB ?_
  unfold l2wbvBlockBody
  have hWn : ∀ z : ℕ, z ≤ D.AT+D.S*D.S+6*D.p+16 → (z : ℤ) ≤ lim.word :=
    fun z hz => le_trans (by exact_mod_cast hz) K.hW
  have hSS : D.S ≤ D.S*D.S := Nat.le_mul_of_pos_left _ K.hS
  have hp := K.hp
  set σ0 : State := ⟨frame [(D.j : ℤ),D.col,D.AT,D.n,D.p,D.mu,D.ss,D.inner,D.rt1,D.off,D.neg,D.S],μ0⟩ with hσ0
  have f0 : σ0.loc 0 = (D.j : ℤ) := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = (D.col : ℤ) := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = (D.AT : ℤ) := by simp [hσ0,frame]
  have f3 : σ0.loc 3 = (D.n : ℤ) := by simp [hσ0,frame]
  have f4 : σ0.loc 4 = (D.p : ℤ) := by simp [hσ0,frame]
  have f5 : σ0.loc 5 = (D.mu : ℤ) := by simp [hσ0,frame]
  have f6 : σ0.loc 6 = (D.ss : ℤ) := by simp [hσ0,frame]
  have f7 : σ0.loc 7 = (D.inner : ℤ) := by simp [hσ0,frame]
  have f8 : σ0.loc 8 = (D.rt1 : ℤ) := by simp [hσ0,frame]
  have f9 : σ0.loc 9 = (D.off : ℤ) := by simp [hσ0,frame]
  have f10 : σ0.loc 10 = (D.neg : ℤ) := by simp [hσ0,frame]
  have f11 : σ0.loc 11 = (D.S : ℤ) := by simp [hσ0,frame]
  refine IEnds.setG (x := 13) (ESR.const (n := 0) (hWn _ (by omega))) (by simp [Expr.cost])
    fun σ1 a1 o1 n1 => ?_
  refine IEnds.setG (x := 14) (ESR.const (n := 0) (hWn _ (by omega))) (by simp [Expr.cost])
    fun σ2 a2 o2 n2 => ?_
  have hI0 : BlkInv D μ0 r0 0 σ2 r0 := by
    have hm : σ2.mem = μ0 := by rw [n2,n1]
    refine ⟨subset_rfl,fun z _ => by rw [hm],fun m hm' => absurd hm' (by omega),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact (o2 0 (by omega) ).trans ((o1 0 (by omega)).trans f0)
    · exact (o2 1 (by omega) ).trans ((o1 1 (by omega)).trans f1)
    · exact (o2 2 (by omega) ).trans ((o1 2 (by omega)).trans f2)
    · exact (o2 3 (by omega) ).trans ((o1 3 (by omega)).trans f3)
    · exact (o2 4 (by omega) ).trans ((o1 4 (by omega)).trans f4)
    · exact (o2 5 (by omega) ).trans ((o1 5 (by omega)).trans f5)
    · exact (o2 6 (by omega) ).trans ((o1 6 (by omega)).trans f6)
    · exact (o2 7 (by omega) ).trans ((o1 7 (by omega)).trans f7)
    · exact (o2 8 (by omega) ).trans ((o1 8 (by omega)).trans f8)
    · exact (o2 9 (by omega) ).trans ((o1 9 (by omega)).trans f9)
    · exact (o2 10 (by omega) ).trans ((o1 10 (by omega)).trans f10)
    · exact (o2 11 (by omega) ).trans ((o1 11 (by omega)).trans f11)
    · rw [(o2 13 (by omega)).trans a1]; simp
    · rw [a2]; simp
  refine IEnds.seq (608*(D.S*D.S)+14*D.S+6) (l2wbv_block_outer hL hD hd K σ2 r0 hI0) ?_
    (by simp [Cond.cost,Expr.cost]; omega)
  intro σ3 r3 hI3
  obtain ⟨hr3,hf3,hp3,-,-,-,-,-,-,-,-,-,-,-,-,-,-⟩ := hI3
  refine IEnds.l2wbrSetJ (x := 0) (ESR.const (n := 0) (hWn _ (by omega))) (by simp [Cond.cost,Expr.cost]; omega)
    fun σ4 a4 o4 n4 => ⟨?_,hr3,?_,?_⟩
  · rw [a4]; simp
  · intro z hz; rw [n4]; exact hf3 z hz
  · intro m hm; rw [n4]; exact hp3 m hm

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierL2_Build_BKVecRawBandsSrcFin` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, raw bands: the band source (part Src), decoding lemmas
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem l2wbvLeafV_inner0 (n p side ss : ℕ) (R : ℕ → ℤ) (right : Bool) (j col mc : ℕ) :
    l2wbvLeafV n 0 p side ss R right j col mc = 0 := by
  unfold l2wbvLeafV; simp

theorem l2wbvLeafV_j (n inner p side ss : ℕ) (R : ℕ → ℤ) (right : Bool) (j col mc : ℕ) (hj : n ≤ j) :
    l2wbvLeafV n inner p side ss R right j col mc = 0 := by
  unfold l2wbvLeafV
  have : ¬ j < n := by omega
  simp [this]

theorem l2wbvLeafV_abs (n inner p side ss : ℕ) (R : ℕ → ℤ) (right : Bool) (j col mc : ℕ) :
    |l2wbvLeafV n inner p side ss R right j col mc| ≤ 1 := by
  unfold l2wbvLeafV
  split_ifs <;> simp

/-- The leaf value equals the spec value. -/
theorem srcV_eq_val (x : OracleInst) (hp : 0 < x.p) [NeZero x.p] (hs : 1 ≤ x.s) (R : ℕ → ℤ) (slab : ℕ)
    (right : Bool) (band ρ : ℕ) (nb a : Fin (outer x hp) → Bool) (h : FoldMiddle (mid x hp)) :
    l2wbvSrcVal x hp R slab right band ρ nb a h =
      srcV x.n x.p (2^(Nat.clog 4 x.p)) (srcSS x.n x.s slab) (srcInner x.n x.s slab) R right
        (srcJ0 x.n (2^(Nat.clog 4 x.p)) (Nat.clog 4 x.p) (outer x hp) (pcB x hp) band)
        (2^(Nat.clog 4 x.p))
        ((ρ*2^outer x hp+l2wbvWI nb)*2^outer x hp+l2wbvWI a)
        (l2wbvWI h.2+2^mid x hp*l2wbvWI h.1) := by
  have hside : oracleUnitSide x.p = 2^(Nat.clog 4 x.p) := rfl
  have hck := l2wbv_side_dvd x hp hs
  have hrank : l2wbvWI a+2^outer x hp*(l2wbvWI nb+2^outer x hp*ρ) =
      (ρ*2^outer x hp+l2wbvWI nb)*2^outer x hp+l2wbvWI a := by ring
  unfold srcV
  by_cases hb : band < x.n*2^(Nat.clog 4 x.p)
  · rw [l2wbvSrcVal_eq_leaf x hp hs, hside, hrank]
    have hj : band*((pcB x hp*4^outer x hp)/2^(Nat.clog 4 x.p)) =
        srcJ0 x.n (2^(Nat.clog 4 x.p)) (Nat.clog 4 x.p) (outer x hp) (pcB x hp) band := by
      unfold srcJ0
      rw [if_pos ⟨hck,hb⟩]
      congr 1
      have e : (4:ℕ)^outer x hp = 2^(Nat.clog 4 x.p)*2^(2*outer x hp-Nat.clog 4 x.p) := by
        rw [← pow_add, show Nat.clog 4 x.p+(2*outer x hp-Nat.clog 4 x.p) = 2*outer x hp by omega, pow_mul]
        norm_num
      rw [e, ← Nat.mul_assoc, Nat.mul_comm (pcB x hp), Nat.mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
    rw [hj]
    by_cases hsl : slab < x.n ∧ slab*x.s < x.n
    · unfold srcInner srcSS; rw [if_pos hsl, if_pos hsl.1]
    · have hge : x.n ≤ slab*x.s := by
        by_contra hlt
        have hlt' : slab*x.s < x.n := by omega
        have : slab < x.n := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) hlt'
        exact hsl ⟨this,hlt'⟩
      have h0 : min x.s (x.n-slab*x.s) = 0 := by rw [Nat.sub_eq_zero_of_le hge]; simp
      have h1 : srcInner x.n x.s slab = 0 := by unfold srcInner; rw [if_neg hsl]
      rw [h0, h1, l2wbvLeafV_inner0, l2wbvLeafV_inner0]
  · have hb' : x.n*oracleUnitSide x.p ≤ band := by rw [hside]; omega
    rw [l2wbvSrcVal_band x hp (l2wbv_pcB_pos x hp) R slab right band ρ nb a h hb']
    unfold srcJ0
    rw [if_neg (fun hh => hb hh.2), l2wbvLeafV_j]
    exact Nat.le_add_right _ _

theorem src_decode (S q : ℕ) (hS : 0 < S) (hq : q < S*S) : ∃ m < S*S, m/S + S*(m%S) = q := by
  have h1 : q/S < S := Nat.div_lt_of_lt_mul hq
  have h2 : q%S < S := Nat.mod_lt _ hS
  refine ⟨(q%S)*S+q/S, ?_, ?_⟩
  · nlinarith
  · obtain ⟨a,b⟩ := blk_mdecomp S (q%S) (q/S) h1
    rw [a,b]
    have := Nat.mod_add_div q S
    omega

theorem src_idx (g S T h1 h2 : ℕ) (hS : 0 < S) (hh1 : h1 < S) (hh2 : h2 < S) :
    (g+2)+1+(T*(S*S)+(h1+S*h2)) = g+3+T*(S*S)+(h2+S*h1)/S+S*((h2+S*h1)%S) := by
  obtain ⟨a,b⟩ := blk_mdecomp S h1 h2 hh2
  rw [show h2+S*h1 = h1*S+h2 by ring, a, b]
  omega

theorem src_cell (S W g c : ℕ) (hS : 0 < S) (hc : c < W*(S*S)) :
    ∃ t < W, ∃ m < S*S, g+3+t*(S*S)+m/S+S*(m%S) = (g+2)+1+c := by
  have hSS : 0 < S*S := Nat.mul_pos hS hS
  have ht : c/(S*S) < W := by rw [Nat.div_lt_iff_lt_mul hSS]; exact hc
  have hq : c%(S*S) < S*S := Nat.mod_lt _ hSS
  obtain ⟨m,hm,hmq⟩ := src_decode S (c%(S*S)) hS hq
  refine ⟨c/(S*S),ht,m,hm,?_⟩
  have := Nat.div_add_mod c (S*S)
  rw [Nat.mul_comm (S*S) _] at this
  omega

theorem src_rank_lt (ρ B K a1 a2 : ℕ) (hρ : ρ < B) (h1 : a1 < K) (h2 : a2 < K) :
    (ρ*K+a1)*K+a2 < K*K*B := by
  have e1 : ρ*K+a1 < (ρ+1)*K := by nlinarith
  have e2 : (ρ*K+a1)*K+a2 < ((ρ+1)*K)*K := by nlinarith
  calc (ρ*K+a1)*K+a2 < ((ρ+1)*K)*K := e2
    _ ≤ B*K*K := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hρ)
    _ = K*K*B := by ring

theorem src_mc_lt (S h1 h2 : ℕ) (hh1 : h1 < S) (hh2 : h2 < S) : h2+S*h1 < S*S := by nlinarith

theorem src_sq_lt (p : ℕ) (hp : 0 < p) : 2^(Nat.clog 4 p)*2^(Nat.clog 4 p) < 4*p := by
  rw [← mul_pow, show (2:ℕ)*2 = 4 by norm_num]
  rcases Nat.lt_or_ge 1 p with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 4) h
    have hc : 0 < Nat.clog 4 p := Nat.clog_pos (by norm_num) h
    have e : 4^(Nat.clog 4 p) = 4*4^(Nat.clog 4 p).pred := by
      rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel hc]
    rw [e]; omega
  · have : p = 1 := by omega
    subst this; simp

theorem src_size_le (M k B : ℕ) (hB : B ≤ 2^(M+k)) : 2^k*2^k*B*(2^M*2^M) ≤ 8^(M+k) := by
  calc 2^k*2^k*B*(2^M*2^M) ≤ 2^k*2^k*2^(M+k)*(2^M*2^M) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hB)
    _ = 8^(M+k) := by
        rw [show (8:ℕ) = 2^3 by norm_num, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
        congr 1; ring

theorem src_assemble (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hs1 : 1 ≤ x.s)
    (mem μ' : ℕ → ℤ) (live r' : Set ℤ) (rt g slab bL bR : ℕ) (w : ℤ)
    (hM : μ' g = (mid x hp : ℤ)) (hk1 : μ' (g+1) = (outer x hp : ℤ))
    (hhdr : μ' (g+2) = ((g+3+2^outer x hp*2^outer x hp*pcB x hp*(2^mid x hp*2^mid x hp) : ℕ) : ℤ))
    (hg0 : (g : ℤ) ∈ r') (hg1 : ((g+1 : ℕ) : ℤ) ∈ r') (hg2 : ((g+2 : ℕ) : ℤ) ∈ r')
    (hcells : ∀ t < 2^outer x hp*2^outer x hp*pcB x hp, ∀ m < 2^mid x hp*2^mid x hp,
      ((g+3+t*(2^mid x hp*2^mid x hp)+m/2^mid x hp+2^mid x hp*(m%2^mid x hp) : ℕ) : ℤ) ∈ r' ∧
      μ' (g+3+t*(2^mid x hp*2^mid x hp)+m/2^mid x hp+2^mid x hp*(m%2^mid x hp)) =
        srcV x.n x.p (2^Nat.clog 4 x.p) (srcSS x.n x.s slab) (srcInner x.n x.s slab)
          (fun i => mem (rt+1+i)) (decide (w = 1))
          (srcJ0 x.n (2^Nat.clog 4 x.p) (Nat.clog 4 x.p) (outer x hp) (pcB x hp)
            (if w = 1 then bR else bL)) (2^Nat.clog 4 x.p) t m) :
    L2WBVSrcTabAt x hp
      (l2wbvSrcVal x hp (fun c => mem (rt+1+c)) slab (decide (w = 1)) (if w = 1 then bR else bL))
      1 μ' r' (g+2) (g+3+2^outer x hp*2^outer x hp*pcB x hp*(2^mid x hp*2^mid x hp)) ∧
    L2WBVMetaAt x hp μ' r' (g+2) := by
  have hS : 0 < 2^mid x hp := Nat.two_pow_pos _
  have e4 : ∀ m : ℕ, (4:ℕ)^m = 2^m*2^m := fun m => by rw [← mul_pow]; norm_num
  have hsz : l2wbvBandSize x hp = 2^outer x hp*2^outer x hp*pcB x hp*(2^mid x hp*2^mid x hp) := by
    unfold l2wbvBandSize; rw [e4, e4]; ring
  -- every cell of the table
  have hcell : ∀ c < l2wbvBandSize x hp, ((g+2+1+c : ℕ) : ℤ) ∈ r' ∧
      |μ' (g+2+1+c)| ≤ 1 := fun c hc => by
    rw [hsz] at hc
    obtain ⟨t,ht,m,hm,he⟩ := src_cell (2^mid x hp) (2^outer x hp*2^outer x hp*pcB x hp) g c hS hc
    obtain ⟨h1,h2⟩ := hcells t ht m hm
    rw [he] at h1 h2
    refine ⟨h1,?_⟩
    rw [h2]
    exact l2wbvLeafV_abs _ _ _ _ _ _ _ _ _ _
  refine ⟨⟨?_,hhdr,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩
  · rw [hsz] <;> omega
  · rw [hsz]
    intro i hi0 hi1
    obtain ⟨c,hc⟩ : ∃ c : ℕ, i = c := ⟨i.toNat, by omega⟩
    subst hc
    rcases Nat.eq_zero_or_pos c with h0 | hpos
    · subst h0; simpa using hg2
    · have hc' : c < 1+2^outer x hp*2^outer x hp*pcB x hp*(2^mid x hp*2^mid x hp) := by exact_mod_cast hi1
      have := (hcell (c-1) (by rw [hsz]; omega)).1
      have e : ((g+2:ℕ):ℤ)+(c:ℤ) = ((g+2+1+(c-1) : ℕ) : ℤ) := by push_cast; omega
      rw [e]; exact this
  · intro c hc; exact_mod_cast (hcell c hc).2
  · intro ρ hρ nb a h
    have ha : l2wbvWI a < 2^outer x hp := (walshWordIndex _ a).isLt
    have hnb : l2wbvWI nb < 2^outer x hp := (walshWordIndex _ nb).isLt
    have hh1 : l2wbvWI h.1 < 2^mid x hp := (walshWordIndex _ h.1).isLt
    have hh2 : l2wbvWI h.2 < 2^mid x hp := (walshWordIndex _ h.2).isLt
    have ht := src_rank_lt ρ (pcB x hp) (2^outer x hp) (l2wbvWI nb) (l2wbvWI a) hρ hnb ha
    have hm := src_mc_lt (2^mid x hp) (l2wbvWI h.1) (l2wbvWI h.2) hh1 hh2
    obtain ⟨-,hval⟩ := hcells _ ht _ hm
    have hidx : g+2+1+l2wbvBandIdx ρ nb a h = g+3+((ρ*2^outer x hp+l2wbvWI nb)*2^outer x hp+l2wbvWI a)*
        (2^mid x hp*2^mid x hp)+(l2wbvWI h.2+2^mid x hp*l2wbvWI h.1)/2^mid x hp+
        2^mid x hp*((l2wbvWI h.2+2^mid x hp*l2wbvWI h.1)%2^mid x hp) := by
      unfold l2wbvBandIdx; rw [e4 (mid x hp)]
      exact src_idx g (2^mid x hp) _ (l2wbvWI h.1) (l2wbvWI h.2) hS hh1 hh2
    rw [hidx, hval, srcV_eq_val x hp hs1 _ slab _ _ ρ nb a h]
  · omega
  · simpa using hM
  · simpa using hk1
  · simpa using hg0
  · show ((g+2-1 : ℕ) : ℤ) ∈ r'
    rw [show g+2-1 = g+1 by omega]; exact hg1

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1bRec` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`: the facts of the tabs record used by F1b
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

open Classical in
/-- The record cells and spans F1b reads, with the count, the offsets and the word bound. -/
theorem h2q3k1bl_rec_facts {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {bb : ℕ}
    {hbb : bb < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    {o : H2Q3KObj x hp} (h : o.Rec Q ps lim hn source plan bb hbb mem live) :
    mem (o.r₀+1) = o.rw ∧ mem (o.rw+2) = o.dsc ∧ mem o.dsc = h2QSites x hp ∧
    mem (o.r₀+6) = ((∑ code, alignedMaskBlockSize (h2Q3KTSites o.D o.e) o.D.cap code : ℕ) : ℤ) ∧
    mem (o.r₀+4) = o.offT ∧
    o.r₀+10 ≤ o.fr₀ ∧ o.rw+5 ≤ o.r₀ ∧ o.dsc+9 ≤ o.rw ∧
    ((o.r₀+1 : ℕ) : ℤ) ∈ live ∧ ((o.rw+2 : ℕ) : ℤ) ∈ live ∧ ((o.dsc : ℕ) : ℤ) ∈ live ∧
    ((o.r₀+6 : ℕ) : ℤ) ∈ live ∧ ((o.r₀+4 : ℕ) : ℤ) ∈ live ∧
    o.offT+(2^h2QSites x hp+1) ≤ o.r₀ ∧
    oracleLightDenseSpan live o.offT ((2^h2QSites x hp+1 : ℕ) : ℤ) ∧
    (∀ code : Fin (2^Fintype.card (Fin (h2QSites x hp))+1), mem (o.offT+code.val) =
      ((alignedBlockOffsets (alignedMaskBlockSize (h2Q3KTSites o.D o.e) o.D.cap)).get code : ℤ)) ∧
    1 ≤ x.s ∧ (x.s*x.p)^4 ≤ x.n ∧
    h2Q3KTCount o.D o.e = o.D.count ∧ (letI := o.D.ord; StrictMono o.e) ∧
    (∀ i, o.e (o.D.position i) = finSumFinEquiv i) := by
  have h' := h
  obtain ⟨hSeg, hSp, hfrw, hr09, hWords, hRep, hStat⟩ := h
  obtain ⟨hSegW, hSpW, hfr₁, hrw5, hRed, hDN, -⟩ := hWords
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hSegD, hSpD, hdscfr, hmono, hpos, -⟩ :=
    hDN
  obtain ⟨-, -, -, hoffle, hoffsp, hoffval, -⟩ := hStat
  have hcnt : h2Q3KTCount o.D o.e = o.D.count := h2Q3KT_count_done o.D o.e hmono
  obtain ⟨hs1, hpx, hsp4⟩ := h2q3kw_of_rec h'
  refine ⟨?_, ?_, ?_, ?_, ?_, hr09, hrw5.trans hfrw, hdscfr, ?_, ?_, ?_, ?_, ?_, hoffle, hoffsp,
    ?_, hs1, hsp4, hcnt, hmono, hpos⟩
  · simpa using hSeg 1 (by simp)
  · simpa using hSegW 2 (by simp)
  · simpa using hSegD 0 (by simp)
  · have := hSeg 6 (by simp)
    simp at this
    rw [this]
    exact_mod_cast hcnt.symm
  · simpa using hSeg 4 (by simp)
  · exact_mod_cast hSp 1 (by norm_num) (by norm_num)
  · simpa using hSpW 2 (by norm_num) (by norm_num)
  · simpa using hSpD 0 (by norm_num) (by norm_num)
  · have := hSp 6 (by norm_num) (by norm_num); simpa using this
  · have := hSp 4 (by norm_num) (by norm_num); simpa using this
  · intro code
    have hc : (code : ℕ) < 2^h2QSites x hp+1 := by simpa using code.2
    rw [hoffval code hc, h2Q3KT_offsets_done o.D o.e hmono code]
    simp [Vector.getElem?_eq_getElem code.2, Vector.get]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aFillPrepFacts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill`: the facts of the tabs record that `prep` reads
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

open Classical in
/-- The route `r₀ → rw → r₁ → ctx → fb` and the stored plan, as read by `prep`. -/
theorem h2q3k1af_prep_facts {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {bb : ℕ}
    {hbb : bb < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    {o : H2Q3KObj x hp} (h : o.Rec Q ps lim hn source plan bb hbb mem live) :
    ∃ ctx fb stop rc rp : ℕ,
      (mem (o.rw+1) = o.r₁ ∧ ((o.rw+1 : ℕ) : ℤ) ∈ live) ∧
      (mem (o.r₁+1) = ctx ∧ ((o.r₁+1 : ℕ) : ℤ) ∈ live) ∧
      (mem (ctx+12) = fb ∧ ((ctx+12 : ℕ) : ℤ) ∈ live) ∧
      (mem (fb+4) = rc ∧ ((fb+4 : ℕ) : ℤ) ∈ live) ∧ (mem (fb+5) = rp ∧ ((fb+5 : ℕ) : ℤ) ∈ live) ∧
      (mem (o.r₀+7) = (mid x hp : ℤ) ∧ ((o.r₀+7 : ℕ) : ℤ) ∈ live) ∧
      plan.regions = Finset.range rc ∧ rc ≤ ps.pairC ∧
      (∀ q < rc, (mem (rp+3*q) = ((siteMask (plan.sites q) : ℕ) : ℤ) ∧ ((rp+3*q : ℕ) : ℤ) ∈ live) ∧
        (mem (rp+3*q+1) = ((plan.capL q : ℕ) : ℤ) ∧ ((rp+3*q+1 : ℕ) : ℤ) ∈ live) ∧
        (mem (rp+3*q+2) = ((plan.capR q : ℕ) : ℤ) ∧ ((rp+3*q+2 : ℕ) : ℤ) ∈ live)) ∧
      rp+3*rc ≤ stop ∧ stop ≤ ctx ∧ ctx+14 ≤ o.r₁ ∧ fb+6 ≤ stop ∧ o.r₁ < o.rw ∧ o.rw < o.r₀ ∧
      o.r₀+10 ≤ o.fr₀ := by
  have hrf := h2q3k1bl_rec_facts h
  obtain ⟨hSeg, hSp, hfrw, hr09, hWords, hRep, hStat⟩ := h
  obtain ⟨hSegW, hSpW, hfr₁, hrw5, hRed, hDN, -⟩ := hWords
  obtain ⟨ctx, red, hSegR, hSpR, hc14, hr3, hCtx, -⟩ := hRed
  obtain ⟨fr0, stop, hPI⟩ := hCtx
  obtain ⟨hSI, -, hstopctx, hSegC, hSpC, -⟩ := hPI
  obtain ⟨-, hPS, hPG, -⟩ := hSI
  obtain ⟨lp, rpp, rc, rp, hSegP, -, -, hreg, hSegReg, h6, h7, h8, h9, hSpP⟩ := hPS
  have hfb : mem (ctx+12) = ((freeBase x hp fr0 : ℕ) : ℤ) := by
    have := hSegC 12 (by simp [passContext, slabArgVals, foldedScratchOracleTask])
    simpa [passContext, slabArgVals, foldedScratchOracleTask] using this
  have hpc : plan.regions.card ≤ ps.pairC := hPG.2.2.2.2.2.1
  have hrcle : rc ≤ ps.pairC := by rw [hreg, Finset.card_range] at hpc; exact hpc
  have hs6 := hrf.2.2.2.2.2.1
  refine ⟨ctx, freeBase x hp fr0, stop, rc, rp, ?_, ?_, ?_, ?_, ?_, ?_, hreg, hrcle, ?_, by omega,
    hstopctx, hc14, by omega, by omega, by omega, hs6⟩
  · refine ⟨by simpa using hSegW 1 (by simp), ?_⟩
    simpa using hSpW 1 (by norm_num) (by norm_num)
  · refine ⟨by simpa using hSegR 1 (by simp), ?_⟩
    simpa using hSpR 1 (by norm_num) (by norm_num)
  · exact ⟨hfb, by simpa using hSpC 12 (by norm_num) (by norm_num)⟩
  · refine ⟨by simpa using hSegP 4 (by simp), ?_⟩
    have := hSpP 4 (by norm_num) (by omega)
    simpa using this
  · refine ⟨by simpa using hSegP 5 (by simp), ?_⟩
    have := hSpP 5 (by norm_num) (by omega)
    simpa using this
  · refine ⟨by simpa using hSeg 7 (by simp), ?_⟩
    simpa using hSp 7 (by norm_num) (by norm_num)
  · intro q hq
    have hq3 := hSegReg q hq
    refine ⟨⟨by simpa using hq3 0 (by simp), ?_⟩, ⟨by simpa using hq3 1 (by simp), ?_⟩,
      ⟨by simpa using hq3 2 (by simp), ?_⟩⟩
    · have := hSpP (rp+3*q-freeBase x hp fr0 : ℕ) (by omega) (by omega)
      rw [show (freeBase x hp fr0 : ℤ) + ((rp+3*q-freeBase x hp fr0 : ℕ) : ℤ) = ((rp+3*q : ℕ) : ℤ) by
        push_cast [Nat.cast_sub (show freeBase x hp fr0 ≤ rp+3*q by omega)]; ring] at this
      exact this
    · have := hSpP (rp+3*q+1-freeBase x hp fr0 : ℕ) (by omega) (by omega)
      rw [show (freeBase x hp fr0 : ℤ) + ((rp+3*q+1-freeBase x hp fr0 : ℕ) : ℤ) = ((rp+3*q+1 : ℕ) : ℤ) by
        push_cast [Nat.cast_sub (show freeBase x hp fr0 ≤ rp+3*q+1 by omega)]; ring] at this
      exact this
    · have := hSpP (rp+3*q+2-freeBase x hp fr0 : ℕ) (by omega) (by omega)
      rw [show (freeBase x hp fr0 : ℤ) + ((rp+3*q+2-freeBase x hp fr0 : ℕ) : ℤ) = ((rp+3*q+2 : ℕ) : ℤ) by
        push_cast [Nat.cast_sub (show freeBase x hp fr0 ≤ rp+3*q+2 by omega)]; ring] at this
      exact this

end

end Frontier
end APSPResearch

end

/-! ### merged from `OracleLightHighCappedZetaScheduleInitialization` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private theorem highCappedLayerSubApart {a width offset width' b len : ℕ}
    (h : Apart a width b len) (ha : offset+width' ≤ width) :
    Apart (a+offset) width' b len := by
  unfold Apart at *
  omega

private theorem highCappedLayerOffsetOutside {a width b len i : ℕ}
    (h : Apart a width b len) (hi : i < len) : Outside a width (b+i) := by
  unfold Apart Outside at *
  omega

set_option maxHeartbeats 1500000 in
open Classical in
/-- Whole link-region initialization from the static ready tables.
The proof follows actual coordinate and row calls, without prepared links. -/
theorem oracleLightHighCappedZetaLinkSchedule_initialized {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d t pSweep pRow pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys arena zeroCell links V : ℕ} {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (hSweep : P[pSweep]? = some (selectorHighZetaRankedSweepBody pRow))
    (hRow : P[pRow]? = some (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow))
    (hl : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hd : P[pDecode]? = some (selectorHighZetaDecodeKeyBody pDigit pMerge))
    (hDecode : P[pDigit]? = some (selectorHighOwnerCatalogDecodeBody pDiv))
    (hDigit : P[pDiv]? = some (selectorHighOwnerCatalogDigitBody pMod))
    (hDiv : P[pMod]? = some (selectorNatDivmodBody pQuot pRank))
    (hm : P[pQuot]? = some emodBody)
    (hq : P[pRank]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hLinkRow : P[pLinkRow]? = some (selectorHighZetaLinksFromDigitsBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    {pRankLookup : ℕ}
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRankLookup))
    (hRankLookup : P[pRankLookup]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+7 < lim.depth) (hSlot : slot < lim.space)
    (hPowers : powers+levels ≤ lim.space) (hLevels : (levels : ℤ) ≤ lim.word)
    (hBinary : 2^Fintype.card (Fin n)+1 < 2^levels)
    (hFit : ((2^Fintype.card (Fin n)+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hPowSearch : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr)
    (hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr)
    (hRadix2 : Emod.Pre lim 2 V fr) (hRadix4 : Emod.Pre lim 4 V fr)
    (hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlaces2Fit : p2+n ≤ fr) (hPlaces4Fit : p4+n ≤ fr)
    (hMaskTapeFit : maskTape+n ≤ fr) (hLabelTapeFit : labelTape+n ≤ fr) (hDecoded : decoded+n ≤ fr)
    (hMaskPowers : Apart maskTape n powers bits) (hLabelsPowers : Apart labelTape n powers bits)
    (hMaskPlaces2 : Apart maskTape n p2 n) (hMaskPlaces4 : Apart maskTape n p4 n)
    (hLabelsPlaces4 : Apart labelTape n p4 n) (hLabelsMask : Apart labelTape n maskTape n)
    (hDecodedMask : Apart decoded n maskTape n) (hDecodedLabels : Apart decoded n labelTape n)
    (hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ))
    (hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ))
    (hSlotPow : Outside powers bits slot) (hSlotP2 : Outside p2 n slot) (hSlotP4 : Outside p4 n slot)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hRegionLinks : links+5*(∑ code, alignedMaskBlockSize sites cap code)*n ≤ fr)
    (hZero : zeroCell < lim.space)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart links (5*(∑ code, alignedMaskBlockSize sites cap code)*n) keys 8) (hDstRaw : Apart links (5*(∑ code, alignedMaskBlockSize sites cap code)*n) decoded n)
    (hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr)
    (hDstOff : Apart links (5*(∑ code, alignedMaskBlockSize sites cap code)*n) offsets (2^Fintype.card (Fin n)))
    (hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)))
    (hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)))
    (hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)))
    (hRawOff : Apart decoded n offsets (2^Fintype.card (Fin n)))
    (hMaskTapeOff : Apart maskTape n offsets (2^Fintype.card (Fin n)))
    (hLabelTapeOff : Apart labelTape n offsets (2^Fintype.card (Fin n)))
    (hSlotOff : Outside offsets (2^Fintype.card (Fin n)) slot)
    (hArena : arena+(∑ code, alignedMaskBlockSize sites cap code)*n ≤ lim.space)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1),
      μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ)) :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let blocks : ℕ := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let args := selectorHighZetaLinkScheduleArgs n count levels blocks offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys arena zeroCell links
    let scratch := fun x =>
      fr ≤ x ∨ x = slot ∨ ¬ Outside maskTape n x ∨ ¬ Outside labelTape n x ∨ ¬ Outside decoded n x ∨
      ¬ Outside mask n x ∨ ¬ Outside digits (n+1) x ∨ ¬ Outside keys 8 x
    (∀ x, scratch x → Outside offsets (blocks+1) x ∨ fr ≤ x) →
    Apart links (5*count*n) powers bits → Apart links (5*count*n) p2 n → Apart links (5*count*n) p4 n →
    Apart links (5*count*n) offsets (blocks+1) →
    (∀ x, x < fr → (¬ Outside powers bits x ∨ ¬ Outside p2 n x ∨ ¬ Outside p4 n x) → ¬ scratch x) →
    (∀ x, x < fr → ¬ Outside powers levels x → ¬ scratch x) →
    powers+levels ≤ fr → Apart links (5*count*n) powers levels →
    (∀ i : Fin count, let key := alignedCappedBaseOffsetKey sites cap (ranking.symm i)
      key.1.val ≤ V ∧ key.2.val ≤ V ∧ key.1.val < 2^bits ∧ key.2.val < 2^bits) →
    oracleLightDenseSpan ready (offsets : ℤ) ((blocks+1 : ℕ) : ℤ) →
    oracleLightDenseSpan ready (powers : ℤ) levels → oracleLightDenseSpan ready (powers : ℤ) bits →
    oracleLightDenseSpan ready (p2 : ℤ) n → oracleLightDenseSpan ready (p4 : ℤ) n →
    Exec lim P d (selectorHighZetaLinkScheduleBody pSweep) ⟨frame args,μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaLinkScheduleBody pSweep)
      ⟨frame args,μ⟩ out t ready final ∧ oracleLightDenseSpan final (links : ℤ) ((5*count : ℤ)*n) ∧
      ∀ x, Outside links (5*count*n) x → ¬ scratch x → out.mem x = μ x := by
  intro count blocks ranking args scratch hScratchOff hLinkPow hLinkP2 hLinkP4 hLinkOffsets hScratchPow
    hScratchSearch hSearchFit hLinkSearch hKeyFit hOffsetReady hSearchReady hPowReady h2Ready h4Ready h
  have hSpace := hRadix4.space
  have hFree := hRadix4.free
  have hFr : fr ≤ lim.space := (Nat.le_add_right fr _).trans hFree
  change offsets+(blocks+1) ≤ fr at hOff
  change links+5*count*n ≤ fr at hRegionLinks
  change arena+count*n ≤ lim.space at hArena
  let stable (mem : ℕ → ℤ) := ∀ x, Outside links (5*count*n) x → ¬ scratch x → mem x = μ x
  obtain ⟨final,hTracked,hSpan,hStable⟩ := oracleLightHighZetaLinkSchedule_initialized stable hSweep h
    (by intro x hx hs; rfl) (by simp [frame,args,selectorHighZetaLinkScheduleArgs]) (by
      intro before after fuel live hStable hLive hNonneg hBound hLoc hRun
      have hI : before.loc 20 < n := by simpa [args,frame,selectorHighZetaLinkScheduleArgs] using hBound
      let k := (before.loc 20).toNat
      have hk : k < n := by dsimp [k]; omega
      let coord : Fin n := ⟨n-1-k,by omega⟩
      let layer := links+5*count*k
      let source := arena+count*k
      have hMul := Nat.mul_le_mul_left (5*count) (show k+1 ≤ n by omega)
      rw [Nat.mul_succ] at hMul
      have hSrcMul := Nat.mul_le_mul_left count (show k+1 ≤ n by omega)
      rw [Nat.mul_succ] at hSrcMul
      have hLayer : layer+5*count ≤ fr := by dsimp [layer]; omega
      have hSrc : source+count ≤ lim.space := by dsimp [source]; omega
      have hRead (a len i : ℕ) (hApart : Apart links (5*count*n) a len)
          (hi : i < len) (hClean : ¬ scratch (a+i)) : before.mem (a+i) = μ (a+i) :=
        hStable _ (highCappedLayerOffsetOutside hApart hi) hClean
      have hSearch (i : ℕ) (hi : i < levels) : before.mem (powers+i) = ((2^i : ℕ) : ℤ) :=
        (hRead powers levels i hLinkSearch hi (hScratchSearch _ (by omega)
          (by unfold Outside; omega))).trans (hPowSearch i hi)
      have hOffsets' (i : Fin (blocks+1)) :
          before.mem (offsets+i.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get i : ℤ) := by
        have hi := i.isLt
        have hClean : ¬ scratch (offsets+i.val) := by
          intro hS
          rcases hScratchOff _ hS with hOutside | hAbove
          · unfold Outside at hOutside
            omega
          · omega
        exact (hRead offsets (blocks+1) i.val hLinkOffsets hi hClean).trans (hOffsets i)
      have hPow' : Seg before.mem powers (powList 2 bits) := hPow.congr (by
        intro i hi
        rw [length_powList] at hi
        exact hRead powers bits i hLinkPow hi (hScratchPow _ (by omega)
          (Or.inl (by unfold Outside; omega))))
      have hData2' (i : ℕ) (hi : i < n) : before.mem (p2+i) = ((2^i : ℕ) : ℤ) :=
        (hRead p2 n i hLinkP2 hi (hScratchPow _ (by omega)
          (Or.inr (Or.inl (by unfold Outside; omega))))).trans (hData2 i hi)
      have hData4' (i : ℕ) (hi : i < n) : before.mem (p4+i) = ((4^i : ℕ) : ℤ) :=
        (hRead p4 n i hLinkP4 hi (hScratchPow _ (by omega)
          (Or.inr (Or.inr (by unfold Outside; omega))))).trans (hData4 i hi)
      have hFrozen (i : ℕ) (h20 : i ≠ 20) (h21 : i ≠ 21) : before.loc i = (frame args) i :=
        hLoc i h20 h21
      have hkZ : (k : ℤ) = before.loc 20 := Int.toNat_of_nonneg hNonneg
      have hCoordZ : (coord.val : ℤ) = (n : ℤ)-1-before.loc 20 := by
        dsimp [coord]
        omega
      have hExec : Exec lim P (d+1) (selectorHighZetaRankedSweepBody pRow)
          ⟨frame (selectorHighZetaRankedSweepArgs n count levels blocks offsets powers slot p2 p4 fr bits
            maskTape labelTape decoded mask digits keys coord.val source zeroCell layer),before.mem⟩
          after fuel := by
        simpa [frame,args,selectorHighZetaLinkScheduleArgs,selectorHighZetaRankedSweepArgs,Expr.val,Op.eval,
          layer,source,hFrozen,Nat.cast_add,Nat.cast_mul,hkZ,hCoordZ] using hRun
      obtain ⟨layerReady,hLayerTrack,hSpanLayer,hKeepLayer⟩ := oracleLightHighCappedRankedSweep_initialized
        sites cap coord hRow hl hLookup hs hd hDecode hDigit hDiv hm hq hMerge hLinkRow hChildren hChild
        hKey hCompact hPair hPack hLinks hRankLookup (by omega) hSlot hPowers hLevels hBinary hFit
        hSearch hPlaces2 hPlaces4 hRadix2 hRadix4 hPlace2Word hPlace4Word hRadixWord hPow'
        hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit hLabelTapeFit hDecoded hMaskPowers hLabelsPowers
        hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4 hLabelsMask hDecodedMask hDecodedLabels hData2' hData4'
        hSlotPow hSlotP2 hSlotP4 hMask hDigits hKeys hLayer hZero hSmall hMaskCap hLabelCap hSep hMaskRaw
        hDigitsRaw hKeysRaw hKeysMask hKeysDigits
        (highCappedLayerSubApart hDstKeys hMul) (highCappedLayerSubApart hDstRaw hMul) hOff
        (highCappedLayerSubApart hDstOff hMul) hMaskOff hDigitsOff hKeysOff hRawOff hMaskTapeOff
        hLabelTapeOff hSlotOff hSrc hOffsets' hScratchOff
        (highCappedLayerSubApart hLinkPow hMul) (highCappedLayerSubApart hLinkP2 hMul)
        (highCappedLayerSubApart hLinkP4 hMul) (highCappedLayerSubApart hLinkOffsets hMul)
        hScratchPow hScratchSearch hSearchFit (highCappedLayerSubApart hLinkSearch hMul) hKeyFit
        (fun i hi hj => hLive (hOffsetReady i hi hj))
        (fun i hi hj => hLive (hSearchReady i hi hj)) (fun i hi hj => hLive (hPowReady i hi hj))
        (fun i hi hj => hLive (h2Ready i hi hj)) (fun i hi hj => hLive (h4Ready i hi hj)) hExec
      refine ⟨layerReady,?_,?_,?_⟩
      · simpa [frame,args,selectorHighZetaLinkScheduleArgs,selectorHighZetaRankedSweepArgs,Expr.val,Op.eval,
          layer,source,count,blocks,Nat.cast_sum,Nat.cast_pow,hFrozen,Nat.cast_add,Nat.cast_mul,hkZ,hCoordZ] using hLayerTrack
      · simpa [frame,args,selectorHighZetaLinkScheduleArgs,layer,count,Nat.cast_sum,Nat.cast_add,Nat.cast_mul,hkZ] using hSpanLayer
      · intro x hO hS
        have hO' : Outside layer (5*count) x := by unfold Outside at *; dsimp [layer]; omega
        exact (hKeepLayer x hO' hS).trans (hStable x hO hS))
  exact ⟨final,hTracked,by simpa [frame,args,selectorHighZetaLinkScheduleArgs] using hSpan,hStable⟩

end APSPResearch

end

/-! ### merged from `OracleLightHighLinkedObservedZeta` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private def linkedObservedArgs (offset count : ℕ) : List Expr :=
  (List.range count).map fun i => v (offset+i)

/-- ABI is the native link schedule's 20 words followed by the
observed zeta worker's 14 words. Slot 34 is the first return scratch. -/
def oracleLightHighLinkedObservedZetaBody (pLink : ℕ) : Stmt :=
  .call pLink (linkedObservedArgs 0 20) 34 ;;
  .call 65 (linkedObservedArgs 20 14) 0

private theorem linkedObservedArgs_reads (a : State) (ready : Set ℤ) (off len : ℕ) :
    ∀ e ∈ linkedObservedArgs off len, OracleNativeExpressionReads a ready e := by
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  trivial

private theorem linkedObservedArgs_safe (a : State) (lim : Limits) (off len : ℕ) :
    ∀ e ∈ linkedObservedArgs off len, e.Safe lim a := by
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  trivial

private theorem linkedObservedArgs_cost (off len : ℕ) :
    ((linkedObservedArgs off len).map Expr.cost).sum = len := by
  simp [linkedObservedArgs,List.map_map,Expr.cost,Function.comp_def]

private theorem linkedObservedArgs_left (inputs obs : List ℤ) (hLen : inputs.length = 20)
    (μ : ℕ → ℤ) :
    ((linkedObservedArgs 0 20).map (·.val ⟨frame (inputs++obs),μ⟩)) = inputs := by
  apply List.ext_getElem
  · simp [linkedObservedArgs,hLen]
  · intro i hi hj
    have hi' : i < inputs.length := hj
    simp only [linkedObservedArgs,List.getElem_map,List.getElem_range,zero_add,Expr.val,frame]
    rw [List.getD_append _ _ _ _ hi',List.getD_eq_getElem _ _ hi']

private theorem linkedObservedArgs_right (inputs obs : List ℤ) (hLen : inputs.length = 20)
    (hObs : obs.length = 14) (ret : ℤ) (mem : ℕ → ℤ) :
    ((linkedObservedArgs 20 14).map
      (·.val ⟨Function.update (frame (inputs++obs)) 34 ret,mem⟩)) = obs := by
  apply List.ext_getElem
  · simp [linkedObservedArgs,hObs]
  · intro i hi hj
    have hi' : i < 14 := by omega
    have hNe : 20+i ≠ 34 := by omega
    have hLe : inputs.length ≤ 20+i := by omega
    simp only [linkedObservedArgs,List.getElem_map,List.getElem_range,Expr.val,Function.update_of_ne hNe,frame]
    rw [List.getD_append_right _ _ _ _ hLe,hLen,Nat.add_sub_cancel_left,List.getD_eq_getElem _ _ hj]

/-- Compose the actual native traces, including both compiled call
boundaries. The consumer starts from the generator's memory and ready set. -/
theorem oracleLightHighLinkedObservedZeta_trace {lim : Limits} {suffix : Program}
    {d pLink pSweep buildTime runTime : ℕ} {μ : ℕ → ℤ} {ready linkReady final : Set ℤ}
    {mid out : State} (inputs obs : List ℤ)
    (hLen : inputs.length = 20) (hObs : obs.length = 14)
    (hEntry : (oracleLightHighObservedZetaProcedures++suffix)[pLink]? =
      some (selectorHighZetaLinkScheduleBody pSweep))
    (hDepth : d < lim.depth)
    (hBuild : OracleNativeInitializedExec lim (oracleLightHighObservedZetaProcedures++suffix) (d+1)
      (selectorHighZetaLinkScheduleBody pSweep) ⟨frame inputs,μ⟩ mid buildTime ready linkReady)
    (hRun : OracleNativeInitializedExec lim (oracleLightHighObservedZetaProcedures++suffix) (d+1)
      oracleLightHighObservedZetaBody ⟨frame obs,mid.mem⟩ out runTime linkReady final) :
    ∃ t ≤ buildTime+runTime+38,
      OracleNativeInitializedExec lim (oracleLightHighObservedZetaProcedures++suffix) d
        (oracleLightHighLinkedObservedZetaBody pLink) ⟨frame (inputs++obs),μ⟩
        ⟨Function.update (Function.update (frame (inputs++obs)) 34 (mid.loc 0)) 0 (out.loc 0),out.mem⟩
        t ready final := by
  have hz : (oracleLightHighObservedZetaProcedures++suffix)[65]? = some oracleLightHighObservedZetaBody := rfl
  unfold oracleLightHighLinkedObservedZetaBody
  refine ⟨_,?_,.seq
    (.call (σ' := mid) (t := buildTime) (r' := linkReady) ?_ ?_ hEntry hDepth ?_)
    (.call (σ' := out) (t := runTime) (r := linkReady) (r' := final) ?_ ?_ hz hDepth ?_)⟩
  · simp only [linkedObservedArgs_cost]
    omega
  · exact linkedObservedArgs_safe _ _ _ _
  · exact linkedObservedArgs_reads _ _ _ _
  · rw [linkedObservedArgs_left inputs obs hLen μ]
    exact hBuild
  · exact linkedObservedArgs_safe _ _ _ _
  · exact linkedObservedArgs_reads _ _ _ _
  · rw [linkedObservedArgs_right inputs obs hLen hObs (mid.loc 0) mid.mem]
    exact hRun

/-- Cells read by the observed-zeta stage before it produces values,
seeds or the common multiple. -/
def selectorHighObservedInputCell (powers powerLen orders ctx left right count zeroCell x : ℕ) : Prop :=
  ¬ Outside powers powerLen x ∨ ¬ Outside orders count x ∨ ¬ Outside ctx 2 x ∨
    ¬ Outside left count x ∨ ¬ Outside right count x ∨ x = zeroCell

theorem selectorHighObservedInputCell_protected
    {powers powerLen orders ctx left right count zeroCell links width : ℕ}
    (overwrite : ℕ → Prop)
    (hPowers : Apart links width powers powerLen) (hOrders : Apart links width orders count)
    (hCtx : Apart links width ctx 2) (hLeft : Apart links width left count)
    (hRight : Apart links width right count) (hZero : Outside links width zeroCell)
    (hScratch : ∀ x, overwrite x →
      Outside powers powerLen x ∧ Outside orders count x ∧ Outside ctx 2 x ∧
      Outside left count x ∧ Outside right count x ∧ x ≠ zeroCell) :
    ∀ x, selectorHighObservedInputCell powers powerLen orders ctx left right count zeroCell x →
      Outside links width x ∧ ¬ overwrite x := by
  intro x hRead
  refine ⟨?_,?_⟩
  · unfold selectorHighObservedInputCell at hRead
    rcases hRead with h | h | h | h | h | rfl
    all_goals first | exact hZero | unfold Apart Outside at *; omega
  · intro hOver
    obtain ⟨hP,hO,hC,hL,hR,hZ⟩ := hScratch x hOver
    rcases hRead with h | h | h | h | h | h
    exacts [h hP,h hO,h hC,h hL,h hR,hZ h]

set_option maxHeartbeats 600000 in
open Classical in
/-- A linked entry that starts with ready dictionary and seed-input
tables and constructs its own contiguous zeta links before observation. -/
theorem oracleLightHighLinkedObservedZeta_initialized {G : Type} {N L : ℕ}
    {lim : Limits} {suffix : Program} {d n powers scratch weightBase orders values t a dst links zeroCell ctx left right
      pLink pSweep levels blocks offsets linkPowers slot p2 p4 fr bits maskTape labelTape decoded
      mask digits keys V : ℕ}
    {μ : ℕ → ℤ} {ready : Set ℤ}
    (sites : G → Finset (Fin N)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin N) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (position : (Fin L ⊕ Fin L) ≃ Fin N) (A D : WalshOperandWords L → ℤ)
    (query : Fin N → Option (Bool × Bool)) (B : ℤ)
    (hn : 0 < n)
    (hEntry : (oracleLightHighObservedZetaProcedures++suffix)[pLink]? =
      some (selectorHighZetaLinkScheduleBody pSweep)) :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let H := Fintype.card (alignedBasePrivateSites query)
    let baseline := (ordinaryLeafSites query).card
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let leaf := fun j : Fin count => (ranking.symm j).val
    let u := fun word : Fin N → Option (Bool × Bool) => highWalshLeftDictionary A (word ∘ position)
    let v := fun word : Fin N → Option (Bool × Bool) => highWalshRightDictionary D (word ∘ position)
    let observe := fun word => u word * v word
    let seed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto H) baseline a t observe
    let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨fun _ => some (false,false),by intro group; simp⟩
    let lookup := fun base => if h : AlignedBaseWithinCaps sites cap base then ranking ⟨base,h⟩ else ranking fallback
    let schedule := (Finset.univ.sort : List (Fin N)).reverse
    let passes := schedule.length
    H ≤ 6*(Nat.log 2 n+1) →
    d+7 < lim.depth →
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
    ctx+2 ≤ scratch → left+count ≤ scratch → right+count ≤ scratch →
    Apart values count ctx 2 → Apart values count left count → Apart values count right count →
    Apart values count powers (walshRedistributionWeightBits H) →
    Apart values count orders count → Apart values count links (5*count*passes) →
    Outside values count zeroCell → μ ctx = (left : ℤ) → μ (ctx+1) = (right : ℤ) →
    (∀ j : Fin count, μ (left+j.val) = u (leaf j) ∧ μ (right+j.val) = v (leaf j) ∧
      |u (leaf j)| ≤ lim.word ∧ |v (leaf j)| ≤ lim.word ∧ |observe (leaf j)| ≤ lim.word) →
    (∀ j : Fin count, μ (orders+j.val) = (((ordinaryLeafSites (leaf j)).card-baseline : ℕ) : ℤ) ∧
      (Nat.lcmUpto H : ℤ)*|observe (leaf j)| ≤ lim.word) →
    links+5*count*passes ≤ scratch → dst+count*(passes+1) ≤ lim.space →
    Apart dst (count*(passes+1)) links (5*count*passes) →
    Apart links (5*count*passes) weightBase ((H+1)^2) →
    (5*count : ℕ) ≤ lim.word → (5 : ℤ) ≤ lim.word → (passes : ℤ)+1 ≤ lim.word →
    0 ≤ B → 5^passes*B ≤ lim.word →
    (zeroCell < scratch ∧ Outside dst (count*(passes+1)) zeroCell ∧
      Outside weightBase ((H+1)^2) zeroCell ∧ μ zeroCell = 0) →
    (∀ i : Fin count, |seed (leaf i)| ≤ B) →
    let inputs := selectorHighZetaLinkScheduleArgs N count levels blocks offsets linkPowers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys dst zeroCell links
    let obs : List ℤ := [H,powers,walshRedistributionWeightBits H,scratch,weightBase,count,orders,values,
      t,a,dst,passes,links,ctx]
    let overwritten := fun x =>
      fr ≤ x ∨ x = slot ∨ ¬ Outside maskTape N x ∨ ¬ Outside labelTape N x ∨ ¬ Outside decoded N x ∨
      ¬ Outside mask N x ∨ ¬ Outside digits (N+1) x ∨ ¬ Outside keys 8 x
    (∀ x, selectorHighObservedInputCell powers (walshRedistributionWeightBits H) orders ctx left right count
      zeroCell x → Outside links (5*count*passes) x ∧ ¬ overwritten x) →
    oracleLightDenseSpan ready powers (walshRedistributionWeightBits H) →
    oracleLightDenseSpan ready orders count → oracleLightDenseSpan ready ctx 2 →
    oracleLightDenseSpan ready left count → oracleLightDenseSpan ready right count → (zeroCell : ℤ) ∈ ready →
    (∃ mid buildTime linkReady,
      buildTime ≤ selectorHighZetaLinkScheduleTime N count levels V bits ∧
      OracleNativeInitializedExec lim (oracleLightHighObservedZetaProcedures++suffix) (d+1)
        (selectorHighZetaLinkScheduleBody pSweep) ⟨frame inputs,μ⟩ mid buildTime ready linkReady ∧
      oracleLightDenseSpan linkReady (links : ℤ) (5*count*passes : ℕ) ∧
      (∀ k (hk : k < passes) (i : Fin count) (j : Fin 5),
        mid.mem (links+5*count*k+(5*i.val+j.val)) =
          (highZetaRankAddress leaf lookup schedule[k] (dst+count*k) zeroCell i j : ℤ)) ∧
      ∀ x, Outside links (5*count*passes) x → ¬ overwritten x → mid.mem x = μ x) →
    ∃ out time final,
      time ≤ selectorHighZetaLinkScheduleTime N count levels V bits + (walshDenseSweepTime count 45 +
        (oracleLightLCMSeedEntryTime H count+selectorHighZetaScheduleTime count passes+40)+50)+38 ∧
      OracleNativeInitializedExec lim (oracleLightHighObservedZetaProcedures++suffix) d
        (oracleLightHighLinkedObservedZetaBody pLink) ⟨frame (inputs++obs),μ⟩ out time ready final ∧
      oracleLightDenseSpan final (dst+count*passes : ℕ) count ∧
      (∀ i : Fin count, out.mem (dst+count*passes+i.val) = (alignedCappedZetaTable sites cap seed).get i) := by
  intro count H baseline ranking leaf u v observe seed fallback lookup schedule passes hH hDepth hFree
    hPowers hWeightBase hWeightPow hSpace hWord hTable hat haH hT hOrders hValues hDst
    hOrdersWeights hValuesWeights hDstOrders hDstValues hDstWeights hDstPowers
    hCtx hLeft hRight hVC hVL hVR hVP hVO hVLinks hVZero hl hr hDict hOrdersRead
    hLinkEnd hArena hArenaLink hWeightLink hSmall hFive hPassWord hB hBudget hZero hSeedBound
    inputs obs overwritten hProtected hLivePowers hLiveOrders hLiveCtx hLiveLeft hLiveRight hLiveZero hProducer
  obtain ⟨mid,buildTime,linkReady,hBuildTime,hBuild,hLiveLinks,hLinks,hPreserve⟩ := hProducer
  have hKeep (x : ℕ)
      (hx : selectorHighObservedInputCell powers (walshRedistributionWeightBits H) orders ctx left right count
        zeroCell x) : mid.mem x = μ x :=
    hPreserve x (hProtected x hx).1 (hProtected x hx).2
  have hTable' : Seg mid.mem powers (powList 2 (walshRedistributionWeightBits H)) := hTable.congr (by
    intro i hi
    rw [length_powList] at hi
    exact hKeep _ (Or.inl (by unfold Outside; omega)))
  have hOrders' (j : Fin count) : mid.mem (orders+j.val) =
        (((ordinaryLeafSites (leaf j)).card-baseline : ℕ) : ℤ) ∧
      (Nat.lcmUpto H : ℤ)*|observe (leaf j)| ≤ lim.word := by
    have hj := j.isLt
    exact ⟨(hKeep _ (Or.inr (Or.inl (by unfold Outside; omega)))).trans (hOrdersRead j).1,
      (hOrdersRead j).2⟩
  have hl' : mid.mem ctx = (left : ℤ) := by
    exact (hKeep ctx (Or.inr (Or.inr (Or.inl (by unfold Outside; omega))))).trans hl
  have hr' : mid.mem (ctx+1) = (right : ℤ) := by
    exact (hKeep (ctx+1) (Or.inr (Or.inr (Or.inl (by unfold Outside; omega))))).trans hr
  have hDict' (j : Fin count) :
      mid.mem (left+j.val) = u (leaf j) ∧ mid.mem (right+j.val) = v (leaf j) ∧
        |u (leaf j)| ≤ lim.word ∧ |v (leaf j)| ≤ lim.word ∧ |observe (leaf j)| ≤ lim.word := by
    have hj := j.isLt
    obtain ⟨hU,hV,hUB,hVB,hOB⟩ := hDict j
    exact ⟨(hKeep _ (Or.inr (Or.inr (Or.inr (Or.inl (by unfold Outside; omega)))))).trans hU,
      (hKeep _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold Outside; omega))))))).trans hV,
      hUB,hVB,hOB⟩
  have hZero' : zeroCell < scratch ∧ Outside dst (count*(passes+1)) zeroCell ∧
      Outside weightBase ((H+1)^2) zeroCell ∧ mid.mem zeroCell = 0 :=
    ⟨hZero.1,hZero.2.1,hZero.2.2.1,(hKeep _ (by simp [selectorHighObservedInputCell])).trans hZero.2.2.2⟩
  obtain ⟨out,time,final,hTime,hRun,hReady,hValue⟩ :=
    oracleLightHighObservedZeta_initialized (d := d+1) (suffix := suffix) sites cap position A D query B hn
      hH (by omega) hFree hPowers hWeightBase hWeightPow hSpace hWord hTable' hat haH hT hOrders hValues hDst
      hOrdersWeights hValuesWeights hDstOrders hDstValues hDstWeights hDstPowers
      hCtx hLeft hRight hVC hVL hVR hVP hVO hVLinks hVZero hl' hr' hDict' hOrders'
      hLinkEnd hArena hArenaLink hWeightLink hSmall hFive hPassWord hB hBudget hZero' hSeedBound hLinks
      (fun i hi hj => hBuild.keeps (hLivePowers i hi hj)) (fun i hi hj => hBuild.keeps (hLiveOrders i hi hj))
      (fun i hi hj => hBuild.keeps (hLiveCtx i hi hj)) (fun i hi hj => hBuild.keeps (hLiveLeft i hi hj))
      (fun i hi hj => hBuild.keeps (hLiveRight i hi hj)) hLiveLinks (hBuild.keeps hLiveZero)
  have hRun' : OracleNativeInitializedExec lim (oracleLightHighObservedZetaProcedures++suffix) (d+1)
      oracleLightHighObservedZetaBody ⟨frame obs,mid.mem⟩ out time linkReady final := hRun
  obtain ⟨cost,hCost,hComposed⟩ := oracleLightHighLinkedObservedZeta_trace inputs obs
    (by simp [inputs,selectorHighZetaLinkScheduleArgs]) (by simp [obs]) hEntry (by omega) hBuild hRun'
  have hTime' : time ≤ walshDenseSweepTime count 45 +
      (oracleLightLCMSeedEntryTime H count+selectorHighZetaScheduleTime count passes+40)+50 := hTime
  exact ⟨_,cost,final,hCost.trans (Nat.add_le_add_right (Nat.add_le_add hBuildTime hTime') 38),
    hComposed,hReady,hValue⟩

set_option maxHeartbeats 800000 in
open Classical in
/-- Run the concrete link generator with its exact native cost,
ready span, canonical pointer values, and protected heap frame. -/
theorem oracleLightHighCappedZetaLinkSchedule_produces {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d entry pSweep pRow pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys arena zeroCell links V : ℕ} {μ : ℕ → ℤ} {ready : Set ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (he : P[entry]? = some (selectorHighZetaLinkScheduleBody pSweep))
    (hSweep : P[pSweep]? = some (selectorHighZetaRankedSweepBody pRow))
    (hRow : P[pRow]? = some (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow))
    (hl : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hd : P[pDecode]? = some (selectorHighZetaDecodeKeyBody pDigit pMerge))
    (hDecode : P[pDigit]? = some (selectorHighOwnerCatalogDecodeBody pDiv))
    (hDigit : P[pDiv]? = some (selectorHighOwnerCatalogDigitBody pMod))
    (hDiv : P[pMod]? = some (selectorNatDivmodBody pQuot pRank))
    (hm : P[pQuot]? = some emodBody)
    (hq : P[pRank]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hLinkRow : P[pLinkRow]? = some (selectorHighZetaLinksFromDigitsBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    {pRankLookup : ℕ}
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRankLookup))
    (hRankLookup : P[pRankLookup]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+7 < lim.depth) (hSlot : slot < lim.space)
    (hPowers : powers+levels ≤ lim.space) (hLevels : (levels : ℤ) ≤ lim.word)
    (hBinary : 2^Fintype.card (Fin n)+1 < 2^levels)
    (hFit : ((2^Fintype.card (Fin n)+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hPowSearch : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr)
    (hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr)
    (hRadix2 : Emod.Pre lim 2 V fr) (hRadix4 : Emod.Pre lim 4 V fr)
    (hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlaces2Fit : p2+n ≤ fr) (hPlaces4Fit : p4+n ≤ fr)
    (hMaskTapeFit : maskTape+n ≤ fr) (hLabelTapeFit : labelTape+n ≤ fr) (hDecoded : decoded+n ≤ fr)
    (hMaskPowers : Apart maskTape n powers bits) (hLabelsPowers : Apart labelTape n powers bits)
    (hMaskPlaces2 : Apart maskTape n p2 n) (hMaskPlaces4 : Apart maskTape n p4 n)
    (hLabelsPlaces4 : Apart labelTape n p4 n) (hLabelsMask : Apart labelTape n maskTape n)
    (hDecodedMask : Apart decoded n maskTape n) (hDecodedLabels : Apart decoded n labelTape n)
    (hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ))
    (hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ))
    (hSlotPow : Outside powers bits slot) (hSlotP2 : Outside p2 n slot) (hSlotP4 : Outside p4 n slot)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hRegionLinks : links+5*(∑ code, alignedMaskBlockSize sites cap code)*n ≤ fr)
    (hZero : zeroCell < lim.space)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart links (5*(∑ code, alignedMaskBlockSize sites cap code)*n) keys 8) (hDstRaw : Apart links (5*(∑ code, alignedMaskBlockSize sites cap code)*n) decoded n)
    (hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr)
    (hDstOff : Apart links (5*(∑ code, alignedMaskBlockSize sites cap code)*n) offsets (2^Fintype.card (Fin n)))
    (hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)))
    (hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)))
    (hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)))
    (hRawOff : Apart decoded n offsets (2^Fintype.card (Fin n)))
    (hMaskTapeOff : Apart maskTape n offsets (2^Fintype.card (Fin n)))
    (hLabelTapeOff : Apart labelTape n offsets (2^Fintype.card (Fin n)))
    (hSlotOff : Outside offsets (2^Fintype.card (Fin n)) slot)
    (hArena : arena+(∑ code, alignedMaskBlockSize sites cap code)*n ≤ lim.space)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1),
      μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ)) :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let blocks : ℕ := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let bases := fun i : Fin count => (ranking.symm i).val
    let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨fun _ => some (false,false),by intro g; simp⟩
    let lookup := fun w => if h : AlignedBaseWithinCaps sites cap w then ranking ⟨w,h⟩ else ranking fallback
    let schedule := (Finset.univ.sort : List (Fin n)).reverse
    let scratch := fun x =>
      fr ≤ x ∨ x = slot ∨ ¬ Outside maskTape n x ∨ ¬ Outside labelTape n x ∨ ¬ Outside decoded n x ∨
      ¬ Outside mask n x ∨ ¬ Outside digits (n+1) x ∨ ¬ Outside keys 8 x
    ((5*count : ℕ) : ℤ) ≤ lim.word →
    (∀ x, scratch x → Outside links (5*count*n) x) →
    (∀ x, scratch x → Outside offsets (blocks+1) x ∨ fr ≤ x) →
    Apart links (5*count*n) powers bits → Apart links (5*count*n) p2 n → Apart links (5*count*n) p4 n →
    Apart links (5*count*n) offsets (blocks+1) →
    (∀ x, x < fr → (¬ Outside powers bits x ∨ ¬ Outside p2 n x ∨ ¬ Outside p4 n x) → ¬ scratch x) →
    (∀ x, x < fr → ¬ Outside powers levels x → ¬ scratch x) →
    powers+levels ≤ fr → Apart links (5*count*n) powers levels →
    (∀ i : Fin count, let key := alignedCappedBaseOffsetKey sites cap (ranking.symm i)
       key.1.val ≤ V ∧ key.2.val ≤ V ∧ key.1.val < 2^bits ∧ key.2.val < 2^bits) →
    oracleLightDenseSpan ready (offsets : ℤ) ((blocks+1 : ℕ) : ℤ) →
    oracleLightDenseSpan ready (powers : ℤ) levels → oracleLightDenseSpan ready (powers : ℤ) bits →
    oracleLightDenseSpan ready (p2 : ℤ) n → oracleLightDenseSpan ready (p4 : ℤ) n →
    ∃ mid time final,
      time ≤ selectorHighZetaLinkScheduleTime n count levels V bits ∧
      OracleNativeInitializedExec lim P d (selectorHighZetaLinkScheduleBody pSweep)
        ⟨frame (selectorHighZetaLinkScheduleArgs n count levels blocks offsets powers slot p2 p4 fr bits
          maskTape labelTape decoded mask digits keys arena zeroCell links),μ⟩ mid time ready final ∧
      oracleLightDenseSpan final (links : ℤ) (5*count*schedule.length : ℕ) ∧
      (∀ k (hk : k < schedule.length) (i : Fin count) (j : Fin 5),
        mid.mem (links+5*count*k+(5*i.val+j.val)) =
          (highZetaRankAddress bases lookup schedule[k] (arena+count*k) zeroCell i j : ℤ)) ∧
      ∀ x, Outside links (5*count*schedule.length) x → ¬ scratch x → mid.mem x = μ x := by
  intro count blocks ranking bases fallback lookup schedule scratch hCountSmall hScratch hScratchOff
    hLinkPow hLinkP2 hLinkP4 hLinkOffsets hScratchPow hScratchSearch hSearchFit hLinkSearch hKeyFit
    hOffsetReady hSearchReady hPowReady h2Ready h4Ready
  have hLength : schedule.length = n := by simp [schedule,Fin.sort_univ]
  have hSem := selectorHighCappedZetaLinkSchedule_meets sites cap he hSweep hRow hl hLookup hs
    hd hDecode hDigit hDiv hm hq hMerge hLinkRow hChildren hChild hKey hCompact hPair hPack hLinks
    hRankLookup hDepth hSlot hPowers hLevels hBinary hFit hPowSearch hPlaces2 hPlaces4 hRadix2
    hRadix4 hPlace2Word hPlace4Word hRadixWord hPow hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit
    hLabelTapeFit hDecoded hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4
    hLabelsMask hDecodedMask hDecodedLabels hData2 hData4 hSlotPow hSlotP2 hSlotP4 hMask hDigits hKeys
    hRegionLinks hZero hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask hKeysDigits
    hDstKeys hDstRaw hOff hDstOff hMaskOff hDigitsOff hKeysOff hRawOff hMaskTapeOff hLabelTapeOff
    hSlotOff hArena hOffsets hCountSmall hScratch hScratchOff hLinkPow hLinkP2 hLinkP4 hLinkOffsets
    hScratchPow hScratchSearch hSearchFit hLinkSearch hKeyFit
  obtain ⟨body,hBody,mid,time,hExec,hTime,hPost⟩ := hSem
  rw [he,Option.some.injEq] at hBody
  subst body
  obtain ⟨final,hTrace,hSpan,hKeep⟩ := oracleLightHighCappedZetaLinkSchedule_initialized sites cap
    hSweep hRow hl hLookup hs hd hDecode hDigit hDiv hm hq hMerge hLinkRow hChildren hChild hKey
    hCompact hPair hPack hLinks hRankLookup hDepth hSlot hPowers hLevels hBinary hFit hPowSearch
    hPlaces2 hPlaces4 hRadix2 hRadix4 hPlace2Word hPlace4Word hRadixWord hPow hRegion hPlaces2Fit
    hPlaces4Fit hMaskTapeFit hLabelTapeFit hDecoded hMaskPowers hLabelsPowers hMaskPlaces2
    hMaskPlaces4 hLabelsPlaces4 hLabelsMask hDecodedMask hDecodedLabels hData2 hData4 hSlotPow hSlotP2
    hSlotP4 hMask hDigits hKeys hRegionLinks hZero hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw
    hKeysRaw hKeysMask hKeysDigits hDstKeys hDstRaw hOff hDstOff hMaskOff hDigitsOff hKeysOff hRawOff
    hMaskTapeOff hLabelTapeOff hSlotOff hArena hOffsets hScratchOff hLinkPow hLinkP2 hLinkP4
    hLinkOffsets hScratchPow hScratchSearch hSearchFit hLinkSearch hKeyFit
    hOffsetReady hSearchReady hPowReady h2Ready h4Ready hExec
  refine ⟨mid,time,final,hTime,hTrace,?_,?_,?_⟩
  · simpa only [hLength,Nat.cast_mul,Nat.cast_ofNat] using hSpan
  · intro k hk i j
    exact hPost.2.1 (⟨k,hk⟩ : Fin schedule.length) i j
  · simpa only [hLength] using hKeep

end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK2Fmt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F2 `links`: sub-skeleton (formats and specifications)

F2 runs the legacy link generator `oracleLightHighCappedZetaLinkSchedule_produces`
(OracleLightHighLinkedObservedZeta.lean:265). Every index there is a parameter, so its 22 bodies
are a fixed leaf library (`h2q3k2Leaves`, with `powTableBody`). F2 adds one new body,
`h2q3k2Body`, fixed here:

1. It reads `S = sites` (`dsc[0]`, with `dsc = rw[2]` and `rw = r₀[1]`), `count = r₀[6]` and
   `offT = r₀[4]`.
2. It lays out the tables in the workspace `w`: `p2 = w`, `p4 = w+S`, `pw = w+2S` (`bits = 2S+2`
   cells), then `maskTape, labelTape, decoded, mask` (`S` each), `digits` (`S+1`), `keys` (`8`),
   `slot` (`1`) and the frontier `fr = w+9S+12`.
3. It builds `p2 = 2^i`, `p4 = 4^i` (`i < S`) and `pw = powList 2 bits` with `powTableBody`
   (`powTable_meets`). The search table is `pw` itself, with `levels = S+2 ≤ bits`.
4. It reads `blocks = pw[S] = 2^S`.
5. It calls the generator with `n = S`, `levels = S+2`, `bits = 2S+2`, `arena = dst`,
   `zeroCell = zc`, `links = lk` and `offsets = offT`. `V = 4^S` is a proof parameter only.

The legacy frame only covers cells below `fr`, so the body runs under the restricted limits
`h2Q3KLim lim (w+h2Q3KColWs D)`. `h2Q3K_imeets_restrict` gives the upper frame, and
`h2Q3KT_links` moves the table from `Fin sites` to `D.I`. Both steps are in the proved
composition.

Word facts: `2^(7·sites+5) ≤ h2Q3KW` (`h2q3kw_pow_le_W`, with the guard from
`h2q3kw_of_rec`) covers `2^S+1+2^levels`, `4^i·2^bits`, `2^n`, `4^n` and `5·count`
(`count ≤ 4^S·2^S`).

This file changes one hypothesis of the kit spec: `H2Q3KLinksSpec` now asks for
`dst+count·(sites+1) ≤ w` and `zc < w`, since the generator's address words must fit the
restricted space. The driver meets both, because its arena and zero cell lie below its call
workspace.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The procedure addresses of the F2 library. -/
structure H2Q3K2Addr where
  top : ℕ
  pow : ℕ
  entry : ℕ
  sweep : ℕ
  row : ℕ
  locate : ℕ
  lookup : ℕ
  step : ℕ
  decode : ℕ
  digit : ℕ
  div : ℕ
  divmod : ℕ
  emod : ℕ
  quot : ℕ
  merge : ℕ
  linkRow : ℕ
  children : ℕ
  child : ℕ
  key : ℕ
  compact : ℕ
  pair : ℕ
  pack : ℕ
  links : ℕ
  rankLookup : ℕ

/-- The leaf library (`pow`, then the 22 bodies of the link generator, in the order of the
fields of `H2Q3K2Addr`). -/
def h2q3k2Leaves (A : H2Q3K2Addr) : Program :=
  [powTableBody, selectorHighZetaLinkScheduleBody A.sweep, selectorHighZetaRankedSweepBody A.row,
    selectorHighZetaRankedLinksBody A.locate A.decode A.linkRow,
    selectorHighZetaBlockLocateBody A.lookup, selectorMaskLookupBody A.step,
    selectorMaskLookupStepBody, selectorHighZetaDecodeKeyBody A.digit A.merge,
    selectorHighOwnerCatalogDecodeBody A.div, selectorHighOwnerCatalogDigitBody A.divmod,
    selectorNatDivmodBody A.emod A.quot, emodBody, exactQuotientBody,
    selectorHighZetaParentDigitsBody, selectorHighZetaLinksFromDigitsBody A.children A.links,
    selectorHighZetaChildKeysBody A.child, selectorHighZetaChildKeyBody A.key,
    selectorHighZetaCompactKeyBody A.compact A.pair, selectorHighZetaDigitCompactBody,
    selectorHighZetaPackKeyBody A.pack, selectorHighZetaPackDigitsBody,
    selectorHighZetaLinksBody A.rankLookup, selectorHighZetaRankLookupBody]

/-- The leaf code facts: the `P[i]? = some _` hypotheses of
`oracleLightHighCappedZetaLinkSchedule_produces` and of `powTable_meets`. -/
def H2Q3K2LeafOK (A : H2Q3K2Addr) (P : Program) : Prop :=
  P[A.pow]? = some powTableBody ∧
  P[A.entry]? = some (selectorHighZetaLinkScheduleBody A.sweep) ∧
  P[A.sweep]? = some (selectorHighZetaRankedSweepBody A.row) ∧
  P[A.row]? = some (selectorHighZetaRankedLinksBody A.locate A.decode A.linkRow) ∧
  P[A.locate]? = some (selectorHighZetaBlockLocateBody A.lookup) ∧
  P[A.lookup]? = some (selectorMaskLookupBody A.step) ∧
  P[A.step]? = some selectorMaskLookupStepBody ∧
  P[A.decode]? = some (selectorHighZetaDecodeKeyBody A.digit A.merge) ∧
  P[A.digit]? = some (selectorHighOwnerCatalogDecodeBody A.div) ∧
  P[A.div]? = some (selectorHighOwnerCatalogDigitBody A.divmod) ∧
  P[A.divmod]? = some (selectorNatDivmodBody A.emod A.quot) ∧
  P[A.emod]? = some emodBody ∧ P[A.quot]? = some exactQuotientBody ∧
  P[A.merge]? = some selectorHighZetaParentDigitsBody ∧
  P[A.linkRow]? = some (selectorHighZetaLinksFromDigitsBody A.children A.links) ∧
  P[A.children]? = some (selectorHighZetaChildKeysBody A.child) ∧
  P[A.child]? = some (selectorHighZetaChildKeyBody A.key) ∧
  P[A.key]? = some (selectorHighZetaCompactKeyBody A.compact A.pair) ∧
  P[A.compact]? = some selectorHighZetaDigitCompactBody ∧
  P[A.pair]? = some (selectorHighZetaPackKeyBody A.pack) ∧
  P[A.pack]? = some selectorHighZetaPackDigitsBody ∧
  P[A.links]? = some (selectorHighZetaLinksBody A.rankLookup) ∧
  P[A.rankLookup]? = some selectorHighZetaRankLookupBody

/-- The F2 body (locals `0 r₀, 1 lk, 2 dst, 3 zc, 4 w`; see the module doc). -/
def h2q3k2Body (pPow pEntry : ℕ) : Stmt :=
  .set 5 (M (v 0 +' k 1)) ;; .set 5 (M (v 5 +' k 2)) ;; .set 5 (M (v 5 +' k 0)) ;;
  .set 6 (M (v 0 +' k 6)) ;; .set 7 (M (v 0 +' k 4)) ;;
  .set 8 (v 5 +' k 2) ;; .set 9 ((v 5 *' k 2) +' k 2) ;;
  .set 11 (v 4) ;; .set 12 (v 4 +' v 5) ;; .set 13 (v 12 +' v 5) ;; .set 14 (v 13 +' v 9) ;;
  .set 15 (v 14 +' v 5) ;; .set 16 (v 15 +' v 5) ;; .set 17 (v 16 +' v 5) ;;
  .set 18 (v 17 +' v 5) ;; .set 19 ((v 18 +' v 5) +' k 1) ;; .set 20 (v 19 +' k 8) ;;
  .set 21 (v 20 +' k 1) ;;
  .call pPow [v 11, v 5, k 2] 22 ;; .call pPow [v 12, v 5, k 4] 22 ;;
  .call pPow [v 13, v 9, k 2] 22 ;;
  .set 10 (M (v 13 +' v 5)) ;;
  .call pEntry [v 5, v 6, v 8, v 10, v 7, v 13, v 20, v 11, v 12, v 21, v 9, v 14, v 15, v 16,
    v 17, v 18, v 19, v 2, v 3, v 1] 22 ;;
  .set 0 (k 0)

/-- (K2a) The body at `A.top`, under the limits restricted to the workspace end, writes the
link table over `Fin sites` (`H2Q3KTLinksAt`) and keeps every cell below `w` outside the table.
Hypotheses: those of `H2Q3KLinksSpec`. -/
def H2Q3K2BodySpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3K2Addr) (P : Program) :
    Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (o : H2Q3KObj x hp) (lk dst zc w : ℕ),
    o.Rec Q ps lim hn source plan b hb mem live → Std lim → d+12 ≤ lim.depth →
    o.fr₀ ≤ lk → lk+5*o.D.count*h2QSites x hp ≤ w → w+h2Q3KColWs o.D ≤ lim.space →
    dst+o.D.count*(h2QSites x hp+1) ≤ w → zc < w →
    ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word →
    IMeets (h2Q3KLim lim (w+h2Q3KColWs o.D)) P A.top d
      [(o.r₀ : ℤ),(lk : ℤ),(dst : ℤ),(zc : ℤ),(w : ℤ)] mem live
      (c*((o.D.count+1)*(h2QSites x hp+1)^4))
      (fun _ μ' r' => (∀ y < w, Outside lk (5*o.D.count*h2QSites x hp) y → μ' y = mem y) ∧
        live ⊆ r' ∧ oracleLightDenseSpan r' lk (5*o.D.count*h2QSites x hp) ∧
        H2Q3KTLinksAt o.D o.e μ' lk dst zc)

/-- The sub-addresses of the F2 library at base `b` (leaves `b..b+22`, the body at `b+23`). -/
def h2q3k2Addr (b : ℕ) : H2Q3K2Addr where
  pow := b
  entry := b+1
  sweep := b+2
  row := b+3
  locate := b+4
  lookup := b+5
  step := b+6
  decode := b+7
  digit := b+8
  div := b+9
  divmod := b+10
  emod := b+11
  quot := b+12
  merge := b+13
  linkRow := b+14
  children := b+15
  child := b+16
  key := b+17
  compact := b+18
  pair := b+19
  pack := b+20
  links := b+21
  rankLookup := b+22
  top := b+23

/-- The F2 library at base `b`. -/
def h2q3k2Lib (b : ℕ) : Program :=
  h2q3k2Leaves (h2q3k2Addr b) ++ [h2q3k2Body (h2q3k2Addr b).pow (h2q3k2Addr b).entry]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK2Parts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F2 `links`: the stub and the composition

| stub | size | template | notes |
|---|---|---|---|
| `h2Q3K2_body` | L (~600) | `oracleLightHighCappedZetaLinkSchedule_produces` (OracleLightHighLinkedObservedZeta.lean:265), `powTable_meets`, the setup pattern of `h2q3k1cSetup_iends` (FrontierH2_Q3_DictBankK1cSetup) | one `IEnds` pass under the restricted limits. The generator's IMeets is the `∃ mid time final` of `_produces` with `IMeets.of_body`. The powers tables need `IMeets` for `powTableBody`: `powTable_meets` plus a short initialized lemma (stores only, as `selectorHighZetaColumnStore_initialized`). The word facts come from `h2q3kw_pow_le_W` and `h2q3kw_of_rec`. Keys: `key.1 < 2^S ≤ V = 4^S` and `key.2 < 4^S`. |

Shared stubs used by the composition: `h2Q3K_iexec_restrict` and `h2Q3KT_links`
(`FrontierH2_Q3_DictBankKSubParts`).

`h2Q3K_k2_links_of_parts : type_of% @h2Q3K_k2_links` is proved here.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (K2a, L) The F2 body. -/
theorem h2Q3K2_body (Q : H2MDictReq) (ps : PlanStage) : ∃ c : ℕ, ∀ (A : H2Q3K2Addr) (P : Program),
    P[A.top]? = some (h2q3k2Body A.pow A.entry) → H2Q3K2LeafOK A P →
    H2Q3K2BodySpec Q ps c A P := by
  sorry

/-! ## Composition (proved) -/

/-- (proved) The installed F2 library gives the leaf facts and the body. -/
theorem h2q3k2_installed {P : Program} {b : ℕ} (h : Installed P b (h2q3k2Lib b)) :
    H2Q3K2LeafOK (h2q3k2Addr b) P ∧
    P[(h2q3k2Addr b).top]? = some (h2q3k2Body (h2q3k2Addr b).pow (h2q3k2Addr b).entry) := by
  have g := fun i (hi : i < (h2q3k2Lib b).length) => h2Q3K_installed_get h i hi
  have hl : (h2q3k2Lib b).length = 24 := by simp [h2q3k2Lib, h2q3k2Leaves]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩ <;>
  first
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 0 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 1 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 2 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 3 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 4 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 5 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 6 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 7 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 8 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 9 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 10 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 11 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 12 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 13 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 14 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 15 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 16 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 17 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 18 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 19 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 20 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 21 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 22 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 23 (by omega)

/-- (proved) `StrictMono e` from the tabs record. -/
theorem h2q3k2_mono {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    {o : H2Q3KObj x hp} (h : o.Rec Q ps lim hn source plan b hb mem live) :
    letI := o.D.ord; StrictMono o.e := by
  obtain ⟨-, -, -, -, hW, -, -⟩ := h
  obtain ⟨-, -, -, -, -, hNat, -⟩ := hW
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, -, -, -, hmono, -⟩ := hNat
  exact hmono

/-- (proved) The F2 part from the body stub. -/
def h2q3k2Part (Q : H2MDictReq) (ps : PlanStage) (c : ℕ)
    (hB : ∀ (A : H2Q3K2Addr) (P : Program), P[A.top]? = some (h2q3k2Body A.pow A.entry) →
      H2Q3K2LeafOK A P → H2Q3K2BodySpec Q ps c A P) :
    H2Q3KPart 1 (fun A _ => A.links) (fun _ _ => True) (H2Q3KLinksSpec Q ps c) where
  lib A := h2q3k2Lib (A.links-23)
  len := 24
  hlen _ := by simp [h2q3k2Lib, h2q3k2Leaves]
  ent := ![23]
  spec A P base hown hinst _ := by
    have hA : A.links = base+23 := by simpa using hown 0
    rw [show A.links-23 = base by omega] at hinst
    obtain ⟨hL, hT⟩ := h2q3k2_installed hinst
    have gB := hB _ P hT hL
    intro lim d x _ hp hn source plan b hb mem live o lk dst zc w hRec hStd hd h1 h2 h3 h4 h5 hW
    have hI := h2Q3K_imeets_restrict h3
      (gB lim d hn source plan b hb mem live o lk dst zc w hRec hStd hd h1 h2 h3 h4 h5 hW)
    have htop : (h2q3k2Addr base).top = A.links := by simp [h2q3k2Addr, hA]
    rw [htop] at hI
    refine hI.mono le_rfl ?_
    rintro _ μ' r' ⟨⟨hlow, hlive, hspan, hJ⟩, hup⟩
    refine ⟨?_, hlive, hspan, h2Q3KT_links o.D o.e (h2q3k2_mono hRec) hJ⟩
    rintro y ⟨hy1, hy2⟩
    rcases hy2 with hy | hy
    · exact hlow y hy hy1
    · exact hup y hy

/-- (F2, proved from the parts) -/
theorem h2Q3K_k2_links_of_parts : type_of% @h2Q3K_k2_links := by
  intro Q ps
  obtain ⟨c, hB⟩ := h2Q3K2_body Q ps
  exact ⟨c, ⟨h2q3k2Part Q ps c hB⟩⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL2Pow` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F2 `links`: the powers tables as `IMeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- `powTable` as an initialized procedure: the table, the frame, the live set. -/
theorem h2q3k2l_pow_imeets {lim : Limits} {P : Program} {p d dst L b : ℕ} {μ : ℕ → ℤ}
    {r : Set ℤ} (hp : P[p]? = some powTableBody) (hw : (lim.space : ℤ) ≤ lim.word)
    (hdst : dst + L ≤ lim.space) (hpow : ∀ j ≤ L, ((b ^ j : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(dst : ℤ), (L : ℤ), (b : ℤ)] μ r (powTableTime L)
      (fun _ μ' r' => (Seg μ' dst (powList b L) ∧ SameOutside μ μ' dst L) ∧
        (r ⊆ r' ∧ oracleLightDenseSpan r' dst L)) := by
  refine IMeets.of_meets (powTable_meets hp hw hdst hpow) ?_
  intro body out t hb hE
  rw [hp, Option.some.injEq] at hb
  subst hb
  obtain ⟨r', hI, hspan⟩ := oracleLightPowTable_initialized (r := r) hE
  refine ⟨r', hI, hI.keeps, ?_⟩
  intro i hi hil
  have := hspan i hi (by simpa [frame] using hil)
  simpa [frame] using this

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL2Core` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F2 `links`: the generator at the body's layout
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3k2l_emod {lim : Limits} {S w Mo : ℕ} (hSp : (lim.space : ℤ) ≤ lim.word)
    (h256 : (256 : ℤ) ≤ lim.word) (hW : ((2^(7*S+5) : ℕ) : ℤ) ≤ lim.word)
    (hTop : w+11*S+15 ≤ lim.space) (h1 : 1 ≤ Mo) (h4 : Mo ≤ 4^(S+1)) :
    Emod.Pre lim Mo (4^S) (w+9*S+12) := by
  refine ⟨h1, hSp, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos S with rfl | hS
    · norm_num at h4 ⊢
      omega
    · have e : 4^(S+1) = 4*4^S := by ring
      have h5 : 2^(2*S+6) ≤ 2^(7*S+5) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e2 : 2^(2*S+6) = 64*4^S := by rw [pow_add, pow_mul]; norm_num; ring
      have h6 : 1 ≤ 4^S := Nat.one_le_pow _ _ (by norm_num)
      have : 4*4^S+4*Mo+16 ≤ 2^(7*S+5) := by omega
      exact le_trans (by exact_mod_cast this) hW
  · have hlog : Nat.log 2 (4^S+1) ≤ 2*S+1 := by
      have : 4^S+1 < 2^(2*S+2) := by
        have e : 2^(2*S+2) = 4*4^S := by rw [pow_add, pow_mul]; ring
        have h6 : 1 ≤ 4^S := Nat.one_le_pow _ _ (by norm_num)
        omega
      have := Nat.log_lt_of_lt_pow (by omega) this
      omega
    omega

open Classical in
theorem h2q3k2l_core {lim : Limits} {P : Program} {d S lk dst zc w offT : ℕ} {μ : ℕ → ℤ}
    {ready : Set ℤ} {G : Type} (sites : G → Finset (Fin S)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin S) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (A : H2Q3K2Addr) (hL : H2Q3K2LeafOK A P)
    (hDepth : d+7 < lim.depth) (hSp : (lim.space : ℤ) ≤ lim.word) (h256 : (256 : ℤ) ≤ lim.word)
    (hW : ((2^(7*S+5) : ℕ) : ℤ) ≤ lim.word) (hTop : w+11*S+15 ≤ lim.space)
    (hZc : zc < lim.space)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin S)+1),
      μ (offT+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ))
    (hP2 : Seg μ w (powList 2 S)) (hP4 : Seg μ (w+S) (powList 4 S))
    (hPw : Seg μ (w+2*S) (powList 2 (2*S+2)))
    (hR0 : oracleLightDenseSpan ready offT (2^S+1)) (hR2 : oracleLightDenseSpan ready w S)
    (hR4 : oracleLightDenseSpan ready (w+S) S) (hRw : oracleLightDenseSpan ready (w+2*S) (2*S+2)) :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let bases := fun i : Fin count => (ranking.symm i).val
    let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨fun _ => some (false,false),by intro g; simp⟩
    let lookup := fun w => if h : AlignedBaseWithinCaps sites cap w then ranking ⟨w,h⟩ else ranking fallback
    let schedule := (Finset.univ.sort : List (Fin S)).reverse
    lk+5*count*S ≤ w → offT+(2^S+1) ≤ lk → dst+count*(S+1) ≤ w →
    ∃ mid time final,
      time ≤ selectorHighZetaLinkScheduleTime S count (S+2) (4^S) (2*S+2) ∧
      OracleNativeInitializedExec lim P d (selectorHighZetaLinkScheduleBody A.sweep)
        ⟨frame (selectorHighZetaLinkScheduleArgs S count (S+2) (2^S) offT (w+2*S) (w+9*S+11) w
          (w+S) (w+9*S+12) (2*S+2) (w+4*S+2) (w+5*S+2) (w+6*S+2) (w+7*S+2) (w+8*S+2) (w+9*S+3)
          dst zc lk),μ⟩ mid time ready final ∧
      oracleLightDenseSpan final lk (5*count*S) ∧
      (∀ k (hk : k < schedule.length) (i : Fin count) (j : Fin 5),
        mid.mem (lk+5*count*k+(5*i.val+j.val)) =
          (highZetaRankAddress bases lookup schedule[k] (dst+count*k) zc i j : ℤ)) ∧
      ∀ x, x < w → Outside lk (5*count*S) x → mid.mem x = μ x := by
  intro count ranking bases fallback lookup schedule hlk hoff hdst
  obtain ⟨hpow, he, hSweep, hRow, hl, hLookup, hs, hd, hDecode, hDigit, hDiv, hm, hq, hMerge,
    hLinkRow, hChildren, hChild, hKey, hCompact, hPair, hPack, hLinks, hRankLookup⟩ := hL
  have h4S : (4 : ℕ)^S = 2^(2*S) := by rw [pow_mul]; norm_num
  have hS2 : 2^S ≤ 2^(7*S+5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hS4 : 2^(2*S) ≤ 2^(7*S+5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hS6 : 2^(2*S+4) ≤ 2^(7*S+5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hSS : S < 2^S := Nat.lt_two_pow_self
  have hWz : ∀ n : ℕ, n ≤ 2^(7*S+5) → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn) hW
  have hKeyB : ∀ i : Fin count,
      let key := alignedCappedBaseOffsetKey sites cap (ranking.symm i)
      key.1.val ≤ 4^S ∧ key.2.val ≤ 4^S ∧ key.1.val < 2^(2*S+2) ∧ key.2.val < 2^(2*S+2) := by
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := selectorHighDictionarySchedule_keyBounds sites cap (ranking.symm i)
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2*S+1 ≤ 2*S+2)
    exact ⟨h1, h2, h3.trans_le hp, h4.trans_le hp⟩
  have hc5 : count ≤ 5^S := by
    have h1 := Fintype.card_congr ranking
    rw [Fintype.card_fin] at h1
    have h2 : Fintype.card {base // AlignedBaseWithinCaps sites cap base} ≤
        Fintype.card (Fin S → Option (Bool × Bool)) := Fintype.card_subtype_le _
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_option, Fintype.card_prod,
      Fintype.card_bool] at h2
    norm_num at h2
    show count ≤ _
    omega
  have hc5' : 5*count ≤ 2^(7*S+5) := by
    have : 5*5^S ≤ 2^(7*S+5) := by
      calc 5*5^S ≤ 8*8^S := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by norm_num) _)
        _ = 2^(3*S+3) := by rw [pow_add, pow_mul]; norm_num; ring
        _ ≤ 2^(7*S+5) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hlk' : lk + 5 * (∑ code, alignedMaskBlockSize sites cap code) * S ≤ w := hlk
  have hdst' : dst + (∑ code, alignedMaskBlockSize sites cap code) * S +
      (∑ code, alignedMaskBlockSize sites cap code) ≤ w := by
    have e : count * (S+1) = count * S + count := by ring
    show dst + count * S + count ≤ w
    omega
  have key := oracleLightHighCappedZetaLinkSchedule_produces (lim := lim) (P := P) (d := d)
    (n := S) (levels := S+2) (offsets := offT) (powers := w+2*S) (slot := w+9*S+11) (p2 := w)
    (p4 := w+S) (fr := w+9*S+12) (bits := 2*S+2) (maskTape := w+4*S+2) (labelTape := w+5*S+2)
    (decoded := w+6*S+2) (mask := w+7*S+2) (digits := w+8*S+2) (keys := w+9*S+3)
    (arena := dst) (zeroCell := zc) (links := lk) (V := 4^S) (μ := μ) (ready := ready)
    sites cap he hSweep hRow hl hLookup hs hd hDecode hDigit hDiv hm hq hMerge hLinkRow hChildren
    hChild hKey hCompact hPair hPack hLinks hRankLookup (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hOffsets
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hKeyB ?_ ?_ ?_ ?_ ?_ 
  all_goals first | omega | (simp only [Apart, Outside, Fintype.card_fin]; omega) | skip
  · obtain ⟨mid, time, final, hT, hE, hSpan, hLinksV, hKeep⟩ := key
    have hlen : ((Finset.univ.sort (· ≤ ·) : List (Fin S)).reverse).length = S := by
      simp [Fin.sort_univ]
    refine ⟨mid, time, final, hT, ?_, ?_, hLinksV, ?_⟩
    · simpa only [Fintype.card_fin] using hE
    · have h := hSpan
      simp only [hlen, Nat.cast_mul, Nat.cast_ofNat] at h
      exact h
    · intro x hx hout
      refine hKeep x (by simpa [hlen] using hout) ?_
      simp only [Outside]
      omega
  · simp only [Fintype.card_fin]
    have : 2^(S+2) = 4*2^S := by ring
    have := Nat.one_le_two_pow (n := S)
    omega
  · simp only [Fintype.card_fin]
    have h3 : 2^(S+3) ≤ 2^(7*S+5) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e3 : 2^(S+3) = 8*2^S := by ring
    have e2 : 2^(S+2) = 4*2^S := by ring
    have := Nat.one_le_two_pow (n := S)
    exact le_trans (by exact_mod_cast (show 2^S+1+2^(S+2) ≤ 2^(7*S+5) by omega)) hW
  · intro i hi
    have := hPw i (by simp; omega)
    simpa using this
  · intro i hi
    exact h2q3k2l_emod hSp h256 hW hTop (Nat.one_le_two_pow) (by
      calc 2^i ≤ 4^S := by rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ 4^(S+1) := Nat.pow_le_pow_right (by norm_num) (by omega))
  · intro i hi
    exact h2q3k2l_emod hSp h256 hW hTop (Nat.one_le_pow _ _ (by norm_num)) (by
      calc 4^i ≤ 4^(S+1) := Nat.pow_le_pow_right (by norm_num) (by omega))
  · exact h2q3k2l_emod hSp h256 hW hTop (by norm_num) (by
      calc 2 ≤ 4^1 := by norm_num
        _ ≤ 4^(S+1) := Nat.pow_le_pow_right (by norm_num) (by omega))
  · exact h2q3k2l_emod hSp h256 hW hTop (by norm_num) (by
      calc 4 ≤ 4^1 := by norm_num
        _ ≤ 4^(S+1) := Nat.pow_le_pow_right (by norm_num) (by omega))
  · intro i hi
    have : 2^i*2^(2*S+2) ≤ 2^(7*S+5) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans (by exact_mod_cast this) hW
  · intro i hi
    have : 4^i*2^(2*S+2) ≤ 2^(7*S+5) := by
      rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans (by exact_mod_cast this) hW
  · have : 4*2^(2*S+2) ≤ 2^(7*S+5) := by
      rw [show (4:ℕ) = 2^2 by norm_num, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans (by exact_mod_cast this) hW
  · intro i hi
    have := hP2 i (by simpa using hi)
    simpa using this
  · intro i hi
    have := hP4 i (by simpa using hi)
    simpa using this
  · intro i hi hl
    simpa only [Fintype.card_fin] using hR0 i hi (by simpa using hl)
  · intro i hi hl
    simpa [add_assoc] using hRw i hi (by push_cast at hl ⊢; omega)
  · simpa using hRw
  · simpa using hR4

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL2Set` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F2 `links`: the 21 register sets of the body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The locals after the sets of `h2q3k2Body` (local 10 is still zero). -/
def h2q3k2Loc (r0 lk dst zc w S cnt offT : ℕ) : List ℤ :=
  [(r0 : ℤ), (lk : ℤ), (dst : ℤ), (zc : ℤ), (w : ℤ), (S : ℤ), (cnt : ℤ), (offT : ℤ),
    ((S+2 : ℕ) : ℤ), ((2*S+2 : ℕ) : ℤ), 0, (w : ℤ), ((w+S : ℕ) : ℤ), ((w+2*S : ℕ) : ℤ),
    ((w+4*S+2 : ℕ) : ℤ), ((w+5*S+2 : ℕ) : ℤ), ((w+6*S+2 : ℕ) : ℤ), ((w+7*S+2 : ℕ) : ℤ),
    ((w+8*S+2 : ℕ) : ℤ), ((w+9*S+3 : ℕ) : ℤ), ((w+9*S+11 : ℕ) : ℤ), ((w+9*S+12 : ℕ) : ℤ)]

theorem h2q3k2l_setup {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {r0 lk dst zc w rw dsc S cnt offT T : ℕ} {Q : State → Set ℤ → Prop} {t : Stmt}
    (h100 : (100 : ℤ) ≤ lim.word) (hSp : (lim.space : ℤ) ≤ lim.word)
    (m1 : μ (r0+1) = rw) (m2 : μ (rw+2) = dsc) (m3 : μ dsc = S) (m4 : μ (r0+6) = cnt)
    (m5 : μ (r0+4) = offT)
    (l1 : ((r0+1 : ℕ) : ℤ) ∈ r) (l2 : ((rw+2 : ℕ) : ℤ) ∈ r) (l3 : (dsc : ℤ) ∈ r)
    (l4 : ((r0+6 : ℕ) : ℤ) ∈ r) (l5 : ((r0+4 : ℕ) : ℤ) ∈ r)
    (a1 : r0+6 < lim.space) (a2 : rw+2 < lim.space) (a3 : dsc < lim.space)
    (hF : w+9*S+12 ≤ lim.space) (hT : 400 ≤ T)
    (h : IEnds lim P d t ⟨frame (h2q3k2Loc r0 lk dst zc w S cnt offT), μ⟩ r (T-400) Q) :
    IEnds lim P d
      (.set 5 (M (v 0 +' k 1)) ;; .set 5 (M (v 5 +' k 2)) ;; .set 5 (M (v 5 +' k 0)) ;;
       .set 6 (M (v 0 +' k 6)) ;; .set 7 (M (v 0 +' k 4)) ;;
       .set 8 (v 5 +' k 2) ;; .set 9 ((v 5 *' k 2) +' k 2) ;;
       .set 11 (v 4) ;; .set 12 (v 4 +' v 5) ;; .set 13 (v 12 +' v 5) ;; .set 14 (v 13 +' v 9) ;;
       .set 15 (v 14 +' v 5) ;; .set 16 (v 15 +' v 5) ;; .set 17 (v 16 +' v 5) ;;
       .set 18 (v 17 +' v 5) ;; .set 19 ((v 18 +' v 5) +' k 1) ;; .set 20 (v 19 +' k 8) ;;
       .set 21 (v 20 +' k 1) ;; t)
      ⟨frame [(r0 : ℤ), (lk : ℤ), (dst : ℤ), (zc : ℤ), (w : ℤ)], μ⟩ r T Q := by
  have hs0 : (0 : ℤ) ≤ lim.space := by positivity
  have hW : ∀ n : ℕ, n ≤ lim.space → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn) hSp
  have hF' := hW _ hF
  push_cast at hF'
  refine IEnds.setToThen (rw : ℤ) (lp_load_gives (addr := r0+1) (by lq_side []) (by omega)
    (by simpa using m1)) (lp_load_reads (reads_reg rfl) (by lq_side []) l1)
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (dsc : ℤ) (lp_load_gives (addr := rw+2) (by lq_side []) (by omega)
    (by simpa using m2)) (lp_load_reads (reads_reg rfl) (by lq_side []) l2)
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (S : ℤ) (lp_load_gives (addr := dsc) (by lq_side []) (by omega)
    m3) (lp_load_reads (reads_reg rfl) (by lq_side []) l3)
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (cnt : ℤ) (lp_load_gives (addr := r0+6) (by lq_side []) (by omega)
    (by simpa using m4)) (lp_load_reads (reads_reg rfl) (by lq_side []) l4)
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (offT : ℤ) (lp_load_gives (addr := r0+4) (by lq_side []) (by omega)
    (by simpa using m5)) (lp_load_reads (reads_reg rfl) (by lq_side []) l5)
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen ((S+2:ℕ):ℤ) (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen ((2*S+2:ℕ):ℤ) (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (w:ℤ) (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen ((w+S:ℕ):ℤ) (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen ((w+2*S:ℕ):ℤ) (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen ((w+4*S+2:ℕ):ℤ) (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen ((w+5*S+2:ℕ):ℤ) (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen ((w+6*S+2:ℕ):ℤ) (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen ((w+7*S+2:ℕ):ℤ) (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen ((w+8*S+2:ℕ):ℤ) (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen ((w+9*S+3:ℕ):ℤ) (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen ((w+9*S+11:ℕ):ℤ) (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen ((w+9*S+12:ℕ):ℤ) (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  exact h.mono (by simp [Expr.cost]; omega) (fun _ _ hq => hq)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL2Pows` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F2 `links`: the three powers tables of the body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3k2l_pows {lim : Limits} {P : Program} {d S lk dst zc w offT r0 cnt T pPow : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} {t1 : Stmt} {Q : State → Set ℤ → Prop}
    (hp : P[pPow]? = some powTableBody) (hd : d < lim.depth) (hSp : (lim.space : ℤ) ≤ lim.word)
    (hW : ((2^(7*S+5) : ℕ) : ℤ) ≤ lim.word) (hTop : w+4*S+2 ≤ lim.space)
    (h100 : (100 : ℤ) ≤ lim.word) (hT : 3*(17*(2*S+2)+30) ≤ T)
    (h : ∀ (μ3 : ℕ → ℤ) (r3 : Set ℤ) (ret : ℤ), Seg μ3 w (powList 2 S) →
      Seg μ3 (w+S) (powList 4 S) → Seg μ3 (w+2*S) (powList 2 (2*S+2)) →
      (∀ x, Outside w (4*S+2) x → μ3 x = μ x) → r ⊆ r3 → oracleLightDenseSpan r3 w S →
      oracleLightDenseSpan r3 (w+S) S → oracleLightDenseSpan r3 (w+2*S) (2*S+2) →
      IEnds lim P d t1 ⟨frame (h2q3k2Loc r0 lk dst zc w S cnt offT ++ [ret]), μ3⟩ r3
        (T-3*(17*(2*S+2)+30)) Q) :
    IEnds lim P d
      (.call pPow [v 11, v 5, k 2] 22 ;; .call pPow [v 12, v 5, k 4] 22 ;;
        .call pPow [v 13, v 9, k 2] 22 ;; t1)
      ⟨frame (h2q3k2Loc r0 lk dst zc w S cnt offT), μ⟩ r T Q := by
  have hWz : ∀ n : ℕ, n ≤ 2^(7*S+5) → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn) hW
  have hSz : ∀ n : ℕ, n ≤ lim.space → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn) hSp
  have hSS : S < 2^S := Nat.lt_two_pow_self
  have hp2 : ∀ j ≤ 2*S+2, ((2^j : ℕ) : ℤ) ≤ lim.word := fun j hj =>
    hWz _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hp2' : ∀ j ≤ S, ((2^j : ℕ) : ℤ) ≤ lim.word := fun j hj => hp2 j (by omega)
  have hp4 : ∀ j ≤ S, ((4^j : ℕ) : ℤ) ≤ lim.word := fun j hj => hWz _ (by
    calc 4^j = 2^(2*j) := by rw [pow_mul]; norm_num
      _ ≤ 2^(7*S+5) := Nat.pow_le_pow_right (by norm_num) (by omega))
  have e22 : ∀ ret : ℤ, setLocal (h2q3k2Loc r0 lk dst zc w S cnt offT) 22 ret =
      h2q3k2Loc r0 lk dst zc w S cnt offT ++ [ret] := fun _ => rfl
  have e22' : ∀ a b : ℤ, setLocal (h2q3k2Loc r0 lk dst zc w S cnt offT ++ [a]) 22 b =
      h2q3k2Loc r0 lk dst zc w S cnt offT ++ [b] := fun _ _ => rfl
  have hc : ∀ n, n ≤ T → n ≤ T := fun _ h => h
  refine IEnds.callToThen (h2q3k2l_pow_imeets (b := 2) (dst := w) (L := S) hp hSp (by omega) hp2')
    ⟨?_, ?_⟩ ?_ hd (by simp [Expr.cost, powTableTime]; omega) ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> lq_side [h2q3k2Loc]
  · lq_side [h2q3k2Loc]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact reads_reg rfl
  intro ret μ1 r1 ⟨⟨hS1, hO1⟩, hr1, hs1⟩
  rw [e22]
  refine IEnds.callToThen (h2q3k2l_pow_imeets (b := 4) (dst := w+S) (L := S) hp hSp (by omega) hp4)
    ⟨?_, ?_⟩ ?_ hd (by simp [Expr.cost, powTableTime]; omega) ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> lq_side [h2q3k2Loc]
  · lq_side [h2q3k2Loc]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact reads_reg rfl
  intro ret2 μ2 r2 ⟨⟨hS2, hO2⟩, hr2, hs2⟩
  rw [e22']
  refine IEnds.callToThen (h2q3k2l_pow_imeets (b := 2) (dst := w+2*S) (L := 2*S+2) hp hSp (by omega) hp2)
    ⟨?_, ?_⟩ ?_ hd (by simp [Expr.cost, powTableTime]; omega) ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> lq_side [h2q3k2Loc]
  · lq_side [h2q3k2Loc]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact reads_reg rfl
  intro ret3 μ3 r3 ⟨⟨hS3, hO3⟩, hr3, hs3⟩
  rw [e22']
  have o1 : ∀ x, Outside w (4*S+2) x → μ3 x = μ x := fun x hx => by
    rw [hO3 x (by unfold Outside at hx ⊢; omega), hO2 x (by unfold Outside at hx ⊢; omega),
      hO1 x (by unfold Outside at hx ⊢; omega)]
  refine (h μ3 r3 ret3 ?_ ?_ ?_ o1 (hr1.trans (hr2.trans hr3)) ?_ ?_ hs3).mono (by simp [Expr.cost, powTableTime]; omega)
    (fun _ _ hq => hq)
  · intro i hi
    rw [length_powList] at hi
    rw [hO3 (w+i) (by unfold Outside; omega), hO2 (w+i) (by unfold Outside; omega)]
    exact hS1 i (by rw [length_powList]; exact hi)
  · intro i hi
    rw [length_powList] at hi
    rw [hO3 (w+S+i) (by unfold Outside; omega)]
    exact hS2 i (by rw [length_powList]; exact hi)
  · exact hS3
  · exact fun i hi hl => hr3 (hr2 (hs1 i hi hl))
  · exact fun i hi hl => hr3 (hs2 i hi hl)

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL2Run` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F2 `links`: the body as one initialized run
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The clock of the body. -/
def h2q3k2lT (S count : ℕ) : ℕ :=
  600+3*(17*(2*S+2)+30)+selectorHighZetaLinkScheduleTime S count (S+2) (4^S) (2*S+2)

open Classical in
theorem h2q3k2l_run {lim : Limits} {P : Program} {d S lk dst zc w offT r0 rw dsc : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} {G : Type} (sites : G → Finset (Fin S)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin S) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (A : H2Q3K2Addr) (hL : H2Q3K2LeafOK A P)
    (hDepth : d+12 ≤ lim.depth) (hSp : (lim.space : ℤ) ≤ lim.word) (h256 : (256 : ℤ) ≤ lim.word)
    (hW : ((2^(7*S+5) : ℕ) : ℤ) ≤ lim.word) (hTop : w+11*S+15 ≤ lim.space)
    (hZc : zc < lim.space)
    (m1 : μ (r0+1) = rw) (m2 : μ (rw+2) = dsc) (m3 : μ dsc = S)
    (m4 : μ (r0+6) = ((∑ code, alignedMaskBlockSize sites cap code : ℕ) : ℤ))
    (m5 : μ (r0+4) = offT)
    (l1 : ((r0+1 : ℕ) : ℤ) ∈ r) (l2 : ((rw+2 : ℕ) : ℤ) ∈ r) (l3 : (dsc : ℤ) ∈ r)
    (l4 : ((r0+6 : ℕ) : ℤ) ∈ r) (l5 : ((r0+4 : ℕ) : ℤ) ∈ r)
    (a1 : r0+6 < lim.space) (a2 : rw+2 < lim.space) (a3 : dsc < lim.space)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin S)+1),
      μ (offT+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ))
    (hR0 : oracleLightDenseSpan r offT (2^S+1))
    (hlk : lk+5*(∑ code, alignedMaskBlockSize sites cap code)*S ≤ w) (hoff : offT+(2^S+1) ≤ lk)
    (hdst : dst+(∑ code, alignedMaskBlockSize sites cap code)*(S+1) ≤ w)
    {T : ℕ} (hT : h2q3k2lT S (∑ code, alignedMaskBlockSize sites cap code) ≤ T) :
    IEnds lim P d (h2q3k2Body A.pow A.entry) ⟨frame [(r0 : ℤ), (lk : ℤ), (dst : ℤ), (zc : ℤ), (w : ℤ)], μ⟩ r T
      (fun σ' r' => (∀ x, x < w → Outside lk (5*(∑ code, alignedMaskBlockSize sites cap code)*S) x →
          σ'.mem x = μ x) ∧ r ⊆ r' ∧
        oracleLightDenseSpan r' lk (5*(∑ code, alignedMaskBlockSize sites cap code)*S) ∧
        ∀ k (hk : k < ((Finset.univ.sort : List (Fin S)).reverse).length)
          (i : Fin (∑ code, alignedMaskBlockSize sites cap code)) (j : Fin 5),
          σ'.mem (lk+5*(∑ code, alignedMaskBlockSize sites cap code)*k+(5*i.val+j.val)) =
            (highZetaRankAddress
              (fun i : Fin (∑ code, alignedMaskBlockSize sites cap code) =>
                ((alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl).symm i).val)
              (fun w => if h : AlignedBaseWithinCaps sites cap w then
                  alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl ⟨w,h⟩ else
                  alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
                    ⟨fun _ => some (false,false),by intro g; simp⟩)
              ((Finset.univ.sort : List (Fin S)).reverse)[k] (dst+(∑ code, alignedMaskBlockSize sites cap code)*k)
              zc i j : ℤ)) := by
  have hpow := hL.1
  have hentry := hL.2.1
  unfold h2q3k2lT at hT
  have h100 : (100 : ℤ) ≤ lim.word := by omega
  unfold h2q3k2Body
  refine h2q3k2l_setup (T := T) (cnt := ∑ code, alignedMaskBlockSize sites cap code) h100 hSp m1 m2 m3
    m4 m5 l1 l2 l3 l4 l5 a1 a2 a3 (by omega) (by omega) ?_
  refine h2q3k2l_pows (pPow := A.pow) hpow (by omega) hSp hW (by omega) h100 (by omega) ?_
  intro μ3 r3 ret hS2 hS4 hSw hOut hr hs2 hs4 hsw
  have hSS : S < 2^S := Nat.lt_two_pow_self
  have hp2S : μ3 (w+2*S+S) = ((2^S : ℕ) : ℤ) := by
    have := hSw S (by simp; omega)
    simpa using this
  have hlS : ((w+2*S+S : ℕ) : ℤ) ∈ r3 := by
    have := hsw S (by positivity) (by push_cast; omega)
    push_cast at this ⊢
    simpa [add_assoc] using this
  have hCore := h2q3k2l_core (lim := lim) (P := P) (d := d+1) (S := S) (lk := lk) (dst := dst)
    (zc := zc) (w := w) (offT := offT) (μ := μ3) (ready := r3) sites cap A hL (by omega) hSp h256 hW
    hTop hZc ?_ hS2 hS4 hSw ?_ hs2 hs4 hsw
  rotate_left
  · intro code
    have hc := code.2
    simp only [Fintype.card_fin] at hc
    rw [hOut (offT+code.val) (by unfold Outside; omega)]
    exact hOffsets code
  · exact fun i hi hl => hr (hR0 i hi hl)
  obtain ⟨mid, time, final, hTm, hE, hSpan, hVals, hKeep⟩ := hCore hlk hoff hdst
  have hI : IMeets lim P A.entry (d+1)
      (selectorHighZetaLinkScheduleArgs S (∑ code, alignedMaskBlockSize sites cap code) (S+2) (2^S)
        offT (w+2*S) (w+9*S+11) w (w+S) (w+9*S+12) (2*S+2) (w+4*S+2) (w+5*S+2) (w+6*S+2)
        (w+7*S+2) (w+8*S+2) (w+9*S+3) dst zc lk) μ3 r3
      (selectorHighZetaLinkScheduleTime S (∑ code, alignedMaskBlockSize sites cap code) (S+2)
        (4^S) (2*S+2))
      (fun _ μ' r' => (∀ x, x < w → Outside lk (5*(∑ code, alignedMaskBlockSize sites cap code)*S) x →
          μ' x = μ3 x) ∧ r3 ⊆ r' ∧
        oracleLightDenseSpan r' lk (5*(∑ code, alignedMaskBlockSize sites cap code)*S) ∧
        ∀ k (hk : k < ((Finset.univ.sort : List (Fin S)).reverse).length)
          (i : Fin (∑ code, alignedMaskBlockSize sites cap code)) (j : Fin 5),
          μ' (lk+5*(∑ code, alignedMaskBlockSize sites cap code)*k+(5*i.val+j.val)) =
            (highZetaRankAddress
              (fun i : Fin (∑ code, alignedMaskBlockSize sites cap code) =>
                ((alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl).symm i).val)
              (fun w => if h : AlignedBaseWithinCaps sites cap w then
                  alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl ⟨w,h⟩ else
                  alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
                    ⟨fun _ => some (false,false),by intro g; simp⟩)
              ((Finset.univ.sort : List (Fin S)).reverse)[k] (dst+(∑ code, alignedMaskBlockSize sites cap code)*k)
              zc i j : ℤ)) :=
    ⟨_, hentry, mid, time, final, hE, hTm, hKeep, fun _ hx => hE.keeps hx, hSpan, hVals⟩
  refine IEnds.setToThen (((2^S : ℕ) : ℤ)) (lp_load_gives (addr := w+2*S+S)
    (by lq_side [h2q3k2Loc]) (by omega) hp2S)
    (lp_load_reads (reads_reg rfl) (by lq_side [h2q3k2Loc]) hlS) (by simp [Expr.cost]; omega) ?_
  refine IEnds.callToThen hI ⟨?_, ?_⟩ ?_ (by omega) (by simp [Expr.cost]; omega) ?_
  · simp [Expr.Safe]
  · simp [selectorHighZetaLinkScheduleArgs, h2q3k2Loc, frame, Expr.val]
  · simp [OracleNativeExpressionReads]
  intro ret' μ' r' ⟨hk, hsub, hsp, hv⟩
  refine IEnds.setTo 0 (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine ⟨fun x hx ho => ?_, hr.trans hsub, hsp, hv⟩
  show _ = μ x
  change μ' x = μ x
  rw [hk x hx ho]
  exact hOut x (by unfold Outside at ho ⊢; omega)



end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL2Time` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F2 `links`: the clock bound
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3k2l_log_le (S : ℕ) : Nat.log 2 (4^S+1) ≤ 2*S+1 := by
  have h6 : 1 ≤ 4^S := Nat.one_le_pow _ _ (by norm_num)
  have e : 2^(2*S+2) = 4*4^S := by rw [pow_add, pow_mul]; ring
  have := Nat.log_lt_of_lt_pow (by omega) (show 4^S+1 < 2^(2*S+2) by omega)
  omega

theorem h2q3k2l_lin (S : ℕ) : 600+3*(17*(2*S+2)+30) ≤ 1500*(S+1) := by omega

theorem h2q3k2l_time_le (S count : ℕ) :
    h2q3k2lT S count ≤ 6000*((count+1)*(S+1)^4) := by
  have hlog := h2q3k2l_log_le S
  unfold h2q3k2lT selectorHighZetaLinkScheduleTime selectorHighZetaRankedSweepTime
    selectorHighZetaRankedLinksTime selectorHighZetaDecodeKeyTime selectorHighOwnerCatalogDecodeTime
    selectorHighOwnerCatalogDigitBudget exactQuotientTime
  generalize hL : Nat.log 2 (4^S+1) = L at hlog ⊢
  have hbud : 2*(43*(L+1)+34+(29*(2*S+2)+8)+35)+35 ≤ 288*S+477 := by omega
  have hdec : 2*(S*(2*(43*(L+1)+34+(29*(2*S+2)+8)+35)+35+30)+20)+60*S+75 ≤ 1800*(S+1)^2 := by
    have h1 : S*(2*(43*(L+1)+34+(29*(2*S+2)+8)+35)+35+30) ≤ S*(288*S+507) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith [h1, Nat.zero_le S]
  have h4 := h2q3k2l_lin S
  have hm1 : 1 ≤ S+1 := Nat.le_add_left 1 S
  have hN1 : 1 ≤ count+1 := Nat.le_add_left 1 count
  set m := S+1 with hm
  set N := count+1 with hN
  generalize hD : 2*(S*(2*(43*(L+1)+34+(29*(2*S+2)+8)+35)+35+30)+20)+60*S+75 = D at hdec ⊢
  have hm2 : m ≤ m^2 := by nlinarith
  have hrow : 70*(S+2)+D+660*S+1670 ≤ 4300*m^2 := by nlinarith
  generalize hR : 70*(S+2)+D+660*S+1670 = R at hrow ⊢
  have hsw : count*(R+52)+20 ≤ 4400*(N*m^2) := by
    have h1 : count*(R+52) ≤ count*(4352*m^2) := Nat.mul_le_mul_left _ (by nlinarith)
    nlinarith [Nat.zero_le count, Nat.zero_le (N*m^2), Nat.mul_le_mul hN1 hm1]
  generalize hSw : count*(R+52)+20 = W at hsw ⊢
  have hsch : S*(W+65)+20 ≤ 4500*(N*m^3) := by
    have h1 : S*(W+65) ≤ m*(4400*(N*m^2)+65) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : 1 ≤ N*m^2 := by nlinarith
    nlinarith [Nat.zero_le (N*m^2)]
  have h3 : m^3 ≤ m^4 := Nat.pow_le_pow_right hm1 (by omega)
  have h5 : N*m^3 ≤ N*m^4 := Nat.mul_le_mul_left _ h3
  have h6 : m ≤ m^4 := Nat.le_self_pow (by omega) m
  have h7 : 1500*m ≤ 1500*(N*m^4) := by nlinarith [Nat.mul_le_mul hN1 h6]
  nlinarith

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL2Main` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F2 `links`: `h2Q3K2_body`

Status: the body is proved (`h2Q3K2_body_done`), through the pieces
`L2Pow` (the powers tables as `IMeets`), `L2Set` (the 21 register sets), `L2Pows` (the three
calls), `L2Core` (the legacy link generator at the body's layout), `L2Run` (the whole body as an
initialized run), `L2Time` (the clock bound `6000`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3k2l_vget {m : ℕ} (v : Vector ℕ (m+1)) (code : Fin (m+1)) :
    (v.get code : ℕ) = v.toList.getD code.val 0 := by
  have h : code.val < v.toList.length := by simp; have := code.2; omega
  rw [List.getD_eq_getElem _ _ h]
  simp [Vector.get]

open Classical in
theorem h2Q3K2_body_done : type_of% @h2Q3K2_body := by
  intro Q ps
  refine ⟨6000, ?_⟩
  intro A P hT hL lim d x _ hp hn source plan b hb mem live o lk dst zc w hRec hStd hd h1 h2 h3 h4 h5 hW
  obtain ⟨hSeg, hDense, hfrw, hr9, hWords, hRep, hSt⟩ := id hRec
  obtain ⟨wSeg, wDense, wf1, wf2, wRed, wNat, wF, wC, wV, wP⟩ := id hWords
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, dSeg, dDense, dfr, -⟩ := id wNat
  obtain ⟨oa1, oa2, oa3, ob1, ob2, ob3, oc1, oc2, oc3⟩ := hSt
  have hmono := h2q3k2_mono hRec
  obtain ⟨hs1, hpn, hsp⟩ := h2q3kw_of_rec hRec
  have hS := h2Q3KT_count_done o.D o.e hmono
  have hWZ : ((2^(7*h2QSites x hp+5) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast h2q3kw_pow_le_W x hp hs1 hsp) hW
  have h256 : (256 : ℤ) ≤ lim.word := by
    refine le_trans ?_ hW
    have e := h2q3kw_W_eq x.n
    unfold h2Q3KW
    rw [e]
    have : 2^4096 ≤ 2^4096*(x.n+1)^4096 :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    have h8 : 256 ≤ 2^4096 := by
      have : 2^8 ≤ 2^4096 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      simpa using this
    exact_mod_cast h8.trans this
  have hCW : h2Q3KColWs o.D = 64*(o.D.count+1)*(h2QSites x hp+8)^2+4096*(h2QSites x hp+8)^2 := rfl
  have hCWbig : 11*h2QSites x hp+15 ≤ h2Q3KColWs o.D := by
    rw [hCW]; nlinarith [Nat.zero_le (64*(o.D.count+1)*(h2QSites x hp+8)^2),
      Nat.zero_le (h2QSites x hp)]
  have hsw := hStd.space_le
  have m1 : mem (o.r₀+1) = (o.rw : ℤ) := by simpa using hSeg 1 (by simp)
  have m4 : mem (o.r₀+6) = (o.D.count : ℤ) := by simpa using hSeg 6 (by simp)
  have m5 : mem (o.r₀+4) = (o.offT : ℤ) := by simpa using hSeg 4 (by simp)
  have m2 : mem (o.rw+2) = (o.dsc : ℤ) := by simpa using wSeg 2 (by simp)
  have m3 : mem o.dsc = ((h2QSites x hp) : ℤ) := by simpa using dSeg 0 (by simp)
  have l1 : ((o.r₀+1 : ℕ) : ℤ) ∈ live := by
    have := hDense 1 (by norm_num) (by norm_num); simpa using this
  have l4 : ((o.r₀+6 : ℕ) : ℤ) ∈ live := by
    have := hDense 6 (by norm_num) (by norm_num); simpa using this
  have l5 : ((o.r₀+4 : ℕ) : ℤ) ∈ live := by
    have := hDense 4 (by norm_num) (by norm_num); simpa using this
  have l2 : ((o.rw+2 : ℕ) : ℤ) ∈ live := by
    have := wDense 2 (by norm_num) (by norm_num); simpa using this
  have l3 : (o.dsc : ℤ) ∈ live := by
    have := dDense 0 (by norm_num) (by norm_num); simpa using this
  have e5 : (∑ code, alignedMaskBlockSize (h2Q3KTSites o.D o.e) o.D.cap code) = o.D.count := hS
  have hOff : ∀ code : Fin (2^Fintype.card (Fin (h2QSites x hp))+1),
      mem (o.offT+code.val) = ((alignedBlockOffsets
        (alignedMaskBlockSize (h2Q3KTSites o.D o.e) o.D.cap)).get code : ℤ) := by
    intro code
    have hc := code.2
    simp only [Fintype.card_fin] at hc
    have hm := ob3 code.val hc
    rw [h2Q3KT_offsets_done o.D o.e hmono code.val] at hm
    rw [hm, h2q3k2l_vget]
  have hlk' : lk+5*(∑ code, alignedMaskBlockSize (h2Q3KTSites o.D o.e) o.D.cap code)*
      h2QSites x hp ≤ w := by rw [e5]; exact h2
  have hdst' : dst+(∑ code, alignedMaskBlockSize (h2Q3KTSites o.D o.e) o.D.cap code)*
      (h2QSites x hp+1) ≤ w := by rw [e5]; exact h4
  have hT' : h2q3k2lT (h2QSites x hp) (∑ code, alignedMaskBlockSize (h2Q3KTSites o.D o.e) o.D.cap code)
      ≤ 6000*((o.D.count+1)*(h2QSites x hp+1)^4) := by
    exact (congrArg (h2q3k2lT (h2QSites x hp)) e5).le.trans (h2q3k2l_time_le _ _)
  have hRun := h2q3k2l_run (lim := h2Q3KLim lim (w+h2Q3KColWs o.D)) (P := P) (d := d)
    (S := h2QSites x hp) (lk := lk) (dst := dst) (zc := zc) (w := w) (offT := o.offT)
    (r0 := o.r₀) (rw := o.rw) (dsc := o.dsc) (μ := mem) (r := live)
    (h2Q3KTSites o.D o.e) o.D.cap A hL hd (le_trans (by exact_mod_cast h3) hsw) h256 hWZ
    (by show w+11*h2QSites x hp+15 ≤ w+h2Q3KColWs o.D; omega)
    (by show zc < w+h2Q3KColWs o.D; omega)
    m1 m2 m3 (by rw [e5]; exact m4) m5 l1 l2 l3 l4 l5
    (by show o.r₀+6 < w+h2Q3KColWs o.D; omega) (by show o.rw+2 < w+h2Q3KColWs o.D; omega)
    (by show o.dsc < w+h2Q3KColWs o.D; omega) hOff ob2 hlk' (by omega) hdst' hT'
  refine IMeets.of_body hT (hRun.mono le_rfl ?_)
  rintro σ' r' ⟨hk, hsub, hsp, hv⟩
  simp only [e5] at hk hsp
  exact ⟨hk, hsub, hsp, hv⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2Q3K2_body_done

end

/-! ### merged from `FrontierH2_Q3_OwnersLib` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `owners`: shared leaf procedures of the owners kits

The four owners kits (`incid`, `groups`, `keys`, `select`) each link their own library. Leaf
procedures that several kits use, and that call nothing, are stated once here as
`H2Q3NLeaf` (a relocatable library with one entry, no address record). A kit installs a leaf in
its library like any other part (`H2Q3NLeaf.toPart` in the kit files).

| leaf | procedure | size | used by |
|---|---|---|---|
| `h2q3nlib_sort` | `sort(m, w, a, ws)`: lexicographic merge sort of `m` records of width `w` | M | groups, select |

The stubs are in `FrontierH2_Q3_OwnersLibParts`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- A relocatable leaf procedure: a library of fixed length with one entry, meeting `Give` at its
entry address wherever it is installed. -/
structure H2Q3NLeaf (Give : ℕ → Program → Prop) where
  lib : Program
  ent : ℕ
  spec : ∀ (P : Program) (base : ℕ), Installed P base lib → Give (base+ent) P

/-- The lexicographically sorted list of records (`List ℤ` carries the lexicographic linear
order). Equal records are identical, so every sorted permutation is this list. -/
def h2Q3NSorted (rows : List (List ℤ)) : List (List ℤ) :=
  rows.insertionSort fun a b => a ≤ b

/-- (leaf, M) `sort(m, w, a, ws)`: the `m` records of width `w ≥ 1` at `a` (record `i` at
`a+i·w`) are replaced by `h2Q3NSorted` of them. Bottom-up merge sort with the scratch
`[ws, ws+m·w)` (runs of width `2^k` by doubling, no division), comparisons word by word.
Writes only `[a, a+m·w)` and the scratch. Time `c·(m+1)·(log₂ m+1)·(w+1)`. -/
def H2Q3NSortSpec (c : ℕ) (p : ℕ) (P : Program) : Prop :=
  ∀ (lim : Limits) (d m w a ws : ℕ) (rows : List (List ℤ)) (μ : ℕ → ℤ) (r : Set ℤ),
    Std lim → d+2 ≤ lim.depth → 0 < w → rows.length = m → (∀ row ∈ rows, row.length = w) →
    Seg μ a rows.flatten → oracleLightDenseSpan r a (m*w) → a+m*w ≤ ws →
    ws+m*w ≤ lim.space → ((m*w : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P p d [(m : ℤ),(w : ℤ),(a : ℤ),(ws : ℤ)] μ r (c*((m+1)*(Nat.log 2 m+1)*(w+1)))
      (fun _ μ' r' => SameOn (fun y => (y < a ∨ a+m*w ≤ y) ∧ (y < ws ∨ ws+m*w ≤ y)) μ μ' ∧
        r ⊆ r' ∧ oracleLightDenseSpan r' a (m*w) ∧ Seg μ' a (h2Q3NSorted rows).flatten)

/-! ## Leaves on the samples record -/

/-- The read-only inputs of the owners procedures: the samples record of `o` at `o.r₀` (all
below `o.fr₀`). Procedures write only at or above `o.fr₀`, so the environment persists. -/
def H2Q3NEnv (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) : Prop :=
  ∃ (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length),
    o.Rec Q Nb M ε ps lim hn source plan b hb mem live

/-- The unit query data at `qa`: the letter codes of `q` (`n` cells), then the shell index of
every site (`n` cells; a site in no shell holds a value that is no shell index). -/
def H2Q3NQAt (U : UnitSpec) (q : Word U.n) (mem : ℕ → ℤ) (live : Set ℤ) (qa top : ℕ) : Prop :=
  H2Q3SIn live 0 top qa (2*U.n) ∧
  (∀ j : Fin U.n, mem (qa+j.val) = (h2QLetter (q j) : ℤ)) ∧
  ∀ (j : Fin U.n) (d : Fin (U.L+1)), j ∈ U.shell q d ↔ mem (qa+U.n+j.val) = (d.val : ℤ)

/-- (leaf, S) `oglob(r₀, g)`: the samples globals at `g` (`10+T·F` cells: the header and the
unit sizes `n` from the partition rows; the other tables are those of the samples record). As
marg's M1 `glob`. -/
def H2Q3NOglobL (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (c : ℕ) (pr : ℕ) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) (g : ℕ), H2Q3NEnv C Q Nb M ε ps lim o mem live → Std lim →
    d+2 ≤ lim.depth → o.fr₀ ≤ g → g+(10+o.T*o.F) ≤ lim.space →
    IMeets lim P pr d [(o.r₀ : ℤ),(g : ℤ)] mem live (c*(o.T*(h2QSites x hp+o.F+1)+1))
      (fun _ μ' r' => SameOutside mem μ' g (10+o.T*o.F) ∧ live ⊆ r' ∧
        H2Q3SGlobAt C o.G o.sel o.NC μ' r' g (g+(10+o.T*o.F)))

/-- (leaf, S) `cdig(g, τ, code, dg)` (the same body as the select part S2:
`H2Q3NCdigSpec C c A P` is `H2Q3NCdigL C c A.cdig P` by definition): the digits `h2Q3ClsOf code f d` at `dg+f·(L+1)+d` (the
input of the samples `ctx`), from `F, L, nmax` of the globals. Highest digit first, against the
powers `(nmax+1)^i` (built by multiplication), each digit by at most `nmax` subtractions: no
division. Writes only `[dg, dg+F·(L+1))`. -/
def H2Q3NCdigL (C : MixCert) (c : ℕ) (pr : ℕ) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (hc : D.AnchorsCapped) {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G) (NC : ℕ)
    (μ : ℕ → ℤ) (r : Set ℤ) (g top : ℕ) (τ : Fin T) (code dg : ℕ),
    H2Q3SGlobAt C G sel NC μ r g top → code < NC → top ≤ dg →
    dg+F*((G.fam τ).L+1) ≤ lim.space → Std lim → d+2 ≤ lim.depth →
    ((NC*((G.fam τ).nmax+1) : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P pr d [(g : ℤ),(τ.val : ℤ),(code : ℤ),(dg : ℤ)] μ r
      (c*((F*((G.fam τ).L+1)+1)*((G.fam τ).nmax+2)))
      (fun _ μ' r' => SameOutside μ μ' dg (F*((G.fam τ).L+1)) ∧ r ⊆ r' ∧
        H2Q3SIn r' 0 (dg+F*((G.fam τ).L+1)) dg (F*((G.fam τ).L+1)) ∧
        ∀ (f : Fin F) (e : Fin ((G.fam τ).L+1)),
          μ' (dg+f.val*((G.fam τ).L+1)+e.val) = ((h2Q3ClsOf (G.fam τ) code f e : ℕ) : ℤ))

/-- (leaf, S) `qunit(r₀, z, f, qa)` (the select part S3 on the samples record): the unit query data `H2Q3NQAt` of unit `f` of the picked
partition `tau z` at `qa` (`2·sites` cells reserved). The unit sites from the partition row
(`partTab`, `H2MGeomAt`) in increasing order, the letters from `qwTab` (`H2ADictNat`), the shell
indices copied from `sh` (`H2Q3OShellAt`). -/
def H2Q3NQunitL (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (c : ℕ) (pr : ℕ) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) (z : Fin (h2QReqs x hp)) (f : Fin o.F) (qa : ℕ),
    H2Q3NEnv C Q Nb M ε ps lim o mem live → Std lim → d+2 ≤ lim.depth → o.fr₀ ≤ qa →
    qa+2*h2QSites x hp ≤ lim.space →
    IMeets lim P pr d [(o.r₀ : ℤ),(z.val : ℤ),(f.val : ℤ),(qa : ℤ)] mem live
      (c*((h2QSites x hp+1)*(o.nmax+2)))
      (fun _ μ' r' => SameOutside mem μ' qa (2*h2QSites x hp) ∧ live ⊆ r' ∧
        H2Q3NQAt ((o.G.fam (o.tau z)).U f) (o.G.qword (o.tau z) (o.D.query z) f) μ' r'
          qa (qa+2*h2QSites x hp))

/-- The product rows of `prod`: the header followed by one item per unit, over all choices
(the last unit varies fastest). -/
def h2Q3NProd (hdr : List ℤ) : List (List (List ℤ)) → List (List ℤ)
  | [] => [hdr]
  | l :: ls => l.flatMap fun it => (h2Q3NProd [] ls).map fun rest => hdr ++ it ++ rest

/-- (leaf, M) `prod(F, tab, hdr, hl, iw, out)`: the product writer. Unit `f` has `cnt_f` items of
width `iw` at `ptr_f` (`[ptr_f, cnt_f]` at `tab+2f`); the header has `hl` words at `hdr`. Writes
`h2Q3NProd hdr items` (rows of width `hl+F·iw`) at `out` and returns the row count `Π cnt_f`
(an odometer over the units, no division). Writes only `[out, out+rows·(hl+F·iw))`. -/
def H2Q3NProdL (c : ℕ) (pr : ℕ) (P : Program) : Prop :=
  ∀ (lim : Limits) (d F tab hdr hl iw out : ℕ) (hw : List ℤ) (items : Fin F → List (List ℤ))
    (ptr : Fin F → ℕ) (μ : ℕ → ℤ) (r : Set ℤ),
    Std lim → d+2 ≤ lim.depth → hw.length = hl → (∀ f, ∀ it ∈ items f, it.length = iw) →
    (∀ f : Fin F, Seg μ (tab+2*f.val) [(ptr f : ℤ),((items f).length : ℤ)] ∧
      Seg μ (ptr f) (items f).flatten ∧ oracleLightDenseSpan r (ptr f) ((items f).length*iw) ∧
      ptr f+(items f).length*iw ≤ out) →
    oracleLightDenseSpan r tab (2*F) → tab+2*F ≤ out → Seg μ hdr hw →
    oracleLightDenseSpan r hdr hl → hdr+hl ≤ out →
    out+(∏ f, (items f).length)*(hl+F*iw) ≤ lim.space →
    (((∏ f, (items f).length)*(hl+F*iw+1)+F : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P pr d [(F : ℤ),(tab : ℤ),(hdr : ℤ),(hl : ℤ),(iw : ℤ),(out : ℤ)] μ r
      (c*((∏ f, (items f).length)*(hl+F*iw+1)+F+1))
      (fun ret μ' r' => ret = ((∏ f, (items f).length : ℕ) : ℤ) ∧
        SameOutside μ μ' out ((∏ f, (items f).length)*(hl+F*iw)) ∧ r ⊆ r' ∧
        oracleLightDenseSpan r' out ((∏ f, (items f).length)*(hl+F*iw)) ∧
        Seg μ' out (h2Q3NProd hw (List.ofFn items)).flatten)

/-! ### Sanity checks -/

example : h2Q3NSorted [[2,1],[1,5],[1,3]] = [[1,3],[1,5],[2,1]] := by decide
example : h2Q3NSorted [[0,7,1],[0,7,0],[0,7,1]] = [[0,7,0],[0,7,1],[0,7,1]] := by decide

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpFmt` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `owners` / `groups`: formats and procedure specifications

The groups stage (`H2Q3NInc → H2Q3NGrp`) numbers the distinct route descriptors in increasing
(lexicographic, class-first) order and writes per request its increasing list of record numbers.

| part | procedure | calls | size |
|---|---|---|---|
| leaf | `sort` (`H2Q3NSortSpec`) | – | (lib, M) |
| G1 | `gcopy(r₂, a)`: the items `e ++ [z]` of all requests at `a`, returns their number `m` | – | S |
| G2 | `gnum(a, m, w, gdT, pr)`: number the distinct `w`-prefixes of the sorted items (`gdT`) and write the pairs `[z, s]` (`pr`) | – | M |
| G3 | `rlist(pr, m, n, rOff, lp)`: from the sorted pairs, per request `[ptr, cnt]` at `rOff+2z` and its record numbers | – | S |
| G4 | `driver` | `sort, gcopy, gnum, rlist` | M |

**Driver** (incid record `[fr, r₀, incOff]` at `r₂`, frontier `fr₂`). From `fr₂`: `rOff` (`2·reqs`), the items `a` (`m·(4+2F)`), the sort
scratch, `gdT` (`≤ m·(3+2F)`), the pairs `pr` (`2m`) and their scratch, the lists `lp` (`m`).
`gcopy`; `sort(m, 4+2F, a, ·)`; `gnum(a, m, 3+2F, gdT, pr)`; `sort(m, 2, pr, ·)`;
`rlist(pr, m, reqs, rOff, lp)`; last the record `[fr', r₀, ng, gdT, rOff]` (5 cells,
above every table). Correctness: the items of `z` are its route
descriptors (`H2Q3NInc`, duplicate-free), so the pairs of `z` have distinct record numbers and,
sorted, give `rl z` increasing; every record comes from an item. Time
`c·(h2Q3NGrpWork+1)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- The objects of `H2Q3NInc` with the record position `r₂` and its frontier `fr₂`. -/
structure H2Q3NIObj (C : MixCert) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : Type 1 where
  o : H2Q3NObj C x hp
  incOff : ℕ
  iPtr : Fin (h2QReqs x hp) → ℕ
  ie : Fin (h2QReqs x hp) → List (List ℤ)
  r₂ : ℕ
  fr₂ : ℕ

namespace H2Q3NIObj

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (k : H2Q3NIObj C x hp)

/-- The `H2Q3NInc` record of the objects at `r₂`. -/
def Rec (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) (lim : Limits)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ) : Prop :=
  k.o.Rec Q Nb M ε ps lim hn source plan b hb mem live ∧ k.o.fr₀ ≤ k.r₂ ∧
    Seg mem k.r₂ [(k.fr₂ : ℤ),(k.o.r₀ : ℤ),(k.incOff : ℤ)] ∧ oracleLightDenseSpan live k.r₂ 3 ∧
    k.r₂+3 ≤ k.fr₂ ∧ H2Q3SIn live 0 k.r₂ k.incOff (2*h2QReqs x hp) ∧
    (∀ z, Seg mem (k.incOff+2*z.val) [(k.iPtr z : ℤ),((k.ie z).length : ℤ)] ∧
      Seg mem (k.iPtr z) (k.ie z).flatten ∧
      H2Q3SIn live 0 k.r₂ (k.iPtr z) ((k.ie z).length*(3+2*k.o.F)) ∧
      (∀ e ∈ k.ie z, e.length = 3+2*k.o.F) ∧ (k.ie z).Nodup ∧ ∀ e, e ∈ k.ie z ↔ h2Q3NRte k.o z e) ∧
    (∑ z, (k.ie z).length) ≤ polyBound 64 32 [x.n]

/-- The items: every route descriptor of every request, followed by the request. -/
def items : List (List ℤ) :=
  (List.finRange (h2QReqs x hp)).flatMap fun z => (k.ie z).map fun e => e ++ [(z.val : ℤ)]

/-- The number of items. -/
def m : ℕ := ∑ z, (k.ie z).length

end H2Q3NIObj

/-- (proved) `H2Q3NInc` is `Rec` for some objects. -/
theorem h2q3ngrp_inc_iff {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} :
    H2Q3NInc C Q Nb M ε ps lim x hp hn source plan b hb mem live r fr ↔
      ∃ k : H2Q3NIObj C x hp, k.r₂ = r ∧ k.fr₂ = fr ∧
        k.Rec Q Nb M ε ps lim hn source plan b hb mem live := by
  constructor
  · rintro ⟨o,incOff,iPtr,ie,h⟩
    exact ⟨⟨o,incOff,iPtr,ie,r,fr⟩,rfl,rfl,h⟩
  · rintro ⟨k,rfl,rfl,h⟩
    exact ⟨k.o,k.incOff,k.iPtr,k.ie,h⟩

/-- The read-only inputs of every groups procedure. -/
def H2Q3NIEnv (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (k : H2Q3NIObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) : Prop :=
  ∃ (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length),
    k.Rec Q Nb M ε ps lim hn source plan b hb mem live

/-! ## Pure layer -/

/-- The distinct `w`-prefixes of some rows, in increasing order. -/
def h2Q3NDist (w : ℕ) (rows : List (List ℤ)) : List (List ℤ) :=
  h2Q3NSorted ((rows.map fun row => row.take w).dedup)

/-- The pair `[last word, number of the prefix]` of a row. -/
def h2Q3NPair (w : ℕ) (rows : List (List ℤ)) (row : List ℤ) : List ℤ :=
  [row.getD w 0, ((h2Q3NDist w rows).idxOf (row.take w) : ℤ)]

/-- The record numbers of request `z` from the pairs: the second words of the pairs with first
word `z`, in order. -/
def h2Q3NRl (pairs : List (List ℤ)) (z : ℕ) : List ℤ :=
  (pairs.filter fun pr => pr.getD 0 0 = (z : ℤ)).map fun pr => pr.getD 1 0

/-! ## Sizes and work -/

/-- The groups work: two sorts, the copies, the lists. -/
def h2Q3NGrpWork {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (k : H2Q3NIObj C x hp) : ℕ :=
  (k.m+1)*(Nat.log 2 k.m+1)*(2*k.o.F+5)+h2QReqs x hp+1

/-- The groups cells: per item `4+2F` (items) `+ 4+2F` (sort scratch) `+ 3+2F` (`gdT`)
`+ 2+2` (pairs and their scratch) `+ 1` (lists); `2·reqs` (`rOff`), the record. -/
def h2Q3NGrpCells {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (k : H2Q3NIObj C x hp) : ℕ :=
  5+2*h2QReqs x hp+(k.m+1)*(6*k.o.F+16)+16

/-! ## Linking -/

/-- Entry addresses of the groups procedures. -/
structure H2Q3NGAddr where
  sort : ℕ
  gcopy : ℕ
  gnum : ℕ
  rlist : ℕ
  driver : ℕ

/-- A relocatable part of the groups library. -/
structure H2Q3NGPart (m : ℕ) (own : H2Q3NGAddr → Fin m → ℕ)
    (Need Give : H2Q3NGAddr → Program → Prop) where
  lib : H2Q3NGAddr → Program
  len : ℕ
  hlen : ∀ A, (lib A).length = len
  ent : Fin m → ℕ
  spec : ∀ (A : H2Q3NGAddr) (P : Program) (base : ℕ), (∀ i, own A i = base+ent i) →
    Installed P base (lib A) → Need A P → Give A P

/-- (proved) A shared leaf as a groups part. -/
def H2Q3NLeaf.toNG {Give : ℕ → Program → Prop} (X : H2Q3NLeaf Give) (sel : H2Q3NGAddr → ℕ) :
    H2Q3NGPart 1 (fun A _ => sel A) (fun _ _ => True) (fun A P => Give (sel A) P) where
  lib _ := X.lib
  len := X.lib.length
  hlen _ := rfl
  ent _ := X.ent
  spec A P base h hI _ := by
    have := h 0
    rw [this]
    exact X.spec P base hI

/-! ## Specifications -/

/-- (G1) `gcopy(r₂, a)`: the items at `a` (`m·(4+2F)` cells), returns `m`. -/
def H2Q3NGcopySpec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (c : ℕ) (A : H2Q3NGAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (k : H2Q3NIObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) (a : ℕ), H2Q3NIEnv C Q Nb M ε ps lim k mem live → Std lim →
    d+2 ≤ lim.depth → k.fr₂ ≤ a → a+(k.m+1)*(4+2*k.o.F) ≤ lim.space →
    IMeets lim P A.gcopy d [(k.r₂ : ℤ),(a : ℤ)] mem live (c*((k.m+1)*(2*k.o.F+5)+h2QReqs x hp))
      (fun ret μ' r' => ret = (k.m : ℤ) ∧ SameOutside mem μ' a (k.m*(4+2*k.o.F)) ∧ live ⊆ r' ∧
        oracleLightDenseSpan r' a (k.m*(4+2*k.o.F)) ∧ Seg μ' a k.items.flatten)

/-- (G2) `gnum(a, m, w, gdT, pr)`: the `m` rows at `a` (width `w+1`, sorted) are
`h2Q3NSorted rows`. Writes `h2Q3NDist w rows` at `gdT` (returns its length) and the pairs
`h2Q3NPair` of the sorted rows at `pr`. One pass with a comparison to the previous prefix. -/
def H2Q3NGnumSpec (c : ℕ) (A : H2Q3NGAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d m w a gdT pr : ℕ) (rows : List (List ℤ)) (μ : ℕ → ℤ) (r : Set ℤ),
    Std lim → d+2 ≤ lim.depth → rows.length = m → (∀ row ∈ rows, row.length = w+1) →
    Seg μ a (h2Q3NSorted rows).flatten → oracleLightDenseSpan r a (m*(w+1)) →
    a+m*(w+1) ≤ gdT → gdT+m*w ≤ pr → pr+2*m ≤ lim.space → (((m+w+1 : ℕ) : ℤ) ≤ lim.word) →
    IMeets lim P A.gnum d [(a : ℤ),(m : ℤ),(w : ℤ),(gdT : ℤ),(pr : ℤ)] μ r (c*((m+1)*(w+1)))
      (fun ret μ' r' => ret = ((h2Q3NDist w rows).length : ℤ) ∧
        SameOn (fun y => (y < gdT ∨ gdT+m*w ≤ y) ∧ (y < pr ∨ pr+2*m ≤ y)) μ μ' ∧ r ⊆ r' ∧
        oracleLightDenseSpan r' gdT ((h2Q3NDist w rows).length*w) ∧
        Seg μ' gdT (h2Q3NDist w rows).flatten ∧ oracleLightDenseSpan r' pr (2*m) ∧
        Seg μ' pr ((h2Q3NSorted rows).map (h2Q3NPair w rows)).flatten)

/-- (G3) `rlist(pr, m, n, rOff, lp)`: the `m` pairs at `pr` (sorted, `h2Q3NSorted pairs`, first
words in `[0, n)`). For every `z < n`: `[lp+(#pairs with first word < z), |h2Q3NRl pairs z|]` at
`rOff+2z`; the second words of the sorted pairs at `lp` (`m` cells). -/
def H2Q3NRlistSpec (c : ℕ) (A : H2Q3NGAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d m n pr rOff lp : ℕ) (pairs : List (List ℤ)) (μ : ℕ → ℤ) (r : Set ℤ),
    Std lim → d+2 ≤ lim.depth → pairs.length = m →
    (∀ p ∈ pairs, p.length = 2 ∧ 0 ≤ p.getD 0 0 ∧ p.getD 0 0 < n) →
    Seg μ pr (h2Q3NSorted pairs).flatten → oracleLightDenseSpan r pr (2*m) →
    pr+2*m ≤ rOff → rOff+2*n ≤ lp → lp+m ≤ lim.space → (((m+n : ℕ) : ℤ) ≤ lim.word) →
    IMeets lim P A.rlist d [(pr : ℤ),(m : ℤ),(n : ℤ),(rOff : ℤ),(lp : ℤ)] μ r (c*(m+n+1))
      (fun _ μ' r' => SameOn (fun y => (y < rOff ∨ rOff+2*n ≤ y) ∧ (y < lp ∨ lp+m ≤ y)) μ μ' ∧
        r ⊆ r' ∧ oracleLightDenseSpan r' rOff (2*n) ∧ oracleLightDenseSpan r' lp m ∧
        Seg μ' lp ((h2Q3NSorted pairs).map fun p => p.getD 1 0) ∧
        ∀ z < n, Seg μ' (rOff+2*z)
          [((lp+(pairs.filter fun p => p.getD 0 0 < (z : ℤ)).length : ℕ) : ℤ),
            ((h2Q3NRl (h2Q3NSorted pairs) z).length : ℤ)])

/-- (G4) **The stage body** at `driver` (algorithm in the module doc). Cells below `fr₂` are
unchanged. Time `c·(h2Q3NGrpWork+1)`. -/
def H2Q3NGDriverSpec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (c : ℕ) (A : H2Q3NGAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (k : H2Q3NIObj C x hp),
    k.Rec Q Nb M ε ps lim hn source plan b hb mem live → Std lim → d+4 ≤ lim.depth →
    k.fr₂+h2Q3NGrpCells k ≤ lim.space →
    ∃ body, P[A.driver]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' : ℕ),
        t ≤ c*(h2Q3NGrpWork k+1) ∧
        OracleNativeInitializedExec lim P d body ⟨frame [(b : ℤ),(k.r₂ : ℤ),(k.fr₂ : ℤ)],mem⟩ out t
          live live' ∧
        out.loc 0 = (r' : ℤ) ∧ k.fr₂ ≤ r' ∧ r'+5 ≤ k.fr₂+h2Q3NGrpCells k ∧
        out.mem r' = ((r'+5 : ℕ) : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < k.fr₂, out.mem z = mem z) ∧
        H2Q3NGrp C Q Nb M ε ps lim x hp hn source plan b hb out.mem live' r' (r'+5)

/-! ### Sanity checks -/

example : h2Q3NDist 1 [[3,0],[1,1],[3,2]] = [[1],[3]] := by decide
example : h2Q3NRl [[0,1],[0,4],[2,0]] 0 = [1,4] := by decide

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersGrpKBase` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`: shared step rules of the parts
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

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `x := e ; s`, the value left symbolic. -/
theorem IEnds.ngkSet {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (hs : e.Safe lim σ) (hr : OracleNativeExpressionReads σ r e)
    (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s { σ with loc := Function.update σ.loc x (e.val σ) } r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.setThen _ hs rfl hr hT h

/-- `x := e` last. -/
theorem IEnds.ngkSetL {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr}
    {Q : State → Set ℤ → Prop} (hs : e.Safe lim σ) (hr : OracleNativeExpressionReads σ r e)
    (hT : e.cost+1 ≤ T)
    (h : Q { σ with loc := Function.update σ.loc x (e.val σ) } r) :
    IEnds lim P d (.set x e) σ r T Q :=
  IEnds.set hs hr hT h

/-- `mem[a] := e ; s`, the value left symbolic. -/
theorem IEnds.ngkStore {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (b : ℕ) (hav : a.val σ = b) (ha : a.Safe lim σ)
    (he : e.Safe lim σ) (hb : b < lim.space)
    (hra : OracleNativeExpressionReads σ r a) (hre : OracleNativeExpressionReads σ r e)
    (hT : a.cost+e.cost+1 ≤ T)
    (h : IEnds lim P d s { σ with mem := Function.update σ.mem b (e.val σ) } (insert (b : ℤ) r)
      (T-(a.cost+e.cost+1)) Q) :
    IEnds lim P d (.store a e ;; s) σ r T Q :=
  IEnds.storeThen b _ ha hav he rfl hb hra hre hT h

theorem IEnds.ngkStoreL {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr}
    {Q : State → Set ℤ → Prop} (b : ℕ) (hav : a.val σ = b) (ha : a.Safe lim σ)
    (he : e.Safe lim σ) (hb : b < lim.space)
    (hra : OracleNativeExpressionReads σ r a) (hre : OracleNativeExpressionReads σ r e)
    (hT : a.cost+e.cost+1 ≤ T)
    (h : Q { σ with mem := Function.update σ.mem b (e.val σ) } (insert (b : ℤ) r)) :
    IEnds lim P d (.store a e) σ r T Q := by
  refine IEnds.store ha he ?_ hra hre hT ?_
  · rw [hav]; exact ⟨Int.natCast_nonneg b, by exact_mod_cast hb⟩
  · rw [hav, Int.toNat_natCast]; exact h

theorem IEnds.ngkSetV {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (z : ℤ) (hv : e.val σ = z) (hs : e.Safe lim σ)
    (hr : OracleNativeExpressionReads σ r e) (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s { σ with loc := Function.update σ.loc x z } r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.setThen z hs hv hr hT h

theorem IEnds.ngkSetLV {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr}
    {Q : State → Set ℤ → Prop} (z : ℤ) (hv : e.val σ = z) (hs : e.Safe lim σ)
    (hr : OracleNativeExpressionReads σ r e) (hT : e.cost+1 ≤ T)
    (h : Q { σ with loc := Function.update σ.loc x z } r) :
    IEnds lim P d (.set x e) σ r T Q := by
  refine IEnds.set hs hr hT ?_
  rw [hv]; exact h

theorem IEnds.ngkStoreV {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (b : ℕ) (z : ℤ) (hav : a.val σ = b) (hev : e.val σ = z)
    (ha : a.Safe lim σ) (he : e.Safe lim σ) (hb : b < lim.space)
    (hra : OracleNativeExpressionReads σ r a) (hre : OracleNativeExpressionReads σ r e)
    (hT : a.cost+e.cost+1 ≤ T)
    (h : IEnds lim P d s { σ with mem := Function.update σ.mem b z } (insert (b : ℤ) r)
      (T-(a.cost+e.cost+1)) Q) :
    IEnds lim P d (.store a e ;; s) σ r T Q :=
  IEnds.storeThen b z ha hav he hev hb hra hre hT h

theorem IEnds.ngkStoreLV {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr}
    {Q : State → Set ℤ → Prop} (b : ℕ) (z : ℤ) (hav : a.val σ = b) (hev : e.val σ = z)
    (ha : a.Safe lim σ) (he : e.Safe lim σ) (hb : b < lim.space)
    (hra : OracleNativeExpressionReads σ r a) (hre : OracleNativeExpressionReads σ r e)
    (hT : a.cost+e.cost+1 ≤ T)
    (h : Q { σ with mem := Function.update σ.mem b z } (insert (b : ℤ) r)) :
    IEnds lim P d (.store a e) σ r T Q := by
  refine IEnds.ngkStoreL b hav ha he hb hra hre hT ?_
  rw [hev]; exact h

theorem ngk_ldval {σ : State} {x c A : ℕ} (hx : σ.loc x = A) :
    (M (v x +' k c)).val σ = σ.mem (A+c) := by
  simp only [Expr.val, Op.eval, hx]
  rw [← Nat.cast_add, Int.toNat_natCast]

theorem ngk_ldval0 {σ : State} {x A : ℕ} (hx : σ.loc x = A) :
    (M (v x)).val σ = σ.mem A := by
  simp only [Expr.val, hx]
  rw [Int.toNat_natCast]

end

/-- Side conditions of one step: values of registers are rewritten by the hypotheses. -/
macro "ngk_side" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp [Limits.Addr, abs_le, -abs_mul, Expr.Safe, Cond.Safe, Cond.Holds, Expr.val,
    Op.eval, OracleNativeExpressionReads, OracleNativeConditionReads, Function.update_apply,
    Expr.cost, Cond.cost, $ts,*] <;> first | omega | assumption_mod_cast))

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesP5Rules` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P5: forward rules (copies of the L2 pairs rules, namespaced)
-/

namespace APSPResearch
namespace Frontier
namespace H2q3s5

open Light

noncomputable section

set_option linter.unusedSectionVars false

section Then

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `x := e ; s` on an arbitrary state. -/
theorem IEnds.setThenP5 {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (z : ℤ) (hs : e.Safe lim σ) (hv : e.val σ = z)
    (hr : OracleNativeExpressionReads σ r e) (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s { σ with loc := Function.update σ.loc x z } r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.set (Q := fun σ' r' => σ' = { σ with loc := Function.update σ.loc x z } ∧
    r' = r) hs hr le_rfl ⟨by rw [hv], rfl⟩) (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT

/-- `mem[a] := e ; s` on an arbitrary state. -/
theorem IEnds.storeThenP5 {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {s : Stmt}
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
theorem IEnds.callThenP5 {σ : State} {r : Set ℤ} {T p x : ℕ} {args : List Expr}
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

end Then

/-- Safe, with value `z`, reading live cells. -/
def IPR (lim : Limits) (σ : State) (r : Set ℤ) (e : Expr) (z : ℤ) : Prop :=
  e.Safe lim σ ∧ e.val σ = z ∧ OracleNativeExpressionReads σ r e

/-- A test that is safe, holds iff `t`, and reads only live cells. -/
def ICR (lim : Limits) (σ : State) (r : Set ℤ) (c : Cond) (t : Prop) : Prop :=
  c.Safe lim σ ∧ (c.Holds σ ↔ t) ∧ OracleNativeConditionReads σ r c

section Rules

variable {lim : Limits} {σ : State} {r : Set ℤ}

theorem IPR.var {x : ℕ} {z : ℤ} (h : σ.loc x = z) : IPR lim σ r (v x) z :=
  ⟨trivial,h,trivial⟩

theorem IPR.const {n : ℕ} (h : (n : ℤ) ≤ lim.word) : IPR lim σ r (k n) n :=
  ⟨h,rfl,trivial⟩

theorem IPR.add {a b : Expr} {za zb : ℤ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb)
    (h : |za+zb| ≤ lim.word) : IPR lim σ r (a +' b) (za+zb) := by
  obtain ⟨a1,a2,a3⟩ := ha
  obtain ⟨b1,b2,b3⟩ := hb
  exact ⟨⟨a1,b1,by simp only [Op.eval,a2,b2]; exact h⟩,by simp only [Expr.val,Op.eval,a2,b2],⟨a3,b3⟩⟩

theorem IPR.sub {a b : Expr} {za zb : ℤ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb)
    (h : |za-zb| ≤ lim.word) : IPR lim σ r (a -' b) (za-zb) := by
  obtain ⟨a1,a2,a3⟩ := ha
  obtain ⟨b1,b2,b3⟩ := hb
  exact ⟨⟨a1,b1,by simp only [Op.eval,a2,b2]; exact h⟩,by simp only [Expr.val,Op.eval,a2,b2],⟨a3,b3⟩⟩

theorem IPR.mul {a b : Expr} {za zb : ℤ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb)
    (h : |za*zb| ≤ lim.word) : IPR lim σ r (a *' b) (za*zb) := by
  obtain ⟨a1,a2,a3⟩ := ha
  obtain ⟨b1,b2,b3⟩ := hb
  exact ⟨⟨a1,b1,by simp only [Op.eval,a2,b2]; exact h⟩,by simp only [Expr.val,Op.eval,a2,b2],⟨a3,b3⟩⟩

theorem IPR.load {a : Expr} {z : ℕ} {w : ℤ} (ha : IPR lim σ r a z) (hz : z < lim.space)
    (hm : σ.mem z = w) (hl : (z : ℤ) ∈ r) : IPR lim σ r (M a) w := by
  obtain ⟨a1,a2,a3⟩ := ha
  refine ⟨⟨a1,?_⟩,?_,⟨a3,?_⟩⟩
  · rw [a2]; exact ⟨by positivity,by exact_mod_cast hz⟩
  · simp only [Expr.val,a2,Int.toNat_natCast,hm]
  · rw [a2]; exact hl

theorem IPR.mono {e : Expr} {z : ℤ} {r' : Set ℤ} (h : IPR lim σ r e z) (hr : r ⊆ r') :
    IPR lim σ r' e z :=
  ⟨h.1,h.2.1,h.2.2.mono hr⟩

theorem IPR.eq {e : Expr} {z z' : ℤ} (h : IPR lim σ r e z) (he : z = z') : IPR lim σ r e z' :=
  he ▸ h

/-- Natural-number forms. -/
theorem IPR.addN {a b : Expr} {za zb : ℕ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb)
    (h : ((za+zb : ℕ) : ℤ) ≤ lim.word) : IPR lim σ r (a +' b) ((za+zb : ℕ) : ℤ) := by
  have := IPR.add ha hb (by rw [abs_of_nonneg (by positivity)]; push_cast at h; exact h)
  push_cast; exact this

theorem IPR.mulN {a b : Expr} {za zb : ℕ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb)
    (h : ((za*zb : ℕ) : ℤ) ≤ lim.word) : IPR lim σ r (a *' b) ((za*zb : ℕ) : ℤ) := by
  have := IPR.mul ha hb (by rw [abs_of_nonneg (by positivity)]; push_cast at h; exact h)
  push_cast; exact this

theorem IPR.subN {a b : Expr} {za zb : ℕ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb)
    (hle : zb ≤ za) (h : (za : ℤ) ≤ lim.word) : IPR lim σ r (a -' b) ((za-zb : ℕ) : ℤ) := by
  have := IPR.sub ha hb (by rw [abs_of_nonneg (by omega)]; omega)
  rw [Nat.cast_sub hle]; exact this

theorem ICR.lt {a b : Expr} {za zb : ℤ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb) :
    ICR lim σ r (a <' b) (za < zb) := by
  obtain ⟨a1,a2,a3⟩ := ha
  obtain ⟨b1,b2,b3⟩ := hb
  exact ⟨⟨a1,b1⟩,by simp only [Cond.Holds,a2,b2],⟨a3,b3⟩⟩

theorem ICR.eq {a b : Expr} {za zb : ℤ} (ha : IPR lim σ r a za) (hb : IPR lim σ r b zb) :
    ICR lim σ r (a =' b) (za = zb) := by
  obtain ⟨a1,a2,a3⟩ := ha
  obtain ⟨b1,b2,b3⟩ := hb
  exact ⟨⟨a1,b1⟩,by simp only [Cond.Holds,a2,b2],⟨a3,b3⟩⟩

theorem IPR.args {es : List Expr} {zs : List ℤ} (h : List.Forall₂ (IPR lim σ r) es zs) :
    (∀ e ∈ es, e.Safe lim σ) ∧ es.map (·.val σ) = zs ∧
      ∀ e ∈ es, OracleNativeExpressionReads σ r e := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    obtain ⟨a1,a2,a3⟩ := ih
    refine ⟨?_,?_,?_⟩
    · intro e he; simp only [List.mem_cons] at he; rcases he with rfl|he; exact h.1; exact a1 e he
    · simp only [List.map_cons,h.2.1,a2]
    · intro e he; simp only [List.mem_cons] at he; rcases he with rfl|he; exact h.2.2; exact a3 e he

end Rules

section Stmts

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `x := e ; s`. -/
theorem IEnds.setI {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} {z : ℤ} (he : IPR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc x = z → (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = σ.mem →
      IEnds lim P d s σ' r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.setThenP5 z he.1 he.2.1 he.2.2 hT
    (h _ (by simp) (fun y hy => by simp [Function.update_apply,hy]) rfl)

/-- `x := e` (last statement). -/
theorem IEnds.setL {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {Q : State → Set ℤ → Prop}
    {z : ℤ} (he : IPR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc x = z → (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = σ.mem →
      Q σ' r) :
    IEnds lim P d (.set x e) σ r T Q := by
  refine IEnds.set he.1 he.2.2 hT ?_
  rw [he.2.1]
  exact h _ (by simp) (fun y hy => by simp [Function.update_apply,hy]) rfl

/-- `mem[a] := e ; s`. -/
theorem IEnds.storeI {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} {b : ℕ} {z : ℤ} (ha : IPR lim σ r a (b : ℤ)) (he : IPR lim σ r e z)
    (hb : b < lim.space) (hT : a.cost+e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc = σ.loc → σ'.mem b = z → (∀ y, y ≠ b → σ'.mem y = σ.mem y) →
      IEnds lim P d s σ' (insert (b : ℤ) r) (T-(a.cost+e.cost+1)) Q) :
    IEnds lim P d (.store a e ;; s) σ r T Q :=
  IEnds.storeThenP5 b z ha.1 ha.2.1 he.1 he.2.1 hb ha.2.2 he.2.2 hT
    (h _ rfl (by simp) (fun y hy => by simp [Function.update_apply,hy]))

/-- `mem[a] := e` (last statement). -/
theorem IEnds.storeL {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr}
    {Q : State → Set ℤ → Prop} {b : ℕ} {z : ℤ} (ha : IPR lim σ r a (b : ℤ)) (he : IPR lim σ r e z)
    (hb : b < lim.space) (hT : a.cost+e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc = σ.loc → σ'.mem b = z → (∀ y, y ≠ b → σ'.mem y = σ.mem y) →
      Q σ' (insert (b : ℤ) r)) :
    IEnds lim P d (.store a e) σ r T Q := by
  refine IEnds.store ha.1 he.1 ?_ ha.2.2 he.2.2 hT ?_
  · rw [ha.2.1]; exact ⟨Int.natCast_nonneg b,by exact_mod_cast hb⟩
  · rw [ha.2.1,he.2.1,Int.toNat_natCast]
    exact h _ rfl (by simp) (fun y hy => by simp [Function.update_apply,hy])

/-- `x := p(args) ; s`. -/
theorem IEnds.callI {σ : State} {r : Set ℤ} {T p x : ℕ} {args : List Expr}
    {vals : List ℤ} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt}
    {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R) (hargs : List.Forall₂ (IPR lim σ r) args vals)
    (hd : d < lim.depth) (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' → ∀ σ' : State, σ'.loc x = ret →
      (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = μ' →
      IEnds lim P d s σ' r' (T-((args.map Expr.cost).sum+2+T')) Q) :
    IEnds lim P d (.call p args x ;; s) σ r T Q := by
  have ha := IPR.args hargs
  exact IEnds.callThenP5 hp ha.1 ha.2.1 ha.2.2 hd hT (fun ret μ' r' hR =>
    h ret μ' r' hR _ (by simp) (fun y hy => by simp [Function.update_apply,hy]) rfl)

/-- `if c then s₁ else s₂ ; s`, both branches with the same postcondition. -/
theorem IEnds.iteI {σ : State} {r : Set ℤ} {T : ℕ} {c : Cond} {s₁ s₂ s : Stmt} {t : Prop}
    {Q Q₁ : State → Set ℤ → Prop} (T₁ : ℕ) (hc : ICR lim σ r c t)
    (h₁ : t → IEnds lim P d s₁ σ r T₁ Q₁) (h₂ : ¬ t → IEnds lim P d s₂ σ r T₁ Q₁)
    (hT : c.cost+1+T₁ ≤ T)
    (h : ∀ σ' r', Q₁ σ' r' → IEnds lim P d s σ' r' (T-(c.cost+1+T₁)) Q) :
    IEnds lim P d (.ite c s₁ s₂ ;; s) σ r T Q := by
  refine IEnds.seq (c.cost+1+T₁) (IEnds.ite hc.1 hc.2.2 (fun h' => ?_) (fun h' => ?_) (by omega)) h hT
  · exact (h₁ (hc.2.1.mp h')).mono (by omega) (fun _ _ h => h)
  · exact (h₂ (fun ht => h' (hc.2.1.mpr ht))).mono (by omega) (fun _ _ h => h)

/-- `if c then s₁ else s₂` (last statement). -/
theorem IEnds.iteL {σ : State} {r : Set ℤ} {T : ℕ} {c : Cond} {s₁ s₂ : Stmt} {t : Prop}
    {Q : State → Set ℤ → Prop} (hc : ICR lim σ r c t)
    (h₁ : t → IEnds lim P d s₁ σ r (T-(c.cost+1)) Q) (h₂ : ¬ t → IEnds lim P d s₂ σ r (T-(c.cost+1)) Q)
    (hT : c.cost+1 ≤ T) :
    IEnds lim P d (.ite c s₁ s₂) σ r T Q :=
  IEnds.ite hc.1 hc.2.2 (fun h' => h₁ (hc.2.1.mp h')) (fun h' => h₂ (fun ht => h' (hc.2.1.mpr ht))) hT

/-- A statement followed by more. -/
theorem IEnds.thenI {σ : State} {r : Set ℤ} {T : ℕ} {s₁ s : Stmt} {Q Q₁ : State → Set ℤ → Prop}
    (T₁ : ℕ) (h₁ : IEnds lim P d s₁ σ r T₁ Q₁) (hT : T₁ ≤ T)
    (h : ∀ σ' r', Q₁ σ' r' → IEnds lim P d s σ' r' (T-T₁) Q) :
    IEnds lim P d (s₁ ;; s) σ r T Q :=
  IEnds.seq T₁ h₁ h hT

end Stmts

end

end H2q3s5
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK5Code` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F5 `driver`: the procedure and its register file

Registers (`K5RF`): `1 r₀, 2 fr₀, 3 rw, 4 repT, 5 ordT, 6 powT, 7 count, 8 mid, 9 cut, 10 tags,
11 cols, 12 r₁, 13 ctx, 14 dsc, 15 sites, 16 anchor, 17 H, 18 cols·count, 19 V, 20 bank, 21 rr,
22 zc, 23 values, 24 lk, 25 wb, 26 scratch, 27 dst, 28 cw, 29 src, 30 bits`; `31..35` temporaries;
`36 t, 37 c, 38 t·cols, 39 bank+t·cc, 40 rep, 41 call result, 42 zeroing counter`.
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section


structure K5Env where
  L : K5Lay
  r0 : ℕ
  rw : ℕ
  repT : ℕ
  ordT : ℕ
  powT : ℕ
  cut : ℕ
  r1 : ℕ
  ctx : ℕ
  dsc : ℕ
  anc : ℕ

structure K5RF (E : K5Env) (σ : State) : Prop where
  g1 : σ.loc 1 = (E.r0 : ℤ)
  g2 : σ.loc 2 = (E.L.fr0 : ℤ)
  g3 : σ.loc 3 = (E.rw : ℤ)
  g4 : σ.loc 4 = (E.repT : ℤ)
  g5 : σ.loc 5 = (E.ordT : ℤ)
  g6 : σ.loc 6 = (E.powT : ℤ)
  g7 : σ.loc 7 = (E.L.count : ℤ)
  g8 : σ.loc 8 = (E.L.mid : ℤ)
  g9 : σ.loc 9 = (E.cut : ℤ)
  g10 : σ.loc 10 = (E.L.tags : ℤ)
  g11 : σ.loc 11 = (E.L.cols : ℤ)
  g12 : σ.loc 12 = (E.r1 : ℤ)
  g13 : σ.loc 13 = (E.ctx : ℤ)
  g14 : σ.loc 14 = (E.dsc : ℤ)
  g15 : σ.loc 15 = (E.L.S : ℤ)
  g16 : σ.loc 16 = (E.anc : ℤ)
  g17 : σ.loc 17 = (E.L.H : ℤ)
  g18 : σ.loc 18 = (E.L.cc : ℤ)
  g19 : σ.loc 19 = (E.L.V : ℤ)
  g20 : σ.loc 20 = (E.L.bank : ℤ)
  g21 : σ.loc 21 = (E.L.rr : ℤ)
  g22 : σ.loc 22 = (E.L.zc : ℤ)
  g23 : σ.loc 23 = (E.L.values : ℤ)
  g24 : σ.loc 24 = (E.L.lk : ℤ)
  g25 : σ.loc 25 = (E.L.wb : ℤ)
  g26 : σ.loc 26 = (E.L.scratch : ℤ)
  g27 : σ.loc 27 = (E.L.dst : ℤ)
  g28 : σ.loc 28 = (E.L.cw : ℤ)
  g29 : σ.loc 29 = (E.L.src : ℤ)
  g30 : σ.loc 30 = (E.L.bits : ℤ)

theorem K5RF.mono {E : K5Env} {σ σ' : State} (h : K5RF E σ) (hl : ∀ i, i ≤ 30 → σ'.loc i = σ.loc i) : K5RF E σ' where
  g1 := by rw [hl 1 (by norm_num)]; exact h.g1
  g2 := by rw [hl 2 (by norm_num)]; exact h.g2
  g3 := by rw [hl 3 (by norm_num)]; exact h.g3
  g4 := by rw [hl 4 (by norm_num)]; exact h.g4
  g5 := by rw [hl 5 (by norm_num)]; exact h.g5
  g6 := by rw [hl 6 (by norm_num)]; exact h.g6
  g7 := by rw [hl 7 (by norm_num)]; exact h.g7
  g8 := by rw [hl 8 (by norm_num)]; exact h.g8
  g9 := by rw [hl 9 (by norm_num)]; exact h.g9
  g10 := by rw [hl 10 (by norm_num)]; exact h.g10
  g11 := by rw [hl 11 (by norm_num)]; exact h.g11
  g12 := by rw [hl 12 (by norm_num)]; exact h.g12
  g13 := by rw [hl 13 (by norm_num)]; exact h.g13
  g14 := by rw [hl 14 (by norm_num)]; exact h.g14
  g15 := by rw [hl 15 (by norm_num)]; exact h.g15
  g16 := by rw [hl 16 (by norm_num)]; exact h.g16
  g17 := by rw [hl 17 (by norm_num)]; exact h.g17
  g18 := by rw [hl 18 (by norm_num)]; exact h.g18
  g19 := by rw [hl 19 (by norm_num)]; exact h.g19
  g20 := by rw [hl 20 (by norm_num)]; exact h.g20
  g21 := by rw [hl 21 (by norm_num)]; exact h.g21
  g22 := by rw [hl 22 (by norm_num)]; exact h.g22
  g23 := by rw [hl 23 (by norm_num)]; exact h.g23
  g24 := by rw [hl 24 (by norm_num)]; exact h.g24
  g25 := by rw [hl 25 (by norm_num)]; exact h.g25
  g26 := by rw [hl 26 (by norm_num)]; exact h.g26
  g27 := by rw [hl 27 (by norm_num)]; exact h.g27
  g28 := by rw [hl 28 (by norm_num)]; exact h.g28
  g29 := by rw [hl 29 (by norm_num)]; exact h.g29
  g30 := by rw [hl 30 (by norm_num)]; exact h.g30

/-- Reads from the tabs record, the words record, the pass record and the descriptor. -/
def h2q3k5Rd : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 1 +' k 2)) ;; .set 5 (M (v 1 +' k 3)) ;;
  .set 6 (M (v 1 +' k 5)) ;; .set 7 (M (v 1 +' k 6)) ;; .set 8 (M (v 1 +' k 7)) ;;
  .set 9 (M (v 1 +' k 8)) ;; .set 10 (M (v 3 +' k 3)) ;; .set 11 (M (v 3 +' k 4)) ;;
  .set 12 (M (v 3 +' k 1)) ;; .set 13 (M (v 12 +' k 1)) ;; .set 14 (M (v 3 +' k 2)) ;;
  .set 15 (M (v 14 +' k 0)) ;; .set 16 (M (v 14 +' k 4))

/-- The layout: `H`. -/
def h2q3k5LayA : Stmt := .set 17 (v 8 +' v 8)

/-- The layout: `cc` and `V` (guarded: `cols·count` need not fit when there are no tags). -/
def h2q3k5LayC : Stmt :=
  .ite (.lt (v 10) (k 1)) (.set 18 (k 0) ;; .set 19 (k 0))
    (.set 18 (v 11 *' v 7) ;; .set 19 (v 10 *' v 18))

/-- The layout: the addresses. -/
def h2q3k5LayB : Stmt :=
  .set 20 (v 2 +' k 6) ;; .set 21 (v 20 +' v 19) ;; .set 22 (v 21 +' k 3) ;;
  .set 23 (v 22 +' k 1) ;; .set 24 (v 23 +' v 7) ;; .set 31 (v 7 *' v 15) ;;
  .set 32 (v 31 *' k 5) ;; .set 25 (v 24 +' v 32) ;; .set 33 (v 17 +' k 1) ;;
  .set 33 (v 33 *' v 33) ;; .set 26 (v 25 +' v 33) ;; .set 34 (v 17 *' k 10) ;;
  .set 30 (v 34 +' k 3) ;; .set 34 (v 34 +' k 4) ;; .set 27 (v 26 +' v 34) ;;
  .set 35 (v 15 +' k 1) ;; .set 35 (v 7 *' v 35) ;; .set 28 (v 27 +' v 35) ;;
  .set 29 (v 27 +' v 31)

/-- The header, the zero cell. -/
def h2q3k5Hdr : Stmt :=
  .store (v 2) (v 21) ;; .store (v 2 +' k 1) (v 13) ;; .store (v 2 +' k 2) (v 20) ;;
  .store (v 2 +' k 3) (v 10) ;; .store (v 2 +' k 4) (v 11) ;; .store (v 2 +' k 5) (v 7) ;;
  .store (v 22) (k 0)

/-- The zeroing loop. -/
def h2q3k5Zero : Stmt := Stmt.for 42 (v 19) (.store (v 20 +' v 42) (k 0))

/-- One column. -/
def h2q3k5Col (A : H2Q3KAddr) : Stmt :=
  .set 40 (M (v 4 +' v 38 +' v 37)) ;;
  .ite (.lt (v 40) (k 0)) .skip
    (.call A.obs [v 1, v 40, v 23, v 28] 41 ;;
     .call A.szeta [v 17, v 6, v 30, v 26, v 25, v 7, v 5, v 23, v 9, v 16, v 27, v 15, v 24] 41 ;;
     .call A.store [v 7, v 29, v 39 +' v 37, v 11] 41)

/-- One row. -/
def h2q3k5Row (A : H2Q3KAddr) : Stmt :=
  Stmt.for 37 (v 11) (h2q3k5Col A) ;; .set 38 (v 38 +' v 11) ;; .set 39 (v 39 +' v 18)

/-- All rows (if there are columns). -/
def h2q3k5Rows (A : H2Q3KAddr) : Stmt :=
  .ite (.lt (v 11) (k 1)) .skip
    (.set 38 (k 0) ;; .set 39 (v 20) ;; Stmt.for 36 (v 10) (h2q3k5Row A))

/-- The record. -/
def h2q3k5Rec : Stmt :=
  .store (v 21) (v 21 +' k 3) ;; .store (v 21 +' k 1) (v 3) ;; .store (v 21 +' k 2) (v 2) ;;
  .set 0 (v 21)

/-- The procedure `driver`. -/
def h2q3k5Body (A : H2Q3KAddr) : Stmt :=
  h2q3k5Rd ;; h2q3k5LayA ;; h2q3k5LayC ;; h2q3k5LayB ;; h2q3k5Hdr ;; h2q3k5Zero ;;
  .call A.links [v 1, v 24, v 27, v 22, v 28] 41 ;; h2q3k5Rows A ;; h2q3k5Rec

/-- The register file inside the loops: fixed registers, `c`, `t·cols`, `bank+t·cc`. -/
def K5Cur (E : K5Env) (c a tb : ℕ) (σ : State) : Prop :=
  K5RF E σ ∧ σ.loc 37 = c ∧ σ.loc 38 = a ∧ σ.loc 39 = tb

theorem K5Cur.mono {E : K5Env} {c a tb : ℕ} {σ σ' : State} (h : K5Cur E c a tb σ)
    (hl : ∀ i, i ≤ 39 → σ'.loc i = σ.loc i) : K5Cur E c a tb σ' :=
  ⟨h.1.mono (fun i hi => hl i (by omega)), by rw [hl 37 (by norm_num)]; exact h.2.1,
    by rw [hl 38 (by norm_num)]; exact h.2.2.1, by rw [hl 39 (by norm_num)]; exact h.2.2.2⟩

theorem k5_setI {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T x : ℕ}
    {e : Expr} {z : ℤ} {s : Stmt} {Q : State → Set ℤ → Prop}
    (hp : e.Safe lim σ ∧ e.val σ = z ∧ OracleNativeExpressionReads σ r e) (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s { σ with loc := Function.update σ.loc x z } r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.ngkSetV z hp.2.1 hp.1 hp.2.2 hT h

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK5Rd` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F5 `driver`: the read prelude
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem k5Rd_iends {σ : State} {r : Set ℤ}
    {r0 fr0 rw repT ordT offT powT cnt mid cut tags cols r1 ctx dsc S anc fw frr red nG sT cT rT jT qT wT : ℕ}
    (hS : Std lim) (g1 : σ.loc 1 = r0)
    (hT : Seg σ.mem r0 [(fr0 : ℤ), rw, repT, ordT, offT, powT, cnt, mid, cut])
    (dT : oracleLightDenseSpan r r0 9)
    (hW : Seg σ.mem rw [(fw : ℤ), r1, dsc, tags, cols]) (dW : oracleLightDenseSpan r rw 5)
    (hR : Seg σ.mem r1 [(frr : ℤ), ctx, red]) (dR : oracleLightDenseSpan r r1 3)
    (hD : Seg σ.mem dsc [(S : ℤ), nG, sT, cT, anc, rT, jT, qT, wT]) (dD : oracleLightDenseSpan r dsc 9)
    (s1 : r0+9 ≤ lim.space) (s2 : rw+5 ≤ lim.space) (s3 : r1+3 ≤ lim.space)
    (s4 : dsc+9 ≤ lim.space) :
    IEnds lim P d h2q3k5Rd σ r 200 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ (∀ i, (i < 3 ∨ 16 < i) → σ'.loc i = σ.loc i) ∧
      σ'.loc 3 = rw ∧ σ'.loc 4 = repT ∧ σ'.loc 5 = ordT ∧ σ'.loc 6 = powT ∧ σ'.loc 7 = cnt ∧
      σ'.loc 8 = mid ∧ σ'.loc 9 = cut ∧ σ'.loc 10 = tags ∧ σ'.loc 11 = cols ∧
      σ'.loc 12 = r1 ∧ σ'.loc 13 = ctx ∧ σ'.loc 14 = dsc ∧ σ'.loc 15 = S ∧ σ'.loc 16 = anc := by
  have hw := hS.space_le
  have hc := hS.const_le
  have l : ∀ (a n i : ℕ), oracleLightDenseSpan r a n → i < n → ((a+i : ℕ) : ℤ) ∈ r := by
    intro a n i h hi
    have := h i (Int.natCast_nonneg _) (by exact_mod_cast hi)
    simpa using this
  have m1 : σ.mem (r0+1) = rw := by simpa using hT 1 (by simp)
  have m2 : σ.mem (r0+2) = repT := by simpa using hT 2 (by simp)
  have m3 : σ.mem (r0+3) = ordT := by simpa using hT 3 (by simp)
  have m5 : σ.mem (r0+5) = powT := by simpa using hT 5 (by simp)
  have m6 : σ.mem (r0+6) = cnt := by simpa using hT 6 (by simp)
  have m7 : σ.mem (r0+7) = mid := by simpa using hT 7 (by simp)
  have m8 : σ.mem (r0+8) = cut := by simpa using hT 8 (by simp)
  have w3 : σ.mem (rw+3) = tags := by simpa using hW 3 (by simp)
  have w4 : σ.mem (rw+4) = cols := by simpa using hW 4 (by simp)
  have w1 : σ.mem (rw+1) = r1 := by simpa using hW 1 (by simp)
  have w2 : σ.mem (rw+2) = dsc := by simpa using hW 2 (by simp)
  have q1 : σ.mem (r1+1) = ctx := by simpa using hR 1 (by simp)
  have d0 : σ.mem (dsc+0) = S := by simpa using hD 0 (by simp)
  have d4 : σ.mem (dsc+4) = anc := by simpa using hD 4 (by simp)
  have L1 := l _ _ 1 dT (by norm_num)
  have L2 := l _ _ 2 dT (by norm_num)
  have L3 := l _ _ 3 dT (by norm_num)
  have L5 := l _ _ 5 dT (by norm_num)
  have L6 := l _ _ 6 dT (by norm_num)
  have L7 := l _ _ 7 dT (by norm_num)
  have L8 := l _ _ 8 dT (by norm_num)
  have W3 := l _ _ 3 dW (by norm_num)
  have W4 := l _ _ 4 dW (by norm_num)
  have W1 := l _ _ 1 dW (by norm_num)
  have W2 := l _ _ 2 dW (by norm_num)
  have Q1 := l _ _ 1 dR (by norm_num)
  have D0 := l _ _ 0 dD (by norm_num)
  have D4 := l _ _ 4 dD (by norm_num)
  unfold h2q3k5Rd
  refine IEnds.ngkSetV (rw : ℤ) (by rw [ngk_ldval (A := r0) g1]; exact m1)
    (by ngk_side [g1]) (by ngk_side [g1, L1]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (repT : ℤ) (by rw [ngk_ldval (A := r0) (by simp [Function.update_apply, g1])]; exact m2)
    (by ngk_side [g1]) (by ngk_side [g1, L2]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (ordT : ℤ) (by rw [ngk_ldval (A := r0) (by simp [Function.update_apply, g1])]; exact m3)
    (by ngk_side [g1]) (by ngk_side [g1, L3]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (powT : ℤ) (by rw [ngk_ldval (A := r0) (by simp [Function.update_apply, g1])]; exact m5)
    (by ngk_side [g1]) (by ngk_side [g1, L5]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (cnt : ℤ) (by rw [ngk_ldval (A := r0) (by simp [Function.update_apply, g1])]; exact m6)
    (by ngk_side [g1]) (by ngk_side [g1, L6]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (mid : ℤ) (by rw [ngk_ldval (A := r0) (by simp [Function.update_apply, g1])]; exact m7)
    (by ngk_side [g1]) (by ngk_side [g1, L7]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (cut : ℤ) (by rw [ngk_ldval (A := r0) (by simp [Function.update_apply, g1])]; exact m8)
    (by ngk_side [g1]) (by ngk_side [g1, L8]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (tags : ℤ) (by rw [ngk_ldval (A := rw) (by simp [Function.update_apply])]; exact w3)
    (by ngk_side []) (by ngk_side [W3]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (cols : ℤ) (by rw [ngk_ldval (A := rw) (by simp [Function.update_apply])]; exact w4)
    (by ngk_side []) (by ngk_side [W4]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (r1 : ℤ) (by rw [ngk_ldval (A := rw) (by simp [Function.update_apply])]; exact w1)
    (by ngk_side []) (by ngk_side [W1]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (ctx : ℤ) (by rw [ngk_ldval (A := r1) (by simp [Function.update_apply])]; exact q1)
    (by ngk_side []) (by ngk_side [Q1]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (dsc : ℤ) (by rw [ngk_ldval (A := rw) (by simp [Function.update_apply])]; exact w2)
    (by ngk_side []) (by ngk_side [W2]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (S : ℤ) (by rw [ngk_ldval (A := dsc) (by simp [Function.update_apply])]; exact d0)
    (by ngk_side []) (by ngk_side [D0]) (by ngk_side []) ?_
  refine IEnds.ngkSetLV (anc : ℤ) (by rw [ngk_ldval (A := dsc) (by simp [Function.update_apply])]; exact d4)
    (by ngk_side []) (by ngk_side [D4]) (by ngk_side []) ?_
  refine ⟨rfl, rfl, fun i hi => ?_, ?_⟩
  · have h3 : i ≠ 3 := by omega
    have h4 : i ≠ 4 := by omega
    have h5 : i ≠ 5 := by omega
    have h6 : i ≠ 6 := by omega
    have h7 : i ≠ 7 := by omega
    have h8 : i ≠ 8 := by omega
    have h9 : i ≠ 9 := by omega
    have h10 : i ≠ 10 := by omega
    have h11 : i ≠ 11 := by omega
    have h12 : i ≠ 12 := by omega
    have h13 : i ≠ 13 := by omega
    have h14 : i ≠ 14 := by omega
    have h15 : i ≠ 15 := by omega
    have h16 : i ≠ 16 := by omega
    simp [Function.update_apply, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  · simp [Function.update_apply]

end

end
end Frontier
end APSPResearch
#print axioms APSPResearch.Frontier.k5Rd_iends

end

/-! ### merged from `FrontierH2_Q3_DictBankK5Set` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F5 `driver`: the layout prelude
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem k5LayA_iends {σ : State} {r : Set ℤ} (L : K5Lay) (hS : Std lim) (hT : L.top ≤ lim.space)
    (g8 : σ.loc 8 = L.mid) :
    IEnds lim P d h2q3k5LayA σ r 20 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 17 = L.H ∧ ∀ i, i ≠ 17 → σ'.loc i = σ.loc i := by
  have hsw := hS.space_le
  obtain ⟨hH, -⟩ := L.le_top
  have habs : |(L.mid : ℤ)+L.mid| ≤ lim.word := by
    rw [abs_of_nonneg (by positivity)]
    have : L.H ≤ lim.space := hH.trans hT
    unfold K5Lay.H at this; omega
  refine IEnds.ngkSetLV (L.H : ℤ) (by simp [Expr.val, Op.eval, g8, K5Lay.H]; ring)
    (by simp [Expr.Safe, Expr.val, Op.eval, g8, K5Lay.H]; exact habs)
    (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost]) ?_
  exact ⟨rfl, rfl, by simp, fun i hi => by simp [Function.update_apply, hi]⟩

theorem k5LayC_iends {σ : State} {r : Set ℤ} (L : K5Lay) (hS : Std lim) (hT : L.top ≤ lim.space)
    (g7 : σ.loc 7 = L.count) (g10 : σ.loc 10 = L.tags) (g11 : σ.loc 11 = L.cols) :
    IEnds lim P d h2q3k5LayC σ r 60 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 18 = L.cc ∧ σ'.loc 19 = L.V ∧
        ∀ i, i ≠ 18 → i ≠ 19 → σ'.loc i = σ.loc i := by
  have hsw := hS.space_le
  have hc := hS.const_le
  have hw : ∀ n : ℕ, n ≤ L.top → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn.trans hT) hsw
  obtain ⟨-, hV, -⟩ := L.le_top
  unfold h2q3k5LayC
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) (by simp [OracleNativeConditionReads]; exact (condReads_reg (a := v 10) (b := k 1) (by decide) (by decide)).1) ?_ ?_ (by simp [Cond.cost])
  · intro h
    simp [Cond.Holds, Expr.val, g10] at h
    have h0 : L.tags = 0 := by omega
    have hcc : L.cc = 0 := by simp [K5Lay.cc, h0]
    have hv : L.V = 0 := by simp [K5Lay.V, h0]
    refine IEnds.ngkSetV 0 (by simp [Expr.val]) (by simp [Expr.Safe]; omega) (by simp [OracleNativeExpressionReads])
      (by simp [Expr.cost]) ?_
    refine IEnds.ngkSetLV 0 (by simp [Expr.val]) (by simp [Expr.Safe]; omega) (by simp [OracleNativeExpressionReads])
      (by simp [Expr.cost]) ?_
    refine ⟨rfl, rfl, by simp [hcc], by simp [hv], fun i h1 h2 => by simp [Function.update_apply, h1, h2]⟩
  · intro h
    simp [Cond.Holds, Expr.val, g10] at h
    have h0 : 0 < L.tags := by omega
    have hcc : L.cc = L.cols*L.count := by simp [K5Lay.cc]; omega
    have hv : L.V = L.tags*(L.cols*L.count) := K5Lay.V_eq L
    have hcV : L.cols*L.count ≤ L.V := by
      rw [hv]; exact Nat.le_mul_of_pos_left _ h0
    have hcw : ((L.cols*L.count : ℕ) : ℤ) ≤ lim.word := hw _ (hcV.trans hV)
    have hVw : ((L.V : ℕ) : ℤ) ≤ lim.word := hw _ hV
    refine k5_setI (z := (L.cc : ℤ)) (⟨?_, ?_, ?_⟩) (by simp [Expr.cost]) ?_
    · simp [Expr.Safe, Expr.val, Op.eval, g11, g7]
      first | exact_mod_cast hcw | (rw [abs_of_nonneg (by positivity)]; exact_mod_cast hcw)
    · simp [Expr.val, Op.eval, g11, g7, hcc]
    · simp [OracleNativeExpressionReads]
    refine IEnds.ngkSetLV (L.V : ℤ) ?_ ?_ (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost]) ?_
    · simp [Expr.val, Op.eval, g10, hv, hcc]
    · simp [Expr.Safe, Expr.val, Op.eval, g10, hcc]
      have : ((L.tags*(L.cols*L.count) : ℕ) : ℤ) ≤ lim.word := by rw [← hv]; exact hVw
      first | exact_mod_cast this | (rw [abs_of_nonneg (by positivity)]; exact_mod_cast this)
    · refine ⟨rfl, rfl, by simp [Function.update_apply], by simp, fun i h1 h2 => by
        simp [Function.update_apply, h1, h2]⟩

theorem k5_setL {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T x : ℕ}
    {e : Expr} {z : ℤ} {Q : State → Set ℤ → Prop}
    (hp : e.Safe lim σ ∧ e.val σ = z ∧ OracleNativeExpressionReads σ r e) (hT : e.cost+1 ≤ T)
    (h : Q { σ with loc := Function.update σ.loc x z } r) :
    IEnds lim P d (.set x e) σ r T Q :=
  IEnds.ngkSetLV z hp.2.1 hp.1 hp.2.2 hT h

set_option maxHeartbeats 4000000 in
theorem k5LayB_iends {σ : State} {r : Set ℤ} (L : K5Lay) (hS : Std lim) (hT : L.top ≤ lim.space)
    (g2 : σ.loc 2 = L.fr0) (g7 : σ.loc 7 = L.count) (g15 : σ.loc 15 = L.S)
    (g17 : σ.loc 17 = L.H) (g19 : σ.loc 19 = L.V) :
    IEnds lim P d h2q3k5LayB σ r 300 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 20 = L.bank ∧ σ'.loc 21 = L.rr ∧ σ'.loc 22 = L.zc ∧
        σ'.loc 23 = L.values ∧ σ'.loc 24 = L.lk ∧ σ'.loc 25 = L.wb ∧ σ'.loc 26 = L.scratch ∧
        σ'.loc 27 = L.dst ∧ σ'.loc 28 = L.cw ∧ σ'.loc 29 = L.src ∧ σ'.loc 30 = L.bits ∧
        ∀ i, (i ≤ 19 ∨ 36 ≤ i) → σ'.loc i = σ.loc i := by
  have hsw := hS.space_le
  have hc := hS.const_le
  have hw : ∀ n : ℕ, n ≤ L.top → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn.trans hT) hsw
  have hk : ∀ n : ℕ, n ≤ 100 → (n : ℤ) ≤ lim.word := fun n hn => le_trans (by exact_mod_cast hn) hc
  obtain ⟨-, -, hbank, hrr, hzc, hval, hlk, hCS, hL5, hwb, hHH, hsc, hcl, hdst, hAR, hcw, hsrc, hbits, -,
    -, -, -, hS1, hH1, hH10⟩ := L.le_top
  have eL5 : L.L5 = 5*(L.count*L.S) := by unfold K5Lay.L5; ring
  have eHH : L.HH = (L.H+1)*(L.H+1) := by unfold K5Lay.HH; ring
  unfold h2q3k5LayB
  refine k5_setI (z := ((L.bank : ℕ) : ℤ)) (IPR.addN (za := L.fr0) (zb := 6) (IPR.var (by simp [g2, g7, g15, g17, g19])) (IPR.const (hk _ (by norm_num))) (hw _ hbank)) (by simp [Expr.cost]) ?_
  refine k5_setI (z := ((L.rr : ℕ) : ℤ)) (IPR.addN (za := L.bank) (zb := L.V) (IPR.var (by simp [g2, g7, g15, g17, g19])) (IPR.var (by simp [g2, g7, g15, g17, g19])) (hw _ hrr)) (by simp [Expr.cost]) ?_
  refine k5_setI (z := ((L.zc : ℕ) : ℤ)) (IPR.addN (za := L.rr) (zb := 3) (IPR.var (by simp [g2, g7, g15, g17, g19])) (IPR.const (hk _ (by norm_num))) (hw _ hzc)) (by simp [Expr.cost]) ?_
  refine k5_setI (z := ((L.values : ℕ) : ℤ)) (IPR.addN (za := L.zc) (zb := 1) (IPR.var (by simp [g2, g7, g15, g17, g19])) (IPR.const (hk _ (by norm_num))) (hw _ hval)) (by simp [Expr.cost]) ?_
  refine k5_setI (z := ((L.lk : ℕ) : ℤ)) (IPR.addN (za := L.values) (zb := L.count) (IPR.var (by simp [g2, g7, g15, g17, g19])) (IPR.var (by simp [g2, g7, g15, g17, g19])) (hw _ hlk)) (by simp [Expr.cost]) ?_
  refine k5_setI (z := (((L.count*L.S) : ℕ) : ℤ)) (IPR.mulN (za := L.count) (zb := L.S) (IPR.var (by simp [g2, g7, g15, g17, g19])) (IPR.var (by simp [g2, g7, g15, g17, g19])) (hw _ hCS)) (by simp [Expr.cost]) ?_
  refine k5_setI (z := ((L.L5 : ℕ) : ℤ)) ((IPR.mulN (za := (L.count*L.S)) (zb := 5) (IPR.var (by simp [g2, g7, g15, g17, g19])) (IPR.const (hk _ (by norm_num))) (hw _ (by have := hL5; rw [eL5] at this; omega))).eq (by unfold K5Lay.L5; push_cast; ring)) (by simp [Expr.cost]) ?_
  refine k5_setI (z := ((L.wb : ℕ) : ℤ)) (IPR.addN (za := L.lk) (zb := L.L5) (IPR.var (by simp [g2, g7, g15, g17, g19])) (IPR.var (by simp [g2, g7, g15, g17, g19])) (hw _ hwb)) (by simp [Expr.cost]) ?_
  refine k5_setI (z := (((L.H+1) : ℕ) : ℤ)) (IPR.addN (za := L.H) (zb := 1) (IPR.var (by simp [g2, g7, g15, g17, g19])) (IPR.const (hk _ (by norm_num))) (hw _ hH1)) (by simp [Expr.cost]) ?_
  refine k5_setI (z := ((L.HH : ℕ) : ℤ)) ((IPR.mulN (za := (L.H+1)) (zb := (L.H+1)) (IPR.var (by simp [g2, g7, g15, g17, g19])) (IPR.var (by simp [g2, g7, g15, g17, g19])) (hw _ (by rw [← eHH]; exact hHH))).eq (by unfold K5Lay.HH; push_cast; ring)) (by simp [Expr.cost]) ?_
  refine k5_setI (z := ((L.scratch : ℕ) : ℤ)) (IPR.addN (za := L.wb) (zb := L.HH) (IPR.var (by simp [g2, g7, g15, g17, g19])) (IPR.var (by simp [g2, g7, g15, g17, g19])) (hw _ hsc)) (by simp [Expr.cost]) ?_
  refine k5_setI (z := (((L.H*10) : ℕ) : ℤ)) (IPR.mulN (za := L.H) (zb := 10) (IPR.var (by simp [g2, g7, g15, g17, g19])) (IPR.const (hk _ (by norm_num))) (hw _ hH10)) (by simp [Expr.cost]) ?_
  refine k5_setI (z := ((L.bits : ℕ) : ℤ)) ((IPR.addN (za := (L.H*10)) (zb := 3) (IPR.var (by simp [g2, g7, g15, g17, g19])) (IPR.const (hk _ (by norm_num))) (hw _ (by unfold K5Lay.bits at hbits; omega))).eq (by unfold K5Lay.bits; push_cast; ring)) (by simp [Expr.cost]) ?_
  refine k5_setI (z := ((L.clob : ℕ) : ℤ)) ((IPR.addN (za := (L.H*10)) (zb := 4) (IPR.var (by simp [g2, g7, g15, g17, g19])) (IPR.const (hk _ (by norm_num))) (hw _ (by unfold K5Lay.clob at hcl; omega))).eq (by unfold K5Lay.clob; push_cast; ring)) (by simp [Expr.cost]) ?_
  refine k5_setI (z := ((L.dst : ℕ) : ℤ)) (IPR.addN (za := L.scratch) (zb := L.clob) (IPR.var (by simp [g2, g7, g15, g17, g19])) (IPR.var (by simp [g2, g7, g15, g17, g19])) (hw _ hdst)) (by simp [Expr.cost]) ?_
  refine k5_setI (z := (((L.S+1) : ℕ) : ℤ)) (IPR.addN (za := L.S) (zb := 1) (IPR.var (by simp [g2, g7, g15, g17, g19])) (IPR.const (hk _ (by norm_num))) (hw _ hS1)) (by simp [Expr.cost]) ?_
  refine k5_setI (z := ((L.AR : ℕ) : ℤ)) (IPR.mulN (za := L.count) (zb := (L.S+1)) (IPR.var (by simp [g2, g7, g15, g17, g19])) (IPR.var (by simp [g2, g7, g15, g17, g19])) (hw _ hAR)) (by simp [Expr.cost]) ?_
  refine k5_setI (z := ((L.cw : ℕ) : ℤ)) (IPR.addN (za := L.dst) (zb := L.AR) (IPR.var (by simp [g2, g7, g15, g17, g19])) (IPR.var (by simp [g2, g7, g15, g17, g19])) (hw _ hcw)) (by simp [Expr.cost]) ?_
  refine k5_setL (z := ((L.src : ℕ) : ℤ)) (IPR.addN (za := L.dst) (zb := (L.count*L.S)) (IPR.var (by simp [g2, g7, g15, g17, g19])) (IPR.var (by simp [g2, g7, g15, g17, g19])) (hw _ hsrc)) (by simp [Expr.cost]) ?_
  refine ⟨rfl, rfl, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
    by simp, by simp, fun i hi => ?_⟩
  have e : ∀ j, i ≠ j → ∀ z : ℤ, Function.update σ.loc j z i = σ.loc i := fun j h z => by
    simp [Function.update_apply, h]
  have : i ≠ 20 ∧ i ≠ 21 ∧ i ≠ 22 ∧ i ≠ 23 ∧ i ≠ 24 ∧ i ≠ 25 ∧ i ≠ 26 ∧ i ≠ 27 ∧ i ≠ 28 ∧ i ≠ 29 ∧
    i ≠ 30 ∧ i ≠ 31 ∧ i ≠ 32 ∧ i ≠ 33 ∧ i ≠ 34 ∧ i ≠ 35 := by omega
  simp [Function.update_apply, this]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK5Hdr` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F5 `driver`: the header and the zero cell
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem k5Hdr_iends {σ : State} {r : Set ℤ} (L : K5Lay) (ctx : ℕ) (hS : Std lim)
    (hT : L.top ≤ lim.space)
    (g2 : σ.loc 2 = L.fr0) (g7 : σ.loc 7 = L.count) (g10 : σ.loc 10 = L.tags)
    (g11 : σ.loc 11 = L.cols) (g13 : σ.loc 13 = ctx) (g20 : σ.loc 20 = L.bank)
    (g21 : σ.loc 21 = L.rr) (g22 : σ.loc 22 = L.zc) :
    IEnds lim P d h2q3k5Hdr σ r 100 fun σ' r' =>
      σ'.loc = σ.loc ∧ r ⊆ r' ∧
      (∀ y, (y < L.fr0 ∨ L.fr0+6 ≤ y) → y ≠ L.zc → σ'.mem y = σ.mem y) ∧
      Seg σ'.mem L.fr0 [(L.rr : ℤ), ctx, L.bank, L.tags, L.cols, L.count] ∧ σ'.mem L.zc = 0 ∧
      oracleLightDenseSpan r' L.fr0 6 ∧ (L.zc : ℤ) ∈ r' := by
  have hsw := hS.space_le
  have hc := hS.const_le
  have hw : ∀ n : ℕ, n ≤ L.top → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn.trans hT) hsw
  obtain ⟨-, -, hbank, hrr, hzc, hval, -⟩ := L.le_top
  have hb : L.fr0+6 ≤ L.top := by unfold K5Lay.bank at hbank; exact hbank
  have hz : L.zc < lim.space := by
    have : L.zc+1 ≤ L.top := hval
    omega
  have e1 : L.fr0+6 ≤ L.zc := by unfold K5Lay.zc K5Lay.rr K5Lay.bank; omega
  have hfw : (L.fr0 : ℤ)+6 ≤ lim.word := by exact_mod_cast hw (L.fr0+6) hb
  have hfr : L.fr0+6 ≤ lim.space := hb.trans hT
  unfold h2q3k5Hdr
  refine IEnds.ngkStoreV L.fr0 L.rr (by simp [Expr.val, g2]) (by simp [Expr.val, g21])
    (by simp [Expr.Safe]) (by simp [Expr.Safe]) (by omega) (by simp [OracleNativeExpressionReads])
    (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost]) ?_
  refine IEnds.ngkStoreV (L.fr0+1) ctx (by simp [Expr.val, Op.eval, g2]) (by simp [Expr.val, g13])
    (by ngk_side [g2]) (by simp [Expr.Safe])
    (by omega) (by simp [OracleNativeExpressionReads]) (by simp [OracleNativeExpressionReads])
    (by simp [Expr.cost]) ?_
  refine IEnds.ngkStoreV (L.fr0+2) L.bank (by simp [Expr.val, Op.eval, g2]) (by simp [Expr.val, g20])
    (by ngk_side [g2]) (by simp [Expr.Safe]) (by omega) (by simp [OracleNativeExpressionReads])
    (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost]) ?_
  refine IEnds.ngkStoreV (L.fr0+3) L.tags (by simp [Expr.val, Op.eval, g2]) (by simp [Expr.val, g10])
    (by ngk_side [g2]) (by simp [Expr.Safe]) (by omega) (by simp [OracleNativeExpressionReads])
    (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost]) ?_
  refine IEnds.ngkStoreV (L.fr0+4) L.cols (by simp [Expr.val, Op.eval, g2]) (by simp [Expr.val, g11])
    (by ngk_side [g2]) (by simp [Expr.Safe]) (by omega) (by simp [OracleNativeExpressionReads])
    (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost]) ?_
  refine IEnds.ngkStoreV (L.fr0+5) L.count (by simp [Expr.val, Op.eval, g2]) (by simp [Expr.val, g7])
    (by ngk_side [g2]) (by simp [Expr.Safe]) (by omega) (by simp [OracleNativeExpressionReads])
    (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost]) ?_
  refine IEnds.ngkStoreLV L.zc 0 (by simp [Expr.val, g22]) (by simp [Expr.val])
    (by simp [Expr.Safe]) (by simp [Expr.Safe]; omega) hz (by simp [OracleNativeExpressionReads])
    (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost]) ?_
  refine ⟨rfl, fun x hx => by simp [hx], fun y h1 h2 => ?_, fun i hi => ?_, by simp, fun i h0 hi => ?_, by simp⟩
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · simp at hi
    interval_cases i <;> simp [Function.update_apply] <;> omega
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have : j < 6 := by exact_mod_cast hi
    interval_cases j <;> simp

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK5Zero` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F5 `driver`: the zeroing loop
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem k5Zero_iends {σ : State} {r : Set ℤ} (L : K5Lay) (hS : Std lim) (hT : L.top ≤ lim.space)
    (g19 : σ.loc 19 = L.V) (g20 : σ.loc 20 = L.bank) :
    IEnds lim P d h2q3k5Zero σ r (13*L.V+6) fun σ' r' =>
      (∀ i, i ≠ 42 → σ'.loc i = σ.loc i) ∧
      (∀ y, σ'.mem y = if L.bank ≤ y ∧ y < L.bank+L.V then 0 else σ.mem y) ∧
      r ⊆ r' ∧ oracleLightDenseSpan r' L.bank L.V := by
  have hsw := hS.space_le
  have hc := hS.const_le
  have hw : ∀ n : ℕ, n ≤ L.top → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn.trans hT) hsw
  obtain ⟨-, hV, hbank, hrr, -⟩ := L.le_top
  have hbV : L.bank+L.V ≤ L.top := hrr
  unfold h2q3k5Zero
  refine IEnds.for (i := 42) (hi := v 19) (body := .store (v 20 +' v 42) (k 0))
    (fun j σ1 r1 => (∀ i, i ≠ 42 → σ1.loc i = σ.loc i) ∧
      (∀ y, σ1.mem y = if L.bank ≤ y ∧ y < L.bank+j then 0 else σ.mem y) ∧
      (∀ i < j, ((L.bank+i : ℕ) : ℤ) ∈ r1) ∧ r ⊆ r1) L.V 5 ?_ ?_ ?_ ?_ (hw _ hV) (by simp [Expr.cost]; omega)
  · refine ⟨fun x hx => ?_, fun y => ?_, fun i hi => by omega, subset_rfl⟩
    · simp [Function.update_apply, hx]
    · simp
  · intro j σ1 r1 hj hj42 ⟨h1, h3, h4, h6⟩
    have e20 : σ1.loc 20 = L.bank := by rw [h1 20 (by norm_num)]; exact g20
    have hb : L.bank+j < lim.space := by omega
    refine IEnds.ngkStoreLV (L.bank+j) 0 (by simp [Expr.val, Op.eval, e20, hj42]) (by simp [Expr.val])
      (by simp [Expr.Safe, Expr.val, Op.eval, e20, hj42]; have := hw (L.bank+j) (by omega); exact_mod_cast this)
      (by simp [Expr.Safe]; omega) hb (by simp [OracleNativeExpressionReads])
      (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost]) ?_
    refine ⟨by simp [hj42], fun x hx => ?_, fun y => ?_, fun i hi => ?_, ?_⟩
    · simp [Function.update_apply, hx, h1 x hx]
    · by_cases hz : y = L.bank+j
      · subst hz; simp [Function.update_apply]
      · simp only [Function.update_apply]
        rw [if_neg hz, h3 y]
        by_cases hz2 : L.bank ≤ y ∧ y < L.bank+j
        · rw [if_pos hz2, if_pos (by omega)]
        · rw [if_neg hz2, if_neg (by omega)]
    · by_cases hi' : i < j
      · exact Set.mem_insert_of_mem _ (h4 i hi')
      · have : i = j := by omega
        subst this; simp
    · exact h6.trans (Set.subset_insert _ _)
  · intro σ1 r1 h42 ⟨h1, h3, h4, h6⟩
    refine ⟨h1, h3, h6, fun i h0 hi => ?_⟩
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have := h4 n (by exact_mod_cast hi)
    simpa using this
  · intro j σ1 r1 hj hj42 ⟨h1, h3, h4, h6⟩
    have e19 : σ1.loc 19 = L.V := by rw [h1 19 (by norm_num)]; exact g19
    exact ⟨by simp [Expr.Safe], by simp [Expr.val, e19], by simp [OracleNativeExpressionReads]⟩

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictAnchorMid` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3: the anchor is at most `H = 2·mid` (proved)

`H2Q3DictFacts` gives `anchor ≤ cutoff(mid)`. With the pass context (`H2QCtxOk`: `1 ≤ s` from the
task precondition and `1 < p` from the input guard) `s·p ≥ 2`, so `mid = clog₄(s·p) ≥ 1`, and then
`cutoff(mid) ≤ 2·mid` (`selectorLowFullFoldCutoff_legal`). So `mid = 0` is unreachable and
`anchor ≤ 2·mid` (the hypothesis `a ≤ H` of the zeta pass) needs no new format fact.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (proved) The pass context gives `0 < mid`. -/
theorem h2Q3_mid_pos {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    {ctx : ℕ} (h : H2QCtxOk ps lim x hp hn source plan b mem live ctx) : 0 < mid x hp := by
  obtain ⟨fr0, stop, hF, -⟩ := h
  have hs : 1 ≤ x.s := hF.1.pre.2.1
  have hp1 : 1 < x.p := hF.1.guard.1.2
  have h2 : 1 < x.s*x.p := lt_of_lt_of_le hp1 (Nat.le_mul_of_pos_left _ hs)
  show 0 < Nat.clog 4 (x.s*x.p)
  exact Nat.clog_pos (by norm_num) h2

/-- (proved) The cutoff is at most `2·mid` once `0 < mid`. -/
theorem h2Q3_cutoff_le_two_mid {M : ℕ} (hM : 0 < M) : selectorLowFullFoldCutoff M ≤ 2*M :=
  (selectorLowFullFoldCutoff_legal hM).2.2.1

/-- (proved) **`anchor ≤ 2·mid`** from the dictionary facts and `0 < mid`. -/
theorem h2Q3_anchor_le_two_mid {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hn : 0 < x.n} {source : ℕ → ℤ} (hD : H2Q3DictFacts D hn source) (hM : 0 < mid x hp) :
    D.anchor ≤ 2*mid x hp :=
  hD.2.1.trans (h2Q3_cutoff_le_two_mid hM)

/-- (proved) `anchor ≤ 2·mid` from the dictionary facts and the pass context. -/
theorem h2Q3_anchor_le_two_mid_of_ctx {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {D : H2ADict x hp} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {mem : ℕ → ℤ} {live : Set ℤ} {ctx : ℕ} (hD : H2Q3DictFacts D hn source)
    (h : H2QCtxOk ps lim x hp hn source plan b mem live ctx) : D.anchor ≤ 2*mid x hp :=
  h2Q3_anchor_le_two_mid hD (h2Q3_mid_pos h)

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankWAnchor` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # H2 / Q3 bank: `0 < mid` and `anchor ≤ 2·mid` from the tabs record (proved) -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (proved) The tabs record gives `0 < mid` and `anchor ≤ 2·mid` (the `a ≤ H` of `szeta`). -/
theorem H2Q3KObj.anchor_le_two_mid {Q : H2MDictReq} {ps : PlanStage} {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ}
    {live : Set ℤ} {o : H2Q3KObj x hp} (h : o.Rec Q ps lim hn source plan b hb mem live) :
    0 < mid x hp ∧ o.D.anchor ≤ 2*mid x hp := by
  obtain ⟨-, -, -, -, hW, -, -⟩ := h
  obtain ⟨-, -, -, -, hRed, -, hD, -⟩ := hW
  obtain ⟨ctx, red, -, -, -, -, hctx, -⟩ := hRed
  exact ⟨h2Q3_mid_pos hctx, h2Q3_anchor_le_two_mid_of_ctx hD hctx⟩

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK5Inv` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F5 `driver`: the loop invariant (bank content, kept cells)
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

/-! ## Arithmetic of the bank cells -/

theorem k5_idx_inj {cols t t' c c' : ℕ} (hc : c < cols) (hc' : c' < cols)
    (h : t*cols+c = t'*cols+c') : t = t' ∧ c = c' := by
  have hp : 0 < cols := by omega
  have h1 : (t*cols+c) / cols = t := by
    rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hc]; simp
  have h2 : (t'*cols+c') / cols = t' := by
    rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hc']; simp
  have h3 : (t*cols+c) % cols = c := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hc
  have h4 : (t'*cols+c') % cols = c' := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hc'
  rw [h] at h1 h3
  exact ⟨h1.symm.trans h2, h3.symm.trans h4⟩

theorem k5_cell_lt {tags cols cnt t c i : ℕ} (ht : t < tags) (hc : c < cols) (hi : i < cnt) :
    t*(cols*cnt)+cols*i+c < tags*(cols*cnt) := by
  have h1 : cols*i+c < cols*cnt := by
    calc cols*i+c < cols*i+cols := by omega
      _ = cols*(i+1) := by ring
      _ ≤ cols*cnt := Nat.mul_le_mul_left _ hi
  have h2 : (t+1)*(cols*cnt) ≤ tags*(cols*cnt) := Nat.mul_le_mul_right _ ht
  nlinarith

theorem k5_cell_inj {cols cnt t t' c c' i i' : ℕ} (hc : c < cols) (hc' : c' < cols)
    (hi : i < cnt) (hi' : i' < cnt)
    (h : t*(cols*cnt)+cols*i+c = t'*(cols*cnt)+cols*i'+c') : t = t' ∧ i = i' ∧ c = c' := by
  have hp : 0 < cols*cnt := Nat.mul_pos (by omega) (by omega)
  have hA : cols*i+c < cols*cnt := by
    calc cols*i+c < cols*i+cols := by omega
      _ = cols*(i+1) := by ring
      _ ≤ cols*cnt := Nat.mul_le_mul_left _ hi
  have hA' : cols*i'+c' < cols*cnt := by
    calc cols*i'+c' < cols*i'+cols := by omega
      _ = cols*(i'+1) := by ring
      _ ≤ cols*cnt := Nat.mul_le_mul_left _ hi'
  rw [Nat.add_assoc, Nat.add_assoc] at h
  have h1 : (t*(cols*cnt)+(cols*i+c)) / (cols*cnt) = t := by
    rw [Nat.mul_comm t, Nat.mul_add_div hp, Nat.div_eq_of_lt hA]; simp
  have h2 : (t'*(cols*cnt)+(cols*i'+c')) / (cols*cnt) = t' := by
    rw [Nat.mul_comm t', Nat.mul_add_div hp, Nat.div_eq_of_lt hA']; simp
  have h3 : (t*(cols*cnt)+(cols*i+c)) % (cols*cnt) = cols*i+c := by
    rw [Nat.mul_comm t, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hA
  have h4 : (t'*(cols*cnt)+(cols*i'+c')) % (cols*cnt) = cols*i'+c' := by
    rw [Nat.mul_comm t', Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hA'
  rw [h] at h1 h3
  have e1 := h1.symm.trans h2
  have e2 := h3.symm.trans h4
  have := k5_idx_inj (cols := cols) (t := i) (t' := i') (c := c) (c' := c') hc hc' (by linarith)
  exact ⟨e1, this.1, this.2⟩

/-! ## The invariant -/

/-- The column value at rank `i` of the request `ρ` (zero if `ρ` is not a request). -/
def k5Col {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (ρ : ℤ) (i : ℕ) : ℤ :=
  if h : 0 ≤ ρ ∧ ρ.toNat < h2QReqs x hp ∧ i < D.count then
    h2Q3KZeta D hn source plan b hb ⟨ρ.toNat, h.2.1⟩ ⟨i, h.2.2⟩ else 0

/-- The bank cells of the columns below `k` (row-major) hold their values; the others are zero. -/
def k5BankAt (L : K5Lay) (colv : ℕ → ℕ → ℤ) (k : ℕ) (μ : ℕ → ℤ) : Prop :=
  ∀ t < L.tags, ∀ c < L.cols, ∀ i < L.count,
    μ (L.bank+t*(L.cols*L.count)+L.cols*i+c) = if t*L.cols+c < k then colv (t*L.cols+c) i else 0

/-- The cells below `values` and the link table outside the bank are those of `μ₁`. -/
def k5Keep (L : K5Lay) (μ₁ μ : ℕ → ℤ) : Prop :=
  ∀ y, ¬ (L.bank ≤ y ∧ y < L.bank+L.V) → (y < L.values ∨ (L.lk ≤ y ∧ y < L.lk+L.L5)) →
    μ y = μ₁ y

/-- The invariant of the column loops after `k` columns. -/
structure K5Inv (L : K5Lay) (colv : ℕ → ℕ → ℤ) (μ₁ : ℕ → ℤ) (r₁ : Set ℤ) (k : ℕ)
    (μ : ℕ → ℤ) (r : Set ℤ) : Prop where
  keep : k5Keep L μ₁ μ
  live : r₁ ⊆ r
  bank : k5BankAt L colv k μ

theorem K5Inv.init (L : K5Lay) (colv : ℕ → ℕ → ℤ) {μ₁ : ℕ → ℤ} {r₁ : Set ℤ}
    (h0 : ∀ y, L.bank ≤ y → y < L.bank+L.V → μ₁ y = 0) : K5Inv L colv μ₁ r₁ 0 μ₁ r₁ where
  keep := fun _ _ _ => rfl
  live := subset_rfl
  bank := fun t ht c hc i hi => by
    have := k5_cell_lt ht hc hi (cnt := L.count)
    rw [K5Lay.V_eq] at h0
    simp only [Nat.not_lt_zero, if_false]
    exact h0 _ (by omega) (by unfold K5Lay.bank at *; omega)

theorem K5Inv.skip {L : K5Lay} {colv : ℕ → ℕ → ℤ} {μ₁ : ℕ → ℤ} {r₁ : Set ℤ} {k : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} (h : K5Inv L colv μ₁ r₁ k μ r) {t c : ℕ} (ht : t < L.tags)
    (hc : c < L.cols) (hk : k = t*L.cols+c) (hz : ∀ i < L.count, colv k i = 0) :
    K5Inv L colv μ₁ r₁ (k+1) μ r where
  keep := h.keep
  live := h.live
  bank := fun t' ht' c' hc' i hi => by
    have := h.bank t' ht' c' hc' i hi
    rw [this]
    by_cases e : t'*L.cols+c' = k
    · rw [if_neg (by omega), if_pos (by omega), e]; exact (hz i hi).symm
    · by_cases e2 : t'*L.cols+c' < k
      · rw [if_pos e2, if_pos (by omega)]
      · rw [if_neg e2, if_neg (by omega)]

theorem K5Inv.step {L : K5Lay} {colv : ℕ → ℕ → ℤ} {μ₁ : ℕ → ℤ} {r₁ : Set ℤ} {k : ℕ}
    {μ μ' : ℕ → ℤ} {r r' : Set ℤ} (h : K5Inv L colv μ₁ r₁ k μ r) {t c : ℕ} (ht : t < L.tags)
    (hc : c < L.cols) (hk : k = t*L.cols+c)
    (hsame : ∀ y, (∀ i < L.count, y ≠ L.bank+t*(L.cols*L.count)+L.cols*i+c) → μ' y = μ y)
    (hnew : ∀ i < L.count, μ' (L.bank+t*(L.cols*L.count)+L.cols*i+c) = colv k i)
    (hr : r ⊆ r') : K5Inv L colv μ₁ r₁ (k+1) μ' r' where
  keep := fun y hy1 hy2 => by
    rw [hsame y (fun i hi he => hy1 (by
      have := k5_cell_lt ht hc hi (cnt := L.count)
      rw [← K5Lay.V_eq] at this
      constructor <;> (rw [he]; unfold K5Lay.bank at *; omega)))]
    exact h.keep y hy1 hy2
  live := h.live.trans hr
  bank := fun t' ht' c' hc' i hi => by
    by_cases e : t'*L.cols+c' = k
    · obtain ⟨e1, e2⟩ := k5_idx_inj hc' hc (e.trans hk)
      subst e1; subst e2
      rw [hnew i hi, if_pos (by omega), e]
    · rw [hsame _ (fun i' hi' he => e (by
        obtain ⟨a1, a2, a3⟩ := k5_cell_inj (t := t') (t' := t) (i := i) (i' := i') (c := c') (c' := c) (cols := L.cols) (cnt := L.count) hc' hc hi hi' (by omega)
        rw [hk, a1, a3])), h.bank t' ht' c' hc' i hi]
      by_cases e2 : t'*L.cols+c' < k
      · rw [if_pos e2, if_pos (by omega)]
      · rw [if_neg e2, if_neg (by omega)]

theorem K5Inv.of_same {L : K5Lay} {colv : ℕ → ℕ → ℤ} {μ₁ : ℕ → ℤ} {r₁ : Set ℤ} {k : ℕ}
    {μ μ' : ℕ → ℤ} {r r' : Set ℤ} (h : K5Inv L colv μ₁ r₁ k μ r)
    (hs : ∀ y, (y < L.values ∨ (L.lk ≤ y ∧ y < L.lk+L.L5)) → μ' y = μ y) (hr : r ⊆ r') :
    K5Inv L colv μ₁ r₁ k μ' r' where
  keep := fun y h1 h2 => (hs y h2).trans (h.keep y h1 h2)
  live := h.live.trans hr
  bank := fun t ht c hc i hi => by
    have := k5_cell_lt ht hc hi (cnt := L.count)
    rw [← K5Lay.V_eq] at this
    rw [hs _ (Or.inl (by unfold K5Lay.values K5Lay.zc K5Lay.rr K5Lay.bank at *; omega))]
    exact h.bank t ht c hc i hi

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK5Ctx` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F5 `driver`: the context of the column loops
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

/-- The layout of the objects. -/
def K5L {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3KObj x hp) : K5Lay :=
  ⟨o.fr₀, o.D.tags, o.D.cols, o.D.count, h2QSites x hp, mid x hp⟩

theorem K5L_fr0 {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3KObj x hp) :
    (K5L o).fr0 = o.fr₀ := rfl
theorem K5L_count {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3KObj x hp) :
    (K5L o).count = o.D.count := rfl
theorem K5L_S {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3KObj x hp) :
    (K5L o).S = h2QSites x hp := rfl
theorem K5L_mid {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3KObj x hp) :
    (K5L o).mid = mid x hp := rfl
theorem K5L_tags {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3KObj x hp) :
    (K5L o).tags = o.D.tags := rfl
theorem K5L_cols {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3KObj x hp) :
    (K5L o).cols = o.D.cols := rfl

/-- Unfold the layout of the objects to sums (for `omega`). -/
macro "k5u" : tactic =>
  `(tactic| simp only [K5Lay.bank_eq, K5Lay.rr_eq, K5Lay.zc_eq, K5Lay.values_eq, K5Lay.lk_eq,
    K5Lay.L5_eq, K5Lay.wb_eq, K5Lay.HH_eq, K5Lay.scratch_eq, K5Lay.clob_eq, K5Lay.dst_eq,
    K5Lay.AR_eq, K5Lay.cw_eq, K5Lay.src_eq, K5Lay.H_eq, K5Lay.bits_eq, K5Lay.top_eq, K5L_fr0,
    K5L_count, K5L_S, K5L_mid, K5L_tags, K5L_cols] at *)

/-- The environment of the register file. -/
def k5E {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3KObj x hp) (ctx : ℕ) : K5Env :=
  ⟨K5L o, o.r₀, o.rw, o.repT, o.ordT, o.powT, selectorLowFullFoldCutoff (mid x hp), o.r₁, ctx,
    o.dsc, o.D.anchor⟩


theorem K5L_cells {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3KObj x hp) :
    (K5L o).cells = h2Q3KFillCells o.D := by
  unfold K5Lay.cells h2Q3KFillCells h2Q3KColWs
  rw [K5Lay.V_eq]
  rfl

theorem K5L_top {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3KObj x hp) {lim : Limits}
    (hfc : o.fr₀+h2Q3KFillCells o.D ≤ lim.space) : (K5L o).top ≤ lim.space := by
  have h1 := (K5L o).top_le
  rw [K5L_cells] at h1
  exact h1.trans hfc

theorem K5L_colws {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3KObj x hp) :
    (K5L o).colws = h2Q3KColWs o.D := rfl

section

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length}

/-- The facts of the memory `μ₁` after the link table is built. -/
structure K5Ctx (Q : H2MDictReq) (ps : PlanStage) (lim : Limits) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (o : H2Q3KObj x hp) (μ₁ : ℕ → ℤ)
    (r₁ : Set ℤ) : Prop where
  orec : o.Rec Q ps lim hn source plan b hb μ₁ r₁
  links : H2Q3KLinksAt o.D μ₁ (K5L o).lk (K5L o).dst (K5L o).zc
  zc0 : μ₁ (K5L o).zc = 0
  zcl : (((K5L o).zc : ℕ) : ℤ) ∈ r₁
  dl : oracleLightDenseSpan r₁ ((K5L o).lk : ℤ) ((K5L o).L5 : ℤ)
  hcard : @Fintype.card o.D.I o.D.fin = h2QSites x hp

variable {o : H2Q3KObj x hp} {μ₁ μ : ℕ → ℤ} {r₁ r : Set ℤ}

theorem K5Ctx.rec_at (hc : K5Ctx Q ps lim hn source plan b hb o μ₁ r₁)
    (hK : k5Keep (K5L o) μ₁ μ) (hr : r₁ ⊆ r) : o.Rec Q ps lim hn source plan b hb μ r := by
  refine h2q3k1c_rec_frame hc.orec (fun z hz => ?_) hr
  refine hK z (by unfold K5L K5Lay.bank; simp only; omega) (Or.inl ?_)
  unfold K5L K5Lay.values K5Lay.zc K5Lay.rr K5Lay.bank; simp only; omega

theorem K5Ctx.zc_at (hc : K5Ctx Q ps lim hn source plan b hb o μ₁ r₁)
    (hK : k5Keep (K5L o) μ₁ μ) (hr : r₁ ⊆ r) :
    μ (K5L o).zc = 0 ∧ (((K5L o).zc : ℕ) : ℤ) ∈ r := by
  refine ⟨?_, hr hc.zcl⟩
  rw [hK _ (by unfold K5L K5Lay.zc K5Lay.rr K5Lay.bank K5Lay.V; omega) (Or.inl (by
    unfold K5L K5Lay.values K5Lay.zc K5Lay.rr K5Lay.bank K5Lay.V; omega))]
  exact hc.zc0

open Classical in
theorem K5Ctx.links_at (hc : K5Ctx Q ps lim hn source plan b hb o μ₁ r₁)
    (hK : k5Keep (K5L o) μ₁ μ) : H2Q3KLinksAt o.D μ (K5L o).lk (K5L o).dst (K5L o).zc := by
  have h := hc.links
  unfold H2Q3KLinksAt at h ⊢
  dsimp only at h ⊢
  intro k hk i j
  have hk' : k < h2QSites x hp := by
    simp only [List.length_reverse, Finset.length_sort, Finset.card_univ] at hk
    rw [← hc.hcard]; exact hk
  rw [← h k hk i j]
  refine hK _ (fun hh => ?_) (Or.inr ⟨?_, ?_⟩)
  · unfold K5L K5Lay.lk K5Lay.values K5Lay.zc K5Lay.rr K5Lay.bank K5Lay.V at hh; omega
  · unfold K5L K5Lay.lk; omega
  · have h1 : 5*o.D.count*k+(5*i.val+j.val) < 5*o.D.count*h2QSites x hp := by
      have := i.2
      have h2 : 5*o.D.count*(k+1) ≤ 5*o.D.count*h2QSites x hp := Nat.mul_le_mul_left _ hk'
      have h3 : 5*o.D.count*(k+1) = 5*o.D.count*k+5*o.D.count := by ring
      have := j.2
      have hi : i.val < o.D.count := i.2
      omega
    unfold K5L K5Lay.L5; simp only; omega

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankKCapsCount` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill caps: the number of capped bases
-/

set_option linter.style.haveILetI false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

open Classical in
theorem h2q3kc_count_card {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) :
    letI := D.fin
    letI := D.ord
    Nat.card {β : D.I → Option (Bool × Bool) // AlignedBaseWithinCaps D.sites D.cap β} =
      D.count := by
  letI := D.fin
  letI := D.ord
  have := Nat.card_congr (alignedCappedBaseOffsetRank D.sites D.cap (alignedBlockOffsets _) rfl)
  rw [this, Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

open Classical in
theorem h2q3kc_count_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) :
    D.count ≤ 5^(@Fintype.card D.I D.fin) := by
  letI := D.fin
  letI := D.ord
  rw [← h2q3kc_count_card D]
  calc _ ≤ Nat.card (D.I → Option (Bool × Bool)) := Finite.card_subtype_le _
    _ = _ := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_option, Fintype.card_prod]
      simp

open Classical in
theorem h2q3kc_count_pos {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) :
    1 ≤ D.count := by
  letI := D.fin
  letI := D.ord
  rw [← h2q3kc_count_card D]
  have : Nonempty {β : D.I → Option (Bool × Bool) // AlignedBaseWithinCaps D.sites D.cap β} :=
    ⟨⟨fun _ => some (false,false), by intro group; simp⟩⟩
  have : Finite {β : D.I → Option (Bool × Bool) // AlignedBaseWithinCaps D.sites D.cap β} := inferInstance
  exact Nat.card_pos

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK5Obs` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F5 `driver`: the `obs` call of one column
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

section

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {P : Program} {d : ℕ}

theorem k5Obs_then (o : H2Q3KObj x hp) {σ : State} {r : Set ℤ} {μ₁ : ℕ → ℤ} {r₁ : Set ℤ}
    {colv : ℕ → ℕ → ℤ} {k ctx c1 : ℕ} {A : H2Q3KAddr}
    (hObs : H2Q3KObsSpec Q ps c1 A P) (hS : Std lim) (hd : d+32 ≤ lim.depth)
    (hfc : o.fr₀+h2Q3KFillCells o.D ≤ lim.space) (hW : ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word)
    (hC : K5Ctx Q ps lim hn source plan b hb o μ₁ r₁)
    (hI : K5Inv (K5L o) colv μ₁ r₁ k σ.mem r) (hR : K5RF (k5E o ctx) σ)
    (z : Fin (h2QReqs x hp)) (g40 : σ.loc 40 = (z.val : ℤ)) {s : Stmt} {T : ℕ}
    {Q' : State → Set ℤ → Prop} (hT : 6+c1*(h2Q3KY o.D) ≤ T)
    (h : ∀ σ' r', (∀ i, i ≤ 40 → σ'.loc i = σ.loc i) → K5Inv (K5L o) colv μ₁ r₁ k σ'.mem r' →
      (∀ j : Fin o.D.count, σ'.mem ((K5L o).values+j.val) =
        h2Q3DObs hn source plan b hb o.D.position z (h2Q3KLeaf o.D j)) →
      oracleLightDenseSpan r' ((K5L o).values : ℤ) (o.D.count : ℤ) →
      IEnds lim P d s σ' r' (T-(6+c1*(h2Q3KY o.D))) Q') :
    IEnds lim P d (.call A.obs [v 1, v 40, v 23, v 28] 41 ;; s) σ r T Q' := by
  have hTop := K5L_top o hfc
  have hRec := hC.rec_at hI.keep hI.live
  have hsw := hS.space_le
  have hw : ∀ n : ℕ, n ≤ (K5L o).top → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn.trans hTop) hsw
  obtain ⟨-, -, -, -, -, hval, hlk, -, -, -, -, -, -, -, -, hcw, -⟩ := (K5L o).le_top
  have hfr : o.fr₀ ≤ (K5L o).values := by k5u; omega
  have hvc : (K5L o).values+o.D.count ≤ (K5L o).cw := by k5u; omega
  have hws : (K5L o).cw+(3*h2Q3KColWs o.D+2*o.D.count) ≤ lim.space := by
    have := hTop; rw [K5Lay.top_eq, K5L_colws, K5L_count] at this; omega
  have hIM := hObs lim (d+1) hn source plan b hb σ.mem r o z (K5L o).values (K5L o).cw hRec hS
    (by omega) hfr hvc hws hW
  refine IEnds.callI hIM ?_ (by omega) (by simp [Expr.cost]; omega) ?_
  · exact List.Forall₂.cons (IPR.var hR.g1) (List.Forall₂.cons (IPR.var g40)
      (List.Forall₂.cons (IPR.var hR.g23) (List.Forall₂.cons (IPR.var hR.g28) List.Forall₂.nil)))
  · intro ret μ' r' ⟨hSO, hL, hdn, hv⟩ σ' h41 hl hm
    refine h σ' r' (fun i hi => hl i (by omega)) ?_ ?_ ?_
    · refine hI.of_same (fun y hy => ?_) hL
      rw [hm]
      refine hSO y ⟨?_, ?_⟩ <;> rcases hy with hy | ⟨hy1, hy2⟩ <;> k5u <;> omega
    · intro j; rw [hm]; exact hv j
    · exact hdn
  
end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK5Store` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F5 `driver`: the `store` call of one column
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

section

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {P : Program} {d : ℕ}

theorem k5Store_last (o : H2Q3KObj x hp) {σ : State} {r : Set ℤ} {μ₁ : ℕ → ℤ} {r₁ : Set ℤ}
    {colv : ℕ → ℕ → ℤ} {k t c ctx c4 : ℕ} {A : H2Q3KAddr}
    (hSt : H2Q3KStoreSpec c4 A P) (hS : Std lim) (hd : d+32 ≤ lim.depth)
    (hfc : o.fr₀+h2Q3KFillCells o.D ≤ lim.space)
    (hI : K5Inv (K5L o) colv μ₁ r₁ k σ.mem r) (ht : t < o.D.tags) (hc : c < o.D.cols)
    (hk : k = t*o.D.cols+c) (hcur : K5Cur (k5E o ctx) c (t*o.D.cols)
      ((K5L o).bank+t*(o.D.cols*o.D.count)) σ)
    (hv : ∀ i < o.D.count, σ.mem ((K5L o).src+i) = colv k i)
    (hbd : ∀ i < o.D.count, |σ.mem ((K5L o).src+i)| ≤ lim.word)
    (hdn : oracleLightDenseSpan r ((K5L o).src : ℤ) (o.D.count : ℤ)) {T : ℕ}
    (hT : 8+c4*(o.D.count+1) ≤ T) :
    IEnds lim P d (.call A.store [v 7, v 29, v 39 +' v 37, v 11] 41) σ r T fun σ' r' =>
      K5Cur (k5E o ctx) c (t*o.D.cols) ((K5L o).bank+t*(o.D.cols*o.D.count)) σ' ∧
      K5Inv (K5L o) colv μ₁ r₁ (k+1) σ'.mem r' ∧ (∀ y, y ≠ 41 → σ'.loc y = σ.loc y) := by
  have hTop := K5L_top o hfc
  have hsw := hS.space_le
  have hw : ∀ n : ℕ, n ≤ (K5L o).top → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn.trans hTop) hsw
  obtain ⟨hR, g37, g38, g39⟩ := hcur
  have hV := K5Lay.V_eq (K5L o)
  rw [K5L_tags, K5L_cols, K5L_count] at hV
  have hcell : (t+1)*(o.D.cols*o.D.count) ≤ o.D.tags*(o.D.cols*o.D.count) :=
    Nat.mul_le_mul_right _ ht
  have hcc : o.D.count*o.D.cols = o.D.cols*o.D.count := Nat.mul_comm _ _
  have e1 : (t+1)*(o.D.cols*o.D.count) = t*(o.D.cols*o.D.count)+o.D.cols*o.D.count := by ring
  have hcnt := h2q3kc_count_pos o.D
  have hcc1 : o.D.cols ≤ o.D.cols*o.D.count := Nat.le_mul_of_pos_right _ hcnt
  have hbV : (K5L o).bank+(K5L o).V ≤ (K5L o).top := by k5u; omega
  have hdstV : (K5L o).bank+t*(o.D.cols*o.D.count)+o.D.count*o.D.cols ≤ (K5L o).bank+(K5L o).V := by
    rw [hV]; omega
  have hm : o.D.count*(h2QSites x hp+1) = o.D.count*h2QSites x hp+o.D.count := by ring
  have hsrc : (K5L o).src+o.D.count ≤ (K5L o).top := by k5u; omega
  have hVd : (K5L o).bank+(K5L o).V ≤ (K5L o).src := by k5u; omega
  have hIM := hSt lim (d+1) o.D.count (K5L o).src ((K5L o).bank+t*(o.D.cols*o.D.count)) o.D.cols c
    σ.mem r hS hc (by omega) (hsrc.trans hTop)
    (hdstV.trans (hbV.trans hTop)) (Or.inr (by omega)) hbd hdn
  have hcw : ((K5L o).bank+t*(o.D.cols*o.D.count)+c : ℕ) ≤ (K5L o).top := by omega
  have hargs : List.Forall₂ (IPR lim σ r) [v 7, v 29, v 39 +' v 37, v 11]
      [(o.D.count : ℤ), ((K5L o).src : ℤ), (((K5L o).bank+t*(o.D.cols*o.D.count)+c : ℕ) : ℤ),
        (o.D.cols : ℤ)] :=
    List.Forall₂.cons (IPR.var hR.g7) (List.Forall₂.cons (IPR.var hR.g29) (List.Forall₂.cons
      (IPR.addN (za := (K5L o).bank+t*(o.D.cols*o.D.count)) (zb := c) (IPR.var g39) (IPR.var g37)
        (hw _ hcw)) (List.Forall₂.cons (IPR.var hR.g11) List.Forall₂.nil)))
  obtain ⟨ha1, ha2, ha3⟩ := IPR.args hargs
  refine IEnds.call hIM ha1 ha2 ha3 (by omega) (by simp [Expr.cost]; omega) ?_
  intro ret μ' r' ⟨hL, hnew, hlive, hfr⟩
  refine ⟨⟨hR.mono (fun i hi => by simp [Function.update_apply]; omega), ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [Function.update_apply, g37]
  · simp [Function.update_apply, g38]
  · simp [Function.update_apply, g39]
  · refine hI.step ht hc hk (fun y hy => hfr y (fun i hi he => hy i hi (by
      rw [he]; simp only [K5L_cols, K5L_count]; ring))) (fun i hi => ?_) hL
    simp only [K5L_cols, K5L_count]
    have := hnew i hi
    rw [show (K5L o).bank+t*(o.D.cols*o.D.count)+o.D.cols*i+c =
      (K5L o).bank+t*(o.D.cols*o.D.count)+i*o.D.cols+c by ring]
    rw [hk] at *
    exact this.trans (hv i hi)
  · intro y hy; simp [Function.update_apply, hy]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankMSeed` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill: the seed bounds (`h2q3km_*`)
-/

set_option linter.style.haveILetI false
set_option exponentiation.threshold 6000
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3km_Q_le (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hpn : x.p ≤ x.n)
    (hsp : (x.s*x.p)^4 ≤ x.n) : (x.s+1)*(x.p+1) ≤ 4*(x.n+1) := by
  rcases Nat.eq_zero_or_pos x.s with h0 | hs
  · rw [h0]; omega
  · have hsp1 : 1 ≤ x.s*x.p := Nat.mul_pos hs hp
    have h4 : x.s*x.p ≤ x.n := le_trans (Nat.le_self_pow (by norm_num) _) hsp
    have : x.s ≤ x.s*x.p := Nat.le_mul_of_pos_right _ hp
    nlinarith

/-- `2^(k·sites+c) ≤ h2Q3KW`. -/
theorem h2q3km_pow_le_W (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hpn : x.p ≤ x.n)
    (hsp : (x.s*x.p)^4 ≤ x.n) (k c : ℕ) (hk : k ≤ 50) (hc : c ≤ 400) :
    2^(k*h2QSites x hp+c) ≤ h2Q3KW x := by
  have h2 := h2Q3S_two_sites x hp
  have hQ := h2q3km_Q_le x hp hpn hsp
  have h7 : (2^(h2QSites x hp))^k ≤ (2^48*((x.s+1)*(x.p+1))^12)^k := Nat.pow_le_pow_left h2 _
  have h8 : ((x.s+1)*(x.p+1))^(12*k) ≤ (4*(x.n+1))^(12*k) := Nat.pow_le_pow_left hQ _
  have e1 : 2^(k*h2QSites x hp+c) = 2^c*(2^(h2QSites x hp))^k := by
    rw [← pow_mul, ← pow_add]; ring_nf
  have e2 : (2^48*((x.s+1)*(x.p+1))^12)^k = 2^(48*k)*((x.s+1)*(x.p+1))^(12*k) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  have e3 : (4*(x.n+1))^(12*k) = 2^(24*k)*(x.n+1)^(12*k) := by
    rw [mul_pow, show (4:ℕ) = 2^2 by norm_num, ← pow_mul]; ring_nf
  unfold h2Q3KW
  rw [h2q3kw_W_eq, e1]
  calc 2^c*(2^(h2QSites x hp))^k ≤ 2^c*(2^(48*k)*(2^(24*k)*(x.n+1)^(12*k))) := by
        refine Nat.mul_le_mul_left _ (h7.trans ?_)
        rw [e2]; refine Nat.mul_le_mul_left _ (h8.trans ?_); rw [e3]
    _ = 2^(c+72*k)*(x.n+1)^(12*k) := by ring
    _ ≤ 2^4096*(x.n+1)^4096 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
          (Nat.pow_le_pow_right (by omega) (by omega))

/-- The observation of any request is bounded by `2^(14·(mid+outer))`. -/
theorem h2q3km_obs_abs {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) {I : Type}
    (position : (Fin (mid x hp+outer x hp) ⊕ Fin (mid x hp+outer x hp)) ≃ I)
    (z : Fin (h2QReqs x hp)) (w : I → Option (Bool × Bool)) :
    |h2Q3DObs hn source plan b hb position z w| ≤ 2^(14*(mid x hp+outer x hp)) := by
  have hout : outer x hp ≤ mid x hp+outer x hp := by omega
  have hBd' : ∀ (r : Bool) u, |h2Q3KOp hn source plan b hb z r u| ≤
      ((2^(mid x hp+outer x hp)*2^(outer x hp) : ℕ) : ℤ) := by
    intro r u
    have := h2q3kw_op_abs hn source plan b hb z r u
    exact_mod_cast this
  have hd : ∀ r : Bool, |(if r then highWalshRightDictionary (h2Q3KOp hn source plan b hb z r) (w ∘ position)
      else highWalshLeftDictionary (h2Q3KOp hn source plan b hb z r) (w ∘ position))| ≤
      ((12^(mid x hp+outer x hp)*2^(mid x hp+outer x hp)*(2^(mid x hp+outer x hp)*2^(outer x hp)) : ℕ) : ℤ) := by
    intro r
    have := h2q3kw_dict_abs (L := mid x hp+outer x hp) (h2Q3KOp hn source plan b hb z r)
      ((2^(mid x hp+outer x hp)*2^(outer x hp) : ℕ) : ℤ) (hBd' r) (w ∘ position)
    cases r
    · simpa using this.1
    · simpa using this.2
  have hnat : 12^(mid x hp+outer x hp)*2^(mid x hp+outer x hp)*(2^(mid x hp+outer x hp)*2^(outer x hp)) ≤ 2^(7*(mid x hp+outer x hp)) := by
    have b1 : 12^(mid x hp+outer x hp) ≤ 2^(4*(mid x hp+outer x hp)) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
    calc 12^(mid x hp+outer x hp)*2^(mid x hp+outer x hp)*(2^(mid x hp+outer x hp)*2^(outer x hp)) ≤ 2^(4*(mid x hp+outer x hp))*2^(mid x hp+outer x hp)*(2^(mid x hp+outer x hp)*2^(mid x hp+outer x hp)) := by
          apply Nat.mul_le_mul (Nat.mul_le_mul b1 le_rfl)
          exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right (by norm_num) hout)
      _ = 2^(7*(mid x hp+outer x hp)) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
  have hz : (((12^(mid x hp+outer x hp)*2^(mid x hp+outer x hp)*(2^(mid x hp+outer x hp)*2^(outer x hp)) : ℕ) : ℤ)) ≤ 2^(7*(mid x hp+outer x hp)) := by exact_mod_cast hnat
  have h1 := (hd false).trans hz
  have h2 := (hd true).trans hz
  have e : h2Q3DObs hn source plan b hb position z w =
      (highWalshLeftDictionary (h2Q3KOp hn source plan b hb z false) (w ∘ position)) *
    highWalshRightDictionary (h2Q3KOp hn source plan b hb z true) (w ∘ position) := by
    unfold h2Q3DObs OraclePackedLayout.h2AObserve h2Q3KOp h2Q3KOps
    rfl
  rw [e]
  rw [abs_mul]
  simp only [Bool.false_eq_true, ite_false, ite_true] at h1 h2
  calc _ ≤ (2:ℤ)^(7*(mid x hp+outer x hp))*2^(7*(mid x hp+outer x hp)) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = 2^(14*(mid x hp+outer x hp)) := by rw [← pow_add]; ring_nf

theorem h2q3km_lcm_le (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    Nat.lcmUpto (2*mid x hp) ≤ 2^(20*(mid x hp+outer x hp)) :=
  (walshRedistribution_lcm_le _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- (lcm word bound) `lcmUpto(2·mid)·|obs| ≤ h2Q3KW`. -/
theorem h2q3km_lcm_obs {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (hpn : x.p ≤ x.n) (hsp : (x.s*x.p)^4 ≤ x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) {I : Type}
    (position : (Fin (mid x hp+outer x hp) ⊕ Fin (mid x hp+outer x hp)) ≃ I)
    (z : Fin (h2QReqs x hp)) (w : I → Option (Bool × Bool)) :
    ((Nat.lcmUpto (2*mid x hp) : ℕ) : ℤ)*|h2Q3DObs hn source plan b hb position z w| ≤
      ((h2Q3KW x : ℕ) : ℤ) := by
  have h1 := h2q3km_obs_abs hn source plan b hb position z w
  have h2 : ((Nat.lcmUpto (2*mid x hp) : ℕ) : ℤ) ≤ 2^(20*(mid x hp+outer x hp)) := by
    exact_mod_cast h2q3km_lcm_le x hp
  have hW := h2q3km_pow_le_W x hp hpn hsp 17 0 (by norm_num) (by norm_num)
  have hS : h2QSites x hp = (mid x hp+outer x hp)+(mid x hp+outer x hp) := rfl
  have hW' : ((2^(34*(mid x hp+outer x hp)) : ℕ) : ℤ) ≤ ((h2Q3KW x : ℕ) : ℤ) := by
    refine Nat.cast_le.mpr (le_trans (Nat.pow_le_pow_right (by norm_num) ?_) hW)
    omega
  calc _ ≤ (2:ℤ)^(20*(mid x hp+outer x hp))*2^(14*(mid x hp+outer x hp)) :=
        mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
    _ = ((2^(34*(mid x hp+outer x hp)) : ℕ) : ℤ) := by push_cast; rw [← pow_add]; ring_nf
    _ ≤ _ := hW'

/-- (seed word bound) Every seed is at most `B = 2^(34·(mid+outer))`, and `5^sites·B ≤ W`. -/
theorem h2q3km_seed {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (hpn : x.p ≤ x.n) (hsp : (x.s*x.p)^4 ≤ x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) :
    (∀ (D : H2ADict x hp) (z : Fin (h2QReqs x hp)) (w : D.I → Option (Bool × Bool)),
      |h2Q3KSeed D hn source plan b hb z w| ≤ ((2^(34*(mid x hp+outer x hp)) : ℕ) : ℤ)) ∧
    (5^(h2QSites x hp)*2^(34*(mid x hp+outer x hp)) : ℕ) ≤ h2Q3KW x := by
  have hS : h2QSites x hp = (mid x hp+outer x hp)+(mid x hp+outer x hp) := rfl
  constructor
  · intro D z w
    have h1 := h2q3km_obs_abs hn source plan b hb D.position z w
    have h2 : ((Nat.lcmUpto (2*mid x hp) : ℕ) : ℤ) ≤ 2^(20*(mid x hp+outer x hp)) := by
      exact_mod_cast h2q3km_lcm_le x hp
    unfold h2Q3KSeed OraclePackedLayout.h2ASeed alignedSharedScaledRedistributionSeed
    dsimp only
    split_ifs
    · rw [abs_mul]
      have h3 : ∀ m : ℕ, (((Nat.lcmUpto (2*mid x hp)) / m : ℕ) : ℤ) ≤
          ((Nat.lcmUpto (2*mid x hp) : ℕ) : ℤ) := fun m => by
        exact_mod_cast Nat.div_le_self _ _
      calc _ ≤ ((Nat.lcmUpto (2*mid x hp) : ℕ) : ℤ) * 2^(14*(mid x hp+outer x hp)) := by
            refine mul_le_mul ?_ h1 (abs_nonneg _) (by positivity)
            rw [Nat.abs_cast]; exact h3 _
        _ ≤ (2:ℤ)^(20*(mid x hp+outer x hp))*2^(14*(mid x hp+outer x hp)) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = _ := by push_cast; rw [← pow_add]; ring_nf
    · simp
  · have hW := h2q3km_pow_le_W x hp hpn hsp 20 0 (by norm_num) (by norm_num)
    calc 5^(h2QSites x hp)*2^(34*(mid x hp+outer x hp)) ≤ 2^(3*h2QSites x hp)*2^(17*h2QSites x hp) := by
          refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (by norm_num) (by omega))
          rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
      _ = 2^(20*h2QSites x hp+0) := by rw [← pow_add]; ring_nf
      _ ≤ _ := hW

/-- `(2n)^132 ≤ h2Q3KW`. -/
theorem h2q3km_two_n (x : OracleInst) : (2*x.n)^132 ≤ h2Q3KW x := by
  unfold h2Q3KW
  rw [h2q3kw_W_eq, mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by norm_num))
    (le_trans (Nat.pow_le_pow_left (Nat.le_succ _) _) (Nat.pow_le_pow_right (by omega) (by norm_num)))

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK5Math` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F5 `driver`: small number facts for the `szeta` call
-/

set_option linter.style.haveILetI false
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- `H = 2·mid ≤ 6(log₂ n + 1)`. -/
theorem k5_Hlog (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hs : 1 ≤ x.s)
    (hsp : (x.s*x.p)^4 ≤ x.n) : 2*mid x hp ≤ 6*(Nat.log 2 x.n+1) := by
  have hm : 1 ≤ x.s*x.p := Nat.mul_pos hs hp
  have hmn : x.s*x.p ≤ x.n := le_trans (Nat.le_self_pow (by norm_num) _) hsp
  have hn0 : x.n ≠ 0 := by omega
  have h1 : x.n < 2^(Nat.log 2 x.n+1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : 2^(Nat.log 2 x.n+1) ≤ 4^(Nat.log 2 x.n+1) :=
    Nat.pow_le_pow_left (by norm_num) _
  have h3 : mid x hp ≤ Nat.log 2 x.n+1 := by
    show Nat.clog 4 (x.s*x.p) ≤ _
    rw [Nat.clog_le_iff_le_pow (by norm_num)]
    omega
  omega

/-- `log₂ (2^(10H)+1) = 10H` for `0 < H`. -/
theorem k5_log10 {H : ℕ} (hH : 0 < H) : Nat.log 2 (2^(10*H)+1) = 10*H := by
  have h1 : 2^1 ≤ 2^(10*H) := Nat.pow_le_pow_right (by norm_num) (by omega)
  apply Nat.log_eq_of_pow_le_of_lt_pow (by omega)
  rw [pow_succ]; omega

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankMCell` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill: `h2Q3K_cellCap`
-/

set_option linter.style.haveILetI false
set_option exponentiation.threshold 6000
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

open Classical in
theorem h2q3km_cellCap {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (hpn : x.p ≤ x.n)
    (hsp : (x.s*x.p)^4 ≤ x.n) (hI : @Fintype.card D.I D.fin = h2QSites x hp)
    (z : Fin (h2QReqs x hp)) (j : Fin D.count) :
    (D.count+1)*((h2Q3KZeta D hn source plan b hb z j).natAbs+1) ≤
      polyBound h2Q3ValK h2Q3ValK [x.n] := by
  letI := D.fin
  letI := D.ord
  obtain ⟨hseed, -⟩ := h2q3km_seed hn hpn hsp source plan b hb
  set S := h2QSites x hp with hSdef
  set B : ℕ := 2^(34*(mid x hp+outer x hp)) with hB
  have hB1 : 1 ≤ B := Nat.one_le_two_pow
  have hcnt : D.count ≤ 5^S := hI ▸ h2q3kc_count_le D
  have hz : |h2Q3KZeta D hn source plan b hb z j| ≤ ((5^S*B : ℕ) : ℤ) := by
    unfold h2Q3KZeta
    have e := alignedCappedZetaTable_correct D.sites D.cap (h2Q3KSeed D hn source plan b hb z) j
    dsimp only at e
    erw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _u ∈ Finset.univ.filter (AlignedDescends _), ((B : ℕ) : ℤ) :=
          Finset.sum_le_sum fun u _ => hseed D z u
      _ ≤ ((5^S*B : ℕ) : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hc : (Finset.univ.filter (AlignedDescends ((alignedCappedBaseOffsetRank D.sites D.cap
              (alignedBlockOffsets _) rfl).symm j).val)).card ≤ 5^S := by
            refine (Finset.card_filter_le _ _).trans ?_
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_prod, hI]
            simp
          push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc : ((Finset.univ.filter (AlignedDescends ((alignedCappedBaseOffsetRank D.sites D.cap (alignedBlockOffsets _) rfl).symm j).val)).card : ℤ) ≤ 5^S) (by positivity)
  have hna : (h2Q3KZeta D hn source plan b hb z j).natAbs ≤ 5^S*B := by
    have := hz
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this
  have hW := h2q3km_pow_le_W x hp hpn hsp 22 2 (by norm_num) (by norm_num)
  have h5 : 1 ≤ 5^S := Nat.one_le_pow _ _ (by norm_num)
  have hBS : B ≤ 2^(17*S) := Nat.pow_le_pow_right (by norm_num) (by
    have : S = (mid x hp+outer x hp)+(mid x hp+outer x hp) := rfl
    omega)
  have h25 : 5^S*5^S ≤ 2^(5*S) := by
    rw [← mul_pow, pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  have hW2 : (D.count+1)*((h2Q3KZeta D hn source plan b hb z j).natAbs+1) ≤ 2^(22*S+2) := by
    calc _ ≤ (5^S+1)*(5^S*B+1) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (2*5^S)*(2*(5^S*B)) := Nat.mul_le_mul (by omega) (by nlinarith)
      _ = 4*((5^S*5^S)*B) := by ring
      _ ≤ 4*(2^(5*S)*2^(17*S)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h25 hBS)
      _ = 2^(22*S+2) := by
        rw [← pow_add]; ring
  exact hW2.trans hW

theorem h2Q3K_cellCap_done : type_of% @h2Q3K_cellCap := @h2q3km_cellCap

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK5Sz` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F5 `driver`: the `szeta` call of one column
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

section

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {P : Program} {d : ℕ}

theorem k5_five_le (c S : ℕ) : 5*c ≤ 64*(c+1)*(S+8)^2+4096*(S+8)^2 := by
  have : 1 ≤ (S+8)^2 := Nat.one_le_pow _ _ (by omega)
  nlinarith

open Classical in
theorem k5Sz_then (o : H2Q3KObj x hp) {σ : State} {r : Set ℤ} {μ₁ : ℕ → ℤ} {r₁ : Set ℤ}
    {colv : ℕ → ℕ → ℤ} {k t c ctx c3 : ℕ} {A : H2Q3KAddr}
    (hSz : H2Q3KSzetaSpec c3 A P) (hS : Std lim) (hd : d+32 ≤ lim.depth)
    (hfc : o.fr₀+h2Q3KFillCells o.D ≤ lim.space) (hW : ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word)
    (hC : K5Ctx Q ps lim hn source plan b hb o μ₁ r₁)
    (hI : K5Inv (K5L o) colv μ₁ r₁ k σ.mem r) (hcur : K5Cur (k5E o ctx) c (t*o.D.cols)
      ((K5L o).bank+t*(o.D.cols*o.D.count)) σ)
    (z : Fin (h2QReqs x hp))
    (hov : ∀ j : Fin o.D.count, σ.mem ((K5L o).values+j.val) =
        h2Q3DObs hn source plan b hb o.D.position z (h2Q3KLeaf o.D j))
    (hod : oracleLightDenseSpan r ((K5L o).values : ℤ) (o.D.count : ℤ)) {s : Stmt} {T : ℕ}
    {Q' : State → Set ℤ → Prop}
    (hT : 15+c3*((o.D.count+1)*(h2QSites x hp+2*mid x hp+1)^4) ≤ T)
    (h : ∀ σ' r', K5Cur (k5E o ctx) c (t*o.D.cols) ((K5L o).bank+t*(o.D.cols*o.D.count)) σ' →
      K5Inv (K5L o) colv μ₁ r₁ k σ'.mem r' → (∀ y, y ≠ 41 → σ'.loc y = σ.loc y) →
      (∀ i : Fin o.D.count, σ'.mem ((K5L o).src+i.val) = h2Q3KZeta o.D hn source plan b hb z i) →
      oracleLightDenseSpan r' ((K5L o).src : ℤ) (o.D.count : ℤ) →
      IEnds lim P d s σ' r' (T-(15+c3*((o.D.count+1)*(h2QSites x hp+2*mid x hp+1)^4))) Q') :
    IEnds lim P d (.call A.szeta [v 17, v 6, v 30, v 26, v 25, v 7, v 5, v 23, v 9, v 16, v 27,
      v 15, v 24] 41 ;; s) σ r T Q' := by
  letI := o.D.fin
  letI := o.D.ord
  obtain ⟨hR, g37, g38, g39⟩ := hcur
  have hTop := K5L_top o hfc
  have hRec := hC.rec_at hI.keep hI.live
  have hsw := hS.space_le
  obtain ⟨hs1, hpn, hsp⟩ := h2q3kw_of_rec hRec
  obtain ⟨hmid, hanc⟩ := H2Q3KObj.anchor_le_two_mid hRec
  obtain ⟨-, hden0, -, hr0fr, hWd, -, hStat⟩ := hRec
  obtain ⟨hsegW, hdW, hfr1, hrW, hRed, hDN, hDF, hCol, hvol, hPack⟩ := hWd
  obtain ⟨hordle, hordd, hordv, -, -, -, hpowle, hpowd, hpowS⟩ := hStat
  obtain ⟨hH, hB⟩ := h2Q3K_queryCounts o.D z
  have hcnt : (∑ code, alignedMaskBlockSize o.D.sites o.D.cap code) = o.D.count := rfl
  have hpass : (Finset.univ.sort (fun a b : o.D.I => a ≤ b)).reverse.length = h2QSites x hp := by
    simp [hC.hcard]
  have hcut : o.D.anchor ≤ selectorLowFullFoldCutoff (mid x hp) := hDF.2.1
  have hbits : walshRedistributionWeightBits (2*mid x hp) = 10*(2*mid x hp)+3 := rfl
  have hw : ∀ n : ℕ, n ≤ (K5L o).top → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn.trans hTop) hsw
  have e1 : o.D.count*(h2QSites x hp+1) = o.D.count*h2QSites x hp+o.D.count := by ring
  have e2 : 5*o.D.count*h2QSites x hp = 5*(o.D.count*h2QSites x hp) := by ring
  have hlog := k5_log10 (H := 2*mid x hp) (by omega)
  have hHl := k5_Hlog x hp hs1 hsp
  have hcutle := h2Q3_cutoff_le_two_mid hmid
  obtain ⟨hB0, hBW⟩ := h2q3km_seed hn hpn hsp source plan b hb
  have h2n := h2q3km_two_n x
  have hlcm := h2q3km_lcm_obs hn hpn hsp source plan b hb o.D.position z
  have hobs := h2q3km_obs_abs hn source plan b hb o.D.position z
  have hz0 : (K5L o).fr0 + 6 ≤ (K5L o).zc := by k5u; omega
  have hLe := (K5L o).le_top
  have hPow : o.powT+(10*(2*mid x hp)+3) ≤ (K5L o).scratch := by k5u; omega
  refine IEnds.callI (hSz lim (d+1) o.D.sites o.D.cap (o.D.query z)
    (h2Q3DObs hn source plan b hb o.D.position z) (2^(34*(mid x hp+outer x hp)) : ℕ) x.n
    o.powT (K5L o).scratch (K5L o).wb o.ordT (K5L o).values
    (selectorLowFullFoldCutoff (mid x hp)) o.D.anchor (K5L o).dst (K5L o).lk (K5L o).zc σ.mem r
    ?g1 ?g2 ?g3 ?g4 ?g5 ?g6 ?g7 ?g8 ?g9 ?g10 ?g11 ?g12 ?g13 ?g14 ?g15 ?g16 ?g17 ?g18 ?g19 ?g20
    ?g21 ?g22 ?g23 ?g24 ?g25 ?g26 ?g27 ?g28 ?g29 ?g30 ?g31 ?g32 ?g33 ?g34 ?g35 ?g36 ?g37 ?g38
    ?g39 ?g40) ?ga ?gd ?gc ?gk
  all_goals (try simp only [hH, hB, hcnt, hpass])
  have hpl : o.powT+(10*(2*mid x hp)+3) ≤ o.r₀ := by rw [← hbits]; exact hpowle
  have hmw : ∀ n : ℕ, n ≤ (K5L o).top → (n : ℤ) ≤ lim.word := hw
  have h5c : 5*o.D.count ≤ (K5L o).colws := k5_five_le _ _
  have hcp := (K5L o).colws_pos
  case g1 => exact hn
  case g2 => exact hHl
  case g3 => omega
  case g4 => rw [hlog]; k5u; omega
  case g5 => rw [hbits]; k5u; omega
  case g6 => k5u; omega
  case g7 => exact Or.inr (by k5u; omega)
  case g8 => exact hsw
  case g9 => exact_mod_cast le_trans (by exact_mod_cast h2n) hW
  case g10 => exact hpowS
  case g11 => exact hcut
  case g12 => exact hanc
  case g13 => exact le_trans (by exact_mod_cast hcutle) (hw (2*mid x hp) (by k5u; omega))
  case g14 => k5u; omega
  case g15 => k5u; omega
  case g16 => k5u; omega
  case g17 => exact Or.inl (by k5u; omega)
  case g18 => exact Or.inl (by k5u; omega)
  case g19 => exact Or.inr (by k5u; omega)
  case g20 => exact Or.inr (by k5u; omega)
  case g21 => exact Or.inr (by k5u; omega)
  case g22 => exact Or.inr (by rw [hbits] at *; k5u; omega)
  case g23 =>
    intro j
    have hl1 : (1 : ℤ) ≤ (Nat.lcmUpto (2*mid x hp) : ℕ) := by exact_mod_cast Nat.lcmUpto_pos _
    have hlc := hlcm (h2Q3KLeaf o.D j)
    have hab := abs_nonneg (h2Q3DObs hn source plan b hb o.D.position z (h2Q3KLeaf o.D j))
    refine ⟨hordv j, hov j, ?_, le_trans hlc hW⟩
    exact le_trans (le_mul_of_one_le_left hab hl1) (le_trans hlc hW)
  case g24 => k5u; omega
  case g25 => k5u; omega
  case g26 => exact Or.inr (by k5u; omega)
  case g27 => exact Or.inl (by k5u; omega)
  case g28 => exact hw _ (by k5u; omega)
  case g29 => exact hw _ (by k5u; omega)
  case g30 => exact hw _ (by k5u; omega)
  case g31 => positivity
  case g32 => exact_mod_cast le_trans (Nat.cast_le.2 hBW) hW
  case g33 =>
    have hz := hC.zc_at hI.keep hI.live
    exact ⟨by k5u; omega, Or.inl (by k5u; omega), Or.inl (by k5u; omega), hz.1⟩
  case g34 => exact fun i => hB0 o.D z _
  case g35 => exact fun k hk i j => hC.links_at hI.keep k (by rw [hpass]; exact hk) i j
  case g36 => exact hpowd
  case g37 => exact hordd
  case g38 => exact hod
  case g39 => exact h2q3_dense_mono hI.live hC.dl
  case g40 => exact (hC.zc_at hI.keep hI.live).2
  case gd => omega
  case gc => simp [Expr.cost]; omega
  case ga =>
    exact List.Forall₂.cons (IPR.var hR.g17) (List.Forall₂.cons (IPR.var hR.g6)
      (List.Forall₂.cons (IPR.var hR.g30) (List.Forall₂.cons (IPR.var hR.g26)
      (List.Forall₂.cons (IPR.var hR.g25) (List.Forall₂.cons (IPR.var hR.g7)
      (List.Forall₂.cons (IPR.var hR.g5) (List.Forall₂.cons (IPR.var hR.g23)
      (List.Forall₂.cons (IPR.var hR.g9) (List.Forall₂.cons (IPR.var hR.g16)
      (List.Forall₂.cons (IPR.var hR.g27) (List.Forall₂.cons (IPR.var hR.g15)
      (List.Forall₂.cons (IPR.var hR.g24) List.Forall₂.nil))))))))))))
  case gk =>
    have hc15 : (List.map Expr.cost [v 17, v 6, v 30, v 26, v 25, v 7, v 5, v 23, v 9, v 16, v 27, v 15, v 24]).sum + 2 = 15 := by simp [Expr.cost]
    rw [hc15]
    intro ret μ' r' ⟨hL, hdn, hv, hSO⟩ σ' h41 hl hm
    refine h σ' r' (K5Cur.mono ⟨hR, g37, g38, g39⟩ (fun i hi => hl i (by omega))) ?_ hl ?_ ?_
    · refine hI.of_same (fun y hy => ?_) hL
      rw [hm]
      refine hSO y ?_ (Or.inl ?_) (Or.inl ?_) <;> rcases hy with hy | ⟨hy1, hy2⟩ <;> k5u <;> omega
    · intro i; rw [hm]; exact hv i
    · exact hdn

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK5Col` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F5 `driver`: one column of the bank
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

section

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {P : Program} {d : ℕ}

theorem k5Col_zero {o : H2Q3KObj x hp} (ρ : ℤ) (h : ρ < 0) (i : ℕ) :
    k5Col o.D hn source plan b hb ρ i = 0 := by
  unfold k5Col; rw [dif_neg (by omega)]

theorem k5Col_eq {o : H2Q3KObj x hp} (z : Fin (h2QReqs x hp)) (i : Fin o.D.count) :
    k5Col o.D hn source plan b hb (z.val : ℤ) i.val = h2Q3KZeta o.D hn source plan b hb z i := by
  unfold k5Col; rw [dif_pos ⟨by omega, by simp, i.2⟩]; simp

open Classical in
theorem k5Col_iends (o : H2Q3KObj x hp) {σ : State} {r : Set ℤ} {μ₁ : ℕ → ℤ} {r₁ : Set ℤ}
    {colv : ℕ → ℕ → ℤ} {kk t c ctx c1 c3 c4 : ℕ} {A : H2Q3KAddr}
    (hObs : H2Q3KObsSpec Q ps c1 A P) (hSz : H2Q3KSzetaSpec c3 A P) (hSt : H2Q3KStoreSpec c4 A P)
    (hS : Std lim) (hd : d+32 ≤ lim.depth)
    (hfc : o.fr₀+h2Q3KFillCells o.D ≤ lim.space) (hW : ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word)
    (hC : K5Ctx Q ps lim hn source plan b hb o μ₁ r₁)
    (hcolv : ∀ j i, colv j i = k5Col o.D hn source plan b hb (μ₁ (o.repT+j)) i)
    (hI : K5Inv (K5L o) colv μ₁ r₁ kk σ.mem r) (ht : t < o.D.tags) (hc : c < o.D.cols)
    (hk : kk = t*o.D.cols+c) (hcur : K5Cur (k5E o ctx) c (t*o.D.cols)
      ((K5L o).bank+t*(o.D.cols*o.D.count)) σ) {T : ℕ}
    (hT : 40+c1*(h2Q3KY o.D)+
      c3*((o.D.count+1)*(h2QSites x hp+2*mid x hp+1)^4)+c4*(o.D.count+1) ≤ T) :
    IEnds lim P d (h2q3k5Col A) σ r T fun σ' r' =>
      K5Cur (k5E o ctx) c (t*o.D.cols) ((K5L o).bank+t*(o.D.cols*o.D.count)) σ' ∧
      K5Inv (K5L o) colv μ₁ r₁ (kk+1) σ'.mem r' ∧ σ'.loc 36 = σ.loc 36 := by
  have hTop := K5L_top o hfc
  have hRec := hC.rec_at hI.keep hI.live
  have hsw := hS.space_le
  obtain ⟨hs1, hpn, hsp⟩ := h2q3kw_of_rec hRec
  obtain ⟨-, -, -, hr0fr, -, hRep, -⟩ := hRec
  obtain ⟨hrle, hrd, hrv⟩ := hRep
  obtain ⟨hR, g37, g38, g39⟩ := hcur
  have hcell : t*o.D.cols+c < o.D.tags*o.D.cols := by
    have : (t+1)*o.D.cols ≤ o.D.tags*o.D.cols := Nat.mul_le_mul_right _ ht
    nlinarith
  have hrw : ∀ n : ℕ, n ≤ o.r₀ → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast (hn.trans (by omega : o.r₀ ≤ lim.space))) hsw
  have hr0s : o.r₀ ≤ lim.space := by omega
  have hrep : IPR lim σ r (M (v 4 +' v 38 +' v 37)) (σ.mem (o.repT+t*o.D.cols+c)) := by
    refine IPR.load (z := o.repT+t*o.D.cols+c) ?_ (by omega) rfl ?_
    · exact IPR.addN (za := o.repT+t*o.D.cols) (zb := c)
        (IPR.addN (za := o.repT) (zb := t*o.D.cols) (IPR.var hR.g4) (IPR.var g38) (hrw _ (by omega)))
        (IPR.var g37) (hrw _ (by omega))
    · have := hrd (t*o.D.cols+c) (by omega) (by omega)
      simpa [add_assoc] using this
  have hmk : σ.mem (o.repT+t*o.D.cols+c) = μ₁ (o.repT+kk) := by
    rw [hk, ← add_assoc]
    exact hI.keep _ (fun hh => by k5u; omega) (Or.inl (by k5u; omega))
  refine IEnds.setI (z := σ.mem (o.repT+t*o.D.cols+c)) hrep (by simp [Expr.cost]; omega) ?_
  intro σ1 h40 hl1 hm1
  have hcur1 : K5Cur (k5E o ctx) c (t*o.D.cols) ((K5L o).bank+t*(o.D.cols*o.D.count)) σ1 :=
    K5Cur.mono ⟨hR, g37, g38, g39⟩ (fun i hi => hl1 i (by omega))
  have hI1 : K5Inv (K5L o) colv μ₁ r₁ kk σ1.mem r := by rw [hm1]; exact hI
  have hlt : ICR lim σ1 r (v 40 <' k 0) (σ.mem (o.repT+t*o.D.cols+c) < ((0:ℕ):ℤ)) :=
    ICR.lt (IPR.var h40) (IPR.const (by push_cast; exact le_trans (Int.natCast_nonneg lim.space) hsw))
  refine IEnds.iteL hlt (fun hneg => ?_) (fun hpos => ?_) (by simp [Cond.cost, Expr.cost]; omega)
  · -- no request: the column is zero
    refine IEnds.skip ⟨hcur1, hI1.skip ht hc hk (fun i hi => ?_), hl1 36 (by omega)⟩
    rw [hcolv, ← hmk]
    exact k5Col_zero _ (by exact_mod_cast hneg) i
  · -- a representative
    have hz0 : 0 ≤ σ.mem (o.repT+t*o.D.cols+c) := by simpa using hpos
    obtain ⟨z, hmz⟩ : ∃ z : Fin (h2QReqs x hp), σ.mem (o.repT+t*o.D.cols+c) = (z.val : ℤ) := by
      rcases hrv t ht c hc with ⟨hm, -⟩ | ⟨z, hm, -, -⟩
      · omega
      · exact ⟨z, hm⟩
    have hcz : ∀ j : Fin o.D.count, |h2Q3KZeta o.D hn source plan b hb z j| ≤ lim.word := by
      intro j
      have h1 := h2q3km_cellCap o.D hn source plan b hb hpn hsp hC.hcard z j
      have h2 : (h2Q3KZeta o.D hn source plan b hb z j).natAbs ≤ h2Q3KW x :=
        le_trans (le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos o.D.count))) h1
      rw [Int.abs_eq_natAbs]
      exact le_trans (by exact_mod_cast h2) hW
    have hz40 : σ1.loc 40 = (z.val : ℤ) := by rw [h40, hmz]
    refine k5Obs_then o hObs hS hd hfc hW hC hI1 hcur1.1 z hz40 (by simp [Cond.cost, Expr.cost]; omega) ?_
    intro σ2 r2 hl2 hI2 hov hod
    have hcur2 : K5Cur (k5E o ctx) c (t*o.D.cols) ((K5L o).bank+t*(o.D.cols*o.D.count)) σ2 :=
      K5Cur.mono hcur1 (fun i hi => hl2 i (by omega))
    refine k5Sz_then o hSz hS hd hfc hW hC hI2 hcur2 z hov hod (by simp [Cond.cost, Expr.cost]; omega) ?_
    intro σ3 r3 hcur3 hI3 hl3 hzv hdn3
    have hv' : ∀ i < o.D.count, σ3.mem ((K5L o).src+i) = colv kk i := fun i hi => by
      rw [hzv ⟨i, hi⟩, hcolv, ← hmk, hmz]
      exact (k5Col_eq z ⟨i, hi⟩).symm
    have hbd' : ∀ i < o.D.count, |σ3.mem ((K5L o).src+i)| ≤ lim.word := fun i hi => by
      rw [hzv ⟨i, hi⟩]; exact hcz ⟨i, hi⟩
    exact (k5Store_last o hSt hS hd hfc hI3 ht hc hk hcur3 hv' hbd' hdn3
      (by simp [Cond.cost, Expr.cost]; omega)).mono le_rfl (fun σ4 r4 ⟨h4, h5, h6⟩ =>
        ⟨h4, h5, by rw [h6 36 (by omega), hl3 36 (by omega), hl2 36 (by omega), hl1 36 (by omega)]⟩)

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK5Loop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F5 `driver`: one row and all rows of the bank
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

section

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {P : Program} {d : ℕ}

/-- The cost of one column. -/
def k5TC (o : H2Q3KObj x hp) (c1 c3 c4 : ℕ) : ℕ :=
  40+c1*(h2Q3KY o.D)+
    c3*((o.D.count+1)*(h2QSites x hp+2*mid x hp+1)^4)+c4*(o.D.count+1)

/-- The cost of all rows (nothing is run when there are no columns). -/
def k5RowsT (o : H2Q3KObj x hp) (c1 c3 c4 : ℕ) : ℕ :=
  if o.D.cols = 0 then 0 else o.D.tags*(o.D.cols*(k5TC o c1 c3 c4+8)+38)

theorem k5Row_iends (o : H2Q3KObj x hp) {σ : State} {r : Set ℤ} {μ₁ : ℕ → ℤ} {r₁ : Set ℤ}
    {colv : ℕ → ℕ → ℤ} {t ctx c1 c3 c4 : ℕ} {A : H2Q3KAddr}
    (hObs : H2Q3KObsSpec Q ps c1 A P) (hSz : H2Q3KSzetaSpec c3 A P) (hSt : H2Q3KStoreSpec c4 A P)
    (hS : Std lim) (hd : d+32 ≤ lim.depth)
    (hfc : o.fr₀+h2Q3KFillCells o.D ≤ lim.space) (hW : ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word)
    (hC : K5Ctx Q ps lim hn source plan b hb o μ₁ r₁)
    (hcolv : ∀ j i, colv j i = k5Col o.D hn source plan b hb (μ₁ (o.repT+j)) i)
    (ht : t < o.D.tags) (hR : K5RF (k5E o ctx) σ) (g38 : σ.loc 38 = ((t*o.D.cols : ℕ) : ℤ))
    (g39 : σ.loc 39 = (((K5L o).bank+t*(o.D.cols*o.D.count) : ℕ) : ℤ))
    (hI : K5Inv (K5L o) colv μ₁ r₁ (t*o.D.cols) σ.mem r) {T : ℕ}
    (hT : o.D.cols*(k5TC o c1 c3 c4+8)+30 ≤ T) :
    IEnds lim P d (h2q3k5Row A) σ r T fun σ' r' =>
      K5RF (k5E o ctx) σ' ∧ σ'.loc 38 = (((t+1)*o.D.cols : ℕ) : ℤ) ∧
      σ'.loc 39 = (((K5L o).bank+(t+1)*(o.D.cols*o.D.count) : ℕ) : ℤ) ∧
      K5Inv (K5L o) colv μ₁ r₁ ((t+1)*o.D.cols) σ'.mem r' ∧ σ'.loc 36 = σ.loc 36 := by
  have hTop := K5L_top o hfc
  have hsw := hS.space_le
  have hw : ∀ n : ℕ, n ≤ (K5L o).top → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn.trans hTop) hsw
  have hcc : (K5L o).cc = o.D.cols*o.D.count := by
    unfold K5Lay.cc; rw [if_neg (by rw [K5L_tags]; omega), K5L_cols, K5L_count]
  have hV := K5Lay.V_eq (K5L o)
  rw [K5L_tags, K5L_cols, K5L_count] at hV
  have hcell : (t+1)*(o.D.cols*o.D.count) ≤ o.D.tags*(o.D.cols*o.D.count) :=
    Nat.mul_le_mul_right _ ht
  have hcT : (t+1)*o.D.cols ≤ o.D.tags*o.D.cols := Nat.mul_le_mul_right _ ht
  have hbV : (K5L o).bank+(K5L o).V ≤ (K5L o).top := by k5u; omega
  have hcnt := h2q3kc_count_pos o.D
  have hcols : o.D.cols ≤ (K5L o).top := by
    have h1 : o.D.cols ≤ o.D.cols*o.D.count := Nat.le_mul_of_pos_right _ hcnt
    have h2 : o.D.cols*o.D.count ≤ (K5L o).V := by
      rw [hV]; exact Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hmul : o.D.cols*(1+k5TC o c1 c3 c4+7) = o.D.cols*(k5TC o c1 c3 c4+8) := by ring
  have hsucc : (t+1)*o.D.cols = t*o.D.cols+o.D.cols := Nat.succ_mul _ _
  set σ0 := σ with hσ0
  unfold h2q3k5Row
  refine IEnds.thenI (o.D.cols*(k5TC o c1 c3 c4+8)+6)
    (Q₁ := fun σ' r' => K5RF (k5E o ctx) σ' ∧ σ'.loc 38 = ((t*o.D.cols : ℕ) : ℤ) ∧
      σ'.loc 39 = (((K5L o).bank+t*(o.D.cols*o.D.count) : ℕ) : ℤ) ∧
      K5Inv (K5L o) colv μ₁ r₁ (t*o.D.cols+o.D.cols) σ'.mem r' ∧ σ'.loc 36 = σ.loc 36) ?_ (by omega) ?_
  · refine IEnds.for (i := 37) (hi := v 11) (body := h2q3k5Col A)
      (fun j σ r => K5RF (k5E o ctx) σ ∧ σ.loc 38 = ((t*o.D.cols : ℕ) : ℤ) ∧
        σ.loc 39 = (((K5L o).bank+t*(o.D.cols*o.D.count) : ℕ) : ℤ) ∧
        K5Inv (K5L o) colv μ₁ r₁ (t*o.D.cols+j) σ.mem r ∧ σ.loc 36 = σ0.loc 36) o.D.cols (k5TC o c1 c3 c4) ?_ ?_ ?_ ?_ ?_ ?_
    · refine ⟨hR.mono (fun i hi => ?_), ?_, ?_, hI, ?_⟩
      · show Function.update σ.loc 37 0 i = σ.loc i
        rw [Function.update_of_ne (by omega)]
      · show Function.update σ.loc 37 0 38 = _
        rw [Function.update_of_ne (by omega)]; exact g38
      · show Function.update σ.loc 37 0 39 = _
        rw [Function.update_of_ne (by omega)]; exact g39
      · show Function.update σ.loc 37 0 36 = _
        rw [Function.update_of_ne (by omega)]
    · intro j σ1 r1 hj h37 ⟨hR1, h38, h39, hI1, h36⟩
      refine (k5Col_iends o hObs hSz hSt hS hd hfc hW hC hcolv hI1 ht hj rfl ⟨hR1, h37, h38, h39⟩ (T := k5TC o c1 c3 c4) le_rfl).mono le_rfl
        (fun σ2 r2 ⟨hc2, hi2⟩ => ?_)
      refine ⟨hc2.2.1, hc2.1.mono (fun i hi => ?_), ?_, ?_, hi2.1, ?_⟩
      · show Function.update σ2.loc 37 ((j:ℤ)+1) i = _
        rw [Function.update_of_ne (by omega)]
      · show Function.update σ2.loc 37 ((j:ℤ)+1) 38 = _
        rw [Function.update_of_ne (by omega)]; exact hc2.2.2.1
      · show Function.update σ2.loc 37 ((j:ℤ)+1) 39 = _
        rw [Function.update_of_ne (by omega)]; exact hc2.2.2.2
      · show Function.update σ2.loc 37 ((j:ℤ)+1) 36 = _
        rw [Function.update_of_ne (by omega)]; rw [hi2.2, h36]
    · intro σ1 r1 h37 ⟨hR1, h38, h39, hI1, h36⟩
      exact ⟨hR1, h38, h39, hI1, h36⟩
    · intro j σ1 r1 hj h37 ⟨hR1, h38, h39, hI1, h36⟩
      exact ⟨by simp [Expr.Safe], by simp only [Expr.val]; exact hR1.g11, reads_reg (by decide)⟩
    · exact hw _ hcols
    · simp [Expr.cost]; omega
  · intro σ1 r1 ⟨hR1, h38, h39, hI1, h36⟩
    have hb1 : t*o.D.cols+o.D.cols ≤ (K5L o).top := by
      have h1 : (t+1)*o.D.cols ≤ (t+1)*(o.D.cols*o.D.count) :=
        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hcnt)
      omega
    have hb2 : (K5L o).bank+t*(o.D.cols*o.D.count)+o.D.cols*o.D.count ≤ (K5L o).top := by
      have : (t+1)*(o.D.cols*o.D.count) = t*(o.D.cols*o.D.count)+o.D.cols*o.D.count := Nat.succ_mul _ _
      omega
    refine IEnds.setI (z := ((t*o.D.cols+o.D.cols : ℕ) : ℤ))
      (IPR.addN (za := t*o.D.cols) (zb := o.D.cols) (IPR.var h38) (IPR.var hR1.g11) (hw _ hb1))
      (by simp [Expr.cost]; omega) ?_
    intro σ2 h2 hl2 hm2
    refine IEnds.setL (z := (((K5L o).bank+t*(o.D.cols*o.D.count)+o.D.cols*o.D.count : ℕ) : ℤ))
      (IPR.addN (za := (K5L o).bank+t*(o.D.cols*o.D.count)) (zb := o.D.cols*o.D.count)
        (IPR.var (by rw [hl2 39 (by omega)]; exact h39))
        (IPR.var (by have := hR1.g18; simp only [k5E] at this; rw [hl2 18 (by omega), this, hcc])) (hw _ hb2))
      (by simp [Expr.cost]; omega) ?_
    intro σ3 h3 hl3 hm3
    refine ⟨hR1.mono (fun i hi => ?_), ?_, ?_, ?_⟩
    · rw [hl3 i (by omega), hl2 i (by omega)]
    · rw [hl3 38 (by omega), h2, hsucc]
    · rw [h3, show (K5L o).bank+(t+1)*(o.D.cols*o.D.count) =
        (K5L o).bank+t*(o.D.cols*o.D.count)+o.D.cols*o.D.count by rw [Nat.succ_mul]; ring]
    · refine ⟨?_, ?_⟩
      · rw [hm3, hm2, hsucc]; exact hI1
      · rw [hl3 36 (by omega), hl2 36 (by omega), h36]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK5Rows` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F5 `driver`: all rows of the bank
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

section

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {P : Program} {d : ℕ}

theorem k5Rows_iends (o : H2Q3KObj x hp) {σ : State} {r : Set ℤ} {μ₁ : ℕ → ℤ} {r₁ : Set ℤ}
    {colv : ℕ → ℕ → ℤ} {ctx c1 c3 c4 : ℕ} {A : H2Q3KAddr}
    (hObs : H2Q3KObsSpec Q ps c1 A P) (hSz : H2Q3KSzetaSpec c3 A P) (hSt : H2Q3KStoreSpec c4 A P)
    (hS : Std lim) (hd : d+32 ≤ lim.depth)
    (hfc : o.fr₀+h2Q3KFillCells o.D ≤ lim.space) (hW : ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word)
    (hC : K5Ctx Q ps lim hn source plan b hb o μ₁ r₁)
    (hcolv : ∀ j i, colv j i = k5Col o.D hn source plan b hb (μ₁ (o.repT+j)) i)
    (hR : K5RF (k5E o ctx) σ) (hI : K5Inv (K5L o) colv μ₁ r₁ 0 σ.mem r) {T : ℕ}
    (hT : k5RowsT o c1 c3 c4+30 ≤ T) :
    IEnds lim P d (h2q3k5Rows A) σ r T fun σ' r' =>
      K5RF (k5E o ctx) σ' ∧ K5Inv (K5L o) colv μ₁ r₁ (o.D.tags*o.D.cols) σ'.mem r' := by
  have hTop := K5L_top o hfc
  have hsw := hS.space_le
  have hw : ∀ n : ℕ, n ≤ (K5L o).top → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn.trans hTop) hsw
  have hV := K5Lay.V_eq (K5L o)
  rw [K5L_tags, K5L_cols, K5L_count] at hV
  have hcnt := h2q3kc_count_pos o.D
  have hVt : (K5L o).V ≤ (K5L o).top := (K5L o).le_top.2.1
  have g10 : σ.loc 10 = (o.D.tags : ℤ) := hR.g10
  have g11 : σ.loc 11 = (o.D.cols : ℤ) := hR.g11
  have h1t : 1 ≤ (K5L o).top := by
    have := (K5L o).colws_pos; simp only [K5Lay.top_eq]; omega
  unfold h2q3k5Rows
  refine IEnds.iteL (ICR.lt (IPR.var g11) (IPR.const (hw 1 h1t)))
    (fun hlt => ?_) (fun hge => ?_) (by simp [Cond.cost]; omega)
  · have h0 : o.D.cols = 0 := by omega
    refine IEnds.skip ⟨hR, ?_⟩
    rw [h0, Nat.mul_zero]; exact hI
  · have hc1 : 1 ≤ o.D.cols := by omega
    have hT' : o.D.tags*(o.D.cols*(k5TC o c1 c3 c4+8)+38)+30 ≤ T := by
      unfold k5RowsT at hT; rw [if_neg (by omega)] at hT; exact hT
    have hmul : o.D.tags*(1+(o.D.cols*(k5TC o c1 c3 c4+8)+30)+7) =
        o.D.tags*(o.D.cols*(k5TC o c1 c3 c4+8)+38) := by ring
    have htl : o.D.tags ≤ (K5L o).V := by
      rw [hV]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) hcnt)
    refine IEnds.setI (z := ((0:ℕ):ℤ)) (IPR.const (hw 0 (by omega))) (by simp [Expr.cost]; omega) ?_
    intro σ1 h1 hl1 hm1
    refine IEnds.setI (z := (((K5L o).bank : ℕ) : ℤ))
      (IPR.var (by rw [hl1 20 (by omega)]; exact hR.g20)) (by simp [Expr.cost]; omega) ?_
    intro σ2 h2 hl2 hm2
    have hR2 : K5RF (k5E o ctx) σ2 := hR.mono (fun i hi => by rw [hl2 i (by omega), hl1 i (by omega)])
    refine IEnds.for (i := 36) (hi := v 10) (body := h2q3k5Row A)
      (fun t σ r => K5RF (k5E o ctx) σ ∧ σ.loc 38 = ((t*o.D.cols : ℕ) : ℤ) ∧
        σ.loc 39 = (((K5L o).bank+t*(o.D.cols*o.D.count) : ℕ) : ℤ) ∧
        K5Inv (K5L o) colv μ₁ r₁ (t*o.D.cols) σ.mem r) o.D.tags
      (o.D.cols*(k5TC o c1 c3 c4+8)+30) ?_ ?_ ?_ ?_ ?_ ?_
    · refine ⟨hR2.mono (fun i hi => ?_), ?_, ?_, ?_⟩
      · show Function.update σ2.loc 36 0 i = σ2.loc i
        rw [Function.update_of_ne (by omega)]
      · show Function.update σ2.loc 36 0 38 = _
        rw [Function.update_of_ne (by omega), hl2 38 (by omega), h1]; simp
      · show Function.update σ2.loc 36 0 39 = _
        rw [Function.update_of_ne (by omega), h2]; simp
      · show K5Inv (K5L o) colv μ₁ r₁ (0*o.D.cols) σ2.mem r
        rw [hm2, hm1, Nat.zero_mul]; exact hI
    · intro t σ3 r3 ht h36 ⟨hR3, h38, h39, hI3⟩
      refine (k5Row_iends o hObs hSz hSt hS hd hfc hW hC hcolv ht hR3 h38 h39 hI3
        (T := o.D.cols*(k5TC o c1 c3 c4+8)+30) le_rfl).mono le_rfl
        (fun σ4 r4 ⟨hR4, h38', h39', hI4, h364⟩ => ?_)
      refine ⟨by rw [h364]; exact h36, hR4.mono (fun i hi => ?_), ?_, ?_, hI4⟩
      · show Function.update σ4.loc 36 ((t:ℤ)+1) i = _
        rw [Function.update_of_ne (by omega)]
      · show Function.update σ4.loc 36 ((t:ℤ)+1) 38 = _
        rw [Function.update_of_ne (by omega)]; exact h38'
      · show Function.update σ4.loc 36 ((t:ℤ)+1) 39 = _
        rw [Function.update_of_ne (by omega)]; exact h39'
    · intro σ3 r3 h36 ⟨hR3, h38, h39, hI3⟩
      exact ⟨hR3, hI3⟩
    · intro t σ3 r3 ht h36 ⟨hR3, h38, h39, hI3⟩
      exact ⟨by simp [Expr.Safe], by simp only [Expr.val]; exact hR3.g10, reads_reg (by decide)⟩
    · exact hw _ (le_trans htl hVt)
    · simp [Expr.cost]; omega

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK5Pre` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F5 `driver`: the set-up (read, layout, header, zeroing)
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

section

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {P : Program} {d : ℕ}

theorem k5Pre_then (o : H2Q3KObj x hp) {mem : ℕ → ℤ} {live : Set ℤ}
    (hRec : o.Rec Q ps lim hn source plan b hb mem live) (hS : Std lim) 
    (hfc : o.fr₀+h2Q3KFillCells o.D ≤ lim.space) {s : Stmt} {T : ℕ} {Q' : State → Set ℤ → Prop}
    (hT : 700+13*(K5L o).V ≤ T)
    (h : ∀ (σ : State) (r : Set ℤ) (ctx red : ℕ), K5RF (k5E o ctx) σ →
      o.Rec Q ps lim hn source plan b hb σ.mem r → (∀ z < o.fr₀, σ.mem z = mem z) → live ⊆ r →
      Seg σ.mem o.r₁ [(o.fr₁ : ℤ), ctx, red] → ctx+14 ≤ o.r₁ →
      H2QCtxOk ps lim x hp hn source plan b mem live ctx →
      Seg σ.mem o.fr₀ [((K5L o).rr : ℤ), ctx, (K5L o).bank, o.D.tags, o.D.cols, o.D.count] →
      σ.mem (K5L o).zc = 0 → oracleLightDenseSpan r o.fr₀ 6 → ((K5L o).zc : ℤ) ∈ r →
      (∀ y, (K5L o).bank ≤ y → y < (K5L o).bank+(K5L o).V → σ.mem y = 0) →
      oracleLightDenseSpan r (K5L o).bank (K5L o).V → σ.loc 0 = b →
      IEnds lim P d s σ r (T-(700+13*(K5L o).V)) Q') :
    IEnds lim P d (h2q3k5Rd ;; h2q3k5LayA ;; h2q3k5LayC ;; h2q3k5LayB ;; h2q3k5Hdr ;;
      h2q3k5Zero ;; s) ⟨frame [(b : ℤ), (o.r₀ : ℤ), (o.fr₀ : ℤ)], mem⟩ live T Q' := by
  have hTop := K5L_top o hfc
  have hRec0 := hRec
  obtain ⟨hSeg, hDense, hfrw, hr9, hWords, hRep, hSt⟩ := hRec
  obtain ⟨wSeg, wDense, wf1, wf2, wRed, wNat, wF, wC, wV, wP⟩ := hWords
  obtain ⟨ctx, red, rSeg, rDense, rc1, rc2, rCtx, rRed⟩ := wRed
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, dSeg, dDense, dfr, -⟩ := wNat
  have hsw := hS.space_le
  have hr0 : o.r₀+9 ≤ lim.space := by omega
  have hSeg9 : Seg mem o.r₀ [(o.fr₀ : ℤ), (o.rw : ℤ), (o.repT : ℤ), (o.ordT : ℤ), (o.offT : ℤ),
      (o.powT : ℤ), (o.D.count : ℤ), (mid x hp : ℤ), (selectorLowFullFoldCutoff (mid x hp) : ℤ)] :=
    fun i hi => by
      simp at hi; interval_cases i <;> exact hSeg _ (by simp)
  have hDense9 : oracleLightDenseSpan live o.r₀ 9 := fun i h0 h1 => hDense i h0 (by omega)
  have g1 : (⟨frame [(b : ℤ), (o.r₀ : ℤ), (o.fr₀ : ℤ)], mem⟩ : State).loc 1 = (o.r₀ : ℤ) := by
    simp [frame]
  refine IEnds.thenI 200 (k5Rd_iends (σ := ⟨frame [(b : ℤ), (o.r₀ : ℤ), (o.fr₀ : ℤ)], mem⟩)
    (r := live) hS g1 hSeg9 hDense9 wSeg wDense rSeg rDense dSeg dDense (by omega) (by omega)
    (by omega) (by omega)) (by omega) ?_
  intro σ1 r1 ⟨hm1, hr1, hl1, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16⟩
  subst r1
  have l0 : σ1.loc 0 = b := by rw [hl1 0 (by omega)]; simp [frame]
  have l1 : σ1.loc 1 = o.r₀ := by rw [hl1 1 (by omega)]; exact g1
  have l2 : σ1.loc 2 = o.fr₀ := by rw [hl1 2 (by omega)]; simp [frame]
  refine IEnds.thenI 20 (k5LayA_iends (K5L o) hS hTop l8) (by omega) ?_
  intro σ2 r2 ⟨hm2, hr2, l17, hl2⟩
  subst r2
  have e7 : σ2.loc 7 = (K5L o).count := by rw [hl2 7 (by omega)]; exact l7
  have e10 : σ2.loc 10 = (K5L o).tags := by rw [hl2 10 (by omega)]; exact l10
  have e11 : σ2.loc 11 = (K5L o).cols := by rw [hl2 11 (by omega)]; exact l11
  refine IEnds.thenI 60 (k5LayC_iends (K5L o) hS hTop e7 e10 e11) (by omega) ?_
  intro σ3 r3 ⟨hm3, hr3, l18, l19, hl3⟩
  subst r3
  have f2 : σ3.loc 2 = (K5L o).fr0 := by rw [hl3 2 (by omega) (by omega), hl2 2 (by omega)]; exact l2
  have f7 : σ3.loc 7 = (K5L o).count := by rw [hl3 7 (by omega) (by omega)]; exact e7
  have f15 : σ3.loc 15 = (K5L o).S := by rw [hl3 15 (by omega) (by omega), hl2 15 (by omega)]; exact l15
  have f17 : σ3.loc 17 = (K5L o).H := by rw [hl3 17 (by omega) (by omega)]; exact l17
  refine IEnds.thenI 300 (k5LayB_iends (K5L o) hS hTop f2 f7 f15 f17 l19) (by omega) ?_
  intro σ4 r4 ⟨hm4, hr4, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29, l30, hl4⟩
  subst r4
  have h13 : σ4.loc 13 = ctx := by rw [hl4 13 (by omega), hl3 13 (by omega) (by omega), hl2 13 (by omega)]; exact l13
  have h10 : σ4.loc 10 = (K5L o).tags := by rw [hl4 10 (by omega), hl3 10 (by omega) (by omega)]; exact e10
  have h11 : σ4.loc 11 = (K5L o).cols := by rw [hl4 11 (by omega), hl3 11 (by omega) (by omega)]; exact e11
  have h2 : σ4.loc 2 = (K5L o).fr0 := by rw [hl4 2 (by omega)]; exact f2
  have h7 : σ4.loc 7 = (K5L o).count := by rw [hl4 7 (by omega)]; exact f7
  refine IEnds.thenI 100 (k5Hdr_iends (K5L o) ctx hS hTop h2 h7 h10 h11 h13 l20 l21 l22) (by omega) ?_
  intro σ5 r5 ⟨hlo5, hr5, hm5, hseg5, hz5, hd5, hzl5⟩
  have h19 : σ5.loc 19 = (K5L o).V := by rw [hlo5, hl4 19 (by omega)]; exact l19
  have h20 : σ5.loc 20 = (K5L o).bank := by rw [hlo5]; exact l20
  refine IEnds.thenI (13*(K5L o).V+6) (k5Zero_iends (K5L o) hS hTop h19 h20) (by omega) ?_
  intro σ6 r6 ⟨hl6, hm6, hr6, hd6⟩
  have hz : ∀ i, i ≠ 42 → σ6.loc i = σ4.loc i := fun i hi => by rw [hl6 i hi, hlo5]
  have hlow : ∀ i, i ≤ 16 → σ6.loc i = σ1.loc i := fun i hi => by
    rw [hz i (by omega), hl4 i (Or.inl (by omega)), hl3 i (by omega) (by omega),
      hl2 i (by omega)]
  have hbV : (K5L o).bank+(K5L o).V ≤ (K5L o).zc := by k5u; omega
  have hsame4 : ∀ y, σ4.mem y = mem y := fun y => by rw [hm4, hm3, hm2, hm1]
  have hfz : o.fr₀+6 ≤ (K5L o).zc := by have := (K5L o).bank_eq; k5u; omega
  have hnb : ∀ y, y < o.fr₀ → ¬ ((K5L o).bank ≤ y ∧ y < (K5L o).bank+(K5L o).V) := fun y hy hh => by
    have := hh.1; simp only [K5Lay.bank_eq, K5L_fr0] at this; omega
  have hsame6 : ∀ y, y < o.fr₀ → σ6.mem y = mem y := fun y hy => by
    rw [hm6 y, if_neg (hnb y hy), hm5 y (Or.inl (by simp only [K5L_fr0]; omega)) (by omega), hsame4]
  have hrr : live ⊆ r6 := hr5.trans hr6
  have hRF : K5RF (k5E o ctx) σ6 := {
    g1 := by rw [hlow 1 (by omega)]; exact l1
    g2 := by rw [hlow 2 (by omega)]; exact l2
    g3 := by rw [hlow 3 (by omega)]; exact l3
    g4 := by rw [hlow 4 (by omega)]; exact l4
    g5 := by rw [hlow 5 (by omega)]; exact l5
    g6 := by rw [hlow 6 (by omega)]; exact l6
    g7 := by rw [hlow 7 (by omega)]; exact l7
    g8 := by rw [hlow 8 (by omega)]; exact l8
    g9 := by rw [hlow 9 (by omega)]; exact l9
    g10 := by rw [hlow 10 (by omega)]; exact l10
    g11 := by rw [hlow 11 (by omega)]; exact l11
    g12 := by rw [hlow 12 (by omega)]; exact l12
    g13 := by rw [hlow 13 (by omega)]; exact l13
    g14 := by rw [hlow 14 (by omega)]; exact l14
    g15 := by rw [hlow 15 (by omega)]; exact l15
    g16 := by rw [hlow 16 (by omega)]; exact l16
    g17 := by rw [hz 17 (by omega), hl4 17 (Or.inl (by omega))]; exact f17
    g18 := by rw [hz 18 (by omega), hl4 18 (Or.inl (by omega))]; exact l18
    g19 := by rw [hz 19 (by omega), hl4 19 (Or.inl (by omega))]; exact l19
    g20 := by rw [hz 20 (by omega)]; exact l20
    g21 := by rw [hz 21 (by omega)]; exact l21
    g22 := by rw [hz 22 (by omega)]; exact l22
    g23 := by rw [hz 23 (by omega)]; exact l23
    g24 := by rw [hz 24 (by omega)]; exact l24
    g25 := by rw [hz 25 (by omega)]; exact l25
    g26 := by rw [hz 26 (by omega)]; exact l26
    g27 := by rw [hz 27 (by omega)]; exact l27
    g28 := by rw [hz 28 (by omega)]; exact l28
    g29 := by rw [hz 29 (by omega)]; exact l29
    g30 := by rw [hz 30 (by omega)]; exact l30 }
  have hrF : o.r₁+3 ≤ o.fr₀ := by omega
  refine (h σ6 r6 ctx red hRF (h2q3k1c_rec_frame hRec0 hsame6 hrr) hsame6 hrr
    (h2q3k1c_seg_frame rSeg (by simp; omega) hsame6) (by omega) rCtx ?_ ?_ ?_ ?_ ?_ ?_ ?_).mono
    (by omega) (fun _ _ h => h)
  · refine (hseg5.congr fun i hi => ?_)
    simp at hi
    rw [hm6, if_neg (fun hh => by have := hh.1; simp only [K5Lay.bank_eq, K5L_fr0] at this; omega)]
  · rw [hm6, if_neg (by k5u; omega)]; exact hz5
  · exact h2q3_dense_mono hr6 hd5
  · exact hr6 hzl5
  · intro y h1 h2; rw [hm6, if_pos ⟨h1, h2⟩]
  · exact hd6
  · rw [hz 0 (by omega), hl4 0 (Or.inl (by omega)), hl3 0 (by omega) (by omega), hl2 0 (by omega)]; exact l0

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK5Mid` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F5 `driver`: links, rows and the record
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

section

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {P : Program} {d : ℕ}

/-- The state after the whole bank is filled (before the record). -/
def K5Done (Q : H2MDictReq) (ps : PlanStage) (lim : Limits) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (o : H2Q3KObj x hp) (μ : ℕ → ℤ) (r : Set ℤ) : Prop :=
  ∃ (μ₁ : ℕ → ℤ) (r₁ : Set ℤ), K5Ctx Q ps lim hn source plan b hb o μ₁ r₁ ∧
    K5Inv (K5L o) (fun j i => k5Col o.D hn source plan b hb (μ₁ (o.repT+j)) i) μ₁ r₁
      (o.D.tags*o.D.cols) μ r

theorem k5Mid_then (o : H2Q3KObj x hp) {σ : State} {r : Set ℤ} {ctx c1 c3 c4 cL : ℕ}
    {A : H2Q3KAddr}
    (hObs : H2Q3KObsSpec Q ps c1 A P) (hSz : H2Q3KSzetaSpec c3 A P) (hSt : H2Q3KStoreSpec c4 A P)
    (hLk : H2Q3KLinksSpec Q ps cL A P)
    (hS : Std lim) (hd : d+32 ≤ lim.depth)
    (hfc : o.fr₀+h2Q3KFillCells o.D ≤ lim.space) (hW : ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word)
    (hRec : o.Rec Q ps lim hn source plan b hb σ.mem r) (hR : K5RF (k5E o ctx) σ)
    (hbz : ∀ y, (K5L o).bank ≤ y → y < (K5L o).bank+(K5L o).V → σ.mem y = 0)
    (hz0 : σ.mem (K5L o).zc = 0) (hzl : ((K5L o).zc : ℤ) ∈ r)
    (hdb : oracleLightDenseSpan r (K5L o).bank (K5L o).V) {T : ℕ}
    (hT : cL*(h2Q3KY o.D)+
      k5RowsT o c1 c3 c4+100 ≤ T) :
    IEnds lim P d (.call A.links [v 1, v 24, v 27, v 22, v 28] 41 ;; h2q3k5Rows A ;; h2q3k5Rec) σ r T
      fun σ' r' => σ'.loc 0 = (K5L o).rr ∧ σ'.mem (K5L o).rr = (((K5L o).rr+3 : ℕ) : ℤ) ∧
        σ'.mem ((K5L o).rr+1) = (o.rw : ℤ) ∧ σ'.mem ((K5L o).rr+2) = (o.fr₀ : ℤ) ∧
        oracleLightDenseSpan r' (K5L o).rr 3 ∧ r ⊆ r' ∧ oracleLightDenseSpan r' (K5L o).bank (K5L o).V ∧
        (∀ z < (K5L o).bank, σ'.mem z = σ.mem z) ∧
        ∃ μ r'', K5Done Q ps lim hn source plan b hb o μ r'' ∧ r'' ⊆ r' ∧
          ∀ y, ¬ ((K5L o).rr ≤ y ∧ y < (K5L o).rr+3) → σ'.mem y = μ y := by
  have hTop := K5L_top o hfc
  have hsw := hS.space_le
  have hw : ∀ n : ℕ, n ≤ (K5L o).top → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn.trans hTop) hsw
  have hcol := K5L_colws o
  have hcp := (K5L o).colws_pos
  have hfr : o.fr₀ ≤ (K5L o).lk := by k5u; omega
  have hlk : (K5L o).lk+5*o.D.count*h2QSites x hp ≤ (K5L o).cw := by k5u; omega
  have hcw : (K5L o).cw+h2Q3KColWs o.D ≤ lim.space := by
    have := hTop; rw [K5Lay.top_eq, hcol] at this; omega
  have hdw : (K5L o).dst+o.D.count*(h2QSites x hp+1) ≤ (K5L o).cw := by k5u; omega
  have hzw : (K5L o).zc < (K5L o).cw := by k5u; omega
  have hYle : cL*((o.D.count+1)*(h2QSites x hp+1)^4) ≤ cL*h2Q3KY o.D :=
    Nat.mul_le_mul_left _ (by unfold h2Q3KY; omega)
  have hIM := hLk lim (d+1) hn source plan b hb σ.mem r o (K5L o).lk (K5L o).dst (K5L o).zc
    (K5L o).cw hRec hS (by omega) hfr hlk hcw hdw hzw hW
  have hargs : List.Forall₂ (IPR lim σ r) [v 1, v 24, v 27, v 22, v 28]
      [(o.r₀ : ℤ), ((K5L o).lk : ℤ), ((K5L o).dst : ℤ), ((K5L o).zc : ℤ), ((K5L o).cw : ℤ)] :=
    List.Forall₂.cons (IPR.var hR.g1) (List.Forall₂.cons (IPR.var hR.g24) (List.Forall₂.cons
      (IPR.var hR.g27) (List.Forall₂.cons (IPR.var hR.g22) (List.Forall₂.cons (IPR.var hR.g28)
      List.Forall₂.nil))))
  refine IEnds.callI hIM hargs (by omega) (by simp [Expr.cost]; omega) ?_
  intro ret μ' r' ⟨hSO, hlive, hdl, hLA⟩ σ' h41 hl hm
  have hsame : ∀ y, ((y < (K5L o).lk ∨ (K5L o).lk+5*o.D.count*h2QSites x hp ≤ y) ∧
      (y < (K5L o).cw ∨ (K5L o).cw+h2Q3KColWs o.D ≤ y)) → σ'.mem y = σ.mem y :=
    fun y hy => by rw [hm]; exact hSO y hy
  have hRec' : o.Rec Q ps lim hn source plan b hb σ'.mem r' :=
    h2q3k1c_rec_frame hRec (fun z hz => hsame z ⟨Or.inl (by k5u; omega), Or.inl (by k5u; omega)⟩)
      hlive
  have hcard : @Fintype.card o.D.I o.D.fin = h2QSites x hp := by
    have := @Fintype.card_congr _ _ o.D.fin _ o.e
    simpa using this
  have hCtx : K5Ctx Q ps lim hn source plan b hb o σ'.mem r' :=
    ⟨hRec', by rw [hm]; exact hLA,
      by rw [hsame _ ⟨Or.inl (by k5u; omega), Or.inl (by k5u; omega)⟩]; exact hz0,
      hlive hzl, hdl, hcard⟩
  have hR' : K5RF (k5E o ctx) σ' := hR.mono (fun i hi => by rw [hl i (by omega)])
  have hI0 : K5Inv (K5L o) (fun j i => k5Col o.D hn source plan b hb (σ'.mem (o.repT+j)) i)
      σ'.mem r' 0 σ'.mem r' :=
    K5Inv.init (K5L o) _ (fun y h1 h2 => by
      rw [hsame y ⟨Or.inl (by k5u; omega), Or.inl (by k5u; omega)⟩]; exact hbz y h1 h2)
  refine IEnds.thenI (k5RowsT o c1 c3 c4+30)
    (k5Rows_iends o hObs hSz hSt hS hd hfc hW hCtx (fun j i => rfl) hR' hI0 (T := _) le_rfl)
    (by simp [Expr.cost]; omega) ?_
  intro σ2 r2 ⟨hR2, hI2⟩
  have hrr3 : (K5L o).rr+3 ≤ (K5L o).top := by k5u; omega
  have h3t : 3 ≤ (K5L o).top := by omega
  have h1t : 1 ≤ (K5L o).top := by omega
  have h2t : 2 ≤ (K5L o).top := by omega
  have hrs : (K5L o).rr < lim.space := by k5u; omega
  have g21 := hR2.g21
  have g3 := hR2.g3
  have g2 := hR2.g2
  simp only [k5E] at g3 g2
  unfold h2q3k5Rec
  refine IEnds.storeI (b := (K5L o).rr) (z := (((K5L o).rr+3 : ℕ) : ℤ)) (IPR.var g21)
    (IPR.addN (za := (K5L o).rr) (zb := 3) (IPR.var g21) (IPR.const (hw 3 h3t)) (hw _ hrr3))
    hrs (by simp [Expr.cost]; omega) ?_
  intro σa hla hma hfa
  have a21 : σa.loc 21 = ((K5L o).rr : ℤ) := by rw [hla]; exact g21
  refine IEnds.storeI (b := (K5L o).rr+1) (z := (o.rw : ℤ))
    (IPR.addN (za := (K5L o).rr) (zb := 1) (IPR.var a21) (IPR.const (hw 1 h1t))
      (hw _ (by omega)))
    (IPR.var (by rw [hla]; exact g3)) (by omega) (by simp [Expr.cost]; omega) ?_
  intro σb hlb hmb hfb
  have b21 : σb.loc 21 = ((K5L o).rr : ℤ) := by rw [hlb]; exact a21
  refine IEnds.storeI (b := (K5L o).rr+2) (z := (o.fr₀ : ℤ))
    (IPR.addN (za := (K5L o).rr) (zb := 2) (IPR.var b21) (IPR.const (hw 2 h2t))
      (hw _ (by omega)))
    (IPR.var (by rw [hlb, hla]; exact g2)) (by omega) (by simp [Expr.cost]; omega) ?_
  intro σc hlc hmc hfc'
  have c21 : σc.loc 21 = ((K5L o).rr : ℤ) := by rw [hlc]; exact b21
  refine IEnds.setL (z := ((K5L o).rr : ℤ)) (IPR.var c21) (by simp [Expr.cost]; omega) ?_
  intro σd h0 hld hmd
  have hs1 : σd.mem ((K5L o).rr) = (((K5L o).rr+3 : ℕ) : ℤ) := by
    rw [hmd, hfc' _ (by omega), hfb _ (by omega)]; exact hma
  have hs2 : σd.mem ((K5L o).rr+1) = (o.rw : ℤ) := by
    rw [hmd, hfc' _ (by omega)]; exact hmb
  have hs3 : σd.mem ((K5L o).rr+2) = (o.fr₀ : ℤ) := by rw [hmd]; exact hmc
  have hbk : (K5L o).bank ≤ (K5L o).rr := by k5u; omega
  refine ⟨h0, hs1, hs2, hs3, ?_, ?_, ?_, ?_, σ2.mem, r2, ⟨σ'.mem, r', hCtx, hI2⟩, ?_, fun y hy => ?_⟩
  · intro i hi0 hi
    have hi3 : i < 3 := by exact_mod_cast hi
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
    have hn3 : n < 3 := by exact_mod_cast hi
    interval_cases n
    · simp
    · simp
    · simp
  · intro z hz
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (hI2.live (hlive hz))))
  · exact h2q3_dense_mono (fun z hz => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (hI2.live (hlive hz))))) hdb
  · intro z hz
    rw [hmd, hfc' z (by omega), hfb z (by omega), hfa z (by omega),
      hI2.keep z (fun hh => by omega) (Or.inl (by k5u; omega)),
      hsame z ⟨Or.inl (by k5u; omega), Or.inl (by k5u; omega)⟩]
  · intro z hz
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz))
  · rw [hmd, hfc' y (by omega), hfb y (by omega), hfa y (by omega)]

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK5Time` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F5 `driver`: the time bound
-/

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem k5_time_arith (cL K tc Y V : ℕ) (hY : 1 ≤ Y) :
    800+13*V+cL*Y+tc*Y*(K+46) ≤ (860+cL+K)*((tc+1)*Y+V+1) := by
  have h1 : Y ≤ (tc+1)*Y := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : tc*Y ≤ (tc+1)*Y := Nat.mul_le_mul_right _ (by omega)
  have h3 : cL*Y ≤ cL*((tc+1)*Y+V+1) := Nat.mul_le_mul_left _ (by omega)
  have h4 : tc*Y*(K+46) ≤ (K+46)*((tc+1)*Y+V+1) := by
    rw [Nat.mul_comm (K+46)]; exact Nat.mul_le_mul_right _ (by omega)
  have h5 : 13*V ≤ 13*((tc+1)*Y+V+1) := Nat.mul_le_mul_left _ (by omega)
  have h6 : 800 ≤ 800*((tc+1)*Y+V+1) := Nat.le_mul_of_pos_right _ (by omega)
  nlinarith

theorem k5_pow16 (S m : ℕ) (h : 2*m ≤ S) : (S+2*m+1)^4 ≤ 16*(S+1)^4 := by
  have : S+2*m+1 ≤ 2*(S+1) := by omega
  calc (S+2*m+1)^4 ≤ (2*(S+1))^4 := Nat.pow_le_pow_left this 4
    _ = 16*(S+1)^4 := by ring

section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

theorem k5TC_le (o : H2Q3KObj x hp) (c1 c3 c4 : ℕ) :
    k5TC o c1 c3 c4 ≤ (40+c1+16*c3+c4)*(h2Q3KY o.D) := by
  unfold k5TC
  have hS : 2*mid x hp ≤ h2QSites x hp := by show 2*mid x hp ≤ (mid x hp+outer x hp)+(mid x hp+outer x hp); omega
  have hp4 := k5_pow16 (h2QSites x hp) (mid x hp) hS
  have hY0 : 1 ≤ (o.D.count+1)*(h2QSites x hp+1)^4 :=
    Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hY : 1 ≤ h2Q3KY o.D := by unfold h2Q3KY; omega
  have hYle : (o.D.count+1)*(h2QSites x hp+1)^4 ≤ h2Q3KY o.D := by unfold h2Q3KY; omega
  set Y := h2Q3KY o.D with hYd
  have h1 : (o.D.count+1)*(h2QSites x hp+2*mid x hp+1)^4 ≤ 16*Y := by
    calc _ ≤ (o.D.count+1)*(16*(h2QSites x hp+1)^4) := Nat.mul_le_mul_left _ hp4
      _ = 16*((o.D.count+1)*(h2QSites x hp+1)^4) := by ring
      _ ≤ 16*Y := Nat.mul_le_mul_left _ hYle
  have h2 : o.D.count+1 ≤ Y :=
    le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)) hYle
  have h3 : c3*((o.D.count+1)*(h2QSites x hp+2*mid x hp+1)^4) ≤ c3*(16*Y) := Nat.mul_le_mul_left _ h1
  have h4 : c4*(o.D.count+1) ≤ c4*Y := Nat.mul_le_mul_left _ h2
  have e : (40+c1+16*c3+c4)*Y = 40*Y+c1*Y+16*c3*Y+c4*Y := by ring
  nlinarith

theorem k5RowsT_le (o : H2Q3KObj x hp) (c1 c3 c4 : ℕ) :
    k5RowsT o c1 c3 c4 ≤ (o.D.tags*o.D.cols)*(h2Q3KY o.D)*
      ((40+c1+16*c3+c4)+46) := by
  unfold k5RowsT
  split_ifs with h
  · exact Nat.zero_le _
  · have hY : 1 ≤ h2Q3KY o.D := by unfold h2Q3KY; omega
    have hc : 1 ≤ o.D.cols := by omega
    have hTC := k5TC_le o c1 c3 c4
    set Y := h2Q3KY o.D
    set K := 40+c1+16*c3+c4
    have h1 : o.D.tags ≤ o.D.tags*o.D.cols := Nat.le_mul_of_pos_right _ hc
    have h2 : o.D.cols*(k5TC o c1 c3 c4+8)+38 ≤ o.D.cols*(K*Y+46) := by
      have : o.D.cols*(k5TC o c1 c3 c4+8)+38 ≤ o.D.cols*(K*Y+8)+38*o.D.cols := by
        have := Nat.mul_le_mul_left o.D.cols (Nat.add_le_add_right hTC 8)
        nlinarith
      nlinarith
    calc o.D.tags*(o.D.cols*(k5TC o c1 c3 c4+8)+38) ≤ o.D.tags*(o.D.cols*(K*Y+46)) :=
          Nat.mul_le_mul_left _ h2
      _ ≤ (o.D.tags*o.D.cols)*(K*Y+46) := by rw [← Nat.mul_assoc]
      _ ≤ (o.D.tags*o.D.cols)*(Y*(K+46)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = _ := by ring

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK5Cell` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F5 `driver`: the value of a bank cell
-/

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length}

open Classical in
theorem k5_cell_val (o : H2Q3KObj x hp) {μ : ℕ → ℤ} {r : Set ℤ}
    (hD : K5Done Q ps lim hn source plan b hb o μ r) {t c i : ℕ} (ht : t < o.D.tags)
    (hc : c < o.D.cols) (hi : i < o.D.count) :
    (∃ z : Fin (h2QReqs x hp), o.D.request z = t ∧ o.D.job z = c ∧
      μ ((K5L o).bank+t*(o.D.cols*o.D.count)+o.D.cols*i+c) =
        h2Q3KZeta o.D hn source plan b hb z ⟨i, hi⟩) ∨
    ((∀ z, ¬ (o.D.request z = t ∧ o.D.job z = c)) ∧
      μ ((K5L o).bank+t*(o.D.cols*o.D.count)+o.D.cols*i+c) = 0) := by
  obtain ⟨μ₁, r₁, hC, hI⟩ := hD
  have hbk := hI.bank t ht c hc i hi
  have hlt : t*(K5L o).cols+c < o.D.tags*o.D.cols := by
    simp only [K5L_cols]
    have : (t+1)*o.D.cols ≤ o.D.tags*o.D.cols := Nat.mul_le_mul_right _ ht
    nlinarith
  rw [if_pos hlt] at hbk
  simp only [K5L_cols, K5L_count] at hbk
  obtain ⟨-, -, -, -, -, hRep, -⟩ := hC.orec
  obtain ⟨-, -, hrv⟩ := hRep
  rw [hbk]
  rcases hrv t ht c hc with ⟨hm, hno⟩ | ⟨z, hm, hreq, hjob⟩
  · right
    refine ⟨hno, ?_⟩
    simp only [k5Col, ← add_assoc, hm]
    rw [dif_neg (by omega)]
  · left
    refine ⟨z, hreq, hjob, ?_⟩
    simp only [k5Col, ← add_assoc, hm]
    have := k5Col_eq (o := o) (hn := hn) (source := source) (plan := plan) (b := b) (hb := hb) z ⟨i, hi⟩
    simpa [k5Col, ← add_assoc, hm] using this

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK5Fin` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F5 `driver`: the `H2Q3KFilled` obligations
-/

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length}

open Classical in
theorem k5_filled (o : H2Q3KObj x hp) {mem out μ : ℕ → ℤ} {live rf r'' : Set ℤ} {ctx : ℕ}
    (hRec : o.Rec Q ps lim hn source plan b hb mem live)
    (hctx : H2QCtxOk ps lim x hp hn source plan b mem live ctx) (hctx14 : ctx+14 ≤ o.r₁)
    (hsame : ∀ z < o.fr₀, out z = mem z) (hlive : live ⊆ rf)
    (hhdr : Seg out o.fr₀ [((K5L o).rr : ℤ), ctx, (K5L o).bank, o.D.tags, o.D.cols, o.D.count])
    (hdhdr : oracleLightDenseSpan rf o.fr₀ 6)
    (hrec : Seg out (K5L o).rr [(((K5L o).rr+3 : ℕ) : ℤ), o.rw, o.fr₀])
    (hrecd : oracleLightDenseSpan rf (K5L o).rr 3)
    (hdb : oracleLightDenseSpan rf (K5L o).bank (K5L o).V)
    (hD : K5Done Q ps lim hn source plan b hb o μ r'')
    (hout : ∀ y, ¬ ((K5L o).rr ≤ y ∧ y < (K5L o).rr+3) → out y = μ y) :
    H2Q3KFilled Q ps lim x hp hn source plan b hb out rf (K5L o).rr ((K5L o).rr+3) := by
  have hRec0 := hRec
  obtain ⟨hSeg, hDense, hfrw, hr9, hWords, hRep, hSt⟩ := hRec
  have hWords0 := hWords
  obtain ⟨wSeg, wDense, wf1, wf2, wRed, wNat, wF, wC, wV, wP⟩ := hWords
  obtain ⟨c0, red0, -, -, rc1, rc2, -, -⟩ := wRed
  have hV := K5Lay.V_eq (K5L o)
  simp only [K5L_tags, K5L_cols, K5L_count] at hV
  have hbank : (K5L o).bank = o.fr₀+6 := rfl
  have hrr : (K5L o).rr = (K5L o).bank+(K5L o).V := rfl
  refine ⟨o.rw, o.frw, o.r₁, o.fr₁, o.dsc, o.fr₀, (K5L o).rr, (K5L o).bank, o.D, o.e,
    hrec, hrecd, by omega, le_rfl, le_rfl,
    h2q3k1c_words_frame hWords0 (fun z hz => hsame z (by omega)) hlive, ?_, ?_⟩
  · refine ⟨ctx, hhdr, hdhdr, by omega, frontierH2C5Q_passFrame_proof hctx
      (fun z hz => hsame z (by omega)) hlive, by simp only [K5Lay.bank_eq, K5L_fr0]; omega,
      by show (K5L o).bank+o.D.tags*(o.D.cols*o.D.count) ≤ (K5L o).rr; rw [← hV]; omega, ?_,
      wF.1, wF.2.1, wF.2.2.2.1, ?_⟩
    · rw [hV] at hdb; exact hdb
    · intro q r
      refine ⟨(wF.2.2.2.2 q r).1, (wF.2.2.2.2 q r).2, fun β => ?_⟩
      set z : Fin (h2QReqs x hp) := finProdFinEquiv (q,r) with hz
      have hβ : β.val < o.D.count := β.2
      have ht := (wF.1 z).1
      have hc := (wF.1 z).2
      have hlt := k5_cell_lt (cnt := o.D.count) (cols := o.D.cols) ht hc hβ
      have hcell : {o.D with bank := (K5L o).bank}.cell (o.D.request z) β.val (o.D.job z) =
          (K5L o).bank+(o.D.request z)*(o.D.cols*o.D.count)+o.D.cols*β.val+(o.D.job z) := rfl
      rw [hcell, hout _ (fun hh => by rw [hrr, hV] at hh; omega)]
      rcases k5_cell_val o hD ht hc hβ with ⟨z', hq, hj, hv⟩ | ⟨hno, -⟩
      · rw [hv, congrFun (h2q3km_obsZeta o.D hn source plan b hb wC z' z hq hj) ⟨β.val, hβ⟩]
        have hs : finProdFinEquiv.symm z = (q,r) := by rw [hz]; exact Equiv.symm_apply_apply _ _
        unfold h2Q3KZeta h2Q3KSeed
        rw [hs]
        rfl
      · exact absurd ⟨rfl, rfl⟩ (hno z)
  · intro t ht c hc hno i hi
    have hlt := k5_cell_lt (cnt := o.D.count) (cols := o.D.cols) ht hc hi
    have hcell : {o.D with bank := (K5L o).bank}.cell t i c =
        (K5L o).bank+t*(o.D.cols*o.D.count)+o.D.cols*i+c := rfl
    rw [hcell, hout _ (fun hh => by rw [hrr, hV] at hh; omega)]
    rcases k5_cell_val o hD ht hc hi with ⟨z', hq, hj, -⟩ | ⟨-, h0⟩
    · exact absurd ⟨hq, hj⟩ (hno z')
    · exact h0

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK5Main` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F5 `driver`: the stage

STATUS: DONE. `h2Q3K_k5_driver_done` is proved (axioms: propext, Classical.choice, Quot.sound),
built through bq.sh with the 21 modules `FrontierH2_Q3_DictBankK5*` (Lay, Code, Rd, Set, Hdr, Zero,
Inv, Ctx, Obs, Store, Math, Sz, Col, Loop, Rows, Pre, Mid, Time, Cell, Fin, Main). Time constant
`c = 860+c2+(40+c1+16*c3+c4)`. Degenerate case: `cc = if tags = 0 then 0 else cols*count`.

The body (`h2q3k5Body`): read the records, lay out, header, zero the bank, the links, all
columns, the record. The invariants are in `K5Inv`; the time is `k5_time_arith`.
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

section

variable {Q : H2MDictReq} {ps : PlanStage} {P : Program}

theorem h2q3k5_spec (c1 c2 c3 c4 : ℕ) (A : H2Q3KAddr)
    (hP : P[A.driver]? = some (h2q3k5Body A))
    (hObs : H2Q3KObsSpec Q ps c1 A P) (hLk : H2Q3KLinksSpec Q ps c2 A P)
    (hSz : H2Q3KSzetaSpec c3 A P) (hSt : H2Q3KStoreSpec c4 A P) :
    H2Q3KDriverSpec Q ps (860+c2+(40+c1+16*c3+c4)) A P := by
  intro lim d x _ hp hn source plan b hb mem live o hRec hS hd hfc hW
  refine ⟨h2q3k5Body A, hP, ?_⟩
  have hV := K5Lay.V_eq (K5L o)
  simp only [K5L_tags, K5L_cols, K5L_count] at hV
  have hRec0 := hRec
  obtain ⟨-, -, -, -, hWords, -⟩ := hRec
  obtain ⟨-, -, wf1, wf2, wRed, -⟩ := hWords
  obtain ⟨c0, red0, -, -, rc1, rc2, -, -⟩ := wRed
  have key : IEnds lim P d (h2q3k5Body A) ⟨frame [(b : ℤ), (o.r₀ : ℤ), (o.fr₀ : ℤ)], mem⟩ live
      (700+13*(K5L o).V+(c2*(h2Q3KY o.D)+k5RowsT o c1 c3 c4+100))
      fun out rf => out.loc 0 = ((K5L o).rr : ℤ) ∧ out.mem (K5L o).rr = (((K5L o).rr+3 : ℕ) : ℤ) ∧
        ((K5L o).rr : ℤ) ∈ rf ∧ (∀ z < o.fr₀, out.mem z = mem z) ∧
        H2Q3KFilled Q ps lim x hp hn source plan b hb out.mem rf (K5L o).rr ((K5L o).rr+3) := by
    unfold h2q3k5Body
    refine k5Pre_then o hRec0 hS hfc (Nat.le_add_right _ _) ?_
    intro σ r ctx red hR hRec1 hsame hlive hSr1 hc14 hCtx hSeg hz hdh hzl hbz hdb hl0
    refine (k5Mid_then o hObs hSz hSt hLk hS hd hfc hW hRec1 hR hbz hz hzl hdb
      (T := 700+13*(K5L o).V+(c2*(h2Q3KY o.D)+k5RowsT o c1 c3 c4+100)-
        (700+13*(K5L o).V)) (by omega)).mono le_rfl ?_
    rintro σ' r' ⟨h0, hs1, hs2, hs3, hrecd, hlive2, hdb', hbf, μ, r'', hD, hr'', hout⟩
    have hsame' : ∀ z < o.fr₀, σ'.mem z = mem z := fun z hz' => by
      rw [hbf z (by simp only [K5Lay.bank_eq, K5L_fr0]; omega), hsame z hz']
    have hrec : Seg σ'.mem (K5L o).rr [(((K5L o).rr+3 : ℕ) : ℤ), o.rw, o.fr₀] := by
      intro i hi
      simp at hi
      interval_cases i <;> simp [hs1, hs2, hs3]
    refine ⟨h0, hs1, by simpa using hrecd 0 (by norm_num) (by norm_num), hsame', ?_⟩
    refine k5_filled o hRec0 hCtx hc14 hsame' (hlive.trans hlive2) ?_ (h2q3_dense_mono hlive2 hdh)
      hrec hrecd hdb' hD hout
    refine hSeg.congr fun i hi => ?_
    simp at hi
    rw [hbf _ (by simp only [K5Lay.bank_eq, K5L_fr0]; omega)]
  obtain ⟨out, t, rf, hex, ht, h0, hs1, hrl, hsm, hfil⟩ := key
  have hTop := K5L_top o hfc
  have hcells := K5L_cells o
  have hz : (K5L o).zc ≤ (K5L o).top := (K5L o).le_top.2.2.2.2.1
  have hrr3 : (K5L o).rr+3 = (K5L o).zc := rfl
  have hbk : o.fr₀ ≤ (K5L o).rr := by simp only [K5Lay.rr_eq, K5Lay.bank_eq, K5L_fr0]; omega
  have hY : 1 ≤ h2Q3KY o.D := by unfold h2Q3KY; omega
  have hT1 := k5_time_arith c2 (40+c1+16*c3+c4) (o.D.tags*o.D.cols)
    (h2Q3KY o.D) (K5L o).V hY
  have hT2 := k5RowsT_le o c1 c3 c4
  have hVe : (K5L o).V = o.D.tags*(o.D.cols*o.D.count) := hV
  refine ⟨out, t, rf, (K5L o).rr, ?_, hex, h0, hbk, ?_, hs1, hrl, hsm, hfil⟩
  · unfold h2Q3KFillWork
    rw [hVe] at hT1
    have hc : (860+c2+(40+c1+16*c3+c4))*((o.D.tags*o.D.cols+1)*(h2Q3KY o.D)+
        o.D.tags*(o.D.cols*o.D.count)+1) =
        (860+c2+(40+c1+16*c3+c4))*(((o.D.tags*o.D.cols)+1)*(h2Q3KY o.D)+
        o.D.tags*(o.D.cols*o.D.count)+1) := rfl
    refine le_trans ht (le_trans ?_ (hc ▸ hT1))
    rw [hVe] at *
    omega
  · have h := (K5L o).top_le
    rw [hcells, K5L_fr0] at h
    omega

def h2q3k5Part (Q : H2MDictReq) (ps : PlanStage) (c1 c2 c3 c4 : ℕ) :
    H2Q3KPart 1 (fun A _ => A.driver)
      (fun A P => H2Q3KObsSpec Q ps c1 A P ∧ H2Q3KLinksSpec Q ps c2 A P ∧ H2Q3KSzetaSpec c3 A P ∧
        H2Q3KStoreSpec c4 A P)
      (H2Q3KDriverSpec Q ps (860+c2+(40+c1+16*c3+c4))) where
  lib A := [h2q3k5Body A]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst ⟨hObs, hLk, hSz, hSt⟩
    have hA : A.driver = base := by simpa using hown 0
    have hP : P[A.driver]? = some (h2q3k5Body A) := by
      rw [hA]; simpa using hinst 0 (by simp)
    exact h2q3k5_spec c1 c2 c3 c4 A hP hObs hLk hSz hSt

/-- (F5, M) The driver. -/
theorem h2Q3K_k5_driver_done : type_of% @h2Q3K_k5_driver :=
  fun Q ps c1 c2 c3 c4 => ⟨860+c2+(40+c1+16*c3+c4), ⟨h2q3k5Part Q ps c1 c2 c3 c4⟩⟩

end

end
end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2Q3K_k5_driver_done

end

/-! ### merged from `FrontierH2_Q3_DictBankK1cLoop` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1c `obs`: the product loop
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

/-- `values[j] := uL[j]·uR[j]` for `j < cnt` (registers `values = 2`, `cnt = 5`, `uL = 9`,
`uR = 10`, counter `12`). -/
def h2q3k1cLoop : Stmt :=
  Stmt.for 12 (v 5) (.store (v 2 +' v 12) (M (v 9 +' v 12) *' M (v 10 +' v 12)))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3k1cLoop_iends {σ : State} {r : Set ℤ} {values cnt uL uR : ℕ} (A B : ℕ → ℤ)
    (hS : Std lim)
    (h2 : σ.loc 2 = values) (h5 : σ.loc 5 = cnt) (h9 : σ.loc 9 = uL) (h10 : σ.loc 10 = uR)
    (hv : values+cnt ≤ lim.space) (hu : uL+cnt ≤ lim.space) (hr : uR+cnt ≤ lim.space)
    (hsL : Apart values cnt uL cnt) (hsR : Apart values cnt uR cnt)
    (hA : ∀ j < cnt, σ.mem (uL+j) = A j) (hB : ∀ j < cnt, σ.mem (uR+j) = B j)
    (hlA : ∀ j < cnt, ((uL+j : ℕ) : ℤ) ∈ r) (hlB : ∀ j < cnt, ((uR+j : ℕ) : ℤ) ∈ r)
    (hbd : ∀ j < cnt, |A j * B j| ≤ lim.word) :
    IEnds lim P d h2q3k1cLoop σ r (60*cnt+20) fun σ' r' =>
      (∀ y, σ'.mem y = if values ≤ y ∧ y < values+cnt then A (y-values)*B (y-values) else σ.mem y) ∧
      (∀ i < cnt, ((values+i : ℕ) : ℤ) ∈ r') ∧ r ⊆ r' ∧ (∀ x, x ≠ 12 → σ'.loc x = σ.loc x) := by
  have hsw := hS.space_le
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  unfold h2q3k1cLoop
  refine IEnds.forVar (i := 12) (hi := v 5)
    (fun j σ1 r1 => (∀ x, x ≠ 12 → σ1.loc x = σ.loc x) ∧
      (∀ y, σ1.mem y = if values ≤ y ∧ y < values+j then A (y-values)*B (y-values) else σ.mem y) ∧
      (∀ i < j, ((values+i : ℕ) : ℤ) ∈ r1) ∧ r ⊆ r1) cnt (fun _ => 30) ?_ ?_ ?_ ?_ (hW cnt (by omega)) ?_
  · refine ⟨fun x hx => ?_, fun y => ?_, fun i hi => by omega, subset_rfl⟩
    · simp [Function.update_apply, hx]
    · simp
  · intro j σ1 r1 hj hj12 ⟨h1, h3, h4, h6⟩
    have e2 : σ1.loc 2 = values := by rw [h1 2 (by norm_num)]; exact h2
    have e9 : σ1.loc 9 = uL := by rw [h1 9 (by norm_num)]; exact h9
    have e10 : σ1.loc 10 = uR := by rw [h1 10 (by norm_num)]; exact h10
    have mL : σ1.mem (uL+j) = A j := by
      rw [h3, if_neg (by rcases hsL with h | h <;> omega)]; exact hA j hj
    have mR : σ1.mem (uR+j) = B j := by
      rw [h3, if_neg (by rcases hsR with h | h <;> omega)]; exact hB j hj
    have pa : IPR lim σ1 r1 (v 2 +' v 12) ((values+j : ℕ) : ℤ) :=
      IPR.addN (IPR.var e2) (IPR.var hj12) (hW _ (by omega))
    have pL : IPR lim σ1 r1 (M (v 9 +' v 12)) (A j) :=
      IPR.load (IPR.addN (IPR.var e9) (IPR.var hj12) (hW _ (by omega))) (by omega) mL
        (h6 (hlA j hj))
    have pR : IPR lim σ1 r1 (M (v 10 +' v 12)) (B j) :=
      IPR.load (IPR.addN (IPR.var e10) (IPR.var hj12) (hW _ (by omega))) (by omega) mR
        (h6 (hlB j hj))
    have pm := IPR.mul pL pR (hbd j hj)
    refine IEnds.mono (T := 30) (IEnds.store (Q := fun σ' r' =>
      σ' = { σ1 with mem := Function.update σ1.mem (values+j) (A j * B j) } ∧
        r' = insert (((values+j : ℕ) : ℤ)) r1) pa.1 pm.1 ?_ pa.2.2 pm.2.2
      (by simp [Expr.cost]) ?_) le_rfl ?_
    · rw [pa.2.1]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast (by omega : values+j < lim.space)⟩
    · rw [pa.2.1, pm.2.1, Int.toNat_natCast]; exact ⟨rfl, rfl⟩
    · rintro σ' r' ⟨rfl, rfl⟩
      refine ⟨by simp [hj12], fun x hx => ?_, fun y => ?_, fun i hi => ?_, ?_⟩
      · simp [Function.update_apply, hx, h1 x hx]
      · by_cases hz : y = values+j
        · subst hz
          simp [Function.update_apply]
        · simp only [Function.update_apply]
          rw [if_neg hz, h3 y]
          by_cases hz2 : values ≤ y ∧ y < values+j
          · rw [if_pos hz2, if_pos (by omega)]
          · rw [if_neg hz2, if_neg (by omega)]
      · by_cases hi' : i < j
        · exact Set.mem_insert_of_mem _ (h4 i hi')
        · have : i = j := by omega
          subst this; exact Set.mem_insert _ _
      · exact h6.trans (Set.subset_insert _ _)
  · intro σ1 r1 h12 ⟨h1, h3, h4, h6⟩
    exact ⟨h3, h4, h6, h1⟩
  · intro j σ1 r1 hj h12 ⟨h1, h3, h4, h6⟩
    have e5 : σ1.loc 5 = cnt := by rw [h1 5 (by norm_num)]; exact h5
    exact ⟨trivial, by simpa [Expr.val] using e5, trivial⟩
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
    nlinarith

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK1cSetup` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1c `obs`: the sizes prelude
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

/-- Registers: `4 := sites`, then `(sites+8)^2`; `5 := count`; `6 := h2Q3KColWs`. -/
def h2q3k1cSetup : Stmt :=
  .set 4 (M (v 0 +' k 1)) ;; .set 4 (M (v 4 +' k 2)) ;; .set 4 (M (v 4 +' k 0)) ;;
  .set 5 (M (v 0 +' k 6)) ;; .set 4 (v 4 +' k 8) ;; .set 4 (v 4 *' v 4) ;;
  .set 6 ((v 5 *' k 64) +' k 4160) ;; .set 6 (v 4 *' v 6) ;; .skip

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3k1c_setI {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {z : ℤ} {s : Stmt}
    {Q : State → Set ℤ → Prop} (hp : IPR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s { σ with loc := Function.update σ.loc x z } r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.setThenP5 z hp.1 hp.2.1 hp.2.2 hT h

theorem h2q3k1cSetup_iends {σ : State} {r : Set ℤ} {r0 rw dsc S cnt : ℕ} (hS : Std lim)
    (h0 : σ.loc 0 = r0) (m1 : σ.mem (r0+1) = rw) (m2 : σ.mem (rw+2) = dsc)
    (m3 : σ.mem dsc = S) (m4 : σ.mem (r0+6) = cnt)
    (l1 : ((r0+1 : ℕ) : ℤ) ∈ r) (l2 : ((rw+2 : ℕ) : ℤ) ∈ r) (l3 : (dsc : ℤ) ∈ r)
    (l4 : ((r0+6 : ℕ) : ℤ) ∈ r)
    (a1 : r0+6 < lim.space) (a2 : rw+2 < lim.space) (a3 : dsc < lim.space)
    (hC : (S+8)*(S+8)*(cnt*64+4160) ≤ lim.space) {T : ℕ} {s : Stmt} {Q : State → Set ℤ → Prop}
    (hT : 100 ≤ T)
    (h : ∀ σ' : State, σ'.mem = σ.mem → σ'.loc 0 = r0 → (∀ i, i < 4 → σ'.loc i = σ.loc i) →
      σ'.loc 5 = cnt → σ'.loc 6 = (((S+8)*(S+8)*(cnt*64+4160) : ℕ) : ℤ) →
      IEnds lim P d s σ' r (T-100) Q) :
    IEnds lim P d (h2q3k1cSetup ;; s) σ r T Q := by
  have hsw := hS.space_le
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hSq : (S+8)*(S+8) ≤ (S+8)*(S+8)*(cnt*64+4160) := Nat.le_mul_of_pos_right _ (by omega)
  have ht : cnt*64+4160 ≤ (S+8)*(S+8)*(cnt*64+4160) := by
    have : 1 ≤ (S+8)*(S+8) := by nlinarith
    nlinarith
  have c1 : ∀ n : ℕ, n ≤ 4160 → (n : ℤ) ≤ lim.word := fun n hn =>
    hW n (by nlinarith [hSq, ht, Nat.zero_le (cnt*64)])
  have hSS : (S+8)*(S+8) ≤ lim.space := le_trans hSq hC
  have hS8 : S+8 ≤ lim.space := le_trans (by nlinarith) hSS
  have htt : cnt*64+4160 ≤ lim.space := le_trans ht hC
  have h64 : cnt*64 ≤ lim.space := by omega
  unfold h2q3k1cSetup
  refine IEnds.seq 100 (Q₁ := fun σ' r' => r' = r ∧ σ'.mem = σ.mem ∧ σ'.loc 0 = r0 ∧
      (∀ i, i < 4 → σ'.loc i = σ.loc i) ∧ σ'.loc 5 = cnt ∧
      σ'.loc 6 = (((S+8)*(S+8)*(cnt*64+4160) : ℕ) : ℤ)) ?_ (fun σ' r' hq => ?_) hT
  · refine h2q3k1c_setI (z := (rw : ℤ)) ?_ (by simp [Expr.cost]) ?_
    · exact IPR.load (IPR.addN (IPR.var h0) (IPR.const (n := 1) (c1 1 (by norm_num)))
        (hW _ (by omega))) (by omega) m1 l1
    refine h2q3k1c_setI (z := (dsc : ℤ)) ?_ (by simp [Expr.cost]) ?_
    · exact IPR.load (IPR.addN (IPR.var (by simp [h0])) (IPR.const (n := 2) (c1 2 (by norm_num)))
        (hW _ (by omega))) (by omega) m2 l2
    refine h2q3k1c_setI (z := (S : ℤ)) ?_ (by simp [Expr.cost]) ?_
    · exact IPR.load (IPR.addN (IPR.var (by simp)) (IPR.const (n := 0) (c1 0 (by norm_num)))
        (hW _ (by omega))) (by omega) m3 l3
    refine h2q3k1c_setI (z := (cnt : ℤ)) ?_ (by simp [Expr.cost]) ?_
    · exact IPR.load (IPR.addN (IPR.var (by simp [h0])) (IPR.const (n := 6) (c1 6 (by norm_num)))
        (hW _ (by omega))) (by omega) m4 l4
    refine h2q3k1c_setI (z := ((S+8 : ℕ) : ℤ)) ?_ (by simp [Expr.cost]) ?_
    · exact IPR.addN (IPR.var (by simp)) (IPR.const (n := 8) (c1 8 (by norm_num))) (hW _ (by omega))
    refine h2q3k1c_setI (z := (((S+8)*(S+8) : ℕ) : ℤ)) ?_ (by simp [Expr.cost]) ?_
    · exact IPR.mulN (IPR.var (by simp)) (IPR.var (by simp)) (hW _ hSS)
    refine h2q3k1c_setI (z := ((cnt*64+4160 : ℕ) : ℤ)) ?_ (by simp [Expr.cost]) ?_
    · exact IPR.addN (IPR.mulN (za := cnt) (zb := 64) (IPR.var (by simp)) (IPR.const (n := 64) (c1 64 (by norm_num)))
        (hW _ h64)) (IPR.const (n := 4160) (c1 4160 le_rfl)) (hW _ htt)
    refine h2q3k1c_setI (z := (((S+8)*(S+8)*(cnt*64+4160) : ℕ) : ℤ)) ?_ (by simp [Expr.cost]) ?_
    · exact IPR.mulN (IPR.var (by simp)) (IPR.var (by simp)) (hW _ hC)
    refine IEnds.skip ?_
    refine ⟨rfl, rfl, by simp [h0], fun i hi => ?_, by simp, by simp⟩
    have : i ≠ 4 := by omega
    have : i ≠ 5 := by omega
    have : i ≠ 6 := by omega
    simp [Function.update_apply, *]
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq
    subst h1
    exact h σ' h2 h3 h4 h5 h6

end

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankK1cMain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1c `obs`: the part
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

def h2q3k1cBody (A : H2Q3KAddr) : Stmt :=
  h2q3k1cSetup ;;
  .call A.octx [v 0, v 1, k 0, v 3] 7 ;;
  .set 8 (v 3 +' v 6) ;;
  .call A.octx [v 0, v 1, k 1, v 8] 7 ;;
  .set 9 (v 8 +' v 6) ;; .set 10 (v 9 +' v 5) ;; .set 11 (v 10 +' v 5) ;;
  .call A.dict [v 0, v 3, k 0, v 9, v 11] 7 ;;
  .call A.dict [v 0, v 8, k 1, v 10, v 11] 7 ;;
  h2q3k1cLoop

theorem h2q3k1c_colws_big (S cnt : ℕ) : 4160 ≤ (S+8)*(S+8)*(cnt*64+4160) := by
  have : 1 ≤ (S+8)*(S+8) := by nlinarith
  nlinarith

theorem h2q3k1c_time (ca cb cnt S Y : ℕ) (hY : (cnt+1)*(S+1)^4 ≤ Y) :
    ∃ Ta Tb : ℕ, Ta = ca*Y ∧
      Tb = cb*((cnt+1)*((S+1)^4+ca*(S+1)^3)) ∧
      2*Ta+2*Tb+60*cnt+1000 ≤ (2*ca+2*cb*(ca+1)+1000)*Y := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  have hTb' : cb*((cnt+1)*((S+1)^4+ca*(S+1)^3)) ≤ cb*(ca+1)*Y := by
    have h3 : (cnt+1)*(ca*(S+1)^3) ≤ ca*Y := by
      have : (S+1)^3 ≤ (S+1)^4 := Nat.pow_le_pow_right (by omega) (by omega)
      calc (cnt+1)*(ca*(S+1)^3) = ca*((cnt+1)*(S+1)^3) := by ring
        _ ≤ ca*((cnt+1)*(S+1)^4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
        _ ≤ ca*Y := Nat.mul_le_mul_left _ hY
    calc cb*((cnt+1)*((S+1)^4+ca*(S+1)^3)) = cb*((cnt+1)*(S+1)^4+(cnt+1)*(ca*(S+1)^3)) := by ring
      _ ≤ cb*(Y+ca*Y) := Nat.mul_le_mul_left _ (by omega)
      _ = cb*(ca+1)*Y := by ring
  have e : (2*ca+2*cb*(ca+1)+1000)*Y = 2*(ca*Y)+2*(cb*(ca+1)*Y)+1000*Y := by ring
  have h4 : cnt+1 ≤ Y := le_trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos S) 4)) hY
  rw [e]
  omega

/-- The reader contract only reads the memory below `top` and only grows with the live set. -/
theorem h2q3k1c_operOK_frame {lim : Limits} {P : Program} {pOper L : ℕ} {right : Bool} {run : ℤ}
    {ctx top fuel : ℕ} {operand : WalshOperandWords L → ℤ} {μ₀ μ₁ : ℕ → ℤ} {live₀ live₁ : Set ℤ}
    (h : H2Q3KOperOK lim P pOper L right run ctx top fuel operand μ₀ live₀)
    (hSame : ∀ z < top, μ₁ z = μ₀ z) (hLive : live₀ ⊆ live₁) :
    H2Q3KOperOK lim P pOper L right run ctx top fuel operand μ₁ live₁ := by
  intro d np op powers binLen fr u mem r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  exact h d np op powers binLen fr u mem r h1 h2 h3 (fun z hz => (h4 z hz).trans (hSame z hz))
    (hLive.trans h5) h6 h7 h8 h9 h10 h11 h12

theorem h2q3k1c_obs_spec (Q : H2MDictReq) (ps : PlanStage) (ca cb : ℕ) :
    ∀ (A : H2Q3KAddr) (P : Program) (base : ℕ),
    (∀ i : Fin 1, (fun (A : H2Q3KAddr) (_ : Fin 1) => A.obs) A i = base + (![0] : Fin 1 → ℕ) i) →
    Installed P base [h2q3k1cBody A] →
    (H2Q3KOctxSpec Q ps ca A P ∧ H2Q3KDictSpec Q ps cb A P) →
    H2Q3KObsSpec Q ps (2*ca+2*cb*(ca+1)+1000) A P := by
  intro A P base hown hinst ⟨hOctx, hDict⟩
  intro lim d x _ hp hn source plan b hb mem live o z values w hRec hStd hd hfv hvw hws hW
  have hA : A.obs = base := by simpa using hown 0
  have hP : P[A.obs]? = some (h2q3k1cBody A) := by
    rw [hA]; simpa using hinst 0 (by simp)
  obtain ⟨hSeg, hDense, hfrw, hr9, hWords, hRep, hSt⟩ := id hRec
  obtain ⟨wSeg, wDense, wf1, wf2, wRed, wNat, wF, wC, wV, wP⟩ := id hWords
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, dSeg, dDense, dfr, -⟩ := id wNat
  have hCW : h2Q3KColWs o.D = ((h2QSites x hp)+8)*((h2QSites x hp)+8)*(o.D.count*64+4160) := by
    unfold h2Q3KColWs; ring
  have m1 : mem (o.r₀+1) = (o.rw : ℤ) := by simpa using hSeg 1 (by simp)
  have m4 : mem (o.r₀+6) = (o.D.count : ℤ) := by simpa using hSeg 6 (by simp)
  have m2 : mem (o.rw+2) = (o.dsc : ℤ) := by simpa using wSeg 2 (by simp)
  have m3 : mem o.dsc = ((h2QSites x hp) : ℤ) := by simpa using dSeg 0 (by simp)
  have l1 : ((o.r₀+1 : ℕ) : ℤ) ∈ live := by
    have := hDense 1 (by norm_num) (by norm_num); simpa using this
  have l4 : ((o.r₀+6 : ℕ) : ℤ) ∈ live := by
    have := hDense 6 (by norm_num) (by norm_num); simpa using this
  have l2 : ((o.rw+2 : ℕ) : ℤ) ∈ live := by
    have := wDense 2 (by norm_num) (by norm_num); simpa using this
  have l3 : (o.dsc : ℤ) ∈ live := by
    have := dDense 0 (by norm_num) (by norm_num); simpa using this
  have hCWsp : 3*h2Q3KColWs o.D+2*o.D.count ≤ lim.space := by omega
  obtain ⟨Ta, Tb, hTa, hTb, hT0⟩ := h2q3k1c_time ca cb o.D.count (h2QSites x hp) (h2Q3KY o.D) (Nat.le_add_right _ _)
  refine IMeets.of_body hP ?_
  unfold h2q3k1cBody
  refine IEnds.mono (T := 2*Ta+2*Tb+60*o.D.count+1000) ?_ hT0 (fun _ _ h => h)
  have hsw := hStd.space_le
  have hW' : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  refine h2q3k1cSetup_iends (r0 := o.r₀) (rw := o.rw) (dsc := o.dsc) (S := h2QSites x hp) (cnt := o.D.count) hStd
    (by simp [frame]) m1 m2 m3 m4 l1 l2 l3 l4 (by omega) (by omega) (by omega)
    (by rw [← hCW]; omega) (by omega) ?_
  intro σa hmem h0 hlocs h5 h6
  have e1 : σa.loc 1 = (z.val : ℤ) := by rw [hlocs 1 (by norm_num)]; simp [frame]
  have e2 : σa.loc 2 = (values : ℤ) := by rw [hlocs 2 (by norm_num)]; simp [frame]
  have e3 : σa.loc 3 = (w : ℤ) := by rw [hlocs 3 (by norm_num)]; simp [frame]
  rw [← hCW] at h6
  have hmem' : σa.mem = mem := hmem
  have hCbig : 4160 ≤ h2Q3KColWs o.D := by
    rw [hCW]; exact h2q3k1c_colws_big (h2QSites x hp) o.D.count
  have hW0 : (0 : ℤ) ≤ lim.word := by have := hStd.const_le; omega
  have hW1 : (1 : ℤ) ≤ lim.word := by have := hStd.const_le; omega
  have hfw : o.fr₀ ≤ w := by omega
  -- the first context
  have I1 := hOctx lim (d+1) hn source plan b hb mem live o z false w hRec hStd (by omega) hfw
    (by omega) hW
  refine IEnds.callThenP5 (p := A.octx) (x := 7) (args := [v 0, v 1, k 0, v 3])
    (by rw [hmem']; exact I1) ?_ ?_ ?_ (by omega) (by simp [Expr.cost]; omega) ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [Expr.Safe] <;> omega
  · simp [Expr.val, h0, e1, e3]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact reads_reg (by decide)
  intro ret μ1 r1 ⟨hSO1, hL1, ctx1, run1, hs1, hd1, hr1, hc1, hop1⟩
  have hRec1 : o.Rec Q ps lim hn source plan b hb μ1 r1 :=
    h2q3k1c_rec_frame hRec (fun z hz => hSO1 z (Or.inl (by omega))) hL1
  have hC6 : σa.loc 6 = ((h2Q3KColWs o.D : ℕ) : ℤ) := by rw [h6, hCW]
  have hCsp : h2Q3KColWs o.D ≤ lim.space := by omega
  -- oc2 := w + ColWs
  refine h2q3k1c_setI (z := ((w+h2Q3KColWs o.D : ℕ) : ℤ)) ?_ (by simp [Expr.cost]; omega) ?_
  · exact IPR.addN (za := w) (zb := h2Q3KColWs o.D) (IPR.var (by simp [e3]))
      (IPR.var (by simp [hC6])) (hW' _ (by omega))
  -- the second context
  have I2 := hOctx lim (d+1) hn source plan b hb μ1 r1 o z true (w+h2Q3KColWs o.D) hRec1 hStd
    (by omega) (by omega) (by omega) hW
  refine IEnds.callThenP5 (p := A.octx) (x := 7) (args := [v 0, v 1, k 1, v 8]) I2 ?_ ?_ ?_
    (by omega) (by simp [Expr.cost]; omega) ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [Expr.Safe] <;> omega
  · simp [Expr.val, h0, e1]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact reads_reg (by decide)
  intro ret2 μ2 r2 ⟨hSO2, hL2, ctx2, run2, hs2, hd2, hr2, hc2, hop2⟩
  have hRec2 : o.Rec Q ps lim hn source plan b hb μ2 r2 :=
    h2q3k1c_rec_frame hRec1 (fun z hz => hSO2 z (Or.inl (by omega))) hL2
  have hC8 : ((w+h2Q3KColWs o.D : ℕ) : ℤ) = ((w+h2Q3KColWs o.D : ℕ) : ℤ) := rfl
  refine h2q3k1c_setI (z := ((w+h2Q3KColWs o.D+h2Q3KColWs o.D : ℕ) : ℤ)) ?_
    (by simp [Expr.cost]; omega) ?_
  · exact IPR.addN (za := w+h2Q3KColWs o.D) (zb := h2Q3KColWs o.D) (IPR.var (by simp))
      (IPR.var (by simp [hC6])) (hW' _ (by omega))
  refine h2q3k1c_setI (z := ((w+h2Q3KColWs o.D+h2Q3KColWs o.D+o.D.count : ℕ) : ℤ)) ?_
    (by simp [Expr.cost]; omega) ?_
  · exact IPR.addN (za := w+h2Q3KColWs o.D+h2Q3KColWs o.D) (zb := o.D.count) (IPR.var (by simp))
      (IPR.var (by simp [h5])) (hW' _ (by omega))
  refine h2q3k1c_setI (z := ((w+h2Q3KColWs o.D+h2Q3KColWs o.D+o.D.count+o.D.count : ℕ) : ℤ)) ?_
    (by simp [Expr.cost]; omega) ?_
  · exact IPR.addN (za := w+h2Q3KColWs o.D+h2Q3KColWs o.D+o.D.count) (zb := o.D.count)
      (IPR.var (by simp)) (IPR.var (by simp [h5])) (hW' _ (by omega))
  -- the words facts
  obtain ⟨hs1', hpn, hsp⟩ := h2q3kw_of_rec hRec
  obtain ⟨B, hBop, hBW, hDV⟩ := h2Q3K_words hn hs1' hsp source plan b hb
  have hBW' : (((B+1)*16^(h2QSites x hp+1) : ℕ) : ℤ) ≤ lim.word := le_trans hBW hW
  have hs1f : Seg μ2 w [ctx1, run1] := h2q3k1c_seg_frame (fr := w+h2Q3KColWs o.D) hs1 (by simp; omega)
    (fun z hz => hSO2 z (Or.inl (by omega)))
  have hd1f : oracleLightDenseSpan r2 w 2 := h2q3_dense_mono hL2 hd1
  have hop1f := h2q3k1c_operOK_frame hop1 (fun z hz => hSO2 z (Or.inl (by omega))) hL2
  have I3 := hDict lim (d+1) hn source plan b hb μ2 r2 o false (h2Q3KOp hn source plan b hb z false)
    B w ctx1 (ca*(h2QSites x hp+1)^3) (w+h2Q3KColWs o.D+h2Q3KColWs o.D)
    (w+h2Q3KColWs o.D+h2Q3KColWs o.D+o.D.count+o.D.count) run1 hRec2 hStd (by omega) hs1f hd1f
    hfw hop1f hr1 hc1 (hBop z false) hBW' (by omega) (by omega) (by omega) hW
  refine IEnds.callThenP5 (p := A.dict) (x := 7) (args := [v 0, v 3, k 0, v 9, v 11]) I3 ?_ ?_ ?_
    (by omega) (by simp [Expr.cost]; omega) ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [Expr.Safe] <;> omega
  · simp [Expr.val, h0, e3]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> exact reads_reg (by decide)
  intro ret3 μ3 r3 ⟨hSA3, hL3, hdn3, hv3⟩
  have hRec3 : o.Rec Q ps lim hn source plan b hb μ3 r3 :=
    h2q3k1c_rec_frame hRec2 (fun z hz => hSA3 z ⟨Or.inl (by omega), Or.inl (by omega)⟩)
      hL3
  have hs2f : Seg μ3 (w+h2Q3KColWs o.D) [ctx2, run2] :=
    h2q3k1c_seg_frame (fr := w+h2Q3KColWs o.D+h2Q3KColWs o.D) hs2 (by simp; omega)
      (fun z hz => hSA3 z ⟨Or.inl (by omega), Or.inl (by omega)⟩)
  have hd2f : oracleLightDenseSpan r3 (w+h2Q3KColWs o.D : ℕ) 2 := h2q3_dense_mono hL3 hd2
  have hop2f := h2q3k1c_operOK_frame hop2
    (fun z hz => hSA3 z ⟨Or.inl (by omega), Or.inl (by omega)⟩) hL3
  have I4 := hDict lim (d+1) hn source plan b hb μ3 r3 o true (h2Q3KOp hn source plan b hb z true)
    B (w+h2Q3KColWs o.D) ctx2 (ca*(h2QSites x hp+1)^3)
    (w+h2Q3KColWs o.D+h2Q3KColWs o.D+o.D.count)
    (w+h2Q3KColWs o.D+h2Q3KColWs o.D+o.D.count+o.D.count) run2 hRec3 hStd (by omega) hs2f hd2f
    (by omega) hop2f hr2 hc2 (hBop z true) hBW' (by omega) (by omega) (by omega) hW
  refine IEnds.callThenP5 (p := A.dict) (x := 7) (args := [v 0, v 8, k 1, v 10, v 11]) I4 ?_ ?_ ?_
    (by omega) (by simp [Expr.cost]; omega) ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [Expr.Safe] <;> omega
  · simp [Expr.val, h0]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> exact reads_reg (by decide)
  intro ret4 μ4 r4 ⟨hSA4, hL4, hdn4, hv4⟩
  classical
  let Af : ℕ → ℤ := fun j => if hj : j < o.D.count then
    h2Q3KDictVal o.D false (h2Q3KOp hn source plan b hb z false) (h2Q3KLeaf o.D ⟨j, hj⟩) else 0
  let Bf : ℕ → ℤ := fun j => if hj : j < o.D.count then
    h2Q3KDictVal o.D true (h2Q3KOp hn source plan b hb z true) (h2Q3KLeaf o.D ⟨j, hj⟩) else 0
  have hmL : ∀ j < o.D.count, μ4 (w+h2Q3KColWs o.D+h2Q3KColWs o.D+j) = Af j := by
    intro j hj
    rw [hSA4 _ ⟨Or.inl (by omega), Or.inl (by omega)⟩, hv3 ⟨j, hj⟩]
    simp [Af, hj]
  have hmR : ∀ j < o.D.count, μ4 (w+h2Q3KColWs o.D+h2Q3KColWs o.D+o.D.count+j) = Bf j := by
    intro j hj
    rw [hv4 ⟨j, hj⟩]
    simp [Bf, hj]
  have hlL : ∀ j < o.D.count, ((w+h2Q3KColWs o.D+h2Q3KColWs o.D+j : ℕ) : ℤ) ∈ r4 := by
    intro j hj
    have := hdn3 (j : ℤ) (Int.natCast_nonneg _) (by exact_mod_cast hj)
    push_cast at this ⊢
    exact hL4 this
  have hlR : ∀ j < o.D.count, ((w+h2Q3KColWs o.D+h2Q3KColWs o.D+o.D.count+j : ℕ) : ℤ) ∈ r4 := by
    intro j hj
    have := hdn4 (j : ℤ) (Int.natCast_nonneg _) (by exact_mod_cast hj)
    push_cast at this ⊢
    exact this
  have hprod : ∀ j < o.D.count, |Af j * Bf j| ≤ lim.word := by
    intro j hj
    have := (hDV o.D z (h2Q3KLeaf o.D ⟨j, hj⟩) false).2
    simp only [Af, Bf, hj, dif_pos]
    exact le_trans this hW
  refine IEnds.mono (h2q3k1cLoop_iends (values := values) (cnt := o.D.count)
    (uL := w+h2Q3KColWs o.D+h2Q3KColWs o.D) (uR := w+h2Q3KColWs o.D+h2Q3KColWs o.D+o.D.count)
    Af Bf hStd (by simp [e2]) (by simp [h5]) (by simp) (by simp) (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (Or.inl (by omega)) hmL hmR hlL hlR hprod) (by simp [Expr.cost]; omega) ?_
  rintro σ' r' ⟨hm5, hl5, hs5, -⟩
  refine ⟨fun y ⟨hy1, hy2⟩ => ?_, hL1.trans (hL2.trans (hL3.trans (hL4.trans hs5))), ?_, fun j => ?_⟩
  · rw [hm5 y, if_neg (by omega)]
    show μ4 y = mem y
    rw [hSA4 y ⟨(by omega), (by omega)⟩, hSA3 y ⟨(by omega), (by omega)⟩,
      hSO2 y (by omega), hSO1 y (by omega)]
  · intro i hi0 hi
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
    have := hl5 n (by exact_mod_cast hi)
    simpa using this
  · have hj := j.2
    rw [hm5, if_pos ⟨by omega, by omega⟩]
    simp only [Nat.add_sub_cancel_left, Af, Bf, hj, dif_pos]
    rw [h2Q3K_obs_eq]
def h2q3k1cPart (Q : H2MDictReq) (ps : PlanStage) (ca cb : ℕ) :
    H2Q3KPart 1 (fun A _ => A.obs) (fun A P => H2Q3KOctxSpec Q ps ca A P ∧ H2Q3KDictSpec Q ps cb A P)
      (H2Q3KObsSpec Q ps (2*ca+2*cb*(ca+1)+1000)) where
  lib A := [h2q3k1cBody A]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := h2q3k1c_obs_spec Q ps ca cb

/-- (F1c, M) -/
theorem h2Q3K_k1c_obs_done : type_of% @h2Q3K_k1c_obs :=
  fun Q ps ca cb => ⟨2*ca+2*cb*(ca+1)+1000, ⟨h2q3k1cPart Q ps ca cb⟩⟩

end
end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2Q3K_k1c_obs_done

end

/-! ### merged from `FrontierH2_Q3_DictBankKCapsMain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill caps: the arithmetic
-/

set_option linter.style.haveILetI false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3kc_pb_unfold (s k : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    ∃ PP : ℕ, 1 ≤ PP ∧ (x.s+1)*(x.p+1) ≤ PP ∧ polyBound s k (foldedScratchOracleTask.pars x) =
      2^s*PP^k := by
  obtain ⟨u, hu⟩ : ∃ u, foldedScratchOracleTask.pars x = [x.n, u, x.s, x.p] := ⟨_, rfl⟩
  rw [hu]
  unfold Light.polyBound
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  refine ⟨(x.n+1)*((u+1)*((x.s+1)*(x.p+1))), Nat.one_le_iff_ne_zero.mpr (by positivity), ?_, rfl⟩
  exact le_trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < u+1))
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < x.n+1))

/-- The size facts: `S+8 ≤ 128·PP`, `5^S ≤ 2^144·PP^36`. -/
theorem h2q3kc_sizes (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (PP : ℕ)
    (hq : (x.s+1)*(x.p+1) ≤ PP) :
    h2QSites x hp+8 ≤ 128*PP ∧ 5^(h2QSites x hp) ≤ 2^144*PP^36 := by
  have h1 : h2QSites x hp ≤ 24*(mid x hp+1) := by
    have := h2Q3_sites_le x hp
    exact_mod_cast this
  have h4 := h2Q3S_four_mid x hp
  have hm : mid x hp < 4^(mid x hp) := Nat.lt_pow_self (by norm_num)
  have hPP : 1 ≤ PP := le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) hq
  refine ⟨by nlinarith, ?_⟩
  have h2 := h2Q3S_two_sites x hp
  have h3 : ((x.s+1)*(x.p+1))^12 ≤ PP^12 := Nat.pow_le_pow_left hq _
  calc 5^(h2QSites x hp) ≤ 8^(h2QSites x hp) := Nat.pow_le_pow_left (by norm_num) _
    _ = (2^(h2QSites x hp))^3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ (2^48*PP^12)^3 := Nat.pow_le_pow_left (h2.trans (by
        calc 2^48*((x.s+1)*(x.p+1))^12 ≤ 2^48*PP^12 := Nat.mul_le_mul_left _ h3)) _
    _ = 2^144*PP^36 := by ring

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankKCapsDone` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill caps (`h2Q3K_caps`)
-/

set_option linter.style.haveILetI false
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3kc_mono2 {PP m m' j j' : ℕ} (hPP : 1 ≤ PP) (h1 : m ≤ m') (h2 : j ≤ j') :
    2^m*PP^j ≤ 2^m'*PP^j' :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h1) (Nat.pow_le_pow_right hPP h2)

/-- Pure arithmetic of the caps. -/
theorem h2q3kc_arith (PP a S mid tags cols L : ℕ) (hPP : 1 ≤ PP) (ha : 1 ≤ a)
    (hS : S+8 ≤ 128*PP) (hmid : mid ≤ S) (h5 : a ≤ 2^144*PP^36)
    (hL : L ≤ PP) (hT : tags*(cols*a) ≤ 2^4096*PP^4096) :
    (tags*cols+1)*((a+1)*(S+1)^4+L)+tags*(cols*a) ≤ 2^5000*PP^5000 ∧
    tags*(cols*a)+4*(64*(a+1)*(S+8)^2+4096*(S+8)^2)+(2*mid+1)^2+20*mid+64 ≤ 2^5000*PP^5000 := by
  have hP1 : 1 ≤ PP^36 := Nat.one_le_pow _ _ hPP
  have hP2 : 1 ≤ PP^2 := Nat.one_le_pow _ _ hPP
  have hP4 : 1 ≤ PP^4 := Nat.one_le_pow _ _ hPP
  have hcols : tags*cols ≤ 2^4096*PP^4096 :=
    le_trans (by nlinarith [Nat.zero_le (tags*cols)]) hT
  have hA : a+1 ≤ 2^145*PP^36 := by
    have : 1 ≤ 2^144*PP^36 := by nlinarith [Nat.one_le_two_pow (n := 144)]
    calc a+1 ≤ 2^144*PP^36+2^144*PP^36 := by omega
      _ = 2^145*PP^36 := by ring
  have hS1 : (S+1)^4 ≤ 2^28*PP^4 := by
    calc (S+1)^4 ≤ (128*PP)^4 := Nat.pow_le_pow_left (by omega) _
      _ = 2^28*PP^4 := by ring
  have hS8 : (S+8)^2 ≤ 2^14*PP^2 := by
    calc (S+8)^2 ≤ (128*PP)^2 := Nat.pow_le_pow_left (by omega) _
      _ = 2^14*PP^2 := by ring
  have hB : 1 ≤ 2^4096*PP^4096 := by
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  constructor
  · have hPP40 : PP ≤ PP^40 := by simpa using Nat.pow_le_pow_right hPP (show 1 ≤ 40 by norm_num)
    have hY : (a+1)*(S+1)^4+L ≤ 2^174*PP^40 := by
      have g1 : (a+1)*(S+1)^4 ≤ (2^145*PP^36)*(2^28*PP^4) := Nat.mul_le_mul hA hS1
      have g2 : (2^145*PP^36)*(2^28*PP^4) = 2^173*PP^40 := by ring
      have g3 : PP ≤ 2^173*PP^40 :=
        le_trans hPP40 (Nat.le_mul_of_pos_left _ (by positivity))
      have g4 : 2^174 = 2*2^173 := by norm_num
      rw [g4, mul_assoc]; omega
    have e1 : (tags*cols+1)*((a+1)*(S+1)^4+L) ≤ (2*(2^4096*PP^4096))*(2^174*PP^40) :=
      Nat.mul_le_mul (by omega) hY
    have e2 : (2*(2^4096*PP^4096))*(2^174*PP^40) = 2^4271*PP^4136 := by ring
    have e3 : 2^4271*PP^4136 ≤ 2^4999*PP^5000 := h2q3kc_mono2 hPP (by norm_num) (by norm_num)
    have e4 : 2^4096*PP^4096 ≤ 2^4999*PP^5000 := h2q3kc_mono2 hPP (by norm_num) (by norm_num)
    have e5 : 2*(2^4999*PP^5000) = 2^5000*PP^5000 := by ring
    omega
  · have c1 : 64*(a+1)*(S+8)^2+4096*(S+8)^2 ≤ 2^4096*PP^4096 := by
      have f1 : 64*(a+1)*(S+8)^2 ≤ 64*(2^145*PP^36)*(2^14*PP^2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hA) hS8
      have f2 : 4096*(S+8)^2 ≤ 4096*(2^14*PP^2) := Nat.mul_le_mul_left _ hS8
      have f3 : 64*(2^145*PP^36)*(2^14*PP^2) = 2^165*PP^38 := by ring
      have f4 : 4096*(2^14*PP^2) = 2^26*PP^2 := by ring
      have f5 : 2^165*PP^38 ≤ 2^4095*PP^4096 := h2q3kc_mono2 hPP (by norm_num) (by norm_num)
      have f6 : 2^26*PP^2 ≤ 2^4095*PP^4096 := h2q3kc_mono2 hPP (by norm_num) (by norm_num)
      have f7 : 2*(2^4095*PP^4096) = 2^4096*PP^4096 := by ring
      omega
    have c2 : (2*mid+1)^2 ≤ 2^4096*PP^4096 := by
      have g1 : (2*mid+1)^2 ≤ (257*PP)^2 := Nat.pow_le_pow_left (by omega) _
      have g2 : (257*PP)^2 = 257^2*PP^2 := by ring
      have g3 : 257^2*PP^2 ≤ 2^4096*PP^4096 :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hPP (by norm_num))
      omega
    have c3 : 20*mid ≤ 2^4096*PP^4096 := by
      have : 20*mid ≤ 2560*PP := by omega
      have g3 : 2560*PP ≤ 2^4096*PP^4096 :=
        Nat.mul_le_mul (by norm_num) (by simpa using Nat.pow_le_pow_right hPP (show 1 ≤ 4096 by norm_num))
      omega
    have e5 : 8*(2^4096*PP^4096) ≤ 2^5000*PP^5000 := by
      have : 8*(2^4096*PP^4096) = 2^4099*PP^4096 := by ring
      rw [this]; exact h2q3kc_mono2 hPP (by norm_num) (by norm_num)
    omega

theorem h2q3kc_pb_all (x : OracleInst) [NeZero x.p] :
    ∃ PP : ℕ, 1 ≤ PP ∧ (x.s+1)*(x.p+1) ≤ PP ∧ x.n+1 ≤ PP ∧ ∀ s k,
      polyBound s k (foldedScratchOracleTask.pars x) = 2^s*PP^k := by
  obtain ⟨u, hu⟩ : ∃ u, foldedScratchOracleTask.pars x = [x.n, u, x.s, x.p] := ⟨_, rfl⟩
  refine ⟨(x.n+1)*((u+1)*((x.s+1)*(x.p+1))), Nat.one_le_iff_ne_zero.mpr (by positivity), ?_, ?_, ?_⟩
  · exact le_trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < u+1))
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < x.n+1))
  · exact Nat.le_mul_of_pos_right _ (by positivity)
  · intro s k
    rw [hu]
    unfold Light.polyBound
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem h2Q3K_caps_done : type_of% @h2Q3K_caps := by
  intro Q ps
  refine ⟨5000, 5000, ?_⟩
  intro lim x _ hp hn source plan b hb mem live o hRec
  obtain ⟨PP, hPP, hq, hqn, hpb⟩ := h2q3kc_pb_all x
  have hW := hRec.2.2.2.2.1
  have hT : o.D.tags*(o.D.cols*o.D.count) ≤ polyBound h2Q3ValK h2Q3ValK (foldedScratchOracleTask.pars x) :=
    hW.2.2.2.2.2.2.2.2.1.trans (h2Q3_polyBound_n_le _ _ x)
  rw [hpb] at hT
  have hcard : @Fintype.card o.D.I o.D.fin = h2QSites x hp := by
    letI := o.D.fin
    rw [Fintype.card_congr o.e, Fintype.card_fin]
  have hc5 := h2q3kc_count_le o.D
  rw [hcard] at hc5
  obtain ⟨hS8, h5⟩ := h2q3kc_sizes x hp PP hq
  have hmid : mid x hp ≤ h2QSites x hp := by unfold h2QSites; omega
  have hA := h2q3kc_arith PP o.D.count (h2QSites x hp) (mid x hp) o.D.tags o.D.cols
    (Nat.log 2 x.n+1) hPP
    (h2q3kc_count_pos o.D) hS8 hmid (hc5.trans h5) (le_trans (Nat.succ_le_succ (Nat.log_le_self 2 x.n)) hqn) (by simpa [h2Q3ValK] using hT)
  rw [hpb]
  refine ⟨?_, ?_, ?_⟩
  · unfold h2Q3KFillWork; exact hA.1
  · unfold h2Q3KFillCells h2Q3KColWs; exact hA.2
  · unfold h2Q3KW
    calc _ ≤ polyBound 4096 4096 (foldedScratchOracleTask.pars x) := h2Q3_polyBound_n_le _ _ x
      _ = 2^4096*PP^4096 := hpb _ _
      _ ≤ 2^5000*PP^5000 := h2q3kc_mono2 hPP (by norm_num) (by norm_num)

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2Q3K_caps_done

end

/-! ### merged from `FrontierH2_Q3_DictBankLFinal` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank: the links and zeta parts, from their proved pieces

`h2Q3K_k2_links_of_parts` and `h2Q3K_k3_szeta_of_parts` compose the parts from stubs. Here the
same compositions use only `_done` versions.

## Pattern (for k1a/k1b and other parts)

A `h2q3kNPart` def or `_of_parts` theorem is sorry-dependent if its body mentions any stub
(shown by `#print axioms`), even when the stub's `_done` exists. Fix without editing Fmt/Parts:
1. Restate each *intermediate lemma* that mentions a stub (here `h2Q3K_imeets_restrict`, which uses
   `h2Q3K_iexec_restrict`) as `..._final`, copying the proof with the `_done` stub.
2. Restate each part def (`h2q3k2PartF`, `h2q3k3PartF`), copying the body and replacing every stub
   with its `_done` (`h2Q3K_imeets_restrict_final`, `h2Q3KT_links_done`,
   `h2Q3K3_sweep_done`, `h2Q3K3_entry_done`). The type uses only defs, so it is unchanged.
3. Re-prove `_done` of the keyed statement from the `_done` body stubs and the `F` part defs.
Proved (sorry-free) helpers such as `h2q3k2_installed`, `h2q3k2_mono`, `h2q3k3_installed`
are reused as is (check with `#print axioms`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2Q3K_imeets_restrict_final {lim : Limits} {top : ℕ} (htop : top ≤ lim.space)
    {P : Program}
    {p d : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ}
    {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} (h : IMeets (h2Q3KLim lim top) P p d vals μ r T R) :
    IMeets lim P p d vals μ r T (fun ret μ' r' => R ret μ' r' ∧ ∀ z, top ≤ z → μ' z = μ z) := by
  obtain ⟨body, hb, σ', c, r', he, hc, hq⟩ := h
  obtain ⟨he', hup⟩ := h2Q3K_iexec_restrict_done htop he
  exact ⟨body, hb, σ', c, r', he', hc, hq, hup⟩

def h2q3k2PartF (Q : H2MDictReq) (ps : PlanStage) (c : ℕ)
    (hB : ∀ (A : H2Q3K2Addr) (P : Program), P[A.top]? = some (h2q3k2Body A.pow A.entry) →
      H2Q3K2LeafOK A P → H2Q3K2BodySpec Q ps c A P) :
    H2Q3KPart 1 (fun A _ => A.links) (fun _ _ => True) (H2Q3KLinksSpec Q ps c) where
  lib A := h2q3k2Lib (A.links-23)
  len := 24
  hlen _ := by simp [h2q3k2Lib, h2q3k2Leaves]
  ent := ![23]
  spec A P base hown hinst _ := by
    have hA : A.links = base+23 := by simpa using hown 0
    rw [show A.links-23 = base by omega] at hinst
    obtain ⟨hL, hT⟩ := h2q3k2_installed hinst
    have gB := hB _ P hT hL
    intro lim d x _ hp hn source plan b hb mem live o lk dst zc w hRec hStd hd h1 h2 h3 h4 h5 hW
    have hI := h2Q3K_imeets_restrict_final h3
      (gB lim d hn source plan b hb mem live o lk dst zc w hRec hStd hd h1 h2 h3 h4 h5 hW)
    have htop : (h2q3k2Addr base).top = A.links := by simp [h2q3k2Addr, hA]
    rw [htop] at hI
    refine hI.mono le_rfl ?_
    rintro _ μ' r' ⟨⟨hlow, hlive, hspan, hJ⟩, hup⟩
    refine ⟨?_, hlive, hspan, h2Q3KT_links_done o.D o.e (h2q3k2_mono hRec) hJ⟩
    rintro y ⟨hy1, hy2⟩
    rcases hy2 with hy | hy
    · exact hlow y hy hy1
    · exact hup y hy

def h2q3k3PartF (c : ℕ) (hTop : ∀ (A : H2Q3K3Addr) (P : Program),
    P[A.top]? = some (h2q3k3TopBody A.entry A.sched) → H2Q3K3LeafOK A P →
    H2Q3K3EntrySpec A P → H2Q3K3TopSpec c A P) :
    H2Q3KPart 1 (fun A _ => A.szeta) (fun _ _ => True) (H2Q3KSzetaSpec c) where
  lib A := h2q3k3Lib (A.szeta-12)
  len := 13
  hlen _ := by simp [h2q3k3Lib, h2q3k3Leaves]
  ent := ![12]
  spec A P base hown hinst _ := by
    have hA : A.szeta = base+12 := by simpa using hown 0
    have hb : A.szeta-12 = base := by omega
    rw [hb] at hinst
    obtain ⟨hL, hS, hE, hT⟩ := h2q3k3_installed hinst
    have gS := h2Q3K3_sweep_done _ P hS hL
    have gE := h2Q3K3_entry_done _ P hE hL gS
    exact (hTop _ P hT hL gE).2 A (by simp [h2q3k3Addr, hA])

theorem h2Q3K_k2_links_done : type_of% @h2Q3K_k2_links := by
  intro Q ps
  obtain ⟨c, hB⟩ := h2Q3K2_body_done Q ps
  exact ⟨c, ⟨h2q3k2PartF Q ps c hB⟩⟩

theorem h2Q3K_k3_szeta_done : type_of% @h2Q3K_k3_szeta := by
  obtain ⟨c, hTop⟩ := h2Q3K3_top_done
  exact ⟨c, ⟨h2q3k3PartF c hTop⟩⟩

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2Q3K_k2_links_done
#print axioms APSPResearch.Frontier.h2Q3K_k3_szeta_done
#print axioms APSPResearch.Frontier.h2Q3K_k5_driver_done
#print axioms APSPResearch.Frontier.h2Q3K_k4_store_done
#print axioms APSPResearch.Frontier.h2Q3K_k1c_obs_done
#print axioms APSPResearch.Frontier.h2Q3K_caps_done

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aLocGood` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `loc`: the good-table helper `lGood`

`h2Q3K1a2_lGood_done`. The body (`GoodLib`..`GoodRun`) runs under the limits `⟨word, scr+goodScr,
depth⟩`, where nothing can be written at or above `scr+goodScr`; restricting those limits
(`h2Q3K_imeets_restrict_final`) gives the upper frame.

Files: `GoodLib` (code, callee facts), `GoodCat` (catalog call, masks), `GoodPre` (prefix run),
`GoodLoop` (scatter loop), `GoodMath` (final memory, cost), `GoodRun` (the run).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false

noncomputable section

/-- The `lGood` helper. -/
def h2q3k1alGood : H2Q3K1a2Help (·.a3) (H2Q3K1a2LGoodSpec 1000000) where
  lib A := h2q3k1lgLib A.a3
  len := 35
  hlen _ := h2q3k1lgLib_length _
  ent := ![0]
  spec A P base hown hinst _ := by
    have hA : A.a3 = base := by simpa using hown 0
    subst hA
    intro lim d M k lc scr mem live hStd hd hw hG hlc hsc
    have hS' : Std (h2Q3KLim lim (scr+h2q3k1a2GoodScr (M+k))) :=
      ⟨le_trans (by exact_mod_cast hsc) hStd.space_le, hStd.const_le⟩
    have hrun := h2q3k1lg_run (lim := h2Q3KLim lim (scr+h2q3k1a2GoodScr (M+k))) (P := P)
      (d := d) (b := A.a3) (M := M) (k := k) (lc := lc) (scr := scr) (mem := mem) (live := live)
      hinst hS' hd rfl hw hG (by omega)
    refine (h2Q3K_imeets_restrict_final hsc hrun).mono le_rfl ?_
    rintro _ μ' r' ⟨⟨h1, h2, h3, h4⟩, h5⟩
    exact ⟨h1, h2, h5, h3, h4⟩

theorem h2q3k1al_lGood : ∃ c : ℕ, Nonempty (H2Q3K1a2Help (·.a3) (H2Q3K1a2LGoodSpec c)) :=
  ⟨1000000, ⟨h2q3k1alGood⟩⟩

theorem h2q3k1al_lGood_done : type_of% @h2Q3K1a2_lGood := h2q3k1al_lGood

#print axioms h2q3k1al_lGood_done

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_DictBankL1aLocTopLib` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `loc`: the driver `lTop` (code)

Library at `b`: `[top, ceil, choose]` (length 3). The helpers `lTab`, `lPass`, `lGood` live at
`a1, a2, a3`. Registers: `0 r₀, 1 oc, 2 M, 3 L, 4 k, 5 S, 6 S+8, 7 (S+8)², 8 lc, 9 cap, 10 cnt,
11 w, 12 tab1, 13 act1, 14 ctx1, 15 len1, 16 act2, 17 ctx2, 18 len2, 19 dst2, 20 ret`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false

noncomputable section

/-- `⌈10.107·M⌉`. -/
def h2q3k1ltCeil (M : ℕ) : ℕ := (10107*M+999)/1000

def h2q3k1ltPre (b : ℕ) : List Sm :=
  [.ld 2 (v 0 +' k 7), .call (b+1) [v 2] 3, .set 4 (v 3 -' v 2), .set 5 (v 3 +' v 3),
   .set 6 (v 5 +' k 8), .set 7 (v 6 *' v 6), .set 8 (v 1 +' (k 16 *' v 7)),
   .call (b+2) [v 3, v 2] 9, .ld 10 (v 0 +' k 6),
   .set 11 (v 8 +' v 5 *' v 5 +' v 10 +' v 10 +' v 10),
   .set 12 (v 11 +' (v 3 *' v 3)), .set 13 (v 12 +' (v 9 *' v 3)), .set 14 (v 13 +' v 9),
   .set 15 (v 3 *' v 3 +' v 9 *' v 3 +' v 9 +' k 7 +' v 2 +' v 2 +' v 2 *' v 2),
   .set 16 (v 11 +' (v 9 *' v 3)), .set 17 (v 16 +' v 9),
   .set 18 (v 9 *' v 3 +' v 9 +' k 7 +' v 2 +' v 2 +' v 2 *' v 2),
   .set 19 (v 8 +' (v 2 *' v 3)), .set 21 (k 0), .set 22 (k 1)]

def h2q3k1ltC1 (a1 : ℕ) : Stmt := .call a1 ([2, 3, 11, 15, 12, 11, 13, 14, 21].map v) 20
def h2q3k1ltC2 (a2 : ℕ) : Stmt := .call a2 ([2, 3, 9, 12, 13, 21, 21, 8, 14].map v) 20
def h2q3k1ltC3 (a1 : ℕ) : Stmt := .call a1 ([2, 3, 11, 18, 11, 8, 16, 17, 22].map v) 20
def h2q3k1ltC4 (a2 : ℕ) : Stmt := .call a2 ([4, 3, 9, 11, 16, 22, 22, 19, 17].map v) 20
def h2q3k1ltC5 (a3 : ℕ) : Stmt := .call a3 ([2, 4, 8, 11].map v) 20

def h2q3k1ltBody (b a1 a2 a3 : ℕ) : Stmt :=
  smStmt (h2q3k1ltPre b) ;; (h2q3k1ltC1 a1 ;; (h2q3k1ltC2 a2 ;; (h2q3k1ltC3 a1 ;;
    (h2q3k1ltC4 a2 ;; (h2q3k1ltC5 a3 ;; .skip)))))

def h2q3k1ltLib (b a1 a2 a3 : ℕ) : Program := [h2q3k1ltBody b a1 a2 a3, pcCeilBody, pcChooseBody]

theorem h2q3k1ltLib_length (b a1 a2 a3 : ℕ) : (h2q3k1ltLib b a1 a2 a3).length = 3 := rfl

/-- The oracles of the register calls (ceil, choose). -/
def h2q3k1ltE (b : ℕ) : SmEnv where
  O p vals _ := if p = b+1 then h2q3k1ltCeil (vals.getD 0 0) else
    (vals.getD 0 0).choose (vals.getD 1 0)
  Mf _ _ μ := μ
  Rf _ _ r := r
  Tc p vals := if p = b+1 then 10*h2q3k1ltCeil (vals.getD 0 0)+20 else
    vals.getD 1 0*(20*2^(vals.getD 0 0)+80)+60

/-- The layout numbers. -/
def h2q3k1ltLc (oc L : ℕ) : ℕ := oc+16*((L+L+8)*(L+L+8))
def h2q3k1ltW (oc L cnt : ℕ) : ℕ := h2q3k1ltLc oc L+(L+L)*(L+L)+cnt+cnt+cnt

theorem h2q3k1ltE_O (b p : ℕ) (vals : List ℕ) (μ : ℕ → ℤ) :
    (h2q3k1ltE b).O p vals μ = if p = b+1 then h2q3k1ltCeil (vals.getD 0 0) else
    (vals.getD 0 0).choose (vals.getD 1 0) := rfl
theorem h2q3k1ltE_Mf (b p : ℕ) (vals : List ℕ) (μ : ℕ → ℤ) : (h2q3k1ltE b).Mf p vals μ = μ := rfl
theorem h2q3k1ltE_Rf (b p : ℕ) (vals : List ℕ) (r : Set ℤ) : (h2q3k1ltE b).Rf p vals r = r := rfl
theorem h2q3k1ltE_Tc (b p : ℕ) (vals : List ℕ) :
    (h2q3k1ltE b).Tc p vals = if p = b+1 then 10*h2q3k1ltCeil (vals.getD 0 0)+20 else
    vals.getD 1 0*(20*2^(vals.getD 0 0)+80)+60 := rfl

/-- The registers after the prefix. -/
theorem h2q3k1lt_pre_run (b r₀ oc M cnt : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (hM : μ (r₀+7) = M)
    (hc : μ (r₀+6) = cnt) :
    let L := h2q3k1ltCeil M
    let s := smRun (h2q3k1ltE b) (h2q3k1ltPre b) (m3init [r₀, oc] μ r)
    s.ρ 0 = r₀ ∧ s.ρ 1 = oc ∧ s.ρ 2 = M ∧ s.ρ 3 = L ∧ s.ρ 4 = L-M ∧ s.ρ 8 = h2q3k1ltLc oc L ∧
    s.ρ 9 = L.choose M ∧ s.ρ 10 = cnt ∧ s.ρ 11 = h2q3k1ltW oc L cnt ∧
    s.ρ 12 = h2q3k1ltW oc L cnt+L*L ∧
    s.ρ 13 = h2q3k1ltW oc L cnt+L*L+L.choose M*L ∧
    s.ρ 14 = h2q3k1ltW oc L cnt+L*L+L.choose M*L+L.choose M ∧
    s.ρ 15 = L*L+L.choose M*L+L.choose M+7+M+M+M*M ∧
    s.ρ 16 = h2q3k1ltW oc L cnt+L.choose M*L ∧
    s.ρ 17 = h2q3k1ltW oc L cnt+L.choose M*L+L.choose M ∧
    s.ρ 18 = L.choose M*L+L.choose M+7+M+M+M*M ∧
    s.ρ 19 = h2q3k1ltLc oc L+M*L ∧ s.ρ 21 = 0 ∧ s.ρ 22 = 1 ∧ s.μ = μ ∧ s.r = r := by
  intro L s
  simp [s, L, h2q3k1ltPre, smRun, Sm.step, slEv, m3init, h2q3k1ltE_O, h2q3k1ltE_Mf,
    h2q3k1ltE_Rf, hM, hc, h2q3k1ltW, h2q3k1ltLc]

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierN` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate

theorem frontier_slabNeed_poly_done : type_of% @APSPResearch.Frontier.frontier_slabNeed_poly := by
  intro ps lo hi ds
  obtain ⟨s1,k1,h1⟩ := ps.need_poly
  obtain ⟨s2,k2,h2⟩ := lo.need_poly
  obtain ⟨s3,k3,h3⟩ := hi.need_poly
  obtain ⟨s4,k4,h4⟩ := ds.need_poly
  let S := max (max (max s1 s2) (max s3 s4)) 5
  let K := max (max (max k1 k2) (max k3 k4)) 4
  refine ⟨S+6, K, fun pars => ?_⟩
  let Q := (pars.map (·+1)).prod
  let b := polyBound S K pars
  have hb : 1 ≤ b := one_le_polyBound S K pars
  have m1 : polyBound s1 k1 pars ≤ b := polyBound_mono (by omega) (by omega) pars
  have m2 : polyBound s2 k2 pars ≤ b := polyBound_mono (by omega) (by omega) pars
  have m3 : polyBound s3 k3 pars ≤ b := polyBound_mono (by omega) (by omega) pars
  have m4 : polyBound s4 k4 pars ≤ b := polyBound_mono (by omega) (by omega) pars
  have hn : parN pars + 1 ≤ Q := oracleParam_le_prod pars 0
  have hQ4 : 28*(parN pars+1)^4 ≤ 32*b := calc
    _ ≤ 32*Q^4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hn _)
    _ = polyBound 5 4 pars := rfl
    _ ≤ b := polyBound_mono (by omega) (by omega) pars
    _ ≤ _ := by omega
  have hdouble : polyBound (S+6) K pars = 64*b := by
    rw [Nat.add_comm S 6, ← polyBound_mul S 6 K pars]; norm_num; rfl
  obtain ⟨a1,a2,a3⟩ := h1 pars
  obtain ⟨b1,b2,b3⟩ := h2 pars
  obtain ⟨c1,c2,c3⟩ := h3 pars
  obtain ⟨d1,d2,d3⟩ := h4 pars
  rw [hdouble]
  refine ⟨?_,?_,?_⟩
  · show max (max _ _) (max _ _) ≤ _
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> omega
  · show 28*(parN pars+1)^4 + _ ≤ _
    omega
  · show max (max _ _) (max _ _) + 1 ≤ _
    have : max (max (ps.need pars).depth (lo.need pars).depth) (max (hi.need pars).depth (ds.need pars).depth) ≤ b :=
      max_le (max_le (by omega) (by omega)) (max_le (by omega) (by omega))
    omega

#print axioms frontier_slabNeed_poly_done
end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

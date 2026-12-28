module

public import Submission.M110
public import Submission.M13
public import Submission.M165
public import Submission.M167
public import Submission.M172
public import Submission.M186
public import Submission.M188
public import Submission.M191
public meta import Submission.M3
public import Submission.M345
public import Submission.M357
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
# W16(a) affine kind RAM, K test: the RAM contract (`ModSr2LayAffineKindRamQKDone`)

Prefix `sr2lakqkd`. **`sr2lakqk_proc_done : type_of% @sr2lakqk_proc`**, from `sr2lakqk_meets`
(ModSr2LayAffineKindRamQKProc) and `sr2lakqk_valK_eq` (ModSr2LayAffineKindRamQKMath).

* Code: `sr2lnkrtEdBw 5 4 5 (base+1) (base+2) (base+3) 16 (sr2lakqkProg nb Wc tys)` with the
  maximal local width `Rm := Wc = sr2lakzwWc L n` (every `ρ` of a type is `≤ Wc`).
* Word bounds: `H ≤ 2^{17 nO}`, `B_β ≤ 2^{10ρ+17nO}`, `Π_{β<b} B_β ≤ 2^{10 RHO + 17 mO}`,
  `A ≤ 2^{5 dZ + 10 RHO + 17 mO} ≤ 2^{32 t}`; the tables are bounded by `Kc = 2^{27 Wc}(nb+Wc+2)`.
* Time: `TT ≤ (TB(1, Rc) + 940) · (NTb + 1) · Sz²`, using `17^dZ ≤ NTb` (`sr2lakqen_ntb`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option linter.unusedSectionVars false

/-! ## 1. Bounds on the K numerator -/


theorem sr2lakqkd_H_le (τ : Sr2lakTy) (vi : ℕ) : sr2lakqkH τ vi ≤ 2 ^ (17 * τ.nO) := by
  unfold sr2lakqkH sr2lktFix
  refine ((Finset.card_filter_le _ _).trans (Finset.card_le_univ _)).trans (le_of_eq ?_)
  rw [Fintype.card_eq_nat_card]
  simp [SrSites17, SrWord17, Sr2lktTab.nO, sr2lakqkTy, Sr2lakTy.nO, pow_mul]

theorem sr2lakqkd_17 (k : ℕ) : 17 ^ k ≤ 2 ^ (5 * k) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) k

theorem sr2lakqkd_B_le (lay : Sr2lakLay) (pre : List ℕ) (β kk : ℕ) :
    sr2lakqkB lay pre β kk ≤ 2 ^ (10 * (lay.ty β).rho + 17 * (lay.ty β).nO) := by
  unfold sr2lakqkB
  set ρ := (lay.ty β).rho
  calc _ ≤ ∑ _vi ∈ range (17 ^ ρ), 2 ^ (17 * (lay.ty β).nO) * 17 ^ ρ := by
        refine Finset.sum_le_sum fun vi _ => Nat.mul_le_mul (sr2lakqkd_H_le _ _) ?_
        have := Finset.prod_le_pow_card (range ρ)
          (fun r => sr2lakqkW lay pre (lay.off (·.rho) β + r) kk (sr2lakqkDg vi r)) 17
          (fun r _ => sr2lakqk_W_le _ _ _)
        simpa using this
    _ = 17 ^ ρ * 17 ^ ρ * 2 ^ (17 * (lay.ty β).nO) := by simp; ring
    _ ≤ 2 ^ (5 * ρ) * 2 ^ (5 * ρ) * 2 ^ (17 * (lay.ty β).nO) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul (sr2lakqkd_17 ρ) (sr2lakqkd_17 ρ)) le_rfl
    _ = _ := by rw [← pow_add, ← pow_add]; ring_nf

theorem sr2lakqkd_PB_le (lay : Sr2lakLay) (pre : List ℕ) (kk : ℕ) {b : ℕ} (hb : b ≤ lay.nB) :
    sr2lakqkPB lay pre kk b ≤ 2 ^ (10 * lay.RHO + 17 * lay.mO) := by
  unfold sr2lakqkPB
  calc _ ≤ ∏ β ∈ range b, 2 ^ (10 * (lay.ty β).rho + 17 * (lay.ty β).nO) :=
        Finset.prod_le_prod' fun β _ => sr2lakqkd_B_le lay pre β kk
    _ = 2 ^ (∑ β ∈ range b, (10 * (lay.ty β).rho + 17 * (lay.ty β).nO)) :=
        Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ 2 ^ (∑ β ∈ range lay.nB, (10 * (lay.ty β).rho + 17 * (lay.ty β).nO)) := by
        refine Nat.pow_le_pow_right (by norm_num) (Finset.sum_le_sum_of_subset ?_)
        intro x hx; simp only [Finset.mem_range] at hx ⊢; omega
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl

theorem sr2lakqkd_A_le (lay : Sr2lakLay) (pre : List ℕ) :
    sr2lakqkA lay pre ≤ 2 ^ (5 * lay.dZ + (10 * lay.RHO + 17 * lay.mO)) := by
  unfold sr2lakqkA
  calc _ ≤ ∑ _j ∈ range (17 ^ lay.dZ - 1), 2 ^ (10 * lay.RHO + 17 * lay.mO) :=
        Finset.sum_le_sum fun j _ => sr2lakqkd_PB_le lay pre (j + 1) le_rfl
    _ ≤ 17 ^ lay.dZ * 2 ^ (10 * lay.RHO + 17 * lay.mO) := by
        simp only [sum_const, card_range, smul_eq_mul]
        exact Nat.mul_le_mul (Nat.sub_le _ _) le_rfl
    _ ≤ _ := by rw [pow_add 2 (5 * lay.dZ)]; exact Nat.mul_le_mul (sr2lakqkd_17 _) le_rfl


/-! ## 2. The time -/


theorem sr2lakqkd_TB {nTy Rm dZ R Rc : ℕ} (hR : R ≤ Rc) :
    sr2lakqkTB nTy Rm dZ R Rm + 30 ≤ (dZ + 1) * (sr2lakqkTB nTy Rm 1 Rc Rm + 30) := by
  unfold sr2lakqkTB sr2lakqkTR
  have h1 : Rm * (dZ * R) ≤ Rm * (dZ * Rc) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hR)
  set K := 17 ^ Rm * (sr2lakqkTV nTy Rm Rm + 30)
  nlinarith

theorem sr2lakqkd_TT {nTy Rm dZ R Rc nB Z Q : ℕ} (hR : R ≤ Rc) (hdZ : dZ + 1 ≤ Z)
    (hnB : nB ≤ Z) (hQ : 17 ^ dZ ≤ Q) :
    sr2lakqkTT nTy Rm dZ R nB ≤ (sr2lakqkTB nTy Rm 1 Rc Rm + 940) * (Q + 1) * Z ^ 2 := by
  have hb := sr2lakqkd_TB (nTy := nTy) (Rm := Rm) (dZ := dZ) hR
  set c1 := sr2lakqkTB nTy Rm 1 Rc Rm
  set b := sr2lakqkTB nTy Rm dZ R Rm
  set E := 17 ^ dZ
  have hE : 1 ≤ E := Nat.one_le_pow _ _ (by norm_num)
  have hZ : 1 ≤ Z := by omega
  have hZZ : Z ≤ Z * Z := Nat.le_mul_of_pos_left _ hZ
  have hnb : nB * (b + 30) ≤ Z * Z * (c1 + 30) := by
    calc nB * (b + 30) ≤ Z * ((dZ + 1) * (c1 + 30)) := Nat.mul_le_mul hnB hb
      _ ≤ Z * (Z * (c1 + 30)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hdZ)
      _ = _ := by ring
  have hK : sr2lakqkTK nTy Rm dZ R nB + 30 ≤ Z * Z * (c1 + 282) := by
    unfold sr2lakqkTK sr2lakqkTO
    nlinarith
  have hK2 : (E - 1) * (sr2lakqkTK nTy Rm dZ R nB + 30) ≤ (E - 1) * (Z * Z * (c1 + 282)) :=
    Nat.mul_le_mul_left _ hK
  unfold sr2lakqkTT sr2lakqkTP sr2lakqkTI
  have hEm : (E - 1) * (Z * Z * (c1 + 282)) + Z * Z * (c1 + 282) = E * (Z * Z * (c1 + 282)) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hE]
  have hQ1 : E ≤ Q + 1 := by omega
  calc _ ≤ (E - 1) * (Z * Z * (c1 + 282)) + Z * Z * (c1 + 940) := by nlinarith
    _ ≤ E * (Z * Z * (c1 + 940)) := by nlinarith
    _ ≤ (Q + 1) * (Z * Z * (c1 + 940)) := Nat.mul_le_mul_right _ hQ1
    _ = _ := by ring


/-! ## 3. Sizes -/

section Sz

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

theorem sr2lakqkd_tys_le (L : Sr2LaySpec) (n k : ℕ) :
    (sr2lakTys L n k).rho ≤ sr2lakzwWc L n ∧ (sr2lakTys L n k).nO ≤ sr2lakzwWc L n := by
  unfold sr2lakTys
  split_ifs with h
  · have := sr2lakzw_Wc_ge L n ⟨k, h⟩
    unfold sr2lakzwWt at this
    exact ⟨by omega, by omega⟩
  · simp [sr2lakrTyNil, Sr2lakTy.nO]

structure Sr2lakqkdSz (lay : Sr2lakLay) (t : ℕ) : Prop where
  base : Sr2lakqenSz lay t
  mO : lay.mO ≤ t
  nB : lay.nB ≤ t

include hk hL in
theorem sr2lakqkd_sz {η : ℚ} (hη : 0 < η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    Sr2lakqkdSz (sr2lakLay L n η N es) (sr2lakqenTN L n η N) := by
  refine ⟨sr2lakqen_sz hk hL n hη hdom, ?_, ?_⟩ <;>
  · have hnB : (sr2lakLay L n η N es).nB ≤ L.nb * sr2lakrvB (sr2lakrvBc L n η) N := by
      rw [sr2lakzw_nB_eq]
      calc ∑ j : Fin L.nb, sr2lakNs L n η N es j ≤
            ∑ _j : Fin L.nb, sr2lakrvB (sr2lakrvBc L n η) N :=
            Finset.sum_le_sum fun j _ => sr2lakrv_ns_le hk hL n hη.le hdom j
        _ = _ := by simp
    have hW1 : 1 ≤ sr2lakzwWc L n := by unfold sr2lakzwWc; omega
    have hmO : (sr2lakLay L n η N es).mO ≤ sr2lakzwWc L n * (sr2lakLay L n η N es).nB :=
      sr2lakzw_tot_le L n η N es _ fun j => by
        have := sr2lakzw_Wc_ge L n j; unfold sr2lakzwWt at this; omega
    unfold sr2lakqenTN
    first
    | exact hmO.trans (Nat.mul_le_mul_left _ hnB)
    | exact hnB.trans (Nat.le_mul_of_pos_left _ hW1)

end Sz

/-! ## 4. The word and the need -/

/-- The table constant `Kc = 2^{27 Wc} (nb + Wc + 2)`. -/
noncomputable def sr2lakqkdKc (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  2 ^ (27 * sr2lakzwWc L n) * (L.nb + sr2lakzwWc L n + 2)

/-- The word of a size `t`. -/
def sr2lakqkdWd (Kc Rc t : ℕ) : ℕ := 2 ^ (32 * t) + Kc + (t + 1) * (17 * Rc + 18) + 400 * (t + 1) ^ 2

/-- The need of the K procedure. -/
noncomputable def sr2lakqkdNeed (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (ps : List ℕ) : Need :=
  ⟨sr2lakqkdWd (sr2lakqkdKc L n) (sr2lakqenRc L n) (sr2lakqenTN L n η (ps.getD 0 0)),
    46 + 2 * sr2lakzwWc L n + sr2lakqenTN L n η (ps.getD 0 0), 1⟩

theorem sr2lakqkd_need_poly (L : Sr2LaySpec) (n : ℕ) (η : ℚ) : PolyNeedN (sr2lakqkdNeed L n η) := by
  have e : ∀ N, sr2lakqenTN L n η N =
      (sr2lakzwWc L n * L.nb * sr2lakrvBc L n η) * (Nat.log2 N + 1) := fun N => by
    unfold sr2lakqenTN sr2lakrvB; ring
  set a := sr2lakzwWc L n * L.nb * sr2lakrvBc L n η
  have hT : Sr2lakrvPB fun N => sr2lakqenTN L n η N := by
    simp only [e]; exact sr2lakrv_pb_mul (sr2lakrv_pb_const a) sr2lakrv_pb_log
  have hT1 : Sr2lakrvPB fun N => sr2lakqenTN L n η N + 1 :=
    sr2lakrv_pb_add hT (sr2lakrv_pb_const 1)
  refine sr2lakrv_polyNeedN (f := fun N => ⟨sr2lakqkdWd (sr2lakqkdKc L n) (sr2lakqenRc L n)
    (sr2lakqenTN L n η N), 46 + 2 * sr2lakzwWc L n + sr2lakqenTN L n η N, 1⟩) (fun ps => rfl)
    ?_ ?_ (sr2lakrv_pb_const 1)
  · show Sr2lakrvPB fun N => 2 ^ (32 * sr2lakqenTN L n η N) + sr2lakqkdKc L n +
      (sr2lakqenTN L n η N + 1) * (17 * sr2lakqenRc L n + 18) +
      400 * (sr2lakqenTN L n η N + 1) ^ 2
    have hE : Sr2lakrvPB fun N => 2 ^ (32 * sr2lakqenTN L n η N) := by
      simp only [e, ← mul_assoc]; exact sr2lakrv_pb_exp _
    refine sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add hE (sr2lakrv_pb_const _))
      (sr2lakrv_pb_mul hT1 (sr2lakrv_pb_const _)))
      (sr2lakrv_pb_mul (sr2lakrv_pb_const 400) (sr2lakrv_pb_pow hT1 2))
  · exact sr2lakrv_pb_add (sr2lakrv_pb_const _) hT

/-! ## 5. The word hypotheses -/

theorem sr2lakqkd_cast {x y : ℕ} {W : ℤ} (h : x ≤ y) (hW : (y : ℤ) ≤ W) : (x : ℤ) ≤ W :=
  le_trans (by exact_mod_cast h) hW

theorem sr2lakqkd_off_lt (lay : Sr2lakLay) {β r : ℕ} (hβ : β < lay.nB) (hr : r < (lay.ty β).rho) :
    lay.off (·.rho) β + r < lay.RHO := by
  have h1 : lay.off (·.rho) (β + 1) = lay.off (·.rho) β + (lay.ty β).rho := by
    unfold Sr2lakLay.off; rw [Finset.sum_range_succ]
  have h2 : lay.off (·.rho) (β + 1) ≤ lay.RHO := by
    unfold Sr2lakLay.RHO Sr2lakLay.tot Sr2lakLay.off
    exact Finset.sum_le_sum_of_subset fun x hx => by
      simp only [Finset.mem_range] at hx ⊢; omega
  omega

theorem sr2lakqkd_wd_le (Kc Rc t : ℕ) :
    Kc ≤ sr2lakqkdWd Kc Rc t ∧ 2 ^ (32 * t) ≤ sr2lakqkdWd Kc Rc t ∧
      (t + 1) * (17 * Rc + 18) ≤ sr2lakqkdWd Kc Rc t ∧ 400 * (t + 1) ^ 2 ≤ sr2lakqkdWd Kc Rc t := by
  unfold sr2lakqkdWd
  generalize 2 ^ (32 * t) = E
  generalize (t + 1) * (17 * Rc + 18) = F
  generalize (t + 1) ^ 2 = G
  omega

theorem sr2lakqkd_hb (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) {pre : List ℕ}
    {t : ℕ} {W : ℤ} (hsz : Sr2lakqkdSz (sr2lakLay L n η N es) t)
    (hlt : ∀ x ∈ pre, x < sr2lagRad (sr2lakLay L n η N es))
    (hW : ((sr2lakqkdWd (sr2lakqkdKc L n) (sr2lakqenRc L n) t : ℕ) : ℤ) ≤ W) :
    Sr2lakqkHB (sr2lakLay L n η N es) pre (sr2lakzwWc L n) L.nb
      (sr2lagRad (sr2lakLay L n η N es)) W := by
  set lay := sr2lakLay L n η N es with hlay
  set Wc := sr2lakzwWc L n
  set Kc := sr2lakqkdKc L n
  set Rc := sr2lakqenRc L n
  have hrad : sr2lagRad lay ≤ Rc := sr2lakzw_rad_le L n η N es
  have hty : ∀ β, (lay.ty β).rho ≤ Wc ∧ (lay.ty β).nO ≤ Wc := fun β =>
    sr2lakqkd_tys_le L n _
  have hwd := sr2lakqkd_wd_le Kc Rc t
  have hKcW : (Kc : ℤ) ≤ W := sr2lakqkd_cast hwd.1 hW
  have hEW : ((2 ^ (32 * t) : ℕ) : ℤ) ≤ W := sr2lakqkd_cast hwd.2.1 hW
  have hLW : (((t + 1) * (17 * Rc + 18) : ℕ) : ℤ) ≤ W := sr2lakqkd_cast hwd.2.2.1 hW
  have hQW : ((400 * (t + 1) ^ 2 : ℕ) : ℤ) ≤ W := sr2lakqkd_cast hwd.2.2.2 hW
  have h27 : 2 ^ (27 * Wc) ≤ Kc := Nat.le_mul_of_pos_right _ (by omega)
  have hM : sr2lakqkM Wc ≤ 2 ^ (5 * Wc) := sr2lakqkd_17 Wc
  have hM27 : 2 ^ (5 * Wc) * 2 ^ (22 * Wc) = 2 ^ (27 * Wc) := by rw [← pow_add]; ring_nf
  have hM1 : 2 ^ (5 * Wc) ≤ 2 ^ (27 * Wc) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have ht32 : ∀ e ≤ 32 * t, ((2 ^ e : ℕ) : ℤ) ≤ W := fun e he =>
    sr2lakqkd_cast (Nat.pow_le_pow_right (by norm_num) he) hEW
  have hc27 : ∀ e ≤ 27 * Wc, ((2 ^ e : ℕ) : ℤ) ≤ W := fun e he =>
    sr2lakqkd_cast ((Nat.pow_le_pow_right (by norm_num) he).trans h27) hKcW
  have htys : ∀ k, (lay.tys k).rho ≤ Wc ∧ (lay.tys k).nO ≤ Wc := fun k => sr2lakqkd_tys_le L n k
  have hs := hsz.base
  refine ⟨fun β hβ => ?_, fun k _ => (sr2lakqkd_tys_le L n k).1, fun β hβ r hr => ?_, ?_, ?_,
    ?_, ?_, ?_, fun x hx => ?_, fun β hβ vi _ => ?_, fun kk β _ => ?_, fun kk b hb => ?_, ?_⟩
  · obtain ⟨h, _⟩ := sr2lakzm_ty_eq n η N es hβ; exact h
  · have ha := sr2lakqkd_off_lt lay hβ hr
    set a := lay.off (·.rho) β + r
    have hR := hs.rho
    have h1 : a * lay.dIn ≤ t * (7 * t) := Nat.mul_le_mul (by omega) hs.dIn
    have h2 := hs.offP
    have h3 := hs.dX
    have h4 := hs.dZ
    refine sr2lakqkd_cast ?_ hQW
    unfold sr2lakqkS
    nlinarith
  · intro x hx; exact hlt x hx
  · refine sr2lakqkd_cast ?_ hLW
    have := hs.dZ
    have : lay.dZ * (17 * sr2lagRad lay) ≤ t * (17 * Rc) :=
      Nat.mul_le_mul this (Nat.mul_le_mul_left _ hrad)
    nlinarith
  · refine sr2lakqkd_cast ?_ hKcW
    calc sr2lakqkM Wc * Wc ≤ 2 ^ (27 * Wc) * (L.nb + Wc + 2) :=
          Nat.mul_le_mul (hM.trans hM1) (by omega)
      _ = Kc := rfl
  · refine sr2lakqkd_cast ?_ hKcW
    calc L.nb * sr2lakqkM Wc ≤ (L.nb + Wc + 2) * 2 ^ (27 * Wc) :=
          Nat.mul_le_mul (by omega) (hM.trans hM1)
      _ = Kc := by unfold Kc sr2lakqkdKc; ring
  · refine sr2lakqkd_cast ?_ hKcW
    have : 1 ≤ 2 ^ (27 * Wc) := Nat.one_le_two_pow
    calc sr2lakqkM Wc + 1 ≤ 2 ^ (27 * Wc) * 2 := by have := hM.trans hM1; omega
      _ ≤ 2 ^ (27 * Wc) * (L.nb + Wc + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = Kc := rfl
  · obtain ⟨k, vi, -, -, rfl⟩ := sr2lakqk_tH_mem_le hx
    exact sr2lakqkd_cast (sr2lakqkd_H_le _ _) (hc27 _ (by have := (htys k).2; omega))
  · refine le_trans ?_ (hc27 (17 * Wc + 5 * Wc) (by omega))
    rw [pow_add]
    exact_mod_cast Nat.mul_le_mul ((sr2lakqkd_H_le _ _).trans
      (Nat.pow_le_pow_right (by norm_num) (by have := (hty β).2; omega)))
      ((sr2lakqkd_17 _).trans (Nat.pow_le_pow_right (by norm_num) (by have := (hty β).1; omega)))
  · exact sr2lakqkd_cast (sr2lakqkd_B_le lay pre β kk) (hc27 _ (by
      have := hty β; omega))
  · exact sr2lakqkd_cast (sr2lakqkd_PB_le lay pre kk hb) (ht32 _ (by
      have := hs.rho; have := hsz.mO; omega))
  · refine sr2lakqkd_cast ?_ hLW
    have := hsz.nB
    nlinarith

/-! ## 6. The contract -/

/-- The K code. -/
noncomputable def sr2lakqkdCode (L : Sr2LaySpec) (n base : ℕ) : List Stmt :=
  [sr2lnkrtEdBw 5 4 5 (base + 1) (base + 2) (base + 3) 16
      (sr2lakqkProg L.nb (sr2lakzwWc L n) (sr2lakTys L n)),
    srDivNatBody, paPow2Body, srLog2Body]

/-- **K test procedure.** -/
theorem sr2lakqk_proc_done : stub_pi% @sr2lakqk_proc.stmt := by
  intro S L hk hL hset m har hlam hbd
  refine ⟨0, fun n _ _ => ⟨{
    code := fun _ base => sr2lakqkdCode L n base
    T := fun η N es => sr2lakqkTT L.nb (sr2lakzwWc L n) (sr2lakLay L n η N es).dZ
      (sr2lagRad (sr2lakLay L n η N es)) (sr2lakLay L n η N es).nB
    need := sr2lakqkdNeed L n
    hneed := fun η _ => sr2lakqkd_need_poly L n η
    C := sr2lakqkTB L.nb (sr2lakzwWc L n) 1 (sr2lakqenRc L n) (sr2lakzwWc L n) + 940
    K := 2
    hT := fun η N es hη hdom => by
      exact sr2lakqkd_TT (sr2lakzw_rad_le L n η N es) (by unfold sr2lakqSz; omega)
        (by unfold sr2lakqSz; omega) (sr2lakqen_ntb _).1
    meets := fun η P base hcode lim dp N es numR numI numJ w nP inst π pre μ FR LAY MT SC hη hdom
        hlen hlt hdig hfr hlay hlayl _ _ hok => by
      have hsz := sr2lakqkd_sz hk hL n hη hdom
      have hp := hcode 0 (by simp [sr2lakqkdCode])
      have hdiv := hcode 1 (by simp [sr2lakqkdCode])
      have hpow := hcode 2 (by simp [sr2lakqkdCode])
      have hlog := hcode 3 (by simp [sr2lakqkdCode])
      simp only [sr2lakqkdCode, add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ] at hp hdiv hpow hlog
      obtain ⟨hok0, hd⟩ := sr2lakqen_ok0 hok rfl
      have hw := hok0.word
      have hc := hok0.cells
      simp only [sr2lakqkdNeed, List.getD_cons_zero] at hw hc
      have hdZ := hsz.base.dZ
      refine (sr2lakqk_meets (lay := sr2lakLay L n η N es) hp hdiv hpow hlog hdig hlay hfr hlayl
        (sr2lakqkd_hb L n η N es hsz hlt hw) (by omega) hok0.space
        (sr2lakqkd_cast (sr2lakqkd_17 _) (le_trans ?_ hw))
        (sr2lakqkd_cast (sr2lakqkd_A_le _ pre) (le_trans ?_ hw)) hd).mono le_rfl
        fun res μ' ⟨h1, h2⟩ => ⟨?_, h2⟩
      · exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega)).trans
          (sr2lakqkd_wd_le _ _ _).2.1
      · have := hsz.base.rho; have := hsz.mO
        exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega)).trans
          (sr2lakqkd_wd_le _ _ _).2.1
      · rw [h1, sr2lakqk_valK_eq L n η N es inst π pre hlen hlt] }⟩⟩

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
# W16(a) affine kind RAM, class tests: layout bounds (`ModSr2LayAffineKindRamQNXb`)

Prefix `sr2lakqnx`. Generic bounds on a layout: all index-like quantities are at most the digit
count `ND`, and `ND ≤ K 2^(K Z)` with `Z = sr2lakqSz lay`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Lay

variable (lay : Sr2lakLay)

theorem sr2lakqnx_off_le (f : Sr2lakTy → ℕ) {β : ℕ} (hβ : β ≤ lay.nB) :
    lay.off f β ≤ lay.off f lay.nB := by
  unfold Sr2lakLay.off
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hβ)

/-- The sizes are at most `Z`. -/
theorem sr2lakqnx_sz :
    lay.nB ≤ sr2lakqSz lay ∧ lay.dX ≤ sr2lakqSz lay ∧ lay.dZ ≤ sr2lakqSz lay ∧
      lay.mF ≤ sr2lakqSz lay ∧ lay.mO ≤ sr2lakqSz lay ∧ lay.RHO ≤ sr2lakqSz lay ∧
      lay.AP ≤ sr2lakqSz lay ∧ lay.SP ≤ sr2lakqSz lay ∧ lay.RL ≤ sr2lakqSz lay ∧
      lay.TP ≤ sr2lakqSz lay ∧ lay.RT ≤ sr2lakqSz lay ∧ lay.dIn ≤ sr2lakqSz lay ∧
      2 ≤ sr2lakqSz lay ∧ lay.AP + lay.SP + lay.RL + lay.TP + lay.RT ≤ sr2lakqSz lay := by
  unfold sr2lakqSz Sr2lakLay.dIn
  omega

theorem sr2lakqnx_labS_le : lay.labS ≤ 2 ^ (5 * sr2lakqSz lay) := by
  obtain ⟨-, -, -, -, -, -, hAP, hSP, hRL, hTP, hRT, -, -, hs⟩ := sr2lakqnx_sz lay
  unfold Sr2lakLay.labS
  have h1 := sr2lakqkd_17 lay.SP
  calc 2 ^ lay.AP * 17 ^ lay.SP * 2 ^ lay.RL ≤ 2 ^ lay.AP * 2 ^ (5 * lay.SP) * 2 ^ lay.RL :=
        Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) le_rfl
    _ = 2 ^ (lay.AP + 5 * lay.SP + lay.RL) := by rw [← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem sr2lakqnx_labT_le : lay.labT ≤ 2 ^ sr2lakqSz lay := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hTP, hRT, -, -, hs⟩ := sr2lakqnx_sz lay
  unfold Sr2lakLay.labT
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem sr2lakqnx_ntb_le : sr2lagNTb lay ≤ 2 ^ (22 * sr2lakqSz lay) := by
  obtain ⟨-, hdX, hdZ, -⟩ := sr2lakqnx_sz lay
  have hS := sr2lakqnx_labS_le lay
  have hT := sr2lakqnx_labT_le lay
  have hX : 17 ^ lay.dX ≤ 2 ^ (5 * sr2lakqSz lay) :=
    (sr2lakqkd_17 _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hZ : 17 ^ lay.dZ ≤ 2 ^ (5 * sr2lakqSz lay) :=
    (sr2lakqkd_17 _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  unfold sr2lagNTb
  calc _ ≤ 2 ^ (5 * sr2lakqSz lay) * 2 ^ sr2lakqSz lay * 2 ^ (5 * sr2lakqSz lay) *
        2 ^ sr2lakqSz lay * 2 ^ (5 * sr2lakqSz lay) * 2 ^ (5 * sr2lakqSz lay) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hS hT) hS) hT) hX) hZ
    _ = _ := by simp only [← pow_add]; congr 1; ring

theorem sr2lakqnx_offFF_le : sr2lagOffFF lay ≤ sr2lagND lay := by
  unfold sr2lagND sr2lagOffOF; omega

theorem sr2lakqnx_offT_le : sr2lagOffT lay ≤ sr2lagND lay := by
  have := sr2lakqnx_offFF_le lay
  unfold sr2lagOffFF at this; omega


theorem sr2lakqnx_b0P_le {β : ℕ} (hβ : β ≤ lay.nB) :
    sr2lagOffP lay + lay.off (·.rho) β * lay.dIn ≤ sr2lagND lay := by
  have h1 := sr2lakqnx_offT_le lay
  have h2 := Nat.mul_le_mul_right lay.dIn (sr2lakqnx_off_le lay (·.rho) hβ)
  unfold sr2lagOffT at h1
  omega


theorem sr2lakqnx_ffix_le {ls β : ℕ} (hls : ls < lay.labS) (hβ : β ≤ lay.nB) :
    sr2lagFFix lay ls β ≤ sr2lagND lay := by
  unfold sr2lagFFix
  have h1 : ∑ i ∈ range β, sr2lagFW lay i ≤ sr2lagFFW lay :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hβ)
  have h2 : (ls + 1) * sr2lagFFW lay ≤ lay.labS * sr2lagFFW lay := Nat.mul_le_mul_right _ hls
  unfold sr2lagND sr2lagOffOF
  rw [Nat.succ_mul] at h2
  omega

theorem sr2lakqnx_ofix_le {β κ : ℕ} (hβ : β < lay.nB) (hκ : κ < 2 ^ ((lay.ty β).ap + (lay.ty β).tp)) :
    sr2lagOFix lay β κ ≤ sr2lagND lay := by
  unfold sr2lagOFix
  have h1 : sr2lagOFoff lay (β + 1) ≤ sr2lagOFoff lay lay.nB :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hβ)
  have h2 : sr2lagOFoff lay (β + 1) = sr2lagOFoff lay β +
      2 ^ ((lay.ty β).ap + (lay.ty β).tp) * sr2lagOW lay β := by
    unfold sr2lagOFoff; rw [Finset.sum_range_succ]
  have h3 : (κ + 1) * sr2lagOW lay β ≤ 2 ^ ((lay.ty β).ap + (lay.ty β).tp) * sr2lagOW lay β :=
    Nat.mul_le_mul_right _ hκ
  rw [Nat.succ_mul] at h3
  unfold sr2lagND
  omega

theorem sr2lakqnx_kap_lt (ls lt β : ℕ) :
    sr2lagKap (lay := lay) ls lt β < 2 ^ ((lay.ty β).ap + (lay.ty β).tp) := by
  unfold sr2lagKap
  have h1 := sr2lgpi_APblk_lt (lay := lay) ls β
  have h2 := sr2lgpi_TPblk_lt (lay := lay) lt β
  rw [pow_add]
  have : (sr2lagAPblk lay ls β + 1) * 2 ^ (lay.ty β).tp ≤ 2 ^ (lay.ty β).ap * 2 ^ (lay.ty β).tp :=
    Nat.mul_le_mul_right _ h1
  rw [Nat.succ_mul] at this
  omega

end Lay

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
# W16(a) affine kind RAM, class tests: word bounds of one code (`ModSr2LayAffineKindRamQNXc`)

Prefix `sr2lakqnx`. Generic in a layout `lay`, a coefficient map `a` and a constant `K`:
with `X = 2^(K (K+1) Z)`, `Z = sr2lakqSz lay`, every word fact of a code is at most `X^10 (MB+1)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. The weights -/

theorem sr2lakqnx_ew_mem (w : Sr2lakqnWP) : ∀ x ∈ sr2lakqnWsE w, x.2.2 ≤ max w.R 17 := by
  intro x hx
  have hR : w.R ≤ max w.R 17 := le_max_left _ _
  have h17 : 17 ≤ max w.R 17 := le_max_right _ _
  have hFr : ∀ n base (j : ℕ), (sr2lakqnFrF w.prd w.LP w.R n base j).2.2 ≤ max w.R 17 := by
    intro n base j; unfold sr2lakqnFrF; dsimp only
    by_cases h : base + j < w.LP
    · rw [if_pos h]; exact hR
    · rw [if_neg h]; exact (Nat.div_le_self _ _).trans hR
  have hFL : ∀ coef pre n base LP c0, (sr2lakqnFL coef pre n base LP c0).2.2 ≤ max w.R 17 := by
    intro coef pre n base LP c0; unfold sr2lakqnFL
    by_cases h : sr2lakqnFU coef n base LP
    · rw [if_pos h]; exact (by norm_num : 1 ≤ 17).trans h17
    · rw [if_neg h]; exact h17
  have hite : ∀ (b : Bool) (f : (ℕ × ℕ × ℕ)),
      f.2.2 ≤ max w.R 17 → (if b = true then (1, 0, w.R) else f).2.2 ≤ max w.R 17 := by
    intro b f hf; by_cases h : b = true
    · rw [if_pos h]; exact hR
    · rw [if_neg h]; exact hf
  have hone : ∀ (y : ℕ), ((1, y, 1) : ℕ × ℕ × ℕ).2.2 ≤ max w.R 17 :=
    fun _ => (by norm_num : 1 ≤ 17).trans h17
  simp only [sr2lakqnWsE, sr2lakqnSgF, sr2lakqnSgO, sr2lakqnSgE, sr2lakqnSgL, sr2lakqnSgJ,
    List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hx
  rcases hx with ((((((⟨j, _, rfl⟩ | ⟨j, _, rfl⟩) | rfl) | ((⟨j, _, rfl⟩ | ⟨j, _, rfl⟩) | rfl)) |
    ⟨j, _, rfl⟩) | (⟨j, _, rfl⟩ | ⟨j, _, rfl⟩)) | (⟨j, hj, rfl⟩ | ⟨j, _, rfl⟩))
  · exact hFr _ _ _
  · exact hite _ _ (hFr _ _ _)
  · exact hone _
  · exact hFr _ _ _
  · exact hite _ _ (hFr _ _ _)
  · exact hone _
  · exact hFL _ _ _ _ _ _
  · exact hone _
  · exact hone _
  · unfold sr2lakqnJF
    by_cases h : w.offnJ + j < w.dX
    · rw [if_pos h]; exact h17
    · rw [if_neg h]; exact hFL _ _ _ _ _ _
  · exact hFL _ _ _ _ _ _

theorem sr2lakqnx_ew_le (w : Sr2lakqnWP) (k : ℕ) : sr2lakqnEW (sr2lakqnWsE w) k ≤ max w.R 17 := by
  unfold sr2lakqnEW
  by_cases hk : k < (sr2lakqnWsE w).length
  · rw [List.getD_eq_getElem _ _ hk]
    exact sr2lakqnx_ew_mem w _ (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ (by omega)]
    simp [default]

/-! ## 2. The hypotheses -/

/-- The constants of a type are at most `K`. -/
structure Sr2lakqnxTy (ty : Sr2lakTy) (aa : ℤ) (K : ℕ) : Prop where
  nF : ty.nF ≤ K
  nO : ty.nO ≤ K
  ap : ty.ap ≤ K
  tp : ty.tp ≤ K
  nJ : ty.nJ ≤ K
  rho : ty.rho ≤ K
  fF : Nat.factorial ty.nF ≤ K
  fO : Nat.factorial ty.nO ≤ K
  pr : sr2lakqnPR ty ≤ K
  nc : sr2lakqnNC ty ≤ K
  sp : sr2lakqnSpan ty ≤ K
  ak : 2 ^ (ty.ap + ty.tp) * (1 + ty.nO) ≤ K
  aa : aa.natAbs ≤ K

/-- The generic bound data of a layout. -/
structure Sr2lakqnxH (lay : Sr2lakLay) (a : ℕ → ℤ) (K : ℕ) : Prop where
  k100 : 100 ≤ K
  rad : sr2lagRad lay ≤ K
  nd : sr2lagND lay ≤ K * 2 ^ (K * sr2lakqSz lay)
  ty : ∀ β < lay.nB, Sr2lakqnxTy (lay.ty β) (a (lay.blkTy β)) K
  jt : lay.JT ≤ lay.dX + lay.SP

/-- The master bound `X = 2^(K (K+1) Z)`. -/
def sr2lakqnxX (K Z : ℕ) : ℕ := 2 ^ (K * (K + 1) * Z)

theorem sr2lakqnx_X_facts (K Z : ℕ) (hK : 100 ≤ K) (hZ : 2 ≤ Z) :
    K ≤ sr2lakqnxX K Z ∧ Z ≤ sr2lakqnxX K Z ∧ K * Z ≤ sr2lakqnxX K Z ∧
      Z * Z ≤ sr2lakqnxX K Z ∧ K * K ≤ sr2lakqnxX K Z ∧ 2 ^ (K * Z) ≤ sr2lakqnxX K Z ∧
      K * 2 ^ (K * Z) ≤ sr2lakqnxX K Z ∧ 2 ^ (6 * Z) ≤ sr2lakqnxX K Z ∧
      2 ^ (22 * Z) ≤ sr2lakqnxX K Z ∧ 1000 ≤ sr2lakqnxX K Z := by
  unfold sr2lakqnxX
  have he : K * (K + 1) * Z = K * Z * (K + 1) := by ring
  have hKZ : 200 ≤ K * Z := by nlinarith
  have hbig : ∀ m, m ≤ K * (K + 1) * Z → 2 ^ m ≤ 2 ^ (K * (K + 1) * Z) :=
    fun m hm => Nat.pow_le_pow_right (by norm_num) hm
  have hlt : ∀ m, m < 2 ^ m := fun m => Nat.lt_two_pow_self
  have h1 : K ≤ K * (K + 1) * Z := by nlinarith
  have h2 : Z ≤ K * (K + 1) * Z := by nlinarith
  have h3 : K * Z ≤ K * (K + 1) * Z := by nlinarith
  have h4 : Z + Z ≤ K * (K + 1) * Z := by nlinarith
  have h5 : K + K ≤ K * (K + 1) * Z := by nlinarith
  have h6 : K * Z ≤ K * (K + 1) * Z := h3
  have h7 : K + K * Z ≤ K * (K + 1) * Z := by nlinarith
  have h8 : 6 * Z ≤ K * (K + 1) * Z := by nlinarith
  have h9 : 22 * Z ≤ K * (K + 1) * Z := by nlinarith
  refine ⟨(hlt K).le.trans (hbig _ h1), (hlt Z).le.trans (hbig _ h2),
    (hlt (K * Z)).le.trans (hbig _ h3), ?_, ?_, hbig _ h3, ?_, hbig _ h8, hbig _ h9, ?_⟩
  · calc Z * Z ≤ 2 ^ Z * 2 ^ Z := Nat.mul_le_mul (hlt Z).le (hlt Z).le
      _ = 2 ^ (Z + Z) := (pow_add _ _ _).symm
      _ ≤ _ := hbig _ h4
  · calc K * K ≤ 2 ^ K * 2 ^ K := Nat.mul_le_mul (hlt K).le (hlt K).le
      _ = 2 ^ (K + K) := (pow_add _ _ _).symm
      _ ≤ _ := hbig _ h5
  · calc K * 2 ^ (K * Z) ≤ 2 ^ K * 2 ^ (K * Z) := Nat.mul_le_mul_right _ (hlt K).le
      _ = 2 ^ (K + K * Z) := (pow_add _ _ _).symm
      _ ≤ _ := hbig _ h7
  · calc 1000 ≤ 2 ^ 10 := by norm_num
      _ ≤ 2 ^ (K * Z) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ _ := hbig _ h3


/-! ## 3. Mass and sums -/

section Mass

variable {lay : Sr2lakLay} {a : ℕ → ℤ} {K : ℕ}

theorem sr2lakqnx_we (hH : Sr2lakqnxH lay a K) (τ : Sr2lagTb) (pre : List ℕ) {β : ℕ}
    (hβ : β < lay.nB) :
    sr2lakqnPR (lay.ty β) * ∏ k ∈ range (sr2lakqnNC (lay.ty β)),
        sr2lakqnEW (sr2lakqnWsE (sr2lakqnWPOf lay τ pre β)) k ≤ K ^ (K + 1) := by
  have ty := hH.ty β hβ
  have hEW : ∀ k ∈ range (sr2lakqnNC (lay.ty β)),
      sr2lakqnEW (sr2lakqnWsE (sr2lakqnWPOf lay τ pre β)) k ≤ K := fun k _ =>
    (sr2lakqnx_ew_le _ k).trans (max_le hH.rad (by have := hH.k100; omega))
  have h1 := Finset.prod_le_pow_card _ _ K hEW
  rw [Finset.card_range] at h1
  have hK1 : 1 ≤ K := by have := hH.k100; omega
  calc _ ≤ K * K ^ sr2lakqnNC (lay.ty β) := Nat.mul_le_mul ty.pr h1
    _ ≤ K * K ^ K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hK1 ty.nc)
    _ = K ^ (K + 1) := by rw [pow_succ]; ring

theorem sr2lakqnx_wm (hH : Sr2lakqnxH lay a K) (τ : Sr2lagTb) (pre : List ℕ) {β : ℕ}
    (hβ : β < lay.nB) (m : ℕ) :
    ∑ σ ∈ range m, sr2lakqbLaw lay τ pre β σ ≤ K ^ (K + 1) :=
  (sr2lakqnx_law_mass lay τ pre β m).trans (sr2lakqnx_we hH τ pre hβ)

theorem sr2lakqnx_wm_X (hK : 100 ≤ K) (Z nB : ℕ) (hnB : nB ≤ Z) :
    (K ^ (K + 1)) ^ nB ≤ sr2lakqnxX K Z := by
  unfold sr2lakqnxX
  have h1 : K ^ (K + 1) ≤ 2 ^ (K * (K + 1)) := by
    calc K ^ (K + 1) ≤ (2 ^ K) ^ (K + 1) :=
          Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      _ = _ := by rw [← pow_mul]
  calc (K ^ (K + 1)) ^ nB ≤ (2 ^ (K * (K + 1))) ^ Z :=
        (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by positivity) hnB)
    _ = _ := by rw [← pow_mul]

end Mass


/-! ## 4. The block word facts -/

section Fields

variable {lay : Sr2lakLay} {a : ℕ → ℤ} {K : ℕ}

theorem sr2lakqnx_ws (hH : Sr2lakqnxH lay a K) (pre : List ℕ) {c β : ℕ}
    (hc : c < sr2lagNTb lay) (hβ : β < lay.nB) :
    sr2lakqnWsW (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β) (sr2lagRad lay)
      (lay.off (·.nF) β * lay.dX) (sr2lagOffP lay + lay.off (·.rho) β * lay.dIn) ≤
      1000 * sr2lakqnxX K (sr2lakqSz lay) := by
  obtain ⟨hnB, hdX, hdZ, hmF, hmO, hRHO, hAP, hSP, hRL, hTP, hRT, hdIn, hZ2, hsum⟩ :=
    sr2lakqnx_sz lay
  obtain ⟨hKX, hZX, hKZ, hZZ, hKK, h2KZ, hK2, -, -, h1000⟩ :=
    sr2lakqnx_X_facts K (sr2lakqSz lay) hH.k100 hZ2
  set X := sr2lakqnxX K (sr2lakqSz lay)
  have hND : sr2lagND lay ≤ X := hH.nd.trans hK2
  have ty := hH.ty β hβ
  have hF1 := sr2lakqnx_ffix_le lay (sr2lakqn_lsR_lt lay c) hβ.le
  have hF2 := sr2lakqnx_ffix_le lay (sr2lakqn_lsD_lt lay c hc) hβ.le
  have hO1 := sr2lakqnx_ofix_le lay hβ
    (sr2lakqnx_kap_lt lay (sr2lagTbOf lay c).lsR (sr2lagTbOf lay c).ltR β)
  have hO2 := sr2lakqnx_ofix_le lay hβ
    (sr2lakqnx_kap_lt lay (sr2lagTbOf lay c).lsD (sr2lagTbOf lay c).ltD β)
  have hT := sr2lakqnx_offT_le lay
  have hP := sr2lakqnx_b0P_le lay hβ.le
  have hoff : lay.off (·.nF) β ≤ lay.mF := sr2lakqnx_off_le lay (·.nF) hβ.le
  have hoffJ : lay.off (·.nJ) β ≤ lay.JT := sr2lakqnx_off_le lay (·.nJ) hβ.le
  have hjt := hH.jt
  have p1 : lay.off (·.nF) β * lay.dX ≤ X :=
    (Nat.mul_le_mul (hoff.trans hmF) hdX).trans hZZ
  have p2 : (lay.ty β).nF * lay.dX ≤ X := (Nat.mul_le_mul ty.nF hdX).trans hKZ
  have p3 : (lay.ty β).rho * lay.dIn ≤ X := (Nat.mul_le_mul ty.rho hdIn).trans hKZ
  have p4 : (lay.off (·.nJ) β + (lay.ty β).nJ) * lay.dX ≤ 3 * X := by
    have h1 : lay.off (·.nJ) β + (lay.ty β).nJ ≤ 2 * sr2lakqSz lay + K := by
      have := ty.nJ; omega
    calc _ ≤ (2 * sr2lakqSz lay + K) * sr2lakqSz lay := Nat.mul_le_mul h1 hdX
      _ = 2 * (sr2lakqSz lay * sr2lakqSz lay) + K * sr2lakqSz lay := by ring
      _ ≤ 3 * X := by omega
  have hrad := hH.rad
  have := ty.nO; have := ty.ap; have := ty.tp; have := ty.nJ; have := ty.fF; have := ty.fO
  have := ty.nF
  unfold sr2lakqnWsW
  simp only [sr2lakqnWPOf]
  omega

end Fields


section Fields2

variable {lay : Sr2lakLay} {a : ℕ → ℤ} {K : ℕ}

theorem sr2lakqnx_key (hH : Sr2lakqnxH lay a K) {β : ℕ} (hβ : β < lay.nB) :
    sr2lagOffOF lay + sr2lagOFoff lay β + 2 ^ ((lay.ty β).ap + (lay.ty β).tp) * (1 + (lay.ty β).nO) +
      2 ^ ((lay.ty β).ap + (lay.ty β).tp) ≤ 3 * sr2lakqnxX K (sr2lakqSz lay) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hZ2, -⟩ := sr2lakqnx_sz lay
  obtain ⟨hKX, -, -, -, -, -, hK2, -, -, -⟩ := sr2lakqnx_X_facts K (sr2lakqSz lay) hH.k100 hZ2
  have ty := hH.ty β hβ
  have hND : sr2lagND lay ≤ sr2lakqnxX K (sr2lakqSz lay) := hH.nd.trans hK2
  have h1 : sr2lagOFoff lay β ≤ sr2lagOFoff lay lay.nB :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hβ.le)
  have h2 : 2 ^ ((lay.ty β).ap + (lay.ty β).tp) ≤
      2 ^ ((lay.ty β).ap + (lay.ty β).tp) * (1 + (lay.ty β).nO) := Nat.le_mul_of_pos_right _ (by omega)
  have := ty.ak
  unfold sr2lagND at hND
  omega

theorem sr2lakqnx_wc (hH : Sr2lakqnxH lay a K) (pre : List ℕ) (c : ℕ) {β : ℕ} (hβ : β < lay.nB)
    (y : ℕ) : sr2lakqnLwC lay a pre c (β + 1) y ≤ sr2lakqnxX K (sr2lakqSz lay) := by
  obtain ⟨hnB, -, -, -, -, -, -, -, -, -, -, -, hZ2, -⟩ := sr2lakqnx_sz lay
  have hK1 : 1 ≤ K := by have := hH.k100; omega
  unfold sr2lakqnLwC
  refine (sr2lakqnx_dp_le lay (sr2lakqnAB lay a) (sr2lakqbLaw lay (sr2lagTbOf lay c) pre)
    (K ^ (K + 1)) lay.nB (fun β hβ m => sr2lakqnx_wm hH _ pre hβ m) (β + 1) y hβ).trans ?_
  exact (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hβ).trans
    (sr2lakqnx_wm_X hH.k100 _ _ hnB)

end Fields2


section Code

variable {lay : Sr2lakLay} {a : ℕ → ℤ} {K : ℕ}

theorem sr2lakqnx_Sc_le (hH : Sr2lakqnxH lay a K) {dd E : ℕ} (hdd1 : 1 ≤ dd) (hddK : dd ≤ K)
    (hE : E ≤ K * lay.nB)
    (hSS : ∑ β ∈ range lay.nB, sr2lakqdSh lay (sr2lakqnAB lay a) β ≤ dd * E)
    (pre : List ℕ) (c : ℕ) :
    sr2lakqnSc lay a dd E pre c ≤ 6 * sr2lakqnxX K (sr2lakqSz lay) ^ 5 := by
  obtain ⟨hnB, -, -, -, -, -, -, -, -, -, -, -, hZ2, -⟩ := sr2lakqnx_sz lay
  obtain ⟨hKX, hZX, hKZ, hZZ, hKK, h2KZ, hK2, -, -, h1000⟩ :=
    sr2lakqnx_X_facts K (sr2lakqSz lay) hH.k100 hZ2
  set X := sr2lakqnxX K (sr2lakqSz lay) with hXdef
  have h := sr2lakqnx_S_le lay a dd E hdd1 hSS (sr2lakqbLaw lay (sr2lagTbOf lay c) pre) (K ^ (K + 1))
    (fun β hβ m => sr2lakqnx_wm hH _ pre hβ m)
  unfold sr2lakqnSc
  refine h.trans ?_
  have hXM : sr2lakqdXM lay (sr2lakqnAB lay a) =
      2 * ∑ β ∈ range lay.nB, sr2lakqdSh lay (sr2lakqnAB lay a) β := by
    unfold sr2lakqdXM; rw [Finset.mul_sum]
  have hdE : dd * E ≤ X * X := by
    calc dd * E ≤ K * (K * sr2lakqSz lay) :=
          Nat.mul_le_mul hddK (hE.trans (Nat.mul_le_mul_left _ hnB))
      _ = (K * K) * sr2lakqSz lay := by ring
      _ ≤ X * X := Nat.mul_le_mul hKK hZX
  have hXX : 1 ≤ X * X := Nat.mul_pos (by omega) (by omega)
  have h1 : sr2lakqdXM lay (sr2lakqnAB lay a) + 1 ≤ 3 * (X * X) := by omega
  have hE2 : 2 ^ E ≤ X :=
    (Nat.pow_le_pow_right (by norm_num) (hE.trans (Nat.mul_le_mul_left _ hnB))).trans h2KZ
  have h2 : 2 ^ (2 * E + 1) ≤ 2 * (X * X) := by
    calc 2 ^ (2 * E + 1) = 2 * (2 ^ E * 2 ^ E) := by rw [pow_succ, pow_mul', sq]; ring
      _ ≤ 2 * (X * X) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hE2 hE2)
  have h3 : (K ^ (K + 1)) ^ lay.nB ≤ X := sr2lakqnx_wm_X hH.k100 _ _ hnB
  calc _ ≤ (3 * (X * X)) * (2 * (X * X)) * X := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    _ = 6 * X ^ 5 := by ring

theorem sr2lakqnx_labST (hK : 100 ≤ K) :
    lay.labS ≤ sr2lakqnxX K (sr2lakqSz lay) ∧ lay.labT ≤ sr2lakqnxX K (sr2lakqSz lay) ∧
      lay.labS * lay.labT ≤ sr2lakqnxX K (sr2lakqSz lay) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hZ2, -⟩ := sr2lakqnx_sz lay
  obtain ⟨-, -, -, -, -, -, -, h6, -, -⟩ := sr2lakqnx_X_facts K (sr2lakqSz lay) hK hZ2
  have hS := sr2lakqnx_labS_le lay
  have hT := sr2lakqnx_labT_le lay
  have e1 : 2 ^ (5 * sr2lakqSz lay) ≤ 2 ^ (6 * sr2lakqSz lay) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have e2 : 2 ^ sr2lakqSz lay ≤ 2 ^ (6 * sr2lakqSz lay) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨hS.trans (e1.trans h6), hT.trans (e2.trans h6), ?_⟩
  calc lay.labS * lay.labT ≤ 2 ^ (5 * sr2lakqSz lay) * 2 ^ sr2lakqSz lay := Nat.mul_le_mul hS hT
    _ = 2 ^ (6 * sr2lakqSz lay) := by rw [← pow_add]; congr 1; ring
    _ ≤ _ := h6

theorem sr2lakqnx_wt (hK : 100 ≤ K) {M MB m : ℕ} (hM : M ≤ MB) (hm : m ≤ MB) :
    M + lay.labS * lay.labT * m ≤ 2 * sr2lakqnxX K (sr2lakqSz lay) * (MB + 1) := by
  obtain ⟨-, -, hST⟩ := sr2lakqnx_labST (lay := lay) hK
  have h := Nat.mul_le_mul hST hm
  have h1 : lay.labS * lay.labT * m ≤ sr2lakqnxX K (sr2lakqSz lay) * MB := h
  have hX1 : 1 ≤ sr2lakqnxX K (sr2lakqSz lay) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, h1000⟩ := sr2lakqnx_X_facts K (sr2lakqSz lay) hK
      (by have := sr2lakqnx_sz lay; omega)
    omega
  nlinarith

end Code


section CW

variable {lay : Sr2lakLay} {a : ℕ → ℤ} {K : ℕ}

set_option maxHeartbeats 1600000 in
theorem sr2lakqnx_cw {lim : Limits} (hH : Sr2lakqnxH lay a K) {dd E M MB p : ℕ}
    {mu : ℕ → ℕ → ℕ} (pre : List ℕ) {c : ℕ} (hc : c < sr2lagNTb lay) (hdd1 : 1 ≤ dd)
    (hddK : dd ≤ K) (hE : E ≤ K * lay.nB)
    (hSS : ∑ β ∈ range lay.nB, sr2lakqdSh lay (sr2lakqnAB lay a) β ≤ dd * E)
    (hM : M ≤ MB) (hmu : ∀ ls lt, mu ls lt ≤ MB) (hp : p ≤ K) {B : ℕ}
    (hB : sr2lakqnxX K (sr2lakqSz lay) ^ 10 * (MB + 1) ≤ B)
    (hBw : (B : ℤ) + lim.space ≤ lim.word) :
    Sr2lakqnCW lay a dd E M mu pre lim p c B B := by
  obtain ⟨hnB, hdX, hdZ, hmF, hmO, hRHO, hAP, hSP, hRL, hTP, hRT, hdIn, hZ2, hsum⟩ :=
    sr2lakqnx_sz lay
  obtain ⟨hKX, hZX, hKZ, hZZ, hKK, h2KZ, hK2, -, -, h1000⟩ :=
    sr2lakqnx_X_facts K (sr2lakqSz lay) hH.k100 hZ2
  obtain ⟨hlS, hlT, hlST⟩ := sr2lakqnx_labST (lay := lay) hH.k100
  set X := sr2lakqnxX K (sr2lakqSz lay) with hXdef
  set q := MB + 1 with hq
  have hq1 : 1 ≤ q := by omega
  have hND : sr2lagND lay ≤ X := hH.nd.trans hK2
  have hpw : ∀ i, i ≤ 10 → X ^ i ≤ X ^ 10 := fun i hi => Nat.pow_le_pow_right (by omega) hi
  have hXB : X ^ 10 ≤ B := le_trans (Nat.le_mul_of_pos_right _ hq1) hB
  have f1 : ∀ x, x ≤ 1000 * X → x ≤ B := fun x hx => by
    have h2 : 1000 * X ≤ X * X := Nat.mul_le_mul_right _ h1000
    have h3 : X * X ≤ X ^ 10 := by rw [← sq]; exact hpw 2 (by norm_num)
    omega
  have f2 : ∀ x, x ≤ 3 * X * q → x ≤ B := fun x hx => by
    have h2 : 3 * X * q ≤ X * X * q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have h3 : X * X * q ≤ X ^ 10 * q := Nat.mul_le_mul_right _ (by rw [← sq]; exact hpw 2 (by norm_num))
    omega
  have f3 : ∀ x, x ≤ 12 * X ^ 6 * q → x ≤ B := fun x hx => by
    have h2 : 12 * X ^ 6 ≤ X ^ 10 :=
      calc 12 * X ^ 6 ≤ X * X ^ 6 := Nat.mul_le_mul_right _ (by omega)
        _ = X ^ 7 := by ring
        _ ≤ X ^ 10 := hpw 7 (by norm_num)
    have h3 : 12 * X ^ 6 * q ≤ X ^ 10 * q := Nat.mul_le_mul_right _ h2
    omega
  have f4 : ∀ x, x ≤ 6 * X ^ 5 → x ≤ B := fun x hx => by
    have h2 : 6 * X ^ 5 ≤ X ^ 10 :=
      calc 6 * X ^ 5 ≤ X * X ^ 5 := Nat.mul_le_mul_right _ (by omega)
        _ = X ^ 6 := by ring
        _ ≤ X ^ 10 := hpw 6 (by norm_num)
    omega
  have cast : ∀ x : ℕ, x ≤ B → (x : ℤ) + lim.space ≤ lim.word := fun x hx => by
    have : (x : ℤ) ≤ B := by exact_mod_cast hx
    linarith
  have castw : ∀ x : ℕ, x ≤ B → (x : ℤ) ≤ lim.word := fun x hx => by
    have := cast x hx
    have : (0 : ℤ) ≤ lim.space := by positivity
    linarith
  have hKB : K ≤ B := f1 _ (by omega)
  have hlsR := sr2lakqn_lsR_lt lay c
  have hlsD := sr2lakqn_lsD_lt lay c hc
  have hltR := sr2lakqn_ltR_lt lay c
  have hltD := sr2lakqn_ltD_lt lay c
  have hSc := sr2lakqnx_Sc_le hH hdd1 hddK hE hSS pre c
  have hwt := sr2lakqnx_wt (lay := lay) hH.k100 hM (hmu (sr2lagTbOf lay c).lsD (sr2lagTbOf lay c).ltD)
  have hfa := sr2lakqnx_ffix_le lay hlsR (Nat.zero_le lay.nB)
  have hfb := sr2lakqnx_ffix_le lay hlsD (Nat.zero_le lay.nB)
  simp only [sr2lagFFix, Finset.range_zero, Finset.sum_empty, Nat.add_zero] at hfa hfb
  refine ⟨⟨fun β hβ => cast _ (f1 _ (sr2lakqnx_ws hH pre hc hβ)),
    fun β hβ => cast _ (f2 _ (by have := sr2lakqnx_key hH hβ; nlinarith)),
    fun β hβ => cast _ (f1 _ (by have := (hH.ty β hβ).aa; omega)),
    fun β hβ => (sr2lakqnx_we hH _ pre hβ).trans (le_trans (by
      have := sr2lakqnx_wm_X hH.k100 (sr2lakqSz lay) 1 (by omega)
      simpa using this) (le_trans (by have := hpw 1 (by norm_num); simpa using this) hXB)),
    hBw, fun β hβ y => (sr2lakqnx_wc hH pre c hβ y).trans (le_trans (by
      have := hpw 1 (by norm_num); simpa using this) hXB), hBw,
    fun β hβ => castw _ (le_trans (hH.ty β hβ).pr hKB)⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact cast _ (f1 _ (by omega))
  · refine castw _ (f2 _ ?_)
    have : M + lay.labS * lay.labT * mu (sr2lagTbOf lay c).lsD (sr2lagTbOf lay c).ltD +
        lay.labS * lay.labT ≤ 2 * X * q + X := Nat.add_le_add hwt hlST
    nlinarith
  · exact castw _ (f1 _ (by omega))
  · exact cast _ (f1 _ (by
      have := hH.k100; omega))
  · exact cast _ (f4 _ hSc)
  · refine castw _ (f3 _ ?_)
    calc _ ≤ (2 * X * q) * (6 * X ^ 5) := Nat.mul_le_mul hwt hSc
      _ = 12 * X ^ 6 * q := by ring
  · exact castw _ (le_trans hp hKB)

end CW


section V

variable {lay : Sr2lakLay} {a : ℕ → ℤ} {K : ℕ}

theorem sr2lakqnx_V (hH : Sr2lakqnxH lay a K) {dd E M MB p : ℕ} {mu : ℕ → ℕ → ℕ}
    (pre : List ℕ) (hdd1 : 1 ≤ dd) (hddK : dd ≤ K) (hE : E ≤ K * lay.nB)
    (hSS : ∑ β ∈ range lay.nB, sr2lakqdSh lay (sr2lakqnAB lay a) β ≤ dd * E)
    (hM : M ≤ MB) (hmu : ∀ ls lt, mu ls lt ≤ MB) :
    ∑ c ∈ range (sr2lagNTb lay), sr2lakqnCV lay a dd E p M mu pre c ≤
      sr2lakqnxX K (sr2lakqSz lay) ^ 10 * (MB + 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hZ2, -⟩ := sr2lakqnx_sz lay
  obtain ⟨hKX, hZX, hKZ, hZZ, hKK, h2KZ, hK2, -, h22, h1000⟩ :=
    sr2lakqnx_X_facts K (sr2lakqSz lay) hH.k100 hZ2
  set X := sr2lakqnxX K (sr2lakqSz lay) with hXdef
  set q := MB + 1 with hq
  have hNTb : sr2lagNTb lay ≤ X := (sr2lakqnx_ntb_le lay).trans h22
  have hterm : ∀ c ∈ range (sr2lagNTb lay), sr2lakqnCV lay a dd E p M mu pre c ≤ 12 * X ^ 6 * q := by
    intro c _
    have hSc := sr2lakqnx_Sc_le hH hdd1 hddK hE hSS pre c
    have hwt := sr2lakqnx_wt (lay := lay) hH.k100 hM
      (hmu (sr2lagTbOf lay c).lsD (sr2lagTbOf lay c).ltD)
    unfold sr2lakqnCV
    split_ifs
    · calc _ ≤ (2 * X * q) * (6 * X ^ 5) := Nat.mul_le_mul hwt hSc
        _ = 12 * X ^ 6 * q := by ring
    · exact Nat.zero_le _
  calc _ ≤ ∑ _c ∈ range (sr2lagNTb lay), 12 * X ^ 6 * q := Finset.sum_le_sum hterm
    _ = sr2lagNTb lay * (12 * X ^ 6 * q) := by simp
    _ ≤ X * (12 * X ^ 6 * q) := Nat.mul_le_mul_right _ hNTb
    _ ≤ X ^ 10 * q := by
        have h2 : 12 * X ^ 7 ≤ X ^ 10 :=
          calc 12 * X ^ 7 ≤ X * X ^ 7 := Nat.mul_le_mul_right _ (by omega)
            _ = X ^ 8 := by ring
            _ ≤ X ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
        calc X * (12 * X ^ 6 * q) = 12 * X ^ 7 * q := by ring
          _ ≤ X ^ 10 * q := Nat.mul_le_mul_right _ h2

end V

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
# W16(a) affine kind RAM, class tests: the type constant `K` (`ModSr2LayAffineKindRamQNXk`)

Prefix `sr2lakqnx`. Generic in `nb`, `tys`, `a`, `U`: one number `K` bounds every constant of every
type, every entry of the constant table and of the exponent list.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The sum of the constants of one type. -/
noncomputable def sr2lakqnxBd (τ : Sr2lakTy) (aa : ℤ) (u : ℚ) : ℕ :=
  τ.nF + τ.nO + τ.ap + τ.tp + τ.nJ + τ.rho + Nat.factorial τ.nF + Nat.factorial τ.nO +
    sr2lakqnPR τ + sr2lakqnNC τ + sr2lakqnSpan τ + 2 ^ (τ.ap + τ.tp) * (1 + τ.nO) +
    sr2lakqnPR τ * sr2lakqnNC τ + aa.natAbs + aa.natAbs * sr2lakqnSpan τ +
    ⌈|u|⌉₊ * sr2lakqnSpan τ

/-- The constant `K`. -/
noncomputable def sr2lakqnxK (nb : ℕ) (tys : ℕ → Sr2lakTy) (a : ℕ → ℤ) (U : ℕ → ℚ)
    (extra : ℕ) : ℕ :=
  100 + 20 * nb + ∑ g ∈ range nb, sr2lakqnxBd (tys g) (a g) (U g) + extra

section K

variable {nb : ℕ} {tys : ℕ → Sr2lakTy} {a : ℕ → ℤ} {U : ℕ → ℚ} {extra : ℕ}

theorem sr2lakqnx_bd_le {g : ℕ} (hg : g < nb) :
    sr2lakqnxBd (tys g) (a g) (U g) ≤ sr2lakqnxK nb tys a U extra := by
  have := Finset.single_le_sum (f := fun g => sr2lakqnxBd (tys g) (a g) (U g))
    (fun _ _ => Nat.zero_le _) (mem_range.2 hg)
  unfold sr2lakqnxK; omega

theorem sr2lakqnx_k_ty {g : ℕ} (hg : g < nb) :
    Sr2lakqnxTy (tys g) (a g) (sr2lakqnxK nb tys a U extra) := by
  have h := sr2lakqnx_bd_le (tys := tys) (a := a) (U := U) (extra := extra) hg
  unfold sr2lakqnxBd at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem sr2lakqnx_k_100 : 100 ≤ sr2lakqnxK nb tys a U extra := by unfold sr2lakqnxK; omega

theorem sr2lakqnx_k_nb : 20 * nb ≤ sr2lakqnxK nb tys a U extra := by unfold sr2lakqnxK; omega

theorem sr2lakqnx_k_extra : extra ≤ sr2lakqnxK nb tys a U extra := by unfold sr2lakqnxK; omega

theorem sr2lakqnx_dec_le : ∀ (rs : List ℕ) (v k : ℕ), (sr2lakqbDec rs v).getD k 0 ≤ v
  | [], v, k => by simp [sr2lakqbDec]
  | r :: rs, v, 0 => by simp [sr2lakqbDec, Nat.mod_le]
  | r :: rs, v, k + 1 => by
    simp only [sr2lakqbDec, List.getD_cons_succ]
    exact (sr2lakqnx_dec_le rs (v / r) k).trans (Nat.div_le_self _ _)

theorem sr2lakqnx_blkL_le (τ : Sr2lakTy) {x : ℕ} (hx : x ∈ sr2lakqnBlkL τ) :
    x ≤ sr2lakqnPR τ * sr2lakqnNC τ + sr2lakqnPR τ + sr2lakqnSpan τ := by
  unfold sr2lakqnBlkL at hx
  rcases List.mem_append.1 hx with h | h
  · unfold sr2lakqnDecL at h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    have := sr2lakqnx_dec_le (sr2lakqbRs τ) (i / sr2lakqnNC τ) (i % sr2lakqnNC τ)
    have hi' := List.mem_range.1 hi
    have hn := sr2lakqn_nC_pos τ
    have : i / sr2lakqnNC τ < sr2lakqnPR τ := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi')
    omega
  · unfold sr2lakqnTabL at h
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 h
    have := sr2lakqn_tab_le τ (sr2lakqbDec (sr2lakqbRs τ) v)
    omega

theorem sr2lakqnx_bdTy_ge (τ : Sr2lakTy) (aa : ℤ) (u : ℚ) :
    sr2lakqnPR τ * sr2lakqnNC τ + sr2lakqnPR τ + sr2lakqnSpan τ ≤ sr2lakqnxBd τ aa u := by
  unfold sr2lakqnxBd; omega

theorem sr2lakqnx_co_le (g : ℕ) (hg : g ≤ nb) :
    sr2lakqnCO nb tys g ≤ sr2lakqnxK nb tys a U extra := by
  unfold sr2lakqnCO
  have h1 : ∑ h ∈ range g, (sr2lakqnBlkL (tys h)).length ≤
      ∑ h ∈ range nb, sr2lakqnxBd (tys h) (a h) (U h) := by
    calc ∑ h ∈ range g, (sr2lakqnBlkL (tys h)).length ≤ ∑ h ∈ range nb, (sr2lakqnBlkL (tys h)).length :=
          sum_le_sum_of_subset (range_subset_range.2 hg)
      _ ≤ _ := sum_le_sum fun h _ => by
          rw [sr2lakqn_blkL_length]
          have := sr2lakqnx_bdTy_ge (tys h) (a h) (U h)
          omega
  unfold sr2lakqnxK; omega

theorem sr2lakqnx_ct_len : (sr2lakqnCT nb tys a).length ≤ sr2lakqnxK nb tys a U extra := by
  rw [sr2lakqn_ct_length]; exact sr2lakqnx_co_le nb le_rfl

theorem sr2lakqnx_ct_le {x : ℕ} (hx : x ∈ sr2lakqnCT nb tys a) :
    x ≤ sr2lakqnxK nb tys a U extra := by
  unfold sr2lakqnCT at hx
  rcases List.mem_append.1 hx with h | h
  · obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 h
    have hg' := List.mem_range.1 hg
    have hb := sr2lakqnx_bd_le (tys := tys) (a := a) (U := U) (extra := extra) hg'
    have hco := sr2lakqnx_co_le (tys := tys) (a := a) (U := U) (extra := extra) g hg'.le
    have hco2 : sr2lakqnCO nb tys g + sr2lakqnPR (tys g) * sr2lakqnNC (tys g) ≤
        sr2lakqnxK nb tys a U extra := by
      have h1 := sr2lakqnx_co_le (tys := tys) (a := a) (U := U) (extra := extra) (g + 1) hg'
      unfold sr2lakqnCO at h1 ⊢
      rw [sum_range_succ, sr2lakqn_blkL_length] at h1
      omega
    unfold sr2lakqnRow at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    unfold sr2lakqnxBd at hb
    have h2 : 2 ^ (tys g).tp ≤ 2 ^ ((tys g).ap + (tys g).tp) * (1 + (tys g).nO) :=
      calc 2 ^ (tys g).tp ≤ 2 ^ ((tys g).ap + (tys g).tp) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
    have h3 : 1 + (tys g).nO ≤ 2 ^ ((tys g).ap + (tys g).tp) * (1 + (tys g).nO) :=
      Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | omega
      | (split_ifs <;> omega)
      | skip
  · obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 h
    have hg' := List.mem_range.1 hg
    have hb := sr2lakqnx_bd_le (tys := tys) (a := a) (U := U) (extra := extra) hg'
    have := sr2lakqnx_blkL_le _ hx
    have := sr2lakqnx_bdTy_ge (tys g) (a g) (U g)
    omega

theorem sr2lakqnx_eg_le {x : ℕ} (hx : x ∈ sr2lakqntEG nb tys U) :
    x ≤ sr2lakqnxK nb tys a U extra := by
  unfold sr2lakqntEG at hx
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
  have hg' := List.mem_range.1 hg
  have hb := sr2lakqnx_bd_le (tys := tys) (a := a) (U := U) (extra := extra) hg'
  unfold sr2lakqnxBd sr2lakqnSpan at hb
  omega

theorem sr2lakqnx_emax_le {lay : Sr2lakLay} (hty : Sr2lakqnTy lay nb tys) :
    sr2lakqEmax lay U ≤ sr2lakqnxK nb tys a U extra * lay.nB := by
  unfold sr2lakqEmax
  calc ∑ β ∈ range lay.nB, ⌈|U (lay.blkTy β)|⌉₊ * (17 * ((lay.ty β).nF + (lay.ty β).nO))
      ≤ ∑ _β ∈ range lay.nB, sr2lakqnxK nb tys a U extra := sum_le_sum fun β hβ => by
        have hg := hty.g β (mem_range.1 hβ)
        have hb := sr2lakqnx_bd_le (tys := tys) (a := a) (U := U) (extra := extra) hg
        have e : lay.ty β = tys (lay.blkTy β) := by rw [← hty.tys]; rfl
        rw [e]
        unfold sr2lakqnxBd sr2lakqnSpan at hb
        omega
    _ = _ := by simp [mul_comm]

end K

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
# W16(a) affine kind RAM, class tests: the top word and space facts (`ModSr2LayAffineKindRamQNXw`)

Prefix `sr2lakqnx`. Generic: `Sr2lakqntWd` and the space bound `DP + OffB + LenB ≤ SC + W0` of
`sr2lakqnt_meets`, from `Sr2lakqnxH lay a K` and `X^10 (MB+1) ≤ W0`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section Wd

variable {lay : Sr2lakLay} {a : ℕ → ℤ} {K : ℕ}

theorem sr2lakqnx_ss_xm (hH : Sr2lakqnxH lay a K) {nb : ℕ} {tys : ℕ → Sr2lakTy} {U : ℕ → ℚ}
    {dd : ℕ} (hty : Sr2lakqnTy lay nb tys) (ha : ∀ g < nb, (a g).natAbs ≤ dd * ⌈|U g|⌉₊)
    (hddK : dd ≤ K) (hE : sr2lakqEmax lay U ≤ K * lay.nB) :
    ∑ β ∈ range lay.nB, sr2lakqdSh lay (sr2lakqnAB lay a) β ≤ dd * sr2lakqEmax lay U ∧
      dd * sr2lakqEmax lay U ≤ sr2lakqnxX K (sr2lakqSz lay) * sr2lakqnxX K (sr2lakqSz lay) := by
  obtain ⟨hnB, -, -, -, -, -, -, -, -, -, -, -, hZ2, -⟩ := sr2lakqnx_sz lay
  obtain ⟨hKX, hZX, hKZ, hZZ, hKK, -⟩ := sr2lakqnx_X_facts K (sr2lakqSz lay) hH.k100 hZ2
  refine ⟨sr2lakqnt_ss_le lay hty ha, ?_⟩
  calc dd * sr2lakqEmax lay U ≤ K * (K * sr2lakqSz lay) :=
        Nat.mul_le_mul hddK (hE.trans (Nat.mul_le_mul_left _ hnB))
    _ = (K * K) * sr2lakqSz lay := by ring
    _ ≤ _ := Nat.mul_le_mul hKK hZX

set_option maxHeartbeats 1600000 in
theorem sr2lakqnx_wd {lim : Limits} (hH : Sr2lakqnxH lay a K) {nb : ℕ} {tys : ℕ → Sr2lakTy}
    {U : ℕ → ℚ} {dd p Wap NCm SPm W0 MB : ℕ} (hty : Sr2lakqnTy lay nb tys)
    (ha : ∀ g < nb, (a g).natAbs ≤ dd * ⌈|U g|⌉₊)
    (hct : ∀ x ∈ sr2lakqnCT nb tys a, x ≤ K) (heg : ∀ x ∈ sr2lakqntEG nb tys U, x ≤ K)
    (hnct : (sr2lakqnCT nb tys a).length ≤ K) (hnb : nb ≤ K) (hdd1 : 1 ≤ dd) (hddK : dd ≤ K)
    (hp : p ≤ K) (hwap : 2 + Wap ≤ K) (hnc : 3 * NCm ≤ K) (hsp : SPm + 1 ≤ K)
    (hE : sr2lakqEmax lay U ≤ K * lay.nB)
    (hW0 : sr2lakqnxX K (sr2lakqSz lay) ^ 10 * (MB + 1) ≤ W0)
    (hw0 : (W0 : ℤ) + lim.space ≤ lim.word) :
    Sr2lakqntWd lim lay nb tys a U dd p Wap NCm SPm W0 := by
  obtain ⟨hnB, hdX, hdZ, hmF, hmO, hRHO, hAP, hSP, hRL, hTP, hRT, hdIn, hZ2, hsum⟩ :=
    sr2lakqnx_sz lay
  obtain ⟨hKX, hZX, hKZ, hZZ, hKK, h2KZ, hK2, -, h22, h1000⟩ :=
    sr2lakqnx_X_facts K (sr2lakqSz lay) hH.k100 hZ2
  obtain ⟨hlS, hlT, -⟩ := sr2lakqnx_labST (lay := lay) hH.k100
  obtain ⟨hSS, hdE⟩ := sr2lakqnx_ss_xm hH hty ha hddK hE
  set X := sr2lakqnxX K (sr2lakqSz lay) with hXdef
  have hXW : X * X ≤ W0 := by
    have h3 : X * X ≤ X ^ 10 := by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
    exact h3.trans (le_trans (Nat.le_mul_of_pos_right _ (by omega)) hW0)
  have hX1 : X ≤ W0 := le_trans (Nat.le_mul_self X) hXW
  have hX3 : X ^ 3 ≤ W0 := by
    have h3 : X ^ 3 ≤ X ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
    exact h3.trans (le_trans (Nat.le_mul_of_pos_right _ (by omega)) hW0)
  have hEmX : sr2lakqEmax lay U ≤ X :=
    (hE.trans (Nat.mul_le_mul_left _ hnB)).trans hKZ
  refine ⟨hw0, fun x hx => (hct x hx).trans (hKX.trans hX1), fun x hx => (heg x hx).trans (hKX.trans hX1),
    hnct.trans (hKX.trans hX1), hnb.trans (hKX.trans hX1), hddK.trans (hKX.trans hX1),
    hp.trans (hKX.trans hX1), ?_, ?_, ?_, hlS.trans hX1, hlT.trans hX1, ?_, ?_, ?_, hEmX.trans hX1,
    hSS.trans (hdE.trans hXW), ?_⟩
  · omega
  · omega
  · omega
  · calc 2 ^ (2 * sr2lakqEmax lay U + 2 + Wap) ≤ 2 ^ (3 * (K * sr2lakqSz lay)) :=
          Nat.pow_le_pow_right (by norm_num) (by
            have := hE.trans (Nat.mul_le_mul_left K hnB)
            nlinarith)
      _ = (2 ^ (K * sr2lakqSz lay)) ^ 3 := by rw [← pow_mul]; ring_nf
      _ ≤ X ^ 3 := Nat.pow_le_pow_left h2KZ 3
      _ ≤ W0 := hX3
  · have hxm := sr2lakqnt_xm1 lay a
    have hd0 : sr2lakqdD0 lay (sr2lakqnAB lay a) dd (sr2lakqEmax lay U) ≤ dd * sr2lakqEmax lay U := by
      unfold sr2lakqdD0; omega
    unfold sr2lakqnXM1 at *
    have hxm' : sr2lakqdXM lay (sr2lakqnAB lay a) = 2 * ∑ β ∈ range lay.nB,
        sr2lakqdSh lay (sr2lakqnAB lay a) β := by
      unfold sr2lakqdXM; rw [Finset.mul_sum]
    have h4 : 4 * (X * X) ≤ W0 := by
      have : 4 * (X * X) ≤ X * (X * X) := Nat.mul_le_mul_right _ (by omega)
      have e3 : X * (X * X) = X ^ 3 := by ring
      omega
    have : dd ≤ X := hddK.trans hKX
    have : 1000 * X ≤ X * X := Nat.mul_le_mul_right _ h1000
    omega
  · exact (sr2lakqnx_ntb_le lay).trans (h22.trans hX1)
  · exact hdE.trans hXW

end Wd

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
# W16(a) affine kind RAM, class tests: the constant of a layout (`ModSr2LayAffineKindRamQNXi`)

Prefix `sr2lakqnx`. For `lay = sr2lakLay L n η N es`, `a = sr2lakqdA L p`, `U = sr2laktrU L p`: the
type conditions `Sr2lakqnTy` and the generic bound data `Sr2lakqnxH` with `K = 3 K0 + 2`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section Inst

variable (L : Sr2LaySpec) (n p : ℕ)

/-- The part of `K0` that does not depend on the types. -/
noncomputable def sr2lakqnxEx : ℕ :=
  sr2lakqenRc L n + (10 + 2 ^ sr2lakzwWc L n * (1 + sr2lakzwWc L n)) + 8 * sr2lakzwWc L n +
    sr2lakqdDen L p + p

/-- `K0`: bounds the constants of the types. -/
noncomputable def sr2lakqnxK0 : ℕ :=
  sr2lakqnxK L.nb (sr2lakTys L n) (sr2lakqdA L p) (sr2laktrU L p) (sr2lakqnxEx L n p)

/-- `K = 3 K0 + 2`. -/
noncomputable def sr2lakqnxKK : ℕ := 3 * sr2lakqnxK0 L n p + 2

variable (η : ℚ) (N : ℕ) (es : List ℕ)

theorem sr2lakqnx_ty_inst : Sr2lakqnTy (sr2lakLay L n η N es) L.nb (sr2lakTys L n) :=
  ⟨sr2lakro_blkTy_lt L n η N es, rfl, sr2lakrj_JT_le L n η N es⟩

theorem sr2lakqnx_ty_mono {τ : Sr2lakTy} {aa : ℤ} {K K' : ℕ} (h : Sr2lakqnxTy τ aa K)
    (hK : K ≤ K') : Sr2lakqnxTy τ aa K' :=
  ⟨h.nF.trans hK, h.nO.trans hK, h.ap.trans hK, h.tp.trans hK, h.nJ.trans hK, h.rho.trans hK,
    h.fF.trans hK, h.fO.trans hK, h.pr.trans hK, h.nc.trans hK, h.sp.trans hK, h.ak.trans hK,
    h.aa.trans hK⟩

theorem sr2lakqnx_H_inst :
    Sr2lakqnxH (sr2lakLay L n η N es) (sr2lakqdA L p) (sr2lakqnxKK L n p) := by
  set lay := sr2lakLay L n η N es with hlay
  have hty := sr2lakqnx_ty_inst L n η N es
  have hK0 : 100 ≤ sr2lakqnxK0 L n p := sr2lakqnx_k_100
  have hex : sr2lakqnxEx L n p ≤ sr2lakqnxK0 L n p := sr2lakqnx_k_extra
  have hKK : sr2lakqnxK0 L n p ≤ sr2lakqnxKK L n p := by unfold sr2lakqnxKK; omega
  obtain ⟨hnB, -⟩ := sr2lakqnx_sz lay
  refine ⟨by unfold sr2lakqnxKK; omega, ?_, ?_, fun β hβ => ?_, hty.jt⟩
  · have h0 : sr2lagRad lay ≤ 272 * Nat.factorial (sr2lakzwWc L n) := sr2lakzw_rad_le L n η N es
    have : sr2lakqenRc L n ≤ sr2lakqnxK0 L n p := by unfold sr2lakqnxEx at hex; omega
    unfold sr2lakqenRc at this; omega
  · refine (sr2lakzw_nd_le L n η N es).trans ?_
    have h1 : 10 + 2 ^ sr2lakzwWc L n * (1 + sr2lakzwWc L n) ≤ sr2lakqnxKK L n p := by
      unfold sr2lakqnxEx at hex; omega
    have h2 : 8 * (sr2lakzwWc L n * lay.nB) ≤ sr2lakqnxKK L n p * sr2lakqSz lay :=
      calc 8 * (sr2lakzwWc L n * lay.nB) = (8 * sr2lakzwWc L n) * lay.nB := by ring
        _ ≤ sr2lakqnxKK L n p * sr2lakqSz lay :=
          Nat.mul_le_mul (by unfold sr2lakqnxEx at hex; omega) hnB
    exact Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by norm_num) h2)
  · have hg := hty.g β hβ
    have e : lay.ty β = sr2lakTys L n (lay.blkTy β) := rfl
    rw [e]
    exact sr2lakqnx_ty_mono (sr2lakqnx_k_ty (tys := sr2lakTys L n) (a := sr2lakqdA L p)
      (U := sr2laktrU L p) (extra := sr2lakqnxEx L n p) hg) hKK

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
# W16(a) affine kind RAM, class tests: the block time (`ModSr2LayAffineKindRamQNXq`)

Prefix `sr2lakqnx`. Generic in `Sr2lakqnxH lay a K`: with `m = 3 K K Z`, every block time
`sr2lakqnBcLTc` is at most `60000 (m+1)^3`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section Q

variable {lay : Sr2lakLay} {a : ℕ → ℤ} {K : ℕ}

/-- The size `m = 3 K K Z`. -/
def sr2lakqnxM (K Z : ℕ) : ℕ := 3 * K * K * Z

theorem sr2lakqnx_len_le {dd E : ℕ}
    (hSS : ∑ β ∈ range lay.nB, sr2lakqdSh lay (sr2lakqnAB lay a) β ≤ dd * E) {β : ℕ}
    (hβ : β ≤ lay.nB) :
    sr2lakqnLenB (sr2lakqdSh lay (sr2lakqnAB lay a)) β ≤ 2 * (dd * E) + 1 := by
  unfold sr2lakqnLenB
  have : ∑ i ∈ range β, sr2lakqdSh lay (sr2lakqnAB lay a) i ≤
      ∑ i ∈ range lay.nB, sr2lakqdSh lay (sr2lakqnAB lay a) i :=
    sum_le_sum_of_subset (range_subset_range.2 hβ)
  rw [← mul_sum]; omega

set_option maxHeartbeats 1600000 in
theorem sr2lakqnx_bct (hH : Sr2lakqnxH lay a K) {dd E : ℕ} (hddK : dd ≤ K) (hE : E ≤ K * lay.nB)
    (hSS : ∑ β ∈ range lay.nB, sr2lakqdSh lay (sr2lakqnAB lay a) β ≤ dd * E)
    (pre : List ℕ) {c β : ℕ} (hβ : β < lay.nB) :
    sr2lakqnBcLTc lay a pre c β ≤ 60000 * (sr2lakqnxM K (sr2lakqSz lay) + 1) ^ 3 := by
  obtain ⟨hnB, hdX, hdZ, hmF, hmO, hRHO, hAP, hSP, hRL, hTP, hRT, hdIn, hZ2, hsum⟩ :=
    sr2lakqnx_sz lay
  have ty := hH.ty β hβ
  have hrad := hH.rad
  have hK := hH.k100
  have hlen := sr2lakqnx_len_le hSS hβ.le
  have hde : dd * E ≤ K * (K * sr2lakqSz lay) :=
    Nat.mul_le_mul hddK (hE.trans (Nat.mul_le_mul_left _ hnB))
  have hKKZ : K * K * 2 ≤ K * K * sr2lakqSz lay := Nat.mul_le_mul_left _ hZ2
  have hKK : 100 * K ≤ K * K := Nat.mul_le_mul_right _ hK
  have hKZ : K * 2 ≤ K * sr2lakqSz lay := Nat.mul_le_mul_left _ hZ2
  have e1 : K * (K * sr2lakqSz lay) = K * K * sr2lakqSz lay := by ring
  have hsh : (a (lay.blkTy β)).natAbs * sr2lakqnSpan (lay.ty β) ≤ K * K :=
    Nat.mul_le_mul ty.aa ty.sp
  have := ty.nF; have := ty.nO; have := ty.ap; have := ty.tp; have := ty.nJ; have := ty.rho
  have := ty.pr; have := ty.nc; have := ty.sp
  have hZm : sr2lakqSz lay ≤ 3 * K * K * sr2lakqSz lay := by nlinarith
  have hKm : K ≤ 3 * K * K * sr2lakqSz lay := by nlinarith
  have hKm2 : K * K ≤ 3 * K * K * sr2lakqSz lay := by nlinarith
  unfold sr2lakqnBcLTc
  refine sr2lakqnx_bclt_le (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β) (m := sr2lakqnxM K (sr2lakqSz lay))
    (Rb := sr2lagRad lay) (PR := sr2lakqnPR (lay.ty β)) (nC := sr2lakqnNC (lay.ty β))
    (SPAN := sr2lakqnSpan (lay.ty β))
    (LEN := sr2lakqnLenB (sr2lakqdSh lay (sr2lakqnAB lay a)) β)
    (SH := (a (lay.blkTy β)).natAbs * sr2lakqnSpan (lay.ty β)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp only [sr2lakqnWPOf, sr2lakqnxM]
  all_goals try omega
  all_goals nlinarith [hlen, hde, e1, hKKZ, hKK, hK]

end Q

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
# W16(a) affine kind RAM, class tests: the space (`ModSr2LayAffineKindRamQNXr`)

Prefix `sr2lakqnx`. The cells used by the top body above `SC`: at most `100 K K Z Z`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2lakqnx_arith (K Z : ℕ) (hK : 100 ≤ K) (hZ : 2 ≤ Z) :
    Z ≤ K * Z ∧ 2 * (K * K * Z) ≤ K * K * Z * Z ∧ Z ≤ K * K * Z * Z ∧
      Z * (2 * (K * (K * Z)) + 1) ≤ 3 * (K * K * Z * Z) ∧ K ≤ K * K * Z * Z ∧
      K * Z ≤ K * K * Z := by
  have h1 : Z ≤ K * Z := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : 2 * (K * K * Z) ≤ K * K * Z * Z := by
    have := Nat.mul_le_mul_left (K * K * Z) hZ; linarith
  have h3 : K * Z ≤ K * K * Z := by
    have : K * Z * 1 ≤ K * Z * K := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have h4 : K * K * Z ≤ K * K * Z * Z := by
    have := Nat.mul_le_mul_left (K * K * Z) (show 1 ≤ Z by omega); linarith
  have h5 : K ≤ K * Z := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨h1, h2, by omega, ?_, by omega, h3⟩
  have e : Z * (2 * (K * (K * Z)) + 1) = 2 * (K * K * Z * Z) + Z := by ring
  omega

section R

variable {lay : Sr2lakLay} {a : ℕ → ℤ} {K : ℕ}

theorem sr2lakqnx_offB_le {dd E : ℕ}
    (hSS : ∑ β ∈ range lay.nB, sr2lakqdSh lay (sr2lakqnAB lay a) β ≤ dd * E) :
    sr2lakqnOffB (sr2lakqdSh lay (sr2lakqnAB lay a)) lay.nB ≤
      lay.nB * (2 * (dd * E) + 1) := by
  unfold sr2lakqnOffB
  calc ∑ i ∈ range lay.nB, sr2lakqnLenB (sr2lakqdSh lay (sr2lakqnAB lay a)) i
      ≤ ∑ _i ∈ range lay.nB, (2 * (dd * E) + 1) := sum_le_sum fun i hi =>
        sr2lakqnx_len_le hSS (mem_range.1 hi).le
    _ = _ := by simp [mul_comm]

set_option maxHeartbeats 1600000 in
theorem sr2lakqnx_hsp (hH : Sr2lakqnxH lay a K) {nb dd Wap NCm SPm LAY MT FR SC : ℕ}
    {tys : ℕ → Sr2lakTy} {U : ℕ → ℚ} (hty : Sr2lakqnTy lay nb tys)
    (hddK : dd ≤ K) (hE : sr2lakqEmax lay U ≤ K * lay.nB)
    (hSS : ∑ β ∈ range lay.nB, sr2lakqdSh lay (sr2lakqnAB lay a) β ≤ dd * sr2lakqEmax lay U)
    (hct : (sr2lakqnCT nb tys a).length ≤ K) (hnb : nb ≤ K) (hwap : Wap ≤ K) (hnc : NCm ≤ K)
    (hsp : SPm + 1 ≤ K) :
    (sr2lakqntAd lay (sr2lakqnCT nb tys a).length nb (2 * sr2lakqEmax lay U + 2 + Wap)
        (sr2lakqnXM1 lay a) NCm SPm LAY MT FR SC).DP +
      sr2lakqnOffB (sr2lakqdSh lay (sr2lakqnAB lay a)) lay.nB +
      sr2lakqnLenB (sr2lakqdSh lay (sr2lakqnAB lay a)) lay.nB ≤
      SC + 100 * K * K * sr2lakqSz lay * sr2lakqSz lay := by
  obtain ⟨hnB, hdX, hdZ, hmF, hmO, hRHO, hAP, hSP, hRL, hTP, hRT, hdIn, hZ2, hsum⟩ :=
    sr2lakqnx_sz lay
  have hK := hH.k100
  have hde : dd * sr2lakqEmax lay U ≤ K * (K * sr2lakqSz lay) :=
    Nat.mul_le_mul hddK (hE.trans (Nat.mul_le_mul_left _ hnB))
  have hoff := sr2lakqnx_offB_le hSS
  have hlen := sr2lakqnx_len_le (β := lay.nB) hSS le_rfl
  have h1 : lay.nB * (2 * (dd * sr2lakqEmax lay U) + 1) ≤
      sr2lakqSz lay * (2 * (K * (K * sr2lakqSz lay)) + 1) :=
    Nat.mul_le_mul hnB (by omega)
  have hrs := sr2lakqn_rsC_length lay
  have hxm : sr2lakqnXM1 lay a = 2 * ∑ β ∈ range lay.nB, sr2lakqdSh lay (sr2lakqnAB lay a) β + 1 :=
    sr2lakqnt_xm1 lay a
  have hEK : sr2lakqEmax lay U ≤ K * sr2lakqSz lay := hE.trans (Nat.mul_le_mul_left _ hnB)
  have e1 : K * (K * sr2lakqSz lay) = K * K * sr2lakqSz lay := by ring
  have hZ : 2 ≤ sr2lakqSz lay := hZ2
  have hKZ : 100 * sr2lakqSz lay ≤ K * sr2lakqSz lay := Nat.mul_le_mul_right _ hK
  have hKKZ : 100 * (K * sr2lakqSz lay) ≤ K * K * sr2lakqSz lay := by
    have := Nat.mul_le_mul_right (K * sr2lakqSz lay) hK; nlinarith
  have hZZ : 2 * sr2lakqSz lay ≤ sr2lakqSz lay * sr2lakqSz lay := Nat.mul_le_mul_right _ hZ
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := sr2lakqnx_arith K (sr2lakqSz lay) hK hZ2
  have e2 : 100 * K * K * sr2lakqSz lay * sr2lakqSz lay = 100 * (K * K * sr2lakqSz lay * sr2lakqSz lay) := by ring
  rw [e2]
  simp only [sr2lakqntAd]
  omega

end R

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
# W16(a) affine kind RAM, class tests: the total time (`ModSr2LayAffineKindRamQNXu`)

Prefix `sr2lakqnx`. Generic: with `m = 3 K K Z` the top time `sr2lakqntT` (block bound
`60000 (m+1)^3`) is at most `100000 (NTb+1) (m+1)^4`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section U

variable {lay : Sr2lakLay} {a : ℕ → ℤ} {K : ℕ}

set_option maxHeartbeats 4000000 in
theorem sr2lakqnx_tt (hH : Sr2lakqnxH lay a K) {nb dd Wap : ℕ} {tys : ℕ → Sr2lakTy} {U : ℕ → ℚ}
    (hty : Sr2lakqnTy lay nb tys) (hddK : dd ≤ K) (hE : sr2lakqEmax lay U ≤ K * lay.nB)
    (hSS : ∑ β ∈ range lay.nB, sr2lakqdSh lay (sr2lakqnAB lay a) β ≤ dd * sr2lakqEmax lay U)
    (hct : (sr2lakqnCT nb tys a).length ≤ K) (hnb : nb ≤ K) (hwap : Wap ≤ K) :
    sr2lakqntT (sr2lakqnCT nb tys a).length nb (sr2lakqnRsC lay).length
        (lay.RL + lay.SP + lay.AP) (lay.RT + lay.TP) lay.dIn (2 * sr2lakqEmax lay U + 2 + Wap)
        (sr2lakqnXM1 lay a)
        (sr2lakqdD0 lay (sr2lakqnAB lay a) dd (sr2lakqEmax lay U)) dd (sr2lagNTb lay)
        (sr2lakqnPcT lay a (60000 * (sr2lakqnxM K (sr2lakqSz lay) + 1) ^ 3)) lay.nB ≤
      100000 * (sr2lagNTb lay + 1) * (sr2lakqnxM K (sr2lakqSz lay) + 1) ^ 4 := by
  obtain ⟨hnB, hdX, hdZ, hmF, hmO, hRHO, hAP, hSP, hRL, hTP, hRT, hdIn, hZ2, hsum⟩ :=
    sr2lakqnx_sz lay
  have hK := hH.k100
  have hde : dd * sr2lakqEmax lay U ≤ K * (K * sr2lakqSz lay) :=
    Nat.mul_le_mul hddK (hE.trans (Nat.mul_le_mul_left _ hnB))
  have hEK : sr2lakqEmax lay U ≤ K * sr2lakqSz lay := hE.trans (Nat.mul_le_mul_left _ hnB)
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := sr2lakqnx_arith K (sr2lakqSz lay) hK hZ2
  have a7 : K ≤ K * K * sr2lakqSz lay := le_trans (Nat.le_mul_of_pos_right _ (by omega)) a6
  have a8 : 4 * sr2lakqSz lay ≤ K * K * sr2lakqSz lay := by
    have := Nat.mul_le_mul_right (sr2lakqSz lay) hK
    omega
  have a9 : 100 * (K * sr2lakqSz lay) ≤ K * K * sr2lakqSz lay := by
    have := Nat.mul_le_mul_right (K * sr2lakqSz lay) hK
    nlinarith
  have hd0 : sr2lakqdD0 lay (sr2lakqnAB lay a) dd (sr2lakqEmax lay U) ≤ dd * sr2lakqEmax lay U := by
    unfold sr2lakqdD0; omega
  have hxm := sr2lakqnt_xm1 lay a
  have hrs := sr2lakqn_rsC_length lay
  have e1 : K * (K * sr2lakqSz lay) = K * K * sr2lakqSz lay := by ring
  have e2 : sr2lakqnxM K (sr2lakqSz lay) = 3 * (K * K * sr2lakqSz lay) := by
    unfold sr2lakqnxM; ring
  unfold sr2lakqnPcT
  refine sr2lakqnx_T_le (m := sr2lakqnxM K (sr2lakqSz lay)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals rw [e2]
  all_goals unfold sr2lakqnXM1 at *
  all_goals omega
end U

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
# W16(a) affine kind RAM, class tests: the contract (`ModSr2LayAffineKindRamQNXp`)

Prefix `sr2lakqnx`. **`sr2lakqc_proc_done : type_of% @sr2lakqc_proc`**, from `sr2lakqnt_meets`.

* Code: `sr2lakqntBody` then `sr2lakqnLibL`, `PcB`, `PcA`, `PcC`, `Tl`, `Rs`, `Pp`, `Pa`, `Prod`,
  the two `sr2lkrc` tables and the writer, at `base`.
* Constants: `K0 = sr2lakqnxK0 L n p` bounds all constants; the code constants `Wap = NCm = SPm = K0`.
* Need: word `F(N) (numR numJ 2^w + 2)` with `F = 2^(10 K (K+1) (13 t + 2))`, `K = 3 K0 + 2`;
  cells word plus `100 K K Z Z` (the word bounds are in `+ lim.space` form, so the cells hold them).
  The run is done in `lim' = {lim with space := SC + 100 K K Z Z}` and lifted
  (`sr2lakqnx_meets_mono`).
* Time: `sr2lakqntT … ≤ 100000 (NTb+1) (m+1)^4`, `m = 3 K K Z`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option linter.unusedSectionVars false

section Defs

variable (L : Sr2LaySpec) (n p : ℕ)

/-- The class-test code. -/
noncomputable def sr2lakqnxCode (base : ℕ) : List Stmt :=
  sr2lakqntBody base L.nb (sr2lakTys L n) (sr2lakqdA L p) (sr2lakqdDen L p) p (sr2lakqnxK0 L n p)
      (sr2lakqnxK0 L n p) (sr2lakqnxK0 L n p) ::
    (sr2lakqnLibL base ++ [sr2lakqnPcBBody base, sr2lakqnPcABody base, sr2lakqnPcCBody base,
      sr2lakqnTlBody base, sr2lakqntRsBody (base + 21), sr2lakqntPpBody (base + 21),
      sr2lakqntPaBody (base + 21), sr2lakqntProdBody,
      sr2lkrcBody (sr2lakqnCT L.nb (sr2lakTys L n) (sr2lakqdA L p)),
      sr2lkrcBody (sr2lakqntEG L.nb (sr2lakTys L n) (sr2laktrU L p)), sr2lakqntWBody base])

/-- The time. -/
noncomputable def sr2lakqnxTT (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lakqntT (sr2lakqnCT L.nb (sr2lakTys L n) (sr2lakqdA L p)).length L.nb
    (sr2lakqnRsC (sr2lakLay L n η N es)).length
    ((sr2lakLay L n η N es).RL + (sr2lakLay L n η N es).SP + (sr2lakLay L n η N es).AP)
    ((sr2lakLay L n η N es).RT + (sr2lakLay L n η N es).TP) (sr2lakLay L n η N es).dIn
    (2 * sr2lakqEmax (sr2lakLay L n η N es) (sr2laktrU L p) + 2 + sr2lakqnxK0 L n p)
    (sr2lakqnXM1 (sr2lakLay L n η N es) (sr2lakqdA L p))
    (sr2lakqdD0 (sr2lakLay L n η N es) (sr2lakqnAB (sr2lakLay L n η N es) (sr2lakqdA L p))
      (sr2lakqdDen L p) (sr2lakqEmax (sr2lakLay L n η N es) (sr2laktrU L p)))
    (sr2lakqdDen L p) (sr2lagNTb (sr2lakLay L n η N es))
    (sr2lakqnPcT (sr2lakLay L n η N es) (sr2lakqdA L p)
      (60000 * (sr2lakqnxM (sr2lakqnxKK L n p) (sr2lakqSz (sr2lakLay L n η N es)) + 1) ^ 3))
    (sr2lakLay L n η N es).nB

/-- The coefficient `A` of `t = A (log₂ N + 1)`. -/
noncomputable def sr2lakqnxA (η : ℚ) : ℕ := sr2lakzwWc L n * L.nb * sr2lakrvBc L n η

/-- `F(N) = 2^(10 K (K+1) (13 t + 2))` in product form. -/
noncomputable def sr2lakqnxF (η : ℚ) (N : ℕ) : ℕ :=
  2 ^ (20 * (sr2lakqnxKK L n p * (sr2lakqnxKK L n p + 1))) *
    2 ^ (130 * (sr2lakqnxKK L n p * (sr2lakqnxKK L n p + 1)) * sr2lakqnxA L n η * (Nat.log2 N + 1))

/-- The cells `100 K K (13 t + 2)^2`. -/
noncomputable def sr2lakqnxG (η : ℚ) (N : ℕ) : ℕ :=
  100 * sr2lakqnxKK L n p * sr2lakqnxKK L n p *
    (13 * (sr2lakqnxA L n η * (Nat.log2 N + 1)) + 2) ^ 2

/-- The need. -/
noncomputable def sr2lakqnxNeed (η : ℚ) (ps : List ℕ) : Need :=
  ⟨sr2lakqnxF L n p η (ps.getD 0 0) * (ps.getD 1 0 * ps.getD 3 0 * ps.getD 4 0 + 2),
    sr2lakqnxF L n p η (ps.getD 0 0) * (ps.getD 1 0 * ps.getD 3 0 * ps.getD 4 0 + 2) +
      sr2lakqnxG L n p η (ps.getD 0 0), 21⟩

theorem sr2lakqnx_need_poly (η : ℚ) : PolyNeedN (sr2lakqnxNeed L n p η) := by
  refine sr2lakqnx_poly_need (F := sr2lakqnxF L n p η) (G := sr2lakqnxG L n p η) ?_ ?_
    (fun ps => rfl)
  · unfold sr2lakqnxF
    exact sr2lakrv_pb_mul (sr2lakrv_pb_const _) (sr2lakrv_pb_exp _)
  · unfold sr2lakqnxG
    refine sr2lakrv_pb_mul (sr2lakrv_pb_const _) (sr2lakrv_pb_pow
      (sr2lakrv_pb_add (sr2lakrv_pb_mul (sr2lakrv_pb_const _) (sr2lakrv_pb_mul
        (sr2lakrv_pb_const _) sr2lakrv_pb_log)) (sr2lakrv_pb_const _)) 2)

end Defs

section Mass2

variable (lay : Sr2lakLay) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
  (π : Fin numJ → Fin nP) {μ : ℕ → ℤ} {MT : ℕ}

theorem sr2lakqnx_mass_len : (sr2lakqMass lay inst π).length = lay.labS * lay.labT + 1 := by
  simp [sr2lakqMass]

theorem sr2lakqnx_mass_mt (h : Seg μ MT (sr2lakqMass lay inst π)) :
    ∀ ls < lay.labS, ∀ lt < lay.labT,
      μ (MT + ls * lay.labT + lt) = ((sr2lattMu lay inst π ls lt : ℕ) : ℤ) := by
  intro ls hls lt hlt
  have hi : ls * lay.labT + lt < lay.labS * lay.labT := by
    calc ls * lay.labT + lt < ls * lay.labT + lay.labT := by omega
      _ = (ls + 1) * lay.labT := by ring
      _ ≤ lay.labS * lay.labT := Nat.mul_le_mul_right _ hls
  have hl : ls * lay.labT + lt < (sr2lakqMass lay inst π).length := by
    rw [sr2lakqnx_mass_len]; omega
  have := Seg.getD h hl
  rw [← add_assoc] at this
  rw [this]
  unfold sr2lakqMass
  rw [List.getD_append _ _ _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi)]
  simp only [List.getElem_map, List.getElem_range]
  have hpos : 0 < lay.labT := by omega
  rw [Nat.add_comm (ls * lay.labT) lt, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt, zero_add]

theorem sr2lakqnx_mass_m (h : Seg μ MT (sr2lakqMass lay inst π)) :
    μ (MT + lay.labS * lay.labT) = ((max 1 (sr2lattMuTot inst) : ℕ) : ℤ) := by
  have hl : lay.labS * lay.labT < (sr2lakqMass lay inst π).length := by
    rw [sr2lakqnx_mass_len]; omega
  have := Seg.getD h hl
  rw [this]
  unfold sr2lakqMass
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

end Mass2

section Facts

variable (L : Sr2LaySpec) (n p : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

theorem sr2lakqnx_tN : sr2lakqenTN L n η N = sr2lakqnxA L n η * (Nat.log2 N + 1) := by
  unfold sr2lakqenTN sr2lakrvB sr2lakqnxA; ring

theorem sr2lakqnx_z_le {t : ℕ} {lay : Sr2lakLay} (hsz : Sr2lakqkdSz lay t) :
    sr2lakqSz lay ≤ 13 * t + 2 := by
  have h1 := hsz.base.dIn
  have h2 := hsz.base.dX
  have h3 := hsz.base.dZ
  have h4 := hsz.base.mF
  have h5 := hsz.base.rho
  have h6 := hsz.mO
  have h7 := hsz.nB
  have hdI : lay.dIn = lay.dX + lay.dZ + (lay.AP + lay.SP + lay.RL) + (lay.TP + lay.RT) := rfl
  unfold sr2lakqSz
  omega

theorem sr2lakqnx_X10_le {lay : Sr2lakLay} {t : ℕ} (hsz : Sr2lakqkdSz lay t)
    (ht : t = sr2lakqnxA L n η * (Nat.log2 N + 1)) :
    sr2lakqnxX (sr2lakqnxKK L n p) (sr2lakqSz lay) ^ 10 ≤ sr2lakqnxF L n p η N := by
  have hz := sr2lakqnx_z_le hsz
  unfold sr2lakqnxX sr2lakqnxF
  rw [← pow_mul, ← pow_add]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  calc sr2lakqnxKK L n p * (sr2lakqnxKK L n p + 1) * sr2lakqSz lay * 10
      = 10 * (sr2lakqnxKK L n p * (sr2lakqnxKK L n p + 1) * sr2lakqSz lay) := by ring
    _ ≤ 10 * (sr2lakqnxKK L n p * (sr2lakqnxKK L n p + 1) * (13 * t + 2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hz)
    _ = _ := by rw [ht]; ring

theorem sr2lakqnx_Q_le {lay : Sr2lakLay} {t : ℕ} (hsz : Sr2lakqkdSz lay t)
    (ht : t = sr2lakqnxA L n η * (Nat.log2 N + 1)) :
    100 * sr2lakqnxKK L n p * sr2lakqnxKK L n p * sr2lakqSz lay * sr2lakqSz lay ≤
      sr2lakqnxG L n p η N := by
  have hz := sr2lakqnx_z_le hsz
  unfold sr2lakqnxG
  rw [← ht, pow_two]
  have := Nat.mul_le_mul hz hz
  calc 100 * sr2lakqnxKK L n p * sr2lakqnxKK L n p * sr2lakqSz lay * sr2lakqSz lay
      = 100 * sr2lakqnxKK L n p * sr2lakqnxKK L n p * (sr2lakqSz lay * sr2lakqSz lay) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ this

end Facts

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
# W16(a) affine kind RAM, class tests: the contract meets (`ModSr2LayAffineKindRamQNXz`)

Prefix `sr2lakqnx`. `sr2lakqnx_meets_main`: the code `sr2lakqnxCode` meets the contract of
`Sr2lakqProc` with the time `sr2lakqnxTT` and the need `sr2lakqnxNeed`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option linter.unusedSectionVars false

theorem sr2lakqnx_mu_tot {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w) :
    sr2lattMuTot inst ≤ numR * numJ * 2 ^ w := by
  unfold sr2lattMuTot
  calc ∑ v : Fin numR, ∑ j : Fin numJ, (inst.L v j).card
      ≤ ∑ _v : Fin numR, ∑ _j : Fin numJ, 2 ^ w := by
        refine sum_le_sum fun v _ => sum_le_sum fun j _ => ?_
        have := Finset.card_le_univ (inst.L v j)
        simpa [ZMod.card] using this
    _ = numR * numJ * 2 ^ w := by simp [sum_const, card_univ, Fintype.card_fin]; ring

section Main

variable {S : Sr2NodeSpec} {L : Sr2LaySpec}

set_option maxHeartbeats 16000000 in
theorem sr2lakqnx_meets_main (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (n p : ℕ) {η : ℚ}
    (hη : 0 < η) {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N)))
    {P : Program} {base : ℕ}
    (hcode : ∀ j < (sr2lakqnxCode L n p base).length,
      P[base + j]? = (sr2lakqnxCode L n p base)[j]?)
    {lim : Limits} {dp : ℕ} {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) {pre : List ℕ} {μ : ℕ → ℤ} {FR LAY MT SC : ℕ}
    (hlen : pre.length ≤ sr2lagND (sr2lakLay L n η N es))
    (hlt : ∀ x ∈ pre, x < sr2lagRad (sr2lakLay L n η N es))
    (hdig : Sr2lcDigitsAt μ FR pre) (hfr : FR + pre.length ≤ SC)
    (hlay : Seg μ LAY (sr2lakqLay (sr2lakLay L n η N es)))
    (hlayl : LAY + (sr2lakqLay (sr2lakLay L n η N es)).length ≤ SC)
    (hmass : Seg μ MT (sr2lakqMass (sr2lakLay L n η N es) inst π))
    (hmassl : MT + (sr2lakqMass (sr2lakLay L n η N es) inst π).length ≤ SC)
    (hok : (sr2lakqnxNeed L n p η [N, numR, numI, numJ, 2 ^ w]).Ok lim SC dp) :
    Meets lim P base dp [(pre.length : ℤ), (FR : ℤ), (LAY : ℤ), (MT : ℤ), (SC : ℤ)] μ
      (sr2lakqnxTT L n p η N es)
      (fun res μ' => res = (sr2lakqValC L n p η N es numR numI numJ w nP inst π pre : ℤ) ∧
        ∀ a < SC, μ' a = μ a) := by
  have hsz := sr2lakqkd_sz hk hL n hη hdom
  have ht := sr2lakqnx_tN L n η N
  have hH := sr2lakqnx_H_inst L n p η N es
  have hty := sr2lakqnx_ty_inst L n η N es
  obtain ⟨hw, hc, hs, hd⟩ := hok
  simp only [sr2lakqnxNeed, List.getD_cons_zero, List.getD_cons_succ] at hw hc hd
  set lay := sr2lakLay L n η N es with hlayd
  set K := sr2lakqnxKK L n p with hKdef
  set K0 := sr2lakqnxK0 L n p with hK0def
  set a := sr2lakqdA L p with hadef
  set U := sr2laktrU L p with hUdef
  set dd := sr2lakqdDen L p with hdddef
  have hKeq : K = 3 * K0 + 2 := rfl
  have hK0 : K0 ≤ K := by omega
  have hex : sr2lakqnxEx L n p ≤ K0 := sr2lakqnx_k_extra
  have hex' := hex
  unfold sr2lakqnxEx at hex'
  have hddK : dd ≤ K := by omega
  have hpK : p ≤ K := by omega
  have hdd1 : 1 ≤ dd := sr2lakqb_den_pos L p
  have ha : ∀ g < L.nb, (a g).natAbs ≤ dd * ⌈|U g|⌉₊ := fun g _ => sr2lakqnt_a_le _ _
  have hE : sr2lakqEmax lay U ≤ K * lay.nB :=
    (sr2lakqnx_emax_le hty (a := a) (U := U) (extra := sr2lakqnxEx L n p)).trans
      (Nat.mul_le_mul_right _ hK0)
  have hSS := sr2lakqnt_ss_le lay hty ha
  have hct : ∀ x ∈ sr2lakqnCT L.nb (sr2lakTys L n) a, x ≤ K := fun x hx =>
    (sr2lakqnx_ct_le (U := U) (extra := sr2lakqnxEx L n p) hx).trans hK0
  have heg : ∀ x ∈ sr2lakqntEG L.nb (sr2lakTys L n) U, x ≤ K := fun x hx =>
    (sr2lakqnx_eg_le (a := a) (extra := sr2lakqnxEx L n p) hx).trans hK0
  have hnct : (sr2lakqnCT L.nb (sr2lakTys L n) a).length ≤ K :=
    (sr2lakqnx_ct_len (U := U) (extra := sr2lakqnxEx L n p)).trans hK0
  have hnb : L.nb ≤ K := by
    have : 20 * L.nb ≤ K0 := sr2lakqnx_k_nb
    omega
  have hKnat : 100 ≤ K0 := sr2lakqnx_k_100
  -- masses
  have hMtot := sr2lakqnx_mu_tot inst
  have hM : max 1 (sr2lattMuTot inst) ≤ numR * numJ * 2 ^ w + 1 := max_le (by omega) (by omega)
  have hmu : ∀ ls lt, sr2lattMu lay inst π ls lt ≤ numR * numJ * 2 ^ w + 1 := fun ls lt =>
    ((sr2laktrp_mu_le inst π ls lt).trans hMtot).trans (by omega)
  -- the word
  have hX10 := sr2lakqnx_X10_le L n p η N hsz ht
  have hQ := sr2lakqnx_Q_le L n p η N hsz ht
  have hBle : sr2lakqnxX K (sr2lakqSz lay) ^ 10 * (numR * numJ * 2 ^ w + 1 + 1) ≤
      sr2lakqnxF L n p η N * (numR * numJ * 2 ^ w + 2) :=
    Nat.mul_le_mul hX10 (by omega)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hZ2, -⟩ := sr2lakqnx_sz lay
  obtain ⟨-, -, -, -, -, -, -, -, -, h1000⟩ := sr2lakqnx_X_facts K (sr2lakqSz lay) hH.k100 hZ2
  have hFB : sr2lakqnxF L n p η N ≤ sr2lakqnxF L n p η N * (numR * numJ * 2 ^ w + 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hX1000 : 1000 ≤ sr2lakqnxX K (sr2lakqSz lay) ^ 10 :=
    h1000.trans (Nat.le_self_pow (by norm_num) _)
  set B := sr2lakqnxF L n p η N * (numR * numJ * 2 ^ w + 2) with hBdef
  set QQ := 100 * K * K * sr2lakqSz lay * sr2lakqSz lay with hQQ
  have hB100 : 1000 ≤ B := by
    have := Nat.le_mul_of_pos_right (sr2lakqnxX K (sr2lakqSz lay) ^ 10) (show 0 < numR * numJ * 2 ^ w + 1 + 1 by omega)
    omega
  have hspace : ((SC + QQ + B : ℕ) : ℤ) ≤ lim.word := by
    have h1 : ((SC + (B + sr2lakqnxG L n p η N) : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast hc) hs
    push_cast at h1 ⊢
    omega
  set lim' : Limits := { lim with space := SC + QQ } with hlim'
  have hQG : QQ ≤ sr2lakqnxG L n p η N := hQ
  have hspQ : SC + QQ ≤ lim.space := by
    have : SC + (B + sr2lakqnxG L n p η N) ≤ lim.space := hc
    omega
  have hstd : Std lim' := ⟨by
      show ((SC + QQ : ℕ) : ℤ) ≤ lim.word
      exact le_trans (by exact_mod_cast hspQ) hs,
    show (100 : ℤ) ≤ lim.word by
      have : (1000 : ℤ) ≤ B := by exact_mod_cast hB100
      have hB : (B : ℤ) ≤ lim.word := hw
      omega⟩
  have hBw : (B : ℤ) + lim'.space ≤ lim'.word := by
    show (B : ℤ) + ((SC + QQ : ℕ) : ℤ) ≤ lim.word
    push_cast at hspace ⊢; omega
  have hB1 : sr2lakqnxX K (sr2lakqSz lay) ^ 10 * (numR * numJ * 2 ^ w + 1 + 1) ≤ B := hBle
  have hWd := sr2lakqnx_wd (lim := lim') (W0 := B) (MB := numR * numJ * 2 ^ w + 1) hH hty ha hct
    heg hnct hnb hdd1 hddK (show p ≤ K from hpK) (show 2 + K0 ≤ K by omega)
    (show 3 * K0 ≤ K by omega) (show K0 + 1 ≤ K by omega) hE hB1 hBw
  have hW' : ∀ c < sr2lagNTb lay, Sr2lakqnCW lay a dd (sr2lakqEmax lay U) (max 1 (sr2lattMuTot inst))
      (sr2lattMu lay inst π) pre lim' p c B B := fun c hc' =>
    sr2lakqnx_cw hH pre hc' hdd1 hddK hE hSS hM hmu hpK hB1 hBw
  have hBT := fun (c : ℕ) (_ : c < sr2lagNTb lay) (β : ℕ) (hβ : β < lay.nB) =>
    sr2lakqnx_bct hH hddK hE hSS pre (c := c) hβ
  have hV : ∑ c ∈ range (sr2lagNTb lay), sr2lakqnCV lay a dd (sr2lakqEmax lay U) p
      (max 1 (sr2lattMuTot inst)) (sr2lattMu lay inst π) pre c ≤ B :=
    (sr2lakqnx_V hH pre hdd1 hddK hE hSS hM hmu).trans hB1
  have hVw : (B : ℤ) + lim'.space ≤ lim'.word := hBw
  have h17 : (17 : ℤ) + lim'.space ≤ lim'.word := by
    have : (1000 : ℤ) ≤ B := by exact_mod_cast hB100
    omega
  have hdlim : dp + 20 < lim'.depth := by show dp + 20 < lim.depth; omega
  have hsp := sr2lakqnx_hsp hH (LAY := LAY) (MT := MT) (FR := FR) (SC := SC) hty hddK hE hSS hnct hnb
    (show K0 ≤ K from hK0) (show K0 ≤ K from hK0) (show K0 + 1 ≤ K by omega)
  have hmt := sr2lakqnx_mass_mt lay inst π hmass
  have hmm := sr2lakqnx_mass_m lay inst π hmass
  have hml := sr2lakqnx_mass_len lay inst π
  -- programs
  have hlen28 : (sr2lakqnxCode L n p base).length = 35 := by
    simp [sr2lakqnxCode, sr2lakqn_libL_length]
  have hcd : ∀ j (hj : j < 35), P[base + j]? = (sr2lakqnxCode L n p base)[j]? := fun j hj =>
    hcode j (by omega)
  have hp := hcd 0 (by norm_num)
  have hpb := hcd 24 (by norm_num)
  have hpa := hcd 25 (by norm_num)
  have hpc := hcd 26 (by norm_num)
  have hTl := hcd 27 (by norm_num)
  have hRs := hcd 28 (by norm_num)
  have hPp := hcd 29 (by norm_num)
  have hPa := hcd 30 (by norm_num)
  have hPr := hcd 31 (by norm_num)
  have hCt := hcd 32 (by norm_num)
  have hEg := hcd 33 (by norm_num)
  have hWb := hcd 34 (by norm_num)
  simp [sr2lakqnxCode, sr2lakqn_libL_length] at hp hpb hpa hpc hTl hRs hPp hPa hPr hCt hEg hWb
  have hLib : Sr2lakqnLib P base := by
    refine sr2lakqn_lib_of fun j hj => ?_
    have := hcd (j + 1) (by omega)
    rw [show base + (j + 1) = base + 1 + j by ring] at this
    rw [this]
    unfold sr2lakqnxCode
    rw [List.getElem?_cons_succ, List.getElem?_append_left (by rw [sr2lakqn_libL_length]; exact hj)]
  have ty0 : ∀ β < lay.nB, Sr2lakqnxTy (lay.ty β) (a (lay.blkTy β)) K0 := fun β hβ => by
    have e : lay.ty β = sr2lakTys L n (lay.blkTy β) := rfl
    rw [e]
    exact sr2lakqnx_k_ty (tys := sr2lakTys L n) (a := a) (U := U) (extra := sr2lakqnxEx L n p)
      (hty.g β hβ)
  have hWap : ∀ β < lay.nB, (lay.ty β).ap + (lay.ty β).tp ≤ K0 := fun β hβ => by
    have h := (ty0 β hβ).ak
    have := Nat.lt_two_pow_self (n := (lay.ty β).ap + (lay.ty β).tp)
    have h2 : 2 ^ ((lay.ty β).ap + (lay.ty β).tp) ≤
        2 ^ ((lay.ty β).ap + (lay.ty β).tp) * (1 + (lay.ty β).nO) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hNC : ∀ β < lay.nB, sr2lakqnNC (lay.ty β) ≤ K0 := fun β hβ => (ty0 β hβ).nc
  have hSP : ∀ β < lay.nB, sr2lakqnSpan (lay.ty β) ≤ K0 := fun β hβ => (ty0 β hβ).sp
  have hsc2 : MT + lay.labS * lay.labT + 1 ≤ SC := by
    have := hmassl; rw [hml] at this; omega
  have hmeets := sr2lakqnt_meets (lim := lim') (P := P) (b := base) (d := dp) (nb := L.nb)
    (tys := sr2lakTys L n) (a := a) (U := U) (dd := dd) (p := p) (Wap := K0) (NCm := K0)
    (SPm := K0) hp hLib hpa hpb hpc hTl hRs hPp hPa hPr hCt hEg hWb hstd (μ := μ) (LAY := LAY)
    (MT := MT) (FR := FR) (SC := SC) lay (M := max 1 (sr2lattMuTot inst)) (sr2lattMu lay inst π)
    pre (WE := B) (WC := B) (BT := 60000 * (sr2lakqnxM K (sr2lakqSz lay) + 1) ^ 3) (V := B)
    (W0 := B) hty hlt hdd1 ha hWap hNC hSP hlay hmt hmm hdig hlayl hsc2 hfr hsp hWd hW' hBT hV
    hVw h17 hdlim
  have hval := sr2lakqnx_val_eq L n p η N es inst π pre (w := w) (nP := nP) hlen hlt
  have h2 : Meets lim' P base dp [(pre.length : ℤ), (FR : ℤ), (LAY : ℤ), (MT : ℤ), (SC : ℤ)] μ
      (sr2lakqnxTT L n p η N es)
      (fun res μ' => res = (sr2lakqValC L n p η N es numR numI numJ w nP inst π pre : ℤ) ∧
        ∀ a < SC, μ' a = μ a) :=
    hmeets.mono le_rfl (fun r μ' h => ⟨by rw [h.1, hval], h.2⟩)
  exact sr2lakqnx_meets_mono h2 rfl rfl (by show SC + QQ ≤ lim.space; omega)

end Main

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
# W16(a) affine kind RAM, class tests: the RAM contract (`ModSr2LayAffineKindRamQNXd`)

Prefix `sr2lakqnx`. **`sr2lakqc_proc_done : type_of% @sr2lakqc_proc`**.

* Code `sr2lakqnxCode`, time `sr2lakqnxTT ≤ 100000 (4 K K)^4 (NTb+1) Z^4`, need `sr2lakqnxNeed`
  (polynomial: `F(N) (numR numJ 2^w + 2)` with `F = 2^(O(log N))`), meets `sr2lakqnx_meets_main`.
* Everything is generic in `Sr2lakqnxH` (ModSr2LayAffineKindRamQNXc) and `K = 3 K0 + 2`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option linter.unusedSectionVars false

theorem sr2lakqnx_hT (L : Sr2LaySpec) (n p : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) :
    sr2lakqnxTT L n p η N es ≤
      100000 * (4 * sr2lakqnxKK L n p * sr2lakqnxKK L n p) ^ 4 *
        (sr2lagNTb (sr2lakLay L n η N es) + 1) * sr2lakqSz (sr2lakLay L n η N es) ^ 4 := by
  set lay := sr2lakLay L n η N es with hlayd
  have hH := sr2lakqnx_H_inst L n p η N es
  have hty := sr2lakqnx_ty_inst L n η N es
  set K := sr2lakqnxKK L n p with hKdef
  set K0 := sr2lakqnxK0 L n p with hK0def
  set a := sr2lakqdA L p with hadef
  set U := sr2laktrU L p with hUdef
  set dd := sr2lakqdDen L p with hdddef
  have hKeq : K = 3 * K0 + 2 := rfl
  have hK0 : K0 ≤ K := by omega
  have hex : sr2lakqnxEx L n p ≤ K0 := sr2lakqnx_k_extra
  have hex' := hex
  unfold sr2lakqnxEx at hex'
  have hddK : dd ≤ K := by omega
  have ha : ∀ g < L.nb, (a g).natAbs ≤ dd * ⌈|U g|⌉₊ := fun g _ => sr2lakqnt_a_le _ _
  have hE : sr2lakqEmax lay U ≤ K * lay.nB :=
    (sr2lakqnx_emax_le hty (a := a) (U := U) (extra := sr2lakqnxEx L n p)).trans
      (Nat.mul_le_mul_right _ hK0)
  have hSS := sr2lakqnt_ss_le lay hty ha
  have hnct : (sr2lakqnCT L.nb (sr2lakTys L n) a).length ≤ K :=
    (sr2lakqnx_ct_len (U := U) (extra := sr2lakqnxEx L n p)).trans hK0
  have hnb : L.nb ≤ K := by
    have : 20 * L.nb ≤ K0 := sr2lakqnx_k_nb
    omega
  have h1 := sr2lakqnx_tt hH hty hddK hE hSS hnct hnb (Wap := K0) hK0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hZ2, -⟩ := sr2lakqnx_sz lay
  have hK100 := hH.k100
  have hm : sr2lakqnxM K (sr2lakqSz lay) + 1 ≤ 4 * K * K * sr2lakqSz lay := by
    unfold sr2lakqnxM
    have : 1 ≤ K * K * sr2lakqSz lay := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have e : 4 * K * K * sr2lakqSz lay = 4 * (K * K * sr2lakqSz lay) := by ring
    have e2 : 3 * K * K * sr2lakqSz lay = 3 * (K * K * sr2lakqSz lay) := by ring
    omega
  calc sr2lakqnxTT L n p η N es ≤ 100000 * (sr2lagNTb lay + 1) *
        (sr2lakqnxM K (sr2lakqSz lay) + 1) ^ 4 := h1
    _ ≤ 100000 * (sr2lagNTb lay + 1) * (4 * K * K * sr2lakqSz lay) ^ 4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 4)
    _ = _ := by ring

/-- **Class test procedures** (`p = 0, 1`). -/
theorem sr2lakqc_proc_done : stub_pi% @sr2lakqc_proc.stmt := by
  intro S L hk hL hset m har hlam hbd p hp
  refine ⟨0, fun n _ _ => ⟨{
    code := fun _ base => sr2lakqnxCode L n p base
    T := fun η N es => sr2lakqnxTT L n p η N es
    need := fun η => sr2lakqnxNeed L n p η
    hneed := fun η _ => sr2lakqnx_need_poly L n p η
    C := 100000 * (4 * sr2lakqnxKK L n p * sr2lakqnxKK L n p) ^ 4
    K := 4
    hT := fun η N es _ _ => sr2lakqnx_hT L n p η N es
    meets := fun η P base hcode lim dp N es numR numI numJ w nP inst π pre μ FR LAY MT SC hη hdom
        hlen hlt hdig hfr hlay hlayl hmass hmassl hok =>
      sr2lakqnx_meets_main hk hL n p hη hdom hcode inst π hlen hlt hdig hfr hlay hlayl hmass hmassl
        hok }⟩⟩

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
# Class tests, layout-generic (`ModSr2LayAffineKindRamQYMain`)

Prefix `sr2lakqy`.
Everything recipe-specific of `ModSr2LayAffineKindRamQNXz` (`L n η N es`) is replaced by hypotheses:
`hty : Sr2lakqnTy lay nb tys`, `hH : Sr2lakqnxH lay a K`, `dd + p ≤ extra`, and the word/space
numbers `F`, `G` with `X^10 ≤ F`, `100 K K Z Z ≤ G`. The code does not mention `n`: it depends only on
`nb tys a U dd p K0`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option linter.unusedSectionVars false

section Defs

variable (nb : ℕ) (tys : ℕ → Sr2lakTy) (a : ℕ → ℤ) (U : ℕ → ℚ) (dd p K0 : ℕ)

/-- The class-test code (layout-independent). -/
noncomputable def sr2lakqyCode (base : ℕ) : List Stmt :=
  sr2lakqntBody base nb tys a dd p K0 K0 K0 ::
    (sr2lakqnLibL base ++ [sr2lakqnPcBBody base, sr2lakqnPcABody base, sr2lakqnPcCBody base,
      sr2lakqnTlBody base, sr2lakqntRsBody (base + 21), sr2lakqntPpBody (base + 21),
      sr2lakqntPaBody (base + 21), sr2lakqntProdBody,
      sr2lkrcBody (sr2lakqnCT nb tys a), sr2lkrcBody (sr2lakqntEG nb tys U), sr2lakqntWBody base])

/-- The time at a layout. -/
noncomputable def sr2lakqyTT (lay : Sr2lakLay) : ℕ :=
  sr2lakqntT (sr2lakqnCT nb tys a).length nb (sr2lakqnRsC lay).length
    (lay.RL + lay.SP + lay.AP) (lay.RT + lay.TP) lay.dIn
    (2 * sr2lakqEmax lay U + 2 + K0) (sr2lakqnXM1 lay a)
    (sr2lakqdD0 lay (sr2lakqnAB lay a) dd (sr2lakqEmax lay U)) dd (sr2lagNTb lay)
    (sr2lakqnPcT lay a (60000 * (sr2lakqnxM (3 * K0 + 2) (sr2lakqSz lay) + 1) ^ 3)) lay.nB

end Defs

/-- The value computed: the sum of the code values. -/
noncomputable def sr2lakqyVal (lay : Sr2lakLay) (a : ℕ → ℤ) (dd : ℕ) (U : ℕ → ℚ) (p : ℕ)
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (pre : List ℕ) : ℕ :=
  ∑ c ∈ range (sr2lagNTb lay), sr2lakqnCV lay a dd (sr2lakqEmax lay U) p
    (max 1 (sr2lattMuTot inst)) (sr2lattMu lay inst π) pre c

section Main

variable {lay : Sr2lakLay} {nb : ℕ} {tys : ℕ → Sr2lakTy} {a : ℕ → ℤ} {U : ℕ → ℚ} {dd p extra : ℕ}

set_option maxHeartbeats 16000000 in
theorem sr2lakqy_meets (hty : Sr2lakqnTy lay nb tys)
    (hH : Sr2lakqnxH lay a (3 * sr2lakqnxK nb tys a U extra + 2)) (hdd1 : 1 ≤ dd)
    (hex1 : dd + p ≤ extra) (ha0 : ∀ g < nb, (a g).natAbs ≤ dd * ⌈|U g|⌉₊) {F G : ℕ}
    (hX10 : sr2lakqnxX (3 * sr2lakqnxK nb tys a U extra + 2) (sr2lakqSz lay) ^ 10 ≤ F)
    (hQ : 100 * (3 * sr2lakqnxK nb tys a U extra + 2) * (3 * sr2lakqnxK nb tys a U extra + 2) *
      sr2lakqSz lay * sr2lakqSz lay ≤ G)
    {P : Program} {base : ℕ}
    (hcode : ∀ j < (sr2lakqyCode nb tys a U dd p (sr2lakqnxK nb tys a U extra) base).length,
      P[base + j]? = (sr2lakqyCode nb tys a U dd p (sr2lakqnxK nb tys a U extra) base)[j]?)
    {lim : Limits} {dp : ℕ} {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) {pre : List ℕ} {μ : ℕ → ℤ} {FR LAY MT SC : ℕ}
    (hlt : ∀ x ∈ pre, x < sr2lagRad lay)
    (hdig : Sr2lcDigitsAt μ FR pre) (hfr : FR + pre.length ≤ SC)
    (hlay : Seg μ LAY (sr2lakqLay lay)) (hlayl : LAY + (sr2lakqLay lay).length ≤ SC)
    (hmass : Seg μ MT (sr2lakqMass lay inst π))
    (hmassl : MT + (sr2lakqMass lay inst π).length ≤ SC)
    (hok : (⟨F * (numR * numJ * 2 ^ w + 2), F * (numR * numJ * 2 ^ w + 2) + G, 21⟩ : Need).Ok
      lim SC dp) :
    Meets lim P base dp [(pre.length : ℤ), (FR : ℤ), (LAY : ℤ), (MT : ℤ), (SC : ℤ)] μ
      (sr2lakqyTT nb tys a U dd (sr2lakqnxK nb tys a U extra) lay)
      (fun res μ' => res = (sr2lakqyVal lay a dd U p inst π pre : ℤ) ∧
        ∀ a < SC, μ' a = μ a) := by
  obtain ⟨hw, hc, hs, hd⟩ := hok
  dsimp only at hw hc hd
  set K0 := sr2lakqnxK nb tys a U extra with hK0def
  set K := (3 * K0 + 2) with hKdef
  have hKeq : K = 3 * K0 + 2 := rfl
  have hK0 : K0 ≤ K := by omega
  have hex : extra ≤ K0 := sr2lakqnx_k_extra

  have hddK : dd ≤ K := by omega
  have hpK : p ≤ K := by omega
  have ha : ∀ g < nb, (a g).natAbs ≤ dd * ⌈|U g|⌉₊ := ha0
  have hE : sr2lakqEmax lay U ≤ K * lay.nB :=
    (sr2lakqnx_emax_le hty (a := a) (U := U) (extra := extra)).trans
      (Nat.mul_le_mul_right _ hK0)
  have hSS := sr2lakqnt_ss_le lay hty ha
  have hct : ∀ x ∈ sr2lakqnCT nb (tys) a, x ≤ K := fun x hx =>
    (sr2lakqnx_ct_le (U := U) (extra := extra) hx).trans hK0
  have heg : ∀ x ∈ sr2lakqntEG nb (tys) U, x ≤ K := fun x hx =>
    (sr2lakqnx_eg_le (a := a) (extra := extra) hx).trans hK0
  have hnct : (sr2lakqnCT nb (tys) a).length ≤ K :=
    (sr2lakqnx_ct_len (U := U) (extra := extra)).trans hK0
  have hnb : nb ≤ K := by
    have : 20 * nb ≤ K0 := sr2lakqnx_k_nb
    omega
  have hKnat : 100 ≤ K0 := sr2lakqnx_k_100
  -- masses
  have hMtot := sr2lakqnx_mu_tot inst
  have hM : max 1 (sr2lattMuTot inst) ≤ numR * numJ * 2 ^ w + 1 := max_le (by omega) (by omega)
  have hmu : ∀ ls lt, sr2lattMu lay inst π ls lt ≤ numR * numJ * 2 ^ w + 1 := fun ls lt =>
    ((sr2laktrp_mu_le inst π ls lt).trans hMtot).trans (by omega)
  -- the word
  have hBle : sr2lakqnxX K (sr2lakqSz lay) ^ 10 * (numR * numJ * 2 ^ w + 1 + 1) ≤
      F * (numR * numJ * 2 ^ w + 2) :=
    Nat.mul_le_mul hX10 (by omega)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hZ2, -⟩ := sr2lakqnx_sz lay
  obtain ⟨-, -, -, -, -, -, -, -, -, h1000⟩ := sr2lakqnx_X_facts K (sr2lakqSz lay) hH.k100 hZ2
  have hFB : F ≤ F * (numR * numJ * 2 ^ w + 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hX1000 : 1000 ≤ sr2lakqnxX K (sr2lakqSz lay) ^ 10 :=
    h1000.trans (Nat.le_self_pow (by norm_num) _)
  set B := F * (numR * numJ * 2 ^ w + 2) with hBdef
  set QQ := 100 * K * K * sr2lakqSz lay * sr2lakqSz lay with hQQ
  have hB100 : 1000 ≤ B := by
    have := Nat.le_mul_of_pos_right (sr2lakqnxX K (sr2lakqSz lay) ^ 10) (show 0 < numR * numJ * 2 ^ w + 1 + 1 by omega)
    omega
  have hspace : ((SC + QQ + B : ℕ) : ℤ) ≤ lim.word := by
    have h1 : ((SC + (B + G) : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast hc) hs
    push_cast at h1 ⊢
    omega
  set lim' : Limits := { lim with space := SC + QQ } with hlim'
  have hQG : QQ ≤ G := hQ
  have hspQ : SC + QQ ≤ lim.space := by
    have : SC + (B + G) ≤ lim.space := hc
    omega
  have hstd : Std lim' := ⟨by
      show ((SC + QQ : ℕ) : ℤ) ≤ lim.word
      exact le_trans (by exact_mod_cast hspQ) hs,
    show (100 : ℤ) ≤ lim.word by
      have : (1000 : ℤ) ≤ B := by exact_mod_cast hB100
      have hB : (B : ℤ) ≤ lim.word := hw
      omega⟩
  have hBw : (B : ℤ) + lim'.space ≤ lim'.word := by
    show (B : ℤ) + ((SC + QQ : ℕ) : ℤ) ≤ lim.word
    push_cast at hspace ⊢; omega
  have hB1 : sr2lakqnxX K (sr2lakqSz lay) ^ 10 * (numR * numJ * 2 ^ w + 1 + 1) ≤ B := hBle
  have hWd := sr2lakqnx_wd (lim := lim') (W0 := B) (MB := numR * numJ * 2 ^ w + 1) hH hty ha hct
    heg hnct hnb hdd1 hddK (show p ≤ K from hpK) (show 2 + K0 ≤ K by omega)
    (show 3 * K0 ≤ K by omega) (show K0 + 1 ≤ K by omega) hE hB1 hBw
  have hW' : ∀ c < sr2lagNTb lay, Sr2lakqnCW lay a dd (sr2lakqEmax lay U) (max 1 (sr2lattMuTot inst))
      (sr2lattMu lay inst π) pre lim' p c B B := fun c hc' =>
    sr2lakqnx_cw hH pre hc' hdd1 hddK hE hSS hM hmu hpK hB1 hBw
  have hBT := fun (c : ℕ) (_ : c < sr2lagNTb lay) (β : ℕ) (hβ : β < lay.nB) =>
    sr2lakqnx_bct hH hddK hE hSS pre (c := c) hβ
  have hV : ∑ c ∈ range (sr2lagNTb lay), sr2lakqnCV lay a dd (sr2lakqEmax lay U) p
      (max 1 (sr2lattMuTot inst)) (sr2lattMu lay inst π) pre c ≤ B :=
    (sr2lakqnx_V hH pre hdd1 hddK hE hSS hM hmu).trans hB1
  have hVw : (B : ℤ) + lim'.space ≤ lim'.word := hBw
  have h17 : (17 : ℤ) + lim'.space ≤ lim'.word := by
    have : (1000 : ℤ) ≤ B := by exact_mod_cast hB100
    omega
  have hdlim : dp + 20 < lim'.depth := by show dp + 20 < lim.depth; omega
  have hsp := sr2lakqnx_hsp hH (LAY := LAY) (MT := MT) (FR := FR) (SC := SC) hty hddK hE hSS hnct hnb
    (show K0 ≤ K from hK0) (show K0 ≤ K from hK0) (show K0 + 1 ≤ K by omega)
  have hmt := sr2lakqnx_mass_mt lay inst π hmass
  have hmm := sr2lakqnx_mass_m lay inst π hmass
  have hml := sr2lakqnx_mass_len lay inst π
  -- programs
  have hlen28 : (sr2lakqyCode nb tys a U dd p K0 base).length = 35 := by
    simp [sr2lakqyCode, sr2lakqn_libL_length]
  have hcd : ∀ j (hj : j < 35), P[base + j]? = (sr2lakqyCode nb tys a U dd p K0 base)[j]? := fun j hj =>
    hcode j (by omega)
  have hp := hcd 0 (by norm_num)
  have hpb := hcd 24 (by norm_num)
  have hpa := hcd 25 (by norm_num)
  have hpc := hcd 26 (by norm_num)
  have hTl := hcd 27 (by norm_num)
  have hRs := hcd 28 (by norm_num)
  have hPp := hcd 29 (by norm_num)
  have hPa := hcd 30 (by norm_num)
  have hPr := hcd 31 (by norm_num)
  have hCt := hcd 32 (by norm_num)
  have hEg := hcd 33 (by norm_num)
  have hWb := hcd 34 (by norm_num)
  simp [sr2lakqyCode, sr2lakqn_libL_length] at hp hpb hpa hpc hTl hRs hPp hPa hPr hCt hEg hWb
  have hLib : Sr2lakqnLib P base := by
    refine sr2lakqn_lib_of fun j hj => ?_
    have := hcd (j + 1) (by omega)
    rw [show base + (j + 1) = base + 1 + j by ring] at this
    rw [this]
    unfold sr2lakqyCode
    rw [List.getElem?_cons_succ, List.getElem?_append_left (by rw [sr2lakqn_libL_length]; exact hj)]
  have ty0 : ∀ β < lay.nB, Sr2lakqnxTy (lay.ty β) (a (lay.blkTy β)) K0 := fun β hβ => by
    have e : lay.ty β = tys (lay.blkTy β) := by simp [Sr2lakLay.ty, hty.tys]
    rw [e]
    exact sr2lakqnx_k_ty (tys := tys) (a := a) (U := U) (extra := extra)
      (hty.g β hβ)
  have hWap : ∀ β < lay.nB, (lay.ty β).ap + (lay.ty β).tp ≤ K0 := fun β hβ => by
    have h := (ty0 β hβ).ak
    have := Nat.lt_two_pow_self (n := (lay.ty β).ap + (lay.ty β).tp)
    have h2 : 2 ^ ((lay.ty β).ap + (lay.ty β).tp) ≤
        2 ^ ((lay.ty β).ap + (lay.ty β).tp) * (1 + (lay.ty β).nO) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hNC : ∀ β < lay.nB, sr2lakqnNC (lay.ty β) ≤ K0 := fun β hβ => (ty0 β hβ).nc
  have hSP : ∀ β < lay.nB, sr2lakqnSpan (lay.ty β) ≤ K0 := fun β hβ => (ty0 β hβ).sp
  have hsc2 : MT + lay.labS * lay.labT + 1 ≤ SC := by
    have := hmassl; rw [hml] at this; omega
  have hmeets := sr2lakqnt_meets (lim := lim') (P := P) (b := base) (d := dp) (nb := nb)
    (tys := tys) (a := a) (U := U) (dd := dd) (p := p) (Wap := K0) (NCm := K0)
    (SPm := K0) hp hLib hpa hpb hpc hTl hRs hPp hPa hPr hCt hEg hWb hstd (μ := μ) (LAY := LAY)
    (MT := MT) (FR := FR) (SC := SC) lay (M := max 1 (sr2lattMuTot inst)) (sr2lattMu lay inst π)
    pre (WE := B) (WC := B) (BT := 60000 * (sr2lakqnxM K (sr2lakqSz lay) + 1) ^ 3) (V := B)
    (W0 := B) hty hlt hdd1 ha hWap hNC hSP hlay hmt hmm hdig hlayl hsc2 hfr hsp hWd hW' hBT hV
    hVw h17 hdlim
  have h2 : Meets lim' P base dp [(pre.length : ℤ), (FR : ℤ), (LAY : ℤ), (MT : ℤ), (SC : ℤ)] μ
      (sr2lakqyTT nb tys a U dd K0 lay)
      (fun res μ' => res = (sr2lakqyVal lay a dd U p inst π pre : ℤ) ∧
        ∀ a < SC, μ' a = μ a) :=
    hmeets.mono le_rfl (fun r μ' h => ⟨h.1, h.2⟩)
  exact sr2lakqnx_meets_mono h2 rfl rfl (by show SC + QQ ≤ lim.space; omega)


end Main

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
# Class tests, layout-generic: the time bound (`ModSr2LayAffineKindRamQYTime`)

Prefix `sr2lakqy`. `sr2lakqy_hT`: `sr2lakqyTT ≤ 100000 (4 K K)^4 (NTb+1) Z^4`, `K = 3 K0 + 2`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option linter.unusedSectionVars false

variable {lay : Sr2lakLay} {nb : ℕ} {tys : ℕ → Sr2lakTy} {a : ℕ → ℤ} {U : ℕ → ℚ} {dd p extra : ℕ}

theorem sr2lakqy_hT (hty : Sr2lakqnTy lay nb tys)
    (hH : Sr2lakqnxH lay a (3 * sr2lakqnxK nb tys a U extra + 2))
    (hex1 : dd + p ≤ extra) (ha : ∀ g < nb, (a g).natAbs ≤ dd * ⌈|U g|⌉₊) :
    sr2lakqyTT nb tys a U dd (sr2lakqnxK nb tys a U extra) lay ≤
      100000 * (4 * (3 * sr2lakqnxK nb tys a U extra + 2) *
        (3 * sr2lakqnxK nb tys a U extra + 2)) ^ 4 * (sr2lagNTb lay + 1) *
        sr2lakqSz lay ^ 4 := by
  set K0 := sr2lakqnxK nb tys a U extra with hK0def
  set K := 3 * K0 + 2 with hKdef
  have hKeq : K = 3 * K0 + 2 := rfl
  have hK0 : K0 ≤ K := by omega
  have hex : extra ≤ K0 := sr2lakqnx_k_extra
  have hddK : dd ≤ K := by omega
  have hE : sr2lakqEmax lay U ≤ K * lay.nB :=
    (sr2lakqnx_emax_le hty (a := a) (U := U) (extra := extra)).trans
      (Nat.mul_le_mul_right _ hK0)
  have hSS := sr2lakqnt_ss_le lay hty ha
  have hnct : (sr2lakqnCT nb tys a).length ≤ K :=
    (sr2lakqnx_ct_len (U := U) (extra := extra)).trans hK0
  have hnb : nb ≤ K := by
    have : 20 * nb ≤ K0 := sr2lakqnx_k_nb
    omega
  have h1 := sr2lakqnx_tt hH hty hddK hE hSS hnct hnb (Wap := K0) hK0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hZ2, -⟩ := sr2lakqnx_sz lay
  have hK100 := hH.k100
  have hm : sr2lakqnxM K (sr2lakqSz lay) + 1 ≤ 4 * K * K * sr2lakqSz lay := by
    unfold sr2lakqnxM
    have : 1 ≤ K * K * sr2lakqSz lay := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have e : 4 * K * K * sr2lakqSz lay = 4 * (K * K * sr2lakqSz lay) := by ring
    have e2 : 3 * K * K * sr2lakqSz lay = 3 * (K * K * sr2lakqSz lay) := by ring
    omega
  calc sr2lakqyTT nb tys a U dd K0 lay ≤ 100000 * (sr2lagNTb lay + 1) *
        (sr2lakqnxM K (sr2lakqSz lay) + 1) ^ 4 := h1
    _ ≤ 100000 * (sr2lagNTb lay + 1) * (4 * K * K * sr2lakqSz lay) ^ 4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 4)
    _ = _ := by ring

end APSPResearch.Modular.SharedRows

end
end

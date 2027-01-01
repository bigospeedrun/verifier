module

public import Submission.M191
public import Submission.M198
public import Submission.M199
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
# Projected wFrame fit, part L: the cell bound of the frame writer (`ModSr2LayVisKindProjRamFrFitL`)

Prefix `sr2lvkpaff`. `sr2lvkpaff_cells2`: `XE + XEW ≤ polyBound S2 K2 ps` (every atom of the extra space
and words is at most `Z = 2^(Cd2+6aa+4) U^(6aa+4)`; the sum is at most `600 Z^4`). The full cell bound
`sr2lvkpaff_cells` (with `sr2lvkpef_cells`) is in FitJ.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2lvkpaff_Y_abs {KB X M PBx tnb nb nP nKM PA R J Zc NF NO FO FOg Z : ℕ} (hZ : 1 ≤ Z)
    (h1 : 2 ^ KB ≤ Z) (h2 : KB ≤ Z) (h3 : X ≤ 3 * (Z * Z)) (h4 : M ≤ Z) (h5 : PBx ≤ Z)
    (h6 : tnb ≤ Z * Z)
    (h7 : nb ≤ Z) (h8 : nP ≤ Z) (h9 : 2 ^ M ≤ Z) (h10 : nKM ≤ Z) (h11 : PA ≤ Z) (h12 : R ≤ Z)
    (h13 : J ≤ Z) (h14 : Zc ≤ Z * Z) (h15 : NF ≤ Z) (h16 : NO ≤ Z) (h17 : FO ≤ Z)
    (h18 : 2 ^ FOg ≤ Z) :
    2 ^ KB + 4 * KB + 5 * X + 2 * M + PBx + tnb + nb + 4 * nP + 2 ^ M + nKM + PA + R * nP +
      R * J + R + 2 * Zc + NF + NO + FO + Zc * X + 16 * (2 * J + nP + 2) + J +
      (J + 1) * (2 ^ FOg * (nP + 1)) + 16 ≤ 300 * Z ^ 4 := by
  have q2 : Z ≤ Z * Z := Nat.le_mul_of_pos_left Z hZ
  have q3 : Z * Z ≤ Z * (Z * Z) := Nat.le_mul_of_pos_left _ hZ
  have q4 : Z * (Z * Z) ≤ Z * (Z * (Z * Z)) := Nat.le_mul_of_pos_left _ hZ
  have e4 : Z ^ 4 = Z * (Z * (Z * Z)) := by ring
  have m1 : Zc * X ≤ 3 * (Z * (Z * (Z * Z))) := by
    have := Nat.mul_le_mul h14 h3
    rw [show Z * Z * (3 * (Z * Z)) = 3 * (Z * (Z * (Z * Z))) by ring] at this; exact this
  have m2 : R * nP ≤ Z * Z := Nat.mul_le_mul h12 h8
  have m3 : R * J ≤ Z * Z := Nat.mul_le_mul h12 h13
  have m4 : (J + 1) * (2 ^ FOg * (nP + 1)) ≤ 4 * (Z * (Z * Z)) := by
    have := Nat.mul_le_mul (show J + 1 ≤ 2 * Z by omega)
      (Nat.mul_le_mul h18 (show nP + 1 ≤ 2 * Z by omega))
    rw [show 2 * Z * (Z * (2 * Z)) = 4 * (Z * (Z * Z)) by ring] at this; omega
  rw [e4]
  omega

theorem sr2lvkpaff_wb_le (I : Sr2lvkpfrhdIn) (key R nb : ℕ) (ET0 ET1 ET2 LT : List ℕ) (AD Z : ℕ)
    (hZ : 1 ≤ Z)
    (hc : R ^ nb + R + nb + 39 + 16 * nb + 2 + sr2lvkpfrhLM ET0 + sr2lvkpfrhLM ET1 +
      sr2lvkpfrhLM ET2 + sr2lvkpfrhLM LT + AD + 16 ≤ Z)
    (h1 : I.numR ≤ Z) (h2 : I.numJ ≤ Z) (h3 : I.nP ≤ Z) (h4 : I.nK ≤ Z) (h5 : I.NF ≤ Z)
    (h6 : I.FF ≤ Z) (h7 : I.NOd ≤ Z) (h8 : I.FOd ≤ Z) (h9 : I.NO ≤ Z) (h10 : I.FO ≤ Z)
    (h11 : I.nKr ≤ Z) (h12 : I.t ≤ Z) (h13 : I.ie ≤ Z) (h14 : I.hdOut ≤ Z * (Z * Z))
    (hv2 : 2 ^ (I.t * ET0.getD key 0) ≤ Z) (hv3 : 2 ^ (I.NOd + I.t * ET2.getD key 0) ≤ Z)
    (hv4 : 2 ^ (I.FOd + I.nKr + I.t * ET1.getD key 0) ≤ Z) (hSL : I.numJ / I.nP + 1 ≤ Z) :
    I.wb key R nb ET0 ET1 ET2 LT AD ≤ 100 * Z ^ 4 := by
  have q2 : Z ≤ Z * Z := Nat.le_mul_of_pos_left Z hZ
  have q3 : Z * Z ≤ Z * (Z * Z) := Nat.le_mul_of_pos_left _ hZ
  have q4 : Z * (Z * Z) ≤ Z * (Z * (Z * Z)) := Nat.le_mul_of_pos_left _ hZ
  have e4 : Z ^ 4 = Z * (Z * (Z * Z)) := by ring
  have m1 : I.hdOut * 2 ^ (I.t * ET0.getD key 0) ≤ Z * (Z * (Z * Z)) := by
    have := Nat.mul_le_mul h14 hv2
    rw [show Z * (Z * Z) * Z = Z * (Z * (Z * Z)) by ring] at this; exact this
  have m2 : (I.numJ / I.nP + 1) * 2 ^ (I.FOd + I.nKr + I.t * ET1.getD key 0) ≤ Z * Z :=
    Nat.mul_le_mul hSL hv4
  have m3 : I.numR * I.nP ≤ Z * Z := Nat.mul_le_mul h1 h3
  unfold Sr2lvkpfrhdIn.wb
  simp only [Sr2lvkpfrhdIn.vals, List.getD_cons_succ, List.getD_cons_zero]
  rw [e4]
  omega

theorem sr2lvkpaff_XE_abs {nb LP R J P T Wb SL Dd dh cD Z : ℕ} (hZ : 1 ≤ Z) (h1 : nb ≤ Z)
    (h2 : LP ≤ Z) (h3 : R ≤ Z) (h4 : J ≤ Z) (h5 : P ≤ Z) (h6 : T ≤ Z) (h7 : Wb ≤ Z) (h8 : SL ≤ Z)
    (h9 : Dd ≤ Z) (h10 : dh ≤ Z) (h11 : cD ≤ Z) :
    (9 + 3 * nb + LP + 8) + 2 * (R * P * (T * nb)) + R * J * (T * nb) + 5 * (R * P) + 2 * (R * J) +
      13 + 3 * (R * P) + R * J +
      ((3 * Wb + 34 + 3 * (R * P) + SL * P + R * J + 2 * Wb + 4) + Dd + (5 + dh) + cD) + T * nb
      ≤ 200 * Z ^ 4 := by
  have q2 : Z ≤ Z * Z := Nat.le_mul_of_pos_left Z hZ
  have q3 : Z * Z ≤ Z * (Z * Z) := Nat.le_mul_of_pos_left _ hZ
  have q4 : Z * (Z * Z) ≤ Z * (Z * (Z * Z)) := Nat.le_mul_of_pos_left _ hZ
  have e4 : Z ^ 4 = Z * (Z * (Z * Z)) := by ring
  have m1 : R * P * (T * nb) ≤ Z * (Z * (Z * Z)) := by
    have := Nat.mul_le_mul (Nat.mul_le_mul h3 h5) (Nat.mul_le_mul h6 h1)
    rw [show Z * Z * (Z * Z) = Z * (Z * (Z * Z)) by ring] at this; exact this
  have m2 : R * J * (T * nb) ≤ Z * (Z * (Z * Z)) := by
    have := Nat.mul_le_mul (Nat.mul_le_mul h3 h4) (Nat.mul_le_mul h6 h1)
    rw [show Z * Z * (Z * Z) = Z * (Z * (Z * Z)) by ring] at this; exact this
  have m3 : R * P ≤ Z * Z := Nat.mul_le_mul h3 h5
  have m4 : R * J ≤ Z * Z := Nat.mul_le_mul h3 h4
  have m5 : SL * P ≤ Z * Z := Nat.mul_le_mul h8 h5
  have m6 : T * nb ≤ Z * Z := Nat.mul_le_mul h6 h1
  rw [e4]
  omega

theorem sr2lvkpaff_hdOut_le (I : Sr2lvkpfrhdIn) :
    I.hdOut ≤ 2 ^ I.NF * (I.nP + 1) * (I.numR + 1) := by
  unfold Sr2lvkpfrhdIn.hdOut
  exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.add_le_add_right (Nat.div_le_self _ _) _))
    (Nat.add_le_add_right (Nat.div_le_self _ _) _)

theorem sr2lvkpaff_getD_le (l : List ℕ) (g : ℕ) : l.getD g 0 ≤ sr2lvkpfrhLM l := by
  by_cases hg : g < l.length
  · rw [List.getD_eq_getElem _ _ hg]; exact sr2lvkpfrh_le_LM (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _


section Consts

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)

noncomputable def sr2lvkpaffCe : ℕ :=
  sr2lvkpfrhLM (sr2lvkpfrhdET L W 0) + sr2lvkpfrhLM (sr2lvkpfrhdET L W 1) +
    sr2lvkpfrhLM (sr2lvkpfrhdET L W 2)

noncomputable def sr2lvkpaffPAm : ℕ :=
  ((sr2lvkpMenu L W).map fun e => (sr2lnkfA e).prod + (sr2lnkfB e).prod + (sr2lnkfC e).prod).sum

noncomputable def sr2lvkpaffC1c : ℕ := sr2lvkpaffC1 L W 0 0 []

/-- All the constants of the frame writer. -/
noncomputable def sr2lvkpaffCx : ℕ :=
  sr2lvkpfrbpLP L W + sr2lvkpfrhWB L W + sr2lvkpfrbpDd L W +
    (5 + sr2lnkrexDep (sr2lvkpfrhdHdI L W)) + sr2lvkpfrccbD L W +
    (sr2lvkpfrqR L W ^ L.nb + sr2lvkpfrqR L W + L.nb + 39 + 16 * L.nb + 2 +
      sr2lvkpfrhLM (sr2lvkpfrhdET L W 0) + sr2lvkpfrhLM (sr2lvkpfrhdET L W 1) +
      sr2lvkpfrhLM (sr2lvkpfrhdET L W 2) + sr2lvkpfrhLM (sr2lvkpfrqLT L W) + 0 + 16) +
    sr2lvkpfrccbM L W + 2 ^ sr2lvkpfrccbM L W + sr2lvkpfrnKM (sr2lvkpfrccbM L W) +
    sr2lvkpaffPAm L W + (sr2lvkpMenu L W).length + sr2lvkpaffCe L W + sr2lvkpaffC1c L W +
    sr2lvkdB L W + 100

/-- The slope of every variable atom. -/
noncomputable def sr2lvkpaffAA : ℕ :=
  sr2lvkpefA L W η * (sr2lvkpaffC1c L W + sr2lvkpaffCe L W + 5) + sr2lvkpaffC1c L W +
    L.nb * sr2lvkdB L W + 1

noncomputable def sr2lvkpaffCd2 : ℕ := sr2lvkpefCd L W + sr2lvkpaffCx L W

noncomputable def sr2lvkpaffS2 : ℕ := 4 * (sr2lvkpaffCd2 L W + 6 * sr2lvkpaffAA L W η + 4) + 10
noncomputable def sr2lvkpaffK2 : ℕ := 4 * (6 * sr2lvkpaffAA L W η + 4)

end Consts

theorem sr2lvkpaff_Cx_ge (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) :
    sr2lvkpfrbpLP L W ≤ sr2lvkpaffCx L W ∧ sr2lvkpfrhWB L W ≤ sr2lvkpaffCx L W ∧
    sr2lvkpfrbpDd L W ≤ sr2lvkpaffCx L W ∧ sr2lnkrexDep (sr2lvkpfrhdHdI L W) ≤ sr2lvkpaffCx L W ∧
    sr2lvkpfrccbD L W ≤ sr2lvkpaffCx L W ∧
    sr2lvkpfrqR L W ^ L.nb + sr2lvkpfrqR L W + L.nb + 39 + 16 * L.nb + 2 +
      sr2lvkpfrhLM (sr2lvkpfrhdET L W 0) + sr2lvkpfrhLM (sr2lvkpfrhdET L W 1) +
      sr2lvkpfrhLM (sr2lvkpfrhdET L W 2) + sr2lvkpfrhLM (sr2lvkpfrqLT L W) + 0 + 16 ≤
        sr2lvkpaffCx L W ∧
    sr2lvkpfrccbM L W ≤ sr2lvkpaffCx L W ∧ 2 ^ sr2lvkpfrccbM L W ≤ sr2lvkpaffCx L W ∧
    sr2lvkpfrnKM (sr2lvkpfrccbM L W) ≤ sr2lvkpaffCx L W ∧
    sr2lvkpaffPAm L W ≤ sr2lvkpaffCx L W ∧ (sr2lvkpMenu L W).length ≤ sr2lvkpaffCx L W ∧
    sr2lvkpaffCe L W ≤ sr2lvkpaffCx L W ∧ sr2lvkpaffC1c L W ≤ sr2lvkpaffCx L W := by
  unfold sr2lvkpaffCx
  generalize 2 ^ sr2lvkpfrccbM L W = x
  generalize sr2lvkpfrqR L W ^ L.nb = y
  generalize sr2lvkpaffCe L W = z at *
  generalize sr2lvkpfrccbM L W = u
  generalize sr2lvkpaffPAm L W = v
  generalize (sr2lvkpMenu L W).length = r
  omega

theorem sr2lvkpaff_Z4 {Cd a U : ℕ} :
    1024 * (2 ^ (Cd + 6 * a + 4) * U ^ (6 * a + 4)) ^ 4 ≤
      2 ^ (4 * (Cd + 6 * a + 4) + 10) * U ^ (4 * (6 * a + 4)) := by
  rw [mul_pow, ← pow_mul, ← pow_mul, pow_add, mul_comm (Cd + 6 * a + 4) 4,
    mul_comm (6 * a + 4) 4]
  have : 0 ≤ 2 ^ (4 * (Cd + 6 * a + 4)) * U ^ (4 * (6 * a + 4)) := Nat.zero_le _
  nlinarith


set_option maxHeartbeats 16000000 in
theorem sr2lvkpaff_cells2 {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es)) {numR numI numJ w nP : ℕ} (hP1 : nP ≤ numJ + 1)
    (hie : (sr2lvkpMenu L W)[sr2lvkprpIe L W η N es]? = some (sr2lvkpEnt L W η N es)) :
    sr2lvkpaffXE L W η N es numR numJ nP + sr2lvkpaffXEW L W η N es numR numJ nP ≤
      polyBound (sr2lvkpaffS2 L W η) (sr2lvkpaffK2 L W η) [N, numR, numI, numJ, 2 ^ w] := by
  obtain ⟨hK, hNF, hNO, hW', hB, hc, ht, hFO, hFFO, hp0, hp2, hp3, hKm⟩ :=
    sr2lvkpef_lin2 hL W hη hdom
  have hKB := sr2lvkpaff_KB_le L W η N es
  have hNOe : (sr2lvkpPar L W η N es fun _ => 0).NO = sr2lvkpgiNO L W η N es :=
    (congrArg Sr2lvgPar.NO (sr2lvkpgi_par L W η N es (fun _ => 0))).symm
  have eNO : sr2lvkpgiNO L W η N es = (sr2lvkpGd L W N es).NO +
      sr2lvkpT L W η N es * (sr2lvkpgiD L W η N es).p0 L.nb := rfl
  have eFO : (sr2lvkpefG0 L W η N es).FO = (sr2lvkpGd L W N es).FO +
      sr2lvkpT L W η N es * sr2lvkpRepW L W η N es (sr2lvkpFc L W) := rfl
  have eFF : (sr2lvkpefG0 L W η N es).FF = (sr2lvkpGd L W N es).FF := rfl
  have hNKr : sr2lvkpNKr L W η N es ≤ (sr2lvkpGd L W N es).nK := Nat.sub_le _ _
  have hC1 : sr2lvkpaffC1 L W η N es = sr2lvkpaffC1c L W := rfl
  have hentmem : sr2lvkpEnt L W η N es ∈ sr2lvkpMenu L W := List.mem_of_getElem? hie
  have hiel : sr2lvkprpIe L W η N es < (sr2lvkpMenu L W).length := (List.getElem?_eq_some_iff.1 hie).1
  have hPA : sr2lvkpfrccbPA L W η N es ≤ sr2lvkpaffPAm L W := by
    unfold sr2lvkpfrccbPA sr2lvkpaffPAm
    exact List.le_sum_of_mem (List.mem_map.2 ⟨_, hentmem, rfl⟩)
  have gET0 := sr2lvkpaff_getD_le (sr2lvkpfrhdET L W 0) (sr2lvkpfrqKey L W η N es)
  have gET1 := sr2lvkpaff_getD_le (sr2lvkpfrhdET L W 1) (sr2lvkpfrqKey L W η N es)
  have gET2 := sr2lvkpaff_getD_le (sr2lvkpfrhdET L W 2) (sr2lvkpfrqKey L W η N es)
  unfold sr2lvkpaffS2 sr2lvkpaffK2 polyBound
  rw [sr2lvkpef_U]
  obtain ⟨a, ha⟩ : ∃ x, x = sr2lvkpefA L W η := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ x, x = Nat.log2 N + 1 := ⟨_, rfl⟩
  obtain ⟨aa, haa⟩ : ∃ x, x = sr2lvkpaffAA L W η := ⟨_, rfl⟩
  obtain ⟨Cd2, hCd2⟩ : ∃ x, x = sr2lvkpaffCd2 L W := ⟨_, rfl⟩
  obtain ⟨C1, hC1d⟩ : ∃ x, x = sr2lvkpaffC1c L W := ⟨_, rfl⟩
  obtain ⟨Ce, hCed⟩ : ∃ x, x = sr2lvkpaffCe L W := ⟨_, rfl⟩
  obtain ⟨ND, hNDd⟩ : ∃ x, x = L.nb * sr2lvkdB L W := ⟨_, rfl⟩
  rw [← haa, ← hCd2]
  rw [← ha, ← hn] at hK hNF hNO hW' hB hc ht hFO hFFO
  rw [hC1, ← hC1d, ← hNDd] at hKB
  have haa' : aa = a * C1 + a * Ce + 5 * a + C1 + ND + 1 := by
    rw [haa]; unfold sr2lvkpaffAA; rw [← ha, ← hC1d, ← hCed, ← hNDd]; ring
  obtain ⟨hUN, hUx⟩ := sr2lvkpef_U_ge N numR numI numJ w
  obtain ⟨U, hUd⟩ : ∃ x, x = (N + 1) * ((numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1)))) :=
    ⟨_, rfl⟩
  rw [← hUd]; rw [← hUd] at hUN hUx
  have hU1 : 1 ≤ U := by omega
  have hn1 : 1 ≤ n := by omega
  have hpl : ∀ {y c : ℕ}, y ≤ c * n → 2 ^ y ≤ 2 ^ c * U ^ c := fun hy =>
    sr2lvkpef_pow_le hUN (by rw [← hn]; exact hy)
  have zl : ∀ {y c : ℕ}, y ≤ c * n → c ≤ 6 * aa + 4 →
      2 ^ y ≤ 2 ^ (Cd2 + 6 * aa + 4) * U ^ (6 * aa + 4) := fun hy hc =>
    (hpl hy).trans (sr2lvkpef_Z_mono hU1 (by omega) hc)
  have zy : ∀ {y c : ℕ}, y ≤ c * n → c ≤ 6 * aa + 4 →
      y ≤ 2 ^ (Cd2 + 6 * aa + 4) * U ^ (6 * aa + 4) := fun hy hc =>
    (Nat.lt_two_pow_self).le.trans (zl hy hc)
  obtain ⟨Z, hZd⟩ : ∃ x, x = 2 ^ (Cd2 + 6 * aa + 4) * U ^ (6 * aa + 4) := ⟨_, rfl⟩
  rw [← hZd] at zl zy
  have hZ1 : 1 ≤ Z := by rw [hZd]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hCdZ : Cd2 ≤ Z := by
    have : Cd2 ≤ 2 ^ (Cd2 + 6 * aa + 4) :=
      (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [hZd]; exact this.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hU1))
  have hUZ : U ≤ Z := by
    rw [hZd]
    have h1 : 1 ≤ 2 ^ (Cd2 + 6 * aa + 4) := Nat.one_le_two_pow
    have h2 : U ≤ U ^ (6 * aa + 4) := Nat.le_self_pow (by omega) U
    exact h2.trans (Nat.le_mul_of_pos_left _ h1)
  -- constants
  obtain ⟨hCc, cR, cP, cM, cY, cA, cN⟩ := sr2lvkpef_Cd L W
  have hCdd : sr2lvkpefCd L W ≤ Cd2 := by rw [hCd2]; unfold sr2lvkpaffCd2; omega
  have hNB : L.nb ≤ Z := (cN.trans hCdd).trans hCdZ
  obtain ⟨cLP, cWB, cDd, cdh, ccD, cHc, cM', c2M, cKM, cPAm, cML, cCe, cC1⟩ :=
    sr2lvkpaff_Cx_ge L W
  have hCxZ : sr2lvkpaffCx L W ≤ Z := by
    refine le_trans ?_ hCdZ; rw [hCd2]; unfold sr2lvkpaffCd2; omega
  have kLP := cLP.trans hCxZ
  have khWB := cWB.trans hCxZ
  have kDd := cDd.trans hCxZ
  have kdh := cdh.trans hCxZ
  have kcD := ccD.trans hCxZ
  have kHc := cHc.trans hCxZ
  have kM := cM'.trans hCxZ
  have k2M := c2M.trans hCxZ
  have kKM := cKM.trans hCxZ
  have kPA : sr2lvkpfrccbPA L W η N es ≤ Z := (hPA.trans cPAm).trans hCxZ
  have kie : sr2lvkprpIe L W η N es ≤ Z := (hiel.le.trans cML).trans hCxZ
  have kCe : Ce ≤ Z := by rw [hCed]; exact cCe.trans hCxZ
  -- the variable atoms
  have ha6 : a ≤ 6 * aa + 4 := by omega
  have sT : sr2lvkpT L W η N es ≤ Z := zy ht ha6
  have sK : (sr2lvkpGd L W N es).nK ≤ Z := zy hK ha6
  have sNF : (sr2lvkpGd L W N es).NF ≤ Z := zy hNF ha6
  have sNO : sr2lvkpgiNO L W η N es ≤ Z := zy hNO ha6
  have sFO0 : (sr2lvkpefG0 L W η N es).FO ≤ Z := zy hFO ha6
  have sFF : (sr2lvkpGd L W N es).FF ≤ Z := zy (c := 2 * a) (y := (sr2lvkpGd L W N es).FF)
    (by rw [mul_assoc]; omega) (by omega)
  have sNOd : (sr2lvkpGd L W N es).NO ≤ Z := zy (c := a) (y := (sr2lvkpGd L W N es).NO)
    (by omega) ha6
  have sFOd : (sr2lvkpGd L W N es).FO ≤ Z := zy (c := a) (y := (sr2lvkpGd L W N es).FO)
    (by omega) ha6
  have sKr : sr2lvkpNKr L W η N es ≤ Z := zy (c := a) (y := sr2lvkpNKr L W η N es)
    (by omega) ha6
  have z2NF : 2 ^ (sr2lvkpGd L W N es).NF ≤ Z := zl hNF ha6
  have z2NO : 2 ^ sr2lvkpgiNO L W η N es ≤ Z := zl hNO ha6
  have z2FOd : 2 ^ (sr2lvkpGd L W N es).FO ≤ Z := zl (c := a) (y := (sr2lvkpGd L W N es).FO)
    (by omega) ha6
  have sR : numR ≤ Z := by omega
  have sJ : numJ ≤ Z := by omega
  have sP : nP ≤ Z := by omega
  have sR1 : numR + 1 ≤ Z := by omega
  have sP1 : nP + 1 ≤ Z := by omega
  have sSL : numJ / nP + 1 ≤ Z := by
    have := Nat.div_le_self numJ nP; omega
  -- KB
  have hKB' : sr2lvkpfrccbKB L W η N es ≤ aa * n := by
    have h1 : (sr2lvkpT L W η N es + 1) * C1 ≤ (a * n + 1) * C1 :=
      Nat.mul_le_mul_right _ (by omega)
    have e1 : (a * n + 1) * C1 = a * C1 * n + C1 := by ring
    have e2 : aa * n = a * C1 * n + a * Ce * n + 5 * (a * n) + C1 * n + ND * n + n := by
      rw [haa']; ring
    have f1 : C1 ≤ C1 * n := Nat.le_mul_of_pos_right _ hn1
    have f2 : ND ≤ ND * n := Nat.le_mul_of_pos_right _ hn1
    have f3 : 0 ≤ a * Ce * n := Nat.zero_le _
    omega
  have sKB : sr2lvkpfrccbKB L W η N es ≤ Z := zy hKB' (by omega)
  have z2KB : 2 ^ sr2lvkpfrccbKB L W η N es ≤ Z := zl hKB' (by omega)
  -- the entries
  have tE0 : sr2lvkpT L W η N es * (sr2lvkpfrhdET L W 0).getD (sr2lvkpfrqKey L W η N es) 0 ≤
      (a * Ce) * n := by
    have := Nat.mul_le_mul ht gET0
    have e : a * n * sr2lvkpfrhLM (sr2lvkpfrhdET L W 0) ≤ a * Ce * n := by
      have : sr2lvkpfrhLM (sr2lvkpfrhdET L W 0) ≤ Ce := by rw [hCed]; unfold sr2lvkpaffCe; omega
      calc _ = a * sr2lvkpfrhLM (sr2lvkpfrhdET L W 0) * n := by ring
        _ ≤ a * Ce * n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
    exact (Nat.mul_le_mul ht gET0).trans e
  have tE2 : sr2lvkpT L W η N es * (sr2lvkpfrhdET L W 2).getD (sr2lvkpfrqKey L W η N es) 0 ≤
      (a * Ce) * n := by
    have e : a * n * sr2lvkpfrhLM (sr2lvkpfrhdET L W 2) ≤ a * Ce * n := by
      have : sr2lvkpfrhLM (sr2lvkpfrhdET L W 2) ≤ Ce := by rw [hCed]; unfold sr2lvkpaffCe; omega
      calc _ = a * sr2lvkpfrhLM (sr2lvkpfrhdET L W 2) * n := by ring
        _ ≤ a * Ce * n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
    exact (Nat.mul_le_mul ht gET2).trans e
  have tE1 : sr2lvkpT L W η N es * (sr2lvkpfrhdET L W 1).getD (sr2lvkpfrqKey L W η N es) 0 ≤
      (a * Ce) * n := by
    have e : a * n * sr2lvkpfrhLM (sr2lvkpfrhdET L W 1) ≤ a * Ce * n := by
      have : sr2lvkpfrhLM (sr2lvkpfrhdET L W 1) ≤ Ce := by rw [hCed]; unfold sr2lvkpaffCe; omega
      calc _ = a * sr2lvkpfrhLM (sr2lvkpfrhdET L W 1) * n := by ring
        _ ≤ a * Ce * n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
    exact (Nat.mul_le_mul ht gET1).trans e
  have hCe6 : a * Ce ≤ 6 * aa + 4 := by omega
  have v2 : 2 ^ (sr2lvkpT L W η N es * (sr2lvkpfrhdET L W 0).getD (sr2lvkpfrqKey L W η N es) 0) ≤
      Z := zl tE0 hCe6
  have v3 : 2 ^ ((sr2lvkpGd L W N es).NO + sr2lvkpT L W η N es *
      (sr2lvkpfrhdET L W 2).getD (sr2lvkpfrqKey L W η N es) 0) ≤ Z :=
    zl (c := a + a * Ce) (by rw [Nat.add_mul]; omega) (by omega)
  have v4 : 2 ^ ((sr2lvkpGd L W N es).FO + sr2lvkpNKr L W η N es + sr2lvkpT L W η N es *
      (sr2lvkpfrhdET L W 1).getD (sr2lvkpfrqKey L W η N es) 0) ≤ Z :=
    zl (c := 2 * a + a * Ce) (by rw [Nat.add_mul, mul_assoc]; omega) (by omega)
  -- X, Zc
  have hZc : sr2lvkpfrccbZ L W N es nP ≤ Z * Z := by
    unfold sr2lvkpfrccbZ; exact Nat.mul_le_mul z2NF sP1
  have hX : sr2lvkpfrccbX L W η N es numR nP ≤ 3 * (Z * Z) := by
    unfold sr2lvkpfrccbX
    rw [hNOe]
    have h1 := Nat.mul_le_mul z2NF sP1
    have h2 := Nat.mul_le_mul z2NO sR1
    have h3 : Z ≤ Z * Z := Nat.le_mul_of_pos_left Z hZ1
    omega
  -- the width
  have hWbp : 2 ^ (2 * sr2lvkpfrcaWb L W η N es numR numJ nP + 2) ≤ Z := by
    have eW : sr2lvkpfrcaWb L W η N es numR numJ nP = ((sr2lvkpGd L W N es).nK +
        (sr2lvkpGd L W N es).NF + sr2lvkpgiNO L W η N es + 1) + Nat.log2 (numR + numJ + nP + 1) := by
      unfold sr2lvkpfrcaWb; omega
    have hy : (sr2lvkpGd L W N es).nK + (sr2lvkpGd L W N es).NF + sr2lvkpgiNO L W η N es + 1 ≤
        (3 * a + 1) * n := by
      have : (3 * a + 1) * n = 3 * (a * n) + n := by ring
      omega
    have h1 := hpl hy
    have h2 : 2 ^ Nat.log2 (numR + numJ + nP + 1) ≤ 2 * U := by
      have := Nat.log2_self_le (show numR + numJ + nP + 1 ≠ 0 by omega)
      omega
    have h3 : 2 ^ sr2lvkpfrcaWb L W η N es numR numJ nP ≤
        2 ^ (3 * (a + 1) + 1) * U ^ (3 * (a + 1) + 1) * U := by
      rw [eW, pow_add]
      have A1 := Nat.mul_le_mul h1 h2
      have e3 : 3 * (a + 1) + 1 = 3 * a + 4 := by ring
      rw [e3]
      have B1 : 2 ^ (3 * a + 1) * 2 ≤ 2 ^ (3 * a + 4) := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have B2 : U ^ (3 * a + 1) ≤ U ^ (3 * a + 4) := Nat.pow_le_pow_right hU1 (by omega)
      calc _ ≤ 2 ^ (3 * a + 1) * U ^ (3 * a + 1) * (2 * U) := A1
        _ = (2 ^ (3 * a + 1) * 2) * U ^ (3 * a + 1) * U := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul B1 B2) le_rfl
    have h4 := sr2lvkpef_W2 (Cd := Cd2) h3
    refine h4.trans ?_
    rw [hZd]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
      (Nat.pow_le_pow_right hU1 (by omega))
  have sWb : sr2lvkpfrcaWb L W η N es numR numJ nP ≤ Z :=
    (Nat.lt_two_pow_self).le.trans ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hWbp)
  have hXE : sr2lvkpaffXE L W η N es numR numJ nP ≤ 200 * Z ^ 4 := by
    unfold sr2lvkpaffXE sr2lvkpaffTail sr2lvkpftZ sr2lvkdfwLen sr2lvgSL
    exact sr2lvkpaff_XE_abs hZ1 hNB kLP sR sJ sP sT sWb sSL kDd kdh kcD
  have hdO : (sr2lvkpfrhdInst L W η N es 0 nP numJ numR).hdOut ≤ Z * (Z * Z) := by
    have h1 := sr2lvkpaff_hdOut_le (sr2lvkpfrhdInst L W η N es 0 nP numJ numR)
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul z2NF sP1) sR1
    rw [show Z * Z * Z = Z * (Z * Z) by ring] at h2
    exact h1.trans h2
  have hHd : sr2lvkpfrhdWBI L W η N es 0 nP numJ numR 0 ≤ 100 * Z ^ 4 :=
    sr2lvkpaff_wb_le (sr2lvkpfrhdInst L W η N es 0 nP numJ numR) (sr2lvkpfrqKey L W η N es)
      (sr2lvkpfrqR L W) L.nb (sr2lvkpfrhdET L W 0) (sr2lvkpfrhdET L W 1) (sr2lvkpfrhdET L W 2)
      (sr2lvkpfrqLT L W) 0 Z hZ1 kHc sR sJ sP sK sNF sFF sNOd sFOd
      (by show (sr2lvkpPar L W η N es fun _ => 0).NO ≤ Z; rw [hNOe]; exact sNO) sFO0 sKr sT kie hdO
      v2 v3 v4 sSL
  have hY : sr2lvkpfrccbWB L W η N es numR numJ nP 0 ≤ 300 * Z ^ 4 :=
    sr2lvkpaff_Y_abs (KB := sr2lvkpfrccbKB L W η N es) (X := sr2lvkpfrccbX L W η N es numR nP)
      (M := sr2lvkpfrccbM L W) (PBx := 0) (tnb := sr2lvkpT L W η N es * L.nb) (nb := L.nb)
      (nP := nP) (nKM := sr2lvkpfrnKM (sr2lvkpfrccbM L W)) (PA := sr2lvkpfrccbPA L W η N es)
      (R := numR) (J := numJ) (Zc := sr2lvkpfrccbZ L W N es nP)
      (NF := (sr2lvkpGd L W N es).NF) (NO := (sr2lvkpPar L W η N es fun _ => 0).NO)
      (FO := (sr2lvkpPar L W η N es fun _ => 0).FO) (FOg := (sr2lvkpGd L W N es).FO) hZ1
      z2KB sKB hX kM (Nat.zero_le _) (Nat.mul_le_mul sT hNB) hNB sP k2M kKM kPA sR sJ hZc sNF
      (by rw [hNOe]; exact sNO) sFO0 z2FOd
  have hXW : sr2lvkpaffXEW L W η N es numR numJ nP ≤ 600 * Z ^ 4 := by
    have e4 : Z ^ 4 = Z * (Z * (Z * Z)) := by ring
    have q2 : Z ≤ Z * Z := Nat.le_mul_of_pos_left Z hZ1
    have q3 : Z * Z ≤ Z * (Z * Z) := Nat.le_mul_of_pos_left _ hZ1
    have q4 : Z * (Z * Z) ≤ Z * (Z * (Z * Z)) := Nat.le_mul_of_pos_left _ hZ1
    have m1 : (2 * sr2lvkpfrcaWb L W η N es numR numJ nP + 3) *
        2 ^ (2 * sr2lvkpfrcaWb L W η N es numR numJ nP + 2) ≤ 5 * (Z * Z) := by
      have := Nat.mul_le_mul (show 2 * sr2lvkpfrcaWb L W η N es numR numJ nP + 3 ≤ 5 * Z by omega)
        hWbp
      rw [show 5 * Z * Z = 5 * (Z * Z) by ring] at this; exact this
    unfold sr2lvkpaffXEW
    rw [e4] at hHd hY ⊢
    omega
  have hZ4 := sr2lvkpaff_Z4 (Cd := Cd2) (a := aa) (U := U)
  rw [← hZd] at hZ4
  omega


/-- The polynomial constants of the need. -/
noncomputable def sr2lvkpaffS (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) : ℕ :=
  sr2lvkpefS L W η + sr2lvkpaffS2 L W η + 1

noncomputable def sr2lvkpaffK (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) : ℕ :=
  sr2lvkpefK L W η + sr2lvkpaffK2 L W η

/-- **The polynomial cell bound.** -/
theorem sr2lvkpaff_cells {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es)) {numR numI numJ w nP : ℕ} (hP1 : nP ≤ numJ + 1)
    (hie : (sr2lvkpMenu L W)[sr2lvkprpIe L W η N es]? = some (sr2lvkpEnt L W η N es)) :
    sr2lvkpefXS L W η N es numR nP + sr2lvkpaffXE L W η N es numR numJ nP +
      (sr2lvkpefXW L W η N es numR nP + sr2lvkpaffXEW L W η N es numR numJ nP) ≤
      polyBound (sr2lvkpaffS L W η) (sr2lvkpaffK L W η) [N, numR, numI, numJ, 2 ^ w] := by
  have h1 := sr2lvkpef_cells hL W hη hdom (numR := numR) (numI := numI) (w := w) hP1
  have h2 := sr2lvkpaff_cells2 hL W hη hdom (numR := numR) (numI := numI) (w := w) hP1 hie
  have m1 := polyBound_mono (s := sr2lvkpefS L W η) (s' := sr2lvkpefS L W η + sr2lvkpaffS2 L W η)
    (k := sr2lvkpefK L W η) (k' := sr2lvkpaffK L W η) (by omega)
    (by unfold sr2lvkpaffK; omega) [N, numR, numI, numJ, 2 ^ w]
  have m2 := polyBound_mono (s := sr2lvkpaffS2 L W η) (s' := sr2lvkpefS L W η + sr2lvkpaffS2 L W η)
    (k := sr2lvkpaffK2 L W η) (k' := sr2lvkpaffK L W η) (by omega)
    (by unfold sr2lvkpaffK; omega) [N, numR, numI, numJ, 2 ^ w]
  have e : polyBound (sr2lvkpaffS L W η) (sr2lvkpaffK L W η) [N, numR, numI, numJ, 2 ^ w] =
      2 * polyBound (sr2lvkpefS L W η + sr2lvkpaffS2 L W η) (sr2lvkpaffK L W η)
        [N, numR, numI, numJ, 2 ^ w] := by
    unfold polyBound sr2lvkpaffS; rw [pow_succ]; ring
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
# Projected wFrame fit, part J: the fit assembled (`ModSr2LayVisKindProjRamFrFitJ`)

Prefix `sr2lvkpaff`. `sr2lvkpaff_fits : Sr2lvkpaFrFits …` from the two arithmetic facts
* `sr2lvkpaff_cells` (polynomial cell bound `XS + XE + XW + XEW ≤ polyBound`), and
* (separately) the cost `sr2lvkpaff_cost`.
(`sr2lvkpaff_cells` is proved in FitL.)
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The need. -/
noncomputable def sr2lvkpaffNeed (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (ps : List ℕ) : Need :=
  ⟨0, polyBound (sr2lvkpaffS L W η) (sr2lvkpaffK L W η) ps, 17⟩

theorem sr2lvkpaff_need_poly (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) :
    PolyNeedN (sr2lvkpaffNeed L W η) := by
  refine ⟨sr2lvkpaffS L W η + 4, sr2lvkpaffK L W η, fun ps => ⟨Nat.zero_le _, ?_, ?_⟩⟩
  · show polyBound _ _ ps ≤ polyBound _ _ ps
    unfold polyBound
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  · show 17 ≤ polyBound _ _ ps
    have := Light.one_le_polyBound 0 (sr2lvkpaffK L W η) ps
    have h17 : 17 ≤ 2 ^ sr2lvkpaffS L W η := by
      have : 17 ≤ 2 ^ 5 := by norm_num
      refine this.trans (Nat.pow_le_pow_right (by norm_num) ?_)
      unfold sr2lvkpaffS sr2lvkpaffS2; omega
    unfold polyBound at this ⊢
    simp only [pow_zero, one_mul] at this
    rw [pow_add]
    nlinarith

/-- The threshold. -/
noncomputable def sr2lvkpaffN0 (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℕ :=
  2 ^ (⌈((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℚ) / sr2LSlack⌉₊ + 1)

theorem sr2lvkpaff_hN (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) {N : ℕ}
    (hN : sr2lvkpaffN0 L W ≤ N) :
    ((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℝ) ≤ (sr2LSlack : ℝ) * (Nat.log2 N : ℕ) := by
  have hN0 : N ≠ 0 := by
    have := Nat.one_le_two_pow (n := ⌈((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℚ) / sr2LSlack⌉₊ + 1)
    unfold sr2lvkpaffN0 at hN; omega
  have hlog : ⌈((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℚ) / sr2LSlack⌉₊ + 1 ≤ Nat.log2 N :=
    (Nat.le_log2 hN0).2 hN
  have h1 : ((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℚ) / sr2LSlack ≤
      (Nat.log2 N : ℚ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : _ ≤ Nat.log2 N))
  have h2 := (div_le_iff₀ sr2LSlack_pos).1 h1
  have h3 : ((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℚ) ≤ sr2LSlack * (Nat.log2 N : ℚ) := by
    linarith
  exact_mod_cast h3

set_option maxHeartbeats 16000000 in
/-- **The fit.** -/
theorem sr2lvkpaff_fits {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    {η : ℚ} (hη : 0 ≤ η) :
    Sr2lvkpaFrFits S L W η (sr2lvkpaffNeed L W η) (sr2lvkpaffT S L W η)
      (16 + sr2lvkpfrbpLP L W) 2 (sr2lvkpaffN0 L W) := by
  intro lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUT c d φ hc hd hN0 hpre _
    hFR hok
  have hdom : S.dom (sr2lvkdXs N es) := hpre.dom
  obtain ⟨hR, -, hJ, -, -⟩ := hpre.size
  obtain ⟨-, -, -, hP0, hP1, -, -, -⟩ := hpre.pool
  have hPoolBelow := hpre.pool_below
  have hEnd := sr2lvkpaff_end L W η N es (numR := numR) (numI := numI) (w := w) π φ OUT c d hP1 hc hd
  have hT := sr2lvkpaff_T_le S L W η N es π φ (OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w))
    hR hJ hP1
  have hie := sr2lvkpaff_hie hL hW hη hdom (sr2lvkpaff_hN L W hN0)
  have hcl := sr2lvkpaff_cells hL W hη hdom (numR := numR) (numI := numI) (w := w) hP1 hie
  have hc1 : OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lvkprpNp L.nb +
      polyBound (sr2lvkpaffS L W η) (sr2lvkpaffK L W η) [N, numR, numI, numJ, 2 ^ w] ≤
      lim.space := hok.cells
  have hsw : (lim.space : ℤ) ≤ lim.word := hok.space
  have hdp : dp + 17 ≤ lim.depth := hok.depth
  have hnp : sr2lvkprpNp L.nb = 32 + 16 * L.nb := rfl
  rw [hnp] at hc1 ⊢
  obtain ⟨PB, hPB⟩ : ∃ x, x = OUT + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) := ⟨_, rfl⟩
  rw [← hPB] at hc1 hEnd hT ⊢
  have hOP : OUT ≤ PB := by omega
  have hFO : FR ≤ OUT := by
    have := Nat.zero_le (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es); omega
  have hS1 : PB + (32 + 16 * L.nb) + (sr2lvkpefXS L W η N es numR nP +
      sr2lvkpaffXE L W η N es numR numJ nP) ≤ PB + (32 + 16 * L.nb) +
      (sr2lvkpefXS L W η N es numR nP + sr2lvkpaffXE L W η N es numR numJ nP) := le_rfl
  have hS2 : PB + (32 + 16 * L.nb) + (sr2lvkpefXS L W η N es numR nP +
      sr2lvkpaffXE L W η N es numR numJ nP) +
      (sr2lvkpefXW L W η N es numR nP + sr2lvkpaffXEW L W η N es numR numJ nP) ≤ lim.space := by
    omega
  refine ⟨PB + (32 + 16 * L.nb) + (sr2lvkpefXS L W η N es numR nP +
      sr2lvkpaffXE L W η N es numR numJ nP), by omega, by omega, hP0, ?_, ?_, hT⟩
  · exact sr2lvkpaff_gilim L W η N es numR nP lim _ PB FR (by omega) (by omega) hsw
      (by have := hFR; omega)
  · exact sr2lvkpaff_ar L W η N es π φ lim _ POOL FR PB OUT le_rfl hS2 hsw hie hEnd hOP hFO
      (by omega)

end APSPResearch.Modular.SharedRows

end
end

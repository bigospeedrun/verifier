module

public import Submission.M10
public import Submission.M129
public import Submission.M368
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section

attribute [local simp] RamLib.toNat_add_ofNat RamLib.toNat_add_one

/-!
# Affine wTups prep, prologue with param-block copy (`ModSr2LayAffineKindRamTuAT4b`)

Prefix `sr2lakat4b`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

structure Sr2lakat4bIx where
  m : ℕ
  np : ℕ
  cG : ℕ
  dG : ℕ
  cE : ℕ
  dE : ℕ
  iLay : ℕ
  iRel : ℕ
  iP17 : ℕ
  iDiv : ℕ
  iPow : ℕ
  iLog : ℕ
  iEd : ℕ
  iCp : ℕ
  cT : ℕ
  dT : ℕ

/-- The wEdges call args. -/
def sr2lakat4bEdArgs (m : ℕ) : List Expr :=
  (List.range 15).map v ++ [v 16, v (18 + m + 15)] ++ (List.range m).map (fun i => v (17 + i)) ++
    [v (17 + m)]

/-- **The prologue** (a statement fragment, locals `b = 18 + m` and up). -/
def sr2lakat4bPro (x : Sr2lakat4bIx) : Stmt :=
  let b := 18 + x.m
  let PA := 17 + x.m
  .set (b + 18) (sr2lkrwPolyE x.cG x.dG) ;;
  .set (b + 17) (v 16 +' v (b + 18)) ;;
  .set (b + 3) (v (b + 17) +' v (b + 18)) ;;
  .call x.iCp [v PA, v 16 +' k 1, k x.np] (b + 19) ;;
  .call x.iLay [v 16 +' k 5, v (b + 17), v (b + 3)] (b + 19) ;;
  .call x.iRel [v 14, v (b + 17), v (b + 3)] (b + 19) ;;
  .set b (v (b + 3) +' v (b + 18)) ;;
  .set (b + 2) (v PA +' k (x.np + 8)) ;;
  .set (b + 35) (sr2lkrwPolyE x.cT x.dT) ;;
  .set (b + 1) (v (b + 2) +' v (b + 35)) ;;
  .set (b + 20) (sr2lkrwPolyE x.cE x.dE) ;;
  .set (b + 15) (v PA -' v (b + 20)) ;;
  .set (b + 21) (M (v (b + 17) +' k 1)) ;;
  .set (b + 22) (M (v (b + 17) +' k 2)) ;;
  .set (b + 10) (M (v (b + 17) +' k 18)) ;;
  .set (b + 9) (M (v (b + 17) +' k 19)) ;;
  .set (b + 12) (M (v (b + 17) +' k 21)) ;;
  .set (b + 23) (M (v (b + 17) +' k 22)) ;;
  .set (b + 24) (M (v (b + 17) +' k 23)) ;;
  .set (b + 11) (M (v (b + 17) +' k 24)) ;;
  .set (b + 25) (M (v (b + 17) +' k 25)) ;;
  .set (b + 26) (M (v (b + 17) +' k 26)) ;;
  .set (b + 4) (v (b + 26) +' v (b + 25)) ;;
  .set (b + 5) (v (b + 24) +' v (b + 23)) ;;
  .call x.iP17 [v (b + 21), v (b + 1)] (b + 8) ;;
  .call x.iP17 [v (b + 22), v (b + 1)] (b + 7) ;;
  .set (b + 6) (v (b + 10) *' v (b + 9) *' v (b + 10) *' v (b + 9) *' v (b + 8) *' v (b + 7)) ;;
  .set (b + 27) (v (b + 11) +' v (b + 25) +' v (b + 26)) ;;
  .call x.iPow [v (b + 27)] (b + 27) ;;
  .set (b + 13) (v (b + 27) *' v (b + 9)) ;;
  .set (b + 28) (v (b + 12) +' v (b + 23) +' v (b + 24)) ;;
  .call x.iPow [v (b + 28)] (b + 28) ;;
  .set (b + 14) (v (b + 28) *' v (b + 10)) ;;
  .call x.iPow [v (b + 11)] (b + 30) ;;
  .call x.iDiv [v 1, v (b + 13)] (b + 31) ;;
  .set (b + 31) (v (b + 31) +' k 1) ;;
  .call x.iPow [v (b + 12)] (b + 32) ;;
  .call x.iDiv [v 11, v (b + 14)] (b + 33) ;;
  .set (b + 33) (v (b + 33) +' k 1) ;;
  .call x.iDiv [v 3, v 11] (b + 34) ;;
  .set (b + 34) (v (b + 34) +' k 1) ;;
  .call x.iEd (sr2lakat4bEdArgs x.m) (b + 29) ;;
  .set (b + 16) (M (v 16))

/-- The time of the prologue. -/
def sr2lakat4bT (x : Sr2lakat4bIx) (TLay TRel TEd dX dZ eT eS uT uS q1 q2 q3 : ℕ) : ℕ :=
  TLay + TRel + TEd + (16 * x.np + 100) + (30 * uT + 30) + (30 * uS + 30) + q1 + q2 + q3 + 400 + 12 * x.dT + (dX * 75 + 100) + (dZ * 75 + 100) + (30 * eT + 30) + (30 * eS + 30) +
    12 * (x.dG + x.dE) + 2 * x.m + 2000


set_option hygiene false in
local macro "a4side" : tactic => `(tactic| (simp (disch := ram_ne) [Expr.Gives, Expr.Safe, Expr.val, Op.eval,
  Function.update_of_ne, abs_le, -abs_mul, Limits.Addr, sr2lake4RelArgs,
  h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB] <;> omega))

set_option hygiene false in
local macro "a4set " z:term:max " using " hs:Lean.Parser.Tactic.simpLemma,* : tactic =>
  `(tactic| refine Ends.setValThen $z ?_ (by simp (disch := ram_ne) [Expr.Gives, Expr.Safe, Expr.val, Op.eval,
    Function.update_of_ne, abs_le, -abs_mul, Limits.Addr, sr2lake4RelArgs,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hfPB, $hs,*] <;> omega)
    (by light_time [sr2lkrwPolyE_cost, List.map_append, List.sum_append, sr2lake8_es_cost, sr2lakat4bEdArgs]))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
theorem sr2lakat4b_pro_core {lim : Limits} {P : Program} {d : ℕ} (x : Sr2lakat4bIx)
    (hcp : P[x.iCp]? = some sr2lcmECopyBody)
    (hp17 : P[x.iP17]? = some (sr2lnkrexBody 2 1 x.iDiv x.iPow x.iLog sr2lake6P17E))
    (hdiv : P[x.iDiv]? = some srDivNatBody) (hpow : P[x.iPow]? = some paPow2Body)
    (hlog : P[x.iLog]? = some srLog2Body)
    {N numR numI numJ w nP POOL SLOTS FR PH TUP PARB : ℕ} {es : List ℕ} (hm : es.length = x.m)
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    {lay : Sr2lakLay} {φ : Sr2lakDig lay} {RE : (ℕ → ℤ) → ℕ → ℕ → Prop}
    {G bE Tb EDG WB TLay TRel TEd : ℕ}
    (hG : sr2lkrwBnd x.cG x.dG (sr2lkrwPs N numR numI numJ w) = G)
    (hbE : sr2lkrwBnd x.cE x.dE (sr2lkrwPs N numR numI numJ w) = bE)
    (hbT : sr2lkrwBnd x.cT x.dT (sr2lkrwPs N numR numI numJ w) = Tb) (hnP : 0 < nP)
    (hEDG : EDG + bE = PARB)
    (hlabS : 0 < lay.labS) (hlabT : 0 < lay.labT)
    (hlen : (sr2lakqLay lay).length ≤ G) (hnpG : x.np + 1 ≤ G)
    (hrelG : sr2lagNTb lay * sr2lake4WT lay + sr2lake4WT lay ≤ G)
    (hA0 : TUP + 3 * G + 48 ≤ EDG) (hnp : 4 ≤ x.np)
    (hPS : PARB + x.np + 8 + Tb + sr2lake6P17D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 ≤ lim.depth)
    (hWB : PARB + x.np + 8 + Tb + G + numR + numJ + nP + 2 ^ lay.UT + 2 ^ lay.US + 17 ^ lay.dX + 17 ^ lay.dZ + lay.dX + lay.dZ + lay.labS + lay.labT +
      lay.US + lay.OS + lay.FS + lay.UT + lay.OT + lay.FT + sr2lagNTb lay +
      2 ^ (lay.UT + lay.OT + lay.FT) * lay.labT + 2 ^ (lay.US + lay.OS + lay.FS) * lay.labS + 100 ≤ WB)
    (hWn : (WB : ℤ) ≤ lim.word)
    (hWG : (((x.cG + 1) * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ (x.dG + 1) : ℕ) : ℤ) ≤ lim.word)
    (hWE : (((x.cE + 1) * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ (x.dE + 1) : ℕ) : ℤ) ≤ lim.word)
    (hWT : (((x.cT + 1) * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ (x.dT + 1) : ℕ) : ℤ) ≤ lim.word)
    (hLay : ∀ M0 : ℕ → ℤ, (∀ a, (a < TUP + 1 ∨ TUP + 1 + x.np ≤ a) → M0 a = μ a) →
      (∀ i < x.np, M0 (TUP + 1 + i) = μ (PARB + i)) →
      Meets lim P x.iLay (d + 1) [((TUP + 5 : ℕ) : ℤ), ((TUP + G : ℕ) : ℤ), ((TUP + G + G : ℕ) : ℤ)]
      M0 TLay (fun _ μ' => Seg μ' (TUP + G) (sr2lakqLay lay) ∧ (∀ a < TUP + G, μ' a = M0 a) ∧
        ∀ a, PARB ≤ a → μ' a = M0 a))
    (hRel : ∀ μ1 : ℕ → ℤ, (∀ a < TUP + 1, μ1 a = μ a) → Seg μ1 (TUP + G) (sr2lakqLay lay) →
      (∀ a, PARB ≤ a → μ1 a = μ a) →
      Meets lim P x.iRel (d + 1) (sr2lake4RelArgs FR (TUP + G) (TUP + G + G)) μ1 TRel
        (fun r μ' => r = ((sr2lake4RelEnd lay (TUP + G + G) : ℕ) : ℤ) ∧
          Sr2lake4RelAt μ' (TUP + G + G) φ ∧ (∀ a < TUP + G + G, μ' a = μ1 a) ∧
          ∀ a, PARB ≤ a → μ' a = μ1 a))
    (hEd : ∀ μ4 : ℕ → ℤ, (∀ a < TUP, μ4 a = μ a) → (∀ i < x.np, μ4 (PARB + i) = μ (PARB + i)) →
      Meets lim P x.iEd (d + 1)
        (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (TUP : ℤ), (EDG : ℤ)] ++
          es.map (fun e : ℕ => (e : ℤ)) ++ [(PARB : ℤ)]) μ4 TEd
        (fun r μ' => ∃ CLS END : ℕ, r = (END : ℤ) ∧ μ' TUP = (CLS : ℤ) ∧ EDG ≤ CLS ∧ CLS ≤ END ∧
          END ≤ PARB ∧ RE μ' CLS END ∧ ∀ a < EDG, a ≠ TUP → μ' a = μ4 a)) :
    Ends lim P d (sr2lakat4bPro x)
      ⟨frame (sr2lake3sArgs csr N nP POOL SLOTS FR PH TUP es PARB), μ⟩
      (sr2lakat4bT x TLay TRel TEd lay.dX lay.dZ (lay.UT + lay.OT + lay.FT)
        (lay.US + lay.OS + lay.FS) lay.UT lay.US
        (srDivNatSteps numR (2 ^ (lay.UT + lay.OT + lay.FT) * lay.labT))
        (srDivNatSteps nP (2 ^ (lay.US + lay.OS + lay.FS) * lay.labS)) (srDivNatSteps numJ nP))
      (fun σ => (∀ i < 18 + x.m, σ.loc i =
          frame (sr2lake3sArgs csr N nP POOL SLOTS FR PH TUP es PARB) i) ∧
        σ.loc (18 + x.m) = ((TUP + 3 * G : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 1) = ((PARB + x.np + 8 + Tb : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 2) = ((PARB + x.np + 8 : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 3) = ((TUP + G + G : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 4) = ((lay.FT + lay.OT : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 5) = ((lay.FS + lay.OS : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 6) = ((sr2lagNTb lay : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 7) = ((17 ^ lay.dZ : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 8) = ((17 ^ lay.dX : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 9) = (lay.labT : ℤ) ∧ σ.loc (18 + x.m + 10) = (lay.labS : ℤ) ∧
        σ.loc (18 + x.m + 11) = (lay.UT : ℤ) ∧ σ.loc (18 + x.m + 12) = (lay.US : ℤ) ∧
        σ.loc (18 + x.m + 13) = ((2 ^ (lay.UT + lay.OT + lay.FT) * lay.labT : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 14) = ((2 ^ (lay.US + lay.OS + lay.FS) * lay.labS : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 15) = (EDG : ℤ) ∧ σ.loc (18 + x.m + 17) = ((TUP + G : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 18) = (G : ℤ) ∧
        σ.loc (18 + x.m + 21) = (lay.dX : ℤ) ∧ σ.loc (18 + x.m + 22) = (lay.dZ : ℤ) ∧
        σ.loc (18 + x.m + 23) = (lay.OS : ℤ) ∧ σ.loc (18 + x.m + 24) = (lay.FS : ℤ) ∧
        σ.loc (18 + x.m + 25) = (lay.OT : ℤ) ∧ σ.loc (18 + x.m + 26) = (lay.FT : ℤ) ∧
        σ.loc (18 + x.m + 30) = ((2 ^ lay.UT : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 31) =
          ((numR / (2 ^ (lay.UT + lay.OT + lay.FT) * lay.labT) + 1 : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 32) = ((2 ^ lay.US : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 33) =
          ((nP / (2 ^ (lay.US + lay.OS + lay.FS) * lay.labS) + 1 : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 34) = ((numJ / nP + 1 : ℕ) : ℤ) ∧
        (∃ CLS END : ℕ, σ.loc (18 + x.m + 16) = (CLS : ℤ) ∧ σ.mem TUP = (CLS : ℤ) ∧ EDG ≤ CLS ∧
          CLS ≤ END ∧ END ≤ PARB ∧ RE σ.mem CLS END) ∧
        Seg σ.mem (TUP + G) (sr2lakqLay lay) ∧ Sr2lake4RelAt σ.mem (TUP + G + G) φ ∧
        ∀ a < TUP, σ.mem a = μ a) := by
  have hfP : frame (sr2lake3sArgs csr N nP POOL SLOTS FR PH TUP es PARB) (17 + x.m) = PARB := by
    have := (sr2lake3s_frame csr N nP POOL SLOTS FR PH TUP es PARB).2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hm] at this; exact_mod_cast this
  have hBl0 : (sr2lcArgs csr N nP POOL SLOTS).length = 14 := by
    simp [sr2lcArgs, sr2stCsrArgs]
  have hBl : (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (PH : ℤ), (TUP : ℤ)]).length = 17 := by
    simp [hBl0]
  have hfv : ∀ i < 17, frame (sr2lake3sArgs csr N nP POOL SLOTS FR PH TUP es PARB) i =
      (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (PH : ℤ), (TUP : ℤ)]).getD i 0 := by
    intro i hi
    simp only [frame, sr2lake3sArgs]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hBl0, List.length_map]; omega),
      List.getElem?_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hBl0]; omega), ← List.getD_eq_getElem?_getD]
  have hfes : ∀ i < x.m, frame (sr2lake3sArgs csr N nP POOL SLOTS FR PH TUP es PARB) (17 + i) =
      (es.getD i 0 : ℤ) := by
    intro i hi
    simp only [frame, sr2lake3sArgs]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, hBl0, List.length_map]; omega),
      List.getElem?_append_right (by omega), hBl, Nat.add_sub_cancel_left]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < es.length)]
  unfold sr2lakat4bPro sr2lakat4bT
  dsimp only
  generalize frame (sr2lake3sArgs csr N nP POOL SLOTS FR PH TUP es PARB) = loc0 at hfv hfP hfes ⊢
  have h0 : loc0 0 = N := by rw [hfv 0 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h1 : loc0 1 = numR := by rw [hfv 1 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h2 : loc0 2 = numI := by rw [hfv 2 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h3 : loc0 3 = numJ := by rw [hfv 3 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h4 : loc0 4 = ((2 ^ w : ℕ) : ℤ) := by rw [hfv 4 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h5 : loc0 5 = csr.T_TAB := by rw [hfv 5 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h6 : loc0 6 = csr.E_OFF := by rw [hfv 6 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h7 : loc0 7 = csr.E_I := by rw [hfv 7 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h8 : loc0 8 = csr.E_D := by rw [hfv 8 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h9 : loc0 9 = csr.L_OFF := by rw [hfv 9 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h10 : loc0 10 = csr.L_VAL := by rw [hfv 10 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h11 : loc0 11 = nP := by rw [hfv 11 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h12 : loc0 12 = POOL := by rw [hfv 12 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h13 : loc0 13 = SLOTS := by rw [hfv 13 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h14 : loc0 14 = FR := by rw [hfv 14 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h15 : loc0 15 = PH := by rw [hfv 15 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have h16 : loc0 16 = TUP := by rw [hfv 16 (by norm_num)]; simp [sr2lcArgs, sr2stCsrArgs]
  have hfPB := hfP
  obtain ⟨pX, hpX⟩ : ∃ p, 17 ^ lay.dX = p := ⟨_, rfl⟩
  obtain ⟨pZ, hpZ⟩ : ∃ p, 17 ^ lay.dZ = p := ⟨_, rfl⟩
  obtain ⟨tW, htW⟩ : ∃ p, 2 ^ (lay.UT + lay.OT + lay.FT) * lay.labT = p := ⟨_, rfl⟩
  obtain ⟨sW, hsW⟩ : ∃ p, 2 ^ (lay.US + lay.OS + lay.FS) * lay.labS = p := ⟨_, rfl⟩
  obtain ⟨NT, hNT⟩ : ∃ p, sr2lagNTb lay = p := ⟨_, rfl⟩
  rw [hpX, hpZ, htW, hsW, hNT] at hWB
  obtain ⟨u1, hu1⟩ : ∃ u, 2 ^ lay.UT = u := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ u, 2 ^ lay.US = u := ⟨_, rfl⟩
  rw [hu1, hu2] at hWB
  rw [htW, hsW]
  have hlenG := sr2lake8_lay_len lay
  have hRE : sr2lake4RelEnd lay (TUP + G + G) ≤ TUP + 3 * G := by
    unfold sr2lake4RelEnd; omega
  have hPolyG : ∀ (loc : ℕ → ℤ) (μm : ℕ → ℤ), (∀ i < 5, loc i = loc0 i) →
      (sr2lkrwPolyE x.cG x.dG).Gives lim ⟨loc, μm⟩ (G : ℤ) := by
    intro loc μm hl
    have hh : ∀ i < 5, (⟨loc, μm⟩ : State).loc i = ((sr2lkrwPs N numR numI numJ w).getD i 0 : ℕ) := by
      intro i hi
      show loc i = _
      rw [hl i hi]
      interval_cases i <;> simp [h0, h1, h2, h3, h4]
    rw [← hG]
    exact ⟨sr2lkrwPolyE_safe hh _ _ hWG, sr2lkrwPolyE_val hh _ _⟩
  have hPolyE : ∀ (loc : ℕ → ℤ) (μm : ℕ → ℤ), (∀ i < 5, loc i = loc0 i) →
      (sr2lkrwPolyE x.cE x.dE).Gives lim ⟨loc, μm⟩ (bE : ℤ) := by
    intro loc μm hl
    have hh : ∀ i < 5, (⟨loc, μm⟩ : State).loc i = ((sr2lkrwPs N numR numI numJ w).getD i 0 : ℕ) := by
      intro i hi
      show loc i = _
      rw [hl i hi]
      interval_cases i <;> simp [h0, h1, h2, h3, h4]
    rw [← hbE]
    exact ⟨sr2lkrwPolyE_safe hh _ _ hWE, sr2lkrwPolyE_val hh _ _⟩
  obtain ⟨LAY, hLAY⟩ : ∃ L, TUP + G = L := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ o, LAY + G = o := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ h, O + G = h := ⟨_, rfl⟩
  obtain ⟨A0, hA0e⟩ : ∃ h, PARB + x.np + 8 = h := ⟨_, rfl⟩
  obtain ⟨PBp, hPBp⟩ : ∃ h, A0 + Tb = h := ⟨_, rfl⟩
  have e3 : TUP + 3 * G = H := by omega
  rw [e3] at hA0 ⊢
  simp only [hLAY, hO, hH, hA0e, hPBp] at hLay hRel hA0 hWB hPS hRE ⊢
  have hOlt : O + G ≤ EDG := by omega
  have hEDGw : (EDG : ℤ) ≤ lim.word := by
    have : (EDG : ℤ) ≤ WB := by exact_mod_cast (by omega : EDG ≤ WB)
    omega
  have hRELe : sr2lake4RelEnd lay O ≤ H := by omega
  have hdd : d < lim.depth := by omega
  -- layout chain (adapter-first: built from the positional hypotheses, statement unchanged)
  have hc : RamLib.Chain [TUP, TUP + 1, LAY, O, H, EDG, PARB, PARB + x.np, A0, PBp] := by ram_chain
  ram_start (18 + x.m)
  ram_set_by (G : ℤ) (hPolyG _ _ (fun i hi => rfl))
  ram_set (LAY : ℤ) using h16, hLAY
  ram_set (O : ℤ) using hO
  have hPARBle : PARB ≤ lim.space := by omega
  have hcpS : PARB + x.np ≤ lim.space := by omega
  ram_call (sr2lcmECopy_meets (p := x.iCp) (dp := d + 1) hcp (SRC := PARB) (DST := TUP + 1)
    (n := x.np) (by omega) hcpS hsw) hdd using h16, hfPB
  intro r M0 hR0
  obtain ⟨hc0, hk0⟩ := hR0
  have hk0' : ∀ a, (a < TUP + 1 ∨ TUP + 1 + x.np ≤ a) → M0 a = μ a := fun a ha => hk0 a ha
  ram_call (hLay M0 hk0' (fun i hi => by rw [hc0 i hi])) hdd using h16
  intro r M1 hR1
  obtain ⟨hseg1, hk1o, hk1p⟩ := hR1
  have hk1 : ∀ a < TUP + 1, M1 a = μ a := fun a ha => by
    rw [hk1o a (hc.lt_of_lt 1 2 ha)]; exact hk0 a (Or.inl ha)
  have hk1' : ∀ a, PARB ≤ a → M1 a = μ a := fun a ha => by
    rw [hk1p a ha]; exact hk0 a (Or.inr (by omega))
  ram_call (hRel M1 hk1 hseg1 hk1') hdd using h14, sr2lake4RelArgs
  intro r M2 hR2
  obtain ⟨-, hrel2, hk2, hk2'⟩ := hR2
  have hseg2 : Seg M2 LAY (sr2lakqLay lay) := fun i hi => by
    rw [hk2 _ (by omega)]; exact hseg1 i hi
  obtain ⟨g0, g1, g2, g18, g19⟩ := sr2lake8_seg_fields hseg2
  obtain ⟨g21, g22, g23, g24, g25, g26⟩ := sr2lakat4_seg_fields2 hseg2
  ram_set (H : ℤ) using hH
  ram_set (A0 : ℤ) using hfPB, hA0e
  have hPolyT : ∀ (loc : ℕ → ℤ) (μm : ℕ → ℤ), (∀ i < 5, loc i = loc0 i) →
      (sr2lkrwPolyE x.cT x.dT).Gives lim ⟨loc, μm⟩ (Tb : ℤ) := by
    intro loc μm hl
    have hh : ∀ i < 5, (⟨loc, μm⟩ : State).loc i = ((sr2lkrwPs N numR numI numJ w).getD i 0 : ℕ) := by
      intro i hi
      show loc i = _
      rw [hl i hi]
      interval_cases i <;> simp [h0, h1, h2, h3, h4]
    rw [← hbT]
    exact ⟨sr2lkrwPolyE_safe hh _ _ hWT, sr2lkrwPolyE_val hh _ _⟩
  ram_set_by (Tb : ℤ) (hPolyT _ _ (fun i hi =>
    RamLib.updOff_lt (RamLib.lt_add_of_lt _ (Nat.lt_trans hi (by decide))) _))
  ram_set (PBp : ℤ) using hPBp
  ram_set_by (bE : ℤ) (hPolyE _ _ (fun i hi =>
    RamLib.updOff_lt (RamLib.lt_add_of_lt _ (Nat.lt_trans hi (by decide))) _))
  ram_set (EDG : ℤ) using hfPB, hEDG
  ram_set (lay.dX : ℤ) using g1
  ram_set (lay.dZ : ℤ) using g2
  ram_set (lay.labS : ℤ) using g18
  ram_set (lay.labT : ℤ) using g19
  ram_set (lay.US : ℤ) using g21
  ram_set (lay.OS : ℤ) using g22
  ram_set (lay.FS : ℤ) using g23
  ram_set (lay.UT : ℤ) using g24
  ram_set (lay.OT : ℤ) using g25
  ram_set (lay.FT : ℤ) using g26
  ram_set ((lay.FT + lay.OT : ℕ) : ℤ) using hWB
  ram_set ((lay.FS + lay.OS : ℕ) : ℤ) using hWB
  have hW1 : ((17 ^ lay.dX + lay.dX + 20 : ℕ) : ℤ) ≤ lim.word := by
    rw [hpX]; have : pX + lay.dX + 20 ≤ WB := by omega
    exact le_trans (by exact_mod_cast this) hWn
  have hW2 : ((17 ^ lay.dZ + lay.dZ + 20 : ℕ) : ℤ) ≤ lim.word := by
    rw [hpZ]; have : pZ + lay.dZ + 20 ≤ WB := by omega
    exact le_trans (by exact_mod_cast this) hWn
  have hP1 := sr2lake6_p17 (lim := lim) (P := P) (dp := d + 1) (p := x.iP17) (iDiv := x.iDiv)
    (iPow := x.iPow) (iLog := x.iLog) hp17 hdiv hpow hlog (d := lay.dX) (PB := PBp) (μ := M2)
    hPS hsw hW1 (by omega)
  ram_call hP1 hdd
  intro r M3 hR3
  obtain ⟨hr3, hk3⟩ := hR3
  rw [hpX] at hr3
  subst hr3
  have hP2 := sr2lake6_p17 (lim := lim) (P := P) (dp := d + 1) (p := x.iP17) (iDiv := x.iDiv)
    (iPow := x.iPow) (iLog := x.iLog) hp17 hdiv hpow hlog (d := lay.dZ) (PB := PBp) (μ := M3)
    hPS hsw hW2 (by omega)
  ram_call hP2 hdd
  intro r M4 hR4
  obtain ⟨hr4, hk4⟩ := hR4
  rw [hpZ] at hr4
  subst hr4
  have hNTe : lay.labS * lay.labT * lay.labS * lay.labT * pX * pZ = NT := by
    rw [← hNT, ← hpX, ← hpZ]; rfl
  have hpXp : 0 < pX := by rw [← hpX]; positivity
  have hpZp : 0 < pZ := by rw [← hpZ]; positivity
  ram_set_by (NT : ℤ) (by
      rw [← hNTe]
      exact sr2lakat4_ntb_gives (lim := lim) (μm := M4) hlabS hlabT hpXp hpZp
        (i10 := 18 + x.m + 10) (i9 := 18 + x.m + 9) (i8 := 18 + x.m + 8)
        (i7 := 18 + x.m + 7) (by ram_loc) (by ram_loc) (by ram_loc) (by ram_loc)
        (by rw [hNTe]; exact le_trans (by exact_mod_cast (by omega : NT ≤ WB)) hWn))
  ram_set (((lay.UT + lay.OT + lay.FT : ℕ)) : ℤ) using hWB
  have hword1 : ((2 ^ (lay.UT + lay.OT + lay.FT) + (lay.UT + lay.OT + lay.FT) + 1 : ℕ) : ℤ) ≤ lim.word := by
    have h2 : 2 ^ (lay.UT + lay.OT + lay.FT) ≤ tW := by
      rw [← htW]; exact Nat.le_mul_of_pos_right _ hlabT
    have : 2 ^ (lay.UT + lay.OT + lay.FT) + (lay.UT + lay.OT + lay.FT) + 1 ≤ WB := by
      generalize 2 ^ (lay.UT + lay.OT + lay.FT) = t at h2 ⊢; omega
    exact le_trans (by exact_mod_cast this) hWn
  ram_call (paPow2_meets (d := d + 1) (p := x.iPow) hpow M4 hword1) hdd
  intro r M5 hR5
  obtain ⟨hr5, hM5⟩ := hR5
  subst hr5; subst M5
  ram_set_by (tW : ℤ) (by
      rw [← htW]
      exact sr2lakat4_mul2_gives (lim := lim) (μm := M4) (i := 18 + x.m + 27)
        (j := 18 + x.m + 9) (a := 2 ^ (lay.UT + lay.OT + lay.FT)) (b := lay.labT)
        (by ram_loc) (by ram_loc)
        (by rw [htW]; exact le_trans (by exact_mod_cast (by omega : tW ≤ WB)) hWn))
  ram_set (((lay.US + lay.OS + lay.FS : ℕ)) : ℤ) using hWB
  have hword2 : ((2 ^ (lay.US + lay.OS + lay.FS) + (lay.US + lay.OS + lay.FS) + 1 : ℕ) : ℤ) ≤ lim.word := by
    have h2 : 2 ^ (lay.US + lay.OS + lay.FS) ≤ sW := by
      rw [← hsW]; exact Nat.le_mul_of_pos_right _ hlabS
    have : 2 ^ (lay.US + lay.OS + lay.FS) + (lay.US + lay.OS + lay.FS) + 1 ≤ WB := by
      generalize 2 ^ (lay.US + lay.OS + lay.FS) = t at h2 ⊢; omega
    exact le_trans (by exact_mod_cast this) hWn
  ram_call (paPow2_meets (d := d + 1) (p := x.iPow) hpow M4 hword2) hdd
  intro r M6 hR6
  obtain ⟨hr6, hM6⟩ := hR6
  subst hr6; subst M6
  ram_set_by (sW : ℤ) (by
      rw [← hsW]
      exact sr2lakat4_mul2_gives (lim := lim) (μm := M4) (i := 18 + x.m + 28)
        (j := 18 + x.m + 10) (a := 2 ^ (lay.US + lay.OS + lay.FS)) (b := lay.labS)
        (by ram_loc) (by ram_loc)
        (by rw [hsW]; exact le_trans (by exact_mod_cast (by omega : sW ≤ WB)) hWn))
  have hq1 : numR / tW ≤ numR := Nat.div_le_self _ _
  have hq2 : nP / sW ≤ nP := Nat.div_le_self _ _
  have hq3 : numJ / nP ≤ numJ := Nat.div_le_self _ _
  have hUT2 : 2 ^ lay.UT ≤ tW := by
    rw [← htW]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.le_mul_of_pos_right _ hlabT)
  have hUS2 : 2 ^ lay.US ≤ sW := by
    rw [← hsW]
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.le_mul_of_pos_right _ hlabS)
  have htW1 : 1 ≤ tW := by rw [← htW]; exact Nat.mul_pos (by positivity) hlabT
  have hsW1 : 1 ≤ sW := by rw [← hsW]; exact Nat.mul_pos (by positivity) hlabS
  rw [hu1] at hUT2
  rw [hu2] at hUS2
  have hwU1 : ((2 ^ lay.UT + lay.UT + 1 : ℕ) : ℤ) ≤ lim.word := by
    rw [hu1]
    have : u1 + lay.UT + 1 ≤ WB := by omega
    exact le_trans (by exact_mod_cast this) hWn
  have hwU2 : ((2 ^ lay.US + lay.US + 1 : ℕ) : ℤ) ≤ lim.word := by
    rw [hu2]
    have : u2 + lay.US + 1 ≤ WB := by omega
    exact le_trans (by exact_mod_cast this) hWn
  ram_call (paPow2_meets (d := d + 1) (p := x.iPow) hpow M4 hwU1) hdd
  intro r M10 hR10
  obtain ⟨hr10, hM10⟩ := hR10
  subst hr10; subst M10
  have hwD1 : ((numR + tW + 1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : numR + tW + 1 ≤ WB)) hWn
  ram_call (srDivNat_meets (d := d + 1) (p := x.iDiv) (a := numR) (b := tW) (μ := M4) hdiv htW1 hwD1) hdd using h1
  intro r M11 hR11
  obtain ⟨hM11, hr11⟩ := hR11
  subst hr11; subst M11
  obtain ⟨q1, hq1e⟩ : ∃ q, numR / tW = q := ⟨_, rfl⟩
  rw [hq1e] at hq1
  ram_set (((q1 + 1 : ℕ)) : ℤ) using hq1e
  ram_call (paPow2_meets (d := d + 1) (p := x.iPow) hpow M4 hwU2) hdd
  intro r M12 hR12
  obtain ⟨hr12, hM12⟩ := hR12
  subst hr12; subst M12
  have hwD2 : ((nP + sW + 1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : nP + sW + 1 ≤ WB)) hWn
  ram_call (srDivNat_meets (d := d + 1) (p := x.iDiv) (a := nP) (b := sW) (μ := M4) hdiv hsW1 hwD2) hdd using h11
  intro r M13 hR13
  obtain ⟨hM13, hr13⟩ := hR13
  subst hr13; subst M13
  obtain ⟨q2, hq2e⟩ : ∃ q, nP / sW = q := ⟨_, rfl⟩
  rw [hq2e] at hq2
  ram_set (((q2 + 1 : ℕ)) : ℤ) using hq2e
  have hwD3 : ((numJ + nP + 1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : numJ + nP + 1 ≤ WB)) hWn
  ram_call (srDivNat_meets (d := d + 1) (p := x.iDiv) (a := numJ) (b := nP) (μ := M4) hdiv hnP hwD3) hdd using h3, h11
  intro r M14 hR14
  obtain ⟨hM14, hr14⟩ := hR14
  subst hr14; subst M14
  obtain ⟨q3, hq3e⟩ : ∃ q, numJ / nP = q := ⟨_, rfl⟩
  rw [hq3e] at hq3
  ram_set (((q3 + 1 : ℕ)) : ℤ) using hq3e
  have hM4a : ∀ a < TUP, M4 a = μ a := fun a ha => by
    rw [hk4 a (hc.lt_of_lt 0 9 ha), hk3 a (hc.lt_of_lt 0 9 ha), hk2 a (hc.lt_of_lt 0 3 ha),
      hk1 a (hc.lt_of_lt 0 1 ha)]
  have hM4b : ∀ i < x.np, M4 (PARB + i) = μ (PARB + i) := fun i hi => by
    rw [hk4 _ (hc.lt_of_lt 7 9 (Nat.add_lt_add_left hi _)), hk3 _ (hc.lt_of_lt 7 9 (Nat.add_lt_add_left hi _)),
      hk2' _ (Nat.le_add_right _ _), hk1' _ (Nat.le_add_right _ _)]
  have hesL : ∀ (loc : ℕ → ℤ), (∀ i < x.m, loc (17 + i) = loc0 (17 + i)) →
      ((List.range x.m).map fun i => (v (17 + i) : Expr)).map
        (fun e => e.val (⟨loc, M4⟩ : State)) = es.map (fun e : ℕ => (e : ℤ)) := by
    intro loc hl
    refine sr2lake8_es_args x.m es hm ⟨loc, M4⟩ (fun i hi => ?_)
    show loc (17 + i) = _
    rw [hl i hi, hfes i hi]
  ram_apply RamLib.Ends.offCall _ (hEd M4 hM4a hM4b) hdd
  · refine ⟨?_, ?_⟩
    · intro e he
      simp only [sr2lakat4bEdArgs, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
        List.not_mem_nil, or_false] at he
      rcases he with ((⟨i, -, rfl⟩ | rfl | rfl) | ⟨i, -, rfl⟩) | rfl <;> trivial
    · simp only [sr2lakat4bEdArgs, List.map_append]
      rw [hesL _ (fun i hi => RamLib.updOff_lt (by omega) _)]
      simp (disch := ram_disch_lite) [List.range_succ, sr2lcArgs, sr2stCsrArgs, Expr.val,
        RamLib.updOff_off, RamLib.updOff_lt, RamLib.reduceOffGet, h0, h1, h2, h3, h4, h5, h6, h7,
        h8, h9, h10, h11, h12, h13, h14, h16, hfPB] <;> omega
  intro r M7 hR7
  obtain ⟨CLS, END, hr7, hCLS, hEC, hCE, hEP, hRE7, hk7⟩ := hR7
  ram_apply RamLib.Ends.offSetLast _ (CLS : ℤ)
  · ram_side [h16, hCLS]
  have hM42 : ∀ a < PBp, M4 a = M2 a := fun a ha => by rw [hk4 a ha, hk3 a ha]
  have hM72 : ∀ a < EDG, a ≠ TUP → M7 a = M2 a := fun a ha hne => by
    rw [hk7 a ha hne, hM42 a (hc.lt_of_lt 5 9 ha)]
  have hM7μ : ∀ a < TUP, M7 a = μ a := fun a ha => by
    rw [hM72 a (hc.lt_of_lt 0 5 ha) (Nat.ne_of_lt ha), hk2 a (hc.lt_of_lt 0 3 ha),
      hk1 a (hc.lt_of_lt 0 1 ha)]
  obtain ⟨hr1, hr2⟩ := hrel2
  refine ⟨fun i hi => RamLib.updOff_lt hi _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨CLS, END, ?_, hCLS, hEC, hCE, hEP, hRE7⟩, ?_, ⟨?_, ?_⟩, hM7μ⟩
  · ram_loc
  · ram_loc
  · ram_loc
  · ram_loc
  · ram_loc
  · ram_loc
  · simp only [RamLib.updOff_off, RamLib.reduceOffGet, hNT]
  · simp only [RamLib.updOff_off, RamLib.reduceOffGet, hpZ]
  · simp only [RamLib.updOff_off, RamLib.reduceOffGet, hpX]
  · ram_loc
  · ram_loc
  · ram_loc
  · ram_loc
  · simp only [RamLib.updOff_off, RamLib.reduceOffGet, htW]
  · simp only [RamLib.updOff_off, RamLib.reduceOffGet, hsW]
  · ram_loc
  · ram_loc
  · ram_loc
  · ram_loc
  · ram_loc
  · ram_loc
  · ram_loc
  · ram_loc
  · ram_loc
  · ram_loc
  · simp only [RamLib.updOff_off, RamLib.reduceOffGet, htW, hq1e]
  · ram_loc
  · simp only [RamLib.updOff_off, RamLib.reduceOffGet, hsW, hq2e]
  · simp only [RamLib.updOff_off, RamLib.reduceOffGet, hq3e]
  · ram_loc
  · intro i hi
    show M7 (LAY + i) = _
    rw [hM72 _ (by omega) (by omega)]
    exact hseg2 i hi
  · intro c hc k hk
    show M7 (O + c * sr2lake4WT lay + k) = _
    have := sr2lakat4_addr_lt (REL := O) (n := sr2lagNTb lay) (WT := sr2lake4WT lay) hc hk
    rw [hM72 _ (by unfold sr2lake4RelEnd at hRELe; omega) (by omega)]
    exact hr1 c hc k hk
  · intro k hk
    show M7 (O + sr2lagNTb lay * sr2lake4WT lay + k) = _
    rw [hM72 _ (by unfold sr2lake4RelEnd at hRELe; omega) (by omega)]
    exact hr2 k hk
  ram_time [sr2lkrwPolyE_cost, List.map_append, List.sum_append, sr2lake8_es_cost,
    sr2lakat4bEdArgs, sr2lakat4_cr15, sr2lakat4_crm, List.map_map]

end APSPResearch.Modular.SharedRows

end
end

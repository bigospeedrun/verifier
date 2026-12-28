module

public import Submission.M145
public import Submission.M153
public import Submission.M157
public import Submission.M159
public meta import Submission.M3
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
# ASM bucket L, B0/B3: `WP2_main` with the Ed edge-listing post exported (`ModSr2LayNestedKindRamTuAsASMLc`)

Prefix `sr2lnkrtTuAsASML`. Agent L. A verbatim copy of `sr2lnkrtTuAsWP2_main` whose conclusion carries one more conjunct, the Ed post `Sr2lcEdgesLoc`
for the loaded memory (`hXall` source: `Sr2lcEdgesAt` gives `lst`, `lst.toFinset = sr2lcEdges`, `μ EDG = lst.length`, cells `EDG+1+5q`); `END` with `CLS <= END <= EDG + bnd_ed`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 4000000 in
/-- **The loader run and the loaded-header facts.** -/
theorem sr2lnkrtTuAsASML_main {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
    (nc : ℕ) (hnc : 0 < nc) (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 < η) {nX : ℕ} {ssX : List Sr2lvkdrLS}
    (hX : Sr2lnkrbXOk L.nb nX ssX) {Q : Program} {iE cE dE cT dT : ℕ} {needE : List ℕ → Need}
    {Ted : ℕ → List ℕ → ℕ} {N0E : ℕ}
    (hEdC : Sr2lnkraEdC S L hk hL nc om η Q iE (sr2lnkrmNp L.nb nX) cE dE (sr2lnkraPar L nc η nX ssX) needE Ted N0E)
    (hcE : cE + 1 ≤ cT) (hdE : dE + 1 ≤ dT)
    (lim : Limits) (d N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (μ0 : ℕ → ℤ) (csr : SrListCsr inst μ0) (π : Fin numJ → Fin nP) (POOL SLOTS FR PH TUP : ℕ)
    (φ : Fin (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).rad)
    (hN0 : N0E ≤ N) (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N)
    (hPre : Sr2lcPre S η N es inst μ0 csr lim π POOL SLOTS TUP)
    (hpe : (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤
      (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).peB)
    (hdig : Sr2lcDigitsAt μ0 FR (sr2lcDigits φ))
    (hFR : FR + (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ TUP)
    (hSeg : Seg μ0 (TUP + sr2lkrwBnd cT dT (sr2lkrwPs N numR numI numJ w)) (sr2lnkraPar L nc η nX ssX N es))
    (hOkE : (needE (sr2lkrwPs N numR numI numJ w)).Ok lim
      (TUP + sr2lkrwBnd cT dT (sr2lkrwPs N numR numI numJ w) + sr2lnkrmNp L.nb nX) (d + 1))
    (c sb : ℕ) (hc : 18 + es.length ≤ c) (hsb : c + 170 ≤ sb)
    (q : Sr2lnkrtTuAsTDQTIn) (hq : sr2lnkrtTuAsWP2Qc csr PH q) (hnJw : (numJ : ℤ) + 1 ≤ lim.word)
    (jFR jPOOL jPB : ℕ) (hjF : jFR = 14) (hjO : jPOOL = 12) (hjB : jPB = 17 + es.length) :
    ∃ (r : ℤ) (μ' : ℕ → ℤ) (CLS nE nT : ℕ),
      Ends lim Q d (sr2lnkrtTuAsTP16Ld c iE es.length (sr2lnkrmNp L.nb nX) cE dE sb)
        ⟨frame (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (PH : ℤ), (TUP : ℤ)] ++
          es.map (fun e : ℕ => (e : ℤ)) ++ [((TUP + sr2lkrwBnd cT dT (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ)]), μ0⟩
        (sr2lnkrtTuAsTP16Time c es.length (sr2lnkrmNp L.nb nX) cE dE sb (Ted N es))
        (fun σ => σ = ⟨sr2lnkrtTuAsTP16Fin c es.length (sr2lnkrmNp L.nb nX)
            (sr2lkrwBnd cE dE (sr2lkrwPs N numR numI numJ w)) sb
            (frame (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (PH : ℤ), (TUP : ℤ)] ++
              es.map (fun e : ℕ => (e : ℤ)) ++
              [((TUP + sr2lkrwBnd cT dT (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ)])) r,
          sr2lnkrtTuAsTP16Mem (TUP + sr2lkrwBnd cT dT (sr2lkrwPs N numR numI numJ w)) (sr2lnkrmNp L.nb nX) μ0 μ'⟩) ∧
      Sr2lnkrtTuAsWP2Hdr hk hL nc om η N es lim inst μ0 csr π φ nX c (sr2lnkrmM L.nb)
        (TUP + sr2lkrwBnd cT dT (sr2lkrwPs N numR numI numJ w))
        (TUP + sr2lkrwBnd cT dT (sr2lkrwPs N numR numI numJ w) + sr2lnkrmNp L.nb nX)
        (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc
        ((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es))
        ((sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es))
        ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es))
        ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es))
        ((sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es))
        (TUP + sr2lkrwBnd cT dT (sr2lkrwPs N numR numI numJ w) - sr2lkrwBnd cE dE (sr2lkrwPs N numR numI numJ w))
        nE CLS nT TUP FR POOL PH (TUP + sr2lkrwBnd cT dT (sr2lkrwPs N numR numI numJ w)) jFR jPOOL jPB
        (sr2lkrwBnd cT dT (sr2lkrwPs N numR numI numJ w)) (sr2lkrwBnd cE dE (sr2lkrwPs N numR numI numJ w)) q
        (sr2lnkrtTuAsTP16Fin c es.length (sr2lnkrmNp L.nb nX) (sr2lkrwBnd cE dE (sr2lkrwPs N numR numI numJ w)) sb
          (frame (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (PH : ℤ), (TUP : ℤ)] ++
            es.map (fun e : ℕ => (e : ℤ)) ++
            [((TUP + sr2lkrwBnd cT dT (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ)])) r)
        (sr2lnkrtTuAsTP16Mem (TUP + sr2lkrwBnd cT dT (sr2lkrwPs N numR numI numJ w)) (sr2lnkrmNp L.nb nX) μ0 μ') ∧
      ∃ END : ℕ, CLS ≤ END ∧ END ≤ (TUP + sr2lkrwBnd cT dT (sr2lkrwPs N numR numI numJ w) - sr2lkrwBnd cE dE (sr2lkrwPs N numR numI numJ w)) + sr2lkrwBnd cE dE (sr2lkrwPs N numR numI numJ w) ∧
        Sr2lcEdgesLoc (sr2lnkrtTuAsTP16Mem (TUP + sr2lkrwBnd cT dT (sr2lkrwPs N numR numI numJ w)) (sr2lnkrmNp L.nb nX) μ0 μ')
          (TUP + sr2lkrwBnd cT dT (sr2lkrwPs N numR numI numJ w) - sr2lkrwBnd cE dE (sr2lkrwPs N numR numI numJ w)) CLS L.nb END inst
          ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
          ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).frame φ)
          ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).etup φ)
          (((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0).map fun c => (c.pop, c.sig)) := by
  have hdom := hPre.dom
  have hA := sr2lkrw_args_len csr N nP POOL SLOTS
  have hes : (es.map (fun e : ℕ => (e : ℤ))).length = es.length := by simp
  obtain ⟨n1, n2, n3, n4, n5⟩ := sr2lnkrtTuAsTP16_nums (nd := needE (sr2lkrwPs N numR numI numJ w)) (TUP := TUP)
    (np := sr2lnkrmNp L.nb nX) (cE := cE) (dE := dE) (c := cT) (d := dT) (dd := d) (ps := sr2lkrwPs N numR numI numJ w)
    hcE hdE hOkE
  have hEd := sr2lnkrtTuAsTP16_hEd_of hEdC hcE (by omega : dE ≤ dT) lim (d + 1) N es numR numI numJ w nP inst μ0 csr π
    POOL SLOTS FR TUP φ hN0 hPre hpe hdig hFR hSeg hOkE
    (TUP + sr2lkrwBnd cT dT (sr2lkrwPs N numR numI numJ w) - sr2lkrwBnd cE dE (sr2lkrwPs N numR numI numJ w))
    (TUP + sr2lkrwBnd cT dT (sr2lkrwPs N numR numI numJ w) - sr2lkrwBnd cE dE (sr2lkrwPs N numR numI numJ w) - 1)
    rfl rfl (fun A h => h)
  have hge := sr2lnkrtTuAsTP16_bnd_ge cE dE cT dT (sr2lkrwPs N numR numI numJ w) hcE (by omega)
  generalize hps : sr2lkrwPs N numR numI numJ w = ps at *
  generalize hbT : sr2lkrwBnd cT dT ps = bT at *
  generalize hbE : sr2lkrwBnd cE dE ps = bE at *
  generalize hnp : sr2lnkrmNp L.nb nX = np at *
  have hnpge : sr2lnkrmM L.nb + 32 + L.nb ≤ np := by
    rw [← hnp]; simp only [sr2lnkrmNp, sr2lnkrmX, sr2lnkrmM]; omega
  obtain ⟨fA, f14, f15, f16, fJ, fz⟩ := sr2lnkrtTuAsWP2_frame_args (sr2lcArgs csr N nP POOL SLOTS) hA (FR : ℤ) (PH : ℤ)
    (TUP : ℤ) (es.map (fun e : ℕ => (e : ℤ))) es.length hes ((TUP + bT : ℕ) : ℤ)
  have hjL : (((TUP + bT : ℕ) : ℤ)).toNat = TUP + bT := Int.toNat_natCast _
  have hvals := sr2lnkrtTuAsTP16_hvals c es.length np bE (by omega) (sr2lcArgs csr N nP POOL SLOTS) hA (FR : ℤ) (PH : ℤ)
    (TUP : ℤ) (es.map (fun e : ℕ => (e : ℤ))) hes ((TUP + bT : ℕ) : ℤ)
  have hld := sr2lnkrtTuAsTP16_hld (lim := lim) (P' := Q) (d := d) (μ0 := μ0)
    (args := sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (PH : ℤ), (TUP : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ)) ++
      [((TUP + bT : ℕ) : ℤ)]) (Ted := Ted N es) c iE es.length np cE dE sb ps (by omega) (by omega)
    (fun i hi => by
      rw [fA i (by omega), ← hps]
      interval_cases i <;> simp [sr2lcArgs])
    (by rw [fJ]; positivity)
    (by rw [fJ, hjL]; omega)
    n3
    (by rw [fJ, hjL]; omega)
    n5
    n4
    (by
      simp only [hbE]
      rw [hvals]
      have e1 : ((TUP + bT - bE - 1 : ℕ) : ℤ) = ((TUP + bT : ℕ) : ℤ) - bE - 1 := by omega
      have e2 : ((TUP + bT - bE : ℕ) : ℤ) = ((TUP + bT : ℕ) : ℤ) - bE := by omega
      rw [e1, e2])
    hEd
  obtain ⟨r, μ', hR, hEnds⟩ := hld
  obtain ⟨CLS, END, -, hOUT, hEC, hCE, hEND, hLoc, hbelow⟩ := hR
  rw [fJ, hjL, hbE] at hEnds
  obtain ⟨hEL, hCL, hEc, hCc⟩ := sr2lnkrtTuAsWP2_edges hLoc hEC
  have hloc := sr2lnkrtTuAsWP2_loc c es.length np bE sb hc hsb (sr2lcArgs csr N nP POOL SLOTS) hA (FR : ℤ) (PH : ℤ)
    (TUP : ℤ) (es.map (fun e : ℕ => (e : ℤ))) hes ((TUP + bT : ℕ) : ℤ) r
  obtain ⟨l0, l1, l2, l3, l19, l20, l23, l24, l125, l126, l127, l128, l129, l130, l131, l132, l162, l14, l12, lJ, lz⟩ := hloc
  obtain ⟨hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12⟩ := hq
  have hpar := sr2lnkrtTuAsWP2_par hk hL nc om hη hX hdom hSeg
  obtain ⟨p2, p3, p9, p11, p14, ppa, pks⟩ := hpar
  have hMin : ∀ a, TUP + bT ≤ a → a < TUP + bT + np → sr2lnkrtTuAsTP16Mem (TUP + bT) np μ0 μ' a = μ0 a :=
    fun a h1 h2 => sr2lnkrtTuAsWP2_mem_in ⟨h1, h2⟩
  have hMout : ∀ a, a < TUP + bT → sr2lnkrtTuAsTP16Mem (TUP + bT) np μ0 μ' a = μ' a :=
    fun a h1 => sr2lnkrtTuAsWP2_mem_out (by omega)
  have hA' : ∀ i < 14, (sr2lcArgs csr N nP POOL SLOTS).getD i 0 = (sr2lcArgs csr N nP POOL SLOTS).getD i 0 := fun _ _ => rfl
  have a0 : (sr2lcArgs csr N nP POOL SLOTS).getD 0 0 = (N : ℤ) := by simp [sr2lcArgs]
  have a1 : (sr2lcArgs csr N nP POOL SLOTS).getD 1 0 = (numR : ℤ) := by simp [sr2lcArgs]
  have a2 : (sr2lcArgs csr N nP POOL SLOTS).getD 2 0 = (numI : ℤ) := by simp [sr2lcArgs]
  have a3 : (sr2lcArgs csr N nP POOL SLOTS).getD 3 0 = (numJ : ℤ) := by simp [sr2lcArgs]
  have a5 : (sr2lcArgs csr N nP POOL SLOTS).getD 5 0 = (csr.T_TAB : ℤ) := by simp [sr2lcArgs, sr2stCsrArgs]
  have a6 : (sr2lcArgs csr N nP POOL SLOTS).getD 6 0 = (csr.E_OFF : ℤ) := by simp [sr2lcArgs, sr2stCsrArgs]
  have a7 : (sr2lcArgs csr N nP POOL SLOTS).getD 7 0 = (csr.E_I : ℤ) := by simp [sr2lcArgs, sr2stCsrArgs]
  have a8 : (sr2lcArgs csr N nP POOL SLOTS).getD 8 0 = (csr.E_D : ℤ) := by simp [sr2lcArgs, sr2stCsrArgs]
  have a9 : (sr2lcArgs csr N nP POOL SLOTS).getD 9 0 = (csr.L_OFF : ℤ) := by simp [sr2lcArgs, sr2stCsrArgs]
  have a10 : (sr2lcArgs csr N nP POOL SLOTS).getD 10 0 = (csr.L_VAL : ℤ) := by simp [sr2lcArgs, sr2stCsrArgs]
  have a11 : (sr2lcArgs csr N nP POOL SLOTS).getD 11 0 = (nP : ℤ) := by simp [sr2lcArgs, sr2stCsrArgs]
  have a12 : (sr2lcArgs csr N nP POOL SLOTS).getD 12 0 = (POOL : ℤ) := by simp [sr2lcArgs, sr2stCsrArgs]
  rw [a0] at l24
  rw [a3] at l1
  rw [a11] at l2
  rw [a12] at l12
  rw [a1] at l125
  rw [a5] at l126
  rw [a6] at l127
  rw [a7] at l128
  rw [a8] at l129
  rw [a9] at l130
  rw [a10] at l131
  rw [a2] at l162
  refine ⟨r, μ', CLS, (sr2lcEdges inst ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
    ((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).frame φ)).card,
    (((sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0).map
      fun c => (c.pop, c.sig)).length, hEnds, ?_,
    END, hCE, (by omega), fun μ'' hag => hLoc μ'' (fun a h1 h2 => (hag a h1 h2).trans (hMout a (by omega)))⟩
  have hqEO : q.EO + q.numR = csr.E_OFF + numR := by rw [hq1, hq4]
  have hqLO : q.LO + q.numRJ = csr.L_OFF + numR * numJ := by
    simp only [Sr2lnkrtTuAsTDQTIn.numRJ]; rw [hq1, hq2, hq7]
  have hb1 : csr.E_OFF + numR < TUP :=
    hPre.room.below _ (Or.inr (Or.inl ⟨by omega, by omega⟩))
  have hb2 : csr.L_OFF + numR * numJ < TUP :=
    hPre.room.below _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
  have hv1 : μ0 (csr.E_OFF + numR) = (csr.eOff numR : ℤ) := csr.heOff_mem numR le_rfl
  have hv2 : μ0 (csr.L_OFF + numR * numJ) = (csr.lOff (numR * numJ) : ℤ) := csr.hlOff_mem _ le_rfl
  have hbm : ∀ a, a < TUP → sr2lnkrtTuAsTP16Mem (TUP + bT) np μ0 μ' a = μ0 a := fun a ha => by
    rw [hMout a (by omega)]; exact hbelow a (by omega) (by omega)
  have hQT : ∀ k, sr2lnkrtTuAsTDQTVals q k = sr2lnkrtTuAsTDQTVals q k := fun _ => rfl
  exact
  { hM := rfl, hPP := rfl, hPBt := rfl, hEDGe := by omega, hbE := by omega, hScr := hnp.symm ▸ rfl
    ht := rfl, hKc := rfl, hnTg := rfl, hnF := rfl, hnB := rfl, hPA := rfl, hPV := rfl, hnE := rfl, hnT := rfl
    h2 := by rw [hMin _ (by omega) (by omega), p2]
    h3 := by rw [hMin _ (by omega) (by omega), p3]
    h9 := by rw [hMin _ (by omega) (by omega), p9]
    h11 := by rw [hMin _ (by omega) (by omega), p11]
    h14 := by rw [hMin _ (by omega) (by omega), p14]
    hpa := by rw [hMin _ (by omega) (by omega), ppa]
    hks := fun g hg => by rw [hMin _ (by omega) (by omega), pks g hg]
    hksle := fun g hg => (sr2lnkreΓ hk hL nc om η N es).ks_le g
    hKc0 := sr2lnkre_Kc_pos hk hL nc hnc om hη.le hN hdom
    hE := by rw [hMout _ (by omega), hEc]
    hC := by rw [hMout _ (by omega)]; exact hOUT
    hT := by rw [hMout _ (by omega), hCc]
    h1 := by omega
    hCLSge := hEC
    hCLSlt := by omega
    hEDGlt := by omega
    hmem := fun a ha hne => by rw [hMout _ (by omega)]; exact hbelow a ha hne
    hmemP := fun a h1 h2 => hMin a h1 h2
    hMt1 := by
      rw [hqEO, hqLO, hbm _ hb1, hbm _ hb2, hv1, hv2, hq11, hq12]; exact ⟨rfl, rfl⟩
    hEO := by rw [hqEO, hqLO]; exact ⟨hb1, hb2⟩
    hnF1 := sr2lnkre_nF_pos hk hL nc om η N es _
    hnP1 := hPre.pool.2.2.2.1
    hPA1 := sr2lnkre_PA_pos hk hL nc om η N es _
    hnI := by rw [hq2]; exact hnJw
    hin := by
      intro i hi
      interval_cases i
      · simpa [sr2lnkrtTuAsTDPRdVals] using l0
      · simpa [sr2lnkrtTuAsTDPRdVals] using l1
      · simpa [sr2lnkrtTuAsTDPRdVals] using l2
      · simpa [sr2lnkrtTuAsTDPRdVals] using l3
    hin0 := by
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [sr2lnkrtTuAsTDQTVals, hq1] using l125
      · simpa [sr2lnkrtTuAsTDQTVals, hq3] using l126
      · simpa [sr2lnkrtTuAsTDQTVals, hq4] using l127
      · simpa [sr2lnkrtTuAsTDQTVals, hq5] using l128
      · simpa [sr2lnkrtTuAsTDQTVals, hq6] using l129
      · simpa [sr2lnkrtTuAsTDQTVals, hq7] using l130
      · simpa [sr2lnkrtTuAsTDQTVals, hq8] using l131
      · simpa [sr2lnkrtTuAsTDQTVals, hq9] using l132
      · simpa [sr2lnkrtTuAsTDQTVals, hq10] using l162
    hzS := by
      intro i hi hn
      refine lz _ (by omega) (by omega) ?_
      simp only [sr2lnkrtTuAsWP2Spec, List.mem_cons, List.not_mem_nil, or_false, not_or]
      omega
    hzI := by
      intro x h1 h2 hx
      refine lz _ (by omega) (by omega) ?_
      have := hx 125 (by simp); have := hx 126 (by simp); have := hx 127 (by simp); have := hx 128 (by simp)
      have := hx 129 (by simp); have := hx 130 (by simp); have := hx 131 (by simp); have := hx 132 (by simp)
      have := hx 162 (by simp)
      simp only [sr2lnkrtTuAsWP2Spec, List.mem_cons, List.not_mem_nil, or_false, not_or]
      omega
    hlE := by rw [l19]; omega
    hlU := l23
    hlN := l24
    hFRv := by rw [hjF]; exact l14
    hPOv := by rw [hjO]; exact l12
    hPBv := by rw [hjB]; exact lJ }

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
# ASM bucket L, B0: the loader (`ModSr2LayNestedKindRamTuAsASMLb`)

Prefix `sr2lnkrtTuAsASML`. Agent L.
* `_hed1`: `(WP4Need needE s k ps).Ok lim A dp -> (needE ps).Ok lim A (dp+1)` (the `hOkE` of `WP2_main`; `polyBound >= 1`).
* `_numJ`: `numJ + 1 <= lim.word` from `(WP4e pkgNeed).Ok` (`hnJw`).
* `_edAt`: the Ed placement `Sr2lnkraAt Q nl hb (hb+1) Eb HE` from `hAt` in `TP17H` form (`WP1_place`).
* `sr2lnkrtTuAsASML_B0`: the loader run + header facts (`WP2_main` instantiated at the run: `cE dE := QE.c0 η, QE.d0 η`, `c := WP1c ne`, `sb := WP1sb ne`,
  `jFR jPOOL jPB := WP1jFR, WP1jPOOL, WP1jPB ne`); conclusion `∃ r μ' CLS nE nT, Ends .. (WP1cLd ..) .. ∧ Hdr ..` (the `hld`/`loc`/`μ1` of `WP1cRes` and the B3 header facts).
  The caller supplies `q` with `hq : WP2Qc csr PH q` (`WP2_Qc_of` for `q := TP17q ..`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsASML_hed1 {needE : List ℕ → Need} {s k : ℕ} {ps : List ℕ} {lim : Limits} {A dp : ℕ}
    (h : (sr2lnkrtTuAsWP4Need needE s k ps).Ok lim A dp) : (needE ps).Ok lim A (dp + 1) := by
  have h1 : 1 ≤ polyBound s k ps := Light.one_le_polyBound s k ps
  refine h.mono (r' := needE ps) (by simp [sr2lnkrtTuAsWP4Need, sr2lnkraAdd]) (by simp [sr2lnkrtTuAsWP4Need, sr2lnkraAdd]) ?_
  simp only [sr2lnkrtTuAsWP4Need, sr2lnkraAdd, sr2lnkrtTuAsWP4Own]
  omega

theorem sr2lnkrtTuAsASML_edAt {Q : Program} {nl i hb : ℕ} {body Eb pdivB ppvB : Stmt} {HE : List Stmt}
    {sp : Sr2lnkrtTuAsHSpec}
    (hAt : Sr2lnkraAt Q nl i hb body (sr2lnkrtTuAsTP17H Eb HE sp hb pdivB ppvB)) :
    Sr2lnkraAt Q nl hb (hb + 1) Eb HE :=
  (sr2lnkrtTuAsWP1_place hAt).2.2.2.2.1

theorem sr2lnkrtTuAsASML_numJ_le (s k N numR numI numJ w : ℕ) (hk : 1 ≤ k) :
    numJ + 1 ≤ polyBound s k (sr2lkrwPs N numR numI numJ w) := by
  unfold polyBound
  simp only [sr2lkrwPs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  set P := (N + 1) * ((numR + 1) * ((numI + 1) * ((numJ + 1) * ((2 ^ w + 1) * 1)))) with hP
  have h1 : numJ + 1 ≤ P := by
    have e : P = (numJ + 1) * ((N + 1) * (numR + 1) * (numI + 1) * (2 ^ w + 1)) := by rw [hP]; ring
    rw [e]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have h2 : P ≤ P ^ k := by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ k := Nat.pow_le_pow_right (by positivity) hk
  have h3 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  calc numJ + 1 ≤ P ^ k := h1.trans h2
    _ ≤ 2 ^ s * P ^ k := Nat.le_mul_of_pos_left _ h3

theorem sr2lnkrtTuAsASML_hnJw {L : Sr2LaySpec} {nc : ℕ} {η : ℚ} {needE : List ℕ → Need} {lim : Limits} {A dp N numR numI numJ w : ℕ}
    (h : (sr2lnkrtTuAsWP4Need needE (sr2lnkrtTuAsWP4eS L nc η) (sr2lnkrtTuAsWP4eK L nc η)
      (sr2lkrwPs N numR numI numJ w)).Ok lim A dp) : (numJ : ℤ) + 1 ≤ lim.word := by
  have hk := sr2lnkrtTuAsWP4e_hk L nc η
  have hY : 1 ≤ sr2lnkrtTuAsWP4eKY L nc η := by unfold sr2lnkrtTuAsWP4eKY; omega
  obtain ⟨hw, -⟩ := sr2lnkrtTuAsWP4_ok_own h
  have := sr2lnkrtTuAsASML_numJ_le (sr2lnkrtTuAsWP4eS L nc η) (sr2lnkrtTuAsWP4eK L nc η) N numR numI numJ w (by omega)
  have h2 : ((numJ + 1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast this) hw
  push_cast at h2; exact h2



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
# WP1d: the program theorem (`ModSr2LayNestedKindRamTuAsWP1db`)

Prefix `sr2lnkrtTuAsWP1d`. See `ModSr2LayNestedKindRamTuAsWP1da` for the statements.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

def sr2lnkrtTuAsWP1d_program {numR numJ nPv : ℕ} {lim : Limits} {P : Program} {D B0 E pS pG nl i hb : ℕ}
    {body Eb pdivB ppvB : Stmt} {HE : List Stmt} {sp : Sr2lnkrtTuAsHSpec} {h : Sr2lnkrtTuHv}
    {pl : Sr2lnkrtTuTLPl numR numJ nPv} {par : Sr2lnkrtTuAsWP1dPar}
    (hAt : Sr2lnkraAt P nl i hb body (sr2lnkrtTuAsTP17H Eb HE sp hb pdivB ppvB))
    (hnl : sp.nl = nl)
    (hsh : sp.tail.map (·.sh) = sr2lnkrtTuAsWP1dShs par)
    (tie : Sr2lnkrtTuAsWP1dTie pl par) (pt : Sr2lnkrtTuAsWP1dPTies pl (hb + 1 + HE.length))
    (hpS : pS = sr2lnkrtTuAsNU1P (hb + 1 + HE.length) 26) (hpG : pG = sr2lnkrtTuAsNU1P (hb + 1 + HE.length) 32)
    (R : Sr2lnkrtTuAsWP1dRes lim D B0 E h pl par) :
    Sr2lnkrtTuAsWP1dProg lim P D B0 E pS pG pl := by
  obtain ⟨hl1, hl2, hl3, -, -, hP, -⟩ := sr2lnkrtTuAsWP1_place hAt
  have hlib : Sr2lnkrtTuAsHLib P sp.nl := by rw [hnl]; exact ⟨hl1, hl2, hl3⟩
  have b : ∀ (j : ℕ) {sh : Sr2lnkrtTuAsHSh}, (sr2lnkrtTuAsWP1dShs par)[j]? = some sh →
      ∀ k < sr2lnkrtTuAsHSz sh, P[sr2lnkrtTuAsNU1P (hb + 1 + HE.length) j + k]? =
        (sr2lnkrtTuAsHBlk sp.nl sh (sr2lnkrtTuAsNU1P (hb + 1 + HE.length) j))[k]? :=
    fun j sh hj => sr2lnkrtTuAsWP1d_blk_at hP hsh (sr2lnkrtTuAsWP1dShs_sz par) j hj
  have hd : ∀ (j : ℕ) {sh : Sr2lnkrtTuAsHSh}, (sr2lnkrtTuAsWP1dShs par)[j]? = some sh →
      ∀ e ∈ sr2lnkrtTuAsWP1dExprs sh, 3 + sr2lnkrexDep e ≤ D :=
    fun j sh hj e he => R.hDall sh (List.mem_of_getElem? hj) e he
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, R.hStd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sp.nl, ?_, sp.nl, hlib, ?_, ?_, ?_⟩
  · rw [pt.p0]; exact sr2lnkrtTuAsH_chAPr hlib (b 0 rfl) (hd 0 rfl _ (List.mem_singleton_self _))
  · rw [pt.p1]; exact sr2lnkrtTuAsH_chAPr hlib (b 1 rfl) (hd 1 rfl _ (List.mem_singleton_self _))
  · rw [pt.p2]; exact sr2lnkrtTuAsH_chAPr hlib (b 2 rfl) (hd 2 rfl _ (List.mem_singleton_self _))
  · rw [pt.p3]; exact sr2lnkrtTuAsH_chAPr hlib (b 3 rfl) (hd 3 rfl _ (List.mem_singleton_self _))
  · rw [pt.p4]; exact sr2lnkrtTuAsH_chAPr hlib (b 4 rfl) (hd 4 rfl _ (List.mem_singleton_self _))
  · rw [pt.p5]; exact sr2lnkrtTuAsH_chAPr hlib (b 5 rfl) (hd 5 rfl _ (List.mem_singleton_self _))
  · rw [pt.p6]; exact sr2lnkrtTuAsH_chAPr hlib (b 6 rfl) (hd 6 rfl _ (List.mem_singleton_self _))
  · rw [pt.p10]; exact sr2lnkrtTuAsH_pr_s3 hlib (b 10 rfl) (hd 10 rfl _ (List.mem_singleton_self _))
  · rw [pt.p11]; exact sr2lnkrtTuAsH_pr_s3 hlib (b 11 rfl) (hd 11 rfl _ (List.mem_singleton_self _))
  · rw [pt.p12]; exact sr2lnkrtTuAsH_pr_s3 hlib (b 12 rfl) (hd 12 rfl _ (List.mem_singleton_self _))
  · rw [pt.p13]; exact sr2lnkrtTuAsH_pr_s3 hlib (b 13 rfl) (hd 13 rfl _ (List.mem_singleton_self _))
  · rw [pt.p14]; exact sr2lnkrtTuAsH_pr_s3 hlib (b 14 rfl) (hd 14 rfl _ (List.mem_singleton_self _))
  · rw [pt.p15]; exact sr2lnkrtTuAsH_pr_s3 hlib (b 15 rfl) (hd 15 rfl _ (List.mem_singleton_self _))
  · rw [pt.p16]; exact sr2lnkrtTuAsH_pr_s3 hlib (b 16 rfl) (hd 16 rfl _ (List.mem_singleton_self _))
  · rw [pt.p7]; exact sr2lnkrtTuAsH_pr_s3 hlib (b 7 rfl) (hd 7 rfl _ (List.mem_singleton_self _))
  · rw [pt.p18, tie.pIn, tie.pOut, tie.nG]
    exact sr2lnkrtTuAsH_pr_s3 hlib (b 18 rfl) (hd 18 rfl _ (List.mem_singleton_self _))
  · rw [pt.p9]; exact sr2lnkrtTuAsH_pr_s3 hlib (b 9 rfl) (hd 9 rfl _ (List.mem_singleton_self _))
  · rw [pt.p8]; exact sr2lnkrtTuAsH_pr_s3 hlib (b 8 rfl) (hd 8 rfl _ (List.mem_singleton_self _))
  · rw [pt.p17, tie.nG, tie.eT, tie.eE, tie.eP]
    exact sr2lnkrtTuAsH_pr_s3 hlib (b 17 rfl) (hd 17 rfl _ (List.mem_singleton_self _))
  · rw [pt.p19, tie.itmK]
    exact sr2lnkrtTuAsH_pr_s3 hlib (b 19 rfl) (hd 19 rfl _ (List.mem_singleton_self _))
  · rw [pt.p23, tie.bEc]
    exact sr2lnkrtTuAsH_pr_s3 hlib (b 23 rfl) (hd 23 rfl _ (List.mem_singleton_self _))
  · rw [pt.p20, tie.bEg]
    exact sr2lnkrtTuAsH_pr_s3 hlib (b 20 rfl) (hd 20 rfl _ (List.mem_singleton_self _))
  · rw [pt.p21, tie.bEr]
    exact sr2lnkrtTuAsH_pr_s3 hlib (b 21 rfl) (hd 21 rfl _ (List.mem_singleton_self _))
  · rw [pt.p22, tie.bEn]
    exact sr2lnkrtTuAsH_pr_s3 hlib (b 22 rfl) (hd 22 rfl _ (List.mem_singleton_self _))
  · rw [pt.p25]; exact sr2lnkrtTuAsWP1d_prF hlib (b 25 rfl) (hd 25 rfl _ (List.mem_singleton_self _))
  · have := R.hAr (pl.hdSr.A, pl.hdSrL.length) (by simp [sr2lnkrtTuTLSlots])
    simp only at this
    omega
  · rw [pt.p24]; exact sr2lnkrtTuAsWP1d_prF hlib (b 24 rfl) (hd 24 rfl _ (List.mem_singleton_self _))
  · rw [pt.p27]; exact sr2lnkrtTuAsWP1d_prF hlib (b 27 rfl) (hd 27 rfl _ (List.mem_singleton_self _))
  · rw [pt.p29]; exact sr2lnkrtTuAsWP1d_prF hlib (b 29 rfl) (hd 29 rfl _ (List.mem_singleton_self _))
  · rw [pt.p31]; exact sr2lnkrtTuAsWP1d_prF hlib (b 31 rfl) (hd 31 rfl _ (List.mem_singleton_self _))
  · rw [pt.p30]; exact sr2lnkrtTuAsWP1d_prF hlib (b 30 rfl) (hd 30 rfl _ (List.mem_singleton_self _))
  · rw [pt.p28]; exact sr2lnkrtTuAsWP1d_prF hlib (b 28 rfl) (hd 28 rfl _ (List.mem_singleton_self _))
  · subst hpS; exact b 26 rfl
  · subst hpG; exact b 32 rfl
  · exact hd 32 rfl _ (List.mem_cons.2 (Or.inl rfl))
  · exact hd 32 rfl _ (List.mem_cons.2 (Or.inr (List.mem_singleton.2 rfl)))

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# WP1d: the ties at `sr2lnkrtTuAsNU5Pl` (`ModSr2LayNestedKindRamTuAsWP1dc`)

Prefix `sr2lnkrtTuAsWP1d`. `_tie_of`: `Tie pl par` with `par := ⟨pIn, pOut, sr2lnklG ent, cfg.eT, cfg.eE, cfg.eP, 8, cfg.bEg, cfg.bEr, cfg.bEn, cfg.bEc⟩`
(all `rfl`); `_pties_of`: `PTies pl hb` from `hpl` and `cfg.hb = hb`.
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

theorem sr2lnkrtTuAsWP1d_tie_of :
    Sr2lnkrtTuAsWP1dTie (sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0)
      ⟨pIn, pOut, sr2lnklG ent, cfg.eT, cfg.eE, cfg.eP, 8, cfg.bEg, cfg.bEr, cfg.bEn, cfg.bEc⟩ := by
  constructor <;> rfl

theorem sr2lnkrtTuAsWP1d_pties_of {hb : ℕ} (hhb : cfg.hb = hb) :
    Sr2lnkrtTuAsWP1dPTies (sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0) hb := by
  subst hhb
  constructor <;> rfl

end

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# ASM bucket L, B1/B2/B3 (`ModSr2LayNestedKindRamTuAsASMLd`)

Prefix `sr2lnkrtTuAsASML`. Agent L.
* `Sr2lnkrtTuAsASMLNum ne`: ALL numeral facts of `PR` (`hjF hjO hjB hK hFK hOK hBK hK2 hK3 hjK2 hjK3 c0 hc4`, loader `hc hsb`), from WP1a, at `c = WP1c ne`, `K = K2 = K3 = c+170`, `jFR=14, jPOOL=12, jPB=17+ne`.
* `_place`: from `hAt` in `TP17H` form with `pdivB = TDPDivBody (nl+1) (nl+2) nl`, `ppvB = sr2lnkrexBody 3 2 (nl+1) (nl+2) nl ePV`: `PR.hdiv hpow hlog hpd hpp` (with `iDiv = nl+1, iPow = nl+2, iLog = nl`,
  `pdiv = WP1pdiv hT tsz`, `ppv = WP1ppv hT tsz`, `hT = hb+1+|HE|`), `hcode`'s program cell `Q[i]? = some body`.
* `_B2`: the NU9 PROGRAM bucket `WP1d_program` with `hStd` from `Need.Ok` (`7 <= WP4eS`); the residuals `hAr` (= `hlay.2`, slots in `[B0+LayK, E)`, bucket S) and
  `hDall` (depth of the 33 bodies `<= D`; bucket P: `D = np + polyBound S0 K0 ps`, constants `<= 2^S0`) stay hypotheses (`Sr2lnkrtTuAsWP1dRes` fields).
* `_B3`: from `Sr2lnkrtTuAsWP2Hdr` the derived `PR` facts `hEDs : EDG < Scr`, `hCLSs : CLS < Scr` (the other `PR` header fields are `Hdr` fields of the same name and type:
  `h2 h3 h9 h11 h14 hpa hin hin0 hzS hzI hlE hlU hlN hFRv hPOv hPBv hE hC hT h1 hnF1(=hnF) hnP1(=hnP) hPA1(=hPA) hnI`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

namespace APSPResearch.Modular.SharedRows

open Light

/-- The numeral facts of the prologue bundle at the loader numerals. -/
structure Sr2lnkrtTuAsASMLNum (ne : ℕ) : Prop where
  hc : 18 + ne ≤ sr2lnkrtTuAsWP1c ne
  hsb : sr2lnkrtTuAsWP1c ne + 170 ≤ sr2lnkrtTuAsWP1sb ne
  c0 : 0 < sr2lnkrtTuAsWP1c ne
  hc4 : 4 < sr2lnkrtTuAsWP1c ne
  hjF : 0 < sr2lnkrtTuAsWP1jFR ∧ (sr2lnkrtTuAsWP1jFR < sr2lnkrtTuAsWP1c ne ∨ sr2lnkrtTuAsWP1c ne + 170 ≤ sr2lnkrtTuAsWP1jFR)
  hjO : 0 < sr2lnkrtTuAsWP1jPOOL ∧ (sr2lnkrtTuAsWP1jPOOL < sr2lnkrtTuAsWP1c ne ∨ sr2lnkrtTuAsWP1c ne + 170 ≤ sr2lnkrtTuAsWP1jPOOL)
  hjB : 0 < sr2lnkrtTuAsWP1jPB ne ∧ (sr2lnkrtTuAsWP1jPB ne < sr2lnkrtTuAsWP1c ne ∨ sr2lnkrtTuAsWP1c ne + 170 ≤ sr2lnkrtTuAsWP1jPB ne)
  hK : sr2lnkrtTuAsWP1c ne + 170 ≤ sr2lnkrtTuAsWP1K ne
  hFK : sr2lnkrtTuAsWP1jFR < sr2lnkrtTuAsWP1K ne
  hOK : sr2lnkrtTuAsWP1jPOOL < sr2lnkrtTuAsWP1K ne
  hBK : sr2lnkrtTuAsWP1jPB ne < sr2lnkrtTuAsWP1K ne
  hK2 : sr2lnkrtTuAsWP1c ne + 170 ≤ sr2lnkrtTuAsWP1K2 ne
  hK3 : sr2lnkrtTuAsWP1c ne + 170 ≤ sr2lnkrtTuAsWP1K3 ne
  hjK2 : sr2lnkrtTuAsWP1jFR < sr2lnkrtTuAsWP1K2 ne ∧ sr2lnkrtTuAsWP1jPOOL < sr2lnkrtTuAsWP1K2 ne ∧ sr2lnkrtTuAsWP1jPB ne < sr2lnkrtTuAsWP1K2 ne
  hjK3 : sr2lnkrtTuAsWP1jFR < sr2lnkrtTuAsWP1K3 ne ∧ sr2lnkrtTuAsWP1jPOOL < sr2lnkrtTuAsWP1K3 ne ∧ sr2lnkrtTuAsWP1jPB ne < sr2lnkrtTuAsWP1K3 ne

theorem sr2lnkrtTuAsASML_num (ne : ℕ) : Sr2lnkrtTuAsASMLNum ne :=
  { hc := le_rfl
    hsb := by unfold sr2lnkrtTuAsWP1sb; omega
    c0 := sr2lnkrtTuAsWP1_c0 ne
    hc4 := by unfold sr2lnkrtTuAsWP1c; omega
    hjF := sr2lnkrtTuAsWP1_hjF ne
    hjO := sr2lnkrtTuAsWP1_hjO ne
    hjB := sr2lnkrtTuAsWP1_hjB ne
    hK := sr2lnkrtTuAsWP1_hK ne
    hFK := sr2lnkrtTuAsWP1_hFK ne
    hOK := sr2lnkrtTuAsWP1_hOK ne
    hBK := sr2lnkrtTuAsWP1_hBK ne
    hK2 := sr2lnkrtTuAsWP1_hK2 ne
    hK3 := sr2lnkrtTuAsWP1_hK3 ne
    hjK2 := sr2lnkrtTuAsWP1_hjK2 ne
    hjK3 := sr2lnkrtTuAsWP1_hjK3 ne }

/-- Placement facts of the prologue bundle (`hdiv hpow hlog hpd hpp`) and `Q[i] = body`. -/
theorem sr2lnkrtTuAsASML_place {Q : Program} {nl i hb : ℕ} {body Eb : Stmt} {HE : List Stmt} {sp : Sr2lnkrtTuAsHSpec}
    {ePV : Sr2lnkrexE}
    (hAt : Sr2lnkraAt Q nl i hb body (sr2lnkrtTuAsTP17H Eb HE sp hb (sr2lnkrtTuAsTDPDivBody (nl + 1) (nl + 2) nl)
      (sr2lnkrexBody 3 2 (nl + 1) (nl + 2) nl ePV))) :
    Q[nl + 1]? = some srDivNatBody ∧ Q[nl + 2]? = some paPow2Body ∧ Q[nl]? = some srLog2Body ∧
    Q[sr2lnkrtTuAsWP1pdiv (hb + 1 + HE.length) (sr2lnkrtTuAsHTailSz sp.tail)]? =
      some (sr2lnkrtTuAsTDPDivBody (nl + 1) (nl + 2) nl) ∧
    Q[sr2lnkrtTuAsWP1ppv (hb + 1 + HE.length) (sr2lnkrtTuAsHTailSz sp.tail)]? =
      some (sr2lnkrexBody 3 2 (nl + 1) (nl + 2) nl ePV) ∧
    Q[i]? = some body := by
  obtain ⟨hl1, hl2, hl3, hi, -, -, -, -, hpd, hpp⟩ := sr2lnkrtTuAsWP1_place hAt
  exact ⟨hl2, hl3, hl1, hpd, hpp, hi⟩



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# ASM bucket G, part a: `gap_sp` and `gap_zq` (`ModSr2LayNestedKindRamTuAsASMGa`)

Prefix `sr2lnkrtTuAsASMG`. Agent G, 2026-12-24.

* `sr2lnkrtTuAsASMG_sp` : literal replacement of `gap_sp` (same statement; default fields).
* `sr2lnkrtTuAsASMG_zq_lit` : literal replacement of `gap_zq` (same statement). It is TRIVIAL (all-zero constants), hence useless to feed `gap_res`
  (the choice is opaque). So the USABLE version is `sr2lnkrtTuAsASMG_zq`: with `C = WP4bC L nc η`, `cT` a parameter, `Ysz N es = WP6c_Ysz (WP4bCn L nc η) (WP4bEb L η) Ke N (szf N es)`
  (the WP6c polylog size; `szf` the 25 free items of the run), and the polylog bound `Ysz <= csz' (log N+1)^(k+Ke+1)`, `csz' = 26 csz + 8 (Cn+Eb+2) + 2^Ke`, `N1' = max 1 N1`.
  Needed polylog fact (to be supplied by the assembler, WP6c docstring OPEN 1/2): for all `N es` with `N1 <= N`, `S.dom (es.map (srExchRate N))`, every item of `szf N es`
  (front times, `ne = es.length`, `np`, `pe`, `Tpv`, `Kk`, `Lfr Lb Lib`, `s7 s12`, ...) is `<= csz (log N+1)^k`.

## Items of `WP6cSz` (which are discharged, which remain)
RESIDUAL (supplied by the assembler as `hsz`, each `<= csz (log N+1)^k`): front-record times `tX tK tB tL tK1 tR tN tJ tDw tWb tNb tMkx tMkt`, `sg = SgMT2`, `qe`, `Kk`, `Tpv`, `pe`, `s7`, `s12`, and `np` (function of `nX`, N-free).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light


structure Sr2lnkrtTuAsASMGZQ where
  C : ℝ
  Ysz : ℕ → List ℕ → ℕ
  csz : ℝ
  k : ℕ
  N1 : ℕ
  cT : ℕ


theorem sr2lnkrtTuAsASMG_WP4bC_nonneg (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : 0 ≤ sr2lnkrtTuAsWP4bC L nc η := by
  unfold sr2lnkrtTuAsWP4bC; positivity


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# WP7c-c: the residual bundles and the assembly of `Sr2lnkrtTuAsWP7bBI` (`ModSr2LayNestedKindRamTuAsWP7cc`)

Prefix `sr2lnkrtTuAsWP7c`. Agent WP7c, 2026-12-24. See the TABLE in `ModSr2LayNestedKindRamTuAsWP7ca`.

## EXACT STATEMENTS
* `Sr2lnkrtTuAsWP7cWord` (for WP4b): word/space bounds `hIW h2W hRw hnI hItW hR0W hedW hpInW hpOutW hnGW hA7 hA14 hw19`.
* `Sr2lnkrtTuAsWP7cMisc`: the residual listing / lab / stage facts (`hEoffM hOK hXall hXdep hsort hcols`), see the table.
* `sr2lnkrtTuAsWP7c_BI` : `NU9Hyp + Word + Par + Misc -> Sr2lnkrtTuAsWP7bBI lim csr (Sr2lcRd.ofCsr csr) ξ (Psi ξ nCls) ..`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {numR numI numJ w nPv : ℕ}

/-- **Word/space bounds of the BI hypotheses** (for WP4b). -/
structure Sr2lnkrtTuAsWP7cWord (lim : Limits) (pl : Sr2lnkrtTuTLPl numR numJ nPv) (numI w : ℕ) : Prop where
  hIW : ((numI * 2 ^ w : ℕ) : ℤ) ≤ lim.word
  h2W : 2 * ((2 ^ w : ℕ) : ℤ) ≤ lim.word
  hRw : (numR : ℤ) ≤ lim.word ∧ (numJ : ℤ) ≤ lim.word
  hnI : (numI : ℤ) ≤ lim.word
  hItW : ∀ u < sr2lnkrtTuFiIB pl.lab pl.lab.nT, ∀ f < 4, (sr2lnkrtTuFiIt pl.lab pl.sh pl.lab.nT u f : ℤ) ≤ lim.word
  hR0W : ∀ q < pl.nE, ((pl.R0 + pl.nLm * q : ℕ) : ℤ) ≤ lim.word
  hedW : ∀ q < pl.nE, ∀ f < 9, ((sr2lnkrtTuAsBIed pl q f : ℕ) : ℤ) ≤ lim.word
  hpInW : (pl.tt.pIn : ℤ) ≤ lim.word
  hpOutW : (pl.tt.pOut : ℤ) ≤ lim.word
  hnGW : (pl.sig.nG : ℤ) ≤ lim.word
  hA7 : |(pl.OWa : ℤ) + (pl.lab.nT : ℤ)| ≤ lim.word ∧ lim.Addr ((pl.OWa : ℤ) + (pl.lab.nT : ℤ))
  hA14 : |(pl.sbA : ℤ) + (pl.lab.nT : ℤ)| ≤ lim.word ∧ lim.Addr ((pl.sbA : ℤ) + (pl.lab.nT : ℤ))
  hw19 : 1 ≤ lim.word ∧ |(numJ : ℤ) + 1| ≤ lim.word

/-- **Loaded-header / Ed-post values and numeral ties** (for WP2). -/
structure Sr2lnkrtTuAsWP7cPar {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0)
    (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz) (B0 E RECE TUP : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) : Prop where
  hER : E ≤ RECE
  hlr : Sr2lkrtLR csr
  hB0 : B0 = TUP + 1 + 16 * pl.lab.nT
  hzlab : z.nT = pl.lab.nT

/-- **The residual listing / lab facts.** (WP7e: `hsort` and `hcols` removed: the sorted listing is ER-indexed,
`sr2lnkrtTuAsWP7eXs`; the JOF columns are `Sr2lnkrtTuAsWP7eCols`.) `hXall`/`hXdep` concern the loader listing `pl.xq`. -/
structure Sr2lnkrtTuAsWP7cMisc {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0)
    (TUP RECE : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) (μ : ℕ → ℤ) : Prop where
  hOK : Sr2ltmLabOK inst pl.π pl.F pl.lab
  hXall : ∀ x ∈ sr2lcEdges inst pl.π pl.F, ∃ q < pl.nE, pl.xq q = x
  hXdep : ∀ x ∈ sr2lcEdges inst pl.π pl.F, ∀ y ∈ sr2lcEdges inst pl.π pl.F, pl.lab.etup x = pl.lab.etup y →
    x.1 = y.1 → x.2.1 = y.2.1 → pl.lab.erow x = pl.lab.erow y ∧ pl.lab.ename x = pl.lab.ename y

end

section asm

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


end asm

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
# ASM-E b: bucket B9 assembly (`ModSr2LayNestedKindRamTuAsASMEb`)

Prefix `sr2lnkrtTuAsASME`. Tag E.
* `sr2lnkrtTuAsASME_cols'`: `Sr2lnkrtTuAsWP7eCols` from memory-free facts about the concrete prefix sums `pj` (`pjMono`, `pjStep`, `pjEnd`) + `DoneIB`.
* `Sr2lnkrtTuAsASMEIn`: everything B9 needs from other buckets (see fields).
* `sr2lnkrtTuAsASME_B9`: `BE : WP7bBackEnd .. fin Tfin ..` (conclusion `Sr2lnkrtTuAsASMEOut`), for any `Tfin >= TDPCost(WP7Fl) + (|Js| + 2 + WP7Tbe ..)`.
* `hLoc0` : use `sr2lnkrtTuAsWP7b_loader` directly (loader post `TP16Fin`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

namespace APSPResearch.Modular.SharedRows

open Light

section cols

variable {numR numJ nPv : ℕ}

noncomputable def sr2lnkrtTuAsASME_cols' {B0 E RECE : ℕ} {μ : ℕ → ℤ} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz}
    {off pj cj : ℕ → ℕ} {rclv vofv : ℕ → ℕ → ℕ → ℕ} {inv0 : ℕ → ℕ} {jofv : ℕ → ℕ → ℕ}
    {pl : Sr2lnkrtTuTLPl numR numJ nPv} {done0 : List Sr2lnkrtTuChATab}
    (DI : Sr2lnkrtTuAsASMEDoneIB B0 E z h done0 off pj rclv vofv inv0 jofv)
    (hh : Sr2lnkrtTuChACHolds μ (sr2lnkrtTuAsBITabs h z B0 pl done0))
    (hnT : h.nT = pl.lab.nT) (hmono : Monotone pj)
    (hpjS : ∀ τ < h.nT, pj (τ + 1) = pj τ + cj τ) (hpjE : pj h.nT = z.totJ)
    (hoj : ∀ τ ≤ h.nT, pl.oj τ = pj τ)
    (hcj : ∀ τ < h.nT, pl.lab.cJ τ = cj τ)
    (hjof : ∀ τ < h.nT, ∀ j < pl.lab.cJ τ, jofv τ j = (pl.lab.jOf τ j).elim 0 fun j => j.val + 1)
    (hE : sr2lnkrtTuLayEnd B0 z ≤ E) (hER : E ≤ RECE) :
    Sr2lnkrtTuAsWP7eCols h z B0 RECE pl μ done0 := by
  refine ⟨hh, sr2lnkrtTuBqSVal pj h.nT 1 (fun τ ρ _ => jofv τ ρ), DI.mJOF, ?_, ?_, by omega, ?_⟩
  · intro τ hτ
    rw [← hnT] at hτ
    rw [hoj (τ + 1) (by omega), hoj τ (by omega), hpjS τ hτ, hcj τ hτ]
  · rw [← hnT, hoj _ le_rfl]; exact hpjE
  · intro τ hτ j hj
    rw [← hnT] at hτ
    have hj' : j < pj (τ + 1) - pj τ := by rw [hpjS τ hτ, ← hcj τ hτ]; simpa using hj
    have := sr2lnkrtTuBqS_val hmono (m := h.nT) (dv := 1) (τ := τ) (ρ := j) (f := 0) hτ hj' (by omega)
      (fun τ ρ _ => jofv τ ρ)
    rw [hoj τ (by omega)]
    simp only [mul_one, add_zero] at this
    rw [this, hjof τ hτ j hj]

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
# WP7d-a: the Misc/Par residuals of WP7c (`ModSr2LayNestedKindRamTuAsWP7da`)

Prefix `sr2lnkrtTuAsWP7d`. Agent WP7d, 2026-12-24.

## TABLE: field (of `Sr2lnkrtTuAsWP7cMisc` / `Par`) -> source or residual
| field | status |
It needs ONLY `hk hL hnc om hη hN hdom hP hdec φ`: NO `hom` (checked: neither `sr2lnkti_lab_ok` nor its inputs mention `Sr2lnkxOmOK`).  The three ties are `rfl` for `pl` = NU5Pl with `Z := sr2lnkdSplitOf`, `fp := Z.fp ..`, `pIn := 0`, `pOut := L.np - 1` (the final assembly chooses these arguments). |
| `hER : E <= RECE` | RESIDUAL Par: not derivable from the WP2 header (`hEDGe : EDG + bE = PB`, `hEDGlt`) alone: needs the choice `E + 1 = EDG` (`RECE = c+19 = EDG`); given `hE : E + 1 = EDG` it is `by omega` (`sr2lnkrtTuAsWP7d_hER`). `NU9Hyp.hE : S0 + Total + 1 <= E` and `hEPB : E <= PB` are all that the assembly knows about `E` today. |
| `hcols` | RESIDUAL `Sr2lnkrtTuAsWP7dCols`: derived by `sr2lnkrtTuAsTBI_cols`; the structure lists its exact remaining premises (JOF table in `done0` with value function `vJ` and `hjv`, offsets of `oj`). |

## FINDING (hsort / hxq)
The Ed post (`Sr2lcEdgesAt`) gives the loader table in an arbitrary order `lst` (`lst.Nodup`, `lst.toFinset = edges`); `NU9Hyp.xq` ties to
it (`hw1 hw5 hxqE hrep hxqT`, `S : NU3Src`).
`NU4ER ... xs nE = Sorted lst` (idempotence), so the BI bundle must be applied
with `xq := xs` in the `pl` of BI5 (the NU9Hyp columns use `lst`-order `xq`): MAIN decision: either (a) BI5 takes two listings (`xq` for the
Ed columns, `xs` for the sorted rows; `hX` for `xs` is `_sorted.hX`) or (b) use `ER`-indexed columns after the sort. Everything about `xs`
is proved here.

## SUPERSEDED (WP7e)
`hsort`/`hxq` are now obtained from an ER-indexed listing (`ModSr2LayNestedKindRamTuAsWP7ea`); only `_hOK _dep _hlr _hER` of this file are used. `hcols` -> `Sr2lnkrtTuAsWP7eCols`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

section dep

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv) (pIn pOut nP : ℕ)

/-- **`hXdep`**: the child row/name of an edge depend only on its tuple and donor. -/
theorem sr2lnkrtTuAsWP7d_dep :
    ∀ x ∈ sr2lcEdges inst π F, ∀ y ∈ sr2lcEdges inst π F,
      (sr2lnktLab Γ t fp Y inst π F pIn pOut nP).etup x = (sr2lnktLab Γ t fp Y inst π F pIn pOut nP).etup y →
      x.1 = y.1 → x.2.1 = y.2.1 →
      (sr2lnktLab Γ t fp Y inst π F pIn pOut nP).erow x = (sr2lnktLab Γ t fp Y inst π F pIn pOut nP).erow y ∧
      (sr2lnktLab Γ t fp Y inst π F pIn pOut nP).ename x = (sr2lnktLab Γ t fp Y inst π F pIn pOut nP).ename y := by
  intro x hx y hy he h1 h2
  have hTx := (sr2lnkt_etup (Γ := Γ) (nP := nP) t fp Y inst π pIn pOut F hx).2
  have hTy := (sr2lnkt_etup (Γ := Γ) (nP := nP) t fp Y inst π pIn pOut F hy).2
  rw [he] at hTx
  have hT := hTx.symm.trans hTy
  have hB := congrArg Prod.fst hT
  have hK := congrArg (fun p => p.2.2.1) hT
  obtain ⟨a, j, v, r⟩ := x
  obtain ⟨a', j', v', r'⟩ := y
  simp only at h1 h2
  subst h1 h2
  simp only [sr2lnktTupOf] at hB hK
  exact ⟨by simp only [sr2lnktLab]; rw [hB, hK], by simp only [sr2lnktLab]; rw [hB, hK]⟩

end dep

section sorted

variable {numR numI numJ w nPv : ℕ}









end sorted

section misc

theorem sr2lnkrtTuAsWP7d_hlr {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
    {csr : SrListCsr inst μ0} {lim : Limits} {SC : ℕ} (R : Sr2Room csr lim SC) : Sr2lkrtLR csr := R.lrange

/-- **`hER`** from the budget choice `E + 1 = EDG`. -/
theorem sr2lnkrtTuAsWP7d_hER {E RECE EDG : ℕ} (hE : E + 1 = EDG) (hR : RECE = EDG) : E ≤ RECE := by omega


/-- **`hcols`** residual: the exact premises of `sr2lnkrtTuAsTBI_cols` that are not yet derived. -/
structure Sr2lnkrtTuAsWP7dCols {numR numJ nPv : ℕ} (lab : Sr2ltmLab numR numJ nPv) (z : Sr2lnkrtTuSz)
    (B0 TUP RECE JB : ℕ) (oj : ℕ → ℕ) (μ : ℕ → ℤ) (done : List Sr2lnkrtTuChATab) : Type where
  hh : Sr2lnkrtTuChACHolds μ done
  vJ : ℕ → ℕ
  hmJ : (sr2lnkrtTuLayJOF B0 z, z.totJ, vJ) ∈ done
  hJB : JB = sr2lnkrtTuLayJOF B0 z
  hnT : z.nT = lab.nT
  hTUP : TUP + 1 + 16 * lab.nT ≤ B0 + sr2lnkrtTuLayK
  hpjS : ∀ τ < lab.nT, oj (τ + 1) = oj τ + lab.cJ τ
  hpjE : oj lab.nT = z.totJ
  hEnd : sr2lnkrtTuLayEnd B0 z ≤ RECE
  hjv : ∀ τ < lab.nT, ∀ j < lab.cJ τ, vJ (oj τ + j) = (lab.jOf τ j).elim 0 fun j => j.val + 1


end misc

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# ASM-E c: bucket B9 (`ModSr2LayNestedKindRamTuAsASMEc`)

Prefix `sr2lnkrtTuAsASME`. Tag E. See ASMEa/ASMEb docstrings.
`Sr2lnkrtTuAsASMEIn` = facts from other buckets; `sr2lnkrtTuAsASME_B9` = `BE : Sr2lnkrtTuAsWP7bBackEnd` (primed back end) for the pinned `fin`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

namespace APSPResearch.Modular.SharedRows

open Light

section B9

variable {numR numI numJ w nPv : ℕ}

/-- The facts B9 needs from the other buckets. -/
structure Sr2lnkrtTuAsASMEIn (lim : Limits) (P' : Program) (d : ℕ) {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
    (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (B0 PB D E RECE TUP EDG c kb pBe Bud : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) (done0 : List Sr2lnkrtTuChATab)
    (μ μinit : ℕ → ℤ) (off pj cj : ℕ → ℕ) (rclv vofv : ℕ → ℕ → ℕ → ℕ) (inv0 : ℕ → ℕ) (jofv : ℕ → ℕ → ℕ)
    (R : ℤ → (ℕ → ℤ) → Prop) : Prop where
  -- placement / space (WP1 / WP4)
  hat : ∀ k < 22, P'[pBe + k]? = (sr2lnkrtTuAsPBeBlk pBe)[k]?
  hd4 : d + 1 + 4 < lim.depth
  hS : Std lim
  hsp : sr2lnkrtTuAsWP7Tend csr pl.π pl.F (Sr2lcRd.ofCsr csr) ξ (sr2lnkrtTuAsWP7cPsi ξ pl.F.nCls) pl.lab
      (sr2lnkrtTuFiIB pl.lab pl.lab.nT) RECE (sr2lnkrtTuFeRB pl.lab pl.lab.nT) (sr2lnkrtTuFeSB pl.lab pl.lab.nT)
      (sr2lnkrtTuFiIt pl.lab pl.sh pl.lab.nT)
      (sr2lnkrtTuFeEnt pl.lab (sr2lnkrtTuAsWP7eXs pl) pl.nE pl.R0 pl.nLm pl.cZ) ≤ lim.space
  hkb : c + 170 ≤ kb
  -- budget (bucket P): `Tend <= TUP + bnd`
  hB : sr2lnkrtTuAsWP7Tend csr pl.π pl.F (Sr2lcRd.ofCsr csr) ξ (sr2lnkrtTuAsWP7cPsi ξ pl.F.nCls) pl.lab
      (sr2lnkrtTuFiIB pl.lab pl.lab.nT) RECE (sr2lnkrtTuFeRB pl.lab pl.lab.nT) (sr2lnkrtTuFeSB pl.lab pl.lab.nT)
      (sr2lnkrtTuFiIt pl.lab pl.sh pl.lab.nT)
      (sr2lnkrtTuFeEnt pl.lab (sr2lnkrtTuAsWP7eXs pl) pl.nE pl.R0 pl.nLm pl.cZ) ≤ Bud
  hRp : ∀ (r : ℤ) (μ'' : ℕ → ℤ), (∃ TEND : ℕ, r = (TEND : ℤ) ∧ TUP ≤ TEND ∧ TEND ≤ Bud ∧
      Sr2TupMemLoc μ'' TUP TEND (sr2ltmTups inst pl.π pl.F (Sr2lcRd.ofCsr csr) ξ pl.lab pl.nP) ∧
      ∀ a < TUP, μ'' a = μinit a) → R r μ''
  hμlow : ∀ a < TUP, μ a = μinit a
  hB0PB : B0 ≤ PB
  -- budget choice (bucket L)
  hEDG : E + 1 = EDG
  hRECE : RECE = EDG
  hE : sr2lnkrtTuLayEnd B0 z ≤ E
  -- WP7c
  PW : Sr2lnkrtTuAsWP7cWord lim pl numI w
  hlr : Sr2lkrtLR csr
  hB0 : B0 = TUP + 1 + 16 * pl.lab.nT
  hzlab : z.nT = pl.lab.nT
  hOK : Sr2ltmLabOK inst pl.π pl.F pl.lab
  hXall : ∀ x ∈ sr2lcEdges inst pl.π pl.F, ∃ q < pl.nE, pl.xq q = x
  hXdep : ∀ x ∈ sr2lcEdges inst pl.π pl.F, ∀ y ∈ sr2lcEdges inst pl.π pl.F, pl.lab.etup x = pl.lab.etup y →
    x.1 = y.1 → x.2.1 = y.2.1 → pl.lab.erow x = pl.lab.erow y ∧ pl.lab.ename x = pl.lab.ename y
  -- WP7e Cols
  DI : Sr2lnkrtTuAsASMEDoneIB B0 E z h done0 off pj rclv vofv inv0 jofv
  hpjMono : Monotone pj
  hpjS : ∀ τ < h.nT, pj (τ + 1) = pj τ + cj τ
  hpjE : pj h.nT = z.totJ
  hoj : ∀ τ ≤ h.nT, pl.oj τ = pj τ
  hcj : ∀ τ < h.nT, pl.lab.cJ τ = cj τ
  hjof : ∀ τ < h.nT, ∀ j < pl.lab.cJ τ, jofv τ j = (pl.lab.jOf τ j).elim 0 fun j => j.val + 1
  -- OW / SB tables (WP7b `_fact`)
  hmOW : (pl.OWa, pl.nOW, pl.ow) ∈ done0
  hnOW : pl.nOW = h.nT + 1
  howT : pl.ow pl.lab.nT = sr2lnkrtTuFeRB pl.lab pl.lab.nT
  hzT : z.nT = h.nT


section asm

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)
  (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
  {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
  (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
  (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
  (vofB rclB : ℕ → ℕ → ℕ → ℕ)
  (lim : Limits) (P' : Program) (d PB D E Zb : ℕ) (done0 : List Sr2lnkrtTuChATab)
  (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) (pS pG : ℕ)
  (pl : Sr2lnkrtTuTLPl numR numJ nPv)


end asm

end B9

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
# ASM-E2 a: B9 over `Sr2lnkrtTuAsWP5bHyp` (`ModSr2LayNestedKindRamTuAsASME2a`)

Prefix `sr2lnkrtTuAsASME2`. Primed copies of `sr2lnkrtTuAsWP7c_BI` (WP7cc) and `sr2lnkrtTuAsASME_B9` (ASMEc) with
`H : Sr2lnkrtTuAsNU9Hyp ..` replaced by `H : Sr2lnkrtTuAsWP5bHyp ..` (NU9Hyp had the FALSE `hnEd : 9 * nE <= SZnEd`).
Neither the WP7ca/cb lemmas (they take no `H`) nor BI/B9 read `hnEd` or `hnIeq`: the only `H` fields used are
`hpl hz hS hE hoff0 hoffS hER hxqE hnLab hun` (all present, same type, in `WP5bHyp`). So no extra atom is needed;
WP7ca/cb are reused unchanged. Conclusion type of `sr2lnkrtTuAsASME2_B9` is identical to `sr2lnkrtTuAsASME_B9`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

namespace APSPResearch.Modular.SharedRows

open Light

section asm

variable {numR numI numJ w nPv : ℕ}
variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)
  (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
  {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
  (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
  (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
  (vofB rclB : ℕ → ℕ → ℕ → ℕ)
  (lim : Limits) (P' : Program) (d PB D E Zb : ℕ) (done0 : List Sr2lnkrtTuChATab)
  (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) (pS pG : ℕ)
  (pl : Sr2lnkrtTuTLPl numR numJ nPv)

/-- **The BI bundle of WP7b from `NU9Hyp` and the three residual bundles.** -/
theorem sr2lnkrtTuAsASME2_BI
    (H : Sr2lnkrtTuAsWP5bHyp Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB
      lim P' d PB D E Zb done0 Λ ks dg Dm pS pG pl)
    (RECE TUP : ℕ) (μ' : ℕ → ℤ)
    (PW : Sr2lnkrtTuAsWP7cWord lim pl numI w) (PP : Sr2lnkrtTuAsWP7cPar csr h z B0 E RECE TUP pl)
    (M : Sr2lnkrtTuAsWP7cMisc csr TUP RECE pl μ')
    (CO : Sr2lnkrtTuAsWP7eCols h z B0 RECE pl μ' done0) :
    Sr2lnkrtTuAsWP7bBI lim csr (Sr2lcRd.ofCsr csr) ξ (sr2lnkrtTuAsWP7cPsi ξ F.nCls) h B0 E RECE TUP pl
      (sr2lnkrtTuAsWP7eXs pl) μ' := by
  have hpl := H.hpl
  have hlay : Sr2lnkrtTuTLLay h B0 E pl := by
    rw [hpl]; exact sr2lnkrtTuAsNU5_lay Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB
      (sr2lnkrtTuAsPL1S0 B0 z done0) H.hS H.hE
  have T := sr2lnkrtTuAsWP7c_ties Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB
    (sr2lnkrtTuAsPL1S0 B0 z done0)
  have C := sr2lnkrtTuAsWP7c_csr Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB
    (sr2lnkrtTuAsPL1S0 B0 z done0) PP.hlr
  have SH := sr2lnkrtTuAsWP7c_sh Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB
    (sr2lnkrtTuAsPL1S0 B0 z done0)
  have LB := sr2lnkrtTuAsWP7c_lab Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB
    (sr2lnkrtTuAsPL1S0 B0 z done0)
  have hEoffM : ∀ x < numR, (Sr2lcRd.ofCsr csr).eOff x ≤ (Sr2lcRd.ofCsr csr).eOff (x + 1) := fun x hx => csr.heOff_mono x hx
  have hnT : h.nT = pl.lab.nT := H.hz.trans PP.hzlab
  subst hpl
  have OW := sr2lnkrtTuAsWP7c_ow Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB
    (sr2lnkrtTuAsPL1S0 B0 z done0) hnT H.hoff0 H.hoffS
  obtain ⟨hox, hst, hphc, hloc, hlvc, hDUMJ, hSG, hRz, hyEI, hyED, hyOX, hySt, hyPH, hcls, hnLm, hnI'⟩ := T
  obtain ⟨hyLO, hyLV, hEoffB, h0⟩ := C
  obtain ⟨hshlt, hshR⟩ := SH
  obtain ⟨hpop, hsigLen, hSigV, -⟩ := LB
  obtain ⟨hcr, hcj, hOW, -⟩ := OW
  refine ⟨hlay, PP.hER, by have := PP.hB0; omega, hnT, hox, hst, hphc, hloc, hlvc, hDUMJ, hSG, hyEI, hyED, hyOX, hySt, hyLO,
    hyLV, hyPH, hEoffM, hEoffB, h0, PP.hlr, ?_, sr2lnkrtTuAsWP7e_hX _ H.hER H.hxqE M.hXall M.hXdep, M.hOK, H.hun, ?_, ?_, (fun q _ => Fin.isLt _), ?_, hRz,
    PW.hIW, PW.h2W, PW.hRw, PW.hnI, PW.hItW, hshlt, hshR, PW.hR0W, PW.hedW, ?_, hcr, hcj, fun τ hτ => hOW τ hτ.le, hsigLen, hSigV, ?_, sr2lnkrtTuAsWP7e_cols CO rfl PP.hzlab (by have := PP.hB0; omega)⟩
  · exact sr2lnkrtTuAsWP7e_hxq _ H.hER
  · exact sr2lnkrtTuAsWP7e_mono _ H.hER
  · exact sr2lnkrtTuAsWP7e_nL h _ M.hOK hnT (fun τ hτ => H.hnLab τ hτ) (hnLm.trans hnI'.symm)
  · exact sr2lnkrtTuAsWP7c_hpsi ξ F.nCls
  · exact hpop
  · intro τ hτ
    refine ⟨?_, by rw [hsigLen τ hτ]; exact PW.hnGW⟩
    rw [hpop τ hτ]
    split_ifs <;> first | exact PW.hpInW | exact PW.hpOutW


/-- **B9**: the primed back end `BE` for the pinned `fin`, at any `Tfin` above the back-end time. -/
theorem sr2lnkrtTuAsASME2_B9
    (H : Sr2lnkrtTuAsWP5bHyp Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB
      lim P' d PB D E Zb done0 Λ ks dg Dm pS pG pl)
    {c kb pBe jFR jPOOL jPB K RECE TUP EDG Bud : ℕ} {μ μinit : ℕ → ℤ} {cj : ℕ → ℕ}
    {rclv vofv : ℕ → ℕ → ℕ → ℕ} {inv0 : ℕ → ℕ} {jofv : ℕ → ℕ → ℕ} {R : ℤ → (ℕ → ℤ) → Prop}
    (I : Sr2lnkrtTuAsASMEIn lim P' d csr ξ h z B0 PB D E RECE TUP EDG c kb pBe Bud pl done0 μ μinit off pj cj
      rclv vofv inv0 jofv R)
    {Tfin : ℕ}
    (hT : sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsWP7Fl c kb 4) + ((sr2lnkrtTuAsWP7Js kb).length + 2 +
      sr2lnkrtTuAsWP7Tbe csr pl.π pl.F (Sr2lcRd.ofCsr csr) ξ (sr2lnkrtTuAsWP7cPsi ξ pl.F.nCls) pl.lab
        (sr2lnkrtTuFiIB pl.lab pl.lab.nT) (sr2lnkrtTuFeRB pl.lab pl.lab.nT) pl.nE (sr2lnkrtTuFeSB pl.lab pl.lab.nT)
        (sr2lnkrtTuFiIt pl.lab pl.sh pl.lab.nT)
        (sr2lnkrtTuFeEnt pl.lab (sr2lnkrtTuAsWP7eXs pl) pl.nE pl.R0 pl.nLm pl.cZ)) ≤ Tfin) :
    Sr2lnkrtTuAsWP7bBackEnd lim P' d μ c jFR jPOOL jPB K PB D B0 E 4 RECE TUP numI w h z pl done0
      (sr2lnkrtTuAsTP6Fin (sr2lnkrtTuAsWP7Fl c kb 4) pBe (sr2lnkrtTuAsWP7Js kb)) Tfin
      (fun σ => R (σ.loc 0) σ.mem) := by
  have hER : E ≤ RECE := sr2lnkrtTuAsWP7d_hER I.hEDG I.hRECE
  have W : Sr2lnkrtTuAsWP7bRes (lim := lim) (P' := P') (d := d) csr pl.π pl.F (Sr2lcRd.ofCsr csr) ξ
      (sr2lnkrtTuAsWP7cPsi ξ pl.F.nCls) pl.lab pl.nP (sr2lnkrtTuFiIB pl.lab pl.lab.nT) pl.itm.A pl.ox.A pl.ei.A pl.ed.A RECE
      (sr2lnkrtTuFeRB pl.lab pl.lab.nT) (numR + 1) pl.psEI.c (sr2lnkrtTuFiIt pl.lab pl.sh pl.lab.nT) pl.nE pl.etA pl.lo.A
      pl.lv'.A numJ pl.ph.A (sr2lnkrtTuFeSB pl.lab pl.lab.nT)
      (sr2lnkrtTuFeEnt pl.lab (sr2lnkrtTuAsWP7eXs pl) pl.nE pl.R0 pl.nLm pl.cZ) pl.tt.A TUP pl.st.A c kb 4 pBe jFR jPOOL
      jPB K PB D B0 E μ h z pl done0 R := by
    refine ⟨I.hat, I.hd4, I.hS, I.hsp, I.hkb, by omega, ?_⟩
    intro loc hOut hPre hLoc loc' hc μ' hx hh hfa
    have PP : Sr2lnkrtTuAsWP7cPar csr h z B0 E RECE TUP pl := ⟨hER, I.hlr, I.hB0, I.hzlab⟩
    have M : Sr2lnkrtTuAsWP7cMisc csr TUP RECE pl μ' := ⟨I.hOK, I.hXall, I.hXdep⟩
    have CO := sr2lnkrtTuAsASME_cols' (μ := μ') I.DI hh (H.hz.trans I.hzlab) I.hpjMono I.hpjS I.hpjE I.hoj I.hcj I.hjof I.hE hER
    have BI := sr2lnkrtTuAsASME2_BI Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim P' d PB D E Zb
      done0 Λ ks dg Dm pS pG pl H RECE TUP μ' I.PW PP M CO
    have hF : pl.F = F := by rw [H.hpl]; rfl
    rw [← hF] at BI
    have hlow : ∀ a < TUP, μ' a = μinit a := by
      intro a ha
      have e1 := I.hB0; have e2 := I.hB0PB
      rw [hx a (Or.inl (by omega)) (Or.inl (by omega))]
      exact I.hμlow a ha
    exact sr2lnkrtTuAsWP7b_fact csr (Sr2lcRd.ofCsr csr) ξ _ h z B0 E RECE TUP c 4 pl _ done0 loc loc' μ' hPre (sr2lnkrtTuAsWP7b_loc_of hLoc ⟨hc 4 (by omega), hc _ (by omega), hc _ (by omega), hc _ (by omega)⟩) hc BI hh hfa
      I.hmOW I.hnOW I.howT I.hzT I.PW.hA7 I.PW.hA14 I.PW.hw19
      (sr2lnkrtTuAsWP7b_hR (lim := lim) csr (Sr2lcRd.ofCsr csr) ξ _ RECE TUP Bud pl _ _ μinit μ' I.hB rfl hlow I.hRp)
  have := sr2lnkrtTuAsWP7b_be' csr pl.π pl.F (Sr2lcRd.ofCsr csr) ξ (sr2lnkrtTuAsWP7cPsi ξ pl.F.nCls) pl.lab pl.nP
    (sr2lnkrtTuFiIB pl.lab pl.lab.nT) pl.itm.A pl.ox.A pl.ei.A pl.ed.A RECE (sr2lnkrtTuFeRB pl.lab pl.lab.nT) (numR + 1)
    pl.psEI.c (sr2lnkrtTuFiIt pl.lab pl.sh pl.lab.nT) pl.nE pl.etA pl.lo.A pl.lv'.A numJ pl.ph.A
    (sr2lnkrtTuFeSB pl.lab pl.lab.nT) (sr2lnkrtTuFeEnt pl.lab (sr2lnkrtTuAsWP7eXs pl) pl.nE pl.R0 pl.nLm pl.cZ) pl.tt.A TUP pl.st.A W
  exact ⟨fun loc hOut hPre hL loc' hc μ' hx hh hfa => Ends.mono (this.hfin loc hOut hPre hL loc' hc μ' hx hh hfa) hT (fun _ h => h)⟩

end asm

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# ASM bucket P, depth facts for the NU9 PROGRAM bucket (`ModSr2LayNestedKindRamTuAsASMDepa`)

Prefix `sr2lnkrtTuAsASMDep`. Agent Dep, 2026-12-24.

## TABLE (body -> `sr2lnkrexDep`, all UNIFORM in every argument: levels/lists/numbers only occur in `.v/.c/.tab`, `dep (.tab _ a) = dep a`)
Exact values by `#eval`; the lemmas below prove `<=` versions (all lengths, `nb`, `N`-data irrelevant: the depth of an expression never reads a list length).
* `NxTB .. a b` (eT, eP of NU11_cfg): `<= 28`;  `NxEB .. a b` (eE): `<= 25`.
* `TlEdP .. body` : `<= max 9 (dep body + 7)`; edge block `BqE K (TlEdP .. body)` : `<= dep body + 24`.
* `TWEgB (bEg)`: `<= 21`;  `NU8ClB (bEc)`: `<= 21` (closed in all args).
* `TlErB K sE sPV sN eS eF` : `<= max 20 (dS + 10)` where `dS` bounds `dep (eS a b), dep (eF a b)` for all `a b`.
* `TlEnB ..` : `<= max 22 (dS + 12)`.
* `TlSgB K sN sDD eT eE eP nG` : `<= d + 9` where `d >= 1` bounds all `dep (eT a b), dep (eE a b), dep (eP a b)`.
* the 33 shapes with `par` : `3 + dep e <= sr2lnkrtTuAsASMDepD d dg dr dn dc := 130 + d + dg + dr + dn + dc` where `d` bounds `eT eE eP`, `dg dr dn dc` bound `bEg bEr bEn bEc`.
  Closed shapes: max `110` (KPhE shapes `101`, Cz/ST/Cp/Nl `110`, tt `119`, hdSr.. `<= 30`).
* NU11_cfg: `d = 28`, `dg = dc = 21`, `dr = max 20 (dS+10)`, `dn = max 22 (dS+12)` with `dS` a bound of the data `er_eS8 er_eF8 en_eS8 en_eF8` (T2's choice; mask builders of
  `NxTB/NxEB/NxAnd/NxQB` type give `<= 28`): `sr2lnkrtTuAsASMDep_hDall_cfg`: `3 + dep e <= sr2lnkrtTuAsASMDepD28 dS` (a CONSTANT; no `nb`, no list length).
  RESIDUAL: the mask-builder data depth `dS` is T2's choice (`NxTB/NxEB` builders: `<= 28`; `NxAnd a b` adds nothing beyond `max+1`).
Hence `Dpoly := const` (N-uniform; depth route unaffected). `Dpoly <= c * Y` for any `Y >= 1`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

local macro "depsimp" : tactic => `(tactic| simp [sr2lnkrexDep, sr2lnkrtTuNxTB, sr2lnkrtTuNxEB, sr2lnkrtTuNxMk, sr2lnkrtTuNxMkB, sr2lnkrtEdXPD,
  sr2lnkrtTuNxT0E, sr2lnkrtTuNxT1E, sr2lnkrtEdDtT2, sr2lnkrtEdDtT1, sr2lnkrtTuNxMsE, sr2lnkrtTuNxDiE, sr2lnkrtTuNxDpE, sr2lnkrtTuNxE0E, sr2lnkrtTuNxEdE,
  sr2lnkrexrDigL, sr2lnkrexrSuf, sr2lnkrexrR, Sr2lnkrexrL.nE, sr2lnkrtEdXTE, sr2lnkrtEdXBt, sr2lnkrexmLmd, sr2lnkrexmLdiv, sr2lnkrexmMd])

attribute [local irreducible] sr2lnkrtTuBqE sr2lnkrtTuIpE sr2lnkrtTuKPhE sr2lnkrtTuTlSgB sr2lnkrtTuAsWP1dEdS






local macro "depsimp2" : tactic => `(tactic| simp [sr2lnkrexDep, sr2lnkrtTuNxTB, sr2lnkrtTuNxEB, sr2lnkrtTuNxMk, sr2lnkrtTuNxMkB, sr2lnkrtEdXPD,
  sr2lnkrtTuNxT0E, sr2lnkrtTuNxT1E, sr2lnkrtEdDtT2, sr2lnkrtEdDtT1, sr2lnkrtTuNxMsE, sr2lnkrtTuNxDiE, sr2lnkrtTuNxDpE, sr2lnkrtTuNxE0E, sr2lnkrtTuNxEdE,
  sr2lnkrexrDigL, sr2lnkrexrSuf, sr2lnkrexrR, Sr2lnkrexrL.nE, sr2lnkrtEdXTE, sr2lnkrtEdXBt, sr2lnkrexmLmd, sr2lnkrexmLdiv, sr2lnkrexmMd,
  sr2lnkrtTuPfRd, sr2lnkrtEdStI25, sr2lnkrtEdStHE, sr2lnkrexeEncL, sr2lnkrexeEnc, sr2lnkrtTuNxIvE, sr2lnkrtTuTlEw, sr2lnkrtTuPfE, sr2lnkrtTuTlEc,
  sr2lnkrtTuTlEdw, sr2lnkrtTuP6E, sr2lnkrtEdStGE, sr2lnkrtEdTtI52, sr2lnkrtTuAsTWInE, sr2lnkrtTuAsTWEgB, sr2lnkrtTuAsNU8ClB, sr2lnkrtEdTtLE])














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
# BLDRT j: back-end length bounds and the `Tend` envelope (`ModSr2LayNestedKindRamTuAsASMBldRTj`)

Agent BLDRT, 2026-12-25. New file. Generic (any CSR, labelling, item words, entry list).
## TABLE
| name | statement | status |
|---|---|---|
| `bldRTj_Tend_eq` | `WP7Tend ..
| `bldRTj_Tend_le` | from `TP4BeCount nU mE nSE nE mL nSL numI nT Z Q cR cJ` (at the run's `mE mL`): `WP7Tend ..
`LlQ` sums the donor L-row length of EVERY
entry, and entries are unique per group key `(etup, v', j)` (`FeSt`), not per donor `(v', j)`: one donor row in two tuples is counted twice.
Sound forms: `bldRTj_LlList_FeEnt` (`≤ nE * 2^w`) or, with distinct `(v', j)` over `ent`, `≤ lOff (numR*numJ)` (needs that extra hypothesis).
-/
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
namespace APSPResearch.Modular.SharedRows
open Light Finset

variable {numR numI numJ w nPv : ℕ}

/-- One item's read range is one csr E-row (or empty for a dead label). -/
theorem bldRTj_ElHiLo {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0)
    (lab : Sr2ltmLab numR numJ nPv) (sh : ℕ → ℕ → ℕ → ℕ) (nT u : ℕ) :
    sr2lnkrtTuElHi (Sr2lcRd.ofCsr csr) (sr2lnkrtTuFiIt lab sh nT) u -
      sr2lnkrtTuElLo (Sr2lcRd.ofCsr csr) (sr2lnkrtTuFiIt lab sh nT) u ≤ inst.capA := by
  unfold sr2lnkrtTuElHi sr2lnkrtTuElLo
  have h2 : sr2lnkrtTuFiIt lab sh nT u 2 =
      (lab.vOf (sr2lnkrtTuFiT lab nT u)
        ((u - sr2lnkrtTuFiIB lab (sr2lnkrtTuFiT lab nT u)) / lab.nLab (sr2lnkrtTuFiT lab nT u))
        ((u - sr2lnkrtTuFiIB lab (sr2lnkrtTuFiT lab nT u)) % lab.nLab (sr2lnkrtTuFiT lab nT u))).elim 0
        fun v => v.val + 1 := by
    simp [sr2lnkrtTuFiIt]
  rw [h2]
  cases (lab.vOf (sr2lnkrtTuFiT lab nT u)
        ((u - sr2lnkrtTuFiIB lab (sr2lnkrtTuFiT lab nT u)) / lab.nLab (sr2lnkrtTuFiT lab nT u))
        ((u - sr2lnkrtTuFiIB lab (sr2lnkrtTuFiT lab nT u)) % lab.nLab (sr2lnkrtTuFiT lab nT u))) with
  | none =>
    simp only [Option.elim, sr2lnkrtTuElEox, Sr2lcRd.ofCsr]
    simp [csr.heOff_zero]
  | some v =>
    simp only [Option.elim, sr2lnkrtTuElEox, Sr2lcRd.ofCsr]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    exact SrListCsr.row_eLen_le csr v

/-- **`hmE`**: the E records of `nU` items fit in `nU * capA`. -/
theorem bldRTj_ElList_len {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0)
    (lab : Sr2ltmLab numR numJ nPv) (sh : ℕ → ℕ → ℕ → ℕ) (nT nU : ℕ) :
    (sr2lnkrtTuElList (Sr2lcRd.ofCsr csr) (sr2lnkrtTuFiIt lab sh nT) nU).length ≤ nU * inst.capA := by
  induction nU with
  | zero => simp [sr2lnkrtTuElList]
  | succ n ih =>
    unfold sr2lnkrtTuElList at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.length_append]
    have h1 := bldRTj_ElHiLo csr lab sh nT n
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map, List.length_range]
    rw [Nat.succ_mul]
    omega




theorem bldRTj_TlFr_eq (F0 nI : ℕ) (cR cJ : ℕ → ℕ) (nT : ℕ) :
    sr2lnkrtTuTlFr F0 nI cR cJ nT = F0 + ∑ τ ∈ range nT, (nI * cJ τ + cR τ + cR τ * cJ τ + 2) := by
  induction nT with
  | zero => simp [sr2lnkrtTuTlFr]
  | succ n ih =>
    rw [sum_range_succ, sr2lnkrtTuTlFr, ih]
    unfold sr2lnkrtTuTwEnd
    ring

theorem bldRTj_Tend_eq {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0)
    (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) (ξ ψ : ℕ → ZMod (2 ^ w))
    (lab : Sr2ltmLab numR numJ nPv) (nU RECE nSE nSL : ℕ) (it : ℕ → ℕ → ℕ)
    (ent : List (Sr2lcEdge numR numJ nPv × ℕ × ℕ × ℕ)) :
    sr2lnkrtTuAsWP7Tend csr π F rd ξ ψ lab nU RECE nSE nSL it ent =
      RECE + 28 * (sr2lnkrtTuElList rd it nU).length + 22 * (sr2lnkrtTuLlList csr π F ξ ψ ent).length
        + 3 * nSE + 3 * nSL + 16 + ∑ τ ∈ range lab.nT, (numI * lab.cJ τ + lab.cR τ + lab.cR τ * lab.cJ τ + 2) := by
  unfold sr2lnkrtTuAsWP7Tend
  rw [bldRTj_TlFr_eq]
  unfold sr2lnkrtTuBeF0 sr2lnkrtTuLpEnd sr2lnkrtTuEpEnd
  omega

/-- **The `Tend` envelope** from the back-end count bundle at the run's own lengths. -/
theorem bldRTj_Tend_le {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0)
    (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) (ξ ψ : ℕ → ZMod (2 ^ w))
    (lab : Sr2ltmLab numR numJ nPv) (nU RECE nSE nSL : ℕ) (it : ℕ → ℕ → ℕ)
    (ent : List (Sr2lcEdge numR numJ nPv × ℕ × ℕ × ℕ)) {nE Z Q : ℕ}
    (BC : Sr2lnkrtTuAsTP4BeCount nU (sr2lnkrtTuElList rd it nU).length nSE nE
      (sr2lnkrtTuLlList csr π F ξ ψ ent).length nSL numI lab.nT Z Q lab.cR lab.cJ) :
    sr2lnkrtTuAsWP7Tend csr π F rd ξ ψ lab nU RECE nSE nSL it ent ≤ RECE + 64 * Z + 16 := by
  rw [bldRTj_Tend_eq]
  have hs : ∑ τ ∈ range lab.nT, (numI * lab.cJ τ + lab.cR τ + lab.cR τ * lab.cJ τ + 2) =
      numI * ∑ τ ∈ range lab.nT, lab.cJ τ + ∑ τ ∈ range lab.nT, lab.cR τ +
        ∑ τ ∈ range lab.nT, lab.cR τ * lab.cJ τ + 2 * lab.nT := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    simp [sum_add_distrib, mul_comm]
  rw [hs]
  have := BC.h2; have := BC.h3; have := BC.h5; have := BC.h6; have := BC.h7; have := BC.h8
  have := BC.h10; have := BC.h11
  omega

end APSPResearch.Modular.SharedRows

end
end

module

public import Submission.M119
public import Submission.M140
public import Submission.M152
public import Submission.M160
public import Submission.M165
public import Submission.M166
public import Submission.M167
public import Submission.M169
public import Submission.M171
public import Submission.M172
public import Submission.M186
public import Submission.M191
public meta import Submission.M3
public import Submission.M350
public import Submission.M351
public import Submission.M68
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# W16(a) affine kind RAM, wEdges: frame tables and the core call (`ModSr2LayAffineKindRamEdDoneH6`)

Prefix `sr2lake9`. `sr2lake9_frame_tabs`: from `Sr2lcFrameLoc μ OUT END menu F` the BIN and ROW
tables are stored, and lie below `END`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lake9_tab_idx {numR nP : ℕ} (hR : 0 < numR) (hP : 0 < nP) :
    (numR - 1) * nP + (nP - 1) = numR * nP - 1 := by
  obtain ⟨r, rfl⟩ : ∃ r, numR = r + 1 := ⟨numR - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, nP = q + 1 := ⟨nP - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.succ_mul, Nat.mul_succ]
  omega

theorem sr2lake9_bin_end {numR numJ nP : ℕ} {μ : ℕ → ℤ} {OUT END BIN : ℕ}
    {menu : List (List IncFactor × ℕ)} {F : Sr2lcFrame numR numJ nP}
    (h : Sr2lcFrameLoc μ OUT END menu F) (hOE : OUT + 12 ≤ END) (hB : μ (OUT + 5) = (BIN : ℤ))
    (hR : 0 < numR) (hP : 0 < nP) : BIN + numR * nP ≤ END := by
  by_contra hc
  have hlt := sr2lake9_tab_idx hR hP
  have hmn : 0 < numR * nP := Nat.mul_pos hR hP
  set a0 := BIN + (numR * nP - 1) with ha0
  have hag : ∀ b, OUT ≤ b → b < END → Function.update μ a0 (μ a0 + 1) b = μ b := fun b h1 h2 =>
    Function.update_of_ne (by omega) _ _
  obtain ⟨ie, B2, R2, M2, P2, C2, -, -, -, -, -, -, b5, -, -, -, -, -, -, -, hbin, -, -, -⟩ :=
    h _ hag
  rw [Function.update_of_ne (by omega), hB] at b5
  have hB2 : B2 = BIN := by exact_mod_cast b5.symm
  have h1 := hbin ⟨numR - 1, by omega⟩ ⟨nP - 1, by omega⟩
  rw [hB2] at h1
  obtain ⟨ie', B3, R3, M3, P3, C3, -, -, -, -, -, -, b5', -, -, -, -, -, -, -, hbin0, -, -, -⟩ :=
    h μ (fun _ _ _ => rfl)
  rw [hB] at b5'
  have hB3 : B3 = BIN := by exact_mod_cast b5'.symm
  have h2 := hbin0 ⟨numR - 1, by omega⟩ ⟨nP - 1, by omega⟩
  rw [hB3] at h2
  have e : BIN + (numR - 1) * nP + (nP - 1) = a0 := by omega
  rw [e] at h1 h2
  rw [Function.update_self] at h1
  omega

theorem sr2lake9_row_end {numR numJ nP : ℕ} {μ : ℕ → ℤ} {OUT END ROW : ℕ}
    {menu : List (List IncFactor × ℕ)} {F : Sr2lcFrame numR numJ nP}
    (h : Sr2lcFrameLoc μ OUT END menu F) (hOE : OUT + 12 ≤ END) (hB : μ (OUT + 6) = (ROW : ℤ))
    (hR : 0 < numR) (hP : 0 < nP) : ROW + numR * nP ≤ END := by
  by_contra hc
  have hlt := sr2lake9_tab_idx hR hP
  have hmn : 0 < numR * nP := Nat.mul_pos hR hP
  set a0 := ROW + (numR * nP - 1) with ha0
  have hag : ∀ b, OUT ≤ b → b < END → Function.update μ a0 (μ a0 + 1) b = μ b := fun b h1 h2 =>
    Function.update_of_ne (by omega) _ _
  obtain ⟨ie, A2, B2, M2, P2, C2, -, -, -, -, -, -, -, b5, -, -, -, -, -, -, -, hbin, -, -⟩ :=
    h _ hag
  rw [Function.update_of_ne (by omega), hB] at b5
  have hB2 : B2 = ROW := by exact_mod_cast b5.symm
  have h1 := hbin ⟨numR - 1, by omega⟩ ⟨nP - 1, by omega⟩
  rw [hB2] at h1
  obtain ⟨ie', A3, B3, M3, P3, C3, -, -, -, -, -, -, -, b5', -, -, -, -, -, -, -, hbin0, -, -⟩ :=
    h μ (fun _ _ _ => rfl)
  rw [hB] at b5'
  have hB3 : B3 = ROW := by exact_mod_cast b5'.symm
  have h2 := hbin0 ⟨numR - 1, by omega⟩ ⟨nP - 1, by omega⟩
  rw [hB3] at h2
  have e : ROW + (numR - 1) * nP + (nP - 1) = a0 := by omega
  rw [e] at h1 h2
  rw [Function.update_self] at h1
  omega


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
# W16(a) affine kind RAM, wEdges: the core call fact (`ModSr2LayAffineKindRamEdDoneH7`)

Prefix `sr2lake9`. `sr2lake9_callCore`: the `hCore` hypothesis of `sr2lake8_body_meets`, from the
explicit core `sr2lake8k_core` (or any `Sr2lake6CoreSpecE`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lake9_blk_lt {x i dX M : ℕ} (hx : x + 1 ≤ M) (hi : i < dX) : x * dX + i < M * dX := by
  have := Nat.mul_le_mul_right dX hx
  rw [Nat.add_mul] at this
  omega

theorem sr2lake9_idx_lt {v a numR nP : ℕ} (hv : v < numR) (ha : a < nP) :
    v * nP + a + 1 ≤ numR * nP := by
  have := Nat.mul_le_mul_right nP (show v + 1 ≤ numR by omega)
  rw [Nat.add_mul] at this
  omega

theorem sr2lake9_callCore {code : ℕ → List Stmt}
    {need : Sr2lakLay → ℕ → ℕ → ℕ → ℕ → Need} {T bnd : Sr2lakLay → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Sr2lake6CoreSpecE code need T bnd) {P R : Program} {b : ℕ} (hcode : Sr2lkrgCode code P b)
    {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} {η : ℚ} {lim : Limits} {d N : ℕ} {es : List ℕ}
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    {csr : SrListCsr inst μ} {π : Fin numJ → Fin nP} {POOL SLOTS OUTC PA LAY PT RL O EB EDG : ℕ}
    (hPre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUTC)
    (φ : Sr2lakDig (sr2lakLay L n η N es)) (F : Sr2lcFrame numR numJ nP) {menu : List (List IncFactor × ℕ)}
    (v₀ : Fin numR) (j₀ : Fin numJ) (hR0 : 0 < numR) (hP0 : 0 < nP)
    (hOUTC : OUTC < EDG) (hEP : EDG ≤ PA) (hPL : PA ≤ LAY)
    (hLAY : LAY + (sr2lakqLay (sr2lakLay L n η N es)).length ≤ PT)
    (hRL : sr2lakptEnd2 PT numR nP numJ (sr2lakLay L n η N es).nB (sr2lakLay L n η N es).dX
      (sr2lakLay L n η N es).dZ = RL)
    (hO : sr2lake4RelEnd (sr2lakLay L n η N es) RL = O)
    {μ4 μ5 μ6 : ℕ → ℤ} {BIN ROW END : ℕ} (h4 : ∀ a < PA, μ4 a = μ a)
    (hseg4 : Seg μ4 LAY (sr2lakqLay (sr2lakLay L n η N es))) (h5 : ∀ a < PT, μ5 a = μ4 a)
    (hpt : Sr2lakptAt μ5 PT (sr2lakLay L n η N es) φ numR π) (h6 : ∀ a < RL, μ6 a = μ5 a)
    (hrel : Sr2lake4RelAt μ6 RL φ) (hB : μ6 (PA + 5) = (BIN : ℤ)) (hRw : μ6 (PA + 6) = (ROW : ℤ))
    (hPE : PA ≤ END) (hEL : END ≤ LAY) (hfr : Sr2lcFrameLoc μ6 PA END menu F)
    (hELc : (sr2lkrgEL inst π (fun P => (F.bin P).val) (fun P => (F.row P).val)).length ≤ EB)
    (hok : (need (sr2lakLay L n η N es) numR numJ nP EB).Ok lim O d) :
    Meets lim (P ++ R) b d
      (sr2lake6CoreArgs numR numJ nP BIN ROW csr.L_OFF POOL LAY (sr2lakLay L n η N es).nTy
        (sr2lakptCXP PT numR nP numJ (sr2lakLay L n η N es).nB)
        (sr2lakptCKP PT numR nP numJ (sr2lakLay L n η N es).nB (sr2lakLay L n η N es).dX)
        RL OUTC O EB) μ6 (T (sr2lakLay L n η N es) numR numJ nP EB)
      (fun res μ' => ∃ CLS END' : ℕ, res = (END' : ℤ) ∧ μ' OUTC = (CLS : ℤ) ∧
        O + 1 + 5 * (sr2lcEdges inst π F).card ≤ CLS ∧ CLS ≤ END' ∧
        END' ≤ O + bnd (sr2lakLay L n η N es) numR numJ nP EB ∧
        Sr2lcEdgesLoc μ' O CLS (sr2lakLay L n η N es).nTy END' inst π F
          (sr2lagLab φ π v₀ j₀).etup (sr2lake4Cls φ) ∧ ∀ a < O, a ≠ OUTC → μ' a = μ6 a) := by
  have hPTR : PT ≤ RL := by rw [← hRL]; unfold sr2lakptEnd2 sr2lakptEnd; omega
  have hRLO : RL ≤ O := by rw [← hO]; unfold sr2lake4RelEnd; omega
  have hb6 : ∀ a < OUTC, μ6 a = μ a := fun a ha => by
    rw [h6 a (by omega), h5 a (by omega), h4 a (by omega)]
  have hPre6 := sr2lcmPreMove_pre hPre hb6 le_rfl
  have hhdr := sr2lake8_hdr_in (hfr)
  have hbe := sr2lake9_bin_end hfr hhdr hB hR0 hP0
  have hre := sr2lake9_row_end hfr hhdr hRw hR0 hP0
  obtain ⟨ie, B3, R3, M3, P3, C3, -, -, -, -, -, -, b5, b6, -, -, -, -, -, -, hbin, hrow, -, -⟩ := hfr μ6 (fun _ _ _ => rfl)
  have hB3 : B3 = BIN := by rw [hB] at b5; exact_mod_cast b5.symm
  have hR3 : R3 = ROW := by rw [hRw] at b6; exact_mod_cast b6.symm
  subst B3 R3
  have hlr := hPre6.room.lrange
  set csr6 := sr2lcmPreMove hPre hb6 with hcsr6
  have hL : ∀ (v' : Fin numR) (j : Fin numJ), (inst.L v' j).Nonempty ↔
      μ6 (csr.L_OFF + (v'.val * numJ + j.val)) < μ6 (csr.L_OFF + (v'.val * numJ + j.val + 1)) := by
    intro v' j
    have hs := sr2lake9_idx_lt v'.isLt j.isLt
    have hs0 : v'.val * numJ + j.val ≤ numR * numJ := by omega
    have e1 := csr6.hlOff_mem _ hs0
    have e2 := csr6.hlOff_mem _ hs
    have := sr2lb_L_ne_iff csr6 hlr v' j
    rw [show csr.L_OFF = csr6.L_OFF from rfl, e1, e2]
    simpa using this
  have hpool : ∀ j : Fin numJ, μ6 (POOL + j.val) = ((π j).val : ℤ) := by
    obtain ⟨hp1, -⟩ := hPre6.pool
    exact hp1
  have hLO : csr.L_OFF + numR * numJ < OUTC := by
    refine hPre.room.below _ ?_
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
  have hPO : POOL + numJ ≤ OUTC := hPre.pool_below
  have hseg6 : Seg μ6 LAY (sr2lakqLay (sr2lakLay L n η N es)) := fun i hi => by
    rw [h6 _ (by omega), h5 _ (by omega), hseg4 i hi]
  have hCXR : sr2lakptCXP PT numR nP numJ (sr2lakLay L n η N es).nB +
      numR * nP * (sr2lakLay L n η N es).dX ≤ RL := by
    rw [← hRL]; unfold sr2lakptEnd2 sr2lakptCXP; omega
  have hCKR : sr2lakptCKP PT numR nP numJ (sr2lakLay L n η N es).nB (sr2lakLay L n η N es).dX +
      numR * nP * (sr2lakLay L n η N es).dZ ≤ RL := by
    rw [← hRL]; unfold sr2lakptEnd2 sr2lakptCKP; omega
  have hcx : ∀ (v : Fin numR) (a : Fin nP) (i : Fin (sr2lakLay L n η N es).dX),
      μ6 (sr2lakptCXP PT numR nP numJ (sr2lakLay L n η N es).nB +
        (v.val * nP + a.val) * (sr2lakLay L n η N es).dX + i.val) =
        ((sr2lagCX φ (sr2lagU φ v.val a.val) i).val : ℤ) := by
    intro v a i
    have hlt := sr2lake9_blk_lt (sr2lake9_idx_lt v.isLt a.isLt) i.isLt
    rw [h6 _ (by omega)]
    exact hpt.cx v a i
  have hck : ∀ (v : Fin numR) (a : Fin nP) (i : Fin (sr2lakLay L n η N es).dZ),
      μ6 (sr2lakptCKP PT numR nP numJ (sr2lakLay L n η N es).nB (sr2lakLay L n η N es).dX +
        (v.val * nP + a.val) * (sr2lakLay L n η N es).dZ + i.val) =
        ((sr2lagCK φ (sr2lagU φ v.val a.val) (sr2lagV φ v.val a.val) i).val : ℤ) := by
    intro v a i
    have hlt := sr2lake9_blk_lt (sr2lake9_idx_lt v.isLt a.isLt) i.isLt
    rw [h6 _ (by omega)]
    exact hpt.ck v a i
  have hbin' : ∀ (v : Fin numR) (a : Fin nP), μ6 (BIN + (v.val * nP + a.val)) = ((F.bin (v, a)).val : ℤ) :=
    fun v a => by rw [← Nat.add_assoc]; exact hbin v a
  have hrow' : ∀ (v : Fin numR) (a : Fin nP), μ6 (ROW + (v.val * nP + a.val)) = ((F.row (v, a)).val : ℤ) :=
    fun v a => by rw [← Nat.add_assoc]; exact hrow v a
  have := hC P b hcode lim d inst π F (sr2lakLay L n η N es) φ v₀ j₀ μ6 BIN ROW csr.L_OFF POOL LAY
    (sr2lakptCXP PT numR nP numJ (sr2lakLay L n η N es).nB)
    (sr2lakptCKP PT numR nP numJ (sr2lakLay L n η N es).nB (sr2lakLay L n η N es).dX) RL OUTC O EB
    hbin' hrow' hL hpool hELc hseg6 hcx hck hrel (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) hok
  exact (this.append R).mono le_rfl fun r μ' hr => by
    obtain ⟨CLS, END', h1, h2, -, h3, h4', h5', h6', h7'⟩ := hr
    exact ⟨CLS, END', h1, h2, h3, h4', h5', h6', h7'⟩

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
# W16(a) affine kind RAM, wEdges: the body with the real call facts (`ModSr2LayAffineKindRamEdDoneH8`)

Prefix `sr2lake9`. `sr2lake9_body`: `sr2lake8_body_meets` with the five call facts built from the
contracts (H2..H7). All the numeric and layout facts are hypotheses.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lake9_body {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} {η : ℚ} {P0 R : Program}
    {lim : Limits} {p d : ℕ} {x : Sr2lake8Ix}
    (hp : (P0 ++ R)[p]? = some (sr2lake8Body x)) (hcp : (P0 ++ R)[x.iCp]? = some sr2crCopyBody)
    {iDiv iPow iLog : ℕ}
    (hp17 : (P0 ++ R)[x.iP17]? = some (sr2lnkrexBody 2 1 iDiv iPow iLog sr2lake6P17E))
    (hdiv : (P0 ++ R)[iDiv]? = some srDivNatBody) (hpow : (P0 ++ R)[iPow]? = some paPow2Body)
    (hlog : (P0 ++ R)[iLog]? = some srLog2Body)
    -- the callees
    {needF : List ℕ → Need} {TF : ℕ → List ℕ → ℕ}
    (hFrC : Sr2lakrfWFrame S L n η P0 x.iFr x.np x.cF x.dF (sr2lake0Par L n η) needF TF)
    (QL : Sr2lake0LayW S L n)
    (hLayCode : ∀ j < (QL.code η x.iLay).length, P0[x.iLay + j]? = (QL.code η x.iLay)[j]?)
    {X : Sr2lakptExt} (hX : Sr2lakptCoreSpec X)
    (hPtsCode : Sr2lakptCode (sr2lakptCCode X (sr2lakptSk L.nb (sr2lakTys L n))) P0 x.iPts)
    {relCode : ℕ → List Stmt} {relNeed : List ℕ → Need} {TR : ℕ → List ℕ → ℕ}
    (hRelS : Sr2lake4RelSpec S L n η relCode relNeed TR) (hRelCode : Sr2lakptCode relCode P0 x.iRel)
    {coreCode : ℕ → List Stmt} {coreNeed : Sr2lakLay → ℕ → ℕ → ℕ → ℕ → Need}
    {coreT coreBnd : Sr2lakLay → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hCoreS : Sr2lake6CoreSpecE coreCode coreNeed coreT coreBnd)
    (hCoreCode : Sr2lkrgCode coreCode P0 x.iCore)
    -- the data
    {N numR numI numJ w nP POOL SLOTS FR OUTC EDG : ℕ} {es : List ℕ} (hm : es.length = x.m)
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    {π : Fin numJ → Fin nP}
    (hPre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUTC)
    (hR0 : 0 < numR) (hJ0 : 0 < numJ)
    (φf : Fin (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).rad)
    (hpe : (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φf) ≤
      (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).peB)
    (hdig : Sr2lcDigitsAt μ FR (sr2lcDigits φf))
    (hFRnd : FR + (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ OUTC)
    (φ : Sr2lakDig (sr2lakLay L n η N es)) (hdigs : sr2lcDigits φ = sr2lcDigits φf)
    (F : Sr2lcFrame numR numJ nP)
    (hfrm : ∀ (μ : ℕ → ℤ) (OUT END : ℕ),
      Sr2lcFrameLoc μ OUT END (sr2lakMenu L n)
        ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).frame φf) →
        Sr2lcFrameLoc μ OUT END (sr2lakMenu L n) F)
    {bnd PB PA LAY SC PT RL O Bd EB NC WB : ℕ}
    (hPB : EDG + bnd = PB) (hPA : PB + x.np = PA)
    (hLAY : PA + sr2lkrwBnd x.cF x.dF (sr2lkrwPs N numR numI numJ w) = LAY)
    (hSC : LAY + sr2lkrwBnd x.cL x.dL (sr2lkrwPs N numR numI numJ w) = SC)
    (hSCb : (sr2lakqLay (sr2lakLay L n η N es)).length ≤
      sr2lkrwBnd x.cL x.dL (sr2lkrwPs N numR numI numJ w))
    (hPT : LAY + (sr2lakqLay (sr2lakLay L n η N es)).length = PT)
    (hRL : sr2lakptEnd2 PT numR nP numJ (sr2lakLay L n η N es).nB (sr2lakLay L n η N es).dX
      (sr2lakLay L n η N es).dZ = RL)
    (hO : sr2lake4RelEnd (sr2lakLay L n η N es) RL = O)
    (hEB : sr2lake8EB numR numJ (sr2lakLay L n η N es) = EB)
    (hlabS : 0 < (sr2lakLay L n η N es).labS) (hlabT : 0 < (sr2lakLay L n η N es).labT)
    (hEBc : (sr2lcEdges inst π F).card ≤ EB) (hNC : (sr2lake4Cls φ).length ≤ NC)
    (hbnd : 1 + 5 * EB + (1 + (1 + x.nTy) * NC) ≤ bnd)
    (hOUTC : OUTC < EDG) (hnp : LAY + x.np ≤ lim.space)
    (hSCw : (SC : ℤ) ≤ lim.word) (h4np : 4 ≤ x.np)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 ≤ lim.depth)
    (hsp : O + Bd ≤ lim.space) (hsp17 : O + sr2lake6P17D ≤ lim.space)
    (hWB : O + Bd + EB + 17 ^ (sr2lakLay L n η N es).dX + 17 ^ (sr2lakLay L n η N es).dZ +
      (sr2lakLay L n η N es).dX + (sr2lakLay L n η N es).dZ + x.np + x.nTy + 100 ≤ WB)
    (hWn : (WB : ℤ) ≤ lim.word)
    (hWF : (((x.cF + 1) * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ (x.dF + 1) : ℕ) : ℤ) ≤ lim.word)
    (hWL : (((x.cL + 1) * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ (x.dL + 1) : ℕ) : ℤ) ≤ lim.word)
    (hnpx : x.np = sr2lake0Np L) (hnTy : (sr2lakLay L n η N es).nTy = x.nTy) (hη : 0 < η)
    (hsegP : Seg μ PB (sr2lake0Par L n η N es))
    -- needs of the callees
    (hokF : (needF (sr2lkrwPs N numR numI numJ w)).Ok lim (LAY + x.np) (d + 1))
    (hokL : (QL.need η [N]).Ok lim SC (d + 1))
    (hokR : (relNeed [N, numR, numI, numJ, 2 ^ w]).Ok lim RL (d + 1))
    (hokC : (coreNeed (sr2lakLay L n η N es) numR numJ nP EB).Ok lim O (d + 1))
    (hstd : Std lim) (hdp : d + 1 + 12 ≤ lim.depth)
    (hBd : coreBnd (sr2lakLay L n η N es) numR numJ nP EB ≤ Bd)
    (hty : ∀ β < (sr2lakLay L n η N es).nB,
      (sr2lakLay L n η N es).blkTy β < (sr2lakLay L n η N es).nTy)
    (hJT : (sr2lakLay L n η N es).JT ≤ (sr2lakLay L n η N es).dX + (sr2lakLay L n η N es).SP)
    (hcw : PT + sr2lakptCCells X numR nP numJ (sr2lakLay L n η N es) +
      sr2lakptCWord X numR nP numJ (sr2lakLay L n η N es) ≤ lim.space)
    (hELc : (sr2lkrgEL inst π (fun P => (F.bin P).val) (fun P => (F.row P).val)).length ≤ EB) :
    Meets lim (P0 ++ R) p d
      (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [(PB : ℤ)]) μ
      (sr2lake8T x (TF N es) (QL.T η N es) (sr2lakptCTime X numR nP numJ (sr2lakLay L n η N es))
        (TR N es) (coreT (sr2lakLay L n η N es) numR numJ nP EB) (sr2lakLay L n η N es).dX
        (sr2lakLay L n η N es).dZ EB NC)
      (fun res μ' => ∃ CLS END : ℕ, res = (END : ℤ) ∧ μ' OUTC = (CLS : ℤ) ∧ EDG ≤ CLS ∧
        CLS ≤ END ∧ END ≤ EDG + bnd ∧
        Sr2lcEdgesLoc μ' EDG CLS (sr2lakLay L n η N es).nTy END inst π F
          (sr2lagLab φ π ⟨0, hR0⟩ ⟨0, hJ0⟩).etup (sr2lake4Cls φ) ∧
        ∀ a < EDG, a ≠ OUTC → μ' a = μ a) := by
  have hOA : OUTC ≤ PA := by omega
  have hdig' : Sr2lcDigitsAt μ FR (sr2lcDigits φ) := by rw [hdigs]; exact hdig
  have hnd : sr2lagND (sr2lakLay L n η N es) =
      (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).nd := by
    have := congrArg List.length hdigs
    simpa [sr2lcDigits] using this
  have hpool : ∀ j : Fin numJ, μ (POOL + j.val) = ((π j).val : ℤ) := hPre.pool.1
  have hPo := hPre.pool_below
  have hlenp : (sr2lake0Par L n η N es).length ≤ x.np := by
    rw [sr2lake0Par_length, hnpx]
  have hPA' : PB + sr2lake0Np L = PA := by rw [← hnpx]; exact hPA
  refine sr2lake8_body_meets (menu := sr2lakMenu L n) (φ := φ) hp hcp hp17 hdiv hpow hlog hm csr hnTy hPB hPA hLAY hSC hSCb hPT hRL hO hEB
    hlabS hlabT hEBc hNC hbnd hOUTC hnp hSCw h4np hsw hd hsp hsp17 hWB hWn hWF hWL ?_ ?_ ?_ ?_ ?_
  · intro μ1 h1 h2
    exact (sr2lake9_callFr hFrC hPre φf hpe hdig hFRnd hOA hPA hLAY hsegP hlenp hokF μ1 h1 h2).mono
      le_rfl fun r μ' hr => by
        obtain ⟨END, e1, e2, e3, e4, e5⟩ := hr
        exact ⟨END, e1, e2, e3, hfrm _ _ _ e4, e5⟩
  · intro μ2 h2
    exact (sr2lake9_callLay QL hLayCode hη hPre.dom hsegP hPA' (by omega)
      (by omega) hokL μ2 h2).append R
  · intro μ4 h4 hseg4
    have hND := hnd
    have hFR1 : FR + sr2lagND (sr2lakLay L n η N es) ≤ OUTC := by rw [hnd]; exact hFRnd
    have := sr2lake9_callPts (R := R) hX hPtsCode hstd hdp hty hJT π φ hdig' (by omega) (by omega)
      hpool (by omega) (by omega) hcw (by omega) μ4 h4 hseg4
    rw [hRL] at this
    exact this
  · intro μ4 μ5 h4 hseg4 h5 _
    have hPTR : PT ≤ RL := by rw [← hRL]; unfold sr2lakptEnd2 sr2lakptEnd; omega
    have hFR1 : FR + sr2lagND (sr2lakLay L n η N es) ≤ OUTC := by rw [hnd]; exact hFRnd
    have := sr2lake9_callRel (R := R) hRelS hRelCode hPre φ hdig' hOA (by omega) hPTR hFR1 (by omega)
      hokR μ4 μ5 h4 hseg4 h5
    rw [hO] at this
    exact this
  · intro μ4 μ5 μ6 BIN ROW END h4 hseg4 h5 hpt h6 hrel hB hRw hPE hEL hfr
    have hP0 : 0 < nP := by
      have := (π ⟨0, hJ0⟩).isLt; omega
    have := sr2lake9_callCore (R := R) hCoreS hCoreCode hPre φ F ⟨0, hR0⟩ ⟨0, hJ0⟩ hR0 hP0 hOUTC
      (by omega) (by omega) (by omega) hRL hO h4 hseg4 h5 hpt h6 hrel hB hRw hPE hEL hfr hELc hokC
    refine this.mono le_rfl fun r μ' hr => ?_
    obtain ⟨CLS, END', e1, e2, e3, e4, e5, e6, e7⟩ := hr
    exact ⟨CLS, END', e1, e2, e3, e4, le_trans e5 (by omega), e6, e7⟩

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
# W16(a) affine kind RAM, wEdges: polynomial-bound combinators (`ModSr2LayAffineKindRamEdDoneH9`)

Prefix `sr2lake9`. `Sr2lake9PB f`: `f ps <= polyBound s k ps` for some `s k`. Closed under sums,
products, constants, and contains the totals of polynomial needs, the head `N + 1`, and
`sr2lkrwBnd c d ps`. The package need is `⟨polyBound s k ps, ..⟩`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

def Sr2lake9PB (f : List ℕ → ℕ) : Prop := ∃ s k : ℕ, ∀ ps, f ps ≤ polyBound s k ps

theorem sr2lake9_pb_mono {f g : List ℕ → ℕ} (h : Sr2lake9PB g) (hfg : ∀ ps, f ps ≤ g ps) :
    Sr2lake9PB f := by
  obtain ⟨s, k, h⟩ := h
  exact ⟨s, k, fun ps => (hfg ps).trans (h ps)⟩

theorem sr2lake9_pb_add {f g : List ℕ → ℕ} (hf : Sr2lake9PB f) (hg : Sr2lake9PB g) :
    Sr2lake9PB fun ps => f ps + g ps := by
  obtain ⟨s, k, hf⟩ := hf
  obtain ⟨s', k', hg⟩ := hg
  exact ⟨1 + (s + s'), k + k', fun ps => add_le_polyBound (hf ps) (hg ps)⟩

theorem sr2lake9_pb_const (c : ℕ) : Sr2lake9PB fun _ => c := by
  refine ⟨c, 0, fun ps => ?_⟩
  simp only [polyBound, pow_zero, mul_one]
  exact Nat.lt_two_pow_self.le

theorem sr2lake9_pb_mul {f g : List ℕ → ℕ} (hf : Sr2lake9PB f) (hg : Sr2lake9PB g) :
    Sr2lake9PB fun ps => f ps * g ps := by
  obtain ⟨s, k, hf⟩ := hf
  obtain ⟨s', k', hg⟩ := hg
  refine ⟨s + s', k + k', fun ps => ?_⟩
  calc f ps * g ps ≤ polyBound s k ps * polyBound s' k' ps := Nat.mul_le_mul (hf ps) (hg ps)
    _ = polyBound (s + s') (k + k') ps := by
      simp only [polyBound, pow_add]; ring

theorem sr2lake9_pb_head : Sr2lake9PB fun ps => ps.getD 0 0 + 1 := by
  refine ⟨0, 1, fun ps => ?_⟩
  have := sr2lkrw_getD_le ps 0
  simpa [polyBound] using this

theorem sr2lake9_pb_pow {f : List ℕ → ℕ} (hf : Sr2lake9PB f) (k : ℕ) :
    Sr2lake9PB fun ps => f ps ^ k := by
  induction k with
  | zero => simpa using sr2lake9_pb_const 1
  | succ k ih => simpa [pow_succ] using sr2lake9_pb_mul ih hf

theorem sr2lake9_pb_sum : Sr2lake9PB fun ps => sr2lkrwSum ps := by
  refine ⟨5, 1, fun ps => ?_⟩
  unfold sr2lkrwSum
  have := sr2lkrw_getD_le ps 0; have := sr2lkrw_getD_le ps 1; have := sr2lkrw_getD_le ps 2
  have := sr2lkrw_getD_le ps 3; have := sr2lkrw_getD_le ps 4
  simp only [polyBound, pow_one]; omega

theorem sr2lake9_pb_bnd (c d : ℕ) : Sr2lake9PB fun ps => sr2lkrwBnd c d ps :=
  sr2lake9_pb_mul (sr2lake9_pb_const c) (sr2lake9_pb_pow sr2lake9_pb_sum d)

theorem sr2lake9_pb_need {need : List ℕ → Need} (h : PolyNeedN need) :
    Sr2lake9PB fun ps => (need ps).word + (need ps).cells + (need ps).depth := by
  obtain ⟨s, k, h⟩ := h
  refine ⟨2 + 3 * s, k, fun ps => ?_⟩
  obtain ⟨a, b, c⟩ := h ps
  have : 3 * polyBound s k ps ≤ polyBound (2 + 3 * s) k ps := by
    simp only [polyBound]
    have : 3 ≤ 2 ^ 2 := by norm_num
    calc 3 * (2 ^ s * _) ≤ 2 ^ 2 * (2 ^ s * _) := Nat.mul_le_mul_right _ this
      _ ≤ 2 ^ (2 + 3 * s) * _ := by
        rw [← mul_assoc, ← pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  beta_reduce
  omega

/-- A need given by one polynomial. -/
def sr2lake9NeedOf (s k : ℕ) (ps : List ℕ) : Need :=
  ⟨polyBound s k ps, polyBound s k ps, polyBound s k ps⟩

theorem sr2lake9_needOf_poly (s k : ℕ) : PolyNeedN (sr2lake9NeedOf s k) :=
  ⟨s, k, fun _ => ⟨le_rfl, le_rfl, le_rfl⟩⟩

/-- `[N]`-needs read through the head. -/
theorem sr2lake9_pb_headNeed {need : List ℕ → Need} (h : PolyNeedN need) :
    Sr2lake9PB fun ps => (need [ps.getD 0 0]).word + (need [ps.getD 0 0]).cells +
      (need [ps.getD 0 0]).depth := by
  obtain ⟨s, k, h⟩ := h
  have hb : Sr2lake9PB fun ps => (need [ps.getD 0 0]).word + (need [ps.getD 0 0]).cells +
      (need [ps.getD 0 0]).depth := by
    refine ⟨2 + 3 * s, k, fun ps => ?_⟩
    obtain ⟨a, b, c⟩ := h [ps.getD 0 0]
    have hg := sr2lkrw_getD_le ps 0
    have hp : polyBound s k [ps.getD 0 0] ≤ polyBound s k ps := by
      simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg _)
    have : 3 * polyBound s k ps ≤ polyBound (2 + 3 * s) k ps := by
      simp only [polyBound]
      have : 3 ≤ 2 ^ 2 := by norm_num
      calc 3 * (2 ^ s * _) ≤ 2 ^ 2 * (2 ^ s * _) := Nat.mul_le_mul_right _ this
        _ ≤ 2 ^ (2 + 3 * s) * _ := by
          rw [← mul_assoc, ← pow_add]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    beta_reduce
    omega
  exact hb

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, wEdges: the package parts and code (`ModSr2LayAffineKindRamEdDoneH10`)

Prefix `sr2lake9`. `Sr2lake9PtB`: the point-data bundle's polynomial-shaped bounds.
`Sr2lake9Parts`: the callee packages. `sr2lake9Code`: the code layout
`[wrap, body, copy, div, pow, log, p17] ++ fr ++ layw ++ pts ++ rel ++ core`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **Bounds on the point-data bundle** (time at the caps; cells and word polynomial in `N`). -/
def Sr2lake9PtB (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (X : Sr2lakptExt) : Prop :=
  (∃ TP : ℚ → ℕ → List ℕ → ℕ, Sr2lake2Cost S L n TP ∧
    ∀ (η : ℚ) (N : ℕ) (es : List ℕ) (numR numJ nP : ℕ), 0 < η → η ≤ sr2lakEmax L → 1 ≤ N →
      S.dom (es.map (srExchRate N)) → numR ≤ sr2lake8XR S η N es → numJ ≤ sr2lake8XJ S η N es →
      nP ≤ sr2lake8XP S η N es →
      sr2lakptCTime X numR nP numJ (sr2lakLay L n η N es) ≤ TP η N es) ∧
  ∀ η : ℚ, 0 < η → η ≤ sr2lakEmax L → ∃ Cp : ℕ → ℕ, Sr2lakrvPB Cp ∧
    ∀ (N : ℕ) (es : List ℕ) (numR numJ nP : ℕ), 1 ≤ N → S.dom (es.map (srExchRate N)) →
      numR ≤ sr2lake8XR S η N es → numJ ≤ sr2lake8XJ S η N es → nP ≤ sr2lake8XP S η N es →
      sr2lakptCCells X numR nP numJ (sr2lakLay L n η N es) +
        sr2lakptCWord X numR nP numJ (sr2lakLay L n η N es) ≤ Cp N

/-- The callee packages, as hypotheses of the wEdges package. -/
structure Sr2lake9Parts (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) where
  pkF : Sr2lake2Pkg S L n (sr2lake2FrF S L n)
  QL : Sr2lake0LayW S L n
  relCode : ℚ → ℕ → List Stmt
  relNeed : ℚ → List ℕ → Need
  relT : ℚ → ℕ → List ℕ → ℕ
  hrneed : ∀ η : ℚ, 0 < η → PolyNeedN (relNeed η)
  hrspec : ∀ η : ℚ, 0 < η → Sr2lake4RelSpec S L n η (relCode η) (relNeed η) (relT η)
  hrshape : ∀ η : ℚ, 0 < η → ∃ C c K0 : ℕ, ∀ (N : ℕ) (es : List ℕ),
    relT η N es ≤ sr2lake4RelT C c K0 ((sr2laktrRc S L n).lay η N es)
  X : Sr2lakptExt
  hX : Sr2lakptCoreSpec X
  hXB : Sr2lake9PtB S L n X
  codeE : ℕ → ℕ → List Stmt
  CEt : ℕ
  hEt : Sr2lkrgEtSpec codeE CEt
  codeW : ℕ → List Stmt
  CW : ℕ
  hW : Sr2lkrgSpecE codeW CW

section Code

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} (Q : Sr2lake9Parts S L n)

/-- The type skeleton of the point-data code. -/
noncomputable def sr2lake9Sk (L : Sr2LaySpec) (n : ℕ) : Sr2lakLay := sr2lakptSk L.nb (sr2lakTys L n)

def sr2lake9iLay (η : ℚ) (b : ℕ) : ℕ := b + 7 + (Q.pkF.code η (b + 7)).length
def sr2lake9iPts (η : ℚ) (b : ℕ) : ℕ :=
  sr2lake9iLay Q η b + (Q.QL.code η (sr2lake9iLay Q η b)).length
noncomputable def sr2lake9iRel (η : ℚ) (b : ℕ) : ℕ :=
  sr2lake9iPts Q η b + (sr2lakptCCode Q.X (sr2lake9Sk L n) (sr2lake9iPts Q η b)).length
noncomputable def sr2lake9iCore (η : ℚ) (b : ℕ) : ℕ :=
  sr2lake9iRel Q η b + (Q.relCode η (sr2lake9iRel Q η b)).length

/-- The indices and constants of the body. -/
noncomputable def sr2lake9Ix (m : ℕ) (η : ℚ) (b : ℕ) : Sr2lake8Ix where
  m := m
  np := sr2lake0Np L
  nTy := L.nb
  cF := Q.pkF.c0 η
  dF := Q.pkF.d0 η
  cL := 28 + 18 * sr2lake8A L n
  dL := sr2lakeccE L n
  iFr := b + 7
  iLay := sr2lake9iLay Q η b
  iPts := sr2lake9iPts Q η b
  iRel := sr2lake9iRel Q η b
  iP17 := b + 6
  iCore := sr2lake9iCore Q η b
  iCp := b + 2

/-- **The code of the wEdges package.** -/
noncomputable def sr2lake9Code (m : ℕ) (η : ℚ) (b : ℕ) : List Stmt :=
  [sr2lake9Wrap m (b + 1), sr2lake8Body (sr2lake9Ix Q m η b), sr2crCopyBody, srDivNatBody,
    paPow2Body, srLog2Body, sr2lnkrexBody 2 1 (b + 3) (b + 4) (b + 5) sr2lake6P17E] ++
  Q.pkF.code η (b + 7) ++ Q.QL.code η (sr2lake9iLay Q η b) ++
  sr2lakptCCode Q.X (sr2lake9Sk L n) (sr2lake9iPts Q η b) ++
  Q.relCode η (sr2lake9iRel Q η b) ++
  sr2lake6CoreCode Q.codeE Q.codeW (sr2lake9iCore Q η b)

end Code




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
# W16(a) affine kind RAM, wEdges: the component code facts (`ModSr2LayAffineKindRamEdDoneH11`)

Prefix `sr2lake9`. `sr2lake9_code_facts`: from the whole package code at `b`, each component sits at
its offset: the seven fixed bodies, the fr, layw, pts, rel and core codes.
-/

namespace APSPResearch.Modular.SharedRows

open Light


theorem sr2lake9_getElem?_app {P R : Program} {i : ℕ} {x : Stmt} (h : P[i]? = some x) :
    (P ++ R)[i]? = some x :=
  RamLib.getElem?_append_of_some h R

section Facts

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} (Q : Sr2lake9Parts S L n)

/-- **The component code facts.** -/
theorem sr2lake9_code_facts (m : ℕ) (η : ℚ) (b : ℕ) {P : Program}
    (h : ∀ j < (sr2lake9Code Q m η b).length, P[b + j]? = (sr2lake9Code Q m η b)[j]?) :
    P[b]? = some (sr2lake9Wrap m (b + 1)) ∧
    P[b + 1]? = some (sr2lake8Body (sr2lake9Ix Q m η b)) ∧
    P[b + 2]? = some sr2crCopyBody ∧ P[b + 3]? = some srDivNatBody ∧
    P[b + 4]? = some paPow2Body ∧ P[b + 5]? = some srLog2Body ∧
    P[b + 6]? = some (sr2lnkrexBody 2 1 (b + 3) (b + 4) (b + 5) sr2lake6P17E) ∧
    (∀ j < (Q.pkF.code η (b + 7)).length, P[(b + 7) + j]? = (Q.pkF.code η (b + 7))[j]?) ∧
    (∀ j < (Q.QL.code η (sr2lake9iLay Q η b)).length,
      P[sr2lake9iLay Q η b + j]? = (Q.QL.code η (sr2lake9iLay Q η b))[j]?) ∧
    Sr2lakptCode (sr2lakptCCode Q.X (sr2lake9Sk L n)) P (sr2lake9iPts Q η b) ∧
    Sr2lakptCode (Q.relCode η) P (sr2lake9iRel Q η b) ∧
    Sr2lkrgCode (sr2lake6CoreCode Q.codeE Q.codeW) P (sr2lake9iCore Q η b) :=
  by
    have hc : RamLib.CodeAt P b (sr2lake9Code Q m η b) := h
    unfold sr2lake9Code at hc
    simp only [List.append_assoc] at hc
    have hH := hc.left
    exact ⟨hH.get? (k := 0) rfl, hH.get? (k := 1) rfl, hH.get? (k := 2) rfl, hH.get? (k := 3) rfl,
      hH.get? (k := 4) rfl, hH.get? (k := 5) rfl, hH.get? (k := 6) rfl, hc.right.left,
      hc.right.right.left, RamLib.codeAt_iff_some.1 hc.right.right.right.left,
      RamLib.codeAt_iff_some.1 hc.right.right.right.right.left, hc.right.right.right.right.right⟩

end Facts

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
# W16(a) affine kind RAM, wEdges: the total need (`ModSr2LayAffineKindRamEdDoneH12`)

Prefix `sr2lake9`. `sr2lake9Tot`: the sum of everything the body needs above its base, as a function of
the parameter list; `sr2lake9_tot_pb`: it is polynomial-bounded (`Sr2lake9PB`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The sum of the three fields of a need. -/
def sr2lake9Sum (r : Need) : ℕ := r.word + r.cells + r.depth

/-- **The total need.** -/
def sr2lake9Tot (Cp : ℕ → ℕ) (needF needL needR : List ℕ → Need)
    (cF dF cL dL A E K np : ℕ) (ps : List ℕ) : ℕ :=
  sr2lkrwBnd cF dF ps + sr2lkrwBnd cL dL ps + K * (A * (ps.getD 0 0 + 1) ^ E) ^ 2 +
    Cp (ps.getD 0 0) + sr2lake9Sum (needF ps) + sr2lake9Sum (needL [ps.getD 0 0]) +
    sr2lake9Sum (needR ps) + (cF + 1) * sr2lkrwSum ps ^ (dF + 1) +
    (cL + 1) * sr2lkrwSum ps ^ (dL + 1) + K + np

theorem sr2lake9_pb_cp {Cp : ℕ → ℕ} (h : Sr2lakrvPB Cp) :
    Sr2lake9PB fun ps => Cp (ps.getD 0 0) := by
  obtain ⟨A, e, h⟩ := h
  have : Sr2lake9PB fun ps => A * (ps.getD 0 0 + 1) ^ e :=
    sr2lake9_pb_mul (sr2lake9_pb_const A) (sr2lake9_pb_pow sr2lake9_pb_head e)
  exact sr2lake9_pb_mono this fun ps => h _

theorem sr2lake9_tot_pb (Cp : ℕ → ℕ) (hCp : Sr2lakrvPB Cp) {needF needL needR : List ℕ → Need}
    (hF : PolyNeedN needF) (hL : PolyNeedN needL) (hR : PolyNeedN needR)
    (cF dF cL dL A E K np : ℕ) :
    Sr2lake9PB (sr2lake9Tot Cp needF needL needR cF dF cL dL A E K np) := by
  unfold sr2lake9Tot sr2lake9Sum
  have hh := sr2lake9_pb_mul (sr2lake9_pb_const A) (sr2lake9_pb_pow sr2lake9_pb_head E)
  have hh2 := sr2lake9_pb_mul (sr2lake9_pb_const K) (sr2lake9_pb_pow hh 2)
  have hF' := sr2lake9_pb_need hF
  have hL' := sr2lake9_pb_headNeed hL
  have hR' := sr2lake9_pb_need hR
  have hW1 := sr2lake9_pb_mul (sr2lake9_pb_const (cF + 1)) (sr2lake9_pb_pow sr2lake9_pb_sum (dF + 1))
  have hW2 := sr2lake9_pb_mul (sr2lake9_pb_const (cL + 1)) (sr2lake9_pb_pow sr2lake9_pb_sum (dL + 1))
  have a1 := sr2lake9_pb_add (sr2lake9_pb_bnd cF dF) (sr2lake9_pb_bnd cL dL)
  have a2 := sr2lake9_pb_add a1 hh2
  have a3 := sr2lake9_pb_add a2 (sr2lake9_pb_cp hCp)
  have a4 := sr2lake9_pb_add a3 hF'
  have a5 := sr2lake9_pb_add a4 hL'
  have a6 := sr2lake9_pb_add a5 hR'
  have a7 := sr2lake9_pb_add a6 hW1
  have a8 := sr2lake9_pb_add a7 hW2
  have a9 := sr2lake9_pb_add a8 (sr2lake9_pb_const K)
  have := sr2lake9_pb_add a9 (sr2lake9_pb_const np)
  exact sr2lake9_pb_mono this fun ps => by simp only [Nat.add_assoc]; exact le_rfl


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
# W16(a) affine kind RAM, wEdges: the address arithmetic (`ModSr2LayAffineKindRamEdDoneH13`)

Prefix `sr2lake9`. `sr2lake9_num`: all the numeric hypotheses of the body, from the need
`P ≥ sr2lake9Tot ..` and the layout bounds, as plain natural-number arithmetic.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lake9_num
    {space depth dp EDG bnd np nTy bF bL qlen B B2 KB Y1 EB dX dZ X17 Z17 nB cp
      fw fc fd lw lc ld rw rc rd wF wL K P PB PA LAY SC PT RL O Sr Xs P17D : ℕ} {W : ℤ}
    (hspW : (space : ℤ) ≤ W) (hokc : PA + P ≤ space) (hokd : dp + P ≤ depth)
    (hTot : bF + bL + KB + cp + (fw + fc + fd) + (lw + lc + ld) + (rw + rc + rd) + wF + wL + K + np ≤ P)
    (hK : 300 ≤ K) (hKB : Y1 + 100 * B2 ≤ KB)
    (hB : 1 ≤ B) (hBB : B ≤ B2)
    (hdX : dX ≤ B) (hdZ : dZ ≤ B) (hX : X17 ≤ B) (hZ : Z17 ≤ B) (hEB : EB ≤ B) (hnTy : nTy ≤ B)
    (hnB : nB ≤ B) (hbnd2 : 2 ≤ bnd)
    (hq : qlen ≤ bL) (hPB : EDG + bnd = PB) (hPA : PB + np = PA) (hLAY : PA + bF = LAY)
    (hSC : LAY + bL = SC) (hPT : LAY + qlen = PT) (hRO : RL ≤ O) (hEnd : O ≤ PT + 16 * B2)
    (hCore : Sr + Xs ≤ Y1) (hP17 : P17D ≤ Y1) :
    LAY + np ≤ space ∧ (SC : ℤ) ≤ W ∧ dp + 1 + 2 ≤ depth ∧ dp + 1 + 1 + 12 ≤ depth ∧
    O + Sr ≤ space ∧ O + P17D ≤ space ∧
    ((O + Sr + EB + X17 + Z17 + dX + dZ + np + nTy + 100 : ℕ) : ℤ) ≤ W ∧
    (wF : ℤ) ≤ W ∧ (wL : ℤ) ≤ W ∧ PT + cp ≤ space ∧
    (fw ≤ P ∧ (LAY + np) + fc ≤ PA + P ∧ (dp + 1 + 1) + fd ≤ dp + P) ∧
    (lw ≤ P ∧ SC + lc ≤ PA + P ∧ (dp + 1 + 1) + ld ≤ dp + P) ∧
    (rw ≤ P ∧ RL + rc ≤ PA + P ∧ (dp + 1 + 1) + rd ≤ dp + P) ∧
    (Sr + Xs ≤ P ∧ O + (Sr + Xs) ≤ PA + P ∧ (dp + 1 + 1) + 10 ≤ dp + P) ∧
    EDG + 2 ≤ space := by
  have hB2 : 1 ≤ B2 := hB.trans hBB
  have hY : 100 * B2 ≤ KB := by omega
  refine ⟨by omega, ?_, by omega, by omega, by omega, by omega, ?_, ?_, ?_, by omega,
    ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩,
    ⟨by omega, by omega, by omega⟩, by omega⟩
  · have : SC ≤ space := by omega
    have : (SC : ℤ) ≤ space := by exact_mod_cast this
    omega
  · have : O + Sr + EB + X17 + Z17 + dX + dZ + np + nTy + 100 ≤ space := by omega
    have : ((O + Sr + EB + X17 + Z17 + dX + dZ + np + nTy + 100 : ℕ) : ℤ) ≤ space := by
      exact_mod_cast this
    omega
  · have : wF ≤ space := by omega
    have : (wF : ℤ) ≤ space := by exact_mod_cast this
    omega
  · have : wL ≤ space := by omega
    have : (wL : ℤ) ≤ space := by exact_mod_cast this
    omega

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
# W16(a) affine kind RAM, wEdges: the positive case (`ModSr2LayAffineKindRamEdDoneH14`)

Prefix `sr2lake9`. `sr2lake9_pos`: for `0 < numR`, `0 < numJ` the body meets the `wEdges` post.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lake9_cls_le {lay : Sr2lakLay} (φ : Sr2lakDig lay) :
    (sr2lake4Cls φ).length ≤ sr2lake6ClNB lay := by
  rw [sr2lake6_cls_len]
  refine (sr2lake3_toff_le φ _).trans ?_
  unfold sr2lake6ClNB sr2lake6TB sr2lake4WT
  nlinarith [Nat.zero_le (sr2lagNTb lay * 2 ^ (lay.FT + lay.OT) * lay.nTy)]

/-- The constant of the core need. -/
def sr2lake9C1 : ℕ := 12000 + 65 * sr2lake6Dsum

/-- The constant of the total need. -/
def sr2lake9K : ℕ := sr2lake9C1 + 300

theorem sr2lake9_pos {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} (Q : Sr2lake9Parts S L n) {m : ℕ}
    {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) {P R : Program} {b : ℕ}
    (hcode : ∀ j < (sr2lake9Code Q m η b).length, P[b + j]? = (sr2lake9Code Q m η b)[j]?)
    {lim : Limits} {dp N : ℕ} {es : List ℕ} {numR numI numJ w nP : ℕ}
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    {π : Fin numJ → Fin nP} {POOL SLOTS FR OUTC EDG : ℕ}
    (φ : Fin (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).rad)
    (hPre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUTC)
    (hpe : (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤
      (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).peB)
    (hdig : Sr2lcDigitsAt μ FR (sr2lcDigits φ))
    (hFRnd : FR + (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ OUTC)
    (hOUTC : OUTC < EDG) (hR0 : 0 < numR) (hJ0 : 0 < numJ) (hm : es.length = m)
    {bnd : ℕ} (s k : ℕ) (hN : 1 ≤ N)
    (hok : (sr2lake9NeedOf s k (sr2lkrwPs N numR numI numJ w)).Ok lim
      (EDG + bnd + sr2lake0Np L) dp)
    (hsegP : Seg μ (EDG + bnd) (sr2lake0Par L n η N es))
    -- the layout facts
    (hbase : Sr2lake8Base (sr2lakLay L n η N es) numR numJ nP
      (sr2lake8EB numR numJ (sr2lakLay L n η N es)) (sr2lake8A L n * N ^ sr2lakeccE L n))
    (hbnd : 1 + 5 * sr2lake8EB numR numJ (sr2lakLay L n η N es) +
      (1 + (1 + L.nb) * sr2lake6ClNB (sr2lakLay L n η N es)) ≤ bnd)
    (hlayOK : Sr2lagLayOK (sr2lakLay L n η N es) (sr2lakM L))
    (hgood : ∀ φ' : Sr2lakDig ((sr2laktrRc S L n).lay η N es),
      (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ') ≤
        (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).peB → Sr2lakaGoodX φ')
    -- the polynomial need
    (Cp : ℕ → ℕ)
    (hcp : sr2lakptCCells Q.X numR nP numJ (sr2lakLay L n η N es) +
      sr2lakptCWord Q.X numR nP numJ (sr2lakLay L n η N es) ≤ Cp N)
    (hTot : sr2lake9Tot Cp (Q.pkF.need η) (Q.QL.need η) (Q.relNeed η) (Q.pkF.c0 η) (Q.pkF.d0 η)
      (28 + 18 * sr2lake8A L n) (sr2lakeccE L n) (sr2lake8A L n) (sr2lakeccE L n) sr2lake9K
      (sr2lake0Np L) (sr2lkrwPs N numR numI numJ w) ≤ polyBound s k (sr2lkrwPs N numR numI numJ w))
    {Tb : ℕ}
    (hT : sr2lake8T (sr2lake9Ix Q m η b) (Q.pkF.T η N es) (Q.QL.T η N es)
      (sr2lakptCTime Q.X numR nP numJ (sr2lakLay L n η N es)) (Q.relT η N es)
      (sr2lake6T Q.CW Q.CEt (sr2lakLay L n η N es) numR numJ nP
        (sr2lake8EB numR numJ (sr2lakLay L n η N es)))
      (sr2lakLay L n η N es).dX (sr2lakLay L n η N es).dZ
      (sr2lake8EB numR numJ (sr2lakLay L n η N es)) (sr2lake6ClNB (sr2lakLay L n η N es)) ≤ Tb) :
    numR * numJ ≤ polyBound s k (sr2lkrwPs N numR numI numJ w) ∧
    Meets lim (P ++ R) (b + 1) (dp + 1)
      (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [((EDG + bnd : ℕ) : ℤ)]) μ Tb
      (fun res μ' => ∃ CLS END : ℕ, res = (END : ℤ) ∧ μ' OUTC = (CLS : ℤ) ∧ EDG ≤ CLS ∧
        CLS ≤ END ∧ END ≤ EDG + bnd ∧
        Sr2lcEdgesLoc μ' EDG CLS L.nb END inst
          ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
          ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).frame φ)
          ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).etup φ)
          (((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0).map
            fun c => (c.pop, c.sig)) ∧
        (∀ a < EDG, a ≠ OUTC → μ' a = μ a)) := by
  classical
  obtain ⟨hwr, hbody, hcopy, hdiv, hpow, hlog, hp17, hfrcode, hlaycode, hptcode, hrelcode,
    hcorecode⟩ := sr2lake9_code_facts Q m η b hcode
  have hFrC := Q.pkF.meets η P (b + 7) hη hηm hfrcode (Q.pkF.c0 η) (Q.pkF.d0 η) le_rfl le_rfl
  obtain ⟨φ', hdigs, hfrmIff, hedges⟩ :=
    sr2lake8_fam_pos S L n η N es inst π (Sr2lcRd.ofCsr csr) hR0 hJ0 φ
  have hpe' : (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ') ≤
      (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).peB := by rw [hdigs]; exact hpe
  have hX := hgood φ' hpe'
  have hH := sr2lakog_hyp hlayOK φ' π (numR := numR) fun _ => sr2lag_rankB_lt hlayOK φ' hX.1 _ _
  have hELc : (sr2lkrgEL inst π (fun P => ((sr2lake8AffF S L n η N es π numR φ').bin P).val)
      (fun P => ((sr2lake8AffF S L n η N es π numR φ').row P).val)).length ≤
      sr2lake8EB numR numJ (sr2lakLay L n η N es) :=
    sr2lake8_EL_geo φ' inst π hH
  have hEBc : (sr2lcEdges inst π (sr2lake8AffF S L n η N es π numR φ')).card ≤
      sr2lake8EB numR numJ (sr2lakLay L n η N es) := by
    rw [← sr2lkrg_EL_toFinset inst π]
    exact (List.toFinset_card_le _).trans hELc
  -- layout arithmetic
  have hA := sr2lake8A_facts L n
  obtain ⟨B, hBdef⟩ : ∃ B, B = sr2lake8A L n * N ^ sr2lakeccE L n := ⟨_, rfl⟩
  rw [← hBdef] at hbase
  have hNE : 1 ≤ N ^ sr2lakeccE L n := Nat.one_le_pow _ _ hN
  have hA4 : 4 ≤ sr2lake8A L n := hA.2.1
  have hB1 : 1 ≤ B := by
    rw [hBdef]; exact Nat.mul_pos (by omega) hNE
  have hnTyB : (sr2lakLay L n η N es).nTy ≤ B := by
    rw [hBdef]
    calc (sr2lakLay L n η N es).nTy = L.nb := rfl
      _ ≤ sr2lake8A L n := by have := hA.2.2.1; omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ hNE
  have hblk : ∀ β, (sr2lakLay L n η N es).blkTy β ≤ (sr2lakLay L n η N es).nTy := by
    intro β
    by_cases hβ : β < (sr2lakLay L n η N es).nB
    · exact (hlayOK.blkTy_lt β hβ).le
    · have : (sr2lakLay L n η N es).blkTy β = 0 :=
        List.getD_eq_default _ _ (by simpa [sr2lakLay] using hβ)
      omega
  have hGT : ∀ k, sr2lake4GT (sr2lakLay L n η N es) k ≤ (sr2lakLay L n η N es).nTy := by
    intro k; unfold sr2lake4GT; split_ifs <;> exact hblk _
  have hCoreN := sr2lake8_core_need_le hbase hB1 hGT hnTyB
  have hEnd := sr2lake8_end_le hbase hB1
  have hB' : B ≤ sr2lake8A L n * (N + 1) ^ sr2lakeccE L n := by
    rw [hBdef]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ N) _)
  have hKB : sr2lake9C1 * (B * B) + 100 * (B * B) ≤
      sr2lake9K * (sr2lake8A L n * (N + 1) ^ sr2lakeccE L n) ^ 2 := by
    have : B * B ≤ (sr2lake8A L n * (N + 1) ^ sr2lakeccE L n) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul hB' hB'
    calc sr2lake9C1 * (B * B) + 100 * (B * B) = (sr2lake9C1 + 100) * (B * B) := by ring
      _ ≤ sr2lake9K * (B * B) := Nat.mul_le_mul_right _ (by unfold sr2lake9K; omega)
      _ ≤ _ := Nat.mul_le_mul_left _ this
  have hBB : B ≤ B * B := Nat.le_mul_of_pos_left _ hB1
  have hP17 : sr2lake6P17D ≤ sr2lake9C1 * (B * B) := by
    have h1 : sr2lake6P17D ≤ sr2lake6Dsum := by unfold sr2lake6Dsum; omega
    have h2 : sr2lake6Dsum ≤ sr2lake9C1 := by unfold sr2lake9C1; omega
    exact (h1.trans h2).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hqlen : (sr2lakqLay (sr2lakLay L n η N es)).length ≤
      sr2lkrwBnd (28 + 18 * sr2lake8A L n) (sr2lakeccE L n) (sr2lkrwPs N numR numI numJ w) := by
    rw [sr2lake8_lay_len]
    have hSumN : N ≤ sr2lkrwSum (sr2lkrwPs N numR numI numJ w) := by
      have := Nat.two_pow_pos w
      simp [sr2lkrwSum, sr2lkrwPs]; omega
    have hS1 : N ^ sr2lakeccE L n ≤ sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ sr2lakeccE L n :=
      Nat.pow_le_pow_left hSumN _
    have hS2 : 1 ≤ sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ sr2lakeccE L n := hNE.trans hS1
    have hS3 := Nat.mul_le_mul_left (sr2lake8A L n) hS1
    have hnB := hbase.2.2.2.2.2.2.2.2.2.1
    unfold sr2lkrwBnd
    have : (28 + 18 * sr2lake8A L n) * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ sr2lakeccE L n =
        28 * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ sr2lakeccE L n +
          18 * (sr2lake8A L n * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ sr2lakeccE L n) := by ring
    rw [this]
    rw [hBdef] at hnB
    omega
  -- the addresses
  obtain ⟨PB, hPB⟩ : ∃ PB, EDG + bnd = PB := ⟨_, rfl⟩
  obtain ⟨PA, hPA⟩ : ∃ PA, PB + sr2lake0Np L = PA := ⟨_, rfl⟩
  obtain ⟨LAY, hLAY⟩ : ∃ LAY, PA + sr2lkrwBnd (Q.pkF.c0 η) (Q.pkF.d0 η)
      (sr2lkrwPs N numR numI numJ w) = LAY := ⟨_, rfl⟩
  obtain ⟨SC, hSC⟩ : ∃ SC, LAY + sr2lkrwBnd (28 + 18 * sr2lake8A L n) (sr2lakeccE L n)
      (sr2lkrwPs N numR numI numJ w) = SC := ⟨_, rfl⟩
  obtain ⟨PT, hPT⟩ : ∃ PT, LAY + (sr2lakqLay (sr2lakLay L n η N es)).length = PT := ⟨_, rfl⟩
  obtain ⟨RL, hRL⟩ : ∃ RL, sr2lakptEnd2 PT numR nP numJ (sr2lakLay L n η N es).nB
      (sr2lakLay L n η N es).dX (sr2lakLay L n η N es).dZ = RL := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O, sr2lake4RelEnd (sr2lakLay L n η N es) RL = O := ⟨_, rfl⟩
  have hEnd' : O ≤ PT + 16 * (B * B) := by
    have := hEnd PT
    rw [hRL, hO] at this; exact this
  have hRO : RL ≤ O := by
    rw [← hO]; unfold sr2lake4RelEnd; omega
  have hok' : (sr2lake9NeedOf s k (sr2lkrwPs N numR numI numJ w)).Ok lim PA dp := by
    rw [← hPA, ← hPB]; exact hok
  have hokc : PA + polyBound s k (sr2lkrwPs N numR numI numJ w) ≤ lim.space := hok'.cells
  have hokd : dp + polyBound s k (sr2lkrwPs N numR numI numJ w) ≤ lim.depth := hok'.depth
  have hTot' := hTot
  have hg : (sr2lkrwPs N numR numI numJ w).getD 0 0 = N := rfl
  unfold sr2lake9Tot sr2lake9Sum at hTot'
  simp only [hg] at hTot'
  obtain ⟨hNT, hWT, h2W, hS, hT', hX17, hZ17, hdX, hdZ, hnB, hU, hRR, hPP, hXY, hXJ, hXW, hCl,
    hE⟩ := hbase
  have hbnd2 : 2 ≤ bnd := by omega
  have hnum := sr2lake9_num (W := lim.word) hok'.space hokc hokd hTot' (by unfold sr2lake9K; omega)
    hKB hB1 hBB hdX hdZ hX17 hZ17 hE hnTyB hnB hbnd2 hqlen hPB hPA hLAY hSC hPT hRO hEnd'
    hCoreN hP17
  obtain ⟨hnp, hSCw, hd, hdp, hsp, hsp17, hWB, hWF, hWL, hcw, ⟨hF1, hF2, hF3⟩, ⟨hL1, hL2, hL3⟩,
    ⟨hR1, hR2, hR3⟩, ⟨hC1, hC2, hC3⟩, hEDG⟩ := hnum
  have hokF : (Q.pkF.need η (sr2lkrwPs N numR numI numJ w)).Ok lim (LAY + sr2lake0Np L)
      (dp + 1 + 1) := Need.Ok.mono hok' hF1 (by simp only [sr2lake9NeedOf]; omega)
    (by simp only [sr2lake9NeedOf]; omega)
  have hokL : (Q.QL.need η [N]).Ok lim SC (dp + 1 + 1) :=
    Need.Ok.mono hok' hL1 (by simp only [sr2lake9NeedOf]; omega)
      (by simp only [sr2lake9NeedOf]; omega)
  have hokR : (Q.relNeed η (sr2lkrwPs N numR numI numJ w)).Ok lim RL (dp + 1 + 1) :=
    Need.Ok.mono hok' hR1 (by simp only [sr2lake9NeedOf]; omega)
      (by simp only [sr2lake9NeedOf]; omega)
  have hokC : (sr2lake8kNeed (sr2lakLay L n η N es) numR nP
      (sr2lake8EB numR numJ (sr2lakLay L n η N es))).Ok lim O (dp + 1 + 1) :=
    Need.Ok.mono hok' (by simp only [sr2lake8kNeed, sr2lake9NeedOf]; omega)
      (by simp only [sr2lake8kNeed, sr2lake9NeedOf]; omega)
      (by simp only [sr2lake8kNeed, sr2lake9NeedOf]; omega)
  have hstd : Std lim := by
    refine ⟨hok'.space, ?_⟩
    have h1 : 300 ≤ lim.space := by unfold sr2lake9K at hTot'; omega
    have h2 : (300 : ℤ) ≤ lim.space := by exact_mod_cast h1
    have := hok'.space
    linarith
  have hlabS : 0 < (sr2lakLay L n η N es).labS := by unfold Sr2lakLay.labS; positivity
  have hlabT : 0 < (sr2lakLay L n η N es).labT := by unfold Sr2lakLay.labT; positivity
  have hcw' : PT + sr2lakptCCells Q.X numR nP numJ (sr2lakLay L n η N es) +
      sr2lakptCWord Q.X numR nP numJ (sr2lakLay L n η N es) ≤ lim.space := by omega
  have hBody := sr2lake9_body (S := S) (L := L) (n := n) (η := η) (P0 := P) (R := R) (lim := lim)
    (p := b + 1) (d := dp + 1) (x := sr2lake9Ix Q m η b)
    (sr2lake9_getElem?_app hbody) (sr2lake9_getElem?_app hcopy) (sr2lake9_getElem?_app hp17)
    (sr2lake9_getElem?_app hdiv) (sr2lake9_getElem?_app hpow) (sr2lake9_getElem?_app hlog)
    hFrC Q.QL hlaycode Q.hX hptcode (Q.hrspec η hη) hrelcode (sr2lake8k_core Q.hEt Q.hW)
    hcorecode hm csr hPre hR0 hJ0 φ hpe hdig hFRnd φ' hdigs
    (sr2lake8AffF S L n η N es π numR φ')
    (fun μ OUT END h => (hfrmIff μ OUT END (sr2lakMenu L n)).1 h)
    hPB hPA hLAY hSC hqlen hPT hRL hO rfl hlabS hlabT hEBc (sr2lake9_cls_le φ')
    hbnd hOUTC hnp hSCw (by show 4 ≤ sr2lake0Np L; unfold sr2lake0Np; omega) hok'.space hd hsp hsp17
    le_rfl hWB hWF hWL rfl rfl hη (by rw [← hPB]; exact hsegP) hokF hokL hokR hokC hstd hdp le_rfl
    (fun β hβ => hlayOK.blkTy_lt β hβ) (sr2lakrj_JT_le L n η N es) hcw' hELc
  subst hPB
  refine ⟨by omega, ?_⟩
  refine hBody.mono hT fun r μ' hr => ?_
  obtain ⟨CLS, END, e1, e2, e3, e4, e5, e6, e7⟩ := hr
  exact ⟨CLS, END, e1, e2, e3, e4, e5, hedges μ' EDG CLS L.nb END e6, e7⟩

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
# W16(a) affine kind RAM, wEdges: the time and its cost (`ModSr2LayAffineKindRamEdDoneH15`)

Prefix `sr2lake9`. `sr2lake9T`: the package time (the body time at the caps plus the wrapper).
`sr2lake9_T_mono`: `sr2lake8T` is monotone. `sr2lake9_cost`: the package time is a cost.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lake9_T_mono {x : Sr2lake8Ix} {a b c d e dX dZ EB NC a' b' c' d' e' dX' dZ' EB' NC' : ℕ}
    (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c') (h4 : d ≤ d') (h5 : e ≤ e') (h6 : dX ≤ dX')
    (h7 : dZ ≤ dZ') (h8 : EB ≤ EB') (h9 : NC ≤ NC') :
    sr2lake8T x a b c d e dX dZ EB NC ≤ sr2lake8T x a' b' c' d' e' dX' dZ' EB' NC' := by
  have := Nat.mul_le_mul_left (1 + x.nTy) h9
  unfold sr2lake8T sr2crCopySteps
  omega

theorem sr2lake9_T_le {x : Sr2lake8Ix} {TF TL TP TR TC dX dZ EB NC X : ℕ}
    (hdX : dX ≤ X) (hdZ : dZ ≤ X) (hEB : EB ≤ X) (hNC : NC ≤ X) :
    sr2lake8T x TF TL TP TR TC dX dZ EB NC ≤ TF + TL + TP + TR + TC +
      (250 + 20 * (1 + x.nTy)) * X + (20 * x.np + 12 * (x.dF + x.dL) + 2 * x.m + 2300) := by
  have := Nat.mul_le_mul_left (1 + x.nTy) hNC
  unfold sr2lake8T sr2crCopySteps
  have e : (250 + 20 * (1 + x.nTy)) * X = 250 * X + 20 * ((1 + x.nTy) * X) := by ring
  have := Nat.mul_le_mul_left (1 + x.nTy) hNC
  rw [e]
  omega

theorem sr2lake9_dX_le (lay : Sr2lakLay) : lay.dX ≤ sr2lagNTb lay := by
  have hpos : 0 < sr2lagNTb lay := by
    unfold sr2lagNTb Sr2lakLay.labS Sr2lakLay.labT; positivity
  have hdv : 17 ^ lay.dX ∣ sr2lagNTb lay :=
    ⟨lay.labS * lay.labT * lay.labS * lay.labT * 17 ^ lay.dZ, by unfold sr2lagNTb; ring⟩
  exact (Nat.lt_pow_self (by norm_num : 1 < 17)).le.trans (Nat.le_of_dvd hpos hdv)

theorem sr2lake9_dZ_le (lay : Sr2lakLay) : lay.dZ ≤ sr2lagNTb lay := by
  have hpos : 0 < sr2lagNTb lay := by
    unfold sr2lagNTb Sr2lakLay.labS Sr2lakLay.labT; positivity
  have hdv : 17 ^ lay.dZ ∣ sr2lagNTb lay :=
    ⟨lay.labS * lay.labT * lay.labS * lay.labT * 17 ^ lay.dX, by unfold sr2lagNTb; ring⟩
  exact (Nat.lt_pow_self (by norm_num : 1 < 17)).le.trans (Nat.le_of_dvd hpos hdv)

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
# W16(a) affine kind RAM, wEdges: the package time is a cost (`ModSr2LayAffineKindRamEdDoneH16`)

Prefix `sr2lake9`. `sr2lake9T` and `sr2lake9_cost`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Cost

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ}

theorem sr2lake9_cost_const' (hset : Sr2StepSetup S L) (c : ℚ → ℕ) :
    Sr2lake2Cost S L n (fun η _ _ => c η) := by
  intro η hη hηm
  refine ⟨1, c η, 0, Nat.cast_nonneg _, fun N es hN hdom => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hr := sr2lake8_r_nonneg (L := L) n hset hdom η hη
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (((sr2fsF (S.st (es.map (srExchRate N))) -
      S.d (es.map (srExchRate N)) + sr2lakKη L n * η : ℚ)) : ℝ) :=
    Real.one_le_rpow hN1 (by exact_mod_cast hr)
  unfold sr2lcPow
  simp only [pow_zero, mul_one]
  have : (0 : ℝ) ≤ c η := Nat.cast_nonneg _
  nlinarith

theorem sr2lake9_cost_mulc {T : ℚ → ℕ → List ℕ → ℕ} (h : Sr2lake2Cost S L n T) (c : ℕ) :
    Sr2lake2Cost S L n (fun η N es => c * T η N es) := by
  intro η hη hηm
  obtain ⟨N0, C, K, hC, h⟩ := h η hη hηm
  refine ⟨N0, c * C, K, mul_nonneg (Nat.cast_nonneg _) hC, fun N es hN hdom => ?_⟩
  have := h N es hN hdom
  push_cast
  unfold sr2lcPow at this ⊢
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  nlinarith

include L in
theorem sr2lake9_cost_cnt (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (hbw : 1 ≤ sr2lakBw L n) :
    Sr2lake2Cost S L n (fun η N es => sr2lake7Cnt (sr2lakLay L n η N es) (sr2lake8XR S η N es)
      (sr2lake8XJ S η N es) (sr2lake8XP S η N es) (sr2lake8EBc S L n η N es) + 1) := by
  intro η hη hηm
  obtain ⟨N0, C, hC, h⟩ := sr2lake8_cnt_pow hk hL n hset hbig hbw hη hηm
  exact ⟨max N0 1, C, 1, hC, fun N es hN hdom =>
    h N es (le_trans (le_max_right _ _) hN) (le_trans (le_max_left _ _) hN) hdom⟩

/-- **The package time**: the body time at the caps plus the wrapper. -/
noncomputable def sr2lake9T (Q : Sr2lake9Parts S L n) (m : ℕ) (TP : ℚ → ℕ → List ℕ → ℕ)
    (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lake8T (sr2lake9Ix Q m η 0) (Q.pkF.T η N es) (Q.QL.T η N es) (TP η N es) (Q.relT η N es)
    (sr2lake8Tc Q.CW Q.CEt S L n η N es) (sr2lakLay L n η N es).dX (sr2lakLay L n η N es).dZ
    (sr2lake8EBc S L n η N es) (sr2lake6ClNB (sr2lakLay L n η N es)) + (18 + m + 40)

include L in
theorem sr2lake9_cost (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
    (hF : Sr2StepFBound S) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (hbw : 1 ≤ sr2lakBw L n)
    (Q : Sr2lake9Parts S L n) (m : ℕ) {TP : ℚ → ℕ → List ℕ → ℕ} (hTP : Sr2lake2Cost S L n TP) :
    Sr2lake2Cost S L n (sr2lake9T Q m TP) := by
  have h1 := sr2lake8_cost_add (sr2lake8_cost_add (sr2lake8_cost_add (sr2lake8_cost_add
    (sr2lake8_cost_add Q.pkF.cost (sr2lake8_cost_layw hk hL n hset hbw hbig Q.QL)) hTP)
    (sr2lake8_cost_rel hk hL n hset hbw hbig Q.hrshape))
    (sr2lake8_cost_Tc hk hL n Q.CW Q.CEt hset hF hbw hbig))
    (sr2lake9_cost_mulc (sr2lake9_cost_cnt hk hL hset hbig hbw) (250 + 20 * (1 + L.nb)))
  have h2 := sr2lake8_cost_add h1 (sr2lake9_cost_const' hset
    (fun η => 20 * sr2lake0Np L + 12 * (Q.pkF.d0 η + sr2lakeccE L n) + 2 * m + 2300 + (18 + m + 40)))
  refine sr2lake8_cost_mono h2 fun η N es => ?_
  unfold sr2lake9T
  have hX := sr2lake9_T_le (x := sr2lake9Ix Q m η 0) (TF := Q.pkF.T η N es) (TL := Q.QL.T η N es)
    (TP := TP η N es) (TR := Q.relT η N es) (TC := sr2lake8Tc Q.CW Q.CEt S L n η N es)
    (dX := (sr2lakLay L n η N es).dX) (dZ := (sr2lakLay L n η N es).dZ)
    (EB := sr2lake8EBc S L n η N es) (NC := sr2lake6ClNB (sr2lakLay L n η N es))
    (X := sr2lake7Cnt (sr2lakLay L n η N es) (sr2lake8XR S η N es) (sr2lake8XJ S η N es)
      (sr2lake8XP S η N es) (sr2lake8EBc S L n η N es) + 1)
    (by have := sr2lake9_dX_le (sr2lakLay L n η N es); unfold sr2lake7Cnt; omega)
    (by have := sr2lake9_dZ_le (sr2lakLay L n η N es); unfold sr2lake7Cnt; omega)
    (by unfold sr2lake7Cnt; omega) (by unfold sr2lake7Cnt; omega)
  have e1 : (sr2lake9Ix Q m η 0).nTy = L.nb := rfl
  have e2 : (sr2lake9Ix Q m η 0).np = sr2lake0Np L := rfl
  have e3 : (sr2lake9Ix Q m η 0).dF = Q.pkF.d0 η := rfl
  have e4 : (sr2lake9Ix Q m η 0).dL = sr2lakeccE L n := rfl
  have e5 : (sr2lake9Ix Q m η 0).m = m := rfl
  rw [e1, e2, e3, e4, e5] at hX
  omega

end Cost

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
# W16(a) affine kind RAM, wEdges: the contract at one slack (`ModSr2LayAffineKindRamEdDoneH17`)

Prefix `sr2lake9`. `sr2lake9_meets`: the `wEdges` contract `Sr2lake2WEdges` at one `η`, for the
package code, need `sr2lake9NeedOf s k` and time `sr2lake9T`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lake9_args_facts {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) (N nP POOL SLOTS FR OUTC EDG PB : ℕ) (es : List ℕ) :
    (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [(PB : ℤ)]).length = 18 + es.length ∧
    (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [(PB : ℤ)]).getD 16 0 = (EDG : ℤ) ∧
    (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [(PB : ℤ)]).getD 15 0 = (OUTC : ℤ) ∧
    (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [(PB : ℤ)]).getD 1 0 = (numR : ℤ) ∧
    (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (OUTC : ℤ), (EDG : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [(PB : ℤ)]).getD 3 0 = (numJ : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [sr2lcArgs, sr2stCsrArgs, List.getD_eq_getElem?_getD] <;> omega

theorem sr2lake9_hgood {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} {η : ℚ} {N : ℕ} {es : List ℕ}
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP}
    {rd : Sr2lcRd numI w} (hR : 0 < numR) (hJ : 0 < numJ)
    (h : Sr2lakaGoodInj (sr2laktrRc S L n) η N es inst π rd hR hJ) :
    ∀ φ' : Sr2lakDig ((sr2laktrRc S L n).lay η N es),
      (sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π rd).pe (sr2lcDigits φ') ≤
        (sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π rd).peB →
      Sr2lakaGoodX φ' := by
  intro φ' hφ'
  rw [sr2lakFam_pos _ η N es inst π rd hR hJ] at hφ'
  exact h φ' hφ'

theorem sr2lake9_EB_le {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} {η : ℚ} {N : ℕ} {es : List ℕ}
    {numR numJ : ℕ} (hR : numR ≤ sr2lake8XR S η N es) (hJ : numJ ≤ sr2lake8XJ S η N es) :
    sr2lake8EB numR numJ (sr2lakLay L n η N es) ≤ sr2lake8EBc S L n η N es := by
  unfold sr2lake8EB sr2lake8EBc sr2lake8Key
  exact Nat.mul_le_mul (Nat.mul_le_mul hR hJ) le_rfl

set_option maxHeartbeats 1000000 in
theorem sr2lake9_meets {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} (Q : Sr2lake9Parts S L n) {m : ℕ}
    (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
    (hF : Sr2StepFBound S) (har : Sr2Arity S m) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    (hbw : 1 ≤ sr2lakBw L n) (hBig : Sr2lakBig L n) {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L)
    {P : Program} {b : ℕ}
    (hcode : ∀ j < (sr2lake9Code Q m η b).length, P[b + j]? = (sr2lake9Code Q m η b)[j]?)
    {c d N0 : ℕ} (hN1 : 1 ≤ N0) (s k : ℕ) (Cp : ℕ → ℕ) {TP : ℚ → ℕ → List ℕ → ℕ}
    (hbndLe : ∀ (N : ℕ) (es : List ℕ) (numR numI numJ w : ℕ), 1 ≤ N → N0 ≤ N →
      S.dom (es.map (srExchRate N)) →
      1 + 5 * sr2lake8EBc S L n η N es + 1 + (1 + L.nb) * sr2lake6ClNB (sr2lakLay L n η N es) ≤
        sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w))
    (hgoodAll : ∀ (lim : Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ), N0 ≤ N →
      Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE → ∀ (hR : 0 < numR) (hJ : 0 < numJ),
      Sr2lakaGoodInj (sr2laktrRc S L n) η N es inst π (Sr2lcRd.ofCsr csr) hR hJ)
    (hTPall : ∀ (N : ℕ) (es : List ℕ) (numR numJ nP : ℕ), 1 ≤ N → S.dom (es.map (srExchRate N)) →
      numR ≤ sr2lake8XR S η N es → numJ ≤ sr2lake8XJ S η N es → nP ≤ sr2lake8XP S η N es →
      sr2lakptCTime Q.X numR nP numJ (sr2lakLay L n η N es) ≤ TP η N es)
    (hcpAll : ∀ (N : ℕ) (es : List ℕ) (numR numJ nP : ℕ), 1 ≤ N → S.dom (es.map (srExchRate N)) →
      numR ≤ sr2lake8XR S η N es → numJ ≤ sr2lake8XJ S η N es → nP ≤ sr2lake8XP S η N es →
      sr2lakptCCells Q.X numR nP numJ (sr2lakLay L n η N es) +
        sr2lakptCWord Q.X numR nP numJ (sr2lakLay L n η N es) ≤ Cp N)
    (hTotF : ∀ ps, sr2lake9Tot Cp (Q.pkF.need η) (Q.QL.need η) (Q.relNeed η) (Q.pkF.c0 η)
      (Q.pkF.d0 η) (28 + 18 * sr2lake8A L n) (sr2lakeccE L n) (sr2lake8A L n) (sr2lakeccE L n)
      sr2lake9K (sr2lake0Np L) ps ≤ polyBound s k ps) :
    Sr2lake2WEdges S L n η P b (sr2lake0Np L) c d (sr2lake0Par L n η) (sr2lake9NeedOf s k)
      (sr2lake9T Q m TP η) N0 := by
  intro R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUTC EDG φ hN0le hPre hpe hdig
    hFRnd hOUTC hsegP hok
  have hdom := hPre.dom
  have hN : 1 ≤ N := hN1.trans hN0le
  have hm : es.length = m := by have := har _ hdom; simpa using this
  have hRcap : numR ≤ sr2lake8XR S η N es := hPre.size.1
  have hJcap : numJ ≤ sr2lake8XJ S η N es := hPre.size.2.2.1
  have hPcap : nP ≤ sr2lake8XP S η N es := hPre.pool.2.2.2.2.2.1
  have hfacts := sr2lake9_code_facts Q m η b hcode
  have hwr := hfacts.1
  obtain ⟨hlen, hE, hO, h1, h3⟩ := sr2lake9_args_facts csr N nP POOL SLOTS FR OUTC EDG
    (EDG + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) es
  rw [hm] at hlen
  have hb2 : 2 ≤ sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) := by
    have := hbndLe N es numR numI numJ w hN hN0le hdom; omega
  have hK : 300 ≤ sr2lake9K := by unfold sr2lake9K; omega
  have hP300 : 300 ≤ polyBound s k (sr2lkrwPs N numR numI numJ w) := by
    have := hTotF (sr2lkrwPs N numR numI numJ w); unfold sr2lake9Tot at this; omega
  have hsp : EDG + 2 ≤ lim.space := by
    have := hok.cells; simp only [sr2lake9NeedOf] at this; omega
  have hd : dp < lim.depth := by
    have := hok.depth; simp only [sr2lake9NeedOf] at this; omega
  have hTfin : ∀ Tb : ℕ, Tb ≤ sr2lake8T (sr2lake9Ix Q m η 0) (Q.pkF.T η N es) (Q.QL.T η N es)
      (TP η N es) (Q.relT η N es) (sr2lake8Tc Q.CW Q.CEt S L n η N es)
      (sr2lakLay L n η N es).dX (sr2lakLay L n η N es).dZ (sr2lake8EBc S L n η N es)
      (sr2lake6ClNB (sr2lakLay L n η N es)) → Tb + (18 + m) + 40 ≤ sr2lake9T Q m TP η N es := by
    intro Tb hTb; unfold sr2lake9T; omega
  by_cases hpos : 0 < numR ∧ 0 < numJ
  · obtain ⟨hR0, hJ0⟩ := hpos
    have hEBle := sr2lake9_EB_le (S := S) (L := L) (n := n) (η := η) (N := N) (es := es)
      (numR := numR) (numJ := numJ) hRcap hJcap
    have hbase := sr2lake8_base hk hL n hset hF hbw hbig hη hηm hN hdom hRcap hJcap hPcap hEBle
    have hlayOK := sr2lakrc_layOK hk hL n hBig η N es
    have hgood := sr2lake9_hgood hR0 hJ0
      (hgoodAll lim N es numR numI numJ w nP inst μ csr π POOL SLOTS OUTC hN0le hPre hR0 hJ0)
    have hbnd : 1 + 5 * sr2lake8EB numR numJ (sr2lakLay L n η N es) +
        (1 + (1 + L.nb) * sr2lake6ClNB (sr2lakLay L n η N es)) ≤
        sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) := by
      have := hbndLe N es numR numI numJ w hN hN0le hdom; omega
    have hcore := sr2lake8_core_le hk hL n Q.CW Q.CEt hset hF hbw hbig hη hηm hN hdom hRcap hJcap
      hPcap hEBle
    have hT := sr2lake9_T_mono (x := sr2lake9Ix Q m η b) (le_refl (Q.pkF.T η N es))
      (le_refl (Q.QL.T η N es)) (hTPall N es numR numJ nP hN hdom hRcap hJcap hPcap)
      (le_refl (Q.relT η N es)) hcore (le_refl (sr2lakLay L n η N es).dX)
      (le_refl (sr2lakLay L n η N es).dZ) hEBle (le_refl (sr2lake6ClNB (sr2lakLay L n η N es)))
    obtain ⟨hprod, hBody⟩ := sr2lake9_pos Q hη hηm hcode csr φ hPre hpe hdig hFRnd hOUTC hR0 hJ0 hm
      s k hN hok hsegP hbase hbnd hlayOK hgood Cp (hcpAll N es numR numJ nP hN hdom hRcap hJcap hPcap)
      (hTotF _) hT
    have hpr : |(numR : ℤ) * (numJ : ℤ)| ≤ lim.word := by
      rw [abs_of_nonneg (by positivity)]
      have h1' : numR * numJ ≤ lim.space := by
        have := hok.cells; simp only [sr2lake9NeedOf] at this; omega
      have : ((numR * numJ : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast h1'
      push_cast at this
      linarith [hok.space]
    refine sr2lake9_wrap_meets (iBody := b + 1) (sr2lake9_getElem?_app hwr) hlen hE hO hOUTC hsp
      hok.space hd (by rw [h1, h3]; exact hpr) (fun _ => hBody) (fun hz => ?_) (hTfin _ le_rfl)
    rw [h1, h3] at hz
    exact absurd hz (mul_ne_zero (by exact_mod_cast hR0.ne') (by exact_mod_cast hJ0.ne'))
  · obtain ⟨φ', hdigs, hfrmIff, hdeg⟩ :=
      sr2lake8_fam_deg S L n η N es inst π (Sr2lcRd.ofCsr csr) hpos φ
    have hz : numR = 0 ∨ numJ = 0 := by omega
    have hz0 : (numR : ℤ) * (numJ : ℤ) = 0 := by
      rcases hz with h | h <;> simp [h]
    refine sr2lake9_wrap_meets (iBody := b + 1) (Tb := 0) (sr2lake9_getElem?_app hwr) hlen hE hO
      hOUTC hsp hok.space hd (by rw [h1, h3, hz0]; simpa using (Int.natCast_nonneg _).trans hok.space)
      (fun hne => absurd (by rw [h1, h3]; exact hz0) hne) (fun _ => ?_) (hTfin _ (Nat.zero_le _))
    refine ⟨EDG + 1, EDG + 2, by push_cast; ring, ?_, by omega, by omega, by omega, ?_, ?_⟩
    · simp
    · have e1 : (Function.update (Function.update (Function.update μ EDG 0) (EDG + 1) 0) OUTC
          ((EDG : ℤ) + 1)) EDG = 0 := by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]
      have e2 : (Function.update (Function.update (Function.update μ EDG 0) (EDG + 1) 0) OUTC
          ((EDG : ℤ) + 1)) (EDG + 1) = 0 := by
        rw [Function.update_of_ne (by omega), Function.update_self]
      exact hdeg _ EDG (EDG + 1) L.nb (EDG + 2) e1 e2 (by omega) (by omega) (by omega)
    · intro a ha hne
      rw [Function.update_of_ne hne, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, wEdges: the package (`ModSr2LayAffineKindRamEdDoneH18`)

Prefix `sr2lake9`. `sr2lake9_pkg`: from the callee packages `Sr2lake9Parts` and the estimator
obligation `Sr2lakaTObl`, the wEdges package `Sr2lake2Pkg S L n (sr2lake2EdF S L n)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lake9_bw_pos {L : Sr2LaySpec} {n : ℕ} (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) :
    1 ≤ sr2lakBw L n := by
  by_contra h
  have h0 : sr2lakBw L n = 0 := by omega
  rw [h0] at hbig; norm_num at hbig

/-- The per-slack facts. -/
def sr2lake9Facts {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} (Q : Sr2lake9Parts S L n)
    (η : ℚ) (N0 c0 d0 s k : ℕ) (Cp : ℕ → ℕ) : Prop :=
  1 ≤ N0 ∧
  (∀ c d : ℕ, c0 ≤ c → d0 ≤ d → ∀ (N : ℕ) (es : List ℕ) (numR numI numJ w : ℕ), 1 ≤ N → N0 ≤ N →
    S.dom (es.map (srExchRate N)) →
    1 + 5 * sr2lake8EBc S L n η N es + 1 + (1 + L.nb) * sr2lake6ClNB (sr2lakLay L n η N es) ≤
      sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) ∧
  (∀ (lim : Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ), N0 ≤ N →
      Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE → ∀ (hR : 0 < numR) (hJ : 0 < numJ),
      Sr2lakaGoodInj (sr2laktrRc S L n) η N es inst π (Sr2lcRd.ofCsr csr) hR hJ) ∧
  (∀ (N : ℕ) (es : List ℕ) (numR numJ nP : ℕ), 1 ≤ N → S.dom (es.map (srExchRate N)) →
      numR ≤ sr2lake8XR S η N es → numJ ≤ sr2lake8XJ S η N es → nP ≤ sr2lake8XP S η N es →
      sr2lakptCCells Q.X numR nP numJ (sr2lakLay L n η N es) +
        sr2lakptCWord Q.X numR nP numJ (sr2lakLay L n η N es) ≤ Cp N) ∧
  (∀ ps, sr2lake9Tot Cp (Q.pkF.need η) (Q.QL.need η) (Q.relNeed η) (Q.pkF.c0 η)
      (Q.pkF.d0 η) (28 + 18 * sr2lake8A L n) (sr2lakeccE L n) (sr2lake8A L n) (sr2lakeccE L n)
      sr2lake9K (sr2lake0Np L) ps ≤ polyBound s k ps)

theorem sr2lake9_facts {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} (Q : Sr2lake9Parts S L n)
    (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
    (hF : Sr2StepFBound S) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (hBig : Sr2lakBig L n)
    (hTObl : Sr2lakaTObl S L n sr2laktrDn (sr2laktrT L n))
    (η : ℚ) (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) :
    ∃ (N0 c0 d0 s k : ℕ) (Cp : ℕ → ℕ), sr2lake9Facts Q η N0 c0 d0 s k Cp := by
  obtain ⟨Nb, cb, db, hb⟩ := sr2lake8_bnd hk hL n hset hF hbig hη hηm
  obtain ⟨Nt, C0, K0, hNt1, hC0, hTO⟩ := hTObl η hη hηm
  obtain ⟨Cp, hCpPB, hcp⟩ := Q.hXB.2 η hη hηm
  obtain ⟨s, k, hsk⟩ := sr2lake9_tot_pb Cp hCpPB (Q.pkF.hneed η hη) (Q.QL.hneed η hη)
    (Q.hrneed η hη) (Q.pkF.c0 η) (Q.pkF.d0 η) (28 + 18 * sr2lake8A L n) (sr2lakeccE L n)
    (sr2lake8A L n) (sr2lakeccE L n) sr2lake9K (sr2lake0Np L)
  refine ⟨max 1 (max Nb Nt), cb, db, s, k, Cp, le_max_left _ _, ?_, ?_, hcp, hsk⟩
  · intro c d hc hd N es numR numI numJ w hN hN0 hdom
    exact hb N es hN (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN0) hdom c d
      numR numI numJ w hc hd
  · intro lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN0 hPre hR hJ
    have hN1 : Nt ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN0
    exact ((hTO lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN1 hPre
      (sr2lakrc_layOK hk hL n hBig η N es) rfl).1 hR hJ).pinj

/-- **The wEdges package** from the callee packages. -/
theorem sr2lake9_pkg {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} (Q : Sr2lake9Parts S L n) {m : ℕ}
    (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
    (hF : Sr2StepFBound S) (har : Sr2Arity S m) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    (hBig : Sr2lakBig L n) (hTObl : Sr2lakaTObl S L n sr2laktrDn (sr2laktrT L n)) :
    Nonempty (Sr2lake2Pkg S L n (sr2lake2EdF S L n)) := by
  classical
  have hbw := sr2lake9_bw_pos hbig
  obtain ⟨TP, hTPc, hTP⟩ := Q.hXB.1
  have key : ∀ η : ℚ, ∃ (N0 c0 d0 s k : ℕ) (Cp : ℕ → ℕ),
      (0 < η → η ≤ sr2lakEmax L → sr2lake9Facts Q η N0 c0 d0 s k Cp) := by
    intro η
    by_cases h : 0 < η ∧ η ≤ sr2lakEmax L
    · obtain ⟨N0, c0, d0, s, k, Cp, hf⟩ := sr2lake9_facts Q hk hL hset hF hbig hBig hTObl η h.1 h.2
      exact ⟨N0, c0, d0, s, k, Cp, fun _ _ => hf⟩
    · exact ⟨0, 0, 0, 0, 0, fun _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose N0f cf df sf kf Cpf hf using key
  refine ⟨⟨sr2lake9Code Q m, cf, df, sr2lake9T Q m TP, fun η => sr2lake9NeedOf (sf η) (kf η),
    fun η _ => sr2lake9_needOf_poly _ _, sr2lake9_cost hk hL hset hF hbig hbw Q m hTPc, N0f, ?_⟩⟩
  intro η P base hη hηm hcode c d hc hd
  obtain ⟨hN1, hbnd, hgood, hcp, htot⟩ := hf η hη hηm
  exact sr2lake9_meets Q hk hL hset hF har hbig hbw hBig hη hηm hcode hN1 (sf η) (kf η) (Cpf η)
    (hbnd c d hc hd) hgood (fun N es numR numJ nP hN hdom hR hJ hP =>
      hTP η N es numR numJ nP hη hηm hN hdom hR hJ hP) hcp htot

end APSPResearch.Modular.SharedRows

end
end

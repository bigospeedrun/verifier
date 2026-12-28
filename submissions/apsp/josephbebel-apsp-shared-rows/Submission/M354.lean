module

public import Submission.M129
public import Submission.M13
public import Submission.M147
public import Submission.M166
public import Submission.M171
public import Submission.M172
public import Submission.M188
public import Submission.M189
public import Submission.M191
import all Submission.M191
public import Submission.M195
public import Submission.M201
import all Submission.M201
public import Submission.M346
public import Submission.M348
public import Submission.M375
public import Submission.M72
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
# Projected visible kind RAM, pe: the call (`ModSr2LayVisKindProjRamPeW`)

Prefix `sr2vpw`. **`sr2vpw_call`**: the expression procedure of the projected pe
(`sr2lnkrexBody (18+m) 16 (base+1) (base+2) (base+3) (sr2vpeXTop L W m)`, with `srDivNatBody`,
`paPow2Body`, `srLog2Body` at `base+1 … base+3`) returns `pe pre` and keeps every cell below
`BASE`. It runs under the space restricted to `PB + np` (`PB` the param block), so every word
hypothesis of `sr2vpe_Top_G` follows from `PB + np + sr2vpwQv ≤ space ≤ word`, where
`sr2vpwQv` (ModSr2LayVisKindProjRamPeWa) is a sum of instance-size values (no addresses).
The time is `10(18+m) + sr2vpeTTop … (o ↦ μ(PB + o)) + 10`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-- The work block length of the pe procedure. -/
noncomputable def sr2vpwDz (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (m : ℕ) : ℕ :=
  18 + m + sr2lnkrexDep (sr2vpeXTop L W m)

/-- The pe body. -/
noncomputable def sr2vpwBody (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (m base : ℕ) : Stmt :=
  sr2lnkrexBody (18 + m) 16 (base + 1) (base + 2) (base + 3) (sr2vpeXTop L W m)

/-- **The pe code** at `base`. -/
noncomputable def sr2vpwCode (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (m base : ℕ) :
    List Stmt :=
  [sr2vpwBody L W m base, srDivNatBody, paPow2Body, srLog2Body]

set_option maxHeartbeats 16000000 in
/-- **The pe call.** -/
theorem sr2vpw_call {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ}
    {m : ℕ} {lim : Limits} {Qp : Program} {base dp N : ℕ} {es : List ℕ}
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    {csr : SrListCsr inst μ} {π : Fin numJ → Fin nP} {POOL SLOTS FR BASE PB : ℕ}
    {pre : List ℕ}
    (hQ0 : Qp[base]? = some (sr2vpwBody L W m base))
    (hQ1 : Qp[base + 1]? = some srDivNatBody) (hQ2 : Qp[base + 2]? = some paPow2Body)
    (hQ3 : Qp[base + 3]? = some srLog2Body) (hm : es.length = m)
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE)
    (hlen : pre.length ≤ 2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es)
    (hlt : ∀ x ∈ pre, x < 2) (hdig : Sr2lcDigitsAt μ FR pre)
    (hFR : FR + 2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es ≤ BASE)
    (hseg : Seg μ PB (sr2lvkpRamPar S L W η N es))
    (hD : BASE + sr2vpwDz L W m ≤ PB)
    (hsp : PB + sr2lvkprpNp L.nb + sr2vpwQv S L W η N es numR numJ w nP ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hdp : dp < lim.depth)
    (hchunk : sr2lvkpChunkBits L W η N es ≤ (sr2lvkpGd L W N es).nK) :
    Meets lim Qp base dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(pre.length : ℤ), (FR : ℤ), (BASE : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [((PB : ℕ) : ℤ)]) μ
      (10 * (18 + m) + sr2vpeTTop L W η N es numR numJ nP (fun o => (μ (PB + o)).toNat) + 10)
      (fun res μ' => res = ((sr2lvkpFamAt S L W η N es inst π (Sr2lcRd.ofCsr csr)).pe pre : ℤ) ∧
        ∀ a < BASE, μ' a = μ a) := by
  set args := sr2lcArgs csr N nP POOL SLOTS ++ [(pre.length : ℤ), (FR : ℤ), (BASE : ℤ)] ++
    es.map (fun e : ℕ => (e : ℤ)) ++ [((PB : ℕ) : ℤ)] with hargs
  have hal : args.length = 18 + m := by rw [hargs, sr2vpw_args_len, hm]
  have hnn := sr2vpw_args_nn csr N nP POOL SLOTS pre.length FR BASE PB es
  set ν := sr2lnkrtEdIn BASE args μ with hν
  have hνlo : ∀ a < BASE, ν a = μ a := fun a ha => sr2lnkrtEd_in_out (Or.inl ha)
  have hνhi : ∀ a, BASE + (18 + m) ≤ a → ν a = μ a := fun a ha =>
    sr2lnkrtEd_in_out (Or.inr (by rw [hal]; exact ha))
  set E0 := args.map Int.toNat with hE0
  set Dz := sr2vpwDz L W m with hDzd
  have hDz : 18 + m ≤ Dz := by rw [hDzd]; unfold sr2vpwDz; omega
  set np := sr2lvkprpNp L.nb with hnpd
  set Qv := sr2vpwQv S L W η N es numR numJ w nP with hQvd
  set Sp := PB + np with hSpd
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := sr2vpw_Qv_parts S L W η N es numR numJ w nP
  rw [← hQvd] at q1 q2 q3 q4 q5 q6 q7 q8 q9
  have hw : ∀ a : ℕ, a ≤ Qv → (a : ℤ) ≤ lim.word := fun a ha =>
    le_trans (by exact_mod_cast (show a ≤ lim.space by omega)) hsw
  -- the arguments
  have gE : ∀ k < 17, E0.getD k 0 =
      ((sr2vpwA17 csr N nP POOL SLOTS pre.length FR BASE).getD k 0).toNat := fun k hk => by
    rw [hE0, sr2vpw_map_getD, hargs, sr2vpw_args_lo _ _ _ _ _ _ _ _ PB es hk]
  have e1 : E0.getD 1 0 = numR := by rw [gE 1 (by norm_num)]; simp [sr2vpwA17, sr2lcArgs]
  have e3 : E0.getD 3 0 = numJ := by rw [gE 3 (by norm_num)]; simp [sr2vpwA17, sr2lcArgs]
  have e9 : E0.getD 9 0 = csr.L_OFF := by
    rw [gE 9 (by norm_num)]; simp [sr2vpwA17, sr2lcArgs, sr2stCsrArgs]
  have e12 : E0.getD 12 0 = POOL := by
    rw [gE 12 (by norm_num)]; simp [sr2vpwA17, sr2lcArgs, sr2stCsrArgs]
  have e14 : E0.getD 14 0 = pre.length := by
    rw [gE 14 (by norm_num)]; simp [sr2vpwA17, sr2lcArgs, sr2stCsrArgs]
  have e15 : E0.getD 15 0 = FR := by
    rw [gE 15 (by norm_num)]; simp [sr2vpwA17, sr2lcArgs, sr2stCsrArgs]
  have a16 : args.getD 16 0 = (BASE : ℤ) := by
    rw [hargs, sr2vpw_args_lo _ _ _ _ _ _ _ _ PB es (by norm_num)]
    simp [sr2vpwA17, sr2lcArgs, sr2stCsrArgs]
  have ePB : E0.getD (17 + m) 0 = PB := by
    have := sr2vpw_args_pb csr N nP POOL SLOTS pre.length FR BASE PB es
    rw [hm] at this
    rw [hE0, sr2vpw_map_getD, hargs, this]; simp
  -- the CSR facts
  obtain ⟨hmem, hPj, hT, hTs, hTm, hcard⟩ := sr2vpe_wt_csr csr hpre hνlo (Sm := Sp) (Z := BASE)
    (D := Dz) (by omega) le_rfl
  -- the param block
  have hSν : Seg ν PB (sr2lvkpRamPar S L W η N es) := fun i hi => by
    rw [hνhi _ (by omega)]; exact hseg i hi
  have hHP : Sr2vpeHP lim.word Sp BASE Dz ν (17 + m) (18 + m) E0 PB np lim.space
      (fun o => (μ (PB + o)).toNat) :=
    { hn := by rw [hE0, List.length_map, hal]
      hk := by omega
      hPB := ePB
      hpv := fun o => by rw [hνhi _ (by omega)]
      hrd := fun o ho => ⟨by omega, Or.inr (by omega), by
        rw [hνhi _ (by omega), sr2lvkpRamPar_get hseg ho]; exact sr2vpw_F_nn S L W η N es o⟩
      hB := fun o ho => by
        have h1 := sr2vpw_F_le S L W η N es ho
        show PB + o + (μ (PB + o)).toNat ≤ lim.space
        rw [sr2lvkpRamPar_get hseg ho]
        omega
      hBW := hsw }
  -- the digits
  have hdg : ∀ i < pre.length, FR + i < Sp ∧ (FR + i < BASE ∨ BASE + Dz ≤ FR + i) ∧
      ν (FR + i) = (pre.getD i 0 : ℤ) := fun i hi => by
    refine ⟨by omega, Or.inl (by omega), ?_⟩
    rw [hνlo _ (by omega), hdig i hi, List.getD_eq_getElem _ _ hi]
  -- the expression
  have hMwe : sr2vpwMw S L W η N es numR numJ w = sr2vpeHh S L N es +
      2 ^ sr2vpeEw L W η N es * (numR + 1) * (sr2vpeLp S L N es + 1) + numR * numJ * 2 ^ w := rfl
  have hVle : sr2vpeValW 1 (L.na 0 + 1) (L.na 0) (sr2vpeAW (sr2lvkpGd L W N es).nK
      (sr2lvkpBt L W η N es) pre.length (sr2vpwMw S L W η N es numR numJ w)
      (sr2vpwMf L W η N es)) ≤ sr2vpwVW S L W η N es numR numJ w :=
    sr2vpw_ValW_mono _ _ _ (sr2vpe_AW_len _ _ _ _ hlen)
  have hAl : ∀ α < L.na 0, sr2vpwAl L W η N es α ≤ Qv := fun α hα =>
    (sr2vpw_Al_le L W η N es hα).trans q5
  have G := sr2vpe_Top_G (S := S) (L := L) (W := W) (η := η) (N := N) (es := es) (m := m)
    (B := lim.space) hHP hSν (pre := pre) (FR := FR) (NR := numR) (NJ := numJ) (PO := POOL)
    (LO := csr.L_OFF) (P := nP) (T := numR * numJ * 2 ^ w) (X := Sp + Qv)
    (Mf := sr2vpwMf L W η N es) (pj := sr2lvkdpxPj π) (lo := csr.lOff)
    e1 e3 e9 e12 e14 e15 hmem hPj hT hTs (fun l => hTm _ l)
    (by rw [hMwe] at q1; omega) (by omega) (by omega) (by omega) hlt hdg hchunk (by omega)
    (fun α hα => by have := hAl α hα; unfold sr2vpwAl at this; omega)
    (fun α hα => by have := hAl α hα; unfold sr2vpwAl at this; omega)
    (by omega)
    (fun α hα => hw _ (by have := hAl α hα; unfold sr2vpwAl at this; omega))
    (fun α hα => hw _ (by have := hAl α hα; unfold sr2vpwAl at this; omega))
    (le_trans (by exact_mod_cast (show Sp ≤ lim.space by omega)) hsw)
    (hw 16 q7) (sr2vpw_Mf_pos L W η N es)
    (fun α hα q _ l₁ _ l₂ _ => sr2vpw_Mf L W η N es hα q l₁ l₂)
    (sr2vpw_Mw_pos S L W η N es numR numJ w) (by rw [hMwe])
    (hw _ (hVle.trans q8))
  rw [sr2vpe_top_val inst π (Sr2lcRd.ofCsr csr) csr.lOff hcard hlen hlt] at G
  -- the procedure, in the restricted space
  have hrun := sr2lnkrex_meets (lim := { lim with space := Sp }) (dp := dp) (P := Qp) (p := base)
    (na := 18 + m) (pb := 16) (iDiv := base + 1) (iPow := base + 2) (iLog := base + 3)
    (PB := BASE) (D := Dz) (e := sr2vpeXTop L W m) (args := args) (μ := μ)
    hQ0 hQ1 hQ2 hQ3 hal (by omega) a16 (by rw [hDzd]; unfold sr2vpwDz; omega) (by simp only; omega)
    (by simp only; exact le_trans (by exact_mod_cast (show Sp ≤ lim.space by omega)) hsw)
    (by simpa using hdp) hnn G.2.1
  have hres := sr2lvkdfw_restrict (show Sp ≤ lim.space by omega) hrun
  refine hres.mono ?_ fun res μ' ⟨⟨h1, h2⟩, _⟩ => ⟨?_, h2⟩
  · exact Nat.add_le_add_right (Nat.add_le_add_left G.2.2 _) _
  · rw [h1, G.1]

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
# Projected visible kind RAM, pe package (`ModSr2LayVisKindProjRamPeDo`)

Prefix `sr2vpd`. The meets lemma of the projected `pe` from the call `sr2vpw_call`, the cell bound
`sr2vpn_cells` and the time monotonicity `sr2vpt_TTop_le`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-- **The instance-free time** of the pe call. -/
noncomputable def sr2vpdT (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (N : ℕ) (es : List ℕ) : ℕ :=
  10 * (18 + es.length) + sr2vpeTTop L W η N es (sr2lvkpefSA S η N es) (sr2lvkpefSB S η N es)
    (sr2lvkpefSB S η N es + 1) (fun o => (sr2lvkprpF S L W η N es o).toNat) + 10

theorem sr2vpd_nd (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w) :
    (sr2lvkpaFam S L W η N es inst π rd).nd =
      2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es := rfl

theorem sr2vpd_rad (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w) :
    (sr2lvkpaFam S L W η N es inst π rd).rad = 2 := rfl

set_option maxHeartbeats 8000000 in
/-- **The pe contract** from the call. -/
theorem sr2vpd_meets {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) {W : Fin L.nb → Sr2VisWord} {m : ℕ}
    (har : Sr2Arity S m) {η : ℚ} (hη : 0 ≤ η) {N0 : ℕ}
    (hch : ∀ (lim : Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ), N0 ≤ N →
      Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
      sr2lvkpChunkBits L W η N es ≤ (sr2lvkpGd L W N es).nK)
    (P : Program) (base : ℕ)
    (hP : ∀ j < (sr2vpwCode L W m base).length, P[base + j]? = (sr2vpwCode L W m base)[j]?)
    (c d : ℕ) (hc : sr2vpwDz L W m ≤ c) :
    Sr2lvkpaPe S L W η P base (sr2lvkprpNp L.nb) c d (sr2lvkpRamPar S L W η)
      (sr2vpnNeed L W η) (sr2vpdT S L W η) N0 := by
  intro R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR BASE pre hN0 hpre hlen hlt
    hdig hFR hseg hneed
  have hm : es.length = m := by simpa using har _ hpre.dom
  have hdom : S.dom (sr2lvkdXs N es) := hpre.dom
  obtain ⟨hR, -, hJ, -, -⟩ := hpre.size
  obtain ⟨-, -, -, -, hP1, -, -, -⟩ := hpre.pool
  have hcl := sr2vpn_cells hL hset hF W hη hdom (numR := numR) (numI := numI) (w := w) hP1
  have hQ : ∀ i < 4, (P ++ R)[base + i]? = (sr2vpwCode L W m base)[i]? := fun i hi => by
    have hl : (sr2vpwCode L W m base).length = 4 := rfl
    have hPi := hP i (by omega)
    have hlt' : base + i < P.length := by
      by_contra hc'
      push_neg at hc'
      rw [List.getElem?_eq_none hc', List.getElem?_eq_getElem (by omega)] at hPi
      simp at hPi
    rw [List.getElem?_append_left hlt', hPi]
  have hBnd : c ≤ sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) := by
    unfold sr2lkrwBnd
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by unfold sr2lkrwSum; omega))
  have hnd : (sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).nd =
      2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es := rfl
  have hrad : (sr2lvkpaFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).rad = 2 := rfl
  rw [hnd] at hlen hFR
  rw [hrad] at hlt
  obtain ⟨PB, hPB⟩ : ∃ x, x = BASE + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) := ⟨_, rfl⟩
  rw [← hPB] at hseg hneed ⊢
  have hcall := sr2vpw_call (S := S) (L := L) (W := W) (η := η) (m := m) (lim := lim)
    (Qp := P ++ R) (base := base) (dp := dp) (N := N) (es := es) (inst := inst) (μ := μ)
    (csr := csr) (π := π) (POOL := POOL) (SLOTS := SLOTS) (FR := FR) (BASE := BASE) (PB := PB)
    (pre := pre) (by simpa [sr2vpwCode] using hQ 0 (by norm_num))
    (by simpa [sr2vpwCode] using hQ 1 (by norm_num))
    (by simpa [sr2vpwCode] using hQ 2 (by norm_num))
    (by simpa [sr2vpwCode] using hQ 3 (by norm_num)) hm hpre hlen hlt hdig hFR hseg
    (by omega)
    (by have := hneed.cells; have h2 : sr2vpwQv S L W η N es numR numJ w nP ≤
          (sr2vpnNeed L W η (sr2lkrwPs N numR numI numJ w)).cells := hcl
        omega)
    hneed.space (by have := hneed.depth; simp [sr2vpnNeed] at this; omega)
    (hch lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN0 hpre)
  refine hcall.mono ?_ (fun r μ' h => h)
  have hnp : sr2lvkprpNp L.nb = 32 + 16 * L.nb := rfl
  have hpv : ∀ o < sr2lvkprpNp L.nb, (μ (PB + o)).toNat = (sr2lvkprpF S L W η N es o).toNat :=
    fun o ho => by rw [sr2lvkpRamPar_get hseg ho]
  have := sr2vpt_TTop_le (L := L) (W := W) (η := η) (N := N) (es := es) (hR : numR ≤ sr2lvkpefSA S η N es) (hJ : numJ ≤ sr2lvkpefSB S η N es) (Nat.le_trans hP1 (Nat.succ_le_succ hJ) : nP ≤ sr2lvkpefSB S η N es + 1)
    (pv := fun o => (μ (PB + o)).toNat) (pv' := fun o => (sr2lvkprpF S L W η N es o).toNat)
    (hpv 12 (by omega)) (fun g hg => hpv _ (by omega))
  have h2 : sr2vpeTTop L W η N es numR numJ nP (fun o => (μ (PB + o)).toNat) ≤
      sr2vpeTTop L W η N es (sr2lvkpefSA S η N es) (sr2lvkpefSB S η N es)
        (sr2lvkpefSB S η N es + 1) (fun o => (sr2lvkprpF S L W η N es o).toNat) := this
  unfold sr2vpdT
  rw [hm]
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
# Projected visible kind RAM, pe cost: the atoms (`ModSr2LayVisKindProjRamPeSa`)

Prefix `sr2vpz`. The constants of the layout (`sr2vpz_consts`), the two param entries the time
reads (`sr2vpz_pv12`, `sr2vpz_pvg`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2vpz_consts (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) :
    ∃ c : ℕ, L.nb ≤ c ∧ L.na 0 ≤ c ∧ (∀ g < L.nb, sr2lvkpAc L W g ≤ c) ∧
      (∀ α < L.na 0, sr2vpeKf L α ≤ c) ∧
      (∀ α < L.na 0, ∀ g < L.nb, (sr2vpeTabs L W α g).length ≤ c) ∧ sr2lvkdB L W ≤ c := by
  refine ⟨L.nb + L.na 0 + ∑ g ∈ range L.nb, sr2lvkpAc L W g + ∑ α ∈ range (L.na 0), sr2vpeKf L α +
    ∑ α ∈ range (L.na 0), ∑ g ∈ range L.nb, (sr2vpeTabs L W α g).length + sr2lvkdB L W,
    by omega, by omega, fun g hg => ?_, fun α hα => ?_, fun α hα g hg => ?_, by omega⟩
  · have := single_le_sum (f := fun g => sr2lvkpAc L W g) (fun _ _ => Nat.zero_le _)
      (mem_range.2 hg)
    omega
  · have := single_le_sum (f := fun α => sr2vpeKf L α) (fun _ _ => Nat.zero_le _) (mem_range.2 hα)
    omega
  · have h1 := single_le_sum (f := fun g => (sr2vpeTabs L W α g).length) (fun _ _ => Nat.zero_le _)
      (mem_range.2 hg)
    have h2 := single_le_sum (f := fun α => ∑ g ∈ range L.nb, (sr2vpeTabs L W α g).length)
      (fun _ _ => Nat.zero_le _) (mem_range.2 hα)
    omega

theorem sr2vpz_pv12 (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (N : ℕ) (es : List ℕ) :
    (sr2lvkprpF S L W η N es 12).toNat = sr2lvkpT L W η N es := by
  have : sr2lvkprpF S L W η N es 12 = ((sr2lvkpT L W η N es : ℕ) : ℤ) := by
    simp [sr2lvkprpF, sr2lvkprpHdr]
  rw [this]; simp

theorem sr2vpz_pvg (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (N : ℕ) (es : List ℕ) {g : ℕ} (hg : g < L.nb) :
    (sr2lvkprpF S L W η N es (32 + 16 * g + 7)).toNat = sr2lvkpKk L W η N es g := by
  have e : 32 + 16 * g + 7 = sr2lvkprpOffG g 7 := by unfold sr2lvkprpOffG; ring
  rw [e, sr2lvkprpF_grp _ _ _ _ _ _ g 7 (by norm_num)]
  simp [sr2lvkprpGrp, hg]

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
# Projected visible kind RAM, pe cost: the shape (`ModSr2LayVisKindProjRamPeSh`)

Prefix `sr2vpz`. **`sr2vpd_shape`**: `2^nK · Bt · 2 · (sr2vpdT + 1) + 1 ≤ CC · n^EE · (nT² SA SB +
nT³)` with `n = log₂ N + 1`, `CC, EE` independent of `N, es`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2vpz_fin {nT Bt T X Z K2 : ℕ} (hnT : 1 ≤ nT) (hX : 1 ≤ X) (hZ : 1 ≤ Z) (hBt : Bt ≤ Z)
    (hT : T + 1 ≤ K2 * (Z ^ 23 * X)) :
    nT * Bt * 2 * (T + 1) + 1 ≤ (2 * K2 + 1) * Z ^ 24 * (nT * X) := by
  have h1 : nT * Bt * 2 * (T + 1) ≤ nT * Z * 2 * (K2 * (Z ^ 23 * X)) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hBt) le_rfl) hT
  have h2 : nT * Z * 2 * (K2 * (Z ^ 23 * X)) = 2 * K2 * Z ^ 24 * (nT * X) := by ring
  have h3 : 1 ≤ Z ^ 24 * (nT * X) :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h4 : (2 * K2 + 1) * Z ^ 24 * (nT * X) = 2 * K2 * Z ^ 24 * (nT * X) + Z ^ 24 * (nT * X) := by
    ring
  omega

theorem sr2vpz_n_le {x c j p n : ℕ} (hn : 1 ≤ n) (hx : x ≤ c * n ^ j) (hj : j ≤ p) {cz : ℕ}
    (hc : c ≤ cz) : x ≤ cz * n ^ p :=
  hx.trans (Nat.mul_le_mul hc (Nat.pow_le_pow_right hn hj))


theorem sr2vpz_const_le {x c cz n p : ℕ} (hx : x ≤ c) (hc : c ≤ cz) (hn : 1 ≤ n) :
    x ≤ cz * n ^ p :=
  (hx.trans hc).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hn))

theorem sr2vpz_lin_le {x c cz n p : ℕ} (hx : x ≤ c * n) (hc : c ≤ cz) (hn : 1 ≤ n) :
    x ≤ cz * n ^ (p + 1) := by
  refine hx.trans (Nat.mul_le_mul hc ?_)
  calc n = n ^ 1 := (pow_one n).symm
    _ ≤ n ^ (p + 1) := Nat.pow_le_pow_right hn (by omega)


set_option maxHeartbeats 16000000 in
/-- **The shape of the pe cost.** -/
theorem sr2vpd_shape {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    {η : ℚ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (m : ℕ) :
    ∃ CC EE : ℕ, ∀ (N : ℕ) (es : List ℕ), es.length = m → S.dom (sr2lvkdXs N es) → 1 ≤ N →
      2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es * 2 * (sr2vpdT S L W η N es + 1) + 1 ≤
        CC * (Nat.log2 N + 1) ^ EE *
          (2 ^ (sr2lvkpGd L W N es).nK * 2 ^ (sr2lvkpGd L W N es).nK *
            (sr2lvkpefSA S η N es * sr2lvkpefSB S η N es) +
          2 ^ (sr2lvkpGd L W N es).nK * 2 ^ (sr2lvkpGd L W N es).nK *
            2 ^ (sr2lvkpGd L W N es).nK) := by
  obtain ⟨c, hnb, hna, hac, hKf, htab, hBc⟩ := sr2vpz_consts L W
  obtain ⟨a, ha⟩ : ∃ a, a = sr2lvkpefA L W η := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = sr2lvkpefCc L W := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = sr2lvkdecsC0 L := ⟨_, rfl⟩
  obtain ⟨cz, hcz⟩ : ∃ cz, cz = 4 * 2 ^ a + c + a + 7 + a * (1 + C) + (2 * a + a * C) + c0 + 2 :=
    ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2, K2 = 10 * (18 + m) + 11 + sr2vpzKt := ⟨_, rfl⟩
  refine ⟨(2 * K2 + 1) * cz ^ 24, 24 * (a + 1), fun N es hm hdom hN1 => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, n = Nat.log2 N + 1 := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hK, hB, hc, ht, hBt, hEw, -⟩ := sr2vpn_lin hL W hη0 hdom (N := N) (es := es)
  rw [← ha, ← hn] at hK hB hc ht
  rw [← ha, ← hC, ← hn] at hBt hEw
  have hwm := sr2vpz_pow_wm_le L W N es (a := a) (by rw [← hn]; exact hB)
  rw [← hn] at hwm
  obtain ⟨r1, r2, r3, r4⟩ := sr2lvkdecs_rates hL hW hdom hη0 hη1
  have hA := sr2lvkdecs_size_le hN1 r1 r2
  have hBs := sr2lvkdecs_size_le hN1 r3 r4
  rw [← hc0] at hA hBs
  change sr2lvkpefSA S η N es ≤ N ^ c0 at hA
  change sr2lvkpefSB S η N es ≤ N ^ c0 at hBs
  have hN2 : N < 2 ^ n := hn ▸ Nat.lt_log2_self
  have hP : N ^ c0 ≤ 2 ^ (n * c0) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hN2.le _
  have hP1 : 1 ≤ 2 ^ (n * c0) := Nat.one_le_two_pow
  have hsum : sr2lvkpefSB S η N es + 1 < 2 ^ (n * c0 + 2) := by
    rw [pow_add]; omega
  have hlg : Nat.log2 (sr2lvkpefSB S η N es + 1) < n * c0 + 2 :=
    (Nat.log2_lt (by omega)).2 hsum
  have hZ : 1 ≤ cz * n ^ (a + 1) :=
    Nat.one_le_iff_ne_zero.mpr (by rw [hcz]; positivity)
  have hnn : n * c0 ≤ c0 * n := by rw [mul_comm]
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = cz * n ^ (a + 1) := ⟨_, rfl⟩
  rw [← hZd] at hZ
  have c1 : c ≤ cz := by omega
  have c2 : a + 1 ≤ cz := by omega
  have c3 : a ≤ cz := by omega
  have c4 : a * (1 + C) ≤ cz := by omega
  have c5 : 2 * a + a * C ≤ cz := by omega
  have c6 : a + 7 ≤ cz := by omega
  have c7 : c0 + 2 ≤ cz := by omega
  have c8 : 4 * 2 ^ a ≤ cz := by omega
  have hnb' : L.nb ≤ Z := hZd ▸ sr2vpz_const_le hnb c1 hn1
  have hna' : L.na 0 ≤ Z := hZd ▸ sr2vpz_const_le hna c1 hn1
  have hnc' : (sr2lvkpGd L W N es).nc + 1 ≤ Z := hZd ▸ sr2vpz_lin_le (c := a + 1)
    (by rw [add_mul, one_mul]; omega) c2 hn1
  have hBt1 : (sr2lvkpGd L W N es).Bt ≤ Z := hZd ▸ sr2vpz_lin_le hB c3 hn1
  have hBt2 : sr2lvkpBt L W η N es ≤ Z := hZd ▸ sr2vpz_lin_le hBt c4 hn1
  have hY : 2 ^ sr2vpeWm L W N es ≤ Z :=
    hZd ▸ sr2vpz_n_le hn1 hwm (Nat.le_succ a) c8
  have hw : sr2vpeWm L W N es ≤ Z := (Nat.lt_two_pow_self).le.trans hY
  have hKf' : ∀ α < L.na 0, sr2vpeKf L α ≤ Z := fun α hα => hZd ▸ sr2vpz_const_le (hKf α hα) c1 hn1
  have hnK' : (sr2lvkpGd L W N es).nK + 7 ≤ Z := hZd ▸ sr2vpz_lin_le (c := a + 7)
    (by rw [add_mul]; omega) c6 hn1
  have hEw' : sr2vpeEw L W η N es ≤ Z := hZd ▸ sr2vpz_lin_le hEw c5 hn1
  have hlog : Nat.log2 (sr2lvkpefSB S η N es + 1) ≤ Z := hZd ▸ sr2vpz_lin_le (c := c0 + 2)
    (by rw [add_mul]; omega) c7 hn1
  have hR : 1 ≤ sr2lvkpefSA S η N es := Nat.one_le_two_pow
  have hJ : 1 ≤ sr2lvkpefSB S η N es := Nat.one_le_two_pow
  have h12 : (fun o => (sr2lvkprpF S L W η N es o).toNat) 12 ≤ Z := by
    show (sr2lvkprpF S L W η N es 12).toNat ≤ Z
    rw [sr2vpz_pv12]; exact hZd ▸ sr2vpz_lin_le ht c3 hn1
  have hpg : ∀ g < L.nb, (fun o => (sr2lvkprpF S L W η N es o).toNat) (32 + 16 * g + 7) ≤ Z :=
    fun g hg => by
      show (sr2lvkprpF S L W η N es (32 + 16 * g + 7)).toNat ≤ Z
      rw [sr2vpz_pvg S L W η N es hg]
      exact hZd ▸ sr2vpz_const_le ((sr2lvkprw_kk_le L W η N es g).trans hBc) c1 hn1
  have hac' : ∀ g < L.nb, sr2lvkpAc L W g ≤ Z := fun g hg => hZd ▸ sr2vpz_const_le (hac g hg) c1 hn1
  have htab' : ∀ α < L.na 0, ∀ g < L.nb, (sr2vpeTabs L W α g).length ≤ Z :=
    fun α hα g hg => hZd ▸ sr2vpz_const_le (htab α hα g hg) c1 hn1
  have hTop := sr2vpz_TTop_le (L := L) (W := W) (η := η) (N := N) (es := es)
    (NR := sr2lvkpefSA S η N es) (NJ := sr2lvkpefSB S η N es) (P := sr2lvkpefSB S η N es + 1)
    (pv := fun o => (sr2lvkprpF S L W η N es o).toNat) hZ hnb' hna' hnc' hBt1 hBt2 hw hY hKf'
    hnK' hEw' hlog hR hJ h12 hpg hac' htab'
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ (sr2lvkpGd L W N es).nK * (sr2lvkpefSA S η N es *
      sr2lvkpefSB S η N es) + 2 ^ (sr2lvkpGd L W N es).nK * 2 ^ (sr2lvkpGd L W N es).nK :=
    ⟨_, rfl⟩
  have hnT : 1 ≤ 2 ^ (sr2lvkpGd L W N es).nK := Nat.one_le_two_pow
  have hX1 : 1 ≤ X := by
    have : 1 ≤ 2 ^ (sr2lvkpGd L W N es).nK * 2 ^ (sr2lvkpGd L W N es).nK :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  rw [← hX] at hTop
  have hq : 1 ≤ Z ^ 23 * X := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hT1 : sr2vpdT S L W η N es + 1 ≤ K2 * (Z ^ 23 * X) := by
    unfold sr2vpdT
    rw [hm]
    have e : K2 * (Z ^ 23 * X) = (10 * (18 + m) + 11) * (Z ^ 23 * X) + sr2vpzKt * Z ^ 23 * X := by
      rw [hK2]; ring
    have h2 : 10 * (18 + m) + 11 ≤ (10 * (18 + m) + 11) * (Z ^ 23 * X) :=
      Nat.le_mul_of_pos_right _ hq
    omega
  have hfin := sr2vpz_fin hnT hX1 hZ hBt2 hT1
  refine hfin.trans (le_of_eq ?_)
  rw [hX, hZd, ← hn, mul_pow, ← pow_mul]
  ring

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
# Projected visible kind RAM, pe cost (`ModSr2LayVisKindProjRamPeCost`)

Prefix `sr2vpc`.  With
`sr2vpd_shape` (PeSh: `2^nK Bt 2 (T+1)+1 ≤ CC n^EE (nT² SA SB + nT³)`, built from the polynomial
chain PeTz/PeTy/PeTx/PeTw/PeTv over the time `sr2vpeTTop`) and the exponent inequalities from
`Sr2StateInv`. `sr2lvkpa_pe_done` (ModSr2LayVisKindProjRamPeDone) assembles `sr2vpd_meets` (PeDo),
this cost, `sr2vpn_need_poly` (PeNdC) and `sr2lvkpr_frame_done` (N0, hchunk).
Chain: NdA/NdB/NdC (word cells), Tm (time monotone), Tz/Ty/Tx/Tw/Tv (time polynomial), Sa, Sh, Do.
Note `sr2lvkpa_pe_done` takes `har` through `sr2vpd_cost`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

set_option maxHeartbeats 8000000 in
theorem sr2vpd_cost {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m) {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) :
    Sr2lvkpaPeCost S L W (sr2vpdT S L W) := by
  intro η hη hηm
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hη1 : η ≤ 1 := by
    have : sr2LSlack ^ 2 / 16 ≤ 1 := by sr2_slack
    linarith
  obtain ⟨CC, EE, hsh⟩ := sr2vpd_shape hL hW hη.le hη1 m
  refine ⟨1, 4 ^ EE * CC * 2, EE, by positivity, fun N es numR numI numJ w nP inst π rd hN hdom => ?_⟩
  have hN1 : 1 ≤ N := hN
  have hdom' : S.dom (sr2lvkdXs N es) := hdom
  have hm : es.length = m := by simpa using har _ hdom
  have hS := hsh N es hm hdom' hN1
  rw [sr2vpd_nd, sr2vpd_rad]
  obtain ⟨r1, -, r3, -⟩ := sr2lvkdecs_rates hL hW hdom' hη.le hη1
  have fA := srExpSizeExact_le_rpow hN1 r1
  have fB := srExpSizeExact_le_rpow hN1 r3
  have fT := sr2lvkdecs_nT hL hW hN1 hdom'
  obtain ⟨parent, t, -, inv⟩ := hset _ hdom'
  set xs := sr2lvkdXs N es with hxs
  set st := S.st xs with hst
  have hk0 : 0 ≤ L.k xs := by have := inv.k_pos; linarith
  have hKe : (16 : ℚ) ≤ sr2lvkpKη L W := by
    have : 16 ≤ sr2lvkpKη L W := by unfold sr2lvkpKη; omega
    exact_mod_cast this
  obtain ⟨E, hEd⟩ : ∃ x : ℚ, x = sr2fsF st - S.d xs + (sr2lvkpKη L W : ℚ) * η := ⟨_, rfl⟩
  have hKη : 2 * η ≤ (sr2lvkpKη L W : ℚ) * η := by nlinarith
  have hE1 : L.k xs + L.k xs + (st.R + η) + (st.B - st.G + η) ≤ E := by
    rw [hEd]; unfold sr2fsF
    have := inv.A_gt; have := inv.dk; have := inv.w_lt; have := inv.G_nonneg; have := inv.k_pos
    have := inv.d_pos; linarith
  have hE2 : L.k xs + L.k xs + L.k xs ≤ E := by
    rw [hEd]; unfold sr2fsF
    have := inv.A_gt; have := inv.B_gt; have := inv.dk; have := inv.w_lt; have := inv.RG
    have := inv.G_lt; have := inv.k_pos; have := inv.d_pos; have := inv.X_nonneg
    have := inv.X_le; nlinarith
  have hgoal : sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
      (sr2lvkpKη L W : ℚ) * η = E := hEd.symm
  rw [hgoal]
  obtain ⟨A, hAd⟩ : ∃ x, x = sr2lvkpefSA S η N es := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ x, x = sr2lvkpefSB S η N es := ⟨_, rfl⟩
  obtain ⟨nT, hnTd⟩ : ∃ x, x = 2 ^ (sr2lvkpGd L W N es).nK := ⟨_, rfl⟩
  obtain ⟨n, hnd⟩ : ∃ x, x = Nat.log2 N + 1 := ⟨_, rfl⟩
  rw [← hAd, ← hBd, ← hnTd, ← hnd] at hS
  rw [← hnTd]
  replace fA : (A : ℝ) ≤ (N : ℝ) ^ ((st.R + η : ℚ) : ℝ) := by rw [hAd]; exact fA
  replace fB : (B : ℝ) ≤ (N : ℝ) ^ ((st.B - st.G + η : ℚ) : ℝ) := by rw [hBd]; exact fB
  have fT' : (nT : ℝ) ≤ (N : ℝ) ^ ((L.k xs : ℚ) : ℝ) := by rw [hnTd]; exact_mod_cast fT
  obtain ⟨P, hP⟩ : ∃ x : ℝ, x = (N : ℝ) ^ ((E : ℚ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨Lr, hLr⟩ : ∃ x : ℝ, x = Real.log (N : ℝ) + 1 := ⟨_, rfl⟩
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hLr1 : 1 ≤ Lr := by have := Real.log_nonneg hN1r; rw [hLr]; linarith
  have hX1 : ((nT * nT * (A * B) : ℕ) : ℝ) ≤ P := by
    push_cast
    have := mul_le_mul (mul_le_mul fT' fT' (by positivity) (by positivity))
      (mul_le_mul fA fB (by positivity) (by positivity)) (by positivity) (by positivity)
    rw [sr2lvkdecs_rpow_mul hN1, sr2lvkdecs_rpow_mul hN1, sr2lvkdecs_rpow_mul hN1] at this
    rw [hP]; refine this.trans (sr2lvkdecs_rpow_le hN1 ?_)
    linarith
  have hX2 : ((nT * nT * nT : ℕ) : ℝ) ≤ P := by
    push_cast
    have := mul_le_mul (mul_le_mul fT' fT' (by positivity) (by positivity)) fT'
      (by positivity) (by positivity)
    rw [sr2lvkdecs_rpow_mul hN1, sr2lvkdecs_rpow_mul hN1] at this
    rw [hP]; refine this.trans (sr2lvkdecs_rpow_le hN1 ?_)
    linarith
  have hnr : (n : ℝ) ≤ 4 * Lr := by
    have h2 := sr2lvkdecs_log2 hN1
    rw [hnd, hLr]; push_cast; exact h2
  have hnE : (n : ℝ) ^ EE ≤ 4 ^ EE * Lr ^ EE := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hnr _
  have hSr : ((nT * sr2lvkpBt L W η N es * 2 * (sr2vpdT S L W η N es + 1) + 1 : ℕ) : ℝ) ≤
      CC * (n : ℝ) ^ EE * (((nT * nT * (A * B) : ℕ) : ℝ) + ((nT * nT * nT : ℕ) : ℝ)) := by
    have : ((nT * sr2lvkpBt L W η N es * 2 * (sr2vpdT S L W η N es + 1) + 1 : ℕ) : ℝ) ≤
        ((CC * n ^ EE * (nT * nT * (A * B) + nT * nT * nT) : ℕ) : ℝ) := Nat.cast_le.2 hS
    refine this.trans (le_of_eq ?_)
    push_cast; ring
  have hCC : (0 : ℝ) ≤ CC := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ EE := by positivity
  refine hSr.trans ?_
  unfold sr2lcPow
  rw [← hP, ← hLr]
  have h1 : CC * (n : ℝ) ^ EE * (((nT * nT * (A * B) : ℕ) : ℝ) + ((nT * nT * nT : ℕ) : ℝ)) ≤
      CC * (4 ^ EE * Lr ^ EE) * (P + P) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left hnE hCC) (by linarith) (by positivity)
      (by positivity)
  refine h1.trans (le_of_eq ?_)
  push_cast; ring

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Projected visible kind RAM, pe package (`ModSr2LayVisKindProjRamPeDone`)

`sr2lvkpa_pe_done : type_of% @sr2lvkpa_pe` from `sr2vpd_meets`, `sr2vpd_cost` and the frame
`sr2lvkpr_frame_done` (for `N0` and `ChunkBits ≤ nK`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 4000000 in
/-- **The pe package.** -/
theorem sr2lvkpa_pe_done : stub_pi% @sr2lvkpa_pe.stmt := by
  intro S L hL hset m har hF hlam hbd W hW hcap hproj
  have hfr := fun η (hη : 0 < η) (hηm : η ≤ sr2lvkpEtaMax) =>
    sr2lvkpr_frame_done S L hL hset har hF W hW hcap hproj η hη hηm
  classical
  refine ⟨{ code := fun _ base => sr2vpwCode L W m base
            c0 := fun _ => sr2vpwDz L W m, d0 := fun _ => 0
            T := sr2vpdT S L W, need := fun η => sr2vpnNeed L W η
            hneed := fun η _ => sr2vpn_need_poly L W η
            cost := sr2vpd_cost hL hset har hW
            N0 := fun η => if h : 0 < η ∧ η ≤ sr2lvkpEtaMax then (hfr η h.1 h.2).choose else 0
            meets := fun η P base hη hηm hP c d hc _ => ?_ }⟩
  have hηm' : η ≤ sr2lvkpEtaMax := hηm
  refine sr2vpd_meets hL hset hF har hη.le ?_ P base hP c d hc
  intro lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hpre
  have hd : 0 < η ∧ η ≤ sr2lvkpEtaMax := ⟨hη, hηm'⟩
  simp only [hd, and_self, dif_pos] at hN
  exact ((hfr η hη hηm').choose_spec.2 lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE
    hN hpre).hchunk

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
# Dense visible kind pe: the factor builder of a tag pair (`ModSr2LayVisKindDenseRamPeFb`)

Prefix `sr2lvkdpe`. `sr2lvkdpeXFe L α kPB kFR kBt kNF kNc l₁ R₁ l₂ R₂ n` is the `fE` sub-builder of
`sr2vpeXA` (ModSr2LayVisKindProjRamPeAs) for the dense kind: it binds `B_i = FR + Bt·l_i` and runs
the dense factor sum `sr2lvkdpxDS` (layout `sr2lvkdpeLay`: the dense param block,
ModSr2LayVisKindDenseRamPb) with the joint-floor factor `sr2lvkdpxFacJ` over `sr2vpeTA/TQ/TS L α`.

**`sr2lvkdpe_Fe_G`**: its value is `sr2lvkdpxCyl G (sr2lvkdpeFac L α) R₁ R₂ d₁ d₂` (the factor of
`sr2lvkdpeA`), it is safe, and it runs in `sr2lvkdpeTFe nb nc Bt wm Kf` steps.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The layout of the geometry fields in the dense param block: `mF fF mO fO` of block `j` at
`10 + 5j + k`, `offF offO` at `E + 16 + 3j + (k − 4)`. -/
def sr2lvkdpeLay (nb : ℕ) : Sr2lvkdpxLay :=
  ⟨fun k => if k < 4 then 10 + k else sr2lvkdqE nb + 16 + (k - 4), fun k => if k < 4 then 5 else 3⟩

/-- **The dense factor builder** (levels of `l₁, R₁, l₂, R₂`, environment length `n`). -/
noncomputable def sr2lvkdpeXFe (L : Sr2LaySpec) (α kPB kFR kBt kNF kNc : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Sr2lnkrexE := fun l₁ R₁ l₂ R₂ n =>
  .lett (.add (.v kFR) (.mul (.v kBt) (.v l₁)))
  (.lett (.add (.v kFR) (.mul (.v kBt) (.v l₂)))
    (sr2lvkdpxDS L.nb (sr2lvkdpeLay L.nb) ⟨kPB, kNF, kNc, n, R₁, n + 1, R₂⟩
      (sr2lvkdpxFacJ (sr2vpeTA L α) (sr2vpeTQ L α) (sr2vpeTS L α)) (n + 2)))

/-- Its time. -/
def sr2lvkdpeTFe (nb nc Bt wm Kf : ℕ) : ℕ :=
  sr2lvkdpxTDS nb nc Bt wm (sr2lvkdpxTFJ nb Kf wm) + 300

theorem sr2lvkdpe_dig {Sm Z Dz : ℕ} {ν : ℕ → ℤ} {FR Bt : ℕ} {pre : List ℕ}
    (hpre : ∀ x ∈ pre, x < 2)
    (hdig : ∀ i < pre.length, ν (FR + i) = (pre.getD i 0 : ℤ) ∧ sr2lvkdpxOut Sm Z Dz (FR + i))
    (l : ℕ) :
    Sr2lvkdpxDig Sm Z Dz ν (FR + Bt * l) (sr2lvkdpeR Bt pre.length l) (sr2lvkdpeD Bt pre l) := by
  intro i hi
  have hin : Bt * l + i < pre.length := by
    have := sr2vpe_R_in (Bt := Bt) (len := pre.length) (l := l) (i := l * Bt + i)
      (by omega) (by omega)
    rw [Nat.mul_comm] at this; exact this
  obtain ⟨d1, d2⟩ := hdig _ hin
  refine ⟨?_, sr2vpe_getD_lt2 hpre _, by rw [Nat.add_assoc]; exact d2⟩
  rw [Nat.add_assoc, d1]; rfl

section Fe

variable {W : ℤ} {Sm Z Dz : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **The dense factor builder**: value, safety and time. -/
theorem sr2lvkdpe_Fe_G (L : Sr2LaySpec) (G : Sr2lvkdGeo L.nb) (α : ℕ) {E : List ℕ} {n : ℕ}
    {kPB kFR kBt kNF kNc kL₁ kR₁ kL₂ kR₂ PB FR l₁ l₂ wm : ℕ} {pre : List ℕ}
    (hnE : E.length = n)
    (hkPB : kPB < n) (hPB : E.getD kPB 0 = PB)
    (hkFR : kFR < n) (hFR : E.getD kFR 0 = FR)
    (hkBt : kBt < n) (hBt : E.getD kBt 0 = G.Bt)
    (hkNF : kNF < n) (hNF : E.getD kNF 0 = G.NF)
    (hkNc : kNc < n) (hNc : E.getD kNc 0 = G.nc)
    (hkL₁ : kL₁ < n) (hL₁ : E.getD kL₁ 0 = l₁) (hkR₁ : kR₁ < n)
    (hR₁ : E.getD kR₁ 0 = sr2lvkdpeR G.Bt pre.length l₁)
    (hkL₂ : kL₂ < n) (hL₂ : E.getD kL₂ 0 = l₂) (hkR₂ : kR₂ < n)
    (hR₂ : E.getD kR₂ 0 = sr2lvkdpeR G.Bt pre.length l₂)
    (hpre : ∀ x ∈ pre, x < 2)
    (hdig : ∀ i < pre.length, ν (FR + i) = (pre.getD i 0 : ℤ) ∧ sr2lvkdpxOut Sm Z Dz (FR + i))
    (hg : Sr2lvkdpxGeoOk Sm Z Dz ν L.nb (sr2lvkdpeLay L.nb) (sr2lvkdpxFG G) PB G.NF G.nc G.Bt wm)
    (hw₁ : ((FR + G.Bt * l₁ + G.Bt + l₁ : ℕ) : ℤ) ≤ W)
    (hw₂ : ((FR + G.Bt * l₂ + G.Bt + l₂ : ℕ) : ℤ) ≤ W) {Kf : ℕ}
    (hT : Sr2lvkdpxTabOk (sr2vpeTA L α) (sr2vpeTQ L α) (sr2vpeTS L α) L.nb Kf)
    (hWY : (sr2lvkdpxWY Kf wm : ℤ) ≤ W)
    (hWB : (sr2lvkdpxWB L.nb G.nc G.Bt Kf : ℤ) ≤ W)
    (hSW : (Sm : ℤ) ≤ W) (h5 : (5 : ℤ) ≤ W) :
    Sr2lnkrexG W Sm Z Dz ν (sr2lvkdpeXFe L α kPB kFR kBt kNF kNc kL₁ kR₁ kL₂ kR₂ n) E
      (sr2lvkdpxCyl G (sr2lvkdpeFac L α) (sr2lvkdpeR G.Bt pre.length l₁)
        (sr2lvkdpeR G.Bt pre.length l₂) (sr2lvkdpeD G.Bt pre l₁) (sr2lvkdpeD G.Bt pre l₂))
      (sr2lvkdpeTFe L.nb G.nc G.Bt wm Kf) := by
  set B₁ := FR + G.Bt * l₁ with hB₁
  set B₂ := FR + G.Bt * l₂ with hB₂
  have gB : ∀ (xs : List ℕ) (l k : ℕ), k < n → E.getD k 0 = l →
      ((FR + G.Bt * l + G.Bt + l : ℕ) : ℤ) ≤ W →
      Sr2lnkrexG W Sm Z Dz ν (.add (.v kFR) (.mul (.v kBt) (.v k))) (E ++ xs) (FR + G.Bt * l) 85 := by
    intro xs l k hk hkl hw
    have hw' : ∀ a ≤ FR + G.Bt * l + G.Bt + l, (a : ℤ) ≤ W := fun a h =>
      le_trans (by exact_mod_cast h) hw
    have v1 := sr2lvkdpx_v (W := W) (S := Sm) (PB := Z) (D := Dz) (ν := ν) (env := E ++ xs)
      (k := kFR) (by simp; omega) (by rw [sr2vpe_getD_E hnE xs hkFR, hFR]) (hw' FR (by omega))
    have v2 := sr2lvkdpx_v (W := W) (S := Sm) (PB := Z) (D := Dz) (ν := ν) (env := E ++ xs)
      (k := kBt) (by simp; omega) (by rw [sr2vpe_getD_E hnE xs hkBt, hBt]) (hw' _ (by omega))
    have v3 := sr2lvkdpx_v (W := W) (S := Sm) (PB := Z) (D := Dz) (ν := ν) (env := E ++ xs)
      (k := k) (by simp; omega) (by rw [sr2vpe_getD_E hnE xs hk, hkl]) (hw' l (by omega))
    have m := Sr2lnkrexG.mul v2 v3 (hw' _ (by omega))
    exact Sr2lnkrexG.add v1 m (hw' _ (by omega))
  have g1 := gB [] l₁ kL₁ hkL₁ hL₁ hw₁
  have g2 := gB [B₁] l₂ kL₂ hkL₂ hL₂ hw₂
  rw [List.append_nil] at g1
  set E2 := E ++ [B₁, B₂] with hE2
  have hl2 : E2.length = n + 2 := by simp [hE2, hnE]
  have gl : ∀ {k}, k < n → E2.getD k 0 = E.getD k 0 := fun hk => sr2vpe_getD_E hnE _ hk
  have gi : ∀ i < 2, E2.getD (n + i) 0 = [B₁, B₂].getD i 0 := fun i _ => by
    rw [hE2, ← hnE]; exact sr2vpe_getD_r E _ i
  have hDS := sr2lvkdpx_ds_G (W := W) (S := Sm) (Z := Z) (D := Dz) (ν := ν) (env := E2)
    (nb := L.nb) (lay := sr2lvkdpeLay L.nb) (lv := ⟨kPB, kNF, kNc, n, kR₁, n + 1, kR₂⟩)
    (facE := sr2lvkdpxFacJ (sr2vpeTA L α) (sr2vpeTQ L α) (sr2vpeTS L α))
    (fac := sr2lvkdpeFac L α) (n := n + 2) (PB := PB) (NF := G.NF) (nc := G.nc)
    (R1 := sr2lvkdpeR G.Bt pre.length l₁) (R2 := sr2lvkdpeR G.Bt pre.length l₂)
    (B1 := B₁) (B2 := B₂) (Bt := G.Bt) (wm := wm)
    (Kf := Kf) (d1 := sr2lvkdpeD G.Bt pre l₁) (d2 := sr2lvkdpeD G.Bt pre l₂)
    hl2 ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    (by rw [gl hkPB]; exact hPB) (by rw [gl hkNF]; exact hNF) (by rw [gl hkNc]; exact hNc)
    (by rw [gl hkR₁]; exact hR₁) (by rw [show n = n + 0 by rfl, gi 0 (by omega)]; rfl)
    (by rw [gl hkR₂]; exact hR₂) (by rw [gi 1 (by omega)]; rfl)
    hg (sr2vpe_R_le _ _ _) (sr2vpe_R_le _ _ _) (sr2lvkdpe_dig hpre hdig l₁)
    (sr2lvkdpe_dig hpre hdig l₂)
    (sr2lvkdpx_facJ_ok (n + 2) hT hWY) hWY hWB hSW
    (fun k _ => by simp only [sr2lvkdpeLay]; split_ifs <;> (push_cast; linarith))
  have hdsv := sr2lvkdpx_dsv_eq G (sr2lvkdpeFac L α) (R1 := sr2lvkdpeR G.Bt pre.length l₁)
    (R2 := sr2lvkdpeR G.Bt pre.length l₂) (d1 := sr2lvkdpeD G.Bt pre l₁)
    (d2 := sr2lvkdpeD G.Bt pre l₂) (sr2vpe_R_le _ _ _) (sr2vpe_R_le _ _ _)
    (fun q _ => sr2vpe_getD_lt2 hpre _) (fun q _ => sr2vpe_getD_lt2 hpre _)
  rw [hdsv] at hDS
  have l2 := Sr2lnkrexG.lett g2 (by
    rw [show E ++ [B₁] ++ [B₂] = E2 by simp [hE2]]; exact hDS)
  have l1 := Sr2lnkrexG.lett g1 (by rw [show E ++ [B₁] = E ++ [B₁] from rfl]; exact l2)
  unfold sr2lvkdpeXFe sr2lvkdpeTFe
  exact l1.mono (by omega)

end Fe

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
# Dense visible kind pe: the numerator `A_α` of one alternative (`ModSr2LayVisKindDenseRamPeAe`)

Prefix `sr2lvkdpe`. `sr2lvkdpeAE L b p α lLen n` is the `aE` of `sr2vpeXAc`
(ModSr2LayVisKindProjRamPeAs): the tag pair sum `sr2vpeXA` with the fast-tag weight `sr2lvkdpeWT`
and the dense factor builder `sr2lvkdpeXFe`. The levels: `b … b+7` hold
`nK, Bt, NF, nc, H, Lp, Ex, M = 2^nK`; `p` the param block address; the args `1 numR, 3 numJ,
9 L_OFF, 12 POOL, 15 FR`.

* **`sr2lvkdpe_cyl_le`**: `Cyl G (Fac α) ≤ 2^Bt · 2^Bt · 2^{Kf · Bt}`.
* **`sr2lvkdpe_AE_G`**: value `sr2vpeAv nK Bt len wq fv` with `wq = sr2lvkdpxWTv …` and
  `fv = Cyl …`, time `sr2vpeAT nK Bt (sr2lvkdpeTWT NR NJ P Ex) (sr2lvkdpeTFe …)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- **The numerator builder of alternative `α`.** -/
noncomputable def sr2lvkdpeAE (L : Sr2LaySpec) (b p α lLen n : ℕ) : Sr2lnkrexE :=
  sr2vpeXA (fun l n' => sr2lvkdpeWT (b + 4) (b + 5) (b + 6) (b + 7) 1 3 12 9 l n')
    (sr2lvkdpeXFe L α p 15 (b + 1) (b + 2) (b + 3)) b (b + 1) lLen n

/-- The bound of a factor value. -/
def sr2lvkdpeMf (Kf Bt : ℕ) : ℕ :=
  2 ^ Bt * 2 ^ Bt * 2 ^ (Kf * Bt)

theorem sr2lvkdpe_cyl_le (L : Sr2LaySpec) (G : Sr2lvkdGeo L.nb) (α R1 R2 : ℕ) (d1 d2 : ℕ → ℕ)
    {Kf : ℕ} (hT : Sr2lvkdpxTabOk (sr2vpeTA L α) (sr2vpeTQ L α) (sr2vpeTS L α) L.nb Kf) :
    sr2lvkdpxCyl G (sr2lvkdpeFac L α) R1 R2 d1 d2 ≤ sr2lvkdpeMf Kf G.Bt := by
  have hu : ∀ (x y : ℕ), ∏ j : Fin L.nb, ∏ c : Fin (G.nc + 1),
      sr2lvkdpeFac L α j (sr2lvkdCw (G.mF j) (G.fF j) (G.nc + 1) c)
        (sr2lvkdCw (G.mO j) (G.fO j) (G.nc + 1) c) (sr2lvkdpxSF G x y j c)
        (sr2lvkdpxSO G x y j c) ≤ 2 ^ (Kf * G.Bt) := by
    intro x y
    calc _ ≤ ∏ j : Fin L.nb, ∏ c : Fin (G.nc + 1), 2 ^ (Kf *
          (sr2lvkdCw (G.mF j) (G.fF j) (G.nc + 1) c + sr2lvkdCw (G.mO j) (G.fO j) (G.nc + 1) c)) := by
          refine prod_le_prod (fun _ _ => Nat.zero_le _) fun j _ => ?_
          refine prod_le_prod (fun _ _ => Nat.zero_le _) fun c _ => ?_
          have hjq : (j : ℕ) < (sr2vpeTQ L α).length := by rw [hT.lenQ]; exact j.isLt
          have hja : (j : ℕ) < (sr2vpeTA L α).length := by rw [hT.lenA]; exact j.isLt
          exact sr2lvkdpx_fj_le (hT.q _ (sr2lvkdpx_tab_mem hjq)).1
            (Nat.add_le_add (sr2lvkdpe_sdiff_cw _ _ _ _ _ c) (sr2lvkdpe_sdiff_cw _ _ _ _ _ c))
            (hT.a _ (sr2lvkdpx_tab_mem hja))
      _ = 2 ^ (Kf * G.Bt) := by
          simp only [prod_pow_eq_pow_sum, ← mul_sum]
          congr 2
          have hBt : G.Bt = ∑ j, G.wF j + ∑ j, G.wO j := rfl
          rw [hBt, ← sum_add_distrib]
          refine sum_congr rfl fun j _ => ?_
          rw [sum_add_distrib, sr2lvkd_cw_sum _ _ _ (by omega),
            sr2lvkd_cw_sum _ _ _ (by omega)]
          rfl
  have hc : ∀ (R : ℕ) (d : ℕ → ℕ), (sr2lvkdpeCmp G.Bt R d).card ≤ 2 ^ G.Bt := fun R d =>
    (card_filter_le _ _).trans (card_range _).le
  unfold sr2lvkdpxCyl sr2lvkdpeMf
  calc _ ≤ ∑ _x ∈ sr2lvkdpeCmp G.Bt R1 d1, ∑ _y ∈ sr2lvkdpeCmp G.Bt R2 d2,
        2 ^ (Kf * G.Bt) := sum_le_sum fun x _ => sum_le_sum fun y _ => hu x y
    _ = (sr2lvkdpeCmp G.Bt R1 d1).card * ((sr2lvkdpeCmp G.Bt R2 d2).card *
        2 ^ (Kf * G.Bt)) := by simp [sum_const, smul_eq_mul]
    _ ≤ _ := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (hc _ _) (hc _ _))

section AE

variable {W : ℤ} {Sm Z Dz : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 8000000 in
/-- **The numerator builder**: value, safety and time. -/
theorem sr2lvkdpe_AE_G (L : Sr2LaySpec) (G : Sr2lvkdGeo L.nb) (α : ℕ) {Ee : List ℕ}
    {n b p lLen PB FR wm : ℕ} {pre : List ℕ}
    (hnE : Ee.length = n) (hb : b + 8 < n) (hp : p < n) (h15 : 15 < n) (hLl : lLen < n)
    (hPB : Ee.getD p 0 = PB) (hFR : Ee.getD 15 0 = FR)
    (hNK : Ee.getD b 0 = G.nK) (hBt : Ee.getD (b + 1) 0 = G.Bt)
    (hNF : Ee.getD (b + 2) 0 = G.NF) (hNc : Ee.getD (b + 3) 0 = G.nc)
    (hLen : Ee.getD lLen 0 = pre.length)
    {Hh Lp Ew NR NJ PO LO P T X : ℕ} {pj lo : ℕ → ℕ}
    (hH : Ee.getD (b + 4) 0 = Hh) (hL : Ee.getD (b + 5) 0 = Lp) (hE : Ee.getD (b + 6) 0 = Ew)
    (hM : Ee.getD (b + 7) 0 = 2 ^ G.nK)
    (hNR : Ee.getD 1 0 = NR) (hNJ : Ee.getD 3 0 = NJ)
    (hPO : Ee.getD 12 0 = PO) (hLO : Ee.getD 9 0 = LO)
    (hmem : Sr2lvkdpxWtMem Sm Z Dz ν NR NJ PO LO pj lo)
    (hP : ∀ j < NJ, pj j ≤ P) (hT : ∀ i ≤ NR * NJ, lo i ≤ T)
    (hTs : ∀ j < NJ, ∑ v ∈ range NR, sr2lvkdpxLc lo NJ v j ≤ T)
    (hTm : ∀ l, sr2lvkdpxMassV NR NJ (2 ^ G.nK) l pj lo ≤ T)
    (hX : Hh + 2 ^ Ew * (NR + 1) * (Lp + 1) + T + Sm + NR * NJ + NJ + NR + P +
      2 ^ G.nK + Ew + 2 ^ G.nK + 2 ≤ X)
    (hXM : 2 ^ G.nK * (P + 1) + 2 * P + 2 ^ G.nK + 4 ≤ X)
    (hXW : (X : ℤ) ≤ W) (hEw : ((2 ^ Ew + Ew + 1 : ℕ) : ℤ) ≤ W)
    (hpre : ∀ x ∈ pre, x < 2)
    (hdig : ∀ i < pre.length, ν (FR + i) = (pre.getD i 0 : ℤ) ∧ sr2lvkdpxOut Sm Z Dz (FR + i))
    (hg : Sr2lvkdpxGeoOk Sm Z Dz ν L.nb (sr2lvkdpeLay L.nb) (sr2lvkdpxFG G) PB G.NF G.nc G.Bt wm)
    (hFB : ((FR + G.Bt * 2 ^ G.nK + G.Bt + 2 ^ G.nK : ℕ) : ℤ) ≤ W)
    {Kf : ℕ} (hTb : Sr2lvkdpxTabOk (sr2vpeTA L α) (sr2vpeTQ L α) (sr2vpeTS L α) L.nb Kf)
    (hWY : (sr2lvkdpxWY Kf wm : ℤ) ≤ W)
    (hWB : (sr2lvkdpxWB L.nb G.nc G.Bt Kf : ℤ) ≤ W)
    (hSW : (Sm : ℤ) ≤ W) (h5 : (5 : ℤ) ≤ W)
    {Mw : ℕ} (hMw : Hh + 2 ^ Ew * (NR + 1) * (Lp + 1) + T ≤ Mw)
    (hV : ((sr2vpeAW G.nK G.Bt pre.length Mw (sr2lvkdpeMf Kf G.Bt) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W Sm Z Dz ν (sr2lvkdpeAE L b p α lLen n) Ee
      (sr2vpeAv G.nK G.Bt pre.length
        (fun l => sr2lvkdpxWTv Hh Lp Ew NR NJ (2 ^ G.nK) l pj lo)
        (fun l₁ l₂ => sr2lvkdpxCyl G (sr2lvkdpeFac L α) (sr2lvkdpeR G.Bt pre.length l₁)
          (sr2lvkdpeR G.Bt pre.length l₂) (sr2lvkdpeD G.Bt pre l₁) (sr2lvkdpeD G.Bt pre l₂)))
      (sr2vpeAT G.nK G.Bt (sr2lvkdpeTWT NR NJ P Ew)
        (sr2lvkdpeTFe L.nb G.nc G.Bt wm Kf)) := by
  have hgE : ∀ (xs : List ℕ) {k}, k < n → (Ee ++ xs).getD k 0 = Ee.getD k 0 :=
    fun xs _ hk => sr2vpe_getD_E hnE xs hk
  have hMf1 : 1 ≤ sr2lvkdpeMf Kf G.Bt := by
    unfold sr2lvkdpeMf; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold sr2lvkdpeAE
  rw [← hnE]
  refine sr2vpe_A_G _ _ Ee (by omega) hNK (by omega) hBt (by omega) hLen hMf1 hV ?_ ?_
  · -- the weight
    intro l₁ hl₁
    have hWv : sr2lvkdpxWTv Hh Lp Ew NR NJ (2 ^ G.nK) l₁ pj lo ≤ Mw := by
      unfold sr2lvkdpxWTv
      have h1 : 2 ^ Ew * (NR / 2 ^ Ew + 1) * Lp ≤ 2 ^ Ew * (NR + 1) * (Lp + 1) := by
        apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (by have := Nat.div_le_self NR (2 ^ Ew); omega))
        omega
      have := hTm l₁
      omega
    refine ⟨hWv, ?_⟩
    exact sr2lvkdpe_wt_G (W := W) (S := Sm) (Z := Z) (D := Dz) (ν := ν)
      (env := Ee ++ [l₁]) (n := Ee.length + 1) (lH := b + 4) (lL := b + 5) (lE := b + 6)
      (lM := b + 7) (lNR := 1) (lNJ := 3) (lPO := 12) (lLO := 9) (ll := Ee.length)
      (H := Hh) (Lp := Lp) (E := Ew) (M := 2 ^ G.nK) (NR := NR) (NJ := NJ)
      (PO := PO) (LO := LO) (l := l₁) (P := P) (T := T) (X := X) (pj := pj) (lo := lo)
      (by simp)
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      (by rw [hgE _ (by omega), hH]) (by rw [hgE _ (by omega), hL]) (by rw [hgE _ (by omega), hE])
      (by rw [hgE _ (by omega), hM]) (by rw [hgE _ (by omega), hNR]) (by rw [hgE _ (by omega), hNJ])
      (by rw [hgE _ (by omega), hPO]) (by rw [hgE _ (by omega), hLO])
      (by rw [show Ee.length = Ee.length + 0 by rfl, sr2vpe_getD_r]; rfl)
      Nat.one_le_two_pow hmem hP hT hTs (hTm l₁) (by omega) hXM hXW hEw
  · -- the factor
    intro l₁ hl₁ l₂ hl₂ _
    refine ⟨sr2lvkdpe_cyl_le L G α _ _ _ _ hTb, ?_⟩
    set w := sr2lvkdpxWTv Hh Lp Ew NR NJ (2 ^ G.nK) l₁ pj lo
    set R₁ := sr2lvkdpeR G.Bt pre.length l₁ with hR₁
    set R₂ := sr2lvkdpeR G.Bt pre.length l₂ with hR₂
    have gr : ∀ i < 5, (Ee ++ [l₁, w, l₂, R₁, R₂]).getD (Ee.length + i) 0 =
        [l₁, w, l₂, R₁, R₂].getD i 0 := fun i _ => sr2vpe_getD_r _ _ i
    have hw : ∀ l < 2 ^ G.nK, ((FR + G.Bt * l + G.Bt + l : ℕ) : ℤ) ≤ W := fun l hl => by
      have : G.Bt * l ≤ G.Bt * 2 ^ G.nK := Nat.mul_le_mul_left _ hl.le
      exact le_trans (by exact_mod_cast (by omega : FR + G.Bt * l + G.Bt + l ≤
        FR + G.Bt * 2 ^ G.nK + G.Bt + 2 ^ G.nK)) hFB
    have g := sr2lvkdpe_Fe_G (W := W) (Sm := Sm) (Z := Z) (Dz := Dz) (ν := ν) L G α
      (E := Ee ++ [l₁, w, l₂, R₁, R₂]) (n := Ee.length + 5) (kPB := p) (kFR := 15)
      (kBt := b + 1) (kNF := b + 2) (kNc := b + 3)
      (kL₁ := Ee.length) (kR₁ := Ee.length + 3) (kL₂ := Ee.length + 2) (kR₂ := Ee.length + 4)
      (PB := PB) (FR := FR) (l₁ := l₁) (l₂ := l₂) (wm := wm) (pre := pre)
      (by simp) (by omega) (by rw [hgE _ hp, hPB]) (by omega) (by rw [hgE _ h15, hFR])
      (by omega) (by rw [hgE _ (by omega), hBt]) (by omega) (by rw [hgE _ (by omega), hNF])
      (by omega) (by rw [hgE _ (by omega), hNc])
      (by omega) (by simp) (by omega) (by rw [gr 3 (by omega)]; rfl)
      (by omega) (by rw [gr 2 (by omega)]; rfl) (by omega) (by rw [gr 4 (by omega)]; rfl)
      hpre hdig hg (hw l₁ hl₁) (hw l₂ hl₂) hTb hWY hWB hSW h5
    exact g

end AE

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
# Dense visible kind pe: the whole expression (`ModSr2LayVisKindDenseRamPeTp`)

Prefix `sr2lvkdpe`. `sr2lvkdpeE L p b` runs at the argument environment `E0` (length `b`, the
param block address at level `p`). It binds, at levels `b … b+8`:
`nK, Bt, NF, nc, H, Lp, Ex = (NF − FF) + (NO − FO), M = 2^nK, 0`
(param cells `4, E, E+1, E+7, E+8, E+9, E+1…E+4`, `E = sr2lvkdqE nb`). Then it runs the
alternative chain `sr2vpeXAc` (ModSr2LayVisKindProjRamPeAs) of the numerators
`sr2lvkdpeAE L b p α` (ModSr2LayVisKindDenseRamPeAe) at `len` (level 14) and at `0` (level `b+8`).

**`sr2lvkdpe_E_G`** (generic in the geometry `G`): the value is the capped fraction sum
`sr2lnkreVal 1 (na + 1) (pairs Ap A0) na` of the numerators. The time is `sr2lvkdpeTE`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- A uniform table bound over the alternatives. -/
noncomputable def sr2lvkdpeKfm (L : Sr2LaySpec) : ℕ := ∑ α ∈ range (L.na 0), sr2vpeKf L α

theorem sr2lvkdpe_tabOk_m (L : Sr2LaySpec) {α : ℕ} (hα : α < L.na 0) :
    Sr2lvkdpxTabOk (sr2vpeTA L α) (sr2vpeTQ L α) (sr2vpeTS L α) L.nb (sr2lvkdpeKfm L) := by
  have hT := sr2vpe_tabOk (L := L) α
  have hle : sr2vpeKf L α ≤ sr2lvkdpeKfm L :=
    single_le_sum (f := fun α => sr2vpeKf L α) (fun _ _ => Nat.zero_le _) (mem_range.2 hα)
  exact ⟨hT.lenA, hT.lenQ, hT.lenS, fun x hx => (hT.a x hx).trans hle,
    fun x hx => ⟨(hT.q x hx).1, (hT.q x hx).2.trans hle⟩, hT.s, hT.nb.trans hle⟩

/-- A param cell. -/
def sr2lvkdpeHd (p k : ℕ) : Sr2lnkrexE := .ld (.add (.v p) (.c k))

/-- **The dense pe expression.** -/
noncomputable def sr2lvkdpeE (L : Sr2LaySpec) (p b : ℕ) : Sr2lnkrexE :=
  .lett (sr2lvkdpeHd p 4)
  (.lett (sr2lvkdpeHd p (sr2lvkdqE L.nb))
  (.lett (sr2lvkdpeHd p (sr2lvkdqE L.nb + 1))
  (.lett (sr2lvkdpeHd p (sr2lvkdqE L.nb + 7))
  (.lett (sr2lvkdpeHd p (sr2lvkdqE L.nb + 8))
  (.lett (sr2lvkdpeHd p (sr2lvkdqE L.nb + 9))
  (.lett (.add (.sub (sr2lvkdpeHd p (sr2lvkdqE L.nb + 1)) (sr2lvkdpeHd p (sr2lvkdqE L.nb + 2)))
    (.sub (sr2lvkdpeHd p (sr2lvkdqE L.nb + 3)) (sr2lvkdpeHd p (sr2lvkdqE L.nb + 4))))
  (.lett (.pow2 (.v b))
  (.lett (.c 0)
    (sr2vpeXAc (sr2lvkdpeAE L b p) 14 (b + 8) 1 (L.na 0 + 1) (b + 9) (L.na 0) (L.na 0) 0
      (b + 9))))))))))

/-- The time of one numerator. -/
def sr2lvkdpeTA (nb nK Bt nc wm Kf NR NJ P Ew : ℕ) : ℕ :=
  sr2vpeAT nK Bt (sr2lvkdpeTWT NR NJ P Ew) (sr2lvkdpeTFe nb nc Bt wm Kf)

/-- The time of the expression. -/
def sr2lvkdpeTE (na nb nK Bt nc wm Kf NR NJ P Ew : ℕ) : ℕ :=
  2000 + 30 * nK + na * (2 * sr2lvkdpeTA nb nK Bt nc wm Kf NR NJ P Ew + 30) +
    sr2vpeValT (na + 1) na

theorem sr2lvkdpe_Av_le {nK Bt len Mw Mf : ℕ} {wq : ℕ → ℕ} {fv : ℕ → ℕ → ℕ}
    (hw : ∀ l, wq l ≤ Mw) (hf : ∀ l₁ l₂, fv l₁ l₂ ≤ Mf) :
    sr2vpeAv nK Bt len wq fv ≤ 2 ^ nK * 2 ^ nK * (Mw * 2 ^ (2 * Bt) * Mf) := by
  unfold sr2vpeAv
  have h : ∀ l₁ l₂, (if l₁ = l₂ then 0 else
      wq l₁ * 2 ^ (sr2lvkdpeR Bt len l₁ + sr2lvkdpeR Bt len l₂) * fv l₁ l₂) ≤
      Mw * 2 ^ (2 * Bt) * Mf := by
    intro l₁ l₂
    split_ifs
    · exact Nat.zero_le _
    · have h2 : 2 ^ (sr2lvkdpeR Bt len l₁ + sr2lvkdpeR Bt len l₂) ≤ 2 ^ (2 * Bt) :=
        Nat.pow_le_pow_right (by norm_num)
          (by have := sr2vpe_R_le Bt len l₁; have := sr2vpe_R_le Bt len l₂; omega)
      exact Nat.mul_le_mul (Nat.mul_le_mul (hw l₁) h2) (hf l₁ l₂)
  calc _ ≤ ∑ _l₁ ∈ range (2 ^ nK), ∑ _l₂ ∈ range (2 ^ nK), Mw * 2 ^ (2 * Bt) * Mf :=
        sum_le_sum fun l₁ _ => sum_le_sum fun l₂ _ => h l₁ l₂
    _ = _ := by simp [sum_const, smul_eq_mul, mul_assoc]

theorem sr2lvkdpe_wtv_le {Hh Lp Ew NR NJ M T X : ℕ} {pj lo : ℕ → ℕ} (l : ℕ)
    (hTm : sr2lvkdpxMassV NR NJ M l pj lo ≤ T) (hX : Hh + 2 ^ Ew * (NR + 1) * (Lp + 1) + T ≤ X) :
    sr2lvkdpxWTv Hh Lp Ew NR NJ M l pj lo ≤ X := by
  unfold sr2lvkdpxWTv
  have h1 : 2 ^ Ew * (NR / 2 ^ Ew + 1) * Lp ≤ 2 ^ Ew * (NR + 1) * (Lp + 1) := by
    apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (by have := Nat.div_le_self NR (2 ^ Ew); omega))
    omega
  omega

/-- The numerator of alternative `α` for the weight `wq` (generic in the geometry). -/
noncomputable def sr2lvkdpeAg (L : Sr2LaySpec) (G : Sr2lvkdGeo L.nb) (wq : ℕ → ℕ) (α : ℕ)
    (pre : List ℕ) : ℕ :=
  sr2vpeAv G.nK G.Bt pre.length wq
    (fun l₁ l₂ => sr2lvkdpxCyl G (sr2lvkdpeFac L α) (sr2lvkdpeR G.Bt pre.length l₁)
      (sr2lvkdpeR G.Bt pre.length l₂) (sr2lvkdpeD G.Bt pre l₁) (sr2lvkdpeD G.Bt pre l₂))

section EG

variable {W : ℤ} {Sm Z Dz : ℕ} {ν : ℕ → ℤ}

theorem sr2lvkdpe_hd_G {env : List ℕ} {p k PBp y : ℕ} (hp : p < env.length)
    (hPB : env.getD p 0 = PBp) (ho : sr2lvkdpxOut Sm Z Dz (PBp + k)) (hy : ν (PBp + k) = y)
    (hSW : (Sm : ℤ) ≤ W) (hyW : (y : ℤ) ≤ W) :
    Sr2lnkrexG W Sm Z Dz ν (sr2lvkdpeHd p k) env y 60 := by
  have hw : ∀ a, a < Sm → (a : ℤ) ≤ W := fun a h => le_trans (by exact_mod_cast h.le) hSW
  have v := sr2lvkdpx_v (W := W) (S := Sm) (PB := Z) (D := Dz) (ν := ν) hp hPB
    (hw _ (by have := ho.1; omega))
  have c := Sr2lnkrexG.c (W := W) (S := Sm) (PB := Z) (D := Dz) (ν := ν) (env := env) (n := k)
    (hw k (by have := ho.1; omega))
  have a := Sr2lnkrexG.add v c (hw _ ho.1)
  exact (Sr2lnkrexG.ldv a ho.1 ho.2 hy hyW).mono (by omega)

set_option maxHeartbeats 16000000 in
/-- **The dense pe expression**: value, safety and time (generic in the geometry). -/
theorem sr2lvkdpe_E_G (L : Sr2LaySpec) (G : Sr2lvkdGeo L.nb) {E0 : List ℕ}
    {b p PBp FR wm : ℕ} {pre : List ℕ}
    (hnE : E0.length = b) (hp : p < b) (h15 : 15 < b)
    (hPB : E0.getD p 0 = PBp) (hFR : E0.getD 15 0 = FR) (hLen : E0.getD 14 0 = pre.length)
    {Hh Lp NR NJ PO LO P T X : ℕ} {pj lo : ℕ → ℕ}
    (hNR : E0.getD 1 0 = NR) (hNJ : E0.getD 3 0 = NJ)
    (hPO : E0.getD 12 0 = PO) (hLO : E0.getD 9 0 = LO)
    (hout : ∀ i < sr2lvkdqNp L.nb, sr2lvkdpxOut Sm Z Dz (PBp + i))
    (c4 : ν (PBp + 4) = G.nK) (c0 : ν (PBp + sr2lvkdqE L.nb) = G.Bt)
    (c1 : ν (PBp + (sr2lvkdqE L.nb + 1)) = G.NF) (c2 : ν (PBp + (sr2lvkdqE L.nb + 2)) = G.FF)
    (c3 : ν (PBp + (sr2lvkdqE L.nb + 3)) = G.NO) (c5 : ν (PBp + (sr2lvkdqE L.nb + 4)) = G.FO)
    (c7 : ν (PBp + (sr2lvkdqE L.nb + 7)) = G.nc) (c8 : ν (PBp + (sr2lvkdqE L.nb + 8)) = Hh)
    (c9 : ν (PBp + (sr2lvkdqE L.nb + 9)) = Lp)
    (hFF : G.FF ≤ G.NF) (hFO : G.FO ≤ G.NO)
    (hmem : Sr2lvkdpxWtMem Sm Z Dz ν NR NJ PO LO pj lo)
    (hP : ∀ j < NJ, pj j ≤ P) (hT : ∀ i ≤ NR * NJ, lo i ≤ T)
    (hTs : ∀ j < NJ, ∑ v ∈ range NR, sr2lvkdpxLc lo NJ v j ≤ T)
    (hTm : ∀ l, sr2lvkdpxMassV NR NJ (2 ^ G.nK) l pj lo ≤ T)
    (hX : Hh + 2 ^ (G.NF - G.FF + (G.NO - G.FO)) * (NR + 1) * (Lp + 1) + T + Sm + NR * NJ + NJ +
      NR + P + 2 ^ G.nK + (G.NF - G.FF + (G.NO - G.FO)) + 2 ^ G.nK + 2 ≤ X)
    (hXM : 2 ^ G.nK * (P + 1) + 2 * P + 2 ^ G.nK + 4 ≤ X)
    (hXW : (X : ℤ) ≤ W)
    (hEw : ((2 ^ (G.NF - G.FF + (G.NO - G.FO)) + (G.NF - G.FF + (G.NO - G.FO)) + 1 : ℕ) : ℤ) ≤ W)
    (hpre : ∀ x ∈ pre, x < 2)
    (hdig : ∀ i < pre.length, ν (FR + i) = (pre.getD i 0 : ℤ) ∧ sr2lvkdpxOut Sm Z Dz (FR + i))
    (hg : Sr2lvkdpxGeoOk Sm Z Dz ν L.nb (sr2lvkdpeLay L.nb) (sr2lvkdpxFG G) PBp G.NF G.nc G.Bt wm)
    (hFB : ((FR + G.Bt * 2 ^ G.nK + G.Bt + 2 ^ G.nK : ℕ) : ℤ) ≤ W)
    (hWY : (sr2lvkdpxWY (sr2lvkdpeKfm L) wm : ℤ) ≤ W)
    (hWB : (sr2lvkdpxWB L.nb G.nc G.Bt (sr2lvkdpeKfm L) : ℤ) ≤ W)
    (hSW : (Sm : ℤ) ≤ W) (h5 : (5 : ℤ) ≤ W)
    {Mw : ℕ} (hMw : Hh + 2 ^ (G.NF - G.FF + (G.NO - G.FO)) * (NR + 1) * (Lp + 1) + T ≤ Mw)
    (hMw1 : 1 ≤ Mw)
    (hV : ((sr2vpeAW G.nK G.Bt pre.length Mw (sr2lvkdpeMf (sr2lvkdpeKfm L) G.Bt) : ℕ) : ℤ) ≤ W)
    (hVW : ((sr2vpeValW 1 (L.na 0 + 1) (L.na 0) (2 ^ G.nK * 2 ^ G.nK *
      (Mw * 2 ^ (2 * G.Bt) * sr2lvkdpeMf (sr2lvkdpeKfm L) G.Bt)) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W Sm Z Dz ν (sr2lvkdpeE L p b) E0
      (sr2lnkreVal 1 (L.na 0 + 1) (fun α => sr2lnkrePair
        (sr2lvkdpeAg L G (fun l => sr2lvkdpxWTv Hh Lp (G.NF - G.FF + (G.NO - G.FO)) NR NJ
          (2 ^ G.nK) l pj lo) α pre)
        (sr2lvkdpeAg L G (fun l => sr2lvkdpxWTv Hh Lp (G.NF - G.FF + (G.NO - G.FO)) NR NJ
          (2 ^ G.nK) l pj lo) α [])) (L.na 0))
      (sr2lvkdpeTE (L.na 0) L.nb G.nK G.Bt G.nc wm (sr2lvkdpeKfm L) NR NJ P
        (G.NF - G.FF + (G.NO - G.FO))) := by
  set Ew := G.NF - G.FF + (G.NO - G.FO) with hEwd
  set Mf := sr2lvkdpeMf (sr2lvkdpeKfm L) G.Bt with hMfd
  set wq := fun l => sr2lvkdpxWTv Hh Lp Ew NR NJ (2 ^ G.nK) l pj lo with hwq
  set Vb := 2 ^ G.nK * 2 ^ G.nK * (Mw * 2 ^ (2 * G.Bt) * Mf) with hVb
  set Eh := sr2lvkdqE L.nb with hEh
  have hwX : ∀ a ≤ X, (a : ℤ) ≤ W := fun a h => le_trans (by exact_mod_cast h) hXW
  have hnp : Eh + 9 < sr2lvkdqNp L.nb := by simp only [hEh, sr2lvkdqE, sr2lvkdqNp]; omega
  have hnK : G.nK < 2 ^ G.nK := Nat.lt_two_pow_self
  have hBtNF : G.Bt = G.NF + G.NO := rfl
  have hBtW : (G.Bt : ℤ) ≤ W := le_trans (by exact_mod_cast (by omega : G.Bt ≤
    FR + G.Bt * 2 ^ G.nK + G.Bt + 2 ^ G.nK)) hFB
  have hwB : ∀ a ≤ G.Bt, (a : ℤ) ≤ W := fun a h => le_trans (by exact_mod_cast h) hBtW
  have hncW : (G.nc : ℤ) ≤ W := by
    have := (sr2lvkdpx_wb_ge L.nb G.nc G.Bt (sr2lvkdpeKfm L)).1
    have h2 : G.nc ≤ (G.nc + 2) * (G.Bt + 1) := by nlinarith
    exact le_trans (by exact_mod_cast h2.trans this) hWB
  -- the bound environment
  set E9 := E0 ++ [G.nK, G.Bt, G.NF, G.nc, Hh, Lp, Ew, 2 ^ G.nK, 0] with hE9
  have hl9 : E9.length = b + 9 := by simp [hE9, hnE]
  have r0 : ∀ (xs : List ℕ) {k}, k < b → (E9 ++ xs).getD k 0 = E0.getD k 0 := fun xs k hk => by
    rw [sr2vpe_getD_E hl9 xs (by omega), hE9, sr2vpe_getD_E hnE _ hk]
  have r9 : ∀ (xs : List ℕ) (i : ℕ), i < 9 → (E9 ++ xs).getD (b + i) 0 =
      [G.nK, G.Bt, G.NF, G.nc, Hh, Lp, Ew, 2 ^ G.nK, 0].getD i 0 := fun xs i hi => by
    rw [sr2vpe_getD_E hl9 xs (by omega), hE9, ← hnE, sr2vpe_getD_r]
  -- the alternatives
  have hMf1 : 1 ≤ Mf := by rw [hMfd]; unfold sr2lvkdpeMf; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hX1 : 1 ≤ X := by omega
  have hV1 : 1 ≤ Vb := by
    rw [hVb]
    exact Nat.mul_pos (by positivity) (Nat.mul_pos (Nat.mul_pos hMw1 (by positivity)) hMf1)
  have hwqX : ∀ l, wq l ≤ Mw := fun l => sr2lvkdpe_wtv_le l (hTm l) (by omega)
  have hV0 : ((sr2vpeAW G.nK G.Bt 0 Mw Mf : ℕ) : ℤ) ≤ W :=
    le_trans (by exact_mod_cast (by unfold sr2vpeAW; omega)) hV
  have hA : ∀ α < L.na 0, ∀ xs : List ℕ, xs.length = 2 * α →
      Sr2lnkrexG W Sm Z Dz ν (sr2lvkdpeAE L b p α 14 (E9.length + 2 * α)) (E9 ++ xs)
        (sr2lvkdpeAg L G wq α pre)
        (sr2lvkdpeTA L.nb G.nK G.Bt G.nc wm (sr2lvkdpeKfm L) NR NJ P Ew) ∧
      Sr2lnkrexG W Sm Z Dz ν (sr2lvkdpeAE L b p α (b + 8) (E9.length + 2 * α + 1))
        (E9 ++ xs ++ [sr2lvkdpeAg L G wq α pre]) (sr2lvkdpeAg L G wq α [])
        (sr2lvkdpeTA L.nb G.nK G.Bt G.nc wm (sr2lvkdpeKfm L) NR NJ P Ew) := by
    intro α hα xs hxs
    have hTb := sr2lvkdpe_tabOk_m L hα
    have hle : (E9 ++ xs).length = b + 9 + 2 * α := by simp [hl9, hxs]
    rw [hl9]
    constructor
    · unfold sr2lvkdpeAg sr2lvkdpeTA
      exact sr2lvkdpe_AE_G L G α (Ee := E9 ++ xs) (n := b + 9 + 2 * α) (b := b) (p := p)
        (lLen := 14) (PB := PBp) (FR := FR) (wm := wm) (pre := pre) hle (by omega) (by omega)
        (by omega) (by omega)
        (by rw [r0 _ hp, hPB]) (by rw [r0 _ h15, hFR])
        (by rw [show b = b + 0 by rfl, r9 _ 0 (by omega)]; rfl) (by rw [r9 _ 1 (by omega)]; rfl)
        (by rw [r9 _ 2 (by omega)]; rfl) (by rw [r9 _ 3 (by omega)]; rfl)
        (by rw [r0 _ (by omega), hLen])
        (by rw [r9 _ 4 (by omega)]; rfl) (by rw [r9 _ 5 (by omega)]; rfl)
        (by rw [r9 _ 6 (by omega)]; rfl) (by rw [r9 _ 7 (by omega)]; rfl)
        (by rw [r0 _ (by omega), hNR]) (by rw [r0 _ (by omega), hNJ])
        (by rw [r0 _ (by omega), hPO]) (by rw [r0 _ (by omega), hLO])
        hmem hP hT hTs hTm hX hXM hXW hEw hpre hdig hg hFB hTb hWY hWB hSW h5 hMw hV
    · unfold sr2lvkdpeAg sr2lvkdpeTA
      have hle' : (E9 ++ xs ++ [sr2vpeAv G.nK G.Bt pre.length wq (fun l₁ l₂ =>
          sr2lvkdpxCyl G (sr2lvkdpeFac L α) (sr2lvkdpeR G.Bt pre.length l₁)
          (sr2lvkdpeR G.Bt pre.length l₂) (sr2lvkdpeD G.Bt pre l₁)
          (sr2lvkdpeD G.Bt pre l₂))]).length = b + 9 + 2 * α + 1 := by
        rw [List.length_append, hle]; rfl
      have q0 : ∀ (y : ℕ) {k}, k < b + 9 + 2 * α →
          (E9 ++ xs ++ [y]).getD k 0 = (E9 ++ xs).getD k 0 :=
        fun y k hk => sr2vpe_getD_E hle [y] hk
      exact sr2lvkdpe_AE_G L G α (n := b + 9 + 2 * α + 1) (b := b) (p := p)
        (lLen := b + 8) (PB := PBp) (FR := FR) (wm := wm) (pre := []) hle' (by omega) (by omega)
        (by omega) (by omega)
        (by rw [q0 _ (by omega), r0 _ hp, hPB]) (by rw [q0 _ (by omega), r0 _ h15, hFR])
        (by rw [q0 _ (by omega), show b = b + 0 by rfl, r9 _ 0 (by omega)]; rfl)
        (by rw [q0 _ (by omega), r9 _ 1 (by omega)]; rfl)
        (by rw [q0 _ (by omega), r9 _ 2 (by omega)]; rfl)
        (by rw [q0 _ (by omega), r9 _ 3 (by omega)]; rfl)
        (by rw [q0 _ (by omega), r9 _ 8 (by omega)]; rfl)
        (by rw [q0 _ (by omega), r9 _ 4 (by omega)]; rfl)
        (by rw [q0 _ (by omega), r9 _ 5 (by omega)]; rfl)
        (by rw [q0 _ (by omega), r9 _ 6 (by omega)]; rfl)
        (by rw [q0 _ (by omega), r9 _ 7 (by omega)]; rfl)
        (by rw [q0 _ (by omega), r0 _ (by omega), hNR])
        (by rw [q0 _ (by omega), r0 _ (by omega), hNJ])
        (by rw [q0 _ (by omega), r0 _ (by omega), hPO])
        (by rw [q0 _ (by omega), r0 _ (by omega), hLO])
        hmem hP hT hTs hTm hX hXM hXW hEw (by simp) (by simp) hg hFB hTb hWY hWB hSW h5 hMw hV0
  have hVa : ∀ i < L.na 0, sr2lvkdpeAg L G wq i pre ≤ Vb ∧ sr2lvkdpeAg L G wq i [] ≤ Vb :=
    fun i hi => ⟨sr2lvkdpe_Av_le hwqX (fun _ _ => sr2lvkdpe_cyl_le L G i _ _ _ _
        (sr2lvkdpe_tabOk_m L hi)),
      sr2lvkdpe_Av_le hwqX (fun _ _ => sr2lvkdpe_cyl_le L G i _ _ _ _ (sr2lvkdpe_tabOk_m L hi))⟩
  have hC := sr2vpe_Ac_G (W := W) (Sm := Sm) (Z := Z) (Dz := Dz) (ν := ν) (sr2lvkdpeAE L b p) 14
    (b + 8) 1 (L.na 0 + 1) (L.na 0) E9 (Ap := fun α => sr2lvkdpeAg L G wq α pre)
    (A0 := fun α => sr2lvkdpeAg L G wq α []) hA hVa hV1 hVW
  rw [hl9] at hC
  -- the bindings, from the inside out
  have e9 : E0 ++ [G.nK, G.Bt, G.NF, G.nc, Hh, Lp, Ew, 2 ^ G.nK] ++ [0] = E9 := by simp [hE9]
  have g9 := Sr2lnkrexG.lett (Sr2lnkrexG.c (W := W) (S := Sm) (PB := Z) (D := Dz) (ν := ν)
    (env := E0 ++ [G.nK, G.Bt, G.NF, G.nc, Hh, Lp, Ew, 2 ^ G.nK]) (n := 0) (hwX 0 (by omega)))
    (by rw [e9]; exact hC)
  have gl : ∀ (xs : List ℕ) {k}, k < b → (E0 ++ xs).getD k 0 = E0.getD k 0 :=
    fun xs k hk => sr2vpe_getD_E hnE xs hk
  have hd : ∀ (xs : List ℕ) {k y : ℕ}, k < sr2lvkdqNp L.nb → ν (PBp + k) = y → (y : ℤ) ≤ W →
      Sr2lnkrexG W Sm Z Dz ν (sr2lvkdpeHd p k) (E0 ++ xs) y 60 := fun xs k y hk hy hyW =>
    sr2lvkdpe_hd_G (by simp; omega) (by rw [gl xs hp, hPB]) (hout k hk) hy hSW hyW
  have e8 : E0 ++ [G.nK, G.Bt, G.NF, G.nc, Hh, Lp, Ew] ++ [2 ^ G.nK] =
      E0 ++ [G.nK, G.Bt, G.NF, G.nc, Hh, Lp, Ew, 2 ^ G.nK] := by simp
  have vb := sr2lvkdpx_v (W := W) (S := Sm) (PB := Z) (D := Dz) (ν := ν)
    (env := E0 ++ [G.nK, G.Bt, G.NF, G.nc, Hh, Lp, Ew]) (k := b) (x := G.nK) (by simp; omega)
    (by rw [← hnE, show E0.length = E0.length + 0 by rfl, sr2vpe_getD_r]; rfl) (hwX _ (by omega))
  have g8 := Sr2lnkrexG.lett (Sr2lnkrexG.pow2 vb (hwX _ (by omega))) (by rw [e8]; exact g9)
  have e7 : E0 ++ [G.nK, G.Bt, G.NF, G.nc, Hh, Lp] ++ [Ew] =
      E0 ++ [G.nK, G.Bt, G.NF, G.nc, Hh, Lp, Ew] := by simp
  have gE := Sr2lnkrexG.add
    (Sr2lnkrexG.sub (hd [G.nK, G.Bt, G.NF, G.nc, Hh, Lp] (by omega) c1 (hwB _ (by omega)))
      (hd [G.nK, G.Bt, G.NF, G.nc, Hh, Lp] (by omega) c2 (hwB _ (by omega))))
    (Sr2lnkrexG.sub (hd [G.nK, G.Bt, G.NF, G.nc, Hh, Lp] (by omega) c3 (hwB _ (by omega)))
      (hd [G.nK, G.Bt, G.NF, G.nc, Hh, Lp] (by omega) c5 (hwB _ (by omega))))
    (le_trans (by exact_mod_cast Nat.le_succ_of_le (Nat.le_add_left Ew (2 ^ Ew))) hEw)
  have g7 := Sr2lnkrexG.lett gE (by rw [e7]; exact g8)
  have hLpX : Lp ≤ X := by
    have : Lp + 1 ≤ 2 ^ Ew * (NR + 1) * (Lp + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by positivity) (by omega))
    omega
  have g6 := Sr2lnkrexG.lett (hd [G.nK, G.Bt, G.NF, G.nc, Hh] (by omega) c9 (hwX _ hLpX))
    (by rw [show E0 ++ [G.nK, G.Bt, G.NF, G.nc, Hh] ++ [Lp] =
      E0 ++ [G.nK, G.Bt, G.NF, G.nc, Hh, Lp] by simp]; exact g7)
  have g5 := Sr2lnkrexG.lett (hd [G.nK, G.Bt, G.NF, G.nc] (by omega) c8 (hwX _ (by omega)))
    (by rw [show E0 ++ [G.nK, G.Bt, G.NF, G.nc] ++ [Hh] =
      E0 ++ [G.nK, G.Bt, G.NF, G.nc, Hh] by simp]; exact g6)
  have g4 := Sr2lnkrexG.lett (hd [G.nK, G.Bt, G.NF] (by omega) c7 hncW)
    (by rw [show E0 ++ [G.nK, G.Bt, G.NF] ++ [G.nc] =
      E0 ++ [G.nK, G.Bt, G.NF, G.nc] by simp]; exact g5)
  have g3 := Sr2lnkrexG.lett (hd [G.nK, G.Bt] (by omega) c1 (hwB _ (by omega)))
    (by rw [show E0 ++ [G.nK, G.Bt] ++ [G.NF] = E0 ++ [G.nK, G.Bt, G.NF] by simp]; exact g4)
  have g2 := Sr2lnkrexG.lett (hd [G.nK] (by omega) c0 hBtW)
    (by rw [show E0 ++ [G.nK] ++ [G.Bt] = E0 ++ [G.nK, G.Bt] by simp]; exact g3)
  have g1 := Sr2lnkrexG.lett (hd [] (by omega) c4 (hwX _ (by omega)))
    (by rw [List.append_nil]; exact g2)
  rw [List.append_nil] at g1
  unfold sr2lvkdpeE
  refine g1.mono ?_
  unfold sr2lvkdpeTE
  omega

end EG

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Dense visible kind pe: the value of the expression is `fam.pe` (`ModSr2LayVisKindDenseRamPeTv`)

Prefix `sr2lvkdpe`. **`sr2lvkdpe_E_val`**: at the dense geometry `sr2lvkdGeoOf L W N es`, with the
param values `H = Pw(R+B−k)`, `Lp = Pw(B−k)` and the CSR mass (`pj = sr2lvkdpxPj π`, `lo` with
`hcard`), the value of `sr2lvkdpe_E_G` is `(sr2lvkdFamAt …).pe pre`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Tv

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {N : ℕ} {es : List ℕ}

/-- The `R + B − k` power. -/
noncomputable def sr2lvkdpeHh (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lvkdPw N ((S.st (sr2lvkdXs N es)).R + (S.st (sr2lvkdXs N es)).B - L.k (sr2lvkdXs N es))

/-- The `B − k` power. -/
noncomputable def sr2lvkdpeLp (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lvkdPw N ((S.st (sr2lvkdXs N es)).B - L.k (sr2lvkdXs N es))

theorem sr2lvkdpe_WTv_eq {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (lo : ℕ → ℕ)
    (hcard : ∀ (v : Fin numR) (j : Fin numJ),
      (inst.L v j).card = lo (v.val * numJ + j.val + 1) - lo (v.val * numJ + j.val)) (l : ℕ) :
    sr2lvkdpxWTv (sr2lvkdpeHh S L N es) (sr2lvkdpeLp S L N es)
        ((sr2lvkdGeoOf L W N es).NF - (sr2lvkdGeoOf L W N es).FF +
          ((sr2lvkdGeoOf L W N es).NO - (sr2lvkdGeoOf L W N es).FO)) numR numJ
        (2 ^ (sr2lvkdGeoOf L W N es).nK) l (sr2lvkdpxPj π) lo =
      sr2lvkdWq S L (sr2lvkdGeoOf L W N es) N es inst π l 0 := by
  unfold sr2lvkdpxWTv
  rw [sr2lvkdpx_mass_eq inst π _ l lo hcard]
  rfl

/-- **The value of the expression is the dense `pe`.** -/
theorem sr2lvkdpe_E_val (η : ℚ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w) (lo : ℕ → ℕ)
    (hcard : ∀ (v : Fin numR) (j : Fin numJ),
      (inst.L v j).card = lo (v.val * numJ + j.val + 1) - lo (v.val * numJ + j.val))
    {pre : List ℕ}
    (hlen : pre.length ≤ (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt)
    (hlt : ∀ x ∈ pre, x < 2) :
    sr2lnkreVal 1 (L.na 0 + 1) (fun α => sr2lnkrePair
        (sr2lvkdpeAg L (sr2lvkdGeoOf L W N es) (fun l => sr2lvkdpxWTv (sr2lvkdpeHh S L N es)
          (sr2lvkdpeLp S L N es) ((sr2lvkdGeoOf L W N es).NF - (sr2lvkdGeoOf L W N es).FF +
          ((sr2lvkdGeoOf L W N es).NO - (sr2lvkdGeoOf L W N es).FO)) numR numJ
          (2 ^ (sr2lvkdGeoOf L W N es).nK) l (sr2lvkdpxPj π) lo) α pre)
        (sr2lvkdpeAg L (sr2lvkdGeoOf L W N es) (fun l => sr2lvkdpxWTv (sr2lvkdpeHh S L N es)
          (sr2lvkdpeLp S L N es) ((sr2lvkdGeoOf L W N es).NF - (sr2lvkdGeoOf L W N es).FF +
          ((sr2lvkdGeoOf L W N es).NO - (sr2lvkdGeoOf L W N es).FO)) numR numJ
          (2 ^ (sr2lvkdGeoOf L W N es).nK) l (sr2lvkdpxPj π) lo) α [])) (L.na 0) =
      (sr2lvkdFamAt S L W η N es inst π rd).pe pre := by
  rw [sr2lvkdpe_pe_val S L W N es η inst π rd hlen hlt]
  congr 1
  funext α
  have hw : (fun l => sr2lvkdpxWTv (sr2lvkdpeHh S L N es) (sr2lvkdpeLp S L N es)
      ((sr2lvkdGeoOf L W N es).NF - (sr2lvkdGeoOf L W N es).FF +
        ((sr2lvkdGeoOf L W N es).NO - (sr2lvkdGeoOf L W N es).FO)) numR numJ
      (2 ^ (sr2lvkdGeoOf L W N es).nK) l (sr2lvkdpxPj π) lo) =
      fun l => sr2lvkdWq S L (sr2lvkdGeoOf L W N es) N es inst π l 0 :=
    funext fun l => sr2lvkdpe_WTv_eq inst π lo hcard l
  rw [hw]
  rfl

end Tv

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
# Dense visible kind pe: the procedure (`ModSr2LayVisKindDenseRamPeCl`)

Prefix `sr2lvkdpe`. The body `sr2lvkdpeBody L m iLog iDiv iPow` is the expression procedure
(`sr2lnkrexBody`, ModSr2LayNestedKindRamPeEx) of `sr2lvkdpeE L (17+m) (18+m)` with its scratch at
`BASE` (argument 16). **`sr2lvkdpe_call`**: it meets the pe contract's postcondition, run under the
space restricted to `PB + np` (`PB = BASE + bnd`, the param block), so every word bound comes
from `PB + np + sr2lvkdpeXq ≤ lim.space` (`sr2lvkdpeXq` is instance-size only, no addresses).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-- **The pe body.** -/
noncomputable def sr2lvkdpeBody (L : Sr2LaySpec) (m iLog iDiv iPow : ℕ) : Stmt :=
  sr2lnkrexBody (18 + m) 16 iDiv iPow iLog (sr2lvkdpeE L (17 + m) (18 + m))

/-- The work block length (the least output-bound constant). -/
noncomputable def sr2lvkdpeDz (L : Sr2LaySpec) (m : ℕ) : ℕ :=
  18 + m + sr2lnkrexDep (sr2lvkdpeE L (17 + m) (18 + m))

theorem sr2lvkdpe_FF_le {nb : ℕ} (G : Sr2lvkdGeo nb) : G.FF ≤ G.NF ∧ G.FO ≤ G.NO := by
  unfold Sr2lvkdGeo.FF Sr2lvkdGeo.NF Sr2lvkdGeo.FO Sr2lvkdGeo.NO Sr2lvkdGeo.wF Sr2lvkdGeo.wO
  exact ⟨sum_le_sum fun j _ => Nat.le_add_left _ _, sum_le_sum fun j _ => Nat.le_add_left _ _⟩

/-- The max cell width. -/
noncomputable def sr2lvkdpeWm {nb : ℕ} (G : Sr2lvkdGeo nb) : ℕ :=
  (range nb).sup fun j => (range (G.nc + 1)).sup fun c =>
    max (sr2lvkdpxCwF (sr2lvkdpxFG G) (G.nc + 1) j c) (sr2lvkdpxCwO (sr2lvkdpxFG G) (G.nc + 1) j c)

theorem sr2lvkdpe_wm {nb : ℕ} (G : Sr2lvkdGeo nb) : ∀ j < nb, ∀ c < G.nc + 1,
    sr2lvkdpxCwF (sr2lvkdpxFG G) (G.nc + 1) j c ≤ sr2lvkdpeWm G ∧
    sr2lvkdpxCwO (sr2lvkdpxFG G) (G.nc + 1) j c ≤ sr2lvkdpeWm G := by
  intro j hj c hc
  have h1 := le_sup (f := fun c => max (sr2lvkdpxCwF (sr2lvkdpxFG G) (G.nc + 1) j c)
    (sr2lvkdpxCwO (sr2lvkdpxFG G) (G.nc + 1) j c)) (mem_range.2 hc)
  have h2 := le_sup (f := fun j => (range (G.nc + 1)).sup fun c =>
    max (sr2lvkdpxCwF (sr2lvkdpxFG G) (G.nc + 1) j c) (sr2lvkdpxCwO (sr2lvkdpxFG G) (G.nc + 1) j c))
    (mem_range.2 hj)
  have h := h1.trans h2
  exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

/-- The param block as the factor-builder layout. -/
theorem sr2lvkdpe_geo_mem {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ}
    {N : ℕ} {es : List ℕ} {ν : ℕ → ℤ} {PBp Sm Z Dz : ℕ}
    (V : Sr2lvkdxVals S L W η N es (fun x => ν (PBp + x)))
    (hout : ∀ i < sr2lvkdqNp L.nb, sr2lvkdpxOut Sm Z Dz (PBp + i)) :
    ∀ k < 6, ∀ j < L.nb, ν (PBp + ((sr2lvkdpeLay L.nb).oa k + (sr2lvkdpeLay L.nb).st k * j)) =
      (sr2lvkdpxFG (sr2lvkdGeoOf L W N es) k j : ℤ) ∧
      sr2lvkdpxOut Sm Z Dz (PBp + ((sr2lvkdpeLay L.nb).oa k + (sr2lvkdpeLay L.nb).st k * j)) := by
  intro k hk j hj
  obtain ⟨f0, f1, f2, f3, f4, f5⟩ := sr2lvkdpx_FG (sr2lvkdGeoOf L W N es) ⟨j, hj⟩
  have hE : sr2lvkdqE L.nb = 10 + 5 * L.nb := rfl
  have hNp : sr2lvkdqNp L.nb = 26 + 8 * L.nb := rfl
  refine ⟨?_, hout _ ?_⟩
  · interval_cases k
    · rw [show (sr2lvkdpeLay L.nb).oa 0 + (sr2lvkdpeLay L.nb).st 0 * j = 10 + 5 * j by
        simp [sr2lvkdpeLay], f0]
      exact V.mF ⟨j, hj⟩
    · rw [show (sr2lvkdpeLay L.nb).oa 1 + (sr2lvkdpeLay L.nb).st 1 * j = 10 + 5 * j + 1 by
        simp [sr2lvkdpeLay]; omega, f1]
      exact V.fF ⟨j, hj⟩
    · rw [show (sr2lvkdpeLay L.nb).oa 2 + (sr2lvkdpeLay L.nb).st 2 * j = 10 + 5 * j + 2 by
        simp [sr2lvkdpeLay]; omega, f2]
      exact V.mO ⟨j, hj⟩
    · rw [show (sr2lvkdpeLay L.nb).oa 3 + (sr2lvkdpeLay L.nb).st 3 * j = 10 + 5 * j + 3 by
        simp [sr2lvkdpeLay]; omega, f3]
      exact V.fO ⟨j, hj⟩
    · rw [show (sr2lvkdpeLay L.nb).oa 4 + (sr2lvkdpeLay L.nb).st 4 * j =
        sr2lvkdqE L.nb + 16 + 3 * j by simp [sr2lvkdpeLay], f4]
      exact V.offF ⟨j, hj⟩
    · rw [show (sr2lvkdpeLay L.nb).oa 5 + (sr2lvkdpeLay L.nb).st 5 * j =
        sr2lvkdqE L.nb + 16 + 3 * j + 1 by simp [sr2lvkdpeLay]; omega, f5]
      exact V.offO ⟨j, hj⟩
  · simp only [sr2lvkdpeLay]
    split_ifs <;> omega

/-- The weight bound (instance sizes only). -/
noncomputable def sr2lvkdpeMwv (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (N : ℕ) (es : List ℕ) (numR numJ w : ℕ) : ℕ :=
  sr2lvkdpeHh S L N es + 2 ^ ((sr2lvkdGeoOf L W N es).NF - (sr2lvkdGeoOf L W N es).FF +
    ((sr2lvkdGeoOf L W N es).NO - (sr2lvkdGeoOf L W N es).FO)) * (numR + 1) *
    (sr2lvkdpeLp S L N es + 1) + numR * numJ * 2 ^ w + 1

/-- **All word bounds of the expression** above the restricted space (instance sizes only). -/
noncomputable def sr2lvkdpeXq (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (N : ℕ) (es : List ℕ) (numR numJ w nP : ℕ) : ℕ :=
  sr2lvkdpeMwv S L W N es numR numJ w + numR * numJ + numJ + numR +
    2 ^ (sr2lvkdGeoOf L W N es).nK * (nP + 1) + 2 * nP + 2 * 2 ^ (sr2lvkdGeoOf L W N es).nK +
    2 ^ ((sr2lvkdGeoOf L W N es).NF - (sr2lvkdGeoOf L W N es).FF +
      ((sr2lvkdGeoOf L W N es).NO - (sr2lvkdGeoOf L W N es).FO)) +
    ((sr2lvkdGeoOf L W N es).NF - (sr2lvkdGeoOf L W N es).FF +
      ((sr2lvkdGeoOf L W N es).NO - (sr2lvkdGeoOf L W N es).FO)) +
    (sr2lvkdGeoOf L W N es).Bt * 2 ^ (sr2lvkdGeoOf L W N es).nK + (sr2lvkdGeoOf L W N es).Bt +
    sr2lvkdpxWY (sr2lvkdpeKfm L) (sr2lvkdpeWm (sr2lvkdGeoOf L W N es)) +
    sr2lvkdpxWB L.nb (sr2lvkdGeoOf L W N es).nc (sr2lvkdGeoOf L W N es).Bt (sr2lvkdpeKfm L) +
    sr2vpeAW (sr2lvkdGeoOf L W N es).nK (sr2lvkdGeoOf L W N es).Bt
      ((sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt) (sr2lvkdpeMwv S L W N es numR numJ w)
      (sr2lvkdpeMf (sr2lvkdpeKfm L) (sr2lvkdGeoOf L W N es).Bt) +
    sr2vpeValW 1 (L.na 0 + 1) (L.na 0) (2 ^ (sr2lvkdGeoOf L W N es).nK *
      2 ^ (sr2lvkdGeoOf L W N es).nK * (sr2lvkdpeMwv S L W N es numR numJ w *
        2 ^ (2 * (sr2lvkdGeoOf L W N es).Bt) *
        sr2lvkdpeMf (sr2lvkdpeKfm L) (sr2lvkdGeoOf L W N es).Bt)) + 20

/-- The time of the call (instance sizes). -/
noncomputable def sr2lvkdpeTc (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (N : ℕ)
    (es : List ℕ) (m numR numJ nP : ℕ) : ℕ :=
  10 * (18 + m) + sr2lvkdpeTE (L.na 0) L.nb (sr2lvkdGeoOf L W N es).nK (sr2lvkdGeoOf L W N es).Bt
    (sr2lvkdGeoOf L W N es).nc (sr2lvkdpeWm (sr2lvkdGeoOf L W N es)) (sr2lvkdpeKfm L) numR numJ nP
    ((sr2lvkdGeoOf L W N es).NF - (sr2lvkdGeoOf L W N es).FF +
      ((sr2lvkdGeoOf L W N es).NO - (sr2lvkdGeoOf L W N es).FO)) + 10

set_option maxHeartbeats 16000000 in
/-- **The pe procedure**, at the restricted space. -/
theorem sr2lvkdpe_call {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 < η) {m : ℕ} {Q : Program} {i nl bnd : ℕ}
    (hQ : Q[i]? = some (sr2lvkdpeBody L m nl (nl + 1) (nl + 2)))
    (hlog : Q[nl]? = some srLog2Body) (hdv : Q[nl + 1]? = some srDivNatBody)
    (hpw : Q[nl + 2]? = some paPow2Body) (hbnd : sr2lvkdpeDz L m ≤ bnd)
    (lim : Limits) (dp N : ℕ) (es : List ℕ) (hm : es.length = m) (numR numI numJ w nP : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (POOL SLOTS FR BASE : ℕ) (pre : List ℕ)
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE)
    (hlen : pre.length ≤ (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt)
    (hrad : ∀ x ∈ pre, x < 2) (hdig : Sr2lcDigitsAt μ FR pre)
    (hFR : FR + (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt ≤ BASE)
    (hseg : Seg μ (BASE + bnd) (sr2lvkdqPar L W η N es))
    (hsp : BASE + bnd + sr2lvkdqNp L.nb + sr2lvkdpeXq S L W N es numR numJ w nP ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : dp < lim.depth) :
    Meets lim Q i dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(pre.length : ℤ), (FR : ℤ), (BASE : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [((BASE + bnd : ℕ) : ℤ)]) μ
      (sr2lvkdpeTc L W N es m numR numJ nP)
      (fun res μ' =>
        res = ((sr2lvkdFamAt S L W η N es inst π (Sr2lcRd.ofCsr csr)).pe pre : ℤ) ∧
        ∀ a < BASE, μ' a = μ a) := by
  set G := sr2lvkdGeoOf L W N es with hG
  set PBp := BASE + bnd with hPBp
  set Sp := PBp + sr2lvkdqNp L.nb with hSp
  set Dz := sr2lvkdpeDz L m with hDz
  set Xq := sr2lvkdpeXq S L W N es numR numJ w nP with hXq
  set E0 : List ℕ := [N, numR, numI, numJ, 2 ^ w, csr.T_TAB, csr.E_OFF, csr.E_I, csr.E_D, csr.L_OFF,
    csr.L_VAL, nP, POOL, SLOTS, pre.length, FR, BASE] ++ es ++ [PBp] with hE0
  rw [sr2lvkdpe_args]
  set args := E0.map (fun n : ℕ => (n : ℤ)) with hargs
  have hE0l : E0.length = 18 + m := by simp [hE0, hm]; omega
  have hal : args.length = 18 + m := by simp [hargs, hE0l]
  have hEnv : args.map Int.toNat = E0 := by rw [hargs]; exact sr2lvkdpe_args_toNat E0
  have hDz1 : 18 + m ≤ Dz := by simp only [hDz, sr2lvkdpeDz]; omega
  set ν := sr2lnkrtEdIn BASE args μ with hν
  have hνlo : ∀ a < BASE, ν a = μ a := fun a ha => sr2lnkrtEd_in_out (Or.inl ha)
  have hνhi : ∀ a, BASE + Dz ≤ a → ν a = μ a := fun a ha =>
    sr2lnkrtEd_in_out (Or.inr (by rw [hal]; omega))
  -- the environment
  have g17 : ∀ k < 17, E0.getD k 0 = ([N, numR, numI, numJ, 2 ^ w, csr.T_TAB, csr.E_OFF, csr.E_I,
      csr.E_D, csr.L_OFF, csr.L_VAL, nP, POOL, SLOTS, pre.length, FR, BASE] : List ℕ).getD k 0 :=
    fun k hk => by
      rw [hE0, List.append_assoc]
      exact sr2vpe_getD_E (by simp) _ hk
  have gPB : E0.getD (17 + m) 0 = PBp := by
    have h := sr2vpe_getD_last ([N, numR, numI, numJ, 2 ^ w, csr.T_TAB, csr.E_OFF, csr.E_I,
      csr.E_D, csr.L_OFF, csr.L_VAL, nP, POOL, SLOTS, pre.length, FR, BASE] ++ es) PBp
    simp only [List.length_append, hm] at h
    rw [hE0, show 17 + m = 17 + m by rfl]
    simpa [add_comm] using h
  -- the param block
  have hsegν : Seg ν PBp (sr2lvkdqPar L W η N es) := fun k hk => by
    rw [hνhi _ (by omega)]; exact hseg k hk
  have hdom : S.dom (sr2lvkdXs N es) := hpre.dom
  have V := sr2lvkdpa_vals hL W hη hdom hsegν
  have hout : ∀ k < sr2lvkdqNp L.nb, sr2lvkdpxOut Sp BASE Dz (PBp + k) := fun k hk =>
    ⟨by omega, Or.inr (by omega)⟩
  have hgeo := sr2lvkdpx_geo_ok G (lay := sr2lvkdpeLay L.nb) (PB := PBp)
    (wm := sr2lvkdpeWm G) (sr2lvkdpe_geo_mem V hout) (sr2lvkdpe_wm G)
  -- the weight
  obtain ⟨hmem, hP, hT, hTs, hTm, hcard⟩ := sr2vpe_wt_csr (Sm := Sp) (Z := BASE) (D := Dz) csr hpre
    hνlo (by omega) le_rfl
  -- the words
  have hXW : ((Sp + Xq : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega)) hsw
  have hw : ∀ a ≤ Sp + Xq, (a : ℤ) ≤ lim.word := fun a ha => le_trans (by exact_mod_cast ha) hXW
  have hXq := hXq
  unfold sr2lvkdpeXq at hXq
  simp only [← hG] at hXq
  have hMw : sr2lvkdpeHh S L N es + 2 ^ (G.NF - G.FF + (G.NO - G.FO)) * (numR + 1) *
      (sr2lvkdpeLp S L N es + 1) + numR * numJ * 2 ^ w ≤ sr2lvkdpeMwv S L W N es numR numJ w :=
    Nat.le_succ _
  have hMw1 : 1 ≤ sr2lvkdpeMwv S L W N es numR numJ w := Nat.le_add_left 1 _
  have hAW : sr2vpeAW G.nK G.Bt pre.length (sr2lvkdpeMwv S L W N es numR numJ w)
      (sr2lvkdpeMf (sr2lvkdpeKfm L) G.Bt) ≤ sr2vpeAW G.nK G.Bt (G.nT * G.Bt)
      (sr2lvkdpeMwv S L W N es numR numJ w) (sr2lvkdpeMf (sr2lvkdpeKfm L) G.Bt) := by
    unfold sr2vpeAW; omega
  have hFF := sr2lvkdpe_FF_le G
  have zq1 : 0 ≤ numR * numJ := Nat.zero_le _
  have zq2 : 0 ≤ 2 ^ G.nK * (nP + 1) := Nat.zero_le _
  have zq3 : 0 ≤ G.Bt * 2 ^ G.nK := Nat.zero_le _
  have zq4 : 0 < 2 ^ G.nK := by positivity
  have zq5 : 0 < 2 ^ (G.NF - G.FF + (G.NO - G.FO)) := by positivity
  have zq6 : 0 ≤ numR * numJ * 2 ^ w := Nat.zero_le _
  have zq7 : 0 ≤ 2 ^ (G.NF - G.FF + (G.NO - G.FO)) * (numR + 1) * (sr2lvkdpeLp S L N es + 1) :=
    Nat.zero_le _
  have hEG := sr2lvkdpe_E_G (W := lim.word) (Sm := Sp) (Z := BASE) (Dz := Dz) (ν := ν) L G
    (E0 := E0) (b := 18 + m) (p := 17 + m) (PBp := PBp) (FR := FR) (wm := sr2lvkdpeWm G)
    (pre := pre) (Hh := sr2lvkdpeHh S L N es) (Lp := sr2lvkdpeLp S L N es) (NR := numR)
    (NJ := numJ) (PO := POOL) (LO := csr.L_OFF) (P := nP) (T := numR * numJ * 2 ^ w)
    (X := Sp + Xq) (pj := sr2lvkdpxPj π) (lo := csr.lOff)
    hE0l (by omega) (by omega) gPB (by rw [g17 15 (by omega)]; rfl)
    (by rw [g17 14 (by omega)]; rfl) (by rw [g17 1 (by omega)]; rfl)
    (by rw [g17 3 (by omega)]; rfl) (by rw [g17 12 (by omega)]; rfl)
    (by rw [g17 9 (by omega)]; rfl) hout V.nK V.bt V.nf V.ff V.no V.fo V.nc V.pH V.pL
    hFF.1 hFF.2 hmem hP hT hTs (hTm (2 ^ G.nK)) (by omega) (by omega) hXW (hw _ (by omega)) hrad
    (fun k hk => ⟨by rw [hνlo _ (by omega)]; rw [hdig k hk, List.getD_eq_getElem _ _ hk],
      ⟨by omega, Or.inl (by omega)⟩⟩)
    hgeo (hw _ (by omega)) (hw _ (by omega)) (hw _ (by omega)) (hw _ (by omega))
    (by have := hw 5 (by omega); exact_mod_cast this)
    hMw hMw1 (hw _ (by omega)) (hw _ (by omega))
  rw [← hEnv] at hEG
  have hrun := sr2lnkrex_meets (lim := { lim with space := Sp }) (dp := dp) (PB := BASE) (D := Dz)
    (e := sr2lvkdpeE L (17 + m) (18 + m)) hQ hdv hpw hlog (args := args) (μ := μ) hal
    (by omega) (by
        have h := g17 16 (by omega)
        simp only [hargs, List.getD_eq_getElem?_getD, List.getElem?_map] at h ⊢
        rcases hx : E0[16]? with _ | x <;> simp [hx] at h ⊢ <;> omega)
    (by simp only [hDz, sr2lvkdpeDz]; omega) (by simp only; omega) (by simp only; exact_mod_cast
      (le_trans (by exact_mod_cast (by omega : Sp ≤ Sp + Xq)) hXW)) hd
    (fun a ha => by
      rw [hargs, List.mem_map] at ha
      obtain ⟨n, -, rfl⟩ := ha
      positivity) hEG.2.1
  refine ((sr2lvkdfw_restrict (by omega) hrun).mono ?_ ?_)
  · have h2 : sr2lnkrexT (sr2lnkrtEdIn BASE args μ) (sr2lvkdpeE L (17 + m) (18 + m))
        (List.map Int.toNat args) ≤ sr2lvkdpeTE (L.na 0) L.nb G.nK G.Bt G.nc (sr2lvkdpeWm G)
          (sr2lvkdpeKfm L) numR numJ nP (G.NF - G.FF + (G.NO - G.FO)) := hEG.2.2
    have h3 : sr2lvkdpeTc L W N es m numR numJ nP = 10 * (18 + m) +
        sr2lvkdpeTE (L.na 0) L.nb G.nK G.Bt G.nc (sr2lvkdpeWm G)
          (sr2lvkdpeKfm L) numR numJ nP (G.NF - G.FF + (G.NO - G.FO)) + 10 := rfl
    rw [h3]
    omega
  · rintro r μ' ⟨⟨h1, h2⟩, -⟩
    refine ⟨?_, h2⟩
    rw [h1, hEG.1, sr2lvkdpe_E_val η inst π (Sr2lcRd.ofCsr csr) csr.lOff hcard hlen hrad]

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
# Dense visible kind pe, time part 1: the polynomial shape (`ModSr2LayVisKindDenseRamPeDn3`)

Prefix `sr2lvkdpd`. **`sr2lvkdpd_TE_le`**: with every count at most `Z`, `2^wm ≤ Z`,
`sr2lvkdpeTE ≤ Kt Z^23 (2^nK NR NJ + 2^nK 2^nK)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The constant of `sr2lvkdpd_TFe_le`. -/
def sr2lvkdpdCF : ℕ := 30000 * 1850 ^ 10 + 300

set_option maxHeartbeats 4000000 in
theorem sr2lvkdpd_TFe_le {nb nc Bt wm Kf Z : ℕ} (hZ : 1 ≤ Z) (hnb : nb ≤ Z) (hnc : nc + 1 ≤ Z)
    (hBt : Bt ≤ Z) (hwm : wm ≤ Z) (hY : 2 ^ wm ≤ Z) (hKf : Kf ≤ Z) :
    sr2lvkdpeTFe nb nc Bt wm Kf ≤ sr2lvkdpdCF * Z ^ 20 := by
  unfold sr2lvkdpeTFe
  have hZ1 : 1 ≤ 1850 * Z ^ 2 := by
    have : 1 ≤ Z ^ 2 := Nat.one_le_pow _ _ hZ
    omega
  have z2 : Z ≤ Z ^ 2 := by simpa using Nat.pow_le_pow_right hZ (show 1 ≤ 2 by norm_num)
  have hF : sr2lvkdpxTFJ nb Kf wm ≤ 1850 * Z ^ 2 := by
    unfold sr2lvkdpxTFJ
    have : 400 * Kf * (wm + 1) ≤ 400 * Z * (Z + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hKf) (by omega)
    have e : 400 * Z * (Z + 1) = 400 * Z ^ 2 + 400 * Z := by ring
    nlinarith
  have hD := sr2vpz_TDS_le (nb := nb) (nc := nc) (Bt := Bt) (wm := wm)
    (tF := sr2lvkdpxTFJ nb Kf wm) hZ1 (by nlinarith) (by nlinarith)
    (by nlinarith) (by nlinarith) (by nlinarith) hF
  have e1 : (1850 * Z ^ 2) ^ 10 = 1850 ^ 10 * Z ^ 20 := by rw [mul_pow, ← pow_mul]
  have z0 : 1 ≤ Z ^ 20 := Nat.one_le_pow _ _ hZ
  unfold sr2lvkdpdCF
  rw [e1] at hD
  nlinarith

/-- The constant of `sr2lvkdpd_TE_le`. -/
def sr2lvkdpdKt : ℕ := 4 * (sr2lvkdpdCF + 7000) + 4000

set_option maxHeartbeats 4000000 in
/-- **The polynomial shape of the dense pe time.** -/
theorem sr2lvkdpd_TE_le {na nb nK Bt nc wm Kf NR NJ P Ew Z : ℕ} (hZ : 1 ≤ Z) (hnb : nb ≤ Z)
    (hna : na ≤ Z) (hnc : nc + 1 ≤ Z) (hBt : Bt ≤ Z) (hwm : wm ≤ Z) (hY : 2 ^ wm ≤ Z)
    (hKf : Kf ≤ Z) (hnK : nK ≤ Z) (hEw : Ew ≤ Z) (hP : Nat.log2 P ≤ Z) (hR : 1 ≤ NR)
    (hJ : 1 ≤ NJ) :
    sr2lvkdpeTE na nb nK Bt nc wm Kf NR NJ P Ew ≤ sr2lvkdpdKt * Z ^ 23 *
      (2 ^ nK * (NR * NJ) + 2 ^ nK * 2 ^ nK) := by
  have hFe := sr2lvkdpd_TFe_le hZ hnb hnc hBt hwm hY hKf
  have hFs : sr2lvkdpeTFe nb nc Bt wm Kf ≤ sr2lvkdpdCF * Z ^ 21 :=
    hFe.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hZ (by norm_num)))
  have hW := sr2vpz_TWT_le (E := Ew) hZ hEw hP hR hJ
  have hA := sr2vpz_AT_le (nK := nK) (Bt := Bt) (R := NR * NJ) (K1 := sr2lvkdpdCF) (K2 := 5000)
    hZ hnK hBt (Nat.one_le_iff_ne_zero.mpr (by positivity)) hW hFs
  have hAE : sr2lvkdpeTA nb nK Bt nc wm Kf NR NJ P Ew ≤ (sr2lvkdpdCF + 5000 + 2000) * Z ^ 22 *
      (2 ^ nK * (NR * NJ) + 2 ^ nK * 2 ^ nK) := hA
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ nK * (NR * NJ) + 2 ^ nK * 2 ^ nK := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by
    have h1 : 1 ≤ 2 ^ nK := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ nK * 2 ^ nK := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  rw [← hX] at hAE ⊢
  unfold sr2lvkdpeTE sr2vpeValT
  have z1 : Z ≤ Z ^ 23 := by simpa using Nat.pow_le_pow_right hZ (show 1 ≤ 23 by norm_num)
  have m1 : na * (2 * sr2lvkdpeTA nb nK Bt nc wm Kf NR NJ P Ew + 30) ≤
      Z * (2 * ((sr2lvkdpdCF + 5000 + 2000) * Z ^ 22 * X) + 30) :=
    Nat.mul_le_mul hna (by omega)
  have e : Z * (2 * ((sr2lvkdpdCF + 5000 + 2000) * Z ^ 22 * X) + 30) =
      2 * (sr2lvkdpdCF + 7000) * Z ^ 23 * X + 30 * Z := by ring
  have hz0 : 1 ≤ Z ^ 23 := Nat.one_le_pow _ _ hZ
  have hzx : Z ≤ Z ^ 23 * X := by nlinarith
  unfold sr2lvkdpdKt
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


/-!
# Dense visible kind pe, time part 2: the instance-free time and the cell width (`ModSr2LayVisKindDenseRamPeDn4`)

Prefix `sr2lvkdpd`. `sr2lvkdpdT` (instance-free time: `numR, numJ, nP` replaced by the size bounds),
`sr2lvkdpd_Tc_le` (monotone), the cell width `wm ≤ Bt` and `2^wm ≤ 4·2^a·n^a`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- **The instance-free time** of the dense pe call. -/
noncomputable def sr2lvkdpdT (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lvkdpeTc L W N es es.length
    (srExpSizeExact N ((S.st (sr2lvkdXs N es)).R + η))
    (srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η))
    (srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η) + 1)

theorem sr2lvkdpd_Tc_le (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (N : ℕ) (es : List ℕ)
    (m : ℕ) {NR NR' NJ NJ' P P' : ℕ} (h1 : NR ≤ NR') (h2 : NJ ≤ NJ') (h3 : P ≤ P') :
    sr2lvkdpeTc L W N es m NR NJ P ≤ sr2lvkdpeTc L W N es m NR' NJ' P' := by
  unfold sr2lvkdpeTc sr2lvkdpeTE sr2lvkdpeTA
  have := sr2vpt_AT_mono (nK := (sr2lvkdGeoOf L W N es).nK) (Bt := (sr2lvkdGeoOf L W N es).Bt)
    (sr2vpt_TWT_mono (E := (sr2lvkdGeoOf L W N es).NF - (sr2lvkdGeoOf L W N es).FF +
      ((sr2lvkdGeoOf L W N es).NO - (sr2lvkdGeoOf L W N es).FO)) h1 h2 h3)
    (le_refl (sr2lvkdpeTFe L.nb (sr2lvkdGeoOf L W N es).nc (sr2lvkdGeoOf L W N es).Bt
      (sr2lvkdpeWm (sr2lvkdGeoOf L W N es)) (sr2lvkdpeKfm L)))
  have h4 := Nat.mul_le_mul_left (L.na 0) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 this) 30)
  omega


theorem sr2lvkdpd_Wm_le {nb : ℕ} (G : Sr2lvkdGeo nb) : sr2lvkdpeWm G ≤ G.Bt := by
  unfold sr2lvkdpeWm
  refine Finset.sup_le fun j hj => Finset.sup_le fun c hc => ?_
  have hj' := mem_range.1 hj
  have hc' := mem_range.1 hc
  have hF : G.wF ⟨j, hj'⟩ ≤ G.NF :=
    single_le_sum (f := fun j => G.wF j) (fun _ _ => Nat.zero_le _) (mem_univ _)
  have hO : G.wO ⟨j, hj'⟩ ≤ G.NO :=
    single_le_sum (f := fun j => G.wO j) (fun _ _ => Nat.zero_le _) (mem_univ _)
  have hB : G.Bt = G.NF + G.NO := rfl
  have eF : G.wF ⟨j, hj'⟩ = G.mF ⟨j, hj'⟩ + G.fF ⟨j, hj'⟩ := rfl
  have eO : G.wO ⟨j, hj'⟩ = G.mO ⟨j, hj'⟩ + G.fO ⟨j, hj'⟩ := rfl
  refine max_le ?_ ?_
  · unfold sr2lvkdpxCwF
    simp only [sr2lvkdpxFG, hj', dite_true]
    have := sr2vpn_part_le (a := G.mF ⟨j, hj'⟩) hc'
    have := sr2vpn_part_le (a := G.fF ⟨j, hj'⟩) hc'
    omega
  · unfold sr2lvkdpxCwO
    simp only [sr2lvkdpxFG, hj', dite_true]
    have := sr2vpn_part_le (a := G.mO ⟨j, hj'⟩) hc'
    have := sr2vpn_part_le (a := G.fO ⟨j, hj'⟩) hc'
    omega

theorem sr2lvkdpd_wm_le {nb : ℕ} (G : Sr2lvkdGeo nb) {N a : ℕ}
    (hnc : G.nc = Nat.log2 N / (Nat.log2 (Nat.log2 N) + 1))
    (hBt : G.Bt ≤ a * (Nat.log2 N + 1)) :
    sr2lvkdpeWm G ≤ a * (Nat.log2 (Nat.log2 N) + 1) + 2 := by
  have hC : 0 < G.nc + 1 := Nat.succ_pos _
  have hq : a * (Nat.log2 N + 1) / (G.nc + 1) ≤ a * (Nat.log2 (Nat.log2 N) + 1) := by
    refine Nat.div_le_of_le_mul ?_
    have h1 : Nat.log2 N + 1 ≤ (G.nc + 1) * (Nat.log2 (Nat.log2 N) + 1) := by
      rw [hnc]
      have := Nat.div_add_mod (Nat.log2 N) (Nat.log2 (Nat.log2 N) + 1)
      have := Nat.mod_lt (Nat.log2 N) (Nat.succ_pos (Nat.log2 (Nat.log2 N)))
      nlinarith
    calc a * (Nat.log2 N + 1) ≤ a * ((G.nc + 1) * (Nat.log2 (Nat.log2 N) + 1)) :=
          Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  have hdiv : ∀ x, x ≤ G.Bt → x / (G.nc + 1) ≤ a * (Nat.log2 (Nat.log2 N) + 1) := fun x hx =>
    (Nat.div_le_div_right (hx.trans hBt)).trans hq
  unfold sr2lvkdpeWm
  refine Finset.sup_le fun j hj => Finset.sup_le fun c hc => ?_
  have hj' := mem_range.1 hj
  have hF : G.wF ⟨j, hj'⟩ ≤ G.NF :=
    single_le_sum (f := fun j => G.wF j) (fun _ _ => Nat.zero_le _) (mem_univ _)
  have hO : G.wO ⟨j, hj'⟩ ≤ G.NO :=
    single_le_sum (f := fun j => G.wO j) (fun _ _ => Nat.zero_le _) (mem_univ _)
  have hB : G.Bt = G.NF + G.NO := rfl
  have eF : G.wF ⟨j, hj'⟩ = G.mF ⟨j, hj'⟩ + G.fF ⟨j, hj'⟩ := rfl
  have eO : G.wO ⟨j, hj'⟩ = G.mO ⟨j, hj'⟩ + G.fO ⟨j, hj'⟩ := rfl
  refine max_le ?_ ?_
  · unfold sr2lvkdpxCwF
    have := sr2vpz_cw_le (G.mF ⟨j, hj'⟩) (G.fF ⟨j, hj'⟩) (G.nc + 1) c hC
    have := hdiv (G.mF ⟨j, hj'⟩ + G.fF ⟨j, hj'⟩) (by omega)
    simp only [sr2lvkdpxFG, hj', dite_true]
    omega
  · unfold sr2lvkdpxCwO
    have := sr2vpz_cw_le (G.mO ⟨j, hj'⟩) (G.fO ⟨j, hj'⟩) (G.nc + 1) c hC
    have := hdiv (G.mO ⟨j, hj'⟩ + G.fO ⟨j, hj'⟩) (by omega)
    simp only [sr2lvkdpxFG, hj', dite_true]
    omega

theorem sr2lvkdpd_pow_wm_le {nb : ℕ} (G : Sr2lvkdGeo nb) {N a : ℕ}
    (hnc : G.nc = Nat.log2 N / (Nat.log2 (Nat.log2 N) + 1))
    (hBt : G.Bt ≤ a * (Nat.log2 N + 1)) :
    2 ^ sr2lvkdpeWm G ≤ 4 * 2 ^ a * (Nat.log2 N + 1) ^ a := by
  have h := sr2lvkdpd_wm_le G hnc hBt
  have h2 : 2 ^ Nat.log2 (Nat.log2 N) ≤ Nat.log2 N + 1 := by
    rcases Nat.eq_zero_or_pos (Nat.log2 N) with h0 | h0
    · rw [h0]; simp
    · exact (Nat.log2_self_le h0.ne').trans (Nat.le_succ _)
  calc 2 ^ sr2lvkdpeWm G ≤ 2 ^ (a * (Nat.log2 (Nat.log2 N) + 1) + 2) :=
        Nat.pow_le_pow_right (by norm_num) h
    _ = 4 * 2 ^ a * (2 ^ Nat.log2 (Nat.log2 N)) ^ a := by
        rw [show a * (Nat.log2 (Nat.log2 N) + 1) + 2 = a * Nat.log2 (Nat.log2 N) + a + 2 by ring,
          pow_add, pow_add, pow_mul]; ring
    _ ≤ 4 * 2 ^ a * (Nat.log2 N + 1) ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 a)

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
# Dense visible kind pe, need part 1: the `2^{M n}` bounds (`ModSr2LayVisKindDenseRamPeDn1`)

Prefix `sr2lvkdpd`. With `n = log₂ N + 1`, `M = sr2lvkdpdM L W` (a constant): every non-instance word
quantity of the dense pe is at most `2^{M n}`: `2^nK`, `2^{2 Bt}`, `2^Ew`, `Hh`, `Lp`, `Mf`, `WY`, `WB`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-- `NF − FF + (NO − FO)` of a geometry. -/
def sr2lvkdpdEw {nb : ℕ} (G : Sr2lvkdGeo nb) : ℕ := G.NF - G.FF + (G.NO - G.FO)

theorem sr2lvkdpd_Ew_le {nb : ℕ} (G : Sr2lvkdGeo nb) : sr2lvkdpdEw G ≤ G.Bt := by
  unfold sr2lvkdpdEw Sr2lvkdGeo.Bt; omega

/-- The exponent constant. -/
noncomputable def sr2lvkdpdM (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℕ :=
  sr2lvkdszK L + 2 * sr2lvkdszB L W + (sr2lvkdacfCR L + sr2lvkdacfCB L) +
    (sr2lvkdpeKfm L + 2) * sr2lvkdszB L W + (sr2lvkdpeKfm L + 4) * (2 * sr2lvkdszB L W + 2) +
    (L.nb + 4 + (sr2lvkdpeKfm L + 4) * (sr2lvkdszB L W + 2)) + 1

theorem sr2lvkdpd_HL {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es)) :
    sr2lvkdpeHh S L N es ≤ 2 ^ ((sr2lvkdacfCR L + sr2lvkdacfCB L) * (Nat.log2 N + 1)) ∧
      sr2lvkdpeLp S L N es ≤ 2 ^ ((sr2lvkdacfCR L + sr2lvkdacfCB L) * (Nat.log2 N + 1)) := by
  obtain ⟨parent, t, ht, hinv⟩ := hset _ hdom
  have hs : (0 : ℚ) < sr2LSlack := by sr2_slack
  have hk0 : 0 ≤ L.k (sr2lvkdXs N es) := le_trans hs.le hinv.k_pos
  have hst := hL.st _ hdom
  have hR : (S.st (sr2lvkdXs N es)).R ≤ (sr2lvkdacfCR L : ℚ) := by
    have := sr2lvkdacf_mix_le hL hdom (fun j => (L.blk j).s.R)
    rw [hst]; unfold sr2lvkdacfCR; simp only [Sr2LaySpec.st] at this ⊢; exact_mod_cast this
  have hB : (S.st (sr2lvkdXs N es)).B ≤ (sr2lvkdacfCB L : ℚ) := by
    have := sr2lvkdacf_mix_le hL hdom (fun j => (L.blk j).s.B)
    rw [hst]; unfold sr2lvkdacfCB; simp only [Sr2LaySpec.st] at this ⊢; exact_mod_cast this
  have hkB : (S.st (sr2lvkdXs N es)).B - L.k (sr2lvkdXs N es) ≤ (sr2lvkdacfCB L : ℚ) := by linarith
  refine ⟨sr2vpn_Pw_le N (c := sr2lvkdacfCR L + sr2lvkdacfCB L) ?_, ?_⟩
  · push_cast; linarith
  · refine (sr2vpn_Pw_le N (c := sr2lvkdacfCB L) hkB).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

set_option maxHeartbeats 4000000 in
/-- **The `2^{M n}` bounds** (`wm` is any bound of the cell width by `Bt`). -/
theorem sr2lvkdpd_Y {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) (W : Fin L.nb → Sr2VisWord) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es)) {wm : ℕ} (hwm : wm ≤ (sr2lvkdGeoOf L W N es).Bt) :
    let n := Nat.log2 N + 1
    let Y := 2 ^ (sr2lvkdpdM L W * n)
    (sr2lvkdGeoOf L W N es).nK ≤ sr2lvkdpdM L W * n ∧ (sr2lvkdGeoOf L W N es).Bt ≤ sr2lvkdpdM L W * n ∧
    sr2lvkdpdEw (sr2lvkdGeoOf L W N es) ≤ sr2lvkdpdM L W * n ∧
    (sr2lvkdGeoOf L W N es).nc ≤ sr2lvkdpdM L W * n ∧
    2 ^ (sr2lvkdGeoOf L W N es).nK ≤ Y ∧ 2 ^ (2 * (sr2lvkdGeoOf L W N es).Bt) ≤ Y ∧
    2 ^ sr2lvkdpdEw (sr2lvkdGeoOf L W N es) ≤ Y ∧ sr2lvkdpeHh S L N es ≤ Y ∧
    sr2lvkdpeLp S L N es ≤ Y ∧ sr2lvkdpeMf (sr2lvkdpeKfm L) (sr2lvkdGeoOf L W N es).Bt ≤ Y ∧
    sr2lvkdpxWY (sr2lvkdpeKfm L) wm ≤ Y ∧
    sr2lvkdpxWB L.nb (sr2lvkdGeoOf L W N es).nc (sr2lvkdGeoOf L W N es).Bt (sr2lvkdpeKfm L) ≤ Y := by
  intro n Y
  have hK := sr2lvkdsz_nK hL W hdom
  have hB := sr2lvkdsz_Bt hL W hdom
  have hc := sr2lvkdsz_nc L W N es
  obtain ⟨hH, hLp⟩ := sr2lvkdpd_HL hL hset hdom
  set G := sr2lvkdGeoOf L W N es with hG
  set M := sr2lvkdpdM L W with hM
  set c := sr2lvkdszB L W with hc'
  set cK := sr2lvkdszK L with hcK
  set Kf := sr2lvkdpeKfm L with hKf
  have eM : M = cK + 2 * c + (sr2lvkdacfCR L + sr2lvkdacfCB L) + (Kf + 2) * c +
      (Kf + 4) * (2 * c + 2) + (L.nb + 4 + (Kf + 4) * (c + 2)) + 1 := rfl
  have hn : 1 ≤ n := by omega
  have hlog : Nat.log2 N ≤ n := by omega
  have le_M : ∀ x : ℕ, x ≤ M → x * n ≤ M * n := fun x h => Nat.mul_le_mul_right _ h
  have hK' : G.nK ≤ M * n := by
    have : cK * Nat.log2 N ≤ cK * n := Nat.mul_le_mul_left _ hlog
    have := le_M cK (by omega)
    omega
  have hBt : G.Bt ≤ c * n := hB.trans (Nat.mul_le_mul_left _ hlog)
  have hBt' : G.Bt ≤ M * n := hBt.trans (le_M c (by omega))
  have hEw : sr2lvkdpdEw G ≤ M * n := (sr2lvkdpd_Ew_le G).trans hBt'
  have hnc : G.nc ≤ M * n := by
    have := le_M 1 (by omega)
    omega
  have h2Bt : 2 * G.Bt ≤ M * n := by
    have := le_M (2 * c) (by omega)
    have e : 2 * c * n = 2 * (c * n) := by ring
    omega
  have hmono : ∀ {x : ℕ}, x ≤ M * n → 2 ^ x ≤ Y := fun h => sr2vpn_pow_mono h
  refine ⟨hK', hBt', hEw, hnc, hmono hK', hmono h2Bt, hmono hEw, ?_, ?_, ?_, ?_, ?_⟩
  · refine hH.trans (hmono ?_)
    exact le_M _ (by omega)
  · refine hLp.trans (hmono ?_)
    exact le_M _ (by omega)
  · unfold sr2lvkdpeMf
    rw [← pow_add, ← pow_add]
    refine hmono ?_
    have e1 : Kf * G.Bt ≤ Kf * (c * n) := Nat.mul_le_mul_left _ hBt
    have e2 := le_M ((Kf + 2) * c) (by omega)
    have e3 : (Kf + 2) * c * n = Kf * (c * n) + 2 * (c * n) := by ring
    omega
  · unfold sr2lvkdpxWY
    refine hmono ?_
    have e1 : (Kf + 4) * (2 * wm + 2) ≤ (Kf + 4) * (2 * (c * n) + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    have e2 : (Kf + 4) * (2 * (c * n) + 2) ≤ (Kf + 4) * ((2 * c + 2) * n) :=
      Nat.mul_le_mul_left _ (by nlinarith)
    have e3 : (Kf + 4) * ((2 * c + 2) * n) = (Kf + 4) * (2 * c + 2) * n := by ring
    have e4 := le_M ((Kf + 4) * (2 * c + 2)) (by omega)
    omega
  · unfold sr2lvkdpxWB
    have e0 : L.nb + G.nc + 3 ≤ 2 ^ (L.nb + G.nc + 3) := sr2vpn_self_le_pow _
    calc (L.nb + G.nc + 3) * 2 ^ ((Kf + 4) * (G.Bt + 2)) ≤
          2 ^ (L.nb + G.nc + 3) * 2 ^ ((Kf + 4) * (G.Bt + 2)) := Nat.mul_le_mul_right _ e0
      _ = 2 ^ (L.nb + G.nc + 3 + (Kf + 4) * (G.Bt + 2)) := by rw [← pow_add]
      _ ≤ Y := by
          refine hmono ?_
          have e1 : (Kf + 4) * (G.Bt + 2) ≤ (Kf + 4) * (c * n + 2) :=
            Nat.mul_le_mul_left _ (by omega)
          have e2 : (Kf + 4) * (c * n + 2) ≤ (Kf + 4) * ((c + 2) * n) :=
            Nat.mul_le_mul_left _ (by nlinarith)
          have e3 : (Kf + 4) * ((c + 2) * n) = (Kf + 4) * (c + 2) * n := by ring
          have e4 := le_M (L.nb + 4 + (Kf + 4) * (c + 2)) (by omega)
          have e5 : (L.nb + 4 + (Kf + 4) * (c + 2)) * n =
              L.nb * n + 4 * n + (Kf + 4) * (c + 2) * n := by ring
          have e6 : L.nb ≤ L.nb * n := Nat.le_mul_of_pos_right _ hn
          omega


theorem sr2lvkdpd_Mw_arith {Hh Lp E2 R T Z : ℕ} (hZ : 1 ≤ Z) (hH : Hh ≤ Z) (hL : Lp ≤ Z)
    (hE : E2 ≤ Z) (hR : R + 1 ≤ Z) (hT : T ≤ Z) :
    Hh + E2 * (R + 1) * (Lp + 1) + T + 1 ≤ 5 * Z ^ 3 := by
  have h := sr2vpn_Mw_arith hZ hH hL hE hR hT
  have e0 : 1 ≤ Z ^ 3 := Nat.one_le_pow _ _ hZ
  omega

theorem sr2lvkdpd_V_arith {Mw B2 Mf K2 Z : ℕ} (hZ : 1 ≤ Z) (hK2 : K2 ≤ Z) (hB2 : B2 ≤ Z)
    (hMf : Mf ≤ Z) (hMw : Mw ≤ 5 * Z ^ 3) : K2 * K2 * (Mw * B2 * Mf) ≤ 5 * Z ^ 7 := by
  have e1 : K2 * K2 * (Mw * B2 * Mf) ≤ Z * Z * (5 * Z ^ 3 * Z * Z) :=
    Nat.mul_le_mul (Nat.mul_le_mul hK2 hK2) (Nat.mul_le_mul (Nat.mul_le_mul hMw hB2) hMf)
  have e4 : Z * Z * (5 * Z ^ 3 * Z * Z) = 5 * Z ^ 7 := by ring
  omega

theorem sr2lvkdpd_AW_arith {nK Bt Mw Mf K2 B2 Z : ℕ} (hZ : 1 ≤ Z) (hK : nK ≤ Z) (hB : Bt ≤ Z)
    (hK2 : K2 ≤ Z) (hB2 : B2 ≤ Z) (hMw : Mw ≤ 5 * Z ^ 3) (hMf : Mf ≤ Z) :
    K2 * K2 * (Mw * B2 * Mf) + Bt * K2 + K2 * Bt + K2 + B2 + 2 * Bt + nK + 2 ≤ 14 * Z ^ 7 := by
  have e1 := sr2lvkdpd_V_arith hZ hK2 hB2 hMf hMw
  have e2 : Bt * K2 ≤ Z * Z := Nat.mul_le_mul hB hK2
  have e3 : K2 * Bt ≤ Z * Z := Nat.mul_le_mul hK2 hB
  have e5 : Z * Z ≤ Z ^ 7 := by rw [← pow_two]; exact sr2vpn_pow_ge hZ (by norm_num)
  have e6 : Z ≤ Z ^ 7 := by simpa using sr2vpn_pow_ge hZ (show 1 ≤ 7 by norm_num)
  have e7 : 1 ≤ Z ^ 7 := Nat.one_le_pow _ _ hZ
  omega

theorem sr2lvkdpd_Xq_arith {Mw R J nP K2 nK Ew E2 Bt WY WB AW VW Z D c1 : ℕ} (hZ : 1 ≤ Z)
    (hD : 7 ≤ D) (hMw : Mw ≤ 5 * Z ^ 3) (hR : R + 1 ≤ Z) (hJ : J + 1 ≤ Z) (hP : nP ≤ Z)
    (hK2 : K2 ≤ Z) (hEw : Ew ≤ Z) (hE2 : E2 ≤ Z) (hB : Bt ≤ Z) (hWY : WY ≤ Z) (hWB : WB ≤ Z)
    (hAW : AW ≤ 14 * Z ^ 7) (hVW : VW ≤ c1 * Z ^ D) :
    Mw + R * J + J + R + K2 * (nP + 1) + 2 * nP + 2 * K2 + E2 + Ew + Bt * K2 + Bt + WY + WB +
      AW + VW + 20 ≤ (60 + c1) * Z ^ D := by
  have f1 : R * J ≤ Z * Z := Nat.mul_le_mul (by omega) (by omega)
  have f2 : K2 * (nP + 1) ≤ Z * (2 * Z) := Nat.mul_le_mul hK2 (by omega)
  have f3 : Bt * K2 ≤ Z * Z := Nat.mul_le_mul hB hK2
  have f4 : Z ^ 3 ≤ Z ^ D := sr2vpn_pow_ge hZ (by omega)
  have f5 : Z ^ 7 ≤ Z ^ D := sr2vpn_pow_ge hZ hD
  have z1 : Z ≤ Z ^ D := by simpa using sr2vpn_pow_ge hZ (show 1 ≤ D by omega)
  have z2 : Z * Z ≤ Z ^ D := by rw [← pow_two]; exact sr2vpn_pow_ge hZ (by omega)
  have e1 : Z * (2 * Z) = 2 * (Z * Z) := by ring
  have e2 : (60 + c1) * Z ^ D = 60 * Z ^ D + c1 * Z ^ D := by ring
  have e3 : 1 ≤ Z ^ D := Nat.one_le_pow _ _ hZ
  rw [e2]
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
# Dense visible kind pe, need part 3: the cell bound (`ModSr2LayVisKindDenseRamPeDn6`)

Prefix `sr2lvkdpd`. **`sr2lvkdpd_cells`**: on the domain, for `nP ≤ numJ + 1`,
`sr2lvkdpeXq … ≤ polyBound (sr2lvkdpdS L W) (sr2lvkdpdK L W) [N, numR, numI, numJ, 2^w]`.
With `U = Π (p + 1)`, `Y = 2^{M n} ≤ 2^M U^M`, `Z = 2^M U^{M+3}` every part of `Xq` is at most a
constant times `Z^D`, `D = 7 na + 9`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-- The power of `Z`. -/
def sr2lvkdpdD (L : Sr2LaySpec) : ℕ := 7 * L.na 0 + 9

/-- The constant factor. -/
def sr2lvkdpdCq (L : Sr2LaySpec) : ℕ :=
  60 + (L.na 0 + 4) * ((L.na 0 + 1) * 13 ^ L.na 0 + 15)

/-- The cell bound exponents. -/
noncomputable def sr2lvkdpdS (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℕ :=
  sr2lvkdpdCq L + sr2lvkdpdM L W * sr2lvkdpdD L

noncomputable def sr2lvkdpdK (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℕ :=
  (sr2lvkdpdM L W + 3) * sr2lvkdpdD L

set_option maxHeartbeats 8000000 in
/-- **The cell bound.** -/
theorem sr2lvkdpd_cells {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) (W : Fin L.nb → Sr2VisWord) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es)) {numR numI numJ w nP : ℕ} (hP1 : nP ≤ numJ + 1) :
    sr2lvkdpeXq S L W N es numR numJ w nP ≤
      polyBound (sr2lvkdpdS L W) (sr2lvkdpdK L W) [N, numR, numI, numJ, 2 ^ w] := by
  have hwm := sr2lvkdpd_Wm_le (sr2lvkdGeoOf L W N es)
  obtain ⟨hK, hBt, hEw, hnc, h2K, h2B, h2E, hH, hLp, hMf, hWY, hWB⟩ :=
    sr2lvkdpd_Y hL hset W hdom hwm
  obtain ⟨uN, uR, uJ, uW⟩ := sr2vpn_U_fac N numR numI numJ w
  obtain ⟨U, hUd⟩ : ∃ U, U = (N + 1) * ((numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1)))) :=
    ⟨_, rfl⟩
  rw [← hUd] at uN uR uJ uW
  have hU1 : 1 ≤ U := by omega
  obtain ⟨hYZ, hZU3, hUZ, hZ1⟩ := sr2vpn_Zfacts (M := sr2lvkdpdM L W) hU1 uN
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = 2 ^ sr2lvkdpdM L W * U ^ (sr2lvkdpdM L W + 3) := ⟨_, rfl⟩
  rw [← hZd] at hYZ hZU3 hUZ hZ1
  have hYn : sr2lvkdpdM L W * (Nat.log2 N + 1) ≤ 2 ^ (sr2lvkdpdM L W * (Nat.log2 N + 1)) :=
    sr2vpn_self_le_pow _
  have hn := hYn.trans hYZ
  have bT : numR * numJ * 2 ^ w ≤ Z := by
    refine le_trans ?_ hZU3
    calc numR * numJ * 2 ^ w ≤ U * U * U :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      _ = U ^ 3 := by ring
  have hMwv : sr2lvkdpeMwv S L W N es numR numJ w ≤ 5 * Z ^ 3 := by
    have := sr2lvkdpd_Mw_arith hZ1 (hH.trans hYZ) (hLp.trans hYZ) (h2E.trans hYZ)
      (uR.trans hUZ) bT
    exact this
  have hAW : sr2vpeAW (sr2lvkdGeoOf L W N es).nK (sr2lvkdGeoOf L W N es).Bt
      ((sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt)
      (sr2lvkdpeMwv S L W N es numR numJ w)
      (sr2lvkdpeMf (sr2lvkdpeKfm L) (sr2lvkdGeoOf L W N es).Bt) ≤ 14 * Z ^ 7 := by
    unfold sr2vpeAW Sr2lvkdGeo.nT
    exact sr2lvkdpd_AW_arith hZ1 (hK.trans hn) (hBt.trans hn) (h2K.trans hYZ) (h2B.trans hYZ)
      hMwv (hMf.trans hYZ)
  have hV : 2 ^ (sr2lvkdGeoOf L W N es).nK * 2 ^ (sr2lvkdGeoOf L W N es).nK *
      (sr2lvkdpeMwv S L W N es numR numJ w * 2 ^ (2 * (sr2lvkdGeoOf L W N es).Bt) *
        sr2lvkdpeMf (sr2lvkdpeKfm L) (sr2lvkdGeoOf L W N es).Bt) ≤ 13 * Z ^ 7 := by
    have := sr2lvkdpd_V_arith hZ1 (h2K.trans hYZ) (h2B.trans hYZ) (hMf.trans hYZ) hMwv
    omega
  have bVW := sr2vpn_VW_arith (na := L.na 0) hZ1 hV (D := sr2lvkdpdD L) (by unfold sr2lvkdpdD; omega)
  have hQ : sr2lvkdpeXq S L W N es numR numJ w nP ≤ sr2lvkdpdCq L * Z ^ sr2lvkdpdD L := by
    unfold sr2lvkdpeXq sr2lvkdpdCq
    refine sr2lvkdpd_Xq_arith (nK := (sr2lvkdGeoOf L W N es).nK) (Ew := _) (Bt := _) hZ1
      (by unfold sr2lvkdpdD; omega) hMwv (uR.trans hUZ) (uJ.trans hUZ)
      (hP1.trans (uJ.trans hUZ)) (h2K.trans hYZ) (hEw.trans hn)
      (h2E.trans hYZ) (hBt.trans hn) ?_ ?_ hAW bVW
    · exact (hWY.trans hYZ)
    · exact (hWB.trans hYZ)
  have hC : sr2lvkdpdCq L ≤ 2 ^ sr2lvkdpdCq L := sr2vpn_self_le_pow _
  have hPB : polyBound (sr2lvkdpdS L W) (sr2lvkdpdK L W) [N, numR, numI, numJ, 2 ^ w] =
      2 ^ sr2lvkdpdCq L * Z ^ sr2lvkdpdD L := by
    unfold polyBound sr2lvkdpdS sr2lvkdpdK
    rw [sr2lvkpef_U, ← hUd, hZd, mul_pow, ← pow_mul, ← pow_mul, pow_add]
    ring
  rw [hPB]
  exact hQ.trans (Nat.mul_le_mul_right _ hC)

/-- **The need of the dense pe** (`⟨0, polyBound S K ps, 1⟩`). -/
noncomputable def sr2lvkdpdNeed (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (ps : List ℕ) : Need :=
  ⟨0, polyBound (sr2lvkdpdS L W) (sr2lvkdpdK L W) ps, 1⟩

theorem sr2lvkdpd_need_poly (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) :
    PolyNeedN (sr2lvkdpdNeed L W) :=
  ⟨sr2lvkdpdS L W, sr2lvkdpdK L W, fun ps =>
    ⟨Nat.zero_le _, le_rfl, Light.one_le_polyBound _ _ ps⟩⟩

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
# Dense visible kind pe, cost part 1: the shape (`ModSr2LayVisKindDenseRamPeDn5`)

Prefix `sr2lvkdpd`. **`sr2lvkdpd_shape`**: `2^nK · Bt · 2 · (sr2lvkdpdT + 1) + 1 ≤ CC · n^EE ·
(2^nK 2^nK (SA SB) + 2^nK 2^nK 2^nK)` with `n = log₂ N + 1`, `CC, EE` independent of `N, es`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

set_option maxHeartbeats 16000000 in
/-- **The shape of the dense pe cost.** -/
theorem sr2lvkdpd_shape {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    {η : ℚ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (m : ℕ) :
    ∃ CC EE : ℕ, ∀ (N : ℕ) (es : List ℕ), es.length = m → S.dom (sr2lvkdXs N es) → 1 ≤ N →
      2 ^ (sr2lvkdGeoOf L W N es).nK * (sr2lvkdGeoOf L W N es).Bt * 2 *
          (sr2lvkdpdT S L W η N es + 1) + 1 ≤
        CC * (Nat.log2 N + 1) ^ EE *
          (2 ^ (sr2lvkdGeoOf L W N es).nK * 2 ^ (sr2lvkdGeoOf L W N es).nK *
            (srExpSizeExact N ((S.st (sr2lvkdXs N es)).R + η) *
              srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η)) +
          2 ^ (sr2lvkdGeoOf L W N es).nK * 2 ^ (sr2lvkdGeoOf L W N es).nK *
            2 ^ (sr2lvkdGeoOf L W N es).nK) := by
  obtain ⟨a, ha⟩ : ∃ a, a = sr2lvkdszB L W := ⟨_, rfl⟩
  obtain ⟨cK, hcK⟩ : ∃ a, a = sr2lvkdszK L := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = sr2lvkdecsC0 L := ⟨_, rfl⟩
  obtain ⟨Kf, hKf⟩ : ∃ c, c = sr2lvkdpeKfm L := ⟨_, rfl⟩
  obtain ⟨cz, hcz⟩ : ∃ cz, cz = 4 * 2 ^ a + L.nb + L.na 0 + Kf + a + cK + c0 + 8 :=
    ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2, K2 = 10 * (18 + m) + 11 + sr2lvkdpdKt := ⟨_, rfl⟩
  refine ⟨(2 * K2 + 1) * cz ^ 24, 24 * (a + 1), fun N es hm hdom hN1 => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, n = Nat.log2 N + 1 := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := by omega
  have hK := sr2lvkdsz_nK hL W hdom
  have hB := sr2lvkdsz_Bt hL W hdom
  have hc := sr2lvkdsz_nc L W N es
  have hlg : Nat.log2 N ≤ n := by omega
  rw [← ha] at hB
  rw [← hcK] at hK
  have hBn : (sr2lvkdGeoOf L W N es).Bt ≤ a * n := hB.trans (Nat.mul_le_mul_left _ hlg)
  have hKn : (sr2lvkdGeoOf L W N es).nK ≤ cK * n := hK.trans (Nat.mul_le_mul_left _ hlg)
  have hwm := sr2lvkdpd_pow_wm_le (sr2lvkdGeoOf L W N es) (N := N) (a := a) rfl
    (by rw [← hn]; exact hBn)
  rw [← hn] at hwm
  obtain ⟨r1, r2, r3, r4⟩ := sr2lvkdecs_rates hL hW hdom hη0 hη1
  have hA := sr2lvkdecs_size_le hN1 r1 r2
  have hBs := sr2lvkdecs_size_le hN1 r3 r4
  rw [← hc0] at hA hBs
  have hN2 : N < 2 ^ n := hn ▸ Nat.lt_log2_self
  have hP : N ^ c0 ≤ 2 ^ (n * c0) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hN2.le _
  have hP1 : 1 ≤ 2 ^ (n * c0) := Nat.one_le_two_pow
  have hsum : srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η) + 1 <
      2 ^ (n * c0 + 2) := by
    rw [pow_add]; omega
  have hlgB : Nat.log2 (srExpSizeExact N ((S.st (sr2lvkdXs N es)).B -
      (S.st (sr2lvkdXs N es)).G + η) + 1) < n * c0 + 2 := (Nat.log2_lt (by omega)).2 hsum
  have hZ : 1 ≤ cz * n ^ (a + 1) := Nat.one_le_iff_ne_zero.mpr (by rw [hcz]; positivity)
  have hnn : n * c0 ≤ c0 * n := by rw [mul_comm]
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = cz * n ^ (a + 1) := ⟨_, rfl⟩
  rw [← hZd] at hZ
  have c1 : L.nb ≤ cz := by omega
  have c1' : L.na 0 ≤ cz := by omega
  have c1'' : Kf ≤ cz := by omega
  have c2 : 1 ≤ cz := by omega
  have c3 : a ≤ cz := by omega
  have c5 : cK ≤ cz := by omega
  have c7 : c0 + 2 ≤ cz := by omega
  have c8 : 4 * 2 ^ a ≤ cz := by omega
  have hnb' : L.nb ≤ Z := hZd ▸ sr2vpz_const_le (le_refl _) c1 hn1
  have hna' : L.na 0 ≤ Z := hZd ▸ sr2vpz_const_le (le_refl _) c1' hn1
  have hKf' : sr2lvkdpeKfm L ≤ Z := hZd ▸ sr2vpz_const_le (le_of_eq hKf.symm) c1'' hn1
  have hnc' : (sr2lvkdGeoOf L W N es).nc + 1 ≤ Z := hZd ▸ sr2vpz_lin_le (c := 1) (p := a)
    (by omega) c2 hn1
  have hBt1 : (sr2lvkdGeoOf L W N es).Bt ≤ Z := hZd ▸ sr2vpz_lin_le hBn c3 hn1
  have hY : 2 ^ sr2lvkdpeWm (sr2lvkdGeoOf L W N es) ≤ Z :=
    hZd ▸ sr2vpz_n_le hn1 hwm (Nat.le_succ a) c8
  have hw : sr2lvkdpeWm (sr2lvkdGeoOf L W N es) ≤ Z := (Nat.lt_two_pow_self).le.trans hY
  have hnK' : (sr2lvkdGeoOf L W N es).nK ≤ Z := hZd ▸ sr2vpz_lin_le hKn c5 hn1
  have hEw' : sr2lvkdpdEw (sr2lvkdGeoOf L W N es) ≤ Z :=
    (sr2lvkdpd_Ew_le _).trans hBt1
  have hlog : Nat.log2 (srExpSizeExact N ((S.st (sr2lvkdXs N es)).B -
      (S.st (sr2lvkdXs N es)).G + η) + 1) ≤ Z := hZd ▸ sr2vpz_lin_le (c := c0 + 2) (p := a)
    (by rw [add_mul]; omega) c7 hn1
  have hR : 1 ≤ srExpSizeExact N ((S.st (sr2lvkdXs N es)).R + η) := Nat.one_le_two_pow
  have hJ : 1 ≤ srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η) :=
    Nat.one_le_two_pow
  have hTop := sr2lvkdpd_TE_le (na := L.na 0) (nb := L.nb) (nK := (sr2lvkdGeoOf L W N es).nK)
    (Bt := (sr2lvkdGeoOf L W N es).Bt) (nc := (sr2lvkdGeoOf L W N es).nc)
    (wm := sr2lvkdpeWm (sr2lvkdGeoOf L W N es)) (Kf := sr2lvkdpeKfm L)
    (NR := srExpSizeExact N ((S.st (sr2lvkdXs N es)).R + η))
    (NJ := srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η))
    (P := srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η) + 1)
    (Ew := sr2lvkdpdEw (sr2lvkdGeoOf L W N es)) hZ hnb' hna' hnc' hBt1 hw hY hKf' hnK' hEw' hlog
    hR hJ
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ (sr2lvkdGeoOf L W N es).nK *
      (srExpSizeExact N ((S.st (sr2lvkdXs N es)).R + η) *
        srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η)) +
      2 ^ (sr2lvkdGeoOf L W N es).nK * 2 ^ (sr2lvkdGeoOf L W N es).nK := ⟨_, rfl⟩
  have hnT : 1 ≤ 2 ^ (sr2lvkdGeoOf L W N es).nK := Nat.one_le_two_pow
  have hX1 : 1 ≤ X := by
    have : 1 ≤ 2 ^ (sr2lvkdGeoOf L W N es).nK * 2 ^ (sr2lvkdGeoOf L W N es).nK :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  rw [← hX] at hTop
  have hq : 1 ≤ Z ^ 23 * X := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hT1 : sr2lvkdpdT S L W η N es + 1 ≤ K2 * (Z ^ 23 * X) := by
    unfold sr2lvkdpdT sr2lvkdpeTc
    rw [hm]
    have hTE : sr2lvkdpeTE (L.na 0) L.nb (sr2lvkdGeoOf L W N es).nK (sr2lvkdGeoOf L W N es).Bt
        (sr2lvkdGeoOf L W N es).nc (sr2lvkdpeWm (sr2lvkdGeoOf L W N es)) (sr2lvkdpeKfm L)
        (srExpSizeExact N ((S.st (sr2lvkdXs N es)).R + η))
        (srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η))
        (srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η) + 1)
        (sr2lvkdpdEw (sr2lvkdGeoOf L W N es)) ≤ sr2lvkdpdKt * Z ^ 23 * X := hTop
    have e : K2 * (Z ^ 23 * X) = (10 * (18 + m) + 11) * (Z ^ 23 * X) + sr2lvkdpdKt * Z ^ 23 * X := by
      rw [hK2]; ring
    have h2 : 10 * (18 + m) + 11 ≤ (10 * (18 + m) + 11) * (Z ^ 23 * X) :=
      Nat.le_mul_of_pos_right _ hq
    have hEwd : sr2lvkdpdEw (sr2lvkdGeoOf L W N es) = (sr2lvkdGeoOf L W N es).NF -
        (sr2lvkdGeoOf L W N es).FF + ((sr2lvkdGeoOf L W N es).NO - (sr2lvkdGeoOf L W N es).FO) := rfl
    rw [hEwd] at hTE
    omega
  have hfin := sr2vpz_fin hnT hX1 hZ hBt1 hT1
  refine hfin.trans (le_of_eq ?_)
  rw [hX, hZd, ← hn, mul_pow, ← pow_mul]
  ring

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
# Dense visible kind pe, cost part 2 (`ModSr2LayVisKindDenseRamPeDn7`)

Prefix `sr2lvkdpd`. `sr2lvkdpd_cost`: `nd · rad · (T + 1) ≤ sr2lcPow C K N (sr2lvkdamE …)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

set_option maxHeartbeats 8000000 in
theorem sr2lvkdpd_cost {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m) {W : Fin L.nb → Sr2VisWord}
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) (η : ℚ) (hη : 0 < η)
    (hη1 : η ≤ 1) :
    ∃ (N1 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧
      ∀ (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
        (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w), N1 ≤ N → S.dom (es.map (srExchRate N)) →
        (((sr2lvkdFam S L W η N es inst π rd).nd * (sr2lvkdFam S L W η N es inst π rd).rad *
            (sr2lvkdpdT S L W η N es + 1) : ℕ) : ℝ) ≤
          sr2lcPow C K N (sr2lvkdamE S L W η N es) := by
  obtain ⟨CC, EE, hsh⟩ := sr2lvkdpd_shape hL hW hη.le hη1 m
  refine ⟨1, 4 ^ EE * CC * 2, EE, by positivity, fun N es numR numI numJ w nP inst π rd hN hdom => ?_⟩
  have hN1 : 1 ≤ N := hN
  have hdom' : S.dom (sr2lvkdXs N es) := hdom
  have hm : es.length = m := by simpa using har _ hdom
  have hS := hsh N es hm hdom' hN1
  have hnd : (sr2lvkdFam S L W η N es inst π rd).nd =
      2 ^ (sr2lvkdGeoOf L W N es).nK * (sr2lvkdGeoOf L W N es).Bt := rfl
  have hrad : (sr2lvkdFam S L W η N es inst π rd).rad = 2 := rfl
  rw [hnd, hrad]
  obtain ⟨r1, -, r3, -⟩ := sr2lvkdecs_rates hL hW hdom' hη.le hη1
  have fA := srExpSizeExact_le_rpow hN1 r1
  have fB := srExpSizeExact_le_rpow hN1 r3
  have fT := sr2lvkdecs_nT hL hW hN1 hdom'
  obtain ⟨parent, t, -, inv⟩ := hset _ hdom'
  set xs := sr2lvkdXs N es with hxs
  set st := S.st xs with hst
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hk0 : 0 ≤ L.k xs := by have := inv.k_pos; linarith
  have hKe : (16 : ℚ) ≤ sr2lvkdKeta L W := by
    have : 16 ≤ sr2lvkdKeta L W := by unfold sr2lvkdKeta; omega
    exact_mod_cast this
  obtain ⟨E, hEd⟩ : ∃ x : ℚ, x = sr2fsF st - S.d xs + (sr2lvkdKeta L W : ℚ) * η := ⟨_, rfl⟩
  have hKη : 2 * η ≤ (sr2lvkdKeta L W : ℚ) * η := by nlinarith
  have hE1 : L.k xs + L.k xs + (st.R + η) + (st.B - st.G + η) ≤ E := by
    rw [hEd]; unfold sr2fsF
    have := inv.A_gt; have := inv.dk; have := inv.w_lt; have := inv.G_nonneg; have := inv.k_pos
    have := inv.d_pos; linarith
  have hE2 : L.k xs + L.k xs + L.k xs ≤ E := by
    rw [hEd]; unfold sr2fsF
    have := inv.A_gt; have := inv.B_gt; have := inv.dk; have := inv.w_lt; have := inv.RG
    have := inv.G_lt; have := inv.k_pos; have := inv.d_pos; have := inv.X_nonneg
    have := inv.X_le; nlinarith
  have hgoal : sr2lvkdamE S L W η N es = E := by
    rw [hEd]; rfl
  rw [hgoal]
  obtain ⟨A, hAd⟩ : ∃ x, x = srExpSizeExact N (st.R + η) := ⟨_, rfl⟩
  obtain ⟨B, hBd⟩ : ∃ x, x = srExpSizeExact N (st.B - st.G + η) := ⟨_, rfl⟩
  obtain ⟨nT, hnTd⟩ : ∃ x, x = 2 ^ (sr2lvkdGeoOf L W N es).nK := ⟨_, rfl⟩
  obtain ⟨n, hnd'⟩ : ∃ x, x = Nat.log2 N + 1 := ⟨_, rfl⟩
  rw [← hAd, ← hBd, ← hnTd, ← hnd'] at hS
  rw [← hnTd]
  replace fA : (A : ℝ) ≤ (N : ℝ) ^ ((st.R + η : ℚ) : ℝ) := by rw [hAd]; exact fA
  replace fB : (B : ℝ) ≤ (N : ℝ) ^ ((st.B - st.G + η : ℚ) : ℝ) := by rw [hBd]; exact fB
  have fT' : (nT : ℝ) ≤ (N : ℝ) ^ ((L.k xs : ℚ) : ℝ) := by rw [hnTd]; exact_mod_cast fT
  obtain ⟨P, hP⟩ : ∃ x : ℝ, x = (N : ℝ) ^ ((E : ℚ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨Lr, hLr⟩ : ∃ x : ℝ, x = Real.log (N : ℝ) + 1 := ⟨_, rfl⟩
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hLr1 : 1 ≤ Lr := by have := Real.log_nonneg hN1r; rw [hLr]; linarith
  have hX1 : ((nT * nT * (A * B) : ℕ) : ℝ) ≤ P := by
    push_cast
    have := mul_le_mul (mul_le_mul fT' fT' (by positivity) (by positivity))
      (mul_le_mul fA fB (by positivity) (by positivity)) (by positivity) (by positivity)
    rw [sr2lvkdecs_rpow_mul hN1, sr2lvkdecs_rpow_mul hN1, sr2lvkdecs_rpow_mul hN1] at this
    rw [hP]; refine this.trans (sr2lvkdecs_rpow_le hN1 ?_)
    linarith
  have hX2 : ((nT * nT * nT : ℕ) : ℝ) ≤ P := by
    push_cast
    have := mul_le_mul (mul_le_mul fT' fT' (by positivity) (by positivity)) fT'
      (by positivity) (by positivity)
    rw [sr2lvkdecs_rpow_mul hN1, sr2lvkdecs_rpow_mul hN1] at this
    rw [hP]; refine this.trans (sr2lvkdecs_rpow_le hN1 ?_)
    linarith
  have hnr : (n : ℝ) ≤ 4 * Lr := by
    have h2 := sr2lvkdecs_log2 hN1
    rw [hnd', hLr]; push_cast; exact h2
  have hnE : (n : ℝ) ^ EE ≤ 4 ^ EE * Lr ^ EE := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hnr _
  have hSr : ((nT * (sr2lvkdGeoOf L W N es).Bt * 2 * (sr2lvkdpdT S L W η N es + 1) + 1 : ℕ) : ℝ) ≤
      CC * (n : ℝ) ^ EE * (((nT * nT * (A * B) : ℕ) : ℝ) + ((nT * nT * nT : ℕ) : ℝ)) := by
    have : ((nT * (sr2lvkdGeoOf L W N es).Bt * 2 * (sr2lvkdpdT S L W η N es + 1) + 1 : ℕ) : ℝ) ≤
        ((CC * n ^ EE * (nT * nT * (A * B) + nT * nT * nT) : ℕ) : ℝ) := Nat.cast_le.2 hS
    refine this.trans (le_of_eq ?_)
    push_cast; ring
  have hCC : (0 : ℝ) ≤ CC := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ EE := by positivity
  have hle : ((nT * (sr2lvkdGeoOf L W N es).Bt * 2 * (sr2lvkdpdT S L W η N es + 1) : ℕ) : ℝ) ≤
      ((nT * (sr2lvkdGeoOf L W N es).Bt * 2 * (sr2lvkdpdT S L W η N es + 1) + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_succ _
  refine hle.trans (hSr.trans ?_)
  unfold sr2lcPow
  rw [← hP, ← hLr]
  have h1 : CC * (n : ℝ) ^ EE * (((nT * nT * (A * B) : ℕ) : ℝ) + ((nT * nT * nT : ℕ) : ℝ)) ≤
      CC * (4 ^ EE * Lr ^ EE) * (P + P) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left hnE hCC) (by linarith) (by positivity)
      (by positivity)
  refine h1.trans (le_of_eq ?_)
  push_cast; ring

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
# Dense visible kind RAM, pe package (`ModSr2LayVisKindDenseRamPeDone`)

Prefix `sr2lvkdpd`. `sr2lvkdam_pe_done : type_of% @sr2lvkdam_pe`.

## DESIGN NOTE (dense pe, 2026-12-23)

Fields: `body η nl` (placed at `nl+5`),
`T`, `need`/`hneed : PolyNeedN`, `c0`, `N0`, `cost` (`nd·rad·(T+1) ≤ sr2lcPow C K N (sr2lvkdamE …)`
for `0 < η ≤ 1`), `meets` (the `Sr2lvkdamPeC` contract under `Sr2lvkdamAt Q nl i [body]`,
`c0 ≤ c`).

The projected analogue is ProjRamPeDone with NdA/NdB/NdC/Tz…/Sh/Cost.

**The parts** (each ≲ 300 lines; Meets statements in parentheses):
* Cl (fixed: positivity facts for omega, `2^x` atoms) — `sr2lvkdpe_call`.
* Dn1: `sr2lvkdpd_Y` (every non-instance word quantity ≤ `2^{M n}`), `sr2lvkdpd_HL` (`Hh, Lp`,
  from `hL.st`, no `hF`), `sr2lvkdpd_{Mw,V,AW,Xq}_arith`.
* Dn6: `sr2lvkdpd_cells : Xq ≤ polyBound S K [N,numR,numI,numJ,2^w]`, `sr2lvkdpdNeed`
  (`⟨0, polyBound, 1⟩`), `sr2lvkdpd_need_poly`.
* Dn3: `sr2lvkdpd_TE_le : TE ≤ Kt Z^23 (2^nK NR NJ + 2^nK 2^nK)`.
* Dn4: `sr2lvkdpdT` (instance-free: `numR ↦ SA`, `numJ ↦ SB`, `nP ↦ SB+1`), `sr2lvkdpd_Tc_le`
  (monotone), `wm ≤ Bt`, `2^wm ≤ 4·2^a·n^a`.
* Dn5: `sr2lvkdpd_shape : nT·Bt·2·(T+1)+1 ≤ CC n^EE (nT² SA SB + nT³)`.
* Dn7: `sr2lvkdpd_cost : Sr2lvkdamPe.cost` (exponents from `Sr2StateInv`, as ProjRamPeCost).
* this file: `sr2lvkdpd_meets` (from `sr2lvkdpe_call`, need, `Tc_le`) and `sr2lvkdam_pe_done`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 8000000 in
/-- **The pe contract** from the call. -/
theorem sr2lvkdpd_meets {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {m : ℕ} (har : Sr2Arity S m) {η : ℚ} (hη : 0 < η)
    (hset : Sr2StepSetup S L) (Q : Program) (nl i : ℕ)
    (hAt : Sr2lvkdamAt Q nl i [sr2lvkdpeBody L m nl (nl + 1) (nl + 2)]) (c d : ℕ)
    (hc : sr2lvkdpeDz L m ≤ c) :
    Sr2lvkdamPeC S L W η Q i c d (fun ps => sr2lvkdpdNeed L W ps) (sr2lvkdpdT S L W η) 0 := by
  intro lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR BASE pre _ hpre hlen hlt
    hdig hFR hseg hneed
  obtain ⟨hlog, hdv, hpw, hcode⟩ := hAt
  have hQ : Q[i]? = some (sr2lvkdpeBody L m nl (nl + 1) (nl + 2)) := by
    have := hcode 0 (by simp); simpa using this
  have hm : es.length = m := by simpa using har _ hpre.dom
  have hdom : S.dom (sr2lvkdXs N es) := hpre.dom
  obtain ⟨hR, -, hJ, -, -⟩ := hpre.size
  obtain ⟨-, -, -, -, hP1, -, -, -⟩ := hpre.pool
  have hBnd : c ≤ sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) := by
    unfold sr2lkrwBnd
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by unfold sr2lkrwSum; omega))
  have hnd : (sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).nd =
      (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt := rfl
  have hrad : (sr2lvkdFam S L W η N es inst π (Sr2lcRd.ofCsr csr)).rad = 2 := rfl
  rw [hnd] at hlen hFR
  rw [hrad] at hlt
  have hcl := sr2lvkdpd_cells hL hset W hdom (numR := numR) (numI := numI) (w := w) hP1
  have hcall := sr2lvkdpe_call hL W hη hQ hlog hdv hpw (bnd := sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w))
    (by omega) lim dp N es hm numR numI numJ w nP inst μ csr π POOL SLOTS FR BASE pre hpre hlen hlt hdig
    hFR hseg
    (by have := hneed.cells; have h2 := hcl
        simp only [sr2lvkdpdNeed] at this; unfold sr2lkrwPs at this h2 ⊢; omega)
    hneed.space (by have := hneed.depth; simp [sr2lvkdpdNeed] at this; omega)
  refine hcall.mono ?_ (fun r μ' h => h)
  unfold sr2lvkdpdT
  rw [hm]
  exact sr2lvkdpd_Tc_le L W N es m hR hJ (Nat.le_trans hP1 (Nat.succ_le_succ hJ))

/-- **The dense pe package.** -/
theorem sr2lvkdam_pe_done : stub_pi% @sr2lvkdam_pe.stmt := by
  intro S L hL hset m har hlam hbd W hW hcap hdense
  exact ⟨{ body := fun _ nl => sr2lvkdpeBody L m nl (nl + 1) (nl + 2)
           T := sr2lvkdpdT S L W, need := fun _ => sr2lvkdpdNeed L W
           hneed := fun _ _ => sr2lvkdpd_need_poly L W
           c0 := fun _ => sr2lvkdpeDz L m, N0 := fun _ => 0
           cost := fun η hη hη1 => sr2lvkdpd_cost hL hset har hW η hη hη1
           meets := fun η Q nl i hη hη1 hAt c d hc =>
             sr2lvkdpd_meets hL W har hη hset Q nl i hAt c d hc }⟩

end APSPResearch.Modular.SharedRows

end
end

section

set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Light ThreeSumApsp
set_option maxHeartbeats 16000000 in
theorem sr2lb_core_ends {menu : List (List IncFactor × ℕ)} {lim : Limits} {P_IP R : Program}
    {d iLoop iStep iG iF iD iC iS iPack iIP iExtract iH iDM iKQ iCp iRB iKD iCS : ℕ}
    {T_IP : List ℕ → ℕ} {need_IP : List ℕ → Need}
    (hIP : SolvesN incProdTask P_IP iIP T_IP need_IP) {packBody : ℕ → Stmt}
    {helpers : List Stmt} (hCS : Sr2lbCS packBody helpers)
    (hLoop : (P_IP ++ R)[iLoop]? = some (sr2lbLoopBody iStep))
    (hStep : (P_IP ++ R)[iStep]? = some (sr2lbBinBody iG iF iD iC iS))
    (hG : (P_IP ++ R)[iG]? = some sr2lbGather) (hFl : (P_IP ++ R)[iF]? = some sr2lbFill)
    (hDc : (P_IP ++ R)[iD]? = some sr2lbDecode)
    (hC : (P_IP ++ R)[iC]? = some (srCyclicMenuCallBody iPack iIP iExtract))
    (hSc : (P_IP ++ R)[iS]? = some sr2lbScatter)
    (hPack : (P_IP ++ R)[iPack]? = some (packBody iH))
    (hHelp : ∀ q (hq : q < helpers.length), (P_IP ++ R)[iH + q]? = some (helpers[q]'hq))
    (hExtract : (P_IP ++ R)[iExtract]? = some srExtractCyclicZBody)
    (hDM : (P_IP ++ R)[iDM]? = some srDivModTabBody) (hKQ : (P_IP ++ R)[iKQ]? = some sr2lbKeyQ)
    (hCp : (P_IP ++ R)[iCp]? = some sr2lbCopy) (hRB : (P_IP ++ R)[iRB]? = some sr2lbReadBlk)
    (hKD : (P_IP ++ R)[iKD]? = some sr2lbKeyD)
    (hCSo : (P_IP ++ R)[iCS]? = some countSortBody)
    (hdp : d + 4 < lim.depth)
    {numR numI numJ w nP nPv : ℕ} (hPv : nP ≤ nPv) {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nPv) (ξ : ℕ → ZMod (2 ^ w)) (c : Sr2lbCtx) (e : Sr2lbEx)
    (BASE : ℕ)
    (hF : Sr2lcFrameOK menu inst (fun j => Fin.castLE hPv (π j)) F)
    (hc : Sr2lbCtxOK csr nP (sr2lbRestrF hPv F) c)
    (hlay : Sr2lbLay c lim.space BASE) (hroom : Sr2Room csr lim BASE)
    (hbk : ∀ a, (sr2stIn csr a ∨ (c.POOL ≤ a ∧ a < c.POOL + numJ)) →
      a < c.BK ∨ c.BK + 3 * (csr.eOff numR * nP) ≤ a)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw4 : (4 : ℤ) ≤ lim.word)
    (hQ4 : ((4 * 2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hwJ : ((numJ * numJ + numR * numJ * numJ : ℕ) : ℤ) ≤ lim.word)
    (hCUw : ((F.dims.CU ^ F.t : ℕ) : ℤ) ≤ lim.word)
    (hABUw : ((F.dims.ABU ^ F.t : ℕ) : ℤ) ≤ lim.word)
    (hOw : (F.nOut : ℤ) ≤ lim.word)
    (hneed : (need_IP (sr2lbPars (sr2lbRestrF hPv F) w (max 1 (numR * numJ)))).Ok lim c.IPF
      (d + 4))
    (hpool : ∀ j : Fin numJ, μ (c.POOL + j.val) = ((π j).val : ℤ))
    (hACU : 0 < F.dims.ACU ^ F.t)
    (eEO : e.EO = csr.E_OFF) (eRP : e.nRP = numR * nP) (eRJ : e.nRJ = numR * numJ)
    (eEP : e.nEP = c.nE * nP) (eID1 : e.nID1 = e.nID + 1) (eOut1 : e.nOut1 = c.nOut + 1)
    (eOne : e.one = 1) (eP1 : 0 < nP → e.nP1 = nP) (hP1 : 0 < e.nP1)
    (eJ1 : 0 < numJ → e.nJ1 = numJ) (hJ1 : 0 < e.nJ1) (eBin : e.nBin = F.nBin)
    (ePvB : e.nPvB = nPv) (hnR : numR ≤ e.nID) (hEPid : e.nEP ≤ e.nID) (hRJid : e.nRJ ≤ e.nID)
    (wID1 : (e.nID1 : ℤ) ≤ lim.word) (wP1 : (e.nP1 : ℤ) ≤ lim.word)
    (wJ1 : (e.nJ1 : ℤ) ≤ lim.word) (wACU : (c.pACU : ℤ) ≤ lim.word)
    (X1 : c.QREAD ≤ e.JNK) (X2 : e.JNK + e.nID ≤ e.ID) (X3 : e.ID + e.nID ≤ e.XQ)
    (X4 : e.XQ + e.nRP ≤ e.XR) (X5 : e.XR + e.nRP ≤ e.BQ) (X6 : e.BQ + e.nBin ≤ e.BR)
    (X7 : e.BR + e.nBin ≤ e.BN) (X8 : e.BN + e.nRP ≤ e.OB) (X9 : e.OB + e.nRP ≤ e.CLt)
    (X10 : e.CLt + e.nRP ≤ e.KQ) (X11 : e.KQ + e.nEP ≤ e.KD) (X12 : e.KD + e.nRJ ≤ lim.space)
    (hFT : ∀ μ'' : ℕ → ℤ, (∀ a < BASE, μ'' a = μ a) →
      Sr2lbFTabs μ'' F e.FB e.FRW e.FMD e.FPH e.PCL)
    (hcells : ∀ (v : Fin numR) (a : Fin nPv), e.FB + v.val * nPv + a.val < BASE ∧
      e.FRW + v.val * nPv + a.val < BASE ∧ e.PCL + v.val * nPv + a.val < BASE)
    (hcM : e.FMD + e.nRJ ≤ BASE) (hcP : e.FPH + c.lenPhi ≤ BASE)
    (hPH : ∀ k < F.nCls, μ (e.PH + k) = ((ξ k).val : ℤ)) (hPHb : e.PH + F.nCls ≤ BASE)
    (r : ℤ) :
    Ends lim (P_IP ++ R) d (sr2lbCoreBody iDM iKQ iG iCp iRB iKD iCS iLoop)
      ⟨Function.update (frame (sr2lbCoreArgs c e)) 99 r, μ⟩
      (sr2lbCoreTime hPv csr π F c e (T_IP (sr2lbPars (sr2lbRestrF hPv F) w (max 1 (numR * numJ)))))
      fun σ => (∀ x < csr.eOff numR * nP,
          σ.mem (c.BK + 3 * x) = ((x / nP : ℕ) : ℤ) ∧
          σ.mem (c.BK + 3 * x + 1) =
            (sr2lbVal (le_refl nP) inst csr π (sr2lbRestrF hPv F) ξ (sr2lbRowOf csr) x).1 ∧
          σ.mem (c.BK + 3 * x + 2) =
            (sr2lbVal (le_refl nP) inst csr π (sr2lbRestrF hPv F) ξ (sr2lbRowOf csr) x).2) ∧
        ∀ a < BASE, (a < c.BK ∨ c.BK + 3 * (csr.eOff numR * nP) ≤ a) → σ.mem a = μ a := by
  have q1 : c.numR * c.nPv = e.nRP := by rw [hc.hnumR, hc.hnPv, eRP]
  have q2 : c.numR * c.numJ = e.nRJ := by rw [hc.hnumR, hc.hnumJ, eRJ]
  have q3 : c.nE * c.nP = e.nEP := by rw [hc.hnP, eEP]
  obtain ⟨B1, B2⟩ := hlay.base
  obtain ⟨G1, G2, G3, G4, G5, G6, G7, G8⟩ := hlay.g1
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hlay.g2
  rw [q1] at G2 G3 H5
  rw [q2] at H1 H2 H3 H6
  rw [q3] at G5 G6 G7
  rw [q3] at B1
  rw [hc.hnumJ] at B2
  have hinB := hroom.below
  have eOut : c.nOut = F.nOut := hc.hnOut
  unfold sr2lbCoreBody sr2lbCoreTime
  -- the point tables
  refine Ends.seq _ _ ((sr2lb_prepP_ends (d := d) hDM hKQ hG hCp (by omega) hsw hPv F ξ c e BASE μ eRP
    eRJ eID1 eP1 hP1 eOne eBin ePvB (by rw [hc.hpACU]; rfl) hACU hnR wID1 wP1 wACU
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) X2 X3 X4 X5 X6 X7 X8 X9
    (by omega) hFT hcells hcM hcP hPH hPHb r).mono le_rfl fun σ1 h1 => ?_) le_rfl
  obtain ⟨⟨r1, hl1⟩, P1, P2, P3, P4, P5, P6, P7, P8⟩ := h1
  rcases σ1 with ⟨l1, μ1⟩
  dsimp only at hl1 P1 P2 P3 P4 P5 P6 P7 P8
  subst hl1
  have hb1 : ∀ a < BASE, μ1 a = μ a := fun a ha => P8 a (Or.inl (by omega))
  -- the query and donor tables
  refine Ends.seq _ _ ((sr2lb_prepQ_ends (d := d) hRB hDM hKQ hKD hCSo (by omega) hsw (by omega) csr hPv
    F π hF.nBin c e μ1 hc.hnumR hc.hnumJ hc.hnP hc.hnE eOut eEP eRJ eRP eOut1 eOne eP1 hP1
    eJ1 hJ1 wP1 wJ1 hEPid hRJid
    (fun v hv => by
      rw [eEO, hb1 _ (hinB _ (Or.inr (Or.inl ⟨by omega, by omega⟩)))]
      exact csr.heOff_mem v hv)
    (fun y hy => by
      rw [eRJ] at hy
      rw [hc.hLO, hb1 _ (hinB _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,
        by omega⟩))))))]
      exact csr.hlOff_mem y hy)
    (fun j => by rw [hb1 _ (by have := j.isLt; omega)]; exact hpool j)
    P2 P1
    (by have := hinB (csr.E_OFF + numR) (Or.inr (Or.inl ⟨by omega, by omega⟩)); rw [eEO]; omega)
    (by have := hinB (csr.L_OFF + numR * numJ)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
        rw [hc.hLO, eRJ]; omega)
    (by omega) G4 G5 G6 G7 G8 H1 H2 H3 (by omega) (by omega) (by omega) X11 X12 r1).mono le_rfl
    fun σ2 h2 => ?_) le_rfl
  obtain ⟨⟨r2, hl2⟩, Q1, Q2, Q3, Q4, Q5, Q6, Q7, -, Q9⟩ := h2
  rcases σ2 with ⟨l2, μ2⟩
  dsimp only at hl2 Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q9
  subst hl2
  have hb2 : ∀ a < BASE, μ2 a = μ a := fun a ha => by
    rw [Q9 a (Or.inl (by omega)), hb1 a ha]
  have hmid2 : ∀ a, c.CNTD + (c.nOut + 2) ≤ a → a < e.KQ → μ2 a = μ1 a := fun a h1 h2 =>
    Q9 a (Or.inr (Or.inl ⟨h1, h2⟩))
  have hcellP : ∀ (v : Fin numR) (a : Fin nP), v.val * nP + a.val < e.nRP ∧
      (v.val * nP + a.val) / nP = v.val ∧ (v.val * nP + a.val) % nP = a.val :=
    fun v a => ⟨by rw [eRP]; exact sr2ma_cell_lt v.isLt a.isLt, (sr2lbq_dm a.isLt).1,
      (sr2lbq_dm a.isLt).2⟩
  have hva : ∀ (v : Fin numR) (a : Fin nP), v.val < numR ∧ a.val < nPv :=
    fun v a => ⟨v.isLt, lt_of_lt_of_le a.isLt hPv⟩
  have FT0 := hFT μ (fun _ _ => rfl)
  -- the memory of the loop
  have hm : Sr2lbMem csr nP (fun j => Fin.castLE (le_refl nP) (π j)) (sr2lbRestrF hPv F) ξ c
      (sr2lbKq csr F nP) (sr2lbKd csr F π) (sr2lbRowOf csr) μ2 := by
    refine ⟨fun a ha => hb2 a (hinB a ha), fun j => ?_, fun v a => ?_, fun v a => ?_,
      fun v a => ?_, fun v j => ?_, fun i hi => ?_, Q1, Q2, Q3, Q4, Q5, Q6, Q7⟩
    · rw [hb2 _ (by have := j.isLt; omega)]; exact hpool j
    · obtain ⟨x1, x2, x3⟩ := hcellP v a
      rw [add_assoc, Q9 _ (Or.inl (by omega)), P3 _ x1, x2, x3]
      simp only [sr2lbBinN, dif_pos (hva v a)]
      rfl
    · obtain ⟨x1, x2, x3⟩ := hcellP v a
      rw [add_assoc, Q9 _ (Or.inl (by omega)), P4 _ x1, x2, x3]
      simp only [sr2lbClsN, dif_pos (hva v a)]
      rfl
    · obtain ⟨x1, x2, x3⟩ := hcellP v a
      rw [add_assoc, hmid2 _ (by omega) (by omega), P5 _ x1, x2, x3]
      simp only [sr2lbRowN, dif_pos (hva v a)]
      rfl
    · have hy : v.val * numJ + j.val < e.nRJ := by rw [eRJ]; exact sr2ma_cell_lt v.isLt j.isLt
      rw [add_assoc, hmid2 _ (by omega) (by omega), P6 _ hy, ← add_assoc]
      exact FT0.2.2.2.1 v j
    · have hl : i < c.lenPhi := by rw [← hc.hphiLen]; exact hi
      rw [hmid2 _ (by omega) (by omega), P7 _ hl]
      exact FT0.2.2.2.2 i hi
  -- the loop
  refine sr2lbx_call (sr2lb_loop_meets hIP hCS hLoop hStep hG hFl hDc hC hSc hPack hHelp
    hExtract (dp := d + 1) (by omega) (le_refl nP) csr π (sr2lbRestrF hPv F) ξ c
    (sr2lbKq csr F nP) (sr2lbKd csr F π) (sr2lbRowOf csr) BASE (sr2lbRestrF_ok hPv F hF) hc
    (sr2lb_keys hPv csr hroom.lrange π F) hlay hroom hbk hsw hw4 hQ4 hwJ hCUw hABUw hOw hneed μ2
    hm) (sr2lbCore_loopArgs c e) (fun k hk => by rw [List.mem_range] at hk; omega)
    (fun r3 μ3 h3 => ⟨h3.1, fun a ha hbk' => by
      show μ3 a = μ a; rw [h3.2 a (by omega) hbk', hb2 a ha]⟩)
    (by omega) (by simp only [List.length_range]; omega)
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
open Light ThreeSumApsp
set_option maxHeartbeats 40000000 in
theorem sr2lbm_run {menu : List (List IncFactor × ℕ)} {lim : Limits} {P_IP R : Program}
    {dp iMain iCore iLoop iStep iG iF iD iC iS iPack iIP iExtract iH iDM iKQ iCp iRB iKD iCS : ℕ}
    {T_IP : List ℕ → ℕ} {need_IP : List ℕ → Need}
    (hIP : SolvesN incProdTask P_IP iIP T_IP need_IP) {packBody : ℕ → Stmt}
    {helpers : List Stmt} (hCS : Sr2lbCS packBody helpers)
    (hLoop : (P_IP ++ R)[iLoop]? = some (sr2lbLoopBody iStep))
    (hStep : (P_IP ++ R)[iStep]? = some (sr2lbBinBody iG iF iD iC iS))
    (hG : (P_IP ++ R)[iG]? = some sr2lbGather) (hFl : (P_IP ++ R)[iF]? = some sr2lbFill)
    (hDc : (P_IP ++ R)[iD]? = some sr2lbDecode)
    (hC : (P_IP ++ R)[iC]? = some (srCyclicMenuCallBody iPack iIP iExtract))
    (hSc : (P_IP ++ R)[iS]? = some sr2lbScatter)
    (hPack : (P_IP ++ R)[iPack]? = some (packBody iH))
    (hHelp : ∀ q (hq : q < helpers.length), (P_IP ++ R)[iH + q]? = some (helpers[q]'hq))
    (hExtract : (P_IP ++ R)[iExtract]? = some srExtractCyclicZBody)
    (hDM : (P_IP ++ R)[iDM]? = some srDivModTabBody) (hKQ : (P_IP ++ R)[iKQ]? = some sr2lbKeyQ)
    (hCp : (P_IP ++ R)[iCp]? = some sr2lbCopy) (hRB : (P_IP ++ R)[iRB]? = some sr2lbReadBlk)
    (hKD : (P_IP ++ R)[iKD]? = some sr2lbKeyD)
    (hCSo : (P_IP ++ R)[iCS]? = some countSortBody)
    (hCore : (P_IP ++ R)[iCore]? = some (sr2lbCoreBody iDM iKQ iG iCp iRB iKD iCS iLoop))
    (hMain : (P_IP ++ R)[iMain]? = some (sr2lbmBody menu iCore))
    {N numR numI numJ w nP nPv : ℕ} (hPv : nP ≤ nPv) {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) (π : Fin numJ → Fin nP)
    {POOL SLOTS BUCKETS OUT FEND PH BASE : ℕ} (F : Sr2lcFrame numR numJ nPv)
    (ξ : ℕ → ZMod (2 ^ w)) (K0 : ℕ)
    (hbase : Sr2lcmBase csr lim π POOL BASE)
    (hbk : ∀ a, (sr2stIn csr a ∨ (POOL ≤ a ∧ a < POOL + numJ)) →
      a < BUCKETS ∨ BUCKETS + 3 * (csr.eOff numR * nP) ≤ a)
    (hBK : BUCKETS + 3 * (csr.eOff numR * nP) ≤ OUT)
    (hF : Sr2lcFrameOK menu inst (fun j => Fin.castLE hPv (π j)) F)
    (hL : Sr2lcFrameLoc μ OUT FEND menu F) (hFE : FEND ≤ PH)
    (hPH : Sr2lcPhasesAt μ PH F.nCls ξ) (hPHB : PH + F.nCls ≤ BASE)
    (ht : F.t ≤ sr2lbnT K0 N) (hnP : nP ≤ numJ + 1) (hPvN : nPv ≤ N ^ K0)
    (hON : F.nOut ≤ N ^ K0)
    (hW : ∀ x : ℕ, x ≤ menu.length + 100 * sr2lbnSz F.ent K0 N numR numI numJ (2 ^ w) →
      (x : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hsp : BASE + 100 * sr2lbnSz F.ent K0 N numR numI numJ (2 ^ w) +
      (need_IP (sr2lbPars (sr2lbRestrF hPv F) w (max 1 (numR * numJ)))).cells ≤ lim.space)
    (hIw : ((need_IP (sr2lbPars (sr2lbRestrF hPv F) w (max 1 (numR * numJ)))).word : ℤ) ≤
      lim.word)
    (hId : dp + 6 + (need_IP (sr2lbPars (sr2lbRestrF hPv F) w (max 1 (numR * numJ)))).depth ≤
      lim.depth) :
    Meets lim (P_IP ++ R) iMain dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(BUCKETS : ℤ), (OUT : ℤ), (PH : ℤ), (BASE : ℤ), (nPv : ℤ)])
      μ (if F.nOut = 0 ∨ nP = 0 then 20 else
        sr2lbmTime menu.length F.dims F.t numR numJ w (csr.eOff numR) nP F.nOut
          (T_IP (sr2lbPars (sr2lbRestrF hPv F) w (max 1 (numR * numJ)))))
      (fun _ μ' => Sr2lbmPost lim hPv inst μ csr π F ξ BUCKETS BASE μ') := by
  obtain ⟨ie, BIN, ROW, MID, PHI, PCL, hie, h0, h1, h2, h3, h4, h5, h6, h7, h8, -, h10, h11, hOE,
    hFT, hcF, hmF, hpF⟩ := sr2lbFL_get hL
  obtain ⟨hieL, hmen⟩ := List.getElem?_eq_some_iff.mp hie
  set V : Sr2lbmV := ⟨N, numR, numI, numJ, 2 ^ w, csr.T_TAB, csr.E_OFF, csr.E_I, csr.E_D,
    csr.L_OFF, csr.L_VAL, nP, POOL, SLOTS, BUCKETS, OUT, PH, BASE, nPv, ie, F.t, F.nBin, F.nRow,
    F.nMid, BIN, ROW, MID, PHI, PCL, F.nOut, csr.eOff numR, csr.lOff (numR * numJ), F.dims⟩ with hV
  set tIP := T_IP (sr2lbPars (sr2lbRestrF hPv F) w (max 1 (numR * numJ))) with htIP
  set S := sr2lbnSz F.ent K0 N numR numI numJ (2 ^ w) with hS
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hF.pos
  have hE : csr.eOff numR ≤ numR * (numI * 2 ^ w) := sr2lchB_eOff_le csr numR le_rfl
  have Z := sr2lbm_sizes F.ent K0 N numR numI numJ (2 ^ w) nP nPv F.nOut (csr.eOff numR) F.nBin
    F.nMid F.nRow F.t ⟨q1, q2, q3, q4, q5, q6⟩ ht hnP hPv hPvN hON hE hF.nBin hF.nMid hF.nRow
  rw [← hS] at Z
  have sRPv : V.RPv ≤ S := Z.zRPv
  have sE : V.nE ≤ S := Z.znE
  have sEP : V.nEP ≤ S := Z.znEP
  have sO : V.nOut + 2 ≤ S := Z.znOut
  have sRJ : V.nRJ ≤ S := Z.zRJ
  have sRP : V.nRP ≤ S := Z.zRP
  have sR : numR ≤ S := Z.zR
  have sIJ : V.nIJ ≤ S := Z.zIJ
  have sJJ : numJ * numJ + numR * numJ * numJ ≤ S := Z.zJJ
  have sJR : numJ + numR * numJ ≤ S := Z.zJR
  have sJ1 : numJ + 1 ≤ S := Z.zJ1
  have s10 : 10 ≤ S := Z.zten
  have sQ : V.Q ≤ S := Z.zQ
  have sφ : V.lenPhi ≤ S := Z.zphi
  have sd : V.D.BC + V.D.AB + V.D.AC + V.D.ACU + V.D.ABU + V.D.CU ≤ S := Z.zdims
  have sp : V.pBC + V.pAB + V.pAC + V.pACU + V.pABU + V.pCU ≤ S := Z.zpows
  have sp' : V.D.BC ^ V.t + V.D.AB ^ V.t + V.D.AC ^ V.t + V.D.ACU ^ V.t + V.D.ABU ^ V.t +
    V.D.CU ^ V.t ≤ S := Z.zpows
  have sMid : V.nMid ≤ S := Z.zmid
  have sRow : V.nRow ≤ S := Z.zrow
  have sX : V.sX ≤ S := Z.zsX
  have sY : V.sY ≤ S := Z.zsY
  have sZ : V.sZ ≤ S := Z.zsZ
  have sBin : V.nBin ≤ S := Z.zbin
  have st : V.t ≤ S := Z.zt
  have hW' : ∀ x : ℕ, x ≤ 100 * S → (x : ℤ) ≤ lim.word := fun x hx => hW x (by omega)
  -- sizes as sums
  have eID : V.nID = numR + V.nEP + V.nRJ := rfl
  have eDN : V.DN = 2 * V.nRJ + 1 := rfl
  have hRP : V.nRP ≤ V.RPv := Nat.mul_le_mul_left _ hPv
  -- the layout
  have eIPF : V.IPF = BASE + 3 * V.RPv + V.nE + 5 * V.nEP + (V.nOut + 1) + (V.nOut + 2) +
      4 * V.nRJ + 2 * V.lenPhi + V.DN + 3 * V.nMid + 2 * V.nRow + V.sX + V.sY + V.sZ := by
    simp only [Sr2lbmV.IPF, Sr2lbmV.ZO, Sr2lbmV.YO, Sr2lbmV.XO, Sr2lbmV.PHO, Sr2lbmV.MR,
      Sr2lbmV.MQ, Sr2lbmV.RR, Sr2lbmV.RQ, Sr2lbmV.DEC, Sr2lbmV.DON, Sr2lbmV.QPOOL, Sr2lbmV.QREAD,
      Sr2lbmV.cPHI, Sr2lbmV.cMID, Sr2lbmV.cROW, Sr2lbmV.CNTD, Sr2lbmV.SD, Sr2lbmV.DJ, Sr2lbmV.DV,
      Sr2lbmV.CNTQ, Sr2lbmV.SQ, Sr2lbmV.QPA, Sr2lbmV.QRA, Sr2lbmV.RB, Sr2lbmV.PP, Sr2lbmV.PB]
    have : V.BASE = BASE := rfl
    omega
  have eQR : V.QREAD = BASE + 3 * V.RPv + V.nE + 3 * V.nEP + (V.nOut + 1) + (V.nOut + 2) +
      4 * V.nRJ + V.lenPhi := by
    simp only [Sr2lbmV.QREAD, Sr2lbmV.cPHI, Sr2lbmV.cMID, Sr2lbmV.cROW, Sr2lbmV.CNTD, Sr2lbmV.SD,
      Sr2lbmV.DJ, Sr2lbmV.DV, Sr2lbmV.CNTQ, Sr2lbmV.SQ, Sr2lbmV.QPA, Sr2lbmV.QRA, Sr2lbmV.RB,
      Sr2lbmV.PP, Sr2lbmV.PB]
    have : V.BASE = BASE := rfl
    omega
  have eKD : V.KD = V.QREAD + 2 * V.nID + 5 * V.nRP + 2 * V.nBin + V.nEP := by
    simp only [Sr2lbmV.KD, Sr2lbmV.KQ, Sr2lbmV.CLt, Sr2lbmV.OB, Sr2lbmV.BN, Sr2lbmV.BR,
      Sr2lbmV.BQ, Sr2lbmV.XR, Sr2lbmV.XQ, Sr2lbmV.ID, Sr2lbmV.JNK]
    omega
  have hIPc := hsp
  have tIPF : V.IPF + 2 * V.nEP + (need_IP (sr2lbPars (sr2lbRestrF hPv F) w
      (max 1 (numR * numJ)))).cells ≤ lim.space := by
    rw [eIPF, eDN]; omega
  have tKD : V.KD + V.nRJ ≤ lim.space := by
    rw [eKD, eQR, eID]; omega
  have hBl : BASE ≤ lim.space := by omega
  -- the core
  have hroom := hbase.room
  have hOUT : OUT + 12 ≤ BASE := by omega
  have eQ : V.Q = 2 ^ w := rfl
  have eO : V.nOut = F.nOut := rfl
  have spF : F.dims.BC ^ F.t + F.dims.AB ^ F.t + F.dims.AC ^ F.t + F.dims.ACU ^ F.t +
    F.dims.ABU ^ F.t + F.dims.CU ^ F.t ≤ S := Z.zpows
  have hRest : V.nOut ≠ 0 → V.nP ≠ 0 → Ends lim (P_IP ++ R) dp (sr2lbmRest menu iCore)
      ⟨V.loc0, μ⟩ (sr2lbmRestT menu.length V.D V.t (sr2lbCoreTime hPv csr π F V.ctx V.ex tIP))
      (fun σ => ∃ r : ℤ, Sr2lbmCorePost hPv inst csr π F ξ BUCKETS BASE μ r σ.mem) := fun hO hP => by
    have hc : Sr2lbCtxOK csr nP (sr2lbRestrF hPv F) V.ctx :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, sr2lbm_ite _ _, sr2lbm_ite _ _, rfl,
        sr2lbm_ite _ _, sr2lbm_ite _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, hF.lenΦ, rfl⟩
    have hlay : Sr2lbLay V.ctx lim.space BASE := by
      refine ⟨⟨by show BUCKETS + 3 * (csr.eOff numR * nP) ≤ BASE; omega, hbase.pool_below⟩,
        ⟨le_rfl, ?_, ?_, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩,
        ⟨le_rfl, le_rfl, le_rfl, le_rfl, ?_, le_rfl, le_rfl⟩,
        ⟨le_rfl, le_rfl, ?_, le_rfl⟩,
        ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, ?_⟩⟩
      · exact Nat.add_le_add_left hRP _
      · exact Nat.add_le_add_left hRP _
      · exact Nat.add_le_add_left hRP _
      · show V.DON + 2 * V.nRJ + 1 ≤ V.DON + (2 * V.nRJ + 1); omega
      · show V.IPF + 2 * V.nEP ≤ lim.space; omega
    have hFT' : ∀ μ'' : ℕ → ℤ, (∀ a < BASE, μ'' a = μ a) →
        Sr2lbFTabs μ'' F V.ex.FB V.ex.FRW V.ex.FMD V.ex.FPH V.ex.PCL := fun μ'' hμ => by
      obtain ⟨t1, t2, t3, t4, t5⟩ := hFT μ'' (fun a ha1 ha2 => hμ a (by omega))
      refine ⟨t1, t2, t3, fun v j => ?_, t5⟩
      show μ'' (V.FMD + v.val * numJ + j.val) = _
      unfold Sr2lbmV.FMD
      split_ifs with hz
      · exfalso
        have hz' : numR * numJ = 0 := hz
        have := Nat.mul_le_mul (show 1 ≤ numR by have := v.isLt; omega)
          (show 1 ≤ numJ by have := j.isLt; omega)
        omega
      · exact t4 v j
    have hcells : ∀ (v : Fin numR) (a : Fin nPv), V.ex.FB + v.val * nPv + a.val < BASE ∧
        V.ex.FRW + v.val * nPv + a.val < BASE ∧ V.ex.PCL + v.val * nPv + a.val < BASE :=
      fun v a => by
        obtain ⟨-, b1, -, b2, -, b3⟩ := hcF v a
        exact ⟨by show BIN + v.val * nPv + a.val < BASE; omega,
          by show ROW + v.val * nPv + a.val < BASE; omega,
          by show PCL + v.val * nPv + a.val < BASE; omega⟩
    have hcM : V.ex.FMD + V.ex.nRJ ≤ BASE := by
      show V.FMD + V.nRJ ≤ BASE
      unfold Sr2lbmV.FMD
      split_ifs with hz
      · omega
      · have := sr2lbm_midEnd (fun v j => (hmF v j).2) hz
        show MID + numR * numJ ≤ BASE
        omega
    have hφ1 : 1 ≤ F.dims.ACU * F.dims.ABU * F.dims.CU :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hcP : V.ex.FPH + V.ctx.lenPhi ≤ BASE := by
      have := (hpF (F.dims.ACU * F.dims.ABU * F.dims.CU - 1) (by rw [hF.lenΦ]; omega)).2
      show PHI + F.dims.ACU * F.dims.ABU * F.dims.CU ≤ BASE
      omega
    have hneed : (need_IP (sr2lbPars (sr2lbRestrF hPv F) w (max 1 (numR * numJ)))).Ok lim
        V.ctx.IPF (dp + 1 + 4) :=
      ⟨hIw, by show V.IPF + _ ≤ _; omega, hsw, by omega⟩
    have hnP0 : 0 < nP := Nat.pos_of_ne_zero hP
    have hcoreE := sr2lb_core_ends (menu := menu) (d := dp + 1) hIP hCS hLoop hStep hG hFl hDc
      hC hSc hPack hHelp hExtract hDM hKQ hCp hRB hKD hCSo (by omega) hPv csr π F ξ V.ctx V.ex
      BASE hF hc hlay hroom hbk hsw (by exact_mod_cast hW' 4 (by omega))
      (hW' _ (by omega)) (hW' _ (by omega)) (hW' _ (by omega)) (hW' _ (by omega))
      (hW' _ (by omega)) hneed hbase.pool (pow_pos q4 _) rfl rfl rfl rfl rfl rfl rfl
      (fun _ => rfl) hnP0 (fun h => max_eq_right h) (lt_of_lt_of_le Nat.one_pos (le_max_left _ _))
      rfl rfl (by show numR ≤ numR + V.nEP + V.nRJ; omega)
      (by show V.nEP ≤ numR + V.nEP + V.nRJ; omega) (by show V.nRJ ≤ numR + V.nEP + V.nRJ; omega)
      (hW' _ (by show V.nID + 1 ≤ _; omega)) (hW' _ (by show nP ≤ _; omega))
      (hW' _ (show max 1 numJ ≤ 100 * S from max_le (by omega) (by omega)))
      (hW' _ (by show V.pACU ≤ _; omega))
      le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
      (by show V.KD + V.nRJ ≤ lim.space; omega) hFT' hcells hcM hcP hPH hPHB
      (frame (sr2lbCoreArgs V.ctx V.ex) 99)
    rw [Function.update_eq_self] at hcoreE
    have hH : Sr2lbmHdrOK lim V μ :=
      ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h10, h11, by show OUT + 11 < lim.space; omega, hsw⟩
    have hM : Sr2lbmMiscOK lim V μ :=
      ⟨csr.heOff_mem numR le_rfl, csr.hlOff_mem _ le_rfl,
        lt_of_lt_of_le (hroom.below (csr.E_OFF + numR) (Or.inr (Or.inl ⟨by omega, by omega⟩)))
          hBl,
        lt_of_lt_of_le (hroom.below (csr.L_OFF + numR * numJ)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))) hBl,
        hsw, by exact_mod_cast hW' 4 (by omega), hW' _ (by omega), hW' _ (by omega),
        hW' _ (by omega), hW' _ (by omega), hW' _ (by omega), hW' _ (by rw [eID]; omega),
        hW' _ (by omega), hW' _ (by rw [eDN]; omega), hW' _ (by omega), hW' _ (by omega),
        hW' _ (by omega), hW' _ (by omega), Nat.one_le_two_pow,
        ⟨Nat.one_le_pow _ _ q1, Nat.one_le_pow _ _ q2, Nat.one_le_pow _ _ q3,
          Nat.one_le_pow _ _ q4, Nat.one_le_pow _ _ q5, Nat.one_le_pow _ _ q6⟩⟩
    have hDim : Sr2lbmDimOK lim V.D V.t :=
      ⟨⟨q1, q2, q3, q4, q5, q6⟩,
        ⟨hW' _ (by omega), hW' _ (by omega), hW' _ (by omega), hW' _ (by omega),
          hW' _ (by omega), hW' _ (by omega), hW' _ (by show V.lenPhi ≤ _; omega)⟩,
        ⟨hW' _ (by omega), hW' _ (by omega), hW' _ (by omega), hW' _ (by omega),
          hW' _ (by omega), hW' _ (by omega)⟩, hW' _ (by omega)⟩
    have hD : V.D = incMixDims (menu[V.ie]'hieL).1 (menu[V.ie]'hieL).2 := by
      show F.dims = incMixDims (menu[ie]'hieL).1 (menu[ie]'hieL).2
      rw [hmen]; rfl
    have htop1 : V.IPF ≤ lim.space := by omega
    have hdp0 : dp < lim.depth := by omega
    have hiew : (V.ie : ℤ) ≤ lim.word := hW ie (by omega)
    refine sr2lbm_rest_ends menu V hieL hD hH hM hDim hiew
      htop1 (le_trans (Nat.le_add_right _ _) tKD) hdp0 ?_
    exact Meets.of_body (Q := Sr2lbmCorePost hPv inst csr π F ξ BUCKETS BASE μ) hCore hcoreE
  by_cases hz : F.nOut = 0 ∨ nP = 0
  · rw [if_pos hz]
    have hB := sr2lbm_body_ends (P := P_IP ++ R) (dp := dp) (Tr := 0) (Q := fun _ => False)
      menu iCore V h11 (by show OUT + 11 < lim.space; omega) hsw
      (fun h1 h2 => absurd hz (not_or.mpr ⟨h1, h2⟩))
    refine Meets.of_body hMain (hB.mono le_rfl fun σ hσ => ?_)
    rcases hσ with ⟨hm, hz'⟩ | hf
    · rw [hm]
      exact sr2lbm_post_exit hPv csr π F ξ BUCKETS BASE hF hz'
    · exact hf.elim
  rw [if_neg hz]
  have hB := sr2lbm_body_ends (P := P_IP ++ R) (dp := dp) menu iCore V h11
    (by show OUT + 11 < lim.space; omega) hsw hRest
  refine Meets.of_body hMain (hB.mono ?_ fun σ hσ => ?_)
  · have hT := sr2lbt_core hPv csr π F V.ctx V.ex tIP hF.pos hF.nI hF.nMid hF.nRow hF.nBin rfl
      rfl rfl rfl rfl rfl rfl rfl
    have eD : V.D = F.dims := rfl
    have et : V.t = F.t := rfl
    rw [eD, et]
    unfold sr2lbmTime sr2lbmRestT
    omega
  · rcases hσ with ⟨hm, hz⟩ | ⟨r, hr⟩
    · rw [hm]
      exact sr2lbm_post_exit hPv csr π F ξ BUCKETS BASE hF hz
    · exact sr2lbm_post_core hPv csr π F ξ (hW' _ (by omega)) (hW' _ (by omega)) hr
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
open Light ThreeSumApsp
set_option maxHeartbeats 16000000 in
theorem sr2lcmD_bins_done : stub_pi% @sr2lcmD_bins.stmt := by
  intro menu hIPr K0 ε hε
  obtain ⟨P_IP, iIP, T_IP, need_IP, hsol, hpoly, hrate⟩ := hIPr ε hε
  obtain ⟨packBody, helpers, hCS⟩ : ∃ (packBody : ℕ → Stmt) (helpers : List Stmt),
      Sr2lbCS packBody helpers := sr2lcmD_callSub_done
  have hC : ∀ s : List IncFactor × ℕ, ∃ C : ℝ, s ∈ menu → ∀ t L Bd : ℕ,
      Bd ≤ 2 ^ (s.2 * t * K0) →
      (T_IP ([(incMixDims s.1 s.2).BC, (incMixDims s.1 s.2).AB,
          (incMixDims s.1 s.2).AC, (incMixDims s.1 s.2).ACU,
          (incMixDims s.1 s.2).ABU, (incMixDims s.1 s.2).CU, t, L, Bd,
          incSize (incMixDims s.1 s.2) t L] ++ incUsPars (incMixUs s.1 s.2)) : ℝ) ≤
        C * (2 : ℝ) ^ (((s.2 * t : ℕ) : ℝ) * (incMixPrice s.1 + ε)) * ((L : ℝ) + 1) ^ (1 + ε) := by
    intro s
    by_cases hs : s ∈ menu
    · obtain ⟨C, hC⟩ := hrate s hs K0
      exact ⟨C, fun _ => hC⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose Cf hCf using hC
  have hM0 : 0 ≤ (menu.map fun s => max (Cf s) 0).sum := List.sum_nonneg (by
    intro x hx; obtain ⟨s, -, rfl⟩ := List.mem_map.mp hx; exact le_max_right _ _)
  set C : ℝ := 100000 + 5 * (menu.length : ℝ) + (menu.map fun s => max (Cf s) 0).sum with hCdef
  have hC0 : 0 ≤ C := by positivity
  set L0 := P_IP.length with hL0
  refine ⟨P_IP ++ sr2lbmBodies menu L0 iIP packBody helpers, L0 + 16, sr2lbNeed menu need_IP K0, C,
    hC0, sr2lbNeed_poly menu hpoly K0, ?_⟩
  intro R lim dp N numR numI numJ w nP nPv hPv inst μ csr π POOL SLOTS BUCKETS OUT FEND PH BASE F ξ
    hbase hbk hBK hF hL hFE hPH hPHB _hT1 hT2 hRJ hnP hPvN hON _hCls hok
  rw [List.append_assoc]
  -- the need
  have nw := hok.word
  have nc := hok.cells
  have nd := hok.depth
  have nsp := hok.space
  simp only [sr2lbNeed, List.getD_cons_zero, List.getD_cons_succ] at nw nc nd
  have hsz := sr2lbm_sum_mem (fun s => sr2lbnSz s K0 N numR numI numJ (2 ^ w)) hF.ent
  have hIPle : ∀ sel : Need → ℕ,
      sel (need_IP (sr2lbPars (sr2lbRestrF hPv F) w (max 1 (numR * numJ)))) ≤
        sr2lbnIP menu need_IP sel K0 N numR numJ (2 ^ w) := fun sel => by
    unfold sr2lbnIP
    refine le_trans ?_ (sr2lbm_sum_mem (fun s => ∑ t ∈ Finset.range (sr2lbnT K0 N + 1),
      sel (need_IP (sr2lbnPars s t (2 ^ w) (max 1 (numR * numJ))))) hF.ent)
    exact Finset.single_le_sum
      (f := fun t => sel (need_IP (sr2lbnPars F.ent t (2 ^ w) (max 1 (numR * numJ)))))
      (fun _ _ => Nat.zero_le _) (a := F.t) (Finset.mem_range.mpr (by
        have : F.t ≤ sr2lbnT K0 N := hT2
        omega))
  have iw := hIPle Need.word
  have ic := hIPle Need.cells
  have idp := hIPle Need.depth
  have hW : ∀ x : ℕ, x ≤ menu.length + 100 * sr2lbnSz F.ent K0 N numR numI numJ (2 ^ w) →
      (x : ℤ) ≤ lim.word := fun x hx => by
    have : x ≤ menu.length + 100 * (menu.map fun s => sr2lbnSz s K0 N numR numI numJ
        (2 ^ w)).sum + sr2lbnIP menu need_IP Need.word K0 N numR numJ (2 ^ w) := by
      omega
    exact le_trans (Int.ofNat_le.mpr this) nw
  -- the run
  have hrun := sr2lbm_run (menu := menu) (R := sr2lbmBodies menu L0 iIP packBody helpers ++ R)
    (dp := dp) (SLOTS := SLOTS) (N := N) (iMain := L0 + 16) (iCore := L0 + 15) (iLoop := L0) (iStep := L0 + 1)
    (iG := L0 + 2) (iF := L0 + 3) (iD := L0 + 4) (iC := L0 + 5) (iS := L0 + 6)
    (iPack := L0 + 7) (iIP := iIP) (iExtract := L0 + 8) (iH := L0 + 17) (iDM := L0 + 9)
    (iKQ := L0 + 10) (iCp := L0 + 11) (iRB := L0 + 12) (iKD := L0 + 13) (iCS := L0 + 14)
    hsol hCS
    (by simpa using sr2lbm_get (P0 := P_IP) (R := R) (k := 0) (by rfl))
    (sr2lbm_get (P0 := P_IP) (R := R) (k := 1) (by rfl))
    (sr2lbm_get (P0 := P_IP) (R := R) (k := 2) (by rfl))
    (sr2lbm_get (P0 := P_IP) (R := R) (k := 3) (by rfl))
    (sr2lbm_get (P0 := P_IP) (R := R) (k := 4) (by rfl))
    (sr2lbm_get (P0 := P_IP) (R := R) (k := 5) (by rfl))
    (sr2lbm_get (P0 := P_IP) (R := R) (k := 6) (by rfl))
    (sr2lbm_get (P0 := P_IP) (R := R) (k := 7) (by rfl))
    (fun q hq => by
      have := sr2lbm_get (P0 := P_IP) (R := R) (B := sr2lbmBodies menu L0 iIP packBody helpers)
        (k := 17 + q) (b := helpers[q]) (by
          unfold sr2lbmBodies
          rw [List.getElem?_append_right (by simp)]
          simp [hq])
      rw [← Nat.add_assoc] at this
      exact this)
    (sr2lbm_get (P0 := P_IP) (R := R) (k := 8) (by rfl))
    (sr2lbm_get (P0 := P_IP) (R := R) (k := 9) (by rfl))
    (sr2lbm_get (P0 := P_IP) (R := R) (k := 10) (by rfl))
    (sr2lbm_get (P0 := P_IP) (R := R) (k := 11) (by rfl))
    (sr2lbm_get (P0 := P_IP) (R := R) (k := 12) (by rfl))
    (sr2lbm_get (P0 := P_IP) (R := R) (k := 13) (by rfl))
    (sr2lbm_get (P0 := P_IP) (R := R) (k := 14) (by rfl))
    (sr2lbm_get (P0 := P_IP) (R := R) (k := 15) (by rfl))
    (sr2lbm_get (P0 := P_IP) (R := R) (k := 16) (by rfl))
    hPv csr π F ξ K0 hbase hbk hBK hF hL hFE hPH hPHB hT2 hnP hPvN hON hW nsp
    (by omega)
    (le_trans (Int.ofNat_le.mpr (le_trans iw (by omega))) nw)
    (by omega)
  refine ⟨_, ?_, hrun⟩
  -- the time
  have hWk : (csr.eOff numR + 1) * (nPv + 1) + numR * (numJ + nPv) + F.nOut +
      (w + 1) * 2 ^ w * (numR * numJ) ≤
      sr2lcWork inst (fun j => Fin.castLE hPv (π j)) (Sr2lcRd.ofCsr csr) F 0 := by
    unfold sr2lcWork
    have := Nat.mul_le_mul_left ((w + 1) * 2 ^ w) (Nat.le_add_right (numR * numJ)
      (∑ x ∈ sr2lcEdges inst (fun j => Fin.castLE hPv (π j)) F, (inst.L x.1 x.2.1).card))
    simp only [Sr2lcRd.ofCsr]
    omega
  set W := sr2lcWork inst (fun j => Fin.castLE hPv (π j)) (Sr2lcRd.ofCsr csr) F 0 with hWdef
  set I := incSize F.dims F.t (2 * 2 ^ w) with hIdef
  set Y : ℝ := (2 : ℝ) ^ ((((F.ent.2 * F.t : ℕ) : ℝ)) * (incMixPrice F.ent.1 + ε)) *
    (((2 * 2 ^ w : ℕ) : ℝ) + 1) ^ (1 + ε) with hYdef
  have hY0 : 0 ≤ Y := by positivity
  have hW1 : 1 ≤ W := by
    have : 1 ≤ (csr.eOff numR + 1) * (nPv + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hA0 : (0 : ℝ) ≤ (W : ℝ) + (F.nOut : ℝ) * (I : ℝ) := by positivity
  have hCge : (100000 : ℝ) + 5 * (menu.length : ℝ) ≤ C := by rw [hCdef]; linarith
  have hCfC : max (Cf F.ent) 0 ≤ C := by
    have := List.single_le_sum (fun x hx => by
      obtain ⟨s', -, rfl⟩ := List.mem_map.mp hx; exact le_max_right (Cf s') 0)
      _ (List.mem_map_of_mem (f := fun s => max (Cf s) 0) hF.ent)
    rw [hCdef]; linarith
  have goal_shape : C * ((W : ℝ) + (F.nOut : ℝ) * (I : ℝ) + (F.nOut : ℝ) * Y) =
      C * ((W : ℝ) + (F.nOut : ℝ) * (I : ℝ)) + C * ((F.nOut : ℝ) * Y) := by ring
  have hmulY : (F.nOut : ℝ) * (2 : ℝ) ^ ((((F.ent.2 * F.t : ℕ) : ℝ)) * (incMixPrice F.ent.1 + ε)) *
      (((2 * 2 ^ w : ℕ) : ℝ) + 1) ^ (1 + ε) = (F.nOut : ℝ) * Y := by rw [hYdef]; ring
  rw [hmulY, goal_shape]
  have hCA : (0 : ℝ) ≤ C * ((F.nOut : ℝ) * Y) := by positivity
  split_ifs with hz
  · -- the exit
    push_cast
    have : (20 : ℝ) ≤ C * ((W : ℝ) + (F.nOut : ℝ) * (I : ℝ)) := by
      have hW1' : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
      have hNI : (0 : ℝ) ≤ (F.nOut : ℝ) * (I : ℝ) := by positivity
      have h1 : (100000 : ℝ) * ((W : ℝ) + (F.nOut : ℝ) * (I : ℝ)) ≤
          C * ((W : ℝ) + (F.nOut : ℝ) * (I : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) hA0
      nlinarith
    linarith
  · push_neg at hz
    obtain ⟨hz1, hz2⟩ := hz
    have hT := sr2lbm_time_le menu.length F.dims F.t numR numJ w (csr.eOff numR) nP nPv F.nOut
      (T_IP (sr2lbPars (sr2lbRestrF hPv F) w (max 1 (numR * numJ)))) W hF.pos
      (Nat.one_le_iff_ne_zero.mpr hz2) hPv (Nat.one_le_iff_ne_zero.mpr hz1) hWk
    have hTr : ((sr2lbmTime menu.length F.dims F.t numR numJ w (csr.eOff numR) nP F.nOut
        (T_IP (sr2lbPars (sr2lbRestrF hPv F) w (max 1 (numR * numJ)))) : ℕ) : ℝ) ≤
        100000 * ((W : ℝ) + (F.nOut : ℝ) * (I : ℝ)) + 5 * (menu.length : ℝ) * ((F.nOut : ℝ) * (I : ℝ)) +
          (F.nOut : ℝ) * (T_IP (sr2lbPars (sr2lbRestrF hPv F) w (max 1 (numR * numJ))) : ℝ) := by
      exact_mod_cast hT
    have hBd : max 1 (numR * numJ) ≤ 2 ^ (F.ent.2 * F.t * K0) :=
      max_le Nat.one_le_two_pow hRJ
    have hIP := hCf F.ent hF.ent F.t (2 * 2 ^ w) (max 1 (numR * numJ)) hBd
    have hIP' : (T_IP (sr2lbPars (sr2lbRestrF hPv F) w (max 1 (numR * numJ))) : ℝ) ≤
        max (Cf F.ent) 0 * Y := by
      refine le_trans hIP ?_
      rw [hYdef, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hN0 : (0 : ℝ) ≤ (F.nOut : ℝ) := by positivity
    have hNI : (0 : ℝ) ≤ (F.nOut : ℝ) * (I : ℝ) := by positivity
    have k1 : (F.nOut : ℝ) * (T_IP (sr2lbPars (sr2lbRestrF hPv F) w (max 1 (numR * numJ))) : ℝ) ≤
        C * ((F.nOut : ℝ) * Y) := by
      calc _ ≤ (F.nOut : ℝ) * (max (Cf F.ent) 0 * Y) := mul_le_mul_of_nonneg_left hIP' hN0
        _ = max (Cf F.ent) 0 * ((F.nOut : ℝ) * Y) := by ring
        _ ≤ C * ((F.nOut : ℝ) * Y) := mul_le_mul_of_nonneg_right hCfC (by positivity)
    have k2 : 100000 * ((W : ℝ) + (F.nOut : ℝ) * (I : ℝ)) +
        5 * (menu.length : ℝ) * ((F.nOut : ℝ) * (I : ℝ)) ≤
        C * ((W : ℝ) + (F.nOut : ℝ) * (I : ℝ)) := by
      have hW0 : (0 : ℝ) ≤ (W : ℝ) := by positivity
      have h1 : (100000 + 5 * (menu.length : ℝ)) * ((W : ℝ) + (F.nOut : ℝ) * (I : ℝ)) ≤
          C * ((W : ℝ) + (F.nOut : ℝ) * (I : ℝ)) := mul_le_mul_of_nonneg_right hCge hA0
      have h2 : 5 * (menu.length : ℝ) * ((F.nOut : ℝ) * (I : ℝ)) ≤
          5 * (menu.length : ℝ) * ((W : ℝ) + (F.nOut : ℝ) * (I : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    linarith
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
section Run
variable {S : Sr2NodeSpec} {L : Sr2LaySpec}
end Run
theorem sr2lcm_ram_done : stub_pi% @sr2lcm_ram.stmt := by
  intro S L K hS hIP η hη hηm ε hε
  obtain ⟨W, hW⟩ := hS
  set Wn : ℕ := ⌈W⌉₊ with hWn
  have hWW : ∀ xs, S.dom xs → S.w xs ≤ (Wn : ℚ) := fun xs h =>
    (hW xs h).2.2.2.trans (Nat.le_ceil W)
  obtain ⟨N0f, C0, K0, hN0f, hC0, hfam⟩ := K.famOK η hη hηm
  obtain ⟨N0k, Ck, Kk, hCk, hcost⟩ := K.cost η hη hηm
  set J : ℕ := K0 + Wn + 1 with hJ
  set e : ℝ := min ε 1 / (J : ℝ) with he
  have hJ0 : (0 : ℝ) < (J : ℝ) := by positivity
  have he0 : 0 < e := div_pos (lt_min hε one_pos) hJ0
  have he1 : e ≤ 1 := by
    rw [he, div_le_one hJ0]
    have : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
    linarith [min_le_right ε 1]
  have hJe : (J : ℝ) * e = min ε 1 := by rw [he]; field_simp
  obtain ⟨PH, iH0, needH, CH, KH, hCH, hHpoly, hHsol⟩ :=
    sr2lcmH_hist_done (K.tiles η) (K.tiles_pos η) e he0
  obtain ⟨PC, iC0, needC, CC, hCC, hCpoly, hCsol⟩ := sr2lcmC_phase_done K0 L.nb
  obtain ⟨PD, iD0, needD, CD, hCD, hDpoly, hDsol⟩ := sr2lcmD_bins_done K.menu hIP K0 e he0
  -- the program
  set KR := K.ram η hη hηm with hKR
  let G : Sr2lcmMProg := ⟨KR.P, KR.iDims, KR.iPe, KR.iFrame, KR.iEdges, KR.iTups, PH, iH0, PC, iC0,
    PD, iD0⟩
  -- constants
  set Bm : ℕ := (K.menu.map fun s => (incMixDims s.1 s.2).BC).sum with hBm
  have hBm' : ∀ s ∈ K.menu, (incMixDims s.1 s.2).BC ≤ Bm := fun s hs =>
    List.le_sum_of_mem (List.mem_map_of_mem hs)
  set cQ : ℝ := (L.np * (2 * K0 + 1) ^ L.nb : ℝ) with hcQ
  set cC : ℝ := CC * (2 + cQ + cQ * (14 + 2 * Wn + 4 * K0 * Bm)) with hcCdef
  have hcC : 0 ≤ cC := by positivity
  set A : ℕ := 5 * K.m + 256 with hA
  set Ctot := sr2lcmKCtot K.m Ck C0 CH cC CD K0 A with hCtot
  have hCtot0 : 0 ≤ Ctot := by rw [hCtot, sr2lcmKCtot]; positivity
  set Kt : ℕ := K0 + Kk + KH + L.nb + 1 with hKt
  let need := sr2lcmNeed KR.need needH needC needD K0 L.np
  refine ⟨max (max (max N0f N0k) 2) KR.N0, G.Q3 K.m L.np K0, KR.P.length,
    fun N es => ⌊sr2stBudget S Ctot Kt (((K.kη * η : ℚ) : ℝ) + ε) N (es.map (srExchRate N))⌋₊,
    need, Ctot, Kt, by omega, hCtot0, sr2lcmNeed_poly KR.hneed hHpoly hCpoly hDpoly K0 L.np, ?_,
    ?_⟩
  swap
  · intro N es _ _
    refine Nat.floor_le ?_
    unfold sr2stBudget
    positivity
  intro R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS BUCKETS TUP hN hpre hneed
  have hN2 : 2 ≤ N := by omega
  have hNK : KR.N0 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hpreK : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS TUP :=
    ⟨hpre.dom, hpre.size, hpre.ord, hpre.pool, hpre.room, hpre.pool_below⟩
  have hok := hfam lim N es numR numI numJ w nP inst μ csr π POOL SLOTS TUP (by omega) hpreK
  have hes : es.length = K.m := by simpa using K.har _ hpre.dom
  let X : Sr2lcmCx S L :=
    ⟨K, η, hη, K0, N, es, numR, numI, numJ, w, nP, inst, μ, csr, π, POOL, SLOTS, BUCKETS, TUP, hηm,
      hNK⟩
  -- the cost quantities
  set P := sr2lcmKP S C0 K0 N es (K.kη * η) with hP
  obtain ⟨φ0, hφ0⟩ := sr2lcSel_exists hok.pe_step hok.pe_init
  have hP1 : 1 ≤ P := sr2lcmK_P_one hok φ0 hφ0
  have hP0 : 0 ≤ P := by linarith
  have hWo : S.w (es.map (srExchRate N)) ≤ (Wn : ℚ) := hWW _ hpre.dom
  have hx := sr2lcmK_two_pow_w hN1 hpre.ord hWo
  have hw := sr2lcPh_w_le hN1 hpre.ord hWo
  have hnP : 1 ≤ nP := hpre.pool.2.2.2.1
  have hlN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  set UC : ℝ := cC * (Real.log N + 1) ^ (L.nb + 1) * P with hUC
  set UD : ℝ := CD * (2 + 288 * 2 ^ K0) * P * ((N : ℝ) ^ e) ^ (K0 + Wn) with hUD
  have hUC0 : 0 ≤ UC := by positivity
  have hUD0 : 0 ≤ UD := by positivity
  have hBF : Sr2lcmMBF X needH needC needD lim dp := sr2lcmMBF.of_ok hneed
  have H1 := sr2lcmM_hyp1 X PH iH0 PC iC0 PD iD0 R lim dp e needH needC needD CH KH hes hpre hok
    (hHsol []) hN2 hBF
  have hTC : ∀ φ, X.Good φ → sr2lcmS2BoundC X CC (Sr2lcRd.ofCsr X.csr) (X.fam.frame φ)
      (X.cls0 φ) ≤ ((⌈UC⌉₊ : ℕ) : ℝ) := by
    intro φ hφ
    refine le_trans ?_ (Nat.le_ceil UC)
    have := sr2lcmK_instC hok hN1 hnP hw hBm' hCC φ hφ
    refine this.trans (le_of_eq ?_)
    rw [hUC, hcCdef, hcQ]
  have hTD : ∀ φ, X.Good φ → sr2lcmS2BoundD X CD e (Sr2lcRd.ofCsr X.csr) (X.fam.frame φ) ≤
      ((⌈UD⌉₊ : ℕ) : ℝ) := by
    intro φ hφ
    exact le_trans (sr2lcmK_instD hok hN1 hx he0.le he1 hCD φ hφ) (Nat.le_ceil UD)
  have hLb : ∀ φ, X.Good φ → (X.fam.tups φ sr2lcξ0).length ≤ ⌊P⌋₊ := fun φ hφ =>
    Nat.le_floor (sr2lcmK_lenP hok φ hφ)
  have H2 := sr2lcmM_hyp2 X PH iH0 PC iC0 PD iD0 R lim dp e needH needC needD CC CD ⌈UC⌉₊ ⌈UD⌉₊
    ⌊P⌋₊ hes hpre hok hN1
    (fun μ' csr' OUT FEND EDG CLS EEND HB BASE F etup cls =>
      hCsol [] lim (dp + 1) N numR numI numJ w X.fam.nPv inst μ' csr' (X.fam.pv π) POOL SLOTS OUT
        FEND EDG CLS EEND HB BASE L.np X.Smax K.menu F etup cls)
    (fun μ' csr' OUT FEND PH' BASE F ξ =>
      hDsol [] lim (dp + 1) N numR numI numJ w nP X.fam.nPv X.fam.hPv inst μ' csr' π POOL SLOTS
        BUCKETS OUT FEND PH' BASE F ξ)
    hTC hTD hLb hBF
  have hMe := sr2lcmM_meets X PH iH0 PC iC0 PD iD0 R lim dp e needH needC needD CH KH CC CD
    ⌈UC⌉₊ ⌈UD⌉₊ ⌊P⌋₊ H1 H2
  refine hMe.mono ?_ fun _ _ h => h
  -- the cost
  have ht := sr2lcmM_time K.m X.fam.nd X.fam.rad ((K.ram η hη hηm).Tpe N es) ((K.ram η hη hηm).Tdm N es)
    ((K.ram η hη hηm).Tfr N es) ((K.ram η hη hηm).Ted N es) ((K.ram η hη hηm).Ttu N es)
    (sr2lcmTH X ⟨(X.K.ram X.η X.hη X.hηm).P ++
        ((sr2lcmMG X PH iH0 PC iC0 PD iD0).tailP X.K.m L.np X.K0 ++ R),
      (sr2lcmMG X PH iH0 PC iC0 PD iD0).idx, (X.K.ram X.η X.hη X.hηm).iPe, lim, dp, e, needH, CH, KH⟩)
    ⌈UC⌉₊ ⌈UD⌉₊ ⌊P⌋₊ N hok.rad_pos
  refine Nat.le_floor ?_
  have hk := hcost N es inst π (Sr2lcRd.ofCsr csr) (by omega) hpre.dom
  have hTH : ((sr2lcmTH X ⟨(X.K.ram X.η X.hη X.hηm).P ++
        ((sr2lcmMG X PH iH0 PC iC0 PD iD0).tailP X.K.m L.np X.K0 ++ R),
      (sr2lcmMG X PH iH0 PC iC0 PD iD0).idx, (X.K.ram X.η X.hη X.hηm).iPe, lim, dp, e, needH, CH,
      KH⟩ : ℕ) : ℝ) ≤
      129 * CH * (Real.log N + 1) ^ KH * P * ((N : ℝ) ^ e) ^ (Wn + 1) := by
    refine le_trans (Nat.floor_le ?_) (sr2lcmK_instH hok hN1 hx he0.le he1 hCH KH φ0 hφ0)
    positivity
  have htot := sr2lcmK_total (A := A) (Wn := Wn) (nb := L.nb) (m := K.m) hN1 he0.le hC0 hCk hCH
    hcC hCD hP1 (T := _) (Tkind := _) (by exact_mod_cast ht) hk hTH
    ((Nat.ceil_lt_add_one hUC0).le) ((Nat.ceil_lt_add_one hUD0).le) (Nat.floor_le hP0)
  refine htot.trans ?_
  unfold sr2stBudget
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1r ?_) (by positivity)
  have : ((K0 + Wn + 1 : ℕ) : ℝ) * e = min ε 1 := hJe
  rw [this]
  push_cast
  linarith [min_le_left ε 1]
end APSPResearch.Modular.SharedRows

end
end

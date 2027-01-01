module

public import Submission.M162
public import Submission.M192
public import Submission.M198
public meta import Submission.M3
public import Submission.M368
public import Submission.M372
public import Submission.M51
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


namespace APSPResearch.Modular.SharedRows

open Finset

/-- `fin` is at most `A0' + T'` whenever the tail polynomial is `≤ T'` (the layout is `A0' + tail`). -/
theorem sr2lakat30_fin_le {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {TUP G Tb POOL nb numR numJ nP nV nJ nE cc T' : ℕ}
    (hT : (sr2lagNTb lay + 1) + 3 * (sr2lagNTb lay * sr2lake4WT lay) +
      4 * (sr2lagNTb lay * (lay.FS + lay.OS)) + 15 * sr2lakat1NT φ + 3 +
      (numJ / nP + 1) * nP + 11 * nE + sr2lakat1NT φ * nb + nV + nJ ≤ T') :
    (sr2lakat11PP φ TUP G Tb POOL nb numR numJ nP nV nJ nE cc).fin ≤
      TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc) + T' := by
  unfold sr2lakat11PP sr2lakat3PP Sr2lakat3P.fin Sr2lakat3P.JOFA Sr2lakat3P.VOFA Sr2lakat3P.TTA
    Sr2lakat3P.SIGA Sr2lakat3P.E9 Sr2lakat3P.EN Sr2lakat3P.ER Sr2lakat3P.KI Sr2lakat3P.INV Sr2lakat3P.SB
    Sr2lakat3P.PJ Sr2lakat3P.PV Sr2lakat3P.PI Sr2lakat3P.PC Sr2lakat3P.RI Sr2lakat3P.RC
    Sr2lakat1GP.End Sr2lakat1GP.A7 Sr2lakat1GP.A6 Sr2lakat1GP.A5 Sr2lakat1GP.A4 Sr2lakat1GP.A3
    Sr2lakat1GP.A2 Sr2lakat1GP.A1 sr2lakat1GP
  simp only [sr2lake4WT] at hT
  simp only [sr2lakat1NT] at hT ⊢
  nlinarith [hT]

/-- **hTE / hTEs core**: the end of the written tuple system lies below `BND`. -/
theorem sr2lakat30_TE {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (hlr : Sr2lkrtLR csr) (lab : Sr2lvtLab numR numJ nP)
    (lst : List (Sr2lcEdge numR numJ nP)) {fin A0 F1 bE BND C Z : ℕ}
    (hlen : lst.length ≤ C) (h2w : 2 ^ w ≤ Z)
    (h1 : lab.nT ≤ C) (h2 : ∑ τ ∈ range lab.nT, lab.cR τ ≤ C)
    (h4 : ∑ τ ∈ range lab.nT, lab.cR τ * lab.cJ τ ≤ C)
    (h5 : numI * ∑ τ ∈ range lab.nT, (lab.cJ τ + 1) ≤ C)
    (h6 : inst.capA * ∑ τ ∈ range lab.nT, lab.cR τ ≤ C)
    (hfin : fin ≤ A0 + F1) (hF1 : F1 + 22 * (C * Z) + nP + 2 + 45 * C ≤ bE) (hA0 : A0 + bE ≤ BND) :
    sr2lkrtTEnd csr lab lst fin ≤ BND := by
  have hm : (sr2lkrtQ csr lst).length ≤ C * Z :=
    (sr2lkrtaM_m_le csr hlr lst).trans (Nat.mul_le_mul hlen ((min_le_right _ _).trans h2w))
  have hA : sr2lvtCapA (Sr2lcRd.ofCsr csr) numR ≤ inst.capA := by
    unfold sr2lvtCapA
    exact Finset.sup_le fun v _ => csr.row_eLen_le v
  have h6' : sr2lvtCapA (Sr2lcRd.ofCsr csr) numR * ∑ τ ∈ range lab.nT, lab.cR τ ≤ C :=
    (Nat.mul_le_mul_right _ hA).trans h6
  have := sr2lakat14_space csr lab lst (REC := fin) (Mx := C * Z) (P := C) hm h1 h2 h4 h5 h6'
  omega

/-- **hTC core**: `sr2lkrtCoreT ≤ sr2lakat14TC`. -/
theorem sr2lakat30_TC {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} {η : ℚ} {N : ℕ} {es : List ℕ}
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (hlr : Sr2lkrtLR csr) (lab : Sr2lvtLab numR numJ nP)
    (lst : List (Sr2lcEdge numR numJ nP))
    (hlen : lst.length ≤ sr2lake8EBc S L n η N es)
    (hord : 2 ^ w ≤ 32 * srExpSizeExact N (S.w (es.map (srExchRate N))))
    (hl : Nat.log 2 (sr2lakat14mc S L n η N es) ≤ sr2lakat14Lam L n N)
    (hnP : nP ≤ sr2lake8XP S η N es)
    (hCnt : Sr2lakat10Cnt S L n η N es numI inst.capA lab.nT lab.cR lab.cJ) :
    sr2lkrtCoreT csr lab lst ≤ sr2lakat14TC S L n η N es := by
  have hA : sr2lvtCapA (Sr2lcRd.ofCsr csr) numR ≤ inst.capA := by
    unfold sr2lvtCapA
    exact Finset.sup_le fun v _ => csr.row_eLen_le v
  have hm : (sr2lkrtQ csr lst).length ≤ sr2lakat14mc S L n η N es := by
    refine (sr2lkrtaM_m_le csr hlr lst).trans ?_
    unfold sr2lakat14mc
    exact Nat.mul_le_mul hlen ((min_le_right _ _).trans hord)
  refine (sr2lkrta_coreT_le csr lab lst).trans ((sr2lkrtaM_CT_mono le_rfl le_rfl hA).trans ?_)
  exact sr2lakat14_core_le hm hl hlen hnP hCnt

/-- **hEw core**: all nine words of an edge are `≤ W`. -/
theorem sr2lakat30_Ew {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w}
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (lab : Sr2lvtLab numR numJ nP)
    (hlab : Sr2lvtLabOK inst π F lab)
    (hcls : ∀ (x : Fin numR) (a : Fin nP), (F.cls (x, a)).val = x.val * nP + a.val)
    (lst : List (Sr2lcEdge numR numJ nP)) (hset : lst.toFinset = sr2lcEdges inst π F) {W : ℕ} {Wl : ℤ}
    (hW : (W : ℤ) ≤ Wl) (hR : numR ≤ W) (hJ : numJ ≤ W) (hP : nP ≤ W) (hRP : numR * nP ≤ W)
    (hS : ∑ τ ∈ range lab.nT, lab.cR τ * lab.cJ τ ≤ W) (q : ℕ) (hq : q < lst.length) (f : ℕ) (hf : f < 9) :
    (sr2lkrtEd π F lab lst q f : ℤ) ≤ Wl := by
  have hx : lst[q] ∈ sr2lcEdges inst π F := hset ▸ List.mem_toFinset.2 (List.getElem_mem hq)
  obtain ⟨ht, hr, hn, -, -⟩ := hlab _ hx
  have hsl : sr2lkrtSlot lab lst[q] ≤ W := by
    have h1 := sr2lkrt_sl_lt lab hr hn
    have h2 := sr2lkrtSB_mono lab (show lab.etup lst[q] + 1 ≤ lab.nT by omega)
    unfold sr2lkrtSlot
    have : sr2lkrtSB lab lab.nT ≤ W := hS
    omega
  have hc : ∀ (x : Fin numR) (a : Fin nP), (F.cls (x, a)).val ≤ W := fun x a => by
    rw [hcls]
    have h1 := x.2; have h2 := a.2
    have : x.val * nP + a.val < numR * nP := by nlinarith
    omega
  have hv : ∀ k : ℕ, k ≤ W → (k : ℤ) ≤ Wl := fun k hk => (Int.ofNat_le.2 hk).trans hW
  unfold sr2lkrtEd
  rw [dif_pos hq]
  have e1 := lst[q].1.2; have e2 := lst[q].2.1.2; have e3 := lst[q].2.2.1.2; have e4 := lst[q].2.2.2.2
  interval_cases f <;> simp only [sr2lkrtEw, List.getD_cons_zero, List.getD_cons_succ] <;>
    first
    | exact hv _ (by omega)
    | exact hv _ hsl
    | exact hv _ (hc _ _)
    | exact hv 0 (Nat.zero_le _)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace APSPResearch.Modular.SharedRows
open Light

/-- a `Nodup` list with `toFinset = sr2lcEdges` has length `<= EBc`. -/
theorem sr2lakat31_lst_len {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} {η : ℚ} {N : ℕ} {es : List ℕ}
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (hlayOK : Sr2lagLayOK (sr2lakLay L n η N es) (sr2lakM L))
    (hRX : numR ≤ sr2lake8XR S η N es) (hJX : numJ ≤ sr2lake8XJ S η N es)
    (φ : Sr2lakDig ((sr2laktrRc S L n).lay η N es)) (hX : Sr2lakaGoodX φ)
    (lst : List (Sr2lcEdge numR numJ nP)) (hnd : lst.Nodup)
    (hset : lst.toFinset = sr2lcEdges inst π (sr2lake8AffF S L n η N es π numR φ)) :
    lst.length ≤ sr2lake8EBc S L n η N es := by
  have hH := sr2lakog_hyp hlayOK φ π (numR := numR) fun _ => sr2lag_rankB_lt hlayOK φ hX.1 _ _
  have hELc := sr2lake8_EL_geo φ inst π hH
  have hEBc := sr2lake9_EB_le (S := S) (L := L) (n := n) (η := η) (N := N) (es := es) hRX hJX
  rw [← List.toFinset_card_of_nodup hnd, hset]
  have hc : (sr2lcEdges inst π (sr2lake8AffF S L n η N es π numR φ)).card ≤
      sr2lake8EB numR numJ (sr2lakLay L n η N es) := by
    rw [← sr2lkrg_EL_toFinset inst π]
    exact (List.toFinset_card_le _).trans hELc
  exact hc.trans hEBc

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


set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

/-- a need is dominated by the `sr2lake9NeedOf` polynomial `pb` (depth with slack 8) -/
def Sr2lakat31NeedLe (nd : Need) (pb : ℕ) : Prop :=
  nd.word ≤ pb ∧ nd.cells ≤ pb ∧ nd.depth + 8 ≤ pb

set_option maxHeartbeats 16000000 in
theorem sr2lakat31_prep {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} (Q : Sr2lakat18Parts0 S L n) {m : ℕ}
    (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (hBig : Sr2lakBig L n)
    {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) (N0 s k cD dD cC dC : ℕ)
    (hN0 : 2 ^ (sr2lakat13l0 L n + 1) ≤ N0) (hN0e : Q.pkE.N0 η ≤ N0)
    (hP100 : ∀ ps, 100 ≤ polyBound s k ps)
    (hdD : 1 ≤ dD) (hcD : cD ≤ Q.cG η) (hdDG : dD ≤ Q.dG η)
    (hdims : ∀ {N : ℕ}, 2 ^ (sr2lakat13l0 L n + 1) ≤ N →
      ∀ {es : List ℕ} {lim : Limits} {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
        {csr : SrListCsr inst μ} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ},
        Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE → ∀ (φ : Sr2lakDig (sr2lakLay L n η N es)),
        Sr2lakat21Dims (sr2lakLay L n η N es) nP (cD * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ dD))
    (hCn : ∀ N es, N0 ≤ N → S.dom (es.map (srExchRate N)) →
      sr2lakat27Cn S L n η N es 0 ≤ cC * N ^ dC)
    (hCG : 3 * cC ≤ Q.cG η ∧ dC ≤ Q.dG η)
    (hcT : 100 * (cD + cC + 1) ^ 2 ≤ Q.cT η) (hdT : 2 * max dD dC ≤ Q.dT η)
    (hTgb : ∀ N es, sr2lakat27Tgb S L n 0 η N es ≤ Q.Tgb η N es)
    (hNL : ∀ ps, (Q.QL.need η [ps.getD 0 0]).cells ≤ sr2lkrwBnd (Q.cT η) (Q.dT η) ps)
    (hNR : ∀ N numR numI numJ w, (Q.relNeed η (sr2lkrwPs N numR numI numJ w)).cells ≤
      sr2lkrwBnd (Q.cT η) (Q.dT η) (sr2lkrwPs N numR numI numJ w))
    (hneedL : ∀ ps, Sr2lakat31NeedLe (Q.QL.need η [ps.getD 0 0]) (polyBound s k ps))
    (hneedR : ∀ ps, Sr2lakat31NeedLe (Q.relNeed η ps) (polyBound s k ps))
    (hneedE : ∀ ps, Sr2lakat31NeedLe (Q.pkE.need η ps) (polyBound s k ps))
    (hRoom : ∀ (N : ℕ) (es : List ℕ) (numR numI numJ w : ℕ), N0 ≤ N → S.dom (es.map (srExchRate N)) →
      sr2lakat22D + 2 ^ 20 * sr2lakat22Zb (sr2lakat27a S L n η N es 0) (sr2lakat27Cn S L n η N es 0)
        + sr2lake6P17D + 108
        + sr2lkrwBnd (Q.cT η) (Q.dT η) (sr2lkrwPs N numR numI numJ w)
        + sr2lkrwBnd (Q.cG η) (Q.dG η) (sr2lkrwPs N numR numI numJ w)
        + 8 * (cD * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ dD + sr2lkrwSum (sr2lkrwPs N numR numI numJ w)
            + sr2lakat27Cn S L n η N es 0 + 1) ^ 5
        + (Q.cG η + 1) * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ (Q.dG η + 1)
        + (sr2lakat18cE Q η + 1) * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ (sr2lakat18dE Q η + 1)
        + (Q.cT η + 1) * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ (Q.dT η + 1)
        ≤ polyBound s k (sr2lkrwPs N numR numI numJ w))
    :
    Sr2lakat18Prep Q m η N0 s k := by
  intro P b c d hcode hc hd lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR PH TUP φ ξ
    hm hN0' hPre hpe hdig hFRnd hph hPH hSeg hok hgood hR hJ φ' hdig'
  have hdom := hPre.dom
  have hl0 : 2 ^ (sr2lakat13l0 L n + 1) ≤ N := hN0.trans hN0'
  have hlayOK := sr2lakrc_layOK hk hL n hBig η N es
  have hg := sr2lakat18_hg Q hcode
  have hsg := sr2lakat18_segs Q hcode
  have hZ1 : 1 ≤ sr2lkrwSum (sr2lkrwPs N numR numI numJ w) := by simp [sr2lkrwSum]
  have hDims := hdims hl0 hPre φ'
  have hrk : ∀ φ'' : Sr2lakDig ((sr2laktrRc S L n).lay η N es),
      ((sr2lagGeoMap (sr2laktrRc S L n)).fd η N es inst π (Sr2lcRd.ofCsr csr) hR hJ).pe (sr2lcDigits φ'') ≤
        ((sr2lagGeoMap (sr2laktrRc S L n)).fd η N es inst π (Sr2lcRd.ofCsr csr) hR hJ).peB →
      ∀ P' : Fin numR × Fin nP,
        sr2lagRankB φ'' (sr2lagCB φ'' (sr2lagU φ'' P'.1.val P'.2.val) (sr2lagV φ'' P'.1.val P'.2.val)) <
          sr2lagRKr ((sr2laktrRc S L n).lay η N es) :=
    fun φ'' h P' => sr2lag_rankB_lt hlayOK φ'' (hgood hR hJ φ'' h).1 _ _
  have hpeD : ∀ φ'' : Sr2lakDig ((sr2laktrRc S L n).lay η N es), sr2lcDigits φ'' = sr2lcDigits φ →
      ((sr2lagGeoMap (sr2laktrRc S L n)).fd η N es inst π (Sr2lcRd.ofCsr csr) hR hJ).pe
        (sr2lcDigits φ'') ≤ ((sr2lagGeoMap (sr2laktrRc S L n)).fd η N es inst π (Sr2lcRd.ofCsr csr) hR hJ).peB := by
    intro φ'' hd
    rw [hd]
    have e := sr2lakFam_pos (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π (Sr2lcRd.ofCsr csr) hR hJ
    have := hpe
    change (sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π (Sr2lcRd.ofCsr csr)).pe _ ≤
      (sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π (Sr2lcRd.ofCsr csr)).peB at this
    generalize sr2lcDigits φ = ds at this ⊢
    rw [e] at this
    exact this
  have hpe' := hpeD φ' hdig'
  have hlab := (sr2lakog_lab (sr2laktrRc S L n) hR hJ hlayOK (fun φ'' h => hrk φ'' h) hPre.pool.2.1 φ' hpe').1
  obtain ⟨G, hG⟩ : ∃ G, sr2lkrwBnd (Q.cG η) (Q.dG η) (sr2lkrwPs N numR numI numJ w) = G := ⟨_, rfl⟩
  obtain ⟨bE, hbE⟩ : ∃ bE, sr2lkrwBnd (sr2lakat18cE Q η) (sr2lakat18dE Q η) (sr2lkrwPs N numR numI numJ w) = bE := ⟨_, rfl⟩
  obtain ⟨Tb, hTb⟩ : ∃ Tb, sr2lkrwBnd (Q.cT η) (Q.dT η) (sr2lkrwPs N numR numI numJ w) = Tb := ⟨_, rfl⟩
  obtain ⟨bnd, hbnd⟩ : ∃ bnd, sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) = bnd := ⟨_, rfl⟩
  have hNum := sr2lakat28_bnd_ge (sr2lkrwPs N numR numI numJ w) (cG := Q.cG η) (dG := Q.dG η)
    (cE := sr2lakat18cE Q η) (dE := sr2lakat18dE Q η) (cT := Q.cT η) (dT := Q.dT η) (c := c) (d := d)
    hc (le_trans (le_max_left _ _) hd) (le_trans (le_max_right _ _) hd) (le_max_right _ _) (le_max_right _ _)
  rw [hG, hbE, hTb, hbnd] at hNum
  rw [hbnd] at hSeg hok ⊢
  obtain ⟨hbnd1, hbE1, hTbE⟩ := hNum
  have hcT' : 100 * (cD + cC + 1) ^ 2 ≤ Q.cT η := hcT
  obtain ⟨cR1, cJ1, cP1, cJP1, cNTb1, cnb1, cFO1, cnp1, cEB1, cCe1⟩ :=
    sr2lakat28_caps S L n η N es hPre.size.1 hPre.size.2.2.1 hPre.pool.2.2.2.2.2.1
  have hcnt := sr2lakat13_cnt hk hL n hset hF hbig hη hηm hl0 hPre ⟨0, hR⟩ ⟨0, hJ⟩ φ'
  obtain ⟨cNT1, cV1, cJ'1, cRJ1⟩ := sr2lakat28_cnts hcnt cCe1
  have cNT2 : sr2lakat1NT φ' ≤ sr2lakat27Cn S L n η N es 0 :=
    le_of_eq_of_le (sr2lake3_tups_len φ').symm cNT1
  obtain ⟨Z, hZe⟩ : ∃ Z, sr2lkrwSum (sr2lkrwPs N numR numI numJ w) = Z := ⟨_, rfl⟩
  have hM := hCn N es hN0' hdom
  have hCnZ : sr2lakat27Cn S L n η N es 0 ≤ cC * Z ^ dC := hZe ▸ sr2lakat31_Cn_Z hM
  have hDims' := hDims
  rw [hZe] at hDims'
  have hTb' : Tb = Q.cT η * Z ^ (Q.dT η) := by rw [← hTb]; unfold sr2lkrwBnd; rw [hZe]
  have hZ1' : 1 ≤ Z := hZe ▸ hZ1
  have hRm : ∀ nE, nE ≤ sr2lakat27Cn S L n η N es 0 →
      (sr2lagNTb ((sr2laktrRc S L n).lay η N es) + 1) +
        3 * (sr2lagNTb ((sr2laktrRc S L n).lay η N es) * sr2lake4WT ((sr2laktrRc S L n).lay η N es)) +
        4 * (sr2lagNTb ((sr2laktrRc S L n).lay η N es) * (((sr2laktrRc S L n).lay η N es).FS + ((sr2laktrRc S L n).lay η N es).OS)) +
        15 * sr2lakat1NT φ' + 3 + (numJ / nP + 1) * nP + 11 * nE + sr2lakat1NT φ' * L.nb +
        sr2lake3vPS (sr2lagLab φ' π ⟨0, hR⟩ ⟨0, hJ⟩).cR (sr2lakat1NT φ') +
        sr2lake3vPS (sr2lagLab φ' π ⟨0, hR⟩ ⟨0, hJ⟩).cJ (sr2lakat1NT φ') +
        22 * (sr2lakat27Cn S L n η N es 0 * Z) + nP + 2 + 45 * sr2lakat27Cn S L n η N es 0 ≤ Tb := by
    intro nE hnE
    rw [hTb']
    have hdiv : (numJ / nP + 1) * nP ≤ numJ + nP := by
      rw [Nat.add_mul, one_mul]; have := Nat.div_mul_le_self numJ nP; omega
    have hnT' := cNT2
    exact sr2lakat30_room (cD := cD) (dD := dD) (cC := cC) (dC := dC) hZ1' hdD hDims'.NTb
      (le_trans (Nat.le_add_right _ _) hDims'.ntbwt) hDims'.FS hDims'.OS hCnZ hnT'
      (hdiv.trans cJP1) hnE cnb1
      (le_of_eq_of_le (congrArg (sr2lake3vPS _) (sr2lake3_tups_len φ').symm) cV1)
      (le_of_eq_of_le (congrArg (sr2lake3vPS _) (sr2lake3_tups_len φ').symm) cJ'1)
      cP1 le_rfl le_rfl hcT hdT
  have h2w : 2 ^ w ≤ Z := by
    rw [← hZe]; show 2 ^ w ≤ N + numR + numI + numJ + 2 ^ w + 1; omega
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := sr2lakat30_cnt6 hcnt cCe1
  have hRo := hRoom N es numR numI numJ w hN0' hdom
  rw [hZe] at hRo
  have hWd : ((8 * (cD * Z ^ dD + Z + sr2lakat27Cn S L n η N es 0 + 1) ^ 5 : ℕ) : ℤ) ≤ lim.word := by
    have h1 := hok.word
    simp only [sr2lake9NeedOf] at h1
    refine le_trans ?_ h1
    exact_mod_cast (by generalize (cD * Z ^ dD + Z + sr2lakat27Cn S L n η N es 0 + 1) ^ 5 = Y at hRo ⊢; clear * - hRo; omega : 8 * (cD * Z ^ dD + Z + sr2lakat27Cn S L n η N es 0 + 1) ^ 5 ≤
      polyBound s k (sr2lkrwPs N numR numI numJ w))
  have hspace : TUP + bnd ≤ lim.space := by
    have h1 := hok.cells
    simp only [sr2lake9NeedOf] at h1
    omega
  rw [hTb, hG] at hRo
  have hG' : G = Q.cG η * Z ^ (Q.dG η) := by rw [← hG]; unfold sr2lkrwBnd; rw [hZe]
  have hBG : cD * Z ^ dD ≤ G := hG' ▸ sr2lakat31_BG hZ1' hcD hdDG
  have hZG : Z ≤ G := hG' ▸ sr2lakat31_ZG hZ1' (by have := Q.hcG η; omega) (le_trans hdD hdDG)
  have hcGG : Q.cG η ≤ G := hG' ▸ Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hZ1')
  have hokc : TUP + bnd + sr2lake0Np L + polyBound s k (sr2lkrwPs N numR numI numJ w) ≤ lim.space := by
    have h1 := hok.cells
    simp only [sr2lake9NeedOf] at h1
    exact h1
  have hokw : ((polyBound s k (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ) ≤ lim.word := by
    have h1 := hok.word
    simp only [sr2lake9NeedOf] at h1
    exact h1
  have hokd : dp + polyBound s k (sr2lkrwPs N numR numI numJ w) ≤ lim.depth := by
    have h1 := hok.depth
    simp only [sr2lake9NeedOf] at h1
    exact h1
  have hoksp : (lim.space : ℤ) ≤ lim.word := hok.space
  have hW1 : ∀ k' : ℕ, k' ≤ polyBound s k (sr2lkrwPs N numR numI numJ w) → (k' : ℤ) ≤ lim.word :=
    fun k' hk' => le_trans (by exact_mod_cast hk') hokw
  have hDims'' : Sr2lakat21Dims ((sr2laktrRc S L n).lay η N es) nP (cD * Z ^ dD) := hDims'
  have hC1 : 1 ≤ sr2lakat27Cn S L n η N es 0 := le_trans hR cR1
  have hY8 : 8 * (cD * Z ^ dD + Z + sr2lakat27Cn S L n η N es 0 + 1) ^ 5 ≤ polyBound s k (sr2lkrwPs N numR numI numJ w) := by
    generalize (cD * Z ^ dD + Z + sr2lakat27Cn S L n η N es 0 + 1) ^ 5 = Y at hRo ⊢
    clear * - hRo; omega
  have hM3 : 3 ≤ cD * Z ^ dD + Z + sr2lakat27Cn S L n η N es 0 + 1 := by omega
  have hY81 := sr2lakat31_M5 hM3
  have hokx : ∀ nd : Need, Sr2lakat31NeedLe nd (polyBound s k (sr2lkrwPs N numR numI numJ w)) → nd.cells ≤ Tb →
      nd.Ok { lim with space := TUP + bnd } (TUP + G + G) (dp + 1 + 1) := fun nd h hc =>
    ⟨hW1 _ h.1, by show TUP + G + G + nd.cells ≤ TUP + bnd; clear * - hc hbnd1 hTbE; omega,
     by show ((TUP + bnd : ℕ) : ℤ) ≤ lim.word; exact le_trans (by exact_mod_cast (by omega : TUP + bnd ≤ lim.space)) hoksp,
     by clear * - h hokd; have := h.2.2; show dp + 1 + 1 + nd.depth ≤ lim.depth; omega⟩
  obtain ⟨M, hMe⟩ : ∃ M, M = cD * Z ^ dD + Z + sr2lakat27Cn S L n η N es 0 + 1 := ⟨_, rfl⟩
  rw [← hMe] at hY8 hY81 hM3 hRo
  have hBM : cD * Z ^ dD ≤ M := by omega
  have hCM : sr2lakat27Cn S L n η N es 0 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  obtain ⟨tf1, tf2, tf3, tf4⟩ := sr2lakat26_tupfacts csr π hk hL hR hJ hlayOK (hgood hR hJ) hPre.pool.2.1 φ hpe
  have hnPv : (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).nPv = nP := by
    unfold sr2lake2Fam
    rw [sr2lakFam_pos _ η N es inst π (Sr2lcRd.ofCsr csr) hR hJ]
    rfl
  have hnEb : ∀ (μ1 : ℕ → ℤ) (E C nE : ℕ), μ1 E = (nE : ℤ) → Sr2lcEdgesAt μ1 E C L.nb inst
      ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
      ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).frame φ)
      ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).etup φ)
      (List.map (fun c : Sr2Tup numR numJ w nP => (c.pop, c.sig))
        ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0)) →
      nE ≤ sr2lakat27Cn S L n η N es 0 := by
    intro μ1 E C nE hE hRE2'
    obtain ⟨lst, hnd, hset', hl0, -⟩ := sr2lakat28_hRE inst π _ (Sr2lcRd.ofCsr csr) sr2lcξ0 _ μ1 E C L.nb
      ((sr2lakat28_edges_iff inst π (Sr2lcRd.ofCsr csr) hR hJ φ φ' hdig' μ1 E C L.nb).1 hRE2')
    have e1 : nE = lst.length := by rw [hE] at hl0; exact_mod_cast hl0
    rw [e1]
    exact (sr2lakat31_lst_len inst π hlayOK hPre.size.1 hPre.size.2.2.1 φ' (hgood hR hJ φ' hpe') lst hnd hset').trans cEB1
  refine sr2lakat15_prep_meets (lim := lim) (d := dp + 1) (pp := b + 16) (body := sr2lakat6Pro (sr2lakat18X Q m η b) L.nb ;;
      sr2lakat9Tail m (sr2lake0Np L) L.nb (b + 17) (b + 21) (b + 22) (b + 23)) csr π _ φ' ⟨0, hR⟩ ⟨0, hJ⟩ hlab
    (fun _ _ => rfl) (RE2 := fun μ' E C => Sr2lcEdgesAt μ' E C L.nb inst
      ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
      ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).frame φ)
      ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).etup φ)
      (((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0).map
        fun c => (c.pop, c.sig))) (TUP := TUP) (PARB := TUP + bnd) (np := sr2lake0Np L)
    (BND := TUP + bnd) (TC := sr2lakat14TC S L n η N es) (Tp := sr2lakat18Tp Q m η N es)
    (args := sr2lake3sArgs csr N nP POOL SLOTS FR PH TUP es (TUP + bnd))
    (fun nE nC cc => sr2lakat11PP φ' TUP G Tb POOL L.nb numR numJ nP
      (sr2lake3vPS (sr2lagLab φ' π ⟨0, hR⟩ ⟨0, hJ⟩).cR (sr2lakat1NT φ'))
      (sr2lake3vPS (sr2lagLab φ' π ⟨0, hR⟩ ⟨0, hJ⟩).cJ (sr2lakat1NT φ')) nE cc)
    (fun nE nC cc => (1 + L.nb) * nC = cc ∧ TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc) ≤ TUP + bnd - bE ∧
      nE ≤ sr2lakat27Cn S L n η N es 0)
    (hg 16 (by simp [sr2lakat18NH])) ?hEnds ?hBH
  case hEnds =>
    refine (sr2lakat26_prep_meets (x := sr2lakat18X Q m η b) ?ecp ?ep17 ?ediv ?epow ?elog (N := N) (es := es) hm csr
      (lay := (sr2laktrRc S L n).lay η N es) (φ := φ') (G := G) (bE := bE) (Tb := Tb) (EDG := TUP + bnd - bE)
      (PARB := TUP + bnd) (TUP := TUP) (POOL := POOL)
      (TLay := Q.QL.T η N es) (TRel := Q.relT η N es) (TEd := Q.pkE.T η N es)
      (EB := 1 + 5 * sr2lake8EBc S L n η N es) (EC := 1 + (1 + L.nb) * sr2lake6ClNB (sr2lakLay L n η N es))
      (WB := TUP + bnd + sr2lake0Np L + polyBound s k (sr2lkrwPs N numR numI numJ w))
      (relCode := Q.relCode η) (relNeed := Q.relNeed η) (TR := Q.relT η) (needC := Q.pkE.need η)
      (Ted := Q.pkE.T η) (N0 := Q.pkE.N0 η)
      (Tgb := Q.Tgb η N es) (S' := TUP + bnd + sr2lakat22D) (pg := b + 17) (pq1 := b + 21) (pq2 := b + 22) (pq3 := b + 23)
      (nV := sr2lake3vPS (sr2lagLab φ' π ⟨0, hR⟩ ⟨0, hJ⟩).cR (sr2lakat1NT φ'))
      (nJ := sr2lake3vPS (sr2lagLab φ' π ⟨0, hR⟩ ⟨0, hJ⟩).cJ (sr2lakat1NT φ'))
      (K := ((sr2laktrRc S L n).lay η N es).FT + ((sr2laktrRc S L n).lay η N es).OT)
      (Cn := sr2lakat27Cn S L n η N es 0) (φf := φ)
      (RE := fun μ' CLS END => Sr2lcEdgesLoc μ' (TUP + bnd - bE) CLS L.nb END inst
        ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
        ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).frame φ)
        ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).etup φ)
        (List.map (fun c : Sr2Tup numR numJ w nP => (c.pop, c.sig)) ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0))) (RE2 := fun μ' E C => Sr2lcEdgesAt μ' E C L.nb inst
        ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
        ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).frame φ)
        ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).etup φ)
        (List.map (fun c : Sr2Tup numR numJ w nP => (c.pop, c.sig))
          ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0)))
      (SLOTS := SLOTS) (FR := FR) (PH := PH) (π := π)
      ?eG ?ebE ?ebT ?eEDG ?elabS ?elabT ?elen ?enpG ?erelG ?eA6 ?enbp ?enp ?ePS ?esw ?ed ?eWB ?eWn ?eWG ?eWE ?eWT hη
      Q.QL ?ecodeL ?eRelS ?ecodeR ?eE ?eN0 ?elay ?enpx ?eTL ?eTR ?eTE hPre hpe ?edigf ?eFRnd hdig' ?eRE ?eRE2
      ?ecap ?eseg ?eSent ?eokL ?eokR ?eokE ?eq1 ?eq2 ?eq3 ?eS' ?edg hR hJ ?enVe ?enJe ?eToff ?eetup ?epopl ?esigl ?esigle
      ?eEC ?eGr ?eTbE ?efinT ?eWd).mono ?etime ?epost
    case ecp => exact (hg 24 (by simp [sr2lakat18NH])).trans (congrArg some rfl)
    case ep17 => exact (hg 28 (by simp [sr2lakat18NH])).trans (congrArg some rfl)
    case ediv => exact (hg 25 (by simp [sr2lakat18NH])).trans (congrArg some rfl)
    case epow => exact (hg 26 (by simp [sr2lakat18NH])).trans (congrArg some rfl)
    case elog => exact (hg 27 (by simp [sr2lakat18NH])).trans (congrArg some rfl)
    case eq1 => exact (hg 21 (by simp [sr2lakat18NH])).trans (congrArg some rfl)
    case eq2 => exact (hg 22 (by simp [sr2lakat18NH])).trans (congrArg some rfl)
    case eq3 => exact (hg 23 (by simp [sr2lakat18NH])).trans (congrArg some rfl)
    case eG => exact hG
    case ebE => exact hbE
    case ebT => exact hTb
    case eEDG => clear * - hbE1; omega
    case elabS => exact (sr2lakat29_lab_pos _).1
    case elabT => exact (sr2lakat29_lab_pos _).2
    case enbp => exact sr2lakat28_nb_le L
    case enp => exact sr2lakat28_np4 L
    case enpx => rfl
    case elay => rfl
    case eTL => rfl
    case eTR => rfl
    case eTE => rfl
    case eRE => rfl
    case eRE2 => rfl
    case enVe => rfl
    case enJe => rfl
    case eTbE => exact hTbE
    case eN0 => exact hN0e.trans hN0'
    case eRelS => exact Q.hrspec η hη
    case elen => exact hDims''.qlen.trans hBG
    case enpG => show sr2lake0Np L + 1 ≤ G; have := Q.hcG η; omega
    case erelG => exact hDims''.ntbwt.trans hBG
    case eA6 => clear * - hbnd1 hTbE; omega
    case ePS => show TUP + bnd + sr2lake0Np L + 8 + Tb + sr2lake6P17D ≤ lim.space; clear * - hokc hRo; omega
    case esw => exact hoksp
    case ed => have := hP100 (sr2lkrwPs N numR numI numJ w); omega
    case eWn => exact le_trans (by exact_mod_cast hokc) hoksp
    case eWG => refine hW1 _ ?_; rw [hZe]; show (Q.cG η + 1) * Z ^ (Q.dG η + 1) ≤ _; clear * - hRo; omega
    case eWE => refine hW1 _ ?_; rw [hZe]; show (sr2lakat18cE Q η + 1) * Z ^ (sr2lakat18dE Q η + 1) ≤ _; clear * - hRo; omega
    case eWT => refine hW1 _ ?_; rw [hZe]; show (Q.cT η + 1) * Z ^ (Q.dT η + 1) ≤ _; clear * - hRo; omega
    case edigf => exact hdig
    case eFRnd => exact hFRnd
    case eseg => exact hSeg
    case eSent => rw [pow_succ]; have := hbnd1; clear * - hZG h2w hbnd1; omega
    case eS' => clear * - hokc hRo; omega
    case edg => have := hP100 (sr2lkrwPs N numR numI numJ w); omega
    case eToff => exact (sr2lakat24_toff_eq inst π (Sr2lcRd.ofCsr csr) hR hJ φ φ' hdig').le
    case eokL => exact hokx _ (hneedL (sr2lkrwPs N numR numI numJ w)) (by have := hNL (sr2lkrwPs N numR numI numJ w); rwa [hTb] at this)
    case eokR => exact hokx _ (hneedR (sr2lkrwPs N numR numI numJ w)) (by have := hNR N numR numI numJ w; rwa [hTb] at this)
    case eokE =>
      have hn := hneedE (sr2lkrwPs N numR numI numJ w)
      refine Need.Ok.mono hok ?_ ?_ ?_
      · simp only [sr2lake9NeedOf]; exact hn.1
      · simp only [sr2lake9NeedOf]; show TUP + bnd + sr2lake0Np L + _ ≤ _; have := hn.2.1; omega
      · simp only [sr2lake9NeedOf]; have := hn.2.2; omega
    case ecodeL => exact (sr2lakat18_segs Q hcode).1
    case ecodeR => exact fun i h => ((sr2lakat18_segs Q hcode).2.1 i h).trans (List.getElem?_eq_getElem h)
    case eE => exact Q.pkE.meets η P _ hη hηm (sr2lakat18_segs Q hcode).2.2 _ _ (le_max_left _ _) (le_max_left _ _)
    case eetup => exact tf1
    case epopl => exact tf2
    case esigl => exact tf3
    case esigle => exact tf4
    case eWB =>
      obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24⟩ := hDims''
      have hnp : (sr2lakat18X Q m η b).np = sr2lake0Np L := rfl
      rw [hnp]
      clear * - hRo hY8 hY81 cR1 cJ1 cP1 hBM hCM hMe d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 hM3
      omega
    case eWd =>
      have e1 : ∀ x : ℕ, x ≤ sr2lakat27Cn S L n η N es 0 → x ≤ M := fun x hx => hx.trans hCM
      have e2 : ∀ x : ℕ, x ≤ cD * Z ^ dD → x ≤ M := fun x hx => hx.trans hBM
      refine ⟨hW1 _ ?_, hW1 _ ?_, hW1 _ ?_, hW1 _ ?_, hW1 _ ?_, hW1 _ ?_, hW1 _ ?_⟩
      · have := cnb1; clear * - this hY8 hY81 hCM hMe; omega
      · exact (sr2lakat31_P2 (e2 _ hDims''.p2UT) (by have := Nat.div_le_self numR ((sr2laktrRc S L n).lay η N es).tgtW; have := e1 _ cR1; omega) hM1).trans (by omega)
      · exact (sr2lakat31_P2 (e2 _ hDims''.p17Z) (e2 _ hDims''.p17X) hM1).trans (by omega)
      · exact (sr2lakat31_P2 (e2 _ hDims''.p2US) (by have := Nat.div_le_self nP ((sr2laktrRc S L n).lay η N es).srcW; have := e1 _ cP1; omega) hM1).trans (by omega)
      · exact (sr2lakat31_P3 (e2 _ hDims''.p17Z) (e2 _ hDims''.p17X) (e2 _ hDims''.labT) hM1).trans (by omega)
      · exact (sr2lakat31_P4 (e2 _ hDims''.p17Z) (e2 _ hDims''.p17X) (e2 _ hDims''.labT) (e2 _ hDims''.labS) hM1).trans (by omega)
      · exact (sr2lakat31_P5 (e2 _ hDims''.p17Z) (e2 _ hDims''.p17X) (e2 _ hDims''.labT) (e2 _ hDims''.labS) (e2 _ hDims''.labT)).trans (by omega)
    case ecap =>
      intro μ' CLS END h nE nC hE hC
      obtain ⟨h1, h2⟩ := sr2lakat24_hcap inst π (Sr2lcRd.ofCsr csr) hR hJ hlayOK hPre.size.1 hPre.size.2.2.1 φ
        (fun φ'' hd => hgood hR hJ φ'' (hpeD φ'' hd)) μ' _ CLS L.nb END nE nC h hE hC
      exact sr2lakat24_cap_of h1 h2
    case eEC => exact fun nE nC μ1 hE hC hRE2' => hnEb μ1 _ _ nE hE hRE2'
    case efinT =>
      intro nE nC cc μ1 hcc hE hC hRE2' hle
      have hnE := hnEb μ1 _ _ nE hE hRE2'
      exact sr2lakat30_fin_le (TUP := TUP) (G := G) (Tb := Tb) (POOL := POOL) (nb := L.nb) (numR := numR)
        (numJ := numJ) (nP := nP) (nV := sr2lake3vPS (sr2lagLab φ' π ⟨0, hR⟩ ⟨0, hJ⟩).cR (sr2lakat1NT φ'))
        (nJ := sr2lake3vPS (sr2lagLab φ' π ⟨0, hR⟩ ⟨0, hJ⟩).cJ (sr2lakat1NT φ')) (nE := nE) (cc := cc) φ'
        (T' := Tb) (by have := hRm nE hnE; clear * - this; omega)
    case epost =>
      rintro σ ⟨nE, nC, cc, hcc, hle', μ', hq, hrest⟩
      exact ⟨nE, nC, cc, ⟨hcc, hle', hnEb μ' _ _ nE hq.2.2.1 hq.2.2.2.2.2.2.1⟩, μ', hq, hrest⟩
    case etime =>
      have hl : (sr2laktrRc S L n).lay η N es = sr2lakLay L n η N es := rfl
      have a1 : numR / (2 ^ (((sr2laktrRc S L n).lay η N es).UT + ((sr2laktrRc S L n).lay η N es).OT +
          ((sr2laktrRc S L n).lay η N es).FT) * ((sr2laktrRc S L n).lay η N es).labT) ≤ sr2lake8XR S η N es :=
        (Nat.div_le_self _ _).trans hPre.size.1
      have a2 : nP / (2 ^ (((sr2laktrRc S L n).lay η N es).US + ((sr2laktrRc S L n).lay η N es).OS +
          ((sr2laktrRc S L n).lay η N es).FS) * ((sr2laktrRc S L n).lay η N es).labS) ≤ sr2lake8XP S η N es :=
        (Nat.div_le_self _ _).trans hPre.pool.2.2.2.2.2.1
      have a3 : numJ / nP ≤ sr2lake8XJ S η N es := (Nat.div_le_self _ _).trans hPre.size.2.2.1
      unfold sr2lakat18Tp sr2lakat14Tp
      simp only [hl] at a1 a2 ⊢
      simp only [srDivNatSteps, sr2lakat4bT, sr2lakat18X]
      simp only [sr2lakat4bT, sr2lakat18X] at *
      omega
    case eGr =>
      intro nE nC cc μ1 ed pop sg hcc hmE hmC hRE2' hle hSeg' hRel hlow hed0 hpop0 hsg0 hedb hpopb hsgb hnE
      have hNC : nC = sr2lakat1NT φ' := by
        obtain ⟨lst, -, -, -, -, hCL, -⟩ := (sr2lakat28_edges_iff inst π (Sr2lcRd.ofCsr csr) hR hJ φ φ' hdig' μ1 _ _ L.nb).1 hRE2'
        rw [hmC] at hCL
        have : nC = (List.map (fun c => (c.pop, c.sig)) (sr2lvtTups inst π
          ((((sr2lagGeoMap (sr2laktrRc S L n)).fd η N es inst π (Sr2lcRd.ofCsr csr) hR hJ).dat φ').frame π)
          (Sr2lcRd.ofCsr csr) sr2lcξ0
          (((sr2lagGeoMap (sr2laktrRc S L n)).fd η N es inst π (Sr2lcRd.ofCsr csr) hR hJ).dat φ').lab)).length := by
          exact_mod_cast hCL
        rw [this, List.length_map]
        have h1 : (sr2lvtTups inst π
          ((((sr2lagGeoMap (sr2laktrRc S L n)).fd η N es inst π (Sr2lcRd.ofCsr csr) hR hJ).dat φ').frame π)
          (Sr2lcRd.ofCsr csr) sr2lcξ0
          (((sr2lagGeoMap (sr2laktrRc S L n)).fd η N es inst π (Sr2lcRd.ofCsr csr) hR hJ).dat φ').lab).length =
          (((sr2lagGeoMap (sr2laktrRc S L n)).fd η N es inst π (Sr2lcRd.ofCsr csr) hR hJ).dat φ').lab.nT := by simp
        exact h1.trans (sr2lake3_tups_len φ')
      exact sr2lakat22_gd (lim := lim) (P := P) (b := b) (m := m) (np := sr2lake0Np L) (nb := L.nb)
        (x := sr2lakat18X Q m η b) (pg := b + 17) rfl hg φ' π ⟨0, hR⟩ ⟨0, hJ⟩ ed pop sg
        (TUP := TUP) (G := G) (Tb := Tb) (POOL := POOL) (PARB := TUP + bnd) (S' := TUP + bnd + sr2lakat22D)
        (Tgb := Q.Tgb η N es) (a := sr2lakat27a S L n η N es 0) (Cn := sr2lakat27Cn S L n η N es 0)
        hcc (by clear * - hle hTbE hbE1; omega) le_rfl
        (sr2lakat30_fin_le (T' := Tb) φ' (by have := hRm nE hnE; clear * - this; omega))
        hPre.pool_below (by unfold sr2lake4RelEnd; have h1 := hDims''.ntbwt; have h2 := hBG; clear * - h1 h2; omega)
        hNC rfl rfl
        (le_trans (by exact_mod_cast (by clear * - hokc hRo; omega : TUP + bnd + sr2lakat22D ≤ lim.space)) hoksp)
        (le_trans (by exact_mod_cast (by clear * - hokc hRo; omega :
          TUP + bnd + sr2lakat22D + 2 ^ 20 * sr2lakat22Zb (sr2lakat27a S L n η N es 0) (sr2lakat27Cn S L n η N es 0) ≤ lim.space)) hoksp)
        (by unfold sr2lakat27a; exact (by intro lay; unfold sr2lakat17a; omega : ∀ lay : Sr2lakLay, 1 + lay.dX + lay.dZ + lay.US + lay.OS + lay.FS + lay.UT + lay.OT + lay.FT + Nat.log2 (sr2lakat27Cn S L n η N es 0 + 1) + 1 ≤ sr2lakat17a lay + Nat.log2 (sr2lakat27Cn S L n η N es 0 + 1) + 1) _)
        cNTb1 cNT2 cR1 cJ1 cP1 hnE cnb1 cJP1
        (le_of_eq_of_le (congrArg (sr2lake3vPS _) (sr2lake3_tups_len φ').symm) cV1)
        (le_of_eq_of_le (congrArg (sr2lake3vPS _) (sr2lake3_tups_len φ').symm) cJ'1)
        (le_of_eq_of_le (congrArg (sr2lake3tPsV _ _ 1) (sr2lake3_tups_len φ').symm) cRJ1)
        (sr2lakat29_labCn' S L n η N es 0).1 (sr2lakat29_labCn' S L n η N es 0).2
        (sr2lakat29_lab_pos _).1 (sr2lakat29_lab_pos _).2
        (sr2lakat28_wpos _ (sr2lakat29_lab_pos _)).1 (sr2lakat28_wpos _ (sr2lakat29_lab_pos _)).2
        (sr2lakat28_nP_pos π ⟨0, hJ⟩)
        (fun q hq => by
          obtain ⟨e0, e1, e2, e3, e4⟩ := hedb q hq
          exact ⟨e0, e1, e2, Nat.le_trans e3.le (by rw [hnPv]; exact cP1), e4⟩)
        (fun τ hτ => (hpopb τ hτ).le.trans (by clear * - cnp1; omega))
        (fun τ hτ r hr => (hsgb τ hτ r hr).trans cFO1)
        (hTgb N es)
  case hBH =>
    intro nE nC cc hs
    obtain ⟨hcc, hle, hnEC⟩ := hs
    refine ⟨?hRE, ?hEb, ?hnT, ?hNT, ?hnV, ?hnJ, ?hE9lo, ?hfin, ?hEw, ?hTE, ?hTEs, ?hTC⟩
    case hnV => rfl
    case hnJ => rfl
    case hNT => rfl
    case hnT => exact sr2lake3_tups_len φ'
    case hE9lo =>
      simp only [sr2lakat11PP, sr2lakat3PP, Sr2lakat3P.E9, Sr2lakat3P.EN, Sr2lakat3P.ER, Sr2lakat3P.INV, Sr2lakat3P.SB, Sr2lakat3P.PJ,
        Sr2lakat3P.PV, Sr2lakat3P.PI, Sr2lakat3P.PC, Sr2lakat3P.RI, Sr2lakat3P.RC, Sr2lakat3P.KI, sr2lakat1GP, Sr2lakat1GP.End,
        Sr2lakat1GP.A7, Sr2lakat1GP.A6, Sr2lakat1GP.A5, Sr2lakat1GP.A4, Sr2lakat1GP.A3, Sr2lakat1GP.A2, Sr2lakat1GP.A1]
      have h9 := sr2lakat31_G9 (numR := numR) (numI := numI) (numJ := numJ) (w := w) hCG
        (cNT2.trans (hCn N es hN0' hdom))
      rw [hG] at h9
      clear * - h9 cNT2
      omega
    case hRE =>
      intro μ'' E C h
      exact sr2lakat28_hRE inst π _ (Sr2lcRd.ofCsr csr) sr2lcξ0 _ μ'' E C L.nb
        ((sr2lakat28_edges_iff inst π (Sr2lcRd.ofCsr csr) hR hJ φ φ' hdig' μ'' E C L.nb).1 h)
    case hfin =>
      have hT := hRm nE hnEC
      have hf := sr2lakat30_fin_le (TUP := TUP) (G := G) (Tb := Tb) (POOL := POOL) (nb := L.nb) (numR := numR)
        (numJ := numJ) (nP := nP) (nV := sr2lake3vPS (sr2lagLab φ' π ⟨0, hR⟩ ⟨0, hJ⟩).cR (sr2lakat1NT φ'))
        (nJ := sr2lake3vPS (sr2lagLab φ' π ⟨0, hR⟩ ⟨0, hJ⟩).cJ (sr2lakat1NT φ')) (nE := nE) (cc := cc) φ'
        (T' := Tb) (by clear * - hT; omega)
      show _ ≤ TUP + bnd + sr2lake0Np L
      omega
    case hEb => exact sr2lakat24_hEb hlayOK φ' (hgood hR hJ φ' hpe') ⟨0, hR⟩ ⟨0, hJ⟩
    case hTE =>
      intro lst hnd hs0
      refine sr2lakat30_TE csr hPre.room.lrange _ lst (fin := _)
        (A0 := TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc))
        (F1 := Tb - (22 * (sr2lakat27Cn S L n η N es 0 * Z) + nP + 2 + 45 * sr2lakat27Cn S L n η N es 0))
        (bE := bE) (BND := TUP + bnd) (C := sr2lakat27Cn S L n η N es 0) (Z := Z)
        ((sr2lakat31_lst_len inst π hlayOK hPre.size.1 hPre.size.2.2.1 φ' (hgood hR hJ φ' hpe') lst hnd hs0).trans cEB1)
        h2w c1 c2 c4 c5 c6 ?_ ?_ ?_
      · refine sr2lakat30_fin_le (T' := _) φ' ?_
        have := hRm nE hnEC
        clear * - this; omega
      · have := hRm nE hnEC
        clear * - this hTbE; omega
      · clear * - hle hbE1; omega
    case hTEs =>
      intro lst hnd hs0
      refine le_trans ?_ hspace
      refine sr2lakat30_TE csr hPre.room.lrange _ lst (fin := _)
        (A0 := TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc))
        (F1 := Tb - (22 * (sr2lakat27Cn S L n η N es 0 * Z) + nP + 2 + 45 * sr2lakat27Cn S L n η N es 0))
        (bE := bE) (BND := TUP + bnd) (C := sr2lakat27Cn S L n η N es 0) (Z := Z)
        ((sr2lakat31_lst_len inst π hlayOK hPre.size.1 hPre.size.2.2.1 φ' (hgood hR hJ φ' hpe') lst hnd hs0).trans cEB1)
        h2w c1 c2 c4 c5 c6 ?_ ?_ ?_
      · refine sr2lakat30_fin_le (T' := _) φ' ?_
        have := hRm nE hnEC
        clear * - this; omega
      · have := hRm nE hnEC
        clear * - this hTbE; omega
      · clear * - hle hbE1; omega
    case hTC =>
      intro lst hnd hs0
      exact sr2lakat30_TC csr hPre.room.lrange _ lst
        (sr2lakat31_lst_len inst π hlayOK hPre.size.1 hPre.size.2.2.1 φ' (hgood hR hJ φ' hpe') lst hnd hs0)
        hPre.ord.2 (sr2lakat14_mc_log hk hL n hset hF hbig hη hηm (Nat.one_le_two_pow.trans hl0) hdom)
        hPre.pool.2.2.2.2.2.1 hcnt
    case hEw =>
      intro lst hnd hs0 q hq f hf
      exact sr2lakat30_Ew π _ _ hlab (fun _ _ => rfl) lst hs0 hWd
        (sr2lakat31_w5 cR1) (sr2lakat31_w5 cJ1) (sr2lakat31_w5 cP1) (sr2lakat31_w5m cR1 cP1) (sr2lakat31_w5 c4) q hq f hf

end APSPResearch.Modular.SharedRows

end
end

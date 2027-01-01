module

public import Submission.M11
public import Submission.M128
public import Submission.M13
public import Submission.M132
public import Submission.M133
public import Submission.M134
public import Submission.M139
public import Submission.M140
public import Submission.M142
public import Submission.M147
public import Submission.M165
public import Submission.M169
public import Submission.M172
public import Submission.M195
public import Submission.M196
public import Submission.M201
public meta import Submission.M3
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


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
# Shared-rows 2.8532298: phase greedy, the whole driver (`ModSr2LayCoreRamPhaseRun`)

`sr2lcpRun_ends`: the driver `sr2lcpDrvBody` (prefix, table passes, class loop) writes phases that
are `Sr2lcPhaseGood` at `2 · #classes · (w + 1)` tests, from the raw memory facts of the frame and
the edge table, in time `sr2lcpRunTime`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The class weights: `W[k] · KT[k] ≤ D = 2^L`, and `D ≤ 2 W[k] KT[k]` when `KT[k] > 0`. -/
theorem sr2lcp_wt_ok (kt : ℕ → ℕ) (NK kk : ℕ) (hk : kk < NK) :
    2 ^ (Nat.clog 2 (sr2lcpMax kt NK) - Nat.clog 2 (kt kk)) * kt kk ≤
        2 ^ Nat.clog 2 (sr2lcpMax kt NK) ∧
      (0 < kt kk → 0 < 2 ^ (Nat.clog 2 (sr2lcpMax kt NK) - Nat.clog 2 (kt kk)) ∧
        2 ^ Nat.clog 2 (sr2lcpMax kt NK) ≤
          2 * (2 ^ (Nat.clog 2 (sr2lcpMax kt NK) - Nat.clog 2 (kt kk)) * kt kk)) := by
  set L := Nat.clog 2 (sr2lcpMax kt NK) with hL
  set c := kt kk with hcdef
  set cl := Nat.clog 2 c with hcl
  have hcm : c ≤ sr2lcpMax kt NK := Finset.le_sup (f := kt) (Finset.mem_range.mpr hk)
  have hclL : cl ≤ L := Nat.clog_mono_right 2 hcm
  have hsplit : 2 ^ L = 2 ^ (L - cl) * 2 ^ cl := by rw [← pow_add, Nat.sub_add_cancel hclL]
  have hcp : c ≤ 2 ^ cl := Nat.le_pow_clog (by norm_num) c
  refine ⟨by rw [hsplit]; exact Nat.mul_le_mul_left _ hcp, fun hc0 => ⟨by positivity, ?_⟩⟩
  have h2c : 2 ^ cl ≤ 2 * c := by
    rcases Nat.lt_or_ge 1 c with h1 | h1
    · have hp := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1
      have hpos : 0 < cl := Nat.clog_pos (by norm_num) h1
      have : 2 ^ cl = 2 * 2 ^ (cl - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this]; rw [← hcl] at hp; simp only [Nat.pred_eq_sub_one] at hp; omega
    · have : c = 1 := by omega
      rw [hcl, this]; simp
  rw [hsplit]
  calc 2 ^ (L - cl) * 2 ^ cl ≤ 2 ^ (L - cl) * (2 * c) := Nat.mul_le_mul_left _ h2c
    _ = 2 * (2 ^ (L - cl) * c) := by ring


theorem sr2lcp_lOff_le {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ numR * numJ) :
    csr.lOff a ≤ csr.lOff b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (ih (by omega)).trans (csr.hlOff_mono n (by omega))

theorem sr2lcp_hist_lt {numR numJ w : ℕ} (v : Fin numR) (j : Fin numJ) (j₀ x : ℕ) (hj : j₀ ≤ w)
    (hx : x < 2 ^ w) :
    ((v.val * numJ + j.val) * (w + 1) + j₀) * 2 ^ w + x < numR * numJ * (w + 1) * 2 ^ w := by
  have h1 : v.val * numJ + j.val + 1 ≤ numR * numJ := by
    have := Nat.mul_le_mul_right numJ (show v.val + 1 ≤ numR from v.isLt)
    have := j.isLt; rw [add_mul, one_mul] at *; omega
  have h2 : (v.val * numJ + j.val) * (w + 1) + j₀ + 1 ≤ numR * numJ * (w + 1) := by
    have := Nat.mul_le_mul_right (w + 1) h1
    rw [add_mul, one_mul] at this; omega
  have h3 := Nat.mul_le_mul_right (2 ^ w) h2
  rw [add_mul, one_mul] at h3; omega

theorem sr2lcp_wtf_le {nP numR numJ : ℕ} (etup : Sr2lcEdge numR numJ nP → ℕ)
    (cls : List (ℕ × List ℕ)) (wκ : ℕ × List ℕ → ℕ) (D : ℕ) (hw : ∀ κ, wκ κ ≤ D)
    (x : Sr2lcEdge numR numJ nP) : sr2lcpWt etup cls wκ x ≤ D := by
  unfold sr2lcpWt
  cases cls[etup x]? with
  | none => simp
  | some κ => simpa using hw κ

/-- Time of the whole driver. -/
def sr2lcpRunTime (nb w E nCls NK L Gt : ℕ) : ℕ :=
  sr2lcpPreTime nb w E + sr2lcpMidTime nb NK nCls E L + Gt + 40

set_option maxHeartbeats 16000000 in
theorem sr2lcpRun_ends {menu : List (List IncFactor × ℕ)} {numR numI numJ w nP : ℕ}
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP} (hF : Sr2lcFrameOK menu inst π F)
    {lim : Limits} {P : Program} {dp iG iPE iF iRed iDM iA iW iR iK : ℕ}
    {N POOL SLOTS OUT EDG CLS HB BASE np Smax PCL nb : ℕ}
    (etup : Sr2lcEdge numR numJ nP → ℕ) (cls : List (ℕ × List ℕ))
    (lst : List (Sr2lcEdge numR numJ nP))
    (hPG : P[iG]? = some (sr2lcpGBody iPE)) (hPPE : P[iPE]? = some sr2lcpPEBody)
    (hPF : P[iF]? = some sr2lcpFillBody) (hPRed : P[iRed]? = some (sr2lcpRedBody iDM))
    (hPDM : P[iDM]? = some srDivModTabBody) (hPA : P[iA]? = some (sr2lcpAccBody iK))
    (hPW : P[iW]? = some sr2lcpWtBody) (hPR : P[iR]? = some (sr2lcpRecBody iK))
    (hPK : P[iK]? = some sr2lcpKeyBody)
    (hbase : Sr2lcmBase csr lim π POOL BASE)
    (hO9 : μ (OUT + 9) = (F.nCls : ℤ)) (hO10 : μ (OUT + 10) = (PCL : ℤ)) (hOB : OUT + 10 < BASE)
    (hpcl : ∀ (vr : Fin numR) (a : Fin nP),
      μ (PCL + vr.val * nP + a.val) = ((F.cls (vr, a)).val : ℤ) ∧ PCL + vr.val * nP + a.val < BASE)
    (hnd : lst.Nodup) (hset : lst.toFinset = sr2lcEdges inst π F)
    (hE : μ EDG = (lst.length : ℤ))
    (hEq : ∀ q (hq : q < lst.length),
      μ (EDG + 1 + 5 * q) = ((lst[q]).1.val : ℤ) ∧
      μ (EDG + 1 + 5 * q + 1) = ((lst[q]).2.1.val : ℤ) ∧
      μ (EDG + 1 + 5 * q + 2) = ((lst[q]).2.2.1.val : ℤ) ∧
      μ (EDG + 1 + 5 * q + 3) = ((lst[q]).2.2.2.val : ℤ) ∧
      μ (EDG + 1 + 5 * q + 4) = (etup lst[q] : ℤ))
    (hC : μ CLS = (cls.length : ℤ))
    (hCq : ∀ τ (hτ : τ < cls.length), μ (CLS + 1 + (1 + nb) * τ) = ((cls[τ]).1 : ℤ) ∧
      (cls[τ]).2.length = nb ∧
      ∀ r (hr : r < (cls[τ]).2.length), μ (CLS + 1 + (1 + nb) * τ + 1 + r) = ((cls[τ]).2[r] : ℤ))
    (bE : EDG + 1 + 5 * lst.length ≤ BASE) (bC : CLS + 1 + (1 + nb) * cls.length ≤ BASE)
    (hHist : Sr2lcmHistAt μ HB inst (Sr2lcRd.ofCsr csr))
    (hHB : HB + numR * numJ * (w + 1) * 2 ^ w ≤ BASE)
    (hcb : ∀ κ ∈ cls, κ.1 < np ∧ ∀ σ ∈ κ.2, σ ≤ Smax)
    (hsp : BASE + F.nCls + 2 ^ w + 6 * lst.length + F.nCls + lst.length + np * (Smax + 2) ^ nb +
      np * (Smax + 2) ^ nb + 3 * 2 ^ w + 3 * (w + 1) * 2 ^ w ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h6w : (6 : ℤ) ≤ lim.word)
    (hBw : ((Smax + 2 : ℕ) : ℤ) ≤ lim.word) (hnbw : (nb : ℤ) ≤ lim.word)
    (hwk : ((np * (Smax + 2) ^ (nb + 1) : ℕ) : ℤ) ≤ lim.word)
    (hQw : ((3 * (w + 1) * 2 ^ (w + 1) : ℕ) : ℤ) ≤ lim.word)
    (hwc : ((∑ x ∈ lst.toFinset, sr2lcpCandE inst (Sr2lcRd.ofCsr csr) x : ℕ) : ℤ) ≤ lim.word)
    (hwD : ((2 ^ sr2lcpLw inst (Sr2lcRd.ofCsr csr) np (Smax + 2) (np * (Smax + 2) ^ nb) etup cls lst
      : ℕ) : ℤ) ≤ lim.word)
    (hTB : ((2 ^ w * ((w + 1) * (2 ^ sr2lcpLw inst (Sr2lcRd.ofCsr csr) np (Smax + 2)
      (np * (Smax + 2) ^ nb) etup cls lst * ∑ x ∈ lst.toFinset,
        sr2lcpCandE inst (Sr2lcRd.ofCsr csr) x)) : ℕ) : ℤ) ≤ lim.word)
    (hpw : ((2 ^ sr2lcpLw inst (Sr2lcRd.ofCsr csr) np (Smax + 2) (np * (Smax + 2) ^ nb) etup cls lst
      * 2 ^ (w + 1) : ℕ) : ℤ) ≤ lim.word)
    (hd : dp + 2 < lim.depth) :
    Ends lim P dp (sr2lcpDrvBody nb iG iF iRed iA iW iR)
      ⟨frame (sr2lcArgs csr N nP POOL SLOTS ++ [(OUT : ℤ), (EDG : ℤ), (CLS : ℤ), (HB : ℤ),
        (BASE : ℤ), (np : ℤ), (Smax : ℤ)]), μ⟩
      (sr2lcpRunTime nb w lst.length F.nCls (np * (Smax + 2) ^ nb)
        (sr2lcpLw inst (Sr2lcRd.ofCsr csr) np (Smax + 2) (np * (Smax + 2) ^ nb) etup cls lst)
        (sr2lcpGTime (2 ^ w) F.nCls
          (sr2lcpBk (sr2lcpRecMx (fun va => (F.cls va).val) π lst) lst.length)
          (fun p => sr2lcpPETime w (sr2lcpQlo csr lst p) (sr2lcpQhi csr lst p)))) fun σ =>
      ∃ ξ : ℕ → ZMod (2 ^ w), Sr2lcPhasesAt σ.mem BASE F.nCls ξ ∧
        Sr2lcPhaseGood inst π F (Sr2lcRd.ofCsr csr) etup cls ξ (2 * cls.dedup.length * (w + 1)) ∧
        ∀ a < BASE, σ.mem a = μ a := by
  classical
  unfold sr2lcpDrvBody sr2lcpRunTime
  have hroom := hbase.room
  have hBsp : BASE ≤ lim.space := by omega
  have hR := hroom.sentinel
  have hlr0 : ∀ p < csr.lOff (numR * numJ),
      0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ) := fun p hp => by
    have := hroom.lrange p hp; push_cast; exact this
  have hinB : ∀ a, sr2stIn csr a → a < BASE := hroom.below
  set NK := np * (Smax + 2) ^ nb with hNKdef
  set E := lst.length with hEdef
  set V := F.nCls with hVdef
  set rd := Sr2lcRd.ofCsr csr with hrd
  set L := sr2lcpLw inst rd np (Smax + 2) NK etup cls lst with hLdef
  set Wv := sr2lcpWv inst rd np (Smax + 2) NK etup cls lst with hWv
  set wκ : ℕ × List ℕ → ℕ := fun κ => Wv (sr2lcpKeyOf np (Smax + 2) κ) with hwκ
  set wtf := sr2lcpWt etup cls wκ with hwtf
  have hsub : ∀ x ∈ lst, x ∈ sr2lcEdges inst π F := fun x hx => by
    rw [← hset]; exact List.mem_toFinset.mpr hx
  have hWvle : ∀ kk, Wv kk ≤ 2 ^ L := fun kk =>
    Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have hwtle : ∀ x, wtf x ≤ 2 ^ L := sr2lcp_wtf_le etup cls wκ _ (fun κ => hWvle _)
  -- the prefix
  have hPre := sr2lcpDrvPre_ends csr (lim := lim) (P := P) (dp := dp) (N := N) (nP := nP)
    (POOL := POOL) (SLOTS := SLOTS) (OUT := OUT) (EDG := EDG) (CLS := CLS) (HB := HB)
    (BASE := BASE) (np := np) (Smax := Smax) (nCls := V) (PCL := PCL) (E := E) nb hPRed hPDM
    hO9 hO10 hE (by omega) (by omega) hsp hsw h6w hBw hnbw hwk hQw hd
  refine sr_next _ hPre (by omega) ?_
  rintro ⟨l1, μ1⟩ ⟨hreg1, hred1, hfr1⟩
  have hlow1 : ∀ a < BASE, μ1 a = μ a := fun a ha => hfr1 a (Or.inl (by omega))
  have hmv1 : ∀ a, sr2stIn csr a → μ1 a = μ a := fun a ha => hlow1 a (hinB a ha)
  set csr1 := sr2nlCsrMove csr hmv1 with hcsr1
  have hEq1 : ∀ q (hq : q < E),
      μ1 (EDG + 1 + 5 * q) = ((lst[q]).1.val : ℤ) ∧
      μ1 (EDG + 1 + 5 * q + 1) = ((lst[q]).2.1.val : ℤ) ∧
      μ1 (EDG + 1 + 5 * q + 2) = ((lst[q]).2.2.1.val : ℤ) ∧
      μ1 (EDG + 1 + 5 * q + 3) = ((lst[q]).2.2.2.val : ℤ) ∧
      μ1 (EDG + 1 + 5 * q + 4) = (etup lst[q] : ℤ) := fun q hq => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := hEq q hq
    exact ⟨by rw [hlow1 _ (by omega)]; exact e1, by rw [hlow1 _ (by omega)]; exact e2,
      by rw [hlow1 _ (by omega)]; exact e3, by rw [hlow1 _ (by omega)]; exact e4,
      by rw [hlow1 _ (by omega)]; exact e5⟩
  have hCq1 : ∀ τ (hτ : τ < cls.length), μ1 (CLS + 1 + (1 + nb) * τ) = ((cls[τ]).1 : ℤ) ∧
      (cls[τ]).2.length = nb ∧ ∀ r (hr : r < (cls[τ]).2.length),
        μ1 (CLS + 1 + (1 + nb) * τ + 1 + r) = ((cls[τ]).2[r] : ℤ) := fun τ hτ => by
    obtain ⟨c1, c2, c3⟩ := hCq τ hτ
    have hb := Nat.mul_le_mul_left (1 + nb) (show τ + 1 ≤ cls.length by omega)
    rw [mul_add, mul_one] at hb
    refine ⟨by rw [hlow1 _ (by omega)]; exact c1, c2, fun r hr => ?_⟩
    rw [hlow1 _ (by omega)]; exact c3 r hr
  have hcb' : ∀ κ ∈ cls, κ.1 < np ∧ ∀ s ∈ κ.2, s < Smax + 2 := fun κ hκ =>
    ⟨(hcb κ hκ).1, fun s hs => by have := (hcb κ hκ).2 s hs; omega⟩
  have hlen : ∀ κ ∈ cls, κ.2.length = nb := fun κ hκ => by
    obtain ⟨τ, hτ, rfl⟩ := List.mem_iff_getElem.mp hκ
    exact (hCq τ hτ).2.1
  have hMid := sr2lcpMid_ends csr1 (lim := lim) (P := P) (dp := dp) (POOL := POOL) (HB := HB)
    (EDG := EDG) (CLS := CLS) (np := np) etup cls lst
    (fun va => (F.cls va).val) π hPF hPA hPW hPR hPK hreg1
    (by simp [frame, sr2lcArgs, sr2stCsrArgs]) (by simp [frame, sr2lcArgs, sr2stCsrArgs, csr1, sr2nlCsrMove])
    (by simp [frame, sr2lcArgs, sr2stCsrArgs, csr1, sr2nlCsrMove])
    (by simp [frame, sr2lcArgs, sr2stCsrArgs]) (by simp [frame, sr2lcArgs, sr2stCsrArgs])
    (by simp [frame, sr2lcArgs, sr2stCsrArgs]) (by simp [frame, sr2lcArgs, sr2stCsrArgs])
    (by simp [frame, sr2lcArgs, sr2stCsrArgs]) (by simp [frame, sr2lcArgs, sr2stCsrArgs])
    rfl rfl rfl rfl rfl rfl
    (by rw [hlow1 _ (by omega)]; exact hE) hEq1 (by rw [hlow1 _ (by omega)]; exact hC) hCq1 hcb'
    (by omega)
    (fun vr a => ⟨by rw [hlow1 _ (hpcl vr a).2]; exact (hpcl vr a).1, by have := (hpcl vr a).2; omega⟩)
    (fun x _ => ⟨(F.cls _).isLt, (F.cls _).isLt⟩)
    (fun j => by rw [hlow1 _ (by have := j.isLt; have := hbase.pool_below; omega)]; exact hbase.pool j)
    (fun p hp => by
      have hin : sr2stIn csr (csr.L_VAL + p) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by have : p < csr.lOff (numR * numJ) := hp; omega⟩))))
      rw [show csr1.L_VAL = csr.L_VAL from rfl, hlow1 _ (hinB _ hin)]; exact hlr0 p hp)
    hnd (by omega) (by omega) (by have := hbase.pool_below; omega)
    (fun a ha => by have := hinB a ha; omega) (by omega)
    (by
      unfold sr2lcpWQr; split_ifs
      · have : numR * numJ * ((w + 1) * 2 ^ w) = numR * numJ * (w + 1) * 2 ^ w := by ring
        omega
      · simp; omega)
    (by
      rcases Nat.eq_zero_or_pos (csr.eOff numR) with h0 | h0
      · show csr.eOff numR ≤ lim.space; omega
      · have := hinB (csr.E_I + (csr.eOff numR - 1)) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        show csr.eOff numR ≤ lim.space; omega)
    (by show csr.lOff (numR * numJ) ≤ lim.space; omega)
    hsw h6w hnbw hwk hwc hwD hd
  refine sr_next (sr2lcpMidTime nb NK V E L) hMid (by simp only [hLdef, hVdef]; omega) ?_
  rintro ⟨l2, μ2⟩ ⟨hreg2, hrec, hll, hfr2⟩
  have hlow2 : ∀ a < BASE, μ2 a = μ a := fun a ha =>
    (hfr2 a (Or.inl (by omega))).trans (hlow1 a ha)
  have hmv2 : ∀ a, sr2stIn csr a → μ2 a = μ a := fun a ha => hlow2 a (hinB a ha)
  set csr2 := sr2nlCsrMove csr hmv2 with hcsr2
  set edges := sr2lcpEdges hF rd wtf lst hsub with hedges
  set bk := sr2lcpBk (sr2lcpRecMx (fun va => (F.cls va).val) π lst) E with hbk
  have hbkOK : Sr2lcpBuckets μ2 (BASE + V + 2 ^ w + 6 * E) (BASE + V + 2 ^ w + 6 * E + V)
      edges bk := by
    intro c hc
    refine ⟨hll c hc, sr2lcpBk_nodup _ _ _, fun p => ?_⟩
    rw [sr2lcpBk_mem]
    constructor
    · rintro ⟨hp, hf⟩
      refine ⟨hp, Fin.ext ?_⟩
      rw [Fin.coe_max]
      simp only [sr2lcpRecMx] at hf
      rw [dif_pos (show p < lst.length from hp)] at hf
      exact hf
    · rintro ⟨hp, hf⟩
      refine ⟨hp, ?_⟩
      have := congrArg Fin.val hf
      rw [Fin.coe_max] at this
      simp only [sr2lcpRecMx]
      rw [dif_pos (show p < lst.length from hp)]
      exact this
  have hEA : Sr2lcpEA μ2 (BASE + V + 2 ^ w) edges (sr2lcpQlo csr lst) (sr2lcpQhi csr lst)
      (sr2lcpHBr (w := w) HB lst) (sr2lcpWtE wtf lst) := by
    intro p hp
    obtain ⟨r0, r1, r2, r3, r4, r5⟩ := hrec p hp
    have hE0 : 0 < E := by omega
    refine ⟨r0, r1, ?_, ?_, ?_, ?_⟩
    · refine r2.trans ?_; simp only [sr2lcpQlo, dif_pos (show p < lst.length from hp)]; rfl
    · refine r3.trans ?_; simp only [sr2lcpQhi, dif_pos (show p < lst.length from hp)]; rfl
    · refine r4.trans ?_
      simp only [sr2lcpHBr, dif_pos (show p < lst.length from hp), sr2lcpWQr,
        if_pos hE0]
      congr 2; ring
    · refine r5.trans ?_; simp only [sr2lcpWtE, dif_pos (show p < lst.length from hp)]; rfl
  have htab : (phaseTableSum edges : ℤ) ≤ lim.word := by
    rw [hedges, sr2lcp_tab_eq hF rd wtf lst hnd hset hsub]
    refine le_trans ?_ hTB
    have h1 : ∑ x ∈ sr2lcEdges inst π F, wtf x * sr2lcpCandE inst rd x ≤
        2 ^ L * ∑ x ∈ lst.toFinset, sr2lcpCandE inst rd x := by
      rw [← hset, Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => Nat.mul_le_mul_right _ (hwtle x)
    exact_mod_cast Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
  have hPE : Sr2lcpPESpec lim P iPE edges (sr2lcpWr w E) (BASE + V) (BASE + V + 2 ^ w + 6 * E +
      V + E + NK + NK + 3 * 2 ^ w) csr.L_VAL (sr2lcpQlo csr lst) (sr2lcpQhi csr lst)
      (sr2lcpHBr (w := w) HB lst) (sr2lcpWtE wtf lst)
      (fun p => sr2lcpPETime w (sr2lcpQlo csr lst p) (sr2lcpQhi csr lst p))
      (sr2lcpFrz μ2 BASE V (BASE + V) (2 ^ w)) := by
    by_cases hE0 : 0 < E
    · rw [show sr2lcpWr w E = w from if_pos hE0]
      have hx : lst[0] ∈ sr2lcEdges inst π F := hsub _ (List.getElem_mem hE0)
      have hne := (Finset.mem_filter.mp hx).2.1
      have hcard := sr2lcp_card_L csr hlr0 lst[0].1 lst[0].2.1
      have hidx : lst[0].1.val * numJ + lst[0].2.1.val + 1 ≤ numR * numJ := by
        have h1 := Nat.mul_le_mul_right numJ (show lst[0].1.val + 1 ≤ numR from lst[0].1.isLt)
        have h2 := lst[0].2.1.isLt; rw [add_mul, one_mul] at h1; omega
      have hmono := sr2lcp_lOff_le csr hidx le_rfl
      have hpos := hne.card_pos
      have hL1 : 1 ≤ csr.lOff (numR * numJ) := by omega
      have hLB : csr.L_VAL + csr.lOff (numR * numJ) ≤ BASE := by
        have := hinB (csr.L_VAL + (csr.lOff (numR * numJ) - 1))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))
        omega
      have hHBw : HB + numR * numJ * (w + 1) * 2 ^ w ≤ BASE := hHB
      have hspec := sr2lcp_pe_spec hF csr2 wtf lst hsub (lim := lim) (P := P) (iPE := iPE)
        (PH := BASE) (BUF := BASE + V)
        (RED := BASE + V + 2 ^ w + 6 * E + V + E + NK + NK + 3 * 2 ^ w) (HB := HB) hPPE
        (fun p hp => by
          have hin : sr2stIn csr (csr.L_VAL + p) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨by omega, by have : p < csr.lOff (numR * numJ) := hp; omega⟩))))
          show 0 ≤ μ2 (csr.L_VAL + p) ∧ μ2 (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ)
          rw [hlow2 _ (hinB _ hin)]; exact hlr0 p hp)
        (fun j hj n hn => by
          exact (hfr2 _ (Or.inr (by omega))).trans (hred1 hE0 j hj n hn))
        (fun v j j₀ hj x => by
          have hxv : x.val < 2 ^ w := lt_of_lt_of_le (ZMod.val_lt x)
            (Nat.pow_le_pow_right (by norm_num) hj)
          have := sr2lcp_hist_lt v j j₀ x.val hj hxv
          rw [hlow2 _ (by omega)]; exact hHist v j j₀ hj x)
        (Or.inl (by show csr.L_VAL + csr.lOff (numR * numJ) ≤ BASE; omega))
        (Or.inl (by show csr.L_VAL + csr.lOff (numR * numJ) ≤ BASE + V; omega))
        (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
        (by omega) (by omega) (by omega)
        (by show csr.L_VAL + csr.lOff (numR * numJ) ≤ lim.space; omega) hsw
        (by
          have : ((3 * (w + 1) * 2 ^ w : ℕ) : ℤ) ≤ ((3 * (w + 1) * 2 ^ (w + 1) : ℕ) : ℤ) := by
            exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
          push_cast at this hQw; linarith)
        (fun x _ => le_trans (by exact_mod_cast Nat.mul_le_mul_right _ (hwtle x)) hpw)
      exact hspec
    · intro d p μ' b0 ξo dir hp; omega
  have hEnd := sr2lcpEnd_ends (dp := dp) (iG := iG) (iPE := iPE) (LV := csr.L_VAL) (PH := BASE)
    edges (sr2lcpQlo csr lst) (sr2lcpQhi csr lst) (sr2lcpHBr (w := w) HB lst) (sr2lcpWtE wtf lst)
    (fun p => sr2lcpPETime w (sr2lcpQlo csr lst p) (sr2lcpQhi csr lst p)) bk hPG hreg2
    (by simp [frame, sr2lcArgs, sr2stCsrArgs]) (by simp [frame, sr2lcArgs, sr2stCsrArgs])
    (by simp [frame, sr2lcArgs, sr2stCsrArgs]) hbkOK hEA
    (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inr (by omega))
    (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
    (by omega) (by omega) (by omega) (by omega) (by omega) hsw h6w hPE htab (by omega)
  refine Ends.mono hEnd (by simp only [hLdef, hVdef, hEdef]; omega) ?_
  rintro ⟨l3, μ3⟩ ⟨hph, hfr3⟩
  have : NeZero (2 ^ w) := ⟨by positivity⟩
  refine ⟨sr2lcExt fun c => (((greedyPhase edges c).val : ℕ) : ZMod (2 ^ w)), ?_, ?_, ?_⟩
  · intro c hc
    refine (hph c hc).trans ?_
    simp [sr2lcExt, hc, ZMod.val_natCast, Nat.mod_eq_of_lt (greedyPhase edges ⟨c, hc⟩).isLt]
  · refine sr2lcp_good hF rd etup cls lst hnd hset wκ (2 ^ L) (fun κ hκ => ?_) hsub
      (greedyPhase edges) (greedyPhase_bound edges)
    have hkey := sr2lcp_kt_key (π := π) (F := F) rd etup cls lst hnd hset
      (fun κ hκ => ⟨(hcb' κ hκ).1, (hcb' κ hκ).2, hlen κ hκ⟩) (by omega) κ hκ
    have hlt := sr2lcp_keyOf_lt (hcb' κ hκ).1 (by omega : 1 < Smax + 2) (hcb' κ hκ).2
    rw [hlen κ hκ] at hlt
    rw [← hkey]
    exact sr2lcp_wt_ok _ NK _ hlt
  · intro a ha
    exact (hfr3 a (Or.inl ha) (Or.inl (by omega))).trans (hlow2 a ha)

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
# Shared-rows 2.8532298: phase greedy, located inputs (`ModSr2LayCoreRamPhaseLoc`)

The frame (`Sr2lcFrameLoc`) and the edge and class tables (`Sr2lcEdgesLoc`) are given as
"every memory that agrees on the region holds them". Perturbing one cell to `-1` (no stored value
is negative) shows that the cells read lie inside the region:
* `sr2lcpL_frame`: the class count, the class table address and its cells;
* `sr2lcpL_edges`: the edge list, both tables, and their ends.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lcpL_in {P : (ℕ → ℤ) → Prop} {μ : ℕ → ℤ} {lo hi y : ℕ}
    (h : ∀ μ'' : ℕ → ℤ, (∀ a, lo ≤ a → a < hi → μ'' a = μ a) → P μ'')
    (hn : ¬ P (Function.update μ y (-1))) : lo ≤ y ∧ y < hi := by
  by_contra hc
  exact hn (h _ fun a h1 h2 => Function.update_of_ne (by omega) _ _)

theorem sr2lcpL_len {numR numJ nP : ℕ} {μ : ℕ → ℤ} {OUT FEND : ℕ}
    {menu : List (List IncFactor × ℕ)} {F : Sr2lcFrame numR numJ nP}
    (h : Sr2lcFrameLoc μ OUT FEND menu F) : OUT + 12 ≤ FEND := by
  have := (sr2lcpL_in (y := OUT + 11) h (by
    intro hA
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h11, -⟩ := hA
    rw [Function.update_self] at h11; omega)).2
  omega

theorem sr2lcpL_frame {numR numJ nP : ℕ} {μ : ℕ → ℤ} {OUT FEND : ℕ}
    {menu : List (List IncFactor × ℕ)} {F : Sr2lcFrame numR numJ nP}
    (h : Sr2lcFrameLoc μ OUT FEND menu F) :
    ∃ PCL : ℕ, μ (OUT + 9) = (F.nCls : ℤ) ∧ μ (OUT + 10) = (PCL : ℤ) ∧ OUT + 12 ≤ FEND ∧
      ∀ (v : Fin numR) (a : Fin nP),
        μ (PCL + v.val * nP + a.val) = ((F.cls (v, a)).val : ℤ) ∧ PCL + v.val * nP + a.val < FEND := by
  obtain ⟨ie, BIN, ROW, MID, PHI, PCL, _, _, _, _, _, _, _, _, _, _, h9, h10, _, hcl, -⟩ :=
    h μ fun _ _ _ => rfl
  refine ⟨PCL, h9, h10, sr2lcpL_len h, fun v a => ⟨hcl v a, ?_⟩⟩
  refine (sr2lcpL_in (lo := OUT) h ?_).2
  intro hA
  obtain ⟨_, _, _, _, _, PCL', _, _, _, _, _, _, _, _, _, _, _, h10', _, hcl', -⟩ := hA
  have e1 := hcl' v a
  by_cases hy : PCL + v.val * nP + a.val = OUT + 10
  · rw [← hy, Function.update_self] at h10'; omega
  · rw [Function.update_of_ne (fun h => hy h.symm), h10] at h10'
    have : PCL' = PCL := by omega
    subst this
    rw [Function.update_self] at e1; omega

theorem sr2lcpL_edges {numR numI numJ w nP : ℕ} {μ : ℕ → ℤ} {EDG CLS nb EEND : ℕ}
    {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP}
    {etup : Sr2lcEdge numR numJ nP → ℕ} {cls : List (ℕ × List ℕ)}
    (h : Sr2lcEdgesLoc μ EDG CLS nb EEND inst π F etup cls) :
    ∃ lst : List (Sr2lcEdge numR numJ nP), lst.Nodup ∧ lst.toFinset = sr2lcEdges inst π F ∧
      μ EDG = (lst.length : ℤ) ∧
      (∀ q (hq : q < lst.length),
        μ (EDG + 1 + 5 * q) = ((lst[q]).1.val : ℤ) ∧
        μ (EDG + 1 + 5 * q + 1) = ((lst[q]).2.1.val : ℤ) ∧
        μ (EDG + 1 + 5 * q + 2) = ((lst[q]).2.2.1.val : ℤ) ∧
        μ (EDG + 1 + 5 * q + 3) = ((lst[q]).2.2.2.val : ℤ) ∧
        μ (EDG + 1 + 5 * q + 4) = (etup lst[q] : ℤ)) ∧
      μ CLS = (cls.length : ℤ) ∧
      (∀ τ (hτ : τ < cls.length), μ (CLS + 1 + (1 + nb) * τ) = ((cls[τ]).1 : ℤ) ∧
        (cls[τ]).2.length = nb ∧
        ∀ r (hr : r < (cls[τ]).2.length),
          μ (CLS + 1 + (1 + nb) * τ + 1 + r) = ((cls[τ]).2[r] : ℤ)) ∧
      EDG + 1 + 5 * lst.length ≤ EEND ∧ CLS + 1 + (1 + nb) * cls.length ≤ EEND := by
  obtain ⟨lst, hnd, hset, hE, hEq, hC, hCq⟩ := h μ fun _ _ _ => rfl
  refine ⟨lst, hnd, hset, hE, hEq, hC, hCq, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos lst.length with h0 | h0
    · have := (sr2lcpL_in (y := EDG) h (by
        intro hA
        obtain ⟨l', _, _, hE', -⟩ := hA
        rw [Function.update_self] at hE'; omega)).2
      omega
    · have := (sr2lcpL_in (y := EDG + 1 + 5 * (lst.length - 1) + 4) h (by
        intro hA
        obtain ⟨l', _, _, hE', hEq', -⟩ := hA
        rw [Function.update_of_ne (by omega), hE] at hE'
        have hl : l'.length = lst.length := by omega
        have e1 := (hEq' (lst.length - 1) (by omega)).2.2.2.2
        rw [Function.update_self] at e1; omega)).2
      omega
  · rcases Nat.eq_zero_or_pos cls.length with h0 | h0
    · have := (sr2lcpL_in (y := CLS) h (by
        intro hA
        obtain ⟨_, _, _, _, _, hC', -⟩ := hA
        rw [Function.update_self] at hC'; omega)).2
      rw [h0]; omega
    · have hm : (1 + nb) * cls.length = (1 + nb) * (cls.length - 1) + (1 + nb) := by
        rw [← Nat.mul_add_one]; congr 1; omega
      rcases Nat.eq_zero_or_pos nb with hb | hb
      · have := (sr2lcpL_in (y := CLS + 1 + (1 + nb) * (cls.length - 1)) h (by
          intro hA
          obtain ⟨_, _, _, _, _, _, hCq'⟩ := hA
          have e1 := (hCq' (cls.length - 1) (by omega)).1
          rw [Function.update_self] at e1; omega)).2
        omega
      · have := (sr2lcpL_in (y := CLS + 1 + (1 + nb) * (cls.length - 1) + 1 + (nb - 1)) h (by
          intro hA
          obtain ⟨_, _, _, _, _, _, hCq'⟩ := hA
          obtain ⟨_, hl, e2⟩ := hCq' (cls.length - 1) (by omega)
          have e1 := e2 (nb - 1) (by omega)
          rw [Function.update_self] at e1; omega)).2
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
# W16(a) affine kind RAM, item (Z): the param block with the dyadic exponents (`ModSr2LayAffineKindRamZ`)

Prefix `sr2lake1`. The affine param block of the parts is `sr2lake0Par = sr2lakrvPar ++ sr2lake0Z`
(ModSr2LayAffineKindRamE0Stubs). It is written by the **wrapper**

    _ := parV(N, PB, es…) ; _ := parZ(N, PB + np₀, es…)

where `parV` is the affine param procedure (`sr2lakrxBody`, contract `sr2lakrv_par_meets`) and
`parZ` is a second instance of the generic param procedure (`sr2lnkrqBody`, ModSr2LayNestedKindRamPq)
with the four linear forms `sr2lake1Ss` and the empty machine:
* `z⁺_p = ⌈(Σ_j λ_j (−g_{p,j} + Ee_p)) (ℓ + 1)⌉₊ = ⌈x_p (ℓ + 1)⌉₊` (`Σ λ = 1`), at offset `2p`;
* `z⁻_p = ⌊(Σ_j λ_j (g_{p,j} − Ee_p)) ℓ⌋₊ = ⌊−x_p ℓ⌋₊`, at offset `2p + 1`.

The program is `sr2lake1P … Cs = sr2lakrzP … ([parZ, wrapper] ++ Cs)`, i.e.
`Pl ++ [log2, div, pow2, pow17, parQ, parV, dims, parZ, wrapper] ++ Cs`:
**`iPar = |Pl| + 8`**, `iDm = |Pl| + 6`, consumers from **`|Pl| + 9`** (`sr2lake1_get_cs`).

* `sr2lake1_par`: the `par` field at `parOf = sr2lake0Par`, need `sr2lake1Need`, time `sr2lake1T`.
* `sr2lake1_dims`: the `dims` field (time `40`) at `np = sr2lake0Np L`.
* `sr2lake1_need_poly`: `PolyNeedN` of the need.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. The four linear forms -/

/-- `Ee_p` of the class-`p` exponent. -/
noncomputable def sr2lake1Ee (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (p : ℕ) : ℚ :=
  sr2lbqEe (sr2lbqK L n sr2laktrCm) (sr2laktrG L p) (sr2lakBw L n) (η / sr2lnksDel L)

/-- **`z⁺_p`**: coefficients `−g_{p,j} + Ee_p`, `p = q = 1`, ceiling. -/
noncomputable def sr2lake1Fp (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (p o : ℕ) : Sr2lvkdrLS :=
  ⟨List.ofFn fun j : Fin L.nb => -sr2laktrG L p j + sr2lake1Ee L n η p, 1, 1, true, o⟩

/-- **`z⁻_p`**: coefficients `g_{p,j} − Ee_p`, `p = 1, q = 0`, floor. -/
noncomputable def sr2lake1Fm (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (p o : ℕ) : Sr2lvkdrLS :=
  ⟨List.ofFn fun j : Fin L.nb => sr2laktrG L p j - sr2lake1Ee L n η p, 1, 0, false, o⟩

/-- The four forms at offsets `0, 1, 2, 3`. -/
noncomputable def sr2lake1Ss (L : Sr2LaySpec) (n : ℕ) (η : ℚ) : List Sr2lvkdrLS :=
  [sr2lake1Fp L n η 0 0, sr2lake1Fm L n η 0 1, sr2lake1Fp L n η 1 2, sr2lake1Fm L n η 1 3]

theorem sr2lake1_shape (L : Sr2LaySpec) (n : ℕ) (η : ℚ) :
    Sr2lnkrqShape L.nb 4 (sr2lake1Ss L n η) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [sr2lake1Ss, sr2lake1Fp, sr2lake1Fm]
  · intro s hs
    simp only [sr2lake1Ss, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> simp [sr2lake1Fp, sr2lake1Fm]
  · intro s hs
    simp only [sr2lake1Ss, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> simp [sr2lake1Fp, sr2lake1Fm]
  · intro s hs
    simp only [sr2lake1Ss, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> simp [sr2lake1Fp, sr2lake1Fm]
  · intro s hs
    simp only [sr2lake1Ss, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> simp [sr2lake1Fp, sr2lake1Fm]

/-- The λ-sum of an `ofFn` coefficient list. -/
theorem sr2lake1_qsum {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {N : ℕ}
    {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) {lf : ℕ → ℤ × ℤ}
    (hT : Sr2lnkrpTab L N es lf) (f : Fin L.nb → ℚ) (c : ℚ) :
    sr2lvkdrQSum lf 0 (List.ofFn fun j : Fin L.nb => f j + c) =
      L.mix (es.map (srExchRate N)) f + c := by
  rw [sr2lvkdrQSum_ofFn]
  have hs := hL.lam_sum _ hdom
  unfold Sr2LaySpec.mix
  have e : ∀ j : Fin L.nb, (f j + c) * (lf (0 + (j : ℕ))).1 / (lf (0 + (j : ℕ))).2 =
      L.lam (es.map (srExchRate N)) j * f j + L.lam (es.map (srExchRate N)) j * c := by
    intro j
    rw [Nat.zero_add, (hT j).2, mul_div_assoc]
    ring
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]

theorem sr2lake1_fp_val {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) (n : ℕ)
    (η : ℚ) {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) {lf : ℕ → ℤ × ℤ}
    (hT : Sr2lnkrpTab L N es lf) (p o : ℕ) :
    (sr2lake1Fp L n η p o).val lf (Nat.log2 N) = sr2lake0Zp L n η N es p := by
  rw [Sr2lvkdrLS.val_eq _ (by simp [sr2lake1Fp]) (by simp [sr2lake1Fp]) lf (fun r hr => by
    simp only [sr2lake1Fp, List.length_ofFn] at hr
    exact (hT ⟨r, hr⟩).1)]
  simp only [sr2lake1Fp, ite_true]
  rw [sr2lake1_qsum hL hdom hT (fun j => -sr2laktrG L p j)]
  unfold sr2lake0Zp sr2laktrX sr2lake1Ee
  congr 1
  unfold Sr2LaySpec.mix
  simp only [mul_neg, Finset.sum_neg_distrib, one_mul]

theorem sr2lake1_fm_val {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) (n : ℕ)
    (η : ℚ) {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) {lf : ℕ → ℤ × ℤ}
    (hT : Sr2lnkrpTab L N es lf) (p o : ℕ) :
    (sr2lake1Fm L n η p o).val lf (Nat.log2 N) = sr2lake0Zm L n η N es p := by
  rw [Sr2lvkdrLS.val_eq _ (by simp [sr2lake1Fm]) (by simp [sr2lake1Fm]) lf (fun r hr => by
    simp only [sr2lake1Fm, List.length_ofFn] at hr
    exact (hT ⟨r, hr⟩).1)]
  simp only [sr2lake1Fm, Bool.false_eq_true, ite_false]
  rw [show (List.ofFn fun j : Fin L.nb => sr2laktrG L p j - sr2lake1Ee L n η p) =
      List.ofFn fun j : Fin L.nb => sr2laktrG L p j + -sr2lake1Ee L n η p by
    simp only [sub_eq_add_neg]]
  rw [sr2lake1_qsum hL hdom hT (fun j => sr2laktrG L p j)]
  unfold sr2lake0Zm sr2laktrX sr2lake1Ee
  congr 1
  ring

/-- The Z block: the run of the empty machine at `G0`. -/
noncomputable def sr2lake1ZPar (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) :
    List ℤ :=
  sr2lnkrqPar L 4 (sr2lake1Ss L n η) [] N es

/-- **The Z block is `[z⁺₀, z⁻₀, z⁺₁, z⁻₁]`.** -/
theorem sr2lake1_zpar {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) (n : ℕ)
    (η : ℚ) {N : ℕ} {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) :
    sr2lake1ZPar L n η N es = sr2lake0Z L n η N es := by
  have hs := sr2lake1_shape L n η
  have hT := sr2lakrb_tab L N es
  have hv : ∀ s ∈ sr2lake1Ss L n η, sr2lnkrqG0 L (sr2lake1Ss L n η) N es s.o =
      (s.val (sr2lvkdqLf0 L N es) (Nat.log2 N) : ℤ) := fun s h => by
    have := sr2lvkdrLinMem_mem 0 (sr2lvkdqLf0 L N es) (Nat.log2 N) _ (fun _ => 0) hs.nodup s h
    rw [Nat.zero_add] at this
    exact this
  have h0 := hv _ (show sr2lake1Fp L n η 0 0 ∈ sr2lake1Ss L n η by simp [sr2lake1Ss])
  have h1 := hv _ (show sr2lake1Fm L n η 0 1 ∈ sr2lake1Ss L n η by simp [sr2lake1Ss])
  have h2 := hv _ (show sr2lake1Fp L n η 1 2 ∈ sr2lake1Ss L n η by simp [sr2lake1Ss])
  have h3 := hv _ (show sr2lake1Fm L n η 1 3 ∈ sr2lake1Ss L n η by simp [sr2lake1Ss])
  rw [sr2lake1_fp_val hL n η hdom hT] at h0 h2
  rw [sr2lake1_fm_val hL n η hdom hT] at h1 h3
  simp only [sr2lake1Fp, sr2lake1Fm] at h0 h1 h2 h3
  unfold sr2lake1ZPar sr2lnkrqPar sr2lake0Z
  simp only [List.ofFn_succ, List.ofFn_zero, sr2lkriRun, Fin.val_zero, Fin.val_succ]
  rw [h0, h1, h2, h3]

/-! ## 2. The Z procedure -/

/-- The need of the Z procedure (no machine, so `Veng = 0`). -/
noncomputable def sr2lake1ZNeed (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (KL : ℕ) (needL : List ℕ → Need)
    (ps : List ℕ) : Need :=
  sr2lnkrqNeed 4 L.nb (sr2lake1Ss L n η) KL needL (fun _ => 0) ps

/-- The time of the Z procedure. -/
noncomputable def sr2lake1ZT (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (m CL KL N : ℕ) (es : List ℕ) : ℕ :=
  sr2lnkrqT L 4 (sr2lake1Ss L n η) [] m CL KL N es

/-- The Z body. -/
noncomputable def sr2lake1ZBody (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (m iLam iLog iDiv iPow : ℕ) :
    Stmt :=
  sr2lnkrqBody 4 (sr2lake1Ss L n η) [] m iLam iLog iDiv iPow

theorem sr2lake1_z_meets {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) (n : ℕ)
    (η : ℚ) {m : ℕ} (har : Sr2Arity S m)
    {P : Program} {p iLam iLog iDiv iPow CL KL : ℕ} {needL : List ℕ → Need}
    (hp : P[p]? = some (sr2lake1ZBody L n η m iLam iLog iDiv iPow))
    (hlog : P[iLog]? = some srLog2Body) (hdiv : P[iDiv]? = some srDivNatBody)
    (hpow : P[iPow]? = some paPow2Body)
    (hlam : ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (OUT : ℕ) (μ : ℕ → ℤ),
      es.length = m → S.dom (es.map (srExchRate N)) → (needL [N]).Ok lim OUT dp →
      Meets lim P iLam dp ([(N : ℤ), (OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
        (CL * (Nat.log2 N + es.sum + 2) ^ KL)
        (fun _ μ' => sr2lvkdqLamPost L N KL OUT es μ' ∧ ∀ a < OUT, μ' a = μ a))
    (lim : Limits) (dp N : ℕ) (es : List ℕ) (μ : ℕ → ℤ) (PB : ℕ)
    (hdom : S.dom (es.map (srExchRate N)))
    (hneed : (sr2lake1ZNeed L n η KL needL [N]).Ok lim PB dp) :
    Meets lim P p dp ([(N : ℤ), (PB : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
      (sr2lake1ZT L n η m CL KL N es)
      (fun _ μ' => Seg μ' PB (sr2lake0Z L n η N es) ∧ ∀ a < PB, μ' a = μ a) := by
  have H := sr2lnkrq_par_meets S L (l := []) (sr2lake1_shape L n η) (fun i hi => absurd hi
    (List.not_mem_nil)) har hp hlog hdiv hpow hlam (Veng := fun _ => 0)
    (fun _ _ _ _ _ => trivial) lim dp N es μ PB hdom hneed
  refine H.mono le_rfl fun r μ' h => ⟨?_, h.2⟩
  have e := sr2lake1_zpar hL n η hdom
  unfold sr2lake1ZPar at e
  rw [← e]
  exact h.1

/-! ## 3. The wrapper -/

/-- **The wrapper body** (args `[N, PB] ++ es`): the affine block at `PB`, the exponents at
`PB + np`. -/
def sr2lake1Body (m iV iZ np : ℕ) : Stmt :=
  .call iV ([v 0, v 1] ++ (List.range m).map fun i => v (2 + i)) (m + 2) ;;
    .call iZ ([v 0, v 1 +' k np] ++ (List.range m).map fun i => v (2 + i)) (m + 2)

theorem sr2lake1_cost (m : ℕ) :
    (((List.range m).map fun i => v (2 + i)).map Expr.cost).sum = m := by
  have h : ∀ l : List ℕ, ((l.map fun i => v (2 + i)).map Expr.cost).sum = l.length := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Expr.cost]; omega
  rw [h, List.length_range]

/-- The values of the arguments, at any frame that agrees with `frame ([N, PB] ++ esv)` on the
argument locals. -/
theorem sr2lake1_vals {N PB : ℤ} {esv : List ℤ} {m : ℕ} (hm : esv.length = m) {loc : ℕ → ℤ}
    (hloc : ∀ i < m + 2, loc i = frame ([N, PB] ++ esv) i) (μ : ℕ → ℤ) (c : ℕ) :
    ([v 0, v 1 +' k c] ++ (List.range m).map fun i => v (2 + i)).map (·.val ⟨loc, μ⟩) =
      [N, PB + c] ++ esv := by
  simp only [List.map_append, List.map_cons, List.map_nil, Expr.val, Op.eval]
  rw [hloc 0 (by omega), hloc 1 (by omega)]
  congr 1
  apply List.ext_getElem
  · simp [hm]
  · intro i h1 h2
    simp only [List.map_map, List.getElem_map, List.getElem_range, Function.comp, Expr.val]
    have hi : i < m := by simpa using h1
    rw [hloc (2 + i) (by omega)]
    simp only [frame, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp), show 2 + i - [N, PB].length = i by simp only [List.length_cons, List.length_nil]; omega,
      List.getElem?_eq_getElem (by omega)]
    rfl

theorem sr2lake1_vals0 {N PB : ℤ} {esv : List ℤ} {m : ℕ} (hm : esv.length = m) {loc : ℕ → ℤ}
    (hloc : ∀ i < m + 2, loc i = frame ([N, PB] ++ esv) i) (μ : ℕ → ℤ) :
    ([v 0, v 1] ++ (List.range m).map fun i => v (2 + i)).map (·.val ⟨loc, μ⟩) =
      [N, PB] ++ esv := by
  have := sr2lake1_vals hm hloc μ 0
  simp only [List.map_append, List.map_cons, List.map_nil, Expr.val, Op.eval, Nat.cast_zero,
    add_zero] at this ⊢
  exact this

/-- **The wrapper meets** the param contract of the concatenated block. -/
theorem sr2lake1_wrap_meets {lim : Limits} {P : Program} {p iV iZ dp m np : ℕ}
    (hp : P[p]? = some (sr2lake1Body m iV iZ np))
    {N PB : ℕ} {es : List ℕ} (hm : es.length = m) {μ : ℕ → ℤ} {TV TZ : ℕ} {blk zb : List ℤ}
    (hlen : blk.length = np)
    (hV : Meets lim P iV (dp + 1) ([(N : ℤ), (PB : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ TV
      (fun _ μ' => Seg μ' PB blk ∧ ∀ a < PB, μ' a = μ a))
    (hZ : ∀ μ₁ : ℕ → ℤ, Meets lim P iZ (dp + 1)
      ([(N : ℤ), ((PB + np : ℕ) : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ₁ TZ
      (fun _ μ' => Seg μ' (PB + np) zb ∧ ∀ a < PB + np, μ' a = μ₁ a))
    (hsp : PB + np ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : dp < lim.depth) :
    Meets lim P p dp ([(N : ℤ), (PB : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
      (TV + TZ + 2 * m + 10)
      (fun _ μ' => Seg μ' PB (blk ++ zb) ∧ ∀ a < PB, μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lake1Body
  have hmv : (es.map (fun e : ℕ => (e : ℤ))).length = m := by simp [hm]
  refine Ends.callThen hV (fun r μ₁ hR => ?_) ⟨fun e he => by
      simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at he
      rcases he with ((rfl | rfl) | ⟨_, _, rfl⟩) <;> trivial,
      sr2lake1_vals0 hmv (fun i _ => rfl) μ⟩ hd ?_
  · obtain ⟨hseg, hkeep⟩ := hR
    have hloc : ∀ i < m + 2, Function.update (frame ([(N : ℤ), (PB : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)))) (m + 2) r i =
        frame ([(N : ℤ), (PB : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) i := fun i hi =>
      Function.update_of_ne (by omega) _ _
    have hPBw : |((PB : ℤ) + (np : ℤ))| ≤ lim.word := by
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (by exact_mod_cast hsp) hsw
    refine Ends.callLast (hZ μ₁) (fun r' μ₂ hR' => ?_) ⟨fun e he => ?_, ?_⟩ hd ?_
    · obtain ⟨hz, hk2⟩ := hR'
      refine ⟨fun i hi => ?_, fun a ha => (hk2 a (by omega)).trans (hkeep a ha)⟩
      show μ₂ (PB + i) = (blk ++ zb)[i]
      rw [List.length_append] at hi
      by_cases h : i < blk.length
      · rw [hk2 _ (by omega), hseg i h, List.getElem_append_left h]
      · rw [List.getElem_append_right (by omega)]
        have := hz (i - blk.length) (by omega)
        rw [show PB + np + (i - blk.length) = PB + i by omega] at this
        rw [this]
    · simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at he
      rcases he with ((rfl | rfl) | ⟨_, _, rfl⟩)
      · trivial
      · refine ⟨trivial, ?_, ?_⟩
        · show ((np : ℕ) : ℤ) ≤ lim.word
          exact le_trans (by exact_mod_cast (show np ≤ lim.space by omega)) hsw
        · simp only [Expr.val, Op.eval, Function.update_of_ne (show 1 ≠ m + 2 by omega)]
          simpa [frame] using hPBw
      · trivial
    · rw [sr2lake1_vals hmv hloc μ₁ np]
      push_cast; rfl
    · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, Expr.cost, sr2lake1_cost]
      omega
  · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, Expr.cost, sr2lake1_cost]
    omega

/-! ## 4. The program, the `par` and `dims` fields -/

/-- The two extra procedures after the tail of `sr2lakrzP`: the Z procedure (`|Pl| + 7`) and the
wrapper (`|Pl| + 8`). -/
noncomputable def sr2lake1Ex (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (m il nl : ℕ) : Program :=
  [sr2lake1ZBody L n η m il nl (nl + 1) (nl + 2),
    sr2lake1Body m (nl + 5) (nl + 7) (sr2lakrmNp L.nb)]

/-- **The program of the parts**: `Pl ++ [log2, div, pow2, pow17, parQ, parV, dims, parZ,
wrapper] ++ Cs`. -/
noncomputable def sr2lake1P (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (m : ℕ) (Pl : Program) (il : ℕ)
    (Cs : Program) : Program :=
  sr2lakrzP L n η m Pl il (sr2lake1Ex L n η m il Pl.length ++ Cs)

theorem sr2lake1_get_cs (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (m : ℕ) (Pl : Program) (il : ℕ)
    (Cs R : Program) (i : ℕ) (hi : i < Cs.length) :
    (sr2lake1P L n η m Pl il Cs ++ R)[Pl.length + 9 + i]? = Cs[i]? := by
  unfold sr2lake1P
  rw [show Pl.length + 9 + i = Pl.length + 7 + (2 + i) by omega,
    sr2lakrz_get_cs L n η m Pl il _ R (2 + i) (by simp [sr2lake1Ex]; omega)]
  rw [show 2 + i = i + 2 by omega]
  rfl

/-- The need of the wrapper. -/
noncomputable def sr2lake1Need (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (KL : ℕ) (needL : List ℕ → Need)
    (ps : List ℕ) : Need :=
  ⟨(sr2lakrvNeed L n η KL needL ps).word + (sr2lake1ZNeed L n η KL needL ps).word,
    sr2lakrmNp L.nb + (sr2lakrvNeed L n η KL needL ps).cells +
      (sr2lake1ZNeed L n η KL needL ps).cells,
    (sr2lakrvNeed L n η KL needL ps).depth + (sr2lake1ZNeed L n η KL needL ps).depth + 1⟩

/-- The time of the wrapper. -/
noncomputable def sr2lake1T (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (m CL KL N : ℕ) (es : List ℕ) : ℕ :=
  sr2lakrvT L n η m CL KL N es + sr2lake1ZT L n η m CL KL N es + 2 * m + 10

/-- **The `par` field** at `parOf = sr2lake0Par`, `iPar = |Pl| + 8`. -/
theorem sr2lake1_par {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) {η : ℚ} (hη : 0 < η) {m : ℕ} (har : Sr2Arity S m)
    {Pl : Program} {il CL KL : ℕ} {needL : List ℕ → Need}
    (hlam : Sr2lakrzLam S L m Pl il CL KL needL) (Cs R : Program) (lim : Limits) (dp N : ℕ)
    (es : List ℕ) (μ : ℕ → ℤ) (PB : ℕ) (hdom : S.dom (es.map (srExchRate N)))
    (hneed : (sr2lake1Need L n η KL needL [N]).Ok lim PB dp) :
    Meets lim (sr2lake1P L n η m Pl il Cs ++ R) (Pl.length + 8) dp
      ([(N : ℤ), (PB : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
      (sr2lake1T L n η m CL KL N es)
      (fun _ μ' => Seg μ' PB (sr2lake0Par L n η N es) ∧ ∀ a < PB, μ' a = μ a) := by
  unfold sr2lake1P
  have hm : es.length = m := by simpa using har _ hdom
  have g := sr2lakrz_get_cs L n η m Pl il (sr2lake1Ex L n η m il Pl.length ++ Cs) R
  have g0 : (sr2lakrzP L n η m Pl il (sr2lake1Ex L n η m il Pl.length ++ Cs) ++ R)[Pl.length + 7]? =
      some (sr2lake1ZBody L n η m il Pl.length (Pl.length + 1) (Pl.length + 2)) := by
    have := g 0 (by simp [sr2lake1Ex]); exact this
  have g1 : (sr2lakrzP L n η m Pl il (sr2lake1Ex L n η m il Pl.length ++ Cs) ++ R)[Pl.length + 8]? =
      some (sr2lake1Body m (Pl.length + 5) (Pl.length + 7) (sr2lakrmNp L.nb)) := by
    have := g 1 (by simp [sr2lake1Ex]); exact this
  have gt := sr2lakrz_get L n η m Pl il (sr2lake1Ex L n η m il Pl.length ++ Cs) R
  have hw := hneed.word
  have hc := hneed.cells
  have hsw := hneed.space
  have hdp := hneed.depth
  simp only [sr2lake1Need] at hw hc hdp
  have hV := sr2lakrz_par hk hL n hη har hlam (sr2lake1Ex L n η m il Pl.length ++ Cs) R lim
    (dp + 1) N es μ PB hdom
    ⟨le_trans (by push_cast; omega) hw, by omega, hsw, by omega⟩
  have hlamP : ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (OUT : ℕ) (μ : ℕ → ℤ),
      es.length = m → S.dom (es.map (srExchRate N)) → (needL [N]).Ok lim OUT dp →
      Meets lim (sr2lakrzP L n η m Pl il (sr2lake1Ex L n η m il Pl.length ++ Cs) ++ R) il dp
        ([(N : ℤ), (OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
        (CL * (Nat.log2 N + es.sum + 2) ^ KL)
        (fun _ μ' => sr2lvkdqLamPost L N KL OUT es μ' ∧ ∀ a < OUT, μ' a = μ a) := by
    intro lim dp N es OUT μ hm hdom hok
    have := hlam (sr2lakrzTail L n η m il Pl.length ++ (sr2lake1Ex L n η m il Pl.length ++ Cs) ++
      R) lim dp N es OUT μ hm hdom hok
    have e : sr2lakrzP L n η m Pl il (sr2lake1Ex L n η m il Pl.length ++ Cs) ++ R =
        Pl ++ (sr2lakrzTail L n η m il Pl.length ++ (sr2lake1Ex L n η m il Pl.length ++ Cs) ++
          R) := by
      simp [sr2lakrzP]
    rw [e]
    exact this
  have hZ : ∀ μ₁ : ℕ → ℤ, Meets lim (sr2lakrzP L n η m Pl il (sr2lake1Ex L n η m il Pl.length ++ Cs) ++ R) (Pl.length + 7) (dp + 1)
      ([(N : ℤ), ((PB + sr2lakrmNp L.nb : ℕ) : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ₁
      (sr2lake1ZT L n η m CL KL N es)
      (fun _ μ' => Seg μ' (PB + sr2lakrmNp L.nb) (sr2lake0Z L n η N es) ∧
        ∀ a < PB + sr2lakrmNp L.nb, μ' a = μ₁ a) := fun μ₁ =>
    sr2lake1_z_meets hL n η har (iLog := Pl.length) (iDiv := Pl.length + 1)
      (iPow := Pl.length + 2) g0
      (by have := gt 0 (by norm_num); rw [Nat.add_zero] at this; rw [this]; rfl)
      (by rw [gt 1 (by norm_num)]; rfl) (by rw [gt 2 (by norm_num)]; rfl) hlamP lim (dp + 1) N es
      μ₁ (PB + sr2lakrmNp L.nb) hdom
      ⟨le_trans (by push_cast; omega) hw, by omega, hsw, by omega⟩
  exact sr2lake1_wrap_meets g1 hm (sr2lakrv_par_length L n η N es) hV hZ (by omega) hsw
    (by omega)

theorem sr2lake1_seg_left {μ : ℕ → ℤ} {a : ℕ} {l₁ l₂ : List ℤ} (h : Seg μ a (l₁ ++ l₂)) :
    Seg μ a l₁ := fun i hi => by
  have := h i (by rw [List.length_append]; omega)
  rwa [List.getElem_append_left hi] at this

/-- **The `dims` field** at `np = sr2lake0Np L` (the consumer at `|Pl| + 6`). -/
theorem sr2lake1_dims {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) (Dn : ℚ → ℕ → List ℕ → ℕ) (T : Sr2lakTestsT L n)
    {η : ℚ} (hη : 0 < η) {m : ℕ} (har : Sr2Arity S m) (Pl : Program) (il : ℕ) (Cs R : Program)
    (bnd : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (hbnd : ∀ N numR numI numJ w, 4 ≤ bnd N numR numI numJ w)
    (needC : List ℕ → Need)
    (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (POOL SLOTS OUT : ℕ)
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUT)
    (hseg : Seg μ (OUT + bnd N numR numI numJ w) (sr2lake0Par L n η N es))
    (hneed : (needC (sr2lkrwPs N numR numI numJ w)).Ok lim
      (OUT + bnd N numR numI numJ w + sr2lake0Np L) dp) :
    Meets lim (sr2lake1P L n η m Pl il Cs ++ R) (Pl.length + 6) dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ)) ++
        [((OUT + bnd N numR numI numJ w : ℕ) : ℤ)]) μ 40
      (fun _ μ' =>
        μ' OUT = ((sr2lakFam (sr2lagGeoMap (sr2lakRecipeOf S L n Dn T)) η N es inst π
          (Sr2lcRd.ofCsr csr)).nd : ℤ) ∧
        μ' (OUT + 1) = ((sr2lakFam (sr2lagGeoMap (sr2lakRecipeOf S L n Dn T)) η N es inst π
          (Sr2lcRd.ofCsr csr)).rad : ℤ) ∧
        μ' (OUT + 2) = ((sr2lakFam (sr2lagGeoMap (sr2lakRecipeOf S L n Dn T)) η N es inst π
          (Sr2lcRd.ofCsr csr)).si : ℤ) ∧
        μ' (OUT + 3) = ((sr2lakFam (sr2lagGeoMap (sr2lakRecipeOf S L n Dn T)) η N es inst π
          (Sr2lcRd.ofCsr csr)).nPv : ℤ) ∧
        ∀ a < OUT, μ' a = μ a) :=
  sr2lakrz_dims hk hL n Dn T hη har Pl il _ R bnd hbnd needC lim dp N es numR numI numJ w nP
    inst μ csr π POOL SLOTS OUT hpre (sr2lake1_seg_left hseg)
    (hneed.mono le_rfl (by unfold sr2lake0Np; omega) le_rfl)

/-! ## 5. The need is polynomial -/

theorem sr2lake1_zneed_poly (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (KL : ℕ) {needL : List ℕ → Need}
    (hpl : PolyNeedN needL) : PolyNeedN (sr2lake1ZNeed L n η KL needL) := by
  have hs := sr2lake1_shape L n η
  obtain ⟨pw, pc, pd⟩ := sr2lakrv_pb_of_poly hpl
  set ss := sr2lake1Ss L n η
  set Cw := (ss.map fun s => 4 * (sr2lvkdrAbs s.as + 1) * (s.pa + s.qa + s.Dd + 1)).sum
  have hU : Sr2lakrvPB fun N => sr2lvkdqU KL N := by
    refine sr2lakrv_pb_mono (sr2lakrv_pb_pow (sr2lakrv_pb_mul (sr2lakrv_pb_const 2)
      sr2lakrv_pb_id) (KL + 1)) fun N => ?_
    unfold sr2lvkdqU
    exact Nat.pow_le_pow_left (by omega) _
  have hWl : Sr2lakrvPB fun N => sr2lnkrqWl ss (sr2lvkdqU KL N) :=
    sr2lakrv_pb_mono (sr2lakrv_pb_mul (sr2lakrv_pb_const Cw) (sr2lakrv_pb_pow hU (L.nb + 1)))
      fun N => sr2lakrv_wl_le ss L.nb hs.len (Nat.one_le_pow _ _ (by omega))
  refine sr2lakrv_polyNeedN (f := fun N => sr2lake1ZNeed L n η KL needL [N]) (fun ps => rfl) ?_ ?_
    ?_
  · exact sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add pw hWl)
      (sr2lakrv_pb_const 0)) (sr2lakrv_pb_mul (sr2lakrv_pb_const 2)
        (sr2lakrv_pb_mono (f := fun N => N) sr2lakrv_pb_id fun N => by omega)))
      (sr2lakrv_pb_const 2)
  · exact sr2lakrv_pb_add (sr2lakrv_pb_const _) pc
  · exact sr2lakrv_pb_add pd (sr2lakrv_pb_const 1)

/-- **The need of the wrapper is polynomial.** -/
theorem sr2lake1_need_poly {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) {η : ℚ} (hη : 0 ≤ η) (KL : ℕ) {needL : List ℕ → Need}
    (hpl : PolyNeedN needL) : PolyNeedN (sr2lake1Need L n η KL needL) := by
  obtain ⟨v1, c1, d1⟩ := sr2lakrv_pb_of_poly (sr2lakrv_need_poly hk hL n hη KL hpl)
  obtain ⟨v2, c2, d2⟩ := sr2lakrv_pb_of_poly (sr2lake1_zneed_poly L n η KL hpl)
  refine sr2lakrv_polyNeedN (f := fun N => sr2lake1Need L n η KL needL [N]) (fun ps => rfl)
    (sr2lakrv_pb_add v1 v2) (sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_const _) c1) c2)
    (sr2lakrv_pb_add (sr2lakrv_pb_add d1 d2) (sr2lakrv_pb_const 1))

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2lake2`. The final assembly of `sr2lakd_ram` (ModSr2LayAffineKindRamAsm) builds one
`Sr2lkrwParts` per `η > 0` from
* the param procedure and `dims` (ModSr2LayAffineKindRamZ: program `sr2lake1P … Cs`,
  `iPar = |Pl| + 8`, `iDm = |Pl| + 6`, block `sr2lake0Par`, `np = sr2lake0Np L`);
* three **consumer packages** `Sr2lake2Pkg` (below) for `wFrame`, `wEdges`, `wTups`.

**A package** is relocatable code: `code η base` is a list of procedures meant to sit at indices
`base, base + 1, …` of the program (entry at `base`; calls inside it use indices relative to
`base`, so the code carries its own copies of helpers such as `srDivNatBody`). Its `meets` gives
the field contract of `Sr2lkrwParts` for **any** program that holds the code at `base`, for every
output bound `c (Σ ps + 1)^d` with `c ≥ c0 η`, `d ≥ d0 η` (η-dependent: the layout grows
with `Lr = (log₂N+1)(1+η/δ)`), at the param block `sr2lake0Par L n η`
(`np = sr2lake0Np L`), with the package's own consumer need `need η` and time `T η`. Its `cost`
bounds the time by `N^{F − d + kη η}` (`kη = sr2lakKη L n`) for `0 < η ≤ sr2lakEmax L`: this is
what `Sr2lvkpRam.cost` charges for `Tfr`, `Ted`, `Ttu` (once each, not per pe call).

The contracts: `Sr2lakrfWFrame` (ModSr2LayAffineKindRamFr) and `Sr2lake2WEdges`, `Sr2lake2WTups`
below (literally the `wEdges`/`wTups` fields of `Sr2lkrwParts` at the affine family).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The affine family at the concrete recipe. -/
noncomputable abbrev sr2lake2Fam (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ) :
    Sr2lcFamMap :=
  sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η

/-- **The `wEdges` contract** (the `wEdges` field of `Sr2lkrwParts` at the affine family). -/
def Sr2lake2WEdges (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (P : Program) (iEd : ℕ)
    (np : ℕ) (c d : ℕ) (parOf : ℕ → List ℕ → List ℤ) (needC : List ℕ → Need)
    (Ted : ℕ → List ℕ → ℕ) (N0 : ℕ) : Prop :=
  ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (POOL SLOTS FR OUTC EDG : ℕ)
    (φ : Fin (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).rad),
    N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUTC →
    (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤
      (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).peB →
    Sr2lcDigitsAt μ FR (sr2lcDigits φ) →
    FR + (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ OUTC → OUTC < EDG →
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
          ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
          ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).frame φ)
          ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).etup φ)
          (((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0).map
            fun c => (c.pop, c.sig)) ∧
        (∀ a < EDG, a ≠ OUTC → μ' a = μ a))

/-- **The `wTups` contract** (the `wTups` field of `Sr2lkrwParts` at the affine family). -/
def Sr2lake2WTups (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (P : Program) (iTu : ℕ)
    (np : ℕ) (c d : ℕ) (parOf : ℕ → List ℕ → List ℤ) (needC : List ℕ → Need)
    (Ttu : ℕ → List ℕ → ℕ) (N0 : ℕ) : Prop :=
  ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (POOL SLOTS FR PH TUP : ℕ)
    (φ : Fin (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).rad)
    (ξ : ℕ → ZMod (2 ^ w)),
    N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS TUP →
    (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤
      (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).peB →
    Sr2lcDigitsAt μ FR (sr2lcDigits φ) →
    FR + (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ TUP →
    Sr2lcPhasesAt μ PH ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).frame φ).nCls ξ →
    PH + ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).frame φ).nCls ≤ TUP →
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
        Sr2TupMemLoc μ' TUP TEND ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).tups φ ξ) ∧
        ∀ a < TUP, μ' a = μ a)

/-- The shape of a field contract: `(η, P, index, np, c, d, parOf, needC, T, N0)`. -/
abbrev Sr2lake2Field :=
  ℚ → Program → ℕ → ℕ → ℕ → ℕ → (ℕ → List ℕ → List ℤ) → (List ℕ → Need) → (ℕ → List ℕ → ℕ) →
    ℕ → Prop

/-- The cost budget `N^{F − d + kη η}` of a consumer time. -/
def Sr2lake2Cost (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (T : ℚ → ℕ → List ℕ → ℕ) : Prop :=
  ∀ η : ℚ, 0 < η → η ≤ sr2lakEmax L → ∃ (N0 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧
    ∀ (N : ℕ) (es : List ℕ), N0 ≤ N → S.dom (es.map (srExchRate N)) →
      ((T η N es : ℕ) : ℝ) ≤ sr2lcPow C K N (sr2fsF (S.st (es.map (srExchRate N))) -
        S.d (es.map (srExchRate N)) + sr2lakKη L n * η)

/-- **A consumer package** for the field contract `F`. -/
structure Sr2lake2Pkg (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (F : Sr2lake2Field) where
  code : ℚ → ℕ → List Stmt
  c0 : ℚ → ℕ
  d0 : ℚ → ℕ
  T : ℚ → ℕ → List ℕ → ℕ
  need : ℚ → List ℕ → Need
  hneed : ∀ η : ℚ, 0 < η → PolyNeedN (need η)
  cost : Sr2lake2Cost S L n T
  /-- Size threshold at `η` (the contract is claimed for `N0 η ≤ N`). -/
  N0 : ℚ → ℕ
  meets : ∀ (η : ℚ) (P : Program) (base : ℕ), 0 < η → η ≤ sr2lakEmax L →
    (∀ j < (code η base).length, P[base + j]? = (code η base)[j]?) →
    ∀ c d : ℕ, c0 η ≤ c → d0 η ≤ d →
      F η P base (sr2lake0Np L) c d (sr2lake0Par L n η) (need η) (T η) (N0 η)

/-- The three field contracts at `(S, L, n)`. -/
abbrev sr2lake2FrF (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) : Sr2lake2Field :=
  fun η P i np c d parOf needC T _ => Sr2lakrfWFrame S L n η P i np c d parOf needC T

abbrev sr2lake2EdF (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) : Sr2lake2Field :=
  fun η P i np c d parOf needC T N0 => Sr2lake2WEdges S L n η P i np c d parOf needC T N0

abbrev sr2lake2TuF (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) : Sr2lake2Field :=
  fun η P i np c d parOf needC T N0 => Sr2lake2WTups S L n η P i np c d parOf needC T N0

section Stubs

variable (S : Sr2NodeSpec) (L : Sr2LaySpec)

set_option linter.unusedVariables false in
def sr2lake2_fr.stmt (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
    {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S) (hlam : Sr2LamImpl S L m)
    (hbd : Sr2DomBd S) (_ :
    ∃ n0, ∀ n ≥ n0, Sr2lakBig L n → Nonempty (Sr2lake2Pkg S L n (sr2lake2FrF S L n))) :
    Prop := True

set_option linter.unusedVariables false in
def sr2lake2_ed.stmt (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
    {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S) (hlam : Sr2LamImpl S L m)
    (hbd : Sr2DomBd S) (_ :
    ∃ n0, ∀ n ≥ n0, Sr2lakBig L n → Nonempty (Sr2lake2Pkg S L n (sr2lake2EdF S L n))) :
    Prop := True

set_option linter.unusedVariables false in
def sr2lake2_tu.stmt (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
    {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S) (hlam : Sr2LamImpl S L m)
    (hbd : Sr2DomBd S) (_ :
    ∃ n0, ∀ n ≥ n0, Sr2lakBig L n → Nonempty (Sr2lake2Pkg S L n (sr2lake2TuF S L n))) :
    Prop := True

end Stubs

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
# W16(a) affine kind RAM: the parts from the components (`ModSr2LayAffineKindRamAsm`)

Prefix `sr2lake2`. From the λ program (`Sr2LamImpl`), the pe package `Sr2lake0Pe` and the three
consumer packages `Sr2lake2Pkg` (ModSr2LayAffineKindRamAsmStubs), `sr2lake2Parts` builds, for every
`η > 0`, the parts `Sr2lkrwParts S L (sr2lakMenu L n) η (sr2lake2Fam S L n η)`:

* program `sr2lake1P … Cs` with `Cs = pe ++ wFrame ++ wEdges ++ wTups` (the package codes, in
  this order, from `|Pl| + 9`);
* `iPar = |Pl| + 8`, `iDm = |Pl| + 6`, `iPe = |Pl| + 9`, the other consumers after the pe code;
* `np = sr2lake0Np L`, `parOf = sr2lake0Par L n η`, `needP = sr2lake1Need`, `Tpar = sr2lake1T`,
  `Tdm = 40`, `c = 4 + Σ c0`, `d = Σ d0`, `needC` the sum of the four package needs.

The cost is in ModSr2LayAffineKindRamCost.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Needs -/

/-- The sum of two needs. -/
def sr2lake2Add (a b : Need) : Need := ⟨a.word + b.word, a.cells + b.cells, a.depth + b.depth⟩

theorem sr2lake2_ok_left {a b : Need} {lim : Limits} {fr dp : ℕ} (h : (sr2lake2Add a b).Ok lim fr dp) :
    a.Ok lim fr dp :=
  h.mono (by simp [sr2lake2Add]) (by simp [sr2lake2Add]) (by simp [sr2lake2Add])

theorem sr2lake2_ok_right {a b : Need} {lim : Limits} {fr dp : ℕ}
    (h : (sr2lake2Add a b).Ok lim fr dp) : b.Ok lim fr dp :=
  h.mono (by simp [sr2lake2Add]) (by simp [sr2lake2Add]) (by simp [sr2lake2Add])

theorem sr2lake2_pb_le {s k s' k' : ℕ} (hs : s ≤ s') (hk : k ≤ k') (ps : List ℕ) :
    polyBound s k ps ≤ polyBound s' k' ps := by
  have hU1 : 1 ≤ (ps.map (· + 1)).prod := by
    have := Light.one_le_polyBound 0 1 ps; simpa [polyBound] using this
  unfold polyBound
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hs) (Nat.pow_le_pow_right hU1 hk)

theorem sr2lake2_poly_add {f g : List ℕ → Need} (hf : PolyNeedN f) (hg : PolyNeedN g) :
    PolyNeedN fun ps => sr2lake2Add (f ps) (g ps) := by
  obtain ⟨s1, k1, h1⟩ := hf
  obtain ⟨s2, k2, h2⟩ := hg
  refine ⟨s1 + s2 + 1, k1 + k2, fun ps => ?_⟩
  have e1 := sr2lake2_pb_le (show s1 ≤ s1 + s2 by omega) (show k1 ≤ k1 + k2 by omega) ps
  have e2 := sr2lake2_pb_le (show s2 ≤ s1 + s2 by omega) (show k2 ≤ k1 + k2 by omega) ps
  have e4 : polyBound (s1 + s2 + 1) (k1 + k2) ps = 2 * polyBound (s1 + s2) (k1 + k2) ps := by
    unfold polyBound; rw [pow_succ]; ring
  obtain ⟨a1, a2, a3⟩ := h1 ps
  obtain ⟨b1, b2, b3⟩ := h2 ps
  simp only [sr2lake2Add]
  refine ⟨by omega, by omega, by omega⟩

/-! ## 2. Code placement -/

theorem sr2lake2_at (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (m : ℕ) (Pl : Program) (il : ℕ)
    (A code B R : Program) :
    ∀ j < code.length,
      (sr2lake1P L n η m Pl il (A ++ code ++ B) ++ R)[Pl.length + 9 + A.length + j]? =
        code[j]? := by
  intro j hj
  rw [Nat.add_assoc, sr2lake1_get_cs L n η m Pl il _ R _ (by simp; omega),
    List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

/-! ## 3. The inputs and the parts -/

/-- **The components** of the affine parts at `(S, L, n)` and arity `m`. -/
structure Sr2lake2In (S : Sr2NodeSpec) (L : Sr2LaySpec) (n m : ℕ) where
  Pl : Program
  il : ℕ
  CL : ℕ
  KL : ℕ
  needL : List ℕ → Need
  hpl : PolyNeedN needL
  hlam : Sr2lakrzLam S L m Pl il CL KL needL
  QP : Sr2lake0Pe S L n
  QF : Sr2lake2Pkg S L n (sr2lake2FrF S L n)
  QE : Sr2lake2Pkg S L n (sr2lake2EdF S L n)
  QT : Sr2lake2Pkg S L n (sr2lake2TuF S L n)

namespace Sr2lake2In

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {n m : ℕ} (I : Sr2lake2In S L n m)

/-- Base of the pe code. -/
def b0 : ℕ := I.Pl.length + 9
def cP (η : ℚ) : List Stmt := I.QP.code η I.b0
def b1 (η : ℚ) : ℕ := I.b0 + (I.cP η).length
def cF (η : ℚ) : List Stmt := I.QF.code η (I.b1 η)
def b2 (η : ℚ) : ℕ := I.b1 η + (I.cF η).length
def cE (η : ℚ) : List Stmt := I.QE.code η (I.b2 η)
def b3 (η : ℚ) : ℕ := I.b2 η + (I.cE η).length
def cT (η : ℚ) : List Stmt := I.QT.code η (I.b3 η)

/-- The consumer codes. -/
def Cs (η : ℚ) : Program := I.cP η ++ I.cF η ++ I.cE η ++ I.cT η

/-- The program of the parts. -/
noncomputable def P (η : ℚ) : Program := sr2lake1P L n η m I.Pl I.il (I.Cs η)

/-- The consumer need. -/
def needC (η : ℚ) (ps : List ℕ) : Need :=
  sr2lake2Add (sr2lake2Add (I.QP.need η ps) (I.QF.need η ps))
    (sr2lake2Add (I.QE.need η ps) (I.QT.need η ps))

/-- The output-bound constants. -/
def c (η : ℚ) : ℕ := 4 + I.QF.c0 η + I.QE.c0 η + I.QT.c0 η
def d (η : ℚ) : ℕ := I.QF.d0 η + I.QE.d0 η + I.QT.d0 η

theorem atP (η : ℚ) (R : Program) :
    ∀ j < (I.cP η).length, (I.P η ++ R)[I.b0 + j]? = (I.cP η)[j]? := by
  intro j hj
  have h := sr2lake2_at L n η m I.Pl I.il [] (I.cP η) (I.cF η ++ I.cE η ++ I.cT η) R j hj
  simp only [List.nil_append, List.length_nil, Nat.add_zero] at h
  unfold P Cs b0
  simpa [List.append_assoc] using h

theorem atF (η : ℚ) (R : Program) :
    ∀ j < (I.cF η).length, (I.P η ++ R)[I.b1 η + j]? = (I.cF η)[j]? := by
  intro j hj
  have h := sr2lake2_at L n η m I.Pl I.il (I.cP η) (I.cF η) (I.cE η ++ I.cT η) R j hj
  unfold P Cs b1 b0
  simpa [List.append_assoc] using h

theorem atE (η : ℚ) (R : Program) :
    ∀ j < (I.cE η).length, (I.P η ++ R)[I.b2 η + j]? = (I.cE η)[j]? := by
  intro j hj
  have h := sr2lake2_at L n η m I.Pl I.il (I.cP η ++ I.cF η) (I.cE η) (I.cT η) R j hj
  unfold P Cs b2 b1 b0
  simp only [List.length_append] at h
  simpa [List.append_assoc, Nat.add_assoc] using h

theorem atT (η : ℚ) (R : Program) :
    ∀ j < (I.cT η).length, (I.P η ++ R)[I.b3 η + j]? = (I.cT η)[j]? := by
  intro j hj
  have h := sr2lake2_at L n η m I.Pl I.il (I.cP η ++ I.cF η ++ I.cE η) (I.cT η) [] R j hj
  unfold P Cs b3 b2 b1 b0
  simp only [List.length_append, List.append_nil] at h
  simpa [List.append_assoc, Nat.add_assoc] using h

theorem atF0 (η : ℚ) : ∀ j < (I.cF η).length, (I.P η)[I.b1 η + j]? = (I.cF η)[j]? := by
  intro j hj; have := I.atF η [] j hj; simpa using this

theorem atE0 (η : ℚ) : ∀ j < (I.cE η).length, (I.P η)[I.b2 η + j]? = (I.cE η)[j]? := by
  intro j hj; have := I.atE η [] j hj; simpa using this

theorem atT0 (η : ℚ) : ∀ j < (I.cT η).length, (I.P η)[I.b3 η + j]? = (I.cT η)[j]? := by
  intro j hj; have := I.atT η [] j hj; simpa using this

theorem c_le_F (η : ℚ) : I.QF.c0 η ≤ I.c η := by unfold c; omega
theorem c_le_E (η : ℚ) : I.QE.c0 η ≤ I.c η := by unfold c; omega
theorem c_le_T (η : ℚ) : I.QT.c0 η ≤ I.c η := by unfold c; omega
theorem d_le_F (η : ℚ) : I.QF.d0 η ≤ I.d η := by unfold d; omega
theorem d_le_E (η : ℚ) : I.QE.d0 η ≤ I.d η := by unfold d; omega
theorem d_le_T (η : ℚ) : I.QT.d0 η ≤ I.d η := by unfold d; omega

theorem bnd_ge (η : ℚ) (N numR numI numJ w : ℕ) :
    4 ≤ sr2lkrwBnd (I.c η) (I.d η) (sr2lkrwPs N numR numI numJ w) := by
  unfold sr2lkrwBnd
  have h1 : 1 ≤ sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ I.d η :=
    Nat.one_le_pow _ _ (by unfold sr2lkrwSum; simp)
  have h4 : 4 ≤ I.c η := by unfold c; omega
  calc 4 ≤ I.c η := h4
    _ = I.c η * 1 := (mul_one _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ h1

end Sr2lake2In

/-! ## 4. Need conversions of the contracts -/

theorem sr2lake2_fr_conv {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} {η : ℚ} {P : Program}
    {i np c d : ℕ} {parOf : ℕ → List ℕ → List ℤ} {needA needB : List ℕ → Need}
    {T : ℕ → List ℕ → ℕ} (h : Sr2lakrfWFrame S L n η P i np c d parOf needA T)
    (hle : ∀ ps lim fr dp, (needB ps).Ok lim fr dp → (needA ps).Ok lim fr dp) :
    Sr2lakrfWFrame S L n η P i np c d parOf needB T := by
  intro R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUT φ h1 h2 h3 h4 h5 h6
  exact h R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUT φ h1 h2 h3 h4 h5
    (hle _ _ _ _ h6)

theorem sr2lake2_ed_conv {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} {η : ℚ} {P : Program}
    {i np c d : ℕ} {parOf : ℕ → List ℕ → List ℤ} {needA needB : List ℕ → Need}
    {T : ℕ → List ℕ → ℕ} {N0 N1 : ℕ} (h : Sr2lake2WEdges S L n η P i np c d parOf needA T N0)
    (hle : ∀ ps lim fr dp, (needB ps).Ok lim fr dp → (needA ps).Ok lim fr dp) (hN : N0 ≤ N1) :
    Sr2lake2WEdges S L n η P i np c d parOf needB T N1 := by
  intro R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUTC EDG φ h0 h1 h2 h3 h4 h5
    h6 h7
  exact h R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUTC EDG φ (hN.trans h0)
    h1 h2 h3 h4 h5 h6 (hle _ _ _ _ h7)

theorem sr2lake2_tu_conv {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} {η : ℚ} {P : Program}
    {i np c d : ℕ} {parOf : ℕ → List ℕ → List ℤ} {needA needB : List ℕ → Need}
    {T : ℕ → List ℕ → ℕ} {N0 N1 : ℕ} (h : Sr2lake2WTups S L n η P i np c d parOf needA T N0)
    (hle : ∀ ps lim fr dp, (needB ps).Ok lim fr dp → (needA ps).Ok lim fr dp) (hN : N0 ≤ N1) :
    Sr2lake2WTups S L n η P i np c d parOf needB T N1 := by
  intro R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR PH TUP φ ξ h0 h1 h2 h3 h4
    h5 h6 h7 h8
  exact h R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR PH TUP φ ξ (hN.trans h0)
    h1 h2 h3 h4 h5 h6 h7 (hle _ _ _ _ h8)

/-! ## 5. The parts -/

/-- **The parts of the affine kind** at `η > 0`. -/
noncomputable def sr2lake2Parts {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) {n m : ℕ} (har : Sr2Arity S m) (I : Sr2lake2In S L n m) (η : ℚ)
    (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) :
    Sr2lkrwParts S L (sr2lakMenu L n) η (sr2lake2Fam S L n η) where
  P := I.P η
  iPar := I.Pl.length + 8
  iDm := I.Pl.length + 6
  iPe := I.b0
  iFr := I.b1 η
  iEd := I.b2 η
  iTu := I.b3 η
  np := sr2lake0Np L
  parOf := sr2lake0Par L n η
  c := I.c η
  d := I.d η
  needP := sr2lake1Need L n η I.KL I.needL
  needC := I.needC η
  hneedP := sr2lake1_need_poly hk hL n hη.le I.KL I.hpl
  hneedC := sr2lake2_poly_add (sr2lake2_poly_add (I.QP.hneed η hη) (I.QF.hneed η hη))
    (sr2lake2_poly_add (I.QE.hneed η hη) (I.QT.hneed η hη))
  N0 := max (I.QE.N0 η) (I.QT.N0 η)
  Tpar := sr2lake1T L n η m I.CL I.KL
  Tdm _ _ := 40
  Tpe := I.QP.T η
  Tfr := I.QF.T η
  Ted := I.QE.T η
  Ttu := I.QT.T η
  par := fun R lim dp N es μ PB hdom hneed =>
    sr2lake1_par hk hL n hη har I.hlam (I.Cs η) R lim dp N es μ PB hdom hneed
  dims := fun R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS OUT _hN0 hpre hseg hneed =>
    sr2lake1_dims hk hL n sr2laktrDn (sr2laktrT L n) hη har I.Pl I.il (I.Cs η) R
      (fun N numR numI numJ w => sr2lkrwBnd (I.c η) (I.d η) (sr2lkrwPs N numR numI numJ w))
      (I.bnd_ge η) (I.needC η) lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS OUT hpre hseg
      hneed
  pe := fun R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR BASE pre _hN0 hpre hlen hrad
      hdig hFR hseg hneed =>
    I.QP.meets η (I.P η ++ R) I.b0 (I.atP η R) lim dp N es numR numI numJ w nP inst μ csr π
      POOL SLOTS FR BASE (BASE + sr2lkrwBnd (I.c η) (I.d η) (sr2lkrwPs N numR numI numJ w)) pre hη hηm
      hpre
      hlen hrad hdig hFR (Nat.le_add_right _ _) hseg
      (sr2lake2_ok_left (sr2lake2_ok_left hneed))
  wFrame := fun R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUT φ _hN0 =>
    sr2lake2_fr_conv (I.QF.meets η (I.P η) (I.b1 η) hη hηm (I.atF0 η) (I.c η) (I.d η) (I.c_le_F η)
      (I.d_le_F η)) (fun _ _ _ _ h => sr2lake2_ok_right (sr2lake2_ok_left h))
      R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUT φ
  wEdges := sr2lake2_ed_conv (I.QE.meets η (I.P η) (I.b2 η) hη hηm (I.atE0 η) (I.c η) (I.d η)
      (I.c_le_E η) (I.d_le_E η)) (fun _ _ _ _ h => sr2lake2_ok_left (sr2lake2_ok_right h))
      (le_max_left _ _)
  wTups := sr2lake2_tu_conv (I.QT.meets η (I.P η) (I.b3 η) hη hηm (I.atT0 η) (I.c η) (I.d η)
      (I.c_le_T η) (I.d_le_T η)) (fun _ _ _ _ h => sr2lake2_ok_right (sr2lake2_ok_right h))
      (le_max_right _ _)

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
# W16(a) affine kind RAM, E0 pe: the fraction (`ModSr2LayAffineKindRamE0PMath`)

Prefix `sr2lake0pm`. **`sr2lake0pm_pe`**: from the five exact-value contracts,

  `pe pre = 8 P / Q`,  `P = Σ_i n_i Π_{j ≠ i} d_j`,  `Q = Π_j d_j`

over the tests `[cls₀, cls₁, X, K, PI]` with
* `n_c = A_c 2^{z⁻_p}`, `d_c = CDen_p · labS labT · Ck_p · 2^{z⁺_p}` (`Ck_p = 32 c_p 2^{⌈Dc_p⌉}`),
* `n_X = A_X`, `d_X = XDen`, and likewise for K and PI.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. The fraction -/

/-- `Q = d₀ d₁ d₂ d₃ d₄`. -/
def sr2lake0pmQ (d0 d1 d2 d3 d4 : ℕ) : ℕ := d0 * d1 * d2 * d3 * d4

/-- `P = Σ_i n_i Π_{j ≠ i} d_j`. -/
def sr2lake0pmP (n0 n1 n2 n3 n4 d0 d1 d2 d3 d4 : ℕ) : ℕ :=
  n0 * d1 * d2 * d3 * d4 + d0 * n1 * d2 * d3 * d4 + d0 * d1 * n2 * d3 * d4 +
    d0 * d1 * d2 * n3 * d4 + d0 * d1 * d2 * d3 * n4

theorem sr2lake0pm_frac {n0 n1 n2 n3 n4 d0 d1 d2 d3 d4 : ℕ} (h0 : 0 < d0) (h1 : 0 < d1)
    (h2 : 0 < d2) (h3 : 0 < d3) (h4 : 0 < d4) :
    ⌊(8 : ℚ) * ((n0 : ℚ) / d0 + (n1 : ℚ) / d1 + (n2 : ℚ) / d2 + (n3 : ℚ) / d3 +
      (n4 : ℚ) / d4)⌋₊ =
      8 * sr2lake0pmP n0 n1 n2 n3 n4 d0 d1 d2 d3 d4 / sr2lake0pmQ d0 d1 d2 d3 d4 := by
  rw [← Nat.floor_div_eq_div (K := ℚ)]
  congr 1
  unfold sr2lake0pmP sr2lake0pmQ
  have : (0 : ℚ) < d0 := by exact_mod_cast h0
  have : (0 : ℚ) < d1 := by exact_mod_cast h1
  have : (0 : ℚ) < d2 := by exact_mod_cast h2
  have : (0 : ℚ) < d3 := by exact_mod_cast h3
  have : (0 : ℚ) < d4 := by exact_mod_cast h4
  push_cast
  field_simp

/-! ## 2. Linearity of the conditional mean -/

theorem sr2lake0pm_mean_add {nd rad : ℕ} (f g : (Fin nd → Fin rad) → ℚ) (pre : List ℕ) :
    sr2lakrMeanQ (fun φ => f φ + g φ) pre = sr2lakrMeanQ f pre + sr2lakrMeanQ g pre := by
  unfold sr2lakrMeanQ; rw [sum_add_distrib, add_div]

theorem sr2lake0pm_mean_div {nd rad : ℕ} (f : (Fin nd → Fin rad) → ℚ) (c : ℚ) (pre : List ℕ) :
    sr2lakrMeanQ (fun φ => f φ / c) pre = sr2lakrMeanQ f pre / c := by
  unfold sr2lakrMeanQ; rw [← sum_div, div_div, div_div, mul_comm]

theorem sr2lake0pm_mean_zero {nd rad : ℕ} (pre : List ℕ) :
    sr2lakrMeanQ (fun _ : Fin nd → Fin rad => (0 : ℚ)) pre = 0 := by
  unfold sr2lakrMeanQ; simp

theorem sr2lake0pm_mean_pot {lay : Sr2lakLay} (T : Sr2lagTests lay) (pre : List ℕ) :
    sr2lakrMeanQ (sr2lagPot T) pre = (T.map fun x => sr2lakrMeanQ x.1 pre / x.2).sum := by
  induction T with
  | nil => simp only [sr2lagPot, List.map_nil, List.sum_nil]; exact sr2lake0pm_mean_zero pre
  | cons x T ih =>
    have e : sr2lagPot (x :: T) = fun φ => x.1 φ / x.2 + sr2lagPot T φ := by
      funext φ; simp [sr2lagPot]
    rw [e, sr2lake0pm_mean_add, sr2lake0pm_mean_div, ih]
    simp

/-- A mean of a function bounded by `c ≥ 0` is at most `c`. -/
theorem sr2lake0pm_mean_le {nd rad : ℕ} (f : (Fin nd → Fin rad) → ℚ) (c : ℚ) (hc : 0 ≤ c)
    (hf : ∀ φ, f φ ≤ c) (pre : List ℕ) : sr2lakrMeanQ f pre ≤ c := by
  unfold sr2lakrMeanQ
  rcases Nat.eq_zero_or_pos (sr2lceExt nd rad pre).card with h | h
  · rw [h]; simp [hc]
  · rw [div_le_iff₀ (by exact_mod_cast h)]
    calc ∑ φ ∈ sr2lceExt nd rad pre, f φ ≤ ∑ _φ ∈ sr2lceExt nd rad pre, c := sum_le_sum fun φ _ => hf φ
      _ = c * (sr2lceExt nd rad pre).card := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-! ## 3. The numerators and denominators -/

/-- `Ck_p = 32 · c_p · 2^{⌈Dc_p⌉}` (a constant of `(L, n)`). -/
noncomputable def sr2lake0pmCk (L : Sr2LaySpec) (n p : ℕ) : ℕ :=
  32 * (if p = 0 then 4 else 2) *
    2 ^ ⌈sr2lbqDc (sr2lbqK L n sr2laktrCm) (sr2laktrG L p) (sr2lakBw L n)⌉₊

/-- `n_c = A_c · 2^{z⁻_p}`. -/
noncomputable def sr2lake0pmNC (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (pre : List ℕ) (p : ℕ) : ℕ :=
  sr2lakqValC L n p η N es numR numI numJ w nP inst π pre * 2 ^ sr2lake0Zm L n η N es p

/-- `d_c = CDen_p · labS labT · Ck_p · 2^{z⁺_p}`. -/
noncomputable def sr2lake0pmDC (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) (M p : ℕ) :
    ℕ :=
  sr2lakqCDen (sr2lakLay L n η N es) (sr2laktrU L p) M *
      ((sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT) * sr2lake0pmCk L n p *
    2 ^ sr2lake0Zp L n η N es p

theorem sr2lake0pm_labS_pos (lay : Sr2lakLay) : 0 < lay.labS := by
  unfold Sr2lakLay.labS; positivity

theorem sr2lake0pm_labT_pos (lay : Sr2lakLay) : 0 < lay.labT := by
  unfold Sr2lakLay.labT; positivity

theorem sr2lake0pm_rad_pos (lay : Sr2lakLay) : 0 < sr2lagRad lay := by
  unfold sr2lagRad; positivity

theorem sr2lake0pm_CDen_pos (lay : Sr2lakLay) (u : ℕ → ℚ) {M : ℕ} (hM : 0 < M) :
    0 < sr2lakqCDen lay u M := by
  unfold sr2lakqCDen
  have : 0 < ∏ β ∈ range lay.nB, sr2lakqBDen lay β :=
    prod_pos fun β _ => by
      unfold sr2lakqBDen; have := sr2lake0pm_rad_pos lay; positivity
  positivity

theorem sr2lake0pm_DC_pos (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) {M : ℕ}
    (hM : 0 < M) (p : ℕ) : 0 < sr2lake0pmDC L n η N es M p := by
  unfold sr2lake0pmDC sr2lake0pmCk
  have := sr2lake0pm_CDen_pos (sr2lakLay L n η N es) (sr2laktrU L p) hM
  have := sr2lake0pm_labS_pos (sr2lakLay L n η N es)
  have := sr2lake0pm_labT_pos (sr2lakLay L n η N es)
  have : 0 < (if p = 0 then 4 else 2 : ℕ) := by split_ifs <;> norm_num
  positivity

/-- The allowance `θ_p` as `d_c / (CDen_p 2^{z⁻_p})`. -/
theorem sr2lake0pm_theta (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) (M p : ℕ) :
    sr2latbTh (sr2lakLay L n η N es) 8 (sr2laktrBq L n η N es p) *
        (sr2lakqCDen (sr2lakLay L n η N es) (sr2laktrU L p) M : ℚ) =
      (sr2lake0pmDC L n η N es M p : ℚ) / (2 : ℚ) ^ sr2lake0Zm L n η N es p := by
  unfold sr2latbTh sr2laktrBq sr2lake0pmDC sr2lake0pmCk
  rw [sr2lake0_Z_eq, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
  have : (0 : ℚ) < 2 ^ sr2lake0Zm L n η N es p := by positivity
  split_ifs <;> push_cast <;> field_simp <;> ring

/-! ## 4. The estimator -/

/-- The family's estimator is the affine estimator at scale `8`. -/
theorem sr2lake0pm_fam_pe (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ)
    (es : List ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w) :
    (sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π rd).pe =
      sr2lagPe 8 (sr2laktrT L n η N es inst π rd) := by
  unfold sr2lakFam
  split_ifs <;> rfl

/-- **The estimator as a fraction**, from the five exact-value contracts. -/
theorem sr2lake0pm_pe (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (rd : Sr2lcRd numI w) (pre : List ℕ)
    (hC : ∀ p < 2, ((sr2lakqValC L n p η N es numR numI numJ w nP inst π pre : ℕ) : ℚ) =
      sr2lakrMeanQ (sr2lattCls (lay := sr2lakLay L n η N es) (sr2laktrU L p)
          (sr2lattW (sr2lakLay L n η N es) inst π) p) pre *
        (sr2lakqCDen (sr2lakLay L n η N es) (sr2laktrU L p) (max 1 (sr2lattMuTot inst)) : ℚ))
    (hX : ((sr2lakqValX L n η N es numR numI numJ w nP inst π pre : ℕ) : ℚ) =
      sr2lakrMeanQ (sr2lateX (lay := sr2lakLay L n η N es)) pre *
        (sr2lakqXDen (sr2lakLay L n η N es) : ℚ))
    (hK : ((sr2lakqValK L n η N es numR numI numJ w nP inst π pre : ℕ) : ℚ) =
      sr2lakrMeanQ (sr2lateK (lay := sr2lakLay L n η N es)) pre *
        (sr2lakqKDen (sr2lakLay L n η N es) : ℚ))
    (hI : ((sr2lakqValI L n η N es numR numI numJ w nP inst π pre : ℕ) : ℚ) =
      sr2lakrMeanQ (sr2ltpiT (lay := sr2lakLay L n η N es)) pre *
        (sr2lakqIDen (sr2lakLay L n η N es) : ℚ)) :
    sr2lagPe 8 (sr2laktrT L n η N es inst π rd) pre =
      8 * sr2lake0pmP (sr2lake0pmNC L n η N es inst π pre 0) (sr2lake0pmNC L n η N es inst π pre 1)
          (sr2lakqValX L n η N es numR numI numJ w nP inst π pre)
          (sr2lakqValK L n η N es numR numI numJ w nP inst π pre)
          (sr2lakqValI L n η N es numR numI numJ w nP inst π pre)
          (sr2lake0pmDC L n η N es (max 1 (sr2lattMuTot inst)) 0)
          (sr2lake0pmDC L n η N es (max 1 (sr2lattMuTot inst)) 1)
          (sr2lakqXDen (sr2lakLay L n η N es)) (sr2lakqKDen (sr2lakLay L n η N es))
          (sr2lakqIDen (sr2lakLay L n η N es)) /
        sr2lake0pmQ (sr2lake0pmDC L n η N es (max 1 (sr2lattMuTot inst)) 0)
          (sr2lake0pmDC L n η N es (max 1 (sr2lattMuTot inst)) 1)
          (sr2lakqXDen (sr2lakLay L n η N es)) (sr2lakqKDen (sr2lakLay L n η N es))
          (sr2lakqIDen (sr2lakLay L n η N es)) := by
  set lay := sr2lakLay L n η N es with hlay
  set M := max 1 (sr2lattMuTot inst) with hM
  have hM1 : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hXp : 0 < sr2lakqXDen lay := by unfold sr2lakqXDen; positivity
  have hKp : 0 < sr2lakqKDen lay := by unfold sr2lakqKDen; positivity
  have hIp : 0 < sr2lakqIDen lay := by unfold sr2lakqIDen; positivity
  rw [← sr2lake0pm_frac (sr2lake0pm_DC_pos L n η N es hM1 0) (sr2lake0pm_DC_pos L n η N es hM1 1)
    hXp hKp hIp, sr2lagPe_eq, sr2lake0pm_mean_pot]
  congr 2
  simp only [sr2laktrT, sr2lateTests, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    div_one, add_zero]
  have hc : ∀ p < 2, sr2lakrMeanQ (sr2lattCls (lay := lay) (sr2laktrU L p)
      (sr2lattW lay inst π) p) pre / sr2latbTh lay 8 (sr2laktrBq L n η N es p) =
      (sr2lake0pmNC L n η N es inst π pre p : ℚ) / (sr2lake0pmDC L n η N es M p : ℚ) := by
    intro p hp
    have hD : (0 : ℚ) < sr2lakqCDen lay (sr2laktrU L p) M := by
      exact_mod_cast sr2lake0pm_CDen_pos lay _ hM1
    have hDC : (0 : ℚ) < sr2lake0pmDC L n η N es M p := by
      exact_mod_cast sr2lake0pm_DC_pos L n η N es hM1 p
    have hz : (0 : ℚ) < 2 ^ sr2lake0Zm L n η N es p := by positivity
    have hth := sr2lake0pm_theta L n η N es M p
    have hA := hC p hp
    have hmean : sr2lakrMeanQ (sr2lattCls (lay := lay) (sr2laktrU L p)
        (sr2lattW lay inst π) p) pre =
        (sr2lakqValC L n p η N es numR numI numJ w nP inst π pre : ℚ) /
          (sr2lakqCDen lay (sr2laktrU L p) M : ℚ) := by
      rw [hA]; field_simp
    have hθ : sr2latbTh lay 8 (sr2laktrBq L n η N es p) =
        (sr2lake0pmDC L n η N es M p : ℚ) / (2 ^ sr2lake0Zm L n η N es p *
          (sr2lakqCDen lay (sr2laktrU L p) M : ℚ)) := by
      rw [eq_div_iff (by positivity), ← mul_assoc, mul_comm _ ((2 : ℚ) ^ _), mul_assoc, hth]
      field_simp
    rw [hmean, hθ, sr2lake0pmNC]
    push_cast
    field_simp
  rw [hc 0 (by norm_num), hc 1 (by norm_num)]
  have hXm : sr2lakrMeanQ (sr2lateX (lay := lay)) pre =
      (sr2lakqValX L n η N es numR numI numJ w nP inst π pre : ℚ) / (sr2lakqXDen lay : ℚ) := by
    rw [hX]; field_simp
  have hKm : sr2lakrMeanQ (sr2lateK (lay := lay)) pre =
      (sr2lakqValK L n η N es numR numI numJ w nP inst π pre : ℚ) / (sr2lakqKDen lay : ℚ) := by
    rw [hK]; field_simp
  have hIm : sr2lakrMeanQ (sr2ltpiT (lay := lay)) pre =
      (sr2lakqValI L n η N es numR numI numJ w nP inst π pre : ℚ) / (sr2lakqIDen lay : ℚ) := by
    rw [hI]; field_simp
  rw [hXm, hKm, hIm]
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
# W16(a) affine kind RAM, E0 pe: the estimator is `< 2^E` (`ModSr2LayAffineKindRamE0PBnd`)

Prefix `sr2lake0pb`. The division `a1sKQ` costs `30 (size (pe pre) + 1)²`; the time bound of the
pe contract must not depend on `pre`. From the pointwise potential bound `sr2laktrp_pot`
(`u_p ≥ 0`: `sr2laktrm_U_nonneg`), `Bq_p ≥ 2 · 2^{−z⁻_p}` and
`NTb ≤ 2^{2 s + 5 dX + 5 dZ}` (`s = AP + 5 SP + RL + TP + RT`):

* **`sr2lake0pb_pe_lt`**: `pe pre < 2^E`, `E = 2 s + 5 dX + 5 dZ + z⁻₀ + z⁻₁ + 10`
  (`sr2lake0pbE`), for every `pre`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The exponent `E = 2 s + 5 dX + 5 dZ + z⁻₀ + z⁻₁ + 10`. -/
noncomputable def sr2lake0pbE (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  2 * ((sr2lakLay L n η N es).AP + 5 * (sr2lakLay L n η N es).SP + (sr2lakLay L n η N es).RL +
      (sr2lakLay L n η N es).TP + (sr2lakLay L n η N es).RT) +
    5 * (sr2lakLay L n η N es).dX + 5 * (sr2lakLay L n η N es).dZ +
    sr2lake0Zm L n η N es 0 + sr2lake0Zm L n η N es 1 + 10

/-- `2 ≤ Bq_p · 2^{z⁻_p}`. -/
theorem sr2lake0pb_Bq (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) (p : ℕ) :
    (2 : ℚ) ≤ sr2laktrBq L n η N es p * 2 ^ sr2lake0Zm L n η N es p := by
  have e : sr2laktrBq L n η N es p * 2 ^ sr2lake0Zm L n η N es p =
      (if p = 0 then 4 else 2) *
        2 ^ ⌈sr2lbqDc (sr2lbqK L n sr2laktrCm) (sr2laktrG L p) (sr2lakBw L n)⌉₊ *
        2 ^ sr2lake0Zp L n η N es p := by
    unfold sr2laktrBq
    rw [sr2lake0_Z_eq, zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    have : (0 : ℚ) < 2 ^ sr2lake0Zm L n η N es p := by positivity
    field_simp
  rw [e]
  have h1 : (1 : ℚ) ≤ 2 ^ ⌈sr2lbqDc (sr2lbqK L n sr2laktrCm) (sr2laktrG L p) (sr2lakBw L n)⌉₊ :=
    one_le_pow₀ (by norm_num)
  have h2 : (1 : ℚ) ≤ 2 ^ sr2lake0Zp L n η N es p := one_le_pow₀ (by norm_num)
  have h3 : (2 : ℚ) ≤ (if p = 0 then 4 else 2) := by split_ifs <;> norm_num
  have h4 : (1 : ℚ) ≤ 2 ^ ⌈sr2lbqDc (sr2lbqK L n sr2laktrCm) (sr2laktrG L p) (sr2lakBw L n)⌉₊ *
      2 ^ sr2lake0Zp L n η N es p := one_le_mul_of_one_le_of_one_le h1 h2
  calc (2 : ℚ) = 2 * 1 := by ring
    _ ≤ (if p = 0 then 4 else 2) * (2 ^ ⌈sr2lbqDc (sr2lbqK L n sr2laktrCm) (sr2laktrG L p)
          (sr2lakBw L n)⌉₊ * 2 ^ sr2lake0Zp L n η N es p) :=
        mul_le_mul h3 h4 (by norm_num) (by linarith)
    _ = _ := by ring

theorem sr2lake0pb_Bq_pos (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) (p : ℕ) :
    0 < sr2laktrBq L n η N es p := by
  unfold sr2laktrBq
  have : (0 : ℚ) < (if p = 0 then 4 else 2) := by split_ifs <;> norm_num
  positivity

/-- `17^d ≤ 2^{5 d}`. -/
theorem sr2lake0pb_17 (d : ℕ) : 17 ^ d ≤ 2 ^ (5 * d) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) d

/-- `NTb ≤ 2^{2 s + 5 dX + 5 dZ}`. -/
theorem sr2lake0pb_ntb (lay : Sr2lakLay) :
    sr2lagNTb lay ≤ 2 ^ (2 * (lay.AP + 5 * lay.SP + lay.RL + lay.TP + lay.RT) + 5 * lay.dX +
      5 * lay.dZ) := by
  have hS : lay.labS ≤ 2 ^ (lay.AP + 5 * lay.SP + lay.RL) := by
    unfold Sr2lakLay.labS
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (sr2lake0pb_17 _))
  have hT : lay.labT = 2 ^ (lay.TP + lay.RT) := by unfold Sr2lakLay.labT; rw [pow_add]
  unfold sr2lagNTb
  calc lay.labS * lay.labT * lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ ≤
      2 ^ (lay.AP + 5 * lay.SP + lay.RL) * 2 ^ (lay.TP + lay.RT) *
        2 ^ (lay.AP + 5 * lay.SP + lay.RL) * 2 ^ (lay.TP + lay.RT) * 2 ^ (5 * lay.dX) *
        2 ^ (5 * lay.dZ) := by
        rw [hT]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul
          (Nat.mul_le_mul_right _ hS) hS)) (sr2lake0pb_17 _)) (sr2lake0pb_17 _)
    _ = _ := by rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring

/-- The arithmetic of the final bound. -/
theorem sr2lake0pb_arith {X Y Z0 Z1 B0 B1 a b c : ℚ} (hY : 1 ≤ Y) (hYX : Y ≤ X) (hZ0 : 1 ≤ Z0)
    (hZ1 : 1 ≤ Z1) (hB0 : 0 < B0) (hB1 : 0 < B1) (hb0 : 2 ≤ B0 * Z0) (hb1 : 2 ≤ B1 * Z1)
    (ha : 0 ≤ a) (haX : a ≤ X) (hb : b ≤ Y) (hc : c ≤ Y) :
    8 * (a / (16 * B0) + a / (16 * B1) + b + 2 * c) < 1024 * (X * Z0 * Z1) := by
  have e0 : a / (16 * B0) ≤ X * Z0 / 32 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have e1 : a / (16 * B1) ≤ X * Z1 / 32 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hX1 : 1 ≤ X := hY.trans hYX
  have f0 : X * Z0 ≤ X * Z0 * Z1 := le_mul_of_one_le_right (by positivity) hZ1
  have f1 : X * Z1 ≤ X * Z0 * Z1 := by
    have : X * Z1 * 1 ≤ X * Z1 * Z0 := mul_le_mul_of_nonneg_left hZ0 (by positivity)
    linarith [mul_comm (X * Z1) Z0, mul_assoc X Z0 Z1, mul_comm Z0 Z1, mul_assoc X Z1 Z0]
  have f2 : X ≤ X * Z0 * Z1 := by nlinarith
  nlinarith

variable {S : Sr2NodeSpec} {L : Sr2LaySpec}

include S in
/-- **The estimator is `< 2^E`.** -/
theorem sr2lake0pb_pe_lt (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (n : ℕ) (η : ℚ) (N : ℕ)
    (es : List ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w) (pre : List ℕ) :
    sr2lagPe 8 (sr2laktrT L n η N es inst π rd) pre < 2 ^ sr2lake0pbE L n η N es := by
  set lay := sr2lakLay L n η N es with hlay
  have hu : ∀ p g, 0 ≤ sr2laktrU L p g := fun p g => sr2laktrm_U_nonneg hk hL p g
  have h0 := sr2lake0pb_Bq_pos L n η N es 0
  have h1 := sr2lake0pb_Bq_pos L n η N es 1
  set Bnd : ℚ := (sr2lagNTb lay : ℚ) / (16 * sr2laktrBq L n η N es 0) +
      (sr2lagNTb lay : ℚ) / (16 * sr2laktrBq L n η N es 1) +
      ((17 ^ lay.dX : ℕ) : ℚ) + 2 * ((17 ^ lay.dZ : ℕ) : ℚ) with hBnd
  have hpot : ∀ φ, sr2lagPot (sr2laktrT L n η N es inst π rd) φ ≤ Bnd := fun φ =>
    (sr2laktrp_pot inst π (sr2laktrU L 0) (sr2laktrU L 1) (hu 0) (hu 1) h0 h1 φ).2
  have hB0 : 0 ≤ Bnd := by rw [hBnd]; positivity
  have hmean := sr2lake0pm_mean_le _ Bnd hB0 hpot pre
  rw [sr2lagPe_eq]
  apply Nat.floor_lt' (by positivity) |>.2
  set d5 := 5 * lay.dX + 5 * lay.dZ with hd5
  set s2 := 2 * (lay.AP + 5 * lay.SP + lay.RL + lay.TP + lay.RT) with hs2
  have hE : sr2lake0pbE L n η N es = s2 + d5 + sr2lake0Zm L n η N es 0 +
      sr2lake0Zm L n η N es 1 + 10 := by
    unfold sr2lake0pbE; rw [← hlay]; omega
  have hpow : ((2 ^ sr2lake0pbE L n η N es : ℕ) : ℚ) =
      1024 * ((2 : ℚ) ^ (s2 + d5) * 2 ^ sr2lake0Zm L n η N es 0 * 2 ^ sr2lake0Zm L n η N es 1) := by
    rw [hE]; push_cast; rw [pow_add, pow_add, pow_add, pow_add]; ring
  rw [hpow]
  have hY1 : (1 : ℚ) ≤ (2 : ℚ) ^ d5 := one_le_pow₀ (by norm_num)
  have hYX : (2 : ℚ) ^ d5 ≤ (2 : ℚ) ^ (s2 + d5) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hntb : (sr2lagNTb lay : ℚ) ≤ (2 : ℚ) ^ (s2 + d5) := by
    have := sr2lake0pb_ntb lay
    rw [← hs2, show s2 + 5 * lay.dX + 5 * lay.dZ = s2 + d5 by omega] at this
    exact_mod_cast this
  have hX : ((17 ^ lay.dX : ℕ) : ℚ) ≤ (2 : ℚ) ^ d5 := by
    have := (sr2lake0pb_17 lay.dX).trans (Nat.pow_le_pow_right (by norm_num)
      (show 5 * lay.dX ≤ d5 by omega))
    exact_mod_cast this
  have hZ : ((17 ^ lay.dZ : ℕ) : ℚ) ≤ (2 : ℚ) ^ d5 := by
    have := (sr2lake0pb_17 lay.dZ).trans (Nat.pow_le_pow_right (by norm_num)
      (show 5 * lay.dZ ≤ d5 by omega))
    exact_mod_cast this
  calc (8 : ℚ) * sr2lakrMeanQ (sr2lagPot (sr2laktrT L n η N es inst π rd)) pre ≤ 8 * Bnd := by
        linarith
    _ < _ := sr2lake0pb_arith hY1 hYX (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
        h0 h1 (sr2lake0pb_Bq L n η N es 0) (sr2lake0pb_Bq L n η N es 1) (by positivity) hntb hX hZ

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, E0 pe: the fraction expressions (`ModSr2LayAffineKindRamE0PProg`)

Prefix `sr2lake0pr`. Two expressions of the verified expression language
(ModSr2LayNestedKindRamPeEx), run by `sr2lnkrex_meets` on the arguments
`[A_c0, A_c1, A_X, A_K, A_PI, LAY, MT, PARB, PB]`: `sr2lake0prEQ` returns `Q` and
`sr2lake0prEP` returns `8 P` (`sr2lake0pmQ`, `sr2lake0pmP`). Both share the prefix
`sr2lake0prPre` of `let`s: the header of the layout record, `M = max 1 μ_tot` from the mass table,
`z±` and the block counts `ns_j` from the param block, the exponents `E_p = Σ_j l_p[j] ns_j`, the
powers and the numerators/denominators.

**`sr2lake0pr_Q`**, **`sr2lake0pr_P`**: values, safety and time (`Sr2lnkrexG`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Inputs -/

/-- The values the expressions read. -/
structure Sr2lake0prIn where
  a0 : ℕ
  a1 : ℕ
  ax : ℕ
  ak : ℕ
  ai : ℕ
  LAY : ℕ
  MT : ℕ
  PARB : ℕ
  nB : ℕ
  mF : ℕ
  mO : ℕ
  RHO : ℕ
  rad : ℕ
  labS : ℕ
  labT : ℕ
  JT : ℕ
  M : ℕ
  zp0 : ℕ
  zm0 : ℕ
  zp1 : ℕ
  zm1 : ℕ
  ns : ℕ → ℕ

/-- The memory facts the expressions read. -/
structure Sr2lake0prMem (np0 nb : ℕ) (x : Sr2lake0prIn) (ν : ℕ → ℤ) : Prop where
  nB : ν (x.LAY + 0) = x.nB
  mF : ν (x.LAY + 8) = x.mF
  mO : ν (x.LAY + 9) = x.mO
  RHO : ν (x.LAY + 10) = x.RHO
  rad : ν (x.LAY + 17) = x.rad
  labS : ν (x.LAY + 18) = x.labS
  labT : ν (x.LAY + 19) = x.labT
  JT : ν (x.LAY + 27) = x.JT
  M : ν (x.MT + x.labS * x.labT) = x.M
  zp0 : ν (x.PARB + np0) = x.zp0
  zm0 : ν (x.PARB + (np0 + 1)) = x.zm0
  zp1 : ν (x.PARB + (np0 + 2)) = x.zp1
  zm1 : ν (x.PARB + (np0 + 3)) = x.zm1
  ns : ∀ j < nb, ν (x.PARB + 4 + j) = x.ns j

/-! ## 2. Derived values -/

section Vals

variable (nb : ℕ) (l0 l1 : List ℕ) (ck0 ck1 : ℕ) (x : Sr2lake0prIn)

/-- `Σ_{j<m} l[j] ns_j`. -/
def sr2lake0prLin (l : List ℕ) (ns : ℕ → ℕ) (m : ℕ) : ℕ := ∑ j ∈ range m, l.getD j 0 * ns j

/-- `17^RHO`. -/
def sr2lake0prDI : ℕ := ∏ _j ∈ range x.RHO, 17
/-- `(17 · 2^17)^mF`. -/
def sr2lake0prDX : ℕ := ∏ _j ∈ range x.mF, 17 * 2 ^ 17
/-- `2^(17 mO) · 17^RHO`. -/
def sr2lake0prDK : ℕ := 2 ^ (17 * x.mO) * sr2lake0prDI x
/-- The radix exponent `2 (mF + mO + 2 nB)`. -/
def sr2lake0prE1 : ℕ := x.mF + x.mO + (x.nB + x.nB) + (x.mF + x.mO + (x.nB + x.nB))
/-- The `17` exponent `mF + JT + RHO`. -/
def sr2lake0prE2 : ℕ := x.mF + x.JT + x.RHO
/-- `Π_β BDen β = rad^{E1} · 17^{E2}`. -/
def sr2lake0prBD : ℕ :=
  (∏ _j ∈ range (sr2lake0prE1 x), x.rad) * ∏ _j ∈ range (sr2lake0prE2 x), 17

/-- `d_c` for `p = 0`. -/
def sr2lake0prD0 : ℕ :=
  x.M * 2 ^ sr2lake0prLin l0 x.ns nb * sr2lake0prBD x * (x.labS * x.labT) * ck0 * 2 ^ x.zp0
/-- `d_c` for `p = 1`. -/
def sr2lake0prD1 : ℕ :=
  x.M * 2 ^ sr2lake0prLin l1 x.ns nb * sr2lake0prBD x * (x.labS * x.labT) * ck1 * 2 ^ x.zp1

/-- `Q`. -/
def sr2lake0prQ : ℕ :=
  sr2lake0pmQ (sr2lake0prD0 nb l0 ck0 x) (sr2lake0prD1 nb l1 ck1 x) (sr2lake0prDX x)
    (sr2lake0prDK x) (sr2lake0prDI x)

/-- `P`. -/
def sr2lake0prP : ℕ :=
  sr2lake0pmP (x.a0 * 2 ^ x.zm0) (x.a1 * 2 ^ x.zm1) x.ax x.ak x.ai
    (sr2lake0prD0 nb l0 ck0 x) (sr2lake0prD1 nb l1 ck1 x)
    (sr2lake0prDX x) (sr2lake0prDK x) (sr2lake0prDI x)

/-- The initial environment (the arguments). -/
def sr2lake0prEnv0 (PB : ℕ) : List ℕ := [x.a0, x.a1, x.ax, x.ak, x.ai, x.LAY, x.MT, x.PARB, PB]

/-- The environment after the prefix. -/
def sr2lake0prEnvF (PB : ℕ) : List ℕ :=
  sr2lake0prEnv0 x PB ++ [x.nB] ++ [x.mF] ++ [x.mO] ++ [x.RHO] ++ [x.rad] ++ [x.labS * x.labT] ++
    [x.JT] ++ [x.M] ++ [x.zp0] ++ [x.zm0] ++ [x.zp1] ++ [x.zm1] ++
    [sr2lake0prLin l0 x.ns nb] ++ [sr2lake0prLin l1 x.ns nb] ++ [sr2lake0prDI x] ++
    [sr2lake0prDX x] ++ [sr2lake0prDK x] ++ [sr2lake0prBD x] ++ [sr2lake0prD0 nb l0 ck0 x] ++
    [sr2lake0prD1 nb l1 ck1 x] ++ [x.a0 * 2 ^ x.zm0] ++ [x.a1 * 2 ^ x.zm1]

end Vals

/-! ## 3. The expressions -/

section Expr

open Sr2lnkrexE

/-- Header entry `h` of the layout record. -/
def sr2lake0prH (h : ℕ) : Sr2lnkrexE := .ld (.add (.v 5) (.c h))

/-- The sum `Σ_{j<nb} l[j] ns_j` (loop index at level `lv`). -/
def sr2lake0prSum (nb lv : ℕ) (l : List ℕ) : Sr2lnkrexE :=
  .red .sum (.c nb) (.c 0) (.mul (.tab l (.v lv)) (.ld (.add (.add (.v 7) (.c 4)) (.v lv))))

/-- `b^n` (`b` an expression of the outer environment). -/
def sr2lake0prPow (n b : Sr2lnkrexE) : Sr2lnkrexE := .red .prod n (.c 1) b

/-- `d_c` (levels: `E_p` at `le`, `z⁺_p` at `lz`). -/
def sr2lake0prDCe (le lz ck : ℕ) : Sr2lnkrexE :=
  .mul (.mul (.mul (.mul (.mul (.v 16) (.pow2 (.v le))) (.v 26)) (.v 14)) (.c ck)) (.pow2 (.v lz))

/-- The radix exponent expression. -/
def sr2lake0prE1e : Sr2lnkrexE :=
  .add (.add (.add (.v 10) (.v 11)) (.add (.v 9) (.v 9))) (.add (.add (.v 10) (.v 11)) (.add (.v 9) (.v 9)))

/-- **The shared prefix** (levels `9 … 30`), then `b`. -/
def sr2lake0prPre (np0 nb ck0 ck1 : ℕ) (l0 l1 : List ℕ) (b : Sr2lnkrexE) : Sr2lnkrexE :=
  .lett (sr2lake0prH 0) <| .lett (sr2lake0prH 8) <| .lett (sr2lake0prH 9) <|
  .lett (sr2lake0prH 10) <| .lett (sr2lake0prH 17) <|
  .lett (.mul (sr2lake0prH 18) (sr2lake0prH 19)) <| .lett (sr2lake0prH 27) <|
  .lett (.ld (.add (.v 6) (.v 14))) <|
  .lett (.ld (.add (.v 7) (.c np0))) <| .lett (.ld (.add (.v 7) (.c (np0 + 1)))) <|
  .lett (.ld (.add (.v 7) (.c (np0 + 2)))) <| .lett (.ld (.add (.v 7) (.c (np0 + 3)))) <|
  .lett (sr2lake0prSum nb 21 l0) <| .lett (sr2lake0prSum nb 22 l1) <|
  .lett (sr2lake0prPow (.v 12) (.c 17)) <| .lett (sr2lake0prPow (.v 10) (.c (17 * 2 ^ 17))) <|
  .lett (.mul (.pow2 (.mul (.c 17) (.v 11))) (.v 23)) <|
  .lett (.mul (sr2lake0prPow sr2lake0prE1e (.v 13))
    (sr2lake0prPow (.add (.add (.v 10) (.v 15)) (.v 12)) (.c 17))) <|
  .lett (sr2lake0prDCe 21 17 ck0) <| .lett (sr2lake0prDCe 22 19 ck1) <|
  .lett (.mul (.v 0) (.pow2 (.v 18))) <| .lett (.mul (.v 1) (.pow2 (.v 20))) <| b

/-- A product `a · b · c · d · e` of levels. -/
def sr2lake0prM5 (a b c d e : ℕ) : Sr2lnkrexE := .mul (.mul (.mul (.mul (.v a) (.v b)) (.v c)) (.v d)) (.v e)

/-- **`Q`**. -/
def sr2lake0prEQ (np0 nb ck0 ck1 : ℕ) (l0 l1 : List ℕ) : Sr2lnkrexE :=
  sr2lake0prPre np0 nb ck0 ck1 l0 l1 (sr2lake0prM5 27 28 24 25 23)

/-- **`8 P`**. -/
def sr2lake0prEP (np0 nb ck0 ck1 : ℕ) (l0 l1 : List ℕ) : Sr2lnkrexE :=
  sr2lake0prPre np0 nb ck0 ck1 l0 l1 (.mul (.c 8) (.add (.add (.add (.add
    (sr2lake0prM5 29 28 24 25 23) (sr2lake0prM5 27 30 24 25 23)) (sr2lake0prM5 27 28 2 25 23))
    (sr2lake0prM5 27 28 24 3 23)) (sr2lake0prM5 27 28 24 25 4)))

end Expr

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
# W16(a) affine kind RAM, E0 pe: the fraction expressions are right (`ModSr2LayAffineKindRamE0PG`)

Prefix `sr2lake0pg`. **`sr2lake0pg_Q`** / **`sr2lake0pg_P`**: at the argument environment,
`sr2lake0prEQ` has value `Q` and `sr2lake0prEP` has value `8 P`; both are safe and run in
`sr2lake0pgT` steps (`Sr2lnkrexG`), under the address, positivity and word hypotheses
`Sr2lake0pgOK` and the memory facts `Sr2lake0prMem`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- Index a concrete environment. -/
macro "e0pg_ix" : tactic => `(tactic| ((try delta sr2lake0prEnvF) <;> simp only [sr2lake0prEnv0,
  List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero, List.append_assoc]
  <;> first | done | rfl))

/-- The length of a concrete environment. -/
macro "e0pg_len" : tactic => `(tactic| ((try delta sr2lake0prEnvF) <;> simp only [sr2lake0prEnv0,
  List.length_append, List.length_cons, List.length_nil] <;> omega))

/-- The hypotheses of the fraction expressions. -/
structure Sr2lake0pgOK (W : ℤ) (S PB np0 nb ck0 ck1 : ℕ) (l0 l1 : List ℕ) (x : Sr2lake0prIn) :
    Prop where
  lay : x.LAY + 28 ≤ PB
  mt : x.MT + x.labS * x.labT < PB
  par : x.PARB + np0 + 4 ≤ PB
  par2 : x.PARB + 4 + nb ≤ PB
  pbS : PB ≤ S
  sW : (S : ℤ) ≤ W
  M1 : 1 ≤ x.M
  lS : 1 ≤ x.labS
  lT : 1 ≤ x.labT
  rad2 : 2 ≤ x.rad
  c0 : 1 ≤ ck0
  c1 : 1 ≤ ck1
  hl0 : l0.length = nb
  hl1 : l1.length = nb
  wQ : ((2 * sr2lake0prQ nb l0 l1 ck0 ck1 x + 1 : ℕ) : ℤ) ≤ W
  wP : ((8 * sr2lake0prP nb l0 l1 ck0 ck1 x : ℕ) : ℤ) ≤ W
  wz : ((2 ^ x.zm0 + x.zm0 + 2 ^ x.zm1 + x.zm1 + 1 : ℕ) : ℤ) ≤ W
  wc : ((17 * 2 ^ 17 + ck0 + ck1 + nb + 8 + l0.sum + l1.sum : ℕ) : ℤ) ≤ W
  wld : ((x.nB + x.mF + x.mO + x.RHO + x.rad + x.labS + x.labT + x.JT + x.M + x.zp0 + x.zm0 +
    x.zp1 + x.zm1 + ∑ j ∈ range nb, x.ns j : ℕ) : ℤ) ≤ W

/-- The time of the prefix. -/
def sr2lake0pgT (nb : ℕ) (l0 l1 : List ℕ) (x : Sr2lake0prIn) : ℕ :=
  6000 + 100 * (x.RHO + x.mF + sr2lake0prE1 x + sr2lake0prE2 x) +
    30 * (17 * x.mO + sr2lake0prLin l0 x.ns nb + sr2lake0prLin l1 x.ns nb + x.zp0 + x.zm0 +
      x.zp1 + x.zm1) + 2 * (nb * (15 * nb + 300))

section G

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lake0pg_vv {env : List ℕ} {k y : ℕ} (hk : k < env.length) (he : env.getD k 0 = y)
    (hW : (y : ℤ) ≤ W) : Sr2lnkrexG W S PB D ν (.v k) env y 15 := by
  subst he; exact Sr2lnkrexG.v hk hW


theorem sr2lake0pg_prod_const (c m : ℕ) : ∏ _j ∈ range m, c = c ^ m := by
  rw [prod_const, card_range]

theorem sr2lake0pg_lin_term {l : List ℕ} {ns : ℕ → ℕ} {m j : ℕ} (hj : j < m) :
    l.getD j 0 * ns j ≤ sr2lake0prLin l ns m :=
  single_le_sum (f := fun j => l.getD j 0 * ns j) (fun _ _ => Nat.zero_le _) (mem_range.2 hj)

theorem sr2lake0pg_getD_le_sum (l : List ℕ) (j : ℕ) : l.getD j 0 ≤ l.sum := by
  induction l generalizing j with
  | nil => simp
  | cons a t ih =>
    cases j with
    | zero => simp
    | succ j => have := ih j; simp only [List.getD_cons_succ, List.sum_cons]; omega

end G

/-! ## The arithmetic facts -/

section Facts

variable {nb ck0 ck1 : ℕ} {l0 l1 : List ℕ} {x : Sr2lake0prIn}

theorem sr2lake0pg_pos {np0 W S PB} (h : Sr2lake0pgOK W S PB np0 nb ck0 ck1 l0 l1 x) :
    1 ≤ sr2lake0prDI x ∧ 1 ≤ sr2lake0prDX x ∧ 1 ≤ sr2lake0prDK x ∧ 1 ≤ sr2lake0prBD x ∧
      1 ≤ sr2lake0prD0 nb l0 ck0 x ∧ 1 ≤ sr2lake0prD1 nb l1 ck1 x ∧
      1 ≤ (∏ _j ∈ range (sr2lake0prE1 x), x.rad) ∧ 1 ≤ ∏ _j ∈ range (sr2lake0prE2 x), 17 := by
  have hr := h.rad2; have hM := h.M1; have hS := h.lS; have hT := h.lT
  have hc0 := h.c0; have hc1 := h.c1
  simp only [sr2lake0prDI, sr2lake0prDX, sr2lake0prDK, sr2lake0prBD, sr2lake0prD0, sr2lake0prD1,
    sr2lake0pg_prod_const, Nat.one_le_iff_ne_zero, ne_eq, mul_eq_zero, pow_eq_zero_iff',
    not_or, not_and]
  omega


/-- Prefixes of a product of five factors (the last four at least `1`). -/
theorem sr2lake0pg_m5 (a b c d e : ℕ) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) :
    a ≤ a * b * c * d * e ∧ a * b ≤ a * b * c * d * e ∧ a * b * c ≤ a * b * c * d * e ∧
      a * b * c * d ≤ a * b * c * d * e := by
  have h4 : a * b * c * d ≤ a * b * c * d * e := Nat.le_mul_of_pos_right _ he
  have h3 : a * b * c ≤ a * b * c * d := Nat.le_mul_of_pos_right _ hd
  have h2 : a * b ≤ a * b * c := Nat.le_mul_of_pos_right _ hc
  have h1 : a ≤ a * b := Nat.le_mul_of_pos_right _ hb
  omega

/-- A factor of a product of five factors (the others at least `1`). -/
theorem sr2lake0pg_f5 (a b c d e : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : 1 ≤ e) : b ≤ a * b * c * d * e ∧ c ≤ a * b * c * d * e ∧ d ≤ a * b * c * d * e ∧
      e ≤ a * b * c * d * e := by
  obtain ⟨-, h2, h3, h4⟩ := sr2lake0pg_m5 a b c d e hb hc hd he
  have g2 : b ≤ a * b := Nat.le_mul_of_pos_left _ ha
  have g3 : c ≤ a * b * c := Nat.le_mul_of_pos_left _ (Nat.mul_pos ha hb)
  have g4 : d ≤ a * b * c * d := Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos ha hb) hc)
  have g5 : e ≤ a * b * c * d * e :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hb) hc) hd)
  omega

theorem sr2lake0pg_pow_le {c m j : ℕ} (hc : 1 ≤ c) (hj : j ≤ m) :
    ∏ _i ∈ range j, c ≤ ∏ _i ∈ range m, c := by
  rw [sr2lake0pg_prod_const, sr2lake0pg_prod_const]; exact Nat.pow_le_pow_right hc hj

theorem sr2lake0pg_lt_pow {c m : ℕ} (hc : 2 ≤ c) : m + 1 ≤ ∏ _i ∈ range m, c := by
  rw [sr2lake0pg_prod_const]
  have : m < 2 ^ m := Nat.lt_two_pow_self
  have : 2 ^ m ≤ c ^ m := Nat.pow_le_pow_left hc m
  omega

theorem sr2lake0pg_wz_le (a b : ℕ) : a ≤ 2 ^ a + a + 2 ^ b + b + 1 ∧ b ≤ 2 ^ a + a + 2 ^ b + b + 1 ∧
    2 ^ a + a + 1 ≤ 2 ^ a + a + 2 ^ b + b + 1 ∧ 2 ^ b + b + 1 ≤ 2 ^ a + a + 2 ^ b + b + 1 := by
  generalize 2 ^ a = A; generalize 2 ^ b = B; omega

theorem sr2lake0pg_one_le4 {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    1 ≤ a * b * c * d :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hb) hc) hd

theorem sr2lake0pg_fac {f O p : ℕ} (hp : p = f * O) (hO : 1 ≤ O) : f ≤ p := by
  rw [hp]; exact Nat.le_mul_of_pos_right _ hO

theorem sr2lake0pg_m2 (a b : ℕ) {c d e : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) :
    a * b ≤ a * b * c * d * e :=
  sr2lake0pg_fac (O := c * d * e) (by ring) (Nat.mul_pos (Nat.mul_pos hc hd) he)

theorem sr2lake0pg_m3 (a b c : ℕ) {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    a * b * c ≤ a * b * c * d * e :=
  sr2lake0pg_fac (O := d * e) (by ring) (Nat.mul_pos hd he)

theorem sr2lake0pg_m4 (a b c d : ℕ) {e : ℕ} (he : 1 ≤ e) :
    a * b * c * d ≤ a * b * c * d * e := Nat.le_mul_of_pos_right _ he

end Facts

/-! ## The prefix -/

section Pre

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {np0 nb ck0 ck1 : ℕ} {l0 l1 : List ℕ}
  {x : Sr2lake0prIn}

set_option maxHeartbeats 4000000 in
/-- **The prefix**: from the body at the full environment to the expression at the arguments. -/
theorem sr2lake0pg_pre (hm : Sr2lake0prMem np0 nb x ν)
    (h : Sr2lake0pgOK W S PB np0 nb ck0 ck1 l0 l1 x) {b : Sr2lnkrexE} {y tb : ℕ}
    (hb : Sr2lnkrexG W S PB D ν b (sr2lake0prEnvF nb l0 l1 ck0 ck1 x PB) y tb) :
    Sr2lnkrexG W S PB D ν (sr2lake0prPre np0 nb ck0 ck1 l0 l1 b) (sr2lake0prEnv0 x PB) y
      (tb + sr2lake0pgT nb l0 l1 x) := by
  obtain ⟨pI, pX, pK, pBD, p0, p1, pR, pT⟩ := sr2lake0pg_pos h
  have hlay := h.lay; have hmt := h.mt; have hpar := h.par; have hpar2 := h.par2
  have hpbS := h.pbS; have hrad := h.rad2; have hM := h.M1; have hlS := h.lS; have hlT := h.lT
  have hc0 := h.c0; have hc1 := h.c1
  have hBD : sr2lake0prBD x = (∏ _j ∈ range (sr2lake0prE1 x), x.rad) * (∏ _j ∈ range (sr2lake0prE2 x), 17) := rfl
  have hDK : sr2lake0prDK x = 2 ^ (17 * x.mO) * sr2lake0prDI x := rfl
  have hQe : (sr2lake0prQ nb l0 l1 ck0 ck1 x) = (sr2lake0prD0 nb l0 ck0 x) * (sr2lake0prD1 nb l1 ck1 x) * sr2lake0prDX x * sr2lake0prDK x * sr2lake0prDI x := rfl
  -- word bounds
  have wQ := h.wQ; have wP := h.wP; have wz := h.wz; have wc := h.wc; have wld := h.wld
  have hSW := h.sW
  have toW : ∀ v : ℕ, v ≤ (sr2lake0prQ nb l0 l1 ck0 ck1 x) → (v : ℤ) ≤ W := fun v hv =>
    le_trans (by exact_mod_cast (show v ≤ 2 * (sr2lake0prQ nb l0 l1 ck0 ck1 x) + 1 by omega)) h.wQ
  have toW2 : ∀ v : ℕ, 2 ^ v ≤ (sr2lake0prQ nb l0 l1 ck0 ck1 x) → ((2 ^ v + v + 1 : ℕ) : ℤ) ≤ W := fun v hv => by
    have : (v : ℤ) < 2 ^ v := by exact_mod_cast Nat.lt_two_pow_self
    have : ((2 ^ v : ℕ) : ℤ) ≤ (sr2lake0prQ nb l0 l1 ck0 ck1 x) := by exact_mod_cast hv
    have hw : ((2 * (sr2lake0prQ nb l0 l1 ck0 ck1 x) + 1 : ℕ) : ℤ) ≤ W := h.wQ
    push_cast at this hw ⊢; linarith
  have toA : ∀ v : ℕ, v < PB → (v : ℤ) ≤ W := fun v hv =>
    le_trans (by exact_mod_cast (show v ≤ S by omega)) h.sW
  have wns : ∀ j < nb, (x.ns j : ℤ) ≤ W := fun j hj => by
    have : x.ns j ≤ ∑ j ∈ range nb, x.ns j :=
      single_le_sum (f := x.ns) (fun _ _ => Nat.zero_le _) (mem_range.2 hj)
    exact le_trans (by exact_mod_cast (by omega)) h.wld
  -- the ≤ (sr2lake0prQ nb l0 l1 ck0 ck1 x) facts
  obtain ⟨f0, q2, q3, q4⟩ := sr2lake0pg_m5 (sr2lake0prD0 nb l0 ck0 x) (sr2lake0prD1 nb l1 ck1 x) (sr2lake0prDX x) (sr2lake0prDK x)
    (sr2lake0prDI x) p1 pX pK pI
  obtain ⟨f1, fX, fK, fI⟩ := sr2lake0pg_f5 (sr2lake0prD0 nb l0 ck0 x) (sr2lake0prD1 nb l1 ck1 x) (sr2lake0prDX x) (sr2lake0prDK x)
    (sr2lake0prDI x) p0 p1 pX pK pI
  rw [← hQe] at f0 q2 q3 q4 f1 fX fK fI
  have e2 : 1 ≤ 2 ^ (sr2lake0prLin l0 x.ns nb) := Nat.one_le_two_pow
  have e2' : 1 ≤ 2 ^ (sr2lake0prLin l1 x.ns nb) := Nat.one_le_two_pow
  have z0 : 1 ≤ 2 ^ x.zp0 := Nat.one_le_two_pow
  have z1 : 1 ≤ 2 ^ x.zp1 := Nat.one_le_two_pow
  have hST1 : 1 ≤ (x.labS * x.labT) := Nat.mul_pos hlS hlT
  have hD0e : (sr2lake0prD0 nb l0 ck0 x) = x.M * 2 ^ (sr2lake0prLin l0 x.ns nb) * (sr2lake0prBD x) * (x.labS * x.labT) * ck0 * 2 ^ x.zp0 := rfl
  have hD1e : (sr2lake0prD1 nb l1 ck1 x) = x.M * 2 ^ (sr2lake0prLin l1 x.ns nb) * (sr2lake0prBD x) * (x.labS * x.labT) * ck1 * 2 ^ x.zp1 := rfl
  obtain ⟨d0a, d0b, d0c, d0d⟩ := sr2lake0pg_m5 (x.M * 2 ^ (sr2lake0prLin l0 x.ns nb)) (sr2lake0prBD x) (x.labS * x.labT) ck0 (2 ^ x.zp0) pBD hST1
    hc0 z0
  obtain ⟨d0f2, d0f3, d0f4, d0f5⟩ := sr2lake0pg_f5 (x.M * 2 ^ (sr2lake0prLin l0 x.ns nb)) (sr2lake0prBD x) (x.labS * x.labT) ck0 (2 ^ x.zp0)
    (Nat.mul_pos hM e2) pBD hST1 hc0 z0
  obtain ⟨d1a, d1b, d1c, d1d⟩ := sr2lake0pg_m5 (x.M * 2 ^ (sr2lake0prLin l1 x.ns nb)) (sr2lake0prBD x) (x.labS * x.labT) ck1 (2 ^ x.zp1) pBD hST1
    hc1 z1
  obtain ⟨d1f2, d1f3, d1f4, d1f5⟩ := sr2lake0pg_f5 (x.M * 2 ^ (sr2lake0prLin l1 x.ns nb)) (sr2lake0prBD x) (x.labS * x.labT) ck1 (2 ^ x.zp1)
    (Nat.mul_pos hM e2') pBD hST1 hc1 z1
  rw [← hD0e] at d0a d0b d0c d0d d0f2 d0f3 d0f4 d0f5
  rw [← hD1e] at d1a d1b d1c d1d d1f2 d1f3 d1f4 d1f5
  have hME0 : 2 ^ (sr2lake0prLin l0 x.ns nb) ≤ x.M * 2 ^ (sr2lake0prLin l0 x.ns nb) := Nat.le_mul_of_pos_left _ hM
  have hME1 : 2 ^ (sr2lake0prLin l1 x.ns nb) ≤ x.M * 2 ^ (sr2lake0prLin l1 x.ns nb) := Nat.le_mul_of_pos_left _ hM
  have hMM : x.M ≤ x.M * 2 ^ (sr2lake0prLin l0 x.ns nb) := Nat.le_mul_of_pos_right _ e2
  have hRT : (∏ _j ∈ range (sr2lake0prE1 x), x.rad) ≤ (∏ _j ∈ range (sr2lake0prE1 x), x.rad) * (∏ _j ∈ range (sr2lake0prE2 x), 17) := Nat.le_mul_of_pos_right _ pT
  have hTT : (∏ _j ∈ range (sr2lake0prE2 x), 17) ≤ (∏ _j ∈ range (sr2lake0prE1 x), x.rad) * (∏ _j ∈ range (sr2lake0prE2 x), 17) := Nat.le_mul_of_pos_left _ pR
  have hKK : 2 ^ (17 * x.mO) ≤ sr2lake0prDK x := Nat.le_mul_of_pos_right _ pI
  have hE0Q : (sr2lake0prLin l0 x.ns nb) + 1 ≤ (sr2lake0prQ nb l0 l1 ck0 ck1 x) := by have : (sr2lake0prLin l0 x.ns nb) < 2 ^ (sr2lake0prLin l0 x.ns nb) := Nat.lt_two_pow_self; omega
  have hE1Q : (sr2lake0prLin l1 x.ns nb) + 1 ≤ (sr2lake0prQ nb l0 l1 ck0 ck1 x) := by have : (sr2lake0prLin l1 x.ns nb) < 2 ^ (sr2lake0prLin l1 x.ns nb) := Nat.lt_two_pow_self; omega
  have hcQ : ∀ v : ℕ, v ≤ 17 * 2 ^ 17 + ck0 + ck1 + nb + 8 + l0.sum + l1.sum → (v : ℤ) ≤ W :=
    fun v hv => le_trans (by exact_mod_cast hv) h.wc
  have hBDQ : sr2lake0prBD x ≤ (sr2lake0prQ nb l0 l1 ck0 ck1 x) := by omega
  have hns := hm.ns
  have wL : (x.LAY : ℤ) ≤ W := toA _ (by omega)
  have wMT : (x.MT : ℤ) ≤ W := toA _ (by omega)
  have wPA : (x.PARB : ℤ) ≤ W := toA _ (by omega)
  have wl : ∀ v : ℕ, v ≤ x.nB + x.mF + x.mO + x.RHO + x.rad + x.labS + x.labT + x.JT + x.M +
      x.zp0 + x.zm0 + x.zp1 + x.zm1 → (v : ℤ) ≤ W := fun v hv =>
    le_trans (by exact_mod_cast (show v ≤ _ + ∑ j ∈ range nb, x.ns j from
      le_trans hv (Nat.le_add_right _ _))) h.wld
  -- a header read
  have Hd : ∀ (env : List ℕ) (k : ℕ) (hk : k ≤ 27) (val : ℕ) (hv : ν (x.LAY + k) = val)
      (hval : (val : ℤ) ≤ W), env.getD 5 0 = x.LAY → 5 < env.length →
      Sr2lnkrexG W S PB D ν (sr2lake0prH k) env val (15 + 10 + 20 + 15) := by
    intro env k hk val hv hval he hl
    exact Sr2lnkrexG.ldv (Sr2lnkrexG.add (sr2lake0pg_vv hl he wL) (Sr2lnkrexG.c (hcQ _ (by omega)))
      (toA _ (by omega))) (by omega) (Or.inl (by omega)) hv hval
  -- the powers
  have lI : x.RHO + 1 ≤ sr2lake0prDI x := sr2lake0pg_lt_pow (by norm_num)
  have lX : x.mF + 1 ≤ sr2lake0prDX x := sr2lake0pg_lt_pow (by norm_num)
  have lR : sr2lake0prE1 x + 1 ≤ (∏ _j ∈ range (sr2lake0prE1 x), x.rad) := sr2lake0pg_lt_pow hrad
  have lT : sr2lake0prE2 x + 1 ≤ (∏ _j ∈ range (sr2lake0prE2 x), 17) := sr2lake0pg_lt_pow (by norm_num)
  have hE1d : sr2lake0prE1 x = x.mF + x.mO + (x.nB + x.nB) + (x.mF + x.mO + (x.nB + x.nB)) := rfl
  have hE2d : sr2lake0prE2 x = x.mF + x.JT + x.RHO := rfl
  have hmO : 17 * x.mO < 2 ^ (17 * x.mO) := Nat.lt_two_pow_self
  -- the class numerators
  have hPe : sr2lake0prP nb l0 l1 ck0 ck1 x =
      x.a0 * 2 ^ x.zm0 * sr2lake0prD1 nb l1 ck1 x * sr2lake0prDX x * sr2lake0prDK x * sr2lake0prDI x +
      sr2lake0prD0 nb l0 ck0 x * (x.a1 * 2 ^ x.zm1) * sr2lake0prDX x * sr2lake0prDK x * sr2lake0prDI x +
      sr2lake0prD0 nb l0 ck0 x * sr2lake0prD1 nb l1 ck1 x * x.ax * sr2lake0prDK x * sr2lake0prDI x +
      sr2lake0prD0 nb l0 ck0 x * sr2lake0prD1 nb l1 ck1 x * sr2lake0prDX x * x.ak * sr2lake0prDI x +
      sr2lake0prD0 nb l0 ck0 x * sr2lake0prD1 nb l1 ck1 x * sr2lake0prDX x * sr2lake0prDK x * x.ai := rfl
  have toWP : ∀ v : ℕ, v ≤ sr2lake0prP nb l0 l1 ck0 ck1 x → (v : ℤ) ≤ W := fun v hv =>
    le_trans (by exact_mod_cast (show v ≤ 8 * sr2lake0prP nb l0 l1 ck0 ck1 x by omega)) h.wP
  have n0a : x.a0 * 2 ^ x.zm0 ≤ x.a0 * 2 ^ x.zm0 * sr2lake0prD1 nb l1 ck1 x * sr2lake0prDX x *
      sr2lake0prDK x * sr2lake0prDI x :=
    sr2lake0pg_fac (O := sr2lake0prD1 nb l1 ck1 x * sr2lake0prDX x * sr2lake0prDK x * sr2lake0prDI x)
      (by ring) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p1 pX) pK) pI)
  have hn1 : x.a1 * 2 ^ x.zm1 ≤ sr2lake0prD0 nb l0 ck0 x * (x.a1 * 2 ^ x.zm1) * sr2lake0prDX x *
      sr2lake0prDK x * sr2lake0prDI x :=
    sr2lake0pg_fac (O := sr2lake0prD0 nb l0 ck0 x * sr2lake0prDX x * sr2lake0prDK x * sr2lake0prDI x)
      (by ring) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p0 pX) pK) pI)
  have za : x.a0 ≤ x.a0 * 2 ^ x.zm0 := Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
  have zb : x.a1 ≤ x.a1 * 2 ^ x.zm1 := Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
  have wzm0 : (x.zm0 : ℤ) ≤ W := le_trans (by exact_mod_cast (sr2lake0pg_wz_le x.zm0 x.zm1).1) h.wz
  have wzm1 : (x.zm1 : ℤ) ≤ W := le_trans (by exact_mod_cast (sr2lake0pg_wz_le x.zm0 x.zm1).2.1) h.wz
  have wpz0 : ((2 ^ x.zm0 + x.zm0 + 1 : ℕ) : ℤ) ≤ W := le_trans (by exact_mod_cast (sr2lake0pg_wz_le x.zm0 x.zm1).2.2.1) h.wz
  have wpz1 : ((2 ^ x.zm1 + x.zm1 + 1 : ℕ) : ℤ) ≤ W := le_trans (by exact_mod_cast (sr2lake0pg_wz_le x.zm0 x.zm1).2.2.2) h.wz
  -- the exponents
  have Hs : ∀ (env : List ℕ) (lv : ℕ) (hlv : env.length = lv) (l : List ℕ) (hl : l.length = nb)
      (hle : ∀ j < nb, l.getD j 0 * x.ns j ≤ sr2lake0prLin l x.ns nb)
      (hQ' : sr2lake0prLin l x.ns nb + 1 ≤ (sr2lake0prQ nb l0 l1 ck0 ck1 x)) (hsum : l.sum ≤ l0.sum + l1.sum),
      env.getD 7 0 = x.PARB → 7 < env.length →
      Sr2lnkrexG W S PB D ν (sr2lake0prSum nb lv l) env (sr2lake0prLin l x.ns nb)
        (10 + 10 + 30 + nb * (15 * nb + 200 + 50)) := by
    intro env lv hlv l hl hle hQ' hsum he7 hl7
    subst hlv
    have hbody : ∀ j < nb, Sr2lnkrexG W S PB D ν
        (.mul (.tab l (.v env.length)) (.ld (.add (.add (.v 7) (.c 4)) (.v env.length))))
        (env ++ [j]) (l.getD j 0 * x.ns j) (15 * nb + 200) := by
      intro j hj
      have hjv : (j : ℤ) ≤ W := toA _ (by omega)
      have hv := sr2lake0pg_vv (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [j])
        (k := env.length) (y := j) (by simp) (by simp) hjv
      refine Sr2lnkrexG.mono (Sr2lnkrexG.mul (Sr2lnkrexG.tab hv (fun z hz => hcQ _ (by
          have := List.le_sum_of_mem hz; omega)) (by rw [hl]; exact hcQ _ (by omega)))
        (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.add
          (sr2lake0pg_vv (by simp; omega) (by rw [List.getD_append _ _ _ _ hl7]; exact he7) wPA)
          (Sr2lnkrexG.c (hcQ _ (by omega))) (toA _ (by omega))) hv (toA _ (by omega)))
          (by omega) (Or.inl (by omega)) (hns j hj) (wns j hj))
        (toW _ (by have := hle j hj; omega))) (by rw [hl]; omega)
    refine Sr2lnkrexG.sum (fun j => l.getD j 0 * x.ns j) (Sr2lnkrexG.c (hcQ _ (by omega)))
      (by have := hcQ (nb + 1) (by omega); push_cast at this; exact this) hbody
      (toW _ (show ∑ j ∈ range nb, l.getD j 0 * x.ns j ≤ (sr2lake0prQ nb l0 l1 ck0 ck1 x) by unfold sr2lake0prLin at hQ'; omega))
  unfold sr2lake0prPre
  apply Sr2lnkrexG.mono
  case h =>
    apply Sr2lnkrexG.lett
    · refine (Hd _ 0 (by norm_num) _ hm.nB (wl _ (by omega)) ?_ ?_)
      all_goals first | e0pg_ix | e0pg_len
    apply Sr2lnkrexG.lett
    · refine (Hd _ 8 (by norm_num) _ hm.mF (wl _ (by omega)) ?_ ?_)
      all_goals first | e0pg_ix | e0pg_len
    apply Sr2lnkrexG.lett
    · refine (Hd _ 9 (by norm_num) _ hm.mO (wl _ (by omega)) ?_ ?_)
      all_goals first | e0pg_ix | e0pg_len
    apply Sr2lnkrexG.lett
    · refine (Hd _ 10 (by norm_num) _ hm.RHO (wl _ (by omega)) ?_ ?_)
      all_goals first | e0pg_ix | e0pg_len
    apply Sr2lnkrexG.lett
    · refine (Hd _ 17 (by norm_num) _ hm.rad (wl _ (by omega)) ?_ ?_)
      all_goals first | e0pg_ix | e0pg_len
    apply Sr2lnkrexG.lett
    · refine (Sr2lnkrexG.mul
          (Hd _ 18 (by norm_num) _ hm.labS (wl _ (by omega)) ?_ ?_)
          (Hd _ 19 (by norm_num) _ hm.labT (wl _ (by omega)) ?_ ?_)
          (toW _ (by omega)))
      all_goals first | e0pg_ix | e0pg_len
    apply Sr2lnkrexG.lett
    · refine (Hd _ 27 (by norm_num) _ hm.JT (wl _ (by omega)) ?_ ?_)
      all_goals first | e0pg_ix | e0pg_len
    apply Sr2lnkrexG.lett
    · refine (Sr2lnkrexG.ldv (Sr2lnkrexG.add
          (sr2lake0pg_vv ?_ ?_ wMT)
          (sr2lake0pg_vv (y := (x.labS * x.labT)) ?_ ?_ (toW _ (by omega))) (toA _ hmt))
          (by omega) (Or.inl hmt) hm.M (wl _ (by omega)))
      all_goals first | e0pg_ix | e0pg_len
    apply Sr2lnkrexG.lett
    · refine (Sr2lnkrexG.ldv (Sr2lnkrexG.add
          (sr2lake0pg_vv ?_ ?_ wPA) (Sr2lnkrexG.c (toA _ (by omega)))
          (toA _ (by omega))) (by omega) (Or.inl (by omega)) hm.zp0 (wl _ (by omega)))
      all_goals first | e0pg_ix | e0pg_len
    apply Sr2lnkrexG.lett
    · refine (Sr2lnkrexG.ldv (Sr2lnkrexG.add
          (sr2lake0pg_vv ?_ ?_ wPA) (Sr2lnkrexG.c (toA _ (by omega)))
          (toA _ (by omega))) (by omega) (Or.inl (by omega)) hm.zm0 (wl _ (by omega)))
      all_goals first | e0pg_ix | e0pg_len
    apply Sr2lnkrexG.lett
    · refine (Sr2lnkrexG.ldv (Sr2lnkrexG.add
          (sr2lake0pg_vv ?_ ?_ wPA) (Sr2lnkrexG.c (toA _ (by omega)))
          (toA _ (by omega))) (by omega) (Or.inl (by omega)) hm.zp1 (wl _ (by omega)))
      all_goals first | e0pg_ix | e0pg_len
    apply Sr2lnkrexG.lett
    · refine (Sr2lnkrexG.ldv (Sr2lnkrexG.add
          (sr2lake0pg_vv ?_ ?_ wPA) (Sr2lnkrexG.c (toA _ (by omega)))
          (toA _ (by omega))) (by omega) (Or.inl (by omega)) hm.zm1 (wl _ (by omega)))
      all_goals first | e0pg_ix | e0pg_len
    apply Sr2lnkrexG.lett
    · refine (Hs _ 21 ?_ l0 h.hl0 (fun j hj => sr2lake0pg_lin_term hj) hE0Q (by omega)
          ?_ ?_)
      all_goals first | e0pg_ix | e0pg_len
    apply Sr2lnkrexG.lett
    · refine (Hs _ 22 ?_ l1 h.hl1 (fun j hj => sr2lake0pg_lin_term hj) hE1Q (by omega)
          ?_ ?_)
      all_goals first | e0pg_ix | e0pg_len
    apply Sr2lnkrexG.lett
    · refine (Sr2lnkrexG.prod (fun _ => 17)
          (sr2lake0pg_vv (y := x.RHO) ?_ ?_ (wl _ (by omega)))
          (by have := toW _ (show x.RHO + 1 ≤ (sr2lake0prQ nb l0 l1 ck0 ck1 x) by omega); push_cast at this; exact this)
          (fun j hj => Sr2lnkrexG.c (hcQ _ (by omega)))
          (fun j hj => toW _ (le_trans (sr2lake0pg_pow_le (by norm_num) hj) fI)))
      all_goals first | e0pg_ix | e0pg_len
    apply Sr2lnkrexG.lett
    · refine (Sr2lnkrexG.prod (fun _ => 17 * 2 ^ 17)
          (sr2lake0pg_vv (y := x.mF) ?_ ?_ (wl _ (by omega)))
          (by have := toW _ (show x.mF + 1 ≤ (sr2lake0prQ nb l0 l1 ck0 ck1 x) by omega); push_cast at this; exact this)
          (fun j hj => Sr2lnkrexG.c (hcQ _ (by omega)))
          (fun j hj => toW _ (le_trans (sr2lake0pg_pow_le (by norm_num) hj) fX)))
      all_goals first | e0pg_ix | e0pg_len
    apply Sr2lnkrexG.lett
    · refine (Sr2lnkrexG.mul (Sr2lnkrexG.pow2 (Sr2lnkrexG.mul
            (Sr2lnkrexG.c (hcQ 17 (by omega)))
            (sr2lake0pg_vv (y := x.mO) ?_ ?_ (wl _ (by omega)))
            (toW _ (by omega))) (toW2 _ (by omega)))
          (sr2lake0pg_vv (y := sr2lake0prDI x) ?_ ?_ (toW _ fI))
          (toW _ fK))
      all_goals first | e0pg_ix | e0pg_len
    apply Sr2lnkrexG.lett
    · refine (Sr2lnkrexG.mul
          (Sr2lnkrexG.prod (fun _ => x.rad)
            (Sr2lnkrexG.add
              (Sr2lnkrexG.add (Sr2lnkrexG.add
                (sr2lake0pg_vv (y := x.mF) ?_ ?_ (wl _ (by omega)))
                (sr2lake0pg_vv (y := x.mO) ?_ ?_ (wl _ (by omega)))
                (toW _ (by omega)))
                (Sr2lnkrexG.add
                  (sr2lake0pg_vv (y := x.nB) ?_ ?_ (wl _ (by omega)))
                  (sr2lake0pg_vv (y := x.nB) ?_ ?_ (wl _ (by omega)))
                  (toW _ (by omega))) (toW _ (by omega)))
              (Sr2lnkrexG.add (Sr2lnkrexG.add
                (sr2lake0pg_vv (y := x.mF) ?_ ?_ (wl _ (by omega)))
                (sr2lake0pg_vv (y := x.mO) ?_ ?_ (wl _ (by omega)))
                (toW _ (by omega)))
                (Sr2lnkrexG.add
                  (sr2lake0pg_vv (y := x.nB) ?_ ?_ (wl _ (by omega)))
                  (sr2lake0pg_vv (y := x.nB) ?_ ?_ (wl _ (by omega)))
                  (toW _ (by omega))) (toW _ (by omega)))
              (toW _ (by omega)))
            (by have := toW _ (show sr2lake0prE1 x + 1 ≤ (sr2lake0prQ nb l0 l1 ck0 ck1 x) by omega); push_cast at this; exact this)
            (fun j hj => sr2lake0pg_vv (y := x.rad) ?_ ?_ (wl _ (by omega)))
            (fun j hj => toW _ (le_trans (sr2lake0pg_pow_le (m := sr2lake0prE1 x) (by omega) hj) (by omega))))
          (Sr2lnkrexG.prod (fun _ => 17)
            (Sr2lnkrexG.add (Sr2lnkrexG.add
                (sr2lake0pg_vv (y := x.mF) ?_ ?_ (wl _ (by omega)))
                (sr2lake0pg_vv (y := x.JT) ?_ ?_ (wl _ (by omega)))
                (toW _ (by omega)))
              (sr2lake0pg_vv (y := x.RHO) ?_ ?_ (wl _ (by omega)))
              (toW _ (by omega)))
            (by have := toW _ (show sr2lake0prE2 x + 1 ≤ (sr2lake0prQ nb l0 l1 ck0 ck1 x) by omega); push_cast at this; exact this)
            (fun j hj => Sr2lnkrexG.c (hcQ _ (by omega)))
            (fun j hj => toW _ (le_trans (sr2lake0pg_pow_le (m := sr2lake0prE2 x) (by norm_num) hj) (by omega))))
          (toW _ hBDQ))
      all_goals first | e0pg_ix | e0pg_len
    -- the class denominators
    apply Sr2lnkrexG.lett
    · refine (Sr2lnkrexG.mul (Sr2lnkrexG.mul (Sr2lnkrexG.mul (Sr2lnkrexG.mul
          (Sr2lnkrexG.mul (sr2lake0pg_vv (y := x.M) ?_ ?_ (wl _ (by omega)))
            (Sr2lnkrexG.pow2 (sr2lake0pg_vv (y := (sr2lake0prLin l0 x.ns nb)) ?_ ?_
              (toW _ (by omega))) (toW2 _ (by omega))) (toW _ (by omega)))
            (sr2lake0pg_vv (y := sr2lake0prBD x) ?_ ?_ (toW _ (by omega)))
            (toW _ (by omega)))
            (sr2lake0pg_vv (y := (x.labS * x.labT)) ?_ ?_ (toW _ (by omega)))
            (toW _ (by omega)))
            (Sr2lnkrexG.c (hcQ _ (by omega))) (toW _ (by omega)))
          (Sr2lnkrexG.pow2 (sr2lake0pg_vv (y := x.zp0) ?_ ?_
            (wl _ (by omega))) (toW2 _ (by omega))) (toW _ (by omega)))
      all_goals first | e0pg_ix | e0pg_len
    apply Sr2lnkrexG.lett
    · refine (Sr2lnkrexG.mul (Sr2lnkrexG.mul (Sr2lnkrexG.mul (Sr2lnkrexG.mul
          (Sr2lnkrexG.mul (sr2lake0pg_vv (y := x.M) ?_ ?_ (wl _ (by omega)))
            (Sr2lnkrexG.pow2 (sr2lake0pg_vv (y := (sr2lake0prLin l1 x.ns nb)) ?_ ?_
              (toW _ (by omega))) (toW2 _ (by omega))) (toW _ (by omega)))
            (sr2lake0pg_vv (y := sr2lake0prBD x) ?_ ?_ (toW _ (by omega)))
            (toW _ (by omega)))
            (sr2lake0pg_vv (y := (x.labS * x.labT)) ?_ ?_ (toW _ (by omega)))
            (toW _ (by omega)))
            (Sr2lnkrexG.c (hcQ _ (by omega))) (toW _ (by omega)))
          (Sr2lnkrexG.pow2 (sr2lake0pg_vv (y := x.zp1) ?_ ?_
            (wl _ (by omega))) (toW2 _ (by omega))) (toW _ (by omega)))
      all_goals first | e0pg_ix | e0pg_len
    apply Sr2lnkrexG.lett
    · refine (Sr2lnkrexG.mul
          (sr2lake0pg_vv (y := x.a0) ?_ ?_ (toWP _ (by omega)))
          (Sr2lnkrexG.pow2 (sr2lake0pg_vv (y := x.zm0) ?_ ?_ wzm0) wpz0)
          (toWP _ (by omega)))
      all_goals first | e0pg_ix | e0pg_len
    apply Sr2lnkrexG.lett
    · refine (Sr2lnkrexG.mul
          (sr2lake0pg_vv (y := x.a1) ?_ ?_ (toWP _ (by omega)))
          (Sr2lnkrexG.pow2 (sr2lake0pg_vv (y := x.zm1) ?_ ?_ wzm1) wpz1)
          (toWP _ (by omega)))
      all_goals first | e0pg_ix | e0pg_len
    exact hb
  case ht =>
    simp only [sr2lake0pgT, sr2lake0prE1, sr2lake0prE2]
    ring_nf
    omega
end Pre

/-! ## The bodies -/

section Body

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {np0 nb ck0 ck1 : ℕ} {l0 l1 : List ℕ}
  {x : Sr2lake0prIn}

/-- The value facts of the bodies. -/
theorem sr2lake0pg_facts (h : Sr2lake0pgOK W S PB np0 nb ck0 ck1 l0 l1 x) :
    (∀ v : ℕ, v ≤ sr2lake0prQ nb l0 l1 ck0 ck1 x → (v : ℤ) ≤ W) ∧
    (∀ v : ℕ, v ≤ 8 * sr2lake0prP nb l0 l1 ck0 ck1 x → (v : ℤ) ≤ W) ∧
    1 ≤ sr2lake0prDI x ∧ 1 ≤ sr2lake0prDX x ∧ 1 ≤ sr2lake0prDK x ∧
      1 ≤ sr2lake0prD0 nb l0 ck0 x ∧ 1 ≤ sr2lake0prD1 nb l1 ck1 x := by
  obtain ⟨pI, pX, pK, -, p0, p1, -, -⟩ := sr2lake0pg_pos h
  refine ⟨fun v hv => le_trans (by exact_mod_cast (show v ≤ 2 * _ + 1 by omega)) h.wQ,
    fun v hv => le_trans (by exact_mod_cast hv) h.wP, pI, pX, pK, p0, p1⟩

/-- **`Q`.** -/
theorem sr2lake0pg_Q (hm : Sr2lake0prMem np0 nb x ν) (h : Sr2lake0pgOK W S PB np0 nb ck0 ck1 l0 l1 x) :
    Sr2lnkrexG W S PB D ν (sr2lake0prEQ np0 nb ck0 ck1 l0 l1) (sr2lake0prEnv0 x PB)
      (sr2lake0prQ nb l0 l1 ck0 ck1 x) (200 + sr2lake0pgT nb l0 l1 x) := by
  obtain ⟨toW, -, pI, pX, pK, p0, p1⟩ := sr2lake0pg_facts h
  refine sr2lake0pg_pre hm h ?_
  have hQ : sr2lake0prQ nb l0 l1 ck0 ck1 x = sr2lake0prD0 nb l0 ck0 x * sr2lake0prD1 nb l1 ck1 x *
    sr2lake0prDX x * sr2lake0prDK x * sr2lake0prDI x := rfl
  have q2 := sr2lake0pg_m2 (sr2lake0prD0 nb l0 ck0 x) (sr2lake0prD1 nb l1 ck1 x) pX pK pI
  have q3 := sr2lake0pg_m3 (sr2lake0prD0 nb l0 ck0 x) (sr2lake0prD1 nb l1 ck1 x)
    (sr2lake0prDX x) pK pI
  have q4 := sr2lake0pg_m4 (sr2lake0prD0 nb l0 ck0 x) (sr2lake0prD1 nb l1 ck1 x)
    (sr2lake0prDX x) (sr2lake0prDK x) pI
  have f0 := sr2lake0pg_fac (f := sr2lake0prD0 nb l0 ck0 x)
    (O := sr2lake0prD1 nb l1 ck1 x * sr2lake0prDX x * sr2lake0prDK x * sr2lake0prDI x)
    (hQ.trans (by ring)) (sr2lake0pg_one_le4 p1 pX pK pI)
  have f1 := sr2lake0pg_fac (f := sr2lake0prD1 nb l1 ck1 x)
    (O := sr2lake0prD0 nb l0 ck0 x * sr2lake0prDX x * sr2lake0prDK x * sr2lake0prDI x)
    (hQ.trans (by ring)) (sr2lake0pg_one_le4 p0 pX pK pI)
  have fX := sr2lake0pg_fac (f := sr2lake0prDX x)
    (O := sr2lake0prD0 nb l0 ck0 x * sr2lake0prD1 nb l1 ck1 x * sr2lake0prDK x * sr2lake0prDI x)
    (hQ.trans (by ring)) (sr2lake0pg_one_le4 p0 p1 pK pI)
  have fK := sr2lake0pg_fac (f := sr2lake0prDK x)
    (O := sr2lake0prD0 nb l0 ck0 x * sr2lake0prD1 nb l1 ck1 x * sr2lake0prDX x * sr2lake0prDI x)
    (hQ.trans (by ring)) (sr2lake0pg_one_le4 p0 p1 pX pI)
  have fI := sr2lake0pg_fac (f := sr2lake0prDI x)
    (O := sr2lake0prD0 nb l0 ck0 x * sr2lake0prD1 nb l1 ck1 x * sr2lake0prDX x * sr2lake0prDK x)
    (hQ.trans (by ring)) (sr2lake0pg_one_le4 p0 p1 pX pK)
  rw [← hQ] at q2 q3 q4
  have hl : ∀ k, k < 31 → k < (sr2lake0prEnvF nb l0 l1 ck0 ck1 x PB).length := fun k hk => by
    delta sr2lake0prEnvF
    simp only [sr2lake0prEnv0, List.length_append, List.length_cons, List.length_nil]; omega
  refine Sr2lnkrexG.mono (Sr2lnkrexG.mul (Sr2lnkrexG.mul (Sr2lnkrexG.mul (Sr2lnkrexG.mul
    (sr2lake0pg_vv (hl 27 (by norm_num)) (by e0pg_ix) (toW _ f0))
    (sr2lake0pg_vv (hl 28 (by norm_num)) (by e0pg_ix) (toW _ f1)) (toW _ q2))
    (sr2lake0pg_vv (hl 24 (by norm_num)) (by e0pg_ix) (toW _ fX)) (toW _ q3))
    (sr2lake0pg_vv (hl 25 (by norm_num)) (by e0pg_ix) (toW _ fK)) (toW _ q4))
    (sr2lake0pg_vv (hl 23 (by norm_num)) (by e0pg_ix) (toW _ fI)) (toW _ le_rfl)) (by norm_num)

/-- **`8 P`.** -/
theorem sr2lake0pg_P (hm : Sr2lake0prMem np0 nb x ν) (h : Sr2lake0pgOK W S PB np0 nb ck0 ck1 l0 l1 x) :
    Sr2lnkrexG W S PB D ν (sr2lake0prEP np0 nb ck0 ck1 l0 l1) (sr2lake0prEnv0 x PB)
      (8 * sr2lake0prP nb l0 l1 ck0 ck1 x) (1000 + sr2lake0pgT nb l0 l1 x) := by
  obtain ⟨-, toW, pI, pX, pK, p0, p1⟩ := sr2lake0pg_facts h
  refine sr2lake0pg_pre hm h ?_
  have hP : sr2lake0prP nb l0 l1 ck0 ck1 x = (x.a0 * 2 ^ x.zm0) * (sr2lake0prD1 nb l1 ck1 x) * (sr2lake0prDX x) * (sr2lake0prDK x) * (sr2lake0prDI x) + (sr2lake0prD0 nb l0 ck0 x) * (x.a1 * 2 ^ x.zm1) * (sr2lake0prDX x) * (sr2lake0prDK x) * (sr2lake0prDI x) +
      (sr2lake0prD0 nb l0 ck0 x) * (sr2lake0prD1 nb l1 ck1 x) * x.ax * (sr2lake0prDK x) * (sr2lake0prDI x) + (sr2lake0prD0 nb l0 ck0 x) * (sr2lake0prD1 nb l1 ck1 x) * (sr2lake0prDX x) * x.ak * (sr2lake0prDI x) + (sr2lake0prD0 nb l0 ck0 x) * (sr2lake0prD1 nb l1 ck1 x) * (sr2lake0prDX x) * (sr2lake0prDK x) * x.ai := rfl
  have hl : ∀ k, k < 31 → k < (sr2lake0prEnvF nb l0 l1 ck0 ck1 x PB).length := fun k hk => by
    delta sr2lake0prEnvF
    simp only [sr2lake0prEnv0, List.length_append, List.length_cons, List.length_nil]; omega
  -- the terms
  have hT : ∀ (a b c d e : ℕ) (wa : (a : ℤ) ≤ W) (wb : (b : ℤ) ≤ W) (wc : (c : ℤ) ≤ W)
      (wd : (d : ℤ) ≤ W) (we : (e : ℤ) ≤ W) (w2 : ((a * b : ℕ) : ℤ) ≤ W)
      (w3 : ((a * b * c : ℕ) : ℤ) ≤ W) (w4 : ((a * b * c * d : ℕ) : ℤ) ≤ W)
      (w5 : ((a * b * c * d * e : ℕ) : ℤ) ≤ W)
      (ia ib ic id ie : ℕ) (hia : ia < 31) (hib : ib < 31) (hic : ic < 31) (hid : id < 31)
      (hie : ie < 31) (ea : (sr2lake0prEnvF nb l0 l1 ck0 ck1 x PB).getD ia 0 = a)
      (eb : (sr2lake0prEnvF nb l0 l1 ck0 ck1 x PB).getD ib 0 = b)
      (ec : (sr2lake0prEnvF nb l0 l1 ck0 ck1 x PB).getD ic 0 = c)
      (ed : (sr2lake0prEnvF nb l0 l1 ck0 ck1 x PB).getD id 0 = d)
      (ee : (sr2lake0prEnvF nb l0 l1 ck0 ck1 x PB).getD ie 0 = e),
      Sr2lnkrexG W S PB D ν (sr2lake0prM5 ia ib ic id ie) (sr2lake0prEnvF nb l0 l1 ck0 ck1 x PB)
        (a * b * c * d * e) (5 * 15 + 4 * 20) := by
    intro a b c d e wa wb wc wd we w2 w3 w4 w5 ia ib ic id ie hia hib hic hid hie ea eb ec ed ee
    exact Sr2lnkrexG.mono (Sr2lnkrexG.mul (Sr2lnkrexG.mul (Sr2lnkrexG.mul (Sr2lnkrexG.mul
      (sr2lake0pg_vv (hl _ hia) ea wa) (sr2lake0pg_vv (hl _ hib) eb wb) w2)
      (sr2lake0pg_vv (hl _ hic) ec wc) w3)
      (sr2lake0pg_vv (hl _ hid) ed wd) w4)
      (sr2lake0pg_vv (hl _ hie) ee we) w5) (by norm_num)
  obtain ⟨toQ, -⟩ := sr2lake0pg_facts h
  have hQ : sr2lake0prQ nb l0 l1 ck0 ck1 x = (sr2lake0prD0 nb l0 ck0 x) * (sr2lake0prD1 nb l1 ck1 x) * (sr2lake0prDX x) * (sr2lake0prDK x) * (sr2lake0prDI x) := rfl
  have q2 : (sr2lake0prD0 nb l0 ck0 x) * (sr2lake0prD1 nb l1 ck1 x) ≤ sr2lake0prQ nb l0 l1 ck0 ck1 x := hQ ▸ sr2lake0pg_m2 (sr2lake0prD0 nb l0 ck0 x) (sr2lake0prD1 nb l1 ck1 x) pX pK pI
  have q3 : (sr2lake0prD0 nb l0 ck0 x) * (sr2lake0prD1 nb l1 ck1 x) * (sr2lake0prDX x) ≤ sr2lake0prQ nb l0 l1 ck0 ck1 x := hQ ▸ sr2lake0pg_m3 (sr2lake0prD0 nb l0 ck0 x) (sr2lake0prD1 nb l1 ck1 x) (sr2lake0prDX x) pK pI
  have q4 : (sr2lake0prD0 nb l0 ck0 x) * (sr2lake0prD1 nb l1 ck1 x) * (sr2lake0prDX x) * (sr2lake0prDK x) ≤ sr2lake0prQ nb l0 l1 ck0 ck1 x := hQ ▸ sr2lake0pg_m4 (sr2lake0prD0 nb l0 ck0 x) (sr2lake0prD1 nb l1 ck1 x) (sr2lake0prDX x) (sr2lake0prDK x) pI
  have g0 : (sr2lake0prD0 nb l0 ck0 x) ≤ sr2lake0prQ nb l0 l1 ck0 ck1 x :=
    sr2lake0pg_fac (O := (sr2lake0prD1 nb l1 ck1 x) * (sr2lake0prDX x) * (sr2lake0prDK x) * (sr2lake0prDI x)) (hQ.trans (by ring)) (sr2lake0pg_one_le4 p1 pX pK pI)
  have g1 : (sr2lake0prD1 nb l1 ck1 x) ≤ sr2lake0prQ nb l0 l1 ck0 ck1 x :=
    sr2lake0pg_fac (O := (sr2lake0prD0 nb l0 ck0 x) * (sr2lake0prDX x) * (sr2lake0prDK x) * (sr2lake0prDI x)) (hQ.trans (by ring)) (sr2lake0pg_one_le4 p0 pX pK pI)
  have gX : (sr2lake0prDX x) ≤ sr2lake0prQ nb l0 l1 ck0 ck1 x :=
    sr2lake0pg_fac (O := (sr2lake0prD0 nb l0 ck0 x) * (sr2lake0prD1 nb l1 ck1 x) * (sr2lake0prDK x) * (sr2lake0prDI x)) (hQ.trans (by ring)) (sr2lake0pg_one_le4 p0 p1 pK pI)
  have gK : (sr2lake0prDK x) ≤ sr2lake0prQ nb l0 l1 ck0 ck1 x :=
    sr2lake0pg_fac (O := (sr2lake0prD0 nb l0 ck0 x) * (sr2lake0prD1 nb l1 ck1 x) * (sr2lake0prDX x) * (sr2lake0prDI x)) (hQ.trans (by ring)) (sr2lake0pg_one_le4 p0 p1 pX pI)
  have gI : (sr2lake0prDI x) ≤ sr2lake0prQ nb l0 l1 ck0 ck1 x :=
    sr2lake0pg_fac (O := (sr2lake0prD0 nb l0 ck0 x) * (sr2lake0prD1 nb l1 ck1 x) * (sr2lake0prDX x) * (sr2lake0prDK x)) (hQ.trans (by ring)) (sr2lake0pg_one_le4 p0 p1 pX pK)
  have u0 : (x.a0 * 2 ^ x.zm0) ≤ (x.a0 * 2 ^ x.zm0) * (sr2lake0prD1 nb l1 ck1 x) * (sr2lake0prDX x) * (sr2lake0prDK x) * (sr2lake0prDI x) :=
    sr2lake0pg_fac (O := (sr2lake0prD1 nb l1 ck1 x) * (sr2lake0prDX x) * (sr2lake0prDK x) * (sr2lake0prDI x)) (by ring) (sr2lake0pg_one_le4 p1 pX pK pI)
  have u1 : (x.a1 * 2 ^ x.zm1) ≤ (sr2lake0prD0 nb l0 ck0 x) * (x.a1 * 2 ^ x.zm1) * (sr2lake0prDX x) * (sr2lake0prDK x) * (sr2lake0prDI x) :=
    sr2lake0pg_fac (O := (sr2lake0prD0 nb l0 ck0 x) * (sr2lake0prDX x) * (sr2lake0prDK x) * (sr2lake0prDI x)) (by ring) (sr2lake0pg_one_le4 p0 pX pK pI)
  have uX : x.ax ≤ (sr2lake0prD0 nb l0 ck0 x) * (sr2lake0prD1 nb l1 ck1 x) * x.ax * (sr2lake0prDK x) * (sr2lake0prDI x) :=
    sr2lake0pg_fac (O := (sr2lake0prD0 nb l0 ck0 x) * (sr2lake0prD1 nb l1 ck1 x) * (sr2lake0prDK x) * (sr2lake0prDI x)) (by ring) (sr2lake0pg_one_le4 p0 p1 pK pI)
  have uK : x.ak ≤ (sr2lake0prD0 nb l0 ck0 x) * (sr2lake0prD1 nb l1 ck1 x) * (sr2lake0prDX x) * x.ak * (sr2lake0prDI x) :=
    sr2lake0pg_fac (O := (sr2lake0prD0 nb l0 ck0 x) * (sr2lake0prD1 nb l1 ck1 x) * (sr2lake0prDX x) * (sr2lake0prDI x)) (by ring) (sr2lake0pg_one_le4 p0 p1 pX pI)
  have uI : x.ai ≤ (sr2lake0prD0 nb l0 ck0 x) * (sr2lake0prD1 nb l1 ck1 x) * (sr2lake0prDX x) * (sr2lake0prDK x) * x.ai :=
    sr2lake0pg_fac (O := (sr2lake0prD0 nb l0 ck0 x) * (sr2lake0prD1 nb l1 ck1 x) * (sr2lake0prDX x) * (sr2lake0prDK x)) (by ring) (sr2lake0pg_one_le4 p0 p1 pX pK)
  have r02 := sr2lake0pg_m2 (x.a0 * 2 ^ x.zm0) (sr2lake0prD1 nb l1 ck1 x) pX pK pI
  have r03 := sr2lake0pg_m3 (x.a0 * 2 ^ x.zm0) (sr2lake0prD1 nb l1 ck1 x) (sr2lake0prDX x) pK pI
  have r04 := sr2lake0pg_m4 (x.a0 * 2 ^ x.zm0) (sr2lake0prD1 nb l1 ck1 x) (sr2lake0prDX x) (sr2lake0prDK x) pI
  have r12 := sr2lake0pg_m2 (sr2lake0prD0 nb l0 ck0 x) (x.a1 * 2 ^ x.zm1) pX pK pI
  have r13 := sr2lake0pg_m3 (sr2lake0prD0 nb l0 ck0 x) (x.a1 * 2 ^ x.zm1) (sr2lake0prDX x) pK pI
  have r14 := sr2lake0pg_m4 (sr2lake0prD0 nb l0 ck0 x) (x.a1 * 2 ^ x.zm1) (sr2lake0prDX x) (sr2lake0prDK x) pI
  have r23 := sr2lake0pg_m3 (sr2lake0prD0 nb l0 ck0 x) (sr2lake0prD1 nb l1 ck1 x) x.ax pK pI
  have r24 := sr2lake0pg_m4 (sr2lake0prD0 nb l0 ck0 x) (sr2lake0prD1 nb l1 ck1 x) x.ax (sr2lake0prDK x) pI
  have r34 := sr2lake0pg_m4 (sr2lake0prD0 nb l0 ck0 x) (sr2lake0prD1 nb l1 ck1 x) (sr2lake0prDX x) x.ak pI
  have c8 : ((8 : ℕ) : ℤ) ≤ W := le_trans (by exact_mod_cast (show 8 ≤ 17 * 2 ^ 17 + ck0 + ck1 + nb + 8 + l0.sum + l1.sum by omega)) h.wc
  have wP : ∀ v, v ≤ sr2lake0prP nb l0 l1 ck0 ck1 x → (v : ℤ) ≤ W := fun v hv => toW _ (by omega)
  refine Sr2lnkrexG.mono (Sr2lnkrexG.mul (Sr2lnkrexG.c c8) (Sr2lnkrexG.add (Sr2lnkrexG.add
    (Sr2lnkrexG.add (Sr2lnkrexG.add
      (hT (x.a0 * 2 ^ x.zm0) (sr2lake0prD1 nb l1 ck1 x) (sr2lake0prDX x) (sr2lake0prDK x) (sr2lake0prDI x) (wP _ (by omega)) (toQ _ g1) (toQ _ gX) (toQ _ gK) (toQ _ gI)
        (wP _ (by omega)) (wP _ (by omega)) (wP _ (by omega)) (wP _ (by omega))
        29 28 24 25 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by e0pg_ix) (by e0pg_ix) (by e0pg_ix) (by e0pg_ix) (by e0pg_ix))
      (hT (sr2lake0prD0 nb l0 ck0 x) (x.a1 * 2 ^ x.zm1) (sr2lake0prDX x) (sr2lake0prDK x) (sr2lake0prDI x) (toQ _ g0) (wP _ (by omega)) (toQ _ gX) (toQ _ gK) (toQ _ gI)
        (wP _ (by omega)) (wP _ (by omega)) (wP _ (by omega)) (wP _ (by omega))
        27 30 24 25 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by e0pg_ix) (by e0pg_ix) (by e0pg_ix) (by e0pg_ix) (by e0pg_ix)) (wP _ (by omega)))
      (hT (sr2lake0prD0 nb l0 ck0 x) (sr2lake0prD1 nb l1 ck1 x) x.ax (sr2lake0prDK x) (sr2lake0prDI x) (toQ _ g0) (toQ _ g1) (wP _ (by omega)) (toQ _ gK) (toQ _ gI)
        (toQ _ q2) (wP _ (by omega)) (wP _ (by omega)) (wP _ (by omega))
        27 28 2 25 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by e0pg_ix) (by e0pg_ix) (by e0pg_ix) (by e0pg_ix) (by e0pg_ix)) (wP _ (by omega)))
      (hT (sr2lake0prD0 nb l0 ck0 x) (sr2lake0prD1 nb l1 ck1 x) (sr2lake0prDX x) x.ak (sr2lake0prDI x) (toQ _ g0) (toQ _ g1) (toQ _ gX) (wP _ (by omega)) (toQ _ gI)
        (toQ _ q2) (toQ _ q3) (wP _ (by omega)) (wP _ (by omega))
        27 28 24 3 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by e0pg_ix) (by e0pg_ix) (by e0pg_ix) (by e0pg_ix) (by e0pg_ix)) (wP _ (by omega)))
      (hT (sr2lake0prD0 nb l0 ck0 x) (sr2lake0prD1 nb l1 ck1 x) (sr2lake0prDX x) (sr2lake0prDK x) x.ai (toQ _ g0) (toQ _ g1) (toQ _ gX) (toQ _ gK) (wP _ (by omega))
        (toQ _ q2) (toQ _ q3) (toQ _ q4) (wP _ (by omega))
        27 28 24 25 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by e0pg_ix) (by e0pg_ix) (by e0pg_ix) (by e0pg_ix) (by e0pg_ix)) (wP _ (by omega)))
    (toW _ (le_of_eq (by rw [hP])))) (by norm_num)

end Body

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
# W16(a) affine kind RAM, E0 pe: the code (`ModSr2LayAffineKindRamE0PCode`)

Prefix `sr2lake0pc`.
Procedures (offsets from `base`):

  `0` main, `1` eQ, `2` eP (`sr2lnkrexBody 9 8 …`), `3` srDivNat, `4` paPow2, `5` srLog2,
  `6` a1sKQ, then the codes of QL, QM, QC₀, QC₁, QX, QK, QI (each at its own base).

The main body (args `sr2lcArgs (14) ++ [len, FR, BASE] ++ es (m) ++ [PARB]`, `pv = 17 + m`,
first free local `a = 18 + m`):

* `a := PARB + np` (LAY), `a+1 := LAY + 28 + 18 (2 + nb) + 36 N` (MT; `nB ≤ 2 log₂ N + 2 + nb`);
* `call QL [PARB + 4, LAY, MT]`; `call QM (args₀..₁₃ ++ [LAY, MT])`;
* `a+2 := MT + labS · labT + 1` (SC; `labS, labT` from the record);
* the five tests `[len, FR, LAY, MT, SC]` into `a+3 … a+7`;
* `a+8 := eP [a+3 … a+7, LAY, MT, PARB, SC]`, `a+10 := eQ [same]`;
* `0 := a1sKQ [a+8, a+10]`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The sub-procedure bases. -/
structure Sr2lake0pcO where
  oL : ℕ
  oM : ℕ
  oC0 : ℕ
  oC1 : ℕ
  oX : ℕ
  oK : ℕ
  oI : ℕ

/-- The arguments of a test. -/
def sr2lake0pcTA (a : ℕ) : List Expr := [v 14, v 15, v a, v (a + 1), v (a + 2)]

/-- The arguments of the fraction expressions. -/
def sr2lake0pcEA (m : ℕ) : List Expr :=
  [v (18 + m + 3), v (18 + m + 4), v (18 + m + 5), v (18 + m + 6), v (18 + m + 7), v (18 + m),
    v (18 + m + 1), v (17 + m), v (18 + m + 2)]

/-- The prefix: LAY, MT, the record, the mass table, SC. -/
def sr2lake0pcPre (m np nb : ℕ) (o : Sr2lake0pcO) : Stmt :=
  .set (18 + m) (v (17 + m) +' k np) ;;
  .set (18 + m + 1) ((v (18 + m) +' k (28 + 18 * (2 + nb))) +' (k 36 *' v 0)) ;;
  .call o.oL [v (17 + m) +' k 4, v (18 + m), v (18 + m + 1)] (18 + m + 11) ;;
  .call o.oM (((List.range 14).map fun i => v i) ++ [v (18 + m), v (18 + m + 1)]) (18 + m + 11) ;;
  .set (18 + m + 2) ((v (18 + m + 1) +' (M (v (18 + m) +' k 18) *' M (v (18 + m) +' k 19))) +' k 1)

/-- The five tests. -/
def sr2lake0pcTests (m : ℕ) (o : Sr2lake0pcO) : Stmt :=
  .call o.oC0 (sr2lake0pcTA (18 + m)) (18 + m + 3) ;;
  .call o.oC1 (sr2lake0pcTA (18 + m)) (18 + m + 4) ;;
  .call o.oX (sr2lake0pcTA (18 + m)) (18 + m + 5) ;;
  .call o.oK (sr2lake0pcTA (18 + m)) (18 + m + 6) ;;
  .call o.oI (sr2lake0pcTA (18 + m)) (18 + m + 7)

/-- The fraction and the division. -/
def sr2lake0pcTail (m base : ℕ) : Stmt :=
  .call (base + 2) (sr2lake0pcEA m) (18 + m + 8) ;;
  .call (base + 1) (sr2lake0pcEA m) (18 + m + 10) ;;
  .call (base + 6) [v (18 + m + 8), v (18 + m + 10)] 0

/-- **The main body.** -/
def sr2lake0pcMain (m np nb base : ℕ) (o : Sr2lake0pcO) : Stmt :=
  sr2lake0pcPre m np nb o ;; (sr2lake0pcTests m o ;; sr2lake0pcTail m base)

/-- The fixed part of the code (the sub-procedure codes follow). -/
def sr2lake0pcHead (m np nb base : ℕ) (o : Sr2lake0pcO) (eQ eP : Sr2lnkrexE) : List Stmt :=
  [sr2lake0pcMain m np nb base o, sr2lnkrexBody 9 8 (base + 3) (base + 4) (base + 5) eQ,
    sr2lnkrexBody 9 8 (base + 3) (base + 4) (base + 5) eP, srDivNatBody, paPow2Body, srLog2Body,
    a1sKQBody]


/-- The sub-procedure bases from their code lengths `len_i b`. -/
def sr2lake0pcOf (base : ℕ) (cL cM c0 c1 cX cK _cI : ℕ → ℕ) : Sr2lake0pcO :=
  let oL := base + 7
  let oM := oL + cL oL
  let oC0 := oM + cM oM
  let oC1 := oC0 + c0 oC0
  let oX := oC1 + c1 oC1
  let oK := oX + cX oX
  let oI := oK + cK oK
  ⟨oL, oM, oC0, oC1, oX, oK, oI⟩

/-- **The code**: the head, then the sub-procedure codes `dL … dI` at their bases. -/
def sr2lake0pcCode (m np nb base : ℕ) (eQ eP : Sr2lnkrexE)
    (dL dM d0 d1 dX dK dI : ℕ → List Stmt) : List Stmt :=
  let o := sr2lake0pcOf base (fun b => (dL b).length) (fun b => (dM b).length)
    (fun b => (d0 b).length) (fun b => (d1 b).length) (fun b => (dX b).length)
    (fun b => (dK b).length) (fun b => (dI b).length)
  sr2lake0pcHead m np nb base o eQ eP ++ dL o.oL ++ dM o.oM ++ d0 o.oC0 ++ d1 o.oC1 ++
    dX o.oX ++ dK o.oK ++ dI o.oI

/-- A slice of the code is installed at its base. -/
theorem sr2lake0pc_slice {P : Program} {base : ℕ} {pre d suf : List Stmt} {b : ℕ}
    (hb : b = base + pre.length)
    (h : ∀ j < (pre ++ d ++ suf).length, P[base + j]? = (pre ++ d ++ suf)[j]?) :
    ∀ j < d.length, P[b + j]? = d[j]? := by
  intro j hj
  have := h (pre.length + j) (by simp; omega)
  rw [hb, add_assoc, this, List.append_assoc, List.getElem?_append_right (by omega),
    List.getElem?_append_left (by omega)]
  simp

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
# W16(a) affine kind RAM, E0 pe: the pieces of the main body (`ModSr2LayAffineKindRamE0PEnds`)

Prefix `sr2lake0pe`. The three pieces of `sr2lake0pcMain`, each with abstract sub-procedure
specifications (so the proofs stay small):

* **`sr2lake0pe_pre`**: LAY, MT, the record writer, the mass writer, SC;
* **`sr2lake0pe_tests`**: the five tests;
* **`sr2lake0pe_tail`**: the two fraction expressions and the division.

1. Main Meets: `Meets.of_body` (hcode 0) and `Ends.seq` of the three pieces. Instantiate
   `hQL` from `QL.meets` (code via `sr2lake0pc_slice`); `hQM` from `QM.meets` with the moved CSR
   (`sr2lcmPreMove`, `sr2lcmPreMove_pre` in ModSr2LayCoreRamSel), Pre at `MT`; `sr2lcArgs` of the
   moved CSR should be `rfl`. Tests from `Sr2lakqProc.meets` (`fam.nd = sr2lagND`,
   `fam.rad = sr2lagRad`: `unfold sr2lakFam; split <;> exact ⟨rfl, rfl⟩`, see `sr2lakec_fam_nd`).
   eP/eQ: `sr2lnkrex_meets` with `sr2lake0pg_P/_Q` at `ν = sr2lnkrtEdIn SC args μ` (it agrees with
   μ below SC), memory via `sr2lake0pv_mem`. Division: `a1sKQ_meets`.
   `LAY + |rec| ≤ MT` needs `nB ≤ 2N + 2 + nb` (`sr2lakzw_nB_log`, `Nat.log2 N ≤ N`).
2.
3. **Time (open)**: `a1sKQT (Nat.size (8P/Q))` depends on `pre`; `T η N es` needs a bound on
   `size (pe pre)` uniform in `pre`. Proposed: max bounds of the tests (`sr2ltpiT_le_card`:
   PI ≤ 17^dZ; X ≤ 17^dX; K ≤ 17^dZ; class ≤ NTb (1 + labS·labT) · max F) and `θ_p ≥ 2^{−z⁻_p}`,
   so `log₂ pe = O(Sz)` with constants of `(L, n)`. The `pgT` terms: `sr2lake0pt_Z`,
   `JT ≤ dX + SP` (`sr2lakrj_recipe_JT_le`), `Lin_p ≤ (max l_p) · nB`.
4. Need (item 5): word ≥ the `Sr2lake0pgOK` bounds (`2Q+1`, `8P`, `2^{z⁻}`…), polynomial in `ps` for
   fixed η (the numerators need the same test bounds as 3); cells ≥ `np + 28 + 18(2+nb) + 36N + Mb`
   (`sr2lake0mMb ≥ labS·labT`, `sr2lake0m_M_le`) + the sub-needs + `9 + dep e`; depth ≥ 1 + the sub depths.

Pitfalls: in `Ends` proofs, give `|↑a + ↑b| ≤ word` as `have hh := hW (a + b) _; push_cast at hh`;
time goals: `simp only [List.map_cons, …, Expr.cost] <;> omega`; after `obtain ⟨hr, hμ⟩`, do not
`subst` a memory equation (it substitutes the wrong side).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Pre

variable {lim : Limits} {P : Program} {d m np nb : ℕ} {o : Sr2lake0pcO} {loc : ℕ → ℤ}
  {μ : ℕ → ℤ}

set_option maxHeartbeats 1000000 in
/-- **The prefix**: LAY, MT, the record, the mass table and SC. -/
theorem sr2lake0pe_pre {PARB N LAY MT lS lT TL TM : ℕ} {A14 : List ℤ}
    {RL : (ℕ → ℤ) → Prop} {RM : (ℕ → ℤ) → (ℕ → ℤ) → Prop}
    (hpv : loc (17 + m) = PARB) (h0 : loc 0 = N) (hA : (List.range 14).map loc = A14)
    (hLAY : LAY = PARB + np) (hMT : MT = LAY + (28 + 18 * (2 + nb)) + 36 * N)
    (hsp : MT + lS * lT + 1 ≤ lim.space) (hLs : LAY + 20 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth) (hS1 : 1 ≤ lS) (hT1 : 1 ≤ lT)
    (hQL : Meets lim P o.oL (d + 1) [((PARB + 4 : ℕ) : ℤ), (LAY : ℤ), (MT : ℤ)] μ TL
      (fun _ μ1 => RL μ1))
    (hQM : ∀ μ1, RL μ1 → Meets lim P o.oM (d + 1) (A14 ++ [(LAY : ℤ), (MT : ℤ)]) μ1 TM
      (fun _ μ2 => RM μ1 μ2))
    (hlab : ∀ μ1 μ2, RL μ1 → RM μ1 μ2 → μ2 (LAY + 18) = lS ∧ μ2 (LAY + 19) = lT) :
    Ends lim P d (sr2lake0pcPre m np nb o) ⟨loc, μ⟩ (TL + TM + 60) fun σ =>
      ∃ μ1, RL μ1 ∧ RM μ1 σ.mem ∧ (∀ i < 18 + m, σ.loc i = loc i) ∧ σ.loc (18 + m) = LAY ∧
        σ.loc (18 + m + 1) = MT ∧ σ.loc (18 + m + 2) = ((MT + lS * lT + 1 : ℕ) : ℤ) := by
  have hW : ∀ x : ℕ, x ≤ lim.space → |(x : ℤ)| ≤ lim.word := fun x hx => by
    rw [abs_of_nonneg (by positivity)]; exact le_trans (by exact_mod_cast hx) hsw
  have hWc : ∀ x : ℕ, x ≤ lim.space → ((x : ℕ) : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  unfold sr2lake0pcPre
  -- LAY
  refine Ends.setValThen (LAY : ℤ) ?_ ?_ (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, List.map_append, List.sum_append, List.map_map, Function.comp_def] <;> simp <;> omega)
  swap
  · simp only [Expr.Gives, Expr.Safe, Expr.val, Op.eval, hpv, true_and]
    have hh := hW (PARB + np) (by omega)
    push_cast at hh
    refine ⟨⟨hWc np (by omega), hh⟩, by rw [hLAY]; push_cast; ring⟩
  -- MT
  refine Ends.setValThen (MT : ℤ) ?_ ?_ (by simp only [Expr.cost] <;> omega)
  swap
  · have e1 : Function.update loc (18 + m) (LAY : ℤ) (18 + m) = LAY := by simp
    have e2 : Function.update loc (18 + m) (LAY : ℤ) 0 = N := by
      rw [Function.update_of_ne (by omega), h0]
    simp only [Expr.Gives, Expr.Safe, Expr.val, Op.eval, e1, e2, true_and]
    refine ⟨⟨⟨hWc _ (by omega), hW (LAY + (28 + 18 * (2 + nb))) (by omega)⟩,
      ⟨hWc 36 (by omega), by have hh := hW (36 * N) (by omega); push_cast at hh; exact hh⟩,
      by have hh := hW (LAY + (28 + 18 * (2 + nb)) + 36 * N) (by omega); push_cast at hh ⊢; exact hh⟩,
      by rw [hMT]; push_cast; ring⟩
  -- the record
  set loc2 := Function.update (Function.update loc (18 + m) (LAY : ℤ)) (18 + m + 1) (MT : ℤ)
    with hloc2
  have l2a : loc2 (18 + m) = LAY := by
    rw [hloc2, Function.update_of_ne (by omega)]; simp
  have l2b : loc2 (18 + m + 1) = MT := by rw [hloc2]; simp
  have l2c : ∀ i < 18 + m, loc2 i = loc i := fun i hi => by
    rw [hloc2, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  refine Ends.callThen hQL (fun r1 μ1 hR1 => ?_) ⟨?_, ?_⟩ hd (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, List.map_append, List.sum_append, List.map_map, Function.comp_def] <;> simp <;> omega)
  rotate_left
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · simp only [Expr.Safe, Expr.val, Op.eval, l2c (17 + m) (by omega), hpv, true_and]
      exact ⟨hWc 4 (by omega), by have hh := hW (PARB + 4) (by omega); push_cast at hh; exact hh⟩
    · trivial
    · trivial
  · simp only [List.map_cons, List.map_nil, Expr.val, Op.eval, l2c (17 + m) (by omega), hpv,
      l2a, l2b]
    push_cast; rfl
  -- the mass table
  set loc3 := Function.update loc2 (18 + m + 11) r1 with hloc3
  have l3a : loc3 (18 + m) = LAY := by rw [hloc3, Function.update_of_ne (by omega), l2a]
  have l3b : loc3 (18 + m + 1) = MT := by rw [hloc3, Function.update_of_ne (by omega), l2b]
  have l3c : ∀ i < 18 + m, loc3 i = loc i := fun i hi => by
    rw [hloc3, Function.update_of_ne (by omega), l2c i hi]
  refine Ends.callThen (hQM μ1 hR1) (fun r2 μ2 hR2 => ?_) ⟨?_, ?_⟩ hd
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, List.map_append, List.sum_append, List.map_map, Function.comp_def] <;> simp <;> omega)
  rotate_left
  · intro e he
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with ⟨i, _, rfl⟩ | rfl | rfl <;> trivial
  · rw [List.map_append, List.map_map]
    simp only [List.map_cons, List.map_nil, Expr.val, l3a, l3b]
    congr 1
    rw [← hA]
    refine List.map_congr_left fun i hi => ?_
    simp only [Function.comp, Expr.val]
    exact l3c i (by simp at hi; omega)
  -- SC
  set loc4 := Function.update loc3 (18 + m + 11) r2 with hloc4
  have l4a : loc4 (18 + m) = LAY := by rw [hloc4, Function.update_of_ne (by omega), l3a]
  have l4b : loc4 (18 + m + 1) = MT := by rw [hloc4, Function.update_of_ne (by omega), l3b]
  have l4c : ∀ i < 18 + m, loc4 i = loc i := fun i hi => by
    rw [hloc4, Function.update_of_ne (by omega), l3c i hi]
  obtain ⟨hS, hT⟩ := hlab μ1 μ2 hR1 hR2
  have e18 : ((LAY : ℤ) + 18).toNat = LAY + 18 := by omega
  have e19 : ((LAY : ℤ) + 19).toNat = LAY + 19 := by omega
  have hST : lS * lT ≤ lim.space := by omega
  have hSl : lS ≤ lim.space := le_trans (Nat.le_mul_of_pos_right _ hT1) hST
  have hTl : lT ≤ lim.space := le_trans (Nat.le_mul_of_pos_left _ hS1) hST
  refine Ends.setVal ((MT + lS * lT + 1 : ℕ) : ℤ) ?_ ?_ (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, List.map_append, List.sum_append, List.map_map, Function.comp_def] <;> simp <;> omega)
  · refine ⟨μ1, hR1, hR2, fun i hi => ?_, ?_, ?_, ?_⟩
    · simp only
      rw [Function.update_of_ne (by omega), l4c i hi]
    · simp only; rw [Function.update_of_ne (by omega), l4a]
    · simp only; rw [Function.update_of_ne (by omega), l4b]
    · simp
  · simp only [Expr.Gives, Expr.Safe, Expr.val, Op.eval, l4a, l4b, Limits.Addr, Nat.cast_ofNat,
      e18, e19, hS, hT, true_and]
    have w1 := hW (LAY + 18) (by omega); have w2 := hW (LAY + 19) (by omega)
    have w3 := hW (lS * lT) (by omega); have w4 := hW (MT + lS * lT) (by omega)
    have w5 := hW (MT + lS * lT + 1) (by omega); have c18 := hWc 18 (by omega)
    have c19 := hWc 19 (by omega); have c1 := hWc 1 (by omega)
    push_cast at w1 w2 w3 w4 w5 c18 c19 c1 ⊢
    refine ⟨?_, ?_⟩ <;> (repeat' constructor) <;> first | assumption | omega | (push_cast; ring)

end Pre

/-! ## The tests -/

section Tests

variable {lim : Limits} {P : Program} {d m : ℕ} {o : Sr2lake0pcO}

/-- The test arguments in the locals. -/
def Sr2lake0peTL (m : ℕ) (loc : ℕ → ℤ) (len FR LAY MT SC : ℤ) : Prop :=
  loc 14 = len ∧ loc 15 = FR ∧ loc (18 + m) = LAY ∧ loc (18 + m + 1) = MT ∧ loc (18 + m + 2) = SC

theorem sr2lake0pe_TL_upd {loc : ℕ → ℤ} {len FR LAY MT SC : ℤ} {x : ℕ} (hx : 18 + m + 3 ≤ x)
    (h : Sr2lake0peTL m loc len FR LAY MT SC) (c : ℤ) :
    Sr2lake0peTL m (Function.update loc x c) len FR LAY MT SC := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [Function.update_of_ne (by omega)] <;> assumption

theorem sr2lake0pe_TA_args {loc : ℕ → ℤ} {μ : ℕ → ℤ} {len FR LAY MT SC : ℤ}
    (h : Sr2lake0peTL m loc len FR LAY MT SC) :
    (∀ e ∈ sr2lake0pcTA (18 + m), e.Safe lim ⟨loc, μ⟩) ∧
      (sr2lake0pcTA (18 + m)).map (·.val ⟨loc, μ⟩) = [len, FR, LAY, MT, SC] := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun e he => ?_, ?_⟩
  · simp only [sr2lake0pcTA, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp only [sr2lake0pcTA, List.map_cons, List.map_nil, Expr.val, h1, h2, h3, h4, h5]

/-- One test call, then the rest. -/
theorem sr2lake0pe_t1 {loc μ : ℕ → ℤ} {len FR LAY MT SC c : ℤ} {p x Tc T : ℕ} {s : Stmt}
    {R : (ℕ → ℤ) → Prop} {Q : State → Prop} (hd : d < lim.depth)
    (hl : Sr2lake0peTL m loc len FR LAY MT SC)
    (hp : Meets lim P p (d + 1) [len, FR, LAY, MT, SC] μ Tc fun r μ' => r = c ∧ R μ')
    (h : ∀ μ', R μ' → Ends lim P d s ⟨Function.update loc x c, μ'⟩ (T - (7 + Tc)) Q)
    (hT : 7 + Tc ≤ T) :
    Ends lim P d (.call p (sr2lake0pcTA (18 + m)) x ;; s) ⟨loc, μ⟩ T Q := by
  refine Ends.callThen hp (fun r μ' ⟨hr, hR⟩ => ?_) (sr2lake0pe_TA_args hl) hd
    (by simp [sr2lake0pcTA, Expr.cost]; omega)
  subst hr
  exact (h μ' hR).mono (by simp [sr2lake0pcTA, Expr.cost]) fun _ h => h

/-- The last test call. -/
theorem sr2lake0pe_t1L {loc μ : ℕ → ℤ} {len FR LAY MT SC c : ℤ} {p x Tc T : ℕ}
    {R : (ℕ → ℤ) → Prop} {Q : State → Prop} (hd : d < lim.depth)
    (hl : Sr2lake0peTL m loc len FR LAY MT SC)
    (hp : Meets lim P p (d + 1) [len, FR, LAY, MT, SC] μ Tc fun r μ' => r = c ∧ R μ')
    (h : ∀ μ', R μ' → Q ⟨Function.update loc x c, μ'⟩) (hT : 7 + Tc ≤ T) :
    Ends lim P d (.call p (sr2lake0pcTA (18 + m)) x) ⟨loc, μ⟩ T Q :=
  Ends.callLast hp (fun r μ' ⟨hr, hR⟩ => hr ▸ h μ' hR) (sr2lake0pe_TA_args hl) hd
    (by simp [sr2lake0pcTA, Expr.cost]; omega)

set_option maxHeartbeats 1000000 in
/-- **The five tests.** `I` is kept by every memory change that keeps the cells below `SC`. -/
theorem sr2lake0pe_tests {loc μ : ℕ → ℤ} {len FR LAY MT : ℤ} {SC : ℕ} {c0 c1 cX cK cI : ℤ}
    {T0 T1 TX TK TI : ℕ} (I : (ℕ → ℤ) → Prop)
    (hI : ∀ μ' μ'', I μ' → (∀ a < SC, μ'' a = μ' a) → I μ'') (hμ : I μ) (hd : d < lim.depth)
    (hl : Sr2lake0peTL m loc len FR LAY MT SC)
    (h0 : ∀ μ', I μ' → Meets lim P o.oC0 (d + 1) [len, FR, LAY, MT, SC] μ' T0
      fun r μ'' => r = c0 ∧ ∀ a < SC, μ'' a = μ' a)
    (h1 : ∀ μ', I μ' → Meets lim P o.oC1 (d + 1) [len, FR, LAY, MT, SC] μ' T1
      fun r μ'' => r = c1 ∧ ∀ a < SC, μ'' a = μ' a)
    (hX : ∀ μ', I μ' → Meets lim P o.oX (d + 1) [len, FR, LAY, MT, SC] μ' TX
      fun r μ'' => r = cX ∧ ∀ a < SC, μ'' a = μ' a)
    (hK : ∀ μ', I μ' → Meets lim P o.oK (d + 1) [len, FR, LAY, MT, SC] μ' TK
      fun r μ'' => r = cK ∧ ∀ a < SC, μ'' a = μ' a)
    (hPI : ∀ μ', I μ' → Meets lim P o.oI (d + 1) [len, FR, LAY, MT, SC] μ' TI
      fun r μ'' => r = cI ∧ ∀ a < SC, μ'' a = μ' a) :
    Ends lim P d (sr2lake0pcTests m o) ⟨loc, μ⟩ (T0 + T1 + TX + TK + TI + 35) fun σ =>
      I σ.mem ∧ (∀ i < 18 + m + 3, σ.loc i = loc i) ∧ σ.loc (18 + m + 3) = c0 ∧
        σ.loc (18 + m + 4) = c1 ∧ σ.loc (18 + m + 5) = cX ∧ σ.loc (18 + m + 6) = cK ∧
        σ.loc (18 + m + 7) = cI := by
  unfold sr2lake0pcTests
  refine sr2lake0pe_t1 hd hl (h0 μ hμ) (fun μ1 hμ1 => ?_) (by omega)
  have i1 := hI _ _ hμ hμ1
  refine sr2lake0pe_t1 hd (sr2lake0pe_TL_upd (by omega) hl c0) (h1 μ1 i1) (fun μ2 hμ2 => ?_)
    (by omega)
  have i2 := hI _ _ i1 hμ2
  refine sr2lake0pe_t1 hd (sr2lake0pe_TL_upd (by omega) (sr2lake0pe_TL_upd (by omega) hl c0) c1)
    (hX μ2 i2) (fun μ3 hμ3 => ?_) (by omega)
  have i3 := hI _ _ i2 hμ3
  refine sr2lake0pe_t1 hd (sr2lake0pe_TL_upd (by omega) (sr2lake0pe_TL_upd (by omega)
    (sr2lake0pe_TL_upd (by omega) hl c0) c1) cX) (hK μ3 i3) (fun μ4 hμ4 => ?_) (by omega)
  have i4 := hI _ _ i3 hμ4
  refine sr2lake0pe_t1L hd (sr2lake0pe_TL_upd (by omega) (sr2lake0pe_TL_upd (by omega)
    (sr2lake0pe_TL_upd (by omega) (sr2lake0pe_TL_upd (by omega) hl c0) c1) cX) cK) (hPI μ4 i4)
    (fun μ5 hμ5 => ?_) (by omega)
  refine ⟨hI _ _ i4 hμ5, fun i hi => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.update_of_ne (show i ≠ 18 + m + 3 by omega),
      Function.update_of_ne (show i ≠ 18 + m + 4 by omega),
      Function.update_of_ne (show i ≠ 18 + m + 5 by omega),
      Function.update_of_ne (show i ≠ 18 + m + 6 by omega),
      Function.update_of_ne (show i ≠ 18 + m + 7 by omega)]
  all_goals simp [Function.update_apply]

end Tests

/-! ## The tail -/

section Tail

variable {lim : Limits} {P : Program} {d m base : ℕ}

theorem sr2lake0pe_EA_args {loc μ : ℕ → ℤ} {c0 c1 cX cK cI LAY MT PARB SC : ℤ}
    (h3 : loc (18 + m + 3) = c0) (h4 : loc (18 + m + 4) = c1) (h5 : loc (18 + m + 5) = cX)
    (h6 : loc (18 + m + 6) = cK) (h7 : loc (18 + m + 7) = cI) (ha : loc (18 + m) = LAY)
    (hb : loc (18 + m + 1) = MT) (hp : loc (17 + m) = PARB) (hc : loc (18 + m + 2) = SC) :
    (∀ e ∈ sr2lake0pcEA m, e.Safe lim ⟨loc, μ⟩) ∧
      (sr2lake0pcEA m).map (·.val ⟨loc, μ⟩) = [c0, c1, cX, cK, cI, LAY, MT, PARB, SC] := by
  refine ⟨fun e he => ?_, ?_⟩
  · simp only [sr2lake0pcEA, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp only [sr2lake0pcEA, List.map_cons, List.map_nil, Expr.val, h3, h4, h5, h6, h7, ha, hb,
      hp, hc]

set_option maxHeartbeats 1000000 in
/-- **The tail**: `8P`, `Q`, then `⌊8P / Q⌋` in local `0`. -/
theorem sr2lake0pe_tail {loc μ : ℕ → ℤ} {c0 c1 cX cK cI LAY MT PARB : ℤ} {SC P8 Q : ℕ}
    {TP TQ TK : ℕ} (hd : d < lim.depth)
    (h3 : loc (18 + m + 3) = c0) (h4 : loc (18 + m + 4) = c1) (h5 : loc (18 + m + 5) = cX)
    (h6 : loc (18 + m + 6) = cK) (h7 : loc (18 + m + 7) = cI) (ha : loc (18 + m) = LAY)
    (hb : loc (18 + m + 1) = MT) (hp : loc (17 + m) = PARB) (hc : loc (18 + m + 2) = SC)
    (hEP : Meets lim P (base + 2) (d + 1) [c0, c1, cX, cK, cI, LAY, MT, PARB, (SC : ℤ)] μ TP
      fun r μ' => r = (P8 : ℤ) ∧ ∀ a < SC, μ' a = μ a)
    (hEQ : ∀ μ', (∀ a < SC, μ' a = μ a) →
      Meets lim P (base + 1) (d + 1) [c0, c1, cX, cK, cI, LAY, MT, PARB, (SC : ℤ)] μ' TQ
        fun r μ'' => r = (Q : ℤ) ∧ ∀ a < SC, μ'' a = μ' a)
    (hKQ : ∀ μ', Meets lim P (base + 6) (d + 1) [(P8 : ℤ), (Q : ℤ)] μ' TK
      fun r μ'' => r = ((P8 / Q : ℕ) : ℤ) ∧ μ'' = μ') :
    Ends lim P d (sr2lake0pcTail m base) ⟨loc, μ⟩ (TP + TQ + TK + 40) fun σ =>
      σ.loc 0 = ((P8 / Q : ℕ) : ℤ) ∧ ∀ a < SC, σ.mem a = μ a := by
  unfold sr2lake0pcTail
  refine Ends.callThen hEP (fun r μ1 ⟨hr, hμ1⟩ => ?_)
    (sr2lake0pe_EA_args h3 h4 h5 h6 h7 ha hb hp hc) hd (by simp [sr2lake0pcEA, Expr.cost]; omega)
  subst hr
  have u : ∀ i, i ≠ 18 + m + 8 → Function.update loc (18 + m + 8) (P8 : ℤ) i = loc i :=
    fun i hi => Function.update_of_ne hi _ _
  refine Ends.callThen (hEQ μ1 hμ1) (fun r μ2 ⟨hr, hμ2⟩ => ?_)
    (sr2lake0pe_EA_args (by rw [u _ (by omega), h3]) (by rw [u _ (by omega), h4])
      (by rw [u _ (by omega), h5]) (by rw [u _ (by omega), h6]) (by rw [u _ (by omega), h7])
      (by rw [u _ (by omega), ha]) (by rw [u _ (by omega), hb]) (by rw [u _ (by omega), hp])
      (by rw [u _ (by omega), hc])) hd (by simp [sr2lake0pcEA, Expr.cost]; omega)
  subst hr
  have hargs : (∀ e ∈ [v (18 + m + 8), v (18 + m + 10)], e.Safe lim
      ⟨Function.update (Function.update loc (18 + m + 8) (P8 : ℤ)) (18 + m + 10) (Q : ℤ), μ2⟩) ∧
      [v (18 + m + 8), v (18 + m + 10)].map (·.val
        ⟨Function.update (Function.update loc (18 + m + 8) (P8 : ℤ)) (18 + m + 10) (Q : ℤ), μ2⟩) =
        [(P8 : ℤ), (Q : ℤ)] := by
    refine ⟨fun e he => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> trivial
    · simp only [List.map_cons, List.map_nil, Expr.val]
      rw [Function.update_of_ne (by omega)]
      simp
  exact (Ends.callLast (hKQ μ2) (fun r μ3 h => by
      obtain ⟨hr, hμ3⟩ := h
      subst hr
      exact ⟨by simp, fun a ha' => by show μ3 a = μ a; rw [hμ3, hμ2 a ha', hμ1 a ha']⟩) hargs hd le_rfl).mono
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost,
      sr2lake0pcEA] <;> omega) fun _ h => h

end Tail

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
# W16(a) affine kind RAM, E0 pe: the tail, instantiated (`ModSr2LayAffineKindRamE0PTl`)

Prefix `sr2lake0pa`. `sr2lake0pe_tail` with `eP`, `eQ` run by `sr2lnkrex_meets` (values from
`sr2lake0pg_P/_Q` at `ν = sr2lnkrtEdIn SC args μ'`, which agrees with `μ'` below `SC`) and the
division by `a1sKQ_meets`:

* `sr2lake0pa_ex`: an expression procedure from a `Sr2lnkrexG` fact at every memory that agrees
  below `SC`;
* `sr2lake0pa_mem_tr`: `Sr2lake0prMem` is kept by changes at or above `SC`;
* **`sr2lake0pa_tail`**: the tail, with result `8 P / Q` in local `0`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Ex

variable {lim : Limits} {P : Program} {d base : ℕ}

/-- An expression procedure with arguments `[a0, a1, ax, ak, ai, LAY, MT, PARB, SC]`. -/
theorem sr2lake0pa_ex {q : ℕ} {e : Sr2lnkrexE} {x : Sr2lake0prIn} {SC D v t : ℕ} {μ : ℕ → ℤ}
    (hp : P[q]? = some (sr2lnkrexBody 9 8 (base + 3) (base + 4) (base + 5) e))
    (hdiv : P[base + 3]? = some srDivNatBody) (hpow : P[base + 4]? = some paPow2Body)
    (hlog : P[base + 5]? = some srLog2Body)
    (hD : 9 + sr2lnkrexDep e ≤ D) (hsp : SC + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hd : d + 1 < lim.depth)
    (hG : ∀ ν : ℕ → ℤ, (∀ a < SC, ν a = μ a) →
      Sr2lnkrexG lim.word lim.space SC D ν e (sr2lake0prEnv0 x SC) v t) :
    Meets lim P q (d + 1) [(x.a0 : ℤ), (x.a1 : ℤ), (x.ax : ℤ), (x.ak : ℤ), (x.ai : ℤ),
      (x.LAY : ℤ), (x.MT : ℤ), (x.PARB : ℤ), (SC : ℤ)] μ (100 + t)
      fun r μ' => r = (v : ℤ) ∧ ∀ a < SC, μ' a = μ a := by
  set args : List ℤ := [(x.a0 : ℤ), (x.a1 : ℤ), (x.ax : ℤ), (x.ak : ℤ), (x.ai : ℤ),
      (x.LAY : ℤ), (x.MT : ℤ), (x.PARB : ℤ), (SC : ℤ)] with hargs
  have hm : args.map Int.toNat = sr2lake0prEnv0 x SC := by
    simp [hargs, sr2lake0prEnv0]
  have hG' := hG (sr2lnkrtEdIn SC args μ) (fun a ha => sr2lnkrtEd_in_out (Or.inl ha))
  rw [← hm] at hG'
  have hnn : ∀ a ∈ args, 0 ≤ a := by
    intro a ha
    simp only [hargs, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> positivity
  refine (sr2lnkrex_meets hp hdiv hpow hlog rfl (by norm_num) rfl hD hsp hsw hd hnn
    hG'.2.1).mono ?_ ?_
  · have := hG'.2.2; simp only [hargs] at this ⊢; omega
  · rintro r μ' ⟨h1, h2⟩
    exact ⟨by rw [h1, hG'.1], h2⟩

end Ex

/-- The memory facts are kept by changes at or above `SC`. -/
theorem sr2lake0pa_mem_tr {np0 nb : ℕ} {x : Sr2lake0prIn} {ν ν' : ℕ → ℤ} {SC : ℕ}
    (h : Sr2lake0prMem np0 nb x ν) (hl : x.LAY + 28 ≤ SC) (hm : x.MT + x.labS * x.labT < SC)
    (hp : x.PARB + np0 + 4 ≤ SC) (hp2 : x.PARB + 4 + nb ≤ SC) (hk : ∀ a < SC, ν' a = ν a) :
    Sr2lake0prMem np0 nb x ν' where
  nB := by rw [hk _ (by omega)]; exact h.nB
  mF := by rw [hk _ (by omega)]; exact h.mF
  mO := by rw [hk _ (by omega)]; exact h.mO
  RHO := by rw [hk _ (by omega)]; exact h.RHO
  rad := by rw [hk _ (by omega)]; exact h.rad
  labS := by rw [hk _ (by omega)]; exact h.labS
  labT := by rw [hk _ (by omega)]; exact h.labT
  JT := by rw [hk _ (by omega)]; exact h.JT
  M := by rw [hk _ (by omega)]; exact h.M
  zp0 := by rw [hk _ (by omega)]; exact h.zp0
  zm0 := by rw [hk _ (by omega)]; exact h.zm0
  zp1 := by rw [hk _ (by omega)]; exact h.zp1
  zm1 := by rw [hk _ (by omega)]; exact h.zm1
  ns := fun j hj => by rw [hk _ (by omega)]; exact h.ns j hj

section Tail

variable {lim : Limits} {P : Program} {d m base : ℕ}

set_option maxHeartbeats 1000000 in
/-- **The tail, instantiated.** -/
theorem sr2lake0pa_tail {loc μ : ℕ → ℤ} {x : Sr2lake0prIn} {np0 nb ck0 ck1 SC D : ℕ}
    {l0 l1 : List ℕ} (hd : d + 1 < lim.depth)
    (h3 : loc (18 + m + 3) = x.a0) (h4 : loc (18 + m + 4) = x.a1) (h5 : loc (18 + m + 5) = x.ax)
    (h6 : loc (18 + m + 6) = x.ak) (h7 : loc (18 + m + 7) = x.ai) (ha : loc (18 + m) = x.LAY)
    (hb : loc (18 + m + 1) = x.MT) (hp : loc (17 + m) = x.PARB) (hc : loc (18 + m + 2) = SC)
    (hcQ : P[base + 1]? = some (sr2lnkrexBody 9 8 (base + 3) (base + 4) (base + 5)
      (sr2lake0prEQ np0 nb ck0 ck1 l0 l1)))
    (hcP : P[base + 2]? = some (sr2lnkrexBody 9 8 (base + 3) (base + 4) (base + 5)
      (sr2lake0prEP np0 nb ck0 ck1 l0 l1)))
    (hdiv : P[base + 3]? = some srDivNatBody) (hpow : P[base + 4]? = some paPow2Body)
    (hlog : P[base + 5]? = some srLog2Body) (hkq : P[base + 6]? = some a1sKQBody)
    (hDQ : 9 + sr2lnkrexDep (sr2lake0prEQ np0 nb ck0 ck1 l0 l1) ≤ D)
    (hDP : 9 + sr2lnkrexDep (sr2lake0prEP np0 nb ck0 ck1 l0 l1) ≤ D)
    (hsp : SC + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hm : Sr2lake0prMem np0 nb x μ)
    (hok : Sr2lake0pgOK lim.word lim.space SC np0 nb ck0 ck1 l0 l1 x)
    (hw : ((2 * (8 * sr2lake0prP nb l0 l1 ck0 ck1 x) + 2 : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d (sr2lake0pcTail m base) ⟨loc, μ⟩
      (100 + (1000 + sr2lake0pgT nb l0 l1 x) + (100 + (200 + sr2lake0pgT nb l0 l1 x)) +
        a1sKQT (Nat.size (8 * sr2lake0prP nb l0 l1 ck0 ck1 x / sr2lake0prQ nb l0 l1 ck0 ck1 x)) +
        40)
      fun σ => σ.loc 0 = ((8 * sr2lake0prP nb l0 l1 ck0 ck1 x / sr2lake0prQ nb l0 l1 ck0 ck1 x :
        ℕ) : ℤ) ∧ ∀ a < SC, σ.mem a = μ a := by
  have hmt : ∀ ν : ℕ → ℤ, (∀ a < SC, ν a = μ a) → Sr2lake0prMem np0 nb x ν := fun ν hν =>
    sr2lake0pa_mem_tr hm (by have := hok.lay; omega) hok.mt hok.par hok.par2 hν
  have hQ1 : 1 ≤ sr2lake0prQ nb l0 l1 ck0 ck1 x := by
    obtain ⟨-, -, pI, pX, pK, p0, p1⟩ := sr2lake0pg_facts hok
    have : sr2lake0prQ nb l0 l1 ck0 ck1 x = sr2lake0prD0 nb l0 ck0 x * sr2lake0prD1 nb l1 ck1 x *
      sr2lake0prDX x * sr2lake0prDK x * sr2lake0prDI x := rfl
    rw [this]
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  refine sr2lake0pe_tail (SC := SC) (P8 := 8 * sr2lake0prP nb l0 l1 ck0 ck1 x)
    (Q := sr2lake0prQ nb l0 l1 ck0 ck1 x) (c0 := x.a0) (c1 := x.a1) (cX := x.ax) (cK := x.ak)
    (cI := x.ai) (LAY := x.LAY) (MT := x.MT) (PARB := x.PARB) (by omega) h3 h4 h5 h6 h7 ha hb hp hc
    ?_ ?_ ?_
  · exact sr2lake0pa_ex hcP hdiv hpow hlog hDP hsp hsw hd fun ν hν =>
      sr2lake0pg_P (hmt ν hν) hok
  · intro μ' hμ'
    exact sr2lake0pa_ex hcQ hdiv hpow hlog hDQ hsp hsw hd fun ν hν =>
      sr2lake0pg_Q (hmt ν fun a ha => (hν a ha).trans (hμ' a ha)) hok
  · intro μ'
    exact a1sKQ_meets hkq μ' hQ1 (by push_cast at hw ⊢; linarith)

end Tail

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
# W16(a) affine kind RAM, E0 pe: the installed code (`ModSr2LayAffineKindRamE0PCf`)

Prefix `sr2lake0pf`. From the installation of `sr2lake0pcCode` at `base`: the seven head
procedures at `base … base + 6` and the seven sub-procedure codes at their bases
(`sr2lake0pcOf`); and the locals of the main frame.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The installed code facts. -/
structure Sr2lake0pfF (P : Program) (base m np nb : ℕ) (eQ eP : Sr2lnkrexE)
    (dL dM d0 d1 dX dK dI : ℕ → List Stmt) (o : Sr2lake0pcO) : Prop where
  main : P[base]? = some (sr2lake0pcMain m np nb base o)
  eQ : P[base + 1]? = some (sr2lnkrexBody 9 8 (base + 3) (base + 4) (base + 5) eQ)
  eP : P[base + 2]? = some (sr2lnkrexBody 9 8 (base + 3) (base + 4) (base + 5) eP)
  div : P[base + 3]? = some srDivNatBody
  pow : P[base + 4]? = some paPow2Body
  log : P[base + 5]? = some srLog2Body
  kq : P[base + 6]? = some a1sKQBody
  cL : ∀ j < (dL o.oL).length, P[o.oL + j]? = (dL o.oL)[j]?
  cM : ∀ j < (dM o.oM).length, P[o.oM + j]? = (dM o.oM)[j]?
  c0 : ∀ j < (d0 o.oC0).length, P[o.oC0 + j]? = (d0 o.oC0)[j]?
  c1 : ∀ j < (d1 o.oC1).length, P[o.oC1 + j]? = (d1 o.oC1)[j]?
  cX : ∀ j < (dX o.oX).length, P[o.oX + j]? = (dX o.oX)[j]?
  cK : ∀ j < (dK o.oK).length, P[o.oK + j]? = (dK o.oK)[j]?
  cI : ∀ j < (dI o.oI).length, P[o.oI + j]? = (dI o.oI)[j]?

theorem sr2lake0pf_head {P : Program} {base : ℕ} {l r : List Stmt} {i : ℕ} {s : Stmt}
    (h : ∀ j < (l ++ r).length, P[base + j]? = (l ++ r)[j]?) (hi : i < l.length)
    (hs : l[i]? = some s) : P[base + i]? = some s := by
  rw [h i (by simp; omega), List.getElem?_append_left hi, hs]

set_option maxHeartbeats 1000000 in
/-- **The code facts.** -/
theorem sr2lake0pf_facts {P : Program} {base m np nb : ℕ} {eQ eP : Sr2lnkrexE}
    {dL dM d0 d1 dX dK dI : ℕ → List Stmt}
    (h : ∀ j < (sr2lake0pcCode m np nb base eQ eP dL dM d0 d1 dX dK dI).length,
      P[base + j]? = (sr2lake0pcCode m np nb base eQ eP dL dM d0 d1 dX dK dI)[j]?) :
    Sr2lake0pfF P base m np nb eQ eP dL dM d0 d1 dX dK dI
      (sr2lake0pcOf base (fun b => (dL b).length) (fun b => (dM b).length)
        (fun b => (d0 b).length) (fun b => (d1 b).length) (fun b => (dX b).length)
        (fun b => (dK b).length) (fun b => (dI b).length)) := by
  set o := sr2lake0pcOf base (fun b => (dL b).length) (fun b => (dM b).length)
    (fun b => (d0 b).length) (fun b => (d1 b).length) (fun b => (dX b).length)
    (fun b => (dK b).length) (fun b => (dI b).length) with ho
  set H := sr2lake0pcHead m np nb base o eQ eP with hH
  have eC : sr2lake0pcCode m np nb base eQ eP dL dM d0 d1 dX dK dI =
      H ++ dL o.oL ++ dM o.oM ++ d0 o.oC0 ++ d1 o.oC1 ++ dX o.oX ++ dK o.oK ++ dI o.oI := rfl
  rw [eC] at h
  have hH7 : H.length = 7 := rfl
  have hh : ∀ j < (H ++ (dL o.oL ++ dM o.oM ++ d0 o.oC0 ++ d1 o.oC1 ++ dX o.oX ++ dK o.oK ++
      dI o.oI)).length, P[base + j]? = (H ++ (dL o.oL ++ dM o.oM ++ d0 o.oC0 ++ d1 o.oC1 ++
      dX o.oX ++ dK o.oK ++ dI o.oI))[j]? := by
    simpa only [List.append_assoc] using h
  have oL : o.oL = base + 7 := rfl
  have oM : o.oM = o.oL + (dL o.oL).length := rfl
  have o0 : o.oC0 = o.oM + (dM o.oM).length := rfl
  have o1 : o.oC1 = o.oC0 + (d0 o.oC0).length := rfl
  have oX : o.oX = o.oC1 + (d1 o.oC1).length := rfl
  have oK : o.oK = o.oX + (dX o.oX).length := rfl
  have oI : o.oI = o.oK + (dK o.oK).length := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using sr2lake0pf_head (l := H) (i := 0) hh (by rw [hH7]; norm_num) rfl
  · exact sr2lake0pf_head (l := H) (i := 1) hh (by rw [hH7]; norm_num) rfl
  · exact sr2lake0pf_head (l := H) (i := 2) hh (by rw [hH7]; norm_num) rfl
  · exact sr2lake0pf_head (l := H) (i := 3) hh (by rw [hH7]; norm_num) rfl
  · exact sr2lake0pf_head (l := H) (i := 4) hh (by rw [hH7]; norm_num) rfl
  · exact sr2lake0pf_head (l := H) (i := 5) hh (by rw [hH7]; norm_num) rfl
  · exact sr2lake0pf_head (l := H) (i := 6) hh (by rw [hH7]; norm_num) rfl
  · exact sr2lake0pc_slice (base := base) (b := o.oL) (pre := H) (suf := dM o.oM ++ d0 o.oC0 ++ d1 o.oC1 ++ dX o.oX ++
      dK o.oK ++ dI o.oI) (by rw [hH7, oL]) (by simpa only [List.append_assoc] using h)
  · exact sr2lake0pc_slice (base := base) (b := o.oM) (pre := H ++ dL o.oL) (suf := d0 o.oC0 ++ d1 o.oC1 ++ dX o.oX ++
      dK o.oK ++ dI o.oI) (by simp only [List.length_append, hH7]; omega)
      (by simpa only [List.append_assoc] using h)
  · exact sr2lake0pc_slice (base := base) (b := o.oC0) (pre := H ++ dL o.oL ++ dM o.oM) (suf := d1 o.oC1 ++ dX o.oX ++
      dK o.oK ++ dI o.oI) (by simp only [List.length_append, hH7]; omega)
      (by simpa only [List.append_assoc] using h)
  · exact sr2lake0pc_slice (base := base) (b := o.oC1) (pre := H ++ dL o.oL ++ dM o.oM ++ d0 o.oC0) (suf := dX o.oX ++
      dK o.oK ++ dI o.oI) (by simp only [List.length_append, hH7]; omega)
      (by simpa only [List.append_assoc] using h)
  · exact sr2lake0pc_slice (base := base) (b := o.oX) (pre := H ++ dL o.oL ++ dM o.oM ++ d0 o.oC0 ++ d1 o.oC1)
      (suf := dK o.oK ++ dI o.oI) (by simp only [List.length_append, hH7]; omega)
      (by simpa only [List.append_assoc] using h)
  · exact sr2lake0pc_slice (base := base) (b := o.oK) (pre := H ++ dL o.oL ++ dM o.oM ++ d0 o.oC0 ++ d1 o.oC1 ++ dX o.oX)
      (suf := dI o.oI) (by simp only [List.length_append, hH7]; omega)
      (by simpa only [List.append_assoc] using h)
  · exact sr2lake0pc_slice (base := base) (b := o.oI) (pre := H ++ dL o.oL ++ dM o.oM ++ d0 o.oC0 ++ d1 o.oC1 ++ dX o.oX ++
      dK o.oK) (suf := []) (by simp only [List.length_append, hH7]; omega)
      (by simpa only [List.append_assoc, List.append_nil] using h)

/-! ## Locals of the main frame -/

theorem sr2lake0pf_frame_lt (A B : List ℤ) {i : ℕ} (h : i < A.length) :
    frame (A ++ B) i = frame A i := by
  simp only [frame, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem sr2lake0pf_frame_app (A B : List ℤ) (i : ℕ) :
    frame (A ++ B) (A.length + i) = frame B i := by
  simp only [frame, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : A.length ≤ A.length + i),
    Nat.add_sub_cancel_left]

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
# Dense visible kind RAM, pe: conditional pair sums over a digit prefix
(`ModSr2LayVisKindDenseRamPeCm`)

Prefix `sr2lvkdpe`. Generic (binary tag words, `ModSr2LayVisKindEst`).

* `sr2lvkdpeCmp w c d`: the values `x < 2^w` whose low `c` bits are `d 0, …, d (c−1)`.
  **`sr2lvkdpe_cmp_sum`**: they are exactly `fp + 2^c y`, `y < 2^{w−c}`, with
  `fp = Σ_{q<c} d q 2^q` (`sr2lvkdpeFp`).
* `sr2lvkdpeCyl Bt pre l`: the words of tag `l` compatible with the prefix `pre`. Tag `l` has
  `sr2lvkdpeR Bt len l = min Bt (len − Bt l)` fixed bits.
* **`sr2lvkdpe_mean_pair`**: the conditional mean over the completions of `pre` of a function of
  the words of two distinct tags is its mean over the two cylinders.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Compatible values of a window -/

/-- The fixed pattern `Σ_{q<c} d q 2^q`. -/
def sr2lvkdpeFp (d : ℕ → ℕ) (c : ℕ) : ℕ := ∑ q ∈ range c, d q * 2 ^ q

/-- Values `< 2^w` whose low `c` bits are `d 0, …, d (c−1)`. -/
def sr2lvkdpeCmp (w c : ℕ) (d : ℕ → ℕ) : Finset ℕ :=
  (range (2 ^ w)).filter fun x => ∀ q < c, x / 2 ^ q % 2 = d q

theorem sr2lvkdpe_fp_succ (d : ℕ → ℕ) (c : ℕ) :
    sr2lvkdpeFp d (c + 1) = d 0 + 2 * sr2lvkdpeFp (fun q => d (q + 1)) c := by
  unfold sr2lvkdpeFp
  rw [sum_range_succ', mul_sum, add_comm]
  congr 1
  · simp
  · exact sum_congr rfl fun q _ => by ring

theorem sr2lvkdpe_sum_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ n : ℕ, ∑ x ∈ range (2 * n), f x = ∑ i ∈ range n, (f (2 * i) + f (2 * i + 1))
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sr2lvkdpe_sum_two_mul f n, sum_range_succ, add_assoc]

theorem sr2lvkdpe_bit_cons (i b q : ℕ) (hb : b < 2) :
    (2 * i + b) / 2 ^ (q + 1) % 2 = i / 2 ^ q % 2 := by
  rw [pow_succ', ← Nat.div_div_eq_div_mul]
  congr 2
  omega

/-- **Compatible values**: `fp + 2^c y`. -/
theorem sr2lvkdpe_cmp_sum {M : Type*} [AddCommMonoid M] :
    ∀ (c w : ℕ) (d : ℕ → ℕ) (g : ℕ → M), c ≤ w → (∀ q < c, d q < 2) →
    ∑ x ∈ sr2lvkdpeCmp w c d, g x =
      ∑ y ∈ range (2 ^ (w - c)), g (sr2lvkdpeFp d c + 2 ^ c * y)
  | 0, w, d, g, _, _ => by
    simp [sr2lvkdpeCmp, sr2lvkdpeFp]
  | c + 1, w, d, g, hcw, hd => by
    obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
    have hd0 := hd 0 (by omega)
    have ih := sr2lvkdpe_cmp_sum c w' (fun q => d (q + 1)) (fun i => g (d 0 + 2 * i))
      (by omega) (fun q hq => hd (q + 1) (by omega))
    unfold sr2lvkdpeCmp at ih ⊢
    rw [sum_filter, pow_succ', sr2lvkdpe_sum_two_mul, show w' + 1 - (c + 1) = w' - c by omega]
    rw [sum_filter] at ih
    have hcond : ∀ i b, b < 2 → ((∀ q < c + 1, (2 * i + b) / 2 ^ q % 2 = d q) ↔
        (b = d 0 ∧ ∀ q < c, i / 2 ^ q % 2 = d (q + 1))) := by
      intro i b hb
      constructor
      · intro h
        refine ⟨?_, fun q hq => ?_⟩
        · have := h 0 (by omega); simp at this; omega
        · have := h (q + 1) (by omega); rwa [sr2lvkdpe_bit_cons i b q hb] at this
      · rintro ⟨h0, h1⟩ q hq
        rcases q with _ | q
        · simp; omega
        · rw [sr2lvkdpe_bit_cons i b q hb]; exact h1 q (by omega)
    have hstep : ∀ i, ((if ∀ q < c + 1, (2 * i) / 2 ^ q % 2 = d q then g (2 * i) else 0) +
        (if ∀ q < c + 1, (2 * i + 1) / 2 ^ q % 2 = d q then g (2 * i + 1) else 0)) =
        (if ∀ q < c, i / 2 ^ q % 2 = d (q + 1) then g (d 0 + 2 * i) else 0) := by
      intro i
      have h0 := hcond i 0 (by omega)
      have h1 := hcond i 1 (by omega)
      simp only [add_zero] at h0
      by_cases hc : ∀ q < c, i / 2 ^ q % 2 = d (q + 1)
      · rcases (show d 0 = 0 ∨ d 0 = 1 by omega) with e | e
        · rw [if_pos (h0.2 ⟨e.symm, hc⟩), if_neg (fun h => by have := (h1.1 h).1; omega),
            if_pos hc, e]; simp
        · rw [if_neg (fun h => by have := (h0.1 h).1; omega), if_pos (h1.2 ⟨e.symm, hc⟩),
            if_pos hc, e]; simp [add_comm]
      · rw [if_neg (fun h => hc (h0.1 h).2), if_neg (fun h => hc (h1.1 h).2), if_neg hc]; simp
    rw [sum_congr rfl fun i _ => hstep i, ih]
    refine sum_congr rfl fun y _ => ?_
    congr 1
    rw [sr2lvkdpe_fp_succ, pow_succ]
    ring

theorem sr2lvkdpe_cmp_card {c w : ℕ} {d : ℕ → ℕ} (hcw : c ≤ w) (hd : ∀ q < c, d q < 2) :
    (sr2lvkdpeCmp w c d).card = 2 ^ (w - c) := by
  rw [card_eq_sum_ones, sr2lvkdpe_cmp_sum c w d (fun _ => 1) hcw hd]
  simp

/-! ## 2. Sums over a product of finsets -/

/-- **Pair sums over a product of finsets.** -/
theorem sr2lvkdpe_pi_pair {τ β : Type*} [Fintype τ] [DecidableEq τ] [DecidableEq β]
    (C : τ → Finset β) (g : β → β → ℝ) {a b : τ} (hab : a ≠ b) :
    ∑ s ∈ Fintype.piFinset C, g (s a) (s b) =
      (∏ i ∈ (univ.erase a).erase b, ((C i).card : ℝ)) * ∑ x ∈ C a, ∑ y ∈ C b, g x y := by
  have hexp : ∀ s ∈ Fintype.piFinset C,
      g (s a) (s b) = ∑ x ∈ C a, ∑ y ∈ C b, g x y *
        ∏ i, (if i = a then (if s i = x then (1 : ℝ) else 0)
          else if i = b then (if s i = y then 1 else 0) else 1) := by
    intro s hs
    have hsa : s a ∈ C a := Fintype.mem_piFinset.mp hs a
    have hsb : s b ∈ C b := Fintype.mem_piFinset.mp hs b
    have hprod : ∀ x y, ∏ i, (if i = a then (if s i = x then (1 : ℝ) else 0)
          else if i = b then (if s i = y then 1 else 0) else 1) =
        (if s a = x then 1 else 0) * (if s b = y then 1 else 0) := by
      intro x y
      rw [← Finset.prod_erase_mul _ _ (mem_univ a),
        ← Finset.prod_erase_mul _ _ (mem_erase.mpr ⟨hab.symm, mem_univ b⟩)]
      rw [Finset.prod_eq_one]
      · simp only [hab.symm, ite_true, ite_false, one_mul]
        split_ifs <;> simp
      · intro i hi
        simp only [mem_erase] at hi
        simp [hi.1, hi.2.1]
    simp_rw [hprod]
    rw [sum_eq_single (s a), sum_eq_single (s b)]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · intro h; exact absurd hsb h
    · intro x _ hx
      apply sum_eq_zero; intro y _; simp [Ne.symm hx]
    · intro h; exact absurd hsa h
  rw [sum_congr rfl hexp, sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [← mul_sum]
  have hcount : ∑ s ∈ Fintype.piFinset C,
      ∏ i, (if i = a then (if s i = x then (1 : ℝ) else 0)
          else if i = b then (if s i = y then 1 else 0) else 1) =
      ∏ i ∈ (univ.erase a).erase b, ((C i).card : ℝ) := by
    rw [← Finset.prod_univ_sum (t := C)
      (f := fun i z => if i = a then (if z = x then (1 : ℝ) else 0)
          else if i = b then (if z = y then 1 else 0) else 1)]
    rw [← Finset.prod_erase_mul _ _ (mem_univ a),
      ← Finset.prod_erase_mul _ _ (mem_erase.mpr ⟨hab.symm, mem_univ b⟩)]
    have ha : ∑ z ∈ C a, (if a = a then (if z = x then (1 : ℝ) else 0)
        else if a = b then (if z = y then 1 else 0) else 1) = 1 := by
      simp [hx]
    have hb : ∑ z ∈ C b, (if b = a then (if z = x then (1 : ℝ) else 0)
        else if b = b then (if z = y then 1 else 0) else 1) = 1 := by
      simp [hab.symm, hy]
    rw [ha, hb, mul_one, mul_one]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [mem_erase] at hi
    simp [hi.1, hi.2.1]
  rw [hcount, mul_comm]

/-! ## 3. Tag words and the prefix -/

/-- Fixed bits of tag `l` at prefix length `len`. -/
def sr2lvkdpeR (Bt len l : ℕ) : ℕ := min Bt (len - Bt * l)

/-- The digits of tag `l` in the prefix. -/
def sr2lvkdpeD (Bt : ℕ) (pre : List ℕ) (l : ℕ) : ℕ → ℕ := fun q => pre.getD (Bt * l + q) 0

/-- The words of tag `l` compatible with the prefix. -/
def sr2lvkdpeCyl (Bt : ℕ) (pre : List ℕ) (l : ℕ) : Finset ℕ :=
  sr2lvkdpeCmp Bt (sr2lvkdpeR Bt pre.length l) (sr2lvkdpeD Bt pre l)

theorem sr2lvkdpe_D_lt {Bt : ℕ} {pre : List ℕ} (hlt : ∀ x ∈ pre, x < 2) (l q : ℕ) :
    sr2lvkdpeD Bt pre l q < 2 := by
  unfold sr2lvkdpeD
  rw [List.getD_eq_getElem?_getD]
  rcases h : pre[Bt * l + q]? with _ | x
  · simp
  · simpa using hlt x (List.mem_of_getElem? h)

theorem sr2lvkdpe_cyl_card {Bt : ℕ} {pre : List ℕ} (hlt : ∀ x ∈ pre, x < 2) (l : ℕ) :
    (sr2lvkdpeCyl Bt pre l).card = 2 ^ (Bt - sr2lvkdpeR Bt pre.length l) :=
  sr2lvkdpe_cmp_card (min_le_left _ _) fun q _ => sr2lvkdpe_D_lt hlt l q

/-- A bit of a tag word is a digit. -/
theorem sr2lvkdpe_word_bit {nT Bt : ℕ} (φ : Fin (nT * Bt) → Fin 2) (l : Fin nT) (q : Fin Bt) :
    (sr2lveWord φ l : ℕ) / 2 ^ (q : ℕ) % 2 = (φ (finProdFinEquiv (l, q)) : ℕ) := by
  have := congrArg (fun f => (f q : ℕ))
    (finFunctionFinEquiv.symm_apply_apply fun q : Fin Bt => φ (finProdFinEquiv (l, q)))
  exact this

theorem sr2lvkdpe_prefix_iff {nd : ℕ} (φ : Fin nd → Fin 2) {pre : List ℕ}
    (hlen : pre.length ≤ nd) :
    pre <+: sr2lcDigits φ ↔ ∀ i (hi : i < pre.length), (φ ⟨i, by omega⟩ : ℕ) = pre[i] := by
  rw [List.prefix_iff_eq_take]
  constructor
  · intro h i hi
    have h2 : pre[i] = (List.take pre.length (sr2lcDigits φ))[i]'(by
        simp [sr2lcDigits]; omega) := by
      simp only [← h]
    rw [h2]; simp [sr2lcDigits]
  · intro h
    apply List.ext_getElem
    · simp [sr2lcDigits]; omega
    · intro n h1 h2
      rw [← h n h1]; simp [sr2lcDigits]

/-- The cylinder of tag `l` as a finset of `Fin (2^Bt)`. -/
def sr2lvkdpeCylF (Bt : ℕ) (pre : List ℕ) (nT : ℕ) (l : Fin nT) : Finset (Fin (2 ^ Bt)) :=
  univ.filter fun x => (x : ℕ) ∈ sr2lvkdpeCyl Bt pre l

/-- **The completions of a prefix** are the word tuples in the cylinders. -/
theorem sr2lvkdpe_ext_iff {nT Bt : ℕ} (φ : Fin (nT * Bt) → Fin 2) {pre : List ℕ}
    (hlen : pre.length ≤ nT * Bt) :
    pre <+: sr2lcDigits φ ↔ sr2lveEquiv nT Bt φ ∈ Fintype.piFinset (sr2lvkdpeCylF Bt pre nT) := by
  rw [sr2lvkdpe_prefix_iff φ hlen, Fintype.mem_piFinset]
  simp only [sr2lvkdpeCylF, mem_filter, mem_univ, true_and, sr2lvkdpeCyl, sr2lvkdpeCmp,
    mem_range, sr2lveEquiv_apply]
  constructor
  · intro h l
    refine ⟨(sr2lveWord φ l).2, fun q hq => ?_⟩
    have hqB : q < Bt := lt_of_lt_of_le hq (min_le_left _ _)
    rw [sr2lvkdpe_word_bit φ l ⟨q, hqB⟩]
    have hi : Bt * l + q < pre.length := by
      have := lt_of_lt_of_le hq (min_le_right _ _); omega
    have e := h (Bt * l + q) hi
    have he : (finProdFinEquiv (l, (⟨q, hqB⟩ : Fin Bt)) : Fin (nT * Bt)) = ⟨Bt * l + q, by omega⟩ := by
      ext; simp [finProdFinEquiv]; ring
    rw [he, e, sr2lvkdpeD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  · intro h i hi
    have hBt : 0 < Bt := by
      rcases Nat.eq_zero_or_pos Bt with h0 | h0
      · subst h0; rw [Nat.mul_zero] at hlen; omega
      · exact h0
    set l := i / Bt
    set q := i % Bt
    have hiq : i = Bt * l + q := (Nat.div_add_mod i Bt).symm
    have hl : l < nT := by
      have : i < nT * Bt := by omega
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact this)
    have hq : q < Bt := Nat.mod_lt _ hBt
    have hqr : q < sr2lvkdpeR Bt pre.length l := by
      unfold sr2lvkdpeR; rw [lt_min_iff]; omega
    have e := (h ⟨l, hl⟩).2 q hqr
    rw [sr2lvkdpe_word_bit φ ⟨l, hl⟩ ⟨q, hq⟩] at e
    have he : (finProdFinEquiv ((⟨l, hl⟩ : Fin nT), (⟨q, hq⟩ : Fin Bt)) : Fin (nT * Bt)) =
        ⟨i, by omega⟩ := by
      ext; simp [finProdFinEquiv]; omega
    rw [he] at e
    rw [e, sr2lvkdpeD, List.getD_eq_getElem?_getD]
    simp only
    rw [← hiq, List.getElem?_eq_getElem hi]
    rfl

/-- Sums over the completions of a prefix. -/
theorem sr2lvkdpe_ext_sum {nT Bt : ℕ} {pre : List ℕ} (hlen : pre.length ≤ nT * Bt)
    (F : (Fin nT → Fin (2 ^ Bt)) → ℝ) :
    ∑ φ ∈ sr2lceExt (nT * Bt) 2 pre, F (sr2lveEquiv nT Bt φ) =
      ∑ s ∈ Fintype.piFinset (sr2lvkdpeCylF Bt pre nT), F s := by
  unfold sr2lceExt
  rw [sum_filter]
  have hr : ∑ s ∈ Fintype.piFinset (sr2lvkdpeCylF Bt pre nT), F s =
      ∑ s, if s ∈ Fintype.piFinset (sr2lvkdpeCylF Bt pre nT) then F s else 0 := by
    rw [← sum_filter]; congr 1; ext; simp
  rw [hr, ← Equiv.sum_comp (sr2lveEquiv nT Bt)
    (fun s => if s ∈ Fintype.piFinset (sr2lvkdpeCylF Bt pre nT) then F s else 0)]
  refine sum_congr rfl fun φ _ => ?_
  rw [if_congr (sr2lvkdpe_ext_iff φ hlen) rfl rfl]

theorem sr2lvkdpe_cylF_sum {Bt : ℕ} (pre : List ℕ) (nT : ℕ) (l : Fin nT) (h : ℕ → ℝ) :
    ∑ x ∈ sr2lvkdpeCylF Bt pre nT l, h x = ∑ x ∈ sr2lvkdpeCyl Bt pre l, h x := by
  unfold sr2lvkdpeCylF
  rw [sum_filter]
  rw [Fin.sum_univ_eq_sum_range (fun x => if x ∈ sr2lvkdpeCyl Bt pre l then h x else 0)]
  rw [← sum_filter]
  congr 1
  ext x
  simp only [mem_filter, mem_range, sr2lvkdpeCyl, sr2lvkdpeCmp]
  tauto

theorem sr2lvkdpe_cylF_card {Bt : ℕ} (pre : List ℕ) (nT : ℕ) (l : Fin nT) :
    ((sr2lvkdpeCylF Bt pre nT l).card : ℝ) = ((sr2lvkdpeCyl Bt pre l).card : ℝ) := by
  have := sr2lvkdpe_cylF_sum (Bt := Bt) pre nT l (fun _ => 1)
  simpa using this

/-- **Conditional pair means**: over the completions of `pre`, a function of the words of two
distinct tags has the mean of the two cylinders. -/
theorem sr2lvkdpe_mean_pair {nT Bt : ℕ} {pre : List ℕ} (hlen : pre.length ≤ nT * Bt)
    (hlt : ∀ x ∈ pre, x < 2) (g : ℕ → ℕ → ℝ) {l₁ l₂ : ℕ} (h₁ : l₁ < nT) (h₂ : l₂ < nT)
    (hne : l₁ ≠ l₂) :
    (∑ φ ∈ sr2lceExt (nT * Bt) 2 pre, g (sr2lveWordN φ l₁) (sr2lveWordN φ l₂)) /
        ((sr2lceExt (nT * Bt) 2 pre).card : ℝ) =
      (∑ x ∈ sr2lvkdpeCyl Bt pre l₁, ∑ y ∈ sr2lvkdpeCyl Bt pre l₂, g x y) /
        (((sr2lvkdpeCyl Bt pre l₁).card : ℝ) * (sr2lvkdpeCyl Bt pre l₂).card) := by
  obtain ⟨a, ha⟩ : ∃ a : Fin nT, a = ⟨l₁, h₁⟩ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin nT, b = ⟨l₂, h₂⟩ := ⟨_, rfl⟩
  have hab : a ≠ b := fun h => hne (by rw [ha, hb] at h; exact congrArg Fin.val h)
  have hw : ∀ φ : Fin (nT * Bt) → Fin 2, ∀ l (hl : l < nT),
      sr2lveWordN φ l = (sr2lveEquiv nT Bt φ ⟨l, hl⟩ : ℕ) := by
    intro φ l hl; simp [sr2lveWordN, hl, sr2lveEquiv_apply]
  have hnum : ∑ φ ∈ sr2lceExt (nT * Bt) 2 pre, g (sr2lveWordN φ l₁) (sr2lveWordN φ l₂) =
      ∑ φ ∈ sr2lceExt (nT * Bt) 2 pre,
        (fun s : Fin nT → Fin (2 ^ Bt) => g (s a : ℕ) (s b : ℕ)) (sr2lveEquiv nT Bt φ) :=
    sum_congr rfl fun φ _ => by rw [hw φ l₁ h₁, hw φ l₂ h₂, ha, hb]
  have hcard : ((sr2lceExt (nT * Bt) 2 pre).card : ℝ) =
      ∑ φ ∈ sr2lceExt (nT * Bt) 2 pre,
        (fun _ : Fin nT → Fin (2 ^ Bt) => (1 : ℝ)) (sr2lveEquiv nT Bt φ) := by simp
  rw [hnum, hcard, sr2lvkdpe_ext_sum hlen (fun s => g (s a : ℕ) (s b : ℕ)),
    sr2lvkdpe_ext_sum hlen (fun _ => (1 : ℝ)),
    sr2lvkdpe_pi_pair _ (fun x y : Fin (2 ^ Bt) => g (x : ℕ) (y : ℕ)) hab]
  have hone : ∑ s ∈ Fintype.piFinset (sr2lvkdpeCylF Bt pre nT),
      (fun _ : Fin nT → Fin (2 ^ Bt) => (1 : ℝ)) s =
      ∏ i, ((sr2lvkdpeCylF Bt pre nT i).card : ℝ) := by
    rw [sum_const, Fintype.card_piFinset]; simp
  rw [hone, ← Finset.prod_erase_mul _ _ (mem_univ a),
    ← Finset.prod_erase_mul _ _ (mem_erase.mpr ⟨hab.symm, mem_univ b⟩)]
  have hpos : ∀ i, (0 : ℝ) < (sr2lvkdpeCylF Bt pre nT i).card := by
    intro i
    rw [sr2lvkdpe_cylF_card, sr2lvkdpe_cyl_card hlt]
    positivity
  have hP : (0 : ℝ) < ∏ i ∈ (univ.erase a).erase b, ((sr2lvkdpeCylF Bt pre nT i).card : ℝ) :=
    prod_pos fun i _ => hpos i
  have c1 := sr2lvkdpe_cylF_card (Bt := Bt) pre nT a
  have c2 := sr2lvkdpe_cylF_card (Bt := Bt) pre nT b
  rw [ha] at c1; rw [hb] at c2
  have e2 : ∑ x ∈ sr2lvkdpeCylF Bt pre nT a, ∑ y ∈ sr2lvkdpeCylF Bt pre nT b,
      g (x : ℕ) (y : ℕ) = ∑ x ∈ sr2lvkdpeCyl Bt pre l₁, ∑ y ∈ sr2lvkdpeCyl Bt pre l₂, g x y := by
    rw [sr2lvkdpe_cylF_sum pre nT a (fun x => ∑ y ∈ sr2lvkdpeCylF Bt pre nT b, g x (y : ℕ))]
    rw [ha]
    refine sum_congr rfl fun x _ => ?_
    rw [sr2lvkdpe_cylF_sum pre nT b (fun y => g x y), hb]
  have pa := hpos a
  have pb := hpos b
  rw [ha] at pa ⊢; rw [hb] at pb ⊢
  rw [ha, hb] at e2 hP
  rw [e2, c1, c2]
  rw [c1] at pa; rw [c2] at pb
  generalize (∏ i ∈ (univ.erase (⟨l₁, h₁⟩ : Fin nT)).erase ⟨l₂, h₂⟩,
    ((sr2lvkdpeCylF Bt pre nT i).card : ℝ)) = P at hP ⊢
  generalize ((sr2lvkdpeCyl Bt pre l₁).card : ℝ) = A at pa ⊢
  generalize ((sr2lvkdpeCyl Bt pre l₂).card : ℝ) = B at pb ⊢
  field_simp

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
# Projected visible kind RAM, pe: the string-cell product as an expression
(`ModSr2LayVisKindProjRamPeX`)

Prefix `sr2vpe`. Generic over the projected groups `gs`, their constants `yc, ac, C, Q` and the
lookup tables `tabs g` (program constants).

At an environment `E` of length `n`, with the param block address at level `kPB`, the digit
address at `kFR` and the two tags and fixed bit counts at `kL₁ kR₁ kL₂ kR₂`,
`sr2vpeXProj` is `Π_{s < t} Π_{g ∈ gs} Π_{c < kk g} tabs g [key₁ · Q g + key₂]` with
`key_i = ch_i C + 2^{r_i} + v_i`: the chunk `ch_i = l_i / 2^{oY} mod 2^{yc}`, the fixed string bits
`r_i = min (R_i − oA) ac` and their value `v_i = Σ_{q < r_i} digit (l_i Bt + oA + q) 2^q`.
The offsets are read from the param block (ModSr2LayVisKindProjRamPar layout):
`oY = nKr + s RW₂ + pre₂ g + c yc`, `oA = NFd + NOd + s RW₃ + pre₃ g + c ac`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Builders -/

section X

variable (kPB kFR : ℕ) (yc ac : ℕ → ℕ)

/-- Read of the param block at offset `o`. -/
def sr2vpeXP (o : ℕ) : Sr2lnkrexE := .ld (.add (.v kPB) (.c o))


/-- Chunk offset of cell `(s, g, c)`, `s` at level `n`, `c` at level `n + 1`. -/
def sr2vpeXOY (n g : ℕ) : Sr2lnkrexE :=
  .add (.add (.add (sr2vpeXP kPB 11) (.mul (.v n) (sr2vpeXP kPB 20)))
    (sr2vpeXP kPB (32 + 16 * g + 10))) (.mul (.v (n + 1)) (.c (yc g)))

/-- String offset of cell `(s, g, c)` inside the tag word. -/
def sr2vpeXOA (n g : ℕ) : Sr2lnkrexE :=
  .add (.add (.add (.add (sr2vpeXP kPB 5) (sr2vpeXP kPB 7)) (.mul (.v n) (sr2vpeXP kPB 21)))
    (sr2vpeXP kPB (32 + 16 * g + 11))) (.mul (.v (n + 1)) (.c (ac g)))

/-- Fixed string bits `min (R − oA) ac`. -/
def sr2vpeXR (n g kR : ℕ) : Sr2lnkrexE :=
  .lt (.sub (.v kR) (sr2vpeXOA kPB ac n g)) (.c (ac g)) (.sub (.v kR) (sr2vpeXOA kPB ac n g))
    (.c (ac g))

/-- One fixed digit, `[q < r] · digit · 2^q`. -/
def sr2vpeXD (n g kL kR q : ℕ) : Sr2lnkrexE :=
  .lt (.c q) (sr2vpeXR kPB ac n g kR)
    (.mul (.ld (.add (.add (.add (.v kFR) (.mul (.v kL) (sr2vpeXP kPB 4)))
      (sr2vpeXOA kPB ac n g)) (.c q))) (.c (2 ^ q))) (.c 0)

/-- Sum of a list of expressions. -/
def sr2vpeXSum : List Sr2lnkrexE → Sr2lnkrexE
  | [] => .c 0
  | e :: es => .add e (sr2vpeXSum es)

/-- Product of a list of expressions. -/
def sr2vpeXMulL : List Sr2lnkrexE → Sr2lnkrexE
  | [] => .c 1
  | e :: es => .mul e (sr2vpeXMulL es)

/-- The chunk `l / 2^{oY} mod 2^{yc}` of tag `l` (level `kL`) at cell `(s, g, c)`, at env length
`n + 2`, by long division (`O(log²)` steps; plain `div` costs the quotient). -/
def sr2vpeXCh (n g kL : ℕ) : Sr2lnkrexE :=
  .lett (sr2vpeXOY kPB yc n g)
    (sr2lnkrexmLmd (n + 3) (sr2lnkrexmLdiv (n + 3) (.v kL) (.pow2 (.v (n + 2)))) (.c (2 ^ yc g)))

/-- The key of one tag at cell `(s, g, c)`. -/
def sr2vpeXKey (C : ℕ → ℕ) (n g kL kR : ℕ) : Sr2lnkrexE :=
  .add (.mul (sr2vpeXCh kPB yc n g kL) (.c (C g)))
    (.add (.pow2 (sr2vpeXR kPB ac n g kR))
      (sr2vpeXSum ((List.range (ac g)).map (sr2vpeXD kPB kFR ac n g kL kR))))

/-- The table entry of cell `(s, g, c)` of the tag pair. -/
def sr2vpeXCell (C Q : ℕ → ℕ) (tabs : ℕ → List ℕ) (n g kL₁ kR₁ kL₂ kR₂ : ℕ) : Sr2lnkrexE :=
  .tab (tabs g) (.add (.mul (sr2vpeXKey kPB kFR yc ac C n g kL₁ kR₁) (.c (Q g)))
    (sr2vpeXKey kPB kFR yc ac C n g kL₂ kR₂))

/-- **The string-cell product** at an environment of length `n`. -/
def sr2vpeXProj (C Q : ℕ → ℕ) (tabs : ℕ → List ℕ) (gs : List ℕ) (n kL₁ kR₁ kL₂ kR₂ : ℕ) :
    Sr2lnkrexE :=
  .red .prod (sr2vpeXP kPB 12) (.c 1) (sr2vpeXMulL (gs.map fun g =>
    .red .prod (sr2vpeXP kPB (32 + 16 * g + 7)) (.c 1)
      (sr2vpeXCell kPB kFR yc ac C Q tabs n g kL₁ kR₁ kL₂ kR₂)))

end X

/-! ## 2. Values -/

theorem sr2vpe_it_prod (f : List ℕ → ℕ) (env : List ℕ) :
    ∀ m, sr2lnkrexIt .prod f env 1 m = ∏ j ∈ range m, f (env ++ [j])
  | 0 => by simp [sr2lnkrexIt]
  | m + 1 => by
    rw [sr2lnkrexIt, sr2vpe_it_prod f env m, prod_range_succ]
    rfl

theorem sr2vpe_ev_sum (ν : ℕ → ℤ) (env : List ℕ) :
    ∀ l : List Sr2lnkrexE,
      sr2lnkrexEv ν (sr2vpeXSum l) env = (l.map fun e => sr2lnkrexEv ν e env).sum
  | [] => rfl
  | e :: es => by simp [sr2vpeXSum, sr2lnkrexEv, sr2vpe_ev_sum ν env es]

theorem sr2vpe_ev_mulL (ν : ℕ → ℤ) (env : List ℕ) :
    ∀ l : List Sr2lnkrexE,
      sr2lnkrexEv ν (sr2vpeXMulL l) env = (l.map fun e => sr2lnkrexEv ν e env).prod
  | [] => rfl
  | e :: es => by simp [sr2vpeXMulL, sr2lnkrexEv, sr2vpe_ev_mulL ν env es]

/-- The fixed-digit value `Σ_{q<r} d q 2^q` as a sum over `q < a` (`r ≤ a`). -/
theorem sr2vpe_fp_range {a r : ℕ} (d : ℕ → ℕ) (hr : r ≤ a) :
    ((List.range a).map fun q => if q < r then d q * 2 ^ q else 0).sum = sr2lvkdpeFp d r := by
  have e : ((List.range a).map fun q => if q < r then d q * 2 ^ q else 0).sum =
      ∑ q ∈ range a, if q < r then d q * 2 ^ q else 0 := by
    rw [Finset.sum_range, ← List.sum_ofFn]; congr 1
    apply List.ext_get <;> simp
  rw [e]
  unfold sr2lvkdpeFp
  rw [← sum_range_add_sum_Ico _ hr]
  rw [sum_congr rfl fun q hq => if_pos (mem_range.1 hq)]
  rw [sum_eq_zero fun q hq => if_neg (by simp at hq; omega), add_zero]


/-- The value of a long-division chunk `x / 2^y mod m` of two variables. -/
theorem sr2vpe_chunk_ev (ν : ℕ → ℤ) {env : List ℕ} {ℓ : ℕ} (hℓ : env.length = ℓ) {kL kO : ℕ}
    (hkL : kL < ℓ) (hkO : kO < ℓ) {m : ℕ} (hm : 1 ≤ m) :
    sr2lnkrexEv ν (sr2lnkrexmLmd ℓ (sr2lnkrexmLdiv ℓ (.v kL) (.pow2 (.v kO))) (.c m)) env =
      env.getD kL 0 / 2 ^ env.getD kO 0 % m := by
  set x := env.getD kL 0
  set y := env.getD kO 0
  generalize hP : 2 ^ y = P
  have hP1 : 1 ≤ P := by rw [← hP]; exact Nat.one_le_two_pow
  have hq : x / P ≤ x := Nat.div_le_self x P
  set Wn : ℕ := 16 * (x + P + 2) + P + y + 16 * (x + m + 2) + 100 with hWn
  have hWle : ∀ a : ℕ, a ≤ Wn → (a : ℤ) ≤ (Wn : ℤ) := fun a h => by exact_mod_cast h
  have ha : Sr2lnkrexG (Wn : ℤ) 0 0 0 ν (.v kL) env x 15 :=
    Sr2lnkrexG.v (by omega) (hWle _ (by omega))
  have hy : (env ++ [x]).getD kO 0 = y := sr2lnkrexm_getD_left _ (by omega)
  have hb0 : Sr2lnkrexG (Wn : ℤ) 0 0 0 ν (.v kO) (env ++ [x]) y 15 :=
    Sr2lnkrexG.vat (by simp; omega) hy (hWle _ (by omega))
  have hb : Sr2lnkrexG (Wn : ℤ) 0 0 0 ν (.pow2 (.v kO)) (env ++ [x]) (2 ^ y) (15 + 50 + 30 * y) :=
    Sr2lnkrexG.pow2 hb0 (hWle _ (by rw [hP]; omega))
  rw [hP] at hb
  have hd := Sr2lnkrexG.ldiv hℓ ha hb hP1 (hWle _ (by omega))
  have hc : Sr2lnkrexG (Wn : ℤ) 0 0 0 ν (.c m) (env ++ [x / P]) m 10 :=
    Sr2lnkrexG.c (hWle _ (by omega))
  exact (Sr2lnkrexG.lmd hℓ hd hc hm (hWle _ (by omega))).1

theorem sr2vpe_lt_min (a b : ℕ) : (if a < b then a else b) = min a b := by
  split <;> omega

/-- The offsets of a cell, from the param block values `pv`. -/
def sr2vpeOY (yc : ℕ → ℕ) (pv : ℕ → ℕ) (s g c : ℕ) : ℕ :=
  pv 11 + s * pv 20 + pv (32 + 16 * g + 10) + c * yc g

def sr2vpeOA (ac : ℕ → ℕ) (pv : ℕ → ℕ) (s g c : ℕ) : ℕ :=
  pv 5 + pv 7 + s * pv 21 + pv (32 + 16 * g + 11) + c * ac g

/-- The key value of tag `(L, R)` at cell `(s, g, c)` with digits `dg`. -/
def sr2vpeKV (yc ac C : ℕ → ℕ) (pv dg : ℕ → ℕ) (L R s g c : ℕ) : ℕ :=
  L / 2 ^ sr2vpeOY yc pv s g c % 2 ^ yc g * C g +
    (2 ^ min (R - sr2vpeOA ac pv s g c) (ac g) +
      sr2lvkdpeFp (fun q => dg (L * pv 4 + sr2vpeOA ac pv s g c + q))
        (min (R - sr2vpeOA ac pv s g c) (ac g)))

set_option maxHeartbeats 4000000 in
/-- **The value of the key expression.** -/
theorem sr2vpe_key_ev {kPB kFR : ℕ} {yc ac C : ℕ → ℕ} {n g kL kR : ℕ} (ν : ℕ → ℤ)
    (E : List ℕ) (s c : ℕ) (hn : E.length = n) {PB FR L R : ℕ} (pv dg : ℕ → ℕ)
    (hkPB : kPB < n) (hkFR : kFR < n) (hkL : kL < n) (hkR : kR < n)
    (hPB : E.getD kPB 0 = PB) (hFR : E.getD kFR 0 = FR) (hL : E.getD kL 0 = L)
    (hR : E.getD kR 0 = R) (hpv : ∀ o, (ν (PB + o)).toNat = pv o)
    (hdg : ∀ i < L * pv 4 + R, L * pv 4 ≤ i → ν (FR + i) = (dg i : ℤ)) :
    sr2lnkrexEv ν (sr2vpeXKey kPB kFR yc ac C n g kL kR) (E ++ [s, c]) =
      sr2vpeKV yc ac C pv dg L R s g c := by
  have gE : ∀ k < n, (E ++ [s, c]).getD k 0 = E.getD k 0 := by
    intro k hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD]
  have gs : (E ++ [s, c]).getD n 0 = s := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]; simp [hn]
  have gc : (E ++ [s, c]).getD (n + 1) 0 = c := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp [hn, show n + 1 - n = 1 by omega]
  have hP : ∀ o, sr2lnkrexEv ν (sr2vpeXP kPB o) (E ++ [s, c]) = pv o := by
    intro o
    simp only [sr2vpeXP, sr2lnkrexEv, gE kPB hkPB, hPB, hpv]
  have hOY : sr2lnkrexEv ν (sr2vpeXOY kPB yc n g) (E ++ [s, c]) = sr2vpeOY yc pv s g c := by
    simp only [sr2vpeXOY, sr2lnkrexEv, hP, gs, gc, sr2vpeOY]
  have hOA : sr2lnkrexEv ν (sr2vpeXOA kPB ac n g) (E ++ [s, c]) = sr2vpeOA ac pv s g c := by
    simp only [sr2vpeXOA, sr2lnkrexEv, hP, gs, gc, sr2vpeOA]
  have hRv : sr2lnkrexEv ν (sr2vpeXR kPB ac n g kR) (E ++ [s, c]) =
      min (R - sr2vpeOA ac pv s g c) (ac g) := by
    simp only [sr2vpeXR, sr2lnkrexEv, hOA, gE kR hkR, hR, sr2vpe_lt_min]
  have hD : ∀ q ∈ List.range (ac g), sr2lnkrexEv ν (sr2vpeXD kPB kFR ac n g kL kR q) (E ++ [s, c]) =
      if q < min (R - sr2vpeOA ac pv s g c) (ac g) then
        dg (L * pv 4 + sr2vpeOA ac pv s g c + q) * 2 ^ q else 0 := by
    intro q _
    simp only [sr2vpeXD, sr2lnkrexEv, hRv]
    split_ifs with hq
    · simp only [hOA, gE kFR hkFR, hFR, gE kL hkL, hL, hP]
      rw [show FR + L * pv 4 + sr2vpeOA ac pv s g c + q = FR + (L * pv 4 + sr2vpeOA ac pv s g c + q)
        by ring, hdg _ (by omega) (by omega), Int.toNat_natCast]
    · rfl
  have hCh : sr2lnkrexEv ν (sr2vpeXCh kPB yc n g kL) (E ++ [s, c]) =
      L / 2 ^ sr2vpeOY yc pv s g c % 2 ^ yc g := by
    simp only [sr2vpeXCh, sr2lnkrexEv, hOY]
    have hl : ((E ++ [s, c]) ++ [sr2vpeOY yc pv s g c]).length = n + 3 := by simp [hn]
    have hgL : ((E ++ [s, c]) ++ [sr2vpeOY yc pv s g c]).getD kL 0 = L := by
      rw [sr2lnkrexm_getD_left _ (by simp; omega), gE kL hkL, hL]
    have hgO : ((E ++ [s, c]) ++ [sr2vpeOY yc pv s g c]).getD (n + 2) 0 =
        sr2vpeOY yc pv s g c := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hn])]
      simp [hn]
    rw [sr2vpe_chunk_ev ν hl (by omega) (by omega) Nat.one_le_two_pow, hgL, hgO]
  simp only [sr2vpeXKey, sr2lnkrexEv, hCh, hRv, sr2vpe_ev_sum,
    List.map_map, Function.comp_def]
  rw [List.map_congr_left hD, sr2vpe_fp_range _ (min_le_right _ _)]
  rfl

set_option maxHeartbeats 4000000 in
/-- **The value of the string-cell product expression.** -/
theorem sr2vpe_X_ev {kPB kFR : ℕ} {yc ac C Q : ℕ → ℕ} {tabs : ℕ → List ℕ} {gs : List ℕ}
    {n kL₁ kR₁ kL₂ kR₂ : ℕ} (ν : ℕ → ℤ) (E : List ℕ) (hn : E.length = n)
    {PB FR L₁ R₁ L₂ R₂ : ℕ} (pv dg : ℕ → ℕ)
    (hkPB : kPB < n) (hkFR : kFR < n) (hkL₁ : kL₁ < n) (hkR₁ : kR₁ < n) (hkL₂ : kL₂ < n)
    (hkR₂ : kR₂ < n) (hPB : E.getD kPB 0 = PB) (hFR : E.getD kFR 0 = FR)
    (hL₁ : E.getD kL₁ 0 = L₁) (hR₁ : E.getD kR₁ 0 = R₁) (hL₂ : E.getD kL₂ 0 = L₂)
    (hR₂ : E.getD kR₂ 0 = R₂) (hpv : ∀ o, (ν (PB + o)).toNat = pv o)
    (hdg₁ : ∀ i < L₁ * pv 4 + R₁, L₁ * pv 4 ≤ i → ν (FR + i) = (dg i : ℤ))
    (hdg₂ : ∀ i < L₂ * pv 4 + R₂, L₂ * pv 4 ≤ i → ν (FR + i) = (dg i : ℤ)) :
    sr2lnkrexEv ν (sr2vpeXProj kPB kFR yc ac C Q tabs gs n kL₁ kR₁ kL₂ kR₂) E =
      ∏ s ∈ range (pv 12), (gs.map fun g => ∏ c ∈ range (pv (32 + 16 * g + 7)),
        (tabs g).getD (sr2vpeKV yc ac C pv dg L₁ R₁ s g c * Q g +
          sr2vpeKV yc ac C pv dg L₂ R₂ s g c) 0).prod := by
  have gE : ∀ (x : List ℕ), ∀ k < n, (E ++ x).getD k 0 = E.getD k 0 := by
    intro x k hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD]
  have hP : ∀ x o, sr2lnkrexEv ν (sr2vpeXP kPB o) (E ++ x) = pv o := by
    intro x o
    simp only [sr2vpeXP, sr2lnkrexEv, gE x kPB hkPB, hPB, hpv]
  have hP0 : ∀ o, sr2lnkrexEv ν (sr2vpeXP kPB o) E = pv o := fun o => by
    simpa using hP [] o
  simp only [sr2vpeXProj, sr2lnkrexEv, hP0, sr2vpe_it_prod]
  refine prod_congr rfl fun s _ => ?_
  rw [sr2vpe_ev_mulL, List.map_map]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  simp only [Function.comp_apply, sr2lnkrexEv, hP, sr2vpe_it_prod]
  refine prod_congr rfl fun c _ => ?_
  rw [List.append_assoc, List.singleton_append]
  simp only [sr2vpeXCell, sr2lnkrexEv]
  rw [sr2vpe_key_ev ν E s c hn pv dg hkPB hkFR hkL₁ hkR₁ hPB hFR hL₁ hR₁ hpv hdg₁,
    sr2vpe_key_ev ν E s c hn pv dg hkPB hkFR hkL₂ hkR₂ hPB hFR hL₂ hR₂ hpv hdg₂]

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
# Projected visible kind RAM, pe: splitting cylinders into windows (`ModSr2LayVisKindProjRamPeSp`)

Prefix `sr2vpe`. Generic, over the compatible-value sets `sr2lvkdpeCmp w r d` (the values
`< 2^w` with the low `r` bits fixed to `d`) of ModSr2LayVisKindDenseRamPeCm.

* `sr2vpe_split`: a cylinder of `a + b` bits is the product of a cylinder of the low `a` bits and
  one of the high `b` bits, `x = x₁ + 2^a x₂`.
* `sr2vpeWin o w x = x / 2^o % 2^w`, the window of width `w` at offset `o`.
* **`sr2vpe_fac`**: windows of widths `w 0, …, w (n−1)`, laid out contiguously (offsets
  `sr2vpeO w k = Σ_{i<k} w i`). A pair sum over two cylinders of a product of per-window
  functions of both words is the product over windows of the pair sums over the compatible
  window values.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Bits of `x₁ + 2^a x₂` -/

theorem sr2vpe_bit_lo {a q : ℕ} (x₁ x₂ : ℕ) (hq : q < a) :
    (x₁ + 2 ^ a * x₂) / 2 ^ q % 2 = x₁ / 2 ^ q % 2 := by
  have e : x₁ + 2 ^ a * x₂ = x₁ + 2 ^ q * (2 * (2 ^ (a - q - 1) * x₂)) := by
    rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add]
    congr 3; omega
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

theorem sr2vpe_bit_hi {a : ℕ} {x₁ : ℕ} (x₂ q : ℕ) (h₁ : x₁ < 2 ^ a) :
    (x₁ + 2 ^ a * x₂) / 2 ^ (a + q) % 2 = x₂ / 2 ^ q % 2 := by
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt h₁, zero_add]

theorem sr2vpe_lt_iff {a b x₁ x₂ : ℕ} (h₁ : x₁ < 2 ^ a) :
    x₁ + 2 ^ a * x₂ < 2 ^ (a + b) ↔ x₂ < 2 ^ b := by
  rw [pow_add]
  constructor
  · intro h
    by_contra hc
    have : 2 ^ a * 2 ^ b ≤ 2 ^ a * x₂ := Nat.mul_le_mul_left _ (by omega)
    omega
  · intro h
    have : 2 ^ a * (x₂ + 1) ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul_left _ h
    rw [mul_add, mul_one] at this
    omega

/-- The bit conditions split at `a`. -/
theorem sr2vpe_cond_iff {a r : ℕ} {x₁ : ℕ} (x₂ : ℕ) (d : ℕ → ℕ) (h₁ : x₁ < 2 ^ a) :
    (∀ q < r, (x₁ + 2 ^ a * x₂) / 2 ^ q % 2 = d q) ↔
      (∀ q < min r a, x₁ / 2 ^ q % 2 = d q) ∧ (∀ q < r - a, x₂ / 2 ^ q % 2 = d (a + q)) := by
  constructor
  · intro h
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · rw [← sr2vpe_bit_lo x₁ x₂ (lt_of_lt_of_le hq (min_le_right _ _))]
      exact h q (lt_of_lt_of_le hq (min_le_left _ _))
    · rw [← sr2vpe_bit_hi x₂ q h₁]; exact h (a + q) (by omega)
  · rintro ⟨hl, hh⟩ q hq
    by_cases hqa : q < a
    · rw [sr2vpe_bit_lo x₁ x₂ hqa]; exact hl q (lt_min hq hqa)
    · obtain ⟨q', rfl⟩ : ∃ q', q = a + q' := ⟨q - a, by omega⟩
      rw [sr2vpe_bit_hi x₂ q' h₁]; exact hh q' (by omega)

/-! ## 2. The split -/

/-- **Split** of a cylinder of `a + b` bits at `a`. -/
theorem sr2vpe_split {M : Type*} [AddCommMonoid M] (a b r : ℕ) (d : ℕ → ℕ) (g : ℕ → M) :
    ∑ x ∈ sr2lvkdpeCmp (a + b) r d, g x =
      ∑ x₁ ∈ sr2lvkdpeCmp a (min r a) d, ∑ x₂ ∈ sr2lvkdpeCmp b (r - a) (fun q => d (a + q)),
        g (x₁ + 2 ^ a * x₂) := by
  rw [← sum_product']
  symm
  refine sum_nbij' (fun p => p.1 + 2 ^ a * p.2) (fun x => (x % 2 ^ a, x / 2 ^ a)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x₁, x₂⟩ hp
    simp only [mem_product, sr2lvkdpeCmp, mem_filter, mem_range, coe_filter, Set.mem_setOf_eq,
      mem_coe] at hp ⊢
    obtain ⟨⟨h1, c1⟩, h2, c2⟩ := hp
    exact ⟨(sr2vpe_lt_iff h1).2 h2, (sr2vpe_cond_iff x₂ d h1).2 ⟨c1, c2⟩⟩
  · intro x hx
    simp only [mem_product, sr2lvkdpeCmp, mem_filter, mem_range, coe_filter, Set.mem_setOf_eq,
      mem_coe, coe_product, Set.mem_prod] at hx ⊢
    obtain ⟨h, c⟩ := hx
    have hm : x % 2 ^ a < 2 ^ a := Nat.mod_lt _ (by positivity)
    have e : x % 2 ^ a + 2 ^ a * (x / 2 ^ a) = x := Nat.mod_add_div x (2 ^ a)
    rw [← e] at h c
    obtain ⟨c1, c2⟩ := (sr2vpe_cond_iff _ d hm).1 c
    exact ⟨⟨hm, c1⟩, (sr2vpe_lt_iff hm).1 h, c2⟩
  · rintro ⟨x₁, x₂⟩ hp
    simp only [mem_coe, mem_product, sr2lvkdpeCmp, mem_filter, mem_range] at hp
    have h1 := hp.1.1
    simp only [Prod.mk.injEq]
    constructor
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h1, zero_add]
  · intro x _
    exact Nat.mod_add_div x (2 ^ a)
  · intro _ _; rfl

/-! ## 3. Windows -/

/-- The window of width `w` at offset `o`. -/
def sr2vpeWin (o w x : ℕ) : ℕ := x / 2 ^ o % 2 ^ w

/-- Contiguous offsets `Σ_{i<k} w i`. -/
def sr2vpeO (w : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ range k, w i

theorem sr2vpe_win_low {o w S : ℕ} (x₁ x₂ : ℕ) (h : o + w ≤ S) :
    sr2vpeWin o w (x₁ + 2 ^ S * x₂) = sr2vpeWin o w x₁ := by
  unfold sr2vpeWin
  have e : x₁ + 2 ^ S * x₂ = x₁ + 2 ^ o * (2 ^ w * (2 ^ (S - o - w) * x₂)) := by
    rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
    congr 3; omega
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

theorem sr2vpe_win_high {S w x₁ x₂ : ℕ} (h₁ : x₁ < 2 ^ S) (h₂ : x₂ < 2 ^ w) :
    sr2vpeWin S w (x₁ + 2 ^ S * x₂) = x₂ := by
  unfold sr2vpeWin
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h₁, zero_add,
    Nat.mod_eq_of_lt h₂]

theorem sr2vpe_O_succ (w : ℕ → ℕ) (k : ℕ) : sr2vpeO w (k + 1) = sr2vpeO w k + w k := by
  simp [sr2vpeO, sum_range_succ]

theorem sr2vpe_O_mono (w : ℕ → ℕ) {k n : ℕ} (h : k < n) : sr2vpeO w k + w k ≤ sr2vpeO w n := by
  rw [← sr2vpe_O_succ]
  unfold sr2vpeO
  exact sum_le_sum_of_subset (range_subset_range.2 h)

theorem sr2vpe_cmp_mem {w r : ℕ} {d : ℕ → ℕ} {x : ℕ} (h : x ∈ sr2lvkdpeCmp w r d) : x < 2 ^ w := by
  simp only [sr2lvkdpeCmp, mem_filter, mem_range] at h
  exact h.1

/-- **Pair sums over two cylinders factor over contiguous windows.** -/
theorem sr2vpe_fac {M : Type*} [CommSemiring M] (w : ℕ → ℕ) (f : ℕ → ℕ → ℕ → M) :
    ∀ (n r₁ r₂ : ℕ) (d₁ d₂ : ℕ → ℕ), r₁ ≤ sr2vpeO w n → r₂ ≤ sr2vpeO w n →
    ∑ x ∈ sr2lvkdpeCmp (sr2vpeO w n) r₁ d₁, ∑ y ∈ sr2lvkdpeCmp (sr2vpeO w n) r₂ d₂,
        ∏ k ∈ range n, f k (sr2vpeWin (sr2vpeO w k) (w k) x) (sr2vpeWin (sr2vpeO w k) (w k) y) =
      ∏ k ∈ range n,
        ∑ a ∈ sr2lvkdpeCmp (w k) (min (r₁ - sr2vpeO w k) (w k)) (fun q => d₁ (sr2vpeO w k + q)),
          ∑ b ∈ sr2lvkdpeCmp (w k) (min (r₂ - sr2vpeO w k) (w k)) (fun q => d₂ (sr2vpeO w k + q)),
            f k a b
  | 0, r₁, r₂, d₁, d₂, h₁, h₂ => by
    have e1 : r₁ = 0 := by simpa [sr2vpeO] using h₁
    have e2 : r₂ = 0 := by simpa [sr2vpeO] using h₂
    subst e1 e2
    simp [sr2vpeO, sr2lvkdpeCmp]
  | n + 1, r₁, r₂, d₁, d₂, h₁, h₂ => by
    set S := sr2vpeO w n with hS
    have ih := sr2vpe_fac w f n (min r₁ S) (min r₂ S) d₁ d₂ (min_le_right _ _) (min_le_right _ _)
    rw [sr2vpe_O_succ] at h₁ h₂ ⊢
    rw [sr2vpe_split S (w n) r₁ d₁]
    rw [sum_congr rfl fun x₁ _ => sum_congr rfl fun x₂ _ => sr2vpe_split S (w n) r₂ d₂ _]
    -- rewrite the windows
    have hw : ∀ x₁ ∈ sr2lvkdpeCmp S (min r₁ S) d₁, ∀ x₂ ∈ sr2lvkdpeCmp (w n) (r₁ - S)
        (fun q => d₁ (S + q)), ∀ y₁ ∈ sr2lvkdpeCmp S (min r₂ S) d₂,
        ∀ y₂ ∈ sr2lvkdpeCmp (w n) (r₂ - S) (fun q => d₂ (S + q)),
        ∏ k ∈ range (n + 1), f k (sr2vpeWin (sr2vpeO w k) (w k) (x₁ + 2 ^ S * x₂))
          (sr2vpeWin (sr2vpeO w k) (w k) (y₁ + 2 ^ S * y₂)) =
        (∏ k ∈ range n, f k (sr2vpeWin (sr2vpeO w k) (w k) x₁)
          (sr2vpeWin (sr2vpeO w k) (w k) y₁)) * f n x₂ y₂ := by
      intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂
      rw [prod_range_succ]
      congr 1
      · refine prod_congr rfl fun k hk => ?_
        have hk' := sr2vpe_O_mono w (mem_range.1 hk)
        rw [sr2vpe_win_low x₁ x₂ hk', sr2vpe_win_low y₁ y₂ hk']
      · rw [sr2vpe_win_high (sr2vpe_cmp_mem hx₁) (sr2vpe_cmp_mem hx₂),
          sr2vpe_win_high (sr2vpe_cmp_mem hy₁) (sr2vpe_cmp_mem hy₂)]
    rw [sum_congr rfl fun x₁ hx₁ => sum_congr rfl fun x₂ hx₂ => sum_congr rfl fun y₁ hy₁ =>
      sum_congr rfl fun y₂ hy₂ => hw x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂]
    have hmin : ∀ k ∈ range n, ∀ r, min (min r S - sr2vpeO w k) (w k) =
        min (r - sr2vpeO w k) (w k) := by
      intro k hk r
      have := sr2vpe_O_mono w (mem_range.1 hk)
      omega
    rw [prod_congr rfl fun k hk => by rw [hmin k hk r₁, hmin k hk r₂]] at ih
    rw [← hS] at ih
    rw [prod_range_succ, ← hS, ← ih, show min (r₁ - S) (w n) = r₁ - S by omega, show min (r₂ - S) (w n) = r₂ - S by omega,
      sum_mul_sum]
    refine sum_congr rfl fun x₁ _ => sum_congr rfl fun x₂ _ => ?_
    rw [sum_mul_sum]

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
# Projected visible kind RAM, pe: the per-cell constant tables (`ModSr2LayVisKindProjRamPeCt`)

Prefix `sr2vpe`. A projected cell of group `g` reads the chunk `ch < 2^yc` of its tag and the
string `a < 2^ac` of its word. Its dyadic factor `sr2lvkpCF u σ = 2^{−⌊u σ⌋₊}` is scaled to the
integer `sr2vpeV = 2^{E − ⌊u σ⌋₊}`, `E = sr2vpeE g α = ⌊u · slots⌋₊` (`σ ≤ slots`).

* `sr2vpeCS g α ch₁ r₁ v₁ ch₂ r₂ v₂`: the sum of `sr2vpeV` over the strings compatible with `r`
  fixed low bits `v` (`sr2lvkdpeCmp (ac g) r (sr2vpeBits v)`).
* Keys `sr2vpeKey g ch r v = ch · 2^{ac+1} + 2^r + v` (`< sr2vpeQ g = 2^yc · 2^{ac+1}`) and the
  table `sr2vpeCT g α idx` (decodes `idx = key₁ · Q + key₂`). **`sr2vpe_CT_key`**: at keys it is
  `sr2vpeCS`. These tables are program constants (functions of `L, W` only).
* `sr2vpe_V_cast`: `(V : ℚ) = sr2lvkpCF u σ · 2^E`.
* `sr2vpe_cmp_fp`: a cylinder depends on the digits only through `Fp`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Per-cell values -/

/-- Slots of a cell of group `g`. -/
noncomputable def sr2vpeSl (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (g : ℕ) : ℕ :=
  ((sr2lvkpLAB L W g).1 - sr2lvkpAc L W g) + sr2lvkpFc L W g

/-- The power of group `g` in alternative `α` (`0` outside `nb`). -/
noncomputable def sr2vpeU (L : Sr2LaySpec) (g α : ℕ) : ℚ :=
  if h : g < L.nb then (L.alt ⟨g, h⟩ 0 α).u else 0

/-- The scale exponent `⌊u · slots⌋₊`. -/
noncomputable def sr2vpeE (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (g α : ℕ) : ℕ :=
  ⌊sr2vpeU L g α * sr2vpeSl L W g⌋₊

/-- The crossing count of a cell between `(ch₁, a)` and `(ch₂, b)`. -/
noncomputable def sr2vpeSig (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (g ch₁ a ch₂ b : ℕ) :
    ℕ :=
  (sr2lvkpTab L W g ch₁ a \ sr2lvkpTab L W g ch₂ b).card

/-- The scaled cell factor `2^{E − ⌊u σ⌋₊}`. -/
noncomputable def sr2vpeV (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (g α ch₁ a ch₂ b : ℕ) :
    ℕ :=
  2 ^ (sr2vpeE L W g α - ⌊sr2vpeU L g α * sr2vpeSig L W g ch₁ a ch₂ b⌋₊)

theorem sr2vpe_sig_le (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (g ch₁ a ch₂ b : ℕ) :
    sr2vpeSig L W g ch₁ a ch₂ b ≤ sr2vpeSl L W g := by
  unfold sr2vpeSig sr2vpeSl
  refine (card_le_card sdiff_subset).trans ?_
  unfold sr2lvkpTab
  rw [card_map]
  exact (card_le_univ _).trans (by simp)

theorem sr2vpe_floor_le (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (g α ch₁ a ch₂ b : ℕ) :
    ⌊sr2vpeU L g α * sr2vpeSig L W g ch₁ a ch₂ b⌋₊ ≤ sr2vpeE L W g α := by
  unfold sr2vpeE
  rcases le_or_gt (sr2vpeU L g α) 0 with hu | hu
  · rw [Nat.floor_eq_zero.2 (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hu (Nat.cast_nonneg _))
      one_pos)]
    exact Nat.zero_le _
  · refine Nat.floor_mono (mul_le_mul_of_nonneg_left ?_ hu.le)
    exact_mod_cast sr2vpe_sig_le L W g ch₁ a ch₂ b

/-- **The scaled factor** is the dyadic cell factor times `2^E`. -/
theorem sr2vpe_V_cast (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (g α ch₁ a ch₂ b : ℕ) :
    (sr2vpeV L W g α ch₁ a ch₂ b : ℚ) =
      sr2lvkpCF (sr2vpeU L g α) (sr2vpeSig L W g ch₁ a ch₂ b) * 2 ^ sr2vpeE L W g α := by
  have h := sr2vpe_floor_le L W g α ch₁ a ch₂ b
  unfold sr2vpeV sr2lvkpCF
  generalize ⌊sr2vpeU L g α * (sr2vpeSig L W g ch₁ a ch₂ b : ℚ)⌋₊ = f at h ⊢
  generalize sr2vpeE L W g α = E at h ⊢
  obtain ⟨e, rfl⟩ : ∃ e, E = f + e := ⟨E - f, by omega⟩
  rw [Nat.add_sub_cancel_left, pow_add]
  push_cast
  rw [← mul_assoc, ← mul_pow, show (1 / 2 : ℚ) * 2 = 1 by norm_num, one_pow, one_mul]

/-! ## 2. Compatible sums and keys -/

/-- The bits of `v`. -/
def sr2vpeBits (v : ℕ) : ℕ → ℕ := fun q => v / 2 ^ q % 2

/-- The per-cell compatible sum. -/
noncomputable def sr2vpeCS (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (g α ch₁ r₁ v₁ ch₂ r₂ v₂ : ℕ) :
    ℕ :=
  ∑ a ∈ sr2lvkdpeCmp (sr2lvkpAc L W g) r₁ (sr2vpeBits v₁),
    ∑ b ∈ sr2lvkdpeCmp (sr2lvkpAc L W g) r₂ (sr2vpeBits v₂), sr2vpeV L W g α ch₁ a ch₂ b

/-- Code range `2^{ac+1}`. -/
noncomputable def sr2vpeC (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (g : ℕ) : ℕ :=
  2 ^ (sr2lvkpAc L W g + 1)

/-- Key range `2^yc · 2^{ac+1}`. -/
noncomputable def sr2vpeQ (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (g : ℕ) : ℕ :=
  2 ^ sr2lvkpYc L W g * sr2vpeC L W g

/-- The key of (chunk, fixed bits, fixed value). -/
noncomputable def sr2vpeKey (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (g ch r v : ℕ) : ℕ :=
  ch * sr2vpeC L W g + (2 ^ r + v)

/-- **The constant table** of group `g` and alternative `α` at index `idx = key₁ Q + key₂`. -/
noncomputable def sr2vpeCT (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (g α idx : ℕ) : ℕ :=
  let k₁ := idx / sr2vpeQ L W g
  let k₂ := idx % sr2vpeQ L W g
  let c₁ := k₁ % sr2vpeC L W g
  let c₂ := k₂ % sr2vpeC L W g
  sr2vpeCS L W g α (k₁ / sr2vpeC L W g) (Nat.log2 c₁) (c₁ - 2 ^ Nat.log2 c₁)
    (k₂ / sr2vpeC L W g) (Nat.log2 c₂) (c₂ - 2 ^ Nat.log2 c₂)

theorem sr2vpe_C_pos (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (g : ℕ) : 0 < sr2vpeC L W g := by
  unfold sr2vpeC; positivity

theorem sr2vpe_code_lt {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {g r v : ℕ}
    (hr : r ≤ sr2lvkpAc L W g) (hv : v < 2 ^ r) : 2 ^ r + v < sr2vpeC L W g := by
  unfold sr2vpeC
  have : 2 ^ r ≤ 2 ^ sr2lvkpAc L W g := Nat.pow_le_pow_right (by norm_num) hr
  rw [pow_succ]; omega

theorem sr2vpe_key_lt {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {g ch r v : ℕ}
    (hch : ch < 2 ^ sr2lvkpYc L W g) (hr : r ≤ sr2lvkpAc L W g) (hv : v < 2 ^ r) :
    sr2vpeKey L W g ch r v < sr2vpeQ L W g := by
  unfold sr2vpeKey sr2vpeQ
  have h := sr2vpe_code_lt hr hv
  have : (ch + 1) * sr2vpeC L W g ≤ 2 ^ sr2lvkpYc L W g * sr2vpeC L W g :=
    Nat.mul_le_mul_right _ hch
  rw [add_mul, one_mul] at this
  omega

theorem sr2vpe_log2_code {r v : ℕ} (hv : v < 2 ^ r) : Nat.log2 (2 ^ r + v) = r := by
  rw [Nat.log2_eq_log_two]
  refine Nat.log_eq_of_pow_le_of_lt_pow (by omega) ?_
  rw [pow_succ]; omega

theorem sr2vpe_key_dec {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {g ch r v : ℕ}
    (hr : r ≤ sr2lvkpAc L W g) (hv : v < 2 ^ r) :
    sr2vpeKey L W g ch r v / sr2vpeC L W g = ch ∧
      sr2vpeKey L W g ch r v % sr2vpeC L W g = 2 ^ r + v := by
  have hc := sr2vpe_code_lt hr hv
  have hC := sr2vpe_C_pos L W g
  unfold sr2vpeKey
  refine ⟨?_, ?_⟩
  · rw [mul_comm, Nat.mul_add_div hC, Nat.div_eq_of_lt hc, add_zero]
  · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

/-- **The table at a key pair** is the compatible sum. -/
theorem sr2vpe_CT_key {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {g α ch₁ r₁ v₁ ch₂ r₂ v₂ : ℕ}
    (_hch₁ : ch₁ < 2 ^ sr2lvkpYc L W g) (hr₁ : r₁ ≤ sr2lvkpAc L W g) (hv₁ : v₁ < 2 ^ r₁)
    (hch₂ : ch₂ < 2 ^ sr2lvkpYc L W g) (hr₂ : r₂ ≤ sr2lvkpAc L W g) (hv₂ : v₂ < 2 ^ r₂) :
    sr2vpeCT L W g α (sr2vpeKey L W g ch₁ r₁ v₁ * sr2vpeQ L W g + sr2vpeKey L W g ch₂ r₂ v₂) =
      sr2vpeCS L W g α ch₁ r₁ v₁ ch₂ r₂ v₂ := by
  have hk₂ := sr2vpe_key_lt hch₂ hr₂ hv₂
  have hQ : 0 < sr2vpeQ L W g := lt_of_le_of_lt (Nat.zero_le _) hk₂
  obtain ⟨d₁, m₁⟩ := sr2vpe_key_dec (ch := ch₁) hr₁ hv₁
  obtain ⟨d₂, m₂⟩ := sr2vpe_key_dec (ch := ch₂) hr₂ hv₂
  have e1 : (sr2vpeKey L W g ch₁ r₁ v₁ * sr2vpeQ L W g + sr2vpeKey L W g ch₂ r₂ v₂) /
      sr2vpeQ L W g = sr2vpeKey L W g ch₁ r₁ v₁ := by
    rw [mul_comm, Nat.mul_add_div hQ, Nat.div_eq_of_lt hk₂, add_zero]
  have e2 : (sr2vpeKey L W g ch₁ r₁ v₁ * sr2vpeQ L W g + sr2vpeKey L W g ch₂ r₂ v₂) %
      sr2vpeQ L W g = sr2vpeKey L W g ch₂ r₂ v₂ := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk₂]
  simp only [sr2vpeCT, e1, e2, d₁, m₁, d₂, m₂, sr2vpe_log2_code hv₁, sr2vpe_log2_code hv₂,
    Nat.add_sub_cancel_left]

/-! ## 3. Cylinders through `Fp` -/

theorem sr2vpe_bits_fp {d : ℕ → ℕ} {r : ℕ} (hd : ∀ q < r, d q < 2) :
    ∀ q < r, sr2vpeBits (sr2lvkdpeFp d r) q = d q := by
  induction r generalizing d with
  | zero => intro q hq; omega
  | succ r ih =>
    intro q hq
    rw [sr2lvkdpe_fp_succ]
    have hd0 := hd 0 (by omega)
    rcases q with _ | q
    · simp only [sr2vpeBits, pow_zero, Nat.div_one]; omega
    · have := ih (d := fun q => d (q + 1)) (fun q hq => hd (q + 1) (by omega)) q (by omega)
      simp only [sr2vpeBits] at this ⊢
      rw [pow_succ', ← Nat.div_div_eq_div_mul,
        show (d 0 + 2 * sr2lvkdpeFp (fun q => d (q + 1)) r) / 2 =
          sr2lvkdpeFp (fun q => d (q + 1)) r by omega]
      exact this

theorem sr2vpe_fp_lt {d : ℕ → ℕ} {r : ℕ} (hd : ∀ q < r, d q < 2) : sr2lvkdpeFp d r < 2 ^ r := by
  induction r generalizing d with
  | zero => simp [sr2lvkdpeFp]
  | succ r ih =>
    rw [sr2lvkdpe_fp_succ, pow_succ]
    have := ih (d := fun q => d (q + 1)) (fun q hq => hd (q + 1) (by omega))
    have := hd 0 (by omega)
    omega

/-- A cylinder depends on its digits only through `Fp`. -/
theorem sr2vpe_cmp_fp {w r : ℕ} {d : ℕ → ℕ} (hd : ∀ q < r, d q < 2) :
    sr2lvkdpeCmp w r d = sr2lvkdpeCmp w r (sr2vpeBits (sr2lvkdpeFp d r)) := by
  unfold sr2lvkdpeCmp
  refine filter_congr fun x _ => ?_
  exact forall_congr' fun q => imp_congr_right fun hq => by rw [sr2vpe_bits_fp hd q hq]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Projected visible kind RAM, pe: the expression's tables are the compatible sums
(`ModSr2LayVisKindProjRamPeBr`)

Prefix `sr2vpe`. The instance of `sr2vpeXProj` (ModSr2LayVisKindProjRamPeX): constants
`yc = sr2lvkpYc`, `ac = sr2lvkpAc`, `C = sr2vpeC`, `Q = sr2vpeQ` and the tables
`sr2vpeTabs L W α g = [sr2vpeCT g α i | i < Q²]` (ModSr2LayVisKindProjRamPeCt).
**`sr2vpe_tab_KV`**: the table entry at the two key values is the per-cell compatible sum
`sr2vpeCS` of the chunks and fixed string bits.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The lookup table of group `g` at alternative `α` (a program constant). -/
noncomputable def sr2vpeTabs (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (α g : ℕ) : List ℕ :=
  (List.range (sr2vpeQ L W g * sr2vpeQ L W g)).map (sr2vpeCT L W g α)

theorem sr2vpe_KV_eq (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (pv dg : ℕ → ℕ)
    (Lt R s g c : ℕ) :
    sr2vpeKV (sr2lvkpYc L W) (sr2lvkpAc L W) (sr2vpeC L W) pv dg Lt R s g c =
      sr2vpeKey L W g (Lt / 2 ^ sr2vpeOY (sr2lvkpYc L W) pv s g c % 2 ^ sr2lvkpYc L W g)
        (min (R - sr2vpeOA (sr2lvkpAc L W) pv s g c) (sr2lvkpAc L W g))
        (sr2lvkdpeFp (fun q => dg (Lt * pv 4 + sr2vpeOA (sr2lvkpAc L W) pv s g c + q))
          (min (R - sr2vpeOA (sr2lvkpAc L W) pv s g c) (sr2lvkpAc L W g))) := rfl

theorem sr2vpe_idx_lt {k₁ k₂ Q : ℕ} (h₁ : k₁ < Q) (h₂ : k₂ < Q) : k₁ * Q + k₂ < Q * Q := by
  have := Nat.mul_le_mul_right Q (Nat.succ_le_of_lt h₁)
  rw [Nat.succ_mul] at this; omega

/-- **Table entries at key values.** Digits must be bits. -/
theorem sr2vpe_tab_KV (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (α : ℕ) (pv dg : ℕ → ℕ)
    (hdg : ∀ i, dg i < 2) (L₁ R₁ L₂ R₂ s g c : ℕ) :
    (sr2vpeTabs L W α g).getD
        (sr2vpeKV (sr2lvkpYc L W) (sr2lvkpAc L W) (sr2vpeC L W) pv dg L₁ R₁ s g c *
            sr2vpeQ L W g +
          sr2vpeKV (sr2lvkpYc L W) (sr2lvkpAc L W) (sr2vpeC L W) pv dg L₂ R₂ s g c) 0 =
      sr2vpeCS L W g α
        (L₁ / 2 ^ sr2vpeOY (sr2lvkpYc L W) pv s g c % 2 ^ sr2lvkpYc L W g)
        (min (R₁ - sr2vpeOA (sr2lvkpAc L W) pv s g c) (sr2lvkpAc L W g))
        (sr2lvkdpeFp (fun q => dg (L₁ * pv 4 + sr2vpeOA (sr2lvkpAc L W) pv s g c + q))
          (min (R₁ - sr2vpeOA (sr2lvkpAc L W) pv s g c) (sr2lvkpAc L W g)))
        (L₂ / 2 ^ sr2vpeOY (sr2lvkpYc L W) pv s g c % 2 ^ sr2lvkpYc L W g)
        (min (R₂ - sr2vpeOA (sr2lvkpAc L W) pv s g c) (sr2lvkpAc L W g))
        (sr2lvkdpeFp (fun q => dg (L₂ * pv 4 + sr2vpeOA (sr2lvkpAc L W) pv s g c + q))
          (min (R₂ - sr2vpeOA (sr2lvkpAc L W) pv s g c) (sr2lvkpAc L W g))) := by
  rw [sr2vpe_KV_eq, sr2vpe_KV_eq]
  have hch : ∀ Lt, Lt / 2 ^ sr2vpeOY (sr2lvkpYc L W) pv s g c % 2 ^ sr2lvkpYc L W g <
      2 ^ sr2lvkpYc L W g := fun _ => Nat.mod_lt _ (by positivity)
  have hr : ∀ R, min (R - sr2vpeOA (sr2lvkpAc L W) pv s g c) (sr2lvkpAc L W g) ≤
      sr2lvkpAc L W g := fun _ => min_le_right _ _
  have hv : ∀ (Lt R : ℕ), sr2lvkdpeFp (fun q => dg (Lt * pv 4 + sr2vpeOA (sr2lvkpAc L W) pv s g c + q))
      (min (R - sr2vpeOA (sr2lvkpAc L W) pv s g c) (sr2lvkpAc L W g)) <
      2 ^ min (R - sr2vpeOA (sr2lvkpAc L W) pv s g c) (sr2lvkpAc L W g) :=
    fun _ _ => sr2vpe_fp_lt fun q _ => hdg _
  have hk₁ := sr2vpe_key_lt (hch L₁) (hr R₁) (hv L₁ R₁)
  have hk₂ := sr2vpe_key_lt (hch L₂) (hr R₂) (hv L₂ R₂)
  have hidx := sr2vpe_idx_lt hk₁ hk₂
  unfold sr2vpeTabs
  rw [List.getD_eq_getElem _ _ (by simpa using hidx), List.getElem_map, List.getElem_range]
  exact sr2vpe_CT_key (hch L₁) (hr R₁) (hv L₁ R₁) (hch L₂) (hr R₂) (hv L₂ R₂)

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
# Projected visible kind RAM, pe: the string part of a pair sum (`ModSr2LayVisKindProjRamPeHi`)

Prefix `sr2vpe`. Generic (abstract `t, nb, isP, kk, ac`). The string bits of a projected tag word
are cut into cells `(s, g, c)` (`s < t`, `g < nb` projected, `c < kk g`) of `ac g` bits at offset
`sr2vpeOff = s · RW + og g + c · ac g`, with `og = sr2vpeO wg` and `RW = og nb`, as in
`sr2lvkpOff`. **`sr2vpe_hi`**: a pair sum over two cylinders of a product of per-cell functions
of the two strings is the product over cells of the per-cell pair sums over the compatible
strings.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2vpe_win_win (x o o' w w' : ℕ) (h : o' + w' ≤ w) :
    sr2vpeWin o' w' (sr2vpeWin o w x) = sr2vpeWin (o + o') w' x := by
  have e := sr2vpe_win_low (x / 2 ^ o % 2 ^ w) (x / 2 ^ o / 2 ^ w) h
  rw [Nat.mod_add_div] at e
  unfold sr2vpeWin at e ⊢
  rw [← e, Nat.div_div_eq_div_mul, ← pow_add]

section Hi

variable (nb : ℕ) (isP : ℕ → Bool) (kk ac : ℕ → ℕ)

/-- Width of group `g` in one repetition. -/
def sr2vpeWg (g : ℕ) : ℕ := if isP g then kk g * ac g else 0

/-- One repetition. -/
def sr2vpeRW : ℕ := sr2vpeO (sr2vpeWg isP kk ac) nb

/-- Offset of cell `(s, g, c)`. -/
def sr2vpeOff (s g c : ℕ) : ℕ :=
  s * sr2vpeRW nb isP kk ac + sr2vpeO (sr2vpeWg isP kk ac) g + c * ac g

theorem sr2vpe_O_const (w s : ℕ) : sr2vpeO (fun _ => w) s = s * w := by
  simp [sr2vpeO]

theorem sr2vpe_cmp_zero (r : ℕ) (d : ℕ → ℕ) (hr : r = 0) : sr2lvkdpeCmp 0 r d = {0} := by
  subst hr; ext x; simp [sr2lvkdpeCmp]

/-- **Pair sums over the string cells factor.** -/
theorem sr2vpe_hi (t : ℕ) (V : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) {r₁ r₂ : ℕ} (d₁ d₂ : ℕ → ℕ)
    (h₁ : r₁ ≤ t * sr2vpeRW nb isP kk ac) (h₂ : r₂ ≤ t * sr2vpeRW nb isP kk ac) :
    ∑ x ∈ sr2lvkdpeCmp (t * sr2vpeRW nb isP kk ac) r₁ d₁,
      ∑ y ∈ sr2lvkdpeCmp (t * sr2vpeRW nb isP kk ac) r₂ d₂,
        ∏ s ∈ range t, ∏ g ∈ range nb, (if isP g then ∏ c ∈ range (kk g),
          V s g c (sr2vpeWin (sr2vpeOff nb isP kk ac s g c) (ac g) x)
            (sr2vpeWin (sr2vpeOff nb isP kk ac s g c) (ac g) y) else 1) =
      ∏ s ∈ range t, ∏ g ∈ range nb, (if isP g then ∏ c ∈ range (kk g),
        ∑ a ∈ sr2lvkdpeCmp (ac g) (min (r₁ - sr2vpeOff nb isP kk ac s g c) (ac g))
            (fun q => d₁ (sr2vpeOff nb isP kk ac s g c + q)),
          ∑ b ∈ sr2lvkdpeCmp (ac g) (min (r₂ - sr2vpeOff nb isP kk ac s g c) (ac g))
            (fun q => d₂ (sr2vpeOff nb isP kk ac s g c + q)), V s g c a b else 1) := by
  set RW := sr2vpeRW nb isP kk ac with hRW
  set wg := sr2vpeWg isP kk ac with hwg
  -- facts about the layout
  have hgw : ∀ g < nb, sr2vpeO wg g + wg g ≤ RW := fun g hg => sr2vpe_O_mono wg hg
  have hcw : ∀ g, isP g = true → ∀ c < kk g, c * ac g + ac g ≤ wg g := by
    intro g hg c hc
    simp only [hwg, sr2vpeWg, hg, if_true]
    have : (c + 1) * ac g ≤ kk g * ac g := Nat.mul_le_mul_right _ hc
    rw [add_mul, one_mul] at this; exact this
  -- level 1: repetitions
  have L1 := sr2vpe_fac (fun _ => RW) (fun s a b => ∏ g ∈ range nb, (if isP g then
      ∏ c ∈ range (kk g), V s g c (sr2vpeWin (sr2vpeO wg g + c * ac g) (ac g) a)
        (sr2vpeWin (sr2vpeO wg g + c * ac g) (ac g) b) else 1)) t r₁ r₂ d₁ d₂
      (by rw [sr2vpe_O_const]; exact h₁) (by rw [sr2vpe_O_const]; exact h₂)
  simp only [sr2vpe_O_const] at L1
  have hlhs : ∀ x y, ∏ s ∈ range t, ∏ g ∈ range nb, (if isP g then ∏ c ∈ range (kk g),
      V s g c (sr2vpeWin (sr2vpeOff nb isP kk ac s g c) (ac g) x)
        (sr2vpeWin (sr2vpeOff nb isP kk ac s g c) (ac g) y) else 1) =
      ∏ s ∈ range t, ∏ g ∈ range nb, (if isP g then ∏ c ∈ range (kk g),
        V s g c (sr2vpeWin (sr2vpeO wg g + c * ac g) (ac g) (sr2vpeWin (s * RW) RW x))
          (sr2vpeWin (sr2vpeO wg g + c * ac g) (ac g) (sr2vpeWin (s * RW) RW y)) else 1) := by
    intro x y
    refine prod_congr rfl fun s _ => prod_congr rfl fun g hg => ?_
    by_cases hP : isP g = true
    · simp only [hP, if_true]
      refine prod_congr rfl fun c hc => ?_
      have hle : sr2vpeO wg g + c * ac g + ac g ≤ RW := by
        have := hgw g (mem_range.1 hg); have := hcw g hP c (mem_range.1 hc); omega
      rw [sr2vpe_win_win x _ _ _ _ hle, sr2vpe_win_win y _ _ _ _ hle]
      unfold sr2vpeOff; rw [add_assoc]
    · simp [hP]
  simp_rw [hlhs]
  rw [L1]
  refine prod_congr rfl fun s _ => ?_
  -- level 2: groups
  have L2 := sr2vpe_fac wg (fun g a b => if isP g then ∏ c ∈ range (kk g),
      V s g c (sr2vpeWin (c * ac g) (ac g) a) (sr2vpeWin (c * ac g) (ac g) b) else 1) nb
      (min (r₁ - s * RW) RW) (min (r₂ - s * RW) RW) (fun q => d₁ (s * RW + q))
      (fun q => d₂ (s * RW + q)) (min_le_right _ _) (min_le_right _ _)
  have hl2 : ∀ a b, ∏ g ∈ range nb, (if isP g then ∏ c ∈ range (kk g),
      V s g c (sr2vpeWin (sr2vpeO wg g + c * ac g) (ac g) a)
        (sr2vpeWin (sr2vpeO wg g + c * ac g) (ac g) b) else 1) =
      ∏ g ∈ range nb, (if isP g then ∏ c ∈ range (kk g),
        V s g c (sr2vpeWin (c * ac g) (ac g) (sr2vpeWin (sr2vpeO wg g) (wg g) a))
          (sr2vpeWin (c * ac g) (ac g) (sr2vpeWin (sr2vpeO wg g) (wg g) b)) else 1) := by
    intro a b
    refine prod_congr rfl fun g _ => ?_
    by_cases hP : isP g = true
    · simp only [hP, if_true]
      refine prod_congr rfl fun c hc => ?_
      have hle := hcw g hP c (mem_range.1 hc)
      rw [sr2vpe_win_win a _ _ _ _ hle, sr2vpe_win_win b _ _ _ _ hle]
    · simp [hP]
  simp_rw [hl2]
  rw [show sr2vpeO wg nb = RW from rfl] at L2
  rw [L2]
  refine prod_congr rfl fun g hg => ?_
  by_cases hP : isP g = true
  · simp only [hP, if_true]
    -- level 3: cells
    have hwgP : wg g = kk g * ac g := by simp [hwg, sr2vpeWg, hP]
    have L3 := sr2vpe_fac (fun _ => ac g) (fun c a b => V s g c a b) (kk g)
      (min (min (r₁ - s * RW) RW - sr2vpeO wg g) (wg g))
      (min (min (r₂ - s * RW) RW - sr2vpeO wg g) (wg g))
      (fun q => d₁ (s * RW + (sr2vpeO wg g + q))) (fun q => d₂ (s * RW + (sr2vpeO wg g + q)))
      (by rw [sr2vpe_O_const, ← hwgP]; exact min_le_right _ _)
      (by rw [sr2vpe_O_const, ← hwgP]; exact min_le_right _ _)
    simp only [sr2vpe_O_const] at L3
    rw [hwgP] at L3 ⊢
    rw [L3]
    refine prod_congr rfl fun c hc => ?_
    have h1 := hgw g (mem_range.1 hg)
    have h2 := hcw g hP c (mem_range.1 hc)
    rw [hwgP] at h1 h2
    have eo : sr2vpeOff nb isP kk ac s g c = s * RW + (sr2vpeO wg g + c * ac g) := by
      unfold sr2vpeOff; rw [add_assoc]
    have em : ∀ r, min (min (min (r - s * RW) RW - sr2vpeO wg g) (kk g * ac g) - c * ac g) (ac g) =
        min (r - sr2vpeOff nb isP kk ac s g c) (ac g) := by
      intro r; rw [eo]; omega
    rw [em r₁, em r₂, eo]
    simp only [add_assoc]
  · simp only [hP, Bool.false_eq_true, if_false]
    have hw0 : wg g = 0 := by simp [hwg, sr2vpeWg, hP]
    rw [hw0, sr2vpe_cmp_zero _ _ (by omega), sr2vpe_cmp_zero _ _ (by omega)]
    simp

end Hi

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
# Projected visible kind RAM, pe: the instance bridge of the string-cell product
(`ModSr2LayVisKindProjRamPeIb`)

Prefix `sr2vpe`. The instance of `sr2vpeXProj` (ModSr2LayVisKindProjRamPeX) at the stored
param block `sr2lvkpRamPar` (ModSr2LayVisKindProjRamPar) has the value
`Σ_{x ∈ Cmp(H, R₁ − Bd, d₁)} Σ_{y ∈ Cmp(H, R₂ − Bd, d₂)} Π_{s<t} Π_{g<nb} [isP g] Π_{c<kk g}
  sr2vpeV (chunk₁) (str x) (chunk₂) (str y)` (**`sr2vpe_proj_val`**), with `Bd = Gd.Bt`,
`H = t · RepW ac`, `d_i q = dg (l_i Bt + Bd + q)` and the cells of `sr2lvkpCellsOf`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-! ## 1. Param block reads -/

section Pv

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ} {N : ℕ}
  {es : List ℕ} {ν : ℕ → ℤ} {PB : ℕ}

theorem sr2vpe_pv_hdr (hS : Seg ν PB (sr2lvkpRamPar S L W η N es)) :
    (ν (PB + 4)).toNat = sr2lvkpBt L W η N es ∧
    (ν (PB + 5)).toNat = (sr2lvkpGd L W N es).NF ∧
    (ν (PB + 7)).toNat = (sr2lvkpGd L W N es).NO ∧
    (ν (PB + 11)).toNat = sr2lvkpNKr L W η N es ∧
    (ν (PB + 12)).toNat = sr2lvkpT L W η N es ∧
    (ν (PB + 20)).toNat = sr2lvkpRepW L W η N es (sr2lvkpYc L W) ∧
    (ν (PB + 21)).toNat = sr2lvkpRepW L W η N es (sr2lvkpAc L W) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [sr2lvkpRamPar_get hS (by unfold sr2lvkprpNp; omega), sr2lvkprpF_hdr _ _ _ _ _ _ (by norm_num)]
    rfl

theorem sr2vpe_pv_grp (hS : Seg ν PB (sr2lvkpRamPar S L W η N es)) {g : ℕ} (hg : g < L.nb) :
    (ν (PB + (32 + 16 * g + 7))).toNat = sr2lvkpKk L W η N es g ∧
    (ν (PB + (32 + 16 * g + 10))).toNat = sr2lvkprpPre L W η N es (sr2lvkpYc L W) g ∧
    (ν (PB + (32 + 16 * g + 11))).toNat = sr2lvkprpPre L W η N es (sr2lvkpAc L W) g := by
  have e : ∀ r, 32 + 16 * g + r = sr2lvkprpOffG g r := fun r => rfl
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [e, sr2lvkpRamPar_get hS (by unfold sr2lvkprpOffG sr2lvkprpNp; omega),
      sr2lvkprpF_grp _ _ _ _ _ _ g _ (by norm_num)]
    simp [sr2lvkprpGrp, hg, sr2lvkprpX]

end Pv

/-! ## 2. Lists over the projected groups -/

theorem sr2vpe_prod_filter (p : ℕ → Bool) (f : ℕ → ℕ) :
    ∀ n, (((List.range n).filter p).map f).prod = ∏ g ∈ range n, if p g then f g else 1
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.map_append, List.prod_append,
      sr2vpe_prod_filter p f n, prod_range_succ]
    by_cases h : p n <;> simp [h]

/-- The projected groups. -/
noncomputable def sr2vpeGs (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : List ℕ :=
  (List.range L.nb).filter (sr2lvkpIsP L W)

theorem sr2vpe_gs_lt {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {g : ℕ}
    (h : g ∈ sr2vpeGs L W) : g < L.nb := by
  unfold sr2vpeGs at h
  exact List.mem_range.1 (List.mem_filter.1 h).1

/-! ## 3. The bridge -/

theorem sr2vpe_RW_eq (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ) :
    sr2vpeRW L.nb (sr2lvkpIsP L W) (sr2lvkpKk L W η N es) (sr2lvkpAc L W) =
      sr2lvkpRepW L W η N es (sr2lvkpAc L W) := rfl

theorem sr2vpe_Off_eq (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)
    (s g c : ℕ) :
    sr2vpeOff L.nb (sr2lvkpIsP L W) (sr2lvkpKk L W η N es) (sr2lvkpAc L W) s g c =
      sr2lvkpOff L W η N es (sr2lvkpAc L W) s g c := rfl

/-- The chunk of tag `l` at cell `(s, g, c)` (as `Sr2lvkpfCells.chunk` of `sr2lvkpCellsOf`). -/
noncomputable def sr2vpeCh (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (l s g c : ℕ) : ℕ :=
  l / 2 ^ (sr2lvkpNKr L W η N es + sr2lvkpOff L W η N es (sr2lvkpYc L W) s g c) %
    2 ^ sr2lvkpYc L W g


/-- The scaled projected factor of a pair of strings `x, y` (the string bits above `Gd.Bt`). -/
noncomputable def sr2vpePP (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (α l₁ l₂ x y : ℕ) : ℕ :=
  ∏ s ∈ range (sr2lvkpT L W η N es), ∏ g ∈ range L.nb, (if sr2lvkpIsP L W g then
    ∏ c ∈ range (sr2lvkpKk L W η N es g),
      sr2vpeV L W g α (sr2vpeCh L W η N es l₁ s g c)
        (sr2vpeWin (sr2lvkpOff L W η N es (sr2lvkpAc L W) s g c) (sr2lvkpAc L W g) x)
        (sr2vpeCh L W η N es l₂ s g c)
        (sr2vpeWin (sr2lvkpOff L W η N es (sr2lvkpAc L W) s g c) (sr2lvkpAc L W g) y)
    else 1)

/-- The projected pair sum of an instance over the string parts. -/
noncomputable def sr2vpePS (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (α l₁ l₂ r₁ r₂ : ℕ) (d₁ d₂ : ℕ → ℕ) : ℕ :=
  ∑ x ∈ sr2lvkdpeCmp (sr2lvkpT L W η N es * sr2lvkpRepW L W η N es (sr2lvkpAc L W)) r₁ d₁,
    ∑ y ∈ sr2lvkdpeCmp (sr2lvkpT L W η N es * sr2lvkpRepW L W η N es (sr2lvkpAc L W)) r₂ d₂,
      sr2vpePP L W η N es α l₁ l₂ x y

set_option maxHeartbeats 4000000 in
/-- **The value of the instance's string-cell product.** -/
theorem sr2vpe_proj_val {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ}
    {N : ℕ} {es : List ℕ} (α : ℕ) {kPB kFR n kL₁ kR₁ kL₂ kR₂ : ℕ} (ν : ℕ → ℤ) (E : List ℕ)
    (hn : E.length = n) {PB FR l₁ R₁ l₂ R₂ : ℕ} (dg : ℕ → ℕ) (hdg2 : ∀ i, dg i < 2)
    (hkPB : kPB < n) (hkFR : kFR < n) (hkL₁ : kL₁ < n) (hkR₁ : kR₁ < n) (hkL₂ : kL₂ < n)
    (hkR₂ : kR₂ < n) (hPB : E.getD kPB 0 = PB) (hFR : E.getD kFR 0 = FR)
    (hL₁ : E.getD kL₁ 0 = l₁) (hR₁ : E.getD kR₁ 0 = R₁) (hL₂ : E.getD kL₂ 0 = l₂)
    (hR₂ : E.getD kR₂ 0 = R₂) (hS : Seg ν PB (sr2lvkpRamPar S L W η N es))
    (hR₁t : R₁ ≤ sr2lvkpBt L W η N es) (hR₂t : R₂ ≤ sr2lvkpBt L W η N es)
    (hdg₁ : ∀ i < l₁ * sr2lvkpBt L W η N es + R₁, l₁ * sr2lvkpBt L W η N es ≤ i →
      ν (FR + i) = (dg i : ℤ))
    (hdg₂ : ∀ i < l₂ * sr2lvkpBt L W η N es + R₂, l₂ * sr2lvkpBt L W η N es ≤ i →
      ν (FR + i) = (dg i : ℤ)) :
    sr2lnkrexEv ν (sr2vpeXProj kPB kFR (sr2lvkpYc L W) (sr2lvkpAc L W) (sr2vpeC L W)
        (sr2vpeQ L W) (sr2vpeTabs L W α) (sr2vpeGs L W) n kL₁ kR₁ kL₂ kR₂) E =
      sr2vpePS L W η N es α l₁ l₂ (R₁ - (sr2lvkpGd L W N es).Bt) (R₂ - (sr2lvkpGd L W N es).Bt)
        (fun q => dg (l₁ * sr2lvkpBt L W η N es + (sr2lvkpGd L W N es).Bt + q))
        (fun q => dg (l₂ * sr2lvkpBt L W η N es + (sr2lvkpGd L W N es).Bt + q)) := by
  obtain ⟨h4, h5, h7, h11, h12, h20, h21⟩ := sr2vpe_pv_hdr hS
  set pv : ℕ → ℕ := fun o => (ν (PB + o)).toNat with hpvd
  have hpv : ∀ o, (ν (PB + o)).toNat = pv o := fun o => rfl
  have h4' : pv 4 = sr2lvkpBt L W η N es := h4
  rw [← h4'] at hdg₁ hdg₂
  rw [sr2vpe_X_ev ν E hn pv dg hkPB hkFR hkL₁ hkR₁ hkL₂ hkR₂ hPB hFR hL₁ hR₁ hL₂ hR₂ hpv hdg₁ hdg₂]
  rw [h4'] at hdg₁ hdg₂
  set Bd := (sr2lvkpGd L W N es).Bt with hBd
  have hBd' : pv 5 + pv 7 = Bd := by
    show (ν (PB + 5)).toNat + (ν (PB + 7)).toNat = Bd
    rw [h5, h7]; rfl
  have hBt : sr2lvkpBt L W η N es = Bd + sr2lvkpT L W η N es *
      sr2lvkpRepW L W η N es (sr2lvkpAc L W) := rfl
  unfold sr2vpePS sr2vpePP
  rw [← sr2vpe_RW_eq]
  simp_rw [← sr2vpe_Off_eq]
  have hh := sr2vpe_hi L.nb (sr2lvkpIsP L W) (sr2lvkpKk L W η N es) (sr2lvkpAc L W)
    (sr2lvkpT L W η N es) (fun s g c a b => sr2vpeV L W g α (sr2vpeCh L W η N es l₁ s g c) a
      (sr2vpeCh L W η N es l₂ s g c) b)
    (fun q => dg (l₁ * sr2lvkpBt L W η N es + Bd + q))
    (fun q => dg (l₂ * sr2lvkpBt L W η N es + Bd + q))
    (r₁ := R₁ - Bd) (r₂ := R₂ - Bd)
    (by rw [sr2vpe_RW_eq]; omega) (by rw [sr2vpe_RW_eq]; omega)
  rw [hh]
  have h12' : pv 12 = sr2lvkpT L W η N es := h12
  rw [h12']
  refine prod_congr rfl fun s _ => ?_
  rw [sr2vpeGs, sr2vpe_prod_filter]
  refine prod_congr rfl fun g hg => ?_
  have hg' := mem_range.1 hg
  by_cases hP : sr2lvkpIsP L W g = true
  · simp only [hP, if_true]
    obtain ⟨g7, g10, g11⟩ := sr2vpe_pv_grp hS hg'
    have g7' : pv (32 + 16 * g + 7) = sr2lvkpKk L W η N es g := g7
    rw [g7']
    refine prod_congr rfl fun c _ => ?_
    rw [sr2vpe_tab_KV L W α pv dg hdg2]
    have hOA : sr2vpeOA (sr2lvkpAc L W) pv s g c =
        Bd + sr2vpeOff L.nb (sr2lvkpIsP L W) (sr2lvkpKk L W η N es) (sr2lvkpAc L W) s g c := by
      unfold sr2vpeOA
      have a21 : pv 21 = sr2lvkpRepW L W η N es (sr2lvkpAc L W) := h21
      have a11 : pv (32 + 16 * g + 11) = sr2lvkprpPre L W η N es (sr2lvkpAc L W) g := g11
      rw [← hBd', sr2vpe_Off_eq, a21, a11]
      unfold sr2lvkpOff sr2lvkprpPre; ring
    have hOY : sr2vpeOY (sr2lvkpYc L W) pv s g c =
        sr2lvkpNKr L W η N es + sr2lvkpOff L W η N es (sr2lvkpYc L W) s g c := by
      unfold sr2vpeOY
      have a1 : pv 11 = sr2lvkpNKr L W η N es := h11
      have a2 : pv 20 = sr2lvkpRepW L W η N es (sr2lvkpYc L W) := h20
      have a3 : pv (32 + 16 * g + 10) = sr2lvkprpPre L W η N es (sr2lvkpYc L W) g := g10
      rw [a1, a2, a3]
      unfold sr2lvkpOff sr2lvkprpPre; ring
    rw [hOA, hOY, h4']
    unfold sr2vpeCS
    have hd : ∀ (l R : ℕ), ∀ q < min (R - (Bd + sr2vpeOff L.nb (sr2lvkpIsP L W)
        (sr2lvkpKk L W η N es) (sr2lvkpAc L W) s g c)) (sr2lvkpAc L W g),
        dg (l * sr2lvkpBt L W η N es + (Bd + sr2vpeOff L.nb (sr2lvkpIsP L W)
          (sr2lvkpKk L W η N es) (sr2lvkpAc L W) s g c) + q) < 2 := fun _ _ _ _ => hdg2 _
    rw [← sr2vpe_cmp_fp (hd l₁ R₁), ← sr2vpe_cmp_fp (hd l₂ R₂)]
    have e : ∀ (R : ℕ), R - (Bd + sr2vpeOff L.nb (sr2lvkpIsP L W) (sr2lvkpKk L W η N es)
        (sr2lvkpAc L W) s g c) = R - Bd - sr2vpeOff L.nb (sr2lvkpIsP L W) (sr2lvkpKk L W η N es)
        (sr2lvkpAc L W) s g c := fun _ => by omega
    have e2 : ∀ (l q : ℕ), l * sr2lvkpBt L W η N es + (Bd + sr2vpeOff L.nb (sr2lvkpIsP L W)
        (sr2lvkpKk L W η N es) (sr2lvkpAc L W) s g c) + q =
        l * sr2lvkpBt L W η N es + Bd + (sr2vpeOff L.nb (sr2lvkpIsP L W)
        (sr2lvkpKk L W η N es) (sr2lvkpAc L W) s g c + q) := fun _ _ => by ring
    simp only [e, e2]
    rfl
  · simp [hP]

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
# Projected visible kind RAM, pe: the estimator as exact fraction pairs
(`ModSr2LayVisKindProjRamPeMn`)

Prefix `sr2vpe`. Generic over the tag-pair estimator of ModSr2LayVisKindProjEst.

* `sr2vpeM nT Bt wt T α pre = Σ_{l₁ ≠ l₂ < nT} wt l₁ l₂ · 2^{R₁+R₂} · Σ_{x ∈ Cyl₁} Σ_{y ∈ Cyl₂}
  T α l₁ l₂ x y` with `R_l = sr2lvkdpeR Bt |pre| l` and `Cyl_l = sr2lvkdpeCyl Bt pre l`.
* **`sr2vpe_mean_test`**: the conditional mean of `test_α` is `sr2vpeM … pre / 4^{Bt}`;
  **`sr2vpe_Z_eq`**: `Z_α = sr2vpeM … [] / 4^{Bt}`.
* **`sr2vpe_peC_eq`**: if `A α = c_α · sr2vpeM … pre` and `B α = c_α · sr2vpeM … []` are
  naturals (`c_α > 0`), then `sr2lvkpePeC nT Bt 1 (range na) wt T pre =
  sr2lnkreVal 1 (na + 1) (fun α => sr2lnkrePair (A α) (B α)) na`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {ι : Type*}

/-- The scaled conditional pair sum at prefix `pre`. -/
noncomputable def sr2vpeM (nT Bt : ℕ) (wt : ℕ → ℕ → ℝ) (T : ι → ℕ → ℕ → ℕ → ℕ → ℝ) (α : ι)
    (pre : List ℕ) : ℝ :=
  ∑ l₁ ∈ range nT, ∑ l₂ ∈ range nT, if l₁ = l₂ then 0 else
    wt l₁ l₂ * 2 ^ (sr2lvkdpeR Bt pre.length l₁ + sr2lvkdpeR Bt pre.length l₂) *
      ∑ x ∈ sr2lvkdpeCyl Bt pre l₁, ∑ y ∈ sr2lvkdpeCyl Bt pre l₂, T α l₁ l₂ x y

theorem sr2vpe_pow_sub_cast {B r : ℕ} (h : r ≤ B) :
    (((2 ^ (B - r) : ℕ) : ℝ)) = 2 ^ B / 2 ^ r := by
  rw [eq_div_iff (by positivity)]
  push_cast
  rw [← pow_add, Nat.sub_add_cancel h]

theorem sr2vpe_four_pow (B : ℕ) : (4 : ℝ) ^ B = 2 ^ B * 2 ^ B := by
  rw [← mul_pow]; norm_num

/-- **The conditional mean of a test.** -/
theorem sr2vpe_mean_test {nT Bt : ℕ} {pre : List ℕ} (hlen : pre.length ≤ nT * Bt)
    (hlt : ∀ x ∈ pre, x < 2) (wt : ℕ → ℕ → ℝ) (T : ι → ℕ → ℕ → ℕ → ℕ → ℝ) (α : ι) :
    sr2lceMean (sr2lvkpeTest (nT := nT) (Bt := Bt) wt T α) pre =
      sr2vpeM nT Bt wt T α pre / 4 ^ Bt := by
  unfold sr2lceMean sr2lvkpeTest sr2vpeM
  have hc : ∀ (F : (Fin (nT * Bt) → Fin 2) → ℕ → ℕ → ℝ),
      ∑ φ ∈ sr2lceExt (nT * Bt) 2 pre, ∑ l₁ ∈ range nT, ∑ l₂ ∈ range nT, F φ l₁ l₂ =
        ∑ l₁ ∈ range nT, ∑ l₂ ∈ range nT, ∑ φ ∈ sr2lceExt (nT * Bt) 2 pre, F φ l₁ l₂ := by
    intro F
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [hc, sum_div, sum_div]
  refine sum_congr rfl fun l₁ hl₁ => ?_
  rw [sum_div, sum_div]
  refine sum_congr rfl fun l₂ hl₂ => ?_
  by_cases h : l₁ = l₂
  · simp [h]
  · simp only [h, ite_false]
    rw [← mul_sum, mul_div_assoc,
      sr2lvkdpe_mean_pair hlen hlt (fun x y => T α l₁ l₂ x y) (mem_range.1 hl₁)
        (mem_range.1 hl₂) h,
      sr2lvkdpe_cyl_card hlt, sr2lvkdpe_cyl_card hlt,
      sr2vpe_pow_sub_cast (B := Bt) (r := sr2lvkdpeR Bt pre.length l₁) (min_le_left _ _),
      sr2vpe_pow_sub_cast (B := Bt) (r := sr2lvkdpeR Bt pre.length l₂) (min_le_left _ _),
      sr2vpe_four_pow, pow_add]
    have h1 : (0 : ℝ) < 2 ^ sr2lvkdpeR Bt pre.length l₁ := by positivity
    have h2 : (0 : ℝ) < 2 ^ sr2lvkdpeR Bt pre.length l₂ := by positivity
    have h3 : (0 : ℝ) < 2 ^ Bt := by positivity
    field_simp

theorem sr2vpe_cyl_nil (Bt l : ℕ) : sr2lvkdpeCyl Bt [] l = range (2 ^ Bt) := by
  unfold sr2lvkdpeCyl sr2lvkdpeCmp sr2lvkdpeR
  simp

/-- **The normalizer** as the scaled pair sum at the empty prefix. -/
theorem sr2vpe_Z_eq (nT Bt : ℕ) (wt : ℕ → ℕ → ℝ) (T : ι → ℕ → ℕ → ℕ → ℕ → ℝ) (α : ι) :
    sr2lvkpeZ nT Bt wt T α = sr2vpeM nT Bt wt T α [] / 4 ^ Bt := by
  unfold sr2lvkpeZ sr2vpeM sr2lvkpePm
  rw [sum_div]
  refine sum_congr rfl fun l₁ _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun l₂ _ => ?_
  split_ifs
  · simp
  · simp only [sr2vpe_cyl_nil, sr2lvkdpeR, List.length_nil, Nat.zero_sub, _root_.min_zero,
      add_zero, pow_zero, mul_one]
    push_cast
    rw [sr2vpe_four_pow, ← pow_two, mul_div_assoc]

theorem sr2vpe_mean_pot {nd : ℕ} (A : Finset ι) (f : ι → (Fin nd → Fin 2) → ℝ) (Z : ι → ℝ)
    (pre : List ℕ) :
    sr2lceMean (fun φ => ∑ α ∈ A, f α φ / Z α) pre = ∑ α ∈ A, sr2lceMean (f α) pre / Z α := by
  unfold sr2lceMean
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun α _ => ?_
  rw [← sum_div, div_right_comm]

theorem sr2vpe_floor_ratCast (q : ℚ) : ⌊((q : ℚ) : ℝ)⌋₊ = ⌊q⌋₊ := by
  rw [← Int.floor_toNat, ← Int.floor_toNat, Rat.floor_cast]

/-- **The capped estimator as fraction pairs.** -/
theorem sr2vpe_peC_eq {nT Bt na : ℕ} {pre : List ℕ} (hlen : pre.length ≤ nT * Bt)
    (hlt : ∀ x ∈ pre, x < 2) (wt : ℕ → ℕ → ℝ) (T : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (A B : ℕ → ℕ)
    (c : ℕ → ℝ) (hc : ∀ α < na, 0 < c α)
    (hA : ∀ α < na, (A α : ℝ) = c α * sr2vpeM nT Bt wt T α pre)
    (hB : ∀ α < na, (B α : ℝ) = c α * sr2vpeM nT Bt wt T α []) :
    sr2lvkpePeC nT Bt 1 (range na) wt T pre =
      sr2lnkreVal 1 (na + 1) (fun α => sr2lnkrePair (A α) (B α)) na := by
  rw [sr2lnkre_val_eq _ _ _ (fun i => sr2lnkre_pair_pos _ _)]
  unfold sr2lvkpePeC sr2lvkpePe sr2lceInt sr2lvkpePot
  rw [card_range, one_mul, sr2vpe_mean_pot (range na) (fun α φ => sr2lvkpeTest wt T α φ)
    (fun α => sr2lvkpeZ nT Bt wt T α)]
  congr 1
  rw [← sr2vpe_floor_ratCast]
  congr 1
  push_cast
  simp only [one_mul]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hα' := mem_range.1 hα
  rw [sr2vpe_mean_test hlen hlt, sr2vpe_Z_eq]
  have h4 : (0 : ℝ) < 4 ^ Bt := by positivity
  have hcα := hc α hα'
  have hAα := hA α hα'
  have hBα := hB α hα'
  unfold sr2lnkrePair
  by_cases hB0 : B α = 0
  · have hM : sr2vpeM nT Bt wt T α [] = 0 := by
      rw [hB0, Nat.cast_zero] at hBα
      rcases mul_eq_zero.1 hBα.symm with h | h
      · exact absurd h hcα.ne'
      · exact h
    simp [hB0, hM]
  · simp only [hB0, ite_false]
    rw [hAα, hBα]
    have hM : sr2vpeM nT Bt wt T α [] ≠ 0 := by
      intro hM; rw [hM, mul_zero] at hBα; exact hB0 (by exact_mod_cast hBα)
    field_simp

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
# Dense visible kind pe as an expression: choose and cell membership (`ModSr2LayVisKindDenseRamPeXc`)

Prefix `sr2lvkdpx`. Builders of `Sr2lnkrexE` expressions (ModSr2LayNestedKindRamPeEx) with
`Sr2lnkrexG` lemmas (value, safety, time). Builders take **absolute de Bruijn levels** of their
inputs and the current environment length `L`.

* `sr2lvkdpxCh ls lk L`: `C(s, κ)` (a fold `c ← c (s − i) / (i + 1)`), **`sr2lvkdpx_ch_G`**.
* `sr2lvkdpxMem lw lk lr lt L`: `[t ∈ sr2lvkdgIt w k r]` (`0/1`) by the greedy scan; the scan
  state `(kk, rr)` is packed as `rr (k + 1) + kk`. **`sr2lvkdpx_mem_G`**.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 0. Environment reads -/

theorem sr2lvkdpx_getD_lo {env l : List ℕ} {k : ℕ} (hk : k < env.length) :
    (env ++ l).getD k 0 = env.getD k 0 :=
  List.getD_append _ _ _ _ hk

theorem sr2lvkdpx_getD_hi {env l : List ℕ} {L i : ℕ} (hL : env.length = L) :
    (env ++ l).getD (L + i) 0 = l.getD i 0 := by
  rw [List.getD_append_right _ _ _ _ (by omega)]
  congr 1; omega

/-! ## 1. Binomial coefficients -/

/-- `C(s, κ)` for `s` at level `ls`, `κ` at level `lk`. -/
def sr2lvkdpxCh (ls lk L : ℕ) : Sr2lnkrexE :=
  .red .fold (.v lk) (.c 1)
    (.div (.mul (.v (L + 1)) (.sub (.v ls) (.v L))) (.add (.v L) (.c 1)))

/-- Its time. -/
def sr2lvkdpxChT (s κ : ℕ) : ℕ := 55 + κ * (30 * 2 ^ s + 400)

theorem sr2lvkdpx_choose_step (s j : ℕ) :
    s.choose j * (s - j) / (j + 1) = s.choose (j + 1) := by
  rw [← Nat.choose_succ_right_eq]
  exact Nat.mul_div_cancel _ (by omega)

theorem sr2lvkdpx_choose_mul_le (s j : ℕ) : s.choose j * (s - j) ≤ 2 ^ s * s :=
  Nat.mul_le_mul (Nat.choose_le_two_pow _ _) (Nat.sub_le _ _)

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lvkdpx_ch_G {env : List ℕ} {L ls lk s κ : ℕ} (hL : env.length = L) (hls : ls < L)
    (hlk : lk < L) (hs : env.getD ls 0 = s) (hκ : env.getD lk 0 = κ) (hκs : κ ≤ s + 1)
    (hW : ((2 ^ s * (s + 2) + 1 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lvkdpxCh ls lk L) env (s.choose κ) (sr2lvkdpxChT s κ) := by
  have hsW : (s : ℤ) + 1 ≤ W := by
    have : s + 1 ≤ 2 ^ s * (s + 2) + 1 := by
      have := Nat.one_le_two_pow (n := s); nlinarith
    exact le_trans (by exact_mod_cast this) hW
  have hle : ∀ x : ℕ, x ≤ 2 ^ s * (s + 2) + 1 → (x : ℤ) ≤ W :=
    fun x hx => le_trans (by exact_mod_cast hx) hW
  have h2s : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have hG := Sr2lnkrexG.red (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env)
    (k := .fold) (n := .v lk) (z := .c 1)
    (b := .div (.mul (.v (L + 1)) (.sub (.v ls) (.v L))) (.add (.v L) (.c 1)))
    (m := κ) (tb := 30 * 2 ^ s + 350) (fun j => s.choose j)
    (Sr2lnkrexG.c (hle 1 (by omega)))
    (by rw [← hκ]; exact Sr2lnkrexG.v (by omega) (by rw [hκ]; linarith))
    (by have : (κ : ℤ) ≤ s + 1 := by exact_mod_cast hκs
        have : (s : ℤ) + 2 ≤ W := by
          have h3 : s + 2 ≤ 2 ^ s * (s + 2) + 1 := by nlinarith
          exact le_trans (by exact_mod_cast h3) hW
        linarith) (by simp) ?_
  · refine hG.mono ?_
    unfold sr2lvkdpxChT; nlinarith
  · intro j hj
    refine ⟨s.choose (j + 1), ?_, rfl, hle _ ?_⟩
    · have e0 : (sr2lnkrexBE .fold env j (s.choose j)) = env ++ [j, s.choose j] := rfl
      rw [e0]
      have hlen : (env ++ [j, s.choose j]).length = L + 2 := by simp [hL]
      have g1 : (env ++ [j, s.choose j]).getD (L + 1) 0 = s.choose j := by
        rw [sr2lvkdpx_getD_hi hL]; rfl
      have g0 : (env ++ [j, s.choose j]).getD L 0 = j := by
        have := sr2lvkdpx_getD_hi (l := [j, s.choose j]) (i := 0) hL
        simpa using this
      have gs : (env ++ [j, s.choose j]).getD ls 0 = s := by
        rw [sr2lvkdpx_getD_lo (by omega), hs]
      have hv1 := Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
        (env := env ++ [j, s.choose j]) (k := L + 1) (by omega)
        (by rw [g1]; exact hle _ ((Nat.choose_le_two_pow _ _).trans (by nlinarith)))
      have hvs := Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
        (env := env ++ [j, s.choose j]) (k := ls) (by omega) (by rw [gs]; linarith)
      have hvL := Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
        (env := env ++ [j, s.choose j]) (k := L) (by omega)
        (by rw [g0]; have : (j : ℤ) ≤ s := by exact_mod_cast (show j ≤ s by omega)
            linarith)
      rw [g1] at hv1; rw [gs] at hvs; rw [g0] at hvL
      have hsub := Sr2lnkrexG.sub hvs hvL
      have hmul := Sr2lnkrexG.mul hv1 hsub
        (hle _ ((sr2lvkdpx_choose_mul_le s j).trans (by nlinarith)))
      have hadd := Sr2lnkrexG.add hvL (Sr2lnkrexG.c (n := 1) (hle 1 (by omega)))
        (hle _ (by nlinarith))
      have hdiv := Sr2lnkrexG.div hmul hadd (by omega)
        (hle _ (by
          have := sr2lvkdpx_choose_mul_le s j
          have := Nat.lt_two_pow_self (n := s)
          nlinarith))
      rw [sr2lvkdpx_choose_step] at hdiv
      refine hdiv.mono ?_
      unfold srDivNatSteps
      rw [sr2lvkdpx_choose_step]
      have := Nat.choose_le_two_pow s (j + 1)
      omega
    · exact (Nat.choose_le_two_pow _ _).trans (by nlinarith)

/-! ## 2. Cell membership -/

/-- The packed scan state. -/
def sr2lvkdpxPk (k : ℕ) (p : ℕ × ℕ) : ℕ := p.2 * (k + 1) + p.1

/-- One scan step (`j` at level `L`, the packed state at `L + 1`). -/
def sr2lvkdpxStep (lw lk L : ℕ) : Sr2lnkrexE :=
  .lett (.div (.v (L + 1)) (.add (.v lk) (.c 1)))
  (.lett (.sub (.v (L + 1)) (.mul (.add (.v lk) (.c 1)) (.v (L + 2))))
  (.lett (.sub (.sub (.v lw) (.c 1)) (.v L))
  (.lett (sr2lvkdpxCh (L + 4) (L + 3) (L + 5))
  (.lt (.v (L + 2)) (.v (L + 5)) (.v (L + 1))
    (.add (.mul (.sub (.v (L + 2)) (.v (L + 5))) (.add (.v lk) (.c 1)))
      (.sub (.v (L + 3)) (.c 1)))))))

/-- The final test (the packed state at level `L`). -/
def sr2lvkdpxFin (lk lt L : ℕ) : Sr2lnkrexE :=
  .lett (.div (.v L) (.add (.v lk) (.c 1)))
  (.lett (.sub (.v L) (.mul (.add (.v lk) (.c 1)) (.v (L + 1))))
  (.lett (sr2lvkdpxCh lt (L + 2) (L + 3))
  (.lt (.v (L + 1)) (.v (L + 3)) (.c 0) (.c 1))))

/-- **Membership** `[t ∈ sr2lvkdgIt w k r]` (`t < w`). -/
def sr2lvkdpxMem (lw lk lr lt L : ℕ) : Sr2lnkrexE :=
  .lett (.red .fold (.sub (.sub (.v lw) (.c 1)) (.v lt))
      (.add (.mul (.v lr) (.add (.v lk) (.c 1))) (.v lk)) (sr2lvkdpxStep lw lk L))
    (sr2lvkdpxFin lk lt L)

/-! ## 3. Membership: proofs -/

/-- The value bound of the membership expression. -/
def sr2lvkdpxBw (w : ℕ) : ℕ := 2 ^ w * (w + 2) * (w + 2) + 1

/-- Time of one scan step. -/
def sr2lvkdpxStepT (w : ℕ) : ℕ := 700 + 30 * 2 ^ w + sr2lvkdpxChT w (w + 1)

/-- Time of the membership expression. -/
def sr2lvkdpxMemT (w : ℕ) : ℕ := 400 + w * (sr2lvkdpxStepT w + 50) + sr2lvkdpxStepT w

theorem sr2lvkdpx_chT_mono {s κ w : ℕ} (hs : s ≤ w) (hκ : κ ≤ w + 1) :
    sr2lvkdpxChT s κ ≤ sr2lvkdpxChT w (w + 1) := by
  unfold sr2lvkdpxChT
  have : 2 ^ s ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hs
  have := Nat.mul_le_mul hκ (show 30 * 2 ^ s + 400 ≤ 30 * 2 ^ w + 400 by omega)
  omega

theorem sr2lvkdpx_pk_div {k : ℕ} {p : ℕ × ℕ} (h : p.1 ≤ k) : sr2lvkdpxPk k p / (k + 1) = p.2 := by
  unfold sr2lvkdpxPk
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
  simp

theorem sr2lvkdpx_pk_sub {k : ℕ} {p : ℕ × ℕ} (h : p.1 ≤ k) :
    sr2lvkdpxPk k p - (k + 1) * (sr2lvkdpxPk k p / (k + 1)) = p.1 := by
  rw [sr2lvkdpx_pk_div h]; unfold sr2lvkdpxPk; rw [Nat.mul_comm]; omega

theorem sr2lvkdpx_pk_le {k r w : ℕ} {p : ℕ × ℕ} (h1 : p.1 ≤ k) (h2 : p.2 ≤ r) (hk : k ≤ w)
    (hr : r ≤ 2 ^ w) : sr2lvkdpxPk k p ≤ 2 ^ w * (w + 1) + w := by
  unfold sr2lvkdpxPk
  have := Nat.mul_le_mul (h2.trans hr) (show k + 1 ≤ w + 1 by omega)
  omega

theorem sr2lvkdpx_v {env : List ℕ} {k x : ℕ} (hk : k < env.length) (hx : env.getD k 0 = x)
    (hW : (x : ℤ) ≤ W) : Sr2lnkrexG W S PB D ν (.v k) env x 15 := by
  subst hx; exact Sr2lnkrexG.v hk hW

theorem sr2lvkdpx_bw (w : ℕ) {x : ℕ} (hx : x ≤ sr2lvkdpxBw w) (hW : (sr2lvkdpxBw w : ℤ) ≤ W) :
    (x : ℤ) ≤ W := le_trans (by exact_mod_cast hx) hW

theorem sr2lvkdpx_bw_ge (w : ℕ) : 2 ^ w * (w + 2) + 1 ≤ sr2lvkdpxBw w ∧
    2 ^ w * (w + 1) + 2 * w + 3 ≤ sr2lvkdpxBw w ∧ w + 2 ≤ sr2lvkdpxBw w := by
  unfold sr2lvkdpxBw
  have h := Nat.one_le_two_pow (n := w)
  generalize 2 ^ w = P at h ⊢
  have h5 := Nat.mul_le_mul_right ((w + 2) * (w + 2)) h
  have h6 : P * (w + 2) * (w + 2) = P * ((w + 2) * (w + 2)) := by ring
  rw [h6]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

set_option maxHeartbeats 4000000 in
/-- **One scan step.** -/
theorem sr2lvkdpx_step_G {env : List ℕ} {L lw lk w k r j : ℕ} (hL : env.length = L)
    (hlw : lw < L) (hlk : lk < L) (hw : env.getD lw 0 = w) (hk : env.getD lk 0 = k)
    (hkw : k ≤ w) (hr : r < w.choose k) (hj : j + 1 ≤ w)
    (hW : (sr2lvkdpxBw w : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lvkdpxStep lw lk L)
      (env ++ [j, sr2lvkdpxPk k (sr2lvkdgSt w k r (w - j))])
      (sr2lvkdpxPk k (sr2lvkdgSt w k r (w - j - 1))) (sr2lvkdpxStepT w) := by
  obtain ⟨hB1, hB2, hB3⟩ := sr2lvkdpx_bw_ge w
  have hle := fun x hx => sr2lvkdpx_bw (W := W) w (x := x) hx hW
  set p := sr2lvkdgSt w k r (w - j) with hp
  have hpl := sr2lvkdg_st_le w k r j (w - j) (by omega)
  have hinv := sr2lvkdg_st_inv hr j (w - j) (by omega)
  rw [← hp] at hpl hinv
  have hp1 : p.1 ≤ w - j := by
    by_contra hc
    rw [Nat.choose_eq_zero_of_lt (by omega)] at hinv; omega
  have hrw : r ≤ 2 ^ w := (hr.le).trans (Nat.choose_le_two_pow _ _)
  have hPk := sr2lvkdpx_pk_le hpl.1 hpl.2 hkw hrw
  set P := sr2lvkdpxPk k p with hP
  have h2 : (1 : ℕ) ≤ 2 ^ w := Nat.one_le_two_pow
  have hs2 : w - 1 - j + 1 = w - j := by omega
  have hA1 : 2 ^ w ≤ 2 ^ w * (w + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hA2 : 2 ^ w * (w + 2) = 2 ^ w * (w + 1) + 2 ^ w := by ring
  -- reads
  have rlo : ∀ {x v : ℕ} (l : List ℕ), x < L → env.getD x 0 = v → (env ++ l).getD x 0 = v :=
    fun l hx hv => by rw [sr2lvkdpx_getD_lo (by omega), hv]
  have rhi : ∀ (l : List ℕ) (i : ℕ), (env ++ l).getD (L + i) 0 = l.getD i 0 :=
    fun l i => sr2lvkdpx_getD_hi hL
  have gM : ∀ e : List ℕ, lk < e.length → e.getD lk 0 = k →
      Sr2lnkrexG W S PB D ν (.add (.v lk) (.c 1)) e (k + 1) 45 := fun e h1 h2' =>
    Sr2lnkrexG.add (sr2lvkdpx_v h1 h2' (hle k (by omega))) (Sr2lnkrexG.c (hle 1 (by omega)))
      (hle _ (by omega))
  have hl2 : (env ++ [j, P]).length = L + 2 := by simp [hL]
  have hl3 : (env ++ [j, P] ++ [p.2]).length = L + 3 := by simp [hL]
  -- rr
  have g1 : Sr2lnkrexG W S PB D ν (.div (.v (L + 1)) (.add (.v lk) (.c 1))) (env ++ [j, P])
      p.2 (15 + 45 + 25 + srDivNatSteps P (k + 1)) := by
    have := Sr2lnkrexG.div (sr2lvkdpx_v (x := P) (by rw [hl2]; omega) (rhi [j, P] 1)
      (hle P (by omega))) (gM _ (by rw [hl2]; omega) (rlo _ hlk hk)) (by omega)
      (hle _ (by omega))
    rwa [sr2lvkdpx_pk_div hpl.1] at this
  have hp2r : p.2 ≤ 2 ^ w := hpl.2.trans hrw
  have hmk : (k + 1) * p.2 ≤ 2 ^ w * (w + 1) := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul hp2r (by omega)
  -- kk
  have g2 : Sr2lnkrexG W S PB D ν (.sub (.v (L + 1)) (.mul (.add (.v lk) (.c 1)) (.v (L + 2))))
      (env ++ [j, P] ++ [p.2]) p.1 122 := by
    have hv1 := sr2lvkdpx_v (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := env ++ [j, P] ++ [p.2]) (k := L + 1) (x := P)
      (by rw [hl3]; omega)
      (by simp only [List.append_assoc, List.cons_append, List.nil_append]; exact rhi _ 1)
      (hle P (by omega))
    have hv2 := sr2lvkdpx_v (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := env ++ [j, P] ++ [p.2]) (k := L + 2) (x := p.2)
      (by rw [hl3]; omega)
      (by simp only [List.append_assoc, List.cons_append, List.nil_append]; exact rhi _ 2)
      (hle _ (by omega))
    have hr3 : (env ++ [j, P] ++ [p.2]).getD lk 0 = k := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]; exact rlo _ hlk hk
    have hm := Sr2lnkrexG.mul (gM _ (by rw [hl3]; omega) hr3) hv2 (hle _ (by omega))
    have := Sr2lnkrexG.sub hv1 hm
    have e : P - (k + 1) * p.2 = p.1 := by
      have := sr2lvkdpx_pk_sub (k := k) hpl.1
      rw [sr2lvkdpx_pk_div hpl.1] at this; exact this
    rw [e] at this
    exact this.mono (by norm_num)
  set e3 := env ++ [j, P] ++ [p.2] ++ [p.1] with he3
  have hl4 : e3.length = L + 4 := by simp [he3, hL]
  have rd3 : ∀ i, e3.getD (L + i) 0 = [j, P, p.2, p.1].getD i 0 := fun i => by
    rw [he3]; simp only [List.append_assoc, List.cons_append, List.nil_append]; exact rhi _ i
  have rw3 : e3.getD lw 0 = w := by
    rw [he3]; simp only [List.append_assoc, List.cons_append, List.nil_append]; exact rlo _ hlw hw
  -- s
  have g3 : Sr2lnkrexG W S PB D ν (.sub (.sub (.v lw) (.c 1)) (.v L)) e3 (w - 1 - j) 94 := by
    have h1 := sr2lvkdpx_v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e3) (k := lw)
      (by omega) rw3 (hle w (by omega))
    have h2 := sr2lvkdpx_v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e3) (k := L)
      (x := j) (by omega) (by simpa using rd3 0) (hle j (by omega))
    exact (Sr2lnkrexG.sub (Sr2lnkrexG.sub h1 (Sr2lnkrexG.c (hle 1 (by omega)))) h2).mono
      (by norm_num)
  set sv := w - 1 - j with hsv
  set e4 := e3 ++ [sv] with he4
  have hl5 : e4.length = L + 5 := by simp [he4, hl4]
  -- C
  have hsw : sv ≤ w := by omega
  have h2s : 2 ^ sv ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hsw
  have hCs : sv.choose p.1 ≤ 2 ^ w := (Nat.choose_le_two_pow _ _).trans h2s
  have g4 := sr2lvkdpx_ch_G (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e4)
    (L := L + 5) (ls := L + 4) (lk := L + 3) (s := sv) (κ := p.1) hl5 (by omega) (by omega)
    (by rw [he4, show L + 4 = (L + 4) + 0 by rfl, sr2lvkdpx_getD_hi hl4]; rfl)
    (by rw [he4, sr2lvkdpx_getD_lo (by omega), rd3 3]; rfl) (by omega)
    (le_trans (by exact_mod_cast (show 2 ^ sv * (sv + 2) + 1 ≤ sr2lvkdpxBw w from
      le_trans (by have := Nat.mul_le_mul h2s (show sv + 2 ≤ w + 2 by omega); omega) hB1)) hW)
  set C := sv.choose p.1 with hC
  set e5 := e4 ++ [C] with he5
  have hl6 : e5.length = L + 6 := by simp [he5, hl5]
  have rd5 : ∀ i, i < 4 → e5.getD (L + i) 0 = [j, P, p.2, p.1].getD i 0 := fun i hi => by
    rw [he5, sr2lvkdpx_getD_lo (by omega), he4, sr2lvkdpx_getD_lo (by omega), rd3 i]
  have rd55 : e5.getD (L + 5) 0 = C := by
    rw [he5, show L + 5 = L + 5 + 0 by rfl, sr2lvkdpx_getD_hi hl5]; rfl
  have rk5 : e5.getD lk 0 = k := by
    rw [he5, sr2lvkdpx_getD_lo (by omega), he4, sr2lvkdpx_getD_lo (by omega), he3]
    simp only [List.append_assoc, List.cons_append, List.nil_append]; exact rlo _ hlk hk
  have vr := fun (i x : ℕ) (hi : i < 4) (hx : [j, P, p.2, p.1].getD i 0 = x)
      (hxW : x ≤ sr2lvkdpxBw w) =>
    sr2lvkdpx_v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e5) (k := L + i) (x := x)
      (by omega) (by rw [rd5 i hi, hx]) (hle x hxW)
  have vC := sr2lvkdpx_v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e5) (k := L + 5)
    (by omega) rd55 (hle C (by omega))
  have hmul2 : (p.2 - C) * (k + 1) ≤ 2 ^ w * (w + 1) := by
    have := Nat.mul_le_mul (show p.2 - C ≤ 2 ^ w by omega) (show k + 1 ≤ w + 1 by omega)
    exact this
  have g5 := Sr2lnkrexG.lt (vr 2 p.2 (by omega) rfl (by omega)) vC
    (fun _ => vr 1 P (by omega) rfl (by omega))
    (fun _ => Sr2lnkrexG.add (Sr2lnkrexG.mul (Sr2lnkrexG.sub (vr 2 p.2 (by omega) rfl (by omega)) vC)
      (gM e5 (by omega) rk5) (hle _ (by omega)))
      (Sr2lnkrexG.sub (vr 3 p.1 (by omega) rfl (by omega)) (Sr2lnkrexG.c (hle 1 (by omega))))
      (hle _ (by omega)))
  have hval : (if p.2 < C then P else (p.2 - C) * (k + 1) + (p.1 - 1)) =
      sr2lvkdpxPk k (sr2lvkdgSt w k r (w - j - 1)) := by
    rw [sr2lvkdgSt_step w k r (w - j - 1) (by omega), show w - j - 1 + 1 = w - j by omega, ← hp,
      show w - j - 1 = sv by omega, ← hC]
    by_cases hc : p.2 < C
    · rw [if_pos hc, if_neg (by omega)]
    · rw [if_neg hc, if_pos (by omega)]; rfl
  rw [hval] at g5
  have hTc := sr2lvkdpx_chT_mono (s := sv) (κ := p.1) hsw (by omega)
  refine (Sr2lnkrexG.lett g1 (Sr2lnkrexG.lett g2 (Sr2lnkrexG.lett g3
    (Sr2lnkrexG.lett g4 g5)))).mono ?_
  unfold sr2lvkdpxStepT srDivNatSteps
  rw [sr2lvkdpx_pk_div hpl.1]
  omega

set_option maxHeartbeats 4000000 in
/-- **Cell membership** `[t ∈ sr2lvkdgIt w k r]` (`r < C(w, k)`, `t < w`). -/
theorem sr2lvkdpx_mem_G {env : List ℕ} {L lw lk lr lt w k r t : ℕ} (hL : env.length = L)
    (hlw : lw < L) (hlk : lk < L) (hlr : lr < L) (hlt : lt < L) (hw : env.getD lw 0 = w)
    (hk : env.getD lk 0 = k) (hrr : env.getD lr 0 = r) (htt : env.getD lt 0 = t)
    (hkw : k ≤ w) (hr : r < w.choose k) (ht : t < w) (hW : (sr2lvkdpxBw w : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lvkdpxMem lw lk lr lt L) env
      (if t ∈ sr2lvkdgIt w k r then 1 else 0) (sr2lvkdpxMemT w) := by
  obtain ⟨hB1, hB2, hB3⟩ := sr2lvkdpx_bw_ge w
  have hle := fun x hx => sr2lvkdpx_bw (W := W) w (x := x) hx hW
  have hrw : r ≤ 2 ^ w := (hr.le).trans (Nat.choose_le_two_pow _ _)
  have hA1 : 2 ^ w ≤ 2 ^ w * (w + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hA2 : 2 ^ w * (w + 2) = 2 ^ w * (w + 1) + 2 ^ w := by ring
  have hmk : (k + 1) * r ≤ 2 ^ w * (w + 1) := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul hrw (by omega)
  have gM : ∀ e : List ℕ, lk < e.length → e.getD lk 0 = k →
      Sr2lnkrexG W S PB D ν (.add (.v lk) (.c 1)) e (k + 1) 45 := fun e h1 h2' =>
    Sr2lnkrexG.add (sr2lvkdpx_v h1 h2' (hle k (by omega))) (Sr2lnkrexG.c (hle 1 (by omega)))
      (hle _ (by omega))
  let It : ℕ → ℕ := fun j => sr2lvkdpxPk k (sr2lvkdgSt w k r (w - j))
  have hItle : ∀ j ≤ w, It j ≤ 2 ^ w * (w + 1) + w := fun j hj => by
    have hpl := sr2lvkdg_st_le w k r j (w - j) (by omega)
    exact sr2lvkdpx_pk_le hpl.1 hpl.2 hkw hrw
  -- the scan
  have hz : Sr2lnkrexG W S PB D ν (.add (.mul (.v lr) (.add (.v lk) (.c 1))) (.v lk)) env
      (It 0) 115 := by
    have h1 := Sr2lnkrexG.mul (sr2lvkdpx_v (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (by omega) hrr (hle r (by omega))) (gM env (by omega) hk) (hle _ (by
        rw [Nat.mul_comm]; omega))
    have h2 := Sr2lnkrexG.add h1 (sr2lvkdpx_v (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (by omega) hk (hle k (by omega))) (hle _ (by rw [Nat.mul_comm]; omega))
    have e : r * (k + 1) + k = It 0 := by
      simp only [It, Nat.sub_zero, sr2lvkdgSt_top, sr2lvkdpxPk]
    rw [e] at h2; exact h2.mono (by norm_num)
  have hn : Sr2lnkrexG W S PB D ν (.sub (.sub (.v lw) (.c 1)) (.v lt)) env (w - 1 - t) 94 := by
    have h1 := sr2lvkdpx_v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (k := lw)
      (by omega) hw (hle w (by omega))
    have h2 := sr2lvkdpx_v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (k := lt)
      (by omega) htt (hle t (by omega))
    exact (Sr2lnkrexG.sub (Sr2lnkrexG.sub h1 (Sr2lnkrexG.c (hle 1 (by omega)))) h2).mono
      (by norm_num)
  have hfold := Sr2lnkrexG.red (k := .fold) (b := sr2lvkdpxStep lw lk L) (tb := sr2lvkdpxStepT w)
    It hz hn (by have := hle (w - 1 - t + 1) (by omega); push_cast at this; exact this) rfl
    (fun j hj => ⟨It (j + 1), by
      have := sr2lvkdpx_step_G (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (j := j) hL hlw hlk
        hw hk hkw hr (by omega) hW
      have e : It (j + 1) = sr2lvkdpxPk k (sr2lvkdgSt w k r (w - j - 1)) := by
        simp only [It, show w - (j + 1) = w - j - 1 by omega]
      rw [e]; exact this, rfl, hle _ ((hItle (j + 1) (by omega)).trans (by omega))⟩)
  -- the final test
  set q := sr2lvkdgSt w k r (t + 1) with hq
  have hItm : It (w - 1 - t) = sr2lvkdpxPk k q := by
    simp only [It, hq, show w - (w - 1 - t) = t + 1 by omega]
  rw [hItm] at hfold
  have hql := sr2lvkdg_st_le w k r (w - (t + 1)) (t + 1) (by omega)
  have hqi := sr2lvkdg_st_inv hr (w - (t + 1)) (t + 1) (by omega)
  rw [← hq] at hql hqi
  have hq1 : q.1 ≤ t + 1 := by
    by_contra hc
    rw [Nat.choose_eq_zero_of_lt (by omega)] at hqi; omega
  have hPk := sr2lvkdpx_pk_le hql.1 hql.2 hkw hrw
  set P := sr2lvkdpxPk k q with hP
  set e1 := env ++ [P] with he1
  have hl1 : e1.length = L + 1 := by simp [he1, hL]
  have rlo : ∀ {x v : ℕ} (l : List ℕ), x < L → env.getD x 0 = v → (env ++ l).getD x 0 = v :=
    fun l hx hv => by rw [sr2lvkdpx_getD_lo (by omega), hv]
  have rhi : ∀ (l : List ℕ) (i : ℕ), (env ++ l).getD (L + i) 0 = l.getD i 0 :=
    fun l i => sr2lvkdpx_getD_hi hL
  have g1 : Sr2lnkrexG W S PB D ν (.div (.v L) (.add (.v lk) (.c 1))) e1
      q.2 (15 + 45 + 25 + srDivNatSteps P (k + 1)) := by
    have := Sr2lnkrexG.div (sr2lvkdpx_v (env := e1) (k := L) (x := P) (by rw [hl1]; omega)
      (by rw [show L = L + 0 by rfl, he1, rhi]; rfl) (hle P (by have := hPk; omega)))
      (gM e1 (by rw [hl1]; omega) (rlo _ hlk hk)) (by omega) (hle _ (by omega))
    rwa [sr2lvkdpx_pk_div hql.1] at this
  set e2 := e1 ++ [q.2] with he2
  have hl2 : e2.length = L + 2 := by simp [he2, hl1]
  have rd2 : ∀ i, e2.getD (L + i) 0 = [P, q.2].getD i 0 := fun i => by
    rw [he2, he1]; simp only [List.append_assoc, List.cons_append, List.nil_append]; exact rhi _ i
  have rk2 : e2.getD lk 0 = k := by
    rw [he2, he1]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    exact rlo _ hlk hk
  have g2 : Sr2lnkrexG W S PB D ν (.sub (.v L) (.mul (.add (.v lk) (.c 1)) (.v (L + 1)))) e2
      q.1 122 := by
    have hv1 := sr2lvkdpx_v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e2) (k := L)
      (x := P) (by omega) (by simpa using rd2 0) (hle P (by omega))
    have hv2 := sr2lvkdpx_v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e2)
      (k := L + 1) (x := q.2) (by omega) (rd2 1) (hle _ (by omega))
    have hm := Sr2lnkrexG.mul (gM _ (by omega) rk2) hv2
      (hle _ (by
        have : (k + 1) * q.2 ≤ (k + 1) * r := Nat.mul_le_mul_left _ hql.2
        omega))
    have := Sr2lnkrexG.sub hv1 hm
    have e : P - (k + 1) * q.2 = q.1 := by
      have := sr2lvkdpx_pk_sub (k := k) hql.1
      rw [sr2lvkdpx_pk_div hql.1] at this; exact this
    rw [e] at this
    exact this.mono (by norm_num)
  set e3 := e2 ++ [q.1] with he3
  have hl3 : e3.length = L + 3 := by simp [he3, hl2]
  have h2s : 2 ^ t ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) ht.le
  have g3 := sr2lvkdpx_ch_G (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e3)
    (L := L + 3) (ls := lt) (lk := L + 2) (s := t) (κ := q.1) hl3 (by omega) (by omega)
    (by rw [he3, sr2lvkdpx_getD_lo (by omega), he2, sr2lvkdpx_getD_lo (by omega), he1]
        exact rlo _ hlt htt)
    (by rw [he3, show L + 2 = L + 2 + 0 by rfl, sr2lvkdpx_getD_hi hl2]; rfl) hq1
    (le_trans (by exact_mod_cast (show 2 ^ t * (t + 2) + 1 ≤ sr2lvkdpxBw w from
      le_trans (by have := Nat.mul_le_mul h2s (show t + 2 ≤ w + 2 by omega); omega) hB1)) hW)
  set C := t.choose q.1 with hC
  set e4 := e3 ++ [C] with he4
  have hl4 : e4.length = L + 4 := by simp [he4, hl3]
  have hCw : C ≤ 2 ^ w := (Nat.choose_le_two_pow _ _).trans h2s
  have v1 := sr2lvkdpx_v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e4) (k := L + 1)
    (x := q.2) (by omega)
    (by rw [he4, sr2lvkdpx_getD_lo (by omega), he3, sr2lvkdpx_getD_lo (by omega), rd2 1]; rfl)
    (hle _ (by omega))
  have v3 := sr2lvkdpx_v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e4) (k := L + 3)
    (x := C) (by omega) (by rw [he4, show L + 3 = L + 3 + 0 by rfl, sr2lvkdpx_getD_hi hl3]; rfl)
    (hle _ (by omega))
  have g4 := Sr2lnkrexG.lt v1 v3 (fun _ => Sr2lnkrexG.c (n := 0) (hle 0 (by omega)))
    (fun _ => Sr2lnkrexG.c (n := 1) (hle 1 (by omega)))
  have hval : (if q.2 < C then 0 else 1) = (if t ∈ sr2lvkdgIt w k r then 1 else 0) := by
    have hmi := sr2lvkdg_mem_it w k r t ht
    rw [← hq, ← hC] at hmi
    by_cases hm : t ∈ sr2lvkdgIt w k r
    · rw [if_pos hm, if_neg (by have := hmi.1 hm; omega)]
    · rw [if_neg hm, if_pos (by by_contra hc; exact hm (hmi.2 (by omega)))]
  rw [hval] at g4
  have hTc := sr2lvkdpx_chT_mono (s := t) (κ := q.1) ht.le (by omega)
  refine (Sr2lnkrexG.lett hfold (Sr2lnkrexG.lett g1 (Sr2lnkrexG.lett g2
    (Sr2lnkrexG.lett g3 g4)))).mono ?_
  unfold sr2lvkdpxMemT sr2lvkdpxStepT srDivNatSteps
  rw [sr2lvkdpx_pk_div hql.1]
  have : (w - 1 - t) * (sr2lvkdpxStepT w + 50) ≤ w * (sr2lvkdpxStepT w + 50) :=
    Nat.mul_le_mul_right _ (by omega)
  unfold sr2lvkdpxStepT at this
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
# Dense visible kind pe as an expression: the crossing count of two cell values (`ModSr2LayVisKindDenseRamPeXs`)

Prefix `sr2lvkdpx`. `sr2lvkdpxSg lw lk la lb L` (levels of `w, k, a, b`; environment length `L`)
is `sr2lvkdpeSg w k a b = |sr2lvkdUnrank w k a \ sr2lvkdUnrank w k b|`
(**`sr2lvkdpx_sg_G`**; `a, b < 2^w`, `k ≤ w`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- `a mod C` for `a` at level `la`, `C` at level `lc`. -/
def sr2lvkdpxMod (la lc : ℕ) : Sr2lnkrexE :=
  .sub (.v la) (.mul (.v lc) (.div (.v la) (.v lc)))

/-- **The crossing count** `|U(w,k,a) \ U(w,k,b)|`. -/
def sr2lvkdpxSg (lw lk la lb L : ℕ) : Sr2lnkrexE :=
  .lett (sr2lvkdpxCh lw lk L)
  (.lett (sr2lvkdpxMod la L)
  (.lett (sr2lvkdpxMod lb L)
  (.red .sum (.v lw) (.c 0)
    (.mul (sr2lvkdpxMem lw lk (L + 1) (L + 3) (L + 4))
      (.sub (.c 1) (sr2lvkdpxMem lw lk (L + 2) (L + 3) (L + 4)))))))

/-- Its time. -/
def sr2lvkdpxSgT (w : ℕ) : ℕ :=
  sr2lvkdpxChT w (w + 1) + 2 * (200 + 30 * 2 ^ w) + 200 + w * (2 * sr2lvkdpxMemT w + 150)

theorem sr2lvkdpx_sum_ind (w : ℕ) {A B : Finset ℕ} (hA : A ⊆ range w) :
    ∑ t ∈ range w, (if t ∈ A then 1 else 0) * (1 - if t ∈ B then 1 else 0) = (A \ B).card := by
  have : ∀ t, (if t ∈ A then 1 else 0) * (1 - if t ∈ B then 1 else 0) =
      if t ∈ A \ B then 1 else 0 := by
    intro t; simp only [mem_sdiff]; split_ifs <;> simp_all
  simp only [this, sum_boole, Nat.cast_id]
  congr 1
  ext t
  simp only [mem_filter, mem_range]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨mem_range.1 (hA (mem_sdiff.1 h).1), h⟩

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lvkdpx_mod_G {env : List ℕ} {la lc a C : ℕ} (hla : la < env.length)
    (hlc : lc < env.length) (ha : env.getD la 0 = a) (hc : env.getD lc 0 = C) (hC : 1 ≤ C)
    (hW : ((a + C + 1 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lvkdpxMod la lc) env (a % C) (132 + srDivNatSteps a C) := by
  have hle : ∀ x, x ≤ a + C + 1 → (x : ℤ) ≤ W := fun x hx => le_trans (by exact_mod_cast hx) hW
  have va := sr2lvkdpx_v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hla ha (hle a (by omega))
  have vc := sr2lvkdpx_v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hlc hc (hle C (by omega))
  have hd := Sr2lnkrexG.div va vc hC hW
  have hm := Sr2lnkrexG.mul vc hd (hle _ (by have := Nat.mul_div_le a C; omega))
  have := Sr2lnkrexG.sub va hm
  rw [show a - C * (a / C) = a % C by have := Nat.div_add_mod a C; omega] at this
  exact this.mono (by omega)

set_option maxHeartbeats 4000000 in
theorem sr2lvkdpx_sg_G {env : List ℕ} {L lw lk la lb w k a b : ℕ} (hL : env.length = L)
    (hlw : lw < L) (hlk : lk < L) (hla : la < L) (hlb : lb < L) (hw : env.getD lw 0 = w)
    (hk : env.getD lk 0 = k) (ha : env.getD la 0 = a) (hb : env.getD lb 0 = b)
    (hkw : k ≤ w) (ha2 : a < 2 ^ w) (hb2 : b < 2 ^ w) (hW : (sr2lvkdpxBw w : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lvkdpxSg lw lk la lb L) env (sr2lvkdpeSg w k a b)
      (sr2lvkdpxSgT w) := by
  obtain ⟨hB1, hB2, hB3⟩ := sr2lvkdpx_bw_ge w
  have hle := fun x hx => sr2lvkdpx_bw (W := W) w (x := x) hx hW
  have hA1 : 2 ^ w ≤ 2 ^ w * (w + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hA2 : 2 ^ w * (w + 2) = 2 ^ w * (w + 1) + 2 ^ w := by ring
  have hw2 : w < 2 ^ w := Nat.lt_two_pow_self
  set C := w.choose k with hC
  have hC1 : 1 ≤ C := Nat.choose_pos hkw
  have hC2 : C ≤ 2 ^ w := Nat.choose_le_two_pow _ _
  have rlo : ∀ {x v : ℕ} (l : List ℕ), x < L → env.getD x 0 = v → (env ++ l).getD x 0 = v :=
    fun l hx hv => by rw [sr2lvkdpx_getD_lo (by omega), hv]
  have g1 := sr2lvkdpx_ch_G (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hL hlw hlk hw hk
    (by omega) (le_trans (by exact_mod_cast hB1) hW)
  rw [← hC] at g1
  set e1 := env ++ [C] with he1
  have hl1 : e1.length = L + 1 := by simp [he1, hL]
  have g2 := sr2lvkdpx_mod_G (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e1)
    (la := la) (lc := L) (a := a) (C := C) (by omega) (by omega) (rlo _ hla ha)
    (by rw [he1, show L = L + 0 by rfl, sr2lvkdpx_getD_hi hL]; rfl) hC1 (hle _ (by omega))
  set ra := a % C with hra
  set e2 := e1 ++ [ra] with he2
  have hl2 : e2.length = L + 2 := by simp [he2, hl1]
  have g3 := sr2lvkdpx_mod_G (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e2)
    (la := lb) (lc := L) (a := b) (C := C) (by omega) (by omega)
    (by rw [he2, he1]; simp only [List.append_assoc, List.cons_append, List.nil_append]
        exact rlo _ hlb hb)
    (by rw [he2, sr2lvkdpx_getD_lo (by omega), he1, show L = L + 0 by rfl, sr2lvkdpx_getD_hi hL]
        rfl) hC1 (hle _ (by omega))
  set rb := b % C with hrb
  set e3 := e2 ++ [rb] with he3
  have hl3 : e3.length = L + 3 := by simp [he3, hl2]
  have rd3 : ∀ i, e3.getD (L + i) 0 = [C, ra, rb].getD i 0 := fun i => by
    rw [he3, he2, he1]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    exact sr2lvkdpx_getD_hi hL
  have r3 : ∀ {x v : ℕ}, x < L → env.getD x 0 = v → e3.getD x 0 = v := fun hx hv => by
    rw [he3, he2, he1]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    exact rlo _ hx hv
  have hraC : ra < C := Nat.mod_lt _ (by omega)
  have hrbC : rb < C := Nat.mod_lt _ (by omega)
  -- the sum
  have hsum := Sr2lnkrexG.sum (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e3)
    (n := .v lw) (m := w) (tb := 2 * sr2lvkdpxMemT w + 57)
    (b := .mul (sr2lvkdpxMem lw lk (L + 1) (L + 3) (L + 4))
      (.sub (.c 1) (sr2lvkdpxMem lw lk (L + 2) (L + 3) (L + 4))))
    (fun t => (if t ∈ sr2lvkdgIt w k ra then 1 else 0) *
      (1 - if t ∈ sr2lvkdgIt w k rb then 1 else 0))
    (sr2lvkdpx_v (by omega) (r3 hlw hw) (hle w (by omega)))
    (by have := hle (w + 1) (by omega); push_cast at this; exact this)
    (fun t ht => by
      have hl4 : (e3 ++ [t]).length = L + 4 := by simp [hl3]
      have r4 : ∀ {x v : ℕ}, x < L → env.getD x 0 = v → (e3 ++ [t]).getD x 0 = v :=
        fun hx hv => by rw [sr2lvkdpx_getD_lo (by omega), r3 hx hv]
      have rt : (e3 ++ [t]).getD (L + 3) 0 = t := by
        rw [show L + 3 = L + 3 + 0 by rfl, sr2lvkdpx_getD_hi hl3]; rfl
      have m1 := sr2lvkdpx_mem_G (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
        (lr := L + 1) (lt := L + 3) (r := ra) (t := t) hl4 (by omega) (by omega) (by omega)
        (by omega) (r4 hlw hw) (r4 hlk hk)
        (by rw [sr2lvkdpx_getD_lo (by omega), rd3 1]; rfl) rt hkw hraC ht hW
      have m2 := sr2lvkdpx_mem_G (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
        (lr := L + 2) (lt := L + 3) (r := rb) (t := t) hl4 (by omega) (by omega) (by omega)
        (by omega) (r4 hlw hw) (r4 hlk hk)
        (by rw [sr2lvkdpx_getD_lo (by omega), rd3 2]; rfl) rt hkw hrbC ht hW
      have hs := Sr2lnkrexG.sub (Sr2lnkrexG.c (n := 1) (hle 1 (by omega))) m2
      have := Sr2lnkrexG.mul m1 hs (hle _ (by split_ifs <;> omega))
      exact this.mono (by omega))
    (hle _ (by
      have hsub : sr2lvkdgIt w k ra ⊆ range w := by
        have := sr2lvkdpe_unrank_sub hkw a; rwa [sr2lvkdg_it_eq hkw] at this
      rw [sr2lvkdpx_sum_ind w hsub]
      exact ((card_le_card (sdiff_subset.trans hsub)).trans (card_range w).le).trans (by omega)))
  have hval : ∑ t ∈ range w, (if t ∈ sr2lvkdgIt w k ra then 1 else 0) *
      (1 - if t ∈ sr2lvkdgIt w k rb then 1 else 0) = sr2lvkdpeSg w k a b := by
    have hsub : sr2lvkdgIt w k ra ⊆ range w := by
      have := sr2lvkdpe_unrank_sub hkw a; rwa [sr2lvkdg_it_eq hkw] at this
    rw [sr2lvkdpx_sum_ind w hsub, sr2lvkdpeSg, sr2lvkdg_it_eq hkw, sr2lvkdg_it_eq hkw]
  rw [hval] at hsum
  have hT1 := sr2lvkdpx_chT_mono (s := w) (κ := k) le_rfl (by omega)
  refine (Sr2lnkrexG.lett g1 (Sr2lnkrexG.lett g2 (Sr2lnkrexG.lett g3 hsum))).mono ?_
  unfold sr2lvkdpxSgT srDivNatSteps
  have e1' := Nat.div_le_self a C
  have e2' := Nat.div_le_self b C
  have e3' : w * (2 * sr2lvkdpxMemT w + 57 + 50) ≤ w * (2 * sr2lvkdpxMemT w + 150) :=
    Nat.mul_le_mul_left _ (by omega)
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
# Dense visible kind pe as an expression: the cylinder pair sum of a unit factor
(`ModSr2LayVisKindDenseRamPeDs`)

Prefix `sr2lvkdpx`.

`sr2lvkdpxDS nb lay lv facE n` (environment length `n`) computes
`Π_{j < nb} Π_{c < nc+1} US(j, c)`, with the unit sum
`US = Σ_{y₁} Σ_{y₂} Σ_{y₃} Σ_{y₄} fac j cwF cwO σF σO` over the compatible window values
`Fp + 2^{CF} y` of the two tags (ModSr2LayVisKindDenseRamPeCm `sr2lvkdpe_cmp_sum`), and
`σF = sr2lvkdpeSg cwF kF a₁ a₂`, `σO = sr2lvkdpeSg cwO kO b₁ b₂` (PeXs). The geometry field
`k < 6` (`mF fF mO fO offF offO`) of block `j` is read at `PB + oa k + st k · j`
(`Sr2lvkdpxLay`); the levels of `PB, NF, nc, B₁, R₁, B₂, R₂` are `Sr2lvkdpxLv`
(`B_i` the absolute address of tag `i`'s digits, `R_i` its fixed bits). The unit factor is the
builder parameter `facE lj lcwF lcwO lσF lσO len`.

**`sr2lvkdpx_ds_G`**: value `sr2lvkdpxDSv`, safety and time `sr2lvkdpxTDS`.
The value is turned into the cylinder pair sum in ModSr2LayVisKindDenseRamPeDv.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- Where the geometry fields live: field `k` of block `j` at `PB + oa k + st k · j`. -/
structure Sr2lvkdpxLay where
  oa : ℕ → ℕ
  st : ℕ → ℕ

/-- The levels of the inputs. -/
structure Sr2lvkdpxLv where
  pb : ℕ
  nf : ℕ
  nc : ℕ
  b1 : ℕ
  r1 : ℕ
  b2 : ℕ
  r2 : ℕ

/-! ## 1. The expressions -/

/-- Field `k` of the block at level `lj`. -/
def sr2lvkdpxFld (lay : Sr2lvkdpxLay) (lpb k lj : ℕ) : Sr2lnkrexE :=
  .ld (.add (.v lpb) (.add (.c (lay.oa k)) (.mul (.c (lay.st k)) (.v lj))))

/-- `sr2lvkdPart a C c = (c+1) a / C − c a / C`. -/
def sr2lvkdpxPt (la lC lc : ℕ) : Sr2lnkrexE :=
  .sub (.div (.mul (.add (.v lc) (.c 1)) (.v la)) (.v lC)) (.div (.mul (.v lc) (.v la)) (.v lC))

/-- `min a b`. -/
def sr2lvkdpxMinE (a b : Sr2lnkrexE) : Sr2lnkrexE := .lt a b a b

/-- The fixed pattern `Σ_{q < C} ν(B + x + q) 2^q` (environment length `n`). -/
def sr2lvkdpxFpE (lB lx lC n : ℕ) : Sr2lnkrexE :=
  .red .sum (.v lC) (.c 0) (.mul (.ld (.add (.v lB) (.add (.v lx) (.v n)))) (.pow2 (.v n)))

/-- A compatible window value `Fp + 2^C y`. -/
def sr2lvkdpxWinE (lFp lC ly : ℕ) : Sr2lnkrexE := .add (.v lFp) (.mul (.pow2 (.v lC)) (.v ly))

/-- The number `2^{w − C}` of compatible values. -/
def sr2lvkdpxCntE (lw lC : ℕ) : Sr2lnkrexE := .pow2 (.sub (.v lw) (.v lC))

/-- The type of unit factor builders: levels of `j, cwF, cwO, σF, σO`, environment length. -/
abbrev Sr2lvkdpxFacE := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Sr2lnkrexE

/-- The two `O` sums (environment length `n + 28`). -/
def sr2lvkdpxY34E (facE : Sr2lvkdpxFacE) (n : ℕ) : Sr2lnkrexE :=
  .red .sum (sr2lvkdpxCntE (n + 11) (n + 17)) (.c 0)
    (.lett (sr2lvkdpxWinE (n + 21) (n + 17) (n + 28))
      (.red .sum (sr2lvkdpxCntE (n + 11) (n + 18)) (.c 0)
        (.lett (sr2lvkdpxWinE (n + 22) (n + 18) (n + 30))
          (.lett (sr2lvkdpxSg (n + 11) (n + 12) (n + 29) (n + 31) (n + 32))
            (facE n (n + 9) (n + 11) (n + 27) (n + 32) (n + 33))))))

/-- The four sums (environment length `n + 23`). -/
def sr2lvkdpxYE (facE : Sr2lvkdpxFacE) (n : ℕ) : Sr2lnkrexE :=
  .red .sum (sr2lvkdpxCntE (n + 9) (n + 15)) (.c 0)
    (.lett (sr2lvkdpxWinE (n + 19) (n + 15) (n + 23))
      (.red .sum (sr2lvkdpxCntE (n + 9) (n + 16)) (.c 0)
        (.lett (sr2lvkdpxWinE (n + 20) (n + 16) (n + 25))
          (.lett (sr2lvkdpxSg (n + 9) (n + 10) (n + 24) (n + 26) (n + 27))
            (sr2lvkdpxY34E facE n)))))

/-- The unit `(j, c)` (environment length `n + 9`: `j` at `n`, `C = nc + 1` at `n + 1`, the six
fields at `n + 2 … n + 7`, `c` at `n + 8`). -/
def sr2lvkdpxUE (lv : Sr2lvkdpxLv) (facE : Sr2lvkdpxFacE) (n : ℕ) : Sr2lnkrexE :=
  .lett (.add (sr2lvkdpxPt (n + 2) (n + 1) (n + 8)) (sr2lvkdpxPt (n + 3) (n + 1) (n + 8)))
  (.lett (sr2lvkdpxPt (n + 3) (n + 1) (n + 8))
  (.lett (.add (sr2lvkdpxPt (n + 4) (n + 1) (n + 8)) (sr2lvkdpxPt (n + 5) (n + 1) (n + 8)))
  (.lett (sr2lvkdpxPt (n + 5) (n + 1) (n + 8))
  (.lett (.add (.v (n + 6)) (.add (.div (.mul (.v (n + 8)) (.v (n + 2))) (.v (n + 1)))
      (.div (.mul (.v (n + 8)) (.v (n + 3))) (.v (n + 1)))))
  (.lett (.add (.v lv.nf) (.add (.v (n + 7)) (.add (.div (.mul (.v (n + 8)) (.v (n + 4))) (.v (n + 1)))
      (.div (.mul (.v (n + 8)) (.v (n + 5))) (.v (n + 1))))))
  (.lett (sr2lvkdpxMinE (.v (n + 9)) (.sub (.v lv.r1) (.v (n + 13))))
  (.lett (sr2lvkdpxMinE (.v (n + 9)) (.sub (.v lv.r2) (.v (n + 13))))
  (.lett (sr2lvkdpxMinE (.v (n + 11)) (.sub (.v lv.r1) (.v (n + 14))))
  (.lett (sr2lvkdpxMinE (.v (n + 11)) (.sub (.v lv.r2) (.v (n + 14))))
  (.lett (sr2lvkdpxFpE lv.b1 (n + 13) (n + 15) (n + 19))
  (.lett (sr2lvkdpxFpE lv.b2 (n + 13) (n + 16) (n + 20))
  (.lett (sr2lvkdpxFpE lv.b1 (n + 14) (n + 17) (n + 21))
  (.lett (sr2lvkdpxFpE lv.b2 (n + 14) (n + 18) (n + 22))
    (sr2lvkdpxYE facE n))))))))))))))

/-- Block `j` (environment length `n + 1`, `j` at `n`). -/
def sr2lvkdpxJE (lay : Sr2lvkdpxLay) (lv : Sr2lvkdpxLv) (facE : Sr2lvkdpxFacE) (n : ℕ) :
    Sr2lnkrexE :=
  .lett (.add (.v lv.nc) (.c 1))
  (.lett (sr2lvkdpxFld lay lv.pb 0 n)
  (.lett (sr2lvkdpxFld lay lv.pb 1 n)
  (.lett (sr2lvkdpxFld lay lv.pb 2 n)
  (.lett (sr2lvkdpxFld lay lv.pb 3 n)
  (.lett (sr2lvkdpxFld lay lv.pb 4 n)
  (.lett (sr2lvkdpxFld lay lv.pb 5 n)
    (.red .prod (.v (n + 1)) (.c 1) (sr2lvkdpxUE lv facE n))))))))

/-- **The dense factor sum** (environment length `n`). -/
def sr2lvkdpxDS (nb : ℕ) (lay : Sr2lvkdpxLay) (lv : Sr2lvkdpxLv) (facE : Sr2lvkdpxFacE) (n : ℕ) :
    Sr2lnkrexE :=
  .red .prod (.c nb) (.c 1) (sr2lvkdpxJE lay lv facE n)

/-! ## 2. The values -/

/-- The unit sum from its parameters. -/
def sr2lvkdpxUS (fac : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (j cwF kF cwO kO CF1 CF2 CO1 CO2 P1 P2 P3 P4 : ℕ) :
    ℕ :=
  ∑ y₁ ∈ range (2 ^ (cwF - CF1)), ∑ y₂ ∈ range (2 ^ (cwF - CF2)),
    ∑ y₃ ∈ range (2 ^ (cwO - CO1)), ∑ y₄ ∈ range (2 ^ (cwO - CO2)),
      fac j cwF cwO (sr2lvkdpeSg cwF kF (P1 + 2 ^ CF1 * y₁) (P2 + 2 ^ CF2 * y₂))
        (sr2lvkdpeSg cwO kO (P3 + 2 ^ CO1 * y₃) (P4 + 2 ^ CO2 * y₄))

/-- The width of the `F` window of unit `(j, c)` (fields `fld k j`, `C` cells). -/
def sr2lvkdpxCwF (fld : ℕ → ℕ → ℕ) (C j c : ℕ) : ℕ :=
  sr2lvkdPart (fld 0 j) C c + sr2lvkdPart (fld 1 j) C c

/-- The width of the `O` window. -/
def sr2lvkdpxCwO (fld : ℕ → ℕ → ℕ) (C j c : ℕ) : ℕ :=
  sr2lvkdPart (fld 2 j) C c + sr2lvkdPart (fld 3 j) C c

/-- The bit offset of the `F` window in the tag word. -/
def sr2lvkdpxXF (fld : ℕ → ℕ → ℕ) (C j c : ℕ) : ℕ :=
  fld 4 j + (c * fld 0 j / C + c * fld 1 j / C)

/-- The bit offset of the `O` window. -/
def sr2lvkdpxXO (fld : ℕ → ℕ → ℕ) (NF C j c : ℕ) : ℕ :=
  NF + (fld 5 j + (c * fld 2 j / C + c * fld 3 j / C))

/-- **The unit value.** -/
def sr2lvkdpxU (fac : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (fld : ℕ → ℕ → ℕ) (NF C R1 R2 : ℕ)
    (d1 d2 : ℕ → ℕ) (j c : ℕ) : ℕ :=
  sr2lvkdpxUS fac j (sr2lvkdpxCwF fld C j c) (sr2lvkdPart (fld 1 j) C c)
    (sr2lvkdpxCwO fld C j c) (sr2lvkdPart (fld 3 j) C c)
    (min (sr2lvkdpxCwF fld C j c) (R1 - sr2lvkdpxXF fld C j c))
    (min (sr2lvkdpxCwF fld C j c) (R2 - sr2lvkdpxXF fld C j c))
    (min (sr2lvkdpxCwO fld C j c) (R1 - sr2lvkdpxXO fld NF C j c))
    (min (sr2lvkdpxCwO fld C j c) (R2 - sr2lvkdpxXO fld NF C j c))
    (sr2lvkdpeFp (fun q => d1 (sr2lvkdpxXF fld C j c + q))
      (min (sr2lvkdpxCwF fld C j c) (R1 - sr2lvkdpxXF fld C j c)))
    (sr2lvkdpeFp (fun q => d2 (sr2lvkdpxXF fld C j c + q))
      (min (sr2lvkdpxCwF fld C j c) (R2 - sr2lvkdpxXF fld C j c)))
    (sr2lvkdpeFp (fun q => d1 (sr2lvkdpxXO fld NF C j c + q))
      (min (sr2lvkdpxCwO fld C j c) (R1 - sr2lvkdpxXO fld NF C j c)))
    (sr2lvkdpeFp (fun q => d2 (sr2lvkdpxXO fld NF C j c + q))
      (min (sr2lvkdpxCwO fld C j c) (R2 - sr2lvkdpxXO fld NF C j c)))

/-- **The value of the dense factor sum.** -/
def sr2lvkdpxDSv (nb : ℕ) (fac : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (fld : ℕ → ℕ → ℕ) (NF C R1 R2 : ℕ)
    (d1 d2 : ℕ → ℕ) : ℕ :=
  ∏ j ∈ range nb, ∏ c ∈ range C, sr2lvkdpxU fac fld NF C R1 R2 d1 d2 j c

/-! ## 3. Small facts -/

/-- A read below `S` and outside the scratch block `[Z, Z + D)`. -/
def sr2lvkdpxOut (S Z D a : ℕ) : Prop := a < S ∧ (a < Z ∨ Z + D ≤ a)

theorem sr2lvkdpx_fp_lt {d : ℕ → ℕ} : ∀ {c : ℕ}, (∀ q < c, d q < 2) → sr2lvkdpeFp d c < 2 ^ c
  | 0, _ => by simp [sr2lvkdpeFp]
  | c + 1, h => by
    have ih := sr2lvkdpx_fp_lt (c := c) fun q hq => h q (by omega)
    unfold sr2lvkdpeFp at ih ⊢
    rw [sum_range_succ, pow_succ]
    have : d c * 2 ^ c ≤ 1 * 2 ^ c := Nat.mul_le_mul_right _ (by have := h c (by omega); omega)
    omega

theorem sr2lvkdpx_sg_le {w k : ℕ} (hk : k ≤ w) (a b : ℕ) : sr2lvkdpeSg w k a b ≤ w :=
  sr2lvkdpe_sdiff_le hk a b

theorem sr2lvkdpx_min_eq (a b : ℕ) : (if a < b then a else b) = min a b := by
  split_ifs with h <;> omega

theorem sr2lvkdpx_sum_le {f : ℕ → ℕ} {m M : ℕ} (h : ∀ y < m, f y ≤ M) :
    ∑ y ∈ range m, f y ≤ m * M := by
  calc ∑ y ∈ range m, f y ≤ ∑ _y ∈ range m, M := sum_le_sum fun y hy => h y (mem_range.1 hy)
    _ = m * M := by simp

theorem sr2lvkdpx_win_lt {P C w y : ℕ} (hP : P < 2 ^ C) (hC : C ≤ w) (hy : y < 2 ^ (w - C)) :
    P + 2 ^ C * y < 2 ^ w := by
  have h1 : 2 ^ C * y + 2 ^ C ≤ 2 ^ C * 2 ^ (w - C) := by
    have := Nat.mul_le_mul_left (2 ^ C) (show y + 1 ≤ 2 ^ (w - C) by omega); linarith
  rw [← pow_add, Nat.add_sub_cancel' hC] at h1
  omega

theorem sr2lvkdpx_pow_mono {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by norm_num) h

/-- The Sg time is monotone. -/
theorem sr2lvkdpx_sgT_mono {w w' : ℕ} (h : w ≤ w') : sr2lvkdpxSgT w ≤ sr2lvkdpxSgT w' := by
  have hp := sr2lvkdpx_pow_mono h
  have hc : sr2lvkdpxChT w (w + 1) ≤ sr2lvkdpxChT w' (w' + 1) :=
    sr2lvkdpx_chT_mono (by omega) (by omega)
  have hs : sr2lvkdpxStepT w ≤ sr2lvkdpxStepT w' := by unfold sr2lvkdpxStepT; omega
  have hm : sr2lvkdpxMemT w ≤ sr2lvkdpxMemT w' := by
    unfold sr2lvkdpxMemT
    have := Nat.mul_le_mul h (show sr2lvkdpxStepT w + 50 ≤ sr2lvkdpxStepT w' + 50 by omega)
    omega
  unfold sr2lvkdpxSgT
  have := Nat.mul_le_mul h (show 2 * sr2lvkdpxMemT w + 150 ≤ 2 * sr2lvkdpxMemT w' + 150 by omega)
  omega

theorem sr2lvkdpx_bw_le (w : ℕ) : sr2lvkdpxBw w ≤ 2 ^ (4 * w + 4) := by
  unfold sr2lvkdpxBw
  have h1 : w + 2 ≤ 2 ^ (w + 1) := by
    have := Nat.lt_two_pow_self (n := w + 1); omega
  have h2 : 2 ^ w * (w + 2) * (w + 2) ≤ 2 ^ w * 2 ^ (w + 1) * 2 ^ (w + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h1
  have h3 : 2 ^ w * 2 ^ (w + 1) * 2 ^ (w + 1) * 2 = 2 ^ (3 * w + 3) := by
    rw [← pow_add, ← pow_add, ← pow_succ]; ring_nf
  have h4 : 2 ^ (3 * w + 3) ≤ 2 ^ (4 * w + 4) := sr2lvkdpx_pow_mono (by omega)
  have : 1 ≤ 2 ^ w * 2 ^ (w + 1) * 2 ^ (w + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  omega

theorem sr2lvkdpx_getD_last {env : List ℕ} {n : ℕ} (hn : env.length = n) (a : ℕ) :
    (env ++ [a]).getD n 0 = a := by
  rw [show n = n + 0 by rfl, sr2lvkdpx_getD_hi hn]; rfl

/-! ## 4. The fixed pattern -/

variable {W : ℤ} {S Z D : ℕ} {ν : ℕ → ℤ}

/-- The time of a fixed pattern. -/
def sr2lvkdpxTFp (wm : ℕ) : ℕ := 55 + wm * (235 + 30 * wm)

set_option maxHeartbeats 1000000 in
theorem sr2lvkdpx_fp_G {env : List ℕ} {n lB lx lC B x C wm : ℕ} {d : ℕ → ℕ}
    (hn : env.length = n) (hlB : lB < n) (hlx : lx < n) (hlC : lC < n)
    (hB : env.getD lB 0 = B) (hx : env.getD lx 0 = x) (hC : env.getD lC 0 = C)
    (hd : ∀ q < C, ν (B + (x + q)) = d (x + q) ∧ d (x + q) < 2 ∧ sr2lvkdpxOut S Z D (B + (x + q)))
    (hCw : C ≤ wm) (hSW : (S : ℤ) ≤ W) (hW : ((2 ^ (wm + 1) + wm + 2 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S Z D ν (sr2lvkdpxFpE lB lx lC n) env (sr2lvkdpeFp (fun q => d (x + q)) C)
      (sr2lvkdpxTFp wm) := by
  have hle : ∀ y, y ≤ 2 ^ (wm + 1) + wm + 2 → (y : ℤ) ≤ W := fun y hy =>
    le_trans (by exact_mod_cast hy) hW
  have hpw : 2 ^ C ≤ 2 ^ wm := sr2lvkdpx_pow_mono hCw
  have hpw2 : 2 ^ (wm + 1) = 2 * 2 ^ wm := by ring
  have hfp := sr2lvkdpx_fp_lt (d := fun q => d (x + q)) (c := C) fun q hq => (hd q hq).2.1
  have hs := Sr2lnkrexG.sum (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (env := env)
    (n := .v lC) (m := C) (tb := 185 + 30 * wm)
    (b := .mul (.ld (.add (.v lB) (.add (.v lx) (.v n)))) (.pow2 (.v n)))
    (fun q => d (x + q) * 2 ^ q) (sr2lvkdpx_v (by omega) hC (hle _ (by omega)))
    (by have := hle (C + 1) (by omega); push_cast at this; exact this)
    (fun q hq => by
      obtain ⟨h1, h2, h3, h4⟩ := hd q hq
      have hl : (env ++ [q]).length = n + 1 := by simp [hn]
      have vB := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν)
        (env := env ++ [q]) (k := lB) (by omega) (by rw [sr2lvkdpx_getD_lo (by omega), hB])
        (le_trans (by exact_mod_cast (show B ≤ S by omega)) hSW)
      have vx := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν)
        (env := env ++ [q]) (k := lx) (by omega) (by rw [sr2lvkdpx_getD_lo (by omega), hx])
        (le_trans (by exact_mod_cast (show x ≤ S by omega)) hSW)
      have vq := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν)
        (env := env ++ [q]) (k := n) (by omega) (sr2lvkdpx_getD_last hn q) (hle q (by omega))
      have a1 := Sr2lnkrexG.add vx vq (le_trans (by exact_mod_cast (show x + q ≤ S by omega)) hSW)
      have a2 := Sr2lnkrexG.add vB a1
        (le_trans (by exact_mod_cast (show B + (x + q) ≤ S by omega)) hSW)
      have l1 := Sr2lnkrexG.ldv a2 h3 h4 h1 (hle _ (by omega))
      have hq2 : 2 ^ q ≤ 2 ^ wm := sr2lvkdpx_pow_mono (by omega)
      have p1 := Sr2lnkrexG.pow2 vq (hle _ (by omega))
      have m1 := Sr2lnkrexG.mul l1 p1 (hle _ (by
        have : d (x + q) * 2 ^ q ≤ 1 * 2 ^ q := Nat.mul_le_mul_right _ (by omega)
        omega))
      refine m1.mono ?_
      have : 30 * q ≤ 30 * wm := by omega
      omega)
    (hle _ (by
      have : (∑ q ∈ range C, d (x + q) * 2 ^ q) = sr2lvkdpeFp (fun q => d (x + q)) C := rfl
      omega))
  refine hs.mono ?_
  unfold sr2lvkdpxTFp
  have := Nat.mul_le_mul_right (185 + 30 * wm + 50) hCw
  nlinarith

/-! ## 5. Counts and windows -/

set_option hygiene false in
/-- Reads below the base environment `E` (length hypothesis `hE`). -/
local macro "sr2lo" : tactic => `(tactic| repeat (rw [sr2lvkdpx_getD_lo (by
  simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil, hE];
  omega)]))

/-- The time of a count. -/
def sr2lvkdpxTC (wm : ℕ) : ℕ := 107 + 30 * wm

/-- The time of a window value. -/
def sr2lvkdpxTW (wm : ℕ) : ℕ := 135 + 30 * wm

theorem sr2lvkdpx_cnt_G {env : List ℕ} {lw lC w C wm : ℕ} (hlw : lw < env.length)
    (hlC : lC < env.length) (hw : env.getD lw 0 = w) (hC : env.getD lC 0 = C) (hww : w ≤ wm)
    (hCw : C ≤ wm) (hW : ((2 ^ (wm + 1) + wm + 2 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S Z D ν (sr2lvkdpxCntE lw lC) env (2 ^ (w - C)) (sr2lvkdpxTC wm) := by
  have hle : ∀ y, y ≤ 2 ^ (wm + 1) + wm + 2 → (y : ℤ) ≤ W := fun y hy =>
    le_trans (by exact_mod_cast hy) hW
  have hp : 2 ^ (w - C) ≤ 2 ^ wm := sr2lvkdpx_pow_mono (by omega)
  have hp2 : 2 ^ (wm + 1) = 2 * 2 ^ wm := by ring
  have vw := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) hlw hw (hle w (by omega))
  have vC := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) hlC hC (hle C (by omega))
  have p := Sr2lnkrexG.pow2 (Sr2lnkrexG.sub vw vC) (hle _ (by omega))
  refine p.mono ?_
  unfold sr2lvkdpxTC; omega

theorem sr2lvkdpx_win_G {env : List ℕ} {lFp lC ly P C y wm : ℕ} (hlF : lFp < env.length)
    (hlC : lC < env.length) (hly : ly < env.length) (hP : env.getD lFp 0 = P)
    (hC : env.getD lC 0 = C) (hy : env.getD ly 0 = y) (hCw : C ≤ wm)
    (hval : P + 2 ^ C * y < 2 ^ wm) (hW : ((2 ^ (wm + 1) + wm + 2 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S Z D ν (sr2lvkdpxWinE lFp lC ly) env (P + 2 ^ C * y) (sr2lvkdpxTW wm) := by
  have hle : ∀ y, y ≤ 2 ^ (wm + 1) + wm + 2 → (y : ℤ) ≤ W := fun y hy =>
    le_trans (by exact_mod_cast hy) hW
  have hp : 2 ^ C ≤ 2 ^ wm := sr2lvkdpx_pow_mono hCw
  have hp2 : 2 ^ (wm + 1) = 2 * 2 ^ wm := by ring
  have hyl : y ≤ 2 ^ C * y := Nat.le_mul_of_pos_left _ (by positivity)
  have vP := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) hlF hP (hle P (by omega))
  have vC := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) hlC hC (hle C (by omega))
  have vy := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) hly hy (hle y (by omega))
  have p := Sr2lnkrexG.pow2 vC (hle _ (by omega))
  have m := Sr2lnkrexG.mul p vy (hle _ (by omega))
  have a := Sr2lnkrexG.add vP m (hle _ (by omega))
  refine a.mono ?_
  unfold sr2lvkdpxTW; omega

/-! ## 6. The two `O` sums -/

/-- Time of the inner `O` sum. -/
def sr2lvkdpxT4 (wm tF : ℕ) : ℕ :=
  10 + sr2lvkdpxTC wm + 30 + 2 ^ wm * (sr2lvkdpxTW wm + (sr2lvkdpxSgT wm + tF + 15) + 15 + 50)

/-- Time of the two `O` sums. -/
def sr2lvkdpxT3 (wm tF : ℕ) : ℕ :=
  10 + sr2lvkdpxTC wm + 30 + 2 ^ wm * (sr2lvkdpxTW wm + sr2lvkdpxT4 wm tF + 15 + 50)

/-- The word bound of a unit. -/
def sr2lvkdpxWY (Kf wm : ℕ) : ℕ := 2 ^ ((Kf + 4) * (2 * wm + 2))

theorem sr2lvkdpx_wy_ge (Kf wm : ℕ) : 2 ^ (wm + 1) + wm + 2 ≤ sr2lvkdpxWY Kf wm ∧
    sr2lvkdpxBw wm ≤ sr2lvkdpxWY Kf wm ∧ 2 ^ ((Kf + 2) * (2 * wm)) ≤ sr2lvkdpxWY Kf wm := by
  unfold sr2lvkdpxWY
  have h1 : wm + 1 < 2 ^ (wm + 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ (wm + 2) = 2 * 2 ^ (wm + 1) := by ring
  refine ⟨le_trans (by omega) (sr2lvkdpx_pow_mono (show wm + 2 ≤ (Kf + 4) * (2 * wm + 2) by nlinarith)),
    (sr2lvkdpx_bw_le wm).trans (sr2lvkdpx_pow_mono (by nlinarith)),
    sr2lvkdpx_pow_mono (by nlinarith)⟩

set_option maxHeartbeats 4000000 in
theorem sr2lvkdpx_y34_G {facE : Sr2lvkdpxFacE} {fac : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {E : List ℕ}
    {n j cwF cwO kO CO1 CO2 P3 P4 sF wm Kf tF : ℕ}
    (hE : E.length = n + 28) (hj : E.getD n 0 = j) (hcwF : E.getD (n + 9) 0 = cwF)
    (hcwO : E.getD (n + 11) 0 = cwO) (hkO : E.getD (n + 12) 0 = kO)
    (hCO1 : E.getD (n + 17) 0 = CO1) (hCO2 : E.getD (n + 18) 0 = CO2)
    (hP3 : E.getD (n + 21) 0 = P3) (hP4 : E.getD (n + 22) 0 = P4) (hsF : E.getD (n + 27) 0 = sF)
    (hkOw : kO ≤ cwO) (hCO1w : CO1 ≤ cwO) (hCO2w : CO2 ≤ cwO) (hP3l : P3 < 2 ^ CO1)
    (hP4l : P4 < 2 ^ CO2) (hwF : cwF ≤ wm) (hwO : cwO ≤ wm)
    (hfac : ∀ E' : List ℕ, E'.length = n + 33 → E'.getD n 0 = j → E'.getD (n + 9) 0 = cwF →
      E'.getD (n + 11) 0 = cwO → E'.getD (n + 27) 0 = sF → ∀ sO, E'.getD (n + 32) 0 = sO →
      sO ≤ cwO → Sr2lnkrexG W S Z D ν (facE n (n + 9) (n + 11) (n + 27) (n + 32) (n + 33)) E'
        (fac j cwF cwO sF sO) tF)
    (hfacB : ∀ sO, sO ≤ cwO → fac j cwF cwO sF sO ≤ 2 ^ (Kf * (cwF + cwO)))
    (hWY : (sr2lvkdpxWY Kf wm : ℤ) ≤ W) :
    Sr2lnkrexG W S Z D ν (sr2lvkdpxY34E facE n) E
      (∑ y₃ ∈ range (2 ^ (cwO - CO1)), ∑ y₄ ∈ range (2 ^ (cwO - CO2)),
        fac j cwF cwO sF (sr2lvkdpeSg cwO kO (P3 + 2 ^ CO1 * y₃) (P4 + 2 ^ CO2 * y₄)))
      (sr2lvkdpxT3 wm tF) := by
  obtain ⟨hw1, hw2, hw3⟩ := sr2lvkdpx_wy_ge Kf wm
  have hle : ∀ y, y ≤ sr2lvkdpxWY Kf wm → (y : ℤ) ≤ W := fun y hy =>
    le_trans (by exact_mod_cast hy) hWY
  have hW1 : ((2 ^ (wm + 1) + wm + 2 : ℕ) : ℤ) ≤ W := hle _ hw1
  have hWb : (sr2lvkdpxBw cwO : ℤ) ≤ W := hle _ (le_trans (by
    unfold sr2lvkdpxBw
    have := sr2lvkdpx_pow_mono hwO
    have := Nat.mul_le_mul (Nat.mul_le_mul this (show cwO + 2 ≤ wm + 2 by omega))
      (show cwO + 2 ≤ wm + 2 by omega)
    omega) hw2)
  have hpO : 2 ^ cwO ≤ 2 ^ wm := sr2lvkdpx_pow_mono hwO
  have hm1 : 2 ^ (cwO - CO1) ≤ 2 ^ wm := sr2lvkdpx_pow_mono (by omega)
  have hm2 : 2 ^ (cwO - CO2) ≤ 2 ^ wm := sr2lvkdpx_pow_mono (by omega)
  have hfb : 2 ^ (Kf * (cwF + cwO)) * 2 ^ (cwO - CO2) * 2 ^ (cwO - CO1) ≤ 2 ^ ((Kf + 2) * (2 * wm)) := by
    rw [← pow_add, ← pow_add]; refine sr2lvkdpx_pow_mono ?_
    have := Nat.mul_le_mul_left Kf (show cwF + cwO ≤ 2 * wm by omega)
    have : (Kf + 2) * (2 * wm) = Kf * (2 * wm) + 4 * wm := by ring
    omega
  have hsgT := sr2lvkdpx_sgT_mono hwO
  -- the outer sum
  have hs := Sr2lnkrexG.sum (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (env := E)
    (m := 2 ^ (cwO - CO1)) (tb := sr2lvkdpxTW wm + sr2lvkdpxT4 wm tF + 15)
    (fun y₃ => ∑ y₄ ∈ range (2 ^ (cwO - CO2)),
        fac j cwF cwO sF (sr2lvkdpeSg cwO kO (P3 + 2 ^ CO1 * y₃) (P4 + 2 ^ CO2 * y₄)))
    (sr2lvkdpx_cnt_G (by omega) (by omega) hcwO hCO1 hwO (by omega) hW1)
    (by have := hle (2 ^ (cwO - CO1) + 1) (by omega); push_cast at this; exact this)
    (fun y₃ hy₃ => by
      have hb1 : P3 + 2 ^ CO1 * y₃ < 2 ^ cwO := sr2lvkdpx_win_lt hP3l hCO1w hy₃
      have w1 := sr2lvkdpx_win_G (W := W) (S := S) (Z := Z) (D := D) (ν := ν)
        (env := E ++ [y₃]) (lFp := n + 21) (lC := n + 17) (ly := n + 28) (P := P3) (C := CO1) (y := y₃) (by simp [hE])
        (by simp [hE]) (by simp [hE]) (by sr2lo; exact hP3) (by sr2lo; exact hCO1)
        (sr2lvkdpx_getD_last (by simp [hE]) _) (by omega) (by omega) hW1
      have hs2 := Sr2lnkrexG.sum (W := W) (S := S) (PB := Z) (D := D) (ν := ν)
        (env := E ++ [y₃] ++ [P3 + 2 ^ CO1 * y₃])
        (m := 2 ^ (cwO - CO2)) (tb := sr2lvkdpxTW wm + (sr2lvkdpxSgT wm + tF + 15) + 15)
        (fun y₄ => fac j cwF cwO sF (sr2lvkdpeSg cwO kO (P3 + 2 ^ CO1 * y₃) (P4 + 2 ^ CO2 * y₄)))
        (sr2lvkdpx_cnt_G (lw := n + 11) (lC := n + 18) (w := cwO) (C := CO2) (by simp [hE]) (by simp [hE])
          (by sr2lo; exact hcwO) (by sr2lo; exact hCO2) hwO (by omega) hW1)
        (by have := hle (2 ^ (cwO - CO2) + 1) (by omega); push_cast at this; exact this)
        (fun y₄ hy₄ => by
          have hb2 : P4 + 2 ^ CO2 * y₄ < 2 ^ cwO := sr2lvkdpx_win_lt hP4l hCO2w hy₄
          have w2 := sr2lvkdpx_win_G (W := W) (S := S) (Z := Z) (D := D) (ν := ν)
            (env := E ++ [y₃] ++ [P3 + 2 ^ CO1 * y₃] ++ [y₄]) (lFp := n + 22) (lC := n + 18)
            (ly := n + 30) (P := P4) (C := CO2) (y := y₄) (by simp [hE]) (by simp [hE]) (by simp [hE]) (by sr2lo; exact hP4)
            (by sr2lo; exact hCO2) (sr2lvkdpx_getD_last (by simp [hE]) _) (by omega) (by omega) hW1
          have sg := sr2lvkdpx_sg_G (W := W) (S := S) (PB := Z) (D := D) (ν := ν)
            (env := E ++ [y₃] ++ [P3 + 2 ^ CO1 * y₃] ++ [y₄] ++ [P4 + 2 ^ CO2 * y₄])
            (L := n + 32) (lw := n + 11) (lk := n + 12) (la := n + 29) (lb := n + 31)
            (w := cwO) (k := kO) (a := P3 + 2 ^ CO1 * y₃) (b := P4 + 2 ^ CO2 * y₄) (by simp [hE]) (by omega) (by omega) (by omega) (by omega) (by sr2lo; exact hcwO)
            (by sr2lo; exact hkO) (by sr2lo; exact sr2lvkdpx_getD_last (by simp [hE]) _)
            (sr2lvkdpx_getD_last (by simp [hE]) _) hkOw hb1 hb2 hWb
          have fc := hfac (E ++ [y₃] ++ [P3 + 2 ^ CO1 * y₃] ++ [y₄] ++ [P4 + 2 ^ CO2 * y₄] ++
              [sr2lvkdpeSg cwO kO (P3 + 2 ^ CO1 * y₃) (P4 + 2 ^ CO2 * y₄)]) (by simp [hE])
            (by sr2lo; exact hj) (by sr2lo; exact hcwF) (by sr2lo; exact hcwO) (by sr2lo; exact hsF)
            _ (sr2lvkdpx_getD_last (by simp [hE]) _) (sr2lvkdpx_sg_le hkOw _ _)
          exact (Sr2lnkrexG.lett w2 (Sr2lnkrexG.lett sg fc)).mono (by omega))
        (hle _ (by
          have := sr2lvkdpx_sum_le (m := 2 ^ (cwO - CO2)) (M := 2 ^ (Kf * (cwF + cwO)))
            (f := fun y₄ => fac j cwF cwO sF (sr2lvkdpeSg cwO kO (P3 + 2 ^ CO1 * y₃)
              (P4 + 2 ^ CO2 * y₄))) fun y₄ _ => hfacB _ (sr2lvkdpx_sg_le hkOw _ _)
          have := Nat.mul_le_mul_right (2 ^ (cwO - CO1)) (show 1 ≤ 2 ^ (cwO - CO1) from Nat.one_le_two_pow)
          nlinarith))
      refine (Sr2lnkrexG.lett w1 hs2).mono ?_
      unfold sr2lvkdpxT4
      have := Nat.mul_le_mul_right (sr2lvkdpxTW wm + (sr2lvkdpxSgT wm + tF + 15) + 15 + 50) hm2
      omega)
    (hle _ (by
      have hin : ∀ y₃ < 2 ^ (cwO - CO1), ∑ y₄ ∈ range (2 ^ (cwO - CO2)),
          fac j cwF cwO sF (sr2lvkdpeSg cwO kO (P3 + 2 ^ CO1 * y₃) (P4 + 2 ^ CO2 * y₄)) ≤
          2 ^ (cwO - CO2) * 2 ^ (Kf * (cwF + cwO)) := fun y₃ _ =>
        sr2lvkdpx_sum_le fun y₄ _ => hfacB _ (sr2lvkdpx_sg_le hkOw _ _)
      have := sr2lvkdpx_sum_le hin
      nlinarith))
  refine hs.mono ?_
  unfold sr2lvkdpxT3
  have := Nat.mul_le_mul_right (sr2lvkdpxTW wm + sr2lvkdpxT4 wm tF + 15 + 50) hm1
  omega

/-! ## 7. The four sums -/

/-- Time of the inner `F` sum. -/
def sr2lvkdpxT2 (wm tF : ℕ) : ℕ :=
  10 + sr2lvkdpxTC wm + 30 +
    2 ^ wm * (sr2lvkdpxTW wm + (sr2lvkdpxSgT wm + sr2lvkdpxT3 wm tF + 15) + 15 + 50)

/-- Time of the four sums. -/
def sr2lvkdpxT1 (wm tF : ℕ) : ℕ :=
  10 + sr2lvkdpxTC wm + 30 + 2 ^ wm * (sr2lvkdpxTW wm + sr2lvkdpxT2 wm tF + 15 + 50)

theorem sr2lvkdpx_counts_le {cwF cwO CF1 CF2 CO1 CO2 Kf : ℕ} :
    2 ^ (cwF - CF1) * (2 ^ (cwF - CF2) * (2 ^ (cwO - CO1) * (2 ^ (cwO - CO2) *
      2 ^ (Kf * (cwF + cwO))))) ≤ 2 ^ ((Kf + 2) * (cwF + cwO)) := by
  simp only [← pow_add]
  refine sr2lvkdpx_pow_mono ?_
  have : (Kf + 2) * (cwF + cwO) = Kf * (cwF + cwO) + 2 * cwF + 2 * cwO := by ring
  omega

/-- **The unit sum is bounded.** -/
theorem sr2lvkdpx_us_le {fac : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {j cwF kF cwO kO CF1 CF2 CO1 CO2 P1 P2 P3 P4
    Kf : ℕ} (hkF : kF ≤ cwF) (hkO : kO ≤ cwO)
    (hfacB : ∀ sF sO, sF ≤ cwF → sO ≤ cwO → fac j cwF cwO sF sO ≤ 2 ^ (Kf * (cwF + cwO))) :
    sr2lvkdpxUS fac j cwF kF cwO kO CF1 CF2 CO1 CO2 P1 P2 P3 P4 ≤ 2 ^ ((Kf + 2) * (cwF + cwO)) := by
  refine le_trans ?_ (@sr2lvkdpx_counts_le cwF cwO CF1 CF2 CO1 CO2 Kf)
  unfold sr2lvkdpxUS
  refine sr2lvkdpx_sum_le fun y₁ _ => sr2lvkdpx_sum_le fun y₂ _ =>
    sr2lvkdpx_sum_le fun y₃ _ => sr2lvkdpx_sum_le fun y₄ _ => hfacB _ _ ?_ ?_
  · exact sr2lvkdpx_sg_le hkF _ _
  · exact sr2lvkdpx_sg_le hkO _ _

set_option maxHeartbeats 4000000 in
theorem sr2lvkdpx_y_G {facE : Sr2lvkdpxFacE} {fac : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {E : List ℕ}
    {n j cwF kF cwO kO CF1 CF2 CO1 CO2 P1 P2 P3 P4 wm Kf tF : ℕ}
    (hE : E.length = n + 23) (hj : E.getD n 0 = j) (hcwF : E.getD (n + 9) 0 = cwF)
    (hkF : E.getD (n + 10) 0 = kF) (hcwO : E.getD (n + 11) 0 = cwO)
    (hkO : E.getD (n + 12) 0 = kO) (hCF1 : E.getD (n + 15) 0 = CF1)
    (hCF2 : E.getD (n + 16) 0 = CF2) (hCO1 : E.getD (n + 17) 0 = CO1)
    (hCO2 : E.getD (n + 18) 0 = CO2) (hP1 : E.getD (n + 19) 0 = P1)
    (hP2 : E.getD (n + 20) 0 = P2) (hP3 : E.getD (n + 21) 0 = P3) (hP4 : E.getD (n + 22) 0 = P4)
    (hkFw : kF ≤ cwF) (hkOw : kO ≤ cwO) (hCF1w : CF1 ≤ cwF) (hCF2w : CF2 ≤ cwF)
    (hCO1w : CO1 ≤ cwO) (hCO2w : CO2 ≤ cwO) (hP1l : P1 < 2 ^ CF1) (hP2l : P2 < 2 ^ CF2)
    (hP3l : P3 < 2 ^ CO1) (hP4l : P4 < 2 ^ CO2) (hwF : cwF ≤ wm) (hwO : cwO ≤ wm)
    (hfac : ∀ E' : List ℕ, E'.length = n + 33 → E'.getD n 0 = j → E'.getD (n + 9) 0 = cwF →
      E'.getD (n + 11) 0 = cwO → ∀ sF sO, E'.getD (n + 27) 0 = sF → E'.getD (n + 32) 0 = sO →
      sF ≤ cwF → sO ≤ cwO →
      Sr2lnkrexG W S Z D ν (facE n (n + 9) (n + 11) (n + 27) (n + 32) (n + 33)) E'
        (fac j cwF cwO sF sO) tF)
    (hfacB : ∀ sF sO, sF ≤ cwF → sO ≤ cwO → fac j cwF cwO sF sO ≤ 2 ^ (Kf * (cwF + cwO)))
    (hWY : (sr2lvkdpxWY Kf wm : ℤ) ≤ W) :
    Sr2lnkrexG W S Z D ν (sr2lvkdpxYE facE n) E
      (sr2lvkdpxUS fac j cwF kF cwO kO CF1 CF2 CO1 CO2 P1 P2 P3 P4) (sr2lvkdpxT1 wm tF) := by
  obtain ⟨hw1, hw2, hw3⟩ := sr2lvkdpx_wy_ge Kf wm
  have hle : ∀ y, y ≤ sr2lvkdpxWY Kf wm → (y : ℤ) ≤ W := fun y hy =>
    le_trans (by exact_mod_cast hy) hWY
  have hW1 : ((2 ^ (wm + 1) + wm + 2 : ℕ) : ℤ) ≤ W := hle _ hw1
  have hWb : (sr2lvkdpxBw cwF : ℤ) ≤ W := hle _ (le_trans (by
    unfold sr2lvkdpxBw
    have := sr2lvkdpx_pow_mono hwF
    have := Nat.mul_le_mul (Nat.mul_le_mul this (show cwF + 2 ≤ wm + 2 by omega))
      (show cwF + 2 ≤ wm + 2 by omega)
    omega) hw2)
  have hpF : 2 ^ cwF ≤ 2 ^ wm := sr2lvkdpx_pow_mono hwF
  have hm1 : 2 ^ (cwF - CF1) ≤ 2 ^ wm := sr2lvkdpx_pow_mono (by omega)
  have hm2 : 2 ^ (cwF - CF2) ≤ 2 ^ wm := sr2lvkdpx_pow_mono (by omega)
  have hsgT := sr2lvkdpx_sgT_mono hwF
  have hbig : 2 ^ ((Kf + 2) * (cwF + cwO)) ≤ sr2lvkdpxWY Kf wm :=
    le_trans (sr2lvkdpx_pow_mono (Nat.mul_le_mul_left _ (by omega))) hw3
  have hc := @sr2lvkdpx_counts_le cwF cwO CF1 CF2 CO1 CO2 Kf
  set M := 2 ^ (Kf * (cwF + cwO)) with hM
  -- bounds of the partial sums
  have b4 : ∀ y₁ y₂ y₃, ∑ y₄ ∈ range (2 ^ (cwO - CO2)),
      fac j cwF cwO (sr2lvkdpeSg cwF kF (P1 + 2 ^ CF1 * y₁) (P2 + 2 ^ CF2 * y₂))
        (sr2lvkdpeSg cwO kO (P3 + 2 ^ CO1 * y₃) (P4 + 2 ^ CO2 * y₄)) ≤ 2 ^ (cwO - CO2) * M :=
    fun y₁ y₂ y₃ => sr2lvkdpx_sum_le fun y₄ _ => hfacB _ _ (sr2lvkdpx_sg_le hkFw _ _)
      (sr2lvkdpx_sg_le hkOw _ _)
  have b3 : ∀ y₁ y₂, ∑ y₃ ∈ range (2 ^ (cwO - CO1)), ∑ y₄ ∈ range (2 ^ (cwO - CO2)),
      fac j cwF cwO (sr2lvkdpeSg cwF kF (P1 + 2 ^ CF1 * y₁) (P2 + 2 ^ CF2 * y₂))
        (sr2lvkdpeSg cwO kO (P3 + 2 ^ CO1 * y₃) (P4 + 2 ^ CO2 * y₄)) ≤
        2 ^ (cwO - CO1) * (2 ^ (cwO - CO2) * M) :=
    fun y₁ y₂ => sr2lvkdpx_sum_le fun y₃ _ => b4 y₁ y₂ y₃
  have b2 : ∀ y₁, ∑ y₂ ∈ range (2 ^ (cwF - CF2)), ∑ y₃ ∈ range (2 ^ (cwO - CO1)),
      ∑ y₄ ∈ range (2 ^ (cwO - CO2)),
      fac j cwF cwO (sr2lvkdpeSg cwF kF (P1 + 2 ^ CF1 * y₁) (P2 + 2 ^ CF2 * y₂))
        (sr2lvkdpeSg cwO kO (P3 + 2 ^ CO1 * y₃) (P4 + 2 ^ CO2 * y₄)) ≤
        2 ^ (cwF - CF2) * (2 ^ (cwO - CO1) * (2 ^ (cwO - CO2) * M)) :=
    fun y₁ => sr2lvkdpx_sum_le fun y₂ _ => b3 y₁ y₂
  have b1 := sr2lvkdpx_sum_le (m := 2 ^ (cwF - CF1)) fun y₁ _ => b2 y₁
  have p1 : 1 ≤ 2 ^ (cwF - CF1) := Nat.one_le_two_pow
  have p2 : 1 ≤ 2 ^ (cwF - CF2) := Nat.one_le_two_pow
  have hs := Sr2lnkrexG.sum (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (env := E)
    (m := 2 ^ (cwF - CF1)) (tb := sr2lvkdpxTW wm + sr2lvkdpxT2 wm tF + 15)
    (fun y₁ => ∑ y₂ ∈ range (2 ^ (cwF - CF2)), ∑ y₃ ∈ range (2 ^ (cwO - CO1)),
      ∑ y₄ ∈ range (2 ^ (cwO - CO2)),
      fac j cwF cwO (sr2lvkdpeSg cwF kF (P1 + 2 ^ CF1 * y₁) (P2 + 2 ^ CF2 * y₂))
        (sr2lvkdpeSg cwO kO (P3 + 2 ^ CO1 * y₃) (P4 + 2 ^ CO2 * y₄)))
    (sr2lvkdpx_cnt_G (lw := n + 9) (lC := n + 15) (w := cwF) (C := CF1) (by omega) (by omega)
      hcwF hCF1 hwF (by omega) hW1)
    (by have := hle (2 ^ (cwF - CF1) + 1) (by omega); push_cast at this; exact this)
    (fun y₁ hy₁ => by
      have ha1 : P1 + 2 ^ CF1 * y₁ < 2 ^ cwF := sr2lvkdpx_win_lt hP1l hCF1w hy₁
      have w1 := sr2lvkdpx_win_G (W := W) (S := S) (Z := Z) (D := D) (ν := ν)
        (env := E ++ [y₁]) (lFp := n + 19) (lC := n + 15) (ly := n + 23) (P := P1) (C := CF1)
        (y := y₁) (by simp [hE]) (by simp [hE]) (by simp [hE]) (by sr2lo; exact hP1)
        (by sr2lo; exact hCF1) (sr2lvkdpx_getD_last (by simp [hE]) _) (by omega) (by omega) hW1
      have hs2 := Sr2lnkrexG.sum (W := W) (S := S) (PB := Z) (D := D) (ν := ν)
        (env := E ++ [y₁] ++ [P1 + 2 ^ CF1 * y₁])
        (m := 2 ^ (cwF - CF2)) (tb := sr2lvkdpxTW wm + (sr2lvkdpxSgT wm + sr2lvkdpxT3 wm tF + 15) + 15)
        (fun y₂ => ∑ y₃ ∈ range (2 ^ (cwO - CO1)), ∑ y₄ ∈ range (2 ^ (cwO - CO2)),
          fac j cwF cwO (sr2lvkdpeSg cwF kF (P1 + 2 ^ CF1 * y₁) (P2 + 2 ^ CF2 * y₂))
            (sr2lvkdpeSg cwO kO (P3 + 2 ^ CO1 * y₃) (P4 + 2 ^ CO2 * y₄)))
        (sr2lvkdpx_cnt_G (lw := n + 9) (lC := n + 16) (w := cwF) (C := CF2) (by simp [hE])
          (by simp [hE]) (by sr2lo; exact hcwF) (by sr2lo; exact hCF2) hwF (by omega) hW1)
        (by have := hle (2 ^ (cwF - CF2) + 1) (by omega); push_cast at this; exact this)
        (fun y₂ hy₂ => by
          have ha2 : P2 + 2 ^ CF2 * y₂ < 2 ^ cwF := sr2lvkdpx_win_lt hP2l hCF2w hy₂
          have w2 := sr2lvkdpx_win_G (W := W) (S := S) (Z := Z) (D := D) (ν := ν)
            (env := E ++ [y₁] ++ [P1 + 2 ^ CF1 * y₁] ++ [y₂]) (lFp := n + 20) (lC := n + 16)
            (ly := n + 25) (P := P2) (C := CF2) (y := y₂) (by simp [hE]) (by simp [hE])
            (by simp [hE]) (by sr2lo; exact hP2) (by sr2lo; exact hCF2)
            (sr2lvkdpx_getD_last (by simp [hE]) _) (by omega) (by omega) hW1
          have sg := sr2lvkdpx_sg_G (W := W) (S := S) (PB := Z) (D := D) (ν := ν)
            (env := E ++ [y₁] ++ [P1 + 2 ^ CF1 * y₁] ++ [y₂] ++ [P2 + 2 ^ CF2 * y₂])
            (L := n + 27) (lw := n + 9) (lk := n + 10) (la := n + 24) (lb := n + 26)
            (w := cwF) (k := kF) (a := P1 + 2 ^ CF1 * y₁) (b := P2 + 2 ^ CF2 * y₂) (by simp [hE])
            (by omega) (by omega) (by omega) (by omega) (by sr2lo; exact hcwF)
            (by sr2lo; exact hkF) (by sr2lo; exact sr2lvkdpx_getD_last (by simp [hE]) _)
            (sr2lvkdpx_getD_last (by simp [hE]) _) hkFw ha1 ha2 hWb
          have hsF := sr2lvkdpx_sg_le hkFw (P1 + 2 ^ CF1 * y₁) (P2 + 2 ^ CF2 * y₂)
          have y34 := sr2lvkdpx_y34_G (W := W) (S := S) (Z := Z) (D := D) (ν := ν) (facE := facE)
            (fac := fac) (n := n) (j := j) (cwF := cwF) (cwO := cwO) (kO := kO) (CO1 := CO1)
            (CO2 := CO2) (P3 := P3) (P4 := P4) (Kf := Kf) (tF := tF) (wm := wm)
            (sF := sr2lvkdpeSg cwF kF (P1 + 2 ^ CF1 * y₁) (P2 + 2 ^ CF2 * y₂))
            (E := E ++ [y₁] ++ [P1 + 2 ^ CF1 * y₁] ++ [y₂] ++ [P2 + 2 ^ CF2 * y₂] ++
              [sr2lvkdpeSg cwF kF (P1 + 2 ^ CF1 * y₁) (P2 + 2 ^ CF2 * y₂)])
            (by simp [hE]) (by sr2lo; exact hj) (by sr2lo; exact hcwF) (by sr2lo; exact hcwO)
            (by sr2lo; exact hkO) (by sr2lo; exact hCO1) (by sr2lo; exact hCO2)
            (by sr2lo; exact hP3) (by sr2lo; exact hP4) (sr2lvkdpx_getD_last (by simp [hE]) _)
            hkOw hCO1w hCO2w hP3l hP4l hwF hwO
            (fun E' h1 h2 h3 h4 h5 sO h6 h7 => hfac E' h1 h2 h3 h4 _ sO h5 h6 hsF h7)
            (fun sO h => hfacB _ sO hsF h) hWY
          exact (Sr2lnkrexG.lett w2 (Sr2lnkrexG.lett sg y34)).mono (by omega))
        (hle _ (by
          have := b2 y₁
          have := Nat.mul_le_mul_right (2 ^ (cwF - CF2) * (2 ^ (cwO - CO1) * (2 ^ (cwO - CO2) * M))) p1
          omega))
      refine (Sr2lnkrexG.lett w1 hs2).mono ?_
      unfold sr2lvkdpxT2
      have := Nat.mul_le_mul_right
        (sr2lvkdpxTW wm + (sr2lvkdpxSgT wm + sr2lvkdpxT3 wm tF + 15) + 15 + 50) hm2
      omega)
    (hle _ (by omega))
  refine hs.mono ?_
  unfold sr2lvkdpxT1
  have := Nat.mul_le_mul_right (sr2lvkdpxTW wm + sr2lvkdpxT2 wm tF + 15 + 50) hm1
  omega

/-! ## 8. Cell widths and offsets -/

theorem sr2lvkdpx_divs_le {a b m : ℕ} (h : a / b ≤ m) : srDivNatSteps a b ≤ 30 * m + 35 := by
  unfold srDivNatSteps; omega

theorem sr2lvkdpx_cdiv_le {c a C : ℕ} (hc : c ≤ C) (hC : 1 ≤ C) : c * a / C ≤ a :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm C a, Nat.mul_comm c a]; exact Nat.mul_le_mul_left _ hc)

/-- `c a / C` (`c` at `lc`, `a` at `la`, `C` at `lC`). -/
theorem sr2lvkdpx_cd_G {env : List ℕ} {la lC lc a C c Bt : ℕ} (hla : la < env.length)
    (hlC : lC < env.length) (hlc : lc < env.length) (ha : env.getD la 0 = a)
    (hCv : env.getD lC 0 = C) (hcv : env.getD lc 0 = c) (hC : 1 ≤ C) (hc : c ≤ C) (haB : a ≤ Bt)
    (hW : (((C + 1) * (Bt + 1) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S Z D ν (.div (.mul (.v lc) (.v la)) (.v lC)) env (c * a / C) (125 + 30 * Bt) := by
  have hcB : c * a ≤ C * Bt := Nat.mul_le_mul hc haB
  have hle : ∀ y, y ≤ (C + 1) * (Bt + 1) → (y : ℤ) ≤ W := fun y hy =>
    le_trans (by exact_mod_cast hy) hW
  have e : (C + 1) * (Bt + 1) = C * Bt + C + Bt + 1 := by ring
  have va := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) hla ha (hle a (by omega))
  have vC := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) hlC hCv (hle C (by omega))
  have vc := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) hlc hcv (hle c (by omega))
  have m := Sr2lnkrexG.mul vc va (hle _ (by omega))
  have d := Sr2lnkrexG.div m vC hC (hle _ (by omega))
  refine d.mono ?_
  have := sr2lvkdpx_divs_le (sr2lvkdpx_cdiv_le (a := a) hc hC)
  omega

/-- `sr2lvkdPart a C c`. -/
theorem sr2lvkdpx_pt_G {env : List ℕ} {la lC lc a C c Bt : ℕ} (hla : la < env.length)
    (hlC : lC < env.length) (hlc : lc < env.length) (ha : env.getD la 0 = a)
    (hCv : env.getD lC 0 = C) (hcv : env.getD lc 0 = c) (hC : 1 ≤ C) (hc : c < C) (haB : a ≤ Bt)
    (hW : (((C + 1) * (Bt + 1) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S Z D ν (sr2lvkdpxPt la lC lc) env (sr2lvkdPart a C c) (307 + 60 * Bt) := by
  have hcB : (c + 1) * a ≤ C * Bt := Nat.mul_le_mul hc haB
  have hle : ∀ y, y ≤ (C + 1) * (Bt + 1) → (y : ℤ) ≤ W := fun y hy =>
    le_trans (by exact_mod_cast hy) hW
  have e : (C + 1) * (Bt + 1) = C * Bt + C + Bt + 1 := by ring
  have va := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) hla ha (hle a (by omega))
  have vC := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) hlC hCv (hle C (by omega))
  have vc := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) hlc hcv (hle c (by omega))
  have c1 := Sr2lnkrexG.add vc (Sr2lnkrexG.c (W := W) (S := S) (PB := Z) (D := D) (ν := ν)
    (env := env) (n := 1) (hle 1 (by omega))) (hle _ (by omega))
  have m := Sr2lnkrexG.mul c1 va (hle _ (by omega))
  have d := Sr2lnkrexG.div m vC hC (hle _ (by omega))
  have d2 := sr2lvkdpx_cd_G (W := W) (S := S) (Z := Z) (D := D) (ν := ν) hla hlC hlc ha hCv hcv
    hC hc.le haB hW
  have := Sr2lnkrexG.sub d d2
  refine this.mono ?_
  have := sr2lvkdpx_divs_le (sr2lvkdpx_cdiv_le (a := a) (show c + 1 ≤ C by omega) hC)
  omega

theorem sr2lvkdpx_part_le {a C c : ℕ} (hc : c < C) : sr2lvkdPart a C c ≤ a := by
  unfold sr2lvkdPart
  exact (Nat.sub_le _ _).trans (sr2lvkdpx_cdiv_le (show c + 1 ≤ C by omega) (by omega))

theorem sr2lvkdpx_min_G {env : List ℕ} {la lr lx a r x : ℕ} (hla : la < env.length)
    (hlr : lr < env.length) (hlx : lx < env.length) (ha : env.getD la 0 = a)
    (hr : env.getD lr 0 = r) (hx : env.getD lx 0 = x) (haW : (a : ℤ) ≤ W) (hrW : (r : ℤ) ≤ W)
    (hxW : (x : ℤ) ≤ W) :
    Sr2lnkrexG W S Z D ν (sr2lvkdpxMinE (.v la) (.sub (.v lr) (.v lx))) env (min a (r - x)) 141 := by
  have va := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) hla ha haW
  have vr := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) hlr hr hrW
  have vx := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) hlx hx hxW
  have sb := Sr2lnkrexG.sub vr vx
  have := Sr2lnkrexG.lt va sb (fun _ => va) (fun _ => sb)
  rw [sr2lvkdpx_min_eq] at this
  exact this.mono (by omega)

/-! ## 9. One unit -/

/-- The time of a unit. -/
def sr2lvkdpxTU (Bt wm tF : ℕ) : ℕ := 3500 + 500 * Bt + 4 * sr2lvkdpxTFp wm + sr2lvkdpxT1 wm tF

/-- The facts on the unit factor builder. -/
def Sr2lvkdpxFacOk (W : ℤ) (S Z D : ℕ) (ν : ℕ → ℤ) (nb : ℕ) (facE : Sr2lvkdpxFacE)
    (fac : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (n wm Kf tF : ℕ) : Prop :=
  (∀ (E' : List ℕ) (j cwF cwO sF sO : ℕ), E'.length = n + 33 → E'.getD n 0 = j →
    E'.getD (n + 9) 0 = cwF → E'.getD (n + 11) 0 = cwO → E'.getD (n + 27) 0 = sF →
    E'.getD (n + 32) 0 = sO → j < nb → sF ≤ cwF → sO ≤ cwO → cwF ≤ wm → cwO ≤ wm →
    Sr2lnkrexG W S Z D ν (facE n (n + 9) (n + 11) (n + 27) (n + 32) (n + 33)) E'
      (fac j cwF cwO sF sO) tF) ∧
  (∀ j cwF cwO sF sO, j < nb → sF ≤ cwF → sO ≤ cwO → fac j cwF cwO sF sO ≤ 2 ^ (Kf * (cwF + cwO)))

/-- The digit facts of a tag: `ν (B + i) = d i < 2` for `i < R`, read outside the block. -/
def Sr2lvkdpxDig (S Z D : ℕ) (ν : ℕ → ℤ) (B R : ℕ) (d : ℕ → ℕ) : Prop :=
  ∀ i < R, ν (B + i) = d i ∧ d i < 2 ∧ sr2lvkdpxOut S Z D (B + i)

set_option maxHeartbeats 8000000 in
theorem sr2lvkdpx_u_G {nb : ℕ} {lv : Sr2lvkdpxLv} {facE : Sr2lvkdpxFacE}
    {fac : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {fld : ℕ → ℕ → ℕ} {E : List ℕ}
    {n j C c NF R1 R2 B1 B2 Bt wm Kf tF : ℕ} {d1 d2 : ℕ → ℕ}
    (hE : E.length = n + 9) (hj : E.getD n 0 = j) (hCv : E.getD (n + 1) 0 = C)
    (hf : ∀ k < 6, E.getD (n + 2 + k) 0 = fld k j) (hcv : E.getD (n + 8) 0 = c)
    (hlv : lv.nf < n ∧ lv.r1 < n ∧ lv.b1 < n ∧ lv.r2 < n ∧ lv.b2 < n)
    (hNF : E.getD lv.nf 0 = NF) (hR1 : E.getD lv.r1 0 = R1) (hB1 : E.getD lv.b1 0 = B1)
    (hR2 : E.getD lv.r2 0 = R2) (hB2 : E.getD lv.b2 0 = B2)
    (hC1 : 1 ≤ C) (hc : c < C) (hjn : j < nb)
    (hgF : fld 4 j + fld 0 j + fld 1 j ≤ NF) (hgO : NF + fld 5 j + fld 2 j + fld 3 j ≤ Bt)
    (hR1B : R1 ≤ Bt) (hR2B : R2 ≤ Bt)
    (hwF : sr2lvkdpxCwF fld C j c ≤ wm) (hwO : sr2lvkdpxCwO fld C j c ≤ wm)
    (hd1 : Sr2lvkdpxDig S Z D ν B1 R1 d1) (hd2 : Sr2lvkdpxDig S Z D ν B2 R2 d2)
    (hfac : Sr2lvkdpxFacOk W S Z D ν nb facE fac n wm Kf tF)
    (hWY : (sr2lvkdpxWY Kf wm : ℤ) ≤ W) (hWB : (((C + 1) * (Bt + 1) : ℕ) : ℤ) ≤ W)
    (hSW : (S : ℤ) ≤ W) :
    Sr2lnkrexG W S Z D ν (sr2lvkdpxUE lv facE n) E
      (sr2lvkdpxU fac fld NF C R1 R2 d1 d2 j c) (sr2lvkdpxTU Bt wm tF) := by
  obtain ⟨hlnf, hlr1, hlb1, hlr2, hlb2⟩ := hlv
  obtain ⟨hw1, hw2, hw3⟩ := sr2lvkdpx_wy_ge Kf wm
  have hW1 : ((2 ^ (wm + 1) + wm + 2 : ℕ) : ℤ) ≤ W := le_trans (by exact_mod_cast hw1) hWY
  have hleB : ∀ y, y ≤ (C + 1) * (Bt + 1) → (y : ℤ) ≤ W := fun y hy =>
    le_trans (by exact_mod_cast hy) hWB
  have eB : (C + 1) * (Bt + 1) = C * Bt + C + Bt + 1 := by ring
  have f0 := hf 0 (by omega); have f1 := hf 1 (by omega); have f2 := hf 2 (by omega)
  have f3 := hf 3 (by omega); have f4 := hf 4 (by omega); have f5 := hf 5 (by omega)
  simp only [Nat.add_zero] at f0
  have pFm := sr2lvkdpx_part_le (a := fld 0 j) hc
  have pFf := sr2lvkdpx_part_le (a := fld 1 j) hc
  have pOm := sr2lvkdpx_part_le (a := fld 2 j) hc
  have pOf := sr2lvkdpx_part_le (a := fld 3 j) hc
  have qFm := sr2lvkdpx_cdiv_le (a := fld 0 j) hc.le hC1
  have qFf := sr2lvkdpx_cdiv_le (a := fld 1 j) hc.le hC1
  have qOm := sr2lvkdpx_cdiv_le (a := fld 2 j) hc.le hC1
  have qOf := sr2lvkdpx_cdiv_le (a := fld 3 j) hc.le hC1
  -- the window ends: `x + cw ≤ part end`
  have hxF : sr2lvkdpxXF fld C j c + sr2lvkdpxCwF fld C j c ≤ NF := by
    unfold sr2lvkdpxXF sr2lvkdpxCwF sr2lvkdPart
    have := sr2lvkdpx_cdiv_le (a := fld 0 j) (show c + 1 ≤ C by omega) hC1
    have := sr2lvkdpx_cdiv_le (a := fld 1 j) (show c + 1 ≤ C by omega) hC1
    have := Nat.div_le_div_right (c := C) (Nat.mul_le_mul_right (fld 0 j) (Nat.le_succ c))
    have := Nat.div_le_div_right (c := C) (Nat.mul_le_mul_right (fld 1 j) (Nat.le_succ c))
    omega
  have hxO : sr2lvkdpxXO fld NF C j c + sr2lvkdpxCwO fld C j c ≤ Bt := by
    unfold sr2lvkdpxXO sr2lvkdpxCwO sr2lvkdPart
    have := sr2lvkdpx_cdiv_le (a := fld 2 j) (show c + 1 ≤ C by omega) hC1
    have := sr2lvkdpx_cdiv_le (a := fld 3 j) (show c + 1 ≤ C by omega) hC1
    have := Nat.div_le_div_right (c := C) (Nat.mul_le_mul_right (fld 2 j) (Nat.le_succ c))
    have := Nat.div_le_div_right (c := C) (Nat.mul_le_mul_right (fld 3 j) (Nat.le_succ c))
    omega
  set cwF := sr2lvkdpxCwF fld C j c with hcwF
  set cwO := sr2lvkdpxCwO fld C j c with hcwO
  set kF := sr2lvkdPart (fld 1 j) C c with hkF
  set kO := sr2lvkdPart (fld 3 j) C c with hkO
  set xF := sr2lvkdpxXF fld C j c with hxFd
  set xO := sr2lvkdpxXO fld NF C j c with hxOd
  set CF1 := min cwF (R1 - xF) with hCF1
  set CF2 := min cwF (R2 - xF) with hCF2
  set CO1 := min cwO (R1 - xO) with hCO1
  set CO2 := min cwO (R2 - xO) with hCO2
  set P1 := sr2lvkdpeFp (fun q => d1 (xF + q)) CF1 with hP1
  set P2 := sr2lvkdpeFp (fun q => d2 (xF + q)) CF2 with hP2
  set P3 := sr2lvkdpeFp (fun q => d1 (xO + q)) CO1 with hP3
  set P4 := sr2lvkdpeFp (fun q => d2 (xO + q)) CO2 with hP4
  have hkFw : kF ≤ cwF := by rw [hkF, hcwF]; unfold sr2lvkdpxCwF; omega
  have hkOw : kO ≤ cwO := by rw [hkO, hcwO]; unfold sr2lvkdpxCwO; omega
  -- the lets
  have g9 : Sr2lnkrexG W S Z D ν
      (.add (sr2lvkdpxPt (n + 2) (n + 1) (n + 8)) (sr2lvkdpxPt (n + 3) (n + 1) (n + 8))) E cwF
      (2 * (307 + 60 * Bt) + 20) := by
    have a := sr2lvkdpx_pt_G (W := W) (S := S) (Z := Z) (D := D) (ν := ν) (Bt := Bt)
      (show n + 2 < E.length by omega) (show n + 1 < E.length by omega)
      (show n + 8 < E.length by omega) f0 hCv hcv hC1 hc (by omega) hWB
    have b := sr2lvkdpx_pt_G (W := W) (S := S) (Z := Z) (D := D) (ν := ν) (Bt := Bt)
      (show n + 3 < E.length by omega) (show n + 1 < E.length by omega)
      (show n + 8 < E.length by omega) f1 hCv hcv hC1 hc (by omega) hWB
    exact (Sr2lnkrexG.add a b (hleB _ (by omega))).mono (by omega)
  have g10 := sr2lvkdpx_pt_G (W := W) (S := S) (Z := Z) (D := D) (ν := ν) (Bt := Bt)
    (env := E ++ [cwF]) (la := n + 3) (lC := n + 1) (lc := n + 8) (a := fld 1 j) (C := C) (c := c) (by simp [hE])
    (by simp [hE]) (by simp [hE]) (by sr2lo; exact f1) (by sr2lo; exact hCv)
    (by sr2lo; exact hcv) hC1 hc (by omega) hWB
  have g11 : Sr2lnkrexG W S Z D ν
      (.add (sr2lvkdpxPt (n + 4) (n + 1) (n + 8)) (sr2lvkdpxPt (n + 5) (n + 1) (n + 8)))
      (E ++ [cwF] ++ [kF]) cwO (2 * (307 + 60 * Bt) + 20) := by
    have a := sr2lvkdpx_pt_G (W := W) (S := S) (Z := Z) (D := D) (ν := ν) (Bt := Bt)
      (env := E ++ [cwF] ++ [kF]) (la := n + 4) (lC := n + 1) (lc := n + 8) (a := fld 2 j) (C := C) (c := c) (by simp [hE])
      (by simp [hE]) (by simp [hE]) (by sr2lo; exact f2) (by sr2lo; exact hCv)
      (by sr2lo; exact hcv) hC1 hc (by omega) hWB
    have b := sr2lvkdpx_pt_G (W := W) (S := S) (Z := Z) (D := D) (ν := ν) (Bt := Bt)
      (env := E ++ [cwF] ++ [kF]) (la := n + 5) (lC := n + 1) (lc := n + 8) (a := fld 3 j) (C := C) (c := c) (by simp [hE])
      (by simp [hE]) (by simp [hE]) (by sr2lo; exact f3) (by sr2lo; exact hCv)
      (by sr2lo; exact hcv) hC1 hc (by omega) hWB
    exact (Sr2lnkrexG.add a b (hleB _ (by omega))).mono (by omega)
  have g12 := sr2lvkdpx_pt_G (W := W) (S := S) (Z := Z) (D := D) (ν := ν) (Bt := Bt)
    (env := E ++ [cwF] ++ [kF] ++ [cwO]) (la := n + 5) (lC := n + 1) (lc := n + 8) (a := fld 3 j) (C := C) (c := c)
    (by simp [hE]) (by simp [hE]) (by simp [hE]) (by sr2lo; exact f3) (by sr2lo; exact hCv)
    (by sr2lo; exact hcv) hC1 hc (by omega) hWB
  have g13 : Sr2lnkrexG W S Z D ν (.add (.v (n + 6)) (.add (.div (.mul (.v (n + 8)) (.v (n + 2)))
      (.v (n + 1))) (.div (.mul (.v (n + 8)) (.v (n + 3))) (.v (n + 1)))))
      (E ++ [cwF] ++ [kF] ++ [cwO] ++ [kO]) xF (305 + 60 * Bt) := by
    have a := sr2lvkdpx_cd_G (W := W) (S := S) (Z := Z) (D := D) (ν := ν) (Bt := Bt)
      (env := E ++ [cwF] ++ [kF] ++ [cwO] ++ [kO]) (la := n + 2) (lC := n + 1) (lc := n + 8) (a := fld 0 j) (C := C) (c := c)
      (by simp [hE]) (by simp [hE]) (by simp [hE]) (by sr2lo; exact f0) (by sr2lo; exact hCv)
      (by sr2lo; exact hcv) hC1 hc.le (by omega) hWB
    have b := sr2lvkdpx_cd_G (W := W) (S := S) (Z := Z) (D := D) (ν := ν) (Bt := Bt)
      (env := E ++ [cwF] ++ [kF] ++ [cwO] ++ [kO]) (la := n + 3) (lC := n + 1) (lc := n + 8) (a := fld 1 j) (C := C) (c := c)
      (by simp [hE]) (by simp [hE]) (by simp [hE]) (by sr2lo; exact f1) (by sr2lo; exact hCv)
      (by sr2lo; exact hcv) hC1 hc.le (by omega) hWB
    have v6 := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν)
      (env := E ++ [cwF] ++ [kF] ++ [cwO] ++ [kO]) (k := n + 6) (x := fld 4 j) (by simp [hE])
      (by sr2lo; exact f4) (hleB _ (by omega))
    have := Sr2lnkrexG.add v6 (Sr2lnkrexG.add a b (hleB _ (by omega))) (hleB _ (by omega))
    exact this.mono (by omega)
  have g14 : Sr2lnkrexG W S Z D ν (.add (.v lv.nf) (.add (.v (n + 7)) (.add (.div (.mul (.v (n + 8))
      (.v (n + 4))) (.v (n + 1))) (.div (.mul (.v (n + 8)) (.v (n + 5))) (.v (n + 1))))))
      (E ++ [cwF] ++ [kF] ++ [cwO] ++ [kO] ++ [xF]) xO (340 + 60 * Bt) := by
    have a := sr2lvkdpx_cd_G (W := W) (S := S) (Z := Z) (D := D) (ν := ν) (Bt := Bt)
      (env := E ++ [cwF] ++ [kF] ++ [cwO] ++ [kO] ++ [xF]) (la := n + 4) (lC := n + 1)
      (lc := n + 8) (a := fld 2 j) (C := C) (c := c) (by simp [hE]) (by simp [hE]) (by simp [hE]) (by sr2lo; exact f2)
      (by sr2lo; exact hCv) (by sr2lo; exact hcv) hC1 hc.le (by omega) hWB
    have b := sr2lvkdpx_cd_G (W := W) (S := S) (Z := Z) (D := D) (ν := ν) (Bt := Bt)
      (env := E ++ [cwF] ++ [kF] ++ [cwO] ++ [kO] ++ [xF]) (la := n + 5) (lC := n + 1)
      (lc := n + 8) (a := fld 3 j) (C := C) (c := c) (by simp [hE]) (by simp [hE]) (by simp [hE]) (by sr2lo; exact f3)
      (by sr2lo; exact hCv) (by sr2lo; exact hcv) hC1 hc.le (by omega) hWB
    have v7 := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν)
      (env := E ++ [cwF] ++ [kF] ++ [cwO] ++ [kO] ++ [xF]) (k := n + 7) (x := fld 5 j) (by simp [hE])
      (by sr2lo; exact f5) (hleB _ (by omega))
    have vN := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν)
      (env := E ++ [cwF] ++ [kF] ++ [cwO] ++ [kO] ++ [xF]) (k := lv.nf) (x := NF) (by simp [hE]; omega)
      (by sr2lo; exact hNF) (hleB _ (by omega))
    have := Sr2lnkrexG.add vN (Sr2lnkrexG.add v7 (Sr2lnkrexG.add a b (hleB _ (by omega)))
      (hleB _ (by omega))) (hleB _ (by omega))
    exact this.mono (by omega)
  have hcwB : cwF ≤ Bt := by omega
  have hcwOB : cwO ≤ Bt := by omega
  have hxFB : xF ≤ Bt := by omega
  have hxOB : xO ≤ Bt := by omega
  have g15 := sr2lvkdpx_min_G (W := W) (S := S) (Z := Z) (D := D) (ν := ν)
    (env := E ++ [cwF] ++ [kF] ++ [cwO] ++ [kO] ++ [xF] ++ [xO]) (la := n + 9) (lr := lv.r1)
    (lx := n + 13) (a := cwF) (r := R1) (x := xF) (by simp [hE]) (by simp [hE]; omega)
    (by simp [hE]) (by sr2lo; exact sr2lvkdpx_getD_last (by simp [hE]) _) (by sr2lo; exact hR1)
    (by sr2lo; exact sr2lvkdpx_getD_last (by simp [hE]) _) (hleB _ (by omega)) (hleB _ (by omega))
    (hleB _ (by omega))
  have g16 := sr2lvkdpx_min_G (W := W) (S := S) (Z := Z) (D := D) (ν := ν)
    (env := E ++ [cwF] ++ [kF] ++ [cwO] ++ [kO] ++ [xF] ++ [xO] ++ [CF1]) (la := n + 9)
    (lr := lv.r2) (lx := n + 13) (a := cwF) (r := R2) (x := xF) (by simp [hE])
    (by simp [hE]; omega) (by simp [hE]) (by sr2lo; exact sr2lvkdpx_getD_last (by simp [hE]) _)
    (by sr2lo; exact hR2) (by sr2lo; exact sr2lvkdpx_getD_last (by simp [hE]) _)
    (hleB _ (by omega)) (hleB _ (by omega)) (hleB _ (by omega))
  have g17 := sr2lvkdpx_min_G (W := W) (S := S) (Z := Z) (D := D) (ν := ν)
    (env := E ++ [cwF] ++ [kF] ++ [cwO] ++ [kO] ++ [xF] ++ [xO] ++ [CF1] ++ [CF2]) (la := n + 11)
    (lr := lv.r1) (lx := n + 14) (a := cwO) (r := R1) (x := xO) (by simp [hE])
    (by simp [hE]; omega) (by simp [hE]) (by sr2lo; exact sr2lvkdpx_getD_last (by simp [hE]) _)
    (by sr2lo; exact hR1) (by sr2lo; exact sr2lvkdpx_getD_last (by simp [hE]) _)
    (hleB _ (by omega)) (hleB _ (by omega)) (hleB _ (by omega))
  have g18 := sr2lvkdpx_min_G (W := W) (S := S) (Z := Z) (D := D) (ν := ν)
    (env := E ++ [cwF] ++ [kF] ++ [cwO] ++ [kO] ++ [xF] ++ [xO] ++ [CF1] ++ [CF2] ++ [CO1])
    (la := n + 11) (lr := lv.r2) (lx := n + 14) (a := cwO) (r := R2) (x := xO) (by simp [hE])
    (by simp [hE]; omega) (by simp [hE]) (by sr2lo; exact sr2lvkdpx_getD_last (by simp [hE]) _)
    (by sr2lo; exact hR2) (by sr2lo; exact sr2lvkdpx_getD_last (by simp [hE]) _)
    (hleB _ (by omega)) (hleB _ (by omega)) (hleB _ (by omega))
  have hCF1w : CF1 ≤ cwF := min_le_left _ _
  have hCF2w : CF2 ≤ cwF := min_le_left _ _
  have hCO1w : CO1 ≤ cwO := min_le_left _ _
  have hCO2w : CO2 ≤ cwO := min_le_left _ _
  have hCF1r : CF1 ≤ R1 - xF := min_le_right _ _
  have hCF2r : CF2 ≤ R2 - xF := min_le_right _ _
  have hCO1r : CO1 ≤ R1 - xO := min_le_right _ _
  have hCO2r : CO2 ≤ R2 - xO := min_le_right _ _
  have g19 := sr2lvkdpx_fp_G (W := W) (S := S) (Z := Z) (D := D) (ν := ν)
    (env := E ++ [cwF] ++ [kF] ++ [cwO] ++ [kO] ++ [xF] ++ [xO] ++ [CF1] ++ [CF2] ++ [CO1] ++
      [CO2]) (n := n + 19) (lB := lv.b1) (lx := n + 13) (lC := n + 15) (B := B1) (x := xF)
    (C := CF1) (d := d1) (wm := wm) (by simp [hE]) (by omega) (by omega) (by omega)
    (by sr2lo; exact hB1) (by sr2lo; exact sr2lvkdpx_getD_last (by simp [hE]) _)
    (by sr2lo; exact sr2lvkdpx_getD_last (by simp [hE]) _)
    (fun q hq => by have := hd1 (xF + q) (by omega); simpa [Nat.add_assoc] using this)
    (by omega) hSW hW1
  have g20 := sr2lvkdpx_fp_G (W := W) (S := S) (Z := Z) (D := D) (ν := ν)
    (env := E ++ [cwF] ++ [kF] ++ [cwO] ++ [kO] ++ [xF] ++ [xO] ++ [CF1] ++ [CF2] ++ [CO1] ++
      [CO2] ++ [P1]) (n := n + 20) (lB := lv.b2) (lx := n + 13) (lC := n + 16) (B := B2) (x := xF)
    (C := CF2) (d := d2) (wm := wm) (by simp [hE]) (by omega) (by omega) (by omega)
    (by sr2lo; exact hB2) (by sr2lo; exact sr2lvkdpx_getD_last (by simp [hE]) _)
    (by sr2lo; exact sr2lvkdpx_getD_last (by simp [hE]) _)
    (fun q hq => by have := hd2 (xF + q) (by omega); simpa [Nat.add_assoc] using this)
    (by omega) hSW hW1
  have g21 := sr2lvkdpx_fp_G (W := W) (S := S) (Z := Z) (D := D) (ν := ν)
    (env := E ++ [cwF] ++ [kF] ++ [cwO] ++ [kO] ++ [xF] ++ [xO] ++ [CF1] ++ [CF2] ++ [CO1] ++
      [CO2] ++ [P1] ++ [P2]) (n := n + 21) (lB := lv.b1) (lx := n + 14) (lC := n + 17) (B := B1)
    (x := xO) (C := CO1) (d := d1) (wm := wm) (by simp [hE]) (by omega) (by omega) (by omega)
    (by sr2lo; exact hB1) (by sr2lo; exact sr2lvkdpx_getD_last (by simp [hE]) _)
    (by sr2lo; exact sr2lvkdpx_getD_last (by simp [hE]) _)
    (fun q hq => by have := hd1 (xO + q) (by omega); simpa [Nat.add_assoc] using this)
    (by omega) hSW hW1
  have g22 := sr2lvkdpx_fp_G (W := W) (S := S) (Z := Z) (D := D) (ν := ν)
    (env := E ++ [cwF] ++ [kF] ++ [cwO] ++ [kO] ++ [xF] ++ [xO] ++ [CF1] ++ [CF2] ++ [CO1] ++
      [CO2] ++ [P1] ++ [P2] ++ [P3]) (n := n + 22) (lB := lv.b2) (lx := n + 14) (lC := n + 18)
    (B := B2) (x := xO) (C := CO2) (d := d2) (wm := wm) (by simp [hE]) (by omega) (by omega)
    (by omega) (by sr2lo; exact hB2) (by sr2lo; exact sr2lvkdpx_getD_last (by simp [hE]) _)
    (by sr2lo; exact sr2lvkdpx_getD_last (by simp [hE]) _)
    (fun q hq => by have := hd2 (xO + q) (by omega); simpa [Nat.add_assoc] using this)
    (by omega) hSW hW1
  have hP1l : P1 < 2 ^ CF1 := sr2lvkdpx_fp_lt fun q hq => (hd1 (xF + q) (by omega)).2.1
  have hP2l : P2 < 2 ^ CF2 := sr2lvkdpx_fp_lt fun q hq => (hd2 (xF + q) (by omega)).2.1
  have hP3l : P3 < 2 ^ CO1 := sr2lvkdpx_fp_lt fun q hq => (hd1 (xO + q) (by omega)).2.1
  have hP4l : P4 < 2 ^ CO2 := sr2lvkdpx_fp_lt fun q hq => (hd2 (xO + q) (by omega)).2.1
  have gY := sr2lvkdpx_y_G (W := W) (S := S) (Z := Z) (D := D) (ν := ν) (facE := facE) (fac := fac)
    (E := E ++ [cwF] ++ [kF] ++ [cwO] ++ [kO] ++ [xF] ++ [xO] ++ [CF1] ++ [CF2] ++ [CO1] ++
      [CO2] ++ [P1] ++ [P2] ++ [P3] ++ [P4]) (n := n) (j := j) (cwF := cwF) (kF := kF) (cwO := cwO)
    (kO := kO) (CF1 := CF1) (CF2 := CF2) (CO1 := CO1) (CO2 := CO2) (P1 := P1) (P2 := P2)
    (P3 := P3) (P4 := P4) (wm := wm) (Kf := Kf) (tF := tF)
    (by simp [hE]) (by sr2lo; exact hj)
    (by sr2lo; exact sr2lvkdpx_getD_last (by simp [hE]) _)
    (by sr2lo; exact sr2lvkdpx_getD_last (by simp [hE]) _)
    (by sr2lo; exact sr2lvkdpx_getD_last (by simp [hE]) _)
    (by sr2lo; exact sr2lvkdpx_getD_last (by simp [hE]) _)
    (by sr2lo; exact sr2lvkdpx_getD_last (by simp [hE]) _)
    (by sr2lo; exact sr2lvkdpx_getD_last (by simp [hE]) _)
    (by sr2lo; exact sr2lvkdpx_getD_last (by simp [hE]) _)
    (by sr2lo; exact sr2lvkdpx_getD_last (by simp [hE]) _)
    (by sr2lo; exact sr2lvkdpx_getD_last (by simp [hE]) _)
    (by sr2lo; exact sr2lvkdpx_getD_last (by simp [hE]) _)
    (by sr2lo; exact sr2lvkdpx_getD_last (by simp [hE]) _)
    (sr2lvkdpx_getD_last (by simp [hE]) _)
    hkFw hkOw hCF1w hCF2w hCO1w hCO2w hP1l hP2l hP3l hP4l hwF hwO
    (fun E' h1 h2 h3 h4 sF sO h5 h6 h7 h8 =>
      hfac.1 E' j cwF cwO sF sO h1 h2 h3 h4 h5 h6 hjn h7 h8 hwF hwO)
    (fun sF sO h1 h2 => hfac.2 j cwF cwO sF sO hjn h1 h2) hWY
  refine (Sr2lnkrexG.lett g9 (Sr2lnkrexG.lett g10 (Sr2lnkrexG.lett g11 (Sr2lnkrexG.lett g12
    (Sr2lnkrexG.lett g13 (Sr2lnkrexG.lett g14 (Sr2lnkrexG.lett g15 (Sr2lnkrexG.lett g16
    (Sr2lnkrexG.lett g17 (Sr2lnkrexG.lett g18 (Sr2lnkrexG.lett g19 (Sr2lnkrexG.lett g20
    (Sr2lnkrexG.lett g21 (Sr2lnkrexG.lett g22 gY)))))))))))))).mono ?_
  unfold sr2lvkdpxTU
  omega

/-! ## 10. One block and the product -/

theorem sr2lvkdpx_part_sum (a C c : ℕ) : ∑ i ∈ range c, sr2lvkdPart a C i = c * a / C := by
  have hmono : Monotone fun i : ℕ => i * a / C :=
    fun x y h => Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
  unfold sr2lvkdPart
  rw [Finset.sum_range_tsub hmono]
  simp

/-- The word bound of the products. -/
def sr2lvkdpxWB (nb nc Bt Kf : ℕ) : ℕ := (nb + nc + 3) * 2 ^ ((Kf + 4) * (Bt + 2))

theorem sr2lvkdpx_wb_ge (nb nc Bt Kf : ℕ) : (nc + 2) * (Bt + 1) ≤ sr2lvkdpxWB nb nc Bt Kf ∧
    2 ^ ((Kf + 2) * Bt) ≤ sr2lvkdpxWB nb nc Bt Kf ∧ nb + 1 ≤ sr2lvkdpxWB nb nc Bt Kf := by
  unfold sr2lvkdpxWB
  have h1 : Bt + 1 ≤ 2 ^ ((Kf + 4) * (Bt + 2)) := by
    have := Nat.lt_two_pow_self (n := Bt + 1)
    have := sr2lvkdpx_pow_mono (show Bt + 1 ≤ (Kf + 4) * (Bt + 2) by nlinarith); omega
  have h2 : 2 ^ ((Kf + 2) * Bt) ≤ 2 ^ ((Kf + 4) * (Bt + 2)) := sr2lvkdpx_pow_mono (by nlinarith)
  have h3 : 1 ≤ 2 ^ ((Kf + 4) * (Bt + 2)) := Nat.one_le_two_pow
  refine ⟨Nat.mul_le_mul (by omega) h1, ?_, ?_⟩
  · calc 2 ^ ((Kf + 2) * Bt) ≤ 1 * 2 ^ ((Kf + 4) * (Bt + 2)) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · calc nb + 1 ≤ (nb + nc + 3) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ h3

/-- A field read. -/
theorem sr2lvkdpx_fld_G {env : List ℕ} {lay : Sr2lvkdpxLay} {lpb lj k PB j x : ℕ}
    (hlpb : lpb < env.length) (hlj : lj < env.length) (hPB : env.getD lpb 0 = PB)
    (hj : env.getD lj 0 = j) (hm : ν (PB + (lay.oa k + lay.st k * j)) = x)
    (ho : sr2lvkdpxOut S Z D (PB + (lay.oa k + lay.st k * j))) (hx : (x : ℤ) ≤ W)
    (hSW : (S : ℤ) ≤ W) (hst : (lay.st k : ℤ) ≤ W) (hjW : (j : ℤ) ≤ W) :
    Sr2lnkrexG W S Z D ν (sr2lvkdpxFld lay lpb k lj) env x 125 := by
  have hle : ∀ y, y ≤ PB + (lay.oa k + lay.st k * j) → (y : ℤ) ≤ W := fun y hy =>
    le_trans (by exact_mod_cast (show y ≤ S by have := ho.1; omega)) hSW
  have vP := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) hlpb hPB (hle PB (by omega))
  have vj := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) hlj hj hjW
  have vo := Sr2lnkrexG.c (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (env := env)
    (n := lay.oa k) (hle _ (by omega))
  have vs := Sr2lnkrexG.c (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (env := env)
    (n := lay.st k) hst
  have m := Sr2lnkrexG.mul vs vj (hle _ (by omega))
  have a1 := Sr2lnkrexG.add vo m (hle _ (by omega))
  have a2 := Sr2lnkrexG.add vP a1 (hle _ (by omega))
  have := Sr2lnkrexG.ldv a2 ho.1 ho.2 hm hx
  exact this.mono (by omega)

/-- The time of a block. -/
def sr2lvkdpxTJ (nc Bt wm tF : ℕ) : ℕ := 1000 + (nc + 1) * (sr2lvkdpxTU Bt wm tF + 50)

/-- **The time of the dense factor sum.** -/
def sr2lvkdpxTDS (nb nc Bt wm tF : ℕ) : ℕ := 50 + nb * (sr2lvkdpxTJ nc Bt wm tF + 50)

/-- The geometry facts. -/
structure Sr2lvkdpxGeoOk (S Z D : ℕ) (ν : ℕ → ℤ) (nb : ℕ) (lay : Sr2lvkdpxLay)
    (fld : ℕ → ℕ → ℕ) (PB NF nc Bt wm : ℕ) : Prop where
  mem : ∀ k < 6, ∀ j < nb, ν (PB + (lay.oa k + lay.st k * j)) = (fld k j : ℤ) ∧
    sr2lvkdpxOut S Z D (PB + (lay.oa k + lay.st k * j))
  gF : ∀ j < nb, fld 4 j + fld 0 j + fld 1 j ≤ NF
  gO : ∀ j < nb, NF + fld 5 j + fld 2 j + fld 3 j ≤ Bt
  sum : ∑ j ∈ range nb, (fld 0 j + fld 1 j + fld 2 j + fld 3 j) ≤ Bt
  wm : ∀ j < nb, ∀ c < nc + 1, sr2lvkdpxCwF fld (nc + 1) j c ≤ wm ∧
    sr2lvkdpxCwO fld (nc + 1) j c ≤ wm

theorem sr2lvkdpx_u_le {nb : ℕ} {fac : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {fld : ℕ → ℕ → ℕ}
    {NF C R1 R2 Kf j c : ℕ} {d1 d2 : ℕ → ℕ} (hjn : j < nb)
    (hfacB : ∀ j cwF cwO sF sO, j < nb → sF ≤ cwF → sO ≤ cwO →
      fac j cwF cwO sF sO ≤ 2 ^ (Kf * (cwF + cwO))) :
    sr2lvkdpxU fac fld NF C R1 R2 d1 d2 j c ≤
      2 ^ ((Kf + 2) * (sr2lvkdpxCwF fld C j c + sr2lvkdpxCwO fld C j c)) := by
  unfold sr2lvkdpxU
  refine sr2lvkdpx_us_le ?_ ?_ fun sF sO h1 h2 => hfacB _ _ _ _ _ hjn h1 h2
  · unfold sr2lvkdpxCwF; omega
  · unfold sr2lvkdpxCwO; omega

theorem sr2lvkdpx_cw_sum (fld : ℕ → ℕ → ℕ) (C j c : ℕ) (hc : c ≤ C) (hC : 1 ≤ C) :
    ∑ i ∈ range c, (sr2lvkdpxCwF fld C j i + sr2lvkdpxCwO fld C j i) ≤
      fld 0 j + fld 1 j + fld 2 j + fld 3 j := by
  unfold sr2lvkdpxCwF sr2lvkdpxCwO
  simp only [sum_add_distrib, sr2lvkdpx_part_sum]
  have := sr2lvkdpx_cdiv_le (a := fld 0 j) hc hC
  have := sr2lvkdpx_cdiv_le (a := fld 1 j) hc hC
  have := sr2lvkdpx_cdiv_le (a := fld 2 j) hc hC
  have := sr2lvkdpx_cdiv_le (a := fld 3 j) hc hC
  omega

theorem sr2lvkdpx_prod_pow_le {f g : ℕ → ℕ} {K M : ℕ} (h : ∀ i < M, f i ≤ 2 ^ (K * g i)) :
    ∀ m ≤ M, ∏ i ∈ range m, f i ≤ 2 ^ (K * ∑ i ∈ range m, g i) := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, sum_range_succ, mul_add, pow_add]
    exact Nat.mul_le_mul (ih (by omega)) (h m (by omega))

set_option maxHeartbeats 8000000 in
theorem sr2lvkdpx_j_G {nb : ℕ} {lay : Sr2lvkdpxLay} {lv : Sr2lvkdpxLv} {facE : Sr2lvkdpxFacE}
    {fac : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {fld : ℕ → ℕ → ℕ} {E : List ℕ}
    {n j PB NF nc R1 R2 B1 B2 Bt wm Kf tF : ℕ} {d1 d2 : ℕ → ℕ}
    (hE : E.length = n + 1) (hj : E.getD n 0 = j) (hjn : j < nb)
    (hlv : lv.pb < n ∧ lv.nf < n ∧ lv.nc < n ∧ lv.r1 < n ∧ lv.b1 < n ∧ lv.r2 < n ∧ lv.b2 < n)
    (hPB : E.getD lv.pb 0 = PB) (hNF : E.getD lv.nf 0 = NF) (hnc : E.getD lv.nc 0 = nc)
    (hR1 : E.getD lv.r1 0 = R1) (hB1 : E.getD lv.b1 0 = B1)
    (hR2 : E.getD lv.r2 0 = R2) (hB2 : E.getD lv.b2 0 = B2)
    (hg : Sr2lvkdpxGeoOk S Z D ν nb lay fld PB NF nc Bt wm) (hR1B : R1 ≤ Bt) (hR2B : R2 ≤ Bt)
    (hd1 : Sr2lvkdpxDig S Z D ν B1 R1 d1) (hd2 : Sr2lvkdpxDig S Z D ν B2 R2 d2)
    (hfac : Sr2lvkdpxFacOk W S Z D ν nb facE fac n wm Kf tF)
    (hWY : (sr2lvkdpxWY Kf wm : ℤ) ≤ W) (hWB : (sr2lvkdpxWB nb nc Bt Kf : ℤ) ≤ W)
    (hSW : (S : ℤ) ≤ W) (hst : ∀ k < 6, (lay.st k : ℤ) ≤ W) :
    Sr2lnkrexG W S Z D ν (sr2lvkdpxJE lay lv facE n) E
      (∏ c ∈ range (nc + 1), sr2lvkdpxU fac fld NF (nc + 1) R1 R2 d1 d2 j c)
      (sr2lvkdpxTJ nc Bt wm tF) := by
  obtain ⟨hlpb, hlnf, hlnc, hlr1, hlb1, hlr2, hlb2⟩ := hlv
  obtain ⟨hb1, hb2, hb3⟩ := sr2lvkdpx_wb_ge nb nc Bt Kf
  have hle : ∀ y, y ≤ sr2lvkdpxWB nb nc Bt Kf → (y : ℤ) ≤ W := fun y hy =>
    le_trans (by exact_mod_cast hy) hWB
  have hfB : ∀ k < 6, fld k j ≤ Bt := by
    intro k hk
    have := hg.gF j hjn; have := hg.gO j hjn
    interval_cases k <;> omega
  have hfW : ∀ k < 6, ((fld k j : ℕ) : ℤ) ≤ W := fun k hk =>
    hle _ (by have := hfB k hk; nlinarith)
  have hjW : (j : ℤ) ≤ W := hle _ (by omega)
  have g1 : Sr2lnkrexG W S Z D ν (.add (.v lv.nc) (.c 1)) E (nc + 1) 45 :=
    Sr2lnkrexG.add (sr2lvkdpx_v (by omega) hnc (hle _ (by nlinarith)))
      (Sr2lnkrexG.c (hle _ (by nlinarith))) (hle _ (by nlinarith))
  have gF : ∀ (k : ℕ) (env' xs : List ℕ), env' = E ++ xs → k < 6 →
      Sr2lnkrexG W S Z D ν (sr2lvkdpxFld lay lv.pb k n) env' (fld k j) 125 := fun k env' xs he hk => by
    subst he
    exact sr2lvkdpx_fld_G (by simp [hE]; omega) (by simp [hE]; omega) (by sr2lo; exact hPB)
      (by sr2lo; exact hj) ((hg.mem k hk j hjn).1) ((hg.mem k hk j hjn).2) (hfW k hk) hSW
      (hst k hk) hjW
  have g2 := gF 0 (E ++ [nc + 1]) _ rfl (by omega)
  have g3 := gF 1 (E ++ [nc + 1] ++ [fld 0 j]) [nc + 1, fld 0 j] (by simp) (by omega)
  have g4 := gF 2 (E ++ [nc + 1] ++ [fld 0 j] ++ [fld 1 j]) [nc + 1, fld 0 j, fld 1 j] (by simp)
    (by omega)
  have g5 := gF 3 (E ++ [nc + 1] ++ [fld 0 j] ++ [fld 1 j] ++ [fld 2 j])
    [nc + 1, fld 0 j, fld 1 j, fld 2 j] (by simp) (by omega)
  have g6 := gF 4 (E ++ [nc + 1] ++ [fld 0 j] ++ [fld 1 j] ++ [fld 2 j] ++ [fld 3 j])
    [nc + 1, fld 0 j, fld 1 j, fld 2 j, fld 3 j] (by simp) (by omega)
  have g7 := gF 5 (E ++ [nc + 1] ++ [fld 0 j] ++ [fld 1 j] ++ [fld 2 j] ++ [fld 3 j] ++ [fld 4 j])
    [nc + 1, fld 0 j, fld 1 j, fld 2 j, fld 3 j, fld 4 j] (by simp) (by omega)
  set E7 := E ++ [nc + 1] ++ [fld 0 j] ++ [fld 1 j] ++ [fld 2 j] ++ [fld 3 j] ++ [fld 4 j] ++
    [fld 5 j] with hE7
  have hE7' : E7 = E ++ [nc + 1, fld 0 j, fld 1 j, fld 2 j, fld 3 j, fld 4 j, fld 5 j] := by
    simp [hE7]
  have hl7 : E7.length = n + 8 := by simp [hE7', hE]
  have r7 : ∀ i < 7, E7.getD (n + 1 + i) 0 =
      [nc + 1, fld 0 j, fld 1 j, fld 2 j, fld 3 j, fld 4 j, fld 5 j].getD i 0 := fun i _ => by
    rw [hE7', show n + 1 + i = (n + 1) + i by rfl, sr2lvkdpx_getD_hi hE]
  have r7lo : ∀ k < n + 1, E7.getD k 0 = E.getD k 0 := fun k hk => by
    rw [hE7', sr2lvkdpx_getD_lo (by omega)]
  have hpr := Sr2lnkrexG.prod (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (env := E7)
    (n := .v (n + 1)) (m := nc + 1) (tb := sr2lvkdpxTU Bt wm tF)
    (fun c => sr2lvkdpxU fac fld NF (nc + 1) R1 R2 d1 d2 j c)
    (sr2lvkdpx_v (by omega) (by simpa using r7 0 (by omega)) (hle _ (by nlinarith)))
    (by have := hle (nc + 1 + 1) (by nlinarith); push_cast at this; exact this)
    (fun c hc => by
      have hl8 : (E7 ++ [c]).length = n + 9 := by simp [hl7]
      have rd : ∀ k < n + 8, (E7 ++ [c]).getD k 0 = E7.getD k 0 := fun k hk =>
        sr2lvkdpx_getD_lo (by omega)
      refine sr2lvkdpx_u_G (nb := nb) (lv := lv) (Bt := Bt) (hE := hl8)
        (by rw [rd _ (by omega), r7lo _ (by omega), hj])
        (by rw [rd _ (by omega)]; simpa using r7 0 (by omega))
        (fun k hk => by
          rw [rd _ (by omega), show n + 2 + k = n + 1 + (k + 1) by omega, r7 _ (by omega)]
          interval_cases k <;> rfl)
        (sr2lvkdpx_getD_last hl7 c) ⟨hlnf, hlr1, hlb1, hlr2, hlb2⟩
        (by rw [rd _ (by omega), r7lo _ (by omega), hNF])
        (by rw [rd _ (by omega), r7lo _ (by omega), hR1])
        (by rw [rd _ (by omega), r7lo _ (by omega), hB1])
        (by rw [rd _ (by omega), r7lo _ (by omega), hR2])
        (by rw [rd _ (by omega), r7lo _ (by omega), hB2])
        (by omega) hc hjn (hg.gF j hjn) (hg.gO j hjn) hR1B hR2B (hg.wm j hjn c hc).1
        (hg.wm j hjn c hc).2 hd1 hd2 hfac hWY (hle _ (by nlinarith)) hSW)
    (fun c0 hc0 => hle _ (by
      have := sr2lvkdpx_prod_pow_le (M := nc + 1) (K := Kf + 2)
        (f := fun c => sr2lvkdpxU fac fld NF (nc + 1) R1 R2 d1 d2 j c)
        (g := fun c => sr2lvkdpxCwF fld (nc + 1) j c + sr2lvkdpxCwO fld (nc + 1) j c)
        (fun i _ => sr2lvkdpx_u_le hjn hfac.2) c0 hc0
      refine this.trans (le_trans (sr2lvkdpx_pow_mono (Nat.mul_le_mul_left _ ?_)) hb2)
      have := sr2lvkdpx_cw_sum fld (nc + 1) j c0 hc0 (by omega)
      have := hg.gO j hjn
      have := hg.gF j hjn
      omega))
  refine (Sr2lnkrexG.lett g1 (Sr2lnkrexG.lett g2 (Sr2lnkrexG.lett g3 (Sr2lnkrexG.lett g4
    (Sr2lnkrexG.lett g5 (Sr2lnkrexG.lett g6 (Sr2lnkrexG.lett g7 hpr))))))).mono ?_
  unfold sr2lvkdpxTJ
  omega

/-! ## 11. The dense factor sum -/

set_option maxHeartbeats 4000000 in
/-- **The dense factor sum**: value `sr2lvkdpxDSv`, safe, time `sr2lvkdpxTDS`. -/
theorem sr2lvkdpx_ds_G {nb : ℕ} {lay : Sr2lvkdpxLay} {lv : Sr2lvkdpxLv} {facE : Sr2lvkdpxFacE}
    {fac : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {fld : ℕ → ℕ → ℕ} {env : List ℕ}
    {n PB NF nc R1 R2 B1 B2 Bt wm Kf tF : ℕ} {d1 d2 : ℕ → ℕ}
    (hn : env.length = n)
    (hlv : lv.pb < n ∧ lv.nf < n ∧ lv.nc < n ∧ lv.r1 < n ∧ lv.b1 < n ∧ lv.r2 < n ∧ lv.b2 < n)
    (hPB : env.getD lv.pb 0 = PB) (hNF : env.getD lv.nf 0 = NF) (hnc : env.getD lv.nc 0 = nc)
    (hR1 : env.getD lv.r1 0 = R1) (hB1 : env.getD lv.b1 0 = B1)
    (hR2 : env.getD lv.r2 0 = R2) (hB2 : env.getD lv.b2 0 = B2)
    (hg : Sr2lvkdpxGeoOk S Z D ν nb lay fld PB NF nc Bt wm) (hR1B : R1 ≤ Bt) (hR2B : R2 ≤ Bt)
    (hd1 : Sr2lvkdpxDig S Z D ν B1 R1 d1) (hd2 : Sr2lvkdpxDig S Z D ν B2 R2 d2)
    (hfac : Sr2lvkdpxFacOk W S Z D ν nb facE fac n wm Kf tF)
    (hWY : (sr2lvkdpxWY Kf wm : ℤ) ≤ W) (hWB : (sr2lvkdpxWB nb nc Bt Kf : ℤ) ≤ W)
    (hSW : (S : ℤ) ≤ W) (hst : ∀ k < 6, (lay.st k : ℤ) ≤ W) :
    Sr2lnkrexG W S Z D ν (sr2lvkdpxDS nb lay lv facE n) env
      (sr2lvkdpxDSv nb fac fld NF (nc + 1) R1 R2 d1 d2) (sr2lvkdpxTDS nb nc Bt wm tF) := by
  obtain ⟨hlpb, hlnf, hlnc, hlr1, hlb1, hlr2, hlb2⟩ := hlv
  obtain ⟨hb1, hb2, hb3⟩ := sr2lvkdpx_wb_ge nb nc Bt Kf
  have hle : ∀ y, y ≤ sr2lvkdpxWB nb nc Bt Kf → (y : ℤ) ≤ W := fun y hy =>
    le_trans (by exact_mod_cast hy) hWB
  have hpr := Sr2lnkrexG.prod (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (env := env)
    (n := .c nb) (m := nb) (tb := sr2lvkdpxTJ nc Bt wm tF)
    (fun j => ∏ c ∈ range (nc + 1), sr2lvkdpxU fac fld NF (nc + 1) R1 R2 d1 d2 j c)
    (Sr2lnkrexG.c (hle _ (by omega)))
    (by have := hle (nb + 1) hb3; push_cast at this; exact this)
    (fun j hj => by
      have rd : ∀ k < n, (env ++ [j]).getD k 0 = env.getD k 0 := fun k hk =>
        sr2lvkdpx_getD_lo (by omega)
      exact sr2lvkdpx_j_G (by simp [hn]) (sr2lvkdpx_getD_last hn j) hj
        ⟨hlpb, hlnf, hlnc, hlr1, hlb1, hlr2, hlb2⟩ (by rw [rd _ hlpb, hPB])
        (by rw [rd _ hlnf, hNF]) (by rw [rd _ hlnc, hnc]) (by rw [rd _ hlr1, hR1])
        (by rw [rd _ hlb1, hB1]) (by rw [rd _ hlr2, hR2]) (by rw [rd _ hlb2, hB2]) hg hR1B hR2B
        hd1 hd2 hfac hWY hWB hSW hst)
    (fun j0 hj0 => hle _ (by
      have := sr2lvkdpx_prod_pow_le (M := nb) (K := Kf + 2)
        (f := fun j => ∏ c ∈ range (nc + 1), sr2lvkdpxU fac fld NF (nc + 1) R1 R2 d1 d2 j c)
        (g := fun j => fld 0 j + fld 1 j + fld 2 j + fld 3 j)
        (fun j hj => by
          have := sr2lvkdpx_prod_pow_le (M := nc + 1) (K := Kf + 2)
            (f := fun c => sr2lvkdpxU fac fld NF (nc + 1) R1 R2 d1 d2 j c)
            (g := fun c => sr2lvkdpxCwF fld (nc + 1) j c + sr2lvkdpxCwO fld (nc + 1) j c)
            (fun i _ => sr2lvkdpx_u_le hj hfac.2) (nc + 1) le_rfl
          exact this.trans (sr2lvkdpx_pow_mono (Nat.mul_le_mul_left _
            (sr2lvkdpx_cw_sum fld (nc + 1) j (nc + 1) le_rfl (by omega))))) j0 hj0
      refine this.trans (le_trans (sr2lvkdpx_pow_mono (Nat.mul_le_mul_left _ ?_)) hb2)
      exact le_trans (sum_le_sum_of_subset (range_subset_range.2 hj0)) hg.sum))
  refine hpr.mono ?_
  unfold sr2lvkdpxTDS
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
# Dense visible kind pe: the unit factors (`ModSr2LayVisKindDenseRamPeFc`)

Prefix `sr2lvkdpx`. Unit factor builders for `sr2lvkdpxDS` (ModSr2LayVisKindDenseRamPeDs) from
three constant tables over the blocks `j`: `A[j] = |num u_j|`, `Q[j] = den u_j`,
`Sg[j] = [0 ≤ num u_j]`.

* **Joint floor** (dense): `sr2lvkdpxFacJ`, value `sr2lvkdpxFJv a q sg (σF+σO) (cwF+cwO)`
  `= 2^{⌊u w⌋ − ⌊u σ⌋}` (`u ≥ 0`) or `2^{−⌊u σ⌋}` (`u < 0`); **`sr2lvkdpx_fj_cast`**: it is
  `2^{K} · 2^{−⌊u σ⌋}` in `ℚ` with `K = sr2lvkdpxKJ a q sg w`.
* **Separate floors** (projected): `sr2lvkdpxFacS`, value
  `2^{⌊u cwF⌋₊ − ⌊u σF⌋₊ + ⌊u cwO⌋₊ − ⌊u σO⌋₊}`; **`sr2lvkdpx_fs_cast`**.
* `sr2lvkdpx_facJ_ok` / `sr2lvkdpx_facS_ok`: the `Sr2lvkdpxFacOk` facts.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Tables -/

/-- `|num u_j|`. -/
def sr2lvkdpxTA (nb : ℕ) (u : ℕ → ℚ) : List ℕ := List.ofFn fun j : Fin nb => (u j).num.natAbs

/-- `den u_j`. -/
def sr2lvkdpxTQ (nb : ℕ) (u : ℕ → ℚ) : List ℕ := List.ofFn fun j : Fin nb => (u j).den

/-- `[0 ≤ num u_j]`. -/
def sr2lvkdpxTS (nb : ℕ) (u : ℕ → ℚ) : List ℕ :=
  List.ofFn fun j : Fin nb => if 0 ≤ (u j).num then 1 else 0

theorem sr2lvkdpx_tab_get (nb : ℕ) (u : ℕ → ℚ) {j : ℕ} (hj : j < nb) :
    (sr2lvkdpxTA nb u).getD j 0 = (u j).num.natAbs ∧ (sr2lvkdpxTQ nb u).getD j 0 = (u j).den ∧
    (sr2lvkdpxTS nb u).getD j 0 = (if 0 ≤ (u j).num then 1 else 0) := by
  simp [sr2lvkdpxTA, sr2lvkdpxTQ, sr2lvkdpxTS, List.getD_eq_getElem?_getD, hj]

/-! ## 2. Values and casts -/

/-- The joint-floor factor. -/
def sr2lvkdpxFJv (a q sg s w : ℕ) : ℕ :=
  if sg = 1 then 2 ^ (a * w / q - a * s / q) else 2 ^ ((a * s + q - 1) / q)

/-- Its scale exponent. -/
def sr2lvkdpxKJ (a q sg w : ℕ) : ℕ := if sg = 1 then a * w / q else 0

/-- The separate-floor factor. -/
def sr2lvkdpxFSv (a q sg sF sO wF wO : ℕ) : ℕ :=
  if sg = 1 then 2 ^ (a * wF / q - a * sF / q + (a * wO / q - a * sO / q)) else 1

/-- Its scale exponent. -/
def sr2lvkdpxKS (a q sg wF wO : ℕ) : ℕ := if sg = 1 then a * wF / q + a * wO / q else 0

/-- The integer floor of `u s`. -/
theorem sr2lvkdpx_floor (u : ℚ) (s : ℕ) :
    ⌊u * s⌋ = if 0 ≤ u.num then ((u.num.natAbs * s / u.den : ℕ) : ℤ)
      else -(((u.num.natAbs * s + u.den - 1) / u.den : ℕ) : ℤ) := by
  have hd : (0 : ℚ) < u.den := by exact_mod_cast u.den_pos
  have hd1 : 1 ≤ u.den := u.den_pos
  rw [Int.floor_eq_iff]
  split_ifs with h
  · have hn : (u.num : ℚ) = (u.num.natAbs : ℕ) := by
      rw [Nat.cast_natAbs, abs_of_nonneg h]
    set a := u.num.natAbs
    have e : u * s = ((a * s : ℕ) : ℚ) / u.den := by
      calc u * s = ((u.num : ℚ) / u.den) * s := by rw [Rat.num_div_den]
        _ = _ := by rw [hn]; push_cast; ring
    rw [e]
    have k1 := Nat.div_mul_le_self (a * s) u.den
    have k2 := Nat.lt_div_mul_add (a := a * s) (b := u.den) u.den_pos
    push_cast
    constructor
    · rw [le_div_iff₀ hd]; exact_mod_cast k1
    · rw [div_lt_iff₀ hd]; exact_mod_cast (show a * s < (a * s / u.den + 1) * u.den by
        rw [add_mul, one_mul]; omega)
  · have hn : (u.num : ℚ) = -((u.num.natAbs : ℕ) : ℚ) := by
      rw [Nat.cast_natAbs, abs_of_neg (not_le.1 h)]; push_cast; ring
    set a := u.num.natAbs
    have e : u * s = -(((a * s : ℕ) : ℚ) / u.den) := by
      calc u * s = ((u.num : ℚ) / u.den) * s := by rw [Rat.num_div_den]
        _ = _ := by rw [hn]; push_cast; ring
    rw [e]
    set k := (a * s + u.den - 1) / u.den with hk
    have k1 : a * s ≤ k * u.den := by
      have := Nat.lt_div_mul_add (a := a * s + u.den - 1) (b := u.den) u.den_pos
      rw [← hk] at this
      have : a * s + u.den - 1 < k * u.den + u.den := by linarith
      by_contra hc
      have : k * u.den + u.den ≤ a * s + u.den - 1 + 1 := by
        rw [Nat.sub_add_cancel (by omega)]; omega
      omega
    have k2 : k * u.den < a * s + u.den := by
      have := Nat.div_mul_le_self (a * s + u.den - 1) u.den
      rw [← hk] at this; omega
    push_cast
    constructor
    · rw [neg_le_neg_iff, div_le_iff₀ hd]; exact_mod_cast k1
    · have : (k : ℚ) * u.den < (a * s : ℕ) + u.den := by exact_mod_cast k2
      have h2 : ((a * s : ℕ) : ℚ) / u.den > (k : ℚ) - 1 := by
        rw [gt_iff_lt, lt_div_iff₀ hd]; push_cast at this ⊢; linarith
      push_cast at h2 ⊢; linarith

theorem sr2lvkdpx_nfloor (u : ℚ) (s : ℕ) :
    ⌊u * s⌋₊ = if 0 ≤ u.num then u.num.natAbs * s / u.den else 0 := by
  split_ifs with h
  · have := sr2lvkdpx_floor u s
    rw [if_pos h] at this
    rw [← Int.toNat_natCast (u.num.natAbs * s / u.den), ← this]
    exact (Int.floor_toNat (u * s)).symm
  · have h' : u * s ≤ 0 := by
      have : u < 0 := Rat.num_neg.1 (not_le.1 h)
      exact mul_nonpos_of_nonpos_of_nonneg this.le (Nat.cast_nonneg _)
    exact Nat.floor_of_nonpos h'

theorem sr2lvkdpx_mono_div {a q s w : ℕ} (h : s ≤ w) : a * s / q ≤ a * w / q :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ h)

/-- **The joint factor in `ℚ`.** -/
theorem sr2lvkdpx_fj_cast (u : ℚ) {s w : ℕ} (h : s ≤ w) :
    (sr2lvkdpxFJv u.num.natAbs u.den (if 0 ≤ u.num then 1 else 0) s w : ℚ) =
      2 ^ sr2lvkdpxKJ u.num.natAbs u.den (if 0 ≤ u.num then 1 else 0) w * (2 : ℚ) ^ (-⌊u * s⌋) := by
  rw [sr2lvkdpx_floor]
  unfold sr2lvkdpxFJv sr2lvkdpxKJ
  by_cases h1 : 0 ≤ u.num
  · simp only [h1, if_true]
    have := sr2lvkdpx_mono_div (a := u.num.natAbs) (q := u.den) h
    push_cast
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
    congr 1; push_cast [Nat.cast_sub this]; ring
  · simp only [h1, if_false, show ¬ ((0 : ℕ) = 1) by omega]
    rw [neg_neg, pow_zero, one_mul, zpow_natCast]
    push_cast; rfl

/-- **The separate factor in `ℚ`.** -/
theorem sr2lvkdpx_fs_cast (u : ℚ) {sF sO wF wO : ℕ} (hF : sF ≤ wF) (hO : sO ≤ wO) :
    (sr2lvkdpxFSv u.num.natAbs u.den (if 0 ≤ u.num then 1 else 0) sF sO wF wO : ℚ) =
      2 ^ sr2lvkdpxKS u.num.natAbs u.den (if 0 ≤ u.num then 1 else 0) wF wO *
        ((1 / 2 : ℚ) ^ ⌊u * sF⌋₊ * (1 / 2 : ℚ) ^ ⌊u * sO⌋₊) := by
  rw [sr2lvkdpx_nfloor, sr2lvkdpx_nfloor]
  unfold sr2lvkdpxFSv sr2lvkdpxKS
  by_cases h1 : 0 ≤ u.num
  · simp only [h1, if_true]
    have m1 := sr2lvkdpx_mono_div (a := u.num.natAbs) (q := u.den) hF
    have m2 := sr2lvkdpx_mono_div (a := u.num.natAbs) (q := u.den) hO
    set A := u.num.natAbs * wF / u.den
    set B := u.num.natAbs * sF / u.den
    set C := u.num.natAbs * wO / u.den
    set E := u.num.natAbs * sO / u.den
    push_cast
    have e1 : (2 : ℚ) ^ (A - B + (C - E)) * 2 ^ B * 2 ^ E = 2 ^ (A + C) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hB : (2 : ℚ) ^ B * (1 / 2) ^ B = 1 := by rw [← mul_pow]; norm_num
    have hE : (2 : ℚ) ^ E * (1 / 2) ^ E = 1 := by rw [← mul_pow]; norm_num
    calc (2 : ℚ) ^ (A - B + (C - E)) = 2 ^ (A - B + (C - E)) * (2 ^ B * (1 / 2) ^ B) *
          (2 ^ E * (1 / 2) ^ E) := by rw [hB, hE]; ring
      _ = (2 ^ (A - B + (C - E)) * 2 ^ B * 2 ^ E) * ((1 / 2) ^ B * (1 / 2) ^ E) := by ring
      _ = _ := by rw [e1]
  · simp [h1]

/-! ## 3. The expressions -/

/-- **The joint-floor factor** (levels of `j, cwF, cwO, σF, σO`, environment length `ℓ`). -/
def sr2lvkdpxFacJ (A Q Sg : List ℕ) : Sr2lvkdpxFacE := fun lj lcwF lcwO lsF lsO ℓ =>
  .lett (.tab A (.v lj))
  (.lett (.tab Q (.v lj))
  (.lett (.add (.v lsF) (.v lsO))
  (.lett (.add (.v lcwF) (.v lcwO))
    (.eq (.tab Sg (.v lj)) (.c 1)
      (.pow2 (.sub (.div (.mul (.v ℓ) (.v (ℓ + 3))) (.v (ℓ + 1)))
        (.div (.mul (.v ℓ) (.v (ℓ + 2))) (.v (ℓ + 1)))))
      (.pow2 (.div (.sub (.add (.mul (.v ℓ) (.v (ℓ + 2))) (.v (ℓ + 1))) (.c 1)) (.v (ℓ + 1))))))))

/-- **The separate-floor factor.** -/
def sr2lvkdpxFacS (A Q Sg : List ℕ) : Sr2lvkdpxFacE := fun lj lcwF lcwO lsF lsO ℓ =>
  .lett (.tab A (.v lj))
  (.lett (.tab Q (.v lj))
    (.eq (.tab Sg (.v lj)) (.c 1)
      (.pow2 (.add
        (.sub (.div (.mul (.v ℓ) (.v lcwF)) (.v (ℓ + 1))) (.div (.mul (.v ℓ) (.v lsF)) (.v (ℓ + 1))))
        (.sub (.div (.mul (.v ℓ) (.v lcwO)) (.v (ℓ + 1))) (.div (.mul (.v ℓ) (.v lsO)) (.v (ℓ + 1))))))
      (.c 1)))

/-! ## 4. Safety and time -/

variable {W : ℤ} {S Z D : ℕ} {ν : ℕ → ℤ}

/-- The time of a unit factor. -/
def sr2lvkdpxTFJ (nb Kf wm : ℕ) : ℕ := 1000 + 50 * nb + 400 * Kf * (wm + 1)

theorem sr2lvkdpx_ceil_le {x q : ℕ} (hq : 1 ≤ q) : (x + q - 1) / q ≤ x := by
  rcases Nat.eq_zero_or_pos x with h | h
  · subst h; rw [zero_add, Nat.div_eq_of_lt (by omega)]
  · refine Nat.div_le_of_le_mul ?_
    obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le hq
    have e : x + (1 + q') - 1 = x + q' := by omega
    rw [e]; nlinarith

theorem sr2lvkdpx_fj_le {a q sg s w K : ℕ} (hq : 1 ≤ q) (hs : s ≤ w) (ha : a ≤ K) :
    sr2lvkdpxFJv a q sg s w ≤ 2 ^ (K * w) := by
  unfold sr2lvkdpxFJv
  have h1 : a * w ≤ K * w := Nat.mul_le_mul_right _ ha
  have h2 : a * s ≤ a * w := Nat.mul_le_mul_left _ hs
  split_ifs
  · exact sr2lvkdpx_pow_mono ((Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans h1))
  · exact sr2lvkdpx_pow_mono ((sr2lvkdpx_ceil_le hq).trans (h2.trans h1))

theorem sr2lvkdpx_fs_le {a q sg sF sO wF wO K : ℕ} (hF : sF ≤ wF) (hO : sO ≤ wO) (ha : a ≤ K) :
    sr2lvkdpxFSv a q sg sF sO wF wO ≤ 2 ^ (K * (wF + wO)) := by
  unfold sr2lvkdpxFSv
  split_ifs
  · refine sr2lvkdpx_pow_mono ?_
    rw [Nat.mul_add]
    exact Nat.add_le_add ((Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans
      (Nat.mul_le_mul_right _ ha))) ((Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans
      (Nat.mul_le_mul_right _ ha)))
  · exact Nat.one_le_two_pow

/-- The word facts of the tables. -/
structure Sr2lvkdpxTabOk (A Q Sg : List ℕ) (nb Kf : ℕ) : Prop where
  lenA : A.length = nb
  lenQ : Q.length = nb
  lenS : Sg.length = nb
  a : ∀ x ∈ A, x ≤ Kf
  q : ∀ x ∈ Q, 1 ≤ x ∧ x ≤ Kf
  s : ∀ x ∈ Sg, x ≤ 1
  nb : nb ≤ Kf

theorem sr2lvkdpx_wy_big (Kf wm : ℕ) {x : ℕ} (hx : x ≤ Kf * (2 * wm) + 2 * Kf + 2) :
    2 ^ x + x + 1 ≤ sr2lvkdpxWY Kf wm ∧ x ≤ sr2lvkdpxWY Kf wm := by
  have h1 : x + 1 < 2 ^ (x + 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ (x + 1) = 2 * 2 ^ x := by ring
  have h3 : 2 ^ (x + 2) ≤ sr2lvkdpxWY Kf wm := by
    unfold sr2lvkdpxWY; exact sr2lvkdpx_pow_mono (by nlinarith)
  have h4 : 2 ^ (x + 2) = 2 * 2 ^ (x + 1) := by ring
  omega

set_option maxHeartbeats 4000000 in
theorem sr2lvkdpx_facJ_G {A Q Sg : List ℕ} {nb Kf wm : ℕ} {env : List ℕ}
    {lj lcwF lcwO lsF lsO ℓ j cwF cwO sF sO : ℕ} (hT : Sr2lvkdpxTabOk A Q Sg nb Kf)
    (hℓ : env.length = ℓ) (hl : lj < ℓ ∧ lcwF < ℓ ∧ lcwO < ℓ ∧ lsF < ℓ ∧ lsO < ℓ)
    (hj : env.getD lj 0 = j) (hcwF : env.getD lcwF 0 = cwF) (hcwO : env.getD lcwO 0 = cwO)
    (hsF : env.getD lsF 0 = sF) (hsO : env.getD lsO 0 = sO) (hjn : j < nb)
    (hsF' : sF ≤ cwF) (hsO' : sO ≤ cwO) (hwF : cwF ≤ wm) (hwO : cwO ≤ wm)
    (hWY : (sr2lvkdpxWY Kf wm : ℤ) ≤ W) :
    Sr2lnkrexG W S Z D ν (sr2lvkdpxFacJ A Q Sg lj lcwF lcwO lsF lsO ℓ) env
      (sr2lvkdpxFJv (A.getD j 0) (Q.getD j 0) (Sg.getD j 0) (sF + sO) (cwF + cwO))
      (sr2lvkdpxTFJ nb Kf wm) := by
  obtain ⟨hlj, hlF, hlO, hlsF, hlsO⟩ := hl
  have hle : ∀ y, y ≤ Kf * (2 * wm) + 2 * Kf + 2 → (y : ℤ) ≤ W := fun y hy =>
    le_trans (by exact_mod_cast (sr2lvkdpx_wy_big Kf wm hy).2) hWY
  have hpw : ∀ y, y ≤ Kf * (2 * wm) + 2 * Kf + 2 → ((2 ^ y + y + 1 : ℕ) : ℤ) ≤ W := fun y hy =>
    le_trans (by exact_mod_cast (sr2lvkdpx_wy_big Kf wm hy).1) hWY
  have hja : j < A.length := by rw [hT.lenA]; exact hjn
  have hjq : j < Q.length := by rw [hT.lenQ]; exact hjn
  have hjs : j < Sg.length := by rw [hT.lenS]; exact hjn
  have haK : A.getD j 0 ≤ Kf := hT.a _ (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hja]; exact List.getElem_mem _)
  obtain ⟨hq1, hqK⟩ := hT.q (Q.getD j 0) (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjq]; exact List.getElem_mem _)
  set a := A.getD j 0 with ha
  set q := Q.getD j 0 with hq
  have hw2 : cwF + cwO ≤ 2 * wm := by omega
  have haw : a * (cwF + cwO) ≤ Kf * (2 * wm) := Nat.mul_le_mul haK hw2
  have has : a * (sF + sO) ≤ a * (cwF + cwO) := Nat.mul_le_mul_left _ (by omega)
  have hjW : (j : ℤ) ≤ W := hle _ (by have := hT.nb; nlinarith)
  have tW : ∀ (l : List ℕ), (∀ x ∈ l, x ≤ Kf) → l.length = nb → (∀ y ∈ l, (y : ℤ) ≤ W) ∧
      (l.length : ℤ) ≤ W := fun l hl hn =>
    ⟨fun y hy => hle _ (by have := hl y hy; nlinarith), hle _ (by have := hT.nb; nlinarith)⟩
  obtain ⟨tA1, tA2⟩ := tW A hT.a hT.lenA
  obtain ⟨tQ1, tQ2⟩ := tW Q (fun x hx => (hT.q x hx).2) hT.lenQ
  obtain ⟨tS1, tS2⟩ := tW Sg (fun x hx => le_trans (hT.s x hx) (by
    have := hT.nb; have : 1 ≤ nb := by omega
    omega)) hT.lenS
  have g1 := Sr2lnkrexG.tab (l := A) (sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν)
    (by omega) hj hjW) tA1 tA2
  set E1 := env ++ [a] with hE1
  have rd1 : ∀ k < ℓ, E1.getD k 0 = env.getD k 0 := fun k hk => sr2lvkdpx_getD_lo (by omega)
  have hl1 : E1.length = ℓ + 1 := by simp [hE1, hℓ]
  have g2 := Sr2lnkrexG.tab (l := Q) (sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν)
    (env := E1) (k := lj) (by omega) (by rw [rd1 _ hlj, hj]) hjW) tQ1 tQ2
  set E2 := E1 ++ [q] with hE2
  have rd2 : ∀ k < ℓ, E2.getD k 0 = env.getD k 0 := fun k hk => by
    rw [hE2, sr2lvkdpx_getD_lo (by omega), rd1 _ hk]
  have hl2 : E2.length = ℓ + 2 := by simp [hE2, hl1]
  have g3 := Sr2lnkrexG.add (sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν)
    (env := E2) (k := lsF) (by omega) (by rw [rd2 _ hlsF, hsF]) (hle sF (by nlinarith)))
    (sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν)
    (env := E2) (k := lsO) (by omega) (by rw [rd2 _ hlsO, hsO]) (hle sO (by nlinarith))) (hle _ (by nlinarith))
  set E3 := E2 ++ [sF + sO] with hE3
  have rd3 : ∀ k < ℓ, E3.getD k 0 = env.getD k 0 := fun k hk => by
    rw [hE3, sr2lvkdpx_getD_lo (by omega), rd2 _ hk]
  have hl3 : E3.length = ℓ + 3 := by simp [hE3, hl2]
  have g4 := Sr2lnkrexG.add (sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν)
    (env := E3) (k := lcwF) (by omega) (by rw [rd3 _ hlF, hcwF]) (hle cwF (by nlinarith)))
    (sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν)
    (env := E3) (k := lcwO) (by omega) (by rw [rd3 _ hlO, hcwO]) (hle cwO (by nlinarith))) (hle _ (by nlinarith))
  set E4 := E3 ++ [cwF + cwO] with hE4
  have hl4 : E4.length = ℓ + 4 := by simp [hE4, hl3]
  have r4 : ∀ i < 4, E4.getD (ℓ + i) 0 = [a, q, sF + sO, cwF + cwO].getD i 0 := fun i _ => by
    rw [hE4, hE3, hE2, hE1]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    exact sr2lvkdpx_getD_hi hℓ
  have r4lo : ∀ k < ℓ, E4.getD k 0 = env.getD k 0 := fun k hk => by
    rw [hE4, sr2lvkdpx_getD_lo (by omega), rd3 _ hk]
  have va := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (env := E4) (k := ℓ)
    (by omega) (by simpa using r4 0 (by omega)) (hle a (by nlinarith))
  have vq := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (env := E4) (k := ℓ + 1)
    (by omega) (by simpa using r4 1 (by omega)) (hle q (by nlinarith))
  have vs := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (env := E4) (k := ℓ + 2)
    (by omega) (by simpa using r4 2 (by omega)) (hle (sF + sO) (by nlinarith))
  have vw := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (env := E4) (k := ℓ + 3)
    (by omega) (by simpa using r4 3 (by omega)) (hle (cwF + cwO) (by nlinarith))
  have gs := Sr2lnkrexG.tab (l := Sg) (sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν)
    (env := E4) (k := lj) (by omega) (by rw [r4lo _ hlj, hj]) hjW) tS1 tS2
  have hdw := Nat.div_le_self (a * (cwF + cwO)) q
  have hds := Nat.div_le_self (a * (sF + sO)) q
  have d1 := Sr2lnkrexG.div (Sr2lnkrexG.mul va vw (hle _ (by omega))) vq hq1 (hle _ (by omega))
  have d2 := Sr2lnkrexG.div (Sr2lnkrexG.mul va vs (hle _ (by omega))) vq hq1 (hle _ (by omega))
  have gp := Sr2lnkrexG.pow2 (Sr2lnkrexG.sub d1 d2)
    (hpw _ ((Nat.sub_le _ _).trans (hdw.trans (haw.trans (by omega)))))
  have hce := sr2lvkdpx_ceil_le (x := a * (sF + sO)) hq1
  have mq := Sr2lnkrexG.sub (Sr2lnkrexG.add (Sr2lnkrexG.mul va vs (hle _ (by omega))) vq
    (hle _ (by omega))) (Sr2lnkrexG.c (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (env := E4)
      (n := 1) (hle 1 (by omega)))
  have dq := Sr2lnkrexG.div mq vq hq1 (hle _ (by omega))
  have gq := Sr2lnkrexG.pow2 dq (hpw _ (hce.trans (has.trans (haw.trans (by omega)))))
  have ge := Sr2lnkrexG.eq gs (Sr2lnkrexG.c (W := W) (S := S) (PB := Z) (D := D) (ν := ν)
    (env := E4) (n := 1) (hle 1 (by omega))) (fun _ => gp) (fun _ => gq)
  have := Sr2lnkrexG.lett g1 (Sr2lnkrexG.lett g2 (Sr2lnkrexG.lett g3 (Sr2lnkrexG.lett g4 ge)))
  unfold sr2lvkdpxFacJ
  refine ⟨by rw [this.1]; rfl, this.2.1, le_trans this.2.2 ?_⟩
  unfold sr2lvkdpxTFJ srDivNatSteps
  have hX1 : a * (cwF + cwO) / q ≤ Kf * (2 * wm) := hdw.trans haw
  have hX2 : a * (sF + sO) / q ≤ Kf * (2 * wm) := hds.trans (has.trans haw)
  have hX3 : (a * (sF + sO) + q - 1) / q ≤ Kf * (2 * wm) := hce.trans (has.trans haw)
  have hX12 : a * (cwF + cwO) / q - a * (sF + sO) / q ≤ Kf * (2 * wm) := (Nat.sub_le _ _).trans hX1
  have hK : 200 * (Kf * (2 * wm)) ≤ 400 * Kf * (wm + 1) := by nlinarith
  rw [hT.lenA, hT.lenQ, hT.lenS]
  simp only [max_def]
  split_ifs <;> omega

theorem sr2lvkdpx_tab_mem {l : List ℕ} {j : ℕ} (h : j < l.length) : l.getD j 0 ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem _

/-- The joint factor value as a function of the unit. -/
def sr2lvkdpxFJf (A Q Sg : List ℕ) (j cwF cwO sF sO : ℕ) : ℕ :=
  sr2lvkdpxFJv (A.getD j 0) (Q.getD j 0) (Sg.getD j 0) (sF + sO) (cwF + cwO)

/-- The separate factor value as a function of the unit. -/
def sr2lvkdpxFSf (A Q Sg : List ℕ) (j cwF cwO sF sO : ℕ) : ℕ :=
  sr2lvkdpxFSv (A.getD j 0) (Q.getD j 0) (Sg.getD j 0) sF sO cwF cwO

/-- **The joint factor meets `Sr2lvkdpxFacOk`.** -/
theorem sr2lvkdpx_facJ_ok {A Q Sg : List ℕ} {nb Kf wm : ℕ} (n : ℕ)
    (hT : Sr2lvkdpxTabOk A Q Sg nb Kf) (hWY : (sr2lvkdpxWY Kf wm : ℤ) ≤ W) :
    Sr2lvkdpxFacOk W S Z D ν nb (sr2lvkdpxFacJ A Q Sg) (sr2lvkdpxFJf A Q Sg) n wm Kf
      (sr2lvkdpxTFJ nb Kf wm) := by
  refine ⟨fun E' j cwF cwO sF sO hl hj hF hO hsF hsO hjn h1 h2 h3 h4 =>
    sr2lvkdpx_facJ_G hT hl (by omega) hj hF hO hsF hsO hjn h1 h2 h3 h4 hWY,
    fun j cwF cwO sF sO hjn h1 h2 => ?_⟩
  have hjq : j < Q.length := by rw [hT.lenQ]; exact hjn
  have hja : j < A.length := by rw [hT.lenA]; exact hjn
  exact sr2lvkdpx_fj_le (hT.q _ (sr2lvkdpx_tab_mem hjq)).1 (by omega)
    (hT.a _ (sr2lvkdpx_tab_mem hja))

set_option maxHeartbeats 4000000 in
theorem sr2lvkdpx_facS_G {A Q Sg : List ℕ} {nb Kf wm : ℕ} {env : List ℕ}
    {lj lcwF lcwO lsF lsO ℓ j cwF cwO sF sO : ℕ} (hT : Sr2lvkdpxTabOk A Q Sg nb Kf)
    (hℓ : env.length = ℓ) (hl : lj < ℓ ∧ lcwF < ℓ ∧ lcwO < ℓ ∧ lsF < ℓ ∧ lsO < ℓ)
    (hj : env.getD lj 0 = j) (hcwF : env.getD lcwF 0 = cwF) (hcwO : env.getD lcwO 0 = cwO)
    (hsF : env.getD lsF 0 = sF) (hsO : env.getD lsO 0 = sO) (hjn : j < nb)
    (hsF' : sF ≤ cwF) (hsO' : sO ≤ cwO) (hwF : cwF ≤ wm) (hwO : cwO ≤ wm)
    (hWY : (sr2lvkdpxWY Kf wm : ℤ) ≤ W) :
    Sr2lnkrexG W S Z D ν (sr2lvkdpxFacS A Q Sg lj lcwF lcwO lsF lsO ℓ) env
      (sr2lvkdpxFSf A Q Sg j cwF cwO sF sO) (sr2lvkdpxTFJ nb Kf wm) := by
  obtain ⟨hlj, hlF, hlO, hlsF, hlsO⟩ := hl
  have hle : ∀ y, y ≤ Kf * (2 * wm) + 2 * Kf + 2 → (y : ℤ) ≤ W := fun y hy =>
    le_trans (by exact_mod_cast (sr2lvkdpx_wy_big Kf wm hy).2) hWY
  have hpw : ∀ y, y ≤ Kf * (2 * wm) + 2 * Kf + 2 → ((2 ^ y + y + 1 : ℕ) : ℤ) ≤ W := fun y hy =>
    le_trans (by exact_mod_cast (sr2lvkdpx_wy_big Kf wm hy).1) hWY
  have hja : j < A.length := by rw [hT.lenA]; exact hjn
  have hjq : j < Q.length := by rw [hT.lenQ]; exact hjn
  have haK : A.getD j 0 ≤ Kf := hT.a _ (sr2lvkdpx_tab_mem hja)
  obtain ⟨hq1, hqK⟩ := hT.q (Q.getD j 0) (sr2lvkdpx_tab_mem hjq)
  set a := A.getD j 0 with ha
  set q := Q.getD j 0 with hq
  have hwm : a * wm ≤ Kf * wm := Nat.mul_le_mul_right _ haK
  have h2w : Kf * (2 * wm) = Kf * wm + Kf * wm := by ring
  have hF1 : a * cwF ≤ Kf * wm := (Nat.mul_le_mul_left _ hwF).trans hwm
  have hO1 : a * cwO ≤ Kf * wm := (Nat.mul_le_mul_left _ hwO).trans hwm
  have hF2 : a * sF ≤ a * cwF := Nat.mul_le_mul_left _ hsF'
  have hO2 : a * sO ≤ a * cwO := Nat.mul_le_mul_left _ hsO'
  have hjW : (j : ℤ) ≤ W := hle _ (by have := hT.nb; nlinarith)
  have tW : ∀ (l : List ℕ), (∀ x ∈ l, x ≤ Kf) → l.length = nb → (∀ y ∈ l, (y : ℤ) ≤ W) ∧
      (l.length : ℤ) ≤ W := fun l hl hn =>
    ⟨fun y hy => hle _ (by have := hl y hy; nlinarith), hle _ (by have := hT.nb; nlinarith)⟩
  obtain ⟨tA1, tA2⟩ := tW A hT.a hT.lenA
  obtain ⟨tQ1, tQ2⟩ := tW Q (fun x hx => (hT.q x hx).2) hT.lenQ
  obtain ⟨tS1, tS2⟩ := tW Sg (fun x hx => le_trans (hT.s x hx) (by
    have := hT.nb; have : 1 ≤ nb := by omega
    omega)) hT.lenS
  have g1 := Sr2lnkrexG.tab (l := A) (sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν)
    (k := lj) (by omega) hj hjW) tA1 tA2
  set E1 := env ++ [a] with hE1
  have rd1 : ∀ k < ℓ, E1.getD k 0 = env.getD k 0 := fun k hk => sr2lvkdpx_getD_lo (by omega)
  have hl1 : E1.length = ℓ + 1 := by simp [hE1, hℓ]
  have g2 := Sr2lnkrexG.tab (l := Q) (sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν)
    (env := E1) (k := lj) (by omega) (by rw [rd1 _ hlj, hj]) hjW) tQ1 tQ2
  set E2 := E1 ++ [q] with hE2
  have hl2 : E2.length = ℓ + 2 := by simp [hE2, hl1]
  have r2 : ∀ k < ℓ, E2.getD k 0 = env.getD k 0 := fun k hk => by
    rw [hE2, sr2lvkdpx_getD_lo (by omega), rd1 _ hk]
  have va := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (env := E2) (k := ℓ)
    (by omega) (by rw [hE2, sr2lvkdpx_getD_lo (by omega)]; exact sr2lvkdpx_getD_last hℓ a)
    (hle a (by nlinarith))
  have vq := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (env := E2) (k := ℓ + 1)
    (by omega) (sr2lvkdpx_getD_last hl1 q) (hle q (by nlinarith))
  have rv : ∀ {k x}, k < ℓ → env.getD k 0 = x → x ≤ wm →
      Sr2lnkrexG W S Z D ν (.v k) E2 x 15 := fun {k x} hk hx hxw =>
    sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (env := E2) (k := k)
      (by omega) (by rw [r2 _ hk, hx]) (hle x (by nlinarith))
  have dv : ∀ {k x}, k < ℓ → env.getD k 0 = x → x ≤ wm → a * x ≤ Kf * wm →
      Sr2lnkrexG W S Z D ν (.div (.mul (.v ℓ) (.v k)) (.v (ℓ + 1))) E2 (a * x / q)
        (125 + 30 * (a * x / q)) := fun {k x} hk hx hxw hax => by
    have := Sr2lnkrexG.div (Sr2lnkrexG.mul va (rv hk hx hxw) (hle _ (by omega))) vq hq1
      (hle _ (by omega))
    exact this.mono (by unfold srDivNatSteps; omega)
  have dFw := dv hlF hcwF hwF hF1
  have dFs := dv hlsF hsF (by omega) (hF2.trans hF1)
  have dOw := dv hlO hcwO hwO hO1
  have dOs := dv hlsO hsO (by omega) (hO2.trans hO1)
  have k1 := Nat.div_le_self (a * cwF) q
  have k2 := Nat.div_le_self (a * cwO) q
  have e1 : a * cwF / q - a * sF / q ≤ Kf * wm := (Nat.sub_le _ _).trans (k1.trans hF1)
  have e2 : a * cwO / q - a * sO / q ≤ Kf * wm := (Nat.sub_le _ _).trans (k2.trans hO1)
  have gx := Sr2lnkrexG.add (Sr2lnkrexG.sub dFw dFs) (Sr2lnkrexG.sub dOw dOs)
    (hle _ (by omega))
  have gp := Sr2lnkrexG.pow2 gx (hpw _ (by omega))
  have gs := Sr2lnkrexG.tab (l := Sg) (sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν)
    (env := E2) (k := lj) (by omega) (by rw [r2 _ hlj, hj]) hjW) tS1 tS2
  have c1 := Sr2lnkrexG.c (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (env := E2) (n := 1)
    (hle 1 (by omega))
  have ge := Sr2lnkrexG.eq gs c1 (fun _ => gp) (fun _ => c1)
  have := Sr2lnkrexG.lett g1 (Sr2lnkrexG.lett g2 ge)
  unfold sr2lvkdpxFacS
  refine ⟨by rw [this.1]; rfl, this.2.1, le_trans this.2.2 ?_⟩
  unfold sr2lvkdpxTFJ
  have kF := Nat.div_le_self (a * sF) q
  have kO := Nat.div_le_self (a * sO) q
  have hK : 180 * (Kf * wm) ≤ 400 * Kf * (wm + 1) := by nlinarith
  rw [hT.lenA, hT.lenQ, hT.lenS]
  simp only [max_def]
  split_ifs <;> omega

/-- **The separate factor meets `Sr2lvkdpxFacOk`.** -/
theorem sr2lvkdpx_facS_ok {A Q Sg : List ℕ} {nb Kf wm : ℕ} (n : ℕ)
    (hT : Sr2lvkdpxTabOk A Q Sg nb Kf) (hWY : (sr2lvkdpxWY Kf wm : ℤ) ≤ W) :
    Sr2lvkdpxFacOk W S Z D ν nb (sr2lvkdpxFacS A Q Sg) (sr2lvkdpxFSf A Q Sg) n wm Kf
      (sr2lvkdpxTFJ nb Kf wm) := by
  refine ⟨fun E' j cwF cwO sF sO hl hj hF hO hsF hsO hjn h1 h2 h3 h4 =>
    sr2lvkdpx_facS_G hT hl (by omega) hj hF hO hsF hsO hjn h1 h2 h3 h4 hWY,
    fun j cwF cwO sF sO hjn h1 h2 => ?_⟩
  have hja : j < A.length := by rw [hT.lenA]; exact hjn
  exact sr2lvkdpx_fs_le h1 h2 (hT.a _ (sr2lvkdpx_tab_mem hja))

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
# Dense visible kind RAM, pe: windows of tag words (`ModSr2LayVisKindDenseRamPeWn`)

Prefix `sr2lvkdpe`. Generic. A word of `NF + NO` bits is cut into an `F` part (`NF = Σ_j sF j`
bits) and an `O` part; section `j` of each part is cut into cells `c < C` of widths
`cw j c` (`Σ_c cw j c = s j`). Unit `p = (j, c)` reads the `F` window `winF x p` and the `O`
window `winO x p`.

* `sr2lvkdpe_digits_nested`: sums of products over windows factor.
* `sr2lvkdpe_win_bij`: summing over words is summing over window tuples.
* `sr2lvkdpe_cyl_iff`: the low `r` bits of a word are fixed iff every window has its fixed low bits.
* **`sr2lvkdpe_pair_fac`**: the sum over two cylinders of a product over units of functions of
  the four windows is the product over units of the sums over the compatible window values.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Win

variable {nb C : ℕ}

/-- Offset of unit `p` in a part. -/
def sr2lvkdpeOff (s : Fin nb → ℕ) (cw : Fin nb → Fin C → ℕ) (p : Fin nb × Fin C) : ℕ :=
  sr2lvkdOff s p.1 + sr2lvkdOff (cw p.1) p.2

/-- The window of unit `p` of a part. -/
def sr2lvkdpeWin (s : Fin nb → ℕ) (cw : Fin nb → Fin C → ℕ) (x : ℕ) (p : Fin nb × Fin C) : ℕ :=
  x / 2 ^ sr2lvkdpeOff s cw p % 2 ^ cw p.1 p.2

theorem sr2lvkdpe_off_le (s : Fin nb → ℕ) (cw : Fin nb → Fin C → ℕ)
    (hcw : ∀ j, ∑ c, cw j c = s j) (p : Fin nb × Fin C) :
    sr2lvkdpeOff s cw p + cw p.1 p.2 ≤ ∑ j, s j := by
  have h1 := sr2lvkd_off_add_le (cw p.1) p.2
  have h2 := sr2lvkd_off_add_le s p.1
  rw [hcw] at h1
  unfold sr2lvkdpeOff; omega

theorem sr2lvkdpe_win_eq (s : Fin nb → ℕ) (cw : Fin nb → Fin C → ℕ)
    (hcw : ∀ j, ∑ c, cw j c = s j) (x : ℕ) (p : Fin nb × Fin C) :
    sr2lvkdpeWin s cw x p = x / 2 ^ sr2lvkdOff s p.1 % 2 ^ s p.1 / 2 ^ sr2lvkdOff (cw p.1) p.2 %
      2 ^ cw p.1 p.2 := by
  have h1 := sr2lvkd_off_add_le (cw p.1) p.2
  rw [hcw] at h1
  rw [sr2lvcm_field_field _ _ _ _ _ h1, Nat.div_div_eq_div_mul, ← pow_add]
  rfl

/-- **Nested bit fields are independent.** -/
theorem sr2lvkdpe_digits_nested (s : Fin nb → ℕ) (cw : Fin nb → Fin C → ℕ)
    (hcw : ∀ j, ∑ c, cw j c = s j) (g : Fin nb × Fin C → ℕ → ℝ) :
    ∑ x ∈ range (2 ^ ∑ j, s j), ∏ p, g p (sr2lvkdpeWin s cw x p) =
      ∏ p, ∑ a ∈ range (2 ^ cw p.1 p.2), g p a := by
  simp_rw [Fintype.prod_prod_type, sr2lvkdpe_win_eq s cw hcw]
  rw [sr2lvcm_digits s (fun j y => ∏ c, g (j, c) (y / 2 ^ sr2lvkdOff (cw j) c % 2 ^ cw j c))]
  refine prod_congr rfl fun j _ => ?_
  rw [← hcw j]
  exact sr2lvcm_digits (cw j) (fun c a => g (j, c) a)

theorem sr2lvkdpe_win_lt (s : Fin nb → ℕ) (cw : Fin nb → Fin C → ℕ) (x : ℕ) (p : Fin nb × Fin C) :
    sr2lvkdpeWin s cw x p ∈ range (2 ^ cw p.1 p.2) :=
  mem_range.2 (Nat.mod_lt _ (by positivity))

/-- **Words are window tuples.** -/
theorem sr2lvkdpe_win_bij (s : Fin nb → ℕ) (cw : Fin nb → Fin C → ℕ)
    (hcw : ∀ j, ∑ c, cw j c = s j) (H : (Fin nb × Fin C → ℕ) → ℝ) :
    ∑ x ∈ range (2 ^ ∑ j, s j), H (sr2lvkdpeWin s cw x) =
      ∑ t ∈ Fintype.piFinset (fun p : Fin nb × Fin C => range (2 ^ cw p.1 p.2)), H t := by
  have e1 : ∀ x, H (sr2lvkdpeWin s cw x) =
      ∑ t ∈ Fintype.piFinset (fun p : Fin nb × Fin C => range (2 ^ cw p.1 p.2)),
        H t * ∏ p, (if sr2lvkdpeWin s cw x p = t p then (1 : ℝ) else 0) := by
    intro x
    rw [sum_eq_single (sr2lvkdpeWin s cw x)]
    · simp
    · intro t _ ht
      have : ∃ p, sr2lvkdpeWin s cw x p ≠ t p := by
        by_contra hc; push_neg at hc; exact ht (funext hc).symm
      obtain ⟨p, hp⟩ := this
      rw [prod_eq_zero (mem_univ p) (by simp [hp]), mul_zero]
    · intro h
      exact absurd (Fintype.mem_piFinset.2 fun p => sr2lvkdpe_win_lt s cw x p) h
  rw [sum_congr rfl fun x _ => e1 x, sum_comm]
  refine sum_congr rfl fun t ht => ?_
  rw [← mul_sum, sr2lvkdpe_digits_nested s cw hcw (fun p a => if a = t p then (1 : ℝ) else 0)]
  rw [prod_eq_one, mul_one]
  intro p _
  have := Fintype.mem_piFinset.1 ht p
  rw [sum_ite_eq']
  simp [this]

end Win

/-! ## Two parts -/

section Two

variable {nb C : ℕ} (sF sO : Fin nb → ℕ) (cwF cwO : Fin nb → Fin C → ℕ)

/-- The `F` window of a word. -/
def sr2lvkdpeWF (x : ℕ) : Fin nb × Fin C → ℕ := sr2lvkdpeWin sF cwF x

/-- The `O` window of a word (after the `NF` low bits). -/
def sr2lvkdpeWO (x : ℕ) : Fin nb × Fin C → ℕ := sr2lvkdpeWin sO cwO (x / 2 ^ ∑ j, sF j)

theorem sr2lvkdpe_WF_low (hcw : ∀ j, ∑ c, cwF j c = sF j) {x₀ : ℕ} (x₁ : ℕ) :
    sr2lvkdpeWF sF cwF (x₀ + 2 ^ (∑ j, sF j) * x₁) = sr2lvkdpeWF sF cwF x₀ := by
  funext p
  exact sr2lvcm_field_low _ (sr2lvkdpe_off_le sF cwF hcw p)

theorem sr2lvkdpe_WO_high {x₀ : ℕ} (hx : x₀ < 2 ^ ∑ j, sF j) (x₁ : ℕ) :
    sr2lvkdpeWO sF sO cwO (x₀ + 2 ^ (∑ j, sF j) * x₁) = sr2lvkdpeWin sO cwO x₁ := by
  unfold sr2lvkdpeWO
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, zero_add]

/-- **Words of two parts are pairs of window tuples.** -/
theorem sr2lvkdpe_win_bij2 (hF : ∀ j, ∑ c, cwF j c = sF j) (hO : ∀ j, ∑ c, cwO j c = sO j)
    (H : (Fin nb × Fin C → ℕ) → (Fin nb × Fin C → ℕ) → ℝ) :
    ∑ x ∈ range (2 ^ (∑ j, sF j + ∑ j, sO j)), H (sr2lvkdpeWF sF cwF x) (sr2lvkdpeWO sF sO cwO x) =
      ∑ tF ∈ Fintype.piFinset (fun p : Fin nb × Fin C => range (2 ^ cwF p.1 p.2)),
        ∑ tO ∈ Fintype.piFinset (fun p : Fin nb × Fin C => range (2 ^ cwO p.1 p.2)), H tF tO := by
  rw [pow_add, sr2lvcm_sum_range_mul, sum_comm]
  rw [← sr2lvkdpe_win_bij sF cwF hF]
  refine sum_congr rfl fun x₀ hx₀ => ?_
  rw [← sr2lvkdpe_win_bij sO cwO hO]
  refine sum_congr rfl fun x₁ _ => ?_
  rw [sr2lvkdpe_WF_low sF cwF hF, sr2lvkdpe_WO_high sF sO cwO (mem_range.1 hx₀)]
  rfl

end Two

/-! ## Covering -/

theorem sr2lvkdpe_cover : ∀ {K : ℕ} (w : Fin K → ℕ) {i : ℕ}, i < ∑ k, w k →
    ∃ k, sr2lvkdOff w k ≤ i ∧ i < sr2lvkdOff w k + w k
  | 0, w, i, h => by simp at h
  | K + 1, w, i, h => by
    rw [Fin.sum_univ_castSucc] at h
    by_cases hi : i < ∑ k : Fin K, w k.castSucc
    · obtain ⟨k, h1, h2⟩ := sr2lvkdpe_cover (fun k : Fin K => w k.castSucc) hi
      exact ⟨k.castSucc, by rw [sr2lvcm_off_castSucc]; exact h1,
        by rw [sr2lvcm_off_castSucc]; exact h2⟩
    · exact ⟨Fin.last K, by rw [sr2lvcm_off_last]; omega, by rw [sr2lvcm_off_last]; omega⟩

theorem sr2lvkdpe_cover2 {nb C : ℕ} (s : Fin nb → ℕ) (cw : Fin nb → Fin C → ℕ)
    (hcw : ∀ j, ∑ c, cw j c = s j) {i : ℕ} (hi : i < ∑ j, s j) :
    ∃ p : Fin nb × Fin C, sr2lvkdpeOff s cw p ≤ i ∧ i < sr2lvkdpeOff s cw p + cw p.1 p.2 := by
  obtain ⟨j, h1, h2⟩ := sr2lvkdpe_cover s hi
  obtain ⟨c, h3, h4⟩ := sr2lvkdpe_cover (cw j) (i := i - sr2lvkdOff s j) (by rw [hcw]; omega)
  exact ⟨(j, c), by unfold sr2lvkdpeOff; simp only; omega,
    by unfold sr2lvkdpeOff; simp only; omega⟩

/-- A bit of a window is a bit of the word. -/
theorem sr2lvkdpe_win_bit (x o w q : ℕ) (hq : q < w) :
    x / 2 ^ o % 2 ^ w / 2 ^ q % 2 = x / 2 ^ (o + q) % 2 := by
  have h := sr2lvcm_field_field x o w q 1 (by omega)
  rw [pow_one] at h
  rw [h, Nat.div_div_eq_div_mul, ← pow_add]

section Cyl

variable {nb C : ℕ} (sF sO : Fin nb → ℕ) (cwF cwO : Fin nb → Fin C → ℕ)

/-- The fixed bits of the `F` window of unit `p` (of `r` fixed low bits). -/
def sr2lvkdpeCF (r : ℕ) (p : Fin nb × Fin C) : ℕ :=
  min (cwF p.1 p.2) (r - sr2lvkdpeOff sF cwF p)

/-- The fixed bits of the `O` window of unit `p`. -/
def sr2lvkdpeCO (r : ℕ) (p : Fin nb × Fin C) : ℕ :=
  min (cwO p.1 p.2) (r - (∑ j, sF j + sr2lvkdpeOff sO cwO p))

/-- **The cylinder through the windows.** -/
theorem sr2lvkdpe_cyl_iff (hF : ∀ j, ∑ c, cwF j c = sF j) (hO : ∀ j, ∑ c, cwO j c = sO j)
    {r : ℕ} (hr : r ≤ ∑ j, sF j + ∑ j, sO j) (d : ℕ → ℕ) (x : ℕ) :
    (∀ q < r, x / 2 ^ q % 2 = d q) ↔
      ∀ p, (∀ q < sr2lvkdpeCF sF cwF r p,
          sr2lvkdpeWF sF cwF x p / 2 ^ q % 2 = d (sr2lvkdpeOff sF cwF p + q)) ∧
        (∀ q < sr2lvkdpeCO sF sO cwO r p, sr2lvkdpeWO sF sO cwO x p / 2 ^ q % 2 =
          d (∑ j, sF j + sr2lvkdpeOff sO cwO p + q)) := by
  constructor
  · intro h p
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · unfold sr2lvkdpeCF at hq
      unfold sr2lvkdpeWF sr2lvkdpeWin
      rw [sr2lvkdpe_win_bit _ _ _ _ (lt_of_lt_of_le hq (min_le_left _ _))]
      exact h _ (by have := lt_of_lt_of_le hq (min_le_right _ _); omega)
    · unfold sr2lvkdpeCO at hq
      unfold sr2lvkdpeWO sr2lvkdpeWin
      rw [sr2lvkdpe_win_bit _ _ _ _ (lt_of_lt_of_le hq (min_le_left _ _)),
        Nat.div_div_eq_div_mul, ← pow_add, ← add_assoc]
      exact h _ (by have := lt_of_lt_of_le hq (min_le_right _ _); omega)
  · intro h q hq
    by_cases hqF : q < ∑ j, sF j
    · obtain ⟨p, h1, h2⟩ := sr2lvkdpe_cover2 sF cwF hF hqF
      have e := (h p).1 (q - sr2lvkdpeOff sF cwF p) (by unfold sr2lvkdpeCF; rw [lt_min_iff]; omega)
      unfold sr2lvkdpeWF sr2lvkdpeWin at e
      rw [sr2lvkdpe_win_bit _ _ _ _ (by omega), show sr2lvkdpeOff sF cwF p +
        (q - sr2lvkdpeOff sF cwF p) = q by omega] at e
      exact e
    · obtain ⟨p, h1, h2⟩ := sr2lvkdpe_cover2 sO cwO hO (i := q - ∑ j, sF j) (by omega)
      have e := (h p).2 (q - ∑ j, sF j - sr2lvkdpeOff sO cwO p)
        (by unfold sr2lvkdpeCO; rw [lt_min_iff]; omega)
      unfold sr2lvkdpeWO sr2lvkdpeWin at e
      rw [sr2lvkdpe_win_bit _ _ _ _ (by omega), Nat.div_div_eq_div_mul, ← pow_add,
        show ∑ j, sF j + (sr2lvkdpeOff sO cwO p + (q - ∑ j, sF j - sr2lvkdpeOff sO cwO p)) = q
          by omega,
        show ∑ j, sF j + sr2lvkdpeOff sO cwO p + (q - ∑ j, sF j - sr2lvkdpeOff sO cwO p) = q
          by omega] at e
      exact e

/-- The compatible `F` window values of unit `p`. -/
def sr2lvkdpeAF (r : ℕ) (d : ℕ → ℕ) (p : Fin nb × Fin C) : Finset ℕ :=
  sr2lvkdpeCmp (cwF p.1 p.2) (sr2lvkdpeCF sF cwF r p) fun q => d (sr2lvkdpeOff sF cwF p + q)

/-- The compatible `O` window values of unit `p`. -/
def sr2lvkdpeAO (r : ℕ) (d : ℕ → ℕ) (p : Fin nb × Fin C) : Finset ℕ :=
  sr2lvkdpeCmp (cwO p.1 p.2) (sr2lvkdpeCO sF sO cwO r p)
    fun q => d (∑ j, sF j + sr2lvkdpeOff sO cwO p + q)

/-- The cylinder indicator as a product over units. -/
theorem sr2lvkdpe_cyl_ind (hF : ∀ j, ∑ c, cwF j c = sF j) (hO : ∀ j, ∑ c, cwO j c = sO j)
    {r : ℕ} (hr : r ≤ ∑ j, sF j + ∑ j, sO j) (d : ℕ → ℕ) (x : ℕ) :
    (if (∀ q < r, x / 2 ^ q % 2 = d q) then (1 : ℝ) else 0) =
      ∏ p, ((if sr2lvkdpeWF sF cwF x p ∈ sr2lvkdpeAF sF cwF r d p then (1 : ℝ) else 0) *
        (if sr2lvkdpeWO sF sO cwO x p ∈ sr2lvkdpeAO sF sO cwO r d p then (1 : ℝ) else 0)) := by
  have hm : ∀ p, sr2lvkdpeWF sF cwF x p ∈ range (2 ^ cwF p.1 p.2) ∧
      sr2lvkdpeWO sF sO cwO x p ∈ range (2 ^ cwO p.1 p.2) :=
    fun p => ⟨sr2lvkdpe_win_lt _ _ _ _, sr2lvkdpe_win_lt _ _ _ _⟩
  have hiff := sr2lvkdpe_cyl_iff sF sO cwF cwO hF hO hr d x
  by_cases h : ∀ q < r, x / 2 ^ q % 2 = d q
  · rw [if_pos h]; symm
    refine prod_eq_one fun p _ => ?_
    have h' := (hiff.1 h) p
    rw [if_pos, if_pos, mul_one]
    · simp only [sr2lvkdpeAO, sr2lvkdpeCmp, mem_filter]; exact ⟨(hm p).2, h'.2⟩
    · simp only [sr2lvkdpeAF, sr2lvkdpeCmp, mem_filter]; exact ⟨(hm p).1, h'.1⟩
  · rw [if_neg h]; symm
    have : ¬ ∀ p, _ := fun h' => h (hiff.2 h')
    push_neg at this
    obtain ⟨p, hp⟩ := this
    refine prod_eq_zero (mem_univ p) ?_
    by_cases h1 : ∀ q < sr2lvkdpeCF sF cwF r p,
        sr2lvkdpeWF sF cwF x p / 2 ^ q % 2 = d (sr2lvkdpeOff sF cwF p + q)
    · have h2 := hp h1
      have hn : sr2lvkdpeWO sF sO cwO x p ∉ sr2lvkdpeAO sF sO cwO r d p := by
        simp only [sr2lvkdpeAO, sr2lvkdpeCmp, mem_filter, not_and]
        intro _ h3; obtain ⟨q, hq, hq'⟩ := h2; exact hq' (h3 q hq)
      simp [hn]
    · have hn : sr2lvkdpeWF sF cwF x p ∉ sr2lvkdpeAF sF cwF r d p := by
        simp only [sr2lvkdpeAF, sr2lvkdpeCmp, mem_filter, not_and]
        intro _ h3; exact h1 h3
      simp [hn]

/-- **Pair sums over two cylinders factor over units.** -/
theorem sr2lvkdpe_pair_fac (hF : ∀ j, ∑ c, cwF j c = sF j) (hO : ∀ j, ∑ c, cwO j c = sO j)
    {r₁ r₂ : ℕ} (hr₁ : r₁ ≤ ∑ j, sF j + ∑ j, sO j) (hr₂ : r₂ ≤ ∑ j, sF j + ∑ j, sO j)
    (d₁ d₂ : ℕ → ℕ) (τ : Fin nb × Fin C → ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ x ∈ sr2lvkdpeCmp (∑ j, sF j + ∑ j, sO j) r₁ d₁,
      ∑ y ∈ sr2lvkdpeCmp (∑ j, sF j + ∑ j, sO j) r₂ d₂,
        ∏ p, τ p (sr2lvkdpeWF sF cwF x p) (sr2lvkdpeWO sF sO cwO x p)
          (sr2lvkdpeWF sF cwF y p) (sr2lvkdpeWO sF sO cwO y p) =
      ∏ p, ∑ a₁ ∈ sr2lvkdpeAF sF cwF r₁ d₁ p, ∑ a₂ ∈ sr2lvkdpeAF sF cwF r₂ d₂ p,
        ∑ b₁ ∈ sr2lvkdpeAO sF sO cwO r₁ d₁ p, ∑ b₂ ∈ sr2lvkdpeAO sF sO cwO r₂ d₂ p,
          τ p a₁ b₁ a₂ b₂ := by
  set ψ : Fin nb × Fin C → ℕ → ℕ → ℕ → ℕ → ℝ := fun p a₁ b₁ a₂ b₂ =>
    ((if a₁ ∈ sr2lvkdpeAF sF cwF r₁ d₁ p then (1 : ℝ) else 0) *
      (if b₁ ∈ sr2lvkdpeAO sF sO cwO r₁ d₁ p then (1 : ℝ) else 0)) *
    (((if a₂ ∈ sr2lvkdpeAF sF cwF r₂ d₂ p then (1 : ℝ) else 0) *
      (if b₂ ∈ sr2lvkdpeAO sF sO cwO r₂ d₂ p then (1 : ℝ) else 0)) * τ p a₁ b₁ a₂ b₂) with hψ
  -- the left side over full words
  have hL : ∀ x, x ∈ range (2 ^ (∑ j, sF j + ∑ j, sO j)) → ∀ y,
      y ∈ range (2 ^ (∑ j, sF j + ∑ j, sO j)) →
      (if (∀ q < r₁, x / 2 ^ q % 2 = d₁ q) then (1 : ℝ) else 0) *
        ((if (∀ q < r₂, y / 2 ^ q % 2 = d₂ q) then (1 : ℝ) else 0) *
          ∏ p, τ p (sr2lvkdpeWF sF cwF x p) (sr2lvkdpeWO sF sO cwO x p)
            (sr2lvkdpeWF sF cwF y p) (sr2lvkdpeWO sF sO cwO y p)) =
      ∏ p, ψ p (sr2lvkdpeWF sF cwF x p) (sr2lvkdpeWO sF sO cwO x p)
        (sr2lvkdpeWF sF cwF y p) (sr2lvkdpeWO sF sO cwO y p) := by
    intro x _ y _
    rw [sr2lvkdpe_cyl_ind sF sO cwF cwO hF hO hr₁ d₁ x,
      sr2lvkdpe_cyl_ind sF sO cwF cwO hF hO hr₂ d₂ y, ← prod_mul_distrib, ← prod_mul_distrib]
  have hlhs : ∑ x ∈ sr2lvkdpeCmp (∑ j, sF j + ∑ j, sO j) r₁ d₁,
      ∑ y ∈ sr2lvkdpeCmp (∑ j, sF j + ∑ j, sO j) r₂ d₂,
        ∏ p, τ p (sr2lvkdpeWF sF cwF x p) (sr2lvkdpeWO sF sO cwO x p)
          (sr2lvkdpeWF sF cwF y p) (sr2lvkdpeWO sF sO cwO y p) =
      ∑ x ∈ range (2 ^ (∑ j, sF j + ∑ j, sO j)), ∑ y ∈ range (2 ^ (∑ j, sF j + ∑ j, sO j)),
        ∏ p, ψ p (sr2lvkdpeWF sF cwF x p) (sr2lvkdpeWO sF sO cwO x p)
          (sr2lvkdpeWF sF cwF y p) (sr2lvkdpeWO sF sO cwO y p) := by
    unfold sr2lvkdpeCmp
    rw [sum_filter]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_filter, ← sum_congr rfl (hL x hx), ← mul_sum]
    split_ifs with h
    · rw [one_mul]
      refine sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    · simp
  rw [hlhs]
  rw [sum_congr rfl fun x _ => sr2lvkdpe_win_bij2 sF sO cwF cwO hF hO
    (fun tF tO => ∏ p, ψ p (sr2lvkdpeWF sF cwF x p) (sr2lvkdpeWO sF sO cwO x p) (tF p) (tO p))]
  rw [sr2lvkdpe_win_bij2 sF sO cwF cwO hF hO (fun tF tO =>
    ∑ tF' ∈ Fintype.piFinset (fun p : Fin nb × Fin C => range (2 ^ cwF p.1 p.2)),
      ∑ tO' ∈ Fintype.piFinset (fun p : Fin nb × Fin C => range (2 ^ cwO p.1 p.2)),
        ∏ p, ψ p (tF p) (tO p) (tF' p) (tO' p))]
  -- the right side
  have hR : ∀ p, ∑ a₁ ∈ sr2lvkdpeAF sF cwF r₁ d₁ p, ∑ a₂ ∈ sr2lvkdpeAF sF cwF r₂ d₂ p,
        ∑ b₁ ∈ sr2lvkdpeAO sF sO cwO r₁ d₁ p, ∑ b₂ ∈ sr2lvkdpeAO sF sO cwO r₂ d₂ p,
          τ p a₁ b₁ a₂ b₂ =
      ∑ a₁ ∈ range (2 ^ cwF p.1 p.2), ∑ b₁ ∈ range (2 ^ cwO p.1 p.2),
        ∑ a₂ ∈ range (2 ^ cwF p.1 p.2), ∑ b₂ ∈ range (2 ^ cwO p.1 p.2), ψ p a₁ b₁ a₂ b₂ := by
    intro p
    have sAF : ∀ r d, sr2lvkdpeAF sF cwF r d p ⊆ range (2 ^ cwF p.1 p.2) :=
      fun r d => filter_subset _ _
    have sAO : ∀ r d, sr2lvkdpeAO sF sO cwO r d p ⊆ range (2 ^ cwO p.1 p.2) :=
      fun r d => filter_subset _ _
    have hsel : ∀ (A : Finset ℕ) (n : ℕ), A ⊆ range n → ∀ f : ℕ → ℝ,
        ∑ a ∈ A, f a = ∑ a ∈ range n, (if a ∈ A then (1 : ℝ) else 0) * f a := by
      intro A n hA f
      rw [← sum_subset hA (fun a _ ha => by simp [ha])]
      exact sum_congr rfl fun a ha => by simp [ha]
    simp_rw [hsel _ _ (sAF r₁ d₁), hsel _ _ (sAF r₂ d₂), hsel _ _ (sAO r₁ d₁),
      hsel _ _ (sAO r₂ d₂), mul_sum]
    refine sum_congr rfl fun a₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b₁ _ => ?_
    refine sum_congr rfl fun a₂ _ => ?_
    refine sum_congr rfl fun b₂ _ => ?_
    simp only [hψ]
    ring
  rw [prod_congr rfl fun p _ => hR p]
  simp only [Finset.prod_univ_sum]

end Cyl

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
# Dense visible kind pe: the dense factor sum as a cylinder pair sum (`ModSr2LayVisKindDenseRamPeDv`)

Prefix `sr2lvkdpx`. For a section geometry `G : Sr2lvkdGeo nb` with fields `sr2lvkdpxFG G`,
**`sr2lvkdpx_dsv_eq`**: the value `sr2lvkdpxDSv` of the expression `sr2lvkdpxDS`
(ModSr2LayVisKindDenseRamPeDs) is

`Σ_{x ∈ Cmp Bt R₁ d₁} Σ_{y ∈ Cmp Bt R₂ d₂} Π_{j} Π_{c} fac j (cwF j c) (cwO j c) (σF x y j c) (σO x y j c)`

with `σF`/`σO` the per-cell crossing counts (`sr2lvkdpxSF`/`SO`, literally `sr2lvkpSecFC`/`SecOC`).
**`sr2lvkdpx_geo_ok`** gives `Sr2lvkdpxGeoOk` from the memory facts.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {nb : ℕ}

/-- The six geometry fields `mF fF mO fO offF offO` of `G` as functions of a natural index. -/
def sr2lvkdpxFG (G : Sr2lvkdGeo nb) (k j : ℕ) : ℕ :=
  if h : j < nb then
    (match k with
      | 0 => G.mF ⟨j, h⟩
      | 1 => G.fF ⟨j, h⟩
      | 2 => G.mO ⟨j, h⟩
      | 3 => G.fO ⟨j, h⟩
      | 4 => G.offF ⟨j, h⟩
      | _ => G.offO ⟨j, h⟩)
  else 0

/-- The `F` crossing count of cell `c` of block `j` (= `sr2lvkpSecFC G x y j c`). -/
def sr2lvkdpxSF (G : Sr2lvkdGeo nb) (X₁ X₂ : ℕ) (j : Fin nb) (i : Fin (G.nc + 1)) : ℕ :=
  (sr2lvkdCell (G.mF j) (G.fF j) (G.nc + 1) (X₁ / 2 ^ G.offF j) i \
    sr2lvkdCell (G.mF j) (G.fF j) (G.nc + 1) (X₂ / 2 ^ G.offF j) i).card

/-- The `O` crossing count (= `sr2lvkpSecOC G x y j c`). -/
def sr2lvkdpxSO (G : Sr2lvkdGeo nb) (X₁ X₂ : ℕ) (j : Fin nb) (i : Fin (G.nc + 1)) : ℕ :=
  (sr2lvkdCell (G.mO j) (G.fO j) (G.nc + 1) (X₁ / 2 ^ (G.NF + G.offO j)) i \
    sr2lvkdCell (G.mO j) (G.fO j) (G.nc + 1) (X₂ / 2 ^ (G.NF + G.offO j)) i).card

/-- **The cylinder pair sum** of a unit factor. -/
def sr2lvkdpxCyl (G : Sr2lvkdGeo nb) (fac : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (R1 R2 : ℕ)
    (d1 d2 : ℕ → ℕ) : ℕ :=
  ∑ x ∈ sr2lvkdpeCmp G.Bt R1 d1, ∑ y ∈ sr2lvkdpeCmp G.Bt R2 d2,
    ∏ j : Fin nb, ∏ c : Fin (G.nc + 1),
      fac j (sr2lvkdCw (G.mF j) (G.fF j) (G.nc + 1) c) (sr2lvkdCw (G.mO j) (G.fO j) (G.nc + 1) c)
        (sr2lvkdpxSF G x y j c) (sr2lvkdpxSO G x y j c)

theorem sr2lvkdpx_FG (G : Sr2lvkdGeo nb) (j : Fin nb) :
    sr2lvkdpxFG G 0 j = G.mF j ∧ sr2lvkdpxFG G 1 j = G.fF j ∧ sr2lvkdpxFG G 2 j = G.mO j ∧
    sr2lvkdpxFG G 3 j = G.fO j ∧ sr2lvkdpxFG G 4 j = G.offF j ∧ sr2lvkdpxFG G 5 j = G.offO j := by
  simp [sr2lvkdpxFG, j.isLt]

/-- The window of a cell as a window of the word. -/
theorem sr2lvkdpx_cell_win (m f C : ℕ) (o x : ℕ) (i : Fin C) :
    sr2lvkdCell m f C (x / 2 ^ o) i =
      sr2lvkdUnrank (sr2lvkdCw m f C i) (sr2lvkdPart f C i)
        (x / 2 ^ (o + sr2lvkdOff (sr2lvkdCw m f C) i) % 2 ^ sr2lvkdCw m f C i) := by
  unfold sr2lvkdCell
  rw [Nat.div_div_eq_div_mul, ← pow_add]

set_option maxHeartbeats 4000000 in
/-- **The value of the dense factor sum.** -/
theorem sr2lvkdpx_dsv_eq (G : Sr2lvkdGeo nb) (fac : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) {R1 R2 : ℕ}
    {d1 d2 : ℕ → ℕ} (hR1 : R1 ≤ G.Bt) (hR2 : R2 ≤ G.Bt) (hd1 : ∀ q < R1, d1 q < 2)
    (hd2 : ∀ q < R2, d2 q < 2) :
    sr2lvkdpxDSv nb fac (sr2lvkdpxFG G) G.NF (G.nc + 1) R1 R2 d1 d2 =
      sr2lvkdpxCyl G fac R1 R2 d1 d2 := by
  set C := G.nc + 1 with hC
  have hC1 : 0 < C := by omega
  set cwF : Fin nb → Fin C → ℕ := fun j c => sr2lvkdCw (G.mF j) (G.fF j) C c with hcwF
  set cwO : Fin nb → Fin C → ℕ := fun j c => sr2lvkdCw (G.mO j) (G.fO j) C c with hcwO
  have hF : ∀ j, ∑ c, cwF j c = G.wF j := fun j => sr2lvkd_cw_sum _ _ _ hC1
  have hO : ∀ j, ∑ c, cwO j c = G.wO j := fun j => sr2lvkd_cw_sum _ _ _ hC1
  have hBt : G.Bt = ∑ j, G.wF j + ∑ j, G.wO j := rfl
  set τ : Fin nb × Fin C → ℕ → ℕ → ℕ → ℕ → ℝ := fun p a₁ b₁ a₂ b₂ =>
    (fac p.1 (cwF p.1 p.2) (cwO p.1 p.2)
      (sr2lvkdpeSg (cwF p.1 p.2) (sr2lvkdPart (G.fF p.1) C p.2) a₁ a₂)
      (sr2lvkdpeSg (cwO p.1 p.2) (sr2lvkdPart (G.fO p.1) C p.2) b₁ b₂) : ℝ) with hτ
  have hpf := sr2lvkdpe_pair_fac G.wF G.wO cwF cwO hF hO (r₁ := R1) (r₂ := R2)
    (by rw [← hBt]; exact hR1) (by rw [← hBt]; exact hR2) d1 d2 τ
  apply Nat.cast_injective (R := ℝ)
  -- the left side of `pair_fac` is the cylinder sum
  have hL : ((sr2lvkdpxCyl G fac R1 R2 d1 d2 : ℕ) : ℝ) =
      ∑ x ∈ sr2lvkdpeCmp (∑ j, G.wF j + ∑ j, G.wO j) R1 d1,
        ∑ y ∈ sr2lvkdpeCmp (∑ j, G.wF j + ∑ j, G.wO j) R2 d2,
          ∏ p, τ p (sr2lvkdpeWF G.wF cwF x p) (sr2lvkdpeWO G.wF G.wO cwO x p)
            (sr2lvkdpeWF G.wF cwF y p) (sr2lvkdpeWO G.wF G.wO cwO y p) := by
    unfold sr2lvkdpxCyl
    rw [← hBt]
    push_cast
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [Fintype.prod_prod_type]
    refine prod_congr rfl fun j _ => prod_congr rfl fun c _ => ?_
    simp only [hτ]
    congr 2
    · unfold sr2lvkdpxSF sr2lvkdpeSg sr2lvkdpeWF sr2lvkdpeWin sr2lvkdpeOff
      rw [sr2lvkdpx_cell_win, sr2lvkdpx_cell_win]
      rfl
    · unfold sr2lvkdpxSO sr2lvkdpeSg sr2lvkdpeWO sr2lvkdpeWin sr2lvkdpeOff
      rw [sr2lvkdpx_cell_win, sr2lvkdpx_cell_win, Nat.div_div_eq_div_mul, ← pow_add,
        Nat.div_div_eq_div_mul, ← pow_add]
      simp only [Nat.add_assoc]
      rfl
  rw [hL, hpf]
  -- the right side: units
  unfold sr2lvkdpxDSv
  push_cast
  rw [Fintype.prod_prod_type, ← Fin.prod_univ_eq_prod_range]
  refine prod_congr rfl fun j _ => ?_
  rw [← Fin.prod_univ_eq_prod_range]
  refine prod_congr rfl fun c _ => ?_
  obtain ⟨f0, f1, f2, f3, f4, f5⟩ := sr2lvkdpx_FG G j
  have hoffF : sr2lvkdpeOff G.wF cwF (j, c) = sr2lvkdpxXF (sr2lvkdpxFG G) C j c := by
    unfold sr2lvkdpeOff sr2lvkdpxXF
    rw [f0, f1, f4, sr2lvkdhs_off]; rfl
  have hoffO : ∑ i, G.wF i + sr2lvkdpeOff G.wO cwO (j, c) =
      sr2lvkdpxXO (sr2lvkdpxFG G) G.NF C j c := by
    unfold sr2lvkdpeOff sr2lvkdpxXO
    rw [f2, f3, f5, sr2lvkdhs_off]; rfl
  have hcF : cwF j c = sr2lvkdpxCwF (sr2lvkdpxFG G) C j c := by
    simp only [hcwF, sr2lvkdpxCwF, sr2lvkdCw, f0, f1]
  have hcO : cwO j c = sr2lvkdpxCwO (sr2lvkdpxFG G) C j c := by
    simp only [hcwO, sr2lvkdpxCwO, sr2lvkdCw, f2, f3]
  -- each of the four sums
  have hcm : ∀ (r : ℕ) (d : ℕ → ℕ) (w o : ℕ) (g : ℕ → ℝ), (∀ q < r, d q < 2) →
      ∑ a ∈ sr2lvkdpeCmp w (min w (r - o)) (fun q => d (o + q)), g a =
        ∑ y ∈ range (2 ^ (w - min w (r - o))),
          g (sr2lvkdpeFp (fun q => d (o + q)) (min w (r - o)) + 2 ^ min w (r - o) * y) :=
    fun r d w o g hd => sr2lvkdpe_cmp_sum _ _ _ g (min_le_left _ _) fun q hq => hd _ (by
      have := min_le_right w (r - o); omega)
  unfold sr2lvkdpeAF sr2lvkdpeAO sr2lvkdpeCF sr2lvkdpeCO
  simp only []
  rw [hoffF, hoffO, hcF, hcO]
  rw [hcm R1 d1 _ _ _ hd1]
  simp_rw [hcm R2 d2 _ _ _ hd2, hcm R1 d1 _ _ _ hd1]
  unfold sr2lvkdpxU sr2lvkdpxUS
  push_cast
  simp only [hτ, f1, f3, hcF, hcO]

/-- **The geometry facts** for the fields of `G`. -/
theorem sr2lvkdpx_geo_ok {S Z D : ℕ} {ν : ℕ → ℤ} (G : Sr2lvkdGeo nb) {lay : Sr2lvkdpxLay}
    {PB wm : ℕ}
    (hmem : ∀ k < 6, ∀ j < nb, ν (PB + (lay.oa k + lay.st k * j)) = (sr2lvkdpxFG G k j : ℤ) ∧
      sr2lvkdpxOut S Z D (PB + (lay.oa k + lay.st k * j)))
    (hwm : ∀ j < nb, ∀ c < G.nc + 1, sr2lvkdpxCwF (sr2lvkdpxFG G) (G.nc + 1) j c ≤ wm ∧
      sr2lvkdpxCwO (sr2lvkdpxFG G) (G.nc + 1) j c ≤ wm) :
    Sr2lvkdpxGeoOk S Z D ν nb lay (sr2lvkdpxFG G) PB G.NF G.nc G.Bt wm := by
  refine ⟨hmem, fun j hj => ?_, fun j hj => ?_, ?_, hwm⟩
  · obtain ⟨f0, f1, -, -, f4, -⟩ := sr2lvkdpx_FG G ⟨j, hj⟩
    rw [f0, f1, f4]
    have := sr2lvkd_off_add_le G.wF ⟨j, hj⟩
    unfold Sr2lvkdGeo.wF at this; unfold Sr2lvkdGeo.NF Sr2lvkdGeo.offF; unfold sr2lvkdOff at this
    simp only [Sr2lvkdGeo.wF] at this ⊢
    omega
  · obtain ⟨-, -, f2, f3, -, f5⟩ := sr2lvkdpx_FG G ⟨j, hj⟩
    rw [f2, f3, f5]
    have := sr2lvkd_off_add_le G.wO ⟨j, hj⟩
    unfold Sr2lvkdGeo.Bt Sr2lvkdGeo.NO Sr2lvkdGeo.offO; unfold sr2lvkdOff at this
    simp only [Sr2lvkdGeo.wO] at this ⊢
    omega
  · have : ∑ j ∈ range nb, (sr2lvkdpxFG G 0 j + sr2lvkdpxFG G 1 j + sr2lvkdpxFG G 2 j +
        sr2lvkdpxFG G 3 j) = ∑ j : Fin nb, (G.wF j + G.wO j) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun j _ => ?_
      obtain ⟨f0, f1, f2, f3, -, -⟩ := sr2lvkdpx_FG G j
      rw [f0, f1, f2, f3]; unfold Sr2lvkdGeo.wF Sr2lvkdGeo.wO; ring
    rw [this, sum_add_distrib]; exact le_rfl

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Dense visible kind pe: the pair weight (`ModSr2LayVisKindDenseRamPeWt`)

Prefix `sr2lvkdpx`. The shared weight builder `sr2lvkdpxWT`. It reads its inputs from levels of the
environment (the caller binds them first):
`H, Lp, E, M = 2^nK, NR = numR, NJ = numJ, POOL, L_OFF, l`. Its value is
`H + 2^E (NR / 2^E + 1) Lp + Σ_{j<NJ} [π j % M = l] Σ_{v<NR} |L v j|`
(`sr2lvkdpxWTv`, where `|L v j| = lOff (v NJ + j + 1) − lOff (v NJ + j)`).
`sr2lvkdpx_mass_eq` identifies the mass term with `sr2lvkdMass`, and `sr2lvkdpx_wt_G` is the
G lemma.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The inner mass body (environment length `n + 3`: `j` at `n`, `π j` at `n+1`, `v` at `n+2`). -/
def sr2lvkdpxMIn (lNJ lLO n : ℕ) : Sr2lnkrexE :=
  .sub (.ld (.add (.v lLO) (.add (.add (.mul (.v (n + 2)) (.v lNJ)) (.v n)) (.c 1))))
    (.ld (.add (.v lLO) (.add (.mul (.v (n + 2)) (.v lNJ)) (.v n))))



/-- The row count of block `(v, j)`. -/
def sr2lvkdpxLc (lo : ℕ → ℕ) (NJ v j : ℕ) : ℕ := lo (v * NJ + j + 1) - lo (v * NJ + j)

/-- The mass of tag `l`. -/
def sr2lvkdpxMassV (NR NJ M l : ℕ) (pj lo : ℕ → ℕ) : ℕ :=
  ∑ j ∈ range NJ, if pj j % M = l then ∑ v ∈ range NR, sr2lvkdpxLc lo NJ v j else 0

/-- The weight value. -/
def sr2lvkdpxWTv (H Lp E NR NJ M l : ℕ) (pj lo : ℕ → ℕ) : ℕ :=
  H + 2 ^ E * (NR / 2 ^ E + 1) * Lp + sr2lvkdpxMassV NR NJ M l pj lo

/-- The pool map as a function on `ℕ`. -/
def sr2lvkdpxPj {numJ nP : ℕ} (π : Fin numJ → Fin nP) (j : ℕ) : ℕ :=
  if h : j < numJ then (π ⟨j, h⟩).val else 0

/-- **The mass term is `sr2lvkdMass`.** -/
theorem sr2lvkdpx_mass_eq {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (nK l : ℕ) (lo : ℕ → ℕ)
    (hcard : ∀ (v : Fin numR) (j : Fin numJ),
      (inst.L v j).card = lo (v.val * numJ + j.val + 1) - lo (v.val * numJ + j.val)) :
    sr2lvkdpxMassV numR numJ (2 ^ nK) l (sr2lvkdpxPj π) lo = sr2lvkdMass inst π nK l := by
  unfold sr2lvkdpxMassV sr2lvkdMass
  rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  have hp : sr2lvkdpxPj π j.val = (π j).val := by simp [sr2lvkdpxPj, j.isLt]
  rw [hp]
  split_ifs with h
  · rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun v _ => ?_
    rw [hcard]; rfl
  · simp

/-! ## The G lemma -/

variable {W : ℤ} {S Z D : ℕ} {ν : ℕ → ℤ}


/-- The memory facts of the weight. -/
structure Sr2lvkdpxWtMem (S Z D : ℕ) (ν : ℕ → ℤ) (NR NJ PO LO : ℕ) (pj lo : ℕ → ℕ) : Prop where
  pool : ∀ j < NJ, ν (PO + j) = (pj j : ℤ) ∧ sr2lvkdpxOut S Z D (PO + j)
  lo : ∀ i ≤ NR * NJ, ν (LO + i) = (lo i : ℤ) ∧ sr2lvkdpxOut S Z D (LO + i)

theorem sr2lvkdpx_mul_lt {v j NR NJ : ℕ} (hv : v < NR) (hj : j < NJ) : v * NJ + j + 1 ≤ NR * NJ := by
  have : (v + 1) * NJ ≤ NR * NJ := Nat.mul_le_mul_right _ hv
  rw [add_mul, one_mul] at this; omega


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Dense visible kind RAM: the wEdges package (`ModSr2LayVisKindDenseRamEcCDone`)

Prefix `sr2lvkdecd`. **`sr2lvkdam_ed_done : type_of% @sr2lvkdam_ed`**: code
`sr2lvkdeccCode L.nb m b (nl + 1) nl` (32 procedures), `c0 = sr2lvkdecbC0 L`,
`d0 = sr2lvkdecbD0 L W`, need `sr2lvkdeccNeed L W η`, time `sr2lvkdeccT S L W η`, `N0 = 0`;
`meets` from `sr2lvkdecc_field`, `cost` from `sr2lvkdecs_cost`.
-/

namespace APSPResearch.Modular.SharedRows

/-- **The dense wEdges package.** -/
theorem sr2lvkdam_ed_done : stub_pi% @sr2lvkdam_ed.stmt := by
  intro S L hL _hset m har _hlam _hbd W hW hcap _hdense
  exact ⟨{ code := fun _ nl b => sr2lvkdeccCode L.nb m b (nl + 1) nl
           c0 := fun _ => sr2lvkdecbC0 L
           d0 := fun _ => sr2lvkdecbD0 L W
           T := sr2lvkdeccT S L W
           need := sr2lvkdeccNeed L W
           hneed := fun η _ => sr2lvkdecc_need_poly L W η
           N0 := fun _ => 0
           cost := fun η hη hη1 => sr2lvkdecs_cost hL hW hcap hη hη1
           meets := fun η Q nl b hη _hη1 hAt c d hc hd => by
             obtain ⟨hlg, hdv, -, hQ⟩ := hAt
             refine sr2lvkdecc_field hL W hη har (fun i hi => hQ i ?_) hdv hlg hc hd 0
             rw [sr2lvkdecc_code_len]; exact hi }⟩

end APSPResearch.Modular.SharedRows

end
end

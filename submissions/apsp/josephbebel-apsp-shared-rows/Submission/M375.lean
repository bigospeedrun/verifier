module

public import Submission.M189
import all Submission.M189
public import Submission.M50
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true
@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Light ThreeSumApsp
section Bin
variable {numR numI numJ w nPv : ℕ} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
  (csr : SrListCsr inst μ0) (nP : ℕ) (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv)
  (rb kq kd : ℕ → ℕ)
end Bin
/-- **The product's answer** at a query `x` of bin `o` (by `sr2lc_runsum`). -/
lemma sr2lb_ans_eq {menu : List (List IncFactor × ℕ)} {numR numI numJ w nP nPv nR : ℕ}
    (hPv : nP ≤ nPv) {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nPv) (ξ : ℕ → ZMod (2 ^ w))
    (hF : Sr2lcFrameOK menu inst (fun j => Fin.castLE hPv (π j)) F) (h : 0 < F.dims.ACU ^ F.t)
    (o : ℕ) (decodeMid : Fin F.nMid → Option (Fin numJ))
    (hdec : ∀ v j, (inst.L v j).Nonempty →
      (F.bin (v, Fin.castLE hPv (π j))).val / F.dims.ACU ^ F.t = o →
      decodeMid (F.mid v j) = some j)
    (rb : ℕ → ℕ) (readBlock : Fin nR → Fin numR)
    (hrb : ∀ r : Fin nR, (readBlock r).val = rb r.val)
    (Bd PHI X_OUT Y_OUT Z_OUT : ℕ) (x : ℕ) (r : Fin nR) (hr : r.val = x / nP)
    (ha : x % nP < nP)
    (ho : (F.bin (readBlock r, Fin.castLE hPv ⟨x % nP, ha⟩)).val / F.dims.ACU ^ F.t = o) :
    srCyclicRawAnswer (srCyclicMenuIncInst F.ent F.t F.Φ (sr2lcRestr inst (fun j => Fin.castLE hPv (π j)) F o)
        (fun j => Fin.castLE hPv (π j)) (sr2lcInner F h) F.row (fun P => ξ (F.cls P).val) F.mid
        decodeMid Bd PHI X_OUT Y_OUT Z_OUT)
      (sr2lcInner F h) F.row (fun P => ξ (F.cls P).val) readBlock (fun r => csr.eI r.val)
      (fun r => csr.eD r.val) r (Fin.castLE hPv ⟨x % nP, ha⟩) =
      sr2lbVal hPv inst csr π F ξ rb x := by
  have h0 : 0 < nPv := lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) ha) hPv
  rw [sr2lc_runsum_done hF h o ξ decodeMid hdec (sr2lbPoolN _ h0) (sr2lbPoolN_spec _ h0) readBlock
    (fun r => csr.eI r.val) (fun r => csr.eD r.val) Bd PHI X_OUT Y_OUT Z_OUT r _ ho]
  obtain ⟨e1, e2⟩ := sr2lb_bucket_eq inst (fun j => Fin.castLE hPv (π j)) (sr2lbPoolN _ h0)
    (sr2lbPoolN_spec _ h0) readBlock (fun r => csr.eI r.val) (fun r => csr.eD r.val) r
    (Fin.castLE hPv ⟨x % nP, ha⟩)
  rw [e1, e2]
  have hv' : rb (x / nP) < numR := by
    have e := hrb r; have := (readBlock r).isLt; rw [hr] at e; omega
  have hrv : readBlock r = ⟨rb (x / nP), hv'⟩ := Fin.ext (by rw [hrb, hr])
  rw [hrv]
  unfold sr2lbVal
  rw [dif_pos ⟨hv', ha⟩]
  obtain ⟨c1, c2⟩ := sr2lb_cnt_cast hPv inst π ⟨rb (x / nP), hv'⟩ (csr.eI (x / nP))
    (csr.eD (x / nP)) ⟨x % nP, ha⟩
  simp only [hr]
  rw [c1, c2]
  simp only [Prod.mk_add_mk, Nat.cast_add]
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
set_option maxHeartbeats 4000000 in
/-- **Product and bucket writes of bin `o`.** From the per-bin tables of `sr2lb_binPre_ends`, the
call of `sr2lcmD_callSub` on `sr2lcRestr` and the scatter write `(p, count, sum)` of every query
`x` of bin `o` into bucket `x`; memory below `RQ` outside these buckets is kept. -/
theorem sr2lb_binPost_ends {menu : List (List IncFactor × ℕ)} {lim : Limits} {P_IP R : Program}
    {dp iC iS iPack iIP iExtract iH : ℕ} {T_IP : List ℕ → ℕ} {need_IP : List ℕ → Need}
    (hIP : SolvesN incProdTask P_IP iIP T_IP need_IP) {packBody : ℕ → Stmt}
    {helpers : List Stmt} (hCS : Sr2lbCS packBody helpers)
    (hC : (P_IP ++ R)[iC]? = some (srCyclicMenuCallBody iPack iIP iExtract))
    (hSc : (P_IP ++ R)[iS]? = some sr2lbScatter)
    (hPack : (P_IP ++ R)[iPack]? = some (packBody iH))
    (hHelp : ∀ q (hq : q < helpers.length), (P_IP ++ R)[iH + q]? = some (helpers[q]'hq))
    (hExtract : (P_IP ++ R)[iExtract]? = some srExtractCyclicZBody)
    (hdp : dp + 2 < lim.depth)
    {numR numI numJ w nP nPv : ℕ} (hPv : nP ≤ nPv) {inst : SrListInst numR numI numJ w}
    {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nPv) (ξ : ℕ → ZMod (2 ^ w)) (c : Sr2lbCtx) (kq kd rb : ℕ → ℕ)
    (BASE o : ℕ)
    (hF : Sr2lcFrameOK menu inst (fun j => Fin.castLE hPv (π j)) F)
    (hc : Sr2lbCtxOK csr nP F c)
    (hk : Sr2lbKeys csr nP (fun j => Fin.castLE hPv (π j)) F rb kq kd)
    (hlay : Sr2lbLay c lim.space BASE) (hroom : Sr2Room csr lim BASE)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw4 : (4 : ℤ) ≤ lim.word)
    (hQ4 : ((4 * 2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hwJ : ((numJ * numJ + numR * numJ * numJ : ℕ) : ℤ) ≤ lim.word)
    (hCUw : ((F.dims.CU ^ F.t : ℕ) : ℤ) ≤ lim.word)
    (hABUw : ((F.dims.ABU ^ F.t : ℕ) : ℤ) ≤ lim.word)
    (hneed : (need_IP (sr2lbPars F w (max 1 (numR * numJ)))).Ok lim c.IPF (dp + 2))
    (ho : o < F.nOut) (μ : ℕ → ℤ)
    (hm : Sr2lbMem csr nP (fun j => Fin.castLE hPv (π j)) F ξ c kq kd rb μ)
    (hQ : ∀ q < sr2lbND kq (csr.eOff numR * nP) o,
      μ (c.QREAD + q) = ((sr2lbSeg kq (csr.eOff numR * nP) o q / nP : ℕ) : ℤ) ∧
      μ (c.QPOOL + q) = ((sr2lbSeg kq (csr.eOff numR * nP) o q % nP : ℕ) : ℤ))
    (hD : ∀ q < sr2lbND kd (numR * numJ) o,
      μ (c.DON + 2 * q) = ((sr2lbSeg kd (numR * numJ) o q / numJ : ℕ) : ℤ) ∧
      μ (c.DON + 2 * q + 1) = ((sr2lbSeg kd (numR * numJ) o q % numJ : ℕ) : ℤ))
    (hDec : ∀ m < F.nMid, μ (c.DEC + m) =
      if h : ∃ q < sr2lbND kd (numR * numJ) o, sr2lbMidF F (sr2lbSeg kd (numR * numJ) o q) = m
      then ((sr2lbSeg kd (numR * numJ) o (Classical.choose h) % numJ : ℕ) : ℤ) else -1)
    (r : ℤ) :
    Ends lim (P_IP ++ R) dp (sr2lbBinPost iC iS)
      ⟨sr2lbLocA c o (cntLt kq o (csr.eOff numR * nP)) (sr2lbND kq (csr.eOff numR * nP) o)
        (cntLt kd o (numR * numJ)) (sr2lbND kd (numR * numJ) o) r, μ⟩
      (sr2lbPostTime F w numI (sr2lbND kq (csr.eOff numR * nP) o) (sr2lbND kd (numR * numJ) o)
        (((sr2lbDonors (numR := numR) (numJ := numJ) kd o).map
          fun bj => (inst.L bj.1 bj.2).card).sum)
        (T_IP (sr2lbPars F w (max 1 (numR * numJ)))))
      fun σ => (∀ x < csr.eOff numR * nP, kq x = o →
          σ.mem (c.BK + 3 * x) = ((x / nP : ℕ) : ℤ) ∧
          σ.mem (c.BK + 3 * x + 1) = (sr2lbVal hPv inst csr π F ξ rb x).1 ∧
          σ.mem (c.BK + 3 * x + 2) = (sr2lbVal hPv inst csr π F ξ rb x).2) ∧
        ∀ a < c.RQ, (∀ x < csr.eOff numR * nP, kq x = o →
          a ≠ c.BK + 3 * x ∧ a ≠ c.BK + 3 * x + 1 ∧ a ≠ c.BK + 3 * x + 2) → σ.mem a = μ a := by
  set πv : Fin numJ → Fin nPv := fun j => Fin.castLE hPv (π j) with hπv
  set nEP := csr.eOff numR * nP with hnEP
  set nRJ := numR * numJ with hnRJ
  set nQ := sr2lbND kq nEP o with hnQ
  set nD := sr2lbND kd nRJ o with hnD
  set qs := cntLt kq o nEP with hqs
  set ds := cntLt kd o nRJ with hds
  obtain ⟨⟨b1, b2⟩, ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩, ⟨g9, g10, g11, g12, g13, g14, g15⟩,
    ⟨l1, l2, l3, l4⟩, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩⟩ := hlay
  have hsp0 : (0 : ℤ) ≤ lim.space := Int.natCast_nonneg _
  -- context values
  have eR := hc.hnumR; have eI := hc.hnumI; have eJ := hc.hnumJ; have ePv := hc.hnPv
  have eP := hc.hnP; have eE := hc.hnE; have eOut := hc.hnOut; have eMid := hc.hnMid
  have eRow := hc.hnRow; have eLO := hc.hLO; have eLen := hc.hlenPhi; have ePhi := hc.hphiLen
  have eEP : c.nE * c.nP = nEP := by rw [eE, eP]
  have eRJ : c.numR * c.numJ = nRJ := by rw [eR, eJ]
  have eRPv : c.numR * c.nPv = numR * nPv := by rw [eR, ePv]
  -- segment sizes
  have qle : cntLt kq (o + 1) nEP ≤ nEP := cntLt_le (kf := kq) _ _
  have qmono : qs ≤ cntLt kq (o + 1) nEP := sr2lb_cntLt_mono kq nEP (Nat.le_succ o)
  have dle : cntLt kd (o + 1) nRJ ≤ nRJ := cntLt_le (kf := kd) _ _
  have dmono : ds ≤ cntLt kd (o + 1) nRJ := sr2lb_cntLt_mono kd nRJ (Nat.le_succ o)
  have hnQle : nQ ≤ nEP := by simp only [hnQ, sr2lbND]; omega
  have hnDle : nD ≤ nRJ := by simp only [hnD, sr2lbND]; omega
  have hdl : (sr2lbDonors (numR := numR) (numJ := numJ) kd o).length = nD :=
    sr2lbDonors_length kd o
  -- CSR cells below BASE
  have hin : ∀ a, sr2stIn csr a → a < BASE := hroom.below
  have eLoff : csr.lOff nRJ = csr.lOff (numR * numJ) := rfl
  have hLOb : csr.L_OFF + nRJ + 1 ≤ BASE := by
    have := hin (csr.L_OFF + nRJ) (by unfold sr2stIn; omega); omega
  have hLVb : c.LV + csr.lOff nRJ ≤ BASE := by
    rcases hc.hLV with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have := hin (csr.L_VAL + csr.lOff nRJ - 1) (by unfold sr2stIn; omega); omega
    · omega
  have hTTb : c.TT + numI * numJ ≤ BASE := by
    rcases hc.hTT with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have := hin (csr.T_TAB + numI * numJ - 1) (by unfold sr2stIn; omega); omega
    · omega
  have hEIb : c.EI + csr.eOff numR ≤ BASE := by
    rcases hc.hEI with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have := hin (csr.E_I + csr.eOff numR - 1) (by unfold sr2stIn; omega); omega
    · omega
  have hEDb : c.ED + csr.eOff numR ≤ BASE := by
    rcases hc.hED with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have := hin (csr.E_D + csr.eOff numR - 1) (by unfold sr2stIn; omega); omega
    · omega
  -- frame facts
  have hpos := hF.pos
  have hACU : 0 < F.dims.ACU ^ F.t := pow_pos hpos.2.2.2.1 _
  have hdpos : 0 < F.dims.BC ^ F.t ∧ 0 < F.dims.AB ^ F.t ∧ 0 < F.dims.AC ^ F.t ∧
      0 < F.dims.ACU ^ F.t ∧ 0 < F.dims.ABU ^ F.t ∧ 0 < F.dims.CU ^ F.t :=
    ⟨pow_pos hpos.1 _, pow_pos hpos.2.1 _, pow_pos hpos.2.2.1 _, hACU, pow_pos hpos.2.2.2.2.1 _,
      pow_pos hpos.2.2.2.2.2 _⟩
  rw [hc.hpAB, hc.hpAC, hc.hpACU, hc.hpABU, hc.hQ] at a6
  rw [hc.hpBC, hc.hpAB, hc.hpABU, hc.hQ] at a7
  rw [hc.hpBC, hc.hpAC, hc.hpACU, hc.hpCU, hc.hQ] at a8
  -- the arena
  let ar : SrCyclicPackArena numR numI numJ w nPv (F.dims.ACU ^ F.t) F.nRow F.nMid
      (csr.eOff numR) nQ (sr2lbDonors (numR := numR) (numJ := numJ) kd o).length
      (csr.lOff nRJ) F.dims F.t lim.space :=
    { POOL := c.POOL, POINT_BIN := c.PB, POINT_ROW := c.ROW, POINT_PHASE := c.PP, L_VAL := c.LV,
      L_OFF := csr.L_OFF, LEFT_MID := c.MID, DONORS := c.DON, DECODE := c.DEC, T_TAB := c.TT,
      Q_READ := c.QREAD, Q_POOL := c.QPOOL, READ_BLK := c.RB, READ_I := c.EI, READ_D := c.ED,
      PHI_IN := c.PHI, ROW_QUOT := c.RQ, ROW_REM := c.RR, MID_QUOT := c.MQ, MID_REM := c.MR,
      PHI_OUT := c.PHO, X_OUT := c.XO, Y_OUT := c.YO, Z_OUT := c.ZO, ipFr := c.IPF,
      RAW_OUT := c.IPF
      hin_P := by omega
      hin_PB := by omega
      hin_PR := by omega
      hin_PP := by omega
      hin_LV := by omega
      hin_LO := by omega
      hin_LM := by omega
      hin_DON := by omega
      hin_DEC := by omega
      hin_T := by omega
      hin_QR := by omega
      hin_QP := by omega
      hin_RB := by omega
      hin_RI := by omega
      hin_RD := by omega
      hin_PHI := by rw [← hc.hlenPhi]; omega
      ho1 := by omega
      ho2 := by omega
      ho3 := by omega
      ho4 := by omega
      ho5 := by rw [← hc.hlenPhi]; omega
      ho6 := a6
      ho7 := a7
      ho8 := a8
      ho9 := le_rfl
      ho10 := by omega }
  -- the CSR in `μ`
  have hLV' : (0 < csr.lOff (numR * numJ) ∧ c.LV = csr.L_VAL) ∨ csr.lOff (numR * numJ) = 0 := by
    rcases hc.hLV with h | h
    · exact Or.inl h
    · exact Or.inr h.1
  have hTT' : (0 < numI * numJ ∧ c.TT = csr.T_TAB) ∨ numI * numJ = 0 := by
    rcases hc.hTT with h | h
    · exact Or.inl h
    · exact Or.inr h.1
  let csr' : SrListCsr inst μ := sr2lbCsr csr hm.hcsr c.LV c.TT hLV' hTT'
  have hLval : ∀ p < csr'.lOff (numR * numJ),
      0 ≤ μ (csr'.L_VAL + p) ∧ μ (csr'.L_VAL + p) < ((2 ^ w : ℕ) : ℤ) := by
    intro p hp
    change p < csr.lOff (numR * numJ) at hp
    change 0 ≤ μ (c.LV + p) ∧ μ (c.LV + p) < ((2 ^ w : ℕ) : ℤ)
    rcases hc.hLV with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h1, hm.hcsr _ (by unfold sr2stIn; omega)]
      have := hroom.lrange p hp; push_cast; exact this
    · omega
  -- the per-bin maps
  have hqr : ∀ q : Fin nQ, sr2lbSeg kq nEP o q.val / nP < csr.eOff numR := fun q =>
    sr2lb_div_lt (sr2lbSeg_spec kq q.isLt).1
  have hqp : ∀ q : Fin nQ, sr2lbSeg kq nEP o q.val % nP < nPv := fun q =>
    lt_of_lt_of_le (sr2lb_mod_lt (sr2lbSeg_spec kq q.isLt).1) hPv
  let qRead : Fin nQ → Fin (csr.eOff numR) := fun q => ⟨_, hqr q⟩
  let qPool : Fin nQ → Fin nPv := fun q => ⟨_, hqp q⟩
  let readBlock : Fin (csr.eOff numR) → Fin numR := fun r => ⟨rb r.val, (hk.hrb r.val r.isLt).1⟩
  have hDON' : ∀ k (hk' : k < (sr2lbDonors (numR := numR) (numJ := numJ) kd o).length),
      μ (ar.DONORS + 2 * k) = (((sr2lbDonors kd o)[k]'hk').1.val : ℤ) ∧
        μ (ar.DONORS + 2 * k + 1) = (((sr2lbDonors kd o)[k]'hk').2.val : ℤ) := by
    intro k hk'
    obtain ⟨d1, d2⟩ := sr2lbDonors_get kd o k hk'
    rw [d1, d2]; exact hD k (by omega)
  have hDEC' : ∀ m : Fin F.nMid, μ (ar.DECODE + m.val) =
      match sr2lbDecF F kd o m with | some j => (j.val : ℤ) | none => -1 := by
    intro m
    change μ (c.DEC + m.val) = _
    rw [hDec m m.isLt]; exact sr2lb_dec_eq (F := F) kd o m
  have hRI' : ∀ r : Fin (csr.eOff numR), μ (ar.READ_I + r.val) = ((csr.eI r.val).val : ℤ) := by
    intro r
    change μ (c.EI + r.val) = _
    rcases hc.hEI with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h1, hm.hcsr _ (by unfold sr2stIn; omega)]; exact (csr.he_mem r r.isLt).1
    · exact absurd r.isLt (by omega)
  have hRD' : ∀ r : Fin (csr.eOff numR), μ (ar.READ_D + r.val) = ((csr.eD r.val).val : ℤ) := by
    intro r
    change μ (c.ED + r.val) = _
    rcases hc.hED with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h1, hm.hcsr _ (by unfold sr2stIn; omega)]; exact (csr.he_mem r r.isLt).2
    · exact absurd r.isLt (by omega)
  -- the answers
  have hdec : ∀ v j, (inst.L v j).Nonempty → (F.bin (v, πv j)).val / F.dims.ACU ^ F.t = o →
      sr2lbDecF F kd o (F.mid v j) = some j := fun v j hne hb =>
    sr2lbDecF_spec (csr := csr) (nP := nP) (π := πv) (F := F) (rb := rb) (kq := kq) hk hF ho v j
      hne hb
  have hans : ∀ (Bd PHI X Y Z : ℕ) (q : Fin nQ),
      srCyclicRawAnswer (srCyclicMenuIncInst F.ent F.t F.Φ (sr2lcRestr inst πv F o) πv
          (sr2lcInner F hACU) F.row (fun P => ξ (F.cls P).val) F.mid (sr2lbDecF F kd o)
          Bd PHI X Y Z)
        (sr2lcInner F hACU) F.row (fun P => ξ (F.cls P).val) readBlock (fun r => csr.eI r.val)
        (fun r => csr.eD r.val) (qRead q) (qPool q) =
      sr2lbVal hPv inst csr π F ξ rb (sr2lbSeg kq nEP o q.val) := by
    intro Bd PHI X Y Z q
    have hs := sr2lbSeg_spec kq q.isLt
    have ha : sr2lbSeg kq nEP o q.val % nP < nP := sr2lb_mod_lt hs.1
    have hq' : qPool q = Fin.castLE hPv ⟨_, ha⟩ := rfl
    rw [hq']
    refine sr2lb_ans_eq hPv csr π F ξ hF hACU o _ hdec rb readBlock (fun r => rfl) Bd PHI X Y Z
      _ (qRead q) rfl ha ?_
    have hv : rb (sr2lbSeg kq nEP o q.val / nP) < numR := (hk.hrb _ (hqr q)).1
    have := hk.hkq _ hs.1 hv (hqp q)
    rw [hs.2.2] at this
    exact this.symm
  have hJJ : numJ + numR * numJ ≤ numJ * numJ + numR * numJ * numJ := by
    rcases Nat.eq_zero_or_pos numJ with h0 | h0
    · simp [h0]
    · nlinarith
  have hwb : ∀ q : Fin nQ,
      let x := srCyclicMenuIncInst F.ent F.t F.Φ (sr2lcRestr inst πv F o) πv (sr2lcInner F hACU)
        F.row (fun P => ξ (F.cls P).val) F.mid (sr2lbDecF F kd o) (max 1 nRJ) ar.PHI_OUT ar.X_OUT
        ar.Y_OUT ar.Z_OUT
      let ans := srCyclicRawAnswer x (sr2lcInner F hACU) F.row (fun P => ξ (F.cls P).val)
        readBlock (fun r => csr.eI r.val) (fun r => csr.eD r.val) (qRead q) (qPool q)
      |ans.1| ≤ lim.word ∧ |ans.2| ≤ lim.word := by
    intro q x ans
    have e : ans = sr2lbVal hPv inst csr π F ξ rb (sr2lbSeg kq nEP o q.val) := hans _ _ _ _ _ q
    obtain ⟨v1, v2, v3, v4⟩ := sr2lbVal_bd hPv inst csr π F ξ rb (sr2lbSeg kq nEP o q.val)
    rw [e, abs_le, abs_le]
    have : ((numJ + numR * numJ : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hJJ) hwJ
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hBdw : ((max 1 nRJ : ℕ) : ℤ) ≤ lim.word := by
    have h1 : numR * numJ ≤ numR * numJ * numJ + numJ * numJ := by
      rcases Nat.eq_zero_or_pos numJ with h0 | h0
      · rw [h0]; simp
      · exact le_trans (Nat.le_mul_of_pos_right _ h0) (Nat.le_add_right _ _)
    have h2 : nRJ ≤ numJ * numJ + numR * numJ * numJ := by rw [hnRJ]; omega
    rw [Nat.cast_max]
    exact max_le (by push_cast; linarith) (le_trans (by exact_mod_cast h2) hwJ)
  have hbdX := fun ac bin mid e₁ => sr2lb_leftEntry_bd hF hACU o (fun P => ξ (F.cls P).val)
    (F.dims.CU ^ F.t) ac bin mid e₁
  have hCU' : ((F.dims.CU : ℤ) ^ F.t) ≤ lim.word := by push_cast at hCUw; exact hCUw
  have hABU' : ((F.dims.ABU : ℤ) ^ F.t) ≤ lim.word := by push_cast at hABUw; exact hABUw
  have E := hCS (lim := lim) (P_IP := P_IP) (R := R) (dp := dp + 1) (iPack := iPack) (iIP := iIP)
    (iExtract := iExtract) (iH := iH) hIP (Bd := max 1 nRJ) F.ent F.t F.Φ csr'
    (sr2lcRestr inst πv F o) rfl hLval πv (sr2lcInner F hACU) F.row (fun P => ξ (F.cls P).val)
    F.mid (sr2lbDecF F kd o) readBlock (fun r => csr.eI r.val) (fun r => csr.eD r.val) qRead qPool
    (sr2lbDonors kd o) (sr2lbDonors_nodup kd o)
    (sr2lb_restr_mem (csr := csr) (nP := nP) (π := πv) (F := F) (rb := rb) (kq := kq) hk ho)
    (sr2lb_restr_eq (csr := csr) (nP := nP) (π := πv) (F := F) (rb := rb) (kq := kq) hk ho)
    ar rfl (by change csr.L_OFF = csr.L_OFF; rfl) rfl hPack hHelp hExtract (by omega) hsw hw4 hQ4
    (le_max_left _ _) hBdw hdpos hF.nI le_rfl hF.nMid hF.nRow hF.split hF.lenΦ hF.binΦ
    hm.hpool hm.hpb hm.hrow hm.hpp hm.hmid hDON' hDEC' (fun q => (hQ q q.isLt).1)
    (fun q => (hQ q q.isLt).2) (fun r => hm.hrbm r r.isLt) hRI' hRD' hm.hphi hCU' hABU' hbdX hwb
    hneed
  have epars : incProdTask.pars (srCyclicMenuIncInst F.ent F.t F.Φ (sr2lcRestr inst πv F o) πv
      (sr2lcInner F hACU) F.row (fun P => ξ (F.cls P).val) F.mid (sr2lbDecF F kd o) (max 1 nRJ)
      ar.PHI_OUT ar.X_OUT ar.Y_OUT ar.Z_OUT) = sr2lbPars F w (max 1 nRJ) := rfl
  dsimp only at E
  rw [epars] at E
  unfold sr2lbBinPost sr2lbPostTime
  refine Ends.callThen (sr2lb_ofBody hC E) (fun r1 μ1 h1 => ?_) ?_ (by omega) ?_
  rotate_left
  · refine ⟨?_, ?_⟩
    · simp only [sr2lbCSArgs, List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true,
        and_true]
      and_intros <;> trivial
    · simp only [sr2lbCSArgs, List.map_cons, List.map_nil]
      light_norm
      simp only [sr2lbLocA, Function.update_apply, Sr2lbCtx.fr_numR, Sr2lbCtx.fr_numI, Sr2lbCtx.fr_numJ, Sr2lbCtx.fr_Q, Sr2lbCtx.fr_nP, Sr2lbCtx.fr_nE, Sr2lbCtx.fr_nOut, Sr2lbCtx.fr_nMid, Sr2lbCtx.fr_nRow, Sr2lbCtx.fr_TT, Sr2lbCtx.fr_EI, Sr2lbCtx.fr_ED, Sr2lbCtx.fr_LO, Sr2lbCtx.fr_LV, Sr2lbCtx.fr_POOL, Sr2lbCtx.fr_BK, Sr2lbCtx.fr_ROW, Sr2lbCtx.fr_MID, Sr2lbCtx.fr_PHI, Sr2lbCtx.fr_BC, Sr2lbCtx.fr_AB, Sr2lbCtx.fr_AC, Sr2lbCtx.fr_ACU, Sr2lbCtx.fr_ABU, Sr2lbCtx.fr_CU, Sr2lbCtx.fr_t, Sr2lbCtx.fr_pBC, Sr2lbCtx.fr_pAB, Sr2lbCtx.fr_pAC, Sr2lbCtx.fr_pACU, Sr2lbCtx.fr_pABU, Sr2lbCtx.fr_pCU, Sr2lbCtx.fr_lenPhi, Sr2lbCtx.fr_Bd, Sr2lbCtx.fr_PB, Sr2lbCtx.fr_PP, Sr2lbCtx.fr_RB, Sr2lbCtx.fr_QRA, Sr2lbCtx.fr_QPA, Sr2lbCtx.fr_SQ, Sr2lbCtx.fr_CNTQ, Sr2lbCtx.fr_DV, Sr2lbCtx.fr_DJ, Sr2lbCtx.fr_SD, Sr2lbCtx.fr_CNTD, Sr2lbCtx.fr_QREAD, Sr2lbCtx.fr_QPOOL, Sr2lbCtx.fr_DON, Sr2lbCtx.fr_DEC, Sr2lbCtx.fr_RQ, Sr2lbCtx.fr_RR, Sr2lbCtx.fr_MQ, Sr2lbCtx.fr_MR, Sr2lbCtx.fr_PHO, Sr2lbCtx.fr_XO, Sr2lbCtx.fr_YO, Sr2lbCtx.fr_ZO, Sr2lbCtx.fr_IPF, Sr2lbCtx.fr_nPv, Sr2lbCtx.fr_o]
      simp only [hdl, eRow, eMid, eI, ePv, eJ, hc.hQ, hc.hpBC, hc.hpAB, hc.hpAC, hc.hpACU, hc.hpABU,
        hc.hpCU, hc.hlenPhi, hc.hBC, hc.hAB, hc.hAC, hc.hACU, hc.hABU, hc.hCU, hc.ht, hc.hBd, eLO]
      simp [hnRJ, Nat.cast_max, Sr2lcFrame.dims]
      all_goals (try (and_intros <;> rfl))
  · simp only [sr2lbCSArgs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost,
      hdl, srCyclicMenuCallSteps, Sr2lcFrame.dims]
    omega
  obtain ⟨σ1, ⟨-, G1, K1⟩, hm1⟩ := h1
  rw [hm1] at G1 K1
  have K1' : ∀ a < c.RQ, μ1 a = μ a := fun a ha => K1 a ha
  have hsq1 : ∀ q < nQ, μ1 (c.SQ + qs + q) = (sr2lbSeg kq nEP o q : ℤ) ∧
      sr2lbSeg kq nEP o q < nEP := by
    intro q hq
    have hs := sr2lbSeg_spec kq hq
    have hsp := sortPos_lt kq hs.1
    refine ⟨?_, hs.1⟩
    rw [K1' _ (by rw [hs.2.1] at hsp; omega), Nat.add_assoc, ← hs.2.1]
    exact hm.hsq _ hs.1
  refine Ends.callThen (sr2lb_ofBody hSc (sr2lbScatter_ends (lim := lim) (P := P_IP ++ R)
    (d := dp + 1) (μ := μ1) (n := nQ) (SRC := c.SQ + qs) (QRA := c.QRA) (RAW := c.IPF)
    (BK := c.BK) (nB := nEP) (fun q => sr2lbSeg kq nEP o q) hsw (by linarith) (by omega)
    (fun q hq => hsq1 q hq) (fun q hq q' hq' h => sr2lbSeg_inj kq hq hq' h)
    (fun q hq => ⟨by omega, by have := (hsq1 q hq).2; omega, by omega⟩) (by omega)
    (fun q hq c' hc' => by
      have := (hsq1 q hq).2
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc'
      rcases hc' with h | h | h | h <;> subst h <;> omega)))
    (fun r2 μ2 h2 => ?_) (by simp only [sr2lbLocA]; sr2lb_args) (by omega)
    (by simp only [sr2lbScatterTime, srCyclicMenuCallSteps, Sr2lcFrame.dims, sr2lbCSArgs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, hdl]; light_time)
  obtain ⟨σ2, ⟨G2, K2⟩, hm2⟩ := h2
  rw [hm2] at G2 K2
  refine Ends.setVal 0 ?_ (by light_side) (by simp only [sr2lbScatterTime, srCyclicMenuCallSteps, Sr2lcFrame.dims, sr2lbCSArgs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, hdl]; light_time)
  dsimp only
  refine ⟨fun x hx hxo => ?_, fun a ha hne => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := sr2lbSeg_surj kq hx hxo
    have hs := sr2lbSeg_spec kq hq
    obtain ⟨s1, s2, s3⟩ := G2 q hq
    obtain ⟨g1, g2⟩ := G1 ⟨q, hq⟩
    have ha := hans (max 1 nRJ) c.PHO c.XO c.YO c.ZO ⟨q, hq⟩
    dsimp only at g1 g2
    rw [ha] at g1 g2
    refine ⟨?_, ?_, ?_⟩
    · rw [s1, K1' _ (by omega)]; exact (hm.hqra _ hs.1).1
    · rw [s2]; exact g1
    · rw [s3]; exact g2
  · rw [K2 a (fun q hq => hne _ (sr2lbSeg_spec kq hq).1 (sr2lbSeg_spec kq hq).2.2)]
    exact K1' a ha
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
set_option maxHeartbeats 4000000 in
/-- **One bin step.** -/
theorem sr2lb_binStep_ends {menu : List (List IncFactor × ℕ)} {lim : Limits} {P_IP R : Program}
    {dp iG iF iD iC iS iPack iIP iExtract iH : ℕ} {T_IP : List ℕ → ℕ} {need_IP : List ℕ → Need}
    (hIP : SolvesN incProdTask P_IP iIP T_IP need_IP) {packBody : ℕ → Stmt}
    {helpers : List Stmt} (hCS : Sr2lbCS packBody helpers)
    (hG : (P_IP ++ R)[iG]? = some sr2lbGather) (hFl : (P_IP ++ R)[iF]? = some sr2lbFill)
    (hDc : (P_IP ++ R)[iD]? = some sr2lbDecode)
    (hC : (P_IP ++ R)[iC]? = some (srCyclicMenuCallBody iPack iIP iExtract))
    (hSc : (P_IP ++ R)[iS]? = some sr2lbScatter)
    (hPack : (P_IP ++ R)[iPack]? = some (packBody iH))
    (hHelp : ∀ q (hq : q < helpers.length), (P_IP ++ R)[iH + q]? = some (helpers[q]'hq))
    (hExtract : (P_IP ++ R)[iExtract]? = some srExtractCyclicZBody)
    (hdp : dp + 2 < lim.depth)
    {numR numI numJ w nP nPv : ℕ} (hPv : nP ≤ nPv) {inst : SrListInst numR numI numJ w}
    {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nPv) (ξ : ℕ → ZMod (2 ^ w)) (c : Sr2lbCtx) (kq kd rb : ℕ → ℕ)
    (BASE o : ℕ)
    (hF : Sr2lcFrameOK menu inst (fun j => Fin.castLE hPv (π j)) F)
    (hc : Sr2lbCtxOK csr nP F c)
    (hk : Sr2lbKeys csr nP (fun j => Fin.castLE hPv (π j)) F rb kq kd)
    (hlay : Sr2lbLay c lim.space BASE) (hroom : Sr2Room csr lim BASE)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw4 : (4 : ℤ) ≤ lim.word)
    (hQ4 : ((4 * 2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hwJ : ((numJ * numJ + numR * numJ * numJ : ℕ) : ℤ) ≤ lim.word)
    (hCUw : ((F.dims.CU ^ F.t : ℕ) : ℤ) ≤ lim.word)
    (hABUw : ((F.dims.ABU ^ F.t : ℕ) : ℤ) ≤ lim.word)
    (hneed : (need_IP (sr2lbPars F w (max 1 (numR * numJ)))).Ok lim c.IPF (dp + 2))
    (ho : o < F.nOut) (μ : ℕ → ℤ)
    (hm : Sr2lbMem csr nP (fun j => Fin.castLE hPv (π j)) F ξ c kq kd rb μ) :
    Ends lim (P_IP ++ R) dp (sr2lbBinBody iG iF iD iC iS) ⟨frame (c.args o), μ⟩
      (sr2lbStepTime F w numI (sr2lbND kq (csr.eOff numR * nP) o) (sr2lbND kd (numR * numJ) o)
        (((sr2lbDonors (numR := numR) (numJ := numJ) kd o).map
          fun bj => (inst.L bj.1 bj.2).card).sum)
        (T_IP (sr2lbPars F w (max 1 (numR * numJ)))))
      fun σ => (∀ x < csr.eOff numR * nP, kq x = o →
          σ.mem (c.BK + 3 * x) = ((x / nP : ℕ) : ℤ) ∧
          σ.mem (c.BK + 3 * x + 1) = (sr2lbVal hPv inst csr π F ξ rb x).1 ∧
          σ.mem (c.BK + 3 * x + 2) = (sr2lbVal hPv inst csr π F ξ rb x).2) ∧
        ∀ a < c.QREAD, (∀ x < csr.eOff numR * nP, kq x = o →
          a ≠ c.BK + 3 * x ∧ a ≠ c.BK + 3 * x + 1 ∧ a ≠ c.BK + 3 * x + 2) → σ.mem a = μ a := by
  have L := hlay
  obtain ⟨⟨b1, b2⟩, ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩, ⟨g9, g10, g11, g12, g13, g14, g15⟩,
    ⟨l1, l2, l3, l4⟩, ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩⟩ := L
  have eR := hc.hnumR; have eJ := hc.hnumJ; have eP := hc.hnP; have eE := hc.hnE
  have eOut := hc.hnOut; have eMid := hc.hnMid
  have eEP : csr.eOff numR * nP = c.nE * c.nP := by rw [eE, eP]
  have eRJ : numR * numJ = c.numR * c.numJ := by rw [eR, eJ]
  have hmid : ∀ y < numR * numJ, μ (c.MID + y) = (sr2lbMidF F y : ℤ) ∧ sr2lbMidF F y < c.nMid := by
    intro y hy
    obtain ⟨hlt, v, j, hyv, hv⟩ := sr2lb_midF_spec F y hy
    refine ⟨?_, by rw [eMid]; exact hlt⟩
    rw [hyv, ← Nat.add_assoc, hm.hmid v j, ← hv, hyv]
  have hA := sr2lb_binPre_ends (lim := lim) (P := P_IP ++ R) (dp := dp) hG hFl hDc (by omega) c o μ
    kq kd (sr2lbMidF F) (csr.eOff numR * nP) (numR * numJ) eEP eRJ (by rw [eOut]; exact ho) hsw
    (by omega) (by rw [eP]; exact hm.hqra) hm.hsq (by rw [eOut]; exact hm.hcntq) (by rw [eJ]; exact hm.hdv) hm.hsd
    (by rw [eOut]; exact hm.hcntd) hmid
    (fun y hy y' hy' h1 h2 he => by
      rw [eJ]; exact sr2lb_cons csr nP _ F rb kq hk hF ho y hy y' hy' h1 h2 he)
    (by rw [eEP, eRJ]; omega)
  refine Ends.seq _ (sr2lbPostTime F w numI (sr2lbND kq (csr.eOff numR * nP) o) (sr2lbND kd (numR * numJ) o)
    (((sr2lbDonors (numR := numR) (numJ := numJ) kd o).map
      fun bj => (inst.L bj.1 bj.2).card).sum) (T_IP (sr2lbPars F w (max 1 (numR * numJ)))))
    (hA.mono le_rfl fun σA hσA => ?_) (by unfold sr2lbStepTime sr2lbND; rw [eMid])
  obtain ⟨⟨r, hloc⟩, hQ, hD, hDec, hK⟩ := hσA
  have hmA : Sr2lbMem csr nP (fun j => Fin.castLE hPv (π j)) F ξ c kq kd rb σA.mem :=
    sr2lbMem_keep hc hm hlay hroom (fun a ha => hK a (Or.inl ha))
  obtain ⟨locA, μA⟩ := σA
  dsimp only at hloc hQ hD hDec hK hmA
  subst hloc
  have hB := sr2lb_binPost_ends (iC := iC) (iS := iS) hIP hCS hC hSc hPack hHelp hExtract hdp hPv
    csr π F ξ c kq kd rb BASE o hF hc hk hlay hroom hsw hw4 hQ4 hwJ hCUw hABUw hneed ho μA hmA
    (fun q hq => by have h := hQ q hq; rw [eP] at h; exact h)
    (fun q hq => by have h := hD q hq; rw [eJ] at h; exact h)
    (fun m hm' => by have h := hDec m (by rw [eMid]; exact hm'); rw [eJ] at h; exact h) r
  refine hB.mono le_rfl fun σ ⟨h1, h2⟩ => ⟨h1, fun a ha hne => ?_⟩
  rw [h2 a (by omega) hne]
  exact hK a (Or.inl ha)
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
set_option maxHeartbeats 4000000 in
/-- **The loop over the outer bins.** -/
theorem sr2lb_loop_meets {menu : List (List IncFactor × ℕ)} {lim : Limits} {P_IP R : Program}
    {dp iLoop iStep iG iF iD iC iS iPack iIP iExtract iH : ℕ} {T_IP : List ℕ → ℕ}
    {need_IP : List ℕ → Need}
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
    (hdp : dp + 3 < lim.depth)
    {numR numI numJ w nP nPv : ℕ} (hPv : nP ≤ nPv) {inst : SrListInst numR numI numJ w}
    {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nPv) (ξ : ℕ → ZMod (2 ^ w)) (c : Sr2lbCtx) (kq kd rb : ℕ → ℕ)
    (BASE : ℕ)
    (hF : Sr2lcFrameOK menu inst (fun j => Fin.castLE hPv (π j)) F)
    (hc : Sr2lbCtxOK csr nP F c)
    (hk : Sr2lbKeys csr nP (fun j => Fin.castLE hPv (π j)) F rb kq kd)
    (hlay : Sr2lbLay c lim.space BASE) (hroom : Sr2Room csr lim BASE)
    (hbk : ∀ a, (sr2stIn csr a ∨ (c.POOL ≤ a ∧ a < c.POOL + numJ)) →
      a < c.BK ∨ c.BK + 3 * (csr.eOff numR * nP) ≤ a)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw4 : (4 : ℤ) ≤ lim.word)
    (hQ4 : ((4 * 2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hwJ : ((numJ * numJ + numR * numJ * numJ : ℕ) : ℤ) ≤ lim.word)
    (hCUw : ((F.dims.CU ^ F.t : ℕ) : ℤ) ≤ lim.word)
    (hABUw : ((F.dims.ABU ^ F.t : ℕ) : ℤ) ≤ lim.word)
    (hOw : (F.nOut : ℤ) ≤ lim.word)
    (hneed : (need_IP (sr2lbPars F w (max 1 (numR * numJ)))).Ok lim c.IPF (dp + 3))
    (μ : ℕ → ℤ) (hm : Sr2lbMem csr nP (fun j => Fin.castLE hPv (π j)) F ξ c kq kd rb μ) :
    Meets lim (P_IP ++ R) iLoop dp (c.args 0) μ
      (sr2lbLoopTime inst F (csr.eOff numR * nP) kq kd (T_IP (sr2lbPars F w (max 1 (numR * numJ)))))
      fun _ μ' => (∀ x < csr.eOff numR * nP,
          μ' (c.BK + 3 * x) = ((x / nP : ℕ) : ℤ) ∧
          μ' (c.BK + 3 * x + 1) = (sr2lbVal hPv inst csr π F ξ rb x).1 ∧
          μ' (c.BK + 3 * x + 2) = (sr2lbVal hPv inst csr π F ξ rb x).2) ∧
        ∀ a < c.QREAD, (a < c.BK ∨ c.BK + 3 * (csr.eOff numR * nP) ≤ a) → μ' a = μ a := by
  set nEP := csr.eOff numR * nP with hnEP
  set tIP := T_IP (sr2lbPars F w (max 1 (numR * numJ))) with htIP
  have eOut := hc.hnOut
  -- every query has a bin below `nOut`
  have hkq_lt : ∀ x < nEP, kq x < F.nOut := by
    intro x hx
    have hnP : 0 < nP := sr2lb_pos_right hx
    have hr := (hk.hrb (x / nP) (sr2lb_div_lt hx)).1
    have ha : x % nP < nPv := lt_of_lt_of_le (Nat.mod_lt _ hnP) hPv
    rw [hk.hkq x hx hr ha]
    have hb := (F.bin (⟨rb (x / nP), hr⟩, ⟨x % nP, ha⟩)).isLt
    have hpos : 0 < F.dims.ACU ^ F.t := pow_pos hF.pos.2.2.2.1 _
    rw [Nat.div_lt_iff_lt_mul hpos]
    exact lt_of_lt_of_le hb hF.nBin
  refine Meets.of_body hLoop ?_
  unfold sr2lbLoopBody sr2lbLoopTime
  refine Ends.forVar (fun j σ => (∃ r, σ.loc = Function.update (Function.update
      (frame (c.args 0)) 61 r) 60 j) ∧ Sr2lbInv hPv csr π F ξ c kq kd rb μ j σ.mem) F.nOut
    (fun j => 62 + sr2lbStepTime F w numI (sr2lbND kq nEP j) (sr2lbND kd (numR * numJ) j)
      (((sr2lbDonors (numR := numR) (numJ := numJ) kd j).map
        fun bj => (inst.L bj.1 bj.2).card).sum) tIP)
    ⟨⟨0, ?_⟩, hm, fun x _ hx => absurd hx (Nat.not_lt_zero _), fun a _ _ => rfl⟩ ?_ ?_ ?_ hOw ?_
  · show Function.update (frame (c.args 0)) 60 0 = _
    funext y
    simp only [Function.update_apply, Nat.cast_zero]
    by_cases h60 : y = 60
    · rw [if_pos h60, if_pos h60]
    · rw [if_neg h60, if_neg h60]
      by_cases h61 : y = 61
      · rw [if_pos h61, h61]; exact Sr2lbCtx.fr_hi c 0 61 (by norm_num)
      · rw [if_neg h61]
  · rintro j ⟨loc, μj⟩ hj hcnt ⟨⟨r, hloc⟩, hI⟩
    dsimp only at hloc hcnt hI ⊢
    subst hloc
    have hS := sr2lb_binStep_ends (dp := dp + 1) (iG := iG) (iF := iF) (iD := iD) (iC := iC)
      (iS := iS) hIP hCS hG hFl hDc hC hSc hPack hHelp hExtract (by omega) hPv csr π F ξ c kq kd rb
      BASE j hF hc hk hlay hroom hsw hw4 hQ4 hwJ hCUw hABUw (hneed.mono le_rfl le_rfl (by omega))
      (by omega) μj hI.mem
    refine Ends.callLast (sr2lb_ofBody hStep hS) (fun r' μ' hpost => ?_) ?_ (by omega) (by
      rw [sr2lbStepArgs_cost])
    · obtain ⟨σ', ⟨h1, h2⟩, rfl⟩ := hpost
      refine ⟨by simp, ⟨r', ?_⟩, sr2lbMem_keepB hc hI.mem hlay hroom hbk (fun a ha hb => ?_),
        fun x hx hxj => ?_, fun a ha hb => ?_⟩
      · funext y; simp only [Function.update_apply]; split_ifs <;> simp_all
      · refine h2 a ha fun x hx _ => ?_
        refine ⟨?_, ?_, ?_⟩ <;> omega
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hxj with hlt | heq
        · have k1 := hI.done x hx hlt
          have hne : ∀ x' < nEP, kq x' = j →
              ∀ i < 3, ∀ i' < 3, c.BK + 3 * x + i ≠ c.BK + 3 * x' + i' := by
            intro x' _ hx' i hi i' hi' he
            have : x = x' := by omega
            subst this; omega
          have key : ∀ i < 3, c.BK + 3 * x + i < c.QREAD := by
            intro i hi
            have := hlay.base.1; have := hlay.g1.1; have := hlay.g1.2.1
            have e := hc.hnE; have e2 := hc.hnP
            have : c.nE * c.nP = nEP := by rw [e, e2]
            obtain ⟨⟨q1, q2⟩, ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩, ⟨r9, r10, r11, r12, r13, r14, r15⟩⟩ :=
              (⟨hlay.base, hlay.g1, hlay.g2⟩ : _ ∧ _ ∧ _)
            omega
          have m0 := h2 _ (key 0 (by omega)) fun x' hx' hk' =>
            ⟨hne x' hx' hk' 0 (by omega) 0 (by omega), hne x' hx' hk' 0 (by omega) 1 (by omega),
              hne x' hx' hk' 0 (by omega) 2 (by omega)⟩
          have m1 := h2 _ (key 1 (by omega)) fun x' hx' hk' =>
            ⟨hne x' hx' hk' 1 (by omega) 0 (by omega), hne x' hx' hk' 1 (by omega) 1 (by omega),
              hne x' hx' hk' 1 (by omega) 2 (by omega)⟩
          have m2 := h2 _ (key 2 (by omega)) fun x' hx' hk' =>
            ⟨hne x' hx' hk' 2 (by omega) 0 (by omega), hne x' hx' hk' 2 (by omega) 1 (by omega),
              hne x' hx' hk' 2 (by omega) 2 (by omega)⟩
          simp only [Nat.add_zero] at m0
          rw [m0, m1, m2]; exact k1
        · exact h1 x hx heq
      · rw [h2 a ha fun x hx _ => ⟨by omega, by omega, by omega⟩]
        exact hI.keep a ha hb
    · refine ⟨?_, ?_⟩
      · simp only [sr2lbStepArgs, List.forall_mem_cons, List.mem_nil_iff, false_implies,
          implies_true, and_true]
        and_intros <;> trivial
      · simp only [sr2lbStepArgs, List.map_cons, List.map_nil, Expr.val, Function.update_apply]
        simp [Sr2lbCtx.args]
  · rintro ⟨loc, μ'⟩ hcnt ⟨-, hI⟩
    dsimp only at hI ⊢
    exact ⟨fun x hx => hI.done x hx (hkq_lt x hx), hI.keep⟩
  · rintro j ⟨loc, μj⟩ hj hcnt ⟨⟨r, hloc⟩, -⟩
    dsimp only at hloc ⊢
    subst hloc
    refine ⟨trivial, ?_⟩
    show Function.update (Function.update (frame (c.args 0)) 61 r) 60 (j : ℤ) 7 = (F.nOut : ℤ)
    rw [Function.update_of_ne (by norm_num), Function.update_of_ne (by norm_num), Sr2lbCtx.fr_nOut,
      eOut]
  · simp only [Expr.cost]
    rw [Finset.sum_congr rfl fun j _ => (by ring :
      1 + (62 + sr2lbStepTime F w numI (sr2lbND kq nEP j) (sr2lbND kd (numR * numJ) j)
        (((sr2lbDonors (numR := numR) (numJ := numJ) kd j).map
          fun bj => (inst.L bj.1 bj.2).card).sum) tIP) + 7 =
      sr2lbStepTime F w numI (sr2lbND kq nEP j) (sr2lbND kd (numR * numJ) j)
        (((sr2lbDonors (numR := numR) (numJ := numJ) kd j).map
          fun bj => (inst.L bj.1 bj.2).card).sum) tIP + 70)]
    omega
end APSPResearch.Modular.SharedRows

end
end

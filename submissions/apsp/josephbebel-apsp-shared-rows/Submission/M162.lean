module

public import Submission.M119
public import Submission.M129
public import Submission.M13
public import Submission.M145
public import Submission.M154
public import Submission.M169
public import Submission.M18
public meta import Submission.M3
public import Submission.M54
public import Submission.M72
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
# Shared-rows 2.8532298: kind RAM library, the tuple core (`ModSr2LayKindRamLibTupsCore`)

Prefix `sr2lkrt`. **`sr2lkrtCore_meets`**: the generic tuple writer for a labelling
`lab : Sr2lvtLab`. Args `sr2lkrtCA` = `[nE, EDG, L_OFF, L_VAL, numJ, PH, 2^w, REC, SB nT, nP, nT, TT,
TUP, numI, T_TAB, E_OFF, E_I, E_D]`. Body: part 1 (records, sort; ModSr2LayKindRamLibTupsC1),
part 2 (global data; …C2), then the tuple loop (…Loop). Result: `Sr2TupMemLoc μ' TUP TEND
(sr2lvtTups …)` with `TEND` the returned free pointer.

**Inputs** (`Sr2lkrtCoreIn`), all in the memory `μ` at the call: the instance CSR below `TUP`;
the labelled edge table (`sr2lkrtEd`, 9 words per edge, `lst` a duplicate-free listing of the
edges) at `EDG`; the phases at `PH`; the tuple table at `TT` (8 words per tuple
`(pop, cR, cJ, VOF, JOF, SIG, nSig, SB)`) and the per-tuple arrays `VOF τ`, `JOF τ`, `SIG τ`, all in
`[TUP + 1 + 16 nT, REC)`. The core writes only at addresses `≥ REC` and the tuple count and
headers in `[TUP, TUP + 1 + 16 nT)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Procedure numbers of the core. -/
structure Sr2lkrtCoreIx where
  recs : ℕ
  edge : ℕ
  sort : ℕ
  gp : ℕ
  tl : ℕ
  tp : ℕ
  q : Sr2lkrtTpProcs

/-- The core body. -/
def sr2lkrtCoreBody (x : Sr2lkrtCoreIx) : Stmt :=
  sr2lkrtC1 x.recs x.sort ;; sr2lkrtC2 x.q.fill x.gp x.q.psd ;;
  .call x.tl [v 10, v 11, v 12, v 27, v 13, v 4, v 14, v 15, v 16, v 17, v 25, v 20, v 21, v 23] 0

/-- The procedures of the core are installed. -/
structure Sr2lkrtCoreAt (P : Program) (x : Sr2lkrtCoreIx) : Prop where
  recs : P[x.recs]? = some (sr2lkrtRecsBody x.edge)
  edge : P[x.edge]? = some sr2lkrtEdgeBody
  sort : P[x.sort]? = some APSPResearch.Frontier.h2q3sSortBody
  gp : P[x.gp]? = some sr2lkrtGpBody
  tl : P[x.tl]? = some (sr2lkrtTlBody x.tp)
  tp : P[x.tp]? = some (sr2lkrtTpBody x.q)
  tcp : P[x.q.tcp]? = some (sr2lkrtTcpBody x.q.gat)
  gat : P[x.q.gat]? = some sr2lkrtGatherBody
  psd : P[x.q.psd]? = some sr2lkrtPsdBody
  op : P[x.q.op]? = some (sr2lkrtOpBody x.q.fill)
  sp : P[x.q.sp]? = some sr2lkrtSpBody
  fill : P[x.q.fill]? = some sr2lkrtFillBody
  sh : P[x.q.sh]? = some sr2lkrtShiftBody

variable {numR numI numJ w nP : ℕ}

/-- The first free address after the global data. -/
def sr2lkrtF0 (REC m nS nP : ℕ) : ℕ := REC + 22 * m + 2 + 3 * nS + nP

/-- The end of the written tuple system. -/
def sr2lkrtTEnd {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    (lab : Sr2lvtLab numR numJ nP) (lst : List (Sr2lcEdge numR numJ nP)) (REC : ℕ) : ℕ :=
  sr2lkrtFr (sr2lkrtF0 REC (sr2lkrtQ csr lst).length (sr2lkrtSB lab lab.nT) nP) numI lab.cR lab.cJ
    (fun τ ρ => (lab.vOf τ ρ).val) csr.eOff lab.nT

/-- Time of the core. -/
def sr2lkrtCoreT {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    (lab : Sr2lvtLab numR numJ nP) (lst : List (Sr2lcEdge numR numJ nP)) : ℕ :=
  sr2lkrtC1T lst.length (sr2lkrtQ csr lst).length +
    sr2lkrtC2T (sr2lkrtQ csr lst).length (sr2lkrtSB lab lab.nT) nP +
    sr2lkrtTlT numI lab.cR lab.cJ (fun τ ρ => (lab.vOf τ ρ).val) csr.eOff lab.nT + 20

/-- The inputs of the core. -/
structure Sr2lkrtCoreIn (lim : Limits) {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP)
    (ξ : ℕ → ZMod (2 ^ w)) (lab : Sr2lvtLab numR numJ nP) (lst : List (Sr2lcEdge numR numJ nP))
    (EDG PH REC TT TUP : ℕ) (VOF JOF SIG : ℕ → ℕ) : Prop where
  std : Std lim
  lr : Sr2lkrtLR csr
  nd : lst.Nodup
  eset : lst.toFinset = sr2lcEdges inst π F
  labok : Sr2lvtLabOK inst π F lab
  rp : Sr2lvtRpOK inst π F lab
  w2 : 2 * ((2 ^ w : ℕ) : ℤ) ≤ lim.word
  vb : ((numR + numJ + numI + 2 ^ w : ℕ) : ℤ) ≤ lim.word
  edgb : TUP + 1 + 16 * lab.nT ≤ EDG ∧ EDG + 9 * lst.length ≤ REC
  eds : ∀ q < lst.length, ∀ f < 9, μ (EDG + 9 * q + f) = (sr2lkrtEd π F lab lst q f : ℤ) ∧
    (sr2lkrtEd π F lab lst q f : ℤ) ≤ lim.word
  blw : csr.L_OFF + numR * numJ < TUP ∧ csr.L_VAL + csr.lOff (numR * numJ) ≤ TUP ∧
    csr.T_TAB + numI * numJ ≤ TUP ∧ csr.E_OFF + numR + 1 ≤ TUP ∧ csr.E_I + csr.eOff numR ≤ TUP ∧
    csr.E_D + csr.eOff numR ≤ TUP
  phs : ∀ (v : Fin numR) (a : Fin nP), μ (PH + (F.cls (v, a)).val) =
    ((ξ (F.cls (v, a)).val).val : ℤ) ∧ PH + (F.cls (v, a)).val < REC
  ttb : TUP + 1 + 16 * lab.nT ≤ TT ∧ TT + 8 * lab.nT ≤ REC
  ttab : ∀ τ < lab.nT, μ (TT + 8 * τ) = lab.pop τ ∧ μ (TT + 8 * τ + 1) = lab.cR τ ∧
    μ (TT + 8 * τ + 2) = lab.cJ τ ∧ μ (TT + 8 * τ + 3) = VOF τ ∧ μ (TT + 8 * τ + 4) = JOF τ ∧
    μ (TT + 8 * τ + 5) = SIG τ ∧ μ (TT + 8 * τ + 6) = (lab.sig τ).length ∧
    μ (TT + 8 * τ + 7) = sr2lkrtSB lab τ
  vofs : ∀ τ < lab.nT, TUP + 1 + 16 * lab.nT ≤ VOF τ ∧ VOF τ + lab.cR τ ≤ REC ∧
    ∀ ρ < lab.cR τ, μ (VOF τ + ρ) = ((lab.vOf τ ρ).val : ℤ)
  jofs : ∀ τ < lab.nT, TUP + 1 + 16 * lab.nT ≤ JOF τ ∧ JOF τ + lab.cJ τ ≤ REC ∧
    ∀ j < lab.cJ τ, μ (JOF τ + j) = ((lab.jOf τ j).val : ℤ)
  sigs : ∀ τ < lab.nT, TUP + 1 + 16 * lab.nT ≤ SIG τ ∧ SIG τ + (lab.sig τ).length ≤ REC ∧
    ∀ q (hq : q < (lab.sig τ).length), μ (SIG τ + q) = ((lab.sig τ)[q] : ℤ)
  space : sr2lkrtTEnd csr lab lst REC ≤ lim.space

theorem sr2lkrt_core_T {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    {q : ℕ} (hq : q < numI * numJ) : 0 ≤ μ (csr.T_TAB + q) ∧ μ (csr.T_TAB + q) < 2 ^ w := by
  have hJ : 0 < numJ := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
  have hi : q / numJ < numI := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hT := csr.hT ⟨q / numJ, hi⟩ ⟨q % numJ, Nat.mod_lt _ hJ⟩
  simp only at hT
  rw [add_assoc, Nat.div_add_mod' q numJ] at hT
  rw [hT]
  exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

set_option maxHeartbeats 4000000 in
/-- The inputs of tuple `τ` before the loop. -/
theorem sr2lkrt_core_tpIn {lim : Limits} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    {csr : SrListCsr inst μ} {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP}
    {ξ : ℕ → ZMod (2 ^ w)} {lab : Sr2lvtLab numR numJ nP} {lst : List (Sr2lcEdge numR numJ nP)}
    {EDG PH REC TT TUP : ℕ} {VOF JOF SIG : ℕ → ℕ}
    (hin : Sr2lkrtCoreIn lim csr π F ξ lab lst EDG PH REC TT TUP VOF JOF SIG)
    {μ5 : ℕ → ℤ} (hlow : ∀ x < REC, μ5 x = μ x) {FREE0 KEYS GOFF LOFFG m : ℕ}
    (hlof : ∀ s ≤ sr2lkrtSB lab lab.nT, 0 ≤ μ5 (LOFFG + s) ∧ μ5 (LOFFG + s) ≤ m)
    (hKs : KEYS + m ≤ lim.space) (hGs : GOFF + m ≤ lim.space)
    (hL : LOFFG + sr2lkrtSB lab lab.nT + 1 ≤ FREE0) (hR : REC ≤ FREE0) (hRL : REC ≤ LOFFG)
    (hsp : sr2lkrtFr FREE0 numI lab.cR lab.cJ (fun τ ρ => (lab.vOf τ ρ).val) csr.eOff lab.nT ≤
      lim.space) {τ : ℕ} (hτ : τ < lab.nT) :
    Sr2lkrtTpIn lim μ5
      (sr2lkrtFr FREE0 numI lab.cR lab.cJ (fun τ ρ => (lab.vOf τ ρ).val) csr.eOff τ)
      (TUP + 1 + 16 * τ) numI (lab.cR τ) (lab.cJ τ) numJ (VOF τ) (JOF τ) (sr2lkrtSB lab τ)
      csr.T_TAB csr.E_OFF csr.E_I csr.E_D LOFFG KEYS GOFF (fun ρ => (lab.vOf τ ρ).val)
      (fun j => (lab.jOf τ j).val) csr.eOff ∧
    Sr2lkrtSrcIn (fun x => x < FREE0 ∧ (x < TUP + 1 ∨ TUP + 1 + 16 * lab.nT ≤ x)) numI
      (lab.cR τ) (lab.cJ τ) numJ (VOF τ) (JOF τ) (sr2lkrtSB lab τ) csr.T_TAB csr.E_OFF csr.E_I
      csr.E_D LOFFG (fun ρ => (lab.vOf τ ρ).val) csr.eOff := by
  obtain ⟨hstd, -, -, -, -, -, -, hvb, -, -, ⟨b1, b2, b3, b4, b5, b6⟩, -, ⟨t1, t2⟩, -, hvof, hjof,
    -, -⟩ := hin
  have hsw := hstd.space_le
  set Fr := sr2lkrtFr FREE0 numI lab.cR lab.cJ (fun τ ρ => (lab.vOf τ ρ).val) csr.eOff with hFr
  have hF0 : FREE0 ≤ Fr τ := sr2lkrtFr_mono _ _ _ _ _ _ (Nat.zero_le τ)
  have hF1 : Fr (τ + 1) ≤ Fr lab.nT := sr2lkrtFr_mono _ _ _ _ _ _ (by omega)
  have hF2 : Fr (τ + 1) = sr2lkrtTpEnd (Fr τ) numI (lab.cR τ) (lab.cJ τ)
      (sr2lkrtPre (sr2lkrtTrl (fun ρ => (lab.vOf τ ρ).val) csr.eOff) (lab.cR τ)) := rfl
  have hSB := sr2lkrtSB_mono lab (show τ + 1 ≤ lab.nT by omega)
  rw [sr2lkrtSB_succ] at hSB
  obtain ⟨v1, v2, v3⟩ := hvof τ hτ
  obtain ⟨j1, j2, j3⟩ := hjof τ hτ
  have hTUP : TUP ≤ REC := by omega
  have heo : ∀ v ≤ numR, csr.eOff v ≤ csr.eOff numR := fun v hv => csr.eOff_mono_le hv le_rfl
  have hw : ((2 ^ w : ℕ) : ℤ) ≤ lim.word := by push_cast at hvb ⊢; omega
  have hnI : (numI : ℤ) ≤ lim.word := by
    have : (0 : ℤ) ≤ 2 ^ w := by positivity
    push_cast at hvb ⊢; omega
  refine ⟨⟨⟨by omega, by omega, by omega, by omega, by omega, by rw [← hF2]; omega⟩, hsw, hnI,
    fun ρ hρ => ?_, fun j hj => ?_, fun q hq => ?_, fun idx hidx => ?_, ?_, by omega⟩,
    ⟨fun ρ hρ => ?_, fun j hj => by omega, fun q hq => by omega, fun idx hidx => by omega⟩⟩
  · beta_reduce
    have hv := (lab.vOf τ ρ).isLt
    have e1 := heo _ (show (lab.vOf τ ρ).val + 1 ≤ numR by omega)
    refine ⟨by rw [hlow _ (by omega)]; exact v3 ρ hρ, by
        rw [hlow _ (by omega)]; exact csr.heOff_mem _ (by omega), by
        rw [hlow _ (by omega), show csr.E_OFF + 1 + (lab.vOf τ ρ).val =
          csr.E_OFF + ((lab.vOf τ ρ).val + 1) by ring]
        exact csr.heOff_mem _ (by omega),
      csr.heOff_mono _ hv, by omega, by omega, by omega, ?_, fun q hq => ?_⟩
    · have : ((csr.eOff ((lab.vOf τ ρ).val + 1) : ℕ) : ℤ) ≤ lim.space := by
        exact_mod_cast (show csr.eOff ((lab.vOf τ ρ).val + 1) ≤ lim.space by
          have : Fr τ ≤ Fr (τ + 1) := sr2lkrtFr_mono _ _ _ _ _ _ (show τ ≤ τ + 1 by omega)
          omega)
      omega
    · obtain ⟨m1, m2⟩ := csr.he_mem q (by omega)
      rw [hlow _ (by omega), hlow _ (by omega), m1, m2, abs_le, abs_le]
      have := (csr.eI q).isLt
      have := sr2lkrt_val_lt (csr.eD q)
      push_cast at hvb this ⊢
      refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  · rw [hlow _ (by omega)]; exact ⟨j3 j hj, (lab.jOf τ j).isLt⟩
  · rw [hlow _ (by omega), abs_le]
    have := sr2lkrt_core_T csr hq
    push_cast at hw; constructor <;> omega
  · obtain ⟨a, b⟩ := hlof (sr2lkrtSB lab τ + idx) (by omega)
    rw [add_assoc]
    have : (m : ℤ) ≤ lim.space := by exact_mod_cast (show m ≤ lim.space by omega)
    exact ⟨a, by omega⟩
  · obtain ⟨a, b⟩ := hlof (sr2lkrtSB lab τ) (by omega)
    have h1 : ((KEYS + m : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hKs
    have h2 : ((GOFF + m : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hGs
    push_cast at h1 h2
    rw [abs_le, abs_le]
    refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  · beta_reduce
    have hv := (lab.vOf τ ρ).isLt
    have e1 := heo _ (show (lab.vOf τ ρ).val + 1 ≤ numR by omega)
    exact ⟨⟨by omega, Or.inr (by omega)⟩, ⟨by omega, Or.inl (by omega)⟩,
      ⟨by omega, Or.inl (by omega)⟩, fun q hq => ⟨⟨by omega, Or.inl (by omega)⟩,
        ⟨by omega, Or.inl (by omega)⟩⟩⟩

theorem sr2lkrt_pl_set {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    (hLR : Sr2lkrtLR csr) (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP)
    (ξ : ℕ → ZMod (2 ^ w)) (lab : Sr2lvtLab numR numJ nP) {lst : List (Sr2lcEdge numR numJ nP)}
    (hset : lst.toFinset = sr2lcEdges inst π F) :
    (sr2lkrtPL π F ξ lab (sr2lkrtQ csr lst)).toFinset = sr2lkrtPairs inst π F := by
  ext q
  rw [List.mem_toFinset, (sr2lkrt_pl_perm π F ξ lab _).mem_iff, sr2lkrt_mem_Q csr hLR,
    sr2lkrt_mem_pairs, ← hset, List.mem_toFinset]

set_option maxHeartbeats 16000000 in
/-- **The tuple core.** -/
theorem sr2lkrtCore_meets {lim : Limits} {P : Program} {p d : ℕ} (x : Sr2lkrtCoreIx)
    (hp : P[p]? = some (sr2lkrtCoreBody x)) (hx : Sr2lkrtCoreAt P x) (hd : d + 5 < lim.depth)
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP} {ξ : ℕ → ZMod (2 ^ w)}
    {lab : Sr2lvtLab numR numJ nP} {lst : List (Sr2lcEdge numR numJ nP)}
    {EDG PH REC TT TUP : ℕ} {VOF JOF SIG : ℕ → ℕ}
    (hin : Sr2lkrtCoreIn lim csr π F ξ lab lst EDG PH REC TT TUP VOF JOF SIG) :
    Meets lim P p d (sr2lkrtCA lst.length EDG csr.L_OFF csr.L_VAL numJ PH (2 ^ w) REC
        (sr2lkrtSB lab lab.nT) nP lab.nT TT TUP numI csr.T_TAB csr.E_OFF csr.E_I csr.E_D) μ
      (sr2lkrtCoreT csr lab lst) fun r μ' =>
      r = (sr2lkrtTEnd csr lab lst REC : ℤ) ∧ TUP ≤ sr2lkrtTEnd csr lab lst REC ∧
      Sr2TupMemLoc μ' TUP (sr2lkrtTEnd csr lab lst REC)
        (sr2lvtTups inst π F (Sr2lcRd.ofCsr csr) ξ lab) ∧
      ∀ a < TUP, μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lkrtCoreBody
  have hsw := hin.std.space_le
  set Q := sr2lkrtQ csr lst with hQ
  set m := Q.length with hm
  set nS := sr2lkrtSB lab lab.nT with hnS
  set PL := sr2lkrtPL π F ξ lab Q with hPL
  set FREE0 := sr2lkrtF0 REC m nS nP with hFREE0
  set Fr := sr2lkrtFr FREE0 numI lab.cR lab.cJ (fun τ ρ => (lab.vOf τ ρ).val) csr.eOff with hFr
  have hTE : sr2lkrtTEnd csr lab lst REC = Fr lab.nT := rfl
  have hlen : (sr2lkrtQ csr lst).length = m := rfl
  have hnS' : sr2lkrtSB lab lab.nT = nS := rfl
  have hF0d : sr2lkrtF0 REC m nS nP = FREE0 := rfl
  rw [hTE]
  have hF0 : FREE0 ≤ Fr lab.nT := sr2lkrtFr_mono _ _ _ _ _ _ (Nat.zero_le _)
  have hsp : Fr lab.nT ≤ lim.space := hin.space
  unfold sr2lkrtF0 at hFREE0
  obtain ⟨e1, e2⟩ := hin.edgb
  obtain ⟨t1, t2⟩ := hin.ttb
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hin.blw
  set A := sr2lkrtCA lst.length EDG csr.L_OFF csr.L_VAL numJ PH (2 ^ w) REC nS nP lab.nT TT TUP
    numI csr.T_TAB csr.E_OFF csr.E_I csr.E_D with hA
  -- part 1
  have C1 := sr2lkrtC1_ends (d := d) hx.recs hx.edge hx.sort hin.std (by omega) csr hin.lr π F ξ
    lab lst (loc := frame A) (fun i hi => rfl) hin.w2 e2 hin.eds ⟨by omega, by omega⟩ hin.phs
    (by omega)
  refine Ends.pieceThen C1 (fun σ ⟨μ2, hm2, hl, h18, h19, hseg, hfr2⟩ => ?_)
    (by simp only [sr2lkrtCoreT]; omega)
  obtain ⟨loc2, mem2⟩ := σ
  simp only at hm2 hl h18 h19
  subst hm2
  have fa : ∀ i < 18, loc2 i = A.getD i 0 := fun i hi => hl i hi
  have l7 : loc2 7 = (REC : ℤ) := by simpa [hA, sr2lkrtCA] using fa 7 (by norm_num)
  have l8 : loc2 8 = (nS : ℤ) := by simpa [hA, sr2lkrtCA] using fa 8 (by norm_num)
  have l9 : loc2 9 = (nP : ℤ) := by simpa [hA, sr2lkrtCA] using fa 9 (by norm_num)
  -- part 2
  have hQnd := sr2lkrt_Q_nodup csr hin.lr hin.nd
  have hPLnd : PL.Nodup := sr2lkrt_pl_nodup π F ξ lab hQnd
  have hPLset : PL.toFinset = sr2lkrtPairs inst π F := sr2lkrt_pl_set csr hin.lr π F ξ lab hin.eset
  have hPLmono := sr2lkrt_pl_mono π F ξ lab Q
  have hPLlen : PL.length = m := (sr2lkrt_pl_perm π F ξ lab Q).length_eq
  have C2 := sr2lkrtC2_ends (d := d) hx.fill hx.gp hx.psd (by omega) hsw hin.std.const_le
    (PL := PL) hPLnd hPLset hPLmono hin.labok (loc := loc2) (μ2 := mem2) (REC := REC) (nS := nS)
    (m := m) l7 l8 l9 h18 h19 hPLlen hseg rfl
    (by have := hin.vb; push_cast at this ⊢; omega) (by omega)
  refine Ends.pieceThen C2 (fun σ ⟨μ5, hm5, hl5, k20, k21, k23, k25, k27, glob, hGend, hlof5,
    hfr5⟩ => ?_) (by simp only [sr2lkrtCoreT, hlen, hnS']; omega)
  obtain ⟨loc5, mem5⟩ := σ
  simp only at hm5 hl5 k20 k21 k23 k25 k27
  subst mem5
  have hlow : ∀ x < REC, μ5 x = μ x := fun x hx => by
    rw [hfr5 x (Or.inl (by omega)), hfr2 x (Or.inl hx)]
  have g : ∀ i < 18, loc5 i = A.getD i 0 := fun i hi => by rw [hl5 i (by omega)]; exact fa i hi
  have hpre : ∀ s ≤ nS, 0 ≤ μ5 (REC + 22 * m + 1 + 2 * nS + s) ∧
      μ5 (REC + 22 * m + 1 + 2 * nS + s) ≤ m := by
    intro s hs
    rw [hlof5 s hs]
    refine ⟨by positivity, ?_⟩
    have h1 := sr2lkrtPre_mono (fun r => sr2lkrtGh (sr2lkrtPsl lab PL) (sr2lkrtPkk π F ξ PL) r m) hs
    rw [← hPLlen] at h1 ⊢
    have h2 : sr2lkrtPre (fun r => sr2lkrtGh (sr2lkrtPsl lab PL) (sr2lkrtPkk π F ξ PL) r
        PL.length) nS ≤ PL.length := by
      rw [sr2lkrt_pre_gh hPLmono]
      exact le_trans (Finset.card_filter_le _ _) (by
        unfold sr2lkrtD; exact le_trans Finset.card_image_le (by rw [Finset.card_range]))
    exact_mod_cast le_trans h1 h2
  -- the tuple loop
  have hTl := sr2lkrtTl_meets (d := d + 1) x.q hx.tl hx.tp hx.tcp hx.gat hx.psd hx.op hx.sp
    hx.fill hx.sh (by omega) (μ := μ5) (nT := lab.nT) (TT := TT) (TUP := TUP) (FREE0 := FREE0)
    (nI := numI) (nJ := numJ) (sT := csr.T_TAB) (sEO := csr.E_OFF) (sEI := csr.E_I)
    (sED := csr.E_D) (LOFFG := REC + 22 * m + 1 + 2 * nS) (KEYS := REC + 16 * m)
    (GOFF := REC + 17 * m) (LPG := REC + 18 * m + 1 + nS)
    lab.pop lab.cR lab.cJ VOF JOF SIG (fun τ => (lab.sig τ).length) (sr2lkrtSB lab)
    (fun τ ρ => (lab.vOf τ ρ).val) (fun τ j => (lab.jOf τ j).val) csr.eOff
    ⟨t1, by omega⟩ (by omega) hsw
    (fun τ hτ => by
      obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := hin.ttab τ hτ
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hlow _ (by omega)] <;> assumption)
    (fun τ hτ => (sr2lkrt_core_tpIn hin hlow (FREE0 := FREE0) (KEYS := REC + 16 * m)
      (GOFF := REC + 17 * m) (LOFFG := REC + 22 * m + 1 + 2 * nS) (m := m) hpre (by omega) (by omega)
      (by omega) (by omega) (by omega) hsp hτ).1)
    (fun τ hτ => (sr2lkrt_core_tpIn hin hlow (FREE0 := FREE0) (KEYS := REC + 16 * m)
      (GOFF := REC + 17 * m) (LOFFG := REC + 22 * m + 1 + 2 * nS) (m := m) hpre (by omega) (by omega)
      (by omega) (by omega) (by omega) hsp hτ).2)
  refine Ends.callLast hTl (fun r μ6 ⟨hr, hcnt, hdat, hfr6⟩ => ?_) ?_ (by omega)
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost,
      sr2lkrtCoreT, hlen, hnS']; omega)
  rotate_left
  · have gv : ∀ i < 18, ∀ z : ℤ, A.getD i 0 = z → (v i).Gives lim ⟨loc5, μ5⟩ z :=
      fun i hi z hz => sr2lkrt_gv (by show loc5 i = z; rw [g i hi, hz])
    refine sr2lkrt_argsC (gv 10 (by norm_num) _ (by simp [hA, sr2lkrtCA])) ?_
    refine sr2lkrt_argsC (gv 11 (by norm_num) _ (by simp [hA, sr2lkrtCA])) ?_
    refine sr2lkrt_argsC (gv 12 (by norm_num) _ (by simp [hA, sr2lkrtCA])) ?_
    refine sr2lkrt_argsC (sr2lkrt_gv k27) ?_
    refine sr2lkrt_argsC (gv 13 (by norm_num) _ (by simp [hA, sr2lkrtCA])) ?_
    refine sr2lkrt_argsC (gv 4 (by norm_num) _ (by simp [hA, sr2lkrtCA])) ?_
    refine sr2lkrt_argsC (gv 14 (by norm_num) _ (by simp [hA, sr2lkrtCA])) ?_
    refine sr2lkrt_argsC (gv 15 (by norm_num) _ (by simp [hA, sr2lkrtCA])) ?_
    refine sr2lkrt_argsC (gv 16 (by norm_num) _ (by simp [hA, sr2lkrtCA])) ?_
    refine sr2lkrt_argsC (gv 17 (by norm_num) _ (by simp [hA, sr2lkrtCA])) ?_
    refine sr2lkrt_argsC (sr2lkrt_gv k25) ?_
    refine sr2lkrt_argsC (sr2lkrt_gv k20) ?_
    refine sr2lkrt_argsC (sr2lkrt_gv k21) ?_
    refine sr2lkrt_argsC (sr2lkrt_gv k23) ?_
    exact sr2lkrt_argsN
  -- the result
  dsimp only
  have hlow6 : ∀ y, y < FREE0 → TUP + 1 + 16 * lab.nT ≤ y → μ6 y = μ5 y := fun y h1 h2 =>
    hfr6 y (Or.inl ⟨h1, Or.inr h2⟩)
  have hD := sr2lkrt_D_card_le (sr2lkrtZs π F ξ lab PL) PL.length
  refine ⟨by simp only [Function.update_apply, if_true]; exact hr, by omega, ?_, fun a ha => ?_⟩
  · refine sr2lkrt_memLoc csr (μ := μ5) (PL := PL) (FREE0 := FREE0) (sT := csr.T_TAB)
      (sEI := csr.E_I) (sED := csr.E_D) (APL := REC + 22 * m + 2 + 3 * nS) SIG hdat hcnt
      (sr2lkrt_glob_congr glob (A := REC + 16 * m) (B := FREE0)
        (fun y h1 h2 => hlow6 y h2 (by omega)) ⟨le_rfl, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega⟩)
      (by rw [hlow6 _ (by omega) (by omega), hGend, hPLlen])
      (fun s hs => (hlow6 _ (by omega) (by omega)).symm)
      (fun τ hτ q hq => by
        obtain ⟨s1, s2, s3⟩ := hin.sigs τ hτ
        rw [hlow6 _ (by omega) (by omega), hlow _ (by omega)]; exact s3 q hq)
      (fun i j => by rw [hlow _ (by have := sr2lkrt_mul_lt i.isLt j.isLt; omega), ← add_assoc];
                     exact csr.hT i j)
      (fun q hq => by
        rw [hlow _ (by omega), hlow _ (by omega)]; exact csr.he_mem q hq)
      hin.labok hin.rp ⟨by omega, le_rfl⟩
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega⟩
      (fun τ hτ => by obtain ⟨s1, s2, -⟩ := hin.sigs τ hτ; omega)
  · rw [hfr6 a (Or.inl ⟨by omega, Or.inl (by omega)⟩), hlow a (by omega)]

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
# Hub planner core, stage D1: rates of the building-block times (`ModSr2Hub2PlanQCoreDEdY`)

Prefix `sr2h2qdy`. The `log`-shaped step times (`LdT`, `FldT`, `PtT`, `PopT`, `BsT`, `DdT`, `ZT`,
`FillT`) of a quantity of rate `p` have rate `0` (resp. `p + q` for the fill).
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qdy_ldle (x : ℕ) : sr2lnkrexmLdT x x ≤ 2000 * (Nat.log2 x + 1) ^ 2 := by
  unfold sr2lnkrexmLdT srLog2Steps
  set l := Nat.log2 x
  nlinarith [Nat.zero_le l, Nat.zero_le (l * l)]

theorem sr2h2qdy_ld {p : ℕ} {g : ℕ → ℕ} (h : Sr2h2qdxB p g) :
    Sr2h2qdxB 0 fun n => sr2lnkrexmLdT (g n) (g n) := by
  have := sr2h2qdx_smul 2000 (sr2h2qdx_pow (sr2h2qdx_log2 h) 2)
  exact sr2h2qdx_le (sr2h2qdx_mono this (by simp)) fun n _ => sr2h2qdy_ldle _

theorem sr2h2qdy_log {p : ℕ} {g : ℕ → ℕ} (h : Sr2h2qdxB p g) :
    Sr2h2qdxB 0 fun n => Nat.log2 (g n) := 
  sr2h2qdx_le (sr2h2qdx_log2 h) fun n _ => Nat.le_succ _

theorem sr2h2qdy_fld {p : ℕ} {g : ℕ → ℕ} (h : Sr2h2qdxB p g) :
    Sr2h2qdxB 0 fun n => sr2lake6FldT (g n) := by
  have h1 : Sr2h2qdxB p fun n => g n + 1 := sr2h2qdx_add h (sr2h2qdx_const p 1)
  have := sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_smul 2 (sr2h2qdy_ld h1))
    (sr2h2qdx_smul 90 (sr2h2qdy_log h))) (sr2h2qdx_const 0 800)
  exact sr2h2qdx_le this fun n _ => by unfold sr2lake6FldT; omega

theorem sr2h2qdy_pt {p : ℕ} {g : ℕ → ℕ} (h : Sr2h2qdxB p g) :
    Sr2h2qdxB 0 fun n => sr2lake6PtT (g n) := by
  have := sr2h2qdx_add (sr2h2qdx_add (sr2h2qdy_fld h) (sr2h2qdy_ld h)) (sr2h2qdx_const 0 (80 * 11 + 1000))
  exact sr2h2qdx_le this fun n _ => by unfold sr2lake6PtT; omega

theorem sr2h2qdy_pop {p : ℕ} {g : ℕ → ℕ} (h : Sr2h2qdxB p g) :
    Sr2h2qdxB 0 fun n => sr2lake6PopT (g n) := by
  have := sr2h2qdx_add (sr2h2qdx_smul 8 (sr2h2qdy_ld h)) (sr2h2qdx_const 0 1500)
  exact sr2h2qdx_le this fun n _ => by unfold sr2lake6PopT; omega

theorem sr2h2qdy_bs {p : ℕ} {g : ℕ → ℕ} (h : Sr2h2qdxB p g) :
    Sr2h2qdxB 0 fun n => sr2lake3BsT (g n) := by
  have hl := sr2h2qdx_log2 h
  have := sr2h2qdx_smul 1000 (sr2h2qdx_pow hl 2)
  refine sr2h2qdx_le (sr2h2qdx_mono this (by simp)) fun n _ => ?_
  unfold sr2lake3BsT srLog2Steps
  set l := Nat.log2 (g n)
  nlinarith [Nat.zero_le l, Nat.zero_le (l * l)]

theorem sr2h2qdy_fill {p q : ℕ} {a b : ℕ → ℕ} (ha : Sr2h2qdxB p a) (hb : Sr2h2qdxB q b) :
    Sr2h2qdxB (p + q) fun n => sr2lake3FillT (a n) (b n) := by
  have h1 := sr2h2qdx_mul ha (sr2h2qdx_add hb (sr2h2qdx_const q 30))
  have h2 := sr2h2qdx_add (sr2h2qdx_mono h1 (le_refl _)) (sr2h2qdx_const (p + q) 10)
  exact sr2h2qdx_le h2 fun n _ => by unfold sr2lake3FillT; exact le_rfl

theorem sr2h2qdy_dd {g : ℕ → ℕ} (h : Sr2h2qdxB 0 g) :
    Sr2h2qdxB 0 fun n => sr2lake6DdT (g n) := by
  have := sr2h2qdx_add (sr2h2qdx_mul h (sr2h2qdx_add (sr2h2qdx_smul 60 h) (sr2h2qdx_const 0 700)))
    (sr2h2qdx_const 0 100)
  exact sr2h2qdx_le (by simpa using this) fun n _ => by unfold sr2lake6DdT; exact le_rfl

theorem sr2h2qdy_zt {g : ℕ → ℕ} (h : Sr2h2qdxB 0 g) :
    Sr2h2qdxB 0 fun n => sr2lake6ZT (g n) := by
  have := sr2h2qdx_add (sr2h2qdx_mul h (sr2h2qdx_add (sr2h2qdx_smul 300 h) (sr2h2qdx_const 0 900)))
    (sr2h2qdx_const 0 100)
  exact sr2h2qdx_le (by simpa using this) fun n _ => by unfold sr2lake6ZT; exact le_rfl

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
# W16(d) nested kind: the normalizer chain at the instance (`ModSr2LayNestedKindZbChain`)

Prefix `sr2lnkzh`.

* `sr2lnkzh_nI`: `0 < NI` (a product of radices).
* `sr2lnkzh_hZ`: the split bounds `hi ≤ tg`, `yi ≤ ch` of the instance split.
* **`sr2lnkzh_chain`**: `Z ≤ [pIn = p] Π_g (2 MI_g 2^{hi_g} AI_g)^{ks_g t} Σ_l WI_l +
  [pOut = p] Π_g (2 MO_g 2^{tg_g − hi_g} AO_g)^{ks_g t} Σ_l WO_l`
  (`sr2lnkzs_Z_le` + `sr2lnkzu_pairs_le` + `sr2lnkzk_in_inst` / `sr2lnkzk_out_inst`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lnkzh_nI {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ) (t : ℕ) :
    0 < sr2lnktNI Y t := by
  unfold sr2lnktNI sr2lnklBs
  refine List.prod_pos fun x hx => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  exact sr2lnklR_pos _ _ _ _ _

section Inst

variable {L : Sr2LaySpec} {n nc : ℕ} (hcap : Sr2lnksCaps L n nc) (η : ℚ) (N : ℕ) (es : List ℕ)
  (T : Sr2lnkziTab L nc) (t : ℕ)

local notation "Γz" => sr2lnksGeo L n nc hcap η N es (sr2lnkziOm T)
local notation "Yz" => sr2lnkdSplitOf L n nc hcap η N es (sr2lnkziOm T)

theorem sr2lnkzh_hZ {S : Sr2NodeSpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L) :
    ∀ g, (Yz).hi g ≤ (Γz).tg g ∧ (Yz).yi g ≤ (Γz).ch g := by
  intro g
  show (sr2lnksPos L nc g).h - (sr2lnksPos L nc g).yi ≤
      (sr2lnksPos L nc g).k - (sr2lnksPos L nc g).yi - (sr2lnksPos L nc g).yf ∧
    (sr2lnksPos L nc g).yi ≤ (sr2lnksPos L nc g).yi + (sr2lnksPos L nc g).yf
  by_cases hg : g < L.nb
  · obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL ⟨g, hg⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      h1, h2, -⟩ := sr2lnkza_pos hk hL nc ⟨g, hg⟩ hr
    exact ⟨by simp only at h1 h2; omega, Nat.le_add_right _ _⟩
  · unfold sr2lnksPos; simp only [hg, ↓reduceDIte]; exact ⟨le_rfl, le_rfl⟩

/-- **The normalizer chain** at the instance. -/
theorem sr2lnkzh_chain {S : Sr2NodeSpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (pIn pOut : ℕ) {p α : ℕ} (hα : α < sr2lnkesK L)
    (hu : ∀ g, 0 ≤ sr2lnkprU L p α g) {θ : ℕ → ℚ} (hθ0 : ∀ g, 0 ≤ θ g)
    (hθ : ∀ g, (2 : ℝ) ^ (-((sr2lnkprU L p α g : ℚ) : ℝ)) ≤ θ g)
    (MI MO : ℕ → ℚ) (hMI0 : ∀ g, 0 ≤ MI g) (hMO0 : ∀ g, 0 ≤ MO g)
    (hMI : ∀ g < sr2lnklG (sr2lnksEnt L n nc η N es),
      ∀ (ι₁ : Equiv.Perm (Fin ((Γz).fT g + (Yz).bW g)))
      (φ : Equiv.Perm (Fin ((Γz).fT g + (Yz).bW g + (Yz).fW g))),
      ∑ ι₂, θ g ^ (sr2lnTgt ι₁ φ \ sr2lnTgt ι₂ φ).card ≤ ((Γz).fT g + (Yz).bW g).factorial * MI g)
    (hMO : ∀ g < sr2lnklG (sr2lnksEnt L n nc η N es),
      ∀ (ι₁ : Equiv.Perm (Fin ((Γz).fT g + (Yz).bW g)))
      (φ₁ : Equiv.Perm (Fin ((Γz).fT g + (Yz).bW g + (Yz).fW g))),
      ∑ φ₂, θ g ^ (sr2lnTgt ι₁ φ₁ \ sr2lnEnv φ₂).card ≤
        ((Γz).fT g + (Yz).bW g + (Yz).fW g).factorial * MO g)
    (AI AO : ℕ → ℚ)
    (hAIs : ∀ g < sr2lnklG (sr2lnksEnt L n nc η N es), (Γz).dense g = false →
      ∀ a, 1 + ∑ a' ∈ univ.erase a, θ g ^ ((sr2lnT0 _ _).map (T.κ g a).toEmbedding \
        (sr2lnT0 _ _).map (T.κ g a').toEmbedding).card ≤ AI g)
    (hAId : ∀ g < sr2lnklG (sr2lnksEnt L n nc η N es), (Γz).dense g = true →
      (2 : ℚ) ^ (sr2lnksPos L nc g).yi ≤ AI g)
    (hAOs : ∀ g < sr2lnklG (sr2lnksEnt L n nc η N es), (Γz).dense g = false →
      ∀ i F, 1 + ∑ F' ∈ univ.erase F, θ g ^ (sr2lnTgt (T.κ g i) (T.ψ g F) \
        sr2lnEnv (T.ψ g F')).card ≤ AO g)
    (hAOd : ∀ g < sr2lnklG (sr2lnksEnt L n nc η N es), (Γz).dense g = true →
      (2 : ℚ) ^ (sr2lnksPos L nc g).yf ≤ AO g)
    (WI WO : ℕ → ℚ) (hWI0 : ∀ l, 0 ≤ WI l) (hWO0 : ∀ l, 0 ≤ WO l)
    (hWI : ∀ l l', sr2lnkesWt S L N es p (sr2lnkesQB (Yz) t (false, l, l')) (sr2lnkbrPc (Γz) t)
        (numR / (Γz).PV t + 1) (sr2lnkprMass (Γz) t inst π l) ≤ WI l)
    (hWO : ∀ l, ∀ κ ∈ (((sr2lnktTags (Γz) t).map
        (sr2lnktYOf (Yz) t (sr2lnkprFp0 (Γz))).fam).dedup.filter
        fun κ => κ != (sr2lnktYOf (Yz) t (sr2lnkprFp0 (Γz))).fam l),
      sr2lnkesWt S L N es p (sr2lnkesQB (Yz) t (true, l, κ)) (sr2lnkbrPc (Γz) t)
        (numR / (Γz).PV t + 1) (sr2lnkprMass (Γz) t inst π l) ≤ WO l) :
    (sr2lnkesData (Yz) t S L N es inst π pIn pOut).Z ((Yz).nd t) (sr2lnkdRad (Yz))
        (p * sr2lnkesK L + α) ≤
      (if pIn = p then (∏ g ∈ range (sr2lnklG (sr2lnksEnt L n nc η N es)),
          (2 * MI g * ((2 : ℚ) ^ (Yz).hi g * AI g)) ^ ((Γz).ks g * t)) *
          ((sr2lnktTags (Γz) t).map WI).sum else 0) +
      (if pOut = p then (∏ g ∈ range (sr2lnklG (sr2lnksEnt L n nc η N es)),
          (2 * MO g * ((2 : ℚ) ^ ((Γz).tg g - (Yz).hi g) * AO g)) ^ ((Γz).ks g * t)) *
          ((sr2lnktTags (Γz) t).map WO).sum else 0) := by
  have hZ := sr2lnkzh_hZ hcap η N es T hk hL
  have hdvdI : ∀ g < sr2lnklG (sr2lnksEnt L n nc η N es),
      ((Γz).fT g + (Yz).bW g).factorial ∣ sr2lnkdRad (Yz) := fun g hg =>
    (sr2lnkdRad_dvd (Yz) hg).1
  have hdvdO : ∀ g < sr2lnklG (sr2lnksEnt L n nc η N es),
      ((Γz).fT g + (Yz).bW g + (Yz).fW g).factorial ∣ sr2lnkdRad (Yz) := fun g hg => by
    have := (sr2lnkdRad_dvd (Yz) hg).2
    rwa [(Yz).hS g, ← add_assoc] at this
  have h1 := sr2lnkzs_Z_le (Yz) t S L N es inst π pIn pOut hα (sr2lnkdRad_pos (Yz)) hZ
    (sr2lnkzh_nI (Yz) t) hdvdI hdvdO hu hθ MI MO hMI hMO
  have hRI := sr2lnkzk_in_inst hcap η N es T t hZ θ hθ0 AI hAIs hAId
  have hRO := sr2lnkzk_out_inst hcap η N es T t hZ θ hθ0 AO hAOs hAOd
  have h2 := sr2lnkzu_pairs_le (Yz) t pIn pOut p (fun k => sr2lnkesWt S L N es p (sr2lnkesQB (Yz) t k)
    (sr2lnkbrPc (Γz) t) (numR / (Γz).PV t + 1) (sr2lnkprMass (Γz) t inst π k.2.1)) WI WO θ hθ0 MI MO hMI0 hMO0 _ _ hWI hWO
    hWI0 hWO0 hRI hRO
  refine h1.trans ?_
  have hpow : (2 : ℚ) ^ (sr2lnkecBlocks (Γz) t).length =
      ∏ g ∈ range (sr2lnklG (sr2lnksEnt L n nc η N es)), (2 : ℚ) ^ ((Γz).ks g * t) := by
    rw [sr2lnkze_blocks_len, prod_pow_eq_pow_sum]
  have h2pos : (0 : ℚ) ≤ 2 ^ (sr2lnkecBlocks (Γz) t).length := by positivity
  refine (mul_le_mul_of_nonneg_left h2 h2pos).trans ?_
  rw [mul_add, sr2lnkze_blocks_prod (Γ := Γz) t MI, sr2lnkze_blocks_prod (Γ := Γz) t MO]
  have hS0 : ∀ W : ℕ → ℚ, (∀ l, 0 ≤ W l) → 0 ≤ ((sr2lnktTags (Γz) t).map W).sum :=
    fun W hW => List.sum_nonneg fun x hx => by
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx; exact hW l
  refine add_le_add ?_ ?_
  · split_ifs
    · rw [hpow, ← mul_assoc, ← mul_assoc, ← prod_mul_distrib, ← prod_mul_distrib]
      simp only [← mul_pow]
      exact le_of_eq (by congr 1)
    · simp
  · split_ifs
    · rw [hpow, ← mul_assoc, ← mul_assoc, ← prod_mul_distrib, ← prod_mul_distrib]
      simp only [← mul_pow]
      exact le_of_eq (by congr 1)
    · simp

end Inst

/-! ## Fin products and the grouping at the instance -/

/-- Products over the groups of an instance are products over the blocks. -/
theorem sr2lnkzh_fin_prod {M : Type*} [CommMonoid M] (L : Sr2LaySpec) (n nc : ℕ)
    (hcap : Sr2lnksCaps L n nc) (η : ℚ) (N : ℕ) (es : List ℕ)
    (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g))) (t : ℕ)
    (f : ℕ → M) :
    ∏ g ∈ range (sr2lnklG (sr2lnksEnt L n nc η N es)),
        f g ^ ((sr2lnksGeo L n nc hcap η N es om).ks g * t) =
      ∏ j : Fin L.nb, f j ^ (sr2lnksKs L nc η N es j * t) := by
  rw [sr2lnks_G, ← Fin.prod_univ_eq_prod_range]
  refine prod_congr rfl fun j _ => ?_
  rw [sr2lnks_geo_ks]; unfold sr2lnklmKs; simp only [j.2, ↓reduceDIte]

/-- **The grouping at the instance**, in the form of `sr2lnkzx_three` (`n_j = ks_j t`). -/
theorem sr2lnkzh_group {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {nc : ℕ}
    (hnc : 0 < nc) {η : ℚ} {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lnksXs N es))
    (hLr : (sr2lnkK L : ℝ) * sr2lnkBp L nc ≤ sr2lnksLr L η N) :
    (∀ j, ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) * sr2lnksLr L η N ≤
        ((sr2lnksKs L nc η N es j * sr2lnksT L nc η N es : ℕ) : ℝ) * sr2lnkBp L nc) ∧
    ∀ c : Fin L.nb → ℝ, (∀ j, 0 ≤ c j) →
      (sr2lnkBp L nc : ℝ) * ∑ j, ((sr2lnksKs L nc η N es j * sr2lnksT L nc η N es : ℕ) : ℝ) * c j ≤
        sr2lnksLr L η N * ∑ j, ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) * c j +
          sr2lnksLr L η N / (sr2lnkK L) * ∑ j, c j +
          (sr2lnkBp L nc : ℝ) * (1 + (L.nb : ℝ) / (sr2lnkK L)) * ∑ j, c j := by
  have hbp : 0 < sr2lnkBp L nc :=
    Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hlam : ∀ j, (0 : ℝ) ≤ ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) := fun j => by
    exact_mod_cast hL.lam_nonneg _ hdom j
  have hsum : ∑ j, ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) = 1 := by
    rw [← Rat.cast_sum, hL.lam_sum _ hdom, Rat.cast_one]
  refine ⟨fun j => ?_, fun c hc => ?_⟩
  · have hcov := (sr2lnks_group hL hnc hdom hLr).2.2 j
    refine hcov.trans (le_of_eq ?_)
    push_cast; ring
  · have hcost : (sr2lnkBp L nc : ℝ) * ((sr2lnksT L nc η N es : ℝ) *
        ∑ j, (sr2lnksKs L nc η N es j : ℝ) * c j) ≤
        sr2lnksLr L η N * ∑ j, ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) * c j +
          sr2lnksLr L η N / (sr2lnkK L) * ∑ j, c j +
          (sr2lnkBp L nc : ℝ) * (1 + (L.nb : ℝ) / (sr2lnkK L)) * ∑ j, c j :=
      (sr2lnk_group _ hlam hsum hbp (sr2lnkK_pos L) hLr c hc).2.2.2
    refine le_trans (le_of_eq ?_) hcost
    push_cast
    congr 1
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j _ => by ring

/-! ## The weights of a side -/

/-- **Inside weights**: with `numR < PV`, `Wt(q = Pc) = Pw(x₁) + Pw(x₂) 2^{Pc} + Pw(x₃) m`. -/
theorem sr2lnkzh_wt_in (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (p pc numR PV m : ℕ)
    (hR : numR < PV) :
    sr2lnkesWt S L N es p pc pc (numR / PV + 1) m =
      sr2lnkesPw N ((sr2stChild S L N es [] p false).A + (sr2stChild S L N es [] p false).B +
        (sr2stChild S L N es [] p false).R) +
      sr2lnkesPw N ((sr2stChild S L N es [] p false).A + (sr2stChild S L N es [] p false).B) *
        2 ^ pc + sr2lnkesPw N (sr2stChild S L N es [] p false).A * m := by
  unfold sr2lnkesWt
  rw [Nat.div_eq_of_lt hR, mul_div_assoc, div_self (by positivity)]
  push_cast; ring

/-- **Outside weights**: with `numR < PV`,
`Wt(q) = Pw(x₁) 2^q / 2^{Pc} + Pw(x₂) 2^q + Pw(x₃) m`. -/
theorem sr2lnkzh_wt_out (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ)
    (p q pc numR PV m : ℕ) (hR : numR < PV) :
    sr2lnkesWt S L N es p q pc (numR / PV + 1) m =
      sr2lnkesPw N ((sr2stChild S L N es [] p false).A + (sr2stChild S L N es [] p false).B +
        (sr2stChild S L N es [] p false).R) * 2 ^ q / 2 ^ pc +
      sr2lnkesPw N ((sr2stChild S L N es [] p false).A + (sr2stChild S L N es [] p false).B) *
        2 ^ q + sr2lnkesPw N (sr2stChild S L N es [] p false).A * m := by
  unfold sr2lnkesWt
  rw [Nat.div_eq_of_lt hR]
  push_cast; ring

/-- **A side as three terms**: `Π X^n · Σ_l (a₁ + a₂ + b m_l) ≤ a₁ Π (X T)^n + a₂ Π (X T)^n +
b M Π X^n`, from the tag count `#tags ≤ Π T^n` and the mass `Σ m ≤ M`. -/
theorem sr2lnkzh_side {ι : Type*} (s : Finset ι) (X T : ι → ℚ) (n : ι → ℕ) (hX : ∀ g, 0 ≤ X g)
    (tags : List ℕ) (mass : ℕ → ℚ) {a1 a2 b M : ℚ}
    (hsum : (tags.map fun l => a1 + a2 + b * mass l).sum ≤ (a1 + a2) * ∏ g ∈ s, T g ^ n g + b * M) :
    (∏ g ∈ s, X g ^ n g) * (tags.map fun l => a1 + a2 + b * mass l).sum ≤
      a1 * ∏ g ∈ s, (X g * T g) ^ n g + a2 * ∏ g ∈ s, (X g * T g) ^ n g +
        (b * M) * ∏ g ∈ s, X g ^ n g := by
  have hP : 0 ≤ ∏ g ∈ s, X g ^ n g := prod_nonneg fun g _ => pow_nonneg (hX g) _
  refine (mul_le_mul_of_nonneg_left hsum hP).trans (le_of_eq ?_)
  simp only [mul_pow, prod_mul_distrib]
  ring

/-! ## The block factors at the instance -/

section Blk

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
include hk hL

/-- **Inside block factor**: `2 MF 2^{h−yi} AI ≤ κ 2^{b h} 2^{−b(χF + min(yi, χ))}` (rates). -/
theorem sr2lnkzh_x_in (nc : ℕ) (j : Fin L.nb) {pc : ℚ} {row : Sr2HighAnchor} {grouped : Bool}
    (hr : (L.blk j).lrec = .nested pc row grouped) {M MF χ χF : ℚ}
    (hM : (M : ℝ) ≤ sr2lnkzbC L nc j * (2 : ℝ) ^ (-((sr2lnkBp L nc : ℝ) * (χ : ℝ))))
    (hMF : (MF : ℝ) ≤ sr2lnkzbC L nc j * (2 : ℝ) ^ (-((sr2lnkBp L nc : ℝ) * (χF : ℝ)))) :
    (((2 * MF * ((2 : ℚ) ^ ((sr2lnksPos L nc j).h - (sr2lnksPos L nc j).yi) *
        (1 + max 1 (2 ^ (sr2lnksPos L nc j).yi * M) * (sr2lnkzbLg L nc j : ℚ)))) : ℚ) : ℝ) ≤
      sr2lnkznK L nc j * (2 : ℝ) ^ ((sr2lnkBp L nc : ℝ) * ((row.h : ℚ) : ℝ)) *
        (2 : ℝ) ^ (-((sr2lnkBp L nc : ℝ) * ((χF + min row.chunks.2.2.1 χ : ℚ) : ℝ))) := by
  obtain ⟨-, -, -, -, -, -, -, -, cyi, -, -, ch, -, -, -, -, -, -, -, -, -, -, -, -, -, hyh,
    -⟩ := sr2lnkza_pos hk hL nc j hr
  have hy : (((sr2lnksPos L nc j).yi : ℕ) : ℝ) = (sr2lnkBp L nc : ℝ) * ((row.chunks.2.2.1 : ℚ) : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) cyi; push_cast at this; exact this
  have h := sr2lnkze_blk (Br := (sr2lnkBp L nc : ℝ)) (a := (sr2lnksPos L nc j).h - (sr2lnksPos L nc j).yi)
    (Lg := sr2lnkzbLg L nc j) hy (sr2lnkzb_C_ge L nc j) (Nat.cast_nonneg _) hM hMF
  have ha : ((((sr2lnksPos L nc j).h - (sr2lnksPos L nc j).yi : ℕ) : ℝ) +
      (((sr2lnksPos L nc j).yi : ℕ) : ℝ)) = (sr2lnkBp L nc : ℝ) * ((row.h : ℚ) : ℝ) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hyh]
    have := congrArg (fun q : ℚ => (q : ℝ)) ch; push_cast at this; exact this
  rw [ha] at h
  unfold sr2lnkznK
  push_cast at h ⊢
  convert h using 3

/-- **Outside block factor**: `2 MF 2^{tg−hi} AO ≤ κ 2^{b(k−h)} 2^{−b(χF + min(yf, χ))}`. -/
theorem sr2lnkzh_x_out (nc : ℕ) (j : Fin L.nb) {pc : ℚ} {row : Sr2HighAnchor} {grouped : Bool}
    (hr : (L.blk j).lrec = .nested pc row grouped) {M MF χ χF : ℚ}
    (hM : (M : ℝ) ≤ sr2lnkzbC L nc j * (2 : ℝ) ^ (-((sr2lnkBp L nc : ℝ) * (χ : ℝ))))
    (hMF : (MF : ℝ) ≤ sr2lnkzbC L nc j * (2 : ℝ) ^ (-((sr2lnkBp L nc : ℝ) * (χF : ℝ)))) :
    (((2 * MF * ((2 : ℚ) ^ ((sr2lnksPos L nc j).k - (sr2lnksPos L nc j).yi -
          (sr2lnksPos L nc j).yf - ((sr2lnksPos L nc j).h - (sr2lnksPos L nc j).yi)) *
        (1 + max 1 (2 ^ (sr2lnksPos L nc j).yf * M) * (sr2lnkzbLg L nc j : ℚ)))) : ℚ) : ℝ) ≤
      sr2lnkznK L nc j * (2 : ℝ) ^ ((sr2lnkBp L nc : ℝ) * ((row.k - row.h : ℚ) : ℝ)) *
        (2 : ℝ) ^ (-((sr2lnkBp L nc : ℝ) * ((χF + min row.chunks.2.2.2 χ : ℚ) : ℝ))) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, cyf, ck, ch, -, -, -, -, -, -, -, -, -, -, -, -, -, hyh,
    hhk, -⟩ := sr2lnkza_pos hk hL nc j hr
  have hy : (((sr2lnksPos L nc j).yf : ℕ) : ℝ) = (sr2lnkBp L nc : ℝ) * ((row.chunks.2.2.2 : ℚ) : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) cyf; push_cast at this; exact this
  have h := sr2lnkze_blk (Br := (sr2lnkBp L nc : ℝ))
    (a := (sr2lnksPos L nc j).k - (sr2lnksPos L nc j).yi - (sr2lnksPos L nc j).yf -
      ((sr2lnksPos L nc j).h - (sr2lnksPos L nc j).yi))
    (Lg := sr2lnkzbLg L nc j) hy (sr2lnkzb_C_ge L nc j) (Nat.cast_nonneg _) hM hMF
  have ha : ((((sr2lnksPos L nc j).k - (sr2lnksPos L nc j).yi - (sr2lnksPos L nc j).yf -
      ((sr2lnksPos L nc j).h - (sr2lnksPos L nc j).yi) : ℕ) : ℝ) +
      (((sr2lnksPos L nc j).yf : ℕ) : ℝ)) = (sr2lnkBp L nc : ℝ) * ((row.k - row.h : ℚ) : ℝ) := by
    have e : (sr2lnksPos L nc j).k - (sr2lnksPos L nc j).yi - (sr2lnksPos L nc j).yf -
        ((sr2lnksPos L nc j).h - (sr2lnksPos L nc j).yi) + (sr2lnksPos L nc j).yf =
        (sr2lnksPos L nc j).k - (sr2lnksPos L nc j).h := by omega
    rw [← Nat.cast_add, e, Nat.cast_sub (by omega)]
    have h1 := congrArg (fun q : ℚ => (q : ℝ)) ck
    have h2 := congrArg (fun q : ℚ => (q : ℝ)) ch
    push_cast at h1 h2 ⊢; rw [h1, h2]; ring
  rw [ha] at h
  unfold sr2lnkznK
  push_cast at h ⊢
  convert h using 3

end Blk

/-! ## The scores against the clipped exponents -/

/-- **Inside score** `≤ χF + min(yi, χ)` (`χ ≥ 0`; the chunk term only when `oi ≠ 0`). -/
theorem sr2lnkzh_score_in (row : Sr2HighAnchor) (s : Sr2Lists) (u : ℚ) {χ χF : ℚ} (hχ : 0 ≤ χ)
    (hz : row.chunks.1 = 0 → row.chunks.2.2.1 = 0)
    (hF : srChi row.m (row.S - row.chunks.1) u 0 ≤ χF)
    (hI : row.chunks.1 ≠ 0 → srChi (s.R - row.m) row.chunks.1 u 0 ≤ χ) :
    (row.insideScore s).eval u ≤ χF + min row.chunks.2.2.1 χ := by
  unfold Sr2Score.eval Sr2HighAnchor.insideScore
  by_cases h0 : row.chunks.1 = 0
  · rw [h0] at hF
    simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero, hz h0]
    simpa [hz h0, min_eq_left hχ] using hF
  · have hb : (row.chunks.1 != 0) = true := by simpa using h0
    simp only [hb, ↓reduceIte]
    exact add_le_add hF (min_le_min le_rfl (hI h0))

/-- **Outside score** `≤ χF + min(yf, χ)` (the chunk term only when `of ≠ 0`). -/
theorem sr2lnkzh_score_out (row : Sr2HighAnchor) (s : Sr2Lists) (u : ℚ) {χ χF : ℚ} (hχ : 0 ≤ χ)
    (hz : row.chunks.2.1 = 0 → row.chunks.2.2.2 = 0)
    (hF : srChi row.m row.f u (row.S - row.chunks.1) ≤ χF)
    (hO : row.chunks.2.1 ≠ 0 → srChi (s.R - row.m) row.chunks.2.1 u row.chunks.1 ≤ χ) :
    (row.outsideScore s).eval u ≤ χF + min row.chunks.2.2.2 χ := by
  unfold Sr2Score.eval Sr2HighAnchor.outsideScore
  by_cases h0 : row.chunks.2.1 = 0
  · simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero, hz h0]
    simpa [hz h0, min_eq_left hχ] using hF
  · have hb : (row.chunks.2.1 != 0) = true := by simpa using h0
    simp only [hb, ↓reduceIte]
    exact add_le_add hF (min_le_min le_rfl (hO h0))

/-! ## The donor mass -/

/-- **The donor mass** `Σ_D |L D| ≤ numR · capB ≤ N^{R} N^{B}`. -/
theorem sr2lnkzh_mass {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w) {N : ℕ}
    (hN : 1 ≤ N) {R B : ℚ} (hR0 : 0 ≤ R) (hB0 : 0 ≤ B) (hR : numR ≤ srExpSizeExact N R)
    (hB : inst.capB ≤ srExpSizeExact N B) :
    ((∑ D : Fin numR × Fin numJ, ((inst.L D.1 D.2).card : ℚ) : ℚ) : ℝ) ≤
      (N : ℝ) ^ (R : ℝ) * (N : ℝ) ^ (B : ℝ) := by
  have h1 : ∑ D : Fin numR × Fin numJ, (inst.L D.1 D.2).card ≤ numR * inst.capB := by
    rw [Fintype.sum_prod_type]
    calc ∑ v : Fin numR, ∑ j : Fin numJ, (inst.L v j).card ≤ ∑ _v : Fin numR, inst.capB :=
          sum_le_sum fun v _ => inst.hcapB v
      _ = numR * inst.capB := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have h2 : ((∑ D : Fin numR × Fin numJ, ((inst.L D.1 D.2).card : ℚ) : ℚ) : ℝ) ≤
      (numR : ℝ) * inst.capB := by
    have : ((∑ D : Fin numR × Fin numJ, (inst.L D.1 D.2).card : ℕ) : ℝ) ≤
        ((numR * inst.capB : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at this ⊢; exact this
  refine h2.trans (mul_le_mul ?_ ?_ (Nat.cast_nonneg _) (by positivity))
  · exact (Nat.cast_le.2 hR).trans (srExpSizeExact_le_rpow hN hR0)
  · exact (Nat.cast_le.2 hB).trans (srExpSizeExact_le_rpow hN hB0)

/-- **A mix is bounded by the absolute sum**: `|Σ λ_j f_j| ≤ Σ |f_j|` for convex `λ`. -/
theorem sr2lnkzh_mix_abs {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {xs : List ℚ} (hdom : S.dom xs) (f : Fin L.nb → ℚ) :
    |L.mix xs f| ≤ ∑ j, |f j| := by
  unfold Sr2LaySpec.mix
  have hl0 := hL.lam_nonneg xs hdom
  have hl1 : ∀ j, L.lam xs j ≤ 1 := fun j => by
    rw [← hL.lam_sum xs hdom]
    exact single_le_sum (fun i _ => hl0 i) (mem_univ j)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (hl0 j)]
  exact mul_le_of_le_one_left (abs_nonneg _) (hl1 j)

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
# W16(d) nested kind: the exponent checks of one side (`ModSr2LayNestedKindZbSide`)

Prefix `sr2lnkzd`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Exp

variable {H : ℕ} (lam h k S R Q ev : Fin H → ℝ) {Ast Bst Rst gain η : ℝ}

theorem sr2lnkzd_ev_le (hlam : ∀ j, 0 ≤ lam j) (hQ : ∀ j, ev j ≤ Q j) :
    ∑ j, lam j * ev j ≤ ∑ j, lam j * Q j :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hQ j) (hlam j)

/-- **Inside**: `hs = h`, `t₁ = k`, gain `= Σ λ (ev − h)`. -/
theorem sr2lnkzd_exp_in (hlam : ∀ j, 0 ≤ lam j) (hQ : ∀ j, ev j ≤ Q j)
    (hR : ∑ j, lam j * R j = Rst) (hg : gain = ∑ j, lam j * (ev j - h j)) (hη : 0 ≤ η) :
    (Ast + (Bst - ∑ j, lam j * k j) + Rst) + ∑ j, lam j * (h j + k j - Q j) ≤
        Rst + Ast + Bst - gain + 2 * η ∧
      (Ast + (Bst - ∑ j, lam j * k j)) + ∑ j, lam j * (h j + k j + R j - Q j) ≤
        Rst + Ast + Bst - gain + 2 * η ∧
      (Ast + (Rst + η) + (Bst + η)) + ∑ j, lam j * (h j - Q j) ≤
        Rst + Ast + Bst - gain + 2 * η := by
  have he := sr2lnkzd_ev_le lam Q ev hlam hQ
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib] at hg ⊢
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Outside**: `hs = k − h`, `t₁ = k + S`, gain `= Σ λ (ev − k)`. -/
theorem sr2lnkzd_exp_out (hlam : ∀ j, 0 ≤ lam j) (hQ : ∀ j, ev j ≤ Q j)
    (hR : ∑ j, lam j * R j = Rst) (hg : gain = ∑ j, lam j * (ev j - k j)) (hη : 0 ≤ η) :
    ((Ast + ∑ j, lam j * h j) + (Bst - ∑ j, lam j * k j - ∑ j, lam j * S j) + Rst) +
        ∑ j, lam j * ((k j - h j) + (k j + S j) - Q j) ≤ Rst + Ast + Bst - gain + 2 * η ∧
      ((Ast + ∑ j, lam j * h j) + (Bst - ∑ j, lam j * k j - ∑ j, lam j * S j)) +
        ∑ j, lam j * ((k j - h j) + (k j + S j) + R j - Q j) ≤ Rst + Ast + Bst - gain + 2 * η ∧
      ((Ast + ∑ j, lam j * h j) + (Rst + η) + (Bst + η)) + ∑ j, lam j * ((k j - h j) - Q j) ≤
        Rst + Ast + Bst - gain + 2 * η := by
  have he := sr2lnkzd_ev_le lam Q ev hlam hQ
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib] at hg ⊢
  refine ⟨by linarith, by linarith, by linarith⟩

end Exp


/-- **A weight with a bounded exponent**: `|x| ≤ c ⇒ Pw(x) ≤ 2·2^c N^x`. -/
theorem sr2lnkzd_pw_le {N : ℕ} (hN : 1 ≤ N) {x : ℚ} {c : ℝ} (hx : |(x : ℝ)| ≤ c) :
    (sr2lnkesPw N x : ℝ) ≤ 2 * (2 : ℝ) ^ c * (N : ℝ) ^ (x : ℝ) := by
  refine (sr2lnkzx_pw hN x).trans ?_
  have : (2 : ℝ) ^ |(x : ℝ)| ≤ (2 : ℝ) ^ c := Real.rpow_le_rpow_of_exponent_le (by norm_num) hx
  have hN0 : (0 : ℝ) ≤ (N : ℝ) ^ (x : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  gcongr

/-! ## The three terms of a side at the instance -/

section Bridge

variable {L : Sr2LaySpec} {n nc : ℕ} (hcap : Sr2lnksCaps L n nc) (η : ℚ) (N : ℕ) (es : List ℕ)
  (T : Sr2lnkziTab L nc) (t : ℕ)

local notation "Γz" => sr2lnksGeo L n nc hcap η N es (sr2lnkziOm T)
local notation "Yz" => sr2lnkdSplitOf L n nc hcap η N es (sr2lnkziOm T)


end Bridge

/-! ## Position powers as rate powers -/

section Rates

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
include hk hL

theorem sr2lnkzd_pow_rate (nc : ℕ) (j : Fin L.nb) {pc : ℚ} {row : Sr2HighAnchor} {grouped : Bool}
    (hr : (L.blk j).lrec = .nested pc row grouped) :
    ((((2 : ℚ) ^ ((sr2lnksPos L nc j).k - (sr2lnksPos L nc j).yi - (sr2lnksPos L nc j).yf) *
        2 ^ ((sr2lnksPos L nc j).yi + (sr2lnksPos L nc j).yf) : ℚ)) : ℝ) =
        (2 : ℝ) ^ ((sr2lnkBp L nc : ℝ) * ((row.k : ℚ) : ℝ)) ∧
      ((((2 : ℚ) ^ ((sr2lnksPos L nc j).m + (sr2lnksPos L nc j).no) : ℚ)) : ℝ) =
        (2 : ℝ) ^ ((sr2lnkBp L nc : ℝ) * (((L.blk j).s.R : ℚ) : ℝ)) ∧
      ((((2 : ℚ) ^ ((sr2lnksPos L nc j).m + (sr2lnksPos L nc j).b +
          ((sr2lnksPos L nc j).no + (sr2lnksPos L nc j).oi)) : ℚ)) : ℝ) =
        (2 : ℝ) ^ ((sr2lnkBp L nc : ℝ) * ((((L.blk j).s.R + row.S : ℚ)) : ℝ)) := by
  obtain ⟨-, -, cm, cb, -, cno, coi, -, -, -, ck, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hyh, hhk, -⟩ := sr2lnkza_pos hk hL nc j hr
  have cast : ∀ (a : ℕ) (q : ℚ), (a : ℚ) = sr2lnkBp L nc * q →
      ((((2 : ℚ) ^ a : ℚ)) : ℝ) = (2 : ℝ) ^ ((sr2lnkBp L nc : ℝ) * ((q : ℚ) : ℝ)) := by
    intro a q h
    have h' : ((a : ℕ) : ℝ) = (sr2lnkBp L nc : ℝ) * ((q : ℚ) : ℝ) := by
      have := congrArg (fun x : ℚ => (x : ℝ)) h; push_cast at this ⊢; exact this
    rw [← h', Real.rpow_natCast]; push_cast; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [← pow_add]
    refine cast _ _ ?_
    have : (sr2lnksPos L nc j).k - (sr2lnksPos L nc j).yi - (sr2lnksPos L nc j).yf +
        ((sr2lnksPos L nc j).yi + (sr2lnksPos L nc j).yf) = (sr2lnksPos L nc j).k := by omega
    rw [this, ck]
  · refine cast _ _ ?_
    push_cast; rw [cm, cno]; ring
  · refine cast _ _ ?_
    push_cast; rw [cm, cb, cno, coi]; ring

end Rates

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
# W16(d) nested kind: no inside pairs when `NI = 1` (`ModSr2LayNestedKindZbOne`)

Prefix `sr2lnkzo`.
-/

set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Finset

section One

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Y : Sr2lnkdSplit Γ) (t : ℕ)

/-- With empty inside receiver lists, the pairs are the outside pairs only. -/
theorem sr2lnkzo_pairs_out (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g)
    (h1 : sr2lnktNI Y t = 1) :
    (sr2lnktPairs Γ t (sr2lnktYOf Y t (sr2lnkprFp0 Γ))).filter (fun k => k.1) =
      sr2lnktPairs Γ t (sr2lnktYOf Y t (sr2lnkprFp0 Γ)) := by
  refine List.filter_eq_self.2 fun k hk => ?_
  unfold sr2lnktPairs at hk
  rcases List.mem_append.1 hk with h | h
  · obtain ⟨l, hl, h⟩ := List.mem_flatMap.1 h
    rw [sr2lnkzv_in_nil Y t hZ h1 l hl] at h
    simp at h
  · obtain ⟨l, -, h⟩ := List.mem_flatMap.1 h
    obtain ⟨κ, -, rfl⟩ := List.mem_map.1 h
    rfl

/-- **The tests do not depend on `pIn`** when `NI = 1`. -/
theorem sr2lnkzo_tst_eq (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g)
    (h1 : sr2lnktNI Y t = 1) (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ)
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (pIn pIn' pOut p α : ℕ) :
    sr2lnkesTst Y t S L N es inst π pIn pOut p α = sr2lnkesTst Y t S L N es inst π pIn' pOut p α := by
  unfold sr2lnkesTst
  congr 1
  rw [← sr2lnkzo_pairs_out Y t hZ h1, List.filter_filter, List.filter_filter]
  congr 1
  funext k
  obtain ⟨b, _⟩ := k
  cases b <;> simp [sr2lnkprPop]

theorem sr2lnkzo_data_eq (hZ : ∀ g, Y.hi g ≤ Γ.tg g ∧ Y.yi g ≤ Γ.ch g)
    (h1 : sr2lnktNI Y t = 1) (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ)
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (pIn pIn' pOut : ℕ) :
    sr2lnkesData Y t S L N es inst π pIn pOut = sr2lnkesData Y t S L N es inst π pIn' pOut := by
  unfold sr2lnkesData
  congr 1
  funext i
  exact sr2lnkzo_tst_eq Y t hZ h1 S L N es inst π _ _ _ _ _

end One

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
# W16(d) nested kind: one side of the normalizer bound (`ModSr2LayNestedKindZbFin`)

Prefix `sr2lnkzg`.

* `sr2lnkzg_three_q`: a side `Π X^n Σ_l (a₁ 2^{Σw₁} + a₂ 2^{Σw₂} + b m_l)` as three `Fin nb`
  products (both weights may carry a block power).
* `sr2lnkzg_real`: the cast to `ℝ` and `sr2lnkzx_three`.
* `sr2lnkzg_blk`: per-type rate facts (`0 ≤ h ≤ k`, `k + S ≤ B − w`, the block powers as rate
  powers).
-/

set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Finset

section Bridge

variable {L : Sr2LaySpec} {n nc : ℕ} (hcap : Sr2lnksCaps L n nc) (η : ℚ) (N : ℕ) (es : List ℕ)
  (T : Sr2lnkziTab L nc) (t : ℕ)

local notation "Γz" => sr2lnksGeo L n nc hcap η N es (sr2lnkziOm T)
local notation "Yz" => sr2lnkdSplitOf L n nc hcap η N es (sr2lnkziOm T)

/-- **A side as three `Fin nb` products**, both weights with block powers. -/
theorem sr2lnkzg_three_q {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv) (X : ℕ → ℚ) (hX : ∀ g, 0 ≤ X g) (w1 w2 : ℕ → ℕ) {a1 a2 b : ℚ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hb : 0 ≤ b) :
    (∏ g ∈ range (sr2lnklG (sr2lnksEnt L n nc η N es)), X g ^ ((Γz).ks g * t)) *
        ((sr2lnktTags (Γz) t).map fun l =>
          a1 * 2 ^ (∑ j ∈ range (sr2lnklG (sr2lnksEnt L n nc η N es)), ∑ _s ∈ range t,
            ∑ _c ∈ range ((Γz).ks j), w1 j) +
          a2 * 2 ^ (∑ j ∈ range (sr2lnklG (sr2lnksEnt L n nc η N es)), ∑ _s ∈ range t,
            ∑ _c ∈ range ((Γz).ks j), w2 j) +
          b * (sr2lnkprMass (Γz) t inst π l : ℚ)).sum ≤
      a1 * ∏ j : Fin L.nb, (X j * (2 ^ (Γz).tg j * 2 ^ (Γz).ch j) * 2 ^ w1 j) ^
        (sr2lnksKs L nc η N es j * t) +
      a2 * ∏ j : Fin L.nb, (X j * (2 ^ (Γz).tg j * 2 ^ (Γz).ch j) * 2 ^ w2 j) ^
        (sr2lnksKs L nc η N es j * t) +
      (b * ∑ D : Fin numR × Fin numJ, ((inst.L D.1 D.2).card : ℚ)) *
        ∏ j : Fin L.nb, X j ^ (sr2lnksKs L nc η N es j * t) := by
  set G := sr2lnklG (sr2lnksEnt L n nc η N es)
  have hq1 := sr2lnkze_pow_sum (Γ := Γz) (t := t) (2 : ℚ) w1
  have hq2 := sr2lnkze_pow_sum (Γ := Γz) (t := t) (2 : ℚ) w2
  have h1 : (0 : ℚ) ≤ a1 * 2 ^ (∑ j ∈ range G, ∑ _s ∈ range t, ∑ _c ∈ range ((Γz).ks j), w1 j) := by
    positivity
  have h2 : (0 : ℚ) ≤ a2 * 2 ^ (∑ j ∈ range G, ∑ _s ∈ range t, ∑ _c ∈ range ((Γz).ks j), w2 j) := by
    positivity
  have hsum := sr2lnkzv_wsum (Yz) t inst π (add_nonneg h1 h2) hb
  have hs := sr2lnkzh_side (range G) X (fun g => (2 : ℚ) ^ (Γz).tg g * 2 ^ (Γz).ch g)
    (fun g => (Γz).ks g * t) hX (sr2lnktTags (Γz) t) (fun l => (sr2lnkprMass (Γz) t inst π l : ℚ))
    (a1 := a1 * 2 ^ (∑ j ∈ range G, ∑ _s ∈ range t, ∑ _c ∈ range ((Γz).ks j), w1 j))
    (a2 := a2 * 2 ^ (∑ j ∈ range G, ∑ _s ∈ range t, ∑ _c ∈ range ((Γz).ks j), w2 j))
    (b := b) (M := ∑ D : Fin numR × Fin numJ, ((inst.L D.1 D.2).card : ℚ)) hsum
  refine hs.trans (le_of_eq ?_)
  rw [hq1, hq2, mul_assoc a1, mul_assoc a2, ← prod_mul_distrib, ← prod_mul_distrib]
  simp only [← mul_pow]
  rw [sr2lnkzh_fin_prod L n nc hcap η N es (sr2lnkziOm T) t
      (fun g => 2 ^ w1 g * (X g * (2 ^ (Γz).tg g * 2 ^ (Γz).ch g))),
    sr2lnkzh_fin_prod L n nc hcap η N es (sr2lnkziOm T) t
      (fun g => 2 ^ w2 g * (X g * (2 ^ (Γz).tg g * 2 ^ (Γz).ch g))),
    sr2lnkzh_fin_prod L n nc hcap η N es (sr2lnkziOm T) t X]
  congr 2
  · congr 1; exact prod_congr rfl fun j _ => by ring
  · congr 1; exact prod_congr rfl fun j _ => by ring

end Bridge

/-! ## The cast and the three-term bound -/

/-- **The real form**: a `ℚ` side bound with block factors `X`, tag powers `T U` and row powers
`T V` given as rate powers, against `sr2lnkzx_three`. -/
theorem sr2lnkzg_real {H : ℕ} (n : Fin H → ℕ) {B Lr K Cb δ η : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hB : 0 < B) (hK : 1 ≤ K) (hCb : 0 ≤ Cb) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hLr : Lr = ((Nat.log2 N : ℝ) + 1) * (1 + η / δ))
    (lam hs t1 R Q κ : Fin H → ℝ) (hlam0 : ∀ j, 0 ≤ lam j) (hlam1 : ∀ j, lam j ≤ 1)
    (hhs : ∀ j, 0 ≤ hs j) (ht1 : ∀ j, 0 ≤ t1 j) (hR : ∀ j, 0 ≤ R j) (hQ : ∀ j, 0 ≤ Q j)
    (hκ : ∀ j, 1 ≤ κ j)
    (hcov : ∀ j, lam j * Lr ≤ n j * B)
    (hcost : ∀ c : Fin H → ℝ, (∀ j, 0 ≤ c j) →
      B * ∑ j, (n j : ℝ) * c j ≤ Lr * ∑ j, lam j * c j + Lr / K * ∑ j, c j + Cb * ∑ j, c j)
    (X Tq U V : Fin H → ℚ) (hX0 : ∀ j, 0 ≤ X j)
    (hX : ∀ j, (X j : ℝ) ≤ κ j * (2 : ℝ) ^ (B * hs j) * (2 : ℝ) ^ (-(B * Q j)))
    (hU : ∀ j, ((Tq j * U j : ℚ) : ℝ) = (2 : ℝ) ^ (B * t1 j))
    (hV : ∀ j, ((Tq j * V j : ℚ) : ℝ) = (2 : ℝ) ^ (B * t1 j) * (2 : ℝ) ^ (B * R j))
    {Zq a1 a2 c : ℚ}
    (hZ : Zq ≤ a1 * ∏ j, (X j * Tq j * U j) ^ n j + a2 * ∏ j, (X j * Tq j * V j) ^ n j +
      c * ∏ j, X j ^ n j)
    {Cw x1 x2 x3 e0 Xb ε : ℝ}
    (hW1 : (a1 : ℝ) ≤ Cw * (N : ℝ) ^ x1) (hW2 : (a2 : ℝ) ≤ Cw * (N : ℝ) ^ x2)
    (hW3 : (c : ℝ) ≤ Cw * (N : ℝ) ^ x3) (hCw : 0 ≤ Cw)
    (he1 : x1 + ∑ j, lam j * (hs j + t1 j - Q j) ≤ e0)
    (he2 : x2 + ∑ j, lam j * (hs j + t1 j + R j - Q j) ≤ e0)
    (he3 : x3 + ∑ j, lam j * (hs j - Q j) ≤ e0)
    (hXb : ∑ j, (hs j + t1 j + R j) ≤ Xb)
    (hε : ∑ j, Real.logb 2 (κ j) / B ≤ ε) :
    (Zq : ℝ) ≤ 3 * (Cw * (2 : ℝ) ^ (Cb * (Xb + ε)) *
      (2 : ℝ) ^ ((Xb + ε + (Xb + ε) / K) * (1 + η / δ)) *
      (N : ℝ) ^ (e0 + ε + (Xb + ε) / K + (Xb + ε + (Xb + ε) / K) * (η / δ))) := by
  have hZr : (Zq : ℝ) ≤ (a1 : ℝ) * ∏ j, ((X j : ℝ) * (2 : ℝ) ^ (B * t1 j)) ^ n j +
      (a2 : ℝ) * ∏ j, ((X j : ℝ) * (2 : ℝ) ^ (B * t1 j) * (2 : ℝ) ^ (B * R j)) ^ n j +
      (c : ℝ) * ∏ j, ((X j : ℝ)) ^ n j := by
    have h := (Rat.cast_le (K := ℝ)).2 hZ
    refine h.trans (le_of_eq ?_)
    push_cast
    congr 2
    · congr 1; refine prod_congr rfl fun j _ => ?_
      rw [mul_assoc, ← hU j]; push_cast; rfl
    · congr 1; refine prod_congr rfl fun j _ => ?_
      rw [mul_assoc (X j : ℝ) (2 ^ (B * t1 j)), ← hV j]; push_cast; ring
  exact sr2lnkzx_three n hN hB hK hCb hδ hη hLr lam hs t1 R Q κ hlam0 hlam1 hhs ht1 hR hQ hκ
    hcov hcost (fun j => (X j : ℝ)) (fun j => by exact_mod_cast hX0 j)
    (fun j => (hX j).trans (le_of_eq (by ring))) hZr hW1 hW2 hW3 hCw he1 he2 he3 hXb hε


/-! ## Per-type rate facts -/

section Blk

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
include hk hL

/-- **Per-type facts**: `0 ≤ h ≤ k`, `0 ≤ S`, `k + S ≤ B − w`, `0 ≤ R`, `0 ≤ B`, and the block
powers as rate powers. -/
theorem sr2lnkzg_blk (nc : ℕ) (j : Fin L.nb) :
    0 ≤ sr2lnktsH (L.blk j) ∧ sr2lnktsH (L.blk j) ≤ sr2stBlockK (L.blk j) ∧
      0 ≤ sr2lnktsS (L.blk j) ∧
      sr2stBlockK (L.blk j) + sr2lnktsS (L.blk j) ≤ (L.blk j).s.B - (L.blk j).w ∧
      0 ≤ (L.blk j).s.R ∧ 0 ≤ (L.blk j).s.B ∧
      ((((2 : ℚ) ^ ((sr2lnksPos L nc j).k - (sr2lnksPos L nc j).yi - (sr2lnksPos L nc j).yf) *
          2 ^ ((sr2lnksPos L nc j).yi + (sr2lnksPos L nc j).yf) : ℚ)) : ℝ) =
        (2 : ℝ) ^ ((sr2lnkBp L nc : ℝ) * ((sr2stBlockK (L.blk j) : ℚ) : ℝ)) ∧
      ((((2 : ℚ) ^ ((sr2lnksPos L nc j).m + (sr2lnksPos L nc j).no) : ℚ)) : ℝ) =
        (2 : ℝ) ^ ((sr2lnkBp L nc : ℝ) * (((L.blk j).s.R : ℚ) : ℝ)) ∧
      ((((2 : ℚ) ^ ((sr2lnksPos L nc j).m + (sr2lnksPos L nc j).b +
          ((sr2lnksPos L nc j).no + (sr2lnksPos L nc j).oi)) : ℚ)) : ℝ) =
        (2 : ℝ) ^ ((sr2lnkBp L nc : ℝ) * ((((L.blk j).s.R + sr2lnktsS (L.blk j) : ℚ)) : ℝ)) ∧
      ((((2 : ℚ) ^ ((sr2lnksPos L nc j).b + (sr2lnksPos L nc j).oi) : ℚ)) : ℝ) =
        (2 : ℝ) ^ ((sr2lnkBp L nc : ℝ) * ((sr2lnktsS (L.blk j) : ℚ) : ℝ)) := by
  obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL j
  have eK : sr2stBlockK (L.blk j) = row.k := by simp [sr2stBlockK, hr]
  have eH : sr2lnktsH (L.blk j) = row.h := by simp [sr2lnktsH, hr]
  have eS : sr2lnktsS (L.blk j) = row.S := by simp [sr2lnktsS, hr]
  obtain ⟨H, -, cm, cb, -, cno, coi, -, -, -, -, -, hm, hf, hoi, hof, -, hyf, hh, hoiS, hno,
    -, hhyk, -, -, -, -, hroom⟩ := sr2lnkza_pos hk hL nc j hr
  obtain ⟨p1, p2, p3⟩ := sr2lnkzd_pow_rate hk hL nc j hr
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hB := H.state.B_gt
  rw [eK, eH, eS]
  refine ⟨hh, by linarith, by linarith, by linarith, by linarith, by linarith, p1, p2, p3, ?_⟩
  have h' : (((sr2lnksPos L nc j).b + (sr2lnksPos L nc j).oi : ℕ) : ℝ) =
      (sr2lnkBp L nc : ℝ) * ((row.S : ℚ) : ℝ) := by
    have e : (((sr2lnksPos L nc j).b + (sr2lnksPos L nc j).oi : ℕ) : ℚ) =
        (sr2lnkBp L nc : ℚ) * row.S := by push_cast; rw [cb, coi]; ring
    have := congrArg (fun x : ℚ => (x : ℝ)) e; push_cast at this ⊢; exact this
  rw [← h', Real.rpow_natCast]; push_cast; rfl

end Blk

/-! ## Constants -/

/-- `cx = Σ_j (|A_j| + |B_j| + |R_j| + |k_j| + |h_j| + |S_j|)`: bounds every weight exponent. -/
def sr2lnkzgCx (L : Sr2LaySpec) : ℚ :=
  ∑ j, (|(L.blk j).s.A| + |(L.blk j).s.B| + |(L.blk j).s.R| + |sr2stBlockK (L.blk j)| +
    |sr2lnktsH (L.blk j)| + |sr2lnktsS (L.blk j)|)

/-- `Xb = Σ|k| + Σ|B − w| + Σ|R|`. -/
noncomputable def sr2lnkzgXb (L : Sr2LaySpec) : ℝ :=
  ∑ j, |((sr2stBlockK (L.blk j) : ℚ) : ℝ)| + ∑ j, |(((L.blk j).s.B - (L.blk j).w : ℚ) : ℝ)| +
    ∑ j, |(((L.blk j).s.R : ℚ) : ℝ)|

/-- The grouping constant `Cb = b (1 + nb/K)`. -/
noncomputable def sr2lnkzgCb (L : Sr2LaySpec) (nc : ℕ) : ℝ :=
  (sr2lnkBp L nc : ℝ) * (1 + (L.nb : ℝ) / (sr2lnkK L))

/-- The exponent `Z = Xb + ε + (Xb + ε)/K`. -/
noncomputable def sr2lnkzgZ (L : Sr2LaySpec) (ε : ℝ) : ℝ :=
  sr2lnkzgXb L + ε + (sr2lnkzgXb L + ε) / (sr2lnkK L)

/-- The side constant `3 · 2·2^{cx} · 2^{Cb(Xb+ε)} · 2^{Z(1+η/δ)}`. -/
noncomputable def sr2lnkzgC (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (ε : ℝ) : ℝ :=
  3 * (2 * (2 : ℝ) ^ ((sr2lnkzgCx L : ℚ) : ℝ) * (2 : ℝ) ^ (sr2lnkzgCb L nc * (sr2lnkzgXb L + ε)) *
    (2 : ℝ) ^ (sr2lnkzgZ L ε * (1 + (η : ℝ) / ((sr2lnksDel L : ℚ) : ℝ))))

/-- The exponent tail `ε + (Xb+ε)/K + Z η/δ`. -/
noncomputable def sr2lnkzgE (L : Sr2LaySpec) (η : ℚ) (ε : ℝ) : ℝ :=
  ε + (sr2lnkzgXb L + ε) / (sr2lnkK L) + sr2lnkzgZ L ε * ((η : ℝ) / ((sr2lnksDel L : ℚ) : ℝ))

theorem sr2lnkzgC_nonneg (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (ε : ℝ) : 0 ≤ sr2lnkzgC L nc η ε := by
  unfold sr2lnkzgC; positivity

/-! ## The core of a side -/

section Core

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  {n nc : ℕ} (hcap : Sr2lnksCaps L n nc) (η : ℚ) (N : ℕ) (es : List ℕ) (T : Sr2lnkziTab L nc)
include hk hL

local notation "Γz" => sr2lnksGeo L n nc hcap η N es (sr2lnkziOm T)
local notation "tz" => sr2lnksT L nc η N es
local notation "xz" => sr2lnksXs N es
local notation "Bz" => (sr2lnkBp L nc : ℝ)
local notation "Gz" => sr2lnklG (sr2lnksEnt L n nc η N es)

/-- **The core of a side**: block factors, tag and row powers, weights and exponent checks give
`side ≤ C N^{e₀ + tail}`. -/
theorem sr2lnkzg_core (hnc : 0 < nc) (hη : 0 ≤ η) (hNK : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N)
    (hdom : S.dom xz) {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv)
    (hR : numR ≤ srExpSizeExact N ((S.st xz).R + η))
    (hB : inst.capB ≤ srExpSizeExact N ((S.st xz).B + η))
    {ε : ℝ} (hε : ∑ j : Fin L.nb, Real.logb 2 (sr2lnkznK L nc j) / Bz ≤ ε)
    (X : ℕ → ℚ) (hX0 : ∀ g, 0 ≤ X g) (hs t1 Q : Fin L.nb → ℚ) (hhs : ∀ j, 0 ≤ hs j)
    (ht1 : ∀ j, 0 ≤ t1 j) (hQ0 : ∀ j, 0 ≤ Q j)
    (hst : ∀ j, hs j + t1 j ≤ |sr2stBlockK (L.blk j)| + |(L.blk j).s.B - (L.blk j).w|)
    (hX : ∀ j : Fin L.nb, (X j : ℝ) ≤ sr2lnkznK L nc j * (2 : ℝ) ^ (Bz * ((hs j : ℚ) : ℝ)) *
      (2 : ℝ) ^ (-(Bz * ((Q j : ℚ) : ℝ))))
    (w1 w2 : ℕ → ℕ)
    (hU : ∀ j : Fin L.nb, ((((2 : ℚ) ^ (Γz).tg j * 2 ^ (Γz).ch j) * 2 ^ w1 j : ℚ) : ℝ) =
      (2 : ℝ) ^ (Bz * ((t1 j : ℚ) : ℝ)))
    (hV : ∀ j : Fin L.nb, ((((2 : ℚ) ^ (Γz).tg j * 2 ^ (Γz).ch j) * 2 ^ w2 j : ℚ) : ℝ) =
      (2 : ℝ) ^ (Bz * ((t1 j : ℚ) : ℝ)) * (2 : ℝ) ^ (Bz * (((L.blk j).s.R : ℚ) : ℝ)))
    {x1 x2 xA : ℚ} (hx1 : |x1| ≤ sr2lnkzgCx L) (hx2 : |x2| ≤ sr2lnkzgCx L)
    (hxA : |xA| ≤ sr2lnkzgCx L) {e0 : ℝ}
    (he1 : (x1 : ℝ) + ∑ j, ((L.lam xz j : ℚ) : ℝ) *
      (((hs j : ℚ) : ℝ) + ((t1 j : ℚ) : ℝ) - ((Q j : ℚ) : ℝ)) ≤ e0)
    (he2 : (x2 : ℝ) + ∑ j, ((L.lam xz j : ℚ) : ℝ) *
      (((hs j : ℚ) : ℝ) + ((t1 j : ℚ) : ℝ) + (((L.blk j).s.R : ℚ) : ℝ) - ((Q j : ℚ) : ℝ)) ≤ e0)
    (he3 : ((xA : ℝ) + (((S.st xz).R + η : ℚ) : ℝ) + (((S.st xz).B + η : ℚ) : ℝ)) +
      ∑ j, ((L.lam xz j : ℚ) : ℝ) * (((hs j : ℚ) : ℝ) - ((Q j : ℚ) : ℝ)) ≤ e0) :
    ((((∏ g ∈ range Gz, X g ^ ((Γz).ks g * tz)) *
        ((sr2lnktTags (Γz) tz).map fun l =>
          sr2lnkesPw N x1 * 2 ^ (∑ j ∈ range Gz, ∑ _s ∈ range tz, ∑ _c ∈ range ((Γz).ks j), w1 j) +
          sr2lnkesPw N x2 * 2 ^ (∑ j ∈ range Gz, ∑ _s ∈ range tz, ∑ _c ∈ range ((Γz).ks j), w2 j) +
          sr2lnkesPw N xA * (sr2lnkprMass (Γz) tz inst π l : ℚ)).sum : ℚ)) : ℝ) ≤
      sr2lnkzgC L nc η ε * (N : ℝ) ^ (e0 + sr2lnkzgE L η ε) := by
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hNK
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hBp : (0 : ℝ) < Bz := by
    exact_mod_cast Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hK1 : (1 : ℝ) ≤ sr2lnkK L := by exact_mod_cast sr2lnkK_pos L
  have hδ : (0 : ℝ) < ((sr2lnksDel L : ℚ) : ℝ) := by exact_mod_cast sr2lnksDel_pos hk hL
  have hLr := sr2lnkq_Lr hk hL nc hη hNK
  obtain ⟨hcov, hcost⟩ := sr2lnkzh_group hL hnc hdom hLr
  have hlam0 : ∀ j, (0 : ℝ) ≤ ((L.lam xz j : ℚ) : ℝ) := fun j => by
    exact_mod_cast hL.lam_nonneg _ hdom j
  have hlam1 : ∀ j, ((L.lam xz j : ℚ) : ℝ) ≤ 1 := by
    intro j
    have h0 := hL.lam_nonneg _ hdom
    have h1 : L.lam xz j ≤ 1 := (hL.lam_sum _ hdom) ▸ single_le_sum (fun i _ => h0 i) (mem_univ j)
    exact_mod_cast h1
  have hblk := fun j => sr2lnkzg_blk hk hL nc j
  have h3 := sr2lnkzg_three_q hcap η N es T tz inst π X hX0 w1 w2 (sr2lnkes_pw_nonneg N x1)
    (sr2lnkes_pw_nonneg N x2) (sr2lnkes_pw_nonneg N xA)
  have hcx : ∀ x : ℚ, |x| ≤ sr2lnkzgCx L → |(x : ℝ)| ≤ ((sr2lnkzgCx L : ℚ) : ℝ) := fun x h => by
    rw [← Rat.cast_abs]; exact_mod_cast h
  have hst' := hL.st _ hdom
  have hR0 : 0 ≤ (S.st xz).R + η := by
    rw [hst']
    have : 0 ≤ L.mix xz (fun j => (L.blk j).s.R) :=
      sum_nonneg fun j _ => mul_nonneg (hL.lam_nonneg _ hdom j) (hblk j).2.2.2.2.1
    exact add_nonneg this hη
  have hB0 : 0 ≤ (S.st xz).B + η := by
    rw [hst']
    have : 0 ≤ L.mix xz (fun j => (L.blk j).s.B) :=
      sum_nonneg fun j _ => mul_nonneg (hL.lam_nonneg _ hdom j) (hblk j).2.2.2.2.2.1
    exact add_nonneg this hη
  have hmass := sr2lnkzh_mass inst hN1 hR0 hB0 hR hB
  set Cw : ℝ := 2 * (2 : ℝ) ^ ((sr2lnkzgCx L : ℚ) : ℝ) with hCw
  have hCw0 : 0 ≤ Cw := by positivity
  have hW1 := sr2lnkzd_pw_le hN1 (hcx x1 hx1)
  have hW2 := sr2lnkzd_pw_le hN1 (hcx x2 hx2)
  have hWA := sr2lnkzd_pw_le hN1 (hcx xA hxA)
  have hW3 : (((sr2lnkesPw N xA * ∑ D : Fin numR × Fin numJ, ((inst.L D.1 D.2).card : ℚ) : ℚ)) : ℝ) ≤
      Cw * (N : ℝ) ^ ((xA : ℝ) + (((S.st xz).R + η : ℚ) : ℝ) + (((S.st xz).B + η : ℚ) : ℝ)) := by
    rw [Rat.cast_mul, Real.rpow_add hN0, Real.rpow_add hN0]
    calc _ ≤ (Cw * (N : ℝ) ^ (xA : ℝ)) * ((N : ℝ) ^ ((((S.st xz).R + η : ℚ)) : ℝ) *
          (N : ℝ) ^ ((((S.st xz).B + η : ℚ)) : ℝ)) :=
          mul_le_mul hWA hmass (Rat.cast_nonneg.2 (sum_nonneg fun _ _ => Nat.cast_nonneg _))
            (by positivity)
      _ = _ := by ring
  have hXb : ∑ j : Fin L.nb, (((hs j : ℚ) : ℝ) + ((t1 j : ℚ) : ℝ) + (((L.blk j).s.R : ℚ) : ℝ)) ≤
      sr2lnkzgXb L := by
    unfold sr2lnkzgXb
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have h1 : ((hs j + t1 j : ℚ) : ℝ) ≤
        ((|sr2stBlockK (L.blk j)| + |(L.blk j).s.B - (L.blk j).w| : ℚ) : ℝ) := by
      exact_mod_cast hst j
    have h2 := le_abs_self (((L.blk j).s.R : ℚ) : ℝ)
    push_cast at h1 h2 ⊢
    linarith
  have hLr' : sr2lnksLr L η N = ((Nat.log2 N : ℝ) + 1) * (1 + (η : ℝ) / ((sr2lnksDel L : ℚ) : ℝ)) := by
    unfold sr2lnksLr; push_cast; ring
  have key := sr2lnkzg_real (fun j : Fin L.nb => sr2lnksKs L nc η N es j * tz) hN1 hBp hK1
    (Cb := sr2lnkzgCb L nc) (by unfold sr2lnkzgCb; positivity) hδ (by exact_mod_cast hη) hLr'
    (fun j => ((L.lam xz j : ℚ) : ℝ)) (fun j => ((hs j : ℚ) : ℝ)) (fun j => ((t1 j : ℚ) : ℝ))
    (fun j => (((L.blk j).s.R : ℚ) : ℝ)) (fun j => ((Q j : ℚ) : ℝ)) (fun j => sr2lnkznK L nc j)
    hlam0 hlam1 (fun j => by exact_mod_cast hhs j) (fun j => by exact_mod_cast ht1 j)
    (fun j => by exact_mod_cast (hblk j).2.2.2.2.1) (fun j => by exact_mod_cast hQ0 j)
    (fun j => sr2lnkzn_K_ge L nc j) hcov (fun c hc => by
      have := hcost c hc; unfold sr2lnkzgCb; exact this)
    (fun j => X j) (fun j => (2 : ℚ) ^ (Γz).tg j * 2 ^ (Γz).ch j) (fun j => (2 : ℚ) ^ w1 j)
    (fun j => (2 : ℚ) ^ w2 j) (fun j => hX0 j) hX hU hV h3 hW1 hW2 hW3 hCw0 he1 he2 he3 hXb hε
  refine key.trans (le_of_eq ?_)
  have e : e0 + ε + (sr2lnkzgXb L + ε) / (sr2lnkK L) + (sr2lnkzgXb L + ε + (sr2lnkzgXb L + ε) /
      (sr2lnkK L)) * ((η : ℝ) / ((sr2lnksDel L : ℚ) : ℝ)) = e0 + sr2lnkzgE L η ε := by
    unfold sr2lnkzgE sr2lnkzgZ; ring
  rw [e]
  unfold sr2lnkzgC sr2lnkzgZ
  ring

end Core

/-! ## The two sides -/

/-- Every weight exponent is bounded by `cx`. -/
theorem sr2lnkzg_cx {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {xs : List ℚ}
    (hdom : S.dom xs) :
    |(S.st xs).A| + |(S.st xs).B| + |(S.st xs).R| + |L.mix xs fun j => sr2stBlockK (L.blk j)| +
      |L.mix xs fun j => sr2lnktsH (L.blk j)| + |L.mix xs fun j => sr2lnktsS (L.blk j)| ≤
      sr2lnkzgCx L := by
  rw [hL.st xs hdom]
  have m := sr2lnkzh_mix_abs hL hdom
  have h1 := m fun j => (L.blk j).s.A
  have h2 := m fun j => (L.blk j).s.B
  have h3 := m fun j => (L.blk j).s.R
  have h4 := m fun j => sr2stBlockK (L.blk j)
  have h5 := m fun j => sr2lnktsH (L.blk j)
  have h6 := m fun j => sr2lnktsS (L.blk j)
  unfold sr2lnkzgCx
  simp only [sum_add_distrib]
  show |L.mix xs fun j => (L.blk j).s.A| + |L.mix xs fun j => (L.blk j).s.B| +
    |L.mix xs fun j => (L.blk j).s.R| + _ + _ + _ ≤ _
  linarith

section Side

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  {n nc : ℕ} (hcap : Sr2lnksCaps L n nc) (η : ℚ) (N : ℕ) (es : List ℕ) (T : Sr2lnkziTab L nc)
include hk hL

local notation "Γz" => sr2lnksGeo L n nc hcap η N es (sr2lnkziOm T)
local notation "tz" => sr2lnksT L nc η N es
local notation "xz" => sr2lnksXs N es
local notation "Bz" => (sr2lnkBp L nc : ℝ)
local notation "Gz" => sr2lnklG (sr2lnksEnt L n nc η N es)
local notation "cz " p:max => sr2stChild S L N es [] p false

/-- **The inside side** (`p = 0`): `hs = h`, `t₁ = k`, tag weight `2^0`, row weight `2^{Pc}`. -/
theorem sr2lnkzg_in (hnc : 0 < nc) (hη : 0 ≤ η) (hNK : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N)
    (hdom : S.dom xz) {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv)
    (hR : numR ≤ srExpSizeExact N ((S.st xz).R + η))
    (hB : inst.capB ≤ srExpSizeExact N ((S.st xz).B + η))
    {ε : ℝ} (hε : ∑ j : Fin L.nb, Real.logb 2 (sr2lnkznK L nc j) / Bz ≤ ε) (α : ℕ)
    (X : ℕ → ℚ) (hX0 : ∀ g, 0 ≤ X g) (Q : Fin L.nb → ℚ) (hQ0 : ∀ j, 0 ≤ Q j)
    (hQ : ∀ j, (L.alt j 0 α).gain + sr2lnktsH (L.blk j) ≤ Q j)
    (hX : ∀ j : Fin L.nb, (X j : ℝ) ≤ sr2lnkznK L nc j *
      (2 : ℝ) ^ (Bz * ((sr2lnktsH (L.blk j) : ℚ) : ℝ)) * (2 : ℝ) ^ (-(Bz * ((Q j : ℚ) : ℝ)))) :
    ((((∏ g ∈ range Gz, X g ^ ((Γz).ks g * tz)) *
        ((sr2lnktTags (Γz) tz).map fun l =>
          sr2lnkesPw N ((cz 0).A + (cz 0).B + (cz 0).R) *
            2 ^ (∑ j ∈ range Gz, ∑ _s ∈ range tz, ∑ _c ∈ range ((Γz).ks j), 0) +
          sr2lnkesPw N ((cz 0).A + (cz 0).B) *
            2 ^ (∑ j ∈ range Gz, ∑ _s ∈ range tz, ∑ _c ∈ range ((Γz).ks j), ((Γz).fT j + (Γz).oT j)) +
          sr2lnkesPw N (cz 0).A * (sr2lnkprMass (Γz) tz inst π l : ℚ)).sum : ℚ)) : ℝ) ≤
      sr2lnkzgC L nc η ε * (N : ℝ) ^ (((sr2fsF (S.st xz) - L.gain 0 α xz : ℚ) : ℝ) + 2 * (η : ℝ) +
        sr2lnkzgE L η ε) := by
  have hblk := fun j => sr2lnkzg_blk hk hL nc j
  obtain ⟨hA, -, hBc, -, hRc⟩ := sr2lnkts_child (S := S) hk hL N es [] false
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero, sub_zero, List.sum_nil] at hA hBc hRc
  have hR0 : srExchRate N 0 = 0 := by simp [srExchRate]
  rw [hR0, sub_zero] at hRc
  change (cz 0).A = (S.st xz).A at hA
  change (cz 0).B = (S.st xz).B - L.mix xz (fun j => sr2stBlockK (L.blk j)) at hBc
  change (cz 0).R = (S.st xz).R at hRc
  have hcx := sr2lnkzg_cx hL hdom
  have ab := fun x : ℚ => And.intro (neg_abs_le x) (le_abs_self x)
  obtain ⟨cA1, cA2⟩ := ab (S.st xz).A; obtain ⟨cB1, cB2⟩ := ab (S.st xz).B
  obtain ⟨cR1, cR2⟩ := ab (S.st xz).R
  obtain ⟨ck1, ck2⟩ := ab (L.mix xz fun j => sr2stBlockK (L.blk j))
  have n1 := abs_nonneg (L.mix xz fun j => sr2lnktsH (L.blk j))
  have n2 := abs_nonneg (L.mix xz fun j => sr2lnktsS (L.blk j))
  have n3 := abs_nonneg (L.mix xz fun j => sr2stBlockK (L.blk j))
  have n4 := abs_nonneg (S.st xz).R
  have n5 := abs_nonneg (S.st xz).B
  have hmix : ∀ f : Fin L.nb → ℚ, ((L.mix xz f : ℚ) : ℝ) = ∑ j, ((L.lam xz j : ℚ) : ℝ) * ((f j : ℚ) : ℝ) :=
    fun f => by unfold Sr2LaySpec.mix; push_cast; rfl
  have hRm : ∑ j, ((L.lam xz j : ℚ) : ℝ) * (((L.blk j).s.R : ℚ) : ℝ) = (((S.st xz).R : ℚ) : ℝ) := by
    rw [hL.st _ hdom, ← hmix]; rfl
  have hg : ((L.gain 0 α xz : ℚ) : ℝ) = ∑ j, ((L.lam xz j : ℚ) : ℝ) *
      ((((L.alt j 0 α).gain + sr2lnktsH (L.blk j) : ℚ) : ℝ) - ((sr2lnktsH (L.blk j) : ℚ) : ℝ)) := by
    unfold Sr2LaySpec.gain; rw [hmix]; push_cast; simp
  have he := sr2lnkzd_exp_in (Ast := (((S.st xz).A : ℚ) : ℝ)) (Bst := (((S.st xz).B : ℚ) : ℝ))
    (η := (η : ℝ)) (fun j => ((L.lam xz j : ℚ) : ℝ)) (fun j => ((sr2lnktsH (L.blk j) : ℚ) : ℝ))
    (fun j => ((sr2stBlockK (L.blk j) : ℚ) : ℝ))
    (fun j => (((L.blk j).s.R : ℚ) : ℝ)) (fun j => ((Q j : ℚ) : ℝ))
    (fun j => ((((L.alt j 0 α).gain + sr2lnktsH (L.blk j) : ℚ) : ℝ)))
    (fun j => by exact_mod_cast hL.lam_nonneg _ hdom j) (fun j => by exact_mod_cast hQ j) hRm hg
    (by exact_mod_cast hη)
  obtain ⟨e1, e2, e3⟩ := he
  have hk' : ((L.mix xz fun j => sr2stBlockK (L.blk j) : ℚ) : ℝ) =
      ∑ j, ((L.lam xz j : ℚ) : ℝ) * ((sr2stBlockK (L.blk j) : ℚ) : ℝ) := hmix _
  have key := sr2lnkzg_core hk hL hcap η N es T hnc hη hNK hdom inst π hR hB hε X hX0
    (fun j => sr2lnktsH (L.blk j)) (fun j => sr2stBlockK (L.blk j)) Q (fun j => (hblk j).1)
    (fun j => (hblk j).1.trans (hblk j).2.1) hQ0
    (fun j => by
      have := (hblk j); have := le_abs_self (sr2stBlockK (L.blk j))
      have := le_abs_self ((L.blk j).s.B - (L.blk j).w)
      linarith [(hblk j).2.1, (hblk j).2.2.1, (hblk j).2.2.2.1])
    hX (fun _ => 0) (fun j => (Γz).fT j + (Γz).oT j)
    (fun j => by rw [pow_zero, mul_one]; exact (hblk j).2.2.2.2.2.2.1)
    (fun j => by rw [Rat.cast_mul, ← (hblk j).2.2.2.2.2.2.1, ← (hblk j).2.2.2.2.2.2.2.1]; rfl)
    (x1 := (cz 0).A + (cz 0).B + (cz 0).R) (x2 := (cz 0).A + (cz 0).B) (xA := (cz 0).A)
    (by rw [hA, hBc, hRc]; rw [abs_le]; constructor <;> linarith)
    (by rw [hA, hBc]; rw [abs_le]; constructor <;> linarith)
    (by rw [hA]; rw [abs_le]; constructor <;> linarith)
    (e0 := (((S.st xz).R : ℚ) : ℝ) + (((S.st xz).A : ℚ) : ℝ) + (((S.st xz).B : ℚ) : ℝ) -
      ((L.gain 0 α xz : ℚ) : ℝ) + 2 * (η : ℝ))
    (by rw [hA, hBc, hRc]; push_cast at e1 hk' ⊢; rw [hk']; linarith)
    (by rw [hA, hBc]; push_cast at e2 hk' ⊢; rw [hk']; linarith)
    (by rw [hA]; push_cast at e3 ⊢; linarith)
  refine key.trans (le_of_eq ?_)
  unfold sr2fsF; push_cast; ring_nf

/-- **The outside side** (`p = np − 1`): `hs = k − h`, `t₁ = k + S`, tag weight
`2^{Σ(bW + oi)}`, row weight `2^{QB}`. -/
theorem sr2lnkzg_out (hnc : 0 < nc) (hη : 0 ≤ η) (hNK : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N)
    (hdom : S.dom xz) {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv)
    (hR : numR ≤ srExpSizeExact N ((S.st xz).R + η))
    (hB : inst.capB ≤ srExpSizeExact N ((S.st xz).B + η))
    {ε : ℝ} (hε : ∑ j : Fin L.nb, Real.logb 2 (sr2lnkznK L nc j) / Bz ≤ ε) (α : ℕ)
    (X : ℕ → ℚ) (hX0 : ∀ g, 0 ≤ X g) (Q : Fin L.nb → ℚ) (hQ0 : ∀ j, 0 ≤ Q j)
    (hQ : ∀ j, (L.alt j (L.np - 1) α).gain + sr2stBlockK (L.blk j) ≤ Q j)
    (hX : ∀ j : Fin L.nb, (X j : ℝ) ≤ sr2lnkznK L nc j *
      (2 : ℝ) ^ (Bz * ((sr2stBlockK (L.blk j) - sr2lnktsH (L.blk j) : ℚ) : ℝ)) *
      (2 : ℝ) ^ (-(Bz * ((Q j : ℚ) : ℝ)))) :
    ((((∏ g ∈ range Gz, X g ^ ((Γz).ks g * tz)) *
        ((sr2lnktTags (Γz) tz).map fun l =>
          sr2lnkesPw N ((cz (L.np - 1)).A + (cz (L.np - 1)).B + (cz (L.np - 1)).R) *
            2 ^ (∑ j ∈ range Gz, ∑ _s ∈ range tz, ∑ _c ∈ range ((Γz).ks j),
              ((sr2lnkdSplitOf L n nc hcap η N es (sr2lnkziOm T)).bW j +
                (sr2lnkdSplitOf L n nc hcap η N es (sr2lnkziOm T)).oi j)) +
          sr2lnkesPw N ((cz (L.np - 1)).A + (cz (L.np - 1)).B) *
            2 ^ (∑ j ∈ range Gz, ∑ _s ∈ range tz, ∑ _c ∈ range ((Γz).ks j),
              ((Γz).fT j + (sr2lnkdSplitOf L n nc hcap η N es (sr2lnkziOm T)).bW j +
                ((Γz).oT j + (sr2lnkdSplitOf L n nc hcap η N es (sr2lnkziOm T)).oi j))) +
          sr2lnkesPw N (cz (L.np - 1)).A * (sr2lnkprMass (Γz) tz inst π l : ℚ)).sum : ℚ)) : ℝ) ≤
      sr2lnkzgC L nc η ε * (N : ℝ) ^ (((sr2fsF (S.st xz) - L.gain (L.np - 1) α xz : ℚ) : ℝ) +
        2 * (η : ℝ) + sr2lnkzgE L η ε) := by
  have hblk := fun j => sr2lnkzg_blk hk hL nc j
  obtain ⟨hA, -, hBc, -, hRc⟩ := sr2lnkts_child (S := S) hk hL N es [] true
  simp only [↓reduceIte, List.sum_nil] at hA hBc hRc
  have hR0 : srExchRate N 0 = 0 := by simp [srExchRate]
  rw [hR0, sub_zero] at hRc
  change (cz (L.np - 1)).A = (S.st xz).A + L.mix xz (fun j => sr2lnktsH (L.blk j)) at hA
  change (cz (L.np - 1)).B = (S.st xz).B - L.mix xz (fun j => sr2stBlockK (L.blk j)) -
    L.mix xz (fun j => sr2lnktsS (L.blk j)) at hBc
  change (cz (L.np - 1)).R = (S.st xz).R at hRc
  have hcx := sr2lnkzg_cx hL hdom
  have ab := fun x : ℚ => And.intro (neg_abs_le x) (le_abs_self x)
  obtain ⟨cA1, cA2⟩ := ab (S.st xz).A; obtain ⟨cB1, cB2⟩ := ab (S.st xz).B
  obtain ⟨cR1, cR2⟩ := ab (S.st xz).R
  obtain ⟨ck1, ck2⟩ := ab (L.mix xz fun j => sr2stBlockK (L.blk j))
  obtain ⟨ch1, ch2⟩ := ab (L.mix xz fun j => sr2lnktsH (L.blk j))
  obtain ⟨cS1, cS2⟩ := ab (L.mix xz fun j => sr2lnktsS (L.blk j))
  have n4 := abs_nonneg (S.st xz).R
  have n5 := abs_nonneg (S.st xz).B
  have n6 := abs_nonneg (L.mix xz fun j => sr2lnktsS (L.blk j))
  have n7 := abs_nonneg (L.mix xz fun j => sr2stBlockK (L.blk j))
  have hmix : ∀ f : Fin L.nb → ℚ, ((L.mix xz f : ℚ) : ℝ) = ∑ j, ((L.lam xz j : ℚ) : ℝ) * ((f j : ℚ) : ℝ) :=
    fun f => by unfold Sr2LaySpec.mix; push_cast; rfl
  have hRm : ∑ j, ((L.lam xz j : ℚ) : ℝ) * (((L.blk j).s.R : ℚ) : ℝ) = (((S.st xz).R : ℚ) : ℝ) := by
    rw [hL.st _ hdom, ← hmix]; rfl
  have hg : ((L.gain (L.np - 1) α xz : ℚ) : ℝ) = ∑ j, ((L.lam xz j : ℚ) : ℝ) *
      ((((L.alt j (L.np - 1) α).gain + sr2stBlockK (L.blk j) : ℚ) : ℝ) -
        ((sr2stBlockK (L.blk j) : ℚ) : ℝ)) := by
    unfold Sr2LaySpec.gain; rw [hmix]; push_cast; simp
  have he := sr2lnkzd_exp_out (Ast := (((S.st xz).A : ℚ) : ℝ)) (Bst := (((S.st xz).B : ℚ) : ℝ))
    (η := (η : ℝ)) (fun j => ((L.lam xz j : ℚ) : ℝ)) (fun j => ((sr2lnktsH (L.blk j) : ℚ) : ℝ))
    (fun j => ((sr2stBlockK (L.blk j) : ℚ) : ℝ)) (fun j => ((sr2lnktsS (L.blk j) : ℚ) : ℝ))
    (fun j => (((L.blk j).s.R : ℚ) : ℝ)) (fun j => ((Q j : ℚ) : ℝ))
    (fun j => ((((L.alt j (L.np - 1) α).gain + sr2stBlockK (L.blk j) : ℚ) : ℝ)))
    (fun j => by exact_mod_cast hL.lam_nonneg _ hdom j) (fun j => by exact_mod_cast hQ j) hRm hg
    (by exact_mod_cast hη)
  obtain ⟨e1, e2, e3⟩ := he
  have hk' := hmix fun j => sr2stBlockK (L.blk j)
  have hh' := hmix fun j => sr2lnktsH (L.blk j)
  have hS' := hmix fun j => sr2lnktsS (L.blk j)
  have key := sr2lnkzg_core hk hL hcap η N es T hnc hη hNK hdom inst π hR hB hε X hX0
    (fun j => sr2stBlockK (L.blk j) - sr2lnktsH (L.blk j))
    (fun j => sr2stBlockK (L.blk j) + sr2lnktsS (L.blk j)) Q
    (fun j => sub_nonneg.2 (hblk j).2.1)
    (fun j => add_nonneg ((hblk j).1.trans (hblk j).2.1) (hblk j).2.2.1) hQ0
    (fun j => by
      have := le_abs_self (sr2stBlockK (L.blk j))
      have := le_abs_self ((L.blk j).s.B - (L.blk j).w)
      linarith [(hblk j).1, (hblk j).2.2.2.1])
    hX (fun j => (sr2lnkdSplitOf L n nc hcap η N es (sr2lnkziOm T)).bW j +
      (sr2lnkdSplitOf L n nc hcap η N es (sr2lnkziOm T)).oi j)
    (fun j => (Γz).fT j + (sr2lnkdSplitOf L n nc hcap η N es (sr2lnkziOm T)).bW j +
      ((Γz).oT j + (sr2lnkdSplitOf L n nc hcap η N es (sr2lnkziOm T)).oi j))
    (fun j => by
      have e : (2 : ℝ) ^ (Bz * ((sr2stBlockK (L.blk j) + sr2lnktsS (L.blk j) : ℚ) : ℝ)) =
          (2 : ℝ) ^ (Bz * ((sr2stBlockK (L.blk j) : ℚ) : ℝ)) *
            (2 : ℝ) ^ (Bz * ((sr2lnktsS (L.blk j) : ℚ) : ℝ)) := by
        rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
      rw [Rat.cast_mul, e, ← (hblk j).2.2.2.2.2.2.1, ← (hblk j).2.2.2.2.2.2.2.2.2]; rfl)
    (fun j => by
      have e : (2 : ℝ) ^ (Bz * ((sr2stBlockK (L.blk j) + sr2lnktsS (L.blk j) : ℚ) : ℝ)) *
          (2 : ℝ) ^ (Bz * (((L.blk j).s.R : ℚ) : ℝ)) =
          (2 : ℝ) ^ (Bz * ((sr2stBlockK (L.blk j) : ℚ) : ℝ)) *
            (2 : ℝ) ^ (Bz * (((L.blk j).s.R + sr2lnktsS (L.blk j) : ℚ) : ℝ)) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; push_cast; ring
      rw [Rat.cast_mul, e, ← (hblk j).2.2.2.2.2.2.1, ← (hblk j).2.2.2.2.2.2.2.2.1]; rfl)
    (x1 := (cz (L.np - 1)).A + (cz (L.np - 1)).B + (cz (L.np - 1)).R)
    (x2 := (cz (L.np - 1)).A + (cz (L.np - 1)).B) (xA := (cz (L.np - 1)).A)
    (by rw [hA, hBc, hRc]; rw [abs_le]; constructor <;> linarith)
    (by rw [hA, hBc]; rw [abs_le]; constructor <;> linarith)
    (by rw [hA]; rw [abs_le]; constructor <;> linarith)
    (e0 := (((S.st xz).R : ℚ) : ℝ) + (((S.st xz).A : ℚ) : ℝ) + (((S.st xz).B : ℚ) : ℝ) -
      ((L.gain (L.np - 1) α xz : ℚ) : ℝ) + 2 * (η : ℝ))
    (by rw [hA, hBc, hRc]; push_cast at e1 hk' hh' hS' ⊢; rw [hk', hh', hS']; linarith)
    (by rw [hA, hBc]; push_cast at e2 hk' hh' hS' ⊢; rw [hk', hh', hS']; linarith)
    (by rw [hA]; push_cast at e3 hh' ⊢; rw [hh']; linarith)
  refine key.trans (le_of_eq ?_)
  unfold sr2fsF; push_cast; ring_nf

end Side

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
Prefix `sr2lnkzf`.

* `sr2lnkzf_moment`: per moment `(p, α)`, the normalizer of the nested tests is at most
  `C N^{F − gain + 2η + tail}` (chain `sr2lnkzh_chain`, then the inside or outside side of
  ModSr2LayNestedKindZbFin; for `np = 1` the inside population index is moved off `p` by
  `sr2lnkzo_data_eq`).
* `sr2lnkzf_budget`: with `ε = σ/(8K)`, `2η + tail ≤ σ/4 + kη η`.
* **`sr2lnkr_zb_done : type_of% @sr2lnkr_zb`**: `nc` large for the padding (`sr2lnkzp_N_le`) and
  the block constants (`sr2lnkzn_small`), `om` from the tables `sr2lnkzb_tab`,
  `C0 = (np K + 1) C`, `K0 = 0`, `N0 = max(2^{K b}, 2)`.
-/

set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The table facts of `sr2lnkzb_tab`. -/
def Sr2lnkzfTabOK (L : Sr2LaySpec) (nc : ℕ) (T : Sr2lnkziTab L nc)
    (θ MIo MOo χI χO : ℕ → Sr2lnkzbJ L → ℚ) : Prop :=
  (∀ g mo, 0 ≤ θ g mo ∧ θ g mo ≤ 1 ∧
      (2 : ℝ) ^ (-((max (sr2lnkprU L mo.1 mo.2 g) 0 : ℚ) : ℝ)) ≤ θ g mo ∧
      (θ g mo : ℝ) ≤ (1 + 1 / (((sr2lnksPos L nc g).m + (sr2lnksPos L nc g).no : ℕ) + 1 : ℝ)) *
        (2 : ℝ) ^ (-((max (sr2lnkprU L mo.1 mo.2 g) 0 : ℚ) : ℝ)) ∧
      0 ≤ χI g mo ∧ 0 ≤ χO g mo ∧
      (MIo g mo : ℝ) ≤ sr2lnkzbC L nc g * (2 : ℝ) ^ (-((sr2lnkBp L nc : ℝ) * (χI g mo : ℝ))) ∧
      (MOo g mo : ℝ) ≤ sr2lnkzbC L nc g * (2 : ℝ) ^ (-((sr2lnkBp L nc : ℝ) * (χO g mo : ℝ))) ∧
      (∀ (hg : g < L.nb) pc row grouped, (L.blk ⟨g, hg⟩).lrec = .nested pc row grouped →
        mo.2.val < L.na mo.1 → L.np = 2 → mo.1.val = 0 → row.chunks.1 ≠ 0 →
        srChi ((L.blk ⟨g, hg⟩).s.R - row.m) row.chunks.1 (sr2lnkprU L mo.1 mo.2 g) 0 ≤ χI g mo) ∧
      (∀ (hg : g < L.nb) pc row grouped, (L.blk ⟨g, hg⟩).lrec = .nested pc row grouped →
        mo.2.val < L.na mo.1 → mo.1.val = L.np - 1 → ¬ (L.np = 2 ∧ mo.1.val = 0) →
        row.chunks.2.1 ≠ 0 →
        srChi ((L.blk ⟨g, hg⟩).s.R - row.m) row.chunks.2.1 (sr2lnkprU L mo.1 mo.2 g)
          row.chunks.1 ≤ χO g mo)) ∧
    (∀ g mo a, 1 + ∑ a' ∈ univ.erase a, θ g mo ^ ((sr2lnT0 _ _).map (T.κ g a).toEmbedding \
        (sr2lnT0 _ _).map (T.κ g a').toEmbedding).card ≤
      1 + max 1 (2 ^ (sr2lnksPos L nc g).yi * MIo g mo) * (sr2lnkzbLg L nc g : ℚ)) ∧
    (∀ g mo i F, 1 + ∑ F' ∈ univ.erase F, θ g mo ^ (sr2lnTgt (T.κ g i) (T.ψ g F) \
        sr2lnEnv (T.ψ g F')).card ≤
      1 + max 1 (2 ^ (sr2lnksPos L nc g).yf * MOo g mo) * (sr2lnkzbLg L nc g : ℚ))

section Np1

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
include hk hL

/-- `np = 1`: no individual bits (`h = y_i = 0`). -/
theorem sr2lnkzf_np1 (h1 : L.np = 1) (nc g : ℕ) :
    (sr2lnksPos L nc g).h = 0 ∧ (sr2lnksPos L nc g).yi = 0 := by
  by_cases hg : g < L.nb
  · rcases sr2lnkza_np hk hL with ⟨-, hall⟩ | ⟨h2, -⟩
    · obtain ⟨pc, row, hr⟩ := hall ⟨g, hg⟩
      obtain ⟨H, -, -, -, -, -, -, -, -, -, -, ch, -, -, -, -, -, -, -, -, -, -, -, -, -,
        hyh, -⟩ := sr2lnkza_pos hk hL nc ⟨g, hg⟩ hr
      have hf := H.family
      simp only [Bool.false_eq_true, ↓reduceIte] at hf
      rw [hf.1, mul_zero] at ch
      have h0 : (sr2lnksPos L nc g).h = 0 := by exact_mod_cast ch
      refine ⟨h0, ?_⟩
      have : (sr2lnksPos L nc g).yi ≤ (sr2lnksPos L nc g).h := hyh
      omega
    · omega
  · unfold sr2lnksPos; simp [hg]

end Np1

/-! ## One moment -/

section Moment

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  {n nc : ℕ} (hcap : Sr2lnksCaps L n nc) (η : ℚ) (N : ℕ) (es : List ℕ) (T : Sr2lnkziTab L nc)
include hk hL

local notation "Γz" => sr2lnksGeo L n nc hcap η N es (sr2lnkziOm T)
local notation "Yz" => sr2lnkdSplitOf L n nc hcap η N es (sr2lnkziOm T)
local notation "tz" => sr2lnksT L nc η N es
local notation "xz" => sr2lnksXs N es
local notation "Bz" => (sr2lnkBp L nc : ℝ)
local notation "Gz" => sr2lnklG (sr2lnksEnt L n nc η N es)
local notation "cz " p:max => sr2stChild S L N es [] p false

/-- **The normalizer of one moment.** -/
theorem sr2lnkzf_moment (hnc : 0 < nc) {θ MIo MOo χI χO : ℕ → Sr2lnkzbJ L → ℚ}
    (hT : Sr2lnkzfTabOK L nc T θ MIo MOo χI χO) (hη : 0 ≤ η)
    (hNK : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) (hdom : S.dom xz)
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (hR : numR ≤ srExpSizeExact N ((S.st xz).R + η))
    (hB : inst.capB ≤ srExpSizeExact N ((S.st xz).B + η))
    {ε : ℝ} (hε : ∑ j : Fin L.nb, Real.logb 2 (sr2lnkznK L nc j) / Bz ≤ ε)
    {p α : ℕ} (hp : p < L.np) (hα : α < L.na p) :
    (((sr2lnkesData (Yz) tz S L N es inst π 0 (L.np - 1)).Z ((Yz).nd tz) (sr2lnkdRad (Yz))
        (p * sr2lnkesK L + α) : ℚ) : ℝ) ≤
      sr2lnkzgC L nc η ε * (N : ℝ) ^ (((sr2fsF (S.st xz) - L.gain p α xz : ℚ) : ℝ) +
        2 * (η : ℝ) + sr2lnkzgE L η ε) := by
  obtain ⟨hθ, hTI, hTO⟩ := hT
  have hαK := sr2lnkes_na_lt L hp hα
  have hZ := sr2lnkzh_hZ hcap η N es T hk hL
  have hu : ∀ j, 0 ≤ (L.alt j p α).u := fun j => by
    obtain ⟨-, -, -, -, h, -⟩ := sr2lnkza_alt hk hL hp hα j; exact h
  have hU : ∀ g, max (sr2lnkprU L p α g) 0 = sr2lnkprU L p α g := fun g =>
    max_eq_left (sr2lnkpr_U_nonneg L hu g)
  have hθm := fun g => hθ g (⟨p, hp⟩, ⟨α, hαK⟩)
  dsimp only at hθm
  have hTIm := fun g a => hTI g (⟨p, hp⟩, ⟨α, hαK⟩) a
  have hTOm := fun g i F => hTO g (⟨p, hp⟩, ⟨α, hαK⟩) i F
  choose pc row grp hr using fun j => sr2ln_blk_nested hk hL j
  have hfix := fun j : Fin L.nb => sr2lnkze_fix hk hL nc hnc hp hα j (hr j)
    (θ := θ j (⟨p, hp⟩, ⟨α, hαK⟩)) (hθm j).1 (hθm j).2.1 (by
      have h := (hθm j).2.2.2.1
      rw [hU, sr2lnkpr_U_fin] at h; exact h)
  choose MIf MOf χF hMIf0 hMOf0 hχF0 hMIs hMOs hFin hFout using hfix
  have hLr := sr2lnkq_Lr hk hL nc hη hNK
  have hnum : numR < (Γz).PV tz := sr2lnks_numR_lt hk hL hcap hnc hη hdom hLr (sr2lnkziOm T) hR
  -- the inside population index, moved off `p` when `np = 1`
  obtain ⟨pIn, hdata, hpi⟩ : ∃ pIn, sr2lnkesData (Yz) tz S L N es inst π 0 (L.np - 1) =
      sr2lnkesData (Yz) tz S L N es inst π pIn (L.np - 1) ∧ (pIn = p ↔ L.np = 2 ∧ p = 0) := by
    rcases sr2lnkza_np hk hL with ⟨h1, -⟩ | ⟨h2, -⟩
    · refine ⟨1, sr2lnkzo_data_eq (Yz) tz hZ (sr2lnkzv_NI_one (Yz) tz fun g => ?_) S L N es inst π
        0 1 (L.np - 1), by omega⟩
      obtain ⟨e1, e2⟩ := sr2lnkzf_np1 hk hL h1 nc g
      show (sr2lnksPos L nc g).h - (sr2lnksPos L nc g).yi = 0 ∧ (sr2lnksPos L nc g).yi = 0
      omega
    · exact ⟨0, rfl, by omega⟩
  have hchain := sr2lnkzh_chain hcap η N es T tz hk hL inst π pIn (L.np - 1) hαK
    (sr2lnkpr_U_nonneg L hu) (θ := fun g => θ g (⟨p, hp⟩, ⟨α, hαK⟩)) (fun g => (hθm g).1)
    (fun g => by have h := (hθm g).2.2.1; rw [hU] at h; exact h)
    (fun g => if h : g < L.nb then MIf ⟨g, h⟩ else 1)
    (fun g => if h : g < L.nb then MOf ⟨g, h⟩ else 1)
    (fun g => by split_ifs; exacts [hMIf0 _, zero_le_one])
    (fun g => by split_ifs; exacts [hMOf0 _, zero_le_one])
    (fun g hg ι₁ φ => by
      have hg' : g < L.nb := sr2lnks_G L n nc η N es ▸ hg
      rw [dif_pos hg']; exact hMIs ⟨g, hg'⟩ ι₁ φ)
    (fun g hg ι₁ φ₁ => by
      have hg' : g < L.nb := sr2lnks_G L n nc η N es ▸ hg
      rw [dif_pos hg']; exact hMOs ⟨g, hg'⟩ ι₁ φ₁)
    (fun g => 1 + max 1 (2 ^ (sr2lnksPos L nc g).yi * MIo g (⟨p, hp⟩, ⟨α, hαK⟩)) *
      (sr2lnkzbLg L nc g : ℚ))
    (fun g => 1 + max 1 (2 ^ (sr2lnksPos L nc g).yf * MOo g (⟨p, hp⟩, ⟨α, hαK⟩)) *
      (sr2lnkzbLg L nc g : ℚ))
    (fun g _ _ a => hTIm g a)
    (fun g _ hd => by
      have h0 := (sr2lnkzv_dense_chunks hk hL n nc hd).1
      rw [h0, pow_zero]
      exact le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans (le_max_left _ _))
        (Nat.cast_nonneg _)))
    (fun g _ _ i F => hTOm g i F)
    (fun g _ hd => by
      have h0 := (sr2lnkzv_dense_chunks hk hL n nc hd).2
      rw [h0, pow_zero]
      exact le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans (le_max_left _ _))
        (Nat.cast_nonneg _)))
    (fun l => sr2lnkesPw N ((cz p).A + (cz p).B + (cz p).R) *
        2 ^ (∑ j ∈ range Gz, ∑ _s ∈ range tz, ∑ _c ∈ range ((Γz).ks j), 0) +
      sr2lnkesPw N ((cz p).A + (cz p).B) *
        2 ^ (∑ j ∈ range Gz, ∑ _s ∈ range tz, ∑ _c ∈ range ((Γz).ks j), ((Γz).fT j + (Γz).oT j)) +
      sr2lnkesPw N (cz p).A * (sr2lnkprMass (Γz) tz inst π l : ℚ))
    (fun l => sr2lnkesPw N ((cz p).A + (cz p).B + (cz p).R) *
        2 ^ (∑ j ∈ range Gz, ∑ _s ∈ range tz, ∑ _c ∈ range ((Γz).ks j), ((Yz).bW j + (Yz).oi j)) +
      sr2lnkesPw N ((cz p).A + (cz p).B) *
        2 ^ (∑ j ∈ range Gz, ∑ _s ∈ range tz, ∑ _c ∈ range ((Γz).ks j),
          ((Γz).fT j + (Yz).bW j + ((Γz).oT j + (Yz).oi j))) +
      sr2lnkesPw N (cz p).A * (sr2lnkprMass (Γz) tz inst π l : ℚ))
    (fun l => by
      have h1 := sr2lnkes_pw_nonneg N ((cz p).A + (cz p).B + (cz p).R)
      have h2 := sr2lnkes_pw_nonneg N ((cz p).A + (cz p).B)
      have h3 := sr2lnkes_pw_nonneg N (cz p).A
      positivity)
    (fun l => by
      have h1 := sr2lnkes_pw_nonneg N ((cz p).A + (cz p).B + (cz p).R)
      have h2 := sr2lnkes_pw_nonneg N ((cz p).A + (cz p).B)
      have h3 := sr2lnkes_pw_nonneg N (cz p).A
      positivity)
    (fun l l' => by
      have hq : sr2lnkesQB (Yz) tz (false, l, l') = sr2lnkbrPc (Γz) tz := rfl
      rw [hq, sr2lnkzh_wt_in S L N es p _ numR _ _ hnum]
      unfold sr2lnkbrPc
      simp only [sum_const_zero, pow_zero, mul_one]
      exact le_rfl)
    (fun l κ hκ => by
      obtain ⟨l'', hl'', rfl⟩ := List.mem_map.1 (List.mem_dedup.1 (List.mem_filter.1 hκ).1)
      have htag : (Γz).tag tz l'' = l'' := by
        simpa [sr2lnktTags] using (List.mem_filter.1 hl'').2
      have hq := sr2lnkzv_QB_out hcap η N es T tz hZ l l''
      rw [htag] at hq
      change sr2lnkesWt S L N es p (sr2lnkesQB (Yz) tz (true, l, (Yz).famIx tz l''))
        (sr2lnkbrPc (Γz) tz) (numR / (Γz).PV tz + 1) (sr2lnkprMass (Γz) tz inst π l) ≤ _
      rw [hq, sr2lnkzh_wt_out S L N es p _ _ numR _ _ hnum]
      have hsplit : (∑ j ∈ range Gz, ∑ _s ∈ range tz, ∑ _c ∈ range ((Γz).ks j),
          ((Γz).fT j + (Yz).bW j + ((Γz).oT j + (Yz).oi j))) = sr2lnkbrPc (Γz) tz +
          ∑ j ∈ range Gz, ∑ _s ∈ range tz, ∑ _c ∈ range ((Γz).ks j), ((Yz).bW j + (Yz).oi j) := by
        unfold sr2lnkbrPc
        simp only [← sum_add_distrib]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      rw [hsplit, pow_add]
      have h2 : (0 : ℚ) < 2 ^ sr2lnkbrPc (Γz) tz := by positivity
      apply le_of_eq
      field_simp)
  have hZle := (Rat.cast_le (K := ℝ)).2 hchain
  rw [← hdata] at hZle
  by_cases hin : L.np = 2 ∧ p = 0
  · obtain ⟨h2, rfl⟩ := hin
    rw [if_pos (hpi.2 ⟨h2, rfl⟩), if_neg (by omega), add_zero] at hZle
    refine hZle.trans ?_
    refine sr2lnkzg_in hk hL hcap η N es T hnc hη hNK hdom inst π hR hB hε α _
      (fun g => by
        have h1 : (0 : ℚ) ≤ if h : g < L.nb then MIf ⟨g, h⟩ else 1 := by
          split_ifs; exacts [hMIf0 _, zero_le_one]
        have h2 : (0 : ℚ) ≤ max 1 (2 ^ (sr2lnksPos L nc g).yi * MIo g (⟨0, hp⟩, ⟨α, hαK⟩)) :=
          zero_le_one.trans (le_max_left _ _)
        positivity)
      (fun j => χF j + min (row j).chunks.2.2.1 (χI j (⟨0, hp⟩, ⟨α, hαK⟩)))
      (fun j => ?_) (fun j => ?_) (fun j => ?_)
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hyi, -⟩ := sr2lnkza_pos hk hL nc j (hr j)
      exact add_nonneg (hχF0 j) (le_min hyi (hθm j).2.2.2.2.1)
    · obtain ⟨pc', row', g', hr', -, -, hcase⟩ := sr2lnkza_alt hk hL hp hα j
      rw [hr j] at hr'; cases hr'
      rcases hcase with ⟨-, -, -, hg, -⟩ | ⟨-, hn, -⟩
      · have hH : sr2lnktsH (L.blk j) = (row j).h := by simp [sr2lnktsH, hr j]
        rw [hg, hH, sub_add_cancel]
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hyi0, -, -, -, -, -, -, hz, -⟩ :=
          sr2lnkza_pos hk hL nc j (hr j)
        refine sr2lnkzh_score_in (row j) (L.blk j).s _ (hθm j).2.2.2.2.1 hz (hFin j ⟨h2, rfl⟩).2
          fun h0 => ?_
        have := (hθm j).2.2.2.2.2.2.2.2.1 j.isLt (pc j) (row j) (grp j) (hr j) hα h2 rfl h0
        rwa [sr2lnkpr_U_fin] at this
      · exact absurd ⟨h2, rfl⟩ hn
    · have hH : sr2lnktsH (L.blk j) = (row j).h := by simp [sr2lnktsH, hr j]
      rw [hH]
      refine le_trans (le_of_eq ?_) (sr2lnkzh_x_in hk hL nc j (hr j) (M := MIo j (⟨0, hp⟩, ⟨α, hαK⟩))
        (hθm j).2.2.2.2.2.2.1 (hFin j ⟨h2, rfl⟩).1)
      congr 1
      rw [dif_pos j.isLt]
      rfl
  · have hpo : p = L.np - 1 := by
      obtain ⟨_, _, _, _, _, _, hcase⟩ := sr2lnkza_alt hk hL hp hα ⟨0, hL.nb_pos⟩
      rcases hcase with ⟨h2, hp0, -⟩ | ⟨h, -⟩
      · exact absurd ⟨h2, hp0⟩ hin
      · exact h
    have hne : ¬ pIn = p := fun h => hin (hpi.1 h)
    subst hpo
    rw [if_neg hne, if_pos rfl, zero_add] at hZle
    refine hZle.trans ?_
    refine sr2lnkzg_out hk hL hcap η N es T hnc hη hNK hdom inst π hR hB hε α _
      (fun g => by
        have h1 : (0 : ℚ) ≤ if h : g < L.nb then MOf ⟨g, h⟩ else 1 := by
          split_ifs; exacts [hMOf0 _, zero_le_one]
        have h2 : (0 : ℚ) ≤ max 1 (2 ^ (sr2lnksPos L nc g).yf * MOo g (⟨L.np - 1, hp⟩, ⟨α, hαK⟩)) :=
          zero_le_one.trans (le_max_left _ _)
        positivity)
      (fun j => χF j + min (row j).chunks.2.2.2 (χO j (⟨L.np - 1, hp⟩, ⟨α, hαK⟩)))
      (fun j => ?_) (fun j => ?_) (fun j => ?_)
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hyf, -⟩ :=
        sr2lnkza_pos hk hL nc j (hr j)
      exact add_nonneg (hχF0 j) (le_min hyf (hθm j).2.2.2.2.2.1)
    · obtain ⟨pc', row', g', hr', -, -, hcase⟩ := sr2lnkza_alt hk hL hp hα j
      rw [hr j] at hr'; cases hr'
      rcases hcase with ⟨h2, hp0, -⟩ | ⟨-, -, hg, -⟩
      · exact absurd ⟨h2, hp0⟩ hin
      · have hK : sr2stBlockK (L.blk j) = (row j).k := by simp [sr2stBlockK, hr j]
        rw [hg, hK, sub_add_cancel]
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hz, -⟩ :=
          sr2lnkza_pos hk hL nc j (hr j)
        refine sr2lnkzh_score_out (row j) (L.blk j).s _ (hθm j).2.2.2.2.2.1 hz (hFout j hin).2
          fun h0 => ?_
        have := (hθm j).2.2.2.2.2.2.2.2.2 j.isLt (pc j) (row j) (grp j) (hr j) hα rfl hin h0
        rwa [sr2lnkpr_U_fin] at this
    · have hH : sr2lnktsH (L.blk j) = (row j).h := by simp [sr2lnktsH, hr j]
      have hK : sr2stBlockK (L.blk j) = (row j).k := by simp [sr2stBlockK, hr j]
      rw [hH, hK]
      refine le_trans (le_of_eq ?_) (sr2lnkzh_x_out hk hL nc j (hr j)
        (M := MOo j (⟨L.np - 1, hp⟩, ⟨α, hαK⟩)) (hθm j).2.2.2.2.2.2.2.1 (hFout j hin).1)
      congr 1
      rw [dif_pos j.isLt]
      rfl

end Moment

/-! ## The budget -/

/-- **The budget**: with `ε = σ/(8K)`, `2η + tail ≤ σ/4 + kη η`. -/
theorem sr2lnkzf_budget {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) {η : ℚ} (hη : 0 ≤ η) :
    2 * (η : ℝ) + sr2lnkzgE L η ((sr2LSlack : ℝ) / (8 * sr2lnkK L)) ≤
      (sr2LSlack : ℝ) / 4 + (sr2lnkwKeta L : ℝ) * (η : ℝ) := by
  have hσ : (0 : ℝ) < (sr2LSlack : ℝ) := by sr2_slack
  have hσ1 : (sr2LSlack : ℝ) ≤ 1 := by sr2_slack
  have hK : (1 : ℝ) ≤ sr2lnkK L := by exact_mod_cast sr2lnkK_pos L
  have hK0 : (0 : ℝ) < sr2lnkK L := by linarith
  have hδ : (0 : ℝ) < ((sr2lnksDel L : ℚ) : ℝ) := by exact_mod_cast sr2lnksDel_pos hk hL
  have hη' : (0 : ℝ) ≤ η := by exact_mod_cast hη
  have hX0 : 0 ≤ sr2lnkzgXb L := by unfold sr2lnkzgXb; positivity
  have hKR := sr2lnk_K_ge_R L
  have hc0 : 0 ≤ ∑ j, |sr2lnkCost L j| := sum_nonneg fun _ _ => abs_nonneg _
  have ho0 : 0 ≤ ∑ j, |((sr2lnkOuterRate (L.blk j) : ℚ) : ℝ)| := sum_nonneg fun _ _ => abs_nonneg _
  have hA : sr2lnkzgXb L ≤ (sr2LSlack : ℝ) * (sr2lnkK L - 1) / 4 := by
    have h4 : 4 * sr2lnkzgXb L / (sr2LSlack : ℝ) ≤ (sr2lnkK L : ℝ) - 1 := by
      refine le_trans (div_le_div_of_nonneg_right ?_ hσ.le) (by linarith)
      unfold sr2lnkzgXb; linarith
    rw [div_le_iff₀ hσ] at h4
    linarith
  set ε : ℝ := (sr2LSlack : ℝ) / (8 * sr2lnkK L) with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hεK : ε * sr2lnkK L = (sr2LSlack : ℝ) / 8 := by
    rw [hεdef]; field_simp
  have hεle : ε ≤ (sr2LSlack : ℝ) / 8 := by
    have : ε * 1 ≤ ε * sr2lnkK L := mul_le_mul_of_nonneg_left hK hε0
    linarith
  have hB : ε + (sr2lnkzgXb L + ε) / sr2lnkK L ≤ (sr2LSlack : ℝ) / 4 := by
    have : (sr2lnkzgXb L + ε) / sr2lnkK L ≤ (sr2LSlack : ℝ) / 4 - ε := by
      rw [div_le_iff₀ hK0, sub_mul, hεK]
      nlinarith
    linarith
  -- the slack multiplier
  have hKk : (sr2lnkwKs L + 1) / ((sr2lnksDel L : ℚ) : ℝ) ≤ (sr2lnkwKk L : ℝ) := Nat.le_ceil _
  have hKg : (sr2lnkwSa (sr2lnkwPr L) + 1) / ((sr2lnksDel L : ℚ) : ℝ) ≤
      (sr2lnkwKg (sr2lnkwPr L) : ℝ) := Nat.le_ceil _
  have hKr : (∑ j, |(((L.blk j).s.R : ℚ) : ℝ)|) / ((sr2lnksDel L : ℚ) : ℝ) + 3 ≤
      (sr2lnkwKr L : ℝ) := by
    unfold sr2lnkwKr; push_cast
    linarith [Nat.le_ceil ((∑ j, |(((L.blk j).s.R : ℚ) : ℝ)|) / ((sr2lnksDel L : ℚ) : ℝ))]
  have hKeta : (sr2lnkwKeta L : ℝ) = (sr2lnkzKq L : ℝ) + sr2lnkwKk L + sr2lnkwKg (sr2lnkwPr L) +
      9 + sr2lnkwKr L := by
    unfold sr2lnkwKeta; push_cast; ring
  have hXs : sr2lnkzgXb L = sr2lnkwKs L + sr2lnkwSa (sr2lnkwPr L) +
      ∑ j, |(((L.blk j).s.R : ℚ) : ℝ)| := rfl
  have hkη : (sr2lnkzgXb L + 1) / ((sr2lnksDel L : ℚ) : ℝ) + 2 ≤ (sr2lnkwKeta L : ℝ) := by
    have hq : (0 : ℝ) ≤ sr2lnkzKq L := Nat.cast_nonneg _
    have hsplit : (sr2lnkzgXb L + 1) / ((sr2lnksDel L : ℚ) : ℝ) ≤
        (sr2lnkwKs L + 1) / ((sr2lnksDel L : ℚ) : ℝ) +
        (sr2lnkwSa (sr2lnkwPr L) + 1) / ((sr2lnksDel L : ℚ) : ℝ) +
        (∑ j, |(((L.blk j).s.R : ℚ) : ℝ)|) / ((sr2lnksDel L : ℚ) : ℝ) := by
      rw [← add_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hδ.le
      rw [hXs]; linarith
    linarith
  have hZ : sr2lnkzgZ L ε ≤ sr2lnkzgXb L + 1 := by unfold sr2lnkzgZ; linarith
  unfold sr2lnkzgE
  have h1 : sr2lnkzgZ L ε * ((η : ℝ) / ((sr2lnksDel L : ℚ) : ℝ)) ≤
      (sr2lnkzgXb L + 1) / ((sr2lnksDel L : ℚ) : ℝ) * η := by
    rw [mul_div_assoc', div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hZ hη') hδ.le
  have h2 : ((sr2lnkzgXb L + 1) / ((sr2lnksDel L : ℚ) : ℝ) + 2) * η ≤ (sr2lnkwKeta L : ℝ) * η :=
    mul_le_mul_of_nonneg_right hkη hη'
  nlinarith

/-- **`sr2lnkr_zb`.** -/
theorem sr2lnkr_zb_done : stub_pi% @sr2lnkr_zb.stmt := by
  intro S L hk hL _hset _hF
  have hσ : (0 : ℝ) < (sr2LSlack : ℝ) := by sr2_slack
  have hK0 : (0 : ℝ) < sr2lnkK L := by exact_mod_cast sr2lnkK_pos L
  have hε : (0 : ℝ) < (sr2LSlack : ℝ) / (8 * sr2lnkK L) := by positivity
  obtain ⟨N1, hN1⟩ := sr2lnkzp_N_le L (sr2lnkzTheta_pos L)
  obtain ⟨N2, hN2⟩ := sr2lnkzn_small hk hL hε
  have hnc : 0 < max (max N1 N2) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨T, θ, MIo, MOo, χI, χO, hT⟩ := sr2lnkzb_tab hk hL (max (max N1 N2) 1) hnc
  have hhu : ∀ p < L.np, ∀ α < L.na p, ∀ j, 0 ≤ (L.alt j p α).u := fun p hp α hα j => by
    obtain ⟨_, _, _, _, h, _⟩ := sr2lnkza_alt hk hL hp hα j; exact h
  refine ⟨max (max N1 N2) 1, sr2lnkziOm T, sr2lnkzi_omOK T, hnc,
    hN1 _ (le_trans (le_max_left _ _) (le_max_left _ _)), hhu, fun η hη _hηm => ?_⟩
  refine ⟨max (2 ^ (sr2lnkK L * sr2lnkBp L (max (max N1 N2) 1))) 2,
    (((L.np * sr2lnkesK L : ℕ) : ℝ) + 1) *
      sr2lnkzgC L (max (max N1 N2) 1) η ((sr2LSlack : ℝ) / (8 * sr2lnkK L)), 0,
    le_trans (by norm_num) (le_max_right _ _),
    mul_nonneg (by positivity) (sr2lnkzgC_nonneg _ _ _ _), ?_⟩
  intro lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hpre p hp α hα
  have hNK : 2 ^ (sr2lnkK L * sr2lnkBp L (max (max N1 N2) 1)) ≤ N := le_trans (le_max_left _ _) hN
  have hN1' : (1 : ℝ) ≤ N := by
    have : 1 ≤ N := le_trans (le_trans (by norm_num) (le_max_right _ _)) hN
    exact_mod_cast this
  have hm := sr2lnkzf_moment hk hL (sr2lnkp_caps hk hL (max (max N1 N2) 1)) η N es T hnc hT
    hη.le hNK hpre.dom inst
    (fun j => (Fin.castLE (le_max_left _ _) (π j) : Fin (sr2lnkdNPv L (sr2lnkpN L (max (max N1 N2) 1))
      (max (max N1 N2) 1) (sr2lnkp_caps hk hL (max (max N1 N2) 1)) (sr2lnkziOm T) η N es nP)))
    hpre.size.1 hpre.size.2.2.2.2
    (hN2 _ (le_trans (le_max_right _ _) (le_max_left _ _)) hnc) hp hα
  have hb := sr2lnkzf_budget hk hL hη.le (L := L)
  have hexp : ((sr2fsF (S.st (sr2lnksXs N es)) - L.gain p α (sr2lnksXs N es) : ℚ) : ℝ) +
      2 * (η : ℝ) + sr2lnkzgE L η ((sr2LSlack : ℝ) / (8 * sr2lnkK L)) ≤
      (((sr2fsF (S.st (es.map (srExchRate N))) - L.gain p α (es.map (srExchRate N)) +
        sr2LSlack / 4 + sr2lnkwKeta L * η : ℚ)) : ℝ) := by
    have e : sr2lnksXs N es = es.map (srExchRate N) := rfl
    rw [e]; push_cast; linarith
  have hA : (0 : ℝ) ≤ ((L.np * sr2lnkesK L : ℕ) : ℝ) + 1 := by positivity
  unfold sr2lcPow
  rw [pow_zero, mul_one]
  refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left hm hA) ?_)
  · rw [Rat.cast_mul]
    congr 1
    change ((((L.np * sr2lnkesK L : ℕ) : ℚ) + 1 / ((1 : ℕ) : ℚ) : ℚ) : ℝ) = _
    push_cast; ring
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1' hexp)
      (mul_nonneg hA (sr2lnkzgC_nonneg _ _ _ _))

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: the 64 six-cone prices (W19, `ModSr2PriceFan`)

* `sr2pfCalls_chk` (kernel, ~8 s): each of the 64 calls of `sr2pfCalls` (ModSr2PriceFanData) has
  `IncAxes.Valid` axes and passes `srSixConeCheck` (ModSrPriceFan: 6 cones × the degree-3 `J`
  and degree-16 mass-form Kronecker tests);
* `sr2pfCalls_eq` (kernel, ~6 s): `sr2pfCalls` is exactly the ledger's
  `sr2LSixConeCalls (sr2LLog srCert2)`, in order (compared through the key `sr2pfKey`);
* `sr2pf_ledger_sixCone_priceOK`: `Sr2PriceOK` for every ledger six-cone call, through
  `srSixConeCheck_sound` and the bridge `sr2sk_sixConeOK_done` (ModSr2PriceFanBridge);
* `sr2pf_priceCall_priceOK`, `sr2pf_product_priceOK`: the same, stated on the entries of
  `sr2LPriceCalls` and on the sparse products of `sr2LProducts` whose gate carries a six-cone
  witness (the form W25 consumes).

```
#eval do
  for (a, v, t) in sr2LSixConeCalls (sr2LLog srCert2) do
    IO.println s!"{showQ a.l} {showQ a.w} {showQ a.r} {showQ a.m} {showQ a.d} {showQ a.price} | {v.1} {v.2.1} {v.2.2} | {t.1} {t.2.1} {t.2.2}"
```
with `showQ q = s!"{q.num}/{q.den}"`.

In any case
soundness is proved in Lean (`srSixConeCheck_sound`), so only acceptance depends on this match.
-/

namespace APSPResearch
namespace Modular

/-- Exact `IncAxes.Valid` test. -/
def sr2pfValidB (a : IncAxes) : Bool :=
  decide (0 < a.d) && decide (a.d < min a.r a.m) && decide (a.r ≤ a.l) && decide (a.m ≤ a.w) &&
    decide (a.w ≤ min a.l 1) && decide (max (a.l + a.w) (max (a.l + 1) (a.w + 1)) ≤ a.price)

theorem sr2pfValidB_sound {a : IncAxes} (h : sr2pfValidB a = true) : a.Valid := by
  simp only [sr2pfValidB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- The six-cone check of one call. -/
def sr2pfCheck (c : Sr2pfCall) : Bool :=
  srSixConeCheck c.1 (srVec3 c.2.1.1 c.2.1.2.1 c.2.1.2.2) (srVec3 c.2.2.1 c.2.2.2.1 c.2.2.2.2)

/-- **All 64 six-cone calls pass** (valid axes and the six-cone test), by kernel evaluation. -/
theorem sr2pfCalls_chk : sr2pfCalls.all (fun c => sr2pfValidB c.1 && sr2pfCheck c) = true := by
  decide +kernel

theorem sr2pfCalls_valid_priceTestOK : ∀ c ∈ sr2pfCalls, c.1.Valid ∧ PriceTestOK c.1 := by
  intro c hc
  have h := List.all_eq_true.mp sr2pfCalls_chk c hc
  simp only [Bool.and_eq_true] at h
  exact ⟨sr2pfValidB_sound h.1, srSixConeCheck_sound _ _ _ h.2⟩

/-- Comparison key of a call (`IncAxes` has no `DecidableEq`). -/
def sr2pfKey (c : Sr2pfCall) : List ℚ :=
  [c.1.l, c.1.w, c.1.r, c.1.m, c.1.d, c.1.price, (c.2.1.1 : ℚ), (c.2.1.2.1 : ℚ), (c.2.1.2.2 : ℚ),
   (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ)]

theorem sr2pfKey_axes {c c' : Sr2pfCall} (h : sr2pfKey c = sr2pfKey c') : c.1 = c'.1 := by
  obtain ⟨⟨l, w, r, m, d, p⟩, _, _⟩ := c
  obtain ⟨⟨l', w', r', m', d', p'⟩, _, _⟩ := c'
  simp only [sr2pfKey, List.cons.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := h
  rfl

/-- **The data is the ledger's six-cone call list** (kernel replay of the ledger products). -/
theorem sr2pfCalls_eq :
    (sr2LSixConeCalls (sr2LLog srCert2)).map sr2pfKey = sr2pfCalls.map sr2pfKey := by
  decide +kernel

/-- Every six-cone call of the ledger has valid axes passing the price test (B.5). -/
theorem sr2pf_ledger_sixCone_priceTestOK :
    ∀ c ∈ sr2LSixConeCalls (sr2LLog srCert2), c.1.Valid ∧ PriceTestOK c.1 := by
  intro c hc
  have hk : sr2pfKey c ∈ sr2pfCalls.map sr2pfKey := sr2pfCalls_eq ▸ List.mem_map_of_mem hc
  obtain ⟨c', hc', hkey⟩ := List.mem_map.mp hk
  rw [← sr2pfKey_axes hkey]
  exact sr2pfCalls_valid_priceTestOK c' hc'

/-- **W19: every six-cone call of the ledger is rank-certified.** -/
theorem sr2pf_ledger_sixCone_priceOK :
    ∀ c ∈ sr2LSixConeCalls (sr2LLog srCert2), SharedRows.Sr2PriceOK c.1 := by
  intro c hc
  obtain ⟨hv, hok⟩ := sr2pf_ledger_sixCone_priceTestOK c hc
  exact SharedRows.sr2sk_sixConeOK_done c.1 hv hok

/-- The same on the ledger's price calls `(axes, witness)` with a six-cone witness. -/
theorem sr2pf_priceCall_priceOK :
    ∀ c ∈ sr2LPriceCalls (sr2LLog srCert2), ∀ v t, c.2 = .sixCone v t →
      SharedRows.Sr2PriceOK c.1 := by
  rintro ⟨a, f⟩ hc v t hf
  simp only at hf
  subst hf
  apply sr2pf_ledger_sixCone_priceOK (a, v, t)
  unfold sr2LSixConeCalls
  exact List.mem_filterMap.mpr ⟨(a, .sixCone v t), hc, rfl⟩

/-- The same on the ledger's products: a sparse product (not passing the dense test) whose gate
carries a six-cone witness has rank-certified axes `p.axes g`. -/
theorem sr2pf_product_priceOK :
    ∀ p ∈ sr2LProducts (sr2LLog srCert2), p.isDense = false → ∀ g, p.gate = some g →
      ∀ v t, g.fan = .sixCone v t → SharedRows.Sr2PriceOK (p.axes g) := by
  intro p hp hd g hg v t hf
  apply sr2pf_priceCall_priceOK (p.axes g, g.fan) _ v t hf
  unfold sr2LPriceCalls
  exact List.mem_filterMap.mpr ⟨p, hp, by simp [hd, hg]⟩

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: the cap bridge hypothesis (W23 statement, `ModSr2CapBridgeStub`)

The seven cap/edges(+radial) priced sparse gates of the certificate (`Sr2Fan.capPrimary` and
`Sr2Fan.capAnchor fam side` for the six turn-family anchors `(1,0) (1,1) (2,0) (2,1) (3,0) (4,1)`)
are rank-certified only once W23 (`ModSr2CapBridge`, after W20/W21/W24) is proved. Until then
consumers take it as the explicit hypothesis `Sr2CapBridgeOK`, which has the shape of the
six-cone result `sr2pf_product_priceOK` (ModSr2PriceFan).

* `Sr2CapBridgeOK` : every sparse certificate product whose gate witness is a cap tree has
  `Sr2PriceOK` axes (**the W23 deliverable**).
* `sr2cb_cert_priceOK` : with it, **every** sparse product of the certificate log is
  rank-certified (six-cone fans by W19, cap fans by the bridge, `absent` is impossible by the
  ledger's `.missingPrice` requirement).
* `sr2cb_infix_priceOK` : the same for the products of any sub-log `log <:+: sr2LLog srCert2`
  (the form that discharges the per-block gate field `Sr2laGateOK` of `Sr2LaySpecOK`).
-/

namespace APSPResearch.Modular.SharedRows

/-- **W23 (statement).** Every sparse product of the certificate log whose gate carries an
angular cap/edges witness (`capPrimary`, `capAnchor fam side`) has rank-certified axes. -/
def Sr2CapBridgeOK : Prop :=
  ∀ p ∈ sr2LProducts (sr2LLog srCert2), p.isDense = false → ∀ g, p.gate = some g →
    g.fan.isCap = true → Sr2PriceOK (p.axes g)

/-- With the cap bridge, every sparse product of the certificate is rank-certified. -/
theorem sr2cb_cert_priceOK (hcap : Sr2CapBridgeOK) :
    ∀ p ∈ sr2LProducts (sr2LLog srCert2), p.isDense = false → ∀ g, p.gate = some g →
      Sr2PriceOK (p.axes g) := by
  intro p hp hd g hg
  cases hf : g.fan with
  | sixCone v t => exact sr2pf_product_priceOK p hp hd g hg v t hf
  | capPrimary => exact hcap p hp hd g hg (by simp [hf, Sr2Fan.isCap])
  | capAnchor fam side => exact hcap p hp hd g hg (by simp [hf, Sr2Fan.isCap])
  | absent =>
    obtain ⟨g', hg', _, hfa, _⟩ := (sr2LS_cert_products p hp).sparse sr2LSlack_pos hd
    rw [hg] at hg'
    cases hg'
    exact absurd hf hfa

/-- Products of a sub-log are products of the log. -/
theorem sr2cb_products_infix {l l' : List Sr2Entry} (hi : l <:+: l') {p : Sr2ProductRec}
    (hp : p ∈ sr2LProducts l) : p ∈ sr2LProducts l' := by
  unfold sr2LProducts at hp ⊢
  obtain ⟨e, he, hep⟩ := List.mem_filterMap.1 hp
  exact List.mem_filterMap.2 ⟨e, hi.subset he, hep⟩

/-- With the cap bridge, every sparse product of a sub-log of the certificate log is
rank-certified (discharges `Sr2laGateOK b` when the block's log is a sub-log). -/
theorem sr2cb_infix_priceOK (hcap : Sr2CapBridgeOK) {log : List Sr2Entry}
    (hi : log <:+: sr2LLog srCert2) :
    ∀ p ∈ sr2LProducts log, p.isDense = false → ∀ g, p.gate = some g →
      Sr2PriceOK (p.axes g) :=
  fun p hp => sr2cb_cert_priceOK hcap p (sr2cb_products_infix hi hp)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
It is proved as `sr2cb_bridge_done` by the cap
composition (ModSr2CapSound2*).
-/

namespace APSPResearch.Modular.SharedRows

set_option linter.unusedVariables false in
def sr2cb_bridge.stmt (_ : Sr2CapBridgeOK) :
    Prop := True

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
# Shared-rows 2.8532298: certificate logs of the high families (`ModSr2FamTreeHighCert`)

The blocks of the high family trees (families 5–6, concise §7 "Last two families") are pieces of
the certificate log. This file shows that every such piece passes, and that its sparse gates are
priced given the cap bridge:

* `Sr2fthSub l`: `l` is an infix of an anchor log of the certificate. Such an `l` passes
  (`Sr2fthSub.ok`) and is a sub-log of `sr2LLog srCert2` (`Sr2fthSub.cert`), so its gates are
  priced (`sr2fth_gate_of_sub`, via `sr2cb_infix_priceOK`);
* `Sr2fthGrid`: one grid of a high anchor, i.e. the arguments of `sr2LGridLog`, with its rows,
  slopes, intercepts, lines and vertex goals. It provides the vertex blocks `vblk i` (visible or
  menu) and the two terminal blocks `tblk right`;
* `sr2fth_grid_vblk_sub` / `sr2fth_grid_tblk_sub`: the block logs are infixes of the grid log;
* `sr2fth_highLog_sub`: the nested log of a high anchor is a certificate piece, and so are its
  grids (`sr2fth_outside_infix`, `sr2fth_inside_infix`).
-/

namespace APSPResearch.Modular.SharedRows

/-! ## Sub-logs of the certificate -/

theorem sr2fth_il {α : Type*} {l m : List α} (n : List α) (h : l <:+: m) : l <:+: m ++ n :=
  h.trans (List.prefix_append _ _).isInfix

theorem sr2fth_ir {α : Type*} {l m : List α} (n : List α) (h : l <:+: m) : l <:+: n ++ m :=
  h.trans (List.suffix_append _ _).isInfix

/-- Close `l <:+: a ++ b ++ …` when `l` is one of the appended pieces. -/
macro "sr2fth_infix" : tactic =>
  `(tactic| solve_by_elim (maxDepth := 24) only [List.infix_refl, sr2fth_il, sr2fth_ir])

theorem sr2fth_fam_mem (f : Fin 6) : srCert2Fam f ∈ srCert2.families := by
  unfold srCert2Fam
  have h : f.val < srCert2.families.length := by rw [srCert2_families_length]; exact f.isLt
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

theorem sr2fth_famLog_infix (C : SrCert2) :
    ∀ (fams : List Sr2Family) (lo : ℚ) (fam : Sr2Family), fam ∈ fams →
      ∃ lo', sr2LFamilyLog C lo' fam <:+: sr2LFamiliesLog C lo fams
  | [], _, _, h => absurd h List.not_mem_nil
  | f :: rest, lo, fam, h => by
    simp only [sr2LFamiliesLog]
    rcases List.mem_cons.1 h with rfl | h'
    · exact ⟨lo, (List.prefix_append _ _).isInfix⟩
    · obtain ⟨lo', hl⟩ := sr2fth_famLog_infix C rest f.stop fam h'
      exact ⟨lo', hl.trans (List.suffix_append _ _).isInfix⟩

theorem sr2fth_anchorLog_infix (f : Fin 6) (side : Bool) :
    sr2LAnchorLog srCert2 (srCert2Fam f).kind side <:+: sr2LLog srCert2 := by
  obtain ⟨lo', hl⟩ := sr2fth_famLog_infix srCert2 srCert2.families srCert2.start (srCert2Fam f)
    (sr2fth_fam_mem f)
  have h1 : sr2LAnchorLog srCert2 (srCert2Fam f).kind side <:+: sr2LFamilyLog srCert2 lo'
      (srCert2Fam f) := by
    unfold sr2LFamilyLog
    cases side
    · exact ((List.prefix_append _ _).trans (List.prefix_append _ _)).isInfix
    · exact List.infix_append _ _ _
  exact h1.trans (hl.trans (List.infix_append _ _ _))

/-- `l` is a piece of an anchor log of the certificate. -/
def Sr2fthSub (l : List Sr2Entry) : Prop :=
  ∃ (f : Fin 6) (side : Bool), l <:+: sr2LAnchorLog srCert2 (srCert2Fam f).kind side

theorem Sr2fthSub.trans {l l' : List Sr2Entry} (h : l <:+: l') (h' : Sr2fthSub l') :
    Sr2fthSub l := by
  obtain ⟨f, side, hf⟩ := h'
  exact ⟨f, side, h.trans hf⟩

theorem Sr2fthSub.ok {l : List Sr2Entry} (h : Sr2fthSub l) : Sr2LOk sr2LSlack sr2LBillCap l := by
  obtain ⟨f, side, hf⟩ := h
  have ⟨h0, h1⟩ := srCert2_anchors_ok _ (sr2fth_fam_mem f)
  have hall : Sr2LOk sr2LSlack sr2LBillCap (sr2LAnchorLog srCert2 (srCert2Fam f).kind side) := by
    cases side
    · exact sr2LOk_iff_all.2 h0
    · exact sr2LOk_iff_all.2 h1
  exact fun e he => hall e (hf.subset he)

theorem Sr2fthSub.cert {l : List Sr2Entry} (h : Sr2fthSub l) : l <:+: sr2LLog srCert2 := by
  obtain ⟨f, side, hf⟩ := h
  exact hf.trans (sr2fth_anchorLog_infix f side)

/-- Gates of a block whose log is a certificate piece are priced (given the cap bridge). -/
theorem sr2fth_gate_of_sub (hcap : Sr2CapBridgeOK) {b : Sr2Block}
    (h : Sr2fthSub (sr2stBlockLog b)) : Sr2laGateOK b :=
  sr2cb_infix_priceOK hcap h.cert

/-! ## Grids -/

/-- One grid of a high anchor: the arguments of `sr2LGridLog`. -/
structure Sr2fthGrid where
  s : Sr2Lists
  w : ℚ
  d : ℚ
  br : Sr2Branch
  k : ℚ
  share : ℚ
  cut : ℚ
  pen : ℚ
  score : Sr2Score

/-- Default vertex. -/
def sr2fthV0 : Sr2Vertex := ⟨⟨0, 0, 0, 0, none, none⟩, 0, 0⟩

namespace Sr2fthGrid

variable (G : Sr2fthGrid)

def log : List Sr2Entry := sr2LGridLog G.s G.w G.d G.br G.k G.share G.cut G.pen G.score
def top : ℚ := (G.w + G.s.X + G.share) / 2
def rows : List Sr2Vertex := sr2LGridRows G.br G.top
def slopes : List ℚ := G.rows.dropLast.map (·.t)
def icpt : List ℚ := G.slopes.map fun u => G.d + G.pen - G.score.eval u + sr2Eps
def lines : List (ℚ × ℚ) := List.zip G.icpt G.slopes
/-- Vertex `i`. -/
def vtx (i : ℕ) : Sr2Vertex := G.rows.getD i sr2fthV0
/-- Goal at vertex `i`: the larger of the incident lines. -/
def goal (i : ℕ) : ℚ :=
  sr2LGridGoal (G.vtx i).g (if i = 0 then none else G.lines[i - 1]?) G.lines[i]?
/-- The vertex state `s.child k 0 g false share cut` at grid point `g`. -/
def vst (g : ℚ) : Sr2Lists := G.s.child G.k 0 g false G.share G.cut
/-- The vertex block `i` (visible, or menu with a projection). -/
def vblk (i : ℕ) : Sr2Block :=
  ⟨G.vst (G.vtx i).g, G.w, G.w, G.goal i, .visible (G.vtx i).word (some G.br.ell)⟩
/-- The capped terminal state `s.child bound 0 0 false share cut`. -/
def s0 : Sr2Lists := G.s.child G.br.bound 0 0 false G.share G.cut
/-- The terminal block at the left (`g = s0.G`) or right (`g = w`) end. -/
def tblk (right : Bool) : Sr2Block :=
  ⟨G.s0.child 0 0 (if right then G.w else G.s0.G), G.w, G.w,
    (G.w + (if right then G.w else G.s0.G)) / 2 - G.br.ell,
    .terminal G.s0 G.br.ell G.br.terminal right⟩

end Sr2fthGrid

/-- The vertex logs of `sr2LGridRowsLog`, indexed: at index `i` the previous line is
`lines[i-1]` (or `prev` at `i = 0`) and the current line is `lines[i]`. -/
theorem sr2fth_rowsLog_infix (s : Sr2Lists) (w k share cut ell cap : ℚ) :
    ∀ (prev : Option (ℚ × ℚ)) (vs : List Sr2Vertex) (lines : List (ℚ × ℚ)) (i : ℕ)
      (hi : i < vs.length),
      (sr2LVisibleLog (s.child k 0 vs[i].g false share cut) w w
          (sr2LGridGoal vs[i].g (if i = 0 then prev else lines[i - 1]?) lines[i]?)
          vs[i].word (some ell) ++
        [.guard .ordinaryWire (cap - k - vs[i].word.k), .note .highKnots]) <:+:
      sr2LGridRowsLog s w k share cut ell cap prev vs lines
  | _, [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | prev, v :: vs, lines, 0, _ => by
    simp only [sr2LGridRowsLog, List.getElem_cons_zero, ite_true, List.head?_eq_getElem?]
    exact (List.prefix_append _ _).isInfix
  | prev, v :: vs, lines, i + 1, hi => by
    have hi' : i < vs.length := by simpa using hi
    have h := sr2fth_rowsLog_infix s w k share cut ell cap lines.head? vs lines.tail i hi'
    simp only [sr2LGridRowsLog]
    refine List.IsInfix.trans ?_ ((List.suffix_append _ _).isInfix)
    simp only [List.getElem_cons_succ, Nat.add_sub_cancel, Nat.add_one_ne_zero, ite_false]
    convert h using 4
    · rcases i with _ | i
      · simp [List.head?_eq_getElem?]
      · simp [List.getElem?_tail]
    · simp [List.getElem?_tail]

theorem sr2fth_grid_rows_infix (G : Sr2fthGrid) :
    sr2LGridRowsLog G.s G.w G.k G.share G.cut G.br.ell G.br.bound none G.rows G.lines <:+:
      G.log := by
  unfold Sr2fthGrid.log sr2LGridLog
  exact (List.suffix_append _ _).isInfix

theorem sr2fth_grid_finish_infix (G : Sr2fthGrid) :
    sr2LFinishLog G.s0 G.w G.br.ell G.br.terminal <:+: G.log := by
  unfold Sr2fthGrid.log sr2LGridLog Sr2fthGrid.s0
  sr2fth_infix

/-- The vertex block logs (and the ordinary-wire guard) are infixes of the grid log. -/
theorem sr2fth_grid_vblk_infix (G : Sr2fthGrid) (i : ℕ) (hi : i < G.rows.length) :
    (sr2stBlockLog (G.vblk i) ++
      [.guard .ordinaryWire (G.br.bound - G.k - (G.vtx i).word.k), .note .highKnots]) <:+:
      G.log := by
  have h := sr2fth_rowsLog_infix G.s G.w G.k G.share G.cut G.br.ell G.br.bound none G.rows
    G.lines i hi
  have hv : G.vtx i = G.rows[i] := by
    simp [Sr2fthGrid.vtx, List.getElem?_eq_getElem hi]
  refine List.IsInfix.trans ?_ ((h.trans (sr2fth_grid_rows_infix G)))
  simp only [sr2stBlockLog, Sr2fthGrid.vblk, Sr2fthGrid.goal, Sr2fthGrid.vst, hv]
  rcases i with _ | i <;> simp

theorem sr2fth_grid_vblk_sub {G : Sr2fthGrid} (hG : Sr2fthSub G.log) (i : ℕ)
    (hi : i < G.rows.length) : Sr2fthSub (sr2stBlockLog (G.vblk i)) :=
  Sr2fthSub.trans ((List.prefix_append _ _).isInfix.trans (sr2fth_grid_vblk_infix G i hi)) hG

theorem sr2fth_grid_wire {G : Sr2fthGrid} (hG : Sr2fthSub G.log) (i : ℕ)
    (hi : i < G.rows.length) : sr2LSlack ≤ G.br.bound - G.k - (G.vtx i).word.k := by
  have h := (Sr2fthSub.trans (sr2fth_grid_vblk_infix G i hi) hG).ok
  exact h.guard (tag := .ordinaryWire) (by simp)

theorem sr2fth_grid_vblk_ok {G : Sr2fthGrid} (hG : Sr2fthSub G.log) (i : ℕ)
    (hi : i < G.rows.length) : Sr2BlockOK (G.vblk i) :=
  (sr2fth_grid_vblk_sub hG i hi).ok

theorem sr2fth_grid_tblk_sub {G : Sr2fthGrid} (hG : Sr2fthSub G.log) (right : Bool) :
    Sr2fthSub (sr2stBlockLog (G.tblk right)) :=
  Sr2fthSub.trans (sr2fth_grid_finish_infix G) hG

theorem sr2fth_grid_tblk_ok {G : Sr2fthGrid} (hG : Sr2fthSub G.log)
    (hf : G.br.terminal = .formula) (right : Bool) : Sr2BlockOK (G.tblk right) :=
  ⟨hf, rfl, rfl, rfl, (sr2fth_grid_tblk_sub hG right).ok⟩

/-- The grid soundness record of a certificate grid. -/
theorem sr2fth_grid_sound {G : Sr2fthGrid} (hG : Sr2fthSub G.log) :
    Sr2GridOK sr2LSlack sr2LBillCap G.s G.w G.d G.br G.k G.share G.cut G.pen G.score :=
  sr2LS_grid_sound sr2LSlack_pos hG.ok

/-! ## High anchors -/

/-- The inside grid of a grouped anchor. -/
def sr2fthInside (row : Sr2HighAnchor) (br : Sr2Branch) : Sr2fthGrid :=
  ⟨srCert2.anchorState row.x, row.w, row.d, br, row.k, 0, 0, row.h,
    row.insideScore (srCert2.anchorState row.x)⟩

/-- The outside grid of a high anchor. -/
def sr2fthOutside (row : Sr2HighAnchor) : Sr2fthGrid :=
  ⟨srCert2.anchorState row.x, row.w, row.d, row.outside, row.k, row.h, row.S, row.k,
    row.outsideScore (srCert2.anchorState row.x)⟩

/-- The nested log of a high anchor. -/
def sr2fthHighLog (row : Sr2HighAnchor) (grouped : Bool) : List Sr2Entry :=
  sr2LHighLog (srCert2.p / srCert2.c) (srCert2.anchorState row.x) row grouped

theorem sr2fth_highLog_sub {f : Fin 6} {a0 a1 : Sr2HighAnchor} {grouped : Bool}
    (hk : (srCert2Fam f).kind = if grouped then .grouped a0 a1 else .individual a0 a1) :
    ∀ row ∈ [a0, a1], Sr2fthSub (sr2fthHighLog row grouped) := by
  intro row hrow
  have key : ∀ side : Bool, sr2LAnchorLog srCert2 (srCert2Fam f).kind side =
      sr2LHighAnchorLog srCert2 grouped (if side then a1 else a0) := by
    intro side; rw [hk]; cases grouped <;> rfl
  rcases List.mem_cons.1 hrow with rfl | h
  · refine ⟨f, false, ?_⟩
    rw [key]; exact (List.suffix_append _ _).isInfix
  · rcases List.mem_singleton.1 h with rfl
    refine ⟨f, true, ?_⟩
    rw [key]; exact (List.suffix_append _ _).isInfix

theorem sr2fth_outside_infix (row : Sr2HighAnchor) (grouped : Bool) :
    (sr2fthOutside row).log <:+: sr2fthHighLog row grouped := by
  unfold sr2fthHighLog sr2LHighLog Sr2fthGrid.log sr2fthOutside
  rcases hc : row.chunks with ⟨oi, of, yi, yf⟩
  exact (List.suffix_append _ _).isInfix

theorem sr2fth_inside_infix (row : Sr2HighAnchor) (br : Sr2Branch) (hin : row.inside = some br) :
    (sr2fthInside row br).log <:+: sr2fthHighLog row true := by
  unfold sr2fthHighLog sr2LHighLog Sr2fthGrid.log sr2fthInside
  rcases hc : row.chunks with ⟨oi, of, yi, yf⟩
  simp only [ite_true, hin]
  sr2fth_infix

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
# Shared-rows 2.8532298: n-ary mixtures for the family trees (`ModSr2FamTreeMix`)

Generic algebra for the schedule trees of `sr2fs_tree_fam1..6` (concise §7 "One rule for
interpolation"):

* convex weights `Sr2ftConvex`, and the mixture inequalities `sr2ft_mix_le/ge/lt`;
* the n-ary mixture of list states `sr2ftMixL`. The child map (3) commutes with it
  (`sr2ft_child_mix`), and so do the anchor states (`sr2ft_anchorState_mix`);
* the n-ary setup estimate `sr2ft_stateInv_mix`;
* the generic node family of a layout `sr2ftSpec dom L`, with state `L.st`, order the mixed order
  and saving the mixed saving. `sr2ft_laySpecOK` proves `Sr2LaySpecOK` from per-block facts and
  convex weights on `dom`. `sr2ft_setup` proves the step setup from per-block setup estimates, and
  `sr2ft_ret` proves the return (6) from per-block returns.
-/

/-!
- this file: n-ary mixture algebra. `Sr2ftConvex`, `sr2ft_mix_le/ge/lt`, `sr2ftMixL`,
  `sr2ft_child_mix`, `sr2ft_anchorState_mix`, `sr2ft_stateInv_mix`. Generic node family of a
  layout `sr2ftSpec dom L` with `sr2ft_laySpecOK` (from `Sr2ftBlocksOK` + convex weights),
  `sr2ft_setup(_of)`, `sr2ft_ret_of`.
- ModSr2FamTreeSegLog: raw passing segment logs of both anchors of every turn family
  (`sr2ft_cert_turn_segs_raw`), for `Sr2BlockOK` of segment blocks (item 1 below).
- ModSr2FamTreeTurnRoot: root step data of a turn family f < 4 (all but route/RAM):
  `sr2ftTurnRootL` (2 affine anchor blocks, weights (1−T, T)), `sr2ft_turnRoot_laySpecOK`,
  `sr2ft_turnRoot_setup`, `sr2ft_turnRoot_ret` (intercepts `sr2ftTurnRootB`), and
  `sr2ft_turnFam_of` (facts from the certificate, given 0 ≤ aff.t and the two anchor gates).

Remaining, in order:
1. Turn segment kids: one node family per (family, segment). Params [e, σ] with x = e/L and
   g = σ/L. Four blocks (anchor j × endpoint l/r) with weights λ_j(x)·(1−q), λ_j(x)·q, where
   q = (g − l(x))/(r(x) − l(x)) and l, r are the mixed knots. Saving = mixed fee ≥ b_p + u_p g
   (`sr2LS_turnFee_ge` per corner). Block logs: Sr2BlockOK needs the raw `Sr2LOk` of the
   segment words. Re-extract them from `srCert2_anchors_ok` through `sr2LSegsLog` (the soundness
   API only exports the unpacked `Sr2SegOK`). The fixed block needs inner `⟨17,0,(0,0)⟩`:
   show `sr2LSegmentLog .fixed` ignores `inner`.
2. Turn tail kid: a direct leaf at the UNSWAPPED child (G = g). Params es ++ [Σσ];
   w := parent order (exactly S.w xs: RouteOK disjunct 1). d := max_p(b_p + u_p g) + pads ≤ g,
   from `Sr2TurnAnchorOK.tail_ge`. The common slope u_p makes the mixed line cross g below the
   mixed top. PADDING IS NEEDED: at fam1 x = 0, g ≤ 1 − x − t reaches above A = 1 − ν and
   B = 1 + J − y. Raise A, X by (g − A)^+ and B by (g − B)^+; this is paid from the slack (1−u)g − b.
3. Level 2 and below, per segment kind:
   - masked: affine, 4 blocks, inner powers → terminal-last (visible, 8 blocks, line
     2(1−a)b + a g') below 2b, direct above (`sr2LS_masked_cover`);
   - visible: menu, 4 blocks, loss ℓ → terminal (8 `.terminal` blocks, r = (g'−G)/(w−G)) for
     g' ≤ w, direct above; terminal → direct (req = g'');
   - fixed: fixed, 4 blocks → last kids with params [x, g, σ_0..σ_3]. The spec computes the
     grid-rule g'_i (`sr2LS_grid_fill`) inside lam. 12 blocks (3 words per fixed block).
   - last (fam4): visible → direct.
4. High families (5–6): nested root (2 blocks) → grid-vertex children (menu kind may mix
   visible blocks; approved change (b)) → terminal → direct. Grid terminals must be `.formula`
   (Sr2BlockOK terminal now requires it).
5. Routes: a generic polynomial decision list (guards are integer polynomials in [L] ++ es ++ σs).
   Turn knots give linear guards. Masked 2b_mix(x,g) and the fixed grid give rational ones:
   clear denominators. RAM: nested `ite` on `Cond.lt` of `Expr` polynomials, then stores.
6. Sr2SpecImpl for every node: ⌊log₂N · P(e)/Q(e)⌋ with homogenized integer polynomials, computed
   by binary search with mul only. One generic builder.
7.
8. Arity: m = es length (root 1). Kids append counts.

Pitfalls:
- `Fin.sum_univ_two` does not fire on `Fin L.nb`. Make the layout `@[reducible]` or `show` the
  sum over `Fin 2`.
- After a swap g sits in X, so tails use the unswapped child.
- The route gets L = max 1 (log₂ N) as its first argument (approved fix).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## Convex weights -/

/-- Convex weights on `Fin n`. -/
structure Sr2ftConvex {n : ℕ} (lam : Fin n → ℚ) : Prop where
  nonneg : ∀ j, 0 ≤ lam j
  sum : ∑ j, lam j = 1

theorem sr2ft_mix_const {n : ℕ} {lam : Fin n → ℚ} (h : Sr2ftConvex lam) (c : ℚ) :
    ∑ j, lam j * c = c := by
  rw [← Finset.sum_mul, h.sum, one_mul]

theorem sr2ft_mix_le {n : ℕ} {lam : Fin n → ℚ} (h0 : ∀ j, 0 ≤ lam j) {a b : Fin n → ℚ}
    (hab : ∀ j, a j ≤ b j) : ∑ j, lam j * a j ≤ ∑ j, lam j * b j :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hab j) (h0 j)

theorem sr2ft_mix_ge {n : ℕ} {lam : Fin n → ℚ} (h : Sr2ftConvex lam) {c : ℚ} {a : Fin n → ℚ}
    (ha : ∀ j, c ≤ a j) : c ≤ ∑ j, lam j * a j := by
  have := sr2ft_mix_le h.nonneg (a := fun _ => c) (b := a) ha
  rwa [sr2ft_mix_const h] at this

theorem sr2ft_mix_lt {n : ℕ} {lam : Fin n → ℚ} (h : Sr2ftConvex lam) {a b : Fin n → ℚ}
    (hab : ∀ j, a j < b j) : ∑ j, lam j * a j < ∑ j, lam j * b j := by
  obtain ⟨j, hj⟩ : ∃ j, 0 < lam j := by
    by_contra hc
    push Not at hc
    have : ∑ j, lam j ≤ 0 := Finset.sum_nonpos fun j _ => hc j
    linarith [h.sum]
  have hpos : 0 < ∑ i, lam i * (b i - a i) :=
    lt_of_lt_of_le (mul_pos hj (by linarith [hab j]))
      (Finset.single_le_sum (f := fun i => lam i * (b i - a i))
        (fun i _ => mul_nonneg (h.nonneg i) (by linarith [hab i])) (Finset.mem_univ j))
  have : ∑ i, lam i * (b i - a i) = ∑ i, lam i * b i - ∑ i, lam i * a i := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

theorem sr2ft_mix_sub {n : ℕ} (lam a b : Fin n → ℚ) :
    ∑ j, lam j * (a j - b j) = ∑ j, lam j * a j - ∑ j, lam j * b j := by
  simp only [mul_sub, Finset.sum_sub_distrib]

theorem sr2ft_mix_add {n : ℕ} (lam a b : Fin n → ℚ) :
    ∑ j, lam j * (a j + b j) = ∑ j, lam j * a j + ∑ j, lam j * b j := by
  simp only [mul_add, Finset.sum_add_distrib]

theorem sr2ft_mix_smul {n : ℕ} (lam a : Fin n → ℚ) (c : ℚ) :
    ∑ j, lam j * (c * a j) = c * ∑ j, lam j * a j := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

/-! ## Mixtures of list states -/

/-- The n-ary mixture `Σ λ_j s_j` of list states. -/
def sr2ftMixL {n : ℕ} (lam : Fin n → ℚ) (s : Fin n → Sr2Lists) : Sr2Lists :=
  ⟨∑ j, lam j * (s j).R, ∑ j, lam j * (s j).A, ∑ j, lam j * (s j).B, ∑ j, lam j * (s j).X,
    ∑ j, lam j * (s j).G⟩

/-- The child map (3) is linear: it commutes with mixtures (no convexity needed). -/
theorem sr2ft_child_mix {n : ℕ} (lam : Fin n → ℚ) (s : Fin n → Sr2Lists)
    (so ta g sh cu : Fin n → ℚ) (swap : Bool) :
    (sr2ftMixL lam s).child (∑ j, lam j * so j) (∑ j, lam j * ta j) (∑ j, lam j * g j) swap
        (∑ j, lam j * sh j) (∑ j, lam j * cu j) =
      sr2ftMixL lam fun j => (s j).child (so j) (ta j) (g j) swap (sh j) (cu j) := by
  cases swap <;>
  · simp only [Sr2Lists.child, sr2ftMixL, Bool.false_eq_true, ↓reduceIte, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Anchor states are affine: `anchorState (Σ λ x_j) = Σ λ anchorState x_j`. -/
theorem sr2ft_anchorState_mix {n : ℕ} (C : SrCert2) {lam : Fin n → ℚ} (h : Sr2ftConvex lam)
    (x : Fin n → ℚ) :
    C.anchorState (∑ j, lam j * x j) = sr2ftMixL lam fun j => C.anchorState (x j) := by
  simp only [SrCert2.anchorState, sr2ftMixL, mul_sub, Finset.sum_sub_distrib,
    sr2ft_mix_const h, mul_zero, Finset.sum_const_zero]

/-- **n-ary setup estimate**: a convex mixture of checked states is checked. -/
theorem sr2ft_stateInv_mix {n : ℕ} {σ : ℚ} {lam : Fin n → ℚ} (h : Sr2ftConvex lam)
    {s : Fin n → Sr2Lists} {pa w d k t : Fin n → ℚ}
    (hs : ∀ j, Sr2StateInv σ (s j) (pa j) (w j) (d j) (k j) (t j)) :
    Sr2StateInv σ (sr2ftMixL lam s) (∑ j, lam j * pa j) (∑ j, lam j * w j)
      (∑ j, lam j * d j) (∑ j, lam j * k j) (∑ j, lam j * t j) := by
  have M := sr2ft_mix_const h
  simp only [sr2ftMixL]
  refine ⟨sr2ft_mix_ge h fun j => (hs j).X_nonneg, sr2ft_mix_le h.nonneg fun j => (hs j).X_le,
    sr2ft_mix_le h.nonneg fun j => (hs j).w_le,
    sr2ft_mix_ge h fun j => (hs j).G_nonneg, sr2ft_mix_lt h fun j => (hs j).G_lt, ?_,
    sr2ft_mix_ge h fun j => (hs j).k_pos,
    sr2ft_mix_ge h fun j => (hs j).d_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := sr2ft_mix_ge h (a := fun j => w j - d j - k j) fun j => (hs j).dk
    simpa only [sr2ft_mix_sub] using this
  · have := sr2ft_mix_ge h (a := fun j => 1 / 3 - w j) fun j => (hs j).w_lt
    simpa only [sr2ft_mix_sub, M] using this
  · have := sr2ft_mix_ge h (a := fun j => (s j).A - 3 / 4) fun j => (hs j).A_gt
    simpa only [sr2ft_mix_sub, M] using this
  · have := sr2ft_mix_ge h (a := fun j => (s j).B - 3 / 4) fun j => (hs j).B_gt
    simpa only [sr2ft_mix_sub, M] using this
  · have := sr2ft_mix_ge h (a := fun j => (s j).R + (s j).G - t j - 2 / 3) fun j => (hs j).RG
    simpa only [sr2ft_mix_sub, sr2ft_mix_add, M] using this
  · have := sr2ft_mix_ge h (a := fun j => (s j).R + (s j).X + (s j).G - 9 / 10) fun j => (hs j).RXG
    simpa only [sr2ft_mix_sub, sr2ft_mix_add, M] using this
  · have := sr2ft_mix_ge h (a := fun j => (s j).A + (s j).G - 9 / 10) fun j => (hs j).AG
    simpa only [sr2ft_mix_sub, sr2ft_mix_add, M] using this
  · have := sr2ft_mix_ge h (a := fun j => (s j).B + (s j).X - 9 / 10) fun j => (hs j).BX
    simpa only [sr2ft_mix_sub, sr2ft_mix_add, M] using this

/-! ## The node family of a layout -/

theorem sr2ft_lay_st (L : Sr2LaySpec) (xs : List ℚ) :
    L.st xs = sr2ftMixL (L.lam xs) fun j => (L.blk j).s := rfl

/-- The generic node family of a layout `L` on the parameter range `dom`: the mixed state, the
mixed order and the mixed saving. -/
def sr2ftSpec (dom : List ℚ → Prop) (L : Sr2LaySpec) : Sr2NodeSpec where
  dom := dom
  st := L.st
  w := fun xs => L.mix xs fun j => (L.blk j).w
  d := fun xs => L.mix xs fun j => (L.blk j).d

/-- Per-block facts of a layout (independent of the parameters). -/
structure Sr2ftBlocksOK (L : Sr2LaySpec) : Prop where
  nb_pos : 0 < L.nb
  kind : ∀ j, (L.blk j).lrec.kind = L.kind ∨
    (L.kind = .menu ∧ (L.blk j).lrec.kind = .visible)
  blk : ∀ j, Sr2BlockOK (L.blk j)
  gate : ∀ j, Sr2laGateOK (L.blk j)
  np : ∀ j, (sr2stBlockPops (L.blk j)).length = L.np
  na : ∀ j, ∀ p < L.np, ∀ α < L.na p, L.sel p α j < (L.pop j p).alts.length
  /-- The crossing check of `Sr2LaySpecOK.cross` (decidable on block records). -/
  cross : ∀ j, (L.blk j).s.G + sr2stCrossCap (L.blk j) + sr2LSlack ≤ (L.blk j).s.A

/-- `Sr2LaySpecOK` of the generic node family. -/
theorem sr2ft_laySpecOK {dom : List ℚ → Prop} {L : Sr2LaySpec} (hB : Sr2ftBlocksOK L)
    (hc : ∀ xs, dom xs → Sr2ftConvex (L.lam xs)) : Sr2LaySpecOK (sr2ftSpec dom L) L :=
  ⟨hB.nb_pos, hB.kind, hB.blk, hB.gate, hB.np, hB.na, fun xs h => (hc xs h).nonneg,
    fun xs h => (hc xs h).sum, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => le_rfl, hB.cross⟩

/-- The step setup of a mixture from per-block setup estimates (parent and tag may differ by
block; the tags must be nonnegative). -/
theorem sr2ft_setup_of {S : Sr2NodeSpec} {L : Sr2LaySpec}
    (hc : ∀ xs, S.dom xs → Sr2ftConvex (L.lam xs))
    (hst : ∀ xs, S.dom xs → S.st xs = L.st xs)
    (hw : ∀ xs, S.dom xs → S.w xs = L.mix xs fun j => (L.blk j).w)
    (hd : ∀ xs, S.dom xs → S.d xs = L.mix xs fun j => (L.blk j).d)
    (hb : ∀ j, ∃ pa t : ℚ, 0 ≤ t ∧ Sr2StateInv sr2LSlack (L.blk j).s pa (L.blk j).w (L.blk j).d
      (sr2stBlockK (L.blk j)) t) : Sr2StepSetup S L := by
  intro xs hx
  choose pa t ht hinv using hb
  have hc' := hc xs hx
  refine ⟨∑ j, L.lam xs j * pa j, ∑ j, L.lam xs j * t j,
    Finset.sum_nonneg fun j _ => mul_nonneg (hc'.nonneg j) (ht j), ?_⟩
  rw [hst xs hx, hw xs hx, hd xs hx]
  exact sr2ft_stateInv_mix hc' hinv

theorem sr2ft_setup {dom : List ℚ → Prop} {L : Sr2LaySpec}
    (hc : ∀ xs, dom xs → Sr2ftConvex (L.lam xs))
    (hb : ∀ j, ∃ pa t : ℚ, 0 ≤ t ∧ Sr2StateInv sr2LSlack (L.blk j).s pa (L.blk j).w (L.blk j).d
      (sr2stBlockK (L.blk j)) t) : Sr2StepSetup (sr2ftSpec dom L) L :=
  sr2ft_setup_of hc (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hb

/-- The return (6) of a mixture: with intercepts `b p α xs = Σ λ_j bb_j p α`, the per-block
returns `d_j + 3σ/4 ≤ bb_j p α + gain_j p α` mix (`σ = sr2LSlack`, `Sr2StepData.hret`). -/
theorem sr2ft_ret_of {S : Sr2NodeSpec} {L : Sr2LaySpec}
    (hc : ∀ xs, S.dom xs → Sr2ftConvex (L.lam xs))
    (hd : ∀ xs, S.dom xs → S.d xs = L.mix xs fun j => (L.blk j).d)
    (bb : Fin L.nb → ℕ → ℕ → ℚ)
    (hb : ∀ j, ∀ p < L.np, ∀ α < L.na p,
      (L.blk j).d + 3 * sr2LSlack / 4 ≤ bb j p α + (L.alt j p α).gain) :
    ∀ xs, S.dom xs → ∀ p < L.np, ∀ α < L.na p,
      S.d xs + 3 * sr2LSlack / 4 ≤ L.mix xs (fun j => bb j p α) + L.gain p α xs := by
  intro xs hx p hp α hα
  rw [hd xs hx]
  simp only [Sr2LaySpec.gain, Sr2LaySpec.mix, ← sr2ft_mix_add]
  rw [← sr2ft_mix_const (hc xs hx) (3 * sr2LSlack / 4), ← sr2ft_mix_add]
  exact sr2ft_mix_le (hc xs hx).nonneg fun j => hb j p hp α hα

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
# Shared-rows 2.8532298: the terminal level of the high families (`ModSr2FamTreeHighTerm`)

A population of a high family (families 5–6, concise §7 "Last two families") has one grid per
anchor. `Sr2fthPair` packages the two grids with the anchor exchanges `x0 < x1`. The interpolation
weights are `λ(x) = (1 − T, T)`, with `T = (x − x0)/(x1 − x0)`.

**Terminal node** `termSpec P` (concise §7 "Terminal products"). Its parameters are `[x, g]`, with
`0 ≤ g ≤ w`. It has four `.terminal` blocks: anchor `j` × endpoint left (`g = 0`) / right (`g = w`).
The weights are `λ_j (1 − g/w)` and `λ_j g/w`. The state is the mixed capped terminal state
`(R − g, B − bound − D, A + r, g, X + r)`. The order is `w`, and the saving is
`(w + g)/2 − ℓ` (`sr2fth_term_d`). This file proves the following:
* `sr2fth_term_laySpecOK`: the layout spec;
* `sr2fth_term_setup`: the setup;
* `sr2fth_term_ret`: the return (6), with intercept `b = G` (`termB`);
* `sr2fth_termLeaf_direct`, `sr2fth_term_route`: the direct leaf below it (state = the
  unswapped child, saving `G + Σσ/L`), and the route conditions to it.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## Pairs of grids -/

/-- The two grids (one per anchor) of a high-family population. -/
structure Sr2fthPair where
  G : Fin 2 → Sr2fthGrid
  x0 : ℚ
  x1 : ℚ

namespace Sr2fthPair

variable (P : Sr2fthPair)

/-- Interpolation proportion. -/
def T (x : ℚ) : ℚ := (x - P.x0) / (P.x1 - P.x0)
/-- Anchor weights `(1 − T, T)`. -/
def lam (x : ℚ) : Fin 2 → ℚ := ![1 - P.T x, P.T x]
/-- Common order. -/
def w : ℚ := (P.G 0).w
/-- Common loss. -/
def ell : ℚ := (P.G 0).br.ell

end Sr2fthPair

/-- Facts about a pair of certificate grids. -/
structure Sr2fthPairOK (P : Sr2fthPair) : Prop where
  lt : P.x0 < P.x1
  sub : ∀ j, Sr2fthSub (P.G j).log
  w_eq : ∀ j, (P.G j).w = P.w
  ell_eq : ∀ j, (P.G j).br.ell = P.ell
  term : ∀ j, (P.G j).br.terminal = .formula

theorem sr2fth_lam_convex {P : Sr2fthPair} (h : P.x0 < P.x1) {x : ℚ} (h0 : P.x0 ≤ x)
    (h1 : x ≤ P.x1) : (∀ j, 0 ≤ P.lam x j) ∧ P.lam x 0 + P.lam x 1 = 1 := by
  have hpos : 0 < P.x1 - P.x0 := by linarith
  have hT0 : 0 ≤ P.T x := div_nonneg (by linarith) hpos.le
  have hT1 : P.T x ≤ 1 := (div_le_one hpos).2 (by linarith)
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> simp [Sr2fthPair.lam] <;> linarith
  · simp [Sr2fthPair.lam]

/-! ## The terminal layout -/

/-- Terminal weights at `[x, g]`. -/
def sr2fthTermLam (P : Sr2fthPair) (xs : List ℚ) : Fin 4 → ℚ :=
  ![P.lam (xs.headD 0) 0 * (1 - xs.getD 1 0 / P.w), P.lam (xs.headD 0) 0 * (xs.getD 1 0 / P.w),
    P.lam (xs.headD 0) 1 * (1 - xs.getD 1 0 / P.w), P.lam (xs.headD 0) 1 * (xs.getD 1 0 / P.w)]

/-- The terminal layout of a pair. -/
@[reducible] def sr2fthTermL (P : Sr2fthPair) : Sr2LaySpec where
  kind := .terminal
  nb := 4
  lam := sr2fthTermLam P
  blk := ![(P.G 0).tblk false, (P.G 0).tblk true, (P.G 1).tblk false, (P.G 1).tblk true]
  np := 1
  na := fun _ => 1
  sel := fun _ α _ => α

/-- Domain of the terminal node: `[x, g]` with `x ∈ [x0, x1]`, `0 ≤ g ≤ w`. -/
def sr2fthTermDom (P : Sr2fthPair) (xs : List ℚ) : Prop :=
  ∃ x g, xs = [x, g] ∧ P.x0 ≤ x ∧ x ≤ P.x1 ∧ 0 ≤ g ∧ g ≤ P.w

/-- The terminal node family. -/
def sr2fthTermSpec (P : Sr2fthPair) : Sr2NodeSpec := sr2ftSpec (sr2fthTermDom P) (sr2fthTermL P)

theorem sr2fth_termL_mix (P : Sr2fthPair) (xs : List ℚ) (f : Fin 4 → ℚ) :
    (sr2fthTermL P).mix xs f = sr2fthTermLam P xs 0 * f 0 + sr2fthTermLam P xs 1 * f 1 +
      sr2fthTermLam P xs 2 * f 2 + sr2fthTermLam P xs 3 * f 3 := by
  show ∑ j : Fin 4, sr2fthTermLam P xs j * f j = _
  rw [Fin.sum_univ_four]

theorem sr2fth_term_w_pos {P : Sr2fthPair} (H : Sr2fthPairOK P) : 0 < P.w := by
  have h := (sr2fth_grid_sound (H.sub 0)).finish.right.state
  have := h.dk; have := h.k_pos; have := h.d_pos; have := sr2LSlack_pos
  show 0 < (P.G 0).w
  linarith

theorem sr2fth_term_convex {P : Sr2fthPair} (H : Sr2fthPairOK P) (xs : List ℚ)
    (hx : sr2fthTermDom P xs) : Sr2ftConvex ((sr2fthTermL P).lam xs) := by
  obtain ⟨x, g, rfl, h0, h1, hg0, hg1⟩ := hx
  obtain ⟨hl, hs⟩ := sr2fth_lam_convex H.lt h0 h1
  have hw := sr2fth_term_w_pos H
  have hr0 : 0 ≤ g / P.w := div_nonneg hg0 hw.le
  have hr1 : g / P.w ≤ 1 := (div_le_one hw).2 hg1
  have l0 := hl 0; have l1 := hl 1
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> simp only [sr2fthTermL, sr2fthTermLam, List.headD_cons, List.getD_cons_succ,
      List.getD_cons_zero] <;> simp <;> nlinarith
  · show ∑ j : Fin 4, sr2fthTermLam P [x, g] j = 1
    rw [Fin.sum_univ_four]
    simp only [sr2fthTermLam, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero]
    simp
    linear_combination hs

/-- The finish soundness of grid `j`. -/
theorem sr2fth_term_finish {P : Sr2fthPair} (H : Sr2fthPairOK P) (j : Fin 2) :
    Sr2FinishOK sr2LSlack sr2LBillCap (P.G j).s0 (P.G j).w (P.G j).br.ell (P.G j).br.terminal :=
  sr2LS_finish_sound sr2LSlack_pos (sr2fth_grid_tblk_sub (H.sub j) false).ok

theorem sr2fth_s0_G (G : Sr2fthGrid) : G.s0.G = 0 := rfl

/-- The visible soundness of a terminal block. -/
theorem sr2fth_tblk_vis {P : Sr2fthPair} (H : Sr2fthPairOK P) (j : Fin 2) (right : Bool) :
    Sr2VisibleOK sr2LSlack sr2LBillCap ((P.G j).tblk right).s ((P.G j).tblk right).w
      ((P.G j).tblk right).w ((P.G j).tblk right).d
      (sr2stTermWord (P.G j).s0 (P.G j).w (P.G j).br.ell (P.G j).br.terminal right) none := by
  have h := sr2fth_term_finish H j
  cases right
  · exact h.left
  · exact h.right

/-- Per-block facts of a layout (this file's copy, independent of `Sr2ftBlocksOK`). -/
structure Sr2fthBlocksOK (L : Sr2LaySpec) : Prop where
  nb_pos : 0 < L.nb
  kind : ∀ j, (L.blk j).lrec.kind = L.kind ∨
    (L.kind = .menu ∧ (L.blk j).lrec.kind = .visible)
  blk : ∀ j, Sr2BlockOK (L.blk j)
  gate : ∀ j, Sr2laGateOK (L.blk j)
  np : ∀ j, (sr2stBlockPops (L.blk j)).length = L.np
  na : ∀ j, ∀ p < L.np, ∀ α < L.na p, L.sel p α j < (L.pop j p).alts.length

/-- The crossing condition of `Sr2LaySpecOK` (per block). -/
def Sr2fthCross (L : Sr2LaySpec) : Prop :=
  ∀ j, (L.blk j).s.G + sr2stCrossCap (L.blk j) + sr2LSlack ≤ (L.blk j).s.A

theorem sr2fth_term_blocksOK {P : Sr2fthPair} (H : Sr2fthPairOK P) (hcap : Sr2CapBridgeOK) :
    Sr2fthBlocksOK (sr2fthTermL P) := by
  refine ⟨Nat.succ_pos 3, fun j => Or.inl ?_, fun j => ?_, fun j => ?_, fun j => ?_, ?_⟩
  · fin_cases j <;> rfl
  · fin_cases j
    · exact sr2fth_grid_tblk_ok (H.sub 0) (H.term 0) false
    · exact sr2fth_grid_tblk_ok (H.sub 0) (H.term 0) true
    · exact sr2fth_grid_tblk_ok (H.sub 1) (H.term 1) false
    · exact sr2fth_grid_tblk_ok (H.sub 1) (H.term 1) true
  · fin_cases j
    · exact sr2fth_gate_of_sub hcap (sr2fth_grid_tblk_sub (H.sub 0) false)
    · exact sr2fth_gate_of_sub hcap (sr2fth_grid_tblk_sub (H.sub 0) true)
    · exact sr2fth_gate_of_sub hcap (sr2fth_grid_tblk_sub (H.sub 1) false)
    · exact sr2fth_gate_of_sub hcap (sr2fth_grid_tblk_sub (H.sub 1) true)
  · fin_cases j <;> rfl
  · intro j p hp α hα
    simp only [sr2fthTermL] at hp hα
    obtain rfl : p = 0 := by omega
    fin_cases j <;> exact hα

theorem sr2fth_term_laySpecOK {P : Sr2fthPair} (H : Sr2fthPairOK P) (hcap : Sr2CapBridgeOK)
    (hcross : Sr2fthCross (sr2fthTermL P)) :
    Sr2LaySpecOK (sr2fthTermSpec P) (sr2fthTermL P) :=
  have hB := sr2fth_term_blocksOK H hcap
  { nb_pos := hB.nb_pos, kind := hB.kind, blk := hB.blk, gate := hB.gate, np := hB.np,
    na := hB.na, lam_nonneg := fun xs h => (sr2fth_term_convex H xs h).nonneg,
    lam_sum := fun xs h => (sr2fth_term_convex H xs h).sum, st := fun _ _ => rfl,
    w := fun _ _ => rfl, d := fun _ _ => le_rfl, cross := hcross }

theorem sr2fth_term_setup {P : Sr2fthPair} (H : Sr2fthPairOK P) :
    Sr2StepSetup (sr2fthTermSpec P) (sr2fthTermL P) := by
  refine sr2ft_setup (sr2fth_term_convex H) fun j => ?_
  fin_cases j
  · exact ⟨_, 0, le_rfl, (sr2fth_tblk_vis H 0 false).state⟩
  · exact ⟨_, 0, le_rfl, (sr2fth_tblk_vis H 0 true).state⟩
  · exact ⟨_, 0, le_rfl, (sr2fth_tblk_vis H 1 false).state⟩
  · exact ⟨_, 0, le_rfl, (sr2fth_tblk_vis H 1 true).state⟩

/-- Terminal intercepts: the mixed `G`. -/
def sr2fthTermB (P : Sr2fthPair) (_p _α : ℕ) (xs : List ℚ) : ℚ :=
  (sr2fthTermL P).mix xs fun j => ((sr2fthTermL P).blk j).s.G

theorem sr2fth_tblk_ret {P : Sr2fthPair} (H : Sr2fthPairOK P) (j : Fin 2) (right : Bool) :
    ((P.G j).tblk right).d + 3 * sr2LSlack / 4 ≤ ((P.G j).tblk right).s.G +
      sr2stVisGain ((P.G j).tblk right).s
        (sr2stTermWord (P.G j).s0 (P.G j).w (P.G j).br.ell (P.G j).br.terminal right) 1 := by
  have h := (sr2fth_tblk_vis H j right).ret
  have hσ := sr2LSlack_pos
  simp only [sr2LVisLine, sr2LVisU, Option.isNone_none, ite_true] at h
  unfold sr2stVisGain
  linarith

theorem sr2fth_term_ret {P : Sr2fthPair} (H : Sr2fthPairOK P) :
    ∀ xs, (sr2fthTermSpec P).dom xs → ∀ p < (sr2fthTermL P).np, ∀ α < (sr2fthTermL P).na p,
      (sr2fthTermSpec P).d xs + 3 * sr2LSlack / 4 ≤
        sr2fthTermB P p α xs + (sr2fthTermL P).gain p α xs := by
  refine sr2ft_ret_of (sr2fth_term_convex H) (fun _ _ => rfl)
    (fun j _ _ => ((sr2fthTermL P).blk j).s.G) ?_
  intro j p hp α hα
  simp only [sr2fthTermL] at hp hα
  obtain rfl : p = 0 := by omega
  obtain rfl : α = 0 := by omega
  fin_cases j
  · exact sr2fth_tblk_ret H 0 false
  · exact sr2fth_tblk_ret H 0 true
  · exact sr2fth_tblk_ret H 1 false
  · exact sr2fth_tblk_ret H 1 true

/-! ## Generic leaf facts -/

theorem sr2fth_pad_self (c : Sr2Lists) : sr2stPad c c = 0 := by
  simp [sr2stPad]

/-- Room of a checked state. -/
theorem sr2fth_kidRoom_of_inv {σ : ℚ} {s : Sr2Lists} {pa w d k t : ℚ}
    (h : Sr2StateInv σ s pa w d k t) (hσ : 0 ≤ σ) : Sr2KidRoom s d := by
  have := h.dk; have := h.k_pos; have := h.d_pos; have := h.w_lt; have := h.A_gt
  have := h.B_gt; have := h.G_nonneg; have := h.RXG
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Room of a direct leaf with saving `G`. -/
theorem sr2fth_kidRoom_direct {s : Sr2Lists} (hR : 0 ≤ s.R) (hX : 0 ≤ s.X) (hA : 0 ≤ s.A)
    (hG : 0 ≤ s.G) (hGA : s.G ≤ s.A) (hGB : s.G ≤ s.B) : Sr2KidRoom s s.G :=
  ⟨hG, hGA, hGB, by linarith, by linarith⟩

theorem sr2fth_exch_add (N a b : ℕ) :
    srExchRate N (a + b) = srExchRate N a + srExchRate N b := by
  unfold srExchRate; push_cast; ring

theorem sr2fth_exch_nonneg (N a : ℕ) : 0 ≤ srExchRate N a := by
  unfold srExchRate; positivity

/-- `Σ_j σ_j / L` over four blocks. -/
theorem sr2fth_exch_sum4 (N : ℕ) (σs : List ℕ) (h : σs.length = 4) :
    ∑ j : Fin 4, srExchRate N (σs.getD j 0) = srExchRate N σs.sum := by
  match σs, h with
  | [a, b, c, d], _ =>
    rw [Fin.sum_univ_four]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, List.getD_cons_zero,
      List.getD_cons_succ, List.sum_cons, List.sum_nil, add_zero, sr2fth_exch_add]
    simp [srExchRate]; ring

/-! ## The direct leaf below the terminal node -/

/-- The unswapped child of the terminal node at `[x, g]`, with next crossing rate `s`. -/
def sr2fthTermChild (P : Sr2fthPair) (x g s : ℚ) : Sr2Lists :=
  ((sr2fthTermL P).st [x, g]).child ((sr2fthTermL P).mix [x, g] fun j => ((sr2fthTermL P).pop j 0).y)
    ((sr2fthTermL P).mix [x, g] fun j => ((sr2fthTermL P).pop j 0).t)
    (((sr2fthTermL P).st [x, g]).G + s) false
    ((sr2fthTermL P).mix [x, g] fun j => ((sr2fthTermL P).pop j 0).r)
    ((sr2fthTermL P).mix [x, g] fun j => ((sr2fthTermL P).pop j 0).D)

/-- The direct leaf below the terminal node: parameters `[x, g, s]`, state the unswapped child,
order `w`, saving its `G`. -/
def sr2fthTermLeaf (P : Sr2fthPair) : Sr2NodeSpec where
  dom := fun ys => ∃ x g s, ys = [x, g, s] ∧ sr2fthTermDom P [x, g] ∧ 0 ≤ s ∧
    0 ≤ (sr2fthTermChild P x g s).R ∧ (sr2fthTermChild P x g s).G ≤ (sr2fthTermChild P x g s).A ∧
    (sr2fthTermChild P x g s).G ≤ (sr2fthTermChild P x g s).B
  st := fun ys => sr2fthTermChild P (ys.headD 0) (ys.getD 1 0) (ys.getD 2 0)
  w := fun _ => P.w
  d := fun ys => (sr2fthTermChild P (ys.headD 0) (ys.getD 1 0) (ys.getD 2 0)).G

theorem sr2fth_termL_pop_zero (P : Sr2fthPair) (j : Fin 4) :
    ((sr2fthTermL P).pop j 0).t = 0 ∧ ((sr2fthTermL P).pop j 0).r = 0 ∧
      ((sr2fthTermL P).pop j 0).D = 0 := by
  fin_cases j <;> exact ⟨rfl, rfl, rfl⟩

theorem sr2fth_termL_alt_u (P : Sr2fthPair) (j : Fin 4) : ((sr2fthTermL P).alt j 0 0).u = 1 := by
  fin_cases j <;> rfl

theorem sr2fth_termL_mix_zero (P : Sr2fthPair) (xs : List ℚ) (f : Fin 4 → ℚ) (hf : ∀ j, f j = 0) :
    (sr2fthTermL P).mix xs f = 0 := by
  simp only [Sr2LaySpec.mix, hf, mul_zero, Finset.sum_const_zero]

/-- The terminal child in closed form: `(R − s, A, B − y, X, G + s)`. -/
theorem sr2fth_termChild_eq (P : Sr2fthPair) (x g s : ℚ) :
    sr2fthTermChild P x g s =
      ⟨((sr2fthTermL P).st [x, g]).R - s, ((sr2fthTermL P).st [x, g]).A,
        ((sr2fthTermL P).st [x, g]).B -
          (sr2fthTermL P).mix [x, g] (fun j => ((sr2fthTermL P).pop j 0).y),
        ((sr2fthTermL P).st [x, g]).X, ((sr2fthTermL P).st [x, g]).G + s⟩ := by
  have ht := sr2fth_termL_mix_zero P [x, g] _ fun j => (sr2fth_termL_pop_zero P j).1
  have hr := sr2fth_termL_mix_zero P [x, g] _ fun j => (sr2fth_termL_pop_zero P j).2.1
  have hD := sr2fth_termL_mix_zero P [x, g] _ fun j => (sr2fth_termL_pop_zero P j).2.2
  unfold sr2fthTermChild
  rw [ht, hr, hD]
  simp only [Sr2Lists.child, Bool.false_eq_true, ite_false, add_zero, sub_zero, Sr2Lists.mk.injEq]
  refine ⟨by ring, trivial, trivial, trivial, trivial⟩

/-- The terminal node's state invariant at `[x, g]`. -/
theorem sr2fth_term_inv {P : Sr2fthPair} (H : Sr2fthPairOK P) {x g : ℚ}
    (hx : sr2fthTermDom P [x, g]) : ∃ pa t, Sr2StateInv sr2LSlack ((sr2fthTermL P).st [x, g]) pa
      ((sr2fthTermSpec P).w [x, g]) ((sr2fthTermSpec P).d [x, g]) ((sr2fthTermL P).k [x, g]) t := by
  obtain ⟨pa, t, _, h⟩ := sr2fth_term_setup H [x, g] hx
  exact ⟨pa, t, h⟩

/-- The order of the terminal node is the common `w`. -/
theorem sr2fth_term_w {P : Sr2fthPair} (H : Sr2fthPairOK P) {xs : List ℚ}
    (hx : sr2fthTermDom P xs) : (sr2fthTermSpec P).w xs = P.w := by
  have hc := sr2fth_term_convex H xs hx
  show (sr2fthTermL P).mix xs (fun j => ((sr2fthTermL P).blk j).w) = P.w
  have : ∀ j, ((sr2fthTermL P).blk j).w = P.w := by
    intro j; fin_cases j
    · exact H.w_eq 0
    · exact H.w_eq 0
    · exact H.w_eq 1
    · exact H.w_eq 1
  rw [show (fun j => ((sr2fthTermL P).blk j).w) = fun _ => P.w from funext this]
  exact sr2ft_mix_const hc _

theorem sr2fth_w_le {P : Sr2fthPair} (H : Sr2fthPairOK P) : P.w ≤ 1 / 3 := by
  have h := (sr2fth_grid_sound (H.sub 0)).finish.right.state
  have := h.w_lt; have := sr2LSlack_pos
  show (P.G 0).w ≤ 1 / 3
  linarith

/-- The direct leaf below the terminal node is a direct leaf. -/
theorem sr2fth_termLeaf_direct {P : Sr2fthPair} (H : Sr2fthPairOK P) :
    Sr2DirectOK (sr2fthTermLeaf P) := by
  rintro ys ⟨x, g, s, rfl, hx, hs, hR, hGA, hGB⟩
  obtain ⟨pa, t, hI⟩ := sr2fth_term_inv H hx
  have hw := sr2fth_term_w H hx
  rw [hw] at hI
  have hw0 := sr2fth_term_w_pos H; have hw1 := sr2fth_w_le H
  simp only [sr2fthTermLeaf, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero]
  simp only [sr2fth_termChild_eq] at hR hGA hGB ⊢
  have := hI.X_nonneg; have := hI.X_le; have := hI.A_gt; have := hI.G_nonneg
  have := sr2LSlack_pos
  refine ⟨hR, by assumption, by linarith, by linarith, hGA, hGB, hw0.le, by linarith, le_rfl⟩

/-- **Route to the leaf** (with the premise `child.G ≤ child.A, child.B`): the kid parameters are
`es ++ [Σσ]`, orientation unswapped, and the kid state is exactly the child. -/
theorem sr2fth_term_route {P : Sr2fthPair} (H : Sr2fthPairOK P) (N : ℕ) (es σs : List ℕ)
    (hx : (sr2fthTermSpec P).dom (es.map (srExchRate N))) (hσ : σs.length = 4)
    (hR : 0 ≤ (sr2stChild (sr2fthTermSpec P) (sr2fthTermL P) N es σs 0 false).R)
    (hGA : (sr2stChild (sr2fthTermSpec P) (sr2fthTermL P) N es σs 0 false).G ≤
      (sr2stChild (sr2fthTermSpec P) (sr2fthTermL P) N es σs 0 false).A)
    (hGB : (sr2stChild (sr2fthTermSpec P) (sr2fthTermL P) N es σs 0 false).G ≤
      (sr2stChild (sr2fthTermSpec P) (sr2fthTermL P) N es σs 0 false).B) :
    let ys := (es ++ [σs.sum]).map (srExchRate N)
    let xs := es.map (srExchRate N)
    let K := sr2fthTermLeaf P
    let c := sr2stChild (sr2fthTermSpec P) (sr2fthTermL P) N es σs 0 false
    K.dom ys ∧ 0 ≤ (K.st ys).R ∧ K.w ys = (sr2fthTermSpec P).w xs ∧
      Sr2KidRoom (K.st ys) (K.d ys) ∧
      sr2fsF (K.st ys) - K.d ys + sr2stPad c (K.st ys) ≤
        sr2fsF c - (sr2fthTermB P 0 0 xs + (sr2fthTermL P).usig N 0 0 σs) := by
  intro ys xs K c
  obtain ⟨x, g, hxs, h0, h1, hg0, hg1⟩ := hx
  have hdom : sr2fthTermDom P [x, g] := ⟨x, g, rfl, h0, h1, hg0, hg1⟩
  have hc : sr2stChild (sr2fthTermSpec P) (sr2fthTermL P) N es σs 0 false =
      sr2fthTermChild P x g (srExchRate N σs.sum) := by
    unfold sr2stChild
    simp only [hxs]
    rfl
  have hc' : c = sr2fthTermChild P x g (srExchRate N σs.sum) := hc
  have hys : ys = [x, g, srExchRate N σs.sum] := by
    show (es ++ [σs.sum]).map (srExchRate N) = _
    rw [List.map_append, hxs]; rfl
  have hK : K.st ys = c := by rw [hys, hc']; rfl
  have hKd : K.d ys = c.G := by rw [hys, hc']; rfl
  rw [hc] at hR hGA hGB
  have hs := sr2fth_exch_nonneg N σs.sum
  have hKdom : K.dom ys := ⟨x, g, _, hys, hdom, hs, hR, hGA, hGB⟩
  have hdir := sr2fth_termLeaf_direct H ys hKdom
  obtain ⟨dR, dX, dXA, dG, dGA, dGB, -, -, -⟩ := hdir
  refine ⟨hKdom, dR, ?_, ?_, ?_⟩
  · show P.w = (sr2fthTermSpec P).w xs
    rw [show xs = [x, g] from hxs, sr2fth_term_w H hdom]
  · rw [hKd]; rw [hK] at dR dX dXA dG dGA dGB ⊢
    exact sr2fth_kidRoom_direct dR dX (by linarith) dG dGA dGB
  · rw [hK, hKd, sr2fth_pad_self]
    have hus : (sr2fthTermL P).usig N 0 0 σs = srExchRate N σs.sum := by
      rw [← sr2fth_exch_sum4 N σs hσ]
      show ∑ j : Fin 4, ((sr2fthTermL P).alt j 0 0).u * srExchRate N (σs.getD j 0) = _
      simp only [sr2fth_termL_alt_u, one_mul]
    have hb : sr2fthTermB P 0 0 xs = ((sr2fthTermL P).st [x, g]).G := by
      rw [show xs = [x, g] from hxs]; rfl
    rw [hus, hb, hc', sr2fth_termChild_eq]
    simp only
    linarith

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
# Shared-rows 2.8532298: the vertex level of the high families (`ModSr2FamTreeHighVert`)

Concise §7 "Last two families", "Grid rule". A tuple of the nested root with crossing rates
`s_j = σ_j / L` at the two anchor blocks has excess `g = s₀ + s₁`. The **grid rule** distributes
`g` into block masses `M_j = λ_j g'_j` (`sr2fthM`): fill from `m_j = min(s_j, λ_j q_j)` towards
`λ_j e_j`, where `q_j` is the start of grid `j`'s horizontal segment and `e_j` its top. This needs
`g ≤ Σ λ_j e_j`.

For a **combination** `a = (a₀, a₁)` of segments, the vertex node `sr2fthVSpec P a` has parameters
`[x, s₀, s₁]`, and four vertex blocks (visible, or menu with a projection): vertices `a_j` and
`a_j + 1` of grid `j`, with weights `λ_j − h_j` and `h_j`, where
`h_j = (M_j − λ_j k_{a_j})/(k_{a_j+1} − k_{a_j})`. Its domain asks that `M_j` lie in segment
`a_j`, and that `u_{a_j} (M_j − s_j) ≥ 0` (a shortened coordinate sits on a horizontal segment).
* The state is the linear `Σ λ_j vst_j(g)` (`sr2fth_V_st`).
* The order is `w`.
* The saving is `max(σ, req)`, where `req = Σ λ_j b_{j,a_j} + Σ u_{j,a_j} s_j` is the root's
  requirement for the combination. The cover `req ≤ mixed goal` (`sr2fth_V_cover`) is the chord
  argument of the grid rule.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## Strictly increasing lists -/

theorem sr2fth_strictInc_lt : ∀ (l : List ℚ), sr2LStrictInc l = true →
    ∀ i j (hij : i < j) (hj : j < l.length), l[i]'(by omega) < l[j]
  | [], _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | [_], _, _, j, hij, hj => by simp at hj; omega
  | a :: b :: rest, h, i, j, hij, hj => by
    simp only [sr2LStrictInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := sr2fth_strictInc_lt (b :: rest) h.2
    rcases i with _ | i
    · rcases j with _ | j
      · omega
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        rcases j with _ | j
        · simpa using h.1
        · exact h.1.trans (ih 0 (j + 1) (by omega) (by simpa using hj))
    · rcases j with _ | j
      · omega
      · simp only [List.getElem_cons_succ]
        exact ih i j (by omega) (by simpa using hj)

/-! ## Knots, slopes, intercepts of a pair -/

namespace Sr2fthPair

variable (P : Sr2fthPair)

/-- Knot `i` of grid `j`. -/
def kn (j : Fin 2) (i : ℕ) : ℚ := ((P.G j).vtx i).g
/-- Number of rows of grid `j`. -/
def nr (j : Fin 2) : ℕ := (P.G j).rows.length
/-- Top knot of grid `j`. -/
def e (j : Fin 2) : ℚ := P.kn j (P.nr j - 1)
/-- Start of the horizontal segment of grid `j`. -/
def q (j : Fin 2) : ℚ := P.kn j (P.nr j - 2)
/-- Slope of segment `i` of grid `j`. -/
def slope (j : Fin 2) (i : ℕ) : ℚ := (P.G j).slopes.getD i 0
/-- Intercept of segment `i` of grid `j`. -/
def icpt (j : Fin 2) (i : ℕ) : ℚ := (P.G j).icpt.getD i 0

end Sr2fthPair

theorem sr2fth_grid_shape {G : Sr2fthGrid} (hG : Sr2fthSub G.log) :
    2 ≤ G.rows.length ∧ (G.rows.map (·.g)).head? = some 0 ∧
      sr2LStrictInc (G.rows.map (·.g)) = true ∧ ∀ u ∈ G.slopes, 0 ≤ u ∧ u ≤ 1 := by
  obtain ⟨h1, h2, -, -, h5, h6⟩ := (sr2fth_grid_sound hG).shape
  exact ⟨h1, h2, h5, h6⟩

theorem sr2fth_vtx_g {G : Sr2fthGrid} {i : ℕ} (hi : i < G.rows.length) :
    (G.vtx i).g = (G.rows.map (·.g))[i]'(by simpa using hi) := by
  simp [Sr2fthGrid.vtx, List.getElem?_eq_getElem hi]

theorem sr2fth_kn_lt {P : Sr2fthPair} (H : Sr2fthPairOK P) (j : Fin 2) {i i' : ℕ} (hii : i < i')
    (hi : i' < P.nr j) : P.kn j i < P.kn j i' := by
  obtain ⟨-, -, hs, -⟩ := sr2fth_grid_shape (H.sub j)
  unfold Sr2fthPair.kn
  rw [sr2fth_vtx_g (by unfold Sr2fthPair.nr at hi; omega), sr2fth_vtx_g hi]
  exact sr2fth_strictInc_lt _ hs i i' hii _

theorem sr2fth_kn_zero {P : Sr2fthPair} (H : Sr2fthPairOK P) (j : Fin 2) : P.kn j 0 = 0 := by
  obtain ⟨h1, h2, -, -⟩ := sr2fth_grid_shape (H.sub j)
  unfold Sr2fthPair.kn
  rw [sr2fth_vtx_g (by omega)]
  rw [List.head?_eq_getElem?] at h2
  simpa [List.getElem?_eq_getElem (by simp; omega : 0 < (List.map (·.g) (P.G j).rows).length)]
    using h2

theorem sr2fth_kn_nonneg {P : Sr2fthPair} (H : Sr2fthPairOK P) (j : Fin 2) {i : ℕ}
    (hi : i < P.nr j) : 0 ≤ P.kn j i := by
  rcases i with _ | i
  · rw [sr2fth_kn_zero H j]
  · rw [← sr2fth_kn_zero H j]; exact (sr2fth_kn_lt H j (Nat.succ_pos _) hi).le

theorem sr2fth_nr_ge {P : Sr2fthPair} (H : Sr2fthPairOK P) (j : Fin 2) : 2 ≤ P.nr j :=
  (sr2fth_grid_shape (H.sub j)).1

theorem sr2fth_q_le_e {P : Sr2fthPair} (H : Sr2fthPairOK P) (j : Fin 2) : P.q j ≤ P.e j := by
  have := sr2fth_nr_ge H j
  exact (sr2fth_kn_lt H j (by omega) (by omega)).le

theorem sr2fth_q_nonneg {P : Sr2fthPair} (H : Sr2fthPairOK P) (j : Fin 2) : 0 ≤ P.q j := by
  have := sr2fth_nr_ge H j
  exact sr2fth_kn_nonneg H j (by omega)

theorem sr2fth_slopes_length (G : Sr2fthGrid) : G.slopes.length = G.rows.length - 1 := by
  simp [Sr2fthGrid.slopes]

theorem sr2fth_slope_mem {P : Sr2fthPair} (H : Sr2fthPairOK P) (j : Fin 2) {i : ℕ}
    (hi : i + 1 < P.nr j) : 0 ≤ P.slope j i ∧ P.slope j i ≤ 1 := by
  obtain ⟨-, -, -, h⟩ := sr2fth_grid_shape (H.sub j)
  have hl : i < (P.G j).slopes.length := by
    rw [sr2fth_slopes_length]; unfold Sr2fthPair.nr at hi; omega
  unfold Sr2fthPair.slope
  rw [List.getD_eq_getElem _ _ hl]
  exact h _ (List.getElem_mem hl)

/-- The line of segment `i` at its knots is below the goals of both of its vertices. -/
theorem sr2fth_goal_lines (G : Sr2fthGrid) {i : ℕ} (hi : i + 1 < G.rows.length) :
    G.icpt.getD i 0 + (G.vtx i).g * G.slopes.getD i 0 ≤ G.goal i ∧
      G.icpt.getD i 0 + (G.vtx (i + 1)).g * G.slopes.getD i 0 ≤ G.goal (i + 1) := by
  have hl : i < G.slopes.length := by rw [sr2fth_slopes_length]; omega
  have hl' : i < G.icpt.length := by simpa [Sr2fthGrid.icpt] using hl
  have hline : G.lines[i]? = some (G.icpt.getD i 0, G.slopes.getD i 0) := by
    rw [List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hl']
    simp [Sr2fthGrid.lines, List.getElem?_zip_eq_some, List.getElem?_eq_getElem hl,
      List.getElem?_eq_getElem hl']
  refine ⟨?_, ?_⟩
  · unfold Sr2fthGrid.goal
    rw [hline]
    exact sr2LS_gridGoal_ge_cur _ _ _
  · unfold Sr2fthGrid.goal
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, hline]
    exact sr2LS_gridGoal_ge_prev _ _ _

/-! ## The grid rule -/

/-- Fill: from `m₀ + m₁ ≤ g ≤ E₀ + E₁` with `m_j ≤ E_j`, the proportion `θ ∈ [0,1]` hits `g`. -/
theorem sr2fth_fill_gen {m0 m1 E0 E1 g : ℚ} (h0 : m0 ≤ E0) (h1 : m1 ≤ E1) (hlo : m0 + m1 ≤ g)
    (hhi : g ≤ E0 + E1) :
    0 ≤ (g - (m0 + m1)) / ((E0 - m0) + (E1 - m1)) ∧ (g - (m0 + m1)) / ((E0 - m0) + (E1 - m1)) ≤ 1 ∧
      (m0 + (g - (m0 + m1)) / ((E0 - m0) + (E1 - m1)) * (E0 - m0)) +
        (m1 + (g - (m0 + m1)) / ((E0 - m0) + (E1 - m1)) * (E1 - m1)) = g := by
  rcases eq_or_lt_of_le (show 0 ≤ (E0 - m0) + (E1 - m1) by linarith) with hD | hD
  · rw [← hD, div_zero]; refine ⟨le_rfl, zero_le_one, by linarith⟩
  · refine ⟨div_nonneg (by linarith) hD.le, (div_le_one hD).2 (by linarith), ?_⟩
    field_simp; ring

/-- Lower fill bound `m_j = min(s_j, λ_j q_j)`. -/
def sr2fthMm (P : Sr2fthPair) (x s0 s1 : ℚ) (j : Fin 2) : ℚ :=
  min (![s0, s1] j) (P.lam x j * P.q j)

/-- Fill proportion `θ = (g − Σ m)/Σ (λ e − m)`. -/
def sr2fthTheta (P : Sr2fthPair) (x s0 s1 : ℚ) : ℚ :=
  (s0 + s1 - (sr2fthMm P x s0 s1 0 + sr2fthMm P x s0 s1 1)) /
    ((P.lam x 0 * P.e 0 - sr2fthMm P x s0 s1 0) + (P.lam x 1 * P.e 1 - sr2fthMm P x s0 s1 1))

/-- Block masses `M_j = λ_j g'_j` of the grid rule. -/
def sr2fthM (P : Sr2fthPair) (x s0 s1 : ℚ) (j : Fin 2) : ℚ :=
  sr2fthMm P x s0 s1 j + sr2fthTheta P x s0 s1 * (P.lam x j * P.e j - sr2fthMm P x s0 s1 j)

/-- **Grid rule** (concise §7): the masses lie between `m_j` and `λ_j e_j`, add up to `g`, and a
shortened coordinate (`M_j < s_j`) sits on the horizontal segment (`λ_j q_j ≤ M_j`). -/
theorem sr2fth_M_props {P : Sr2fthPair} (H : Sr2fthPairOK P) {x s0 s1 : ℚ} (hx0 : P.x0 ≤ x)
    (hx1 : x ≤ P.x1) (hs0 : 0 ≤ s0) (hs1 : 0 ≤ s1)
    (hg : s0 + s1 ≤ P.lam x 0 * P.e 0 + P.lam x 1 * P.e 1) :
    (∀ j, sr2fthMm P x s0 s1 j ≤ sr2fthM P x s0 s1 j ∧ sr2fthM P x s0 s1 j ≤ P.lam x j * P.e j) ∧
      sr2fthM P x s0 s1 0 + sr2fthM P x s0 s1 1 = s0 + s1 ∧
      ∀ j, sr2fthM P x s0 s1 j < ![s0, s1] j → P.lam x j * P.q j ≤ sr2fthM P x s0 s1 j := by
  obtain ⟨hl, -⟩ := sr2fth_lam_convex H.lt hx0 hx1
  have hmE : ∀ j, sr2fthMm P x s0 s1 j ≤ P.lam x j * P.e j := fun j =>
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (sr2fth_q_le_e H j) (hl j))
  have hms : ∀ j, sr2fthMm P x s0 s1 j ≤ ![s0, s1] j := fun j => min_le_left _ _
  have hlo : sr2fthMm P x s0 s1 0 + sr2fthMm P x s0 s1 1 ≤ s0 + s1 := by
    have := hms 0; have := hms 1; simp at *; linarith
  obtain ⟨θ0, θ1, hsum⟩ := sr2fth_fill_gen (hmE 0) (hmE 1) hlo hg
  have hθ0 : 0 ≤ sr2fthTheta P x s0 s1 := θ0
  have hθ1 : sr2fthTheta P x s0 s1 ≤ 1 := θ1
  have hMb : ∀ j, sr2fthMm P x s0 s1 j ≤ sr2fthM P x s0 s1 j ∧
      sr2fthM P x s0 s1 j ≤ P.lam x j * P.e j := by
    intro j
    have := hmE j
    unfold sr2fthM
    constructor <;> nlinarith
  refine ⟨hMb, hsum, fun j hj => ?_⟩
  have hmin : sr2fthMm P x s0 s1 j = P.lam x j * P.q j := by
    rcases min_choice (![s0, s1] j) (P.lam x j * P.q j) with h | h
    · exfalso
      have := (hMb j).1
      unfold sr2fthMm at this
      rw [h] at this
      linarith
    · exact h
  rw [← hmin]; exact (hMb j).1

/-! ## The vertex layout of a combination -/

/-- Upper weight `h_j` of grid `j` in segment `a_j`. -/
def sr2fthVh (P : Sr2fthPair) (a : Fin 2 → ℕ) (xs : List ℚ) (j : Fin 2) : ℚ :=
  (sr2fthM P (xs.headD 0) (xs.getD 1 0) (xs.getD 2 0) j - P.lam (xs.headD 0) j * P.kn j (a j)) /
    (P.kn j (a j + 1) - P.kn j (a j))

/-- Vertex weights `(λ₀ − h₀, h₀, λ₁ − h₁, h₁)`. -/
def sr2fthVLam (P : Sr2fthPair) (a : Fin 2 → ℕ) (xs : List ℚ) : Fin 4 → ℚ :=
  ![P.lam (xs.headD 0) 0 - sr2fthVh P a xs 0, sr2fthVh P a xs 0,
    P.lam (xs.headD 0) 1 - sr2fthVh P a xs 1, sr2fthVh P a xs 1]

/-- The vertex layout of combination `a`. -/
@[reducible] def sr2fthVL (P : Sr2fthPair) (a : Fin 2 → ℕ) : Sr2LaySpec where
  kind := .menu
  nb := 4
  lam := sr2fthVLam P a
  blk := ![(P.G 0).vblk (a 0), (P.G 0).vblk (a 0 + 1), (P.G 1).vblk (a 1),
    (P.G 1).vblk (a 1 + 1)]
  np := 1
  na := fun _ => 1
  sel := fun _ α _ => α

/-- Domain of the vertex node of combination `a`. -/
def sr2fthVDom (P : Sr2fthPair) (a : Fin 2 → ℕ) (xs : List ℚ) : Prop :=
  ∃ x s0 s1, xs = [x, s0, s1] ∧ P.x0 ≤ x ∧ x ≤ P.x1 ∧ 0 ≤ s0 ∧ 0 ≤ s1 ∧
    s0 + s1 ≤ P.lam x 0 * P.e 0 + P.lam x 1 * P.e 1 ∧
    ∀ j, P.lam x j * P.kn j (a j) ≤ sr2fthM P x s0 s1 j ∧
      sr2fthM P x s0 s1 j ≤ P.lam x j * P.kn j (a j + 1) ∧
      0 ≤ P.slope j (a j) * (sr2fthM P x s0 s1 j - ![s0, s1] j)

/-- The (linear) state of the vertex node: `Σ λ_j vst_j(s₀ + s₁)`. -/
def sr2fthVSt (P : Sr2fthPair) (xs : List ℚ) : Sr2Lists :=
  sr2ftMixL (P.lam (xs.headD 0)) fun j => (P.G j).vst (xs.getD 1 0 + xs.getD 2 0)

/-- The root requirement of combination `a`: `Σ λ_j b_{j,a_j} + Σ u_{j,a_j} s_j`. -/
def sr2fthVReq (P : Sr2fthPair) (a : Fin 2 → ℕ) (xs : List ℚ) : ℚ :=
  (P.lam (xs.headD 0) 0 * P.icpt 0 (a 0) + P.lam (xs.headD 0) 1 * P.icpt 1 (a 1)) +
    (P.slope 0 (a 0) * xs.getD 1 0 + P.slope 1 (a 1) * xs.getD 2 0)

/-- The vertex node of combination `a`. -/
def sr2fthVSpec (P : Sr2fthPair) (a : Fin 2 → ℕ) : Sr2NodeSpec where
  dom := sr2fthVDom P a
  st := sr2fthVSt P
  w := fun _ => P.w
  d := fun xs => max sr2LSlack (sr2fthVReq P a xs)

/-- Hypotheses on a combination: both segments exist. -/
def Sr2fthComb (P : Sr2fthPair) (a : Fin 2 → ℕ) : Prop := ∀ j, a j + 1 < P.nr j

theorem sr2fth_VL_mix (P : Sr2fthPair) (a : Fin 2 → ℕ) (xs : List ℚ) (f : Fin 4 → ℚ) :
    (sr2fthVL P a).mix xs f = sr2fthVLam P a xs 0 * f 0 + sr2fthVLam P a xs 1 * f 1 +
      sr2fthVLam P a xs 2 * f 2 + sr2fthVLam P a xs 3 * f 3 := by
  show ∑ j : Fin 4, sr2fthVLam P a xs j * f j = _
  rw [Fin.sum_univ_four]

theorem sr2fth_len_pos {P : Sr2fthPair} (H : Sr2fthPairOK P) {a : Fin 2 → ℕ}
    (ha : Sr2fthComb P a) (j : Fin 2) : 0 < P.kn j (a j + 1) - P.kn j (a j) := by
  have := sr2fth_kn_lt H j (Nat.lt_succ_self (a j)) (ha j); linarith

/-- `h_j · len_j = M_j − λ_j k_{a_j}`. -/
theorem sr2fth_Vh_mul {P : Sr2fthPair} (H : Sr2fthPairOK P) {a : Fin 2 → ℕ}
    (ha : Sr2fthComb P a) (x s0 s1 : ℚ) (j : Fin 2) :
    sr2fthVh P a [x, s0, s1] j * (P.kn j (a j + 1) - P.kn j (a j)) =
      sr2fthM P x s0 s1 j - P.lam x j * P.kn j (a j) := by
  unfold sr2fthVh
  exact div_mul_cancel₀ _ (sr2fth_len_pos H ha j).ne'

theorem sr2fth_Vh_bounds {P : Sr2fthPair} (H : Sr2fthPairOK P) {a : Fin 2 → ℕ}
    (ha : Sr2fthComb P a) {x s0 s1 : ℚ} (j : Fin 2)
    (h0 : P.lam x j * P.kn j (a j) ≤ sr2fthM P x s0 s1 j)
    (h1 : sr2fthM P x s0 s1 j ≤ P.lam x j * P.kn j (a j + 1)) :
    0 ≤ sr2fthVh P a [x, s0, s1] j ∧ sr2fthVh P a [x, s0, s1] j ≤ P.lam x j := by
  have hl := sr2fth_len_pos H ha j
  have hm := sr2fth_Vh_mul H ha x s0 s1 j
  constructor
  · by_contra hc; push Not at hc
    have : sr2fthVh P a [x, s0, s1] j * (P.kn j (a j + 1) - P.kn j (a j)) < 0 :=
      mul_neg_of_neg_of_pos hc hl
    linarith
  · by_contra hc; push Not at hc
    have : P.lam x j * (P.kn j (a j + 1) - P.kn j (a j)) <
        sr2fthVh P a [x, s0, s1] j * (P.kn j (a j + 1) - P.kn j (a j)) :=
      mul_lt_mul_of_pos_right hc hl
    nlinarith

theorem sr2fth_V_convex {P : Sr2fthPair} (H : Sr2fthPairOK P) {a : Fin 2 → ℕ}
    (ha : Sr2fthComb P a) (xs : List ℚ) (hx : sr2fthVDom P a xs) :
    Sr2ftConvex ((sr2fthVL P a).lam xs) := by
  obtain ⟨x, s0, s1, rfl, hx0, hx1, -, -, -, hj⟩ := hx
  obtain ⟨-, hs⟩ := sr2fth_lam_convex H.lt hx0 hx1
  have b0 := sr2fth_Vh_bounds H ha 0 (hj 0).1 (hj 0).2.1
  have b1 := sr2fth_Vh_bounds H ha 1 (hj 1).1 (hj 1).2.1
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> simp [sr2fthVL, sr2fthVLam] <;> linarith
  · show ∑ j : Fin 4, sr2fthVLam P a [x, s0, s1] j = 1
    rw [Fin.sum_univ_four]
    simp only [sr2fthVLam, List.headD_cons]
    simp
    linarith

/-- The vertex state in closed form. -/
theorem sr2fth_vst_eq (G : Sr2fthGrid) (g : ℚ) :
    G.vst g = ⟨G.s.R + G.s.G - g, G.s.A + G.share, G.s.B - G.k - G.cut, G.s.X + G.share, g⟩ := by
  simp only [Sr2fthGrid.vst, Sr2Lists.child, Bool.false_eq_true, ite_false, Sr2Lists.mk.injEq]
  refine ⟨by ring, trivial, trivial, trivial, trivial⟩

theorem sr2fth_V_st {P : Sr2fthPair} (H : Sr2fthPairOK P) {a : Fin 2 → ℕ}
    (ha : Sr2fthComb P a) (xs : List ℚ) (hx : sr2fthVDom P a xs) :
    (sr2fthVSpec P a).st xs = (sr2fthVL P a).st xs := by
  obtain ⟨x, s0, s1, rfl, hx0, hx1, hs0, hs1, hg, -⟩ := hx
  obtain ⟨-, hlam⟩ := sr2fth_lam_convex H.lt hx0 hx1
  obtain ⟨-, hsum, -⟩ := sr2fth_M_props H hx0 hx1 hs0 hs1 hg
  have e0 := sr2fth_Vh_mul H ha x s0 s1 0
  have e1 := sr2fth_Vh_mul H ha x s0 s1 1
  simp only [sr2fthVSpec, sr2fthVSt, Sr2LaySpec.st, sr2fth_VL_mix, sr2ftMixL, Fin.sum_univ_two,
    List.headD_cons, List.getD_cons_succ, List.getD_cons_zero]
  simp only [sr2fthVL, sr2fthVLam, Sr2fthGrid.vblk, sr2fth_vst_eq, List.headD_cons,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  unfold Sr2fthPair.kn at e0 e1
  congr 1
  · linear_combination e0 + e1 + hsum - (s0 + s1) * hlam
  · ring
  · ring
  · ring
  · linear_combination -e0 - e1 - hsum + (s0 + s1) * hlam

/-! ## Validity of the vertex layout -/

theorem Sr2StateInv.sr2fth_mono_d {σ : ℚ} {s : Sr2Lists} {pa w d d' k t : ℚ}
    (h : Sr2StateInv σ s pa w d k t) (hd : d' ≤ d) (hσ : σ ≤ d') : Sr2StateInv σ s pa w d' k t :=
  { h with dk := by have := h.dk; linarith, d_pos := hσ }

theorem sr2fth_visible_kind (b : Sr2Block) (v : Sr2Word) (l : Option ℚ) (h : b.lrec = .visible v l) :
    b.lrec.kind = .menu ∨ (Sr2LayKind.menu = .menu ∧ b.lrec.kind = .visible) := by
  rw [h]
  cases hp : v.proj.isSome
  · right; simp [Sr2LayRec.kind, hp]
  · left; simp [Sr2LayRec.kind, hp]

theorem sr2fth_vblk_vis {G : Sr2fthGrid} (hG : Sr2fthSub G.log) {i : ℕ} (hi : i < G.rows.length) :
    Sr2VisibleOK sr2LSlack sr2LBillCap (G.vblk i).s G.w G.w (G.goal i) (G.vtx i).word
      (some G.br.ell) :=
  sr2LS_visible_sound sr2LSlack_pos (sr2fth_grid_vblk_ok hG i hi)

/-- The four vertex blocks are certificate vertex blocks. -/
theorem sr2fth_V_blk {P : Sr2fthPair} {a : Fin 2 → ℕ} (j : Fin 4) :
    ∃ (jj : Fin 2) (i : ℕ), (i = a jj ∨ i = a jj + 1) ∧ (sr2fthVL P a).blk j = (P.G jj).vblk i := by
  fin_cases j
  · exact ⟨0, a 0, Or.inl rfl, rfl⟩
  · exact ⟨0, a 0 + 1, Or.inr rfl, rfl⟩
  · exact ⟨1, a 1, Or.inl rfl, rfl⟩
  · exact ⟨1, a 1 + 1, Or.inr rfl, rfl⟩

theorem sr2fth_V_blocksOK {P : Sr2fthPair} (H : Sr2fthPairOK P) {a : Fin 2 → ℕ}
    (ha : Sr2fthComb P a) (hcap : Sr2CapBridgeOK) : Sr2fthBlocksOK (sr2fthVL P a) := by
  have hb : ∀ j, ∃ (jj : Fin 2) (i : ℕ), i < (P.G jj).rows.length ∧
      (sr2fthVL P a).blk j = (P.G jj).vblk i := by
    intro j
    obtain ⟨jj, i, hi, he⟩ := sr2fth_V_blk (P := P) (a := a) j
    have := ha jj
    unfold Sr2fthPair.nr at this
    exact ⟨jj, i, by rcases hi with rfl | rfl <;> omega, he⟩
  refine ⟨Nat.succ_pos 3, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, ?_⟩
  · obtain ⟨jj, i, -, he⟩ := hb j
    rw [he]; exact sr2fth_visible_kind _ _ _ rfl
  · obtain ⟨jj, i, hi, he⟩ := hb j
    rw [he]; exact sr2fth_grid_vblk_ok (H.sub jj) i hi
  · obtain ⟨jj, i, hi, he⟩ := hb j
    rw [he]; exact sr2fth_gate_of_sub hcap (sr2fth_grid_vblk_sub (H.sub jj) i hi)
  · fin_cases j <;> rfl
  · intro j p hp α hα
    simp only at hp hα
    obtain rfl : p = 0 := by omega
    fin_cases j <;> exact hα

/-- The order of every vertex block is `w`. -/
theorem sr2fth_V_blk_w {P : Sr2fthPair} (H : Sr2fthPairOK P) (a : Fin 2 → ℕ) (j : Fin 4) :
    ((sr2fthVL P a).blk j).w = P.w := by
  fin_cases j
  · exact H.w_eq 0
  · exact H.w_eq 0
  · exact H.w_eq 1
  · exact H.w_eq 1

/-- **Grid-rule cover** (concise §7): the root requirement of the combination is at most the
mixed vertex goal. -/
theorem sr2fth_V_cover {P : Sr2fthPair} (H : Sr2fthPairOK P) {a : Fin 2 → ℕ}
    (ha : Sr2fthComb P a) (xs : List ℚ) (hx : sr2fthVDom P a xs) :
    sr2fthVReq P a xs ≤ (sr2fthVL P a).mix xs fun j => ((sr2fthVL P a).blk j).d := by
  obtain ⟨x, s0, s1, rfl, hx0, hx1, hs0, hs1, hg, hj⟩ := hx
  have b0 := sr2fth_Vh_bounds H ha 0 (hj 0).1 (hj 0).2.1
  have b1 := sr2fth_Vh_bounds H ha 1 (hj 1).1 (hj 1).2.1
  have e0 := sr2fth_Vh_mul H ha x s0 s1 0
  have e1 := sr2fth_Vh_mul H ha x s0 s1 1
  have g0 := sr2fth_goal_lines (P.G 0) (i := a 0) (ha 0)
  have g1 := sr2fth_goal_lines (P.G 1) (i := a 1) (ha 1)
  have u0 := (hj 0).2.2
  have u1 := (hj 1).2.2
  rw [sr2fth_VL_mix]
  simp only [sr2fthVL, sr2fthVLam, sr2fthVReq, Sr2fthGrid.vblk, List.headD_cons,
    List.getD_cons_succ, List.getD_cons_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  simp only [Sr2fthPair.kn, Sr2fthPair.icpt, Sr2fthPair.slope] at e0 e1 u0 u1 ⊢
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at u0 u1
  set h0 := sr2fthVh P a [x, s0, s1] 0
  set h1 := sr2fthVh P a [x, s0, s1] 1
  set I0 := (P.G 0).icpt.getD (a 0) 0
  set I1 := (P.G 1).icpt.getD (a 1) 0
  set v0 := (P.G 0).slopes.getD (a 0) 0
  set v1 := (P.G 1).slopes.getD (a 1) 0
  have p0 := mul_le_mul_of_nonneg_left g0.1 (show 0 ≤ P.lam x 0 - h0 by linarith [b0.2])
  have p0' := mul_le_mul_of_nonneg_left g0.2 b0.1
  have p1 := mul_le_mul_of_nonneg_left g1.1 (show 0 ≤ P.lam x 1 - h1 by linarith [b1.2])
  have p1' := mul_le_mul_of_nonneg_left g1.2 b1.1
  have key : (P.lam x 0 - h0) * (I0 + ((P.G 0).vtx (a 0)).g * v0) +
      h0 * (I0 + ((P.G 0).vtx (a 0 + 1)).g * v0) +
      ((P.lam x 1 - h1) * (I1 + ((P.G 1).vtx (a 1)).g * v1) +
        h1 * (I1 + ((P.G 1).vtx (a 1 + 1)).g * v1)) =
      (P.lam x 0 * I0 + P.lam x 1 * I1 + (v0 * s0 + v1 * s1)) +
        v0 * (sr2fthM P x s0 s1 0 - s0) + v1 * (sr2fthM P x s0 s1 1 - s1) := by
    linear_combination v0 * e0 + v1 * e1
  linarith

theorem sr2fth_V_goal_ge {P : Sr2fthPair} (H : Sr2fthPairOK P) {a : Fin 2 → ℕ}
    (ha : Sr2fthComb P a) (j : Fin 4) :
    Sr2StateInv sr2LSlack ((sr2fthVL P a).blk j).s P.w P.w ((sr2fthVL P a).blk j).d
      (sr2stBlockK ((sr2fthVL P a).blk j)) 0 := by
  have hv : ∀ (jj : Fin 2) (i : ℕ), i < (P.G jj).rows.length →
      Sr2StateInv sr2LSlack ((P.G jj).vblk i).s P.w P.w ((P.G jj).vblk i).d
        (sr2stBlockK ((P.G jj).vblk i)) 0 := by
    intro jj i hi
    have := (sr2fth_vblk_vis (H.sub jj) hi).state
    rw [H.w_eq jj] at this
    exact this
  have h0 := ha 0; have h1 := ha 1
  unfold Sr2fthPair.nr at h0 h1
  fin_cases j
  · exact hv 0 (a 0) (by omega)
  · exact hv 0 (a 0 + 1) (by omega)
  · exact hv 1 (a 1) (by omega)
  · exact hv 1 (a 1 + 1) (by omega)

theorem sr2fth_V_d_le {P : Sr2fthPair} (H : Sr2fthPairOK P) {a : Fin 2 → ℕ}
    (ha : Sr2fthComb P a) (xs : List ℚ) (hx : sr2fthVDom P a xs) :
    (sr2fthVSpec P a).d xs ≤ (sr2fthVL P a).mix xs fun j => ((sr2fthVL P a).blk j).d := by
  have hc := sr2fth_V_convex H ha xs hx
  refine max_le ?_ (sr2fth_V_cover H ha xs hx)
  exact sr2ft_mix_ge hc fun j => (sr2fth_V_goal_ge H ha j).d_pos

theorem sr2fth_V_w {P : Sr2fthPair} (H : Sr2fthPairOK P) {a : Fin 2 → ℕ}
    (ha : Sr2fthComb P a) (xs : List ℚ) (hx : sr2fthVDom P a xs) :
    (sr2fthVSpec P a).w xs = (sr2fthVL P a).mix xs fun j => ((sr2fthVL P a).blk j).w := by
  have hc := sr2fth_V_convex H ha xs hx
  show P.w = _
  rw [show (fun j => ((sr2fthVL P a).blk j).w) = fun _ => P.w from funext (sr2fth_V_blk_w H a)]
  exact (sr2ft_mix_const hc _).symm

theorem sr2fth_V_laySpecOK {P : Sr2fthPair} (H : Sr2fthPairOK P) {a : Fin 2 → ℕ}
    (ha : Sr2fthComb P a) (hcap : Sr2CapBridgeOK) (hcross : Sr2fthCross (sr2fthVL P a)) :
    Sr2LaySpecOK (sr2fthVSpec P a) (sr2fthVL P a) := by
  have hB := sr2fth_V_blocksOK H ha hcap
  exact ⟨hB.nb_pos, hB.kind, hB.blk, hB.gate, hB.np, hB.na,
    fun xs h => (sr2fth_V_convex H ha xs h).nonneg, fun xs h => (sr2fth_V_convex H ha xs h).sum,
    fun xs h => sr2fth_V_st H ha xs h, fun xs h => sr2fth_V_w H ha xs h,
    fun xs h => sr2fth_V_d_le H ha xs h, hcross⟩

/-- The vertex node's state invariant (setup). -/
theorem sr2fth_V_inv {P : Sr2fthPair} (H : Sr2fthPairOK P) {a : Fin 2 → ℕ}
    (ha : Sr2fthComb P a) (xs : List ℚ) (hx : sr2fthVDom P a xs) :
    Sr2StateInv sr2LSlack ((sr2fthVSpec P a).st xs) P.w ((sr2fthVSpec P a).w xs)
      ((sr2fthVSpec P a).d xs) ((sr2fthVL P a).k xs) 0 := by
  have hc := sr2fth_V_convex H ha xs hx
  have hm := sr2ft_stateInv_mix hc (sr2fth_V_goal_ge H ha)
  rw [sr2ft_mix_const hc, sr2ft_mix_const hc] at hm
  rw [sr2fth_V_st H ha xs hx, sr2ft_lay_st]
  refine Sr2StateInv.sr2fth_mono_d hm (sr2fth_V_d_le H ha xs hx) (le_max_left _ _)

theorem sr2fth_V_setup {P : Sr2fthPair} (H : Sr2fthPairOK P) {a : Fin 2 → ℕ}
    (ha : Sr2fthComb P a) : Sr2StepSetup (sr2fthVSpec P a) (sr2fthVL P a) :=
  fun xs hx => ⟨P.w, 0, le_rfl, sr2fth_V_inv H ha xs hx⟩

/-- Vertex intercepts `b = (w + G)/2 − ℓ` (mixed). -/
def sr2fthVB (P : Sr2fthPair) (a : Fin 2 → ℕ) (_p _α : ℕ) (xs : List ℚ) : ℚ :=
  (sr2fthVL P a).mix xs fun j => (P.w + ((sr2fthVL P a).blk j).s.G) / 2 - P.ell

theorem sr2fth_V_ret {P : Sr2fthPair} (H : Sr2fthPairOK P) {a : Fin 2 → ℕ}
    (ha : Sr2fthComb P a) :
    ∀ xs, (sr2fthVSpec P a).dom xs → ∀ p < (sr2fthVL P a).np, ∀ α < (sr2fthVL P a).na p,
      (sr2fthVSpec P a).d xs + 3 * sr2LSlack / 4 ≤
        sr2fthVB P a p α xs + (sr2fthVL P a).gain p α xs := by
  intro xs hx p hp α hα
  simp only at hp hα
  obtain rfl : p = 0 := by omega
  obtain rfl : α = 0 := by omega
  have hc := sr2fth_V_convex H ha xs hx
  have hv : ∀ (jj : Fin 2) (i : ℕ), i < (P.G jj).rows.length →
      ((P.G jj).vblk i).d + 3 * sr2LSlack / 4 ≤ (P.w + ((P.G jj).vblk i).s.G) / 2 - P.ell +
        sr2stVisGain ((P.G jj).vblk i).s ((P.G jj).vtx i).word (1 / 2) := by
    intro jj i hi
    have h := (sr2fth_vblk_vis (H.sub jj) hi).ret
    rw [H.w_eq jj, H.ell_eq jj] at h
    simp only [sr2LVisLine, sr2LVisU, Option.isNone_some, Bool.false_eq_true, ite_false] at h
    have := sr2LSlack_pos
    unfold sr2stVisGain
    show (P.G jj).goal i + 3 * sr2LSlack / 4 ≤ _
    linarith
  have h0 := ha 0; have h1 := ha 1
  unfold Sr2fthPair.nr at h0 h1
  have hb : ∀ j, ((sr2fthVL P a).blk j).d + 3 * sr2LSlack / 4 ≤
      (P.w + ((sr2fthVL P a).blk j).s.G) / 2 - P.ell +
      ((sr2fthVL P a).alt j 0 0).gain := by
    intro j
    fin_cases j
    · exact hv 0 (a 0) (by omega)
    · exact hv 0 (a 0 + 1) (by omega)
    · exact hv 1 (a 1) (by omega)
    · exact hv 1 (a 1 + 1) (by omega)
  refine le_trans (b := ((sr2fthVL P a).mix xs fun j => ((sr2fthVL P a).blk j).d) + 3 * sr2LSlack / 4)
    (by linarith [sr2fth_V_d_le H ha xs hx]) ?_
  simp only [sr2fthVB, Sr2LaySpec.gain, Sr2LaySpec.mix, ← sr2ft_mix_add]
  rw [← sr2ft_mix_const hc (3 * sr2LSlack / 4), ← sr2ft_mix_add]
  exact sr2ft_mix_le hc.nonneg hb

/-! ## Closed forms -/

theorem sr2fth_lam_sum (P : Sr2fthPair) (x : ℚ) : P.lam x 0 + P.lam x 1 = 1 := by
  simp [Sr2fthPair.lam]

/-- The terminal state at `[x, g]`: `Σ λ_j (R_j + G_j − g, B_j − bound_j − D_j, A_j + r_j, g, X_j + r_j)`. -/
theorem sr2fth_termL_st {P : Sr2fthPair} (H : Sr2fthPairOK P) (x g : ℚ) :
    (sr2fthTermL P).st [x, g] =
      ⟨P.lam x 0 * ((P.G 0).s.R + (P.G 0).s.G) + P.lam x 1 * ((P.G 1).s.R + (P.G 1).s.G) - g,
        P.lam x 0 * ((P.G 0).s.B - (P.G 0).br.bound - (P.G 0).cut) +
          P.lam x 1 * ((P.G 1).s.B - (P.G 1).br.bound - (P.G 1).cut),
        P.lam x 0 * ((P.G 0).s.A + (P.G 0).share) + P.lam x 1 * ((P.G 1).s.A + (P.G 1).share), g,
        P.lam x 0 * ((P.G 0).s.X + (P.G 0).share) + P.lam x 1 * ((P.G 1).s.X + (P.G 1).share)⟩ := by
  have hw := (sr2fth_term_w_pos H).ne'
  have hl := sr2fth_lam_sum P x
  have w0 := H.w_eq 0; have w1 := H.w_eq 1
  simp only [Sr2LaySpec.st, sr2fth_termL_mix]
  simp only [sr2fthTermL, sr2fthTermLam, Sr2fthGrid.tblk, Sr2fthGrid.s0, Sr2Lists.child,
    Bool.false_eq_true, ite_false, ite_true, List.headD_cons, List.getD_cons_succ,
    List.getD_cons_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, w0, w1]
  have hr : g / P.w * P.w = g := div_mul_cancel₀ g hw
  congr 1
  · linear_combination (-(P.lam x 0 + P.lam x 1)) * hr - g * hl
  · ring
  · ring
  · linear_combination (P.lam x 0 + P.lam x 1) * hr + g * hl
  · ring

/-! ## Anchor aggregates and child states -/

namespace Sr2fthPair

variable (P : Sr2fthPair)

/-- Mixed `R + G` of the anchors. -/
def aR (x : ℚ) : ℚ := P.lam x 0 * ((P.G 0).s.R + (P.G 0).s.G) + P.lam x 1 * ((P.G 1).s.R + (P.G 1).s.G)
/-- Mixed `A + share`. -/
def aA (x : ℚ) : ℚ := P.lam x 0 * ((P.G 0).s.A + (P.G 0).share) + P.lam x 1 * ((P.G 1).s.A + (P.G 1).share)
/-- Mixed `B − k − cut` (vertex `B`). -/
def aB (x : ℚ) : ℚ :=
  P.lam x 0 * ((P.G 0).s.B - (P.G 0).k - (P.G 0).cut) + P.lam x 1 * ((P.G 1).s.B - (P.G 1).k - (P.G 1).cut)
/-- Mixed `X + share`. -/
def aX (x : ℚ) : ℚ := P.lam x 0 * ((P.G 0).s.X + (P.G 0).share) + P.lam x 1 * ((P.G 1).s.X + (P.G 1).share)
/-- Mixed `B − bound − cut` (terminal `A`). -/
def aT (x : ℚ) : ℚ :=
  P.lam x 0 * ((P.G 0).s.B - (P.G 0).br.bound - (P.G 0).cut) +
    P.lam x 1 * ((P.G 1).s.B - (P.G 1).br.bound - (P.G 1).cut)
/-- Mixed `bound − k` (room of the vertex words). -/
def aW (x : ℚ) : ℚ :=
  P.lam x 0 * ((P.G 0).br.bound - (P.G 0).k) + P.lam x 1 * ((P.G 1).br.bound - (P.G 1).k)

end Sr2fthPair

theorem sr2fth_termL_st' {P : Sr2fthPair} (H : Sr2fthPairOK P) (x g : ℚ) :
    (sr2fthTermL P).st [x, g] = ⟨P.aR x - g, P.aT x, P.aA x, g, P.aX x⟩ :=
  sr2fth_termL_st H x g

theorem sr2fth_VSt_eq (P : Sr2fthPair) (x s0 s1 : ℚ) :
    sr2fthVSt P [x, s0, s1] = ⟨P.aR x - (s0 + s1), P.aA x, P.aB x, P.aX x, s0 + s1⟩ := by
  have hl := sr2fth_lam_sum P x
  simp only [sr2fthVSt, sr2ftMixL, Fin.sum_univ_two, sr2fth_vst_eq, List.headD_cons,
    List.getD_cons_succ, List.getD_cons_zero, Sr2fthPair.aR, Sr2fthPair.aA, Sr2fthPair.aB,
    Sr2fthPair.aX, Sr2Lists.mk.injEq]
  refine ⟨by linear_combination (-(s0 + s1)) * hl, trivial, trivial, trivial,
    by linear_combination (s0 + s1) * hl⟩

/-- The order of the terminal node at `[x, g]` is `(w + g)/2 − ℓ`. -/
theorem sr2fth_term_d {P : Sr2fthPair} (H : Sr2fthPairOK P) (x g : ℚ) :
    (sr2fthTermSpec P).d [x, g] = (P.w + g) / 2 - P.ell := by
  have hw := (sr2fth_term_w_pos H).ne'
  have hl := sr2fth_lam_sum P x
  have w0 := H.w_eq 0; have w1 := H.w_eq 1
  have l0 := H.ell_eq 0; have l1 := H.ell_eq 1
  show ((sr2fthTermL P).mix [x, g] fun j => ((sr2fthTermL P).blk j).d) = _
  rw [sr2fth_termL_mix]
  simp only [sr2fthTermL, sr2fthTermLam, Sr2fthGrid.tblk, sr2fth_s0_G, List.headD_cons,
    List.getD_cons_succ, List.getD_cons_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, w0, w1, l0, l1,
    ite_true, Bool.false_eq_true, ite_false]
  have hr : g / P.w * P.w = g := div_mul_cancel₀ g hw
  linear_combination (P.lam x 0 + P.lam x 1) * hr / 2 + (P.w / 2 - P.ell + g / 2) * hl

/-- Mixed vertex key rate `y = Σ λ'_i k_i` of a combination. -/
def sr2fthVY (P : Sr2fthPair) (a : Fin 2 → ℕ) (xs : List ℚ) : ℚ :=
  (sr2fthVL P a).mix xs fun j => ((sr2fthVL P a).pop j 0).y

theorem sr2fth_VL_pop (P : Sr2fthPair) (a : Fin 2 → ℕ) (j : Fin 4) :
    ((sr2fthVL P a).pop j 0).t = 0 ∧ ((sr2fthVL P a).pop j 0).r = 0 ∧
      ((sr2fthVL P a).pop j 0).D = 0 ∧ ((sr2fthVL P a).alt j 0 0).u = 1 / 2 := by
  fin_cases j <;> exact ⟨rfl, rfl, rfl, rfl⟩


/-- The child of a vertex tuple. -/
theorem sr2fth_V_child (P : Sr2fthPair) (a : Fin 2 → ℕ) (N : ℕ) (es σs : List ℕ) (sw : Bool)
    {x s0 s1 : ℚ} (hxs : es.map (srExchRate N) = [x, s0, s1]) :
    sr2stChild (sr2fthVSpec P a) (sr2fthVL P a) N es σs 0 sw =
      (Sr2Lists.mk (P.aR x - (s0 + s1)) (P.aA x) (P.aB x) (P.aX x) (s0 + s1)).child
        (sr2fthVY P a [x, s0, s1]) 0 (s0 + s1 + srExchRate N σs.sum) sw 0 0 := by
  have ht : (sr2fthVL P a).mix [x, s0, s1] (fun j => ((sr2fthVL P a).pop j 0).t) = 0 := by
    simp only [Sr2LaySpec.mix, fun j => (sr2fth_VL_pop P a j).1, mul_zero, Finset.sum_const_zero]
  have hr : (sr2fthVL P a).mix [x, s0, s1] (fun j => ((sr2fthVL P a).pop j 0).r) = 0 := by
    simp only [Sr2LaySpec.mix, fun j => (sr2fth_VL_pop P a j).2.1, mul_zero, Finset.sum_const_zero]
  have hD : (sr2fthVL P a).mix [x, s0, s1] (fun j => ((sr2fthVL P a).pop j 0).D) = 0 := by
    simp only [Sr2LaySpec.mix, fun j => (sr2fth_VL_pop P a j).2.2.1, mul_zero,
      Finset.sum_const_zero]
  have hG : ((sr2fthVSpec P a).st [x, s0, s1]).G = s0 + s1 := by
    show (sr2fthVSt P _).G = _
    rw [sr2fth_VSt_eq]
  unfold sr2stChild
  simp only [hxs, ht, hr, hD, hG]
  show (sr2fthVSt P [x, s0, s1]).child _ _ _ _ _ _ = _
  rw [sr2fth_VSt_eq]
  rfl

/-- `Σ_j u_j σ_j / L = (Σσ/L)/2` at a vertex node. -/
theorem sr2fth_V_usig (P : Sr2fthPair) (a : Fin 2 → ℕ) (N : ℕ) (σs : List ℕ) (hσ : σs.length = 4) :
    (sr2fthVL P a).usig N 0 0 σs = srExchRate N σs.sum / 2 := by
  rw [← sr2fth_exch_sum4 N σs hσ]
  show ∑ j : Fin 4, ((sr2fthVL P a).alt j 0 0).u * srExchRate N (σs.getD j 0) = _
  simp only [fun j => (sr2fth_VL_pop P a j).2.2.2]
  rw [← Finset.mul_sum]; ring

/-- The vertex intercept is `(w + g)/2 − ℓ`. -/
theorem sr2fth_VB_eq {P : Sr2fthPair} (H : Sr2fthPairOK P) {a : Fin 2 → ℕ}
    (ha : Sr2fthComb P a) {x s0 s1 : ℚ} (hx : sr2fthVDom P a [x, s0, s1]) :
    sr2fthVB P a 0 0 [x, s0, s1] = (P.w + (s0 + s1)) / 2 - P.ell := by
  have hc := sr2fth_V_convex H ha _ hx
  have hst := congrArg Sr2Lists.G (sr2fth_V_st H ha _ hx)
  rw [show (sr2fthVSpec P a).st [x, s0, s1] = sr2fthVSt P [x, s0, s1] from rfl,
    sr2fth_VSt_eq] at hst
  simp only [Sr2LaySpec.st] at hst
  unfold sr2fthVB Sr2LaySpec.mix
  simp only [mul_sub, mul_div_assoc', Finset.sum_sub_distrib, mul_add, add_div,
    Finset.sum_div, Finset.sum_add_distrib]
  rw [show ∑ i, (sr2fthVL P a).lam [x, s0, s1] i * P.w / 2 = P.w / 2 by
      rw [← Finset.sum_div, ← Finset.sum_mul, hc.sum, one_mul],
    show ∑ i, (sr2fthVL P a).lam [x, s0, s1] i * P.ell = P.ell by
      rw [← Finset.sum_mul, hc.sum, one_mul],
    show ∑ i, (sr2fthVL P a).lam [x, s0, s1] i * ((sr2fthVL P a).blk i).s.G / 2 = (s0 + s1) / 2 by
      rw [← Finset.sum_div]; congr 1; exact hst.symm]
  ring

/-- The mixed vertex key rate is at most the mixed room `Σ λ (bound − k)`. -/
theorem sr2fth_VY_le {P : Sr2fthPair} (H : Sr2fthPairOK P) {a : Fin 2 → ℕ}
    (ha : Sr2fthComb P a) {xs : List ℚ} (hx : sr2fthVDom P a xs) :
    sr2fthVY P a xs ≤ P.aW (xs.headD 0) := by
  have hc := sr2fth_V_convex H ha _ hx
  obtain ⟨x, s0, s1, rfl, -⟩ := hx
  have h0 := ha 0; have h1 := ha 1
  unfold Sr2fthPair.nr at h0 h1
  have hw : ∀ (jj : Fin 2) i, i < (P.G jj).rows.length →
      ((P.G jj).vtx i).word.k ≤ (P.G jj).br.bound - (P.G jj).k := by
    intro jj i hi
    have := sr2fth_grid_wire (H.sub jj) i hi; have := sr2LSlack_pos; linarith
  have e : P.aW x = (sr2fthVL P a).mix [x, s0, s1] fun j =>
      ![(P.G 0).br.bound - (P.G 0).k, (P.G 0).br.bound - (P.G 0).k,
        (P.G 1).br.bound - (P.G 1).k, (P.G 1).br.bound - (P.G 1).k] j := by
    rw [sr2fth_VL_mix]
    simp only [sr2fthVL, sr2fthVLam, Sr2fthPair.aW, List.headD_cons, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [List.headD_cons, e]
  refine sr2ft_mix_le hc.nonneg fun j => ?_
  fin_cases j
  · exact hw 0 (a 0) (by omega)
  · exact hw 0 (a 0 + 1) (by omega)
  · exact hw 1 (a 1) (by omega)
  · exact hw 1 (a 1 + 1) (by omega)

/-- Padding bound from componentwise excesses. -/
theorem sr2fth_pad_le {c k : Sr2Lists} {u v : ℚ} (hR : c.R ≤ k.R) (hu : 0 ≤ u) (hA : c.A - k.A ≤ u)
    (hAX : (c.A - c.X) - (k.A - k.X) ≤ u) (hv : 0 ≤ v) (hB : c.B - k.B ≤ v)
    (hBG : (c.B - c.G) - (k.B - k.G) ≤ v) : sr2stPad c k ≤ u + v := by
  unfold sr2stPad
  have h1 : max 0 (c.R - k.R) ≤ 0 := max_le le_rfl (by linarith)
  have h2 : max (max 0 (c.A - k.A)) ((c.A - c.X) - (k.A - k.X)) ≤ u :=
    max_le (max_le hu hA) hAX
  have h3 : max (max 0 (c.B - k.B)) ((c.B - c.G) - (k.B - k.G)) ≤ v :=
    max_le (max_le hv hB) hBG
  linarith

theorem sr2fth_VY_nonneg {P : Sr2fthPair} (H : Sr2fthPairOK P) {a : Fin 2 → ℕ}
    (ha : Sr2fthComb P a) {xs : List ℚ} (hx : sr2fthVDom P a xs) : 0 ≤ sr2fthVY P a xs := by
  have hc := sr2fth_V_convex H ha _ hx
  refine sr2ft_mix_ge hc fun j => ?_
  have h := (sr2fth_V_goal_ge H ha j).k_pos
  have := sr2LSlack_pos
  have e : ((sr2fthVL P a).pop j 0).y = sr2stBlockK ((sr2fthVL P a).blk j) := by
    fin_cases j <;> rfl
  rw [e]; linarith

theorem sr2fth_aB_sub_aT (P : Sr2fthPair) (x : ℚ) : P.aB x - P.aT x = P.aW x := by
  simp only [Sr2fthPair.aB, Sr2fthPair.aT, Sr2fthPair.aW]; ring

theorem sr2fth_exch3 (N e0 e1 e2 : ℕ) :
    [e0, e1, e2].map (srExchRate N) = [srExchRate N e0, srExchRate N e1, srExchRate N e2] := rfl

/-- **Vertex → terminal route** (`g + Σσ/L ≤ w`): kid parameters `[e₀, e₁ + e₂ + Σσ]`, transposed.
The kid is the child with `A` lowered by `Σ λ (bound − k) − y ≥ 0`, paid by the padding. -/
theorem sr2fth_V_routeT {P : Sr2fthPair} (H : Sr2fthPairOK P) {a : Fin 2 → ℕ}
    (ha : Sr2fthComb P a) (N e0 e1 e2 : ℕ) (σs : List ℕ)
    (hx : (sr2fthVSpec P a).dom ([e0, e1, e2].map (srExchRate N))) (hσ : σs.length = 4)
    (hR : 0 ≤ (sr2stChild (sr2fthVSpec P a) (sr2fthVL P a) N [e0, e1, e2] σs 0 false).R)
    (hg : srExchRate N (e1 + e2 + σs.sum) ≤ P.w) :
    let ys := [e0, e1 + e2 + σs.sum].map (srExchRate N)
    let xs := [e0, e1, e2].map (srExchRate N)
    let K := sr2fthTermSpec P
    let c := sr2stChild (sr2fthVSpec P a) (sr2fthVL P a) N [e0, e1, e2] σs 0 true
    K.dom ys ∧ 0 ≤ (K.st ys).R ∧ K.w ys = (sr2fthVSpec P a).w xs ∧
      Sr2KidRoom (K.st ys) (K.d ys) ∧
      sr2fsF (K.st ys) - K.d ys + sr2stPad c (K.st ys) ≤
        sr2fsF c - (sr2fthVB P a 0 0 xs + (sr2fthVL P a).usig N 0 0 σs) := by
  intro ys xs K c
  rw [sr2fth_exch3] at hx
  set x := srExchRate N e0
  set s0 := srExchRate N e1
  set s1 := srExchRate N e2
  set s' := srExchRate N σs.sum
  have hxs : xs = [x, s0, s1] := rfl
  have hg2 : srExchRate N (e1 + e2 + σs.sum) = s0 + s1 + s' := by
    simp only [sr2fth_exch_add, s0, s1, s']
  have hys : ys = [x, s0 + s1 + s'] := by
    show [srExchRate N e0, srExchRate N (e1 + e2 + σs.sum)] = _; rw [hg2]
  have hVdom : sr2fthVDom P a [x, s0, s1] := hx
  obtain ⟨x', s0', s1', he, hx0, hx1, hs0, hs1, -, -⟩ := hx
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have hs' : 0 ≤ s' := sr2fth_exch_nonneg N _
  rw [hg2] at hg
  have hTd : sr2fthTermDom P [x, s0 + s1 + s'] :=
    ⟨x, _, rfl, hx0, hx1, by linarith, hg⟩
  have hKst : K.st ys = ⟨P.aR x - (s0 + s1 + s'), P.aT x, P.aA x, s0 + s1 + s', P.aX x⟩ := by
    rw [hys]; exact sr2fth_termL_st' H x _
  have hKd : K.d ys = (P.w + (s0 + s1 + s')) / 2 - P.ell := by rw [hys]; exact sr2fth_term_d H x _
  have hc : c = ⟨P.aR x - (s0 + s1 + s'), P.aB x - sr2fthVY P a [x, s0, s1], P.aA x,
      s0 + s1 + s', P.aX x⟩ := by
    show sr2stChild _ _ N [e0, e1, e2] σs 0 true = _
    rw [sr2fth_V_child P a N [e0, e1, e2] σs true (sr2fth_exch3 N e0 e1 e2)]
    simp only [Sr2Lists.child, ite_true, Sr2Lists.mk.injEq]
    refine ⟨by ring, by ring, by ring, rfl, by ring⟩
  have hc0 : (sr2stChild (sr2fthVSpec P a) (sr2fthVL P a) N [e0, e1, e2] σs 0 false).R =
      P.aR x - (s0 + s1 + s') := by
    rw [sr2fth_V_child P a N [e0, e1, e2] σs false (sr2fth_exch3 N e0 e1 e2)]
    simp only [Sr2Lists.child, Bool.false_eq_true, ite_false]; ring
  rw [hc0] at hR
  have hY := sr2fth_VY_le H ha hVdom
  simp only [List.headD_cons] at hY
  have hW := sr2fth_aB_sub_aT P x
  have hB := sr2fth_VB_eq H ha hVdom
  have hU := sr2fth_V_usig P a N σs hσ
  obtain ⟨pa, t, hI⟩ := sr2fth_term_inv H hTd
  have hroom := sr2fth_kidRoom_of_inv hI sr2LSlack_pos.le
  refine ⟨by rw [hys]; exact hTd, by rw [hKst]; exact hR, ?_, ?_, ?_⟩
  · show (sr2fthTermSpec P).w ys = P.w
    rw [hys]; exact sr2fth_term_w H hTd
  · rw [hys]; exact hroom
  · have hpad := sr2fth_pad_le (c := c) (k := K.st ys) (u := P.aB x - sr2fthVY P a [x, s0, s1] - P.aT x)
      (v := 0) (by rw [hc, hKst]) (by linarith) (by rw [hc, hKst]) (by rw [hc, hKst]; linarith)
      le_rfl (by rw [hc, hKst]; simp) (by rw [hc, hKst]; simp)
    rw [hxs, hB, hU]
    rw [hc, hKst] at hpad ⊢
    rw [hKd]
    unfold sr2fsF
    simp only at hpad ⊢
    linarith

/-! ## The direct leaf below a vertex node -/

/-- Numeric side conditions of a pair (checked on the certificate data): `ℓ ≥ 0` and
`w + (bound − k) ≤ 3/4` at both anchors. -/
def Sr2fthBig (P : Sr2fthPair) : Prop :=
  0 ≤ P.ell ∧ ∀ j, P.w + ((P.G j).br.bound - (P.G j).k) ≤ 3 / 4

/-- Anchor facts from the checked vertex and terminal states. -/
theorem sr2fth_anchor_facts {P : Sr2fthPair} (H : Sr2fthPairOK P) (j : Fin 2) :
    0 ≤ (P.G j).s.X + (P.G j).share ∧ (P.G j).s.X + (P.G j).share ≤ 1 / 3 ∧
      3 / 4 ≤ (P.G j).s.A + (P.G j).share ∧ 3 / 4 ≤ (P.G j).s.B - (P.G j).br.bound - (P.G j).cut ∧
      0 < P.w ∧ P.w ≤ 1 / 3 := by
  have h2 := (sr2fth_grid_shape (H.sub j)).1
  have hv := (sr2fth_vblk_vis (H.sub j) (i := 0) (by omega)).state
  have ht := (sr2fth_tblk_vis H j false).state
  have hσ := sr2LSlack_pos
  have hw := H.w_eq j
  have hX := hv.X_nonneg; have hXl := hv.X_le; have hA := hv.A_gt; have hwl := hv.w_lt
  have hTA := ht.A_gt
  simp only [Sr2fthGrid.vblk, sr2fth_vst_eq] at hX hXl hA hwl
  simp only [Sr2fthGrid.tblk, Sr2fthGrid.s0, Sr2Lists.child, ite_true, Bool.false_eq_true,
    ite_false] at hTA
  rw [hw] at hXl hwl
  refine ⟨hX, by linarith, by linarith, by linarith, sr2fth_term_w_pos H, by linarith⟩

theorem sr2fth_agg_facts {P : Sr2fthPair} (H : Sr2fthPairOK P) (hbig : Sr2fthBig P) {x : ℚ}
    (hx0 : P.x0 ≤ x) (hx1 : x ≤ P.x1) :
    0 ≤ P.aX x ∧ P.aX x ≤ P.aA x ∧ 3 / 4 ≤ P.aT x ∧ P.w + P.aW x ≤ P.aT x := by
  obtain ⟨hl, hs⟩ := sr2fth_lam_convex H.lt hx0 hx1
  obtain ⟨a0, a1, a2, a3, -, -⟩ := sr2fth_anchor_facts H 0
  obtain ⟨b0, b1, b2, b3, -, -⟩ := sr2fth_anchor_facts H 1
  have c0 := hbig.2 0; have c1 := hbig.2 1
  have l0 := hl 0; have l1 := hl 1
  have e : P.w = P.lam x 0 * P.w + P.lam x 1 * P.w := by rw [← add_mul, hs, one_mul]
  have p0 := mul_le_mul_of_nonneg_left (show P.w + ((P.G 0).br.bound - (P.G 0).k) ≤
    (P.G 0).s.B - (P.G 0).br.bound - (P.G 0).cut by linarith) l0
  have p1 := mul_le_mul_of_nonneg_left (show P.w + ((P.G 1).br.bound - (P.G 1).k) ≤
    (P.G 1).s.B - (P.G 1).br.bound - (P.G 1).cut by linarith) l1
  unfold Sr2fthPair.aX Sr2fthPair.aA Sr2fthPair.aT Sr2fthPair.aW
  refine ⟨by positivity, by nlinarith, by nlinarith, by nlinarith⟩

/-- State of the vertex leaf at `[x, s₀, s₁, s']` (`g₂ = s₀ + s₁ + s'`): the child with `B`
lowered to the terminal `A` (`Σ λ (B − bound − cut)`) and `G = min(g₂, B)`. -/
def sr2fthVLeafSt (P : Sr2fthPair) (ys : List ℚ) : Sr2Lists :=
  let x := ys.headD 0
  let g2 := ys.getD 1 0 + ys.getD 2 0 + ys.getD 3 0
  ⟨P.aR x - g2, P.aA x, P.aT x, P.aX x, min g2 (P.aT x)⟩

/-- The direct leaf below the vertex nodes (`g₂ ≥ w`). -/
def sr2fthVLeaf (P : Sr2fthPair) : Sr2NodeSpec where
  dom := fun ys => ∃ x s0 s1 s', ys = [x, s0, s1, s'] ∧ P.x0 ≤ x ∧ x ≤ P.x1 ∧ 0 ≤ s0 ∧ 0 ≤ s1 ∧
    0 ≤ s' ∧ P.w ≤ s0 + s1 + s' ∧ s0 + s1 + s' ≤ P.aR x ∧ s0 + s1 + s' ≤ P.aA x
  st := sr2fthVLeafSt P
  w := fun _ => P.w
  d := fun ys => (sr2fthVLeafSt P ys).G

theorem sr2fth_VLeaf_direct {P : Sr2fthPair} (H : Sr2fthPairOK P) (hbig : Sr2fthBig P) :
    Sr2DirectOK (sr2fthVLeaf P) := by
  rintro ys ⟨x, s0, s1, s', rfl, hx0, hx1, hs0, hs1, hs', hw, hR, hA⟩
  obtain ⟨f0, f1, f2, f3⟩ := sr2fth_agg_facts H hbig hx0 hx1
  obtain ⟨-, -, -, -, hw0, hw1⟩ := sr2fth_anchor_facts H 0
  simp only [sr2fthVLeaf, sr2fthVLeafSt, List.headD_cons, List.getD_cons_succ,
    List.getD_cons_zero]
  have m1 := min_le_left (s0 + s1 + s') (P.aT x)
  have m2 := min_le_right (s0 + s1 + s') (P.aT x)
  have m3 : 0 ≤ min (s0 + s1 + s') (P.aT x) := le_min (by linarith) (by linarith)
  refine ⟨by linarith, f0, f1, m3, by linarith, m2, hw0.le, hw1.trans (by norm_num), le_rfl⟩

/-- **Vertex → leaf route** (`g + Σσ/L ≥ w`): kid parameters `es ++ [Σσ]`, unswapped. -/
theorem sr2fth_V_routeLeaf {P : Sr2fthPair} (H : Sr2fthPairOK P) (hbig : Sr2fthBig P)
    {a : Fin 2 → ℕ} (ha : Sr2fthComb P a) (N e0 e1 e2 : ℕ) (σs : List ℕ)
    (hx : (sr2fthVSpec P a).dom ([e0, e1, e2].map (srExchRate N))) (hσ : σs.length = 4)
    (hR : 0 ≤ (sr2stChild (sr2fthVSpec P a) (sr2fthVL P a) N [e0, e1, e2] σs 0 false).R)
    (hG : (sr2stChild (sr2fthVSpec P a) (sr2fthVL P a) N [e0, e1, e2] σs 0 false).G ≤
        (sr2stChild (sr2fthVSpec P a) (sr2fthVL P a) N [e0, e1, e2] σs 0 false).B ∧
      (sr2stChild (sr2fthVSpec P a) (sr2fthVL P a) N [e0, e1, e2] σs 0 false).G ≤
        (sr2stChild (sr2fthVSpec P a) (sr2fthVL P a) N [e0, e1, e2] σs 0 false).A)
    (hg : P.w ≤ srExchRate N (e1 + e2 + σs.sum)) :
    let ys := [e0, e1, e2, σs.sum].map (srExchRate N)
    let xs := [e0, e1, e2].map (srExchRate N)
    let K := sr2fthVLeaf P
    let c := sr2stChild (sr2fthVSpec P a) (sr2fthVL P a) N [e0, e1, e2] σs 0 false
    K.dom ys ∧ 0 ≤ (K.st ys).R ∧ K.w ys = (sr2fthVSpec P a).w xs ∧
      Sr2KidRoom (K.st ys) (K.d ys) ∧
      sr2fsF (K.st ys) - K.d ys + sr2stPad c (K.st ys) ≤
        sr2fsF c - (sr2fthVB P a 0 0 xs + (sr2fthVL P a).usig N 0 0 σs) := by
  intro ys xs K c
  rw [sr2fth_exch3] at hx
  set x := srExchRate N e0
  set s0 := srExchRate N e1
  set s1 := srExchRate N e2
  set s' := srExchRate N σs.sum
  have hxs : xs = [x, s0, s1] := rfl
  have hys : ys = [x, s0, s1, s'] := rfl
  have hg2 : srExchRate N (e1 + e2 + σs.sum) = s0 + s1 + s' := by
    simp only [sr2fth_exch_add, s0, s1, s']
  have hVdom : sr2fthVDom P a [x, s0, s1] := hx
  obtain ⟨x', s0', s1', he, hx0, hx1, hs0, hs1, -, -⟩ := hx
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have hs' : 0 ≤ s' := sr2fth_exch_nonneg N _
  rw [hg2] at hg
  have hc : c = ⟨P.aR x - (s0 + s1 + s'), P.aA x, P.aB x - sr2fthVY P a [x, s0, s1],
      P.aX x, s0 + s1 + s'⟩ := by
    show sr2stChild _ _ N [e0, e1, e2] σs 0 false = _
    rw [sr2fth_V_child P a N [e0, e1, e2] σs false (sr2fth_exch3 N e0 e1 e2)]
    simp only [Sr2Lists.child, Bool.false_eq_true, ite_false, Sr2Lists.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring, rfl⟩
  have hc' : sr2stChild (sr2fthVSpec P a) (sr2fthVL P a) N [e0, e1, e2] σs 0 false = _ := hc
  rw [hc'] at hR hG
  simp only at hR hG
  obtain ⟨hGB, hGA⟩ := hG
  have hY := sr2fth_VY_le H ha hVdom
  simp only [List.headD_cons] at hY
  have hW := sr2fth_aB_sub_aT P x
  have hB := sr2fth_VB_eq H ha hVdom
  have hU := sr2fth_V_usig P a N σs hσ
  obtain ⟨f0, f1, f2, f3⟩ := sr2fth_agg_facts H hbig hx0 hx1
  have hKdom : K.dom ys := ⟨x, s0, s1, s', hys, hx0, hx1, hs0, hs1, hs', hg, by linarith, hGA⟩
  have hdir := sr2fth_VLeaf_direct H hbig ys hKdom
  have hKst : K.st ys = ⟨P.aR x - (s0 + s1 + s'), P.aA x, P.aT x, P.aX x,
      min (s0 + s1 + s') (P.aT x)⟩ := by
    rw [hys]; rfl
  have hKd : K.d ys = min (s0 + s1 + s') (P.aT x) := by rw [hys]; rfl
  obtain ⟨dR, dX, dXA, dG, dGA, dGB, -, -, -⟩ := hdir
  refine ⟨hKdom, dR, rfl, ?_, ?_⟩
  · rw [hKd]; rw [hKst] at dR dX dXA dG dGA dGB ⊢
    exact sr2fth_kidRoom_direct dR dX (by simp only at dXA dX ⊢; linarith) dG dGA dGB
  · have m1 := min_le_left (s0 + s1 + s') (P.aT x)
    have hpad := sr2fth_pad_le (c := c) (k := K.st ys) (u := 0)
      (v := P.aW x - sr2fthVY P a [x, s0, s1])
      (by rw [hc, hKst]) le_rfl (by rw [hc, hKst]; simp) (by rw [hc, hKst]; simp)
      (by linarith) (by rw [hc, hKst]; simp only; linarith) (by rw [hc, hKst]; simp only; linarith)
    have hmin : (P.w + (s0 + s1)) / 2 - P.ell + s' / 2 ≤ min (s0 + s1 + s') (P.aT x) := by
      have hell := hbig.1
      have hY0 := sr2fth_VY_nonneg H ha hVdom
      refine le_min (by linarith) (by linarith)
    rw [hxs, hB, hU]
    rw [hc, hKst] at hpad ⊢
    rw [hKd]
    unfold sr2fsF
    simp only at hpad ⊢
    linarith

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
# Shared-rows 2.8532298: the root step of a turn family (`ModSr2FamTreeTurnRoot`)

The root of the schedule tree of a turn family `f < 4` is the anchor mixture of concise §7:
- two affine blocks, one per anchor, at the anchor states `(1 − x_j, 1 − ν, 1/c, x_j, 0)`;
- weights `(1 − T(x), T(x))` with `T(x) = (x − x₀)/(x₁ − x₀)`;
- two populations (main and pure) with one alternative each, at the family powers.

This file proves, generically in the family:
- the layout spec, `sr2ft_turnRoot_laySpecOK`;
- the setup estimate, `sr2ft_turnRoot_setup`;
- the return (6), `sr2ft_turnRoot_ret`.
The return uses the intercepts `b p = Σ λ_j base_j.p`.

All of them take the family facts `Sr2ftTurnFam f pw br inner a0 a1` as a hypothesis.
`sr2ft_turnFam_of` derives those facts from the certificate, given only the gate facts and the
nonnegativity of the anchor tags.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- Interpolation proportion of `x` between two anchors. -/
def sr2ftT (x0 x1 x : ℚ) : ℚ := (x - x0) / (x1 - x0)

/-- The affine block of a turn anchor. -/
def sr2ftTurnBlk (pw : ℚ × ℚ) (a : Sr2TurnAnchor) : Sr2Block :=
  ⟨srCert2.anchorState a.x, srCert2.p / srCert2.c, a.w, a.d, .affine a.aff pw⟩

/-- Root weights `(1 − T, T)`. -/
def sr2ftTurnLam (a0 a1 : Sr2TurnAnchor) (xs : List ℚ) : Fin 2 → ℚ :=
  ![1 - sr2ftT a0.x a1.x (xs.headD 0), sr2ftT a0.x a1.x (xs.headD 0)]

/-- The root layout of a turn family. -/
@[reducible] def sr2ftTurnRootL (pw : ℚ × ℚ) (a0 a1 : Sr2TurnAnchor) : Sr2LaySpec where
  kind := .affine
  nb := 2
  lam := sr2ftTurnLam a0 a1
  blk := ![sr2ftTurnBlk pw a0, sr2ftTurnBlk pw a1]
  np := 2
  na := fun _ => 1
  sel := fun _ α _ => α


/-- The facts about a turn family used by the root step. -/
structure Sr2ftTurnFam (f : Fin 6) (pw : ℚ × ℚ) (br : List Sr2Mode) (inner : Sr2Inner)
    (a0 a1 : Sr2TurnAnchor) : Prop where
  ok0 : Sr2TurnAnchorOK sr2LSlack sr2LBillCap srCert2 pw br inner a0
  ok1 : Sr2TurnAnchorOK sr2LSlack sr2LBillCap srCert2 pw br inner a1
  x0 : a0.x = srFamAnchorL2 f
  x1 : a1.x = srFamAnchorR2 f
  w0 : a0.w = srFamAnchorW0_2 f
  w1 : a1.w = srFamAnchorW1_2 f
  d0 : a0.d = srFamAnchorD0_2 f
  d1 : a1.d = srFamAnchorD1_2 f
  lt : srFamAnchorL2 f < srFamAnchorR2 f
  stop : srFamStop2 f ≤ srFamAnchorR2 f
  t0 : 0 ≤ a0.aff.t
  t1 : 0 ≤ a1.aff.t
  gate0 : Sr2laGateOK (sr2ftTurnBlk pw a0)
  gate1 : Sr2laGateOK (sr2ftTurnBlk pw a1)

theorem sr2ft_cert_nu : srCert2.nu = srNu2 := (srCert2_params).2.2.2.2.1
theorem sr2ft_cert_c : srCert2.c = srC2 := (srCert2_params).2.2.2.1

theorem sr2ft_cert_invc : 1 / srCert2.c = 1 + srJ2 := by
  rw [sr2ft_cert_c]; norm_num [srC2, srJ2]

theorem sr2ftFam_mem (f : Fin 6) : srCert2Fam f ∈ srCert2.families := by
  unfold srCert2Fam
  have h : f.val < srCert2.families.length := by rw [srCert2_families_length]; exact f.isLt
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

/-- The family facts from the certificate. -/
theorem sr2ft_turnFam_of {f : Fin 6} {pw : ℚ × ℚ} {br : List Sr2Mode} {inner : Sr2Inner}
    {a0 a1 : Sr2TurnAnchor} (hk : (srCert2Fam f).kind = .turn pw br inner a0 a1)
    (t0 : 0 ≤ a0.aff.t) (t1 : 0 ≤ a1.aff.t)
    (g0 : Sr2laGateOK (sr2ftTurnBlk pw a0)) (g1 : Sr2laGateOK (sr2ftTurnBlk pw a1)) :
    Sr2ftTurnFam f pw br inner a0 a1 := by
  obtain ⟨ok0, ok1⟩ := sr2LS_cert_turn _ (sr2ftFam_mem f) pw br inner a0 a1 hk
  obtain ⟨hs, h1, h2, h3, h4, h5, h6⟩ := srCert2_fam_params f
  rw [hk] at h1 h2 h3 h4 h5 h6
  have hlt : srFamAnchorL2 f < srFamAnchorR2 f := by
    fin_cases f <;> norm_num [srFamAnchorR2, srFamAnchorL2]
  have hst : srFamStop2 f ≤ srFamAnchorR2 f := by
    fin_cases f <;> norm_num [srFamAnchorR2, srFamStop2]
  exact ⟨ok0, ok1, h1, h2, h3, h4, h5, h6, hlt, hst, t0, t1, g0, g1⟩

/-- The root mixture is a two-term sum. -/
theorem sr2ftTurnRootL_mix (pw : ℚ × ℚ) (a0 a1 : Sr2TurnAnchor) (xs : List ℚ) (g : Fin 2 → ℚ) :
    (sr2ftTurnRootL pw a0 a1).mix xs g =
      (1 - sr2ftT a0.x a1.x (xs.headD 0)) * g 0 + sr2ftT a0.x a1.x (xs.headD 0) * g 1 := by
  show ∑ j : Fin 2, sr2ftTurnLam a0 a1 xs j * g j = _
  rw [Fin.sum_univ_two]; rfl

theorem sr2ftTurnRootL_lamsum (pw : ℚ × ℚ) (a0 a1 : Sr2TurnAnchor) (xs : List ℚ) :
    ∑ j, (sr2ftTurnRootL pw a0 a1).lam xs j = 1 := by
  show ∑ j : Fin 2, sr2ftTurnLam a0 a1 xs j = _
  rw [Fin.sum_univ_two]; simp [sr2ftTurnLam]

section
variable {f : Fin 6} {pw : ℚ × ℚ} {br : List Sr2Mode} {inner : Sr2Inner} {a0 a1 : Sr2TurnAnchor}

theorem sr2ft_turnRoot_convex (H : Sr2ftTurnFam f pw br inner a0 a1) (xs : List ℚ)
    (hx : (sr2fsFamSpec f).dom xs) : Sr2ftConvex ((sr2ftTurnRootL pw a0 a1).lam xs) := by
  obtain ⟨x, rfl, hl, hr⟩ := hx
  have hr' := hr.trans H.stop
  have hpos : 0 < a1.x - a0.x := by rw [H.x0, H.x1]; linarith [H.lt]
  have hT0 : 0 ≤ sr2ftT a0.x a1.x x := div_nonneg (by rw [H.x0]; linarith) hpos.le
  have hT1 : sr2ftT a0.x a1.x x ≤ 1 :=
    (div_le_one hpos).2 (by rw [H.x0, H.x1]; linarith)
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> simp [sr2ftTurnRootL, sr2ftTurnLam] <;> linarith
  · exact sr2ftTurnRootL_lamsum pw a0 a1 _

/-- The interpolation identities at `x` (state, order, saving). -/
theorem sr2ft_turnRoot_interp (H : Sr2ftTurnFam f pw br inner a0 a1) (x : ℚ) :
    (sr2fsFamSpec f).st [x] = (sr2ftTurnRootL pw a0 a1).st [x] ∧
    (sr2fsFamSpec f).w [x] =
      (sr2ftTurnRootL pw a0 a1).mix [x] (fun j => ((sr2ftTurnRootL pw a0 a1).blk j).w) ∧
    (sr2fsFamSpec f).d [x] =
      (sr2ftTurnRootL pw a0 a1).mix [x] (fun j => ((sr2ftTurnRootL pw a0 a1).blk j).d) := by
  have hne : srFamAnchorR2 f - srFamAnchorL2 f ≠ 0 := by linarith [H.lt]
  simp only [Sr2LaySpec.st, sr2ftTurnRootL_mix]
  simp only [sr2fsFamSpec, sr2ftTurnRootL,
    List.headD_cons, sr2ftT, H.x0, H.x1, sr2ftTurnBlk, SrCert2.anchorState,
    Matrix.cons_val_zero, Matrix.cons_val_one, sr2ft_cert_nu, sr2ft_cert_invc, srFamOrder2,
    srFamSaving2, H.w0, H.w1, H.d0, H.d1]
  refine ⟨?_, ?_, ?_⟩
  · congr 1 <;> field_simp <;> ring
  · field_simp; ring
  · field_simp; ring

theorem sr2ft_turnRoot_laySpecOK (H : Sr2ftTurnFam f pw br inner a0 a1)
    (hcross : ∀ j, ((sr2ftTurnRootL pw a0 a1).blk j).s.G +
      sr2stCrossCap ((sr2ftTurnRootL pw a0 a1).blk j) + sr2LSlack ≤
        ((sr2ftTurnRootL pw a0 a1).blk j).s.A) :
    Sr2LaySpecOK (sr2fsFamSpec f) (sr2ftTurnRootL pw a0 a1) := by
  refine ⟨Nat.two_pos, fun j => Or.inl ?_, fun j => ?_, fun j => ?_, fun j => ?_,
    fun j p hp α hα => ?_, fun xs hx => (sr2ft_turnRoot_convex H xs hx).nonneg,
    fun xs hx => (sr2ft_turnRoot_convex H xs hx).sum, ?_, ?_, ?_, hcross⟩
  · fin_cases j <;> rfl
  · fin_cases j
    · have := H.ok0.affine; exact this
    · have := H.ok1.affine; exact this
  · fin_cases j
    · exact H.gate0
    · exact H.gate1
  · fin_cases j <;> rfl
  · simp only [sr2ftTurnRootL] at hp hα ⊢
    fin_cases j <;> interval_cases p <;> simpa [Sr2LaySpec.pop, sr2stBlockPops, sr2ftTurnBlk] using hα
  · rintro xs ⟨x, rfl, -⟩; exact (sr2ft_turnRoot_interp H x).1
  · rintro xs ⟨x, rfl, -⟩; exact (sr2ft_turnRoot_interp H x).2.1
  · rintro xs ⟨x, rfl, -⟩; exact (sr2ft_turnRoot_interp H x).2.2.le

theorem sr2ft_turnRoot_setup (H : Sr2ftTurnFam f pw br inner a0 a1) :
    Sr2StepSetup (sr2fsFamSpec f) (sr2ftTurnRootL pw a0 a1) := by
  refine sr2ft_setup_of (sr2ft_turnRoot_convex H) ?_ ?_ ?_ fun j => ?_
  · rintro xs ⟨x, rfl, -⟩; exact (sr2ft_turnRoot_interp H x).1
  · rintro xs ⟨x, rfl, -⟩; exact (sr2ft_turnRoot_interp H x).2.1
  · rintro xs ⟨x, rfl, -⟩; exact (sr2ft_turnRoot_interp H x).2.2
  · fin_cases j
    · exact ⟨_, _, H.t0, H.ok0.state⟩
    · exact ⟨_, _, H.t1, H.ok1.state⟩


end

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
# Shared-rows 2.8532298: the root level of the high families (`ModSr2FamTreeHighRoot`)

* **Selection** (`sr2fthSel`): the segment combination of the grid rule. Grid `j` uses its
  horizontal segment when the coordinate is shortened (`s_j > λ_j q_j`). Otherwise it uses the
  first segment whose upper knot is at least the mass `M_j` (`sr2fthSeg`). With `g ≤ Σ λ e`
  this satisfies the vertex domain (`sr2fth_sel_dom`).
* **Grid ends**: top knot = `top`, last slope `0`, plateau `b_last ≤ top − σ`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## Grid ends -/

theorem sr2fth_getLast?_eq {α : Type} {l : List α} {a : α} (h : l.getLast? = some a)
    (hl : 0 < l.length) : l[l.length - 1]'(by omega) = a := by
  rw [List.getLast?_eq_getElem?] at h
  simpa [List.getElem?_eq_getElem (show l.length - 1 < l.length by omega)] using h

theorem sr2fth_e_top {P : Sr2fthPair} (H : Sr2fthPairOK P) (j : Fin 2) :
    P.e j = (P.G j).top := by
  obtain ⟨h1, -, h3, -, -, -⟩ := (sr2fth_grid_sound (H.sub j)).shape
  have h1 : 2 ≤ (P.G j).rows.length := h1
  have h3 : ((P.G j).rows.map (·.g)).getLast? = some (P.G j).top := h3
  have := sr2fth_getLast?_eq h3 (by simp; omega)
  unfold Sr2fthPair.e Sr2fthPair.kn Sr2fthPair.nr
  rw [sr2fth_vtx_g (by omega)]
  simpa using this

theorem sr2fth_slope_last {P : Sr2fthPair} (H : Sr2fthPairOK P) (j : Fin 2) :
    P.slope j (P.nr j - 2) = 0 := by
  obtain ⟨h1, -, -, h4, -, -⟩ := (sr2fth_grid_sound (H.sub j)).shape
  have h1 : 2 ≤ (P.G j).rows.length := h1
  have h4 : ((P.G j).rows.dropLast.map (·.t)).getLast? = some 0 := h4
  have hl : ((P.G j).rows.dropLast.map (·.t)).length = P.nr j - 1 := by
    simp [Sr2fthPair.nr]
  have := sr2fth_getLast?_eq h4 (by rw [hl]; unfold Sr2fthPair.nr; omega)
  unfold Sr2fthPair.slope
  rw [List.getD_eq_getElem _ _ (by
    show P.nr j - 2 < ((P.G j).rows.dropLast.map (·.t)).length
    rw [hl]; unfold Sr2fthPair.nr; omega)]
  have e : P.nr j - 2 = ((P.G j).rows.dropLast.map (·.t)).length - 1 := by
    rw [hl]; unfold Sr2fthPair.nr; omega
  simp only [e]
  exact this

theorem sr2fth_plateau {P : Sr2fthPair} (H : Sr2fthPairOK P) (j : Fin 2) :
    P.icpt j (P.nr j - 2) ≤ P.e j - sr2LSlack := by
  have hp : sr2LSlack ≤ (P.G j).top - (P.G j).icpt.getLastD 0 :=
    (sr2fth_grid_sound (H.sub j)).plateau
  rw [sr2fth_e_top H j]
  have hl : (P.G j).icpt.length = P.nr j - 1 := by
    simp [Sr2fthGrid.icpt, Sr2fthGrid.slopes, Sr2fthPair.nr]
  have hlast : (P.G j).icpt.getLastD 0 = P.icpt j (P.nr j - 2) := by
    unfold Sr2fthPair.icpt
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
      List.getD_eq_getElem?_getD, hl, Nat.sub_sub]
  rw [← hlast]; linarith

/-! ## Selection of the segment combination -/

/-- First segment `i ≥ i₀` (at most `i₀ + fuel`) whose upper knot bounds the mass `M`. -/
def sr2fthSegAux (P : Sr2fthPair) (j : Fin 2) (x M : ℚ) : ℕ → ℕ → ℕ
  | i, 0 => i
  | i, fuel + 1 => if M ≤ P.lam x j * P.kn j (i + 1) then i else sr2fthSegAux P j x M (i + 1) fuel

/-- Segment of grid `j` containing the mass `M` (the last one if none). -/
def sr2fthSeg (P : Sr2fthPair) (j : Fin 2) (x M : ℚ) : ℕ := sr2fthSegAux P j x M 0 (P.nr j - 2)

theorem sr2fth_segAux_spec (P : Sr2fthPair) (j : Fin 2) (x M : ℚ) :
    ∀ fuel i, (i = 0 ∨ P.lam x j * P.kn j i < M) →
      let r := sr2fthSegAux P j x M i fuel
      i ≤ r ∧ r ≤ i + fuel ∧ (r = 0 ∨ P.lam x j * P.kn j r < M) ∧
        (r < i + fuel → M ≤ P.lam x j * P.kn j (r + 1))
  | 0, i, h => by simp [sr2fthSegAux]; exact h
  | fuel + 1, i, h => by
    simp only [sr2fthSegAux]
    split_ifs with hM
    · exact ⟨le_rfl, by omega, h, fun _ => hM⟩
    · push Not at hM
      obtain ⟨a, b, c, d⟩ := sr2fth_segAux_spec P j x M fuel (i + 1) (Or.inr hM)
      exact ⟨by omega, by omega, c, fun hr => d (by omega)⟩

/-- **Segment property**: `λ k_r ≤ M ≤ λ k_{r+1}` for `0 ≤ M ≤ λ e`. -/
theorem sr2fth_seg_spec {P : Sr2fthPair} (H : Sr2fthPairOK P) (j : Fin 2) {x M : ℚ}
    (hx0 : P.x0 ≤ x) (hx1 : x ≤ P.x1) (hM0 : 0 ≤ M) (hMe : M ≤ P.lam x j * P.e j) :
    sr2fthSeg P j x M + 1 < P.nr j ∧
      P.lam x j * P.kn j (sr2fthSeg P j x M) ≤ M ∧
      M ≤ P.lam x j * P.kn j (sr2fthSeg P j x M + 1) := by
  have h2 := sr2fth_nr_ge H j
  obtain ⟨-, b, c, d⟩ := sr2fth_segAux_spec P j x M (P.nr j - 2) 0 (Or.inl rfl)
  unfold sr2fthSeg
  refine ⟨by omega, ?_, ?_⟩
  · rcases c with c | c
    · rw [c, sr2fth_kn_zero H j, mul_zero]; exact hM0
    · exact c.le
  · rcases Nat.lt_or_ge (sr2fthSegAux P j x M 0 (P.nr j - 2)) (0 + (P.nr j - 2)) with h | h
    · exact d h
    · have : sr2fthSegAux P j x M 0 (P.nr j - 2) + 1 = P.nr j - 1 := by omega
      rw [this]; exact hMe

/-- The selected combination at `[x, s₀, s₁]`. -/
def sr2fthSel (P : Sr2fthPair) (x s0 s1 : ℚ) (j : Fin 2) : ℕ :=
  if ![s0, s1] j ≤ P.lam x j * P.q j then sr2fthSeg P j x (sr2fthM P x s0 s1 j) else P.nr j - 2

/-- **The selection serves the vertex node.** -/
theorem sr2fth_sel_dom {P : Sr2fthPair} (H : Sr2fthPairOK P) {x s0 s1 : ℚ} (hx0 : P.x0 ≤ x)
    (hx1 : x ≤ P.x1) (hs0 : 0 ≤ s0) (hs1 : 0 ≤ s1)
    (hg : s0 + s1 ≤ P.lam x 0 * P.e 0 + P.lam x 1 * P.e 1) :
    Sr2fthComb P (sr2fthSel P x s0 s1) ∧ sr2fthVDom P (sr2fthSel P x s0 s1) [x, s0, s1] := by
  obtain ⟨hMb, -, -⟩ := sr2fth_M_props H hx0 hx1 hs0 hs1 hg
  obtain ⟨hl, -⟩ := sr2fth_lam_convex H.lt hx0 hx1
  have hs : ∀ j, 0 ≤ ![s0, s1] j := fun j => by fin_cases j <;> simpa
  have key : ∀ j, sr2fthSel P x s0 s1 j + 1 < P.nr j ∧
      P.lam x j * P.kn j (sr2fthSel P x s0 s1 j) ≤ sr2fthM P x s0 s1 j ∧
      sr2fthM P x s0 s1 j ≤ P.lam x j * P.kn j (sr2fthSel P x s0 s1 j + 1) ∧
      0 ≤ P.slope j (sr2fthSel P x s0 s1 j) * (sr2fthM P x s0 s1 j - ![s0, s1] j) := by
    intro j
    have h2 := sr2fth_nr_ge H j
    have hm0 : 0 ≤ sr2fthMm P x s0 s1 j :=
      le_min (hs j) (mul_nonneg (hl j) (sr2fth_q_nonneg H j))
    unfold sr2fthSel
    split_ifs with hq
    · have hmin : sr2fthMm P x s0 s1 j = ![s0, s1] j := min_eq_left hq
      obtain ⟨a, b, c⟩ := sr2fth_seg_spec H j hx0 hx1 (hm0.trans (hMb j).1) (hMb j).2
      refine ⟨a, b, c, mul_nonneg (sr2fth_slope_mem H j a).1 ?_⟩
      have := (hMb j).1; rw [hmin] at this; linarith
    · push Not at hq
      have hmin : sr2fthMm P x s0 s1 j = P.lam x j * P.q j := min_eq_right hq.le
      refine ⟨by omega, ?_, ?_, ?_⟩
      · have := (hMb j).1; rw [hmin] at this; exact this
      · have := (hMb j).2
        unfold Sr2fthPair.e at this
        rwa [show P.nr j - 2 + 1 = P.nr j - 1 by omega]
      · rw [sr2fth_slope_last H j, zero_mul]
  exact ⟨fun j => (key j).1, x, s0, s1, rfl, hx0, hx1, hs0, hs1, hg, fun j => (key j).2⟩

/-! ## The nested root -/

/-- The nested block of a high anchor. -/
def sr2fthRootBlk (grouped : Bool) (a : Sr2HighAnchor) : Sr2Block :=
  ⟨srCert2.anchorState a.x, srCert2.p / srCert2.c, a.w, a.d,
    .nested (srCert2.p / srCert2.c) a grouped⟩

/-- The population of a nested block towards grid `G`. -/
def sr2fthPop (G : Sr2fthGrid) : Sr2PopVal :=
  ⟨G.k, 0, G.share, G.cut, G.slopes.map fun u => ⟨u, G.score.eval u - G.pen⟩⟩

/-- Number of slopes of grid 1 of the pair of population `p`. -/
def sr2fthN1 (Pp : ℕ → Sr2fthPair) (p : ℕ) : ℕ := (Pp p).nr 1 - 1

/-- Root weights `(1 − T, T)`. -/
def sr2fthRootLam (a0 a1 : Sr2HighAnchor) (xs : List ℚ) : Fin 2 → ℚ :=
  ![1 - sr2ftT a0.x a1.x (xs.headD 0), sr2ftT a0.x a1.x (xs.headD 0)]

/-- The root layout: two nested blocks; combination `α` of population `p` is the pair of
segments `(α / n₁, α % n₁)`. -/
@[reducible] def sr2fthRootL (grouped : Bool) (a0 a1 : Sr2HighAnchor) (Pp : ℕ → Sr2fthPair)
    (np : ℕ) : Sr2LaySpec where
  kind := .nested
  nb := 2
  lam := sr2fthRootLam a0 a1
  blk := ![sr2fthRootBlk grouped a0, sr2fthRootBlk grouped a1]
  np := np
  na := fun p => ((Pp p).nr 0 - 1) * sr2fthN1 Pp p
  sel := fun p α j => if j = 0 then α / sr2fthN1 Pp p else α % sr2fthN1 Pp p

/-- The facts used by the root step of a high family. -/
structure Sr2fthRootFam (f : Fin 6) (grouped : Bool) (a0 a1 : Sr2HighAnchor)
    (Pp : ℕ → Sr2fthPair) (np : ℕ) : Prop where
  ok0 : Sr2HighAnchorOK sr2LSlack sr2LBillCap srCert2 grouped a0
  ok1 : Sr2HighAnchorOK sr2LSlack sr2LBillCap srCert2 grouped a1
  x0 : a0.x = srFamAnchorL2 f
  x1 : a1.x = srFamAnchorR2 f
  w0 : a0.w = srFamAnchorW0_2 f
  w1 : a1.w = srFamAnchorW1_2 f
  d0 : a0.d = srFamAnchorD0_2 f
  d1 : a1.d = srFamAnchorD1_2 f
  lt : srFamAnchorL2 f < srFamAnchorR2 f
  stop : srFamStop2 f ≤ srFamAnchorR2 f
  wc : a0.w = a1.w
  blk : ∀ j, Sr2BlockOK (![sr2fthRootBlk grouped a0, sr2fthRootBlk grouped a1] j)
  gate : ∀ j, Sr2laGateOK (![sr2fthRootBlk grouped a0, sr2fthRootBlk grouped a1] j)
  np_eq : ∀ j, (sr2stBlockPops (![sr2fthRootBlk grouped a0, sr2fthRootBlk grouped a1] j)).length = np
  pop : ∀ p < np, ∀ j, (sr2stBlockPops (![sr2fthRootBlk grouped a0, sr2fthRootBlk grouped a1] j)).getD
    p sr2stPop0 = sr2fthPop ((Pp p).G j)
  pair : ∀ p < np, Sr2fthPairOK (Pp p)
  px0 : ∀ p, (Pp p).x0 = a0.x
  px1 : ∀ p, (Pp p).x1 = a1.x
  gs : ∀ p < np, ∀ j, ((Pp p).G j).s = srCert2.anchorState (![a0, a1] j).x ∧
    ((Pp p).G j).w = (![a0, a1] j).w ∧ ((Pp p).G j).d = (![a0, a1] j).d
  big : ∀ p < np, Sr2fthBig (Pp p)

section
variable {f : Fin 6} {grouped : Bool} {a0 a1 : Sr2HighAnchor} {Pp : ℕ → Sr2fthPair} {np : ℕ}

theorem sr2fth_root_convex (H : Sr2fthRootFam f grouped a0 a1 Pp np) (xs : List ℚ)
    (hx : (sr2fsFamSpec f).dom xs) : Sr2ftConvex ((sr2fthRootL grouped a0 a1 Pp np).lam xs) := by
  obtain ⟨x, rfl, hl, hr⟩ := hx
  have hr' := hr.trans H.stop
  have hpos : 0 < a1.x - a0.x := by rw [H.x0, H.x1]; linarith [H.lt]
  have hT0 : 0 ≤ sr2ftT a0.x a1.x x := div_nonneg (by rw [H.x0]; linarith) hpos.le
  have hT1 : sr2ftT a0.x a1.x x ≤ 1 :=
    (div_le_one hpos).2 (by rw [H.x0, H.x1]; linarith)
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> simp [sr2fthRootL, sr2fthRootLam] <;> linarith
  · show ∑ j : Fin 2, sr2fthRootLam a0 a1 [x] j = 1
    rw [Fin.sum_univ_two]; simp [sr2fthRootLam]

/-- The interpolation identities at `x` (state, order, saving). -/
theorem sr2fth_root_interp (H : Sr2fthRootFam f grouped a0 a1 Pp np) (x : ℚ) :
    (sr2fsFamSpec f).st [x] = (sr2fthRootL grouped a0 a1 Pp np).st [x] ∧
    (sr2fsFamSpec f).w [x] = (sr2fthRootL grouped a0 a1 Pp np).mix [x]
      (fun j => ((sr2fthRootL grouped a0 a1 Pp np).blk j).w) ∧
    (sr2fsFamSpec f).d [x] = (sr2fthRootL grouped a0 a1 Pp np).mix [x]
      (fun j => ((sr2fthRootL grouped a0 a1 Pp np).blk j).d) := by
  have hne : srFamAnchorR2 f - srFamAnchorL2 f ≠ 0 := by linarith [H.lt]
  simp only [Sr2LaySpec.st, Sr2LaySpec.mix, Fin.sum_univ_two]
  simp only [sr2fsFamSpec, sr2fthRootL, sr2fthRootLam, List.headD_cons, sr2ftT, H.x0, H.x1,
    sr2fthRootBlk, SrCert2.anchorState, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, sr2ft_cert_nu, sr2ft_cert_invc, srFamOrder2, srFamSaving2, ← H.w0, ← H.w1,
    ← H.d0, ← H.d1]
  refine ⟨?_, ?_, ?_⟩
  · congr 1 <;> field_simp <;> ring
  · field_simp; ring
  · field_simp; ring

theorem sr2fth_root_alts (H : Sr2fthRootFam f grouped a0 a1 Pp np) {p : ℕ} (hp : p < np)
    (j : Fin 2) : ((sr2fthRootL grouped a0 a1 Pp np).pop j p) = sr2fthPop ((Pp p).G j) :=
  H.pop p hp j

theorem sr2fth_N1_pos (H : Sr2fthRootFam f grouped a0 a1 Pp np) {p : ℕ} (hp : p < np) :
    0 < sr2fthN1 Pp p := by
  have := sr2fth_nr_ge (H.pair p hp) 1; unfold sr2fthN1; omega

theorem sr2fth_root_sel_lt (H : Sr2fthRootFam f grouped a0 a1 Pp np) {p : ℕ} (hp : p < np)
    {α : ℕ} (hα : α < (sr2fthRootL grouped a0 a1 Pp np).na p) (j : Fin 2) :
    (sr2fthRootL grouped a0 a1 Pp np).sel p α j + 1 < (Pp p).nr j := by
  have h1 := sr2fth_N1_pos H hp
  have h0 := sr2fth_nr_ge (H.pair p hp) 0
  have h1' := sr2fth_nr_ge (H.pair p hp) 1
  simp only [sr2fthRootL] at hα ⊢
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, ite_true]
    have := (Nat.div_lt_iff_lt_mul h1).2 hα
    omega
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ite_false]
    have := Nat.mod_lt α h1
    have hN : sr2fthN1 Pp p = (Pp p).nr 1 - 1 := rfl
    omega

theorem sr2fth_root_laySpecOK (H : Sr2fthRootFam f grouped a0 a1 Pp np)
    (hcross : Sr2fthCross (sr2fthRootL grouped a0 a1 Pp np)) :
    Sr2LaySpecOK (sr2fsFamSpec f) (sr2fthRootL grouped a0 a1 Pp np) := by
  refine ⟨Nat.two_pos, fun j => Or.inl ?_, H.blk, H.gate, H.np_eq, fun j p hp α hα => ?_,
    fun xs hx => (sr2fth_root_convex H xs hx).nonneg,
    fun xs hx => (sr2fth_root_convex H xs hx).sum, ?_, ?_, ?_, hcross⟩
  · fin_cases j <;> rfl
  · rw [sr2fth_root_alts H hp j]
    have := sr2fth_root_sel_lt H hp hα j
    simp only [sr2fthPop, List.length_map, sr2fth_slopes_length, sr2fthRootL] at this ⊢
    unfold Sr2fthPair.nr at this; omega
  · rintro xs ⟨x, rfl, -⟩; exact (sr2fth_root_interp H x).1
  · rintro xs ⟨x, rfl, -⟩; exact (sr2fth_root_interp H x).2.1
  · rintro xs ⟨x, rfl, -⟩; exact (sr2fth_root_interp H x).2.2.le

theorem sr2fth_root_setup (H : Sr2fthRootFam f grouped a0 a1 Pp np) :
    Sr2StepSetup (sr2fsFamSpec f) (sr2fthRootL grouped a0 a1 Pp np) := by
  refine sr2ft_setup_of (sr2fth_root_convex H) ?_ ?_ ?_ fun j => ?_
  · rintro xs ⟨x, rfl, -⟩; exact (sr2fth_root_interp H x).1
  · rintro xs ⟨x, rfl, -⟩; exact (sr2fth_root_interp H x).2.1
  · rintro xs ⟨x, rfl, -⟩; exact (sr2fth_root_interp H x).2.2
  · fin_cases j
    · exact ⟨_, _, le_rfl, H.ok0.state⟩
    · exact ⟨_, _, le_rfl, H.ok1.state⟩

/-- Root intercepts: `b p α = Σ λ_j b_{j, sel p α j}` (the grid line intercepts). -/
def sr2fthRootB (grouped : Bool) (a0 a1 : Sr2HighAnchor) (Pp : ℕ → Sr2fthPair) (np : ℕ)
    (p α : ℕ) (xs : List ℚ) : ℚ :=
  (sr2fthRootL grouped a0 a1 Pp np).mix xs fun j =>
    ((Pp p).G j).icpt.getD ((sr2fthRootL grouped a0 a1 Pp np).sel p α j) 0

theorem sr2fth_icpt_gain (G : Sr2fthGrid) {i : ℕ} (hi : i < G.slopes.length) :
    G.icpt.getD i 0 + ((G.slopes.map fun u => (⟨u, G.score.eval u - G.pen⟩ : Sr2Alt)).getD i
      ⟨0, 0⟩).gain = G.d + sr2Eps := by
  have hi' : i < G.icpt.length := by simpa [Sr2fthGrid.icpt] using hi
  rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ (by simpa using hi)]
  simp [Sr2fthGrid.icpt]
  ring

theorem sr2fth_root_ret (H : Sr2fthRootFam f grouped a0 a1 Pp np) :
    ∀ xs, (sr2fsFamSpec f).dom xs → ∀ p < (sr2fthRootL grouped a0 a1 Pp np).np,
      ∀ α < (sr2fthRootL grouped a0 a1 Pp np).na p,
      (sr2fsFamSpec f).d xs + 3 * sr2LSlack / 4 ≤ sr2fthRootB grouped a0 a1 Pp np p α xs +
        (sr2fthRootL grouped a0 a1 Pp np).gain p α xs := by
  refine sr2ft_ret_of (sr2fth_root_convex H)
    (by rintro xs ⟨x, rfl, -⟩; exact (sr2fth_root_interp H x).2.2) _ ?_
  intro j p hp α hα
  have hsel := sr2fth_root_sel_lt H hp hα j
  have hl : (sr2fthRootL grouped a0 a1 Pp np).sel p α j < ((Pp p).G j).slopes.length := by
    rw [sr2fth_slopes_length]; unfold Sr2fthPair.nr at hsel; omega
  have e := sr2fth_icpt_gain ((Pp p).G j) hl
  have hd := (H.gs p hp j).2.2
  have heps : 3 * sr2LSlack / 4 ≤ sr2Eps := by sr2_slack
  simp only [Sr2LaySpec.alt, sr2fth_root_alts H hp j, sr2fthPop]
  rw [e, hd]
  fin_cases j <;> simp [sr2fthRootL, sr2fthRootBlk] <;> linarith

end

/-! ## Root children -/

section
variable {f : Fin 6} {grouped : Bool} {a0 a1 : Sr2HighAnchor} {Pp : ℕ → Sr2fthPair} {np : ℕ}

theorem sr2fth_root_lam (H : Sr2fthRootFam f grouped a0 a1 Pp np) (p : ℕ) (xs : List ℚ) (j : Fin 2) :
    (sr2fthRootL grouped a0 a1 Pp np).lam xs j = (Pp p).lam (xs.headD 0) j := by
  fin_cases j <;> simp [sr2fthRootL, sr2fthRootLam, Sr2fthPair.lam, Sr2fthPair.T, sr2ftT, H.px0, H.px1]

theorem sr2fth_root_mix (H : Sr2fthRootFam f grouped a0 a1 Pp np) (p : ℕ) (xs : List ℚ)
    (g : Fin 2 → ℚ) : (sr2fthRootL grouped a0 a1 Pp np).mix xs g =
      (Pp p).lam (xs.headD 0) 0 * g 0 + (Pp p).lam (xs.headD 0) 1 * g 1 := by
  show ∑ j : Fin 2, _ = _
  rw [Fin.sum_univ_two, sr2fth_root_lam H p, sr2fth_root_lam H p]

/-- The child of a root tuple is the vertex state at `[x, s₀, s₁]`. -/
theorem sr2fth_root_child (H : Sr2fthRootFam f grouped a0 a1 Pp np) {p : ℕ} (hp : p < np)
    (N e σ0 σ1 : ℕ) :
    sr2stChild (sr2fsFamSpec f) (sr2fthRootL grouped a0 a1 Pp np) N [e] [σ0, σ1] p false =
      sr2fthVSt (Pp p) [srExchRate N e, srExchRate N σ0, srExchRate N σ1] := by
  have hne : a1.x - a0.x ≠ 0 := by rw [H.x0, H.x1]; linarith [H.lt]
  have h0 : srExchRate N 0 = 0 := by simp [srExchRate]
  have hpop := H.pop p hp
  have g0 := H.gs p hp 0; have g1 := H.gs p hp 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at g0 g1
  rw [sr2fth_VSt_eq]
  unfold sr2stChild
  simp only [sr2fth_root_mix H p, List.map_cons, List.map_nil, List.headD_cons]
  have hy : ∀ j, ((sr2fthRootL grouped a0 a1 Pp np).pop j p) = sr2fthPop ((Pp p).G j) := hpop
  simp only [hy, sr2fthPop, sr2fsFamSpec, List.headD_cons, Sr2Lists.child, Bool.false_eq_true,
    ite_false, Sr2fthPair.aR, Sr2fthPair.aA, Sr2fthPair.aB, Sr2fthPair.aX, g0.1, g1.1,
    SrCert2.anchorState, List.sum_cons, List.sum_nil, sr2fth_exch_add, Sr2Lists.mk.injEq, h0,
    sr2ft_cert_nu, sr2ft_cert_invc]
  have hl := sr2fth_lam_sum (Pp p) (srExchRate N e)
  have hx : (Pp p).lam (srExchRate N e) 0 * a0.x + (Pp p).lam (srExchRate N e) 1 * a1.x =
      srExchRate N e := by
    simp only [Sr2fthPair.lam, Sr2fthPair.T, H.px0, H.px1, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]
    field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [add_zero]
    first
      | linear_combination (-(1 : ℚ)) * hl + hx
      | linear_combination (-(1 : ℚ)) * hl - hx
      | linear_combination (1 : ℚ) * hl + hx
      | linear_combination (1 : ℚ) * hl - hx
      | linear_combination (1 - srExchRate N σ0 - srExchRate N σ1) * hl + hx
      | linear_combination (1 - srExchRate N σ0 - srExchRate N σ1) * hl - hx
      | linear_combination (-1 + srExchRate N σ0 + srExchRate N σ1) * hl - hx
  · linear_combination (-(1 - srNu2)) * hl
  · linear_combination (-(1 + srJ2)) * hl
  · linear_combination -hx
  · ring

end

/-! ## Root routes -/

theorem sr2fth_pop_alt_u (G : Sr2fthGrid) (i : ℕ) :
    ((G.slopes.map fun u => (⟨u, G.score.eval u - G.pen⟩ : Sr2Alt)).getD i ⟨0, 0⟩).u =
      G.slopes.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases G.slopes[i]? <;> rfl

theorem sr2fth_comb_code {a0 a1 n0 n1 : ℕ} (h0 : a0 < n0) (h1 : a1 < n1) :
    (a0 * n1 + a1) / n1 = a0 ∧ (a0 * n1 + a1) % n1 = a1 ∧ a0 * n1 + a1 < n0 * n1 := by
  have hn : 0 < n1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt h1, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1]
  · calc a0 * n1 + a1 < a0 * n1 + n1 := by omega
      _ = (a0 + 1) * n1 := by ring
      _ ≤ n0 * n1 := Nat.mul_le_mul_right _ h0

section
variable {f : Fin 6} {grouped : Bool} {a0 a1 : Sr2HighAnchor} {Pp : ℕ → Sr2fthPair} {np : ℕ}

/-- Code of a combination of segments. -/
def sr2fthCode (Pp : ℕ → Sr2fthPair) (p : ℕ) (a : Fin 2 → ℕ) : ℕ := a 0 * sr2fthN1 Pp p + a 1

theorem sr2fth_code_spec (H : Sr2fthRootFam f grouped a0 a1 Pp np) {p : ℕ} (hp : p < np)
    {a : Fin 2 → ℕ} (ha : Sr2fthComb (Pp p) a) :
    sr2fthCode Pp p a < (sr2fthRootL grouped a0 a1 Pp np).na p ∧
      ∀ j, (sr2fthRootL grouped a0 a1 Pp np).sel p (sr2fthCode Pp p a) j = a j := by
  have h0 := ha 0; have h1 := ha 1
  obtain ⟨e0, e1, e2⟩ := sr2fth_comb_code (n0 := (Pp p).nr 0 - 1) (n1 := sr2fthN1 Pp p)
    (show a 0 < (Pp p).nr 0 - 1 by omega) (show a 1 < sr2fthN1 Pp p by unfold sr2fthN1; omega)
  refine ⟨e2, fun j => ?_⟩
  fin_cases j
  · exact e0
  · exact e1

theorem sr2fth_root_x {H : Sr2fthRootFam f grouped a0 a1 Pp np} (p : ℕ) {x : ℚ}
    (hx : srInFamInterval2 f x) : (Pp p).x0 ≤ x ∧ x ≤ (Pp p).x1 := by
  rw [H.px0, H.px1, H.x0, H.x1]
  exact ⟨hx.1, hx.2.trans H.stop⟩

/-- The requirement of combination `a` at the root is the vertex requirement. -/
theorem sr2fth_root_req (H : Sr2fthRootFam f grouped a0 a1 Pp np) {p : ℕ} (hp : p < np)
    {a : Fin 2 → ℕ} (ha : Sr2fthComb (Pp p) a) (N e σ0 σ1 : ℕ) :
    sr2fthRootB grouped a0 a1 Pp np p (sr2fthCode Pp p a) [srExchRate N e] +
        (sr2fthRootL grouped a0 a1 Pp np).usig N p (sr2fthCode Pp p a) [σ0, σ1] =
      sr2fthVReq (Pp p) a [srExchRate N e, srExchRate N σ0, srExchRate N σ1] := by
  obtain ⟨-, hs⟩ := sr2fth_code_spec H hp ha
  unfold sr2fthRootB Sr2LaySpec.usig
  rw [sr2fth_root_mix H p, Fin.sum_univ_two]
  have e0 : sr2fthCode Pp p a / sr2fthN1 Pp p = a 0 := by
    have := hs 0; simpa [sr2fthRootL] using this
  have e1 : sr2fthCode Pp p a % sr2fthN1 Pp p = a 1 := by
    have := hs 1; simpa [sr2fthRootL] using this
  simp only [Sr2LaySpec.alt, sr2fth_root_alts H hp, sr2fthPop, sr2fth_pop_alt_u, hs]
  simp [sr2fthVReq, Sr2fthPair.icpt, Sr2fthPair.slope, e0, e1]

theorem sr2fth_root_w (H : Sr2fthRootFam f grouped a0 a1 Pp np) {p : ℕ} (hp : p < np) (x : ℚ) :
    (sr2fsFamSpec f).w [x] = (Pp p).w := by
  rw [(sr2fth_root_interp H x).2.1, sr2fth_root_mix H p]
  have hl := sr2fth_lam_sum (Pp p) x
  have hw : (Pp p).w = a0.w := (H.gs p hp 0).2.1
  simp only [sr2fthRootL, sr2fthRootBlk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, List.headD_cons, hw, ← H.wc]
  linear_combination a0.w * hl

/-- **Root → vertex route** (`g ≤ Σ λ e`): kid `V(p, sel)`, parameters `[e, σ₀, σ₁]`, unswapped,
combination `α = code(sel)`. -/
theorem sr2fth_root_routeV (H : Sr2fthRootFam f grouped a0 a1 Pp np) {p : ℕ} (hp : p < np)
    (N e σ0 σ1 : ℕ) (hx : (sr2fsFamSpec f).dom ([e].map (srExchRate N)))
    (hR : 0 ≤ (sr2stChild (sr2fsFamSpec f) (sr2fthRootL grouped a0 a1 Pp np) N [e] [σ0, σ1] p
      false).R)
    (hg : srExchRate N σ0 + srExchRate N σ1 ≤ (Pp p).lam (srExchRate N e) 0 * (Pp p).e 0 +
      (Pp p).lam (srExchRate N e) 1 * (Pp p).e 1) :
    let a := sr2fthSel (Pp p) (srExchRate N e) (srExchRate N σ0) (srExchRate N σ1)
    let K := sr2fthVSpec (Pp p) a
    let ys := [e, σ0, σ1].map (srExchRate N)
    let xs := [e].map (srExchRate N)
    let c := sr2stChild (sr2fsFamSpec f) (sr2fthRootL grouped a0 a1 Pp np) N [e] [σ0, σ1] p false
    Sr2fthComb (Pp p) a ∧
    K.dom ys ∧ 0 ≤ (K.st ys).R ∧ K.w ys = (sr2fsFamSpec f).w xs ∧
      Sr2KidRoom (K.st ys) (K.d ys) ∧ sr2fthCode Pp p a < (sr2fthRootL grouped a0 a1 Pp np).na p ∧
      sr2fsF (K.st ys) - K.d ys + sr2stPad c (K.st ys) ≤
        sr2fsF c - (sr2fthRootB grouped a0 a1 Pp np p (sr2fthCode Pp p a) xs +
          (sr2fthRootL grouped a0 a1 Pp np).usig N p (sr2fthCode Pp p a) [σ0, σ1]) := by
  intro a K ys xs c
  obtain ⟨x', hx', hin⟩ := hx
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hx'
  subst hx'
  have PH := H.pair p hp
  obtain ⟨hx0, hx1⟩ := sr2fth_root_x (H := H) p hin
  have hs0 := sr2fth_exch_nonneg N σ0
  have hs1 := sr2fth_exch_nonneg N σ1
  obtain ⟨ha, hdom⟩ := sr2fth_sel_dom PH hx0 hx1 hs0 hs1 hg
  have hc : c = K.st ys := sr2fth_root_child H hp N e σ0 σ1
  have hI := sr2fth_V_inv PH ha _ hdom
  refine ⟨ha, hdom, ?_, ?_, sr2fth_kidRoom_of_inv hI sr2LSlack_pos.le,
    (sr2fth_code_spec H hp ha).1, ?_⟩
  · rw [← hc]; exact hR
  · exact (sr2fth_root_w H hp _).symm
  · rw [← hc, sr2fth_pad_self]
    show sr2fsF c - max sr2LSlack (sr2fthVReq (Pp p) a
      [srExchRate N e, srExchRate N σ0, srExchRate N σ1]) + 0 ≤ _
    rw [show xs = [srExchRate N e] from rfl, sr2fth_root_req H hp ha]
    have := le_max_right sr2LSlack (sr2fthVReq (Pp p) a
      [srExchRate N e, srExchRate N σ0, srExchRate N σ1])
    linarith

/-- The direct leaf below the root (`g > Σ λ e`): parameters `[x, g]`, state the child, saving `g`. -/
def sr2fthRootLeaf (P : Sr2fthPair) : Sr2NodeSpec where
  dom := fun ys => ∃ x g, ys = [x, g] ∧ P.x0 ≤ x ∧ x ≤ P.x1 ∧ 0 ≤ g ∧ g ≤ P.aR x ∧
    g ≤ P.aA x ∧ g ≤ P.aB x
  st := fun ys => ⟨P.aR (ys.headD 0) - ys.getD 1 0, P.aA (ys.headD 0), P.aB (ys.headD 0),
    P.aX (ys.headD 0), ys.getD 1 0⟩
  w := fun _ => P.w
  d := fun ys => ys.getD 1 0

theorem sr2fth_rootLeaf_direct {P : Sr2fthPair} (H : Sr2fthPairOK P) (hbig : Sr2fthBig P) :
    Sr2DirectOK (sr2fthRootLeaf P) := by
  rintro ys ⟨x, g, rfl, hx0, hx1, hg, hR, hA, hB⟩
  obtain ⟨f0, f1, -, -⟩ := sr2fth_agg_facts H hbig hx0 hx1
  obtain ⟨-, -, -, -, hw0, hw1⟩ := sr2fth_anchor_facts H 0
  simp only [sr2fthRootLeaf, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero]
  refine ⟨by linarith, f0, f1, hg, hA, hB, hw0.le, hw1.trans (by norm_num), le_rfl⟩

/-- **Root → leaf route** (`g ≥ Σ λ e`): parameters `[e, σ₀ + σ₁]`, unswapped, combination of the
horizontal segments. -/
theorem sr2fth_root_routeLeaf (H : Sr2fthRootFam f grouped a0 a1 Pp np) {p : ℕ} (hp : p < np)
    (N e σ0 σ1 : ℕ) (hx : (sr2fsFamSpec f).dom ([e].map (srExchRate N)))
    (hR : 0 ≤ (sr2stChild (sr2fsFamSpec f) (sr2fthRootL grouped a0 a1 Pp np) N [e] [σ0, σ1] p
      false).R)
    (hG : (sr2stChild (sr2fsFamSpec f) (sr2fthRootL grouped a0 a1 Pp np) N [e] [σ0, σ1] p false).G ≤
        (sr2stChild (sr2fsFamSpec f) (sr2fthRootL grouped a0 a1 Pp np) N [e] [σ0, σ1] p false).B ∧
      (sr2stChild (sr2fsFamSpec f) (sr2fthRootL grouped a0 a1 Pp np) N [e] [σ0, σ1] p false).G ≤
        (sr2stChild (sr2fsFamSpec f) (sr2fthRootL grouped a0 a1 Pp np) N [e] [σ0, σ1] p false).A)
    (hg : (Pp p).lam (srExchRate N e) 0 * (Pp p).e 0 +
      (Pp p).lam (srExchRate N e) 1 * (Pp p).e 1 ≤ srExchRate N σ0 + srExchRate N σ1) :
    let a : Fin 2 → ℕ := fun j => (Pp p).nr j - 2
    let K := sr2fthRootLeaf (Pp p)
    let ys := [e, σ0 + σ1].map (srExchRate N)
    let xs := [e].map (srExchRate N)
    let c := sr2stChild (sr2fsFamSpec f) (sr2fthRootL grouped a0 a1 Pp np) N [e] [σ0, σ1] p false
    K.dom ys ∧ 0 ≤ (K.st ys).R ∧ K.w ys = (sr2fsFamSpec f).w xs ∧
      Sr2KidRoom (K.st ys) (K.d ys) ∧ sr2fthCode Pp p a < (sr2fthRootL grouped a0 a1 Pp np).na p ∧
      sr2fsF (K.st ys) - K.d ys + sr2stPad c (K.st ys) ≤
        sr2fsF c - (sr2fthRootB grouped a0 a1 Pp np p (sr2fthCode Pp p a) xs +
          (sr2fthRootL grouped a0 a1 Pp np).usig N p (sr2fthCode Pp p a) [σ0, σ1]) := by
  intro a K ys xs c
  obtain ⟨x', hx', hin⟩ := hx
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hx'
  subst hx'
  have PH := H.pair p hp
  obtain ⟨hx0, hx1⟩ := sr2fth_root_x (H := H) p hin
  have hs0 := sr2fth_exch_nonneg N σ0
  have hs1 := sr2fth_exch_nonneg N σ1
  have ha : Sr2fthComb (Pp p) a := fun j => by have := sr2fth_nr_ge PH j; simp only [a]; omega
  set x := srExchRate N e
  set g := srExchRate N σ0 + srExchRate N σ1
  have hys : ys = [x, g] := by
    show [srExchRate N e, srExchRate N (σ0 + σ1)] = _; rw [sr2fth_exch_add]
  have hc : c = sr2fthVSt (Pp p) [x, srExchRate N σ0, srExchRate N σ1] :=
    sr2fth_root_child H hp N e σ0 σ1
  rw [sr2fth_VSt_eq] at hc
  have hKst : K.st ys = sr2fthVSt (Pp p) [x, srExchRate N σ0, srExchRate N σ1] := by
    rw [hys, sr2fth_VSt_eq]; rfl
  rw [sr2fth_VSt_eq] at hKst
  have hKd : K.d ys = g := by rw [hys]; rfl
  have hc' : sr2stChild (sr2fsFamSpec f) (sr2fthRootL grouped a0 a1 Pp np) N [e] [σ0, σ1] p
      false = _ := hc
  rw [hc'] at hR hG
  simp only at hR hG
  obtain ⟨hGB, hGA⟩ := hG
  have hKdom : K.dom ys := ⟨x, g, hys, hx0, hx1, by positivity, by linarith, hGA, hGB⟩
  obtain ⟨dR, dX, dXA, dG, dGA, dGB, -, -, -⟩ := sr2fth_rootLeaf_direct PH (H.big p hp) ys hKdom
  refine ⟨hKdom, dR, ?_, ?_, (sr2fth_code_spec H hp ha).1, ?_⟩
  · exact (sr2fth_root_w H hp _).symm
  · rw [show K.d ys = (K.st ys).G by rw [hKd, hKst]]
    exact sr2fth_kidRoom_direct dR dX (by linarith) dG dGA dGB
  · have hcK : c = K.st ys := by rw [hc, hKst]
    rw [← hcK, sr2fth_pad_self, hKd, show xs = [x] from rfl, sr2fth_root_req H hp ha]
    have p0 := sr2fth_plateau PH 0
    have p1 := sr2fth_plateau PH 1
    have u0 := sr2fth_slope_last PH 0
    have u1 := sr2fth_slope_last PH 1
    obtain ⟨hl, hsum⟩ := sr2fth_lam_convex PH.lt hx0 hx1
    have hσ := sr2LSlack_pos
    have m0 := mul_le_mul_of_nonneg_left p0 (hl 0)
    have m1 := mul_le_mul_of_nonneg_left p1 (hl 1)
    simp only [sr2fthVReq, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, a, u0, u1]
    nlinarith

end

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
# Shared-rows 2.8532298: generic RAM routes of the family trees (`ModSr2FamTreeRoute`)

A route given by a decision tree `T : Sr2fpDL (Sr2frLeaf n)`:

* variables of the guards and outputs: `0 ↦ L`, `i + 1 ↦ (es ++ σs).getD i 0` (`sr2frEnv`);
* guards are integer polynomials with sign tests, plus tests `p < c` on the population;
* a leaf `(kid, outs, swap)` routes to `kid` with parameters `outs.map (·.eval env).toNat` and
  orientation `swap` (`sr2frRoute`).

Main results:
* `sr2fr_routeImpl T : Sr2RouteImpl (sr2frRoute T)`: every such tree is implementable (constant
  time);
* `sr2fr_route_eq`: the semantics, for proofs of `Sr2RouteOK`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Semantics -/

/-- A leaf of a route tree: kid, its parameters as polynomials, orientation. -/
abbrev Sr2frLeaf (n : ℕ) := Fin n × List Sr2fpPoly × Bool

/-- Route variables: `0 ↦ L`, `i + 1 ↦ (es ++ σs).getD i 0`. -/
def sr2frEnv (L : ℕ) (es σs : List ℕ) : ℕ → ℤ :=
  Sr2fpPoly.henv (L : ℤ) fun i => (((es ++ σs).getD i 0 : ℕ) : ℤ)

/-- The route of a decision tree. -/
def sr2frRoute {n : ℕ} (T : Sr2fpDL (Sr2frLeaf n)) : Sr2Route n := fun L p es σs =>
  let a := T.eval (sr2frEnv L es σs) p
  (a.1, a.2.1.map fun t => (t.eval (sr2frEnv L es σs)).toNat, a.2.2)

/-- **Semantics of a tree route**: the selected leaf `a` (from the guards at `sr2frEnv`). -/
theorem sr2fr_route_eq {n : ℕ} (T : Sr2fpDL (Sr2frLeaf n)) (L p : ℕ) (es σs : List ℕ) :
    sr2frRoute T L p es σs =
      ((T.eval (sr2frEnv L es σs) p).1,
        (T.eval (sr2frEnv L es σs) p).2.1.map fun t => (t.eval (sr2frEnv L es σs)).toNat,
        (T.eval (sr2frEnv L es σs) p).2.2) := rfl

theorem sr2fr_env_zero (L : ℕ) (es σs : List ℕ) : sr2frEnv L es σs 0 = L := rfl

theorem sr2fr_env_succ (L : ℕ) (es σs : List ℕ) (i : ℕ) :
    sr2frEnv L es σs (i + 1) = (((es ++ σs).getD i 0 : ℕ) : ℤ) := rfl



/-! ## 2. Size measures of a tree -/

/-- Largest element of a list of naturals (0 for the empty list). -/
def sr2frMaxL (l : List ℕ) : ℕ := l.foldr max 0

theorem sr2fr_le_maxL {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ sr2frMaxL l := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    simp only [sr2frMaxL, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

/-- Largest value of `f` on the output polynomials of the leaves. -/
def sr2frOM {n : ℕ} (f : Sr2fpPoly → ℕ) (T : Sr2fpDL (Sr2frLeaf n)) : ℕ :=
  sr2frMaxL (T.leaves.map fun a => sr2frMaxL (a.2.1.map f))

theorem sr2fr_le_OM {n : ℕ} (f : Sr2fpPoly → ℕ) {T : Sr2fpDL (Sr2frLeaf n)} {a : Sr2frLeaf n}
    (ha : a ∈ T.leaves) {t : Sr2fpPoly} (ht : t ∈ a.2.1) : f t ≤ sr2frOM f T :=
  le_trans (sr2fr_le_maxL (List.mem_map_of_mem ht))
    (sr2fr_le_maxL (List.mem_map_of_mem (f := fun a : Sr2frLeaf n => sr2frMaxL (a.2.1.map f)) ha))

/-- Longest output list. -/
def sr2frOL {n : ℕ} (T : Sr2fpDL (Sr2frLeaf n)) : ℕ := sr2frMaxL (T.leaves.map fun a => a.2.1.length)

theorem sr2fr_le_OL {n : ℕ} {T : Sr2fpDL (Sr2frLeaf n)} {a : Sr2frLeaf n} (ha : a ∈ T.leaves) :
    a.2.1.length ≤ sr2frOL T :=
  sr2fr_le_maxL (List.mem_map_of_mem (f := fun a : Sr2frLeaf n => a.2.1.length) ha)

/-- Variables read. -/
def sr2frNV {n : ℕ} (T : Sr2fpDL (Sr2frLeaf n)) : ℕ := max T.gnvar (sr2frOM Sr2fpPoly.nvar T)
/-- Largest polynomial size. -/
def sr2frS {n : ℕ} (T : Sr2fpDL (Sr2frLeaf n)) : ℕ := max T.gsize (sr2frOM Sr2fpPoly.size T)
/-- Largest constant. -/
def sr2frM {n : ℕ} (T : Sr2fpDL (Sr2frLeaf n)) : ℕ := max T.gcmax (sr2frOM Sr2fpPoly.cmax T)

/-! ## 3. The program -/

/-- Variable `i` of the polynomials lives in local `6 + i`. -/
def sr2frRho : ℕ → Expr := fun i => v (6 + i)

/-- Load variable `j + 1` (`(es ++ σs).getD j 0`) into local `7 + j`. -/
def sr2frLoad (j : ℕ) : Stmt :=
  .ite (k j <' v 2 +' v 3) (.set (7 + j) (M (v 4 +' k j))) (.set (7 + j) (k 0))

/-- Load the variables `0..j`. -/
def sr2frPre : ℕ → Stmt
  | 0 => .set 6 (v 0)
  | j + 1 => sr2frPre j ;; sr2frLoad j

/-- Store the outputs from `OUT + j` on (clamped at 0), then return `len`. -/
def sr2frOuts (tmp len : ℕ) : ℕ → List Sr2fpPoly → Stmt
  | _, [] => .set 0 (k len)
  | j, t :: ts => .set tmp (t.toExpr sr2frRho) ;;
      (.ite (v tmp <' k 0) (.store (v 5 +' k j) (k 0)) (.store (v 5 +' k j) (v tmp)) ;;
        sr2frOuts tmp len (j + 1) ts)

/-- The header words of a leaf, stored at `OUT` before the parameters. -/
def sr2frHdr {n : ℕ} (a : Sr2frLeaf n) : List ℕ := [a.1.val, if a.2.2 then 1 else 0]

/-- Store the constants `cs` from `OUT + j` on, then run `rest`. -/
def sr2frStores (rest : Stmt) : ℕ → List ℕ → Stmt
  | _, [] => rest
  | j, c :: cs => .store (v 5 +' k j) (k c) ;; sr2frStores rest (j + 1) cs

/-- A leaf: `hdr ++ outs` at `OUT`, return `outs.length`. -/
def sr2frLeafStmt {n : ℕ} (tmp : ℕ) (a : Sr2frLeaf n) : Stmt :=
  sr2frStores (sr2frOuts tmp a.2.1.length (sr2frHdr a).length a.2.1) 0 (sr2frHdr a)

/-- The route body. -/
def sr2frBody {n : ℕ} (T : Sr2fpDL (Sr2frLeaf n)) : Stmt :=
  sr2frPre (sr2frNV T) ;; T.compile sr2frRho (v 1) (sr2frLeafStmt (7 + sr2frNV T))

/-! ## 4. Proofs of the pieces -/

private theorem sr2fr_getD_le_sum (l : List ℕ) (i : ℕ) : l.getD i 0 ≤ l.sum := by
  by_cases h : i < l.length
  · rw [List.getD_eq_getElem _ _ h]; exact List.le_sum_of_mem (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (by omega)]; omega

theorem sr2fr_env_abs (L : ℕ) (es σs : List ℕ) (i : ℕ) :
    |sr2frEnv L es σs i| ≤ ((L + (es ++ σs).sum : ℕ) : ℤ) := by
  cases i with
  | zero =>
    rw [sr2fr_env_zero, abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.le_add_right _ _
  | succ i =>
    rw [sr2fr_env_succ, abs_of_nonneg (by positivity)]
    have := sr2fr_getD_le_sum (es ++ σs) i
    exact_mod_cast le_trans this (Nat.le_add_left _ _)

theorem sr2fr_pre_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ} {L IN : ℕ}
    {es σs : List ℕ} (j : ℕ)
    (h0 : loc 0 = L) (h2 : loc 2 = es.length) (h3 : loc 3 = σs.length) (h4 : loc 4 = IN)
    (hmem : ∀ q (hq : q < (es ++ σs).length), μ (IN + q) = ((es ++ σs)[q] : ℤ))
    (hsp : IN + (es ++ σs).length ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hj : (j : ℤ) ≤ lim.word) :
    Ends lim P d (sr2frPre j) ⟨loc, μ⟩ (11 * j + 2) fun σ' => σ'.mem = μ ∧
      (∀ a < 6, σ'.loc a = loc a) ∧ ∀ i ≤ j, σ'.loc (6 + i) = sr2frEnv L es σs i := by
  induction j with
  | zero =>
    refine sr_set (L : ℤ) ⟨rfl, fun a ha => ?_, fun i hi => ?_⟩ (sr_gv_var h0) (by simp [Expr.cost])
    · simp [Function.update_apply]; omega
    · obtain rfl : i = 0 := by omega
      simp [sr2fr_env_zero]
  | succ j ih =>
    refine sr_next (11 * j + 2) (ih (by omega)) (by omega) fun ⟨loc', μ'⟩ ⟨hμ, hlo, henv⟩ => ?_
    dsimp only at hμ hlo henv; subst μ'
    have hl2 : loc' 2 = es.length := by rw [hlo 2 (by omega), h2]
    have hl3 : loc' 3 = σs.length := by rw [hlo 3 (by omega), h3]
    have hlen : ((es ++ σs).length : ℤ) = (es.length : ℤ) + σs.length := by simp
    have hsum : SrGives lim ⟨loc', μ⟩ (v 2 +' v 3) (((es ++ σs).length : ℕ) : ℤ) := by
      have := sr_gv_addN (lim := lim) (σ := ⟨loc', μ⟩) (a := es.length) (b := σs.length)
        (sr_gv_var (by rw [hlo 2 (by omega), h2])) (sr_gv_var (by rw [hlo 3 (by omega), h3]))
        (by push_cast; simp at hsp; omega)
      simpa using this
    have hkj : SrGives lim ⟨loc', μ⟩ (k j) (j : ℤ) := sr_gv_const (by omega)
    simp only [sr2frLoad]
    refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) ⟨hkj.1, hsum.1⟩
      (by simp only [Cond.cost, Expr.cost]; omega)
    · have hjl : j < (es ++ σs).length := by
        have : (j : ℤ) < ((es ++ σs).length : ℕ) := by
          simpa [Cond.Holds, Expr.val, Op.eval, hl2, hl3] using hc
        exact_mod_cast this
      have haddr : SrGives lim ⟨loc', μ⟩ (v 4 +' k j) ((IN + j : ℕ) : ℤ) :=
        sr_gv_addN (sr_gv_var (by rw [hlo 4 (by omega), h4])) hkj (by push_cast; omega)
      refine sr_set ((es ++ σs)[j] : ℤ) ⟨rfl, fun a ha => ?_, fun i hi => ?_⟩
        (sr_gv_load haddr (by omega) (hmem j hjl)) (by simp only [Cond.cost, Expr.cost]; omega)
      · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact hlo a ha
      · simp only [Function.update_apply]
        by_cases hij : i = j + 1
        · subst hij; rw [if_pos (by omega), sr2fr_env_succ, List.getD_eq_getElem _ _ hjl]
        · rw [if_neg (by omega)]; exact henv i (by omega)
    · have hjl : ¬ j < (es ++ σs).length := by
        have : ¬ (j : ℤ) < ((es ++ σs).length : ℕ) := by
          simpa [Cond.Holds, Expr.val, Op.eval, hl2, hl3] using hc
        exact_mod_cast this
      refine sr_set (0 : ℤ) ⟨rfl, fun a ha => ?_, fun i hi => ?_⟩
        (sr_gv_const (by omega)) (by simp only [Cond.cost, Expr.cost]; omega)
      · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact hlo a ha
      · simp only [Function.update_apply]
        by_cases hij : i = j + 1
        · subst hij
          rw [if_pos (by omega), sr2fr_env_succ, List.getD_eq_default _ _ (by omega)]; simp
        · rw [if_neg (by omega)]; exact henv i (by omega)

theorem sr2fr_outs_ends {lim : Limits} {P : Program} {d : ℕ} {tmp len OUT NV V Mc S : ℕ}
    {env : ℕ → ℤ} (ts : List Sr2fpPoly) :
    ∀ (j : ℕ) (loc μ1 : ℕ → ℤ), loc 5 = OUT → (∀ i < NV, loc (6 + i) = env i) →
      6 + NV ≤ tmp → (∀ t ∈ ts, t.nvar ≤ NV ∧ t.cmax ≤ Mc ∧ t.size ≤ S) →
      (∀ i < NV, |env i| ≤ V) →
      ((((V + 2) * (Mc + 1)) ^ S : ℕ) : ℤ) ≤ lim.word → (len : ℤ) ≤ lim.word →
      OUT + j + ts.length ≤ lim.space → (lim.space : ℤ) ≤ lim.word →
      Ends lim P d (sr2frOuts tmp len j ts) ⟨loc, μ1⟩ (ts.length * (4 * S + 10) + 2)
        fun σ' => σ'.loc 0 = len ∧
          Seg σ'.mem (OUT + j) (ts.map fun t => ((t.eval env).toNat : ℤ)) ∧
          ∀ a < OUT + j, σ'.mem a = μ1 a := by
  induction ts with
  | nil =>
    intro j loc μ1 _ _ _ _ _ _ hlen _ _
    exact sr_set (len : ℤ) ⟨by simp, by simp, fun _ _ => rfl⟩ (sr_gv_const hlen)
      (by simp [Expr.cost])
  | cons t ts ih =>
    intro j loc μ1 h5 hloc htmp hts hV hw hlen hsp hsw
    obtain ⟨hnv, hcm, hsz⟩ := hts t (by simp)
    have hwt : ((((V + 2) * (Mc + 1)) ^ t.size : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast Nat.pow_le_pow_right (by nlinarith) hsz) hw
    obtain ⟨hg, -⟩ := sr2fp_toExpr_gives (σ := ⟨loc, μ1⟩) (ρ := sr2frRho) (env := env) (V := V)
      (M := Mc) t (fun i hi => sr_gv_var (hloc i (by omega))) (fun i hi => hV i (by omega)) hcm hwt
    have hgc := sr2fp_toExpr_cost (ρ := sr2frRho) (c := 1) t (fun i _ => by simp [sr2frRho, Expr.cost])
    simp only [sr2frOuts]
    refine sr_setThen (t.eval env) ?_ hg (by simp [List.length_cons]; nlinarith)
    set loc1 := Function.update loc tmp (t.eval env)
    have h5' : loc1 5 = OUT := by simp only [loc1, Function.update_apply]; rw [if_neg (by omega)]; exact h5
    have hlt : loc1 tmp = t.eval env := by simp [loc1]
    have haddr : SrGives lim ⟨loc1, μ1⟩ (v 5 +' k j) ((OUT + j : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var h5') (sr_gv_const (by simp at hsp; omega)) (by simp at hsp; push_cast; omega)
    have hk0 : SrGives lim ⟨loc1, μ1⟩ (k 0) 0 := sr_gv_const (by simpa using le_trans (by positivity) hw)
    have hrest : ∀ μ2 : ℕ → ℤ, μ2 = Function.update μ1 (OUT + j) ((t.eval env).toNat : ℤ) →
        Ends lim P d (sr2frOuts tmp len (j + 1) ts) ⟨loc1, μ2⟩ (ts.length * (4 * S + 10) + 2)
          fun σ' => σ'.loc 0 = len ∧
            Seg σ'.mem (OUT + j) (((t :: ts).map fun t => ((t.eval env).toNat : ℤ))) ∧
            ∀ a < OUT + j, σ'.mem a = μ1 a := by
      intro μ2 hμ2
      refine (ih (j + 1) loc1 μ2 h5' (fun i hi => ?_) htmp (fun t' ht' => hts t' (by simp [ht']))
        hV hw hlen (by simp at hsp ⊢; omega) hsw).mono le_rfl ?_
      · simp only [loc1, Function.update_apply]; rw [if_neg (by omega)]; exact hloc i hi
      · rintro ⟨loc', μ'⟩ ⟨h0, hseg, hkeep⟩
        refine ⟨h0, ?_, fun a ha => by rw [hkeep a (by omega), hμ2, Function.update_of_ne (by omega)]⟩
        rw [List.map_cons, seg_cons]
        refine ⟨?_, by simpa [Nat.add_assoc] using hseg⟩
        rw [hkeep (OUT + j) (by omega), hμ2, Function.update_self]
    have hgc4 : (t.toExpr sr2frRho).cost ≤ 4 * S := le_trans hgc (by nlinarith)
    have e : (ts.length + 1) * (4 * S + 10) = ts.length * (4 * S + 10) + (4 * S + 10) := by ring
    have hT : (v tmp <' k 0).cost + 1 + ((v 5 +' k j).cost + (k 0).cost + 1) +
        (ts.length * (4 * S + 10) + 2) ≤
        (t :: ts).length * (4 * S + 10) + 2 - ((t.toExpr sr2frRho).cost + 1) := by
      simp only [Cond.cost, Expr.cost, List.length_cons, e]
      generalize ts.length * (4 * S + 10) = X; omega
    refine Ends.iteThen (fun hc => ?_) (fun hc => ?_) ⟨trivial, hk0.1⟩
      (by simp only [Cond.cost, Expr.cost] at hT ⊢; omega)
    · have hneg : t.eval env < 0 := by simpa [Cond.Holds, Expr.val, hlt] using hc
      refine sr_storeThen (OUT + j) 0 ?_ ⟨haddr, hk0, by simp at hsp; omega⟩
        (by simp only [Cond.cost, Expr.cost] at hT ⊢; omega)
      refine (hrest _ ?_).mono (by simp only [Cond.cost, Expr.cost] at hT ⊢; omega) fun _ h => h
      rw [Int.toNat_of_nonpos hneg.le]; simp
    · have hnn : 0 ≤ t.eval env := by
        have : ¬ loc1 tmp < 0 := by simpa [Cond.Holds, Expr.val] using hc
        rw [hlt] at this; omega
      refine sr_storeThen (OUT + j) (t.eval env) ?_ ⟨haddr, sr_gv_var hlt, by simp at hsp; omega⟩
        (by simp only [Cond.cost, Expr.cost] at hT ⊢; omega)
      refine (hrest _ ?_).mono (by simp only [Cond.cost, Expr.cost] at hT ⊢; omega) fun _ h => h
      rw [Int.toNat_of_nonneg hnn]

theorem sr2fr_stores_ends {lim : Limits} {P : Program} {d : ℕ} {OUT Tr : ℕ} {rest : Stmt}
    {loc : ℕ → ℤ} {Q : State → Prop} (cs : List ℕ) :
    ∀ (j : ℕ) (μ1 : ℕ → ℤ), loc 5 = OUT → OUT + j + cs.length ≤ lim.space →
      (lim.space : ℤ) ≤ lim.word → (∀ c ∈ cs, (c : ℤ) ≤ lim.word) →
      (∀ μ2 : ℕ → ℤ, Seg μ2 (OUT + j) (cs.map fun c : ℕ => (c : ℤ)) →
        (∀ a < OUT + j, μ2 a = μ1 a) → Ends lim P d rest ⟨loc, μ2⟩ Tr Q) →
      Ends lim P d (sr2frStores rest j cs) ⟨loc, μ1⟩ (5 * cs.length + Tr) Q := by
  induction cs with
  | nil =>
    intro j μ1 _ _ _ _ hrest
    simpa [sr2frStores] using hrest μ1 (by simp) fun _ _ => rfl
  | cons c cs ih =>
    intro j μ1 h5 hsp hsw hcs hrest
    simp only [sr2frStores, List.length_cons] at hsp ⊢
    have haddr : SrGives lim ⟨loc, μ1⟩ (v 5 +' k j) ((OUT + j : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var h5) (sr_gv_const (by omega)) (by push_cast; omega)
    refine sr_storeThen (OUT + j) (c : ℤ) ?_ ⟨haddr, sr_gv_const (hcs c (by simp)),
      by omega⟩ (by simp only [Expr.cost]; omega)
    refine (ih (j + 1) _ h5 (by omega) hsw (fun c' hc' => hcs c' (by simp [hc'])) ?_).mono
      (by simp [Expr.cost]; omega) fun _ h => h
    intro μ2 hseg hkeep
    refine hrest μ2 ?_ fun a ha => by rw [hkeep a (by omega), Function.update_of_ne (by omega)]
    rw [List.map_cons, seg_cons]
    refine ⟨?_, by simpa [Nat.add_assoc] using hseg⟩
    rw [hkeep (OUT + j) (by omega), Function.update_self]

/-! ## 5. Needs -/

theorem sr2fr_getD_le_prod (ps : List ℕ) (i : ℕ) : ps.getD i 0 + 1 ≤ (ps.map (· + 1)).prod := by
  induction ps generalizing i with
  | nil => simp
  | cons q ps ih =>
    have hpos : 1 ≤ (ps.map (· + 1)).prod := List.one_le_prod_of_one_le (by simp)
    cases i with
    | zero => simp only [List.getD_cons_zero, List.map_cons, List.prod_cons]; nlinarith
    | succ i =>
      simp only [List.getD_cons_succ, List.map_cons, List.prod_cons]
      have := ih i; nlinarith

/-- A need bounded by `A · Π (p + 1)^e` is polynomial. -/
theorem sr2fr_polyNeedN {need : List ℕ → Need} (A e : ℕ)
    (h : ∀ ps, (need ps).word ≤ A * (ps.map (· + 1)).prod ^ e ∧ (need ps).cells ≤ A ∧
      (need ps).depth ≤ A) : PolyNeedN need := by
  refine ⟨A, e, fun ps => ?_⟩
  have hA : A ≤ 2 ^ A := Nat.lt_two_pow_self.le
  have hpos : 1 ≤ (ps.map (· + 1)).prod := List.one_le_prod_of_one_le (by simp)
  have hpe : 1 ≤ (ps.map (· + 1)).prod ^ e := Nat.one_le_pow _ _ hpos
  obtain ⟨h1, h2, h3⟩ := h ps
  simp only [polyBound]
  refine ⟨le_trans h1 (Nat.mul_le_mul_right _ hA), ?_, ?_⟩ <;> nlinarith

/-- Word of a route tree at scale `L` and argument sum `s`. -/
def sr2frWord {n : ℕ} (T : Sr2fpDL (Sr2frLeaf n)) (L s : ℕ) : ℕ :=
  ((L + s + 2) * (sr2frM T + 1)) ^ sr2frS T + n + sr2frNV T + sr2frOL T + T.pcmax + 2

/-- Need of a route tree: params `[L, sum, length]`. -/
def sr2frNeed {n : ℕ} (T : Sr2fpDL (Sr2frLeaf n)) : List ℕ → Need := fun ps =>
  ⟨sr2frWord T (ps.getD 0 0) (ps.getD 1 0), 2 + sr2frOL T, 1⟩

theorem sr2fr_need_poly {n : ℕ} (T : Sr2fpDL (Sr2frLeaf n)) : PolyNeedN (sr2frNeed T) := by
  refine sr2fr_polyNeedN ((2 * (sr2frM T + 1)) ^ sr2frS T + n + sr2frNV T + 2 * sr2frOL T +
    T.pcmax + 4) (sr2frS T) fun ps => ?_
  have h0 := sr2fr_getD_le_prod ps 0
  have h1 := sr2fr_getD_le_prod ps 1
  set Pr := (ps.map (· + 1)).prod
  have hpos : 1 ≤ Pr ^ sr2frS T := Nat.one_le_pow _ _ (by omega)
  have hb : ((ps.getD 0 0 + ps.getD 1 0 + 2) * (sr2frM T + 1)) ^ sr2frS T ≤
      (2 * (sr2frM T + 1)) ^ sr2frS T * Pr ^ sr2frS T := by
    rw [← mul_pow]
    refine Nat.pow_le_pow_left ?_ _
    calc (ps.getD 0 0 + ps.getD 1 0 + 2) * (sr2frM T + 1) ≤ (2 * Pr) * (sr2frM T + 1) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (sr2frM T + 1) * Pr := by ring
  simp only [sr2frNeed, sr2frWord]
  refine ⟨?_, by omega, by omega⟩
  generalize Pr ^ sr2frS T = Y at hb hpos ⊢
  nlinarith

/-! ## 6. The route implementation -/

/-- Steps of a route tree (constant). -/
def sr2frTime {n : ℕ} (T : Sr2fpDL (Sr2frLeaf n)) : ℕ :=
  11 * sr2frNV T + 2 + T.tcost + 10 + (sr2frOL T * (4 * sr2frS T + 10) + 2)

theorem sr2fr_leaf_ends {n : ℕ} {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ}
    {OUT NV V Mc S OL : ℕ} {env : ℕ → ℤ} (a : Sr2frLeaf n)
    (h5 : loc 5 = OUT) (hloc : ∀ i < NV, loc (6 + i) = env i)
    (hts : ∀ t ∈ a.2.1, t.nvar ≤ NV ∧ t.cmax ≤ Mc ∧ t.size ≤ S) (hOL : a.2.1.length ≤ OL)
    (hV : ∀ i < NV, |env i| ≤ V)
    (hw : ((((V + 2) * (Mc + 1)) ^ S : ℕ) : ℤ) ≤ lim.word) (hnw : ((n + OL : ℕ) : ℤ) ≤ lim.word)
    (hsp : OUT + 2 + OL ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Ends lim P d (sr2frLeafStmt (7 + NV) a) ⟨loc, μ⟩ (10 + (OL * (4 * S + 10) + 2))
      fun σ' => σ'.loc 0 = a.2.1.length ∧
        Seg σ'.mem OUT ((sr2frHdr a).map (fun c : ℕ => (c : ℤ)) ++
          a.2.1.map fun t => ((t.eval env).toNat : ℤ)) ∧
        ∀ x < OUT, σ'.mem x = μ x := by
  have hhl : (sr2frHdr a).length = 2 := rfl
  have hT : 5 * (sr2frHdr a).length + (a.2.1.length * (4 * S + 10) + 2) ≤
      10 + (OL * (4 * S + 10) + 2) := by
    rw [hhl]; have := Nat.mul_le_mul_right (4 * S + 10) hOL; omega
  refine (sr2fr_stores_ends (rest := sr2frOuts (7 + NV) a.2.1.length (sr2frHdr a).length a.2.1)
    (Tr := a.2.1.length * (4 * S + 10) + 2) (Q := fun σ' => σ'.loc 0 = a.2.1.length ∧
        Seg σ'.mem OUT ((sr2frHdr a).map (fun c : ℕ => (c : ℤ)) ++
          a.2.1.map fun t => ((t.eval env).toNat : ℤ)) ∧
        ∀ x < OUT, σ'.mem x = μ x)
    (sr2frHdr a) 0 μ h5 (by rw [hhl]; omega) hsw ?_ ?_).mono hT fun _ h => h
  · intro c hc
    simp only [sr2frHdr, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · have := a.1.isLt; push_cast at hnw; omega
    · split_ifs <;> push_cast at hnw ⊢ <;> omega
  · intro μ2 hseg hkeep
    refine (sr2fr_outs_ends (tmp := 7 + NV) (len := a.2.1.length) (NV := NV) (V := V) (Mc := Mc)
      (S := S) (env := env) a.2.1 (sr2frHdr a).length loc μ2 h5 hloc (by omega) hts hV hw
      (by push_cast at hnw ⊢; omega) (by rw [hhl]; omega) hsw).mono le_rfl ?_
    rintro ⟨loc', μ'⟩ ⟨h0, hseg', hkeep'⟩
    refine ⟨h0, ?_, fun x hx => by rw [hkeep' x (by omega), hkeep x (by omega)]⟩
    rw [seg_append]
    refine ⟨hseg.congr fun i hi => hkeep' _ (by simp at hi; omega), by simpa using hseg'⟩

/-- **Every route tree is implementable** (constant time). -/
theorem sr2fr_routeImpl {n : ℕ} (T : Sr2fpDL (Sr2frLeaf n)) : Sr2RouteImpl (sr2frRoute T) := by
  refine ⟨[sr2frBody T], 0, sr2frTime T, 0, sr2frNeed T, sr2fr_need_poly T, ?_⟩
  intro R lim dp L p es σs IN OUT μ hmem hIO hok
  obtain ⟨hw, hcells, hsw, -⟩ := hok
  simp only [sr2frNeed, List.getD_cons_zero, List.getD_cons_succ] at hw hcells
  have hW0 : ((((L + (es ++ σs).sum + 2) * (sr2frM T + 1)) ^ sr2frS T : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by simp only [sr2frWord]; omega)) hw
  have hNVw : (sr2frNV T : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by simp only [sr2frWord]; omega)) hw
  have hnw : ((n + sr2frOL T : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by simp only [sr2frWord]; omega)) hw
  have hpcw : (T.pcmax : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by simp only [sr2frWord]; omega)) hw
  clear hw
  set NV := sr2frNV T
  set S := sr2frS T
  set Mc := sr2frM T
  set V := L + (es ++ σs).sum
  set env := sr2frEnv L es σs with henvdef
  have hWn : ((((V + 2) * (Mc + 1)) ^ S : ℕ) : ℤ) ≤ lim.word := by
    simpa only [V, Nat.add_assoc] using hW0
  refine Meets.of_body (body := sr2frBody T) (by simp) ?_
  simp only [pow_zero, mul_one]
  have hf : ∀ i, frame [(L : ℤ), (p : ℤ), (es.length : ℤ), (σs.length : ℤ), (IN : ℤ), (OUT : ℤ)] i =
      [(L : ℤ), (p : ℤ), (es.length : ℤ), (σs.length : ℤ), (IN : ℤ), (OUT : ℤ)].getD i 0 :=
    fun i => rfl
  refine sr_next (11 * NV + 2) (sr2fr_pre_ends (L := L) (IN := IN) (es := es) (σs := σs) NV
    (by rw [hf]; rfl) (by rw [hf]; rfl) (by rw [hf]; rfl) (by rw [hf]; rfl) hmem
    (by omega) hsw hNVw) (by simp only [sr2frTime]; omega) fun ⟨loc', μ'⟩ ⟨hμ, hlo, henv⟩ => ?_
  dsimp only at hμ hlo henv; subst μ'
  have h5 : loc' 5 = OUT := by rw [hlo 5 (by omega), hf]; rfl
  have h1 : loc' 1 = p := by rw [hlo 1 (by omega), hf]; rfl
  have hV : ∀ i, |env i| ≤ V := fun i => by
    have := sr2fr_env_abs L es σs i; exact_mod_cast this
  set a := T.eval env p
  have ha : a ∈ T.leaves := Sr2fpDL.eval_mem_leaves env p T
  have hleaf := sr2fr_leaf_ends (lim := lim) (P := [sr2frBody T] ++ R) (d := dp) (μ := μ)
    (NV := NV) (V := V) (Mc := Mc) (S := S) (OL := sr2frOL T) (env := env) a h5
    (fun i hi => henv i (by omega))
    (fun t ht => ⟨le_trans (sr2fr_le_OM _ ha ht) (le_max_right _ _),
      le_trans (sr2fr_le_OM _ ha ht) (le_max_right _ _),
      le_trans (sr2fr_le_OM _ ha ht) (le_max_right _ _)⟩)
    (sr2fr_le_OL ha) (fun i _ => hV i) hWn hnw (by omega) hsw
  have hc := sr2fp_compile_ends (P := [sr2frBody T] ++ R) (d := dp) (σ := ⟨loc', μ⟩)
    (ρ := sr2frRho) (pe := v 1) (env := env) (p := p) (V := V) (M := Mc) (S := S)
    (lf := sr2frLeafStmt (7 + NV))
    (Q := fun a σ' => σ'.loc 0 = a.2.1.length ∧
        Seg σ'.mem OUT ((sr2frHdr a).map (fun c : ℕ => (c : ℤ)) ++
          a.2.1.map fun t => ((t.eval env).toNat : ℤ)) ∧
        ∀ x < OUT, σ'.mem x = μ x) T
    (fun i hi => ⟨sr_gv_var (henv i (by simp only [NV, sr2frNV]; omega)), by
      simp [sr2frRho, Expr.cost]⟩)
    (fun i _ => hV i) (sr_gv_var h1) (by simp [Expr.cost]) (le_max_left _ _) (le_max_left _ _)
    hWn hpcw hleaf
  have hTe : sr2frTime T = 11 * NV + 2 + (10 + (sr2frOL T * (4 * S + 10) + 2) + T.tcost) := by
    simp only [sr2frTime, NV, S]; ring
  refine hc.mono (by rw [hTe]; omega) ?_
  rintro ⟨locf, μf⟩ ⟨h0, hseg, hkeep⟩
  simp only [henvdef] at h0 hseg
  refine ⟨by simp [sr2frRoute, h0], ?_, hkeep⟩
  convert hseg using 3
  simp only [sr2frRoute, sr2frHdr, List.map_map, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append]
  congr 2
  · split_ifs <;> simp_all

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
# Shared-rows 2.8532298: routes of the high families (`ModSr2FamTreeHighRoute`)

* Rational guards: `Sr2fthQP` (rational constants) compiles to an integer polynomial with a
  positive scale (`sr2fth_qp_toZ`). Guards are written over the rates `ρ i = (es ++ σs)_i / L`,
  and `sr2fth_route_rates` evaluates a homogenized tree at the route variables.
* The terminal route (`sr2fth_term_routeOK`) and the vertex route (`sr2fth_V_routeOK`).
-/

namespace APSPResearch.Modular.SharedRows

/-! ## Rational guards -/

/-- Polynomials with rational constants. -/
inductive Sr2fthQP : Type
  | c (q : ℚ)
  | v (i : ℕ)
  | add (a b : Sr2fthQP)
  | sub (a b : Sr2fthQP)
  | mul (a b : Sr2fthQP)

namespace Sr2fthQP

/-- Value at `ρ`. -/
def eval (ρ : ℕ → ℚ) : Sr2fthQP → ℚ
  | c q => q
  | v i => ρ i
  | add a b => a.eval ρ + b.eval ρ
  | sub a b => a.eval ρ - b.eval ρ
  | mul a b => a.eval ρ * b.eval ρ

/-- Integer polynomial and positive scale: `toZ.1 = toZ.2 · t`. -/
def toZ : Sr2fthQP → Sr2fpPoly × ℕ
  | c q => (.const q.num, q.den)
  | v i => (.var i, 1)
  | add a b => (.add (.mul a.toZ.1 (.const b.toZ.2)) (.mul b.toZ.1 (.const a.toZ.2)),
      a.toZ.2 * b.toZ.2)
  | sub a b => (.sub (.mul a.toZ.1 (.const b.toZ.2)) (.mul b.toZ.1 (.const a.toZ.2)),
      a.toZ.2 * b.toZ.2)
  | mul a b => (.mul a.toZ.1 b.toZ.1, a.toZ.2 * b.toZ.2)

theorem toZ_spec (ρ : ℕ → ℚ) : ∀ t : Sr2fthQP,
    0 < t.toZ.2 ∧ t.toZ.1.eval ρ = (t.toZ.2 : ℚ) * t.eval ρ
  | c q => ⟨q.den_pos, by simp [toZ, eval, Sr2fpPoly.eval, Rat.mul_den_eq_num]⟩
  | v i => ⟨one_pos, by simp [toZ, eval, Sr2fpPoly.eval]⟩
  | add a b => by
    obtain ⟨ha, ea⟩ := toZ_spec ρ a; obtain ⟨hb, eb⟩ := toZ_spec ρ b
    refine ⟨Nat.mul_pos ha hb, ?_⟩
    simp only [toZ, eval, Sr2fpPoly.eval, ea, eb]; push_cast; ring
  | sub a b => by
    obtain ⟨ha, ea⟩ := toZ_spec ρ a; obtain ⟨hb, eb⟩ := toZ_spec ρ b
    refine ⟨Nat.mul_pos ha hb, ?_⟩
    simp only [toZ, eval, Sr2fpPoly.eval, ea, eb]; push_cast; ring
  | mul a b => by
    obtain ⟨ha, ea⟩ := toZ_spec ρ a; obtain ⟨hb, eb⟩ := toZ_spec ρ b
    refine ⟨Nat.mul_pos ha hb, ?_⟩
    simp only [toZ, eval, Sr2fpPoly.eval, ea, eb]; push_cast; ring

/-- The guard of `t` (sign of `t`). -/
def guard (t : Sr2fthQP) : Sr2fpPoly := t.toZ.1

theorem guard_neg (ρ : ℕ → ℚ) (t : Sr2fthQP) : t.guard.eval ρ < 0 ↔ t.eval ρ < 0 := by
  obtain ⟨h, e⟩ := toZ_spec ρ t
  unfold guard; rw [e]
  have : (0 : ℚ) < t.toZ.2 := by exact_mod_cast h
  constructor
  · intro hl; by_contra hc; push Not at hc; nlinarith
  · intro hl; nlinarith

/-- Sum of variables `i, i+1, …, i+k-1`. -/
def vsum (i : ℕ) : ℕ → Sr2fthQP
  | 0 => c 0
  | k + 1 => add (v i) (vsum (i + 1) k)

theorem eval_vsum (ρ : ℕ → ℚ) : ∀ i k, (vsum i k).eval ρ = ∑ t ∈ Finset.range k, ρ (i + t)
  | i, 0 => by simp [vsum, eval]
  | i, k + 1 => by
    rw [Finset.sum_range_succ', vsum, eval, eval_vsum ρ (i + 1) k]
    simp only [add_zero]
    rw [add_comm]; congr 1
    refine Finset.sum_congr rfl fun t _ => by ring_nf

end Sr2fthQP

/-- A test on a rational guard: `pos` when `t ≥ 0`. -/
def sr2fthTest {α : Type} (t : Sr2fthQP) (pos neg : Sr2fpDL α) : Sr2fpDL α :=
  .test t.guard pos neg

theorem sr2fth_test_eval {α : Type} (ρ : ℕ → ℚ) (p : ℕ) (t : Sr2fthQP) (pos neg : Sr2fpDL α) :
    (sr2fthTest t pos neg).eval ρ p = if t.eval ρ < 0 then neg.eval ρ p else pos.eval ρ p := by
  simp only [sr2fthTest, Sr2fpDL.eval, Sr2fthQP.guard_neg]

/-! ## Route variables -/

/-- Rates of the route variables. -/
def sr2fthRates (N : ℕ) (es σs : List ℕ) : ℕ → ℚ := fun i => srExchRate N ((es ++ σs).getD i 0)

/-- **A homogenized tree at the route variables** selects the leaf of the tree at the rates. -/
theorem sr2fth_route_rates {α : Type} (N p : ℕ) (es σs : List ℕ) (t : Sr2fpDL α) :
    t.homT.eval (sr2frEnv (max 1 (Nat.log2 N)) es σs) p = t.eval (sr2fthRates N es σs) p := by
  rw [← Sr2fpDL.eval_intCast]
  have hL : (0 : ℚ) < (max 1 (Nat.log2 N) : ℕ) := by exact_mod_cast (by omega : 0 < max 1 (Nat.log2 N))
  have e : (fun i => ((sr2frEnv (max 1 (Nat.log2 N)) es σs i : ℤ) : ℚ)) =
      Sr2fpPoly.henv ((max 1 (Nat.log2 N) : ℕ) : ℚ) fun i =>
        ((max 1 (Nat.log2 N) : ℕ) : ℚ) * sr2fthRates N es σs i := by
    funext i
    rcases i with _ | i
    · simp [sr2frEnv, Sr2fpPoly.henv]
    · simp only [sr2frEnv, Sr2fpPoly.henv, sr2fthRates, srExchRate, Int.cast_natCast]
      push_cast
      field_simp
  rw [e, Sr2fpDL.eval_homT hL]

/-- Output polynomial: variable `i` of `es ++ σs`. -/
def sr2fthOv (i : ℕ) : Sr2fpPoly := .var (i + 1)

/-- Output polynomial: the sum of variables `i, …, i+k-1` of `es ++ σs`. -/
def sr2fthOs (i : ℕ) : ℕ → Sr2fpPoly
  | 0 => .const 0
  | k + 1 => .add (.var (i + 1)) (sr2fthOs (i + 1) k)

theorem sr2fth_ov_eval (L : ℕ) (es σs : List ℕ) (i : ℕ) :
    ((sr2fthOv i).eval (sr2frEnv L es σs)).toNat = (es ++ σs).getD i 0 := by
  simp [sr2fthOv, Sr2fpPoly.eval, sr2frEnv, Sr2fpPoly.henv]

theorem sr2fth_os_eval (L : ℕ) (es σs : List ℕ) : ∀ i k,
    (sr2fthOs i k).eval (sr2frEnv L es σs) = ((∑ t ∈ Finset.range k, (es ++ σs).getD (i + t) 0 : ℕ) : ℤ)
  | i, 0 => by simp [sr2fthOs, Sr2fpPoly.eval]
  | i, k + 1 => by
    rw [Finset.sum_range_succ', sr2fthOs, Sr2fpPoly.eval, sr2fth_os_eval L es σs (i + 1) k]
    simp only [sr2frEnv, Sr2fpPoly.henv, add_zero]
    push_cast
    rw [add_comm]; congr 1
    refine Finset.sum_congr rfl fun t _ => by ring_nf

/-! ## The terminal route -/

/-- Route of the terminal node: always to the leaf, parameters `es ++ [Σσ]`. -/
def sr2fthTermRT : Sr2fpDL (Sr2frLeaf 1) :=
  .leaf (0, [sr2fthOv 0, sr2fthOv 1, sr2fthOs 2 4], false)

theorem sr2fth_termRT_eq (L p e0 e1 a b c d : ℕ) :
    sr2frRoute sr2fthTermRT L p [e0, e1] [a, b, c, d] = (0, [e0, e1, a + b + c + d], false) := by
  have h := sr2fth_os_eval L [e0, e1] [a, b, c, d] 2 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  simp only [sr2fr_route_eq, sr2fthTermRT, Sr2fpDL.eval, List.map_cons, List.map_nil,
    sr2fth_ov_eval, h]
  simp [add_assoc]
  omega

theorem sr2fth_term_routeOK {P : Sr2fthPair} (H : Sr2fthPairOK P) :
    Sr2RouteOK (sr2fthTermSpec P) (sr2fthTermL P) (sr2fthTermB P) ![sr2fthTermLeaf P]
      (sr2frRoute sr2fthTermRT) := by
  intro N es σs p hdom hp hσ hR hG
  simp only [sr2fthTermL] at hp
  obtain rfl : p = 0 := by omega
  obtain ⟨x, g, hxs, -⟩ := id hdom
  match es, σs, hσ, hxs with
  | [e0, e1], [a, b, c, d], _, _ =>
    have h := sr2fth_term_route H N [e0, e1] [a, b, c, d] hdom rfl hR hG.2 hG.1
    simp only [sr2fth_termRT_eq]
    simp only [List.cons_append, List.nil_append, List.sum_cons, List.sum_nil, add_zero] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have e : a + b + c + d = a + (b + (c + d)) := by ring
    rw [e]
    refine ⟨by simpa using h1, by simpa using h2, by simpa using h3.le, by simpa using h4, 0,
      by simp [sr2fthTermL], by simpa using h5, Or.inl (by simpa using h3)⟩

/-! ## The vertex route -/

/-- Route of a vertex node: to the terminal node (transposed, `[e₀, e₁ + e₂ + Σσ]`) when
`(e₁ + e₂ + Σσ)/L ≤ w`, else to the vertex leaf (`es ++ [Σσ]`). -/
def sr2fthVRT (P : Sr2fthPair) : Sr2fpDL (Sr2frLeaf 2) :=
  sr2fthTest (.sub (.c P.w) (Sr2fthQP.vsum 1 6))
    (.leaf (0, [sr2fthOv 0, sr2fthOs 1 6], true))
    (.leaf (1, [sr2fthOv 0, sr2fthOv 1, sr2fthOv 2, sr2fthOs 3 4], false))

theorem sr2fth_VRT_eq (P : Sr2fthPair) (N p e0 e1 e2 a b c d : ℕ) :
    sr2frRoute (sr2fthVRT P).homT (max 1 (Nat.log2 N)) p [e0, e1, e2] [a, b, c, d] =
      if P.w < srExchRate N (e1 + e2 + (a + (b + (c + d)))) then
        (1, [e0, e1, e2, a + (b + (c + d))], false)
      else (0, [e0, e1 + e2 + (a + (b + (c + d)))], true) := by
  have h1 := sr2fth_os_eval (max 1 (Nat.log2 N)) [e0, e1, e2] [a, b, c, d] 1 6
  have h3 := sr2fth_os_eval (max 1 (Nat.log2 N)) [e0, e1, e2] [a, b, c, d] 3 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1 h3
  have hv : (Sr2fthQP.sub (.c P.w) (Sr2fthQP.vsum 1 6)).eval
      (sr2fthRates N [e0, e1, e2] [a, b, c, d]) =
      P.w - srExchRate N (e1 + e2 + (a + (b + (c + d)))) := by
    simp only [Sr2fthQP.eval, Sr2fthQP.eval_vsum, Finset.sum_range_succ, Finset.sum_range_zero,
      sr2fthRates]
    simp [sr2fth_exch_add]; ring
  simp only [sr2fr_route_eq, sr2fth_route_rates, sr2fthVRT, sr2fth_test_eval, hv, sub_neg]
  split_ifs <;> simp [Sr2fpDL.eval, sr2fth_ov_eval, h1, h3] <;> omega

theorem sr2fth_V_routeOK {P : Sr2fthPair} (H : Sr2fthPairOK P) (hbig : Sr2fthBig P)
    {a : Fin 2 → ℕ} (ha : Sr2fthComb P a) :
    Sr2RouteOK (sr2fthVSpec P a) (sr2fthVL P a) (sr2fthVB P a) ![sr2fthTermSpec P, sr2fthVLeaf P]
      (sr2frRoute (sr2fthVRT P).homT) := by
  intro N es σs p hdom hp hσ hR hG
  simp only [sr2fthVL] at hp
  obtain rfl : p = 0 := by omega
  obtain ⟨x, s0, s1, hxs, -⟩ := id hdom
  match es, σs, hσ, hxs with
  | [e0, e1, e2], [a', b, c, d], _, _ =>
    rw [sr2fth_VRT_eq]
    have hsum : [a', b, c, d].sum = a' + (b + (c + d)) := by simp
    split_ifs with hw
    · have h := sr2fth_V_routeLeaf H hbig ha N e0 e1 e2 [a', b, c, d] hdom rfl hR hG
        (by rw [hsum]; exact hw.le)
      rw [hsum] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      exact ⟨by simpa using h1, by simpa using h2, by simpa using h3.le, by simpa using h4, 0,
        by simp [sr2fthVL], by simpa using h5, Or.inl (by simpa using h3)⟩
    · push Not at hw
      have h := sr2fth_V_routeT H ha N e0 e1 e2 [a', b, c, d] hdom rfl hR
        (by rw [hsum]; exact hw)
      rw [hsum] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      exact ⟨by simpa using h1, by simpa using h2, by simpa using h3.le, by simpa using h4, 0,
        by simp [sr2fthVL], by simpa using h5, Or.inl (by simpa using h3)⟩

/-! ## Chains of tests (segment selection) -/

/-- Chain of tests: the first guard `g_t ≥ 0` selects `k (i + t)`; none selects `k (i + len)`. -/
def sr2fthChain {α : Type} (k : ℕ → Sr2fpDL α) : List Sr2fthQP → ℕ → Sr2fpDL α
  | [], i => k i
  | g :: gs, i => sr2fthTest g (k i) (sr2fthChain k gs (i + 1))

/-- Number of leading negative guards. -/
def sr2fthFirst (ρ : ℕ → ℚ) : List Sr2fthQP → ℕ
  | [] => 0
  | g :: gs => if g.eval ρ < 0 then sr2fthFirst ρ gs + 1 else 0

theorem sr2fth_chain_eval {α : Type} (ρ : ℕ → ℚ) (p : ℕ) (k : ℕ → Sr2fpDL α) :
    ∀ gs i, (sr2fthChain k gs i).eval ρ p = (k (i + sr2fthFirst ρ gs)).eval ρ p
  | [], i => by simp [sr2fthChain, sr2fthFirst]
  | g :: gs, i => by
    rw [sr2fthChain, sr2fth_test_eval, sr2fthFirst]
    split_ifs
    · rw [sr2fth_chain_eval ρ p k gs (i + 1)]; congr 2; omega
    · simp

/-- A chain computes `sr2fthSegAux` when its guards decide the segment tests. -/
theorem sr2fth_chain_seg (ρ : ℕ → ℚ) (P : Sr2fthPair) (j : Fin 2) (x M : ℚ) :
    ∀ (gs : List Sr2fthQP) (i : ℕ),
      (∀ t (ht : t < gs.length), (0 ≤ (gs[t]).eval ρ ↔ M ≤ P.lam x j * P.kn j (i + t + 1))) →
      i + sr2fthFirst ρ gs = sr2fthSegAux P j x M i gs.length
  | [], i, _ => by simp [sr2fthFirst, sr2fthSegAux]
  | g :: gs, i, h => by
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero, add_zero] at h0
    simp only [sr2fthFirst, List.length_cons, sr2fthSegAux]
    by_cases hg : g.eval ρ < 0
    · have hM : ¬ M ≤ P.lam x j * P.kn j (i + 1) := fun hM => by linarith [h0.2 hM]
      rw [if_pos hg, if_neg hM, ← sr2fth_chain_seg ρ P j x M gs (i + 1) fun t ht => by
        have := h (t + 1) (by simp; omega)
        simpa [show i + (t + 1) + 1 = i + 1 + t + 1 by omega] using this]
      omega
    · push Not at hg
      rw [if_neg (not_lt.2 hg), if_pos (h0.1 hg)]; simp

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
# Shared-rows 2.8532298: the root route of the high families (`ModSr2FamTreeHighRootRT`)

The route of the nested root (concise §7 "Last two families", "Grid rule") as a decision tree
over the rates `ρ = (x, s₀, s₁)` (`sr2fthPairT`), one per population (`sr2fthPopT`):

* test `Σ λ_j e_j − (s₀ + s₁) ≥ 0`; if it fails, go to the root leaf with parameters `[e, σ₀+σ₁]`;
* otherwise test `λ_j q_j − s_j ≥ 0` for both grids (this fixes `m_j = min(s_j, λ_j q_j)`), test
  `D > 0` with `D = Σ(λ_j e_j − m_j)`, and run a chain of knot tests per grid
  (`sr2fthGridT`): the selected segments are `sr2fthSel` (`sr2fth_pairT_eval`).

Kid indices: `p·(K²+1) + a₀K + a₁` (vertex node of combination `a`) and `p·(K²+1) + K²` (root
leaf). The kid trees are `sr2fthRootKid`; `sr2fth_root_routeOK` is the route soundness.
-/

namespace APSPResearch.Modular.SharedRows

/-! ## Rational guards of a pair -/

/-- `λ_j(x)` as a rational polynomial in variable `0`. -/
def sr2fthLamQ (P : Sr2fthPair) (j : Fin 2) : Sr2fthQP :=
  ![.sub (.c 1) (.mul (.c (1 / (P.x1 - P.x0))) (.sub (.v 0) (.c P.x0))),
    .mul (.c (1 / (P.x1 - P.x0))) (.sub (.v 0) (.c P.x0))] j

theorem sr2fth_lamQ_eval (P : Sr2fthPair) (ρ : ℕ → ℚ) (j : Fin 2) :
    (sr2fthLamQ P j).eval ρ = P.lam (ρ 0) j := by
  fin_cases j <;> simp [sr2fthLamQ, Sr2fthQP.eval, Sr2fthPair.lam, Sr2fthPair.T] <;> ring

/-- `s_j` (variable `j + 1`). -/
def sr2fthSQ (j : Fin 2) : Sr2fthQP := .v (j.val + 1)

/-- `m_j`: `s_j` when `b j`, else `λ_j q_j`. -/
def sr2fthMmQ (P : Sr2fthPair) (b : Fin 2 → Bool) (j : Fin 2) : Sr2fthQP :=
  if b j then sr2fthSQ j else .mul (sr2fthLamQ P j) (.c (P.q j))

/-- `D = Σ (λ_j e_j − m_j)`. -/
def sr2fthDQ (P : Sr2fthPair) (b : Fin 2 → Bool) : Sr2fthQP :=
  .add (.sub (.mul (sr2fthLamQ P 0) (.c (P.e 0))) (sr2fthMmQ P b 0))
    (.sub (.mul (sr2fthLamQ P 1) (.c (P.e 1))) (sr2fthMmQ P b 1))

/-- `M_j · D = m_j D + (g − Σ m)(λ_j e_j − m_j)`. -/
def sr2fthNumQ (P : Sr2fthPair) (b : Fin 2 → Bool) (j : Fin 2) : Sr2fthQP :=
  .add (.mul (sr2fthMmQ P b j) (sr2fthDQ P b))
    (.mul (.sub (.add (.v 1) (.v 2)) (.add (sr2fthMmQ P b 0) (sr2fthMmQ P b 1)))
      (.sub (.mul (sr2fthLamQ P j) (.c (P.e j))) (sr2fthMmQ P b j)))

/-- Knot test `t` of grid `j` (`M_j ≤ λ_j k_{t+1}`), for `D > 0` (`pos`) or `D = 0`. -/
def sr2fthGuardQ (P : Sr2fthPair) (b : Fin 2 → Bool) (pos : Bool) (j : Fin 2) (t : ℕ) :
    Sr2fthQP :=
  if pos then .sub (.mul (.mul (sr2fthLamQ P j) (.c (P.kn j (t + 1)))) (sr2fthDQ P b))
      (sr2fthNumQ P b j)
  else .sub (.mul (sr2fthLamQ P j) (.c (P.kn j (t + 1)))) (sr2fthMmQ P b j)

/-- The knot tests of grid `j`. -/
def sr2fthGuards (P : Sr2fthPair) (b : Fin 2 → Bool) (pos : Bool) (j : Fin 2) : List Sr2fthQP :=
  (List.range (P.nr j - 2)).map (sr2fthGuardQ P b pos j)

/-- Segment selection of grid `j`, continued by `k`. -/
def sr2fthGridT {α : Type} (P : Sr2fthPair) (b : Fin 2 → Bool) (pos : Bool) (j : Fin 2)
    (k : ℕ → Sr2fpDL α) : Sr2fpDL α :=
  if b j then sr2fthChain k (sr2fthGuards P b pos j) 0 else k (P.nr j - 2)

/-- Selection of both segments once `m` is fixed: test `D > 0`, then the two grids. -/
def sr2fthSelT {α : Type} (P : Sr2fthPair) (lf : ℕ → ℕ → Sr2fpDL α) (b : Fin 2 → Bool) :
    Sr2fpDL α :=
  sr2fthTest (.sub (.c 0) (sr2fthDQ P b))
    (sr2fthGridT P b false 0 fun a0 => sr2fthGridT P b false 1 fun a1 => lf a0 a1)
    (sr2fthGridT P b true 0 fun a0 => sr2fthGridT P b true 1 fun a1 => lf a0 a1)

/-- `λ_j q_j − s_j` (nonnegative iff `m_j = s_j`). -/
def sr2fthBQ (P : Sr2fthPair) (j : Fin 2) : Sr2fthQP :=
  .sub (.mul (sr2fthLamQ P j) (.c (P.q j))) (sr2fthSQ j)

/-- `Σ λ_j e_j − (s₀ + s₁)`. -/
def sr2fthTopQ (P : Sr2fthPair) : Sr2fthQP :=
  .sub (.add (.mul (sr2fthLamQ P 0) (.c (P.e 0))) (.mul (sr2fthLamQ P 1) (.c (P.e 1))))
    (.add (.v 1) (.v 2))

/-- The route tree of one population: leaf `ll` above the tops, else `lf (sel 0) (sel 1)`. -/
def sr2fthPairT {α : Type} (P : Sr2fthPair) (lf : ℕ → ℕ → Sr2fpDL α) (ll : Sr2fpDL α) :
    Sr2fpDL α :=
  sr2fthTest (sr2fthTopQ P)
    (sr2fthTest (sr2fthBQ P 0)
      (sr2fthTest (sr2fthBQ P 1) (sr2fthSelT P lf ![true, true]) (sr2fthSelT P lf ![true, false]))
      (sr2fthTest (sr2fthBQ P 1) (sr2fthSelT P lf ![false, true])
        (sr2fthSelT P lf ![false, false])))
    ll

/-! ## Semantics -/

section
variable {P : Sr2fthPair} {ρ : ℕ → ℚ} {x s0 s1 : ℚ}

theorem sr2fth_SQ_eval (h1 : ρ 1 = s0) (h2 : ρ 2 = s1) (j : Fin 2) :
    (sr2fthSQ j).eval ρ = ![s0, s1] j := by
  fin_cases j <;> simp [sr2fthSQ, Sr2fthQP.eval, h1, h2]

theorem sr2fth_MmQ_eval (h0 : ρ 0 = x) (h1 : ρ 1 = s0) (h2 : ρ 2 = s1) {b : Fin 2 → Bool}
    (hb : ∀ j, b j = true ↔ ![s0, s1] j ≤ P.lam x j * P.q j) (j : Fin 2) :
    (sr2fthMmQ P b j).eval ρ = sr2fthMm P x s0 s1 j := by
  unfold sr2fthMmQ sr2fthMm
  by_cases hj : b j = true
  · rw [if_pos hj, sr2fth_SQ_eval h1 h2, min_eq_left ((hb j).1 hj)]
  · rw [if_neg hj, min_eq_right (le_of_lt (not_le.1 fun h => hj ((hb j).2 h)))]
    simp [Sr2fthQP.eval, sr2fth_lamQ_eval, h0]

/-- The denominator `D` of the fill proportion. -/
def sr2fthD (P : Sr2fthPair) (x s0 s1 : ℚ) : ℚ :=
  (P.lam x 0 * P.e 0 - sr2fthMm P x s0 s1 0) + (P.lam x 1 * P.e 1 - sr2fthMm P x s0 s1 1)

theorem sr2fth_DQ_eval (h0 : ρ 0 = x) (h1 : ρ 1 = s0) (h2 : ρ 2 = s1) {b : Fin 2 → Bool}
    (hb : ∀ j, b j = true ↔ ![s0, s1] j ≤ P.lam x j * P.q j) :
    (sr2fthDQ P b).eval ρ = sr2fthD P x s0 s1 := by
  simp only [sr2fthDQ, Sr2fthQP.eval, sr2fth_lamQ_eval, sr2fth_MmQ_eval h0 h1 h2 hb, h0, sr2fthD]

theorem sr2fth_M_mul (j : Fin 2) (hD : sr2fthD P x s0 s1 ≠ 0) :
    sr2fthM P x s0 s1 j * sr2fthD P x s0 s1 = sr2fthMm P x s0 s1 j * sr2fthD P x s0 s1 +
      (s0 + s1 - (sr2fthMm P x s0 s1 0 + sr2fthMm P x s0 s1 1)) *
        (P.lam x j * P.e j - sr2fthMm P x s0 s1 j) := by
  have e : sr2fthTheta P x s0 s1 * sr2fthD P x s0 s1 =
      s0 + s1 - (sr2fthMm P x s0 s1 0 + sr2fthMm P x s0 s1 1) := by
    unfold sr2fthTheta; rw [← sr2fthD, div_mul_cancel₀ _ hD]
  unfold sr2fthM
  linear_combination (P.lam x j * P.e j - sr2fthMm P x s0 s1 j) * e

theorem sr2fth_M_eq_Mm (j : Fin 2) (hD : sr2fthD P x s0 s1 = 0) :
    sr2fthM P x s0 s1 j = sr2fthMm P x s0 s1 j := by
  have : sr2fthTheta P x s0 s1 = 0 := by
    unfold sr2fthTheta; rw [← sr2fthD, hD, div_zero]
  unfold sr2fthM; rw [this, zero_mul, add_zero]

theorem sr2fth_guard_iff (h0 : ρ 0 = x) (h1 : ρ 1 = s0) (h2 : ρ 2 = s1) {b : Fin 2 → Bool}
    (hb : ∀ j, b j = true ↔ ![s0, s1] j ≤ P.lam x j * P.q j) {pos : Bool}
    (hpos : pos = true ↔ 0 < sr2fthD P x s0 s1) (hD : 0 ≤ sr2fthD P x s0 s1) (j : Fin 2)
    (t : ℕ) :
    0 ≤ (sr2fthGuardQ P b pos j t).eval ρ ↔ sr2fthM P x s0 s1 j ≤ P.lam x j * P.kn j (t + 1) := by
  unfold sr2fthGuardQ
  cases pos
  · have hD0 : sr2fthD P x s0 s1 = 0 := by
      rcases hD.lt_or_eq with h | h
      · exact absurd (hpos.2 h) (by simp)
      · exact h.symm
    simp only [Bool.false_eq_true, ite_false, Sr2fthQP.eval, sr2fth_lamQ_eval, h0,
      sr2fth_MmQ_eval h0 h1 h2 hb, sr2fth_M_eq_Mm j hD0, sub_nonneg]
  · have hDp := hpos.1 rfl
    have hm := sr2fth_M_mul (P := P) (x := x) (s0 := s0) (s1 := s1) j hDp.ne'
    simp only [ite_true, sr2fthNumQ, Sr2fthQP.eval, sr2fth_lamQ_eval, h0, h1, h2,
      sr2fth_MmQ_eval h0 h1 h2 hb, sr2fth_DQ_eval h0 h1 h2 hb, sub_nonneg]
    rw [← hm]
    constructor
    · intro h; exact le_of_mul_le_mul_right h hDp
    · intro h; exact mul_le_mul_of_nonneg_right h hD

theorem sr2fth_gridT_eval {α : Type} (H : Sr2fthPairOK P) (h0 : ρ 0 = x) (h1 : ρ 1 = s0)
    (h2 : ρ 2 = s1) {b : Fin 2 → Bool}
    (hb : ∀ j, b j = true ↔ ![s0, s1] j ≤ P.lam x j * P.q j) {pos : Bool}
    (hpos : pos = true ↔ 0 < sr2fthD P x s0 s1) (hD : 0 ≤ sr2fthD P x s0 s1) (j : Fin 2)
    (k : ℕ → Sr2fpDL α) (p : ℕ) :
    (sr2fthGridT P b pos j k).eval ρ p = (k (sr2fthSel P x s0 s1 j)).eval ρ p := by
  unfold sr2fthGridT sr2fthSel
  by_cases hj : b j = true
  · rw [if_pos hj, if_pos ((hb j).1 hj), sr2fth_chain_eval]
    congr 2
    have := sr2fth_chain_seg ρ P j x (sr2fthM P x s0 s1 j) (sr2fthGuards P b pos j) 0
      (fun t ht => by
        simp only [sr2fthGuards, List.getElem_map, List.getElem_range, zero_add]
        exact sr2fth_guard_iff h0 h1 h2 hb hpos hD j t)
    simp only [sr2fthGuards, List.length_map, List.length_range] at this
    exact this
  · rw [if_neg hj, if_neg fun h => hj ((hb j).2 h)]

theorem sr2fth_D_nonneg (H : Sr2fthPairOK P) (hx0 : P.x0 ≤ x) (hx1 : x ≤ P.x1) :
    0 ≤ sr2fthD P x s0 s1 := by
  obtain ⟨hl, -⟩ := sr2fth_lam_convex H.lt hx0 hx1
  have hmE : ∀ j, sr2fthMm P x s0 s1 j ≤ P.lam x j * P.e j := fun j =>
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (sr2fth_q_le_e H j) (hl j))
  have := hmE 0; have := hmE 1
  unfold sr2fthD; linarith

theorem sr2fth_selT_eval {α : Type} (H : Sr2fthPairOK P) (h0 : ρ 0 = x) (h1 : ρ 1 = s0)
    (h2 : ρ 2 = s1) (hx0 : P.x0 ≤ x) (hx1 : x ≤ P.x1) {b : Fin 2 → Bool}
    (hb : ∀ j, b j = true ↔ ![s0, s1] j ≤ P.lam x j * P.q j) (lf : ℕ → ℕ → Sr2fpDL α) (p : ℕ) :
    (sr2fthSelT P lf b).eval ρ p =
      (lf (sr2fthSel P x s0 s1 0) (sr2fthSel P x s0 s1 1)).eval ρ p := by
  have hD := sr2fth_D_nonneg (s0 := s0) (s1 := s1) H hx0 hx1
  unfold sr2fthSelT
  rw [sr2fth_test_eval]
  have hev : (Sr2fthQP.sub (.c 0) (sr2fthDQ P b)).eval ρ = -sr2fthD P x s0 s1 := by
    simp only [Sr2fthQP.eval, sr2fth_DQ_eval h0 h1 h2 hb]; ring
  rw [hev]
  split_ifs with hneg
  · have hpos : true = true ↔ 0 < sr2fthD P x s0 s1 := ⟨fun _ => by linarith, fun _ => rfl⟩
    rw [sr2fth_gridT_eval H h0 h1 h2 hb hpos hD, sr2fth_gridT_eval H h0 h1 h2 hb hpos hD]
  · have hpos : false = true ↔ 0 < sr2fthD P x s0 s1 :=
      ⟨fun h => by simp at h, fun h => by linarith⟩
    rw [sr2fth_gridT_eval H h0 h1 h2 hb hpos hD, sr2fth_gridT_eval H h0 h1 h2 hb hpos hD]

/-- **Semantics of a population's route tree.** -/
theorem sr2fth_pairT_eval {α : Type} (H : Sr2fthPairOK P) (h0 : ρ 0 = x) (h1 : ρ 1 = s0)
    (h2 : ρ 2 = s1) (hx0 : P.x0 ≤ x) (hx1 : x ≤ P.x1) (lf : ℕ → ℕ → Sr2fpDL α)
    (ll : Sr2fpDL α) (p : ℕ) :
    (sr2fthPairT P lf ll).eval ρ p =
      if P.lam x 0 * P.e 0 + P.lam x 1 * P.e 1 < s0 + s1 then ll.eval ρ p
      else (lf (sr2fthSel P x s0 s1 0) (sr2fthSel P x s0 s1 1)).eval ρ p := by
  have htop : (sr2fthTopQ P).eval ρ = P.lam x 0 * P.e 0 + P.lam x 1 * P.e 1 - (s0 + s1) := by
    simp [sr2fthTopQ, Sr2fthQP.eval, sr2fth_lamQ_eval, h0, h1, h2]
  have hB : ∀ j, (sr2fthBQ P j).eval ρ = P.lam x j * P.q j - ![s0, s1] j := by
    intro j
    simp only [sr2fthBQ, Sr2fthQP.eval, sr2fth_lamQ_eval, h0, sr2fth_SQ_eval h1 h2]
  have hb : ∀ b : Fin 2 → Bool, (∀ j, b j = !decide ((sr2fthBQ P j).eval ρ < 0)) →
      ∀ j, b j = true ↔ ![s0, s1] j ≤ P.lam x j * P.q j := by
    intro b hbj j
    rw [hbj j, hB j]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt, sub_nonneg]
  unfold sr2fthPairT
  rw [sr2fth_test_eval, htop]
  by_cases ht : P.lam x 0 * P.e 0 + P.lam x 1 * P.e 1 < s0 + s1
  · rw [if_pos (by linarith), if_pos ht]
  · rw [if_neg (by linarith), if_neg ht]
    rw [sr2fth_test_eval]
    by_cases c0 : (sr2fthBQ P 0).eval ρ < 0 <;> by_cases c1 : (sr2fthBQ P 1).eval ρ < 0 <;>
      simp only [c0, c1, ite_true, ite_false, sr2fth_test_eval] <;>
      rw [sr2fth_selT_eval H h0 h1 h2 hx0 hx1 (hb _ fun j => by fin_cases j <;> simp [c0, c1])]

end

/-! ## Populations -/

/-- Population dispatch: tree `T i` for `p = i`, …, `T (i + n)` for `p ≥ i + n`. -/
def sr2fthPopT {α : Type} (T : ℕ → Sr2fpDL α) : ℕ → ℕ → Sr2fpDL α
  | i, 0 => T i
  | i, n + 1 => .ptest (i + 1) (T i) (sr2fthPopT T (i + 1) n)

theorem sr2fth_popT_eval {α : Type} (T : ℕ → Sr2fpDL α) (ρ : ℕ → ℚ) (p : ℕ) :
    ∀ n i, i ≤ p → p ≤ i + n → (sr2fthPopT T i n).eval ρ p = (T p).eval ρ p
  | 0, i, h1, h2 => by obtain rfl : i = p := by omega
                       rfl
  | n + 1, i, h1, h2 => by
    simp only [sr2fthPopT, Sr2fpDL.eval]
    split_ifs with h
    · obtain rfl : i = p := by omega
      rfl
    · exact sr2fth_popT_eval T ρ p n (i + 1) (by omega) (by omega)

/-! ## Kid trees -/

/-- The terminal subtree: the terminal node over its direct leaf. -/
def sr2fthTTree (P : Sr2fthPair) : Sr2SchedTree :=
  .step (sr2fthTermSpec P) 1 ![.direct (sr2fthTermLeaf P)]

/-- The vertex subtree of combination `a`: the vertex node over the terminal subtree and the
vertex leaf. -/
def sr2fthVTree (P : Sr2fthPair) (a : Fin 2 → ℕ) : Sr2SchedTree :=
  .step (sr2fthVSpec P a) 2 ![sr2fthTTree P, .direct (sr2fthVLeaf P)]

/-- The node family with an empty domain (unused kid indices). -/
def sr2fthEmpty : Sr2NodeSpec := ⟨fun _ => False, fun _ => ⟨0, 0, 0, 0, 0⟩, fun _ => 0, fun _ => 0⟩

instance sr2fthComb_dec (P : Sr2fthPair) (a : Fin 2 → ℕ) : Decidable (Sr2fthComb P a) := by
  unfold Sr2fthComb; infer_instance

/-- Kid `i` of the root: `i = p·(K²+1) + r`; `r = K²` is the root leaf of population `p`, else
`r = a₀K + a₁` is the vertex subtree of `(a₀, a₁)` (empty if not a combination). -/
def sr2fthRootKid (Pp : ℕ → Sr2fthPair) (Kb i : ℕ) : Sr2SchedTree :=
  if i % (Kb * Kb + 1) = Kb * Kb then .direct (sr2fthRootLeaf (Pp (i / (Kb * Kb + 1))))
  else if Sr2fthComb (Pp (i / (Kb * Kb + 1)))
      ![i % (Kb * Kb + 1) / Kb, i % (Kb * Kb + 1) % Kb] then
    sr2fthVTree (Pp (i / (Kb * Kb + 1))) ![i % (Kb * Kb + 1) / Kb, i % (Kb * Kb + 1) % Kb]
  else .direct sr2fthEmpty

/-- Number of root kids, minus one. -/
def sr2fthNK (np Kb : ℕ) : ℕ := np * (Kb * Kb + 1) - 1

/-- A kid index (clamped). -/
def sr2fthIdx (n i : ℕ) : Fin (n + 1) := ⟨min i n, by omega⟩

theorem sr2fth_idx_val {n i : ℕ} (h : i ≤ n) : (sr2fthIdx n i).val = i := by
  simp [sr2fthIdx, h]

/-- The root route tree. -/
def sr2fthRootRT (Pp : ℕ → Sr2fthPair) (np Kb : ℕ) : Sr2fpDL (Sr2frLeaf (sr2fthNK np Kb + 1)) :=
  sr2fthPopT (fun p => sr2fthPairT (Pp p)
    (fun a0 a1 => .leaf (sr2fthIdx _ (p * (Kb * Kb + 1) + (a0 * Kb + a1)),
      [sr2fthOv 0, sr2fthOv 1, sr2fthOv 2], false))
    (.leaf (sr2fthIdx _ (p * (Kb * Kb + 1) + Kb * Kb), [sr2fthOv 0, sr2fthOs 1 2], false)))
    0 (np - 1)

theorem sr2fth_divmod {B p r : ℕ} (hr : r < B) : (p * B + r) / B = p ∧ (p * B + r) % B = r := by
  have hB : 0 < B := by omega
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hr, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem sr2fth_rootKid_leaf (Pp : ℕ → Sr2fthPair) (Kb p : ℕ) :
    sr2fthRootKid Pp Kb (p * (Kb * Kb + 1) + Kb * Kb) = .direct (sr2fthRootLeaf (Pp p)) := by
  obtain ⟨h1, h2⟩ := sr2fth_divmod (B := Kb * Kb + 1) (p := p) (r := Kb * Kb) (by omega)
  unfold sr2fthRootKid; rw [h2, h1, if_pos rfl]

theorem sr2fth_rootKid_V (Pp : ℕ → Sr2fthPair) {Kb p : ℕ} {a : Fin 2 → ℕ}
    (ha : Sr2fthComb (Pp p) a) (h0 : a 0 < Kb) (h1 : a 1 < Kb) :
    sr2fthRootKid Pp Kb (p * (Kb * Kb + 1) + (a 0 * Kb + a 1)) = sr2fthVTree (Pp p) a := by
  obtain ⟨e0, e1, e2⟩ := sr2fth_comb_code (n0 := Kb) (n1 := Kb) h0 h1
  obtain ⟨d1, d2⟩ := sr2fth_divmod (B := Kb * Kb + 1) (p := p) (r := a 0 * Kb + a 1) (by omega)
  have ha' : (![a 0, a 1] : Fin 2 → ℕ) = a := by funext j; fin_cases j <;> rfl
  unfold sr2fthRootKid
  rw [d2, d1, if_neg (by omega), e0, e1, ha', if_pos ha]

/-! ## Root route soundness -/

section
variable {f : Fin 6} {grouped : Bool} {a0 a1 : Sr2HighAnchor} {Pp : ℕ → Sr2fthPair} {np : ℕ}

theorem sr2fth_rootRT_eval (H : Sr2fthRootFam f grouped a0 a1 Pp np) {Kb p : ℕ} (hp : p < np)
    (N e σ0 σ1 : ℕ) (hx0 : (Pp p).x0 ≤ srExchRate N e) (hx1 : srExchRate N e ≤ (Pp p).x1) :
    sr2frRoute (sr2fthRootRT Pp np Kb).homT (max 1 (Nat.log2 N)) p [e] [σ0, σ1] =
      if (Pp p).lam (srExchRate N e) 0 * (Pp p).e 0 + (Pp p).lam (srExchRate N e) 1 * (Pp p).e 1 <
          srExchRate N σ0 + srExchRate N σ1 then
        (sr2fthIdx _ (p * (Kb * Kb + 1) + Kb * Kb), [e, σ0 + σ1], false)
      else (sr2fthIdx _ (p * (Kb * Kb + 1) +
          (sr2fthSel (Pp p) (srExchRate N e) (srExchRate N σ0) (srExchRate N σ1) 0 * Kb +
            sr2fthSel (Pp p) (srExchRate N e) (srExchRate N σ0) (srExchRate N σ1) 1)),
        [e, σ0, σ1], false) := by
  have hO := sr2fth_os_eval (max 1 (Nat.log2 N)) [e] [σ0, σ1] 1 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hO
  rw [sr2fr_route_eq, sr2fth_route_rates, sr2fthRootRT,
    sr2fth_popT_eval _ _ p (np - 1) 0 (by omega) (by omega),
    sr2fth_pairT_eval (H.pair p hp) (x := srExchRate N e) (s0 := srExchRate N σ0)
      (s1 := srExchRate N σ1) rfl rfl rfl hx0 hx1]
  split_ifs <;> simp [Sr2fpDL.eval, sr2fth_ov_eval, hO]

theorem sr2fth_root_routeOK (H : Sr2fthRootFam f grouped a0 a1 Pp np) {Kb : ℕ}
    (hK : ∀ p < np, ∀ j, (Pp p).nr j ≤ Kb + 1) :
    Sr2RouteOK (sr2fsFamSpec f) (sr2fthRootL grouped a0 a1 Pp np)
      (sr2fthRootB grouped a0 a1 Pp np)
      (fun i : Fin (sr2fthNK np Kb + 1) => (sr2fthRootKid Pp Kb i.val).spec)
      (sr2frRoute (sr2fthRootRT Pp np Kb).homT) := by
  intro N es σs p hdom hp hσ hR hG
  obtain ⟨x', hx', hin⟩ := id hdom
  obtain ⟨e, rfl⟩ : ∃ e, es = [e] := by
    match es, hx' with
    | [e], _ => exact ⟨e, rfl⟩
  obtain ⟨σ0, σ1, rfl⟩ : ∃ a b, σs = [a, b] := by
    match σs, hσ with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hx'
  subst hx'
  obtain ⟨hx0, hx1⟩ := sr2fth_root_x (H := H) p hin
  have hnp : p * (Kb * Kb + 1) + Kb * Kb ≤ sr2fthNK np Kb := by
    have : (p + 1) * (Kb * Kb + 1) ≤ np * (Kb * Kb + 1) := Nat.mul_le_mul_right _ hp
    unfold sr2fthNK; rw [Nat.add_mul] at this; omega
  rw [sr2fth_rootRT_eval H hp N e σ0 σ1 hx0 hx1]
  split_ifs with hg
  · dsimp only
    rw [sr2fth_idx_val hnp, sr2fth_rootKid_leaf]
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sr2fth_root_routeLeaf H hp N e σ0 σ1 hdom hR hG hg.le
    exact ⟨h1, h2, h3.le, h4, _, h5, h6, Or.inl h3⟩
  · push Not at hg
    obtain ⟨hc, h1, h2, h3, h4, h5, h6⟩ := sr2fth_root_routeV H hp N e σ0 σ1 hdom hR hg
    set a := sr2fthSel (Pp p) (srExchRate N e) (srExchRate N σ0) (srExchRate N σ1) with ha
    have hk0 : a 0 < Kb := by have := hc 0; have := hK p hp 0; omega
    have hk1 : a 1 < Kb := by have := hc 1; have := hK p hp 1; omega
    have hidx : p * (Kb * Kb + 1) + (a 0 * Kb + a 1) ≤ sr2fthNK np Kb := by
      obtain ⟨-, -, e2⟩ := sr2fth_comb_code (n0 := Kb) (n1 := Kb) hk0 hk1
      omega
    dsimp only
    rw [sr2fth_idx_val hidx, sr2fth_rootKid_V Pp hc hk0 hk1]
    exact ⟨h1, h2, h3.le, h4, _, h5, h6, Or.inl h3⟩

end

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
# Shared-rows 2.8532298: generic RAM evaluation of node exponents (`ModSr2FamTreeSpec`)

Each of the seven exponents `R, A, B, X, G, w, d` of a node family is given by a decision tree
over `xs` (variable `i ↦ xs.getD i 0`) whose leaves are ratios `p/q` of integer polynomials
(`Sr2fsTrees`, `Sr2fsOK`). The RAM homogenizes them: at `xs = es / Lm` (`Lm = max 1 (log₂ N)`)
the leaf `p/q` equals `Pn(Lm, es) / Qn(Lm, es)` with integer polynomials
`Pn = homog p · Lm^deg q`, `Qn = homog q · Lm^deg p`, and `⌊log₂N · Pn/Qn⌋` is computed by the
division routine `srDivNat` (O(quotient) steps, polylog).

Main result: `sr2fs_specImpl F h : Sr2SpecImpl S m`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Specification -/

/-- A ratio leaf `p / q` (polynomials in `xs`). -/
abbrev Sr2fsRat := Sr2fpPoly × Sr2fpPoly

/-- Decision trees of the seven exponents. -/
structure Sr2fsTrees where
  R : Sr2fpDL Sr2fsRat
  A : Sr2fpDL Sr2fsRat
  B : Sr2fpDL Sr2fsRat
  X : Sr2fpDL Sr2fsRat
  G : Sr2fpDL Sr2fsRat
  w : Sr2fpDL Sr2fsRat
  d : Sr2fpDL Sr2fsRat

/-- The seven trees in the order of `sr2stSpecExps`. -/
def Sr2fsTrees.list (F : Sr2fsTrees) : List (Sr2fpDL Sr2fsRat) := [F.R, F.A, F.B, F.X, F.G, F.w, F.d]

/-- Variables of a spec tree: `i ↦ xs.getD i 0`. -/
def sr2fsRho (xs : List ℚ) : ℕ → ℚ := fun i => xs.getD i 0

/-- Value `p(xs) / q(xs)` of the selected leaf. -/
def sr2fsVal (T : Sr2fpDL Sr2fsRat) (xs : List ℚ) : ℚ :=
  (T.eval (sr2fsRho xs) 0).1.eval (sr2fsRho xs) / (T.eval (sr2fsRho xs) 0).2.eval (sr2fsRho xs)

/-- Denominator `q(xs)` of the selected leaf. -/
def sr2fsDen (T : Sr2fpDL Sr2fsRat) (xs : List ℚ) : ℚ :=
  (T.eval (sr2fsRho xs) 0).2.eval (sr2fsRho xs)

/-- The trees describe the spec on its domain. -/
structure Sr2fsOK (S : Sr2NodeSpec) (m : ℕ) (F : Sr2fsTrees) : Prop where
  bound : ∃ c : ℕ, ∀ xs, S.dom xs → ∀ x ∈ xs, x ≤ c
  pos : ∀ xs, S.dom xs → xs.length = m →
    0 < sr2fsDen F.R xs ∧ 0 < sr2fsDen F.A xs ∧ 0 < sr2fsDen F.B xs ∧ 0 < sr2fsDen F.X xs ∧
      0 < sr2fsDen F.G xs ∧ 0 < sr2fsDen F.w xs ∧ 0 < sr2fsDen F.d xs
  eq : ∀ xs, S.dom xs → xs.length = m →
    (S.st xs).R = sr2fsVal F.R xs ∧ (S.st xs).A = sr2fsVal F.A xs ∧
      (S.st xs).B = sr2fsVal F.B xs ∧ (S.st xs).X = sr2fsVal F.X xs ∧
      (S.st xs).G = sr2fsVal F.G xs ∧ S.w xs = sr2fsVal F.w xs ∧ S.d xs = sr2fsVal F.d xs

/-- `Sr2DomBd` gives the natural bound needed by `Sr2fsOK.bound`. -/
theorem sr2fs_bound_of_domBd {S : Sr2NodeSpec} (h : Sr2DomBd S) :
    ∃ c : ℕ, ∀ xs, S.dom xs → ∀ x ∈ xs, x ≤ c := by
  obtain ⟨B, hB⟩ := h
  exact ⟨⌈B⌉₊, fun xs hxs x hx => le_trans (hB xs hxs x hx) (Nat.le_ceil B)⟩


/-! ## 2. Homogenized trees -/

/-- Homogenized leaf: `(homog p · L^deg q, homog q · L^deg p)`. -/
def sr2fsHom (a : Sr2fsRat) : Sr2fpPoly × Sr2fpPoly :=
  (.mul a.1.homog (Sr2fpPoly.lpow a.2.deg), .mul a.2.homog (Sr2fpPoly.lpow a.1.deg))

/-- The compiled (homogenized) tree. -/
def sr2fsCT (T : Sr2fpDL Sr2fsRat) : Sr2fpDL (Sr2fpPoly × Sr2fpPoly) := T.homT.map sr2fsHom

/-- RAM variables: `0 ↦ Lm`, `i + 1 ↦ es.getD i 0`. -/
def sr2fsEnv (Lm : ℕ) (es : List ℕ) : ℕ → ℤ :=
  Sr2fpPoly.henv (Lm : ℤ) fun i => ((es.getD i 0 : ℕ) : ℤ)

/-- The computed exponent of a compiled tree: `L0 · Pn⁺ / Qn`. -/
def sr2fsOut (L0 Lm : ℕ) (es : List ℕ) (T : Sr2fpDL (Sr2fpPoly × Sr2fpPoly)) : ℕ :=
  L0 * ((T.eval (sr2fsEnv Lm es) 0).1.eval (sr2fsEnv Lm es)).toNat /
    ((T.eval (sr2fsEnv Lm es) 0).2.eval (sr2fsEnv Lm es)).toNat

theorem sr2fs_env_cast {Lm : ℕ} (hLm : 1 ≤ Lm) (es : List ℕ) :
    (fun i => ((sr2fsEnv Lm es i : ℤ) : ℚ)) =
      Sr2fpPoly.henv (Lm : ℚ) fun i => (Lm : ℚ) * sr2fsRho (es.map (fun e : ℕ => (e : ℚ) / Lm)) i := by
  funext i
  have hL : (Lm : ℚ) ≠ 0 := by positivity
  cases i with
  | zero => simp [sr2fsEnv, Sr2fpPoly.henv]
  | succ i =>
    simp only [sr2fsEnv, Sr2fpPoly.henv, sr2fsRho, Int.cast_natCast]
    have h := List.getD_map (l := es) (n := i) (d := 0) (fun e : ℕ => (e : ℚ) / Lm)
    simp only [Nat.cast_zero, zero_div] at h
    rw [h]; field_simp

/-- **Semantics of a compiled tree**: at `xs = es / Lm`, its leaf is `Lm^D · (p(xs), q(xs))`. -/
theorem sr2fs_CT_eval {Lm : ℕ} (hLm : 1 ≤ Lm) (es : List ℕ) (T : Sr2fpDL Sr2fsRat) :
    let xs := es.map (fun e : ℕ => (e : ℚ) / Lm)
    let lf := T.eval (sr2fsRho xs) 0
    let a := (sr2fsCT T).eval (sr2fsEnv Lm es) 0
    ((a.1.eval (sr2fsEnv Lm es) : ℤ) : ℚ) = (Lm : ℚ) ^ (lf.1.deg + lf.2.deg) * lf.1.eval (sr2fsRho xs) ∧
    ((a.2.eval (sr2fsEnv Lm es) : ℤ) : ℚ) = (Lm : ℚ) ^ (lf.1.deg + lf.2.deg) * lf.2.eval (sr2fsRho xs) := by
  intro xs lf a
  have hL : (0 : ℚ) < Lm := by exact_mod_cast hLm
  have ha : a = sr2fsHom lf := by
    simp only [a, sr2fsCT, Sr2fpDL.eval_map]
    congr 1
    rw [← Sr2fpDL.eval_intCast, sr2fs_env_cast hLm, Sr2fpDL.eval_homT hL]
  rw [ha]
  simp only [sr2fsHom]
  rw [← Sr2fpPoly.eval_intCast, ← Sr2fpPoly.eval_intCast, sr2fs_env_cast hLm]
  simp only [Sr2fpPoly.eval, sr2fp_homog_eval, Sr2fpPoly.eval_lpow, pow_add]
  constructor <;> ring

/-- `srDyadicExpExact L (P/Q) = L · P⁺ / Q` for `Q > 0`. -/
theorem sr2fs_dyadic_ratio (L : ℕ) (P Q : ℤ) (hQ : 0 < Q) :
    srDyadicExpExact L ((P : ℚ) / Q) = L * P.toNat / Q.toNat := by
  unfold srDyadicExpExact
  set r : ℚ := (P : ℚ) / Q
  rcases lt_or_ge P 0 with hP | hP
  · have hr : r < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hP) (by exact_mod_cast hQ)
    have hn : r.num < 0 := Rat.num_neg.mpr hr
    rw [Int.toNat_of_nonpos hn.le, Int.toNat_of_nonpos hP.le]; simp
  · have hr : 0 ≤ r := div_nonneg (by exact_mod_cast hP) (by exact_mod_cast hQ.le)
    have hn : 0 ≤ r.num := Rat.num_nonneg.mpr hr
    rw [← Nat.floor_div_eq_div (K := ℚ), ← Nat.floor_div_eq_div (K := ℚ)]
    congr 1
    have h1 : ((r.num.toNat : ℕ) : ℚ) = (r.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hn
    have h2 : ((P.toNat : ℕ) : ℚ) = (P : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hP
    have h3 : ((Q.toNat : ℕ) : ℚ) = (Q : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hQ.le
    push_cast
    rw [h1, h2, h3, mul_div_assoc, mul_div_assoc, Rat.num_div_den]

/-! ## 3. The program

Locals: `0 = N`, `1 = OUT`, `2 + i = es[i]` (`i < m`); with `b = m + 2`: `b = log₂ N`,
`b + 1 = Lm`, `b + 2 = Pn`, `b + 3 = Qn`, `b + 4 = quotient`. Procedures: `0` body,
`1 = srLog2Body`, `2 = srDivNatBody`. -/

/-- Variable `0 ↦ Lm`, `i + 1 ↦ es[i]` (`0` beyond `m`). -/
def sr2fsRhoE (m : ℕ) : ℕ → Expr
  | 0 => v (m + 3)
  | i + 1 => if i < m then v (2 + i) else k 0

/-- A leaf for exponent `j`: compute `Pn, Qn`, store `log₂N · Pn⁺ / Qn` at `OUT + j`. -/
def sr2fsLeafStmt (m j : ℕ) (a : Sr2fpPoly × Sr2fpPoly) : Stmt :=
  .set (m + 4) (a.1.toExpr (sr2fsRhoE m)) ;; (.set (m + 5) (a.2.toExpr (sr2fsRhoE m)) ;;
    .ite (v (m + 4) <' k 0) (.store (v 1 +' k j) (k 0))
      (.call 2 [v (m + 2) *' v (m + 4), v (m + 5)] (m + 6) ;; .store (v 1 +' k j) (v (m + 6))))

/-- The exponents from `j` on. -/
def sr2fsFields (m : ℕ) : ℕ → List (Sr2fpDL (Sr2fpPoly × Sr2fpPoly)) → Stmt
  | _, [] => .skip
  | j, t :: ts => t.compile (sr2fsRhoE m) (k 0) (sr2fsLeafStmt m j) ;; sr2fsFields m (j + 1) ts

/-- The body: `log₂ N`, `Lm`, then the exponents. -/
def sr2fsBody (m : ℕ) (Ts : List (Sr2fpDL (Sr2fpPoly × Sr2fpPoly))) : Stmt :=
  .ite (v 0 <' k 2) (.set (m + 2) (k 0)) (.call 1 [v 0] (m + 2)) ;;
    (.ite (v (m + 2) <' k 1) (.set (m + 3) (k 1)) (.set (m + 3) (v (m + 2))) ;;
      sr2fsFields m 0 Ts)

/-- The fixed locals. -/
def Sr2fsInv (m N OUT L0 Lm : ℕ) (es : List ℕ) (loc : ℕ → ℤ) : Prop :=
  loc 0 = N ∧ loc 1 = OUT ∧ (∀ i < m, loc (2 + i) = ((es.getD i 0 : ℕ) : ℤ)) ∧
    loc (m + 2) = L0 ∧ loc (m + 3) = Lm

theorem sr2fs_inv_update {m N OUT L0 Lm : ℕ} {es : List ℕ} {loc : ℕ → ℤ}
    (h : Sr2fsInv m N OUT L0 Lm es loc) {x : ℕ} (hx : m + 4 ≤ x) (z : ℤ) :
    Sr2fsInv m N OUT L0 Lm es (Function.update loc x z) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, fun i hi => ?_, ?_, ?_⟩ <;>
    simp only [Function.update_apply] <;> rw [if_neg (by omega)] <;> first | assumption | exact h2 i hi

theorem sr2fs_rho_gives {lim : Limits} {m N OUT L0 Lm : ℕ} {es : List ℕ} {loc μ : ℕ → ℤ}
    (h : Sr2fsInv m N OUT L0 Lm es loc) (hm : es.length = m) (hw : (0 : ℤ) ≤ lim.word) (i : ℕ) :
    SrGives lim ⟨loc, μ⟩ (sr2fsRhoE m i) (sr2fsEnv Lm es i) ∧ (sr2fsRhoE m i).cost ≤ 1 := by
  obtain ⟨-, -, h2, -, h4⟩ := h
  cases i with
  | zero => exact ⟨sr_gv_var h4, by simp [sr2fsRhoE, Expr.cost]⟩
  | succ i =>
    simp only [sr2fsRhoE, sr2fsEnv, Sr2fpPoly.henv]
    split_ifs with hi
    · exact ⟨sr_gv_var (h2 i hi), by simp [Expr.cost]⟩
    · rw [List.getD_eq_default _ _ (by omega)]
      exact ⟨sr_gv_const (by simpa using hw), by simp [Expr.cost]⟩

/-- Steps of one leaf. -/
def sr2fsLeafTime (S Dm : ℕ) : ℕ := 8 * S + 30 * Dm + 60

theorem sr2fs_leaf_ends {lim : Limits} {P : Program} {d : ℕ} {m N OUT L0 Lm j V Mc S : ℕ}
    {es : List ℕ} {loc μ1 : ℕ → ℤ} (a : Sr2fpPoly × Sr2fpPoly)
    (hP : P[2]? = some srDivNatBody) (hd : d < lim.depth)
    (hinv : Sr2fsInv m N OUT L0 Lm es loc) (hm : es.length = m)
    (hV : ∀ i, |sr2fsEnv Lm es i| ≤ V)
    (ha : a.1.cmax ≤ Mc ∧ a.2.cmax ≤ Mc ∧ a.1.size ≤ S ∧ a.2.size ≤ S)
    (hQ : 0 < a.2.eval (sr2fsEnv Lm es))
    (hw : (((L0 + 2) * ((V + 2) * (Mc + 1)) ^ S : ℕ) : ℤ) ≤ lim.word)
    (hsp : OUT + j < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Ends lim P d (sr2fsLeafStmt m j a) ⟨loc, μ1⟩ (sr2fsLeafTime S (L0 * ((V + 2) * (Mc + 1)) ^ S))
      fun σ' => Sr2fsInv m N OUT L0 Lm es σ'.loc ∧
        σ'.mem = Function.update μ1 (OUT + j)
          ((L0 * (a.1.eval (sr2fsEnv Lm es)).toNat / (a.2.eval (sr2fsEnv Lm es)).toNat : ℕ) : ℤ) := by
  obtain ⟨hc1, hc2, hs1, hs2⟩ := ha
  set W := (V + 2) * (Mc + 1)
  set env := sr2fsEnv Lm es
  have hW1 : 1 ≤ W ^ S := Nat.one_le_pow _ _ (by positivity)
  have hwS : ((W ^ S : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by nlinarith : W ^ S ≤ (L0 + 2) * W ^ S)) hw
  have hw0 : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hwS
  have hws1 : ((W ^ a.1.size : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by positivity) hs1) hwS
  have hws2 : ((W ^ a.2.size : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by positivity) hs2) hwS
  have hρ := fun i => sr2fs_rho_gives (μ := μ1) (lim := lim) hinv hm hw0 i
  obtain ⟨g1, b1⟩ := sr2fp_toExpr_gives (σ := ⟨loc, μ1⟩) (env := env) (V := V) (M := Mc) a.1
    (fun i _ => (hρ i).1) (fun i _ => hV i) hc1 hws1
  have c1 := sr2fp_toExpr_cost (ρ := sr2fsRhoE m) (c := 1) a.1 (fun i _ => (hρ i).2)
  have c2 := sr2fp_toExpr_cost (ρ := sr2fsRhoE m) (c := 1) a.2 (fun i _ => (hρ i).2)
  have c1' : (a.1.toExpr (sr2fsRhoE m)).cost ≤ 4 * S := by omega
  have c2' : (a.2.toExpr (sr2fsRhoE m)).cost ≤ 4 * S := by omega
  have b1' : |a.1.eval env| < ((W ^ S : ℕ) : ℤ) :=
    lt_of_lt_of_le b1 (by exact_mod_cast Nat.pow_le_pow_right (by positivity) hs1)
  set Pv := a.1.eval env
  set Qv := a.2.eval env
  have hTl : sr2fsLeafTime S (L0 * W ^ S) = 8 * S + 30 * (L0 * W ^ S) + 60 := rfl
  refine sr_setThen Pv ?_ g1 (by rw [hTl]; omega)
  set loc1 := Function.update loc (m + 4) Pv
  have hinv1 := sr2fs_inv_update hinv (le_refl _) Pv
  have hρ1 := fun i => sr2fs_rho_gives (μ := μ1) (lim := lim) hinv1 hm hw0 i
  obtain ⟨g2, b2⟩ := sr2fp_toExpr_gives (σ := ⟨loc1, μ1⟩) (env := env) (V := V) (M := Mc) a.2
    (fun i _ => (hρ1 i).1) (fun i _ => hV i) hc2 hws2
  have b2' : |Qv| < ((W ^ S : ℕ) : ℤ) :=
    lt_of_lt_of_le b2 (by exact_mod_cast Nat.pow_le_pow_right (by positivity) hs2)
  refine sr_setThen Qv ?_ g2 (by rw [hTl]; omega)
  set loc2 := Function.update loc1 (m + 5) Qv
  have hinv2 := sr2fs_inv_update hinv1 (by omega : m + 4 ≤ m + 5) Qv
  have hl4 : loc2 (m + 4) = Pv := by simp [loc2, loc1]
  have hl5 : loc2 (m + 5) = Qv := by simp [loc2]
  have hl1 : loc2 1 = OUT := hinv2.2.1
  have hl2 : loc2 (m + 2) = L0 := hinv2.2.2.2.1
  have haddr : SrGives lim ⟨loc2, μ1⟩ (v 1 +' k j) ((OUT + j : ℕ) : ℤ) :=
    sr_gv_addN (sr_gv_var hl1) (sr_gv_const (by omega)) (by push_cast; omega)
  have hk0 : SrGives lim ⟨loc2, μ1⟩ (k 0) 0 := sr_gv_const (by simpa using hw0)
  refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) ⟨trivial, hk0.1⟩ (by
    simp only [Cond.cost, Expr.cost, hTl]; omega)
  · have hneg : Pv < 0 := by simpa [Cond.Holds, Expr.val, hl4] using hc
    refine sr_store (OUT + j) 0 ⟨hinv2, ?_⟩ ⟨haddr, hk0, hsp⟩ (by
      simp only [Cond.cost, Expr.cost, hTl]; omega)
    rw [Int.toNat_of_nonpos hneg.le]; simp
  · have hnn : 0 ≤ Pv := by
      have : ¬ loc2 (m + 4) < 0 := by simpa [Cond.Holds, Expr.val] using hc
      rw [hl4] at this; omega
    have hPn : (Pv.toNat : ℤ) = Pv := Int.toNat_of_nonneg hnn
    have hQn : (Qv.toNat : ℤ) = Qv := Int.toNat_of_nonneg hQ.le
    have hPle : Pv.toNat ≤ W ^ S := by
      have : Pv < ((W ^ S : ℕ) : ℤ) := lt_of_le_of_lt (le_abs_self _) b1'
      omega
    have hQle : Qv.toNat ≤ W ^ S := by
      have : Qv < ((W ^ S : ℕ) : ℤ) := lt_of_le_of_lt (le_abs_self _) b2'
      omega
    have hprod : L0 * Pv.toNat ≤ L0 * W ^ S := Nat.mul_le_mul_left _ hPle
    have hsum : L0 * Pv.toNat + Qv.toNat + 1 ≤ (L0 + 2) * W ^ S := by nlinarith
    have hmul : SrGives lim ⟨loc2, μ1⟩ (v (m + 2) *' v (m + 4)) ((L0 * Pv.toNat : ℕ) : ℤ) :=
      sr_gv_mulN (sr_gv_var hl2) (sr_gv_var (by rw [hl4, hPn])) (le_trans (by exact_mod_cast
        (by omega : L0 * Pv.toNat ≤ (L0 + 2) * W ^ S)) hw)
    have hdiv := srDivNat_meets (lim := lim) (P := P) (d := d + 1) (μ := μ1)
      (a := L0 * Pv.toNat) (b := Qv.toNat) hP (by omega)
      (le_trans (by exact_mod_cast hsum) hw)
    have hqdiv : L0 * Pv.toNat / Qv.toNat ≤ L0 * W ^ S := le_trans (Nat.div_le_self _ _) hprod
    refine Ends.callThen hdiv (fun r μ' ⟨hμ', hr⟩ => ?_) ⟨?_, ?_⟩ hd ?_
    · subst μ'
      refine sr_store (OUT + j) r ⟨sr2fs_inv_update hinv2 (by omega) r, by rw [hr]⟩
        ⟨by simpa [Expr.val] using sr_gv_addN (lim := lim)
              (σ := ⟨Function.update loc2 (m + 6) r, μ1⟩) (a := OUT) (b := j)
              (sr_gv_var (by simp [Function.update_apply]; exact hl1)) (sr_gv_const (by omega))
              (by push_cast; omega),
          sr_gv_var (by simp), hsp⟩ ?_
      simp only [Expr.cost, srDivNatSteps, List.map, List.sum_cons, List.sum_nil, Cond.cost, hTl]
      omega
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact hmul.1
      · trivial
    · simp [Expr.val, Op.eval, hl2, hl4, hl5, hPn, hQn]
    · simp only [Expr.cost, srDivNatSteps, List.map, List.sum_cons, List.sum_nil, Cond.cost, hTl]
      have : 30 * (L0 * Pv.toNat / Qv.toNat) ≤ 30 * (L0 * W ^ S) := by omega
      have : (a.1.toExpr (sr2fsRhoE m)).cost + 1 + ((a.2.toExpr (sr2fsRhoE m)).cost + 1) ≤
          8 * S + 2 := by omega
      omega

/-! ## 4. All exponents -/

/-- Largest constant of compiled trees. -/
def sr2fsMc (Ts : List (Sr2fpDL (Sr2fpPoly × Sr2fpPoly))) : ℕ :=
  sr2frMaxL (Ts.map fun T => max T.gcmax (sr2frMaxL (T.leaves.map fun a => max a.1.cmax a.2.cmax)))

/-- Largest polynomial size of compiled trees. -/
def sr2fsS (Ts : List (Sr2fpDL (Sr2fpPoly × Sr2fpPoly))) : ℕ :=
  sr2frMaxL (Ts.map fun T => max T.gsize (sr2frMaxL (T.leaves.map fun a => max a.1.size a.2.size)))

/-- Largest population threshold of compiled trees. -/
def sr2fsPC (Ts : List (Sr2fpDL (Sr2fpPoly × Sr2fpPoly))) : ℕ := sr2frMaxL (Ts.map Sr2fpDL.pcmax)

/-- Largest test cost of compiled trees. -/
def sr2fsTC (Ts : List (Sr2fpDL (Sr2fpPoly × Sr2fpPoly))) : ℕ := sr2frMaxL (Ts.map Sr2fpDL.tcost)

theorem sr2fs_meas {Ts : List (Sr2fpDL (Sr2fpPoly × Sr2fpPoly))} {T : Sr2fpDL (Sr2fpPoly × Sr2fpPoly)}
    (hT : T ∈ Ts) :
    T.gcmax ≤ sr2fsMc Ts ∧ T.gsize ≤ sr2fsS Ts ∧ T.pcmax ≤ sr2fsPC Ts ∧ T.tcost ≤ sr2fsTC Ts ∧
      ∀ a ∈ T.leaves, a.1.cmax ≤ sr2fsMc Ts ∧ a.2.cmax ≤ sr2fsMc Ts ∧ a.1.size ≤ sr2fsS Ts ∧
        a.2.size ≤ sr2fsS Ts := by
  have hM := sr2fr_le_maxL (List.mem_map_of_mem (f := fun T : Sr2fpDL (Sr2fpPoly × Sr2fpPoly) =>
    max T.gcmax (sr2frMaxL (T.leaves.map fun a => max a.1.cmax a.2.cmax))) hT)
  have hS := sr2fr_le_maxL (List.mem_map_of_mem (f := fun T : Sr2fpDL (Sr2fpPoly × Sr2fpPoly) =>
    max T.gsize (sr2frMaxL (T.leaves.map fun a => max a.1.size a.2.size))) hT)
  refine ⟨le_trans (le_max_left _ _) hM, le_trans (le_max_left _ _) hS,
    sr2fr_le_maxL (List.mem_map_of_mem hT), sr2fr_le_maxL (List.mem_map_of_mem hT), fun a ha => ?_⟩
  have hM' : max a.1.cmax a.2.cmax ≤ sr2frMaxL (T.leaves.map fun a => max a.1.cmax a.2.cmax) :=
    sr2fr_le_maxL (List.mem_map_of_mem (f := fun a : Sr2fpPoly × Sr2fpPoly =>
      max a.1.cmax a.2.cmax) ha)
  have hS' : max a.1.size a.2.size ≤ sr2frMaxL (T.leaves.map fun a => max a.1.size a.2.size) :=
    sr2fr_le_maxL (List.mem_map_of_mem (f := fun a : Sr2fpPoly × Sr2fpPoly =>
      max a.1.size a.2.size) ha)
  simp only [sr2fsMc, sr2fsS] at hM hS ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem sr2fs_fields_ends {lim : Limits} {P : Program} {d : ℕ} {m N OUT L0 Lm V Mc S Tf : ℕ}
    {es : List ℕ} (Ts : List (Sr2fpDL (Sr2fpPoly × Sr2fpPoly)))
    (hP : P[2]? = some srDivNatBody) (hd : d < lim.depth) (hm : es.length = m)
    (hV : ∀ i, |sr2fsEnv Lm es i| ≤ V)
    (hT : ∀ T ∈ Ts, T.gcmax ≤ Mc ∧ T.gsize ≤ S ∧ (T.pcmax : ℤ) ≤ lim.word ∧
      (∀ a ∈ T.leaves, a.1.cmax ≤ Mc ∧ a.2.cmax ≤ Mc ∧ a.1.size ≤ S ∧ a.2.size ≤ S) ∧
      0 < (T.eval (sr2fsEnv Lm es) 0).2.eval (sr2fsEnv Lm es) ∧
      sr2fsLeafTime S (L0 * ((V + 2) * (Mc + 1)) ^ S) + T.tcost ≤ Tf)
    (hw : (((L0 + 2) * ((V + 2) * (Mc + 1)) ^ S : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    ∀ (j : ℕ) (loc μ1 : ℕ → ℤ), Sr2fsInv m N OUT L0 Lm es loc → OUT + j + Ts.length ≤ lim.space →
      Ends lim P d (sr2fsFields m j Ts) ⟨loc, μ1⟩ (Ts.length * Tf) fun σ' =>
        Seg σ'.mem (OUT + j) (Ts.map fun T => ((sr2fsOut L0 Lm es T : ℕ) : ℤ)) ∧
        ∀ a < OUT + j, σ'.mem a = μ1 a := by
  induction Ts with
  | nil => intro j loc μ1 _ _; exact Ends.skip ⟨by simp, fun _ _ => rfl⟩
  | cons T Ts ih =>
    intro j loc μ1 hinv hsp
    obtain ⟨hgc, hgs, hpc, hlv, hQ, hTf⟩ := hT T (by simp)
    simp only [List.length_cons] at hsp
    have hW1 : 1 ≤ ((V + 2) * (Mc + 1)) ^ S := Nat.one_le_pow _ _ (by positivity)
    have hwS : ((((V + 2) * (Mc + 1)) ^ S : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast (by nlinarith : ((V + 2) * (Mc + 1)) ^ S ≤
        (L0 + 2) * ((V + 2) * (Mc + 1)) ^ S)) hw
    have hw0 : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hwS
    set env := sr2fsEnv Lm es
    set a := T.eval env 0
    have hleaf := sr2fs_leaf_ends (lim := lim) (P := P) (d := d) (N := N) (j := j) (V := V)
      (Mc := Mc) (S := S) (μ1 := μ1) a hP hd hinv hm hV (hlv a (Sr2fpDL.eval_mem_leaves _ _ _))
      hQ hw (by omega) hsw
    have hc := sr2fp_compile_ends (P := P) (d := d) (σ := ⟨loc, μ1⟩) (ρ := sr2fsRhoE m)
      (pe := k 0) (env := env) (p := 0) (V := V) (M := Mc) (S := S)
      (lf := sr2fsLeafStmt m j)
      (Q := fun a σ' => Sr2fsInv m N OUT L0 Lm es σ'.loc ∧
        σ'.mem = Function.update μ1 (OUT + j)
          ((L0 * (a.1.eval env).toNat / (a.2.eval env).toNat : ℕ) : ℤ)) T
      (fun i _ => sr2fs_rho_gives hinv hm hw0 i) (fun i _ => hV i)
      (sr_gv_const (by simpa using hw0)) (by simp [Expr.cost]) hgc hgs hwS hpc hleaf
    simp only [sr2fsFields]
    refine sr_next (sr2fsLeafTime S (L0 * ((V + 2) * (Mc + 1)) ^ S) + T.tcost) hc
      (by rw [List.length_cons, Nat.add_mul Ts.length 1 Tf]; omega) ?_
    rintro ⟨loc', μ'⟩ ⟨hinv', hμ'⟩
    dsimp only at hinv' hμ'
    refine (ih (fun T' hT' => hT T' (by simp [hT'])) (j + 1) loc' μ' hinv' (by omega)).mono
      (by rw [List.length_cons, Nat.add_mul Ts.length 1 Tf]; omega) ?_
    rintro ⟨locf, μf⟩ ⟨hseg, hkeep⟩
    refine ⟨?_, fun x hx => by rw [hkeep x (by omega), hμ', Function.update_of_ne (by omega)]⟩
    rw [List.map_cons, seg_cons]
    refine ⟨?_, by simpa [Nat.add_assoc] using hseg⟩
    rw [hkeep (OUT + j) (by omega), hμ', Function.update_self]
    rfl

/-! ## 5. The spec implementation -/

/-- Per tree: the compiled denominator is positive and the computed word is the exponent. -/
theorem sr2fs_out_eq {Lm : ℕ} (hLm : 1 ≤ Lm) (L0 : ℕ) (es : List ℕ) (T : Sr2fpDL Sr2fsRat)
    (hq : 0 < sr2fsDen T (es.map (fun e : ℕ => (e : ℚ) / Lm))) :
    0 < ((sr2fsCT T).eval (sr2fsEnv Lm es) 0).2.eval (sr2fsEnv Lm es) ∧
    srDyadicExpExact L0 (sr2fsVal T (es.map (fun e : ℕ => (e : ℚ) / Lm))) =
      sr2fsOut L0 Lm es (sr2fsCT T) := by
  obtain ⟨h1, h2⟩ := sr2fs_CT_eval hLm es T
  set xs := es.map (fun e : ℕ => (e : ℚ) / Lm)
  set lf := T.eval (sr2fsRho xs) 0
  set Pv := ((sr2fsCT T).eval (sr2fsEnv Lm es) 0).1.eval (sr2fsEnv Lm es)
  set Qv := ((sr2fsCT T).eval (sr2fsEnv Lm es) 0).2.eval (sr2fsEnv Lm es)
  have hL : (0 : ℚ) < Lm := by exact_mod_cast hLm
  have hpow : (0 : ℚ) < (Lm : ℚ) ^ (lf.1.deg + lf.2.deg) := pow_pos hL _
  have hq' : 0 < lf.2.eval (sr2fsRho xs) := hq
  have hQ : 0 < Qv := by
    have : (0 : ℚ) < (Qv : ℚ) := by rw [h2]; positivity
    exact_mod_cast this
  refine ⟨hQ, ?_⟩
  have hval : sr2fsVal T xs = (Pv : ℚ) / (Qv : ℚ) := by
    rw [h1, h2]
    simp only [sr2fsVal]
    rw [mul_div_mul_left _ _ hpow.ne']
  rw [hval, sr2fs_dyadic_ratio L0 Pv Qv hQ]
  rfl

/-- Word need of the spec program at `N`. -/
def sr2fsWord (c Mc S PC N : ℕ) : ℕ :=
  (Nat.log2 N + 2) * (((c + 1) * max 1 (Nat.log2 N) + 2) * (Mc + 1)) ^ S + 2 * N + PC + 10

/-- Need of the spec program: params `[N]`. -/
def sr2fsNeed (c Mc S PC : ℕ) : List ℕ → Need := fun ps => ⟨sr2fsWord c Mc S PC (ps.getD 0 0), 7, 1⟩

theorem sr2fs_need_poly (c Mc S PC : ℕ) : PolyNeedN (sr2fsNeed c Mc S PC) := by
  refine sr2fr_polyNeedN (2 * ((c + 3) * (Mc + 1)) ^ S + PC + 12) (S + 1) fun ps => ?_
  have h0 := sr2fr_getD_le_prod ps 0
  set N := ps.getD 0 0
  set Pr := (ps.map (· + 1)).prod
  have hLN : Nat.log2 N ≤ N := Nat.log2_le_self N
  have hLm : max 1 (Nat.log2 N) ≤ N + 1 := by omega
  have hW : ((c + 1) * max 1 (Nat.log2 N) + 2) * (Mc + 1) ≤ (c + 3) * (Mc + 1) * Pr := by
    have : (c + 1) * max 1 (Nat.log2 N) + 2 ≤ (c + 3) * Pr := by nlinarith
    calc ((c + 1) * max 1 (Nat.log2 N) + 2) * (Mc + 1) ≤ ((c + 3) * Pr) * (Mc + 1) :=
          Nat.mul_le_mul_right _ this
      _ = (c + 3) * (Mc + 1) * Pr := by ring
  have hWS : (((c + 1) * max 1 (Nat.log2 N) + 2) * (Mc + 1)) ^ S ≤
      ((c + 3) * (Mc + 1)) ^ S * Pr ^ S := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hW _
  have hP1 : 1 ≤ Pr := by omega
  have hPS : 1 ≤ Pr ^ S := Nat.one_le_pow _ _ hP1
  have hPS1 : Pr ^ (S + 1) = Pr ^ S * Pr := pow_succ _ _
  simp only [sr2fsNeed, sr2fsWord]
  refine ⟨?_, by omega, by omega⟩
  rw [hPS1]
  generalize (((c + 1) * max 1 (Nat.log2 N) + 2) * (Mc + 1)) ^ S = Z at hWS ⊢
  generalize ((c + 3) * (Mc + 1)) ^ S = B at hWS ⊢
  generalize Pr ^ S = Y at hWS hPS ⊢
  have : Nat.log2 N + 2 ≤ 2 * Pr := by omega
  have h1 : (Nat.log2 N + 2) * Z ≤ (2 * Pr) * (B * Y) := Nat.mul_le_mul this hWS
  have hYP : 1 ≤ Y * Pr := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have h2 : N ≤ Y * Pr := le_trans (by omega : N ≤ Pr) (Nat.le_mul_of_pos_left Pr (by omega))
  have h3 : PC + 10 ≤ (PC + 10) * (Y * Pr) := Nat.le_mul_of_pos_right _ (by omega)
  have e : (2 * B + PC + 12) * (Y * Pr) =
      2 * Pr * (B * Y) + 2 * (Y * Pr) + (PC + 10) * (Y * Pr) := by ring
  rw [e]; linarith

/-- Time constant of the spec program. -/
def sr2fsC (c Mc S TC : ℕ) : ℕ := 78 + 7 * (8 * S + 60 + TC) + 210 * ((c + 3) * (Mc + 1)) ^ S

theorem sr2fs_time_le (c Mc S TC LN X : ℕ) (hX : LN + 2 ≤ X) :
    48 + 30 * LN + 7 * (sr2fsLeafTime S (LN * (((c + 1) * max 1 LN + 2) * (Mc + 1)) ^ S) + TC) ≤
      sr2fsC c Mc S TC * X ^ (S + 1) := by
  have hW : ((c + 1) * max 1 LN + 2) * (Mc + 1) ≤ (c + 3) * (Mc + 1) * X := by
    have : (c + 1) * max 1 LN + 2 ≤ (c + 3) * X := by
      have : max 1 LN ≤ X := by omega
      nlinarith
    calc ((c + 1) * max 1 LN + 2) * (Mc + 1) ≤ ((c + 3) * X) * (Mc + 1) :=
          Nat.mul_le_mul_right _ this
      _ = (c + 3) * (Mc + 1) * X := by ring
  have hWS : (((c + 1) * max 1 LN + 2) * (Mc + 1)) ^ S ≤ ((c + 3) * (Mc + 1)) ^ S * X ^ S := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hW _
  have hXS : 1 ≤ X ^ S := Nat.one_le_pow _ _ (by omega)
  have hX1 : X ^ (S + 1) = X ^ S * X := pow_succ _ _
  simp only [sr2fsLeafTime, sr2fsC]
  rw [hX1]
  generalize (((c + 1) * max 1 LN + 2) * (Mc + 1)) ^ S = Z at hWS ⊢
  generalize ((c + 3) * (Mc + 1)) ^ S = B at hWS ⊢
  generalize X ^ S = Y at hWS hXS ⊢
  have h1 : LN * Z ≤ X * (B * Y) := Nat.mul_le_mul (by omega) hWS
  have h2 : X ≤ Y * X := by nlinarith
  nlinarith

/-- **Generic `Sr2SpecImpl`**: a node family whose seven exponents are given by decision trees of
polynomial ratios on its (bounded) domain is RAM-evaluable. -/
theorem sr2fs_specImpl {S : Sr2NodeSpec} {m : ℕ} (F : Sr2fsTrees) (h : Sr2fsOK S m F) :
    Sr2SpecImpl S m := by
  obtain ⟨c, hc⟩ := h.bound
  set Ts := F.list.map sr2fsCT with hTs
  refine ⟨[sr2fsBody m Ts, srLog2Body, srDivNatBody], 0,
    sr2fsC c (sr2fsMc Ts) (sr2fsS Ts) (sr2fsTC Ts), sr2fsS Ts + 1,
    sr2fsNeed c (sr2fsMc Ts) (sr2fsS Ts) (sr2fsPC Ts), sr2fs_need_poly _ _ _ _, ?_⟩
  intro R lim dp N es OUT μ hm hdom hok
  obtain ⟨hw, hcells, hsw, hdep⟩ := hok
  simp only [sr2fsNeed, List.getD_cons_zero] at hw hcells hdep
  set Mc := sr2fsMc Ts with hMcd
  set Sz := sr2fsS Ts with hSzd
  set PC := sr2fsPC Ts with hPCd
  set TC := sr2fsTC Ts with hTCd
  set LN := Nat.log2 N with hLNdef
  set Lm := max 1 LN with hLmdef
  have hLm : 1 ≤ Lm := le_max_left _ _
  set V := (c + 1) * Lm with hVd
  have hxs : es.map (srExchRate N) = es.map (fun e : ℕ => (e : ℚ) / Lm) := by
    apply List.map_congr_left; intro e _; simp [srExchRate, Lm, LN, Nat.cast_max]
  set xs := es.map (fun e : ℕ => (e : ℚ) / Lm) with hxsdef
  have hdom' : S.dom xs := hxs ▸ hdom
  have hlen : xs.length = m := by simp [xs, hm]
  have hes : ∀ i, es.getD i 0 ≤ c * Lm := by
    intro i
    by_cases hi : i < es.length
    · rw [List.getD_eq_getElem _ _ hi]
      have hx := hc xs hdom' ((es[i] : ℚ) / Lm) (List.mem_map.2 ⟨es[i], List.getElem_mem hi, rfl⟩)
      have hL : (0 : ℚ) < Lm := by exact_mod_cast hLm
      rw [div_le_iff₀ hL] at hx
      exact_mod_cast hx
    · rw [List.getD_eq_default _ _ (by omega)]; omega
  have hV : ∀ i, |sr2fsEnv Lm es i| ≤ V := by
    intro i
    cases i with
    | zero =>
      simp only [sr2fsEnv, Sr2fpPoly.henv, Nat.abs_cast]
      exact_mod_cast (by nlinarith : Lm ≤ (c + 1) * Lm)
    | succ i =>
      simp only [sr2fsEnv, Sr2fpPoly.henv, Nat.abs_cast]
      have := hes i
      exact_mod_cast (by nlinarith : es.getD i 0 ≤ (c + 1) * Lm)
  have hpos := h.pos xs hdom' hlen
  have heq := h.eq xs hdom' hlen
  have hden : ∀ T ∈ F.list, 0 < sr2fsDen T xs := by
    intro T hT
    simp only [Sr2fsTrees.list, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [hpos]
  have hout := fun T (hT : T ∈ F.list) => sr2fs_out_eq hLm LN es T (hden T hT)
  -- the exponents
  have hexps : sr2stSpecExps S N es = Ts.map fun T => ((sr2fsOut LN Lm es T : ℕ) : ℤ) := by
    have hu : sr2stSpecExps S N es = [(S.st xs).R, (S.st xs).A, (S.st xs).B, (S.st xs).X,
        (S.st xs).G, S.w xs, S.d xs].map fun r => ((srDyadicExpExact (Nat.log2 N) r : ℕ) : ℤ) := by
      unfold sr2stSpecExps; rw [hxs]
    obtain ⟨eR, eA, eB, eX, eG, ew, ed⟩ := heq
    rw [hu, eR, eA, eB, eX, eG, ew, ed, hTs, List.map_map]
    simp only [Sr2fsTrees.list, List.map_cons, List.map_nil, Function.comp_apply]
    rw [(hout F.R (by simp [Sr2fsTrees.list])).2, (hout F.A (by simp [Sr2fsTrees.list])).2,
      (hout F.B (by simp [Sr2fsTrees.list])).2, (hout F.X (by simp [Sr2fsTrees.list])).2,
      (hout F.G (by simp [Sr2fsTrees.list])).2, (hout F.w (by simp [Sr2fsTrees.list])).2,
      (hout F.d (by simp [Sr2fsTrees.list])).2]
  -- word facts
  set W := (V + 2) * (Mc + 1) with hWd
  have hwW : (((LN + 2) * W ^ Sz : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by simp only [sr2fsWord, W, V, Lm, LN]; omega)) hw
  have hw2N : ((2 * N + 2 : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by simp only [sr2fsWord]; omega)) hw
  have hwPC : (PC : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by simp only [sr2fsWord]; omega)) hw
  have hw10 : (10 : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by simp only [sr2fsWord]; omega)) hw
  clear hw
  set Tf := sr2fsLeafTime Sz (LN * W ^ Sz) + TC with hTfd
  have hTf : ∀ T ∈ Ts, T.gcmax ≤ Mc ∧ T.gsize ≤ Sz ∧ (T.pcmax : ℤ) ≤ lim.word ∧
      (∀ a ∈ T.leaves, a.1.cmax ≤ Mc ∧ a.2.cmax ≤ Mc ∧ a.1.size ≤ Sz ∧ a.2.size ≤ Sz) ∧
      0 < (T.eval (sr2fsEnv Lm es) 0).2.eval (sr2fsEnv Lm es) ∧
      sr2fsLeafTime Sz (LN * W ^ Sz) + T.tcost ≤ Tf := by
    intro T hT
    have hTCdef : TC = sr2fsTC Ts := rfl
    obtain ⟨h1, h2, h3, h4, h5⟩ := sr2fs_meas hT
    obtain ⟨T0, hT0, rfl⟩ := List.mem_map.1 hT
    exact ⟨h1, h2, le_trans (by exact_mod_cast h3) hwPC, h5, (hout T0 hT0).1, by omega⟩
  have hP1 : ([sr2fsBody m Ts, srLog2Body, srDivNatBody] ++ R)[1]? = some srLog2Body := by simp
  have hP2 : ([sr2fsBody m Ts, srLog2Body, srDivNatBody] ++ R)[2]? = some srDivNatBody := by simp
  have hd : dp < lim.depth := by omega
  have hTslen : Ts.length = 7 := by simp [Ts, Sr2fsTrees.list]
  -- after `log₂ N` is in local `m + 2`
  have hrest : ∀ loc : ℕ → ℤ, loc 0 = N → loc 1 = OUT → (∀ i < m, loc (2 + i) = es.getD i 0) →
      loc (m + 2) = LN →
      Ends lim ([sr2fsBody m Ts, srLog2Body, srDivNatBody] ++ R) dp
        (.ite (v (m + 2) <' k 1) (.set (m + 3) (k 1)) (.set (m + 3) (v (m + 2))) ;;
          sr2fsFields m 0 Ts) ⟨loc, μ⟩ (6 + 7 * Tf)
        fun σ' => Seg σ'.mem OUT (sr2stSpecExps S N es) ∧ ∀ a < OUT, σ'.mem a = μ a := by
    intro loc h0 h1 h2 h3
    have hfin : ∀ loc', Sr2fsInv m N OUT LN Lm es loc' →
        Ends lim ([sr2fsBody m Ts, srLog2Body, srDivNatBody] ++ R) dp (sr2fsFields m 0 Ts)
          ⟨loc', μ⟩ (7 * Tf)
          fun σ' => Seg σ'.mem OUT (sr2stSpecExps S N es) ∧ ∀ a < OUT, σ'.mem a = μ a := by
      intro loc' hinv
      have := sr2fs_fields_ends (Tf := Tf) Ts hP2 hd hm hV hTf
        (by simpa only [W] using hwW) hsw 0 loc' μ hinv (by rw [hTslen]; omega)
      rw [hTslen] at this
      refine this.mono le_rfl ?_
      rintro ⟨locf, μf⟩ ⟨hseg, hkeep⟩
      exact ⟨by rw [hexps]; simpa using hseg, fun a ha => hkeep a (by omega)⟩
    have hk1 : SrGives lim ⟨loc, μ⟩ (k 1) 1 := sr_gv_const (by omega)
    refine Ends.iteThen (fun hcnd => ?_) (fun hcnd => ?_) ⟨trivial, hk1.1⟩
      (by simp only [Cond.cost, Expr.cost]; omega)
    · have hL0 : LN = 0 := by
        have : (LN : ℤ) < 1 := by simpa [Cond.Holds, Expr.val, h3] using hcnd
        omega
      refine sr_setThen (1 : ℤ) ((hfin _ ⟨?_, ?_, ?_, ?_, ?_⟩).mono (by
        simp only [Cond.cost, Expr.cost]; omega) fun _ h => h) hk1 (by simp only [Cond.cost, Expr.cost]; omega)
      all_goals simp only [Function.update_apply]
      · (try rw [if_neg (by omega)]); exact h0
      · (try rw [if_neg (by omega)]); exact h1
      · intro i hi; (try rw [if_neg (by omega)]); exact h2 i hi
      · (try rw [if_neg (by omega)]); exact h3
      · (try rw [if_pos rfl]); simp [Lm, hL0]
    · have hL0 : ¬ LN < 1 := by
        have : ¬ (LN : ℤ) < 1 := by simpa [Cond.Holds, Expr.val, h3] using hcnd
        omega
      refine sr_setThen (LN : ℤ) ((hfin _ ⟨?_, ?_, ?_, ?_, ?_⟩).mono (by
        simp only [Cond.cost, Expr.cost]; omega) fun _ h => h) (sr_gv_var h3)
        (by simp only [Cond.cost, Expr.cost]; omega)
      all_goals simp only [Function.update_apply]
      · (try rw [if_neg (by omega)]); exact h0
      · (try rw [if_neg (by omega)]); exact h1
      · intro i hi; (try rw [if_neg (by omega)]); exact h2 i hi
      · (try rw [if_neg (by omega)]); exact h3
      · (try rw [if_pos rfl]); simp only [Lm]; push_cast; omega
  -- the body
  refine Meets.of_body (body := sr2fsBody m Ts) (by simp) ?_
  set l : List ℤ := [(N : ℤ), (OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ)) with hl
  have hf0 : frame l 0 = N := rfl
  have hf1 : frame l 1 = OUT := rfl
  have hf2 : ∀ i < m, frame l (2 + i) = es.getD i 0 := by
    intro i hi
    simp only [frame, hl]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega)]
    rw [List.getElem_append_right (by simp)]
    simp [Nat.add_comm]
  have htime := sr2fs_time_le c Mc Sz TC LN (LN + es.sum + 2) (by omega)
  have hpos1 : 48 ≤ sr2fsC c Mc Sz TC * (LN + es.sum + 2) ^ (Sz + 1) := by
    have : 1 ≤ (LN + es.sum + 2) ^ (Sz + 1) := Nat.one_le_pow _ _ (by omega)
    have : 78 ≤ sr2fsC c Mc Sz TC := by simp only [sr2fsC]; omega
    nlinarith
  simp only [sr2fsBody]
  have hk2 : SrGives lim ⟨frame l, μ⟩ (k 2) 2 := sr_gv_const (by omega)
  refine Ends.iteThen (fun hcnd => ?_) (fun hcnd => ?_) ⟨trivial, hk2.1⟩
    (by simp only [Cond.cost, Expr.cost]; omega)
  · have hN : N < 2 := by
      have h' : frame l 0 < ((2 : ℕ) : ℤ) := hcnd
      rw [hf0] at h'; omega
    have hL0 : LN = 0 := by
      rw [hLNdef]; interval_cases N <;> simp [Nat.log2] <;> rfl
    refine sr_setThen (0 : ℤ) ((hrest _ ?_ ?_ ?_ ?_).mono ?_ fun _ h => h)
      (sr_gv_const (by omega)) (by simp only [Cond.cost, Expr.cost]; omega)
    all_goals try simp only [Function.update_apply]
    · (try rw [if_neg (by omega)]); exact hf0
    · (try rw [if_neg (by omega)]); exact hf1
    · intro i hi; (try rw [if_neg (by omega)]); exact hf2 i hi
    · (try rw [if_pos rfl]); simp [hL0]
    · simp only [hTfd, hWd, hVd, hLmdef, hLNdef] at htime ⊢
      simp only [Cond.cost, Expr.cost, sr2fsLeafTime] at htime ⊢; omega
  · have hN : ¬ N < 2 := by
      have h' : ¬ frame l 0 < ((2 : ℕ) : ℤ) := hcnd
      rw [hf0] at h'; omega
    have hlog := srLog2_meets (lim := lim) (d := dp + 1) (μ := μ) (n := N) hP1 (by omega)
      (by simpa using hw2N)
    refine Ends.callThen hlog (fun r μ' ⟨hμ', hr⟩ => ?_) ⟨by simp, by show [frame l 0] = [(N : ℤ)]; rw [hf0]⟩ hd
      (by simp only [hTfd, hWd, hVd, hLmdef, hLNdef] at htime ⊢
          simp only [Cond.cost, Expr.cost, srLog2Steps, List.map, List.sum_cons, List.sum_nil,
            sr2fsLeafTime] at htime ⊢; omega)
    subst μ'
    refine (hrest _ ?_ ?_ ?_ ?_).mono ?_ fun _ h => h
    all_goals try simp only [Function.update_apply]
    · (try rw [if_neg (by omega)]); exact hf0
    · (try rw [if_neg (by omega)]); exact hf1
    · intro i hi; (try rw [if_neg (by omega)]); exact hf2 i hi
    · (try rw [if_pos rfl]); exact hr
    · simp only [hTfd, hWd, hVd, hLmdef, hLNdef] at htime ⊢
      simp only [Cond.cost, Expr.cost, srLog2Steps, List.map, List.sum_cons, List.sum_nil,
        sr2fsLeafTime] at htime ⊢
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
# Shared-rows 2.8532298: exponent programs of the high-family nodes (`ModSr2FamTreeHighSpecs`)

`Sr2fsOK` decision trees (hence `Sr2SpecImpl` via `sr2fs_specImpl`), bounded domains
(`Sr2DomBd`) and arities for the node families of the high trees:

* the family root `sr2fsFamSpec f` (linear in `x`);
* the vertex node `sr2fthVSpec P a` (linear state, saving `max(σ, req)`: one test);
* the terminal node `sr2fthTermSpec P` (linear closed forms);
* the leaves `sr2fthTermLeaf P` (degree 2), `sr2fthVLeaf P` (`min`: one test),
  `sr2fthRootLeaf P`, and the empty family `sr2fthEmpty`.

Leaves with rational constants are `sr2fthQL t` (`Sr2fthQP.toZ`: integer polynomial over its
positive scale).
-/

namespace APSPResearch.Modular.SharedRows

/-! ## Rational leaves -/

/-- The leaf `t` (integer polynomial over its scale). -/
def sr2fthQL (t : Sr2fthQP) : Sr2fpDL Sr2fsRat := .leaf (t.toZ.1, Sr2fpPoly.const (t.toZ.2 : ℤ))

/-- The tree `T` computes the value `v` at `xs`, with a positive denominator. -/
def Sr2fthQV (T : Sr2fpDL Sr2fsRat) (xs : List ℚ) (v : ℚ) : Prop :=
  sr2fsVal T xs = v ∧ 0 < sr2fsDen T xs

theorem sr2fth_QL {t : Sr2fthQP} {xs : List ℚ} {v : ℚ} (h : t.eval (sr2fsRho xs) = v) :
    Sr2fthQV (sr2fthQL t) xs v := by
  obtain ⟨hp, he⟩ := Sr2fthQP.toZ_spec (sr2fsRho xs) t
  have hp' : (0 : ℚ) < t.toZ.2 := by exact_mod_cast hp
  refine ⟨?_, ?_⟩
  · simp only [sr2fsVal, sr2fthQL, Sr2fpDL.eval, he, Sr2fpPoly.eval, Int.cast_natCast]
    rw [← h]; field_simp
  · simp only [sr2fsDen, sr2fthQL, Sr2fpDL.eval, Sr2fpPoly.eval, Int.cast_natCast]
    exact hp'

theorem sr2fth_QV_test {g : Sr2fthQP} {pos neg : Sr2fpDL Sr2fsRat} {xs : List ℚ} {v : ℚ}
    (h : if g.eval (sr2fsRho xs) < 0 then Sr2fthQV neg xs v else Sr2fthQV pos xs v) :
    Sr2fthQV (sr2fthTest g pos neg) xs v := by
  unfold Sr2fthQV sr2fsVal sr2fsDen at *
  rw [sr2fth_test_eval]
  split_ifs at h ⊢ <;> exact h

/-- `max a b` (one test). -/
def sr2fthMaxT (a b : Sr2fthQP) : Sr2fpDL Sr2fsRat := sr2fthTest (.sub a b) (sr2fthQL a) (sr2fthQL b)

/-- `min a b` (one test). -/
def sr2fthMinT (a b : Sr2fthQP) : Sr2fpDL Sr2fsRat := sr2fthTest (.sub b a) (sr2fthQL a) (sr2fthQL b)

theorem sr2fth_QV_max {a b : Sr2fthQP} {xs : List ℚ} {va vb : ℚ}
    (ha : a.eval (sr2fsRho xs) = va) (hb : b.eval (sr2fsRho xs) = vb) :
    Sr2fthQV (sr2fthMaxT a b) xs (max va vb) := by
  refine sr2fth_QV_test ?_
  simp only [Sr2fthQP.eval, ha, hb, sub_neg]
  split_ifs with h
  · exact sr2fth_QL (by rw [hb, max_eq_right h.le])
  · exact sr2fth_QL (by rw [ha, max_eq_left (not_lt.1 h)])

theorem sr2fth_QV_min {a b : Sr2fthQP} {xs : List ℚ} {va vb : ℚ}
    (ha : a.eval (sr2fsRho xs) = va) (hb : b.eval (sr2fsRho xs) = vb) :
    Sr2fthQV (sr2fthMinT a b) xs (min va vb) := by
  refine sr2fth_QV_test ?_
  simp only [Sr2fthQP.eval, ha, hb, sub_neg]
  split_ifs with h
  · exact sr2fth_QL (by rw [hb, min_eq_right h.le])
  · exact sr2fth_QL (by rw [ha, min_eq_left (not_lt.1 h)])

/-- `Sr2fsOK` from values of the seven trees on the domain. -/
theorem sr2fth_fsOK {S : Sr2NodeSpec} {m : ℕ} (F : Sr2fsTrees) (hbd : Sr2DomBd S)
    (h : ∀ xs, S.dom xs → Sr2fthQV F.R xs (S.st xs).R ∧ Sr2fthQV F.A xs (S.st xs).A ∧
      Sr2fthQV F.B xs (S.st xs).B ∧ Sr2fthQV F.X xs (S.st xs).X ∧ Sr2fthQV F.G xs (S.st xs).G ∧
      Sr2fthQV F.w xs (S.w xs) ∧ Sr2fthQV F.d xs (S.d xs)) : Sr2fsOK S m F := by
  refine ⟨sr2fs_bound_of_domBd hbd, fun xs hx _ => ?_, fun xs hx _ => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h xs hx
    exact ⟨h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, h7.2⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h xs hx
    exact ⟨h1.1.symm, h2.1.symm, h3.1.symm, h4.1.symm, h5.1.symm, h6.1.symm, h7.1.symm⟩

/-! ## Polynomials of a pair -/

/-- `λ₀(x) a + λ₁(x) b`. -/
def sr2fthMixQ (P : Sr2fthPair) (a b : ℚ) : Sr2fthQP :=
  .add (.mul (sr2fthLamQ P 0) (.c a)) (.mul (sr2fthLamQ P 1) (.c b))

theorem sr2fth_mixQ_eval (P : Sr2fthPair) (ρ : ℕ → ℚ) (a b : ℚ) :
    (sr2fthMixQ P a b).eval ρ = P.lam (ρ 0) 0 * a + P.lam (ρ 0) 1 * b := by
  simp [sr2fthMixQ, Sr2fthQP.eval, sr2fth_lamQ_eval]

theorem sr2fth_rho3 (x s0 s1 : ℚ) :
    sr2fsRho [x, s0, s1] 0 = x ∧ sr2fsRho [x, s0, s1] 1 = s0 ∧ sr2fsRho [x, s0, s1] 2 = s1 :=
  ⟨rfl, rfl, rfl⟩

/-- `λ₀ c₀ + λ₁ c₁ ≤ |c₀| + |c₁|` for convex weights. -/
theorem sr2fth_mix_le_abs {l0 l1 c0 c1 : ℚ} (h0 : 0 ≤ l0) (h1 : 0 ≤ l1) (hs : l0 + l1 = 1) :
    l0 * c0 + l1 * c1 ≤ |c0| + |c1| := by
  have a0 := mul_le_mul_of_nonneg_left (le_abs_self c0) h0
  have a1 := mul_le_mul_of_nonneg_left (le_abs_self c1) h1
  have b0 : l0 * |c0| ≤ |c0| := by nlinarith [abs_nonneg c0]
  have b1 : l1 * |c1| ≤ |c1| := by nlinarith [abs_nonneg c1]
  linarith

/-- Bound of `aR` on the domain. -/
def sr2fthRB (P : Sr2fthPair) : ℚ := |(P.G 0).s.R + (P.G 0).s.G| + |(P.G 1).s.R + (P.G 1).s.G|

theorem sr2fth_aR_le {P : Sr2fthPair} (H : Sr2fthPairOK P) {x : ℚ} (hx0 : P.x0 ≤ x)
    (hx1 : x ≤ P.x1) : P.aR x ≤ sr2fthRB P := by
  obtain ⟨hl, hs⟩ := sr2fth_lam_convex H.lt hx0 hx1
  exact sr2fth_mix_le_abs (hl 0) (hl 1) hs

/-! ## The family root -/

/-- Exponent trees of the family root. -/
def sr2fthFamF (f : Fin 6) : Sr2fsTrees where
  R := sr2fthQL (.sub (.c 1) (.v 0))
  A := sr2fthQL (.c (1 - srNu2))
  B := sr2fthQL (.c (1 + srJ2))
  X := sr2fthQL (.v 0)
  G := sr2fthQL (.c 0)
  w := sr2fthQL (.add (.mul (.sub (.c (srFamAnchorR2 f)) (.v 0))
      (.c (srFamAnchorW0_2 f / (srFamAnchorR2 f - srFamAnchorL2 f))))
    (.mul (.sub (.v 0) (.c (srFamAnchorL2 f)))
      (.c (srFamAnchorW1_2 f / (srFamAnchorR2 f - srFamAnchorL2 f)))))
  d := sr2fthQL (.add (.mul (.sub (.c (srFamAnchorR2 f)) (.v 0))
      (.c (srFamAnchorD0_2 f / (srFamAnchorR2 f - srFamAnchorL2 f))))
    (.mul (.sub (.v 0) (.c (srFamAnchorL2 f)))
      (.c (srFamAnchorD1_2 f / (srFamAnchorR2 f - srFamAnchorL2 f)))))

theorem sr2fth_fam_stop_le (f : Fin 6) : srFamStop2 f ≤ 1 := by
  fin_cases f <;> simp [srFamStop2] <;> norm_num

theorem sr2fth_fam_domBd (f : Fin 6) : Sr2DomBd (sr2fsFamSpec f) := by
  refine ⟨1, ?_⟩
  rintro xs ⟨x, rfl, -, hx⟩ y hy
  simp only [List.mem_singleton] at hy
  subst hy; exact hx.trans (sr2fth_fam_stop_le f)

theorem sr2fth_fam_arity (f : Fin 6) : Sr2Arity (sr2fsFamSpec f) 1 := by
  rintro xs ⟨x, rfl, -⟩; rfl

theorem sr2fth_fam_fsOK (f : Fin 6) : Sr2fsOK (sr2fsFamSpec f) 1 (sr2fthFamF f) := by
  refine sr2fth_fsOK _ (sr2fth_fam_domBd f) ?_
  rintro xs ⟨x, rfl, -⟩
  have h0 : sr2fsRho [x] 0 = x := rfl
  refine ⟨sr2fth_QL ?_, sr2fth_QL ?_, sr2fth_QL ?_, sr2fth_QL ?_, sr2fth_QL ?_, sr2fth_QL ?_,
    sr2fth_QL ?_⟩ <;>
    simp only [Sr2fthQP.eval, h0, sr2fsFamSpec, List.headD_cons, srFamOrder2, srFamSaving2] <;>
    ring

theorem sr2fth_fam_specImpl (f : Fin 6) : Sr2SpecImpl (sr2fsFamSpec f) 1 :=
  sr2fs_specImpl _ (sr2fth_fam_fsOK f)

/-! ## The vertex node -/

/-- The root requirement `Σ λ_j b_{j,a_j} + Σ u_{j,a_j} s_j`. -/
def sr2fthReqQ (P : Sr2fthPair) (a : Fin 2 → ℕ) : Sr2fthQP :=
  .add (sr2fthMixQ P (P.icpt 0 (a 0)) (P.icpt 1 (a 1)))
    (.add (.mul (.c (P.slope 0 (a 0))) (.v 1)) (.mul (.c (P.slope 1 (a 1))) (.v 2)))

/-- Exponent trees of the vertex node. -/
def sr2fthVF (P : Sr2fthPair) (a : Fin 2 → ℕ) : Sr2fsTrees where
  R := sr2fthQL (.sub (sr2fthMixQ P ((P.G 0).s.R + (P.G 0).s.G) ((P.G 1).s.R + (P.G 1).s.G))
    (.add (.v 1) (.v 2)))
  A := sr2fthQL (sr2fthMixQ P ((P.G 0).s.A + (P.G 0).share) ((P.G 1).s.A + (P.G 1).share))
  B := sr2fthQL (sr2fthMixQ P ((P.G 0).s.B - (P.G 0).k - (P.G 0).cut)
    ((P.G 1).s.B - (P.G 1).k - (P.G 1).cut))
  X := sr2fthQL (sr2fthMixQ P ((P.G 0).s.X + (P.G 0).share) ((P.G 1).s.X + (P.G 1).share))
  G := sr2fthQL (.add (.v 1) (.v 2))
  w := sr2fthQL (.c P.w)
  d := sr2fthMaxT (sr2fthReqQ P a) (.c sr2LSlack)

theorem sr2fth_V_domBd {P : Sr2fthPair} (H : Sr2fthPairOK P) (a : Fin 2 → ℕ) :
    Sr2DomBd (sr2fthVSpec P a) := by
  refine ⟨max P.x1 (P.e 0 + P.e 1), ?_⟩
  rintro xs ⟨x, s0, s1, rfl, hx0, hx1, hs0, hs1, hg, -⟩ y hy
  obtain ⟨hl, hs⟩ := sr2fth_lam_convex H.lt hx0 hx1
  have e0 := (sr2fth_q_nonneg H 0).trans (sr2fth_q_le_e H 0)
  have e1 := (sr2fth_q_nonneg H 1).trans (sr2fth_q_le_e H 1)
  have l0 := hl 0; have l1 := hl 1
  have hsum : P.lam x 0 * P.e 0 + P.lam x 1 * P.e 1 ≤ P.e 0 + P.e 1 := by nlinarith
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl
  · exact le_max_of_le_left hx1
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_right (by linarith)

theorem sr2fth_V_arity (P : Sr2fthPair) (a : Fin 2 → ℕ) : Sr2Arity (sr2fthVSpec P a) 3 := by
  rintro xs ⟨x, s0, s1, rfl, -⟩; rfl

theorem sr2fth_V_fsOK {P : Sr2fthPair} (H : Sr2fthPairOK P) (a : Fin 2 → ℕ) :
    Sr2fsOK (sr2fthVSpec P a) 3 (sr2fthVF P a) := by
  refine sr2fth_fsOK _ (sr2fth_V_domBd H a) ?_
  rintro xs ⟨x, s0, s1, rfl, -⟩
  obtain ⟨r0, r1, r2⟩ := sr2fth_rho3 x s0 s1
  have hst := sr2fth_VSt_eq P x s0 s1
  simp only [sr2fthVSpec, hst]
  refine ⟨sr2fth_QL ?_, sr2fth_QL ?_, sr2fth_QL ?_, sr2fth_QL ?_, sr2fth_QL ?_, sr2fth_QL ?_,
    ?_⟩
  all_goals try simp only [Sr2fthQP.eval, sr2fth_mixQ_eval, r0, r1, r2, Sr2fthPair.aR,
    Sr2fthPair.aA, Sr2fthPair.aB, Sr2fthPair.aX]
  rw [max_comm]
  refine sr2fth_QV_max ?_ rfl
  simp only [sr2fthReqQ, Sr2fthQP.eval, sr2fth_mixQ_eval, r0, r1, r2, sr2fthVReq, List.headD_cons,
    List.getD_cons_succ, List.getD_cons_zero]

theorem sr2fth_V_specImpl {P : Sr2fthPair} (H : Sr2fthPairOK P) (a : Fin 2 → ℕ) :
    Sr2SpecImpl (sr2fthVSpec P a) 3 :=
  sr2fs_specImpl _ (sr2fth_V_fsOK H a)

/-! ## The terminal node -/

/-- Exponent trees of the terminal node `[x, g]`. -/
def sr2fthTF (P : Sr2fthPair) : Sr2fsTrees where
  R := sr2fthQL (.sub (sr2fthMixQ P ((P.G 0).s.R + (P.G 0).s.G) ((P.G 1).s.R + (P.G 1).s.G))
    (.v 1))
  A := sr2fthQL (sr2fthMixQ P ((P.G 0).s.B - (P.G 0).br.bound - (P.G 0).cut)
    ((P.G 1).s.B - (P.G 1).br.bound - (P.G 1).cut))
  B := sr2fthQL (sr2fthMixQ P ((P.G 0).s.A + (P.G 0).share) ((P.G 1).s.A + (P.G 1).share))
  X := sr2fthQL (.v 1)
  G := sr2fthQL (sr2fthMixQ P ((P.G 0).s.X + (P.G 0).share) ((P.G 1).s.X + (P.G 1).share))
  w := sr2fthQL (.c P.w)
  d := sr2fthQL (.sub (.mul (.c (1 / 2)) (.add (.c P.w) (.v 1))) (.c P.ell))

theorem sr2fth_T_domBd {P : Sr2fthPair} : Sr2DomBd (sr2fthTermSpec P) := by
  refine ⟨max P.x1 P.w, ?_⟩
  rintro xs ⟨x, g, rfl, hx0, hx1, hg0, hg1⟩ y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · exact le_max_of_le_left hx1
  · exact le_max_of_le_right hg1

theorem sr2fth_T_arity (P : Sr2fthPair) : Sr2Arity (sr2fthTermSpec P) 2 := by
  rintro xs ⟨x, g, rfl, -⟩; rfl

theorem sr2fth_T_fsOK {P : Sr2fthPair} (H : Sr2fthPairOK P) :
    Sr2fsOK (sr2fthTermSpec P) 2 (sr2fthTF P) := by
  refine sr2fth_fsOK _ sr2fth_T_domBd ?_
  rintro xs hdom
  obtain ⟨x, g, rfl, -⟩ := id hdom
  have r0 : sr2fsRho [x, g] 0 = x := rfl
  have r1 : sr2fsRho [x, g] 1 = g := rfl
  have hst : (sr2fthTermSpec P).st [x, g] = (sr2fthTermL P).st [x, g] := rfl
  rw [hst, sr2fth_termL_st' H, sr2fth_term_w H hdom, sr2fth_term_d H]
  refine ⟨sr2fth_QL ?_, sr2fth_QL ?_, sr2fth_QL ?_, sr2fth_QL ?_, sr2fth_QL ?_, sr2fth_QL ?_,
    sr2fth_QL ?_⟩
  all_goals simp only [Sr2fthQP.eval, sr2fth_mixQ_eval, r0, r1, Sr2fthPair.aR, Sr2fthPair.aA,
    Sr2fthPair.aT, Sr2fthPair.aX]
  ring

theorem sr2fth_T_specImpl {P : Sr2fthPair} (H : Sr2fthPairOK P) : Sr2SpecImpl (sr2fthTermSpec P) 2 :=
  sr2fs_specImpl _ (sr2fth_T_fsOK H)

/-! ## The terminal leaf -/

/-- Terminal weight `j` at `[x, g]` (variables `0, 1`). -/
def sr2fthTLamQ (P : Sr2fthPair) (j : Fin 4) : Sr2fthQP :=
  ![.mul (sr2fthLamQ P 0) (.sub (.c 1) (.mul (.v 1) (.c (1 / P.w)))),
    .mul (sr2fthLamQ P 0) (.mul (.v 1) (.c (1 / P.w))),
    .mul (sr2fthLamQ P 1) (.sub (.c 1) (.mul (.v 1) (.c (1 / P.w)))),
    .mul (sr2fthLamQ P 1) (.mul (.v 1) (.c (1 / P.w)))] j

theorem sr2fth_TLamQ_eval (P : Sr2fthPair) (x g s : ℚ) (j : Fin 4) :
    (sr2fthTLamQ P j).eval (sr2fsRho [x, g, s]) = sr2fthTermLam P [x, g] j := by
  have r0 : sr2fsRho [x, g, s] 0 = x := rfl
  have r1 : sr2fsRho [x, g, s] 1 = g := rfl
  fin_cases j <;>
    simp [sr2fthTLamQ, sr2fthTermLam, Sr2fthQP.eval, sr2fth_lamQ_eval, r0, r1, div_eq_mul_inv]

/-- `Σ_j λ_j(x, g) y_j` (the mixed key rate of the terminal population). -/
def sr2fthTYQ (P : Sr2fthPair) : Sr2fthQP :=
  .add (.add (.add (.mul (sr2fthTLamQ P 0) (.c ((sr2fthTermL P).pop 0 0).y))
    (.mul (sr2fthTLamQ P 1) (.c ((sr2fthTermL P).pop 1 0).y)))
    (.mul (sr2fthTLamQ P 2) (.c ((sr2fthTermL P).pop 2 0).y)))
    (.mul (sr2fthTLamQ P 3) (.c ((sr2fthTermL P).pop 3 0).y))

/-- Exponent trees of the terminal leaf `[x, g, s]`. -/
def sr2fthTLF (P : Sr2fthPair) : Sr2fsTrees where
  R := sr2fthQL (.sub (.sub (sr2fthMixQ P ((P.G 0).s.R + (P.G 0).s.G) ((P.G 1).s.R + (P.G 1).s.G))
    (.v 1)) (.v 2))
  A := sr2fthQL (sr2fthMixQ P ((P.G 0).s.B - (P.G 0).br.bound - (P.G 0).cut)
    ((P.G 1).s.B - (P.G 1).br.bound - (P.G 1).cut))
  B := sr2fthQL (.sub (sr2fthMixQ P ((P.G 0).s.A + (P.G 0).share) ((P.G 1).s.A + (P.G 1).share))
    (sr2fthTYQ P))
  X := sr2fthQL (.v 1)
  G := sr2fthQL (.add (sr2fthMixQ P ((P.G 0).s.X + (P.G 0).share) ((P.G 1).s.X + (P.G 1).share))
    (.v 2))
  w := sr2fthQL (.c P.w)
  d := sr2fthQL (.add (sr2fthMixQ P ((P.G 0).s.X + (P.G 0).share) ((P.G 1).s.X + (P.G 1).share))
    (.v 2))

theorem sr2fth_TL_domBd {P : Sr2fthPair} (H : Sr2fthPairOK P) : Sr2DomBd (sr2fthTermLeaf P) := by
  refine ⟨max P.x1 (max P.w (sr2fthRB P)), ?_⟩
  rintro xs ⟨x, g, s, rfl, ⟨x', g', he, hx0, hx1, hg0, hg1⟩, hs, hR, -⟩ y hy
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  have hRle := sr2fth_aR_le H hx0 hx1
  rw [sr2fth_termChild_eq, sr2fth_termL_st' H] at hR
  simp only at hR
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl
  · exact le_max_of_le_left hx1
  · exact le_max_of_le_right (le_max_of_le_left hg1)
  · exact le_max_of_le_right (le_max_of_le_right (by linarith))

theorem sr2fth_TL_arity (P : Sr2fthPair) : Sr2Arity (sr2fthTermLeaf P) 3 := by
  rintro xs ⟨x, g, s, rfl, -⟩; rfl

theorem sr2fth_TL_fsOK {P : Sr2fthPair} (H : Sr2fthPairOK P) :
    Sr2fsOK (sr2fthTermLeaf P) 3 (sr2fthTLF P) := by
  refine sr2fth_fsOK _ (sr2fth_TL_domBd H) ?_
  rintro xs ⟨x, g, s, rfl, -⟩
  obtain ⟨r0, r1, r2⟩ := sr2fth_rho3 x g s
  have hy : (sr2fthTYQ P).eval (sr2fsRho [x, g, s]) =
      (sr2fthTermL P).mix [x, g] fun j => ((sr2fthTermL P).pop j 0).y := by
    rw [sr2fth_termL_mix]
    simp only [sr2fthTYQ, Sr2fthQP.eval, sr2fth_TLamQ_eval]
  simp only [sr2fthTermLeaf, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero,
    sr2fth_termChild_eq, sr2fth_termL_st' H]
  refine ⟨sr2fth_QL ?_, sr2fth_QL ?_, sr2fth_QL ?_, sr2fth_QL ?_, sr2fth_QL ?_, sr2fth_QL ?_,
    sr2fth_QL ?_⟩
  all_goals simp only [Sr2fthQP.eval, sr2fth_mixQ_eval, r0, r1, r2, hy, Sr2fthPair.aR,
    Sr2fthPair.aA, Sr2fthPair.aT, Sr2fthPair.aX]

theorem sr2fth_TL_specImpl {P : Sr2fthPair} (H : Sr2fthPairOK P) :
    Sr2SpecImpl (sr2fthTermLeaf P) 3 :=
  sr2fs_specImpl _ (sr2fth_TL_fsOK H)

/-! ## The vertex leaf -/

/-- `s₀ + s₁ + s'`. -/
def sr2fthG2Q : Sr2fthQP := .add (.add (.v 1) (.v 2)) (.v 3)

/-- Exponent trees of the vertex leaf `[x, s₀, s₁, s']`. -/
def sr2fthVLF (P : Sr2fthPair) : Sr2fsTrees where
  R := sr2fthQL (.sub (sr2fthMixQ P ((P.G 0).s.R + (P.G 0).s.G) ((P.G 1).s.R + (P.G 1).s.G))
    sr2fthG2Q)
  A := sr2fthQL (sr2fthMixQ P ((P.G 0).s.A + (P.G 0).share) ((P.G 1).s.A + (P.G 1).share))
  B := sr2fthQL (sr2fthMixQ P ((P.G 0).s.B - (P.G 0).br.bound - (P.G 0).cut)
    ((P.G 1).s.B - (P.G 1).br.bound - (P.G 1).cut))
  X := sr2fthQL (sr2fthMixQ P ((P.G 0).s.X + (P.G 0).share) ((P.G 1).s.X + (P.G 1).share))
  G := sr2fthMinT sr2fthG2Q (sr2fthMixQ P ((P.G 0).s.B - (P.G 0).br.bound - (P.G 0).cut)
    ((P.G 1).s.B - (P.G 1).br.bound - (P.G 1).cut))
  w := sr2fthQL (.c P.w)
  d := sr2fthMinT sr2fthG2Q (sr2fthMixQ P ((P.G 0).s.B - (P.G 0).br.bound - (P.G 0).cut)
    ((P.G 1).s.B - (P.G 1).br.bound - (P.G 1).cut))

theorem sr2fth_VL_domBd {P : Sr2fthPair} (H : Sr2fthPairOK P) : Sr2DomBd (sr2fthVLeaf P) := by
  refine ⟨max P.x1 (sr2fthRB P), ?_⟩
  rintro xs ⟨x, s0, s1, s', rfl, hx0, hx1, hs0, hs1, hs', -, hR, -⟩ y hy
  have hRle := sr2fth_aR_le H hx0 hx1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact le_max_of_le_left hx1
  all_goals exact le_max_of_le_right (by linarith)

theorem sr2fth_VL_arity (P : Sr2fthPair) : Sr2Arity (sr2fthVLeaf P) 4 := by
  rintro xs ⟨x, s0, s1, s', rfl, -⟩; rfl

theorem sr2fth_VL_fsOK {P : Sr2fthPair} (H : Sr2fthPairOK P) :
    Sr2fsOK (sr2fthVLeaf P) 4 (sr2fthVLF P) := by
  refine sr2fth_fsOK _ (sr2fth_VL_domBd H) ?_
  rintro xs ⟨x, s0, s1, s', rfl, -⟩
  have r0 : sr2fsRho [x, s0, s1, s'] 0 = x := rfl
  have r1 : sr2fsRho [x, s0, s1, s'] 1 = s0 := rfl
  have r2 : sr2fsRho [x, s0, s1, s'] 2 = s1 := rfl
  have r3 : sr2fsRho [x, s0, s1, s'] 3 = s' := rfl
  have hg : sr2fthG2Q.eval (sr2fsRho [x, s0, s1, s']) = s0 + s1 + s' := by
    simp only [sr2fthG2Q, Sr2fthQP.eval, r1, r2, r3]
  simp only [sr2fthVLeaf, sr2fthVLeafSt, List.headD_cons, List.getD_cons_succ,
    List.getD_cons_zero]
  refine ⟨sr2fth_QL ?_, sr2fth_QL ?_, sr2fth_QL ?_, sr2fth_QL ?_,
    sr2fth_QV_min hg ?_, sr2fth_QL ?_, sr2fth_QV_min hg ?_⟩
  all_goals simp only [Sr2fthQP.eval, sr2fth_mixQ_eval, r0, hg, Sr2fthPair.aR, Sr2fthPair.aA,
    Sr2fthPair.aT, Sr2fthPair.aX]

theorem sr2fth_VL_specImpl {P : Sr2fthPair} (H : Sr2fthPairOK P) :
    Sr2SpecImpl (sr2fthVLeaf P) 4 :=
  sr2fs_specImpl _ (sr2fth_VL_fsOK H)

/-! ## The root leaf -/

/-- Exponent trees of the root leaf `[x, g]`. -/
def sr2fthRLF (P : Sr2fthPair) : Sr2fsTrees where
  R := sr2fthQL (.sub (sr2fthMixQ P ((P.G 0).s.R + (P.G 0).s.G) ((P.G 1).s.R + (P.G 1).s.G))
    (.v 1))
  A := sr2fthQL (sr2fthMixQ P ((P.G 0).s.A + (P.G 0).share) ((P.G 1).s.A + (P.G 1).share))
  B := sr2fthQL (sr2fthMixQ P ((P.G 0).s.B - (P.G 0).k - (P.G 0).cut)
    ((P.G 1).s.B - (P.G 1).k - (P.G 1).cut))
  X := sr2fthQL (sr2fthMixQ P ((P.G 0).s.X + (P.G 0).share) ((P.G 1).s.X + (P.G 1).share))
  G := sr2fthQL (.v 1)
  w := sr2fthQL (.c P.w)
  d := sr2fthQL (.v 1)

theorem sr2fth_RL_domBd {P : Sr2fthPair} (H : Sr2fthPairOK P) : Sr2DomBd (sr2fthRootLeaf P) := by
  refine ⟨max P.x1 (sr2fthRB P), ?_⟩
  rintro xs ⟨x, g, rfl, hx0, hx1, hg, hR, -⟩ y hy
  have hRle := sr2fth_aR_le H hx0 hx1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · exact le_max_of_le_left hx1
  · exact le_max_of_le_right (by linarith)

theorem sr2fth_RL_arity (P : Sr2fthPair) : Sr2Arity (sr2fthRootLeaf P) 2 := by
  rintro xs ⟨x, g, rfl, -⟩; rfl

theorem sr2fth_RL_fsOK {P : Sr2fthPair} (H : Sr2fthPairOK P) :
    Sr2fsOK (sr2fthRootLeaf P) 2 (sr2fthRLF P) := by
  refine sr2fth_fsOK _ (sr2fth_RL_domBd H) ?_
  rintro xs ⟨x, g, rfl, -⟩
  have r0 : sr2fsRho [x, g] 0 = x := rfl
  have r1 : sr2fsRho [x, g] 1 = g := rfl
  simp only [sr2fthRootLeaf, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero]
  refine ⟨sr2fth_QL ?_, sr2fth_QL ?_, sr2fth_QL ?_, sr2fth_QL ?_, sr2fth_QL ?_, sr2fth_QL ?_,
    sr2fth_QL ?_⟩
  all_goals simp only [Sr2fthQP.eval, sr2fth_mixQ_eval, r0, r1, Sr2fthPair.aR, Sr2fthPair.aA,
    Sr2fthPair.aB, Sr2fthPair.aX]

theorem sr2fth_RL_specImpl {P : Sr2fthPair} (H : Sr2fthPairOK P) :
    Sr2SpecImpl (sr2fthRootLeaf P) 2 :=
  sr2fs_specImpl _ (sr2fth_RL_fsOK H)

/-! ## The empty family -/

/-- Exponent trees of the empty family (never evaluated). -/
def sr2fthEF : Sr2fsTrees :=
  ⟨sr2fthQL (.c 0), sr2fthQL (.c 0), sr2fthQL (.c 0), sr2fthQL (.c 0), sr2fthQL (.c 0),
    sr2fthQL (.c 0), sr2fthQL (.c 0)⟩

theorem sr2fth_E_domBd : Sr2DomBd sr2fthEmpty := ⟨0, fun _ h => h.elim⟩

theorem sr2fth_E_arity (m : ℕ) : Sr2Arity sr2fthEmpty m := fun _ h => h.elim

theorem sr2fth_E_specImpl (m : ℕ) : Sr2SpecImpl sr2fthEmpty m :=
  sr2fs_specImpl sr2fthEF (sr2fth_fsOK _ sr2fth_E_domBd fun _ h => h.elim)

theorem sr2fth_E_direct : Sr2DirectOK sr2fthEmpty := fun _ h => h.elim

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
# Shared-rows 2.8532298: generic RAM evaluation of layout weights (`ModSr2FamTreeLam`)

`Sr2LamImpl S L m` (ModSr2StepDefs) from decision trees of polynomial ratios, as
`sr2fs_specImpl` (ModSr2FamTreeSpec) does for `Sr2SpecImpl`: weight `j` is the leaf `p/q` of a
tree `T j` over `xs`; at `xs = es / Lm` the homogenized leaf gives integers `Pn, Qn` with
`λ_j = Pn / Qn`, `Qn > 0`, and the program stores `Pn, Qn` at `OUT + 2j, OUT + 2j + 1`.

Main result: `sr2fl_lamImpl T (h : Sr2flOK S L m T) : Sr2LamImpl S L m`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Specification -/

/-- The trees `T j` describe the weights `λ_j` on the (bounded) domain. -/
structure Sr2flOK (S : Sr2NodeSpec) (L : Sr2LaySpec) (m : ℕ) (T : Fin L.nb → Sr2fpDL Sr2fsRat) :
    Prop where
  bound : ∃ c : ℕ, ∀ xs, S.dom xs → ∀ x ∈ xs, x ≤ c
  pos : ∀ xs, S.dom xs → xs.length = m → ∀ j, 0 < sr2fsDen (T j) xs
  eq : ∀ xs, S.dom xs → xs.length = m → ∀ j, L.lam xs j = sr2fsVal (T j) xs
  nonneg : ∀ xs, S.dom xs → ∀ j, 0 ≤ L.lam xs j

/-! ## 2. The program

Locals as in `sr2fsBody`: `0 = N`, `1 = OUT`, `2 + i = es[i]`; `m + 2 = log₂ N`, `m + 3 = Lm`,
`m + 4 = Pn`, `m + 5 = Qn`. Procedures: `0` body, `1 = srLog2Body`. -/

/-- A leaf for weight `j`: compute `Pn, Qn`, store them at `OUT + 2j, OUT + 2j + 1`. -/
def sr2flLeafStmt (m j : ℕ) (a : Sr2fpPoly × Sr2fpPoly) : Stmt :=
  .set (m + 4) (a.1.toExpr (sr2fsRhoE m)) ;; (.set (m + 5) (a.2.toExpr (sr2fsRhoE m)) ;;
    (.store (v 1 +' k (2 * j)) (v (m + 4)) ;; .store (v 1 +' k (2 * j + 1)) (v (m + 5))))

/-- The weights from `j` on. -/
def sr2flFields (m : ℕ) : ℕ → List (Sr2fpDL (Sr2fpPoly × Sr2fpPoly)) → Stmt
  | _, [] => .skip
  | j, t :: ts => t.compile (sr2fsRhoE m) (k 0) (sr2flLeafStmt m j) ;; sr2flFields m (j + 1) ts

/-- The body: `log₂ N`, `Lm`, then the weights. -/
def sr2flBody (m : ℕ) (Ts : List (Sr2fpDL (Sr2fpPoly × Sr2fpPoly))) : Stmt :=
  .ite (v 0 <' k 2) (.set (m + 2) (k 0)) (.call 1 [v 0] (m + 2)) ;;
    (.ite (v (m + 2) <' k 1) (.set (m + 3) (k 1)) (.set (m + 3) (v (m + 2))) ;;
      sr2flFields m 0 Ts)

/-- Numerator word of a compiled tree. -/
def sr2flPv (Lm : ℕ) (es : List ℕ) (T : Sr2fpDL (Sr2fpPoly × Sr2fpPoly)) : ℤ :=
  (T.eval (sr2fsEnv Lm es) 0).1.eval (sr2fsEnv Lm es)

/-- Denominator word of a compiled tree. -/
def sr2flQv (Lm : ℕ) (es : List ℕ) (T : Sr2fpDL (Sr2fpPoly × Sr2fpPoly)) : ℤ :=
  (T.eval (sr2fsEnv Lm es) 0).2.eval (sr2fsEnv Lm es)

theorem sr2fl_leaf_ends {lim : Limits} {P : Program} {d : ℕ} {m N OUT L0 Lm j V Mc S : ℕ}
    {es : List ℕ} {loc μ1 : ℕ → ℤ} (a : Sr2fpPoly × Sr2fpPoly)
    (hinv : Sr2fsInv m N OUT L0 Lm es loc) (hm : es.length = m)
    (hV : ∀ i, |sr2fsEnv Lm es i| ≤ V)
    (ha : a.1.cmax ≤ Mc ∧ a.2.cmax ≤ Mc ∧ a.1.size ≤ S ∧ a.2.size ≤ S)
    (hw : ((((V + 2) * (Mc + 1)) ^ S : ℕ) : ℤ) ≤ lim.word)
    (hsp : OUT + 2 * j + 1 < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Ends lim P d (sr2flLeafStmt m j a) ⟨loc, μ1⟩ (8 * S + 20)
      fun σ' => Sr2fsInv m N OUT L0 Lm es σ'.loc ∧
        σ'.mem = Function.update (Function.update μ1 (OUT + 2 * j) (a.1.eval (sr2fsEnv Lm es)))
          (OUT + 2 * j + 1) (a.2.eval (sr2fsEnv Lm es)) ∧
        |a.1.eval (sr2fsEnv Lm es)| < ((((V + 2) * (Mc + 1)) ^ S : ℕ) : ℤ) ∧
        |a.2.eval (sr2fsEnv Lm es)| < ((((V + 2) * (Mc + 1)) ^ S : ℕ) : ℤ) := by
  obtain ⟨hc1, hc2, hs1, hs2⟩ := ha
  set W := (V + 2) * (Mc + 1)
  set env := sr2fsEnv Lm es
  have hW1 : 1 ≤ W := Nat.mul_pos (by omega) (by omega)
  have hw0 : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hw
  have hws1 : ((W ^ a.1.size : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right hW1 hs1) hw
  have hws2 : ((W ^ a.2.size : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right hW1 hs2) hw
  have hρ := fun i => sr2fs_rho_gives (μ := μ1) (lim := lim) hinv hm hw0 i
  obtain ⟨g1, b1⟩ := sr2fp_toExpr_gives (σ := ⟨loc, μ1⟩) (env := env) (V := V) (M := Mc) a.1
    (fun i _ => (hρ i).1) (fun i _ => hV i) hc1 hws1
  have c1 := sr2fp_toExpr_cost (ρ := sr2fsRhoE m) (c := 1) a.1 (fun i _ => (hρ i).2)
  have c2 := sr2fp_toExpr_cost (ρ := sr2fsRhoE m) (c := 1) a.2 (fun i _ => (hρ i).2)
  have b1' : |a.1.eval env| < ((W ^ S : ℕ) : ℤ) :=
    lt_of_lt_of_le b1 (by exact_mod_cast Nat.pow_le_pow_right hW1 hs1)
  set Pv := a.1.eval env
  set Qv := a.2.eval env
  refine sr_setThen Pv ?_ g1 (by omega)
  set loc1 := Function.update loc (m + 4) Pv
  have hinv1 := sr2fs_inv_update hinv (le_refl _) Pv
  have hρ1 := fun i => sr2fs_rho_gives (μ := μ1) (lim := lim) hinv1 hm hw0 i
  obtain ⟨g2, b2⟩ := sr2fp_toExpr_gives (σ := ⟨loc1, μ1⟩) (env := env) (V := V) (M := Mc) a.2
    (fun i _ => (hρ1 i).1) (fun i _ => hV i) hc2 hws2
  have b2' : |Qv| < ((W ^ S : ℕ) : ℤ) :=
    lt_of_lt_of_le b2 (by exact_mod_cast Nat.pow_le_pow_right hW1 hs2)
  refine sr_setThen Qv ?_ g2 (by omega)
  set loc2 := Function.update loc1 (m + 5) Qv
  have hinv2 := sr2fs_inv_update hinv1 (by omega : m + 4 ≤ m + 5) Qv
  have hl4 : loc2 (m + 4) = Pv := by simp [loc2, loc1]
  have hl5 : loc2 (m + 5) = Qv := by simp [loc2]
  have hl1 : loc2 1 = OUT := hinv2.2.1
  have haddr0 : SrGives lim ⟨loc2, μ1⟩ (v 1 +' k (2 * j)) ((OUT + 2 * j : ℕ) : ℤ) :=
    sr_gv_addN (sr_gv_var hl1) (sr_gv_const (by push_cast; omega)) (by push_cast; omega)
  have haddr1 : SrGives lim ⟨loc2, Function.update μ1 (OUT + 2 * j) Pv⟩ (v 1 +' k (2 * j + 1))
      ((OUT + 2 * j + 1 : ℕ) : ℤ) :=
    sr_gv_addN (a := OUT) (b := 2 * j + 1) (sr_gv_var hl1) (sr_gv_const (by push_cast; omega))
      (by push_cast; omega)
  refine sr_storeThen (OUT + 2 * j) Pv ?_ ⟨haddr0, sr_gv_var hl4, by omega⟩
    (by simp only [Expr.cost]; omega)
  refine sr_store (OUT + 2 * j + 1) Qv ⟨hinv2, rfl, b1', b2'⟩ ⟨haddr1, sr_gv_var hl5, hsp⟩
    (by simp only [Expr.cost]; omega)

theorem sr2fl_fields_ends {lim : Limits} {P : Program} {d : ℕ} {m N OUT L0 Lm V Mc S Tf : ℕ}
    {es : List ℕ} (Ts : List (Sr2fpDL (Sr2fpPoly × Sr2fpPoly))) (hm : es.length = m)
    (hV : ∀ i, |sr2fsEnv Lm es i| ≤ V)
    (hT : ∀ T ∈ Ts, T.gcmax ≤ Mc ∧ T.gsize ≤ S ∧ (T.pcmax : ℤ) ≤ lim.word ∧
      (∀ a ∈ T.leaves, a.1.cmax ≤ Mc ∧ a.2.cmax ≤ Mc ∧ a.1.size ≤ S ∧ a.2.size ≤ S) ∧
      8 * S + 20 + T.tcost ≤ Tf)
    (hw : ((((V + 2) * (Mc + 1)) ^ S : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    ∀ (j : ℕ) (loc μ1 : ℕ → ℤ), Sr2fsInv m N OUT L0 Lm es loc →
      OUT + 2 * (j + Ts.length) ≤ lim.space →
      Ends lim P d (sr2flFields m j Ts) ⟨loc, μ1⟩ (Ts.length * Tf) fun σ' =>
        (∀ i (hi : i < Ts.length), σ'.mem (OUT + 2 * (j + i)) = sr2flPv Lm es Ts[i] ∧
          σ'.mem (OUT + 2 * (j + i) + 1) = sr2flQv Lm es Ts[i] ∧
          |sr2flPv Lm es Ts[i]| < ((((V + 2) * (Mc + 1)) ^ S : ℕ) : ℤ) ∧
          |sr2flQv Lm es Ts[i]| < ((((V + 2) * (Mc + 1)) ^ S : ℕ) : ℤ)) ∧
        ∀ a < OUT + 2 * j, σ'.mem a = μ1 a := by
  induction Ts with
  | nil => intro j loc μ1 _ _; exact Ends.skip ⟨fun i hi => by simp at hi, fun _ _ => rfl⟩
  | cons T Ts ih =>
    intro j loc μ1 hinv hsp
    obtain ⟨hgc, hgs, hpc, hlv, hTf⟩ := hT T (by simp)
    simp only [List.length_cons] at hsp
    have hw0 : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hw
    set env := sr2fsEnv Lm es
    set a := T.eval env 0
    have hleaf := sr2fl_leaf_ends (lim := lim) (P := P) (d := d) (N := N) (j := j) (V := V)
      (Mc := Mc) (S := S) (μ1 := μ1) a hinv hm hV (hlv a (Sr2fpDL.eval_mem_leaves _ _ _))
      hw (by omega) hsw
    have hc := sr2fp_compile_ends (P := P) (d := d) (σ := ⟨loc, μ1⟩) (ρ := sr2fsRhoE m)
      (pe := k 0) (env := env) (p := 0) (V := V) (M := Mc) (S := S)
      (lf := sr2flLeafStmt m j)
      (Q := fun a σ' => Sr2fsInv m N OUT L0 Lm es σ'.loc ∧
        σ'.mem = Function.update (Function.update μ1 (OUT + 2 * j) (a.1.eval env))
          (OUT + 2 * j + 1) (a.2.eval env) ∧
        |a.1.eval env| < ((((V + 2) * (Mc + 1)) ^ S : ℕ) : ℤ) ∧
        |a.2.eval env| < ((((V + 2) * (Mc + 1)) ^ S : ℕ) : ℤ)) T
      (fun i _ => sr2fs_rho_gives hinv hm hw0 i) (fun i _ => hV i)
      (sr_gv_const (by simpa using hw0)) (by simp [Expr.cost]) hgc hgs hw hpc hleaf
    simp only [sr2flFields]
    refine sr_next (8 * S + 20 + T.tcost) hc
      (by rw [List.length_cons, Nat.add_mul Ts.length 1 Tf]; omega) ?_
    rintro ⟨loc', μ'⟩ ⟨hinv', hμ', hb1, hb2⟩
    dsimp only at hinv' hμ'
    refine (ih (fun T' hT' => hT T' (by simp [hT'])) (j + 1) loc' μ' hinv' (by omega)).mono
      (by rw [List.length_cons, Nat.add_mul Ts.length 1 Tf]; omega) ?_
    rintro ⟨locf, μf⟩ ⟨hall, hkeep⟩
    dsimp only at hall hkeep ⊢
    refine ⟨fun i hi => ?_, fun x hx => by
      rw [hkeep x (by omega), hμ', Function.update_of_ne (by omega), Function.update_of_ne (by omega)]⟩
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.add_zero]
      refine ⟨?_, ?_, hb1, hb2⟩
      · rw [hkeep (OUT + 2 * j) (by omega), hμ', Function.update_of_ne (by omega),
          Function.update_self]; rfl
      · rw [hkeep (OUT + 2 * j + 1) (by omega), hμ', Function.update_self]; rfl
    | succ i =>
      simp only [List.getElem_cons_succ]
      have := hall i (by simp only [List.length_cons] at hi; omega)
      rw [show j + (i + 1) = j + 1 + i by omega]
      exact this

/-! ## 3. Constants -/

/-- Need of the weight program: params `[N]`. -/
def sr2flNeed (c Mc S PC nb : ℕ) : List ℕ → Need :=
  fun ps => ⟨sr2fsWord c Mc S PC (ps.getD 0 0), 2 * nb + 2, 1⟩

theorem sr2fl_need_poly (c Mc S PC nb : ℕ) : PolyNeedN (sr2flNeed c Mc S PC nb) := by
  refine sr2fr_polyNeedN (2 * ((c + 3) * (Mc + 1)) ^ S + PC + 12 + 2 * nb + 2) (S + 1)
    fun ps => ?_
  have h0 := sr2fr_getD_le_prod ps 0
  set N := ps.getD 0 0
  set Pr := (ps.map (· + 1)).prod
  have hLN : Nat.log2 N ≤ N := Nat.log2_le_self N
  have hW : ((c + 1) * max 1 (Nat.log2 N) + 2) * (Mc + 1) ≤ (c + 3) * (Mc + 1) * Pr := by
    have : (c + 1) * max 1 (Nat.log2 N) + 2 ≤ (c + 3) * Pr := by
      have : max 1 (Nat.log2 N) ≤ Pr := by omega
      nlinarith
    calc ((c + 1) * max 1 (Nat.log2 N) + 2) * (Mc + 1) ≤ ((c + 3) * Pr) * (Mc + 1) :=
          Nat.mul_le_mul_right _ this
      _ = (c + 3) * (Mc + 1) * Pr := by ring
  have hWS : (((c + 1) * max 1 (Nat.log2 N) + 2) * (Mc + 1)) ^ S ≤
      ((c + 3) * (Mc + 1)) ^ S * Pr ^ S := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hW _
  have hP1 : 1 ≤ Pr := by omega
  have hPS : 1 ≤ Pr ^ S := Nat.one_le_pow _ _ hP1
  have hPS1 : Pr ^ (S + 1) = Pr ^ S * Pr := pow_succ _ _
  simp only [sr2flNeed, sr2fsWord]
  refine ⟨?_, by omega, by omega⟩
  rw [hPS1]
  generalize (((c + 1) * max 1 (Nat.log2 N) + 2) * (Mc + 1)) ^ S = Z at hWS ⊢
  generalize ((c + 3) * (Mc + 1)) ^ S = B at hWS ⊢
  generalize Pr ^ S = Y at hWS hPS ⊢
  have : Nat.log2 N + 2 ≤ 2 * Pr := by omega
  have h1 : (Nat.log2 N + 2) * Z ≤ (2 * Pr) * (B * Y) := Nat.mul_le_mul this hWS
  have hYP : 1 ≤ Y * Pr := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have h2 : N ≤ Y * Pr := le_trans (by omega : N ≤ Pr) (Nat.le_mul_of_pos_left Pr (by omega))
  have h3 : PC + 10 + 2 * nb + 2 ≤ (PC + 10 + 2 * nb + 2) * (Y * Pr) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have e : (2 * B + PC + 12 + 2 * nb + 2) * (Y * Pr) =
      2 * Pr * (B * Y) + 2 * (Y * Pr) + (PC + 10 + 2 * nb + 2) * (Y * Pr) := by ring
  rw [e]; linarith

/-- `W^S ≤ (N+2)^K` for the word bound `W = ((c+1) Lm + 2)(Mc+1)`. -/
theorem sr2fl_word_pow (c Mc S N : ℕ) :
    (((c + 1) * max 1 (Nat.log2 N) + 2) * (Mc + 1)) ^ S ≤
      (N + 2) ^ (((c + 3) * (Mc + 1) + 1) * (S + 1)) := by
  set A := (c + 3) * (Mc + 1)
  have hLN : Nat.log2 N ≤ N := Nat.log2_le_self N
  have hN2 : 2 ≤ N + 2 := by omega
  have hW : ((c + 1) * max 1 (Nat.log2 N) + 2) * (Mc + 1) ≤ A * (N + 2) := by
    have : (c + 1) * max 1 (Nat.log2 N) + 2 ≤ (c + 3) * (N + 2) := by
      have : max 1 (Nat.log2 N) ≤ N + 2 := by omega
      nlinarith
    calc ((c + 1) * max 1 (Nat.log2 N) + 2) * (Mc + 1) ≤ ((c + 3) * (N + 2)) * (Mc + 1) :=
          Nat.mul_le_mul_right _ this
      _ = A * (N + 2) := by simp only [A]; ring
  have hA : A ≤ (N + 2) ^ A :=
    le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hN2 A)
  have hW' : ((c + 1) * max 1 (Nat.log2 N) + 2) * (Mc + 1) ≤ (N + 2) ^ (A + 1) := by
    rw [pow_succ]; exact le_trans hW (Nat.mul_le_mul_right _ hA)
  calc (((c + 1) * max 1 (Nat.log2 N) + 2) * (Mc + 1)) ^ S ≤ ((N + 2) ^ (A + 1)) ^ S :=
        Nat.pow_le_pow_left hW' _
    _ = (N + 2) ^ ((A + 1) * S) := by rw [← pow_mul]
    _ ≤ (N + 2) ^ ((A + 1) * (S + 1)) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega))

/-! ## 4. The weight implementation -/

/-- **Generic `Sr2LamImpl`**: layout weights given by decision trees of polynomial ratios on a
bounded domain are RAM-evaluable. -/
theorem sr2fl_lamImpl {S : Sr2NodeSpec} {L : Sr2LaySpec} {m : ℕ}
    (T : Fin L.nb → Sr2fpDL Sr2fsRat) (h : Sr2flOK S L m T) : Sr2LamImpl S L m := by
  obtain ⟨c, hc⟩ := h.bound
  set Ts := List.ofFn fun j => sr2fsCT (T j) with hTs
  set Mc := sr2fsMc Ts with hMcd
  set Sz := sr2fsS Ts with hSzd
  set PC := sr2fsPC Ts with hPCd
  set TC := sr2fsTC Ts with hTCd
  set Kx := ((c + 3) * (Mc + 1) + 1) * (Sz + 1) with hKx
  refine ⟨[sr2flBody m Ts, srLog2Body], 0, (L.nb + 1) * sr2fsC c Mc Sz TC, Kx,
    sr2flNeed c Mc Sz PC L.nb, sr2fl_need_poly _ _ _ _ _, ?_⟩
  intro R lim dp N es OUT μ hm hdom hok
  obtain ⟨hw, hcells, hsw, hdep⟩ := hok
  simp only [sr2flNeed, List.getD_cons_zero] at hw hcells hdep
  set LN := Nat.log2 N with hLNdef
  set Lm := max 1 LN with hLmdef
  have hLm : 1 ≤ Lm := le_max_left _ _
  set V := (c + 1) * Lm with hVd
  have hxs : es.map (srExchRate N) = es.map (fun e : ℕ => (e : ℚ) / Lm) := by
    apply List.map_congr_left; intro e _; simp [srExchRate, Lm, LN, Nat.cast_max]
  set xs := es.map (fun e : ℕ => (e : ℚ) / Lm) with hxsdef
  have hdom' : S.dom xs := hxs ▸ hdom
  have hlen : xs.length = m := by simp [xs, hm]
  have hes : ∀ i, es.getD i 0 ≤ c * Lm := by
    intro i
    by_cases hi : i < es.length
    · rw [List.getD_eq_getElem _ _ hi]
      have hx := hc xs hdom' ((es[i] : ℚ) / Lm) (List.mem_map.2 ⟨es[i], List.getElem_mem hi, rfl⟩)
      have hL : (0 : ℚ) < Lm := by exact_mod_cast hLm
      rw [div_le_iff₀ hL] at hx
      exact_mod_cast hx
    · rw [List.getD_eq_default _ _ (by omega)]; omega
  have hV : ∀ i, |sr2fsEnv Lm es i| ≤ V := by
    intro i
    cases i with
    | zero =>
      simp only [sr2fsEnv, Sr2fpPoly.henv, Nat.abs_cast]
      exact_mod_cast (by nlinarith : Lm ≤ (c + 1) * Lm)
    | succ i =>
      simp only [sr2fsEnv, Sr2fpPoly.henv, Nat.abs_cast]
      have := hes i
      exact_mod_cast (by nlinarith : es.getD i 0 ≤ (c + 1) * Lm)
  -- word facts
  set W := (V + 2) * (Mc + 1) with hWd
  have hWS : ((W ^ Sz : ℕ) : ℤ) ≤ lim.word := by
    have hle : W ^ Sz ≤ sr2fsWord c Mc Sz PC N := by
      have e : sr2fsWord c Mc Sz PC N = (LN + 2) * W ^ Sz + 2 * N + PC + 10 := rfl
      rw [e]
      have : W ^ Sz ≤ (LN + 2) * W ^ Sz := Nat.le_mul_of_pos_left _ (by omega)
      omega
    exact le_trans (by exact_mod_cast hle) hw
  have hw2N : ((2 * N + 2 : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by simp only [sr2fsWord]; omega)) hw
  have hwPC : (PC : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by simp only [sr2fsWord]; omega)) hw
  have hw10 : (10 : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by simp only [sr2fsWord]; omega)) hw
  clear hw
  set Tf := sr2fsLeafTime Sz (LN * W ^ Sz) + TC with hTfd
  have hTf : ∀ T ∈ Ts, T.gcmax ≤ Mc ∧ T.gsize ≤ Sz ∧ (T.pcmax : ℤ) ≤ lim.word ∧
      (∀ a ∈ T.leaves, a.1.cmax ≤ Mc ∧ a.2.cmax ≤ Mc ∧ a.1.size ≤ Sz ∧ a.2.size ≤ Sz) ∧
      8 * Sz + 20 + T.tcost ≤ Tf := by
    intro T hT
    obtain ⟨h1, h2, h3, h4, h5⟩ := sr2fs_meas hT
    refine ⟨h1, h2, le_trans (by exact_mod_cast h3) hwPC, h5, ?_⟩
    simp only [hTfd, sr2fsLeafTime]; omega
  have hP1 : ([sr2flBody m Ts, srLog2Body] ++ R)[1]? = some srLog2Body := by simp
  have hd : dp < lim.depth := by omega
  have hTslen : Ts.length = L.nb := by simp [Ts]
  -- the postcondition from the words
  have hpost : ∀ μf : ℕ → ℤ,
      (∀ i (hi : i < Ts.length), μf (OUT + 2 * (0 + i)) = sr2flPv Lm es Ts[i] ∧
        μf (OUT + 2 * (0 + i) + 1) = sr2flQv Lm es Ts[i] ∧
        |sr2flPv Lm es Ts[i]| < ((W ^ Sz : ℕ) : ℤ) ∧ |sr2flQv Lm es Ts[i]| < ((W ^ Sz : ℕ) : ℤ)) →
      ∀ j : Fin L.nb, ∃ num den : ℕ, 0 < den ∧ num ≤ (N + 2) ^ Kx ∧
        den ≤ (N + 2) ^ Kx ∧ μf (OUT + 2 * j.val) = num ∧ μf (OUT + 2 * j.val + 1) = den ∧
        L.lam (es.map (srExchRate N)) j = (num : ℚ) / den := by
    intro μf hall j
    obtain ⟨e1, e2, b1, b2⟩ := hall j.val (by rw [hTslen]; exact j.isLt)
    have hget : Ts[j.val]'(by rw [hTslen]; exact j.isLt) = sr2fsCT (T j) := by simp [Ts]
    rw [hget] at e1 e2 b1 b2
    simp only [zero_add] at e1 e2
    obtain ⟨hq1, hq2⟩ := sr2fs_CT_eval hLm es (T j)
    have hden := h.pos xs hdom' hlen j
    have hlam := h.eq xs hdom' hlen j
    have hnn := h.nonneg xs hdom' j
    set lf := (T j).eval (sr2fsRho xs) 0
    set Pv := sr2flPv Lm es (sr2fsCT (T j)) with hPvd
    set Qv := sr2flQv Lm es (sr2fsCT (T j)) with hQvd
    have hL : (0 : ℚ) < Lm := by exact_mod_cast hLm
    have hpow : (0 : ℚ) < (Lm : ℚ) ^ (lf.1.deg + lf.2.deg) := pow_pos hL _
    have hq' : 0 < lf.2.eval (sr2fsRho xs) := hden
    have hQq : (Qv : ℚ) = (Lm : ℚ) ^ (lf.1.deg + lf.2.deg) * lf.2.eval (sr2fsRho xs) := hq2
    have hPq : (Pv : ℚ) = (Lm : ℚ) ^ (lf.1.deg + lf.2.deg) * lf.1.eval (sr2fsRho xs) := hq1
    have hQ : 0 < Qv := by
      have : (0 : ℚ) < (Qv : ℚ) := by rw [hQq]; positivity
      exact_mod_cast this
    have hval : L.lam xs j = (Pv : ℚ) / (Qv : ℚ) := by
      rw [hlam, hPq, hQq]
      simp only [sr2fsVal]
      rw [mul_div_mul_left _ _ hpow.ne']
    have hP : 0 ≤ Pv := by
      have : (0 : ℚ) ≤ (Pv : ℚ) := by
        have h0 : (0 : ℚ) ≤ (Pv : ℚ) / (Qv : ℚ) := hval ▸ hnn
        have hQ' : (0 : ℚ) < (Qv : ℚ) := by exact_mod_cast hQ
        exact (div_nonneg_iff.1 h0).elim (fun h => h.1) fun h => absurd h.2 (not_le.2 hQ')
      exact_mod_cast this
    have hWK : W ^ Sz ≤ (N + 2) ^ Kx := by
      simp only [W, V, Lm, LN, hKx]; exact sr2fl_word_pow c Mc Sz N
    refine ⟨Pv.toNat, Qv.toNat, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · have : Pv < ((W ^ Sz : ℕ) : ℤ) := lt_of_le_of_lt (le_abs_self _) b1
      omega
    · have : Qv < ((W ^ Sz : ℕ) : ℤ) := lt_of_le_of_lt (le_abs_self _) b2
      omega
    · rw [e1, Int.toNat_of_nonneg hP]
    · rw [e2, Int.toNat_of_nonneg hQ.le]
    · rw [hxs, hval]
      have h1 : ((Pv.toNat : ℕ) : ℚ) = (Pv : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hP
      have h2 : ((Qv.toNat : ℕ) : ℚ) = (Qv : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hQ.le
      rw [h1, h2]
  -- after `log₂ N` is in local `m + 2`
  have hrest : ∀ loc : ℕ → ℤ, loc 0 = N → loc 1 = OUT → (∀ i < m, loc (2 + i) = es.getD i 0) →
      loc (m + 2) = LN →
      Ends lim ([sr2flBody m Ts, srLog2Body] ++ R) dp
        (.ite (v (m + 2) <' k 1) (.set (m + 3) (k 1)) (.set (m + 3) (v (m + 2))) ;;
          sr2flFields m 0 Ts) ⟨loc, μ⟩ (6 + L.nb * Tf)
        fun σ' => (∀ j : Fin L.nb, ∃ num den : ℕ, 0 < den ∧ num ≤ (N + 2) ^ Kx ∧
          den ≤ (N + 2) ^ Kx ∧ σ'.mem (OUT + 2 * j.val) = num ∧
          σ'.mem (OUT + 2 * j.val + 1) = den ∧
          L.lam (es.map (srExchRate N)) j = (num : ℚ) / den) ∧ ∀ a < OUT, σ'.mem a = μ a := by
    intro loc h0 h1 h2 h3
    have hfin : ∀ loc', Sr2fsInv m N OUT LN Lm es loc' →
        Ends lim ([sr2flBody m Ts, srLog2Body] ++ R) dp (sr2flFields m 0 Ts)
          ⟨loc', μ⟩ (L.nb * Tf)
          fun σ' => (∀ j : Fin L.nb, ∃ num den : ℕ, 0 < den ∧ num ≤ (N + 2) ^ Kx ∧
            den ≤ (N + 2) ^ Kx ∧ σ'.mem (OUT + 2 * j.val) = num ∧
            σ'.mem (OUT + 2 * j.val + 1) = den ∧
            L.lam (es.map (srExchRate N)) j = (num : ℚ) / den) ∧ ∀ a < OUT, σ'.mem a = μ a := by
      intro loc' hinv
      have := sr2fl_fields_ends (P := [sr2flBody m Ts, srLog2Body] ++ R) (d := dp) (Tf := Tf)
        Ts hm hV hTf hWS hsw 0 loc' μ hinv (by rw [hTslen]; omega)
      refine this.mono (le_of_eq (by rw [hTslen])) ?_
      rintro ⟨locf, μf⟩ ⟨hall, hkeep⟩
      exact ⟨hpost μf hall, fun a ha => hkeep a (by omega)⟩
    have hk1 : SrGives lim ⟨loc, μ⟩ (k 1) 1 := sr_gv_const (by omega)
    refine Ends.iteThen (fun hcnd => ?_) (fun hcnd => ?_) ⟨trivial, hk1.1⟩
      (by simp only [Cond.cost, Expr.cost]; omega)
    · have hL0 : LN = 0 := by
        have : (LN : ℤ) < 1 := by simpa [Cond.Holds, Expr.val, h3] using hcnd
        omega
      refine sr_setThen (1 : ℤ) ((hfin _ ⟨?_, ?_, ?_, ?_, ?_⟩).mono (by
        simp only [Cond.cost, Expr.cost]; omega) fun _ h => h) hk1
        (by simp only [Cond.cost, Expr.cost]; omega)
      all_goals simp only [Function.update_apply]
      · (try rw [if_neg (by omega)]); exact h0
      · (try rw [if_neg (by omega)]); exact h1
      · intro i hi; (try rw [if_neg (by omega)]); exact h2 i hi
      · (try rw [if_neg (by omega)]); exact h3
      · (try rw [if_pos rfl]); simp [Lm, hL0]
    · have hL0 : ¬ LN < 1 := by
        have : ¬ (LN : ℤ) < 1 := by simpa [Cond.Holds, Expr.val, h3] using hcnd
        omega
      refine sr_setThen (LN : ℤ) ((hfin _ ⟨?_, ?_, ?_, ?_, ?_⟩).mono (by
        simp only [Cond.cost, Expr.cost]; omega) fun _ h => h) (sr_gv_var h3)
        (by simp only [Cond.cost, Expr.cost]; omega)
      all_goals simp only [Function.update_apply]
      · (try rw [if_neg (by omega)]); exact h0
      · (try rw [if_neg (by omega)]); exact h1
      · intro i hi; (try rw [if_neg (by omega)]); exact h2 i hi
      · (try rw [if_neg (by omega)]); exact h3
      · (try rw [if_pos rfl]); simp only [Lm]; push_cast; omega
  -- the time bound
  have htime0 := sr2fs_time_le c Mc Sz TC LN (LN + es.sum + 2) (by omega)
  have hX1 : 1 ≤ LN + es.sum + 2 := by omega
  have hXK : (LN + es.sum + 2) ^ (Sz + 1) ≤ (LN + es.sum + 2) ^ Kx :=
    Nat.pow_le_pow_right hX1 (Nat.le_mul_of_pos_left _ (by omega))
  have htime : 48 + 30 * LN + L.nb * Tf + 7 * Tf ≤
      (L.nb + 1) * sr2fsC c Mc Sz TC * (LN + es.sum + 2) ^ Kx := by
    have h0 : 48 + 30 * LN + 7 * Tf ≤ sr2fsC c Mc Sz TC * (LN + es.sum + 2) ^ (Sz + 1) := htime0
    have hZK : sr2fsC c Mc Sz TC * (LN + es.sum + 2) ^ (Sz + 1) ≤
        sr2fsC c Mc Sz TC * (LN + es.sum + 2) ^ Kx := Nat.mul_le_mul_left _ hXK
    rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
    clear_value Tf
    generalize sr2fsC c Mc Sz TC * (LN + es.sum + 2) ^ Kx = Y at hZK ⊢
    have h1 : Tf ≤ Y := by omega
    have h2 : L.nb * Tf ≤ L.nb * Y := Nat.mul_le_mul_left _ h1
    omega
  -- the body
  refine Meets.of_body (body := sr2flBody m Ts) (by simp) ?_
  set l : List ℤ := [(N : ℤ), (OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ)) with hl
  have hf0 : frame l 0 = N := rfl
  have hf1 : frame l 1 = OUT := rfl
  have hf2 : ∀ i < m, frame l (2 + i) = es.getD i 0 := by
    intro i hi
    simp only [frame, hl]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega)]
    rw [List.getElem_append_right (by simp)]
    simp [Nat.add_comm]
  simp only [sr2flBody]
  have hk2 : SrGives lim ⟨frame l, μ⟩ (k 2) 2 := sr_gv_const (by omega)
  refine Ends.iteThen (fun hcnd => ?_) (fun hcnd => ?_) ⟨trivial, hk2.1⟩
    (by simp only [Cond.cost, Expr.cost]; omega)
  · have hN : N < 2 := by
      have h' : frame l 0 < ((2 : ℕ) : ℤ) := hcnd
      rw [hf0] at h'; omega
    have hL0 : LN = 0 := by
      rw [hLNdef]; interval_cases N <;> simp [Nat.log2] <;> rfl
    refine sr_setThen (0 : ℤ) ((hrest _ ?_ ?_ ?_ ?_).mono ?_ fun _ h => h)
      (sr_gv_const (by omega)) (by simp only [Cond.cost, Expr.cost]; omega)
    all_goals try simp only [Function.update_apply]
    · (try rw [if_neg (by omega)]); exact hf0
    · (try rw [if_neg (by omega)]); exact hf1
    · intro i hi; (try rw [if_neg (by omega)]); exact hf2 i hi
    · (try rw [if_pos rfl]); simp [hL0]
    · simp only [Cond.cost, Expr.cost]; omega
  · have hN : ¬ N < 2 := by
      have h' : ¬ frame l 0 < ((2 : ℕ) : ℤ) := hcnd
      rw [hf0] at h'; omega
    have hlog := srLog2_meets (lim := lim) (d := dp + 1) (μ := μ) (n := N) hP1 (by omega)
      (by simpa using hw2N)
    refine Ends.callThen hlog (fun r μ' ⟨hμ', hr⟩ => ?_) ⟨by simp, by show [frame l 0] = [(N : ℤ)]; rw [hf0]⟩ hd
      (by simp only [Cond.cost, Expr.cost, srLog2Steps, List.map, List.sum_cons, List.sum_nil]
          omega)
    subst μ'
    refine (hrest _ ?_ ?_ ?_ ?_).mono ?_ fun _ h => h
    all_goals try simp only [Function.update_apply]
    · (try rw [if_neg (by omega)]); exact hf0
    · (try rw [if_neg (by omega)]); exact hf1
    · intro i hi; (try rw [if_neg (by omega)]); exact hf2 i hi
    · (try rw [if_pos rfl]); exact hr
    · simp only [Cond.cost, Expr.cost, srLog2Steps, List.map, List.sum_cons, List.sum_nil]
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
# Shared-rows 2.8532298: weight programs of the high-family steps (`ModSr2FamTreeLamHigh`)

`Sr2LamImpl` (via `sr2fl_lamImpl`) for the three step levels of a high family tree:
* the nested root `sr2fthRootL` (weights `(1 − T, T)`, linear in `x`);
* the terminal node `sr2fthTermL` (weights `λ_j(x) (1 − g/w)`, `λ_j(x) g/w`: degree 2);
* the vertex node `sr2fthVL P a` (weights `λ_j − h_j`, `h_j` with the grid rule mass `M_j`:
  tests `m_j = s_j` and `D > 0`, then ratios over `D`).
-/

namespace APSPResearch.Modular.SharedRows

/-! ## Ratio leaves -/

/-- The leaf `n / d` of two rational polynomials. -/
def sr2flQR (n d : Sr2fthQP) : Sr2fpDL Sr2fsRat :=
  .leaf (.mul n.toZ.1 (.const (d.toZ.2 : ℤ)), .mul d.toZ.1 (.const (n.toZ.2 : ℤ)))

theorem sr2fl_QR {n d : Sr2fthQP} {xs : List ℚ} {v : ℚ} (hd : 0 < d.eval (sr2fsRho xs))
    (h : n.eval (sr2fsRho xs) / d.eval (sr2fsRho xs) = v) : Sr2fthQV (sr2flQR n d) xs v := by
  obtain ⟨hpn, hen⟩ := Sr2fthQP.toZ_spec (sr2fsRho xs) n
  obtain ⟨hpd, hed⟩ := Sr2fthQP.toZ_spec (sr2fsRho xs) d
  have hpn' : (0 : ℚ) < n.toZ.2 := by exact_mod_cast hpn
  have hpd' : (0 : ℚ) < d.toZ.2 := by exact_mod_cast hpd
  refine ⟨?_, ?_⟩
  · simp only [sr2fsVal, sr2flQR, Sr2fpDL.eval, Sr2fpPoly.eval, hen, hed, Int.cast_natCast]
    rw [← h]; field_simp
  · simp only [sr2fsDen, sr2flQR, Sr2fpDL.eval, Sr2fpPoly.eval, hed, Int.cast_natCast]
    positivity

/-- `Sr2flOK` from tree values on the domain. -/
theorem sr2fl_ok_of_QV {S : Sr2NodeSpec} {L : Sr2LaySpec} {m : ℕ}
    {T : Fin L.nb → Sr2fpDL Sr2fsRat} (hbd : Sr2DomBd S) (hL : Sr2LaySpecOK S L)
    (h : ∀ xs, S.dom xs → ∀ j, Sr2fthQV (T j) xs (L.lam xs j)) : Sr2flOK S L m T :=
  ⟨sr2fs_bound_of_domBd hbd, fun xs hx _ j => (h xs hx j).2, fun xs hx _ j => (h xs hx j).1.symm,
    hL.lam_nonneg⟩

/-! ## The nested root -/

/-- Root weight trees. -/
def sr2flRootT (a0 a1 : Sr2HighAnchor) (j : Fin 2) : Sr2fpDL Sr2fsRat :=
  sr2fthQL (![.sub (.c 1) (.mul (.sub (.v 0) (.c a0.x)) (.c (1 / (a1.x - a0.x)))),
    .mul (.sub (.v 0) (.c a0.x)) (.c (1 / (a1.x - a0.x)))] j)

theorem sr2fl_root_lamImpl {f : Fin 6} {grouped : Bool} {a0 a1 : Sr2HighAnchor}
    {Pp : ℕ → Sr2fthPair} {np : ℕ}
    (hL : Sr2LaySpecOK (sr2fsFamSpec f) (sr2fthRootL grouped a0 a1 Pp np)) :
    Sr2LamImpl (sr2fsFamSpec f) (sr2fthRootL grouped a0 a1 Pp np) 1 := by
  refine sr2fl_lamImpl (sr2flRootT a0 a1) (sr2fl_ok_of_QV (sr2fth_fam_domBd f) hL ?_)
  rintro xs ⟨x, rfl, -⟩ j
  have h0 : sr2fsRho [x] 0 = x := rfl
  refine sr2fth_QL ?_
  fin_cases j <;>
    simp only [Sr2fthQP.eval, h0, sr2fthRootLam, sr2ftT, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, List.headD_cons] <;> ring

/-! ## The terminal node -/

theorem sr2fl_TLamQ_eval (P : Sr2fthPair) (x g : ℚ) (j : Fin 4) :
    (sr2fthTLamQ P j).eval (sr2fsRho [x, g]) = sr2fthTermLam P [x, g] j := by
  have r0 : sr2fsRho [x, g] 0 = x := rfl
  have r1 : sr2fsRho [x, g] 1 = g := rfl
  fin_cases j <;>
    simp [sr2fthTLamQ, sr2fthTermLam, Sr2fthQP.eval, sr2fth_lamQ_eval, r0, r1, div_eq_mul_inv]

theorem sr2fl_T_lamImpl {P : Sr2fthPair}
    (hL : Sr2LaySpecOK (sr2fthTermSpec P) (sr2fthTermL P)) :
    Sr2LamImpl (sr2fthTermSpec P) (sr2fthTermL P) 2 := by
  refine sr2fl_lamImpl (fun j => sr2fthQL (sr2fthTLamQ P j))
    (sr2fl_ok_of_QV sr2fth_T_domBd hL ?_)
  intro xs hdom j
  obtain ⟨x, g, rfl, -⟩ := id hdom
  exact sr2fth_QL (sr2fl_TLamQ_eval P x g j)

/-! ## The vertex node -/

/-- Numerator and denominator of `h_g` (grid `g`), for the fill choices `b` and `D > 0` (`pos`). -/
def sr2flVH (P : Sr2fthPair) (a : Fin 2 → ℕ) (b : Fin 2 → Bool) (pos : Bool) (g : Fin 2) :
    Sr2fthQP × Sr2fthQP :=
  if pos then
    (.mul (.sub (sr2fthNumQ P b g) (.mul (.mul (sr2fthLamQ P g) (.c (P.kn g (a g)))) (sr2fthDQ P b)))
      (.c (1 / (P.kn g (a g + 1) - P.kn g (a g)))), sr2fthDQ P b)
  else
    (.mul (.sub (sr2fthMmQ P b g) (.mul (sr2fthLamQ P g) (.c (P.kn g (a g)))))
      (.c (1 / (P.kn g (a g + 1) - P.kn g (a g)))), .c 1)

/-- Leaf of weight `j` (`(λ₀ − h₀, h₀, λ₁ − h₁, h₁)`). -/
def sr2flVLeaf (P : Sr2fthPair) (a : Fin 2 → ℕ) (b : Fin 2 → Bool) (pos : Bool) (j : Fin 4) :
    Sr2fpDL Sr2fsRat :=
  ![sr2flQR (.sub (.mul (sr2fthLamQ P 0) (sr2flVH P a b pos 0).2) (sr2flVH P a b pos 0).1)
      (sr2flVH P a b pos 0).2,
    sr2flQR (sr2flVH P a b pos 0).1 (sr2flVH P a b pos 0).2,
    sr2flQR (.sub (.mul (sr2fthLamQ P 1) (sr2flVH P a b pos 1).2) (sr2flVH P a b pos 1).1)
      (sr2flVH P a b pos 1).2,
    sr2flQR (sr2flVH P a b pos 1).1 (sr2flVH P a b pos 1).2] j

/-- `D > 0` test, then the leaf. -/
def sr2flVSel (P : Sr2fthPair) (a : Fin 2 → ℕ) (b : Fin 2 → Bool) (j : Fin 4) :
    Sr2fpDL Sr2fsRat :=
  sr2fthTest (.sub (.c 0) (sr2fthDQ P b)) (sr2flVLeaf P a b false j) (sr2flVLeaf P a b true j)

/-- Vertex weight trees. -/
def sr2flVT (P : Sr2fthPair) (a : Fin 2 → ℕ) (j : Fin 4) : Sr2fpDL Sr2fsRat :=
  sr2fthTest (sr2fthBQ P 0)
    (sr2fthTest (sr2fthBQ P 1) (sr2flVSel P a ![true, true] j) (sr2flVSel P a ![true, false] j))
    (sr2fthTest (sr2fthBQ P 1) (sr2flVSel P a ![false, true] j)
      (sr2flVSel P a ![false, false] j))

section
variable {P : Sr2fthPair} {a : Fin 2 → ℕ} {x s0 s1 : ℚ}

theorem sr2fl_VH_val (H : Sr2fthPairOK P) (hx0 : P.x0 ≤ x) (hx1 : x ≤ P.x1)
    {b : Fin 2 → Bool} (hb : ∀ j, b j = true ↔ ![s0, s1] j ≤ P.lam x j * P.q j) {pos : Bool}
    (hpos : pos = true ↔ 0 < sr2fthD P x s0 s1) (g : Fin 2) :
    0 < (sr2flVH P a b pos g).2.eval (sr2fsRho [x, s0, s1]) ∧
      (sr2flVH P a b pos g).1.eval (sr2fsRho [x, s0, s1]) /
        (sr2flVH P a b pos g).2.eval (sr2fsRho [x, s0, s1]) = sr2fthVh P a [x, s0, s1] g := by
  obtain ⟨r0, r1, r2⟩ := sr2fth_rho3 x s0 s1
  have hD := sr2fth_D_nonneg (s0 := s0) (s1 := s1) H hx0 hx1
  have hvh : sr2fthVh P a [x, s0, s1] g = (sr2fthM P x s0 s1 g - P.lam x g * P.kn g (a g)) *
      (1 / (P.kn g (a g + 1) - P.kn g (a g))) := by
    simp only [sr2fthVh, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero]
    rw [div_eq_mul_one_div]
  rw [hvh]
  cases pos
  · have hD0 : sr2fthD P x s0 s1 = 0 := by
      rcases hD.lt_or_eq with h | h
      · exact absurd (hpos.2 h) (by simp)
      · exact h.symm
    simp only [sr2flVH, Bool.false_eq_true, ite_false, Sr2fthQP.eval, sr2fth_lamQ_eval, r0,
      sr2fth_MmQ_eval r0 r1 r2 hb, sr2fth_M_eq_Mm g hD0]
    exact ⟨one_pos, div_one _⟩
  · have hDp := hpos.1 rfl
    have hm := sr2fth_M_mul (P := P) (x := x) (s0 := s0) (s1 := s1) g hDp.ne'
    simp only [sr2flVH, ite_true, sr2fthNumQ, Sr2fthQP.eval, sr2fth_lamQ_eval, r0, r1, r2,
      sr2fth_MmQ_eval r0 r1 r2 hb, sr2fth_DQ_eval r0 r1 r2 hb]
    refine ⟨hDp, ?_⟩
    rw [← hm]
    generalize 1 / (P.kn g (a g + 1) - P.kn g (a g)) = c
    field_simp

theorem sr2fl_VLeaf_QV (H : Sr2fthPairOK P) (hx0 : P.x0 ≤ x) (hx1 : x ≤ P.x1)
    {b : Fin 2 → Bool} (hb : ∀ j, b j = true ↔ ![s0, s1] j ≤ P.lam x j * P.q j) {pos : Bool}
    (hpos : pos = true ↔ 0 < sr2fthD P x s0 s1) (j : Fin 4) :
    Sr2fthQV (sr2flVLeaf P a b pos j) [x, s0, s1] (sr2fthVLam P a [x, s0, s1] j) := by
  obtain ⟨r0, r1, r2⟩ := sr2fth_rho3 x s0 s1
  have h0 := sr2fl_VH_val (a := a) H hx0 hx1 hb hpos 0
  have h1 := sr2fl_VH_val (a := a) H hx0 hx1 hb hpos 1
  have hlow : ∀ g : Fin 2, 0 < (sr2flVH P a b pos g).2.eval (sr2fsRho [x, s0, s1]) →
      (sr2flVH P a b pos g).1.eval (sr2fsRho [x, s0, s1]) /
        (sr2flVH P a b pos g).2.eval (sr2fsRho [x, s0, s1]) = sr2fthVh P a [x, s0, s1] g →
      (Sr2fthQP.sub (.mul (sr2fthLamQ P g) (sr2flVH P a b pos g).2) (sr2flVH P a b pos g).1).eval
          (sr2fsRho [x, s0, s1]) / (sr2flVH P a b pos g).2.eval (sr2fsRho [x, s0, s1]) =
        P.lam x g - sr2fthVh P a [x, s0, s1] g := by
    intro g hp he
    rw [← he]
    simp only [Sr2fthQP.eval, sr2fth_lamQ_eval, r0]
    field_simp
  fin_cases j
  · exact sr2fl_QR h0.1 (by
      rw [hlow 0 h0.1 h0.2]; simp [sr2fthVLam])
  · exact sr2fl_QR h0.1 (by rw [h0.2]; simp [sr2fthVLam])
  · exact sr2fl_QR h1.1 (by
      rw [hlow 1 h1.1 h1.2]; simp [sr2fthVLam])
  · exact sr2fl_QR h1.1 (by rw [h1.2]; simp [sr2fthVLam])

theorem sr2fl_VSel_QV (H : Sr2fthPairOK P) (hx0 : P.x0 ≤ x) (hx1 : x ≤ P.x1)
    {b : Fin 2 → Bool} (hb : ∀ j, b j = true ↔ ![s0, s1] j ≤ P.lam x j * P.q j) (j : Fin 4) :
    Sr2fthQV (sr2flVSel P a b j) [x, s0, s1] (sr2fthVLam P a [x, s0, s1] j) := by
  obtain ⟨r0, r1, r2⟩ := sr2fth_rho3 x s0 s1
  have hD := sr2fth_D_nonneg (s0 := s0) (s1 := s1) H hx0 hx1
  refine sr2fth_QV_test ?_
  have hev : (Sr2fthQP.sub (.c 0) (sr2fthDQ P b)).eval (sr2fsRho [x, s0, s1]) =
      -sr2fthD P x s0 s1 := by
    simp only [Sr2fthQP.eval, sr2fth_DQ_eval r0 r1 r2 hb]; ring
  rw [hev]
  split_ifs with hneg
  · exact sr2fl_VLeaf_QV H hx0 hx1 hb ⟨fun _ => by linarith, fun _ => rfl⟩ j
  · exact sr2fl_VLeaf_QV H hx0 hx1 hb ⟨fun h => by simp at h, fun h => by linarith⟩ j

theorem sr2fl_VT_QV (H : Sr2fthPairOK P) (hx0 : P.x0 ≤ x) (hx1 : x ≤ P.x1) (j : Fin 4) :
    Sr2fthQV (sr2flVT P a j) [x, s0, s1] (sr2fthVLam P a [x, s0, s1] j) := by
  obtain ⟨r0, r1, r2⟩ := sr2fth_rho3 x s0 s1
  have hB : ∀ g : Fin 2, (sr2fthBQ P g).eval (sr2fsRho [x, s0, s1]) =
      P.lam x g * P.q g - ![s0, s1] g := by
    intro g
    simp only [sr2fthBQ, Sr2fthQP.eval, sr2fth_lamQ_eval, r0, sr2fth_SQ_eval r1 r2]
  have hb : ∀ b0 b1 : Bool, (b0 = true ↔ s0 ≤ P.lam x 0 * P.q 0) →
      (b1 = true ↔ s1 ≤ P.lam x 1 * P.q 1) →
      ∀ g, (![b0, b1] : Fin 2 → Bool) g = true ↔ ![s0, s1] g ≤ P.lam x g * P.q g := by
    intro b0 b1 h0 h1 g
    fin_cases g
    · simpa using h0
    · simpa using h1
  unfold sr2flVT
  refine sr2fth_QV_test ?_
  rw [hB 0]
  simp only [Fin.isValue, Matrix.cons_val_zero, sub_neg]
  split_ifs with c0
  · -- `m₀ = λ₀ q₀`
    refine sr2fth_QV_test ?_
    rw [hB 1]
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_neg]
    split_ifs with c1
    · exact sr2fl_VSel_QV H hx0 hx1 (hb false false (by simp; linarith) (by simp; linarith)) j
    · exact sr2fl_VSel_QV H hx0 hx1 (hb false true (by simp; linarith) (by simp; linarith)) j
  · refine sr2fth_QV_test ?_
    rw [hB 1]
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_neg]
    split_ifs with c1
    · exact sr2fl_VSel_QV H hx0 hx1 (hb true false (by simp; linarith) (by simp; linarith)) j
    · exact sr2fl_VSel_QV H hx0 hx1 (hb true true (by simp; linarith) (by simp; linarith)) j

end

theorem sr2fl_V_lamImpl {P : Sr2fthPair} (H : Sr2fthPairOK P) {a : Fin 2 → ℕ}
    (hL : Sr2LaySpecOK (sr2fthVSpec P a) (sr2fthVL P a)) :
    Sr2LamImpl (sr2fthVSpec P a) (sr2fthVL P a) 3 := by
  refine sr2fl_lamImpl (sr2flVT P a) (sr2fl_ok_of_QV (sr2fth_V_domBd H a) hL ?_)
  rintro xs ⟨x, s0, s1, rfl, hx0, hx1, -⟩ j
  exact sr2fl_VT_QV H hx0 hx1 j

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
# Shared-rows 2.8532298: the donor count is at most `capB` per edge (`ModSr2LayKindRamLibTupsAdMf`)

Prefix `sr2lkrtaM`. `sr2lkrtaM_m_le`: `|sr2lkrtQ csr lst| ≤ |lst| · min capB 2^w`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {numR numI numJ w nP : ℕ}

/-- A donor slice has at most `|L v j|` entries. -/
theorem sr2lkrtaM_slice_card {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    (hlr : Sr2lkrtLR csr) (v : Fin numR) (j : Fin numJ) :
    csr.lOff (v.val * numJ + j.val + 1) - csr.lOff (v.val * numJ + j.val) ≤ (inst.L v j).card := by
  have hidx : v.val * numJ + j.val + 1 ≤ numR * numJ := by
    have := v.2; have := j.2; nlinarith
  have hhi : csr.lOff (v.val * numJ + j.val + 1) ≤ csr.lOff (numR * numJ) :=
    csr.lOff_mono_le le_rfl hidx |>.trans (csr.lOff_mono_le hidx le_rfl)
  have hlt : ∀ p < csr.lOff (numR * numJ), (μ (csr.L_VAL + p)).toNat < 2 ^ w ∧
      ((μ (csr.L_VAL + p)).toNat : ℤ) = μ (csr.L_VAL + p) := fun p hp => by
    obtain ⟨a, b⟩ := hlr p hp
    have b' : μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ) := by exact_mod_cast b
    exact ⟨by omega, by omega⟩
  rw [← Nat.card_Ico]
  refine Finset.card_le_card_of_injOn (fun p => ((μ (csr.L_VAL + p)).toNat : ZMod (2 ^ w))) ?_ ?_
  · intro p hp
    rcases Finset.mem_Ico.mp hp with ⟨h1, h2⟩
    have hl := hlt p (by omega)
    rw [Finset.mem_coe, csr.hl_mem_iff v j]
    refine ⟨p, h1, h2, ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hl.1]
    exact hl.2.symm
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_Ico.mp hp₁ with ⟨h1, h2⟩
    rcases Finset.mem_Ico.mp hp₂ with ⟨h3, h4⟩
    have r1 := hlt p₁ (by omega)
    have r2 := hlt p₂ (by omega)
    have e : (μ (csr.L_VAL + p₁)).toNat = (μ (csr.L_VAL + p₂)).toNat := by
      have := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt r1.1, Nat.mod_eq_of_lt r2.1] at this
      exact this
    rcases lt_trichotomy p₁ p₂ with h | h | h
    · have := csr.hl_sorted v j p₁ p₂ h1 h h4; omega
    · exact h
    · have := csr.hl_sorted v j p₂ p₁ h3 h h2; omega

theorem sr2lkrtaM_slice_le {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    (hlr : Sr2lkrtLR csr) (v : Fin numR) (j : Fin numJ) :
    csr.lOff (v.val * numJ + j.val + 1) - csr.lOff (v.val * numJ + j.val) ≤ min inst.capB (2 ^ w) := by
  refine le_min ?_ (csr.hl_len v j)
  refine (sr2lkrtaM_slice_card csr hlr v j).trans ?_
  exact (Finset.single_le_sum (f := fun j' => (inst.L v j').card) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)).trans (inst.hcapB v)

/-- **The number of donor records.** -/
theorem sr2lkrtaM_m_le {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    (hlr : Sr2lkrtLR csr) (lst : List (Sr2lcEdge numR numJ nP)) :
    (sr2lkrtQ csr lst).length ≤ lst.length * min inst.capB (2 ^ w) := by
  unfold sr2lkrtQ
  rw [List.length_flatMap]
  induction lst with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_map, List.length_range,
      List.length_cons] at ih ⊢
    have := sr2lkrtaM_slice_le csr hlr x.1 x.2.1
    unfold sr2lkrtHi sr2lkrtLo at ih ⊢
    rw [Nat.succ_mul]
    omega

end APSPResearch.Modular.SharedRows

end
end

module

public meta import Lean
public import Submission.M13
public import Submission.M140
public import Submission.M164
public import Submission.M165
public import Submission.M169
public import Submission.M170
public import Submission.M172
public import Submission.M173
public import Submission.M187
public import Submission.M190
import all Submission.M190
public import Submission.M191
public import Submission.M196
public import Submission.M199
public meta import Submission.M3
public import Submission.M347
public import Submission.M350
public import Submission.M351
public import Submission.M356
public import Submission.M362
public import Submission.M368
public import Submission.M371
public import Submission.M372
public import Submission.M68
public import Submission.M72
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
# Hub planner core, stage D1: the CSR emptiness test in memory (`ModSr2Hub2PlanQCoreDEdCs`)

Prefix `sr2h2qdc`. **`sr2h2qdc_csr`**: at every memory that agrees with the static `μ2` below
`TALLY_CTX`, `(inst.L v j).Nonempty ↔ M[L_OFF + vn + j] < M[L_OFF + vn + j + 1]`.
The side condition `hlr` (the `L_VAL` entries are residues) is not part of `Sr2PlanEnv.Ok`; it
is the same one that `sr2lb_L_ne_iff` and the mass writer take.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qdc_slot {n : ℕ} (v j : Fin n) : v.val * n + j.val + 1 ≤ n * n := by
  have hv : v.val + 1 ≤ n := v.isLt
  have hj : j.val + 1 ≤ n := j.isLt
  calc v.val * n + j.val + 1 ≤ v.val * n + n := by omega
    _ = (v.val + 1) * n := by ring
    _ ≤ n * n := Nat.mul_le_mul_right _ hv

theorem sr2h2qdc_csr {N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (hOk : Sr2PlanEnv.Ok N0 kT planNeed E) {μ'' : ℕ → ℤ}
    (hag : ∀ a, a < E.ctx.TALLY_CTX → μ'' a = E.μ2 a)
    (hlr : ∀ p < E.csr.lOff (E.x.n * E.x.n),
      0 ≤ μ'' (E.csr.L_VAL + p) ∧ μ'' (E.csr.L_VAL + p) < ((2 ^ E.w : ℕ) : ℤ))
    (v j : Fin E.x.n) :
    ((rootInstOfListInst E.x E.w).L v j).Nonempty ↔
      μ'' (E.csr.L_OFF + (v.val * E.x.n + j.val)) <
        μ'' (E.csr.L_OFF + (v.val * E.x.n + j.val + 1)) := by
  have hs := sr2h2qdc_slot v j
  have hs0 : v.val * E.x.n + j.val ≤ E.x.n * E.x.n := by omega
  have e1 := (sr2h2qCsrAt hOk μ'' hag).hlOff_mem _ hs0
  have e2 := (sr2h2qCsrAt hOk μ'' hag).hlOff_mem _ hs
  simp only [sr2h2q_csrAt_L_OFF] at e1 e2
  rw [e1, e2]
  have := sr2lb_L_ne_iff (sr2h2qCsrAt hOk μ'' hag) (by simpa using hlr) v j
  simpa using this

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
# Hub planner core, stage D1: the scalar and memory facts of the context (`ModSr2Hub2PlanQCoreDEdCt`)

Prefix `sr2h2qdt`. **`sr2h2qdt_ctx`**: from the stage context after C (`Sr2h2qcCtxC`) and the
planner environment, every scalar fact that `sr2h2qd_body_meets` reads, and the table facts that
the callee preconditions need, at every memory that agrees below `RC + 1`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The memory facts at a memory that agrees with the context memory below `RC + 1`. -/
def Sr2h2qdtMem {M : ℕ} {E : Sr2PlanEnv} {nPools : ℕ} (A : Sr2h2qcSub E nPools)
    (φ : Sr2h2qcDig M A) (Fr : Sr2hpxFr E A.nSub) (FR SUB BIN ROW LOFF RC : ℕ)
    (μ'' : ℕ → ℤ) : Prop :=
  Sr2lcDigitsAt μ'' FR (sr2lcDigits φ) ∧
  (∀ j : Fin E.x.n, μ'' (SUB + j.val) = ((A.sub j).val : ℤ)) ∧
  (∀ (v : Fin E.x.n) (a : Fin A.nSub),
    μ'' (BIN + (v.val * A.nSub + a.val)) = ((Fr.F.bin (v, a)).val : ℤ)) ∧
  (∀ (v : Fin E.x.n) (a : Fin A.nSub),
    μ'' (ROW + (v.val * A.nSub + a.val)) = ((Fr.F.row (v, a)).val : ℤ)) ∧
  (∀ v j : Fin E.x.n, ((rootInstOfListInst E.x E.w).L v j).Nonempty ↔
    μ'' (LOFF + (v.val * E.x.n + j.val)) < μ'' (LOFF + (v.val * E.x.n + j.val + 1))) ∧
  LOFF = E.csr.L_OFF

theorem sr2h2qdt_ctx {M : ℕ} {N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (hOk : Sr2PlanEnv.Ok N0 kT planNeed E) {d nPools POOL_IN BASE : ℕ} {p : ℕ → Fin nPools}
    {μ0 μ : ℕ → ℤ} (hpre : Sr2PlanCallPre E d nPools POOL_IN p μ0) (hBASE : E.PLAN_SCR ≤ BASE)
    {RA RB RC : ℕ} {A : Sr2h2qcSub E nPools} {φ : Sr2h2qcDig M A} {Fr : Sr2hpxFr E A.nSub}
    (hC : Sr2h2qcCtxC M E p BASE μ0 μ RA RB RC A φ Fr)
    (hnd : 0 < (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).nd)
    (hlr : ∀ p < E.csr.lOff (E.x.n * E.x.n),
      0 ≤ E.μ2 (E.csr.L_VAL + p) ∧ E.μ2 (E.csr.L_VAL + p) < ((2 ^ E.w : ℕ) : ℤ)) :
    ∃ FR FRM BIN ROW SUB : ℕ,
      μ (E.ctx.TALLY_CTX + 7) = (E.x.n : ℤ) ∧ μ (BASE + 5) = (A.nSub : ℤ) ∧
      μ (BASE + 6) = (SUB : ℤ) ∧ μ RA = (FR : ℤ) ∧ μ RB = (FRM : ℤ) ∧
      μ (FRM + 5) = (BIN : ℤ) ∧ μ (FRM + 6) = (ROW : ℤ) ∧
      μ (E.ctx.TALLY_CTX + 16) = (E.csr.L_OFF : ℤ) ∧
      E.ctx.TALLY_CTX + 32 ≤ BASE ∧ BASE + 7 ≤ RC + 1 ∧ RA < RC + 1 ∧ RB < RC + 1 ∧
      FRM + 7 ≤ RC + 1 ∧ 1 ≤ E.x.n ∧ 0 < A.nSub ∧
      FR + (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).nd ≤ RA + (RB - RA) ∧
      SUB + E.x.n ≤ RA ∧ BIN + E.x.n * A.nSub ≤ RC ∧ ROW + E.x.n * A.nSub ≤ RC ∧
      E.csr.L_OFF + E.x.n * E.x.n + 1 ≤ E.ctx.TALLY_CTX ∧
      ∀ μ'' : ℕ → ℤ, (∀ a < RC + 1, μ'' a = μ a) →
        Sr2h2qdtMem A φ Fr FR SUB BIN ROW E.csr.L_OFF RC μ'' := by
  have hn := A.hn
  have hs : 0 < A.nSub := Nat.pos_of_ne_zero fun h => by
    have := (A.sub ⟨0, hn⟩).isLt; omega
  obtain ⟨hlow, -, hA5, hAloc⟩ := hC.1.1
  have hRAB := hC.1.2.1
  have hBloc := hC.1.2.2.2
  have hRBC := hC.2.1
  have hCloc := hC.2.2.2.2
  have hTC : E.ctx.TALLY_CTX + 32 ≤ BASE := by
    have := hOk.hl1; have := hOk.hl2; have := hOk.hl3; have := hOk.hl4; have := hOk.hl5
    have := hOk.hl6; have := hOk.hl7; omega
  have hcs := hOk.hcsrLay
  obtain ⟨SUB, e0, e1, hA1, hA2, hA3, hAt⟩ := sr2h2qdx_sub hAloc
  obtain ⟨FR, f0, f1, f2, hDt⟩ := sr2h2qdx_dig hBloc hnd
  obtain ⟨FRM, BIN, ROW, g0, g1, g2, g3, g4, g5, g6, g7, g8, hFt⟩ := sr2h2qdl_frm hCloc hn hs
  have hag0 : ∀ μ'' : ℕ → ℤ, (∀ a < RC + 1, μ'' a = μ a) → ∀ a, a < E.ctx.TALLY_CTX →
      μ'' a = E.μ2 a := fun μ'' hag a ha => by
    rw [hag a (by omega), hlow a (by omega)]
    exact hpre.2.2.2.1 a ((hOk.hstat a).2 (by omega))
  have hn7 : μ (E.ctx.TALLY_CTX + 7) = (E.x.n : ℤ) := by
    rw [hlow _ (by omega), hpre.2.2.2.1 _ ((hOk.hstat _).2 (by omega))]
    exact hOk.hctx.2.2.2.2.2.2.2.1
  have hl16 : μ (E.ctx.TALLY_CTX + 16) = (E.csr.L_OFF : ℤ) := by
    rw [hlow _ (by omega), hpre.2.2.2.1 _ ((hOk.hstat _).2 (by omega))]
    exact hOk.hctx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlo := sr2h2q_lOff_le E.csr (E.x.n * E.x.n) le_rfl
  have hq : E.x.n * E.x.n * 2 ^ E.w = E.x.n * E.x.n * E.x.q := by rw [hOk.hq]
  refine ⟨FR, FRM, BIN, ROW, SUB, hn7, ?_, ?_, f0, g0, g1, g2, hl16, hTC, by omega, by omega,
    by omega, by omega, by omega, hs, by omega, by omega, by omega, by omega, by omega, ?_⟩
  · have := e0; exact this
  · exact e1
  intro μ'' hag
  have hag1 : ∀ b, RA ≤ b → b < RB → μ'' b = μ b := fun b h1 h2 => hag b (by omega)
  have hag2 : ∀ b, BASE + 5 ≤ b → b < RA → μ'' b = μ b := fun b h1 h2 => hag b (by omega)
  have hag3 : ∀ b, RB ≤ b → b < RC → μ'' b = μ b := fun b h1 h2 => hag b (by omega)
  refine ⟨hDt μ'' hag1, hAt μ'' hag2, (hFt μ'' hag3).1, (hFt μ'' hag3).2, ?_, rfl⟩
  intro v j
  exact sr2h2qdc_csr hOk (hag0 μ'' hag) (fun q hq' => by
    have hp : E.csr.L_VAL + q < E.ctx.TALLY_CTX := by omega
    rw [hag0 μ'' hag _ hp]; exact hlr q hq') v j

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage D1: the run (`ModSr2Hub2PlanQCoreDEdQ`)

Prefix `sr2h2qdq`. The stage's need `sr2h2qdqNeed` and the call facts of
`sr2h2qd_body_meets` at the root, from the root libraries (`ModSr2Hub2PlanQCoreDEdR`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The body's own word need. -/
def sr2h2qdqW0 (n : ℕ) : ℕ := 2 ^ (Nat.log2 n * 38 / 100) + Nat.log2 n * 38 + 2 * n + 200

/-- **The stage need** (`sX kX`: the polynomial bound for the extent `O - RC`). -/
noncomputable def sr2h2qdqNeed (M : ℕ) (ndP ndR ndC : List ℕ → Need) (sX kX n : ℕ) : Need :=
  ⟨sr2h2qdqW0 n + (sr2h2qcBlNeed M [n, 64 * n]).word + (ndP [n]).word + (ndR [n]).word +
      (ndC [n]).word,
    polyBound sX kX [n] + 5 * sr2h2qdEB n + 10 + (sr2h2qcBlNeed M [n, 64 * n]).cells +
      (ndP [n]).cells + (ndR [n]).cells + (ndC [n]).cells,
    4 + (sr2h2qcBlNeed M [n, 64 * n]).depth + (ndP [n]).depth + (ndR [n]).depth +
      (ndC [n]).depth⟩

/-- The sub-pool bound `nSub ≤ 64 n`. -/
theorem sr2h2qdq_nSub_le {E : Sr2PlanEnv} {nPools : ℕ} {A : Sr2h2qcSub E nPools}
    {p : ℕ → Fin nPools} (h : A.OK p) : A.nSub ≤ 64 * E.x.n := by
  have h1 := h.hnSub
  have h2 : 2 ^ (Nat.log2 E.x.n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) ≤ 2 ^ Nat.log2 E.x.n :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ Nat.log2 E.x.n ≤ E.x.n := Nat.log2_self_le (by have := A.hn; omega)
  omega

/-- Translation: the REL end at a shifted origin. -/
theorem sr2h2qdq_end_shift (lay : Sr2lakLay) (RC a n nSub : ℕ) :
    sr2lake4RelEnd lay (sr2lakptEnd2 (RC + a) n nSub n lay.nB lay.dX lay.dZ) =
      RC + sr2lake4RelEnd lay (sr2lakptEnd2 a n nSub n lay.nB lay.dX lay.dZ) := by
  unfold sr2lake4RelEnd sr2lakptEnd2 sr2lakptEnd
  omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage D1: the run lemma (`ModSr2Hub2PlanQCoreDEdQ2`)

Prefix `sr2h2qdq`. **`sr2h2qdq_run`**: the stage-D1 run from the root libraries.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qdq_idx {n s D v a i : ℕ} (hv : v < n) (ha : a < s) (hi : i < D) :
    (v * s + a) * D + i < n * s * D := by
  have h1 : (v * s + a + 1) * D ≤ n * s * D := by
    apply Nat.mul_le_mul_right
    calc v * s + a + 1 ≤ v * s + s := by omega
      _ = (v + 1) * s := by ring
      _ ≤ n * s := Nat.mul_le_mul_right _ hv
  have h2 : (v * s + a + 1) * D = (v * s + a) * D + D := by ring
  omega

set_option maxHeartbeats 8000000 in
theorem sr2h2qdq_run {M : ℕ} (hM0 : 0 < M) {N0 : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (hOk : Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E) {d nPools POOL_IN BASE : ℕ}
    {p : ℕ → Fin nPools} {μ0 : ℕ → ℤ} (hpre : Sr2PlanCallPre E d nPools POOL_IN p μ0)
    (hBASE : E.PLAN_SCR ≤ BASE) {μ : ℕ → ℤ} {RA RB RC : ℕ} {A : Sr2h2qcSub E nPools}
    {φ : Sr2h2qcDig M A} {Fr : Sr2hpxFr E A.nSub}
    (hC : Sr2h2qcCtxC M E p BASE μ0 μ RA RB RC A φ Fr)
    (hnd : 0 < (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).nd)
    (hlr : ∀ q < E.csr.lOff (E.x.n * E.x.n),
      0 ≤ E.μ2 (E.csr.L_VAL + q) ∧ E.μ2 (E.csr.L_VAL + q) < ((2 ^ E.w : ℕ) : ℤ))
    (hedges : (sr2lcEdges (rootInstOfListInst E.x E.w) A.sub Fr.F).card ≤ sr2h2qdEB E.x.n)
    {P : Program} {x : Sr2h2qdIx} {pp : ℕ} (hp : P[pp]? = some (sr2h2qdBody x))
    (hlog : P[x.iLog]? = some srLog2Body) (hdiv : P[x.iDiv]? = some srDivNatBody)
    (hpow : P[x.iPow]? = some paPow2Body) (hcp : P[x.iCp]? = some sr2crCopyBody)
    (hLayAt : sr2hbAt P x.iLay (sr2h2qcBlCode M x.iLay))
    {CP kP CR kR CC kC : ℕ} {ndP ndR ndC : List ℕ → Need} {bnd : ℕ → ℕ → ℕ}
    (hPts : Sr2h2qdrPts M P x.iPts CP kP ndP) (hRel : Sr2h2qdrRel M P x.iRel CR kR ndR)
    (hCore : Sr2h2qdrCore M bnd P x.iCore CC kC ndC) {sX kX : ℕ}
    (hX : ∀ s, s ≤ 64 * E.x.n →
      sr2lake4RelEnd (sr2hrdLay M E.x.n) (sr2lakptEnd2
        (RC + 4 + 5 * sr2h2qdEB E.x.n + (sr2h2qcBRec M E.x.n s).length) E.x.n s E.x.n
        (sr2hrdLay M E.x.n).nB (sr2hrdLay M E.x.n).dX (sr2hrdLay M E.x.n).dZ) + bnd E.x.n s ≤
        RC + polyBound sX kX [E.x.n])
    (hN : (sr2h2qdqNeed M ndP ndR ndC sX kX E.x.n).Ok E.lim (RC + 1) (d + 3)) :
    Meets E.lim P pp (d + 3) (sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC]) μ
      (sr2plBudget (132 * sr2h2qcBlC M + CP + CR + CC + 1540) (1 + kP + kR + kC) (27 / 10) E.x.n)
      (fun r μ' => ∃ R1 : ℕ, Sr2h2qcRet (RC + 1) (polyBound sX kX [E.x.n]) μ r μ' R1 ∧
        Sr2h2qcLoc (Sr2h2qcdEdAt M A φ RC) μ' (RC + 1) R1) := by

  have hn := A.hn
  have hns := sr2h2qdq_nSub_le hC.1.1.2.1
  obtain ⟨FR, FRM, BIN, ROW, SUB, h7, h8, h9, h10, h11, h12, h13, h14, hTC32, hBA, hRA, hRB,
    hFRM, hn1, hs, hFRle, hSUBle, hBINle, hROWle, hLO, hmem⟩ :=
    sr2h2qdt_ctx hOk hpre hBASE hC hnd hlr
  have hFF : Fr.F = sr2h2qccF M A φ := (hC.2.2.1 Fr.ξ).frame
  have hN1 := hN
  have hNw := hN.word
  have hNc := hN.cells
  have hNd := hN.depth
  have hNs := hN.space
  simp only [sr2h2qdqNeed] at hNw hNc hNd
  have hXs := hX A.nSub hns
  -- the lay need is monotone in `nSub`
  have hlm := sr2h2qdn_lay_mono M E.x.n hns
  have hlm' : A.nSub ≤ 64 * E.x.n := hns
  -- address facts
  have hRLge : RC + 4 + 5 * sr2h2qdEB E.x.n + (sr2h2qcBRec M E.x.n A.nSub).length ≤
      sr2lakptEnd2 (RC + 4 + 5 * sr2h2qdEB E.x.n + (sr2h2qcBRec M E.x.n A.nSub).length)
        E.x.n A.nSub E.x.n (sr2hrdLay M E.x.n).nB (sr2hrdLay M E.x.n).dX
        (sr2hrdLay M E.x.n).dZ := by
    unfold sr2lakptEnd2 sr2lakptEnd; omega
  have hOge : sr2lakptEnd2 (RC + 4 + 5 * sr2h2qdEB E.x.n + (sr2h2qcBRec M E.x.n A.nSub).length)
        E.x.n A.nSub E.x.n (sr2hrdLay M E.x.n).nB (sr2hrdLay M E.x.n).dX
        (sr2hrdLay M E.x.n).dZ ≤ sr2lake4RelEnd (sr2hrdLay M E.x.n) (sr2lakptEnd2
        (RC + 4 + 5 * sr2h2qdEB E.x.n + (sr2h2qcBRec M E.x.n A.nSub).length)
        E.x.n A.nSub E.x.n (sr2hrdLay M E.x.n).nB (sr2hrdLay M E.x.n).dX
        (sr2hrdLay M E.x.n).dZ) := by
    unfold sr2lake4RelEnd; omega

  have hND : (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).nd = sr2lagND (sr2hrdLay M E.x.n) := rfl
  have hEBpos : 1 ≤ sr2h2qdEB E.x.n := by
    unfold sr2h2qdEB; exact Nat.mul_pos (Nat.mul_pos hn hn) (Nat.two_pow_pos _)
  -- positions of the addresses
  have hXs' := hXs
  -- the layout writer
  have hLok : (sr2h2qcBlNeed M [E.x.n, A.nSub]).Ok E.lim
      (RC + 4 + 5 * sr2h2qdEB E.x.n) (d + 3 + 1) :=
    Need.Ok.mono hN (by simp only [sr2h2qdqNeed]; have := hlm.1; omega)
      (by simp only [sr2h2qdqNeed]; have := hlm.2.1; omega)
      (by simp only [sr2h2qdqNeed]; have := hlm.2.2; omega)
  have hLayF : ∀ μ1 : ℕ → ℤ, Meets E.lim P x.iLay (d + 3 + 1)
      [(E.x.n : ℤ), (A.nSub : ℤ), ((RC + 4 + 5 * sr2h2qdEB E.x.n : ℕ) : ℤ)] μ1
      (sr2h2qcBlC M * (E.x.n + A.nSub + 1) * (Nat.log2 E.x.n + 1) ^ 1)
      (fun r μ' => r = ((RC + 4 + 5 * sr2h2qdEB E.x.n +
          (sr2h2qcBRec M E.x.n A.nSub).length : ℕ) : ℤ) ∧
        Seg μ' (RC + 4 + 5 * sr2h2qdEB E.x.n) (sr2lakqLay (sr2hrdLay M E.x.n)) ∧
        ∀ a < RC + 4 + 5 * sr2h2qdEB E.x.n, μ' a = μ1 a) := fun μ1 =>
    (sr2h2qcBl_meets hM0 hLayAt E.lim (d + 3 + 1) E.x.n A.nSub _ μ1 hn hLok).mono
      (sr2h2qcBl_T_le hM0 E.x.n A.nSub)
      fun r μ' ⟨h1, h2, h3⟩ => ⟨h1, sr2h2qda_seg_prefix M E.x.n A.nSub h2, h3⟩

  generalize hLA : RC + 4 + 5 * sr2h2qdEB E.x.n = LA at *
  generalize hLR : (sr2h2qcBRec M E.x.n A.nSub).length = LR at *
  generalize hRL : sr2lakptEnd2 (LA + LR) E.x.n A.nSub E.x.n (sr2hrdLay M E.x.n).nB
    (sr2hrdLay M E.x.n).dX (sr2hrdLay M E.x.n).dZ = RL at *
  generalize hO : sr2lake4RelEnd (sr2hrdLay M E.x.n) RL = O at *
  have hlen : (sr2lakqLay (sr2hrdLay M E.x.n)).length ≤ LR := by
    rw [← hLR]; simp [sr2h2qcBRec]
  have hdig : ∀ μ4 : ℕ → ℤ, (∀ a < RC + 1, μ4 a = μ a) →
      Sr2lcDigitsAt μ4 FR (sr2lcDigits φ) := fun μ4 hag => (hmem μ4 hag).1
  -- point data
  have hPok : (ndP [E.x.n]).Ok E.lim (LA + LR) (d + 3 + 1) :=
    Need.Ok.mono hN (by simp only [sr2h2qdqNeed]; omega) (by simp only [sr2h2qdqNeed]; omega)
      (by simp only [sr2h2qdqNeed]; omega)
  have hPtsF : ∀ μ4 : ℕ → ℤ, (∀ a < RC + 1, μ4 a = μ a) →
      Seg μ4 LA (sr2lakqLay (sr2hrdLay M E.x.n)) →
      Meets E.lim P x.iPts (d + 3 + 1) (sr2lakptArgs E.x.n A.nSub E.x.n SUB FR LA (LA + LR)) μ4
        (sr2plBudget CP kP (27 / 10) E.x.n)
        (fun r μ' => r = (RL : ℤ) ∧ Sr2lakptAt μ' (LA + LR) (sr2hrdLay M E.x.n)
          (φ : Sr2lakDig (sr2hrdLay M E.x.n)) E.x.n A.sub ∧ ∀ a < LA + LR, μ' a = μ4 a) :=
    fun μ4 hag hseg => by
      have := hPts E.lim (d + 3 + 1) E.x.n A.nSub (φ : Sr2lakDig (sr2hrdLay M E.x.n)) A.sub μ4
        SUB FR LA (LA + LR) hn hns (hdig μ4 hag)
        (by rw [← hND]; omega) hseg (by omega) (hmem μ4 hag).2.1 (by omega) hPok
      rw [← hRL]; exact this

  -- REL
  have hRok : (ndR [E.x.n]).Ok E.lim RL (d + 3 + 1) :=
    Need.Ok.mono hN (by simp only [sr2h2qdqNeed]; omega) (by simp only [sr2h2qdqNeed]; omega)
      (by simp only [sr2h2qdqNeed]; omega)
  have hRelF : ∀ μ4 μ5 : ℕ → ℤ, (∀ a < RC + 1, μ4 a = μ a) →
      Seg μ4 LA (sr2lakqLay (sr2hrdLay M E.x.n)) → (∀ a < LA + LR, μ5 a = μ4 a) →
      Meets E.lim P x.iRel (d + 3 + 1) (sr2lake4RelArgs FR LA RL) μ5
        (sr2plBudget CR kR (27 / 10) E.x.n)
        (fun r μ' => r = (O : ℤ) ∧ Sr2lake4RelAt μ' RL (φ : Sr2lakDig (sr2hrdLay M E.x.n)) ∧
          ∀ a < RL, μ' a = μ5 a) := fun μ4 μ5 hag hseg hk5 => by
    have := hRel E.lim (d + 3 + 1) E.x.n (φ : Sr2lakDig (sr2hrdLay M E.x.n)) μ5 FR LA RL hn
      (fun s hs => by
        have hs' : s < (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).nd := by
          rw [hND]; simpa [sr2lcDigits] using hs
        rw [hk5 _ (by omega)]
        exact hdig μ4 hag s hs)
      (by rw [← hND]; omega)
      (fun i hi => by rw [hk5 _ (by omega)]; exact hseg i hi) (by omega) hRok
    rw [hO] at this; exact this

  -- the core
  have hCok : (ndC [E.x.n]).Ok E.lim O (d + 3 + 1) :=
    Need.Ok.mono hN (by simp only [sr2h2qdqNeed]; omega) (by simp only [sr2h2qdqNeed]; omega)
      (by simp only [sr2h2qdqNeed]; omega)
  have hCXle : sr2lakptCXP (LA + LR) E.x.n A.nSub E.x.n (sr2hrdLay M E.x.n).nB +
      E.x.n * A.nSub * (sr2hrdLay M E.x.n).dX ≤ RL := by
    rw [← hRL]; unfold sr2lakptEnd2 sr2lakptCXP; omega
  have hCKle : sr2lakptCKP (LA + LR) E.x.n A.nSub E.x.n (sr2hrdLay M E.x.n).nB
      (sr2hrdLay M E.x.n).dX + E.x.n * A.nSub * (sr2hrdLay M E.x.n).dZ ≤ RL := by
    rw [← hRL]; unfold sr2lakptEnd2 sr2lakptCKP sr2lakptEnd; omega
  have hCoreF : ∀ μ4 μ5 μ6 : ℕ → ℤ, (∀ a < RC + 1, μ4 a = μ a) →
      Seg μ4 LA (sr2lakqLay (sr2hrdLay M E.x.n)) → (∀ a < LA + LR, μ5 a = μ4 a) →
      Sr2lakptAt μ5 (LA + LR) (sr2hrdLay M E.x.n) (φ : Sr2lakDig (sr2hrdLay M E.x.n)) E.x.n
        A.sub → (∀ a < RL, μ6 a = μ5 a) →
      Sr2lake4RelAt μ6 RL (φ : Sr2lakDig (sr2hrdLay M E.x.n)) →
      Meets E.lim P x.iCore (d + 3 + 1)
        (sr2lake6CoreArgs E.x.n E.x.n A.nSub BIN ROW E.csr.L_OFF SUB LA (sr2hrdLay M E.x.n).nTy
          (sr2lakptCXP (LA + LR) E.x.n A.nSub E.x.n (sr2hrdLay M E.x.n).nB)
          (sr2lakptCKP (LA + LR) E.x.n A.nSub E.x.n (sr2hrdLay M E.x.n).nB
            (sr2hrdLay M E.x.n).dX) RL (RC + 1) O (sr2h2qdEB E.x.n)) μ6
        (sr2plBudget CC kC (27 / 10) E.x.n)
        (fun res μ' => ∃ CLS END : ℕ, res = (END : ℤ) ∧ μ' (RC + 1) = (CLS : ℤ) ∧
          O + 1 + 5 * (sr2lcEdges (rootInstOfListInst E.x E.w) A.sub Fr.F).card ≤ CLS ∧
          CLS ≤ END ∧ END ≤ O + bnd E.x.n A.nSub ∧
          Sr2lcEdgesLoc μ' O CLS (sr2hrdLay M E.x.n).nTy END (rootInstOfListInst E.x E.w) A.sub
            Fr.F (sr2lagLab (φ : Sr2lakDig (sr2hrdLay M E.x.n)) A.sub ⟨0, A.hn⟩ ⟨0, A.hn⟩).etup
            (sr2lake4Cls (φ : Sr2lakDig (sr2hrdLay M E.x.n))) ∧
          ∀ a < O, a ≠ RC + 1 → μ' a = μ6 a) :=
    fun μ4 μ5 μ6 hag4 hseg4 hk5 hpt5 hk6 hrel6 => by
      have hag6 : ∀ a < RC + 1, μ6 a = μ a := fun a ha => by
        rw [hk6 a (by omega), hk5 a (by omega), hag4 a ha]
      have hm6 := hmem μ6 hag6
      exact hCore E.lim (d + 3 + 1) E.x.n A.nSub (rootInstOfListInst E.x E.w) A.sub Fr.F
        (φ : Sr2lakDig (sr2hrdLay M E.x.n)) ⟨0, A.hn⟩ ⟨0, A.hn⟩ μ6 BIN ROW E.csr.L_OFF SUB LA _ _ RL
        (RC + 1) O hns hm6.2.2.1 hm6.2.2.2.1 hm6.2.2.2.2.1 hm6.2.1
        (by rw [sr2h2qdb_EL_len]; exact hedges)
        (fun i hi => by rw [hk6 _ (by omega), hk5 _ (by omega)]; exact hseg4 i hi)
        (fun v a i => by
          rw [hk6 _ (by have := sr2h2qdq_idx v.isLt a.isLt i.isLt (D := (sr2hrdLay M E.x.n).dX)
                        omega), hpt5.cx v a i])
        (fun v a i => by
          rw [hk6 _ (by have := sr2h2qdq_idx v.isLt a.isLt i.isLt (D := (sr2hrdLay M E.x.n).dZ)
                        omega), hpt5.ck v a i])
        hrel6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by rw [hO]) (by omega) hn hCok

  -- the time
  have hT : sr2h2qdT E.x.n (sr2h2qcBlC M * (E.x.n + A.nSub + 1) * (Nat.log2 E.x.n + 1) ^ 1)
      (sr2plBudget CP kP (27 / 10) E.x.n) (sr2plBudget CR kR (27 / 10) E.x.n)
      (sr2plBudget CC kC (27 / 10) E.x.n) ≤
      sr2plBudget (132 * sr2h2qcBlC M + CP + CR + CC + 1540) (1 + kP + kR + kC) (27 / 10)
        E.x.n := by
    unfold sr2h2qdT
    have b1 := sr2h2qdb2_lay hn1 hns (sr2h2qcBlC M) 1
    have b2 := sr2h2qdb2_rest hn1
    have m1 := sr2h2qc_bud_mono (C := 132 * sr2h2qcBlC M) (k := 1) (k' := 1 + kP + kR + kC)
      (e := 27 / 10) (e' := 27 / 10) E.x.n (by omega) (by norm_num) le_rfl
    have m2 := sr2h2qc_bud_mono (C := CP) (k := kP) (k' := 1 + kP + kR + kC)
      (e := 27 / 10) (e' := 27 / 10) E.x.n (by omega) (by norm_num) le_rfl
    have m3 := sr2h2qc_bud_mono (C := CR) (k := kR) (k' := 1 + kP + kR + kC)
      (e := 27 / 10) (e' := 27 / 10) E.x.n (by omega) (by norm_num) le_rfl
    have m4 := sr2h2qc_bud_mono (C := CC) (k := kC) (k' := 1 + kP + kR + kC)
      (e := 27 / 10) (e' := 27 / 10) E.x.n (by omega) (by norm_num) le_rfl
    have m5 := sr2h2qc_bud_mono (C := 1540) (k := 1) (k' := 1 + kP + kR + kC)
      (e := 27 / 10) (e' := 27 / 10) E.x.n (by omega) (by norm_num) le_rfl
    simp only [sr2h2qc_bud_add]
    omega
  have hargs : sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC] =
      [(E.ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ), (BASE : ℤ), (RA : ℤ), (RB : ℤ),
        (RC : ℤ)] := by simp [sr2h2qcArgs]
  rw [hargs]
  have hW : ((2 ^ (Nat.log2 E.x.n * 38 / 100) + Nat.log2 E.x.n * 38 + 2 * E.x.n + 200 : ℕ) : ℤ) ≤
      E.lim.word := by
    refine le_trans ?_ hNw
    have : 2 ^ (Nat.log2 E.x.n * 38 / 100) + Nat.log2 E.x.n * 38 + 2 * E.x.n + 200 ≤
        sr2h2qdqW0 E.x.n + (sr2h2qcBlNeed M [E.x.n, 64 * E.x.n]).word + (ndP [E.x.n]).word +
          (ndR [E.x.n]).word + (ndC [E.x.n]).word := by unfold sr2h2qdqW0; omega
    exact_mod_cast this
  have hrun := sr2h2qd_body_meets (lim := E.lim) (P := P) (p := pp) (d := d + 3) (x := x)
    (nPools := nPools) (POOL_IN := POOL_IN) (hp := hp) (hlog := hlog) (hdiv := hdiv) (hpow := hpow) (hcp := hcp) (μ := μ)
    (h7 := h7) (h8 := h8) (h9 := h9) (h10 := h10) (h11 := h11) (h12 := h12) (h13 := h13)
    (h14 := h14) (hTC := by omega) (hBA := hBA) (hRA := hRA) (hRB := hRB) (hFRM := hFRM)
    (hn := hn) (lay := sr2hrdLay M E.x.n) (hnTy := rfl) (inst := rootInstOfListInst E.x E.w)
    (π := A.sub) (F := Fr.F) (φ := (φ : Sr2lakDig (sr2hrdLay M E.x.n)))
    (etup := (sr2lagLab (φ : Sr2lakDig (sr2hrdLay M E.x.n)) A.sub ⟨0, A.hn⟩ ⟨0, A.hn⟩).etup)
    (cls := sr2lake4Cls (φ : Sr2lakDig (sr2hrdLay M E.x.n))) (hEBc := hedges)
    (LR := LR) (TL := sr2h2qcBlC M * (E.x.n + A.nSub + 1) * (Nat.log2 E.x.n + 1) ^ 1)
    (TP := sr2plBudget CP kP (27 / 10) E.x.n) (TR := sr2plBudget CR kR (27 / 10) E.x.n)
    (TCo := sr2plBudget CC kC (27 / 10) E.x.n) (Bd := bnd E.x.n A.nSub) (hsw := hNs)
    (hd := by omega) (hW := hW) (EB := sr2h2qdEB E.x.n) (LA := LA) (RL := RL) (O := O)
    (hEB := rfl) (hLA := hLA) (hRL := hRL) (hO := hO) (hLR := hlen) (hsp := by omega)
    (hLay := hLayF) (hPts := hPtsF) (hRel := hRelF) (hCore := hCoreF)
  refine hrun.mono hT ?_
  intro r μ' ⟨END, hr, hOE, hEb, hag', hloc⟩
  refine ⟨END, ⟨hr, by omega, by omega, hag'⟩, ?_⟩
  intro μ'' hag''
  obtain ⟨CLS, c1, c2, c3⟩ := hloc μ'' hag''
  refine ⟨CLS, c1, c2, ?_⟩
  rw [hFF] at c3
  rw [← sr2h2qdb_cls_root M A φ]
  exact c3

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
# Hub planner core, stage D1: the stage need is polynomial (`ModSr2Hub2PlanQCoreDEdP`)

Prefix `sr2h2qdp`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qdp_ex_sum {a b : List ℕ → ℕ} (ha : ∃ s k, ∀ ps, a ps ≤ polyBound s k ps)
    (hb : ∃ s k, ∀ ps, b ps ≤ polyBound s k ps) :
    ∃ s k, ∀ ps, a ps + b ps ≤ polyBound s k ps := by
  obtain ⟨s1, k1, h1⟩ := ha
  obtain ⟨s2, k2, h2⟩ := hb
  exact ⟨_, _, sr2h2qdn_pb_sum h1 h2⟩

theorem sr2h2qdp_ex_nd (nd : List ℕ → Need) (h : PolyNeedN nd) :
    (∃ s k, ∀ ps, (nd ps).word ≤ polyBound s k ps) ∧
    (∃ s k, ∀ ps, (nd ps).cells ≤ polyBound s k ps) ∧
    (∃ s k, ∀ ps, (nd ps).depth ≤ polyBound s k ps) := by
  obtain ⟨s, k, hb⟩ := h
  exact ⟨⟨s, k, fun ps => (hb ps).1⟩, ⟨s, k, fun ps => (hb ps).2.1⟩, ⟨s, k, fun ps => (hb ps).2.2⟩⟩

theorem sr2h2qdp_const (c : ℕ) : ∃ s k, ∀ ps : List ℕ, c ≤ polyBound s k ps := sr2h2qdn_pb_const c

theorem sr2h2qdp_W0 : ∃ s k, ∀ ps : List ℕ, sr2h2qdqW0 (ps.getD 0 0) ≤ polyBound s k ps := by
  refine ⟨9, 1, fun ps => ?_⟩
  have h1 := sr2h2qdn_pb_head ps
  have h2 : polyBound 9 1 ps = 2 ^ 9 * polyBound 0 1 ps := by
    have := sr2h2qc_pb_add 0 9 1 ps; rw [zero_add] at this; rw [this]
  generalize ps.getD 0 0 = n at h1 ⊢
  have h3 : 2 ^ (Nat.log2 n * 38 / 100) ≤ n + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · calc 2 ^ (Nat.log2 n * 38 / 100) ≤ 2 ^ Nat.log2 n :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ n := Nat.log2_self_le (by omega)
        _ ≤ n + 1 := by omega
  have h4 : Nat.log2 n ≤ n := Nat.log2_le_self n
  unfold sr2h2qdqW0
  rw [h2]
  omega

theorem sr2h2qdp_EB : ∃ s k, ∀ ps : List ℕ, 5 * sr2h2qdEB (ps.getD 0 0) ≤ polyBound s k ps := by
  refine ⟨3, 3, fun ps => ?_⟩
  have h1 := sr2h2qdn_head ps
  unfold polyBound
  generalize (ps.map (· + 1)).prod = P at h1 ⊢
  generalize ps.getD 0 0 = n at h1 ⊢
  have h3 : 2 ^ (Nat.log2 n * 38 / 100) ≤ n + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · calc 2 ^ (Nat.log2 n * 38 / 100) ≤ 2 ^ Nat.log2 n :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ n := Nat.log2_self_le (by omega)
        _ ≤ n + 1 := by omega
  unfold sr2h2qdEB
  have h4 : n * n * 2 ^ (Nat.log2 n * 38 / 100) ≤ (n + 1) * (n + 1) * (n + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) h3
  have h5 : (n + 1) * (n + 1) * (n + 1) ≤ P ^ 3 := by
    calc (n + 1) * (n + 1) * (n + 1) ≤ P * P * P :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h1
      _ = P ^ 3 := by ring
  have : 2 ^ 3 * P ^ 3 = 8 * P ^ 3 := by norm_num
  omega

theorem sr2h2qdp_mk {a b c : List ℕ → ℕ} (ha : ∃ s k, ∀ ps, a ps ≤ polyBound s k ps)
    (hb : ∃ s k, ∀ ps, b ps ≤ polyBound s k ps) (hc : ∃ s k, ∀ ps, c ps ≤ polyBound s k ps) :
    PolyNeedN (fun ps => ⟨a ps, b ps, c ps⟩) := by
  obtain ⟨s1, k1, h1⟩ := ha
  obtain ⟨s2, k2, h2⟩ := hb
  obtain ⟨s3, k3, h3⟩ := hc
  refine ⟨s1 + s2 + s3, k1 + k2 + k3, fun ps => ⟨?_, ?_, ?_⟩⟩
  · exact (h1 ps).trans (sr2h2qc_pb_mono (by omega) (by omega) ps)
  · exact (h2 ps).trans (sr2h2qc_pb_mono (by omega) (by omega) ps)
  · exact (h3 ps).trans (sr2h2qc_pb_mono (by omega) (by omega) ps)

theorem sr2h2qdp_need_poly {M : ℕ} (hM0 : 0 < M) {ndP ndR ndC : List ℕ → Need}
    (hP : PolyNeedN ndP) (hR : PolyNeedN ndR) (hC : PolyNeedN ndC) (sX kX : ℕ) :
    PolyNeedN (fun ps => sr2h2qdqNeed M ndP ndR ndC sX kX (ps.getD 0 0)) := by
  have hL := sr2h2qdp_ex_nd _ (sr2h2qdn_dbl (sr2h2qcBl_need_poly hM0))
  have hP' := sr2h2qdp_ex_nd _ (sr2h2qdn_sgl hP)
  have hR' := sr2h2qdp_ex_nd _ (sr2h2qdn_sgl hR)
  have hC' := sr2h2qdp_ex_nd _ (sr2h2qdn_sgl hC)
  have hX : ∃ s k, ∀ ps : List ℕ, polyBound sX kX [ps.getD 0 0] ≤ polyBound s k ps :=
    ⟨sX, kX, sr2h2qdn_head_pb sX kX⟩
  have hc10 := sr2h2qdp_const 10
  have hc4 := sr2h2qdp_const 4
  refine sr2h2qdp_mk ?_ ?_ ?_
  · exact sr2h2qdp_ex_sum (sr2h2qdp_ex_sum (sr2h2qdp_ex_sum (sr2h2qdp_ex_sum
      sr2h2qdp_W0 hL.1) hP'.1) hR'.1) hC'.1
  · exact sr2h2qdp_ex_sum (sr2h2qdp_ex_sum (sr2h2qdp_ex_sum (sr2h2qdp_ex_sum (sr2h2qdp_ex_sum
      (sr2h2qdp_ex_sum hX sr2h2qdp_EB) hc10) hL.2.1) hP'.2.1) hR'.2.1) hC'.2.1
  · exact sr2h2qdp_ex_sum (sr2h2qdp_ex_sum (sr2h2qdp_ex_sum (sr2h2qdp_ex_sum hc4 hL.2.2)
      hP'.2.2) hR'.2.2) hC'.2.2

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage D1: the library (`ModSr2Hub2PlanQCoreDEdT`)

Prefix `sr2h2qde`. **`sr2h2qcd_ed_done_of`**: `type_of% @sr2h2qcd_ed` from the three root libraries
(`ModSr2Hub2PlanQCoreDEdR`: point data, REL, wEdges core), the layout writer
(`sr2h2qcB_lay` code), and the environment facts `hND`, `hLR` (see below).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The eight placed codes: log, div, pow, lay, pts, rel, core, copy. -/
noncomputable def sr2h2qdeCs (M : ℕ) (cP cR cC : ℕ → List Stmt) : List (ℕ → List Stmt) :=
  [fun _ => [srLog2Body], fun _ => [srDivNatBody], fun _ => [paPow2Body], sr2h2qcBlCode M, cP, cR,
    cC, fun _ => [sr2crCopyBody]]

/-- The procedure indices. -/
noncomputable def sr2h2qdeIx (M : ℕ) (cP cR cC : ℕ → List Stmt) (eP eR eC o : ℕ) : Sr2h2qdIx :=
  ⟨sr2h2qcOff (sr2h2qdeCs M cP cR cC) (o + 1) 0, sr2h2qcOff (sr2h2qdeCs M cP cR cC) (o + 1) 1,
    sr2h2qcOff (sr2h2qdeCs M cP cR cC) (o + 1) 2, sr2h2qcOff (sr2h2qdeCs M cP cR cC) (o + 1) 3,
    sr2h2qcOff (sr2h2qdeCs M cP cR cC) (o + 1) 4 + eP,
    sr2h2qcOff (sr2h2qdeCs M cP cR cC) (o + 1) 5 + eR,
    sr2h2qcOff (sr2h2qdeCs M cP cR cC) (o + 1) 6 + eC,
    sr2h2qcOff (sr2h2qdeCs M cP cR cC) (o + 1) 7⟩

/-- The stage code at `o`. -/
noncomputable def sr2h2qdeCode (M : ℕ) (cP cR cC : ℕ → List Stmt) (eP eR eC o : ℕ) : List Stmt :=
  [sr2h2qdBody (sr2h2qdeIx M cP cR cC eP eR eC o)] ++ sr2h2qcCat (sr2h2qdeCs M cP cR cC) (o + 1)

theorem sr2h2qde_body {Prog : Program} {M : ℕ} {cP cR cC : ℕ → List Stmt} {eP eR eC o : ℕ}
    (h : sr2hbAt Prog o (sr2h2qdeCode M cP cR cC eP eR eC o)) :
    Prog[o]? = some (sr2h2qdBody (sr2h2qdeIx M cP cR cC eP eR eC o)) := by
  have := h 0 (by simp [sr2h2qdeCode])
  simpa [sr2h2qdeCode] using this

theorem sr2h2qde_stage {Prog : Program} {M : ℕ} {cP cR cC : ℕ → List Stmt} {eP eR eC o : ℕ}
    (h : sr2hbAt Prog o (sr2h2qdeCode M cP cR cC eP eR eC o)) (i : ℕ)
    (hi : i < (sr2h2qdeCs M cP cR cC).length) :
    sr2hbAt Prog (sr2h2qcOff (sr2h2qdeCs M cP cR cC) (o + 1) i)
      (((sr2h2qdeCs M cP cR cC).get ⟨i, hi⟩) (sr2h2qcOff (sr2h2qdeCs M cP cR cC) (o + 1) i)) :=
  sr2h2qc_cat_at _ (o + 1) i hi (by
    have := sr2h2qc_at_right h
    simpa using this)

/-- **Stage D1 from the root libraries.** `hND`: the root digit count is positive. `hLR`: the
`L_VAL` entries of the root CSR are residues (not part of `Sr2PlanEnv.Ok`). -/
theorem sr2h2qcd_ed_done_of
    (hPtsL : ∀ M : ℕ, 10 ^ 98 ≤ M → Sr2h2qcBLib (Sr2h2qdrPts M))
    (hRelL : ∀ M : ℕ, 10 ^ 98 ≤ M → Sr2h2qcBLib (Sr2h2qdrRel M))
    (hCoreL : ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ bnd : ℕ → ℕ → ℕ, Sr2h2qcBLib (Sr2h2qdrCore M bnd) ∧
      ∃ sX kX : ℕ, ∀ n s : ℕ, s ≤ 64 * n →
        sr2lake4RelEnd (sr2hrdLay M n) (sr2lakptEnd2
          (4 + 5 * sr2h2qdEB n + (sr2h2qcBRec M n s).length) n s n (sr2hrdLay M n).nB
          (sr2hrdLay M n).dX (sr2hrdLay M n).dZ) + bnd n s ≤ polyBound sX kX [n]) :
    stub_pi% @sr2h2qcd_ed.stmt := by
  intro M hM
  have hM0 : 0 < M := lt_of_lt_of_le (by norm_num) hM
  obtain ⟨cP, eP, CP, kP, ndP, hndP, hPtsAt⟩ := hPtsL M hM
  obtain ⟨cR, eR, CR, kR, ndR, hndR, hRelAt⟩ := hRelL M hM
  obtain ⟨bnd, ⟨cC, eC, CC, kC, ndC, hndC, hCoreAt⟩, sX, kX, hX0⟩ := hCoreL M hM
  obtain ⟨N1, hEd⟩ := sr2h2qc_edges_done M hM
  refine ⟨sr2h2qdeCode M cP cR cC eP eR eC, 0, max N1 1,
    132 * sr2h2qcBlC M + CP + CR + CC + 1540, 1 + kP + kR + kC, 27 / 10,
    fun ps => sr2h2qdqNeed M ndP ndR ndC sX kX (ps.getD 0 0),
    fun ps => polyBound sX kX [ps.getD 0 0], sr2h2qdp_need_poly hM0 hndP hndR hndC sX kX,
    ⟨sX, kX, sr2h2qdn_head_pb sX kX⟩, by norm_num, le_rfl, ?_⟩
  intro Prog o hAt planNeed E hOk d nPools POOL_IN BASE p μ0 hpre hBASE
  intro μ RA RB RC A φ Fr hC hN
  have hn : 0 < E.x.n := A.hn
  have hX : ∀ s, s ≤ 64 * E.x.n →
      sr2lake4RelEnd (sr2hrdLay M E.x.n) (sr2lakptEnd2
        (RC + 4 + 5 * sr2h2qdEB E.x.n + (sr2h2qcBRec M E.x.n s).length) E.x.n s E.x.n
        (sr2hrdLay M E.x.n).nB (sr2hrdLay M E.x.n).dX (sr2hrdLay M E.x.n).dZ) + bnd E.x.n s ≤
        RC + polyBound sX kX [E.x.n] := fun s hs => by
    have h1 := hX0 E.x.n s hs
    rw [show RC + 4 + 5 * sr2h2qdEB E.x.n + (sr2h2qcBRec M E.x.n s).length =
      RC + (4 + 5 * sr2h2qdEB E.x.n + (sr2h2qcBRec M E.x.n s).length) by ring,
      sr2h2qdq_end_shift]
    omega
  have hedges : (sr2lcEdges (rootInstOfListInst E.x E.w) A.sub Fr.F).card ≤ sr2h2qdEB E.x.n := by
    have := hEd (max N1 1) planNeed E (le_max_left _ _) hOk nPools (A.sel M φ { Fr with ξ := Fr.ξ })
      A.orig (hC.2.2.1 Fr.ξ)
    exact le_of_le_of_eq this (by unfold sr2h2qdEB; ring)
  have hst := fun i hi => sr2h2qde_stage (cP := cP) (cR := cR) (cC := cC) (eP := eP) (eR := eR)
    (eC := eC) hAt i hi
  refine sr2h2qdq_run hM0 hOk hpre hBASE hC (sr2h2qdnd_pos _ (sr2hpl_nB_pos hM0 E.x.n)) hOk.hLR hedges
    (x := sr2h2qdeIx M cP cR cC eP eR eC o) (sr2h2qde_body hAt) ?_ ?_ ?_ ?_ ?_
    (hPtsAt _ _ (by simpa [sr2h2qdeCs] using hst 4 (by simp [sr2h2qdeCs])))
    (hRelAt _ _ (by simpa [sr2h2qdeCs] using hst 5 (by simp [sr2h2qdeCs])))
    (hCoreAt _ _ (by simpa [sr2h2qdeCs] using hst 6 (by simp [sr2h2qdeCs]))) hX hN
  · show Prog[sr2h2qcOff (sr2h2qdeCs M cP cR cC) (o + 1) 0]? = _
    simpa [sr2h2qdeCs] using hst 0 (by simp [sr2h2qdeCs]) 0 (by simp [sr2h2qdeCs])
  · show Prog[sr2h2qcOff (sr2h2qdeCs M cP cR cC) (o + 1) 1]? = _
    simpa [sr2h2qdeCs] using hst 1 (by simp [sr2h2qdeCs]) 0 (by simp [sr2h2qdeCs])
  · show Prog[sr2h2qcOff (sr2h2qdeCs M cP cR cC) (o + 1) 2]? = _
    simpa [sr2h2qdeCs] using hst 2 (by simp [sr2h2qdeCs]) 0 (by simp [sr2h2qdeCs])
  · show Prog[sr2h2qcOff (sr2h2qdeCs M cP cR cC) (o + 1) 7]? = _
    simpa [sr2h2qdeCs] using hst 7 (by simp [sr2h2qdeCs]) 0 (by simp [sr2h2qdeCs])
  · have h3 := hst 3 (by simp [sr2h2qdeCs])
    simp only [sr2h2qdeCs, List.get_eq_getElem] at h3
    exact h3

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage D1: the final theorem (`ModSr2Hub2PlanQCoreDEdF`)

Prefix `sr2h2qdf`. **`sr2h2qcd_ed_done_pts`**: `type_of% @sr2h2qcd_ed` from the point-data bundle
hypothesis `hPts` (`Sr2h2qdPtsHyp`).
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcd_ed_done_pts
    (hPts : ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ X : Sr2lakptExt, Sr2h2qdPtsHyp M X) :
    stub_pi% @sr2h2qcd_ed.stmt :=
  sr2h2qcd_ed_done_of
    (fun M hM => by
      obtain ⟨X, hX⟩ := hPts M hM
      exact sr2h2qdpt_pts (lt_of_lt_of_le (by norm_num) hM) hX)
    (fun M hM => sr2h2qdrb_rel (lt_of_lt_of_le (by norm_num) hM))
    (fun M hM => sr2h2qdl2_core (lt_of_lt_of_le (by norm_num) hM))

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
# Hub planner core, stage B: the potential procedure meets its contract (`ModSr2Hub2PlanQCoreBPeMt`)

Prefix `sr2h2qcBpt`. `sr2h2qcBpt_meets`: with the head code placed at `o` and the class contracts
at `iC0, iC1`, the procedure at `o` meets the `Sr2h2qcBPreSpec` conclusion with value
`sr2h2qcBPeV` and an explicit time.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The explicit time. -/
noncomputable def sr2h2qcBptT (M n C0 k0 C1 k1 : ℕ) : ℕ :=
  2 * (C0 * (sr2lagNTb (sr2hrdLay M n) + 1) * (Nat.log2 n + 1) ^ k0) +
    2 * (C1 * (sr2lagNTb (sr2hrdLay M n) + 1) * (Nat.log2 n + 1) ^ k1) +
    sr2lakqepT 210 (sr2hrdLay M n).dZ (sr2hrdLay M n).RHO (sr2lagRad (sr2hrdLay M n)) +
    sr2lakqepT 115 (sr2hrdLay M n).dX (sr2hrdLay M n).mF (sr2lagRad (sr2hrdLay M n)) +
    (80 + sr2h2qcBpoT + 10) + 100

theorem sr2h2qcBpt_nInv (lay : Sr2lakLay) (nP : ℕ) : sr2lagNInvS lay nP ≤ 2 ^ lay.US * (nP + 1) := by
  unfold sr2lagNInvS
  exact Nat.mul_le_mul_left _ (by have := Nat.div_le_self nP lay.srcW; omega)

/-- The inputs of the expression are `≤ G`. -/
theorem sr2h2qcBpt_G (M n : ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (pre : List ℕ) :
    sr2lakqiF (sr2hrdLay M n) pre ≤ sr2h2qcBpnG M [n, nP, numR, numI, numJ, 2 ^ w] ∧
    sr2lakqxF (sr2hrdLay M n) pre ≤ sr2h2qcBpnG M [n, nP, numR, numI, numJ, 2 ^ w] ∧
    sr2lagNInvS (sr2hrdLay M n) nP ≤ sr2h2qcBpnG M [n, nP, numR, numI, numJ, 2 ^ w] ∧
    2 ^ (17 * (sr2hrdLay M n).mF) ≤ sr2h2qcBpnG M [n, nP, numR, numI, numJ, 2 ^ w] ∧
    17 ^ (sr2hrdLay M n).dX ≤ sr2h2qcBpnG M [n, nP, numR, numI, numJ, 2 ^ w] ∧
    sr2lakqIDen (sr2hrdLay M n) ≤ sr2h2qcBpnG M [n, nP, numR, numI, numJ, 2 ^ w] ∧
    sr2lakqXDen (sr2hrdLay M n) ≤ sr2h2qcBpnG M [n, nP, numR, numI, numJ, 2 ^ w] := by
  have h1 := sr2h2qcBpb_pi_le (sr2hrdLay M n) pre
  have h2 := sr2h2qcBpb_x_le (sr2hrdLay M n) pre
  have h3 := sr2h2qcBpt_nInv (sr2hrdLay M n) nP
  have e4 : sr2lakqIDen (sr2hrdLay M n) = 17 ^ (sr2hrdLay M n).RHO := rfl
  have e5 : sr2lakqXDen (sr2hrdLay M n) = (17 * 2 ^ 17) ^ (sr2hrdLay M n).mF := rfl
  simp only [sr2h2qcBpnG, List.getD_cons_succ, List.getD_cons_zero] at h1 h2 h3 ⊢
  rw [e4, e5]
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_, ?_, ?_, ?_, ?_⟩
  · iterate 6 refine le_trans ?_ (Nat.le_add_right _ _)
    exact Nat.le_add_left _ _
  · iterate 5 refine le_trans ?_ (Nat.le_add_right _ _)
    exact Nat.le_add_left _ _
  · iterate 4 refine le_trans ?_ (Nat.le_add_right _ _)
    exact Nat.le_add_left _ _
  · iterate 3 refine le_trans ?_ (Nat.le_add_right _ _)
    exact Nat.le_add_left _ _
  · iterate 2 refine le_trans ?_ (Nat.le_add_right _ _)
    exact Nat.le_add_left _ _
  · iterate 1 refine le_trans ?_ (Nat.le_add_right _ _)
    exact Nat.le_add_left _ _
  · exact Nat.le_add_left _ _

/-- Moving the class contract to `Sr2h2qcBpmC`. -/
theorem sr2h2qcBpt_cls {M : ℕ} {P : Program} {i C k : ℕ} {need : List ℕ → Need} {p : ℕ}
    (hc : Sr2h2qcBPreSpec M P i C k need fun n _ _ _ _ _ inst π pre =>
      sr2h2qcBValC M n inst π p pre)
    {lim : Limits} {dp n : ℕ} {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) {pre : List ℕ} {μ : ℕ → ℤ} {FR LAY MT SC : ℕ} (hn : 0 < n)
    (hlen : pre.length ≤ sr2lagND (sr2hrdLay M n)) (hlt : ∀ x ∈ pre, x < sr2lagRad (sr2hrdLay M n))
    (hdig : Sr2lcDigitsAt μ FR pre) (hfr : FR + pre.length ≤ SC)
    (hrec : Seg μ LAY (sr2h2qcBRec M n nP)) (hrl : LAY + (sr2h2qcBRec M n nP).length ≤ SC)
    (hmt : Seg μ MT (sr2lakqMass (sr2hrdLay M n) inst π))
    (hml : MT + (sr2lakqMass (sr2hrdLay M n) inst π).length ≤ SC)
    (hN : (need [n, nP, numR, numI, numJ, 2 ^ w]).Ok lim SC (dp + 1)) :
    Sr2h2qcBpmC lim P i (dp + 1) [(pre.length : ℤ), FR, LAY, MT, SC] μ SC
      (C * (sr2lagNTb (sr2hrdLay M n) + 1) * (Nat.log2 n + 1) ^ k)
      (sr2h2qcBValC M n inst π p pre) := fun μ' hag =>
  hc lim (dp + 1) n inst π pre μ' FR LAY MT SC hn hlen hlt (sr2h2qcBp_dig_move hdig hfr hag) hfr
    (sr2h2qcBp_seg_move hrec hrl hag) hrl (sr2h2qcBp_seg_move hmt hml hag) hml hN

/-- The expression procedure as a `Sr2h2qcBpmC`. -/
theorem sr2h2qcBpt_ex {M n nP : ℕ} {lim : Limits} {P : Program} {o dp : ℕ}
    (hp : P[o + 1]? = some (sr2lnkrexBody 8 7 (o + 2) (o + 3) (o + 4) sr2h2qcBpxE))
    (hdiv : P[o + 2]? = some srDivNatBody) (hpow : P[o + 3]? = some paPow2Body)
    (hlog : P[o + 4]? = some srLog2Body) {μ : ℕ → ℤ} {LAY SC a0 e0 a1 e1 ai ax G : ℕ}
    (hrec : Seg μ LAY (sr2h2qcBRec M n nP)) (hrl : LAY + (sr2h2qcBRec M n nP).length ≤ SC)
    (ha0 : a0 ≤ G) (he0 : e0 ≤ G) (ha1 : a1 ≤ G) (he1 : e1 ≤ G) (hai : ai ≤ G) (hax : ax ≤ G)
    (hs : sr2lagNInvS (sr2hrdLay M n) nP ≤ G ∧ 2 ^ (17 * (sr2hrdLay M n).mF) ≤ G ∧
      17 ^ (sr2hrdLay M n).dX ≤ G ∧ sr2lakqIDen (sr2hrdLay M n) ≤ G ∧
      sr2lakqXDen (sr2hrdLay M n) ≤ G)
    (hsp : SC + (8 + sr2lnkrexDep sr2h2qcBpxE) ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hW : ((10 * (9 * (G + 1) ^ 3 + 1) ^ 5 : ℕ) : ℤ) ≤ lim.word) (hd : dp + 1 < lim.depth) :
    Sr2h2qcBpmC lim P (o + 1) (dp + 1) [(a0 : ℤ), e0, a1, e1, ai, ax, LAY, SC] μ SC
      (80 + sr2h2qcBpoT + 10)
      (sr2lnkreVal 1 5 (sr2h2qcBpxF a0 e0 a1 e1 ai ax (sr2lagNInvS (sr2hrdLay M n) nP)
        (2 ^ (17 * (sr2hrdLay M n).mF)) (17 ^ (sr2hrdLay M n).dX) (sr2lakqIDen (sr2hrdLay M n))
        (sr2lakqXDen (sr2hrdLay M n))) 4) := by
  intro μ' hag
  set args : List ℤ := [(a0 : ℤ), e0, a1, e1, ai, ax, LAY, SC] with hargs
  have hin : ∀ x < SC, sr2lnkrtEdIn SC args μ' x = μ x := fun x hx => by
    unfold sr2lnkrtEdIn sr2lnkrtEdInN
    rw [if_neg (by omega)]; exact hag x hx
  have hm := sr2h2qcBp_mem (sr2h2qcBp_seg_move hrec hrl hin)
  have hmap : args.map Int.toNat = [a0, e0, a1, e1, ai, ax, LAY, SC] := by simp [hargs]
  have hrl' := hrl
  rw [sr2h2qcBp_rec_len] at hrl'
  obtain ⟨hs0, hs1, hs2, hs3, hs4⟩ := hs
  have hok := sr2h2qcBpo_okT (W := lim.word) (S := lim.space) (PB := SC)
    (D := 8 + sr2lnkrexDep sr2h2qcBpxE) (SC := SC) hm ha0 he0 ha1 he1 hai hax hs0 hs1 hs2 hs3 hs4
    (by omega) (by omega) (by omega) hsw hW
  rw [← hmap] at hok
  refine (sr2lnkrex_meets (na := 8) (pb := 7) (PB := SC) (D := 8 + sr2lnkrexDep sr2h2qcBpxE)
    hp hdiv hpow hlog (by simp [hargs]) (by norm_num) (by simp [hargs]) le_rfl hsp hsw hd
    (by simp [hargs]) hok.1).mono (by have := hok.2; omega) fun r μ'' ⟨h1, h2⟩ => ⟨?_, h2⟩
  rw [h1, hmap, sr2h2qcBpx_ev hm]

/-! ## The meets theorem -/

set_option maxHeartbeats 1000000 in
/-- **The potential procedure meets its contract** (explicit need and time). -/
theorem sr2h2qcBpt_meets {M : ℕ} {P : Program} {o iC0 iC1 C0 k0 C1 k1 : ℕ}
    {n0 n1 : List ℕ → Need}
    (hp : P[o]? = some (sr2h2qcBpmMain iC0 iC1 (o + 5) (o + 6) (o + 1)))
    (hEp : P[o + 1]? = some (sr2lnkrexBody 8 7 (o + 2) (o + 3) (o + 4) sr2h2qcBpxE))
    (hdiv : P[o + 2]? = some srDivNatBody) (hpow : P[o + 3]? = some paPow2Body)
    (hlog : P[o + 4]? = some srLog2Body)
    (hPIp : P[o + 5]? = some (sr2lnkrtEdBw 5 4 5 (o + 2) (o + 3) (o + 4) 17
      (.seq sr2lakqepProPI sr2lakqeCore)))
    (hXp : P[o + 6]? = some (sr2lnkrtEdBw 5 4 5 (o + 2) (o + 3) (o + 4) 17
      (.seq sr2lakqepProX sr2lakqeCore)))
    (hc0 : Sr2h2qcBPreSpec M P iC0 C0 k0 n0 fun n _ _ _ _ _ inst π pre =>
      sr2h2qcBValC M n inst π 0 pre)
    (hc1 : Sr2h2qcBPreSpec M P iC1 C1 k1 n1 fun n _ _ _ _ _ inst π pre =>
      sr2h2qcBValC M n inst π 1 pre) :
    ∀ (lim : Limits) (dp n : ℕ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (pre : List ℕ) (μ : ℕ → ℤ) (FR LAY MT SC : ℕ), 0 < n →
    pre.length ≤ sr2lagND (sr2hrdLay M n) → (∀ x ∈ pre, x < sr2lagRad (sr2hrdLay M n)) →
    Sr2lcDigitsAt μ FR pre → FR + pre.length ≤ SC →
    Seg μ LAY (sr2h2qcBRec M n nP) → LAY + (sr2h2qcBRec M n nP).length ≤ SC →
    Seg μ MT (sr2lakqMass (sr2hrdLay M n) inst π) →
    MT + (sr2lakqMass (sr2hrdLay M n) inst π).length ≤ SC →
    (sr2h2qcBpnNeed M n0 n1 [n, nP, numR, numI, numJ, 2 ^ w]).Ok lim SC dp →
    Meets lim P o dp [(pre.length : ℤ), (FR : ℤ), (LAY : ℤ), (MT : ℤ), (SC : ℤ)] μ
      (sr2h2qcBptT M n C0 k0 C1 k1)
      fun res μ' => res = (sr2h2qcBPeV M n inst π pre : ℤ) ∧ ∀ a < SC, μ' a = μ a := by
  intro lim dp n numR numI numJ w nP inst π pre μ FR LAY MT SC hn hlen hlt hdig hfr hrec hrl hmt
    hml hN
  obtain ⟨hNw, hNc, hNs, hNd⟩ := hN
  simp only [sr2h2qcBpnNeed, List.getD_cons_zero] at hNw hNc hNd
  have hcw : ∀ x : ℕ, x ≤ (n0 [n, nP, numR, numI, numJ, 2 ^ w]).word +
      (n1 [n, nP, numR, numI, numJ, 2 ^ w]).word +
      sr2h2qcBpnWPI (sr2hrdLay M n) + sr2h2qcBpnWX (sr2hrdLay M n) + 2 ^ 22 +
      10 * (9 * (sr2h2qcBpnG M [n, nP, numR, numI, numJ, 2 ^ w] + 1) ^ 3 + 1) ^ 5 →
      (x : ℤ) ≤ lim.word := fun x hx => le_trans (Nat.cast_le.2 hx) hNw
  have hN0 : (n0 [n, nP, numR, numI, numJ, 2 ^ w]).Ok lim SC (dp + 1) :=
    ⟨hcw _ (by omega), by omega, hNs, by omega⟩
  have hN1 : (n1 [n, nP, numR, numI, numJ, 2 ^ w]).Ok lim SC (dp + 1) :=
    ⟨hcw _ (by omega), by omega, hNs, by omega⟩
  have hFR : FR + ([] : List ℕ).length ≤ SC := by simp; omega
  have hC0 := sr2h2qcBpt_cls hc0 inst π hn hlen hlt hdig hfr hrec hrl hmt hml hN0
  have hC1 := sr2h2qcBpt_cls hc1 inst π hn hlen hlt hdig hfr hrec hrl hmt hml hN1
  have hC0e : Sr2h2qcBpmC lim P iC0 (dp + 1) [(0 : ℤ), FR, LAY, MT, SC] μ SC _ _ :=
    sr2h2qcBpt_cls (pre := []) hc0 inst π hn (by simp) (by simp) (fun s hs => by simp at hs) hFR
      hrec hrl hmt hml hN0
  have hC1e : Sr2h2qcBpmC lim P iC1 (dp + 1) [(0 : ℤ), FR, LAY, MT, SC] μ SC _ _ :=
    sr2h2qcBpt_cls (pre := []) hc1 inst π hn (by simp) (by simp) (fun s hs => by simp at hs) hFR
      hrec hrl hmt hml hN1
  have hrl' := hrl
  rw [sr2h2qcBp_rec_len] at hrl'
  have hLAY : LAY + (sr2lakqLay (sr2hrdLay M n)).length ≤ SC := by
    rw [sr2h2qcBp_lay_len]; omega
  have hlay : ∀ μ' : ℕ → ℤ, (∀ a < SC, μ' a = μ a) → Seg μ' LAY (sr2lakqLay (sr2hrdLay M n)) :=
    fun μ' hag => (seg_append.1 (sr2h2qcBp_seg_move hrec hrl hag)).1
  have hOPI : sr2lakqepOkPI (sr2hrdLay M n) pre FR SC lim.word lim.space :=
    ⟨hfr, by omega, hNs, hlt, hcw (sr2h2qcBpnWPI (sr2hrdLay M n)) (by omega)⟩
  have hOX : sr2lakqepOkX (sr2hrdLay M n) pre FR SC lim.word lim.space := by
    refine ⟨⟨hfr, by omega, hNs, hlt, hcw (sr2h2qcBpnWX (sr2hrdLay M n)) (by omega)⟩, ?_⟩
    have := hcw (2 ^ 22) (by omega)
    push_cast at this; exact this
  have hPI : Sr2h2qcBpmC lim P (o + 5) (dp + 1) [(pre.length : ℤ), FR, LAY, MT, SC] μ SC _
      (sr2lakqiF (sr2hrdLay M n) pre) := fun μ' hag =>
    sr2lakqep_pi_meets hPIp hdiv hpow hlog (sr2h2qcBp_dig_move hdig hfr hag) (hlay μ' hag) hLAY
      hOPI (by omega)
  have hX : Sr2h2qcBpmC lim P (o + 6) (dp + 1) [(pre.length : ℤ), FR, LAY, MT, SC] μ SC _
      (sr2lakqxF (sr2hrdLay M n) pre) := fun μ' hag =>
    sr2lakqep_x_meets hXp hdiv hpow hlog (sr2h2qcBp_dig_move hdig hfr hag) (hlay μ' hag) hLAY
      hOX (by omega)
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := sr2h2qcBpt_G M n inst π pre
  have hE := sr2h2qcBpt_ex (M := M) (n := n) (nP := nP) (o := o) (dp := dp) hEp hdiv hpow hlog
    (μ := μ) hrec hrl (sr2h2qcBpn_valC_le M n inst π 0 (by norm_num) pre)
    (sr2h2qcBpn_valC_le M n inst π 0 (by norm_num) [])
    (sr2h2qcBpn_valC_le M n inst π 1 (by norm_num) pre)
    (sr2h2qcBpn_valC_le M n inst π 1 (by norm_num) []) g1 g2 ⟨g3, g4, g5, g6, g7⟩
    (by omega) hNs (hcw _ (by omega)) (by omega)
  refine (sr2h2qcBpm_meets hp hC0 hC0e hC1 hC1e hPI hX hE (by omega)
    (le_trans (by positivity) hNs)).mono (by unfold sr2h2qcBptT; omega)
    fun r μ' ⟨h1, h2⟩ => ⟨?_, h2⟩
  rw [h1]
  unfold sr2h2qcBPeV
  rw [sr2h2qcBp_F_eq]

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
# Hub planner core, stage B: the potential library (`ModSr2Hub2PlanQCoreBPeLib`)

Prefix `sr2h2qcBpl`. **`sr2h2qcB_pe_of`**: the class-test libraries (the statement of
`sr2h2qcB_cls`) give the potential library (the statement of `sr2h2qcB_pe`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The time constant. -/
noncomputable def sr2h2qcBplC (M C0 C1 : ℕ) : ℕ :=
  2 * C0 + 2 * C1 + 2 * sr2h2qcBpnK (sr2h2qcBpA M) (sr2h2qcBppR0 M) + 10190

theorem sr2h2qcBpl_time {M : ℕ} (hM : 0 < M) (n C0 k0 C1 k1 : ℕ) :
    sr2h2qcBptT M n C0 k0 C1 k1 ≤
      sr2h2qcBplC M C0 C1 * (sr2lagNTb (sr2hrdLay M n) + 1) * (Nat.log2 n + 1) ^ (k0 + k1 + 2) := by
  set L := Nat.log2 n + 1 with hL
  set N := sr2lagNTb (sr2hrdLay M n) with hN
  set K := sr2h2qcBpnK (sr2h2qcBpA M) (sr2h2qcBppR0 M) with hK
  have hL1 : 1 ≤ L := by omega
  have hA : ∀ b, b ≤ sr2h2qcBpA M → sr2hplNB M n * b ≤ sr2h2qcBpA M * L := fun b hb =>
    (sr2h2qcBpb_lin_le hM n b).trans (Nat.mul_le_mul_right _ hb)
  have h17 := sr2h2qcBp_17le M n
  have hTI := sr2h2qcBpn_qeT (tp := 210) (d := (sr2hrdLay M n).dZ)
    (R := (sr2hrdLay M n).RHO) (a := sr2h2qcBpA M) (R0 := sr2h2qcBppR0 M) (N := N) hL1
    (by rw [sr2h2qcBpp_dZ]; exact hA _ (by unfold sr2h2qcBpA; omega))
    (by rw [sr2h2qcBpp_RHO]; exact hA _ (by unfold sr2h2qcBpA; omega))
    (sr2h2qcBpp_rad_le M n) h17.1 le_rfl
  have hTX := sr2h2qcBpn_qeT (tp := 115) (d := (sr2hrdLay M n).dX)
    (R := (sr2hrdLay M n).mF) (a := sr2h2qcBpA M) (R0 := sr2h2qcBppR0 M) (N := N) hL1
    (by rw [sr2h2qcBpp_dX]; exact hA _ (by unfold sr2h2qcBpA; omega))
    (by rw [sr2h2qcBpp_mF]; exact hA _ (by unfold sr2h2qcBpA; omega))
    (sr2h2qcBpp_rad_le M n) h17.2 (by norm_num)
  set X := (N + 1) * L ^ (k0 + k1 + 2) with hX
  have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hp : ∀ j, j ≤ k0 + k1 + 2 → (N + 1) * L ^ j ≤ X := fun j hj =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1 hj)
  have e0 : C0 * (N + 1) * L ^ k0 ≤ C0 * X := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ (hp _ (by omega))
  have e1 : C1 * (N + 1) * L ^ k1 ≤ C1 * X := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ (hp _ (by omega))
  have e2 : K * (N + 1) * L ^ 2 ≤ K * X := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ (hp _ (by omega))
  rw [← hK] at hTI hTX
  have e3 : 10190 ≤ 10190 * X := by omega
  have hsum : sr2h2qcBptT M n C0 k0 C1 k1 ≤
      2 * (C0 * X) + 2 * (C1 * X) + K * X + K * X + 10190 * X := by
    unfold sr2h2qcBptT sr2h2qcBpoT
    rw [← hN, ← hL]
    omega
  calc sr2h2qcBptT M n C0 k0 C1 k1 ≤ 2 * (C0 * X) + 2 * (C1 * X) + K * X + K * X + 10190 * X :=
        hsum
    _ = sr2h2qcBplC M C0 C1 * X := by unfold sr2h2qcBplC; rw [← hK]; ring
    _ = sr2h2qcBplC M C0 C1 * (N + 1) * L ^ (k0 + k1 + 2) := by rw [hX]; ring

/-- **The potential library from the class-test libraries.** -/
theorem sr2h2qcB_pe_of (hcls : Sr2h2qcBpCls) : stub_pi% @sr2h2qcB_pe.stmt := by
  intro M hM
  have hM0 : 0 < M := by omega
  obtain ⟨c0, e0, C0, k0, n0, hn0, h0⟩ := hcls M hM 0 (by norm_num)
  obtain ⟨c1, e1, C1, k1, n1, hn1, h1⟩ := hcls M hM 1 (by norm_num)
  refine ⟨sr2h2qcBpCode c0 c1 e0 e1, 0, sr2h2qcBplC M C0 C1, k0 + k1 + 2,
    sr2h2qcBpnNeed M n0 n1, sr2h2qcBpn_poly hM0 hn0 hn1, fun Prog o hat => ?_⟩
  obtain ⟨hH, ha0, ha1⟩ := sr2h2qcBp_at hat
  have hm := sr2h2qcBpt_meets (M := M) (P := Prog) (o := o) (hH 0 (by norm_num))
    (hH 1 (by norm_num)) (hH 2 (by norm_num)) (hH 3 (by norm_num)) (hH 4 (by norm_num))
    (hH 5 (by norm_num)) (hH 6 (by norm_num)) (h0 Prog _ ha0) (h1 Prog _ ha1)
  intro lim dp n numR numI numJ w nP inst π pre μ FR LAY MT SC hn hlen hlt hdig hfr hrec hrl hmt
    hml hN
  rw [Nat.add_zero]
  exact (hm lim dp n inst π pre μ FR LAY MT SC hn hlen hlt hdig hfr hrec hrl hmt hml hN).mono
    (sr2h2qcBpl_time hM0 n C0 k0 C1 k1) fun _ _ h => h

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Stage C1, the root frame: the library (`ModSr2Hub2PlanQCoreCFrLb`)

Prefix `sr2h2qccf`. `sr2h2qcc_fr_done_of`: the stage library from the point-data bundle hypothesis
`∀ M, 10^98 ≤ M → ∃ X, Sr2h2qccfPts M X`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The need of the stage. -/
def sr2h2qccfNeed (Aw ew Ac ec : ℕ) (ps : List ℕ) : Need :=
  ⟨Aw * (ps.getD 0 0 + 1) ^ ew, Ac * (ps.getD 0 0 + 1) ^ ec, 30⟩

/-- The extent of the stage. -/
def sr2h2qccfExt (Ax ex : ℕ) (ps : List ℕ) : ℕ := Ax * (ps.getD 0 0 + 1) ^ ex

theorem sr2h2qccf_pb_le (A e : ℕ) (ps : List ℕ) :
    A * (ps.getD 0 0 + 1) ^ e ≤ polyBound A e ps := by
  have h := sr2h2qdn_head ps
  unfold polyBound
  have h1 : (ps.getD 0 0 + 1) ^ e ≤ (ps.map (· + 1)).prod ^ e := Nat.pow_le_pow_left h e
  have h2 : A ≤ 2 ^ A := Nat.lt_two_pow_self.le
  exact Nat.mul_le_mul h2 h1

theorem sr2h2qccf_need_poly (Aw ew Ac ec : ℕ) : PolyNeedN (sr2h2qccfNeed Aw ew Ac ec) :=
  sr2h2qdp_mk ⟨Aw, ew, fun ps => sr2h2qccf_pb_le Aw ew ps⟩ ⟨Ac, ec, fun ps => sr2h2qccf_pb_le Ac ec ps⟩
    (sr2h2qdp_const 30)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- **The library**, from the point-data bundle. -/
theorem sr2h2qcc_fr_done_of (hpts : ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ X, Sr2h2qccfPts M X) :
    ∀ M : ℕ, 10 ^ 98 ≤ M → Sr2h2qcLib (Sr2h2qccSpecFr M) := by
  intro M hM
  have hM0 : 0 < M := by omega
  obtain ⟨X, hX⟩ := hpts M hM
  obtain ⟨c0, N1, hSz⟩ := sr2h2qccd_sz hM
  obtain ⟨AX, eX, hXsz⟩ := hX.size
  obtain ⟨Ct, kt, htime⟩ := sr2h2qccft_time hM hX
  obtain ⟨C1, k1, hbT⟩ := sr2h2qccf_bodyT_le (sr2h2qcBlC M)
  obtain ⟨Ac, ec, hc⟩ := sr2h2qccf_fc_pb hM0 AX eX c0
  obtain ⟨Aw, ew, hw⟩ := sr2h2qccf_fw_pb hM0
  obtain ⟨Ax, ex, hx⟩ := sr2h2qccf_fx_pb hM0
  refine ⟨sr2h2qccfCode M X, 0, N1, C1 + Ct, max k1 kt, 27 / 10, sr2h2qccfNeed Aw ew Ac ec,
    sr2h2qccfExt Ax ex, sr2h2qccf_need_poly Aw ew Ac ec, ⟨Ax, ex, fun ps => sr2h2qccf_pb_le Ax ex ps⟩,
    by norm_num, by norm_num, ?_⟩
  intro Prog o hAt planNeed E hOk d nPools POOL_IN BASE p μ0 hpre hBASE
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, hcode⟩ := sr2h2qccf_at hAt
  have hLayAt := sr2h2qccf_lay_at hcode
  intro μ RA RB A φ ctx hnd
  obtain ⟨⟨hlow, hAok, hA5, hAloc⟩, hRAB, hpe, hBloc⟩ := ctx
  have hndp : 0 < (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).nd :=
    sr2h2qdnd_pos _ (sr2hpl_nB_pos hM0 E.x.n)
  obtain ⟨SUB, SRK, FR, h7, h8, h9, h9', h10, hsub, hsrk, hrk, hdig, aTC, aBA, aRA, aSU, aSR, aFR,
    hTC32⟩ := sr2h2qccf_ctx hOk hpre hBASE ⟨⟨hlow, hAok, hA5, hAloc⟩, hRAB, hpe, hBloc⟩ hndp
  have hargs : sr2h2qcArgs E nPools POOL_IN BASE [RA, RB] =
      [(E.ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ), (BASE : ℤ), (RA : ℤ), (RB : ℤ)] := by
    simp [sr2h2qcArgs]
  rw [hargs]
  have hn : 0 < E.x.n := A.hn
  have hs : 0 < A.nSub := Nat.pos_of_ne_zero fun h => by
    have := (A.sub ⟨0, A.hn⟩).isLt; omega
  have hs64 : A.nSub ≤ 64 * E.x.n := sr2h2qdq_nSub_le hAok
  have hSLn : sr2hpySL E.x.n ≤ E.x.n := sr2h2qccf_pow_le E.x.n hn
  have hSLp : 0 < sr2hpySL E.x.n := sr2hpySL_pos _
  have hJn : sr2hpySL E.x.n * A.nSub ≤ E.x.n * A.nSub := Nat.mul_le_mul_right _ hSLn
  have hLR := sr2h2qcBp_rec_len M E.x.n A.nSub
  have hnd' : (sr2h2qccfNeed Aw ew Ac ec [E.x.n, E.x.q, E.x.K]).Ok E.lim (RB + 3) (d + 3) := hnd
  have hNw := hnd'.word
  have hNc := hnd'.cells
  have hNs := hnd'.space
  have hNd := hnd'.depth
  simp only [sr2h2qccfNeed, List.getD_cons_zero] at hNw hNc hNd
  have hcw := hw E.x.n A.nSub hs64
  have hcc := hc E.x.n A.nSub hs64
  have hcx := hx E.x.n A.nSub hs64
  have hQmono : sr2h2qccfnQs M E.x.n A.nSub (sr2hpySL E.x.n * A.nSub) (AX * (E.x.n + 1) ^ eX) +
      sr2h2qccfnQw M E.x.n A.nSub (sr2hpySL E.x.n * A.nSub) (AX * (E.x.n + 1) ^ eX) ≤
      sr2h2qccfnQT M AX eX E.x.n A.nSub :=
    Nat.add_le_add (sr2h2qccfn_Qs_mono M _ _ _ hJn) (sr2h2qccfn_Qw_mono M _ _ _ hJn)
  have hnn : E.x.n ≤ E.x.n * E.x.n := Nat.le_mul_self _
  unfold sr2h2qccfFC sr2h2qccfFX at hcc
  unfold sr2h2qccfFX at hcx
  have hnMid := (hSz N1 planNeed E le_rfl hOk nPools p A φ hAok hpe).2.1
  unfold sr2h2qccfDD at hcc
  have hA2 : E.x.n * (sr2hpySL E.x.n * A.nSub) ≤ E.x.n * (E.x.n * A.nSub) :=
    Nat.mul_le_mul_left _ hJn
  obtain ⟨OUT, hOUT⟩ : ∃ OUT, OUT = RB + 21 := ⟨_, rfl⟩
  obtain ⟨POOL, hPOOL⟩ : ∃ POOL, POOL = OUT + (18 + sr2h2qccfkCm M + 3 * (E.x.n * A.nSub) +
    E.x.n * (sr2hpySL E.x.n * A.nSub)) := ⟨_, rfl⟩
  obtain ⟨LAY, hLAY⟩ : ∃ LAY, LAY = POOL + sr2hpySL E.x.n * A.nSub := ⟨_, rfl⟩
  obtain ⟨LR, hLRd⟩ : ∃ LR, LR = (sr2h2qcBRec M E.x.n A.nSub).length := ⟨_, rfl⟩
  obtain ⟨SC, hSC⟩ : ∃ SC, SC = LAY + LR := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = SC + E.x.n * E.x.n := ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ PB, PB = H + 6 := ⟨_, rfl⟩
  have hLR' : LR = 33 + 18 * (sr2hrdLay M E.x.n).nB := by rw [hLRd, hLR]; ring
  have hPBle : PB ≤ RB + 3 + (Ax * (E.x.n + 1) ^ ex) := by omega
  have hcells : PB + (5 + sr2lnkrexDep sr2h2qccfME) ≤ E.lim.space := by omega
  have hlay_ok : (sr2h2qcBlNeed M [E.x.n, A.nSub]).Ok E.lim LAY (d + 3 + 1) := by
    refine ⟨?_, ?_, hNs, ?_⟩
    · have h1 : (sr2h2qcBlNeed M [E.x.n, A.nSub]).word ≤ Aw * (E.x.n + 1) ^ ew := by
        unfold sr2h2qccfFW at hcw; omega
      exact le_trans (by exact_mod_cast h1) hNw
    · omega
    · simp only [sr2h2qcBlNeed]; omega
  have hLay : ∀ μ1 : ℕ → ℤ, Meets E.lim Prog (o + 10 + 54) (d + 3 + 1)
      [(E.x.n : ℤ), (A.nSub : ℤ), (LAY : ℤ)] μ1 (sr2h2qcBlT M E.x.n A.nSub)
      (fun r μ' => r = ((LAY + LR : ℕ) : ℤ) ∧ Seg μ' LAY (sr2lakqLay (sr2hrdLay M E.x.n)) ∧
        ∀ a < LAY, μ' a = μ1 a) := fun μ1 => by
    refine (sr2h2qcBl_meets hM0 hLayAt E.lim (d + 3 + 1) E.x.n A.nSub LAY μ1 hn hlay_ok).mono le_rfl
      fun r μ' ⟨h1, h2, h3⟩ => ⟨by rw [h1, hLRd], sr2h2qda_seg_prefix M E.x.n A.nSub h2, h3⟩
  have hTL := sr2h2qcBl_T_le hM0 E.x.n A.nSub
  have hnB := sr2h2qcBf_nB_le (M := M) (n := E.x.n) hM0
  have hJmax : sr2hpySL E.x.n * A.nSub ≤ sr2h2qccfhJmax E.x.n := by
    have h1 := hAok.hnSub
    unfold sr2h2qccfhJmax
    have h2 : 2 ^ (Nat.log2 E.x.n * 799647887 / 2500000000) * 2 ^ (Nat.log2 E.x.n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)
        ≤ 2 ^ (Nat.log2 E.x.n * 100000001 / 10 ^ 8) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    calc sr2hpySL E.x.n * A.nSub
        ≤ 2 ^ (Nat.log2 E.x.n * 799647887 / 2500000000) *
          (64 * 2 ^ (Nat.log2 E.x.n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)) := Nat.mul_le_mul le_rfl h1
      _ = 64 * (2 ^ (Nat.log2 E.x.n * 799647887 / 2500000000) *
          2 ^ (Nat.log2 E.x.n * 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h2
  have hTT := htime E.x.n A.nSub (sr2hpySL E.x.n * A.nSub) (sr2lagGrp (φ : Sr2lakDig (sr2hrdLay M E.x.n))).length
    (sr2lakrftF M (φ : Sr2lakDig (sr2hrdLay M E.x.n)) E.x.n
      (sr2hreP (SL := sr2hpySL E.x.n) (nSub := A.nSub))).Φ.length hn hs64 hJmax
    (sr2h2qccfk_G _) (sr2h2qccfk_phi hM _ _ _)
  have hTop : ∃ menu : List (List IncFactor × ℕ), ∀ μ4 : ℕ → ℤ,
      Sr2lcDigitsAt μ4 FR (sr2lcDigits φ) → Seg μ4 LAY (sr2lakqLay (sr2hrdLay M E.x.n)) →
      (∀ j : Fin (sr2hpySL E.x.n * A.nSub), μ4 (POOL + j.val) =
        ((sr2hreP (SL := sr2hpySL E.x.n) (nSub := A.nSub) j).val : ℤ)) →
      Meets E.lim Prog (o + 10 + 1) (d + 3 + 1) [(E.x.n : ℤ), (A.nSub : ℤ),
        ((sr2hpySL E.x.n * A.nSub : ℕ) : ℤ), (POOL : ℤ), (FR : ℤ), (LAY : ℤ),
        ((sr2hrdLay M E.x.n).t : ℤ), (OUT : ℤ), (SC : ℤ)] μ4 (sr2plBudget Ct kt (27 / 10) E.x.n)
        (fun res μ' => sr2lakrftBPost M (φ : Sr2lakDig (sr2hrdLay M E.x.n)) E.x.n
          (sr2hreP (SL := sr2hpySL E.x.n) (nSub := A.nSub)) menu OUT μ4 μ' res) := by
    obtain ⟨Ie, hIe⟩ : ∃ Ie, Ie = sr2lakrfiIe (sr2h2qccfnMi M) (sr2h2qccfnGG M) (sr2h2qccfnBi M)
      (sr2lagGrp (φ : Sr2lakDig (sr2hrdLay M E.x.n))).length
      (fun g => (sr2lagGTy (φ : Sr2lakDig (sr2hrdLay M E.x.n)) g).1)
      (sr2lagKK (φ : Sr2lakDig (sr2hrdLay M E.x.n))) := ⟨_, rfl⟩
    obtain ⟨ent, hent⟩ : ∃ ent, ent = sr2lagEnt (sr2hrdLay M E.x.n) M
      (φ : Sr2lakDig (sr2hrdLay M E.x.n)) := ⟨_, rfl⟩
    have hmenu : (List.replicate Ie ent ++ [ent])[Ie]? = some ent := by
      rw [List.getElem?_append_right (by simp)]; simp
    refine ⟨List.replicate Ie ent ++ [ent], fun μ4 hdig4 hseg4 hpool4 => ?_⟩
    have hQ3 : SC + sr2h2qccfnQs M E.x.n A.nSub (sr2hpySL E.x.n * A.nSub) (AX * (E.x.n + 1) ^ eX) +
        sr2h2qccfnQw M E.x.n A.nSub (sr2hpySL E.x.n * A.nSub) (AX * (E.x.n + 1) ^ eX) ≤
        E.lim.space := by omega
    have hXQ := hXsz E.x.n A.nSub (sr2hpySL E.x.n * A.nSub) hs64
      (le_trans hJn (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    have aFR' : FR + sr2lagND (sr2hrdLay M E.x.n) ≤ RB + 3 := aFR
    have hS' : SC + sr2h2qccfnQs M E.x.n A.nSub (sr2hpySL E.x.n * A.nSub) (AX * (E.x.n + 1) ^ eX) ≤
        E.lim.space := by omega
    have h100 : (100 : ℤ) ≤ E.lim.word :=
      le_trans (by exact_mod_cast (show 100 ≤ Aw * (E.x.n + 1) ^ ew from
        le_trans (by unfold sr2h2qccfFW; omega) hcw)) hNw
    obtain ⟨limT, hlimT⟩ : ∃ l : Limits, l = ⟨E.lim.word, SC + sr2h2qccfnQs M E.x.n A.nSub
        (sr2hpySL E.x.n * A.nSub) (AX * (E.x.n + 1) ^ eX), E.lim.depth⟩ := ⟨_, rfl⟩
    have hlw : limT.word = E.lim.word := by rw [hlimT]
    have hls : limT.space = SC + sr2h2qccfnQs M E.x.n A.nSub (sr2hpySL E.x.n * A.nSub)
      (AX * (E.x.n + 1) ^ eX) := by rw [hlimT]
    have hld : limT.depth = E.lim.depth := by rw [hlimT]
    have htop := sr2h2qccf_top (M := M) hM hn hJn
      (lim := limT) (d := d + 3 + 1) (X := X) hX.spec
      (φ : Sr2lakDig (sr2hrdLay M E.x.n)) (sr2hreP (SL := sr2hpySL E.x.n) (nSub := A.nSub))
      (List.replicate Ie ent ++ [ent]) (μ := μ4) (POOL := POOL) (FR := FR) (LAY := LAY) (SC := SC)
      (OUT := OUT) (XQ := AX * (E.x.n + 1) ^ eX) (P := Prog) (Lc := sr2h2qcBlCode M) (b := o + 10)
      hcode (by rw [hld]; omega)
      ⟨by rw [hls, hlw]; push_cast; omega, by rw [hlw]; exact h100⟩
      hdig4 hseg4 hpool4 (by omega) (by omega) (by omega) (by omega) hXQ (by subst hIe hent; exact hmenu)
      hls.symm.le (by rw [hls, hlw]; push_cast; omega)
    exact (sr2h2qccf_meets_mono (lim := limT) (lim' := E.lim) hlw.le (hls ▸ hS') hld.le htop).mono_time hTT
  have hbody := sr2h2qccf_body_meets (M := M) hM A φ (P := Prog) (p := o) (d := d + 3)
    (x := sr2h2qccfIxAt o) (hp := q0) (hlog := q1) (hdiv := q2) (hpow := q3) (hcp := q4)
    (hmax := q5) (hPF := q8) (hEP := q6) (hMF := q9) (hEM := q7) (h7 := h7) (h8 := h8) (h9 := h9)
    (h9' := h9') (h10 := h10) (hsub := hsub) (hsrk := hsrk) (hrk := hrk) (hdig := hdig)
    (hnd := rfl) (aTC := aTC) (aBA := aBA) (aRA := aRA) (aSU := aSU) (aSR := aSR) (aFR := aFR)
    (hOUT := hOUT) (hPOOL := hPOOL) (hLAY := hLAY) (hSC := hSC) (hH := hH) (hPB := hPB)
    (hLay := hLay) (hTop := hTop) (POOL_IN := POOL_IN) (TT := sr2plBudget Ct kt (27 / 10) E.x.n) (D1 := 5 + sr2lnkrexDep sr2h2qccfPE)
    (D2 := 5 + sr2lnkrexDep sr2h2qccfME) (hD1 := le_rfl) (hD2 := le_rfl) (hsp1 := by omega)
    (hsp2 := by omega) (hstd := hNs) (hd := by omega)
    (hW := le_trans (by exact_mod_cast (show _ ≤ Aw * (E.x.n + 1) ^ ew from
      le_trans (by
        unfold sr2h2qccfFW
        have := sr2h2qccf_pow_le E.x.n hn
        have h2 : Nat.log2 E.x.n ≤ E.x.n := by
          have := @Nat.lt_two_pow_self (Nat.log2 E.x.n)
          have := Nat.log2_self_le (show E.x.n ≠ 0 by omega)
          omega
        have h3 := Nat.mul_le_mul_right 799647887 h2
        generalize 2 ^ (Nat.log2 E.x.n * 799647887 / 2500000000) = pw at this ⊢
        omega) hcw)) hNw)
    (hmidV := by omega) (ext := Ax * (E.x.n + 1) ^ ex) (hext := hPBle)
  refine Meets.mono_time hbody ?_
  exact hbT Ct kt E.x.n A.nSub _ _ _ _ hn hs64 hTL le_rfl hnB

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
# W16(a) affine kind RAM, wEdges: the final assembly (`ModSr2LayAffineKindRamEdDoneH19`)

Prefix `sr2lake9`.
The layout writer
(`sr2lake0_layw_done`), REL (`sr2lake4_rel_done`), the estimator (`sr2laktr_math_done`), the
etup writer (`sr2lkrgEt_goal`) and the group writer (`sr2lkrgWE_goal`) are used as proved.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lake2_ed_done_of (S : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m)
    (hF : Sr2StepFBound S) (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S)
    (hFr : ∃ n0, ∀ n ≥ n0, Sr2lakBig L n → Nonempty (Sr2lake2Pkg S L n (sr2lake2FrF S L n)))
    (hPts : ∃ n0, ∀ n ≥ n0, Sr2lakBig L n → ∃ X : Sr2lakptExt, Sr2lakptExtOK X ∧
      Sr2lake9PtB S L n X) :
    ∃ n0, ∀ n ≥ n0, Sr2lakBig L n → Nonempty (Sr2lake2Pkg S L n (sr2lake2EdF S L n)) := by
  obtain ⟨n1, h1⟩ := hFr
  obtain ⟨n2, h2⟩ := hPts
  obtain ⟨n3, h3⟩ := sr2lake0_layw_done S L hk hL hset har hlam hbd
  obtain ⟨n4, h4⟩ := sr2lake4_rel_done S L hk hL hset har hlam hbd
  obtain ⟨n5, h5⟩ := sr2laktr_math_done S L hk hL hset har hlam hbd
  obtain ⟨n6, h6⟩ := sr2lakzw_bw24 hk hL
  refine ⟨max n1 (max n2 (max n3 (max n4 (max n5 n6)))), fun n hn hBig => ?_⟩
  have hn1 : n ≥ n1 := le_trans (le_max_left _ _) hn
  have hn2 : n ≥ n2 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : n ≥ n3 :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn4 : n ≥ n4 :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
  have hn5 : n ≥ n5 :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hn
  have hn6 : n ≥ n6 :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hn
  obtain ⟨pkF⟩ := h1 n hn1 hBig
  obtain ⟨QL⟩ := h3 n hn3 hBig
  obtain ⟨relCode, relNeed, relT, hrneed, hrspec, hrshape⟩ := h4 n hn4 hBig
  obtain ⟨X, hXok, hXB⟩ := h2 n hn2 hBig
  obtain ⟨codeE, CEt, hEt⟩ := sr2lkrgEt_goal
  obtain ⟨codeW, CW, hW⟩ := sr2lkrgWE_goal
  have hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack := by have := h6 n hn6; linarith
  exact sr2lake9_pkg ⟨pkF, QL, relCode, relNeed, relT, hrneed, hrspec, hrshape, X,
    sr2lakptCore_meets X hXok, hXB, codeE, CEt, hEt, codeW, CW, hW⟩ hk hL hset hF har hbig hBig
    (h5 n hn5 hBig)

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
# AT13d: cap form of the core time and the cost of a ceiling (prefix `sr2lakat13`)

* `sr2lakat13_CT_le`: `sr2lkrtaCT nE m nP nI A nT cR cJ <= 5000 (nE + 1 + MX + nP) + 30000 P` from the five count bounds of
  `Sr2lakat10Cnt` (as naturals `<= P`) and `(m+1)(log m + 1) <= MX`.
* `sr2lakat13_cost_ceil`: `Sr2lake2Cost S L n (fun eta N es => ceil (sr2lakat10P S L n eta N es))`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2lakat13_CT_le {nE m nP nI A nT MX P : ℕ} {cR cJ : ℕ → ℕ}
    (hm : (m + 1) * (Nat.log 2 m + 1) ≤ MX) (h1 : nT ≤ P) (h2 : ∑ τ ∈ range nT, cR τ ≤ P)
    (h4 : ∑ τ ∈ range nT, cR τ * cJ τ ≤ P) (h5 : nI * ∑ τ ∈ range nT, (cJ τ + 1) ≤ P)
    (h6 : A * ∑ τ ∈ range nT, cR τ ≤ P) :
    sr2lkrtaCT nE m nP nI A nT cR cJ ≤ 5000 * (nE + 1 + MX + nP) + 30000 * P := by
  have hU : ∑ τ ∈ range nT, 6000 * sr2lkrtaU nI A (cR τ) (cJ τ) =
      6000 * (nI * ∑ τ ∈ range nT, (cJ τ + 1) + ∑ τ ∈ range nT, cR τ * cJ τ +
        A * ∑ τ ∈ range nT, cR τ + ∑ τ ∈ range nT, cR τ + nT) := by
    have e : ∀ τ, 6000 * sr2lkrtaU nI A (cR τ) (cJ τ) =
        6000 * (nI * (cJ τ + 1) + cR τ * cJ τ + A * cR τ + cR τ + 1) := fun τ => by
      unfold sr2lkrtaU; ring
    simp only [e, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, card_range,
      smul_eq_mul, mul_one]
  unfold sr2lkrtaCT
  rw [hU]
  have : 5000 * (nE + 1 + (m + 1) * (Nat.log 2 m + 1) + nP) ≤ 5000 * (nE + 1 + MX + nP) := by omega
  omega

section Ceil

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (n : ℕ)

theorem sr2lakat13_cost_ceil (hset : Sr2StepSetup S L) :
    Sr2lake2Cost S L n (fun η N es => ⌈sr2lakat10P S L n η N es⌉₊) := by
  intro η hη hηm
  refine ⟨1, |sr2lakat10C L n| + 1, 0, by positivity, fun N es hN hdom => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hr := sr2lake8_r_nonneg (L := L) n hset hdom η hη
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (((sr2fsF (S.st (es.map (srExchRate N))) -
      S.d (es.map (srExchRate N)) + sr2lakKη L n * η : ℚ)) : ℝ) :=
    Real.one_le_rpow hN1 (by exact_mod_cast hr)
  unfold sr2lcPow
  simp only [pow_zero, mul_one]
  unfold sr2lakat10P sr2lcPow
  simp only [pow_zero, mul_one]
  set X := (N : ℝ) ^ (((sr2fsF (S.st (es.map (srExchRate N))) -
      S.d (es.map (srExchRate N)) + sr2lakKη L n * η : ℚ)) : ℝ)
  have hab := neg_abs_le (sr2lakat10C L n)
  have hab' := le_abs_self (sr2lakat10C L n)
  have hC0 := abs_nonneg (sr2lakat10C L n)
  by_cases hP : 0 ≤ sr2lakat10C L n * X
  · have := Nat.ceil_lt_add_one hP
    nlinarith
  · have : ⌈sr2lakat10C L n * X⌉₊ = 0 := Nat.ceil_eq_zero.2 (by linarith)
    rw [this]; simp; nlinarith

end Ceil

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


set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2lakat14_space {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (lab : Sr2lvtLab numR numJ nP) (lst : List (Sr2lcEdge numR numJ nP))
    {REC Mx P : ℕ} (hm : (sr2lkrtQ csr lst).length ≤ Mx) (h1 : lab.nT ≤ P)
    (h2 : ∑ τ ∈ range lab.nT, lab.cR τ ≤ P)
    (h4 : ∑ τ ∈ range lab.nT, lab.cR τ * lab.cJ τ ≤ P)
    (h5 : numI * ∑ τ ∈ range lab.nT, (lab.cJ τ + 1) ≤ P)
    (h6 : sr2lvtCapA (Sr2lcRd.ofCsr csr) numR * ∑ τ ∈ range lab.nT, lab.cR τ ≤ P) :
    sr2lkrtTEnd csr lab lst REC ≤ REC + 22 * Mx + nP + 2 + 45 * P := by
  refine (sr2lkrta_tEnd_le csr lab lst REC).trans ?_
  unfold sr2lkrtaCE
  generalize sr2lvtCapA (Sr2lcRd.ofCsr csr) numR = A at *
  have hU : ∑ τ ∈ range lab.nT, 9 * sr2lkrtaU numI A (lab.cR τ) (lab.cJ τ) =
      9 * (numI * ∑ τ ∈ range lab.nT, (lab.cJ τ + 1) + ∑ τ ∈ range lab.nT, lab.cR τ * lab.cJ τ +
        A * ∑ τ ∈ range lab.nT, lab.cR τ + ∑ τ ∈ range lab.nT, lab.cR τ + lab.nT) := by
    have e : ∀ τ, 9 * sr2lkrtaU numI A (lab.cR τ) (lab.cJ τ) =
        9 * (numI * (lab.cJ τ + 1) + lab.cR τ * lab.cJ τ + A * lab.cR τ + lab.cR τ + 1) := fun τ => by
      unfold sr2lkrtaU; ring
    simp only [e, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, card_range,
      smul_eq_mul, mul_one]
  rw [hU]
  omega

/-- The donor-record cap `m <= nE * 2^w <= EBc * (32 * N^w)`. -/
noncomputable def sr2lakat14mc (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lake8EBc S L n η N es * (32 * srExpSizeExact N (S.w (es.map (srExchRate N))))

/-- The constant of the cap. -/
noncomputable def sr2lakat14C (L : Sr2LaySpec) (n : ℕ) : ℝ :=
  32 * (4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2stBlockK (L.blk j) : ℚ) : ℝ)))

section Mc

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
theorem sr2lakat14_mc_pow (hset : Sr2StepSetup S L) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    ((sr2lakat14mc S L n η N es : ℕ) : ℝ) ≤
      sr2lcPow (sr2lakat14C L n) 0 N (sr2fsF (S.st (es.map (srExchRate N))) -
        S.d (es.map (srExchRate N)) + sr2lakKη L n * η) := by
  set xs := es.map (srExchRate N) with hxs
  set lay := sr2lakLay L n η N es with hlay
  have hKey := sr2lakec_key hk hL n hbig hη hηm hN hdom
  obtain ⟨parent, t, ht0, hinv⟩ := hset xs hdom
  have hσ := sr2LSlack_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hδ := sr2laksg_del_pos hk hL
  have hq0 : 0 ≤ η / sr2lnksDel L := by positivity
  have hKη := sr2lakrk_Kη hk hL n hη.le
  have hsA : 0 ≤ (∑ j, |(L.blk j).s.R|) * (η / sr2lnksDel L) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hq0
  have h1 := hinv.dk; have h2 := hinv.w_lt; have h3 := hinv.A_gt; have h8 := hinv.G_nonneg
  have hσ1 : sr2LSlack ≤ 1 / 1000 := by sr2_slack
  have hG := hinv.G_nonneg
  have hr1 : (sr2lake8XR S η N es : ℝ) ≤ (N : ℝ) ^ (((S.st xs).R + η : ℚ) : ℝ) :=
    srExpSizeExact_le_rpow hN (by linarith [hinv.RXG, hinv.X_le, hinv.G_lt, hinv.w_lt, hinv.G_nonneg])
  have hr2 : (sr2lake8XJ S η N es : ℝ) ≤ (N : ℝ) ^ (((S.st xs).B - (S.st xs).G + η : ℚ) : ℝ) :=
    srExpSizeExact_le_rpow hN (by linarith [hinv.G_lt, hinv.B_gt, hinv.w_lt])
  have hr3 : (srExpSizeExact N (S.w xs) : ℝ) ≤ (N : ℝ) ^ ((S.w xs : ℚ) : ℝ) :=
    srExpSizeExact_le_rpow hN (by linarith [hinv.X_nonneg, hinv.X_le])
  set Ck : ℝ := 4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2stBlockK (L.blk j) : ℚ) : ℝ)) with hCk
  have hCk0 : 0 ≤ Ck := by positivity
  set K : ℕ := lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ with hK
  have hKey' : (K : ℝ) ≤ Ck * (N : ℝ) ^ ((L.k xs + η / sr2lnksDel L : ℚ) : ℝ) := by
    have := hKey
    unfold sr2lcPow at this
    simpa using this
  have hn1 : (0 : ℝ) ≤ sr2lake8XR S η N es := Nat.cast_nonneg _
  have hn2 : (0 : ℝ) ≤ sr2lake8XJ S η N es := Nat.cast_nonneg _
  have hn3 : (0 : ℝ) ≤ srExpSizeExact N (S.w xs) := Nat.cast_nonneg _
  have hprod : ((sr2lakat14mc S L n η N es : ℕ) : ℝ) ≤
      (((N : ℝ) ^ (((S.st xs).R + η : ℚ) : ℝ) * (N : ℝ) ^ (((S.st xs).B - (S.st xs).G + η : ℚ) : ℝ)) *
        (Ck * (N : ℝ) ^ ((L.k xs + η / sr2lnksDel L : ℚ) : ℝ))) * (32 * (N : ℝ) ^ ((S.w xs : ℚ) : ℝ)) := by
    have hc : ((sr2lakat14mc S L n η N es : ℕ) : ℝ) = (sr2lake8XR S η N es : ℝ) * (sr2lake8XJ S η N es : ℝ) *
        (K : ℝ) * (32 * (srExpSizeExact N (S.w xs) : ℝ)) := by
      unfold sr2lakat14mc sr2lake8EBc sr2lake8Key
      rw [hK]; push_cast; ring
    rw [hc]
    exact mul_le_mul (mul_le_mul (mul_le_mul hr1 hr2 hn2 (by positivity)) hKey' (Nat.cast_nonneg _)
      (by positivity)) (mul_le_mul_of_nonneg_left hr3 (by norm_num)) (by positivity) (by positivity)
  refine hprod.trans ?_
  have e : (((N : ℝ) ^ (((S.st xs).R + η : ℚ) : ℝ) *
      (N : ℝ) ^ (((S.st xs).B - (S.st xs).G + η : ℚ) : ℝ)) *
        (Ck * (N : ℝ) ^ ((L.k xs + η / sr2lnksDel L : ℚ) : ℝ))) * (32 * (N : ℝ) ^ ((S.w xs : ℚ) : ℝ)) =
      (32 * Ck) * (N : ℝ) ^ ((((S.st xs).R + η) + ((S.st xs).B - (S.st xs).G + η) +
        (L.k xs + η / sr2lnksDel L) + S.w xs : ℚ) : ℝ) := by
    rw [show (((((S.st xs).R + η) + ((S.st xs).B - (S.st xs).G + η) +
        (L.k xs + η / sr2lnksDel L) + S.w xs : ℚ)) : ℝ) = (((S.st xs).R + η : ℚ) : ℝ) +
          (((S.st xs).B - (S.st xs).G + η : ℚ) : ℝ) + ((L.k xs + η / sr2lnksDel L : ℚ) : ℝ) +
          ((S.w xs : ℚ) : ℝ) by
      push_cast; ring]
    rw [Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_add hN0]
    ring
  rw [e]
  have h32 : (32 : ℝ) * Ck = sr2lakat14C L n := by unfold sr2lakat14C; rw [hCk]
  have := sr2lcPow_mono (C := 32 * Ck) (by positivity) 0 hN (r := (((S.st xs).R + η) + ((S.st xs).B - (S.st xs).G + η) +
        (L.k xs + η / sr2lnksDel L) + S.w xs))
    (r' := sr2fsF (S.st xs) - S.d xs + sr2lakKη L n * η) ?_
  · unfold sr2lcPow at this ⊢
    simp only [pow_zero, mul_one] at this ⊢
    rw [← h32]
    exact this
  unfold sr2fsF
  rw [show (16 + ∑ j, |(L.blk j).s.R|) * (η / sr2lnksDel L) =
    16 * (η / sr2lnksDel L) + (∑ j, |(L.blk j).s.R|) * (η / sr2lnksDel L) by ring] at hKη
  nlinarith [hinv.dk, hinv.w_lt, hinv.A_gt, hinv.G_nonneg, hq0, hη, hsA, hKη, hinv.B_gt, hinv.X_le, hinv.k_pos, hinv.d_pos]

end Mc

/-- The log bound `Λ'` for `m`. -/
noncomputable def sr2lakat14Lam (L : Sr2LaySpec) (n : ℕ) (N : ℕ) : ℕ :=
  (Nat.log2 ⌈sr2lakat14C L n⌉₊ + 1 + sr2lakeccE L n) * (Nat.log2 N + 1)

/-- **The core time cap.** -/
noncomputable def sr2lakat14TC (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lake8Tc 0 0 S L n η N es + 30000 * ⌈sr2lakat10P S L n η N es⌉₊ +
    5000 * ((sr2lakat14mc S L n η N es + 1) * (sr2lakat14Lam L n N + 1))

section Mc2

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
theorem sr2lakat14_mc_nat (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    sr2lakat14mc S L n η N es ≤ ⌈sr2lakat14C L n⌉₊ * N ^ sr2lakeccE L n := by
  have h := sr2lakat14_mc_pow hk hL n hset hbig hη hηm hN hdom
  have hC0 : 0 ≤ sr2lakat14C L n := by unfold sr2lakat14C; positivity
  refine sr2lakecc_nat_pow (Nat.le_ceil _) hC0 hN ?_ h
  obtain ⟨parent, t, -, hinv⟩ := hset _ hdom
  have h3 := hF _ hdom
  have hd := hinv.d_pos
  have hσ := sr2LSlack_pos
  have hη1 := sr2lakec_emax_le hk hL
  have hσ1 : sr2LSlack ≤ 1 / 1000 := by sr2_slack
  have hK : (0 : ℚ) ≤ sr2lakKη L n := Nat.cast_nonneg _
  unfold sr2lakeccE
  push_cast
  nlinarith

include hk hL in
theorem sr2lakat14_mc_log (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    Nat.log 2 (sr2lakat14mc S L n η N es) ≤ sr2lakat14Lam L n N := by
  have := sr2lakecc_log_pow _ _ _ _ (sr2lakat14_mc_nat hk hL n hset hF hbig hη hηm hN hdom)
  rw [← Nat.log2_eq_log_two]
  exact this

end Mc2

/-- **The core time at the caps** (pointwise): `sr2lkrtaCT <= sr2lakat14TC`. -/
theorem sr2lakat14_core_le {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} {η : ℚ} {N : ℕ} {es : List ℕ}
    {nE m nP nI A nT : ℕ} {cR cJ : ℕ → ℕ}
    (hm : m ≤ sr2lakat14mc S L n η N es)
    (hl : Nat.log 2 (sr2lakat14mc S L n η N es) ≤ sr2lakat14Lam L n N)
    (hnE : nE ≤ sr2lake8EBc S L n η N es) (hnP : nP ≤ sr2lake8XP S η N es)
    (hCnt : Sr2lakat10Cnt S L n η N es nI A nT cR cJ) :
    sr2lkrtaCT nE m nP nI A nT cR cJ ≤ sr2lakat14TC S L n η N es := by
  obtain ⟨c1, c2, -, c4, c5, c6⟩ := hCnt
  have hP : ∀ x : ℕ, (x : ℝ) ≤ sr2lakat10P S L n η N es → x ≤ ⌈sr2lakat10P S L n η N es⌉₊ :=
    fun x hx => by
      have := hx.trans (Nat.le_ceil _)
      exact_mod_cast this
  have hmm : (m + 1) * (Nat.log 2 m + 1) ≤
      (sr2lakat14mc S L n η N es + 1) * (sr2lakat14Lam L n N + 1) :=
    Nat.mul_le_mul (by omega) (by have := Nat.log_mono_right (b := 2) hm; omega)
  have hct := sr2lakat13_CT_le (nE := nE) (nP := nP) hmm (hP _ c1) (hP _ c2) (hP _ c4) (hP _ c5) (hP _ c6)
  refine hct.trans ?_
  unfold sr2lakat14TC sr2lake8Tc
  have hQ := sr2lake7_Q_pos (sr2lakLay L n η N es) (sr2lakeccB L n * (Nat.log2 N + 1))
  have hCn : sr2lake8EBc S L n η N es + sr2lake8XP S η N es ≤
      sr2lake7Cnt (sr2lakLay L n η N es) (sr2lake8XR S η N es) (sr2lake8XJ S η N es)
        (sr2lake8XP S η N es) (sr2lake8EBc S L n η N es) := by
    unfold sr2lake7Cnt; omega
  generalize sr2lake7Cnt (sr2lakLay L n η N es) (sr2lake8XR S η N es) (sr2lake8XJ S η N es)
        (sr2lake8XP S η N es) (sr2lake8EBc S L n η N es) = Cn at *
  generalize sr2lake7Q (sr2lakLay L n η N es) (sr2lakeccB L n * (Nat.log2 N + 1)) = Q at *
  have : 5000 * (Cn + 1) ≤ (0 + 10000 * 0 + 200000) * (Cn + 1) * Q ^ 2 := by
    have : 1 ≤ Q ^ 2 := Nat.one_le_pow _ _ hQ
    nlinarith
  generalize (0 + 10000 * 0 + 200000) * (Cn + 1) * Q ^ 2 = TT at this ⊢
  generalize (sr2lakat14mc S L n η N es + 1) * (sr2lakat14Lam L n N + 1) = X at *
  generalize ⌈sr2lakat10P S L n η N es⌉₊ = Pc at *
  generalize sr2lake8EBc S L n η N es = EB at *
  generalize sr2lake8XP S η N es = XP at *
  omega

section Cost14

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
theorem sr2lakat14_cost_X (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) :
    Sr2lake2Cost S L n (fun η N es =>
      (sr2lakat14mc S L n η N es + 1) * (sr2lakat14Lam L n N + 1)) := by
  intro η hη hηm
  have hC0 : 0 ≤ sr2lakat14C L n := by unfold sr2lakat14C; positivity
  set c1 := Nat.log2 ⌈sr2lakat14C L n⌉₊ + 1 + sr2lakeccE L n with hc1
  refine ⟨1, (sr2lakat14C L n + 1) * ((c1 : ℝ) + 1) * 2, 1, by positivity, fun N es hN hdom => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hr := sr2lake8_r_nonneg (L := L) n hset hdom η hη
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (((sr2fsF (S.st (es.map (srExchRate N))) -
      S.d (es.map (srExchRate N)) + sr2lakKη L n * η : ℚ)) : ℝ) :=
    Real.one_le_rpow hN1 (by exact_mod_cast hr)
  have hm := sr2lakat14_mc_pow hk hL n hset hbig hη hηm hN hdom
  have hlog := sr2lakec_log_le hN
  unfold sr2lcPow at hm ⊢
  simp only [pow_zero, mul_one, pow_one] at hm ⊢
  generalize (N : ℝ) ^ (((sr2fsF (S.st (es.map (srExchRate N))) -
      S.d (es.map (srExchRate N)) + sr2lakKη L n * η : ℚ)) : ℝ) = X at *
  have hL1 : ((sr2lakat14Lam L n N + 1 : ℕ) : ℝ) ≤ ((c1 : ℝ) + 1) * (2 * (Real.log N + 1)) := by
    have : sr2lakat14Lam L n N + 1 ≤ (c1 + 1) * (Nat.log2 N + 1) := by
      unfold sr2lakat14Lam; rw [← hc1]; nlinarith
    have h2 : ((sr2lakat14Lam L n N + 1 : ℕ) : ℝ) ≤ ((c1 : ℝ) + 1) * ((Nat.log2 N : ℝ) + 1) := by
      exact_mod_cast this
    exact h2.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
  have hM : ((sr2lakat14mc S L n η N es + 1 : ℕ) : ℝ) ≤ (sr2lakat14C L n + 1) * X := by
    push_cast; nlinarith
  push_cast at hL1 hM ⊢
  have hlg : 0 ≤ Real.log N + 1 := by have := Real.log_nonneg hN1; linarith
  calc _ ≤ ((sr2lakat14C L n + 1) * X) * (((c1 : ℝ) + 1) * (2 * (Real.log N + 1))) :=
        mul_le_mul hM (by push_cast at hL1; exact hL1) (by positivity) (by positivity)
    _ = _ := by ring

include hk hL in
theorem sr2lakat14_cost_TC (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbw : 1 ≤ sr2lakBw L n) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) :
    Sr2lake2Cost S L n (fun η N es => sr2lakat14TC S L n η N es) := by
  unfold sr2lakat14TC
  exact sr2lake8_cost_add (sr2lake8_cost_add (sr2lake8_cost_Tc hk hL n 0 0 hset hF hbw hbig)
    (sr2lake9_cost_mulc (sr2lakat13_cost_ceil n hset) 30000))
    (sr2lake9_cost_mulc (sr2lakat14_cost_X hk hL n hset hF hbig) 5000)

include hk hL in
/-- **The package time cost**: `T = TopT m Tp TC` with `m` the (constant) number of parameters `es.length`,
`Tp` a cost and `TC = sr2lakat14TC` (the core time cap). -/
theorem sr2lakat14_cost (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbw : 1 ≤ sr2lakBw L n) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (m : ℕ)
    {Tp : ℚ → ℕ → List ℕ → ℕ} (hTp : Sr2lake2Cost S L n Tp) :
    Sr2lake2Cost S L n (fun η N es =>
      sr2lake3sTopT m (Tp η N es) (sr2lakat14TC S L n η N es)) := by
  have hm := sr2lake8_cost_const (S := S) (L := L) n hset (m + 300)
  have := sr2lake8_cost_add (sr2lake8_cost_add hTp (sr2lakat14_cost_TC hk hL n hset hF hbw hbig)) hm
  intro η hη hηm
  obtain ⟨N0, C, K, hC, h⟩ := this η hη hηm
  refine ⟨N0, C, K, hC, fun N es hN hdom => ?_⟩
  refine le_trans (le_of_eq ?_) (h N es hN hdom)
  unfold sr2lake3sTopT
  push_cast; ring

end Cost14

/-- **The prep time `Tp` at the caps**: AT4b time (with `srDivNatSteps` replaced by its cap `30 a + 35`)
plus `16EB + 16EC + 12 dT + 200` (`EB = 1 + 5 EBc`, `EC = 1 + (1 + nb) ClNB`) plus `Tgb + 1500`. -/
noncomputable def sr2lakat14Tp (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (x : Sr2lakat4bIx)
    (TL TR TE Tgb : ℚ → ℕ → List ℕ → ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lakat4bT x (TL η N es) (TR η N es) (TE η N es) (sr2lakLay L n η N es).dX (sr2lakLay L n η N es).dZ
    ((sr2lakLay L n η N es).UT + (sr2lakLay L n η N es).OT + (sr2lakLay L n η N es).FT)
    ((sr2lakLay L n η N es).US + (sr2lakLay L n η N es).OS + (sr2lakLay L n η N es).FS)
    (sr2lakLay L n η N es).UT (sr2lakLay L n η N es).US
    (30 * sr2lake8XR S η N es + 35) (30 * sr2lake8XP S η N es + 35) (30 * sr2lake8XJ S η N es + 35) +
  (16 * (1 + 5 * sr2lake8EBc S L n η N es) +
    16 * (1 + (1 + L.nb) * sr2lake6ClNB (sr2lakLay L n η N es)) + 12 * x.dT + 200) +
  (Tgb η N es + 1500)

section Tp14

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
theorem sr2lakat14_Tp_le (x : Sr2lakat4bIx) (TL TR TE Tgb : ℚ → ℕ → List ℕ → ℕ)
    (hbw : 1 ≤ sr2lakBw L n) {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    sr2lakat14Tp S L n x TL TR TE Tgb η N es ≤
      TL η N es + TR η N es + TE η N es + Tgb η N es +
        (16 * x.np + 24 * x.dT + 12 * (x.dG + x.dE) + 2 * x.m + 9000) +
        60 * (sr2lakeccCU L n * ((L.nb + 2) * (Nat.log2 N + 1))) +
        1000 * sr2lake8Tc 0 0 S L n η N es + 16 * ((1 + L.nb) * sr2lake8Tc 0 0 S L n η N es) := by
  set lay := sr2lakLay L n η N es with hlay
  have hnB := sr2lakzw_nB_log hk hL n η N es hbw hη hηm hdom
  have hU := sr2lakecc_U_le L n η N es
  have h1 : lay.nB ≤ (L.nb + 2) * (Nat.log2 N + 1) := sr2lakecc_arith_nB _ _ _ hnB
  have hU' : lay.US + lay.OS + lay.FS + lay.UT + lay.OT + lay.FT ≤
      sr2lakeccCU L n * ((L.nb + 2) * (Nat.log2 N + 1)) :=
    hU.trans (Nat.mul_le_mul_left _ h1)
  have hQ := sr2lake7_Q_pos lay (sr2lakeccB L n * (Nat.log2 N + 1))
  have hXR : 1 ≤ sr2lake8XR S η N es := by
    unfold sr2lake8XR srExpSizeExact; exact Nat.one_le_two_pow
  have hXJ : sr2lake8XJ S η N es ≤ sr2lake8XR S η N es * sr2lake8XJ S η N es :=
    Nat.le_mul_of_pos_left _ hXR
  have hdX := sr2lake9_dX_le lay
  have hdZ := sr2lake9_dZ_le lay
  have hTc : sr2lake7Cnt lay (sr2lake8XR S η N es) (sr2lake8XJ S η N es) (sr2lake8XP S η N es)
      (sr2lake8EBc S L n η N es) + 1 ≤ sr2lake8Tc 0 0 S L n η N es := by
    unfold sr2lake8Tc
    have : 1 ≤ sr2lake7Q lay (sr2lakeccB L n * (Nat.log2 N + 1)) ^ 2 := Nat.one_le_pow _ _ hQ
    generalize sr2lake7Q lay (sr2lakeccB L n * (Nat.log2 N + 1)) ^ 2 = Q2 at *
    generalize sr2lake7Cnt lay (sr2lake8XR S η N es) (sr2lake8XJ S η N es) (sr2lake8XP S η N es)
      (sr2lake8EBc S L n η N es) = Cn
    nlinarith
  have hCn : sr2lake8XR S η N es + sr2lake8XP S η N es + sr2lake8XJ S η N es +
      sr2lake8EBc S L n η N es + sr2lagNTb lay + sr2lake6ClNB lay ≤
      sr2lake7Cnt lay (sr2lake8XR S η N es) (sr2lake8XJ S η N es) (sr2lake8XP S η N es)
        (sr2lake8EBc S L n η N es) := by
    unfold sr2lake7Cnt; omega
  have hcl : (1 + L.nb) * sr2lake6ClNB lay ≤ (1 + L.nb) * sr2lake8Tc 0 0 S L n η N es :=
    Nat.mul_le_mul_left _ (by omega)
  unfold sr2lakat14Tp sr2lakat4bT
  rw [← hlay]
  generalize sr2lake8Tc 0 0 S L n η N es = Tc at *
  generalize (1 + L.nb) * sr2lake6ClNB lay = CL at *
  generalize (1 + L.nb) * Tc = CT at *
  generalize sr2lakeccCU L n * ((L.nb + 2) * (Nat.log2 N + 1)) = W at *
  omega

end Tp14

theorem sr2lakat14_cost_mono {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ}
    {T T' : ℚ → ℕ → List ℕ → ℕ} (h' : Sr2lake2Cost S L n T')
    (h : ∀ η : ℚ, 0 < η → η ≤ sr2lakEmax L → ∀ (N : ℕ) (es : List ℕ), S.dom (es.map (srExchRate N)) →
      T η N es ≤ T' η N es) : Sr2lake2Cost S L n T := by
  intro η hη hηm
  obtain ⟨N0, C, K, hC, hh⟩ := h' η hη hηm
  exact ⟨N0, C, K, hC, fun N es hN hdom =>
    (Nat.cast_le.2 (h η hη hηm N es hdom)).trans (hh N es hN hdom)⟩

theorem sr2lakat14_cost_log {S : Sr2NodeSpec} {L : Sr2LaySpec} (n : ℕ) (hset : Sr2StepSetup S L)
    (c : ℕ) : Sr2lake2Cost S L n (fun _ N _ => c * (Nat.log2 N + 1)) := by
  intro η hη hηm
  refine ⟨1, 2 * c, 1, by positivity, fun N es hN hdom => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hr := sr2lake8_r_nonneg (L := L) n hset hdom η hη
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (((sr2fsF (S.st (es.map (srExchRate N))) -
      S.d (es.map (srExchRate N)) + sr2lakKη L n * η : ℚ)) : ℝ) :=
    Real.one_le_rpow hN1 (by exact_mod_cast hr)
  have hlog := sr2lakec_log_le hN
  unfold sr2lcPow
  simp only [pow_one]
  generalize (N : ℝ) ^ (((sr2fsF (S.st (es.map (srExchRate N))) -
      S.d (es.map (srExchRate N)) + sr2lakKη L n * η : ℚ)) : ℝ) = X at *
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  push_cast
  have hlg : 0 ≤ Real.log N + 1 := by have := Real.log_nonneg hN1; linarith
  nlinarith [mul_le_mul_of_nonneg_left hlog hc, mul_nonneg hc hlg]

section Tp15

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
/-- **The prep time `Tp` is a cost**, given costs of the layw, rel, ed callees and of `Tgb`. -/
theorem sr2lakat14_Tp_cost (x : Sr2lakat4bIx) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbw : 1 ≤ sr2lakBw L n) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    {TL TR TE Tgb : ℚ → ℕ → List ℕ → ℕ} (hTL : Sr2lake2Cost S L n TL) (hTR : Sr2lake2Cost S L n TR)
    (hTE : Sr2lake2Cost S L n TE) (hTg : Sr2lake2Cost S L n Tgb) :
    Sr2lake2Cost S L n (fun η N es => sr2lakat14Tp S L n x TL TR TE Tgb η N es) := by
  have hTc := sr2lake8_cost_Tc hk hL n 0 0 hset hF hbw hbig
  refine sr2lakat14_cost_mono (T' := fun η N es => TL η N es + TR η N es + TE η N es + Tgb η N es +
        (16 * x.np + 24 * x.dT + 12 * (x.dG + x.dE) + 2 * x.m + 9000) +
        60 * (sr2lakeccCU L n * ((L.nb + 2) * (Nat.log2 N + 1))) +
        1000 * sr2lake8Tc 0 0 S L n η N es + 16 * ((1 + L.nb) * sr2lake8Tc 0 0 S L n η N es)) ?_
    (fun η hη hηm N es hdom => sr2lakat14_Tp_le hk hL n x TL TR TE Tgb hbw hη hηm hdom)
  have hlg : Sr2lake2Cost S L n (fun η N es => 60 * (sr2lakeccCU L n * ((L.nb + 2) * (Nat.log2 N + 1)))) :=
    sr2lakat14_cost_mono (sr2lakat14_cost_log n hset (60 * (sr2lakeccCU L n * (L.nb + 2))))
      (fun η hη hηm N es hdom => le_of_eq (by ring))
  have hcl : Sr2lake2Cost S L n (fun η N es => 16 * ((1 + L.nb) * sr2lake8Tc 0 0 S L n η N es)) :=
    sr2lakat14_cost_mono (sr2lake9_cost_mulc hTc (16 * (1 + L.nb)))
      (fun η hη hηm N es hdom => le_of_eq (by ring))
  have h1 := sr2lake8_cost_add (sr2lake8_cost_add (sr2lake8_cost_add (sr2lake8_cost_add
    (sr2lake8_cost_add (sr2lake8_cost_add hTL hTR) hTE) hTg)
    (sr2lake8_cost_const n hset (16 * x.np + 24 * x.dT + 12 * (x.dG + x.dE) + 2 * x.m + 9000))) hlg)
    (sr2lake9_cost_mulc hTc 1000)
  exact sr2lake8_cost_add h1 hcl

end Tp15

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


set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lakat17_fill {n a tq b : ℕ} (h1 : n ≤ a) (h2 : tq + 30 ≤ b) :
    sr2lake3FillT n tq ≤ a * b + 10 := by
  unfold sr2lake3FillT
  have := Nat.mul_le_mul h1 h2
  omega

/-- fill with count `<= (Cn+1) q^i` and body `<= c q^j`. -/
theorem sr2lakat17_fillq {n tq Cn q i j c : ℕ} (hq : 1 ≤ q) (h1 : n ≤ (Cn + 1) * q ^ i)
    (h2 : tq + 30 ≤ c * q ^ j) (hij : i + j ≤ 5) :
    sr2lake3FillT n tq ≤ (c + 10) * ((Cn + 1) * q ^ 5) := by
  refine (sr2lakat17_fill h1 h2).trans ?_
  have e : q ^ (i + j) ≤ q ^ 5 := Nat.pow_le_pow_right hq hij
  have e1 : 1 ≤ q ^ 5 := Nat.one_le_pow _ _ hq
  have e2 : (Cn + 1) * q ^ i * (c * q ^ j) = c * (Cn + 1) * q ^ (i + j) := by ring
  rw [e2]
  have e3 : c * (Cn + 1) * q ^ (i + j) ≤ c * (Cn + 1) * q ^ 5 := Nat.mul_le_mul_left _ e
  have e4 : 1 ≤ (Cn + 1) * q ^ 5 := Nat.mul_pos (by omega) (by omega)
  have e5 : c * (Cn + 1) * q ^ 5 = c * ((Cn + 1) * q ^ 5) := by ring
  generalize (Cn + 1) * q ^ 5 = X at *
  rw [e5] at e3
  nlinarith

theorem sr2lakat17_ld_le {x y q : ℕ} (hx : Nat.log2 x + 1 ≤ q) (hy : Nat.log2 y + 1 ≤ q) :
    sr2lnkrexmLdT x y ≤ 2720 * q ^ 2 := by
  unfold sr2lnkrexmLdT srLog2Steps
  generalize Nat.log2 x = l at *
  generalize Nat.log2 y = m at *
  have h1 : (l + 1) * (l + 1) ≤ q * q := Nat.mul_le_mul hx hx
  have h2 : l * 1 ≤ q := by omega
  have h3 : m + 1 ≤ q * q := by nlinarith
  nlinarith

theorem sr2lakat17_tb_le {B q : ℕ} (hq : 1 ≤ q) (h : B ≤ q) : sr2lkrtaTbT B ≤ 27000 * q ^ 2 := by
  unfold sr2lkrtaTbT
  have : (B + 2) ≤ 3 * q := by omega
  have := Nat.mul_le_mul this this
  nlinarith

theorem sr2lakat17_bs_le {m q : ℕ} (hq : 1 ≤ q) (h : Nat.log2 m + 1 ≤ q) :
    sr2lake3BsT m ≤ 900 * q ^ 2 := by
  refine (sr2lake7_bs_le m).trans ?_
  have := Nat.pow_le_pow_left h 2
  omega


theorem sr2lakat17_qpow {q : ℕ} (hq : 1 ≤ q) : q ≤ q ^ 2 ∧ q ^ 2 ≤ q ^ 3 ∧ q ^ 3 ≤ q ^ 4 ∧ q ^ 4 ≤ q ^ 5 ∧ 1 ≤ q := by
  refine ⟨?_, ?_, ?_, ?_, hq⟩ <;> nlinarith [Nat.one_le_pow 2 q hq, Nat.one_le_pow 3 q hq, Nat.one_le_pow 4 q hq,
    Nat.one_le_pow 1 q hq, pow_succ q 1, pow_succ q 2, pow_succ q 3, pow_succ q 4]

/-- The group-1 time. -/
theorem sr2lakat17_t1 {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numR numJ nP Cn q : ℕ} (hq : 1 ≤ q)
    (hNT : sr2lagNTb lay ≤ Cn) (hnT : sr2lakat1NT φ ≤ Cn)
    (hWT : lay.FT + lay.OT ≤ q) (hWS : lay.FS + lay.OS ≤ q) (hUT : lay.UT ≤ q) (hUS : lay.US ≤ q)
    (lA : sr2lnkrexmLdT (sr2lagNTb lay) (sr2lagNTb lay) ≤ 2720 * q ^ 2)
    (lB : sr2lnkrexmLdT (sr2lagNTb lay * (lay.FT + lay.OT)) (lay.FT + lay.OT) ≤ 2720 * q ^ 2)
    (lC : sr2lnkrexmLdT (sr2lagNTb lay * (lay.FS + lay.OS)) (lay.FS + lay.OS) ≤ 2720 * q ^ 2)
    (lC' : sr2lnkrexmLdT (sr2lagNTb lay * (lay.FS + lay.OS)) (lay.FT + lay.OT) ≤ 2720 * q ^ 2)
    (lD : sr2lnkrexmLdT (2 * (lay.FT + lay.OT)) 2 ≤ 2720 * q ^ 2)
    (lE : sr2lnkrexmLdT numR lay.tgtW ≤ 2720 * q ^ 2)
    (lF : sr2lnkrexmLdT numJ nP ≤ 2720 * q ^ 2) (lG : sr2lnkrexmLdT nP lay.srcW ≤ 2720 * q ^ 2)
    (lBs : sr2lake3BsT (sr2lagNTb lay) ≤ 900 * q ^ 2) :
    sr2lakat1GrpT φ numR numJ nP ≤ 400000000 * ((Cn + 1) * q ^ 5) := by
  obtain ⟨p12, p23, p34, p45, -⟩ := sr2lakat17_qpow hq
  have hNTq : sr2lagNTb lay * (lay.FT + lay.OT) ≤ (Cn + 1) * q ^ 1 := by
    rw [pow_one]; exact (Nat.mul_le_mul hNT hWT).trans (Nat.mul_le_mul_right _ (by omega))
  have hNSq : sr2lagNTb lay * (lay.FS + lay.OS) ≤ (Cn + 1) * q ^ 1 := by
    rw [pow_one]; exact (Nat.mul_le_mul hNT hWS).trans (Nat.mul_le_mul_right _ (by omega))
  have hc0 : ∀ x, x ≤ Cn + 1 → x ≤ (Cn + 1) * q ^ 0 := fun x hx => by simp; omega
  have e1 : q * (2720 * q ^ 2) = 2720 * q ^ 3 := by ring
  have m1 : (lay.FT + lay.OT) * sr2lnkrexmLdT (2 * (lay.FT + lay.OT)) 2 ≤ 2720 * q ^ 3 := by
    have := Nat.mul_le_mul hWT lD; rwa [e1] at this
  have m2 : (lay.FS + lay.OS) * sr2lnkrexmLdT (2 * (lay.FT + lay.OT)) 2 ≤ 2720 * q ^ 3 := by
    have := Nat.mul_le_mul hWS lD; rwa [e1] at this
  have m3 : (lay.FT + lay.OT) * (sr2lnkrexmLdT (2 * (lay.FT + lay.OT)) 2 + 600) ≤ 2720 * q ^ 3 + 600 * q := by
    rw [Nat.mul_add]; have := Nat.mul_le_mul_left (lay.FT + lay.OT) (le_refl 600); omega
  have m4 : (lay.FS + lay.OS) * (sr2lnkrexmLdT (2 * (lay.FT + lay.OT)) 2 + 600) ≤ 2720 * q ^ 3 + 600 * q := by
    rw [Nat.mul_add]; have := Nat.mul_le_mul_left (lay.FS + lay.OS) (le_refl 600); omega
  have f1 : sr2lake3ToffRT lay ≤ (40000 + 10) * ((Cn + 1) * q ^ 5) := by
    unfold sr2lake3ToffRT
    refine sr2lakat17_fillq (i := 0) (j := 2) hq (hc0 _ (by omega)) ?_ (by omega)
    unfold sr2lake3ToffT; omega
  have f2 : sr2lakat1TrRT lay ≤ (40000 + 10) * ((Cn + 1) * q ^ 5) := by
    unfold sr2lakat1TrRT
    refine sr2lakat17_fillq (i := 1) (j := 2) hq hNTq ?_ (by omega)
    unfold sr2lake3TRT; omega
  have f3 : sr2lakat1SdRT lay ≤ (40000 + 10) * ((Cn + 1) * q ^ 5) := by
    unfold sr2lakat1SdRT
    refine sr2lakat17_fillq (i := 1) (j := 3) hq hNSq ?_ (by omega)
    unfold sr2lake3SDT; omega
  have f4 : sr2lakat1SnRT lay ≤ (40000 + 10) * ((Cn + 1) * q ^ 5) := by
    unfold sr2lakat1SnRT
    refine sr2lakat17_fillq (i := 1) (j := 3) hq hNSq ?_ (by omega)
    unfold sr2lake3SNT; omega
  have f5 : sr2lakat1TcRT lay (sr2lakat1NT φ) ≤ (4000 + 10) * ((Cn + 1) * q ^ 5) := by
    unfold sr2lakat1TcRT
    refine sr2lakat17_fillq (i := 0) (j := 2) hq (hc0 _ (by omega)) ?_ (by omega)
    omega
  have f6 : sr2lake3FillT (sr2lakat1NT φ) (400 + 40) ≤ (4000 + 10) * ((Cn + 1) * q ^ 5) := by
    refine sr2lakat17_fillq (i := 0) (j := 2) hq (hc0 _ (by omega)) ?_ (by omega)
    omega
  have f7 : sr2lake3FillT (sr2lakat1NT φ) (sr2lake3CrT lay numR + 40) ≤ (40000 + 10) * ((Cn + 1) * q ^ 5) := by
    refine sr2lakat17_fillq (i := 0) (j := 2) hq (hc0 _ (by omega)) ?_ (by omega)
    unfold sr2lake3CrT; omega
  have f8 : sr2lake3FillT (sr2lakat1NT φ) (sr2lake3CjT lay numJ nP + 40) ≤ (40000 + 10) * ((Cn + 1) * q ^ 5) := by
    refine sr2lakat17_fillq (i := 0) (j := 3) hq (hc0 _ (by omega)) ?_ (by omega)
    unfold sr2lake3CjT; omega
  unfold sr2lakat1GrpT
  have hX : 1 ≤ (Cn + 1) * q ^ 5 := Nat.mul_pos (by omega) (Nat.pow_pos hq)
  generalize (Cn + 1) * q ^ 5 = X at *
  omega

theorem sr2lakat17_fillqm {n tq Cn q i j c m : ℕ} (hq : 1 ≤ q) (h1 : n ≤ m * ((Cn + 1) * q ^ i))
    (h2 : tq + 30 ≤ c * q ^ j) (hij : i + j ≤ 5) :
    sr2lake3FillT n tq ≤ (m * c + 10) * ((Cn + 1) * q ^ 5) := by
  refine (sr2lakat17_fill h1 h2).trans ?_
  have e : q ^ (i + j) ≤ q ^ 5 := Nat.pow_le_pow_right hq hij
  have e2 : m * ((Cn + 1) * q ^ i) * (c * q ^ j) = m * c * ((Cn + 1) * q ^ (i + j)) := by ring
  rw [e2]
  have e3 : (Cn + 1) * q ^ (i + j) ≤ (Cn + 1) * q ^ 5 := Nat.mul_le_mul_left _ e
  have e4 : 1 ≤ (Cn + 1) * q ^ 5 := Nat.mul_pos (by omega) (Nat.pow_pos hq)
  have e5 := Nat.mul_le_mul_left (m * c) e3
  generalize (Cn + 1) * q ^ 5 = X at *
  nlinarith

/-- The descriptor fill time. -/
theorem sr2lakat17_ds {n W B Cn q : ℕ} (hq : 1 ≤ q) (h1 : n * W ≤ (Cn + 1) * q ^ 1)
    (l1 : sr2lnkrexmLdT (n * W) W ≤ 2720 * q ^ 2) (l2 : sr2lnkrexmLdT B 2 ≤ 2720 * q ^ 2) :
    sr2lakat2DsT n W B ≤ (14000 + 10) * ((Cn + 1) * q ^ 5) := by
  obtain ⟨p12, p23, p34, p45, -⟩ := sr2lakat17_qpow hq
  unfold sr2lakat2DsT
  exact sr2lakat17_fillq (i := 1) (j := 2) hq h1 (by omega) (by omega)

set_option maxRecDepth 20000 in
theorem sr2lakat17_vgb {Wd U Bu q : ℕ} (hq : 1 ≤ q) (hW : Wd ≤ q) (hU : U ≤ q) (hB : Bu ≤ q) :
    sr2lake3vGBT Wd U Bu ≤ 30000 * q ^ 3 := by
  obtain ⟨p12, p23, p34, p45, -⟩ := sr2lakat17_qpow hq
  have h := sr2lakat17_tb_le hq hB
  have h2 := Nat.mul_le_mul hW (show sr2lkrtaTbT Bu + 30 * Wd + 500 ≤ 27000 * q ^ 2 + 30 * q + 500 by omega)
  have e : q * (27000 * q ^ 2 + 30 * q + 500) = 27000 * q ^ 3 + 30 * q ^ 2 + 500 * q := by ring
  rw [e] at h2
  unfold sr2lake3vGBT
  generalize sr2lkrtaTbT Bu = tb at *
  omega

theorem sr2lakat17_vgm {G Wd M NOv Bc K1 K2 q : ℕ} (hq : 1 ≤ q) (hW : Wd ≤ q)
    (l1 : sr2lnkrexmLdT G (2 ^ Wd) ≤ 2720 * q ^ 2) (l2 : sr2lnkrexmLdT G M ≤ 2720 * q ^ 2)
    (l3 : sr2lnkrexmLdT M NOv ≤ 2720 * q ^ 2) (l4 : sr2lnkrexmLdT Bc K1 ≤ 2720 * q ^ 2)
    (l5 : sr2lnkrexmLdT Bc K2 ≤ 2720 * q ^ 2) : sr2lake3vGMT G Wd M NOv Bc K1 K2 ≤ 30000 * q ^ 2 := by
  obtain ⟨p12, p23, p34, p45, -⟩ := sr2lakat17_qpow hq
  unfold sr2lake3vGMT
  omega

theorem sr2lakat17_vga {nT Wd q : ℕ} (hq : 1 ≤ q) (hW : Wd ≤ q) (h : sr2lake3BsT nT ≤ 900 * q ^ 2) :
    sr2lake3vGAT nT Wd ≤ 4000 * q ^ 2 := by
  obtain ⟨p12, p23, p34, p45, -⟩ := sr2lakat17_qpow hq
  unfold sr2lake3vGAT
  omega

theorem sr2lakat17_rw {tu tp WR U w num Bu Bi C q : ℕ} (hq : 1 ≤ q) (h1 : tu + tp ≤ C * q ^ 2)
    (lA : sr2lnkrexmLdT num w ≤ 2720 * q ^ 2) (lB : sr2lnkrexmLdT (2 ^ Bu) (2 ^ U) ≤ 2720 * q ^ 2)
    (lC : sr2lnkrexmLdT (2 ^ Bu) w ≤ 2720 * q ^ 2) (hU : U ≤ q) (hW : WR ≤ q) (hBu : Bu ≤ q)
    (hBi : Bi ≤ q) : sr2lake3RwT tu tp WR U w num Bu Bi ≤ (C + 40000) * q ^ 3 := by
  obtain ⟨p12, p23, p34, p45, -⟩ := sr2lakat17_qpow hq
  have h := sr2lakat17_tb_le hq hBu
  have h2 := Nat.mul_le_mul hW (show sr2lkrtaTbT Bu + 30 * Bi + 900 ≤ 27000 * q ^ 2 + 30 * q + 900 by omega)
  have e : q * (27000 * q ^ 2 + 30 * q + 900) = 27000 * q ^ 3 + 30 * q ^ 2 + 900 * q := by ring
  rw [e] at h2
  have e2 : (C + 40000) * q ^ 3 = C * q ^ 3 + 40000 * q ^ 3 := by ring
  have e3 : C * q ^ 2 ≤ C * q ^ 3 := Nat.mul_le_mul_left _ p23
  unfold sr2lake3RwT
  generalize sr2lkrtaTbT Bu = tb at *
  omega

theorem sr2lakat17_ga {ixDs ixPs NTb WT WS nT BD Cn q : ℕ} (hq : 1 ≤ q) (hnT : nT ≤ Cn)
    (h1 : NTb * WT ≤ (Cn + 1) * q ^ 1) (h2 : NTb * WS ≤ (Cn + 1) * q ^ 1)
    (lB : sr2lnkrexmLdT (NTb * WT) WT ≤ 2720 * q ^ 2) (lC : sr2lnkrexmLdT (NTb * WS) WS ≤ 2720 * q ^ 2)
    (lBD : sr2lnkrexmLdT BD 2 ≤ 2720 * q ^ 2) :
    sr2lakat2Tot (sr2lakat2GaSt ixDs ixPs) (sr2lakat2GaTs NTb WT WS nT BD) 0 7 ≤ 100000 * ((Cn + 1) * q ^ 5) := by
  obtain ⟨p12, p23, p34, p45, -⟩ := sr2lakat17_qpow hq
  have d1 := sr2lakat17_ds hq h1 lB lBD
  have d2 := sr2lakat17_ds hq h2 lC lBD
  have d3 : sr2lake3tPsT nT ≤ (4000 + 10) * ((Cn + 1) * q ^ 5) := by
    unfold sr2lake3tPsT
    exact sr2lakat17_fillq (i := 0) (j := 2) hq (by simp; omega) (by omega) (by omega)
  have hX : 1 ≤ (Cn + 1) * q ^ 5 := Nat.mul_pos (by omega) (Nat.pow_pos hq)
  simp [sr2lakat2Tot, sr2lakat2GaSt, sr2lakat2GaTs]
  generalize (Cn + 1) * q ^ 5 = X at *
  omega

theorem sr2lakat17_gb {ixF ixI ixR ixN ix9 KI nE numJ nP WR UT tgtW numR WS US srcW Bu Bi Bu' Bi' B' Cn q : ℕ}
    (hq : 1 ≤ q) (hKI : KI ≤ Cn) (hnE : nE ≤ Cn) (hJ : numJ ≤ Cn)
    (hWR : WR ≤ q) (hWS : WS ≤ q) (hUT : UT ≤ q) (hUS : US ≤ q) (hBu : Bu ≤ q) (hBi : Bi ≤ q)
    (hBu' : Bu' ≤ q) (hBi' : Bi' ≤ q)
    (lF : sr2lnkrexmLdT numJ nP ≤ 2720 * q ^ 2) (lE : sr2lnkrexmLdT numR tgtW ≤ 2720 * q ^ 2)
    (lE1 : sr2lnkrexmLdT (2 ^ Bu) (2 ^ UT) ≤ 2720 * q ^ 2) (lE2 : sr2lnkrexmLdT (2 ^ Bu) tgtW ≤ 2720 * q ^ 2)
    (lG : sr2lnkrexmLdT nP srcW ≤ 2720 * q ^ 2)
    (lG1 : sr2lnkrexmLdT (2 ^ Bu') (2 ^ US) ≤ 2720 * q ^ 2) (lG2 : sr2lnkrexmLdT (2 ^ Bu') srcW ≤ 2720 * q ^ 2)
    (lB' : sr2lnkrexmLdT B' nP ≤ 2720 * q ^ 2) (l9 : sr2lnkrexmLdT (nE * 9) 9 ≤ 2720 * q ^ 2) :
    sr2lakat2Tot (sr2lakat8GbSt ixF ixI ixR ixN ix9)
      (sr2lakat8GbTs KI nE numJ nP WR UT tgtW numR WS US srcW Bu Bi Bu' Bi' B') 0 5 ≤
        200000 * ((Cn + 1) * q ^ 5) := by
  obtain ⟨p12, p23, p34, p45, -⟩ := sr2lakat17_qpow hq
  have hX : 1 ≤ (Cn + 1) * q ^ 5 := Nat.mul_pos (by omega) (Nat.pow_pos hq)
  have c0 : ∀ x, x ≤ Cn → x ≤ 1 * ((Cn + 1) * q ^ 0) := fun x hx => by simp; omega
  have g0 : sr2lkrtLoopT KI ≤ 100 * ((Cn + 1) * q ^ 5) := by
    unfold sr2lkrtLoopT
    have : (Cn + 1) * q ^ 5 ≥ Cn + 1 := by nlinarith [Nat.pow_pos (n := 5) hq]
    nlinarith
  have g1 : sr2lake3vIvRT numJ nP ≤ (4000 + 10) * ((Cn + 1) * q ^ 5) := by
    unfold sr2lake3vIvRT
    have := sr2lakat17_fillqm (n := numJ) (tq := sr2lake3vIvT numJ nP + 40) (i := 0) (j := 2) (m := 1) (c := 4000)
      hq (c0 _ hJ) (by unfold sr2lake3vIvT; omega) (by omega)
    simpa using this
  have g2 : sr2lakat2ErT nE WR UT tgtW numR Bu Bi ≤ (41000 + 10) * ((Cn + 1) * q ^ 5) := by
    unfold sr2lakat2ErT
    have r := sr2lakat17_rw (tu := 15) (tp := 10) (C := 25) hq (by omega) lE lE1 lE2 hUT hWR hBu hBi
    have := sr2lakat17_fillqm (n := nE) (tq := sr2lake3RwT 15 10 WR UT tgtW numR Bu Bi + 40) (i := 0) (j := 3)
      (m := 1) (c := 41000) hq (c0 _ hnE) (by omega) (by omega)
    simpa using this
  have g3 : sr2lakat2EnT nE WS US srcW nP Bu' Bi' nP B' ≤ (44200 + 10) * ((Cn + 1) * q ^ 5) := by
    unfold sr2lakat2EnT
    have r := sr2lakat17_rw (tu := 65) (tp := sr2lnkrexmLdT B' nP + 30 * US + 200) (C := 3100) hq
      (by omega) lG lG1 lG2 hUS hWS hBu' hBi'
    have := sr2lakat17_fillqm (n := nE) (tq := sr2lake3RwT 65 (sr2lnkrexmLdT B' nP + 30 * US + 200) WS US srcW nP Bu' Bi' + 40)
      (i := 0) (j := 3) (m := 1) (c := 44200) hq (c0 _ hnE) (by omega) (by omega)
    simpa using this
  have g4 : sr2lakat2E9T nE ≤ (9 * 9000 + 10) * ((Cn + 1) * q ^ 5) := by
    unfold sr2lakat2E9T
    exact sr2lakat17_fillqm (n := nE * 9) (tq := 2 * sr2lnkrexmLdT (nE * 9) 9 + 2560 + 40) (i := 0) (j := 2) (m := 9) (c := 9000)
      hq (by simp; omega) (by omega) (by omega)
  simp [sr2lakat2Tot, sr2lakat8GbSt, sr2lakat8GbTs]
  generalize (Cn + 1) * q ^ 5 = X at *
  omega

theorem sr2lakat17_gc {lay : Sr2lakLay} {ixS ixT ixV ixJ nT nb nV nJ numR nP Cn q : ℕ} (hq : 1 ≤ q)
    (hnT : nT ≤ Cn) (hnV : nV ≤ Cn) (hnJ : nJ ≤ Cn)
    (hWT : lay.FT + lay.OT + 1 ≤ q) (hWS : lay.FS + lay.OS ≤ q) (hUT : lay.UT ≤ q) (hUS : lay.US ≤ q)
    (hWTS : lay.FT + lay.OT + (lay.FS + lay.OS) + 1 ≤ q)
    (lSg : sr2lnkrexmLdT (nT * nb + nb) (nT * nb + nb) ≤ 2720 * q ^ 2)
    (lTt : sr2lnkrexmLdT (8 * nT + 8) (8 * nT + 8) ≤ 2720 * q ^ 2)
    (lBs : sr2lake3BsT nT ≤ 900 * q ^ 2)
    (v1 : sr2lnkrexmLdT nV (2 ^ (lay.FT + lay.OT)) ≤ 2720 * q ^ 2)
    (v2 : sr2lnkrexmLdT nV (2 ^ lay.UT * (numR / lay.tgtW + 1)) ≤ 2720 * q ^ 2)
    (v3 : sr2lnkrexmLdT (2 ^ lay.UT * (numR / lay.tgtW + 1)) (numR / lay.tgtW + 1) ≤ 2720 * q ^ 2)
    (v4 : sr2lnkrexmLdT (sr2lagNTb lay) (17 ^ lay.dZ * 17 ^ lay.dX) ≤ 2720 * q ^ 2)
    (v5 : sr2lnkrexmLdT (sr2lagNTb lay) lay.labT ≤ 2720 * q ^ 2)
    (j1 : sr2lnkrexmLdT nJ (2 ^ (lay.FS + lay.OS)) ≤ 2720 * q ^ 2)
    (j2 : sr2lnkrexmLdT nJ (sr2lake3vJoMd lay nP) ≤ 2720 * q ^ 2)
    (j3 : sr2lnkrexmLdT (sr2lake3vJoMd lay nP) (nP / lay.srcW + 1) ≤ 2720 * q ^ 2)
    (j4 : sr2lnkrexmLdT (sr2lagNTb lay) (sr2lake3vJoK1 lay) ≤ 2720 * q ^ 2)
    (j5 : sr2lnkrexmLdT (sr2lagNTb lay) lay.labS ≤ 2720 * q ^ 2) :
    sr2lakat2Tot (sr2lakat2GcSt ixS ixT ixV ixJ)
      (sr2lakat2GcTs nT nb (sr2lake3vVoRT lay numR nT nV) (sr2lake3vJoRT lay nP nT nJ)) 0 4 ≤
        (nb * 10000 + 1000000) * ((Cn + 1) * q ^ 5) := by
  obtain ⟨p12, p23, p34, p45, -⟩ := sr2lakat17_qpow hq
  have hX : 1 ≤ (Cn + 1) * q ^ 5 := Nat.mul_pos (by omega) (Nat.pow_pos hq)
  have c0 : ∀ x, x ≤ Cn → x ≤ 1 * ((Cn + 1) * q ^ 0) := fun x hx => by simp; omega
  have g1 : sr2lake3tSgT nT nb ≤ (nb * 9000 + 10) * ((Cn + 1) * q ^ 5) := by
    unfold sr2lake3tSgT
    exact sr2lakat17_fillqm (n := nT * nb) (tq := 2 * sr2lnkrexmLdT (nT * nb + nb) (nT * nb + nb) + 700 + 40)
      (i := 0) (j := 2) (m := nb) (c := 9000) hq
      (by calc nT * nb ≤ Cn * nb := Nat.mul_le_mul_right _ hnT
            _ ≤ nb * ((Cn + 1) * q ^ 0) := by simp [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega))
      (by omega) (by omega)
  have g2 : sr2lake3tTtT nT ≤ (8 * 9000 + 10) * ((Cn + 1) * q ^ 5) := by
    unfold sr2lake3tTtT
    exact sr2lakat17_fillqm (n := 8 * nT) (tq := 2 * sr2lnkrexmLdT (8 * nT + 8) (8 * nT + 8) + 1200 + 40)
      (i := 0) (j := 2) (m := 8) (c := 9000) hq (by simp; omega) (by omega) (by omega)
  have vo : sr2lake3vVoT lay numR nT nV ≤ 100000 * q ^ 3 := by
    unfold sr2lake3vVoT
    have a := sr2lakat17_vgb (Wd := lay.FT + lay.OT) (U := lay.UT) (Bu := lay.FT + lay.OT + 1) hq (by omega) hUT hWT
    have b := sr2lakat17_vgm (G := nV) (Wd := lay.FT + lay.OT) (M := 2 ^ lay.UT * (numR / lay.tgtW + 1))
      (NOv := numR / lay.tgtW + 1) (Bc := sr2lagNTb lay) (K1 := 17 ^ lay.dZ * 17 ^ lay.dX) (K2 := lay.labT)
      hq (by omega) v1 v2 v3 v4 v5
    have c := sr2lakat17_vga (nT := nT) (Wd := lay.FT + lay.OT) hq (by omega) lBs
    omega
  have jo : sr2lake3vJoT lay nP nT nJ ≤ 100000 * q ^ 3 := by
    unfold sr2lake3vJoT sr2lake3vJoBu
    have a := sr2lakat17_vgb (Wd := lay.FS + lay.OS) (U := lay.US) (Bu := lay.FT + lay.OT + (lay.FS + lay.OS) + 1)
      hq hWS hUS hWTS
    have b := sr2lakat17_vgm (G := nJ) (Wd := lay.FS + lay.OS) (M := sr2lake3vJoMd lay nP)
      (NOv := nP / lay.srcW + 1) (Bc := sr2lagNTb lay) (K1 := sr2lake3vJoK1 lay) (K2 := lay.labS)
      hq hWS j1 j2 j3 j4 j5
    have c := sr2lakat17_vga (nT := nT) (Wd := lay.FS + lay.OS) hq hWS lBs
    omega
  have g3 : sr2lake3vVoRT lay numR nT nV ≤ (100100 + 10) * ((Cn + 1) * q ^ 5) := by
    unfold sr2lake3vVoRT
    have := sr2lakat17_fillqm (n := nV) (tq := sr2lake3vVoT lay numR nT nV + 40) (i := 0) (j := 3) (m := 1) (c := 100100)
      hq (c0 _ hnV) (by omega) (by omega)
    simpa using this
  have g4 : sr2lake3vJoRT lay nP nT nJ ≤ (100100 + 10) * ((Cn + 1) * q ^ 5) := by
    unfold sr2lake3vJoRT
    have := sr2lakat17_fillqm (n := nJ) (tq := sr2lake3vJoT lay nP nT nJ + 40) (i := 0) (j := 3) (m := 1) (c := 100100)
      hq (c0 _ hnJ) (by omega) (by omega)
    simpa using this
  simp [sr2lakat2Tot, sr2lakat2GcSt, sr2lakat2GcTs]
  generalize (Cn + 1) * q ^ 5 = X at *
  have : nb * 9000 * X ≤ nb * 9000 * X := le_rfl
  nlinarith

/-- The polylog bound `q` from the width budget `a` and the count cap `Cn`. -/
def sr2lakat17q (a Cn : ℕ) : ℕ := 10 * a + 12 + 4 * Nat.log2 (Cn + 1)

/-- The cap on every argument of a logarithm. -/
def sr2lakat17Bg (a Cn : ℕ) : ℕ := 2 ^ (10 * a + 8) * (Cn + 1) ^ 4

theorem sr2lakat17_log_Bg (a Cn : ℕ) : Nat.log2 (sr2lakat17Bg a Cn) + 1 ≤ sr2lakat17q a Cn := by
  unfold sr2lakat17Bg sr2lakat17q
  have h1 : Cn + 1 < 2 ^ (Nat.log2 (Cn + 1) + 1) := Nat.lt_log2_self
  have h2 : (Cn + 1) ^ 4 < (2 ^ (Nat.log2 (Cn + 1) + 1)) ^ 4 := Nat.pow_lt_pow_left h1 (by norm_num)
  have h3 : 2 ^ (10 * a + 8) * (Cn + 1) ^ 4 < 2 ^ (10 * a + 12 + 4 * Nat.log2 (Cn + 1)) := by
    calc 2 ^ (10 * a + 8) * (Cn + 1) ^ 4 < 2 ^ (10 * a + 8) * (2 ^ (Nat.log2 (Cn + 1) + 1)) ^ 4 :=
          Nat.mul_lt_mul_of_pos_left h2 (Nat.pow_pos (by norm_num))
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring
  have := (Nat.log2_lt (by positivity)).2 h3
  omega

theorem sr2lakat17_ld_Bg {a Cn x y : ℕ} (hx : x ≤ sr2lakat17Bg a Cn) (hy : y ≤ sr2lakat17Bg a Cn) :
    sr2lnkrexmLdT x y ≤ 2720 * sr2lakat17q a Cn ^ 2 := by
  have h := sr2lakat17_log_Bg a Cn
  exact sr2lakat17_ld_le (le_trans (Nat.succ_le_succ (sr2lnkrexm_log2_mono hx)) h)
    (le_trans (Nat.succ_le_succ (sr2lnkrexm_log2_mono hy)) h)

theorem sr2lakat17_leB {a Cn s k x : ℕ} (hs : s ≤ 10 * a + 8) (hk : k ≤ 4)
    (h : x ≤ 2 ^ s * (Cn + 1) ^ k) : x ≤ sr2lakat17Bg a Cn := by
  refine h.trans ?_
  unfold sr2lakat17Bg
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hs) (Nat.pow_le_pow_right (by omega) hk)

theorem sr2lakat17_w {a w : ℕ} (h : w ≤ a) {Cn : ℕ} : w ≤ 2 ^ a * (Cn + 1) ^ 0 := by
  simp; exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) h)

theorem sr2lakat17_c {Cn x : ℕ} (h : x ≤ Cn) : x ≤ 2 ^ 0 * (Cn + 1) ^ 1 := by simp; omega

theorem sr2lakat17_mul {Cn s t k m x y : ℕ} (hx : x ≤ 2 ^ s * (Cn + 1) ^ k) (hy : y ≤ 2 ^ t * (Cn + 1) ^ m) :
    x * y ≤ 2 ^ (s + t) * (Cn + 1) ^ (k + m) := by
  have := Nat.mul_le_mul hx hy
  calc x * y ≤ _ := this
    _ = _ := by ring

theorem sr2lakat17_pow2 {a Cn e : ℕ} (h : e ≤ a) : 2 ^ e ≤ 2 ^ a * (Cn + 1) ^ 0 := by
  simp; exact Nat.pow_le_pow_right (by norm_num) h

theorem sr2lakat17_p17 {a d : ℕ} (h : d ≤ a) {Cn : ℕ} : 17 ^ d ≤ 2 ^ (5 * a) * (Cn + 1) ^ 0 := by
  simp
  calc 17 ^ d ≤ 32 ^ d := Nat.pow_le_pow_left (by norm_num) d
    _ = 2 ^ (5 * d) := by rw [pow_mul]; norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

set_option maxHeartbeats 4000000 in
/-- **The group-program time bound** (`htime` LHS of AT12a). -/
theorem sr2lakat17_time_le {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numR numJ nP nE nb KI a Cn : ℕ}
    {BD B' Bu Bi Bu' Bi' : ℕ} {cR cJ : ℕ → ℕ} {ixDs ixPs ixF ixI ixR ixN ix9 ixS ixT ixV ixJ : ℕ}
    (hdX : lay.dX ≤ a) (hdZ : lay.dZ ≤ a) (hUT : lay.UT ≤ a) (hOT : lay.OT ≤ a) (hFT : lay.FT ≤ a)
    (hUS : lay.US ≤ a) (hOS : lay.OS ≤ a) (hFS : lay.FS ≤ a) (hBu : Bu ≤ a) (hBi : Bi ≤ a)
    (hBu' : Bu' ≤ a) (hBi' : Bi' ≤ a)
    (hNTb : sr2lagNTb lay ≤ Cn) (hnT : sr2lake4Toff φ (sr2lagNTb lay) ≤ Cn)
    (hR : numR ≤ Cn) (hJ : numJ ≤ Cn) (hP : nP ≤ Cn) (hE : nE ≤ Cn) (hnb : nb ≤ Cn) (hKI : KI ≤ Cn)
    (hV : sr2lake3vPS cR (sr2lake4Toff φ (sr2lagNTb lay)) ≤ Cn)
    (hJ' : sr2lake3vPS cJ (sr2lake4Toff φ (sr2lagNTb lay)) ≤ Cn)
    (hlS : lay.labS ≤ Cn) (hlT : lay.labT ≤ Cn)
    (hBD : BD ≤ sr2lakat17Bg a Cn) (hB' : B' ≤ sr2lakat17Bg a Cn) :
    sr2lakat1GrpT φ numR numJ nP +
      sr2lakat2Tot (sr2lakat2GaSt ixDs ixPs)
        (sr2lakat2GaTs (sr2lagNTb lay) (lay.FT + lay.OT) (lay.FS + lay.OS) (sr2lakat1NT φ) BD) 0 7 +
      sr2lakat2Tot (sr2lakat8GbSt ixF ixI ixR ixN ix9)
        (sr2lakat8GbTs KI nE numJ nP (lay.FT + lay.OT) lay.UT lay.tgtW numR (lay.FS + lay.OS) lay.US
          lay.srcW Bu Bi Bu' Bi' B') 0 5 +
      sr2lakat2Tot (sr2lakat2GcSt ixS ixT ixV ixJ)
        (sr2lakat2GcTs (sr2lake4Toff φ (sr2lagNTb lay)) nb
          (sr2lake3vVoRT lay numR (sr2lake4Toff φ (sr2lagNTb lay))
            (sr2lake3vPS cR (sr2lake4Toff φ (sr2lagNTb lay))))
          (sr2lake3vJoRT lay nP (sr2lake4Toff φ (sr2lagNTb lay))
            (sr2lake3vPS cJ (sr2lake4Toff φ (sr2lagNTb lay))))) 0 4 + 1000 ≤
      (nb * 10000 + 410000000) * ((Cn + 1) * sr2lakat17q a Cn ^ 5) := by
  have hq1 : 1 ≤ sr2lakat17q a Cn := by unfold sr2lakat17q; omega
  have haq : a ≤ sr2lakat17q a Cn := by unfold sr2lakat17q; omega
  have hq10 : 10 * a ≤ sr2lakat17q a Cn := by unfold sr2lakat17q; omega
  have hlog := sr2lakat17_log_Bg a Cn
  generalize hq : sr2lakat17q a Cn = q at *
  have LD : ∀ {x y s t k m : ℕ}, x ≤ 2 ^ s * (Cn + 1) ^ k → y ≤ 2 ^ t * (Cn + 1) ^ m → s ≤ 10 * a + 8 →
      t ≤ 10 * a + 8 → k ≤ 4 → m ≤ 4 → sr2lnkrexmLdT x y ≤ 2720 * q ^ 2 := by
    intro x y s t k m hx hy hs ht hk hm
    rw [← hq]
    exact sr2lakat17_ld_Bg (sr2lakat17_leB hs hk hx) (sr2lakat17_leB ht hm hy)
  have BS : ∀ {x : ℕ}, x ≤ Cn → sr2lake3BsT x ≤ 900 * q ^ 2 := by
    intro x hx
    refine sr2lakat17_bs_le hq1 ?_
    refine le_trans (Nat.succ_le_succ (sr2lnkrexm_log2_mono (sr2lakat17_leB (a := a) (Cn := Cn) (s := 0) (k := 1)
      (by omega) (by omega) (sr2lakat17_c hx)))) hlog
  have cN := sr2lakat17_c hNTb
  have cT := sr2lakat17_c hnT
  have wT : lay.FT + lay.OT ≤ 2 ^ (2 * a) * (Cn + 1) ^ 0 := sr2lakat17_w (a := 2 * a) (by omega)
  have wS : lay.FS + lay.OS ≤ 2 ^ (2 * a) * (Cn + 1) ^ 0 := sr2lakat17_w (a := 2 * a) (by omega)
  have two : 2 ≤ 2 ^ 1 * (Cn + 1) ^ 0 := by simp
  have tg : lay.tgtW ≤ 2 ^ (3 * a) * (Cn + 1) ^ 1 := by
    have h1 : 2 ^ lay.UT * 2 ^ lay.OT * 2 ^ lay.FT ≤ 2 ^ (3 * a) * (Cn + 1) ^ 0 := by
      simp; rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have := sr2lakat17_mul h1 (sr2lakat17_c hlT)
    unfold Sr2lakLay.tgtW
    simpa using this
  have sg : lay.srcW ≤ 2 ^ (3 * a) * (Cn + 1) ^ 1 := by
    have h1 : 2 ^ lay.US * 2 ^ lay.OS * 2 ^ lay.FS ≤ 2 ^ (3 * a) * (Cn + 1) ^ 0 := by
      simp; rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have := sr2lakat17_mul h1 (sr2lakat17_c hlS)
    unfold Sr2lakLay.srcW
    simpa using this
  have k1 : 17 ^ lay.dZ * 17 ^ lay.dX ≤ 2 ^ (10 * a) * (Cn + 1) ^ 0 := by
    have := sr2lakat17_mul (sr2lakat17_p17 (Cn := Cn) hdZ) (sr2lakat17_p17 (Cn := Cn) hdX)
    simpa [show 5 * a + 5 * a = 10 * a by omega] using this
  have k2 : sr2lake3vJoK1 lay ≤ 2 ^ (10 * a) * (Cn + 1) ^ 3 := by
    have := sr2lakat17_mul (sr2lakat17_mul (sr2lakat17_mul k1 (sr2lakat17_c hlT)) (sr2lakat17_c hlS))
      (sr2lakat17_c hlT)
    unfold sr2lake3vJoK1
    simpa [show 10 * a + 0 + 0 + 0 = 10 * a by omega] using this
  have lA := LD cN cN (s := 0) (t := 0) (by omega) (by omega) (by norm_num) (by norm_num)
  have lB := LD (sr2lakat17_mul cN wT) wT (by omega) (by omega) (by norm_num) (by norm_num)
  have lC := LD (sr2lakat17_mul cN wS) wS (by omega) (by omega) (by norm_num) (by norm_num)
  have lC' := LD (sr2lakat17_mul cN wS) wT (by omega) (by omega) (by norm_num) (by norm_num)
  have wT2 : 2 * (lay.FT + lay.OT) ≤ 2 ^ (4 * a) * (Cn + 1) ^ 0 := sr2lakat17_w (a := 4 * a) (by omega)
  have lD := LD wT2 two (by omega) (by omega) (by norm_num) (by norm_num)
  have lE := LD (sr2lakat17_c hR) tg (by omega) (by omega) (by norm_num) (by norm_num)
  have lF := LD (sr2lakat17_c hJ) (sr2lakat17_c hP) (by omega) (by omega) (by norm_num) (by norm_num)
  have lG := LD (sr2lakat17_c hP) sg (by omega) (by omega) (by norm_num) (by norm_num)
  have lBs := BS hNTb
  have lBsT := BS hnT
  have LDB : ∀ {x y : ℕ}, x ≤ sr2lakat17Bg a Cn → y ≤ sr2lakat17Bg a Cn → sr2lnkrexmLdT x y ≤ 2720 * q ^ 2 := by
    intro x y hx hy; rw [← hq]; exact sr2lakat17_ld_Bg hx hy
  have lBD := LDB hBD (sr2lakat17_leB (s := 1) (k := 0) (by omega) (by omega) (by simp : 2 ≤ 2 ^ 1 * (Cn + 1) ^ 0))
  have lB' := LDB hB' (sr2lakat17_leB (s := 0) (k := 1) (by omega) (by omega) (sr2lakat17_c hP))
  have l9 := LD (s := 4) (t := 4) (k := 1) (m := 0) (by simp; omega) (by simp) (by omega) (by omega) (by norm_num) (by norm_num) (x := nE * 9) (y := 9)
  have pw : ∀ e, e ≤ a → 2 ^ e ≤ 2 ^ a * (Cn + 1) ^ 0 := fun e he => sr2lakat17_pow2 he
  have lE1 := LD (pw _ hBu) (pw _ hUT) (by omega) (by omega) (by norm_num) (by norm_num)
  have lE2 := LD (pw _ hBu) (tg.trans (le_refl _) : lay.tgtW ≤ 2 ^ (3 * a) * (Cn + 1) ^ 1) (by omega) (by omega) (by norm_num) (by norm_num)
  have lG1 := LD (pw _ hBu') (pw _ hUS) (by omega) (by omega) (by norm_num) (by norm_num)
  have lG2 := LD (pw _ hBu') sg (by omega) (by omega) (by norm_num) (by norm_num)
  have lSg := LD (s := 0) (t := 0) (k := 2) (m := 2) (x := sr2lake4Toff φ (sr2lagNTb lay) * nb + nb)
    (y := sr2lake4Toff φ (sr2lagNTb lay) * nb + nb)
    (by simp; nlinarith [Nat.mul_le_mul hnT hnb]) (by simp; nlinarith [Nat.mul_le_mul hnT hnb])
    (by omega) (by omega) (by norm_num) (by norm_num)
  have lTt := LD (s := 4) (t := 4) (k := 1) (m := 1) (x := 8 * sr2lake4Toff φ (sr2lagNTb lay) + 8)
    (y := 8 * sr2lake4Toff φ (sr2lagNTb lay) + 8) (by simp; omega) (by simp; omega)
    (by omega) (by omega) (by norm_num) (by norm_num)
  have nOT : numR / lay.tgtW + 1 ≤ 2 ^ 0 * (Cn + 1) ^ 1 := by
    simp; have := Nat.div_le_self numR lay.tgtW; omega
  have nOS : nP / lay.srcW + 1 ≤ 2 ^ 0 * (Cn + 1) ^ 1 := by
    simp; have := Nat.div_le_self nP lay.srcW; omega
  have MT : 2 ^ lay.UT * (numR / lay.tgtW + 1) ≤ 2 ^ a * (Cn + 1) ^ 1 := by
    have := sr2lakat17_mul (pw _ hUT) nOT; simpa using this
  have MS : sr2lake3vJoMd lay nP ≤ 2 ^ a * (Cn + 1) ^ 1 := by
    have := sr2lakat17_mul (pw _ hUS) nOS; unfold sr2lake3vJoMd; simpa using this
  have cV := sr2lakat17_c hV
  have cJ' := sr2lakat17_c hJ'
  have w2T : 2 ^ (lay.FT + lay.OT) ≤ 2 ^ (2 * a) * (Cn + 1) ^ 0 := sr2lakat17_pow2 (a := 2 * a) (by omega)
  have w2S : 2 ^ (lay.FS + lay.OS) ≤ 2 ^ (2 * a) * (Cn + 1) ^ 0 := sr2lakat17_pow2 (a := 2 * a) (by omega)
  have v1 := LD cV w2T (by omega) (by omega) (by norm_num) (by norm_num)
  have v2 := LD cV MT (by omega) (by omega) (by norm_num) (by norm_num)
  have v3 := LD MT nOT (by omega) (by omega) (by norm_num) (by norm_num)
  have v4 := LD cN k1 (by omega) (by omega) (by norm_num) (by norm_num)
  have v5 := LD cN (sr2lakat17_c hlT) (by omega) (by omega) (by norm_num) (by norm_num)
  have j1 := LD cJ' w2S (by omega) (by omega) (by norm_num) (by norm_num)
  have j2 := LD cJ' MS (by omega) (by omega) (by norm_num) (by norm_num)
  have j3 := LD MS nOS (by omega) (by omega) (by norm_num) (by norm_num)
  have j4 := LD cN k2 (by omega) (by omega) (by norm_num) (by norm_num)
  have j5 := LD cN (sr2lakat17_c hlS) (by omega) (by omega) (by norm_num) (by norm_num)
  have hnT' : sr2lakat1NT φ ≤ Cn := hnT
  have hNq1 : sr2lagNTb lay * (lay.FT + lay.OT) ≤ (Cn + 1) * q ^ 1 := by
    rw [pow_one]; exact (Nat.mul_le_mul hNTb (show lay.FT + lay.OT ≤ q by omega)).trans
      (Nat.mul_le_mul_right _ (by omega))
  have hNq2 : sr2lagNTb lay * (lay.FS + lay.OS) ≤ (Cn + 1) * q ^ 1 := by
    rw [pow_one]; exact (Nat.mul_le_mul hNTb (show lay.FS + lay.OS ≤ q by omega)).trans
      (Nat.mul_le_mul_right _ (by omega))
  have t1 := sr2lakat17_t1 φ (numR := numR) (numJ := numJ) (nP := nP) hq1 hNTb hnT'
    (by omega) (by omega) (by omega) (by omega) lA lB lC lC' lD lE lF lG lBs
  have ga := sr2lakat17_ga (ixDs := ixDs) (ixPs := ixPs) (BD := BD) (NTb := sr2lagNTb lay) (WT := lay.FT + lay.OT)
    (WS := lay.FS + lay.OS) (nT := sr2lakat1NT φ) hq1 hnT' hNq1 hNq2 lB lC lBD
  have gb := sr2lakat17_gb (ixF := ixF) (ixI := ixI) (ixR := ixR) (ixN := ixN) (ix9 := ix9) (Bu := Bu) (Bi := Bi)
    (Bu' := Bu') (Bi' := Bi') (KI := KI) (nE := nE) (numJ := numJ) (nP := nP) (numR := numR) (B' := B')
    (WR := lay.FT + lay.OT) (UT := lay.UT) (tgtW := lay.tgtW) (WS := lay.FS + lay.OS) (US := lay.US)
    (srcW := lay.srcW) hq1 hKI hE hJ (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) lF lE lE1 lE2 lG lG1 lG2 lB' l9
  have gc := sr2lakat17_gc (ixS := ixS) (ixT := ixT) (ixV := ixV) (ixJ := ixJ) (nb := nb) (numR := numR) (nP := nP) (nT := sr2lake4Toff φ (sr2lagNTb lay))
    (nV := sr2lake3vPS cR (sr2lake4Toff φ (sr2lagNTb lay))) (nJ := sr2lake3vPS cJ (sr2lake4Toff φ (sr2lagNTb lay))) (lay := lay)
    hq1 hnT hV hJ' (by omega) (by omega) (by omega) (by omega) (by omega) lSg lTt lBsT v1 v2 v3 v4 v5 j1 j2 j3 j4 j5
  have hX : 1 ≤ (Cn + 1) * q ^ 5 := Nat.mul_pos (by omega) (Nat.pow_pos hq1)
  generalize (Cn + 1) * q ^ 5 = X at *
  simp only [Nat.add_mul] at gc ⊢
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


set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

/-- The data (callee packages, caps, constants) of the wTups package. -/
structure Sr2lakat18Parts0 (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) where
  /-- the wEdges package: `sr2lake2_ed_done`. -/
  pkE : Sr2lake2Pkg S L n (sr2lake2EdF S L n)
  /-- the layout writer: `sr2lake0_layw_done`. -/
  QL : Sr2lake0LayW S L n
  relCode : ℚ → ℕ → List Stmt
  relNeed : ℚ → List ℕ → Need
  relT : ℚ → ℕ → List ℕ → ℕ
  hrneed : ∀ η : ℚ, 0 < η → PolyNeedN (relNeed η)
  hrspec : ∀ η : ℚ, 0 < η → Sr2lake4RelSpec S L n η (relCode η) (relNeed η) (relT η)
  hrshape : ∀ η : ℚ, 0 < η → ∃ C c K0 : ℕ, ∀ (N : ℕ) (es : List ℕ),
    relT η N es ≤ sr2lake4RelT C c K0 ((sr2laktrRc S L n).lay η N es)
  /-- the group time cap (AT17). -/
  Tgb : ℚ → ℕ → List ℕ → ℕ
  hTgb : Sr2lake2Cost S L n Tgb
  /-- constants of the group region `G = cG S^dG` and the tail region `Tb = cT S^dT`. -/
  cG : ℚ → ℕ
  dG : ℚ → ℕ
  cT : ℚ → ℕ
  dT : ℚ → ℕ
  hcG : ∀ η, sr2lake0Np L + 2 ≤ cG η

section Layout

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} (Q : Sr2lakat18Parts0 S L n)

/-- Edge-region constants. -/
def sr2lakat18cE (η : ℚ) : ℕ := max (Q.pkE.c0 η) (Q.cT η)
def sr2lakat18dE (η : ℚ) : ℕ := max (Q.pkE.d0 η) (Q.dT η)
/-- The package constants: `c ≥ 3cG + 3cE + cT + 48`, `d ≥ max dG dE`. -/
def sr2lakat18c0 (η : ℚ) : ℕ := 3 * Q.cG η + 3 * sr2lakat18cE Q η + Q.cT η + 48
def sr2lakat18d0 (η : ℚ) : ℕ := max (Q.dG η) (sr2lakat18dE Q η)

/-- Number of fixed procedures. -/
def sr2lakat18NH : ℕ := 85

def sr2lakat18iLay (b : ℕ) : ℕ := b + sr2lakat18NH
def sr2lakat18iRel (η : ℚ) (b : ℕ) : ℕ := sr2lakat18iLay b + (Q.QL.code η (sr2lakat18iLay b)).length
def sr2lakat18iEd (η : ℚ) (b : ℕ) : ℕ :=
  sr2lakat18iRel Q η b + (Q.relCode η (sr2lakat18iRel Q η b)).length

/-- The top indices. -/
def sr2lakat18Xt (b : ℕ) : Sr2lake3sTopIx where
  prep := b + 16
  sel := b + 1
  pcore := b + 2
  core :=
    { recs := b + 3, edge := b + 4, sort := b + 5, gp := b + 6, tl := b + 7, tp := b + 8,
      q := { tcp := b + 9, gat := b + 10, psd := b + 11, op := b + 12, sp := b + 13,
             fill := b + 14, sh := b + 15 } }

/-- The group-1 indices. -/
def sr2lakat18G1 (b : ℕ) : Sr2lakat1Ix where
  stToff := b + 30
  fpToff := b + 31
  qToff := b + 32
  stTr := b + 33
  fpTr := b + 34
  qTr := b + 35
  stSd := b + 36
  fpSd := b + 37
  qSd := b + 38
  stSn := b + 39
  fpSn := b + 40
  qSn := b + 41
  stTc := b + 42
  fpTc := b + 43
  qTc := b + 44
  stTz := b + 45
  fpTz := b + 46
  qTz := b + 47
  stCr := b + 48
  fpCr := b + 49
  qCr := b + 50
  stCj := b + 51
  fpCj := b + 52
  qCj := b + 53
  iDiv := b + 25
  iPow := b + 26
  iLog := b + 27

/-- The prep indices (`m` the arity). -/
def sr2lakat18X (m : ℕ) (η : ℚ) (b : ℕ) : Sr2lakat4bIx where
  m := m
  np := sr2lake0Np L
  cG := Q.cG η
  dG := Q.dG η
  cE := sr2lakat18cE Q η
  dE := sr2lakat18dE Q η
  iLay := sr2lakat18iLay b
  iRel := sr2lakat18iRel Q η b
  iP17 := b + 28
  iDiv := b + 25
  iPow := b + 26
  iLog := b + 27
  iEd := sr2lakat18iEd Q η b
  iCp := b + 24
  cT := Q.cT η
  dT := Q.dT η

end Layout

/-- The 85 fixed procedures (`np`, `nb`, `m` constants; `x` the prep indices). -/
def sr2lakat18Head (m np nb : ℕ) (x : Sr2lakat4bIx) (b : ℕ) : List Stmt :=
  let c := (sr2lakat18Xt b).core
  let D := sr2lake3XBody (b + 25) (b + 26) (b + 27)
  [ sr2lake3sTopBody (sr2lakat18Xt b) m np, sr2lkrcSelBody, sr2lkrtCoreBody c,
    sr2lkrtRecsBody c.edge, sr2lkrtEdgeBody, APSPResearch.Frontier.h2q3sSortBody, sr2lkrtGpBody,
    sr2lkrtTlBody c.tp, sr2lkrtTpBody c.q, sr2lkrtTcpBody c.q.gat, sr2lkrtGatherBody, sr2lkrtPsdBody,
    sr2lkrtOpBody c.q.fill, sr2lkrtSpBody, sr2lkrtFillBody, sr2lkrtShiftBody,
    sr2lakat6Pro x nb ;; sr2lakat9Tail m np nb (b + 17) (b + 21) (b + 22) (b + 23),
    sr2lakat3Body (b + 29) (b + 18) (b + 19) (b + 20),
    sr2lakat2GaBody (b + 54) (b + 57), sr2lakat8GbBody (b + 60) (b + 61) (b + 64) (b + 67) (b + 70),
    sr2lakat2GcBody (b + 73) (b + 76) (b + 79) (b + 82),
    sr2lakat9Pq (v 59), sr2lakat9Pq (v 64), sr2lakat9Pq (M (v 49 +' v 31)),
    sr2lcmECopyBody, srDivNatBody, paPow2Body, srLog2Body,
    sr2lnkrexBody 2 1 (b + 25) (b + 26) (b + 27) sr2lake6P17E,
    sr2lakat1GrpBody (sr2lakat18G1 b),
    sr2lake3sStBody (b + 31) 7, sr2lake3FillBody (b + 32), D sr2lake3ToffE,
    sr2lake3sStBody (b + 34) 2, sr2lake3FillBody (b + 35), D sr2lake3TRE,
    sr2lake3sStBody (b + 37) 3, sr2lake3FillBody (b + 38), D sr2lake3SDE,
    sr2lake3sStBody (b + 40) 2, sr2lake3FillBody (b + 41), D sr2lake3SNE,
    sr2lake3sStBody (b + 43) 2, sr2lake3FillBody (b + 44), D sr2lake3TcE,
    sr2lake3sStBody (b + 46) 2, sr2lake3FillBody (b + 47), D sr2lake3TzE,
    sr2lake3sStBody (b + 49) 6, sr2lake3FillBody (b + 50), D sr2lake3CrE,
    sr2lake3sStBody (b + 52) 7, sr2lake3FillBody (b + 53), D sr2lake3CjE,
    sr2lake3sStBody (b + 55) 6, sr2lake3FillBody (b + 56), D sr2lake3DsE,
    sr2lake3sStBody (b + 58) 4, sr2lake3FillBody (b + 59), D sr2lake3PsE,
    sr2lkrtFillBody,
    sr2lake3sStBody (b + 62) 3, sr2lake3ScatBody (b + 63), D sr2lake3vIvE,
    sr2lake3sStBody (b + 65) 11, sr2lake3FillBody (b + 66), D sr2lake3ErE,
    sr2lake3sStBody (b + 68) 11, sr2lake3FillBody (b + 69), D sr2lake3EnE,
    sr2lake3sStBody (b + 71) 7, sr2lake3FillBody (b + 72), D sr2lake3E9E,
    sr2lake3sStBody (b + 74) 3, sr2lake3FillBody (b + 75), D sr2lake3CpE,
    sr2lake3sStBody (b + 77) 41, sr2lake3FillBody (b + 78), D sr2lake3IlE,
    sr2lake3sStBody (b + 80) 14, sr2lake3FillBody (b + 81), D sr2lake3vVoE,
    sr2lake3sStBody (b + 83) 14, sr2lake3FillBody (b + 84), D sr2lake3vJoE ]

theorem sr2lakat18Head_len (m np nb : ℕ) (x : Sr2lakat4bIx) (b : ℕ) :
    (sr2lakat18Head m np nb x b).length = sr2lakat18NH := by
  simp [sr2lakat18Head, sr2lakat18NH]

/-- **The code of the wTups package.** -/
noncomputable def sr2lakat18Code {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} (Q : Sr2lakat18Parts0 S L n)
    (m : ℕ) (η : ℚ) (b : ℕ) : List Stmt :=
  sr2lakat18Head m (sr2lake0Np L) L.nb (sr2lakat18X Q m η b) b ++
  Q.QL.code η (sr2lakat18iLay b) ++ Q.relCode η (sr2lakat18iRel Q η b) ++
  Q.pkE.code η (sr2lakat18iEd Q η b)


section Code

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} (Q : Sr2lakat18Parts0 S L n)

theorem sr2lakat18_hg {P : Program} {b m : ℕ} {η : ℚ}
    (h : ∀ j < (sr2lakat18Code Q m η b).length, P[b + j]? = (sr2lakat18Code Q m η b)[j]?) :
    ∀ j (hj : j < sr2lakat18NH), P[b + j]? =
      some ((sr2lakat18Head m (sr2lake0Np L) L.nb (sr2lakat18X Q m η b) b)[j]'
        (by rw [sr2lakat18Head_len]; exact hj)) :=
  by
    intro j hj
    have hc : RamLib.CodeAt P b (sr2lakat18Code Q m η b) := h
    unfold sr2lakat18Code at hc
    exact hc.left.left.left.get _

theorem sr2lakat18_segs {P : Program} {b m : ℕ} {η : ℚ}
    (h : ∀ j < (sr2lakat18Code Q m η b).length, P[b + j]? = (sr2lakat18Code Q m η b)[j]?) :
    (∀ j < (Q.QL.code η (sr2lakat18iLay b)).length,
      P[sr2lakat18iLay b + j]? = (Q.QL.code η (sr2lakat18iLay b))[j]?) ∧
    (∀ j < (Q.relCode η (sr2lakat18iRel Q η b)).length,
      P[sr2lakat18iRel Q η b + j]? = (Q.relCode η (sr2lakat18iRel Q η b))[j]?) ∧
    (∀ j < (Q.pkE.code η (sr2lakat18iEd Q η b)).length,
      P[sr2lakat18iEd Q η b + j]? = (Q.pkE.code η (sr2lakat18iEd Q η b))[j]?) :=
  by
    have hc : RamLib.CodeAt P b (sr2lakat18Code Q m η b) := h
    unfold sr2lakat18Code at hc
    simp only [List.append_assoc] at hc
    exact ⟨hc.right.left, hc.right.right.left, hc.right.right.right⟩

end Code


section Facts

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} (Q : Sr2lakat18Parts0 S L n)

/-- **The prep time** `Tp` (independent of `b`: only the constants `m np dG dE dT` of the index enter). -/
noncomputable def sr2lakat18Tp (m : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lakat14Tp S L n (sr2lakat18X Q m η 0) Q.QL.T Q.relT Q.pkE.T Q.Tgb η N es

/-- **The package time** at `η`. -/
noncomputable def sr2lakat18T (m : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lake3sTopT m (sr2lakat18Tp Q m η N es) (sr2lakat14TC S L n η N es)

/-- **PREP OBLIGATION** (discharged by AT19): the prep procedure at `b + 16` meets `Sr2lake3sPost` at every
datum labelling `φ'` with the digits of `φ` (exactly the hypothesis `hprep` of `sr2lakat16_top`), under the
contract hypotheses at `(N0, s, k)`.  Proof recipe: `Meets.of_body` + `sr2lakat15_prep_meets` (`hEnds` from
`sr2lakat12_prep_meets` with `x := sr2lakat18X Q m η b`, `hGr` from `sr2lakat18_hg`), `hBH` (the AT15 bridge
facts), `hlab` from `sr2lakog_lab`, all numeric hypotheses of AT12c from `needOf s k` (cells/word/depth),
`PARB = TUP + bnd`, `EDG = PARB - bE`. -/
def Sr2lakat18Prep (m : ℕ) (η : ℚ) (N0 s k : ℕ) : Prop :=
  ∀ (P : Program) (b c d : ℕ),
    (∀ j < (sr2lakat18Code Q m η b).length, P[b + j]? = (sr2lakat18Code Q m η b)[j]?) →
    sr2lakat18c0 Q η ≤ c → sr2lakat18d0 Q η ≤ d →
    ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS FR PH TUP : ℕ)
      (φ : Fin (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).nd →
        Fin (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).rad)
      (ξ : ℕ → ZMod (2 ^ w)),
    es.length = m → N0 ≤ N → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS TUP →
    (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤
      (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).peB →
    Sr2lcDigitsAt μ FR (sr2lcDigits φ) →
    FR + (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ TUP →
    Sr2lcPhasesAt μ PH ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).frame φ).nCls ξ →
    PH + ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).frame φ).nCls ≤ TUP →
    Seg μ (TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) (sr2lake0Par L n η N es) →
    (sr2lake9NeedOf s k (sr2lkrwPs N numR numI numJ w)).Ok lim
      (TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L) dp →
    (∀ (hR : 0 < numR) (hJ : 0 < numJ),
      Sr2lakaGoodInj (sr2laktrRc S L n) η N es inst π (Sr2lcRd.ofCsr csr) hR hJ) →
    ∀ (hR : 0 < numR) (hJ : 0 < numJ)
      (φ' : Fin ((sr2lagGeoMap (sr2laktrRc S L n)).fd η N es inst π (Sr2lcRd.ofCsr csr) hR hJ).nd →
        Fin ((sr2lagGeoMap (sr2laktrRc S L n)).fd η N es inst π (Sr2lcRd.ofCsr csr) hR hJ).rad),
      sr2lcDigits φ' = sr2lcDigits φ →
      Meets lim P (sr2lakat18Xt b).prep (dp + 1)
        (sr2lake3sArgs csr N nP POOL SLOTS FR PH TUP es (TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)))
        μ (sr2lakat18Tp Q m η N es)
        (fun _ μ' => Sr2lake3sPost lim csr π
          ((((sr2lagGeoMap (sr2laktrRc S L n)).fd η N es inst π (Sr2lcRd.ofCsr csr) hR hJ).dat φ').frame π)
          ((((sr2lagGeoMap (sr2laktrRc S L n)).fd η N es inst π (Sr2lcRd.ofCsr csr) hR hJ).dat φ').lab)
          μ' TUP (TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L)
          (TUP + sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w)) (sr2lakat14TC S L n η N es))

/-- **The per-η facts** (discharged by AT19): size threshold, polynomial `need` room, and the prep obligation. -/
def Sr2lakat18Facts (m : ℕ) (η : ℚ) (N0 s k : ℕ) : Prop :=
  1 ≤ N0 ∧
  (∀ ps : List ℕ, 100 ≤ polyBound s k ps) ∧
  (∀ N numR numI numJ w : ℕ,
    numR + numJ + numI + 2 ^ w ≤ polyBound s k (sr2lkrwPs N numR numI numJ w) ∧
    2 * 2 ^ w ≤ polyBound s k (sr2lkrwPs N numR numI numJ w) ∧
    numR * numJ ≤ polyBound s k (sr2lkrwPs N numR numI numJ w) ∧
    numI * numJ ≤ polyBound s k (sr2lkrwPs N numR numI numJ w)) ∧
  Sr2lakat18Prep Q m η N0 s k

end Facts


section Meets

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} (Q : Sr2lakat18Parts0 S L n)

set_option maxHeartbeats 16000000 in
/-- **The wTups contract** at one `η`, from the facts. -/
theorem sr2lakat18_meets {m : ℕ} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
    (har : Sr2Arity S m) (hBig : Sr2lakBig L n) {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L)
    {P : Program} {b : ℕ}
    (hcode : ∀ j < (sr2lakat18Code Q m η b).length, P[b + j]? = (sr2lakat18Code Q m η b)[j]?)
    {c d N0 s k : ℕ} (hc : sr2lakat18c0 Q η ≤ c) (hd0 : sr2lakat18d0 Q η ≤ d)
    (hf : Sr2lakat18Facts Q m η N0 s k) (Nt : ℕ)
    (hTO : ∀ (lim : Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ), Nt ≤ N →
      Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE → ∀ (hR : 0 < numR) (hJ : 0 < numJ),
      Sr2lakaGoodInj (sr2laktrRc S L n) η N es inst π (Sr2lcRd.ofCsr csr) hR hJ) :
    Sr2lake2WTups S L n η P b (sr2lake0Np L) c d (sr2lake0Par L n η) (sr2lake9NeedOf s k)
      (sr2lakat18T Q m η) (max N0 Nt) := by
  obtain ⟨hN1, hP100, hWb, hprep⟩ := hf
  intro R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR PH TUP φ ξ hN0 hPre hpe hdig
    hFRnd hph hPH hSeg hok
  have hdom := hPre.dom
  have hm : es.length = m := by have := har _ hdom; simpa using this
  have hNN0 : N0 ≤ N := le_trans (le_max_left _ _) hN0
  have hNNt : Nt ≤ N := le_trans (le_max_right _ _) hN0
  set bnd := sr2lkrwBnd c d (sr2lkrwPs N numR numI numJ w) with hbnd
  have hPB := (hWb N numR numI numJ w)
  have hP1 := hP100 (sr2lkrwPs N numR numI numJ w)
  have hcodeQ : ∀ j < (sr2lakat18Code Q m η b).length, (P ++ R)[b + j]? = (sr2lakat18Code Q m η b)[j]? :=
    RamLib.CodeAt.append hcode R
  have hg := sr2lakat18_hg Q hcodeQ
  have hsd : 1 ≤ sr2lkrwSum (sr2lkrwPs N numR numI numJ w) := by simp [sr2lkrwSum]
  have hb1 : 0 < bnd := by
    have : 0 < c := by unfold sr2lakat18c0 at hc; omega
    rw [hbnd]; unfold sr2lkrwBnd
    exact Nat.mul_pos this ((Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))))
  have hcells := hok.cells
  have hw := hok.word
  have hdep := hok.depth
  have hspw := hok.space
  simp only [sr2lake9NeedOf] at hcells hw hdep
  have hRB : TUP + bnd + sr2lake0Np L + 6 ≤ lim.space := by omega
  have hstd : Std lim := by
    refine ⟨hspw, ?_⟩
    have : ((100 : ℕ) : ℤ) ≤ (polyBound s k (sr2lkrwPs N numR numI numJ w) : ℤ) := by exact_mod_cast hP1
    have h2 := le_trans this hw
    push_cast at h2; linarith
  have hwd : ∀ x : ℕ, x ≤ polyBound s k (sr2lkrwPs N numR numI numJ w) → (x : ℤ) ≤ lim.word :=
    fun x hx => le_trans (by exact_mod_cast hx) hw
  have hspW : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx => le_trans (by exact_mod_cast hx) hspw
  have hlayOK := sr2lakrc_layOK hk hL n hBig η N es
  refine sr2lakat16_top (sr2lakat18Xt b) (m := m) (np := sr2lake0Np L) (d := dp) (BND := TUP + bnd)
    (Tp := sr2lakat18Tp Q m η N es) (TC := sr2lakat14TC S L n η N es) (P := P ++ R) (lim := lim)
    (π := π) (ξ := ξ) (PARB := TUP + bnd) ?hp ?hsel ?hpc ?hx (by omega) hstd csr hm
    hPre.room.below hPre.room.lrange hRB (by omega) ?hwv hPre φ hpe hph hPH (by omega) (by omega) hlayOK
    (fun hR hJ => hTO lim N es numR numI numJ w nP inst μ csr π POOL SLOTS TUP hNNt hPre hR hJ)
    ?hprep
  case hp => exact hg 0 (by simp [sr2lakat18NH])
  case hsel => exact hg 1 (by simp [sr2lakat18NH])
  case hpc => exact hg 2 (by simp [sr2lakat18NH])
  case hx => exact ⟨hg 3 (by simp [sr2lakat18NH]), hg 4 (by simp [sr2lakat18NH]), hg 5 (by simp [sr2lakat18NH]), hg 6 (by simp [sr2lakat18NH]),
      hg 7 (by simp [sr2lakat18NH]), hg 8 (by simp [sr2lakat18NH]), hg 9 (by simp [sr2lakat18NH]), hg 10 (by simp [sr2lakat18NH]),
      hg 11 (by simp [sr2lakat18NH]), hg 12 (by simp [sr2lakat18NH]), hg 13 (by simp [sr2lakat18NH]), hg 14 (by simp [sr2lakat18NH]),
      hg 15 (by simp [sr2lakat18NH])⟩
  case hwv => exact ⟨hwd _ hPB.1, hwd _ hPB.2.1, hwd _ hPB.2.2.1, hwd _ hPB.2.2.2,
      hspW _ (by omega)⟩
  case hprep =>
    intro hR hJ φ' hdig'
    exact hprep (P ++ R) b c d hcodeQ hc hd0 lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR PH TUP φ ξ
      hm hNN0 hPre hpe hdig hFRnd hph hPH hSeg hok
      (fun hR hJ => hTO lim N es numR numI numJ w nP inst μ csr π POOL SLOTS TUP hNNt hPre hR hJ) hR hJ φ' hdig'

end Meets


/-- **All inputs of the wTups package** (arity `m`): the data and, per slack, the facts. -/
structure Sr2lakat18Parts (S : Sr2NodeSpec) (L : Sr2LaySpec) (n m : ℕ) extends Sr2lakat18Parts0 S L n where
  /-- discharged by AT19 -/
  facts : ∀ η : ℚ, 0 < η → η ≤ sr2lakEmax L →
    ∃ N0 s k : ℕ, Sr2lakat18Facts toSr2lakat18Parts0 m η N0 s k

section Pkg

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {n m : ℕ}

set_option maxHeartbeats 8000000 in
theorem sr2lakat18_pkg (QQ : Sr2lakat18Parts S L n m) (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (har : Sr2Arity S m)
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (hBig : Sr2lakBig L n)
    (hTObl : Sr2lakaTObl S L n sr2laktrDn (sr2laktrT L n)) :
    Nonempty (Sr2lake2Pkg S L n (sr2lake2TuF S L n)) := by
  classical
  have hbw := sr2lake9_bw_pos hbig
  let Q := QQ.toSr2lakat18Parts0
  have key : ∀ η : ℚ, ∃ N0 s k Nt : ℕ, (0 < η → η ≤ sr2lakEmax L →
      Sr2lakat18Facts Q m η N0 s k ∧
      ∀ (lim : Limits) (N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
        (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
        (π : Fin numJ → Fin nP) (POOL SLOTS BASE : ℕ), Nt ≤ N →
        Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE → ∀ (hR : 0 < numR) (hJ : 0 < numJ),
        Sr2lakaGoodInj (sr2laktrRc S L n) η N es inst π (Sr2lcRd.ofCsr csr) hR hJ) := by
    intro η
    by_cases h : 0 < η ∧ η ≤ sr2lakEmax L
    · obtain ⟨N0, s, k, hf⟩ := QQ.facts η h.1 h.2
      obtain ⟨Nt, C0, K0, hNt1, hC0, hTO⟩ := hTObl η h.1 h.2
      exact ⟨N0, s, k, Nt, fun _ _ => ⟨hf, fun lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hPre hR hJ =>
        ((hTO lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hPre
          (sr2lakrc_layOK hk hL n hBig η N es) rfl).1 hR hJ).pinj⟩⟩
    · exact ⟨0, 0, 0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose N0f sf kf Ntf hf using key
  have hTpc : Sr2lake2Cost S L n (sr2lakat18Tp Q m) := fun η hη hηm =>
    sr2lakat14_Tp_cost hk hL n (sr2lakat18X Q m η 0) hset hF hbw hbig
      (sr2lake8_cost_layw hk hL n hset hbw hbig Q.QL) (sr2lake8_cost_rel hk hL n hset hbw hbig (fun η hη => Q.hrshape η hη))
      Q.pkE.cost Q.hTgb η hη hηm
  refine ⟨⟨sr2lakat18Code Q m, sr2lakat18c0 Q, sr2lakat18d0 Q, sr2lakat18T Q m,
    fun η => sr2lake9NeedOf (sf η) (kf η), fun η _ => sr2lake9_needOf_poly _ _,
    sr2lakat14_cost hk hL n hset hF hbw hbig m hTpc, fun η => max (N0f η) (Ntf η), ?_⟩⟩
  intro η P base hη hηm hcode c d hc hd
  obtain ⟨hfa, hgood⟩ := hf η hη hηm
  exact sr2lakat18_meets Q hk hL har hBig hη hηm hcode hc hd hfa (Ntf η)
    (fun lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hPre hR hJ =>
      hgood lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hPre hR hJ)

end Pkg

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
# AT17b: the cost of the group time cap `sr2lakat17Tgb` (see AT17a docstring).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

/-- The count cap. -/
noncomputable def sr2lakat17Cn (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lake7Cnt (sr2lakLay L n η N es) (sr2lake8XR S η N es) (sr2lake8XJ S η N es) (sr2lake8XP S η N es)
    (sr2lake8EBc S L n η N es) + ⌈sr2lakat10P S L n η N es⌉₊ + L.nb

/-- The width budget. -/
def sr2lakat17a (lay : Sr2lakLay) : ℕ :=
  1 + lay.dX + lay.dZ + lay.US + lay.OS + lay.FS + lay.UT + lay.OT + lay.FT


theorem sr2lakat17_natcap {C : ℝ} {K N e a x : ℕ} {r : ℚ} (hCa : C ≤ a) (hC : 0 ≤ C) (hN : 1 ≤ N)
    (hr : r ≤ e) (hx : (x : ℝ) ≤ sr2lcPow C K N r) : x ≤ a * N ^ (K + e) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (N : ℝ) ^ ((r : ℚ) : ℝ) ≤ (N : ℝ) ^ (e : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by exact_mod_cast hr)
  rw [Real.rpow_natCast] at h1
  have h2 : Real.log N + 1 ≤ N := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < N by linarith); linarith
  have hl : 0 ≤ Real.log N + 1 := by have := Real.log_nonneg hN1; linarith
  have h3 : (Real.log N + 1) ^ K ≤ (N : ℝ) ^ K := pow_le_pow_left₀ hl h2 K
  unfold sr2lcPow at hx
  have hz : (0 : ℝ) ≤ (Real.log N + 1) ^ K := by positivity
  have h4 : (x : ℝ) ≤ (a : ℝ) * (N : ℝ) ^ (K + e) := by
    calc (x : ℝ) ≤ C * (Real.log N + 1) ^ K * (N : ℝ) ^ ((r : ℚ) : ℝ) := hx
      _ ≤ C * (N : ℝ) ^ K * (N : ℝ) ^ e :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 hC) h1 (by positivity) (by positivity)
      _ ≤ (a : ℝ) * (N : ℝ) ^ K * (N : ℝ) ^ e := by gcongr
      _ = _ := by rw [pow_add]; ring
  exact_mod_cast h4

/-- The caps are below `Cn`: `XR XJ XP EBc NTb nb ceil P <= Cn`. -/
theorem sr2lakat17_Cn_ge (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) :
    sr2lake8XR S η N es ≤ sr2lakat17Cn S L n η N es ∧ sr2lake8XJ S η N es ≤ sr2lakat17Cn S L n η N es ∧
    sr2lake8XP S η N es ≤ sr2lakat17Cn S L n η N es ∧ sr2lake8EBc S L n η N es ≤ sr2lakat17Cn S L n η N es ∧
    sr2lagNTb (sr2lakLay L n η N es) ≤ sr2lakat17Cn S L n η N es ∧ L.nb ≤ sr2lakat17Cn S L n η N es ∧
    ⌈sr2lakat10P S L n η N es⌉₊ ≤ sr2lakat17Cn S L n η N es := by
  have hXR : 1 ≤ sr2lake8XR S η N es := by unfold sr2lake8XR srExpSizeExact; exact Nat.one_le_two_pow
  unfold sr2lakat17Cn sr2lake7Cnt
  generalize sr2lake8XR S η N es = R at *
  generalize sr2lake8XJ S η N es = J
  generalize sr2lake8XP S η N es = P
  have h1 : J ≤ R * J := Nat.le_mul_of_pos_left _ hXR
  generalize R * J = RJ at *
  omega

section Cost17

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (n : ℕ)

include hk hL in
theorem sr2lakat17_r_le (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) + sr2lakKη L n * η ≤
      (sr2lakeccE L n : ℚ) := by
  obtain ⟨parent, t, -, hinv⟩ := hset _ hdom
  have h3 := hF _ hdom
  have hd := hinv.d_pos
  have hσ := sr2LSlack_pos
  have hη1 := sr2lakec_emax_le hk hL
  have hσ1 : sr2LSlack ≤ 1 / 1000 := by sr2_slack
  have hK : (0 : ℚ) ≤ sr2lakKη L n := Nat.cast_nonneg _
  unfold sr2lakeccE
  push_cast
  nlinarith

theorem sr2lakat17_cost_Cn (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
    (hbw : 1 ≤ sr2lakBw L n) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) :
    Sr2lake2Cost S L n (fun η N es => sr2lakat17Cn S L n η N es + 1) := by
  have h := sr2lake8_cost_add (sr2lake8_cost_add (sr2lake9_cost_cnt hk hL hset hbig hbw)
    (sr2lakat13_cost_ceil n hset)) (sr2lake8_cost_const (L := L) n hset L.nb)
  refine sr2lakat14_cost_mono h fun η hη hηm N es hdom => le_of_eq ?_
  unfold sr2lakat17Cn
  ring


end Cost17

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


set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

/-- The enlarged count cap. -/
noncomputable def sr2lakat27Cn (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) (K0 : ℕ) : ℕ :=
  sr2lakat17Cn S L n η N es + L.np + K0 * (Nat.log2 N + 1)

/-- The enlarged width budget. -/
noncomputable def sr2lakat27a (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) (K0 : ℕ) : ℕ :=
  sr2lakat17a (sr2lakLay L n η N es) + Nat.log2 (sr2lakat27Cn S L n η N es K0 + 1) + 1

/-- The enlarged time cap. -/
noncomputable def sr2lakat27Tgb (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (K0 : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  (L.nb * 10000 + 410000000) * ((sr2lakat27Cn S L n η N es K0 + 1) *
    sr2lakat17q (sr2lakat27a S L n η N es K0) (sr2lakat27Cn S L n η N es K0) ^ 5)

section Cost27

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (n : ℕ)

include hk hL in
theorem sr2lakat27_core (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbw : 1 ≤ sr2lakBw L n) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (K0 : ℕ)
    {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) :
    ∃ (N0 : ℕ) (C : ℝ) (K Q : ℕ), 1 ≤ N0 ∧ 0 ≤ C ∧ ∀ (N : ℕ) (es : List ℕ), N0 ≤ N →
      S.dom (es.map (srExchRate N)) →
      ((sr2lakat27Cn S L n η N es K0 + 1 : ℕ) : ℝ) ≤ sr2lcPow C K N (sr2fsF (S.st (es.map (srExchRate N))) -
        S.d (es.map (srExchRate N)) + sr2lakKη L n * η) ∧
      sr2lakat27Cn S L n η N es K0 + 1 ≤ ⌈C⌉₊ * N ^ (K + sr2lakeccE L n) ∧
      sr2lakat17q (sr2lakat27a S L n η N es K0) (sr2lakat27Cn S L n η N es K0) ≤ Q * (Nat.log2 N + 1) := by
  have hc : Sr2lake2Cost S L n (fun η N es => sr2lakat27Cn S L n η N es K0 + 1) := by
    have h := sr2lake8_cost_add (sr2lake8_cost_add (sr2lakat17_cost_Cn n hk hL hset hbw hbig)
      (sr2lake8_cost_const (L := L) n hset L.np)) (sr2lakat14_cost_log n hset K0)
    refine sr2lakat14_cost_mono h fun η hη hηm N es hdom => le_of_eq ?_
    unfold sr2lakat27Cn
    ring
  obtain ⟨N0, C, K, hC, h⟩ := hc η hη hηm
  obtain ⟨N1, B, hN1, hW⟩ := sr2lakec_widths hk hL n hbw hη hηm
  refine ⟨max (max N0 N1) 1, C, K, 10 * (1 + B + sr2lakeccCU L n * (L.nb + 2)) + 22 +
    14 * (Nat.log2 ⌈C⌉₊ + 1 + (K + sr2lakeccE L n)), le_max_right _ _, hC, fun N es hN hdom => ?_⟩
  have hNN0 : N0 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNN1 : N1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN1' : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hx := h N es hNN0 hdom
  have hr := sr2lakat17_r_le hk hL n hset hF hη hηm hdom
  have hnat := sr2lakat17_natcap (a := ⌈C⌉₊) (e := sr2lakeccE L n) (Nat.le_ceil C) hC hN1' hr
    (by exact_mod_cast hx)
  refine ⟨hx, hnat, ?_⟩
  have hlogC := sr2lakecc_log_pow ⌈C⌉₊ (K + sr2lakeccE L n) N _ hnat
  have hWd := hW N es hNN1 hdom
  have hU := sr2lakecc_U_le L n η N es
  have hnB := sr2lakecc_arith_nB _ _ _ (sr2lakzw_nB_log hk hL n η N es hbw hη hηm hdom)
  set lay := sr2lakLay L n η N es with hlay
  have hLg : 1 ≤ Nat.log2 N + 1 := by omega
  have hU' : lay.US + lay.OS + lay.FS + lay.UT + lay.OT + lay.FT ≤
      sr2lakeccCU L n * ((L.nb + 2) * (Nat.log2 N + 1)) := hU.trans (Nat.mul_le_mul_left _ hnB)
  unfold sr2lakat17q sr2lakat27a sr2lakat17a
  generalize Nat.log2 (sr2lakat27Cn S L n η N es K0 + 1) = lg at *
  generalize Nat.log2 N + 1 = Lg at *
  generalize sr2lakeccCU L n = CU at *
  generalize Nat.log2 ⌈C⌉₊ + 1 + (K + sr2lakeccE L n) = M at *
  nlinarith

include hk hL in
/-- **The enlarged group time cap is a cost.** -/
theorem sr2lakat27_cost (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbw : 1 ≤ sr2lakBw L n) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (K0 : ℕ) :
    Sr2lake2Cost S L n (sr2lakat27Tgb S L n K0) := by
  intro η hη hηm
  obtain ⟨N0, C, K, Q, hN0, hC, h⟩ := sr2lakat27_core hk hL n hset hF hbw hbig K0 hη hηm
  refine ⟨N0, ((L.nb * 10000 + 410000000 : ℕ) : ℝ) * C * ((2 * Q : ℕ) : ℝ) ^ 5, K + 5,
    by positivity, fun N es hN hdom => ?_⟩
  have hN1' : 1 ≤ N := le_trans hN0 hN
  obtain ⟨hx, -, hq⟩ := h N es hN hdom
  have hlog := sr2lakec_log_le hN1'
  have hlg0 : 0 ≤ Real.log (N : ℝ) + 1 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN1'); linarith
  have hqR : ((sr2lakat17q (sr2lakat27a S L n η N es K0) (sr2lakat27Cn S L n η N es K0) : ℕ) : ℝ) ≤
      ((2 * Q : ℕ) : ℝ) * (Real.log N + 1) := by
    have h1 : ((sr2lakat17q (sr2lakat27a S L n η N es K0) (sr2lakat27Cn S L n η N es K0) : ℕ) : ℝ) ≤
        (Q : ℝ) * ((Nat.log2 N + 1 : ℕ) : ℝ) := by exact_mod_cast hq
    push_cast at h1 ⊢
    nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
  have hq5 := pow_le_pow_left₀ (Nat.cast_nonneg _) hqR 5
  have hm := mul_le_mul hx hq5 (by positivity) (le_trans (Nat.cast_nonneg _) hx)
  have hK0 : (0 : ℝ) ≤ ((L.nb * 10000 + 410000000 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hm2 := mul_le_mul_of_nonneg_left hm hK0
  unfold sr2lakat27Tgb
  push_cast at hm2 ⊢
  refine hm2.trans (le_of_eq ?_)
  unfold sr2lcPow
  push_cast
  rw [pow_add]
  ring


end Cost27

/-- The bundle consumed by AT26's Prep assembly and the final `hfacts`. -/
structure Sr2lakat27Width (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) (K0 c d : ℕ) : Prop where
  Cn17_le : sr2lakat17Cn S L n η N es ≤ sr2lakat27Cn S L n η N es K0
  np_le : L.np ≤ sr2lakat27Cn S L n η N es K0
  K0_le : K0 * (Nat.log2 N + 1) ≤ sr2lakat27Cn S L n η N es K0
  hsum : sr2lakat17a (sr2lakLay L n η N es) + Nat.log2 (sr2lakat27Cn S L n η N es K0 + 1) + 1 ≤
    sr2lakat27a S L n η N es K0
  a17_le : sr2lakat17a (sr2lakLay L n η N es) ≤ sr2lakat27a S L n η N es K0
  Zb : 2 ^ 20 * (17 ^ (10 * sr2lakat27a S L n η N es K0 + 10) * (sr2lakat27Cn S L n η N es K0 + 1) ^ 10) ≤ c * N ^ d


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


set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

structure Sr2lakat21Dims (lay : Sr2lakLay) (nP B : ℕ) : Prop where
  UT : lay.UT ≤ B
  OT : lay.OT ≤ B
  FT : lay.FT ≤ B
  US : lay.US ≤ B
  OS : lay.OS ≤ B
  FS : lay.FS ≤ B
  dX : lay.dX ≤ B
  dZ : lay.dZ ≤ B
  labS : lay.labS ≤ B
  labT : lay.labT ≤ B
  NTb : sr2lagNTb lay ≤ B
  wt : sr2lake4WT lay ≤ B
  np : nP ≤ B
  p2UT : 2 ^ lay.UT ≤ B
  p2US : 2 ^ lay.US ≤ B
  p17X : 17 ^ lay.dX ≤ B
  p17Z : 17 ^ lay.dZ ≤ B
  p2T : 2 ^ (lay.UT + lay.OT + lay.FT) ≤ B
  p2S : 2 ^ (lay.US + lay.OS + lay.FS) ≤ B
  p2Tl : 2 ^ (lay.UT + lay.OT + lay.FT) * lay.labT ≤ B
  p2Sl : 2 ^ (lay.US + lay.OS + lay.FS) * lay.labS ≤ B
  ntbwt : sr2lagNTb lay * sr2lake4WT lay + sr2lake4WT lay ≤ B
  qlen : (sr2lakqLay lay).length ≤ B
  nB : lay.nB ≤ B

theorem sr2lakat21_bnd_mono {c c' d d' : ℕ} (hc : c ≤ c') (hd : d ≤ d') (ps : List ℕ) :
    sr2lkrwBnd c d ps ≤ sr2lkrwBnd c' d' ps := by
  unfold sr2lkrwBnd
  have h1 : 1 ≤ sr2lkrwSum ps := by simp [sr2lkrwSum]
  exact Nat.mul_le_mul hc (Nat.pow_le_pow_right h1 hd)

theorem sr2lakat21_consts (L : Sr2LaySpec) (c d : ℕ) (cG0 dG0 cT0 dT0 : ℚ → ℕ) :
    ∃ cG dG cT dT : ℚ → ℕ, ∀ η, sr2lake0Np L + 2 ≤ cG η ∧ c ≤ cG η ∧ d ≤ dG η ∧
      cG0 η ≤ cG η ∧ dG0 η ≤ dG η ∧ cT0 η ≤ cT η ∧ dT0 η ≤ dT η :=
  ⟨fun η => cG0 η + c + sr2lake0Np L + 2, fun η => dG0 η + d, cT0, dT0,
    fun η => by refine ⟨?_, ?_, ?_, ?_, ?_, le_rfl, le_rfl⟩ <;> simp only <;> omega⟩

section Main

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (n : ℕ)

/-- The constant of the row bound. -/
noncomputable def sr2lakat21CR (L : Sr2LaySpec) (n : ℕ) : ℝ :=
  1 + (2 : ℝ) ^ ((2 * ∑ j, |(L.blk j).s.R| : ℚ) : ℝ) *
    (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, ((L.blk j).s.R - (L.pop j 0).t) : ℚ) : ℝ))

theorem sr2lakat21CR_nonneg (L : Sr2LaySpec) (n : ℕ) : 0 ≤ sr2lakat21CR L n := by
  unfold sr2lakat21CR; positivity

include hk hL in
theorem sr2lakat21_row (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L)
    {N : ℕ} (hN : 1 ≤ N) {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) {numR : ℕ}
    (hR : numR ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η)) :
    2 ^ ((sr2lakLay L n η N es).UT + (sr2lakLay L n η N es).OT + (sr2lakLay L n η N es).FT) ≤
      ⌈sr2lakat21CR L n⌉₊ * N ^ (3 + sr2lakKη L n) := by
  set lay := sr2lakLay L n η N es with hlay
  set xs := es.map (srExchRate N) with hxs
  have hCR := sr2lakrk_CR hk hL n hbig hη hηm hN hdom hR (p := 0) (by norm_num) 0
  have hW : 2 ^ (lay.UT + lay.OT + lay.FT) ≤ 2 ^ lay.UT * sr2lagNOvT lay numR * 2 ^ (lay.FT + lay.OT) := by
    have h2 : 1 ≤ sr2lagNOvT lay numR := by unfold sr2lagNOvT; exact Nat.le_add_left 1 _
    have e : 2 ^ (lay.UT + lay.OT + lay.FT) = 2 ^ lay.UT * 2 ^ (lay.FT + lay.OT) := by
      rw [← pow_add]; congr 1; omega
    rw [e]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ h2)
  refine sr2lakecc_nat_pow (Nat.le_ceil _) (sr2lakat21CR_nonneg L n) hN ?_ ((Nat.cast_le.2 hW).trans hCR)
  obtain ⟨parent, t, ht0, hinv⟩ := hset xs hdom
  have h3 := hF _ hdom
  have hδ := sr2laksg_del_pos hk hL
  have hq0 : 0 ≤ η / sr2lnksDel L := by positivity
  have hKη := sr2lakrk_Kη hk hL n hη.le
  obtain ⟨hyt, hmt, -⟩ := sr2lakec_yt hk hL xs hdom
  have hA := hinv.A_gt
  have hB := hinv.B_gt
  have hη1 := sr2lakec_emax_le hk hL
  have hσ1 : sr2LSlack ≤ 1 / 1000 := by sr2_slack
  have hσ := sr2LSlack_pos
  have hK0 : (0 : ℚ) ≤ sr2lakKη L n := Nat.cast_nonneg _
  have hRs : (0 : ℚ) ≤ ∑ j, |(L.blk j).s.R| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have e2 : η / sr2lnksDel L * ∑ j, |(L.blk j).s.R| = (∑ j, |(L.blk j).s.R|) * (η / sr2lnksDel L) := by ring
  have hKη1 : (sr2lakKη L n : ℚ) * η ≤ sr2lakKη L n := by nlinarith
  unfold sr2fsF at h3
  push_cast
  rw [e2]
  nlinarith [mul_nonneg hRs hq0]

set_option maxHeartbeats 1600000 in
include hk hL in
theorem sr2lakat21_col (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L)
    {N : ℕ} (hN : 2 ^ (sr2lakat13l0 L n + 1) ≤ N) {es : List ℕ} (hdom : S.dom (es.map (srExchRate N)))
    (φ : Sr2lakDig (sr2lakLay L n η N es)) (τ : Sr2lagTb)
    {numJ nP SLOTS : ℕ} (hJ : numJ ≤ nP * SLOTS)
    (hS : SLOTS ≤ srExpSizeExact N (S.w (es.map (srExchRate N)) -
      (S.st (es.map (srExchRate N))).G + η))
    (hP : nP ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B -
      S.w (es.map (srExchRate N)) + η)) :
    2 ^ ((sr2lakLay L n η N es).US + (sr2lakLay L n η N es).OS + (sr2lakLay L n η N es).FS) ≤
      1 * N ^ (3 + sr2lakKη L n) := by
  obtain ⟨hN1, hℓ⟩ := sr2lakat13_hℓ L n hN
  have hNpos : 1 ≤ N := by
    have := Nat.one_le_two_pow (n := sr2lakat13l0 L n + 1); omega
  set lay := sr2lakLay L n η N es with hlay
  set xs := es.map (srExchRate N) with hxs
  have hc := sr2lakat10_cJ hk hL n η N es hset hF hbig hη hηm hN1 hℓ hdom φ τ (s := sr2lagSig φ τ) le_rfl hJ hS hP
  have hid := sr2lakat10_cJ_sig φ τ numJ nP
  have hW : 2 ^ (lay.US + lay.OS + lay.FS) ≤ (numJ / nP + 1) * (2 ^ lay.US * sr2lagNOvS lay nP) *
      2 ^ (lay.FS + lay.OS) := by
    have h2 : 1 ≤ sr2lagNOvS lay nP := by unfold sr2lagNOvS; exact Nat.le_add_left 1 _
    have h3 : 1 ≤ numJ / nP + 1 := Nat.le_add_left 1 _
    have e : 2 ^ (lay.US + lay.OS + lay.FS) = 2 ^ lay.US * 2 ^ (lay.FS + lay.OS) := by
      rw [← pow_add]; congr 1; omega
    rw [e]
    have : 2 ^ lay.US ≤ (numJ / nP + 1) * (2 ^ lay.US * sr2lagNOvS lay nP) :=
      calc 2 ^ lay.US ≤ 2 ^ lay.US * sr2lagNOvS lay nP := Nat.le_mul_of_pos_right _ h2
        _ ≤ _ := Nat.le_mul_of_pos_left _ h3
    exact Nat.mul_le_mul_right _ this
  rw [← hid] at hW
  have hW' : 2 ^ (lay.US + lay.OS + lay.FS) ≤ (numJ / nP + 1) * (2 ^ lay.US * sr2lagNOvS lay nP) *
      2 ^ ((sr2lagNcF φ τ).length + (sr2lagNcO φ τ).length) * 2 ^ sr2lagSig φ τ := by
    rw [Nat.mul_comm _ (2 ^ sr2lagSig φ τ)]; exact hW
  have hx := (Nat.cast_le (α := ℝ)).2 hW' |>.trans hc
  have hx2 : ((2 ^ (lay.US + lay.OS + lay.FS) : ℕ) : ℝ) ≤ sr2lcPow 1 0 N
      ((S.st xs).B - L.mix xs (fun j => (L.pop j 0).y) - (S.st xs).G +
        sr2LSlack / 4 + (16 * (η / sr2lnksDel L) + 9 * η)) := by
    simp only [sr2lcPow, pow_zero, one_mul, mul_one]; exact hx
  refine sr2lakecc_nat_pow (le_of_eq (by norm_num)) (by norm_num) hNpos ?_ hx2
  obtain ⟨parent, t, ht0, hinv⟩ := hset xs hdom
  have h3 := hF _ hdom
  have hδ := sr2laksg_del_pos hk hL
  have hq0 : 0 ≤ η / sr2lnksDel L := by positivity
  have hKη := sr2lakrk_Kη hk hL n hη.le
  obtain ⟨hyt, hmt, hmy⟩ := sr2lakec_yt hk hL xs hdom
  have hA := hinv.A_gt
  have hRG := hinv.RG
  have hGl := hinv.G_lt
  have hwl := hinv.w_lt
  have hG0 := hinv.G_nonneg
  have hX := hinv.X_nonneg
  have hη1 := sr2lakec_emax_le hk hL
  have hσ1 : sr2LSlack ≤ 1 / 1000 := by sr2_slack
  have hσ := sr2LSlack_pos
  have hK0 : (0 : ℚ) ≤ sr2lakKη L n := Nat.cast_nonneg _
  have hRs : (0 : ℚ) ≤ ∑ j, |(L.blk j).s.R| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hKη1 : (sr2lakKη L n : ℚ) * η ≤ sr2lakKη L n := by nlinarith
  have hq : 0 ≤ (∑ j, |(L.blk j).s.R|) * (η / sr2lnksDel L) := mul_nonneg hRs hq0
  unfold sr2fsF at h3
  push_cast
  have e1 : (16 + ∑ j, |(L.blk j).s.R|) * (η / sr2lnksDel L) = 16 * (η / sr2lnksDel L) + (∑ j, |(L.blk j).s.R|) * (η / sr2lnksDel L) := by ring
  rw [e1] at hKη
  linarith

end Main

/-- The arithmetic assembly: everything is `≤ M` or `≤ M*M`. -/
theorem sr2lakat21_fields (lay : Sr2lakLay) (nP M : ℕ) (hM : 2 ≤ M)
    (hT : sr2lagNTb lay * 2 ^ sr2lake4WT lay ≤ M)
    (hRow : 2 ^ (lay.UT + lay.OT + lay.FT) ≤ M) (hCol : 2 ^ (lay.US + lay.OS + lay.FS) ≤ M)
    (hU : lay.US + lay.OS + lay.FS + lay.UT + lay.OT + lay.FT ≤ M) (hnB : lay.nB ≤ M)
    (hq : 28 + 18 * lay.nB ≤ M) (hnP : nP ≤ M) :
    Sr2lakat21Dims lay nP (M * M) := by
  have hMM : M ≤ M * M := Nat.le_mul_self M
  have hql := sr2lakrfl_lay_len lay
  have h2M : 2 * M ≤ M * M := Nat.mul_le_mul_right M hM
  have hNTpos : 1 ≤ sr2lagNTb lay := by
    unfold sr2lagNTb Sr2lakLay.labS Sr2lakLay.labT
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hNT : sr2lagNTb lay ≤ M := (Nat.le_mul_of_pos_right _ (by positivity)).trans hT
  have hW2 : sr2lake4WT lay < 2 ^ sr2lake4WT lay := Nat.lt_two_pow_self
  have hWT : sr2lake4WT lay ≤ M := by
    have : 2 ^ sr2lake4WT lay ≤ sr2lagNTb lay * 2 ^ sr2lake4WT lay := Nat.le_mul_of_pos_left _ hNTpos
    omega
  have hdv : ∀ d : ℕ, (∃ c, sr2lagNTb lay = d * c) → d ≤ sr2lagNTb lay := fun d ⟨c, hc⟩ =>
    Nat.le_of_dvd hNTpos ⟨c, hc⟩
  have hS : lay.labS ≤ sr2lagNTb lay := hdv _ ⟨lay.labT * lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ,
    by unfold sr2lagNTb; ring⟩
  have hTT : lay.labT ≤ sr2lagNTb lay := hdv _ ⟨lay.labS * lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ,
    by unfold sr2lagNTb; ring⟩
  have hX : 17 ^ lay.dX ≤ sr2lagNTb lay := hdv _ ⟨lay.labS * lay.labT * lay.labS * lay.labT * 17 ^ lay.dZ,
    by unfold sr2lagNTb; ring⟩
  have hZ : 17 ^ lay.dZ ≤ sr2lagNTb lay := hdv _ ⟨lay.labS * lay.labT * lay.labS * lay.labT * 17 ^ lay.dX,
    by unfold sr2lagNTb; ring⟩
  have hdX : lay.dX < 17 ^ lay.dX := Nat.lt_pow_self (by norm_num)
  have hdZ : lay.dZ < 17 ^ lay.dZ := Nat.lt_pow_self (by norm_num)
  have hTs : lay.UT + lay.OT + lay.FT < 2 ^ (lay.UT + lay.OT + lay.FT) := Nat.lt_two_pow_self
  have hSs : lay.US + lay.OS + lay.FS < 2 ^ (lay.US + lay.OS + lay.FS) := Nat.lt_two_pow_self
  have hUT : 2 ^ lay.UT ≤ 2 ^ (lay.UT + lay.OT + lay.FT) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hUS : 2 ^ lay.US ≤ 2 ^ (lay.US + lay.OS + lay.FS) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hu1 : lay.UT < 2 ^ lay.UT := Nat.lt_two_pow_self
  have hu2 : lay.US < 2 ^ lay.US := Nat.lt_two_pow_self
  have hnw : sr2lagNTb lay * sr2lake4WT lay ≤ M :=
    le_trans (Nat.mul_le_mul_left _ hW2.le) hT
  have h2 : lay.labT * 2 ^ (lay.UT + lay.OT + lay.FT) ≤ M * M := Nat.mul_le_mul (hTT.trans hNT) hRow
  have h3 : lay.labS * 2 ^ (lay.US + lay.OS + lay.FS) ≤ M * M := Nat.mul_le_mul (hS.trans hNT) hCol
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | omega
    | (rw [mul_comm]; exact h2)
    | (rw [mul_comm]; exact h3)
    | exact absurd hM (by omega)

section Dims

variable {S : Sr2NodeSpec} {L : Sr2LaySpec}

/-- The common constant. -/
noncomputable def sr2lakat21C0 (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  ⌈sr2lakecC L n⌉₊ + ⌈sr2lakat21CR L n⌉₊ + sr2lakeccCU L n * (L.nb + 2) + 18 * (L.nb + 2) + 30

set_option maxHeartbeats 4000000 in
theorem sr2lakat21_dims (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (n : ℕ)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) :
    ∃ c d : ℕ, 1 ≤ c ∧ ∀ {η : ℚ}, 0 < η → η ≤ sr2lakEmax L → ∀ {N : ℕ},
      2 ^ (sr2lakat13l0 L n + 1) ≤ N →
      ∀ {es : List ℕ} {lim : Limits} {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w}
        {μ : ℕ → ℤ} {csr : SrListCsr inst μ} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ},
        Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
        ∀ (φ : Sr2lakDig (sr2lakLay L n η N es)),
        Sr2lakat21Dims (sr2lakLay L n η N es) nP
          (c * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ d) := by
  have hC0 : 30 ≤ sr2lakat21C0 L n := by unfold sr2lakat21C0; omega
  refine ⟨sr2lakat21C0 L n * sr2lakat21C0 L n, 2 * (3 + sr2lakKη L n),
    Nat.mul_pos (by omega) (by omega), ?_⟩
  intro η hη hηm N hN es lim numR numI numJ w nP inst μ csr π POOL SLOTS BASE hpre φ
  have hbw : 1 ≤ sr2lakBw L n := by
    rcases Nat.eq_zero_or_pos (sr2lakBw L n) with h | h
    · rw [h] at hbig; simp at hbig; linarith
    · exact h
  obtain ⟨hN1, hℓ⟩ := sr2lakat13_hℓ L n hN
  have hNp : 1 ≤ N := by
    have := Nat.one_le_two_pow (n := sr2lakat13l0 L n + 1); omega
  have hdom := hpre.dom
  have hR := hpre.size.1
  have hJs := hpre.size.2.2.1
  have hP := hpre.pool.2.2.2.2.2.1
  have hS := hpre.pool.2.2.2.2.2.2.2
  have hJp := hpre.pool.2.2.1
  have hnPJ : nP ≤ numJ + 1 := hpre.pool.2.2.2.2.1
  set lay := sr2lakLay L n η N es with hlay
  set e := 3 + sr2lakKη L n with he
  set C0 := sr2lakat21C0 L n with hC0d
  set Sz := sr2lkrwSum (sr2lkrwPs N numR numI numJ w) with hSz
  have hSzd : Sz = N + numR + numI + numJ + 2 ^ w + 1 := by simp [hSz, sr2lkrwSum, sr2lkrwPs]
  have h2w : 0 < 2 ^ w := by positivity
  have hNS : N ≤ Sz := by omega
  have hS1 : 1 ≤ Sz := by omega
  have hYZ : N ^ e ≤ Sz ^ e := Nat.pow_le_pow_left hNS e
  have hY1 : 1 ≤ N ^ e := Nat.one_le_pow _ _ hNp
  have he1 : 1 ≤ e := by omega
  set M := C0 * Sz ^ e with hM
  have hMpos : 1 ≤ Sz ^ e := Nat.one_le_pow _ _ hS1
  have hM2 : 2 ≤ M := by
    have : 1 * 1 ≤ C0 * Sz ^ e := Nat.mul_le_mul (by omega) hMpos
    nlinarith
  have hup : ∀ {x k : ℕ}, x ≤ k * N ^ e → k ≤ C0 → x ≤ M := fun {x k} hx hk =>
    hx.trans (Nat.mul_le_mul hk hYZ)
  have hT := sr2lakecc_T_le hk hL n hset hF hbig hη hηm hNp hdom hR
  have hRow := sr2lakat21_row hk hL n hset hF hbig hη hηm hNp hdom hR
  have hCol := sr2lakat21_col hk hL n hset hF hbig hη hηm hN hdom φ ⟨0, 0, 0, 0, 0, 0⟩ hJp hS hP
  have hnB := sr2lakzw_nB_log hk hL n η N es hbw hη hηm hdom
  have hU := sr2lakecc_U_le L n η N es
  have hlN : Nat.log2 N + 1 ≤ N := by
    rcases sr2lakecc_log_le_self N with h | h <;> omega
  have hnB' : lay.nB ≤ (L.nb + 2) * N := by
    have h1 : lay.nB ≤ (L.nb + 2) * (Nat.log2 N + 1) := sr2lakecc_arith_nB _ _ _ hnB
    exact h1.trans (Nat.mul_le_mul_left _ hlN)
  have hNe : N ≤ N ^ e := by
    simpa using Nat.pow_le_pow_right hNp he1
  have hnB'' : lay.nB ≤ (L.nb + 2) * N ^ e := hnB'.trans (Nat.mul_le_mul_left _ hNe)
  have hUb : lay.US + lay.OS + lay.FS + lay.UT + lay.OT + lay.FT ≤ (sr2lakeccCU L n * (L.nb + 2)) * N ^ e := by
    refine hU.trans ?_
    calc sr2lakeccCU L n * lay.nB ≤ sr2lakeccCU L n * ((L.nb + 2) * N ^ e) := Nat.mul_le_mul_left _ hnB''
      _ = _ := by ring
  have hnPS : nP ≤ Sz := by omega
  have hSze : Sz ≤ Sz ^ e := by simpa using Nat.pow_le_pow_right hS1 he1
  have hc' : (sr2lakat21C0 L n) = C0 := rfl
  have hk1 : ⌈sr2lakecC L n⌉₊ ≤ C0 := by unfold sr2lakat21C0 at hC0d; omega
  have hk2 : ⌈sr2lakat21CR L n⌉₊ ≤ C0 := by unfold sr2lakat21C0 at hC0d; omega
  have hk3 : sr2lakeccCU L n * (L.nb + 2) ≤ C0 := by unfold sr2lakat21C0 at hC0d; omega
  have hk4 : 18 * (L.nb + 2) ≤ C0 := by unfold sr2lakat21C0 at hC0d; omega
  have hk5 : 1 ≤ C0 := by omega
  have hk6 : 28 + 18 * (L.nb + 2) ≤ C0 := by unfold sr2lakat21C0 at hC0d; omega
  have hMfin := sr2lakat21_fields lay nP M hM2 (hup hT hk1) (hup hRow hk2)
    (by simpa using hup (k := 1) hCol (by omega)) (hup hUb hk3) (hup (k := L.nb + 2) hnB'' (by omega))
    (by
      have : 28 + 18 * lay.nB ≤ 28 * N ^ e + (18 * (L.nb + 2)) * N ^ e :=
        add_le_add (Nat.le_mul_of_pos_right _ hY1) (by
          calc 18 * lay.nB ≤ 18 * ((L.nb + 2) * N ^ e) := Nat.mul_le_mul_left _ hnB''
            _ = _ := by ring)
      refine this.trans ?_
      calc 28 * N ^ e + 18 * (L.nb + 2) * N ^ e = (28 + 18 * (L.nb + 2)) * N ^ e := by ring
        _ ≤ C0 * Sz ^ e := Nat.mul_le_mul hk6 hYZ)
    (by
      exact (hnPS.trans hSze).trans (Nat.le_mul_of_pos_left _ (by omega)))
  have hfin : C0 * C0 * Sz ^ (2 * e) = M * M := by
    rw [hM, pow_mul']; ring
  rw [hfin]
  exact hMfin

end Dims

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


set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lakat28_np4 (L : Sr2LaySpec) : 4 ≤ sr2lake0Np L := by
  unfold sr2lake0Np sr2lakrmNp; omega

theorem sr2lakat28_nb_le (L : Sr2LaySpec) : L.nb ≤ sr2lake0Np L := by
  unfold sr2lake0Np sr2lakrmNp; omega

theorem sr2lakat28_wpos (lay : Sr2lakLay) (h : 1 ≤ lay.labS ∧ 1 ≤ lay.labT) :
    1 ≤ lay.tgtW ∧ 1 ≤ lay.srcW := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · unfold Sr2lakLay.tgtW; show 0 < _; positivity
  · unfold Sr2lakLay.srcW; show 0 < _; positivity

theorem sr2lakat28_nP_pos {numJ nP : ℕ} (π : Fin numJ → Fin nP) (j : Fin numJ) : 1 ≤ nP :=
  lt_of_le_of_lt (Nat.zero_le _) (π j).2

theorem sr2lakat28_bnd_ge (ps : List ℕ) {cG dG cE dE cT dT c d : ℕ}
    (hc : 3 * cG + 3 * cE + cT + 48 ≤ c) (hdG : dG ≤ d) (hdE : dE ≤ d) (hdT : dT ≤ dE) (hcT : cT ≤ cE) :
    3 * sr2lkrwBnd cG dG ps + 3 * sr2lkrwBnd cE dE ps + sr2lkrwBnd cT dT ps + 48 ≤ sr2lkrwBnd c d ps ∧
    sr2lkrwBnd cE dE ps ≤ sr2lkrwBnd c d ps ∧ sr2lkrwBnd cT dT ps ≤ sr2lkrwBnd cE dE ps := by
  have h1 : 1 ≤ sr2lkrwSum ps := by simp [sr2lkrwSum]
  have p1 : sr2lkrwSum ps ^ dG ≤ sr2lkrwSum ps ^ d := Nat.pow_le_pow_right h1 hdG
  have p2 : sr2lkrwSum ps ^ dE ≤ sr2lkrwSum ps ^ d := Nat.pow_le_pow_right h1 hdE
  have p3 : sr2lkrwSum ps ^ dT ≤ sr2lkrwSum ps ^ d := Nat.pow_le_pow_right h1 (hdT.trans hdE)
  have p4 : 1 ≤ sr2lkrwSum ps ^ d := Nat.one_le_pow _ _ h1
  have q3 : sr2lkrwSum ps ^ dT ≤ sr2lkrwSum ps ^ dE := Nat.pow_le_pow_right h1 hdT
  unfold sr2lkrwBnd
  generalize sr2lkrwSum ps ^ dG = a at *
  generalize sr2lkrwSum ps ^ dE = e at *
  generalize sr2lkrwSum ps ^ dT = t at *
  generalize sr2lkrwSum ps ^ d = D at *
  refine ⟨?_, Nat.mul_le_mul (by omega) p2, Nat.mul_le_mul hcT q3⟩
  nlinarith [Nat.mul_le_mul_left cG p1, Nat.mul_le_mul_left cE p2, Nat.mul_le_mul_left cT p3,
    Nat.mul_le_mul_right D hc, Nat.mul_le_mul_left 48 p4]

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


namespace APSPResearch.Modular.SharedRows

theorem sr2lakat29_lab_pos (lay : Sr2lakLay) : 1 ≤ lay.labS ∧ 1 ≤ lay.labT := by
  constructor
  · unfold Sr2lakLay.labS; show 0 < _; positivity
  · unfold Sr2lakLay.labT; show 0 < _; positivity

theorem sr2lakat29_lab_le_NTb (lay : Sr2lakLay) :
    lay.labS ≤ sr2lagNTb lay ∧ lay.labT ≤ sr2lagNTb lay := by
  obtain ⟨h1, h2⟩ := sr2lakat29_lab_pos lay
  have h3 : 1 ≤ 17 ^ lay.dX := Nat.one_le_pow _ _ (by norm_num)
  have h4 : 1 ≤ 17 ^ lay.dZ := Nat.one_le_pow _ _ (by norm_num)
  unfold sr2lagNTb
  generalize lay.labS = a at *
  generalize lay.labT = b at *
  generalize 17 ^ lay.dX = x at *
  generalize 17 ^ lay.dZ = z at *
  have e1 : 1 ≤ b * a * b * x * z :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h2 h1) h2) h3) h4
  have e2 : 1 ≤ a * a * b * x * z :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h1) h2) h3) h4
  constructor
  · calc a = a * 1 := (mul_one a).symm
      _ ≤ a * (b * a * b * x * z) := Nat.mul_le_mul_left _ e1
      _ = a * b * a * b * x * z := by ring
  · calc b = b * 1 := (mul_one b).symm
      _ ≤ b * (a * a * b * x * z) := Nat.mul_le_mul_left _ e2
      _ = a * b * a * b * x * z := by ring

theorem sr2lakat29_labCn (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) :
    (sr2lakLay L n η N es).labS ≤ sr2lakat17Cn S L n η N es ∧
      (sr2lakLay L n η N es).labT ≤ sr2lakat17Cn S L n η N es := by
  have h := (sr2lakat17_Cn_ge S L n η N es).2.2.2.2.1
  have h' := sr2lakat29_lab_le_NTb (sr2lakLay L n η N es)
  exact ⟨h'.1.trans h, h'.2.trans h⟩

theorem sr2lakat29_labCn' (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) (K0 : ℕ) :
    (sr2lakLay L n η N es).labS ≤ sr2lakat27Cn S L n η N es K0 ∧
      (sr2lakLay L n η N es).labT ≤ sr2lakat27Cn S L n η N es K0 := by
  have h := sr2lakat29_labCn S L n η N es
  unfold sr2lakat27Cn
  exact ⟨by omega, by omega⟩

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


set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light


theorem sr2lakat24_cap_of {nE nC EBc ClNB nb : ℕ} (h1 : nE ≤ EBc) (h2 : nC ≤ ClNB) :
    1 + 5 * nE ≤ 1 + 5 * EBc ∧ 1 + (1 + nb) * nC ≤ 1 + (1 + nb) * ClNB :=
  ⟨by omega, by have := Nat.mul_le_mul_left (1 + nb) h2; omega⟩


/-- `hcap` of AT12c (with `EB = 1 + 5 EBc`, `EC = 1 + (1+nb) ClNB`). -/
theorem sr2lakat24_hcap {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} {η : ℚ} {N : ℕ} {es : List ℕ}
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (rd : Sr2lcRd numI w) (hR : 0 < numR) (hJ : 0 < numJ)
    (hlayOK : Sr2lagLayOK (sr2lakLay L n η N es) (sr2lakM L))
    (hRX : numR ≤ sr2lake8XR S η N es) (hJX : numJ ≤ sr2lake8XJ S η N es)
    (φ : Fin (sr2lake2Fam S L n η N es inst π rd).nd → Fin (sr2lake2Fam S L n η N es inst π rd).rad)
    (hgood : ∀ φ' : Sr2lakDig ((sr2laktrRc S L n).lay η N es), sr2lcDigits φ' = sr2lcDigits φ →
      Sr2lakaGoodX φ')
    (μ' : ℕ → ℤ) (EDG CLS nb END nE nC : ℕ)
    (hRE : Sr2lcEdgesLoc μ' EDG CLS nb END inst ((sr2lake2Fam S L n η N es inst π rd).pv π)
      ((sr2lake2Fam S L n η N es inst π rd).frame φ) ((sr2lake2Fam S L n η N es inst π rd).etup φ)
      (((sr2lake2Fam S L n η N es inst π rd).tups φ sr2lcξ0).map fun c => (c.pop, c.sig)))
    (hE : μ' EDG = (nE : ℤ)) (hC : μ' CLS = (nC : ℤ)) :
    nE ≤ sr2lake8EBc S L n η N es ∧ nC ≤ sr2lake6ClNB (sr2lakLay L n η N es) := by
  revert hRE hE hC hgood
  revert φ
  unfold sr2lake2Fam
  generalize hF : sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π rd = F
  rw [sr2lakFam_pos _ η N es inst π rd hR hJ] at hF
  subst hF
  intro φ hX hRE hE hC
  have hX := hX φ rfl
  have hH := sr2lakog_hyp hlayOK φ π (numR := numR) fun _ => sr2lag_rankB_lt hlayOK φ hX.1 _ _
  have hELc := sr2lake8_EL_geo φ inst π hH
  have hEBc := sr2lake9_EB_le (S := S) (L := L) (n := n) (η := η) (N := N) (es := es) hRX hJX
  have hRE' := hRE μ' (fun _ _ _ => rfl)
  obtain ⟨lst, hnd, hset, hl0, -, hcl0, -⟩ := hRE'
  have hb := sr2lake6_cls_bridge φ inst π (sr2lake8AffF S L n η N es π numR φ) rd sr2lcξ0 ⟨0, hR⟩ ⟨0, hJ⟩
  have hcls := sr2lake9_cls_le φ
  have e1 : nE = lst.length := by rw [hE] at hl0; exact_mod_cast hl0
  have e2 : nC = (sr2lake4Cls φ).length := by
    rw [hC] at hcl0
    have : nC = (List.map (fun c => (c.pop, c.sig))
      ((sr2lvtTups inst π (sr2lake8AffF S L n η N es π numR φ) rd sr2lcξ0 (sr2lagLab φ π ⟨0, hR⟩ ⟨0, hJ⟩)))).length := by
      exact_mod_cast hcl0
    rw [this, hb]
  refine ⟨?_, ?_⟩
  · rw [e1, ← List.toFinset_card_of_nodup hnd, hset]
    have hc : (sr2lcEdges inst π (sr2lake8AffF S L n η N es π numR φ)).card ≤
        sr2lake8EB numR numJ (sr2lakLay L n η N es) := by
      rw [← sr2lkrg_EL_toFinset inst π]
      exact (List.toFinset_card_le _).trans hELc
    exact hc.trans hEBc
  · rw [e2]; exact hcls


theorem sr2lakat24_toff_eq {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} {η : ℚ} {N : ℕ} {es : List ℕ}
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (rd : Sr2lcRd numI w) (hR : 0 < numR) (hJ : 0 < numJ)
    (φf : Fin (sr2lake2Fam S L n η N es inst π rd).nd → Fin (sr2lake2Fam S L n η N es inst π rd).rad)
    (φ' : Sr2lakDig ((sr2laktrRc S L n).lay η N es)) (h : sr2lcDigits φ' = sr2lcDigits φf) :
    sr2lake4Toff φ' (sr2lagNTb ((sr2laktrRc S L n).lay η N es)) =
      (((sr2lake2Fam S L n η N es inst π rd).tups φf sr2lcξ0).map fun c => (c.pop, c.sig)).length := by
  revert φf
  unfold sr2lake2Fam
  generalize hF : sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π rd = F
  rw [sr2lakFam_pos _ η N es inst π rd hR hJ] at hF
  subst hF
  intro φf h
  have hφ : φ' = φf := by
    funext i
    have := congrArg (fun l => l.getD i.val 0) h
    simp [sr2lcDigits, List.getD_eq_getElem?_getD] at this
    refine Fin.ext (this.trans ?_)
    have hi : i.val < (sr2lakFamOf ((sr2lagGeoMap (sr2laktrRc S L n)).fd η N es inst π rd hR hJ) inst π rd).nd := i.2
    simp only [hi, dite_true]; rfl
  subst hφ
  have hb := sr2lake6_cls_bridge φ' inst π (sr2lake8AffF S L n η N es π numR φ') rd sr2lcξ0 ⟨0, hR⟩ ⟨0, hJ⟩
  have : (List.map (fun c => (c.pop, c.sig))
      ((sr2lvtTups inst π (sr2lake8AffF S L n η N es π numR φ') rd sr2lcξ0 (sr2lagLab φ' π ⟨0, hR⟩ ⟨0, hJ⟩)))).length =
      sr2lake4Toff φ' (sr2lagNTb ((sr2laktrRc S L n).lay η N es)) := by
    rw [hb, sr2lake6_cls_len]
  exact this.symm

theorem sr2lakat24_hEb {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} {η : ℚ} {N : ℕ} {es : List ℕ}
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP}
    (hlayOK : Sr2lagLayOK (sr2lakLay L n η N es) (sr2lakM L))
    (φ : Sr2lakDig ((sr2laktrRc S L n).lay η N es)) (hX : Sr2lakaGoodX φ)
    (v₀ : Fin numR) (j₀ : Fin numJ) :
    ∀ lst : List (Sr2lcEdge numR numJ nP), lst.toFinset = sr2lcEdges inst π (sr2lake8AffF S L n η N es π numR φ) →
      ∀ x ∈ lst, Sr2lakat7Eb φ π v₀ j₀ x := by
  intro lst hset x hx
  have H := sr2lal_hyp φ π hlayOK (numR := numR) fun _ => sr2lag_rankB_lt hlayOK φ hX.1 _ _
  have hx' : x ∈ sr2lcEdges inst π (sr2latlFr _ (sr2lakM L) φ π) := by
    have : x ∈ lst.toFinset := List.mem_toFinset.2 hx
    rw [hset] at this
    exact this
  exact ⟨by have := (sr2latl_edge_tb φ v₀ j₀ H hx').1; rwa [show (sr2lagLab φ π v₀ j₀).nT = sr2lake4Toff φ (sr2lagNTb _) from sr2lake3_tups_len φ] at this, (sr2latl_edge_tb φ v₀ j₀ H hx').2.1⟩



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


set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lakat28_edges_iff {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} {η : ℚ} {N : ℕ} {es : List ℕ}
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (rd : Sr2lcRd numI w) (hR : 0 < numR) (hJ : 0 < numJ)
    (φf : Fin (sr2lake2Fam S L n η N es inst π rd).nd → Fin (sr2lake2Fam S L n η N es inst π rd).rad)
    (φ' : Sr2lakDig ((sr2laktrRc S L n).lay η N es)) (h : sr2lcDigits φ' = sr2lcDigits φf)
    (μ : ℕ → ℤ) (E C nb : ℕ) :
    Sr2lcEdgesAt μ E C nb inst ((sr2lake2Fam S L n η N es inst π rd).pv π)
      ((sr2lake2Fam S L n η N es inst π rd).frame φf) ((sr2lake2Fam S L n η N es inst π rd).etup φf)
      (((sr2lake2Fam S L n η N es inst π rd).tups φf sr2lcξ0).map fun c => (c.pop, c.sig)) ↔
    Sr2lcEdgesAt μ E C nb inst π
      ((((sr2lagGeoMap (sr2laktrRc S L n)).fd η N es inst π rd hR hJ).dat φ').frame π)
      (sr2lagLab φ' π ⟨0, hR⟩ ⟨0, hJ⟩).etup
      ((sr2lvtTups inst π ((((sr2lagGeoMap (sr2laktrRc S L n)).fd η N es inst π rd hR hJ).dat φ').frame π)
        rd sr2lcξ0 (((sr2lagGeoMap (sr2laktrRc S L n)).fd η N es inst π rd hR hJ).dat φ').lab).map
        fun c => (c.pop, c.sig)) := by
  revert φf
  unfold sr2lake2Fam
  generalize hF : sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π rd = F
  rw [sr2lakFam_pos _ η N es inst π rd hR hJ] at hF
  subst hF
  intro φf h
  have hφ : φ' = φf := by
    funext i
    have := congrArg (fun l => l.getD i.val 0) h
    simp [sr2lcDigits, List.getD_eq_getElem?_getD] at this
    refine Fin.ext (this.trans ?_)
    have hi : i.val < (sr2lakFamOf ((sr2lagGeoMap (sr2laktrRc S L n)).fd η N es inst π rd hR hJ) inst π rd).nd := i.2
    simp only [hi, dite_true]; rfl
  subst hφ
  rw [sr2lakFamOf_pv]
  exact Iff.rfl

theorem sr2lakat28_hRE {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w)) (lab : Sr2lvtLab numR numJ nP)
    (μ : ℕ → ℤ) (E C nb : ℕ)
    (h : Sr2lcEdgesAt μ E C nb inst π F lab.etup
      ((sr2lvtTups inst π F rd ξ lab).map fun c => (c.pop, c.sig))) :
    ∃ lst : List (Sr2lcEdge numR numJ nP), lst.Nodup ∧
      lst.toFinset = sr2lcEdges inst π F ∧ μ E = (lst.length : ℤ) ∧
      (∀ q (hq : q < lst.length),
        μ (E + 1 + 5 * q) = ((lst[q]).1.val : ℤ) ∧ μ (E + 1 + 5 * q + 1) = ((lst[q]).2.1.val : ℤ) ∧
        μ (E + 1 + 5 * q + 2) = ((lst[q]).2.2.1.val : ℤ) ∧ μ (E + 1 + 5 * q + 3) = ((lst[q]).2.2.2.val : ℤ) ∧
        μ (E + 1 + 5 * q + 4) = (lab.etup lst[q] : ℤ)) ∧
      (∀ τ < lab.nT, (lab.sig τ).length = nb) ∧
      (∀ τ < lab.nT, μ (C + 1 + (1 + nb) * τ) = (lab.pop τ : ℤ) ∧
        ∀ r < nb, μ (C + 1 + (1 + nb) * τ + 1 + r) = (((lab.sig τ).getD r 0 : ℕ) : ℤ)) := by
  obtain ⟨lst, hnd, hset, hlen, hed, hCL, hcl⟩ := h
  have hl : ((sr2lvtTups inst π F rd ξ lab).map fun c => (c.pop, c.sig)).length = lab.nT := by simp
  have hcls := fun τ (hτ : τ < lab.nT) => hcl τ (by rw [hl]; exact hτ)
  have key : ∀ τ (hτ : τ < lab.nT), (lab.sig τ).length = nb ∧ μ (C + 1 + (1 + nb) * τ) = (lab.pop τ : ℤ) ∧
      ∀ r < nb, μ (C + 1 + (1 + nb) * τ + 1 + r) = (((lab.sig τ).getD r 0 : ℕ) : ℤ) := by
    intro τ hτ
    obtain ⟨a1, a2, a3⟩ := hcls τ hτ
    simp [sr2lvtTups, sr2lvtTup, hτ] at a1 a2 a3
    refine ⟨a2, a1, fun r hr => ?_⟩
    have := a3 r (by omega)
    rw [this, List.getD_eq_getElem _ _ (by omega)]
  exact ⟨lst, hnd, hset, hlen, hed, fun τ hτ => (key τ hτ).1, fun τ hτ => ⟨(key τ hτ).2.1, (key τ hτ).2.2⟩⟩

theorem sr2lakat28_cnts {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} {η : ℚ} {N : ℕ} {es : List ℕ}
    {numI capA nT Cn : ℕ} {cR cJ : ℕ → ℕ}
    (h : Sr2lakat10Cnt S L n η N es numI capA nT cR cJ) (hC : ⌈sr2lakat10P S L n η N es⌉₊ ≤ Cn) :
    nT ≤ Cn ∧ sr2lake3vPS cR nT ≤ Cn ∧ sr2lake3vPS cJ nT ≤ Cn ∧ sr2lake3tPsV cR cJ 1 nT ≤ Cn := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := h
  have key : ∀ x : ℕ, (x : ℝ) ≤ sr2lakat10P S L n η N es → x ≤ Cn := fun x hx =>
    (Nat.cast_le.1 (hx.trans (Nat.le_ceil _))).trans hC
  refine ⟨key _ h1, key _ h2, key _ h3, key _ ?_⟩
  unfold sr2lake3tPsV
  simpa using h4

theorem sr2lakat28_caps (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)
    {numR numJ nP : ℕ} (hR : numR ≤ sr2lake8XR S η N es) (hJ : numJ ≤ sr2lake8XJ S η N es)
    (hP : nP ≤ sr2lake8XP S η N es) :
    numR ≤ sr2lakat27Cn S L n η N es 0 ∧ numJ ≤ sr2lakat27Cn S L n η N es 0 ∧ nP ≤ sr2lakat27Cn S L n η N es 0 ∧
    numJ + nP ≤ sr2lakat27Cn S L n η N es 0 ∧ sr2lagNTb (sr2lakLay L n η N es) ≤ sr2lakat27Cn S L n η N es 0 ∧
    L.nb ≤ sr2lakat27Cn S L n η N es 0 ∧ (sr2lakLay L n η N es).FT + (sr2lakLay L n η N es).OT ≤ sr2lakat27Cn S L n η N es 0 ∧
    L.np ≤ sr2lakat27Cn S L n η N es 0 ∧ sr2lake8EBc S L n η N es ≤ sr2lakat27Cn S L n η N es 0 ∧
    ⌈sr2lakat10P S L n η N es⌉₊ ≤ sr2lakat27Cn S L n η N es 0 := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := sr2lakat17_Cn_ge S L n η N es
  have hXR : 1 ≤ sr2lake8XR S η N es := by unfold sr2lake8XR srExpSizeExact; exact Nat.one_le_two_pow
  have e : sr2lakat17Cn S L n η N es = sr2lake7Cnt (sr2lakLay L n η N es) (sr2lake8XR S η N es)
      (sr2lake8XJ S η N es) (sr2lake8XP S η N es) (sr2lake8EBc S L n η N es) +
      ⌈sr2lakat10P S L n η N es⌉₊ + L.nb := rfl
  have e2 : sr2lakat27Cn S L n η N es 0 = sr2lakat17Cn S L n η N es + L.np + 0 * (Nat.log2 N + 1) := rfl
  unfold sr2lake7Cnt at e
  have h1 : sr2lake8XJ S η N es ≤ sr2lake8XR S η N es * sr2lake8XJ S η N es := Nat.le_mul_of_pos_left _ hXR
  have h2 : sr2lake8XP S η N es ≤ sr2lake8XR S η N es * sr2lake8XP S η N es := Nat.le_mul_of_pos_left _ hXR
  have h3 : sr2lake4WT (sr2lakLay L n η N es) ≤ sr2lake8XR S η N es * sr2lake4WT (sr2lakLay L n η N es) :=
    Nat.le_mul_of_pos_left _ hXR
  have h4 : sr2lake4WT (sr2lakLay L n η N es) = (sr2lakLay L n η N es).FT + (sr2lakLay L n η N es).OT := rfl
  generalize sr2lake8XR S η N es * sr2lake8XJ S η N es = a1 at *
  generalize sr2lake8XR S η N es * sr2lake8XP S η N es = a2 at *
  generalize sr2lake8XR S η N es * sr2lake4WT (sr2lakLay L n η N es) = a3 at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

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


/-! AT31c: arithmetic lemmas for AT31b (prefix `sr2lakat31`). -/
set_option linter.unusedVariables false
namespace APSPResearch.Modular.SharedRows
open Light

theorem sr2lakat31_N_le_sum (N numR numI numJ w : ℕ) : N ≤ sr2lkrwSum (sr2lkrwPs N numR numI numJ w) := by
  show N ≤ N + numR + numI + numJ + 2 ^ w + 1
  have := Nat.zero_le (2 ^ w)
  omega

/-- `9 Cn <= 3 G` from `Cn <= cC N^dC`, `3 cC <= cG`, `dC <= dG`. -/
theorem sr2lakat31_G9 {cG dG cC dC N Cn numR numI numJ w : ℕ} (hCG : 3 * cC ≤ cG ∧ dC ≤ dG)
    (hCn : Cn ≤ cC * N ^ dC) :
    9 * Cn ≤ 3 * sr2lkrwBnd cG dG (sr2lkrwPs N numR numI numJ w) := by
  obtain ⟨h1, h2⟩ := hCG
  have hZ1 : 1 ≤ sr2lkrwSum (sr2lkrwPs N numR numI numJ w) := by simp [sr2lkrwSum]
  have hN := sr2lakat31_N_le_sum N numR numI numJ w
  have p1 : N ^ dC ≤ sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ dC := Nat.pow_le_pow_left hN _
  have p2 : sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ dC ≤ sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ dG :=
    Nat.pow_le_pow_right hZ1 h2
  unfold sr2lkrwBnd
  generalize sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ dG = a at *
  generalize sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ dC = b at *
  have := Nat.mul_le_mul_right a h1
  have := Nat.mul_le_mul_left cC (p1.trans p2)
  have := Nat.mul_le_mul_left cC p1
  nlinarith [Nat.mul_le_mul_left cC (p1.trans p2), Nat.mul_le_mul_right a h1, Nat.mul_le_mul_left cC p2]


theorem sr2lakat31_Cn_Z {Cn cC dC N numR numI numJ w : ℕ} (hCn : Cn ≤ cC * N ^ dC) :
    Cn ≤ cC * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ dC :=
  hCn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (sr2lakat31_N_le_sum N numR numI numJ w) _))

theorem sr2lakat31_w5 {x B Z Cn : ℕ} (hx : x ≤ Cn) : x ≤ 8 * (B + Z + Cn + 1) ^ 5 := by
  have h1 : Cn + 1 ≤ (B + Z + Cn + 1) ^ 5 := by
    calc Cn + 1 ≤ B + Z + Cn + 1 := by omega
      _ ≤ (B + Z + Cn + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
  omega

theorem sr2lakat31_w5m {x y B Z Cn : ℕ} (hx : x ≤ Cn) (hy : y ≤ Cn) : x * y ≤ 8 * (B + Z + Cn + 1) ^ 5 := by
  have h0 : x * y ≤ Cn * Cn := Nat.mul_le_mul hx hy
  have h1 : Cn * Cn ≤ (B + Z + Cn + 1) ^ 5 := by
    have a : Cn ≤ B + Z + Cn + 1 := by omega
    have := Nat.mul_le_mul a a
    refine this.trans ?_
    calc (B + Z + Cn + 1) * (B + Z + Cn + 1) = (B + Z + Cn + 1) ^ 2 := by ring
      _ ≤ (B + Z + Cn + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

theorem sr2lakat31_BG {cD dD cG dG Z : ℕ} (hZ : 1 ≤ Z) (hc : cD ≤ cG) (hd : dD ≤ dG) :
    cD * Z ^ dD ≤ cG * Z ^ dG :=
  Nat.mul_le_mul hc (Nat.pow_le_pow_right hZ hd)

theorem sr2lakat31_ZG {cG dG Z : ℕ} (hZ : 1 ≤ Z) (hc : 1 ≤ cG) (hd : 1 ≤ dG) : Z ≤ cG * Z ^ dG :=
  calc Z = 1 * Z ^ 1 := by simp
    _ ≤ cG * Z ^ dG := Nat.mul_le_mul hc (Nat.pow_le_pow_right hZ hd)

theorem sr2lakat31_M5 {M : ℕ} (h : 3 ≤ M) : 81 * M ≤ M ^ 5 := by
  have : M ^ 5 = M * M ^ 4 := by ring
  have h4 : 81 ≤ M ^ 4 := by
    calc 81 = 3 ^ 4 := by norm_num
      _ ≤ M ^ 4 := Nat.pow_le_pow_left h 4
  rw [this]; nlinarith

theorem sr2lakat31_P2 {a b M : ℕ} (ha : a ≤ M) (hb : b ≤ M) (hM : 1 ≤ M) : a * b ≤ M ^ 5 :=
  (Nat.mul_le_mul ha hb).trans (by rw [← sq]; exact Nat.pow_le_pow_right hM (by norm_num))

theorem sr2lakat31_P3 {a b c M : ℕ} (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) (hM : 1 ≤ M) : a * b * c ≤ M ^ 5 :=
  (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc).trans (by
    rw [show M * M * M = M ^ 3 by ring]; exact Nat.pow_le_pow_right hM (by norm_num))

theorem sr2lakat31_P4 {a b c d M : ℕ} (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) (hd : d ≤ M) (hM : 1 ≤ M) :
    a * b * c * d ≤ M ^ 5 :=
  (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd).trans (by
    rw [show M * M * M * M = M ^ 4 by ring]; exact Nat.pow_le_pow_right hM (by norm_num))

theorem sr2lakat31_P5 {a b c d e M : ℕ} (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) (hd : d ≤ M) (he : e ≤ M) :
    a * b * c * d * e ≤ M ^ 5 :=
  (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd) he).trans (by
    rw [show M * M * M * M * M = M ^ 5 by ring])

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


set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light


/-- The uniform word scale. -/
def sr2lakat22Zb (a Cn : ℕ) : ℕ := 17 ^ (12 * a + 12) * (Cn + 1) ^ 12

/-- The sum of all the constant scratch depths (`S' >= PARB + D`). -/
def sr2lakat22D : ℕ :=
  sr2lakat1GrpD + sr2lakat2DsD + sr2lake3tPsD + sr2lake3vIvD + sr2lakat2ErD + sr2lakat2EnD + sr2lakat2E9D +
    sr2lake3tCpD + sr2lake3tIlD + sr2lake3vVoD + sr2lake3vJoD + 20

section Helpers
variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

theorem sr2lakat22_trv_le (c k : ℕ) : sr2lake3TRv φ c k ≤ k := by
  unfold sr2lake3TRv
  exact (List.length_filter_le _ _).trans (by simp)

theorem sr2lakat22_snv_le (c s : ℕ) : sr2lake3SNv φ c s ≤ s := by
  unfold sr2lake3SNv
  exact (List.length_filter_le _ _).trans (by simp)

theorem sr2lakat22_dst_le (c s k : ℕ) : sr2lake3DSt φ c s k ≤ 2 * k := by
  induction k with
  | zero => simp [sr2lake3DSt]
  | succ k ih =>
    simp only [sr2lake3DSt]
    split_ifs <;> omega

theorem sr2lakat22_pm_lt {P Q k : ℕ} (hk : k < P + Q) : sr2lake3Pm P Q k < P + Q := by
  unfold sr2lake3Pm; split_ifs <;> omega

theorem sr2lakat22_dg_le {fl W1 P Q : ℕ} {g1 g2 : ℕ → ℕ → ℕ} {c k M : ℕ} (hfl : fl = 1 ∨ fl = 3)
    (h1 : ∀ s < P + Q, g1 c s ≤ 2 * M + 1) (h2 : ∀ s < P + Q, g2 c s ≤ M)
    (hk : k < P + Q) (hM1 : fl = 1 → ∀ s < P + Q, g1 c s ≤ M) :
    sr2lakat2Dg fl W1 P Q g1 g2 c k ≤ M := by
  have hp := sr2lakat22_pm_lt (P := P) (Q := Q) hk
  unfold sr2lakat2Dg sr2lake3DsV
  rcases hfl with rfl | rfl
  · simp; exact hM1 rfl _ hp
  · simp only [show (3:ℕ) ≠ 0 by norm_num, show (3:ℕ) ≠ 1 by norm_num, show (3:ℕ) ≠ 2 by norm_num, if_false]
    have := h1 _ hp; have := h2 _ hp
    split_ifs <;> omega

theorem sr2lakat22_le_sum (f : ℕ → ℕ) {n j : ℕ} (hj : j < n) : f j ≤ sr2lake3vPS f n := by
  unfold sr2lake3vPS
  exact Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)

theorem sr2lakat22_psV0 (f : ℕ → ℕ) (i : ℕ) : sr2lake3tPsV f f 0 i = sr2lake3vPS f i := by
  simp [sr2lake3tPsV, sr2lake3vPS]

theorem sr2lakat22_pool_lt {numJ nP : ℕ} (π : Fin numJ → Fin nP) (j : ℕ) (hj : j < numJ) :
    sr2lakat2Pool π j < nP := by
  unfold sr2lakat2Pool; rw [dif_pos hj]; exact (π ⟨j, hj⟩).isLt

theorem sr2lakat22_rwv_le (gC gI : ℕ → ℕ) (WR U w num u pre M : ℕ) (hg : ∀ k < WR, gI k ≤ M) :
    sr2lake3RwV gC gI WR U w num u pre ≤ (pre + 2 ^ U * (num / w + 1) + u) * 2 ^ WR + WR * 2 ^ M := by
  unfold sr2lake3RwV
  have h1 : ∑ k ∈ Finset.range WR, (1 - gC k) ≤ WR :=
    calc _ ≤ ∑ k ∈ Finset.range WR, 1 := Finset.sum_le_sum (fun k _ => Nat.sub_le _ _)
      _ = WR := by simp
  have h2 : 2 ^ (∑ k ∈ Finset.range WR, (1 - gC k)) ≤ 2 ^ WR := Nat.pow_le_pow_right (by norm_num) h1
  have h3 : pre + (u % 2 ^ U * (num / w + 1) + u / w) ≤ pre + 2 ^ U * (num / w + 1) + u := by
    have a1 : u % 2 ^ U ≤ 2 ^ U := (Nat.mod_lt _ (by positivity)).le
    have a2 : u / w ≤ u := Nat.div_le_self _ _
    have := Nat.mul_le_mul_right (num / w + 1) a1
    omega
  have h4 : ∑ k ∈ Finset.range WR, (1 - gC k) * (u.testBit (U + k)).toNat * 2 ^ gI k ≤ WR * 2 ^ M :=
    calc _ ≤ ∑ k ∈ Finset.range WR, 2 ^ M := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hk' := hg k (Finset.mem_range.1 hk)
          have b1 : 1 - gC k ≤ 1 := Nat.sub_le _ _
          have b2 : (u.testBit (U + k)).toNat ≤ 1 := Bool.toNat_le _
          have b3 : 2 ^ gI k ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hk'
          calc _ ≤ 1 * 1 * 2 ^ M := Nat.mul_le_mul (Nat.mul_le_mul b1 b2) b3
            _ = 2 ^ M := by simp
      _ = WR * 2 ^ M := by simp
  exact Nat.add_le_add (Nat.mul_le_mul h3 h2) h4

end Helpers

open Lean Meta Elab Tactic in
meta partial def sr2lakat22MkUp (U : Lean.Expr) (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => mkAppM ``HAdd.hAdd #[← sr2lakat22MkUp U a, ← sr2lakat22MkUp U b]
  | (``HMul.hMul, #[_, _, _, _, a, b]) => mkAppM ``HMul.hMul #[← sr2lakat22MkUp U a, ← sr2lakat22MkUp U b]
  | (``HPow.hPow, #[_, _, _, _, a, k]) =>
    match k.getAppFnArgs with
    | (``OfNat.ofNat, _) =>
      match a.getAppFnArgs with
      | (``OfNat.ofNat, _) => return e
      | _ => do mkAppM ``HPow.hPow #[← sr2lakat22MkUp U a, k]
    | _ => return U
  | (``OfNat.ofNat, _) => return e
  | _ => return U

open Lean Meta Elab Tactic in
/-- `bnd_up U`: replace the goal `lhs ≤ rhs` by `lhs ≤ lhs[atoms := U]` and `lhs[atoms := U] ≤ rhs`. -/
elab "bnd_up " u:term : tactic => withMainContext do
  let g ← getMainGoal
  let t ← whnfR (← instantiateMVars (← g.getType))
  let (``LE.le, #[_, _, lhs, rhs]) := t.getAppFnArgs | throwError "not ≤ {t}"
  let U ← Term.elabTerm u none
  let lU ← sr2lakat22MkUp U lhs
  let m1 ← mkFreshExprMVar (← mkAppM ``LE.le #[lhs, lU])
  let m2 ← mkFreshExprMVar (← mkAppM ``LE.le #[lU, rhs])
  g.assign (← mkAppM ``le_trans #[m1, m2])
  replaceMainGoal [m1.mvarId!, m2.mvarId!]

theorem sr2lakat22_Zb {a Cn U : ℕ} (hUd : U = 17 ^ a * (Cn + 1)) :
    sr2lakat22Zb a Cn = 17 ^ 12 * U ^ 12 := by
  subst hUd; unfold sr2lakat22Zb; rw [mul_pow, ← pow_mul]; ring

theorem sr2lakat22_word {S' a Cn U X : ℕ} {wd : ℤ} (hUd : U = 17 ^ a * (Cn + 1))
    (hword : ((S' + 2 ^ 20 * sr2lakat22Zb a Cn : ℕ) : ℤ) ≤ wd) (hX : X ≤ 2 ^ 20 * (17 ^ 12 * U ^ 12)) :
    ((S' + X : ℕ) : ℤ) ≤ wd := by
  rw [sr2lakat22_Zb hUd] at hword
  refine le_trans ?_ hword
  exact_mod_cast Nat.add_le_add_left hX _

theorem sr2lakat22_wordA {S' a Cn U X Y : ℕ} {wd : ℤ} (hUd : U = 17 ^ a * (Cn + 1)) (hY : Y = S' + X)
    (hword : ((S' + 2 ^ 20 * sr2lakat22Zb a Cn : ℕ) : ℤ) ≤ wd) (hX : X ≤ 2 ^ 20 * (17 ^ 12 * U ^ 12)) :
    ((Y : ℕ) : ℤ) ≤ wd := by
  rw [hY]; exact sr2lakat22_word hUd hword hX

theorem sr2lakat22_word0 {S' a Cn U X : ℕ} {wd : ℤ} (hUd : U = 17 ^ a * (Cn + 1))
    (hword : ((S' + 2 ^ 20 * sr2lakat22Zb a Cn : ℕ) : ℤ) ≤ wd) (hX : X ≤ 2 ^ 20 * (17 ^ 12 * U ^ 12)) :
    ((X : ℕ) : ℤ) ≤ wd := by
  rw [sr2lakat22_Zb hUd] at hword
  refine le_trans ?_ hword
  exact_mod_cast (hX.trans (Nat.le_add_left _ _))

/-- unfold the layout projections of `sr2lakat11PP`. -/
macro "pos_unf" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [sr2lakat11PP, sr2lakat3PP, sr2lakat1GP, Sr2lakat3P.fin, Sr2lakat3P.JOFA,
    Sr2lakat3P.VOFA, Sr2lakat3P.TTA, Sr2lakat3P.SIGA, Sr2lakat3P.E9, Sr2lakat3P.EN, Sr2lakat3P.ER, Sr2lakat3P.KI,
    Sr2lakat3P.INV, Sr2lakat3P.SB, Sr2lakat3P.PJ, Sr2lakat3P.PV, Sr2lakat3P.PI, Sr2lakat3P.PC, Sr2lakat3P.RI,
    Sr2lakat3P.RC, Sr2lakat1GP.End, Sr2lakat1GP.A7, Sr2lakat1GP.A6, Sr2lakat1GP.A5, Sr2lakat1GP.A4,
    Sr2lakat1GP.A3, Sr2lakat1GP.A2, Sr2lakat1GP.A1] $[$loc]?)

set_option hygiene false in
/-- close `poly(U) ≤ C * U^10` -/
macro "bnd_close" : tactic => `(tactic| ((try ring_nf); linarith only [hpU 0 (by norm_num), hpU 1 (by norm_num), hpU 2 (by norm_num), hpU 3 (by norm_num), hpU 4 (by norm_num), hpU 5 (by norm_num), hpU 6 (by norm_num), hpU 7 (by norm_num), hpU 8 (by norm_num), hpU 9 (by norm_num), hpU 10 (by norm_num), hpU 11 (by norm_num), Nat.zero_le (U ^ 12)]))

set_option maxHeartbeats 16000000 in
/-- **R3 statement.** -/
theorem sr2lakat22_gd {lim : Limits} {P : Program} {b m np nb : ℕ} {x : Sr2lakat4bIx} {pg : ℕ}
    (hpg : pg = b + 17)
    (hhd : ∀ j (hj : j < sr2lakat18NH), P[b + j]? =
      some ((sr2lakat18Head m np nb x b)[j]'(by rw [sr2lakat18Head_len]; exact hj)))
    {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (v₀ : Fin numR) (j₀ : Fin numJ) (ed : ℕ → ℕ → ℕ) (pop : ℕ → ℕ) (sg : ℕ → ℕ → ℕ)
    {TUP G Tb POOL nV nJ nE nC cc PARB S' Tgb a Cn : ℕ}
    (hcc : (1 + nb) * nC = cc)
    (hA0 : TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc) + Tb ≤ PARB)
    (hS'D : PARB + sr2lakat22D ≤ S')
    (hfin : (sr2lakat11PP φ TUP G Tb POOL nb numR numJ nP nV nJ nE cc).fin ≤
      (sr2lakat11PP φ TUP G Tb POOL nb numR numJ nP nV nJ nE cc).g.PB)
    (hPOOL : POOL + numJ ≤ TUP)
    (hRelEnd : sr2lake4RelEnd lay (TUP + G + G) ≤ TUP + G + G + G)
    (hNC : nC = sr2lakat1NT φ)
    (hnVe : nV = sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lakat1NT φ))
    (hnJe : nJ = sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lakat1NT φ))
    (hsw : (S' : ℤ) ≤ lim.word) (hword : ((S' + 2 ^ 20 * sr2lakat22Zb a Cn : ℕ) : ℤ) ≤ lim.word)
    (hsum : 1 + lay.dX + lay.dZ + lay.US + lay.OS + lay.FS + lay.UT + lay.OT + lay.FT + Nat.log2 (Cn + 1) + 1 ≤ a)
    (hNTb : sr2lagNTb lay ≤ Cn) (hnT : sr2lakat1NT φ ≤ Cn)
    (hR : numR ≤ Cn) (hJ : numJ ≤ Cn) (hP : nP ≤ Cn) (hE : nE ≤ Cn) (hnb : nb ≤ Cn)
    (hJP : numJ + nP ≤ Cn)
    (hV : sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lakat1NT φ) ≤ Cn)
    (hJ' : sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lakat1NT φ) ≤ Cn)
    (hRJ : sr2lake3tPsV (sr2lagLab φ π v₀ j₀).cR (sr2lagLab φ π v₀ j₀).cJ 1 (sr2lakat1NT φ) ≤ Cn)
    (hlS : lay.labS ≤ Cn) (hlT : lay.labT ≤ Cn) (hlS1 : 1 ≤ lay.labS) (hlT1 : 1 ≤ lay.labT)
    (hwT : 1 ≤ lay.tgtW) (hwS : 1 ≤ lay.srcW) (hnP : 1 ≤ nP)
    (hedb : ∀ q < nE, ed q 0 < numR ∧ ed q 1 < numJ ∧ ed q 2 < numR ∧ ed q 3 ≤ Cn ∧ ed q 4 < nC)
    (hpop : ∀ τ < nC, pop τ ≤ Cn)
    (hsg : ∀ τ < nC, ∀ r < nb, sg τ r ≤ Cn)
    (htg : (nb * 10000 + 410000000) * ((Cn + 1) * sr2lakat17q a Cn ^ 5) ≤ Tgb) :
    Nonempty (Sr2lakat12GD { lim with space := S' } P pg φ π v₀ j₀ ed pop sg
      (sr2lakat11PP φ TUP G Tb POOL nb numR numJ nP nV nJ nE cc) Tgb) := by
  have hq : ∀ j (hj : j < sr2lakat18NH) v, (sr2lakat18Head m np nb x b)[j]'(by rw [sr2lakat18Head_len]; exact hj) = v →
      P[b + j]? = some v := fun j hj v h => by rw [hhd j hj, h]
  have hq' : ∀ j (hj : j < sr2lakat18NH) v, (sr2lakat18Head m np nb x b)[j]'(by rw [sr2lakat18Head_len]; exact hj) = v →
      ∀ i, i = b + j → P[i]? = some v := fun j hj v h i hi => by subst hi; exact hq j hj v h
  have hPPe : ∀ {p : Sr2lakat3P}, p = sr2lakat11PP φ TUP G Tb POOL nb numR numJ nP nV nJ nE cc →
      p.g.H = TUP + 3 * G ∧ p.g.PB = TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc) + Tb ∧
      p.g.A0 = TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc) ∧ p.g.REL = TUP + G + G ∧
      p.EDG = TUP + 3 * G + 48 ∧ p.CLS = TUP + 3 * G + 48 + (1 + 5 * nE) ∧ p.POOL = POOL ∧ p.nb = nb ∧
      p.nE = nE ∧ p.g.NTb = sr2lagNTb lay ∧ p.g.nT = sr2lakat1NT φ := by
    intro p hp; subst hp; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨eH, ePB, eA0, eREL, eEDG, eCLS, ePOOL, enb, enE, eNTb, enT⟩ := hPPe rfl
  obtain ⟨U, hUd⟩ : ∃ U, U = 17 ^ a * (Cn + 1) := ⟨_, rfl⟩
  have hU1 : 1 ≤ U := by
    rw [hUd]; exact Nat.mul_pos (by positivity) (Nat.succ_pos _)
  have hp17a : 1 ≤ 17 ^ a := Nat.one_le_pow _ _ (by norm_num)
  have hCnU : Cn ≤ U := by rw [hUd]; exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hpU : ∀ k, k ≤ 12 → U ^ k ≤ U ^ 12 := fun k hk => Nat.pow_le_pow_right hU1 hk
  have hp2 : ∀ k, k ≤ a → 2 ^ k ≤ U := fun k hk => by
    rw [hUd]
    calc 2 ^ k ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hk
      _ ≤ 17 ^ a := Nat.pow_le_pow_left (by norm_num) _
      _ ≤ 17 ^ a * (Cn + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hp17 : ∀ k, k ≤ a → 17 ^ k ≤ U := fun k hk => by
    rw [hUd]
    calc 17 ^ k ≤ 17 ^ a := Nat.pow_le_pow_right (by norm_num) hk
      _ ≤ 17 ^ a * (Cn + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have haU : a ≤ U := ((Nat.lt_two_pow_self).le).trans (hp2 a le_rfl)
  have wUT : lay.UT ≤ a := by linarith only [hsum]
  have wOT : lay.OT ≤ a := by linarith only [hsum]
  have wFT : lay.FT ≤ a := by linarith only [hsum]
  have wUS : lay.US ≤ a := by linarith only [hsum]
  have wOS : lay.OS ≤ a := by linarith only [hsum]
  have wFS : lay.FS ≤ a := by linarith only [hsum]
  have wdX : lay.dX ≤ a := by linarith only [hsum]
  have wdZ : lay.dZ ≤ a := by linarith only [hsum]
  have wT : lay.FT + lay.OT ≤ a := by linarith only [hsum]
  have wS : lay.FS + lay.OS ≤ a := by linarith only [hsum]
  have wT3 : lay.UT + lay.OT + lay.FT ≤ a := by linarith only [hsum]
  have wS3 : lay.US + lay.OS + lay.FS ≤ a := by linarith only [hsum]
  have wW4 : sr2lake4W lay ≤ a := by unfold sr2lake4W; linarith only [hsum]
  have wuT : lay.UT + (lay.FT + lay.OT) + 1 ≤ a := by linarith only [hsum]
  have wuS : lay.US + (lay.FS + lay.OS) + 1 ≤ a := by linarith only [hsum]
  have hlogA : Nat.log2 (Cn + 1) + 1 ≤ a := by linarith only [hsum]
  have hCna : Cn < 2 ^ a := by
    have := (Nat.lt_log2_self (n := Cn + 1))
    calc Cn < Cn + 1 := Nat.lt_succ_self _
      _ < 2 ^ (Nat.log2 (Cn + 1) + 1) := this
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hlogA
  have hUTU : lay.UT ≤ U := wUT.trans haU
  have hOTU : lay.OT ≤ U := wOT.trans haU
  have hFTU : lay.FT ≤ U := wFT.trans haU
  have hUSU : lay.US ≤ U := wUS.trans haU
  have hOSU : lay.OS ≤ U := wOS.trans haU
  have hFSU : lay.FS ≤ U := wFS.trans haU
  have hdXU : lay.dX ≤ U := wdX.trans haU
  have hdZU : lay.dZ ≤ U := wdZ.trans haU
  have h2UT : 2 ^ lay.UT ≤ U := hp2 _ wUT
  have h2US : 2 ^ lay.US ≤ U := hp2 _ wUS
  have h2T : 2 ^ (lay.FT + lay.OT) ≤ U := hp2 _ wT
  have h2S : 2 ^ (lay.FS + lay.OS) ≤ U := hp2 _ wS
  have h17X : 17 ^ lay.dX ≤ U := hp17 _ wdX
  have h17Z : 17 ^ lay.dZ ≤ U := hp17 _ wdZ
  have hWT : lay.FT + lay.OT ≤ U := wT.trans haU
  have hWS : lay.FS + lay.OS ≤ U := wS.trans haU
  have hW4U : sr2lake4W lay ≤ U := wW4.trans haU
  have hRU : numR ≤ U := hR.trans hCnU
  have hJU : numJ ≤ U := hJ.trans hCnU
  have hPU : nP ≤ U := hP.trans hCnU
  have hEU : nE ≤ U := hE.trans hCnU
  have hbU : nb ≤ U := hnb.trans hCnU
  have hNbU : sr2lagNTb lay ≤ U := hNTb.trans hCnU
  have hnTU : sr2lakat1NT φ ≤ U := hnT.trans hCnU
  have hlSU : lay.labS ≤ U := hlS.trans hCnU
  have hlTU : lay.labT ≤ U := hlT.trans hCnU
  have hVU : nV ≤ U := (hnVe ▸ hV).trans hCnU
  have hJ'U : nJ ≤ U := (hnJe ▸ hJ').trans hCnU
  have htgtU : lay.tgtW ≤ U := by
    have : lay.tgtW = 2 ^ (lay.UT + lay.OT + lay.FT) * lay.labT := by
      unfold Sr2lakLay.tgtW; rw [pow_add, pow_add]
    rw [this, hUd]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) wT3 |>.trans (Nat.pow_le_pow_left (by norm_num) _)) (Nat.le_succ_of_le hlT)
  have hsrcU : lay.srcW ≤ U := by
    have : lay.srcW = 2 ^ (lay.US + lay.OS + lay.FS) * lay.labS := by
      unfold Sr2lakLay.srcW; rw [pow_add, pow_add]
    rw [this, hUd]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) wS3 |>.trans (Nat.pow_le_pow_left (by norm_num) _)) (Nat.le_succ_of_le hlS)
  have hdR : numR / lay.tgtW ≤ U := (Nat.div_le_self _ _).trans hRU
  have hdP : nP / lay.srcW ≤ U := (Nat.div_le_self _ _).trans hPU
  have h2a : 2 ^ a ≤ U := hp2 _ le_rfl
  have h2JB : 2 ^ (lay.FT + lay.OT + (lay.FS + lay.OS) + 1) ≤ U := hp2 _ (by linarith only [hsum])
  have h2T1 : 2 ^ (lay.FT + lay.OT + 1) ≤ U := hp2 _ (by linarith only [hsum])
  have h2UTW : 2 ^ (lay.UT + (lay.FT + lay.OT)) ≤ U := hp2 _ (by linarith only [hsum])
  have h2USS : 2 ^ (lay.US + (lay.FS + lay.OS)) ≤ U := hp2 _ (by linarith only [hsum])
  have hTU : sr2lake4Toff φ (sr2lagNTb lay) ≤ U := hnTU
  have hVU' : sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lake4Toff φ (sr2lagNTb lay)) ≤ U := by have := hVU; rw [hnVe] at this; exact this
  have hJU' : sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lake4Toff φ (sr2lagNTb lay)) ≤ U := by have := hJ'U; rw [hnJe] at this; exact this
  have hnbP : (sr2lakat11PP φ TUP G Tb POOL nb numR numJ nP nV nJ nE cc).nb ≤ U := hbU
  have hnEP : (sr2lakat11PP φ TUP G Tb POOL nb numR numJ nP nV nJ nE cc).nE ≤ U := hEU
  have hDgE : ∀ c < sr2lagNTb lay, ∀ k < lay.FT + lay.OT,
      sr2lakat2Dg 1 (lay.FT + lay.OT) lay.OT lay.FT (sr2lake3TRv φ) (sr2lake3TRv φ) c k ≤ a := by
    intro c _ k hk
    refine sr2lakat22_dg_le (M := a) (Or.inl rfl) (fun s hs => ?_) (fun s hs => ?_) (by linarith only [hk]) (fun _ s hs => ?_)
    · exact (sr2lakat22_trv_le φ c s).trans (by linarith only [hs, wT])
    · exact (sr2lakat22_trv_le φ c s).trans (by linarith only [hs, wT])
    · exact (sr2lakat22_trv_le φ c s).trans (by linarith only [hs, wT])
  have hDgN : ∀ c < sr2lagNTb lay, ∀ k < lay.FS + lay.OS,
      sr2lakat2Dg 3 (lay.FS + lay.OS) lay.OS lay.FS (fun c s => sr2lake3DSt φ c s (lay.FT + lay.OT))
        (sr2lake3SNv φ) c k ≤ a := by
    intro c _ k hk
    refine sr2lakat22_dg_le (M := a) (Or.inr rfl) (fun s hs => ?_) (fun s hs => ?_) (by linarith only [hk]) (fun h => absurd h (by norm_num))
    · exact (sr2lakat22_dst_le φ c s _).trans (by linarith only [wT])
    · exact (sr2lakat22_snv_le φ c s).trans (by linarith only [hs, wS])
  have hU8 : U ≤ 1024 * U ^ 12 := by
    calc U = U ^ 1 := (pow_one U).symm
      _ ≤ U ^ 12 := Nat.pow_le_pow_right hU1 (by norm_num)
      _ ≤ 1024 * U ^ 12 := Nat.le_mul_of_pos_left _ (by norm_num)
  have hfinU := hfin
  simp only [sr2lakat11PP, sr2lakat3PP, sr2lakat1GP, Sr2lakat3P.fin, Sr2lakat3P.JOFA, Sr2lakat3P.VOFA,
    Sr2lakat3P.TTA, Sr2lakat3P.SIGA, Sr2lakat3P.E9, Sr2lakat3P.EN, Sr2lakat3P.ER, Sr2lakat3P.KI,
    Sr2lakat3P.INV, Sr2lakat3P.SB, Sr2lakat3P.PJ, Sr2lakat3P.PV, Sr2lakat3P.PI, Sr2lakat3P.PC, Sr2lakat3P.RI,
    Sr2lakat3P.RC, Sr2lakat1GP.End, Sr2lakat1GP.A7, Sr2lakat1GP.A6, Sr2lakat1GP.A5, Sr2lakat1GP.A4,
    Sr2lakat1GP.A3, Sr2lakat1GP.A2, Sr2lakat1GP.A1] at hfinU
  have hT : sr2lake4Toff φ (sr2lagNTb lay) = nC := hNC.symm
  have hZ1 : 0 ≤ (numJ / nP + 1) * nP := Nat.zero_le _
  have hZ2 : 0 ≤ sr2lakat1NT φ * nb := Nat.zero_le _
  have hZ3 : 0 ≤ sr2lagNTb lay * (lay.FT + lay.OT) := Nat.zero_le _
  have hZ4 : 0 ≤ sr2lagNTb lay * (lay.FS + lay.OS) := Nat.zero_le _
  unfold sr2lakat22D at hS'D
  refine ⟨{ x1 := b + 29, pa := b + 18, pb := b + 19, pc := b + 20, x := sr2lakat18G1 b,
            ixDs := b + 54, ixPs := b + 57, pDs := b + 55, qDs := b + 56, pPs := b + 58, qPs := b + 59,
            ixF := b + 60, ixI := b + 61, ixR := b + 64, ixN := b + 67, ix9 := b + 70,
            pI := b + 62, qI := b + 63, pR := b + 65, qR := b + 66, pN := b + 68, qN := b + 69, p9 := b + 71, q9 := b + 72,
            ixS := b + 73, pS := b + 74, qS := b + 75, ixT := b + 76, pT := b + 77, qT := b + 78,
            ixV := b + 79, pV := b + 80, qV := b + 81, ixJ := b + 82, pJ := b + 83, qJ := b + 84,
            iDiv := b + 25, iPow := b + 26, iLog := b + 27,
            BD := 4 * a + 4, BV := Cn, BJ := Cn, BS := Cn, Bu := a, Bi := a,
            B := Cn * (a + 1), Bu' := a, Bi' := a, B' := Cn * (a + 1), BT := 6 * Cn + Cn * Cn + Cn + 8, B9 := 1024 * U ^ 12,
            K := (2 ^ lay.UT * (numR / lay.tgtW + 1) + Cn * (a + 1)) * 2 ^ (lay.FT + lay.OT) + (lay.FT + lay.OT) * 2 ^ a,
            K' := (Cn * (a + 1) * (2 ^ lay.US * (nP / lay.srcW + 1)) + (2 ^ lay.US * (nP / lay.srcW + 1) + Cn * (a + 1))) * 2 ^ (lay.FS + lay.OS) + (lay.FS + lay.OS) * 2 ^ a,
            Bsg := Cn,
            hpg := ?hpg, hx1 := ?hx1, hc1 := ?hc1, hpa := ?hpa, hxD := ?hxD, hpD := ?hpD, hqD := ?hqD, hxP := ?hxP, hpP := ?hpP, hqP := ?hqP, hdiv := ?hdiv, hpow := ?hpow, hlog := ?hlog, hpb := ?hpb, hxF := ?hxF, hxI := ?hxI, hpI := ?hpI, hqI := ?hqI, hxR := ?hxR, hpR := ?hpR, hqR := ?hqR, hxN := ?hxN, hpN := ?hpN, hqN := ?hqN, hx9 := ?hx9, hp9 := ?hp9, hq9 := ?hq9, hpc := ?hpc, hxS := ?hxS, hpS := ?hpS, hqS := ?hqS, hxT := ?hxT, hpT := ?hpT, hqT := ?hqT, hxV := ?hxV, hpV := ?hpV, hqV := ?hqV, hxJ := ?hxJ, hpJ := ?hpJ, hqJ := ?hqJ, hsw := ?hsw, h9 := ?h9, hfin := ?hfin, hPB := ?hPB, hEDGs := ?hEDGs, hC2 := ?hC2, hnb := ?hnb, hU := ?hU, hZX := ?hZX, hS := ?hS, hZ1 := ?hZ1, hZ2 := ?hZ2, hZ3 := ?hZ3, hHA := ?hHA, hEDGh := ?hEDGh, hEDGA := ?hEDGA, hAP := ?hAP, hg := ?hg, hRA := ?hRA, hRelH := ?hRelH, hsp := ?hsp, hW1 := ?hW1, hW2 := ?hW2, hW3 := ?hW3, hWr := ?hWr, hW4 := ?hW4, hW5 := ?hW5, hnP := ?hnP, hEnda := ?hEnda, hBDr := ?hBDr, hBDt := ?hBDt, hBDs := ?hBDs, hBDn := ?hBDn, hBV := ?hBV, hBJ := ?hBJ, hBS := ?hBS, hsp1 := ?hsp1, hsp2 := ?hsp2, hWD := ?hWD, hWV := ?hWV, hWJ := ?hWJ, hWS := ?hWS, hEDA := ?hEDA, hPOA := ?hPOA, hEndb := ?hEndb, hHI := ?hHI, hPOr := ?hPOr, hEDr := ?hEDr, hedT := ?hedT, hccC := ?hccC, hed1 := ?hed1, hBIe := ?hBIe, hxBe := ?hxBe, hUBe := ?hUBe, hKe := ?hKe, hwe := ?hwe, hBIn := ?hBIn, hxBn := ?hxBn, hUBn := ?hUBn, hKn := ?hKn, hwn := ?hwn, hB9 := ?hB9, hnP9 := ?hnP9, hedB := ?hedB, hsp1b := ?hsp1b, hspE := ?hspE, hspN := ?hspN, hsp9 := ?hsp9, hWI := ?hWI, hWE := ?hWE, hWN := ?hWN, hW9 := ?hW9, hCLSA := ?hCLSA, hBsg := ?hBsg, hHS := ?hHS, hCLSr := ?hCLSr, hBT := ?hBT, hspS := ?hspS, hspT := ?hspT, hspV := ?hspV, hspJ := ?hspJ, hWS' := ?hWS_p, hWT := ?hWT, hWV' := ?hWV_p, hWJ' := ?hWJ_p, htime := ?htime }⟩
  case hpg => subst hpg; exact hq 17 (by decide) _ rfl
  case hc1 => exact ⟨hq _ (by decide) _ rfl, hq _ (by decide) _ rfl, hq _ (by decide) _ rfl, hq _ (by decide) _ rfl,
    hq _ (by decide) _ rfl, hq _ (by decide) _ rfl, hq _ (by decide) _ rfl, hq _ (by decide) _ rfl,
    hq _ (by decide) _ rfl, hq _ (by decide) _ rfl, hq _ (by decide) _ rfl, hq _ (by decide) _ rfl,
    hq _ (by decide) _ rfl, hq _ (by decide) _ rfl, hq _ (by decide) _ rfl, hq _ (by decide) _ rfl,
    hq _ (by decide) _ rfl, hq _ (by decide) _ rfl, hq _ (by decide) _ rfl, hq _ (by decide) _ rfl,
    hq _ (by decide) _ rfl, hq _ (by decide) _ rfl, hq _ (by decide) _ rfl, hq _ (by decide) _ rfl,
    hq _ (by decide) _ rfl, hq _ (by decide) _ rfl, hq _ (by decide) _ rfl⟩
  all_goals try exact hq _ (by decide) _ rfl
  case hsw => exact hsw
  case h9 => show 9 ≤ S'; omega
  case hfin => exact hfin
  case hPB => show _ ≤ S'; rw [ePB]; omega
  case hEDGs => show TUP + 3 * G + 48 < S'; omega
  case hHA => show TUP + 3 * G + 41 ≤ TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc); omega
  case hEDGh => right; show TUP + 3 * G + 41 ≤ TUP + 3 * G + 48; omega
  case hEDGA => show TUP + 3 * G + 48 < TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc); omega
  case hg => rfl
  case hAP =>
    simp only [sr2lakat11PP, sr2lakat3PP, sr2lakat1GP, Sr2lakat1GP.End, Sr2lakat1GP.A7, Sr2lakat1GP.A6, Sr2lakat1GP.A5,
      Sr2lakat1GP.A4, Sr2lakat1GP.A3, Sr2lakat1GP.A2, Sr2lakat1GP.A1] at hfinU ⊢
    linarith only [hfinU, hcc, hPOOL, hZ1, hZ2, hZ3, hZ4]
  case hRA => show sr2lake4RelEnd lay (TUP + G + G) ≤ TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc); omega
  case hRelH => show sr2lake4RelEnd lay (TUP + G + G) ≤ TUP + 3 * G; omega
  case hsp => show _ + sr2lakat1GrpD ≤ S'; rw [ePB]; omega
  case hsp1 => show _ + sr2lakat2DsD ≤ S'; rw [ePB]; omega
  case hsp2 => show _ + sr2lake3tPsD ≤ S'; rw [ePB]; omega
  case hsp1b => show _ + sr2lake3vIvD ≤ S'; rw [ePB]; omega
  case hspE => show _ + sr2lakat2ErD ≤ S'; rw [ePB]; omega
  case hspN => show _ + sr2lakat2EnD ≤ S'; rw [ePB]; omega
  case hsp9 => show _ + sr2lakat2E9D ≤ S'; rw [ePB]; omega
  case hspS => show _ + sr2lake3tCpD ≤ S'; rw [ePB]; omega
  case hspT => show _ + sr2lake3tIlD ≤ S'; rw [ePB]; omega
  case hspV => show _ + sr2lake3vVoD ≤ S'; rw [ePB]; omega
  case hspJ => show _ + sr2lake3vJoD ≤ S'; rw [ePB]; omega
  case hEnda => pos_unf; linarith only [hfinU, hcc, hPOOL, hZ1, hZ2, hZ3, hZ4]
  case hEDA => pos_unf; linarith only [hfinU, hcc, hPOOL, hZ1, hZ2, hZ3, hZ4]
  case hPOA => pos_unf; linarith only [hfinU, hcc, hPOOL, hZ1, hZ2, hZ3, hZ4]
  case hEndb => pos_unf; linarith only [hfinU, hcc, hPOOL, hZ1, hZ2, hZ3, hZ4]
  case hHI => pos_unf; linarith only [hfinU, hcc, hPOOL, hZ1, hZ2, hZ3, hZ4]
  case hHS => pos_unf; linarith only [hfinU, hcc, hPOOL, hZ1, hZ2, hZ3, hZ4]
  case hPOr => pos_unf; refine ⟨by linarith only [hfinU, hcc, hPOOL, hZ1, hZ2, hZ3, hZ4], Or.inl (by linarith only [hfinU, hcc, hPOOL, hZ1, hZ2, hZ3, hZ4])⟩
  case hEDr => pos_unf; refine ⟨by linarith only [hfinU, hcc, hPOOL, hZ1, hZ2, hZ3, hZ4], Or.inr (by linarith only [hfinU, hcc, hPOOL, hZ1, hZ2, hZ3, hZ4])⟩
  case hCLSA => rw [hT]; pos_unf; linarith only [hfinU, hcc, hPOOL, hZ1, hZ2, hZ3, hZ4]
  case hCLSr => rw [hT]; pos_unf; refine ⟨by linarith only [hfinU, hcc, hPOOL, hZ1, hZ2, hZ3, hZ4], Or.inr (by linarith only [hfinU, hcc, hPOOL, hZ1, hZ2, hZ3, hZ4])⟩
  case hU => exact sr2lakat22_word0 hUd hword (by bnd_up U; gcongr; bnd_close)
  case hnb => show ((1 + nb : ℕ) : ℤ) ≤ _; exact sr2lakat22_word0 hUd hword (by bnd_up U; gcongr; bnd_close)
  case hC2 => exact le_trans (by exact_mod_cast (show TUP + 3 * G + 48 + (1 + 5 * nE) + 2 ≤ S' by linarith only [hA0, hS'D, hcc])) hsw
  case hZX => exact sr2lakat22_word0 hUd hword (by bnd_up U; gcongr; bnd_close)
  case hS => exact sr2lakat22_word0 hUd hword (by bnd_up U; gcongr; bnd_close)
  case hZ1 => exact sr2lakat22_word0 hUd hword (by bnd_up U; gcongr; bnd_close)
  case hZ2 => exact sr2lakat22_word0 hUd hword (by bnd_up U; gcongr; bnd_close)
  case hZ3 => exact sr2lakat22_word0 hUd hword (by bnd_up U; gcongr; bnd_close)
  case hW1 => show ((sr2lake3ToffB lay S' : ℕ) : ℤ) ≤ _; unfold sr2lake3ToffB; exact sr2lakat22_word hUd hword (by bnd_up U; gcongr; bnd_close)
  case hW2 => exact sr2lakat22_word0 hUd hword (by bnd_up U; gcongr; bnd_close)
  case hW3 => exact sr2lakat22_word0 hUd hword (by bnd_up U; gcongr; bnd_close)
  case hWr => exact sr2lakat22_word0 hUd hword (by bnd_up U; gcongr; bnd_close)
  case hW4 => show ((sr2lake3CrB lay S' numR : ℕ) : ℤ) ≤ _; unfold sr2lake3CrB; exact sr2lakat22_word hUd hword (by bnd_up U; gcongr; bnd_close)
  case hW5 => show ((sr2lake3CjB lay S' numJ nP : ℕ) : ℤ) ≤ _; unfold sr2lake3CjB; exact sr2lakat22_word hUd hword (by bnd_up U; gcongr; bnd_close)
  case hnP => exact hnP
  case hWD => exact sr2lakat22_word hUd hword (by bnd_up U; gcongr; bnd_close)
  case hWV => show (((S' + Cn + 0 + sr2lakat1NT φ + 1 : ℕ)) : ℤ) ≤ _; refine sr2lakat22_wordA (X := Cn + 0 + sr2lakat1NT φ + 1) hUd (by simp only [Nat.add_assoc]) hword ?_; bnd_up U; gcongr; bnd_close
  case hWJ => show (((S' + Cn + 0 + sr2lakat1NT φ + 1 : ℕ)) : ℤ) ≤ _; refine sr2lakat22_wordA (X := Cn + 0 + sr2lakat1NT φ + 1) hUd (by simp only [Nat.add_assoc]) hword ?_; bnd_up U; gcongr; bnd_close
  case hWS => show (((S' + Cn + 1 + sr2lakat1NT φ + 1 : ℕ)) : ℤ) ≤ _; refine sr2lakat22_wordA (X := Cn + 1 + sr2lakat1NT φ + 1) hUd (by simp only [Nat.add_assoc]) hword ?_; bnd_up U; gcongr; bnd_close
  case hWI => exact sr2lakat22_word hUd hword (by bnd_up U; gcongr; bnd_close)
  case hWE => exact sr2lakat22_word hUd hword (by bnd_up U; gcongr; bnd_close)
  case hWN => exact sr2lakat22_word hUd hword (by bnd_up U; gcongr; bnd_close)
  case hW9 => exact sr2lakat22_word hUd hword (by bnd_up U; gcongr; bnd_close)
  case hWS_p => exact sr2lakat22_word hUd hword (by bnd_up U; gcongr; bnd_close)
  case hWT => exact sr2lakat22_word hUd hword (by bnd_up U; gcongr; bnd_close)
  case hWV_p => simp only [sr2lake3vVoB, sr2lake3vVoBh, sr2lake3vVoBv, sr2lake3vVoKx]; exact sr2lakat22_word hUd hword (by bnd_up U; gcongr; bnd_close)
  case hWJ_p => simp only [sr2lake3vJoB, sr2lake3vJoBh, sr2lake3vJoBv, sr2lake3vJoKx, sr2lake3vJoBu, sr2lake3vJoMd, sr2lake3vJoK1]; exact sr2lakat22_word hUd hword (by bnd_up U; gcongr; bnd_close)
  case hBDr => intro c _ r hr; exact (sr2lake3_rel_le φ c r).trans (wW4.trans (by linarith only []))
  case hBDt => intro c _ r hr; exact (sr2lakat22_trv_le φ c r).trans (by linarith only [hr, wT])
  case hBDs => intro c _ r hr; exact (sr2lakat22_dst_le φ c r _).trans (by linarith only [wT])
  case hBDn => intro c _ r hr; exact (sr2lakat22_snv_le φ c r).trans (by linarith only [hr, wS])
  case hBV =>
    refine ⟨?_, fun j hj => ?_⟩
    · rw [sr2lakat22_psV0]; exact hV
    · exact (sr2lakat22_le_sum _ hj).trans hV
  case hBJ =>
    refine ⟨?_, fun j hj => ?_⟩
    · rw [sr2lakat22_psV0]; exact hJ'
    · exact (sr2lakat22_le_sum _ hj).trans hJ'
  case hBS =>
    refine ⟨hRJ, fun j hj => ⟨(sr2lakat22_le_sum _ hj).trans hV, (sr2lakat22_le_sum _ hj).trans hJ'⟩⟩
  case hedT => intro q hq; exact hNC ▸ (hedb q hq).2.2.2.2
  case hccC => intro t ht; exact sr2lake3_codeOf_lt φ ht
  case hed1 => intro q hq; exact (hedb q hq).2.1
  case hBIe => exact hDgE
  case hBIn => exact hDgN
  case hUBe => exact wuT
  case hUBn => exact wuS
  case hKe => exact le_rfl
  case hKn => exact le_rfl
  case hwe => exact hwT
  case hwn => exact hwS
  case hxBe =>
    intro i hi
    have hi' : i < nE := hi
    obtain ⟨e0, e1, e2, e3, e4⟩ := hedb i hi'
    have c4 : ed i 4 < sr2lakat1NT φ := hNC ▸ e4
    have cc4 := sr2lake3_codeOf_lt φ (τ := ed i 4) c4
    have cB : sr2lake3CodeOf φ (ed i 4) ≤ Cn := (cc4.le).trans hNTb
    have hCa : Cn ≤ Cn * (a + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    refine ⟨(e2.trans_le hR).trans hCna, (e2.le.trans hR).trans hCa, (e4.le.trans (hNC ▸ hnT)).trans hCa,
      cB.trans hCa, ?_⟩
    calc sr2lake3CodeOf φ (ed i 4) * (lay.FT + lay.OT) ≤ Cn * a := Nat.mul_le_mul cB wT
      _ ≤ Cn * (a + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  case hxBn =>
    intro i hi
    have hi' : i < nE := hi
    obtain ⟨e0, e1, e2, e3, e4⟩ := hedb i hi'
    have c4 : ed i 4 < sr2lakat1NT φ := hNC ▸ e4
    have cc4 := sr2lake3_codeOf_lt φ (τ := ed i 4) c4
    have cB : sr2lake3CodeOf φ (ed i 4) ≤ Cn := (cc4.le).trans hNTb
    have hCa : Cn ≤ Cn * (a + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have pl := sr2lakat22_pool_lt π (ed i 1) e1
    refine ⟨(pl.trans_le hP).trans hCna, ((pl.le).trans hP).trans hCa, (e1.le.trans hJ).trans hCa,
      (e4.le.trans (hNC ▸ hnT)).trans hCa, cB.trans hCa, ?_⟩
    calc sr2lake3CodeOf φ (ed i 4) * (lay.FS + lay.OS) ≤ Cn * a := Nat.mul_le_mul cB wS
      _ ≤ Cn * (a + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  case hBsg => intro τ hτ r hr; exact (hsg τ (hT ▸ hτ) r hr).trans (le_refl _)
  case hnP9 => exact hP.trans (hCnU.trans hU8)
  case hedB =>
    intro q hq t ht
    obtain ⟨e0, e1, e2, e3, e4⟩ := hedb q hq
    have h4 : ed q 4 ≤ Cn := e4.le.trans (hNC ▸ hnT)
    refine le_trans ?_ (hCnU.trans hU8)
    interval_cases t
    · exact e0.le.trans hR
    · exact e1.le.trans hJ
    · exact e2.le.trans hR
    · exact e3
    · exact h4
  case hBT =>
    intro τ hτ
    have hτ' : τ < sr2lakat1NT φ := hτ
    have a1 := hpop τ (hT ▸ hτ)
    have a2 : (sr2lagLab φ π v₀ j₀).cR τ ≤ Cn := (sr2lakat22_le_sum _ hτ').trans hV
    have a3 : (sr2lagLab φ π v₀ j₀).cJ τ ≤ Cn := (sr2lakat22_le_sum _ hτ').trans hJ'
    have a4 : sr2lake3tPsV (sr2lagLab φ π v₀ j₀).cR (sr2lagLab φ π v₀ j₀).cJ 1 τ ≤ Cn :=
      (sr2lake3t_psV_mono _ _ 1 hτ'.le).trans hRJ
    have a5 : sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR τ ≤ Cn := (sr2lake3v_ps_mono _ hτ'.le).trans hV
    have a6 : sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ τ ≤ Cn := (sr2lake3v_ps_mono _ hτ'.le).trans hJ'
    have a7 : (sr2lakat11PP φ TUP G Tb POOL nb numR numJ nP nV nJ nE cc).nb * τ ≤ Cn * Cn :=
      Nat.mul_le_mul hnb (hτ'.le.trans hnT)
    have a8 : (sr2lakat11PP φ TUP G Tb POOL nb numR numJ nP nV nJ nE cc).nb ≤ Cn := hnb
    linarith only [a1, a2, a3, a4, a5, a6, a7, a8]
  case htime =>
    have hBD : 4 * a + 4 ≤ sr2lakat17Bg a Cn := by
      refine sr2lakat17_leB (s := a + 3) (k := 0) (by linarith only [hsum]) (by norm_num) ?_
      have := Nat.lt_two_pow_self (n := a)
      rw [pow_add]; simp; omega
    have hB' : Cn * (a + 1) ≤ sr2lakat17Bg a Cn := by
      refine sr2lakat17_leB (s := a) (k := 1) (by linarith only [hsum]) (by norm_num) ?_
      have := Nat.lt_two_pow_self (n := a)
      simp only [pow_one]
      calc Cn * (a + 1) ≤ Cn * 2 ^ a := Nat.mul_le_mul_left _ this
        _ ≤ (Cn + 1) * 2 ^ a := Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ = 2 ^ a * (Cn + 1) := by ring
    have hKI : (numJ / nP + 1) * nP ≤ Cn := by
      have := Nat.div_mul_le_self numJ nP
      have e : (numJ / nP + 1) * nP = numJ / nP * nP + nP := by ring
      omega
    exact (sr2lakat17_time_le (nb := nb) (KI := (numJ / nP + 1) * nP) (a := a) (Cn := Cn) φ
      wdX wdZ wUT wOT wFT wUS wOS wFS le_rfl le_rfl le_rfl le_rfl hNTb hnT hR hJ hP hE hnb hKI hV hJ' hlS hlT hBD hB').trans htg
  case hB9 =>
    intro q hq
    have hq' : q < nE := hq
    obtain ⟨e0, e1, e2, e3, e4⟩ := hedb q hq'
    have c4 : ed q 4 < sr2lakat1NT φ := hNC ▸ e4
    have cc4 := sr2lake3_codeOf_lt φ (τ := ed q 4) c4
    have hEr : (sr2lakat3D φ π v₀ j₀ ed).er q ≤ (0 + 2 ^ lay.UT * (numR / lay.tgtW + 1) + ed q 2) *
        2 ^ (lay.FT + lay.OT) + (lay.FT + lay.OT) * 2 ^ a :=
      sr2lakat22_rwv_le _ _ _ _ _ _ _ _ _ (fun k hk => hDgE _ cc4 k hk)
    have hEn : sr2lakat8En (sr2lakat3D φ π v₀ j₀ ed) q ≤
        (ed q 1 / nP * (2 ^ lay.US * (nP / lay.srcW + 1)) + 2 ^ lay.US * (nP / lay.srcW + 1) +
          sr2lakat2Pool π (ed q 1)) * 2 ^ (lay.FS + lay.OS) + (lay.FS + lay.OS) * 2 ^ a :=
      sr2lakat22_rwv_le _ _ _ _ _ _ _ _ _ (fun k hk => hDgN _ cc4 k hk)
    have hsb : (sr2lakat3D φ π v₀ j₀ ed).sb (ed q 4) ≤ Cn :=
      (sr2lake3t_psV_mono _ _ 1 c4.le).trans hRJ
    have hcj : (sr2lakat3D φ π v₀ j₀ ed).cj (ed q 4) ≤ Cn := (sr2lakat22_le_sum _ c4).trans hJ'
    have u0 : ed q 0 ≤ U := e0.le.trans hRU
    have u1 : ed q 1 ≤ U := e1.le.trans hJU
    have u2 : ed q 2 ≤ U := e2.le.trans hRU
    have u3 : ed q 3 ≤ U := e3.trans hCnU
    have u1d : ed q 1 / nP ≤ U := (Nat.div_le_self _ _).trans u1
    have upl : sr2lakat2Pool π (ed q 1) ≤ U := (sr2lakat22_pool_lt π (ed q 1) e1).le.trans hPU
    have XE : (0 + 2 ^ lay.UT * (numR / lay.tgtW + 1) + ed q 2) * 2 ^ (lay.FT + lay.OT) + (lay.FT + lay.OT) * 2 ^ a ≤
        1024 * U ^ 12 := by bnd_up U; gcongr; bnd_close
    have XN : (ed q 1 / nP * (2 ^ lay.US * (nP / lay.srcW + 1)) + 2 ^ lay.US * (nP / lay.srcW + 1) +
          sr2lakat2Pool π (ed q 1)) * 2 ^ (lay.FS + lay.OS) + (lay.FS + lay.OS) * 2 ^ a ≤ 1024 * U ^ 12 := by
      bnd_up U; gcongr; bnd_close
    refine ⟨?_, hEr.trans XE, hcj.trans (hCnU.trans hU8), ?_, ?_⟩
    · refine le_trans (Nat.add_le_add (Nat.add_le_add hsb (Nat.mul_le_mul hEr hcj)) hEn) ?_
      bnd_up U; gcongr; bnd_close
    · show ed q 0 * nP + sr2lakat2Pool π (ed q 1) ≤ 1024 * U ^ 12
      bnd_up U; gcongr; bnd_close
    · show ed q 2 * nP + ed q 3 ≤ 1024 * U ^ 12
      bnd_up U; gcongr; bnd_close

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
# AT27b (prefix `sr2lakat27b`): `Zb` with exponent 12 (AT22: `sr2lakat22Zb a Cn = 17^(12a+12) (Cn+1)^12`).
* `sr2lakat27b_Zb_poly : ∃ N0 c d, 1 ≤ N0 ∧ ∀ N es, N0 ≤ N → dom → 2^20 * sr2lakat22Zb (sr2lakat27a ..) (sr2lakat27Cn ..) ≤ c * N^d`.
* `sr2lakat27b_JP : XJ + XP ≤ sr2lakat17Cn` (so `numJ + nP ≤ Cn'` from `numJ <= XJ`, `nP <= XP`; AT22's `hJP`).
* `Sr2lakat27bWidth`, `sr2lakat27b_width`.
Coverage of AT22 hypotheses by `Cn' = sr2lakat27Cn`: hNTb, hR (numR<=XR), hJ, hP, hE (nE<=EBc), hnb, hnT/hV/hJ'/hRJ/hlS/hlT (counts of
`sr2lakat13_cnt`, <= AT17 Cn, per AT17a docstring), `L.np`, `K0 (log2 N+1)`: all via `Cn17_le` + `sr2lakat17_Cn_ge`.  `hJP` is the only one
not literally in `sr2lakat17_Cn_ge`: `sr2lakat27b_JP`.  `hsum` is `Sr2lakat27Width.hsum` (AT22 states it with `a17` unfolded: `by unfold sr2lakat17a at h; omega`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lakat27b_JP (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) :
    sr2lake8XJ S η N es + sr2lake8XP S η N es ≤ sr2lakat17Cn S L n η N es := by
  have hXR : 1 ≤ sr2lake8XR S η N es := by unfold sr2lake8XR srExpSizeExact; exact Nat.one_le_two_pow
  unfold sr2lakat17Cn sr2lake7Cnt
  generalize sr2lake8XR S η N es = R at *
  generalize sr2lake8XJ S η N es = J
  generalize sr2lake8XP S η N es = P
  have h1 : J ≤ R * J := Nat.le_mul_of_pos_left _ hXR
  generalize R * J = RJ at *
  omega

section Z

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (n : ℕ)

include hk hL in
theorem sr2lakat27b_Zb_poly (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbw : 1 ≤ sr2lakBw L n) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (K0 : ℕ)
    {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) :
    ∃ N0 c d : ℕ, 1 ≤ N0 ∧ ∀ (N : ℕ) (es : List ℕ), N0 ≤ N → S.dom (es.map (srExchRate N)) →
      2 ^ 20 * sr2lakat22Zb (sr2lakat27a S L n η N es K0) (sr2lakat27Cn S L n η N es K0) ≤ c * N ^ d := by
  obtain ⟨N0, C, K, Q, hN0, hC, h⟩ := sr2lakat27_core hk hL n hset hF hbw hbig K0 hη hηm
  refine ⟨N0, 2 ^ 20 * 17 ^ 12 * 2 ^ (60 * Q) * ⌈C⌉₊ ^ 12, 60 * Q + 12 * (K + sr2lakeccE L n), hN0,
    fun N es hN hdom => ?_⟩
  have hN1' : 1 ≤ N := le_trans hN0 hN
  obtain ⟨-, hnat, hq⟩ := h N es hN hdom
  have haq : sr2lakat27a S L n η N es K0 ≤
      sr2lakat17q (sr2lakat27a S L n η N es K0) (sr2lakat27Cn S L n η N es K0) := by
    unfold sr2lakat17q; omega
  unfold sr2lakat22Zb
  generalize sr2lakat27a S L n η N es K0 = a' at *
  generalize sr2lakat27Cn S L n η N es K0 + 1 = Cx at *
  have ha : a' ≤ Q * (Nat.log2 N + 1) := haq.trans hq
  have h1 : 17 ^ (12 * a' + 12) ≤ 17 ^ (12 * (Q * (Nat.log2 N + 1)) + 12) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 17 ^ (12 * (Q * (Nat.log2 N + 1))) ≤ (2 ^ Nat.log2 N) ^ (60 * Q) * 2 ^ (60 * Q) := by
    have e : (32 : ℕ) ^ (12 * (Q * (Nat.log2 N + 1))) = (2 ^ Nat.log2 N) ^ (60 * Q) * 2 ^ (60 * Q) := by
      rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1; ring
    rw [← e]
    exact Nat.pow_le_pow_left (by norm_num) _
  have h3 : (2 ^ Nat.log2 N) ^ (60 * Q) ≤ N ^ (60 * Q) :=
    Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _
  have h4 : 17 ^ (12 * a' + 12) ≤ 17 ^ 12 * (N ^ (60 * Q) * 2 ^ (60 * Q)) := by
    refine h1.trans ?_
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_right _ h3))
  have h5 : Cx ^ 12 ≤ (⌈C⌉₊ * N ^ (K + sr2lakeccE L n)) ^ 12 := Nat.pow_le_pow_left hnat _
  calc 2 ^ 20 * (17 ^ (12 * a' + 12) * Cx ^ 12)
      ≤ 2 ^ 20 * (17 ^ 12 * (N ^ (60 * Q) * 2 ^ (60 * Q)) * (⌈C⌉₊ * N ^ (K + sr2lakeccE L n)) ^ 12) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h4 h5)
    _ = _ := by ring

end Z

structure Sr2lakat27bWidth (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) (K0 c d : ℕ) : Prop where
  Cn17_le : sr2lakat17Cn S L n η N es ≤ sr2lakat27Cn S L n η N es K0
  np_le : L.np ≤ sr2lakat27Cn S L n η N es K0
  K0_le : K0 * (Nat.log2 N + 1) ≤ sr2lakat27Cn S L n η N es K0
  JP : sr2lake8XJ S η N es + sr2lake8XP S η N es ≤ sr2lakat27Cn S L n η N es K0
  hsum : 1 + (sr2lakLay L n η N es).dX + (sr2lakLay L n η N es).dZ + (sr2lakLay L n η N es).US +
    (sr2lakLay L n η N es).OS + (sr2lakLay L n η N es).FS + (sr2lakLay L n η N es).UT + (sr2lakLay L n η N es).OT +
    (sr2lakLay L n η N es).FT + Nat.log2 (sr2lakat27Cn S L n η N es K0 + 1) + 1 ≤ sr2lakat27a S L n η N es K0
  a17_le : sr2lakat17a (sr2lakLay L n η N es) ≤ sr2lakat27a S L n η N es K0
  Zb : 2 ^ 20 * sr2lakat22Zb (sr2lakat27a S L n η N es K0) (sr2lakat27Cn S L n η N es K0) ≤ c * N ^ d

theorem sr2lakat27b_width {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (n : ℕ)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbw : 1 ≤ sr2lakBw L n) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (K0 : ℕ)
    {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) :
    ∃ N0 c d : ℕ, 1 ≤ N0 ∧ ∀ (N : ℕ) (es : List ℕ), N0 ≤ N → S.dom (es.map (srExchRate N)) →
      Sr2lakat27bWidth S L n η N es K0 c d := by
  obtain ⟨N0, c, d, hN0, h⟩ := sr2lakat27b_Zb_poly hk hL n hset hF hbw hbig K0 hη hηm
  refine ⟨N0, c, d, hN0, fun N es hN hdom => ⟨?_, ?_, ?_, ?_, ?_, ?_, h N es hN hdom⟩⟩
  · unfold sr2lakat27Cn; omega
  · unfold sr2lakat27Cn; omega
  · unfold sr2lakat27Cn; omega
  · have := sr2lakat27b_JP S L n η N es
    unfold sr2lakat27Cn; omega
  · unfold sr2lakat27a sr2lakat17a; omega
  · unfold sr2lakat27a; omega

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



set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

/-- **The four tuple facts** (`hetup hpopl hsigl hsigle` of `sr2lakat26_prep_meets`, with `K := FT + OT`). -/
theorem sr2lakat26_tupfacts {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} {η : ℚ} {N : ℕ} {es : List ℕ}
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (π : Fin numJ → Fin nP) (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
    (hR : 0 < numR) (hJ : 0 < numJ)
    (hlayOK : Sr2lagLayOK (sr2lakLay L n η N es) (sr2lakM L))
    (hgi : Sr2lakaGoodInj (sr2laktrRc S L n) η N es inst π (Sr2lcRd.ofCsr csr) hR hJ)
    (hdec : ∀ j₁ j₂ : Fin numJ, π j₁ = π j₂ → j₁.val / nP = j₂.val / nP → j₁ = j₂)
    (φf : Fin (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).rad)
    (hpe : (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φf) ≤
      (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).peB) :
    (∀ x ∈ sr2lcEdges inst ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
        ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).frame φf),
      (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).etup φf x <
        ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).tups φf sr2lcξ0).length) ∧
    (∀ c ∈ (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).tups φf sr2lcξ0, c.pop < L.np) ∧
    (∀ c ∈ (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).tups φf sr2lcξ0, c.sig.length = L.nb) ∧
    (∀ c ∈ (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).tups φf sr2lcξ0, ∀ σ ∈ c.sig,
      σ ≤ (sr2lakLay L n η N es).FT + (sr2lakLay L n η N es).OT) := by
  revert φf
  unfold sr2lake2Fam
  generalize hF : sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π (Sr2lcRd.ofCsr csr) = F
  rw [sr2lakFam_pos _ η N es inst π _ hR hJ] at hF
  subst hF
  intro φf hpe
  have hlab := sr2lakog_lab (sr2laktrRc S L n) hR hJ hlayOK
    (fun φ'' hφ'' => by
      intro P
      exact sr2lag_rankB_lt hlayOK φ'' (hgi φ'' hφ'').1 _ _) hdec φf hpe
  have hmono : ∀ v < numR, (Sr2lcRd.ofCsr csr).eOff v ≤ (Sr2lcRd.ofCsr csr).eOff (v + 1) :=
    fun v hv => csr.heOff_mono v hv
  have hT := sr2lakFamOf_tupOK _ inst π (Sr2lcRd.ofCsr csr) φf hlab.1 hlab.2 hmono
  have hnp : L.np = 2 := sr2lakoc_np hL hk
  refine ⟨hT.2.2.1, fun c hc => ?_, fun c hc => ?_, fun c hc σ hσ => ?_⟩
  · obtain ⟨τ, -, h1, -⟩ := sr2lakFamOf_tup_mem _ inst π (Sr2lcRd.ofCsr csr) φf sr2lcξ0 hc
    rw [h1, hnp]; exact sr2lag_pop_lt φf π ⟨0, hR⟩ ⟨0, hJ⟩ τ
  · obtain ⟨τ, -, -, h1, -⟩ := sr2lakFamOf_tup_mem _ inst π (Sr2lcRd.ofCsr csr) φf sr2lcξ0 hc
    rw [h1]; exact (sr2lakos_sig φf π ⟨0, hR⟩ ⟨0, hJ⟩ τ).1
  · obtain ⟨τ, -, -, h1, -⟩ := sr2lakFamOf_tup_mem _ inst π (Sr2lcRd.ofCsr csr) φf sr2lcξ0 hc
    rw [h1] at hσ
    exact (sr2lakos_sig φf π ⟨0, hR⟩ ⟨0, hJ⟩ τ).2.1 σ hσ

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


set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lakat19_one_le_U (ps : List ℕ) : 1 ≤ (ps.map (· + 1)).prod := by
  have := Light.one_le_polyBound 0 1 ps
  simpa [polyBound] using this

theorem sr2lakat19_S_le (ps : List ℕ) : sr2lkrwSum ps ≤ 32 * (ps.map (· + 1)).prod := by
  have hg := sr2lkrw_getD_le ps
  unfold sr2lkrwSum
  have := hg 0; have := hg 1; have := hg 2; have := hg 3; have := hg 4
  have := sr2lakat19_one_le_U ps
  omega

/-- `c S^d <= polyBound (c 32^d) d ps`. -/
theorem sr2lakat19_pl (c d : ℕ) (ps : List ℕ) :
    c * sr2lkrwSum ps ^ d ≤ polyBound (c * 32 ^ d) d ps := by
  have h1 : sr2lkrwSum ps ^ d ≤ (32 * (ps.map (· + 1)).prod) ^ d :=
    Nat.pow_le_pow_left (sr2lakat19_S_le ps) _
  rw [mul_pow] at h1
  have h2 : c * 32 ^ d ≤ 2 ^ (c * 32 ^ d) := (Nat.lt_two_pow_self).le
  unfold polyBound
  calc c * sr2lkrwSum ps ^ d ≤ c * (32 ^ d * (ps.map (· + 1)).prod ^ d) := Nat.mul_le_mul_left _ h1
    _ = (c * 32 ^ d) * (ps.map (· + 1)).prod ^ d := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h2


theorem sr2lakat19_facts_basic :
    ∃ s0 : ℕ, ∀ s k : ℕ, s0 ≤ s → 2 ≤ k →
      (∀ ps : List ℕ, 100 ≤ polyBound s k ps) ∧
      (∀ N numR numI numJ w : ℕ,
        numR + numJ + numI + 2 ^ w ≤ polyBound s k (sr2lkrwPs N numR numI numJ w) ∧
        2 * 2 ^ w ≤ polyBound s k (sr2lkrwPs N numR numI numJ w) ∧
        numR * numJ ≤ polyBound s k (sr2lkrwPs N numR numI numJ w) ∧
        numI * numJ ≤ polyBound s k (sr2lkrwPs N numR numI numJ w)) := by
  refine ⟨2048, fun s k hs hk => ⟨fun ps => ?_, fun N numR numI numJ w => ?_⟩⟩
  · unfold polyBound
    have h1 : 100 ≤ 2 ^ s := by
      have : 2 ^ 7 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have := Nat.pow_le_pow_left (sr2lakat19_one_le_U ps) k
    simp only [one_pow] at this
    nlinarith
  · have hm : ∀ c d : ℕ, d ≤ 2 → c * 32 ^ d ≤ 2048 → ∀ X, X ≤ c * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ d →
        X ≤ polyBound s k (sr2lkrwPs N numR numI numJ w) := by
      intro c d hd hc X hX
      exact hX.trans ((sr2lakat19_pl c d _).trans (polyBound_mono (by omega) (by omega) _))
    have hS : sr2lkrwSum (sr2lkrwPs N numR numI numJ w) = N + numR + numI + numJ + 2 ^ w + 1 := by
      simp [sr2lkrwSum, sr2lkrwPs]
    rw [hS] at hm
    refine ⟨hm 1 1 (by norm_num) (by norm_num) _ (by simp; omega), hm 2 1 (by norm_num) (by norm_num) _ (by simp; omega),
      hm 1 2 (by norm_num) (by norm_num) _ ?_, hm 1 2 (by norm_num) (by norm_num) _ ?_⟩
    · rw [one_mul]; nlinarith [Nat.zero_le N, Nat.zero_le numI, Nat.zero_le (2 ^ w), Nat.zero_le numR, Nat.zero_le numJ]
    · rw [one_mul]; nlinarith [Nat.zero_le N, Nat.zero_le numR, Nat.zero_le (2 ^ w), Nat.zero_le numI, Nat.zero_le numJ]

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
open Light Finset
variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ}
variable (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
set_option maxHeartbeats 1000000 in
include hk hL in
/-- **The `Meets`** of the contract. -/
theorem sr2lake0pd_meets (hbw : 1 ≤ sr2lakBw L n)
    (QC : ∀ p < 2, Sr2lakqProc S L n (sr2lakqValC L n p))
    (QX : Sr2lakqProc S L n (sr2lakqValX L n)) (QK : Sr2lakqProc S L n (sr2lakqValK L n))
    (QI : Sr2lakqProc S L n (sr2lakqValI L n)) (QL : Sr2lake0LayW S L n)
    (QM : Sr2lake0Mass S L n) {m : ℕ} (har : Sr2Arity S m) (η : ℚ) (P : Program) (base : ℕ)
    (hcode : ∀ j < (sr2lake0paCode QC QX QK QI QL QM m η base).length,
      P[base + j]? = (sr2lake0paCode QC QX QK QI QL QM m η base)[j]?)
    (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (POOL SLOTS FR BASE PARB : ℕ) (pre : List ℕ)
    (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) (hPre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE)
    (hlen : pre.length ≤ (sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π
        (Sr2lcRd.ofCsr csr)).nd)
    (hlt : ∀ x ∈ pre, x < (sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π
        (Sr2lcRd.ofCsr csr)).rad)
    (hdg : Sr2lcDigitsAt μ FR pre)
    (hFR : FR + (sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π
      (Sr2lcRd.ofCsr csr)).nd ≤ BASE)
    (hBP : BASE ≤ PARB) (hseg : Seg μ PARB (sr2lake0Par L n η N es))
    (hok : (sr2lake0pnNeed QC QX QK QI QL QM η (sr2lkrwPs N numR numI numJ w)).Ok lim
      (PARB + sr2lake0Np L) dp) :
    Meets lim P base dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(pre.length : ℤ), (FR : ℤ), (BASE : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [(PARB : ℤ)]) μ (sr2lake0pdT QC QX QK QI QL QM η N es)
      (fun res μ' => res = ((sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π
          (Sr2lcRd.ofCsr csr)).pe pre : ℤ) ∧ ∀ a < BASE, μ' a = μ a) := by
  obtain ⟨hnd, hrad⟩ := sr2lake0pa_fam S L n η N es inst π (Sr2lcRd.ofCsr csr)
  rw [hnd] at hlen hFR
  rw [hrad] at hlt
  have hm : es.length = m := by
    have := har _ hPre.dom; rwa [List.length_map] at this
  obtain ⟨hokL, hokM, hok0, hok1, hokX, hokK, hokI, hsp, hsw, hdep, hW⟩ :=
    sr2lake0pn_ok hk hL QC QX QK QI QL QM hη hPre.dom inst (dp := dp) (PARB := PARB)
      (LAY := PARB + sr2lake0Np L) (MT := PARB + sr2lake0Np L + (28 + 18 * (2 + L.nb)) + 36 * N)
      (SC := PARB + sr2lake0Np L + (28 + 18 * (2 + L.nb)) + 36 * N +
        (sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT + 1) rfl rfl rfl hok
  have hW' := sr2lake0pw_W hk hL hbw hη.le hηm hPre.dom inst π pre (PARB + sr2lake0Np L)
    (PARB + sr2lake0Np L + (28 + 18 * (2 + L.nb)) + 36 * N) PARB hW
  have hD : ∀ e : Sr2lnkrexE, e = sr2lake0paEQ L n ∨ e = sr2lake0paEP L n →
      9 + sr2lnkrexDep e ≤ sr2lake0pnD L n := by
    rintro e (rfl | rfl) <;> unfold sr2lake0pnD <;> omega
  have := sr2lake0pa_meets hk hL QC QX QK QI QL QM hcode hη hηm hbw hm hPre hlen hlt hdg hFR hBP
    hseg rfl rfl rfl hokL hokM hok0 hok1 hokX hokK hokI (hD _ (.inl rfl)) (hD _ (.inr rfl)) hsp
    hsw hdep hW'
  exact this
/-- **(D+F) The pe procedure** (`sr2lake0_pe`). -/
theorem sr2lake0_pe_done : stub_pi% @sr2lake0_pe.stmt := by
  intro S L hk hL _hset m har _hlam _hbd n _hbig hbw QC QX QK QI QL QM
  have hbw1 := sr2lake0pd_bw hbw
  exact ⟨{ code := fun η base => sr2lake0paCode QC QX QK QI QL QM m η base
           T := sr2lake0pdT QC QX QK QI QL QM
           need := sr2lake0pnNeed QC QX QK QI QL QM
           hneed := fun η hη => sr2lake0pn_poly QC QX QK QI QL QM η hη
           C := sr2lake0pdC QC QX QK QI QL QM
           K := sr2lake0pdK QC QX QK QI QL QM
           hT := fun η N es hη hηm hdom => sr2lake0pd_T hk hL hbw1 QC QX QK QI QL QM hη hηm hdom
           meets := fun η P base hcode lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR
             BASE PARB pre hη hηm hPre hlen hlt hdg hFR hBP hseg hok =>
             sr2lake0pd_meets hk hL hbw1 QC QX QK QI QL QM har η P base hcode lim dp N es numR numI
               numJ w nP inst μ csr π POOL SLOTS FR BASE PARB pre hη hηm hPre hlen hlt hdg hFR hBP
               hseg hok }⟩
end APSPResearch.Modular.SharedRows

end
end

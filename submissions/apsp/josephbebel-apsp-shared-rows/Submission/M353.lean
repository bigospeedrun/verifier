module

public import Submission.M110
public import Submission.M119
public import Submission.M126
public import Submission.M127
public import Submission.M13
public import Submission.M134
public import Submission.M140
public import Submission.M147
public import Submission.M151
public import Submission.M161
public import Submission.M164
import all Submission.M164
public import Submission.M166
import all Submission.M166
public import Submission.M169
public import Submission.M170
public import Submission.M173
public import Submission.M182
import all Submission.M182
public import Submission.M183
public import Submission.M185
public import Submission.M187
import all Submission.M187
public import Submission.M188
import all Submission.M188
public import Submission.M189
public import Submission.M190
public import Submission.M191
import all Submission.M191
public import Submission.M192
public import Submission.M193
public import Submission.M195
public meta import Submission.M3
public import Submission.M345
public import Submission.M347
public import Submission.M350
public import Submission.M352
public import Submission.M354
public import Submission.M355
public import Submission.M356
public import Submission.M361
public import Submission.M362
public import Submission.M368
public import Submission.M378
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
# Projected visible kind RAM: the param time is polylog (`ModSr2LayVisKindProjRamTpar`)

Prefix `sr2lvkpt`.
* `sr2lvkpt_TL`: the machine `sr2lvkprqL` takes `≤ sr2lvkptD L W η · (log₂ N + 1)` steps
  (zero phase `10 np`, then `sr2lvkptm_rest` at `V = sr2lvkproV`);
* `sr2lvkpt_T_le`: `sr2lvkprqT ≤ sr2lvkptC · (log₂ N + Σ es + 2)^(KL + 1)` (as `sr2lakru_T_le`);
* `sr2lvkpa_tpar_done`: with `Σ es = O(log N)` (`Sr2DomBd`), `sr2lakec_polylog`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2lvkpt_TZ (nb : ℕ) (g : ℕ → ℤ) :
    sr2lkriTL 0 (sr2lvkprqZ nb) g = 10 * (sr2lvkprqZs nb).length := by
  unfold sr2lvkprqZ
  induction sr2lvkprqZs nb generalizing g with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, sr2lkriTL, Sr2lkriIns.T, List.length_cons]
    rw [ih]; ring

/-- The slope of the machine time. -/
noncomputable def sr2lvkptD (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) : ℕ :=
  10 * sr2lvkprpNp L.nb + 170 * L.nb + 70 + L.nb * 310 + 15 * (sr2lvkprqTab L W).length + 800 +
    (60 * L.nb + 30 * (L.nb * L.nb) + 150) * sr2lvkproAt L W η

theorem sr2lvkpt_B_le (c : Sr2lvkprvC) (At k : ℕ) (hk : 1 ≤ k) :
    sr2lvkptmB c (At * k) ≤
      (170 * c.nb + 70 + c.nb * 310 + 15 * c.tab.length + 800 +
        (60 * c.nb + 30 * (c.nb * c.nb) + 150) * At) * k := by
  set X := 170 * c.nb + 70 + c.nb * 310 + 15 * c.tab.length + 800
  set Y := (60 * c.nb + 30 * (c.nb * c.nb) + 150) * At
  have e : sr2lvkptmB c (At * k) = X + Y * k := by
    simp only [X, Y]; unfold sr2lvkptmB; ring
  rw [e]
  have := Nat.le_mul_of_pos_right X hk
  calc X + Y * k ≤ X * k + Y * k := Nat.add_le_add_right this _
    _ = (X + Y) * k := (add_mul _ _ _).symm

/-- **The time of the projected param machine.** -/
theorem sr2lvkpt_TL {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    sr2lkriTL 0 (sr2lvkprqL L W η) (sr2lvkprqG0 L W η N es) ≤
      sr2lvkptD L W η * (Nat.log2 N + 1) := by
  unfold sr2lvkprqL
  rw [sr2lkriTL_append, sr2lvkpt_TZ, sr2lvkprw_G0]
  have hR : sr2lvkprqRest L W η = (sr2lvkprwC L W η).rest := rfl
  rw [hR]
  have hm := sr2lvkptm_rest (sr2lvkprwC L W η) (sr2lvkprwA L W η N es) (sr2lvkprw_K L W)
    (sr2lvkpro_bdI S L hL W hη N es hdom)
  unfold sr2lvkproV at hm
  have hb := sr2lvkpt_B_le (sr2lvkprwC L W η) (sr2lvkproAt L W η) (Nat.log2 N + 1) (by omega)
  have hz : (sr2lvkprqZs L.nb).length ≤ sr2lvkprpNp L.nb := by
    unfold sr2lvkprqZs
    exact (List.length_filter_le _ _).trans (by simp)
  have e1 : (sr2lvkprwC L W η).nb = L.nb := rfl
  have e2 : (sr2lvkprwC L W η).tab = sr2lvkprqTab L W := rfl
  rw [e1, e2] at hb
  have h10 := Nat.le_mul_of_pos_right (10 * sr2lvkprpNp L.nb) (show 0 < Nat.log2 N + 1 by omega)
  have eD : sr2lvkptD L W η * (Nat.log2 N + 1) = 10 * sr2lvkprpNp L.nb * (Nat.log2 N + 1) +
      (170 * L.nb + 70 + L.nb * 310 + 15 * (sr2lvkprqTab L W).length + 800 +
        (60 * L.nb + 30 * (L.nb * L.nb) + 150) * sr2lvkproAt L W η) * (Nat.log2 N + 1) := by
    unfold sr2lvkptD; ring
  rw [eD]
  omega

/-- The time constant of the projected param procedure. -/
noncomputable def sr2lvkptC (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (m CL : ℕ) : ℕ :=
  CL + 65 + sr2lnkrzAL (sr2lvkprqSs L W η) + m + 120 + sr2lvkptD L W η

/-- **The time of the projected param procedure** is polylogarithmic. -/
theorem sr2lvkpt_T_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) (m CL KL : ℕ) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    sr2lvkprqT L W η m CL KL N es ≤
      sr2lvkptC L W η m CL * (Nat.log2 N + es.sum + 2) ^ (KL + 1) := by
  obtain ⟨hde, h1⟩ := sr2lnkrz_lf0 hL hdom
  have hlin := sr2lnkrz_linT_le (sr2lvkdqLf0 L N es) hde h1 (Nat.log2 N) (sr2lvkprqSs L W η)
    (fun s hs => by
      obtain ⟨x, -, -, rfl⟩ := sr2lvkprq_ss_mem hs
      exact ⟨(sr2lvkprq_sp_shape L W hη x).2.1, (sr2lvkprq_sp_shape L W hη x).2.2.1⟩)
  have hmach := sr2lvkpt_TL hL W hη hdom
  unfold sr2lvkprqT sr2lvkptC
  generalize sr2lkriTL 0 (sr2lvkprqL L W η) (sr2lvkprqG0 L W η N es) = TM at hmach ⊢
  generalize sr2lvkdrLinT (sr2lvkdqLf0 L N es) (Nat.log2 N) (sr2lvkprqSs L W η) = TLn at hlin ⊢
  generalize sr2lnkrzAL (sr2lvkprqSs L W η) = A1 at hlin ⊢
  generalize sr2lvkptD L W η = D at hmach ⊢
  have hlog : srLog2Steps N ≤ 65 * (Nat.log2 N + 1) := by unfold srLog2Steps; omega
  generalize srLog2Steps N = TL2 at hlog ⊢
  generalize hu : Nat.log2 N + es.sum + 2 = u
  have hnu : Nat.log2 N + 1 ≤ u := by omega
  generalize Nat.log2 N = l at hlin hmach hlog hnu
  have hpow : u ≤ u ^ (KL + 1) := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ (KL + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow1 : u ^ KL ≤ u ^ (KL + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1u : 1 ≤ u ^ (KL + 1) := Nat.one_le_pow _ _ (by omega)
  have e1 : A1 * (l + 1) ≤ A1 * u ^ (KL + 1) := Nat.mul_le_mul_left _ (hnu.trans hpow)
  have e2 : D * (l + 1) ≤ D * u ^ (KL + 1) := Nat.mul_le_mul_left _ (hnu.trans hpow)
  have e4 : 65 * (l + 1) ≤ 65 * u ^ (KL + 1) := Nat.mul_le_mul_left _ (hnu.trans hpow)
  have e5 : CL * u ^ KL ≤ CL * u ^ (KL + 1) := Nat.mul_le_mul_left _ hpow1
  have e7 : m ≤ m * u ^ (KL + 1) := Nat.le_mul_of_pos_right _ h1u
  have e8 : 120 ≤ 120 * u ^ (KL + 1) := Nat.le_mul_of_pos_right _ h1u
  have e9 : (CL + 65 + A1 + m + 120 + D) * u ^ (KL + 1) = CL * u ^ (KL + 1) +
      65 * u ^ (KL + 1) + A1 * u ^ (KL + 1) + m * u ^ (KL + 1) + 120 * u ^ (KL + 1) +
      D * u ^ (KL + 1) := by ring
  rw [e9]
  omega

theorem sr2lvkpa_tpar_done : stub_pi% @sr2lvkpa_tpar.stmt := by
  intro S L hL m har hbd W η hη CL KL c
  obtain ⟨B, hB⟩ := sr2so_es_le hbd
  set C0 := sr2lvkptC L W η m CL
  refine ⟨((C0 + c : ℕ) : ℝ) * (4 * (m * B + 2 : ℕ)) ^ (KL + 1), KL + 1, by positivity,
    fun N es hN hdom => ?_⟩
  have h1 := sr2lvkpt_T_le hL W hη m CL KL hdom
  have hlen : es.length = m := by have := har _ hdom; simpa using this
  have hs : es.sum ≤ es.length * (B * max 1 (Nat.log2 N)) := sr2so_sum_le (hB N es hdom)
  rw [hlen] at hs
  have hmx : max 1 (Nat.log2 N) ≤ Nat.log2 N + 1 := by omega
  have hu : Nat.log2 N + es.sum + 2 ≤ (m * B + 2) * (Nat.log2 N + 1) := by
    have : m * (B * max 1 (Nat.log2 N)) ≤ m * B * (Nat.log2 N + 1) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hmx
    nlinarith
  have hp := sr2lakec_polylog hN hu (C0 + c) (KL + 1)
  have h1u : 1 ≤ (Nat.log2 N + es.sum + 2) ^ (KL + 1) := Nat.one_le_pow _ _ (by omega)
  have : sr2lvkprqT L W η m CL KL N es + c ≤
      (C0 + c) * (Nat.log2 N + es.sum + 2) ^ (KL + 1) := by
    have : c ≤ c * (Nat.log2 N + es.sum + 2) ^ (KL + 1) := Nat.le_mul_of_pos_right _ h1u
    rw [add_mul]; exact Nat.add_le_add h1 this
  calc ((sr2lvkprqT L W η m CL KL N es + c : ℕ) : ℝ)
      ≤ (((C0 + c) * (Nat.log2 N + es.sum + 2) ^ (KL + 1) : ℕ) : ℝ) := by exact_mod_cast this
    _ ≤ _ := hp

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
# Hub planner, piece materializer: the glue (`ModSr2Hub2PlanWMainH`)

Prefix `sr2h2wM`. Memory-chain lemmas: the final memory agrees with the memory after the E side
above `REC`, with the memory after the L side on `[LO, REC)`, and with the maps memory above `F`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section H

variable {μe μl μm μ' : ℕ → ℤ} {R I J n DENSE LO LV F DESC REC ROWV SLAB COLS TROOT TMASK : ℕ}
  {vr sl cl : ℕ → ℕ} {lO : ℤ}



end H

section Glue

variable {lim : Limits} {E : Sr2PlanEnv} {nPools : ℕ} {G : Sr2hp2Geo E nPools} {pc : Fin G.nPc}
  {μ : ℕ → ℤ} {CB DENSE DON MODT SCR POOL_IN PT FREE DESC : ℕ} {a : Sr2h2rTabAd}

/-- The memory after the E side agrees with `μ` outside the work region. -/
theorem sr2h2wM_agreE (X : Sr2h2wCx lim G pc μ CB DENSE DON MODT SCR POOL_IN PT FREE DESC a)
    {μ1 μe : ℕ → ℤ}
    (h1 : ∀ x, (x < sr2h2wMREC G pc FREE ∨
      sr2h2wMREC G pc FREE + 8 * (sr2h2wMRows G pc μ a DON).length ≤ x) → μ1 x = μ x)
    (he : ∀ x, (x < sr2h2wMREC G pc FREE ∨
      sr2h2wEdEnd (sr2h2wMRows G pc μ a DON).length (sr2h2wMREC G pc FREE)
        (G.pcs pc).rows.length (G.pcs pc).cols.length ≤ x) → μe x = μ1 x) :
    ∀ x, (x < FREE ∨ FREE + sr2h2wSz G pc a ≤ x) → μe x = μ x := by
  intro x hx
  have hm := sr2h2wM_m_le X
  have hs := sr2h2wM_sz_eq G pc a
  have hR := sr2h2wMREC_def G pc FREE
  unfold sr2h2wEdEnd at he
  have hx' : x < sr2h2wMREC G pc FREE ∨ sr2h2wMREC G pc FREE +
      8 * (sr2h2wMRows G pc μ a DON).length ≤ x := by omega
  have hx'' : x < sr2h2wMREC G pc FREE ∨ sr2h2wMREC G pc FREE +
      24 * (sr2h2wMRows G pc μ a DON).length + 3 * ((G.pcs pc).rows.length *
        (G.pcs pc).cols.length) + (G.pcs pc).rows.length + 3 ≤ x := by omega
  rw [he x hx'', h1 x hx']

theorem sr2h2wM_dv {N0 kT : ℕ} {planNeed : List ℕ → Need} (hE : Sr2PlanEnv.Ok N0 kT planNeed E)
    (X : Sr2h2wCx lim G pc μ CB DENSE DON MODT SCR POOL_IN PT FREE DESC a) (p : ℕ → Fin nPools)
    (Ad : Sr2hp2Addr E G) (pa : Sr2hp2PcAddr) (hAd : Ad.pc pc = pa) {m : ℕ}
    (hm : m = G.pcNPre pc) {g lO : ℤ} (hg : g = (G.pcEOut pc : ℤ)) (hlO : lO = (G.pcLOut pc : ℤ))
    (eT : pa.T_TAB = FREE + (G.pcs pc).rows.length + 2 * (G.pcs pc).slab.length +
      (G.pcs pc).cols.length + E.x.n)
    (eEO : pa.E_OFF = sr2h2wMREC G pc FREE + 22 * m + 3 * ((G.pcs pc).rows.length *
      (G.pcs pc).cols.length) + 2)
    (eEC : pa.E_COFF = sr2h2wMREC G pc FREE + 22 * m + 2 * ((G.pcs pc).rows.length *
      (G.pcs pc).cols.length) + 1)
    (eEI : pa.E_I = sr2h2wMREC G pc FREE + 22 * m + 3 * ((G.pcs pc).rows.length *
      (G.pcs pc).cols.length) + (G.pcs pc).rows.length + 3)
    (eED : pa.E_D = sr2h2wMREC G pc FREE + 16 * m)
    (eLO : pa.L_OFF = sr2h2wMLO G pc FREE) (eLV : pa.L_VAL = sr2h2wMLV G pc FREE)
    (ePO : pa.PRE_OFF = sr2h2wMREC G pc FREE + 17 * m)
    (ePR : pa.PRE = sr2h2wMREC G pc FREE + 23 * m + 3 * ((G.pcs pc).rows.length *
      (G.pcs pc).cols.length) + (G.pcs pc).rows.length + 3)
    (eIM : pa.I_MAP = FREE + (G.pcs pc).rows.length)
    (eII : pa.I_INV = FREE + (G.pcs pc).rows.length + 2 * (G.pcs pc).slab.length +
      (G.pcs pc).cols.length)
    (eJM : pa.J_MAP = FREE + (G.pcs pc).rows.length + (G.pcs pc).slab.length)
    (eVR : pa.VR_MAP = FREE)
    (eMK : pa.MASK_C = FREE + (G.pcs pc).rows.length + 2 * (G.pcs pc).slab.length +
      (G.pcs pc).cols.length + E.x.n + (G.pcs pc).cols.length * (G.pcs pc).slab.length)
    (eMT : pa.MOD_TAB = MODT + (G.pcs pc).wRed * 2 ^ E.w) (eSC : pa.SCR = SCR) :
    sr2h2wMDv μ CB PT MODT FREE (sr2h2wMREC G pc FREE) (G.pcs pc).rows.length
      (G.pcs pc).cols.length (G.pcs pc).slab.length E.x.n m (G.pcs pc).wRed (2 ^ E.w)
      (sr2h2wMLO G pc FREE) (sr2h2wMLV G pc FREE) g lO =
      (G.pcRec p Ad pc).descWords POOL_IN := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16⟩ :=
    X.ctx.hwords
  have T := X.tab
  have hq := hE.hq
  simp only [Sr2HubPiece2.descWords, Sr2hp2Geo.pcRec, sr2h2wMDv, List.cons.injEq, hAd]
  simp only [bind, List.pure_def, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil, List.cons.injEq]
  have hq' : ((2 ^ E.w : ℕ) : ℤ) = E.x.q := by rw [hq]
  refine ⟨T.htail, trivial, trivial, trivial, T.hN, T.hf, T.he, T.hwRed, T.hs, by rw [eVR],
    by rw [eIM], by rw [eII], by rw [eJM], by rw [ePO], by rw [ePR], by rw [hm],
    by rw [eMK], by rw [eEC], c8, by rw [c9, eSC], by simp, hg, hlO, by rw [eT],
    by rw [eEO], by rw [eEI], by rw [eED], by rw [eLO], by rw [eLV], c0, c1.trans hq', c10, c11,
    c12, c13, ⟨by rw [eMT], trivial⟩⟩


theorem sr2h2wM_idx_lt (n : ℕ) (i j : Fin n) : i.val * n + j.val < n * n :=
  calc i.val * n + j.val < i.val * n + n := by have := j.isLt; omega
    _ = (i.val + 1) * n := by ring
    _ ≤ n * n := Nat.mul_le_mul_right _ i.isLt

set_option maxHeartbeats 8000000 in
/-- **The glue.** -/
theorem sr2h2wM_glue {N0 kT : ℕ} {planNeed : List ℕ → Need} (hE : Sr2PlanEnv.Ok N0 kT planNeed E)
    (X : Sr2h2wCx lim G pc μ CB DENSE DON MODT SCR POOL_IN PT FREE DESC a)
    (hdisj : DESC + srRootDebitFixedDescStride ≤ MODT) (p : ℕ → Fin nPools) {r : ℤ} {μ' : ℕ → ℤ}
    (hP : Sr2h2wMPost G pc μ a DON CB PT MODT FREE DESC DENSE r μ') :
    ∃ (pa : Sr2hp2PcAddr) (END : ℕ), r = END ∧ pa.SCR = SCR ∧ END ≤ FREE + sr2h2wSz G pc a ∧
      pa.VR_MAP + (G.pcs pc).rows.length ≤ SCR ∧ pa.I_MAP + (G.pcs pc).slab.length ≤ SCR ∧
      pa.I_INV + E.x.n ≤ SCR ∧ pa.J_MAP + (G.pcs pc).cols.length ≤ SCR ∧
      pa.MASK_C + (G.pcs pc).cols.length * (G.pcs pc).slab.length ≤ SCR ∧
      pa.MOD_TAB + 2 ^ E.w ≤ SCR ∧
      (∀ x, (x < FREE ∨ END ≤ x) → (x < DESC ∨ DESC + srRootDebitFixedDescStride ≤ x) →
        μ' x = μ x) ∧
      ∀ Ad : Sr2hp2Addr E G, Ad.pc pc = pa →
        (∀ j : Fin srRootDebitFixedDescStride,
          μ' (DESC + j.val) = (G.pcRec p Ad pc).desc POOL_IN j) ∧
        ∀ μ'' : ℕ → ℤ, (∀ x, MODT ≤ x → x < END → μ'' x = μ' x) →
          (G.pcRec p Ad pc).InMem μ'' := by
  obtain ⟨μ1, μe, μl, μm, g, lO, hr, hseg, h1, hed, hlo, hmp, hfin, hdsc⟩ := hP
  have hm := sr2h2wM_m_le X
  have hs := sr2h2wM_sz_eq G pc a
  have hRC := sr2h2wMREC_def G pc FREE
  have hRCe := sr2h2wMREC_eq G pc FREE
  have hLOe := sr2h2wMLO_eq G pc FREE
  have hLVe := sr2h2wMLV_eq G pc FREE
  have hXd := X.hdesc
  have hXm := X.hmodt
  have hXf := X.hfree
  have hXs := X.hscr
  have hst : srRootDebitFixedDescStride = 96 := rfl
  have hagE := sr2h2wM_agreE X h1 (fun x hx => hed.hfr x hx)
  have Xe := X.at' hagE
  have hC := sr2h2w_loC_le μe (G.pcs pc).slab.length E.x.n DENSE (sr2h2wVr G pc)
    (sr2h2wMpLf (G.pcs pc).slab) ((G.pcs pc).rows.length * (G.pcs pc).slab.length)
  have hMp : ∀ x, DESC + srRootDebitFixedDescStride ≤ x → μ' x = μm x :=
    fun x hx => hfin x (Or.inr hx)
  have hML : ∀ x, sr2h2wMLO G pc FREE ≤ x → μ' x = μl x := fun x hx =>
    (hMp x (by omega)).trans (hmp.hfr x (Or.inr (by unfold sr2h2wMpEnd; omega)))
  have hLe : ∀ x, sr2h2wMREC G pc FREE ≤ x → μ' x = μe x := fun x hx =>
    (hML x (by omega)).trans (hlo.hfr x (Or.inr (by omega)) (Or.inr (by omega)))
  have hagL : ∀ x, (x < FREE ∨ FREE + sr2h2wSz G pc a ≤ x) → μl x = μ x := fun x hx =>
    (hlo.hfr x (by omega) (by omega)).trans (hagE x hx)
  have Xl := X.at' hagL
  have hl : (APSPResearch.Frontier.h2Q3NSorted (sr2h2wMRows G pc μ a DON)).length =
      (sr2h2wMRows G pc μ a DON).length := (List.perm_insertionSort _ _).length_eq
  have hsrt := G.sr2h2w_srt (pc := pc) X.ctx.hdon X.tab
  rw [hl] at hsrt
  have hlf := G.sr2h2w_lo_facts pc (vr := sr2h2wVr G pc) (sl := sr2h2wMpLf (G.pcs pc).slab)
    (LO := sr2h2wMLO G pc FREE) (LV := sr2h2wMLV G pc FREE) (μ' := μ')
    (fun r' => by unfold sr2h2wVr; rw [dif_pos r'.isLt]) (fun i' => sr2h2wMp_lf _ i')
    Xe.ctx.hdense (fun c hc => (hML _ (by omega)).trans (hlo.hLO c hc))
    (fun c hc hnn => (hML _ (by omega)).trans (hlo.hLV c hc hnn))
  obtain ⟨hl0, hlMono, hlMem, hlCell, hlTop, hlV⟩ := hlf
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := hE.hcsrLay
  have hTr : ∀ i j : Fin E.x.n, μl (E.csr.T_TAB + i.val * E.x.n + j.val) =
      (((rootInstOfListInst E.x E.w).T i j).val : ℤ) := fun i j => by
    have := sr2h2wM_idx_lt E.x.n i j
    rw [Xl.ctx.hroot _ (by omega)]
    exact E.csr.hT i j
  have hTm : ∀ i j : Fin E.x.n, μl (E.T_MASKED + i.val * E.x.n + j.val) =
      if srRootEyMask E.x i j = true then (((rootInstOfListInst E.x E.w).T i j).val : ℤ)
        else -1 := fun i j => by
    have := sr2h2wM_idx_lt E.x.n i j
    rw [Xl.ctx.hroot _ (by omega)]
    exact hE.hTm i j
  obtain ⟨END, hEND⟩ : ∃ END, END = sr2h2wEdEnd (sr2h2wMRows G pc μ a DON).length
      (sr2h2wMREC G pc FREE) (G.pcs pc).rows.length (G.pcs pc).cols.length := ⟨_, rfl⟩
  unfold sr2h2wEdEnd at hEND
  let pa1 : Sr2hp2PcAddr :=
    { T_TAB := FREE + (G.pcs pc).rows.length + 2 * (G.pcs pc).slab.length +
        (G.pcs pc).cols.length + E.x.n
      E_OFF := sr2h2wMREC G pc FREE + 22 * (sr2h2wMRows G pc μ a DON).length +
        3 * ((G.pcs pc).rows.length * (G.pcs pc).cols.length) + 2
      E_COFF := sr2h2wMREC G pc FREE + 22 * (sr2h2wMRows G pc μ a DON).length +
        2 * ((G.pcs pc).rows.length * (G.pcs pc).cols.length) + 1
      E_I := sr2h2wMREC G pc FREE + 22 * (sr2h2wMRows G pc μ a DON).length +
        3 * ((G.pcs pc).rows.length * (G.pcs pc).cols.length) + (G.pcs pc).rows.length + 3
      E_D := sr2h2wMREC G pc FREE + 16 * (sr2h2wMRows G pc μ a DON).length
      L_OFF := sr2h2wMLO G pc FREE
      L_VAL := sr2h2wMLV G pc FREE
      PRE_OFF := sr2h2wMREC G pc FREE + 17 * (sr2h2wMRows G pc μ a DON).length
      PRE := sr2h2wMREC G pc FREE + 23 * (sr2h2wMRows G pc μ a DON).length +
        3 * ((G.pcs pc).rows.length * (G.pcs pc).cols.length) + (G.pcs pc).rows.length + 3
      I_MAP := FREE + (G.pcs pc).rows.length
      I_INV := FREE + (G.pcs pc).rows.length + 2 * (G.pcs pc).slab.length + (G.pcs pc).cols.length
      J_MAP := FREE + (G.pcs pc).rows.length + (G.pcs pc).slab.length
      VR_MAP := FREE
      MASK_C := FREE + (G.pcs pc).rows.length + 2 * (G.pcs pc).slab.length +
        (G.pcs pc).cols.length + E.x.n + (G.pcs pc).cols.length * (G.pcs pc).slab.length
      MOD_TAB := MODT + (G.pcs pc).wRed * 2 ^ E.w
      SCR := END }
  have maps := G.sr2h2w_maps_facts pc pa1 Xl.tab hTr hTm hmp rfl rfl rfl rfl rfl rfl
  obtain ⟨mVR, mIM, mII, mJM, mT, mMk⟩ := maps
  have eTT : pa1.T_TAB = FREE + (G.pcs pc).rows.length + 2 * (G.pcs pc).slab.length +
    (G.pcs pc).cols.length + E.x.n := rfl
  have eEO : pa1.E_OFF = sr2h2wMREC G pc FREE + 22 * (sr2h2wMRows G pc μ a DON).length +
    3 * ((G.pcs pc).rows.length * (G.pcs pc).cols.length) + 2 := rfl
  have eEC : pa1.E_COFF = sr2h2wMREC G pc FREE + 22 * (sr2h2wMRows G pc μ a DON).length +
    2 * ((G.pcs pc).rows.length * (G.pcs pc).cols.length) + 1 := rfl
  have eEI : pa1.E_I = sr2h2wMREC G pc FREE + 22 * (sr2h2wMRows G pc μ a DON).length +
    3 * ((G.pcs pc).rows.length * (G.pcs pc).cols.length) + (G.pcs pc).rows.length + 3 := rfl
  have eED : pa1.E_D = sr2h2wMREC G pc FREE + 16 * (sr2h2wMRows G pc μ a DON).length := rfl
  have eLO : pa1.L_OFF = sr2h2wMLO G pc FREE := rfl
  have eLV : pa1.L_VAL = sr2h2wMLV G pc FREE := rfl
  have ePO : pa1.PRE_OFF = sr2h2wMREC G pc FREE + 17 * (sr2h2wMRows G pc μ a DON).length := rfl
  have ePR : pa1.PRE = sr2h2wMREC G pc FREE + 23 * (sr2h2wMRows G pc μ a DON).length +
    3 * ((G.pcs pc).rows.length * (G.pcs pc).cols.length) + (G.pcs pc).rows.length + 3 := rfl
  have eIM : pa1.I_MAP = FREE + (G.pcs pc).rows.length := rfl
  have eII : pa1.I_INV = FREE + (G.pcs pc).rows.length + 2 * (G.pcs pc).slab.length +
    (G.pcs pc).cols.length := rfl
  have eJM : pa1.J_MAP = FREE + (G.pcs pc).rows.length + (G.pcs pc).slab.length := rfl
  have eVR : pa1.VR_MAP = FREE := rfl
  have eMK : pa1.MASK_C = FREE + (G.pcs pc).rows.length + 2 * (G.pcs pc).slab.length +
    (G.pcs pc).cols.length + E.x.n + (G.pcs pc).cols.length * (G.pcs pc).slab.length := rfl
  have eMT : pa1.MOD_TAB = MODT + (G.pcs pc).wRed * 2 ^ E.w := rfl
  have eSC : pa1.SCR = END := rfl
  have hcard := sr2h2w_card_le (z := sr2h2wSZ (2 ^ E.w) (APSPResearch.Frontier.h2Q3NSorted
    (sr2h2wMRows G pc μ a DON))) (sr2h2wMRows G pc μ a DON).length
  have hmem : G.Sr2h2rPcMem pc μ' pa1 (sr2h2wMRows G pc μ a DON).length
      (sr2h2wSZ (2 ^ E.w) (APSPResearch.Frontier.h2Q3NSorted (sr2h2wMRows G pc μ a DON)))
      (sr2h2wSP (APSPResearch.Frontier.h2Q3NSorted (sr2h2wMRows G pc μ a DON)))
      (sr2h2wLoC μe (G.pcs pc).slab.length E.x.n DENSE (sr2h2wVr G pc)
        (sr2h2wMpLf (G.pcs pc).slab)) :=
    { hS := hsrt
      hJ := X.hJ
      hED := fun g' hg => (hLe _ (by omega)).trans (hed.hED g' hg)
      hEI := fun hJ g' hg => (hLe _ (by omega)).trans (hed.hEI g' hg)
      hEOff := fun v hv => (hLe _ (by omega)).trans (hed.hEO v hv)
      hECOff := fun c hc => (hLe _ (by omega)).trans (hed.hEC c hc)
      hPreOff := fun g' hg => (hLe _ (by omega)).trans (hed.hPO g' hg)
      hPre := fun t ht => (hLe _ (by omega)).trans (hed.hPRE t ht)
      hT := fun j' i' => (hMp _ (by omega)).trans (mT j' i')
      hl0 := hl0
      hlMono := hlMono
      hlMem := hlMem
      hlCell := hlCell
      hlOut := hlTop.le
      hVR := fun r' => (hMp _ (by omega)).trans (mVR r')
      hIM := fun i' => (hMp _ (by omega)).trans (mIM i')
      hII := fun i => (hMp _ (by omega)).trans (mII i)
      hJM := fun j' => (hMp _ (by omega)).trans (mJM j')
      hMask := fun j' i' => (hMp _ (by omega)).trans (mMk j' i')
      hMod := fun x hx => by
        have hw := (G.pcs pc).hwRed
        have hb : (G.pcs pc).wRed * 2 ^ E.w + 2 ^ E.w ≤ (E.w + 1) * 2 ^ E.w :=
          calc _ = ((G.pcs pc).wRed + 1) * 2 ^ E.w := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
        have hx' : pa1.MOD_TAB + x < FREE := by omega
        rw [hMp _ (by omega), hmp.hfr _ (Or.inl hx'), hagL _ (Or.inl hx')]
        exact X.ctx.hmod (G.pcs pc).wRed hw x hx
      hplT := by omega
      hplEO := by omega
      hplEI := by omega
      hplED := by omega
      hplLO := by omega
      hplLV := by omega
      hplPO := by omega
      hplP := by omega
      hplC := by omega }
  have hmm := Sr2hp2Geo.sr2h2r_srt_card hsrt
  have hb : (G.pcs pc).wRed * 2 ^ E.w + 2 ^ E.w ≤ (E.w + 1) * 2 ^ E.w :=
    calc _ = ((G.pcs pc).wRed + 1) * 2 ^ E.w := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by have := (G.pcs pc).hwRed; omega)
  have hEOut : g = (G.pcEOut pc : ℤ) := by
    rw [hed.hr]; exact_mod_cast Sr2hp2Geo.sr2h2r_D_eq_eOut hsrt
  have hLOut : lO = (G.pcLOut pc : ℤ) := by rw [hlo.hr, hlTop]
  refine ⟨{ pa1 with SCR := SCR }, END, by rw [hr, hEND]; rfl, rfl, by omega, by dsimp only; omega,
    by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega,
    fun x hx hx' => ?_, fun Ad hAd => ⟨fun j => ?_, fun μ'' hag => ?_⟩⟩
  · rcases hx with hx | hx
    · rw [hfin x hx', hmp.hfr x (Or.inl hx), hagL x (Or.inl hx)]
    · rw [hfin x hx', hmp.hfr x (Or.inr (by unfold sr2h2wMpEnd; omega)),
        hlo.hfr x (Or.inr (by omega)) (Or.inr (by omega)),
        hed.hfr x (Or.inr (by unfold sr2h2wEdEnd; omega)), h1 x (Or.inr (by omega))]
  · show μ' (DESC + j.val) = ((G.pcRec p Ad pc).descWords POOL_IN).getD j.val 0
    rw [← sr2h2wM_dv hE X p Ad _ hAd hmm hEOut hLOut rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl]
    exact hdsc j.val j.isLt
  · have hmem'' := G.sr2h2r_pcMem_transport (pa := { pa1 with SCR := SCR }) (lo := MODT)
      (hi := END) (μ'' := μ'') hmem (by dsimp only; omega) (by dsimp only; omega)
      (by dsimp only; omega) hag
    refine G.sr2h2r_inMem hmem'' p Ad hAd fun q hq => ?_
    have hb1 : MODT ≤ sr2h2wMLV G pc FREE + q := by omega
    have hb2 : sr2h2wMLV G pc FREE + q < END := by omega
    show 0 ≤ μ'' (sr2h2wMLV G pc FREE + q) ∧ μ'' (sr2h2wMLV G pc FREE + q) < _
    rw [hag _ hb1 hb2]
    exact hlV q hq

/-- **The piece materializer library.** -/
theorem sr2h2r_pieceW_done : stub_pi% @sr2h2r_pieceW.stmt := by
  refine ⟨sr2h2wMCode, 0, ?_⟩
  intro Prog o hAt lim d hStd hd N0 kT planNeed E hE nPools p G pc μ CB DENSE DON MODT SCR POOL_IN PT
    FREE DESC a hst hsp hJ hfree hscr hdesc hmodt hdisj hword
  exact (sr2h2wM_meets hAt hd hE ⟨hStd, hst, hsp, hJ, hfree, hscr, hdesc, hmodt, hword⟩).mono
    le_rfl fun r μ' hP => sr2h2wM_glue hE ⟨hStd, hst, hsp, hJ, hfree, hscr, hdesc, hmodt, hword⟩
      hdisj p hP

end Glue

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage B top: the stage body meets Spec B (`ModSr2Hub2PlanQCoreBTopCore`)

Prefix `sr2h2qcbd`. `sr2h2qcbd_core`: for given callee contracts (writers, potential), the body
`sr2h2qcbdBody` meets `Sr2h2qcSpecB`'s post with the explicit time
`T₁ + T₂ + T₃ + 100` (lay writer, mass writer, greedy), under the explicit needs of the callees.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Contracts

variable {M : ℕ} {Prog : Program} {i C k : ℕ} {need : List ℕ → Need}

/-- The lay writer's contract with the record length made explicit. -/
theorem sr2h2qcbd_lay_c (hL : Sr2h2qcBLaySpec M Prog i C k need) (lim : Limits) (d n nP LAY : ℕ)
    (μ : ℕ → ℤ) (hn : 0 < n) (hok : (need [n, nP]).Ok lim LAY d) :
    Meets lim Prog i d [(n : ℤ), (nP : ℤ), (LAY : ℤ)] μ (C * (n + nP + 1) * (Nat.log2 n + 1) ^ k)
      fun r μ1 => r = ((LAY + (33 + 18 * sr2hplNB M n) : ℕ) : ℤ) ∧
        Seg μ1 LAY (sr2h2qcBRec M n nP) ∧ ∀ a < LAY, μ1 a = μ a :=
  (hL lim d n nP LAY μ hn hok).mono le_rfl fun r μ' h => by
    rw [sr2h2qcbd_rec_len] at h; exact h

/-- The mass writer's contract with the mass length made explicit. -/
theorem sr2h2qcbd_mass_c (hMs : Sr2h2qcBMassSpec M Prog i C k need) (lim : Limits) (d n : ℕ)
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (μ : ℕ → ℤ) (csr : SrListCsr inst μ) (SUB LAY MT : ℕ) (hn : 0 < n)
    (hMT : MT = LAY + (33 + 18 * sr2hplNB M n))
    (hlo : csr.L_OFF + numR * numJ + 1 ≤ MT)
    (hlr : ∀ p < csr.lOff (numR * numJ),
      0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))
    (hsub : ∀ j : Fin numJ, μ (SUB + j.val) = ((π j).val : ℤ)) (hsubO : SUB + numJ ≤ MT)
    (hseg : Seg μ LAY (sr2h2qcBRec M n nP))
    (hok : (need [n, nP, numR, numI, numJ, 2 ^ w]).Ok lim MT d) :
    Meets lim Prog i d [(n : ℤ), (nP : ℤ), (numR : ℤ), (numJ : ℤ), (csr.L_OFF : ℤ), (SUB : ℤ),
        (LAY : ℤ), (MT : ℤ)] μ
      (C * (numR * numJ + numR + n + nP + (sr2hrdLay M n).labS * (sr2hrdLay M n).labT + 1) *
        (Nat.log2 n + 1) ^ k)
      fun r μ2 => r = ((MT + ((sr2hrdLay M n).labS * (sr2hrdLay M n).labT + 1) : ℕ) : ℤ) ∧
        Seg μ2 MT (sr2lakqMass (sr2hrdLay M n) inst π) ∧ ∀ a < MT, μ2 a = μ a := by
  have hl := sr2h2qcBm_mass_len M n inst π
  have hr := sr2h2qcbd_rec_len M n nP
  refine (hMs lim d n inst π μ csr SUB LAY MT hn hlo hlr hsub hsubO hseg (by omega) hok).mono
    le_rfl fun r μ' h => ?_
  rw [hl] at h; exact h

end Contracts

section Core

variable {M : ℕ} {Prog : Program} {o iLay iMass iSel iAd iPe CL kL CM kM CP kP : ℕ}
  {needL needM needP : List ℕ → Need}

set_option maxHeartbeats 4000000 in
theorem sr2h2qcbd_core (hM : 10 ^ 98 ≤ M)
    (hbody : Prog[o]? = some (sr2h2qcbdBody iLay iMass iSel))
    (hsel : Prog[iSel]? = some (sr2lcmASelBody iAd 2))
    (had : Prog[iAd]? = some (sr2h2qcbdAdapter iPe))
    (hL : Sr2h2qcBLaySpec M Prog iLay CL kL needL)
    (hMs : Sr2h2qcBMassSpec M Prog iMass CM kM needM)
    (hP : Sr2h2qcBPreSpec M Prog iPe CP kP needP fun n _ _ _ _ _ inst π pre =>
      sr2h2qcBPeV M n inst π pre)
    {N0 : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}
    (hOk : Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E)
    {d nPools POOL_IN BASE : ℕ} {p : ℕ → Fin nPools} {μ0 μ : ℕ → ℤ} {RA : ℕ}
    (A : Sr2h2qcSub E nPools)
    (hstep : ∀ pre : List ℕ, pre.length < sr2lagND (sr2hrdLay M E.x.n) →
        (∀ x ∈ pre, x < sr2lagRad (sr2hrdLay M E.x.n)) →
        ∃ d < sr2lagRad (sr2hrdLay M E.x.n),
          sr2h2qcBPeV M E.x.n (rootInstOfListInst E.x E.w) A.sub (pre ++ [d]) ≤
            sr2h2qcBPeV M E.x.n (rootInstOfListInst E.x E.w) A.sub pre)
    (hinit : sr2h2qcBPeV M E.x.n (rootInstOfListInst E.x E.w) A.sub [] ≤ 4)
    (hfinal : ∀ φ : Sr2h2qcDig M A,
      sr2h2qcBPeV M E.x.n (rootInstOfListInst E.x E.w) A.sub (sr2lcDigits φ) ≤ 4 →
        (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).pe (sr2lcDigits φ) ≤
          (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).peB)
    (hradpos : 0 < sr2lagRad (sr2hrdLay M E.x.n))
    (hradw : ((sr2lagRad (sr2hrdLay M E.x.n) : ℕ) : ℤ) ≤ E.lim.word)
    (hC : Sr2PlanCallPre E d nPools POOL_IN p μ0) (hB : E.PLAN_SCR ≤ BASE)
    (hA : Sr2h2qcCtxA E p BASE μ0 μ RA A)
    (hnL : (needL [E.x.n, A.nSub]).Ok E.lim (RA + 1) (d + 4))
    (hnM : (needM [E.x.n, A.nSub, E.x.n, E.x.n, E.x.n, 2 ^ E.w]).Ok E.lim
      (RA + 1 + (33 + 18 * sr2hplNB M E.x.n)) (d + 4))
    (hnP : (needP [E.x.n, A.nSub, E.x.n, E.x.n, E.x.n, 2 ^ E.w]).Ok E.lim
      (RA + 1 + (33 + 18 * sr2hplNB M E.x.n) +
        ((sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT + 1) +
        sr2lagND (sr2hrdLay M E.x.n)) (d + 6))
    {ext : ℕ} (hext : (33 + 18 * sr2hplNB M E.x.n) +
        ((sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT + 1) +
        sr2lagND (sr2hrdLay M E.x.n) + 1 ≤ ext) :
    Meets E.lim Prog o (d + 3) (sr2h2qcArgs E nPools POOL_IN BASE [RA]) μ
      (CL * (E.x.n + A.nSub + 1) * (Nat.log2 E.x.n + 1) ^ kL +
        CM * (E.x.n * E.x.n + E.x.n + E.x.n + A.nSub +
          (sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT + 1) *
          (Nat.log2 E.x.n + 1) ^ kM +
        sr2lcmASelSteps (sr2lagND (sr2hrdLay M E.x.n)) (sr2lagRad (sr2hrdLay M E.x.n))
          (CP * (sr2lagNTb (sr2hrdLay M E.x.n) + 1) * (Nat.log2 E.x.n + 1) ^ kP + 20) 2 + 100)
      fun r μ' => ∃ RB : ℕ, Sr2h2qcRet RA ext μ r μ' RB ∧ ∃ φ : Sr2h2qcDig M A,
        (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).pe (sr2lcDigits φ) ≤
          (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).peB ∧
        Sr2h2qcLoc (Sr2h2qcDigAt φ RA) μ' RA RB := by
  have hn : 0 < E.x.n := A.hn
  have hs := sr2h2qcbd_static hOk hC hB hA.1
  obtain ⟨hTC7, hTC16⟩ := sr2h2qcbd_tc hOk hs
  have hTCB := sr2h2qcbd_tc_le hOk hB
  obtain ⟨SUB, hSa, hSb, hS1, hSlo, hSn, hStab⟩ := sr2h2qdx_sub hA.2.2.2
  -- abbreviations
  obtain ⟨n, hn'⟩ : ∃ n, n = E.x.n := ⟨_, rfl⟩
  obtain ⟨recL, hrecL⟩ : ∃ r, r = 33 + 18 * sr2hplNB M E.x.n := ⟨_, rfl⟩
  obtain ⟨massL, hmassL⟩ : ∃ r, r = (sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT + 1 :=
    ⟨_, rfl⟩
  obtain ⟨nd, hnd⟩ : ∃ r, r = sr2lagND (sr2hrdLay M E.x.n) := ⟨_, rfl⟩
  obtain ⟨LAY, hLAY⟩ : ∃ r, r = RA + 1 := ⟨_, rfl⟩
  obtain ⟨MT, hMT⟩ : ∃ r, r = LAY + recL := ⟨_, rfl⟩
  obtain ⟨FR, hFR⟩ : ∃ r, r = MT + massL := ⟨_, rfl⟩
  have hrecL18 : 33 ≤ recL := by omega
  have hnL' : (needL [E.x.n, A.nSub]).Ok E.lim LAY (d + 4) := by rw [hLAY]; exact hnL
  have hnM' : (needM [E.x.n, A.nSub, E.x.n, E.x.n, E.x.n, 2 ^ E.w]).Ok E.lim MT (d + 4) := by
    rw [hMT, hLAY, hrecL]; exact hnM
  have hnP' : (needP [E.x.n, A.nSub, E.x.n, E.x.n, E.x.n, 2 ^ E.w]).Ok E.lim (FR + nd) (d + 6) := by
    rw [hFR, hMT, hLAY, hrecL, hmassL, hnd]; simpa [Nat.add_assoc] using hnP
  have hspace : FR + nd ≤ E.lim.space := by have := hnP'.cells; omega
  have hsw : (E.lim.space : ℤ) ≤ E.lim.word := hnL.space
  have hdL := hnL.depth
  have hdP := hnP'.depth
  have hsp1 : 1 ≤ E.lim.space := by omega
  have hsp1' : (1 : ℤ) ≤ E.lim.space := by exact_mod_cast hsp1
  have hw1 : (1 : ℤ) ≤ E.lim.word := by omega
  have hreclen := sr2h2qcbd_rec_len M E.x.n A.nSub
  have hmasslen := sr2h2qcBm_mass_len M E.x.n (rootInstOfListInst E.x E.w) A.sub
  -- the greedy contract
  have hSelC : ∀ μ3 : ℕ → ℤ, (∀ a < RA, μ3 a = μ a) →
      Seg μ3 LAY (sr2h2qcBRec M E.x.n A.nSub) →
      Seg μ3 MT (sr2lakqMass (sr2hrdLay M E.x.n) (rootInstOfListInst E.x E.w) A.sub) →
      μ3 RA = (FR : ℤ) →
      Meets E.lim Prog iSel (d + 3 + 1)
        (List.replicate 14 0 ++ [(nd : ℤ), ((sr2lagRad (sr2hrdLay M E.x.n) : ℕ) : ℤ), (FR : ℤ),
          ((FR + nd : ℕ) : ℤ), (LAY : ℤ), (MT : ℤ)]) μ3
        (sr2lcmASelSteps (sr2lagND (sr2hrdLay M E.x.n)) (sr2lagRad (sr2hrdLay M E.x.n))
          (CP * (sr2lagNTb (sr2hrdLay M E.x.n) + 1) * (Nat.log2 E.x.n + 1) ^ kP + 20) 2)
        fun _ μ' => ∃ pre : List ℕ, pre.length = nd ∧
          (∀ x ∈ pre, x < sr2lagRad (sr2hrdLay M E.x.n)) ∧
          sr2h2qcBPeV M E.x.n (rootInstOfListInst E.x E.w) A.sub pre ≤
            sr2h2qcBPeV M E.x.n (rootInstOfListInst E.x E.w) A.sub [] ∧
          Sr2lcmAKeep μ3 FR nd (FR + nd) μ' ∧ Sr2lcmADig μ' FR pre := by
    intro μ3 hag hq hqm hRA
    subst hnd
    exact sr2h2qcbd_sel (dp := d + 4) hsel had hP (by omega) hw1 hsw (rootInstOfListInst E.x E.w)
      A.sub μ3 FR LAY MT (FR + sr2lagND (sr2hrdLay M E.x.n)) hn hradw hstep hradpos rfl
      hspace hq (by omega) hqm (by omega) hnP'
  have hBA := hA.2.2.1
  have hLay2 := hOk.hcsrLay
  have hLayC : Meets E.lim Prog iLay (d + 3 + 1) [(E.x.n : ℤ), (A.nSub : ℤ), (LAY : ℤ)] μ
      (CL * (E.x.n + A.nSub + 1) * (Nat.log2 E.x.n + 1) ^ kL)
      fun r μ1 => r = (MT : ℤ) ∧ Seg μ1 LAY (sr2h2qcBRec M E.x.n A.nSub) ∧
        ∀ a < LAY, μ1 a = μ a :=
    (sr2h2qcbd_lay_c hL E.lim (d + 4) E.x.n A.nSub LAY μ hn hnL').mono le_rfl
      fun r μ' h => by
        have e : LAY + (33 + 18 * sr2hplNB M E.x.n) = MT := by omega
        rw [e] at h; exact h
  have hMassC : ∀ μ1 : ℕ → ℤ, Seg μ1 LAY (sr2h2qcBRec M E.x.n A.nSub) →
      (∀ a < LAY, μ1 a = μ a) →
      Meets E.lim Prog iMass (d + 3 + 1) [(E.x.n : ℤ), (A.nSub : ℤ), (E.x.n : ℤ), (E.x.n : ℤ),
        (E.csr.L_OFF : ℤ), (SUB : ℤ), (LAY : ℤ), (MT : ℤ)] μ1
        (CM * (E.x.n * E.x.n + E.x.n + E.x.n + A.nSub +
          (sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT + 1) * (Nat.log2 E.x.n + 1) ^ kM)
        fun r μ2 => r = (FR : ℤ) ∧
          Seg μ2 MT (sr2lakqMass (sr2hrdLay M E.x.n) (rootInstOfListInst E.x E.w) A.sub) ∧
          ∀ a < MT, μ2 a = μ1 a := by
    intro μ1 hql hag
    obtain ⟨csr, hLoff, -, hlr⟩ := sr2h2qcbd_csr hOk hn μ1 (fun a ha => by
      rw [hag a (by omega)]; exact hs a (by omega))
    have := sr2h2qcbd_mass_c hMs E.lim (d + 4) E.x.n (rootInstOfListInst E.x E.w) A.sub μ1 csr
      SUB LAY MT hn (by omega) (by rw [hLoff]; omega) hlr
      (fun j => by rw [hStab μ1 (fun b h1 h2 => hag b (by omega)) j])
      (by omega) hql hnM'
    rw [hLoff] at this
    refine this.mono le_rfl fun r μ' h => ?_
    have e : MT + ((sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT + 1) = FR := by omega
    rw [e] at h; exact h
  have hArgs : sr2h2qcArgs E nPools POOL_IN BASE [RA] =
      [(E.ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ), (BASE : ℤ), (RA : ℤ)] := by
    simp [sr2h2qcArgs]
  rw [hArgs]
  have hM5 := sr2h2qcbd_meets (lim := E.lim) (P := Prog) (iLay := iLay) (iMass := iMass)
    (iSel := iSel) (d := d + 3) hbody (μ := μ)
    (TC := E.ctx.TALLY_CTX) (nPools := nPools) (POOL_IN := POOL_IN) (BASE := BASE) (RA := RA)
    (n := E.x.n) (Lo := E.csr.L_OFF) (nSub := A.nSub) (SUB := SUB) (LAY := LAY) (MT := MT)
    (FR := FR) (nd := nd) (rad := sr2lagRad (sr2hrdLay M E.x.n))
    (Seg · LAY (sr2h2qcBRec M E.x.n A.nSub))
    (Seg · MT (sr2lakqMass (sr2hrdLay M E.x.n) (rootInstOfListInst E.x E.w) A.sub))
    (fun μ3 μ' => ∃ pre : List ℕ, pre.length = nd ∧
          (∀ x ∈ pre, x < sr2lagRad (sr2hrdLay M E.x.n)) ∧
          sr2h2qcBPeV M E.x.n (rootInstOfListInst E.x E.w) A.sub pre ≤
            sr2h2qcBPeV M E.x.n (rootInstOfListInst E.x E.w) A.sub [] ∧
          Sr2lcmAKeep μ3 FR nd (FR + nd) μ' ∧ Sr2lcmADig μ' FR pre)
    hTC7 hTC16 hSa (by simpa using hSb) hLAY (by omega) (by omega) hspace hsw
    ⟨by omega, by omega, by omega⟩ hLayC hMassC
    (fun μ1 h => by
      have := sr2h2qcbd_hdr_nd h
      rw [hnd]; exact this)
    (fun μ1 μ2 h hag i hi => by
      rw [hreclen] at hi
      rw [hag (LAY + i) (by omega) (by omega)]; exact h i (by rw [hreclen]; omega))
    (fun μ1 μ2 h hag i hi => by
      rw [hmasslen] at hi
      rw [hag (MT + i) (by omega) (by omega)]; exact h i (by rw [hmasslen]; omega))
    hSelC (by omega)
  refine hM5.mono le_rfl ?_
  rintro r μ' ⟨hr, μ3, hag3, hql3, hqm3, hRA3, pre, hlen, hlt, hpe, hkeep, hdig⟩
  have hRAFR : RA < FR := by omega
  have hext' : 1 + recL + massL + nd ≤ ext := by omega
  have hrg : sr2lagND (sr2hrdLay M E.x.n) = (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).nd := rfl
  obtain ⟨φ, hφ⟩ := sr2lcmA_phi (nd := (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).nd)
    (rad := (sr2hrdD.rg M E A.nSub A.sub A.srk A.hn).rad) (pre := pre) (by omega) hlt
  have hlenφ : (sr2lcDigits φ).length = nd := by
    simp [sr2lcDigits]; omega
  have hμ'RA : μ' RA = (FR : ℤ) := by
    rw [hkeep RA (by omega) (Or.inl hRAFR)]; exact hRA3
  refine ⟨FR + nd, ⟨hr, by omega, by omega, fun a ha => ?_⟩, φ, ?_, ?_⟩
  · rw [hkeep a (by omega) (Or.inl (by omega))]; exact hag3 a ha
  · apply hfinal φ
    rw [hφ]
    exact hpe.trans hinit
  · refine sr2h2qcbd_dig_loc φ hμ'RA ?_ (by omega) (by omega) hRAFR
    rw [hφ]; exact hdig

end Core

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage B top: code, need and budget (`ModSr2Hub2PlanQCoreBTopBud`)

Prefix `sr2h2qcbd`. The code `sr2h2qcbdCode` and the uniform polynomial need `sr2h2qcbdNeed`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The stage code at `o`: body, selector adapter, greedy selector, then the three libraries. -/
def sr2h2qcbdCode (cL cM cP : ℕ → List Stmt) (eL eM eP o : ℕ) : List Stmt :=
  [sr2h2qcbdBody (o + 3 + eL) (o + 3 + (cL (o + 3)).length + eM) (o + 2),
    sr2h2qcbdAdapter (o + 3 + (cL (o + 3)).length + (cM (o + 3 + (cL (o + 3)).length)).length + eP),
    sr2lcmASelBody (o + 1) 2] ++ cL (o + 3) ++ cM (o + 3 + (cL (o + 3)).length) ++
    cP (o + 3 + (cL (o + 3)).length + (cM (o + 3 + (cL (o + 3)).length)).length)

/-- The uniform polynomial need. -/
def sr2h2qcbdNeed (S K : ℕ) (ps : List ℕ) : Need :=
  ⟨polyBound S K ps, polyBound S K ps, polyBound S K ps⟩

theorem sr2h2qcbd_need_poly (S K : ℕ) : PolyNeedN (sr2h2qcbdNeed S K) :=
  ⟨S, K, fun _ => ⟨le_rfl, le_rfl, le_rfl⟩⟩

/-- The code positions. -/
theorem sr2h2qcbd_at {Prog : Program} {o : ℕ} {cL cM cP : ℕ → List Stmt} {eL eM eP : ℕ}
    (h : sr2hbAt Prog o (sr2h2qcbdCode cL cM cP eL eM eP o)) :
    Prog[o]? = some (sr2h2qcbdBody (o + 3 + eL) (o + 3 + (cL (o + 3)).length + eM) (o + 2)) ∧
    Prog[o + 1]? = some (sr2h2qcbdAdapter
      (o + 3 + (cL (o + 3)).length + (cM (o + 3 + (cL (o + 3)).length)).length + eP)) ∧
    Prog[o + 2]? = some (sr2lcmASelBody (o + 1) 2) ∧
    sr2hbAt Prog (o + 3) (cL (o + 3)) ∧
    sr2hbAt Prog (o + 3 + (cL (o + 3)).length) (cM (o + 3 + (cL (o + 3)).length)) ∧
    sr2hbAt Prog (o + 3 + (cL (o + 3)).length + (cM (o + 3 + (cL (o + 3)).length)).length)
      (cP (o + 3 + (cL (o + 3)).length + (cM (o + 3 + (cL (o + 3)).length)).length)) := by
  unfold sr2h2qcbdCode at h
  have hA := sr2h2qc_at_left h
  have hP := sr2h2qc_at_right h
  have hB := sr2h2qc_at_left hA
  have hM := sr2h2qc_at_right hA
  have hh := sr2h2qc_at_left hB
  have hL := sr2h2qc_at_right hB
  simp only [List.length_append, List.length_cons, List.length_nil] at hP hM hL
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hh 0 (by simp)
  · simpa using hh 1 (by simp)
  · simpa using hh 2 (by simp)
  · simpa [Nat.add_assoc] using hL
  · simpa [Nat.add_assoc] using hM
  · simpa [Nat.add_assoc] using hP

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
Prefix `sr2h2qcbd`. `sr2h2qcB_top_done : type_of% @sr2h2qcB_top`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 4000000 in
theorem sr2h2qcB_top_done : stub_pi% @sr2h2qcB_top.stmt := by
  intro hmp hlay hmass hpe M hM
  have hM0 : 0 < M := by omega
  obtain ⟨N1, hN1⟩ := hmp M hM
  obtain ⟨cL, eL, CL, kL, needL, hpL, hL⟩ := hlay M hM
  obtain ⟨cM, eM, CM, kM, needM, hpM, hMs⟩ := hmass M hM
  obtain ⟨cP, eP, CP, kP, needP, hpP, hP⟩ := hpe M hM
  obtain ⟨sL, kL', hpL'⟩ := hpL
  obtain ⟨sM, kM', hpM'⟩ := hpM
  obtain ⟨sP, kP', hpP'⟩ := hpP
  obtain ⟨R0, hR0⟩ : ∃ R0, R0 = 272 * Nat.factorial
    (max (sr2hrtTy M).nF (sr2hrtTy M).nO) := ⟨_, rfl⟩
  set S1 := (sL + 7 * kL') + (sM + 7 * kM') + (sP + 7 * kP') + R0 with hS1
  set K1 := 6 * (kL' + kM' + kP') + 4 with hK1
  refine ⟨sr2h2qcbdCode cL cM cP eL eM eP, 0, N1,
    4 * (66 * CL + 69 * CM + R0 * CP + 66 * R0 + 114), kL + kM + kP + 2, 2,
    sr2h2qcbdNeed (S1 + 7) K1, fun ps => polyBound (S1 + 7) K1 ps,
    sr2h2qcbd_need_poly _ _, ⟨S1 + 7, K1, fun _ => le_rfl⟩, by norm_num, by norm_num, ?_⟩
  intro Prog o hat planNeed E hOk d nPools POOL_IN BASE p μ0 hC hB
  obtain ⟨hbody, had, hsel, hatL, hatM, hatP⟩ := sr2h2qcbd_at hat
  unfold Sr2h2qcSpecB
  intro μ RA A hA hnd
  obtain ⟨hstep, hinit, hfinal, hsize, hrad⟩ := hN1 N1 planNeed E le_rfl hOk A.nSub A.sub A.srk A.hn
    hA.2.1.hpool
  have hn : 0 < E.x.n := A.hn
  have hq := hOk.hq
  have hnSub : A.nSub ≤ 64 * E.x.n := by
    have h1 := hA.2.1.hnSub
    rcases sr2h2qcbd_nSub_le E.x.n _ le_rfl with h2 | h2
    · exact h1.trans h2
    · omega
  have hnd1 : 1 ≤ sr2lagND (sr2hrdLay M E.x.n) :=
    sr2h2qdnd_pos _ (sr2hpl_nB_pos hM0 E.x.n)
  have hradC : sr2lagRad (sr2hrdLay M E.x.n) = R0 := by rw [hrad, hR0]
  set B := polyBound S1 K1 [E.x.n, E.x.q, E.x.K] with hB'
  have fL := hpL' [E.x.n, A.nSub]
  have fM := hpM' [E.x.n, A.nSub, E.x.n, E.x.n, E.x.n, 2 ^ E.w]
  have fP := hpP' [E.x.n, A.nSub, E.x.n, E.x.n, E.x.n, 2 ^ E.w]
  rw [← hq] at fM fP
  have uL : polyBound sL kL' [E.x.n, A.nSub] ≤ B :=
    sr2h2qcbd_up2 hnSub (by omega) (by omega)
  have uM : polyBound sM kM' [E.x.n, A.nSub, E.x.n, E.x.n, E.x.n, E.x.q] ≤ B :=
    sr2h2qcbd_up6 hnSub (by omega) (by omega)
  have uP : polyBound sP kP' [E.x.n, A.nSub, E.x.n, E.x.n, E.x.n, E.x.q] ≤ B :=
    sr2h2qcbd_up6 hnSub (by omega) (by omega)
  have uR : R0 ≤ B := sr2h2qcbd_pbc _ _ _ _ _ _ (by
    have : R0 < 2 ^ R0 := Nat.lt_two_pow_self
    have : 2 ^ R0 ≤ 2 ^ S1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega)
  have uN : E.x.n + 1 ≤ B := by
    have := sr2h2qcbd_pbn S1 K1 E.x.n E.x.q E.x.K 1 (by omega)
    simpa using this
  -- size facts
  have hlog := sr2h2qcbd_log_le E.x.n
  have h4 : (E.x.n + 1) ^ 4 ≤ B := sr2h2qcbd_pbn S1 K1 E.x.n E.x.q E.x.K 4 (by omega)
  have hL2 : (Nat.log2 E.x.n + 1) ^ 2 * E.x.n ^ 2 ≤ (E.x.n + 1) ^ 4 := by
    calc (Nat.log2 E.x.n + 1) ^ 2 * E.x.n ^ 2 ≤ (E.x.n + 1) ^ 2 * (E.x.n + 1) ^ 2 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hlog _) (Nat.pow_le_pow_left (by omega) _)
      _ = (E.x.n + 1) ^ 4 := by ring
  have hsz := hsize.trans hL2
  have hNT : sr2lagNTb (sr2hrdLay M E.x.n) + 1 ≤ (E.x.n + 1) ^ 4 :=
    le_trans (Nat.le_mul_of_pos_left _ hnd1) hsz
  have uND : sr2lagND (sr2hrdLay M E.x.n) ≤ B :=
    le_trans (Nat.le_mul_of_pos_right _ (by omega)) (hsz.trans h4)
  have uMS : (sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT + 1 ≤ B :=
    (by have := sr2h2qcbd_labST_le (sr2hrdLay M E.x.n); omega : _ ≤ (E.x.n + 1) ^ 4).trans h4
  have uNB : sr2hplNB M E.x.n ≤ B := by
    have := sr2hpl_nB_le_log hM0 E.x.n
    omega
  have hB1 : 1 ≤ B := sr2h2qc_pb_one _ _ _
  have W7 : polyBound (S1 + 7) K1 [E.x.n, E.x.q, E.x.K] = 128 * B := by
    rw [sr2h2qc_pb_add]; show 2 ^ 7 * B = 128 * B; norm_num
  have hnd' : Need.Ok ⟨128 * B, 128 * B, 128 * B⟩ E.lim RA (d + 3) := by
    have := hnd
    simp only [sr2h2qcbdNeed, W7] at this
    exact this
  have hreclen : (33 + 18 * sr2hplNB M E.x.n) ≤ 51 * B := by omega
  have hrp : 0 < sr2lagRad (sr2hrdLay M E.x.n) := by
    rw [hradC, hR0]; exact Nat.mul_pos (by norm_num) (Nat.factorial_pos _)
  have hradw : ((sr2lagRad (sr2hrdLay M E.x.n) : ℕ) : ℤ) ≤ E.lim.word := by
    have := hnd'.word
    simp only at this
    have h2 : ((R0 : ℕ) : ℤ) ≤ ((128 * B : ℕ) : ℤ) := by exact_mod_cast (by omega : R0 ≤ 128 * B)
    rw [hradC]; push_cast at h2 this ⊢; omega
  have hnL : (needL [E.x.n, A.nSub]).Ok E.lim (RA + 1) (d + 4) :=
    hnd'.mono (by simp only; omega) (by simp only; omega) (by simp only; omega)
  have hnM : (needM [E.x.n, A.nSub, E.x.n, E.x.n, E.x.n, 2 ^ E.w]).Ok E.lim
      (RA + 1 + (33 + 18 * sr2hplNB M E.x.n)) (d + 4) := by
    rw [← hq]
    exact hnd'.mono (by simp only; omega) (by simp only; omega) (by simp only; omega)
  have hnP : (needP [E.x.n, A.nSub, E.x.n, E.x.n, E.x.n, 2 ^ E.w]).Ok E.lim
      (RA + 1 + (33 + 18 * sr2hplNB M E.x.n) +
        ((sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT + 1) +
        sr2lagND (sr2hrdLay M E.x.n)) (d + 6) := by
    rw [← hq]
    exact hnd'.mono (by simp only; omega) (by simp only; omega) (by simp only; omega)
  have hcore := sr2h2qcbd_core (o := o) (iLay := o + 3 + eL) hM hbody hsel had
    (hL Prog _ hatL) (hMs Prog _ hatM) (hP Prog _ hatP) hOk A hstep hinit hfinal hrp hradw
    hC hB hA hnL hnM hnP (ext := polyBound (S1 + 7) K1 [E.x.n, E.x.q, E.x.K])
    (by rw [W7]; omega)
  refine hcore.mono ?_ fun r μ' h => h
  have ht := sr2h2qcbd_time_le E.x.n (Nat.log2 E.x.n + 1) A.nSub
    (sr2lagND (sr2hrdLay M E.x.n)) (sr2lagNTb (sr2hrdLay M E.x.n))
    ((sr2hrdLay M E.x.n).labS * (sr2hrdLay M E.x.n).labT) R0 CL kL CM kM CP kP
    (sr2lagRad (sr2hrdLay M E.x.n)) hn (by omega) hnSub hnd1 hsize
    (sr2h2qcbd_labST_le _) hradC.le
  have he := sr2h2qcbd_exp2 E.x.n
  unfold sr2plBudget
  refine ht.trans ?_
  calc _ ≤ (66 * CL + 69 * CM + R0 * CP + 66 * R0 + 114) * (Nat.log2 E.x.n + 1) ^
        (kL + kM + kP + 2) * (4 * srExpSizeExact E.x.n 2) := Nat.mul_le_mul_left _ he
    _ = _ := by push_cast; ring_nf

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
# Class tests at the root layout: arithmetic (`ModSr2LayAffineKindRamQYHubA`)

Prefix `sr2lakqy`. For `M > 0`: `Z = nB · zc + 2`, the digit count bound `nd ≤ A · nB² · 2^(nB e₁)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section Hub

variable (M n : ℕ)

/-- The `nB`-coefficient of the size. -/
noncomputable def sr2lakqyZc : ℕ :=
  1 + sr2hrtDXb M + sr2hrtDZb M + (sr2hrtTy M).nF + (sr2hrtTy M).nO + (sr2hrtTy M).rho +
    (sr2hrtTy M).ap + (sr2hrtTy M).sp + (sr2hrtTy M).rl + (sr2hrtTy M).tp + (sr2hrtTy M).rt

theorem sr2lakqyH_mO : (sr2hrdLay M n).mO = sr2hplNB M n * (sr2hrtTy M).nO :=
  sr2h2qcBpb_tot M n _

theorem sr2lakqyH_z : sr2lakqSz (sr2hrdLay M n) = sr2hplNB M n * sr2lakqyZc M + 2 := by
  unfold sr2lakqSz
  rw [sr2h2qcBpp_dX, sr2h2qcBpp_dZ, sr2h2qcBpp_mF, sr2h2qcBpp_RHO, sr2h2qcBpp_AP, sr2h2qcBpp_SP,
    sr2h2qcBpp_RL, sr2h2qcBpp_TP, sr2h2qcBpp_RT, sr2lakqyH_mO]
  have : (sr2hrdLay M n).nB = sr2hplNB M n := rfl
  rw [this]
  unfold sr2lakqyZc
  ring

theorem sr2lakqyH_z_le (hM : 0 < M) :
    sr2lakqSz (sr2hrdLay M n) ≤ sr2lakqyZc M * (Nat.log2 n + 1) + 2 := by
  rw [sr2lakqyH_z, mul_comm]
  have := sr2hpl_nB_le_log hM n
  have := Nat.mul_le_mul_left (sr2lakqyZc M) this
  omega

theorem sr2lakqyH_nB_le_z : sr2hplNB M n ≤ sr2lakqSz (sr2hrdLay M n) := by
  rw [sr2lakqyH_z]
  have : 1 ≤ sr2lakqyZc M := by unfold sr2lakqyZc; omega
  nlinarith [Nat.zero_le (sr2hplNB M n)]

/-- The constant `c5`. -/
noncomputable def sr2lakqyC5 : ℕ := 2 ^ ((sr2hrtTy M).ap + (sr2hrtTy M).tp) * (1 + (sr2hrtTy M).nO)

/-- The digit count bound. -/
theorem sr2lakqyH_nd (hM : 0 < M) :
    sr2lagND (sr2hrdLay M n) ≤
      (9 * M * M + (M + 1) + sr2lakqyC5 M) * (sr2hplNB M n * sr2hplNB M n) *
        2 ^ (sr2hplNB M n * sr2h2qcBe1 M) := by
  rw [sr2h2qcB_nd_eq]
  set B := sr2hplNB M n with hB
  set F1 := 2 ^ (B * sr2h2qcBe1 M) with hF1
  have hF1p : 1 ≤ F1 := Nat.one_le_two_pow
  have hB1 : 1 ≤ B := sr2hpl_nB_pos hM n
  have hlab : (sr2hrdLay M n).labS ≤ F1 := by
    have := sr2h2qcB_Q_le M n
    have h17 : 1 ≤ 17 ^ (sr2hrdLay M n).dX := Nat.one_le_pow _ _ (by norm_num)
    exact (Nat.le_mul_of_pos_right _ h17).trans this
  have hdI := sr2h2qcB_dIn_le M n
  have hnF := sr2h2qcB_nF_le M
  have hrho := sr2h2qcB_rho_le M
  have hsp := sr2h2qcB_sp_le M
  have hdX := sr2h2qcB_dXb_le M
  have hBB : 1 ≤ B * B := Nat.mul_pos hB1 hB1
  have t1 : B * (sr2hrtTy M).nF * (B * sr2hrtDXb M) ≤ (M * M) * (B * B) * F1 := by
    calc B * (sr2hrtTy M).nF * (B * sr2hrtDXb M) = ((sr2hrtTy M).nF * sr2hrtDXb M) * (B * B) := by ring
      _ ≤ (M * M) * (B * B) * 1 := by
          rw [mul_one]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hnF hdX)
      _ ≤ _ := Nat.mul_le_mul_left _ hF1p
  have t2 : B * (sr2hrtTy M).rho * (sr2hrdLay M n).dIn ≤ (7 * (M * M)) * (B * B) * F1 := by
    calc B * (sr2hrtTy M).rho * (sr2hrdLay M n).dIn
        ≤ B * M * (7 * (B * M)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hrho) hdI
      _ = (7 * (M * M)) * (B * B) * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hF1p
  have t3 : B * (sr2hrtTy M).sp * (B * sr2hrtDXb M) ≤ (M * M) * (B * B) * F1 := by
    calc B * (sr2hrtTy M).sp * (B * sr2hrtDXb M) = ((sr2hrtTy M).sp * sr2hrtDXb M) * (B * B) := by ring
      _ ≤ (M * M) * (B * B) * 1 := by
          rw [mul_one]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hsp hdX)
      _ ≤ _ := Nat.mul_le_mul_left _ hF1p
  have t4 : (sr2hrdLay M n).labS * (B * (1 + (sr2hrtTy M).nF)) ≤ (M + 1) * (B * B) * F1 := by
    calc (sr2hrdLay M n).labS * (B * (1 + (sr2hrtTy M).nF)) ≤ F1 * (B * (M + 1)) :=
          Nat.mul_le_mul hlab (Nat.mul_le_mul_left _ (by omega))
      _ ≤ F1 * (B * B * (M + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = (M + 1) * (B * B) * F1 := by ring
  have t5 : B * (2 ^ ((sr2hrtTy M).ap + (sr2hrtTy M).tp) * (1 + (sr2hrtTy M).nO)) ≤
      sr2lakqyC5 M * (B * B) * F1 := by
    unfold sr2lakqyC5
    calc _ = (2 ^ ((sr2hrtTy M).ap + (sr2hrtTy M).tp) * (1 + (sr2hrtTy M).nO)) * B * 1 := by ring
      _ ≤ (2 ^ ((sr2hrtTy M).ap + (sr2hrtTy M).tp) * (1 + (sr2hrtTy M).nO)) * (B * B) * 1 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by nlinarith))
      _ ≤ _ := by rw [mul_one]; exact Nat.le_mul_of_pos_right _ hF1p
  have : (9 * M * M + (M + 1) + sr2lakqyC5 M) * (B * B) * F1 =
      (M * M) * (B * B) * F1 + (7 * (M * M)) * (B * B) * F1 + (M * M) * (B * B) * F1 +
        (M + 1) * (B * B) * F1 + sr2lakqyC5 M * (B * B) * F1 := by ring
  rw [this]
  omega

end Hub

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
# Class tests at the root layout: constants and bounds (`ModSr2LayAffineKindRamQYHubB`)

Prefix `sr2lakqyH`. The root class test is the generic code at `nb = 1`, `tys = fun _ => sr2hrtTy M`,
`a = fun _ => c.num`, `dd = c.den`, `U = sr2h2qcBu p`, none of which depends on `n`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option linter.unusedSectionVars false

section Consts

variable (M p : ℕ)

/-- The type table. -/
noncomputable def sr2lakqyHtys : ℕ → Sr2lakTy := fun _ => sr2hrtTy M

/-- The coefficient map. -/
noncomputable def sr2lakqyHa : ℕ → ℤ := fun _ => (sr2h2qcBc p).num

/-- The common denominator. -/
noncomputable def sr2lakqyHd : ℕ := (sr2h2qcBc p).den

/-- The extra constant. -/
noncomputable def sr2lakqyHex : ℕ :=
  (sr2h2qcBc p).den + p + 272 * Nat.factorial (max (sr2hrtTy M).nF (sr2hrtTy M).nO) +
    9 * M * M + (M + 1) + sr2h2qcBe1 M + 4

/-- `K0`. -/
noncomputable def sr2lakqyHK0 : ℕ :=
  sr2lakqnxK 1 (sr2lakqyHtys M) (sr2lakqyHa p) (sr2h2qcBu p) (sr2lakqyHex M p)

/-- `K = 3 K0 + 2`. -/
noncomputable def sr2lakqyHK : ℕ := 3 * sr2lakqyHK0 M p + 2

theorem sr2lakqyH_k0_ge : sr2lakqyHex M p + sr2lakqyC5 M ≤ sr2lakqyHK0 M p := by
  unfold sr2lakqyHK0 sr2lakqnxK sr2lakqnxBd sr2lakqyC5
  simp only [sum_range_one, sr2lakqyHtys]
  omega

theorem sr2lakqyH_k0_100 : 100 ≤ sr2lakqyHK0 M p := sr2lakqnx_k_100

theorem sr2lakqyH_k0_ex : sr2lakqyHex M p ≤ sr2lakqyHK0 M p := sr2lakqnx_k_extra

theorem sr2lakqyH_ha : ∀ g < 1, (sr2lakqyHa p g).natAbs ≤
    sr2lakqyHd p * ⌈|sr2h2qcBu p g|⌉₊ := by
  intro g _
  have hd : (0 : ℚ) < (sr2h2qcBc p).den := by exact_mod_cast (sr2h2qcBc p).den_pos
  have key : (((sr2h2qcBc p).num.natAbs : ℕ) : ℚ) ≤
      ((sr2h2qcBc p).den : ℚ) * (⌈|sr2h2qcBu p g|⌉₊ : ℚ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, sr2h2qcB_u_eq, ← Rat.mul_den_eq_num, abs_mul,
      abs_of_pos hd, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) hd.le
  exact_mod_cast key

theorem sr2lakqyH_hty (n : ℕ) : Sr2lakqnTy (sr2hrdLay M n) 1 (sr2lakqyHtys M) :=
  ⟨fun β _ => Nat.one_pos, rfl, Sr2hrmData.lay_JT sr2hrdD M n⟩

theorem sr2lakqyH_H (hM : 0 < M) (n : ℕ) :
    Sr2lakqnxH (sr2hrdLay M n) (sr2lakqyHa p) (sr2lakqyHK M p) := by
  have hge := sr2lakqyH_k0_ge M p
  have h100 := sr2lakqyH_k0_100 M p
  have hex := sr2lakqyH_k0_ex M p
  have hK0K : sr2lakqyHK0 M p ≤ sr2lakqyHK M p := by unfold sr2lakqyHK; omega
  have hty := sr2lakqyH_hty M n
  refine ⟨by unfold sr2lakqyHK; omega, ?_, ?_, fun β hβ => ?_, hty.jt⟩
  · rw [sr2h2qcB_rad M n hM]
    have : 272 * Nat.factorial (max (sr2hrtTy M).nF (sr2hrtTy M).nO) ≤ sr2lakqyHex M p := by
      unfold sr2lakqyHex; omega
    omega
  · set B := sr2hplNB M n with hB
    have hB1 : 1 ≤ B := sr2hpl_nB_pos hM n
    have hnd := sr2lakqyH_nd M n hM
    have hz := sr2lakqyH_nB_le_z M n
    have hA : 9 * M * M + (M + 1) + sr2lakqyC5 M ≤ sr2lakqyHK M p := by
      unfold sr2lakqyHex at hge; omega
    have he1 : sr2h2qcBe1 M + 2 ≤ sr2lakqyHK M p := by
      unfold sr2lakqyHex at hge; omega
    have hBB : B * B ≤ 2 ^ (2 * B) := by
      have := Nat.lt_two_pow_self (n := B)
      calc B * B ≤ 2 ^ B * 2 ^ B := Nat.mul_le_mul this.le this.le
        _ = 2 ^ (2 * B) := by rw [← pow_add]; ring_nf
    have hex2 : 2 ^ (2 * B) * 2 ^ (B * sr2h2qcBe1 M) ≤ 2 ^ (sr2lakqyHK M p * sr2lakqSz (sr2hrdLay M n)) := by
      rw [← pow_add]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      calc 2 * B + B * sr2h2qcBe1 M = B * (sr2h2qcBe1 M + 2) := by ring
        _ ≤ sr2lakqSz (sr2hrdLay M n) * sr2lakqyHK M p := Nat.mul_le_mul hz he1
        _ = _ := by ring
    calc sr2lagND (sr2hrdLay M n) ≤ (9 * M * M + (M + 1) + sr2lakqyC5 M) * (B * B) *
          2 ^ (B * sr2h2qcBe1 M) := hnd
      _ ≤ sr2lakqyHK M p * 2 ^ (2 * B) * 2 ^ (B * sr2h2qcBe1 M) :=
          Nat.mul_le_mul (Nat.mul_le_mul hA hBB) le_rfl
      _ = sr2lakqyHK M p * (2 ^ (2 * B) * 2 ^ (B * sr2h2qcBe1 M)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hex2
  · have hg := sr2lakqnx_k_ty (tys := sr2lakqyHtys M) (a := sr2lakqyHa p) (U := sr2h2qcBu p)
      (extra := sr2lakqyHex M p) (g := 0) Nat.one_pos
    exact sr2lakqnx_ty_mono hg hK0K

end Consts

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
# Class tests at the root layout: need, word and time (`ModSr2LayAffineKindRamQYHubC`)

Prefix `sr2lakqyH`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option linter.unusedSectionVars false

section Num

variable (M p : ℕ)

/-- `F(n) = 2^(20 K(K+1)) · 2^(10 K(K+1) zc (log₂ n + 1))`. -/
noncomputable def sr2lakqyHF (n : ℕ) : ℕ :=
  2 ^ (20 * (sr2lakqyHK M p * (sr2lakqyHK M p + 1))) *
    2 ^ ((10 * (sr2lakqyHK M p * (sr2lakqyHK M p + 1)) * sr2lakqyZc M) * (Nat.log2 n + 1))

/-- `G(n) = 100 K K (zc (log₂ n + 1) + 2)^2`. -/
noncomputable def sr2lakqyHG (n : ℕ) : ℕ :=
  100 * sr2lakqyHK M p * sr2lakqyHK M p * (sr2lakqyZc M * (Nat.log2 n + 1) + 2) ^ 2

/-- The need. -/
noncomputable def sr2lakqyHNeed (ps : List ℕ) : Need :=
  ⟨sr2lakqyHF M p (ps.getD 0 0) * (ps.getD 2 0 * ps.getD 4 0 * ps.getD 5 0 + 2),
    sr2lakqyHF M p (ps.getD 0 0) * (ps.getD 2 0 * ps.getD 4 0 * ps.getD 5 0 + 2) +
      sr2lakqyHG M p (ps.getD 0 0), 21⟩

theorem sr2lakqyH_F_pb : Sr2lakrvPB (sr2lakqyHF M p) :=
  sr2lakrv_pb_mul (sr2lakrv_pb_const _) (sr2lakrv_pb_exp _)

theorem sr2lakqyH_G_pb : Sr2lakrvPB (sr2lakqyHG M p) := by
  unfold sr2lakqyHG
  exact sr2lakrv_pb_mul (sr2lakrv_pb_const _) (sr2lakrv_pb_pow
    (sr2lakrv_pb_add (sr2lakrv_pb_mul (sr2lakrv_pb_const _) sr2lakrv_pb_log)
      (sr2lakrv_pb_const _)) 2)

theorem sr2lakqyH_need_poly : PolyNeedN (sr2lakqyHNeed M p) := by
  have hF := sr2h2qcBpp_U_of (sr2lakqyH_F_pb M p) 0
  have hG := sr2h2qcBpp_U_of (sr2lakqyH_G_pb M p) 0
  have hr : Sr2h2qcBppU fun ps => ps.getD 2 0 * ps.getD 4 0 * ps.getD 5 0 + 2 := by
    refine sr2h2qcBpp_U_mono (g := fun ps => 2 * ((ps.getD 2 0 + 1) * (ps.getD 4 0 + 1) *
      (ps.getD 5 0 + 1))) ?_ fun ps => ?_
    · exact sr2h2qcBpp_U_mul (sr2h2qcBpp_U_const 2)
        (sr2h2qcBpp_U_mul (sr2h2qcBpp_U_mul (sr2h2qcBpp_U_get 2) (sr2h2qcBpp_U_get 4))
          (sr2h2qcBpp_U_get 5))
    · show _ ≤ _
      nlinarith [Nat.zero_le (ps.getD 2 0 * ps.getD 4 0), Nat.zero_le (ps.getD 2 0 * ps.getD 5 0),
        Nat.zero_le (ps.getD 4 0 * ps.getD 5 0), Nat.zero_le (ps.getD 2 0),
        Nat.zero_le (ps.getD 4 0), Nat.zero_le (ps.getD 5 0),
        Nat.zero_le (ps.getD 2 0 * ps.getD 4 0 * ps.getD 5 0)]
  have hw := sr2h2qcBpp_U_mul hF hr
  refine sr2h2qcBpp_need hw (sr2h2qcBpp_U_add hw hG) (sr2h2qcBpp_U_const 21)

end Num

section Bounds

variable (M p : ℕ)

theorem sr2lakqyH_x10 (hM : 0 < M) (n : ℕ) :
    sr2lakqnxX (3 * sr2lakqnxK 1 (sr2lakqyHtys M) (sr2lakqyHa p) (sr2h2qcBu p)
        (sr2lakqyHex M p) + 2) (sr2lakqSz (sr2hrdLay M n)) ^ 10 ≤ sr2lakqyHF M p n := by
  have hz := sr2lakqyH_z_le M n hM
  change sr2lakqnxX (sr2lakqyHK M p) (sr2lakqSz (sr2hrdLay M n)) ^ 10 ≤ _
  unfold sr2lakqnxX sr2lakqyHF
  rw [← pow_mul, ← pow_add]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  set K := sr2lakqyHK M p
  calc K * (K + 1) * sr2lakqSz (sr2hrdLay M n) * 10
      = 10 * (K * (K + 1) * sr2lakqSz (sr2hrdLay M n)) := by ring
    _ ≤ 10 * (K * (K + 1) * (sr2lakqyZc M * (Nat.log2 n + 1) + 2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hz)
    _ = _ := by ring

theorem sr2lakqyH_q (hM : 0 < M) (n : ℕ) :
    100 * (3 * sr2lakqnxK 1 (sr2lakqyHtys M) (sr2lakqyHa p) (sr2h2qcBu p)
        (sr2lakqyHex M p) + 2) * (3 * sr2lakqnxK 1 (sr2lakqyHtys M) (sr2lakqyHa p) (sr2h2qcBu p)
        (sr2lakqyHex M p) + 2) * sr2lakqSz (sr2hrdLay M n) * sr2lakqSz (sr2hrdLay M n) ≤
      sr2lakqyHG M p n := by
  have hz := sr2lakqyH_z_le M n hM
  unfold sr2lakqyHG
  change 100 * sr2lakqyHK M p * sr2lakqyHK M p * _ * _ ≤ _
  rw [pow_two]
  set K := sr2lakqyHK M p
  have := Nat.mul_le_mul hz hz
  calc 100 * K * K * sr2lakqSz (sr2hrdLay M n) * sr2lakqSz (sr2hrdLay M n)
      = 100 * K * K * (sr2lakqSz (sr2hrdLay M n) * sr2lakqSz (sr2hrdLay M n)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ this

/-- The time constant. -/
noncomputable def sr2lakqyHC : ℕ :=
  100000 * (4 * sr2lakqyHK M p * sr2lakqyHK M p) ^ 4 * (sr2lakqyZc M + 2) ^ 4

theorem sr2lakqyH_time (hM : 0 < M) (n : ℕ) :
    100000 * (4 * (3 * sr2lakqnxK 1 (sr2lakqyHtys M) (sr2lakqyHa p) (sr2h2qcBu p)
        (sr2lakqyHex M p) + 2) * (3 * sr2lakqnxK 1 (sr2lakqyHtys M) (sr2lakqyHa p) (sr2h2qcBu p)
        (sr2lakqyHex M p) + 2)) ^ 4 * (sr2lagNTb (sr2hrdLay M n) + 1) *
        sr2lakqSz (sr2hrdLay M n) ^ 4 ≤
      sr2lakqyHC M p * (sr2lagNTb (sr2hrdLay M n) + 1) * (Nat.log2 n + 1) ^ 4 := by
  have hz := sr2lakqyH_z_le M n hM
  have hz2 : sr2lakqSz (sr2hrdLay M n) ≤ (sr2lakqyZc M + 2) * (Nat.log2 n + 1) := by
    have : 1 ≤ Nat.log2 n + 1 := by omega
    nlinarith
  have h4 := Nat.pow_le_pow_left hz2 4
  rw [mul_pow] at h4
  change 100000 * (4 * sr2lakqyHK M p * sr2lakqyHK M p) ^ 4 * _ * _ ≤ _
  unfold sr2lakqyHC
  calc 100000 * (4 * sr2lakqyHK M p * sr2lakqyHK M p) ^ 4 * (sr2lagNTb (sr2hrdLay M n) + 1) *
        sr2lakqSz (sr2hrdLay M n) ^ 4
      ≤ 100000 * (4 * sr2lakqyHK M p * sr2lakqyHK M p) ^ 4 * (sr2lagNTb (sr2hrdLay M n) + 1) *
        ((sr2lakqyZc M + 2) ^ 4 * (Nat.log2 n + 1) ^ 4) := Nat.mul_le_mul_left _ h4
    _ = _ := by ring

end Bounds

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
# Class tests at the root layout: `sr2h2qcB_cls_done` (`ModSr2LayAffineKindRamQYDone`)

Prefix `sr2lakqyD`.
The code `sr2lakqyCode 1 (fun _ => sr2hrtTy M)
(fun _ => c.num) (sr2h2qcBu p) c.den p K0` does not depend on `n`; `K0` is a constant of `M, p`.
**`sr2h2qcB_cls_done : type_of% @sr2h2qcB_cls`.**
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option maxHeartbeats 4000000 in
theorem sr2h2qcB_cls_done : stub_pi% @sr2h2qcB_cls.stmt := by
  intro M hM p hp
  have hM0 : 0 < M := by
    have : (0 : ℕ) < 10 ^ 15 := by norm_num
    omega
  refine ⟨fun o => sr2lakqyCode 1 (sr2lakqyHtys M) (sr2lakqyHa p) (sr2h2qcBu p)
    (sr2lakqyHd p) p (sr2lakqyHK0 M p) o, 0, sr2lakqyHC M p, 4, sr2lakqyHNeed M p,
    sr2lakqyH_need_poly M p, ?_⟩
  intro Prog o hAt lim dp n numR numI numJ w nP inst π pre μ FR LAY MT SC hn hlen hlt hdig hfr
    hrec hrl hmt hml hok
  have hrl' := hrl
  rw [sr2h2qcBp_rec_len] at hrl'
  have hLAY : LAY + (sr2lakqLay (sr2hrdLay M n)).length ≤ SC := by
    rw [sr2h2qcBp_lay_len]; omega
  have hlay : Seg μ LAY (sr2lakqLay (sr2hrdLay M n)) := (seg_append.1 hrec).1
  have hcode : ∀ j < (sr2lakqyCode 1 (sr2lakqyHtys M) (sr2lakqyHa p) (sr2h2qcBu p)
      (sr2lakqyHd p) p (sr2lakqyHK0 M p) o).length,
      Prog[o + j]? = (sr2lakqyCode 1 (sr2lakqyHtys M) (sr2lakqyHa p) (sr2h2qcBu p)
        (sr2lakqyHd p) p (sr2lakqyHK0 M p) o)[j]? := fun j hj => by
    rw [hAt j hj, List.getElem?_eq_getElem hj]
  have hok' : (⟨sr2lakqyHF M p n * (numR * numJ * 2 ^ w + 2),
      sr2lakqyHF M p n * (numR * numJ * 2 ^ w + 2) + sr2lakqyHG M p n, 21⟩ : Need).Ok lim SC dp := by
    have e : sr2lakqyHNeed M p [n, nP, numR, numI, numJ, 2 ^ w] =
        ⟨sr2lakqyHF M p n * (numR * numJ * 2 ^ w + 2),
          sr2lakqyHF M p n * (numR * numJ * 2 ^ w + 2) + sr2lakqyHG M p n, 21⟩ := by
      simp [sr2lakqyHNeed]
    rw [e] at hok
    exact hok
  have hm := sr2lakqy_meets (lay := sr2hrdLay M n) (nb := 1) (tys := sr2lakqyHtys M)
    (a := sr2lakqyHa p) (U := sr2h2qcBu p) (dd := sr2lakqyHd p) (p := p)
    (extra := sr2lakqyHex M p) (sr2lakqyH_hty M n) (sr2lakqyH_H M p hM0 n)
    (sr2h2qcBc p).den_pos (by unfold sr2lakqyHex sr2lakqyHd; omega) (sr2lakqyH_ha p)
    (sr2lakqyH_x10 M p hM0 n) (sr2lakqyH_q M p hM0 n) hcode inst π hlt hdig hfr hlay hLAY hmt hml
    hok'
  have hv : sr2lakqyVal (sr2hrdLay M n) (sr2lakqyHa p) (sr2lakqyHd p) (sr2h2qcBu p) p inst π pre =
      sr2h2qcBValC M n inst π p pre := by
    rw [sr2h2qcB_valC_eq_r M n inst π p pre hlen hlt]
    rfl
  refine hm.mono ?_ fun r μ' h => ⟨by rw [h.1, hv], h.2⟩
  have h1 := sr2lakqy_hT (lay := sr2hrdLay M n) (sr2lakqyH_hty M n) (sr2lakqyH_H M p hM0 n)
    (a := sr2lakqyHa p) (U := sr2h2qcBu p) (dd := sr2lakqyHd p) (p := p)
    (by unfold sr2lakqyHex sr2lakqyHd; omega) (sr2lakqyH_ha p)
  exact h1.trans (sr2lakqyH_time M p hM0 n)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


namespace APSPResearch.Modular.SharedRows

theorem sr2h2qccf_pts_done : ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ X, Sr2h2qccfPts M X :=
  fun _ hM => sr2h2qccf_pts_ex hM

theorem sr2h2qdpt_hyp_done : stub_pi% @sr2h2qdpt_hyp.stmt := fun M hM => by
  obtain ⟨X, hX⟩ := sr2h2qccf_pts_done M hM
  exact ⟨X, sr2h2qccfh_to_dpt hX⟩

theorem sr2h2qcc_fr_done : stub_pi% @sr2h2qcc_fr.stmt :=
  sr2h2qcc_fr_done_of sr2h2qccf_pts_done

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
# W16(a) affine kind RAM: the affine `hPts` bundle, reduction and monotonicity (`ModSr2LayAffineKindRamFrPtsHP`)

Prefix `sr2lakhp`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The point-data bundle. -/
noncomputable abbrev sr2lakhpX : Sr2lakptExt :=
  sr2lakptHX sr2lakptPTCode sr2lakptPTTP sr2lakptPTDP sr2lakptPTWP

theorem sr2lakhp_extOK : Sr2lakptExtOK sr2lakhpX := sr2lakptH_extOK sr2lakptPT_ptH

attribute [local gcongr] sr2lnkrexm_ldT_mono

theorem sr2lakhp_B_mono_R (nP numJ : ℕ) (lay : Sr2lakLay) {R R' : ℕ} (h : R ≤ R') :
    sr2lakptPTB R nP numJ lay ≤ sr2lakptPTB R' nP numJ lay := by
  unfold sr2lakptPTB
  gcongr

theorem sr2lakhp_B_mono (R R' nP nP' J J' : ℕ) (lay : Sr2lakLay) (hR : R ≤ R') (hP : nP ≤ nP')
    (hJ : J ≤ J') : sr2lakptPTB R nP J lay ≤ sr2lakptPTB R' nP' J' lay :=
  calc _ ≤ sr2lakptPTB R' nP J lay := sr2lakhp_B_mono_R _ _ _ hR
    _ ≤ sr2lakptPTB R' nP' J lay := sr2h2qdptb_B_mono _ _ _ hP
    _ ≤ _ := sr2h2qdptb_B_mono_J _ _ _ hJ

theorem sr2lakhp_TPB_mono_R (nP numJ : ℕ) (lay : Sr2lakLay) (b : ℕ) {R R' : ℕ} (h : R ≤ R') :
    sr2h2qdptbTPB R nP numJ lay b ≤ sr2h2qdptbTPB R' nP numJ lay b := by
  unfold sr2h2qdptbTPB sr2lkrf2T sr2lakrfxT sr2lakptShT
  gcongr

theorem sr2lakhp_TP_mono (R R' nP nP' J J' : ℕ) (lay : Sr2lakLay) (hR : R ≤ R') (hP : nP ≤ nP')
    (hJ : J ≤ J') : sr2lakptPTTP R nP J lay ≤ sr2lakptPTTP R' nP' J' lay := by
  rw [sr2h2qdptb_TP_eq, sr2h2qdptb_TP_eq]
  calc _ ≤ sr2h2qdptbTPB R nP J lay (sr2lakptPTB R' nP' J' lay) :=
        sr2h2qdptb_TPB_mono _ _ _ _ (sr2lakhp_B_mono _ _ _ _ _ _ _ hR hP hJ)
    _ ≤ sr2h2qdptbTPB R' nP J lay (sr2lakptPTB R' nP' J' lay) := sr2lakhp_TPB_mono_R _ _ _ _ hR
    _ ≤ sr2h2qdptbTPB R' nP' J lay (sr2lakptPTB R' nP' J' lay) := sr2h2qdptb_TPB_mono_nP _ _ _ _ hP
    _ ≤ _ := sr2h2qdptb_TPB_mono_J _ _ _ _ hJ

theorem sr2lakhp_HTH_mono (R R' nP nP' J J' : ℕ) (lay : Sr2lakLay) (hR : R ≤ R') (hP : nP ≤ nP')
    (hJ : J ≤ J') : sr2lakptHTH R nP J lay ≤ sr2lakptHTH R' nP' J' lay := by
  unfold sr2lakptHTH sr2lakptHTo sr2lakptHTm sr2lakptHTr sr2lakptHGT sr2lakptHQT srLog2Steps
  have h1 := sr2lnkrexm_log2_mono hP
  have h1' := sr2lnkrexm_log2_mono hR
  have h2 := sr2lnkrexm_ldT_mono hP (Nat.mul_le_mul_right lay.labS (by omega : 2 * nP + 2 ≤ 2 * nP' + 2))
  have h2' := sr2lnkrexm_ldT_mono hR (Nat.mul_le_mul_right lay.labT (by omega : 2 * R + 2 ≤ 2 * R' + 2))
  have h3 := sr2lnkrexm_ldT_mono hJ hP
  omega

theorem sr2lakhp_CTime_mono (R R' nP nP' J J' : ℕ) (lay : Sr2lakLay) (hR : R ≤ R') (hP : nP ≤ nP')
    (hJ : J ≤ J') : sr2lakptCTime sr2lakhpX R nP J lay ≤ sr2lakptCTime sr2lakhpX R' nP' J' lay := by
  have h1 := sr2lakhp_HTH_mono R R' nP nP' J J' lay hR hP hJ
  have h2 := sr2lakhp_TP_mono R R' nP nP' J J' lay hR hP hJ
  unfold sr2lakptCTime
  simp only [sr2lakhpX, sr2lakptHX]
  omega

/-- **Reduction of `Sr2lake9PtB`** to the two analytic inputs: the time at the caps is a cost, and cells + word at the
caps are polynomial. -/
theorem sr2lakhp_ptb_of {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ}
    (hT : Sr2lake2Cost S L n fun η N es => sr2lakptCTime sr2lakhpX (sr2lake8XR S η N es)
      (sr2lake8XP S η N es) (sr2lake8XJ S η N es) (sr2lakLay L n η N es))
    (hS : ∀ η : ℚ, 0 < η → η ≤ sr2lakEmax L → ∃ Cp : ℕ → ℕ, Sr2lakrvPB Cp ∧
      ∀ (N : ℕ) (es : List ℕ) (numR numJ nP : ℕ), 1 ≤ N → S.dom (es.map (srExchRate N)) →
        numR ≤ sr2lake8XR S η N es → numJ ≤ sr2lake8XJ S η N es → nP ≤ sr2lake8XP S η N es →
        sr2lakptCCells sr2lakhpX numR nP numJ (sr2lakLay L n η N es) +
          sr2lakptCWord sr2lakhpX numR nP numJ (sr2lakLay L n η N es) ≤ Cp N) :
    Sr2lake9PtB S L n sr2lakhpX :=
  ⟨⟨_, hT, fun η N es R J P _ _ _ _ hR hJ hP =>
    sr2lakhp_CTime_mono R _ P _ J _ _ hR hP hJ⟩, hS⟩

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
# Affine `hPts`: polynomial class over `(N, es, numR, numJ, nP)` (`ModSr2LayAffineKindRamFrPtsHP1`)

Prefix `sr2lakhp`. `sr2lakhpP S L n η f`: `f N es R J P ≤ A (N+1)^e` on the good parameters (`1 ≤ N`, `dom`, counts at
the caps). Closure lemmas and the tactic `hpt`.
-/

namespace APSPResearch.Modular.SharedRows

/-- The good parameters at `η`. -/
def sr2lakhpOk (S : Sr2NodeSpec) (η : ℚ) (N : ℕ) (es : List ℕ) (R J P : ℕ) : Prop :=
  1 ≤ N ∧ S.dom (es.map (srExchRate N)) ∧ R ≤ sr2lake8XR S η N es ∧ J ≤ sr2lake8XJ S η N es ∧
    P ≤ sr2lake8XP S η N es

def sr2lakhpP (S : Sr2NodeSpec) (η : ℚ) (f : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∃ A e : ℕ, ∀ N es R J P, sr2lakhpOk S η N es R J P → f N es R J P ≤ A * (N + 1) ^ e

variable {S : Sr2NodeSpec} {η : ℚ}

theorem sr2lakhpP_add {f g : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ} (hf : sr2lakhpP S η f) (hg : sr2lakhpP S η g) :
    sr2lakhpP S η fun N es R J P => f N es R J P + g N es R J P := by
  obtain ⟨A, e, hf⟩ := hf
  obtain ⟨B, d, hg⟩ := hg
  refine ⟨A + B, max e d, fun N es R J P hk => ?_⟩
  have h1 : (N + 1) ^ e ≤ (N + 1) ^ max e d := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : (N + 1) ^ d ≤ (N + 1) ^ max e d := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have := hf N es R J P hk
  have := hg N es R J P hk
  nlinarith

theorem sr2lakhpP_mul {f g : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ} (hf : sr2lakhpP S η f) (hg : sr2lakhpP S η g) :
    sr2lakhpP S η fun N es R J P => f N es R J P * g N es R J P := by
  obtain ⟨A, e, hf⟩ := hf
  obtain ⟨B, d, hg⟩ := hg
  refine ⟨A * B, e + d, fun N es R J P hk => ?_⟩
  calc _ ≤ (A * (N + 1) ^ e) * (B * (N + 1) ^ d) := Nat.mul_le_mul (hf _ _ _ _ _ hk) (hg _ _ _ _ _ hk)
    _ = _ := by ring

theorem sr2lakhpP_const (c : ℕ) : sr2lakhpP S η fun _ _ _ _ _ => c := ⟨c, 0, fun _ _ _ _ _ _ => by simp⟩

theorem sr2lakhpP_N : sr2lakhpP S η fun N _ _ _ _ => N := ⟨1, 1, fun N _ _ _ _ _ => by simp⟩

theorem sr2lakhpP_mono {f g : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ} (h : sr2lakhpP S η g)
    (hfg : ∀ N es R J P, sr2lakhpOk S η N es R J P → f N es R J P ≤ g N es R J P) : sr2lakhpP S η f := by
  obtain ⟨A, e, h⟩ := h
  exact ⟨A, e, fun N es R J P hk => (hfg _ _ _ _ _ hk).trans (h _ _ _ _ _ hk)⟩

theorem sr2lakhpP_pow {f : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ} (hf : sr2lakhpP S η f) (k : ℕ) :
    sr2lakhpP S η fun N es R J P => f N es R J P ^ k := by
  induction k with
  | zero => simpa using sr2lakhpP_const (S := S) (η := η) 1
  | succ k ih => simpa [pow_succ] using sr2lakhpP_mul ih hf

theorem sr2lakhpP_cst (c : ℕ) {f : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ} (h : ∀ N es R J P, f N es R J P = c) :
    sr2lakhpP S η f := by
  have : f = fun _ _ _ _ _ => c := by funext N es R J P; exact h _ _ _ _ _
  rw [this]; exact sr2lakhpP_const c

/-- Close a goal `sr2lakhpP S η fun N es R J P => e` built from `+ *` and atoms in the context. -/
macro "hpt" : tactic =>
  `(tactic| repeat (first | with_reducible exact sr2lakhpP_N | with_reducible apply sr2lakhpP_const |
    with_reducible assumption | with_reducible apply sr2lakhpP_add | with_reducible apply sr2lakhpP_mul))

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
# Affine `hPts`: layout atoms (`ModSr2LayAffineKindRamFrPtsHP2`)

Prefix `sr2lakhp`. Polynomial-class atoms (in `N`) of the affine layout `sr2lakLay L n η N es` on the good parameters
`sr2lakhpOk`: counts, `nB`, per-type totals, `dX`, `dZ`, `labS`, `labT`, `17^dX`, `17^dZ`, and the exponential closure
(`2^(c nB)`, `17^(c nB)` are polynomial since `nB ≤ 2 log₂ N + 2 + nb`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Atoms

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (n : ℕ) (hbw : 1 ≤ sr2lakBw L n)
  (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L)

include hk hL hset hF hη hηm in
/-- Each count is at most `4 N^3`. -/
theorem sr2lakhp_cnt {N : ℕ} {es : List ℕ} {R J P : ℕ} (h : sr2lakhpOk S η N es R J P) :
    R ≤ 4 * N ^ 3 ∧ J ≤ 4 * N ^ 3 ∧ P ≤ 4 * N ^ 3 := by
  obtain ⟨hN, hdom, hR, hJ, hP⟩ := h
  have hcnt := sr2lakec_counts hk hL hset hη hηm hN hdom (le_refl (sr2lake8XR S η N es))
    (le_refl (sr2lake8XJ S η N es)) (le_refl (sr2lake8XP S η N es))
  have hc : sr2lake8XR S η N es * sr2lake8XP S η N es + sr2lake8XR S η N es * sr2lake8XJ S η N es +
      sr2lake8XP S η N es + sr2lake8XR S η N es ≤ 4 * N ^ 3 := by
    refine sr2lakecc_nat_pow (by norm_num) (by norm_num) hN ?_ hcnt
    obtain ⟨parent, t, -, hinv⟩ := hset _ hdom
    have h3 := hF _ hdom
    have hd := hinv.d_pos
    have hσ := sr2LSlack_pos
    push_cast
    linarith
  have hR1 : 1 ≤ sr2lake8XR S η N es := Nat.one_le_two_pow
  have hP1 : sr2lake8XP S η N es ≤ 4 * N ^ 3 := by nlinarith [Nat.zero_le (sr2lake8XR S η N es * sr2lake8XJ S η N es)]
  have hRR : sr2lake8XR S η N es ≤ 4 * N ^ 3 := by nlinarith [Nat.zero_le (sr2lake8XR S η N es * sr2lake8XJ S η N es)]
  have hJJ : sr2lake8XJ S η N es ≤ 4 * N ^ 3 := by
    have : sr2lake8XJ S η N es ≤ sr2lake8XR S η N es * sr2lake8XJ S η N es := Nat.le_mul_of_pos_left _ hR1
    omega
  exact ⟨hR.trans hRR, hJ.trans hJJ, hP.trans hP1⟩

end Atoms

/-- `2^(c (2 log₂ N + 2 + nb)) ≤ 2^(c(2 + nb)) N^(2c)`. -/
theorem sr2lakhp_pow_log (b c nb N : ℕ) (hb : 2 ≤ b) (hbN : b ≤ 32) {m : ℕ} (hm : m ≤ c * (2 * Nat.log2 N + 2 + nb))
    (hN : 1 ≤ N) : b ^ m ≤ b ^ (c * (2 + nb)) * N ^ (5 * (2 * c)) := by
  have h1 : b ^ Nat.log2 N ≤ N ^ 5 := by
    have h2 : 2 ^ Nat.log2 N ≤ N := Nat.log2_self_le (by omega)
    calc b ^ Nat.log2 N ≤ 32 ^ Nat.log2 N := Nat.pow_le_pow_left hbN _
      _ = (2 ^ Nat.log2 N) ^ 5 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ N ^ 5 := Nat.pow_le_pow_left h2 _
  calc b ^ m ≤ b ^ (c * (2 * Nat.log2 N + 2 + nb)) := Nat.pow_le_pow_right (by omega) hm
    _ = b ^ (c * (2 + nb)) * (b ^ Nat.log2 N) ^ (2 * c) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ b ^ (c * (2 + nb)) * (N ^ 5) ^ (2 * c) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
    _ = _ := by rw [← pow_mul]

section Atoms2

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (n : ℕ) (hbw : 1 ≤ sr2lakBw L n)
  (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L)

include hk hL hset hF hη hηm in
theorem sr2lakhp_aR : sr2lakhpP S η fun _ _ R _ _ => R := by
  refine sr2lakhpP_mono (g := fun N _ _ _ _ => 4 * N ^ 3) ?_ ?_
  · exact sr2lakhpP_mul (sr2lakhpP_const 4) (sr2lakhpP_pow sr2lakhpP_N 3)
  · intro N es R J P h; exact (sr2lakhp_cnt hk hL hset hF hη hηm h).1

include hk hL hset hF hη hηm in
theorem sr2lakhp_aJ : sr2lakhpP S η fun _ _ _ J _ => J := by
  refine sr2lakhpP_mono (g := fun N _ _ _ _ => 4 * N ^ 3) ?_ ?_
  · exact sr2lakhpP_mul (sr2lakhpP_const 4) (sr2lakhpP_pow sr2lakhpP_N 3)
  · intro N es R J P h; exact (sr2lakhp_cnt hk hL hset hF hη hηm h).2.1

include hk hL hset hF hη hηm in
theorem sr2lakhp_aP : sr2lakhpP S η fun _ _ _ _ P => P := by
  refine sr2lakhpP_mono (g := fun N _ _ _ _ => 4 * N ^ 3) ?_ ?_
  · exact sr2lakhpP_mul (sr2lakhpP_const 4) (sr2lakhpP_pow sr2lakhpP_N 3)
  · intro N es R J P h; exact (sr2lakhp_cnt hk hL hset hF hη hηm h).2.2

include hk hL hbw hη hηm in
/-- `nB ≤ 2 log₂ N + 2 + nb` on the good parameters. -/
theorem sr2lakhp_nB_le {N : ℕ} {es : List ℕ} {R J P : ℕ} (h : sr2lakhpOk S η N es R J P) :
    (sr2lakLay L n η N es).nB ≤ 2 * Nat.log2 N + 2 + L.nb :=
  sr2lakzw_nB_log hk hL n η N es hbw hη hηm h.2.1

include hk hL hbw hη hηm in
theorem sr2lakhp_aNB : sr2lakhpP S η fun N es _ _ _ => (sr2lakLay L n η N es).nB := by
  refine sr2lakhpP_mono (g := fun N _ _ _ _ => (2 + L.nb) * (N + 1)) ?_ ?_
  · exact sr2lakhpP_mul (sr2lakhpP_const _) (sr2lakhpP_add sr2lakhpP_N (sr2lakhpP_const 1))
  · intro N es R J P h
    have := sr2lakhp_nB_le hk hL n hbw hη hηm h
    have h2 : 2 ^ Nat.log2 N ≤ N := Nat.log2_self_le (by have := h.1; omega)
    have h3 : Nat.log2 N < 2 ^ Nat.log2 N := Nat.lt_two_pow_self
    nlinarith

include hk hL hbw hη hηm in
/-- A quantity `≤ c nB` has a polynomial `2^`, `17^`. -/
theorem sr2lakhp_a2pow (f : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ) (c : ℕ)
    (hf : ∀ N es R J P, sr2lakhpOk S η N es R J P → f N es R J P ≤ c * (sr2lakLay L n η N es).nB) :
    sr2lakhpP S η fun N es R J P => 2 ^ f N es R J P := by
  refine ⟨2 ^ (c * (2 + L.nb)), 5 * (2 * c), fun N es R J P h => ?_⟩
  have := sr2lakhp_pow_log 2 c L.nb N (le_refl _) (by norm_num) (m := f N es R J P)
    ((hf N es R J P h).trans (by
      have := sr2lakhp_nB_le hk hL n hbw hη hηm h
      exact Nat.mul_le_mul_left _ this)) h.1
  exact this.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

include hk hL hbw hη hηm in
theorem sr2lakhp_a17pow (f : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ) (c : ℕ)
    (hf : ∀ N es R J P, sr2lakhpOk S η N es R J P → f N es R J P ≤ c * (sr2lakLay L n η N es).nB) :
    sr2lakhpP S η fun N es R J P => 17 ^ f N es R J P := by
  refine ⟨17 ^ (c * (2 + L.nb)), 5 * (2 * c), fun N es R J P h => ?_⟩
  have := sr2lakhp_pow_log 17 c L.nb N (by norm_num) (by norm_num) (m := f N es R J P)
    ((hf N es R J P h).trans (by
      have := sr2lakhp_nB_le hk hL n hbw hη hηm h
      exact Nat.mul_le_mul_left _ this)) h.1
  exact this.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

include hk hL hbw hη hηm in
/-- Per-type totals are `≤ c nB`, hence polynomial (`c` is the sum over the types). -/
theorem sr2lakhp_tot_le (f : Sr2lakTy → ℕ) (N : ℕ) (es : List ℕ) :
    (sr2lakLay L n η N es).tot f ≤ (∑ j : Fin L.nb, f (sr2lakTy L n j)) * (sr2lakLay L n η N es).nB :=
  sr2lakzw_tot_le L n η N es f fun j =>
    Finset.single_le_sum (f := fun j : Fin L.nb => f (sr2lakTy L n j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)

include hk hL hbw hη hηm in
theorem sr2lakhp_aTot (f : Sr2lakTy → ℕ) :
    sr2lakhpP S η fun N es _ _ _ => (sr2lakLay L n η N es).tot f := by
  refine sr2lakhpP_mono (g := fun N es R J P => (∑ j : Fin L.nb, f (sr2lakTy L n j)) *
    (sr2lakLay L n η N es).nB) ?_ ?_
  · exact sr2lakhpP_mul (sr2lakhpP_const _) (sr2lakhp_aNB hk hL n hbw hη hηm)
  · intro N es R J P _; exact sr2lakhp_tot_le hk hL n hbw hη hηm f N es

include hk hL hbw hη hηm in
theorem sr2lakhp_aDX : sr2lakhpP S η fun N es _ _ _ => (sr2lakLay L n η N es).dX := by
  refine sr2lakhpP_mono (g := fun N es R J P => sr2lakzwWc L n * (sr2lakLay L n η N es).nB) ?_ ?_
  · exact sr2lakhpP_mul (sr2lakhpP_const _) (sr2lakhp_aNB hk hL n hbw hη hηm)
  · intro N es R J P _
    have hge := sr2lakzw_Wc_ge (L := L) n
    exact sr2lakzw_blk_le L n η N es (sr2lakDXk L n) fun j => by have := hge j; omega

include hk hL hbw hη hηm in
theorem sr2lakhp_aDZ : sr2lakhpP S η fun N es _ _ _ => (sr2lakLay L n η N es).dZ := by
  refine sr2lakhpP_mono (g := fun N es R J P => sr2lakzwWc L n * (sr2lakLay L n η N es).nB) ?_ ?_
  · exact sr2lakhpP_mul (sr2lakhpP_const _) (sr2lakhp_aNB hk hL n hbw hη hηm)
  · intro N es R J P _
    have hge := sr2lakzw_Wc_ge (L := L) n
    exact sr2lakzw_blk_le L n η N es (sr2lakDZk L n) fun j => by have := hge j; omega

end Atoms2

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
# Affine `hPts`: block products and derived layout atoms (`ModSr2LayAffineKindRamFrPtsHP3`)

Prefix `sr2lakhp`. Per-type bounds along the blocks, products over blocks (`c^nB` is polynomial), and the atoms
`ND`, `Rad`, `DKW`, `RKr`-type quantities.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- `b^m ≤ b^(c(2+nb)) N^(k 2c)` for `b < 2^k`, `m ≤ c (2 log₂ N + 2 + nb)`. -/
theorem sr2lakhp_pow_log' (b k c nb N : ℕ) (hb1 : 1 ≤ b) (hbk : b ≤ 2 ^ k) {m : ℕ}
    (hm : m ≤ c * (2 * Nat.log2 N + 2 + nb)) (hN : 1 ≤ N) :
    b ^ m ≤ b ^ (c * (2 + nb)) * N ^ (k * (2 * c)) := by
  have h1 : b ^ Nat.log2 N ≤ N ^ k := by
    have h2 : 2 ^ Nat.log2 N ≤ N := Nat.log2_self_le (by omega)
    calc b ^ Nat.log2 N ≤ (2 ^ k) ^ Nat.log2 N := Nat.pow_le_pow_left hbk _
      _ = (2 ^ Nat.log2 N) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ N ^ k := Nat.pow_le_pow_left h2 _
  have hb := hb1
  calc b ^ m ≤ b ^ (c * (2 * Nat.log2 N + 2 + nb)) := Nat.pow_le_pow_right hb hm
    _ = b ^ (c * (2 + nb)) * (b ^ Nat.log2 N) ^ (2 * c) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ b ^ (c * (2 + nb)) * (N ^ k) ^ (2 * c) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
    _ = _ := by rw [← pow_mul]

section Blocks

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) (hbw : 1 ≤ sr2lakBw L n) {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L)

/-- Every block type is one of the `L.nb` types: per-type bounds hold on all blocks. -/
theorem sr2lakhp_ty_le (f : Sr2lakTy → ℕ) (N : ℕ) (es : List ℕ) {β : ℕ}
    (hβ : β < (sr2lakLay L n η N es).nB) :
    f ((sr2lakLay L n η N es).ty β) ≤ ∑ j : Fin L.nb, f (sr2lakTy L n j) := by
  obtain ⟨h, hty⟩ := sr2lakzm_ty_eq n η N es hβ
  rw [hty]
  exact Finset.single_le_sum (f := fun j : Fin L.nb => f (sr2lakTy L n j)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ _)

include hk hL hbw hη hηm in
/-- A product over the blocks of per-type factors is polynomial. -/
theorem sr2lakhp_aProd (g : Sr2lakTy → ℕ) :
    sr2lakhpP S η fun N es _ _ _ =>
      ∏ β ∈ range (sr2lakLay L n η N es).nB, g ((sr2lakLay L n η N es).ty β) := by
  set c := ∑ j : Fin L.nb, g (sr2lakTy L n j) with hc
  refine ⟨(c + 1) ^ (1 * (2 + L.nb)), (c + 1) * (2 * 1), ?_⟩
  intro N es R J P h
  have h1 : ∏ β ∈ range (sr2lakLay L n η N es).nB, g ((sr2lakLay L n η N es).ty β) ≤
      (c + 1) ^ (sr2lakLay L n η N es).nB := by
    calc _ ≤ c ^ (range (sr2lakLay L n η N es).nB).card :=
          Finset.prod_le_pow_card _ _ _ fun β hβ => sr2lakhp_ty_le n g N es (Finset.mem_range.1 hβ)
      _ ≤ (c + 1) ^ (sr2lakLay L n η N es).nB := by
          rw [Finset.card_range]; exact Nat.pow_le_pow_left (Nat.le_succ _) _
  have h2 := sr2lakhp_pow_log' (c + 1) (c + 1) 1 L.nb N (by omega)
    Nat.lt_two_pow_self.le (m := (sr2lakLay L n η N es).nB)
    (by have := sr2lakhp_nB_le hk hL n hbw hη hηm h; omega) h.1
  exact h1.trans (h2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))

include hk hL hbw hη hηm in
theorem sr2lakhp_a2tot (g : Sr2lakTy → ℕ) :
    sr2lakhpP S η fun N es _ _ _ => 2 ^ (sr2lakLay L n η N es).tot g :=
  sr2lakhp_a2pow hk hL n hbw hη hηm (fun N es _ _ _ => (sr2lakLay L n η N es).tot g)
    (∑ j : Fin L.nb, g (sr2lakTy L n j)) fun N es _ _ _ _ => sr2lakhp_tot_le hk hL n hbw hη hηm g N es

include hk hL hbw hη hηm in
theorem sr2lakhp_a17tot (g : Sr2lakTy → ℕ) :
    sr2lakhpP S η fun N es _ _ _ => 17 ^ (sr2lakLay L n η N es).tot g :=
  sr2lakhp_a17pow hk hL n hbw hη hηm (fun N es _ _ _ => (sr2lakLay L n η N es).tot g)
    (∑ j : Fin L.nb, g (sr2lakTy L n j)) fun N es _ _ _ _ => sr2lakhp_tot_le hk hL n hbw hη hηm g N es

include hk hL hbw hη hηm in
theorem sr2lakhp_aLabS : sr2lakhpP S η fun N es _ _ _ => (sr2lakLay L n η N es).labS := by
  have h1 := sr2lakhp_a2tot hk hL n hbw hη hηm (S := S) (η := η) (·.ap)
  have h2 := sr2lakhp_a17tot hk hL n hbw hη hηm (S := S) (η := η) (·.sp)
  have h3 := sr2lakhp_a2tot hk hL n hbw hη hηm (S := S) (η := η) (·.rl)
  unfold Sr2lakLay.labS Sr2lakLay.AP Sr2lakLay.SP Sr2lakLay.RL
  hpt

include hk hL hbw hη hηm in
theorem sr2lakhp_aLabT : sr2lakhpP S η fun N es _ _ _ => (sr2lakLay L n η N es).labT := by
  have h1 := sr2lakhp_a2tot hk hL n hbw hη hηm (S := S) (η := η) (·.tp)
  have h3 := sr2lakhp_a2tot hk hL n hbw hη hηm (S := S) (η := η) (·.rt)
  unfold Sr2lakLay.labT Sr2lakLay.TP Sr2lakLay.RT
  hpt

include hk hL hbw hη hηm in
theorem sr2lakhp_a17dX : sr2lakhpP S η fun N es _ _ _ => 17 ^ (sr2lakLay L n η N es).dX :=
  sr2lakhp_a17pow hk hL n hbw hη hηm (fun N es _ _ _ => (sr2lakLay L n η N es).dX) (sr2lakzwWc L n)
    fun N es _ _ _ _ => by
      have hge := sr2lakzw_Wc_ge (L := L) n
      exact sr2lakzw_blk_le L n η N es (sr2lakDXk L n) fun j => by have := hge j; omega

include hk hL hbw hη hηm in
theorem sr2lakhp_a17dZ : sr2lakhpP S η fun N es _ _ _ => 17 ^ (sr2lakLay L n η N es).dZ :=
  sr2lakhp_a17pow hk hL n hbw hη hηm (fun N es _ _ _ => (sr2lakLay L n η N es).dZ) (sr2lakzwWc L n)
    fun N es _ _ _ _ => by
      have hge := sr2lakzw_Wc_ge (L := L) n
      exact sr2lakzw_blk_le L n η N es (sr2lakDZk L n) fun j => by have := hge j; omega

end Blocks

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Affine `hPts`: derived layout atoms (`ModSr2LayAffineKindRamFrPtsHP4`)

Prefix `sr2lakhp`. Type-only constants (by `rfl`), `ND`, `Rad`, `P3K`, `KbCapT` as polynomial-class atoms.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Derived

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) (hbw : 1 ≤ sr2lakBw L n) {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L)

/-- A quantity depending only on the type table is constant. -/
theorem sr2lakhp_cstTy (f : Sr2lakLay → ℕ)
    (h : ∀ N es, f (sr2lakLay L n η N es) = f (sr2lakLay L n η 0 [])) :
    sr2lakhpP S η fun N es _ _ _ => f (sr2lakLay L n η N es) :=
  sr2lakhpP_cst _ fun N es _ _ _ => h N es

include hk hL hbw hη hηm in
theorem sr2lakhp_aND : sr2lakhpP S η fun N es _ _ _ => sr2lagND (sr2lakLay L n η N es) := by
  have aMF := sr2lakhp_aTot hk hL n hbw hη hηm (S := S) (η := η) (·.nF)
  have aRHO := sr2lakhp_aTot hk hL n hbw hη hηm (S := S) (η := η) (·.rho)
  have aAP := sr2lakhp_aTot hk hL n hbw hη hηm (S := S) (η := η) (·.ap)
  have aSP := sr2lakhp_aTot hk hL n hbw hη hηm (S := S) (η := η) (·.sp)
  have aRL := sr2lakhp_aTot hk hL n hbw hη hηm (S := S) (η := η) (·.rl)
  have aTP := sr2lakhp_aTot hk hL n hbw hη hηm (S := S) (η := η) (·.tp)
  have aRT := sr2lakhp_aTot hk hL n hbw hη hηm (S := S) (η := η) (·.rt)
  have aFF := sr2lakhp_aTot hk hL n hbw hη hηm (S := S) (η := η) (fun τ => 1 + τ.nF)
  have aOF := sr2lakhp_aTot hk hL n hbw hη hηm (S := S) (η := η)
    (fun τ => 2 ^ (τ.ap + τ.tp) * (1 + τ.nO))
  have aDX := sr2lakhp_aDX hk hL n hbw hη hηm (S := S) (η := η)
  have aDZ := sr2lakhp_aDZ hk hL n hbw hη hηm (S := S) (η := η)
  have aLS := sr2lakhp_aLabS hk hL n hbw hη hηm (S := S) (η := η)
  refine sr2lakhpP_mono (g := fun N es R J P =>
    ((sr2lakLay L n η N es).tot (·.nF) * (sr2lakLay L n η N es).dX +
      (sr2lakLay L n η N es).tot (·.rho) *
        ((sr2lakLay L n η N es).dX + (sr2lakLay L n η N es).dZ +
          ((sr2lakLay L n η N es).tot (·.ap) + (sr2lakLay L n η N es).tot (·.sp) +
            (sr2lakLay L n η N es).tot (·.rl)) +
          ((sr2lakLay L n η N es).tot (·.tp) + (sr2lakLay L n η N es).tot (·.rt))) +
      (sr2lakLay L n η N es).tot (·.sp) * (sr2lakLay L n η N es).dX) +
      (sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).tot (fun τ => 1 + τ.nF) +
      (sr2lakLay L n η N es).tot (fun τ => 2 ^ (τ.ap + τ.tp) * (1 + τ.nO))) ?_ ?_
  · hpt
  · intro N es R J P _
    exact le_of_eq rfl
end Derived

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
# Affine `hPts`: the atom bundle (`ModSr2LayAffineKindRamFrPtsHP5`)

Prefix `sr2lakhp`. `Sr2lakhpAt S L n η`: all basic layout quantities of `sr2lakLay L n η N es` are in the
polynomial class `sr2lakhpP`. `sr2lakhp_atoms` proves it (for `1 ≤ Bw`, `0 < η ≤ Emax`, `Sr2StepFBound`, ...).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The basic atoms. -/
structure Sr2lakhpAt (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ) : Prop where
  R : sr2lakhpP S η fun _ _ R _ _ => R
  J : sr2lakhpP S η fun _ _ _ J _ => J
  P : sr2lakhpP S η fun _ _ _ _ P => P
  nB : sr2lakhpP S η fun N es _ _ _ => (sr2lakLay L n η N es).nB
  dX : sr2lakhpP S η fun N es _ _ _ => (sr2lakLay L n η N es).dX
  dZ : sr2lakhpP S η fun N es _ _ _ => (sr2lakLay L n η N es).dZ
  mF : sr2lakhpP S η fun N es _ _ _ => (sr2lakLay L n η N es).mF
  mO : sr2lakhpP S η fun N es _ _ _ => (sr2lakLay L n η N es).mO
  RHO : sr2lakhpP S η fun N es _ _ _ => (sr2lakLay L n η N es).RHO
  AP : sr2lakhpP S η fun N es _ _ _ => (sr2lakLay L n η N es).AP
  SP : sr2lakhpP S η fun N es _ _ _ => (sr2lakLay L n η N es).SP
  RL : sr2lakhpP S η fun N es _ _ _ => (sr2lakLay L n η N es).RL
  TP : sr2lakhpP S η fun N es _ _ _ => (sr2lakLay L n η N es).TP
  RT : sr2lakhpP S η fun N es _ _ _ => (sr2lakLay L n η N es).RT
  JT : sr2lakhpP S η fun N es _ _ _ => (sr2lakLay L n η N es).JT
  US : sr2lakhpP S η fun N es _ _ _ => (sr2lakLay L n η N es).US
  OS : sr2lakhpP S η fun N es _ _ _ => (sr2lakLay L n η N es).OS
  FS : sr2lakhpP S η fun N es _ _ _ => (sr2lakLay L n η N es).FS
  UT : sr2lakhpP S η fun N es _ _ _ => (sr2lakLay L n η N es).UT
  OT : sr2lakhpP S η fun N es _ _ _ => (sr2lakLay L n η N es).OT
  FT : sr2lakhpP S η fun N es _ _ _ => (sr2lakLay L n η N es).FT
  p2US : sr2lakhpP S η fun N es _ _ _ => 2 ^ (sr2lakLay L n η N es).US
  p2OS : sr2lakhpP S η fun N es _ _ _ => 2 ^ (sr2lakLay L n η N es).OS
  p2FS : sr2lakhpP S η fun N es _ _ _ => 2 ^ (sr2lakLay L n η N es).FS
  p2UT : sr2lakhpP S η fun N es _ _ _ => 2 ^ (sr2lakLay L n η N es).UT
  p2OT : sr2lakhpP S η fun N es _ _ _ => 2 ^ (sr2lakLay L n η N es).OT
  p2FT : sr2lakhpP S η fun N es _ _ _ => 2 ^ (sr2lakLay L n η N es).FT
  p2RL : sr2lakhpP S η fun N es _ _ _ => 2 ^ (sr2lakLay L n η N es).RL
  p2mF : sr2lakhpP S η fun N es _ _ _ => 2 ^ (17 * (sr2lakLay L n η N es).mF)
  p2mO : sr2lakhpP S η fun N es _ _ _ => 2 ^ (17 * (sr2lakLay L n η N es).mO)
  p17dX : sr2lakhpP S η fun N es _ _ _ => 17 ^ (sr2lakLay L n η N es).dX
  p17dZ : sr2lakhpP S η fun N es _ _ _ => 17 ^ (sr2lakLay L n η N es).dZ
  p17SP : sr2lakhpP S η fun N es _ _ _ => 17 ^ (sr2lakLay L n η N es).SP
  labS : sr2lakhpP S η fun N es _ _ _ => (sr2lakLay L n η N es).labS
  labT : sr2lakhpP S η fun N es _ _ _ => (sr2lakLay L n η N es).labT
  ND : sr2lakhpP S η fun N es _ _ _ => sr2lagND (sr2lakLay L n η N es)

theorem sr2lakhp_atoms {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (n : ℕ) (hbw : 1 ≤ sr2lakBw L n) {η : ℚ}
    (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) : Sr2lakhpAt S L n η where
  R := sr2lakhp_aR hk hL hset hF hη hηm
  J := sr2lakhp_aJ hk hL hset hF hη hηm
  P := sr2lakhp_aP hk hL hset hF hη hηm
  nB := sr2lakhp_aNB hk hL n hbw hη hηm
  dX := sr2lakhp_aDX hk hL n hbw hη hηm
  dZ := sr2lakhp_aDZ hk hL n hbw hη hηm
  mF := sr2lakhp_aTot hk hL n hbw hη hηm (·.nF)
  mO := sr2lakhp_aTot hk hL n hbw hη hηm (·.nO)
  RHO := sr2lakhp_aTot hk hL n hbw hη hηm (·.rho)
  AP := sr2lakhp_aTot hk hL n hbw hη hηm (·.ap)
  SP := sr2lakhp_aTot hk hL n hbw hη hηm (·.sp)
  RL := sr2lakhp_aTot hk hL n hbw hη hηm (·.rl)
  TP := sr2lakhp_aTot hk hL n hbw hη hηm (·.tp)
  RT := sr2lakhp_aTot hk hL n hbw hη hηm (·.rt)
  JT := sr2lakhp_aTot hk hL n hbw hη hηm (·.nJ)
  US := sr2lakhp_aTot hk hL n hbw hη hηm (·.uS)
  OS := sr2lakhp_aTot hk hL n hbw hη hηm (·.oS)
  FS := sr2lakhp_aTot hk hL n hbw hη hηm (·.fS)
  UT := sr2lakhp_aTot hk hL n hbw hη hηm (·.uT)
  OT := sr2lakhp_aTot hk hL n hbw hη hηm (·.oT)
  FT := sr2lakhp_aTot hk hL n hbw hη hηm (·.fT)
  p2US := sr2lakhp_a2tot hk hL n hbw hη hηm (·.uS)
  p2OS := sr2lakhp_a2tot hk hL n hbw hη hηm (·.oS)
  p2FS := sr2lakhp_a2tot hk hL n hbw hη hηm (·.fS)
  p2UT := sr2lakhp_a2tot hk hL n hbw hη hηm (·.uT)
  p2OT := sr2lakhp_a2tot hk hL n hbw hη hηm (·.oT)
  p2FT := sr2lakhp_a2tot hk hL n hbw hη hηm (·.fT)
  p2RL := sr2lakhp_a2tot hk hL n hbw hη hηm (·.rl)
  p2mF := sr2lakhp_a2pow hk hL n hbw hη hηm (fun N es _ _ _ => 17 * (sr2lakLay L n η N es).mF)
    (17 * ∑ j : Fin L.nb, (sr2lakTy L n j).nF) fun N es _ _ _ _ => by
      have := sr2lakhp_tot_le hk hL n hbw hη hηm (·.nF) N es
      show 17 * (sr2lakLay L n η N es).tot (·.nF) ≤ _
      nlinarith
  p2mO := sr2lakhp_a2pow hk hL n hbw hη hηm (fun N es _ _ _ => 17 * (sr2lakLay L n η N es).mO)
    (17 * ∑ j : Fin L.nb, (sr2lakTy L n j).nO) fun N es _ _ _ _ => by
      have := sr2lakhp_tot_le hk hL n hbw hη hηm (·.nO) N es
      show 17 * (sr2lakLay L n η N es).tot (·.nO) ≤ _
      nlinarith
  p17dX := sr2lakhp_a17dX hk hL n hbw hη hηm
  p17dZ := sr2lakhp_a17dZ hk hL n hbw hη hηm
  p17SP := sr2lakhp_a17tot hk hL n hbw hη hηm (·.sp)
  labS := sr2lakhp_aLabS hk hL n hbw hη hηm
  labT := sr2lakhp_aLabT hk hL n hbw hη hηm
  ND := sr2lakhp_aND hk hL n hbw hη hηm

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
# Affine `hPts`: the second atom bundle (`ModSr2LayAffineKindRamFrPtsHP6`)

Prefix `sr2lakhp`. Type-only constants, `Rad`, `P3K`, `KbCapT`, `KbCap`, `DKW`, `RKr`, `NU`, `PMQ` in the polynomial class.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section At2

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) (hbw : 1 ≤ sr2lakBw L n) {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L)

include hk hL hbw hη hηm in
theorem sr2lakhp_aRad : sr2lakhpP S η fun N es _ _ _ => sr2lagRad (sr2lakLay L n η N es) := by
  refine sr2lakhpP_mono (g := fun _ _ _ _ _ => 272 * Nat.factorial (∑ j : Fin L.nb,
    ((sr2lakTy L n j).nF + (sr2lakTy L n j).nO))) (sr2lakhpP_const _) ?_
  intro N es R J P _
  unfold sr2lagRad
  refine Nat.mul_le_mul_left _ (Nat.factorial_le ?_)
  unfold Sr2lakLay.nmax
  refine sr2lakzw_foldr_max_le _ _ ?_
  intro x hx
  obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hx
  have hβ' : β < (sr2lakLay L n η N es).nB := List.mem_range.1 hβ
  have := sr2lakhp_ty_le (L := L) n (fun τ => τ.nF + τ.nO) N es (η := η) hβ'
  omega

include hk hL hbw hη hηm in
theorem sr2lakhp_aDKW : sr2lakhpP S η fun N es _ _ _ => sr2lagDKW (sr2lakLay L n η N es) :=
  sr2lakhpP_mono (sr2lakhp_aProd hk hL n hbw hη hηm sr2lakptHKW) fun N es R J P _ => by
    unfold sr2lagDKW sr2lagKW sr2lakptHKW
    exact le_of_eq (Finset.prod_congr rfl fun β _ => by split_ifs <;> rfl)

include hk hL hbw hη hηm in
theorem sr2lakhp_aNU (A : Sr2lakhpAt S L n η) :
    sr2lakhpP S η fun N es _ _ _ => 17 ^ sr2lagNU (lay := sr2lakLay L n η N es) := by
  have h := sr2lakhpP_mul A.p17dX A.p17SP
  refine sr2lakhpP_mono h fun N es R J P _ => ?_
  unfold sr2lagNU
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

include hk hL hbw hη hηm in
theorem sr2lakhp_aPMQ (A : Sr2lakhpAt S L n η) :
    sr2lakhpP S η fun N es _ _ _ => sr2lakptPMQ (sr2lakLay L n η N es) := by
  have h1 := A.p2RL
  have h2 := sr2lakhp_aNU hk hL n hbw hη hηm A
  have h3 := sr2lakhp_aDKW hk hL n hbw hη hηm
  unfold sr2lakptPMQ
  hpt

include hk hL hbw hη hηm in
theorem sr2lakhp_aP3K (A : Sr2lakhpAt S L n η) :
    sr2lakhpP S η fun N es _ _ _ => sr2lakptP3K (sr2lakLay L n η N es) := by
  have cFo : sr2lakhpP S η fun N es _ _ _ => sr2lakptFoK (sr2lakLay L n η N es) :=
    sr2lakhp_cstTy (f := fun lay => sr2lakptFoK lay) n (fun _ _ => rfl)
  have cP0 : sr2lakhpP S η fun N es _ _ _ => sr2lakptP0K (sr2lakLay L n η N es) :=
    sr2lakhp_cstTy (f := fun lay => sr2lakptP0K lay) n (fun _ _ => rfl)
  have cP1 : sr2lakhpP S η fun N es _ _ _ => sr2lakptP1TK (sr2lakLay L n η N es) :=
    sr2lakhp_cstTy (f := fun lay => sr2lakptP1TK lay) n (fun _ _ => rfl)
  have a1 := A.AP; have a2 := A.SP; have a3 := A.RL; have a4 := A.TP; have a5 := A.RT
  have a6 := A.dX; have a7 := A.dZ; have a8 := A.RHO
  unfold sr2lakptP3K sr2lakptP3dL Sr2lakLay.dIn
  hpt

theorem sr2lakhp_NOrb_le (lay : Sr2lakLay) (β : ℕ) : sr2lagNOrb lay β ≤ 131072 ^ (lay.ty β).nO := by
  unfold sr2lagNOrb
  classical
  refine (Finset.card_image_le).trans ?_
  simp [Finset.card_univ, Fintype.card_fun]

include hk hL hbw hη hηm in
theorem sr2lakhp_aRKr (A : Sr2lakhpAt S L n η) :
    sr2lakhpP S η fun N es _ _ _ => sr2lagRKr (sr2lakLay L n η N es) := by
  have h1 := sr2lakhp_a17tot hk hL n hbw hη hηm (S := S) (η := η) (·.rho)
  have h2 := sr2lakhp_aProd hk hL n hbw hη hηm (S := S) (η := η) (fun τ => 131072 ^ τ.nO)
  refine sr2lakhpP_mono (sr2lakhpP_mul h1 h2) fun N es R J P _ => ?_
  unfold sr2lagRKr
  refine Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)) ?_
  refine Finset.prod_le_prod' fun β _ => ?_
  split_ifs
  · exact sr2lakhp_NOrb_le _ β
  · exact Nat.one_le_pow _ _ (by norm_num)

include hk hL hbw hη hηm in
theorem sr2lakhp_aKbCapT (A : Sr2lakhpAt S L n η) :
    sr2lakhpP S η fun N es _ _ _ => sr2lakptKbCapT (sr2lakLay L n η N es) := by
  have cK : sr2lakhpP S η fun N es _ _ _ => sr2lakptKbK (sr2lakLay L n η N es) :=
    sr2lakhp_cstTy (f := fun lay => sr2lakptKbK lay) n (fun _ _ => rfl)
  have a1 := A.US; have a2 := A.OS; have a3 := A.FS; have a4 := A.AP; have a5 := A.RL
  have a6 := A.SP; have a7 := A.JT; have a8 := A.nB; have a9 := A.dX
  unfold sr2lakptKbCapT
  hpt

include hk hL hbw hη hηm in
theorem sr2lakhp_aKbCap (A : Sr2lakhpAt S L n η) :
    sr2lakhpP S η fun N es _ _ _ => sr2lakptKbCap (sr2lakLay L n η N es) := by
  have cK : sr2lakhpP S η fun N es _ _ _ => sr2lakptKbK (sr2lakLay L n η N es) :=
    sr2lakhp_cstTy (f := fun lay => sr2lakptKbK lay) n (fun _ _ => rfl)
  have a1 := A.US; have a2 := A.OS; have a3 := A.FS; have a4 := A.AP; have a5 := A.RL
  have a6 := A.SP; have a7 := A.JT; have a8 := A.nB; have a9 := A.dX
  have b1 := A.p2US; have b2 := A.p2OS; have b3 := A.p2FS; have b4 := A.p2RL
  have b5 := A.p17SP; have b6 := A.labS; have b7 := A.mF; have b8 := A.RHO
  have b9 := sr2lakhp_a2tot hk hL n hbw hη hηm (S := S) (η := η) (·.ap)
  have b10 := sr2lakhp_a17tot hk hL n hbw hη hηm (S := S) (η := η) (·.nJ)
  have b11 := sr2lakhp_a2tot hk hL n hbw hη hηm (S := S) (η := η) (·.oS)
  -- the block sum
  set C1 : ℕ := ∑ j : Fin L.nb, 2 ^ (sr2lakTy L n j).oS
  set C2 : ℕ := ∑ j : Fin L.nb, 2 ^ (sr2lakTy L n j).ap
  set C3 : ℕ := ∑ j : Fin L.nb, (sr2lakTy L n j).nJ
  set C4 : ℕ := ∑ j : Fin L.nb, 2 ^ (sr2lakTy L n j).oS * 2 ^ (sr2lakTy L n j).ap * 17 ^ (sr2lakTy L n j).nJ
  set C5 : ℕ := ∑ j : Fin L.nb, 17 ^ (sr2lakTy L n j).nJ
  have hsum : sr2lakhpP S η fun N es _ _ _ => ∑ β ∈ range (sr2lakLay L n η N es).nB,
      sr2lakptKbQ (sr2lakLay L n η N es) β := by
    refine sr2lakhpP_mono (g := fun N es R J P => (sr2lakLay L n η N es).nB *
      (2 ^ (sr2lakLay L n η N es).OS + C1 + 2 ^ (sr2lakLay L n η N es).AP + C2 + C3 +
        (sr2lakLay L n η N es).JT + 17 ^ (sr2lakLay L n η N es).JT * C5 + C4)) ?_ ?_
    · have b12 := sr2lakhp_a2tot hk hL n hbw hη hηm (S := S) (η := η) (·.oS)
      have b13 := sr2lakhp_a17tot hk hL n hbw hη hηm (S := S) (η := η) (·.nJ)
      have e1 : sr2lakhpP S η fun N es _ _ _ => 2 ^ (sr2lakLay L n η N es).OS := b12
      have e2 : sr2lakhpP S η fun N es _ _ _ => 2 ^ (sr2lakLay L n η N es).AP := b9
      have e3 : sr2lakhpP S η fun N es _ _ _ => 17 ^ (sr2lakLay L n η N es).JT := b13
      hpt
    · intro N es R J P _
      refine (Finset.sum_le_card_nsmul _ _ ((2 ^ (sr2lakLay L n η N es).OS + C1 + 2 ^ (sr2lakLay L n η N es).AP + C2 + C3 +
        (sr2lakLay L n η N es).JT + 17 ^ (sr2lakLay L n η N es).JT * C5 + C4)) fun β hβ => ?_).trans (by simp)
      have hβ' := Finset.mem_range.1 hβ
      have t1 : 2 ^ (sr2lakLay L n η N es).off (·.oS) β ≤ 2 ^ (sr2lakLay L n η N es).OS :=
        Nat.pow_le_pow_right (by norm_num) (sr2lakpt_off_mono _ _ hβ'.le)
      have t2 : 2 ^ (sr2lakLay L n η N es).off (·.ap) β ≤ 2 ^ (sr2lakLay L n η N es).AP :=
        Nat.pow_le_pow_right (by norm_num) (sr2lakpt_off_mono _ _ hβ'.le)
      have t3 := sr2lakhp_ty_le (L := L) n (fun τ => 2 ^ τ.oS) N es (η := η) hβ'
      have t4 := sr2lakhp_ty_le (L := L) n (fun τ => 2 ^ τ.ap) N es (η := η) hβ'
      have t5 := sr2lakhp_ty_le (L := L) n (fun τ => τ.nJ) N es (η := η) hβ'
      have t6 := sr2lakhp_ty_le (L := L) n (fun τ => 2 ^ τ.oS * 2 ^ τ.ap * 17 ^ τ.nJ) N es (η := η) hβ'
      have t7 := sr2lakhp_ty_le (L := L) n (fun τ => 17 ^ τ.nJ) N es (η := η) hβ'
      have t8 : (sr2lakLay L n η N es).off (·.nJ) β ≤ (sr2lakLay L n η N es).JT :=
        sr2lakpt_off_mono _ _ hβ'.le
      have t9 : 17 ^ ((sr2lakLay L n η N es).off (·.nJ) β + ((sr2lakLay L n η N es).ty β).nJ) ≤
          17 ^ (sr2lakLay L n η N es).JT * C5 := by
        rw [pow_add]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) t8) t7
      unfold sr2lakptKbQ
      skip
      omega
  unfold sr2lakptKbCap
  have c1 : sr2lakhpP S η fun N es _ _ _ => 2 ^ ((sr2lakLay L n η N es).US + (sr2lakLay L n η N es).OS +
      (sr2lakLay L n η N es).FS) := by
    refine sr2lakhpP_mono (sr2lakhpP_mul (sr2lakhpP_mul b1 b2) b3) fun N es R J P _ => ?_
    rw [pow_add, pow_add]
  have c2 : sr2lakhpP S η fun N es _ _ _ => sr2lagOffT (sr2lakLay L n η N es) := by
    have e1 := A.mF; have e2 := A.dX; have e3 := A.RHO; have e4 := A.dZ; have e5 := A.AP
    have e6 := A.SP; have e7 := A.RL; have e8 := A.TP; have e9 := A.RT
    unfold sr2lagOffT sr2lagOffP Sr2lakLay.dIn
    refine sr2lakhpP_mono (g := fun N es R J P => (sr2lakLay L n η N es).mF * (sr2lakLay L n η N es).dX +
      (sr2lakLay L n η N es).RHO * ((sr2lakLay L n η N es).dX + (sr2lakLay L n η N es).dZ +
        ((sr2lakLay L n η N es).AP + (sr2lakLay L n η N es).SP + (sr2lakLay L n η N es).RL) +
        ((sr2lakLay L n η N es).TP + (sr2lakLay L n η N es).RT))) ?_ fun N es R J P _ => le_of_eq rfl
    hpt
  have c3 : sr2lakhpP S η fun N es _ _ _ => 2 ^ (sr2lakLay L n η N es).RL * 17 ^ (sr2lakLay L n η N es).SP := by hpt
  hpt
end At2

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Affine `hPts`: `Xc`, `Xp`, `B`, `DP`, `WP` are polynomial (`ModSr2LayAffineKindRamFrPtsHP7`)

Prefix `sr2lakhp`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section At3

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) (hbw : 1 ≤ sr2lakBw L n) {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L)

include hk hL hbw hη hηm in
theorem sr2lakhp_aXc (A : Sr2lakhpAt S L n η) :
    sr2lakhpP S η fun N es _ _ _ => sr2lakptPTXc (sr2lakLay L n η N es) := by
  have cUK : sr2lakhpP S η fun N es _ _ _ => sr2lakptUK (sr2lakLay L n η N es) :=
    sr2lakhp_cstTy (f := fun lay => sr2lakptUK lay) n (fun _ _ => rfl)
  have cP0 : sr2lakhpP S η fun N es _ _ _ => sr2lakptP0K (sr2lakLay L n η N es) :=
    sr2lakhp_cstTy (f := fun lay => sr2lakptP0K lay) n (fun _ _ => rfl)
  have cP1 : sr2lakhpP S η fun N es _ _ _ => sr2lakptP1TK (sr2lakLay L n η N es) :=
    sr2lakhp_cstTy (f := fun lay => sr2lakptP1TK lay) n (fun _ _ => rfl)
  have cPM : sr2lakhpP S η fun N es _ _ _ => sr2lakptPMK (sr2lakLay L n η N es) :=
    sr2lakhp_cstTy (f := fun lay => sr2lakptPMK lay) n (fun _ _ => rfl)
  have h1 := sr2lakhp_aP3K hk hL n hbw hη hηm A
  have h2 := sr2lakhp_aKbCapT hk hL n hbw hη hηm A
  have h3 := sr2lakhp_aRad hk hL n hbw hη hηm (S := S) (η := η)
  have a1 := A.AP; have a2 := A.TP; have a3 := A.ND; have a4 := A.nB; have a5 := A.mO
  have a6 := A.mF; have a7 := A.US; have a8 := A.OS; have a9 := A.FS; have a10 := A.UT
  have a11 := A.OT; have a12 := A.FT
  unfold sr2lakptPTXc
  hpt


include hk hL hbw hη hηm in
theorem sr2lakhp_aB (A : Sr2lakhpAt S L n η) :
    sr2lakhpP S η fun N es R J P => sr2lakptPTB R P J (sr2lakLay L n η N es) := by
  have cUK : sr2lakhpP S η fun N es _ _ _ => sr2lakptUK (sr2lakLay L n η N es) :=
    sr2lakhp_cstTy (f := fun lay => sr2lakptUK lay) n (fun _ _ => rfl)
  have cPM : sr2lakhpP S η fun N es _ _ _ => sr2lakptPMK (sr2lakLay L n η N es) :=
    sr2lakhp_cstTy (f := fun lay => sr2lakptPMK lay) n (fun _ _ => rfl)
  have h1 := sr2lakhp_aXc hk hL n hbw hη hηm A
  have h2 := sr2lakhp_aP3K hk hL n hbw hη hηm A
  have h3 := sr2lakhp_aKbCap hk hL n hbw hη hηm A
  have h4 := sr2lakhp_aRad hk hL n hbw hη hηm (S := S) (η := η)
  have h5 := sr2lakhp_aRKr hk hL n hbw hη hηm A
  have h6 := sr2lakhp_aPMQ hk hL n hbw hη hηm A
  have a1 := A.ND; have a2 := A.nB; have a3 := A.mO; have a4 := A.mF; have a5 := A.labS
  have a6 := A.labT; have a7 := A.US; have a8 := A.OS; have a9 := A.FS; have a10 := A.UT
  have a11 := A.OT; have a12 := A.FT; have a13 := A.p2US; have a14 := A.p2UT; have a15 := A.p2mF
  have a16 := A.p2mO; have a17 := A.R; have a18 := A.J; have a19 := A.P; have a20 := A.p2OS
  have a21 := A.p2FS; have a22 := A.p2OT; have a23 := A.p2FT
  unfold sr2lakptPTB Sr2lakLay.srcW Sr2lakLay.tgtW
  hpt

end At3

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Affine `hPts`: scratch, word, cells and word of the core are polynomial (`ModSr2LayAffineKindRamFrPtsHP8`)

Prefix `sr2lakhp`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section At4

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) (hbw : 1 ≤ sr2lakBw L n) {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L)

include hk hL hbw hη hηm in
theorem sr2lakhp_aDP (A : Sr2lakhpAt S L n η) :
    sr2lakhpP S η fun N es R J P => sr2lakptPTDP R P J (sr2lakLay L n η N es) := by
  have h1 := sr2lakhp_aB hk hL n hbw hη hηm A
  have a1 := A.R; have a2 := A.P; have a3 := A.mF; have a4 := A.mO
  unfold sr2lakptPTDP sr2lakptPTTabs
  hpt

include hk hL hbw hη hηm in
theorem sr2lakhp_aWP (A : Sr2lakhpAt S L n η) :
    sr2lakhpP S η fun N es R J P => sr2lakptPTWP R P J (sr2lakLay L n η N es) := by
  have cUK : sr2lakhpP S η fun N es _ _ _ => sr2lakptUK (sr2lakLay L n η N es) :=
    sr2lakhp_cstTy (f := fun lay => sr2lakptUK lay) n (fun _ _ => rfl)
  have cP0 : sr2lakhpP S η fun N es _ _ _ => sr2lakptP0K (sr2lakLay L n η N es) :=
    sr2lakhp_cstTy (f := fun lay => sr2lakptP0K lay) n (fun _ _ => rfl)
  have cPM : sr2lakhpP S η fun N es _ _ _ => sr2lakptPMK (sr2lakLay L n η N es) :=
    sr2lakhp_cstTy (f := fun lay => sr2lakptPMK lay) n (fun _ _ => rfl)
  have cKy : sr2lakhpP S η fun N es _ _ _ => sr2lakptKyK (sr2lakLay L n η N es) :=
    sr2lakhp_cstTy (f := fun lay => sr2lakptKyK lay) n (fun _ _ => rfl)
  have cPK : sr2lakhpP S η fun N es _ _ _ => sr2lakptPKK (sr2lakLay L n η N es).nTy (sr2lakLay L n η N es).tys :=
    sr2lakhp_cstTy (f := fun lay => sr2lakptPKK lay.nTy lay.tys) n (fun _ _ => rfl)
  have h1 := sr2lakhp_aB hk hL n hbw hη hηm A
  have h2 := sr2lakhp_aP3K hk hL n hbw hη hηm A
  have h5 := sr2lakhp_aRKr hk hL n hbw hη hηm A
  have a1 := A.nB; have a2 := A.dX; have a3 := A.dZ; have a4 := A.mO; have a5 := A.mF
  have a6 := A.US; have a7 := A.OS; have a8 := A.FS; have a9 := A.UT; have a10 := A.OT
  have a11 := A.FT; have a12 := A.p2US; have a13 := A.p2OS; have a14 := A.p2FS; have a15 := A.p2UT
  have a16 := A.p2OT; have a17 := A.p2FT; have a18 := A.p2mF; have a19 := A.p2mO; have a20 := A.labS
  have a21 := A.labT; have a22 := A.RHO
  unfold sr2lakptPTWP sr2lakptKyW sr2lakptPCK sr2lakptPCRK sr2lakptPKW
  simp only
  hpt

include hk hL hbw hη hηm in
theorem sr2lakhp_aCells (A : Sr2lakhpAt S L n η) :
    sr2lakhpP S η fun N es R J P => sr2lakptCCells sr2lakhpX R P J (sr2lakLay L n η N es) := by
  have aD := sr2lakhp_aDP hk hL n hbw hη hηm A
  have a1 := A.nB; have a2 := A.dX; have a3 := A.dZ; have a4 := A.mO; have a5 := A.mF
  have a6 := A.p2mF; have a7 := A.p2mO; have a8 := A.RHO; have a9 := A.AP; have a10 := A.SP
  have a11 := A.RL; have a12 := A.TP; have a13 := A.RT; have a14 := A.R; have a15 := A.P
  have a16 := A.J; have a17 := sr2lakhp_aRad hk hL n hbw hη hηm (S := S) (η := η)
  simp only [sr2lakptCCells, sr2lakptCSC, sr2lakptCNFO, sr2lakptCRKB, sr2lakptCCNT, sr2lakptCKEY,
    sr2lakptCMINO, sr2lakptCOXS, sr2lakptCRKA, sr2lakptCMINF, sr2lakptCFXS, sr2lakptCSH, sr2lakptCMT,
    sr2lakptCSBF, sr2lakptCSBO, sr2lakptCCTX, sr2lakptEnd2, sr2lakptEnd, sr2lakptTPEnd, sr2lakptCNF,
    sr2lakptCNO, sr2lakptCR, sr2lakhpX, sr2lakptHX, sr2lakptHDH, Sr2lakLay.dIn]
  hpt

include hk hL hbw hη hηm in
theorem sr2lakhp_aWord (A : Sr2lakhpAt S L n η) :
    sr2lakhpP S η fun N es R J P => sr2lakptCWord sr2lakhpX R P J (sr2lakLay L n η N es) := by
  have aW := sr2lakhp_aWP hk hL n hbw hη hηm A
  have h5 := sr2lakhp_aRKr hk hL n hbw hη hηm A
  have h6 := sr2lakhp_aDKW hk hL n hbw hη hηm (S := S) (η := η)
  have h7 := sr2lakhp_aNU hk hL n hbw hη hηm A
  have h8 := sr2lakhp_aProd hk hL n hbw hη hηm (S := S) (η := η) sr2lakptHKW
  have cNo : sr2lakhpP S η fun N es _ _ _ => sr2lakptNoK (sr2lakLay L n η N es) :=
    sr2lakhp_cstTy (f := fun lay => sr2lakptNoK lay) n (fun _ _ => rfl)
  have cFo : sr2lakhpP S η fun N es _ _ _ => sr2lakptFoK (sr2lakLay L n η N es) :=
    sr2lakhp_cstTy (f := fun lay => sr2lakptFoK lay) n (fun _ _ => rfl)
  have cLQ : sr2lakhpP S η fun N es _ _ _ => sr2lakptLQ (sr2lakLay L n η N es) :=
    sr2lakhp_cstTy (f := fun lay => sr2lakptLQ lay) n (fun _ _ => rfl)
  have cLF : sr2lakhpP S η fun N es _ _ _ => sr2lakptLF (sr2lakLay L n η N es) :=
    sr2lakhp_cstTy (f := fun lay => sr2lakptLF lay) n (fun _ _ => rfl)
  have cLJ : sr2lakhpP S η fun N es _ _ _ => sr2lakptLJ (sr2lakLay L n η N es) :=
    sr2lakhp_cstTy (f := fun lay => sr2lakptLJ lay) n (fun _ _ => rfl)
  have cLR : sr2lakhpP S η fun N es _ _ _ => sr2lakptLR (sr2lakLay L n η N es) :=
    sr2lakhp_cstTy (f := fun lay => sr2lakptLR lay) n (fun _ _ => rfl)
  have cLC : sr2lakhpP S η fun N es _ _ _ => sr2lakptLC (sr2lakLay L n η N es) :=
    sr2lakhp_cstTy (f := fun lay => sr2lakptLC lay) n (fun _ _ => rfl)
  have cKy : sr2lakhpP S η fun N es _ _ _ => sr2lakptKyK (sr2lakLay L n η N es) :=
    sr2lakhp_cstTy (f := fun lay => sr2lakptKyK lay) n (fun _ _ => rfl)
  have cPK : sr2lakhpP S η fun N es _ _ _ => sr2lakptPKK (sr2lakLay L n η N es).nTy (sr2lakLay L n η N es).tys :=
    sr2lakhp_cstTy (f := fun lay => sr2lakptPKK lay.nTy lay.tys) n (fun _ _ => rfl)
  have cHK : sr2lakhpP S η fun N es _ _ _ => sr2lakptHK sr2lakptHKW (sr2lakLay L n η N es).nTy (sr2lakLay L n η N es).tys :=
    sr2lakhp_cstTy (f := fun lay => sr2lakptHK sr2lakptHKW lay.nTy lay.tys) n (fun _ _ => rfl)
  have cnTy : sr2lakhpP S η fun N es _ _ _ => (sr2lakLay L n η N es).nTy :=
    sr2lakhp_cstTy (f := fun lay => lay.nTy) n (fun _ _ => rfl)
  have a1 := A.nB; have a2 := A.dX; have a3 := A.dZ; have a4 := A.mO; have a5 := A.mF
  have a6 := A.p2mF; have a7 := A.p2mO; have a8 := A.RHO; have a9 := A.AP; have a10 := A.SP
  have a11 := A.RL; have a12 := A.TP; have a13 := A.RT; have a14 := A.R; have a15 := A.P
  have a16 := A.J; have a17 := sr2lakhp_aRad hk hL n hbw hη hηm (S := S) (η := η)
  have a18 := A.US; have a19 := A.OS; have a20 := A.FS; have a21 := A.UT; have a22 := A.OT
  have a23 := A.FT; have a24 := A.p2US; have a25 := A.p2UT; have a26 := A.p2RL; have a27 := A.labS
  have a28 := A.labT; have a29 := A.JT; have a30 := A.p17dX; have a31 := A.p17dZ
  simp only [sr2lakptCWord, sr2lakptCNF, sr2lakptCNO, sr2lakptCR, sr2lakptNoK, sr2lakptFoK,
    sr2lakptLQ, sr2lakptLF, sr2lakptLC, sr2lakptLR, sr2lakptLJ, sr2lakhpX, sr2lakptHX, sr2lakptHWH,
    sr2lakptHWo, sr2lakptHWr, sr2lakptHWm, sr2lakptHPW, sr2lakptHK, Sr2lakLay.dIn] at *
  simp only [sr2lakptCWord, sr2lakptCNF, sr2lakptCNO, sr2lakptCR, sr2lakptNoK, sr2lakptFoK,
    sr2lakptLQ, sr2lakptLF, sr2lakptLC, sr2lakptLR, sr2lakptLJ, sr2lakhpX, sr2lakptHX, sr2lakptHWH,
    sr2lakptHWo, sr2lakptHWr, sr2lakptHWm, sr2lakptHPW, sr2lakptHK, sr2lakptPKW, sr2lakptKyW,
    Sr2lakLay.dIn]
  hpt

include hk hL hbw hη hηm in
/-- **(S) of the reduction**: cells + word of the point-data bundle are polynomial at the caps. -/
theorem sr2lakhp_sizeS (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) :
    ∃ Cp : ℕ → ℕ, Sr2lakrvPB Cp ∧
      ∀ (N : ℕ) (es : List ℕ) (numR numJ nP : ℕ), 1 ≤ N → S.dom (es.map (srExchRate N)) →
        numR ≤ sr2lake8XR S η N es → numJ ≤ sr2lake8XJ S η N es → nP ≤ sr2lake8XP S η N es →
        sr2lakptCCells sr2lakhpX numR nP numJ (sr2lakLay L n η N es) +
          sr2lakptCWord sr2lakhpX numR nP numJ (sr2lakLay L n η N es) ≤ Cp N := by
  have A := sr2lakhp_atoms hk hL hset hF n hbw hη hηm
  obtain ⟨C, e, h⟩ := sr2lakhpP_add (sr2lakhp_aCells hk hL n hbw hη hηm A)
    (sr2lakhp_aWord hk hL n hbw hη hηm A)
  exact ⟨fun N => C * (N + 1) ^ e, ⟨C, e, fun N => le_rfl⟩,
    fun N es R J P hN hdom hR hJ hP => h N es R J P ⟨hN, hdom, hR, hJ, hP⟩⟩

end At4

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
# Affine `hPts`, time half: the frame/omitted table products (`ModSr2LayAffineKindRamFrPtsHP9`)

Prefix `sr2lakhq`. Per type `j` (affine block with state `(R_j, A_j, B_j)`, order `w_j`, `d_j`):
`2^{17 nF_j} · 17^{dX_j} ≤ 2^{b_w (F_j − d_j)}` and `2^{17 nO_j} · 17^{dZ_j} ≤ 2^{b_w (F_j − d_j)}`
(`F_j = R_j + A_j + B_j`), from the bin fit `B − w − y > F.src + O.src`, the row fit `R − t > F.tgt + O.tgt`,
`17^{dX} ≤ 2^{b_w f}`, `f = k − y − t − z`, and `d + k ≤ w − σ`; globally
`2^{17 mF} 17^{dX} ≤ C · N^{F − d + 3η/δ}` and the same for `mO, dZ`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Ty

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
/-- Extra per-type facts: `oT = b_w O.tgt`, `fS = b_w F.src`. -/
theorem sr2lakhq_ty2 (j : Fin L.nb) {a : Sr2Affine} {pw : ℚ × ℚ}
    (hr : (L.blk j).lrec = .affine a pw) :
    (((sr2lakTy L n j).oT : ℕ) : ℚ) = sr2lakBw L n * (sr2LEvalO a pw.1 pw.2).target ∧
      (((sr2lakTy L n j).fS : ℕ) : ℚ) = sr2lakBw L n * (sr2LEvalF a pw.1).source := by
  have hA := sr2la_affOK_of_blockOK (hL.blk j) hr
  have hty : sr2lakTy L n j = sr2lakTyR (sr2lakTyA a (sr2lakBw L n) pw
      ((L.blk j).s.B - (L.blk j).w) (L.blk j).s.R
      (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).isDense (sr2lakstTy L n j))
      (sr2lakM L) := by
    unfold sr2lakTy; rw [sr2lakro_ty0_eq n j hr]
  rw [hty]
  set bw := sr2lakBw L n with hbw
  have mem : ∀ q ∈ sr2lakAffRates (L.blk j).s (L.blk j).w (L.blk j).d a pw, 0 ≤ q →
      ((sr2lakrW bw q : ℕ) : ℚ) = bw * q := fun q hq h0 => sr2lakrk_W hL n j hr hq h0
  have hWF : ∀ s ∈ a.F.sites, ((sr2lakrW bw s.2 : ℕ) : ℚ) = bw * s.2 :=
    fun s hs => mem s.2 (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr
      (List.mem_map.2 ⟨s, hs, rfl⟩))))) (sr2lakry_valid hA.masksF s hs).2.2.le
  have hWO : ∀ s ∈ a.O.sites, ((sr2lakrW bw s.2 : ℕ) : ℚ) = bw * s.2 :=
    fun s hs => mem s.2 (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨s, hs, rfl⟩)))
      (sr2lakry_valid hA.masksO s hs).2.2.le
  obtain ⟨-, eSF, -, -⟩ := sr2lakry_section (bw := bw) hA.masksF hWF
  obtain ⟨-, -, eTO, -⟩ := sr2lakry_section (bw := bw) hA.masksO hWO
  constructor
  · show ((17 * (sr2lakrOM a bw).length - sr2lakrPop (sr2lakrOM a bw) : ℕ) : ℚ) = _
    rw [sr2lakrOM]; exact eTO
  · show ((sr2lakrPop (sr2lakrFM a bw) : ℕ) : ℚ) = _
    rw [sr2lakrFM]; exact eSF

end Ty

section Ty2

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
/-- **Frame table per type**: `2^{17 nF_j} · 17^{dX_j} ≤ 2^{b_w (F_j − d_j)}`. -/
theorem sr2lakhq_blkF (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (j : Fin L.nb) :
    (2 : ℝ) ^ (17 * (sr2lakTy L n j).nF) * (17 : ℝ) ^ sr2lakDXk L n j.val ≤
      (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * (((sr2fsF (L.blk j).s - (L.blk j).d : ℚ)) : ℝ)) := by
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  have hA := sr2la_affOK_of_blockOK (hL.blk j) hr
  have hσ := sr2LSlack_pos
  obtain ⟨h1, eT, eO, -, eY, eF, -⟩ := sr2lakzy_ty hk hL n hbig j hr
  obtain ⟨eOT, eFS⟩ := sr2lakhq_ty2 hk hL n j hr
  have hDX : sr2lakDXk L n j.val = sr2lakrDX a (sr2lakBw L n) := by
    unfold sr2lakDXk; simp only [j.isLt, ↓reduceDIte, Fin.eta, hr]
  set bw := sr2lakBw L n with hbwd
  have hbw : (0 : ℚ) < bw := by
    by_contra h; push Not at h
    have : (bw : ℚ) * sr2LSlack ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hσ.le
    linarith
  have hbwR : (0 : ℝ) < bw := by exact_mod_cast hbw
  set Wf := sr2lakrW bw (a.k - a.y - a.t - a.z) with hWf
  have h17 : (17 : ℝ) ^ sr2lakDXk L n j.val ≤ (2 : ℝ) ^ Wf := by
    rw [hDX]
    have : 17 ^ sr2lakrDX a bw ≤ 2 ^ Wf := Nat.pow_log_le_self 17 (by positivity)
    exact_mod_cast this
  have hnat : 17 * (sr2lakTy L n j).nF ≤ (sr2lakTy L n j).fS + (sr2lakTy L n j).fT := by
    unfold Sr2lakTy.fT; omega
  have hq : ((17 * (sr2lakTy L n j).nF + Wf : ℕ) : ℚ) ≤ bw * (sr2fsF (L.blk j).s - (L.blk j).d) := by
    have hu : ((sr2lakTy L n j).uS : ℚ) ≥ 0 := Nat.cast_nonneg _
    have h2 : ((17 * (sr2lakTy L n j).nF : ℕ) : ℚ) ≤
        (((sr2lakTy L n j).uS + (sr2lakTy L n j).fS + (sr2lakTy L n j).fT : ℕ) : ℚ) := by
      have : 17 * (sr2lakTy L n j).nF ≤ (sr2lakTy L n j).uS + (sr2lakTy L n j).fS +
          (sr2lakTy L n j).fT := by omega
      exact_mod_cast this
    have hOs : (0 : ℚ) ≤ (sr2LEvalO a pw.1 pw.2).source := by
      have : (0 : ℚ) ≤ bw * (sr2LEvalO a pw.1 pw.2).source := by
        rw [← eO]; exact Nat.cast_nonneg _
      exact nonneg_of_mul_nonneg_right this hbw
    have hOt : (0 : ℚ) ≤ (sr2LEvalO a pw.1 pw.2).target := by
      have : (0 : ℚ) ≤ bw * (sr2LEvalO a pw.1 pw.2).target := by
        rw [← eOT]; exact Nat.cast_nonneg _
      exact nonneg_of_mul_nonneg_right this hbw
    have st := hA.state
    have key : (L.blk j).s.B - (L.blk j).w - a.y - (sr2LEvalO a pw.1 pw.2).source +
        (sr2LEvalF a pw.1).target + (a.k - a.y - a.t - a.z) ≤ sr2fsF (L.blk j).s - (L.blk j).d := by
      have := hA.rowFit; have := st.dk; have := st.A_gt
      have := hA.y_pos; have := hA.t_pos; have := hA.z_pos
      unfold sr2fsF; linarith
    have hfin : ((17 * (sr2lakTy L n j).nF : ℕ) : ℚ) + Wf ≤ bw * (sr2fsF (L.blk j).s - (L.blk j).d) := by
      rw [eF] at *
      calc _ ≤ bw * ((L.blk j).s.B - (L.blk j).w - a.y - (sr2LEvalO a pw.1 pw.2).source +
          (sr2LEvalF a pw.1).target) + bw * (a.k - a.y - a.t - a.z) := by linarith
        _ = bw * ((L.blk j).s.B - (L.blk j).w - a.y - (sr2LEvalO a pw.1 pw.2).source +
          (sr2LEvalF a pw.1).target + (a.k - a.y - a.t - a.z)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left key hbw.le
    rw [Nat.cast_add]; exact hfin
  calc (2 : ℝ) ^ (17 * (sr2lakTy L n j).nF) * (17 : ℝ) ^ sr2lakDXk L n j.val
      ≤ (2 : ℝ) ^ (17 * (sr2lakTy L n j).nF) * (2 : ℝ) ^ Wf :=
        mul_le_mul_of_nonneg_left h17 (by positivity)
    _ = (2 : ℝ) ^ (((17 * (sr2lakTy L n j).nF + Wf : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast, pow_add]
    _ ≤ _ := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have := (by exact_mod_cast hq : (((17 * (sr2lakTy L n j).nF + Wf : ℕ) : ℚ) : ℝ) ≤
          ((bw * (sr2fsF (L.blk j).s - (L.blk j).d) : ℚ) : ℝ))
        push_cast at this ⊢
        linarith

end Ty2

section Ty3

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
/-- **Omitted table per type**: `2^{17 nO_j} · 17^{dZ_j} ≤ 2^{b_w (F_j − d_j)}`. -/
theorem sr2lakhq_blkO (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (j : Fin L.nb) :
    (2 : ℝ) ^ (17 * (sr2lakTy L n j).nO) * (17 : ℝ) ^ sr2lakDZk L n j.val ≤
      (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * (((sr2fsF (L.blk j).s - (L.blk j).d : ℚ)) : ℝ)) := by
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  have hA := sr2la_affOK_of_blockOK (hL.blk j) hr
  have hσ := sr2LSlack_pos
  obtain ⟨h1, eT, eO, -, eY, eF, -⟩ := sr2lakzy_ty hk hL n hbig j hr
  obtain ⟨eOT, eFS⟩ := sr2lakhq_ty2 hk hL n j hr
  have hDZ : sr2lakDZk L n j.val = sr2lakrDZ a (sr2lakBw L n) := by
    unfold sr2lakDZk; simp only [j.isLt, ↓reduceDIte, Fin.eta, hr]
  have mem : ∀ q ∈ sr2lakAffRates (L.blk j).s (L.blk j).w (L.blk j).d a pw, 0 ≤ q →
      ((sr2lakrW (sr2lakBw L n) q : ℕ) : ℚ) = sr2lakBw L n * q :=
    fun q hq h0 => sr2lakrk_W hL n j hr hq h0
  have eZ := mem a.z (by simp [sr2lakAffRates]) (by linarith [hA.z_pos])
  set bw := sr2lakBw L n with hbwd
  have hbw : (0 : ℚ) < bw := by
    by_contra h; push Not at h
    have : (bw : ℚ) * sr2LSlack ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hσ.le
    linarith
  set Wz := sr2lakrW bw a.z with hWz
  have h17 : (17 : ℝ) ^ sr2lakDZk L n j.val ≤ (2 : ℝ) ^ Wz := by
    rw [hDZ]
    have : 17 ^ sr2lakrDZ a bw ≤ 2 ^ Wz := Nat.pow_log_le_self 17 (by positivity)
    exact_mod_cast this
  have hnat : 17 * (sr2lakTy L n j).nO ≤ (sr2lakTy L n j).oS + (sr2lakTy L n j).oT := by
    unfold Sr2lakTy.oT; omega
  have hq : ((17 * (sr2lakTy L n j).nO + Wz : ℕ) : ℚ) ≤ bw * (sr2fsF (L.blk j).s - (L.blk j).d) := by
    have h2 : ((17 * (sr2lakTy L n j).nO : ℕ) : ℚ) ≤
        (((sr2lakTy L n j).oS + (sr2lakTy L n j).oT : ℕ) : ℚ) := by exact_mod_cast hnat
    have hFs : (0 : ℚ) ≤ (sr2LEvalF a pw.1).source := by
      have : (0 : ℚ) ≤ bw * (sr2LEvalF a pw.1).source := by
        rw [← eFS]; exact Nat.cast_nonneg _
      exact nonneg_of_mul_nonneg_right this hbw
    have hFt : (0 : ℚ) ≤ (sr2LEvalF a pw.1).target := by
      have : (0 : ℚ) ≤ bw * (sr2LEvalF a pw.1).target := by
        rw [← eT]; exact Nat.cast_nonneg _
      exact nonneg_of_mul_nonneg_right this hbw
    have st := hA.state
    have key : (sr2LEvalO a pw.1 pw.2).source + (sr2LEvalO a pw.1 pw.2).target + a.z ≤
        sr2fsF (L.blk j).s - (L.blk j).d := by
      have := hA.rowFit; have := hA.binFit; have := st.dk; have := st.A_gt
      have := hA.y_pos; have := hA.t_pos; have := hA.z_pos; have := hA.f_pos
      unfold sr2fsF; linarith
    have hfin : ((17 * (sr2lakTy L n j).nO : ℕ) : ℚ) + Wz ≤ bw * (sr2fsF (L.blk j).s - (L.blk j).d) := by
      rw [eZ]
      have e1 : (((sr2lakTy L n j).oS + (sr2lakTy L n j).oT : ℕ) : ℚ) =
          bw * ((sr2LEvalO a pw.1 pw.2).source + (sr2LEvalO a pw.1 pw.2).target) := by
        push_cast; rw [eO, eOT]; ring
      calc _ ≤ bw * ((sr2LEvalO a pw.1 pw.2).source + (sr2LEvalO a pw.1 pw.2).target) + bw * a.z := by
            linarith
        _ = bw * ((sr2LEvalO a pw.1 pw.2).source + (sr2LEvalO a pw.1 pw.2).target + a.z) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left key hbw.le
    rw [Nat.cast_add]; exact hfin
  calc (2 : ℝ) ^ (17 * (sr2lakTy L n j).nO) * (17 : ℝ) ^ sr2lakDZk L n j.val
      ≤ (2 : ℝ) ^ (17 * (sr2lakTy L n j).nO) * (2 : ℝ) ^ Wz :=
        mul_le_mul_of_nonneg_left h17 (by positivity)
    _ = (2 : ℝ) ^ (((17 * (sr2lakTy L n j).nO + Wz : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast, pow_add]
    _ ≤ _ := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have := (by exact_mod_cast hq : (((17 * (sr2lakTy L n j).nO + Wz : ℕ) : ℚ) : ℝ) ≤
          ((bw * (sr2fsF (L.blk j).s - (L.blk j).d) : ℚ) : ℝ))
        push_cast at this ⊢
        linarith

end Ty3

section Glob

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- `17^{dZ} = Π_j (17^{dZ_j})^{ns_j}`. -/
theorem sr2lakhq_pow_dZ :
    (17 : ℝ) ^ (sr2lakLay L n η N es).dZ =
      ∏ j : Fin L.nb, ((17 : ℝ) ^ sr2lakDZk L n j.val) ^ sr2lakNs L n η N es j := by
  show (17 : ℝ) ^ (∑ β ∈ range (sr2lakBlks L n η N es).length,
    sr2lakDZk L n ((sr2lakBlks L n η N es).getD β 0)) = _
  rw [sr2lakrk_blkSum L n η N es (sr2lakDZk L n), ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← pow_mul, mul_comm]

theorem sr2lakhq_tot17 (f : Sr2lakTy → ℕ) :
    17 * (sr2lakLay L n η N es).tot f = (sr2lakLay L n η N es).tot (fun τ => 17 * f τ) := by
  rw [sr2lakrt_tot, sr2lakrt_tot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The per-type charge `b_w (F_j − d_j)`. -/
noncomputable def sr2lakhqG (L : Sr2LaySpec) (n : ℕ) (j : Fin L.nb) : ℝ :=
  (sr2lakBw L n : ℝ) * (((sr2fsF (L.blk j).s - (L.blk j).d : ℚ)) : ℝ)

include hk hL in
theorem sr2lakhq_G_nonneg (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (j : Fin L.nb) : 0 ≤ sr2lakhqG L n j := by
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  have hA := sr2la_affOK_of_blockOK (hL.blk j) hr
  have st := hA.state
  have hσ := sr2LSlack_pos
  have hbwq : (0 : ℚ) < sr2lakBw L n := by
    by_contra h; push Not at h
    have : (sr2lakBw L n : ℚ) * sr2LSlack ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hσ.le
    linarith
  have hbw : 0 < sr2lakBw L n := by exact_mod_cast hbwq
  obtain ⟨eOT, eFS⟩ := sr2lakhq_ty2 hk hL n j hr
  have hOt : (0 : ℚ) ≤ (sr2LEvalO a pw.1 pw.2).target := by
    have : (0 : ℚ) ≤ sr2lakBw L n * (sr2LEvalO a pw.1 pw.2).target := by
      rw [← eOT]; exact Nat.cast_nonneg _
    exact nonneg_of_mul_nonneg_right this hbwq
  have hFt : (0 : ℚ) ≤ (sr2LEvalF a pw.1).target := by
    have hh := (sr2lakzy_ty hk hL n hbig j hr).2.1
    have : (0 : ℚ) ≤ sr2lakBw L n * (sr2LEvalF a pw.1).target := by
      rw [← hh]; exact Nat.cast_nonneg _
    exact nonneg_of_mul_nonneg_right this hbwq
  have h : (0 : ℚ) ≤ sr2fsF (L.blk j).s - (L.blk j).d := by
    have := hA.rowFit; have := st.dk; have := st.A_gt; have := st.B_gt
    have := hA.t_pos; have := hA.y_pos; have := hA.z_pos; have := hA.f_pos
    have := st.d_pos
    unfold sr2fsF; linarith [st.w_lt]
  unfold sr2lakhqG
  have : (0 : ℝ) ≤ (((sr2fsF (L.blk j).s - (L.blk j).d : ℚ)) : ℝ) := by exact_mod_cast h
  positivity

include hk hL in
/-- **The mixed charge**: `Σ_j λ_j G_j ≤ b_w (F − d)`. -/
theorem sr2lakhq_mix {xs : List ℚ} (hxs : S.dom xs) :
    ∑ j, ((L.lam xs j : ℚ) : ℝ) * sr2lakhqG L n j ≤
      (sr2lakBw L n : ℝ) * (((sr2fsF (S.st xs) - S.d xs : ℚ)) : ℝ) := by
  have hq : ∑ j, L.lam xs j * (sr2fsF (L.blk j).s - (L.blk j).d) ≤ sr2fsF (S.st xs) - S.d xs := by
    have hlam := hL.lam_sum xs hxs
    have hd := hL.d xs hxs
    rw [hL.st xs hxs]
    simp only [Sr2LaySpec.mix] at hd
    have hF : sr2fsF (L.st xs) = ∑ j, L.lam xs j * sr2fsF (L.blk j).s := by
      simp only [sr2fsF, Sr2LaySpec.st, Sr2LaySpec.mix, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hsplit : ∑ j, L.lam xs j * (sr2fsF (L.blk j).s - (L.blk j).d) =
        ∑ j, L.lam xs j * sr2fsF (L.blk j).s - ∑ j, L.lam xs j * (L.blk j).d := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, hF]
    linarith
  have hq' : ∑ j, ((L.lam xs j : ℚ) : ℝ) * (((sr2fsF (L.blk j).s - (L.blk j).d : ℚ)) : ℝ) ≤
      (((sr2fsF (S.st xs) - S.d xs : ℚ)) : ℝ) := by
    have : ((∑ j, L.lam xs j * (sr2fsF (L.blk j).s - (L.blk j).d) : ℚ) : ℝ) ≤
        (((sr2fsF (S.st xs) - S.d xs : ℚ)) : ℝ) := by exact_mod_cast hq
    push_cast at this ⊢
    exact this
  calc ∑ j, ((L.lam xs j : ℚ) : ℝ) * sr2lakhqG L n j
      = (sr2lakBw L n : ℝ) * ∑ j, ((L.lam xs j : ℚ) : ℝ) * (((sr2fsF (L.blk j).s - (L.blk j).d : ℚ)) : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by unfold sr2lakhqG; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg _)

/-- The constant `2^{6 + Σ G}`. -/
noncomputable def sr2lakhqC (L : Sr2LaySpec) (n : ℕ) : ℝ := (2 : ℝ) ^ (6 + ∑ j, sr2lakhqG L n j)

include hk hL in
/-- **Frame table bound**: `2^{17 mF} 17^{dX} ≤ C N^{F − d + 3η/δ}`. -/
theorem sr2lakhq_NCX (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) (hN : 1 ≤ N)
    (hdom : S.dom (es.map (srExchRate N))) :
    (2 : ℝ) ^ (17 * (sr2lakLay L n η N es).mF) * (17 : ℝ) ^ (sr2lakLay L n η N es).dX ≤
      sr2lakhqC L n * (N : ℝ) ^ ((((sr2fsF (S.st (es.map (srExchRate N))) -
        S.d (es.map (srExchRate N)) : ℚ)) : ℝ) + 3 * ((η / sr2lnksDel L : ℚ) : ℝ)) := by
  set xs := es.map (srExchRate N) with hxs
  have hσ := sr2LSlack_pos
  have hbw : 0 < sr2lakBw L n := by
    rcases Nat.eq_zero_or_pos (sr2lakBw L n) with h | h
    · rw [h] at hbig; norm_num at hbig
    · exact h
  have hbwR : (0 : ℝ) < (sr2lakBw L n : ℝ) := by exact_mod_cast hbw
  have hG0 := sr2lakhq_G_nonneg hk hL n hbig
  have hmix := sr2lakhq_mix hk hL n hdom
  set Z : ℝ := (((sr2fsF (S.st xs) - S.d xs : ℚ)) : ℝ) with hZ
  obtain ⟨parent, tt, -, hinv⟩ := hset xs hdom
  have hd := hinv.d_pos
  have hF3 := hF xs hdom
  have hZ3 : Z ≤ 3 := by
    have : sr2fsF (S.st xs) - S.d xs ≤ 3 := by linarith
    simp only [hZ]; exact_mod_cast this
  have hZ0 : 0 ≤ Z := by
    have h0 : 0 ≤ ∑ j, ((L.lam xs j : ℚ) : ℝ) * sr2lakhqG L n j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by exact_mod_cast hL.lam_nonneg xs hdom j) (hG0 j)
    by_contra h; push Not at h
    have : (sr2lakBw L n : ℝ) * Z < 0 := mul_neg_of_pos_of_neg hbwR h
    linarith
  have hpow := sr2lakzw_powG hk hL n η N es hbw hη hηm hN hdom (sr2lakhqG L n) hG0 hZ0 hZ3 hmix
  have e : (2 : ℝ) ^ (17 * (sr2lakLay L n η N es).mF) * (17 : ℝ) ^ (sr2lakLay L n η N es).dX =
      ∏ j : Fin L.nb, ((2 : ℝ) ^ (17 * (sr2lakTy L n j).nF) * (17 : ℝ) ^ sr2lakDXk L n j.val) ^
        sr2lakNs L n η N es j := by
    unfold Sr2lakLay.mF
    rw [sr2lakhq_tot17, sr2lakzy_pow_tot, sr2lakzy_pow_dX, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (mul_pow _ _ _).symm
  rw [e]
  calc _ ≤ ∏ j : Fin L.nb, ((2 : ℝ) ^ sr2lakhqG L n j) ^ sr2lakNs L n η N es j :=
        sr2lakzy_prod_le L n η N es (fun j => by positivity) (fun j => sr2lakhq_blkF hk hL n hbig j)
    _ = (2 : ℝ) ^ (∑ j, (sr2lakNs L n η N es j : ℝ) * sr2lakhqG L n j) :=
        sr2lakzy_prod_rpow L n η N es _
    _ ≤ _ := hpow

include hk hL in
/-- **Omitted table bound**: `2^{17 mO} 17^{dZ} ≤ C N^{F − d + 3η/δ}`. -/
theorem sr2lakhq_NOZ (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) (hN : 1 ≤ N)
    (hdom : S.dom (es.map (srExchRate N))) :
    (2 : ℝ) ^ (17 * (sr2lakLay L n η N es).mO) * (17 : ℝ) ^ (sr2lakLay L n η N es).dZ ≤
      sr2lakhqC L n * (N : ℝ) ^ ((((sr2fsF (S.st (es.map (srExchRate N))) -
        S.d (es.map (srExchRate N)) : ℚ)) : ℝ) + 3 * ((η / sr2lnksDel L : ℚ) : ℝ)) := by
  set xs := es.map (srExchRate N) with hxs
  have hσ := sr2LSlack_pos
  have hbw : 0 < sr2lakBw L n := by
    rcases Nat.eq_zero_or_pos (sr2lakBw L n) with h | h
    · rw [h] at hbig; norm_num at hbig
    · exact h
  have hbwR : (0 : ℝ) < (sr2lakBw L n : ℝ) := by exact_mod_cast hbw
  have hG0 := sr2lakhq_G_nonneg hk hL n hbig
  have hmix := sr2lakhq_mix hk hL n hdom
  set Z : ℝ := (((sr2fsF (S.st xs) - S.d xs : ℚ)) : ℝ) with hZ
  obtain ⟨parent, tt, -, hinv⟩ := hset xs hdom
  have hd := hinv.d_pos
  have hF3 := hF xs hdom
  have hZ3 : Z ≤ 3 := by
    have : sr2fsF (S.st xs) - S.d xs ≤ 3 := by linarith
    simp only [hZ]; exact_mod_cast this
  have hZ0 : 0 ≤ Z := by
    have h0 : 0 ≤ ∑ j, ((L.lam xs j : ℚ) : ℝ) * sr2lakhqG L n j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by exact_mod_cast hL.lam_nonneg xs hdom j) (hG0 j)
    by_contra h; push Not at h
    have : (sr2lakBw L n : ℝ) * Z < 0 := mul_neg_of_pos_of_neg hbwR h
    linarith
  have hpow := sr2lakzw_powG hk hL n η N es hbw hη hηm hN hdom (sr2lakhqG L n) hG0 hZ0 hZ3 hmix
  have e : (2 : ℝ) ^ (17 * (sr2lakLay L n η N es).mO) * (17 : ℝ) ^ (sr2lakLay L n η N es).dZ =
      ∏ j : Fin L.nb, ((2 : ℝ) ^ (17 * (sr2lakTy L n j).nO) * (17 : ℝ) ^ sr2lakDZk L n j.val) ^
        sr2lakNs L n η N es j := by
    unfold Sr2lakLay.mO
    rw [sr2lakhq_tot17, sr2lakzy_pow_tot, sr2lakhq_pow_dZ, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (mul_pow _ _ _).symm
  rw [e]
  calc _ ≤ ∏ j : Fin L.nb, ((2 : ℝ) ^ sr2lakhqG L n j) ^ sr2lakNs L n η N es j :=
        sr2lakzy_prod_le L n η N es (fun j => by positivity) (fun j => sr2lakhq_blkO hk hL n hbig j)
    _ = (2 : ℝ) ^ (∑ j, (sr2lakNs L n η N es j : ℝ) * sr2lakhqG L n j) :=
        sr2lakzy_prod_rpow L n η N es _
    _ ≤ _ := hpow

end Glob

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
# Affine `hPts`, time half: the `ℕ`-level degree class (`ModSr2LayAffineKindRamFrPtsHP11`)

Prefix `sr2lakhr`. Over a parameter type `α` with a validity predicate `Ok`, `sr2lakhrD Ok ℓ κ d f` : there are constants
`c, e` with `f a ≤ c ℓ(a)^e κ(a)^d` for all valid `a`. Closure under `+` (max of the degrees), `*` (sum of the degrees),
constants, atoms `x ≤ ℓ` (degree 0), `x ≤ κ` (degree 1); tactics `hdm`, `hdmc`.
-/

namespace APSPResearch.Modular.SharedRows

/-- The class. -/
def sr2lakhrD {α : Type} (Ok : α → Prop) (ℓ κ : α → ℕ) (d : ℕ) (f : α → ℕ) : Prop :=
  ∃ c e : ℕ, ∀ a, Ok a → f a ≤ c * ℓ a ^ e * κ a ^ d

section D

variable {α : Type} {Ok : α → Prop} {ℓ κ : α → ℕ}

theorem sr2lakhrD_le (h : ∀ a, Ok a → 1 ≤ κ a) {d d' : ℕ} {f : α → ℕ} (hd : d ≤ d')
    (hf : sr2lakhrD Ok ℓ κ d f) : sr2lakhrD Ok ℓ κ d' f := by
  obtain ⟨c, e, hf⟩ := hf
  exact ⟨c, e, fun a ha => (hf a ha).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (h a ha) hd))⟩

theorem sr2lakhrD_mono {d : ℕ} {f g : α → ℕ} (h : sr2lakhrD Ok ℓ κ d g) (hfg : ∀ a, Ok a → f a ≤ g a) :
    sr2lakhrD Ok ℓ κ d f := by
  obtain ⟨c, e, h⟩ := h
  exact ⟨c, e, fun a ha => (hfg a ha).trans (h a ha)⟩


theorem sr2lakhrD_kap {x : α → ℕ} (h : ∀ a, Ok a → x a ≤ κ a) : sr2lakhrD Ok ℓ κ 1 x :=
  ⟨1, 0, fun a ha => by simpa using h a ha⟩

theorem sr2lakhrD_const (c : ℕ) : sr2lakhrD Ok ℓ κ 0 (fun _ => c) := ⟨c, 0, fun a _ => by simp⟩

theorem sr2lakhrD_add (hℓ : ∀ a, Ok a → 1 ≤ ℓ a) (hκ : ∀ a, Ok a → 1 ≤ κ a) {d1 d2 : ℕ} {f g : α → ℕ}
    (hf : sr2lakhrD Ok ℓ κ d1 f) (hg : sr2lakhrD Ok ℓ κ d2 g) :
    sr2lakhrD Ok ℓ κ (max d1 d2) (fun a => f a + g a) := by
  obtain ⟨x, e, hf⟩ := hf
  obtain ⟨y, e', hg⟩ := hg
  refine ⟨x + y, max e e', fun a ha => ?_⟩
  have h1 : ℓ a ^ e ≤ ℓ a ^ max e e' := Nat.pow_le_pow_right (hℓ a ha) (le_max_left _ _)
  have h2 : ℓ a ^ e' ≤ ℓ a ^ max e e' := Nat.pow_le_pow_right (hℓ a ha) (le_max_right _ _)
  have h3 : κ a ^ d1 ≤ κ a ^ max d1 d2 := Nat.pow_le_pow_right (hκ a ha) (le_max_left _ _)
  have h4 : κ a ^ d2 ≤ κ a ^ max d1 d2 := Nat.pow_le_pow_right (hκ a ha) (le_max_right _ _)
  calc f a + g a ≤ x * ℓ a ^ e * κ a ^ d1 + y * ℓ a ^ e' * κ a ^ d2 := Nat.add_le_add (hf a ha) (hg a ha)
    _ ≤ x * ℓ a ^ max e e' * κ a ^ max d1 d2 + y * ℓ a ^ max e e' * κ a ^ max d1 d2 :=
        Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h3)
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h4)
    _ = _ := by ring

theorem sr2lakhrD_mul {d1 d2 : ℕ} {f g : α → ℕ} (hf : sr2lakhrD Ok ℓ κ d1 f)
    (hg : sr2lakhrD Ok ℓ κ d2 g) : sr2lakhrD Ok ℓ κ (d1 + d2) (fun a => f a * g a) := by
  obtain ⟨x, e, hf⟩ := hf
  obtain ⟨y, e', hg⟩ := hg
  refine ⟨x * y, e + e', fun a ha => ?_⟩
  calc f a * g a ≤ (x * ℓ a ^ e * κ a ^ d1) * (y * ℓ a ^ e' * κ a ^ d2) :=
        Nat.mul_le_mul (hf a ha) (hg a ha)
    _ = _ := by ring

end D

/-- Close `sr2lakhrD Ok ℓ κ ?d (fun a => expr)` built from `+ *`, numerals and atoms in the context. -/
macro "hdm" : tactic =>
  `(tactic| repeat (first | with_reducible assumption | with_reducible apply sr2lakhrD_const |
    with_reducible apply sr2lakhrD_add (by assumption) (by assumption) |
    with_reducible apply sr2lakhrD_mul))

-- As `hdm`, but the goal has a given degree bound `d'` (needs `1 ≤ κ`, `1 ≤ ℓ` in the context).
set_option hygiene false in
macro "hdmc" : tactic =>
  `(tactic| (apply sr2lakhrD_le (by assumption)
             case hf => hdm
             case hd => simp))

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
# Affine `hPts`, time half: the time as a polynomial in the atoms (`ModSr2LayAffineKindRamFrPtsHP12`)

Prefix `sr2lakhr`. Parameters `Sr2lakhrA`: layout `lay`, the polylog size `ℓ`, the key size `κ`, the counts.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

structure Sr2lakhrA where
  lay : Sr2lakLay
  ℓ : ℕ
  κ : ℕ
  R : ℕ
  P : ℕ
  J : ℕ

/-- Degree class on the parameters. -/
abbrev Sr2lakhrDD (Ok : Sr2lakhrA → Prop) (d : ℕ) (f : Sr2lakhrA → ℕ) : Prop :=
  sr2lakhrD Ok (fun a => a.ℓ) (fun a => a.κ) d f

/-- The atoms. -/
structure Sr2lakhrAt (Ok : Sr2lakhrA → Prop) : Prop where
  nB : Sr2lakhrDD Ok 0 fun a => a.lay.nB
  nTy : Sr2lakhrDD Ok 0 fun a => a.lay.nTy
  mF : Sr2lakhrDD Ok 0 fun a => a.lay.mF
  mO : Sr2lakhrDD Ok 0 fun a => a.lay.mO
  dX : Sr2lakhrDD Ok 0 fun a => a.lay.dX
  dZ : Sr2lakhrDD Ok 0 fun a => a.lay.dZ
  Rad : Sr2lakhrDD Ok 0 fun a => sr2lagRad a.lay
  RHO : Sr2lakhrDD Ok 0 fun a => a.lay.RHO
  RL : Sr2lakhrDD Ok 0 fun a => a.lay.RL
  US : Sr2lakhrDD Ok 0 fun a => a.lay.US
  OS : Sr2lakhrDD Ok 0 fun a => a.lay.OS
  FS : Sr2lakhrDD Ok 0 fun a => a.lay.FS
  UT : Sr2lakhrDD Ok 0 fun a => a.lay.UT
  OT : Sr2lakhrDD Ok 0 fun a => a.lay.OT
  FT : Sr2lakhrDD Ok 0 fun a => a.lay.FT
  NU : Sr2lakhrDD Ok 0 fun a => sr2lagNU (lay := a.lay)
  SP : Sr2lakhrDD Ok 0 fun a => a.lay.SP
  JT : Sr2lakhrDD Ok 0 fun a => a.lay.JT
  FoK : Sr2lakhrDD Ok 0 fun a => sr2lakptFoK a.lay
  LR : Sr2lakhrDD Ok 0 fun a => sr2lakptLR a.lay
  NoK : Sr2lakhrDD Ok 0 fun a => sr2lakptNoK a.lay
  LJ : Sr2lakhrDD Ok 0 fun a => sr2lakptLJ a.lay
  lgR : Sr2lakhrDD Ok 0 fun a => Nat.log2 a.R
  lgP : Sr2lakhrDD Ok 0 fun a => Nat.log2 a.P
  lgJ : Sr2lakhrDD Ok 0 fun a => Nat.log2 a.J
  lgPL : Sr2lakhrDD Ok 0 fun a => Nat.log2 ((2 * a.P + 2) * a.lay.labS)
  lgRT : Sr2lakhrDD Ok 0 fun a => Nat.log2 ((2 * a.R + 2) * a.lay.labT)
  lgB : Sr2lakhrDD Ok 0 fun a => Nat.log2 (sr2lakptPTB a.R a.P a.J a.lay)
  UK : Sr2lakhrDD Ok 0 fun a => sr2lakptUK a.lay
  P0K : Sr2lakhrDD Ok 0 fun a => sr2lakptP0K a.lay
  LnK : Sr2lakhrDD Ok 0 fun a => sr2lakptLnK a.lay.nTy a.lay.tys
  lgDX : Sr2lakhrDD Ok 0 fun a => Nat.log2 (256 * a.lay.dX)
  LMu : Sr2lakhrDD Ok 0 fun a => (sr2lakptUMT a.lay).length
  LOu : Sr2lakhrDD Ok 0 fun a => (sr2lakptUOT a.lay).length
  LMp : Sr2lakhrDD Ok 0 fun a => (sr2lakptP0MT a.lay).length
  LOp : Sr2lakhrDD Ok 0 fun a => (sr2lakptP0OT a.lay).length

/-- The coefficient of `NC · NX` in the pass time. -/
def sr2lakhrTQ1 (m d : ℕ) : ℕ := sr2lakptCodeT m d + 100 * d + 120 + (20 * d + 40 + sr2lakqnIncT m + 110)

/-- The remainder of the pass time. -/
def sr2lakhrTQ0 (m d : ℕ) : ℕ :=
  sr2lakptMtT + sr2lakptRotT + sr2lakptFillT d + sr2lakptFillT m + 20 * m + 40 + 200

theorem sr2lakhr_TPT_le (m d NX NC : ℕ) (hNX : 1 ≤ NX) :
    sr2lakptTPT m d NX NC ≤ NC * NX * sr2lakhrTQ1 m d + sr2lakhrTQ0 m d := by
  have h1 : NC ≤ NC * NX := Nat.le_mul_of_pos_right NC hNX
  have h2 : NC * (20 * d + 40 + sr2lakqnIncT m + 110) ≤
      NC * NX * (20 * d + 40 + sr2lakqnIncT m + 110) := Nat.mul_le_mul_right _ h1
  unfold sr2lakptTPT sr2lakptPassT sr2lakptScanT sr2lakhrTQ1 sr2lakhrTQ0
  nlinarith

/-- The per-`R·P` polynomial. -/
def sr2lakhrQRP (lay : Sr2lakLay) (Xc Xp B : ℕ) : ℕ :=
  (sr2lakrfxT lay.mF (sr2lakptUT lay B) + 80) + (sr2lakrfxT 1 (sr2lakptCdT lay.mF) + 80) +
  (sr2lakrfxT lay.dX sr2lakptGaT + 80) + (sr2lakrfxT 1 sr2lakptGaT + 80) +
  (sr2lakrfxT lay.mO (sr2lakptP1T lay Xc B) + 80) + (sr2lakrfxT lay.mO (sr2lakptP3T lay Xp B) + 80) +
  30 * lay.mO + (sr2lakrfxT lay.mO (sr2lakptWsT lay.dX) + 80) + (sr2lakrfxT 1 (sr2lakptCdT lay.mO) + 80) +
  (sr2lakrfxT lay.dZ sr2lakptGaT + 80) + (sr2lakrfxT 1 sr2lakptGaT + 80) +
  (sr2lakrfxT lay.nB (sr2lakptYbT lay) + 80) + (sr2lakrfxT lay.nB (sr2lakptKbETX lay Xc B) + 80) +
  (sr2lakrfxT 1 (sr2lakptBnT B lay.US) + 80) + (sr2lakrfxT 1 (sr2lakptBnT B lay.UT) + 80)

/-- The `R·J` polynomial. -/
def sr2lakhrQRJ (lay : Sr2lakLay) (Xm B : ℕ) : ℕ := sr2lakrfxT 1 (sr2lakptPMT lay Xm B) + 80

/-- The remaining constant. -/
def sr2lakhrQ0 (lay : Sr2lakLay) : ℕ :=
  450 + 10 + sr2lakptPCTM lay.US lay.OS lay.FS + sr2lakptPCTM lay.UT lay.OT lay.FT +
    sr2lakptPCRTM lay.mF + sr2lakptPKTM lay + 5000

theorem sr2lakhr_TP_eq (R P J : ℕ) (lay : Sr2lakLay) :
    sr2lakptPTTP R P J lay = R * P * sr2lakhrQRP lay (sr2lakptPTXc lay) (sr2lakptPTXp lay)
      (sr2lakptPTB R P J lay) + R * J * sr2lakhrQRJ lay (sr2lakptPTXm lay) (sr2lakptPTB R P J lay) +
      sr2lakhrQ0 lay := by
  simp only [sr2lakptPTTP, sr2lakhrQRP, sr2lakhrQRJ, sr2lakhrQ0, sr2lkrf2T, sr2lakptShT]
  ring


/-- Coefficient of `NC·NX` (frame table). -/
def sr2lakhrQ1c (lay : Sr2lakLay) : ℕ := sr2lakhrTQ1 lay.mF lay.dX + 40

/-- Coefficient of `NO·NZ` (omitted table and key stage). -/
def sr2lakhrQ1d (lay : Sr2lakLay) : ℕ := sr2lakhrTQ1 lay.mO lay.dZ + sr2lakptKyT lay + 120 + 90

/-- The polylog remainder. -/
def sr2lakhrQ0all (lay : Sr2lakLay) (R P J : ℕ) : ℕ :=
  sr2lakptCTA lay + sr2lakptCTB lay + sr2lakptCTE lay + sr2lakptHTH R P J lay +
  (sr2lakptMtNT (sr2lakptCR lay) + sr2lakptNegT (lay.mF * lay.dX) + sr2lakhrTQ0 lay.mF lay.dX + 100 + 40 + 200) +
  (sr2lkrf2T lay.mO 1 lay.dZ (sr2lakptNoT lay (sr2lakptCR lay)) + sr2lakhrTQ0 lay.mO lay.dZ + 100 + 10 + 40 + 200) +
  sr2lakhrQ0 lay + 200

theorem sr2lakhr_split (R P J : ℕ) (lay : Sr2lakLay) :
    sr2lakptCTime sr2lakhpX R P J lay ≤
      R * P * sr2lakhrQRP lay (sr2lakptPTXc lay) (sr2lakptPTXp lay) (sr2lakptPTB R P J lay) +
      R * J * sr2lakhrQRJ lay (sr2lakptPTXm lay) (sr2lakptPTB R P J lay) +
      (2 ^ (17 * lay.mF) * 17 ^ lay.dX) * sr2lakhrQ1c lay +
      (2 ^ (17 * lay.mO) * 17 ^ lay.dZ) * sr2lakhrQ1d lay + sr2lakhrQ0all lay R P J := by
  have hX : (1 : ℕ) ≤ 17 ^ lay.dX := Nat.one_le_pow _ _ (by norm_num)
  have hZ : (1 : ℕ) ≤ 17 ^ lay.dZ := Nat.one_le_pow _ _ (by norm_num)
  have hN : 1 ≤ 2 ^ (17 * lay.mF) := Nat.one_le_two_pow
  have hO : 1 ≤ 2 ^ (17 * lay.mO) := Nat.one_le_two_pow
  have h1 := sr2lakhr_TPT_le lay.mF lay.dX (17 ^ lay.dX) (2 ^ (17 * lay.mF)) hX
  have h2 := sr2lakhr_TPT_le lay.mO lay.dZ (17 ^ lay.dZ) (2 ^ (17 * lay.mO)) hZ
  have e1 : 2 ^ (17 * lay.mF) ≤ 2 ^ (17 * lay.mF) * 17 ^ lay.dX := Nat.le_mul_of_pos_right _ hX
  have e2 : 2 ^ (17 * lay.mO) ≤ 2 ^ (17 * lay.mO) * 17 ^ lay.dZ := Nat.le_mul_of_pos_right _ hZ
  have hKy : (2 ^ 17) ^ lay.mO = 2 ^ (17 * lay.mO) := by rw [← pow_mul]
  have hTP := sr2lakhr_TP_eq R P J lay
  have k1 : 2 ^ (17 * lay.mF) * 40 ≤ 2 ^ (17 * lay.mF) * 17 ^ lay.dX * 40 := Nat.mul_le_mul_right _ e1
  have k2 : 2 ^ (17 * lay.mO) * (sr2lakptKyT lay + 120) ≤
      2 ^ (17 * lay.mO) * 17 ^ lay.dZ * (sr2lakptKyT lay + 120) := Nat.mul_le_mul_right _ e2
  have k3 : 2 ^ (17 * lay.mO) * 90 ≤ 2 ^ (17 * lay.mO) * 17 ^ lay.dZ * 90 := Nat.mul_le_mul_right _ e2
  simp only [sr2lakptCTime, sr2lakptCTC, sr2lakptCTD, sr2lakptCNF, sr2lakptCNO, sr2lakptFxT, sr2lakptOxT,
    sr2lakptRkT, sr2lakptRbT, sr2lakhpX, sr2lakptHX, sr2lakptKyTK, sr2lakrfxT, hKy, hTP,
    sr2lakhrQ1c, sr2lakhrQ1d, sr2lakhrQ0all] at *
  nlinarith

/-- The key-size atoms. -/
structure Sr2lakhrAtK (Ok : Sr2lakhrA → Prop) : Prop where
  Xc : Sr2lakhrDD Ok 1 fun a => sr2lakptPTXc a.lay
  Xp : Sr2lakhrDD Ok 1 fun a => sr2lakptPTXp a.lay
  Xm : Sr2lakhrDD Ok 0 fun a => sr2lakptPTXm a.lay

section Pieces

variable {Ok : Sr2lakhrA → Prop} (hℓ : ∀ a, Ok a → 1 ≤ a.ℓ) (hκ : ∀ a, Ok a → 1 ≤ a.κ)
  (A : Sr2lakhrAt Ok) (K : Sr2lakhrAtK Ok)



include hℓ hκ A K in
theorem sr2lakhr_QRP : Sr2lakhrDD Ok 3 fun a => sr2lakhrQRP a.lay (sr2lakptPTXc a.lay)
    (sr2lakptPTXp a.lay) (sr2lakptPTB a.R a.P a.J a.lay) := by
  have hℓ' : ∀ a, Ok a → 1 ≤ (fun a : Sr2lakhrA => a.ℓ) a := hℓ
  have hκ' : ∀ a, Ok a → 1 ≤ (fun a : Sr2lakhrA => a.κ) a := hκ
  cases A
  cases K
  simp only [sr2lakhrQRP, sr2lakrfxT, sr2lakptUT, sr2lakptUwT, sr2lakptUwBT, sr2lakptUwDT, sr2lakptCdT,
    sr2lakptGaT, sr2lakptP1T, sr2lakptP1T2, sr2lakptP1KT, sr2lakptP0T3, sr2lakptP3T, sr2lakptP3T2,
    sr2lakptP3TB, sr2lakptP3Tr, sr2lakptP3Tb, sr2lakptP3TT, sr2lakptWsT, sr2lakptYbT, sr2lakptKyBT, sr2lakptKbETX,
    sr2lakptKbBTX, sr2lakptKbTc, sr2lakptBnT, sr2lnkrexmLdT, srLog2Steps, sr2lakptKyL, Nat.log2_two_pow]
  hdmc


include hℓ hκ A K in
theorem sr2lakhr_QRJ : Sr2lakhrDD Ok 0 fun a => sr2lakhrQRJ a.lay (sr2lakptPTXm a.lay)
    (sr2lakptPTB a.R a.P a.J a.lay) := by
  have hℓ' : ∀ a, Ok a → 1 ≤ (fun a : Sr2lakhrA => a.ℓ) a := hℓ
  have hκ' : ∀ a, Ok a → 1 ≤ (fun a : Sr2lakhrA => a.κ) a := hκ
  cases A
  cases K
  simp only [sr2lakhrQRJ, sr2lakrfxT, sr2lakptPMT, sr2lakptPMTr, sr2lakptPMTdk, sr2lakptKbTc,
    sr2lnkrexmLdT, srLog2Steps]
  hdmc


include hℓ hκ A in
theorem sr2lakhr_Q1c : Sr2lakhrDD Ok 0 fun a => sr2lakhrQ1c a.lay := by
  have hℓ' : ∀ a, Ok a → 1 ≤ (fun a : Sr2lakhrA => a.ℓ) a := hℓ
  have hκ' : ∀ a, Ok a → 1 ≤ (fun a : Sr2lakhrA => a.κ) a := hκ
  cases A
  simp only [sr2lakhrQ1c, sr2lakhrTQ1, sr2lakptCodeT, sr2lakqnIncT]
  hdmc

include hℓ hκ A in
theorem sr2lakhr_Q1d : Sr2lakhrDD Ok 0 fun a => sr2lakhrQ1d a.lay := by
  have hℓ' : ∀ a, Ok a → 1 ≤ (fun a : Sr2lakhrA => a.ℓ) a := hℓ
  have hκ' : ∀ a, Ok a → 1 ≤ (fun a : Sr2lakhrA => a.κ) a := hκ
  cases A
  simp only [sr2lakhrQ1d, sr2lakhrTQ1, sr2lakptCodeT, sr2lakqnIncT, sr2lakptKyT, sr2lakptKyBT,
    sr2lakptKyL, Nat.log2_two_pow, sr2lnkrexmLdT, srLog2Steps]
  hdmc

include hℓ hκ A in
theorem sr2lakhr_Q0all : Sr2lakhrDD Ok 0 fun a => sr2lakhrQ0all a.lay a.R a.P a.J := by
  have hℓ' : ∀ a, Ok a → 1 ≤ (fun a : Sr2lakhrA => a.ℓ) a := hℓ
  have hκ' : ∀ a, Ok a → 1 ≤ (fun a : Sr2lakhrA => a.κ) a := hκ
  cases A
  simp only [sr2lakhrQ0all, sr2lakhrTQ0, sr2lakhrQ0, sr2lakptCTA, sr2lakptCTB, sr2lakptCTE, sr2lakptHTH,
    sr2lkrf2T, sr2lakrfxT, sr2lakptSbT, sr2lakptMtNT, sr2lakptRotT, sr2lakptFoT, sr2lakptHPTM,
    sr2lakptHPT, sr2lakptHBT, sr2lakptPKTM, sr2lakptPKT, sr2lakptPKBT, sr2lakptHTo, sr2lakptHTr,
    sr2lakptHTm, sr2lakptHGT, sr2lakptHQT, sr2lnkrexmLdT, srLog2Steps, sr2lakptCR, sr2lakptNegT,
    sr2lakptNoT, sr2lakptMtT, sr2lakptFillT, sr2lakptPCTM, sr2lakptPCT, sr2lakptPCRTM, sr2lakptPCRT]
  hdmc


include hℓ hκ A K in
/-- **The `ℕ`-level shape of the time.** -/
theorem sr2lakhr_main : ∃ c e : ℕ, ∀ a, Ok a → sr2lakptCTime sr2lakhpX a.R a.P a.J a.lay ≤
    c * a.ℓ ^ e * (a.R * a.P * a.κ ^ 3 + a.R * a.J + 2 ^ (17 * a.lay.mF) * 17 ^ a.lay.dX +
      2 ^ (17 * a.lay.mO) * 17 ^ a.lay.dZ + 1) := by
  obtain ⟨c1, e1, h1⟩ := sr2lakhr_QRP hℓ hκ A K
  obtain ⟨c2, e2, h2⟩ := sr2lakhr_QRJ hℓ hκ A K
  obtain ⟨c3, e3, h3⟩ := sr2lakhr_Q1c hℓ hκ A
  obtain ⟨c4, e4, h4⟩ := sr2lakhr_Q1d hℓ hκ A
  obtain ⟨c5, e5, h5⟩ := sr2lakhr_Q0all hℓ hκ A
  refine ⟨c1 + c2 + c3 + c4 + c5, e1 + e2 + e3 + e4 + e5, fun a ha => ?_⟩
  have hs := sr2lakhr_split a.R a.P a.J a.lay
  have g1 := h1 a ha
  have g2 := h2 a ha
  have g3 := h3 a ha
  have g4 := h4 a ha
  have g5 := h5 a ha
  simp only [pow_zero, mul_one] at g2 g3 g4 g5
  have hl := hℓ a ha
  set M := a.ℓ ^ (e1 + e2 + e3 + e4 + e5) with hM
  have m1 : a.ℓ ^ e1 ≤ M := Nat.pow_le_pow_right hl (by omega)
  have m2 : a.ℓ ^ e2 ≤ M := Nat.pow_le_pow_right hl (by omega)
  have m3 : a.ℓ ^ e3 ≤ M := Nat.pow_le_pow_right hl (by omega)
  have m4 : a.ℓ ^ e4 ≤ M := Nat.pow_le_pow_right hl (by omega)
  have m5 : a.ℓ ^ e5 ≤ M := Nat.pow_le_pow_right hl (by omega)
  have q1 : sr2lakhrQRP a.lay (sr2lakptPTXc a.lay) (sr2lakptPTXp a.lay)
      (sr2lakptPTB a.R a.P a.J a.lay) ≤ c1 * M * a.κ ^ 3 :=
    g1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ m1))
  have q2 := g2.trans (Nat.mul_le_mul_left c2 m2)
  have q3 := g3.trans (Nat.mul_le_mul_left c3 m3)
  have q4 := g4.trans (Nat.mul_le_mul_left c4 m4)
  have q5 := g5.trans (Nat.mul_le_mul_left c5 m5)
  refine hs.trans ?_
  calc _ ≤ a.R * a.P * (c1 * M * a.κ ^ 3) + a.R * a.J * (c2 * M) +
        (2 ^ (17 * a.lay.mF) * 17 ^ a.lay.dX) * (c3 * M) +
        (2 ^ (17 * a.lay.mO) * 17 ^ a.lay.dZ) * (c4 * M) + c5 * M := by
        gcongr
    _ ≤ _ := by
        have : 0 ≤ M := Nat.zero_le _
        nlinarith [Nat.zero_le (a.R * a.P * a.κ ^ 3 * M), Nat.zero_le (a.R * a.J * M),
          Nat.zero_le (2 ^ (17 * a.lay.mF) * 17 ^ a.lay.dX * M),
          Nat.zero_le (2 ^ (17 * a.lay.mO) * 17 ^ a.lay.dZ * M)]

end Pieces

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
# Affine `hPts`, time half: the parameter tuples and the polylog atoms (`ModSr2LayAffineKindRamFrPtsHP13`)

Prefix `sr2lakhs`. `sr2lakhsPt`: the tuple at `(N, es)` (`ℓ = log₂ N + 1`, `κ = labS · labT`, the caps);
`sr2lakhsOk`: the tuples with `1 ≤ N`, `dom`. `sr2lakhs_atoms`: the polylog atoms `Sr2lakhrAt`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Pt

variable (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ)

/-- The tuple at `(N, es)`. -/
noncomputable def sr2lakhsPt (N : ℕ) (es : List ℕ) : Sr2lakhrA :=
  ⟨sr2lakLay L n η N es, Nat.log2 N + 1, (sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT,
    sr2lake8XR S η N es, sr2lake8XP S η N es, sr2lake8XJ S η N es⟩

/-- The valid tuples. -/
def sr2lakhsOk (a : Sr2lakhrA) : Prop :=
  ∃ (N : ℕ) (es : List ℕ), 1 ≤ N ∧ S.dom (es.map (srExchRate N)) ∧ a = sr2lakhsPt S L n η N es

variable {S L n η}

theorem sr2lakhs_ell (a : Sr2lakhrA) (ha : sr2lakhsOk S L n η a) : 1 ≤ a.ℓ := by
  obtain ⟨N, es, -, -, rfl⟩ := ha
  show 1 ≤ Nat.log2 N + 1
  omega

theorem sr2lakhs_kap (a : Sr2lakhrA) (ha : sr2lakhsOk S L n η a) : 1 ≤ a.κ := by
  obtain ⟨N, es, -, -, rfl⟩ := ha
  show 1 ≤ (sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT
  unfold Sr2lakLay.labS Sr2lakLay.labT
  exact Nat.one_le_iff_ne_zero.2 (by positivity)

theorem sr2lakhs_D {x : Sr2lakhrA → ℕ} {d : ℕ}
    (h : ∃ c e : ℕ, ∀ (N : ℕ) (es : List ℕ), 1 ≤ N → S.dom (es.map (srExchRate N)) →
      x (sr2lakhsPt S L n η N es) ≤ c * (Nat.log2 N + 1) ^ e *
        ((sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT) ^ d) :
    Sr2lakhrDD (sr2lakhsOk S L n η) d x := by
  obtain ⟨c, e, h⟩ := h
  refine ⟨c, e, fun a ha => ?_⟩
  obtain ⟨N, es, hN, hd, rfl⟩ := ha
  exact h N es hN hd

theorem sr2lakhs_D0 {x : Sr2lakhrA → ℕ} (c : ℕ)
    (h : ∀ (N : ℕ) (es : List ℕ), 1 ≤ N → S.dom (es.map (srExchRate N)) →
      x (sr2lakhsPt S L n η N es) ≤ c * (Nat.log2 N + 1)) :
    Sr2lakhrDD (sr2lakhsOk S L n η) 0 x :=
  sr2lakhs_D ⟨c, 1, fun N es hN hd => by simpa using h N es hN hd⟩

theorem sr2lakhs_Dcst {x : Sr2lakhrA → ℕ} (c : ℕ)
    (h : ∀ (N : ℕ) (es : List ℕ), 1 ≤ N → S.dom (es.map (srExchRate N)) →
      x (sr2lakhsPt S L n η N es) ≤ c) :
    Sr2lakhrDD (sr2lakhsOk S L n η) 0 x :=
  sr2lakhs_D0 c fun N es hN hd => (h N es hN hd).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

end Pt

section Atoms

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (n : ℕ) (hbw : 1 ≤ sr2lakBw L n) {η : ℚ}
  (hη : 0 < η) (hηm : η ≤ sr2lakEmax L)

include hk hL hbw hη hηm in
theorem sr2lakhs_nB {N : ℕ} {es : List ℕ} (hd : S.dom (es.map (srExchRate N))) :
    (sr2lakLay L n η N es).nB ≤ (2 + L.nb) * (Nat.log2 N + 1) := by
  have := sr2lakzw_nB_log hk hL n η N es hbw hη hηm hd
  nlinarith

include hk hL hbw hη hηm in
theorem sr2lakhs_tot (f : Sr2lakTy → ℕ) :
    Sr2lakhrDD (sr2lakhsOk S L n η) 0 fun a => a.lay.tot f := by
  refine sr2lakhs_D0 ((∑ j : Fin L.nb, f (sr2lakTy L n j)) * (2 + L.nb)) fun N es hN hd => ?_
  have h1 := sr2lakhp_tot_le hk hL n hbw hη hηm f N es
  have h2 := sr2lakhs_nB hk hL n hbw hη hηm hd
  show (sr2lakLay L n η N es).tot f ≤ _
  calc _ ≤ _ := h1
    _ ≤ (∑ j : Fin L.nb, f (sr2lakTy L n j)) * ((2 + L.nb) * (Nat.log2 N + 1)) :=
        Nat.mul_le_mul_left _ h2
    _ = _ := by ring

include hk hL hbw hη hηm in
theorem sr2lakhs_nB' :
    Sr2lakhrDD (sr2lakhsOk S L n η) 0 fun a => a.lay.nB :=
  sr2lakhs_D0 (2 + L.nb) fun N es hN hd => sr2lakhs_nB hk hL n hbw hη hηm hd

include hk hL hbw hη hηm in
theorem sr2lakhs_dX :
    Sr2lakhrDD (sr2lakhsOk S L n η) 0 fun a => a.lay.dX := by
  refine sr2lakhs_D0 (sr2lakzwWc L n * (2 + L.nb)) fun N es hN hd => ?_
  have hge := sr2lakzw_Wc_ge (L := L) n
  have h1 : (sr2lakLay L n η N es).dX ≤ sr2lakzwWc L n * (sr2lakLay L n η N es).nB :=
    sr2lakzw_blk_le L n η N es (sr2lakDXk L n) fun j => by have := hge j; omega
  have h2 := sr2lakhs_nB hk hL n hbw hη hηm hd
  show (sr2lakLay L n η N es).dX ≤ _
  calc _ ≤ _ := h1
    _ ≤ sr2lakzwWc L n * ((2 + L.nb) * (Nat.log2 N + 1)) := Nat.mul_le_mul_left _ h2
    _ = _ := by ring

include hk hL hbw hη hηm in
theorem sr2lakhs_dZ :
    Sr2lakhrDD (sr2lakhsOk S L n η) 0 fun a => a.lay.dZ := by
  refine sr2lakhs_D0 (sr2lakzwWc L n * (2 + L.nb)) fun N es hN hd => ?_
  have hge := sr2lakzw_Wc_ge (L := L) n
  have h1 : (sr2lakLay L n η N es).dZ ≤ sr2lakzwWc L n * (sr2lakLay L n η N es).nB :=
    sr2lakzw_blk_le L n η N es (sr2lakDZk L n) fun j => by have := hge j; omega
  have h2 := sr2lakhs_nB hk hL n hbw hη hηm hd
  show (sr2lakLay L n η N es).dZ ≤ _
  calc _ ≤ _ := h1
    _ ≤ sr2lakzwWc L n * ((2 + L.nb) * (Nat.log2 N + 1)) := Nat.mul_le_mul_left _ h2
    _ = _ := by ring

include hk hL hbw hη hηm in
theorem sr2lakhs_Rad :
    Sr2lakhrDD (sr2lakhsOk S L n η) 0 fun a => sr2lagRad a.lay := by
  refine sr2lakhs_Dcst (272 * Nat.factorial (∑ j : Fin L.nb,
    ((sr2lakTy L n j).nF + (sr2lakTy L n j).nO))) fun N es hN hd => ?_
  show sr2lagRad (sr2lakLay L n η N es) ≤ _
  unfold sr2lagRad
  refine Nat.mul_le_mul_left _ (Nat.factorial_le ?_)
  unfold Sr2lakLay.nmax
  refine sr2lakzw_foldr_max_le _ _ ?_
  intro x hx
  obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hx
  have hβ' : β < (sr2lakLay L n η N es).nB := List.mem_range.1 hβ
  have := sr2lakhp_ty_le (L := L) n (fun τ => τ.nF + τ.nO) N es (η := η) hβ'
  omega


include hk hL hbw hη hηm in
theorem sr2lakhs_NU :
    Sr2lakhrDD (sr2lakhsOk S L n η) 0 fun a => sr2lagNU (lay := a.lay) := by
  have h1 := sr2lakhs_dX hk hL n hbw hη hηm (S := S) (η := η)
  have h2 := sr2lakhs_tot hk hL n hbw hη hηm (S := S) (η := η) (·.sp)
  have hℓ := sr2lakhs_ell (S := S) (L := L) (n := n) (η := η)
  have hκ := sr2lakhs_kap (S := S) (L := L) (n := n) (η := η)
  refine sr2lakhrD_mono (g := fun a => a.lay.dX + a.lay.tot (·.sp)) ?_ ?_
  · exact sr2lakhrD_add hℓ hκ h1 h2
  · intro a _
    show a.lay.dX + a.lay.SP - a.lay.JT ≤ a.lay.dX + a.lay.tot (·.sp)
    have : a.lay.SP = a.lay.tot (·.sp) := rfl
    omega

/-- A polynomial-class function has logarithm `≤ c (log₂ N + 1)`. -/
theorem sr2lakhs_log {f : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ} (h : sr2lakhpP S η f) :
    ∃ c : ℕ, ∀ N es R J P, sr2lakhpOk S η N es R J P → Nat.log2 (f N es R J P) ≤ c * (Nat.log2 N + 1) := by
  obtain ⟨A, e, h⟩ := h
  refine ⟨Nat.log2 (A * 2 ^ e) + 1 + e, fun N es R J P hk => ?_⟩
  have hN := hk.1
  have h1 := h N es R J P hk
  have h2 : (N + 1) ^ e ≤ 2 ^ e * N ^ e := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
  have h3 : f N es R J P ≤ (A * 2 ^ e) * N ^ e :=
    h1.trans (by calc A * (N + 1) ^ e ≤ A * (2 ^ e * N ^ e) := Nat.mul_le_mul_left _ h2
                  _ = _ := by ring)
  have h4 := sr2lakec_log2_nat (A * 2 ^ e) e N _ h3
  nlinarith


include hk hL hset hF hbw hη hηm in
/-- **The polylog atoms.** -/
theorem sr2lakhs_atoms : Sr2lakhrAt (sr2lakhsOk S L n η) := by
  have A := sr2lakhp_atoms hk hL hset hF n hbw hη hηm
  have lg : ∀ {f : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ}, sr2lakhpP S η f →
      ∀ {x : Sr2lakhrA → ℕ}, (∀ N es, x (sr2lakhsPt S L n η N es) =
        Nat.log2 (f N es (sr2lake8XR S η N es) (sr2lake8XJ S η N es) (sr2lake8XP S η N es))) →
      Sr2lakhrDD (sr2lakhsOk S L n η) 0 x := fun {f} hf {x} hx => by
    obtain ⟨c, hc⟩ := sr2lakhs_log hf
    exact sr2lakhs_D0 c fun N es hN hd => by
      rw [hx]; exact hc N es _ _ _ ⟨hN, hd, le_rfl, le_rfl, le_rfl⟩
  have cst : ∀ {x : Sr2lakhrA → ℕ} (f : Sr2lakLay → ℕ),
      (∀ N es, x (sr2lakhsPt S L n η N es) = f (sr2lakLay L n η 0 [])) →
      Sr2lakhrDD (sr2lakhsOk S L n η) 0 x := fun {x} f hx =>
    sr2lakhs_Dcst (f (sr2lakLay L n η 0 [])) fun N es _ _ => (hx N es).le
  have a1 := A.P
  have a2 := A.labS
  have a3 := A.labT
  have a4 := A.R
  have a5 := A.dX
  exact
  { nB := sr2lakhs_nB' hk hL n hbw hη hηm
    nTy := cst (fun lay => lay.nTy) fun _ _ => rfl
    mF := sr2lakhs_tot hk hL n hbw hη hηm (·.nF)
    mO := sr2lakhs_tot hk hL n hbw hη hηm (·.nO)
    dX := sr2lakhs_dX hk hL n hbw hη hηm
    dZ := sr2lakhs_dZ hk hL n hbw hη hηm
    Rad := sr2lakhs_Rad hk hL n hbw hη hηm
    RHO := sr2lakhs_tot hk hL n hbw hη hηm (·.rho)
    RL := sr2lakhs_tot hk hL n hbw hη hηm (·.rl)
    US := sr2lakhs_tot hk hL n hbw hη hηm (·.uS)
    OS := sr2lakhs_tot hk hL n hbw hη hηm (·.oS)
    FS := sr2lakhs_tot hk hL n hbw hη hηm (·.fS)
    UT := sr2lakhs_tot hk hL n hbw hη hηm (·.uT)
    OT := sr2lakhs_tot hk hL n hbw hη hηm (·.oT)
    FT := sr2lakhs_tot hk hL n hbw hη hηm (·.fT)
    NU := sr2lakhs_NU hk hL n hbw hη hηm
    SP := sr2lakhs_tot hk hL n hbw hη hηm (·.sp)
    JT := sr2lakhs_tot hk hL n hbw hη hηm (·.nJ)
    FoK := cst (fun lay => sr2lakptFoK lay) fun _ _ => rfl
    LR := cst (fun lay => sr2lakptLR lay) fun _ _ => rfl
    NoK := cst (fun lay => sr2lakptNoK lay) fun _ _ => rfl
    LJ := cst (fun lay => sr2lakptLJ lay) fun _ _ => rfl
    lgR := lg A.R fun _ _ => rfl
    lgP := lg A.P fun _ _ => rfl
    lgJ := lg A.J fun _ _ => rfl
    lgPL := lg (f := fun N es R J P => (2 * P + 2) * (sr2lakLay L n η N es).labS)
      (by have := A.P; have := A.labS; hpt) fun _ _ => rfl
    lgRT := lg (f := fun N es R J P => (2 * R + 2) * (sr2lakLay L n η N es).labT)
      (by have := A.R; have := A.labT; hpt) fun _ _ => rfl
    lgB := lg (sr2lakhp_aB hk hL n hbw hη hηm A) fun _ _ => rfl
    UK := cst (fun lay => sr2lakptUK lay) fun _ _ => rfl
    P0K := cst (fun lay => sr2lakptP0K lay) fun _ _ => rfl
    LnK := cst (fun lay => sr2lakptLnK lay.nTy lay.tys) fun _ _ => rfl
    lgDX := lg (f := fun N es R J P => 256 * (sr2lakLay L n η N es).dX)
      (by have := A.dX; hpt) fun _ _ => rfl
    LMu := cst (fun lay => (sr2lakptUMT lay).length) fun _ _ => rfl
    LOu := cst (fun lay => (sr2lakptUOT lay).length) fun _ _ => rfl
    LMp := cst (fun lay => (sr2lakptP0MT lay).length) fun _ _ => rfl
    LOp := cst (fun lay => (sr2lakptP0OT lay).length) fun _ _ => rfl }

end Atoms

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
# Affine `hPts`, time half: the key-size atoms (`ModSr2LayAffineKindRamFrPtsHP14`)

Prefix `sr2lakhs`. `Xc ≲ ℓ^e κ`, `Xp ≲ ℓ^e κ`, `Xm ≲ ℓ^e` for `κ = labS · labT`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section K

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (n : ℕ) (hbw : 1 ≤ sr2lakBw L n) {η : ℚ}
  (hη : 0 < η) (hηm : η ≤ sr2lakEmax L)

theorem sr2lakhs_labS_kap : Sr2lakhrDD (sr2lakhsOk S L n η) 1 fun a => a.lay.labS :=
  sr2lakhrD_kap fun a ha => by
    have := sr2lakhs_ell a ha
    obtain ⟨N, es, -, -, rfl⟩ := ha
    show (sr2lakLay L n η N es).labS ≤ (sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT
    unfold Sr2lakLay.labS Sr2lakLay.labT
    exact Nat.le_mul_of_pos_right _ (by positivity)

theorem sr2lakhs_labT_kap : Sr2lakhrDD (sr2lakhsOk S L n η) 1 fun a => a.lay.labT :=
  sr2lakhrD_kap fun a ha => by
    obtain ⟨N, es, -, -, rfl⟩ := ha
    show (sr2lakLay L n η N es).labT ≤ (sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT
    unfold Sr2lakLay.labS Sr2lakLay.labT
    exact Nat.le_mul_of_pos_left _ (by positivity)


include hk hL hbw hη hηm in
theorem sr2lakhs_ND : Sr2lakhrDD (sr2lakhsOk S L n η) 1 fun a => sr2lagND a.lay := by
  have hℓ := sr2lakhs_ell (S := S) (L := L) (n := n) (η := η)
  have hκ := sr2lakhs_kap (S := S) (L := L) (n := n) (η := η)
  have t1 := sr2lakhs_tot hk hL n hbw hη hηm (S := S) (η := η) (·.nF)
  have t2 := sr2lakhs_tot hk hL n hbw hη hηm (S := S) (η := η) (·.rho)
  have t3 := sr2lakhs_tot hk hL n hbw hη hηm (S := S) (η := η) (·.ap)
  have t4 := sr2lakhs_tot hk hL n hbw hη hηm (S := S) (η := η) (·.sp)
  have t5 := sr2lakhs_tot hk hL n hbw hη hηm (S := S) (η := η) (·.rl)
  have t6 := sr2lakhs_tot hk hL n hbw hη hηm (S := S) (η := η) (·.tp)
  have t7 := sr2lakhs_tot hk hL n hbw hη hηm (S := S) (η := η) (·.rt)
  have t8 := sr2lakhs_tot hk hL n hbw hη hηm (S := S) (η := η) (fun τ => 1 + τ.nF)
  have t9 := sr2lakhs_tot hk hL n hbw hη hηm (S := S) (η := η) (fun τ => 2 ^ (τ.ap + τ.tp) * (1 + τ.nO))
  have a1 := sr2lakhs_dX hk hL n hbw hη hηm (S := S) (η := η)
  have a2 := sr2lakhs_dZ hk hL n hbw hη hηm (S := S) (η := η)
  have a3 := sr2lakhs_labS_kap (S := S) (L := L) (n := n) (η := η)
  refine sr2lakhrD_mono (g := fun a => a.lay.tot (·.nF) * a.lay.dX +
    a.lay.tot (·.rho) * (a.lay.dX + a.lay.dZ + (a.lay.tot (·.ap) + a.lay.tot (·.sp) + a.lay.tot (·.rl)) +
      (a.lay.tot (·.tp) + a.lay.tot (·.rt))) + a.lay.tot (·.sp) * a.lay.dX +
    a.lay.labS * a.lay.tot (fun τ => 1 + τ.nF) +
    a.lay.tot (fun τ => 2 ^ (τ.ap + τ.tp) * (1 + τ.nO))) ?_ (fun a _ => le_of_eq rfl)
  hdmc

include hk hL hset hF hbw hη hηm in
theorem sr2lakhs_K : Sr2lakhrAtK (sr2lakhsOk S L n η) := by
  have hℓ := sr2lakhs_ell (S := S) (L := L) (n := n) (η := η)
  have hκ := sr2lakhs_kap (S := S) (L := L) (n := n) (η := η)
  have A := sr2lakhs_atoms hk hL hset hF n hbw hη hηm
  cases A
  have cst : ∀ (f : Sr2lakLay → ℕ), (∀ N es, f (sr2lakLay L n η N es) = f (sr2lakLay L n η 0 [])) →
      Sr2lakhrDD (sr2lakhsOk S L n η) 0 fun a => f a.lay := fun f hf =>
    sr2lakhs_Dcst (f (sr2lakLay L n η 0 [])) fun N es _ _ => (hf N es).le
  have hAP : Sr2lakhrDD (sr2lakhsOk S L n η) 0 fun a => a.lay.AP :=
    sr2lakhs_tot hk hL n hbw hη hηm (·.ap)
  have hTP : Sr2lakhrDD (sr2lakhsOk S L n η) 0 fun a => a.lay.TP :=
    sr2lakhs_tot hk hL n hbw hη hηm (·.tp)
  have hRT : Sr2lakhrDD (sr2lakhsOk S L n η) 0 fun a => a.lay.RT :=
    sr2lakhs_tot hk hL n hbw hη hηm (·.rt)
  have hND := sr2lakhs_ND hk hL n hbw hη hηm (S := S) (η := η)
  have c1 := cst (fun lay => sr2lakptP1TK lay) fun _ _ => rfl
  have c2 := cst (fun lay => sr2lakptKbK lay) fun _ _ => rfl
  have hXc : Sr2lakhrDD (sr2lakhsOk S L n η) 1 fun a => sr2lakptPTXc a.lay := by
    simp only [sr2lakptPTXc, sr2lakptP3K, sr2lakptKbCapT, sr2lakptP3dL, Sr2lakLay.dIn, sr2lakptPMK]
    hdmc
  have hXm : Sr2lakhrDD (sr2lakhsOk S L n η) 0 fun a => sr2lakptPTXm a.lay := by
    simp only [sr2lakptPTXm, sr2lakptP3K, sr2lakptKbCapT, sr2lakptP3dL, Sr2lakLay.dIn, sr2lakptPMK]
    hdmc
  have lS := sr2lakhs_labS_kap (S := S) (L := L) (n := n) (η := η)
  have lT := sr2lakhs_labT_kap (S := S) (L := L) (n := n) (η := η)
  have kk : Sr2lakhrDD (sr2lakhsOk S L n η) 1 fun a => a.lay.labS * a.lay.labT :=
    sr2lakhrD_kap fun a ha => by
      obtain ⟨N, es, -, -, rfl⟩ := ha
      exact le_rfl
  refine ⟨hXc, ?_, hXm⟩
  simp only [sr2lakptPTXp]
  hdmc

end K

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
# Affine `hPts`, time half: the real-analytic step (`ModSr2LayAffineKindRamFrPtsHP15`)

Prefix `sr2lakhu`. `sr2lakhu_real`: from the `ℕ`-level shape `T ≤ c ℓ^e (R P κ³ + R J + NCX + NOZ + 1)` and the rpow bounds of
the factors, `T ≤ C (log N + 1)^e N^Ex`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lakhu_real (c e : ℕ) {N T R P J κ ℓ NCX NOZ : ℕ} (hN : 1 ≤ N)
    (hT : T ≤ c * ℓ ^ e * (R * P * κ ^ 3 + R * J + NCX + NOZ + 1))
    (hℓ : (ℓ : ℝ) ≤ 2 * (Real.log N + 1)) {r1 r2 r3 r4 r5 r6 Ex : ℚ} {Ck C5 C6 : ℝ}
    (hCk : 0 ≤ Ck) (hC5 : 0 ≤ C5) (hC6 : 0 ≤ C6)
    (hR : (R : ℝ) ≤ (N : ℝ) ^ (r1 : ℝ)) (hP : (P : ℝ) ≤ (N : ℝ) ^ (r2 : ℝ))
    (hJ : (J : ℝ) ≤ (N : ℝ) ^ (r3 : ℝ))
    (hκ : (κ : ℝ) ≤ Ck * (N : ℝ) ^ (r4 : ℝ)) (hX : (NCX : ℝ) ≤ C5 * (N : ℝ) ^ (r5 : ℝ))
    (hZ : (NOZ : ℝ) ≤ C6 * (N : ℝ) ^ (r6 : ℝ))
    (e1 : r1 + r2 + 3 * r4 ≤ Ex) (e2 : r1 + r3 ≤ Ex) (e3 : 0 ≤ Ex) (e5 : r5 ≤ Ex) (e6 : r6 ≤ Ex) :
    (T : ℝ) ≤ sr2lcPow ((c : ℝ) * 2 ^ e * (Ck ^ 3 + 1 + C5 + C6 + 1)) e N Ex := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hlam : (1 : ℝ) ≤ Real.log N + 1 := by
    have := Real.log_nonneg hN1; linarith
  have mono : ∀ r : ℚ, r ≤ Ex → (N : ℝ) ^ (r : ℝ) ≤ (N : ℝ) ^ (Ex : ℝ) := fun r hr =>
    Real.rpow_le_rpow_of_exponent_le hN1 (by exact_mod_cast hr)
  set M : ℝ := (N : ℝ) ^ (Ex : ℝ) with hM
  have hM1 : 1 ≤ M := Real.one_le_rpow hN1 (by exact_mod_cast e3)
  have hMpos : 0 < M := by linarith
  have hRn : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hPn : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hJn : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hκn : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have hnn : ∀ r : ℚ, (0 : ℝ) ≤ (N : ℝ) ^ (r : ℝ) := fun r => Real.rpow_nonneg hN0.le _
  -- κ^3
  have hκ3 : (κ : ℝ) ^ 3 ≤ Ck ^ 3 * (N : ℝ) ^ ((3 * r4 : ℚ) : ℝ) := by
    calc (κ : ℝ) ^ 3 ≤ (Ck * (N : ℝ) ^ (r4 : ℝ)) ^ 3 := pow_le_pow_left₀ hκn hκ 3
      _ = Ck ^ 3 * ((N : ℝ) ^ (r4 : ℝ)) ^ 3 := by ring
      _ = _ := by
        have : ((N : ℝ) ^ (r4 : ℝ)) ^ 3 = (N : ℝ) ^ ((3 * r4 : ℚ) : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; push_cast; ring_nf
        rw [this]
  have t1 : (R : ℝ) * P * κ ^ 3 ≤ Ck ^ 3 * M := by
    calc (R : ℝ) * P * κ ^ 3 ≤ (N : ℝ) ^ (r1 : ℝ) * (N : ℝ) ^ (r2 : ℝ) *
          (Ck ^ 3 * (N : ℝ) ^ ((3 * r4 : ℚ) : ℝ)) :=
          mul_le_mul (mul_le_mul hR hP hPn (hnn _)) hκ3 (by positivity) (by positivity)
      _ = Ck ^ 3 * (N : ℝ) ^ ((r1 + r2 + 3 * r4 : ℚ) : ℝ) := by
          rw [mul_comm (Ck ^ 3), ← mul_assoc, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
          push_cast; ring_nf
      _ ≤ Ck ^ 3 * M := mul_le_mul_of_nonneg_left (mono _ e1) (by positivity)
  have t2 : (R : ℝ) * J ≤ M := by
    calc (R : ℝ) * J ≤ (N : ℝ) ^ (r1 : ℝ) * (N : ℝ) ^ (r3 : ℝ) := mul_le_mul hR hJ hJn (hnn _)
      _ = (N : ℝ) ^ ((r1 + r3 : ℚ) : ℝ) := by rw [← Real.rpow_add hN0]; push_cast; ring_nf
      _ ≤ M := mono _ e2
  have t3 : (NCX : ℝ) ≤ C5 * M := hX.trans (mul_le_mul_of_nonneg_left (mono _ e5) hC5)
  have t4 : (NOZ : ℝ) ≤ C6 * M := hZ.trans (mul_le_mul_of_nonneg_left (mono _ e6) hC6)
  have hsum : ((R * P * κ ^ 3 + R * J + NCX + NOZ + 1 : ℕ) : ℝ) ≤ (Ck ^ 3 + 1 + C5 + C6 + 1) * M := by
    push_cast
    nlinarith
  have hℓe : ((ℓ ^ e : ℕ) : ℝ) ≤ 2 ^ e * (Real.log N + 1) ^ e := by
    push_cast
    calc (ℓ : ℝ) ^ e ≤ (2 * (Real.log N + 1)) ^ e := pow_le_pow_left₀ (Nat.cast_nonneg _) hℓ e
      _ = _ := by rw [mul_pow]
  have hTr : (T : ℝ) ≤ (c : ℝ) * ((ℓ ^ e : ℕ) : ℝ) * ((R * P * κ ^ 3 + R * J + NCX + NOZ + 1 : ℕ) : ℝ) := by
    exact_mod_cast hT
  unfold sr2lcPow
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  calc (T : ℝ) ≤ (c : ℝ) * ((ℓ ^ e : ℕ) : ℝ) * ((R * P * κ ^ 3 + R * J + NCX + NOZ + 1 : ℕ) : ℝ) := hTr
    _ ≤ (c : ℝ) * (2 ^ e * (Real.log N + 1) ^ e) * ((Ck ^ 3 + 1 + C5 + C6 + 1) * M) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hℓe hc0) hsum (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [hM]; ring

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
# Affine `hPts`, time half: input (T) (`ModSr2LayAffineKindRamFrPtsHP16`)

Prefix `sr2lakhv`. `sr2lakhv_T`: `Sr2lake2Cost S L n (fun η N es => sr2lakptCTime sr2lakhpX (XR) (XP) (XJ) (lay))`.
-/

namespace APSPResearch.Modular.SharedRows

section T

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (n : ℕ) (hbw : 1 ≤ sr2lakBw L n)
  (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)

include hk hL hset hF hbw hbig in
/-- **Input (T)**: the time of the point-data core at the caps is a cost. -/
theorem sr2lakhv_T : Sr2lake2Cost S L n fun η N es => sr2lakptCTime sr2lakhpX (sr2lake8XR S η N es)
    (sr2lake8XP S η N es) (sr2lake8XJ S η N es) (sr2lakLay L n η N es) := by
  intro η hη hηm
  have A := sr2lakhs_atoms hk hL hset hF n hbw hη hηm
  have K := sr2lakhs_K hk hL hset hF n hbw hη hηm
  obtain ⟨c, e, hmain⟩ := sr2lakhr_main (sr2lakhs_ell (S := S) (L := L) (n := n) (η := η))
    (sr2lakhs_kap (S := S) (L := L) (n := n) (η := η)) A K
  have hδ := sr2laksg_del_pos hk hL
  have hq0 : 0 ≤ η / sr2lnksDel L := by positivity
  have hKη := sr2lakrk_Kη hk hL n hη.le
  have hsA : 0 ≤ (∑ j, |(L.blk j).s.R|) * (η / sr2lnksDel L) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hq0
  have e1 : (16 + ∑ j, |(L.blk j).s.R|) * (η / sr2lnksDel L) =
      16 * (η / sr2lnksDel L) + (∑ j, |(L.blk j).s.R|) * (η / sr2lnksDel L) := by ring
  rw [e1] at hKη
  have hσ := sr2LSlack_pos
  refine ⟨1, (c : ℝ) * 2 ^ e * ((4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) *
      ((∑ j, sr2stBlockK (L.blk j) : ℚ) : ℝ))) ^ 3 + 1 + sr2lakhqC L n + sr2lakhqC L n + 1), e,
    by unfold sr2lakhqC; positivity, fun N es hN hdom => ?_⟩
  set xs := es.map (srExchRate N) with hxs
  obtain ⟨parent, t, ht0, hinv⟩ := hset xs hdom
  have i1 := hinv.X_nonneg; have i2 := hinv.X_le; have i3 := hinv.G_nonneg; have i4 := hinv.G_lt
  have i5 := hinv.dk; have i6 := hinv.k_pos; have i7 := hinv.d_pos; have i8 := hinv.w_lt
  have i9 := hinv.A_gt; have i10 := hinv.B_gt; have i11 := hinv.RXG; have i12 := hinv.w_le
  have hm : sr2lakptCTime sr2lakhpX (sr2lake8XR S η N es) (sr2lake8XP S η N es) (sr2lake8XJ S η N es)
      (sr2lakLay L n η N es) ≤ c * (Nat.log2 N + 1) ^ e *
      (sr2lake8XR S η N es * sr2lake8XP S η N es *
          ((sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT) ^ 3 +
        sr2lake8XR S η N es * sr2lake8XJ S η N es + 2 ^ (17 * (sr2lakLay L n η N es).mF) *
          17 ^ (sr2lakLay L n η N es).dX + 2 ^ (17 * (sr2lakLay L n η N es).mO) *
          17 ^ (sr2lakLay L n η N es).dZ + 1) := hmain (sr2lakhsPt S L n η N es) ⟨N, es, hN, hdom, rfl⟩
  have hlg : (((Nat.log2 N + 1 : ℕ)) : ℝ) ≤ 2 * (Real.log N + 1) := by
    have := sr2lakec_log_le hN
    push_cast; exact this
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have key := sr2lakec_key hk hL n hbig hη hηm hN hdom
  have hX := sr2lakhq_NCX hk hL n η N es hset hF hbig hη hηm hN hdom
  have hZ := sr2lakhq_NOZ hk hL n η N es hset hF hbig hη hηm hN hdom
  have hr0 : (0 : ℚ) ≤ (S.st xs).R + η := by
    have := hinv.RXG; have := hinv.X_le; have := hinv.G_lt; have := hinv.w_lt; linarith
  have hr3 : (0 : ℚ) ≤ (S.st xs).B - (S.st xs).G + η := by
    have := hinv.B_gt; have := hinv.G_lt; have := hinv.w_lt; linarith
  have hr2 : (0 : ℚ) ≤ (S.st xs).B - S.w xs + η := by
    have := hinv.B_gt; have := hinv.w_lt; linarith
  have hR := (Nat.cast_le (α := ℝ)).2 (le_refl (sr2lake8XR S η N es)) |>.trans
    (srExpSizeExact_le_rpow hN hr0)
  have hP := (Nat.cast_le (α := ℝ)).2 (le_refl (sr2lake8XP S η N es)) |>.trans
    (srExpSizeExact_le_rpow hN hr2)
  have hJ := (Nat.cast_le (α := ℝ)).2 (le_refl (sr2lake8XJ S η N es)) |>.trans
    (srExpSizeExact_le_rpow hN hr3)
  have hκ : (((sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT : ℕ) : ℝ) ≤
      (4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2stBlockK (L.blk j) : ℚ) : ℝ))) *
        (N : ℝ) ^ (((L.k xs + η / sr2lnksDel L : ℚ)) : ℝ) := by
    have h1 : (((sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT : ℕ) : ℝ) ≤
        ((((sr2lakLay L n η N es).labS * (sr2lakLay L n η N es).labT *
          17 ^ (sr2lakLay L n η N es).dX * 17 ^ (sr2lakLay L n η N es).dZ : ℕ)) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right _ (by positivity) |>.trans
        (Nat.le_mul_of_pos_right _ (by positivity))
    refine h1.trans (key.trans ?_)
    simp only [sr2lcPow, pow_zero, mul_one]; exact le_rfl
  have hX' : (((2 ^ (17 * (sr2lakLay L n η N es).mF) * 17 ^ (sr2lakLay L n η N es).dX : ℕ)) : ℝ) ≤
      sr2lakhqC L n * (N : ℝ) ^ ((((sr2fsF (S.st xs) - S.d xs + 3 * (η / sr2lnksDel L) : ℚ)) : ℝ)) := by
    push_cast; push_cast at hX; exact hX
  have hZ' : (((2 ^ (17 * (sr2lakLay L n η N es).mO) * 17 ^ (sr2lakLay L n η N es).dZ : ℕ)) : ℝ) ≤
      sr2lakhqC L n * (N : ℝ) ^ ((((sr2fsF (S.st xs) - S.d xs + 3 * (η / sr2lnksDel L) : ℚ)) : ℝ)) := by
    push_cast; push_cast at hZ; exact hZ
  have hCk : 0 ≤ 4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2stBlockK (L.blk j) : ℚ) : ℝ)) := by positivity
  have hCq : 0 ≤ sr2lakhqC L n := by unfold sr2lakhqC; positivity
  have fin := sr2lakhu_real c e hN hm hlg hCk hCq hCq hR hP hJ hκ hX' hZ'
    (r1 := (S.st xs).R + η) (r2 := (S.st xs).B - S.w xs + η) (r3 := (S.st xs).B - (S.st xs).G + η)
    (r4 := L.k xs + η / sr2lnksDel L) (r5 := sr2fsF (S.st xs) - S.d xs + 3 * (η / sr2lnksDel L))
    (r6 := sr2fsF (S.st xs) - S.d xs + 3 * (η / sr2lnksDel L))
    (Ex := sr2fsF (S.st xs) - S.d xs + sr2lakKη L n * η)
    (by
      unfold sr2fsF
      linarith)
    (by
      unfold sr2fsF
      linarith)
    (by
      unfold sr2fsF
      linarith)
    (by nlinarith)
    (by nlinarith)
  exact fin

end T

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
# `sr2lake2_fr` (D): the cost of the time at the caps (`ModSr2LayAffineKindRamFrDoneH29`)

Prefix `sr2lakrfdH`. `Cnt1 = XR XP + XR XJ + XJ + 1` is within the budget `6 N^r`, and
`CE · Cnt1 · ν^12` is a cost.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

section Cnt

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
theorem sr2lakrfdH_cnt1 (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) {η : ℚ} (hη : 0 < η)
    (hηm : η ≤ sr2lakEmax L) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    ((sr2lake8XR S η N es * sr2lake8XP S η N es + sr2lake8XR S η N es * sr2lake8XJ S η N es +
        sr2lake8XJ S η N es + 1 : ℕ) : ℝ) ≤
      sr2lcPow 6 0 N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
        sr2lakKη L n * η) := by
  have hc := sr2lakec_counts hk hL hset hη hηm hN hdom (numR := sr2lake8XR S η N es)
    (numJ := sr2lake8XJ S η N es) (nP := sr2lake8XP S η N es) le_rfl le_rfl le_rfl
  have hr := sr2lake8_r_nonneg (L := L) n hset hdom η hη
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set xs := es.map (srExchRate N) with hxs
  obtain ⟨parent, t, ht0, hinv⟩ := hset xs hdom
  have hJ : (sr2lake8XJ S η N es : ℝ) ≤ (N : ℝ) ^ ((sr2fsF (S.st xs) - S.d xs : ℚ) : ℝ) := by
    have hσ := sr2LSlack_pos
    have hη1 := sr2lakec_emax_le hk hL
    have h3' := hF _ hdom
    have hd := hinv.d_pos
    have h1 := hinv.dk; have h2 := hinv.w_lt; have h3 := hinv.A_gt; have h4 := hinv.B_gt
    have h5 := hinv.RXG; have h6 := hinv.X_le; have h7 := hinv.G_lt; have h8 := hinv.G_nonneg
    have h9 := hinv.X_nonneg
    have h11 := hinv.k_pos
    have hσ1 : sr2LSlack ≤ 1 / 1000 := by sr2_slack
    have hr2 : (sr2lake8XJ S η N es : ℝ) ≤ (N : ℝ) ^ (((S.st xs).B - (S.st xs).G + η : ℚ) : ℝ) :=
      srExpSizeExact_le_rpow hN (by linarith)
    refine hr2.trans (Real.rpow_le_rpow_of_exponent_le hN1 ?_)
    have hFe : sr2fsF (S.st xs) - S.d xs = (S.st xs).R + (S.st xs).A + (S.st xs).B - S.d xs := rfl
    exact_mod_cast (show ((S.st xs).B - (S.st xs).G + η : ℚ) ≤ sr2fsF (S.st xs) - S.d xs by
      rw [hFe]; linarith)
  have hmono : (N : ℝ) ^ ((sr2fsF (S.st xs) - S.d xs : ℚ) : ℝ) ≤
      (N : ℝ) ^ ((sr2fsF (S.st xs) - S.d xs + sr2lakKη L n * η : ℚ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by
      have : (0 : ℚ) ≤ (sr2lakKη L n : ℚ) * η := by positivity
      exact_mod_cast (by linarith : (sr2fsF (S.st xs) - S.d xs : ℚ) ≤
        sr2fsF (S.st xs) - S.d xs + sr2lakKη L n * η))
  have hone : (1 : ℝ) ≤ (N : ℝ) ^ ((sr2fsF (S.st xs) - S.d xs + sr2lakKη L n * η : ℚ) : ℝ) :=
    Real.one_le_rpow hN1 (by exact_mod_cast hr)
  unfold sr2lcPow at hc ⊢
  simp only [pow_zero, mul_one] at hc ⊢
  push_cast
  have e1 : (sr2lake8XR S η N es : ℝ) * sr2lake8XP S η N es +
      sr2lake8XR S η N es * sr2lake8XJ S η N es + sr2lake8XJ S η N es + 1 ≤
      (sr2lake8XR S η N es * sr2lake8XP S η N es + sr2lake8XR S η N es * sr2lake8XJ S η N es +
        sr2lake8XP S η N es + sr2lake8XR S η N es : ℝ) + sr2lake8XJ S η N es + 1 := by
    have : (0 : ℝ) ≤ sr2lake8XP S η N es := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ sr2lake8XR S η N es := Nat.cast_nonneg _
    linarith
  push_cast at hc hJ hmono hone
  linarith [hc, hJ, hmono, hone, e1]

end Cnt

section Cost2

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
/-- `C0 · Cnt1 · ν^12` is a cost. -/
theorem sr2lakrfdH_E_cost (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (C0 : ℕ) {η : ℚ}
    (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) :
    ∃ (N0 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ (N : ℕ) (es : List ℕ), N0 ≤ N →
      S.dom (es.map (srExchRate N)) →
      ((C0 * ((sr2lake8XR S η N es * sr2lake8XP S η N es + sr2lake8XR S η N es * sr2lake8XJ S η N es +
        sr2lake8XJ S η N es + 1) * (Nat.log2 N + 1) ^ 12) : ℕ) : ℝ) ≤
        sr2lcPow C K N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
          sr2lakKη L n * η) := by
  refine ⟨1, C0 * (6 * 2 ^ 12), 0 + 1 * 12, by positivity, fun N es hN hdom => ?_⟩
  have hx := sr2lakrfdH_cnt1 hk hL n hset hF hη hηm hN hdom
  have hy : ((Nat.log2 N + 1 : ℕ) : ℝ) ≤ 2 * (Real.log (N : ℝ) + 1) ^ 1 := by
    rw [pow_one]; push_cast; exact sr2lakec_log_le hN
  have := sr2lake8_pow_mulpow (c := 12) hx hy hN
  push_cast at this ⊢
  unfold sr2lcPow at this ⊢
  have hC : (0 : ℝ) ≤ C0 := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_left this hC
  refine h2.trans (le_of_eq ?_)
  ring

end Cost2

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
# `sr2lake2_fr` (D): `Sr2lake2Cost` of the frame writer (`ModSr2LayAffineKindRamFrDoneH30`)

Prefix `sr2lakrfdH`. `sr2lakrfdH_cost`: the time `sr2lakrfdHTfr` is a cost.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-- A conditionally smaller time is a cost. -/
theorem sr2lakrfdH_cost_of_le {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ}
    {T1 T2 : ℚ → ℕ → List ℕ → ℕ} (h1 : Sr2lake2Cost S L n T1)
    (h : ∀ η : ℚ, 0 < η → η ≤ sr2lakEmax L → ∀ (N : ℕ) (es : List ℕ), 1 ≤ N →
      S.dom (es.map (srExchRate N)) → T2 η N es ≤ T1 η N es) : Sr2lake2Cost S L n T2 := by
  intro η hη hηm
  obtain ⟨N1, C1, K1, hC1, h1⟩ := h1 η hη hηm
  exact ⟨max N1 1, C1, K1, hC1, fun N es hN hdom =>
    (Nat.cast_le.2 (h η hη hηm N es (le_trans (le_max_right _ _) hN) hdom)).trans
      (h1 N es (le_trans (le_max_left _ _) hN) hdom)⟩

open Classical in
theorem sr2lakrfdH_cost {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbw : 1 ≤ sr2lakBw L n) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    (hn : 0 < sr2lakNw L n) (QL : Sr2lake0LayW S L n) (X : Sr2lakptExt)
    (Cpf : ℚ → ℕ → ℕ) (hCpf : ∀ η : ℚ, 0 < η → η ≤ sr2lakEmax L → Sr2lakrvPB (Cpf η))
    (TP : ℚ → ℕ → List ℕ → ℕ) (hTP : Sr2lake2Cost S L n TP) :
    Sr2lake2Cost S L n (fun η N es => sr2lakrfdHTfr S L n η X (Cpf η) QL.T TP N es) := by
  -- the constants `(A, e)` of the polynomial bounds
  let AE : ℚ → ℕ × ℕ := fun η =>
    if h : 0 < η ∧ η ≤ sr2lakEmax L then
      ⟨Classical.choose (sr2lakrfdH_pb_M L n η (hCpf η h.1 h.2)),
        Classical.choose (Classical.choose_spec (sr2lakrfdH_pb_M L n η (hCpf η h.1 h.2)))⟩
    else (0, 0)
  have hAE : ∀ η : ℚ, 0 < η → η ≤ sr2lakEmax L → ∀ N, sr2lakrfdHM L n η (Cpf η) N ≤
      (AE η).1 * (N + 1) ^ (AE η).2 := by
    intro η hη hηm
    have h : 0 < η ∧ η ≤ sr2lakEmax L := ⟨hη, hηm⟩
    simp only [AE, dif_pos h]
    exact Classical.choose_spec (Classical.choose_spec (sr2lakrfdH_pb_M L n η (hCpf η h.1 h.2)))
  let Cq : ℚ → ℕ := fun η => ⌈1 + η / sr2lnksDel L⌉₊ + L.nb + 1500 * ((AE η).1 + (AE η).2 + 2) ^ 2
  let Ef : ℚ → ℕ → List ℕ → ℕ := fun η N es =>
    sr2lakrfdHCE L n (sr2lakLay L n 0 0 []) (Cq η) *
      ((sr2lake8XR S η N es * sr2lake8XP S η N es + sr2lake8XR S η N es * sr2lake8XJ S η N es +
        sr2lake8XJ S η N es + 1) * (Nat.log2 N + 1) ^ 12)
  have hE : Sr2lake2Cost S L n Ef := by
    intro η hη hηm
    obtain ⟨N0, C, K, hC, h⟩ := sr2lakrfdH_E_cost hk hL n hset hF
      (sr2lakrfdHCE L n (sr2lakLay L n 0 0 []) (Cq η)) hη hηm
    exact ⟨N0, C, K, hC, h⟩
  have hsum := sr2lake8_cost_add (sr2lake8_cost_add (sr2lake8_cost_layw hk hL n hset hbw hbig QL) hTP) hE
  refine sr2lakrfdH_cost_of_le hsum ?_
  intro η hη hηm N es hN hdom
  have := sr2lakrfdH_Tfr_le hk hL n hbw hn hη X (Cpf η) (hAE η hη hηm) QL.T TP hN hdom
  exact this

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
# `sr2lake2_fr` (D): the final package (`ModSr2LayAffineKindRamFrDoneH31`)

Prefix `sr2lakrfdH`. `sr2lakrfdH_big`: `1 <= bw`, `24 <= bw sigma`, `13 <= (bp - bw) sigma`,
`0 < nw` for large `n`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

section Big

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)

include hk hL in
theorem sr2lakrfdH_big : ∃ n0, ∀ n ≥ n0, 1 ≤ sr2lakBw L n ∧
    (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack ∧
    (13 : ℚ) ≤ ((sr2lakBp L n : ℚ) - sr2lakBw L n) * sr2LSlack ∧ 0 < sr2lakNw L n := by
  obtain ⟨n1, h1⟩ := sr2lakzw_bw24 hk hL
  obtain ⟨n2, h2⟩ := sr2lakrk_bw_ge hk hL 1
  have hD := sr2lakrk_D_two hk hL
  have hσ := sr2LSlack_pos
  refine ⟨max n1 (max n2 (sr2lakD L * ⌈13 / sr2LSlack⌉₊)), fun n hn => ?_⟩
  have hn1 : n ≥ n1 := le_trans (le_max_left _ _) hn
  have hn2 : n ≥ n2 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : n ≥ sr2lakD L * ⌈13 / sr2LSlack⌉₊ :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hbw := h2 n hn2
  have h24 := h1 n hn1
  have hnw : 0 < sr2lakNw L n := by
    rcases Nat.eq_zero_or_pos (sr2lakNw L n) with h | h
    · have : sr2lakBw L n = 0 := by unfold sr2lakBw sr2lakBp; rw [h, zero_mul]
      omega
    · exact h
  refine ⟨hbw, ?_, ?_, hnw⟩
  · have : (24 : ℚ) ≤ _ := h24
    linarith
  · have hq : ⌈13 / sr2LSlack⌉₊ ≤ n / sr2lakD L := by
      rw [Nat.le_div_iff_mul_le (by omega)]; rw [mul_comm]; exact hn3
    have hdiff : (sr2lakBp L n : ℚ) - sr2lakBw L n = ((n / sr2lakD L : ℕ) : ℚ) *
        ((sr2lakM L * sr2lakQ L : ℕ) : ℚ) := by
      have e : sr2lakBw L n = sr2lakNw L n * (sr2lakM L * sr2lakQ L) := rfl
      have e2 : sr2lakBp L n = n * (sr2lakM L * sr2lakQ L) := rfl
      have hle : n / sr2lakD L ≤ n := Nat.div_le_self _ _
      have e3 : sr2lakNw L n = n - n / sr2lakD L := rfl
      rw [e, e2, e3]
      push_cast [Nat.cast_sub hle]
      ring
    have hMQ : (1 : ℚ) ≤ ((sr2lakM L * sr2lakQ L : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_pos (sr2lakM_pos L) (sr2lakQ_pos L)
    have h3 : 13 / sr2LSlack ≤ ((n / sr2lakD L : ℕ) : ℚ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hq)
    rw [div_le_iff₀ hσ] at h3
    have h4 : (0 : ℚ) ≤ ((n / sr2lakD L : ℕ) : ℚ) := Nat.cast_nonneg _
    rw [hdiff]
    nlinarith

end Big

open Classical in
theorem sr2lake2_fr_done_of (S : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m)
    (hF : Sr2StepFBound S) (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S)
    (hPts : ∃ n0, ∀ n ≥ n0, Sr2lakBig L n → ∃ X : Sr2lakptExt, Sr2lakptExtOK X ∧
      Sr2lake9PtB S L n X) :
    ∃ n0, ∀ n ≥ n0, Sr2lakBig L n → Nonempty (Sr2lake2Pkg S L n (sr2lake2FrF S L n)) := by
  obtain ⟨n2, h2⟩ := hPts
  obtain ⟨n3, h3⟩ := sr2lake0_layw_done S L hk hL hset har hlam hbd
  obtain ⟨n4, h4⟩ := sr2lakrfdH_big hk hL
  refine ⟨max n2 (max n3 n4), fun n hn hBig => ?_⟩
  have hn2 : n ≥ n2 := le_trans (le_max_left _ _) hn
  have hn3 : n ≥ n3 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : n ≥ n4 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  obtain ⟨QL⟩ := h3 n hn3 hBig
  obtain ⟨X, hXok, hTPb, hCpb⟩ := h2 n hn2 hBig
  obtain ⟨hbw, hbig, hsp, hnw⟩ := h4 n hn4
  obtain ⟨TP, hTPc, hTP⟩ := hTPb
  let Cpf : ℚ → ℕ → ℕ := fun η =>
    if h : 0 < η ∧ η ≤ sr2lakEmax L then Classical.choose (hCpb η h.1 h.2) else fun _ => 0
  have hCpf : ∀ η : ℚ, 0 < η → Sr2lakrvPB (Cpf η) := by
    intro η hη
    by_cases h : 0 < η ∧ η ≤ sr2lakEmax L
    · simp only [Cpf, dif_pos h]; exact (Classical.choose_spec (hCpb η h.1 h.2)).1
    · simp only [Cpf, dif_neg h]; exact sr2lakrv_pb_const 0
  have hCpt : ∀ η : ℚ, 0 < η → η ≤ sr2lakEmax L → ∀ (N : ℕ) (es : List ℕ) (numR numJ nP : ℕ),
      1 ≤ N → S.dom (es.map (srExchRate N)) → numR ≤ sr2lake8XR S η N es →
      numJ ≤ sr2lake8XJ S η N es → nP ≤ sr2lake8XP S η N es →
      sr2lakptCCells X numR nP numJ (sr2lakLay L n η N es) +
        sr2lakptCWord X numR nP numJ (sr2lakLay L n η N es) ≤ Cpf η N := by
    intro η hη hηm
    have h : 0 < η ∧ η ≤ sr2lakEmax L := ⟨hη, hηm⟩
    simp only [Cpf, dif_pos h]
    exact (Classical.choose_spec (hCpb η h.1 h.2)).2
  refine ⟨⟨fun η b => sr2lakrfdCode m L.nb (sr2lake0Np L) (sr2lakK L n) (sr2lakrfdSM L n)
      (sr2lakM L) (sr2lakB L n) (L.nb * (sr2lakB L n + 1)) (L.nb * sr2lakH L n)
      (sr2lakptSk L.nb (sr2lakTys L n)) X (QL.code η) b,
    fun _ => 24 + sr2lakrfdGMD L n, fun _ => 3,
    fun η N es => sr2lakrfdHTfr S L n η X (Cpf η) QL.T TP N es,
    fun η => sr2lakrfdHNeed η (Cpf η) QL,
    fun η hη => sr2lakrfdH_need_poly hη (hCpf η hη) QL,
    sr2lakrfdH_cost hk hL n hset hF hbw hbig hnw QL X Cpf (fun η hη _ => hCpf η hη) TP hTPc,
    fun _ => 0, ?_⟩⟩
  intro η P base hη hηm hcode c d hc hd
  exact sr2lakrfdG_wframe hk hL hBig hη har QL (sr2lakptCore_meets X hXok) hcode
    (sr2lakrfdH_fit hk hL n c d hc hd hBig hset hF hbw hbig hsp hnw hη hηm QL X (Cpf η) TP
      (hCpt η hη hηm) (fun N es numR numJ nP => hTP η N es numR numJ nP hη hηm))

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2lakhw`. `sr2lakhw_hPts`: the point-data bundle `sr2lakhpX` meets `Sr2lakptExtOK` and `Sr2lake9PtB` for all large `n`
(from `sr2lakhv_T` and `sr2lakhp_sizeS`). Then `sr2lake2_fr_done` and `sr2lake2_ed_done`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lakhw_hPts (S : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) :
    ∃ n0, ∀ n ≥ n0, Sr2lakBig L n → ∃ X : Sr2lakptExt, Sr2lakptExtOK X ∧ Sr2lake9PtB S L n X := by
  obtain ⟨n0, h0⟩ := sr2lakzw_bw24 hk hL
  refine ⟨n0, fun n hn _ => ⟨sr2lakhpX, sr2lakhp_extOK, ?_⟩⟩
  have h24 := h0 n hn
  have hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack := by linarith
  have hσ : sr2LSlack ≤ 1 / 1000 := by sr2_slack
  have hbw : 1 ≤ sr2lakBw L n := by
    by_contra h
    have h0' : sr2lakBw L n = 0 := by omega
    rw [h0'] at hbig; norm_num at hbig
  exact sr2lakhp_ptb_of (sr2lakhv_T hk hL hset hF n hbw hbig) fun η hη hηm =>
    sr2lakhp_sizeS hk hL n hbw hη hηm hset hF

theorem sr2lake2_fr_done : stub_pi% @sr2lake2_fr.stmt :=
  fun S L hk hL hset _ har hF hlam hbd =>
    sr2lake2_fr_done_of S L hk hL hset har hF hlam hbd (sr2lakhw_hPts S L hk hL hset hF)

theorem sr2lake2_ed_done : stub_pi% @sr2lake2_ed.stmt :=
  fun S L hk hL hset _ har hF hlam hbd =>
    sr2lake2_ed_done_of S L hk hL hset har hF hlam hbd
      (sr2lake2_fr_done S L hk hL hset har hF hlam hbd) (sr2lakhw_hPts S L hk hL hset hF)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
theorem sr2st_band_of_cap_done : stub_pi% @sr2st_band_of_cap.stmt := by
  intro S L m har hspec hset hF hbd h
  exact sr2bd_band_of_batch_done har hspec hset hF hbd <| sr2bd_batch_of_round_done har hspec hset hF <|
    sr2bd_round_of_cap_done har hspec hset hF h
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
theorem sr2lc_core_done : stub_pi% @sr2lc_core.stmt := by
  intro S L K b wc hS hIP ε hε
  -- slacks
  have hk1 : (0 : ℝ) < 8 * ((K.kη : ℝ) + 1) := by positivity
  obtain ⟨η0, hη00, hη0lt⟩ := exists_rat_btwn (show (0 : ℝ) < ε / (8 * ((K.kη : ℝ) + 1)) by
    positivity)
  obtain ⟨η, hη, hηm, hηη0⟩ : ∃ η : ℚ, 0 < η ∧ η ≤ K.ηmax ∧ η ≤ η0 :=
    ⟨min η0 K.ηmax, lt_min (by exact_mod_cast hη00) K.ηmax_pos, min_le_right _ _,
      min_le_left _ _⟩
  have hηlt : (η : ℝ) < ε / (8 * ((K.kη : ℝ) + 1)) :=
    lt_of_le_of_lt (by exact_mod_cast hηη0) hη0lt
  have hηε : (η : ℝ) * (8 * ((K.kη : ℝ) + 1)) < ε := (lt_div_iff₀ hk1).mp hηlt
  have hkq : (0 : ℚ) ≤ K.kη := Nat.cast_nonneg _
  set η₂ : ℚ := ((K.kη : ℚ) + 1) * η with hη₂
  have hη₂pos : 0 < η₂ := by positivity
  have hηη₂ : η ≤ η₂ := by rw [hη₂]; nlinarith
  have hkη₂ : (K.kη : ℚ) * η ≤ η₂ := by rw [hη₂]; nlinarith
  obtain ⟨N0f, C0, K0, hN0f, hC0, hfam⟩ := K.famOK η hη hηm
  obtain ⟨C1, K1, hph⟩ := sr2lc_phase_bound_done S L C0 K0 hS
  obtain ⟨N0r, P, i, steps, need, C, Kc, hN0r, hC, hneed, hsol, hcost⟩ :=
    sr2lcm_ram_done K hS hIP η hη hηm (ε / 2) (by positivity)
  have hkr : (0 : ℝ) ≤ K.kη := Nat.cast_nonneg _
  refine ⟨η, 4 * η₂, max C0 C1, max K0 K1, max (max N0f N0r) 2, P, i, steps, need, C, Kc, hη,
    by positivity, ?_, by omega, hC, hneed, ?_, ?_⟩
  · rw [hη₂]; push_cast; nlinarith
  swap
  · intro N es hN hdom
    have hN1 : 1 ≤ N := by omega
    refine (hcost N es (by omega) hdom).trans (sr2lcm_budget_mono hC Kc ?_ hN1 _)
    push_cast
    nlinarith
  intro R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS BUCKETS TUP hN hpre hneedOk
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hpreK : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS TUP :=
    ⟨hpre.dom, hpre.size, hpre.ord, hpre.pool, hpre.room, hpre.pool_below⟩
  have hF := hfam lim N es numR numI numJ w nP inst μ csr π POOL SLOTS TUP (by omega) hpreK
  have hF₂ := sr2lcm_famOK_mono hkη₂ hN1 hC0 hF
  have hpre₂ := sr2lcm_pre_mono hηη₂ hpreK
  obtain ⟨body, hbody, hends⟩ := hsol R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS
    BUCKETS TUP (by omega) hpre hneedOk
  refine ⟨body, hbody, hends.mono le_rfl ?_⟩
  intro σ' hpost
  obtain ⟨TEND, φ, ξ, hφ, hgood, hres, hle1, hle2, hmem, hbk, hwd, hfr⟩ := hpost
  -- constants
  have hlog1 : (1 : ℝ) ≤ Real.log (N : ℝ) + 1 := by
    have := Real.log_nonneg (by exact_mod_cast hN1 : (1 : ℝ) ≤ N); linarith
  have hC0' : 0 ≤ max C0 C1 := le_max_of_le_left hC0
  have hconst : ∀ (C' : ℝ) (K' : ℕ), C' ≤ max C0 C1 → K' ≤ max K0 K1 →
      C' * (Real.log (N : ℝ) + 1) ^ K' ≤ max C0 C1 * (Real.log (N : ℝ) + 1) ^ (max K0 K1) := by
    intro C' K' hC' hK'
    have h1 : 0 ≤ (Real.log (N : ℝ) + 1) ^ K' := by positivity
    have h2 : (Real.log (N : ℝ) + 1) ^ K' ≤ (Real.log (N : ℝ) + 1) ^ (max K0 K1) :=
      pow_le_pow_right₀ hlog1 hK'
    calc C' * (Real.log (N : ℝ) + 1) ^ K' ≤ max C0 C1 * (Real.log (N : ℝ) + 1) ^ K' :=
          mul_le_mul_of_nonneg_right hC' h1
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hC0'
  refine ⟨TEND, (K.fam η N es inst π (Sr2lcRd.ofCsr csr)).tups φ ξ, hres, hle1, hle2, hmem, ?_,
    ?_, ?_, hwd, hfr⟩
  · -- Sr2TupOK
    refine
      { pop_lt := hF.pop_lt φ hφ ξ
        sig_len := hF.sig_len φ hφ ξ
        child_R := hF.child_R φ hφ ξ
        child_G := hF.child_G φ hφ ξ
        pre_ne := hF.pre_ne φ hφ ξ
        sizes := ?_
        moment := ?_
        phase := ?_ }
    · intro c hc
      obtain ⟨h1, h2, h3⟩ := hF₂.sizes φ hφ ξ c hc
      exact ⟨h1.trans (sr2lcm_size_mono _ (by linarith)),
        h2.trans (sr2lcm_size_mono _ (by linarith)), h3.trans (sr2lcm_size_mono _ (by linarith))⟩
    · intro p hp α hα
      have hm := hF.pe_final φ hφ p hp α hα
      rw [← sr2lcm_moment_shape S L N es (hF.shape φ hφ ξ) p α] at hm
      refine hm.trans ?_
      unfold sr2lcPow
      have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      have hr := Real.rpow_le_rpow_of_exponent_le hN1'
        (show (((sr2fsF (S.st (es.map (srExchRate N))) -
            L.gain p α (es.map (srExchRate N)) + sr2LSlack / 4 + K.kη * η : ℚ)) : ℝ) ≤
          (((sr2fsF (S.st (es.map (srExchRate N))) -
            L.gain p α (es.map (srExchRate N)) + sr2LSlack / 4 + 4 * η₂ : ℚ)) : ℝ) by
          exact_mod_cast (by linarith))
      have hpos : (0 : ℝ) ≤ (N : ℝ) ^ (((sr2fsF (S.st (es.map (srExchRate N))) -
            L.gain p α (es.map (srExchRate N)) + sr2LSlack / 4 + K.kη * η : ℚ)) : ℝ) := by positivity
      calc C0 * (Real.log (N : ℝ) + 1) ^ K0 * (N : ℝ) ^ (((sr2fsF (S.st (es.map (srExchRate N))) -
            L.gain p α (es.map (srExchRate N)) + sr2LSlack / 4 + K.kη * η : ℚ)) : ℝ)
          ≤ max C0 C1 * (Real.log (N : ℝ) + 1) ^ (max K0 K1) *
            (N : ℝ) ^ (((sr2fsF (S.st (es.map (srExchRate N))) -
              L.gain p α (es.map (srExchRate N)) + sr2LSlack / 4 + K.kη * η : ℚ)) : ℝ) :=
            mul_le_mul_of_nonneg_right (hconst C0 K0 (le_max_left _ _) (le_max_left _ _)) hpos
        _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)
    · have hp := hph b wc K.menu η₂ lim N es numR numI numJ w nP inst μ csr π POOL SLOTS TUP
        (K.fam η N es inst π (Sr2lcRd.ofCsr csr)) φ ξ hη₂pos hN2 hpre₂ hF₂ hφ hgood
      refine hp.trans ?_
      have hbr : 0 ≤ (N : ℝ) ^ (((sr2fsF (S.st (es.map (srExchRate N))) +
            L.k (es.map (srExchRate N)) + sr2LSlack / 4 - S.w (es.map (srExchRate N)) : ℚ) : ℝ)) +
          (((K.fam η N es inst π (Sr2lcRd.ofCsr csr)).tups φ ξ).map fun c =>
            ((List.range (L.na c.pop)).map fun α =>
              sr2stOmega N (sr2stChild S L N es c.sig c.pop false) c *
                (N : ℝ) ^ (-((b c.pop α (es.map (srExchRate N)) + L.usig N c.pop α c.sig : ℚ) :
                  ℝ))).sum).sum := by
        refine add_nonneg (by positivity) (List.sum_nonneg ?_)
        intro x hx
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
        refine List.sum_nonneg ?_
        intro y hy
        obtain ⟨α, _, rfl⟩ := List.mem_map.mp hy
        exact mul_nonneg (sr2lcm_omega_nonneg _ _ _) (by positivity)
      have hpw : (0 : ℝ) ≤ (N : ℝ) ^ (((sr2LSlack / 4 + 4 * η₂ : ℚ)) : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hconst C1 K1 (le_max_right _ _) (le_max_right _ _)) hpw) hbr
  · intro c hc ρ i' e q hq
    exact hF.epre_lt φ hφ ξ c hc ρ i' e q hq
  · intro v p h1 h2 a
    have hc := hF.exact_cnt φ hφ ξ v p h1 h2 a
    have hs := hF.exact_sum φ hφ ξ v p h1 h2 a
    have := hbk v p h1 h2 a
    rw [hc, hs]
    exact this
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Light
theorem sr2lvkpo_rest_done : stub_pi% @sr2lvkpo_rest.stmt := by
  intro S L hL hset m har hF W hW hcap hproj η hη hηmax
  obtain ⟨N1, hN1, h1⟩ := sr2lvkpr_frame_done S L hL hset har hF W hW hcap hproj η hη hηmax
  obtain ⟨N2, K2, hN2, h2⟩ := sr2lvkpr_cross_done S L hL hset har hF W hW hcap hproj η hη hηmax
  obtain ⟨N3, C3, K3, hN3, hC3, h3⟩ :=
    sr2lvkpr_cost_done S L hL hset har hF W hW hcap hproj η hη hηmax
  obtain ⟨N4, C4, K4, hN4, hC4, h4⟩ := sr2lvkpr_pe_done S L hL hset har hF W hW hcap hproj η hη hηmax
  refine ⟨max (max N1 N2) (max (max N3 N4) (L.na 0 + 1)), max 32 (max C3 C4),
    max 1 (max K2 (max K3 K4)), le_max_of_le_left (le_max_of_le_left hN1), le_max_left _ _, ?_⟩
  intro lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hpre
  have hN1' : N1 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
  have hN2' : N2 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hN3' : N3 ≤ N :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  have hN4' : N4 ≤ N :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  have hNa : L.na 0 + 1 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hNpos : 1 ≤ N := le_trans hN1 hN1'
  set C0 := max 32 (max C3 C4)
  set K0 := max 1 (max K2 (max K3 K4))
  have hC0 : (32 : ℝ) ≤ C0 := le_max_left _ _
  have hC3' : C3 ≤ C0 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC4' : C4 ≤ C0 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hK1 : 1 ≤ K0 := le_max_left _ _
  have hK2 : K2 ≤ K0 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hK3 : K3 ≤ K0 :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hK4 : K4 ≤ K0 :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have F := h1 lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN1' hpre
  have X := (h2 lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN2' hpre).mono hK2
  have Cc := (h3 lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN3' hpre).mono
    hNpos hC3 hC3' hK3
  have P := (h4 lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN4' hpre).mono
    hNpos hC4 hC4' hK4
  obtain ⟨_, _, _, hinv⟩ := hset _ hpre.dom
  have hk : 0 ≤ L.k (es.map (srExchRate N)) := le_trans sr2LSlack_pos.le hinv.k_pos
  have hη' : (0 : ℚ) ≤ sr2lvkpKη L W * η := mul_nonneg (Nat.cast_nonneg _) hη.le
  have hkey1 := sr2lvkpo_key W hNpos es hk hη' (C0 := C0) (by linarith) K0
  have hkey := hkey1
  exact {
    ent := F.ent
    hI := F.hI
    hRP := F.hRP
    hMP := F.hMP
    hchunk := F.hchunk
    price := Cc.price
    tlog := Cc.tlog
    tsz := Cc.tsz
    isize := Cc.isize
    work := Cc.work
    key := hkey
    cand := fun φ hφ τ hτ => (Cc.cand φ hφ τ hτ).trans (mul_le_mul_of_nonneg_right
      (sr2lcPow_mono (by linarith) K0 hNpos (by
        have : (0 : ℚ) ≤ sr2LSlack := by sr2_slack
        linarith)) (by unfold sr2stOmega; positivity))
    sig_le := X.sig_le
    child_R := X.child_R
    child_G := X.child_G
    sizes := fun φ hφ ξ c hc => sr2lcSizes_slack (X.sizes φ hφ ξ c hc)
    word := hNa.trans (Nat.le_self_pow (by omega) N)
    sz := Cc.sz
    pe_final := P.pe_final }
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
theorem sr2lvkp_math_done : stub_pi% @sr2lvkp_math.stmt := by
  intro S L hL hset m har hF W hW hcap hproj
  refine ⟨{ kη := sr2lvkpKη L W
            tiles := sr2lvkphTl
            tiles_pos := sr2lvkph_pos
            ηmax := sr2lvkpEtaMax
            ηmax_pos := sr2lvkpEtaMax_pos
            famOK := ?_
            tile_at := fun η N es _ _ _ _ _ inst π rd => sr2lvkph_at _ _ _ _ }, rfl, rfl⟩
  intro η hη hηm
  obtain ⟨N0, C0, K0, hN0, hC0, h⟩ := sr2lvkpo_rest_done S L hL hset har hF W hW hcap hproj η hη hηm
  refine ⟨N0, C0, K0, hN0, by linarith, ?_⟩
  intro lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hpre
  exact sr2lvkpo_famOK_pre hL hset hF hW hproj hη hC0 (by omega) hpre
    (h lim N es numR numI numJ w nP inst μ csr π POOL SLOTS BASE hN hpre)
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
set_option maxHeartbeats 1000000 in
/-- **The cost of the projected parts.** -/
theorem sr2lvkpac_parts_cost {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {W : Fin L.nb → Sr2VisWord} {m : ℕ} (har : Sr2Arity S m) (hbd : Sr2DomBd S)
    (I : Sr2lvkpaIn S L W m) (η : ℚ) (hη : 0 < η) (hηm : η ≤ sr2LSlack ^ 2 / 16) :
    ∃ (N0 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ}
      (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w),
      N0 ≤ N → S.dom (es.map (srExchRate N)) →
      (((sr2lvkpFam S L W η N es inst π rd).nd * (sr2lvkpFam S L W η N es inst π rd).rad *
          (((sr2lvkpaParts hL har I η hη hηm).kindRam m har).Tpe N es + 1) +
          ((sr2lvkpaParts hL har I η hη hηm).kindRam m har).Tdm N es +
          ((sr2lvkpaParts hL har I η hη hηm).kindRam m har).Tfr N es +
          ((sr2lvkpaParts hL har I η hη hηm).kindRam m har).Ted N es +
          ((sr2lvkpaParts hL har I η hη hηm).kindRam m har).Ttu N es : ℕ) : ℝ) ≤
        sr2lcPow C K N (sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
          sr2lvkpKη L W * η) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 12 * I.d η + 2 * m + 73 := ⟨_, rfl⟩
  obtain ⟨NP, C1, K1, hC1, h1⟩ := I.QP.cost η hη hηm
  obtain ⟨C2, K2, hC2, h2⟩ := sr2lvkpa_tpar_done S L hL har hbd W hη.le I.CL I.KL c
  obtain ⟨NF, CF, KF, hCF, hF⟩ := I.QF.cost η hη hηm
  obtain ⟨NE, CE, KE, hCE, hE⟩ := I.QE.cost η hη hηm
  obtain ⟨NT, CT, KT, hCT, hT⟩ := I.QT.cost η hη hηm
  set Kb := K1 + K2 + KF + KE + KT
  refine ⟨max (max 1 NP) (max NF (max NE NT)), 5 * (C1 * C2) + CF + CE + CT, Kb,
    by positivity, fun N es numR numI numJ w nP inst π rd hN hdom => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have b1 := h1 N es inst π rd (by omega) hdom
  have b2 := h2 N es hN1 hdom
  have bF := hF N es (by omega) hdom
  have bE := hE N es (by omega) hdom
  have bT := hT N es (by omega) hdom
  set E := sr2fsF (S.st (es.map (srExchRate N))) - S.d (es.map (srExchRate N)) +
    sr2lvkpKη L W * η
  set TP := sr2lvkprqT L W η m I.CL I.KL N es
  set ND := (sr2lvkpFam S L W η N es inst π rd).nd * (sr2lvkpFam S L W η N es inst π rd).rad
  set TE := I.QP.T η N es
  -- the product bound
  have hX0 : (0 : ℝ) ≤ ((ND * (TE + 1) + 1 : ℕ) : ℝ) := by positivity
  have hXY : ((ND * (TE + 1) + 1 : ℕ) : ℝ) * ((TP + c : ℕ) : ℝ) ≤
      sr2lcPow C1 K1 N E * sr2lcPow C2 K2 N 0 :=
    mul_le_mul b1 b2 (by positivity) (hX0.trans b1)
  rw [sr2lvkpac_mul hN1, add_zero] at hXY
  have r1 := sr2lvkpac_le hN1 (mul_nonneg hC1 hC2) le_rfl (show K1 + K2 ≤ Kb by omega) (r := E)
  have rF := sr2lvkpac_le hN1 hCF le_rfl (show KF ≤ Kb by omega) (r := E)
  have rE := sr2lvkpac_le hN1 hCE le_rfl (show KE ≤ Kb by omega) (r := E)
  have rT := sr2lvkpac_le hN1 hCT le_rfl (show KT ≤ Kb by omega) (r := E)
  have esum : sr2lcPow (5 * (C1 * C2) + CF + CE + CT) Kb N E = 5 * sr2lcPow (C1 * C2) Kb N E +
      sr2lcPow CF Kb N E + sr2lcPow CE Kb N E + sr2lcPow CT Kb N E := by
    unfold sr2lcPow; ring
  rw [esum]
  have f1 : ((sr2lvkpaParts hL har I η hη hηm).kindRam m har).Tpe N es =
      TP + TE + 12 * I.d η + 2 * m + 3 + 30 := rfl
  have f2 : ((sr2lvkpaParts hL har I η hη hηm).kindRam m har).Tdm N es =
      TP + 40 + 12 * I.d η + 2 * m + 1 + 30 := rfl
  have f3 : ((sr2lvkpaParts hL har I η hη hηm).kindRam m har).Tfr N es =
      TP + I.QF.T η N es + 12 * I.d η + 2 * m + 2 + 30 := rfl
  have f4 : ((sr2lvkpaParts hL har I η hη hηm).kindRam m har).Ted N es =
      TP + I.QE.T η N es + 12 * I.d η + 2 * m + 3 + 30 := rfl
  have f5 : ((sr2lvkpaParts hL har I η hη hηm).kindRam m har).Ttu N es =
      TP + I.QT.T η N es + 12 * I.d η + 2 * m + 3 + 30 := rfl
  rw [f1, f2, f3, f4, f5]
  -- natural-number inequality
  have hnat := sr2lvkpac_nat ND TP TE (I.QF.T η N es) (I.QE.T η N es) (I.QT.T η N es) (I.d η) m
  rw [← hc] at hnat
  have hR := (Nat.cast_le (α := ℝ)).mpr hnat
  refine le_trans hR ?_
  push_cast at hR hXY bF bE bT ⊢
  nlinarith
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
theorem sr2st_layout_nested_done : stub_pi% @sr2st_layout_nested.stmt := by
  intro S L b wc hk hL hset m har hF hlam hbd
  exact sr2st_layout_nested_of_core S L b wc hL hset (sr2lnk_kind_final S L hk hL hset har hF hlam hbd)
    fun K hS => sr2lc_core_done K b wc hS
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
theorem sr2h2qcB_pe_done : stub_pi% @sr2h2qcB_pe.stmt := sr2h2qcB_pe_of sr2h2qcB_cls_done
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
/-- **Stage B**: the root digit choice. -/
theorem sr2h2qc_B_done : stub_pi% @sr2h2qc_B.stmt :=
  sr2h2qcB_top_done sr2h2qcB_mathP sr2h2qcB_lay_done sr2h2qcB_mass_done sr2h2qcB_pe_done
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Light
section Post
variable {M : ℕ} {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools} {BASE : ℕ}
  {μ0 μ μ1 μ2 μ3 : ℕ → ℤ} {RA RB R1 R2 ext : ℕ} {A : Sr2h2qcSub E nPools} {φ : Sr2h2qcDig M A}
/-- **Stage C's post** from the two sub-stage posts and the three header stores. -/
theorem sr2h2qcc_post (hM : 10 ^ 98 ≤ M) {N0 : ℕ} {planNeed : List ℕ → Need}
    (hOk : Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E) (hB : Sr2h2qcCtxB M E p BASE μ0 μ RA RB A φ)
    (h13 : RB + 3 ≤ R1) (h12 : R1 ≤ R2) (hext : R2 ≤ RB + ext)
    (hk1 : ∀ a < RB + 3, μ1 a = μ a) (hk2 : ∀ a < R1, μ2 a = μ1 a)
    (hFloc : Sr2h2qcLoc (Sr2h2qccFrAt (sr2h2qccF M A φ) (RB + 3)) μ1 (RB + 3) R1)
    (hDloc : Sr2h2qcLoc (Sr2h2qccDecAt M A φ R1) μ2 R1 R2)
    (m0 : μ3 RB = ((RB + 9 : ℕ) : ℤ)) (m1 : μ3 (RB + 1) = (R1 : ℤ))
    (m2 : μ3 (RB + 2) = ((sr2h2qccBd E.x.n : ℕ) : ℤ))
    (m3 : ∀ a, a ≠ RB → a ≠ RB + 1 → a ≠ RB + 2 → μ3 a = μ2 a) :
    Sr2h2qcRet RB ext μ (R2 : ℤ) μ3 R2 ∧ ∃ Fr : Sr2hpxFr E A.nSub,
      (∀ ξ : ℕ → ZMod (2 ^ E.w), (A.sel M φ { Fr with ξ := ξ }).OK A.orig) ∧
      (1 ≤ Fr.Bd ∧ E.x.n * E.x.n ≤ Fr.Bd) ∧ Sr2h2qcLoc (Sr2h2qcFrmAt Fr RB) μ3 RB R2 := by
  have hAok : A.OK p := hB.1.2.1
  have hpe := hB.2.2.1
  obtain ⟨hI, hRP, hMP⟩ := sr2h2qcc_math_done M hM N0 planNeed E hOk nPools p A φ hAok hpe
  have hF := sr2h2qcc_frameOK (p := p) hM hAok hI hRP hMP
  have hA : 0 < (sr2h2qccF M A φ).dims.ACU ^ (sr2h2qccF M A φ).t := pow_pos hF.pos.2.2.2.1 _
  refine ⟨⟨rfl, by omega, hext, fun a ha => ?_⟩, sr2h2qccFr M A φ hA hF.nBin,
    sr2h2qcc_ok hM hAok hpe hI hRP hMP hA hF.nBin, sr2h2qcc_bd_ge E.x.n A.hn, ?_⟩
  · rw [m3 a (by omega) (by omega) (by omega), hk2 a (by omega), hk1 a (by omega)]
  intro μ'' hag
  have hFr := hFloc μ'' fun a h1 h2 => by
    rw [hag a (by omega) (by omega), m3 a (by omega) (by omega) (by omega), hk2 a h2]
  have hDe := hDloc μ'' fun a h1 h2 => by
    rw [hag a (by omega) h2, m3 a (by omega) (by omega) (by omega)]
  obtain ⟨d0, d1, d2, d3, d4, d5, hfa⟩ := hFr
  refine ⟨RB + 9, R1, ?_, ?_, ?_, d0, d1, d2, d3, d4, d5, ?_, hDe⟩
  · rw [hag RB le_rfl (by omega), m0]
  · rw [hag (RB + 1) (by omega) (by omega), m1]
  · rw [hag (RB + 2) (by omega) (by omega), m2]; rfl
  · exact hfa
end Post
/-- **Stage C, the frame.** -/
theorem sr2h2qc_C_done : stub_pi% @sr2h2qc_C.stmt := by
  intro M hM
  obtain ⟨cF, eF, NF, CF, kF, xF, ndF, exF, hnF, hxF, h0F, h1F, hF⟩ := sr2h2qcc_fr_done M hM
  obtain ⟨cD, eD, ND, CD, kD, xD, ndD, exD, hnD, hxD, h0D, h1D, hD⟩ := sr2h2qcc_dec_done M hM
  refine ⟨sr2h2qccCode [cF, cD] [eF, eD], 0, max NF ND, CF + CD + 100, kF + kD, 27 / 10,
    sr2h2qccNeed ndF ndD exF exD, sr2h2qccExt exF exD, sr2h2qcc_need_poly hnF hnD hxF hxD,
    sr2h2qcc_ext_poly hxF hxD, by norm_num, le_rfl, ?_⟩
  intro Prog o hAt planNeed E hOk d nPools POOL_IN BASE p μ0 hpre hBASE
  intro μ RA RB A φ hB hN
  have hpre1 : Sr2PlanCallPre E (d + 1) nPools POOL_IN p μ0 := by
    refine ⟨?_, hpre.2⟩
    have := hN.depth
    simp only [sr2h2qccNeed] at this
    omega
  have HF := hF Prog _ (sr2h2qcc_code_stage hAt 0 (by simp)) planNeed E
    (sr2h2qcc_okN0 hOk (le_max_left _ _)) (d + 1) nPools POOL_IN BASE p μ0 hpre1 hBASE
  have HD := hD Prog _ (sr2h2qcc_code_stage hAt 1 (by simp)) planNeed E
    (sr2h2qcc_okN0 hOk (le_max_right _ _)) (d + 1) nPools POOL_IN BASE p μ0 hpre1 hBASE
  have hTot : 100 + sr2plBudget CF kF xF E.x.n + sr2plBudget CD kD xD E.x.n ≤
      sr2plBudget (CF + CD + 100) (kF + kD) (27 / 10) E.x.n := by
    simp only [sr2h2qc_bud_add]
    have := sr2h2qc_bud_mono (C := CF) E.x.n (show kF ≤ kF + kD by omega) h0F h1F
    have := sr2h2qc_bud_mono (C := CD) E.x.n (show kD ≤ kF + kD by omega) h0D h1D
    have := sr2h2qc_bud_const 100 (kF + kD) (27 / 10) E.x.n
    omega
  have hNw := hN.word
  have hNc := hN.cells
  have hNd := hN.depth
  have hNs := hN.space
  simp only [sr2h2qccNeed, List.getD_cons_zero] at hNw hNc hNd
  have hd3 : d + 3 < E.lim.depth := by omega
  -- the tally context lies below `BASE`
  have hTC : E.ctx.TALLY_CTX + 32 ≤ BASE := by
    have := hOk.hl1; have := hOk.hl2; have := hOk.hl3; have := hOk.hl4; have := hOk.hl5
    have := hOk.hl6; have := hOk.hl7; omega
  have hB5 : BASE + 5 ≤ RB := by have := hB.1.2.2.1; have := hB.2.1; omega
  have hn7 : μ (E.ctx.TALLY_CTX + 7) = (E.x.n : ℤ) := by
    rw [hB.1.1 _ (by omega), hpre.2.2.2.1 _ ((hOk.hstat _).2 (by omega))]
    exact hOk.hctx.2.2.2.2.2.2.2.1
  refine Meets.of_body (sr2h2qcc_code_body hAt) ?_
  unfold sr2h2qccBody
  -- C1: the frame
  refine sr2h2qc_stepThen (L := sr2h2qcArgs E nPools POOL_IN BASE [RA, RB])
    (HF μ RA RB A φ hB (sr2h2qc_needOk hN (by simp only [sr2h2qccNeed]; omega)
      (by simp only [sr2h2qccNeed]; omega) (by simp only [sr2h2qccNeed]; omega)))
    (fun r1 μ1 h1 => ?_) hd3
    (by simp only [sr2h2qc_args_len, List.length_cons, List.length_nil]; omega)
  obtain ⟨R1, ⟨rfl, h13, h1e, hk1⟩, hFloc⟩ := h1
  rw [sr2h2qc_args_snoc]
  -- C2: the decoder
  refine sr2h2qc_stepThen (L := sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, R1])
    (HD μ1 RA RB R1 A φ (sr2h2qc_ctxB_keep hB fun a ha => hk1 a (by omega)) h13 hFloc
      (sr2h2qc_needOk hN (by simp only [sr2h2qccNeed]; omega)
        (by simp only [sr2h2qccNeed]; omega) (by simp only [sr2h2qccNeed]; omega)))
    (fun r2 μ2 h2 => ?_) hd3
    (by simp only [sr2h2qc_args_len, List.length_cons, List.length_nil]; omega)
  obtain ⟨R2, ⟨rfl, h12, h2e, hk2⟩, hDloc⟩ := h2
  rw [sr2h2qc_args_snoc]
  have hn2 : μ2 (E.ctx.TALLY_CTX + 7) = (E.x.n : ℤ) := by
    rw [hk2 _ (by omega), hk1 _ (by omega), hn7]
  have hfr : frame (sr2h2qcArgs E nPools POOL_IN BASE ([RA, RB, R1] ++ [R2])) =
      frame [(E.ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ), (BASE : ℤ), (RA : ℤ), (RB : ℤ),
        (R1 : ℤ), (R2 : ℤ)] := by
    simp [sr2h2qcArgs]
  rw [hfr]
  have hsp : RB + 9 + exF [E.x.n, E.x.q, E.x.K] + exD [E.x.n, E.x.q, E.x.K] ≤ E.lim.space := by
    omega
  have hw : (E.lim.space : ℤ) ≤ E.lim.word := hNs
  have hnn : ((E.x.n * E.x.n : ℕ) : ℤ) ≤ E.lim.word := by
    have : E.x.n * E.x.n = E.x.n ^ 2 := by ring
    rw [this]; omega
  have hT2 : 30 ≤ sr2plBudget (CF + CD + 100) (kF + kD) (27 / 10) E.x.n -
      ((sr2h2qcArgs E nPools POOL_IN BASE [RA, RB]).length + 2 + sr2plBudget CF kF xF E.x.n) -
      ((sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, R1]).length + 2 +
        sr2plBudget CD kD xD E.x.n) := by
    simp only [sr2h2qc_args_len, List.length_cons, List.length_nil]; omega
  generalize sr2plBudget (CF + CD + 100) (kF + kD) (27 / 10) E.x.n -
      ((sr2h2qcArgs E nPools POOL_IN BASE [RA, RB]).length + 2 + sr2plBudget CF kF xF E.x.n) -
      ((sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, R1]).length + 2 +
        sr2plBudget CD kD xD E.x.n) = T2 at hT2 ⊢
  have hn2' : μ2 ((E.ctx.TALLY_CTX : ℤ) + 7).toNat = (E.x.n : ℤ) := by
    rw [show ((E.ctx.TALLY_CTX : ℤ) + 7).toNat = E.ctx.TALLY_CTX + 7 by omega, hn2]
  refine Ends.setThen ?_ ?_ ?_
  rotate_left
  · simp [frame, Limits.Addr, abs_le]; omega
  · simp [Expr.cost]; omega
  refine Ends.storeThen ?_ ?_ ?_
  rotate_left
  · simp [frame, Limits.Addr, abs_le]; omega
  · simp [Expr.cost]; omega
  refine Ends.storeThen ?_ ?_ ?_
  rotate_left
  · simp [frame, Limits.Addr, abs_le]; omega
  · simp [Expr.cost]; omega
  refine Ends.storeThen ?_ ?_ ?_
  rotate_left
  · simp [frame, Limits.Addr, abs_le, hn2']; push_cast at hnn; omega
  · simp [Expr.cost]; omega
  refine Ends.set ?_ ?_ ?_
  · simp
  · simp [Expr.cost]; omega
  have e1 : ((RB : ℤ) + 1).toNat = RB + 1 := by omega
  have e2 : ((RB : ℤ) + 2).toNat = RB + 2 := by omega
  simp [hn2', e1, e2]
  refine ⟨R2, sr2h2qcc_post hM hOk hB h13 h12 (by unfold sr2h2qccExt; omega) hk1 hk2 hFloc hDloc
    ?_ ?_ ?_ ?_⟩
  · simp
  · simp
  · simp [sr2h2qccBd]
  · intro a h0 h1 h2
    simp [h0, h1, h2]
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
theorem sr2h2qcd_ed_done : stub_pi% @sr2h2qcd_ed.stmt :=
  sr2h2qcd_ed_done_pts sr2h2qdpt_hyp_done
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
open Light
/-- **Stage D, the labelling tables.** -/
theorem sr2h2qc_D_done : stub_pi% @sr2h2qc_D.stmt := by
  intro M hM
  obtain ⟨cE, eE, NE, CE, kE, xE, ndE, exE, hnE, hxE, h0E, h1E, hE⟩ := sr2h2qcd_ed_done M hM
  refine ⟨sr2h2qcdCode cE eE, 0, NE, CE + 20, kE, 27 / 10, sr2h2qcdNeed ndE exE,
    fun ps => 3 + exE ps, sr2h2qcd_need_poly hnE hxE, sr2h2qcd_ext_poly hxE, by norm_num, le_rfl,
    ?_⟩
  intro Prog o hAt planNeed E hOk d nPools POOL_IN BASE p μ0 hpre hBASE
  intro μ RA RB RC A φ Fr hC hN
  have hNc := hN.cells
  have hNd := hN.depth
  have hNs := hN.space
  simp only [sr2h2qcdNeed] at hNc hNd
  have hpre1 : Sr2PlanCallPre E (d + 1) nPools POOL_IN p μ0 := ⟨by omega, hpre.2⟩
  have HE := hE Prog _ (sr2h2qcd_code_stage hAt) planNeed E hOk (d + 1) nPools POOL_IN BASE p μ0
    hpre1 hBASE
  have hTot : 20 + sr2plBudget CE kE xE E.x.n ≤ sr2plBudget (CE + 20) kE (27 / 10) E.x.n := by
    simp only [sr2h2qc_bud_add]
    have := sr2h2qc_bud_mono (C := CE) E.x.n (le_refl kE) h0E h1E
    have := sr2h2qc_bud_const 20 kE (27 / 10) E.x.n
    omega
  have hd3 : d + 3 < E.lim.depth := by omega
  have hFF : Fr.F = sr2h2qccF M A φ := (hC.2.2.1 Fr.ξ).frame
  refine Meets.of_body (sr2h2qcd_code_body hAt) ?_
  unfold sr2h2qcdBody
  refine sr2h2qc_stepThen (L := sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC])
    (HE μ RA RB RC A φ Fr hC (sr2h2qc_needOk hN (by simp only [sr2h2qcdNeed]; omega)
      (by simp only [sr2h2qcdNeed]; omega) (by simp only [sr2h2qcdNeed]; omega)))
    (fun r1 μ1 h1 => ?_) hd3
    (by simp only [sr2h2qc_args_len, List.length_cons, List.length_nil]; omega)
  obtain ⟨R1, ⟨rfl, h11, h1e, hk1⟩, hloc⟩ := h1
  rw [sr2h2qc_args_snoc]
  have hfr : frame (sr2h2qcArgs E nPools POOL_IN BASE ([RA, RB, RC] ++ [R1])) =
      frame [(E.ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ), (BASE : ℤ), (RA : ℤ), (RB : ℤ),
        (RC : ℤ), (R1 : ℤ)] := by
    simp [sr2h2qcArgs]
  rw [hfr]
  have hsp : RC + 3 + exE [E.x.n, E.x.q, E.x.K] ≤ E.lim.space := by omega
  have hT2 : 10 ≤ sr2plBudget (CE + 20) kE (27 / 10) E.x.n -
      ((sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC]).length + 2 +
        sr2plBudget CE kE xE E.x.n) := by
    simp only [sr2h2qc_args_len, List.length_cons, List.length_nil]; omega
  generalize sr2plBudget (CE + 20) kE (27 / 10) E.x.n -
      ((sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC]).length + 2 +
        sr2plBudget CE kE xE E.x.n) = T2 at hT2 ⊢
  refine Ends.storeThen ?_ ?_ ?_
  rotate_left
  · simp [frame, Limits.Addr, abs_le]; omega
  · simp [Expr.cost]; omega
  refine Ends.set ?_ ?_ ?_
  · simp
  · simp [Expr.cost]; omega
  simp
  refine ⟨R1, ⟨rfl, by omega, by omega, fun a ha => ?_⟩, fun μ'' hag => ?_⟩
  · rw [Function.update_of_ne (by omega), hk1 a (by omega)]
  obtain ⟨CLS, c1, c2, hEd⟩ := hloc μ'' fun a h1 h2 => by
    rw [hag a (by omega) h2, Function.update_of_ne (by omega)]
  refine ⟨RC + 3, CLS, 1, ?_, c1, c2, ?_, rfl⟩
  · rw [hag RC le_rfl (by omega)]; simp
  · show Sr2lcEdgesAt μ'' (RC + 3) CLS 1 (rootInstOfListInst E.x E.w) A.sub Fr.F
      (sr2h2qccDat M A φ).lab.etup (sr2h2qcdCls (sr2h2qccDat M A φ).lab)
    rw [hFF, sr2h2qcd_etup_eq, sr2h2qcd_cls_eq]
    exact hEd
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Light
set_option maxHeartbeats 1000000 in
/-- **The planner core.** -/
theorem sr2h2q_core_done : stub_pi% @sr2h2q_core.stmt := by
  intro M hM need_IP hIP N0c hH
  obtain ⟨cA, eA, NA, CA, kA, xA, ndA, exA, hnA, hxA, h0A, h1A, hA⟩ := sr2h2qc_A_done
  obtain ⟨cB, eB, NB, CB, kB, xB, ndB, exB, hnB, hxB, h0B, h1B, hB⟩ := sr2h2qc_B_done M hM
  obtain ⟨cC, eC, NC, CC, kC, xC, ndC, exC, hnC, hxC, h0C, h1C, hC⟩ := sr2h2qc_C_done M hM
  obtain ⟨cD, eD, ND, CD, kD, xD, ndD, exD, hnD, hxD, h0D, h1D, hD⟩ := sr2h2qc_D_done M hM
  obtain ⟨cE, eE, NE, CE, kE, xE, ndE, exE, hnE, hxE, h0E, h1E, hE⟩ := sr2h2qc_E_done M hM
  obtain ⟨cF, eF, NF, CF, kF, xF, ndF, exF, hnF, hxF, h0F, h1F, hF⟩ := sr2h2qc_F_done M hM
  obtain ⟨cG, eG, NG, CG, kG, xG, ndG, exG, hnG, hxG, h0G, h1G, hG⟩ := sr2h2qc_G_done M hM need_IP hIP
  obtain ⟨N1, hmath⟩ := sr2h2qc_math_done M hM N0c hH
  refine ⟨sr2h2qcCode [cA, cB, cC, cD, cE, cF, cG] [eA, eB, eC, eD, eE, eF, eG], 0,
    max (max (max NA NB) (max NC ND)) (max (max NE NF) (max NG N1)),
    CA + CB + CC + CD + CE + CF + CG + 100, kA + kB + kC + kD + kE + kF + kG, srCeilExp2Q,
    sr2h2qcNeed [ndA, ndB, ndC, ndD, ndE, ndF, ndG] [exA, exB, exC, exD, exE, exF, exG],
    sr2h2qcABnd [exA, exB, exC, exD, exE, exF, exG],
    sr2h2qc_need_poly _ _ (by simp only [List.forall_mem_cons]; exact ⟨hnA, hnB, hnC, hnD, hnE,
      hnF, hnG, by simp⟩) (by simp only [List.forall_mem_cons]; exact ⟨hxA, hxB, hxC, hxD, hxE,
      hxF, hxG, by simp⟩),
    sr2h2qc_aBnd_poly _ (by simp only [List.forall_mem_cons]; exact ⟨hxA, hxB, hxC, hxD, hxE,
      hxF, hxG, by simp⟩), srCeil_nonneg, ?_, ?_⟩
  · rw [srCeilExp2_eq]
  have h27 : (27 / 10 : ℚ) ≤ srCeilExp2Q := srCeil_ge_27_10
  intro Prog o hAt planNeed E hOk d nPools POOL_IN BASE p μ hpre hBASE hN
  have hNN : ∀ {N : ℕ}, N ≤ max (max (max NA NB) (max NC ND)) (max (max NE NF) (max NG N1)) →
      Sr2PlanEnv.Ok N 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E := fun h => sr2h2qc_okN0 hOk h
  have HA := hA Prog _ (sr2h2qc_code_stage hAt 0 (by simp)) planNeed E
    (hNN (by simp only [le_max_iff, le_refl, true_or, or_true])) d nPools POOL_IN BASE p μ hpre hBASE
  have HB := hB Prog _ (sr2h2qc_code_stage hAt 1 (by simp)) planNeed E
    (hNN (by simp only [le_max_iff, le_refl, true_or, or_true])) d nPools POOL_IN BASE p μ hpre hBASE
  have HC := hC Prog _ (sr2h2qc_code_stage hAt 2 (by simp)) planNeed E
    (hNN (by simp only [le_max_iff, le_refl, true_or, or_true])) d nPools POOL_IN BASE p μ hpre hBASE
  have HD := hD Prog _ (sr2h2qc_code_stage hAt 3 (by simp)) planNeed E
    (hNN (by simp only [le_max_iff, le_refl, true_or, or_true])) d nPools POOL_IN BASE p μ hpre hBASE
  have HE := hE Prog _ (sr2h2qc_code_stage hAt 4 (by simp)) planNeed E
    (hNN (by simp only [le_max_iff, le_refl, true_or, or_true])) d nPools POOL_IN BASE p μ hpre hBASE
  have HF := hF Prog _ (sr2h2qc_code_stage hAt 5 (by simp)) planNeed E
    (hNN (by simp only [le_max_iff, le_refl, true_or, or_true])) d nPools POOL_IN BASE p μ hpre hBASE
  have HG := hG Prog _ (sr2h2qc_code_stage hAt 6 (by simp)) planNeed E
    (hNN (by simp only [le_max_iff, le_refl, true_or, or_true])) d nPools POOL_IN BASE p μ hpre hBASE
  have hTot : 63 + sr2plBudget CA kA xA E.x.n + sr2plBudget CB kB xB E.x.n +
      sr2plBudget CC kC xC E.x.n + sr2plBudget CD kD xD E.x.n + sr2plBudget CE kE xE E.x.n +
      sr2plBudget CF kF xF E.x.n + sr2plBudget CG kG xG E.x.n ≤
      sr2plBudget (CA + CB + CC + CD + CE + CF + CG + 100) (kA + kB + kC + kD + kE + kF + kG)
        srCeilExp2Q E.x.n := by
    simp only [sr2h2qc_bud_add]
    have := sr2h2qc_bud_const 100 (kA + kB + kC + kD + kE + kF + kG) srCeilExp2Q E.x.n
    have := sr2h2qc_bud_mono (C := CA) E.x.n (show kA ≤ kA + kB + kC + kD + kE + kF + kG by omega) h0A (h1A.trans h27)
    have := sr2h2qc_bud_mono (C := CB) E.x.n (show kB ≤ kA + kB + kC + kD + kE + kF + kG by omega) h0B (h1B.trans h27)
    have := sr2h2qc_bud_mono (C := CC) E.x.n (show kC ≤ kA + kB + kC + kD + kE + kF + kG by omega) h0C (h1C.trans h27)
    have := sr2h2qc_bud_mono (C := CD) E.x.n (show kD ≤ kA + kB + kC + kD + kE + kF + kG by omega) h0D (h1D.trans h27)
    have := sr2h2qc_bud_mono (C := CE) E.x.n (show kE ≤ kA + kB + kC + kD + kE + kF + kG by omega) h0E (h1E.trans h27)
    have := sr2h2qc_bud_mono (C := CF) E.x.n (show kF ≤ kA + kB + kC + kD + kE + kF + kG by omega) h0F h1F
    have := sr2h2qc_bud_mono (C := CG) E.x.n (show kG ≤ kA + kB + kC + kD + kE + kF + kG by omega) h0G (h1G.trans h27)
    omega
  have h6 : (E.x.n : ℤ) ^ 6 ≤ E.lim.word := by
    have hle : E.x.n ^ 6 ≤ (sr2h2qcNeed [ndA, ndB, ndC, ndD, ndE, ndF, ndG]
        [exA, exB, exC, exD, exE, exF, exG] [E.x.n, E.x.q, E.x.K]).word := by
      simp only [sr2h2qcNeed, List.getD_cons_zero]; exact Nat.le_add_right _ _
    calc (E.x.n : ℤ) ^ 6 = ((E.x.n ^ 6 : ℕ) : ℤ) := by push_cast; ring
      _ ≤ _ := Int.ofNat_le.2 hle
      _ ≤ _ := hN.word
  have hNc := hN.cells
  have hNd := hN.depth
  simp only [sr2h2qcNeed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hNc hNd
  have hd2 : d + 2 < E.lim.depth := by omega
  have hRD : E.ctx.RDESC_BASE ≤ BASE := by have := hOk.hl6; omega
  refine Meets.of_body (sr2h2qc_code_body hAt) ?_
  unfold sr2h2qcBody
  -- stage A
  refine sr2h2qc_stepThen (L := sr2h2qcArgs E nPools POOL_IN BASE [])
    (HA μ (fun _ _ => rfl) (sr2h2qc_needOk hN ?_ ?_ ?_)) (fun r1 μ1 h1 => ?_) hd2 ?_
  · simp only [sr2h2qcNeed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · simp only [sr2h2qcNeed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · simp only [sr2h2qcNeed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  swap
  · simp only [sr2h2qc_args_len, List.length_nil]; omega
  obtain ⟨RA, ⟨rfl, hA1, hA2, hkA⟩, A, hAok, hAloc⟩ := h1
  have cA' : Sr2h2qcCtxA E p BASE μ μ1 RA A := ⟨fun a ha => hkA a (by omega), hAok, hA1, hAloc⟩
  rw [sr2h2qc_args_snoc, List.nil_append]
  -- stage B
  refine sr2h2qc_stepThen (L := sr2h2qcArgs E nPools POOL_IN BASE [RA])
    (HB μ1 RA A cA' (sr2h2qc_needOk hN ?_ ?_ ?_)) (fun r2 μ2 h2 => ?_) hd2 ?_
  · simp only [sr2h2qcNeed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · simp only [sr2h2qcNeed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · simp only [sr2h2qcNeed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  swap
  · simp only [sr2h2qc_args_len, List.length_cons, List.length_nil]; omega
  obtain ⟨RB, ⟨rfl, hB1, hB2, hkB⟩, φ, hpe, hBloc⟩ := h2
  have cB' : Sr2h2qcCtxB M E p BASE μ μ2 RA RB A φ :=
    ⟨sr2h2qc_ctxA_keep cA' hkB, hB1, hpe, hBloc⟩
  rw [sr2h2qc_args_snoc]
  simp only [List.cons_append, List.nil_append]
  -- stage C
  refine sr2h2qc_stepThen (L := sr2h2qcArgs E nPools POOL_IN BASE [RA, RB])
    (HC μ2 RA RB A φ cB' (sr2h2qc_needOk hN ?_ ?_ ?_)) (fun r3 μ3 h3 => ?_) hd2 ?_
  · simp only [sr2h2qcNeed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · simp only [sr2h2qcNeed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · simp only [sr2h2qcNeed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  swap
  · simp only [sr2h2qc_args_len, List.length_cons, List.length_nil]; omega
  obtain ⟨RC, ⟨rfl, hC1, hC2, hkC⟩, Fr, hOKC, hBd, hCloc⟩ := h3
  have cC' : Sr2h2qcCtxC M E p BASE μ μ3 RA RB RC A φ Fr :=
    ⟨sr2h2qc_ctxB_keep cB' hkC, hC1, hOKC, hBd, hCloc⟩
  rw [sr2h2qc_args_snoc]
  simp only [List.cons_append, List.nil_append]
  -- stage D
  refine sr2h2qc_stepThen (L := sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC])
    (HD μ3 RA RB RC A φ Fr cC' (sr2h2qc_needOk hN ?_ ?_ ?_)) (fun r4 μ4 h4 => ?_) hd2 ?_
  · simp only [sr2h2qcNeed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · simp only [sr2h2qcNeed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · simp only [sr2h2qcNeed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  swap
  · simp only [sr2h2qc_args_len, List.length_cons, List.length_nil]; omega
  obtain ⟨RD, ⟨rfl, hD1, hD2, hkD⟩, hDloc⟩ := h4
  have cD' : Sr2h2qcCtxD M E p BASE μ μ4 RA RB RC RD A φ Fr :=
    ⟨sr2h2qc_ctxC_keep cC' hkD, hD1, hDloc⟩
  rw [sr2h2qc_args_snoc]
  simp only [List.cons_append, List.nil_append]
  -- stage E
  refine sr2h2qc_stepThen (L := sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC, RD])
    (HE μ4 RA RB RC RD A φ Fr cD' (sr2h2qc_needOk hN ?_ ?_ ?_)) (fun r5 μ5 h5 => ?_) hd2 ?_
  · simp only [sr2h2qcNeed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · simp only [sr2h2qcNeed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · simp only [sr2h2qcNeed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  swap
  · simp only [sr2h2qc_args_len, List.length_cons, List.length_nil]; omega
  obtain ⟨RE, ⟨rfl, hE1, hE2, hkE⟩, ξ, hph, hEloc⟩ := h5
  have cE' : Sr2h2qcCtxE M E p BASE μ μ5 RA RB RC RD RE A φ Fr ξ :=
    ⟨sr2h2qc_ctxD_keep cD' hkE, hE1, hph, hEloc⟩
  rw [sr2h2qc_args_snoc]
  simp only [List.cons_append, List.nil_append]
  -- stage F
  refine sr2h2qc_stepThen (L := sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC, RD, RE])
    (HF μ5 RA RB RC RD RE A φ Fr ξ cE' (sr2h2qc_needOk hN ?_ ?_ ?_)) (fun r6 μ6 h6 => ?_) hd2 ?_
  · simp only [sr2h2qcNeed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · simp only [sr2h2qcNeed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · simp only [sr2h2qcNeed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  swap
  · simp only [sr2h2qc_args_len, List.length_cons, List.length_nil]; omega
  obtain ⟨RF, ⟨rfl, hF1, hF2, hkF⟩, Tb, hTabs⟩ := h6
  have cF' : Sr2h2qcCtxF M E p BASE μ μ6 (sr2plBudget CF kF xF E.x.n) RA RB RC RD RE RF A φ Fr ξ
      Tb := ⟨sr2h2qc_ctxE_keep cE' hkF, hF1, hTabs⟩
  rw [sr2h2qc_args_snoc]
  simp only [List.cons_append, List.nil_append]
  -- stage G
  refine sr2h2qc_stepLast (L := sr2h2qcArgs E nPools POOL_IN BASE [RA, RB, RC, RD, RE, RF])
    (HG μ6 _ RA RB RC RD RE RF A φ Fr ξ Tb cF' (sr2h2qc_needOk hN ?_ ?_ ?_))
    (fun r7 μ7 h7 => ?_) hd2 ?_
  · simp only [sr2h2qcNeed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · simp only [sr2h2qcNeed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · simp only [sr2h2qcNeed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  swap
  · simp only [sr2h2qc_args_len, List.length_cons, List.length_nil]; omega
  obtain ⟨RG, -, hG1, hG2, hkG, hBins⟩ := h7
  have hm := hmath _ planNeed E (by simp only [le_max_iff, le_refl, true_or, or_true]) hOk nPools p
    (A.sel M φ { Fr with ξ := ξ }) A.orig ⟨cC'.2.2.1 ξ, hph⟩ hAok.horig h6
  have hRG : RG ≤ BASE + sr2h2qcABnd [exA, exB, exC, exD, exE, exF, exG] [E.x.n, E.x.q, E.x.K] := by
    simp only [sr2h2qcABnd, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  have hTF : sr2plBudget CF kF xF E.x.n ≤ sr2plBudget (CA + CB + CC + CD + CE + CF + CG + 100)
      (kA + kB + kC + kD + kE + kF + kG) srCeilExp2Q E.x.n := by omega
  exact sr2h2qc_out cF' hkG hBins hRG hTF hRD hm
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
/-- **The hub planner RAM from the piece materializer.** -/
theorem sr2h2r_ram_of_pieceW_done : stub_pi% @sr2h2r_ram_of_pieceW.stmt :=
  fun hW => sr2h2q_ram_of_lib (sr2h2q_lib_of hW sr2h2q_core_done)
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Light
theorem sr2h2f_ram_done : stub_pi% @sr2h2f_ram.stmt :=
  sr2h2r_ram_of_pieceW_done sr2h2r_pieceW_done
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
/-- **The merged planner** from the math half and the RAM half. -/
theorem sr2hb2_plan_done : stub_pi% @sr2hb2_plan.stmt :=
  sr2h2r_plan_of (sr2h2s_math sr2h2y_ok_done sr2h2f_mom_done sr2h2f_loc_done) sr2h2f_ram_done
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Light Filter
section Vals
variable {E : Sr2PlanEnv} {nPools : ℕ} {p : ℕ → Fin nPools}
end Vals
theorem sr2pl_planner_done2 : stub_pi% @sr2pl_planner.stmt := by
  intro hChild hIP _hSix hPrice hCharge hOrd hCover ε hε
  obtain ⟨M, P_IP, iIP, T_IP, need_IP, hM, hsol, hpoly, hB⟩ := sr2hb_binsRate_done hIP hPrice ε hε
  obtain ⟨N0c, Pc, ic, stepsC, needC, C, K, _hN0c, hC, hpolyC, hsolC, hrateC⟩ :=
    hChild (ε / 4) (by linarith)
  obtain ⟨bCode, bEntry, hbLib⟩ := sr2hb2_binLib_done
  obtain ⟨pCode, pEntry, hpLib⟩ := sr2hb2_pieceLib_done
  obtain ⟨H⟩ := sr2hb2_plan_done bCode pCode bEntry pEntry M hM P_IP iIP T_IP need_IP hsol hpoly
    Pc ic N0c stepsC needC hsolC hpolyC hPrice hCharge hOrd hCover
  obtain ⟨CB, kB, eB, heB0, heB, hBins⟩ := hB H.kS
  obtain ⟨CD, kD, eD, heD0, heD, hDebs⟩ := sr2hb2_debitsRate_done hCharge ε hε N0c stepsC C K hC
    (fun N f e Iw hN hf => hrateC N f e Iw trivial hN hf) H.kS
  refine ⟨{
    N0 := H.N0, M := M, kThreshNum := H.kThreshNum, P_plan := H.P_plan, iPlan := H.iPlan,
    iBins := H.iBins, iDebits := H.iDebits, iCyc := H.oBin + bEntry,
    iPiece := H.oPiece + pEntry, planNeed := H.planNeed,
    CP := H.CP, kP := H.kP, eP := H.eP, CB := CB, kB := kB, eB := eB, CD := CD, kD := kD,
    eD := eD, hN0 := H.hN0, hM := le_trans (by norm_num) hM, hkThresh_lo := H.hkThresh_lo,
    hkThresh_hi := H.hkThresh_hi, hPoly := H.hPoly, heP := H.heP, heB := ⟨heB0, heB⟩,
    heD := ⟨heD0, heD⟩, hBinsBody := H.hBinsBody, hDebitsBody := H.hDebitsBody,
    hPlan := ?_ }⟩
  intro Rext E hOk d nPools POOL_IN p μ hpre hdE
  have hpl := H.hPlan Rext E hOk d nPools POOL_IN p μ hpre hdE
  refine sr2hb_meets_mono hpl le_rfl ?_
  rintro rB μ1 ⟨L, hPOOL, hrB, hPl, hG, hPS, hBS, hDC, hbOk, hpOk, hagree, hmem⟩
  have hBinAt : sr2hbAt (H.P_plan ++ Rext) H.oBin (bCode H.oBin H.iIP) := fun k hk => by
    have := H.hBinAt k hk
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp this).1]; exact this
  have hPieceAt : sr2hbAt (H.P_plan ++ Rext) H.oPiece (pCode H.oPiece H.ic) := fun k hk => by
    have := H.hPieceAt k hk
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp this).1]; exact this
  have hChildR : SrChildSolves2 (fun _ => True) N0c (H.P_plan ++ Rext) H.ic stepsC needC := by
    intro R; rw [List.append_assoc]; exact H.hChild (Rext ++ R)
  have hpre' : Sr2PlanCallPre E d nPools L.POOL_IN p μ := hPOOL ▸ hpre
  let pl : Sr2RootPlan E nPools (H.P_plan ++ Rext) (H.oBin + bEntry) (H.oPiece + pEntry) d μ :=
    { nBin := L.nBin
      nPieces := L.nPieces
      bdesc := fun b => (L.bins b).desc
      binVal := fun b => (L.bins b).val
      pieceVal := fun pc => (L.pieces pc).val
      binSteps := fun b => (L.bins b).steps T_IP
      pieceSteps := fun pc => (L.pieces pc).steps stepsC
      aux := sr2hbAux E L.AUX_END L.img
      aux_bdesc := fun μ' haux b j => by
        obtain ⟨h1, h2⟩ := sr2hb_bdesc_range hOk hPl.aux_end hPl.nBin_le b j
        rw [haux _ h1 h2, hPl.bdesc b j]
      aux_npieces := fun μ' haux => by
        have h4 := hOk.hl4; have h5 := hOk.hl5; have h6 := hOk.hl6; have hA := hPl.aux_end
        rw [haux _ le_rfl (by omega), hPl.npieces]
      nBin_le := hPl.nBin_le
      nPieces_le := hPl.nPieces_le
      binVal_nonneg := fun b q => sr2hbBS_val_nonneg L.binPart hG b q
      pieceVal_nonneg := fun pc q => sr2hbDebVal_nonneg (L.pieces pc).deb q
      binWord := fun q => by
        have hbs : (∑ b, (L.bins b).val) = _ := sr2hb_binsSem_done E nPools p L.binPart hG
        rw [hbs]; exact hPl.totWord q
      pieceWord := fun q => by
        have h := sr2hb2_pieceTot (E := E) (nPools := nPools) (p := p) L.pieces q
        rw [hPS] at h
        rw [h]
        have hd := hPl.debWord q
        have hn := sr2hbSlotVal_nonneg (E := E) L.fgn q
        simp only [sr2hbDebVal] at hd
        exact ⟨by linarith [hn.2], hd⟩
      binOK := fun b => hbLib (H.P_plan ++ Rext) H.oBin H.iIP T_IP need_IP hBinAt
        (H.hIP.append Rext) H.N0 H.kThreshNum H.planNeed E hOk nPools p L μ d b hPl hagree hpre'
        (hbOk b)
      pieceOK := fun pc => hpLib (H.P_plan ++ Rext) H.oPiece H.ic N0c stepsC needC hPieceAt
        hChildR H.N0 H.kThreshNum H.planNeed E hOk nPools p L μ d pc hPl hagree hpre'
        (hpOk pc) }
  have hbinTot : pl.binTot = sr2hbRawVal E nPools p (sr2hbOwn E) + sr2hbSlotVal E nPools L.fgn :=
    sr2hb_binsSem_done E nPools p L.binPart hG
  have hpieceTot : ∀ q, pl.pieceTot q = ((sr2hbSlotVal E nPools L.fgn q).1,
      (sr2hbSlotVal E nPools L.fgn q).2 + (sr2hbSlotVal E nPools L.fgn q).1) := fun q => by
    have := sr2hb2_pieceTot (E := E) (nPools := nPools) (p := p) L.pieces q
    rw [hPS] at this; exact this
  refine ⟨pl, hrB, hmem, ⟨fun q => ?_, fun r a => ?_⟩, ?_, ?_⟩
  · rw [hpieceTot q, hbinTot]
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
    obtain ⟨w1, w2⟩ := hPl.ownWord q
    refine ⟨by simpa using hPl.fgnWord q, by simpa using w1, by simpa using w2⟩
  · have hq := sr2hb_ownVal_done E nPools p r a
    simp only [sr2hbSlot] at hq
    intro _ q
    rw [hpieceTot q, hbinTot]
    simp only [q, Pi.add_apply, Prod.fst_add, Prod.snd_add, hq]
    constructor <;> ring
  · exact hBins E nPools p L.binPart hBS
  · exact hDebs E nPools p L hDC (fun pc htl => ((hpOk pc).hchild htl).1)
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
/-- **The planner hub, merged route.** -/
theorem sr2pl_planner_final : stub_pi% @sr2pl_planner.stmt := sr2pl_planner_done2
end APSPResearch.Modular.SharedRows

end
end

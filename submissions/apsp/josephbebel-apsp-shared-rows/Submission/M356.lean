module

public import Submission.M11
public import Submission.M126
public import Submission.M134
public import Submission.M154
public import Submission.M160
public import Submission.M164
public import Submission.M173
public import Submission.M186
public import Submission.M187
public import Submission.M194
public import Submission.M196
public import Submission.M201
public import Submission.M347
public import Submission.M35
public import Submission.M52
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
# Hub planner stage E: the per-edge fill drivers (`ModSr2Hub2PlanQCoreERDrv`)

Prefix `sr2h2qer`. `Sr2h2qerFx`: the input facts (memory `μ`, context `cw` at `CTX`, edge records
`er`, class table `cls`, table cells `ca cb sj qlo qhi`), all below `IN`. `sr2h2qerFillF_meets`
is `sr2h2qerFill_meets` with the pointwise expression facts supplied for every memory agreeing
with `μ` below `IN` (the output starts at `OUT ≥ IN`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qer_dep_HBr : 5 + sr2lnkrexDep sr2h2qerHBrF ≤ 19 := by decide +kernel
theorem sr2h2qer_dep_Red : 5 + sr2lnkrexDep sr2h2qerRedF ≤ 19 := by decide +kernel
theorem sr2h2qer_dep_Om : 5 + sr2lnkrexDep sr2h2qerOmF ≤ 19 := by decide +kernel
theorem sr2h2qer_dep_Ra : 5 + sr2lnkrexDep sr2h2qerRaE ≤ 19 := by decide +kernel
theorem sr2h2qer_dep_Rb : 5 + sr2lnkrexDep sr2h2qerRbE ≤ 19 := by decide +kernel
theorem sr2h2qer_dep_Qlo : 5 + sr2lnkrexDep sr2h2qerQloE ≤ 19 := by decide +kernel
theorem sr2h2qer_dep_Qhi : 5 + sr2lnkrexDep sr2h2qerQhiE ≤ 19 := by decide +kernel
theorem sr2h2qer_dep_Wt : 5 + sr2lnkrexDep sr2h2qerWtE ≤ 19 := by decide +kernel

set_option maxHeartbeats 4000000 in
/-- The strided fill with pointwise expression facts for every memory agreeing below `IN`. -/
theorem sr2h2qerFillF_meets {lim : Limits} {P : Program} {p iE iDiv iPow iLog d D K : ℕ}
    {e : Sr2lnkrexE} (hp : P[p]? = some (sr2h2qerFillBody iE K))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog e))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ μ0 : ℕ → ℤ} {n OUT PB CTX tE IN : ℕ} {f : ℕ → ℕ} (hK : 0 < K)
    (hIO : IN ≤ OUT) (hμ : ∀ a < IN, μ a = μ0 a) (hOP : OUT + K * n ≤ PB) (hD : 5 + sr2lnkrexDep e ≤ D)
    (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hKw : (K : ℤ) ≤ lim.word) (hCTX : (CTX : ℤ) ≤ lim.word)
    (hd : d + 1 < lim.depth)
    (hg : ∀ i < n, ∀ ν : ℕ → ℤ, (∀ a < IN, ν a = μ0 a) →
      Sr2lnkrexG lim.word lim.space PB D ν e [n, OUT, PB, CTX, i] (f i) tE) :
    Meets lim P p d [(n : ℤ), (OUT : ℤ), (PB : ℤ), (CTX : ℤ)] μ (sr2h2qerFillT n tE)
      (fun _ μ' => (∀ i < n, μ' (OUT + K * i) = (f i : ℤ)) ∧
        ∀ a < PB, (∀ i < n, a ≠ OUT + K * i) → μ' a = μ a) :=
  sr2h2qerFill_meets hp hE hdiv hpow hlog hK hOP hD hsp hsw hKw hCTX hd fun i hi ν hag =>
    hg i hi ν fun a ha => (hag a (by omega) (Or.inl (by omega))).trans (hμ a ha)

/-- The input facts of the edge fills. -/
structure Sr2h2qerFb (lim : Limits) (IN PB CTX E : ℕ) (μ : ℕ → ℤ) (cw : List ℕ)
    (er : ℕ → List ℕ) (cls : List (ℕ × List ℕ)) (ca cb sj qlo qhi h0 : ℕ → ℕ) : Prop where
  I : Sr2h2qerIn lim.word lim.space IN PB μ CTX E cw er
  Cl : Sr2h2qerCl lim.word IN μ (cw.getD 1 0) (cw.getD 2 0) cls
  hwS : cw.getD 4 0 ≤ lim.space
  hW : ((lim.space + 10 ^ 18 * (cw.getD 3 0 + 3) + 2 ^ (Nat.log2 (cw.getD 3 0) + 2) : ℕ) : ℤ) ≤ lim.word
  hca : ∀ p < E, cw.getD 6 0 + (er p).getD 2 0 * cw.getD 15 0 + (er p).getD 3 0 < IN ∧
    μ (cw.getD 6 0 + (er p).getD 2 0 * cw.getD 15 0 + (er p).getD 3 0) = (ca p : ℤ) ∧
    (ca p : ℤ) ≤ lim.word
  hsj : ∀ p < E, cw.getD 13 0 + (er p).getD 1 0 < IN ∧
    μ (cw.getD 13 0 + (er p).getD 1 0) = (sj p : ℤ)
  hcb : ∀ p < E, cw.getD 6 0 + (er p).getD 0 0 * cw.getD 15 0 + sj p < IN ∧
    μ (cw.getD 6 0 + (er p).getD 0 0 * cw.getD 15 0 + sj p) = (cb p : ℤ) ∧
    (cb p : ℤ) ≤ lim.word
  hqlo : ∀ p < E, cw.getD 12 0 + ((er p).getD 0 0 * cw.getD 3 0 + (er p).getD 1 0) < IN ∧
    μ (cw.getD 12 0 + ((er p).getD 0 0 * cw.getD 3 0 + (er p).getD 1 0)) = (qlo p : ℤ) ∧
    (qlo p : ℤ) ≤ lim.word
  hqhi : ∀ p < E, cw.getD 12 0 + ((er p).getD 0 0 * cw.getD 3 0 + (er p).getD 1 0) + 1 < IN ∧
    μ (cw.getD 12 0 + ((er p).getD 0 0 * cw.getD 3 0 + (er p).getD 1 0) + 1) = (qhi p : ℤ) ∧
    (qhi p : ℤ) ≤ lim.word
  hHB : ∀ p < E, sr2h2qerHBrV cls cw (er p) ≤ lim.space
  hP : ((2 ^ cw.getD 4 0 + cw.getD 4 0 + 1 : ℕ) : ℤ) ≤ lim.word
  hRed : ∀ p < E, sr2h2qerRedV cls cw (er p) ≤ lim.space
  h3Q : 3 * cw.getD 7 0 ≤ lim.space
  hWt : ∀ p < E, cw.getD 16 0 + 2 * p ≤ lim.space
  hh0 : ∀ p < E, cw.getD 5 0 + ((er p).getD 2 0 * cw.getD 3 0 + (er p).getD 1 0) < IN ∧
    μ (cw.getD 5 0 + ((er p).getD 2 0 * cw.getD 3 0 + (er p).getD 1 0)) = (h0 p : ℤ) ∧
    (h0 p : ℤ) ≤ lim.word

/-- The input facts of the edge fills, with the bounds of the weight `Ω`. -/
structure Sr2h2qerFx (lim : Limits) (IN PB CTX E : ℕ) (μ : ℕ → ℤ) (cw : List ℕ)
    (er : ℕ → List ℕ) (cls : List (ℕ × List ℕ)) (ca cb sj qlo qhi h0 : ℕ → ℕ) : Prop
    extends Sr2h2qerFb lim IN PB CTX E μ cw er cls ca cb sj qlo qhi h0 where
  hOm : ∀ p < E, (er p).getD 4 0 < cls.length →
    ((sr2h2qerOmVal cls cw (er p) : ℕ) : ℤ) ≤ lim.word ∧
    ((sr2h2qerK2 (sr2h2qerLv (cw.getD 3 0))
      (sr2h2qerEo cls (cw.getD 3 0) ((er p).getD 4 0)) : ℕ) : ℤ) ≤ lim.word ∧
    ((2 * cw.getD 9 0 : ℕ) : ℤ) ≤ lim.word

section
variable {lim : Limits} {IN PB CTX E D : ℕ} {μ ν : ℕ → ℤ} {cw : List ℕ} {er : ℕ → List ℕ}
  {cls : List (ℕ × List ℕ)} {ca cb sj qlo qhi h0 : ℕ → ℕ} {N OUT p : ℕ}

theorem Sr2h2qerFb.rd (F : Sr2h2qerFb lim IN PB CTX E μ cw er cls ca cb sj qlo qhi h0)
    (hag : ∀ a < IN, ν a = μ a) (hp : p < E) :
    Sr2h2qerRd lim.word lim.space PB ν [N, OUT, PB, CTX, p] CTX cw (er p) p :=
  F.I.rd hag hp (by simp) (by simp) (by simp)

theorem Sr2h2qerFb.g_ra (F : Sr2h2qerFb lim IN PB CTX E μ cw er cls ca cb sj qlo qhi h0)
    (hag : ∀ a < IN, ν a = μ a) (hp : p < E) :
    Sr2lnkrexG lim.word lim.space PB D ν sr2h2qerRaE [N, OUT, PB, CTX, p] (ca p) 1100 := by
  obtain ⟨h1, h2, h3⟩ := F.hca p hp
  have := F.I.hIP
  exact sr2h2qer_g_ra (F.rd hag hp) (by omega) (by rw [hag _ h1]; exact h2) h3

theorem Sr2h2qerFb.g_rb (F : Sr2h2qerFb lim IN PB CTX E μ cw er cls ca cb sj qlo qhi h0)
    (hag : ∀ a < IN, ν a = μ a) (hp : p < E) :
    Sr2lnkrexG lim.word lim.space PB D ν sr2h2qerRbE [N, OUT, PB, CTX, p] (cb p) 1600 := by
  obtain ⟨h1, h2⟩ := F.hsj p hp
  obtain ⟨h3, h4, h5⟩ := F.hcb p hp
  have := F.I.hIP
  exact sr2h2qer_g_rb (F.rd hag hp) (by omega) (by rw [hag _ h1]; exact h2) (by omega)
    (by rw [hag _ h3]; exact h4) h5

theorem Sr2h2qerFb.g_qlo (F : Sr2h2qerFb lim IN PB CTX E μ cw er cls ca cb sj qlo qhi h0)
    (hag : ∀ a < IN, ν a = μ a) (hp : p < E) :
    Sr2lnkrexG lim.word lim.space PB D ν sr2h2qerQloE [N, OUT, PB, CTX, p] (qlo p) 1100 := by
  obtain ⟨h1, h2, h3⟩ := F.hqlo p hp
  have := F.I.hIP
  exact sr2h2qer_g_qlo (F.rd hag hp) (by omega) (by rw [hag _ h1]; exact h2) h3

theorem Sr2h2qerFb.g_qhi (F : Sr2h2qerFb lim IN PB CTX E μ cw er cls ca cb sj qlo qhi h0)
    (hag : ∀ a < IN, ν a = μ a) (hp : p < E) :
    Sr2lnkrexG lim.word lim.space PB D ν sr2h2qerQhiE [N, OUT, PB, CTX, p] (qhi p) 1200 := by
  obtain ⟨h1, h2, h3⟩ := F.hqhi p hp
  have := F.I.hIP
  exact sr2h2qer_g_qhi (F.rd hag hp) (by omega) (by rw [hag _ h1]; exact h2) h3

theorem Sr2h2qerFb.g_wt (F : Sr2h2qerFb lim IN PB CTX E μ cw er cls ca cb sj qlo qhi h0)
    (hag : ∀ a < IN, ν a = μ a) (hp : p < E) :
    Sr2lnkrexG lim.word lim.space PB D ν sr2h2qerWtE [N, OUT, PB, CTX, p]
      (cw.getD 16 0 + 2 * p) 200 :=
  sr2h2qer_g_wt (F.rd hag hp) (F.hWt p hp)

theorem Sr2h2qerFb.g_hbr (F : Sr2h2qerFb lim IN PB CTX E μ cw er cls ca cb sj qlo qhi h0)
    (hag : ∀ a < IN, ν a = μ a) (hp : p < E) :
    Sr2lnkrexG lim.word lim.space PB D ν sr2h2qerHBrF [N, OUT, PB, CTX, p]
      (sr2h2qerHBrV cls cw (er p))
      (sr2h2qerPreT (cw.getD 3 0) (cw.getD 2 0) + 3300 + 60 * cw.getD 4 0) := by
  have hr := sr2h2qer_Ro_le cls (cw.getD 3 0) (cw.getD 4 0) ((er p).getD 4 0)
  exact sr2h2qer_g_HBrF (F.rd hag hp) (F.Cl.congr F.I.hIP hag) F.hwS F.hW (F.hHB p hp)
    (le_trans (by exact_mod_cast Nat.add_le_add (Nat.add_le_add
      (Nat.pow_le_pow_right (by norm_num) hr) hr) le_rfl) F.hP)

theorem Sr2h2qerFb.g_red (F : Sr2h2qerFb lim IN PB CTX E μ cw er cls ca cb sj qlo qhi h0)
    (hag : ∀ a < IN, ν a = μ a) (hp : p < E) :
    Sr2lnkrexG lim.word lim.space PB D ν sr2h2qerRedF [N, OUT, PB, CTX, p]
      (sr2h2qerRedV cls cw (er p)) (sr2h2qerPreT (cw.getD 3 0) (cw.getD 2 0) + 800) :=
  sr2h2qer_g_RedF (F.rd hag hp) (F.Cl.congr F.I.hIP hag) F.hwS F.hW (F.hRed p hp) F.h3Q

theorem Sr2h2qerFx.g_om (F : Sr2h2qerFx lim IN PB CTX E μ cw er cls ca cb sj qlo qhi h0)
    (hag : ∀ a < IN, ν a = μ a) (hp : p < E) :
    Sr2lnkrexG lim.word lim.space PB D ν sr2h2qerOmF [N, OUT, PB, CTX, p]
      (sr2h2qerOmVal cls cw (er p)) (sr2h2qerPreT (cw.getD 3 0) (cw.getD 2 0) + 1100) :=
  sr2h2qer_g_OmF (F.rd hag hp) (F.Cl.congr F.I.hIP hag) F.hwS F.hW (F.hOm p hp)

end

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
# Hub planner stage E: the edge-record and descriptor fills (`ModSr2Hub2PlanQCoreERRec`)

Prefix `sr2h2qer`. `sr2h2qerRecBody x`, args `[E, EA, PB, CTX, DSC]` (locals `0..4`): eight strided
fills `sr2h2qerFillBody` writing `EA[6i + 0..5] = (ca, cb, qlo, qhi, HBr, DSC + 2i)` and
`DSC[2i] = Ω`, `DSC[2i + 1] = REDb`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The procedure indices of the fills (`f*`) and of their expressions (`e*`). -/
structure Sr2h2qerIdx where
  fRa : ℕ
  fRb : ℕ
  fQl : ℕ
  fQh : ℕ
  fHB : ℕ
  fWt : ℕ
  fOm : ℕ
  fRd : ℕ
  eRa : ℕ
  eRb : ℕ
  eQl : ℕ
  eQh : ℕ
  eHB : ℕ
  eWt : ℕ
  eOm : ℕ
  eRd : ℕ
  iDiv : ℕ
  iPow : ℕ
  iLog : ℕ

/-- The program holds all the procedures. -/
def Sr2h2qerPg (P : Program) (x : Sr2h2qerIdx) : Prop :=
  P[x.fRa]? = some (sr2h2qerFillBody x.eRa 6) ∧ P[x.fRb]? = some (sr2h2qerFillBody x.eRb 6) ∧
  P[x.fQl]? = some (sr2h2qerFillBody x.eQl 6) ∧ P[x.fQh]? = some (sr2h2qerFillBody x.eQh 6) ∧
  P[x.fHB]? = some (sr2h2qerFillBody x.eHB 6) ∧ P[x.fWt]? = some (sr2h2qerFillBody x.eWt 6) ∧
  P[x.fOm]? = some (sr2h2qerFillBody x.eOm 2) ∧ P[x.fRd]? = some (sr2h2qerFillBody x.eRd 2) ∧
  P[x.eRa]? = some (sr2lnkrexBody 5 2 x.iDiv x.iPow x.iLog sr2h2qerRaE) ∧
  P[x.eRb]? = some (sr2lnkrexBody 5 2 x.iDiv x.iPow x.iLog sr2h2qerRbE) ∧
  P[x.eQl]? = some (sr2lnkrexBody 5 2 x.iDiv x.iPow x.iLog sr2h2qerQloE) ∧
  P[x.eQh]? = some (sr2lnkrexBody 5 2 x.iDiv x.iPow x.iLog sr2h2qerQhiE) ∧
  P[x.eHB]? = some (sr2lnkrexBody 5 2 x.iDiv x.iPow x.iLog sr2h2qerHBrF) ∧
  P[x.eWt]? = some (sr2lnkrexBody 5 2 x.iDiv x.iPow x.iLog sr2h2qerWtE) ∧
  P[x.eOm]? = some (sr2lnkrexBody 5 2 x.iDiv x.iPow x.iLog sr2h2qerOmF) ∧
  P[x.eRd]? = some (sr2lnkrexBody 5 2 x.iDiv x.iPow x.iLog sr2h2qerRedF) ∧
  P[x.iDiv]? = some srDivNatBody ∧ P[x.iPow]? = some paPow2Body ∧ P[x.iLog]? = some srLog2Body

/-- The record/descriptor fill body. -/
def sr2h2qerRecBody (x : Sr2h2qerIdx) : Stmt :=
  .call x.fRa [v 0, v 1, v 2, v 3] 5 ;;
  .call x.fRb [v 0, v 1 +' k 1, v 2, v 3] 5 ;;
  .call x.fQl [v 0, v 1 +' k 2, v 2, v 3] 5 ;;
  .call x.fQh [v 0, v 1 +' k 3, v 2, v 3] 5 ;;
  .call x.fHB [v 0, v 1 +' k 4, v 2, v 3] 5 ;;
  .call x.fWt [v 0, v 1 +' k 5, v 2, v 3] 5 ;;
  .call x.fOm [v 0, v 4, v 2, v 3] 5 ;;
  .call x.fRd [v 0, v 4 +' k 1, v 2, v 3] 5

/-- Memory cells kept by a fill. -/
theorem sr2h2qer_keep {μ μ' : ℕ → ℤ} {PB O1 K1 O2 K2 n : ℕ} {x : ℕ → ℤ}
    (hfr : ∀ a < PB, (∀ i < n, a ≠ O1 + K1 * i) → μ' a = μ a)
    (h : ∀ i < n, μ (O2 + K2 * i) = x i)
    (hd : ∀ i < n, O2 + K2 * i < PB ∧ ∀ i' < n, O2 + K2 * i ≠ O1 + K1 * i') :
    ∀ i < n, μ' (O2 + K2 * i) = x i := fun i hi => by
  rw [hfr _ (hd i hi).1 (hd i hi).2]; exact h i hi


/-- The common time bound of an expression. -/
def sr2h2qerTM (cw : List ℕ) : ℕ :=
  sr2h2qerPreT (cw.getD 3 0) (cw.getD 2 0) + 3300 + 60 * cw.getD 4 0

theorem sr2h2qerTM_ge (cw : List ℕ) : 8000 ≤ sr2h2qerTM cw := by
  unfold sr2h2qerTM sr2h2qerPreT; omega

/-- Time of the record fills. -/
def sr2h2qerRecT (E tM : ℕ) : ℕ := 8 * (E * (tM + 140) + 10) + 400

set_option maxHeartbeats 8000000 in
theorem sr2h2qerRec_meets {lim : Limits} {P : Program} {d pR : ℕ} {x : Sr2h2qerIdx}
    (hp : P[pR]? = some (sr2h2qerRecBody x)) (hPg : Sr2h2qerPg P x)
    {μ μ0 : ℕ → ℤ} {IN PB CTX E EA DSC : ℕ} {cw : List ℕ} {er : ℕ → List ℕ}
    {cls : List (ℕ × List ℕ)} {ca cb sj qlo qhi h0' : ℕ → ℕ}
    (F : Sr2h2qerFx lim IN PB CTX E μ0 cw er cls ca cb sj qlo qhi h0')
    (hμ : ∀ a < IN, μ a = μ0 a) (hEA : IN ≤ EA) (hED : EA + 6 * E + 6 ≤ DSC)
    (hDP : DSC + 2 * E + 1 ≤ PB) (hsp : PB + 19 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h6 : (6 : ℤ) ≤ lim.word)
    (hd : d + 2 < lim.depth) :
    Meets lim P pR d [(E : ℤ), (EA : ℤ), (PB : ℤ), (CTX : ℤ), (DSC : ℤ)] μ
      (sr2h2qerRecT E (sr2h2qerTM cw)) fun _ μ' =>
      ((∀ i < E, μ' (EA + 6 * i) = (ca i : ℤ)) ∧
       (∀ i < E, μ' (EA + 1 + 6 * i) = (cb i : ℤ)) ∧
       (∀ i < E, μ' (EA + 2 + 6 * i) = (qlo i : ℤ)) ∧
       (∀ i < E, μ' (EA + 3 + 6 * i) = (qhi i : ℤ)) ∧
       (∀ i < E, μ' (EA + 4 + 6 * i) = (sr2h2qerHBrV cls cw (er i) : ℤ)) ∧
       (∀ i < E, μ' (EA + 5 + 6 * i) = ((cw.getD 16 0 + 2 * i : ℕ) : ℤ)) ∧
       (∀ i < E, μ' (DSC + 2 * i) = (sr2h2qerOmVal cls cw (er i) : ℤ)) ∧
       (∀ i < E, μ' (DSC + 1 + 2 * i) = (sr2h2qerRedV cls cw (er i) : ℤ))) ∧
      ∀ a < PB, (a < EA ∨ EA + 6 * E ≤ a) → (a < DSC ∨ DSC + 2 * E ≤ a) → μ' a = μ a := by
  obtain ⟨pRa, pRb, pQl, pQh, pHB, pWt, pOm, pRd, eRa, eRb, eQl, eQh, eHB, eWt, eOm, eRd,
    hdiv, hpow, hlog⟩ := hPg
  refine Meets.of_body hp ?_
  unfold sr2h2qerRecBody sr2h2qerRecT
  have hS' := F.I.hPS
  have hS := F.I.hSW
  have hIP := F.I.hIP
  have hcw := F.I.hcwIN
  have hM := sr2h2qerTM_ge cw
  have hCw : (CTX : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : CTX ≤ lim.space)) hS
  have hμ1 := hμ
  light_call (sr2h2qerFillF_meets (d := d + 1) (D := 19) (K := 6) (e := sr2h2qerRaE) (f := ca)
    (IN := IN) (μ0 := μ0) (OUT := EA) (n := E) (PB := PB) (CTX := CTX) (tE := sr2h2qerTM cw)
    pRa eRa hdiv hpow hlog (by omega) (by omega) hμ1 (by omega) sr2h2qer_dep_Ra (by omega) hS (by omega) hCw (by omega)
    (fun i hi ν hag => (F.g_ra hag hi).mono (by unfold sr2h2qerTM; omega))) using sr2h2qerFillT with r μ2 ⟨h1_1, f1⟩
  have hμ2 : ∀ a < IN, μ2 a = μ0 a := fun a ha => by
    rw [f1 a (by omega) (fun i hi => by omega)]; exact hμ1 a ha
  light_call (sr2h2qerFillF_meets (d := d + 1) (D := 19) (K := 6) (e := sr2h2qerRbE) (f := cb)
    (IN := IN) (μ0 := μ0) (OUT := EA + 1) (n := E) (PB := PB) (CTX := CTX) (tE := sr2h2qerTM cw)
    pRb eRb hdiv hpow hlog (by omega) (by omega) hμ2 (by omega) sr2h2qer_dep_Rb (by omega) hS (by omega) hCw (by omega)
    (fun i hi ν hag => (F.g_rb hag hi).mono (by unfold sr2h2qerTM; omega))) using sr2h2qerFillT with r μ3 ⟨h2_2, f2⟩
  have hμ3 : ∀ a < IN, μ3 a = μ0 a := fun a ha => by
    rw [f2 a (by omega) (fun i hi => by omega)]; exact hμ2 a ha
  have h1_2 := sr2h2qer_keep f2 h1_1 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  light_call (sr2h2qerFillF_meets (d := d + 1) (D := 19) (K := 6) (e := sr2h2qerQloE) (f := qlo)
    (IN := IN) (μ0 := μ0) (OUT := EA + 2) (n := E) (PB := PB) (CTX := CTX) (tE := sr2h2qerTM cw)
    pQl eQl hdiv hpow hlog (by omega) (by omega) hμ3 (by omega) sr2h2qer_dep_Qlo (by omega) hS (by omega) hCw (by omega)
    (fun i hi ν hag => (F.g_qlo hag hi).mono (by unfold sr2h2qerTM; omega))) using sr2h2qerFillT with r μ4 ⟨h3_3, f3⟩
  have hμ4 : ∀ a < IN, μ4 a = μ0 a := fun a ha => by
    rw [f3 a (by omega) (fun i hi => by omega)]; exact hμ3 a ha
  have h1_3 := sr2h2qer_keep f3 h1_2 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  have h2_3 := sr2h2qer_keep f3 h2_2 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  light_call (sr2h2qerFillF_meets (d := d + 1) (D := 19) (K := 6) (e := sr2h2qerQhiE) (f := qhi)
    (IN := IN) (μ0 := μ0) (OUT := EA + 3) (n := E) (PB := PB) (CTX := CTX) (tE := sr2h2qerTM cw)
    pQh eQh hdiv hpow hlog (by omega) (by omega) hμ4 (by omega) sr2h2qer_dep_Qhi (by omega) hS (by omega) hCw (by omega)
    (fun i hi ν hag => (F.g_qhi hag hi).mono (by unfold sr2h2qerTM; omega))) using sr2h2qerFillT with r μ5 ⟨h4_4, f4⟩
  have hμ5 : ∀ a < IN, μ5 a = μ0 a := fun a ha => by
    rw [f4 a (by omega) (fun i hi => by omega)]; exact hμ4 a ha
  have h1_4 := sr2h2qer_keep f4 h1_3 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  have h2_4 := sr2h2qer_keep f4 h2_3 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  have h3_4 := sr2h2qer_keep f4 h3_3 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  light_call (sr2h2qerFillF_meets (d := d + 1) (D := 19) (K := 6) (e := sr2h2qerHBrF) (f := (fun i => sr2h2qerHBrV cls cw (er i)))
    (IN := IN) (μ0 := μ0) (OUT := EA + 4) (n := E) (PB := PB) (CTX := CTX) (tE := sr2h2qerTM cw)
    pHB eHB hdiv hpow hlog (by omega) (by omega) hμ5 (by omega) sr2h2qer_dep_HBr (by omega) hS (by omega) hCw (by omega)
    (fun i hi ν hag => (F.g_hbr hag hi).mono (by unfold sr2h2qerTM; omega))) using sr2h2qerFillT with r μ6 ⟨h5_5, f5⟩
  have hμ6 : ∀ a < IN, μ6 a = μ0 a := fun a ha => by
    rw [f5 a (by omega) (fun i hi => by omega)]; exact hμ5 a ha
  have h1_5 := sr2h2qer_keep f5 h1_4 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  have h2_5 := sr2h2qer_keep f5 h2_4 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  have h3_5 := sr2h2qer_keep f5 h3_4 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  have h4_5 := sr2h2qer_keep f5 h4_4 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  light_call (sr2h2qerFillF_meets (d := d + 1) (D := 19) (K := 6) (e := sr2h2qerWtE) (f := (fun i => cw.getD 16 0 + 2 * i))
    (IN := IN) (μ0 := μ0) (OUT := EA + 5) (n := E) (PB := PB) (CTX := CTX) (tE := sr2h2qerTM cw)
    pWt eWt hdiv hpow hlog (by omega) (by omega) hμ6 (by omega) sr2h2qer_dep_Wt (by omega) hS (by omega) hCw (by omega)
    (fun i hi ν hag => (F.g_wt hag hi).mono (by unfold sr2h2qerTM; omega))) using sr2h2qerFillT with r μ7 ⟨h6_6, f6⟩
  have hμ7 : ∀ a < IN, μ7 a = μ0 a := fun a ha => by
    rw [f6 a (by omega) (fun i hi => by omega)]; exact hμ6 a ha
  have h1_6 := sr2h2qer_keep f6 h1_5 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  have h2_6 := sr2h2qer_keep f6 h2_5 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  have h3_6 := sr2h2qer_keep f6 h3_5 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  have h4_6 := sr2h2qer_keep f6 h4_5 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  have h5_6 := sr2h2qer_keep f6 h5_5 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  light_call (sr2h2qerFillF_meets (d := d + 1) (D := 19) (K := 2) (e := sr2h2qerOmF) (f := (fun i => sr2h2qerOmVal cls cw (er i)))
    (IN := IN) (μ0 := μ0) (OUT := DSC) (n := E) (PB := PB) (CTX := CTX) (tE := sr2h2qerTM cw)
    pOm eOm hdiv hpow hlog (by omega) (by omega) hμ7 (by omega) sr2h2qer_dep_Om (by omega) hS (by omega) hCw (by omega)
    (fun i hi ν hag => (F.g_om hag hi).mono (by unfold sr2h2qerTM; omega))) using sr2h2qerFillT with r μ8 ⟨h7_7, f7⟩
  have hμ8 : ∀ a < IN, μ8 a = μ0 a := fun a ha => by
    rw [f7 a (by omega) (fun i hi => by omega)]; exact hμ7 a ha
  have h1_7 := sr2h2qer_keep f7 h1_6 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  have h2_7 := sr2h2qer_keep f7 h2_6 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  have h3_7 := sr2h2qer_keep f7 h3_6 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  have h4_7 := sr2h2qer_keep f7 h4_6 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  have h5_7 := sr2h2qer_keep f7 h5_6 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  have h6_7 := sr2h2qer_keep f7 h6_6 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  light_call (sr2h2qerFillF_meets (d := d + 1) (D := 19) (K := 2) (e := sr2h2qerRedF) (f := (fun i => sr2h2qerRedV cls cw (er i)))
    (IN := IN) (μ0 := μ0) (OUT := DSC + 1) (n := E) (PB := PB) (CTX := CTX) (tE := sr2h2qerTM cw)
    pRd eRd hdiv hpow hlog (by omega) (by omega) hμ8 (by omega) sr2h2qer_dep_Red (by omega) hS (by omega) hCw (by omega)
    (fun i hi ν hag => (F.g_red hag hi).mono (by unfold sr2h2qerTM; omega))) using sr2h2qerFillT with r μ9 ⟨h8_8, f8⟩
  have hμ9 : ∀ a < IN, μ9 a = μ0 a := fun a ha => by
    rw [f8 a (by omega) (fun i hi => by omega)]; exact hμ8 a ha
  have h1_8 := sr2h2qer_keep f8 h1_7 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  have h2_8 := sr2h2qer_keep f8 h2_7 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  have h3_8 := sr2h2qer_keep f8 h3_7 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  have h4_8 := sr2h2qer_keep f8 h4_7 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  have h5_8 := sr2h2qer_keep f8 h5_7 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  have h6_8 := sr2h2qer_keep f8 h6_7 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  have h7_8 := sr2h2qer_keep f8 h7_7 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  refine ⟨⟨h1_8, h2_8, h3_8, h4_8, h5_8, h6_8, h7_8, h8_8⟩, fun a ha hA hD => ?_⟩
  show μ9 a = μ a
  rw [f8 a ha (fun i hi => by omega), f7 a ha (fun i hi => by omega), f6 a ha (fun i hi => by omega), f5 a ha (fun i hi => by omega), f4 a ha (fun i hi => by omega), f3 a ha (fun i hi => by omega), f2 a ha (fun i hi => by omega), f1 a ha (fun i hi => by omega)]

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
# Hub planner stage E: the weight totals `D0, D1, D2` (`ModSr2Hub2PlanQCoreERDst`)

Prefix `sr2h2qer`. `sr2h2qerDBody x`, args `[0 E, 1 CTX, 2 CTX2, 3 T0, 4 PB]`: three strided
(stride 1) fills `T0 + tE + i := sr2h2qerCWF t` at edge `i` (context `CTX`), then three
`sr2h2qerSumBody` calls writing `CTX2 + 9 + t := max 1 (Σ_i ...)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The procedure indices of the weight-total stage. -/
structure Sr2h2qerDIdx where
  fC0 : ℕ
  fC1 : ℕ
  fC2 : ℕ
  eC0 : ℕ
  eC1 : ℕ
  eC2 : ℕ
  fS : ℕ
  iDiv : ℕ
  iPow : ℕ
  iLog : ℕ

def Sr2h2qerDPg (P : Program) (x : Sr2h2qerDIdx) : Prop :=
  P[x.fC0]? = some (sr2h2qerFillBody x.eC0 1) ∧ P[x.fC1]? = some (sr2h2qerFillBody x.eC1 1) ∧
  P[x.fC2]? = some (sr2h2qerFillBody x.eC2 1) ∧
  P[x.eC0]? = some (sr2lnkrexBody 5 2 x.iDiv x.iPow x.iLog (sr2h2qerCWF 0)) ∧
  P[x.eC1]? = some (sr2lnkrexBody 5 2 x.iDiv x.iPow x.iLog (sr2h2qerCWF 1)) ∧
  P[x.eC2]? = some (sr2lnkrexBody 5 2 x.iDiv x.iPow x.iLog (sr2h2qerCWF 2)) ∧
  P[x.fS]? = some sr2h2qerSumBody ∧
  P[x.iDiv]? = some srDivNatBody ∧ P[x.iPow]? = some paPow2Body ∧ P[x.iLog]? = some srLog2Body

def sr2h2qerDBody (x : Sr2h2qerDIdx) : Stmt :=
  .call x.fC0 [v 0, v 3, v 4, v 1] 5 ;;
  .call x.fC1 [v 0, v 3 +' v 0, v 4, v 1] 5 ;;
  .call x.fC2 [v 0, v 3 +' k 2 *' v 0, v 4, v 1] 5 ;;
  .call x.fS [v 0, v 3, v 2 +' k 9] 5 ;;
  .call x.fS [v 0, v 3 +' v 0, v 2 +' k 10] 5 ;;
  .call x.fS [v 0, v 3 +' k 2 *' v 0, v 2 +' k 11] 5

theorem sr2h2qer_dep_Cwf (t : ℕ) (ht : t < 3) : 5 + sr2lnkrexDep (sr2h2qerCWF t) ≤ 21 := by
  interval_cases t <;> decide +kernel

/-- The weight-total expression bound of the candidate fills. -/
def sr2h2qerTC (cw : List ℕ) : ℕ := sr2h2qerPreT (cw.getD 3 0) (cw.getD 2 0) + 6000 + 30 * cw.getD 4 0

section
variable {lim : Limits} {IN PB CTX E D : ℕ} {μ ν : ℕ → ℤ} {cw : List ℕ} {er : ℕ → List ℕ}
  {cls : List (ℕ × List ℕ)} {ca cb sj qlo qhi h0 : ℕ → ℕ} {N OUT p : ℕ}

/-- The extra bounds of the candidate-weight expressions. -/
structure Sr2h2qerCwB (lim : Limits) (E : ℕ) (cw : List ℕ) (er : ℕ → List ℕ)
    (cls : List (ℕ × List ℕ)) (qlo qhi h0 : ℕ → ℕ) : Prop where
  hcand : ∀ p < E, (((qhi p - qlo p) * h0 p : ℕ) : ℤ) ≤ lim.word
  hτ : ∀ t < 3, ∀ p < E, (er p).getD 4 0 < cls.length →
      ((sr2h2qerCwVal t cls cw (er p) (qlo p) (qhi p) (h0 p) : ℕ) : ℤ) ≤ lim.word ∧
      ((2 ^ (cw.getD 4 0 - sr2h2qerRo cls (cw.getD 3 0) (cw.getD 4 0) ((er p).getD 4 0)) +
        (cw.getD 4 0 - sr2h2qerRo cls (cw.getD 3 0) (cw.getD 4 0) ((er p).getD 4 0)) + 1 : ℕ) : ℤ) ≤ lim.word ∧
      (sr2h2qerTl (sr2h2qerLv (cw.getD 3 0)) (sr2h2qerEo cls (cw.getD 3 0) ((er p).getD 4 0)) ≠ 1 →
        ((sr2h2qerK2 (sr2h2qerLv (cw.getD 3 0)) (sr2h2qerEo cls (cw.getD 3 0) ((er p).getD 4 0)) *
          2 ^ (cw.getD 4 0 - sr2h2qerRo cls (cw.getD 3 0) (cw.getD 4 0) ((er p).getD 4 0)) * 2 : ℕ) : ℤ) ≤ lim.word) ∧
      ((4 * 2 ^ (cw.getD 4 0 - sr2h2qerRo cls (cw.getD 3 0) (cw.getD 4 0) ((er p).getD 4 0)) : ℕ) : ℤ) ≤ lim.word

theorem Sr2h2qerFb.g_cwf (F : Sr2h2qerFb lim IN PB CTX E μ cw er cls ca cb sj qlo qhi h0)
    (B : Sr2h2qerCwB lim E cw er cls qlo qhi h0) (t : ℕ) (ht : t < 3)
    (hag : ∀ a < IN, ν a = μ a) (hp : p < E) :
    Sr2lnkrexG lim.word lim.space PB D ν (sr2h2qerCWF t) [N, OUT, PB, CTX, p]
      (sr2h2qerCwVal t cls cw (er p) (qlo p) (qhi p) (h0 p)) (sr2h2qerTC cw) := by
  obtain ⟨h1, h2, h3⟩ := F.hqlo p hp
  obtain ⟨h4, h5, h6⟩ := F.hqhi p hp
  obtain ⟨h7, h8, h9⟩ := F.hh0 p hp
  have := F.I.hIP
  exact (sr2h2qer_g_CWF t (F.rd hag hp) (F.Cl.congr F.I.hIP hag) F.hwS F.hW (by omega)
    (by rw [hag _ h1]; exact h2) (by rw [hag _ h4]; exact h5) h6 h3 (by omega)
    (by rw [hag _ h7]; exact h8) h9 (B.hcand p hp) (B.hτ t ht p hp)).mono (by unfold sr2h2qerTC; omega)

end


/-- The weight total `D_t`. -/
def sr2h2qerDval (t E : ℕ) (cls : List (ℕ × List ℕ)) (cw : List ℕ) (er : ℕ → List ℕ)
    (qlo qhi h0 : ℕ → ℕ) : ℕ :=
  max 1 (∑ i ∈ Finset.range E, sr2h2qerCwVal t cls cw (er i) (qlo i) (qhi i) (h0 i))

/-- Time of the weight-total stage. -/
def sr2h2qerDT (E tC : ℕ) : ℕ := 3 * (E * (tC + 140) + 10) + 3 * sr2h2qerSumT E + 400

set_option maxHeartbeats 8000000 in
theorem sr2h2qerD_meets {lim : Limits} {P : Program} {d pD : ℕ} {x : Sr2h2qerDIdx}
    (hp : P[pD]? = some (sr2h2qerDBody x)) (hPg : Sr2h2qerDPg P x)
    {μ : ℕ → ℤ} {IN PB CTX E CTX2 T0 : ℕ} {cw : List ℕ} {er : ℕ → List ℕ}
    {cls : List (ℕ × List ℕ)} {ca cb sj qlo qhi h0 : ℕ → ℕ}
    (F : Sr2h2qerFb lim IN PB CTX E μ cw er cls ca cb sj qlo qhi h0)
    (B : Sr2h2qerCwB lim E cw er cls qlo qhi h0)
    (hIC : IN ≤ CTX2) (hCT : CTX2 + 21 ≤ T0) (hTP : T0 + 3 * E ≤ PB) (hsp : PB + 21 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h6 : (6 : ℤ) ≤ lim.word)
    (hDW : ∀ t < 3, ((∑ i ∈ Finset.range E, sr2h2qerCwVal t cls cw (er i) (qlo i) (qhi i) (h0 i) : ℕ) : ℤ) ≤ lim.word)
    (hd : d + 2 < lim.depth) :
    Meets lim P pD d [(E : ℤ), (CTX : ℤ), (CTX2 : ℤ), (T0 : ℤ), (PB : ℤ)] μ
      (sr2h2qerDT E (sr2h2qerTC cw)) fun _ μ' =>
      ((μ' (CTX2 + 9) = (sr2h2qerDval 0 E cls cw er qlo qhi h0 : ℤ)) ∧
       (μ' (CTX2 + 10) = (sr2h2qerDval 1 E cls cw er qlo qhi h0 : ℤ)) ∧
       (μ' (CTX2 + 11) = (sr2h2qerDval 2 E cls cw er qlo qhi h0 : ℤ))) ∧
      ∀ a < PB, (a < T0 ∨ T0 + 3 * E ≤ a) → a ≠ CTX2 + 9 → a ≠ CTX2 + 10 → a ≠ CTX2 + 11 →
        μ' a = μ a := by
  obtain ⟨pC0, pC1, pC2, eC0, eC1, eC2, pS, hdiv, hpow, hlog⟩ := hPg
  refine Meets.of_body hp ?_
  unfold sr2h2qerDBody sr2h2qerDT sr2h2qerSumT
  have hS' := F.I.hPS
  have hS := F.I.hSW
  have hIP := F.I.hIP
  have hcw := F.I.hcwIN
  have hM : 8000 ≤ sr2h2qerTC cw := by unfold sr2h2qerTC sr2h2qerPreT; omega
  have hCw : (CTX : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : CTX ≤ lim.space)) hS
  have hμ1 : ∀ a < IN, μ a = μ a := fun _ _ => rfl
  light_call (sr2h2qerFillF_meets (d := d + 1) (D := 21) (K := 1) (e := sr2h2qerCWF 0)
    (f := fun i => sr2h2qerCwVal 0 cls cw (er i) (qlo i) (qhi i) (h0 i))
    (IN := IN) (μ0 := μ) (OUT := T0) (n := E) (PB := PB) (CTX := CTX) (tE := sr2h2qerTC cw)
    pC0 eC0 hdiv hpow hlog (by omega) (by omega) hμ1 (by omega) (sr2h2qer_dep_Cwf 0 (by omega))
    (by omega) hS (by omega) hCw (by omega)
    (fun i hi ν hag => F.g_cwf B 0 (by omega) hag hi)) using sr2h2qerFillT with r μ2 ⟨h1, f1⟩
  have hμ2 : ∀ a < IN, μ2 a = μ a := fun a ha => by
    rw [f1 a (by omega) (fun i hi => by omega)]
  light_call (sr2h2qerFillF_meets (d := d + 1) (D := 21) (K := 1) (e := sr2h2qerCWF 1)
    (f := fun i => sr2h2qerCwVal 1 cls cw (er i) (qlo i) (qhi i) (h0 i))
    (IN := IN) (μ0 := μ) (OUT := T0 + E) (n := E) (PB := PB) (CTX := CTX) (tE := sr2h2qerTC cw)
    pC1 eC1 hdiv hpow hlog (by omega) (by omega) hμ2 (by omega) (sr2h2qer_dep_Cwf 1 (by omega))
    (by omega) hS (by omega) hCw (by omega)
    (fun i hi ν hag => F.g_cwf B 1 (by omega) hag hi)) using sr2h2qerFillT with r μ3 ⟨h2, f2⟩
  have hμ3 : ∀ a < IN, μ3 a = μ a := fun a ha => by
    rw [f2 a (by omega) (fun i hi => by omega)]; exact hμ2 a ha
  have h1' := sr2h2qer_keep f2 h1 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  light_call (sr2h2qerFillF_meets (d := d + 1) (D := 21) (K := 1) (e := sr2h2qerCWF 2)
    (f := fun i => sr2h2qerCwVal 2 cls cw (er i) (qlo i) (qhi i) (h0 i))
    (IN := IN) (μ0 := μ) (OUT := T0 + 2 * E) (n := E) (PB := PB) (CTX := CTX) (tE := sr2h2qerTC cw)
    pC2 eC2 hdiv hpow hlog (by omega) (by omega) hμ3 (by omega) (sr2h2qer_dep_Cwf 2 (by omega))
    (by omega) hS (by omega) hCw (by omega)
    (fun i hi ν hag => F.g_cwf B 2 (by omega) hag hi)) using sr2h2qerFillT with r μ4 ⟨h3, f3⟩
  have h1'' := sr2h2qer_keep f3 h1' (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  have h2' := sr2h2qer_keep f3 h2 (fun i hi => ⟨by omega, fun i' hi' => by omega⟩)
  have x0 : ∀ i < E, μ4 (T0 + i) = ((sr2h2qerCwVal 0 cls cw (er i) (qlo i) (qhi i) (h0 i) : ℕ) : ℤ) :=
    fun i hi => by simpa using h1'' i hi
  have x1 : ∀ i < E, μ4 (T0 + E + i) = ((sr2h2qerCwVal 1 cls cw (er i) (qlo i) (qhi i) (h0 i) : ℕ) : ℤ) :=
    fun i hi => by simpa using h2' i hi
  have x2 : ∀ i < E, μ4 (T0 + 2 * E + i) = ((sr2h2qerCwVal 2 cls cw (er i) (qlo i) (qhi i) (h0 i) : ℕ) : ℤ) :=
    fun i hi => by simpa using h3 i hi
  light_call (sr2h2qerSum_meets (d := d + 1) (E := E) (T := T0) (OUT := CTX2 + 9)
    (fun i => sr2h2qerCwVal 0 cls cw (er i) (qlo i) (qhi i) (h0 i)) pS hsw x0 (by omega) (by omega)
    (by omega) (hDW 0 (by omega))) using sr2h2qerSumT, sr2h2qerFillT with r μ5 ⟨s1, g1⟩
  have x1' : ∀ i < E, μ5 (T0 + E + i) = ((sr2h2qerCwVal 1 cls cw (er i) (qlo i) (qhi i) (h0 i) : ℕ) : ℤ) :=
    fun i hi => by rw [g1 _ (by omega)]; exact x1 i hi
  have x2' : ∀ i < E, μ5 (T0 + 2 * E + i) = ((sr2h2qerCwVal 2 cls cw (er i) (qlo i) (qhi i) (h0 i) : ℕ) : ℤ) :=
    fun i hi => by rw [g1 _ (by omega)]; exact x2 i hi
  light_call (sr2h2qerSum_meets (d := d + 1) (E := E) (T := T0 + E) (OUT := CTX2 + 10)
    (fun i => sr2h2qerCwVal 1 cls cw (er i) (qlo i) (qhi i) (h0 i)) pS hsw x1' (by omega) (by omega)
    (by omega) (hDW 1 (by omega))) using sr2h2qerSumT, sr2h2qerFillT with r μ6 ⟨s2, g2⟩
  have x2'' : ∀ i < E, μ6 (T0 + 2 * E + i) = ((sr2h2qerCwVal 2 cls cw (er i) (qlo i) (qhi i) (h0 i) : ℕ) : ℤ) :=
    fun i hi => by rw [g2 _ (by omega)]; exact x2' i hi
  light_call (sr2h2qerSum_meets (d := d + 1) (E := E) (T := T0 + 2 * E) (OUT := CTX2 + 11)
    (fun i => sr2h2qerCwVal 2 cls cw (er i) (qlo i) (qhi i) (h0 i)) pS hsw x2'' (by omega) (by omega)
    (by omega) (hDW 2 (by omega))) using sr2h2qerSumT, sr2h2qerFillT with r μ7 ⟨s3, g3⟩
  refine ⟨⟨?_, ?_, ?_⟩, fun a ha hA h9 h10 h11 => ?_⟩
  · show μ7 (CTX2 + 9) = _
    rw [g3 _ (by omega), g2 _ (by omega), s1]; rfl
  · show μ7 (CTX2 + 10) = _
    rw [g3 _ (by omega), s2]; rfl
  · show μ7 (CTX2 + 11) = _
    rw [s3]; rfl
  · show μ7 a = μ a
    rw [g3 a h11, g2 a h10, g1 a h9, f3 a ha (fun i hi => by omega), f2 a ha (fun i hi => by omega),
      f1 a ha (fun i hi => by omega)]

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
# Hub planner stage E: moving the input facts to the second context (`ModSr2Hub2PlanQCoreERShift`)

Prefix `sr2h2qer`. The stage first reads the context `CTX` (words `9..11` unused), computes
`D0, D1, D2` and writes them into the copy `CTX2` of the context. `Sr2h2qerFb.shift` moves all
facts `Sr2h2qerFb` to the copy: memory `μ1`, agreeing below `IN` with `μ`, context `cw1` equal
to `cw0` outside words `9..11`, with `IN ≤ CTX2`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The context with words `9, 10, 11` replaced. -/
def sr2h2qerSetD (cw : List ℕ) (d0 d1 d2 : ℕ) : List ℕ :=
  ((cw.set 9 d0).set 10 d1).set 11 d2

theorem sr2h2qerSetD_ne (cw : List ℕ) (d0 d1 d2 k : ℕ) (hk : k < 9 ∨ 12 ≤ k) :
    (sr2h2qerSetD cw d0 d1 d2).getD k 0 = cw.getD k 0 := by
  unfold sr2h2qerSetD
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
    List.getElem?_set_ne (by omega)]

theorem sr2h2qerSetD_9 (cw : List ℕ) (d0 d1 d2 : ℕ) (h : 12 ≤ cw.length) :
    (sr2h2qerSetD cw d0 d1 d2).getD 9 0 = d0 := by
  unfold sr2h2qerSetD
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
    List.getElem?_set_self (by omega)]; rfl

theorem sr2h2qerSetD_10 (cw : List ℕ) (d0 d1 d2 : ℕ) (h : 12 ≤ cw.length) :
    (sr2h2qerSetD cw d0 d1 d2).getD 10 0 = d1 := by
  unfold sr2h2qerSetD
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp; omega)]; rfl

theorem sr2h2qerSetD_11 (cw : List ℕ) (d0 d1 d2 : ℕ) (h : 12 ≤ cw.length) :
    (sr2h2qerSetD cw d0 d1 d2).getD 11 0 = d2 := by
  unfold sr2h2qerSetD
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_set_self (by simp; omega)]; rfl

theorem sr2h2qerHBrV_congr {cw cw1 : List ℕ} (cls : List (ℕ × List ℕ)) (er : List ℕ)
    (h3 : cw1.getD 3 0 = cw.getD 3 0) (h4 : cw1.getD 4 0 = cw.getD 4 0)
    (h5 : cw1.getD 5 0 = cw.getD 5 0) (h14 : cw1.getD 14 0 = cw.getD 14 0) :
    sr2h2qerHBrV cls cw1 er = sr2h2qerHBrV cls cw er := by
  unfold sr2h2qerHBrV; rw [h3, h4, h5, h14]

theorem sr2h2qerRedV_congr {cw cw1 : List ℕ} (cls : List (ℕ × List ℕ)) (er : List ℕ)
    (h3 : cw1.getD 3 0 = cw.getD 3 0) (h4 : cw1.getD 4 0 = cw.getD 4 0)
    (h7 : cw1.getD 7 0 = cw.getD 7 0) (h8 : cw1.getD 8 0 = cw.getD 8 0) :
    sr2h2qerRedV cls cw1 er = sr2h2qerRedV cls cw er := by
  unfold sr2h2qerRedV; rw [h3, h4, h7, h8]

theorem Sr2h2qerFb.shift {lim : Limits} {IN IN' PB CTX CTX2 E : ℕ} {μ μ1 : ℕ → ℤ}
    {cw0 cw1 : List ℕ} {er : ℕ → List ℕ} {cls : List (ℕ × List ℕ)}
    {ca cb sj qlo qhi h0 : ℕ → ℕ}
    (F : Sr2h2qerFb lim IN PB CTX E μ cw0 er cls ca cb sj qlo qhi h0)
    (hrel : ∀ k, (k < 9 ∨ 12 ≤ k) → cw1.getD k 0 = cw0.getD k 0)
    (hag : ∀ a < IN, μ1 a = μ a)
    (hc1 : ∀ k < 21, μ1 (CTX2 + k) = (cw1.getD k 0 : ℤ))
    (hcw1W : ∀ k < 21, (cw1.getD k 0 : ℤ) ≤ lim.word)
    (hII : IN ≤ IN') (hCI : CTX2 + 21 ≤ IN') (hIP : IN' ≤ PB) :
    Sr2h2qerFb lim IN' PB CTX2 E μ1 cw1 er cls ca cb sj qlo qhi h0 := by
  have r0 := hrel 0 (by omega); have r1 := hrel 1 (by omega); have r2 := hrel 2 (by omega)
  have r3 := hrel 3 (by omega); have r4 := hrel 4 (by omega); have r5 := hrel 5 (by omega)
  have r6 := hrel 6 (by omega); have r7 := hrel 7 (by omega); have r8 := hrel 8 (by omega)
  have r12 := hrel 12 (by omega); have r13 := hrel 13 (by omega); have r14 := hrel 14 (by omega)
  have r15 := hrel 15 (by omega); have r16 := hrel 16 (by omega)
  obtain ⟨I, Cl, hwS, hW, hca, hsj, hcb, hqlo, hqhi, hHB, hP, hRed, h3Q, hWt, hh0⟩ := F
  refine ⟨⟨hc1, hCI, fun p hp k hk => ?_, ?_, hIP, I.hPS, I.hS4, I.hSW, hcw1W, I.herS⟩, ?_, ?_, ?_,
    fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_,
    ?_, fun p hp => ?_, ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [r0]; have := I.herIN
    rw [hag _ (by omega)]; exact I.her p hp k hk
  · rw [r0]; have := I.herIN; omega
  · rw [r1, r2]; exact Cl.congr hII hag
  · rw [r4]; exact hwS
  · rw [r3]; exact hW
  · rw [r6, r15]; obtain ⟨a, b, c⟩ := hca p hp
    exact ⟨by omega, by rw [hag _ a]; exact b, c⟩
  · rw [r13]; obtain ⟨a, b⟩ := hsj p hp
    exact ⟨by omega, by rw [hag _ a]; exact b⟩
  · rw [r6, r15]; obtain ⟨a, b, c⟩ := hcb p hp
    exact ⟨by omega, by rw [hag _ a]; exact b, c⟩
  · rw [r12, r3]; obtain ⟨a, b, c⟩ := hqlo p hp
    exact ⟨by omega, by rw [hag _ a]; exact b, c⟩
  · rw [r12, r3]; obtain ⟨a, b, c⟩ := hqhi p hp
    exact ⟨by omega, by rw [hag _ a]; exact b, c⟩
  · rw [sr2h2qerHBrV_congr _ _ r3 r4 r5 r14]; rw [r4] at *; exact hHB p hp
  · rw [r4]; exact hP
  · rw [sr2h2qerRedV_congr _ _ r3 r4 r7 r8]; exact hRed p hp
  · rw [r7]; exact h3Q
  · rw [r16]; exact hWt p hp
  · rw [r5, r3]; obtain ⟨a, b, c⟩ := hh0 p hp
    exact ⟨by omega, by rw [hag _ a]; exact b, c⟩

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
# Hub planner stage E: the bucket lists of the edge records (`ModSr2Hub2PlanQCoreERBk`)

Prefix `sr2h2qer`. `sr2h2qerBkBody`, args `sr2h2qerBkArgs E EA HEAD NXT` (`0 E, 1 EA,
14 HEAD, 15 NXT`, the rest `0`): for every record `q < E` it pushes `q` on the list of
`max(EA[6q], EA[6q + 1])` (`sr2lcpRecC`). `HEAD` must hold `-1` on `[0, V)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The bucket pass. -/
def sr2h2qerBkBody : Stmt :=
  Stmt.for 16 (v 0)
    (.set 23 (M (v 1 +' k 6 *' v 16)) ;; .set 24 (M (v 1 +' k 6 *' v 16 +' k 1)) ;; sr2lcpRecC)

/-- The arguments of the bucket pass. -/
def sr2h2qerBkArgs (E EA HEAD NXT : ℕ) : List ℤ :=
  [(E : ℤ), (EA : ℤ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (HEAD : ℤ), (NXT : ℤ)]

/-- Time of the bucket pass. -/
def sr2h2qerBkTime (E : ℕ) : ℕ := E * 100 + 10

set_option maxHeartbeats 4000000 in
theorem sr2h2qerBk_meets {lim : Limits} {P : Program} {d iB : ℕ} {μ : ℕ → ℤ}
    {E EA HEAD NXT V : ℕ} (ca cb : ℕ → ℕ) (hP : P[iB]? = some sr2h2qerBkBody)
    (hrec : ∀ q < E, μ (EA + 6 * q) = (ca q : ℤ) ∧ μ (EA + 6 * q + 1) = (cb q : ℤ))
    (hV : ∀ q < E, ca q < V ∧ cb q < V)
    (hhead : ∀ c < V, μ (HEAD + c) = -1)
    (bEA : EA + 6 * E ≤ HEAD) (bH : HEAD + V ≤ NXT) (hspN : NXT + E ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P iB d (sr2h2qerBkArgs E EA HEAD NXT) μ (sr2h2qerBkTime E) fun _ μ' =>
      (∀ c < V, Sr2lcpLL μ' NXT (μ' (HEAD + c)) (sr2lcpBk (fun q => max (ca q) (cb q)) E c)) ∧
      ∀ b, (b < HEAD ∨ NXT + E ≤ b) → μ' b = μ b := by
  refine Meets.of_body hP ?_
  unfold sr2h2qerBkBody sr2h2qerBkTime
  set f := fun q => max (ca q) (cb q) with hf
  set args := sr2h2qerBkArgs E EA HEAD NXT with hargs
  have hle : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hsw
  let I (j : ℕ) (σ : State) : Prop :=
    (∀ r < 16, σ.loc r = frame args r) ∧
    (∀ c < V, Sr2lcpLL σ.mem NXT (σ.mem (HEAD + c)) (sr2lcpBk f j c)) ∧
    ∀ b, (b < HEAD ∨ NXT + j ≤ b) → σ.mem b = μ b
  have hEs : E ≤ lim.space := by omega
  refine Ends.for I E 80
    ⟨fun r hr => by simp [Function.update_of_ne (show r ≠ 16 by omega)],
     fun c hc => by simp [sr2lcpBk, hhead c hc, Sr2lcpLL], fun _ _ => rfl⟩ ?_
    (fun σ _ h => ⟨h.2.1, fun b hb => h.2.2 b (by omega)⟩) ?_ (hle _ hEs)
    (by simp only [Expr.cost]; omega)
  · rintro j ⟨lj, μj⟩ hj h16 ⟨hl, hll, hout⟩
    dsimp only at hl hll hout h16
    have e1 : lj 1 = EA := by simpa [hargs, sr2h2qerBkArgs] using hl 1 (by omega)
    have e14 : lj 14 = HEAD := by simpa [hargs, sr2h2qerBkArgs] using hl 14 (by omega)
    have e15 : lj 15 = NXT := by simpa [hargs, sr2h2qerBkArgs] using hl 15 (by omega)
    obtain ⟨r0, r1⟩ := hrec j hj
    obtain ⟨hca, hcb⟩ := hV j hj
    have hEAj : μj (EA + 6 * j) = (ca j : ℤ) := by
      rw [hout _ (Or.inl (by omega))]; exact r0
    have hEAj1 : μj (EA + 6 * j + 1) = (cb j : ℤ) := by
      rw [hout _ (Or.inl (by omega))]; exact r1
    have gA : SrGives lim ⟨lj, μj⟩ (v 1 +' k 6 *' v 16) ((EA + 6 * j : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_var e1) (sr_gv_mulN (sr_gv_const (c := 6) (by omega)) (sr_gv_var h16)
        (hle _ (by omega))) (hle _ (by omega))
    refine sr_setThen (ca j : ℤ) ?_ (sr_gv_load gA (by omega) hEAj) (by light_time)
    have gA1 : SrGives lim ⟨Function.update lj 23 (ca j : ℤ), μj⟩ (v 1 +' k 6 *' v 16 +' k 1)
        ((EA + 6 * j + 1 : ℕ) : ℤ) :=
      sr_gv_addN (sr_gv_addN (sr_gv_var (by simp [e1])) (sr_gv_mulN
        (sr_gv_const (c := 6) (by omega)) (sr_gv_var (by simp [h16])) (hle _ (by omega)))
        (hle _ (by omega))) (sr_gv_const (c := 1) (by omega)) (hle _ (by omega))
    refine sr_setThen (cb j : ℤ) ?_ (sr_gv_load gA1 (by omega) hEAj1) (by light_time)
    have hC' := sr2lcpRecC_ends (P := P) (d := d)
      (loc := Function.update (Function.update lj 23 (ca j : ℤ)) 24 (cb j : ℤ)) (μ := μj)
      (HEAD := HEAD) (NXT := NXT) (p := j) (ca := ca j) (cb := cb j)
      (by simp [e14]) (by simp [e15]) (by simp [h16]) (by simp) (by simp)
      (by have := max_lt hca hcb; omega) (by omega) hsw
    refine (hC'.mono (by simp only [Expr.cost]; omega) ?_)
    rintro ⟨lc, μc⟩ ⟨hlc, hmc⟩
    dsimp only at hlc hmc
    set m := max (ca j) (cb j) with hmdef
    have hmV : m < V := max_lt hca hcb
    have hmc' : ∀ b, b ≠ NXT + j → b ≠ HEAD + m → μc b = μj b := fun b h1 h2 => by
      rw [hmc, Function.update_of_ne h2, Function.update_of_ne h1]
    refine ⟨by show lc 16 = _; rw [hlc 16 (by omega)]; simp [h16], fun r hr => ?_, fun c hc => ?_,
      fun b hb => ?_⟩
    · simp only
      rw [Function.update_of_ne (by omega), hlc r (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact hl r hr
    · simp only
      have hN : ∀ q, q < j → μc (NXT + q) = μj (NXT + q) := fun q hq =>
        hmc' _ (by omega) (by omega)
      rw [sr2lcpBk_succ]
      have hcongr := fun h l (hl : ∀ q ∈ l, q < j) (hL : Sr2lcpLL μj NXT h l) =>
        Sr2lcpLL.congr (μ := μj) (μ' := μc) h l (fun q hq => hN q (hl q hq)) hL
      have hbk : ∀ q ∈ sr2lcpBk f j c, q < j := fun q hq => ((sr2lcpBk_mem f j c q).mp hq).1
      have hfj : f j = m := rfl
      by_cases hmc0 : m = c
      · rw [if_pos (hfj.trans hmc0)]
        subst hmc0
        refine ⟨by rw [hmc, Function.update_self], ?_⟩
        have hv : μc (NXT + j) = μj (HEAD + m) := by
          rw [hmc, Function.update_of_ne (by omega), Function.update_self]
        rw [hv]
        exact hcongr _ _ hbk (hll m hc)
      · rw [if_neg (fun h => hmc0 (hfj.symm.trans h))]
        rw [hmc' _ (by omega) (by omega)]
        exact hcongr _ _ hbk (hll c hc)
    · simp only
      rw [hmc' _ (by omega) (by omega)]
      exact hout b (by omega)
  · rintro j ⟨lj, μj⟩ _ _ ⟨hl, _, _⟩
    dsimp only at hl
    have e0 : lj 0 = E := by simpa [hargs, sr2h2qerBkArgs] using hl 0 (by omega)
    exact ⟨trivial, by simp [Expr.val, e0]⟩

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
INTERFACE of `sr2h2qerS_meets` (args `[E, CTX, CTX2, T0, PB, EA, DSC, HEAD, NXT, RED, w, QUOT, V,
2^w]`, call procedures as in `sr2h2qerSBody`/`Sr2h2qerSPg`, depth `d + 3 < lim.depth`):
* `CTX`, `CTX2`: two 21-word context blocks (words: 0 EDG, 1 CLS, 2 nb, 3 n, 4 w, 5 HB, 6 PCL, 7 Q,
  8 RED, 9 D0, 10 D1, 11 D2, 12 LOFF, 13 SUB, 14 nnQ, 15 nP, 16 DSC; 17..20 unused). `CTX2` is a
  copy of `CTX` except words `9..11` (which are overwritten); `IN ≤ CTX2`, all input cells below `IN`.
* writes (all inside `[CTX2 + 21, FIN)` apart from `CTX2 + 9..11`): scratch `T0..T0+3E`; `EA`
  (6E words: `ca, cb, qlo, qhi, HBr, DSC + 2i`), `DSC` (2E words: `Ω`, `REDb = RED + 3·Q·Ro`),
  `RED` (`(w+1)` tables of `3Q`), `QUOT` (`3Q` scratch), `HEAD` (V), `NXT` (E);
  order `EA+6E+6 ≤ DSC`, `DSC+2E+1 ≤ RED`, `RED+3(w+1)Q ≤ QUOT`, `QUOT+3Q ≤ HEAD`,
  `HEAD+V ≤ NXT`, `NXT+E ≤ FIN ≤ PB`, `PB+21 ≤ space`.
* post: `D_t = max 1 (Σ_i CwVal t …)` at `CTX2+9+t`; `Sr2h2qerRecPost` (the 8 families, values
  `ca i, cb i, qlo i, qhi i, HBrV, DSC+2i, OmVal, RedV` over the context `cw1 = sr2h2qerCw1 cw0 …`,
  i.e. `cw0` with the D words set); RED table `μ'(RED+3 j Q+n) = n % 2^j`; buckets
  `Sr2lcpLL μ' NXT (μ' (HEAD+c)) (sr2lcpBk (fun q => max (ca q) (cb q)) E c)`; frame: every
  `a < PB` outside `[CTX2+21, FIN)` and `≠ CTX2+9,10,11` is unchanged.
* time `sr2h2qerST E (sr2h2qerTC cw0) (sr2h2qerTM cw0) w (2^w) V` (linear in E, V, plus
  `sr2lcpRedTime`). Pitfalls: `Sr2h2qerRd.hcw` needs all 21 words, hence the second context;
  `light_call … using` needs the `*Args`/`*Time` defs unfolded (not `sr2lcpRedTime`).
Remaining RAM-side: none of steps 1-3; the caller must supply `Sr2h2qerFb` (memory facts), `hOm`,
`hDW`, and the HB fold (ERFold) and LV/LOFF tables beforehand.
-/

/-!
# Hub planner stage E: the RAM data of the phase greedy (`ModSr2Hub2PlanQCoreERTop`)

Prefix `sr2h2qer`. `sr2h2qerSBody s`, args `[0 E, 1 CTX, 2 CTX2, 3 T0, 4 PB, 5 EA, 6 DSC, 7 HEAD,
8 NXT, 9 RED, 10 w, 11 QUOT, 12 V, 13 Q]`: the weight totals (`sr2h2qerDBody`), the edge records
and descriptors (`sr2h2qerRecBody`), the residue tables, the bucket heads `-1`, the buckets.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The record facts of the edge fills. -/
def Sr2h2qerRecPost (μ' : ℕ → ℤ) (E EA DSC : ℕ) (ca cb qlo qhi hb wt om rd : ℕ → ℕ) : Prop :=
  (∀ i < E, μ' (EA + 6 * i) = (ca i : ℤ)) ∧
  (∀ i < E, μ' (EA + 1 + 6 * i) = (cb i : ℤ)) ∧
  (∀ i < E, μ' (EA + 2 + 6 * i) = (qlo i : ℤ)) ∧
  (∀ i < E, μ' (EA + 3 + 6 * i) = (qhi i : ℤ)) ∧
  (∀ i < E, μ' (EA + 4 + 6 * i) = (hb i : ℤ)) ∧
  (∀ i < E, μ' (EA + 5 + 6 * i) = (wt i : ℤ)) ∧
  (∀ i < E, μ' (DSC + 2 * i) = (om i : ℤ)) ∧
  (∀ i < E, μ' (DSC + 1 + 2 * i) = (rd i : ℤ))

theorem Sr2h2qerRecPost.keep {μ μ' : ℕ → ℤ} {E EA DSC : ℕ} {ca cb qlo qhi hb wt om rd : ℕ → ℕ}
    (h : Sr2h2qerRecPost μ E EA DSC ca cb qlo qhi hb wt om rd)
    (hE : ∀ a, EA ≤ a → a < EA + 6 * E + 6 → μ' a = μ a)
    (hD : ∀ a, DSC ≤ a → a < DSC + 2 * E + 1 → μ' a = μ a) :
    Sr2h2qerRecPost μ' E EA DSC ca cb qlo qhi hb wt om rd := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hE _ (by omega) (by omega)]; exact h1 i hi
  · rw [hE _ (by omega) (by omega)]; exact h2 i hi
  · rw [hE _ (by omega) (by omega)]; exact h3 i hi
  · rw [hE _ (by omega) (by omega)]; exact h4 i hi
  · rw [hE _ (by omega) (by omega)]; exact h5 i hi
  · rw [hE _ (by omega) (by omega)]; exact h6 i hi
  · rw [hD _ (by omega) (by omega)]; exact h7 i hi
  · rw [hD _ (by omega) (by omega)]; exact h8 i hi

/-- The procedure indices of the stage. -/
structure Sr2h2qerSIdx where
  xD : Sr2h2qerDIdx
  xR : Sr2h2qerIdx
  pD : ℕ
  pRec : ℕ
  iRed : ℕ
  iDM : ℕ
  iFill : ℕ
  iBk : ℕ

def Sr2h2qerSPg (P : Program) (s : Sr2h2qerSIdx) : Prop :=
  P[s.pD]? = some (sr2h2qerDBody s.xD) ∧ Sr2h2qerDPg P s.xD ∧
  P[s.pRec]? = some (sr2h2qerRecBody s.xR) ∧ Sr2h2qerPg P s.xR ∧
  P[s.iRed]? = some (sr2lcpRedBody s.iDM) ∧ P[s.iDM]? = some srDivModTabBody ∧
  P[s.iFill]? = some sr2lcpFillBody ∧ P[s.iBk]? = some sr2h2qerBkBody

def sr2h2qerSBody (s : Sr2h2qerSIdx) : Stmt :=
  .call s.pD [v 0, v 1, v 2, v 3, v 4] 14 ;;
  .call s.pRec [v 0, v 5, v 4, v 2, v 6] 14 ;;
  .call s.iRed [v 9, v 13, v 10, v 11] 14 ;;
  .call s.iFill [v 7, v 12, k 0 -' k 1] 14 ;;
  .call s.iBk [v 0, v 5, k 0, k 0, k 0, k 0, k 0, k 0, k 0, k 0, k 0, k 0, k 0, k 0, v 7, v 8] 14


/-- The context after the weight totals are written. -/
def sr2h2qerCw1 (cw0 : List ℕ) (E : ℕ) (cls : List (ℕ × List ℕ)) (er : ℕ → List ℕ)
    (qlo qhi h0 : ℕ → ℕ) : List ℕ :=
  sr2h2qerSetD cw0 (sr2h2qerDval 0 E cls cw0 er qlo qhi h0) (sr2h2qerDval 1 E cls cw0 er qlo qhi h0)
    (sr2h2qerDval 2 E cls cw0 er qlo qhi h0)

/-- Time of the stage. -/
def sr2h2qerST (E tC tM w Q V : ℕ) : ℕ :=
  sr2h2qerDT E tC + sr2h2qerRecT E tM + sr2lcpRedTime w Q + (20 * V + 10) + sr2h2qerBkTime E + 2000

set_option maxHeartbeats 8000000 in
theorem sr2h2qerS_meets {lim : Limits} {P : Program} {d pS : ℕ} {s : Sr2h2qerSIdx}
    (hp : P[pS]? = some (sr2h2qerSBody s)) (hPg : Sr2h2qerSPg P s)
    {μ : ℕ → ℤ} {IN PB CTX CTX2 T0 E EA DSC HEAD NXT RED QUOT V w FIN : ℕ} {cw0 : List ℕ}
    {er : ℕ → List ℕ} {cls : List (ℕ × List ℕ)} {ca cb sj qlo qhi h0 : ℕ → ℕ}
    (F : Sr2h2qerFb lim IN PB CTX E μ cw0 er cls ca cb sj qlo qhi h0)
    (B : Sr2h2qerCwB lim E cw0 er cls qlo qhi h0) (hlen : 12 ≤ cw0.length)
    (hC2 : ∀ k < 21, (k < 9 ∨ 12 ≤ k) → μ (CTX2 + k) = (cw0.getD k 0 : ℤ))
    (hDW : ∀ t < 3, ((∑ i ∈ Finset.range E, sr2h2qerCwVal t cls cw0 (er i) (qlo i) (qhi i) (h0 i) : ℕ) : ℤ) ≤ lim.word)
    (hOm : ∀ p < E, (er p).getD 4 0 < cls.length →
      ((sr2h2qerOmVal cls (sr2h2qerCw1 cw0 E cls er qlo qhi h0) (er p) : ℕ) : ℤ) ≤ lim.word ∧
      ((sr2h2qerK2 (sr2h2qerLv (cw0.getD 3 0))
        (sr2h2qerEo cls (cw0.getD 3 0) ((er p).getD 4 0)) : ℕ) : ℤ) ≤ lim.word ∧
      ((2 * (sr2h2qerCw1 cw0 E cls er qlo qhi h0).getD 9 0 : ℕ) : ℤ) ≤ lim.word)
    (hV : ∀ q < E, ca q < V ∧ cb q < V)
    (hIC : IN ≤ CTX2) (hCT : CTX2 + 21 ≤ T0) (hTF : T0 + 3 * E ≤ FIN) (hEA : CTX2 + 21 ≤ EA)
    (hED : EA + 6 * E + 6 ≤ DSC) (hDR : DSC + 2 * E + 1 ≤ RED)
    (hRQ : RED + 3 * (w + 1) * 2 ^ w ≤ QUOT) (hQH : QUOT + 3 * 2 ^ w ≤ HEAD)
    (hHN : HEAD + V ≤ NXT) (hNF : NXT + E ≤ FIN) (hFP : FIN ≤ PB) (hsp : PB + 21 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h6 : (6 : ℤ) ≤ lim.word)
    (hQw : ((3 * (w + 1) * 2 ^ (w + 1) : ℕ) : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth) :
    Meets lim P pS d [(E : ℤ), (CTX : ℤ), (CTX2 : ℤ), (T0 : ℤ), (PB : ℤ), (EA : ℤ), (DSC : ℤ),
        (HEAD : ℤ), (NXT : ℤ), (RED : ℤ), (w : ℤ), (QUOT : ℤ), (V : ℤ), ((2 ^ w : ℕ) : ℤ)] μ
      (sr2h2qerST E (sr2h2qerTC cw0) (sr2h2qerTM cw0) w (2 ^ w) V) fun _ μ' =>
      ((μ' (CTX2 + 9) = (sr2h2qerDval 0 E cls cw0 er qlo qhi h0 : ℤ)) ∧
       (μ' (CTX2 + 10) = (sr2h2qerDval 1 E cls cw0 er qlo qhi h0 : ℤ)) ∧
       (μ' (CTX2 + 11) = (sr2h2qerDval 2 E cls cw0 er qlo qhi h0 : ℤ))) ∧
      Sr2h2qerRecPost μ' E EA DSC ca cb qlo qhi
        (fun i => sr2h2qerHBrV cls (sr2h2qerCw1 cw0 E cls er qlo qhi h0) (er i))
        (fun i => (sr2h2qerCw1 cw0 E cls er qlo qhi h0).getD 16 0 + 2 * i)
        (fun i => sr2h2qerOmVal cls (sr2h2qerCw1 cw0 E cls er qlo qhi h0) (er i))
        (fun i => sr2h2qerRedV cls (sr2h2qerCw1 cw0 E cls er qlo qhi h0) (er i)) ∧
      (∀ j ≤ w, ∀ n < 3 * 2 ^ w, μ' (RED + 3 * j * 2 ^ w + n) = ((n % 2 ^ j : ℕ) : ℤ)) ∧
      (∀ c < V, Sr2lcpLL μ' NXT (μ' (HEAD + c)) (sr2lcpBk (fun q => max (ca q) (cb q)) E c)) ∧
      ∀ a < PB, (a < CTX2 + 21 ∨ FIN ≤ a) → a ≠ CTX2 + 9 → a ≠ CTX2 + 10 → a ≠ CTX2 + 11 →
        μ' a = μ a := by
  obtain ⟨pD', hPD, pR', hPR, hRed, hDM, hFill, hBk⟩ := hPg
  refine Meets.of_body hp ?_
  unfold sr2h2qerSBody sr2h2qerST
  have hS' := F.I.hPS
  have hIP := F.I.hIP
  have hcwI := F.I.hcwIN
  light_call (sr2h2qerD_meets (d := d + 1) (pD := s.pD) pD' hPD F B hIC hCT (by omega) (by omega)
    hsw h6 hDW (by omega)) using sr2h2qerDT, sr2h2qerSumT, sr2h2qerFillT
    with r μ1 ⟨⟨e9, e10, e11⟩, f1⟩
  set cw1 := sr2h2qerCw1 cw0 E cls er qlo qhi h0 with hcw1
  have hrel : ∀ k, (k < 9 ∨ 12 ≤ k) → cw1.getD k 0 = cw0.getD k 0 := fun k hk =>
    sr2h2qerSetD_ne _ _ _ _ k hk
  have g9 : cw1.getD 9 0 = sr2h2qerDval 0 E cls cw0 er qlo qhi h0 := sr2h2qerSetD_9 _ _ _ _ hlen
  have g10 : cw1.getD 10 0 = sr2h2qerDval 1 E cls cw0 er qlo qhi h0 := sr2h2qerSetD_10 _ _ _ _ hlen
  have g11 : cw1.getD 11 0 = sr2h2qerDval 2 E cls cw0 er qlo qhi h0 := sr2h2qerSetD_11 _ _ _ _ hlen
  have hag : ∀ a < IN, μ1 a = μ a := fun a ha => f1 a (by omega) (by omega) (by omega) (by omega) (by omega)
  have hc1 : ∀ k < 21, μ1 (CTX2 + k) = (cw1.getD k 0 : ℤ) := fun k hk => by
    by_cases h9 : k = 9
    · subst h9; rw [g9]; exact e9
    by_cases h10 : k = 10
    · subst h10; rw [g10]; exact e10
    by_cases h11 : k = 11
    · subst h11; rw [g11]; exact e11
    rw [f1 _ (by omega) (by omega) (by omega) (by omega) (by omega),
      hC2 k hk (by omega), hrel k (by omega)]
  have hDWl : ∀ t < 3, (sr2h2qerDval t E cls cw0 er qlo qhi h0 : ℤ) ≤ lim.word := fun t ht => by
    unfold sr2h2qerDval
    have := hDW t ht
    rcases le_total 1 (∑ i ∈ Finset.range E, sr2h2qerCwVal t cls cw0 (er i) (qlo i) (qhi i) (h0 i)) with h | h
    · rw [max_eq_right h]; exact this
    · rw [max_eq_left h]; push_cast; omega
  have hcw1W : ∀ k < 21, (cw1.getD k 0 : ℤ) ≤ lim.word := fun k hk => by
    by_cases h9 : k = 9
    · subst h9; rw [g9]; exact hDWl 0 (by omega)
    by_cases h10 : k = 10
    · subst h10; rw [g10]; exact hDWl 1 (by omega)
    by_cases h11 : k = 11
    · subst h11; rw [g11]; exact hDWl 2 (by omega)
    rw [hrel k (by omega)]; exact F.I.hcwW k hk
  have F1 := F.shift hrel hag hc1 hcw1W (by omega : IN ≤ CTX2 + 21) le_rfl (by omega)
  have hOm' : ∀ p < E, (er p).getD 4 0 < cls.length →
      ((sr2h2qerOmVal cls cw1 (er p) : ℕ) : ℤ) ≤ lim.word ∧
      ((sr2h2qerK2 (sr2h2qerLv (cw1.getD 3 0))
        (sr2h2qerEo cls (cw1.getD 3 0) ((er p).getD 4 0)) : ℕ) : ℤ) ≤ lim.word ∧
      ((2 * cw1.getD 9 0 : ℕ) : ℤ) ≤ lim.word := fun p hp h => by
    obtain ⟨a, b, c⟩ := hOm p hp h
    refine ⟨a, ?_, c⟩
    rw [hrel 3 (by omega)]; exact b
  have Fx1 : Sr2h2qerFx lim (CTX2 + 21) PB CTX2 E μ1 cw1 er cls ca cb sj qlo qhi h0 := ⟨F1, hOm'⟩
  have hTM : sr2h2qerTM cw1 = sr2h2qerTM cw0 := by
    unfold sr2h2qerTM; rw [hrel 3 (by omega), hrel 2 (by omega), hrel 4 (by omega)]
  have hRQ' : RED ≤ QUOT := le_trans (Nat.le_add_right _ _) hRQ
  light_call (sr2h2qerRec_meets (d := d + 1) (pR := s.pRec) (μ := μ1) (μ0 := μ1) (CTX := CTX2)
    (IN := CTX2 + 21) pR' hPR Fx1 (fun _ _ => rfl) hEA hED (by omega) (by omega) hsw h6 (by omega))
    using sr2h2qerRecT, hTM with r μ2 ⟨hr2, f2⟩
  have hQ3 : 3 * (w + 1) * 2 ^ w ≤ 3 * (w + 1) * 2 ^ (w + 1) := by
    rw [pow_succ]; nlinarith [Nat.zero_le (3 * (w + 1) * 2 ^ w)]
  light_call (sr2lcpRed_meets (d := d + 1) (iR := s.iRed) (iDM := s.iDM) (μ := μ2) (RED := RED)
    (w := w) (QUOT := QUOT) hRed hDM (Or.inr hRQ) (by omega) (by omega) hsw hQw (by omega))
    using hTM with r μ3 ⟨hr3, f3⟩
  light_call (sr2lcpFill_meets (d := d + 1) (iF := s.iFill) (μ := μ3) (A := HEAD) (n := V)
    (c := -1) hFill (by omega) hsw (by simp; omega)) using hTM with r μ4 ⟨hr4, f4⟩
  have hrec : ∀ q < E, μ4 (EA + 6 * q) = (ca q : ℤ) ∧ μ4 (EA + 6 * q + 1) = (cb q : ℤ) := by
    intro q hq
    obtain ⟨h1, h2, -⟩ := hr2
    refine ⟨?_, ?_⟩
    · rw [f4 _ (Or.inl (by omega)), f3 _ (Or.inl (by omega)) (Or.inl (by omega))]
      · exact h1 q hq
    · rw [f4 _ (Or.inl (by omega)), f3 _ (Or.inl (by omega)) (Or.inl (by omega))]
      have := h2 q hq
      rw [show EA + 6 * q + 1 = EA + 1 + 6 * q by ring]; exact this
  have hbEA : EA + 6 * E ≤ HEAD := by omega
  have hspN : NXT + E ≤ lim.space := by omega
  light_call (sr2h2qerBk_meets (d := d + 1) (iB := s.iBk) (μ := μ4) (EA := EA) (HEAD := HEAD)
    (NXT := NXT) (V := V) ca cb hBk hrec hV hr4 hbEA hHN hspN hsw) using sr2h2qerBkTime, hTM, sr2h2qerBkArgs
    with r μ5 ⟨hr5, f5⟩
  have hrp : Sr2h2qerRecPost μ2 E EA DSC ca cb qlo qhi
      (fun i => sr2h2qerHBrV cls cw1 (er i)) (fun i => cw1.getD 16 0 + 2 * i)
      (fun i => sr2h2qerOmVal cls cw1 (er i)) (fun i => sr2h2qerRedV cls cw1 (er i)) := hr2
  have k5 : ∀ a, a < HEAD → μ5 a = μ3 a := fun a ha => by
    rw [f5 a (Or.inl ha), f4 a (Or.inl ha)]
  have hE5 : ∀ a, EA ≤ a → a < EA + 6 * E + 6 → μ5 a = μ2 a := fun a h1 h2 => by
    rw [k5 a (by omega), f3 a (Or.inl (by omega)) (Or.inl (by omega))]
  have hD5 : ∀ a, DSC ≤ a → a < DSC + 2 * E + 1 → μ5 a = μ2 a := fun a h1 h2 => by
    rw [k5 a (by omega), f3 a (Or.inl (by omega)) (Or.inl (by omega))]
  have hlow : ∀ a, a < CTX2 + 21 → μ5 a = μ2 a := fun a ha => by
    rw [k5 a (by omega), f3 a (Or.inl (by omega)) (Or.inl (by omega))]
  refine ⟨⟨?_, ?_, ?_⟩, hrp.keep hE5 hD5, fun j hj n hn => ?_, hr5, fun a ha hlo h9 h10 h11 => ?_⟩
  · show μ5 (CTX2 + 9) = _
    rw [hlow _ (by omega), f2 _ (by omega) (Or.inl (by omega)) (Or.inl (by omega))]; exact e9
  · show μ5 (CTX2 + 10) = _
    rw [hlow _ (by omega), f2 _ (by omega) (Or.inl (by omega)) (Or.inl (by omega))]; exact e10
  · show μ5 (CTX2 + 11) = _
    rw [hlow _ (by omega), f2 _ (by omega) (Or.inl (by omega)) (Or.inl (by omega))]; exact e11
  · have hj3 : 3 * j * 2 ^ w + n < 3 * (w + 1) * 2 ^ w := by
      have := Nat.mul_le_mul_right (2 ^ w) hj
      nlinarith
    show μ5 _ = _
    rw [k5 _ (by omega)]; exact hr3 j hj n hn
  · have hHF : HEAD + V ≤ FIN := by omega
    show μ5 a = μ a
    rw [f5 a (by rcases hlo with h | h <;> omega), f4 a (by rcases hlo with h | h <;> omega),
      f3 a (by rcases hlo with h | h <;> omega) (by rcases hlo with h | h <;> omega),
      f2 a ha (by rcases hlo with h | h <;> omega) (by rcases hlo with h | h <;> omega),
      f1 a ha (by rcases hlo with h | h <;> omega) h9 h10 h11]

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
# Hub planner stage E, pre-stage: the RAM tuple formulas equal the math (`ModSr2Hub2PlanQCoreEGPreMath`)

Prefix `sr2h2qp`. The partner's integer formulas (`sr2h2qerTl`, `sr2h2qerRv`, `sr2h2qerK2` at the
capped signature sum `min e (L+1)`, `L = sr2h2qerLv n`) equal the tuple parameters `sr2hpcPar`
(`tail`, `wRed`, `2^K`) of the signature `sig`, with `e = sig.sum`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qp_tl_cap (L e : ℕ) (hL : 1 ≤ L) :
    sr2h2qerTl L (min e (L + 1)) = sr2h2qerTl L e := by
  unfold sr2h2qerTl
  rcases le_total e (L + 1) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, if_pos (by omega), if_pos (by omega)]

theorem sr2h2qp_cap_eq (L e : ℕ) (hL : 1 ≤ L) (h : ¬ 79 * L < 250 * e) : min e (L + 1) = e := by
  rw [min_eq_left]; omega

theorem sr2h2qp_Rv_cap (w L e : ℕ) (hL : 1 ≤ L) :
    sr2h2qerRv w L (min e (L + 1)) = sr2h2qerRv w L e := by
  unfold sr2h2qerRv
  by_cases h : 79 * L < 250 * e
  · have h' : 79 * L < 250 * min e (L + 1) := by
      rcases le_total e (L + 1) with h1 | h1
      · rw [min_eq_left h1]; exact h
      · rw [min_eq_right h1]; omega
    rw [if_pos h, if_pos h']
  · rw [sr2h2qp_cap_eq L e hL h]

theorem sr2h2qp_K2_cap (L e : ℕ) (hL : 1 ≤ L) :
    sr2h2qerK2 L (min e (L + 1)) = sr2h2qerK2 L e := by
  unfold sr2h2qerK2
  by_cases h : 79 * L < 250 * e
  · have h' : 79 * L < 250 * min e (L + 1) := by
      rcases le_total e (L + 1) with h1 | h1
      · rw [min_eq_left h1]; exact h
      · rw [min_eq_right h1]; omega
    rw [if_pos h, if_pos h']
  · rw [sr2h2qp_cap_eq L e hL h]

section
variable (E : Sr2PlanEnv) (sig : List ℕ)

theorem sr2h2qp_tl_eq (hn : 1000 ≤ E.x.n) :
    sr2h2qerTl (sr2h2qerLv E.x.n) sig.sum = if (sr2hpcPar E sig).tail = true then 1 else 0 := by
  have hL : 1 ≤ Nat.log2 E.x.n * 199401 / 200000 := by
    have : 9 ≤ Nat.log2 E.x.n := by
      exact (Nat.le_log2 (by omega)).2 (by omega)
    omega
  unfold sr2h2qerTl sr2h2qerLv
  have := sr2h2qer_tail_iff E sig hL
  by_cases h : 79 * (Nat.log2 E.x.n * 199401 / 200000) < 250 * sig.sum
  · rw [if_pos h, if_pos (this.2 h)]
  · rw [if_neg h, if_neg (fun h' => h (this.1 h'))]

theorem sr2h2qp_Lv_pos (hn : 1000 ≤ E.x.n) : 1 ≤ sr2h2qerLv E.x.n := by
  have : 9 ≤ Nat.log2 E.x.n := by
    exact (Nat.le_log2 (by omega)).2 (by omega)
  unfold sr2h2qerLv; omega

theorem sr2h2qp_Rv_eq (hn : 1000 ≤ E.x.n) :
    sr2h2qerRv E.w (sr2h2qerLv E.x.n) sig.sum = (sr2hpcPar E sig).wRed := by
  have hL := sr2h2qp_Lv_pos E hn
  rw [sr2h2qer_wRed_eq E sig hL]
  unfold sr2h2qerRv sr2h2qerLv
  rfl

theorem sr2h2qp_K2_eq (hn : 1000 ≤ E.x.n) :
    sr2h2qerK2 (sr2h2qerLv E.x.n) sig.sum =
      if (sr2hpcPar E sig).tail = true then 0 else
        2 ^ (⌈(Nat.log2 (sr2hpcPar E sig).N : ℚ) *
          (srFamOrder2 (sr2hpcPar E sig).f
              (srExchRate (sr2hpcPar E sig).N (sr2hpcPar E sig).e) -
            srFamSaving2 (sr2hpcPar E sig).f
              (srExchRate (sr2hpcPar E sig).N (sr2hpcPar E sig).e))⌉).toNat := by
  have hL := sr2h2qp_Lv_pos E hn
  have hi := sr2h2qer_tail_iff E sig hL
  unfold sr2h2qerK2
  by_cases h : 79 * sr2h2qerLv E.x.n < 250 * sig.sum
  · rw [if_pos h, if_pos (hi.2 h)]
  · have htf : (sr2hpcPar E sig).tail = false := by
      cases ht : (sr2hpcPar E sig).tail
      · rfl
      · exact absurd (hi.1 ht) h
    rw [if_neg h, htf, if_neg (by simp), sr2h2qer_K_eq E sig hL htf]
    rfl

end

namespace Sr2hpySel

variable {E : Sr2PlanEnv} {M : ℕ} (S : Sr2hpySel E sr2hrdD.rg M)

/-- The class table of the labelling, as the RAM reads it. -/
noncomputable def sr2h2qpCls : List (ℕ × List ℕ) :=
  (List.range S.dat.lab.nT).map fun τ => (S.dat.lab.pop τ, S.dat.lab.sig τ)

theorem sr2h2qp_cls_len : S.sr2h2qpCls.length = S.dat.lab.nT := by
  simp [sr2h2qpCls]

theorem sr2h2qp_cls_getD {τ : ℕ} (h : τ < S.dat.lab.nT) :
    S.sr2h2qpCls.getD τ (0, []) = (S.dat.lab.pop τ, S.dat.lab.sig τ) := by
  simp [sr2h2qpCls, List.getD_eq_getElem?_getD, h]

theorem sr2h2qp_Eo {τ : ℕ} (h : τ < S.dat.lab.nT) (n : ℕ) :
    sr2h2qerEo S.sr2h2qpCls n τ = min (S.dat.lab.sig τ).sum (sr2h2qerLv n + 1) := by
  unfold sr2h2qerEo; rw [S.sr2h2qp_cls_getD h]

theorem sr2h2qp_Tl {τ : ℕ} (h : τ < S.dat.lab.nT) (hn : 1000 ≤ E.x.n) :
    sr2h2qerTl (sr2h2qerLv E.x.n) (sr2h2qerEo S.sr2h2qpCls E.x.n τ) =
      if (sr2hpcParT E S.dat.lab τ).tail = true then 1 else 0 := by
  rw [S.sr2h2qp_Eo h, sr2h2qp_tl_cap _ _ (sr2h2qp_Lv_pos E hn)]
  exact sr2h2qp_tl_eq E _ hn

theorem sr2h2qp_K2 {τ : ℕ} (h : τ < S.dat.lab.nT) (hn : 1000 ≤ E.x.n) :
    sr2h2qerK2 (sr2h2qerLv E.x.n) (sr2h2qerEo S.sr2h2qpCls E.x.n τ) =
      if (sr2hpcParT E S.dat.lab τ).tail = true then 0 else 2 ^ S.sr2h2qemK τ := by
  rw [S.sr2h2qp_Eo h, sr2h2qp_K2_cap _ _ (sr2h2qp_Lv_pos E hn)]
  exact sr2h2qp_K2_eq E _ hn

theorem sr2h2qp_Ro {τ : ℕ} (h : τ < S.dat.lab.nT) (hn : 1000 ≤ E.x.n) :
    sr2h2qerRo S.sr2h2qpCls E.x.n E.w τ = (sr2hpcParT E S.dat.lab τ).wRed := by
  unfold sr2h2qerRo
  rw [if_pos (by rw [S.sr2h2qp_cls_len]; exact h), S.sr2h2qp_Eo h,
    sr2h2qp_Rv_cap _ _ _ (sr2h2qp_Lv_pos E hn)]
  exact sr2h2qp_Rv_eq E _ hn

theorem sr2h2qp_CwT (hn : 1000 ≤ E.x.n) (cw er : List ℕ) (hn3 : cw.getD 3 0 = E.x.n)
    (hw : cw.getD 4 0 = E.w) (t : Fin 3) :
    sr2h2qerCwT t.val S.sr2h2qpCls cw er = S.sr2h2qemCW t (er.getD 4 0) := by
  unfold sr2h2qerCwT sr2h2qemCW
  by_cases h : er.getD 4 0 < S.dat.lab.nT
  · rw [if_pos (by rw [S.sr2h2qp_cls_len]; exact h), if_pos h]
    rw [hn3, hw, S.sr2h2qp_cls_getD h, S.sr2h2qp_Tl h hn, S.sr2h2qp_K2 h hn, S.sr2h2qp_Ro h hn]
    unfold sr2h2qerCWV sr2h2qerXV sr2h2qemRc
    obtain ⟨t, ht⟩ := t
    simp only
    by_cases hp : S.dat.lab.pop (er.getD 4 0) = 0 <;> by_cases ht2 : (sr2hpcParT E S.dat.lab (er.getD 4 0)).tail = true <;>
      interval_cases t <;> simp_all
  · rw [if_neg (by rw [S.sr2h2qp_cls_len]; exact h), if_neg h]

theorem sr2h2qp_Om (hn : 1000 ≤ E.x.n) (cw er : List ℕ) (hn3 : cw.getD 3 0 = E.x.n)
    (h9 : cw.getD 9 0 = S.sr2h2qemD 0) (h10 : cw.getD 10 0 = S.sr2h2qemD 1)
    (h11 : cw.getD 11 0 = S.sr2h2qemD 2) :
    sr2h2qerOmVal S.sr2h2qpCls cw er = S.sr2h2qemΩ (er.getD 4 0) := by
  unfold sr2h2qerOmVal sr2h2qemΩ
  by_cases h : er.getD 4 0 < S.dat.lab.nT
  · rw [if_pos (by rw [S.sr2h2qp_cls_len]; exact h), if_pos h]
    rw [hn3, h9, h10, h11, S.sr2h2qp_cls_getD h, S.sr2h2qp_Tl h hn, S.sr2h2qp_K2 h hn]
    unfold sr2h2qerOmV
    generalize er.getD 4 0 = τ
    by_cases ht : (sr2hpcParT E S.dat.lab τ).tail = true <;>
      by_cases hp : S.dat.lab.pop τ = 0 <;> simp [ht, hp]
  · rw [if_neg (by rw [S.sr2h2qp_cls_len]; exact h), if_neg h]

end Sr2hpySel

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
# Hub planner stage E, pre-stage: the donor-key lists (`ModSr2Hub2PlanQCoreEGPreL`)

Prefix `sr2h2qp`. From the root CSR facts and the value range `hLR` (the field `hLR` of
`Sr2PlanEnv.Ok`: `L_VAL` cells lie in `[0, 2^w)`), `lv q = (μ (L_VAL + q)).toNat` on
`[lOff idx, lOff (idx+1))` is injective mod `2^w` with image `L v j` (`hinj`, `himg` of `Sr2h2qegIn`).
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qp_L_inj {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (v : Fin numR) (j : Fin numJ)
    (hLR : ∀ p < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ)) :
    Set.InjOn (fun q => (((μ (csr.L_VAL + q)).toNat : ℕ) : ZMod (2 ^ w)))
      (Finset.Ico (csr.lOff (v.val * numJ + j.val)) (csr.lOff (v.val * numJ + j.val + 1)) : Set ℕ) := by
  have hidx : v.val * numJ + j.val + 1 ≤ numR * numJ := by
    have := v.isLt; have := j.isLt; nlinarith
  have hup : ∀ p, p < csr.lOff (v.val * numJ + j.val + 1) → p < csr.lOff (numR * numJ) := fun p hp =>
    lt_of_lt_of_le hp (csr.lOff_mono_le hidx le_rfl)
  have key : ∀ p₁ p₂, csr.lOff (v.val * numJ + j.val) ≤ p₁ → p₁ < p₂ →
      p₂ < csr.lOff (v.val * numJ + j.val + 1) →
      (((μ (csr.L_VAL + p₁)).toNat : ℕ) : ZMod (2 ^ w)) ≠
        (((μ (csr.L_VAL + p₂)).toNat : ℕ) : ZMod (2 ^ w)) := by
    intro p₁ p₂ h1 h12 h2 heq
    have hs := csr.hl_sorted v j p₁ p₂ h1 h12 h2
    obtain ⟨a0, a1⟩ := hLR p₁ (hup p₁ (by omega))
    obtain ⟨b0, b1⟩ := hLR p₂ (hup p₂ h2)
    rw [ZMod.natCast_eq_natCast_iff'] at heq
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
    omega
  intro p₁ h1 p₂ h2 heq
  simp only [Finset.coe_Ico, Set.mem_Ico] at h1 h2
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key p₁ p₂ h1.1 h h2.2 heq
  · exact key p₂ p₁ h2.1 h h1.2 heq.symm

theorem sr2h2qp_L_img {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (v : Fin numR) (j : Fin numJ)
    (hLR : ∀ p < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ)) :
    (Finset.Ico (csr.lOff (v.val * numJ + j.val)) (csr.lOff (v.val * numJ + j.val + 1))).image
      (fun q => (((μ (csr.L_VAL + q)).toNat : ℕ) : ZMod (2 ^ w))) = inst.L v j := by
  have hidx : v.val * numJ + j.val + 1 ≤ numR * numJ := by
    have := v.isLt; have := j.isLt; nlinarith
  ext l
  rw [Finset.mem_image, csr.hl_mem_iff v j l]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [Finset.mem_Ico] at hp
    obtain ⟨a0, a1⟩ := hLR p (lt_of_lt_of_le hp.2 (csr.lOff_mono_le hidx le_rfl))
    refine ⟨p, hp.1, hp.2, ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
  · rintro ⟨p, h1, h2, h3⟩
    refine ⟨p, Finset.mem_Ico.2 ⟨h1, h2⟩, ?_⟩
    have : (μ (csr.L_VAL + p)).toNat = l.val := by omega
    rw [this, ZMod.natCast_zmod_val]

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
# Hub planner stage E, pre-stage math side 1 (`ModSr2Hub2PlanQCoreEGPreM1`)

Prefix `sr2h2qpm`. `|L| = qhi - qlo`, the sum over the edge list versus the finset sum.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qpm_card_L (E : Sr2PlanEnv)
    (hLR : ∀ p < E.csr.lOff (E.x.n * E.x.n), 0 ≤ E.μ2 (E.csr.L_VAL + p) ∧
      E.μ2 (E.csr.L_VAL + p) < ((2 ^ E.w : ℕ) : ℤ))
    (v j : Fin E.x.n) :
    ((rootInstOfListInst E.x E.w).L v j).card =
      E.csr.lOff (v.val * E.x.n + j.val + 1) - E.csr.lOff (v.val * E.x.n + j.val) := by
  rw [← sr2h2qp_L_img E.csr v j hLR, Finset.card_image_of_injOn (sr2h2qp_L_inj E.csr v j hLR),
    Nat.card_Ico]

theorem sr2h2qpm_sum_list {α : Type*} [DecidableEq α] (lst : List α) (hnd : lst.Nodup) (s : Finset α)
    (hs : lst.toFinset = s) (g : α → ℕ) (E : ℕ) (hE : lst.length = E) (f : ℕ → ℕ)
    (hf : ∀ p (hp : p < lst.length), f p = g lst[p]) :
    ∑ i ∈ Finset.range E, f i = ∑ x ∈ s, g x := by
  subst hs hE
  rw [List.sum_toFinset g hnd, Finset.sum_range]
  have : ∀ i : Fin lst.length, f i = g (lst.get i) := fun i => hf i i.2
  rw [Finset.sum_congr rfl fun i _ => this i]
  exact Fin.sum_univ_fun_getElem lst g

section
variable {E : Sr2PlanEnv} {M : ℕ} (S : Sr2hpySel E sr2hrdD.rg M)

/-- The weight total of the RAM fold is `sr2h2qemCandN`. -/
theorem sr2h2qpm_sumCw (hn : 1000 ≤ E.x.n)
    (lst : List (Sr2lcEdge E.x.n E.x.n S.nSub)) (hnd : lst.Nodup)
    (hset : lst.toFinset = sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F)
    (cw : List ℕ) (hn3 : cw.getD 3 0 = E.x.n) (hw : cw.getD 4 0 = E.w)
    (er : ℕ → List ℕ) (qlo qhi h0 : ℕ → ℕ)
    (her4 : ∀ p (hp : p < lst.length), (er p).getD 4 0 = S.dat.lab.etup lst[p])
    (hq : ∀ p (hp : p < lst.length), qhi p - qlo p =
      ((rootInstOfListInst E.x E.w).L lst[p].1 lst[p].2.1).card)
    (hh : ∀ p (hp : p < lst.length), h0 p = srDemHist (rootInstOfListInst E.x E.w)
      (srRootEyMask E.x) 0 lst[p].2.2.1 lst[p].2.1 0) (t : Fin 3) :
    ∑ i ∈ Finset.range lst.length,
      sr2h2qerCwVal t.val S.sr2h2qpCls cw (er i) (qlo i) (qhi i) (h0 i) = S.sr2h2qemCandN t := by
  refine sr2h2qpm_sum_list lst hnd _ hset
    (fun x => S.sr2h2qemCW t (S.dat.lab.etup x) * S.sr2h2qemCandE x) _ rfl _ fun p hp => ?_
  unfold sr2h2qerCwVal
  rw [S.sr2h2qp_CwT hn cw (er p) hn3 hw t, her4 p hp, hq p hp, hh p hp]
  unfold Sr2hpySel.sr2h2qemCandE
  rfl

/-- The data of the edge records and the context words that the sums need. -/
structure Sr2h2qpmDat (lst : List (Sr2lcEdge E.x.n E.x.n S.nSub)) (cw : List ℕ)
    (er : ℕ → List ℕ) (qlo qhi h0 : ℕ → ℕ) : Prop where
  hn : 1000 ≤ E.x.n
  hnd : lst.Nodup
  hset : lst.toFinset = sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F
  hn3 : cw.getD 3 0 = E.x.n
  hw : cw.getD 4 0 = E.w
  hlen : 12 ≤ cw.length
  her4 : ∀ p (hp : p < lst.length), (er p).getD 4 0 = S.dat.lab.etup lst[p]
  hq : ∀ p (hp : p < lst.length), qhi p - qlo p =
    ((rootInstOfListInst E.x E.w).L lst[p].1 lst[p].2.1).card
  hh : ∀ p (hp : p < lst.length), h0 p = srDemHist (rootInstOfListInst E.x E.w)
    (srRootEyMask E.x) 0 lst[p].2.2.1 lst[p].2.1 0
  hqw : 2 ^ E.w ≤ 16 * 2 ^ srQWinExp2 E.x.n
  hEd : (sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F).card ≤
    E.x.n ^ 2 * 2 ^ (Nat.log2 E.x.n * 38 / 100)

variable {S} {lst : List (Sr2lcEdge E.x.n E.x.n S.nSub)} {cw : List ℕ}
  {er : ℕ → List ℕ} {qlo qhi h0 : ℕ → ℕ}

theorem Sr2h2qpmDat.sumCw (H : Sr2h2qpmDat S lst cw er qlo qhi h0) (t : Fin 3) :
    ∑ i ∈ Finset.range lst.length,
      sr2h2qerCwVal t.val S.sr2h2qpCls cw (er i) (qlo i) (qhi i) (h0 i) = S.sr2h2qemCandN t :=
  sr2h2qpm_sumCw S H.hn lst H.hnd H.hset cw H.hn3 H.hw er qlo qhi h0 H.her4 H.hq H.hh t

/-- The weight totals of the RAM are `sr2h2qemD`. -/
theorem Sr2h2qpmDat.Dval (H : Sr2h2qpmDat S lst cw er qlo qhi h0) (t : Fin 3) :
    sr2h2qerDval t.val lst.length S.sr2h2qpCls cw er qlo qhi h0 = S.sr2h2qemD t := by
  unfold sr2h2qerDval Sr2hpySel.sr2h2qemD
  rw [H.sumCw t]

/-- **`hDW`**: the weight sums fit a word (given `n^17 ≤ word`). -/
theorem Sr2h2qpmDat.hDW (H : Sr2h2qpmDat S lst cw er qlo qhi h0) {W : ℤ}
    (hW : ((E.x.n ^ 17 : ℕ) : ℤ) ≤ W) :
    ∀ t < 3, ((∑ i ∈ Finset.range lst.length,
      sr2h2qerCwVal t S.sr2h2qpCls cw (er i) (qlo i) (qhi i) (h0 i) : ℕ) : ℤ) ≤ W := by
  intro t ht
  have h1 := H.sumCw ⟨t, ht⟩
  have h2 := (S.sr2h2qem_words H.hn H.hqw H.hEd).2.2.2.2.1 ⟨t, ht⟩
  have h3 : S.sr2h2qemCandN ⟨t, ht⟩ ≤ S.sr2h2qemD ⟨t, ht⟩ := le_max_right _ _
  simp only at h1
  rw [h1]
  exact le_trans (by exact_mod_cast le_trans h3 h2) hW

theorem Sr2h2qpmDat.cw1_getD (H : Sr2h2qpmDat S lst cw er qlo qhi h0) :
    (sr2h2qerCw1 cw lst.length S.sr2h2qpCls er qlo qhi h0).getD 3 0 = E.x.n ∧
    (sr2h2qerCw1 cw lst.length S.sr2h2qpCls er qlo qhi h0).getD 9 0 = S.sr2h2qemD 0 ∧
    (sr2h2qerCw1 cw lst.length S.sr2h2qpCls er qlo qhi h0).getD 10 0 = S.sr2h2qemD 1 ∧
    (sr2h2qerCw1 cw lst.length S.sr2h2qpCls er qlo qhi h0).getD 11 0 = S.sr2h2qemD 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold sr2h2qerCw1; rw [sr2h2qerSetD_ne _ _ _ _ _ (by omega)]; exact H.hn3
  · unfold sr2h2qerCw1; rw [sr2h2qerSetD_9 _ _ _ _ H.hlen]; exact H.Dval ⟨0, by norm_num⟩
  · unfold sr2h2qerCw1; rw [sr2h2qerSetD_10 _ _ _ _ H.hlen]; exact H.Dval ⟨1, by norm_num⟩
  · unfold sr2h2qerCw1; rw [sr2h2qerSetD_11 _ _ _ _ H.hlen]; exact H.Dval ⟨2, by norm_num⟩

theorem sr2h2qpm_K2_le_Om (hn : 1000 ≤ E.x.n) {τ : ℕ} (h : τ < S.dat.lab.nT) :
    sr2h2qerK2 (sr2h2qerLv E.x.n) (sr2h2qerEo S.sr2h2qpCls E.x.n τ) ≤ S.sr2h2qemΩ τ := by
  rw [S.sr2h2qp_K2 h hn]
  unfold Sr2hpySel.sr2h2qemΩ
  rw [if_pos h]
  have d1 : 1 ≤ S.sr2h2qemD 1 := le_max_left _ _
  have d2 : 1 ≤ S.sr2h2qemD 2 := le_max_left _ _
  have d0 : 1 ≤ S.sr2h2qemD 0 := le_max_left _ _
  by_cases ht : (sr2hpcParT E S.dat.lab τ).tail = true
  · simp [ht]
  · rw [if_neg ht, if_neg ht]
    have : 1 ≤ (if S.dat.lab.pop τ = 0 then S.sr2h2qemD 1 * S.sr2h2qemD 2
          else S.sr2h2qemD 0 * S.sr2h2qemD 2) := by
      split_ifs <;> nlinarith
    nlinarith [Nat.zero_le (2 * S.sr2h2qemD 0 * S.sr2h2qemD 1), Nat.zero_le (2 ^ S.sr2h2qemK τ)]

/-- **`hOm`**: the weight word, `K2` and `2 D0` fit a word. -/
theorem Sr2h2qpmDat.hOm (H : Sr2h2qpmDat S lst cw er qlo qhi h0) {W : ℤ}
    (hW : ((E.x.n ^ 17 : ℕ) : ℤ) ≤ W) (hW2 : ((2 * E.x.n ^ 17 : ℕ) : ℤ) ≤ W) :
    ∀ p < lst.length, (er p).getD 4 0 < S.sr2h2qpCls.length →
      ((sr2h2qerOmVal S.sr2h2qpCls (sr2h2qerCw1 cw lst.length S.sr2h2qpCls er qlo qhi h0)
        (er p) : ℕ) : ℤ) ≤ W ∧
      ((sr2h2qerK2 (sr2h2qerLv (cw.getD 3 0))
        (sr2h2qerEo S.sr2h2qpCls (cw.getD 3 0) ((er p).getD 4 0)) : ℕ) : ℤ) ≤ W ∧
      ((2 * (sr2h2qerCw1 cw lst.length S.sr2h2qpCls er qlo qhi h0).getD 9 0 : ℕ) : ℤ) ≤ W := by
  intro p hp hτ
  obtain ⟨g3, g9, g10, g11⟩ := H.cw1_getD
  have hτ' : (er p).getD 4 0 < S.dat.lab.nT := by
    rw [S.sr2h2qp_cls_len] at hτ; exact hτ
  have wd := S.sr2h2qem_words H.hn H.hqw H.hEd
  have hom : sr2h2qerOmVal S.sr2h2qpCls (sr2h2qerCw1 cw lst.length S.sr2h2qpCls er qlo qhi h0)
      (er p) = S.sr2h2qemΩ ((er p).getD 4 0) :=
    S.sr2h2qp_Om H.hn _ _ g3 g9 g10 g11
  have hΩ := wd.2.2.2.2.2.1 ((er p).getD 4 0)
  refine ⟨?_, ?_, ?_⟩
  · rw [hom]; exact le_trans (by exact_mod_cast hΩ) hW
  · rw [H.hn3]
    exact le_trans (by exact_mod_cast le_trans (sr2h2qpm_K2_le_Om H.hn hτ') hΩ) hW
  · rw [g9]
    have := wd.2.2.2.2.1 0
    refine le_trans (by exact_mod_cast (by omega : 2 * S.sr2h2qemD 0 ≤ 2 * E.x.n ^ 17)) hW2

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
# Hub planner stage E, pre-stage math side 2 (`ModSr2Hub2PlanQCoreEGPreM2`)

Prefix `sr2h2qpm`. Reading the CSR offsets and values from the static block, and the size bounds
`lOff idx ≤ idx 2^w`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qpm_lOff_le (E : Sr2PlanEnv) (idx : ℕ) (h : idx ≤ E.x.n * E.x.n) :
    E.csr.lOff idx ≤ idx * 2 ^ E.w := by
  induction idx with
  | zero => rw [E.csr.hlOff_zero]; simp
  | succ k ih =>
    have hk : k < E.x.n * E.x.n := by omega
    have hn : 0 < E.x.n := by
      rcases Nat.eq_zero_or_pos E.x.n with h0 | h0
      · rw [h0] at hk; simp at hk
      · exact h0
    have h1 := E.csr.hl_len ⟨k / E.x.n, by
      rw [Nat.div_lt_iff_lt_mul hn]; exact hk⟩ ⟨k % E.x.n, Nat.mod_lt _ hn⟩
    have h2 : (k / E.x.n) * E.x.n + k % E.x.n = k := by
      have := Nat.div_add_mod k E.x.n; linarith [mul_comm E.x.n (k / E.x.n)]
    simp only [h2] at h1
    have := ih (by omega)
    rw [Nat.succ_mul]; omega

theorem sr2h2qpm_lOff_mono (E : Sr2PlanEnv) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ E.x.n * E.x.n) :
    E.csr.lOff a ≤ E.csr.lOff b := E.csr.lOff_mono_le hab hb


section Defs
variable {E : Sr2PlanEnv} {M : ℕ} (S : Sr2hpySel E sr2hrdD.rg M)
  (lst : List (Sr2lcEdge E.x.n E.x.n S.nSub))

/-- The edge record `[v', j, v, a, etup]` of position `p`. -/
noncomputable def sr2h2qpmEr (p : ℕ) : List ℕ :=
  match lst[p]? with
  | some x => [x.1.val, x.2.1.val, x.2.2.1.val, x.2.2.2.val, S.dat.lab.etup x]
  | none => []

/-- The class cell at `(v, a)`. -/
noncomputable def sr2h2qpmCa (p : ℕ) : ℕ :=
  match lst[p]? with
  | some x => (S.Fr.F.cls (x.2.2.1, x.2.2.2)).val
  | none => 0

/-- The sub-pool of the receiver. -/
noncomputable def sr2h2qpmSj (p : ℕ) : ℕ :=
  match lst[p]? with
  | some x => (S.sub x.2.1).val
  | none => 0

/-- The class cell at `(v', sub j)`. -/
noncomputable def sr2h2qpmCb (p : ℕ) : ℕ :=
  match lst[p]? with
  | some x => (S.Fr.F.cls (x.1, S.sub x.2.1)).val
  | none => 0

/-- `qlo = lOff (v' n + j)`. -/
noncomputable def sr2h2qpmQlo (p : ℕ) : ℕ :=
  match lst[p]? with
  | some x => E.csr.lOff (x.1.val * E.x.n + x.2.1.val)
  | none => 0

/-- `qhi = lOff (v' n + j + 1)`. -/
noncomputable def sr2h2qpmQhi (p : ℕ) : ℕ :=
  match lst[p]? with
  | some x => E.csr.lOff (x.1.val * E.x.n + x.2.1.val + 1)
  | none => 0

/-- `h0 = H_0[v, j][0]`. -/
noncomputable def sr2h2qpmH0 (p : ℕ) : ℕ :=
  match lst[p]? with
  | some x => srDemHist (rootInstOfListInst E.x E.w) (srRootEyMask E.x) 0 x.2.2.1 x.2.1 0
  | none => 0

variable {S lst}

theorem sr2h2qpm_er_eq {p : ℕ} (hp : p < lst.length) :
    sr2h2qpmEr S lst p = [lst[p].1.val, lst[p].2.1.val, lst[p].2.2.1.val, lst[p].2.2.2.val,
      S.dat.lab.etup lst[p]] := by
  unfold sr2h2qpmEr; rw [List.getElem?_eq_getElem hp]

theorem sr2h2qpm_ca_eq {p : ℕ} (hp : p < lst.length) :
    sr2h2qpmCa S lst p = (S.Fr.F.cls (lst[p].2.2.1, lst[p].2.2.2)).val := by
  unfold sr2h2qpmCa; rw [List.getElem?_eq_getElem hp]

theorem sr2h2qpm_sj_eq {p : ℕ} (hp : p < lst.length) :
    sr2h2qpmSj S lst p = (S.sub lst[p].2.1).val := by
  unfold sr2h2qpmSj; rw [List.getElem?_eq_getElem hp]

theorem sr2h2qpm_cb_eq {p : ℕ} (hp : p < lst.length) :
    sr2h2qpmCb S lst p = (S.Fr.F.cls (lst[p].1, S.sub lst[p].2.1)).val := by
  unfold sr2h2qpmCb; rw [List.getElem?_eq_getElem hp]

theorem sr2h2qpm_qlo_eq {p : ℕ} (hp : p < lst.length) :
    sr2h2qpmQlo S lst p = E.csr.lOff (lst[p].1.val * E.x.n + lst[p].2.1.val) := by
  unfold sr2h2qpmQlo; rw [List.getElem?_eq_getElem hp]

theorem sr2h2qpm_qhi_eq {p : ℕ} (hp : p < lst.length) :
    sr2h2qpmQhi S lst p = E.csr.lOff (lst[p].1.val * E.x.n + lst[p].2.1.val + 1) := by
  unfold sr2h2qpmQhi; rw [List.getElem?_eq_getElem hp]

theorem sr2h2qpm_h0_eq {p : ℕ} (hp : p < lst.length) :
    sr2h2qpmH0 S lst p = srDemHist (rootInstOfListInst E.x E.w) (srRootEyMask E.x) 0
      lst[p].2.2.1 lst[p].2.1 0 := by
  unfold sr2h2qpmH0; rw [List.getElem?_eq_getElem hp]

end Defs


section Nums

theorem sr2h2qpm_n3 {n : ℕ} (hn : 1000 ≤ n) : 64 * n ^ 3 ≤ n ^ 17 := by
  have h1 : 64 ≤ n ^ 14 := le_trans (by omega) (Nat.le_self_pow (by norm_num) n)
  calc 64 * n ^ 3 = n ^ 3 * 64 := by ring
    _ ≤ n ^ 3 * n ^ 14 := Nat.mul_le_mul_left _ h1
    _ = n ^ 17 := by ring

theorem sr2h2qpm_q16 {n w : ℕ} (hn0 : n ≠ 0) (hq : 2 ^ w ≤ 16 * 2 ^ srQWinExp2 n) : 2 ^ w ≤ 16 * n := by
  have h1 : 2 ^ srQWinExp2 n ≤ n := by
    refine le_trans (Nat.pow_le_pow_right (by norm_num) (show srQWinExp2 n ≤ Nat.log2 n by
      unfold srQWinExp2; omega)) (Nat.log2_self_le hn0)
  omega



end Nums


section Mem
variable {E : Sr2PlanEnv} {M : ℕ} (S : Sr2hpySel E sr2hrdD.rg M)

/-- **Context-level memory facts** at the memory `μ` right before `sr2h2qerS_meets`. -/
structure Sr2h2qpmCtx (lim : Limits) (μ : ℕ → ℤ) (CTX IN PB : ℕ) (cw : List ℕ) : Prop where
  hcw : ∀ k < 21, μ (CTX + k) = (cw.getD k 0 : ℤ)
  hlen : cw.length = 21
  hcwW : ∀ k < 21, (cw.getD k 0 : ℤ) ≤ lim.word
  c3 : cw.getD 3 0 = E.x.n
  c4 : cw.getD 4 0 = E.w
  c7 : cw.getD 7 0 = 2 ^ E.w
  c12 : cw.getD 12 0 = E.csr.L_OFF
  c14 : cw.getD 14 0 = E.x.n * E.x.n * 2 ^ E.w
  c15 : cw.getD 15 0 = S.nSub
  hCTX : CTX + 21 ≤ IN
  hIP : IN ≤ PB
  hPS : PB ≤ lim.space
  hS4 : 4 ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hW : ((lim.space + 10 ^ 18 * (E.x.n + 3) + 2 ^ (Nat.log2 E.x.n + 2) : ℕ) : ℤ) ≤ lim.word
  hTI : E.ctx.TALLY_CTX + 32 ≤ IN
  hstat : ∀ a < E.ctx.TALLY_CTX + 32, μ a = E.μ2 a
  hPCL : ∀ (v : Fin E.x.n) (a : Fin S.nSub),
    μ (cw.getD 6 0 + v.val * S.nSub + a.val) = ((S.Fr.F.cls (v, a)).val : ℤ)
  hSUB : ∀ j : Fin E.x.n, μ (cw.getD 13 0 + j.val) = ((S.sub j).val : ℤ)
  hHBf : ∀ r ≤ E.w, Sr2h2qerFolded (rootInstOfListInst E.x E.w) (srRootEyMask E.x)
    (cw.getD 5 0) μ r
  bPCL : cw.getD 6 0 + E.x.n * S.nSub ≤ IN
  bSUB : cw.getD 13 0 + E.x.n ≤ IN
  bHB : cw.getD 5 0 + (E.w + 1) * (E.x.n * E.x.n * 2 ^ E.w) ≤ IN
  bRED : cw.getD 8 0 + 3 * (E.w + 1) * 2 ^ E.w ≤ lim.space

/-- **Edge and class table facts** at `μ` (the unpacked `Sr2lcEdgesAt`), for the list `lst`. -/
structure Sr2h2qpmEdges (lim : Limits) (μ : ℕ → ℤ) (IN : ℕ) (cw : List ℕ)
    (lst : List (Sr2lcEdge E.x.n E.x.n S.nSub)) : Prop where
  hnd : lst.Nodup
  hset : lst.toFinset = sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F
  hcnt : μ (cw.getD 0 0) = (lst.length : ℤ)
  hrec : ∀ q (hq : q < lst.length),
    μ (cw.getD 0 0 + 1 + 5 * q) = ((lst[q]).1.val : ℤ) ∧
    μ (cw.getD 0 0 + 1 + 5 * q + 1) = ((lst[q]).2.1.val : ℤ) ∧
    μ (cw.getD 0 0 + 1 + 5 * q + 2) = ((lst[q]).2.2.1.val : ℤ) ∧
    μ (cw.getD 0 0 + 1 + 5 * q + 3) = ((lst[q]).2.2.2.val : ℤ) ∧
    μ (cw.getD 0 0 + 1 + 5 * q + 4) = (S.dat.lab.etup lst[q] : ℤ)
  hC : μ (cw.getD 1 0) = (S.sr2h2qpCls.length : ℤ)
  hCt : ∀ τ (hτ : τ < S.sr2h2qpCls.length),
    μ (cw.getD 1 0 + 1 + (1 + cw.getD 2 0) * τ) = ((S.sr2h2qpCls[τ]).1 : ℤ) ∧
    (S.sr2h2qpCls[τ]).2.length = cw.getD 2 0 ∧
    ∀ r (hr : r < (S.sr2h2qpCls[τ]).2.length),
      μ (cw.getD 1 0 + 1 + (1 + cw.getD 2 0) * τ + 1 + r) = ((S.sr2h2qpCls[τ]).2[r] : ℤ)
  bE : cw.getD 0 0 + 1 + 5 * lst.length ≤ IN
  bC : cw.getD 1 0 + 1 + (1 + cw.getD 2 0) * S.sr2h2qpCls.length ≤ IN
  bD : cw.getD 16 0 + 2 * lst.length ≤ lim.space
  hclsW : ∀ τ (hτ : τ < S.sr2h2qpCls.length), ((S.sr2h2qpCls[τ]).1 : ℤ) ≤ lim.word ∧
    ∀ r (hr : r < (S.sr2h2qpCls[τ]).2.length), ((S.sr2h2qpCls[τ]).2[r] : ℤ) ≤ lim.word

end Mem

section Nums2

theorem sr2h2qpm_nums {n w : ℕ} (hn : 1000 ≤ n) (hq : 2 ^ w ≤ 16 * 2 ^ srQWinExp2 n) :
    n ≤ n ^ 17 ∧ 64 * n ^ 2 ≤ n ^ 17 ∧ n * n * 2 ^ w ≤ n ^ 17 ∧ 3 * 2 ^ w ≤ n ^ 17 ∧
      4 * n * 2 ^ w * n ≤ n ^ 17 := by
  have h16 := sr2h2qpm_q16 (by omega) hq
  have h3 := sr2h2qpm_n3 hn
  have e2 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e1 : n ≤ n ^ 3 := le_trans (by nlinarith) e2
  have e3 : n * n * 2 ^ w ≤ n * n * (16 * n) := Nat.mul_le_mul_left _ h16
  have e4 : 4 * n * 2 ^ w * n ≤ 4 * n * (16 * n) * n :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h16)
  refine ⟨le_trans e1 (by omega), by omega, ?_, ?_, ?_⟩
  · calc _ ≤ n * n * (16 * n) := e3
      _ = 16 * n ^ 3 := by ring
      _ ≤ _ := by omega
  · omega
  · calc _ ≤ 4 * n * (16 * n) * n := e4
      _ = 64 * n ^ 3 := by ring
      _ ≤ _ := h3

theorem sr2h2qpm_hb_arith (n w Ro v j : ℕ) (hRo : Ro ≤ w) (hv : v < n) (hj : j < n) :
    Ro * (n * n * 2 ^ w) + (v * n + j) * 2 ^ Ro ≤ (w + 1) * (n * n * 2 ^ w) := by
  have h1 : v * n + j < n * n := by nlinarith
  have h2 : (v * n + j) * 2 ^ Ro ≤ n * n * 2 ^ w :=
    Nat.mul_le_mul h1.le (Nat.pow_le_pow_right (by norm_num) hRo)
  have h3 : Ro * (n * n * 2 ^ w) ≤ w * (n * n * 2 ^ w) := Nat.mul_le_mul_right _ hRo
  calc _ ≤ w * (n * n * 2 ^ w) + n * n * 2 ^ w := by omega
    _ = _ := by ring

theorem sr2h2qpm_idx_lt {n m v a : ℕ} (hv : v < n) (ha : a < m) : v * m + a < n * m := by
  nlinarith

end Nums2


section Fb

variable {lim : Limits} {E : Sr2PlanEnv} {M : ℕ} {S : Sr2hpySel E sr2hrdD.rg M}
  {μ : ℕ → ℤ} {CTX IN PB : ℕ} {cw : List ℕ} {lst : List (Sr2lcEdge E.x.n E.x.n S.nSub)}

theorem sr2h2qpm_er0 {p : ℕ} (hp : p < lst.length) :
    (sr2h2qpmEr S lst p).getD 0 0 = lst[p].1.val := by rw [sr2h2qpm_er_eq hp]; rfl
theorem sr2h2qpm_er1 {p : ℕ} (hp : p < lst.length) :
    (sr2h2qpmEr S lst p).getD 1 0 = lst[p].2.1.val := by rw [sr2h2qpm_er_eq hp]; rfl
theorem sr2h2qpm_er2 {p : ℕ} (hp : p < lst.length) :
    (sr2h2qpmEr S lst p).getD 2 0 = lst[p].2.2.1.val := by rw [sr2h2qpm_er_eq hp]; rfl
theorem sr2h2qpm_er3 {p : ℕ} (hp : p < lst.length) :
    (sr2h2qpmEr S lst p).getD 3 0 = lst[p].2.2.2.val := by rw [sr2h2qpm_er_eq hp]; rfl
theorem sr2h2qpm_er4 {p : ℕ} (hp : p < lst.length) :
    (sr2h2qpmEr S lst p).getD 4 0 = S.dat.lab.etup lst[p] := by rw [sr2h2qpm_er_eq hp]; rfl

/-- The offset cells `LOFF + idx` hold `lOff idx` and lie below `IN`. -/
theorem Sr2h2qpmCtx.loff {N0 K : ℕ} {pn : List ℕ → Need} (Ok : Sr2PlanEnv.Ok N0 K pn E)
    (C : Sr2h2qpmCtx S lim μ CTX IN PB cw) {idx : ℕ} (h : idx ≤ E.x.n * E.x.n) :
    μ (cw.getD 12 0 + idx) = (E.csr.lOff idx : ℤ) ∧ cw.getD 12 0 + idx < IN := by
  rw [C.c12]
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := Ok.hcsrLay
  have hI := C.hTI
  have lt : E.csr.L_OFF + idx < E.ctx.TALLY_CTX + 32 := by omega
  refine ⟨?_, by omega⟩
  rw [C.hstat _ lt]; exact E.csr.hlOff_mem idx h

set_option maxHeartbeats 4000000 in
/-- **The memory facts of the edge fills** (`Sr2h2qerFb`) from the semantic memory facts. -/
theorem sr2h2qpm_fb {N0 K : ℕ} {pn : List ℕ → Need} (Ok : Sr2PlanEnv.Ok N0 K pn E)
    (C : Sr2h2qpmCtx S lim μ CTX IN PB cw) (Ed : Sr2h2qpmEdges S lim μ IN cw lst)
    (hn : 1000 ≤ E.x.n) (hqw : 2 ^ E.w ≤ 16 * 2 ^ srQWinExp2 E.x.n)
    (hword : ((E.x.n ^ 17 : ℕ) : ℤ) ≤ lim.word) (hNcls : S.Fr.F.nCls ≤ 64 * E.x.n ^ 2)
    (hetup : ∀ p (hp : p < lst.length), S.dat.lab.etup lst[p] < S.dat.lab.nT) :
    Sr2h2qerFb lim IN PB CTX lst.length μ cw (sr2h2qpmEr S lst) S.sr2h2qpCls
      (sr2h2qpmCa S lst) (sr2h2qpmCb S lst) (sr2h2qpmSj S lst) (sr2h2qpmQlo S lst)
      (sr2h2qpmQhi S lst) (sr2h2qpmH0 S lst) := by
  obtain ⟨hnW, hN64, hNq, h3q, h4q⟩ := sr2h2qpm_nums hn hqw
  have hn0 : 0 < E.x.n := by omega
  have hIPS : IN ≤ lim.space := le_trans C.hIP C.hPS
  have hnS : E.x.n ≤ lim.space := by have := C.bSUB; omega
  have wd : ∀ x : ℕ, x ≤ E.x.n ^ 17 → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hword
  have hcl : S.sr2h2qpCls.length = S.dat.lab.nT := S.sr2h2qp_cls_len
  have hQ1 : 1 ≤ 2 ^ E.w := Nat.one_le_two_pow
  have hwQ : E.w < 2 ^ E.w := Nat.lt_two_pow_self
  have hnP : S.nSub ≤ E.x.n * S.nSub := Nat.le_mul_of_pos_left _ hn0
  refine ⟨⟨C.hcw, C.hCTX, ?_, ?_, C.hIP, C.hPS, C.hS4, C.hsw, C.hcwW, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- her
    intro p hp k hk
    have := Ed.hrec p hp
    interval_cases k
    · rw [sr2h2qpm_er0 hp]; simpa using this.1
    · rw [sr2h2qpm_er1 hp]; exact this.2.1
    · rw [sr2h2qpm_er2 hp]; exact this.2.2.1
    · rw [sr2h2qpm_er3 hp]; exact this.2.2.2.1
    · rw [sr2h2qpm_er4 hp]; exact this.2.2.2.2
  · exact Ed.bE
  · -- herS
    intro p hp k hk
    have h0 := lst[p].1.isLt; have h1 := lst[p].2.1.isLt; have h2 := lst[p].2.2.1.isLt
    have h3 := lst[p].2.2.2.isLt; have h4 := hetup p hp
    have hbp := C.bPCL
    have hbc := Ed.bC
    have hT : S.dat.lab.nT ≤ (1 + cw.getD 2 0) * S.sr2h2qpCls.length := by
      rw [hcl]; exact Nat.le_mul_of_pos_left _ (by omega)
    interval_cases k
    · rw [sr2h2qpm_er0 hp]; omega
    · rw [sr2h2qpm_er1 hp]; omega
    · rw [sr2h2qpm_er2 hp]; omega
    · rw [sr2h2qpm_er3 hp]; omega
    · rw [sr2h2qpm_er4 hp]; omega
  · -- Cl
    refine ⟨Ed.hC, fun t ht => ⟨(Ed.hCt t ht).2.1, fun r hr => (Ed.hCt t ht).2.2 r hr⟩,
      fun t ht => (Ed.hCt t ht).1, Ed.bC, fun t ht r hr => (Ed.hclsW t ht).2 r hr,
      fun t ht => (Ed.hclsW t ht).1⟩
  · -- hwS
    rw [C.c4]
    have := C.bRED
    nlinarith
  · rw [C.c3]; exact C.hW
  · -- hca
    intro p hp
    rw [sr2h2qpm_er2 hp, sr2h2qpm_er3 hp, sr2h2qpm_ca_eq hp, C.c15]
    have hl := sr2h2qpm_idx_lt lst[p].2.2.1.isLt lst[p].2.2.2.isLt
    have hb := (S.Fr.F.cls (lst[p].2.2.1, lst[p].2.2.2)).isLt
    refine ⟨by have := C.bPCL; omega, C.hPCL _ _, wd _ (by omega)⟩
  · -- hsj
    intro p hp
    rw [sr2h2qpm_er1 hp, sr2h2qpm_sj_eq hp]
    exact ⟨by have := C.bSUB; have := lst[p].2.1.isLt; omega, C.hSUB _⟩
  · -- hcb
    intro p hp
    rw [sr2h2qpm_er0 hp, sr2h2qpm_sj_eq hp, sr2h2qpm_cb_eq hp, C.c15]
    have hl := sr2h2qpm_idx_lt lst[p].1.isLt (S.sub lst[p].2.1).isLt
    have hb := (S.Fr.F.cls (lst[p].1, S.sub lst[p].2.1)).isLt
    refine ⟨by have := C.bPCL; omega, C.hPCL _ _, wd _ (by omega)⟩
  · -- hqlo
    intro p hp
    rw [sr2h2qpm_er0 hp, sr2h2qpm_er1 hp, sr2h2qpm_qlo_eq hp, C.c3]
    have hl := sr2h2qpm_idx_lt lst[p].1.isLt lst[p].2.1.isLt
    have hlo := C.loff Ok (idx := lst[p].1.val * E.x.n + lst[p].2.1.val) (by omega)
    have hm := sr2h2qpm_lOff_le E (lst[p].1.val * E.x.n + lst[p].2.1.val) (by omega)
    have hm2 : (lst[p].1.val * E.x.n + lst[p].2.1.val) * 2 ^ E.w ≤ E.x.n * E.x.n * 2 ^ E.w :=
      Nat.mul_le_mul_right _ hl.le
    exact ⟨hlo.2, hlo.1, wd _ (by omega)⟩
  · -- hqhi
    intro p hp
    rw [sr2h2qpm_er0 hp, sr2h2qpm_er1 hp, sr2h2qpm_qhi_eq hp, C.c3]
    have hl := sr2h2qpm_idx_lt lst[p].1.isLt lst[p].2.1.isLt
    have hlo := C.loff Ok (idx := lst[p].1.val * E.x.n + lst[p].2.1.val + 1) (by omega)
    have hm := sr2h2qpm_lOff_le E (lst[p].1.val * E.x.n + lst[p].2.1.val + 1) (by omega)
    have hm2 : (lst[p].1.val * E.x.n + lst[p].2.1.val + 1) * 2 ^ E.w ≤
        E.x.n * E.x.n * 2 ^ E.w := Nat.mul_le_mul_right _ hl
    rw [← Nat.add_assoc] at hlo
    exact ⟨hlo.2, hlo.1, wd _ (by omega)⟩
  · -- hHB
    intro p hp
    unfold sr2h2qerHBrV
    rw [sr2h2qpm_er1 hp, sr2h2qpm_er2 hp, sr2h2qpm_er4 hp, C.c3, C.c4, C.c14]
    have hR := sr2h2qer_Ro_le S.sr2h2qpCls E.x.n E.w (S.dat.lab.etup lst[p])
    have := sr2h2qpm_hb_arith E.x.n E.w _ lst[p].2.2.1.val lst[p].2.1.val hR
      lst[p].2.2.1.isLt lst[p].2.1.isLt
    have := C.bHB
    omega
  · -- hP
    rw [C.c4]
    have : 2 ^ E.w + E.w + 1 ≤ 3 * 2 ^ E.w := by omega
    exact wd _ (by omega)
  · -- hRed
    intro p hp
    unfold sr2h2qerRedV
    rw [sr2h2qpm_er4 hp, C.c7, C.c3, C.c4]
    have hR := sr2h2qer_Ro_le S.sr2h2qpCls E.x.n E.w (S.dat.lab.etup lst[p])
    have h1 : 3 * 2 ^ E.w * sr2h2qerRo S.sr2h2qpCls E.x.n E.w (S.dat.lab.etup lst[p]) ≤
        3 * (E.w + 1) * 2 ^ E.w := by nlinarith
    have := C.bRED
    omega
  · -- h3Q
    rw [C.c7]
    have := C.bRED
    nlinarith
  · -- hWt
    intro p hp
    have := Ed.bD
    omega
  · -- hh0
    intro p hp
    rw [sr2h2qpm_er1 hp, sr2h2qpm_er2 hp, sr2h2qpm_h0_eq hp, C.c3]
    have h := C.hHBf 0 (Nat.zero_le _) lst[p].2.2.1 lst[p].2.1 0
    have e : cw.getD 5 0 + 0 * (E.x.n * E.x.n * 2 ^ E.w) +
        (lst[p].2.2.1.val * E.x.n + lst[p].2.1.val) * 2 ^ 0 + (0 : ZMod (2 ^ 0)).val =
        cw.getD 5 0 + (lst[p].2.2.1.val * E.x.n + lst[p].2.1.val) := by simp
    rw [e] at h
    have hl := sr2h2qpm_idx_lt lst[p].2.2.1.isLt lst[p].2.1.isLt
    have hb := C.bHB
    have hm : E.x.n * E.x.n * 2 ^ E.w ≤ (E.w + 1) * (E.x.n * E.x.n * 2 ^ E.w) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hle : E.x.n * E.x.n ≤ E.x.n * E.x.n * 2 ^ E.w := Nat.le_mul_of_pos_right _ hQ1
    exact ⟨by omega, h, wd _ (le_trans (Sr2hpySel.sr2h2qem_H_le (E := E) _ _ _ _) hnW)⟩

end Fb

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner stage E, pre-stage math side 3 (`ModSr2Hub2PlanQCoreEGPreM3`)

Prefix `sr2h2qpm`. The label facts: `nb = 1` (the signatures have length one), `etup < nT`, and an
empty class table gives an empty edge list.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qpm_sig_len {E : Sr2PlanEnv} {M : ℕ} (S : Sr2hpySel E sr2hrdD.rg M) (τ : ℕ) :
    (S.dat.lab.sig τ).length = 1 :=
  (sr2lag_sig_len (lay := sr2hrdLay M E.x.n) (S.φ : Sr2lakDig (sr2hrdLay M E.x.n)) S.sub
    ⟨0, S.hn⟩ ⟨0, S.hn⟩ τ).trans (sr2h2qdb_nTy M E.x.n)

theorem sr2h2qpm_pop_lt {E : Sr2PlanEnv} {M : ℕ} (S : Sr2hpySel E sr2hrdD.rg M) (τ : ℕ) :
    S.dat.lab.pop τ < 2 :=
  sr2lag_pop_lt (lay := sr2hrdLay M E.x.n) (S.φ : Sr2lakDig (sr2hrdLay M E.x.n)) S.sub
    ⟨0, S.hn⟩ ⟨0, S.hn⟩ τ

/-- **Label validity** of every selection of the root rule (as in `sr2h2qc_edges_done`). -/
theorem sr2h2qpm_lab : ∀ M : ℕ, 10 ^ 98 ≤ M → ∃ N1 : ℕ,
    ∀ (N0 : ℕ) (planNeed : List ℕ → Need) (E : Sr2PlanEnv), N1 ≤ N0 →
    Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E →
    ∀ (nPools : ℕ) (S : Sr2hpySel E sr2hrdD.rg M) (orig : Fin S.nSub → Fin nPools), S.OK orig →
      S.LabOK := by
  intro M hM
  obtain ⟨N2, hMn⟩ := sr2hrd_means_of (sr2hrh_thr_of sr2hrj_indMeans) sr2hrn_outTh M hM
  refine ⟨max N2 16, fun N0 planNeed E hN1 hOk nPools S orig hS => ?_⟩
  have hN2 : N2 ≤ N0 := le_trans (le_max_left _ _) hN1
  have hN16 : 16 ≤ N0 := le_trans (le_max_right _ _) hN1
  have hT : Sr2hrdTB M E S.sub S.srk S.φ := sr2hrm_test_le sr2hrdD S hS
    (hMn N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 planNeed E hN2 hN16 hOk S.nSub S.sub S.srk hS.hpool).1
  exact sr2hrp_lab M hM E S orig hS hT

section
variable {lim : Limits} {E : Sr2PlanEnv} {M : ℕ} {S : Sr2hpySel E sr2hrdD.rg M} {nPools : ℕ}
  {orig : Fin S.nSub → Fin nPools}

/-- Every listed edge has a tuple index below `nT`. -/
theorem sr2h2qpm_etup_lt (hS : S.OK orig) (hlab : S.LabOK)
    (lst : List (Sr2lcEdge E.x.n E.x.n S.nSub))
    (hset : lst.toFinset = sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F) :
    ∀ p (hp : p < lst.length), S.dat.lab.etup lst[p] < S.dat.lab.nT := by
  intro p hp
  have hx : lst[p] ∈ sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F := by
    rw [← hset]; exact List.mem_toFinset.2 (List.getElem_mem hp)
  have hx' : lst[p] ∈ sr2lcEdges (rootInstOfListInst E.x E.w) S.sub (S.dat.frame S.sub) := by
    rw [← hS.frame]; exact hx
  exact (hlab _ hx').1



end

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner stage E, pre-stage math side 4 (`ModSr2Hub2PlanQCoreEGPreM4`)

Prefix `sr2h2qpm`. `Sr2h2qpmDat` from the memory facts, `Sr2h2qerCwB`, and the bridge from the post of
`sr2h2qerS_meets` to `Sr2h2qegIn` (below).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section
variable {lim : Limits} {E : Sr2PlanEnv} {M : ℕ} {S : Sr2hpySel E sr2hrdD.rg M}
  {μ : ℕ → ℤ} {CTX IN PB : ℕ} {cw : List ℕ} {lst : List (Sr2lcEdge E.x.n E.x.n S.nSub)}

/-- The side data of the sums (`Sr2h2qpmDat`) from the memory facts. -/
theorem sr2h2qpm_dat {N0 K : ℕ} {pn : List ℕ → Need} (Ok : Sr2PlanEnv.Ok N0 K pn E)
    (C : Sr2h2qpmCtx S lim μ CTX IN PB cw) (Ed : Sr2h2qpmEdges S lim μ IN cw lst)
    (hn : 1000 ≤ E.x.n) (hqw : 2 ^ E.w ≤ 16 * 2 ^ srQWinExp2 E.x.n)
    (hEd : (sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F).card ≤
      E.x.n ^ 2 * 2 ^ (Nat.log2 E.x.n * 38 / 100))
    (hLR : ∀ p < E.csr.lOff (E.x.n * E.x.n), 0 ≤ E.μ2 (E.csr.L_VAL + p) ∧
      E.μ2 (E.csr.L_VAL + p) < ((2 ^ E.w : ℕ) : ℤ)) :
    Sr2h2qpmDat S lst cw (sr2h2qpmEr S lst) (sr2h2qpmQlo S lst) (sr2h2qpmQhi S lst)
      (sr2h2qpmH0 S lst) where
  hn := hn
  hnd := Ed.hnd
  hset := Ed.hset
  hn3 := C.c3
  hw := C.c4
  hlen := by rw [C.hlen]; norm_num
  her4 := fun p hp => sr2h2qpm_er4 hp
  hq := fun p hp => by
    rw [sr2h2qpm_qhi_eq hp, sr2h2qpm_qlo_eq hp, sr2h2qpm_card_L E hLR]
  hh := fun p hp => sr2h2qpm_h0_eq hp
  hqw := hqw
  hEd := hEd

theorem sr2h2qpm_hb_arith2 (n w Ro v j : ℕ) (hRo : Ro ≤ w) (hv : v < n) (hj : j < n) :
    Ro * (n * n * 2 ^ w) + (v * n + j) * 2 ^ Ro + 2 ^ Ro ≤ (w + 1) * (n * n * 2 ^ w) := by
  have h1 : v * n + j + 1 ≤ n * n := by nlinarith
  have h2 : (v * n + j + 1) * 2 ^ Ro ≤ n * n * 2 ^ w :=
    Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by norm_num) hRo)
  have h3 : Ro * (n * n * 2 ^ w) ≤ w * (n * n * 2 ^ w) := Nat.mul_le_mul_right _ hRo
  calc _ = Ro * (n * n * 2 ^ w) + (v * n + j + 1) * 2 ^ Ro := by ring
    _ ≤ w * (n * n * 2 ^ w) + n * n * 2 ^ w := by omega
    _ = _ := by ring

/-- The donor-key cells `L_VAL + q`, `q < lOff (n n)`: below `IN`, and in `[0, 2^w)` (static). -/
theorem Sr2h2qpmCtx.lval {N0 K : ℕ} {pn : List ℕ → Need} (Ok : Sr2PlanEnv.Ok N0 K pn E)
    (C : Sr2h2qpmCtx S lim μ CTX IN PB cw) {q : ℕ}
    (hq : q < E.csr.lOff (E.x.n * E.x.n)) :
    E.csr.L_VAL + q < IN ∧ μ (E.csr.L_VAL + q) = E.μ2 (E.csr.L_VAL + q) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := Ok.hcsrLay
  have hI := C.hTI
  have hm := sr2h2qpm_lOff_le E (E.x.n * E.x.n) le_rfl
  have hqq := Ok.hq
  have h3 : E.csr.L_VAL + q < E.ctx.TALLY_CTX + 32 := by
    rw [hqq] at l7; omega
  exact ⟨by omega, C.hstat _ h3⟩

/-- The per-tuple word bounds of `Sr2h2qerCwB`. -/
theorem sr2h2qpm_tau_bounds (hn : 1000 ≤ E.x.n) (hqw : 2 ^ E.w ≤ 16 * 2 ^ srQWinExp2 E.x.n)
    {W : ℤ} (hword : ((E.x.n ^ 17 : ℕ) : ℤ) ≤ W) {τ : ℕ} (hτ : τ < S.dat.lab.nT) :
    ((2 ^ (E.w - sr2h2qerRo S.sr2h2qpCls E.x.n E.w τ) +
        (E.w - sr2h2qerRo S.sr2h2qpCls E.x.n E.w τ) + 1 : ℕ) : ℤ) ≤ W ∧
      (sr2h2qerTl (sr2h2qerLv E.x.n) (sr2h2qerEo S.sr2h2qpCls E.x.n τ) ≠ 1 →
        ((sr2h2qerK2 (sr2h2qerLv E.x.n) (sr2h2qerEo S.sr2h2qpCls E.x.n τ) *
          2 ^ (E.w - sr2h2qerRo S.sr2h2qpCls E.x.n E.w τ) * 2 : ℕ) : ℤ) ≤ W) ∧
      ((4 * 2 ^ (E.w - sr2h2qerRo S.sr2h2qpCls E.x.n E.w τ) : ℕ) : ℤ) ≤ W := by
  obtain ⟨hnW, hN64, hNq, h3q, h4q⟩ := sr2h2qpm_nums hn hqw
  have wd : ∀ x : ℕ, x ≤ E.x.n ^ 17 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hword
  have hw : 2 ^ (E.w - sr2h2qerRo S.sr2h2qpCls E.x.n E.w τ) ≤ 2 ^ E.w :=
    Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have hwQ : E.w < 2 ^ E.w := Nat.lt_two_pow_self
  have hsub := Nat.sub_le E.w (sr2h2qerRo S.sr2h2qpCls E.x.n E.w τ)
  have hQ1 : 1 ≤ 2 ^ E.w := Nat.one_le_two_pow
  have hn0 : 0 < E.x.n := by omega
  have hQn : 4 * 2 ^ E.w ≤ 4 * E.x.n * 2 ^ E.w * E.x.n := by
    have h1 : 2 ^ E.w ≤ E.x.n * 2 ^ E.w := Nat.le_mul_of_pos_left _ hn0
    have h2 : E.x.n * 2 ^ E.w ≤ E.x.n * 2 ^ E.w * E.x.n := Nat.le_mul_of_pos_right _ hn0
    have h3 : 4 * E.x.n * 2 ^ E.w * E.x.n = 4 * (E.x.n * 2 ^ E.w * E.x.n) := by ring
    omega
  refine ⟨wd _ (by omega), fun ht => ?_, wd _ (by omega)⟩
  have htl : (sr2hpcParT E S.dat.lab τ).tail = false := by
    rw [S.sr2h2qp_Tl hτ hn] at ht
    cases h : (sr2hpcParT E S.dat.lab τ).tail
    · rfl
    · simp [h] at ht
  rw [S.sr2h2qp_K2 hτ hn, if_neg (by simp [htl])]
  have hK := S.sr2h2qem_powK_le τ htl hn0
  apply wd
  calc _ ≤ E.x.n * 2 ^ E.w * 2 := by gcongr
    _ ≤ 4 * E.x.n * 2 ^ E.w * E.x.n := by
      have h1 : 2 ^ E.w ≤ E.x.n * 2 ^ E.w := Nat.le_mul_of_pos_left _ hn0
      have h2 : E.x.n * 2 ^ E.w ≤ E.x.n * 2 ^ E.w * E.x.n := Nat.le_mul_of_pos_right _ hn0
      have h3 : 4 * E.x.n * 2 ^ E.w * E.x.n = 4 * (E.x.n * 2 ^ E.w * E.x.n) := by ring
      omega
    _ ≤ _ := h4q

/-- **`Sr2h2qerCwB`**: the word bounds of the weight fills. -/
theorem sr2h2qpm_cwb (H : Sr2h2qpmDat S lst cw er qlo qhi h0) {W : ℤ}
    (hword : ((E.x.n ^ 17 : ℕ) : ℤ) ≤ W) (hW : lim.word = W) :
    Sr2h2qerCwB lim lst.length cw er S.sr2h2qpCls qlo qhi h0 := by
  obtain ⟨hnW, hN64, hNq, h3q, h4q⟩ := sr2h2qpm_nums H.hn H.hqw
  have wd : ∀ x : ℕ, x ≤ E.x.n ^ 17 → (x : ℤ) ≤ lim.word := fun x hx =>
    hW ▸ le_trans (by exact_mod_cast hx) hword
  have hCand : ∀ p (hp : p < lst.length), (qhi p - qlo p) * h0 p ≤ E.x.n := fun p hp => by
    have := S.sr2h2qem_candE_le lst[p]
    unfold Sr2hpySel.sr2h2qemCandE at this
    rw [← H.hq p hp, ← H.hh p hp] at this
    exact this
  refine ⟨fun p hp => wd _ (le_trans (hCand p hp) hnW), fun t ht p hp hτ => ?_⟩
  have hτ' : (er p).getD 4 0 < S.dat.lab.nT := by rw [S.sr2h2qp_cls_len] at hτ; exact hτ
  have hb := sr2h2qpm_tau_bounds (S := S) H.hn H.hqw (W := lim.word) (hW ▸ hword) hτ'
  rw [H.hn3, H.hw]
  refine ⟨?_, hb.1, hb.2.1, hb.2.2⟩
  unfold sr2h2qerCwVal
  rw [S.sr2h2qp_CwT H.hn cw (er p) H.hn3 H.hw ⟨t, ht⟩]
  apply wd
  calc _ ≤ (4 * E.x.n * 2 ^ E.w) * E.x.n :=
        Nat.mul_le_mul (S.sr2h2qem_CW_le (by have := H.hn; omega) _ _) (hCand p hp)
    _ ≤ _ := h4q

end

section Bridge
variable {lim : Limits} {E : Sr2PlanEnv} {M : ℕ} (S : Sr2hpySel E sr2hrdD.rg M)
  (lst : List (Sr2lcEdge E.x.n E.x.n S.nSub))

/-- The histogram value `srDemHist r v j x` at the order `r = wRed` of the edge's tuple. -/
noncomputable def sr2h2qpmHv (p x : ℕ) : ℕ :=
  match lst[p]? with
  | some y => srDemHist (rootInstOfListInst E.x E.w) (srRootEyMask E.x)
      (sr2hpcParT E S.dat.lab (S.dat.lab.etup y)).wRed y.2.2.1 y.2.1
      ((x : ℕ) : ZMod (2 ^ (sr2hpcParT E S.dat.lab (S.dat.lab.etup y)).wRed))
  | none => 0

/-- The context after the weight totals: `cw` with the three `D` words set. -/
noncomputable abbrev sr2h2qpmCw1 (cw : List ℕ) : List ℕ :=
  sr2h2qerCw1 cw lst.length S.sr2h2qpCls (sr2h2qpmEr S lst) (sr2h2qpmQlo S lst)
    (sr2h2qpmQhi S lst) (sr2h2qpmH0 S lst)

variable {S lst}

theorem sr2h2qpm_hv_eq {p : ℕ} (hp : p < lst.length) (x : ℕ) :
    sr2h2qpmHv S lst p x = srDemHist (rootInstOfListInst E.x E.w) (srRootEyMask E.x)
      (sr2hpcParT E S.dat.lab (S.dat.lab.etup lst[p])).wRed lst[p].2.2.1 lst[p].2.1
      ((x : ℕ) : ZMod (2 ^ (sr2hpcParT E S.dat.lab (S.dat.lab.etup lst[p])).wRed)) := by
  unfold sr2h2qpmHv; rw [List.getElem?_eq_getElem hp]

set_option maxHeartbeats 8000000 in
/-- **The bridge**: the post of `sr2h2qerS_meets` (and its frame) gives `Sr2h2qegIn` at `FIN`. -/
theorem sr2h2qpm_egin {N0 K : ℕ} {pn : List ℕ → Need} (Ok : Sr2PlanEnv.Ok N0 K pn E)
    {μ μ' : ℕ → ℤ} {CTX IN PB : ℕ} {cw : List ℕ}
    (C : Sr2h2qpmCtx S lim μ CTX IN PB cw) (Ed : Sr2h2qpmEdges S lim μ IN cw lst)
    (hn : 1000 ≤ E.x.n) (hqw : 2 ^ E.w ≤ 16 * 2 ^ srQWinExp2 E.x.n)
    (hEd : (sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F).card ≤
      E.x.n ^ 2 * 2 ^ (Nat.log2 E.x.n * 38 / 100))
    (hLR : ∀ p < E.csr.lOff (E.x.n * E.x.n), 0 ≤ E.μ2 (E.csr.L_VAL + p) ∧
      E.μ2 (E.csr.L_VAL + p) < ((2 ^ E.w : ℕ) : ℤ))
    (hetup : ∀ p (hp : p < lst.length), S.dat.lab.etup lst[p] < S.dat.lab.nT)
    {CTX2 EA DSC HEAD NXT RED FIN : ℕ} (hRED8 : cw.getD 8 0 = RED) (hDSC : cw.getD 16 0 = DSC)
    (hIC : IN ≤ CTX2) (hED : EA + 6 * lst.length + 6 ≤ DSC) (hDR : DSC + 2 * lst.length + 1 ≤ RED)
    (hRQ : RED + 3 * (E.w + 1) * 2 ^ E.w ≤ FIN) (hHN : HEAD + S.Fr.F.nCls ≤ NXT)
    (hNF : NXT + lst.length ≤ FIN) (hEA : EA + 6 * lst.length ≤ FIN) (hHF : HEAD + S.Fr.F.nCls ≤ FIN)
    (hFP : FIN ≤ PB) (hINF : IN ≤ FIN)
    (P1 : Sr2h2qerRecPost μ' lst.length EA DSC (sr2h2qpmCa S lst) (sr2h2qpmCb S lst)
      (sr2h2qpmQlo S lst) (sr2h2qpmQhi S lst)
      (fun i => sr2h2qerHBrV S.sr2h2qpCls (sr2h2qpmCw1 S lst cw) (sr2h2qpmEr S lst i))
      (fun i => (sr2h2qpmCw1 S lst cw).getD 16 0 + 2 * i)
      (fun i => sr2h2qerOmVal S.sr2h2qpCls (sr2h2qpmCw1 S lst cw) (sr2h2qpmEr S lst i))
      (fun i => sr2h2qerRedV S.sr2h2qpCls (sr2h2qpmCw1 S lst cw) (sr2h2qpmEr S lst i)))
    (P2 : ∀ j ≤ E.w, ∀ n < 3 * 2 ^ E.w, μ' (RED + 3 * j * 2 ^ E.w + n) = ((n % 2 ^ j : ℕ) : ℤ))
    (P3 : ∀ c < S.Fr.F.nCls, Sr2lcpLL μ' NXT (μ' (HEAD + c))
      (sr2lcpBk (fun q => max (sr2h2qpmCa S lst q) (sr2h2qpmCb S lst q)) lst.length c))
    (P4 : ∀ a < PB, (a < CTX2 + 21 ∨ FIN ≤ a) → a ≠ CTX2 + 9 → a ≠ CTX2 + 10 → a ≠ CTX2 + 11 →
      μ' a = μ a) :
    Sr2h2qegIn S lst μ' EA HEAD NXT FIN E.csr.L_VAL (sr2h2qpmCa S lst) (sr2h2qpmCb S lst)
      (sr2h2qpmQlo S lst) (sr2h2qpmQhi S lst)
      (fun p => sr2h2qerHBrV S.sr2h2qpCls (sr2h2qpmCw1 S lst cw) (sr2h2qpmEr S lst p))
      (fun p => (sr2h2qpmCw1 S lst cw).getD 16 0 + 2 * p)
      (fun p => sr2h2qerOmVal S.sr2h2qpCls (sr2h2qpmCw1 S lst cw) (sr2h2qpmEr S lst p))
      (fun p => sr2h2qerRedV S.sr2h2qpCls (sr2h2qpmCw1 S lst cw) (sr2h2qpmEr S lst p))
      (fun p => 2 ^ sr2h2qerRo S.sr2h2qpCls E.x.n E.w ((sr2h2qpmEr S lst p).getD 4 0))
      (sr2h2qpmHv S lst) (fun q => (μ' (E.csr.L_VAL + q)).toNat) := by
  have H := sr2h2qpm_dat Ok C Ed hn hqw hEd hLR
  obtain ⟨g3, g9, g10, g11⟩ := H.cw1_getD
  have hk : ∀ k, (k < 9 ∨ 12 ≤ k) → (sr2h2qpmCw1 S lst cw).getD k 0 = cw.getD k 0 :=
    fun k hk => sr2h2qerSetD_ne _ _ _ _ k hk
  have hfr : ∀ a < IN, μ' a = μ a := fun a ha =>
    P4 a (by have := C.hIP; have := hFP; omega) (Or.inl (by omega)) (by omega) (by omega)
      (by omega)
  have hwR : ∀ p (hp : p < lst.length), sr2h2qerRo S.sr2h2qpCls E.x.n E.w
      ((sr2h2qpmEr S lst p).getD 4 0) = (sr2hpcParT E S.dat.lab (S.dat.lab.etup lst[p])).wRed :=
    fun p hp => by rw [sr2h2qpm_er4 hp]; exact S.sr2h2qp_Ro (hetup p hp) hn
  have hwle : ∀ p (hp : p < lst.length),
      (sr2hpcParT E S.dat.lab (S.dat.lab.etup lst[p])).wRed ≤ E.w :=
    fun p hp => S.sr2h2qem_wRed_le _
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := Ok.hcsrLay
  have hqq := Ok.hq
  have hLc := sr2h2qpm_lOff_le E (E.x.n * E.x.n) le_rfl
  have hTI := C.hTI
  have hLv : ∀ q < E.csr.lOff (E.x.n * E.x.n),
      E.csr.L_VAL + q < IN ∧ μ' (E.csr.L_VAL + q) = E.μ2 (E.csr.L_VAL + q) := fun q hq => by
    obtain ⟨a, b⟩ := C.lval Ok hq
    exact ⟨a, by rw [hfr _ a, b]⟩
  have hidx : ∀ p (hp : p < lst.length), lst[p].1.val * E.x.n + lst[p].2.1.val + 1 ≤
      E.x.n * E.x.n := fun p hp => sr2h2qpm_idx_lt lst[p].1.isLt lst[p].2.1.isLt
  have hqhi_le : ∀ p (hp : p < lst.length), sr2h2qpmQhi S lst p ≤
      E.csr.lOff (E.x.n * E.x.n) := fun p hp => by
    rw [sr2h2qpm_qhi_eq hp]; exact sr2h2qpm_lOff_mono E (hidx p hp) le_rfl
  have hlo_le_hi : ∀ p (hp : p < lst.length), sr2h2qpmQlo S lst p ≤ sr2h2qpmQhi S lst p :=
    fun p hp => by
      rw [sr2h2qpm_qlo_eq hp, sr2h2qpm_qhi_eq hp]
      exact sr2h2qpm_lOff_mono E (Nat.le_succ _) (hidx p hp)
  refine ⟨fun p hp => sr2h2qpm_ca_eq hp, fun p hp => sr2h2qpm_cb_eq hp, ?_, P3, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- hrec
    intro p hp
    refine ⟨P1.1 p hp, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show EA + 6 * p + 1 = EA + 1 + 6 * p by omega]; exact P1.2.1 p hp
    · rw [show EA + 6 * p + 2 = EA + 2 + 6 * p by omega]; exact P1.2.2.1 p hp
    · rw [show EA + 6 * p + 3 = EA + 3 + 6 * p by omega]; exact P1.2.2.2.1 p hp
    · rw [show EA + 6 * p + 4 = EA + 4 + 6 * p by omega]; exact P1.2.2.2.2.1 p hp
    · rw [show EA + 6 * p + 5 = EA + 5 + 6 * p by omega]; exact P1.2.2.2.2.2.1 p hp
  · -- hD
    intro p hp
    have hd16 : (sr2h2qpmCw1 S lst cw).getD 16 0 = DSC := by rw [hk 16 (by omega), hDSC]
    have hRle : sr2h2qerRo S.sr2h2qpCls E.x.n E.w ((sr2h2qpmEr S lst p).getD 4 0) ≤ E.w :=
      sr2h2qer_Ro_le _ _ _ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show μ' ((sr2h2qpmCw1 S lst cw).getD 16 0 + 2 * p) = _
      rw [hd16]; exact P1.2.2.2.2.2.2.1 p hp
    · show μ' ((sr2h2qpmCw1 S lst cw).getD 16 0 + 2 * p + 1) = _
      rw [hd16, show DSC + 2 * p + 1 = DSC + 1 + 2 * p by omega]
      exact P1.2.2.2.2.2.2.2 p hp
    · intro n hn3
      show μ' (sr2h2qerRedV S.sr2h2qpCls (sr2h2qpmCw1 S lst cw) (sr2h2qpmEr S lst p) + n) = _
      unfold sr2h2qerRedV
      rw [hk 8 (by omega), hk 7 (by omega), hk 3 (by omega), hk 4 (by omega), C.c7, C.c3, C.c4,
        hRED8, show RED + 3 * 2 ^ E.w * sr2h2qerRo S.sr2h2qpCls E.x.n E.w
          ((sr2h2qpmEr S lst p).getD 4 0) + n = RED + 3 * sr2h2qerRo S.sr2h2qpCls E.x.n E.w
          ((sr2h2qpmEr S lst p).getD 4 0) * 2 ^ E.w + n by ring]
      exact P2 _ hRle n hn3
    · intro x hx
      show μ' (sr2h2qerHBrV S.sr2h2qpCls (sr2h2qpmCw1 S lst cw) (sr2h2qpmEr S lst p) + x) = _
      have hRo := hwR p hp
      have hx' : x < 2 ^ (sr2hpcParT E S.dat.lab (S.dat.lab.etup lst[p])).wRed := by
        rw [← hRo]; exact hx
      have hcb := C.bHB
      have har := sr2h2qpm_hb_arith2 E.x.n E.w (sr2hpcParT E S.dat.lab (S.dat.lab.etup lst[p])).wRed
        lst[p].2.2.1.val lst[p].2.1.val (hwle p hp) lst[p].2.2.1.isLt lst[p].2.1.isLt
      unfold sr2h2qerHBrV
      rw [hk 5 (by omega), hk 14 (by omega), hk 3 (by omega), hk 4 (by omega), C.c14, C.c3, C.c4,
        sr2h2qpm_er1 hp, sr2h2qpm_er2 hp, hRo]
      have h := C.hHBf _ (hwle p hp) lst[p].2.2.1 lst[p].2.1
        ((x : ℕ) : ZMod (2 ^ (sr2hpcParT E S.dat.lab (S.dat.lab.etup lst[p])).wRed))
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx'] at h
      rw [hfr _ (by omega), sr2h2qpm_hv_eq hp x]
      exact h
    · intro q hq1 hq2
      have hq' : q < E.csr.lOff (E.x.n * E.x.n) := lt_of_lt_of_le hq2 (hqhi_le p hp)
      obtain ⟨_, he⟩ := hLv q hq'
      obtain ⟨a0, a1⟩ := hLR q hq'
      rw [← he] at a0 a1
      refine ⟨?_, ?_⟩
      · show μ' (E.csr.L_VAL + q) = (((μ' (E.csr.L_VAL + q)).toNat : ℕ) : ℤ)
        exact (Int.toNat_of_nonneg a0).symm
      · show (μ' (E.csr.L_VAL + q)).toNat < 2 ^ E.w
        omega
  · -- hgeo
    intro p hp
    have hd16 : (sr2h2qpmCw1 S lst cw).getD 16 0 = DSC := by rw [hk 16 (by omega), hDSC]
    have hRle := sr2h2qer_Ro_le S.sr2h2qpCls E.x.n E.w ((sr2h2qpmEr S lst p).getD 4 0)
    refine ⟨Nat.two_pow_pos _, hlo_le_hi p hp, ?_, ?_, ?_, ?_⟩
    · show sr2h2qerRedV S.sr2h2qpCls (sr2h2qpmCw1 S lst cw) (sr2h2qpmEr S lst p) +
        3 * 2 ^ E.w ≤ FIN
      unfold sr2h2qerRedV
      rw [hk 8 (by omega), hk 7 (by omega), hk 3 (by omega), hk 4 (by omega), C.c7, C.c3, C.c4,
        hRED8]
      have h1 : 3 * 2 ^ E.w * sr2h2qerRo S.sr2h2qpCls E.x.n E.w ((sr2h2qpmEr S lst p).getD 4 0) ≤
          3 * 2 ^ E.w * E.w := Nat.mul_le_mul_left _ hRle
      have h2 : 3 * (E.w + 1) * 2 ^ E.w = 3 * 2 ^ E.w * E.w + 3 * 2 ^ E.w := by ring
      omega
    · show sr2h2qerHBrV S.sr2h2qpCls (sr2h2qpmCw1 S lst cw) (sr2h2qpmEr S lst p) +
        2 ^ sr2h2qerRo S.sr2h2qpCls E.x.n E.w ((sr2h2qpmEr S lst p).getD 4 0) ≤ FIN
      have hcb := C.bHB
      have har := sr2h2qpm_hb_arith2 E.x.n E.w
        (sr2h2qerRo S.sr2h2qpCls E.x.n E.w ((sr2h2qpmEr S lst p).getD 4 0))
        lst[p].2.2.1.val lst[p].2.1.val hRle lst[p].2.2.1.isLt lst[p].2.1.isLt
      unfold sr2h2qerHBrV
      rw [hk 5 (by omega), hk 14 (by omega), hk 3 (by omega), hk 4 (by omega), C.c14, C.c3, C.c4,
        sr2h2qpm_er1 hp, sr2h2qpm_er2 hp]
      omega
    · show E.csr.L_VAL + sr2h2qpmQhi S lst p ≤ FIN
      have := hqhi_le p hp
      rw [hqq] at l7
      omega
    · show (sr2h2qpmCw1 S lst cw).getD 16 0 + 2 * p + 2 ≤ FIN
      rw [hd16]; omega
  · -- hΩ
    intro p hp
    show sr2h2qerOmVal S.sr2h2qpCls (sr2h2qpmCw1 S lst cw) (sr2h2qpmEr S lst p) = _
    rw [S.sr2h2qp_Om H.hn _ _ g3 g9 g10 g11, sr2h2qpm_er4 hp]
  · -- hm
    intro p hp
    show 2 ^ sr2h2qerRo S.sr2h2qpCls E.x.n E.w ((sr2h2qpmEr S lst p).getD 4 0) = _
    rw [hwR p hp]
  · intro p hp x
    exact sr2h2qpm_hv_eq hp x
  · -- hinj
    intro p hp
    have h := sr2h2qp_L_inj E.csr lst[p].1 lst[p].2.1 hLR
    rw [← sr2h2qpm_qlo_eq hp, ← sr2h2qpm_qhi_eq hp] at h
    refine h.congr fun q hq => ?_
    have hq2 : q < sr2h2qpmQhi S lst p := (Finset.mem_Ico.1 (by exact_mod_cast hq)).2
    have := (hLv q (lt_of_lt_of_le hq2 (hqhi_le p hp))).2
    show _ = ((((μ' (E.csr.L_VAL + q)).toNat : ℕ)) : ZMod (2 ^ E.w))
    rw [this]
  · -- himg
    intro p hp
    have h := sr2h2qp_L_img E.csr lst[p].1 lst[p].2.1 hLR
    rw [← sr2h2qpm_qlo_eq hp, ← sr2h2qpm_qhi_eq hp] at h
    rw [← h]
    refine Finset.image_congr fun q hq => ?_
    have hq2 : q < sr2h2qpmQhi S lst p := (Finset.mem_Ico.1 (by exact_mod_cast hq)).2
    have := (hLv q (lt_of_lt_of_le hq2 (hqhi_le p hp))).2
    show ((((μ' (E.csr.L_VAL + q)).toNat : ℕ)) : ZMod (2 ^ E.w)) = _
    rw [this]
  · exact hEA
  · exact hHF
  · exact hNF

/-- **`hV`** of `sr2h2qerS_meets`: the class cells are below `nCls`. -/
theorem sr2h2qpm_hV : ∀ q < lst.length, sr2h2qpmCa S lst q < S.Fr.F.nCls ∧
    sr2h2qpmCb S lst q < S.Fr.F.nCls := fun q hq => by
  rw [sr2h2qpm_ca_eq hq, sr2h2qpm_cb_eq hq]
  exact ⟨(S.Fr.F.cls (lst[q].2.2.1, lst[q].2.2.2)).isLt,
    (S.Fr.F.cls (lst[q].1, S.sub lst[q].2.1)).isLt⟩


end Bridge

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
# Hub planner stage E, pre-stage assembly 1 (`ModSr2Hub2PlanQCoreEGPreD1`)

Prefix `sr2h2qpd`. Region containment for the class tables (PCL in region C, edge and class tables
in region D), and the bound on the signature cells.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **Region C's class table `PCL`** lies in `[RB, RC)` and the header words are readable. -/
theorem sr2h2qpd_pcl {E : Sr2PlanEnv} {nSub : ℕ} {Fr : Sr2hpxFr E nSub} {μ : ℕ → ℤ}
    {RB RC : ℕ} (hC : Sr2h2qcLoc (Sr2h2qcFrmAt Fr RB) μ RB RC) (hn : 0 < E.x.n)
    (hs : 0 < nSub) :
    ∃ FRM PCL : ℕ, μ RB = (FRM : ℤ) ∧ μ (FRM + 9) = (Fr.F.nCls : ℤ) ∧ μ (FRM + 10) = (PCL : ℤ) ∧
      RB < RC ∧ FRM + 10 < RC ∧ PCL + E.x.n * nSub ≤ RC ∧
      ∀ μ'' : ℕ → ℤ, (∀ b, RB ≤ b → b < RC → μ'' b = μ b) →
        ∀ (v : Fin E.x.n) (a : Fin nSub),
          μ'' (PCL + v.val * nSub + a.val) = ((Fr.F.cls (v, a)).val : ℤ) := by
  obtain ⟨FRM, -, e0, -⟩ := sr2h2qc_loc_now hC
  have hF : ∀ μ'' : ℕ → ℤ, (∀ b, RB ≤ b → b < RC → μ'' b = μ b) → RB < RC →
      Sr2lcFrameAt μ'' FRM [Fr.F.ent] Fr.F := by
    intro μ'' hag hlt
    obtain ⟨FRM', -, e0', -, -, -, -, -, -, -, -, hfa, -⟩ := hC μ'' hag
    have : (FRM' : ℤ) = FRM := by rw [← e0', ← e0, hag RB le_rfl hlt]
    have : FRM' = FRM := by exact_mod_cast this
    subst this
    exact hfa
  have hRB : RB ≤ RB ∧ RB < RC := sr2h2qdl_mem hC fun μ'' _ h => by
    obtain ⟨FRM', -, e0', -⟩ := h
    rw [e0']; positivity
  obtain ⟨-, -, -, -, -, PCL, -, -, -, -, -, -, -, -, -, -, h9, h10, -, hcl, -, -, -, -⟩ :=
    hF μ (fun _ _ _ => rfl) hRB.2
  have m9 := sr2h2qdl_mem (a := FRM + 9) hC fun μ'' hag _ => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h9', -⟩ := hF μ'' hag hRB.2
    rw [h9']; positivity
  have m10 := sr2h2qdl_mem (a := FRM + 10) hC fun μ'' hag _ => by
    obtain ⟨-, -, -, -, -, PCL', -, -, -, -, -, -, -, -, -, -, -, h10', -⟩ := hF μ'' hag hRB.2
    rw [h10']; positivity
  have hT : ∀ μ'' : ℕ → ℤ, (∀ b, RB ≤ b → b < RC → μ'' b = μ b) →
      ∀ (v : Fin E.x.n) (a : Fin nSub),
        μ'' (PCL + v.val * nSub + a.val) = ((Fr.F.cls (v, a)).val : ℤ) := by
    intro μ'' hag
    obtain ⟨-, -, -, -, -, PCL', -, -, -, -, -, -, -, -, -, -, -, h10', -, hcl', -, -, -, -⟩ :=
      hF μ'' hag hRB.2
    have eP : (PCL' : ℤ) = PCL := by rw [← h10', ← h10, hag _ m10.1 m10.2]
    have eP' : PCL' = PCL := by exact_mod_cast eP
    subst eP'
    exact hcl'
  have hlast : (E.x.n - 1) * nSub + (nSub - 1) + 1 = E.x.n * nSub := by
    have key : ∀ N S : ℕ, 0 < N → 0 < S → (N - 1) * S + (S - 1) + 1 = N * S := by
      intro N S hN hS
      obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
      obtain ⟨l, rfl⟩ : ∃ l, S = l + 1 := ⟨S - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    exact key _ _ hn hs
  have mP0 := sr2h2qdl_mem (a := PCL + 0 * nSub + 0) hC fun μ'' hag _ => by
    rw [hT μ'' hag ⟨0, hn⟩ ⟨0, hs⟩]; positivity
  have mP1 := sr2h2qdl_mem (a := PCL + (E.x.n - 1) * nSub + (nSub - 1)) hC fun μ'' hag _ => by
    rw [hT μ'' hag ⟨E.x.n - 1, by omega⟩ ⟨nSub - 1, by omega⟩]; positivity
  exact ⟨FRM, PCL, e0, h9, h10, hRB.2, m10.2, by omega, hT⟩

/-- **Region D's tables** lie in `[RC, RD)`. -/
theorem sr2h2qpd_lab {E : Sr2PlanEnv} {M : ℕ} {S : Sr2hpySel E sr2hrdD.rg M} {μ : ℕ → ℤ}
    {RC RD : ℕ} (hD : Sr2h2qcLoc (Sr2h2qcLabAt S RC) μ RC RD) :
    ∃ EDG CLS nb : ℕ, μ RC = (EDG : ℤ) ∧ μ (RC + 1) = (CLS : ℤ) ∧ μ (RC + 2) = (nb : ℤ) ∧
      RC + 2 < RD ∧
      Sr2lcEdgesAt μ EDG CLS nb (rootInstOfListInst E.x E.w) S.sub S.Fr.F S.dat.lab.etup
        S.sr2h2qpCls ∧
      (∀ k : ℕ, μ EDG = (k : ℤ) → EDG + 1 + 5 * k ≤ RD) ∧
      CLS + 1 + (1 + nb) * S.sr2h2qpCls.length ≤ RD ∧ nb = 1 := by
  obtain ⟨EDG, CLS, nb, e0, e1, e2, hE, hnb1⟩ := sr2h2qc_loc_now hD
  have m0 := sr2h2qdl_mem (a := RC) hD fun μ'' hag _ => by
    obtain ⟨EDG', -, -, e0', -, -⟩ := hD μ'' hag
    rw [e0']; positivity
  have m1 := sr2h2qdl_mem (a := RC + 1) hD fun μ'' hag _ => by
    obtain ⟨-, CLS', -, -, e1', -⟩ := hD μ'' hag
    rw [e1']; positivity
  have m2 := sr2h2qdl_mem (a := RC + 2) hD fun μ'' hag _ => by
    obtain ⟨-, -, nb', -, -, e2', -⟩ := hD μ'' hag
    rw [e2']; positivity
  have hT : ∀ μ'' : ℕ → ℤ, (∀ b, RC ≤ b → b < RD → μ'' b = μ b) →
      Sr2lcEdgesAt μ'' EDG CLS nb (rootInstOfListInst E.x E.w) S.sub S.Fr.F S.dat.lab.etup
        S.sr2h2qpCls := by
    intro μ'' hag
    obtain ⟨EDG', CLS', nb', e0', e1', e2', hE', -⟩ := hD μ'' hag
    have a0 : (EDG' : ℤ) = EDG := by rw [← e0', ← e0, hag _ m0.1 m0.2]
    have a1 : (CLS' : ℤ) = CLS := by rw [← e1', ← e1, hag _ m1.1 m1.2]
    have a2 : (nb' : ℤ) = nb := by rw [← e2', ← e2, hag _ m2.1 m2.2]
    have a0' : EDG' = EDG := by exact_mod_cast a0
    have a1' : CLS' = CLS := by exact_mod_cast a1
    have a2' : nb' = nb := by exact_mod_cast a2
    subst a0' a1' a2'
    exact hE'
  have hE0 := hE
  obtain ⟨lst, -, -, hcnt, -⟩ := hE0
  have mE := sr2h2qdl_mem (a := EDG) hD fun μ'' hag _ => by
    obtain ⟨lst'', -, -, hc'', -⟩ := hT μ'' hag
    rw [hc'']; positivity
  have mC := sr2h2qdl_mem (a := CLS) hD fun μ'' hag _ => by
    obtain ⟨lst'', -, -, hc'', -, hC'', -⟩ := hT μ'' hag
    rw [hC'']; positivity
  refine ⟨EDG, CLS, nb, e0, e1, e2, m2.2, hE, fun k hk => ?_, ?_, hnb1⟩
  · have hk' : lst.length = k := by rw [hcnt] at hk; exact_mod_cast hk
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · omega
    · have mR := sr2h2qdl_mem (a := EDG + 1 + 5 * (k - 1) + 4) hD fun μ'' hag _ => by
        obtain ⟨lst'', -, -, hc'', hrec'', -⟩ := hT μ'' hag
        have hl : lst''.length = k := by
          have h1 : μ'' EDG = μ EDG := hag _ mE.1 mE.2
          rw [hc'', hcnt] at h1
          have : (lst''.length : ℤ) = lst.length := h1
          omega
        rw [(hrec'' (k - 1) (by omega)).2.2.2.2]; positivity
      omega
  · by_cases hn0 : S.sr2h2qpCls.length = 0
    · rw [hn0]; omega
    · have hτ : S.sr2h2qpCls.length - 1 < S.sr2h2qpCls.length := by omega
      have hl : (S.sr2h2qpCls[S.sr2h2qpCls.length - 1]).2.length = 1 := by
        simp only [Sr2hpySel.sr2h2qpCls, List.getElem_map, List.getElem_range]
        exact sr2h2qpm_sig_len S _
      have hE1 := hE
      obtain ⟨-, -, -, -, -, -, hCt⟩ := hE1
      have hnb : nb = 1 := by
        exact ((hCt _ hτ).2.1).symm.trans hl
      subst hnb
      have mR := sr2h2qdl_mem (a := CLS + 1 + (1 + 1) * (S.sr2h2qpCls.length - 1) + 1 + 0) hD
        fun μ'' hag _ => by
          obtain ⟨-, -, -, -, -, -, hCt''⟩ := hT μ'' hag
          have h2 := (hCt'' _ hτ).2.1
          have hh := (hCt'' _ hτ).2.2 0 (by rw [h2]; exact Nat.zero_lt_one)
          rw [hh]
          exact Int.natCast_nonneg _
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
# Hub planner stage E, pre-stage RAM side: the code (`ModSr2Hub2PlanQCoreEGPreP1`)

Prefix `sr2h2qp`. The pre-stage procedure at `o` (args `[TC, nPools, POOL_IN, BASE, RA, RB, RC, RD]`)
and the 35 helper procedures at `o+1 ..`. Registers of the body:
`8 n, 9 q, 10 w+1, 11 CTX, 12 HB, 13 n*n*q, 14 CTX2, 15 E, 16 FRM, 17 PCL, 18 V, 19 EA, 20 DSC,
21 RED, 22 QUOT, 23 HEAD, 24 NXT, 25 FIN, 26 w, 27+j the context word j`, `60` call result.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The register setup: layout addresses and the 21 context words in registers `27 ..`. -/
def sr2h2qpSetup : Stmt :=
  .set 27 (M (v 6)) ;; .set 8 (M (v 0 +' k 7)) ;; .set 9 (M (v 0 +' k 8)) ;; .set 10 (M (v 0 +' k 9)) ;;
  .set 11 (v 7 +' k 7) ;; .set 12 (v 11 +' k 21) ;; .set 13 (v 8 *' v 8 *' v 9) ;;
  .set 14 (v 12 +' v 13 *' v 10) ;; .set 15 (M (v 27)) ;; .set 16 (M (v 5)) ;;
  .set 17 (M (v 16 +' k 10)) ;; .set 18 (M (v 16 +' k 9)) ;; .set 19 (v 14 +' k 21) ;;
  .set 20 (v 19 +' k 6 *' v 15 +' k 6) ;; .set 21 (v 20 +' k 2 *' v 15 +' k 1) ;;
  .set 22 (v 21 +' k 3 *' v 10 *' v 9) ;; .set 23 (v 22 +' k 3 *' v 9) ;;
  .set 24 (v 23 +' v 18) ;; .set 25 (v 24 +' v 15) ;; .set 26 (v 10 -' k 1) ;;
  .set 28 (M (v 6 +' k 1)) ;; .set 29 (M (v 6 +' k 2)) ;;
  .set 30 (v 8) ;; .set 31 (v 26) ;; .set 32 (v 12) ;;
  .set 33 (v 17) ;; .set 34 (v 9) ;; .set 35 (v 21) ;;
  .set 36 (k 0) ;; .set 37 (k 0) ;; .set 38 (k 0) ;;
  .set 39 (M (v 0 +' k 16)) ;; .set 40 (M (v 3 +' k 6)) ;; .set 41 (v 13) ;;
  .set 42 (M (v 3 +' k 5)) ;; .set 43 (v 20) ;; .set 44 (k 0) ;;
  .set 45 (k 0) ;; .set 46 (k 0) ;; .set 47 (k 0)

/-- The stores of the first `m` context words to `CTX` and `CTX2` (left-nested). -/
def sr2h2qpStores : ℕ → Stmt
  | 0 => .skip
  | m + 1 => (sr2h2qpStores m ;; .store (v 11 +' k m) (v (27 + m))) ;;
      .store (v 14 +' k m) (v (27 + m))

/-- The header at `RD` and the return value. -/
def sr2h2qpHeader : Stmt :=
  .store (v 7) (v 25 +' v 9) ;; .store (v 7 +' k 1) (v 18) ;; .store (v 7 +' k 2) (v 9) ;;
  .store (v 7 +' k 3) (v 23) ;; .store (v 7 +' k 4) (v 24) ;; .store (v 7 +' k 5) (v 19) ;;
  .store (v 7 +' k 6) (M (v 0 +' k 17)) ;; .set 0 (v 25)

/-- The body: setup, stores, the histogram fold (`iFA`), the RAM stage (`iS`), the header. -/
def sr2h2qpBody (iFA iS : ℕ) : Stmt :=
  sr2h2qpSetup ;; sr2h2qpStores 21 ;;
  .call iFA [v 8 *' v 8, v 9, v 26, M (v 0 +' k 24), v 12] 60 ;;
  .call iS [v 15, v 11, v 14, v 14 +' k 21, v 25, v 19, v 20, v 23, v 24, v 21, v 26, v 22, v 18,
    v 9] 60 ;;
  sr2h2qpHeader

/-- Procedure indices of the pre-stage code at `o`. -/
def sr2h2qpIdx (o : ℕ) : Sr2h2qerSIdx where
  xD := ⟨o + 3, o + 4, o + 5, o + 6, o + 7, o + 8, o + 9, o + 10, o + 11, o + 12⟩
  xR := ⟨o + 14, o + 15, o + 16, o + 17, o + 18, o + 19, o + 20, o + 21, o + 22, o + 23, o + 24,
    o + 25, o + 26, o + 27, o + 28, o + 29, o + 10, o + 11, o + 12⟩
  pD := o + 2
  pRec := o + 13
  iRed := o + 30
  iDM := o + 31
  iFill := o + 32
  iBk := o + 33

/-- The pre-stage code at `o`. -/
def sr2h2qpCode (o : ℕ) : List Stmt :=
  [sr2h2qpBody (o + 34) (o + 1), sr2h2qerSBody (sr2h2qpIdx o),
   sr2h2qerDBody (sr2h2qpIdx o).xD,
   sr2h2qerFillBody (o + 6) 1, sr2h2qerFillBody (o + 7) 1, sr2h2qerFillBody (o + 8) 1,
   sr2lnkrexBody 5 2 (o + 10) (o + 11) (o + 12) (sr2h2qerCWF 0),
   sr2lnkrexBody 5 2 (o + 10) (o + 11) (o + 12) (sr2h2qerCWF 1),
   sr2lnkrexBody 5 2 (o + 10) (o + 11) (o + 12) (sr2h2qerCWF 2),
   sr2h2qerSumBody, srDivNatBody, paPow2Body, srLog2Body,
   sr2h2qerRecBody (sr2h2qpIdx o).xR,
   sr2h2qerFillBody (o + 22) 6, sr2h2qerFillBody (o + 23) 6, sr2h2qerFillBody (o + 24) 6,
   sr2h2qerFillBody (o + 25) 6, sr2h2qerFillBody (o + 26) 6, sr2h2qerFillBody (o + 27) 6,
   sr2h2qerFillBody (o + 28) 2, sr2h2qerFillBody (o + 29) 2,
   sr2lnkrexBody 5 2 (o + 10) (o + 11) (o + 12) sr2h2qerRaE,
   sr2lnkrexBody 5 2 (o + 10) (o + 11) (o + 12) sr2h2qerRbE,
   sr2lnkrexBody 5 2 (o + 10) (o + 11) (o + 12) sr2h2qerQloE,
   sr2lnkrexBody 5 2 (o + 10) (o + 11) (o + 12) sr2h2qerQhiE,
   sr2lnkrexBody 5 2 (o + 10) (o + 11) (o + 12) sr2h2qerHBrF,
   sr2lnkrexBody 5 2 (o + 10) (o + 11) (o + 12) sr2h2qerWtE,
   sr2lnkrexBody 5 2 (o + 10) (o + 11) (o + 12) sr2h2qerOmF,
   sr2lnkrexBody 5 2 (o + 10) (o + 11) (o + 12) sr2h2qerRedF,
   sr2lcpRedBody (o + 31), srDivModTabBody, sr2lcpFillBody, sr2h2qerBkBody,
   sr2h2qerFABody (o + 35), srFoldHistModBody]

theorem sr2h2qpCode_length (o : ℕ) : (sr2h2qpCode o).length = 36 := rfl

theorem sr2h2qp_body {Prog : Program} {o : ℕ} (h : sr2hbAt Prog o (sr2h2qpCode o)) :
    Prog[o]? = some (sr2h2qpBody (o + 34) (o + 1)) := by
  simpa [sr2h2qpCode] using h 0 (by simp [sr2h2qpCode])

set_option maxHeartbeats 2000000 in
theorem sr2h2qp_pg {Prog : Program} {o : ℕ} (h : sr2hbAt Prog o (sr2h2qpCode o)) :
    Prog[o + 1]? = some (sr2h2qerSBody (sr2h2qpIdx o)) ∧ Sr2h2qerSPg Prog (sr2h2qpIdx o) := by
  have g : ∀ k (hk : k < 36), Prog[o + k]? = some ((sr2h2qpCode o)[k]'(by
      rw [sr2h2qpCode_length]; exact hk)) := fun k hk => h k (by rw [sr2h2qpCode_length]; exact hk)
  refine ⟨by simpa [sr2h2qpCode] using g 1 (by norm_num), ?_⟩
  unfold Sr2h2qerSPg Sr2h2qerDPg Sr2h2qerPg
  and_intros
  all_goals first
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 2 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 3 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 4 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 5 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 6 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 7 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 8 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 9 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 10 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 11 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 12 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 13 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 14 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 15 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 16 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 17 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 18 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 19 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 20 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 21 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 22 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 23 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 24 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 25 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 26 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 27 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 28 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 29 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 30 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 31 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 32 (by norm_num)
    | simpa [sr2h2qpIdx, sr2h2qpCode] using g 33 (by norm_num)

theorem sr2h2qp_fa {Prog : Program} {o : ℕ} (h : sr2hbAt Prog o (sr2h2qpCode o)) :
    Prog[o + 34]? = some (sr2h2qerFABody (o + 35)) ∧ Prog[o + 35]? = some srFoldHistModBody :=
  ⟨by simpa [sr2h2qpCode] using h 34 (by simp [sr2h2qpCode]),
   by simpa [sr2h2qpCode] using h 35 (by simp [sr2h2qpCode])⟩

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
# Hub planner stage E, pre-stage RAM side: the setup block (`ModSr2Hub2PlanQCoreEGPreP2`)

Prefix `sr2h2qp`. `sr2h2qp_setup`: the registers of `sr2h2qpSetup`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The 21 context words. -/
def sr2h2qpWords (EDG CLS nb n w HB PCL q RED LOFF SUB nnq nP DSC : ℕ) : List ℤ :=
  [(EDG : ℤ), CLS, nb, n, w, HB, PCL, q, RED, 0, 0, 0, LOFF, SUB, nnq, nP, DSC, 0, 0, 0, 0]

/-- The registers after the setup (arguments, then registers `8 ..`). -/
def sr2h2qpRegs (TC nPools POOL_IN BASE RA RB RC RD : ℕ) (n q w CTX HB nnq CTX2 E FRM PCL V EA DSC
    RED QUOT HEAD NXT FIN EDG CLS nb LOFF SUB nP : ℕ) : List ℤ :=
  [(TC : ℤ), nPools, POOL_IN, BASE, RA, RB, RC, RD, n, q, ((w + 1 : ℕ) : ℤ), CTX, HB, nnq, CTX2,
    E, FRM, PCL, V, EA, DSC, RED, QUOT, HEAD, NXT, FIN, w] ++
    sr2h2qpWords EDG CLS nb n w HB PCL q RED LOFF SUB nnq nP DSC

set_option maxHeartbeats 4000000 in
theorem sr2h2qp_setup {lim : Limits} {P : Program} {d : ℕ} (hS : Std lim)
    {TC nPools POOL_IN BASE RA RB RC RD : ℕ} {μ : ℕ → ℤ}
    {n q w CTX HB nnq CTX2 E FRM PCL V EA DSC RED QUOT HEAD NXT FIN EDG CLS nb LOFF SUB nP : ℕ}
    (hn : μ (TC + 7) = n) (hq : μ (TC + 8) = q) (hw : μ (TC + 9) = ((w + 1 : ℕ) : ℤ))
    (hEDG : μ RC = EDG) (hCLS : μ (RC + 1) = CLS) (hnb : μ (RC + 2) = nb) (hE : μ EDG = E)
    (hFRM : μ RB = FRM) (hPCL : μ (FRM + 10) = PCL) (hV : μ (FRM + 9) = V)
    (hLOFF : μ (TC + 16) = LOFF) (hSUB : μ (BASE + 6) = SUB) (hnP : μ (BASE + 5) = nP)
    (aTC : TC + 16 < lim.space) (aRC : RC + 2 < lim.space) (aEDG : EDG < lim.space)
    (aRB : RB < lim.space) (aFRM : FRM + 10 < lim.space) (aBASE : BASE + 6 < lim.space)
    (hCTX : CTX = RD + 7) (hHB : HB = CTX + 21) (hnnq : nnq = n * n * q)
    (hCTX2 : CTX2 = HB + nnq * (w + 1)) (hEA : EA = CTX2 + 21) (hDSC : DSC = EA + 6 * E + 6)
    (hRED : RED = DSC + 2 * E + 1) (hQUOT : QUOT = RED + 3 * (w + 1) * q)
    (hHEAD : HEAD = QUOT + 3 * q) (hNXT : NXT = HEAD + V) (hFIN : FIN = NXT + E)
    (hsp : FIN + 21 ≤ lim.space) (hnn : n * n ≤ nnq) (hwp : 1 ≤ w + 1) (hwb : 3 * (w + 1) ≤ lim.space) :
    Ends lim P d sr2h2qpSetup
      ⟨frame [(TC : ℤ), nPools, POOL_IN, BASE, RA, RB, RC, RD], μ⟩ 2000
      fun σ => σ = ⟨frame (sr2h2qpRegs TC nPools POOL_IN BASE RA RB RC RD n q w CTX HB nnq CTX2 E
        FRM PCL V EA DSC RED QUOT HEAD NXT FIN EDG CLS nb LOFF SUB nP), μ⟩ := by
  have hz : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hS.space_le
  have hn' : μ ((TC : ℤ) + 7).toNat = (n : ℤ) := by
    rw [show ((TC : ℤ) + 7).toNat = TC + 7 by omega]; exact hn
  have hq' : μ ((TC : ℤ) + 8).toNat = (q : ℤ) := by
    rw [show ((TC : ℤ) + 8).toNat = TC + 8 by omega]; exact hq
  have hw' : μ ((TC : ℤ) + 9).toNat = ((w + 1 : ℕ) : ℤ) := by
    rw [show ((TC : ℤ) + 9).toNat = TC + 9 by omega]; exact hw
  have hCLS' : μ ((RC : ℤ) + 1).toNat = (CLS : ℤ) := by
    rw [show ((RC : ℤ) + 1).toNat = RC + 1 by omega]; exact hCLS
  have hnb' : μ ((RC : ℤ) + 2).toNat = (nb : ℤ) := by
    rw [show ((RC : ℤ) + 2).toNat = RC + 2 by omega]; exact hnb
  have hPCL' : μ ((FRM : ℤ) + 10).toNat = (PCL : ℤ) := by
    rw [show ((FRM : ℤ) + 10).toNat = FRM + 10 by omega]; exact hPCL
  have hV' : μ ((FRM : ℤ) + 9).toNat = (V : ℤ) := by
    rw [show ((FRM : ℤ) + 9).toNat = FRM + 9 by omega]; exact hV
  have hLOFF' : μ ((TC : ℤ) + 16).toNat = (LOFF : ℤ) := by
    rw [show ((TC : ℤ) + 16).toNat = TC + 16 by omega]; exact hLOFF
  have hSUB' : μ ((BASE : ℤ) + 6).toNat = (SUB : ℤ) := by
    rw [show ((BASE : ℤ) + 6).toNat = BASE + 6 by omega]; exact hSUB
  have hnP' : μ ((BASE : ℤ) + 5).toNat = (nP : ℤ) := by
    rw [show ((BASE : ℤ) + 5).toNat = BASE + 5 by omega]; exact hnP
  have P1 : (nnq : ℤ) = (n : ℤ) * n * q := by rw [hnnq]; push_cast; ring
  have P2 : (CTX2 : ℤ) = HB + (nnq : ℤ) * ((w : ℤ) + 1) := by rw [hCTX2]; push_cast; ring
  have P3 : (QUOT : ℤ) = RED + 3 * ((w : ℤ) + 1) * q := by rw [hQUOT]; push_cast; ring
  have P4 : (n : ℤ) * n ≤ nnq := by exact_mod_cast hnn
  have P5 : 0 ≤ (n : ℤ) * n := by positivity
  have P6 : 0 ≤ (nnq : ℤ) * ((w : ℤ) + 1) := by positivity
  have P8 : (nnq : ℤ) ≤ (nnq : ℤ) * ((w : ℤ) + 1) := by
    have : (1 : ℤ) ≤ (w : ℤ) + 1 := by omega
    nlinarith [(by positivity : (0 : ℤ) ≤ nnq)]
  have P7 : 0 ≤ 3 * ((w : ℤ) + 1) * q := by positivity
  unfold sr2h2qpSetup
  light_set (EDG : ℤ) using hEDG
  light_set (n : ℤ) using hn'
  light_set (q : ℤ) using hq'
  light_set ((w + 1 : ℕ) : ℤ) using hw'
  light_set (CTX : ℤ)
  light_set (HB : ℤ)
  light_set (nnq : ℤ)
  light_set (CTX2 : ℤ)
  light_set (E : ℤ) using hE
  light_set (FRM : ℤ) using hFRM
  light_set (PCL : ℤ) using hPCL'
  light_set (V : ℤ) using hV'
  light_set (EA : ℤ)
  light_set (DSC : ℤ)
  light_set (RED : ℤ)
  light_set (QUOT : ℤ)
  light_set (HEAD : ℤ)
  light_set (NXT : ℤ)
  light_set (FIN : ℤ)
  light_set (w : ℤ)
  light_set (CLS : ℤ) using hCLS'
  light_set (nb : ℤ) using hnb'
  light_set (n : ℤ)
  light_set (w : ℤ)
  light_set (HB : ℤ)
  light_set (PCL : ℤ)
  light_set (q : ℤ)
  light_set (RED : ℤ)
  light_set (0 : ℤ)
  light_set (0 : ℤ)
  light_set (0 : ℤ)
  light_set (LOFF : ℤ) using hLOFF'
  light_set (SUB : ℤ) using hSUB'
  light_set (nnq : ℤ)
  light_set (nP : ℤ) using hnP'
  light_set (DSC : ℤ)
  light_set (0 : ℤ)
  light_set (0 : ℤ)
  light_set (0 : ℤ)
  light_set (0 : ℤ)
  simp only [sr2h2qpRegs, sr2h2qpWords]
  rfl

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
# Hub planner stage E, pre-stage RAM side: the context stores (`ModSr2Hub2PlanQCoreEGPreP3`)

Prefix `sr2h2qp`. `sr2h2qpWr`: the memory after the first `m` word stores of `sr2h2qpStores`
(each word to `C1 + j` and `C2 + j`); `sr2h2qp_stores_runs`: the block runs safely to it.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The memory after the first `m` word stores. -/
def sr2h2qpWr (μ : ℕ → ℤ) (C1 C2 : ℕ) (x : ℕ → ℤ) : ℕ → (ℕ → ℤ)
  | 0 => μ
  | m + 1 => Function.update (Function.update (sr2h2qpWr μ C1 C2 x m) (C1 + m) (x m)) (C2 + m) (x m)

theorem sr2h2qp_stores_after {σ : State} {C1 C2 : ℕ} {x : ℕ → ℤ}
    (h11 : σ.loc 11 = C1) (h14 : σ.loc 14 = C2) (hx : ∀ j < 21, σ.loc (27 + j) = x j) :
    ∀ m ≤ 21, (sr2h2qpStores m).after σ = ⟨σ.loc, sr2h2qpWr σ.mem C1 C2 x m⟩ := by
  intro m
  induction m with
  | zero => intro _; simp [sr2h2qpStores, sr2h2qpWr]
  | succ m ih =>
    intro hm
    have := ih (by omega)
    simp only [sr2h2qpStores, Stmt.after, this, Expr.val, h11, h14, hx m (by omega),
      Op.eval, sr2h2qpWr]
    simp only [show ((C1 : ℤ) + (m : ℤ)).toNat = C1 + m by omega,
      show ((C2 : ℤ) + (m : ℤ)).toNat = C2 + m by omega]

theorem sr2h2qp_stores_safe {lim : Limits} (hS : Std lim) {σ : State} {C1 C2 : ℕ} {x : ℕ → ℤ}
    (h11 : σ.loc 11 = C1) (h14 : σ.loc 14 = C2) (hx : ∀ j < 21, σ.loc (27 + j) = x j)
    (a1 : C1 + 21 ≤ lim.space) (a2 : C2 + 21 ≤ lim.space) :
    ∀ m ≤ 21, (sr2h2qpStores m).BlockSafe lim σ := by
  intro m
  induction m with
  | zero => intro _; simp [sr2h2qpStores]
  | succ m ih =>
    intro hm
    have hA := sr2h2qp_stores_after h11 h14 hx m (by omega)
    have hw := hS.space_le
    have hc := hS.const_le
    simp only [sr2h2qpStores, Stmt.BlockSafe, Stmt.after, hA, Expr.Safe, Expr.val, h11, h14,
      Op.eval, Limits.Addr]
    have h1 : (C1 : ℤ) + m ≤ lim.space := by omega
    have h2 : (C2 : ℤ) + m ≤ lim.space := by omega
    refine ⟨⟨ih (by omega), ⟨trivial, ?_, ?_⟩, trivial, ?_, ?_⟩, ⟨trivial, ?_, ?_⟩, trivial, ?_, ?_⟩ <;>
      first | omega | (rw [abs_le]; constructor <;> omega)

theorem sr2h2qp_wr_c1 {μ : ℕ → ℤ} {C1 C2 : ℕ} {x : ℕ → ℤ} (hC : C1 + 21 ≤ C2) :
    ∀ m ≤ 21, ∀ j < m, sr2h2qpWr μ C1 C2 x m (C1 + j) = x j := by
  intro m
  induction m with
  | zero => intro _ j hj; omega
  | succ m ih =>
    intro hm j hj
    simp only [sr2h2qpWr]
    rw [Function.update_of_ne (by omega), Function.update_apply]
    by_cases h : j = m
    · subst h; simp
    · rw [if_neg (by omega)]; exact ih (by omega) j (by omega)

theorem sr2h2qp_wr_c2 {μ : ℕ → ℤ} {C1 C2 : ℕ} {x : ℕ → ℤ} (hC : C1 + 21 ≤ C2) :
    ∀ m ≤ 21, ∀ j < m, sr2h2qpWr μ C1 C2 x m (C2 + j) = x j := by
  intro m
  induction m with
  | zero => intro _ j hj; omega
  | succ m ih =>
    intro hm j hj
    simp only [sr2h2qpWr]
    rw [Function.update_apply]
    by_cases h : j = m
    · subst h; simp
    · rw [if_neg (by omega), Function.update_of_ne (by omega)]; exact ih (by omega) j (by omega)

theorem sr2h2qp_wr_out {μ : ℕ → ℤ} {C1 C2 : ℕ} {x : ℕ → ℤ} (hC : C1 + 21 ≤ C2) :
    ∀ m ≤ 21, ∀ a, (a < C1 ∨ (C1 + 21 ≤ a ∧ a < C2) ∨ C2 + 21 ≤ a) →
      sr2h2qpWr μ C1 C2 x m a = μ a := by
  intro m
  induction m with
  | zero => intro _ a _; rfl
  | succ m ih =>
    intro hm a ha
    simp only [sr2h2qpWr]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact ih (by omega) a ha

theorem sr2h2qp_stores_runs {lim : Limits} (hS : Std lim) {σ : State} {C1 C2 : ℕ} {x : ℕ → ℤ}
    (h11 : σ.loc 11 = C1) (h14 : σ.loc 14 = C2) (hx : ∀ j < 21, σ.loc (27 + j) = x j)
    (a1 : C1 + 21 ≤ lim.space) (a2 : C2 + 21 ≤ lim.space) :
    (sr2h2qpStores 21).Runs lim σ (fun σ' => σ' = ⟨σ.loc, sr2h2qpWr σ.mem C1 C2 x 21⟩) :=
  ⟨sr2h2qp_stores_safe hS h11 h14 hx a1 a2 21 le_rfl, sr2h2qp_stores_after h11 h14 hx 21 le_rfl⟩

theorem sr2h2qp_header_runs {lim : Limits} (hS : Std lim) {σ : State} {TC RD FIN q V HEAD NXT EA : ℕ}
    {LV : ℤ}
    (h0 : σ.loc 0 = TC) (h7 : σ.loc 7 = RD) (h25 : σ.loc 25 = FIN) (h9 : σ.loc 9 = q)
    (h18 : σ.loc 18 = V) (h23 : σ.loc 23 = HEAD) (h24 : σ.loc 24 = NXT) (h19 : σ.loc 19 = EA)
    (hLV : σ.mem (TC + 17) = LV) (aTC : TC + 18 ≤ RD) (aRD : RD + 7 ≤ lim.space)
    (hF : FIN + q ≤ lim.space) :
    sr2h2qpHeader.Runs lim σ fun σ' => σ'.loc = Function.update σ.loc 0 (FIN : ℤ) ∧
      σ'.mem RD = ((FIN + q : ℕ) : ℤ) ∧ σ'.mem (RD + 1) = V ∧ σ'.mem (RD + 2) = q ∧
      σ'.mem (RD + 3) = HEAD ∧ σ'.mem (RD + 4) = NXT ∧ σ'.mem (RD + 5) = EA ∧
      σ'.mem (RD + 6) = LV ∧ ∀ a, (a < RD ∨ RD + 7 ≤ a) → σ'.mem a = σ.mem a := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hLV' : σ.mem ((TC : ℤ) + 17).toNat = LV := by
    rw [show ((TC : ℤ) + 17).toNat = TC + 17 by omega]; exact hLV
  unfold sr2h2qpHeader
  constructor
  · simp only [Stmt.BlockSafe, Stmt.after, Expr.Safe, Expr.val, Op.eval, Limits.Addr, h0, h7, h25,
      h9, h18, h23, h24, h19, hLV']
    simp only [abs_le, true_and, and_true, Nat.cast_one, Nat.cast_ofNat]
    omega
  · have tn : ∀ j : ℕ, ((RD : ℤ) + (j : ℤ)).toNat = RD + j := fun j => by omega
    have tn' : ((TC : ℤ) + ((17 : ℕ) : ℤ)).toNat = TC + 17 := by omega
    simp only [Stmt.after, Expr.val, Op.eval, h0, h7, h25, h9, h18, h23, h24, h19, tn, tn', hLV,
      Int.toNat_natCast]
    simp only [Function.update_apply, true_and]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩
    all_goals first | (simp; done) | (simp [hLV, show TC + 17 ≠ RD by omega, show TC + 17 ≠ RD + 1 by omega, show TC + 17 ≠ RD + 2 by omega, show TC + 17 ≠ RD + 3 by omega, show TC + 17 ≠ RD + 4 by omega, show TC + 17 ≠ RD + 5 by omega]; done) | skip
    obtain ⟨n0, n1, n2, n3, n4, n5, n6⟩ : a ≠ RD ∧ a ≠ RD + 1 ∧ a ≠ RD + 2 ∧ a ≠ RD + 3 ∧
        a ≠ RD + 4 ∧ a ≠ RD + 5 ∧ a ≠ RD + 6 := by omega
    simp [n0, n1, n2, n3, n4, n5, n6]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner stage E, pre-stage RAM side: the histogram fold call (`ModSr2Hub2PlanQCoreEGPreP4`)

Prefix `sr2h2qp`. `sr2h2qp_fa_meets`: the all-orders fold as a `Meets`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qp_fa_meets {lim : Limits} {P : Program} {d iF iFA : ℕ} {numR numI numJ w : ℕ}
    (inst : SrListInst numR numI numJ w) (eyMask : Fin numI → Fin numJ → Bool)
    {H_FULL HB : ℕ} {μ : ℕ → ℤ} (hFA : P[iFA]? = some (sr2h2qerFABody iF))
    (hP : P[iF]? = some srFoldHistModBody)
    (hFull : ∀ (v : Fin numR) (j : Fin numJ) (δ : ZMod (2 ^ w)),
      μ (H_FULL + (v.val * numJ + j.val) * 2 ^ w + δ.val) = (srDemHist inst eyMask w v j δ : ℤ))
    (hsp_full : H_FULL + (numR * numJ) * 2 ^ w ≤ lim.space)
    (hsp : HB + (w + 1) * (numR * numJ * 2 ^ w) ≤ lim.space)
    (hspw : (lim.space : ℤ) ≤ lim.word) (hcap_w : (inst.capA : ℤ) ≤ lim.word)
    (hQw : ((2 * 2 ^ w : ℕ) : ℤ) ≤ lim.word) (hww : ((w + 1 : ℕ) : ℤ) ≤ lim.word)
    (hdisj : H_FULL + (numR * numJ) * 2 ^ w ≤ HB ∨
      HB + (w + 1) * (numR * numJ * 2 ^ w) ≤ H_FULL)
    (hd : d + 1 < lim.depth) :
    Meets lim P iFA d [((numR * numJ : ℕ) : ℤ), ((2 ^ w : ℕ) : ℤ), (w : ℤ), (H_FULL : ℤ), (HB : ℤ)]
      μ (sr2h2qerFATime (numR * numJ) (2 ^ w) w) fun _ μ' =>
        (∀ r ≤ w, Sr2h2qerFolded inst eyMask HB μ' r) ∧
        ∀ a, (a < HB ∨ HB + (w + 1) * (numR * numJ * 2 ^ w) ≤ a) → μ' a = μ a :=
  Meets.of_body hFA (sr2h2qerFA_ends inst eyMask hP hFull hsp_full hsp hspw hcap_w hQw hww hdisj hd)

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
# Hub planner stage E, pre-stage RAM side: the body (`ModSr2Hub2PlanQCoreEGPreP5`)

Prefix `sr2h2qp`. `sr2h2qp_body_meets`: the body (setup, context stores, histogram fold, RAM stage
call `hmid`, header) as a `Meets`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The layout numbers and the memory reads of the pre-stage body. -/
structure Sr2h2qpLay (lim : Limits) (TC BASE RB RC RD : ℕ) (μ : ℕ → ℤ) where
  n : ℕ
  q : ℕ
  w : ℕ
  CTX : ℕ
  HB : ℕ
  nnq : ℕ
  CTX2 : ℕ
  E : ℕ
  FRM : ℕ
  PCL : ℕ
  V : ℕ
  EA : ℕ
  DSC : ℕ
  RED : ℕ
  QUOT : ℕ
  HEAD : ℕ
  NXT : ℕ
  FIN : ℕ
  EDG : ℕ
  CLS : ℕ
  nb : ℕ
  LOFF : ℕ
  SUB : ℕ
  nP : ℕ
  H_FULL : ℕ
  LV : ℤ
  hn : μ (TC + 7) = n
  hq : μ (TC + 8) = q
  hw : μ (TC + 9) = ((w + 1 : ℕ) : ℤ)
  hEDG : μ RC = EDG
  hCLS : μ (RC + 1) = CLS
  hnb : μ (RC + 2) = nb
  hE : μ EDG = E
  hFRM : μ RB = FRM
  hPCL : μ (FRM + 10) = PCL
  hV : μ (FRM + 9) = V
  hLOFF : μ (TC + 16) = LOFF
  hSUB : μ (BASE + 6) = SUB
  hnP : μ (BASE + 5) = nP
  hHF : μ (TC + 24) = H_FULL
  hLV : μ (TC + 17) = LV
  aTC : TC + 25 ≤ RD
  aRC : RC + 2 < lim.space
  aEDG : EDG < lim.space
  aRB : RB < lim.space
  aFRM : FRM + 10 < lim.space
  aBASE : BASE + 6 < lim.space
  hCTX : CTX = RD + 7
  hHB : HB = CTX + 21
  hnnq : nnq = n * n * q
  hCTX2 : CTX2 = HB + nnq * (w + 1)
  hEA : EA = CTX2 + 21
  hDSC : DSC = EA + 6 * E + 6
  hRED : RED = DSC + 2 * E + 1
  hQUOT : QUOT = RED + 3 * (w + 1) * q
  hHEAD : HEAD = QUOT + 3 * q
  hNXT : NXT = HEAD + V
  hFIN : FIN = NXT + E
  hsp : FIN + 21 ≤ lim.space
  hsp2 : FIN + q + V ≤ lim.space
  hnn : n * n ≤ nnq
  hwb : 3 * (w + 1) ≤ lim.space

namespace Sr2h2qpLay

variable {lim : Limits} {TC BASE RB RC RD : ℕ} {μ : ℕ → ℤ} (L : Sr2h2qpLay lim TC BASE RB RC RD μ)

/-- The 21 context words. -/
def words : List ℤ :=
  sr2h2qpWords L.EDG L.CLS L.nb L.n L.w L.HB L.PCL L.q L.RED L.LOFF L.SUB L.nnq L.nP L.DSC

/-- The memory after the context stores and the fold: the facts the RAM stage needs. -/
def Pre2 {numI : ℕ} (inst : SrListInst L.n numI L.n L.w) (eyMask : Fin numI → Fin L.n → Bool)
    (μ2 : ℕ → ℤ) : Prop :=
  (∀ k < 21, μ2 (L.CTX + k) = L.words.getD k 0 ∧ μ2 (L.CTX2 + k) = L.words.getD k 0) ∧
  (∀ a, (a < L.CTX ∨ (L.CTX + 21 ≤ a ∧ a < L.HB) ∨ L.CTX2 + 21 ≤ a) → μ2 a = μ a) ∧
  ∀ r ≤ L.w, Sr2h2qerFolded inst eyMask L.HB μ2 r

/-- The header written at `RD`. -/
def Hdr (μ3 μ' : ℕ → ℤ) : Prop :=
  μ' RD = ((L.FIN + L.q : ℕ) : ℤ) ∧ μ' (RD + 1) = L.V ∧ μ' (RD + 2) = L.q ∧
  μ' (RD + 3) = L.HEAD ∧ μ' (RD + 4) = L.NXT ∧ μ' (RD + 5) = L.EA ∧ μ' (RD + 6) = L.LV ∧
  ∀ a, (a < RD ∨ RD + 7 ≤ a) → μ' a = μ3 a

end Sr2h2qpLay


theorem sr2h2qp_hist_lt {n w : ℕ} (v j : Fin n) (δ : ZMod (2 ^ w)) :
    (v.val * n + j.val) * 2 ^ w + δ.val < n * n * 2 ^ w := by
  have h1 : v.val * n + j.val + 1 ≤ n * n := by nlinarith [v.2, j.2]
  have h2 : δ.val < 2 ^ w := by
    have := ZMod.val_lt δ
    exact this
  have h3 := Nat.mul_le_mul_right (2 ^ w) h1
  nlinarith

set_option maxHeartbeats 8000000 in
theorem sr2h2qp_body_meets {lim : Limits} {P : Program} {d iFA iF iS o : ℕ}
    {TC nPools POOL_IN BASE RA RB RC RD : ℕ} {μ : ℕ → ℤ}
    (L : Sr2h2qpLay lim TC BASE RB RC RD μ) (hS : Std lim)
    (hp : P[o]? = some (sr2h2qpBody iFA iS)) (hFA : P[iFA]? = some (sr2h2qerFABody iF))
    (hF : P[iF]? = some srFoldHistModBody) {numI : ℕ} (inst : SrListInst L.n numI L.n L.w)
    (eyMask : Fin numI → Fin L.n → Bool) (hq2 : L.q = 2 ^ L.w)
    (hFull : ∀ (v : Fin L.n) (j : Fin L.n) (δ : ZMod (2 ^ L.w)),
      μ (L.H_FULL + (v.val * L.n + j.val) * 2 ^ L.w + δ.val) =
        (srDemHist inst eyMask L.w v j δ : ℤ))
    (hHFl : L.H_FULL + L.n * L.n * 2 ^ L.w ≤ RD)
    (hcap : (inst.capA : ℤ) ≤ lim.word) (hQw : ((2 * 2 ^ L.w : ℕ) : ℤ) ≤ lim.word)
    (hww : ((L.w + 1 : ℕ) : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth) {TS : ℕ}
    {R : (ℕ → ℤ) → Prop}
    (hmid : ∀ μ2, L.Pre2 inst eyMask μ2 → Meets lim P iS (d + 1)
      [(L.E : ℤ), (L.CTX : ℤ), (L.CTX2 : ℤ), ((L.CTX2 + 21 : ℕ) : ℤ), (L.FIN : ℤ), (L.EA : ℤ),
        (L.DSC : ℤ), (L.HEAD : ℤ), (L.NXT : ℤ), (L.RED : ℤ), (L.w : ℤ), (L.QUOT : ℤ), (L.V : ℤ),
        (L.q : ℤ)] μ2 TS fun _ μ3 => R μ3 ∧ ∀ a, a < L.CTX2 → μ3 a = μ2 a)
    {T : ℕ} (hT : 3000 + sr2h2qerFATime (L.n * L.n) (2 ^ L.w) L.w + TS ≤ T) :
    Meets lim P o d [(TC : ℤ), nPools, POOL_IN, BASE, RA, RB, RC, RD] μ T
      fun r μ' => r = (L.FIN : ℤ) ∧ ∃ μ2 μ3, L.Pre2 inst eyMask μ2 ∧ R μ3 ∧ (∀ a, a < L.CTX2 → μ3 a = μ2 a) ∧
        L.Hdr μ3 μ' := by
  have hw := hS.space_le
  have hB := L.hsp
  have hB2 := L.hsp2
  have hsz : (L.w + 1) * (L.n * L.n * 2 ^ L.w) = L.nnq * (L.w + 1) := by
    rw [L.hnnq, ← hq2]; ring
  have e1 := L.hCTX
  have e2 := L.hHB
  have e3 := L.hCTX2
  have e4 := L.hEA
  have e5 := L.hDSC
  have e6 := L.hRED
  have e7 := L.hQUOT
  have e8 := L.hHEAD
  have e9 := L.hNXT
  have e10 := L.hFIN
  have aT := L.aTC
  refine Meets.of_body hp ?_
  unfold sr2h2qpBody
  have hset := sr2h2qp_setup (P := P) (d := d) (RA := RA) (nPools := nPools) (POOL_IN := POOL_IN) hS L.hn L.hq L.hw L.hEDG L.hCLS L.hnb L.hE L.hFRM
    L.hPCL L.hV L.hLOFF L.hSUB L.hnP (by omega) L.aRC L.aEDG L.aRB L.aFRM L.aBASE L.hCTX L.hHB
    L.hnnq L.hCTX2 L.hEA L.hDSC L.hRED L.hQUOT L.hHEAD L.hNXT L.hFIN L.hsp L.hnn (by omega) L.hwb
  light_piece hset with σ1 h1
  subst h1
  have aC1 : L.CTX + 21 ≤ lim.space := by omega
  have aC2 : L.CTX2 + 21 ≤ lim.space := by omega
  generalize hR0 : sr2h2qpRegs TC nPools POOL_IN BASE RA RB RC RD L.n L.q L.w L.CTX L.HB L.nnq
    L.CTX2 L.E L.FRM L.PCL L.V L.EA L.DSC L.RED L.QUOT L.HEAD L.NXT L.FIN L.EDG L.CLS L.nb L.LOFF
    L.SUB L.nP = R0
  have hst : Ends lim P d (sr2h2qpStores 21) ⟨frame R0, μ⟩ 400 fun σ' =>
      σ' = ⟨frame R0, sr2h2qpWr μ L.CTX L.CTX2 (fun j => L.words.getD j 0) 21⟩ :=
    Ends.block (T := 400) (sr2h2qp_stores_runs hS (σ := ⟨frame R0, μ⟩) (C1 := L.CTX) (C2 := L.CTX2)
      (x := fun j => L.words.getD j 0) (by subst hR0; simp [frame, sr2h2qpRegs, sr2h2qpWords])
      (by subst hR0; simp [frame, sr2h2qpRegs, sr2h2qpWords])
      (fun j hj => by
        subst hR0
        interval_cases j <;> simp [frame, sr2h2qpRegs, sr2h2qpWords, Sr2h2qpLay.words]) aC1 aC2)
      (by simp [sr2h2qpStores, Expr.cost])
  light_piece hst with σ2 h2
  subst h2
  generalize hM1 : sr2h2qpWr μ L.CTX L.CTX2 (fun j => L.words.getD j 0) 21 = μ1 at *
  have hout : ∀ a, (a < L.CTX ∨ (L.CTX + 21 ≤ a ∧ a < L.CTX2) ∨ L.CTX2 + 21 ≤ a) → μ1 a = μ a := by
    intro a ha
    rw [← hM1]; exact sr2h2qp_wr_out (by omega) 21 le_rfl a ha
  have hc1 : ∀ k < 21, μ1 (L.CTX + k) = L.words.getD k 0 := fun k hk => by
    rw [← hM1]; exact sr2h2qp_wr_c1 (by omega) 21 le_rfl k hk
  have hc2 : ∀ k < 21, μ1 (L.CTX2 + k) = L.words.getD k 0 := fun k hk => by
    rw [← hM1]; exact sr2h2qp_wr_c2 (by omega) 21 le_rfl k hk
  have hF1 : ∀ (v j : Fin L.n) (δ : ZMod (2 ^ L.w)),
      μ1 (L.H_FULL + (v.val * L.n + j.val) * 2 ^ L.w + δ.val) =
        (srDemHist inst eyMask L.w v j δ : ℤ) := fun v j δ => by
    have := sr2h2qp_hist_lt v j δ
    rw [hout _ (Or.inl (by omega))]; exact hFull v j δ
  have hH24 : μ1 ((TC : ℤ) + 24).toNat = L.H_FULL := by
    rw [show ((TC : ℤ) + 24).toNat = TC + 24 by omega, hout _ (Or.inl (by omega))]; exact L.hHF
  have hsz' : L.HB + (L.w + 1) * (L.n * L.n * 2 ^ L.w) = L.CTX2 := by omega
  have hnn1 : ((L.n * L.n : ℕ) : ℤ) ≤ lim.word := by
    have : L.n * L.n ≤ L.nnq := L.hnn
    have : L.nnq ≤ lim.space := by nlinarith [Nat.mul_le_mul_left L.nnq (show 1 ≤ L.w + 1 by omega)]
    omega
  have hn2a : (0 : ℤ) ≤ (L.n : ℤ) * L.n := by positivity
  have hn2b : (L.n : ℤ) * L.n ≤ lim.word := by exact_mod_cast hnn1
  subst hR0
  have hq2z : (L.q : ℤ) = 2 ^ L.w := by exact_mod_cast hq2
  light_call (sr2h2qp_fa_meets (d := d + 1) (iF := iF) (iFA := iFA) inst eyMask hFA hF hF1
    (by have := hHFl; omega) (by rw [hsz']; omega) hw hcap hQw hww (Or.inl (by omega)) (by omega))
    using hq2z, hH24, frame, sr2h2qpRegs, sr2h2qpWords with r μ3 ⟨hfold, hfr⟩
  have hPre : L.Pre2 inst eyMask μ3 := by
    refine ⟨fun k hk => ⟨?_, ?_⟩, fun a ha => ?_, hfold⟩
    · rw [hfr _ (Or.inl (by omega)), hc1 k hk]
    · rw [hfr _ (Or.inr (by omega)), hc2 k hk]
    · rcases ha with ha | ha | ha
      · rw [hfr _ (Or.inl (by omega)), hout _ (Or.inl ha)]
      · rw [hfr _ (Or.inl (by omega)), hout _ (Or.inr (Or.inl ⟨ha.1, by omega⟩))]
      · rw [hfr _ (Or.inr (by omega)), hout _ (Or.inr (Or.inr ha))]
  light_call (hmid μ3 hPre) using frame, sr2h2qpRegs, sr2h2qpWords with r μ4 ⟨hR, hfr4⟩
  have hLV4 : μ4 (TC + 17) = L.LV := by
    rw [hfr4 _ (by omega), hPre.2.1 _ (Or.inl (by omega))]; exact L.hLV
  have hh := Ends.block (lim := lim) (P := P) (d := d) (T := 400)
    (sr2h2qp_header_runs hS (σ := ⟨frame (setLocal (sr2h2qpRegs TC nPools POOL_IN BASE RA RB RC RD
      L.n L.q L.w L.CTX L.HB L.nnq L.CTX2 L.E L.FRM L.PCL L.V L.EA L.DSC L.RED L.QUOT L.HEAD L.NXT
      L.FIN L.EDG L.CLS L.nb L.LOFF L.SUB L.nP) 60 r), μ4⟩) (TC := TC) (RD := RD) (FIN := L.FIN)
      (q := L.q) (V := L.V) (HEAD := L.HEAD) (NXT := L.NXT) (EA := L.EA) (LV := L.LV)
      (by simp [frame_setLocal, frame, sr2h2qpRegs, sr2h2qpWords])
      (by simp [frame_setLocal, frame, sr2h2qpRegs, sr2h2qpWords])
      (by simp [frame_setLocal, frame, sr2h2qpRegs, sr2h2qpWords])
      (by simp [frame_setLocal, frame, sr2h2qpRegs, sr2h2qpWords])
      (by simp [frame_setLocal, frame, sr2h2qpRegs, sr2h2qpWords])
      (by simp [frame_setLocal, frame, sr2h2qpRegs, sr2h2qpWords])
      (by simp [frame_setLocal, frame, sr2h2qpRegs, sr2h2qpWords])
      (by simp [frame_setLocal, frame, sr2h2qpRegs, sr2h2qpWords])
      hLV4 (by omega) (by omega) (by omega))
    (by simp [sr2h2qpHeader, Expr.cost])
  refine Ends.pieceLast hh (fun σ' h => ?_)
  obtain ⟨hl, m0, m1, m2, m3, m4, m5, m6, mo⟩ := h
  refine ⟨?_, μ3, μ4, hPre, hR, fun a ha => hfr4 a ha, m0, m1, m2, m3, m4, m5, m6, mo⟩
  rw [hl]; simp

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
# Hub planner stage E, pre-stage RAM side: time arithmetic (`ModSr2Hub2PlanQCoreEGPreP6`)

Prefix `sr2h2qp`. `sr2h2qp_time_arith`: the total running time of the pre-stage body is at most
`10^7 (log n + 1) n^{2.7}`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qp_w_le {n w : ℕ} (hn : 1 ≤ n) (hq : 2 ^ w ≤ 16 * 2 ^ srQWinExp2 n) :
    w ≤ Nat.log2 n + 4 := by
  have h1 : 2 ^ srQWinExp2 n ≤ n := by
    refine le_trans (Nat.pow_le_pow_right (by norm_num) (show srQWinExp2 n ≤ Nat.log2 n by
      unfold srQWinExp2; omega)) (Nat.log2_self_le (by omega))
  have h2 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  by_contra h
  have h3 : 2 ^ (Nat.log2 n + 5) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ (Nat.log2 n + 5) = 16 * 2 ^ (Nat.log2 n + 1) := by ring
  omega

theorem sr2h2qp_tail (A1 A2 A3 A4 A5 A6 E V P : ℕ) (h1 : A1 ≤ A3) (h2 : A2 ≤ A3)
    (h3 : A3 = 16000 * A4) (h4 : A4 ≤ 4 * P) (h5 : A5 ≤ 27900 * P) (h6 : A6 ≤ 12500 * P)
    (hE : E ≤ A4) (hV : V ≤ 256 * P) (hP : 1 ≤ P) :
    3100 + (A5 + 30) + (3 * (A1 + 10) + 3 * (40 * E + 200) + 400 + (8 * (A2 + 10) + 400) +
      (A6 + 20) + (20 * V + 10) + (E * 100 + 10) + 2000) ≤ 10 ^ 7 * P := by
  omega

set_option maxHeartbeats 4000000 in
theorem sr2h2qp_time_arith (n E q w V nb : ℕ) (hn : 1 ≤ n)
    (hE : E ≤ n ^ 2 * 2 ^ (Nat.log2 n * 38 / 100))
    (hq : q ≤ 16 * 2 ^ srQWinExp2 n) (hqw : q = 2 ^ w) (hV : V ≤ 64 * n ^ 2)
    (hnb : 0 < E → nb ≤ 1) :
    3100 + sr2h2qerFATime (n * n) q w +
      sr2h2qerST E (sr2h2qerPreT n nb + 6000 + 30 * w) (sr2h2qerPreT n nb + 3300 + 60 * w) w q V ≤
    10 ^ 7 * (Nat.log2 n + 1) * srExpSizeExact n (27 / 10) := by
  subst hqw
  have hw := sr2h2qp_w_le hn hq
  rw [sr2h2qeg_S]
  set L := Nat.log2 n with hL
  set X := 2 ^ (L * 27 / 10) with hX
  have hsq := sr2h2qeg_n_sq n
  have hexp : 2 * L + L * 38 / 100 + srQWinExp2 n ≤ L * 27 / 10 := by
    unfold srQWinExp2; omega
  have hA : 2 ^ (2 * L) * 2 ^ (L * 38 / 100) * 2 ^ srQWinExp2 n ≤ X := by
    rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) hexp
  have hB : 2 ^ (2 * L) ≤ X := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hC : 2 ^ (2 * L) * 2 ^ (L * 38 / 100) ≤ X := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hQX : 2 ^ srQWinExp2 n ≤ X := Nat.pow_le_pow_right (by norm_num) (by unfold srQWinExp2; omega)
  have h1 : 1 ≤ 2 ^ srQWinExp2 n := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (L * 38 / 100) := Nat.one_le_two_pow
  have h3 : 1 ≤ 2 ^ (2 * L) := Nat.one_le_two_pow
  have hX1 : 1 ≤ X := Nat.one_le_two_pow
  -- E ≤ 4 X
  have hE4 : E ≤ 4 * X := by
    have : E ≤ 4 * 2 ^ (2 * L) * 2 ^ (L * 38 / 100) :=
      hE.trans (Nat.mul_le_mul_right _ hsq)
    calc E ≤ 4 * (2 ^ (2 * L) * 2 ^ (L * 38 / 100)) := by linarith
      _ ≤ 4 * X := Nat.mul_le_mul_left _ hC
  have hn2 : n * n ≤ 4 * X := by
    have : n * n ≤ 4 * 2 ^ (2 * L) := by rw [← pow_two]; exact hsq
    omega
  have hq1 : 2 ^ w ≤ 16 * X := by omega
  have hnnq : n * n * 2 ^ w ≤ 64 * X := by
    calc n * n * 2 ^ w ≤ (4 * 2 ^ (2 * L)) * (16 * 2 ^ srQWinExp2 n) :=
          Nat.mul_le_mul (by rw [← pow_two]; exact hsq) hq
      _ = 64 * (2 ^ (2 * L) * 2 ^ srQWinExp2 n) := by ring
      _ ≤ 64 * X := by
        apply Nat.mul_le_mul_left
        calc 2 ^ (2 * L) * 2 ^ srQWinExp2 n ≤ 2 ^ (2 * L) * 2 ^ (L * 38 / 100) * 2 ^ srQWinExp2 n :=
              Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))
          _ ≤ X := hA
  have hV4 : V ≤ 256 * X := by
    have : V ≤ 64 * (4 * 2 ^ (2 * L)) := hV.trans (Nat.mul_le_mul_left _ hsq)
    omega
  -- products with L + 1
  set P := (L + 1) * X with hP
  have hXP : X ≤ P := Nat.le_mul_of_pos_left _ (by omega)
  have hw1 : w + 1 ≤ 5 * (L + 1) := by omega
  have hEL : E * (L + 1) ≤ 4 * P := by
    calc E * (L + 1) ≤ (4 * X) * (L + 1) := Nat.mul_le_mul_right _ hE4
      _ = 4 * P := by rw [hP]; ring
  have hSE : E * (sr2h2qerPreT n nb + 6000 + 30 * w + 140) ≤ E * (16000 * (L + 1)) := by
    rcases Nat.eq_zero_or_pos E with h0 | h0
    · simp [h0]
    · have := hnb h0
      refine Nat.mul_le_mul_left _ ?_
      unfold sr2h2qerPreT; omega
  have hSM : E * (sr2h2qerPreT n nb + 3300 + 60 * w + 140) ≤ E * (16000 * (L + 1)) := by
    rcases Nat.eq_zero_or_pos E with h0 | h0
    · simp [h0]
    · have := hnb h0
      refine Nat.mul_le_mul_left _ ?_
      unfold sr2h2qerPreT; omega
  have hSE' : E * (16000 * (L + 1)) = 16000 * (E * (L + 1)) := by ring
  have hFA : (w + 1) * (80 * (n * n * 2 ^ w + n * n + 1) + 60) ≤ 27900 * P := by
    calc (w + 1) * (80 * (n * n * 2 ^ w + n * n + 1) + 60) ≤ (5 * (L + 1)) * (5580 * X) :=
          Nat.mul_le_mul hw1 (by omega)
      _ = 27900 * P := by rw [hP]; ring
  have hRd : (w + 1) * (150 * 2 ^ w + 100) ≤ 12500 * P := by
    calc (w + 1) * (150 * 2 ^ w + 100) ≤ (5 * (L + 1)) * (2500 * X) :=
          Nat.mul_le_mul hw1 (by omega)
      _ = 12500 * P := by rw [hP]; ring
  unfold sr2h2qerFATime srFoldHistModSteps sr2h2qerST sr2h2qerDT sr2h2qerSumT sr2h2qerRecT
    sr2lcpRedTime sr2h2qerBkTime
  have e7 : 10 ^ 7 * (L + 1) * X = 10 ^ 7 * P := by rw [hP]; ring
  rw [e7]
  have hE1 : E ≤ E * (L + 1) := Nat.le_mul_of_pos_right _ (by omega)
  clear_value P X L
  exact sr2h2qp_tail _ _ _ _ _ _ E V P hSE hSM hSE' hEL hFA hRd hE1
    (le_trans hV4 (Nat.mul_le_mul_left _ hXP)) (le_trans hX1 hXP)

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
# Hub planner stage E, pre-stage RAM side: extent bound (`ModSr2Hub2PlanQCoreEGPreP7`)

Prefix `sr2h2qp`. `sr2h2qp_ext_le`: the pre-stage's extent `FIN - RD` is at most
`polyBound 8 5 [n, q, K]`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qp_ext_le (n q w E V K : ℕ) (hqw : w + 1 ≤ q) (hE : E ≤ n ^ 3) (hV : V ≤ 64 * n ^ 2) :
    7 + 21 + n * n * q * (w + 1) + 21 + (6 * E + 6) + (2 * E + 1) + 3 * (w + 1) * q + 3 * q + V + E
      ≤ polyBound 8 5 [n, q, K] := by
  unfold polyBound
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  set a := n + 1 with ha
  set b := q + 1 with hb
  set c := K + 1 with hc
  have h1 : 1 ≤ a := by omega
  have h2 : 1 ≤ b := by omega
  have h3 : 1 ≤ c := by omega
  have e1 : n * n * q * (w + 1) ≤ a ^ 2 * b ^ 2 := by
    have : n * n * q * (w + 1) ≤ a * a * b * b := by
      apply Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
    nlinarith [this]
  have key : ∀ i j : ℕ, i ≤ 5 → j ≤ 5 → a ^ i * b ^ j ≤ a ^ 5 * b ^ 5 := fun i j hi hj =>
    Nat.mul_le_mul (Nat.pow_le_pow_right h1 hi) (Nat.pow_le_pow_right h2 hj)
  have k22 := key 2 2 (by omega) (by omega)
  have k30 := key 3 0 (by omega) (by omega)
  have k20 := key 2 0 (by omega) (by omega)
  have k02 := key 0 2 (by omega) (by omega)
  have k01 := key 0 1 (by omega) (by omega)
  have k00 := key 0 0 (by omega) (by omega)
  simp only [pow_zero, one_mul, mul_one] at k30 k20 k02 k01 k00
  have eE : n ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have eV : n ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have eW : (w + 1) * q ≤ b ^ 2 := by nlinarith
  have eq : q ≤ b := by omega
  have hX : 1 ≤ a ^ 5 * b ^ 5 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hcc : 1 ≤ c ^ 5 := Nat.one_le_pow _ _ h3
  have hfin : a ^ 5 * b ^ 5 ≤ (a * (b * c)) ^ 5 := by
    rw [mul_pow, mul_pow]
    nlinarith [Nat.mul_le_mul_left (a ^ 5 * b ^ 5) hcc]
  have e3 : 3 * (w + 1) * q = 3 * ((w + 1) * q) := by ring
  nlinarith [Nat.mul_le_mul_left (2 ^ 8) hfin]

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
# Hub planner stage E, pre-stage assembly 2 (`ModSr2Hub2PlanQCoreEGPreD2`)

Prefix `sr2h2qpd`. The layout numbers of the pre-stage body, the bundle `Sr2h2qpdG` of the memory
facts read from the contexts, and the layout `Sr2h2qpLay` built from it.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## Layout numbers -/

def sr2h2qpdCTX2 (RD n q w : ℕ) : ℕ := RD + 7 + 21 + n * n * q * (w + 1)
def sr2h2qpdEA (RD n q w : ℕ) : ℕ := sr2h2qpdCTX2 RD n q w + 21
def sr2h2qpdDSC (RD n q w E : ℕ) : ℕ := sr2h2qpdEA RD n q w + 6 * E + 6
def sr2h2qpdRED (RD n q w E : ℕ) : ℕ := sr2h2qpdDSC RD n q w E + 2 * E + 1
def sr2h2qpdQUOT (RD n q w E : ℕ) : ℕ := sr2h2qpdRED RD n q w E + 3 * (w + 1) * q
def sr2h2qpdHEAD (RD n q w E : ℕ) : ℕ := sr2h2qpdQUOT RD n q w E + 3 * q
def sr2h2qpdNXT (RD n q w E V : ℕ) : ℕ := sr2h2qpdHEAD RD n q w E + V
def sr2h2qpdFIN (RD n q w E V : ℕ) : ℕ := sr2h2qpdNXT RD n q w E V + E

theorem sr2h2qpd_fin_eq (RD n q w E V : ℕ) :
    sr2h2qpdFIN RD n q w E V = RD + (7 + 21 + n * n * q * (w + 1) + 21 + (6 * E + 6) +
      (2 * E + 1) + 3 * (w + 1) * q + 3 * q + V + E) := by
  unfold sr2h2qpdFIN sr2h2qpdNXT sr2h2qpdHEAD sr2h2qpdQUOT sr2h2qpdRED sr2h2qpdDSC sr2h2qpdEA
    sr2h2qpdCTX2
  ring

/-- The bundle of facts read from the contexts (memory words, addresses, space). -/
structure Sr2h2qpdG (lim : Limits) (E : Sr2PlanEnv) (TC BASE RB RC RD : ℕ) (μ : ℕ → ℤ) (Ec V nP : ℕ) where
  EDG : ℕ
  CLS : ℕ
  nb : ℕ
  FRM : ℕ
  PCL : ℕ
  LOFF : ℕ
  SUB : ℕ
  HF : ℕ
  LV : ℤ
  hn : μ (TC + 7) = (E.x.n : ℤ)
  hq : μ (TC + 8) = (E.x.q : ℤ)
  hw : μ (TC + 9) = ((E.w + 1 : ℕ) : ℤ)
  hEDG : μ RC = (EDG : ℤ)
  hCLS : μ (RC + 1) = (CLS : ℤ)
  hnb : μ (RC + 2) = (nb : ℤ)
  hE : μ EDG = (Ec : ℤ)
  hFRM : μ RB = (FRM : ℤ)
  hPCL : μ (FRM + 10) = (PCL : ℤ)
  hV : μ (FRM + 9) = (V : ℤ)
  hLOFF : μ (TC + 16) = (LOFF : ℤ)
  hSUB : μ (BASE + 6) = (SUB : ℤ)
  hnP : μ (BASE + 5) = (nP : ℤ)
  hHF : μ (TC + 24) = (HF : ℤ)
  hLV : μ (TC + 17) = LV
  aTC : TC + 25 ≤ RD
  aRC : RC + 2 < lim.space
  aEDG : EDG < lim.space
  aRB : RB < lim.space
  aFRM : FRM + 10 < lim.space
  aBASE : BASE + 6 < lim.space
  hsp : sr2h2qpdFIN RD E.x.n E.x.q E.w Ec V + 21 ≤ lim.space
  hsp2 : sr2h2qpdFIN RD E.x.n E.x.q E.w Ec V + E.x.q + V ≤ lim.space
  hnn : E.x.n * E.x.n ≤ E.x.n * E.x.n * E.x.q
  hwb : 3 * (E.w + 1) ≤ lim.space

namespace Sr2h2qpdG

variable {lim : Limits} {E : Sr2PlanEnv} {TC BASE RB RC RD : ℕ} {μ : ℕ → ℤ} {Ec V nP : ℕ}
  (G : Sr2h2qpdG lim E TC BASE RB RC RD μ Ec V nP)

/-- The layout of the body. -/
def lay : Sr2h2qpLay lim TC BASE RB RC RD μ where
  n := E.x.n
  q := E.x.q
  w := E.w
  CTX := RD + 7
  HB := RD + 7 + 21
  nnq := E.x.n * E.x.n * E.x.q
  CTX2 := sr2h2qpdCTX2 RD E.x.n E.x.q E.w
  E := Ec
  FRM := G.FRM
  PCL := G.PCL
  V := V
  EA := sr2h2qpdEA RD E.x.n E.x.q E.w
  DSC := sr2h2qpdDSC RD E.x.n E.x.q E.w Ec
  RED := sr2h2qpdRED RD E.x.n E.x.q E.w Ec
  QUOT := sr2h2qpdQUOT RD E.x.n E.x.q E.w Ec
  HEAD := sr2h2qpdHEAD RD E.x.n E.x.q E.w Ec
  NXT := sr2h2qpdNXT RD E.x.n E.x.q E.w Ec V
  FIN := sr2h2qpdFIN RD E.x.n E.x.q E.w Ec V
  EDG := G.EDG
  CLS := G.CLS
  nb := G.nb
  LOFF := G.LOFF
  SUB := G.SUB
  nP := nP
  H_FULL := G.HF
  LV := G.LV
  hn := G.hn
  hq := G.hq
  hw := G.hw
  hEDG := G.hEDG
  hCLS := G.hCLS
  hnb := G.hnb
  hE := G.hE
  hFRM := G.hFRM
  hPCL := G.hPCL
  hV := G.hV
  hLOFF := G.hLOFF
  hSUB := G.hSUB
  hnP := G.hnP
  hHF := G.hHF
  hLV := G.hLV
  aTC := by have := G.aTC; omega
  aRC := G.aRC
  aEDG := G.aEDG
  aRB := G.aRB
  aFRM := G.aFRM
  aBASE := G.aBASE
  hCTX := rfl
  hHB := rfl
  hnnq := rfl
  hCTX2 := rfl
  hEA := rfl
  hDSC := rfl
  hRED := rfl
  hQUOT := rfl
  hHEAD := rfl
  hNXT := rfl
  hFIN := rfl
  hsp := G.hsp
  hsp2 := G.hsp2
  hnn := G.hnn
  hwb := G.hwb

/-- The 21 context words as naturals. -/
def cw : List ℕ :=
  [G.EDG, G.CLS, G.nb, E.x.n, E.w, RD + 7 + 21, G.PCL, E.x.q, sr2h2qpdRED RD E.x.n E.x.q E.w Ec,
    0, 0, 0, G.LOFF, G.SUB, E.x.n * E.x.n * E.x.q, nP,
    sr2h2qpdDSC RD E.x.n E.x.q E.w Ec, 0, 0, 0, 0]

theorem cw_length : G.cw.length = 21 := rfl

theorem words_getD (k : ℕ) : G.lay.words.getD k 0 = ((G.cw.getD k 0 : ℕ) : ℤ) := by
  by_cases hk : k < 21
  · interval_cases k <;> rfl
  · have h1 : G.lay.words.getD k 0 = 0 := by
      apply List.getD_eq_default
      show 21 ≤ k
      omega
    have h2 : G.cw.getD k 0 = 0 := by
      apply List.getD_eq_default
      rw [cw_length]; omega
    rw [h1, h2]; rfl

end Sr2h2qpdG

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner stage E, pre-stage assembly 3 (`ModSr2Hub2PlanQCoreEGPreD3`)

Prefix `sr2h2qpd`. Transfer of the edge facts to the memory after the context stores, and the
context facts `Sr2h2qpmCtx` at that memory.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Xfer

variable {lim : Limits} {E : Sr2PlanEnv} {M : ℕ} {S : Sr2hpySel E sr2hrdD.rg M}
  {lst : List (Sr2lcEdge E.x.n E.x.n S.nSub)} {μ μ2 : ℕ → ℤ} {IN0 IN : ℕ} {cw : List ℕ}

theorem sr2h2qpd_edges_xfer (Ed : Sr2h2qpmEdges S lim μ IN0 cw lst)
    (hag : ∀ a < IN0, μ2 a = μ a) (hI : IN0 ≤ IN) : Sr2h2qpmEdges S lim μ2 IN cw lst := by
  have bE := Ed.bE
  have bC := Ed.bC
  refine ⟨Ed.hnd, Ed.hset, ?_, fun q hq => ?_, ?_, fun τ hτ => ?_, by omega, by omega, Ed.bD,
    Ed.hclsW⟩
  · rw [hag _ (by omega)]; exact Ed.hcnt
  · obtain ⟨h0, h1, h2, h3, h4⟩ := Ed.hrec q hq
    have hq5 : 5 * q + 5 ≤ 5 * lst.length := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hag _ (by omega)]; exact h0
    · rw [hag _ (by omega)]; exact h1
    · rw [hag _ (by omega)]; exact h2
    · rw [hag _ (by omega)]; exact h3
    · rw [hag _ (by omega)]; exact h4
  · rw [hag _ (by omega)]; exact Ed.hC
  · obtain ⟨c0, c1, c2⟩ := Ed.hCt τ hτ
    have hm : (1 + cw.getD 2 0) * (τ + 1) ≤ (1 + cw.getD 2 0) * S.sr2h2qpCls.length :=
      Nat.mul_le_mul_left _ hτ
    have e : (1 + cw.getD 2 0) * (τ + 1) = (1 + cw.getD 2 0) * τ + (1 + cw.getD 2 0) := by ring
    rw [e] at hm
    refine ⟨?_, c1, fun r hr => ?_⟩
    · rw [hag _ (by omega)]; exact c0
    · have hr' : r < cw.getD 2 0 := by rw [c1] at hr; exact hr
      rw [hag _ (by omega)]; exact c2 r hr

end Xfer

theorem sr2h2qpd_fin_ge (RD n q w E V : ℕ) :
    RD + 28 ≤ sr2h2qpdCTX2 RD n q w ∧ sr2h2qpdCTX2 RD n q w + 21 ≤ sr2h2qpdEA RD n q w + 0 ∧
    sr2h2qpdEA RD n q w + 6 * E + 6 ≤ sr2h2qpdDSC RD n q w E ∧
    sr2h2qpdDSC RD n q w E + 2 * E + 1 ≤ sr2h2qpdRED RD n q w E ∧
    sr2h2qpdRED RD n q w E + 3 * (w + 1) * q ≤ sr2h2qpdQUOT RD n q w E ∧
    sr2h2qpdQUOT RD n q w E + 3 * q ≤ sr2h2qpdHEAD RD n q w E ∧
    sr2h2qpdHEAD RD n q w E + V ≤ sr2h2qpdNXT RD n q w E V ∧
    sr2h2qpdNXT RD n q w E V + E ≤ sr2h2qpdFIN RD n q w E V := by
  unfold sr2h2qpdFIN sr2h2qpdNXT sr2h2qpdHEAD sr2h2qpdQUOT sr2h2qpdRED sr2h2qpdDSC sr2h2qpdEA
    sr2h2qpdCTX2
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

section Ctx

variable {lim : Limits} {E : Sr2PlanEnv} {M : ℕ} {S : Sr2hpySel E sr2hrdD.rg M}
  {lst : List (Sr2lcEdge E.x.n E.x.n S.nSub)}

set_option maxHeartbeats 4000000 in
/-- **The context facts** at the memory after the context stores. -/
theorem sr2h2qpd_ctx {N0 : ℕ} {pn : List ℕ → Need} (Ok : Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 pn E)
    {TC BASE RB RC RD : ℕ} {μ : ℕ → ℤ}
    (G : Sr2h2qpdG lim E TC BASE RB RC RD μ lst.length S.Fr.F.nCls S.nSub)
    (hTC : TC = E.ctx.TALLY_CTX) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hW : ((lim.space + 10 ^ 18 * (E.x.n + 3) + 2 ^ (Nat.log2 E.x.n + 2) : ℕ) : ℤ) ≤ lim.word)
    (hn : 1000 ≤ E.x.n) (hqw : 2 ^ E.w ≤ 16 * 2 ^ srQWinExp2 E.x.n)
    (hword : ((E.x.n ^ 17 : ℕ) : ℤ) ≤ lim.word) (hnbW : (G.nb : ℤ) ≤ lim.word)
    (hLOFFe : G.LOFF = E.csr.L_OFF)
    (hstat : ∀ a < E.ctx.TALLY_CTX + 32, μ a = E.μ2 a)
    (hPCLm : ∀ (v : Fin E.x.n) (a : Fin S.nSub),
      μ (G.PCL + v.val * S.nSub + a.val) = ((S.Fr.F.cls (v, a)).val : ℤ))
    (bPCL : G.PCL + E.x.n * S.nSub ≤ RD)
    (hSUBm : ∀ j : Fin E.x.n, μ (G.SUB + j.val) = ((S.sub j).val : ℤ)) (bSUB : G.SUB + E.x.n ≤ RD)
    (hCLSb : G.CLS < RD) (hEDGb : G.EDG < RD) {μ2 : ℕ → ℤ}
    (hP2 : G.lay.Pre2 (numI := E.x.n) (rootInstOfListInst E.x E.w) (srRootEyMask E.x) μ2) :
    Sr2h2qpmCtx S lim μ2 (RD + 7) (sr2h2qpdCTX2 RD E.x.n E.x.q E.w)
      (sr2h2qpdFIN RD E.x.n E.x.q E.w lst.length S.Fr.F.nCls) G.cw := by
  subst hTC
  have hq2 := Ok.hq
  obtain ⟨hn1, hn2, hn3, hn4, -⟩ := sr2h2qpm_nums hn hqw
  have h1 := sr2h2qpd_fin_ge RD E.x.n E.x.q E.w lst.length S.Fr.F.nCls
  have hsp := G.hsp
  have hwb := G.hwb
  have hTCa := G.aTC
  have hag : ∀ a < RD + 7, μ2 a = μ a := fun a ha => hP2.2.1 a (Or.inl ha)
  have wsp : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have wn : ∀ x : ℕ, x ≤ E.x.n ^ 17 → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hword
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩ := Ok.hcsrLay
  have hn0 : 0 < E.x.n := by omega
  have hnP : S.nSub ≤ E.x.n * S.nSub := Nat.le_mul_of_pos_left _ hn0
  have hq17 : E.x.q ≤ E.x.n ^ 17 := by rw [hq2]; omega
  have hnnq : E.x.n * E.x.n * E.x.q ≤ E.x.n ^ 17 := by rw [hq2]; exact hn3
  have hLO : G.LOFF ≤ E.ctx.TALLY_CTX := by
    rw [hLOFFe]; have : E.csr.lOff 0 = 0 := E.csr.hlOff_zero
    omega
  refine ⟨fun k hk => ?_, G.cw_length, fun k hk => ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, fun v a => ?_, fun j => ?_, hP2.2.2, ?_, ?_, ?_, ?_⟩
  · have := (hP2.1 k hk).1
    rw [G.words_getD] at this
    exact this
  · interval_cases k
    · exact wsp _ (by show G.EDG ≤ _; have := G.aEDG; omega)
    · exact wsp _ (by show G.CLS ≤ _; omega)
    · exact hnbW
    · exact wn _ hn1
    · exact wsp _ (by show E.w ≤ _; omega)
    · exact wsp _ (by show RD + 7 + 21 ≤ _; omega)
    · exact wsp _ (by show G.PCL ≤ _; omega)
    · exact wn _ hq17
    · exact wsp _ (by show sr2h2qpdRED RD E.x.n E.x.q E.w lst.length ≤ _; omega)
    all_goals first
      | exact wsp _ (Nat.zero_le _)
      | skip
    · exact wsp _ (by show G.LOFF ≤ _; omega)
    · exact wsp _ (by show G.SUB ≤ _; omega)
    · exact wn _ hnnq
    · exact wsp _ (by show S.nSub ≤ _; omega)
    · exact wsp _ (by show sr2h2qpdDSC RD E.x.n E.x.q E.w lst.length ≤ _; omega)
    all_goals exact wsp _ (Nat.zero_le _)
  · show E.x.q = 2 ^ E.w; exact hq2
  · show G.LOFF = E.csr.L_OFF; exact hLOFFe
  · show E.x.n * E.x.n * E.x.q = E.x.n * E.x.n * 2 ^ E.w; rw [hq2]
  · rfl
  · show RD + 7 + 21 ≤ sr2h2qpdCTX2 RD E.x.n E.x.q E.w; omega
  · omega
  · omega
  · omega
  · exact hsw
  · exact hW
  · omega
  · intro a ha
    rw [hag a (by omega)]; exact hstat a ha
  · show μ2 (G.PCL + v.val * S.nSub + a.val) = _
    have := sr2h2qpm_idx_lt v.isLt a.isLt
    rw [hag _ (by omega)]; exact hPCLm v a
  · show μ2 (G.SUB + j.val) = _
    have := j.isLt
    rw [hag _ (by omega)]; exact hSUBm j
  · show G.PCL + E.x.n * S.nSub ≤ _; omega
  · show G.SUB + E.x.n ≤ _; omega
  · show RD + 7 + 21 + (E.w + 1) * (E.x.n * E.x.n * 2 ^ E.w) ≤ sr2h2qpdCTX2 RD E.x.n E.x.q E.w
    have e : (E.w + 1) * (E.x.n * E.x.n * 2 ^ E.w) = E.x.n * E.x.n * E.x.q * (E.w + 1) := by
      rw [hq2]; ring
    unfold sr2h2qpdCTX2; omega
  · show sr2h2qpdRED RD E.x.n E.x.q E.w lst.length + 3 * (E.w + 1) * 2 ^ E.w ≤ lim.space
    rw [← hq2]; omega

end Ctx

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner stage E, pre-stage assembly 4 (`ModSr2Hub2PlanQCoreEGPreD4`)

Prefix `sr2h2qpd`. The RAM stage call `hmid` of the body: `sr2h2qerS_meets` from the context facts.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qpd_hQw {n w : ℕ} (hn : 1000 ≤ n) (hq : 2 ^ w ≤ 16 * 2 ^ srQWinExp2 n) :
    3 * (w + 1) * 2 ^ (w + 1) ≤ n ^ 17 := by
  have h16 := sr2h2qpm_q16 (by omega) hq
  have h3 := sr2h2qpm_n3 hn
  have hw : w + 1 ≤ 2 ^ w := Nat.lt_two_pow_self
  have e : 3 * (w + 1) * 2 ^ (w + 1) = 6 * ((w + 1) * 2 ^ w) := by ring
  have h1 : (w + 1) * 2 ^ w ≤ (16 * n) * (16 * n) :=
    Nat.mul_le_mul (le_trans hw h16) h16
  have h2 : 1536 * (n * n) ≤ 64 * n ^ 3 := by
    have : 24 * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  nlinarith

section Mid

variable {lim : Limits} {E : Sr2PlanEnv} {M : ℕ} {S : Sr2hpySel E sr2hrdD.rg M}
  {lst : List (Sr2lcEdge E.x.n E.x.n S.nSub)}

/-- The post of the RAM stage, packaged with the facts that it was run on. -/
def Sr2h2qpdR {TC BASE RB RC RD : ℕ} {μ : ℕ → ℤ}
    (G : Sr2h2qpdG lim E TC BASE RB RC RD μ lst.length S.Fr.F.nCls S.nSub)
    (μ3 : ℕ → ℤ) : Prop :=
  ∃ μ2 : ℕ → ℤ, G.lay.Pre2 (numI := E.x.n) (rootInstOfListInst E.x E.w) (srRootEyMask E.x) μ2 ∧
    Sr2h2qpmCtx S lim μ2 (RD + 7) (sr2h2qpdCTX2 RD E.x.n E.x.q E.w)
      (sr2h2qpdFIN RD E.x.n E.x.q E.w lst.length S.Fr.F.nCls) G.cw ∧
    Sr2h2qpmEdges S lim μ2 (sr2h2qpdCTX2 RD E.x.n E.x.q E.w) G.cw lst ∧
    Sr2h2qerRecPost μ3 lst.length (sr2h2qpdEA RD E.x.n E.x.q E.w)
      (sr2h2qpdDSC RD E.x.n E.x.q E.w lst.length) (sr2h2qpmCa S lst) (sr2h2qpmCb S lst)
      (sr2h2qpmQlo S lst) (sr2h2qpmQhi S lst)
      (fun i => sr2h2qerHBrV S.sr2h2qpCls (sr2h2qpmCw1 S lst G.cw) (sr2h2qpmEr S lst i))
      (fun i => (sr2h2qpmCw1 S lst G.cw).getD 16 0 + 2 * i)
      (fun i => sr2h2qerOmVal S.sr2h2qpCls (sr2h2qpmCw1 S lst G.cw) (sr2h2qpmEr S lst i))
      (fun i => sr2h2qerRedV S.sr2h2qpCls (sr2h2qpmCw1 S lst G.cw) (sr2h2qpmEr S lst i)) ∧
    (∀ j ≤ E.w, ∀ n < 3 * 2 ^ E.w,
      μ3 (sr2h2qpdRED RD E.x.n E.x.q E.w lst.length + 3 * j * 2 ^ E.w + n) =
        ((n % 2 ^ j : ℕ) : ℤ)) ∧
    (∀ c < S.Fr.F.nCls, Sr2lcpLL μ3 (sr2h2qpdNXT RD E.x.n E.x.q E.w lst.length S.Fr.F.nCls)
      (μ3 (sr2h2qpdHEAD RD E.x.n E.x.q E.w lst.length + c))
      (sr2lcpBk (fun q => max (sr2h2qpmCa S lst q) (sr2h2qpmCb S lst q)) lst.length c)) ∧
    (∀ a < sr2h2qpdFIN RD E.x.n E.x.q E.w lst.length S.Fr.F.nCls,
      (a < sr2h2qpdCTX2 RD E.x.n E.x.q E.w + 21 ∨
        sr2h2qpdFIN RD E.x.n E.x.q E.w lst.length S.Fr.F.nCls ≤ a) →
      a ≠ sr2h2qpdCTX2 RD E.x.n E.x.q E.w + 9 → a ≠ sr2h2qpdCTX2 RD E.x.n E.x.q E.w + 10 →
      a ≠ sr2h2qpdCTX2 RD E.x.n E.x.q E.w + 11 → μ3 a = μ2 a)

set_option maxHeartbeats 8000000 in
/-- **The RAM stage call** of the body. -/
theorem sr2h2qpd_hmid {N0 : ℕ} {pn : List ℕ → Need} (Ok : Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 pn E)
    {TC BASE RB RC RD : ℕ} {μ : ℕ → ℤ}
    (G : Sr2h2qpdG lim E TC BASE RB RC RD μ lst.length S.Fr.F.nCls S.nSub)
    (hTC : TC = E.ctx.TALLY_CTX) (hStd : Std lim)
    (hW : ((lim.space + 10 ^ 18 * (E.x.n + 3) + 2 ^ (Nat.log2 E.x.n + 2) : ℕ) : ℤ) ≤ lim.word)
    (hn : 1000 ≤ E.x.n) (hqw : 2 ^ E.w ≤ 16 * 2 ^ srQWinExp2 E.x.n)
    (hword : ((E.x.n ^ 17 : ℕ) : ℤ) ≤ lim.word)
    (hword2 : ((2 * E.x.n ^ 17 : ℕ) : ℤ) ≤ lim.word) (hnbW : (G.nb : ℤ) ≤ lim.word)
    (hLOFFe : G.LOFF = E.csr.L_OFF)
    (hstat : ∀ a < E.ctx.TALLY_CTX + 32, μ a = E.μ2 a)
    (hPCLm : ∀ (v : Fin E.x.n) (a : Fin S.nSub),
      μ (G.PCL + v.val * S.nSub + a.val) = ((S.Fr.F.cls (v, a)).val : ℤ))
    (bPCL : G.PCL + E.x.n * S.nSub ≤ RD)
    (hSUBm : ∀ j : Fin E.x.n, μ (G.SUB + j.val) = ((S.sub j).val : ℤ)) (bSUB : G.SUB + E.x.n ≤ RD)
    (hCLSb : G.CLS < RD) (hEDGb : G.EDG < RD)
    (Ed0 : Sr2h2qpmEdges S lim μ RD G.cw lst)
    (hEd : (sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F).card ≤
      E.x.n ^ 2 * 2 ^ (Nat.log2 E.x.n * 38 / 100))
    (hNcls : S.Fr.F.nCls ≤ 64 * E.x.n ^ 2)
    (hetup : ∀ p (hp : p < lst.length), S.dat.lab.etup lst[p] < S.dat.lab.nT)
    {P : Program} {iS d : ℕ} {s : Sr2h2qerSIdx} (hp : P[iS]? = some (sr2h2qerSBody s))
    (hPg : Sr2h2qerSPg P s) (hd : d + 1 + 3 < lim.depth) :
    ∀ μ2 : ℕ → ℤ, G.lay.Pre2 (numI := E.x.n) (rootInstOfListInst E.x E.w) (srRootEyMask E.x) μ2 →
      Meets lim P iS (d + 1) [(lst.length : ℤ), ((RD + 7 : ℕ) : ℤ),
        ((sr2h2qpdCTX2 RD E.x.n E.x.q E.w : ℕ) : ℤ),
        ((sr2h2qpdCTX2 RD E.x.n E.x.q E.w + 21 : ℕ) : ℤ),
        ((sr2h2qpdFIN RD E.x.n E.x.q E.w lst.length S.Fr.F.nCls : ℕ) : ℤ),
        ((sr2h2qpdEA RD E.x.n E.x.q E.w : ℕ) : ℤ),
        ((sr2h2qpdDSC RD E.x.n E.x.q E.w lst.length : ℕ) : ℤ),
        ((sr2h2qpdHEAD RD E.x.n E.x.q E.w lst.length : ℕ) : ℤ),
        ((sr2h2qpdNXT RD E.x.n E.x.q E.w lst.length S.Fr.F.nCls : ℕ) : ℤ),
        ((sr2h2qpdRED RD E.x.n E.x.q E.w lst.length : ℕ) : ℤ), (E.w : ℤ),
        ((sr2h2qpdQUOT RD E.x.n E.x.q E.w lst.length : ℕ) : ℤ), (S.Fr.F.nCls : ℤ),
        ((E.x.q : ℕ) : ℤ)] μ2
        (sr2h2qerST lst.length (sr2h2qerTC G.cw) (sr2h2qerTM G.cw) E.w (2 ^ E.w) S.Fr.F.nCls)
        fun _ μ3 => Sr2h2qpdR G μ3 ∧ ∀ a < sr2h2qpdCTX2 RD E.x.n E.x.q E.w, μ3 a = μ2 a := by
  intro μ2 hP2
  have hq2 := Ok.hq
  rw [show ((E.x.q : ℕ) : ℤ) = ((2 ^ E.w : ℕ) : ℤ) by rw [hq2]]
  have hag : ∀ a < RD + 7, μ2 a = μ a := fun a ha => hP2.2.1 a (Or.inl ha)
  have h1 := sr2h2qpd_fin_ge RD E.x.n E.x.q E.w lst.length S.Fr.F.nCls
  have hsp := G.hsp
  have C := sr2h2qpd_ctx Ok G hTC hStd.space_le hW hn hqw hword hnbW hLOFFe hstat hPCLm bPCL
    hSUBm bSUB hCLSb hEDGb hP2
  have Ed := sr2h2qpd_edges_xfer Ed0 (fun a ha => hag a (by omega)) (by omega : RD ≤ sr2h2qpdCTX2 RD E.x.n E.x.q E.w)
  have F := sr2h2qpm_fb Ok C Ed hn hqw hword hNcls hetup
  have H := sr2h2qpm_dat Ok C Ed hn hqw hEd Ok.hLR
  have B := sr2h2qpm_cwb H hword rfl
  have hq2' : E.x.q = 2 ^ E.w := hq2
  have hC2 : ∀ k < 21, (k < 9 ∨ 12 ≤ k) →
      μ2 (sr2h2qpdCTX2 RD E.x.n E.x.q E.w + k) = (G.cw.getD k 0 : ℤ) := fun k hk _ => by
    have := (hP2.1 k hk).2
    rw [G.words_getD] at this
    exact this
  have hm := sr2h2qerS_meets (d := d + 1) (pS := iS) hp hPg (μ := μ2)
    (IN := sr2h2qpdCTX2 RD E.x.n E.x.q E.w)
    (PB := sr2h2qpdFIN RD E.x.n E.x.q E.w lst.length S.Fr.F.nCls) (CTX := RD + 7)
    (CTX2 := sr2h2qpdCTX2 RD E.x.n E.x.q E.w) (T0 := sr2h2qpdCTX2 RD E.x.n E.x.q E.w + 21)
    (E := lst.length) (EA := sr2h2qpdEA RD E.x.n E.x.q E.w)
    (DSC := sr2h2qpdDSC RD E.x.n E.x.q E.w lst.length)
    (HEAD := sr2h2qpdHEAD RD E.x.n E.x.q E.w lst.length)
    (NXT := sr2h2qpdNXT RD E.x.n E.x.q E.w lst.length S.Fr.F.nCls)
    (RED := sr2h2qpdRED RD E.x.n E.x.q E.w lst.length)
    (QUOT := sr2h2qpdQUOT RD E.x.n E.x.q E.w lst.length) (V := S.Fr.F.nCls) (w := E.w)
    (FIN := sr2h2qpdFIN RD E.x.n E.x.q E.w lst.length S.Fr.F.nCls) (cw0 := G.cw) F B
    (by rw [G.cw_length]; norm_num) hC2 (H.hDW hword) (H.hOm hword hword2) sr2h2qpm_hV
    le_rfl le_rfl (by omega) (by omega) (by omega) (by omega)
    (by rw [← hq2']; exact h1.2.2.2.2.1) (by rw [← hq2']; exact h1.2.2.2.2.2.1)
    (by omega) (by omega) le_rfl hsp hStd.space_le
    (le_trans (by norm_num) hStd.const_le)
    (le_trans (by exact_mod_cast sr2h2qpd_hQw hn hqw) hword) hd
  refine hm.mono le_rfl fun r μ3 h => ?_
  obtain ⟨⟨e9, e10, e11⟩, P1, P2, P3, P4⟩ := h
  refine ⟨⟨μ2, hP2, C, Ed, P1, P2, P3, P4⟩, fun a ha => ?_⟩
  exact P4 a (by omega) (Or.inl (by omega)) (by omega) (by omega) (by omega)

end Mid

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner stage E, pre-stage assembly 5 (`ModSr2Hub2PlanQCoreEGPreD5`)

Prefix `sr2h2qpd`. The class-table words are small: `pop < 2` and each signature entry is at most
`FT + OT ≤ nB · M`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qpd_sigG_le {lay : Sr2lakLay} (φ : Sr2lakDig lay) (τ : Sr2lagTb) (g : ℕ) :
    sr2lagSigG φ τ g ≤ lay.FT + lay.OT := by
  refine le_trans ?_ (sr2lakzv_sig_le φ τ)
  unfold sr2lagSigG sr2lagSig
  exact Nat.add_le_add (List.length_filter_le _ _) (List.length_filter_le _ _)

theorem sr2h2qpd_sig_le {E : Sr2PlanEnv} {M : ℕ} (S : Sr2hpySel E sr2hrdD.rg M) (τ : ℕ)
    (x : ℕ) (hx : x ∈ S.dat.lab.sig τ) : x ≤ sr2hplNB M E.x.n * M := by
  have h : x ∈ (sr2lagLab (S.φ : Sr2lakDig (sr2hrdLay M E.x.n)) S.sub ⟨0, S.hn⟩ ⟨0, S.hn⟩).sig τ :=
    hx
  simp only [sr2lagLab, List.mem_map] at h
  obtain ⟨g, -, rfl⟩ := h
  exact le_trans (sr2h2qpd_sigG_le _ _ _) (sr2h2qdz_WT E.x.n)

/-- The class-table words. -/
theorem sr2h2qpd_clsW {E : Sr2PlanEnv} {M : ℕ} (S : Sr2hpySel E sr2hrdD.rg M) {W : ℤ}
    (hW1 : 1 ≤ W) (hW : ((sr2hplNB M E.x.n * M : ℕ) : ℤ) ≤ W) :
    ∀ τ (hτ : τ < S.sr2h2qpCls.length), ((S.sr2h2qpCls[τ]).1 : ℤ) ≤ W ∧
      ∀ r (hr : r < (S.sr2h2qpCls[τ]).2.length), ((S.sr2h2qpCls[τ]).2[r] : ℤ) ≤ W := by
  intro τ hτ
  have hs : S.sr2h2qpCls[τ] = (S.dat.lab.pop τ, S.dat.lab.sig τ) := by
    simp only [Sr2hpySel.sr2h2qpCls, List.getElem_map, List.getElem_range]
  rw [hs]
  refine ⟨?_, fun r hr => ?_⟩
  · have := sr2h2qpm_pop_lt S τ
    show ((S.dat.lab.pop τ : ℕ) : ℤ) ≤ W
    have : (S.dat.lab.pop τ : ℤ) ≤ 1 := by omega
    omega
  · have h1 : (S.dat.lab.sig τ)[r] ∈ S.dat.lab.sig τ := List.getElem_mem hr
    exact le_trans (by exact_mod_cast sr2h2qpd_sig_le S τ _ h1) hW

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
# Hub planner stage E, pre-stage assembly 6 (`ModSr2Hub2PlanQCoreEGPreD6`)

Prefix `sr2h2qpd`. The greedy-pass facts `Sr2h2qegIn` survive the header stores at `[RD, RD + 7)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qpd_egin_keep {E : Sr2PlanEnv} {M : ℕ} {S : Sr2hpySel E sr2hrdD.rg M}
    {lst : List (Sr2lcEdge E.x.n E.x.n S.nSub)} {μ μ' : ℕ → ℤ} {EA HEAD NXT BUF LV RD : ℕ}
    {ca cb qlo qhi HBr dsc Ωf REDf mf : ℕ → ℕ} {hvf : ℕ → ℕ → ℕ} {lv : ℕ → ℕ}
    (I : Sr2h2qegIn S lst μ EA HEAD NXT BUF LV ca cb qlo qhi HBr dsc Ωf REDf mf hvf lv)
    (hk : ∀ a, (a < RD ∨ RD + 7 ≤ a) → μ' a = μ a) (hEA : RD + 7 ≤ EA) (hH : RD + 7 ≤ HEAD)
    (hN : RD + 7 ≤ NXT) (hd : ∀ p < lst.length, RD + 7 ≤ dsc p)
    (hr : ∀ p < lst.length, RD + 7 ≤ REDf p) (hb : ∀ p < lst.length, RD + 7 ≤ HBr p)
    (hl : ∀ p < lst.length, ∀ q, qlo p ≤ q → q < qhi p → LV + q < RD) :
    Sr2h2qegIn S lst μ' EA HEAD NXT BUF LV ca cb qlo qhi HBr dsc Ωf REDf mf hvf lv where
  hca := I.hca
  hcb := I.hcb
  hrec := fun p hp => by
    obtain ⟨a0, a1, a2, a3, a4, a5⟩ := I.hrec p hp
    rw [hk _ (Or.inr (by omega)), hk _ (Or.inr (by omega)), hk _ (Or.inr (by omega)),
      hk _ (Or.inr (by omega)), hk _ (Or.inr (by omega)), hk _ (Or.inr (by omega))]
    exact ⟨a0, a1, a2, a3, a4, a5⟩
  hLL := fun c hc => by
    have h := I.hLL c hc
    rw [hk _ (Or.inr (by omega))]
    refine Sr2lcpLL.congr _ _ (fun p hp => ?_) h
    exact hk _ (Or.inr (by omega))
  hD := fun p hp => by
    obtain ⟨d0, d1, d2, d3, d4⟩ := I.hD p hp
    have hdp := hd p hp
    have hrp := hr p hp
    have hbp := hb p hp
    refine ⟨?_, ?_, fun n hn => ?_, fun x hx => ?_, fun q h1 h2 => ?_⟩
    · rw [hk _ (Or.inr hdp)]; exact d0
    · rw [hk _ (Or.inr (by omega))]; exact d1
    · rw [hk _ (Or.inr (by omega))]; exact d2 n hn
    · rw [hk _ (Or.inr (by omega))]; exact d3 x hx
    · rw [hk _ (Or.inl (hl p hp q h1 h2))]; exact d4 q h1 h2
  hgeo := I.hgeo
  hΩ := I.hΩ
  hm := I.hm
  hv := I.hv
  hinj := I.hinj
  himg := I.himg
  bEA := I.bEA
  bH := I.bH
  bN := I.bN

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
# Hub planner stage E, pre-stage assembly 7 (`ModSr2Hub2PlanQCoreEGPreD7`)

Prefix `sr2h2qpd`. The need of the pre-stage: one polynomial `polyBound 70 17` bounds the word, the
cells (`ext + q + V + 21 + 10^18 (n + 3) + 2^(log n + 2)`) and the depth.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The pre-stage's need. -/
def sr2h2qpdNeed (ps : List ℕ) : Need where
  word := polyBound 70 17 ps
  cells := polyBound 70 17 ps
  depth := 8

theorem sr2h2qpd_need_poly : PolyNeedN sr2h2qpdNeed := by
  refine ⟨70, 17, fun ps => ⟨le_rfl, le_rfl, ?_⟩⟩
  show 8 ≤ polyBound 70 17 ps
  unfold polyBound
  have h1 : 1 ≤ (ps.map (· + 1)).prod ^ 17 := by
    apply Nat.one_le_pow
    apply List.prod_pos
    intro y hy; simp only [List.mem_map] at hy; obtain ⟨z, _, rfl⟩ := hy; omega
  have h2 : (2 : ℕ) ^ 70 = 1180591620717411303424 := by norm_num
  rw [h2]; nlinarith


set_option maxHeartbeats 4000000 in
/-- The numeric core of the need. -/
theorem sr2h2qpd_cells_le (n q K V : ℕ) (hn : 1000 ≤ n) (hq : q ≤ n ^ 17) (hV : V ≤ 64 * n ^ 2) :
    polyBound 8 5 [n, q, K] + q + V + 21 + 10 ^ 18 * (n + 3) + 2 ^ (Nat.log2 n + 2) ≤
      polyBound 70 17 [n, q, K] ∧ 2 * n ^ 17 + 100 ≤ polyBound 70 17 [n, q, K] := by
  unfold polyBound
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  set a := n + 1 with ha
  set b := q + 1 with hb
  set c := K + 1 with hc
  have h3 : 1 ≤ c := by omega
  have h2 : 1 ≤ b := by omega
  set X := a * (b * c) with hX
  have hXa : a ≤ X := by
    rw [hX]; nlinarith [Nat.mul_le_mul h2 h3]
  have hX1 : 1001 ≤ X := by omega
  have hY5 : X ^ 5 ≤ X ^ 17 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hY1 : X ≤ X ^ 17 := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 17 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hY2 : X ^ 2 ≤ X ^ 17 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hn17 : n ^ 17 ≤ X ^ 17 := Nat.pow_le_pow_left (by omega) 17
  have hn2 : n ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hlog : 2 ^ (Nat.log2 n + 2) ≤ 4 * n := by
    have := Nat.log2_self_le (show n ≠ 0 by omega)
    rw [pow_add]; omega
  have hq' : q ≤ X ^ 17 := by
    have : q ≤ n ^ 17 := hq
    omega
  have h70 : (2 : ℕ) ^ 70 = 1180591620717411303424 := by norm_num
  have h8 : (2 : ℕ) ^ 8 = 256 := by norm_num
  generalize X ^ 17 = Y at *
  generalize X ^ 5 = Z at *
  generalize X ^ 2 = W at *
  rw [h70, h8]
  constructor <;> nlinarith

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner stage E, pre-stage assembly 8 (`ModSr2Hub2PlanQCoreEGPreD8`)

Prefix `sr2h2qpd`. The post: from the RAM stage's post and the header, `Sr2h2qceFacts`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Post

variable {lim : Limits} {E : Sr2PlanEnv} {M : ℕ} {S : Sr2hpySel E sr2hrdD.rg M}
  {lst : List (Sr2lcEdge E.x.n E.x.n S.nSub)}

set_option maxHeartbeats 8000000 in
theorem sr2h2qpd_post {N0 : ℕ} {pn : List ℕ → Need} (Ok : Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 pn E)
    {TC BASE RB RC RD : ℕ} {μ : ℕ → ℤ}
    (G : Sr2h2qpdG lim E TC BASE RB RC RD μ lst.length S.Fr.F.nCls S.nSub)
    (hn : 1000 ≤ E.x.n) (hqw : 2 ^ E.w ≤ 16 * 2 ^ srQWinExp2 E.x.n)
    (hEd : (sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F).card ≤
      E.x.n ^ 2 * 2 ^ (Nat.log2 E.x.n * 38 / 100))
    (hetup : ∀ p (hp : p < lst.length), S.dat.lab.etup lst[p] < S.dat.lab.nT)
    (hLVb : E.csr.L_VAL + E.x.n * E.x.n * 2 ^ E.w ≤ RD) (hLV : G.LV = (E.csr.L_VAL : ℤ))
    {μ3 μ' : ℕ → ℤ} (hR : Sr2h2qpdR G μ3) (hH : G.lay.Hdr μ3 μ') :
    ∃ (EA HEAD NXT LV : ℕ) (ca cb qlo qhi HBr dsc Ωf REDf mf : ℕ → ℕ) (hvf : ℕ → ℕ → ℕ)
      (lv : ℕ → ℕ),
    μ' RD = ((sr2h2qpdFIN RD E.x.n E.x.q E.w lst.length S.Fr.F.nCls + 2 ^ E.w : ℕ) : ℤ) ∧
    μ' (RD + 1) = (S.Fr.F.nCls : ℤ) ∧ μ' (RD + 2) = ((2 ^ E.w : ℕ) : ℤ) ∧
    μ' (RD + 3) = (HEAD : ℤ) ∧ μ' (RD + 4) = (NXT : ℤ) ∧ μ' (RD + 5) = (EA : ℤ) ∧
    μ' (RD + 6) = (LV : ℤ) ∧ RD + 7 ≤ sr2h2qpdFIN RD E.x.n E.x.q E.w lst.length S.Fr.F.nCls ∧
    Sr2h2qegIn S lst μ' EA HEAD NXT (sr2h2qpdFIN RD E.x.n E.x.q E.w lst.length S.Fr.F.nCls) LV
      ca cb qlo qhi HBr dsc Ωf REDf mf hvf lv := by
  obtain ⟨μ2, hP2, C, Ed, P1, P2, P3, P4⟩ := hR
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, hk⟩ := hH
  have hq2 := Ok.hq
  have hfin := sr2h2qpd_fin_ge RD E.x.n E.x.q E.w lst.length S.Fr.F.nCls
  have hNpos : 0 < E.x.n := by omega
  have H := sr2h2qpm_dat Ok C Ed hn hqw hEd Ok.hLR
  obtain ⟨g3, g9, g10, g11⟩ := H.cw1_getD
  have hk1 : ∀ k, (k < 9 ∨ 12 ≤ k) → (sr2h2qpmCw1 S lst G.cw).getD k 0 = G.cw.getD k 0 :=
    fun k hk => sr2h2qerSetD_ne _ _ _ _ k hk
  have I := sr2h2qpm_egin Ok C Ed hn hqw hEd Ok.hLR hetup (CTX2 := sr2h2qpdCTX2 RD E.x.n E.x.q E.w)
    (EA := sr2h2qpdEA RD E.x.n E.x.q E.w) (DSC := sr2h2qpdDSC RD E.x.n E.x.q E.w lst.length)
    (HEAD := sr2h2qpdHEAD RD E.x.n E.x.q E.w lst.length)
    (NXT := sr2h2qpdNXT RD E.x.n E.x.q E.w lst.length S.Fr.F.nCls)
    (RED := sr2h2qpdRED RD E.x.n E.x.q E.w lst.length)
    (FIN := sr2h2qpdFIN RD E.x.n E.x.q E.w lst.length S.Fr.F.nCls) rfl rfl le_rfl
    (by omega) (by omega) (by rw [← hq2]; omega) (by omega) (by omega) (by omega) (by omega)
    le_rfl (by omega) P1 P2 P3 P4
  refine ⟨sr2h2qpdEA RD E.x.n E.x.q E.w, sr2h2qpdHEAD RD E.x.n E.x.q E.w lst.length,
    sr2h2qpdNXT RD E.x.n E.x.q E.w lst.length S.Fr.F.nCls, E.csr.L_VAL, sr2h2qpmCa S lst, sr2h2qpmCb S lst, sr2h2qpmQlo S lst,
    sr2h2qpmQhi S lst,
    (fun p => sr2h2qerHBrV S.sr2h2qpCls (sr2h2qpmCw1 S lst G.cw) (sr2h2qpmEr S lst p)),
    (fun p => (sr2h2qpmCw1 S lst G.cw).getD 16 0 + 2 * p),
    (fun p => sr2h2qerOmVal S.sr2h2qpCls (sr2h2qpmCw1 S lst G.cw) (sr2h2qpmEr S lst p)),
    (fun p => sr2h2qerRedV S.sr2h2qpCls (sr2h2qpmCw1 S lst G.cw) (sr2h2qpmEr S lst p)),
    (fun p => 2 ^ sr2h2qerRo S.sr2h2qpCls E.x.n E.w ((sr2h2qpmEr S lst p).getD 4 0)),
    sr2h2qpmHv S lst, (fun q => (μ3 (E.csr.L_VAL + q)).toNat), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0]; show (((sr2h2qpdFIN RD E.x.n E.x.q E.w lst.length S.Fr.F.nCls + E.x.q : ℕ)) : ℤ) = _
    rw [hq2]
  · exact h1
  · rw [h2]; show ((E.x.q : ℕ) : ℤ) = _; rw [hq2]
  · exact h3
  · exact h4
  · exact h5
  · rw [h6]; exact hLV
  · omega
  · refine sr2h2qpd_egin_keep I hk (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_
    · intro p hp
      show RD + 7 ≤ (sr2h2qpmCw1 S lst G.cw).getD 16 0 + 2 * p
      rw [hk1 16 (by omega)]
      show RD + 7 ≤ sr2h2qpdDSC RD E.x.n E.x.q E.w lst.length + 2 * p
      omega
    · intro p hp
      show RD + 7 ≤ sr2h2qerRedV S.sr2h2qpCls (sr2h2qpmCw1 S lst G.cw) (sr2h2qpmEr S lst p)
      unfold sr2h2qerRedV
      rw [hk1 8 (by omega)]
      show RD + 7 ≤ sr2h2qpdRED RD E.x.n E.x.q E.w lst.length + _
      omega
    · intro p hp
      show RD + 7 ≤ sr2h2qerHBrV S.sr2h2qpCls (sr2h2qpmCw1 S lst G.cw) (sr2h2qpmEr S lst p)
      unfold sr2h2qerHBrV
      rw [hk1 5 (by omega)]
      have h5' : G.cw.getD 5 0 = RD + 7 + 21 := rfl
      omega
    · intro p hp q hq1 hq2'
      have hidx := sr2h2qpm_idx_lt lst[p].1.isLt lst[p].2.1.isLt
      have hqhi : sr2h2qpmQhi S lst p ≤ E.csr.lOff (E.x.n * E.x.n) := by
        rw [sr2h2qpm_qhi_eq hp]; exact sr2h2qpm_lOff_mono E hidx le_rfl
      have hl := sr2h2qpm_lOff_le E (E.x.n * E.x.n) le_rfl
      have : q < E.x.n * E.x.n * 2 ^ E.w := by omega
      omega

end Post

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner stage E, pre-stage assembly 9 (`ModSr2Hub2PlanQCoreEGPreD9`)

Prefix `sr2h2qpd`. The run of the pre-stage body on the stage's context facts.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qpd_lst_card {E : Sr2PlanEnv} {M : ℕ} {S : Sr2hpySel E sr2hrdD.rg M}
    {lst : List (Sr2lcEdge E.x.n E.x.n S.nSub)} (hnd : lst.Nodup)
    (hset : lst.toFinset = sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F) :
    lst.length = (sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F).card := by
  rw [← hset, List.toFinset_card_of_nodup hnd]

theorem sr2h2qpd_two_pow_le {n : ℕ} (hn : 0 < n) : 2 ^ (Nat.log2 n * 38 / 100) ≤ n := by
  have h := Nat.log2_self_le (show n ≠ 0 by omega)
  exact le_trans (Nat.pow_le_pow_right (by norm_num) (show Nat.log2 n * 38 / 100 ≤ Nat.log2 n by omega)) h

/-- `Sr2h2qceFacts` for a selection `S`. -/
def Sr2h2qpdFacts {E : Sr2PlanEnv} {M : ℕ} (S : Sr2hpySel E sr2hrdD.rg M) (RD R1 : ℕ)
    (μ : ℕ → ℤ) : Prop :=
  ∃ (lst : List (Sr2lcEdge E.x.n E.x.n S.nSub)) (EA HEAD NXT LV : ℕ)
    (ca cb qlo qhi HBr dsc Ωf REDf mf : ℕ → ℕ) (hvf : ℕ → ℕ → ℕ) (lv : ℕ → ℕ),
    lst.Nodup ∧ lst.toFinset = sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F ∧
    μ RD = ((R1 + 2 ^ E.w : ℕ) : ℤ) ∧ μ (RD + 1) = (S.Fr.F.nCls : ℤ) ∧
    μ (RD + 2) = ((2 ^ E.w : ℕ) : ℤ) ∧ μ (RD + 3) = (HEAD : ℤ) ∧ μ (RD + 4) = (NXT : ℤ) ∧
    μ (RD + 5) = (EA : ℤ) ∧ μ (RD + 6) = (LV : ℤ) ∧ RD + 7 ≤ R1 ∧
    Sr2h2qegIn S lst μ EA HEAD NXT R1 LV ca cb qlo qhi HBr dsc Ωf REDf mf hvf lv


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner stage E, pre-stage assembly 10 (`ModSr2Hub2PlanQCoreEGPreD10`)

Prefix `sr2h2qpd`. The pre-stage body run on a selection `S`, in the limits with the memory cut at
the end of its data, and back in the full limits.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qpd_s0le (S0 FIN q V RD P8 P70 X Y sp : ℕ) (hS0 : S0 = FIN + q + V + 21)
    (hFIN : FIN ≤ RD + P8) (hcl : P8 + q + V + 21 + X + Y ≤ P70) (hN : RD + P70 ≤ sp) :
    S0 + X + Y ≤ sp := by omega

set_option maxHeartbeats 16000000 in
theorem sr2h2qpd_core {E : Sr2PlanEnv} {M : ℕ} {S : Sr2hpySel E sr2hrdD.rg M} {nPools : ℕ}
    {orig : Fin S.nSub → Fin nPools} {N0 : ℕ} {pn : List ℕ → Need}
    (Ok : Sr2PlanEnv.Ok N0 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 pn E)
    {Prog : Program} {o d POOL_IN BASE RA RB RC RD : ℕ} {p : ℕ → Fin nPools} {μ0 μ : ℕ → ℤ}
    (hAt : sr2hbAt Prog o (sr2h2qpCode o))
    (hpre : Sr2PlanCallPre E d nPools POOL_IN p μ0) (hBASE : E.PLAN_SCR ≤ BASE)
    (hbase : ∀ a < BASE, μ a = μ0 a) (hBA : BASE + 5 ≤ RA) (hAB : RA ≤ RB) (hBC : RB ≤ RC)
    (hCD : RC ≤ RD) (hnP : μ (BASE + 5) = (S.nSub : ℤ)) {SUB : ℕ}
    (hSUB : μ (BASE + 6) = (SUB : ℤ)) (hb6 : BASE + 6 < RA)
    (hSUBm : ∀ j : Fin E.x.n, μ (SUB + j.val) = ((S.sub j).val : ℤ)) (bSUB : SUB + E.x.n ≤ RA)
    (hlocC : Sr2h2qcLoc (Sr2h2qcFrmAt S.Fr RB) μ RB RC)
    (hlocD : Sr2h2qcLoc (Sr2h2qcLabAt S RC) μ RC RD)
    (hS : S.OK orig) (hlab : S.LabOK)
    (hn : 1000 ≤ E.x.n) (hM : 0 < M) (hMn : M ≤ E.x.n)
    (hqw : 2 ^ E.w ≤ 16 * 2 ^ srQWinExp2 E.x.n)
    (hEd : (sr2lcEdges (rootInstOfListInst E.x E.w) S.sub S.Fr.F).card ≤
      E.x.n ^ 2 * 2 ^ (Nat.log2 E.x.n * 38 / 100))
    (hNcls : S.Fr.F.nCls ≤ 64 * E.x.n ^ 2)
    (hN : (sr2h2qpdNeed [E.x.n, E.x.q, E.x.K]).Ok E.lim RD (d + 3)) :
    Meets E.lim Prog o (d + 3) [(E.ctx.TALLY_CTX : ℤ), (nPools : ℤ), (POOL_IN : ℤ), (BASE : ℤ),
      (RA : ℤ), (RB : ℤ), (RC : ℤ), (RD : ℤ)] μ (sr2plBudget (10 ^ 7) 1 (27 / 10) E.x.n)
      fun r μ' => ∃ R1 : ℕ, Sr2h2qcRet RD (polyBound 8 5 [E.x.n, E.x.q, E.x.K]) μ r μ' R1 ∧
        Sr2h2qpdFacts S RD R1 μ' := by
  have hq2 := Ok.hq
  have hnpos : 0 < E.x.n := by omega
  have hnS : 0 < S.nSub := Fin.pos (S.sub ⟨0, hnpos⟩)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    c19, c20, c21, c22, c23, c24, c25⟩ := Ok.hctx
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13⟩ := Ok.hcsrLay
  have hl1 := Ok.hl1
  have hl2 := Ok.hl2
  have hl3 := Ok.hl3
  have hl4 := Ok.hl4
  have hl5 := Ok.hl5
  have hl6 := Ok.hl6
  have hl7 := Ok.hl7
  have hTCB : E.ctx.TALLY_CTX + 32 ≤ BASE := by omega
  have hstat : ∀ a < E.ctx.TALLY_CTX + 32, μ a = E.μ2 a := fun a ha => by
    rw [hbase a (by omega)]; exact hpre.2.2.2.1 a ((Ok.hstat a).2 ha)
  obtain ⟨FRM, PCL, f0, f9, f10, hRBC, hF10, hPb, hT⟩ := sr2h2qpd_pcl hlocC hnpos hnS
  obtain ⟨EDG, CLS, nb, e0, e1, e2, hRC2, hEA, hbE, hbC, hnb1⟩ := sr2h2qpd_lab hlocD
  subst hnb1
  obtain ⟨lst, hnd, hset, hcnt, hrec, hCc, hCt⟩ := hEA
  have hcard := sr2h2qpd_lst_card hnd hset
  have hlen3 : lst.length ≤ E.x.n ^ 3 := by
    have h2 := sr2h2qpd_two_pow_le hnpos
    have : lst.length ≤ E.x.n ^ 2 * E.x.n := by
      rw [hcard]; exact le_trans hEd (Nat.mul_le_mul_left _ h2)
    calc lst.length ≤ E.x.n ^ 2 * E.x.n := this
      _ = E.x.n ^ 3 := by ring
  have hetup := sr2h2qpm_etup_lt hS hlab lst hset
  obtain ⟨hn1, hn2, hn3, hn4, hn5⟩ := sr2h2qpm_nums hn hqw
  have hwq : E.w + 1 ≤ E.x.q := by rw [hq2]; exact Nat.lt_two_pow_self
  have hqpos : 0 < E.x.q := by omega
  have hext := sr2h2qp_ext_le E.x.n E.x.q E.w lst.length S.Fr.F.nCls E.x.K hwq hlen3 (by omega)
  have hfe := sr2h2qpd_fin_eq RD E.x.n E.x.q E.w lst.length S.Fr.F.nCls
  have hfg := sr2h2qpd_fin_ge RD E.x.n E.x.q E.w lst.length S.Fr.F.nCls
  have hcl := (sr2h2qpd_cells_le E.x.n E.x.q E.x.K S.Fr.F.nCls hn (by omega) (by omega)).1
  have hcl2 := (sr2h2qpd_cells_le E.x.n E.x.q E.x.K S.Fr.F.nCls hn (by omega) (by omega)).2
  have hNc := hN.cells
  have hNw := hN.word
  have hNs := hN.space
  have hNd := hN.depth
  simp only [sr2h2qpdNeed] at hNc hNw hNd
  obtain ⟨S0, hS0⟩ : ∃ S0 : ℕ, S0 = sr2h2qpdFIN RD E.x.n E.x.q E.w lst.length S.Fr.F.nCls +
    E.x.q + S.Fr.F.nCls + 21 := ⟨_, rfl⟩
  have hFINle : sr2h2qpdFIN RD E.x.n E.x.q E.w lst.length S.Fr.F.nCls ≤
      RD + polyBound 8 5 [E.x.n, E.x.q, E.x.K] := by rw [hfe]; omega
  have hS0le : S0 + 10 ^ 18 * (E.x.n + 3) + 2 ^ (Nat.log2 E.x.n + 2) ≤ E.lim.space :=
    sr2h2qpd_s0le _ _ _ _ _ _ _ _ _ _ hS0 hFINle hcl hNc
  have hwordN : ((E.x.n ^ 17 : ℕ) : ℤ) ≤ E.lim.word := by
    have : E.x.n ^ 17 ≤ polyBound 70 17 [E.x.n, E.x.q, E.x.K] := by omega
    exact le_trans (by exact_mod_cast this) hNw
  have hword2N : ((2 * E.x.n ^ 17 : ℕ) : ℤ) ≤ E.lim.word := by
    have : 2 * E.x.n ^ 17 ≤ polyBound 70 17 [E.x.n, E.x.q, E.x.K] := by omega
    exact le_trans (by exact_mod_cast this) hNw
  have h100 : (100 : ℤ) ≤ E.lim.word := by
    have : 100 ≤ polyBound 70 17 [E.x.n, E.x.q, E.x.K] := by omega
    exact le_trans (by exact_mod_cast this) hNw
  obtain ⟨lim', hlim'⟩ : ∃ l : Limits, l = { E.lim with space := S0 } := ⟨_, rfl⟩
  have hsp' : lim'.space = S0 := by rw [hlim']
  have hwd' : lim'.word = E.lim.word := by rw [hlim']
  have hdp' : lim'.depth = E.lim.depth := by rw [hlim']
  have hStd' : Std lim' := by
    refine ⟨?_, ?_⟩
    · rw [hsp', hwd']
      have : S0 ≤ E.lim.space :=
        le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hS0le)
      exact le_trans (by exact_mod_cast this) hNs
    · rw [hwd']; exact h100
  have hW' : ((lim'.space + 10 ^ 18 * (E.x.n + 3) + 2 ^ (Nat.log2 E.x.n + 2) : ℕ) : ℤ) ≤
      lim'.word := by
    rw [hsp', hwd']
    exact le_trans (by exact_mod_cast hS0le) hNs
  have hword' : ((E.x.n ^ 17 : ℕ) : ℤ) ≤ lim'.word := by rw [hwd']; exact hwordN
  have hword2' : ((2 * E.x.n ^ 17 : ℕ) : ℤ) ≤ lim'.word := by rw [hwd']; exact hword2N
  have hnbW : ((1 : ℕ) : ℤ) ≤ lim'.word := by rw [hwd']; omega
  have hS0a : sr2h2qpdFIN RD E.x.n E.x.q E.w lst.length S.Fr.F.nCls + 21 ≤ S0 := by omega
  have hbE' := hbE lst.length hcnt
  have hnbM : sr2hplNB M E.x.n * M ≤ E.x.n ^ 17 := by
    have h1 := sr2hpl_nB_le_log hM E.x.n
    have h2 : Nat.log2 E.x.n < E.x.n :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.log2_self_le (by omega))
    have h3 : sr2hplNB M E.x.n * M ≤ E.x.n * E.x.n :=
      Nat.mul_le_mul (by omega) hMn
    have h4 : E.x.n * E.x.n ≤ E.x.n ^ 17 := by
      calc E.x.n * E.x.n = E.x.n ^ 2 := by ring
        _ ≤ E.x.n ^ 17 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  let G : Sr2h2qpdG lim' E E.ctx.TALLY_CTX BASE RB RC RD μ lst.length S.Fr.F.nCls S.nSub :=
    { EDG := EDG, CLS := CLS, nb := 1, FRM := FRM, PCL := PCL, LOFF := E.csr.L_OFF, SUB := SUB,
      HF := E.H_FULL, LV := (E.csr.L_VAL : ℤ)
      hn := by rw [hstat _ (by omega)]; exact c7
      hq := by rw [hstat _ (by omega)]; exact c8
      hw := by rw [hstat _ (by omega)]; exact c9
      hEDG := e0
      hCLS := e1
      hnb := e2
      hE := hcnt
      hFRM := f0
      hPCL := f10
      hV := f9
      hLOFF := by rw [hstat _ (by omega)]; exact c16
      hSUB := hSUB
      hnP := hnP
      hHF := by rw [hstat _ (by omega)]; exact c24
      hLV := by rw [hstat _ (by omega)]; exact c17
      aTC := by omega
      aRC := by rw [hsp']; omega
      aEDG := by rw [hsp']; omega
      aRB := by rw [hsp']; omega
      aFRM := by rw [hsp']; omega
      aBASE := by rw [hsp']; omega
      hsp := by rw [hsp']; omega
      hsp2 := by rw [hsp']; omega
      hnn := Nat.le_mul_of_pos_right _ hqpos
      hwb := by
        rw [hsp']
        have := Nat.le_mul_of_pos_right (3 * (E.w + 1)) hqpos
        omega }
  have hPCLm : ∀ (v : Fin E.x.n) (a : Fin S.nSub),
      μ (PCL + v.val * S.nSub + a.val) = ((S.Fr.F.cls (v, a)).val : ℤ) :=
    fun v a => hT μ (fun _ _ _ => rfl) v a
  have hW1 : (1 : ℤ) ≤ lim'.word := by rw [hwd']; omega
  have hclsW := sr2h2qpd_clsW S hW1 (by
    rw [hwd']; exact le_trans (by exact_mod_cast hnbM) hwordN)
  have Ed0 : Sr2h2qpmEdges S lim' μ RD G.cw lst :=
    ⟨hnd, hset, hcnt, hrec, hCc, hCt, hbE', hbC, by
      show sr2h2qpdDSC RD E.x.n E.x.q E.w lst.length + 2 * lst.length ≤ lim'.space
      rw [hsp']; omega, hclsW⟩
  have hPg := sr2h2qp_pg hAt
  have hFA := sr2h2qp_fa hAt
  have hdep : d + 3 + 8 ≤ lim'.depth := by rw [hdp']; exact hNd
  have hmid := sr2h2qpd_hmid Ok G rfl hStd' hW' hn hqw hword' hword2' hnbW rfl hstat hPCLm
    (by show PCL + E.x.n * S.nSub ≤ RD; omega) hSUBm (by show SUB + E.x.n ≤ RD; omega)
    (by show CLS < RD; omega) (by show EDG < RD; omega) Ed0 hEd hNcls hetup hPg.1 hPg.2
    (d := d + 3) (by omega)
  have hFull : ∀ (v j : Fin E.x.n) (δ : ZMod (2 ^ E.w)),
      μ (E.H_FULL + (v.val * E.x.n + j.val) * 2 ^ E.w + δ.val) =
        (srDemHist (rootInstOfListInst E.x E.w) (srRootEyMask E.x) E.w v j δ : ℤ) := by
    intro v j δ
    have hlt := sr2h2qp_hist_lt (n := E.x.n) (w := E.w) v j δ
    rw [hstat _ (by have : E.x.n * E.x.n * 2 ^ E.w = E.x.n * E.x.n * E.x.q := by rw [hq2]
                    omega)]
    have := Ok.hhist v j δ
    rw [hq2] at this
    exact this
  have hT : 3000 + sr2h2qerFATime (E.x.n * E.x.n) (2 ^ E.w) E.w +
      sr2h2qerST lst.length (sr2h2qerTC G.cw) (sr2h2qerTM G.cw) E.w (2 ^ E.w) S.Fr.F.nCls ≤
      sr2plBudget (10 ^ 7) 1 (27 / 10) E.x.n := by
    have := sr2h2qp_time_arith E.x.n lst.length (2 ^ E.w) E.w S.Fr.F.nCls 1 (by omega)
      (by rw [hcard]; exact hEd) hqw rfl hNcls (fun _ => le_rfl)
    unfold sr2plBudget
    rw [pow_one]
    have hST : sr2h2qerST lst.length (sr2h2qerTC G.cw) (sr2h2qerTM G.cw) E.w (2 ^ E.w)
        S.Fr.F.nCls = sr2h2qerST lst.length (sr2h2qerPreT E.x.n 1 + 6000 + 30 * E.w)
          (sr2h2qerPreT E.x.n 1 + 3300 + 60 * E.w) E.w (2 ^ E.w) S.Fr.F.nCls := rfl
    rw [hST]
    omega
  have hbm := sr2h2qp_body_meets (lim := lim') (P := Prog) (d := d + 3) (iFA := o + 34)
    (iF := o + 35) (iS := o + 1) (o := o) (nPools := nPools) (POOL_IN := POOL_IN) (RA := RA)
    G.lay hStd' (sr2h2qp_body hAt) hFA.1 hFA.2 (rootInstOfListInst E.x E.w) (srRootEyMask E.x)
    hq2 hFull (by show E.H_FULL + E.x.n * E.x.n * 2 ^ E.w ≤ RD
                  have : E.x.n * E.x.n * 2 ^ E.w = E.x.n * E.x.n * E.x.q := by rw [hq2]
                  omega)
    (by show ((E.x.n : ℕ) : ℤ) ≤ lim'.word
        exact le_trans (by exact_mod_cast hn1) hword')
    (by have h : 2 * 2 ^ E.w ≤ E.x.n ^ 17 := by omega
        show ((2 * 2 ^ E.w : ℕ) : ℤ) ≤ lim'.word
        exact le_trans (by exact_mod_cast h) hword')
    (by show ((E.w + 1 : ℕ) : ℤ) ≤ lim'.word
        exact le_trans (by exact_mod_cast (by omega : E.w + 1 ≤ E.x.n ^ 17)) hword')
    (by omega) (TS := sr2h2qerST lst.length (sr2h2qerTC G.cw) (sr2h2qerTM G.cw) E.w (2 ^ E.w)
      S.Fr.F.nCls) (R := Sr2h2qpdR G) hmid hT
  have hS0E : S0 ≤ E.lim.space :=
    le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hS0le)
  subst hlim'
  obtain ⟨body, hb, σ'', c', he', hc'', hq', -⟩ :=
    APSPResearch.Frontier.Meets.space_frame (S := S0) (lim := E.lim) hS0E hbm
  refine ⟨body, hb, σ'', c', he', hc'', ?_⟩
  obtain ⟨hr, μ2, μ3, hP2, hR3, hfr, hH⟩ := hq'
  have hLVb : E.csr.L_VAL + E.x.n * E.x.n * 2 ^ E.w ≤ RD := by
    have : E.x.n * E.x.n * 2 ^ E.w = E.x.n * E.x.n * E.x.q := by rw [hq2]
    omega
  have hfac := sr2h2qpd_post Ok G hn hqw hEd hetup hLVb rfl hR3 hH
  obtain ⟨EA, HEAD, NXT, LV, ca, cb, qlo, qhi, HBr, dsc, Ωf, REDf, mf, hvf, lv, f0', f1', f2',
    f3', f4', f5', f6', f7', fI⟩ := hfac
  refine ⟨sr2h2qpdFIN RD E.x.n E.x.q E.w lst.length S.Fr.F.nCls, ⟨hr, by omega, by omega, ?_⟩,
    lst, EA, HEAD, NXT, LV, ca, cb, qlo, qhi, HBr, dsc, Ωf, REDf, mf, hvf, lv, hnd, hset, f0', f1',
    f2', f3', f4', f5', f6', f7', fI⟩
  intro a ha
  have e1 : σ''.mem a = μ3 a := hH.2.2.2.2.2.2.2 a (Or.inl ha)
  have e2 : μ3 a = μ2 a := hfr a (by show a < sr2h2qpdCTX2 RD E.x.n E.x.q E.w; omega)
  have e3 : μ2 a = μ a := hP2.2.1 a (Or.inl (by show a < RD + 7; omega))
  rw [e1, e2, e3]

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
# Hub planner core, stage D1: the pass times (`ModSr2Hub2PlanQCoreDEdPtBU`)

Prefix `sr2h2qdptb`. `PassT m d NX NC ≤ NC · NX · (CodeT m d + 120 d + 80 m + 330)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qdptb_pass_le (m d NX NC : ℕ) (hX : 1 ≤ NX) (hC : 1 ≤ NC) :
    sr2lakptPassT m d NX NC ≤ NC * NX * (sr2lakptCodeT m d + 120 * d + 80 * m + 330) := by
  unfold sr2lakptPassT sr2lakptScanT sr2lakqnIncT
  generalize sr2lakptCodeT m d = C
  have hP : 1 ≤ NC * NX := Nat.one_le_iff_ne_zero.2 (by positivity)
  have e1 : 20 * m + 40 ≤ NC * NX * (20 * m + 40) := Nat.le_mul_of_pos_left _ hP
  have e2 : NC * (20 * d + 40) ≤ NC * NX * (20 * d + 40) := by
    have : NC ≤ NC * NX := Nat.le_mul_of_pos_right _ hX
    exact Nat.mul_le_mul_right _ this
  have e3 : NC * (60 * m + 20 + 110) ≤ NC * NX * (60 * m + 20 + 110) := by
    have : NC ≤ NC * NX := Nat.le_mul_of_pos_right _ hX
    exact Nat.mul_le_mul_right _ this
  have e4 : NC * (NX * (C + 100 * d + 120)) = NC * NX * (C + 100 * d + 120) := by ring
  nlinarith

section Heavy

variable {M : ℕ} {cP : Sr2lakLay → ℕ → List Stmt} {TP DP WP : ℕ → ℕ → ℕ → Sr2lakLay → ℕ}

theorem sr2h2qdptb_Q (hM : 0 < M) (m d : ℕ → ℕ) (hm : Sr2h2qdxB 0 m) (hd : Sr2h2qdxB 0 d) :
    Sr2h2qdxB 0 fun n => sr2lakptCodeT (m n) (d n) + 120 * d n + 80 * m n + 330 := by
  unfold sr2lakptCodeT; rtt

theorem sr2h2qdptb_TC (hM : 0 < M) :
    Sr2h2qdxB 46 fun n => sr2lakptCTC (sr2hrdLay M n) := by
  have hNC := sr2h2qdptb_NCF hM
  have hNX := sr2h2qdptb_NX hM
  have hNN : Sr2h2qdxB 46 fun n => 2 ^ (17 * (sr2hrdLay M n).mF) * 17 ^ (sr2hrdLay M n).dX :=
    sr2h2qdx_mul hNC hNX
  have hQ := sr2h2qdptb_Q hM _ _ (sr2h2qdptb_rmF hM) (sr2h2qdptb_rdX hM)
  have := sr2h2qdptb_rmF hM; have := sr2h2qdptb_rdX hM; have := sr2h2qdptb_rR hM
  refine sr2h2qdx_le (g := fun n => sr2lakptMtNT (sr2lakptCR (sr2hrdLay M n)) +
    sr2lakptNegT ((sr2hrdLay M n).mF * (sr2hrdLay M n).dX) + (sr2lakptMtT + sr2lakptRotT +
    sr2lakptFillT (sr2hrdLay M n).dX + sr2lakptFillT (sr2hrdLay M n).mF +
    2 ^ (17 * (sr2hrdLay M n).mF) * 17 ^ (sr2hrdLay M n).dX *
      (sr2lakptCodeT (sr2hrdLay M n).mF (sr2hrdLay M n).dX + 120 * (sr2hrdLay M n).dX +
        80 * (sr2hrdLay M n).mF + 330) + 200) + 100 +
    sr2lakptRkT (2 ^ (17 * (sr2hrdLay M n).mF)) + 200) ?_ fun n _ => ?_
  · unfold sr2lakptMtNT sr2lakptNegT sr2lakptFillT sr2lakptRkT
    have := sr2h2qdx_mono hNC (show 40 ≤ 46 by norm_num)
    rtt
  · have h := sr2h2qdptb_pass_le (sr2hrdLay M n).mF (sr2hrdLay M n).dX (17 ^ (sr2hrdLay M n).dX)
      (2 ^ (17 * (sr2hrdLay M n).mF)) (Nat.one_le_pow _ _ (by norm_num))
      (Nat.one_le_two_pow)
    unfold sr2lakptCTC sr2lakptFxT sr2lakptTPT sr2lakptCNF
    omega

theorem sr2h2qdptb_TK (hM : 0 < M) :
    Sr2h2qdxB 130 fun n => sr2lakptKyTK (sr2hrdLay M n) := by
  have hNC := sr2h2qdptb_NCO hM
  have hL := sr2h2qdptb_ld2 hNC hNC
  have := sr2h2qdptb_rmO hM; have := sr2h2qdptb_rnB hM; have := sr2h2qdptb_rnTy hM
  have e : ∀ n, (2 ^ 17) ^ (sr2hrdLay M n).mO = 2 ^ (17 * (sr2hrdLay M n).mO) := fun n => by
    rw [← pow_mul]
  unfold sr2lakptKyTK sr2lakrfxT sr2lakptKyT sr2lakptKyBT sr2lakptKyL sr2lakptLnK
  simp only [e, sr2h2qdptb_tys, Finset.sum_const, Finset.card_range, smul_eq_mul, sr2h2qdz_nTy]
  rtt

theorem sr2h2qdptb_Ox (hM : 0 < M) :
    Sr2h2qdxB 143 fun n => sr2lakptOxT (sr2hrdLay M n) (sr2lakptCR (sr2hrdLay M n))
      (17 ^ (sr2hrdLay M n).dZ) (2 ^ (17 * (sr2hrdLay M n).mO)) := by
  have hNC := sr2h2qdptb_NCO hM
  have hNX := sr2h2qdptb_NZ hM
  have hNN : Sr2h2qdxB 143 fun n => 2 ^ (17 * (sr2hrdLay M n).mO) * 17 ^ (sr2hrdLay M n).dZ :=
    sr2h2qdx_mul hNC hNX
  have hQ := sr2h2qdptb_Q hM _ _ (sr2h2qdptb_rmO hM) (sr2h2qdptb_rdZ hM)
  have := sr2h2qdptb_rmO hM; have := sr2h2qdptb_rdZ hM; have := sr2h2qdptb_rR hM
  have := sr2h2qdptb_rnTy hM
  refine sr2h2qdx_le (g := fun n => sr2lkrf2T (sr2hrdLay M n).mO 1 (sr2hrdLay M n).dZ
    (sr2lakptNoT (sr2hrdLay M n) (sr2lakptCR (sr2hrdLay M n))) +
    (sr2lakptMtT + sr2lakptRotT + sr2lakptFillT (sr2hrdLay M n).dZ +
    sr2lakptFillT (sr2hrdLay M n).mO +
    2 ^ (17 * (sr2hrdLay M n).mO) * 17 ^ (sr2hrdLay M n).dZ *
      (sr2lakptCodeT (sr2hrdLay M n).mO (sr2hrdLay M n).dZ + 120 * (sr2hrdLay M n).dZ +
        80 * (sr2hrdLay M n).mO + 330) + 200) + 100) ?_ fun n _ => ?_
  · unfold sr2lkrf2T sr2lakrfxT sr2lakptNoT sr2lakptNoK sr2lakptLQ sr2lakptLC sr2lakptLR
      sr2lakptFillT
    simp only [sr2h2qdptb_tys, Finset.sum_const, Finset.card_range, smul_eq_mul, sr2h2qdz_nTy]
    rtt
  · have h := sr2h2qdptb_pass_le (sr2hrdLay M n).mO (sr2hrdLay M n).dZ (17 ^ (sr2hrdLay M n).dZ)
      (2 ^ (17 * (sr2hrdLay M n).mO)) (Nat.one_le_pow _ _ (by norm_num))
      (Nat.one_le_two_pow)
    unfold sr2lakptOxT sr2lakptTPT
    omega

theorem sr2h2qdptb_TD (hM : 0 < M) :
    Sr2h2qdxB 143 fun n => sr2lakptCTD (sr2lakptHX cP TP DP WP) (sr2hrdLay M n) := by
  have h1 := sr2h2qdptb_Ox hM
  have h2 := sr2h2qdx_mono (sr2h2qdptb_TK hM) (show 130 ≤ 143 by norm_num)
  have hNC := sr2h2qdx_mono (sr2h2qdptb_NCO hM) (show 130 ≤ 143 by norm_num)
  unfold sr2lakptCTD sr2lakptRbT sr2lakptCNO
  simp only [sr2lakptHX]
  rtt

end Heavy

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
# Stage C1, the root frame: the body time (`ModSr2Hub2PlanQCoreCFrTm`)

Prefix `sr2h2qccf`. `sr2h2qccf_bodyT_le`: the body time `sr2h2qccfBodyT` with the layout and top call
times is within `sr2plBudget C k (27/10) n`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qccf_LdT_rate {f g : ℕ → ℕ} {p q : ℕ} (hf : Sr2h2qdxB p f) (hg : Sr2h2qdxB q g) :
    Sr2h2qdxB 0 fun n => sr2lnkrexmLdT (f n) (g n) := by
  have lf := sr2h2qdx_log2 hf
  have lg := sr2h2qdx_log2 hg
  have h : Sr2h2qdxB 0 fun n => 400 + 30 * (Nat.log2 (f n) + 1) + 35 + 30 * (Nat.log2 (g n) + 1) + 35 +
      ((Nat.log2 (f n) + 1) + 1) * (30 * (Nat.log2 (f n) + 1) + 700) :=
    sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_const 0 400)
      (sr2h2qdx_smul 30 lf)) (sr2h2qdx_const 0 35)) (sr2h2qdx_smul 30 lg)) (sr2h2qdx_const 0 35))
      (sr2h2qdx_mul0 (sr2h2qdx_add lf (sr2h2qdx_const 0 1))
        (sr2h2qdx_add (sr2h2qdx_smul 30 lf) (sr2h2qdx_const 0 700)))
  refine sr2h2qdx_le h fun n hn => ?_
  unfold sr2lnkrexmLdT srLog2Steps
  have a := Nat.zero_le (Nat.log2 (f n))
  nlinarith


theorem sr2h2qccf_Sx_mono {N N' m m' : ℕ} (hN : N ≤ N') (hm : m ≤ m') :
    sr2lakrfxT N (sr2h2qccfMET N m) ≤ sr2lakrfxT N' (sr2h2qccfMET N' m') := by
  unfold sr2lakrfxT sr2h2qccfMET sr2lnkrexmLdT srLog2Steps
  have a : Nat.log2 N ≤ Nat.log2 N' := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right hN
  have b : Nat.log2 m ≤ Nat.log2 m' := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right hm
  gcongr

theorem sr2h2qccf_Sx_rate {f g : ℕ → ℕ} {p q : ℕ} (hf : Sr2h2qdxB p f) (hg : Sr2h2qdxB q g) :
    Sr2h2qdxB p fun n => sr2lakrfxT (f n) (sr2h2qccfMET (f n) (g n)) := by
  have h := sr2h2qdx_add (sr2h2qdx_mul0 hf (sr2h2qdx_add (sr2h2qdx_add (sr2h2qccf_LdT_rate hf hg)
    (sr2h2qdx_const 0 2000)) (sr2h2qdx_const 0 120))) (sr2h2qdx_const p 10)
  refine sr2h2qdx_le h fun n hn => ?_
  unfold sr2lakrfxT sr2h2qccfMET
  omega

/-- The non-top part of the time, at the worst case `s = 64 n`, `J = 64 n²`. -/
def sr2h2qccfFo (cB n : ℕ) : ℕ :=
  (30 * Nat.log2 n + 35) + (30 * Nat.log2 n + 35) + (30 * Nat.log2 n + 30) +
    sr2lakrfxT (64 * n * n) (sr2h2qccfMET (64 * n * n) (64 * n)) +
    cB * (65 * n + 1) * (Nat.log2 n + 1) + (30 * (Nat.log2 n + 1) + 35) + 10 +
    sr2lakrfxT (n * n) (sr2h2qccfMET (n * n) n) + 260 + 140 + 3000

theorem sr2h2qccfFo_rate (cB : ℕ) : Sr2h2qdxB 200 (sr2h2qccfFo cB) := by
  have L0 : Sr2h2qdxB 200 fun n => Nat.log2 n + 1 := sr2h2qdx_mono (sr2h2qdx_log 0) (by norm_num)
  have nn : Sr2h2qdxB 200 fun n => n * n := by simpa using sr2h2qdx_mul sr2h2qdx_id sr2h2qdx_id
  have n1 : Sr2h2qdxB 200 fun n => 64 * n * n := by
    simpa [mul_assoc] using sr2h2qdx_smul 64 nn
  have n64 : Sr2h2qdxB 200 fun n => 64 * n := sr2h2qdx_mono (sr2h2qdx_smul 64 sr2h2qdx_id) (by norm_num)
  have s1 := sr2h2qccf_Sx_rate n1 n64
  have s2 := sr2h2qccf_Sx_rate nn sr2h2qdx_id
  have tl : Sr2h2qdxB 200 fun n => cB * (65 * n + 1) * (Nat.log2 n + 1) := by
    have := sr2h2qdx_mul (sr2h2qdx_smul cB (sr2h2qdx_add (sr2h2qdx_smul 65 sr2h2qdx_id)
      (sr2h2qdx_const 100 1))) (sr2h2qdx_log 0)
    exact sr2h2qdx_mono (by simpa [mul_assoc] using this) (by norm_num)
  have h := sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add
    (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add
    (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_const 200 35) (sr2h2qdx_smul 30 L0)) (sr2h2qdx_const 200 35)) (sr2h2qdx_smul 30 L0))
    (sr2h2qdx_const 200 30)) (sr2h2qdx_smul 30 L0)) s1) tl) (sr2h2qdx_const 200 35)) (sr2h2qdx_smul 30 L0)) (sr2h2qdx_const 200 10)) s2)
    (sr2h2qdx_const 200 400)) (sr2h2qdx_const 200 3000)
  refine sr2h2qdx_le h fun n hn => ?_
  unfold sr2h2qccfFo
  have := Nat.zero_le (Nat.log2 n)
  omega

theorem sr2h2qccf_pow_le (n : ℕ) (hn : 0 < n) : 2 ^ (Nat.log2 n * 799647887 / 2500000000) ≤ n :=
  le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.log2_self_le (by omega))

theorem sr2h2qccf_bodyT_le (cB : ℕ) : ∃ C1 k1 : ℕ, ∀ Ct kt n s TL TT nB Kc : ℕ, 0 < n →
    s ≤ 64 * n → TL ≤ cB * (n + s + 1) * (Nat.log2 n + 1) ^ 1 →
    TT ≤ sr2plBudget Ct kt (27 / 10) n → nB ≤ Nat.log2 n + 1 →
    sr2h2qccfBodyT n s Kc nB TL TT ≤ sr2plBudget (C1 + Ct) (max k1 kt) (27 / 10) n := by
  obtain ⟨C1, k1, h1⟩ := sr2h2qdx_budget (sr2h2qccfFo_rate cB) (by norm_num)
  refine ⟨C1, k1, fun Ct kt n s TL TT nB Kc hn hs hTL hTT hnB => ?_⟩
  have hp := sr2h2qccf_pow_le n hn
  have hq : Nat.log2 n * 799647887 / 2500000000 ≤ Nat.log2 n := by omega
  have hX := sr2h2qccf_Sx_mono (N := 2 ^ (Nat.log2 n * 799647887 / 2500000000) * s)
    (N' := 64 * n * n) (m := s) (m' := 64 * n)
    (by calc _ ≤ n * (64 * n) := Nat.mul_le_mul hp hs
        _ = _ := by ring) hs
  have hF : sr2h2qccfBodyT n s Kc nB TL TT ≤ sr2h2qccfFo cB n + TT := by
    unfold sr2h2qccfBodyT sr2h2qccfFo srLog2Steps srDivNatSteps sr2crCopySteps
    have d1 : Nat.log2 n * 799647887 / 2500000000 ≤ Nat.log2 n := hq
    have d2 : nB / Kc ≤ nB := Nat.div_le_self _ _
    have d3 : cB * (n + s + 1) * (Nat.log2 n + 1) ^ 1 ≤ cB * (65 * n + 1) * (Nat.log2 n + 1) := by
      rw [pow_one]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    omega
  have hb := sr2h2qc_bud_add C1 Ct (max k1 kt) (27 / 10) n
  have m1 := sr2h2qc_bud_mono (C := C1) (k := k1) (k' := max k1 kt) (e := 27 / 10) (e' := 27 / 10) n
    (le_max_left _ _) (by norm_num) le_rfl
  have m2 := sr2h2qc_bud_mono (C := Ct) (k := kt) (k' := max k1 kt) (e := 27 / 10) (e' := 27 / 10) n
    (le_max_right _ _) (by norm_num) le_rfl
  have := h1 n hn
  omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Stage C1, the root frame: the polynomial need (`ModSr2Hub2PlanQCoreCFrNd`)

Prefix `sr2h2qccf`. The cell, word and extent functions of `(n, s)`, polynomial in the class
`sr2h2qdptbP` (`≤ A (n+1)^e` for `s ≤ 64 n`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The layout writer's word / cell need in the class `sr2h2qdptbP`. -/
theorem sr2h2qccf_Bl_pb {M : ℕ} (hM : 0 < M) :
    sr2h2qdptbP (fun n s => (sr2h2qcBlNeed M [n, s]).word) ∧
    sr2h2qdptbP (fun n s => (sr2h2qcBlNeed M [n, s]).cells) := by
  obtain ⟨s0, k0, hb⟩ := sr2h2qdn_dbl (sr2h2qcBl_need_poly hM)
  have key : ∀ x : ℕ, polyBound s0 k0 [x] = 2 ^ s0 * (x + 1) ^ k0 := fun x => by
    simp [polyBound]
  refine ⟨⟨2 ^ s0, k0, fun n s hs => ?_⟩, ⟨2 ^ s0, k0, fun n s hs => ?_⟩⟩
  · have h1 := (sr2h2qdn_lay_mono M n hs).1
    have h2 := (hb [n]).1
    simp only [List.getD_cons_zero] at h2
    rw [key] at h2
    exact h1.trans h2
  · have h1 := (sr2h2qdn_lay_mono M n hs).2.1
    have h2 := (hb [n]).2.1
    simp only [List.getD_cons_zero] at h2
    rw [key] at h2
    exact h1.trans h2

/-- Constant parts of the scratch. -/
noncomputable def sr2h2qccfDD : ℕ := 10 + sr2lnkrexDep sr2h2qccfPE + sr2lnkrexDep sr2h2qccfME

/-- The space of the frame region `[RB + 3, PB)`. -/
noncomputable def sr2h2qccfFX (M n s : ℕ) : ℕ :=
  100 + sr2h2qccfkCm M + 3 * (n * s) + n * (n * s) + n * s + 18 * (sr2hrdLay M n).nB + n * n

/-- The cell need. -/
noncomputable def sr2h2qccfFC (M AX eX c0 n s : ℕ) : ℕ :=
  sr2h2qccfFX M n s + sr2h2qccfDD + sr2h2qccfnQT M AX eX n s + (sr2h2qcBlNeed M [n, s]).cells +
    2 ^ c0 * n

/-- The word need. -/
noncomputable def sr2h2qccfFW (M n s : ℕ) : ℕ :=
  2 * n + (2500000000 + 799647887 + 100 + sr2h2qccfkCm M + sr2hplKc M) + (sr2hrdLay M n).nB +
    16 * (n * n + n + 2) + 16 * (n * s + s + 2) + n * 799647887 + n +
    (sr2h2qcBlNeed M [n, s]).word

theorem sr2h2qccf_fx_pb {M : ℕ} (hM : 0 < M) : sr2h2qdptbP (sr2h2qccfFX M) := by
  have a1 := sr2h2qdptb_nB (M := M) hM
  unfold sr2h2qccfFX
  pbt

theorem sr2h2qccf_fc_pb {M : ℕ} (hM : 0 < M) (AX eX c0 : ℕ) :
    sr2h2qdptbP (sr2h2qccfFC M AX eX c0) := by
  have a0 := sr2h2qccf_fx_pb hM
  have a1 := sr2h2qccfn_QT_pb hM AX eX
  have a2 := (sr2h2qccf_Bl_pb hM).2
  unfold sr2h2qccfFC
  pbt

theorem sr2h2qccf_fw_pb {M : ℕ} (hM : 0 < M) : sr2h2qdptbP (sr2h2qccfFW M) := by
  have a1 := sr2h2qdptb_nB (M := M) hM
  have a2 := (sr2h2qccf_Bl_pb hM).1
  unfold sr2h2qccfFW
  pbt

theorem sr2h2qccfn_Qs_mono (M n s XQ : ℕ) {J J' : ℕ} (h : J ≤ J') :
    sr2h2qccfnQs M n s J XQ ≤ sr2h2qccfnQs M n s J' XQ := by
  unfold sr2h2qccfnQs sr2h2qccfnPGD sr2h2qccfnV
  gcongr

theorem sr2h2qccfn_Qw_mono (M n s XQ : ℕ) {J J' : ℕ} (h : J ≤ J') :
    sr2h2qccfnQw M n s J XQ ≤ sr2h2qccfnQw M n s J' XQ := by
  unfold sr2h2qccfnQw sr2h2qccfnV
  gcongr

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
# `sr2lake2_fr` (D): `Sr2lakrfdHAt` from the instance bounds (`ModSr2LayAffineKindRamFrDoneH9`)

Prefix `sr2lakrfdH`. The constant fields of `Sr2lakrfdHAt` are discharged from `sr2lakrfdHKc`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

theorem sr2lakrfdH_at {X : Sr2lakptExt} {lay : Sr2lakLay} {M SM : ℕ} {φ : Sr2lakDig lay}
    {numR numJ nP : ℕ} {π : Fin numJ → Fin nP} {M0 Bk Rr RI MDm Bi mi GG : ℕ}
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) (hnB1 : 1 ≤ lay.nB)
    (hKK : ∀ g < (sr2lagGrp φ).length, sr2lagKK φ g ≤ Bk)
    (hM0 : sr2lakrfdHKc lay M SM Bk Rr RI MDm Bi mi GG ≤ M0)
    (nB : lay.nB ≤ M0) (t : lay.t ≤ M0) (G : (sr2lagGrp φ).length ≤ M0) (numJ_le : numJ ≤ M0)
    (nnB : lay.nB * (lay.nB + 1) ≤ M0) (tnn : lay.t * lay.nB * lay.nB ≤ M0)
    (tG : lay.t * (sr2lagGrp φ).length ≤ M0) (nRnP : numR * nP ≤ M0) (nRnJ : numR * numJ ≤ M0)
    (nRnPtG : numR * nP * (lay.t * (sr2lagGrp φ).length) ≤ M0)
    (nRnJtG : numR * numJ * (lay.t * (sr2lagGrp φ).length) ≤ M0)
    (nRnPnB : numR * nP * lay.nB ≤ M0) (nRnPdX : numR * nP * lay.dX ≤ M0)
    (nRnPdZ : numR * nP * lay.dZ ≤ M0)
    (R1 : lay.nTy * SM + lay.nB + lay.t ≤ M0)
    (R2 : (lay.nTy * SM + lay.nB + lay.t) * (lay.nTy * SM + lay.nB + lay.t) ≤ M0)
    (phiL : (sr2lakrftF M φ numR π).Φ.length ≤ M0)
    (cells : sr2lakptCCells X numR nP numJ lay ≤ M0)
    (cword : sr2lakptCWord X numR nP numJ lay ≤ M0) :
    Sr2lakrfdHAt (numR := numR) X lay M SM φ π M0
      (sr2lakrfdHKc lay M SM Bk Rr RI MDm Bi mi GG) := by
  have hK := hM0
  have hSY := sr2lakrfdH_Ybf φ hty hnB1 nP
  have hSK := sr2lakrfdH_Kbf φ hty hnB1 nP
  have hdv := sr2lakrfdH_dv_le (sr2lakrfyRsA lay SM) (sr2lakrfyAbA lay SM)
  have hKc100 : 100 ≤ sr2lakrfdHKc lay M SM Bk Rr RI MDm Bi mi GG := by
    unfold sr2lakrfdHKc; omega
  have hKe : sr2lakrfdHKc lay M SM Bk Rr RI MDm Bi mi GG = _ := rfl
  refine {
    m100 := by omega
    hK := hK
    nB := nB
    t := t
    G := G
    numJ_le := numJ_le
    nnB := nnB
    tnn := tnn
    tG := tG
    nRnP := nRnP
    nRnJ := nRnJ
    nRnPtG := nRnPtG
    nRnJtG := nRnJtG
    nRnPnB := nRnPnB
    nRnPdX := nRnPdX
    nRnPdZ := nRnPdZ
    R1 := R1
    R2 := R2
    phiL := phiL
    DKb := ?_
    cells := cells
    cword := cword
    Ybf := fun x _ => (hSY x).trans (by unfold sr2lakrfdHKc at hK; omega)
    c1 := by unfold sr2lakrfdHKc; omega
    cD := by unfold sr2lakrfdHKc; omega
    cD3 := by unfold sr2lakrfdHKc; omega
    cY0 := by unfold sr2lakrfdHKc; omega
    cY1 := by unfold sr2lakrfdHKc; omega
    cY2 := by unfold sr2lakrfdHKc; omega
    cEGd := by unfold sr2lakrfdHKc; omega
    cEHd := by unfold sr2lakrfdHKc; omega
    cEPhi := by unfold sr2lakrfdHKc; omega
    cAb := ⟨fun x hx => (List.le_sum_of_mem hx).trans (by unfold sr2lakrfdHKc; omega),
      by unfold sr2lakrfdHKc; omega⟩
    cY0l := ⟨fun x hx => (List.le_sum_of_mem hx).trans (by unfold sr2lakrfdHKc; omega),
      by unfold sr2lakrfdHKc; omega⟩
    cK0 := ⟨fun x hx => (List.le_sum_of_mem hx).trans (by unfold sr2lakrfdHKc; omega),
      by unfold sr2lakrfdHKc; omega⟩
    cKbf := fun x _ => (hSK x).trans (by unfold sr2lakrfdHKc; omega)
    cKK := fun g hg => (hKK g hg).trans (by unfold sr2lakrfdHKc; omega)
    cM := by unfold sr2lakrfdHKc; omega
    cAbS := by unfold sr2lakrfdHKc; omega
    cBw := by unfold sr2lakrfdHKc; omega
    cRr := by unfold sr2lakrfdHKc; omega }
  intro k hk g hg
  have h1 := hdv k (sr2lakrfyGrc φ SM g)
  have h2 : sr2lakrfyDv (sr2lakrfyRsA lay SM) (sr2lakrfyAbA lay SM) k (sr2lakrfyGrc φ SM g) ^
      sr2lagKK φ g ≤ (sr2lkrfrM (sr2lakrfyRsA lay SM) + 1 + (sr2lakrfyAbA lay SM).sum) ^ Bk :=
    (Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right (by omega) (hKK g hg))
  refine h2.trans (le_trans ?_ hM0)
  unfold sr2lakrfdHKc; omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# `sr2lake2_fr` (D): products of linear atoms (`ModSr2LayAffineKindRamFrDoneH10`)

Prefix `sr2lakrfdH`. Pure arithmetic: if the linear atoms are at most `W ≥ 1`, every product of
the shapes of `Sr2lakrfdHAt` is at most `W^4`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lakrfdH_mulle {W a b i j : ℕ} (ha : a ≤ W ^ i) (hb : b ≤ W ^ j) :
    a * b ≤ W ^ (i + j) := by
  rw [pow_add]; exact Nat.mul_le_mul ha hb

theorem sr2lakrfdH_powle {W i k : ℕ} (hW : 1 ≤ W) (hik : i ≤ k) {a : ℕ} (ha : a ≤ W ^ i) :
    a ≤ W ^ k := ha.trans (Nat.pow_le_pow_right hW hik)

theorem sr2lakrfdH_lin {W a : ℕ} (h : a ≤ W) : a ≤ W ^ 1 := by simpa using h

theorem sr2lakrfdH_prods {W nB t G numR numJ nP dX dZ R : ℕ} (hW : 1 ≤ W)
    (hnB : nB + 1 ≤ W) (ht : t ≤ W) (hG : G ≤ W) (hR : numR ≤ W) (hJ : numJ ≤ W) (hP : nP ≤ W)
    (hdX : dX ≤ W) (hdZ : dZ ≤ W) (hRR : R ≤ W) :
    nB * (nB + 1) ≤ W ^ 4 ∧ t * nB * nB ≤ W ^ 4 ∧ t * G ≤ W ^ 4 ∧ numR * nP ≤ W ^ 4 ∧
    numR * numJ ≤ W ^ 4 ∧ numR * nP * (t * G) ≤ W ^ 4 ∧ numR * numJ * (t * G) ≤ W ^ 4 ∧
    numR * nP * nB ≤ W ^ 4 ∧ numR * nP * dX ≤ W ^ 4 ∧ numR * nP * dZ ≤ W ^ 4 ∧ R * R ≤ W ^ 4 := by
  have hn : nB ≤ W := by omega
  have l := fun {a : ℕ} (h : a ≤ W) => sr2lakrfdH_lin h
  have m11 := fun {a b : ℕ} (ha : a ≤ W) (hb : b ≤ W) => sr2lakrfdH_mulle (l ha) (l hb)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact sr2lakrfdH_powle hW (by norm_num) (m11 hn hnB)
  · exact sr2lakrfdH_powle hW (by norm_num) (sr2lakrfdH_mulle (m11 ht hn) (l hn))
  · exact sr2lakrfdH_powle hW (by norm_num) (m11 ht hG)
  · exact sr2lakrfdH_powle hW (by norm_num) (m11 hR hP)
  · exact sr2lakrfdH_powle hW (by norm_num) (m11 hR hJ)
  · exact sr2lakrfdH_mulle (m11 hR hP) (m11 ht hG)
  · exact sr2lakrfdH_mulle (m11 hR hJ) (m11 ht hG)
  · exact sr2lakrfdH_powle hW (by norm_num) (sr2lakrfdH_mulle (m11 hR hP) (l hn))
  · exact sr2lakrfdH_powle hW (by norm_num) (sr2lakrfdH_mulle (m11 hR hP) (l hdX))
  · exact sr2lakrfdH_powle hW (by norm_num) (sr2lakrfdH_mulle (m11 hR hP) (l hdZ))
  · exact sr2lakrfdH_powle hW (by norm_num) (m11 hRR hRR)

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
# `sr2lake2_fr` (D): `Sr2lakrfdHAt` from linear facts (`ModSr2LayAffineKindRamFrDoneH11`)

Prefix `sr2lakrfdH`. With `M0 = Kb · W^4 · Z + Cp`: the linear facts `≤ W` give every atom.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The master bound. -/
def sr2lakrfdHM0 (Kb W Z Cp : ℕ) : ℕ := Kb * W ^ 4 * Z + Cp

theorem sr2lakrfdH_W4_le {Kb W Z Cp a : ℕ} (hKb : 1 ≤ Kb) (hZ : 1 ≤ Z) (h : a ≤ W ^ 4) :
    a ≤ sr2lakrfdHM0 Kb W Z Cp := by
  unfold sr2lakrfdHM0
  have : W ^ 4 ≤ Kb * W ^ 4 * Z :=
    calc W ^ 4 = 1 * W ^ 4 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hKb le_rfl) hZ
  omega

theorem sr2lakrfdH_atoms {X : Sr2lakptExt} {lay : Sr2lakLay} {M SM : ℕ} {φ : Sr2lakDig lay}
    {numR numJ nP : ℕ} {π : Fin numJ → Fin nP} {Bk Rr RI MDm Bi mi GG Kb W Z Cp : ℕ}
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) (hnB1 : 1 ≤ lay.nB)
    (hKK : ∀ g < (sr2lagGrp φ).length, sr2lagKK φ g ≤ Bk)
    (hKb : sr2lakrfdHKc lay M SM Bk Rr RI MDm Bi mi GG ≤ Kb) (hKb1 : 1 ≤ Kb) (hZ : 1 ≤ Z)
    (hW : 1 ≤ W) (hnB : lay.nB + 1 ≤ W) (ht : lay.t ≤ W) (hG : (sr2lagGrp φ).length ≤ W)
    (hR : numR ≤ W) (hJ : numJ ≤ W) (hP : nP ≤ W) (hdX : lay.dX ≤ W) (hdZ : lay.dZ ≤ W)
    (hRR : lay.nTy * SM + lay.nB + lay.t ≤ W)
    (hphi : (sr2lakrftF M φ numR π).Φ.length ≤ MDm)
    (hcc : sr2lakptCCells X numR nP numJ lay ≤ Cp) (hcw : sr2lakptCWord X numR nP numJ lay ≤ Cp) :
    Sr2lakrfdHAt (numR := numR) X lay M SM φ π (sr2lakrfdHM0 Kb W Z Cp)
      (sr2lakrfdHKc lay M SM Bk Rr RI MDm Bi mi GG) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ :=
    sr2lakrfdH_prods (nB := lay.nB) (t := lay.t) (G := (sr2lagGrp φ).length) hW hnB ht hG hR hJ hP
      hdX hdZ hRR
  have e : ∀ {a : ℕ}, a ≤ W ^ 4 → a ≤ sr2lakrfdHM0 Kb W Z Cp := fun h =>
    sr2lakrfdH_W4_le hKb1 hZ h
  have e1 : ∀ {a : ℕ}, a ≤ W → a ≤ sr2lakrfdHM0 Kb W Z Cp := fun h =>
    e (h.trans (by simpa using Nat.pow_le_pow_right hW (show 1 ≤ 4 by norm_num)))
  have hM0 : sr2lakrfdHKc lay M SM Bk Rr RI MDm Bi mi GG ≤ sr2lakrfdHM0 Kb W Z Cp := by
    unfold sr2lakrfdHM0
    have : Kb ≤ Kb * W ^ 4 * Z :=
      calc Kb = Kb * 1 * 1 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.one_le_pow _ _ hW)) hZ
    omega
  refine sr2lakrfdH_at hty hnB1 hKK hM0 (e1 (by omega)) (e1 ht) (e1 hG) (e1 hJ) (e p1) (e p2)
    (e p3) (e p4) (e p5) (e p6) (e p7) (e p8) (e p9) (e p10) (e1 hRR) (e p11) ((hphi.trans (by unfold sr2lakrfdHKc; omega)).trans hM0)
    ?_ ?_
  · unfold sr2lakrfdHM0; omega
  · unfold sr2lakrfdHM0; omega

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
# `sr2lake2_fr` (D): `Sr2lakrfdHPWa` at the recipe (`ModSr2LayAffineKindRamFrDoneH12`)

Prefix `sr2lakrfdH`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lakrfdH_grc_zero {lay : Sr2lakLay} (φ : Sr2lakDig lay) (SM g : ℕ)
    (hg : (sr2lagGrp φ).length ≤ g) : sr2lakrfyGrc φ SM g = 0 := by
  unfold sr2lakrfyGrc sr2lakrfgEnc sr2lagGTy
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hg]
  simp

theorem sr2lakrfdH_pwa' {lay : Sr2lakLay} {M SM : ℕ} {φ : Sr2lakDig lay}
    {numR numJ nP : ℕ} {π : Fin numJ → Fin nP} {Bk Rr RI MDm Bi mi GG Kb W Z Cp : ℕ}
    (hKb : sr2lakrfdHKc lay M SM Bk Rr RI MDm Bi mi GG ≤ Kb) (hKb1 : 1 ≤ Kb) (hZ : 1 ≤ Z)
    (hW : 1 ≤ W)
    (hKK : ∀ g, sr2lagKK φ g ≤ Bk) (hgrc : ∀ g < (sr2lagGrp φ).length, sr2lakrfyGrc φ SM g ≤ RI)
    (hDm : sr2lakrfdGDm (sr2lagEnt lay M φ) ≤ MDm)
    (hDmt : sr2lakrfdGDm (sr2lagEnt lay M φ) ^ lay.t ≤ Z)
    (hDmt2 : sr2lakrfdGDm (sr2lagEnt lay M φ) ^ lay.t * sr2lakrfdGDm (sr2lagEnt lay M φ) ^ lay.t ≤ Z)
    (hout : (sr2lagPts lay φ π : Sr2lakPts numR numJ nP).nOut *
      sr2lakrfdGDm (sr2lagEnt lay M φ) ^ lay.t ≤ W * Z)
    (hnOut : (sr2lagPts lay φ π : Sr2lakPts numR numJ nP).nOut ≤ W * Z)
    (hRP : (sr2lagPts lay φ π : Sr2lakPts numR numJ nP).nRP ≤
      sr2lakrfdGDm (sr2lagEnt lay M φ) ^ lay.t)
    (hMP : (sr2lagPts lay φ π : Sr2lakPts numR numJ nP).nMP ≤
      sr2lakrfdGDm (sr2lagEnt lay M φ) ^ lay.t)
    (ht : lay.t + 1 ≤ W) :
    Sr2lakrfdHPWa (sr2lagEnt lay M φ) lay.t (sr2lagLoc' lay φ)
      (sr2lagPts lay φ π : Sr2lakPts numR numJ nP) π (sr2lakrfhTD lay M SM) (lay.nTy * SM)
      (sr2lakrfyGrc φ SM) (sr2lakrfdHM0 Kb W Z Cp) Bk := by
  have hKcU : ∀ y, y ≤ sr2lakrfdHKc lay M SM Bk Rr RI MDm Bi mi GG → y ≤ sr2lakrfdHM0 Kb W Z Cp := by
    intro y hy
    unfold sr2lakrfdHM0
    have : Kb ≤ Kb * W ^ 4 * Z :=
      calc Kb = Kb * 1 * 1 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.one_le_pow _ _ hW)) hZ
    omega
  have hZM : Z ≤ sr2lakrfdHM0 Kb W Z Cp := by
    unfold sr2lakrfdHM0
    have : Z ≤ Kb * W ^ 4 * Z :=
      calc Z = 1 * 1 * Z := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hKb1 (Nat.one_le_pow _ _ hW)) le_rfl
    omega
  have hWZ : W * Z ≤ sr2lakrfdHM0 Kb W Z Cp := by
    unfold sr2lakrfdHM0
    have : W * Z ≤ Kb * W ^ 4 * Z := by
      have h1 : W ≤ Kb * W ^ 4 :=
        calc W = 1 * W ^ 1 := by ring
          _ ≤ Kb * W ^ 4 := Nat.mul_le_mul hKb1 (Nat.pow_le_pow_right hW (by norm_num))
      exact Nat.mul_le_mul_right _ h1
    omega
  have hWM : W ≤ sr2lakrfdHM0 Kb W Z Cp := by
    refine le_trans ?_ hWZ
    exact Nat.le_mul_of_pos_right _ hZ
  have hcM : sr2lakrfdHKc lay M SM Bk Rr RI MDm Bi mi GG ≤ sr2lakrfdHM0 Kb W Z Cp := hKcU _ le_rfl
  have hKcB : Bk ≤ sr2lakrfdHKc lay M SM Bk Rr RI MDm Bi mi GG := by unfold sr2lakrfdHKc; omega
  have hKcR : RI ≤ sr2lakrfdHKc lay M SM Bk Rr RI MDm Bi mi GG := by unfold sr2lakrfdHKc; omega
  have hKcM : MDm ^ 3 ≤ sr2lakrfdHKc lay M SM Bk Rr RI MDm Bi mi GG := by
    unfold sr2lakrfdHKc; omega
  have hKcM1 : MDm ≤ sr2lakrfdHKc lay M SM Bk Rr RI MDm Bi mi GG := by
    unfold sr2lakrfdHKc; omega
  refine sr2lakrfdH_pwa (K := Bk) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro g _; exact hKK g
  · intro g _
    by_cases hg : g < (sr2lagGrp φ).length
    · exact hKcU _ ((hgrc g hg).trans hKcR)
    · rw [sr2lakrfdH_grc_zero φ SM g (by omega)]; exact Nat.zero_le _
  · have e : (lay.nTy + 1) * SM = lay.nTy * SM + SM := by ring
    refine hKcU _ ?_; unfold sr2lakrfdHKc; omega
  · intro x hx
    refine hKcU _ ((List.le_sum_of_mem hx).trans ?_); unfold sr2lakrfdHKc; omega
  · refine hKcU _ ?_; unfold sr2lakrfdHKc; omega
  · refine hKcU _ ?_; unfold sr2lakrfdHKc; omega
  · exact hKcU _ (hDm.trans hKcM1)
  · exact hDmt.trans hZM
  · exact hout.trans hWZ
  · exact hDmt2.trans hZM
  · exact hRP
  · exact hMP
  · exact (by omega : lay.t + 1 ≤ W).trans hWM
  · exact hnOut.trans hWZ
  · have h := Nat.pow_le_pow_left hDm 3
    have : sr2lakrfdGDm (sr2lagEnt lay M φ) * sr2lakrfdGDm (sr2lagEnt lay M φ) *
        sr2lakrfdGDm (sr2lagEnt lay M φ) ≤ MDm ^ 3 := by
      have := Nat.mul_le_mul (Nat.mul_le_mul hDm hDm) hDm
      calc _ ≤ MDm * MDm * MDm := this
        _ = MDm ^ 3 := by ring
    exact hKcU _ (this.trans hKcM)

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
# `sr2lake2_fr` (D): the atoms at the recipe instance (`ModSr2LayAffineKindRamFrDoneH13`)

Prefix `sr2lakrfdH`. `sr2lakrfdH_inst`: for an instance of the contract, `Sr2lakrfdHAt` and
`Sr2lakrfdHPWa` at `M0 = sr2lakrfdHM0 Kb W Z Cp`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-- The linear scale constant. -/
noncomputable def sr2lakrfdHKw (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  L.nb * sr2lakrfdSM L n + sr2lakrfdGC L n + 3

/-- The linear master bound. -/
noncomputable def sr2lakrfdHW (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N u : ℕ) : ℕ :=
  sr2lakrfdHKw L n * (u + sr2lakrfleNBm L η N + 1)

/-- The exponential master bound. -/
noncomputable def sr2lakrfdHZ (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) : ℕ :=
  sr2lakrfdGZ (sr2lakrfdGC L n + sr2lakrfdGMD L n) L η N

theorem sr2lakrfdH_W_pos (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N u : ℕ) :
    1 ≤ sr2lakrfdHW L n η N u := by
  unfold sr2lakrfdHW sr2lakrfdHKw
  exact Nat.mul_pos (by omega) (by omega)

theorem sr2lakrfdH_W_ge (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N u : ℕ) :
    3 * (u + sr2lakrfleNBm L η N + 1) ≤ sr2lakrfdHW L n η N u ∧
    (L.nb * sr2lakrfdSM L n) + 3 * sr2lakrfleNBm L η N + 3 ≤ sr2lakrfdHW L n η N u ∧
    sr2lakrfdGC L n * sr2lakrfleNBm L η N ≤ sr2lakrfdHW L n η N u := by
  unfold sr2lakrfdHW sr2lakrfdHKw
  generalize sr2lakrfleNBm L η N = β
  generalize sr2lakrfdSM L n = SM
  generalize sr2lakrfdGC L n = GC
  generalize L.nb = nb
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [Nat.zero_le (u * nb * SM), Nat.zero_le (u * GC),
    Nat.zero_le (β * nb * SM), Nat.zero_le (β * GC), Nat.zero_le (nb * SM), Nat.zero_le GC,
    Nat.zero_le u, Nat.zero_le β, Nat.zero_le (nb * SM * u), Nat.zero_le (nb * SM * β)]


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# `sr2lake2_fr` (D): the point-count dimensions are below `Dm` (`ModSr2LayAffineKindRamFrDoneH14`)

Prefix `sr2lakrfdH`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

theorem sr2lakrfdH_AC_le (e : List IncFactor × ℕ) :
    (incMixDims e.1 e.2).AC ≤ sr2lakrfdGDm e := by
  have h := sr2lakrfh_mix_aux e.2 2 e.1
  have h2 : (incMixDims e.1 e.2).AC = (sr2lakrfhDimL e 2).prod := h
  rw [h2]; exact sr2lakrfdG_dim_prod (by norm_num)

theorem sr2lakrfdH_AB_le (e : List IncFactor × ℕ) :
    (incMixDims e.1 e.2).AB ≤ sr2lakrfdGDm e := by
  have h := sr2lakrfh_mix_aux e.2 1 e.1
  have h2 : (incMixDims e.1 e.2).AB = (sr2lakrfhDimL e 1).prod := h
  rw [h2]; exact sr2lakrfdG_dim_prod (by norm_num)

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
# `sr2lake2_fr` (D): the exponential bounds (`ModSr2LayAffineKindRamFrDoneH15`)

Prefix `sr2lakrfdH`. With `cc = GC + MD` and `Z = sr2lakrfdGZ cc`: `Dm^t ≤ Z`, `Dm^t Dm^t ≤ Z`,
`nOut · Dm^t ≤ (nP + 2) Z`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

theorem sr2lakrfdH_pow_le {a m t : ℕ} (h : a ≤ m) : a ^ t ≤ 2 ^ (m * t) := by
  calc a ^ t ≤ (2 ^ m) ^ t :=
        Nat.pow_le_pow_left (h.trans (Nat.lt_two_pow_self).le) t
    _ = 2 ^ (m * t) := by rw [← pow_mul]

theorem sr2lakrfdH_Zfacts (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) {nP : ℕ}
    {numR numJ : ℕ} (π : Fin numJ → Fin nP) (φ : Sr2lakDig (sr2lakLay L n η N es))
    (hent : sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ ∈ sr2lakMenu L n)
    (hnB1 : 1 ≤ (sr2lakLay L n η N es).nB)
    (hnBle : (sr2lakLay L n η N es).nB ≤ sr2lakrfleNBm L η N) :
    let Dm := sr2lakrfdGDm (sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ)
    let Z := sr2lakrfdGZ (sr2lakrfdGC L n + sr2lakrfdGMD L n) L η N
    let lay := sr2lakLay L n η N es
    Dm ≤ sr2lakrfdGMD L n ∧ Dm ^ lay.t ≤ Z ∧ Dm ^ lay.t * Dm ^ lay.t ≤ Z ∧
    (sr2lagPts lay φ π : Sr2lakPts numR numJ nP).nOut * Dm ^ lay.t ≤ (nP + 2) * Z ∧
    (sr2lagPts lay φ π : Sr2lakPts numR numJ nP).nOut ≤ (nP + 2) * Z := by
  intro Dm Z lay
  have hDm : Dm ≤ sr2lakrfdGMD L n := sr2lakrfdG_Dm_le hent
  have ht : lay.t ≤ lay.nB := sr2lakrfdH_t_le L n η N es hnB1
  set GC := sr2lakrfdGC L n
  set MD := sr2lakrfdGMD L n
  have hex : ∀ {y c : ℕ}, y ≤ c * lay.nB → c ≤ 100 * (GC + MD + 1) → 2 ^ y ≤ Z :=
    fun hy hc => sr2lakrfdH_ex (NB := 0) L η N hy hnBle hc
  have hDt : Dm ^ lay.t ≤ 2 ^ (MD * lay.t) := sr2lakrfdH_pow_le hDm
  have hMt : MD * lay.t ≤ MD * lay.nB := Nat.mul_le_mul_left _ ht
  have h1 : Dm ^ lay.t ≤ Z := hDt.trans (hex hMt (by omega))
  have h2 : Dm ^ lay.t * Dm ^ lay.t ≤ Z := by
    calc Dm ^ lay.t * Dm ^ lay.t ≤ 2 ^ (MD * lay.t) * 2 ^ (MD * lay.t) := Nat.mul_le_mul hDt hDt
      _ = 2 ^ (MD * lay.t + MD * lay.t) := by rw [pow_add]
      _ ≤ Z := hex (c := 2 * MD) (by nlinarith) (by omega)
  have hUS : lay.US ≤ GC * lay.nB :=
    sr2lakrfdG_tot_C L n η N es (·.uS) (fun τ => by unfold sr2lakrfdGU; omega)
  have hmF : lay.mF ≤ GC * lay.nB :=
    sr2lakrfdG_tot_C L n η N es (·.nF) (fun τ => by unfold sr2lakrfdGU; omega)
  have hno := sr2lakrfdH_nOut (numR := numR) φ π
  have hpos : 1 ≤ 2 ^ (lay.US + 17 * lay.mF) := Nat.one_le_two_pow
  have hno2 : (sr2lagPts lay φ π : Sr2lakPts numR numJ nP).nOut ≤
      (nP + 2) * 2 ^ (lay.US + 17 * lay.mF) := by
    calc _ ≤ 1 + (nP + 1) * 2 ^ (lay.US + 17 * lay.mF) := hno
      _ ≤ _ := by nlinarith
  have hy : lay.US + 17 * lay.mF ≤ (18 * GC) * lay.nB := by nlinarith
  have hz1 : 2 ^ (lay.US + 17 * lay.mF) ≤ Z :=
    (Nat.pow_le_pow_right (by norm_num) hy).trans (hex le_rfl (by omega))
  have hz2 : 2 ^ (lay.US + 17 * lay.mF) * 2 ^ (MD * lay.t) ≤ Z := by
    rw [← pow_add]
    refine hex (y := lay.US + 17 * lay.mF + MD * lay.t) (c := 18 * GC + MD) ?_ (by omega)
    nlinarith
  refine ⟨hDm, h1, h2, ?_, ?_⟩
  · calc _ ≤ (nP + 2) * 2 ^ (lay.US + 17 * lay.mF) * 2 ^ (MD * lay.t) :=
          Nat.mul_le_mul hno2 hDt
      _ = (nP + 2) * (2 ^ (lay.US + 17 * lay.mF) * 2 ^ (MD * lay.t)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hz2
  · exact hno2.trans (Nat.mul_le_mul_left _ hz1)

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
# `sr2lake2_fr` (D): the atoms at an instance (`ModSr2LayAffineKindRamFrDoneH16`)

Prefix `sr2lakrfdH`. For an instance of the contract, `Sr2lakrfdHAt` and `Sr2lakrfdHPWa` at
`M0 = sr2lakrfdHM0 Kc W Z Cp`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

theorem sr2lakrfdH_inst {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ)
    (hok : ∀ (η : ℚ) (N : ℕ) (es : List ℕ), Sr2lagLayOK (sr2lakLay L n η N es) (sr2lakM L))
    (hbw : 1 ≤ sr2lakBw L n) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    (hsp : (13 : ℚ) ≤ ((sr2lakBp L n : ℚ) - sr2lakBw L n) * sr2LSlack) (hn : 0 < sr2lakNw L n)
    {η : ℚ} (hη : 0 < η) {N : ℕ} {es : List ℕ} {lim : Limits}
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    {csr : SrListCsr inst μ} {π : Fin numJ → Fin nP} {POOL SLOTS OUT : ℕ}
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUT)
    (φ : Sr2lakDig (sr2lakLay L n η N es)) (X : Sr2lakptExt) (u Cp Bi mi GG : ℕ)
    (hu1 : numR ≤ u) (hu2 : numJ + 1 ≤ u)
    (hcc : sr2lakptCCells X numR nP numJ (sr2lakLay L n η N es) ≤ Cp)
    (hcw : sr2lakptCWord X numR nP numJ (sr2lakLay L n η N es) ≤ Cp) :
    Sr2lakrfdHAt (numR := numR) X (sr2lakLay L n η N es) (sr2lakM L) (sr2lakrfdSM L n) φ π
      (sr2lakrfdHM0 (sr2lakrfdHKc (sr2lakLay L n η N es) (sr2lakM L) (sr2lakrfdSM L n)
        (sr2lakB L n) (272 + sr2lakrfleCt L n) (L.nb * sr2lakrfdSM L n) (sr2lakrfdGMD L n) Bi mi GG)
        (sr2lakrfdHW L n η N u) (sr2lakrfdHZ L n η N) Cp)
      (sr2lakrfdHKc (sr2lakLay L n η N es) (sr2lakM L) (sr2lakrfdSM L n)
        (sr2lakB L n) (272 + sr2lakrfleCt L n) (L.nb * sr2lakrfdSM L n) (sr2lakrfdGMD L n) Bi mi GG) ∧
    Sr2lakrfdHPWa (sr2lagEnt (sr2lakLay L n η N es) (sr2lakM L) φ) (sr2lakLay L n η N es).t
      (sr2lagLoc' (sr2lakLay L n η N es) φ)
      (sr2lagPts (sr2lakLay L n η N es) φ π : Sr2lakPts numR numJ nP) π
      (sr2lakrfhTD (sr2lakLay L n η N es) (sr2lakM L) (sr2lakrfdSM L n))
      ((sr2lakLay L n η N es).nTy * sr2lakrfdSM L n) (sr2lakrfyGrc φ (sr2lakrfdSM L n))
      (sr2lakrfdHM0 (sr2lakrfdHKc (sr2lakLay L n η N es) (sr2lakM L) (sr2lakrfdSM L n)
        (sr2lakB L n) (272 + sr2lakrfleCt L n) (L.nb * sr2lakrfdSM L n) (sr2lakrfdGMD L n) Bi mi GG)
        (sr2lakrfdHW L n η N u) (sr2lakrfdHZ L n η N) Cp) (sr2lakB L n) := by
  set Kc := sr2lakrfdHKc (sr2lakLay L n η N es) (sr2lakM L) (sr2lakrfdSM L n)
    (sr2lakB L n) (272 + sr2lakrfleCt L n) (L.nb * sr2lakrfdSM L n) (sr2lakrfdGMD L n) Bi mi GG with hKc
  have hdom := hpre.dom
  have hnB1 := sr2lakrfdH_nB_pos hk hL n hn hη hdom
  have hnBle := sr2lakrfle_nB_le hk hL n hbw hη.le hdom
  have ht := sr2lakrfdH_t_le L n η N es hnB1
  have hG := sr2lakrfdH_G_le φ
  have hty := sr2lakro_blkTy_lt L n η N es
  obtain ⟨hdX, hdZ⟩ := sr2lakrfdG_dX_le L n η N es
  obtain ⟨-, -, -, -, hP1, -, -, -⟩ := hpre.pool
  obtain ⟨hent, -, hRP, hMP⟩ := sr2lakzf_frame hk hL n hbig hsp hn hη.le hpre φ
  obtain ⟨hW3, hW2, hW1⟩ := sr2lakrfdH_W_ge L n η N u
  have hWp := sr2lakrfdH_W_pos L n η N u
  obtain ⟨hDm, hDt, hDt2, hOut, hnOut⟩ := sr2lakrfdH_Zfacts L n η N es π φ hent hnB1 hnBle
  have hAC := hRP.trans (Nat.pow_le_pow_left (sr2lakrfdH_AC_le _) _)
  have hAB := hMP.trans (Nat.pow_le_pow_left (sr2lakrfdH_AB_le _) _)
  have hkk := sr2lakzm_kk_le (L := L) n η N es φ
  have hKc1 : 1 ≤ Kc := by rw [hKc]; unfold sr2lakrfdHKc; omega
  have hZ := sr2lakrfdH_Z_pos (sr2lakrfdGC L n + sr2lakrfdGMD L n) L η N
  have hSM : ∀ β < (sr2lakLay L n η N es).nB, sr2lagSeedCode φ β < sr2lakrfdSM L n := fun β hβ =>
    (sr2lag_seed_lt φ β).trans_le ((Nat.le_add_right _ _).trans
      (sr2lakrfd_hSM L n η N es _ (hty β hβ)))
  have hgrc : ∀ g < (sr2lagGrp φ).length, sr2lakrfyGrc φ (sr2lakrfdSM L n) g ≤ L.nb * sr2lakrfdSM L n :=
    fun g hg => (sr2lakrfdG_grc_lt hk hL n η N es φ (hok η N es) hSM hg).le
  have hphi : (sr2lakrftF (sr2lakM L) φ numR π).Φ.length ≤ sr2lakrfdGMD L n :=
    (sr2lakrfdG_phi_len _).trans hDm
  have hdXn : (sr2lakLay L n η N es).dX ≤ sr2lakrfdHW L n η N u :=
    hdX.trans ((Nat.mul_le_mul_left _ hnBle).trans hW1)
  have hdZn : (sr2lakLay L n η N es).dZ ≤ sr2lakrfdHW L n η N u :=
    hdZ.trans ((Nat.mul_le_mul_left _ hnBle).trans hW1)
  refine ⟨?_, ?_⟩
  · refine sr2lakrfdH_atoms (Kb := Kc) (W := sr2lakrfdHW L n η N u)
      (Z := sr2lakrfdGZ (sr2lakrfdGC L n + sr2lakrfdGMD L n) L η N) (Cp := Cp) hty hnB1
      (fun g _ => hkk g) le_rfl hKc1 hZ hWp (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) hdXn hdZn (by show L.nb * _ + _ + _ ≤ _; omega) hphi hcc hcw
  · exact sr2lakrfdH_pwa' (Kb := Kc) (Z := sr2lakrfdGZ (sr2lakrfdGC L n + sr2lakrfdGMD L n) L η N)
      (W := sr2lakrfdHW L n η N u) (Cp := Cp) le_rfl hKc1 hZ hWp (fun g => hkk g) hgrc hDm hDt hDt2
      (hOut.trans (Nat.mul_le_mul_right _ (by omega)))
      (hnOut.trans (Nat.mul_le_mul_right _ (by omega)))
      hAC hAB (by omega)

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
# `sr2lake2_fr` (D): the master bound and the need as functions of `N` (`ModSr2LayAffineKindRamFrDoneH17`)

Prefix `sr2lakrfdH`. `sr2lakrfdHM` is the master bound `M0` (a function of `N` only); the layout
constant `Kc` is shown independent of `N, η, es` (`sr2lakrfdHKc_const`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-- The point-count cap `4 N^3 + 1` (at `max N 1`). -/
def sr2lakrfdHU (N : ℕ) : ℕ := 4 * (max N 1) ^ 3 + 1

/-- The layout constant, at the canonical layout. -/
noncomputable def sr2lakrfdHK0 (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  sr2lakrfdHKc (sr2lakLay L n 0 0 []) (sr2lakM L) (sr2lakrfdSM L n) (sr2lakB L n)
    (272 + sr2lakrfleCt L n) (L.nb * sr2lakrfdSM L n) (sr2lakrfdGMD L n) (sr2lakB L n)
    (L.nb * (sr2lakB L n + 1)) (L.nb * sr2lakH L n)

theorem sr2lakrfdHKc_const (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) :
    sr2lakrfdHKc (sr2lakLay L n η N es) (sr2lakM L) (sr2lakrfdSM L n) (sr2lakB L n)
    (272 + sr2lakrfleCt L n) (L.nb * sr2lakrfdSM L n) (sr2lakrfdGMD L n) (sr2lakB L n)
    (L.nb * (sr2lakB L n + 1)) (L.nb * sr2lakH L n) = sr2lakrfdHK0 L n :=
  sr2lakrfdH_Kc_const L n η N es _ _ _ _ _ _ _ _ _

/-- The master bound `M0`. -/
noncomputable def sr2lakrfdHM (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (Cp : ℕ → ℕ) (N : ℕ) : ℕ :=
  sr2lakrfdHM0 (sr2lakrfdHK0 L n) (sr2lakrfdHW L n η N (sr2lakrfdHU N)) (sr2lakrfdHZ L n η N)
    (Cp (max N 1))

/-- The constant of the index stage. -/
noncomputable def sr2lakrfdHKq (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  sr2lakrfdSM L n + sr2lakB L n + L.nb * (sr2lakB L n + 1) + L.nb * sr2lakH L n +
    L.nb * sr2lakrfdSM L n + 2 + sr2lakrfiN (L.nb * (sr2lakB L n + 1)) (L.nb * sr2lakH L n)

/-- The extra space (layout writer, scalars). -/
noncomputable def sr2lakrfdHCc (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (Cp : ℕ → ℕ) (Qc : ℕ → ℕ)
    (N : ℕ) : ℕ :=
  100 * sr2lakrfdHM L n η Cp N + 19 * sr2lakrfleNBm L η N + sr2lakK L n + L.nb + 50 + Qc N

/-- The extra words. -/
noncomputable def sr2lakrfdHWd (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (Cp : ℕ → ℕ) (N : ℕ) : ℕ :=
  100 * sr2lakrfdHM L n η Cp N + 40 * (sr2lakrfdHM L n η Cp N * sr2lakrfdHK0 L n) +
    sr2lakrfdHKq L n + sr2lakrfleNBm L η N

theorem sr2lakrfdH_pb_max1 {Cp : ℕ → ℕ} (h : Sr2lakrvPB Cp) :
    Sr2lakrvPB fun N => Cp (max N 1) := by
  obtain ⟨A, e, h⟩ := h
  refine ⟨A * 2 ^ e, e, fun N => ?_⟩
  have h1 := h (max N 1)
  have h2 : (max N 1 + 1) ^ e ≤ 2 ^ e * (N + 1) ^ e := by
    rw [← mul_pow]
    refine Nat.pow_le_pow_left ?_ _
    rcases le_total N 1 with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  calc Cp (max N 1) ≤ A * (max N 1 + 1) ^ e := h1
    _ ≤ A * (2 ^ e * (N + 1) ^ e) := Nat.mul_le_mul_left _ h2
    _ = _ := by ring

theorem sr2lakrfdH_pb_U : Sr2lakrvPB sr2lakrfdHU := by
  refine ⟨5 * 8, 3, fun N => ?_⟩
  unfold sr2lakrfdHU
  have h : max N 1 ≤ 2 * (N + 1) := by omega
  have h3 : (max N 1) ^ 3 ≤ (2 * (N + 1)) ^ 3 := Nat.pow_le_pow_left h 3
  have h4 : 1 ≤ (N + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have : (2 * (N + 1)) ^ 3 = 8 * (N + 1) ^ 3 := by ring
  nlinarith

theorem sr2lakrfdH_pb_NBm (L : Sr2LaySpec) (η : ℚ) :
    Sr2lakrvPB fun N => sr2lakrfleNBm L η N :=
  sr2lakrv_pb_mono (sr2lakrv_pb_add (sr2lakrv_pb_mul (sr2lakrv_pb_const ⌈1 + η / sr2lnksDel L⌉₊)
    sr2lakrv_pb_log) (sr2lakrv_pb_const L.nb)) fun N => le_rfl

theorem sr2lakrfdH_pb_W (L : Sr2LaySpec) (n : ℕ) (η : ℚ) :
    Sr2lakrvPB fun N => sr2lakrfdHW L n η N (sr2lakrfdHU N) :=
  sr2lakrv_pb_mono (sr2lakrv_pb_mul (sr2lakrv_pb_const (sr2lakrfdHKw L n))
    (sr2lakrv_pb_add (sr2lakrv_pb_add sr2lakrfdH_pb_U (sr2lakrfdH_pb_NBm L η))
      (sr2lakrv_pb_const 1))) fun N => le_rfl

theorem sr2lakrfdH_pb_M (L : Sr2LaySpec) (n : ℕ) (η : ℚ) {Cp : ℕ → ℕ} (hCp : Sr2lakrvPB Cp) :
    Sr2lakrvPB (sr2lakrfdHM L n η Cp) := by
  unfold sr2lakrfdHM sr2lakrfdHM0
  refine sr2lakrv_pb_mono (sr2lakrv_pb_add (sr2lakrv_pb_mul (sr2lakrv_pb_mul
    (sr2lakrv_pb_const (sr2lakrfdHK0 L n)) (sr2lakrv_pb_pow (sr2lakrfdH_pb_W L n η) 4))
    (sr2lakrfdG_Z_pb _ L η)) (sr2lakrfdH_pb_max1 hCp)) fun N => le_rfl

theorem sr2lakrfdH_pb_Cc (L : Sr2LaySpec) (n : ℕ) (η : ℚ) {Cp Qc : ℕ → ℕ}
    (hCp : Sr2lakrvPB Cp) (hQ : Sr2lakrvPB Qc) :
    Sr2lakrvPB (sr2lakrfdHCc L n η Cp Qc) := by
  have hM := sr2lakrfdH_pb_M L n η hCp
  unfold sr2lakrfdHCc
  refine sr2lakrv_pb_mono (sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add
    (sr2lakrv_pb_add (sr2lakrv_pb_mul (sr2lakrv_pb_const 100) hM)
      (sr2lakrv_pb_mul (sr2lakrv_pb_const 19) (sr2lakrfdH_pb_NBm L η)))
      (sr2lakrv_pb_const (sr2lakK L n))) (sr2lakrv_pb_const L.nb)) (sr2lakrv_pb_const 50)) hQ)
    fun N => le_rfl

theorem sr2lakrfdH_pb_Wd (L : Sr2LaySpec) (n : ℕ) (η : ℚ) {Cp : ℕ → ℕ}
    (hCp : Sr2lakrvPB Cp) : Sr2lakrvPB (sr2lakrfdHWd L n η Cp) := by
  have hM := sr2lakrfdH_pb_M L n η hCp
  unfold sr2lakrfdHWd
  refine sr2lakrv_pb_mono (sr2lakrv_pb_add (sr2lakrv_pb_add (sr2lakrv_pb_add
    (sr2lakrv_pb_mul (sr2lakrv_pb_const 100) hM)
    (sr2lakrv_pb_mul (sr2lakrv_pb_const 40) (sr2lakrv_pb_mul hM
      (sr2lakrv_pb_const (sr2lakrfdHK0 L n))))) (sr2lakrv_pb_const (sr2lakrfdHKq L n)))
    (sr2lakrfdH_pb_NBm L η)) fun N => le_rfl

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
# `sr2lake2_fr` (D): the caps and `N = 0` (`ModSr2LayAffineKindRamFrDoneH18`)

Prefix `sr2lakrfdH`. Everything depends on `N` through `log₂ N` only, so `N = 0` is `N = 1`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

theorem sr2lakrfdH_log0 : Nat.log2 0 = Nat.log2 1 := by decide

theorem sr2lakrfdH_rate (N : ℕ) : srExchRate N = srExchRate (max N 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h := sr2lakrfdH_log0
    funext x; unfold srExchRate; simp only [Nat.zero_max]; rw [h]
  · rw [max_eq_left (by omega)]

theorem sr2lakrfdH_size (N : ℕ) (r : ℚ) : srExpSizeExact N r = srExpSizeExact (max N 1) r := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h := sr2lakrfdH_log0
    unfold srExpSizeExact; simp only [Nat.zero_max]; rw [h]
  · rw [max_eq_left (by omega)]

theorem sr2lakrfdH_ns0 (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (es : List ℕ) :
    sr2lakNs L n η 0 es = sr2lakNs L n η 1 es := by
  have h := sr2lakrfdH_log0
  unfold sr2lakNs sr2laksgNs sr2lnksXs sr2lnksLr srExchRate
  rw [h]

theorem sr2lakrfdH_lay0 (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (es : List ℕ) :
    sr2lakLay L n η 0 es = sr2lakLay L n η 1 es := by
  have h := sr2lakrfdH_ns0 L n η es
  unfold sr2lakLay
  simp [sr2lakBlks, h]

theorem sr2lakrfdH_lay (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) :
    sr2lakLay L n η N es = sr2lakLay L n η (max N 1) es := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using sr2lakrfdH_lay0 L n η es
  · rw [max_eq_left (by omega)]

section Caps

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
theorem sr2lakrfdH_numJ_le (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) {η : ℚ} (hη : 0 < η)
    (hηm : η ≤ sr2lakEmax L) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) {numJ : ℕ}
    (hJ : numJ ≤ sr2lake8XJ S η N es) : numJ ≤ 4 * N ^ 3 := by
  set xs := es.map (srExchRate N) with hxs
  obtain ⟨parent, t, ht0, hinv⟩ := hset xs hdom
  have hη1 := sr2lakec_emax_le hk hL
  have hσ := sr2LSlack_pos
  have hσ1 : sr2LSlack ≤ 1 / 1000 := by sr2_slack
  have h1 := hinv.dk; have h2 := hinv.w_lt; have h3 := hinv.A_gt; have h4 := hinv.B_gt
  have h5 := hinv.RXG; have h6 := hinv.X_le; have h7 := hinv.G_lt; have h8 := hinv.G_nonneg
  have h9 := hinv.X_nonneg; have h10 := hinv.d_pos; have h11 := hinv.k_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hr2 : (numJ : ℝ) ≤ (N : ℝ) ^ (((S.st xs).B - (S.st xs).G + η : ℚ) : ℝ) :=
    (Nat.cast_le.2 hJ).trans (srExpSizeExact_le_rpow hN (by linarith))
  have h3N : (N : ℝ) ^ (((S.st xs).B - (S.st xs).G + η : ℚ) : ℝ) ≤ (N : ℝ) ^ ((3 : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by
      have h3' := hF _ hdom
      have hd := hinv.d_pos
      have hF3 : sr2fsF (S.st xs) - S.d xs ≤ 3 := by linarith
      have hFe : sr2fsF (S.st xs) - S.d xs = (S.st xs).R + (S.st xs).A + (S.st xs).B - S.d xs := rfl
      exact_mod_cast (show ((S.st xs).B - (S.st xs).G + η : ℚ) ≤ 3 by linarith))
  rw [Real.rpow_natCast] at h3N
  have : (numJ : ℝ) ≤ 4 * (N : ℝ) ^ 3 := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hN1
    linarith
  exact_mod_cast this

end Caps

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
# `sr2lake2_fr` (D): the sizes of an instance are `≤ 4 N^3` (`ModSr2LayAffineKindRamFrDoneH19`)

Prefix `sr2lakrfdH`. At `N' = max N 1`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

section Caps2

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)

include hk hL in
theorem sr2lakrfdH_caps (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) {η : ℚ} (hη : 0 < η)
    (hηm : η ≤ sr2lakEmax L) {N : ℕ} {es : List ℕ} {lim : Limits}
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    {csr : SrListCsr inst μ} {π : Fin numJ → Fin nP} {POOL SLOTS OUT : ℕ}
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUT) :
    S.dom (es.map (srExchRate (max N 1))) ∧ numR ≤ sr2lake8XR S η (max N 1) es ∧
    numJ ≤ sr2lake8XJ S η (max N 1) es ∧ nP ≤ sr2lake8XP S η (max N 1) es ∧
    numR * nP + numR * numJ + nP + numR ≤ 4 * (max N 1) ^ 3 ∧ numJ ≤ 4 * (max N 1) ^ 3 := by
  have e := sr2lakrfdH_rate N
  have hdom := hpre.dom
  rw [e] at hdom
  have hR := hpre.size.1
  have hJ := hpre.size.2.2.1
  have hP := hpre.pool.2.2.2.2.2.1
  rw [e, sr2lakrfdH_size N] at hR hJ hP
  have hN : 1 ≤ max N 1 := le_max_right _ _
  refine ⟨hdom, hR, hJ, hP, ?_, ?_⟩
  · have hcnt := sr2lakec_counts hk hL hset hη hηm hN hdom hR hJ hP
    refine sr2lakecc_nat_pow (by norm_num) (by norm_num) hN ?_ hcnt
    obtain ⟨parent, t, -, hinv⟩ := hset _ hdom
    have h3 := hF _ hdom
    have hd := hinv.d_pos
    have hσ := sr2LSlack_pos
    push_cast
    linarith
  · exact sr2lakrfdH_numJ_le hk hL hset hF hη hηm hN hdom hJ

end Caps2

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# `sr2lake2_fr` (D): the space side of the fit (`ModSr2LayAffineKindRamFrDoneH20`)

Prefix `sr2lakrfdH`. `sr2lakrfdHNeed` (reads `N` only) and `sr2lakrfdH_space`: for an instance the
restricted space `Sp = OUT + bnd + np + Cc N` satisfies the numeric hypotheses of the top body and
the layout writer (everything of `Sr2lakrfdFit` except the time bound).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-- The wrapper bound `bnd = c S^3`. -/
noncomputable def sr2lakrfdHBnd (c d : ℕ) (ps : List ℕ) : ℕ :=
  sr2lkrwBnd c d ps

/-- **The need** of the frame writer (reads `N` only). -/
noncomputable def sr2lakrfdHNeed {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} (η : ℚ)
    (Cp : ℕ → ℕ) (QL : Sr2lake0LayW S L n) (ps : List ℕ) : Need :=
  ⟨(QL.need η [ps.getD 0 0]).word,
    sr2lakrfdHCc L n η Cp (fun N => (QL.need η [N]).cells) (ps.getD 0 0) +
      sr2lakrfdHWd L n η Cp (ps.getD 0 0),
    17 + (QL.need η [ps.getD 0 0]).depth⟩

theorem sr2lakrfdH_need_poly {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} {η : ℚ} (hη : 0 < η)
    {Cp : ℕ → ℕ} (hCp : Sr2lakrvPB Cp) (QL : Sr2lake0LayW S L n) :
    PolyNeedN (sr2lakrfdHNeed η Cp QL) := by
  obtain ⟨hw, hc, hd⟩ := sr2lakrv_pb_of_poly (QL.hneed η hη)
  refine sr2lakrv_polyNeedN (f := fun N => sr2lakrfdHNeed η Cp QL [N]) (fun ps => rfl) ?_ ?_ ?_
  · exact hw
  · exact sr2lakrv_pb_mono (sr2lakrv_pb_add (sr2lakrfdH_pb_Cc L n η hCp hc)
      (sr2lakrfdH_pb_Wd L n η hCp)) fun N => le_rfl
  · exact sr2lakrv_pb_mono (sr2lakrv_pb_add (sr2lakrv_pb_const 17) hd) fun N => le_rfl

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
# `sr2lake2_fr` (D): the space side of the fit (`ModSr2LayAffineKindRamFrDoneH21`)

Prefix `sr2lakrfdH`. `sr2lakrfdH_space`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

theorem sr2lakrfdH_Kn (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) :
    ∀ j < (sr2lakLay L n η N es).nTy, ((sr2lakLay L n η N es).tys j).nO ≤ sr2lakrfdHK0 L n := by
  intro j hj
  rw [← sr2lakrfdHKc_const L n η N es]
  have h1 : 2 ^ (17 * ((sr2lakLay L n η N es).tys j).nO) ≤ sr2lakrfdHSY (sr2lakLay L n η N es) :=
    single_le_sum (f := fun j => 2 ^ (17 * ((sr2lakLay L n η N es).tys j).nO))
      (fun _ _ => Nat.zero_le _) (mem_range.2 hj)
  have h2 : 17 * ((sr2lakLay L n η N es).tys j).nO < 2 ^ (17 * ((sr2lakLay L n η N es).tys j).nO) :=
    Nat.lt_two_pow_self
  have h3 : sr2lakrfdHSY (sr2lakLay L n η N es) ≤ sr2lakrfdHKc (sr2lakLay L n η N es) (sr2lakM L)
      (sr2lakrfdSM L n) (sr2lakB L n) (272 + sr2lakrfleCt L n) (L.nb * sr2lakrfdSM L n)
      (sr2lakrfdGMD L n) (sr2lakB L n) (L.nb * (sr2lakB L n + 1)) (L.nb * sr2lakH L n) := by
    unfold sr2lakrfdHKc; omega
  omega

theorem sr2lakrfdH_Kc_ge (L : Sr2LaySpec) (n : ℕ) :
    272 + sr2lakrfleCt L n ≤ sr2lakrfdHK0 L n ∧ L.nb * sr2lakrfdSM L n ≤ sr2lakrfdHK0 L n ∧
    sr2lnkrexDep (sr2lakrfiE (sr2lakrfdSM L n) (sr2lakB L n) (L.nb * (sr2lakB L n + 1))
      (L.nb * sr2lakH L n)) + 5 ≤ sr2lakrfdHK0 L n := by
  unfold sr2lakrfdHK0 sr2lakrfdHKc
  refine ⟨by omega, by omega, by omega⟩

/-- The wrapper bound `bnd = (24 + MD) S^3`. -/
noncomputable def sr2lakrfdHBnd' (MD : ℕ) (ps : List ℕ) : ℕ := sr2lkrwBnd (24 + MD) 3 ps

theorem sr2lakrfdH_end (OUT numR numJ nP Φ MD N numI w : ℕ) (hΦ : Φ ≤ MD)
    (hc : numR * nP + numR * numJ ≤ 4 * (max N 1) ^ 3) :
    sr2lkrfwEnd OUT numR numJ nP Φ ≤
      OUT + sr2lakrfdHBnd' MD (sr2lkrwPs N numR numI numJ w) := by
  unfold sr2lkrfwEnd sr2lakrfdHBnd' sr2lkrwBnd sr2lkrwSum sr2lkrwPs
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  set S := N + numR + numI + numJ + 2 ^ w + 1 with hS
  have h0 : 0 < 2 ^ w := by positivity
  have h1 : max N 1 ≤ S := by omega
  have h2 : (max N 1) ^ 3 ≤ S ^ 3 := Nat.pow_le_pow_left h1 3
  have h3 : 1 ≤ S ^ 3 := Nat.one_le_pow _ _ (by omega)
  nlinarith

theorem sr2lakrfdH_bnd_mono {MD c d N numR numI numJ w : ℕ} (hc : 24 + MD ≤ c) (hd : 3 ≤ d) :
    sr2lakrfdHBnd' MD (sr2lkrwPs N numR numI numJ w) ≤ sr2lakrfdHBnd c d (sr2lkrwPs N numR numI numJ w) := by
  unfold sr2lakrfdHBnd' sr2lakrfdHBnd sr2lkrwBnd
  have h1 : 1 ≤ sr2lkrwSum (sr2lkrwPs N numR numI numJ w) := by
    unfold sr2lkrwSum; omega
  exact Nat.mul_le_mul hc (Nat.pow_le_pow_right h1 hd)

set_option maxHeartbeats 8000000 in
theorem sr2lakrfdH_space {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) (c d : ℕ) (hc : 24 + sr2lakrfdGMD L n ≤ c) (hd : 3 ≤ d) (hBig : Sr2lakBig L n) (hset : Sr2StepSetup S L)
    (hF : Sr2StepFBound S) (hbw : 1 ≤ sr2lakBw L n) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    (hsp : (13 : ℚ) ≤ ((sr2lakBp L n : ℚ) - sr2lakBw L n) * sr2LSlack) (hn : 0 < sr2lakNw L n)
    {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) (QL : Sr2lake0LayW S L n) (X : Sr2lakptExt)
    (Cp : ℕ → ℕ)
    (hPt : ∀ (N : ℕ) (es : List ℕ) (numR numJ nP : ℕ), 1 ≤ N → S.dom (es.map (srExchRate N)) →
      numR ≤ sr2lake8XR S η N es → numJ ≤ sr2lake8XJ S η N es → nP ≤ sr2lake8XP S η N es →
      sr2lakptCCells X numR nP numJ (sr2lakLay L n η N es) +
        sr2lakptCWord X numR nP numJ (sr2lakLay L n η N es) ≤ Cp N)
    {lim : Limits} {dp N : ℕ} {es : List ℕ} {numR numI numJ w nP : ℕ}
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} {csr : SrListCsr inst μ}
    {π : Fin numJ → Fin nP} {POOL SLOTS FR OUT : ℕ}
    (φ : Sr2lakDig (sr2lakLay L n η N es))
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUT)
    (hFR : FR + sr2lagND (sr2lakLay L n η N es) ≤ OUT)
    (hOk : (sr2lakrfdHNeed η Cp QL (sr2lkrwPs N numR numI numJ w)).Ok lim
      (OUT + sr2lakrfdHBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L) dp) :
    Sr2lakrfdNum (numR := numR)
      { lim with space := OUT + sr2lakrfdHBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L +
        sr2lakrfdHCc L n η Cp (fun N => (QL.need η [N]).cells) N }
      (dp + 1) X (sr2lakLay L n η N es) (sr2lakM L) (sr2lakrfdSM L n) φ π (sr2lakMenu L n) POOL FR
      (OUT + sr2lakrfdHBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L)
      (OUT + sr2lakrfdHBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L + 37 +
        18 * (sr2lakLay L n η N es).nB)
      (sr2lakrfdHM L n η Cp N) (sr2lakrfdHM L n η Cp N) (sr2lakrfdHM L n η Cp N)
      (sr2lakrfdHK0 L n) (sr2lakrfdSM L n) (272 + sr2lakrfleCt L n) (sr2lakrfdHK0 L n)
      (sr2lakrfdHM L n η Cp N) (sr2lakrfdHM L n η Cp N) (sr2lakB L n) OUT (sr2lakB L n)
      (L.nb * (sr2lakB L n + 1)) (L.nb * sr2lakH L n) (sr2lakrfdHM L n η Cp N)
      (L.nb * sr2lakrfdSM L n)
      (OUT + sr2lakrfdHBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L +
        sr2lakrfdHCc L n η Cp (fun N => (QL.need η [N]).cells) N + sr2lakrfdHKq L n) := by
  have hlayN := sr2lakrfdH_lay L n η N es
  obtain ⟨hdom', hR, hJ, hP, hcnt, hJ4⟩ := sr2lakrfdH_caps hk hL hset hF hη hηm hpre
  have hCpb := hPt (max N 1) es numR numJ nP (le_max_right _ _) hdom' hR hJ hP
  rw [← hlayN] at hCpb
  have hu1 : numR ≤ sr2lakrfdHU N := by unfold sr2lakrfdHU; omega
  have hu2 : numJ + 1 ≤ sr2lakrfdHU N := by unfold sr2lakrfdHU; omega
  have hok : ∀ (η : ℚ) (N : ℕ) (es : List ℕ), Sr2lagLayOK (sr2lakLay L n η N es) (sr2lakM L) :=
    fun η N es => sr2lakrc_layOK hk hL n hBig η N es
  obtain ⟨hA, hPWa⟩ := sr2lakrfdH_inst hk hL n hok hbw hbig hsp hn hη hpre φ X (sr2lakrfdHU N)
    (Cp (max N 1)) (sr2lakB L n) (L.nb * (sr2lakB L n + 1)) (L.nb * sr2lakH L n) hu1 hu2
    (by omega) (by omega)
  rw [sr2lakrfdHKc_const] at hA hPWa
  have hnB1 := sr2lakrfdH_nB_pos hk hL n hn hη hpre.dom
  have hty := sr2lakro_blkTy_lt L n η N es
  have hnb : 1 ≤ L.nb := by
    have := hty 0 (by omega)
    show 1 ≤ L.nb
    have h0 : (sr2lakLay L n η N es).blkTy 0 < (sr2lakLay L n η N es).nTy := this
    exact lt_of_le_of_lt (Nat.zero_le _) h0
  have hSMb : ∀ β < (sr2lakLay L n η N es).nB, sr2lagSeedCode φ β < sr2lakrfdSM L n := fun β hβ =>
    (sr2lag_seed_lt φ β).trans_le ((Nat.le_add_right _ _).trans
      (sr2lakrfd_hSM L n η N es _ (hty β hβ)))
  obtain ⟨hix, hGG, hmenu⟩ := sr2lakrfd_ie_hyps hk hL n η N es φ (hok η N es) hSMb
  have hgrc : ∀ g < (sr2lagGrp φ).length, sr2lakrfyGrc φ (sr2lakrfdSM L n) g ≤
      L.nb * sr2lakrfdSM L n :=
    fun g hg => (sr2lakrfdG_grc_lt hk hL n η N es φ (hok η N es) hSMb hg).le
  obtain ⟨hKc1, hKc2, hKc3⟩ := sr2lakrfdH_Kc_ge L n
  have hOUTb : sr2lkrfwEnd OUT numR numJ nP (sr2lakrftF (sr2lakM L) φ numR π).Φ.length + 6 ≤
      OUT + sr2lakrfdHBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L + 37 +
        18 * (sr2lakLay L n η N es).nB := by
    have := sr2lakrfdH_end OUT numR numJ nP (sr2lakrftF (sr2lakM L) φ numR π).Φ.length
      (sr2lakrfdGMD L n) N numI w ((sr2lakrfdG_phi_len _).trans ?_) (by omega)
    · have e : sr2lakrfdHBnd' (sr2lakrfdGMD L n) (sr2lkrwPs N numR numI numJ w) ≤
          sr2lakrfdHBnd c d (sr2lkrwPs N numR numI numJ w) :=
        sr2lakrfdH_bnd_mono hc hd
      omega
    · exact sr2lakrfdG_Dm_le (sr2lakzf_frame hk hL n hbig hsp hn hη.le hpre φ).1
  have hwv : ((OUT + sr2lakrfdHBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L +
      sr2lakrfdHCc L n η Cp (fun N => (QL.need η [N]).cells) N + sr2lakrfdHWd L n η Cp N : ℕ) : ℤ) ≤
      lim.word := by
    have h1 : OUT + sr2lakrfdHBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L +
        (sr2lakrfdHCc L n η Cp (fun N => (QL.need η [N]).cells) N + sr2lakrfdHWd L n η Cp N) ≤
        lim.space := hOk.cells
    have h2 : (lim.space : ℤ) ≤ lim.word := hOk.space
    have : OUT + sr2lakrfdHBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L +
      sr2lakrfdHCc L n η Cp (fun N => (QL.need η [N]).cells) N + sr2lakrfdHWd L n η Cp N ≤
        lim.space := by omega
    omega
  have hdep : dp + 1 + 15 < lim.depth := by
    have h : dp + (17 + (QL.need η [N]).depth) ≤ lim.depth := hOk.depth
    omega
  set Sp := OUT + sr2lakrfdHBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L +
    sr2lakrfdHCc L n η Cp (fun N => (QL.need η [N]).cells) N with hSp
  refine sr2lakrfdH_num (lim' := { lim with space := Sp }) (Wd := sr2lakrfdHWd L n η Cp N)
    (Kq := sr2lakrfdHKq L n) hA hPWa rfl (by unfold sr2lakrfdHCc; omega) hwv (by unfold sr2lakrfdHWd; omega) hdep hnB1 hty
    (sr2lakrj_JT_le L n η N es) (sr2lakrfdH_Kn L n η N es) ?_ (sr2lakrfle_rad_le
      (sr2lakrfl_shape L n η N es) (sr2lakrfle_ct L n η N es)) hKc1 (by omega) hFR
    (by have := hpre.pool_below; omega) (Nat.mul_pos hnb (by omega)) ?_ hix ?_ hGG hKc2 hKc3 le_rfl
    hmenu ?_
  · intro j hj
    have := sr2lakrfd_hSM L n η N es j hj
    omega
  · unfold sr2lakrfdSM; omega
  · exact hgrc
  · exact hOUTb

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
# `sr2lake2_fr` (D): the rest of the space side of the fit (`ModSr2LayAffineKindRamFrDoneH22`)

Prefix `sr2lakrfdH`. `sr2lakrfdH_rest`: the layout-writer need, the word and depth room and the
output bound.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-- The restricted space. -/
noncomputable def sr2lakrfdHSp (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (Cp Qc : ℕ → ℕ) (OUT N c d : ℕ)
    (ps : List ℕ) : ℕ :=
  OUT + sr2lakrfdHBnd c d ps + sr2lake0Np L + sr2lakrfdHCc L n η Cp Qc N

set_option maxHeartbeats 4000000 in
theorem sr2lakrfdH_rest {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) (c d : ℕ) (hc : 24 + sr2lakrfdGMD L n ≤ c) (hd : 3 ≤ d) (hset : Sr2StepSetup S L)
    (hF : Sr2StepFBound S) (hbw : 1 ≤ sr2lakBw L n) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    (hsp : (13 : ℚ) ≤ ((sr2lakBp L n : ℚ) - sr2lakBw L n) * sr2LSlack) (hn : 0 < sr2lakNw L n)
    {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) (QL : Sr2lake0LayW S L n)
    (Cp : ℕ → ℕ)
    {lim : Limits} {dp N : ℕ} {es : List ℕ} {numR numI numJ w nP : ℕ}
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} {csr : SrListCsr inst μ}
    {π : Fin numJ → Fin nP} {POOL SLOTS OUT : ℕ}
    (φ : Sr2lakDig (sr2lakLay L n η N es))
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUT)
    (hOk : (sr2lakrfdHNeed η Cp QL (sr2lkrwPs N numR numI numJ w)).Ok lim
      (OUT + sr2lakrfdHBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L) dp) :
    sr2lakrfdHBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L ≤ lim.space ∧
    OUT + sr2lakrfdHBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L +
      sr2lakrfdHCc L n η Cp (fun N => (QL.need η [N]).cells) N ≤ lim.space ∧
    (QL.need η [N]).Ok { lim with space := sr2lakrfdHSp L n η Cp (fun N => (QL.need η [N]).cells) OUT N c d (sr2lkrwPs N numR numI numJ w) }
      (OUT + sr2lakrfdHBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L + 37 +
        18 * (sr2lakLay L n η N es).nB) (dp + 1) ∧
    1 ≤ sr2lakK L n ∧
    (sr2lakK L n + 1 + (OUT + sr2lakrfdHBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L +
      sr2lakrfdHCc L n η Cp (fun N => (QL.need η [N]).cells) N) : ℤ) ≤ lim.word ∧
    ((OUT + sr2lakrfdHBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L +
      sr2lakrfdHCc L n η Cp (fun N => (QL.need η [N]).cells) N +
      (sr2lakLay L n η N es).nB : ℕ) : ℤ) ≤ lim.word ∧
    OUT + sr2lakrfdHBnd c d (sr2lkrwPs N numR numI numJ w) + 4 + L.nb ≤
      OUT + sr2lakrfdHBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L +
        sr2lakrfdHCc L n η Cp (fun N => (QL.need η [N]).cells) N ∧
    dp + 2 < lim.depth ∧
    sr2lkrfwEnd OUT numR numJ nP (sr2lakrftF (sr2lakM L) φ numR π).Φ.length ≤
      OUT + sr2lakrfdHBnd c d (sr2lkrwPs N numR numI numJ w) := by
  obtain ⟨hdom', hR, hJ, hP, hcnt, hJ4⟩ := sr2lakrfdH_caps hk hL hset hF hη hηm hpre
  have hnB1 := sr2lakrfdH_nB_pos hk hL n hn hη hpre.dom
  have hnBle := sr2lakrfle_nB_le hk hL n hbw hη.le hpre.dom
  have hKp := sr2lakK_pos L n
  have hB2 : 2 * sr2lakK L n ≤ sr2lakB L n := by unfold sr2lakB; omega
  have h1 : OUT + sr2lakrfdHBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L +
      (sr2lakrfdHCc L n η Cp (fun N => (QL.need η [N]).cells) N + sr2lakrfdHWd L n η Cp N) ≤
      lim.space := hOk.cells
  have h2 : (lim.space : ℤ) ≤ lim.word := hOk.space
  have h3 : (QL.need η [N]).word ≤ lim.word := hOk.word
  have h4 : dp + (17 + (QL.need η [N]).depth) ≤ lim.depth := hOk.depth
  have hCc : 19 * sr2lakrfleNBm L η N + sr2lakK L n + L.nb + 50 +
      (QL.need η [N]).cells ≤ sr2lakrfdHCc L n η Cp (fun N => (QL.need η [N]).cells) N := by
    unfold sr2lakrfdHCc; beta_reduce; omega
  have hWd : sr2lakB L n + sr2lakrfleNBm L η N ≤ sr2lakrfdHWd L n η Cp N := by
    unfold sr2lakrfdHWd sr2lakrfdHKq; omega
  have hlim : ((OUT + sr2lakrfdHBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L +
      (sr2lakrfdHCc L n η Cp (fun N => (QL.need η [N]).cells) N +
        sr2lakrfdHWd L n η Cp N) : ℕ) : ℤ) ≤ lim.word := by omega
  refine ⟨by omega, by omega, ⟨?_, ?_, ?_, ?_⟩, hKp, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast h3
  · show OUT + sr2lakrfdHBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L + 37 +
      18 * (sr2lakLay L n η N es).nB + (QL.need η [N]).cells ≤
      sr2lakrfdHSp L n η Cp (fun N => (QL.need η [N]).cells) OUT N c d (sr2lkrwPs N numR numI numJ w)
    unfold sr2lakrfdHSp; omega
  · show ((sr2lakrfdHSp L n η Cp (fun N => (QL.need η [N]).cells) OUT N c d
        (sr2lkrwPs N numR numI numJ w) : ℕ) : ℤ) ≤ lim.word
    unfold sr2lakrfdHSp; push_cast at hlim ⊢; omega
  · show dp + 1 + (QL.need η [N]).depth ≤ lim.depth
    omega
  · push_cast at hlim ⊢; omega
  · push_cast at hlim ⊢; omega
  · omega
  · omega
  · have := sr2lakrfdH_end OUT numR numJ nP (sr2lakrftF (sr2lakM L) φ numR π).Φ.length
      (sr2lakrfdGMD L n) N numI w ((sr2lakrfdG_phi_len _).trans
      (sr2lakrfdG_Dm_le (sr2lakzf_frame hk hL n hbig hsp hn hη.le hpre φ).1)) (by omega)
    have hm := sr2lakrfdH_bnd_mono (N := N) (numR := numR) (numI := numI) (numJ := numJ) (w := w)
      hc hd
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
# `sr2lake2_fr` (D): the time functions are monotone (`ModSr2LayAffineKindRamFrDoneH23`)

Prefix `sr2lakrfdH`. Monotonicity of the top-body time in the instance sizes.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

theorem sr2lakrfdH_xT_mono {n n' a a' : ℕ} (hn : n ≤ n') (ha : a ≤ a') :
    sr2lakrfxT n a ≤ sr2lakrfxT n' a' := by
  unfold sr2lakrfxT; gcongr

theorem sr2lakrfdH_f2T_mono {a a' b b' c c' e e' : ℕ} (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c')
    (h4 : e ≤ e') : sr2lkrf2T a b c e ≤ sr2lkrf2T a' b' c' e' := by
  unfold sr2lkrf2T
  have := sr2lakrfdH_xT_mono h3 h4
  gcongr

theorem sr2lakrfdH_YT_mono (Rs : List Sr2IncRec) {numR nP numJ t G X numR' nP' numJ' G' : ℕ}
    (h1 : numR ≤ numR') (h2 : nP ≤ nP') (h3 : numJ ≤ numJ') (h4 : G ≤ G') :
    sr2lakrftYT Rs numR nP numJ t G X ≤ sr2lakrftYT Rs numR' nP' numJ' t G' X := by
  unfold sr2lakrftYT
  have := sr2lakrfdH_f2T_mono h1 h2 (Nat.mul_le_mul_left t h4) (le_refl (sr2lakrfyTe Rs X t))
  have := sr2lakrfdH_f2T_mono h1 h3 (Nat.mul_le_mul_left t h4) (le_refl (sr2lakrfyTe Rs X t))
  omega

theorem sr2lakrfdH_tT_mono {n n' t G G' : ℕ} (hn : n ≤ n') (hG : G ≤ G') :
    sr2lkrftT n t G ≤ sr2lkrftT n' t G' := by
  unfold sr2lkrftT sr2lkrfhT; gcongr

theorem sr2lakrfdH_PT_mono (Rs : List Sr2IncRec) (Ab : List ℕ) {lTD G t nPt nDn nΦ Y K G' nPt' nDn' nΦ' : ℕ}
    (hG : G ≤ G') (h1 : nPt ≤ nPt') (h2 : nDn ≤ nDn') (h3 : nΦ ≤ nΦ') :
    sr2lakrftPT Rs Ab lTD G t nPt nDn nΦ Y K ≤ sr2lakrftPT Rs Ab lTD G' t nPt' nDn' nΦ' Y K := by
  unfold sr2lakrftPT
  have a1 := sr2lakrfdH_xT_mono (n := 6 * G) (n' := 6 * G') (by omega) (le_refl (sr2lakrfhGdT lTD K))
  have a2 := sr2lakrfdH_xT_mono (n := 10) (n' := 10) le_rfl
    (show sr2lakrfhTh G t ≤ sr2lakrfhTh G' t by unfold sr2lakrfhTh; omega)
  have a3 := sr2lakrfdH_xT_mono h3 (show sr2lakrfhTp Rs Ab Y K G ≤ sr2lakrfhTp Rs Ab Y K G' by
    unfold sr2lakrfhTp sr2lakrfhTg; gcongr)
  have a4 := sr2lakrfdH_xT_mono h1 (le_refl 15)
  have a5 := sr2lakrfdH_tT_mono (t := t) h1 hG
  have a6 := sr2lakrfdH_tT_mono (t := t) h2 hG
  omega

/-- The explicit cap form of the top-body time (the point-data time replaced by `ct`). -/
noncomputable def sr2lakrfdHTT (Kn Kk Rr : ℕ) (lay : Sr2lakLay) (Rs : List Sr2IncRec) (Ab : List ℕ)
    (lTD XR XP XJ G Xb Φl Y K tI ct : ℕ) : ℕ :=
  (sr2lakrftGT Kn Kk Rr lay + ct + sr2lkrfcT XJ + sr2lakrftYT Rs XR XP XJ lay.t G Xb + 600) +
    sr2lakrftBT Rs Ab lTD G lay.t (XR * XP) (XR * XJ) Φl Y K + tI + 200

theorem sr2lakrfdH_T_mono {X : Sr2lakptExt} {Kn Kk Rr : ℕ} {lay : Sr2lakLay}
    {Rs : List Sr2IncRec} {Ab : List ℕ} {lTD numR nP numJ G Xb Φl Y K tI XR XP XJ G' Φl' tI' ct : ℕ}
    (hR : numR ≤ XR) (hP : nP ≤ XP) (hJ : numJ ≤ XJ) (hG : G ≤ G') (hΦ : Φl ≤ Φl') (hI : tI ≤ tI')
    (hct : sr2lakptCTime X numR nP numJ lay ≤ ct) :
    sr2lakrfdT X Kn Kk Rr lay Rs Ab lTD numR nP numJ G Xb Φl Y K tI ≤
      sr2lakrfdHTT Kn Kk Rr lay Rs Ab lTD XR XP XJ G' Xb Φl' Y K tI' ct := by
  unfold sr2lakrfdT sr2lakrftAT sr2lakrfdHTT
  have a1 := sr2lakrfdH_YT_mono Rs (t := lay.t) (X := Xb) hR hP hJ hG
  have a2 : sr2lkrfcT numJ ≤ sr2lkrfcT XJ := by unfold sr2lkrfcT; omega
  have a3 : sr2lakrftBT Rs Ab lTD G lay.t (numR * nP) (numR * numJ) Φl Y K ≤
      sr2lakrftBT Rs Ab lTD G' lay.t (XR * XP) (XR * XJ) Φl' Y K := by
    unfold sr2lakrftBT
    have := sr2lakrfdH_PT_mono Rs Ab (lTD := lTD) (t := lay.t) (Y := Y) (K := K) hG
      (Nat.mul_le_mul hR hP) (Nat.mul_le_mul hR hJ) hΦ
    have h2 : sr2lkrfwT (numR * nP) (numR * numJ) Φl ≤ sr2lkrfwT (XR * XP) (XR * XJ) Φl' := by
      have := Nat.mul_le_mul hR hP
      have := Nat.mul_le_mul hR hJ
      unfold sr2lkrfwT; omega
    omega
  omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# `sr2lake2_fr` (D): the time side of the fit (`ModSr2LayAffineKindRamFrDoneH24`)

Prefix `sr2lakrfdH`. `sr2lakrfdHTfr` is the time at the caps (a function of `(N, es)` only), and
`sr2lakrfdH_time` the bound of the wrapper time of an instance by it.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

theorem sr2lakrfdH_IeT_mono {G G' GG mi : ℕ} (h : G ≤ G') :
    sr2lakrfdIeT G GG mi ≤ sr2lakrfdIeT G' GG mi := by
  unfold sr2lakrfdIeT sr2lakrfxT sr2lakrfiT; gcongr

/-- The time at the caps. -/
noncomputable def sr2lakrfdHTfr (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (X : Sr2lakptExt)
    (Cp : ℕ → ℕ) (QLT : ℚ → ℕ → List ℕ → ℕ) (TP : ℚ → ℕ → List ℕ → ℕ) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lakrfdWT L.nb (sr2lakLay L n η N es).nB (sr2lakK L n) (QLT η N es)
    (sr2lakrfdHTT (sr2lakrfdHK0 L n) (sr2lakrfdSM L n) (272 + sr2lakrfleCt L n)
      (sr2lakLay L n η N es) (sr2lakrfyRsA (sr2lakLay L n η N es) (sr2lakrfdSM L n))
      (sr2lakrfyAbA (sr2lakLay L n η N es) (sr2lakrfdSM L n))
      (sr2lakrfhTD (sr2lakLay L n η N es) (sr2lakM L) (sr2lakrfdSM L n)).length
      (sr2lake8XR S η (max N 1) es) (sr2lake8XP S η (max N 1) es) (sr2lake8XJ S η (max N 1) es)
      (L.nb * sr2lakH L n) (sr2lakrfdHK0 L n) (sr2lakrfdGMD L n) (sr2lakrfdHM L n η Cp N)
      (sr2lakB L n)
      (sr2lakrfdIeT (L.nb * sr2lakH L n) (L.nb * sr2lakH L n) (L.nb * (sr2lakB L n + 1)))
      (TP η (max N 1) es))

theorem sr2lakrfdH_time {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) (hBig : Sr2lakBig L n) (hset : Sr2StepSetup S L)
    (hF : Sr2StepFBound S) (hbw : 1 ≤ sr2lakBw L n) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    (hsp : (13 : ℚ) ≤ ((sr2lakBp L n : ℚ) - sr2lakBw L n) * sr2LSlack) (hn : 0 < sr2lakNw L n)
    {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) (QL : Sr2lake0LayW S L n) (X : Sr2lakptExt)
    (Cp : ℕ → ℕ) (TP : ℚ → ℕ → List ℕ → ℕ)
    (hTP : ∀ (N : ℕ) (es : List ℕ) (numR numJ nP : ℕ), 1 ≤ N → S.dom (es.map (srExchRate N)) →
      numR ≤ sr2lake8XR S η N es → numJ ≤ sr2lake8XJ S η N es → nP ≤ sr2lake8XP S η N es →
      sr2lakptCTime X numR nP numJ (sr2lakLay L n η N es) ≤ TP η N es)
    {lim : Limits} {N : ℕ} {es : List ℕ} {numR numI numJ w nP : ℕ}
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} {csr : SrListCsr inst μ}
    {π : Fin numJ → Fin nP} {POOL SLOTS OUT : ℕ}
    (φ : Sr2lakDig (sr2lakLay L n η N es))
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUT) :
    sr2lakrfdWT L.nb (sr2lakLay L n η N es).nB (sr2lakK L n) (QL.T η N es)
      (sr2lakrfdG_TT (numR := numR) L n η N es X (sr2lakrfdHK0 L n) (sr2lakrfdSM L n)
        (272 + sr2lakrfleCt L n) (sr2lakrfdHK0 L n) (sr2lakrfdHM L n η Cp N) (sr2lakB L n) φ π) ≤
      sr2lakrfdHTfr S L n η X Cp QL.T TP N es := by
  obtain ⟨hdom', hR, hJ, hP, hcnt, hJ4⟩ := sr2lakrfdH_caps hk hL hset hF hη hηm hpre
  have hlayN := sr2lakrfdH_lay L n η N es
  have hct := hTP (max N 1) es numR numJ nP (le_max_right _ _) hdom' hR hJ hP
  rw [← hlayN] at hct
  have hok : ∀ (η : ℚ) (N : ℕ) (es : List ℕ), Sr2lagLayOK (sr2lakLay L n η N es) (sr2lakM L) :=
    fun η N es => sr2lakrc_layOK hk hL n hBig η N es
  have hty := sr2lakro_blkTy_lt L n η N es
  have hSMb : ∀ β < (sr2lakLay L n η N es).nB, sr2lagSeedCode φ β < sr2lakrfdSM L n := fun β hβ =>
    (sr2lag_seed_lt φ β).trans_le ((Nat.le_add_right _ _).trans
      (sr2lakrfd_hSM L n η N es _ (hty β hβ)))
  obtain ⟨-, hGG, -⟩ := sr2lakrfd_ie_hyps hk hL n η N es φ (hok η N es) hSMb
  have hphi : (sr2lakrftF (sr2lakM L) φ numR π).Φ.length ≤ sr2lakrfdGMD L n :=
    (sr2lakrfdG_phi_len _).trans
      (sr2lakrfdG_Dm_le (sr2lakzf_frame hk hL n hbig hsp hn hη.le hpre φ).1)
  unfold sr2lakrfdHTfr sr2lakrfdWT sr2lakrfdG_TT
  have := sr2lakrfdH_T_mono (X := X) (Kn := sr2lakrfdHK0 L n) (Kk := sr2lakrfdSM L n)
    (Rr := 272 + sr2lakrfleCt L n) (lay := sr2lakLay L n η N es)
    (Rs := sr2lakrfyRsA (sr2lakLay L n η N es) (sr2lakrfdSM L n))
    (Ab := sr2lakrfyAbA (sr2lakLay L n η N es) (sr2lakrfdSM L n))
    (lTD := (sr2lakrfhTD (sr2lakLay L n η N es) (sr2lakM L) (sr2lakrfdSM L n)).length)
    (Xb := sr2lakrfdHK0 L n) (Y := sr2lakrfdHM L n η Cp N) (K := sr2lakB L n)
    (tI := sr2lakrfdIeT (sr2lagGrp φ).length (L.nb * sr2lakH L n) (L.nb * (sr2lakB L n + 1)))
    (XR := sr2lake8XR S η (max N 1) es) (XP := sr2lake8XP S η (max N 1) es)
    (XJ := sr2lake8XJ S η (max N 1) es) (G' := L.nb * sr2lakH L n) (Φl' := sr2lakrfdGMD L n)
    (tI' := sr2lakrfdIeT (L.nb * sr2lakH L n) (L.nb * sr2lakH L n) (L.nb * (sr2lakB L n + 1)))
    (ct := TP η (max N 1) es) hR hP hJ hGG hphi (sr2lakrfdH_IeT_mono hGG) hct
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
# `sr2lake2_fr` (D): the fit (`ModSr2LayAffineKindRamFrDoneH25`)

Prefix `sr2lakrfdH`. `sr2lakrfdH_fit`: `Sr2lakrfdFit` for the need `sr2lakrfdHNeed`, the time
`sr2lakrfdHTfr` and the bound `(24 + MD) S^3`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

set_option maxHeartbeats 8000000 in
theorem sr2lakrfdH_fit {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) (c d : ℕ) (hc : 24 + sr2lakrfdGMD L n ≤ c) (hd : 3 ≤ d) (hBig : Sr2lakBig L n) (hset : Sr2StepSetup S L)
    (hF : Sr2StepFBound S) (hbw : 1 ≤ sr2lakBw L n) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    (hsp : (13 : ℚ) ≤ ((sr2lakBp L n : ℚ) - sr2lakBw L n) * sr2LSlack) (hn : 0 < sr2lakNw L n)
    {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) (QL : Sr2lake0LayW S L n) (X : Sr2lakptExt)
    (Cp : ℕ → ℕ) (TP : ℚ → ℕ → List ℕ → ℕ)
    (hPt : ∀ (N : ℕ) (es : List ℕ) (numR numJ nP : ℕ), 1 ≤ N → S.dom (es.map (srExchRate N)) →
      numR ≤ sr2lake8XR S η N es → numJ ≤ sr2lake8XJ S η N es → nP ≤ sr2lake8XP S η N es →
      sr2lakptCCells X numR nP numJ (sr2lakLay L n η N es) +
        sr2lakptCWord X numR nP numJ (sr2lakLay L n η N es) ≤ Cp N)
    (hTP : ∀ (N : ℕ) (es : List ℕ) (numR numJ nP : ℕ), 1 ≤ N → S.dom (es.map (srExchRate N)) →
      numR ≤ sr2lake8XR S η N es → numJ ≤ sr2lake8XJ S η N es → nP ≤ sr2lake8XP S η N es →
      sr2lakptCTime X numR nP numJ (sr2lakLay L n η N es) ≤ TP η N es) :
    Sr2lakrfdFit S L n η QL X (sr2lakrfdHNeed η Cp QL) (sr2lakrfdHTfr S L n η X Cp QL.T TP)
      c d := by
  intro lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUT φ hpre hND hOk
  have hOk' : (sr2lakrfdHNeed η Cp QL (sr2lkrwPs N numR numI numJ w)).Ok lim
      (OUT + sr2lakrfdHBnd c d (sr2lkrwPs N numR numI numJ w) + sr2lake0Np L) dp := hOk
  have hnum := sr2lakrfdH_space hk hL n c d hc hd hBig hset hF hbw hbig hsp hn hη hηm QL X Cp hPt φ hpre hND
    hOk'
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := sr2lakrfdH_rest hk hL n c d hc hd hset hF hbw hbig hsp hn hη hηm
    QL Cp φ hpre hOk'
  have ht := sr2lakrfdH_time hk hL n hBig hset hF hbw hbig hsp hn hη hηm QL X Cp TP hTP φ hpre
  refine ⟨sr2lakrfdHSp L n η Cp (fun N => (QL.need η [N]).cells) OUT N c d
    (sr2lkrwPs N numR numI numJ w), _, _, _, _, _, _, _, _, _, _, _, _, _, r2, hnum, r3, r4, ?_, ?_,
    r7, r8, r9, ht⟩
  · have := r5; push_cast at this ⊢; unfold sr2lakrfdHSp; push_cast; linarith
  · have := r6; push_cast at this ⊢; unfold sr2lakrfdHSp; push_cast; linarith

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
# `sr2lake2_fr` (D): polynomial bounds of the time pieces (`ModSr2LayAffineKindRamFrDoneH26`)

Prefix `sr2lakrfdH`. With `Q ≥ nB, t, 1`: every piece is at most a constant times `Q^6`
(times the point counts for the count-proportional pieces).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

theorem sr2lakrfdH_qpow {Q i : ℕ} (hQ : 1 ≤ Q) (h : i ≤ 6) : Q ^ i ≤ Q ^ 6 :=
  Nat.pow_le_pow_right hQ h

theorem sr2lakrfdH_grT_le {nB t Q : ℕ} (hQ : 1 ≤ Q) (h1 : nB ≤ Q) (h2 : t ≤ Q) :
    sr2lakrfgrT nB t ≤ 20000 * Q ^ 6 := by
  have hm : sr2lakrfgrT nB t ≤ sr2lakrfgrT Q Q := by
    unfold sr2lakrfgrT sr2lakrfxT
    gcongr
  refine hm.trans ?_
  unfold sr2lakrfgrT sr2lakrfxT
  have q1 := sr2lakrfdH_qpow (i := 1) hQ (by norm_num)
  have q2 := sr2lakrfdH_qpow (i := 2) hQ (by norm_num)
  have q3 := sr2lakrfdH_qpow (i := 3) hQ (by norm_num)
  have q4 := sr2lakrfdH_qpow (i := 4) hQ (by norm_num)
  have q5 := sr2lakrfdH_qpow (i := 5) hQ (by norm_num)
  have q0 := sr2lakrfdH_qpow (i := 0) hQ (by norm_num)
  simp only [pow_one, pow_zero] at q1 q0
  ring_nf
  nlinarith

theorem sr2lakrfdH_GT_le {Kn Kk R : ℕ} {lay : Sr2lakLay} {Q : ℕ} (hQ : 1 ≤ Q) (h1 : lay.nB ≤ Q)
    (h2 : lay.t ≤ Q) :
    sr2lakrftGT Kn Kk R lay ≤ (sr2lakrfgTRC Kn Kk R lay + 30000) * Q ^ 6 := by
  have g := sr2lakrfdH_grT_le hQ h1 h2
  unfold sr2lakrftGT sr2lakrfxT
  have q1 := sr2lakrfdH_qpow (i := 1) hQ (by norm_num)
  have q2 := sr2lakrfdH_qpow (i := 2) hQ (by norm_num)
  have q0 := sr2lakrfdH_qpow (i := 0) hQ (by norm_num)
  simp only [pow_one, pow_zero] at q1 q0
  have e1 : lay.nB * (sr2lakrfgTRC Kn Kk R lay + 120) ≤ (sr2lakrfgTRC Kn Kk R lay + 120) * Q ^ 6 :=
    by nlinarith
  have e2 : lay.nB * (300 * lay.nB + 400 + 120) ≤ 820 * Q ^ 6 := by nlinarith
  nlinarith

/-- The stage-Y time. -/
theorem sr2lakrfdH_YT_le (Rs : List Sr2IncRec) {numR nP numJ t G X Q : ℕ} (hQ : 1 ≤ Q)
    (ht : t ≤ Q) :
    sr2lakrftYT Rs numR nP numJ t G X ≤
      (numR * nP + numR * numJ + 1) * ((3 * (G * (sr2lakrfyTe Rs X 0 + 150) + 90) + 400) * Q ^ 2) := by
  have hTe : sr2lakrfyTe Rs X t ≤ sr2lakrfyTe Rs X 0 + 30 * t := by
    unfold sr2lakrfyTe; omega
  set T0 := sr2lakrfyTe Rs X 0
  have hin : t * G * (sr2lakrfyTe Rs X t + 120) + 10 + 80 ≤ (G * (T0 + 150) + 90) * Q ^ 2 := by
    have h1 : t * G * (sr2lakrfyTe Rs X t + 120) ≤ Q * G * (T0 + 30 * Q + 120) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ ht) (by omega)
    have h2 : Q ≤ Q ^ 2 := by nlinarith
    have h3 : 1 ≤ Q ^ 2 := by nlinarith
    nlinarith [Nat.zero_le (G * T0), Nat.zero_le (G * Q), Nat.zero_le (G * T0 * Q), Nat.zero_le (G * Q * Q)]
  unfold sr2lakrftYT sr2lkrf2T sr2lakrfxT
  have e1 : numR * nP * ((t * G) * (sr2lakrfyTe Rs X t + 120) + 10 + 80) ≤
      numR * nP * ((G * (T0 + 150) + 90) * Q ^ 2) := Nat.mul_le_mul_left _ hin
  have e2 : numR * numJ * ((t * G) * (sr2lakrfyTe Rs X t + 120) + 10 + 80) ≤
      numR * numJ * ((G * (T0 + 150) + 90) * Q ^ 2) := Nat.mul_le_mul_left _ hin
  have h3 : 1 ≤ Q ^ 2 := by nlinarith
  have hC : (3 * (G * (T0 + 150) + 90) + 400) * Q ^ 2 =
      3 * ((G * (T0 + 150) + 90) * Q ^ 2) + 400 * Q ^ 2 := by ring
  rw [hC]
  generalize (G * (T0 + 150) + 90) * Q ^ 2 = I at *
  generalize numR * nP = p1 at *
  generalize numR * numJ = p2 at *
  generalize t * G * (sr2lakrfyTe Rs X t + 120) + 10 + 80 = Ex at *
  nlinarith [Nat.zero_le I, Nat.zero_le p1, Nat.zero_le p2, Nat.zero_le (p1 * I), Nat.zero_le (p2 * I),
    Nat.zero_le (p1 * Q ^ 2), Nat.zero_le (p2 * Q ^ 2)]

/-- The count-proportional part of stage P. -/
theorem sr2lakrfdH_PT_le (Rs : List Sr2IncRec) (Ab : List ℕ) {lTD G t a b nΦ Y K Q : ℕ}
    (hQ : 1 ≤ Q) (ht : t ≤ Q) :
    sr2lakrftPT Rs Ab lTD G t a b nΦ Y K ≤ (a + b + 1) * ((60 * G + 500) * Q) +
      (sr2lakrfxT (6 * G) (sr2lakrfhGdT lTD K) + sr2lakrfxT 10 (sr2lakrfhTh G t) +
        sr2lakrfxT nΦ (sr2lakrfhTp Rs Ab Y K G) + 500) := by
  unfold sr2lakrftPT sr2lkrftT sr2lkrfhT sr2lakrfxT
  have h1 : t * (20 * G + 24) ≤ Q * (20 * G + 24) := Nat.mul_le_mul_right _ ht
  have h2 : a * (t * (20 * G + 24) + 6 + 29) ≤ a * (Q * (20 * G + 24) + 35) := Nat.mul_le_mul_left _ (by omega)
  have h3 : b * (t * (20 * G + 24) + 6 + 29) ≤ b * (Q * (20 * G + 24) + 35) := Nat.mul_le_mul_left _ (by omega)
  have h4 : a * (Q * (20 * G + 24) + 35) ≤ a * ((60 * G + 500) * Q) := by
    apply Nat.mul_le_mul_left; nlinarith
  have h5 : b * (Q * (20 * G + 24) + 35) ≤ b * ((60 * G + 500) * Q) := by
    apply Nat.mul_le_mul_left; nlinarith
  have h6 : a * 135 ≤ a * ((60 * G + 500) * Q) := by
    apply Nat.mul_le_mul_left; nlinarith
  nlinarith [Nat.zero_le a, Nat.zero_le b, Nat.zero_le ((60 * G + 500) * Q)]

/-- `Tp` is affine in the long-division time. -/
theorem sr2lakrfdH_Tp_eq (Rs : List Sr2IncRec) (Ab : List ℕ) (Y K G : ℕ) :
    sr2lakrfhTp Rs Ab Y K G =
      (2000 + 400 * G + G * (3000 + 1000 * G + 3 * sr2lkrfrTT Rs + 15 * Ab.length +
        K * (1500 + 195 * K + sr2lkrfphT Rs Ab + 50) + 50)) +
      (4 + G * (6 + K * 6)) * sr2lnkrexmLdT Y Y := by
  unfold sr2lakrfhTp sr2lakrfhTg sr2lakrfhTc
  ring

/-- The constants of the top-body time. -/
noncomputable def sr2lakrfdHCb (TRC Te0 G GdT Φ c0 c1 tI : ℕ) : ℕ :=
  (TRC + 30000) + 23 + (3 * (G * (Te0 + 150) + 90) + 400) + (60 * G + 500) +
    (6 * G * (GdT + 120) + 27400 + 8000 * G + 650 + Φ * (c0 + c1 + 120)) + (51 + 17 * Φ + 200) +
    tI + 2000

theorem sr2lakrfdH_rest_le (Rs : List Sr2IncRec) (Ab : List ℕ) {lTD G t nΦ Y K Q : ℕ}
    (hQ : 1 ≤ Q) (ht : t ≤ Q) (hL : sr2lnkrexmLdT Y Y ≤ Q) :
    sr2lakrfxT (6 * G) (sr2lakrfhGdT lTD K) + sr2lakrfxT 10 (sr2lakrfhTh G t) +
        sr2lakrfxT nΦ (sr2lakrfhTp Rs Ab Y K G) + 500 ≤
      (6 * G * (sr2lakrfhGdT lTD K + 120) + 27400 + 8000 * G + 650 + nΦ *
        ((2000 + 400 * G + G * (3000 + 1000 * G + 3 * sr2lkrfrTT Rs + 15 * Ab.length +
        K * (1500 + 195 * K + sr2lkrfphT Rs Ab + 50) + 50)) + (4 + G * (6 + K * 6)) + 120)) * Q := by
  rw [sr2lakrfdH_Tp_eq]
  unfold sr2lakrfxT sr2lakrfhTh
  set c0 := (2000 + 400 * G + G * (3000 + 1000 * G + 3 * sr2lkrfrTT Rs + 15 * Ab.length +
        K * (1500 + 195 * K + sr2lkrfphT Rs Ab + 50) + 50))
  set c1 := 4 + G * (6 + K * 6)
  set mL := sr2lnkrexmLdT Y Y
  have h1 : nΦ * (c0 + c1 * mL + 120) ≤ nΦ * (c0 + c1 + 120) * Q := by
    have : c1 * mL ≤ c1 * Q := Nat.mul_le_mul_left _ hL
    have h2 : c0 + c1 * mL + 120 ≤ (c0 + c1 + 120) * Q := by nlinarith [Nat.zero_le c0, Nat.zero_le c1]
    calc nΦ * (c0 + c1 * mL + 120) ≤ nΦ * ((c0 + c1 + 120) * Q) := Nat.mul_le_mul_left _ h2
      _ = _ := by ring
  nlinarith [Nat.zero_le G, Nat.zero_le (G * Q), Nat.zero_le (6 * G * (sr2lakrfhGdT lTD K + 120))]

/-- The constant of `Tp`. -/
def sr2lakrfdHc0 (Rs : List Sr2IncRec) (Ab : List ℕ) (K G : ℕ) : ℕ :=
  2000 + 400 * G + G * (3000 + 1000 * G + 3 * sr2lkrfrTT Rs + 15 * Ab.length +
    K * (1500 + 195 * K + sr2lkrfphT Rs Ab + 50) + 50)

/-- The long-division coefficient of `Tp`. -/
def sr2lakrfdHc1 (K G : ℕ) : ℕ := 4 + G * (6 + K * 6)

set_option maxHeartbeats 4000000 in
theorem sr2lakrfdH_TT_le {Kn Kk Rr : ℕ} {lay : Sr2lakLay} {Rs : List Sr2IncRec} {Ab : List ℕ}
    {lTD XR XP XJ G Xb Φl Y K tI ct Q : ℕ} (hQ : 1 ≤ Q) (h1 : lay.nB ≤ Q) (h2 : lay.t ≤ Q)
    (hL : sr2lnkrexmLdT Y Y ≤ Q) :
    sr2lakrfdHTT Kn Kk Rr lay Rs Ab lTD XR XP XJ G Xb Φl Y K tI ct ≤
      ct + sr2lakrfdHCb (sr2lakrfgTRC Kn Kk Rr lay) (sr2lakrfyTe Rs Xb 0) G
        (sr2lakrfhGdT lTD K) Φl (sr2lakrfdHc0 Rs Ab K G) (sr2lakrfdHc1 K G) tI *
        ((XR * XP + XR * XJ + XJ + 1) * Q ^ 6) := by
  unfold sr2lakrfdHTT sr2lakrftBT sr2lkrfwT sr2lkrfcT
  have gt := sr2lakrfdH_GT_le (Kn := Kn) (Kk := Kk) (R := Rr) (lay := lay) hQ h1 h2
  have yt := sr2lakrfdH_YT_le Rs (numR := XR) (nP := XP) (numJ := XJ) (G := G) (X := Xb) hQ h2
  have pt := sr2lakrfdH_PT_le Rs Ab (lTD := lTD) (G := G) (t := lay.t) (a := XR * XP)
    (b := XR * XJ) (nΦ := Φl) (Y := Y) (K := K) hQ h2
  have rt := sr2lakrfdH_rest_le Rs Ab (lTD := lTD) (G := G) (t := lay.t) (nΦ := Φl) (Y := Y)
    (K := K) hQ h2 hL
  have rt' : (6 * G * (sr2lakrfhGdT lTD K + 120) + 27400 + 8000 * G + 650 + Φl *
        (sr2lakrfdHc0 Rs Ab K G + sr2lakrfdHc1 K G + 120)) * Q ≤
      (6 * G * (sr2lakrfhGdT lTD K + 120) + 27400 + 8000 * G + 650 + Φl *
        (sr2lakrfdHc0 Rs Ab K G + sr2lakrfdHc1 K G + 120)) * ((XR * XP + XR * XJ + XJ + 1) * Q ^ 6) := by
    apply Nat.mul_le_mul_left
    have : Q ≤ Q ^ 6 := by nlinarith [sr2lakrfdH_qpow (i := 1) hQ (by norm_num)]
    nlinarith [Nat.zero_le (XR * XP + XR * XJ + XJ)]
  have q2 := sr2lakrfdH_qpow (i := 2) hQ (by norm_num)
  have q1 := sr2lakrfdH_qpow (i := 1) hQ (by norm_num)
  have q6 : 1 ≤ Q ^ 6 := Nat.one_le_pow _ _ hQ
  unfold sr2lakrfdHCb
  generalize Q ^ 6 = P at *
  generalize XR * XP = a at *
  generalize XR * XJ = b at *
  set Z := a + b + XJ + 1 with hZ
  have hZ1 : 1 ≤ Z := by omega
  have hQP : Q ≤ P := by simpa using q1
  have hZP : 1 ≤ Z * P := Nat.mul_pos hZ1 q6
  set CY := 3 * (G * (sr2lakrfyTe Rs Xb 0 + 150) + 90) + 400
  set CP := 60 * G + 500
  have s1 : (a + b + 1) * (CY * Q ^ 2) ≤ CY * (Z * P) := by
    calc (a + b + 1) * (CY * Q ^ 2) ≤ Z * (CY * P) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ q2)
      _ = _ := by ring
  have s2 : (a + b + 1) * (CP * Q) ≤ CP * (Z * P) := by
    calc (a + b + 1) * (CP * Q) ≤ Z * (CP * P) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hQP)
      _ = _ := by ring
  have s3 : (sr2lakrfgTRC Kn Kk Rr lay + 30000) * P ≤ (sr2lakrfgTRC Kn Kk Rr lay + 30000) * (Z * P) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hZ1)
  have s4 : 23 * 1 ≤ 23 * (Z * P) := Nat.mul_le_mul_left _ hZP
  have s5 : 17 * XJ ≤ 17 * (Z * P) := by
    have : XJ ≤ Z * P := by nlinarith
    omega
  have s6 : (51 + 17 * Φl + 200) * 1 ≤ (51 + 17 * Φl + 200) * (Z * P) := Nat.mul_le_mul_left _ hZP
  have s7 : 51 * a + 17 * b ≤ 51 * (Z * P) := by
    have : a + b ≤ Z * P := by nlinarith
    omega
  have s8 : (tI + 2000) * 1 ≤ (tI + 2000) * (Z * P) := Nat.mul_le_mul_left _ hZP
  have s9 : 17 * Φl ≤ 17 * Φl * (Z * P) := Nat.le_mul_of_pos_right _ hZP
  unfold sr2lakrfdHc0 sr2lakrfdHc1 at rt' ⊢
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
# `sr2lake2_fr` (D): the polylogarithmic scale (`ModSr2LayAffineKindRamFrDoneH27`)

Prefix `sr2lakrfdH`. With `ν = log₂ N + 1`: `nB ≤ c ν` and the long-division time of a polynomially
bounded `Y` is at most `c ν²`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

theorem sr2lakrfdH_log_poly {A e N Y : ℕ} (hY : Y ≤ A * (N + 1) ^ e) :
    Nat.log2 Y ≤ (A + e) * (Nat.log2 N + 1) := by
  rcases Nat.eq_zero_or_pos Y with rfl | hY0
  · simp
  have hN : N + 1 ≤ 2 ^ (Nat.log2 N + 1) := by
    have := Nat.lt_log2_self (n := N)
    have h2 : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
    omega
  have h1 : Y < 2 ^ (A + (Nat.log2 N + 1) * e) := by
    have hA : A < 2 ^ A := Nat.lt_two_pow_self
    have hp : (N + 1) ^ e ≤ (2 ^ (Nat.log2 N + 1)) ^ e := Nat.pow_le_pow_left hN e
    have hy : 1 ≤ (2 ^ (Nat.log2 N + 1)) ^ e := Nat.one_le_pow _ _ (by positivity)
    calc Y ≤ A * (N + 1) ^ e := hY
      _ ≤ A * (2 ^ (Nat.log2 N + 1)) ^ e := Nat.mul_le_mul_left _ hp
      _ < 2 ^ A * (2 ^ (Nat.log2 N + 1)) ^ e := Nat.mul_lt_mul_of_pos_right hA hy
      _ = 2 ^ (A + (Nat.log2 N + 1) * e) := by rw [← pow_mul, ← pow_add]
  have := (Nat.log2_lt (by omega)).2 h1
  nlinarith

theorem sr2lakrfdH_mL_le {A e N Y : ℕ} (hY : Y ≤ A * (N + 1) ^ e) :
    sr2lnkrexmLdT Y Y ≤ 1500 * (A + e + 2) ^ 2 * (Nat.log2 N + 1) ^ 2 := by
  have hl := sr2lakrfdH_log_poly hY
  unfold sr2lnkrexmLdT srLog2Steps
  set ν := Nat.log2 N + 1 with hν
  have hν1 : 1 ≤ ν := by omega
  set l := Nat.log2 Y
  set c := A + e
  have h1 : l ≤ c * ν := hl
  have h2 : (l + 2) * (30 * l + 700) ≤ (c * ν + 2) * (30 * (c * ν) + 700) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : c * ν ≤ (c + 2) * ν := by nlinarith
  have h4 : (c + 2) * ν ≥ 2 := by nlinarith
  nlinarith [Nat.zero_le (c * ν), Nat.zero_le (c * ν * ν), Nat.zero_le (c * c * ν * ν),
    Nat.zero_le c]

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
# `sr2lake2_fr` (D): the time at the caps is the sum of its parts (`ModSr2LayAffineKindRamFrDoneH28`)

Prefix `sr2lakrfdH`. `sr2lakrfdH_Tfr_le`: `Tfr ≤ QL.T + TP + CE (Z ν^12)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-- The constant of the time bound (depends on the layout only through its types). -/
noncomputable def sr2lakrfdHCE (L : Sr2LaySpec) (n : ℕ) (lay : Sr2lakLay) (Cq : ℕ) : ℕ :=
  sr2lakrfdHCb (sr2lakrfgTRC (sr2lakrfdHK0 L n) (sr2lakrfdSM L n) (272 + sr2lakrfleCt L n) lay)
    (sr2lakrfyTe (sr2lakrfyRsA lay (sr2lakrfdSM L n)) (sr2lakrfdHK0 L n) 0) (L.nb * sr2lakH L n)
    (sr2lakrfhGdT (sr2lakrfhTD lay (sr2lakM L) (sr2lakrfdSM L n)).length (sr2lakB L n))
    (sr2lakrfdGMD L n)
    (sr2lakrfdHc0 (sr2lakrfyRsA lay (sr2lakrfdSM L n)) (sr2lakrfyAbA lay (sr2lakrfdSM L n))
      (sr2lakB L n) (L.nb * sr2lakH L n))
    (sr2lakrfdHc1 (sr2lakB L n) (L.nb * sr2lakH L n))
    (sr2lakrfdIeT (L.nb * sr2lakH L n) (L.nb * sr2lakH L n) (L.nb * (sr2lakB L n + 1))) * Cq ^ 6 +
    (5 * L.nb + 30 * Cq + 400)

theorem sr2lakrfdHCE_const (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) (Cq : ℕ) :
    sr2lakrfdHCE L n (sr2lakLay L n η N es) Cq = sr2lakrfdHCE L n (sr2lakLay L n 0 0 []) Cq := rfl

theorem sr2lakrfdH_arith {nb QLT srd HT TP Cb Cq6 c W : ℕ} (tt : HT ≤ TP + Cb * (Cq6 * W))
    (key : nb + srd + 300 ≤ c * W) :
    nb + QLT + srd + HT + 300 ≤ QLT + TP + (Cb * Cq6 + c) * W := by
  have : (Cb * Cq6 + c) * W = Cb * (Cq6 * W) + c * W := by ring
  rw [this]; omega

theorem sr2lakrfdH_key {nb srd Q Cq W : ℕ} (hW : 1 ≤ W) (hQb : Q ≤ Cq * W)
    (hs : srd ≤ 30 * Q + 35) : 5 * nb + srd + 300 ≤ (5 * nb + 30 * Cq + 400) * W := by
  have a1 : 5 * nb ≤ 5 * nb * W := Nat.le_mul_of_pos_right _ hW
  have a2 : 30 * Q ≤ 30 * Cq * W := by
    have := Nat.mul_le_mul_left 30 hQb
    linarith
  have a3 : 335 ≤ 400 * W := by omega
  have : (5 * nb + 30 * Cq + 400) * W = 5 * nb * W + 30 * Cq * W + 400 * W := by ring
  omega

theorem sr2lakrfdH_facts {ν Cq Q Z nB K : ℕ} (hν1 : 1 ≤ ν) (hQ : Q = Cq * ν ^ 2) (hZ1 : 1 ≤ Z)
    (hnB : nB ≤ Q) :
    Q ≤ Cq * (Z * ν ^ 12) ∧ srDivNatSteps nB K ≤ 30 * Q + 35 ∧ Q ^ 6 = Cq ^ 6 * ν ^ 12 ∧
      Z * (Cq ^ 6 * ν ^ 12) = Cq ^ 6 * (Z * ν ^ 12) ∧ 1 ≤ Z * ν ^ 12 := by
  have hν12 : ν ^ 2 ≤ ν ^ 12 := Nat.pow_le_pow_right hν1 (by norm_num)
  have hZν : ν ^ 2 ≤ Z * ν ^ 12 := hν12.trans (Nat.le_mul_of_pos_left _ hZ1)
  refine ⟨hQ ▸ Nat.mul_le_mul_left _ hZν, ?_, by rw [hQ]; ring, by ring,
    Nat.mul_pos hZ1 (by positivity)⟩
  unfold srDivNatSteps
  have := Nat.div_le_self nB K
  omega

set_option maxHeartbeats 8000000 in
theorem sr2lakrfdH_Tfr_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) (hbw : 1 ≤ sr2lakBw L n) (hn : 0 < sr2lakNw L n) {η : ℚ}
    (hη : 0 < η) (X : Sr2lakptExt) (Cp : ℕ → ℕ) {A e : ℕ} (hM : ∀ N, sr2lakrfdHM L n η Cp N ≤ A * (N + 1) ^ e)
    (QLT TP : ℚ → ℕ → List ℕ → ℕ) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    sr2lakrfdHTfr S L n η X Cp QLT TP N es ≤ QLT η N es + TP η N es +
      sr2lakrfdHCE L n (sr2lakLay L n 0 0 [])
        (⌈1 + η / sr2lnksDel L⌉₊ + L.nb + 1500 * (A + e + 2) ^ 2) *
      ((sr2lake8XR S η N es * sr2lake8XP S η N es + sr2lake8XR S η N es * sr2lake8XJ S η N es +
        sr2lake8XJ S η N es + 1) * (Nat.log2 N + 1) ^ 12) := by
  have hmax : max N 1 = N := max_eq_left hN
  unfold sr2lakrfdHTfr sr2lakrfdWT
  rw [hmax]
  set ν := Nat.log2 N + 1 with hν
  have hν1 : 1 ≤ ν := by omega
  set c1 := ⌈1 + η / sr2lnksDel L⌉₊ + L.nb with hc1
  set Cq := c1 + 1500 * (A + e + 2) ^ 2 with hCq
  set Q := Cq * ν ^ 2 with hQ
  have hCq1 : 1 ≤ Cq := by
    have : 1 ≤ (A + e + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have hQ1 : 1 ≤ Q := Nat.mul_pos hCq1 (by positivity)
  have hnB1 := sr2lakrfdH_nB_pos hk hL n hn hη hdom
  have hnBle := sr2lakrfle_nB_le hk hL n hbw hη.le hdom
  have ht := sr2lakrfdH_t_le L n η N es hnB1
  have hν2 : ν ≤ ν ^ 2 := Nat.le_self_pow (by norm_num) ν
  have hNBm : sr2lakrfleNBm L η N ≤ c1 * ν := by
    have h0 : L.nb ≤ L.nb * ν := Nat.le_mul_of_pos_right _ hν1
    have h1 : sr2lakrfleNBm L η N = ⌈1 + η / sr2lnksDel L⌉₊ * ν + L.nb := rfl
    rw [h1, hc1]
    calc ⌈1 + η / sr2lnksDel L⌉₊ * ν + L.nb ≤ ⌈1 + η / sr2lnksDel L⌉₊ * ν + L.nb * ν := by omega
      _ = _ := by ring
  have hnB : (sr2lakLay L n η N es).nB ≤ Q := by
    have : c1 * ν ≤ Cq * ν ^ 2 := Nat.mul_le_mul (by omega) hν2
    omega
  have htQ : (sr2lakLay L n η N es).t ≤ Q := ht.trans hnB
  have hmL := sr2lakrfdH_mL_le (hM N)
  have hmLQ : sr2lnkrexmLdT (sr2lakrfdHM L n η Cp N) (sr2lakrfdHM L n η Cp N) ≤ Q := by
    refine hmL.trans ?_
    have : 1500 * (A + e + 2) ^ 2 ≤ Cq := by omega
    calc 1500 * (A + e + 2) ^ 2 * (Nat.log2 N + 1) ^ 2 ≤ Cq * ν ^ 2 :=
        Nat.mul_le_mul_right _ this
      _ = Q := rfl
  obtain ⟨hQb, hsd, hQ6, e, hW⟩ := sr2lakrfdH_facts (Z := sr2lake8XR S η N es * sr2lake8XP S η N es +
    sr2lake8XR S η N es * sr2lake8XJ S η N es + sr2lake8XJ S η N es + 1) (K := sr2lakK L n) hν1 rfl
    (by omega) hnB
  have key := sr2lakrfdH_key (nb := L.nb) hW hQb hsd
  have tt := sr2lakrfdH_TT_le (Kn := sr2lakrfdHK0 L n) (Kk := sr2lakrfdSM L n)
    (Rr := 272 + sr2lakrfleCt L n) (lay := sr2lakLay L n η N es)
    (Rs := sr2lakrfyRsA (sr2lakLay L n η N es) (sr2lakrfdSM L n))
    (Ab := sr2lakrfyAbA (sr2lakLay L n η N es) (sr2lakrfdSM L n))
    (lTD := (sr2lakrfhTD (sr2lakLay L n η N es) (sr2lakM L) (sr2lakrfdSM L n)).length)
    (XR := sr2lake8XR S η N es) (XP := sr2lake8XP S η N es) (XJ := sr2lake8XJ S η N es)
    (G := L.nb * sr2lakH L n) (Xb := sr2lakrfdHK0 L n) (Φl := sr2lakrfdGMD L n)
    (Y := sr2lakrfdHM L n η Cp N) (K := sr2lakB L n)
    (tI := sr2lakrfdIeT (L.nb * sr2lakH L n) (L.nb * sr2lakH L n) (L.nb * (sr2lakB L n + 1)))
    (ct := TP η N es) hQ1 hnB htQ hmLQ
  rw [hQ6, e] at tt
  have hCE := sr2lakrfdHCE_const L n η N es Cq
  have h2 : _ ≤ QLT η N es + TP η N es + sr2lakrfdHCE L n (sr2lakLay L n η N es) Cq *
      ((sr2lake8XR S η N es * sr2lake8XP S η N es + sr2lake8XR S η N es * sr2lake8XJ S η N es +
        sr2lake8XJ S η N es + 1) * ν ^ 12) := sr2lakrfdH_arith tt key
  rw [hCE] at h2
  exact h2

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
# Hub planner core, stage F: the rows of a tuple from the edge table (`ModSr2Hub2PlanQCoreFRows`)

Prefix `sr2h2qcf`. Math for the RAM stage `sr2h2qcf_ram`. Its plan is to radix-sort the edge
table of region D by `(τ, R, D)` and remove duplicates.
* `sr2h2qcf_mem_rows_iff`: the rows of tuple `τ` are exactly the images `((v, a), (v', sub j))`
  of the frame edges `(v', j, v, a)` labelled `τ`;
* `sr2h2qcf_rows_sorted`: `sr2hpcRows τ` is strictly increasing in the key
  `sr2h2qcfKey x = (R.1·nSub + R.2)·(n·nSub) + D.1·nSub + D.2`. Hence it is the sorted list of its
  members, which is what a radix sort with deduplication produces.
-/

namespace APSPResearch.Modular.SharedRows

section Rows

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

/-- **Rows from edges.** -/
theorem sr2h2qcf_mem_rows_iff {τ : ℕ} {x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)} :
    x ∈ sr2hpcRows E sub Fr lab τ ↔
      ∃ q ∈ sr2lcEdges (rootInstOfListInst E.x E.w) sub Fr.F, lab.etup q = τ ∧
        x = ((q.2.2.1, q.2.2.2), (q.1, sub q.2.1)) := by
  rw [sr2hpc_mem_rows]
  constructor
  · rintro ⟨hb, hr, hne, j, hj, ht⟩
    unfold sr2hpcEn at hj
    rw [decide_eq_true_iff] at hj
    refine ⟨(x.2.1, j, x.1.1, x.1.2), ?_, ht, ?_⟩
    · unfold sr2lcEdges
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hj.2, ?_, ?_, ?_⟩
      · simp only [hj.1, Prod.mk.eta]; exact fun h => hne h.symm
      · simp only [hj.1, Prod.mk.eta]; exact hb.symm
      · simp only [hj.1, Prod.mk.eta]; exact hr.symm
    · obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
      simp only at hj ⊢
      rw [hj.1]
  · rintro ⟨q, hq, ht, rfl⟩
    unfold sr2lcEdges at hq
    rw [Finset.mem_filter] at hq
    obtain ⟨-, hL, hne, hb, hr⟩ := hq
    refine ⟨hb.symm, hr.symm, fun h => hne h.symm, q.2.1, ?_, ?_⟩
    · unfold sr2hpcEn
      rw [decide_eq_true_iff]
      exact ⟨rfl, hL⟩
    · simpa using ht

end Rows

/-- Pairwise increasing keys of a product list. -/
theorem sr2h2qcf_prod_pairwise {α β : Type*} (l1 : List α) (l2 : List β) (k1 : α → ℕ)
    (k2 : β → ℕ) (M : ℕ) (h1 : l1.Pairwise fun a a' => k1 a < k1 a')
    (h2 : l2.Pairwise fun b b' => k2 b < k2 b') (hM : ∀ b ∈ l2, k2 b < M) :
    (l1 ×ˢ l2).Pairwise fun x y => k1 x.1 * M + k2 x.2 < k1 y.1 * M + k2 y.2 := by
  show (List.product l1 l2).Pairwise _
  unfold List.product
  rw [List.pairwise_flatMap]
  refine ⟨fun a _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact h2.imp fun h => by simp only; omega
  · refine h1.imp fun {a a'} h => ?_
    intro x hx y hy
    rw [List.mem_map] at hx hy
    obtain ⟨b, hb, rfl⟩ := hx
    obtain ⟨b', -, rfl⟩ := hy
    have := hM b hb
    have : (k1 a + 1) * M ≤ k1 a' * M := Nat.mul_le_mul_right _ h
    simp only
    nlinarith

/-- Key of a point `(v, a)`: `v·nSub + a`. -/
def sr2h2qcfPKey {n nSub : ℕ} (P : Fin n × Fin nSub) : ℕ := P.1.val * nSub + P.2.val

theorem sr2h2qcf_pKey_lt {n nSub : ℕ} (P : Fin n × Fin nSub) : sr2h2qcfPKey P < n * nSub := by
  unfold sr2h2qcfPKey
  have h1 := P.1.isLt
  have h2 := P.2.isLt
  have : (P.1.val + 1) * nSub ≤ n * nSub := Nat.mul_le_mul_right _ h1
  nlinarith

/-- Key of a row `(R, D)`. -/
def sr2h2qcfKey {n nSub : ℕ} (x : (Fin n × Fin nSub) × (Fin n × Fin nSub)) : ℕ :=
  sr2h2qcfPKey x.1 * (n * nSub) + sr2h2qcfPKey x.2

theorem sr2h2qcf_pts_sorted (E : Sr2PlanEnv) {nSub : ℕ} :
    (sr2hpcPts E (nSub := nSub)).Pairwise fun P Q => sr2h2qcfPKey P < sr2h2qcfPKey Q :=
  sr2h2qcf_prod_pairwise _ _ (fun v : Fin E.x.n => v.val) (fun a : Fin nSub => a.val) nSub
    (List.pairwise_lt_finRange _) (List.pairwise_lt_finRange _) fun b _ => b.isLt

/-- **The rows of a tuple are sorted by key.** -/
theorem sr2h2qcf_rows_sorted (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub)
    (Fr : Sr2hpxFr E nSub) (lab : Sr2lvtLab E.x.n E.x.n nSub) (τ : ℕ) :
    (sr2hpcRows E sub Fr lab τ).Pairwise fun x y => sr2h2qcfKey x < sr2h2qcfKey y := by
  have h := sr2h2qcf_prod_pairwise (sr2hpcPts E (nSub := nSub)) (sr2hpcPts E (nSub := nSub))
    sr2h2qcfPKey sr2h2qcfPKey (E.x.n * nSub) (sr2h2qcf_pts_sorted E (nSub := nSub))
    (sr2h2qcf_pts_sorted E (nSub := nSub)) fun b _ => sr2h2qcf_pKey_lt b
  exact h.sublist List.filter_sublist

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
# Hub planner core, stage F RAM, part R: the pure list semantics (`ModSr2Hub2PlanQCoreFRamRowsMath`)

Prefix `sr2h2qcfrr`. The edge records `[τ, key, R.1, R.2, D.1, D.2]` (sort layout: the key is the
second word, so the lexicographic order is `(τ, key)`), their sort `h2Q3NSorted`, the
adjacent-duplicate removal `sr2h2qcfrrDd`, and `sr2h2qcfrr_dd_sorted`: the result is the list of
the rows of the tuples `τ < nT`, in order.
-/

namespace APSPResearch.Modular.SharedRows

/-! ## Adjacent duplicates -/

/-- One step: write `x` unless it equals the last written record. -/
def sr2h2qcfrrStep (acc : List (List ℤ)) (x : List ℤ) : List (List ℤ) :=
  if acc.head? = some x then acc else x :: acc

/-- Removal of adjacent duplicates (the compaction loop). -/
def sr2h2qcfrrDd (S : List (List ℤ)) : List (List ℤ) := (S.foldl sr2h2qcfrrStep []).reverse

theorem sr2h2qcfrr_fold_mem (S acc : List (List ℤ)) (y : List ℤ) :
    y ∈ S.foldl sr2h2qcfrrStep acc ↔ y ∈ acc ∨ y ∈ S := by
  induction S generalizing acc with
  | nil => simp
  | cons x t ih =>
    rw [List.foldl_cons, ih]
    unfold sr2h2qcfrrStep
    split_ifs with h
    · have hx : x ∈ acc := by
        rcases acc with _ | ⟨a, _⟩
        · simp at h
        · simp only [List.head?_cons, Option.some.injEq] at h; subst h; simp
      simp only [List.mem_cons]
      constructor
      · rintro (h1 | h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h1)
      · rintro (h1 | rfl | h1)
        · exact Or.inl h1
        · exact Or.inl hx
        · exact Or.inr h1
    · simp only [List.mem_cons]
      tauto

theorem sr2h2qcfrr_dd_mem (S : List (List ℤ)) (y : List ℤ) : y ∈ sr2h2qcfrrDd S ↔ y ∈ S := by
  unfold sr2h2qcfrrDd
  rw [List.mem_reverse, sr2h2qcfrr_fold_mem]
  simp

/-- Invariant of the fold: `acc.reverse` strictly sorted, all of `acc ≤` all of the rest. -/
theorem sr2h2qcfrr_fold_sorted (S acc : List (List ℤ)) (hS : S.Pairwise (· ≤ ·))
    (hacc : acc.reverse.Pairwise (· < ·)) (hle : ∀ y ∈ acc, ∀ x ∈ S, y ≤ x) :
    (S.foldl sr2h2qcfrrStep acc).reverse.Pairwise (· < ·) := by
  induction S generalizing acc with
  | nil => simpa using hacc
  | cons x t ih =>
    rw [List.pairwise_cons] at hS
    rw [List.foldl_cons]
    unfold sr2h2qcfrrStep
    split_ifs with h
    · refine ih acc hS.2 hacc fun y hy z hz => hle y hy z (List.mem_cons_of_mem _ hz)
    · refine ih (x :: acc) hS.2 ?_ ?_
      · rw [List.reverse_cons, List.pairwise_append]
        refine ⟨hacc, by simp, ?_⟩
        intro y hy z hz
        rw [List.mem_reverse] at hy
        simp only [List.mem_singleton] at hz
        rw [hz]
        have h1 := hle y hy x List.mem_cons_self
        refine lt_of_le_of_ne h1 ?_
        intro hxy
        -- y = x, y ∈ acc: the last written one is the head; y ≤ head ≤ x = y forces y = head
        rcases acc with _ | ⟨a, acc'⟩
        · simp at hy
        · have hax : a ≤ x := hle a List.mem_cons_self x List.mem_cons_self
          rw [List.reverse_cons, List.pairwise_append] at hacc
          rcases List.mem_cons.1 hy with rfl | hy'
          · simp [hxy] at h
          · have := hacc.2.2 y (List.mem_reverse.2 hy') a (by simp)
            exact absurd (lt_of_lt_of_le this hax) (by rw [← hxy]; exact lt_irrefl _)
      · intro y hy z hz
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hS.1 z hz
        · exact hle y hy z (List.mem_cons_of_mem _ hz)

theorem sr2h2qcfrr_dd_sorted (S : List (List ℤ)) (hS : S.Pairwise (· ≤ ·)) :
    (sr2h2qcfrrDd S).Pairwise (· < ·) :=
  sr2h2qcfrr_fold_sorted S [] hS (by simp) (by simp)

/-- The deduplicated sort of a list is the strictly sorted list with the same members. -/
theorem sr2h2qcfrr_dd_eq (S T : List (List ℤ)) (hS : S.Pairwise (· ≤ ·))
    (hT : T.Pairwise (· < ·)) (h : ∀ y, y ∈ S ↔ y ∈ T) : sr2h2qcfrrDd S = T :=
  List.Pairwise.eq_of_mem_iff (sr2h2qcfrr_dd_sorted S hS) hT
    fun y => (sr2h2qcfrr_dd_mem S y).trans (h y)

/-! ## The record order is the key order -/

theorem sr2h2qcfrr_pair_lt {x x' y y' M : ℤ} (hx : x < x') (hM : 0 ≤ M) (hy' : 0 ≤ y')
    (hy : y < M) : x * M + y < x' * M + y' := by
  have : (x + 1) * M ≤ x' * M := mul_le_mul_of_nonneg_right hx hM
  linarith

theorem sr2h2qcfrr_key_mono {B n a b c d a' b' c' d' : ℤ} (hB : 0 < B) (hb : 0 ≤ b ∧ b < B)
    (hb' : 0 ≤ b' ∧ b' < B) (hc : 0 ≤ c ∧ c < n) (hc' : 0 ≤ c' ∧ c' < n) (hd : 0 ≤ d ∧ d < B)
    (hd' : 0 ≤ d' ∧ d' < B)
    (h : a < a' ∨ (a = a' ∧ (b < b' ∨ (b = b' ∧ (c < c' ∨ (c = c' ∧ d ≤ d')))))) :
    (a * B + b) * (n * B) + (c * B + d) ≤ (a' * B + b') * (n * B) + (c' * B + d') := by
  have hQ : c * B + d < n * B := by nlinarith
  have hQ' : 0 ≤ c' * B + d' := by nlinarith
  have hQ0 : 0 ≤ c * B + d := by nlinarith
  have hQ'' : c' * B + d' < n * B := by nlinarith
  rcases h with h | ⟨rfl, h⟩
  · have := sr2h2qcfrr_pair_lt (M := B) h hB.le hb'.1 hb.2
    nlinarith
  rcases h with h | ⟨rfl, h⟩
  · have : b + 1 ≤ b' := h
    nlinarith
  rcases h with h | ⟨rfl, h⟩
  · have : c + 1 ≤ c' := h
    nlinarith
  · nlinarith

/-- The record of a row `x` of tuple `τ`: `(τ, R.1, R.2, D.1, D.2, key)`. -/
def sr2h2qcfrrRec {n nSub : ℕ} (τ : ℕ) (x : (Fin n × Fin nSub) × (Fin n × Fin nSub)) : List ℤ :=
  [(τ : ℤ), (x.1.1.val : ℤ), (x.1.2.val : ℤ), (x.2.1.val : ℤ), (x.2.2.val : ℤ),
    (sr2h2qcfKey x : ℤ)]

theorem sr2h2qcfrr_lex_cons {a b : ℤ} {l l' : List ℤ} (h : List.Lex (· < ·) (a :: l) (b :: l')) :
    a < b ∨ (a = b ∧ List.Lex (· < ·) l l') := by
  cases h with
  | cons h => exact Or.inr ⟨rfl, h⟩
  | rel h => exact Or.inl h

/-- Record order below the tuple component is the key order. -/
theorem sr2h2qcfrr_rec_le {n nSub : ℕ} {τ τ' : ℕ} {x y : (Fin n × Fin nSub) × (Fin n × Fin nSub)}
    (h : sr2h2qcfrrRec τ x ≤ sr2h2qcfrrRec τ' y) :
    τ < τ' ∨ (τ = τ' ∧ sr2h2qcfKey x ≤ sr2h2qcfKey y) := by
  have hB : (0 : ℤ) < nSub := by
    have := x.1.2.isLt; omega
  have key : ∀ z : (Fin n × Fin nSub) × (Fin n × Fin nSub), (sr2h2qcfKey z : ℤ) =
      ((z.1.1.val : ℤ) * nSub + z.1.2.val) * ((n : ℤ) * nSub) +
        ((z.2.1.val : ℤ) * nSub + z.2.2.val) := by
    intro z; simp [sr2h2qcfKey, sr2h2qcfPKey]
  rcases h.lt_or_eq with h | h
  · change List.Lex (· < ·) _ _ at h
    rcases sr2h2qcfrr_lex_cons h with h1 | ⟨h1, h2⟩
    · left; exact_mod_cast h1
    right
    refine ⟨by exact_mod_cast h1, ?_⟩
    have hrest : (x.1.1.val : ℤ) < y.1.1.val ∨ ((x.1.1.val : ℤ) = y.1.1.val ∧
        ((x.1.2.val : ℤ) < y.1.2.val ∨ ((x.1.2.val : ℤ) = y.1.2.val ∧
        ((x.2.1.val : ℤ) < y.2.1.val ∨ ((x.2.1.val : ℤ) = y.2.1.val ∧
        (x.2.2.val : ℤ) ≤ y.2.2.val))))) := by
      rcases sr2h2qcfrr_lex_cons h2 with h3 | ⟨h3, h4⟩
      · exact Or.inl h3
      right; refine ⟨h3, ?_⟩
      rcases sr2h2qcfrr_lex_cons h4 with h5 | ⟨h5, h6⟩
      · exact Or.inl h5
      right; refine ⟨h5, ?_⟩
      rcases sr2h2qcfrr_lex_cons h6 with h7 | ⟨h7, h8⟩
      · exact Or.inl h7
      right; refine ⟨h7, ?_⟩
      rcases sr2h2qcfrr_lex_cons h8 with h9 | ⟨h9, h10⟩
      · exact h9.le
      · exact h9.le
    have := sr2h2qcfrr_key_mono (n := n) hB ⟨by positivity, by exact_mod_cast x.1.2.isLt⟩
      ⟨by positivity, by exact_mod_cast y.1.2.isLt⟩ ⟨by positivity, by exact_mod_cast x.2.1.isLt⟩
      ⟨by positivity, by exact_mod_cast y.2.1.isLt⟩ ⟨by positivity, by exact_mod_cast x.2.2.isLt⟩
      ⟨by positivity, by exact_mod_cast y.2.2.isLt⟩ hrest
    rw [← key, ← key] at this
    exact_mod_cast this
  · simp only [sr2h2qcfrrRec, List.cons.injEq] at h
    obtain ⟨h1, -, -, -, -, h6⟩ := h
    right; exact ⟨by exact_mod_cast h1, by exact_mod_cast h6.1.le⟩

/-- The list of all rows as records, tuple by tuple. -/
def sr2h2qcfrrAll {n nSub : ℕ} (nT : ℕ) (R : ℕ → List ((Fin n × Fin nSub) × (Fin n × Fin nSub))) :
    List (List ℤ) :=
  (List.range nT).flatMap fun τ => (R τ).map (sr2h2qcfrrRec τ)

theorem sr2h2qcfrr_rec_lt_key {n nSub : ℕ} {τ : ℕ} {x y : (Fin n × Fin nSub) × (Fin n × Fin nSub)}
    (h : sr2h2qcfKey x < sr2h2qcfKey y) : sr2h2qcfrrRec τ x < sr2h2qcfrrRec τ y := by
  by_contra hn
  rw [not_lt] at hn
  rcases sr2h2qcfrr_rec_le hn with h1 | ⟨-, h2⟩
  · exact lt_irrefl _ h1
  · omega

theorem sr2h2qcfrr_rec_lt_tup {n nSub : ℕ} {τ τ' : ℕ} (h : τ < τ')
    (x y : (Fin n × Fin nSub) × (Fin n × Fin nSub)) : sr2h2qcfrrRec τ x < sr2h2qcfrrRec τ' y := by
  change List.Lex (· < ·) _ _
  exact List.Lex.rel (by exact_mod_cast h)

theorem sr2h2qcfrr_all_sorted {n nSub : ℕ} (nT : ℕ)
    (R : ℕ → List ((Fin n × Fin nSub) × (Fin n × Fin nSub)))
    (hR : ∀ τ, (R τ).Pairwise fun x y => sr2h2qcfKey x < sr2h2qcfKey y) :
    (sr2h2qcfrrAll nT R).Pairwise (· < ·) := by
  unfold sr2h2qcfrrAll
  rw [List.pairwise_flatMap]
  refine ⟨fun τ _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact (hR τ).imp fun h => sr2h2qcfrr_rec_lt_key h
  · have := List.pairwise_lt_range (n := nT)
    refine this.imp_of_mem fun {a b} ha hb hab => ?_
    intro z hz1 w hw
    simp only [List.mem_map] at hz1 hw
    obtain ⟨x, -, rfl⟩ := hz1
    obtain ⟨y, -, rfl⟩ := hw
    exact sr2h2qcfrr_rec_lt_tup (n := n) (nSub := nSub) hab x y

theorem sr2h2qcfrr_sort_dd {n nSub : ℕ} (nT : ℕ)
    (R : ℕ → List ((Fin n × Fin nSub) × (Fin n × Fin nSub)))
    (hR : ∀ τ, (R τ).Pairwise fun x y => sr2h2qcfKey x < sr2h2qcfKey y)
    (S : List (List ℤ)) (hS : ∀ y, y ∈ S ↔ y ∈ sr2h2qcfrrAll nT R) :
    sr2h2qcfrrDd (APSPResearch.Frontier.h2Q3NSorted S) = sr2h2qcfrrAll nT R := by
  refine sr2h2qcfrr_dd_eq _ _ ?_ (sr2h2qcfrr_all_sorted nT R hR) fun y => ?_
  · exact List.pairwise_insertionSort _ _
  · unfold APSPResearch.Frontier.h2Q3NSorted
    rw [(List.perm_insertionSort _ S).mem_iff]
    exact hS y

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
# Hub planner core, stage F: the child parameters in integer form (`ModSr2Hub2PlanQCoreFPar`)

Prefix `sr2h2qcf`. Math for the RAM stage `sr2h2qcf_ram`: every rational quantity of the child
rule `sr2hpcPar E sig` (`e = Σ sig`, `L = log₂ N`, `L' = max 1 L`, `x = e / L'`) in integer form.
* `sr2h2qcf_dy_eq`: `srDyadicExpExact L (a / b) = L·a / b`, for any representation of the fraction;
* `sr2h2qcf_logN`: `log₂ N = ⌊log₂ n · 199401 / 200000⌋`;
* `sr2h2qcf_tail_iff(_gen)`: tail iff `79·L' < 250·e` (generic in the threshold `a / b`);
* `sr2h2qcf_le_stop_iff`: `x ≤ a / b ↔ e·b ≤ a·L'` (the family scan);
* `sr2h2qcf_BR_eq`: `bR = 2^{L·(L' − e) / L'}` when `e ≤ L'`;
* `sr2h2qcf_cap_eq`: `cap = 2^{L·6217 / 6250}`;
* `sr2h2qcf_dy_int`: `srDyadicExpExact L (p / q) = L·max(p,0) / q` (signed numerators);
* `sr2h2qcf_BC_eq`: `bC = 2^{L·max(0, 6217 L' − 6250 e) / (6250 L')}` (non-tail);
* `sr2h2qcf_wRed_eq`: non-tail `wRed = min w (L·max(0, a L' + b e) / (d L') + 3)` when the family
  order is `(a + b x) / d` (per family, the constants come from `srFamOrder2` by `ring`).
-/

namespace APSPResearch.Modular.SharedRows

/-- `srDyadicExpExact L r = ⌊L·r⌋` for `r ≥ 0`. -/
theorem sr2h2qcf_dy_floor (L : ℕ) {r : ℚ} (hr : 0 ≤ r) :
    srDyadicExpExact L r = ⌊(L : ℚ) * r⌋₊ := by
  unfold srDyadicExpExact
  rw [← Nat.floor_div_eq_div (K := ℚ)]
  congr 1
  have hn : ((r.num.toNat : ℕ) : ℚ) = (r.num : ℚ) := by
    have := Int.toNat_of_nonneg (Rat.num_nonneg.2 hr)
    exact_mod_cast this
  push_cast
  rw [hn, mul_div_assoc, Rat.num_div_den]

/-- **The dyadic exponent of a fraction** `a / b` is `L·a / b`. -/
theorem sr2h2qcf_dy_eq (L a b : ℕ) (hb : 0 < b) :
    srDyadicExpExact L ((a : ℚ) / b) = L * a / b := by
  rw [sr2h2qcf_dy_floor L (by positivity), ← Nat.floor_div_eq_div (K := ℚ)]
  congr 1
  push_cast
  rw [mul_div_assoc]

/-- `log₂ N` of the child base. -/
theorem sr2h2qcf_logN (n : ℕ) : Nat.log2 (sr2hpcN n) = Nat.log2 n * 199401 / 200000 := by
  unfold sr2hpcN
  rw [Nat.log2_two_pow]

/-- The exchange rate of the child rule, as a fraction. -/
theorem sr2h2qcf_x_eq (n e : ℕ) :
    srExchRate (sr2hpcN n) e = (e : ℚ) / (max 1 (Nat.log2 n * 199401 / 200000) : ℕ) := by
  unfold srExchRate
  rw [sr2h2qcf_logN]
  push_cast
  rfl

theorem sr2h2qcf_le_frac_iff {e a b L : ℕ} (hb : 0 < b) (hL : 0 < L) :
    (e : ℚ) / L ≤ (a : ℚ) / b ↔ e * b ≤ a * L := by
  rw [div_le_div_iff₀ (by exact_mod_cast hL) (by exact_mod_cast hb)]
  exact_mod_cast Iff.rfl

theorem sr2h2qcf_lt_frac_iff {e a b L : ℕ} (hb : 0 < b) (hL : 0 < L) :
    (a : ℚ) / b < (e : ℚ) / L ↔ a * L < e * b := by
  rw [div_lt_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hL)]
  exact_mod_cast Iff.rfl

/-- **The tail test** in integers, for the tail threshold `srTail2 = a / b`
(today `79 / 250`: `sr2h2qcf_tail_iff`). -/
theorem sr2h2qcf_tail_iff_gen (E : Sr2PlanEnv) (sig : List ℕ) (a b : ℕ) (hb : 0 < b)
    (hab : srTail2 = (a : ℚ) / b) :
    (sr2hpcPar E sig).tail = true ↔
      a * max 1 (Nat.log2 E.x.n * 199401 / 200000) < sig.sum * b := by
  rw [sr2hpc_par_tail E sig]
  show srTail2 < srExchRate (sr2hpcN E.x.n) sig.sum ↔ _
  rw [sr2h2qcf_x_eq, hab,
    sr2h2qcf_lt_frac_iff hb (lt_of_lt_of_le one_pos (le_max_left _ _))]

theorem sr2h2qcf_tail_iff (E : Sr2PlanEnv) (sig : List ℕ) :
    (sr2hpcPar E sig).tail = true ↔
      79 * max 1 (Nat.log2 E.x.n * 199401 / 200000) < sig.sum * 250 :=
  sr2h2qcf_tail_iff_gen E sig 79 250 (by norm_num) (by unfold srTail2; norm_num)

/-- **The family scan** in integers: `x ≤ a / b ↔ e·b ≤ a·L'`. -/
theorem sr2h2qcf_le_stop_iff (n e a b : ℕ) (hb : 0 < b) :
    srExchRate (sr2hpcN n) e ≤ (a : ℚ) / b ↔
      e * b ≤ a * max 1 (Nat.log2 n * 199401 / 200000) := by
  rw [sr2h2qcf_x_eq]
  exact sr2h2qcf_le_frac_iff hb (lt_of_lt_of_le one_pos (le_max_left _ _))


/-- **The row mass cap** `cap = N^{1−ν} = 2^{L·6217/6250}`. -/
theorem sr2h2qcf_cap_eq (E : Sr2PlanEnv) (P : Sr2hpyPar E) (hP : P.N = sr2hpcN E.x.n) :
    sr2hp2cCap E P = 2 ^ ((Nat.log2 E.x.n * 199401 / 200000) * 6217 / 6250) := by
  unfold sr2hp2cCap srExpSizeExact
  rw [hP, sr2h2qcf_logN,
    show (1 : ℚ) - srNu2 = ((6217 : ℕ) : ℚ) / ((6250 : ℕ) : ℚ) by unfold srNu2; norm_num,
    sr2h2qcf_dy_eq _ _ _ (by norm_num)]

/-- **The dyadic exponent of a signed fraction** `p / q`: `L·max(p, 0) / q` (`0` if `p < 0`). -/
theorem sr2h2qcf_dy_int (L : ℕ) (p : ℤ) (q : ℕ) (hq : 0 < q) :
    srDyadicExpExact L ((p : ℚ) / q) = L * p.toNat / q := by
  rcases le_or_gt 0 p with hp | hp
  · have hc : (p : ℚ) = ((p.toNat : ℕ) : ℚ) := by exact_mod_cast (Int.toNat_of_nonneg hp).symm
    rw [hc]
    exact sr2h2qcf_dy_eq L _ q hq
  · have hr : (p : ℚ) / q < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hp) (by exact_mod_cast hq)
    have h0 : ((p : ℚ) / q).num.toNat = 0 := Int.toNat_eq_zero.2 (Rat.num_neg.2 hr).le
    unfold srDyadicExpExact
    rw [h0, Int.toNat_eq_zero.2 hp.le]
    simp

/-- **The column chunk size** of a non-tail rule: `bC = 2^{L·max(0, 6217·L' − 6250·e) / (6250·L')}`. -/
theorem sr2h2qcf_BC_eq (E : Sr2PlanEnv) (sig : List ℕ) (ht : (sr2hpcPar E sig).tail = false) :
    sr2hpcBC (sr2hpcPar E sig) = 2 ^ ((Nat.log2 E.x.n * 199401 / 200000) *
      (6217 * (max 1 (Nat.log2 E.x.n * 199401 / 200000) : ℕ) - 6250 * (sig.sum : ℤ)).toNat /
        (6250 * max 1 (Nat.log2 E.x.n * 199401 / 200000))) := by
  set L' := max 1 (Nat.log2 E.x.n * 199401 / 200000) with hL'
  have hL0 : 0 < L' := lt_of_lt_of_le one_pos (le_max_left _ _)
  unfold sr2hpcBC srExpSizeExact
  rw [if_neg (by simp [ht] : ¬ (sr2hpcPar E sig).tail = true)]
  have hx : srExchRate (sr2hpcPar E sig).N (sr2hpcPar E sig).e = (sig.sum : ℚ) / (L' : ℕ) :=
    sr2h2qcf_x_eq E.x.n sig.sum
  have h1 : ∀ e : ℕ, (1 : ℚ) - srNu2 - (e : ℚ) / (L' : ℕ) =
      (((6217 * (L' : ℕ) - 6250 * (e : ℤ) : ℤ)) : ℚ) / ((6250 * L' : ℕ) : ℚ) := by
    intro e
    unfold srNu2
    have : ((L' : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hL0.ne'
    push_cast
    field_simp
    ring
  rw [hx, h1 sig.sum, sr2h2qcf_dy_int _ _ _ (by positivity), sr2hpc_par_N, Nat.log2_two_pow]

/-- An affine exponent `(a + b·(e / L')) / d` in integers. -/
theorem sr2h2qcf_affine_dy (a b : ℤ) (d : ℕ) (hd : 0 < d) (L e L' : ℕ) (hL' : 0 < L') :
    srDyadicExpExact L (((a : ℚ) + (b : ℚ) * ((e : ℚ) / L')) / d) =
      L * (a * L' + b * e).toNat / (d * L') := by
  have h1 : ((a : ℚ) + (b : ℚ) * ((e : ℚ) / L')) / d =
      (((a * L' + b * e : ℤ)) : ℚ) / ((d * L' : ℕ) : ℚ) := by
    have : ((L' : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hL'.ne'
    push_cast
    field_simp
  rw [h1, sr2h2qcf_dy_int _ _ _ (Nat.mul_pos hd hL')]

/-- **`wRed` of a non-tail rule** in integers, given the family's affine order
`srFamOrder2 f x = (a + b·x) / d`. -/
theorem sr2h2qcf_wRed_eq (E : Sr2PlanEnv) (sig : List ℕ) (ht : (sr2hpcPar E sig).tail = false)
    (a b : ℤ) (d : ℕ) (hd : 0 < d)
    (hf : ∀ x : ℚ, srFamOrder2 (sr2hpcPar E sig).f x = ((a : ℚ) + (b : ℚ) * x) / d) :
    (sr2hpcPar E sig).wRed = min E.w ((Nat.log2 E.x.n * 199401 / 200000) *
      (a * (max 1 (Nat.log2 E.x.n * 199401 / 200000) : ℕ) + b * (sig.sum : ℤ)).toNat /
        (d * max 1 (Nat.log2 E.x.n * 199401 / 200000)) + 3) := by
  rw [sr2hpc_par_wRed_nt E sig ht]
  have hf' : ∀ x : ℚ, srFamOrder2 (sr2hpcFam (srExchRate (sr2hpcN E.x.n) sig.sum)) x =
      ((a : ℚ) + (b : ℚ) * x) / d := hf
  rw [hf', sr2h2qcf_x_eq, sr2h2qcf_logN,
    sr2h2qcf_affine_dy a b d hd _ _ _ (lt_of_lt_of_le one_pos (le_max_left _ _))]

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
# Hub planner core, stage F RAM, part P: the parameters in integer form (`ModSr2Hub2PlanQCoreFRamPar`)

Prefix `sr2h2qcfrp`. Pure part: the nine words `(tail, N, f, e, wRed, s, bR, bC, cap)` of a tuple
as integer functions of `(n, w, e)` (`sr2h2qcfrpWords`), equal to the fields of
`sr2hpcParT E lab τ` when `e = (lab.sig τ).sum` (`sr2h2qcfrp_words_eq`).
-/

namespace APSPResearch.Modular.SharedRows

/-- `L = ⌊log₂ n · 199401 / 200000⌋`. -/
def sr2h2qcfrpL (n : ℕ) : ℕ := Nat.log2 n * 199401 / 200000

/-- `L' = max 1 L`. -/
def sr2h2qcfrpL' (n : ℕ) : ℕ := max 1 (sr2h2qcfrpL n)

/-- The family scan in integers (`5` is the last family; non-tail rules never reach beyond it). -/
def sr2h2qcfrpFam (e L' : ℕ) : ℕ :=
  if e * 20000 ≤ 621 * L' then 0 else if e * 20000 ≤ 891 * L' then 1
  else if e * 40000 ≤ 3783 * L' then 2 else if e * 1000000000 ≤ 204899697 * L' then 3
  else if e * 1000000 ≤ 285937 * L' then 4 else 5

/-- Affine order of family `f` : `(a, b, d)` with `srFamOrder2 f x = (a + b x) / d`. -/
def sr2h2qcfrpAbd (f : ℕ) : ℤ × ℤ × ℕ :=
  if f = 0 then (4418967, -1364000, 13800000) else if f = 1 then (2126709, 100000, 6750000)
  else if f = 2 then (1516143, 710000, 5002500) else if f = 3 then (4621371, -1054000, 14782800)
  else (16041, 0, 50000)

/-- The words of a tuple, in terms of `L, L', w, e`. -/
def sr2h2qcfrpWords' (L L' w e : ℕ) : List ℕ :=
  if 79 * L' < 250 * e then
    [1, 2 ^ L, 0, e, w, 1, 2 ^ (L * (L' - e) / L'), 1, 2 ^ (L * 6217 / 6250)]
  else
    [0, 2 ^ L, sr2h2qcfrpFam e L', e,
      min w (L * ((sr2h2qcfrpAbd (sr2h2qcfrpFam e L')).1 * L' +
        (sr2h2qcfrpAbd (sr2h2qcfrpFam e L')).2.1 * e).toNat /
          ((sr2h2qcfrpAbd (sr2h2qcfrpFam e L')).2.2 * L') + 3), 1,
      2 ^ (L * (L' - e) / L'),
      2 ^ (L * (6217 * (L' : ℤ) - 6250 * e).toNat / (6250 * L')), 2 ^ (L * 6217 / 6250)]

/-- The words of a tuple. -/
def sr2h2qcfrpWords (n w e : ℕ) : List ℕ :=
  sr2h2qcfrpWords' (sr2h2qcfrpL n) (sr2h2qcfrpL' n) w e

/-! ## The family -/

theorem sr2h2qcfrp_stop (n e a b : ℕ) (hb : 0 < b) (q : ℚ) (hq : q = (a : ℚ) / b) :
    srExchRate (sr2hpcN n) e ≤ q ↔ e * b ≤ a * sr2h2qcfrpL' n := by
  subst hq
  exact sr2h2qcf_le_stop_iff n e a b hb

theorem sr2h2qcfrp_stops (n e : ℕ) :
    (srExchRate (sr2hpcN n) e ≤ srFamStop2 0 ↔ e * 20000 ≤ 621 * sr2h2qcfrpL' n) ∧
    (srExchRate (sr2hpcN n) e ≤ srFamStop2 1 ↔ e * 20000 ≤ 891 * sr2h2qcfrpL' n) ∧
    (srExchRate (sr2hpcN n) e ≤ srFamStop2 2 ↔ e * 40000 ≤ 3783 * sr2h2qcfrpL' n) ∧
    (srExchRate (sr2hpcN n) e ≤ srFamStop2 3 ↔ e * 1000000000 ≤ 204899697 * sr2h2qcfrpL' n) ∧
    (srExchRate (sr2hpcN n) e ≤ srFamStop2 4 ↔ e * 1000000 ≤ 285937 * sr2h2qcfrpL' n) ∧
    (srExchRate (sr2hpcN n) e ≤ srFamStop2 5 ↔ e * 250 ≤ 79 * sr2h2qcfrpL' n) :=
  ⟨sr2h2qcfrp_stop n e 621 20000 (by norm_num) _ (by norm_num [srFamStop2]),
   sr2h2qcfrp_stop n e 891 20000 (by norm_num) _ (by norm_num [srFamStop2]),
   sr2h2qcfrp_stop n e 3783 40000 (by norm_num) _ (by norm_num [srFamStop2]),
   sr2h2qcfrp_stop n e 204899697 1000000000 (by norm_num) _ (by norm_num [srFamStop2]),
   sr2h2qcfrp_stop n e 285937 1000000 (by norm_num) _ (by norm_num [srFamStop2]),
   sr2h2qcfrp_stop n e 79 250 (by norm_num) _ (by norm_num [srFamStop2])⟩

theorem sr2h2qcfrp_fam_tail (n e : ℕ) (t : 79 * sr2h2qcfrpL' n < 250 * e) :
    (sr2hpcFam (srExchRate (sr2hpcN n) e)).val = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := sr2h2qcfrp_stops n e
  generalize sr2h2qcfrpL' n = L' at *
  have hl : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
  unfold sr2hpcFam
  rw [hl]
  simp only [List.find?]
  rw [decide_eq_false (fun h => by have := h0.1 h; omega),
    decide_eq_false (fun h => by have := h1.1 h; omega),
    decide_eq_false (fun h => by have := h2.1 h; omega),
    decide_eq_false (fun h => by have := h3.1 h; omega),
    decide_eq_false (fun h => by have := h4.1 h; omega),
    decide_eq_false (fun h => by have := h5.1 h; omega)]
  rfl

set_option hygiene false in
/-- Closes `¬ x ≤ stop g` from the failed tests. -/
local macro "famc" : tactic => `(tactic| first
  | exact absurd hg (by decide)
  | exact fun h => c0 (h0.1 h)
  | exact fun h => c1 (h1.1 h)
  | exact fun h => c2 (h2.1 h)
  | exact fun h => c3 (h3.1 h)
  | exact fun h => c4 (h4.1 h))

theorem sr2h2qcfrp_fam_nt (n e : ℕ) (t : ¬ 79 * sr2h2qcfrpL' n < 250 * e) :
    (sr2hpcFam (srExchRate (sr2hpcN n) e)).val = sr2h2qcfrpFam e (sr2h2qcfrpL' n) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := sr2h2qcfrp_stops n e
  generalize srExchRate (sr2hpcN n) e = x at *
  generalize sr2h2qcfrpL' n = L' at *
  unfold sr2h2qcfrpFam
  have nl : ∀ {f : Fin 6} (_ : x ≤ srFamStop2 f) (_ : ∀ g : Fin 6, g < f → ¬ x ≤ srFamStop2 g),
      (sr2hpcFam x).val = f.val := fun h1 h2 => by
    rw [sr2hpc_fam_eq h1 fun g hg => not_le.1 (h2 g hg)]
  by_cases c0 : e * 20000 ≤ 621 * L'
  · rw [if_pos c0]; exact nl (f := 0) (h0.2 c0) (fun g hg => absurd hg (by simp))
  rw [if_neg c0]
  by_cases c1 : e * 20000 ≤ 891 * L'
  · rw [if_pos c1]
    exact nl (f := 1) (h1.2 c1) (fun g hg => by
      fin_cases g <;> famc)
  rw [if_neg c1]
  by_cases c2 : e * 40000 ≤ 3783 * L'
  · rw [if_pos c2]
    exact nl (f := 2) (h2.2 c2) (fun g hg => by
      fin_cases g <;> famc)
  rw [if_neg c2]
  by_cases c3 : e * 1000000000 ≤ 204899697 * L'
  · rw [if_pos c3]
    exact nl (f := 3) (h3.2 c3) (fun g hg => by
      fin_cases g <;> famc)
  rw [if_neg c3]
  by_cases c4 : e * 1000000 ≤ 285937 * L'
  · rw [if_pos c4]
    exact nl (f := 4) (h4.2 c4) (fun g hg => by
      fin_cases g <;> famc)
  rw [if_neg c4]
  exact nl (f := 5) (h5.2 (by omega)) (fun g hg => by
      fin_cases g <;> famc)

/-! ## The order -/

theorem sr2h2qcfrp_abd_pos (f : ℕ) : 0 < (sr2h2qcfrpAbd f).2.2 := by
  unfold sr2h2qcfrpAbd; split_ifs <;> norm_num

theorem sr2h2qcfrp_order (f : Fin 6) (x : ℚ) :
    srFamOrder2 f x = (((sr2h2qcfrpAbd f.val).1 : ℚ) + ((sr2h2qcfrpAbd f.val).2.1 : ℚ) * x) /
      ((sr2h2qcfrpAbd f.val).2.2 : ℕ) := by
  fin_cases f <;>
    simp [srFamOrder2, srFamAnchorR2, srFamAnchorL2, srFamAnchorW0_2, srFamAnchorW1_2,
      sr2h2qcfrpAbd] <;> ring

/-! ## The words -/

theorem sr2h2qcfrp_one_sub (s L : ℕ) (hL : 0 < L) :
    (1 : ℚ) - (s : ℚ) / (L : ℕ) = (((L : ℤ) - (s : ℤ) : ℤ) : ℚ) / (L : ℕ) := by
  have : ((L : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hL.ne'
  push_cast
  field_simp

theorem sr2h2qcfrp_BR (E : Sr2PlanEnv) (sig : List ℕ) :
    sr2hpcBR (sr2hpcPar E sig) =
      2 ^ (sr2h2qcfrpL E.x.n * (sr2h2qcfrpL' E.x.n - sig.sum) / sr2h2qcfrpL' E.x.n) := by
  have hL0 : 0 < sr2h2qcfrpL' E.x.n := lt_of_lt_of_le one_pos (le_max_left _ _)
  unfold sr2hpcBR srExpSizeExact
  have hx : srExchRate (sr2hpcPar E sig).N (sr2hpcPar E sig).e =
      (sig.sum : ℚ) / (sr2h2qcfrpL' E.x.n : ℕ) := sr2h2qcf_x_eq E.x.n sig.sum
  have h1 : (1 : ℚ) - (sig.sum : ℚ) / (sr2h2qcfrpL' E.x.n : ℕ) =
      (((sr2h2qcfrpL' E.x.n : ℤ) - (sig.sum : ℤ) : ℤ) : ℚ) / (sr2h2qcfrpL' E.x.n : ℕ) :=
    sr2h2qcfrp_one_sub _ _ hL0
  rw [hx, h1, sr2h2qcf_dy_int _ _ _ hL0, sr2hpc_par_N, Nat.log2_two_pow]
  have : ((sr2h2qcfrpL' E.x.n : ℤ) - (sig.sum : ℤ)).toNat = sr2h2qcfrpL' E.x.n - sig.sum := by
    omega
  rw [this]
  rfl

theorem sr2h2qcfrp_words_eq (E : Sr2PlanEnv) (sig : List ℕ) :
    sr2h2qcfrpWords E.x.n E.w sig.sum =
      [if (sr2hpcPar E sig).tail then 1 else 0, (sr2hpcPar E sig).N, (sr2hpcPar E sig).f.val,
        (sr2hpcPar E sig).e, (sr2hpcPar E sig).wRed, (sr2hpcPar E sig).s,
        sr2hpcBR (sr2hpcPar E sig), sr2hpcBC (sr2hpcPar E sig),
        sr2hp2cCap E (sr2hpcPar E sig)] := by
  have htail := sr2h2qcf_tail_iff E sig
  have hcap := sr2h2qcf_cap_eq E (sr2hpcPar E sig) rfl
  have hBR := sr2h2qcfrp_BR E sig
  have hfam : (sr2hpcPar E sig).f.val = if 79 * sr2h2qcfrpL' E.x.n < 250 * sig.sum then 0
      else sr2h2qcfrpFam sig.sum (sr2h2qcfrpL' E.x.n) := by
    by_cases t : 79 * sr2h2qcfrpL' E.x.n < 250 * sig.sum
    · rw [if_pos t]; exact sr2h2qcfrp_fam_tail E.x.n _ t
    · rw [if_neg t]; exact sr2h2qcfrp_fam_nt E.x.n _ t
  unfold sr2h2qcfrpWords sr2h2qcfrpWords'
  by_cases t : 79 * sr2h2qcfrpL' E.x.n < 250 * sig.sum
  · have h1 : (sr2hpcPar E sig).tail = true := htail.2 (by unfold sr2h2qcfrpL' sr2h2qcfrpL at t; omega)
    have hw : (sr2hpcPar E sig).wRed = E.w := by
      have h' := (sr2hpc_par_tail E sig).1 h1
      show (if _ then _ else _) = _
      rw [if_pos (show srTail2 < srExchRate (sr2hpcN E.x.n) sig.sum from h')]
    have hc : sr2hpcBC (sr2hpcPar E sig) = 1 := by
      unfold sr2hpcBC; rw [if_pos h1]
    rw [if_pos t, if_pos h1, hfam, if_pos t, hw, hc, hBR, hcap]
    rfl
  · have h1 : (sr2hpcPar E sig).tail = false := by
      rcases hb : (sr2hpcPar E sig).tail with _ | _
      · rfl
      · exact absurd (by have := htail.1 hb; unfold sr2h2qcfrpL' sr2h2qcfrpL; omega) t
    have h1' : ¬ (sr2hpcPar E sig).tail = true := by simp [h1]
    have hfv := hfam
    rw [if_neg t] at hfv
    have hwr := sr2h2qcf_wRed_eq E sig h1
      (sr2h2qcfrpAbd (sr2hpcPar E sig).f.val).1 (sr2h2qcfrpAbd (sr2hpcPar E sig).f.val).2.1
      (sr2h2qcfrpAbd (sr2hpcPar E sig).f.val).2.2 (sr2h2qcfrp_abd_pos _)
      (fun x => sr2h2qcfrp_order _ x)
    have hbc := sr2h2qcf_BC_eq E sig h1
    rw [if_neg t, if_neg h1', hfv, hwr, hbc, hBR, hcap]
    rw [← hfv]
    rfl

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
# Hub planner core, stage F RAM, part P: the code (`ModSr2Hub2PlanQCoreFRamParCode`)

Prefix `sr2h2qcfrp`. The family scan piece and the per-tuple procedure.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Locals `8 f`, `9 a`, `10 b`, `11 d` of one family. -/
def sr2h2qcfrpBlk (f a bp bn d : ℕ) : Stmt :=
  .set 8 (k f) ;; .set 9 (k a) ;; .set 10 (k bp -' k bn) ;; .set 11 (k d)

/-- The family scan: locals `1 = L'`, `2 = e`; sets `8 = f`, `9 = a`, `10 = b`, `11 = d`. -/
def sr2h2qcfrpScan : Stmt :=
  .ite (v 2 *' k 20000 ≤' k 621 *' v 1) (sr2h2qcfrpBlk 0 4418967 0 1364000 13800000) (
  .ite (v 2 *' k 20000 ≤' k 891 *' v 1) (sr2h2qcfrpBlk 1 2126709 100000 0 6750000) (
  .ite (v 2 *' k 40000 ≤' k 3783 *' v 1) (sr2h2qcfrpBlk 2 1516143 710000 0 5002500) (
  .ite (v 2 *' k 1000000000 ≤' k 204899697 *' v 1) (sr2h2qcfrpBlk 3 4621371 0 1054000 14782800) (
  .ite (v 2 *' k 1000000 ≤' k 285937 *' v 1) (sr2h2qcfrpBlk 4 16041 0 0 50000)
    (sr2h2qcfrpBlk 5 16041 0 0 50000)))))

/-- The nine words as a memory update. -/
def sr2h2qcfrpWr (μ : ℕ → ℤ) (PB : ℕ) (ws : List ℤ) : ℕ → ℤ := fun x =>
  if PB ≤ x ∧ x < PB + 9 then ws.getD (x - PB) 0 else μ x

theorem sr2h2qcfrpWr_chain (μ : ℕ → ℤ) (PB : ℕ) (a b c d e f g h i : ℤ) :
    Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update μ (PB + 6) a)
        (PB + 1) b) (PB + 3) c) (PB + 5) d) (PB + 8) e) PB f) (PB + 2) g) (PB + 4) h) (PB + 7) i
      = sr2h2qcfrpWr μ PB [f, b, g, c, h, d, a, i, e] := by
  funext x
  by_cases hx : PB ≤ x ∧ x < PB + 9
  · obtain ⟨j, rfl⟩ : ∃ j, x = PB + j := ⟨x - PB, by omega⟩
    have hj : j < 9 := by omega
    simp only [sr2h2qcfrpWr, hx, and_self, ite_true, Nat.add_sub_cancel_left]
    interval_cases j <;> simp
  · simp only [sr2h2qcfrpWr, hx, ite_false]
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]

theorem sr2h2qcfrpWr_post (μ : ℕ → ℤ) (PB : ℕ) (ws : List ℕ) :
    (∀ i < 9, sr2h2qcfrpWr μ PB (List.map (Nat.cast : ℕ → ℤ) ws) (PB + i) = (ws.getD i 0 : ℕ)) ∧
    ∀ x, (x < PB ∨ PB + 9 ≤ x) → sr2h2qcfrpWr μ PB (List.map (Nat.cast : ℕ → ℤ) ws) x = μ x := by
  refine ⟨fun i hi => ?_, fun x hx => ?_⟩
  · simp only [sr2h2qcfrpWr, show PB ≤ PB + i ∧ PB + i < PB + 9 by omega, and_self, ite_true,
      Nat.add_sub_cancel_left]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases h : ws[i]? <;> simp
  · simp only [sr2h2qcfrpWr, show ¬ (PB ≤ x ∧ x < PB + 9) by omega, ite_false]

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `7 := min (v 3) (v 7)` by a branch. -/
theorem sr2h2qcfrpMin_ends {μ : ℕ → ℤ} {x0 x1 x2 x4 x5 x6 x8 x9 x10 x11 x12 x13 : ℤ} {w q : ℤ} :
    Ends lim P d (Stmt.ite (v 3 <' v 7) (Stmt.set 7 (v 3)) Stmt.skip)
      ⟨frame [x0, x1, x2, w, x4, x5, x6, q, x8, x9, x10, x11, x12, x13], μ⟩ 20
      fun σ => σ = ⟨frame [x0, x1, x2, w, x4, x5, x6, min w q, x8, x9, x10, x11, x12, x13], μ⟩ := by
  light_if h1 h2 : w < q
  · light_set w
    simp [setLocal, min_eq_left h1.le]
  · light_skip
    simp [min_eq_right (not_lt.1 h2)]


theorem sr2h2qcfrp_abd_bnd (e L' : ℕ) (h : e * 250 ≤ 79 * L') :
    0 ≤ (sr2h2qcfrpAbd (sr2h2qcfrpFam e L')).1 ∧ (sr2h2qcfrpAbd (sr2h2qcfrpFam e L')).1 ≤ 10 ^ 7 ∧
    -2000000 ≤ (sr2h2qcfrpAbd (sr2h2qcfrpFam e L')).2.1 ∧
    (sr2h2qcfrpAbd (sr2h2qcfrpFam e L')).2.1 ≤ 2000000 ∧
    0 < (sr2h2qcfrpAbd (sr2h2qcfrpFam e L')).2.2 ∧
    (sr2h2qcfrpAbd (sr2h2qcfrpFam e L')).2.2 ≤ 30000000 ∧
    0 ≤ (sr2h2qcfrpAbd (sr2h2qcfrpFam e L')).1 * (L' : ℤ) +
      (sr2h2qcfrpAbd (sr2h2qcfrpFam e L')).2.1 * (e : ℤ) ∧
    (sr2h2qcfrpAbd (sr2h2qcfrpFam e L')).1 * (L' : ℤ) +
      (sr2h2qcfrpAbd (sr2h2qcfrpFam e L')).2.1 * (e : ℤ) ≤
      ((sr2h2qcfrpAbd (sr2h2qcfrpFam e L')).2.2 : ℤ) * L' := by
  unfold sr2h2qcfrpFam sr2h2qcfrpAbd
  split_ifs <;> simp <;> omega


/-- The scan sets `(f, a, b, d)` of `sr2h2qcfrpFam`/`sr2h2qcfrpAbd`. -/
theorem sr2h2qcfrpScan_ends {μ : ℕ → ℤ} {L L' e : ℕ} {w PB N cap q t r f0 a0 b0 d0 : ℤ}
    (hw : (10 ^ 10 : ℤ) * (e + L' + 1) ≤ lim.word) :
    Ends lim P d sr2h2qcfrpScan ⟨frame [(L : ℤ), L', e, w, PB, N, cap, q, f0, a0, b0, d0, t, r], μ⟩
      60 fun σ => σ = ⟨frame [(L : ℤ), L', e, w, PB, N, cap, q,
        (sr2h2qcfrpFam e L' : ℕ), (sr2h2qcfrpAbd (sr2h2qcfrpFam e L')).1,
        (sr2h2qcfrpAbd (sr2h2qcfrpFam e L')).2.1,
        (sr2h2qcfrpAbd (sr2h2qcfrpFam e L')).2.2, t, r], μ⟩ := by
  unfold sr2h2qcfrpScan
  have he0 : (0 : ℤ) ≤ e := Nat.cast_nonneg _
  have hL0 : (0 : ℤ) ≤ L' := Nat.cast_nonneg _
  light_if h0a h0b : e * 20000 ≤ 621 * L'
  · unfold sr2h2qcfrpBlk
    light_set ((0 : ℕ) : ℤ)
    light_set ((4418967 : ℕ) : ℤ)
    light_set (((0 : ℕ) : ℤ) - ((1364000 : ℕ) : ℤ))
    light_set ((13800000 : ℕ) : ℤ)
    simp [sr2h2qcfrpFam, sr2h2qcfrpAbd, h0a, setLocal]
  · light_if h1a h1b : e * 20000 ≤ 891 * L'
    · unfold sr2h2qcfrpBlk
      light_set ((1 : ℕ) : ℤ)
      light_set ((2126709 : ℕ) : ℤ)
      light_set (((100000 : ℕ) : ℤ) - ((0 : ℕ) : ℤ))
      light_set ((6750000 : ℕ) : ℤ)
      simp [sr2h2qcfrpFam, sr2h2qcfrpAbd, h0b, h1a, setLocal]
    · light_if h2a h2b : e * 40000 ≤ 3783 * L'
      · unfold sr2h2qcfrpBlk
        light_set ((2 : ℕ) : ℤ)
        light_set ((1516143 : ℕ) : ℤ)
        light_set (((710000 : ℕ) : ℤ) - ((0 : ℕ) : ℤ))
        light_set ((5002500 : ℕ) : ℤ)
        simp [sr2h2qcfrpFam, sr2h2qcfrpAbd, h0b, h1b, h2a, setLocal]
      · light_if h3a h3b : e * 1000000000 ≤ 204899697 * L'
        · unfold sr2h2qcfrpBlk
          light_set ((3 : ℕ) : ℤ)
          light_set ((4621371 : ℕ) : ℤ)
          light_set (((0 : ℕ) : ℤ) - ((1054000 : ℕ) : ℤ))
          light_set ((14782800 : ℕ) : ℤ)
          simp [sr2h2qcfrpFam, sr2h2qcfrpAbd, h0b, h1b, h2b, h3a, setLocal]
        · light_if h4a h4b : e * 1000000 ≤ 285937 * L'
          · unfold sr2h2qcfrpBlk
            light_set ((4 : ℕ) : ℤ)
            light_set ((16041 : ℕ) : ℤ)
            light_set (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ))
            light_set ((50000 : ℕ) : ℤ)
            simp [sr2h2qcfrpFam, sr2h2qcfrpAbd, h0b, h1b, h2b, h3b, h4a, setLocal]
          · unfold sr2h2qcfrpBlk
            light_set ((5 : ℕ) : ℤ)
            light_set ((16041 : ℕ) : ℤ)
            light_set (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ))
            light_set ((50000 : ℕ) : ℤ)
            simp [sr2h2qcfrpFam, sr2h2qcfrpAbd, h0b, h1b, h2b, h3b, h4b, setLocal]

/-- **One tuple**: args `[L, L', e, w, PB, N, cap]`, procedures `pQ` (division) and `pPow` (`2^k`).
Writes the nine words at `PB..PB+8`. -/
def sr2h2qcfrpTup (pQ pPow : ℕ) : Stmt :=
  .ite (v 2 <' v 1) (.call pQ [v 0 *' (v 1 -' v 2), v 1] 7) (.set 7 (k 0)) ;;
  .call pPow [v 7] 13 ;;
  .store (v 4 +' k 6) (v 13) ;;
  .store (v 4 +' k 1) (v 5) ;;
  .store (v 4 +' k 3) (v 2) ;;
  .store (v 4 +' k 5) (k 1) ;;
  .store (v 4 +' k 8) (v 6) ;;
  .ite (k 79 *' v 1 <' k 250 *' v 2)
    (.store (v 4) (k 1) ;; .store (v 4 +' k 2) (k 0) ;; .store (v 4 +' k 4) (v 3) ;;
      .store (v 4 +' k 7) (k 1))
    (.store (v 4) (k 0) ;; sr2h2qcfrpScan ;; .store (v 4 +' k 2) (v 8) ;;
      .set 12 (v 9 *' v 1 +' v 10 *' v 2) ;;
      .call pQ [v 0 *' v 12, v 11 *' v 1] 7 ;;
      .set 7 (v 7 +' k 3) ;;
      .ite (v 3 <' v 7) (.set 7 (v 3)) .skip ;;
      .store (v 4 +' k 4) (v 7) ;;
      .set 12 (k 6217 *' v 1 -' k 6250 *' v 2) ;;
      .call pQ [v 0 *' v 12, k 6250 *' v 1] 7 ;;
      .call pPow [v 7] 13 ;;
      .store (v 4 +' k 7) (v 13)) ;;
  .set 0 (k 0)

/-- Time of one tuple. -/
def sr2h2qcfrpTupT (L : ℕ) : ℕ := 3 * a1sKQT (Nat.size L) + 30 * L + 560

set_option maxHeartbeats 4000000 in
theorem sr2h2qcfrpTup_meets {p pQ pPow : ℕ} (hp : P[p]? = some (sr2h2qcfrpTup pQ pPow))
    (hQ : P[pQ]? = some a1sKQBody) (hPow : P[pPow]? = some niPow2Body) {μ : ℕ → ℤ}
    {L L' e w PB : ℕ} (hL1 : 1 ≤ L') (hLL : L ≤ L') (hd : d + 2 ≤ lim.depth)
    (hW : (10 ^ 10 : ℤ) * ((e : ℤ) + (L' : ℤ) * L' + 1) ≤ lim.word)
    (hP : (2 ^ L : ℤ) ≤ lim.word) (hsp : PB + 9 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(L : ℤ), L', e, w, PB, ((2 ^ L : ℕ) : ℤ), ((2 ^ (L * 6217 / 6250) : ℕ) : ℤ)] μ
      (sr2h2qcfrpTupT L) fun r μ' => r = 0 ∧
        (∀ i < 9, μ' (PB + i) = ((sr2h2qcfrpWords' L L' w e).getD i 0 : ℕ)) ∧
        ∀ x, (x < PB ∨ PB + 9 ≤ x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfrpTup
  rw [show frame [(L : ℤ), L', e, w, PB, ((2 ^ L : ℕ) : ℤ), ((2 ^ (L * 6217 / 6250) : ℕ) : ℤ)] =
    frame [(L : ℤ), L', e, w, PB, ((2 ^ L : ℕ) : ℤ), ((2 ^ (L * 6217 / 6250) : ℕ) : ℤ),
      0, 0, 0, 0, 0, 0, 0] from (frame_append_zeros _ 7).symm]
  have hL0 : (0 : ℤ) ≤ L := Nat.cast_nonneg _
  have hL'0 : (1 : ℤ) ≤ L' := by exact_mod_cast hL1
  have hLL' : (L : ℤ) ≤ L' := by exact_mod_cast hLL
  have he0 : (0 : ℤ) ≤ e := Nat.cast_nonneg _
  have hLL2 : (0 : ℤ) ≤ (L' : ℤ) * L' := by positivity
  have hLL3 : (L : ℤ) * L' ≤ (L' : ℤ) * L' := by nlinarith
  have hL'sq : (L' : ℤ) ≤ (L' : ℤ) * L' := by nlinarith
  have hLsq : (L : ℤ) * L ≤ (L' : ℤ) * L' := by nlinarith
  have hq1L : L * (L' - e) / L' ≤ L := Nat.div_le_of_le_mul (by
    have := Nat.mul_le_mul_left L (Nat.sub_le L' e); rw [mul_comm L' L]; exact this)
  have hTL : a1sKQT (Nat.size (L * (L' - e) / L')) ≤ a1sKQT (Nat.size L) :=
    a1sKQT_size_mono hq1L
  have hp1 : (L * (L' - e) : ℕ) ≤ L * L' := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hp1Z : ((L * L' : ℕ) : ℤ) = (L : ℤ) * L' := by push_cast; ring
  have piece1 : Ends lim P d (Stmt.ite (v 2 <' v 1) (.call pQ [v 0 *' (v 1 -' v 2), v 1] 7)
      (.set 7 (k 0)))
      ⟨frame [(L : ℤ), L', e, w, PB, ((2 ^ L : ℕ) : ℤ), ((2 ^ (L * 6217 / 6250) : ℕ) : ℤ),
        0, 0, 0, 0, 0, 0, 0], μ⟩ (a1sKQT (Nat.size L) + 40)
      fun σ => σ = ⟨frame [(L : ℤ), L', e, w, PB, ((2 ^ L : ℕ) : ℤ),
        ((2 ^ (L * 6217 / 6250) : ℕ) : ℤ), ((L * (L' - e) / L' : ℕ) : ℤ), 0, 0, 0, 0, 0, 0], μ⟩ := by
    light_if h1 h2 : e < L'
    · have hq : ((L * (L' - e) : ℕ) : ℤ) = (L : ℤ) * ((L' : ℤ) - e) := by
        push_cast [Nat.cast_sub h1.le]; ring
      light_head
      refine Ends.callToThen (a1sKQ_meets (d := d + 1) hQ μ (a := L * (L' - e)) (b := L') hL1
        (by push_cast at hp1Z ⊢; nlinarith)) ?_ ?_ ?_ ?_
      · rintro r μ1 ⟨rfl, rfl⟩
        light_skip
        simp [setLocal]
      · light_side [hq]
      · omega
      · simp only [Expr.cost, Cond.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
    · have h0 : L * (L' - e) / L' = 0 := by rw [Nat.sub_eq_zero_of_le (by omega)]; simp
      light_set ((0 : ℕ) : ℤ)
      rw [h0]
      simp [setLocal]
  have hpq1 : ((2 ^ (L * (L' - e) / L') : ℕ) : ℤ) ≤ lim.word := by
    have : 2 ^ (L * (L' - e) / L') ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hq1L
    have h2 : ((2 ^ (L * (L' - e) / L') : ℕ) : ℤ) ≤ ((2 ^ L : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at h2 ⊢; omega
  have hTP : 15 * (L * (L' - e) / L') + 30 ≤ 15 * L + 30 := by omega
  light_piece piece1 using sr2h2qcfrpTupT with σ hσ
  subst hσ
  light_call (niPow2_meets (d := d + 1) hPow (μ := μ) (k := L * (L' - e) / L')
    (by exact_mod_cast hpq1)) using sr2h2qcfrpTupT with r μ1 ⟨rfl, rfl⟩
  have hN : ((2 ^ L : ℕ) : ℤ) ≤ lim.word := by exact_mod_cast hP
  have hC : ((2 ^ (L * 6217 / 6250) : ℕ) : ℤ) ≤ lim.word := by
    have : 2 ^ (L * 6217 / 6250) ≤ 2 ^ L :=
      Nat.pow_le_pow_right (by norm_num) (Nat.div_le_of_le_mul (by omega))
    exact le_trans (by exact_mod_cast this) hN
  light_store (PB + 6) ((2 ^ (L * (L' - e) / L') : ℕ) : ℤ) using sr2h2qcfrpTupT
  light_store (PB + 1) ((2 ^ L : ℕ) : ℤ) using sr2h2qcfrpTupT
  light_store (PB + 3) (e : ℤ) using sr2h2qcfrpTupT
  light_store (PB + 5) (1 : ℤ) using sr2h2qcfrpTupT
  light_store (PB + 8) ((2 ^ (L * 6217 / 6250) : ℕ) : ℤ) using sr2h2qcfrpTupT
  light_if ht hnt : 79 * L' < 250 * e using sr2h2qcfrpTupT
  · light_store PB (1 : ℤ) using sr2h2qcfrpTupT
    light_store (PB + 2) (0 : ℤ) using sr2h2qcfrpTupT
    light_store (PB + 4) (w : ℤ) using sr2h2qcfrpTupT
    light_store (PB + 7) (1 : ℤ) using sr2h2qcfrpTupT
    light_set (0 : ℤ) using sr2h2qcfrpTupT
    dsimp only
    rw [sr2h2qcfrpWr_chain]
    have hw' : sr2h2qcfrpWords' L L' w e =
        [1, 2 ^ L, 0, e, w, 1, 2 ^ (L * (L' - e) / L'), 1, 2 ^ (L * 6217 / 6250)] := by
      unfold sr2h2qcfrpWords'; rw [if_pos ht]
    have hz : [(1 : ℤ), ((2 ^ L : ℕ) : ℤ), 0, (e : ℤ), (w : ℤ), 1,
        ((2 ^ (L * (L' - e) / L') : ℕ) : ℤ), 1, ((2 ^ (L * 6217 / 6250) : ℕ) : ℤ)] =
        List.map (Nat.cast : ℕ → ℤ) (sr2h2qcfrpWords' L L' w e) := by
      rw [hw']; simp
    rw [hz]
    exact ⟨by simp [setLocal], sr2h2qcfrpWr_post _ _ _⟩
  · have hnt' : e * 250 ≤ 79 * L' := by omega
    obtain ⟨hA0, hA1, hB0, hB1, hD0, hD1, ht0, ht1⟩ := sr2h2qcfrp_abd_bnd e L' hnt'
    light_store PB (0 : ℤ) using sr2h2qcfrpTupT
    light_piece (sr2h2qcfrpScan_ends (L := L) (L' := L') (e := e)
      (by nlinarith)) using sr2h2qcfrpTupT with σ hσ
    subst hσ
    set F := sr2h2qcfrpFam e L' with hF
    set A := (sr2h2qcfrpAbd F).1 with hA
    set B := (sr2h2qcfrpAbd F).2.1 with hB
    set Dn := (sr2h2qcfrpAbd F).2.2 with hDn
    have hF5 : F ≤ 5 := by
      rw [hF]; unfold sr2h2qcfrpFam; split_ifs <;> omega
    have hAL : A * (L' : ℤ) ≤ 10 ^ 7 * L' := by nlinarith
    have hBe : B * (e : ℤ) ≤ 2000000 * e := by nlinarith
    have hBe' : -2000000 * (e : ℤ) ≤ B * e := by nlinarith
    have hAL0 : 0 ≤ A * (L' : ℤ) := by positivity
    have hDL : (Dn : ℤ) * L' ≤ 30000000 * L' := by nlinarith
    obtain ⟨tN, htN⟩ : ∃ tN : ℕ, (tN : ℤ) = A * L' + B * e := ⟨(A * L' + B * e).toNat, by omega⟩
    have htNd : tN ≤ Dn * L' := by
      have : (tN : ℤ) ≤ ((Dn * L' : ℕ) : ℤ) := by push_cast; omega
      exact_mod_cast this
    have hq2L : L * tN / (Dn * L') ≤ L := Nat.div_le_of_le_mul (by
      have := Nat.mul_le_mul_left L htNd; nlinarith)
    have hTL2 : a1sKQT (Nat.size (L * tN / (Dn * L'))) ≤ a1sKQT (Nat.size L) :=
      a1sKQT_size_mono hq2L
    light_store (PB + 2) ((F : ℕ) : ℤ) using sr2h2qcfrpTupT
    light_set (A * L' + B * e) using sr2h2qcfrpTupT
    have hLt : (L : ℤ) * tN ≤ 30000000 * ((L' : ℤ) * L') := by
      have : (tN : ℤ) ≤ 30000000 * L' := by omega
      nlinarith
    have hqa : ((L * tN : ℕ) : ℤ) = (L : ℤ) * (A * L' + B * e) := by push_cast; rw [htN]
    have hqb : ((Dn * L' : ℕ) : ℤ) = (Dn : ℤ) * L' := by push_cast; ring
    have hDL1 : 1 ≤ Dn * L' := Nat.mul_pos (by omega) (by omega)
    light_call (a1sKQ_meets (d := d + 1) hQ _ (a := L * tN) (b := Dn * L') hDL1
      (by push_cast; nlinarith)) using sr2h2qcfrpTupT, hqa, hqb with r μ2 ⟨hr, rfl⟩
    generalize hq2 : L * tN / (Dn * L') = q2 at hr hTL2 hq2L
    subst hr
    light_set (((q2 + 3 : ℕ)) : ℤ) using sr2h2qcfrpTupT
    light_piece (sr2h2qcfrpMin_ends (w := (w : ℤ)) (q := ((q2 + 3 : ℕ) : ℤ)))
      using sr2h2qcfrpTupT with σ hσ
    subst hσ
    light_store (PB + 4) (min (w : ℤ) ((q2 + 3 : ℕ) : ℤ)) using sr2h2qcfrpTupT
    obtain ⟨t3, ht3⟩ : ∃ t3 : ℕ, (t3 : ℤ) = 6217 * L' - 6250 * e := ⟨(6217 * L' - 6250 * e : ℤ).toNat, by omega⟩
    have ht3d : t3 ≤ 6250 * L' := by omega
    have hq3L : L * t3 / (6250 * L') ≤ L := Nat.div_le_of_le_mul (by
      have := Nat.mul_le_mul_left L ht3d; nlinarith)
    have hTL3 : a1sKQT (Nat.size (L * t3 / (6250 * L'))) ≤ a1sKQT (Nat.size L) :=
      a1sKQT_size_mono hq3L
    light_set (6217 * (L' : ℤ) - 6250 * e) using sr2h2qcfrpTupT
    have hLt3 : (L : ℤ) * t3 ≤ 6250 * ((L' : ℤ) * L') := by
      have : (t3 : ℤ) ≤ 6250 * L' := by omega
      nlinarith
    have hqc : ((L * t3 : ℕ) : ℤ) = (L : ℤ) * (6217 * L' - 6250 * e) := by push_cast; rw [ht3]
    have hqd : ((6250 * L' : ℕ) : ℤ) = 6250 * (L' : ℤ) := by push_cast; ring
    have hD3 : 1 ≤ 6250 * L' := by omega
    light_call (a1sKQ_meets (d := d + 1) hQ _ (a := L * t3) (b := 6250 * L') hD3
      (by push_cast; nlinarith)) using sr2h2qcfrpTupT, hqc, hqd with r μ3 ⟨hr3, rfl⟩
    generalize hq3 : L * t3 / (6250 * L') = q3 at hr3 hTL3 hq3L
    subst hr3
    have hp3 : ((2 ^ q3 : ℕ) : ℤ) ≤ lim.word := by
      have : 2 ^ q3 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hq3L
      exact le_trans (by exact_mod_cast this) hN
    have hTP3 : 15 * q3 + 30 ≤ 15 * L + 30 := by omega
    light_call (niPow2_meets (d := d + 1) hPow (μ := _) (k := q3)
      (by exact_mod_cast hp3)) using sr2h2qcfrpTupT with r μ4 ⟨rfl, rfl⟩
    light_store (PB + 7) ((2 ^ q3 : ℕ) : ℤ) using sr2h2qcfrpTupT
    light_set (0 : ℤ) using sr2h2qcfrpTupT
    dsimp only
    rw [sr2h2qcfrpWr_chain]
    have e1 : (A * (L' : ℤ) + B * e).toNat = tN := by omega
    have e2 : (6217 * (L' : ℤ) - 6250 * e).toNat = t3 := by omega
    have hw' : sr2h2qcfrpWords' L L' w e =
        [0, 2 ^ L, F, e, min w (q2 + 3), 1, 2 ^ (L * (L' - e) / L'), 2 ^ q3,
          2 ^ (L * 6217 / 6250)] := by
      unfold sr2h2qcfrpWords'
      rw [if_neg hnt, ← hF, ← hA, ← hB, ← hDn, e1, e2, hq2, hq3]
    have hz : [(0 : ℤ), ((2 ^ L : ℕ) : ℤ), (F : ℤ), (e : ℤ), (min (w : ℤ) ((q2 + 3 : ℕ) : ℤ)), 1,
        ((2 ^ (L * (L' - e) / L') : ℕ) : ℤ), ((2 ^ q3 : ℕ) : ℤ),
        ((2 ^ (L * 6217 / 6250) : ℕ) : ℤ)] =
        List.map (Nat.cast : ℕ → ℤ) (sr2h2qcfrpWords' L L' w e) := by
      rw [hw']; simp
    rw [hz]
    exact ⟨by simp [setLocal], sr2h2qcfrpWr_post _ _ _⟩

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
# Hub planner core, stage F RAM, part R: one edge record (`ModSr2Hub2PlanQCoreFRamRRec`)

Prefix `sr2h2qcfrr`. The procedure `sr2h2qcfrrEdge` (args `[b, SB, out, n, nSub]`) reads the 5-word
EDG entry `(v', j, v, a, τ)` at `b` and `s = SUB[j]`, and writes the 6-word record
`(τ, v, a, v', s, ((v·nSub + a)·(n·nSub) + (v'·nSub + s)))` at `out`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The record, from naturals. -/
def sr2h2qcfrrRaw (n nSub t v a v' s : ℕ) : List ℤ :=
  [(t : ℤ), v, a, v', s, (((v * nSub + a) * (n * nSub) + (v' * nSub + s) : ℕ) : ℤ)]

theorem sr2h2qcfrrRaw_eq {n nSub : ℕ} (τ : ℕ) (x : (Fin n × Fin nSub) × (Fin n × Fin nSub)) :
    sr2h2qcfrrRec τ x = sr2h2qcfrrRaw n nSub τ x.1.1.val x.1.2.val x.2.1.val x.2.2.val := by
  simp [sr2h2qcfrrRec, sr2h2qcfrrRaw, sr2h2qcfKey, sr2h2qcfPKey]

/-- Locals `5 v`, `6 a`, `7 v'`, `8 s`. -/
def sr2h2qcfrrEdge : Stmt :=
  .set 5 (M (v 0 +' k 2)) ;; .set 6 (M (v 0 +' k 3)) ;; .set 7 (M (v 0)) ;;
  .set 8 (M (v 1 +' M (v 0 +' k 1))) ;;
  .store (v 2) (M (v 0 +' k 4)) ;;
  .store (v 2 +' k 1) (v 5) ;; .store (v 2 +' k 2) (v 6) ;; .store (v 2 +' k 3) (v 7) ;;
  .store (v 2 +' k 4) (v 8) ;;
  .store (v 2 +' k 5) ((v 5 *' v 4 +' v 6) *' (v 3 *' v 4) +' (v 7 *' v 4 +' v 8)) ;;
  .set 0 (k 0)

/-- Time of one edge. -/
def sr2h2qcfrrEdgeT : ℕ := 100

/-- The six words as a memory update. -/
def sr2h2qcfrrWr (μ : ℕ → ℤ) (PB : ℕ) (ws : List ℤ) : ℕ → ℤ := fun x =>
  if PB ≤ x ∧ x < PB + 6 then ws.getD (x - PB) 0 else μ x

theorem sr2h2qcfrrWr_chain (μ : ℕ → ℤ) (PB : ℕ) (a b c d e f : ℤ) :
    Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update μ PB a) (PB + 1) b) (PB + 2) c) (PB + 3) d) (PB + 4) e) (PB + 5) f
      = sr2h2qcfrrWr μ PB [a, b, c, d, e, f] := by
  funext x
  by_cases hx : PB ≤ x ∧ x < PB + 6
  · obtain ⟨j, rfl⟩ : ∃ j, x = PB + j := ⟨x - PB, by omega⟩
    have hj : j < 6 := by omega
    simp only [sr2h2qcfrrWr, hx, and_self, ite_true, Nat.add_sub_cancel_left]
    interval_cases j <;> simp
  · simp only [sr2h2qcfrrWr, hx, ite_false]
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]

theorem sr2h2qcfrr_ld {μ : ℕ → ℤ} {a : ℤ} {N : ℕ} {x : ℤ} (h : a = N) (hx : μ N = x) :
    μ a.toNat = x := by subst h; simpa using hx

set_option maxHeartbeats 4000000 in
theorem sr2h2qcfrrEdge_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2h2qcfrrEdge) {μ : ℕ → ℤ} {b SB out n nSub t v a v' j s : ℕ}
    (ht : μ (b + 4) = t) (hv : μ (b + 2) = v) (ha : μ (b + 3) = a) (hv' : μ b = v')
    (hj : μ (b + 1) = j) (hs : μ (SB + j) = s)
    (hvn : v < n) (han : a < nSub) (hv'n : v' < n) (hsn : s < nSub)
    (htw : (t : ℤ) ≤ lim.word) (hK : ((n * nSub) * (n * nSub) : ℕ) ≤ lim.word)
    (hb : b + 5 ≤ lim.space) (hSB : SB + j < lim.space) (hout : out + 6 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(b : ℤ), SB, out, n, nSub] μ sr2h2qcfrrEdgeT fun r μ' => r = 0 ∧
      (∀ f < 6, μ' (out + f) = (sr2h2qcfrrRaw n nSub t v a v' s).getD f 0) ∧
      ∀ x, (x < out ∨ out + 6 ≤ x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfrrEdge sr2h2qcfrrEdgeT
  rw [show frame [(b : ℤ), SB, out, n, nSub] = frame [(b : ℤ), SB, out, n, nSub, 0, 0, 0, 0]
    from (frame_append_zeros _ 4).symm]
  have hvn' : v * nSub ≤ n * nSub := Nat.mul_le_mul_right _ hvn.le
  have hvn'' : v' * nSub ≤ n * nSub := Nat.mul_le_mul_right _ hv'n.le
  have hK1 : 1 ≤ n * nSub := Nat.mul_pos (by omega) (by omega)
  have hKK : n * nSub ≤ n * nSub * (n * nSub) := Nat.le_mul_of_pos_right _ hK1
  have hp1 : (v * nSub + a) < n * nSub := by nlinarith
  have hp2 : (v' * nSub + s) < n * nSub := by nlinarith
  have hp3 : (v * nSub + a) * (n * nSub) + (v' * nSub + s) < n * nSub * (n * nSub) := by
    nlinarith
  have hp4 : (v * nSub + a) * (n * nSub) ≤ n * nSub * (n * nSub) := by
    nlinarith
  have hvK : v ≤ n * nSub := le_trans hvn.le (Nat.le_mul_of_pos_right _ (by omega))
  have hv'K : v' ≤ n * nSub := le_trans hv'n.le (Nat.le_mul_of_pos_right _ (by omega))
  have hKz : ((n * nSub * (n * nSub) : ℕ) : ℤ) ≤ lim.word := hK
  have wf : ∀ x : ℕ, x ≤ n * nSub * (n * nSub) → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hKz
  have w1 := wf (v * nSub) (by omega)
  have w2 := wf (v * nSub + a) (by omega)
  have w3 := wf ((v * nSub + a) * (n * nSub)) hp4
  have w4 := wf (v' * nSub) (by omega)
  have w5 := wf (v' * nSub + s) (by omega)
  have w6 := wf ((v * nSub + a) * (n * nSub) + (v' * nSub + s)) (by omega)
  have w7 := wf (n * nSub) (by omega)
  have w8 := wf v (by omega)
  have w9 := wf a (by omega)
  have w10 := wf v' (by omega)
  have w11 := wf s (by omega)
  push_cast at w1 w2 w3 w4 w5 w6 w7
  have z1 : (0 : ℤ) ≤ (v : ℤ) * nSub := by positivity
  have z2 : (0 : ℤ) ≤ ((v : ℤ) * nSub + a) * ((n : ℤ) * nSub) := by positivity
  have z3 : (0 : ℤ) ≤ (v' : ℤ) * nSub := by positivity
  have hbz : (b : ℤ) + 5 ≤ lim.space := by exact_mod_cast hb
  have e2 : μ (((b : ℤ) + 2).toNat) = v := sr2h2qcfrr_ld (by push_cast; ring) hv
  have e3 : μ (((b : ℤ) + 3).toNat) = a := sr2h2qcfrr_ld (by push_cast; ring) ha
  have e0 : μ ((b : ℤ).toNat) = v' := sr2h2qcfrr_ld (by simp) hv'
  have e1 : μ (((b : ℤ) + 1).toNat) = j := sr2h2qcfrr_ld (by push_cast; ring) hj
  have e4 : μ (((b : ℤ) + 4).toNat) = t := sr2h2qcfrr_ld (by push_cast; ring) ht
  have e5 : μ (((SB : ℤ) + (j : ℤ)).toNat) = s := sr2h2qcfrr_ld (by push_cast; ring) hs
  light_set (v : ℤ) using e2
  light_set (a : ℤ) using e3
  light_set (v' : ℤ) using e0
  light_set (s : ℤ) using e1, e5, hj
  light_store out (t : ℤ) using e4
  light_store (out + 1) (v : ℤ)
  light_store (out + 2) (a : ℤ)
  light_store (out + 3) (v' : ℤ)
  light_store (out + 4) (s : ℤ)
  light_store (out + 5) ((((v * nSub + a) * (n * nSub) + (v' * nSub + s) : ℕ)) : ℤ)
  light_set (0 : ℤ)
  rw [sr2h2qcfrrWr_chain]
  refine ⟨by simp [setLocal, frame], fun f hf => ?_, fun x hx => ?_⟩
  · simp only [sr2h2qcfrrWr, show out ≤ out + f ∧ out + f < out + 6 by omega, and_self, ite_true,
      Nat.add_sub_cancel_left]
    rfl
  · simp only [sr2h2qcfrrWr, show ¬ (out ≤ x ∧ x < out + 6) by omega, ite_false]

/-! ## The loop over the edges -/

/-- Args `[nE, EDG, SB, RW, n, nSub]`; locals `6` counter, `7` call result. -/
def sr2h2qcfrrRecs (pE : ℕ) : Stmt :=
  Stmt.for 6 (v 0) (.call pE [v 1 +' k 5 *' v 6, v 2, v 3 +' k 6 *' v 6, v 4, v 5] 7) ;;
  .set 0 (k 0)

/-- Time of the loop. -/
def sr2h2qcfrrRecsT (nE : ℕ) : ℕ := nE * (sr2h2qcfrrEdgeT + 60) + 40

/-- The raw record of edge `q`. -/
def sr2h2qcfrrRecQ (n nSub : ℕ) (ed : ℕ → ℕ → ℕ) (sb : ℕ → ℕ) (q : ℕ) : List ℤ :=
  sr2h2qcfrrRaw n nSub (ed q 4) (ed q 2) (ed q 3) (ed q 0) (sb q)

/-- Loop invariant: `q` edges are done. -/
def sr2h2qcfrrRecsInv (μ : ℕ → ℤ) (nE EDG SB RW n nSub : ℕ) (R : ℕ → List ℤ) (q : ℕ)
    (σ : State) : Prop :=
  ∃ μc : ℕ → ℤ, σ = ⟨frame [(nE : ℤ), EDG, SB, RW, n, nSub, q, 0], μc⟩ ∧
    (∀ i < q, ∀ f < 6, μc (RW + 6 * i + f) = (R i).getD f 0) ∧
    ∀ x, (x < RW ∨ RW + 6 * q ≤ x) → μc x = μ x

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem sr2h2qcfrrRecs_round {pE : ℕ} (hE : P[pE]? = some sr2h2qcfrrEdge)
    {μ : ℕ → ℤ} {nE EDG SB RW n nSub : ℕ} (ed : ℕ → ℕ → ℕ) (sb : ℕ → ℕ)
    (hd : d + 1 ≤ lim.depth)
    (hed : ∀ q < nE, ∀ f < 5, μ (EDG + 5 * q + f) = (ed q f : ℤ))
    (hsb : ∀ q < nE, μ (SB + ed q 1) = (sb q : ℤ))
    (hbd : ∀ q < nE, ed q 2 < n ∧ ed q 3 < nSub ∧ ed q 0 < n ∧ sb q < nSub ∧
      (ed q 4 : ℤ) ≤ lim.word)
    (hK : ((n * nSub) * (n * nSub) : ℕ) ≤ lim.word)
    (hEDG : EDG + 5 * nE ≤ RW) (hSBd : ∀ q < nE, SB + ed q 1 < RW ∨ RW + 6 * nE ≤ SB + ed q 1)
    (hSBs : ∀ q < nE, SB + ed q 1 < lim.space)
    (hsp : RW + 6 * nE ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    {q : ℕ} {σ : State} (hq : q < nE)
    (h : sr2h2qcfrrRecsInv μ nE EDG SB RW n nSub (sr2h2qcfrrRecQ n nSub ed sb) q σ) :
    Ends lim P d
      (Stmt.call pE [v 1 +' k 5 *' v 6, v 2, v 3 +' k 6 *' v 6, v 4, v 5] 7)
      σ (sr2h2qcfrrEdgeT + 50) fun σ' =>
      σ'.loc 6 = ↑q ∧ sr2h2qcfrrRecsInv μ nE EDG SB RW n nSub (sr2h2qcfrrRecQ n nSub ed sb) (q + 1)
        { loc := Function.update σ'.loc 6 (↑q + 1), mem := σ'.mem } := by
  obtain ⟨μc, rfl, hm1, hm2⟩ := h
  obtain ⟨b1, b2, b3, b4, b5⟩ := hbd q hq
  have hfr : ∀ x, (x < RW ∨ RW + 6 * nE ≤ x) → μc x = μ x := fun x hx => hm2 x (by omega)
  have g : ∀ f < 5, μc (EDG + 5 * q + f) = (ed q f : ℤ) := fun f hf => by
    rw [hfr _ (Or.inl (by nlinarith))]; exact hed q hq f hf
  have gs : μc (SB + ed q 1) = (sb q : ℤ) := by
    rcases hSBd q hq with h1 | h1
    · rw [hfr _ (Or.inl h1)]; exact hsb q hq
    · rw [hfr _ (Or.inr h1)]; exact hsb q hq
  have hqn : (q : ℤ) < nE := by exact_mod_cast hq
  have hb5 : EDG + 5 * q + 5 ≤ lim.space := by omega
  have hoz : RW + 6 * q + 6 ≤ lim.space := by omega
  have hb1 : ((EDG + 5 * q : ℕ) : ℤ) = (EDG : ℤ) + 5 * q := by push_cast; ring
  have ho1 : ((RW + 6 * q : ℕ) : ℤ) = (RW : ℤ) + 6 * q := by push_cast; ring
  have gg : ∀ f < 5, μc (EDG + 5 * q + f) = (ed q f : ℤ) := g
  light_call (sr2h2qcfrrEdge_meets (d := d + 1) (p := pE) hE (μ := μc) (b := EDG + 5 * q) (SB := SB)
    (out := RW + 6 * q) (n := n) (nSub := nSub) (t := ed q 4) (v := ed q 2) (a := ed q 3)
    (v' := ed q 0) (j := ed q 1) (s := sb q)
    (by rw [show EDG + 5 * q + 4 = EDG + 5 * q + 4 from rfl]; exact g 4 (by norm_num))
    (g 2 (by norm_num)) (g 3 (by norm_num)) (by simpa using g 0 (by norm_num))
    (g 1 (by norm_num)) gs b1 b2 b3 b4 b5 hK hb5 (hSBs q hq) hoz hsw) using hb1, ho1 with r μ' ⟨hr, hws, hfr'⟩
  subst hr
  refine ⟨by simp [setLocal], μ', ?_, ?_, ?_⟩
  · show _ = _
    simp only [update_frame_setLocal]
    simp [setLocal]
  · intro i hi f hf
    rcases Nat.lt_or_ge i q with h1 | h1
    · rw [hfr' _ (by omega)]; exact hm1 i h1 f hf
    · obtain rfl : i = q := by omega
      have := hws f hf
      rw [show RW + 6 * i + f = RW + 6 * i + f from rfl]
      exact this
  · intro x hx
    rw [hfr' x (by omega)]
    exact hm2 x (by omega)

set_option maxHeartbeats 4000000 in
/-- **The records of all edges.** -/
theorem sr2h2qcfrrRecs_meets {p pE : ℕ} (hp : P[p]? = some (sr2h2qcfrrRecs pE))
    (hE : P[pE]? = some sr2h2qcfrrEdge)
    {μ : ℕ → ℤ} {nE EDG SB RW n nSub : ℕ} (ed : ℕ → ℕ → ℕ) (sb : ℕ → ℕ)
    (hd : d + 2 ≤ lim.depth)
    (hed : ∀ q < nE, ∀ f < 5, μ (EDG + 5 * q + f) = (ed q f : ℤ))
    (hsb : ∀ q < nE, μ (SB + ed q 1) = (sb q : ℤ))
    (hbd : ∀ q < nE, ed q 2 < n ∧ ed q 3 < nSub ∧ ed q 0 < n ∧ sb q < nSub ∧
      (ed q 4 : ℤ) ≤ lim.word)
    (hK : ((n * nSub) * (n * nSub) : ℕ) ≤ lim.word)
    (hEDG : EDG + 5 * nE ≤ RW) (hSBd : ∀ q < nE, SB + ed q 1 < RW ∨ RW + 6 * nE ≤ SB + ed q 1)
    (hSBs : ∀ q < nE, SB + ed q 1 < lim.space)
    (hsp : RW + 6 * nE ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(nE : ℤ), EDG, SB, RW, n, nSub] μ (sr2h2qcfrrRecsT nE) fun r μ' => r = 0 ∧
      (∀ q < nE, ∀ f < 6, μ' (RW + 6 * q + f) = (sr2h2qcfrrRecQ n nSub ed sb q).getD f 0) ∧
      ∀ x, (x < RW ∨ RW + 6 * nE ≤ x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfrrRecs sr2h2qcfrrRecsT
  rw [show frame [(nE : ℤ), EDG, SB, RW, n, nSub] = frame [(nE : ℤ), EDG, SB, RW, n, nSub, 0, 0]
    from (frame_append_zeros _ 2).symm]
  have hnE : (nE : ℤ) ≤ lim.word := by
    have : nE ≤ lim.space := by omega
    have : (nE : ℤ) ≤ lim.space := by exact_mod_cast this
    omega
  refine Ends.pieceThen (Ends.forVar (lim := lim) (P := P) (d := d) (i := 6) (hi := v 0)
    (T := nE * (sr2h2qcfrrEdgeT + 58) + 10)
    (Q := fun σ => sr2h2qcfrrRecsInv μ nE EDG SB RW n nSub (sr2h2qcfrrRecQ n nSub ed sb) nE σ)
    (sr2h2qcfrrRecsInv μ nE EDG SB RW n nSub (sr2h2qcfrrRecQ n nSub ed sb)) nE
    (fun _ => sr2h2qcfrrEdgeT + 50) ?start ?round ?done ?bound hnE ?hT) ?_ ?_
  case start =>
    refine ⟨μ, ?_, fun i hi => absurd hi (by omega), fun x _ => rfl⟩
    simp only [update_frame_setLocal]
    simp [setLocal]
  case round =>
    intro j σ hj hl hI
    exact sr2h2qcfrrRecs_round hE ed sb (by omega) hed hsb hbd hK hEDG hSBd hSBs hsp hsw hj hI
  case done =>
    intro σ hσ hI
    exact hI
  case bound =>
    rintro j σ hj hl ⟨μc, rfl, -⟩
    exact ⟨trivial, by simp [Expr.val, frame]⟩
  case hT =>
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    nlinarith
  · rintro σ' ⟨μc, rfl, hm1, hm2⟩
    light_set (0 : ℤ)
    refine ⟨by simp [setLocal], fun q hq f hf => ?_, fun x hx => hm2 x hx⟩
    exact hm1 q hq f hf
  · nlinarith

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage F RAM, part R: segment of the records and the sort
(`ModSr2Hub2PlanQCoreFRamRSort`)

Prefix `sr2h2qcfrr`. The records written by `sr2h2qcfrrRecs` form `Seg` of
`sr2h2qcfrrRecList`; the merge sort at width 6 gives `h2Q3NSorted` of it.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The record list of the edges. -/
def sr2h2qcfrrRecList (n nSub nE : ℕ) (ed : ℕ → ℕ → ℕ) (sb : ℕ → ℕ) : List (List ℤ) :=
  (List.range nE).map (sr2h2qcfrrRecQ n nSub ed sb)

theorem sr2h2qcfrrRecQ_len (n nSub : ℕ) (ed : ℕ → ℕ → ℕ) (sb : ℕ → ℕ) (q : ℕ) :
    (sr2h2qcfrrRecQ n nSub ed sb q).length = 6 := rfl

theorem sr2h2qcfrrRecList_len (n nSub nE : ℕ) (ed : ℕ → ℕ → ℕ) (sb : ℕ → ℕ) :
    (sr2h2qcfrrRecList n nSub nE ed sb).length = nE := by
  simp [sr2h2qcfrrRecList]

theorem sr2h2qcfrr_seg_rows {μ : ℕ → ℤ} {a : ℕ} (F : ℕ → List ℤ) (hF : ∀ c, (F c).length = 6)
    (n : ℕ) (h : ∀ c < n, ∀ f < 6, μ (a + 6 * c + f) = (F c).getD f 0) :
    Seg μ a ((List.range n).map F).flatten := by
  induction n with
  | zero => intro i hi; simp at hi
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append]
    refine sr2lkrt_seg_append (ih fun c hc f hf => h c (by omega) f hf) ?_
    have hlen : (((List.range n).map F).flatten).length = 6 * n := by
      rw [List.length_flatten]
      simp only [List.map_map, Function.comp_def, hF, List.map_const', List.length_range,
        List.sum_replicate, smul_eq_mul]
      ring
    rw [hlen]
    intro i hi
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, hF] at hi ⊢
    have := h n (by omega) i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hF]; exact hi)] at this
    exact this

theorem sr2h2qcfrr_recs_seg {μ : ℕ → ℤ} {RW nE n nSub : ℕ} {ed : ℕ → ℕ → ℕ} {sb : ℕ → ℕ}
    (h : ∀ q < nE, ∀ f < 6, μ (RW + 6 * q + f) = (sr2h2qcfrrRecQ n nSub ed sb q).getD f 0) :
    Seg μ RW (sr2h2qcfrrRecList n nSub nE ed sb).flatten :=
  sr2h2qcfrr_seg_rows _ (sr2h2qcfrrRecQ_len n nSub ed sb) nE h

set_option maxHeartbeats 1000000 in
/-- **The merge sort at record width 6.** -/
theorem sr2h2qcfrrSort_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some APSPResearch.Frontier.h2q3sSortBody) (hS : Std lim) {m a ws : ℕ}
    {rows : List (List ℤ)} {μ : ℕ → ℤ} (hlen : rows.length = m)
    (hrl : ∀ r ∈ rows, r.length = 6) (hseg : Seg μ a rows.flatten) (hab : a + m * 6 ≤ ws)
    (hsp : ws + m * 6 ≤ lim.space) (hmw : ((m * 6 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(m : ℤ), (6 : ℤ), (a : ℤ), (ws : ℤ)] μ
      (500 * ((m + 1) * (Nat.log 2 m + 1) * (6 + 1))) fun _ μ' =>
        (∀ y, (y < a ∨ a + m * 6 ≤ y) → (y < ws ∨ ws + m * 6 ≤ y) → μ' y = μ y) ∧
        Seg μ' a (APSPResearch.Frontier.h2Q3NSorted rows).flatten := by
  have h := APSPResearch.Frontier.h2q3s_sort_body (P := P) (d := d) (r0 := Set.univ) hS
    (by norm_num) hlen hrl hseg (fun _ _ _ => Set.mem_univ _) hab hsp hmw
  obtain ⟨σ', c, r', he, hc, hsame, -, -, hsg⟩ := h
  refine ⟨_, hp, σ', c, he.exec, hc, fun y h1 h2 => hsame y ⟨h1, h2⟩, hsg⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Stage F, final composition, piece 2: budget arithmetic (`ModSr2Hub2PlanQCoreFRamZC2`), prefix `sr2h2qcfzc`

`sr2h2qcfzc_bud_add`: `sr2plBudget C₁ k₁ + sr2plBudget C₂ k₂ ≤ sr2plBudget (C₁+C₂) (max k₁ k₂)`;
`sr2h2qcfzc_bud_mono`; `sr2h2qcfzc_bud_const`: a constant `c ≤ sr2plBudget c k`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcfzc_size_pos (n : ℕ) (e : ℚ) : 1 ≤ srExpSizeExact n e := by
  unfold srExpSizeExact; exact Nat.one_le_two_pow

theorem sr2h2qcfzc_bud_mono {C C' k k' : ℕ} (e : ℚ) (n : ℕ) (hC : C ≤ C') (hk : k ≤ k') :
    sr2plBudget C k e n ≤ sr2plBudget C' k' e n := by
  unfold sr2plBudget
  exact Nat.mul_le_mul (Nat.mul_le_mul hC (Nat.pow_le_pow_right (Nat.succ_pos _) hk)) le_rfl


theorem sr2h2qcfzc_bud_const (c k : ℕ) (e : ℚ) (n : ℕ) : c ≤ sr2plBudget c k e n := by
  unfold sr2plBudget
  have h1 : 1 ≤ (Nat.log2 n + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h2 := sr2h2qcfzc_size_pos n e
  calc c = c * 1 * 1 := by ring
    _ ≤ c * (Nat.log2 n + 1) ^ k * srExpSizeExact n e := Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2

end APSPResearch.Modular.SharedRows

end
end

module

public import Submission.M128
public import Submission.M131
public import Submission.M134
public import Submission.M147
public import Submission.M152
public import Submission.M160
public import Submission.M188
public import Submission.M189
public import Submission.M201
public meta import Submission.M3
public import Submission.M32
public import Submission.M346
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
# Shared-rows 2.8532298, outer-bin loop: the prep frame (`ModSr2LayCoreRamBinsCore`)

The prep procedure runs on the frame `sr2lbCoreArgs c e = c.args 0 ++ extras` (`Sr2lbEx`: the
stored frame's table addresses, sizes and the scratch addresses). Every kernel call passes
variables only (`sr2lbC`), and writes its result to local `99` (`sr2lbx_callThen`).
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

/-- The extra arguments of the prep procedure (locals `60 ..`). -/
structure Sr2lbEx where
  FB : ℕ
  FRW : ℕ
  FMD : ℕ
  FPH : ℕ
  PCL : ℕ
  PH : ℕ
  nBin : ℕ
  nPvB : ℕ
  EO : ℕ
  nP1 : ℕ
  nJ1 : ℕ
  nID : ℕ
  ID : ℕ
  JNK : ℕ
  KQ : ℕ
  KD : ℕ
  BQ : ℕ
  BR : ℕ
  XQ : ℕ
  XR : ℕ
  BN : ℕ
  OB : ℕ
  CLt : ℕ
  nRP : ℕ
  nEP : ℕ
  nRJ : ℕ
  nID1 : ℕ
  nOut1 : ℕ
  one : ℕ

/-- The frame of the prep procedure. -/
def sr2lbCoreArgs (c : Sr2lbCtx) (e : Sr2lbEx) : List ℤ :=
  c.args 0 ++ [(e.FB : ℤ), (e.FRW : ℤ), (e.FMD : ℤ), (e.FPH : ℤ), (e.PCL : ℤ), (e.PH : ℤ), (e.nBin : ℤ), (e.nPvB : ℤ), (e.EO : ℤ), (e.nP1 : ℤ), (e.nJ1 : ℤ), (e.nID : ℤ), (e.ID : ℤ), (e.JNK : ℤ), (e.KQ : ℤ), (e.KD : ℤ), (e.BQ : ℤ), (e.BR : ℤ), (e.XQ : ℤ), (e.XR : ℤ), (e.BN : ℤ), (e.OB : ℤ), (e.CLt : ℤ), (e.nRP : ℤ), (e.nEP : ℤ), (e.nRJ : ℤ), (e.nID1 : ℤ), (e.nOut1 : ℤ), (e.one : ℤ)]


@[simp] lemma Sr2lbEx.fx_0 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 0 = 0 := rfl
@[simp] lemma Sr2lbEx.fx_1 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 1 = (c.numR : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_2 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 2 = (c.numI : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_3 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 3 = (c.numJ : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_4 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 4 = (c.Q : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_5 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 5 = (c.nP : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_6 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 6 = (c.nE : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_7 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 7 = (c.nOut : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_8 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 8 = (c.nMid : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_9 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 9 = (c.nRow : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_10 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 10 = (c.TT : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_11 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 11 = (c.EI : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_12 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 12 = (c.ED : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_13 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 13 = (c.LO : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_14 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 14 = (c.LV : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_15 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 15 = (c.POOL : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_16 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 16 = (c.BK : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_17 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 17 = (c.ROW : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_18 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 18 = (c.MID : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_19 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 19 = (c.PHI : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_20 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 20 = (c.BC : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_21 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 21 = (c.AB : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_22 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 22 = (c.AC : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_23 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 23 = (c.ACU : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_24 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 24 = (c.ABU : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_25 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 25 = (c.CU : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_26 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 26 = (c.t : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_27 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 27 = (c.pBC : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_28 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 28 = (c.pAB : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_29 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 29 = (c.pAC : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_30 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 30 = (c.pACU : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_31 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 31 = (c.pABU : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_32 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 32 = (c.pCU : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_33 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 33 = (c.lenPhi : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_34 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 34 = (c.Bd : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_35 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 35 = (c.PB : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_36 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 36 = (c.PP : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_37 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 37 = (c.RB : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_38 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 38 = (c.QRA : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_39 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 39 = (c.QPA : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_40 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 40 = (c.SQ : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_41 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 41 = (c.CNTQ : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_42 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 42 = (c.DV : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_43 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 43 = (c.DJ : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_44 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 44 = (c.SD : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_45 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 45 = (c.CNTD : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_46 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 46 = (c.QREAD : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_47 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 47 = (c.QPOOL : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_48 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 48 = (c.DON : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_49 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 49 = (c.DEC : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_50 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 50 = (c.RQ : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_51 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 51 = (c.RR : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_52 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 52 = (c.MQ : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_53 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 53 = (c.MR : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_54 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 54 = (c.PHO : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_55 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 55 = (c.XO : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_56 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 56 = (c.YO : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_57 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 57 = (c.ZO : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_58 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 58 = (c.IPF : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_59 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 59 = (c.nPv : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_60 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 60 = (e.FB : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_61 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 61 = (e.FRW : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_62 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 62 = (e.FMD : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_63 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 63 = (e.FPH : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_64 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 64 = (e.PCL : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_65 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 65 = (e.PH : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_66 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 66 = (e.nBin : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_67 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 67 = (e.nPvB : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_68 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 68 = (e.EO : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_69 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 69 = (e.nP1 : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_70 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 70 = (e.nJ1 : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_71 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 71 = (e.nID : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_72 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 72 = (e.ID : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_73 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 73 = (e.JNK : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_74 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 74 = (e.KQ : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_75 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 75 = (e.KD : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_76 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 76 = (e.BQ : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_77 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 77 = (e.BR : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_78 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 78 = (e.XQ : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_79 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 79 = (e.XR : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_80 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 80 = (e.BN : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_81 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 81 = (e.OB : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_82 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 82 = (e.CLt : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_83 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 83 = (e.nRP : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_84 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 84 = (e.nEP : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_85 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 85 = (e.nRJ : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_86 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 86 = (e.nID1 : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_87 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 87 = (e.nOut1 : ℤ) := rfl
@[simp] lemma Sr2lbEx.fx_88 (c : Sr2lbCtx) (e : Sr2lbEx) : frame (sr2lbCoreArgs c e) 88 = (e.one : ℤ) := rfl


/-- A call with variable arguments, result to local `99`. -/
def sr2lbC (i : ℕ) (ks : List ℕ) : Stmt := .call i (ks.map Expr.var) 99

theorem sr2lbx_call {lim : Limits} {P : Program} {d i : ℕ} {ks : List ℕ} {A : List ℤ} {r : ℤ}
    {μ : ℕ → ℤ} {vals : List ℤ} {T' T : ℕ} {R : ℤ → (ℕ → ℤ) → Prop} {Q : State → Prop}
    (hp : Meets lim P i (d + 1) vals μ T' R) (hks : ks.map (frame A) = vals)
    (hne : ∀ k ∈ ks, k ≠ 99)
    (h : ∀ r' μ', R r' μ' → Q ⟨Function.update (frame A) 99 r', μ'⟩)
    (hd : d < lim.depth) (hT : ks.length + 2 + T' ≤ T) :
    Ends lim P d (sr2lbC i ks) ⟨Function.update (frame A) 99 r, μ⟩ T Q := by
  unfold sr2lbC
  refine Ends.callLast hp (fun r' μ' hR => by rw [Function.update_idem]; exact h r' μ' hR)
    ⟨fun e he => ?_, ?_⟩ hd ?_
  · obtain ⟨k, -, rfl⟩ := List.mem_map.mp he; trivial
  · rw [← hks, List.map_map]
    refine List.map_congr_left fun k hk => ?_
    simp only [Function.comp_apply, Expr.val, Function.update_apply, if_neg (hne k hk)]
  · simp only [List.map_map]
    have e1 : ks.map (Expr.cost ∘ Expr.var) = ks.map (fun _ => 1) :=
      List.map_congr_left (fun k _ => rfl)
    rw [e1, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
    omega

theorem sr2lbx_callThen {lim : Limits} {P : Program} {d i : ℕ} {ks : List ℕ} {A : List ℤ}
    {r : ℤ} {μ : ℕ → ℤ} {vals : List ℤ} {T' T T2 : ℕ} {R : ℤ → (ℕ → ℤ) → Prop}
    {Q : State → Prop} {s : Stmt}
    (hp : Meets lim P i (d + 1) vals μ T' R) (hks : ks.map (frame A) = vals)
    (hne : ∀ k ∈ ks, k ≠ 99)
    (h : ∀ r' μ', R r' μ' → Ends lim P d s ⟨Function.update (frame A) 99 r', μ'⟩ T2 Q)
    (hd : d < lim.depth) (hT : ks.length + 2 + T' + T2 ≤ T) :
    Ends lim P d (sr2lbC i ks ;; s) ⟨Function.update (frame A) 99 r, μ⟩ T Q :=
  Ends.seq (ks.length + 2 + T') T2 (sr2lbx_call hp hks hne h hd le_rfl) hT

/-! ## The keys -/

section Keys
variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}

/-- The row of read `p`. -/
noncomputable def sr2lbRowOf (csr : SrListCsr inst μ0) (p : ℕ) : ℕ :=
  Nat.find (⟨numR, Or.inr le_rfl⟩ : ∃ v, p < csr.eOff (v + 1) ∨ numR ≤ v)

lemma sr2lb_eOff_mono (csr : SrListCsr inst μ0) {u v : ℕ} (huv : u ≤ v) (hv : v ≤ numR) :
    csr.eOff u ≤ csr.eOff v := by
  induction v with
  | zero => rw [Nat.le_zero.mp huv]
  | succ v ih =>
    rcases Nat.lt_or_ge u (v + 1) with h | h
    · exact (ih (by omega) (by omega)).trans (csr.heOff_mono v (by omega))
    · rw [Nat.le_antisymm huv h]

lemma sr2lbRowOf_spec (csr : SrListCsr inst μ0) {p : ℕ} (hp : p < csr.eOff numR) :
    sr2lbRowOf csr p < numR ∧ csr.eOff (sr2lbRowOf csr p) ≤ p ∧
      p < csr.eOff (sr2lbRowOf csr p + 1) := by
  have hR : 0 < numR := by
    rcases Nat.eq_zero_or_pos numR with h | h
    · subst h; rw [csr.heOff_zero] at hp; omega
    · exact h
  have hex : ∃ v, p < csr.eOff (v + 1) ∨ numR ≤ v := ⟨numR, Or.inr le_rfl⟩
  have hmin : sr2lbRowOf csr p ≤ numR - 1 :=
    Nat.find_min' hex (Or.inl (by rw [Nat.sub_add_cancel hR]; exact hp))
  have hs := Nat.find_spec hex
  change p < csr.eOff (sr2lbRowOf csr p + 1) ∨ numR ≤ sr2lbRowOf csr p at hs
  refine ⟨by omega, ?_, by omega⟩
  rcases Nat.eq_zero_or_pos (sr2lbRowOf csr p) with h0 | h0
  · rw [h0, csr.heOff_zero]; omega
  · have := Nat.find_min hex (show sr2lbRowOf csr p - 1 < sr2lbRowOf csr p by omega)
    rw [Nat.sub_add_cancel h0] at this
    push_neg at this
    exact this.1

lemma sr2lbRowOf_eq (csr : SrListCsr inst μ0) {p v : ℕ} (hv : v < numR) (h1 : csr.eOff v ≤ p)
    (h2 : p < csr.eOff (v + 1)) : sr2lbRowOf csr p = v := by
  have hp : p < csr.eOff numR := lt_of_lt_of_le h2 (sr2lb_eOff_mono csr hv le_rfl)
  obtain ⟨s1, s2, s3⟩ := sr2lbRowOf_spec csr hp
  rcases Nat.lt_trichotomy (sr2lbRowOf csr p) v with h | h | h
  · have := sr2lb_eOff_mono csr (show sr2lbRowOf csr p + 1 ≤ v by omega) hv.le; omega
  · exact h
  · have := sr2lb_eOff_mono csr (show v + 1 ≤ sr2lbRowOf csr p by omega) s1.le; omega

/-- A list is nonempty iff its CSR slot is. -/
lemma sr2lb_L_ne_iff (csr : SrListCsr inst μ0)
    (hlr : ∀ p < csr.lOff (numR * numJ), 0 ≤ μ0 (csr.L_VAL + p) ∧ μ0 (csr.L_VAL + p) < 2 ^ w)
    (v : Fin numR) (j : Fin numJ) :
    (inst.L v j).Nonempty ↔ csr.lOff (v.val * numJ + j.val) < csr.lOff (v.val * numJ + j.val + 1) := by
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨p, h1, h2, -⟩ := (csr.hl_mem_iff v j l).mp hl
    omega
  · intro hlt
    have hs := sr2ma_lOff_mono csr (sr2ma_slot_le v.isLt j.isLt) le_rfl
    obtain ⟨b0, b1⟩ := hlr (csr.lOff (v.val * numJ + j.val)) (by omega)
    refine ⟨((μ0 (csr.L_VAL + csr.lOff (v.val * numJ + j.val))).toNat : ZMod (2 ^ w)), ?_⟩
    rw [csr.hl_mem_iff v j]
    refine ⟨csr.lOff (v.val * numJ + j.val), le_rfl, hlt, ?_⟩
    have h3 := Int.toNat_of_nonneg b0
    have hlt2 : (μ0 (csr.L_VAL + csr.lOff (v.val * numJ + j.val))).toNat < 2 ^ w := by
      have h4 : ((2 ^ w : ℕ) : ℤ) = 2 ^ w := by push_cast; rfl
      omega
    rw [ZMod.val_natCast_of_lt hlt2]
    exact h3.symm

end Keys

/-- Table values on `ℕ` indices (`0` out of range). -/
def sr2lbBinN {numR numJ nPv : ℕ} (F : Sr2lcFrame numR numJ nPv) (v a : ℕ) : ℕ :=
  if h : v < numR ∧ a < nPv then (F.bin (⟨v, h.1⟩, ⟨a, h.2⟩)).val else 0
def sr2lbRowN {numR numJ nPv : ℕ} (F : Sr2lcFrame numR numJ nPv) (v a : ℕ) : ℕ :=
  if h : v < numR ∧ a < nPv then (F.row (⟨v, h.1⟩, ⟨a, h.2⟩)).val else 0
def sr2lbClsN {numR numJ nPv : ℕ} (F : Sr2lcFrame numR numJ nPv) (v a : ℕ) : ℕ :=
  if h : v < numR ∧ a < nPv then (F.cls (⟨v, h.1⟩, ⟨a, h.2⟩)).val else 0
def sr2lbPiN {numJ nP : ℕ} (π : Fin numJ → Fin nP) (j : ℕ) : ℕ :=
  if h : j < numJ then (π ⟨j, h⟩).val else 0

/-- The query keys. -/
noncomputable def sr2lbKq {numR numI numJ w nPv : ℕ} {inst : SrListInst numR numI numJ w}
    {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0) (F : Sr2lcFrame numR numJ nPv) (nP x : ℕ) : ℕ :=
  sr2lbBinN F (sr2lbRowOf csr (x / nP)) (x % nP) / F.dims.ACU ^ F.t

/-- The donor keys. -/
def sr2lbKd {numR numI numJ w nP nPv : ℕ} {inst : SrListInst numR numI numJ w}
    {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0) (F : Sr2lcFrame numR numJ nPv)
    (π : Fin numJ → Fin nP) (y : ℕ) : ℕ :=
  if csr.lOff y < csr.lOff (y + 1) then sr2lbBinN F (y / numJ) (sr2lbPiN π (y % numJ)) /
    F.dims.ACU ^ F.t else F.nOut

/-- **The keys of the restricted frame.** -/
lemma sr2lb_keys {numR numI numJ w nP nPv : ℕ} (hPv : nP ≤ nPv)
    {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0)
    (hlr : ∀ p < csr.lOff (numR * numJ), 0 ≤ μ0 (csr.L_VAL + p) ∧ μ0 (csr.L_VAL + p) < 2 ^ w)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nPv) :
    Sr2lbKeys csr nP (fun j => Fin.castLE (le_refl nP) (π j)) (sr2lbRestrF hPv F)
      (sr2lbRowOf csr) (sr2lbKq csr F nP) (sr2lbKd csr F π) := by
  refine ⟨fun p hp => sr2lbRowOf_spec csr hp, fun x hx hv ha => ?_, fun y hy hv hj => ?_⟩
  · simp only [sr2lbKq, sr2lbBinN, dif_pos (And.intro hv (lt_of_lt_of_le ha hPv))]
    rfl
  · have hne := sr2lb_L_ne_iff csr hlr ⟨y / numJ, hv⟩ ⟨y % numJ, hj⟩
    have hy' : y / numJ * numJ + y % numJ = y := by rw [Nat.mul_comm]; exact Nat.div_add_mod y numJ
    simp only [hy'] at hne
    simp only [sr2lbKd, hne]
    split_ifs with h
    · simp only [sr2lbPiN, dif_pos hj, sr2lbBinN, dif_pos (And.intro hv (lt_of_lt_of_le (π ⟨y % numJ, hj⟩).isLt hPv))]
      rfl
    · rfl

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


/-!
# Shared-rows 2.8532298, outer-bin loop: the point tables (`ModSr2LayCoreRamBinsPrepP`)

`sr2lb_prepP_ends`: the identity array `ID`, the point split `XQ, XR`, the bin split `BQ, BR`,
the gathered bins `BN` and classes `CLt`, the outer bins `OB`, and the tables `PB`, `PP`, `ROW`,
`MID`, `PHI` of the restricted frame.
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

theorem sr2lbx_callThen' {lim : Limits} {P : Program} {d i : ℕ} {ks : List ℕ} {A : List ℤ}
    {r : ℤ} {μ : ℕ → ℤ} {vals : List ℤ} {T' a T2 : ℕ} {R : ℤ → (ℕ → ℤ) → Prop}
    {Q : State → Prop} {s : Stmt}
    (hp : Meets lim P i (d + 1) vals μ T' R) (hks : ks.map (frame A) = vals)
    (hne : ∀ k ∈ ks, k ≠ 99)
    (h : ∀ r' μ', R r' μ' → Ends lim P d s ⟨Function.update (frame A) 99 r', μ'⟩ T2 Q)
    (hd : d < lim.depth) (hT : ks.length + 2 + T' ≤ a) :
    Ends lim P d (sr2lbC i ks ;; s) ⟨Function.update (frame A) 99 r, μ⟩ (a + T2) Q :=
  sr2lbx_callThen hp hks hne h hd (by omega)

/-! ## Point indices -/

lemma sr2lbFT_pt {numR nP nPv x : ℕ} (hPv : nP ≤ nPv) (hx : x < numR * nP) :
    x / nP < numR ∧ x % nP < nP ∧ x % nP < nPv ∧ 0 < nP :=
  ⟨sr2lb_div_lt hx, sr2lb_mod_lt hx, lt_of_lt_of_le (sr2lb_mod_lt hx) hPv, sr2lb_pos_right hx⟩

lemma sr2lbFT_vals {numR numJ nP nPv : ℕ} {μ : ℕ → ℤ} {F : Sr2lcFrame numR numJ nPv}
    {BIN ROW MID PHI PCL : ℕ} (h : Sr2lbFTabs μ F BIN ROW MID PHI PCL) (hPv : nP ≤ nPv) {x : ℕ}
    (hx : x < numR * nP) :
    μ (BIN + x / nP * nPv + x % nP) = (sr2lbBinN F (x / nP) (x % nP) : ℤ) ∧
      μ (ROW + x / nP * nPv + x % nP) = (sr2lbRowN F (x / nP) (x % nP) : ℤ) ∧
      μ (PCL + x / nP * nPv + x % nP) = (sr2lbClsN F (x / nP) (x % nP) : ℤ) := by
  obtain ⟨h1, -, h3, -⟩ := sr2lbFT_pt hPv hx
  have hb := h.2.1 ⟨x / nP, h1⟩ ⟨x % nP, h3⟩
  have hr := h.2.2.1 ⟨x / nP, h1⟩ ⟨x % nP, h3⟩
  have hc := h.1 ⟨x / nP, h1⟩ ⟨x % nP, h3⟩
  simp only at hb hr hc
  refine ⟨?_, ?_, ?_⟩
  · rw [hb]; simp [sr2lbBinN, h1, h3]
  · rw [hr]; simp [sr2lbRowN, h1, h3]
  · rw [hc]; simp [sr2lbClsN, h1, h3]

lemma sr2lbBinN_lt {numR numJ nPv : ℕ} (F : Sr2lcFrame numR numJ nPv) {v a : ℕ} (hv : v < numR)
    (ha : a < nPv) : sr2lbBinN F v a < F.nBin ∧ sr2lbClsN F v a < F.nCls := by
  simp only [sr2lbBinN, sr2lbClsN, dif_pos (And.intro hv ha)]
  exact ⟨Fin.isLt _, Fin.isLt _⟩

/-! ## The fragment -/

/-- The point-table fragment of the prep. -/
def sr2lbPrepP (iDM iKQ iG iCp : ℕ) : Stmt :=
  sr2lbC iDM [71, 86, 73, 72] ;;
  sr2lbC iDM [83, 69, 78, 79] ;;
  sr2lbC iDM [66, 30, 76, 77] ;;
  sr2lbC iKQ [83, 80, 60, 72, 78, 79, 67] ;;
  sr2lbC iKQ [83, 82, 64, 72, 78, 79, 67] ;;
  sr2lbC iG [83, 80, 76, 81, 88] ;;
  sr2lbC iG [83, 80, 77, 35, 88] ;;
  sr2lbC iG [83, 82, 65, 36, 88] ;;
  sr2lbC iKQ [83, 17, 61, 72, 78, 79, 67] ;;
  sr2lbC iCp [85, 62, 18] ;;
  sr2lbC iCp [33, 63, 19]

def sr2lbPrepPTime (nID nRP nBin nRJ lenPhi : ℕ) : ℕ :=
  (6 + srDivModTabSteps nID) + ((6 + srDivModTabSteps nRP) + ((6 + srDivModTabSteps nBin) +
  ((9 + sr2lbKeyQTime nRP) + ((9 + sr2lbKeyQTime nRP) + ((7 + sr2lbGatherTime nRP) +
  ((7 + sr2lbGatherTime nRP) + ((7 + sr2lbGatherTime nRP) + ((9 + sr2lbKeyQTime nRP) +
  ((5 + sr2lbCopyTime nRJ) + (5 + sr2lbCopyTime lenPhi))))))))))

set_option maxHeartbeats 8000000 in
theorem sr2lb_prepP_ends {lim : Limits} {P : Program} {d iDM iKQ iG iCp : ℕ}
    (hDM : P[iDM]? = some srDivModTabBody) (hKQ : P[iKQ]? = some sr2lbKeyQ)
    (hG : P[iG]? = some sr2lbGather) (hCp : P[iCp]? = some sr2lbCopy) (hd : d < lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    {numR numJ nP nPv w : ℕ} (hPv : nP ≤ nPv) (F : Sr2lcFrame numR numJ nPv)
    (ξ : ℕ → ZMod (2 ^ w)) (c : Sr2lbCtx) (e : Sr2lbEx) (BASE : ℕ) (μ : ℕ → ℤ)
    (eRP : e.nRP = numR * nP) (eRJ : e.nRJ = numR * numJ) (eID1 : e.nID1 = e.nID + 1)
    (eP1 : 0 < nP → e.nP1 = nP) (hP1 : 0 < e.nP1) (eOne : e.one = 1) (eBin : e.nBin = F.nBin)
    (ePvB : e.nPvB = nPv) (eACU : c.pACU = F.dims.ACU ^ F.t) (hACU : 0 < F.dims.ACU ^ F.t)
    (hnR : numR ≤ e.nID)
    (wID1 : (e.nID1 : ℤ) ≤ lim.word) (wP1 : (e.nP1 : ℤ) ≤ lim.word)
    (wACU : (c.pACU : ℤ) ≤ lim.word)
    (L1 : BASE ≤ c.PB) (L2 : c.PB + e.nRP ≤ c.PP) (L3 : c.PP + e.nRP ≤ c.ROW)
    (L4 : c.ROW + e.nRP ≤ c.MID) (L5 : c.MID + e.nRJ ≤ c.PHI) (L6 : c.PHI + c.lenPhi ≤ e.JNK)
    (L7 : e.JNK + e.nID ≤ e.ID) (L8 : e.ID + e.nID ≤ e.XQ) (L9 : e.XQ + e.nRP ≤ e.XR)
    (L10 : e.XR + e.nRP ≤ e.BQ) (L11 : e.BQ + e.nBin ≤ e.BR) (L12 : e.BR + e.nBin ≤ e.BN)
    (L13 : e.BN + e.nRP ≤ e.OB) (L14 : e.OB + e.nRP ≤ e.CLt) (L15 : e.CLt + e.nRP ≤ lim.space)
    (hFT : ∀ μ'' : ℕ → ℤ, (∀ a < BASE, μ'' a = μ a) →
      Sr2lbFTabs μ'' F e.FB e.FRW e.FMD e.FPH e.PCL)
    (hcells : ∀ (v : Fin numR) (a : Fin nPv), e.FB + v.val * nPv + a.val < BASE ∧
      e.FRW + v.val * nPv + a.val < BASE ∧ e.PCL + v.val * nPv + a.val < BASE)
    (hcM : e.FMD + e.nRJ ≤ BASE) (hcP : e.FPH + c.lenPhi ≤ BASE)
    (hPH : ∀ k < F.nCls, μ (e.PH + k) = ((ξ k).val : ℤ)) (hPHb : e.PH + F.nCls ≤ BASE)
    (r : ℤ) :
    Ends lim P d (sr2lbPrepP iDM iKQ iG iCp)
      ⟨Function.update (frame (sr2lbCoreArgs c e)) 99 r, μ⟩
      (sr2lbPrepPTime e.nID e.nRP e.nBin e.nRJ c.lenPhi) fun σ =>
      (∃ r', σ.loc = Function.update (frame (sr2lbCoreArgs c e)) 99 r') ∧
      (∀ i < e.nID, σ.mem (e.ID + i) = (i : ℤ)) ∧
      (∀ x < e.nRP, σ.mem (e.OB + x) =
        ((sr2lbBinN F (x / nP) (x % nP) / F.dims.ACU ^ F.t : ℕ) : ℤ)) ∧
      (∀ x < e.nRP, σ.mem (c.PB + x) =
        ((sr2lbBinN F (x / nP) (x % nP) % F.dims.ACU ^ F.t : ℕ) : ℤ)) ∧
      (∀ x < e.nRP, σ.mem (c.PP + x) = ((ξ (sr2lbClsN F (x / nP) (x % nP))).val : ℤ)) ∧
      (∀ x < e.nRP, σ.mem (c.ROW + x) = (sr2lbRowN F (x / nP) (x % nP) : ℤ)) ∧
      (∀ y < e.nRJ, σ.mem (c.MID + y) = μ (e.FMD + y)) ∧
      (∀ i < c.lenPhi, σ.mem (c.PHI + i) = μ (e.FPH + i)) ∧
      (∀ a, (a < c.PB ∨ (c.PP + e.nRP ≤ a ∧ a < c.ROW) ∨ (c.PHI + c.lenPhi ≤ a ∧ a < e.JNK) ∨
        e.CLt + e.nRP ≤ a) → σ.mem a = μ a) := by
  have hsp0 : (0 : ℤ) ≤ lim.space := Int.natCast_nonneg _
  have hX : ∀ x < e.nRP, x / nP < numR ∧ x % nP < nP ∧ x % nP < nPv ∧
      x / e.nP1 = x / nP ∧ x % e.nP1 = x % nP := fun x hx => by
    rw [eRP] at hx
    obtain ⟨h1, h2, h3, h4⟩ := sr2lbFT_pt hPv hx
    exact ⟨h1, h2, h3, by rw [eP1 h4], by rw [eP1 h4]⟩
  have hcell : ∀ x < e.nRP, e.FB + x / nP * nPv + x % nP < BASE ∧
      e.FRW + x / nP * nPv + x % nP < BASE ∧ e.PCL + x / nP * nPv + x % nP < BASE :=
    fun x hx => hcells ⟨x / nP, (hX x hx).1⟩ ⟨x % nP, (hX x hx).2.2.1⟩
  have hbinlt : ∀ x < e.nRP, sr2lbBinN F (x / nP) (x % nP) < e.nBin ∧
      sr2lbClsN F (x / nP) (x % nP) < F.nCls := fun x hx => by
    rw [eBin]; exact sr2lbBinN_lt F (hX x hx).1 (hX x hx).2.2.1
  unfold sr2lbPrepP sr2lbPrepPTime
  -- 1: ID
  refine sr2lbx_callThen' (sr2lb_ofBody hDM (srDivModTab_ends (lim := lim) (Prog := P)
    (dp := d + 1) (n := e.nID) (d := e.nID1) (QUOT := e.JNK) (REM := e.ID) (μ := μ) (by omega)
    hsw wID1 (by omega) (by omega) (Or.inl (by omega)))) rfl (by decide)
    (fun r1 μ1 h1 => ?_) hd (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨σ1, ⟨-, G1, K1⟩, hm1⟩ := h1
  rw [hm1] at G1 K1
  have K1' : ∀ a, (a < e.JNK ∨ e.ID + e.nID ≤ a) → μ1 a = μ a := fun a ha =>
    K1 a (by omega) (by omega)
  -- 2: XQ, XR
  refine sr2lbx_callThen' (sr2lb_ofBody hDM (srDivModTab_ends (lim := lim) (Prog := P)
    (dp := d + 1) (n := e.nRP) (d := e.nP1) (QUOT := e.XQ) (REM := e.XR) (μ := μ1) hP1
    hsw wP1 (by omega) (by omega) (Or.inl (by omega)))) rfl (by decide)
    (fun r2 μ2 h2 => ?_) hd (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨σ2, ⟨-, G2, K2⟩, hm2⟩ := h2
  rw [hm2] at G2 K2
  have K2' : ∀ a, (a < e.XQ ∨ e.XR + e.nRP ≤ a) → μ2 a = μ1 a := fun a ha =>
    K2 a (by omega) (by omega)
  -- 3: BQ, BR
  refine sr2lbx_callThen' (sr2lb_ofBody hDM (srDivModTab_ends (lim := lim) (Prog := P)
    (dp := d + 1) (n := e.nBin) (d := c.pACU) (QUOT := e.BQ) (REM := e.BR) (μ := μ2)
    (by rw [eACU]; exact hACU) hsw wACU (by omega) (by omega) (Or.inl (by omega)))) rfl
    (by decide) (fun r3 μ3 h3 => ?_) hd (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨σ3, ⟨-, G3, K3⟩, hm3⟩ := h3
  rw [hm3] at G3 K3
  have K3' : ∀ a, (a < e.BQ ∨ e.BR + e.nBin ≤ a) → μ3 a = μ2 a := fun a ha =>
    K3 a (by omega) (by omega)
  have Kb3 : ∀ a < BASE, μ3 a = μ a := fun a ha => by
    rw [K3' a (by omega), K2' a (by omega), K1' a (by omega)]
  have FT3 := hFT μ3 Kb3
  -- reads of the split tables at step 3
  have hXQ3 : ∀ x < e.nRP, μ3 (e.XQ + x) = ((x / nP : ℕ) : ℤ) ∧
      μ3 (e.XR + x) = ((x % nP : ℕ) : ℤ) ∧ μ3 (e.ID + x / nP) = ((x / nP : ℕ) : ℤ) := by
    intro x hx
    obtain ⟨x1, x2, x3, x4, x5⟩ := hX x hx
    refine ⟨?_, ?_, ?_⟩
    · rw [K3' _ (by omega), (G2 x hx).1, x4]
    · rw [K3' _ (by omega), (G2 x hx).2, x5]
    · rw [K3' _ (by omega), K2' _ (by omega), (G1 _ (by omega)).2, Nat.mod_eq_of_lt (by omega)]
  -- 4: BN
  have hdisQ : ∀ (KQ : ℕ), e.BN ≤ KQ → ∀ x < e.nRP, ∀ c' ∈ [e.XQ + x, e.XR + x, e.ID + x / nP,
      e.FB + x / nP * e.nPvB + x % nP], c' < KQ ∨ KQ + e.nRP ≤ c' := by
    intro KQ hKQ x hx c' hc'
    have := hcell x hx; have := hX x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false, id] at hc'
    rw [ePvB] at hc'
    rcases hc' with h | h | h | h <;> subst h <;> omega
  refine sr2lbx_callThen' (sr2lb_ofBody hKQ (sr2lbKeyQ_ends (lim := lim) (P := P) (d := d + 1)
    (μ := μ3) (n := e.nRP) (KQ := e.BN) (PQ := e.FB) (RB := e.ID) (QD := e.XQ) (QR := e.XR)
    (nP := e.nPvB) (fun x => x / nP) (fun x => x % nP) id hsw (by omega)
    (fun x hx => hXQ3 x hx)
    (fun x hx => by have := hcell x hx; have := hX x hx; rw [ePvB]; simp only [id]; omega)
    (by omega) (fun x hx => hdisQ e.BN le_rfl x hx))) rfl (by decide)
    (fun r4 μ4 h4 => ?_) hd (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨σ4, ⟨G4, K4⟩, hm4⟩ := h4
  rw [hm4] at G4 K4
  have Kb4 : ∀ a < BASE, μ4 a = μ a := fun a ha => by rw [K4 a (by omega), Kb3 a ha]
  have hBN4 : ∀ x < e.nRP, μ4 (e.BN + x) = (sr2lbBinN F (x / nP) (x % nP) : ℤ) := by
    intro x hx
    rw [G4 x hx]; simp only [id]; rw [ePvB]; rw [eRP] at hx; exact (sr2lbFT_vals FT3 hPv hx).1
  -- 5: CLt
  refine sr2lbx_callThen' (sr2lb_ofBody hKQ (sr2lbKeyQ_ends (lim := lim) (P := P) (d := d + 1)
    (μ := μ4) (n := e.nRP) (KQ := e.CLt) (PQ := e.PCL) (RB := e.ID) (QD := e.XQ) (QR := e.XR)
    (nP := e.nPvB) (fun x => x / nP) (fun x => x % nP) id hsw (by omega)
    (fun x hx => by
      have := hX x hx
      rw [K4 _ (by omega), K4 _ (by omega), K4 _ (by omega)]; exact hXQ3 x hx)
    (fun x hx => by have := hcell x hx; have := hX x hx; rw [ePvB]; simp only [id]; omega)
    (by omega) (fun x hx c' hc' => by
      have := hcell x hx; have := hX x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false, id] at hc'
      rw [ePvB] at hc'
      rcases hc' with h | h | h | h <;> subst h <;> omega))) rfl (by decide)
    (fun r5 μ5 h5 => ?_) hd (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨σ5, ⟨G5, K5⟩, hm5⟩ := h5
  rw [hm5] at G5 K5
  have Kb5 : ∀ a < BASE, μ5 a = μ a := fun a ha => by rw [K5 a (by omega), Kb4 a ha]
  have hCL5 : ∀ x < e.nRP, μ5 (e.CLt + x) = (sr2lbClsN F (x / nP) (x % nP) : ℤ) := by
    intro x hx
    rw [G5 x hx]; simp only [id]; rw [ePvB, K4 _ (by have := hcell x hx; omega)]
    rw [eRP] at hx; exact (sr2lbFT_vals FT3 hPv hx).2.2
  have hBN5 : ∀ x < e.nRP, μ5 (e.BN + x) = (sr2lbBinN F (x / nP) (x % nP) : ℤ) :=
    fun x hx => by rw [K5 _ (by omega)]; exact hBN4 x hx
  have hBQ5 : ∀ b < e.nBin, μ5 (e.BQ + b) = ((b / c.pACU : ℕ) : ℤ) ∧
      μ5 (e.BR + b) = ((b % c.pACU : ℕ) : ℤ) := fun b hb => by
    rw [K5 _ (by omega), K4 _ (by omega), K5 _ (by omega), K4 _ (by omega)]; exact G3 b hb
  -- 6: OB
  refine sr2lbx_callThen' (sr2lb_ofBody hG (sr2lbGather_ends (lim := lim) (P := P) (d := d + 1)
    (μ := μ5) (n := e.nRP) (SRC := e.BN) (A := e.BQ) (D := e.OB) (s := e.one)
    (fun x => sr2lbBinN F (x / nP) (x % nP)) hsw (by omega) (by omega) hBN5
    (fun q hq => by have := hbinlt q hq; rw [eOne]; omega)
    (fun q hq q' hq' => by have := hbinlt q hq; rw [eOne]; omega))) rfl (by decide)
    (fun r6 μ6 h6 => ?_) hd (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨σ6, ⟨G6, K6⟩, hm6⟩ := h6
  rw [hm6] at G6 K6
  rw [eOne] at G6 K6
  have K6' : ∀ a, (a < e.OB ∨ e.OB + e.nRP ≤ a) → μ6 a = μ5 a := fun a ha =>
    K6 a fun q hq => by omega
  -- 7: PB
  refine sr2lbx_callThen' (sr2lb_ofBody hG (sr2lbGather_ends (lim := lim) (P := P) (d := d + 1)
    (μ := μ6) (n := e.nRP) (SRC := e.BN) (A := e.BR) (D := c.PB) (s := e.one)
    (fun x => sr2lbBinN F (x / nP) (x % nP)) hsw (by omega) (by omega)
    (fun q hq => by rw [K6' _ (by omega)]; exact hBN5 q hq)
    (fun q hq => by have := hbinlt q hq; rw [eOne]; omega)
    (fun q hq q' hq' => by have := hbinlt q hq; rw [eOne]; omega))) rfl (by decide)
    (fun r7 μ7 h7 => ?_) hd (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨σ7, ⟨G7, K7⟩, hm7⟩ := h7
  rw [hm7] at G7 K7
  rw [eOne] at G7 K7
  have K7' : ∀ a, (a < c.PB ∨ c.PB + e.nRP ≤ a) → μ7 a = μ6 a := fun a ha =>
    K7 a fun q hq => by omega
  -- 8: PP
  refine sr2lbx_callThen' (sr2lb_ofBody hG (sr2lbGather_ends (lim := lim) (P := P) (d := d + 1)
    (μ := μ7) (n := e.nRP) (SRC := e.CLt) (A := e.PH) (D := c.PP) (s := e.one)
    (fun x => sr2lbClsN F (x / nP) (x % nP)) hsw (by omega) (by omega)
    (fun q hq => by rw [K7' _ (by omega), K6' _ (by omega)]; exact hCL5 q hq)
    (fun q hq => by have := hbinlt q hq; rw [eOne]; omega)
    (fun q hq q' hq' => by have := hbinlt q hq; rw [eOne]; omega))) rfl (by decide)
    (fun r8 μ8 h8 => ?_) hd (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨σ8, ⟨G8, K8⟩, hm8⟩ := h8
  rw [hm8] at G8 K8
  rw [eOne] at G8 K8
  have K8' : ∀ a, (a < c.PP ∨ c.PP + e.nRP ≤ a) → μ8 a = μ7 a := fun a ha =>
    K8 a fun q hq => by omega
  have Kb8 : ∀ a < BASE, μ8 a = μ a := fun a ha => by
    rw [K8' a (by omega), K7' a (by omega), K6' a (by omega), Kb5 a ha]
  have K38 : ∀ a, (a < c.PB ∨ (c.PP + e.nRP ≤ a ∧ a < e.BN) ∨ e.CLt + e.nRP ≤ a) →
      μ8 a = μ3 a := fun a ha => by
    rw [K8' a (by omega), K7' a (by omega), K6' a (by omega), K5 a (by omega), K4 a (by omega)]
  -- 9: ROW
  refine sr2lbx_callThen' (sr2lb_ofBody hKQ (sr2lbKeyQ_ends (lim := lim) (P := P) (d := d + 1)
    (μ := μ8) (n := e.nRP) (KQ := c.ROW) (PQ := e.FRW) (RB := e.ID) (QD := e.XQ) (QR := e.XR)
    (nP := e.nPvB) (fun x => x / nP) (fun x => x % nP) id hsw (by omega)
    (fun x hx => by
      have := hX x hx
      simp only [id]
      rw [K38 (e.XQ + x) (by omega), K38 (e.XR + x) (by omega),
        K38 (e.ID + x / nP) (by
          have h1 : x / nP < numR := (hX x hx).1
          generalize x / nP = u at h1 ⊢
          omega)]
      exact hXQ3 x hx)
    (fun x hx => by have := hcell x hx; have := hX x hx; rw [ePvB]; simp only [id]; omega)
    (by omega) (fun x hx c' hc' => by
      have := hcell x hx; have := hX x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false, id] at hc'
      rw [ePvB] at hc'
      obtain ⟨y1, y2, y3⟩ := this
      obtain ⟨z1, z2, z3⟩ := hcell x hx
      clear hX hcell hbinlt hXQ3
      generalize x / nP = u at *
      generalize x % nP = u' at *
      rcases hc' with h | h | h | h <;> subst h <;> omega))) rfl (by decide)
    (fun r9 μ9 h9 => ?_) hd (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨σ9, ⟨G9, K9⟩, hm9⟩ := h9
  rw [hm9] at G9 K9
  -- 10: MID
  refine sr2lbx_callThen' (sr2lb_ofBody hCp (sr2lbCopy_ends (lim := lim) (P := P) (d := d + 1)
    (μ := μ9) (n := e.nRJ) (A := e.FMD) (D := c.MID) hsw (Or.inr (by omega)) (by omega)
    (Or.inr (Or.inl (by omega))))) rfl (by decide)
    (fun r10 μ10 h10 => ?_) hd (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨σ10, ⟨G10, K10⟩, hm10⟩ := h10
  rw [hm10] at G10 K10
  -- 11: PHI
  refine sr2lbx_call (sr2lb_ofBody hCp (sr2lbCopy_ends (lim := lim) (P := P) (d := d + 1)
    (μ := μ10) (n := c.lenPhi) (A := e.FPH) (D := c.PHI) hsw (Or.inr (by omega)) (by omega)
    (Or.inr (Or.inl (by omega))))) rfl (by decide)
    (fun r11 μ11 h11 => ?_) hd (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨σ11, ⟨G11, K11⟩, hm11⟩ := h11
  rw [hm11] at G11 K11
  -- the final memory
  have Kup : ∀ a, (a < c.ROW ∨ c.PHI + c.lenPhi ≤ a) → μ11 a = μ8 a := fun a ha => by
    rw [K11 a (by omega), K10 a (by omega), K9 a (by omega)]
  dsimp only
  refine ⟨⟨r11, rfl⟩, fun i hi => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, fun y hy => ?_, fun i hi => ?_, fun a ha => ?_⟩
  · rw [Kup _ (by omega), K8' _ (by omega), K7' _ (by omega), K6' _ (by omega), K5 _ (by omega),
      K4 _ (by omega), K3' _ (by omega), K2' _ (by omega), (G1 i hi).2,
      Nat.mod_eq_of_lt (by omega)]
  · have hb := hbinlt x hx
    have g := G6 x hx
    rw [Nat.one_mul] at g
    rw [Kup _ (by omega), K8' _ (by omega), K7' _ (by omega), g, (hBQ5 _ hb.1).1, eACU]
  · have hb := hbinlt x hx
    have g := G7 x hx
    rw [Nat.one_mul] at g
    rw [Kup _ (by omega), K8' _ (by omega), g, K6' _ (by omega), (hBQ5 _ hb.1).2, eACU]
  · have hb := hbinlt x hx
    have g := G8 x hx
    rw [Nat.one_mul] at g
    rw [Kup _ (by omega), g, K7' _ (by omega), K6' _ (by omega), Kb5 _ (by omega)]
    exact hPH _ hb.2
  · rw [K11 _ (by omega), K10 _ (by omega), G9 x hx]
    simp only [id]
    rw [ePvB, Kb8 _ (by have := hcell x hx; omega)]
    rw [eRP] at hx; exact (sr2lbFT_vals (hFT μ fun _ _ => rfl) hPv hx).2.1
  · rw [K11 _ (by omega), G10 y hy, K9 _ (by omega), Kb8 _ (by omega)]
  · rw [G11 i hi, K10 _ (by omega), K9 _ (by omega), Kb8 _ (by omega)]
  · rw [Kup _ (by omega), K8' _ (by omega), K7' _ (by omega), K6' _ (by omega), K5 _ (by omega),
      K4 _ (by omega), K3' _ (by omega), K2' _ (by omega), K1' _ (by omega)]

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


/-!
# Shared-rows 2.8532298, outer-bin loop: the sorted query and donor tables
(`ModSr2LayCoreRamBinsPrepQ`)

`sr2lb_prepQ_ends`: the read rows `RB`, the query split `QRA, QPA`, the query keys (scratch `KQ`),
the sorted queries `SQ` with their bin starts `CNTQ`; the donor split `DV, DJ`, the donor keys
(scratch `KD`), the sorted donors `SD` with their bin starts `CNTD`.
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

lemma sr2lbq_dm {v a n : ℕ} (ha : a < n) : (v * n + a) / n = v ∧ (v * n + a) % n = a := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

lemma sr2lbBinN_div_lt {numR numJ nPv : ℕ} (F : Sr2lcFrame numR numJ nPv)
    (hNB : F.nBin ≤ F.nOut * F.dims.ACU ^ F.t) {v a : ℕ} (hv : v < numR) (ha : a < nPv) :
    sr2lbBinN F v a / F.dims.ACU ^ F.t < F.nOut := by
  have hb := (sr2lbBinN_lt F hv ha).1
  have hpos : 0 < F.dims.ACU ^ F.t := by
    rcases Nat.eq_zero_or_pos (F.dims.ACU ^ F.t) with h | h
    · rw [h, mul_zero] at hNB; omega
    · exact h
  rw [Nat.div_lt_iff_lt_mul hpos]; omega

def sr2lbPrepQTime (numR nE nEP nRJ nOut : ℕ) : ℕ :=
  (5 + sr2lbReadBlkTime numR nE) + ((6 + srDivModTabSteps nEP) + ((9 + sr2lbKeyQTime nEP) +
  ((10 + countSortTime nEP nOut) + ((6 + srDivModTabSteps nRJ) + ((11 + sr2lbKeyDTime nRJ) +
  (10 + countSortTime nRJ (nOut + 1)))))))

/-- The query/donor fragment of the prep. -/
def sr2lbPrepQ (iRB iDM iKQ iKD iCS : ℕ) : Stmt :=
  sr2lbC iRB [1, 68, 37] ;;
  sr2lbC iDM [84, 69, 38, 39] ;;
  sr2lbC iKQ [84, 74, 81, 37, 38, 39, 5] ;;
  sr2lbC iCS [84, 72, 40, 74, 88, 0, 7, 41] ;;
  sr2lbC iDM [85, 70, 42, 43] ;;
  sr2lbC iKD [85, 75, 13, 81, 42, 43, 15, 5, 7] ;;
  sr2lbC iCS [85, 72, 44, 75, 88, 0, 87, 45]

set_option maxHeartbeats 8000000 in
theorem sr2lb_prepQ_ends {lim : Limits} {P : Program} {d iRB iDM iKQ iKD iCS : ℕ}
    (hRB : P[iRB]? = some sr2lbReadBlk) (hDM : P[iDM]? = some srDivModTabBody)
    (hKQ : P[iKQ]? = some sr2lbKeyQ) (hKD : P[iKD]? = some sr2lbKeyD)
    (hCS : P[iCS]? = some countSortBody) (hd : d < lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word)
    {numR numI numJ w nP nPv : ℕ} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
    (csr : SrListCsr inst μ0) (hPv : nP ≤ nPv) (F : Sr2lcFrame numR numJ nPv)
    (π : Fin numJ → Fin nP) (hNB : F.nBin ≤ F.nOut * F.dims.ACU ^ F.t)
    (c : Sr2lbCtx) (e : Sr2lbEx) (μ : ℕ → ℤ)
    (eR : c.numR = numR) (eJ : c.numJ = numJ) (eP : c.nP = nP) (eE : c.nE = csr.eOff numR)
    (eOut : c.nOut = F.nOut) (eEP : e.nEP = c.nE * nP) (eRJ : e.nRJ = numR * numJ)
    (eRP : e.nRP = numR * nP) (eOut1 : e.nOut1 = c.nOut + 1) (eOne : e.one = 1)
    (eP1 : 0 < nP → e.nP1 = nP) (hP1 : 0 < e.nP1) (eJ1 : 0 < numJ → e.nJ1 = numJ)
    (hJ1 : 0 < e.nJ1) (wP1 : (e.nP1 : ℤ) ≤ lim.word) (wJ1 : (e.nJ1 : ℤ) ≤ lim.word)
    (hEPid : e.nEP ≤ e.nID) (hRJid : e.nRJ ≤ e.nID)
    (hEO : ∀ v ≤ numR, μ (e.EO + v) = (csr.eOff v : ℤ))
    (hLO : ∀ y ≤ e.nRJ, μ (c.LO + y) = (csr.lOff y : ℤ))
    (hPL : ∀ j : Fin numJ, μ (c.POOL + j.val) = ((π j).val : ℤ))
    (hOB : ∀ x < e.nRP, μ (e.OB + x) =
      ((sr2lbBinN F (x / nP) (x % nP) / F.dims.ACU ^ F.t : ℕ) : ℤ))
    (hID : ∀ i < e.nID, μ (e.ID + i) = (i : ℤ))
    (I1 : e.EO + numR < c.RB) (I2 : c.LO + e.nRJ < c.RB) (I3 : c.POOL + numJ ≤ c.RB)
    (L1 : c.RB + c.nE ≤ c.QRA) (L2 : c.QRA + e.nEP ≤ c.QPA) (L3 : c.QPA + e.nEP ≤ c.SQ)
    (L4 : c.SQ + e.nEP ≤ c.CNTQ) (L5 : c.CNTQ + (c.nOut + 1) ≤ c.DV)
    (L6 : c.DV + e.nRJ ≤ c.DJ) (L7 : c.DJ + e.nRJ ≤ c.SD) (L8 : c.SD + e.nRJ ≤ c.CNTD)
    (L9 : c.CNTD + (c.nOut + 2) ≤ e.ID) (L10 : e.ID + e.nID ≤ e.OB)
    (L11 : e.OB + e.nRP ≤ e.KQ) (L12 : e.KQ + e.nEP ≤ e.KD) (L13 : e.KD + e.nRJ ≤ lim.space)
    (r : ℤ) :
    Ends lim P d (sr2lbPrepQ iRB iDM iKQ iKD iCS)
      ⟨Function.update (frame (sr2lbCoreArgs c e)) 99 r, μ⟩
      (sr2lbPrepQTime numR c.nE e.nEP e.nRJ c.nOut) fun σ =>
      (∃ r', σ.loc = Function.update (frame (sr2lbCoreArgs c e)) 99 r') ∧
      (∀ p < csr.eOff numR, σ.mem (c.RB + p) = (sr2lbRowOf csr p : ℤ)) ∧
      (∀ x < csr.eOff numR * nP, σ.mem (c.QRA + x) = ((x / nP : ℕ) : ℤ) ∧
        σ.mem (c.QPA + x) = ((x % nP : ℕ) : ℤ)) ∧
      (∀ x < csr.eOff numR * nP,
        σ.mem (c.SQ + sortPos (sr2lbKq csr F nP) (csr.eOff numR * nP) x) = (x : ℤ)) ∧
      (∀ t ≤ F.nOut, σ.mem (c.CNTQ + t) =
        (cntLt (sr2lbKq csr F nP) t (csr.eOff numR * nP) : ℤ)) ∧
      (∀ y < numR * numJ, σ.mem (c.DV + y) = ((y / numJ : ℕ) : ℤ) ∧
        σ.mem (c.DJ + y) = ((y % numJ : ℕ) : ℤ)) ∧
      (∀ y < numR * numJ,
        σ.mem (c.SD + sortPos (sr2lbKd csr F π) (numR * numJ) y) = (y : ℤ)) ∧
      (∀ t ≤ F.nOut + 1, σ.mem (c.CNTD + t) =
        (cntLt (sr2lbKd csr F π) t (numR * numJ) : ℤ)) ∧
      (∀ x < csr.eOff numR * nP, sr2lbKq csr F nP x < F.nOut) ∧
      (∀ a, (a < c.RB ∨ (c.CNTD + (c.nOut + 2) ≤ a ∧ a < e.KQ) ∨ e.KD + e.nRJ ≤ a) →
        σ.mem a = μ a) := by
  have hEP' : e.nEP = csr.eOff numR * nP := by rw [eEP, eE]
  -- the query keys
  have hq : ∀ x < e.nEP, x / nP < csr.eOff numR ∧ x % nP < nP ∧ 0 < nP ∧
      sr2lbRowOf csr (x / nP) < numR ∧ x / e.nP1 = x / nP ∧ x % e.nP1 = x % nP := by
    intro x hx
    rw [hEP'] at hx
    have h3 := sr2lb_pos_right hx
    have h1 := sr2lb_div_lt hx
    exact ⟨h1, sr2lb_mod_lt hx, h3, (sr2lbRowOf_spec csr h1).1, by rw [eP1 h3], by rw [eP1 h3]⟩
  have hqcell : ∀ x < e.nEP, sr2lbRowOf csr (x / nP) * nP + x % nP < e.nRP := by
    intro x hx
    obtain ⟨-, h2, -, h4, -⟩ := hq x hx
    rw [eRP]; exact sr2ma_cell_lt h4 h2
  have hqval : ∀ x < e.nEP, μ (e.OB + (sr2lbRowOf csr (x / nP) * nP + x % nP)) =
      (sr2lbKq csr F nP x : ℤ) := by
    intro x hx
    obtain ⟨-, h2, -, -, -⟩ := hq x hx
    rw [hOB _ (hqcell x hx), (sr2lbq_dm h2).1, (sr2lbq_dm h2).2]; rfl
  have hkqlt : ∀ x < e.nEP, sr2lbKq csr F nP x < F.nOut := by
    intro x hx
    obtain ⟨-, h2, -, h4, -⟩ := hq x hx
    exact sr2lbBinN_div_lt F hNB h4 (lt_of_lt_of_le h2 hPv)
  -- the donor keys
  have hdn : ∀ y < e.nRJ, y / numJ < numR ∧ y % numJ < numJ ∧
      sr2lbPiN π (y % numJ) < nP ∧ y / e.nJ1 = y / numJ ∧ y % e.nJ1 = y % numJ := by
    intro y hy
    rw [eRJ] at hy
    have h3 := sr2lb_pos_right hy
    have h2 := sr2lb_mod_lt hy
    refine ⟨sr2lb_div_lt hy, h2, ?_, by rw [eJ1 h3], by rw [eJ1 h3]⟩
    simp only [sr2lbPiN, dif_pos h2]; exact Fin.isLt _
  have hdcell : ∀ y < e.nRJ, y / numJ * nP + sr2lbPiN π (y % numJ) < e.nRP := by
    intro y hy
    obtain ⟨h1, -, h3, -⟩ := hdn y hy
    rw [eRP]; exact sr2ma_cell_lt h1 h3
  have hkd : ∀ y < e.nRJ, (if csr.lOff y < csr.lOff (y + 1) then
      μ (e.OB + y / numJ * nP + sr2lbPiN π (y % numJ)) else (c.nOut : ℤ)) =
      (sr2lbKd csr F π y : ℤ) := by
    intro y hy
    obtain ⟨-, -, h3, -⟩ := hdn y hy
    simp only [sr2lbKd]
    split_ifs
    · rw [add_assoc, hOB _ (hdcell y hy), (sr2lbq_dm h3).1, (sr2lbq_dm h3).2]
    · rw [eOut]
  have hkdlt : ∀ y < e.nRJ, sr2lbKd csr F π y < F.nOut + 1 := by
    intro y hy
    obtain ⟨h1, -, h3, -⟩ := hdn y hy
    simp only [sr2lbKd]
    split_ifs
    · have := sr2lbBinN_div_lt F hNB h1 (lt_of_lt_of_le h3 hPv); omega
    · omega
  have hsp0 : (0 : ℤ) ≤ lim.space := Int.natCast_nonneg _
  unfold sr2lbPrepQ sr2lbPrepQTime
  -- 1: RB
  refine sr2lbx_callThen' (sr2lb_ofBody hRB (sr2lbReadBlk_ends (lim := lim) (P := P)
    (d := d + 1) (μ := μ) (numR := c.numR) (EO := e.EO) (RB := c.RB) csr.eOff hsw hw1
    csr.heOff_zero (by rw [eR]; exact csr.heOff_mono) (by rw [eR]; exact hEO)
    (by rw [eR]; omega) (by rw [eR, ← eE]; omega) (Or.inl (by rw [eR]; omega)))) rfl
    (by decide) (fun r1 μ1 h1 => ?_) hd
    (by rw [eR, ← eE]; simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨σ1, ⟨G1, K1⟩, hm1⟩ := h1
  rw [hm1, eR] at G1 K1
  rw [← eE] at K1
  have G1' : ∀ p < csr.eOff numR, μ1 (c.RB + p) = (sr2lbRowOf csr p : ℤ) := by
    intro p hp
    obtain ⟨s1, s2, s3⟩ := sr2lbRowOf_spec csr hp
    exact G1 _ s1 p s2 s3
  -- 2: QRA, QPA
  refine sr2lbx_callThen' (sr2lb_ofBody hDM (srDivModTab_ends (lim := lim) (Prog := P)
    (dp := d + 1) (n := e.nEP) (d := e.nP1) (QUOT := c.QRA) (REM := c.QPA) (μ := μ1) hP1
    hsw wP1 (by omega) (by omega) (Or.inl (by omega)))) rfl (by decide)
    (fun r2 μ2 h2 => ?_) hd (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨σ2, ⟨-, G2, K2⟩, hm2⟩ := h2
  rw [hm2] at G2 K2
  have K2' : ∀ a, (a < c.QRA ∨ c.QPA + e.nEP ≤ a) → μ2 a = μ1 a := fun a ha =>
    K2 a (by omega) (by omega)
  have K12 : ∀ a, (a < c.RB ∨ c.QPA + e.nEP ≤ a) → μ2 a = μ a := fun a ha => by
    rw [K2' a (by omega), K1 a (by omega)]
  -- 3: KQ
  refine sr2lbx_callThen' (sr2lb_ofBody hKQ (sr2lbKeyQ_ends (lim := lim) (P := P) (d := d + 1)
    (μ := μ2) (n := e.nEP) (KQ := e.KQ) (PQ := e.OB) (RB := c.RB) (QD := c.QRA) (QR := c.QPA)
    (nP := c.nP) (fun x => x / nP) (fun x => x % nP) (sr2lbRowOf csr) hsw (by omega)
    (fun x hx => by
      obtain ⟨y1, -, -, -, y5, y6⟩ := hq x hx
      refine ⟨by rw [(G2 x hx).1, y5], by rw [(G2 x hx).2, y6], ?_⟩
      rw [K2' _ (by left; omega)]; exact G1' _ y1)
    (fun x hx => by
      have := hqcell x hx; obtain ⟨y1, -⟩ := hq x hx
      rw [eP]; refine ⟨by omega, by omega, by omega, by omega⟩)
    (by omega) (fun x hx c' hc' => by
      have := hqcell x hx; obtain ⟨y1, -⟩ := hq x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc'
      rw [eP] at hc'
      rcases hc' with h | h | h | h <;> subst h <;> omega))) rfl (by decide)
    (fun r3 μ3 h3 => ?_) hd (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨σ3, ⟨G3, K3⟩, hm3⟩ := h3
  rw [hm3] at G3 K3
  have G3' : ∀ x < e.nEP, μ3 (e.KQ + x) = (sr2lbKq csr F nP x : ℤ) := by
    intro x hx
    rw [G3 x hx, eP, K12 _ (by have := hqcell x hx; omega), ← hqval x hx, add_assoc]
  -- 4: SQ, CNTQ
  refine sr2lbx_callThen' (countSort_meets (d := d + 1)
    (A := ⟨e.nEP, e.ID, c.SQ, e.KQ, e.one, 0, c.nOut, c.CNTQ⟩) (it := fun i => i)
    (kf := sr2lbKq csr F nP) hCS ⟨hsw, by show e.ID + e.nEP ≤ lim.space; omega,
      by show c.SQ + e.nEP ≤ lim.space; omega, by show c.CNTQ + (c.nOut + 1) ≤ lim.space; omega,
      fun i (hi : i < e.nEP) => by
        show μ3 (e.ID + i) = (i : ℤ)
        rw [K3 _ (by omega), K12 _ (by omega)]; exact hID i (by omega),
      fun i (hi : i < e.nEP) => by show e.KQ + i * e.one + 0 < lim.space; rw [eOne]; omega,
      fun i (hi : i < e.nEP) => by show μ3 (e.KQ + i * e.one + 0) = _; rw [eOne, mul_one, add_zero]; exact G3' i hi,
      fun i (hi : i < e.nEP) => by show _ < c.nOut; rw [eOut]; exact hkqlt i hi,
      by show e.ID + e.nEP ≤ c.SQ ∨ c.SQ + e.nEP ≤ e.ID; omega,
      by show e.ID + e.nEP ≤ c.CNTQ ∨ c.CNTQ + (c.nOut + 1) ≤ e.ID; omega,
      by show c.SQ + e.nEP ≤ c.CNTQ ∨ c.CNTQ + (c.nOut + 1) ≤ c.SQ; omega,
      fun i (hi : i < e.nEP) => by
        show e.KQ + i * e.one + 0 < c.SQ ∨ c.SQ + e.nEP ≤ e.KQ + i * e.one + 0; rw [eOne]; omega,
      fun i (hi : i < e.nEP) => by
        show e.KQ + i * e.one + 0 < c.CNTQ ∨ c.CNTQ + (c.nOut + 1) ≤ e.KQ + i * e.one + 0
        rw [eOne]; omega⟩) rfl (by decide)
    (fun r4 μ4 h4 => ?_) hd (le_of_eq rfl)
  have K4 : ∀ a, (a < c.SQ ∨ c.CNTQ + (c.nOut + 1) ≤ a) → μ4 a = μ3 a := fun a ha =>
    h4.same a ⟨by show a < c.SQ ∨ c.SQ + e.nEP ≤ a; omega,
      by show a < c.CNTQ ∨ c.CNTQ + (c.nOut + 1) ≤ a; omega⟩
  have G4 := h4.placed
  have G4' := h4.starts
  dsimp only at G4 G4'
  -- 5: DV, DJ
  refine sr2lbx_callThen' (sr2lb_ofBody hDM (srDivModTab_ends (lim := lim) (Prog := P)
    (dp := d + 1) (n := e.nRJ) (d := e.nJ1) (QUOT := c.DV) (REM := c.DJ) (μ := μ4) hJ1
    hsw wJ1 (by omega) (by omega) (Or.inl (by omega)))) rfl (by decide)
    (fun r5 μ5 h5 => ?_) hd (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨σ5, ⟨-, G5, K5⟩, hm5⟩ := h5
  rw [hm5] at G5 K5
  have K5' : ∀ a, (a < c.DV ∨ c.DJ + e.nRJ ≤ a) → μ5 a = μ4 a := fun a ha =>
    K5 a (by omega) (by omega)
  have K15 : ∀ a, (a < c.RB ∨ (c.DJ + e.nRJ ≤ a ∧ a < e.KQ) ∨ e.KQ + e.nEP ≤ a) →
      μ5 a = μ a := fun a ha => by
    rw [K5' a (by omega), K4 a (by omega), K3 a (by omega), K12 a (by omega)]
  -- 6: KD
  refine sr2lbx_callThen' (sr2lb_ofBody hKD (sr2lbKeyD_ends (lim := lim) (P := P) (d := d + 1)
    (μ := μ5) (n := e.nRJ) (KD := e.KD) (LO := c.LO) (PQ := e.OB) (DD := c.DV) (DM := c.DJ)
    (POOL := c.POOL) (nP := c.nP) (nOut := c.nOut) csr.lOff (fun y => y / numJ)
    (fun y => y % numJ) (sr2lbPiN π) hsw (by omega)
    (fun y hy => by
      obtain ⟨y1, y2, -, y4, y5⟩ := hdn y hy
      refine ⟨by rw [K15 _ (by omega)]; exact hLO y (by omega),
        by rw [K15 _ (by omega)]; exact hLO (y + 1) (by omega),
        by rw [(G5 y hy).1, y4], by rw [(G5 y hy).2, y5], ?_⟩
      rw [K15 _ (by left; omega), hPL ⟨y % numJ, y2⟩]
      simp only [sr2lbPiN, dif_pos y2])
    (fun y hy => by
      have := hdcell y hy; obtain ⟨-, y2, -⟩ := hdn y hy
      rw [eP]; refine ⟨by omega, by omega, by omega, by omega, by omega⟩)
    (by omega) (fun y hy c' hc' => by
      have := hdcell y hy; obtain ⟨-, y2, -⟩ := hdn y hy
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc'
      rw [eP] at hc'
      rcases hc' with h | h | h | h | h | h <;> subst h <;> omega))) rfl (by decide)
    (fun r6 μ6 h6 => ?_) hd (by simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨σ6, ⟨G6, K6⟩, hm6⟩ := h6
  rw [hm6] at G6 K6
  have G6' : ∀ y < e.nRJ, μ6 (e.KD + y) = (sr2lbKd csr F π y : ℤ) := by
    intro y hy
    rw [G6 y hy, eP, K15 _ (by have := hdcell y hy; omega)]
    exact hkd y hy
  -- 7: SD, CNTD
  refine sr2lbx_call (countSort_meets (d := d + 1)
    (A := ⟨e.nRJ, e.ID, c.SD, e.KD, e.one, 0, e.nOut1, c.CNTD⟩) (it := fun i => i)
    (kf := sr2lbKd csr F π) hCS ⟨hsw, by show e.ID + e.nRJ ≤ lim.space; omega,
      by show c.SD + e.nRJ ≤ lim.space; omega,
      by show c.CNTD + (e.nOut1 + 1) ≤ lim.space; rw [eOut1]; omega,
      fun i (hi : i < e.nRJ) => by
        show μ6 (e.ID + i) = (i : ℤ)
        rw [K6 _ (by omega), K15 _ (by omega)]; exact hID i (by omega),
      fun i (hi : i < e.nRJ) => by show e.KD + i * e.one + 0 < lim.space; rw [eOne]; omega,
      fun i (hi : i < e.nRJ) => by show μ6 (e.KD + i * e.one + 0) = _; rw [eOne, mul_one, add_zero]; exact G6' i hi,
      fun i (hi : i < e.nRJ) => by show _ < e.nOut1; rw [eOut1, eOut]; exact hkdlt i hi,
      by show e.ID + e.nRJ ≤ c.SD ∨ c.SD + e.nRJ ≤ e.ID; omega,
      by show e.ID + e.nRJ ≤ c.CNTD ∨ c.CNTD + (e.nOut1 + 1) ≤ e.ID; rw [eOut1]; omega,
      by show c.SD + e.nRJ ≤ c.CNTD ∨ c.CNTD + (e.nOut1 + 1) ≤ c.SD; rw [eOut1]; omega,
      fun i (hi : i < e.nRJ) => by
        show e.KD + i * e.one + 0 < c.SD ∨ c.SD + e.nRJ ≤ e.KD + i * e.one + 0; rw [eOne]; omega,
      fun i (hi : i < e.nRJ) => by
        show e.KD + i * e.one + 0 < c.CNTD ∨ c.CNTD + (e.nOut1 + 1) ≤ e.KD + i * e.one + 0
        rw [eOne, eOut1]; omega⟩) rfl (by decide)
    (fun r7 μ7 h7 => ?_) hd
    (by show 8 + 2 + countSortTime e.nRJ e.nOut1 ≤ _; rw [eOut1] <;> simp only [countSortTime] <;> omega)
  have K7 : ∀ a, (a < c.SD ∨ c.CNTD + (c.nOut + 2) ≤ a) → μ7 a = μ6 a := fun a ha =>
    h7.same a ⟨by show a < c.SD ∨ c.SD + e.nRJ ≤ a; omega,
      by show a < c.CNTD ∨ c.CNTD + (e.nOut1 + 1) ≤ a; rw [eOut1]; omega⟩
  have G7 := h7.placed
  have G7' := h7.starts
  dsimp only at G7 G7'
  have K67 : ∀ a, (a < c.SD ∨ c.CNTD + (c.nOut + 2) ≤ a) → (a < e.KD ∨ e.KD + e.nRJ ≤ a) →
      μ7 a = μ5 a := fun a h1 h2 => by rw [K7 a h1, K6 a h2]
  dsimp only
  refine ⟨⟨r7, rfl⟩, fun p hp => ?_, fun x hx => ?_, fun x hx => ?_, fun t ht => ?_,
    fun y hy => ?_, fun y hy => ?_, fun t ht => ?_, fun x hx => ?_, fun a ha => ?_⟩
  · have : p < c.nE := by rw [eE]; exact hp
    rw [K67 _ (by omega) (by omega), K5' _ (by omega), K4 _ (by omega), K3 _ (by omega),
      K2' _ (by omega)]
    exact G1' p hp
  · rw [← hEP'] at hx
    obtain ⟨-, -, -, -, y5, y6⟩ := hq x hx
    rw [K67 _ (by omega) (by omega), K67 _ (by omega) (by omega), K5' _ (by omega),
      K5' _ (by omega), K4 _ (by omega), K4 _ (by omega), K3 _ (by omega), K3 _ (by omega),
      (G2 x hx).1, (G2 x hx).2, y5, y6]
    exact ⟨rfl, rfl⟩
  · rw [← hEP'] at hx
    have hs := sortPos_lt (sr2lbKq csr F nP) hx
    rw [← hEP', K67 _ (by omega) (by omega), K5' _ (by omega)]
    exact G4 x hx
  · rw [← hEP', K67 _ (by omega) (by omega), K5' _ (by omega)]
    exact G4' t (by rw [eOut]; exact ht)
  · rw [← eRJ] at hy
    obtain ⟨-, -, -, y4, y5⟩ := hdn y hy
    rw [K67 _ (by omega) (by omega), K67 _ (by omega) (by omega), (G5 y hy).1, (G5 y hy).2, y4,
      y5]
    exact ⟨rfl, rfl⟩
  · rw [← eRJ] at hy ⊢
    exact G7 y hy
  · rw [← eRJ]
    exact G7' t (by rw [eOut1, eOut]; exact ht)
  · rw [← hEP'] at hx; exact hkqlt x hx
  · rw [K67 a (by omega) (by omega), K5' a (by omega), K4 a (by omega), K3 a (by omega),
      K12 a (by omega)]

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
# Shared-rows 2.8532298, outer-bin loop: the core procedure (`ModSr2LayCoreRamBinsCoreRun`)

* `ModSr2LayCoreRamBinsStep`: `sr2lb_binStep_ends` (StepA ;; StepB, one bin).
* `ModSr2LayCoreRamBinsLoop`: `sr2lb_loop_meets` (bins `o < nOut`, invariant `Sr2lbInv`).
* `ModSr2LayCoreRamBinsRestr`: `sr2lbRestrF` (the frame restricted to the real pools, width
  `nP`), `sr2lbRestrF_ok`, `sr2lbRestrF_for` (same `sr2lcFor` at the real pools),
  `Sr2lbFTabs`, `sr2lbFL_get` (read the stored frame header and tables from `Sr2lcFrameLoc`).
* `ModSr2LayCoreRamBinsCore`: prep frame `sr2lbCoreArgs c e = c.args 0 ++ Sr2lbEx` (locals
  60..88, call results to 99), `fx_*` simp lemmas, `sr2lbx_call(Then)`, keys `sr2lbRowOf`,
  `sr2lbKq`, `sr2lbKd`, `sr2lb_keys` (gives `Sr2lbKeys` for the restricted frame).
* `ModSr2LayCoreRamBinsPrepP`: `sr2lb_prepP_ends` (ID, splits, OB, PB, PP, ROW, MID, PHI).
* `ModSr2LayCoreRamBinsPrepQ`: `sr2lb_prepQ_ends` (RB, QRA/QPA, KQ, countSort SQ/CNTQ, DV/DJ,
  KD, countSort SD/CNTD).

Remaining, in order (task step 4):
1.
   **Early exit
   if `nOut = 0`**: this is sound, because `FrameOK.nBin` gives `nBin ≤ nOut·ACU^t = 0`, so
   `numR = 0` or `nPv = 0`, hence `eOff numR · nP = 0`.
   Then select
   dims by `ie` (an ite chain over the menu, as in `sr2lchTab`/HistRun), compute powers by a
   loop (skip when base = 1, since `t` alone is not in the budget), set `Bd = max 1 (numR·numJ)`,
   `nP1 = max 1 nP`, `nJ1 = max 1 numJ`, and zero `EI/ED/LV/TT` when empty (`Sr2lbCtxOK.hEI…`).
   Lay out `Sr2lbLay` + X1..X12 above `BASE` (scratch from `QREAD`), and call the core with
   `sr2lbCoreArgs c e`.
2.
3. Time: `sr2lbCoreTime ≤ C·(work + nOut·incSize + nOut·2^{ent.2·t·(price+ε)}(2·2^w+1)^{1+ε})`.
   `sr2lcWork` is on the BOX frame, so it already contains `numR(numJ+nPv)`. Use
   Σ_o nQ_o = nEP (`sr2lbSeg_len_sum`), Σ nD_o ≤ numR·numJ, sumL_o ≤ nD_o·2^w,
   `nBin ≤ nOut·ACU^t`, and `lenPhi`, `nMid`, `nRow`, `ACU^t ≤ incSize`.
4. Need: `PolyNeedN` with the `Sr2lchPoly` combinators (HistNeed): sum over menu × `t ≤
   K0(log2 N + 1)` of `need_IP(pars)` plus the layout cells.

Pitfalls: pass `(d := d)` to the fragment theorems (otherwise omega side goals unify `d` with
`d + 4`); for countSort's literal `Args`, annotate binders `fun i (hi : i < n)` and `show` the
Apart/Outside goals explicitly; `dsimp only` before using `{loc, mem}.mem` posts; generalize
`x / nP` before omega; `rfl` closes `ks.map (frame A) = vals`.

`sr2lb_core_ends`: the point tables (`sr2lbPrepP`), the sorted query and donor tables
(`sr2lbPrepQ`) and the bin loop (`sr2lb_loop_meets`), run on the frame restricted to the real
pools (`sr2lbRestrF`, so the point tables have width `nP`, not the box width `nPv`).
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

/-- The core body. -/
def sr2lbCoreBody (iDM iKQ iG iCp iRB iKD iCS iLoop : ℕ) : Stmt :=
  sr2lbPrepP iDM iKQ iG iCp ;; (sr2lbPrepQ iRB iDM iKQ iKD iCS ;; sr2lbC iLoop (List.range 60))

lemma sr2lbCore_loopArgs (c : Sr2lbCtx) (e : Sr2lbEx) :
    (List.range 60).map (frame (sr2lbCoreArgs c e)) = c.args 0 := rfl

/-- The time of the core body. -/
noncomputable def sr2lbCoreTime {numR numI numJ w nP nPv : ℕ} (hPv : nP ≤ nPv)
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nPv) (c : Sr2lbCtx) (e : Sr2lbEx)
    (tIP : ℕ) : ℕ :=
  sr2lbPrepPTime e.nID e.nRP e.nBin e.nRJ c.lenPhi +
    (sr2lbPrepQTime numR c.nE e.nEP e.nRJ c.nOut +
      (62 + sr2lbLoopTime inst (sr2lbRestrF hPv F) (csr.eOff numR * nP) (sr2lbKq csr F nP)
        (sr2lbKd csr F π) tIP))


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
# Shared-rows 2.8532298, outer-bin loop: main-body fragments (`ModSr2LayCoreRamBinsMainA`)

Pieces of the body of `sr2lcmD_bins`:
* `sr2lbmPow p b`: `p := b^t` (`t` in local `46`, counter `112`; no loop when `b = 1`);
* `sr2lbmBlk D`: the dimensions of a menu entry (locals `40..45`, `53`) and their `t`-th powers
  (locals `47..52`);
* `sr2lbmChain menu n`: select the entry by the index in local `110` (an `ite` chain);
* `sr2lbm_iteSetThen`: `if c then x := e₁ else x := e₂`, both giving the same value;
* `sr2lbmPre p r`: prefix sums `dst := prev + src` along a list.
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

theorem sr2lbmGvEq {lim : Limits} {σ : State} {e : Expr} {a b : ℤ}
    (h : SrGives lim σ e a) (hab : a = b) : SrGives lim σ e b := hab ▸ h

/-! ## Powers -/

/-- `p := b^t` (`t` in local `46`, counter `112`). -/
def sr2lbmPow (p b : ℕ) : Stmt :=
  if b = 1 then (.set p (k 1) ;; .set 112 (v 46))
  else (.set p (k 1) ;; Stmt.for 112 (v 46) (.set p (v p *' k b)))

def sr2lbmPowT (b t : ℕ) : ℕ := if b = 1 then 5 else 13 * t + 10

/-- Two updates: the power and the counter. -/
def sr2lbmU2 (f : ℕ → ℤ) (p x t : ℕ) : ℕ → ℤ :=
  Function.update (Function.update f p (x : ℤ)) 112 (t : ℤ)

theorem sr2lbm_pow_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ} {p b t : ℕ}
    (hp1 : p ≠ 112) (hp2 : p ≠ 46) (h46 : loc 46 = t) (hb : 1 ≤ b)
    (hw : ((b ^ t : ℕ) : ℤ) ≤ lim.word) (hwt : (t : ℤ) ≤ lim.word) (hwb : (b : ℤ) ≤ lim.word) :
    Ends lim P d (sr2lbmPow p b) ⟨loc, μ⟩ (sr2lbmPowT b t) fun σ =>
      σ.loc = sr2lbmU2 loc p (b ^ t) t ∧ σ.mem = μ := by
  have hw1 : (1 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.one_le_pow _ _ hb) hw
  unfold sr2lbmPow sr2lbmPowT sr2lbmU2
  split_ifs with h1
  · subst h1
    refine sr_setThen 1 (sr_set (t : ℤ) ⟨?_, rfl⟩
      (sr_gv_var (by rw [Function.update_of_ne (by omega)]; exact h46)) (by simp))
      (sr_gv_const (c := 1) hw1) (by simp)
    simp
  · refine sr_setThen 1 ?_ (sr_gv_const (c := 1) hw1) (by simp)
    refine Ends.for (fun j σ => σ.loc = Function.update (Function.update loc p ((b ^ j : ℕ) : ℤ))
      112 (j : ℤ) ∧ σ.mem = μ) t 4 ⟨by simp, rfl⟩ ?_ ?_ ?_ hwt (by simp; omega)
    · rintro j ⟨l, m⟩ hj hc ⟨hl, hm⟩
      dsimp only at hl hm hc ⊢
      subst hl hm
      have hbj : b ^ (j + 1) ≤ b ^ t := Nat.pow_le_pow_right hb hj
      refine sr_set ((b ^ (j + 1) : ℕ) : ℤ) ⟨?_, ?_⟩
        (sr2lbmGvEq (sr_gv_mulN (a := b ^ j) (b := b)
          (sr_gv_var (by rw [Function.update_of_ne hp1, Function.update_self]))
          (sr_gv_const hwb) (by rw [← pow_succ]; exact le_trans (by exact_mod_cast hbj) hw))
          (by rw [pow_succ])) (by simp)
      · simp [Function.update_apply, Ne.symm hp1]
      · refine ⟨?_, rfl⟩
        dsimp only
        funext y
        simp only [Function.update_apply]
        split_ifs <;> first | rfl | (push_cast; ring) | omega
    · rintro ⟨l, m⟩ hc ⟨hl, hm⟩
      exact ⟨hl, hm⟩
    · rintro j ⟨l, m⟩ - - ⟨hl, -⟩
      dsimp only at hl ⊢
      refine ⟨trivial, ?_⟩
      simp only [Expr.val, hl, Function.update_apply]
      simp [show (46 : ℕ) ≠ 112 by omega, Ne.symm hp2, h46]

/-! ## One menu entry -/

/-- The dimensions of entry `D` and their `t`-th powers. -/
def sr2lbmBlk (D : ShareDims) : Stmt :=
  .set 40 (k D.BC) ;; .set 41 (k D.AB) ;; .set 42 (k D.AC) ;; .set 43 (k D.ACU) ;;
  .set 44 (k D.ABU) ;; .set 45 (k D.CU) ;; .set 53 (k (D.ACU * D.ABU * D.CU)) ;;
  sr2lbmPow 47 D.BC ;; sr2lbmPow 48 D.AB ;; sr2lbmPow 49 D.AC ;; sr2lbmPow 50 D.ACU ;;
  sr2lbmPow 51 D.ABU ;; sr2lbmPow 52 D.CU

def sr2lbmBlkT (D : ShareDims) (t : ℕ) : ℕ :=
  14 + sr2lbmPowT D.BC t + sr2lbmPowT D.AB t + sr2lbmPowT D.AC t + sr2lbmPowT D.ACU t +
    sr2lbmPowT D.ABU t + sr2lbmPowT D.CU t

/-- The locals after `sr2lbmBlk D`. -/
def sr2lbmBlkLoc (loc : ℕ → ℤ) (D : ShareDims) (t : ℕ) : ℕ → ℤ :=
  sr2lbmU2 (sr2lbmU2 (sr2lbmU2 (sr2lbmU2 (sr2lbmU2 (sr2lbmU2
    (Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update loc 40 (D.BC : ℤ)) 41 (D.AB : ℤ)) 42 (D.AC : ℤ)) 43
      (D.ACU : ℤ)) 44 (D.ABU : ℤ)) 45 (D.CU : ℤ)) 53 ((D.ACU * D.ABU * D.CU : ℕ) : ℤ))
    47 (D.BC ^ t) t) 48 (D.AB ^ t) t) 49 (D.AC ^ t) t) 50 (D.ACU ^ t) t) 51 (D.ABU ^ t) t)
    52 (D.CU ^ t) t

/-- What the block needs of the limits. -/
structure Sr2lbmDimOK (lim : Limits) (D : ShareDims) (t : ℕ) : Prop where
  pos : 1 ≤ D.BC ∧ 1 ≤ D.AB ∧ 1 ≤ D.AC ∧ 1 ≤ D.ACU ∧ 1 ≤ D.ABU ∧ 1 ≤ D.CU
  wd : (D.BC : ℤ) ≤ lim.word ∧ (D.AB : ℤ) ≤ lim.word ∧ (D.AC : ℤ) ≤ lim.word ∧
    (D.ACU : ℤ) ≤ lim.word ∧ (D.ABU : ℤ) ≤ lim.word ∧ (D.CU : ℤ) ≤ lim.word ∧
    ((D.ACU * D.ABU * D.CU : ℕ) : ℤ) ≤ lim.word
  wp : ((D.BC ^ t : ℕ) : ℤ) ≤ lim.word ∧ ((D.AB ^ t : ℕ) : ℤ) ≤ lim.word ∧
    ((D.AC ^ t : ℕ) : ℤ) ≤ lim.word ∧ ((D.ACU ^ t : ℕ) : ℤ) ≤ lim.word ∧
    ((D.ABU ^ t : ℕ) : ℤ) ≤ lim.word ∧ ((D.CU ^ t : ℕ) : ℤ) ≤ lim.word
  wt : (t : ℤ) ≤ lim.word

theorem sr2lbm_blk_ends {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ} {D : ShareDims}
    {t : ℕ} (h46 : loc 46 = t) (hD : Sr2lbmDimOK lim D t) :
    Ends lim P d (sr2lbmBlk D) ⟨loc, μ⟩ (sr2lbmBlkT D t) fun σ =>
      σ.loc = sr2lbmBlkLoc loc D t ∧ σ.mem = μ := by
  obtain ⟨⟨p1, p2, p3, p4, p5, p6⟩, ⟨w1, w2, w3, w4, w5, w6, w7⟩, ⟨q1, q2, q3, q4, q5, q6⟩, wt⟩ := hD
  unfold sr2lbmBlk sr2lbmBlkT sr2lbmBlkLoc
  refine sr_setThen _ ?_ (sr_gv_const w1) (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr_gv_const w2) (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr_gv_const w3) (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr_gv_const w4) (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr_gv_const w5) (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr_gv_const w6) (by simp only [Expr.cost]; omega)
  refine sr_setThen _ ?_ (sr_gv_const w7) (by simp only [Expr.cost]; omega)
  have e46 : ∀ (f : ℕ → ℤ) (p x : ℕ), p ≠ 46 → f 46 = t → sr2lbmU2 f p x t 46 = t :=
    fun f p x hp hf => by
      simp only [sr2lbmU2, Function.update_apply]; simp [Ne.symm hp, hf]
  have h46' : Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update loc 40 (D.BC : ℤ)) 41 (D.AB : ℤ)) 42
      (D.AC : ℤ)) 43 (D.ACU : ℤ)) 44 (D.ABU : ℤ)) 45 (D.CU : ℤ)) 53
      ((D.ACU * D.ABU * D.CU : ℕ) : ℤ) 46 = t := by
    simp [Function.update_apply, h46]
  refine sr_next _ (sr2lbm_pow_ends (p := 47) (by omega) (by omega) h46' p1 q1 wt w1) (by simp only [Expr.cost]; omega) ?_
  rintro ⟨l1, m1⟩ ⟨hl1, hm1⟩; dsimp only at hl1 hm1; subst hl1 hm1
  refine sr_next _ (sr2lbm_pow_ends (p := 48) (by omega) (by omega)
    (e46 _ _ _ (by omega) h46') p2 q2 wt w2) (by simp only [Expr.cost]; omega) ?_
  rintro ⟨l1, m1⟩ ⟨hl1, hm1⟩; dsimp only at hl1 hm1; subst hl1 hm1
  refine sr_next _ (sr2lbm_pow_ends (p := 49) (by omega) (by omega)
    (e46 _ _ _ (by omega) (e46 _ _ _ (by omega) h46')) p3 q3 wt w3) (by simp only [Expr.cost]; omega) ?_
  rintro ⟨l1, m1⟩ ⟨hl1, hm1⟩; dsimp only at hl1 hm1; subst hl1 hm1
  refine sr_next _ (sr2lbm_pow_ends (p := 50) (by omega) (by omega)
    (e46 _ _ _ (by omega) (e46 _ _ _ (by omega) (e46 _ _ _ (by omega) h46'))) p4 q4 wt w4)
    (by simp only [Expr.cost]; omega) ?_
  rintro ⟨l1, m1⟩ ⟨hl1, hm1⟩; dsimp only at hl1 hm1; subst hl1 hm1
  refine sr_next _ (sr2lbm_pow_ends (p := 51) (by omega) (by omega)
    (e46 _ _ _ (by omega) (e46 _ _ _ (by omega) (e46 _ _ _ (by omega)
      (e46 _ _ _ (by omega) h46')))) p5 q5 wt w5) (by simp only [Expr.cost]; omega) ?_
  rintro ⟨l1, m1⟩ ⟨hl1, hm1⟩; dsimp only at hl1 hm1; subst hl1 hm1
  refine (sr2lbm_pow_ends (p := 52) (by omega) (by omega)
    (e46 _ _ _ (by omega) (e46 _ _ _ (by omega) (e46 _ _ _ (by omega)
      (e46 _ _ _ (by omega) (e46 _ _ _ (by omega) h46'))))) p6 q6 wt w6).mono (by simp only [Expr.cost]; omega) ?_
  rintro ⟨l1, m1⟩ ⟨hl1, hm1⟩
  exact ⟨hl1, hm1⟩

/-! ## The menu chain -/

/-- If local `110` is `n + m`, run the block of entry `m`. -/
def sr2lbmChain : List (List IncFactor × ℕ) → ℕ → Stmt
  | [], _ => .skip
  | s :: ss, n => .ite (v 110 =' k n) (sr2lbmBlk (incMixDims s.1 s.2)) (sr2lbmChain ss (n + 1))

theorem sr2lbm_chain_ends {lim : Limits} {P : Program} {d t : ℕ} :
    ∀ (ss : List (List IncFactor × ℕ)) (n m : ℕ) (hm : m < ss.length) (loc μ : ℕ → ℤ),
      loc 110 = ((n + m : ℕ) : ℤ) → loc 46 = t →
      Sr2lbmDimOK lim (incMixDims (ss[m]).1 (ss[m]).2) t →
      (∀ c ≤ n + m, (c : ℤ) ≤ lim.word) →
      Ends lim P d (sr2lbmChain ss n) ⟨loc, μ⟩
        (5 * ss.length + 5 + sr2lbmBlkT (incMixDims (ss[m]).1 (ss[m]).2) t) fun σ =>
          σ.loc = sr2lbmBlkLoc loc (incMixDims (ss[m]).1 (ss[m]).2) t ∧ σ.mem = μ
  | [], _, _, hm, _, _, _, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | s :: ss, n, m, hm, loc, μ, h110, h46, hD, hc => by
    refine Ends.ite (5 * ss.length + 5 + sr2lbmBlkT (incMixDims (s :: ss)[m].1 (s :: ss)[m].2) t)
      ⟨trivial, (sr_gv_const (c := n) (hc n (by omega))).1⟩ ?_ ?_
      (by simp [Cond.cost, Expr.cost]; omega)
    · intro hh
      have hm0 : m = 0 := by
        have : ((n + m : ℕ) : ℤ) = n := by simpa [Cond.Holds, Expr.val, h110] using hh
        omega
      subst hm0
      exact (sr2lbm_blk_ends h46 hD).mono (by omega) fun σ h => h
    · intro hh
      have hm0 : m ≠ 0 := by
        rintro rfl; apply hh; simp [Cond.Holds, Expr.val, h110]
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have := sr2lbm_chain_ends (lim := lim) (P := P) (d := d) (t := t) ss (n + 1) m'
        (by simpa using hm) loc μ (by rw [h110]; push_cast; ring) h46 (by simpa using hD)
        (fun c hc' => hc c (by omega))
      exact this.mono (le_of_eq (by simp)) fun σ h => by simpa using h

/-! ## Conditional assignment -/

theorem sr2lbm_iteSetThen {lim : Limits} {P : Program} {d T x : ℕ} {c : Cond} {e1 e2 : Expr}
    {s : Stmt} {loc μ : ℕ → ℤ} {Q : State → Prop} (z : ℤ)
    (hc : c.Safe lim ⟨loc, μ⟩)
    (h1 : c.Holds ⟨loc, μ⟩ → SrGives lim ⟨loc, μ⟩ e1 z)
    (h2 : ¬ c.Holds ⟨loc, μ⟩ → SrGives lim ⟨loc, μ⟩ e2 z)
    (hs : Ends lim P d s ⟨Function.update loc x z, μ⟩ (T - (c.cost + 2 + e1.cost + e2.cost)) Q)
    (hT : c.cost + 2 + e1.cost + e2.cost ≤ T) :
    Ends lim P d (.ite c (.set x e1) (.set x e2) ;; s) ⟨loc, μ⟩ T Q := by
  refine Ends.next (c.cost + 2 + e1.cost + e2.cost) ?_ hT
  refine Ends.ite (e1.cost + e2.cost + 1) hc (fun hh => ?_) (fun hh => ?_) (by omega)
  · exact sr_set z hs (h1 hh) (by omega)
  · exact sr_set z hs (h2 hh) (by omega)

/-! ## Prefix sums -/

/-- `dst := prev + src` along the list, starting from local `p`. -/
def sr2lbmPre : ℕ → List (ℕ × ℕ) → Stmt
  | _, [] => .skip
  | p, e :: r => .set e.1 (v p +' v e.2) ;; sr2lbmPre e.1 r

/-- The locals after `sr2lbmPre` (start value `A`, source values `z`). -/
def sr2lbmPreLoc (z : ℕ → ℕ) : (ℕ → ℤ) → ℕ → List (ℕ × ℕ) → ℕ → ℤ
  | loc, _, [] => loc
  | loc, A, e :: r => sr2lbmPreLoc z (Function.update loc e.1 ((A + z e.2 : ℕ) : ℤ)) (A + z e.2) r

/-- The total of the prefix sums. -/
def sr2lbmPreTop (z : ℕ → ℕ) : ℕ → List (ℕ × ℕ) → ℕ
  | A, [] => A
  | A, e :: r => sr2lbmPreTop z (A + z e.2) r

theorem sr2lbm_pre_ends {lim : Limits} {P : Program} {d : ℕ} (z : ℕ → ℕ)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    ∀ (r : List (ℕ × ℕ)) (p : ℕ) (loc μ : ℕ → ℤ) (A : ℕ), loc p = A →
      (∀ e ∈ r, loc e.2 = z e.2) → (∀ e ∈ r, ∀ e' ∈ r, e.1 ≠ e'.2) →
      sr2lbmPreTop z A r ≤ lim.space →
      Ends lim P d (sr2lbmPre p r) ⟨loc, μ⟩ (4 * r.length) fun σ =>
        σ.loc = sr2lbmPreLoc z loc A r ∧ σ.mem = μ
  | [], p, loc, μ, A, _, _, _, _ => Ends.skip ⟨rfl, rfl⟩
  | e :: r, p, loc, μ, A, hp, hs, hd, htop => by
    have hmono : ∀ (r : List (ℕ × ℕ)) (A : ℕ), A ≤ sr2lbmPreTop z A r := by
      intro r; induction r with
      | nil => intro A; exact le_rfl
      | cons e r ih => intro A; exact le_trans (Nat.le_add_right _ _) (ih _)
    have h1 : A + z e.2 ≤ lim.space := le_trans (hmono r _) htop
    have h1w : ((A + z e.2 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h1) hsw
    refine sr_setThen ((A + z e.2 : ℕ) : ℤ) ?_
      (sr_gv_addN (sr_gv_var hp) (sr_gv_var (hs e (by simp))) h1w) (by simp)
    refine (sr2lbm_pre_ends z hsw r e.1 _ μ (A + z e.2) (by simp) (fun e' he' => ?_)
      (fun a ha b hb => hd a (by simp [ha]) b (by simp [hb])) htop).mono (by simp; omega)
      fun σ h => h
    rw [Function.update_of_ne (hd e (by simp) e' (by simp [he'])).symm]
    exact hs e' (by simp [he'])

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298, outer-bin loop: the values of the main body (`ModSr2LayCoreRamBinsMainV`)
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

/-- The numbers of the main body. -/
structure Sr2lbmV where
  N : ℕ
  numR : ℕ
  numI : ℕ
  numJ : ℕ
  Q : ℕ
  TT0 : ℕ
  EO : ℕ
  EI0 : ℕ
  ED0 : ℕ
  LO : ℕ
  LV0 : ℕ
  nP : ℕ
  POOL : ℕ
  SLOTS : ℕ
  BK : ℕ
  OUT : ℕ
  PH : ℕ
  BASE : ℕ
  nPv : ℕ
  ie : ℕ
  t : ℕ
  nBin : ℕ
  nRow : ℕ
  nMid : ℕ
  BIN : ℕ
  ROW : ℕ
  MID : ℕ
  PHI : ℕ
  PCL : ℕ
  nOut : ℕ
  nE : ℕ
  lE : ℕ
  D : ShareDims

namespace Sr2lbmV

variable (V : Sr2lbmV)

def args : List ℤ :=
  [(V.N : ℤ), (V.numR : ℤ), (V.numI : ℤ), (V.numJ : ℤ), (V.Q : ℤ), (V.TT0 : ℤ), (V.EO : ℤ),
    (V.EI0 : ℤ), (V.ED0 : ℤ), (V.LO : ℤ), (V.LV0 : ℤ), (V.nP : ℤ), (V.POOL : ℤ), (V.SLOTS : ℤ),
    (V.BK : ℤ), (V.OUT : ℤ), (V.PH : ℤ), (V.BASE : ℤ), (V.nPv : ℤ)]

/-! ### Sizes -/

def RPv : ℕ := V.numR * V.nPv
def nEP : ℕ := V.nE * V.nP
def nRJ : ℕ := V.numR * V.numJ
def nRP : ℕ := V.numR * V.nP
def nIJ : ℕ := V.numI * V.numJ
def lenPhi : ℕ := V.D.ACU * V.D.ABU * V.D.CU
def pBC : ℕ := V.D.BC ^ V.t
def pAB : ℕ := V.D.AB ^ V.t
def pAC : ℕ := V.D.AC ^ V.t
def pACU : ℕ := V.D.ACU ^ V.t
def pABU : ℕ := V.D.ABU ^ V.t
def pCU : ℕ := V.D.CU ^ V.t
def DN : ℕ := 2 * V.nRJ + 1
def sX : ℕ := V.pAB * V.pAC * V.pACU * V.pABU * (2 * V.Q)
def sY : ℕ := V.pBC * V.pAB * V.pABU * (2 * V.Q)
def sZ : ℕ := V.pBC * V.pAC * V.pACU * V.pCU * (4 * V.Q - 1)
def nID : ℕ := V.numR + V.nEP + V.nRJ
def TT : ℕ := if V.nIJ = 0 then 0 else V.TT0
def EI : ℕ := if V.nE = 0 then 0 else V.EI0
def ED : ℕ := if V.nE = 0 then 0 else V.ED0
def LV : ℕ := if V.lE = 0 then 0 else V.LV0
def Bd : ℕ := max 1 V.nRJ
def nJ1 : ℕ := max 1 V.numJ
def FMD : ℕ := if V.nRJ = 0 then 0 else V.MID

/-! ### Layout (prefix sums) -/

def PB : ℕ := V.BASE + 0
def PP : ℕ := V.PB + V.RPv
def RB : ℕ := V.PP + V.RPv
def QRA : ℕ := V.RB + V.nE
def QPA : ℕ := V.QRA + V.nEP
def SQ : ℕ := V.QPA + V.nEP
def CNTQ : ℕ := V.SQ + V.nEP
def DV : ℕ := V.CNTQ + (V.nOut + 1)
def DJ : ℕ := V.DV + V.nRJ
def SD : ℕ := V.DJ + V.nRJ
def CNTD : ℕ := V.SD + V.nRJ
def cROW : ℕ := V.CNTD + (V.nOut + 2)
def cMID : ℕ := V.cROW + V.RPv
def cPHI : ℕ := V.cMID + V.nRJ
def QREAD : ℕ := V.cPHI + V.lenPhi
def QPOOL : ℕ := V.QREAD + V.nEP
def DON : ℕ := V.QPOOL + V.nEP
def DEC : ℕ := V.DON + V.DN
def RQ : ℕ := V.DEC + V.nMid
def RR : ℕ := V.RQ + V.nRow
def MQ : ℕ := V.RR + V.nRow
def MR : ℕ := V.MQ + V.nMid
def PHO : ℕ := V.MR + V.nMid
def XO : ℕ := V.PHO + V.lenPhi
def YO : ℕ := V.XO + V.sX
def ZO : ℕ := V.YO + V.sY
def IPF : ℕ := V.ZO + V.sZ
def JNK : ℕ := V.QREAD + 0
def ID : ℕ := V.JNK + V.nID
def XQ : ℕ := V.ID + V.nID
def XR : ℕ := V.XQ + V.nRP
def BQ : ℕ := V.XR + V.nRP
def BR : ℕ := V.BQ + V.nBin
def BN : ℕ := V.BR + V.nBin
def OB : ℕ := V.BN + V.nRP
def CLt : ℕ := V.OB + V.nRP
def KQ : ℕ := V.CLt + V.nRP
def KD : ℕ := V.KQ + V.nEP

/-- The values of the source locals of the prefix sums. -/
def z (y : ℕ) : ℕ :=
  if y = 115 then V.RPv else if y = 26 then V.nE else if y = 104 then V.nEP else
  if y = 107 then V.nOut + 1 else if y = 105 then V.nRJ else if y = 116 then V.nOut + 2 else
  if y = 53 then V.lenPhi else if y = 117 then V.DN else if y = 28 then V.nMid else
  if y = 29 then V.nRow else if y = 118 then V.sX else if y = 119 then V.sY else
  if y = 120 then V.sZ else if y = 91 then V.nID else if y = 103 then V.nRP else
  if y = 86 then V.nBin else 0

/-- The core context. -/
def ctx : Sr2lbCtx where
  numR := V.numR
  numI := V.numI
  numJ := V.numJ
  Q := V.Q
  nP := V.nP
  nE := V.nE
  nOut := V.nOut
  nMid := V.nMid
  nRow := V.nRow
  TT := V.TT
  EI := V.EI
  ED := V.ED
  LO := V.LO
  LV := V.LV
  POOL := V.POOL
  BK := V.BK
  ROW := V.cROW
  MID := V.cMID
  PHI := V.cPHI
  BC := V.D.BC
  AB := V.D.AB
  AC := V.D.AC
  ACU := V.D.ACU
  ABU := V.D.ABU
  CU := V.D.CU
  t := V.t
  pBC := V.pBC
  pAB := V.pAB
  pAC := V.pAC
  pACU := V.pACU
  pABU := V.pABU
  pCU := V.pCU
  lenPhi := V.lenPhi
  Bd := V.Bd
  PB := V.PB
  PP := V.PP
  RB := V.RB
  QRA := V.QRA
  QPA := V.QPA
  SQ := V.SQ
  CNTQ := V.CNTQ
  DV := V.DV
  DJ := V.DJ
  SD := V.SD
  CNTD := V.CNTD
  QREAD := V.QREAD
  QPOOL := V.QPOOL
  DON := V.DON
  DEC := V.DEC
  RQ := V.RQ
  RR := V.RR
  MQ := V.MQ
  MR := V.MR
  PHO := V.PHO
  XO := V.XO
  YO := V.YO
  ZO := V.ZO
  IPF := V.IPF
  nPv := V.nP

/-- The extra core arguments. -/
def ex : Sr2lbEx where
  FB := V.BIN
  FRW := V.ROW
  FMD := V.FMD
  FPH := V.PHI
  PCL := V.PCL
  PH := V.PH
  nBin := V.nBin
  nPvB := V.nPv
  EO := V.EO
  nP1 := V.nP
  nJ1 := V.nJ1
  nID := V.nID
  ID := V.ID
  JNK := V.JNK
  KQ := V.KQ
  KD := V.KD
  BQ := V.BQ
  BR := V.BR
  XQ := V.XQ
  XR := V.XR
  BN := V.BN
  OB := V.OB
  CLt := V.CLt
  nRP := V.nRP
  nEP := V.nEP
  nRJ := V.nRJ
  nID1 := V.nID + 1
  nOut1 := V.nOut + 1
  one := 1

end Sr2lbmV

/-! ## The program -/

/-- Header reads (after `nOut` in local `27`). -/
def sr2lbmHdr : Stmt :=
  .set 110 (M (v 15)) ;; .set 46 (M (v 15 +' k 1)) ;; .set 86 (M (v 15 +' k 2)) ;;
  .set 29 (M (v 15 +' k 3)) ;; .set 28 (M (v 15 +' k 4)) ;; .set 80 (M (v 15 +' k 5)) ;;
  .set 81 (M (v 15 +' k 6)) ;; .set 111 (M (v 15 +' k 7)) ;; .set 83 (M (v 15 +' k 8)) ;;
  .set 84 (M (v 15 +' k 10))

/-- Sizes, the empty-array cases, and constants. -/
def sr2lbmMisc : Stmt :=
  .set 26 (M (v 6 +' v 1)) ;;
  .set 105 (v 1 *' v 3) ;;
  .set 113 (v 2 *' v 3) ;;
  .ite (v 113 =' k 0) (.set 30 (k 0)) (.set 30 (v 5)) ;;
  .ite (v 26 =' k 0) (.set 31 (k 0)) (.set 31 (v 7)) ;;
  .ite (v 26 =' k 0) (.set 32 (k 0)) (.set 32 (v 8)) ;;
  .set 114 (M (v 9 +' v 105)) ;;
  .ite (v 114 =' k 0) (.set 34 (k 0)) (.set 34 (v 10)) ;;
  .ite (v 105 =' k 0) (.set 54 (k 1)) (.set 54 (v 105)) ;;
  .ite (v 3 =' k 0) (.set 90 (k 1)) (.set 90 (v 3)) ;;
  .ite (v 105 =' k 0) (.set 82 (k 0)) (.set 82 (v 111)) ;;
  .set 104 (v 26 *' v 11) ;;
  .set 103 (v 1 *' v 11) ;;
  .set 115 (v 1 *' v 18) ;;
  .set 91 (v 1 +' v 104 +' v 105) ;;
  .set 106 (v 91 +' k 1) ;;
  .set 107 (v 27 +' k 1) ;;
  .set 116 (v 27 +' k 2) ;;
  .set 117 (k 2 *' v 105 +' k 1) ;;
  .set 108 (k 1) ;;
  .set 118 (v 48 *' v 49 *' v 50 *' v 51 *' (k 2 *' v 4)) ;;
  .set 119 (v 47 *' v 48 *' v 51 *' (k 2 *' v 4)) ;;
  .set 120 (v 47 *' v 49 *' v 50 *' v 52 *' (k 4 *' v 4 -' k 1))

/-- The first prefix chain (from `BASE`, local `17`). -/
def sr2lbmL1 : List (ℕ × ℕ) :=
  [(55, 20), (56, 115), (57, 115), (58, 26), (59, 104), (60, 104), (61, 104), (62, 107),
    (63, 105), (64, 105), (65, 105), (37, 116), (38, 115), (39, 105), (66, 53), (67, 104),
    (68, 104), (69, 117), (70, 28), (71, 29), (72, 29), (73, 28), (74, 28), (75, 53), (76, 118),
    (77, 119), (78, 120)]

/-- The second prefix chain (from `QREAD`, local `66`). -/
def sr2lbmL2 : List (ℕ × ℕ) :=
  [(93, 20), (92, 91), (98, 91), (99, 103), (96, 103), (97, 86), (100, 86), (101, 103),
    (102, 103), (94, 103), (95, 104)]

/-- The locals passed to the core (argument `k` of `sr2lbCoreArgs`). -/
def sr2lbmKs : List ℕ :=
  [20, 1, 2, 3, 4, 11, 26, 27, 28, 29, 30, 31, 32, 9, 34, 12, 14, 37, 38, 39, 40, 41, 42, 43, 44,
    45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68,
    69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 11, 80, 81, 82, 83, 84, 16, 86, 18, 6, 11, 90, 91, 92,
    93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108]

/-- After the exit test. -/
def sr2lbmRest (menu : List (List IncFactor × ℕ)) (iCore : ℕ) : Stmt :=
  sr2lbmHdr ;; (sr2lbmChain menu 0 ;; (sr2lbmMisc ;; (sr2lbmPre 17 sr2lbmL1 ;;
    (sr2lbmPre 66 sr2lbmL2 ;; .call iCore (sr2lbmKs.map Expr.var) 0))))

/-- **The body of `sr2lcmD_bins`.** -/
def sr2lbmBody (menu : List (List IncFactor × ℕ)) (iCore : ℕ) : Stmt :=
  .set 27 (M (v 15 +' k 11)) ;;
  .ite (v 27 =' k 0) .skip (.ite (v 11 =' k 0) .skip (sr2lbmRest menu iCore))

/-! ## The locals along the body -/

namespace Sr2lbmV

variable (V : Sr2lbmV)

def loc0 : ℕ → ℤ := Function.update (frame V.args) 27 (V.nOut : ℤ)

def loc1 : ℕ → ℤ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update V.loc0
      110 (V.ie : ℤ)) 46 (V.t : ℤ)) 86 (V.nBin : ℤ)) 29 (V.nRow : ℤ)) 28 (V.nMid : ℤ)) 80
      (V.BIN : ℤ)) 81 (V.ROW : ℤ)) 111 (V.MID : ℤ)) 83 (V.PHI : ℤ)) 84 (V.PCL : ℤ)

def loc2 : ℕ → ℤ := sr2lbmBlkLoc V.loc1 V.D V.t

def miscLoc (l : ℕ → ℤ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
  (Function.update (Function.update (Function.update (Function.update (Function.update
  (Function.update (Function.update (Function.update (Function.update (Function.update
  (Function.update (Function.update (Function.update (Function.update (Function.update
  (Function.update (Function.update (Function.update l
    26 (V.nE : ℤ)) 105 (V.nRJ : ℤ)) 113 (V.nIJ : ℤ)) 30 (V.TT : ℤ)) 31 (V.EI : ℤ))
    32 (V.ED : ℤ)) 114 (V.lE : ℤ)) 34 (V.LV : ℤ)) 54 (V.Bd : ℤ)) 90 (V.nJ1 : ℤ))
    82 (V.FMD : ℤ)) 104 (V.nEP : ℤ)) 103 (V.nRP : ℤ)) 115 (V.RPv : ℤ)) 91 (V.nID : ℤ))
    106 ((V.nID + 1 : ℕ) : ℤ)) 107 ((V.nOut + 1 : ℕ) : ℤ)) 116 ((V.nOut + 2 : ℕ) : ℤ))
    117 (V.DN : ℤ)) 108 ((1 : ℕ) : ℤ)) 118 (V.sX : ℤ)) 119 (V.sY : ℤ)) 120 (V.sZ : ℤ)

def loc3 : ℕ → ℤ := V.miscLoc V.loc2

def loc4 : ℕ → ℤ := sr2lbmPreLoc V.z V.loc3 V.BASE sr2lbmL1

def loc5 : ℕ → ℤ := sr2lbmPreLoc V.z V.loc4 V.QREAD sr2lbmL2

end Sr2lbmV

/-- The core arguments are the locals `sr2lbmKs` at the end. -/
theorem sr2lbm_ks (V : Sr2lbmV) : sr2lbmKs.map V.loc5 = sr2lbCoreArgs V.ctx V.ex := by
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
# Shared-rows 2.8532298, outer-bin loop: the run of the main body (`ModSr2LayCoreRamBinsMainB`)

`sr2lbm_body_ends`: the body `sr2lbmBody` reads `nOut`, stops when `nOut = 0` or `nP = 0`, and
otherwise reads the frame header, selects the entry's dimensions, computes the sizes and the
layout, and calls the core on `sr2lbCoreArgs V.ctx V.ex`.
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

lemma sr2lbm_le_mul {a b : ℕ} (hb : 1 ≤ b) : a ≤ a * b := Nat.le_mul_of_pos_right a hb

/-- A header word `M[OUT + j]`. -/
lemma sr2lbm_rd {lim : Limits} {σ : State} {a j : ℕ} {w : ℤ} (h15 : σ.loc 15 = a)
    (hsp : a + j < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hm : σ.mem (a + j) = w) :
    SrGives lim σ (M (v 15 +' k j)) w := by
  have h1 : ((a + j : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hsp.le) hsw
  have h2 : (j : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (show j ≤ a + j by omega)) h1
  rcases σ with ⟨l, m⟩
  exact sr_gv_load (sr_gv_addN (sr_gv_var h15) (sr_gv_const h2) h1) hsp hm

/-! ## Header -/

structure Sr2lbmHdrOK (lim : Limits) (V : Sr2lbmV) (μ : ℕ → ℤ) : Prop where
  m0 : μ V.OUT = (V.ie : ℤ)
  m1 : μ (V.OUT + 1) = (V.t : ℤ)
  m2 : μ (V.OUT + 2) = (V.nBin : ℤ)
  m3 : μ (V.OUT + 3) = (V.nRow : ℤ)
  m4 : μ (V.OUT + 4) = (V.nMid : ℤ)
  m5 : μ (V.OUT + 5) = (V.BIN : ℤ)
  m6 : μ (V.OUT + 6) = (V.ROW : ℤ)
  m7 : μ (V.OUT + 7) = (V.MID : ℤ)
  m8 : μ (V.OUT + 8) = (V.PHI : ℤ)
  m10 : μ (V.OUT + 10) = (V.PCL : ℤ)
  m11 : μ (V.OUT + 11) = (V.nOut : ℤ)
  sp : V.OUT + 11 < lim.space
  sw : (lim.space : ℤ) ≤ lim.word

lemma Sr2lbmV.loc0_15 (V : Sr2lbmV) : V.loc0 15 = V.OUT := rfl

theorem sr2lbm_hdr_ends {lim : Limits} {P : Program} {d : ℕ} (V : Sr2lbmV) {μ : ℕ → ℤ}
    (h : Sr2lbmHdrOK lim V μ) :
    Ends lim P d sr2lbmHdr ⟨V.loc0, μ⟩ 50 fun σ => σ.loc = V.loc1 ∧ σ.mem = μ := by
  have sp : ∀ j ≤ 11, V.OUT + j < lim.space := fun j hj => by have := h.sp; omega
  unfold sr2lbmHdr
  refine sr_setThen (V.ie : ℤ) ?_ (sr_gv_load (sr_gv_var V.loc0_15) (sp 0 (by omega)) h.m0)
    (by simp only [Cond.cost, Expr.cost]; omega)
  refine sr_setThen (V.t : ℤ) ?_ (sr2lbm_rd (by rfl) (sp 1 (by omega)) h.sw h.m1)
    (by simp only [Cond.cost, Expr.cost]; omega)
  refine sr_setThen (V.nBin : ℤ) ?_ (sr2lbm_rd (by rfl) (sp 2 (by omega)) h.sw h.m2)
    (by simp only [Cond.cost, Expr.cost]; omega)
  refine sr_setThen (V.nRow : ℤ) ?_ (sr2lbm_rd (by rfl) (sp 3 (by omega)) h.sw h.m3)
    (by simp only [Cond.cost, Expr.cost]; omega)
  refine sr_setThen (V.nMid : ℤ) ?_ (sr2lbm_rd (by rfl) (sp 4 (by omega)) h.sw h.m4)
    (by simp only [Cond.cost, Expr.cost]; omega)
  refine sr_setThen (V.BIN : ℤ) ?_ (sr2lbm_rd (by rfl) (sp 5 (by omega)) h.sw h.m5)
    (by simp only [Cond.cost, Expr.cost]; omega)
  refine sr_setThen (V.ROW : ℤ) ?_ (sr2lbm_rd (by rfl) (sp 6 (by omega)) h.sw h.m6)
    (by simp only [Cond.cost, Expr.cost]; omega)
  refine sr_setThen (V.MID : ℤ) ?_ (sr2lbm_rd (by rfl) (sp 7 (by omega)) h.sw h.m7)
    (by simp only [Cond.cost, Expr.cost]; omega)
  refine sr_setThen (V.PHI : ℤ) ?_ (sr2lbm_rd (by rfl) (sp 8 (by omega)) h.sw h.m8)
    (by simp only [Cond.cost, Expr.cost]; omega)
  exact sr_set (V.PCL : ℤ) ⟨rfl, rfl⟩ (sr2lbm_rd (by rfl) (sp 10 (by omega)) h.sw h.m10)
    (by simp only [Cond.cost, Expr.cost]; omega)

/-! ## Sizes -/

structure Sr2lbmMiscOK (lim : Limits) (V : Sr2lbmV) (μ : ℕ → ℤ) : Prop where
  mE : μ (V.EO + V.numR) = (V.nE : ℤ)
  mL : μ (V.LO + V.nRJ) = (V.lE : ℤ)
  aE : V.EO + V.numR < lim.space
  aL : V.LO + V.nRJ < lim.space
  sw : (lim.space : ℤ) ≤ lim.word
  w4 : (4 : ℤ) ≤ lim.word
  wRJ : (V.nRJ : ℤ) ≤ lim.word
  wIJ : (V.nIJ : ℤ) ≤ lim.word
  wEP : (V.nEP : ℤ) ≤ lim.word
  wRP : (V.nRP : ℤ) ≤ lim.word
  wRPv : (V.RPv : ℤ) ≤ lim.word
  wID : ((V.nID + 1 : ℕ) : ℤ) ≤ lim.word
  wOut : ((V.nOut + 2 : ℕ) : ℤ) ≤ lim.word
  wDN : (V.DN : ℤ) ≤ lim.word
  wX : (V.sX : ℤ) ≤ lim.word
  wY : (V.sY : ℤ) ≤ lim.word
  wZ : (V.sZ : ℤ) ≤ lim.word
  wQ : ((4 * V.Q : ℕ) : ℤ) ≤ lim.word
  Q1 : 1 ≤ V.Q
  p1 : 1 ≤ V.pBC ∧ 1 ≤ V.pAB ∧ 1 ≤ V.pAC ∧ 1 ≤ V.pACU ∧ 1 ≤ V.pABU ∧ 1 ≤ V.pCU

lemma sr2lbm_wle {lim : Limits} {a b : ℕ} (h : a ≤ b) (hb : (b : ℤ) ≤ lim.word) :
    (a : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h) hb

set_option maxHeartbeats 4000000 in
theorem sr2lbm_misc_ends {lim : Limits} {P : Program} {d : ℕ} (V : Sr2lbmV) {loc μ : ℕ → ℤ}
    (h : Sr2lbmMiscOK lim V μ)
    (r1 : loc 1 = V.numR) (r2 : loc 2 = V.numI) (r3 : loc 3 = V.numJ) (r4 : loc 4 = V.Q)
    (r5 : loc 5 = V.TT0) (r6 : loc 6 = V.EO) (r7 : loc 7 = V.EI0) (r8 : loc 8 = V.ED0)
    (r9 : loc 9 = V.LO) (r10 : loc 10 = V.LV0) (r11 : loc 11 = V.nP) (r18 : loc 18 = V.nPv)
    (r27 : loc 27 = V.nOut) (r111 : loc 111 = V.MID) (r47 : loc 47 = V.pBC)
    (r48 : loc 48 = V.pAB) (r49 : loc 49 = V.pAC) (r50 : loc 50 = V.pACU)
    (r51 : loc 51 = V.pABU) (r52 : loc 52 = V.pCU) :
    Ends lim P d sr2lbmMisc ⟨loc, μ⟩ 200 fun σ => σ.loc = V.miscLoc loc ∧ σ.mem = μ := by
  obtain ⟨mE, mL, aE, aL, sw, w4, wRJ, wIJ, wEP, wRP, wRPv, wID, wOut, wDN, wX, wY, wZ, wQ, Q1,
    ⟨q1, q2, q3, q4, q5, q6⟩⟩ := h
  have w0 : ((0 : ℕ) : ℤ) ≤ lim.word := by push_cast; omega
  have w1 : ((1 : ℕ) : ℤ) ≤ lim.word := by push_cast; omega
  have w2 : ((2 : ℕ) : ℤ) ≤ lim.word := by push_cast; omega
  have w4' : ((4 : ℕ) : ℤ) ≤ lim.word := by push_cast; omega
  have wEO : ((V.EO + V.numR : ℕ) : ℤ) ≤ lim.word := sr2lbm_wle aE.le sw
  have wLO : ((V.LO + V.nRJ : ℕ) : ℤ) ≤ lim.word := sr2lbm_wle aL.le sw
  have w2Q : ((2 * V.Q : ℕ) : ℤ) ≤ lim.word := sr2lbm_wle (by omega) wQ
  have w4Q1 : ((4 * V.Q - 1 : ℕ) : ℤ) ≤ lim.word := sr2lbm_wle (by omega) wQ
  have hQ2 : 1 ≤ 2 * V.Q := by omega
  have hQ4 : 1 ≤ 4 * V.Q - 1 := by omega
  -- partial products
  have x1 : V.pAB * V.pAC ≤ V.sX := by
    unfold Sr2lbmV.sX
    exact le_trans (sr2lbm_le_mul q4) (le_trans (sr2lbm_le_mul q5) (sr2lbm_le_mul hQ2))
  have x2 : V.pAB * V.pAC * V.pACU ≤ V.sX := by
    unfold Sr2lbmV.sX; exact le_trans (sr2lbm_le_mul q5) (sr2lbm_le_mul hQ2)
  have x3 : V.pAB * V.pAC * V.pACU * V.pABU ≤ V.sX := by
    unfold Sr2lbmV.sX; exact sr2lbm_le_mul hQ2
  have y1 : V.pBC * V.pAB ≤ V.sY := by
    unfold Sr2lbmV.sY; exact le_trans (sr2lbm_le_mul q5) (sr2lbm_le_mul hQ2)
  have y2 : V.pBC * V.pAB * V.pABU ≤ V.sY := by unfold Sr2lbmV.sY; exact sr2lbm_le_mul hQ2
  have z1 : V.pBC * V.pAC ≤ V.sZ := by
    unfold Sr2lbmV.sZ
    exact le_trans (sr2lbm_le_mul q4) (le_trans (sr2lbm_le_mul q6) (sr2lbm_le_mul hQ4))
  have z2 : V.pBC * V.pAC * V.pACU ≤ V.sZ := by
    unfold Sr2lbmV.sZ; exact le_trans (sr2lbm_le_mul q6) (sr2lbm_le_mul hQ4)
  have z3 : V.pBC * V.pAC * V.pACU * V.pCU ≤ V.sZ := by
    unfold Sr2lbmV.sZ; exact sr2lbm_le_mul hQ4
  have wRE : ((V.numR + V.nEP : ℕ) : ℤ) ≤ lim.word :=
    sr2lbm_wle (by unfold Sr2lbmV.nID; omega) (sr2lbm_wle (by omega : V.nID ≤ V.nID + 1) wID)
  have wIDn : ((V.nID : ℕ) : ℤ) ≤ lim.word := sr2lbm_wle (by omega) wID
  have wO1 : ((V.nOut + 1 : ℕ) : ℤ) ≤ lim.word := sr2lbm_wle (by omega) wOut
  have w2RJ : ((2 * V.nRJ : ℕ) : ℤ) ≤ lim.word := sr2lbm_wle (by unfold Sr2lbmV.DN; omega) wDN
  unfold sr2lbmMisc
  -- 26: nE
  refine sr_setThen (V.nE : ℤ) ?_ (sr_gv_load (sr_gv_addN (sr_gv_var r6) (sr_gv_var r1) wEO) aE mE)
    (by simp only [Cond.cost, Expr.cost]; omega)
  -- 105: nRJ
  refine sr_setThen (V.nRJ : ℤ) ?_ (sr_gv_mulN (a := V.numR) (b := V.numJ)
    (sr_gv_var (by simp [Function.update_apply, r1]))
    (sr_gv_var (by simp [Function.update_apply, r3])) wRJ) (by simp only [Cond.cost, Expr.cost]; omega)
  -- 113: nIJ
  refine sr_setThen (V.nIJ : ℤ) ?_ (sr_gv_mulN (a := V.numI) (b := V.numJ)
    (sr_gv_var (by simp [Function.update_apply, r2]))
    (sr_gv_var (by simp [Function.update_apply, r3])) wIJ) (by simp only [Cond.cost, Expr.cost]; omega)
  -- 30: TT
  refine sr2lbm_iteSetThen (V.TT : ℤ) ⟨trivial, (sr_gv_const w0).1⟩ (fun hh => ?_) (fun hh => ?_) ?_
    (by simp only [Cond.cost, Expr.cost]; omega)
  · have h0 : V.nIJ = 0 := by
      simp [Cond.Holds, Expr.val, Function.update_apply] at hh; exact_mod_cast hh
    exact sr2lbmGvEq (sr_gv_const w0) (by simp [Sr2lbmV.TT, h0])
  · have h0 : V.nIJ ≠ 0 := by
      intro h0; apply hh; simp [Cond.Holds, Expr.val, Function.update_apply, h0]
    exact sr_gv_var (by simp [Function.update_apply, r5, Sr2lbmV.TT, h0])
  -- 31: EI
  refine sr2lbm_iteSetThen (V.EI : ℤ) ⟨trivial, (sr_gv_const w0).1⟩ (fun hh => ?_) (fun hh => ?_) ?_
    (by simp only [Cond.cost, Expr.cost]; omega)
  · have h0 : V.nE = 0 := by
      simp [Cond.Holds, Expr.val, Function.update_apply] at hh; exact_mod_cast hh
    exact sr2lbmGvEq (sr_gv_const w0) (by simp [Sr2lbmV.EI, h0])
  · have h0 : V.nE ≠ 0 := by
      intro h0; apply hh; simp [Cond.Holds, Expr.val, Function.update_apply, h0]
    exact sr_gv_var (by simp [Function.update_apply, r7, Sr2lbmV.EI, h0])
  -- 32: ED
  refine sr2lbm_iteSetThen (V.ED : ℤ) ⟨trivial, (sr_gv_const w0).1⟩ (fun hh => ?_) (fun hh => ?_) ?_
    (by simp only [Cond.cost, Expr.cost]; omega)
  · have h0 : V.nE = 0 := by
      simp [Cond.Holds, Expr.val, Function.update_apply] at hh; exact_mod_cast hh
    exact sr2lbmGvEq (sr_gv_const w0) (by simp [Sr2lbmV.ED, h0])
  · have h0 : V.nE ≠ 0 := by
      intro h0; apply hh; simp [Cond.Holds, Expr.val, Function.update_apply, h0]
    exact sr_gv_var (by simp [Function.update_apply, r8, Sr2lbmV.ED, h0])
  -- 114: lE
  refine sr_setThen (V.lE : ℤ) ?_ (sr_gv_load (sr_gv_addN (a := V.LO) (b := V.nRJ)
    (sr_gv_var (by simp [Function.update_apply, r9]))
    (sr_gv_var (by simp [Function.update_apply])) wLO) aL mL) (by simp only [Cond.cost, Expr.cost]; omega)
  -- 34: LV
  refine sr2lbm_iteSetThen (V.LV : ℤ) ⟨trivial, (sr_gv_const w0).1⟩ (fun hh => ?_) (fun hh => ?_) ?_
    (by simp only [Cond.cost, Expr.cost]; omega)
  · have h0 : V.lE = 0 := by
      simp [Cond.Holds, Expr.val, Function.update_apply] at hh; exact_mod_cast hh
    exact sr2lbmGvEq (sr_gv_const w0) (by simp [Sr2lbmV.LV, h0])
  · have h0 : V.lE ≠ 0 := by
      intro h0; apply hh; simp [Cond.Holds, Expr.val, Function.update_apply, h0]
    exact sr_gv_var (by simp [Function.update_apply, r10, Sr2lbmV.LV, h0])
  -- 54: Bd
  refine sr2lbm_iteSetThen (V.Bd : ℤ) ⟨trivial, (sr_gv_const w0).1⟩ (fun hh => ?_) (fun hh => ?_) ?_
    (by simp only [Cond.cost, Expr.cost]; omega)
  · have h0 : V.nRJ = 0 := by
      simp [Cond.Holds, Expr.val, Function.update_apply] at hh; exact_mod_cast hh
    exact sr2lbmGvEq (sr_gv_const w1) (by simp [Sr2lbmV.Bd, h0])
  · have h0 : V.nRJ ≠ 0 := by
      intro h0; apply hh; simp [Cond.Holds, Expr.val, Function.update_apply, h0]
    exact sr_gv_var (by simp [Function.update_apply, Sr2lbmV.Bd, h0]; omega)
  -- 90: nJ1
  refine sr2lbm_iteSetThen (V.nJ1 : ℤ) ⟨trivial, (sr_gv_const w0).1⟩ (fun hh => ?_) (fun hh => ?_) ?_
    (by simp only [Cond.cost, Expr.cost]; omega)
  · have h0 : V.numJ = 0 := by
      simp [Cond.Holds, Expr.val, Function.update_apply, r3] at hh; exact_mod_cast hh
    exact sr2lbmGvEq (sr_gv_const w1) (by simp [Sr2lbmV.nJ1, h0])
  · have h0 : V.numJ ≠ 0 := by
      intro h0; apply hh; simp [Cond.Holds, Expr.val, Function.update_apply, r3, h0]
    exact sr_gv_var (by simp [Function.update_apply, r3, Sr2lbmV.nJ1, h0]; omega)
  -- 82: FMD
  refine sr2lbm_iteSetThen (V.FMD : ℤ) ⟨trivial, (sr_gv_const w0).1⟩ (fun hh => ?_) (fun hh => ?_) ?_
    (by simp only [Cond.cost, Expr.cost]; omega)
  · have h0 : V.nRJ = 0 := by
      simp [Cond.Holds, Expr.val, Function.update_apply] at hh; exact_mod_cast hh
    exact sr2lbmGvEq (sr_gv_const w0) (by simp [Sr2lbmV.FMD, h0])
  · have h0 : V.nRJ ≠ 0 := by
      intro h0; apply hh; simp [Cond.Holds, Expr.val, Function.update_apply, h0]
    exact sr_gv_var (by simp [Function.update_apply, r111, Sr2lbmV.FMD, h0])
  -- 104: nEP
  refine sr_setThen (V.nEP : ℤ) ?_ (sr_gv_mulN (a := V.nE) (b := V.nP)
    (sr_gv_var (by simp [Function.update_apply]))
    (sr_gv_var (by simp [Function.update_apply, r11])) wEP) (by simp only [Cond.cost, Expr.cost]; omega)
  -- 103: nRP
  refine sr_setThen (V.nRP : ℤ) ?_ (sr_gv_mulN (a := V.numR) (b := V.nP)
    (sr_gv_var (by simp [Function.update_apply, r1]))
    (sr_gv_var (by simp [Function.update_apply, r11])) wRP) (by simp only [Cond.cost, Expr.cost]; omega)
  -- 115: RPv
  refine sr_setThen (V.RPv : ℤ) ?_ (sr_gv_mulN (a := V.numR) (b := V.nPv)
    (sr_gv_var (by simp [Function.update_apply, r1]))
    (sr_gv_var (by simp [Function.update_apply, r18])) wRPv) (by simp only [Cond.cost, Expr.cost]; omega)
  -- 91: nID
  refine sr_setThen (V.nID : ℤ) ?_ (sr_gv_addN (a := V.numR + V.nEP) (b := V.nRJ)
    (sr_gv_addN (a := V.numR) (b := V.nEP) (sr_gv_var (by simp [Function.update_apply, r1]))
      (sr_gv_var (by simp [Function.update_apply])) wRE)
    (sr_gv_var (by simp [Function.update_apply])) wIDn) (by simp only [Cond.cost, Expr.cost]; omega)
  -- 106, 107, 116
  refine sr_setThen ((V.nID + 1 : ℕ) : ℤ) ?_ (sr_gv_addN (a := V.nID) (b := 1)
    (sr_gv_var (by simp [Function.update_apply])) (sr_gv_const w1) wID)
    (by simp only [Cond.cost, Expr.cost]; omega)
  refine sr_setThen ((V.nOut + 1 : ℕ) : ℤ) ?_ (sr_gv_addN (a := V.nOut) (b := 1)
    (sr_gv_var (by simp [Function.update_apply, r27])) (sr_gv_const w1) wO1)
    (by simp only [Cond.cost, Expr.cost]; omega)
  refine sr_setThen ((V.nOut + 2 : ℕ) : ℤ) ?_ (sr_gv_addN (a := V.nOut) (b := 2)
    (sr_gv_var (by simp [Function.update_apply, r27])) (sr_gv_const w2) wOut)
    (by simp only [Cond.cost, Expr.cost]; omega)
  -- 117: DN
  refine sr_setThen (V.DN : ℤ) ?_ (sr_gv_addN (a := 2 * V.nRJ) (b := 1)
    (sr_gv_mulN (a := 2) (b := V.nRJ) (sr_gv_const w2)
      (sr_gv_var (by simp [Function.update_apply])) w2RJ) (sr_gv_const w1) wDN)
    (by simp only [Cond.cost, Expr.cost]; omega)
  -- 108: one
  refine sr_setThen ((1 : ℕ) : ℤ) ?_ (sr_gv_const w1) (by simp only [Cond.cost, Expr.cost]; omega)
  -- 118: sX
  refine sr_setThen (V.sX : ℤ) ?_ (sr_gv_mulN (a := V.pAB * V.pAC * V.pACU * V.pABU)
    (b := 2 * V.Q)
    (sr_gv_mulN (a := V.pAB * V.pAC * V.pACU) (b := V.pABU)
      (sr_gv_mulN (a := V.pAB * V.pAC) (b := V.pACU)
        (sr_gv_mulN (a := V.pAB) (b := V.pAC) (sr_gv_var (by simp [Function.update_apply, r48]))
          (sr_gv_var (by simp [Function.update_apply, r49])) (sr2lbm_wle x1 wX))
        (sr_gv_var (by simp [Function.update_apply, r50])) (sr2lbm_wle x2 wX))
      (sr_gv_var (by simp [Function.update_apply, r51])) (sr2lbm_wle x3 wX))
    (sr_gv_mulN (a := 2) (b := V.Q) (sr_gv_const w2)
      (sr_gv_var (by simp [Function.update_apply, r4])) w2Q) wX)
    (by simp only [Cond.cost, Expr.cost]; omega)
  -- 119: sY
  refine sr_setThen (V.sY : ℤ) ?_ (sr_gv_mulN (a := V.pBC * V.pAB * V.pABU) (b := 2 * V.Q)
    (sr_gv_mulN (a := V.pBC * V.pAB) (b := V.pABU)
      (sr_gv_mulN (a := V.pBC) (b := V.pAB) (sr_gv_var (by simp [Function.update_apply, r47]))
        (sr_gv_var (by simp [Function.update_apply, r48])) (sr2lbm_wle y1 wY))
      (sr_gv_var (by simp [Function.update_apply, r51])) (sr2lbm_wle y2 wY))
    (sr_gv_mulN (a := 2) (b := V.Q) (sr_gv_const w2)
      (sr_gv_var (by simp [Function.update_apply, r4])) w2Q) wY)
    (by simp only [Cond.cost, Expr.cost]; omega)
  -- 120: sZ
  refine sr_set (V.sZ : ℤ) ⟨rfl, rfl⟩ (sr_gv_mulN (a := V.pBC * V.pAC * V.pACU * V.pCU)
    (b := 4 * V.Q - 1)
    (sr_gv_mulN (a := V.pBC * V.pAC * V.pACU) (b := V.pCU)
      (sr_gv_mulN (a := V.pBC * V.pAC) (b := V.pACU)
        (sr_gv_mulN (a := V.pBC) (b := V.pAC) (sr_gv_var (by simp [Function.update_apply, r47]))
          (sr_gv_var (by simp [Function.update_apply, r49])) (sr2lbm_wle z1 wZ))
        (sr_gv_var (by simp [Function.update_apply, r50])) (sr2lbm_wle z2 wZ))
      (sr_gv_var (by simp [Function.update_apply, r52])) (sr2lbm_wle z3 wZ))
    (sr_gv_subN (a := 4 * V.Q) (b := 1) (sr_gv_mulN (a := 4) (b := V.Q) (sr_gv_const w4')
      (sr_gv_var (by simp [Function.update_apply, r4])) wQ) (sr_gv_const w1) (by omega) w4Q1) wZ)
    (by simp only [Cond.cost, Expr.cost]; omega)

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
# Shared-rows 2.8532298, outer-bin loop: the whole main body (`ModSr2LayCoreRamBinsMainC`)

`sr2lbm_rest_ends` (header, entry, sizes, layout, core call) and `sr2lbm_body_ends` (the exit
when `nOut = 0` or `nP = 0`).
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

def sr2lbmRestT (len : ℕ) (D : ShareDims) (t Tc : ℕ) : ℕ := 600 + 5 * len + sr2lbmBlkT D t + Tc

set_option maxHeartbeats 4000000 in
theorem sr2lbm_rest_ends {lim : Limits} {P : Program} {dp iCore : ℕ}
    (menu : List (List IncFactor × ℕ)) (V : Sr2lbmV) {μ : ℕ → ℤ} {Tc : ℕ}
    {R : ℤ → (ℕ → ℤ) → Prop}
    (hie : V.ie < menu.length) (hD : V.D = incMixDims (menu[V.ie]).1 (menu[V.ie]).2)
    (hH : Sr2lbmHdrOK lim V μ) (hM : Sr2lbmMiscOK lim V μ) (hDim : Sr2lbmDimOK lim V.D V.t)
    (hiew : (V.ie : ℤ) ≤ lim.word) (htop1 : V.IPF ≤ lim.space) (htop2 : V.KD ≤ lim.space)
    (hdp : dp < lim.depth)
    (hcore : Meets lim P iCore (dp + 1) (sr2lbCoreArgs V.ctx V.ex) μ Tc R) :
    Ends lim P dp (sr2lbmRest menu iCore) ⟨V.loc0, μ⟩ (sr2lbmRestT menu.length V.D V.t Tc)
      fun σ => ∃ r, R r σ.mem := by
  have hl1 : sr2lbmL1.length = 27 := rfl
  have hl2 : sr2lbmL2.length = 11 := rfl
  unfold sr2lbmRest sr2lbmRestT
  -- header
  refine sr_next 50 (sr2lbm_hdr_ends V hH) (by omega) ?_
  rintro ⟨l, m⟩ ⟨hl, hm⟩
  dsimp only at hl hm
  subst hl; subst m
  -- entry
  have hc := sr2lbm_chain_ends (lim := lim) (P := P) (d := dp) (t := V.t) menu 0 V.ie hie V.loc1 μ
    (by simp [Sr2lbmV.loc1]) (by simp [Sr2lbmV.loc1]) (by rw [← hD]; exact hDim)
    (fun c hc => le_trans (by exact_mod_cast (by omega : c ≤ V.ie)) hiew)
  rw [← hD] at hc
  refine sr_next _ hc (by omega) ?_
  rintro ⟨l, m⟩ ⟨hl, hm⟩
  dsimp only at hl hm
  subst hl; subst m
  -- sizes
  refine sr_next 200 (sr2lbm_misc_ends V hM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl) (by omega) ?_
  rintro ⟨l, m⟩ ⟨hl, hm⟩
  dsimp only at hl hm
  subst hl; subst m
  -- layout
  have hs1 : ∀ e ∈ sr2lbmL1, V.loc3 e.2 = (V.z e.2 : ℤ) := by
    simp only [sr2lbmL1, List.forall_mem_cons]
    repeat' (first | (intro _ h; simp at h) | rfl | constructor)
  refine sr_next _ (sr2lbm_pre_ends V.z hM.sw sr2lbmL1 17 V.loc3 μ V.BASE rfl hs1 (by decide)
    htop1) (by omega) ?_
  rintro ⟨l, m⟩ ⟨hl, hm⟩
  dsimp only at hl hm
  subst hl; subst m
  have hs2 : ∀ e ∈ sr2lbmL2, sr2lbmPreLoc V.z V.loc3 V.BASE sr2lbmL1 e.2 = (V.z e.2 : ℤ) := by
    simp only [sr2lbmL2, List.forall_mem_cons]
    repeat' (first | (intro _ h; simp at h) | rfl | constructor)
  refine sr_next _ (sr2lbm_pre_ends V.z hM.sw sr2lbmL2 66 _ μ V.QREAD rfl hs2 (by decide)
    htop2) (by omega) ?_
  rintro ⟨l, m⟩ ⟨hl, hm⟩
  dsimp only at hl hm
  subst hl; subst m
  -- the core
  refine Ends.callLast hcore (fun r μ' hR => ⟨r, hR⟩) ⟨fun e he => ?_, ?_⟩ hdp ?_
  · obtain ⟨y, -, rfl⟩ := List.mem_map.mp he
    trivial
  · rw [List.map_map]
    exact sr2lbm_ks V
  · simp only [List.map_map]
    rw [show ((sr2lbmKs.map (Expr.cost ∘ Expr.var)).sum) = 89 from rfl]
    omega

/-- **The body.** -/
theorem sr2lbm_body_ends {lim : Limits} {P : Program} {dp : ℕ}
    (menu : List (List IncFactor × ℕ)) (iCore : ℕ) (V : Sr2lbmV) {μ : ℕ → ℤ} {Tr : ℕ}
    {Q : State → Prop}
    (h11 : μ (V.OUT + 11) = (V.nOut : ℤ)) (hsp : V.OUT + 11 < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hR : V.nOut ≠ 0 → V.nP ≠ 0 → Ends lim P dp (sr2lbmRest menu iCore) ⟨V.loc0, μ⟩ Tr Q) :
    Ends lim P dp (sr2lbmBody menu iCore) ⟨frame V.args, μ⟩ (Tr + 20) fun σ =>
      (σ.mem = μ ∧ (V.nOut = 0 ∨ V.nP = 0)) ∨ Q σ := by
  have w0 : ((0 : ℕ) : ℤ) ≤ lim.word := le_trans (by positivity) hsw
  unfold sr2lbmBody
  refine sr_setThen (V.nOut : ℤ) ?_ (sr2lbm_rd rfl hsp hsw h11) (by simp only [Expr.cost]; omega)
  refine Ends.ite (Tr + 4) ⟨trivial, (sr_gv_const w0).1⟩ (fun hh => ?_) (fun hh => ?_)
    (by simp only [Cond.cost, Expr.cost]; omega)
  · have h0 : V.nOut = 0 := by
      simp [Cond.Holds, Expr.val] at hh; exact_mod_cast hh
    exact Ends.skip (Or.inl ⟨rfl, Or.inl h0⟩)
  · have h0 : V.nOut ≠ 0 := by
      intro h0; apply hh; simp [Cond.Holds, Expr.val, h0]
    refine Ends.ite Tr ⟨trivial, (sr_gv_const w0).1⟩ (fun hh2 => ?_) (fun hh2 => ?_)
      (by simp only [Cond.cost, Expr.cost]; omega)
    · have h1 : V.nP = 0 := by
        simp [Cond.Holds, Expr.val, Function.update_apply, Sr2lbmV.args, frame] at hh2
        exact_mod_cast hh2
      exact Ends.skip (Or.inl ⟨rfl, Or.inr h1⟩)
    · have h1 : V.nP ≠ 0 := by
        intro h1; apply hh2; simp [Cond.Holds, Expr.val, Function.update_apply, Sr2lbmV.args,
          frame, h1]
      exact (hR h0 h1).mono le_rfl fun σ h => Or.inr h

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
# Shared-rows 2.8532298, outer-bin loop: the time bound (`ModSr2LayCoreRamBinsTime`)

`sr2lbt_total`: the time of the main body is at most
`2^16 (len + 1) (work + nOut · incSize) + nOut · tIP`, where `work` is `sr2lcWork` of the box
frame and `incSize` the product size of the entry.
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp
open scoped BigOperators

/-! ## Sums over the outer bins -/

lemma sr2lbt_seg_sum (kf : ℕ → ℕ) (n m : ℕ) : ∑ o ∈ Finset.range m, sr2lbND kf n o ≤ n := by
  unfold sr2lbND
  rw [sr2lbSeg_len_sum]
  exact cntLt_le kf m n

lemma sr2lbt_sumL_le {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w) (kd : ℕ → ℕ)
    (o : ℕ) :
    ((sr2lbDonors (numR := numR) (numJ := numJ) kd o).map fun bj =>
      (inst.L bj.1 bj.2).card).sum ≤ sr2lbND kd (numR * numJ) o * 2 ^ w := by
  have : NeZero (2 ^ w) := ⟨by positivity⟩
  have h := List.sum_le_card_nsmul ((sr2lbDonors (numR := numR) (numJ := numJ) kd o).map fun bj =>
      (inst.L bj.1 bj.2).card) (2 ^ w) (by
    intro x hx
    obtain ⟨bj, -, rfl⟩ := List.mem_map.mp hx
    exact (Finset.card_le_univ _).trans (by simp [ZMod.card]))
  simpa [sr2lbDonors_length] using h

/-! ## One bin -/

lemma sr2lbt_step {numR numJ nPv : ℕ} (F : Sr2lcFrame numR numJ nPv) (w numI nQ nD sumL tIP : ℕ)
    (hpos : 0 < F.dims.BC ∧ 0 < F.dims.AB ∧ 0 < F.dims.AC ∧ 0 < F.dims.ACU ∧ 0 < F.dims.ABU ∧
      0 < F.dims.CU)
    (hnI : numI ≤ F.dims.BC ^ F.t) (hnMid : F.nMid ≤ F.dims.AB ^ F.t * F.dims.ABU ^ F.t)
    (hnRow : F.nRow ≤ F.dims.AC ^ F.t * F.dims.CU ^ F.t) :
    sr2lbStepTime F w numI nQ nD sumL tIP ≤
      1000 * incSize F.dims F.t (2 * 2 ^ w) + 1000 * (nQ + nD + sumL) + tIP := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpos
  set a := F.dims.AB ^ F.t with ha
  set b := F.dims.AC ^ F.t with hb
  set c := F.dims.ACU ^ F.t with hc
  set d := F.dims.ABU ^ F.t with hd
  set e := F.dims.BC ^ F.t with he
  set f := F.dims.CU ^ F.t with hf
  set Q := 2 ^ w with hQ
  have pa : 1 ≤ a := Nat.one_le_pow _ _ h2
  have pb : 1 ≤ b := Nat.one_le_pow _ _ h3
  have pc : 1 ≤ c := Nat.one_le_pow _ _ h4
  have pd : 1 ≤ d := Nat.one_le_pow _ _ h5
  have pe : 1 ≤ e := Nat.one_le_pow _ _ h1
  have pf : 1 ≤ f := Nat.one_le_pow _ _ h6
  have pQ : 1 ≤ Q := Nat.one_le_two_pow
  have pφ : 1 ≤ F.dims.ACU * F.dims.ABU * F.dims.CU := Nat.one_le_iff_ne_zero.mpr (by positivity)
  set X := a * b * c * d * (2 * Q) with hX
  set Y := e * a * d * (2 * Q) with hY
  set Z := e * b * c * f * (2 * (2 * Q) - 1) with hZ
  have hmid : F.nMid ≤ X := by
    refine hnMid.trans ?_
    calc a * d ≤ a * d * (b * c * (2 * Q)) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = X := by rw [hX]; ring
  have hIM : numI * F.nMid ≤ Y := by
    calc numI * F.nMid ≤ e * (a * d) := Nat.mul_le_mul hnI hnMid
      _ ≤ e * (a * d) * (2 * Q) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = Y := by rw [hY]; ring
  have hI : numI ≤ Y := by
    calc numI ≤ e := hnI
      _ ≤ e * (a * d * (2 * Q)) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = Y := by rw [hY]; ring
  have hrow : F.nRow ≤ Z := by
    refine hnRow.trans ?_
    have h2Q : 1 ≤ 2 * (2 * Q) - 1 := by omega
    calc b * f ≤ b * f * (e * c * (2 * (2 * Q) - 1)) := Nat.le_mul_of_pos_right _ (by positivity)
      _ = Z := by rw [hZ]; ring
  have hY2 : numI * (80 * F.nMid + 30) ≤ 110 * Y := by
    rw [show numI * (80 * F.nMid + 30) = 80 * (numI * F.nMid) + 30 * numI by ring]; omega
  have hsz : incSize F.dims F.t (2 * Q) = F.dims.ACU * F.dims.ABU * F.dims.CU + X + Y + Z := rfl
  rw [hsz]
  simp only [sr2lbStepTime, sr2lbBinPreTime, sr2lbPostTime, srCyclicMenuCallSteps,
    srPackCyclicMenuSteps, srDivModTabSteps, srCopyArrSteps, srPackCyclicXSteps,
    srPackCyclicYSteps, srExtractCyclicZSteps]
  rw [← ha, ← hb, ← hc, ← hd, ← he, ← hQ, ← hX, ← hY]
  omega

/-! ## The core -/

/-- The linear part of the core's prep work. -/
def sr2lbtBase (numR numJ w nE nP nOut : ℕ) : ℕ :=
  numR + nE * nP + nE + numR * nP + numR * numJ * (2 ^ w + 1) + nOut

set_option maxHeartbeats 4000000 in
theorem sr2lbt_core {numR numI numJ w nP nPv : ℕ} (hPv : nP ≤ nPv)
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nPv) (c : Sr2lbCtx) (e : Sr2lbEx)
    (tIP : ℕ)
    (hpos : 0 < F.dims.BC ∧ 0 < F.dims.AB ∧ 0 < F.dims.AC ∧ 0 < F.dims.ACU ∧ 0 < F.dims.ABU ∧
      0 < F.dims.CU)
    (hnI : numI ≤ F.dims.BC ^ F.t) (hnMid : F.nMid ≤ F.dims.AB ^ F.t * F.dims.ABU ^ F.t)
    (hnRow : F.nRow ≤ F.dims.AC ^ F.t * F.dims.CU ^ F.t)
    (hnBin : F.nBin ≤ F.nOut * F.dims.ACU ^ F.t)
    (eID : e.nID = numR + e.nEP + e.nRJ) (eRP : e.nRP = numR * nP) (eBin : e.nBin = F.nBin)
    (eRJ : e.nRJ = numR * numJ) (eEP : e.nEP = c.nE * nP) (eE : c.nE = csr.eOff numR)
    (eOut : c.nOut = F.nOut) (eLen : c.lenPhi = F.dims.ACU * F.dims.ABU * F.dims.CU) :
    sr2lbCoreTime hPv csr π F c e tIP ≤
      5000 * sr2lbtBase numR numJ w (csr.eOff numR) nP F.nOut +
        2000 * (F.nOut + 1) * incSize F.dims F.t (2 * 2 ^ w) + F.nOut * tIP := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpos
  have hACU : F.dims.ACU ^ F.t ≤ incSize F.dims F.t (2 * 2 ^ w) := by
    unfold incSize
    have pa : 1 ≤ F.dims.AB ^ F.t := Nat.one_le_pow _ _ h2
    have pb : 1 ≤ F.dims.AC ^ F.t := Nat.one_le_pow _ _ h3
    have pd : 1 ≤ F.dims.ABU ^ F.t := Nat.one_le_pow _ _ h5
    have pQ : 1 ≤ 2 * 2 ^ w := by have := Nat.one_le_two_pow (n := w); omega
    have : F.dims.ACU ^ F.t ≤ F.dims.AB ^ F.t * F.dims.AC ^ F.t * F.dims.ACU ^ F.t *
        F.dims.ABU ^ F.t * (2 * 2 ^ w) :=
      calc F.dims.ACU ^ F.t ≤ F.dims.ACU ^ F.t * (F.dims.AB ^ F.t * F.dims.AC ^ F.t *
            F.dims.ABU ^ F.t * (2 * 2 ^ w)) := Nat.le_mul_of_pos_right _ (by positivity)
        _ = _ := by ring
    omega
  have hφ : F.dims.ACU * F.dims.ABU * F.dims.CU ≤ incSize F.dims F.t (2 * 2 ^ w) := by
    unfold incSize; omega
  have hφ1 : 1 ≤ F.dims.ACU * F.dims.ABU * F.dims.CU := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hbin : F.nBin ≤ F.nOut * incSize F.dims F.t (2 * 2 ^ w) :=
    hnBin.trans (Nat.mul_le_mul_left _ hACU)
  have hOI : F.nOut ≤ F.nOut * incSize F.dims F.t (2 * 2 ^ w) := Nat.le_mul_of_pos_right _ (by omega)
  -- the loop
  have hstep : ∀ o, sr2lbStepTime (sr2lbRestrF hPv F) w numI
      (sr2lbND (sr2lbKq csr F nP) (csr.eOff numR * nP) o)
      (sr2lbND (sr2lbKd csr F π) (numR * numJ) o)
      (((sr2lbDonors (numR := numR) (numJ := numJ) (sr2lbKd csr F π) o).map
        fun bj => (inst.L bj.1 bj.2).card).sum) tIP ≤
      1000 * incSize F.dims F.t (2 * 2 ^ w) +
        1000 * (sr2lbND (sr2lbKq csr F nP) (csr.eOff numR * nP) o +
          sr2lbND (sr2lbKd csr F π) (numR * numJ) o +
          sr2lbND (sr2lbKd csr F π) (numR * numJ) o * 2 ^ w) + tIP := fun o => by
    have h := sr2lbt_step (sr2lbRestrF hPv F) w numI
      (sr2lbND (sr2lbKq csr F nP) (csr.eOff numR * nP) o)
      (sr2lbND (sr2lbKd csr F π) (numR * numJ) o)
      (((sr2lbDonors (numR := numR) (numJ := numJ) (sr2lbKd csr F π) o).map
        fun bj => (inst.L bj.1 bj.2).card).sum) tIP ⟨h1, h2, h3, h4, h5, h6⟩ hnI hnMid hnRow
    have h2 := sr2lbt_sumL_le inst (sr2lbKd csr F π) o
    change _ ≤ 1000 * incSize F.dims F.t (2 * 2 ^ w) + _ + tIP at h
    omega
  have hloop : sr2lbLoopTime inst (sr2lbRestrF hPv F) (csr.eOff numR * nP) (sr2lbKq csr F nP)
      (sr2lbKd csr F π) tIP ≤
      F.nOut * (1000 * incSize F.dims F.t (2 * 2 ^ w) + tIP + 70) +
        1000 * (csr.eOff numR * nP + numR * numJ + numR * numJ * 2 ^ w) + 10 := by
    unfold sr2lbLoopTime
    have e1 : (sr2lbRestrF hPv F).nOut = F.nOut := rfl
    rw [e1]
    have s1 := sr2lbt_seg_sum (sr2lbKq csr F nP) (csr.eOff numR * nP) F.nOut
    have s2 := sr2lbt_seg_sum (sr2lbKd csr F π) (numR * numJ) F.nOut
    have s3 : ∑ o ∈ Finset.range F.nOut, sr2lbND (sr2lbKd csr F π) (numR * numJ) o * 2 ^ w ≤
        numR * numJ * 2 ^ w := by
      rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ s2
    calc _ ≤ ∑ o ∈ Finset.range F.nOut, ((1000 * incSize F.dims F.t (2 * 2 ^ w) + tIP + 70) +
            1000 * (sr2lbND (sr2lbKq csr F nP) (csr.eOff numR * nP) o +
              sr2lbND (sr2lbKd csr F π) (numR * numJ) o +
              sr2lbND (sr2lbKd csr F π) (numR * numJ) o * 2 ^ w)) + 10 := by
          apply Nat.add_le_add_right
          apply Finset.sum_le_sum
          intro o _
          have := hstep o
          omega
      _ = F.nOut * (1000 * incSize F.dims F.t (2 * 2 ^ w) + tIP + 70) +
            1000 * (∑ o ∈ Finset.range F.nOut, sr2lbND (sr2lbKq csr F nP) (csr.eOff numR * nP) o +
            ∑ o ∈ Finset.range F.nOut, sr2lbND (sr2lbKd csr F π) (numR * numJ) o +
            ∑ o ∈ Finset.range F.nOut, sr2lbND (sr2lbKd csr F π) (numR * numJ) o * 2 ^ w) + 10 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
            ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ _ := by omega
  unfold sr2lbCoreTime sr2lbPrepPTime sr2lbPrepQTime
  simp only [srDivModTabSteps, sr2lbKeyQTime, sr2lbGatherTime, sr2lbCopyTime, sr2lbReadBlkTime,
    countSortTime, sr2lbKeyDTime]
  rw [eID, eRP, eBin, eRJ, eEP, eE, eOut, eLen]
  unfold sr2lbtBase
  have hmul : F.nOut * (1000 * incSize F.dims F.t (2 * 2 ^ w) + tIP + 70) =
      1000 * (F.nOut * incSize F.dims F.t (2 * 2 ^ w)) + F.nOut * tIP + 70 * F.nOut := by ring
  have hmul2 : 2000 * (F.nOut + 1) * incSize F.dims F.t (2 * 2 ^ w) =
      2000 * (F.nOut * incSize F.dims F.t (2 * 2 ^ w)) + 2000 * incSize F.dims F.t (2 * 2 ^ w) := by
    ring
  have hRJQ : numR * numJ * (2 ^ w + 1) = numR * numJ * 2 ^ w + numR * numJ := by ring
  rw [hmul2, hRJQ]
  omega

/-! ## The main body -/

lemma sr2lbt_powT (b t : ℕ) (hb : 1 ≤ b) : sr2lbmPowT b t ≤ 13 * b ^ t + 10 := by
  unfold sr2lbmPowT
  split_ifs with h
  · omega
  · have : t < b ^ t := Nat.lt_pow_self (by omega)
    omega

lemma sr2lbt_blkT (D : ShareDims) (t : ℕ) (hpos : 0 < D.BC ∧ 0 < D.AB ∧ 0 < D.AC ∧ 0 < D.ACU ∧
      0 < D.ABU ∧ 0 < D.CU) :
    sr2lbmBlkT D t ≤ 100 * incSize D t (2 * 2 ^ w) + 100 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpos
  have pa : 1 ≤ D.AB ^ t := Nat.one_le_pow _ _ h2
  have pb : 1 ≤ D.AC ^ t := Nat.one_le_pow _ _ h3
  have pc : 1 ≤ D.ACU ^ t := Nat.one_le_pow _ _ h4
  have pd : 1 ≤ D.ABU ^ t := Nat.one_le_pow _ _ h5
  have pe : 1 ≤ D.BC ^ t := Nat.one_le_pow _ _ h1
  have pf : 1 ≤ D.CU ^ t := Nat.one_le_pow _ _ h6
  have pQ : 1 ≤ 2 * 2 ^ w := by have := Nat.one_le_two_pow (n := w); omega
  have pQ' : 1 ≤ 2 * (2 * 2 ^ w) - 1 := by omega
  set X := D.AB ^ t * D.AC ^ t * D.ACU ^ t * D.ABU ^ t * (2 * 2 ^ w) with hX
  set Y := D.BC ^ t * D.AB ^ t * D.ABU ^ t * (2 * 2 ^ w) with hY
  set Z := D.BC ^ t * D.AC ^ t * D.ACU ^ t * D.CU ^ t * (2 * (2 * 2 ^ w) - 1) with hZ
  have hsz : incSize D t (2 * 2 ^ w) = D.ACU * D.ABU * D.CU + X + Y + Z := rfl
  have xa : D.AB ^ t ≤ X := by
    calc D.AB ^ t ≤ D.AB ^ t * (D.AC ^ t * D.ACU ^ t * D.ABU ^ t * (2 * 2 ^ w)) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = X := by rw [hX]; ring
  have xb : D.AC ^ t ≤ X := by
    calc D.AC ^ t ≤ D.AC ^ t * (D.AB ^ t * D.ACU ^ t * D.ABU ^ t * (2 * 2 ^ w)) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = X := by rw [hX]; ring
  have xc : D.ACU ^ t ≤ X := by
    calc D.ACU ^ t ≤ D.ACU ^ t * (D.AB ^ t * D.AC ^ t * D.ABU ^ t * (2 * 2 ^ w)) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = X := by rw [hX]; ring
  have xd : D.ABU ^ t ≤ X := by
    calc D.ABU ^ t ≤ D.ABU ^ t * (D.AB ^ t * D.AC ^ t * D.ACU ^ t * (2 * 2 ^ w)) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = X := by rw [hX]; ring
  have ye : D.BC ^ t ≤ Y := by
    calc D.BC ^ t ≤ D.BC ^ t * (D.AB ^ t * D.ABU ^ t * (2 * 2 ^ w)) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = Y := by rw [hY]; ring
  have zf : D.CU ^ t ≤ Z := by
    calc D.CU ^ t ≤ D.CU ^ t * (D.BC ^ t * D.AC ^ t * D.ACU ^ t * (2 * (2 * 2 ^ w) - 1)) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = Z := by rw [hZ]; ring
  have q1 := sr2lbt_powT D.BC t h1
  have q2 := sr2lbt_powT D.AB t h2
  have q3 := sr2lbt_powT D.AC t h3
  have q4 := sr2lbt_powT D.ACU t h4
  have q5 := sr2lbt_powT D.ABU t h5
  have q6 := sr2lbt_powT D.CU t h6
  rw [hsz]
  unfold sr2lbmBlkT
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
# Shared-rows 2.8532298, outer-bin loop: sizes and posts (`ModSr2LayCoreRamBinsMainD`)
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

/-- The sizes of entry `s` at `t ≤ T`. -/
structure Sr2lbmSz (S R I J Q nP nPv nOut nE nBin nMid nRow t : ℕ) (D : ShareDims) : Prop where
  zRPv : R * nPv ≤ S
  znE : nE ≤ S
  znEP : nE * nP ≤ S
  znOut : nOut + 2 ≤ S
  zRJ : R * J ≤ S
  zRP : R * nP ≤ S
  zR : R ≤ S
  zIJ : I * J ≤ S
  zJJ : J * J + R * J * J ≤ S
  zJR : J + R * J ≤ S
  zJ1 : J + 1 ≤ S
  zten : 10 ≤ S
  zQ : Q ≤ S
  zphi : D.ACU * D.ABU * D.CU ≤ S
  zdims : D.BC + D.AB + D.AC + D.ACU + D.ABU + D.CU ≤ S
  zpows : D.BC ^ t + D.AB ^ t + D.AC ^ t + D.ACU ^ t + D.ABU ^ t + D.CU ^ t ≤ S
  zmid : nMid ≤ S
  zrow : nRow ≤ S
  zsX : D.AB ^ t * D.AC ^ t * D.ACU ^ t * D.ABU ^ t * (2 * Q) ≤ S
  zsY : D.BC ^ t * D.AB ^ t * D.ABU ^ t * (2 * Q) ≤ S
  zsZ : D.BC ^ t * D.AC ^ t * D.ACU ^ t * D.CU ^ t * (4 * Q - 1) ≤ S
  zbin : nBin ≤ S
  zt : t ≤ S

set_option maxHeartbeats 4000000 in
theorem sr2lbm_sizes (s : List IncFactor × ℕ) (K0 N R I J Q nP nPv nOut nE nBin nMid nRow t : ℕ)
    (hpos : 1 ≤ (incMixDims s.1 s.2).BC ∧ 1 ≤ (incMixDims s.1 s.2).AB ∧
      1 ≤ (incMixDims s.1 s.2).AC ∧ 1 ≤ (incMixDims s.1 s.2).ACU ∧
      1 ≤ (incMixDims s.1 s.2).ABU ∧ 1 ≤ (incMixDims s.1 s.2).CU)
    (ht : t ≤ sr2lbnT K0 N) (hnP : nP ≤ J + 1) (hPvP : nP ≤ nPv) (hPv : nPv ≤ N ^ K0)
    (hO : nOut ≤ N ^ K0) (hE : nE ≤ R * (I * Q))
    (hB : nBin ≤ nOut * (incMixDims s.1 s.2).ACU ^ t)
    (hM : nMid ≤ (incMixDims s.1 s.2).AB ^ t * (incMixDims s.1 s.2).ABU ^ t)
    (hRw : nRow ≤ (incMixDims s.1 s.2).AC ^ t * (incMixDims s.1 s.2).CU ^ t) :
    Sr2lbmSz (sr2lbnSz s K0 N R I J Q) R I J Q nP nPv nOut nE nBin nMid nRow t
      (incMixDims s.1 s.2) := by
  set D := incMixDims s.1 s.2 with hD
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hpos
  set T := sr2lbnT K0 N with hT
  have a1 := sr2lbn_pw (a := D.BC) ht
  have a2 := sr2lbn_pw (a := D.AB) ht
  have a3 := sr2lbn_pw (a := D.AC) ht
  have a4 := sr2lbn_pw (a := D.ACU) ht
  have a5 := sr2lbn_pw (a := D.ABU) ht
  have a6 := sr2lbn_pw (a := D.CU) ht
  have tT : t ≤ (D.BC + 1) ^ T := by
    have : T < 2 ^ T := Nat.lt_two_pow_self
    have : 2 ^ T ≤ (D.BC + 1) ^ T := Nat.pow_le_pow_left (by omega) T
    omega
  have m1 : R * nPv ≤ R * N ^ K0 := Nat.mul_le_mul_left _ hPv
  have m2 : nE * nP ≤ R * I * Q * (J + 1) := by
    calc nE * nP ≤ (R * (I * Q)) * (J + 1) := Nat.mul_le_mul hE hnP
      _ = R * I * Q * (J + 1) := by ring
  have m2' : nE ≤ R * I * Q := by rw [Nat.mul_assoc R I Q]; exact hE
  have m3 : R * nP ≤ R * (J + 1) := Nat.mul_le_mul_left _ hnP
  have m4 : nMid ≤ (D.AB + 1) ^ T * (D.ABU + 1) ^ T := hM.trans (Nat.mul_le_mul a2 a5)
  have m5 : nRow ≤ (D.AC + 1) ^ T * (D.CU + 1) ^ T := hRw.trans (Nat.mul_le_mul a3 a6)
  have m6 : D.AB ^ t * D.AC ^ t * D.ACU ^ t * D.ABU ^ t * (2 * Q) ≤
      (D.AB + 1) ^ T * (D.AC + 1) ^ T * (D.ACU + 1) ^ T * (D.ABU + 1) ^ T * (2 * Q) := by gcongr
  have m7 : D.BC ^ t * D.AB ^ t * D.ABU ^ t * (2 * Q) ≤
      (D.BC + 1) ^ T * (D.AB + 1) ^ T * (D.ABU + 1) ^ T * (2 * Q) := by gcongr
  have m8 : D.BC ^ t * D.AC ^ t * D.ACU ^ t * D.CU ^ t * (4 * Q - 1) ≤
      (D.BC + 1) ^ T * (D.AC + 1) ^ T * (D.ACU + 1) ^ T * (D.CU + 1) ^ T * (4 * Q) := by
    gcongr; omega
  have m9 : nBin ≤ N ^ K0 * (D.ACU + 1) ^ T := hB.trans (Nat.mul_le_mul hO a4)
  have hS : sr2lbnSz s K0 N R I J Q =
      R * N ^ K0 + R * I * Q * (J + 1) + R * I * Q + N ^ K0 + R * J + R * (J + 1) + R + I * J +
        J * J + R * J * J + J + Q + D.ACU * D.ABU * D.CU +
        (D.BC + D.AB + D.AC + D.ACU + D.ABU + D.CU) +
        ((D.BC + 1) ^ T + (D.AB + 1) ^ T + (D.AC + 1) ^ T + (D.ACU + 1) ^ T + (D.ABU + 1) ^ T +
          (D.CU + 1) ^ T) +
        (D.AB + 1) ^ T * (D.ABU + 1) ^ T + (D.AC + 1) ^ T * (D.CU + 1) ^ T +
        (D.AB + 1) ^ T * (D.AC + 1) ^ T * (D.ACU + 1) ^ T * (D.ABU + 1) ^ T * (2 * Q) +
        (D.BC + 1) ^ T * (D.AB + 1) ^ T * (D.ABU + 1) ^ T * (2 * Q) +
        (D.BC + 1) ^ T * (D.AC + 1) ^ T * (D.ACU + 1) ^ T * (D.CU + 1) ^ T * (4 * Q) +
        N ^ K0 * (D.ACU + 1) ^ T + 10 := rfl
  rw [hS]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega⟩

/-! ## Bucket values -/

theorem sr2lbm_val {numR numI numJ w nP nPv : ℕ} (hPv : nP ≤ nPv)
    (inst : SrListInst numR numI numJ w) {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nPv) (ξ : ℕ → ZMod (2 ^ w)) (v : Fin numR)
    (p : ℕ) (h1 : csr.eOff v.val ≤ p) (h2 : p < csr.eOff (v.val + 1)) (a : Fin nP) :
    sr2lbVal (le_refl nP) inst csr π (sr2lbRestrF hPv F) ξ (sr2lbRowOf csr) (p * nP + a.val) =
      ((((sr2stCnt inst π v (csr.eI p) (csr.eD p) a +
        (sr2lcFor inst (fun j => Fin.castLE hPv (π j)) F ξ v (csr.eI p) (csr.eD p)
          (Fin.castLE hPv a)).card : ℕ) : ℤ)),
        (((sr2stSum inst π v (csr.eI p) (csr.eD p) a +
          ∑ q ∈ sr2lcFor inst (fun j => Fin.castLE hPv (π j)) F ξ v (csr.eI p) (csr.eD p)
            (Fin.castLE hPv a), q.2.1.val : ℕ) : ℤ))) := by
  have hnP : 0 < nP := lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have hx1 : (p * nP + a.val) / nP = p := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hnP, Nat.div_eq_of_lt a.isLt, zero_add]
  have hx2 : (p * nP + a.val) % nP = a.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
  have hrb : sr2lbRowOf csr p = v.val := sr2lbRowOf_eq csr v.isLt h1 h2
  have hv : sr2lbRowOf csr ((p * nP + a.val) / nP) < numR ∧ (p * nP + a.val) % nP < nP := by
    rw [hx1, hrb, hx2]; exact ⟨v.isLt, a.isLt⟩
  unfold sr2lbVal
  rw [dite_cond_eq_true (eq_true hv)]
  have e1 : (⟨sr2lbRowOf csr ((p * nP + a.val) / nP), hv.1⟩ : Fin numR) = v :=
    Fin.ext (by simp only [hx1, hrb])
  have e2 : (⟨(p * nP + a.val) % nP, hv.2⟩ : Fin nP) = a := Fin.ext hx2
  rw [e1, e2, hx1, sr2lbRestrF_for]

/-- The post of `sr2lcmD_bins`. -/
def Sr2lbmPost {numR numI numJ w nP nPv : ℕ} (lim : Limits) (hPv : nP ≤ nPv)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nPv) (ξ : ℕ → ZMod (2 ^ w))
    (BUCKETS BASE : ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∀ (v : Fin numR) (p : ℕ), csr.eOff v.val ≤ p → p < csr.eOff (v.val + 1) →
    ∀ a : Fin nP, Sr2Buckets μ' BUCKETS nP p a.val
      ((sr2stCnt inst π v (csr.eI p) (csr.eD p) a +
        (sr2lcFor inst (fun j => Fin.castLE hPv (π j)) F ξ v (csr.eI p) (csr.eD p)
          (Fin.castLE hPv a)).card : ℕ) : ℤ)
      ((sr2stSum inst π v (csr.eI p) (csr.eD p) a +
        ∑ q ∈ sr2lcFor inst (fun j => Fin.castLE hPv (π j)) F ξ v (csr.eI p)
          (csr.eD p) (Fin.castLE hPv a), q.2.1.val : ℕ) : ℤ)) ∧
  (∀ p < csr.eOff numR, ∀ a : Fin nP,
    μ' (BUCKETS + 3 * (p * nP + a.val) + 1) ≤ lim.word ∧
      μ' (BUCKETS + 3 * (p * nP + a.val) + 2) ≤ lim.word) ∧
  ∀ a < BASE, (a < BUCKETS ∨ BUCKETS + 3 * (csr.eOff numR * nP) ≤ a) → μ' a = μ a

theorem sr2lbm_xlt {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) {nP p : ℕ} (a : Fin nP) (hp : p < csr.eOff numR) :
    p * nP + a.val < csr.eOff numR * nP := by
  have h1 : (p + 1) * nP ≤ csr.eOff numR * nP := Nat.mul_le_mul_right _ hp
  have h2 := a.isLt
  rw [Nat.add_mul, one_mul] at h1
  omega

theorem sr2lbm_post_core {numR numI numJ w nP nPv : ℕ} {lim : Limits} (hPv : nP ≤ nPv)
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nPv) (ξ : ℕ → ZMod (2 ^ w))
    {BUCKETS BASE : ℕ} {μ' : ℕ → ℤ}
    (hw1 : ((numJ + numR * numJ : ℕ) : ℤ) ≤ lim.word)
    (hw2 : ((numJ * numJ + numR * numJ * numJ : ℕ) : ℤ) ≤ lim.word)
    (h : (∀ x < csr.eOff numR * nP,
          μ' (BUCKETS + 3 * x) = ((x / nP : ℕ) : ℤ) ∧
          μ' (BUCKETS + 3 * x + 1) =
            (sr2lbVal (le_refl nP) inst csr π (sr2lbRestrF hPv F) ξ (sr2lbRowOf csr) x).1 ∧
          μ' (BUCKETS + 3 * x + 2) =
            (sr2lbVal (le_refl nP) inst csr π (sr2lbRestrF hPv F) ξ (sr2lbRowOf csr) x).2) ∧
        ∀ a < BASE, (a < BUCKETS ∨ BUCKETS + 3 * (csr.eOff numR * nP) ≤ a) → μ' a = μ a) :
    Sr2lbmPost lim hPv inst μ csr π F ξ BUCKETS BASE μ' := by
  refine ⟨fun v p h1 h2 a => ?_, fun p hp a => ?_, h.2⟩
  · have hp : p < csr.eOff numR :=
      lt_of_lt_of_le h2 (sr2lb_eOff_mono csr (show v.val + 1 ≤ numR from v.isLt) le_rfl)
    obtain ⟨q0, q1, q2⟩ := h.1 _ (sr2lbm_xlt csr a hp)
    have hnP : 0 < nP := lt_of_le_of_lt (Nat.zero_le _) a.isLt
    have hx1 : (p * nP + a.val) / nP = p := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hnP, Nat.div_eq_of_lt a.isLt, zero_add]
    have hv := sr2lbm_val hPv inst csr π F ξ v p h1 h2 a
    refine ⟨?_, ?_, ?_⟩
    · rw [q0, hx1]
    · rw [q1, hv]
    · rw [q2, hv]
  · obtain ⟨-, q1, q2⟩ := h.1 _ (sr2lbm_xlt csr a hp)
    have hb := sr2lbVal_bd (le_refl nP) inst csr π (sr2lbRestrF hPv F) ξ (sr2lbRowOf csr)
      (p * nP + a.val)
    rw [q1, q2]
    exact ⟨hb.2.1.trans hw1, hb.2.2.2.trans hw2⟩

theorem sr2lbm_post_exit {menu : List (List IncFactor × ℕ)} {numR numI numJ w nP nPv : ℕ}
    {lim : Limits} (hPv : nP ≤ nPv) {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nPv)
    (ξ : ℕ → ZMod (2 ^ w)) (BUCKETS BASE : ℕ)
    (hF : Sr2lcFrameOK menu inst (fun j => Fin.castLE hPv (π j)) F)
    (h : F.nOut = 0 ∨ nP = 0) : Sr2lbmPost lim hPv inst μ csr π F ξ BUCKETS BASE μ := by
  have hno : ∀ (v : Fin numR) (a : Fin nP), False := fun v a => by
    rcases h with h | h
    · have hb := hF.nBin
      rw [h, zero_mul] at hb
      have := (F.bin (v, Fin.castLE hPv a)).isLt
      omega
    · have := a.isLt; omega
  refine ⟨fun v p _ _ a => (hno v a).elim, fun p hp a => ?_, fun _ _ _ => rfl⟩
  have hR : 0 < numR := by
    rcases Nat.eq_zero_or_pos numR with h0 | h0
    · subst h0; rw [csr.heOff_zero] at hp; omega
    · exact h0
  exact (hno ⟨0, hR⟩ a).elim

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
# Shared-rows 2.8532298, outer-bin loop: the run of the main procedure (`ModSr2LayCoreRamBinsMainE`)
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

/-- The bound of the main body's time. -/
def sr2lbmTime (len : ℕ) (D : ShareDims) (t numR numJ w nE nP nOut tIP : ℕ) : ℕ :=
  sr2lbmRestT len D t (5000 * sr2lbtBase numR numJ w nE nP nOut +
    2000 * (nOut + 1) * incSize D t (2 * 2 ^ w) + nOut * tIP) + 20

theorem sr2lbm_midEnd {numR numJ MID FEND : ℕ} (h : ∀ (v : Fin numR) (j : Fin numJ),
    MID + v.val * numJ + j.val < FEND) (h0 : numR * numJ ≠ 0) : MID + numR * numJ ≤ FEND := by
  obtain ⟨r, rfl⟩ : ∃ r, numR = r + 1 := ⟨numR - 1, by
    rcases Nat.eq_zero_or_pos numR with h1 | h1
    · subst h1; simp at h0
    · omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, numJ = j + 1 := ⟨numJ - 1, by
    rcases Nat.eq_zero_or_pos numJ with h1 | h1
    · subst h1; simp at h0
    · omega⟩
  have := h ⟨r, by omega⟩ ⟨j, by omega⟩
  simp only at this
  have e : (r + 1) * (j + 1) = r * (j + 1) + j + 1 := by ring
  rw [e]; omega

/-- The post of the core procedure. -/
def Sr2lbmCorePost {numR numI numJ w nP nPv : ℕ} (hPv : nP ≤ nPv)
    (inst : SrListInst numR numI numJ w) {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nPv) (ξ : ℕ → ZMod (2 ^ w))
    (BK BASE : ℕ) (μ : ℕ → ℤ) (_r : ℤ) (m : ℕ → ℤ) : Prop :=
  (∀ x < csr.eOff numR * nP,
      m (BK + 3 * x) = ((x / nP : ℕ) : ℤ) ∧
      m (BK + 3 * x + 1) =
        (sr2lbVal (le_refl nP) inst csr π (sr2lbRestrF hPv F) ξ (sr2lbRowOf csr) x).1 ∧
      m (BK + 3 * x + 2) =
        (sr2lbVal (le_refl nP) inst csr π (sr2lbRestrF hPv F) ξ (sr2lbRowOf csr) x).2) ∧
    ∀ a < BASE, (a < BK ∨ BK + 3 * (csr.eOff numR * nP) ≤ a) → m a = μ a

theorem sr2lbm_ite (n x : ℕ) :
    (0 < n ∧ (if n = 0 then 0 else x) = x) ∨ (n = 0 ∧ (if n = 0 then 0 else x) = 0) := by
  by_cases h : n = 0
  · right; simp [h]
  · left; simp [h]; omega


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
# Shared-rows 2.8532298: one product per outer bin, the bucket writes (`ModSr2LayCoreRamBinsMain`)

Program `P_IP ++ sr2lbmBodies`: the product native
`P_IP` (from `IncProdRate menu`), then the loop, bin step, kernels, the cyclic product call and its
pack helpers (`sr2lb_callSub`), the core procedure (`sr2lbCoreBody`) and the main body
`sr2lbmBody` (entry `L + 16`). Run: `sr2lbm_run` (ModSr2LayCoreRamBinsMainE). Time:
`sr2lbm_time_le` here. Need: `sr2lbNeed` (`sr2lbNeed_poly`).

Modules, in dependency order: MainA (pow loops, entry chain, prefix sums), MainV (values, ctx,
program), MainB (header, sizes), MainC (rest and body runs), Time (core time), Need, MainD (size
bounds, bucket conversion, posts), MainE (the run), and this file.
-/

namespace APSPResearch.Modular.SharedRows

open Light ThreeSumApsp

/-- The procedures after the native (entry `L + 16`; pack helpers from `L + 17`). -/
def sr2lbmBodies (menu : List (List IncFactor × ℕ)) (L iIP : ℕ) (packBody : ℕ → Stmt)
    (helpers : List Stmt) : List Stmt :=
  [sr2lbLoopBody (L + 1), sr2lbBinBody (L + 2) (L + 3) (L + 4) (L + 5) (L + 6), sr2lbGather,
    sr2lbFill, sr2lbDecode, srCyclicMenuCallBody (L + 7) iIP (L + 8), sr2lbScatter,
    packBody (L + 17), srExtractCyclicZBody, srDivModTabBody, sr2lbKeyQ, sr2lbCopy, sr2lbReadBlk,
    sr2lbKeyD, countSortBody,
    sr2lbCoreBody (L + 9) (L + 10) (L + 2) (L + 11) (L + 12) (L + 13) (L + 14) L,
    sr2lbmBody menu (L + 15)] ++ helpers

theorem sr2lbm_get {P0 B R : Program} {k : ℕ} {b : Stmt} (h : B[k]? = some b) :
    (P0 ++ (B ++ R))[P0.length + k]? = some b := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.getElem?_append_left hk]; exact h

/-- The time bound in `ℕ`, when the body does not exit. -/
theorem sr2lbm_time_le (len : ℕ) (D : ShareDims) (t numR numJ w nE nP nPv nOut tIP W : ℕ)
    (hpos : 0 < D.BC ∧ 0 < D.AB ∧ 0 < D.AC ∧ 0 < D.ACU ∧ 0 < D.ABU ∧ 0 < D.CU)
    (hP : 1 ≤ nP) (hPv : nP ≤ nPv) (hO : 1 ≤ nOut)
    (hW : (nE + 1) * (nPv + 1) + numR * (numJ + nPv) + nOut +
      (w + 1) * 2 ^ w * (numR * numJ) ≤ W) :
    sr2lbmTime len D t numR numJ w nE nP nOut tIP ≤
      100000 * (W + nOut * incSize D t (2 * 2 ^ w)) +
        5 * len * (nOut * incSize D t (2 * 2 ^ w)) + nOut * tIP := by
  have hblk := sr2lbt_blkT (w := w) D t hpos
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpos
  set I := incSize D t (2 * 2 ^ w) with hI
  have hI1 : 1 ≤ I := by
    have : 1 ≤ D.ACU * D.ABU * D.CU := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [hI]; unfold incSize; omega
  have hX : I ≤ nOut * I := Nat.le_mul_of_pos_left _ hO
  have hX1 : 1 ≤ nOut * I := le_trans hI1 hX
  have hlen : 5 * len ≤ 5 * len * (nOut * I) := Nat.le_mul_of_pos_right _ hX1
  have r1 : numR ≤ numR * (numJ + nPv) := Nat.le_mul_of_pos_right _ (by omega)
  have r2 : nE * nP ≤ (nE + 1) * (nPv + 1) := Nat.mul_le_mul (by omega) (by omega)
  have r3 : nE ≤ (nE + 1) * (nPv + 1) := by
    have := Nat.le_mul_of_pos_right (nE + 1) (show 0 < nPv + 1 by omega); omega
  have r4 : numR * nP ≤ numR * (numJ + nPv) := Nat.mul_le_mul_left _ (by omega)
  have r5 : numR * numJ * 2 ^ w ≤ (w + 1) * 2 ^ w * (numR * numJ) := by
    calc numR * numJ * 2 ^ w = 1 * 2 ^ w * (numR * numJ) := by ring
      _ ≤ (w + 1) * 2 ^ w * (numR * numJ) := by gcongr; omega
  have r6 : numR * numJ ≤ numR * numJ * 2 ^ w := Nat.le_mul_of_pos_right _ (by positivity)
  have e1 : numR * numJ * (2 ^ w + 1) = numR * numJ * 2 ^ w + numR * numJ := by ring
  have e2 : 2000 * (nOut + 1) * I = 2000 * (nOut * I) + 2000 * I := by ring
  unfold sr2lbmTime sr2lbmRestT sr2lbtBase
  rw [e1, ← hI, e2]
  omega

theorem sr2lbm_sum_mem {α : Type} {l : List α} {a : α} (f : α → ℕ) (h : a ∈ l) :
    f a ≤ (l.map f).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem h)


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
# Projected visible kind RAM: the parts from the components (`ModSr2LayVisKindProjRamAsm`)

Prefix `sr2lvkpa`. From the λ program (`Sr2LamImpl`, unpacked by `sr2lvkdk_lam`) and the four
packages `Sr2lvkpaPkg` (ModSr2LayVisKindProjRamAsmStubs), `sr2lvkpaParts` builds, for every
`0 < η ≤ σ²/16`, the parts `Sr2lkrwParts S L (sr2lvkpMenu L W) η (sr2lvkpFam S L W η)`:

* program `sr2lvkprmP L W η m Pl il Cs` with `Cs = pe ++ wFrame ++ wEdges ++ wTups` (the package
  codes, in this order, from `|Pl| + 5`);
* `iPar = |Pl| + 3`, `iDm = |Pl| + 4`, `iPe = |Pl| + 5`, the other consumers after the pe code;
* `np = sr2lvkprpNp L.nb`, `parOf = sr2lvkpRamPar S L W η`, `needP = sr2lvkprqNeed …`,
  `Tpar = sr2lvkprqT`, `Tdm = 40`, `c = 4 + Σ c0`, `d = Σ d0`, `needC` the sum of the package
  needs.

The cost is in ModSr2LayVisKindProjRamCost.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Needs -/

/-- The sum of two needs. -/
def sr2lvkpaAdd (a b : Need) : Need := ⟨a.word + b.word, a.cells + b.cells, a.depth + b.depth⟩

theorem sr2lvkpa_ok_left {a b : Need} {lim : Limits} {fr dp : ℕ}
    (h : (sr2lvkpaAdd a b).Ok lim fr dp) : a.Ok lim fr dp :=
  h.mono (by simp [sr2lvkpaAdd]) (by simp [sr2lvkpaAdd]) (by simp [sr2lvkpaAdd])

theorem sr2lvkpa_ok_right {a b : Need} {lim : Limits} {fr dp : ℕ}
    (h : (sr2lvkpaAdd a b).Ok lim fr dp) : b.Ok lim fr dp :=
  h.mono (by simp [sr2lvkpaAdd]) (by simp [sr2lvkpaAdd]) (by simp [sr2lvkpaAdd])

theorem sr2lvkpa_pb_le {s k s' k' : ℕ} (hs : s ≤ s') (hk : k ≤ k') (ps : List ℕ) :
    polyBound s k ps ≤ polyBound s' k' ps := by
  have hU1 : 1 ≤ (ps.map (· + 1)).prod := by
    have := Light.one_le_polyBound 0 1 ps; simpa [polyBound] using this
  unfold polyBound
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hs) (Nat.pow_le_pow_right hU1 hk)

theorem sr2lvkpa_poly_add {f g : List ℕ → Need} (hf : PolyNeedN f) (hg : PolyNeedN g) :
    PolyNeedN fun ps => sr2lvkpaAdd (f ps) (g ps) := by
  obtain ⟨s1, k1, h1⟩ := hf
  obtain ⟨s2, k2, h2⟩ := hg
  refine ⟨s1 + s2 + 1, k1 + k2, fun ps => ?_⟩
  have e1 := sr2lvkpa_pb_le (show s1 ≤ s1 + s2 by omega) (show k1 ≤ k1 + k2 by omega) ps
  have e2 := sr2lvkpa_pb_le (show s2 ≤ s1 + s2 by omega) (show k2 ≤ k1 + k2 by omega) ps
  have e4 : polyBound (s1 + s2 + 1) (k1 + k2) ps = 2 * polyBound (s1 + s2) (k1 + k2) ps := by
    unfold polyBound; rw [pow_succ]; ring
  obtain ⟨a1, a2, a3⟩ := h1 ps
  obtain ⟨b1, b2, b3⟩ := h2 ps
  simp only [sr2lvkpaAdd]
  refine ⟨by omega, by omega, by omega⟩

/-! ## 2. Code placement -/

theorem sr2lvkpa_at (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (m : ℕ) (Pl : Program)
    (il : ℕ) (A code B R : Program) :
    ∀ j < code.length,
      (sr2lvkprmP L W η m Pl il (A ++ code ++ B) ++ R)[Pl.length + 5 + A.length + j]? =
        code[j]? := by
  intro j hj
  rw [Nat.add_assoc, sr2lvkprm_get_cs L W η m Pl il _ R _ (by simp; omega),
    List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

/-! ## 3. The inputs and the parts -/

/-- **The components** of the projected parts at `(S, L, W)` and arity `m`. -/
structure Sr2lvkpaIn (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (m : ℕ) where
  Pl : Program
  il : ℕ
  CL : ℕ
  KL : ℕ
  needL : List ℕ → Need
  hpl : PolyNeedN needL
  hlam : Sr2lvkdkLam S L m Pl il CL KL needL
  QP : Sr2lvkpaPkg S L W (sr2lvkpaPeF S L W) (Sr2lvkpaPeCost S L W)
  QF : Sr2lvkpaPkg S L W (sr2lvkpaFrF S L W) (Sr2lvkpaCost S L W)
  QE : Sr2lvkpaPkg S L W (sr2lvkpaEdF S L W) (Sr2lvkpaCost S L W)
  QT : Sr2lvkpaPkg S L W (sr2lvkpaTuF S L W) (Sr2lvkpaCost S L W)

namespace Sr2lvkpaIn

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {m : ℕ}
  (I : Sr2lvkpaIn S L W m)

/-- Base of the pe code. -/
def b0 : ℕ := I.Pl.length + 5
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
noncomputable def P (η : ℚ) : Program := sr2lvkprmP L W η m I.Pl I.il (I.Cs η)

/-- The consumer need. -/
def needC (η : ℚ) (ps : List ℕ) : Need :=
  sr2lvkpaAdd (sr2lvkpaAdd (I.QP.need η ps) (I.QF.need η ps))
    (sr2lvkpaAdd (I.QE.need η ps) (I.QT.need η ps))

/-- The output-bound constants. -/
def c (η : ℚ) : ℕ := 4 + I.QP.c0 η + I.QF.c0 η + I.QE.c0 η + I.QT.c0 η
def d (η : ℚ) : ℕ := I.QP.d0 η + I.QF.d0 η + I.QE.d0 η + I.QT.d0 η

theorem atP0 (η : ℚ) : ∀ j < (I.cP η).length, (I.P η)[I.b0 + j]? = (I.cP η)[j]? := by
  intro j hj
  have h := sr2lvkpa_at L W η m I.Pl I.il [] (I.cP η) (I.cF η ++ I.cE η ++ I.cT η) [] j hj
  simp only [List.nil_append, List.length_nil, Nat.add_zero, List.append_nil] at h
  unfold P Cs b0
  simpa [List.append_assoc] using h

theorem atF0 (η : ℚ) : ∀ j < (I.cF η).length, (I.P η)[I.b1 η + j]? = (I.cF η)[j]? := by
  intro j hj
  have h := sr2lvkpa_at L W η m I.Pl I.il (I.cP η) (I.cF η) (I.cE η ++ I.cT η) [] j hj
  simp only [List.append_nil] at h
  unfold P Cs b1 b0
  simpa [List.append_assoc] using h

theorem atE0 (η : ℚ) : ∀ j < (I.cE η).length, (I.P η)[I.b2 η + j]? = (I.cE η)[j]? := by
  intro j hj
  have h := sr2lvkpa_at L W η m I.Pl I.il (I.cP η ++ I.cF η) (I.cE η) (I.cT η) [] j hj
  simp only [List.length_append, List.append_nil] at h
  unfold P Cs b2 b1 b0
  simpa [List.append_assoc, Nat.add_assoc] using h

theorem atT0 (η : ℚ) : ∀ j < (I.cT η).length, (I.P η)[I.b3 η + j]? = (I.cT η)[j]? := by
  intro j hj
  have h := sr2lvkpa_at L W η m I.Pl I.il (I.cP η ++ I.cF η ++ I.cE η) (I.cT η) [] [] j hj
  simp only [List.length_append, List.append_nil] at h
  unfold P Cs b3 b2 b1 b0
  simpa [List.append_assoc, Nat.add_assoc] using h

theorem c_le_P (η : ℚ) : I.QP.c0 η ≤ I.c η := by unfold c; omega
theorem c_le_F (η : ℚ) : I.QF.c0 η ≤ I.c η := by unfold c; omega
theorem c_le_E (η : ℚ) : I.QE.c0 η ≤ I.c η := by unfold c; omega
theorem c_le_T (η : ℚ) : I.QT.c0 η ≤ I.c η := by unfold c; omega
theorem d_le_P (η : ℚ) : I.QP.d0 η ≤ I.d η := by unfold d; omega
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

end Sr2lvkpaIn

/-! ## 4. Need and threshold conversions of the contracts -/

section Conv

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ} {P : Program}
  {i np c d : ℕ} {parOf : ℕ → List ℕ → List ℤ} {needA needB : List ℕ → Need}
  {T : ℕ → List ℕ → ℕ} {N0 N1 : ℕ}

theorem sr2lvkpa_pe_conv (h : Sr2lvkpaPe S L W η P i np c d parOf needA T N0)
    (hle : ∀ ps lim fr dp, (needB ps).Ok lim fr dp → (needA ps).Ok lim fr dp) (hN : N0 ≤ N1) :
    Sr2lvkpaPe S L W η P i np c d parOf needB T N1 := by
  intro R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR BASE pre h0 h1 h2 h3 h4 h5
    h6 h7
  exact h R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR BASE pre (hN.trans h0)
    h1 h2 h3 h4 h5 h6 (hle _ _ _ _ h7)

theorem sr2lvkpa_fr_conv (h : Sr2lvkpaWFrame S L W η P i np c d parOf needA T N0)
    (hle : ∀ ps lim fr dp, (needB ps).Ok lim fr dp → (needA ps).Ok lim fr dp) (hN : N0 ≤ N1) :
    Sr2lvkpaWFrame S L W η P i np c d parOf needB T N1 := by
  intro R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUT φ h0 h1 h2 h3 h4 h5 h6
  exact h R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUT φ (hN.trans h0) h1 h2
    h3 h4 h5 (hle _ _ _ _ h6)

theorem sr2lvkpa_ed_conv (h : Sr2lvkpaWEdges S L W η P i np c d parOf needA T N0)
    (hle : ∀ ps lim fr dp, (needB ps).Ok lim fr dp → (needA ps).Ok lim fr dp) (hN : N0 ≤ N1) :
    Sr2lvkpaWEdges S L W η P i np c d parOf needB T N1 := by
  intro R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUTC EDG φ h0 h1 h2 h3 h4 h5
    h6 h7
  exact h R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR OUTC EDG φ (hN.trans h0)
    h1 h2 h3 h4 h5 h6 (hle _ _ _ _ h7)

theorem sr2lvkpa_tu_conv (h : Sr2lvkpaWTups S L W η P i np c d parOf needA T N0)
    (hle : ∀ ps lim fr dp, (needB ps).Ok lim fr dp → (needA ps).Ok lim fr dp) (hN : N0 ≤ N1) :
    Sr2lvkpaWTups S L W η P i np c d parOf needB T N1 := by
  intro R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR PH TUP φ ξ h0 h1 h2 h3 h4
    h5 h6 h7 h8
  exact h R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR PH TUP φ ξ (hN.trans h0)
    h1 h2 h3 h4 h5 h6 h7 (hle _ _ _ _ h8)

end Conv

/-! ## 5. The parts -/

/-- The common threshold of the four packages. -/
def sr2lvkpaN0 {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {m : ℕ}
    (I : Sr2lvkpaIn S L W m) (η : ℚ) : ℕ :=
  max (max (I.QP.N0 η) (I.QF.N0 η)) (max (I.QE.N0 η) (I.QT.N0 η))

/-- **The parts of the projected kind** at `0 < η ≤ σ²/16`. -/
noncomputable def sr2lvkpaParts {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {W : Fin L.nb → Sr2VisWord} {m : ℕ} (har : Sr2Arity S m) (I : Sr2lvkpaIn S L W m) (η : ℚ)
    (hη : 0 < η) (hηm : η ≤ sr2LSlack ^ 2 / 16) :
    Sr2lkrwParts S L (sr2lvkpMenu L W) η (sr2lvkpFam S L W η) where
  P := I.P η
  iPar := I.Pl.length + 3
  iDm := I.Pl.length + 4
  iPe := I.b0
  iFr := I.b1 η
  iEd := I.b2 η
  iTu := I.b3 η
  N0 := sr2lvkpaN0 I η
  np := sr2lvkprpNp L.nb
  parOf := sr2lvkpRamPar S L W η
  c := I.c η
  d := I.d η
  needP := sr2lvkprqNeed L W η I.KL I.needL (sr2lvkproVeng L W η)
  needC := I.needC η
  hneedP := sr2lvkprn_need_poly L W hη.le I.KL I.hpl
  hneedC := sr2lvkpa_poly_add (sr2lvkpa_poly_add (I.QP.hneed η hη) (I.QF.hneed η hη))
    (sr2lvkpa_poly_add (I.QE.hneed η hη) (I.QT.hneed η hη))
  Tpar := sr2lvkprqT L W η m I.CL I.KL
  Tdm _ _ := 40
  Tpe := I.QP.T η
  Tfr := I.QF.T η
  Ted := I.QE.T η
  Ttu := I.QT.T η
  par := fun R lim dp N es μ PB hdom hneed =>
    sr2lvkprm_par hL W hη.le har I.hlam (I.Cs η) R lim dp N es μ PB hdom hneed
  dims := fun R lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS OUT _hN0 hpre hseg hneed =>
    sr2lvkprm_dims W har I.Pl I.il (I.Cs η) R
      (fun N numR numI numJ w => sr2lkrwBnd (I.c η) (I.d η) (sr2lkrwPs N numR numI numJ w))
      (I.bnd_ge η) (I.needC η) lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS OUT hpre
      hseg hneed
  pe := sr2lvkpa_pe_conv (I.QP.meets η (I.P η) I.b0 hη hηm (I.atP0 η) (I.c η) (I.d η)
      (I.c_le_P η) (I.d_le_P η)) (fun _ _ _ _ h => sr2lvkpa_ok_left (sr2lvkpa_ok_left h))
      ((le_max_left _ _).trans (le_max_left _ _))
  wFrame := sr2lvkpa_fr_conv (I.QF.meets η (I.P η) (I.b1 η) hη hηm (I.atF0 η) (I.c η) (I.d η)
      (I.c_le_F η) (I.d_le_F η)) (fun _ _ _ _ h => sr2lvkpa_ok_right (sr2lvkpa_ok_left h))
      ((le_max_right _ _).trans (le_max_left _ _))
  wEdges := sr2lvkpa_ed_conv (I.QE.meets η (I.P η) (I.b2 η) hη hηm (I.atE0 η) (I.c η) (I.d η)
      (I.c_le_E η) (I.d_le_E η)) (fun _ _ _ _ h => sr2lvkpa_ok_left (sr2lvkpa_ok_right h))
      ((le_max_left _ _).trans (le_max_right _ _))
  wTups := sr2lvkpa_tu_conv (I.QT.meets η (I.P η) (I.b3 η) hη hηm (I.atT0 η) (I.c η) (I.d η)
      (I.c_le_T η) (I.d_le_T η)) (fun _ _ _ _ h => sr2lvkpa_ok_right (sr2lvkpa_ok_right h))
      ((le_max_right _ _).trans (le_max_right _ _))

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
# Projected visible kind RAM: the cost of the parts (`ModSr2LayVisKindProjRamCost`)

Prefix `sr2lvkpac`. The cost field of `Sr2lvkpRam` for the kind procedures of `sr2lvkpaParts`:
`nd · rad · (Tpe' + 1) + Tdm' + Tfr' + Ted' + Ttu' ≤ sr2lcPow C K N (F − d + kη η)`, where
`X' = Tpar + X + 12 d + 2 m + O(1)` (`Sr2lkrwParts.kindRam`). With `X = nd·rad·(Tpe+1) + 1`
(pe package cost) and `Y = 5 (Tpar + c)` (polylog, `sr2lvkpa_tpar`) the pe and dims terms are
`≤ X · Y`; the other consumers are their package costs.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lvkpac_mul {N : ℕ} (hN : 1 ≤ N) (C1 C2 : ℝ) (K1 K2 : ℕ) (r1 r2 : ℚ) :
    sr2lcPow C1 K1 N r1 * sr2lcPow C2 K2 N r2 = sr2lcPow (C1 * C2) (K1 + K2) N (r1 + r2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold sr2lcPow
  rw [Rat.cast_add, Real.rpow_add hN0, pow_add]
  ring

theorem sr2lvkpac_le {N : ℕ} (hN : 1 ≤ N) {C C' : ℝ} (hC : 0 ≤ C) (hCC : C ≤ C') {K K' : ℕ}
    (hK : K ≤ K') {r : ℚ} : sr2lcPow C K N r ≤ sr2lcPow C' K' N r := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 1 ≤ Real.log (N : ℝ) + 1 := by have := Real.log_nonneg hN1; linarith
  unfold sr2lcPow
  have hp : (Real.log (N : ℝ) + 1) ^ K ≤ (Real.log (N : ℝ) + 1) ^ K' := pow_le_pow_right₀ hx hK
  have hq : 0 ≤ (N : ℝ) ^ ((r : ℚ) : ℝ) := by positivity
  have hp0 : 0 ≤ (Real.log (N : ℝ) + 1) ^ K := by positivity
  have := mul_le_mul hCC hp hp0 (hC.trans hCC)
  exact mul_le_mul_of_nonneg_right this hq

theorem sr2lvkpac_nat (ND TP TE A B C D m : ℕ) :
    ND * (TP + TE + 12 * D + 2 * m + 3 + 30 + 1) + (TP + 40 + 12 * D + 2 * m + 1 + 30) +
      (TP + A + 12 * D + 2 * m + 2 + 30) + (TP + B + 12 * D + 2 * m + 3 + 30) +
      (TP + C + 12 * D + 2 * m + 3 + 30) ≤
      5 * ((ND * (TE + 1) + 1) * (TP + (12 * D + 2 * m + 73))) + A + B + C := by
  obtain ⟨c, hc⟩ : ∃ c, c = 12 * D + 2 * m + 73 := ⟨_, rfl⟩
  rw [← hc]
  have e1 : TP + TE + 12 * D + 2 * m + 3 + 30 + 1 ≤ (TE + 1) * (TP + c) := by
    have : (TE + 1) * (TP + c) = TE * (TP + c) + (TP + c) := by ring
    have : TE ≤ TE * (TP + c) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have e2 : ND * (TP + TE + 12 * D + 2 * m + 3 + 30 + 1) ≤ ND * (TE + 1) * (TP + c) := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ e1
  have e3 : (ND * (TE + 1) + 1) * (TP + c) = ND * (TE + 1) * (TP + c) + (TP + c) := by ring
  rw [e3]
  generalize ND * (TP + TE + 12 * D + 2 * m + 3 + 30 + 1) = x at e2 ⊢
  generalize ND * (TE + 1) * (TP + c) = y at e2 ⊢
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
# Projected visible kind RAM, pe: the cylinder pair sums of the local factor
(`ModSr2LayVisKindProjRamPeTq`)

Prefix `sr2vpe`. The local factor `sr2lvkpTq` is the dense factor `sr2lvkpzxD` (low `Gd.Bt`
bits; ModSr2LayVisKindProjRestPeFacX) times the projected cell factors. Over the cylinders of
two tags, with words `x = x₁ + 2^{Bd} x₂`:

* **`sr2vpe_PP_cast`**: `PP x₂ y₂ = 2^{EP} · Π_cells (cell factor)` (ℚ), with
  `EP α = t · RepW (sr2vpeE · α)` (`sr2vpeEP`);
* **`sr2vpe_cyl_pair`**: `Σ_{Cyl₁} Σ_{Cyl₂} 2^{ED + EP} Tq = Dense · sr2vpePS`, for any integer
  dense builder `fD` with `fD a b = 2^{ED} · zxD a b` (`a, b < 2^{Bd}`);
* **`sr2vpe_pe_val`**: the family's `pe` is the capped fraction sum of the integer pairs
  `(A_α(pre), A_α([]))`, `A_α = Σ_{l₁ ≠ l₂} Wq · 2^{R₁+R₂} · Dense · PS` (`sr2vpeA`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Cell products -/

theorem sr2vpe_cells_prod {M : Type*} [CommMonoid M] (t H : ℕ) (P : ℕ → Bool) (kk : ℕ → ℕ)
    (f : ℕ × ℕ × ℕ → M) :
    ∏ q ∈ sr2lvkpcCells t H P kk, f q =
      ∏ s ∈ range t, ∏ g ∈ range H, if P g then ∏ c ∈ range (kk g), f (s, g, c) else 1 := by
  rw [sr2lvkpzx_cells_prod, prod_comm]
  refine prod_congr rfl fun g _ => ?_
  by_cases hP : P g = true
  · simp [hP]
  · simp [hP]

section Inst

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- The projected scale exponent. -/
noncomputable def sr2vpeEP (α : ℕ) : ℕ :=
  sr2lvkpT L W η N es * sr2lvkpRepW L W η N es (fun g => sr2vpeE L W g α)

theorem sr2vpe_U_eq (α g : ℕ) : sr2vpeU L g α = sr2lvkpzxU L α g := rfl

theorem sr2vpe_win_hi {Bd o w x₁ : ℕ} (x₂ : ℕ) (h₁ : x₁ < 2 ^ Bd) :
    sr2lvkpzfF (x₁ + 2 ^ Bd * x₂) (Bd + o) w = sr2vpeWin o w x₂ := by
  unfold sr2lvkpzfF sr2vpeWin
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt h₁, zero_add]

/-- **The projected factor as a cell product.** -/
theorem sr2vpe_PP_cast (α l₁ l₂ : ℕ) {x₁ y₁ : ℕ} (x₂ y₂ : ℕ)
    (hx : x₁ < 2 ^ (sr2lvkpGd L W N es).Bt) (hy : y₁ < 2 ^ (sr2lvkpGd L W N es).Bt) :
    ((sr2vpePP L W η N es α l₁ l₂ x₂ y₂ : ℕ) : ℚ) = 2 ^ sr2vpeEP L W η N es α *
      ∏ q ∈ sr2lvkpzxCells L W η N es, sr2lvkpzxG L W α q
        (sr2lvkpzfF l₁ (sr2lvkpzxKo L W η N es q) (sr2lvkpYc L W q.2.1))
        (sr2lvkpzfF l₂ (sr2lvkpzxKo L W η N es q) (sr2lvkpYc L W q.2.1))
        (sr2lvkpzfF (x₁ + 2 ^ (sr2lvkpGd L W N es).Bt * x₂) (sr2lvkpzxSo L W η N es q)
          (sr2lvkpAc L W q.2.1))
        (sr2lvkpzfF (y₁ + 2 ^ (sr2lvkpGd L W N es).Bt * y₂) (sr2lvkpzxSo L W η N es q)
          (sr2lvkpAc L W q.2.1)) := by
  have hPP : ((sr2vpePP L W η N es α l₁ l₂ x₂ y₂ : ℕ) : ℚ) =
      ∏ q ∈ sr2lvkpzxCells L W η N es, ((sr2vpeV L W q.2.1 α
        (sr2vpeCh L W η N es l₁ q.1 q.2.1 q.2.2)
        (sr2vpeWin (sr2lvkpOff L W η N es (sr2lvkpAc L W) q.1 q.2.1 q.2.2) (sr2lvkpAc L W q.2.1) x₂)
        (sr2vpeCh L W η N es l₂ q.1 q.2.1 q.2.2)
        (sr2vpeWin (sr2lvkpOff L W η N es (sr2lvkpAc L W) q.1 q.2.1 q.2.2) (sr2lvkpAc L W q.2.1)
          y₂) : ℕ) : ℚ) := by
    unfold sr2lvkpzxCells
    rw [sr2vpe_cells_prod]
    unfold sr2vpePP
    push_cast
    refine prod_congr rfl fun s _ => prod_congr rfl fun g _ => ?_
    split_ifs <;> simp
  rw [hPP]
  simp only [sr2vpe_V_cast]
  rw [prod_mul_distrib, mul_comm]
  congr 1
  · rw [prod_pow_eq_pow_sum, sr2vpeEP, ← sr2lvkpzx_total L W η N es (fun g => sr2vpeE L W g α)]
  · refine prod_congr rfl fun q _ => ?_
    unfold sr2lvkpzxG sr2lvkpzxSo
    rw [sr2vpe_win_hi x₂ hx, sr2vpe_win_hi y₂ hy, sr2vpe_U_eq]
    rfl

/-- The dense factor at split words. -/
theorem sr2vpe_D_split (α : ℕ) {x₁ y₁ : ℕ} (x₂ y₂ : ℕ)
    (hx : x₁ < 2 ^ (sr2lvkpGd L W N es).Bt) (hy : y₁ < 2 ^ (sr2lvkpGd L W N es).Bt) :
    sr2lvkpzxD L W N es α (x₁ + 2 ^ (sr2lvkpGd L W N es).Bt * x₂)
      (y₁ + 2 ^ (sr2lvkpGd L W N es).Bt * y₂) = sr2lvkpzxD L W N es α x₁ y₁ := by
  rw [← sr2lvkpzx_D_mod, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/-- The dense pair sum of a builder `fD` over the low cylinders. -/
noncomputable def sr2vpeDS (fD : ℕ → ℕ → ℕ) (pre : List ℕ) (l₁ l₂ : ℕ) : ℕ :=
  ∑ a ∈ sr2lvkdpeCmp (sr2lvkpGd L W N es).Bt
      (min (sr2lvkdpeR (sr2lvkpBt L W η N es) pre.length l₁) (sr2lvkpGd L W N es).Bt)
      (sr2lvkdpeD (sr2lvkpBt L W η N es) pre l₁),
    ∑ b ∈ sr2lvkdpeCmp (sr2lvkpGd L W N es).Bt
      (min (sr2lvkdpeR (sr2lvkpBt L W η N es) pre.length l₂) (sr2lvkpGd L W N es).Bt)
      (sr2lvkdpeD (sr2lvkpBt L W η N es) pre l₂), fD a b

/-- The projected pair sum of two tags over the high cylinders. -/
noncomputable def sr2vpePSC (α : ℕ) (pre : List ℕ) (l₁ l₂ : ℕ) : ℕ :=
  sr2vpePS L W η N es α l₁ l₂
    (sr2lvkdpeR (sr2lvkpBt L W η N es) pre.length l₁ - (sr2lvkpGd L W N es).Bt)
    (sr2lvkdpeR (sr2lvkpBt L W η N es) pre.length l₂ - (sr2lvkpGd L W N es).Bt)
    (fun q => sr2lvkdpeD (sr2lvkpBt L W η N es) pre l₁ ((sr2lvkpGd L W N es).Bt + q))
    (fun q => sr2lvkdpeD (sr2lvkpBt L W η N es) pre l₂ ((sr2lvkpGd L W N es).Bt + q))

/-- **The cylinder pair sum** of the scaled local factor. -/
theorem sr2vpe_cyl_pair (α : ℕ) (ED : ℕ) (fD : ℕ → ℕ → ℕ)
    (hfD : ∀ a b, a < 2 ^ (sr2lvkpGd L W N es).Bt → b < 2 ^ (sr2lvkpGd L W N es).Bt →
      (fD a b : ℝ) = 2 ^ ED * ((sr2lvkpzxD L W N es α a b : ℚ) : ℝ))
    (pre : List ℕ) (l₁ l₂ : ℕ) :
    2 ^ (ED + sr2vpeEP L W η N es α) *
      ∑ x ∈ sr2lvkdpeCyl (sr2lvkpBt L W η N es) pre l₁,
        ∑ y ∈ sr2lvkdpeCyl (sr2lvkpBt L W η N es) pre l₂,
          ((sr2lvkpTq L W η N es α l₁ l₂ x y : ℚ) : ℝ) =
      (sr2vpeDS L W η N es fD pre l₁ l₂ : ℝ) * (sr2vpePSC L W η N es α pre l₁ l₂ : ℝ) := by
  set Bd := (sr2lvkpGd L W N es).Bt with hBd
  set H := sr2lvkpT L W η N es * sr2lvkpRepW L W η N es (sr2lvkpAc L W) with hH
  have hBt : sr2lvkpBt L W η N es = Bd + H := rfl
  unfold sr2lvkdpeCyl sr2vpeDS sr2vpePSC sr2vpePS
  set R₁ := sr2lvkdpeR (sr2lvkpBt L W η N es) pre.length l₁
  set R₂ := sr2lvkdpeR (sr2lvkpBt L W η N es) pre.length l₂
  set D₁ := sr2lvkdpeD (sr2lvkpBt L W η N es) pre l₁
  set D₂ := sr2lvkdpeD (sr2lvkpBt L W η N es) pre l₂
  rw [hBt, sr2vpe_split Bd H R₁ D₁]
  simp_rw [sr2vpe_split Bd H R₂ D₂]
  push_cast
  simp_rw [sum_mul]
  simp_rw [mul_sum]
  refine sum_congr rfl fun x₁ hx₁ => ?_
  have hx := sr2vpe_cmp_mem hx₁
  rw [sum_comm]
  refine sum_congr rfl fun y₁ hy₁ => ?_
  have hy := sr2vpe_cmp_mem hy₁
  refine sum_congr rfl fun x₂ _ => ?_
  refine sum_congr rfl fun y₂ _ => ?_
  rw [sr2lvkpzx_Tq_eq, hfD x₁ y₁ hx hy]
  have hP := sr2vpe_PP_cast L W η N es α l₁ l₂ x₂ y₂ hx hy
  have hP' : ((sr2vpePP L W η N es α l₁ l₂ x₂ y₂ : ℕ) : ℝ) =
      (((sr2vpePP L W η N es α l₁ l₂ x₂ y₂ : ℕ) : ℚ) : ℝ) := by norm_cast
  rw [hP', hP, sr2vpe_D_split L W N es α x₂ y₂ hx hy]
  push_cast
  ring

/-- **The integer numerator** of alternative `α` at prefix `pre`. -/
noncomputable def sr2vpeA (S : Sr2NodeSpec) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (fD : ℕ → ℕ → ℕ → ℕ)
    (α : ℕ) (pre : List ℕ) : ℕ :=
  ∑ l₁ ∈ range (2 ^ (sr2lvkpGd L W N es).nK), ∑ l₂ ∈ range (2 ^ (sr2lvkpGd L W N es).nK),
    if l₁ = l₂ then 0 else
      sr2lvkpWq S L W η N es inst π l₁ l₂ *
        2 ^ (sr2lvkdpeR (sr2lvkpBt L W η N es) pre.length l₁ +
          sr2lvkdpeR (sr2lvkpBt L W η N es) pre.length l₂) *
        (sr2vpeDS L W η N es (fD α) pre l₁ l₂ * sr2vpePSC L W η N es α pre l₁ l₂)

theorem sr2vpe_A_cast (S : Sr2NodeSpec) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (fD : ℕ → ℕ → ℕ → ℕ)
    (ED : ℕ → ℕ)
    (hfD : ∀ α a b, a < 2 ^ (sr2lvkpGd L W N es).Bt → b < 2 ^ (sr2lvkpGd L W N es).Bt →
      (fD α a b : ℝ) = 2 ^ ED α * ((sr2lvkpzxD L W N es α a b : ℚ) : ℝ))
    (α : ℕ) (pre : List ℕ) :
    (sr2vpeA L W η N es S inst π fD α pre : ℝ) = 2 ^ (ED α + sr2vpeEP L W η N es α) *
      sr2vpeM (2 ^ (sr2lvkpGd L W N es).nK) (sr2lvkpBt L W η N es)
        (fun l₁ l₂ => (sr2lvkpWq S L W η N es inst π l₁ l₂ : ℝ))
        (fun α l₁ l₂ X₁ X₂ => ((sr2lvkpTq L W η N es α l₁ l₂ X₁ X₂ : ℚ) : ℝ)) α pre := by
  unfold sr2vpeA sr2vpeM
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun l₁ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l₂ _ => ?_
  split_ifs
  · simp
  · have := sr2vpe_cyl_pair L W η N es α (ED α) (fD α) (hfD α) pre l₁ l₂
    rw [mul_assoc (_ : ℝ) _ (_ * _), ← this]
    ring

/-- **The projected `pe` as integer fraction pairs.** -/
theorem sr2vpe_pe_val (S : Sr2NodeSpec) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)
    (fD : ℕ → ℕ → ℕ → ℕ) (ED : ℕ → ℕ)
    (hfD : ∀ α a b, a < 2 ^ (sr2lvkpGd L W N es).Bt → b < 2 ^ (sr2lvkpGd L W N es).Bt →
      (fD α a b : ℝ) = 2 ^ ED α * ((sr2lvkpzxD L W N es α a b : ℚ) : ℝ))
    {pre : List ℕ} (hlen : pre.length ≤ 2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es)
    (hlt : ∀ x ∈ pre, x < 2) :
    (sr2lvkpFamAt S L W η N es inst π rd).pe pre =
      sr2lnkreVal 1 (L.na 0 + 1) (fun α => sr2lnkrePair (sr2vpeA L W η N es S inst π fD α pre)
        (sr2vpeA L W η N es S inst π fD α [])) (L.na 0) :=
  sr2vpe_peC_eq hlen hlt _ _ _ _ (fun α => 2 ^ (ED α + sr2vpeEP L W η N es α))
    (fun _ _ => by positivity)
    (fun α _ => sr2vpe_A_cast L W η N es S inst π fD ED hfD α pre)
    (fun α _ => sr2vpe_A_cast L W η N es S inst π fD ED hfD α [])

end Inst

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
# Projected visible kind RAM, pe: the dense factor builder's value (`ModSr2LayVisKindProjRamPeFd`)

Prefix `sr2vpe`.

* `sr2vpeFD L W N es α a b`: the per-word-pair value (a product over the cells of `Gd`);
* **`sr2vpe_FD_cast`**: `FD α a b = 2^{ED α} · zxD α a b` (`hfD` of `sr2vpe_pe_val`);
* **`sr2vpe_cyl_FD`**: the cylinder value `sr2lvkdpxCyl Gd (FSf …)` (= `sr2lvkdpxDSv` by
  `sr2lvkdpx_dsv_eq`) is `sr2vpeDS (sr2vpeFD α) pre l₁ l₂`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Fd

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (N : ℕ) (es : List ℕ)

/-- The tables of the powers of alternative `α`. -/
noncomputable def sr2vpeTA (α : ℕ) : List ℕ := sr2lvkdpxTA L.nb (sr2lvkpzxU L α)
noncomputable def sr2vpeTQ (α : ℕ) : List ℕ := sr2lvkdpxTQ L.nb (sr2lvkpzxU L α)
noncomputable def sr2vpeTS (α : ℕ) : List ℕ := sr2lvkdpxTS L.nb (sr2lvkpzxU L α)

/-- The unit factor of alternative `α`. -/
noncomputable def sr2vpeFac (α : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  sr2lvkdpxFSf (sr2vpeTA L α) (sr2vpeTQ L α) (sr2vpeTS L α)

/-- **The dense factor** of a word pair (fixed and dense omitted cells of `Gd`). -/
noncomputable def sr2vpeFD (α a b : ℕ) : ℕ :=
  ∏ j : Fin L.nb, ∏ c : Fin ((sr2lvkpGd L W N es).nc + 1),
    sr2vpeFac L α j
      (sr2lvkdCw ((sr2lvkpGd L W N es).mF j) ((sr2lvkpGd L W N es).fF j)
        ((sr2lvkpGd L W N es).nc + 1) c)
      (sr2lvkdCw ((sr2lvkpGd L W N es).mO j) ((sr2lvkpGd L W N es).fO j)
        ((sr2lvkpGd L W N es).nc + 1) c)
      (sr2lvkdpxSF (sr2lvkpGd L W N es) a b j c) (sr2lvkdpxSO (sr2lvkpGd L W N es) a b j c)

/-- Its scale exponent. -/
noncomputable def sr2vpeED (α : ℕ) : ℕ :=
  ∑ j : Fin L.nb, ∑ c : Fin ((sr2lvkpGd L W N es).nc + 1),
    sr2lvkdpxKS (sr2lvkpzxU L α j).num.natAbs (sr2lvkpzxU L α j).den
      (if 0 ≤ (sr2lvkpzxU L α j).num then 1 else 0)
      (sr2lvkdCw ((sr2lvkpGd L W N es).mF j) ((sr2lvkpGd L W N es).fF j)
        ((sr2lvkpGd L W N es).nc + 1) c)
      (sr2lvkdCw ((sr2lvkpGd L W N es).mO j) ((sr2lvkpGd L W N es).fO j)
        ((sr2lvkpGd L W N es).nc + 1) c)

theorem sr2vpe_SF_le {nb : ℕ} (G : Sr2lvkdGeo nb) (a b : ℕ) (j : Fin nb) (c : Fin (G.nc + 1)) :
    sr2lvkdpxSF G a b j c ≤ sr2lvkdCw (G.mF j) (G.fF j) (G.nc + 1) c := by
  unfold sr2lvkdpxSF sr2lvkdCell
  exact sr2lvkdpe_sdiff_le (Nat.le_add_left _ _) _ _

theorem sr2vpe_SO_le {nb : ℕ} (G : Sr2lvkdGeo nb) (a b : ℕ) (j : Fin nb) (c : Fin (G.nc + 1)) :
    sr2lvkdpxSO G a b j c ≤ sr2lvkdCw (G.mO j) (G.fO j) (G.nc + 1) c := by
  unfold sr2lvkdpxSO sr2lvkdCell
  exact sr2lvkdpe_sdiff_le (Nat.le_add_left _ _) _ _

/-- **The dense factor is `2^{ED}` times the projected route's dense factor.** -/
theorem sr2vpe_FD_cast (α a b : ℕ) :
    (sr2vpeFD L W N es α a b : ℝ) =
      2 ^ sr2vpeED L W N es α * ((sr2lvkpzxD L W N es α a b : ℚ) : ℝ) := by
  have hq : (sr2vpeFD L W N es α a b : ℚ) =
      2 ^ sr2vpeED L W N es α * sr2lvkpzxD L W N es α a b := by
    unfold sr2vpeFD sr2vpeED sr2lvkpzxD
    push_cast
    rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun c _ => ?_
    obtain ⟨tA, tQ, tS⟩ := sr2lvkdpx_tab_get L.nb (sr2lvkpzxU L α) j.isLt
    unfold sr2vpeFac sr2lvkdpxFSf sr2vpeTA sr2vpeTQ sr2vpeTS
    rw [tA, tQ, tS, sr2lvkdpx_fs_cast _ (sr2vpe_SF_le _ a b j c) (sr2vpe_SO_le _ a b j c),
      sr2lvkpzx_U_fin]
    unfold sr2lvkpCF
    rfl
  rw [show ((sr2vpeFD L W N es α a b : ℕ) : ℝ) = (((sr2vpeFD L W N es α a b : ℕ) : ℚ) : ℝ) by
    norm_cast, hq]
  push_cast
  rfl

/-- **The cylinder value is the dense pair sum `sr2vpeDS`.** -/
theorem sr2vpe_cyl_FD (Bt : ℕ) (pre : List ℕ) (l₁ l₂ : ℕ) (α : ℕ) :
    sr2lvkdpxCyl (sr2lvkpGd L W N es) (sr2vpeFac L α)
        (min (sr2lvkdpeR Bt pre.length l₁) (sr2lvkpGd L W N es).Bt)
        (min (sr2lvkdpeR Bt pre.length l₂) (sr2lvkpGd L W N es).Bt)
        (sr2lvkdpeD Bt pre l₁) (sr2lvkdpeD Bt pre l₂) =
      ∑ x ∈ sr2lvkdpeCmp (sr2lvkpGd L W N es).Bt
          (min (sr2lvkdpeR Bt pre.length l₁) (sr2lvkpGd L W N es).Bt) (sr2lvkdpeD Bt pre l₁),
        ∑ y ∈ sr2lvkdpeCmp (sr2lvkpGd L W N es).Bt
          (min (sr2lvkdpeR Bt pre.length l₂) (sr2lvkpGd L W N es).Bt) (sr2lvkdpeD Bt pre l₂),
          sr2vpeFD L W N es α x y := rfl

end Fd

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
# Projected visible kind RAM, pe: the G lemma of the string-cell product
(`ModSr2LayVisKindProjRamPeXg`)

Prefix `sr2vpe`. Value, safety and time (`Sr2lnkrexG`, ModSr2LayNestedKindRamPeExG) of the
builders of ModSr2LayVisKindProjRamPeX, bottom-up: param reads `sr2vpe_XP_G`, offsets
`sr2vpe_OY_G`/`sr2vpe_OA_G`, the chunk `sr2vpe_Ch_G`, fixed bits `sr2vpe_R_G`, digits
`sr2vpe_D_G`, the key `sr2vpe_Key_G`, the cell `sr2vpe_Cell_G` and **`sr2vpe_Proj_G`**.

Hypotheses: `Sr2vpeHP` (the param block at `PB`, `np` cells, readable, values and addresses
`≤ B ≤ W`), digits readable at `FR` (`Sr2vpeHD`), and per-cell value bounds.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The param block hypotheses. -/
structure Sr2vpeHP (W : ℤ) (Sm Z Dz : ℕ) (ν : ℕ → ℤ) (kPB n : ℕ) (E : List ℕ) (PB np B : ℕ)
    (pv : ℕ → ℕ) : Prop where
  hn : E.length = n
  hk : kPB < n
  hPB : E.getD kPB 0 = PB
  hpv : ∀ o, (ν (PB + o)).toNat = pv o
  hrd : ∀ o < np, PB + o < Sm ∧ (PB + o < Z ∨ Z + Dz ≤ PB + o) ∧ 0 ≤ ν (PB + o)
  hB : ∀ o < np, PB + o + pv o ≤ B
  hBW : (B : ℤ) ≤ W

/-- The digit hypotheses of one tag `(L, R)`. -/
structure Sr2vpeHD (Sm Z Dz : ℕ) (ν : ℕ → ℤ) (FR : ℕ) (dg : ℕ → ℕ) (Lt R Bt : ℕ) : Prop where
  hrd : ∀ i < Lt * Bt + R, Lt * Bt ≤ i → FR + i < Sm ∧ (FR + i < Z ∨ Z + Dz ≤ FR + i) ∧
    ν (FR + i) = (dg i : ℤ) ∧ dg i ≤ 1

section XG

variable {W : ℤ} {Sm Z Dz : ℕ} {ν : ℕ → ℤ} {kPB kFR : ℕ} {n : ℕ} {E : List ℕ}
  {PB np B : ℕ} {pv : ℕ → ℕ}

theorem Sr2vpeHP.w (H : Sr2vpeHP W Sm Z Dz ν kPB n E PB np B pv) {a : ℕ} (h : a ≤ B) :
    (a : ℤ) ≤ W := le_trans (by exact_mod_cast h) H.hBW

theorem sr2vpe_getD_E (hn : E.length = n) (xs : List ℕ) {k : ℕ} (hk : k < n) :
    (E ++ xs).getD k 0 = E.getD k 0 := sr2lnkrexm_getD_left _ (by omega)

theorem sr2vpe_getD_sc (hn : E.length = n) (s c : ℕ) :
    (E ++ [s, c]).getD n 0 = s ∧ (E ++ [s, c]).getD (n + 1) 0 = c := by
  constructor
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]; simp [hn]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp [hn, show n + 1 - n = 1 by omega]

/-- A param block read. -/
theorem sr2vpe_XP_G (H : Sr2vpeHP W Sm Z Dz ν kPB n E PB np B pv) (xs : List ℕ) {o : ℕ}
    (ho : o < np) : Sr2lnkrexG W Sm Z Dz ν (sr2vpeXP kPB o) (E ++ xs) (pv o) 60 := by
  have hB := H.hB o ho
  have hv : Sr2lnkrexG W Sm Z Dz ν (.v kPB) (E ++ xs) PB 15 :=
    Sr2lnkrexG.vat (by simp; have := H.hk; have := H.hn; omega)
      (by rw [sr2vpe_getD_E H.hn xs H.hk]; exact H.hPB) (H.w (by omega))
  have hc : Sr2lnkrexG W Sm Z Dz ν (.c o) (E ++ xs) o 10 := Sr2lnkrexG.c (H.w (by omega))
  have ha := Sr2lnkrexG.add hv hc (H.w (by omega))
  obtain ⟨r1, r2, r3⟩ := H.hrd o ho
  have hy : ν (PB + o) = (pv o : ℤ) := by rw [← H.hpv o, Int.toNat_of_nonneg r3]
  exact Sr2lnkrexG.ldv ha r1 r2 hy (H.w (by omega))

variable (yc ac : ℕ → ℕ)

/-- The chunk offset. -/
theorem sr2vpe_OY_G (H : Sr2vpeHP W Sm Z Dz ν kPB n E PB np B pv) {s g c : ℕ}
    (h11 : 11 < np) (h20 : 20 < np) (h10 : 32 + 16 * g + 10 < np) (hs : s ≤ B) (hc : c ≤ B)
    (hy : yc g ≤ B) (hOY : sr2vpeOY yc pv s g c ≤ B) :
    Sr2lnkrexG W Sm Z Dz ν (sr2vpeXOY kPB yc n g) (E ++ [s, c]) (sr2vpeOY yc pv s g c) 320 := by
  obtain ⟨gs, gc⟩ := sr2vpe_getD_sc H.hn s c
  have hl : (E ++ [s, c]).length = n + 2 := by simp [H.hn]
  have vs : Sr2lnkrexG W Sm Z Dz ν (.v n) (E ++ [s, c]) s 15 :=
    Sr2lnkrexG.vat (by omega) gs (H.w hs)
  have vc : Sr2lnkrexG W Sm Z Dz ν (.v (n + 1)) (E ++ [s, c]) c 15 :=
    Sr2lnkrexG.vat (by omega) gc (H.w hc)
  unfold sr2vpeOY at hOY
  have a1 := Sr2lnkrexG.mul vs (sr2vpe_XP_G H [s, c] h20) (H.w (by omega))
  have a2 := Sr2lnkrexG.add (sr2vpe_XP_G H [s, c] h11) a1 (H.w (by omega))
  have a3 := Sr2lnkrexG.add a2 (sr2vpe_XP_G H [s, c] h10) (H.w (by omega))
  have a4 := Sr2lnkrexG.mul vc (Sr2lnkrexG.c (env := E ++ [s, c]) (S := Sm) (PB := Z) (D := Dz)
    (ν := ν) (H.w hy)) (H.w (by omega))
  exact Sr2lnkrexG.add a3 a4 (H.w (by omega))

/-- The string offset. -/
theorem sr2vpe_OA_G (H : Sr2vpeHP W Sm Z Dz ν kPB n E PB np B pv) {s g c : ℕ}
    (h21 : 21 < np) (h11 : 32 + 16 * g + 11 < np) (hs : s ≤ B) (hc : c ≤ B)
    (ha : ac g ≤ B) (hOA : sr2vpeOA ac pv s g c ≤ B) :
    Sr2lnkrexG W Sm Z Dz ν (sr2vpeXOA kPB ac n g) (E ++ [s, c]) (sr2vpeOA ac pv s g c) 400 := by
  obtain ⟨gs, gc⟩ := sr2vpe_getD_sc H.hn s c
  have hl : (E ++ [s, c]).length = n + 2 := by simp [H.hn]
  have vs : Sr2lnkrexG W Sm Z Dz ν (.v n) (E ++ [s, c]) s 15 :=
    Sr2lnkrexG.vat (by omega) gs (H.w hs)
  have vc : Sr2lnkrexG W Sm Z Dz ν (.v (n + 1)) (E ++ [s, c]) c 15 :=
    Sr2lnkrexG.vat (by omega) gc (H.w hc)
  unfold sr2vpeOA at hOA
  have a0 := Sr2lnkrexG.add (sr2vpe_XP_G H [s, c] (o := 5) (by omega))
    (sr2vpe_XP_G H [s, c] (o := 7) (by omega)) (H.w (by omega))
  have a1 := Sr2lnkrexG.mul vs (sr2vpe_XP_G H [s, c] h21) (H.w (by omega))
  have a2 := Sr2lnkrexG.add a0 a1 (H.w (by omega))
  have a3 := Sr2lnkrexG.add a2 (sr2vpe_XP_G H [s, c] h11) (H.w (by omega))
  have a4 := Sr2lnkrexG.mul vc (Sr2lnkrexG.c (env := E ++ [s, c]) (S := Sm) (PB := Z) (D := Dz)
    (ν := ν) (H.w ha)) (H.w (by omega))
  exact Sr2lnkrexG.add a3 a4 (H.w (by omega))

/-- **The chunk** (long division). -/
theorem sr2vpe_Ch_G (H : Sr2vpeHP W Sm Z Dz ν kPB n E PB np B pv) {s g c kL Lt : ℕ}
    (h11 : 11 < np) (h20 : 20 < np) (h10 : 32 + 16 * g + 10 < np) (hs : s ≤ B) (hc : c ≤ B)
    (hy : yc g ≤ B) (hkL : kL < n) (hL : E.getD kL 0 = Lt)
    (hLB : 16 * (Lt + 2 ^ sr2vpeOY yc pv s g c + 2 ^ yc g + 2) + sr2vpeOY yc pv s g c + 1 ≤ B) :
    Sr2lnkrexG W Sm Z Dz ν (sr2vpeXCh kPB yc n g kL) (E ++ [s, c])
      (Lt / 2 ^ sr2vpeOY yc pv s g c % 2 ^ yc g)
      (600 + 30 * sr2vpeOY yc pv s g c + sr2lnkrexmLdT Lt (2 ^ sr2vpeOY yc pv s g c) +
        sr2lnkrexmLdT (Lt / 2 ^ sr2vpeOY yc pv s g c) (2 ^ yc g)) := by
  set O := sr2vpeOY yc pv s g c with hO
  have hOY := sr2vpe_OY_G yc H h11 h20 h10 hs hc hy (by omega)
  rw [← hO] at hOY
  have hl : ((E ++ [s, c]) ++ [O]).length = n + 3 := by simp [H.hn]
  have hgL : ((E ++ [s, c]) ++ [O]).getD kL 0 = Lt := by
    rw [sr2lnkrexm_getD_left _ (by simp [H.hn]; omega), sr2vpe_getD_E H.hn _ hkL, hL]
  have hgO : ((E ++ [s, c]) ++ [O]).getD (n + 2) 0 = O := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [H.hn])]
    simp [H.hn]
  generalize hP : 2 ^ O = P at hLB ⊢
  have hP1 : 1 ≤ P := by rw [← hP]; exact Nat.one_le_two_pow
  have hY1 : 1 ≤ 2 ^ yc g := Nat.one_le_two_pow
  have hq : Lt / P ≤ Lt := Nat.div_le_self _ _
  have va : Sr2lnkrexG W Sm Z Dz ν (.v kL) ((E ++ [s, c]) ++ [O]) Lt 15 :=
    Sr2lnkrexG.vat (by omega) hgL (H.w (by omega))
  have vo : Sr2lnkrexG W Sm Z Dz ν (.v (n + 2)) (((E ++ [s, c]) ++ [O]) ++ [Lt]) O 15 :=
    Sr2lnkrexG.vat (by simp [H.hn]) (by rw [sr2lnkrexm_getD_left _ (by omega), hgO])
      (H.w (by omega))
  have vp := Sr2lnkrexG.pow2 vo (H.w (by rw [hP]; omega))
  rw [hP] at vp
  have hd := Sr2lnkrexG.ldiv hl va vp hP1 (H.w (by omega))
  have hcY : Sr2lnkrexG W Sm Z Dz ν (.c (2 ^ yc g)) (((E ++ [s, c]) ++ [O]) ++ [Lt / P])
      (2 ^ yc g) 10 :=
    Sr2lnkrexG.c (H.w (by omega))
  have hm := Sr2lnkrexG.lmd hl hd hcY hY1 (H.w (by omega))
  have := Sr2lnkrexG.lett hOY hm
  refine this.mono ?_
  omega

/-- The fixed string bits `min (R − oA) ac`. -/
theorem sr2vpe_R_G (H : Sr2vpeHP W Sm Z Dz ν kPB n E PB np B pv) {s g c kR R : ℕ}
    (h21 : 21 < np) (h11 : 32 + 16 * g + 11 < np) (hs : s ≤ B) (hc : c ≤ B)
    (ha : ac g ≤ B) (hOA : sr2vpeOA ac pv s g c ≤ B) (hkR : kR < n) (hR : E.getD kR 0 = R)
    (hRB : R ≤ B) :
    Sr2lnkrexG W Sm Z Dz ν (sr2vpeXR kPB ac n g kR) (E ++ [s, c])
      (min (R - sr2vpeOA ac pv s g c) (ac g)) 906 := by
  have hl : (E ++ [s, c]).length = n + 2 := by simp [H.hn]
  have vR : Sr2lnkrexG W Sm Z Dz ν (.v kR) (E ++ [s, c]) R 15 :=
    Sr2lnkrexG.vat (by omega) (by rw [sr2vpe_getD_E H.hn _ hkR, hR]) (H.w hRB)
  have sb := Sr2lnkrexG.sub vR (sr2vpe_OA_G ac H h21 h11 hs hc ha hOA)
  have ca : Sr2lnkrexG W Sm Z Dz ν (.c (ac g)) (E ++ [s, c]) (ac g) 10 := Sr2lnkrexG.c (H.w ha)
  have := Sr2lnkrexG.lt sb ca (fun _ => sb) (fun _ => ca)
  rw [sr2vpe_lt_min] at this
  exact this.mono (by omega)

/-- One fixed digit `[q < r] · digit · 2^q`. -/
theorem sr2vpe_D_G (H : Sr2vpeHP W Sm Z Dz ν kPB n E PB np B pv) {FR : ℕ} {dg : ℕ → ℕ}
    {s g c kL kR Lt R q : ℕ}
    (h21 : 21 < np) (h11 : 32 + 16 * g + 11 < np) (hs : s ≤ B) (hc : c ≤ B)
    (ha : ac g ≤ B) (hOA : sr2vpeOA ac pv s g c ≤ B) (hkR : kR < n) (hR : E.getD kR 0 = R)
    (hkL : kL < n) (hL : E.getD kL 0 = Lt) (hkFR : kFR < n) (hFR : E.getD kFR 0 = FR)
    (hD : Sr2vpeHD Sm Z Dz ν FR dg Lt R (pv 4)) (hFRB : FR + Lt * pv 4 + R ≤ B)
    (hLtB : Lt ≤ B) (hq : q < ac g) (h2a : 2 ^ ac g ≤ B) :
    Sr2lnkrexG W Sm Z Dz ν (sr2vpeXD kPB kFR ac n g kL kR q) (E ++ [s, c])
      (if q < min (R - sr2vpeOA ac pv s g c) (ac g) then
        dg (Lt * pv 4 + sr2vpeOA ac pv s g c + q) * 2 ^ q else 0) 1553 := by
  have hl : (E ++ [s, c]).length = n + 2 := by simp [H.hn]
  have hRG := sr2vpe_R_G ac H h21 h11 hs hc ha hOA hkR hR (by omega)
  have hqB : q ≤ B := by
    have : q < 2 ^ ac g := lt_of_lt_of_le hq (Nat.lt_two_pow_self).le
    omega
  have cq : Sr2lnkrexG W Sm Z Dz ν (.c q) (E ++ [s, c]) q 10 := Sr2lnkrexG.c (H.w hqB)
  have c0 : Sr2lnkrexG W Sm Z Dz ν (.c 0) (E ++ [s, c]) 0 10 := Sr2lnkrexG.c (H.w (Nat.zero_le _))
  unfold sr2vpeXD
  refine (Sr2lnkrexG.lt (vp := dg (Lt * pv 4 + sr2vpeOA ac pv s g c + q) * 2 ^ q)
    (tp := 625) cq hRG (fun hlt => ?_) (fun _ => c0)).mono (by omega)
  · set OA := sr2vpeOA ac pv s g c
    have hlt' : OA + q < R := by
      have := lt_of_lt_of_le hlt (min_le_left _ _); omega
    have hi : Lt * pv 4 + OA + q < Lt * pv 4 + R := by omega
    obtain ⟨r1, r2, r3, r4⟩ := hD.hrd _ hi (by omega)
    have vFR : Sr2lnkrexG W Sm Z Dz ν (.v kFR) (E ++ [s, c]) FR 15 :=
      Sr2lnkrexG.vat (by omega) (by rw [sr2vpe_getD_E H.hn _ hkFR, hFR]) (H.w (by omega))
    have vL : Sr2lnkrexG W Sm Z Dz ν (.v kL) (E ++ [s, c]) Lt 15 :=
      Sr2lnkrexG.vat (by omega) (by rw [sr2vpe_getD_E H.hn _ hkL, hL]) (H.w hLtB)
    have m1 := Sr2lnkrexG.mul vL (sr2vpe_XP_G H [s, c] (o := 4) (by omega)) (H.w (by omega))
    have a1 := Sr2lnkrexG.add vFR m1 (H.w (by omega))
    have a2 := Sr2lnkrexG.add a1 (sr2vpe_OA_G ac H h21 h11 hs hc ha hOA) (H.w (by omega))
    have a3 := Sr2lnkrexG.add a2 cq (H.w (by omega))
    have e : FR + Lt * pv 4 + OA + q = FR + (Lt * pv 4 + OA + q) := by ring
    have hld := Sr2lnkrexG.ldv a3 (by rw [e]; exact r1) (by rw [e]; exact r2) (by rw [e]; exact r3)
      (H.w (by have : 1 ≤ 2 ^ ac g := Nat.one_le_two_pow; omega))
    have h2q : 2 ^ q ≤ 2 ^ ac g := Nat.pow_le_pow_right (by norm_num) hq.le
    have c2 : Sr2lnkrexG W Sm Z Dz ν (.c (2 ^ q)) (E ++ [s, c]) (2 ^ q) 10 :=
      Sr2lnkrexG.c (H.w (by omega))
    have hm := Sr2lnkrexG.mul hld c2 (H.w (by
      have : dg (Lt * pv 4 + OA + q) * 2 ^ q ≤ 1 * 2 ^ q := Nat.mul_le_mul_right _ r4
      omega))
    exact hm.mono (by omega)

/-- Sums of a list of expressions. -/
theorem sr2vpe_Sum_G {env : List ℕ} (xs : List ℕ) (F : ℕ → Sr2lnkrexE) (v : ℕ → ℕ) {T : ℕ}
    (hl : ∀ q ∈ xs, Sr2lnkrexG W Sm Z Dz ν (F q) env (v q) T) (hB : (xs.map v).sum ≤ B)
    (hBW : (B : ℤ) ≤ W) :
    Sr2lnkrexG W Sm Z Dz ν (sr2vpeXSum (xs.map F)) env (xs.map v).sum
      (xs.length * (T + 20) + 10) := by
  have hw : ∀ a ≤ B, (a : ℤ) ≤ W := fun a h => le_trans (by exact_mod_cast h) hBW
  induction xs with
  | nil =>
    have h0 : Sr2lnkrexG W Sm Z Dz ν (.c 0) env 0 10 := Sr2lnkrexG.c (hw 0 (Nat.zero_le _))
    simpa [sr2vpeXSum] using h0
  | cons q xs ih =>
    simp only [List.map_cons, List.sum_cons] at hB ⊢
    have h1 := hl q (by simp)
    have h2 := ih (fun q' hq' => hl q' (by simp [hq'])) (by omega)
    have := Sr2lnkrexG.add h1 h2 (hw _ hB)
    refine this.mono ?_
    simp only [List.length_cons, add_mul, one_mul]
    omega

/-- Products of a list of expressions with factors `≤ Tm^{e g}`. -/
theorem sr2vpe_MulL_G {env : List ℕ} (xs : List ℕ) (F : ℕ → Sr2lnkrexE) (v e T : ℕ → ℕ)
    {Tm : ℕ} (hTm : 1 ≤ Tm) (hl : ∀ g ∈ xs, Sr2lnkrexG W Sm Z Dz ν (F g) env (v g) (T g))
    (hv : ∀ g ∈ xs, v g ≤ Tm ^ e g) (hB : Tm ^ (xs.map e).sum ≤ B) (hBW : (B : ℤ) ≤ W) :
    Sr2lnkrexG W Sm Z Dz ν (sr2vpeXMulL (xs.map F)) env (xs.map v).prod
        ((xs.map fun g => T g + 20).sum + 10) ∧
      (xs.map v).prod ≤ Tm ^ (xs.map e).sum := by
  have hw : ∀ a ≤ B, (a : ℤ) ≤ W := fun a h => le_trans (by exact_mod_cast h) hBW
  induction xs with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.sum_nil, pow_zero] at hB ⊢
    have h1 : Sr2lnkrexG W Sm Z Dz ν (.c 1) env 1 10 := Sr2lnkrexG.c (hw 1 hB)
    exact ⟨by simpa [sr2vpeXMulL] using h1, le_rfl⟩
  | cons g xs ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons] at hB ⊢
    have hmono : Tm ^ (xs.map e).sum ≤ Tm ^ (e g + (xs.map e).sum) :=
      Nat.pow_le_pow_right hTm (by omega)
    obtain ⟨h2, hp⟩ := ih (fun g' hg' => hl g' (by simp [hg']))
      (fun g' hg' => hv g' (by simp [hg'])) (le_trans hmono hB)
    have hle : v g * (xs.map v).prod ≤ Tm ^ (e g + (xs.map e).sum) := by
      rw [pow_add]; exact Nat.mul_le_mul (hv g (by simp)) hp
    refine ⟨?_, hle⟩
    have := Sr2lnkrexG.mul (hl g (by simp)) h2 (hw _ (le_trans hle hB))
    exact this.mono (by omega)

/-- The time bound of a key. -/
def sr2vpeTKey (O Lt y a : ℕ) : ℕ :=
  1700 + 30 * O + sr2lnkrexmLdT Lt (2 ^ O) + sr2lnkrexmLdT (Lt / 2 ^ O) (2 ^ y) + 1700 * a

/-- The value bounds of a key. -/
def Sr2vpeHK (pv dg : ℕ → ℕ) (C : ℕ → ℕ) (B Lt R s g c : ℕ) : Prop :=
  16 * (Lt + 2 ^ sr2vpeOY yc pv s g c + 2 ^ yc g + 2) + sr2vpeOY yc pv s g c + 1 ≤ B ∧
    sr2vpeOA ac pv s g c ≤ B ∧ sr2vpeKV yc ac C pv dg Lt R s g c ≤ B

/-- **The key.** -/
theorem sr2vpe_Key_G (H : Sr2vpeHP W Sm Z Dz ν kPB n E PB np B pv) {FR : ℕ} {dg C : ℕ → ℕ}
    {s g c kL kR Lt R : ℕ} (h21 : 21 < np) (h11 : 32 + 16 * g + 11 < np)
    (hs : s ≤ B) (hc : c ≤ B) (hy : yc g ≤ B) (ha : ac g ≤ B) (h2a : 2 ^ ac g + ac g + 1 ≤ B)
    (hC : C g ≤ B) (hkR : kR < n) (hR : E.getD kR 0 = R) (hkL : kL < n) (hL : E.getD kL 0 = Lt)
    (hkFR : kFR < n) (hFR : E.getD kFR 0 = FR) (hD : Sr2vpeHD Sm Z Dz ν FR dg Lt R (pv 4))
    (hFRB : FR + Lt * pv 4 + R ≤ B) (hK : Sr2vpeHK yc ac pv dg C B Lt R s g c) :
    Sr2lnkrexG W Sm Z Dz ν (sr2vpeXKey kPB kFR yc ac C n g kL kR) (E ++ [s, c])
      (sr2vpeKV yc ac C pv dg Lt R s g c)
      (sr2vpeTKey (sr2vpeOY yc pv s g c) Lt (yc g) (ac g)) := by
  obtain ⟨hLB, hOA, hKV⟩ := hK
  have hLtB : Lt ≤ B := by
    have := hLB
    generalize 2 ^ sr2vpeOY yc pv s g c = P at this
    generalize 2 ^ yc g = Y at this
    omega
  have ch := sr2vpe_Ch_G yc H (by omega) (by omega) (by omega) hs hc hy hkL hL hLB
  have cC : Sr2lnkrexG W Sm Z Dz ν (.c (C g)) (E ++ [s, c]) (C g) 10 := Sr2lnkrexG.c (H.w hC)
  unfold sr2vpeKV at hKV
  set r := min (R - sr2vpeOA ac pv s g c) (ac g) with hr
  have hra : r ≤ ac g := min_le_right _ _
  have h2r : 2 ^ r ≤ 2 ^ ac g := Nat.pow_le_pow_right (by norm_num) hra
  have m := Sr2lnkrexG.mul ch cC (H.w (le_trans (Nat.le_add_right _ _) hKV))
  have rG := sr2vpe_R_G ac H h21 h11 hs hc ha hOA hkR hR (by omega)
  rw [← hr] at rG
  have p2 := Sr2lnkrexG.pow2 rG (H.w (by omega))
  have hfp := sr2vpe_fp_range (fun q => dg (Lt * pv 4 + sr2vpeOA ac pv s g c + q)) hra
  have hfpB : sr2lvkdpeFp (fun q => dg (Lt * pv 4 + sr2vpeOA ac pv s g c + q)) r ≤ B :=
    le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_left _ _) hKV)
  have sm := sr2vpe_Sum_G (List.range (ac g)) (sr2vpeXD kPB kFR ac n g kL kR)
    (fun q => if q < r then dg (Lt * pv 4 + sr2vpeOA ac pv s g c + q) * 2 ^ q else 0)
    (T := 1553) (fun q hq => sr2vpe_D_G ac H h21 h11 hs hc ha hOA hkR hR hkL hL hkFR hFR hD hFRB
      hLtB (List.mem_range.1 hq) (by omega)) (by rw [hfp]; exact hfpB) H.hBW
  rw [hfp, List.length_range] at sm
  have a1 := Sr2lnkrexG.add p2 sm (H.w (le_trans (Nat.le_add_left _ _) hKV))
  have := Sr2lnkrexG.add m a1 (H.w hKV)
  refine this.mono ?_
  unfold sr2vpeTKey
  omega

/-- **One table cell** of a tag pair. -/
theorem sr2vpe_Cell_G (H : Sr2vpeHP W Sm Z Dz ν kPB n E PB np B pv) {FR : ℕ} {dg C Q : ℕ → ℕ}
    {tabs : ℕ → List ℕ} {s g c kL₁ kR₁ kL₂ kR₂ Lt₁ R₁ Lt₂ R₂ : ℕ} (h21 : 21 < np)
    (h11 : 32 + 16 * g + 11 < np) (hs : s ≤ B) (hc : c ≤ B) (hy : yc g ≤ B) (ha : ac g ≤ B)
    (h2a : 2 ^ ac g + ac g + 1 ≤ B) (hC : C g ≤ B) (hQ : Q g ≤ B)
    (htab : ∀ y ∈ tabs g, y ≤ B) (htl : (tabs g).length ≤ B)
    (hkR₁ : kR₁ < n) (hR₁ : E.getD kR₁ 0 = R₁) (hkL₁ : kL₁ < n) (hL₁ : E.getD kL₁ 0 = Lt₁)
    (hkR₂ : kR₂ < n) (hR₂ : E.getD kR₂ 0 = R₂) (hkL₂ : kL₂ < n) (hL₂ : E.getD kL₂ 0 = Lt₂)
    (hkFR : kFR < n) (hFR : E.getD kFR 0 = FR)
    (hD₁ : Sr2vpeHD Sm Z Dz ν FR dg Lt₁ R₁ (pv 4)) (hD₂ : Sr2vpeHD Sm Z Dz ν FR dg Lt₂ R₂ (pv 4))
    (hF₁ : FR + Lt₁ * pv 4 + R₁ ≤ B) (hF₂ : FR + Lt₂ * pv 4 + R₂ ≤ B)
    (hK₁ : Sr2vpeHK yc ac pv dg C B Lt₁ R₁ s g c) (hK₂ : Sr2vpeHK yc ac pv dg C B Lt₂ R₂ s g c)
    (hI : sr2vpeKV yc ac C pv dg Lt₁ R₁ s g c * Q g + sr2vpeKV yc ac C pv dg Lt₂ R₂ s g c ≤ B) :
    Sr2lnkrexG W Sm Z Dz ν (sr2vpeXCell kPB kFR yc ac C Q tabs n g kL₁ kR₁ kL₂ kR₂) (E ++ [s, c])
      ((tabs g).getD (sr2vpeKV yc ac C pv dg Lt₁ R₁ s g c * Q g +
        sr2vpeKV yc ac C pv dg Lt₂ R₂ s g c) 0)
      (sr2vpeTKey (sr2vpeOY yc pv s g c) Lt₁ (yc g) (ac g) +
        sr2vpeTKey (sr2vpeOY yc pv s g c) Lt₂ (yc g) (ac g) + 50 + 15 * ((tabs g).length + 1)) := by
  have k1 := sr2vpe_Key_G yc ac H h21 h11 hs hc hy ha h2a hC hkR₁ hR₁ hkL₁ hL₁ hkFR hFR hD₁ hF₁ hK₁
  have k2 := sr2vpe_Key_G yc ac H h21 h11 hs hc hy ha h2a hC hkR₂ hR₂ hkL₂ hL₂ hkFR hFR hD₂ hF₂ hK₂
  have cQ : Sr2lnkrexG W Sm Z Dz ν (.c (Q g)) (E ++ [s, c]) (Q g) 10 := Sr2lnkrexG.c (H.w hQ)
  have m := Sr2lnkrexG.mul k1 cQ (H.w (by omega))
  have a := Sr2lnkrexG.add m k2 (H.w hI)
  have := Sr2lnkrexG.tab (l := tabs g) a (fun y hy => H.w (htab y hy)) (H.w htl)
  exact this.mono (by omega)

theorem sr2vpe_listprod_le (xs : List ℕ) (v e : ℕ → ℕ) {Tm : ℕ}
    (hv : ∀ g ∈ xs, v g ≤ Tm ^ e g) : (xs.map v).prod ≤ Tm ^ (xs.map e).sum := by
  induction xs with
  | nil => simp
  | cons g xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (hv g (by simp)) (ih fun g' hg' => hv g' (by simp [hg']))

theorem sr2vpe_getD_le {l : List ℕ} {Tm : ℕ} (h : ∀ y ∈ l, y ≤ Tm) (i : ℕ) : l.getD i 0 ≤ Tm := by
  rw [List.getD_eq_getElem?_getD]
  rcases hx : l[i]? with _ | x
  · simp
  · simpa using h x (List.mem_of_getElem? hx)

/-- A uniform time bound of a key. -/
def sr2vpeTKB (b0 B a : ℕ) : ℕ := 1700 + 30 * b0 + 2 * sr2lnkrexmLdT B B + 1700 * a

theorem sr2vpe_TKey_le {O Lt y a b0 B : ℕ} (hO : O ≤ b0)
    (h : 16 * (Lt + 2 ^ O + 2 ^ y + 2) + O + 1 ≤ B) : sr2vpeTKey O Lt y a ≤ sr2vpeTKB b0 B a := by
  have h1 : Lt ≤ B ∧ 2 ^ O ≤ B ∧ 2 ^ y ≤ B := by
    generalize 2 ^ O = P at h; generalize 2 ^ y = Y at h; omega
  have l1 := sr2lnkrexm_ldT_mono h1.1 h1.2.1
  have l2 := sr2lnkrexm_ldT_mono (le_trans (Nat.div_le_self Lt (2 ^ O)) h1.1) h1.2.2
  unfold sr2vpeTKey sr2vpeTKB
  omega

/-- A uniform time bound of a cell. -/
def sr2vpeTCB (b0 B a len : ℕ) : ℕ := 2 * sr2vpeTKB b0 B a + 50 + 15 * (len + 1)

/-- **The time bound of the string-cell product.** -/
def sr2vpeTProj (ac : ℕ → ℕ) (tabs : ℕ → List ℕ) (gs : List ℕ) (pv : ℕ → ℕ) (b0 B : ℕ) : ℕ :=
  100 + pv 12 * ((gs.map fun g => 100 + pv (32 + 16 * g + 7) *
    (sr2vpeTCB b0 B (ac g) (tabs g).length + 50) + 20).sum + 10 + 50)

/-- The per-group constant bounds. -/
def Sr2vpeHG (np B : ℕ) (C Q : ℕ → ℕ) (tabs : ℕ → List ℕ) (g : ℕ) : Prop :=
  yc g ≤ B ∧ ac g ≤ B ∧ 2 ^ ac g + ac g + 1 ≤ B ∧ C g ≤ B ∧ Q g ≤ B ∧
    (∀ y ∈ tabs g, y ≤ B) ∧ (tabs g).length ≤ B ∧ 32 + 16 * g + 11 < np

set_option maxHeartbeats 4000000 in
/-- **The G lemma of the string-cell product.** -/
theorem sr2vpe_Proj_G (H : Sr2vpeHP W Sm Z Dz ν kPB n E PB np B pv) {FR : ℕ}
    {dg C Q : ℕ → ℕ} {tabs : ℕ → List ℕ} {gs : List ℕ}
    {kL₁ kR₁ kL₂ kR₂ Lt₁ R₁ Lt₂ R₂ : ℕ} (h21 : 21 < np)
    (hkR₁ : kR₁ < n) (hR₁ : E.getD kR₁ 0 = R₁) (hkL₁ : kL₁ < n) (hL₁ : E.getD kL₁ 0 = Lt₁)
    (hkR₂ : kR₂ < n) (hR₂ : E.getD kR₂ 0 = R₂) (hkL₂ : kL₂ < n) (hL₂ : E.getD kL₂ 0 = Lt₂)
    (hkFR : kFR < n) (hFR : E.getD kFR 0 = FR)
    (hD₁ : Sr2vpeHD Sm Z Dz ν FR dg Lt₁ R₁ (pv 4)) (hD₂ : Sr2vpeHD Sm Z Dz ν FR dg Lt₂ R₂ (pv 4))
    (hF₁ : FR + Lt₁ * pv 4 + R₁ ≤ B) (hF₂ : FR + Lt₂ * pv 4 + R₂ ≤ B)
    (hG : ∀ g ∈ gs, Sr2vpeHG yc ac np B C Q tabs g)
    (hK : ∀ s < pv 12, ∀ g ∈ gs, ∀ c < pv (32 + 16 * g + 7),
      Sr2vpeHK yc ac pv dg C B Lt₁ R₁ s g c ∧ Sr2vpeHK yc ac pv dg C B Lt₂ R₂ s g c ∧
      sr2vpeKV yc ac C pv dg Lt₁ R₁ s g c * Q g + sr2vpeKV yc ac C pv dg Lt₂ R₂ s g c ≤ B)
    {b0 : ℕ} (hb0 : ∀ s < pv 12, ∀ g ∈ gs, ∀ c < pv (32 + 16 * g + 7), sr2vpeOY yc pv s g c ≤ b0)
    {Tm : ℕ} (hTm1 : 1 ≤ Tm) (hTm : ∀ g ∈ gs, ∀ y ∈ tabs g, y ≤ Tm)
    (hTmB : Tm ^ (pv 12 * (gs.map fun g => pv (32 + 16 * g + 7)).sum) ≤ B) {Bv : ℕ}
    (hKv : ∀ s < pv 12, ∀ g ∈ gs, ∀ c < pv (32 + 16 * g + 7),
      16 * (Lt₁ + 2 ^ sr2vpeOY yc pv s g c + 2 ^ yc g + 2) + sr2vpeOY yc pv s g c + 1 ≤ Bv ∧
      16 * (Lt₂ + 2 ^ sr2vpeOY yc pv s g c + 2 ^ yc g + 2) + sr2vpeOY yc pv s g c + 1 ≤ Bv) :
    Sr2lnkrexG W Sm Z Dz ν (sr2vpeXProj kPB kFR yc ac C Q tabs gs n kL₁ kR₁ kL₂ kR₂) E
      (∏ s ∈ range (pv 12), (gs.map fun g => ∏ c ∈ range (pv (32 + 16 * g + 7)),
        (tabs g).getD (sr2vpeKV yc ac C pv dg Lt₁ R₁ s g c * Q g +
          sr2vpeKV yc ac C pv dg Lt₂ R₂ s g c) 0).prod)
      (sr2vpeTProj ac tabs gs pv b0 Bv) := by
  set K := (gs.map fun g => pv (32 + 16 * g + 7)).sum with hKdef
  set v : ℕ → ℕ → ℕ := fun s g => ∏ c ∈ range (pv (32 + 16 * g + 7)),
    (tabs g).getD (sr2vpeKV yc ac C pv dg Lt₁ R₁ s g c * Q g +
      sr2vpeKV yc ac C pv dg Lt₂ R₂ s g c) 0 with hv
  have hvle : ∀ s, ∀ g ∈ gs, v s g ≤ Tm ^ pv (32 + 16 * g + 7) := by
    intro s g hg
    have := prod_le_pow_card (range (pv (32 + 16 * g + 7))) (fun c => (tabs g).getD
      (sr2vpeKV yc ac C pv dg Lt₁ R₁ s g c * Q g + sr2vpeKV yc ac C pv dg Lt₂ R₂ s g c) 0) Tm
      (fun c _ => sr2vpe_getD_le (hTm g hg) _)
    rw [card_range] at this
    exact this
  have hf : ∀ s, (gs.map (v s)).prod ≤ Tm ^ K := fun s =>
    sr2vpe_listprod_le gs (v s) _ (hvle s)
  have h12 := H.hB 12 (by omega)
  have hn12 : Sr2lnkrexG W Sm Z Dz ν (sr2vpeXP kPB 12) E (pv 12) 60 := by
    have := sr2vpe_XP_G H [] (o := 12) (by omega); rwa [List.append_nil] at this
  unfold sr2vpeXProj
  have hw1 : ∀ a, a + 1 ≤ B → (a : ℤ) + 1 ≤ W := fun a h => by
    have := H.w (a := a + 1) h; push_cast at this; exact this
  refine (Sr2lnkrexG.prod (tb := (gs.map fun g => 100 + pv (32 + 16 * g + 7) *
      (sr2vpeTCB b0 Bv (ac g) (tabs g).length + 50) + 20).sum + 10)
    (fun s => (gs.map (v s)).prod) hn12 (hw1 _ (by omega))
    (fun s hs => ?_) (fun j hj => ?_)).mono ?_
  · -- the body at `E ++ [s]`
    have hsB : s ≤ B := by omega
    have hKB : Tm ^ K ≤ B := le_trans (Nat.pow_le_pow_right hTm1 (Nat.le_mul_of_pos_left K
      (by omega))) hTmB
    refine (sr2vpe_MulL_G gs _ (v s) (fun g => pv (32 + 16 * g + 7))
      (fun g => 100 + pv (32 + 16 * g + 7) * (sr2vpeTCB b0 Bv (ac g) (tabs g).length + 50))
      hTm1 (fun g hg => ?_) (hvle s) hKB H.hBW).1
    obtain ⟨hy, ha, h2a, hC, hQ, htab, htl, h11⟩ := hG g hg
    have h7 := H.hB (32 + 16 * g + 7) (by omega)
    have hkk : Sr2lnkrexG W Sm Z Dz ν (sr2vpeXP kPB (32 + 16 * g + 7)) (E ++ [s])
        (pv (32 + 16 * g + 7)) 60 := sr2vpe_XP_G H [s] (by omega)
    refine (Sr2lnkrexG.prod (tb := sr2vpeTCB b0 Bv (ac g) (tabs g).length)
        (fun c => (tabs g).getD (sr2vpeKV yc ac C pv dg Lt₁ R₁ s g c * Q g +
        sr2vpeKV yc ac C pv dg Lt₂ R₂ s g c) 0) hkk (hw1 _ (by omega)) (fun c hc => ?_)
        (fun j hj => ?_)).mono ?_
    · rw [List.append_assoc, List.singleton_append]
      obtain ⟨hK₁, hK₂, hI⟩ := hK s hs g hg c hc
      have hcell := sr2vpe_Cell_G yc ac H (tabs := tabs) h21 h11 hsB (by omega) hy ha h2a hC hQ htab htl
        hkR₁ hR₁ hkL₁ hL₁ hkR₂ hR₂ hkL₂ hL₂ hkFR hFR hD₁ hD₂ hF₁ hF₂ hK₁ hK₂ hI
      refine hcell.mono ?_
      have t1 := sr2vpe_TKey_le (a := ac g) (hb0 s hs g hg c hc) (hKv s hs g hg c hc).1
      have t2 := sr2vpe_TKey_le (a := ac g) (hb0 s hs g hg c hc) (hKv s hs g hg c hc).2
      unfold sr2vpeTCB
      omega
    · have := prod_le_pow_card (range j) (fun c => (tabs g).getD (sr2vpeKV yc ac C pv dg Lt₁ R₁ s g c * Q g +
        sr2vpeKV yc ac C pv dg Lt₂ R₂ s g c) 0) Tm (fun c _ => sr2vpe_getD_le (hTm g hg) _)
      rw [card_range] at this
      have hle : Tm ^ j ≤ Tm ^ K := Nat.pow_le_pow_right hTm1 (le_trans hj (by
        rw [hKdef]; exact List.le_sum_of_mem (List.mem_map_of_mem hg)))
      exact H.w (le_trans this (le_trans hle hKB))
    · omega
  · have := prod_le_pow_card (range j) (fun s => (gs.map (v s)).prod) (Tm ^ K)
      (fun s _ => hf s)
    rw [card_range, ← pow_mul] at this
    exact H.w (le_trans this (le_trans (Nat.pow_le_pow_right hTm1 (by
      rw [mul_comm]; exact Nat.mul_le_mul_right K hj)) hTmB))
  · unfold sr2vpeTProj
    omega

end XG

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
# Projected visible kind RAM, pe: the capped fraction sum as an expression
(`ModSr2LayVisKindProjRamPeVl`)

Prefix `sr2vpe`. Generic. Given the levels `aL i, bL i` (`i < na`) of naturals `A_i, B_i`,
`sr2vpeXVal D cap na ℓ aL bL` computes `sr2lnkreVal D cap (fun i => sr2lnkrePair A_i B_i) na`
(the fold `sr2lnkreF` unrolled with `lett`, then `if D P < cap Q then D P / Q else cap`).
**`sr2vpe_Val_G`**: its value, safety and time.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Vl

variable (D cap : ℕ) (aL bL : ℕ → ℕ)

/-- The pair's numerator `[B ≠ 0] A`. -/
def sr2vpeXPa (j : ℕ) : Sr2lnkrexE := .eq (.v (bL j)) (.c 0) (.c 0) (.v (aL j))

/-- The pair's denominator `B` or `1`. -/
def sr2vpeXPb (j : ℕ) : Sr2lnkrexE := .eq (.v (bL j)) (.c 0) (.c 1) (.v (bL j))

/-- The final value at the levels of `P, Q`. -/
def sr2vpeXFin (pL qL : ℕ) : Sr2lnkrexE :=
  .lt (.mul (.c D) (.v pL)) (.mul (.c cap) (.v qL)) (.div (.mul (.c D) (.v pL)) (.v qL)) (.c cap)

/-- `k` fold steps from pair `j`, at env length `ℓ`, state at levels `pL, qL`. -/
def sr2vpeXF : ℕ → ℕ → ℕ → ℕ → ℕ → Sr2lnkrexE
  | 0, _, _, pL, qL => sr2vpeXFin D cap pL qL
  | k + 1, j, ℓ, pL, qL =>
    .lett (.add (.mul (.v pL) (sr2vpeXPb bL j)) (.mul (sr2vpeXPa aL bL j) (.v qL)))
      (.lett (.mul (.v qL) (sr2vpeXPb bL j)) (sr2vpeXF k (j + 1) (ℓ + 2) ℓ (ℓ + 1)))

/-- **The capped fraction sum** at env length `ℓ`. -/
def sr2vpeXVal (na ℓ : ℕ) : Sr2lnkrexE :=
  .lett (.c 0) (.lett (.c 1) (sr2vpeXF D cap aL bL na 0 (ℓ + 2) ℓ (ℓ + 1)))

end Vl



/-- The final value of a state. -/
def sr2vpeFinV (D cap : ℕ) (s : ℕ × ℕ) : ℕ :=
  if D * s.1 < cap * s.2 then D * s.1 / s.2 else cap

theorem sr2vpe_getD_app_lt {env xs : List ℕ} {k : ℕ} (hk : k < env.length) :
    (env ++ xs).getD k 0 = env.getD k 0 := sr2lnkrexm_getD_left _ hk

theorem sr2vpe_getD_last (env : List ℕ) (x : ℕ) : (env ++ [x]).getD env.length 0 = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]; simp

section VlEv

variable (ν : ℕ → ℤ) (D cap : ℕ) (aL bL : ℕ → ℕ)

/-- The pair of levels `aL j, bL j` at `env`. -/
def sr2vpeFP (env : List ℕ) (j : ℕ) : ℕ × ℕ :=
  sr2lnkrePair (env.getD (aL j) 0) (env.getD (bL j) 0)






end VlEv

/-! ## G lemma -/

theorem sr2vpe_F_le' (f : ℕ → ℕ × ℕ) {na V : ℕ} (hV : ∀ i < na, (f i).1 ≤ V ∧ (f i).2 ≤ V) :
    ∀ j ≤ na, (sr2lnkreF f j).2 ≤ V ^ j ∧ (sr2lnkreF f j).1 ≤ j * V ^ j
  | 0, _ => by simp [sr2lnkreF]
  | j + 1, hj => by
    obtain ⟨h0, h1⟩ := sr2vpe_F_le' f hV j (by omega)
    obtain ⟨ha, hb⟩ := hV j (by omega)
    simp only [sr2lnkreF, sr2lnkreStep, pow_succ]
    refine ⟨Nat.mul_le_mul h0 hb, ?_⟩
    calc (sr2lnkreF f j).1 * (f j).2 + (f j).1 * (sr2lnkreF f j).2
        ≤ j * V ^ j * V + V * V ^ j := Nat.add_le_add (Nat.mul_le_mul h1 hb) (Nat.mul_le_mul ha h0)
      _ = (j + 1) * (V ^ j * V) := by ring

section VlG

variable {W : ℤ} {Sm Z Dz : ℕ} {ν : ℕ → ℤ} (D cap : ℕ) (aL bL : ℕ → ℕ)

/-- The word bound of the fraction sum. -/
def sr2vpeValW (D cap na V : ℕ) : ℕ := (D + cap + 2) * ((na + 1) * V ^ na + V + 2)

/-- The time of the fraction sum. -/
def sr2vpeValT (cap na : ℕ) : ℕ := 320 * na + 30 * cap + 300

theorem sr2vpe_Pab_G (E : List ℕ) {na V : ℕ} (xs : List ℕ) {j : ℕ} (hj : j < na)
    (hab : ∀ j < na, aL j < E.length ∧ bL j < E.length)
    (hV : ∀ i < na, E.getD (aL i) 0 ≤ V ∧ E.getD (bL i) 0 ≤ V) (hV1 : 1 ≤ V)
    (hW : ((V : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W Sm Z Dz ν (sr2vpeXPa aL bL j) (E ++ xs) (sr2vpeFP aL bL E j).1 52 ∧
    Sr2lnkrexG W Sm Z Dz ν (sr2vpeXPb bL j) (E ++ xs) (sr2vpeFP aL bL E j).2 52 := by
  have hw : ∀ a ≤ V, (a : ℤ) ≤ W := fun a h => le_trans (by exact_mod_cast h) hW
  obtain ⟨ha, hb⟩ := hab j hj
  obtain ⟨hVa, hVb⟩ := hV j hj
  have vA : Sr2lnkrexG W Sm Z Dz ν (.v (aL j)) (E ++ xs) (E.getD (aL j) 0) 15 :=
    Sr2lnkrexG.vat (by simp; omega) (sr2vpe_getD_app_lt ha) (hw _ hVa)
  have vB : Sr2lnkrexG W Sm Z Dz ν (.v (bL j)) (E ++ xs) (E.getD (bL j) 0) 15 :=
    Sr2lnkrexG.vat (by simp; omega) (sr2vpe_getD_app_lt hb) (hw _ hVb)
  have c0 : Sr2lnkrexG W Sm Z Dz ν (.c 0) (E ++ xs) 0 10 := Sr2lnkrexG.c (hw 0 (Nat.zero_le _))
  have c1 : Sr2lnkrexG W Sm Z Dz ν (.c 1) (E ++ xs) 1 10 := Sr2lnkrexG.c (hw 1 hV1)
  have ga := Sr2lnkrexG.eq vB c0 (fun _ => c0) (fun _ => vA)
  have gb := Sr2lnkrexG.eq vB c0 (fun _ => c1) (fun _ => vB)
  unfold sr2vpeFP sr2lnkrePair
  by_cases h : E.getD (bL j) 0 = 0
  · simp only [h, ↓reduceIte] at ga gb ⊢
    exact ⟨ga.mono (by omega), gb.mono (by omega)⟩
  · simp only [h, ↓reduceIte] at ga gb ⊢
    exact ⟨ga.mono (by omega), gb.mono (by omega)⟩

theorem sr2vpe_pow_mono {V a b : ℕ} (hV : 1 ≤ V) (h : a ≤ b) : V ^ a ≤ V ^ b :=
  Nat.pow_le_pow_right hV h

/-- **`k` unrolled steps**: value, safety and time. -/
theorem sr2vpe_F_G (E : List ℕ) {na V : ℕ} (hab : ∀ j < na, aL j < E.length ∧ bL j < E.length)
    (hV : ∀ i < na, E.getD (aL i) 0 ≤ V ∧ E.getD (bL i) 0 ≤ V) (hV1 : 1 ≤ V)
    (hW : ((sr2vpeValW D cap na V : ℕ) : ℤ) ≤ W) :
    ∀ (k j : ℕ) (xs : List ℕ) (pL qL : ℕ), j + k = na → pL < (E ++ xs).length →
      qL < (E ++ xs).length →
      (E ++ xs).getD pL 0 = (sr2lnkreF (sr2vpeFP aL bL E) j).1 →
      (E ++ xs).getD qL 0 = (sr2lnkreF (sr2vpeFP aL bL E) j).2 →
      Sr2lnkrexG W Sm Z Dz ν (sr2vpeXF D cap aL bL k j (E ++ xs).length pL qL) (E ++ xs)
        (sr2vpeFinV D cap (sr2lnkreF (sr2vpeFP aL bL E) na)) (320 * k + 30 * cap + 230) := by
  set f := sr2vpeFP aL bL E with hf
  have hfV : ∀ i < na, (f i).1 ≤ V ∧ (f i).2 ≤ V := by
    intro i hi
    obtain ⟨h1, h2⟩ := hV i hi
    by_cases h0 : E.getD (bL i) 0 = 0
    · simp only [hf, sr2vpeFP, sr2lnkrePair, h0, ↓reduceIte]; exact ⟨by omega, hV1⟩
    · simp only [hf, sr2vpeFP, sr2lnkrePair, h0, ↓reduceIte]; exact ⟨h1, h2⟩
  have hFle := sr2vpe_F_le' f hfV
  have hb : ∀ i, 0 < (f i).2 := fun i => sr2lnkre_pair_pos _ _
  set M := (na + 1) * V ^ na + V + 2 with hMdef
  have hMW : ∀ x ≤ M, (x : ℤ) ≤ W := fun x hx => le_trans (by
    have : x ≤ sr2vpeValW D cap na V := le_trans hx (by
      unfold sr2vpeValW; exact Nat.le_mul_of_pos_left _ (by omega))
    exact_mod_cast this) hW
  have hDW : ∀ x ≤ M, (D * x : ℕ) ≤ sr2vpeValW D cap na V ∧ (cap * x : ℕ) ≤ sr2vpeValW D cap na V ∧
      (D * x + x + 1 : ℕ) ≤ sr2vpeValW D cap na V := by
    intro x hx
    unfold sr2vpeValW
    refine ⟨le_trans (Nat.mul_le_mul_left D hx) (Nat.mul_le_mul_right _ (by omega)),
      le_trans (Nat.mul_le_mul_left cap hx) (Nat.mul_le_mul_right _ (by omega)), ?_⟩
    have : (D + 1) * x + 1 ≤ (D + cap + 2) * M := by
      have := Nat.mul_le_mul (show D + 1 ≤ D + cap + 2 by omega) hx
      have : M ≥ 2 := by omega
      nlinarith
    nlinarith
  have hWle : ∀ x, x ≤ sr2vpeValW D cap na V → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  -- state bounds
  have hst : ∀ j ≤ na, (sr2lnkreF f j).1 ≤ (na + 1) * V ^ na ∧ (sr2lnkreF f j).2 ≤ V ^ na := by
    intro j hj
    obtain ⟨h2, h1⟩ := hFle j hj
    refine ⟨le_trans h1 (Nat.mul_le_mul (by omega) (sr2vpe_pow_mono hV1 hj)),
      le_trans h2 (sr2vpe_pow_mono hV1 hj)⟩
  intro k
  induction k with
  | zero =>
    intro j xs pL qL hj hp hq hP hQ
    simp only [Nat.add_zero] at hj
    subst hj
    obtain ⟨hP1, hQ1⟩ := hst j le_rfl
    have hVM : V ^ j ≤ M := by
      have : V ^ j ≤ (j + 1) * V ^ j := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hQ0 := (sr2lnkre_F_spec f hb j).1
    set P := (sr2lnkreF f j).1
    set Q := (sr2lnkreF f j).2
    have vP : Sr2lnkrexG W Sm Z Dz ν (.v pL) (E ++ xs) P 15 :=
      Sr2lnkrexG.vat hp hP (hMW _ (by omega))
    have vQ : Sr2lnkrexG W Sm Z Dz ν (.v qL) (E ++ xs) Q 15 :=
      Sr2lnkrexG.vat hq hQ (hMW _ (by omega))
    obtain ⟨d1, -, d3⟩ := hDW P (by omega)
    obtain ⟨-, c2, -⟩ := hDW Q (by omega)
    have cD : Sr2lnkrexG W Sm Z Dz ν (.c D) (E ++ xs) D 10 :=
      Sr2lnkrexG.c (hWle _ (by unfold sr2vpeValW; nlinarith))
    have cC : Sr2lnkrexG W Sm Z Dz ν (.c cap) (E ++ xs) cap 10 :=
      Sr2lnkrexG.c (hWle _ (by unfold sr2vpeValW; nlinarith))
    have mP := Sr2lnkrexG.mul cD vP (hWle _ d1)
    have mQ := Sr2lnkrexG.mul cC vQ (hWle _ c2)
    obtain ⟨-, -, dM3⟩ := hDW M le_rfl
    have hDPM : D * P ≤ D * M := Nat.mul_le_mul_left _ (by omega)
    have dv := Sr2lnkrexG.div mP vQ hQ0 (hWle _ (by omega))
    have := Sr2lnkrexG.lt mP mQ (tp := 120 + 30 * cap) (fun hlt => dv.mono (by
      have : D * P / Q < cap := (Nat.div_lt_iff_lt_mul hQ0).2 hlt
      unfold srDivNatSteps; omega)) (fun _ => cC)
    simp only [sr2vpeXF, sr2vpeXFin]
    exact this.mono (by omega)
  | succ k ih =>
    intro j xs pL qL hj hp hq hP hQ
    have hjn : j < na := by omega
    obtain ⟨hP1, hQ1⟩ := hst j hjn.le
    obtain ⟨hP2, hQ2⟩ := hst (j + 1) hjn
    obtain ⟨fa, fb⟩ := hfV j hjn
    have hVM : V ^ na ≤ M := by
      have : V ^ na ≤ (na + 1) * V ^ na := Nat.le_mul_of_pos_left _ (by omega)
      omega
    set P := (sr2lnkreF f j).1
    set Q := (sr2lnkreF f j).2
    set P' := (sr2lnkreF f (j + 1)).1
    set Q' := (sr2lnkreF f (j + 1)).2
    have eP' : P' = P * (f j).2 + (f j).1 * Q := rfl
    have eQ' : Q' = Q * (f j).2 := rfl
    obtain ⟨ga, gb⟩ := sr2vpe_Pab_G aL bL E xs hjn hab hV hV1 (W := W) (Sm := Sm) (Z := Z)
      (Dz := Dz) (ν := ν) (hMW _ (by omega))
    obtain ⟨-, gb'⟩ := sr2vpe_Pab_G aL bL E (xs ++ [P']) hjn hab hV hV1 (W := W) (Sm := Sm)
      (Z := Z) (Dz := Dz) (ν := ν) (hMW _ (by omega))
    rw [← List.append_assoc] at gb'
    have vP : Sr2lnkrexG W Sm Z Dz ν (.v pL) (E ++ xs) P 15 :=
      Sr2lnkrexG.vat hp hP (hMW _ (by omega))
    have vQ : Sr2lnkrexG W Sm Z Dz ν (.v qL) (E ++ xs) Q 15 :=
      Sr2lnkrexG.vat hq hQ (hMW _ (by omega))
    have vQ' : Sr2lnkrexG W Sm Z Dz ν (.v qL) ((E ++ xs) ++ [P']) Q 15 :=
      Sr2lnkrexG.vat (by simp at hq ⊢; omega) (by rw [sr2vpe_getD_app_lt hq, hQ]) (hMW _ (by omega))
    have hPb : P * (f j).2 ≤ P' := by rw [eP']; exact Nat.le_add_right _ _
    have hPa : (f j).1 * Q ≤ P' := by rw [eP']; exact Nat.le_add_left _ _
    have hP'M : P' ≤ M := le_trans hP2 (by omega)
    have hQ'M : Q' ≤ M := le_trans hQ2 hVM
    have m1 := Sr2lnkrexG.mul vP gb (hMW _ (le_trans hPb hP'M))
    have m2 := Sr2lnkrexG.mul ga vQ (hMW _ (le_trans hPa hP'M))
    have a1 := Sr2lnkrexG.add m1 m2 (hMW _ (by rw [← eP']; exact hP'M))
    rw [← eP'] at a1
    have m3 := Sr2lnkrexG.mul vQ' gb' (hMW _ (by rw [← eQ']; exact hQ'M))
    rw [← eQ'] at m3
    have hih := ih (j + 1) (xs ++ [P', Q']) (E ++ xs).length ((E ++ xs).length + 1) (by omega)
      (by simp) (by simp; omega)
      (by rw [show E ++ (xs ++ [P', Q']) = (E ++ xs) ++ [P'] ++ [Q'] by simp,
            sr2vpe_getD_app_lt (by simp), sr2vpe_getD_last])
      (by rw [show E ++ (xs ++ [P', Q']) = ((E ++ xs) ++ [P']) ++ [Q'] by simp,
            show (E ++ xs).length + 1 = ((E ++ xs) ++ [P']).length by simp; omega,
            sr2vpe_getD_last])
    rw [show E ++ (xs ++ [P', Q']) = ((E ++ xs) ++ [P']) ++ [Q'] by simp,
      show (((E ++ xs) ++ [P']) ++ [Q']).length = (E ++ xs).length + 2 by simp; omega] at hih
    have l2 := Sr2lnkrexG.lett m3 hih
    have l1 := Sr2lnkrexG.lett a1 l2
    simp only [sr2vpeXF]
    exact l1.mono (by omega)

/-- **The capped fraction sum**: value, safety and time. -/
theorem sr2vpe_Val_G (E : List ℕ) {na V : ℕ} (hab : ∀ j < na, aL j < E.length ∧ bL j < E.length)
    (hV : ∀ i < na, E.getD (aL i) 0 ≤ V ∧ E.getD (bL i) 0 ≤ V) (hV1 : 1 ≤ V)
    (hW : ((sr2vpeValW D cap na V : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W Sm Z Dz ν (sr2vpeXVal D cap aL bL na E.length) E
      (sr2lnkreVal D cap (sr2vpeFP aL bL E) na) (sr2vpeValT cap na) := by
  have hWb : ∀ x ≤ sr2vpeValW D cap na V, (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hge : 2 ≤ sr2vpeValW D cap na V := by
    unfold sr2vpeValW
    exact le_trans (show 2 ≤ 2 * 1 by omega) (Nat.mul_le_mul (by omega) (by omega))
  have h := sr2vpe_F_G (W := W) (Sm := Sm) (Z := Z) (Dz := Dz) (ν := ν) D cap aL bL E hab hV hV1
    hW na 0 [0, 1] E.length (E.length + 1) (by omega) (by simp) (by simp)
    (by rw [show E ++ [0, 1] = (E ++ [0]) ++ [1] by simp, sr2vpe_getD_app_lt (by simp),
      sr2vpe_getD_last]; rfl)
    (by rw [show E ++ [0, 1] = (E ++ [0]) ++ [1] by simp,
      show E.length + 1 = (E ++ [0]).length by simp, sr2vpe_getD_last]; rfl)
  rw [show E ++ [0, 1] = (E ++ [0]) ++ [1] by simp] at h
  have hl : ((E ++ [0]) ++ [1] : List ℕ).length = E.length + 2 := by simp
  rw [hl] at h
  have c0 : Sr2lnkrexG W Sm Z Dz ν (.c 0) E 0 10 := Sr2lnkrexG.c (hWb 0 (Nat.zero_le _))
  have c1 : Sr2lnkrexG W Sm Z Dz ν (.c 1) (E ++ [0]) 1 10 := Sr2lnkrexG.c (hWb 1 (by omega))
  have := Sr2lnkrexG.lett c0 (Sr2lnkrexG.lett c1 h)
  unfold sr2vpeXVal sr2vpeValT
  exact this.mono (by omega)

end VlG

end APSPResearch.Modular.SharedRows

namespace APSPResearch.Modular.SharedRows

theorem sr2vpe_F_congr {f g : ℕ → ℕ × ℕ} : ∀ {n : ℕ}, (∀ i < n, f i = g i) →
    sr2lnkreF f n = sr2lnkreF g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sr2lnkreF]
    rw [sr2vpe_F_congr (fun i hi => h i (by omega)), h n (by omega)]

theorem sr2vpe_Val_congr (D cap : ℕ) {f g : ℕ → ℕ × ℕ} {n : ℕ} (h : ∀ i < n, f i = g i) :
    sr2lnkreVal D cap f n = sr2lnkreVal D cap g n := by
  unfold sr2lnkreVal; rw [sr2vpe_F_congr h]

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
# Projected visible kind RAM, pe: the tag pair sum and the alternative chain
(`ModSr2LayVisKindProjRamPeAs`)

Prefix `sr2vpe`. Generic in two sub-builders: the weight `wqE l₁ n` and the factor
`fE l₁ R₁ l₂ R₂ n` (levels, environment length `n`).

* `sr2vpeXA wqE fE lnK lBt lLen n` (weight `wqE l₁ n`, once per first tag) computes
  `Σ_{l₁, l₂ < 2^nK} [l₁ ≠ l₂] wq l₁ · 2^(R₁+R₂) · f l₁ l₂` with `R_i = sr2lvkdpeR Bt len l_i`
  (**`sr2vpe_A_G`**).
* `sr2vpeXAc aE lLen lZ D cap n0 na` binds `A(α, len)` and `A(α, 0)` for every `α < na`, then runs the
  capped fraction sum (**`sr2vpe_Ac_G`**).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section As

variable (wqE : ℕ → ℕ → Sr2lnkrexE) (fE : ℕ → ℕ → ℕ → ℕ → ℕ → Sr2lnkrexE)

/-- `min Bt (len − Bt·l)`. -/
def sr2vpeXRm (lBt lLen l : ℕ) : Sr2lnkrexE :=
  .lt (.v lBt) (.sub (.v lLen) (.mul (.v lBt) (.v l))) (.v lBt)
    (.sub (.v lLen) (.mul (.v lBt) (.v l)))

/-- The body at environment length `n + 3` (level `n` the first tag, `n + 1` its weight, `n + 2`
the second tag). -/
def sr2vpeXBd (lBt lLen n : ℕ) : Sr2lnkrexE :=
  .eq (.v n) (.v (n + 2)) (.c 0)
    (.lett (sr2vpeXRm lBt lLen n) (.lett (sr2vpeXRm lBt lLen (n + 2))
      (.mul (.mul (.v (n + 1)) (.pow2 (.add (.v (n + 3)) (.v (n + 4)))))
        (fE n (n + 3) (n + 2) (n + 4) (n + 5)))))

/-- **The tag pair sum** at environment length `n`. The weight depends on the first tag only and
is computed once per first tag (`wqE l₁ n`, environment length `n + 1`). -/
def sr2vpeXA (lnK lBt lLen n : ℕ) : Sr2lnkrexE :=
  .red .sum (.pow2 (.v lnK)) (.c 0)
    (.lett (wqE n (n + 1)) (.red .sum (.pow2 (.v lnK)) (.c 0) (sr2vpeXBd fE lBt lLen n)))

end As

/-- The value of the tag pair sum. -/
def sr2vpeAv (nK Bt len : ℕ) (wq : ℕ → ℕ) (fv : ℕ → ℕ → ℕ) : ℕ :=
  ∑ l₁ ∈ range (2 ^ nK), ∑ l₂ ∈ range (2 ^ nK),
    if l₁ = l₂ then 0 else
      wq l₁ * 2 ^ (sr2lvkdpeR Bt len l₁ + sr2lvkdpeR Bt len l₂) * fv l₁ l₂

/-- The time of the tag pair sum: one weight per first tag, one factor per pair. -/
def sr2vpeAT (nK Bt tw tf : ℕ) : ℕ :=
  130 + 30 * nK + 2 ^ nK * (tw + 2 ^ nK * (tf + 60 * Bt + 1000) + 30 * nK + 400)

/-- The word bound needed by the tag pair sum. -/
def sr2vpeAW (nK Bt len Mw Mf : ℕ) : ℕ :=
  2 ^ nK * 2 ^ nK * (Mw * 2 ^ (2 * Bt) * Mf) + Bt * 2 ^ nK + len + 2 ^ nK + 2 ^ (2 * Bt) +
    2 * Bt + nK + 2

theorem sr2vpe_R_le (Bt len l : ℕ) : sr2lvkdpeR Bt len l ≤ Bt := by
  unfold sr2lvkdpeR; exact min_le_left _ _

section AsG

variable {W : ℤ} {Sm Z Dz : ℕ} {ν : ℕ → ℤ}
variable (wqE : ℕ → ℕ → Sr2lnkrexE) (fE : ℕ → ℕ → ℕ → ℕ → ℕ → Sr2lnkrexE)

theorem sr2vpe_Rm_G (E : List ℕ) {lBt lLen l Bt len x : ℕ} (hBt : lBt < E.length)
    (hBt' : E.getD lBt 0 = Bt) (hLen : lLen < E.length) (hLen' : E.getD lLen 0 = len)
    (hl : l < E.length) (hl' : E.getD l 0 = x) (hV : ((Bt * x + len + Bt + x : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W Sm Z Dz ν (sr2vpeXRm lBt lLen l) E (sr2lvkdpeR Bt len x) 250 := by
  have hw : ∀ a ≤ Bt * x + len + Bt + x, (a : ℤ) ≤ W := fun a h =>
    le_trans (by exact_mod_cast h) hV
  have vB : Sr2lnkrexG W Sm Z Dz ν (.v lBt) E Bt 15 := by
    have := Sr2lnkrexG.v (W := W) (S := Sm) (PB := Z) (D := Dz) (ν := ν) hBt
      (by rw [hBt']; exact hw _ (by omega)); rwa [hBt'] at this
  have vL : Sr2lnkrexG W Sm Z Dz ν (.v lLen) E len 15 := by
    have := Sr2lnkrexG.v (W := W) (S := Sm) (PB := Z) (D := Dz) (ν := ν) hLen
      (by rw [hLen']; exact hw _ (by omega)); rwa [hLen'] at this
  have vl : Sr2lnkrexG W Sm Z Dz ν (.v l) E x 15 := by
    have := Sr2lnkrexG.v (W := W) (S := Sm) (PB := Z) (D := Dz) (ν := ν) hl
      (by rw [hl']; exact hw _ (by omega)); rwa [hl'] at this
  have m := Sr2lnkrexG.mul vB vl (hw _ (by omega))
  have sb := Sr2lnkrexG.sub vL m
  have := Sr2lnkrexG.lt vB sb (fun _ => vB) (fun _ => sb)
  unfold sr2vpeXRm sr2lvkdpeR
  rw [show min Bt (len - Bt * x) = if Bt < len - Bt * x then Bt else len - Bt * x by
    split_ifs with h <;> omega]
  exact this.mono (by omega)

theorem sr2vpe_getD_r (E xs : List ℕ) (i : ℕ) : (E ++ xs).getD (E.length + i) 0 = xs.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega)]
  congr 2; omega

theorem sr2vpe_getD_l {E : List ℕ} (xs : List ℕ) {k : ℕ} (hk : k < E.length) :
    (E ++ xs).getD k 0 = E.getD k 0 := sr2lnkrexm_getD_left _ hk

theorem sr2vpe_AW_facts (nK Bt len Mw Mf : ℕ) :
    2 ^ nK + nK + 1 ≤ sr2vpeAW nK Bt len Mw Mf ∧ len ≤ sr2vpeAW nK Bt len Mw Mf ∧
    2 ^ (2 * Bt) + 2 * Bt + 1 ≤ sr2vpeAW nK Bt len Mw Mf ∧
    Bt * 2 ^ nK + len + Bt + 2 ^ nK ≤ sr2vpeAW nK Bt len Mw Mf ∧
    2 ^ nK * 2 ^ nK * (Mw * 2 ^ (2 * Bt) * Mf) ≤ sr2vpeAW nK Bt len Mw Mf ∧
    2 * Bt ≤ sr2vpeAW nK Bt len Mw Mf := by
  unfold sr2vpeAW
  generalize 2 ^ nK * 2 ^ nK * (Mw * 2 ^ (2 * Bt) * Mf) = X
  generalize Bt * 2 ^ nK = Y
  generalize 2 ^ nK = T
  generalize 2 ^ (2 * Bt) = P
  omega

/-- **The tag pair sum**: value, safety and time. -/
theorem sr2vpe_A_G (E : List ℕ) {lnK lBt lLen nK Bt len Mw Mf tw tf : ℕ} {wq : ℕ → ℕ}
    {fv : ℕ → ℕ → ℕ}
    (hnK : lnK < E.length) (hnK' : E.getD lnK 0 = nK) (hBt : lBt < E.length)
    (hBt' : E.getD lBt 0 = Bt) (hLen : lLen < E.length) (hLen' : E.getD lLen 0 = len)
    (hMf : 1 ≤ Mf) (hV : ((sr2vpeAW nK Bt len Mw Mf : ℕ) : ℤ) ≤ W)
    (hwq : ∀ l₁ < 2 ^ nK, wq l₁ ≤ Mw ∧
      Sr2lnkrexG W Sm Z Dz ν (wqE E.length (E.length + 1)) (E ++ [l₁]) (wq l₁) tw)
    (hf : ∀ l₁ < 2 ^ nK, ∀ l₂ < 2 ^ nK, l₁ ≠ l₂ →
      fv l₁ l₂ ≤ Mf ∧ Sr2lnkrexG W Sm Z Dz ν
        (fE E.length (E.length + 3) (E.length + 2) (E.length + 4) (E.length + 5))
        (E ++ [l₁, wq l₁, l₂, sr2lvkdpeR Bt len l₁, sr2lvkdpeR Bt len l₂]) (fv l₁ l₂) tf) :
    Sr2lnkrexG W Sm Z Dz ν (sr2vpeXA wqE fE lnK lBt lLen E.length) E
      (sr2vpeAv nK Bt len wq fv) (sr2vpeAT nK Bt tw tf) := by
  have F := sr2vpe_AW_facts nK Bt len Mw Mf
  generalize sr2vpeAW nK Bt len Mw Mf = V at F hV
  obtain ⟨F1, F2, F3, F4, F5, F6⟩ := F
  set n := E.length with hn
  set T := 2 ^ nK with hT
  set M := Mw * 2 ^ (2 * Bt) * Mf with hM
  have hw : ∀ a ≤ V, (a : ℤ) ≤ W := fun a h => le_trans (by exact_mod_cast h) hV
  have hT1 : 1 ≤ T := Nat.one_le_two_pow
  have hMw : Mw * 2 ^ (2 * Bt) ≤ M := Nat.le_mul_of_pos_right _ hMf
  have hMw' : Mw ≤ Mw * 2 ^ (2 * Bt) := Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
  have hMV : M ≤ V := by
    have : M ≤ T * T * M := Nat.le_mul_of_pos_left _ (Nat.mul_pos hT1 hT1)
    omega
  set term : ℕ → ℕ → ℕ := fun l₁ l₂ => if l₁ = l₂ then 0 else
    wq l₁ * 2 ^ (sr2lvkdpeR Bt len l₁ + sr2lvkdpeR Bt len l₂) * fv l₁ l₂ with hterm
  have hRR : ∀ l₁ l₂, sr2lvkdpeR Bt len l₁ + sr2lvkdpeR Bt len l₂ ≤ 2 * Bt := fun l₁ l₂ => by
    have := sr2vpe_R_le Bt len l₁; have := sr2vpe_R_le Bt len l₂; omega
  have hP : ∀ l₁ l₂, 2 ^ (sr2lvkdpeR Bt len l₁ + sr2lvkdpeR Bt len l₂) ≤ 2 ^ (2 * Bt) :=
    fun l₁ l₂ => Nat.pow_le_pow_right (by norm_num) (hRR l₁ l₂)
  have htm : ∀ l₁ < T, ∀ l₂ < T, term l₁ l₂ ≤ M := by
    intro l₁ h₁ l₂ h₂
    simp only [hterm]
    split_ifs with h
    · exact Nat.zero_le _
    · exact Nat.mul_le_mul (Nat.mul_le_mul (hwq l₁ h₁).1 (hP l₁ l₂)) (hf l₁ h₁ l₂ h₂ h).1
  have hin : ∀ l₁ < T, ∑ l₂ ∈ range T, term l₁ l₂ ≤ T * M := fun l₁ h₁ => by
    have := sum_le_card_nsmul (range T) (term l₁) M (fun l₂ h₂ => htm l₁ h₁ l₂ (mem_range.1 h₂))
    simpa using this
  have hout : ∑ l₁ ∈ range T, ∑ l₂ ∈ range T, term l₁ l₂ ≤ T * T * M := by
    have := sum_le_card_nsmul (range T) _ (T * M) (fun l₁ h₁ => hin l₁ (mem_range.1 h₁))
    simp at this; rw [mul_assoc]; exact this
  -- the loop count
  have hnKG : ∀ xs : List ℕ, Sr2lnkrexG W Sm Z Dz ν (.pow2 (.v lnK)) (E ++ xs) T (65 + 30 * nK) := by
    intro xs
    have v := Sr2lnkrexG.vat (W := W) (S := Sm) (PB := Z) (D := Dz) (ν := ν)
      (env := E ++ xs) (k := lnK) (by simp; omega) (by rw [sr2vpe_getD_l xs hnK, hnK']) (hw nK (by omega))
    exact (Sr2lnkrexG.pow2 v (hw _ (by omega))).mono (by omega)
  have hT1W : (T : ℤ) + 1 ≤ W := by have := hw (T + 1) (by omega); push_cast at this; exact this
  -- the body
  have hbody : ∀ l₁ < T, ∀ l₂ < T, Sr2lnkrexG W Sm Z Dz ν (sr2vpeXBd fE lBt lLen n)
      (E ++ [l₁, wq l₁] ++ [l₂]) (term l₁ l₂) (tf + 60 * Bt + 800) := by
    intro l₁ h₁ l₂ h₂
    have e1 : (E ++ [l₁, wq l₁] ++ [l₂]).getD n 0 = l₁ := by
      rw [List.append_assoc, hn]; exact sr2vpe_getD_r E _ 0
    have e2 : (E ++ [l₁, wq l₁] ++ [l₂]).getD (n + 2) 0 = l₂ := by
      rw [List.append_assoc, hn]; exact sr2vpe_getD_r E _ 2
    have hl2 : (E ++ [l₁, wq l₁] ++ [l₂]).length = n + 3 := by simp [hn]
    have v1 := Sr2lnkrexG.vat (W := W) (S := Sm) (PB := Z) (D := Dz) (ν := ν)
      (env := E ++ [l₁, wq l₁] ++ [l₂]) (k := n) (by omega) e1 (hw l₁ (by omega))
    have v2 := Sr2lnkrexG.vat (W := W) (S := Sm) (PB := Z) (D := Dz) (ν := ν)
      (env := E ++ [l₁, wq l₁] ++ [l₂]) (k := n + 2) (by omega) e2 (hw l₂ (by omega))
    have c0 : Sr2lnkrexG W Sm Z Dz ν (.c 0) (E ++ [l₁, wq l₁] ++ [l₂]) 0 10 :=
      Sr2lnkrexG.c (hw 0 (Nat.zero_le _))
    set R₁ := sr2lvkdpeR Bt len l₁
    set R₂ := sr2lvkdpeR Bt len l₂
    have hq : l₁ ≠ l₂ → Sr2lnkrexG W Sm Z Dz ν
        (.lett (sr2vpeXRm lBt lLen n) (.lett (sr2vpeXRm lBt lLen (n + 2))
          (.mul (.mul (.v (n + 1)) (.pow2 (.add (.v (n + 3)) (.v (n + 4)))))
            (fE n (n + 3) (n + 2) (n + 4) (n + 5)))))
        (E ++ [l₁, wq l₁] ++ [l₂]) (wq l₁ * 2 ^ (R₁ + R₂) * fv l₁ l₂)
        (tf + 60 * Bt + 700) := by
      intro hne
      have hBl : ∀ l < T, Bt * l + len + Bt + l ≤ V := fun l hl => by
        have : Bt * l ≤ Bt * T := Nat.mul_le_mul_left _ hl.le
        omega
      have r1 := sr2vpe_Rm_G (W := W) (Sm := Sm) (Z := Z) (Dz := Dz) (ν := ν)
        (E ++ [l₁, wq l₁] ++ [l₂]) (lBt := lBt) (lLen := lLen) (l := n)
        (by simp; omega) (by rw [List.append_assoc, sr2vpe_getD_l _ hBt, hBt'])
        (by simp; omega) (by rw [List.append_assoc, sr2vpe_getD_l _ hLen, hLen'])
        (by omega) e1 (hw _ (hBl l₁ h₁))
      have r2 := sr2vpe_Rm_G (W := W) (Sm := Sm) (Z := Z) (Dz := Dz) (ν := ν)
        (E ++ [l₁, wq l₁] ++ [l₂] ++ [R₁]) (lBt := lBt) (lLen := lLen) (l := n + 2)
        (by simp; omega) (by rw [List.append_assoc, List.append_assoc, sr2vpe_getD_l _ hBt, hBt'])
        (by simp; omega)
        (by rw [List.append_assoc, List.append_assoc, sr2vpe_getD_l _ hLen, hLen'])
        (by simp; omega) (by rw [sr2vpe_getD_l _ (by omega), e2]) (hw _ (hBl l₂ h₂))
      have eE : E ++ [l₁, wq l₁] ++ [l₂] ++ [R₁] ++ [R₂] = E ++ [l₁, wq l₁, l₂, R₁, R₂] := by
        simp
      obtain ⟨hwqM, -⟩ := hwq l₁ h₁
      obtain ⟨hfM, gf⟩ := hf l₁ h₁ l₂ h₂ hne
      have g1 : (E ++ [l₁, wq l₁, l₂, R₁, R₂]).getD (n + 1) 0 = wq l₁ := by
        rw [hn]; exact sr2vpe_getD_r E _ 1
      have g3 : (E ++ [l₁, wq l₁, l₂, R₁, R₂]).getD (n + 3) 0 = R₁ := by
        rw [hn]; exact sr2vpe_getD_r E _ 3
      have g4 : (E ++ [l₁, wq l₁, l₂, R₁, R₂]).getD (n + 4) 0 = R₂ := by
        rw [hn]; exact sr2vpe_getD_r E _ 4
      have hl5 : (E ++ [l₁, wq l₁, l₂, R₁, R₂]).length = n + 5 := by simp [hn]
      have hR₁ := sr2vpe_R_le Bt len l₁
      have hR₂ := sr2vpe_R_le Bt len l₂
      have vw := Sr2lnkrexG.vat (W := W) (S := Sm) (PB := Z) (D := Dz) (ν := ν)
        (env := E ++ [l₁, wq l₁, l₂, R₁, R₂]) (k := n + 1) (by omega) g1
        (hw _ (by omega))
      have v3 := Sr2lnkrexG.vat (W := W) (S := Sm) (PB := Z) (D := Dz) (ν := ν)
        (env := E ++ [l₁, wq l₁, l₂, R₁, R₂]) (k := n + 3) (by omega) g3 (hw R₁ (by omega))
      have v4 := Sr2lnkrexG.vat (W := W) (S := Sm) (PB := Z) (D := Dz) (ν := ν)
        (env := E ++ [l₁, wq l₁, l₂, R₁, R₂]) (k := n + 4) (by omega) g4 (hw R₂ (by omega))
      have a := Sr2lnkrexG.add v3 v4 (hw _ (by omega))
      have hRl : R₁ + R₂ ≤ 2 * Bt := hRR l₁ l₂
      have hPl : 2 ^ (R₁ + R₂) ≤ 2 ^ (2 * Bt) := hP l₁ l₂
      have p := Sr2lnkrexG.pow2 a (hw _ (by omega))
      have hm1 : wq l₁ * 2 ^ (R₁ + R₂) ≤ M :=
        le_trans (Nat.mul_le_mul hwqM (hP l₁ l₂)) hMw
      have hm2 : wq l₁ * 2 ^ (R₁ + R₂) * fv l₁ l₂ ≤ M :=
        Nat.mul_le_mul (Nat.mul_le_mul hwqM (hP l₁ l₂)) hfM
      have m1 := Sr2lnkrexG.mul vw p (hw _ (le_trans hm1 hMV))
      have m2 := Sr2lnkrexG.mul m1 gf (hw _ (le_trans hm2 hMV))
      rw [← eE] at m2
      have l2 := Sr2lnkrexG.lett r2 m2
      have l1 := Sr2lnkrexG.lett r1 l2
      refine l1.mono ?_
      omega
    have := Sr2lnkrexG.eq v1 v2 (fun _ => c0) hq
    unfold sr2vpeXBd
    simp only [hterm]
    refine (this.mono ?_)
    omega
  -- the loops
  have hinner : ∀ l₁ < T, Sr2lnkrexG W Sm Z Dz ν
      (.red .sum (.pow2 (.v lnK)) (.c 0) (sr2vpeXBd fE lBt lLen n)) (E ++ [l₁, wq l₁])
      (∑ l₂ ∈ range T, term l₁ l₂) (105 + 30 * nK + T * (tf + 60 * Bt + 850)) := by
    intro l₁ h₁
    have := Sr2lnkrexG.sum (term l₁) (hnKG [l₁, wq l₁]) hT1W (fun l₂ h₂ => hbody l₁ h₁ l₂ h₂)
      (hw _ (le_trans (hin l₁ h₁) (by
        have : T * M ≤ T * T * M := by
          rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hT1
        omega)))
    exact this.mono (by ring_nf; omega)
  have hlet : ∀ l₁ < T, Sr2lnkrexG W Sm Z Dz ν
      (.lett (wqE n (n + 1)) (.red .sum (.pow2 (.v lnK)) (.c 0) (sr2vpeXBd fE lBt lLen n)))
      (E ++ [l₁]) (∑ l₂ ∈ range T, term l₁ l₂)
      (tw + (105 + 30 * nK + T * (tf + 60 * Bt + 850)) + 15) := by
    intro l₁ h₁
    have hi := hinner l₁ h₁
    rw [show E ++ [l₁, wq l₁] = E ++ [l₁] ++ [wq l₁] by simp] at hi
    exact Sr2lnkrexG.lett (hwq l₁ h₁).2 hi
  have := Sr2lnkrexG.sum (fun l₁ => ∑ l₂ ∈ range T, term l₁ l₂) (hnKG []) hT1W
    (fun l₁ h₁ => by rw [List.append_nil]; exact hlet l₁ h₁) (hw _ (by omega))
  rw [List.append_nil] at this
  unfold sr2vpeXA sr2vpeAv sr2vpeAT
  rw [← hT]
  refine this.mono ?_
  have : T * (tw + (105 + 30 * nK + T * (tf + 60 * Bt + 850)) + 15 + 50) ≤
      T * (tw + T * (tf + 60 * Bt + 1000) + 30 * nK + 400) := Nat.mul_le_mul_left _ (by
    have : T * (tf + 60 * Bt + 850) ≤ T * (tf + 60 * Bt + 1000) :=
      Nat.mul_le_mul_left _ (by omega)
    omega)
  omega

end AsG

/-! ## The alternative chain -/

/-- Bind `A(α, len)` and `A(α, 0)` for `α` from `α₀`, `k` times, then the capped fraction sum. -/
def sr2vpeXAc (aE : ℕ → ℕ → ℕ → Sr2lnkrexE) (lLen lZ D cap n0 na : ℕ) :
    ℕ → ℕ → ℕ → Sr2lnkrexE
  | 0, _, n => sr2vpeXVal D cap (fun i => n0 + 2 * i) (fun i => n0 + 2 * i + 1) na n
  | k + 1, α, n => .lett (aE α lLen n) (.lett (aE α lZ (n + 1)) (sr2vpeXAc aE lLen lZ D cap n0 na k
      (α + 1) (n + 2)))

/-- The bound values. -/
def sr2vpePl (Ap A0 : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | α + 1 => sr2vpePl Ap A0 α ++ [Ap α, A0 α]

theorem sr2vpe_Pl_len (Ap A0 : ℕ → ℕ) : ∀ α, (sr2vpePl Ap A0 α).length = 2 * α
  | 0 => rfl
  | α + 1 => by simp [sr2vpePl, sr2vpe_Pl_len Ap A0 α]; ring

theorem sr2vpe_Pl_get (Ap A0 : ℕ → ℕ) : ∀ α, ∀ i < α,
    (sr2vpePl Ap A0 α).getD (2 * i) 0 = Ap i ∧ (sr2vpePl Ap A0 α).getD (2 * i + 1) 0 = A0 i
  | 0, i, h => absurd h (Nat.not_lt_zero _)
  | α + 1, i, h => by
    simp only [sr2vpePl]
    rcases Nat.lt_or_ge i α with hi | hi
    · have hl := sr2vpe_Pl_len Ap A0 α
      rw [sr2vpe_getD_l _ (by omega), sr2vpe_getD_l _ (by omega)]
      exact sr2vpe_Pl_get Ap A0 α i hi
    · have hi' : i = α := by omega
      subst hi'
      have hl := sr2vpe_Pl_len Ap A0 i
      rw [← hl]
      exact ⟨sr2vpe_getD_r _ [Ap i, A0 i] 0, sr2vpe_getD_r _ [Ap i, A0 i] 1⟩

section ChG

variable {W : ℤ} {Sm Z Dz : ℕ} {ν : ℕ → ℤ}

/-- **The alternative chain**: value, safety and time. -/
theorem sr2vpe_Ac_G (aE : ℕ → ℕ → ℕ → Sr2lnkrexE) (lLen lZ D cap na : ℕ) (E0 : List ℕ)
    {Ap A0 : ℕ → ℕ} {tA V : ℕ}
    (hA : ∀ α < na, ∀ xs : List ℕ, xs.length = 2 * α →
      Sr2lnkrexG W Sm Z Dz ν (aE α lLen (E0.length + 2 * α)) (E0 ++ xs) (Ap α) tA ∧
      Sr2lnkrexG W Sm Z Dz ν (aE α lZ (E0.length + 2 * α + 1)) (E0 ++ xs ++ [Ap α]) (A0 α) tA)
    (hV : ∀ i < na, Ap i ≤ V ∧ A0 i ≤ V) (hV1 : 1 ≤ V)
    (hW : ((sr2vpeValW D cap na V : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W Sm Z Dz ν (sr2vpeXAc aE lLen lZ D cap E0.length na na 0 E0.length) E0
      (sr2lnkreVal D cap (fun i => sr2lnkrePair (Ap i) (A0 i)) na)
      (na * (2 * tA + 30) + sr2vpeValT cap na) := by
  set n0 := E0.length with hn0
  have key : ∀ k α, α + k = na →
      Sr2lnkrexG W Sm Z Dz ν (sr2vpeXAc aE lLen lZ D cap n0 na k α (n0 + 2 * α))
        (E0 ++ sr2vpePl Ap A0 α)
        (sr2lnkreVal D cap (fun i => sr2lnkrePair (Ap i) (A0 i)) na)
        (k * (2 * tA + 30) + sr2vpeValT cap na) := by
    intro k
    induction k with
    | zero =>
      intro α hα
      simp only [Nat.add_zero] at hα
      subst hα
      have hlen : (E0 ++ sr2vpePl Ap A0 α).length = n0 + 2 * α := by
        simp [sr2vpe_Pl_len, hn0]
      have hget : ∀ i < α, (E0 ++ sr2vpePl Ap A0 α).getD (n0 + 2 * i) 0 = Ap i ∧
          (E0 ++ sr2vpePl Ap A0 α).getD (n0 + 2 * i + 1) 0 = A0 i := fun i hi => by
        rw [hn0, sr2vpe_getD_r, add_assoc, sr2vpe_getD_r]
        exact sr2vpe_Pl_get Ap A0 α i hi
      have := sr2vpe_Val_G (W := W) (Sm := Sm) (Z := Z) (Dz := Dz) (ν := ν) D cap
        (fun i => n0 + 2 * i) (fun i => n0 + 2 * i + 1) (E0 ++ sr2vpePl Ap A0 α) (na := α)
        (fun j hj => ⟨by omega, by omega⟩)
        (fun i hi => by rw [(hget i hi).1, (hget i hi).2]; exact hV i hi) hV1 hW
      rw [hlen, sr2vpe_Val_congr D cap (g := fun i => sr2lnkrePair (Ap i) (A0 i))
        (fun i hi => by simp only [sr2vpeFP]; rw [(hget i hi).1, (hget i hi).2])] at this
      simpa [sr2vpeXAc] using this
    | succ k ih =>
      intro α hα
      have hlt : α < na := by omega
      have hl := sr2vpe_Pl_len Ap A0 α
      obtain ⟨g1, g2⟩ := hA α hlt (sr2vpePl Ap A0 α) hl
      have hi := ih (α + 1) (by omega)
      rw [show sr2vpePl Ap A0 (α + 1) = sr2vpePl Ap A0 α ++ [Ap α, A0 α] from rfl,
        show E0 ++ (sr2vpePl Ap A0 α ++ [Ap α, A0 α]) = E0 ++ sr2vpePl Ap A0 α ++ [Ap α] ++ [A0 α]
          by simp,
        show n0 + 2 * (α + 1) = n0 + 2 * α + 1 + 1 by ring] at hi
      have := Sr2lnkrexG.lett g1 (Sr2lnkrexG.lett g2 hi)
      simp only [sr2vpeXAc]
      refine this.mono ?_
      ring_nf; omega
  have := key na 0 (by omega)
  simpa [sr2vpePl] using this

end ChG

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
# Projected visible kind RAM, pe: the string-cell product at the instance
(`ModSr2LayVisKindProjRamPeXi`)

Prefix `sr2vpe`. **`sr2vpe_XI_G`**: at the projected param block (`Seg ν PB sr2lvkpRamPar`), with
the prefix digits at `FR`, the instance of `sr2vpeXProj` (constants `sr2lvkpYc/Ac`, `sr2vpeC/Q`,
tables `sr2vpeTabs L W α`, groups `sr2vpeGs`) at two tags `l₁, l₂ < 2^{nK}` with fixed bits
`R_i = sr2lvkdpeR Bt |pre| l_i` has the value `sr2vpePSC L W η N es α pre l₁ l₂` (the projected
high-cylinder sum of ModSr2LayVisKindProjRamPeTq), is safe, and runs in
`sr2vpeTProj … nK (sr2vpeBv nK)` steps. The word hypotheses are the constants `sr2vpeKG`, its
power over the cells, `sr2vpeBv nK` and the digit addresses; the chunk bound
`ChunkBits ≤ nK` (`sr2lvkprd_hchunk`) is a hypothesis.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-- The per-group constants of the string-cell product (summed over the groups). -/
noncomputable def sr2vpeKG (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (α : ℕ) : ℕ :=
  ∑ g ∈ range L.nb, (sr2lvkpYc L W g + 2 * sr2lvkpAc L W g + 2 ^ sr2lvkpAc L W g + 1 +
    sr2vpeC L W g + sr2vpeQ L W g * sr2vpeQ L W g + (sr2vpeTabs L W α g).sum +
    (sr2vpeTabs L W α g).length)

/-- The value bound of the chunk long divisions. -/
def sr2vpeBv (nK : ℕ) : ℕ := 16 * (3 * 2 ^ nK + 2) + nK + 1

section Xi

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ} {N : ℕ}
  {es : List ℕ}

theorem sr2vpe_KG_term (α : ℕ) {g : ℕ} (hg : g < L.nb) :
    sr2lvkpYc L W g + 2 * sr2lvkpAc L W g + 2 ^ sr2lvkpAc L W g + 1 +
      sr2vpeC L W g + sr2vpeQ L W g * sr2vpeQ L W g + (sr2vpeTabs L W α g).sum +
      (sr2vpeTabs L W α g).length ≤ sr2vpeKG L W α := by
  unfold sr2vpeKG
  exact single_le_sum (f := fun g => sr2lvkpYc L W g + 2 * sr2lvkpAc L W g +
    2 ^ sr2lvkpAc L W g + 1 + sr2vpeC L W g + sr2vpeQ L W g * sr2vpeQ L W g +
    (sr2vpeTabs L W α g).sum + (sr2vpeTabs L W α g).length) (fun _ _ => Nat.zero_le _)
    (mem_range.2 hg)

theorem sr2vpe_Q_pos (g : ℕ) : 1 ≤ sr2vpeQ L W g := by
  unfold sr2vpeQ; have := sr2vpe_C_pos L W g; have : 1 ≤ 2 ^ sr2lvkpYc L W g := Nat.one_le_two_pow
  exact Nat.one_le_iff_ne_zero.2 (by positivity)

theorem sr2vpe_gs_P {g : ℕ} (h : g ∈ sr2vpeGs L W) : sr2lvkpIsP L W g = true := by
  unfold sr2vpeGs at h
  exact (List.mem_filter.1 h).2

/-- A cell ends within `t · RepW`. -/
theorem sr2vpe_cell_end (x : ℕ → ℕ) {s g c : ℕ} (hs : s < sr2lvkpT L W η N es)
    (hg : g ∈ sr2vpeGs L W) (hc : c < sr2lvkpKk L W η N es g) :
    s * sr2lvkpRepW L W η N es x + sr2lvkprpPre L W η N es x g + c * x g + x g ≤
      sr2lvkpT L W η N es * sr2lvkpRepW L W η N es x :=
  sr2lvkpc_off_end (t := sr2lvkpT L W η N es) (H := L.nb) (P := sr2lvkpIsP L W)
    (kk := sr2lvkpKk L W η N es) x (q := (s, g, c)) ⟨hs, sr2vpe_gs_lt hg, sr2vpe_gs_P hg, hc⟩

theorem sr2vpe_getD_lt2 {pre : List ℕ} (hpre : ∀ x ∈ pre, x < 2) (i : ℕ) : pre.getD i 0 < 2 := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : pre[i]? with _ | x
  · simp
  · simpa using hpre x (List.mem_of_getElem? h)

/-- The fixed bits of a tag end within the prefix (or are empty). -/
theorem sr2vpe_R_in {Bt len l i : ℕ} (hi : i < l * Bt + sr2lvkdpeR Bt len l) (hl : l * Bt ≤ i) :
    i < len := by
  have h1 : sr2lvkdpeR Bt len l ≤ len - l * Bt := by
    unfold sr2lvkdpeR; rw [Nat.mul_comm Bt l]; exact min_le_right _ _
  omega

variable {W' : ℤ} {Sm Z Dz : ℕ} {ν : ℕ → ℤ} {kPB n : ℕ} {E : List ℕ} {PB B : ℕ} {pv : ℕ → ℕ}

set_option maxHeartbeats 8000000 in
/-- **The string-cell product at the instance.** -/
theorem sr2vpe_XI_G (H : Sr2vpeHP W' Sm Z Dz ν kPB n E PB (sr2lvkprpNp L.nb) B pv)
    (hS : Seg ν PB (sr2lvkpRamPar S L W η N es)) (α : ℕ) {pre : List ℕ} {FR l₁ l₂ : ℕ}
    {kFR kL₁ kR₁ kL₂ kR₂ : ℕ}
    (hkFR : kFR < n) (hFR : E.getD kFR 0 = FR) (hkL₁ : kL₁ < n) (hL₁ : E.getD kL₁ 0 = l₁)
    (hkR₁ : kR₁ < n)
    (hR₁ : E.getD kR₁ 0 = sr2lvkdpeR (sr2lvkpBt L W η N es) pre.length l₁)
    (hkL₂ : kL₂ < n) (hL₂ : E.getD kL₂ 0 = l₂) (hkR₂ : kR₂ < n)
    (hR₂ : E.getD kR₂ 0 = sr2lvkdpeR (sr2lvkpBt L W η N es) pre.length l₂)
    (hl₁ : l₁ < 2 ^ (sr2lvkpGd L W N es).nK) (hl₂ : l₂ < 2 ^ (sr2lvkpGd L W N es).nK)
    (hpre : ∀ x ∈ pre, x < 2)
    (hdig : ∀ i < pre.length, FR + i < Sm ∧ (FR + i < Z ∨ Z + Dz ≤ FR + i) ∧
      ν (FR + i) = (pre.getD i 0 : ℤ))
    (hchunk : sr2lvkpChunkBits L W η N es ≤ (sr2lvkpGd L W N es).nK)
    (hBv : sr2vpeBv (sr2lvkpGd L W N es).nK ≤ B) (hKG : sr2vpeKG L W α ≤ B)
    (hTB : (sr2vpeKG L W α + 1) ^ (sr2lvkpT L W η N es *
      ((sr2vpeGs L W).map (sr2lvkpKk L W η N es)).sum) ≤ B)
    (hFB : FR + 2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es + sr2lvkpBt L W η N es ≤ B) :
    Sr2lnkrexG W' Sm Z Dz ν (sr2vpeXProj kPB kFR (sr2lvkpYc L W) (sr2lvkpAc L W) (sr2vpeC L W)
        (sr2vpeQ L W) (sr2vpeTabs L W α) (sr2vpeGs L W) n kL₁ kR₁ kL₂ kR₂) E
      (sr2vpePSC L W η N es α pre l₁ l₂)
      (sr2vpeTProj (sr2lvkpAc L W) (sr2vpeTabs L W α) (sr2vpeGs L W) pv
        (sr2lvkpGd L W N es).nK (sr2vpeBv (sr2lvkpGd L W N es).nK)) := by
  set nK := (sr2lvkpGd L W N es).nK with hnK
  set Bt := sr2lvkpBt L W η N es with hBt
  set R₁ := sr2lvkdpeR Bt pre.length l₁ with hR₁d
  set R₂ := sr2lvkdpeR Bt pre.length l₂ with hR₂d
  set dg : ℕ → ℕ := fun i => pre.getD i 0 with hdgd
  have hdg2 : ∀ i, dg i < 2 := fun i => sr2vpe_getD_lt2 hpre i
  have hBtd : Bt = (sr2lvkpGd L W N es).Bt +
      sr2lvkpT L W η N es * sr2lvkpRepW L W η N es (sr2lvkpAc L W) := hBt
  clear_value Bt
  -- the param values
  obtain ⟨h4, h5, h7, h11, h12, h20, h21⟩ := sr2vpe_pv_hdr hS
  rw [H.hpv] at h4 h5 h7 h11 h12 h20 h21
  rw [← hBt] at h4
  have hgrp : ∀ g ∈ sr2vpeGs L W, pv (32 + 16 * g + 7) = sr2lvkpKk L W η N es g ∧
      pv (32 + 16 * g + 10) = sr2lvkprpPre L W η N es (sr2lvkpYc L W) g ∧
      pv (32 + 16 * g + 11) = sr2lvkprpPre L W η N es (sr2lvkpAc L W) g := fun g hg => by
    obtain ⟨a, b, c⟩ := sr2vpe_pv_grp hS (sr2vpe_gs_lt hg)
    rw [H.hpv] at a b c
    exact ⟨a, b, c⟩
  have hBdt : (sr2lvkpGd L W N es).Bt = (sr2lvkpGd L W N es).NF + (sr2lvkpGd L W N es).NO := rfl
  have hCB : sr2lvkpChunkBits L W η N es =
      sr2lvkpT L W η N es * sr2lvkpRepW L W η N es (sr2lvkpYc L W) := rfl
  have hnKr : sr2lvkpNKr L W η N es = nK - sr2lvkpChunkBits L W η N es := rfl
  -- cell offsets
  have hOY : ∀ s < pv 12, ∀ g ∈ sr2vpeGs L W, ∀ c < pv (32 + 16 * g + 7),
      sr2vpeOY (sr2lvkpYc L W) pv s g c + sr2lvkpYc L W g ≤ nK := by
    intro s hs g hg c hc
    obtain ⟨k7, k10, -⟩ := hgrp g hg
    rw [h12] at hs; rw [k7] at hc
    have e := sr2vpe_cell_end (sr2lvkpYc L W) hs hg hc
    unfold sr2vpeOY
    rw [h11, h20, k10]
    omega
  have hOA : ∀ s < pv 12, ∀ g ∈ sr2vpeGs L W, ∀ c < pv (32 + 16 * g + 7),
      sr2vpeOA (sr2lvkpAc L W) pv s g c + sr2lvkpAc L W g ≤ Bt := by
    intro s hs g hg c hc
    obtain ⟨k7, -, k11⟩ := hgrp g hg
    rw [h12] at hs; rw [k7] at hc
    have e := sr2vpe_cell_end (sr2lvkpAc L W) hs hg hc
    unfold sr2vpeOA
    rw [h5, h7, h21, k11]
    omega
  -- key values
  have hKVQ : ∀ (Lt R s g c : ℕ), g ∈ sr2vpeGs L W →
      sr2vpeKV (sr2lvkpYc L W) (sr2lvkpAc L W) (sr2vpeC L W) pv dg Lt R s g c < sr2vpeQ L W g := by
    intro Lt R s g c _
    rw [sr2vpe_KV_eq]
    exact sr2vpe_key_lt (Nat.mod_lt _ (Nat.two_pow_pos _)) (min_le_right _ _)
      (sr2vpe_fp_lt fun q _ => hdg2 _)
  have hpow : ∀ a b : ℕ, a ≤ b → 2 ^ a ≤ 2 ^ b := fun a b h => Nat.pow_le_pow_right (by norm_num) h
  have hKcell : ∀ {Lt R : ℕ}, Lt < 2 ^ nK → ∀ s < pv 12, ∀ g ∈ sr2vpeGs L W,
      ∀ c < pv (32 + 16 * g + 7),
      Sr2vpeHK (sr2lvkpYc L W) (sr2lvkpAc L W) pv dg (sr2vpeC L W) B Lt R s g c ∧
      16 * (Lt + 2 ^ sr2vpeOY (sr2lvkpYc L W) pv s g c + 2 ^ sr2lvkpYc L W g + 2) +
        sr2vpeOY (sr2lvkpYc L W) pv s g c + 1 ≤ sr2vpeBv nK := by
    intro Lt R hLt s hs g hg c hc
    have e1 := hOY s hs g hg c hc
    have e2 := hOA s hs g hg c hc
    have p1 := hpow _ _ (show sr2vpeOY (sr2lvkpYc L W) pv s g c ≤ nK by omega)
    have p2 := hpow _ _ (show sr2lvkpYc L W g ≤ nK by omega)
    have hBvd : 16 * (Lt + 2 ^ sr2vpeOY (sr2lvkpYc L W) pv s g c + 2 ^ sr2lvkpYc L W g + 2) +
        sr2vpeOY (sr2lvkpYc L W) pv s g c + 1 ≤ sr2vpeBv nK := by
      unfold sr2vpeBv; omega
    have hq := hKVQ Lt R s g c hg
    have hT := sr2vpe_KG_term (L := L) (W := W) α (sr2vpe_gs_lt hg)
    have hQQ : sr2vpeQ L W g ≤ sr2vpeQ L W g * sr2vpeQ L W g :=
      Nat.le_mul_of_pos_left _ (sr2vpe_Q_pos g)
    have k1 : 16 * (Lt + 2 ^ sr2vpeOY (sr2lvkpYc L W) pv s g c + 2 ^ sr2lvkpYc L W g + 2) +
        sr2vpeOY (sr2lvkpYc L W) pv s g c + 1 ≤ B := le_trans hBvd hBv
    have hQK : sr2vpeQ L W g * sr2vpeQ L W g ≤ B := le_trans (le_trans (le_trans
      (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)) hT) hKG
    have k3 : sr2vpeKV (sr2lvkpYc L W) (sr2lvkpAc L W) (sr2vpeC L W) pv dg Lt R s g c ≤ B :=
      le_trans (le_trans hq.le hQQ) hQK
    have : Bt ≤ B := le_trans (Nat.le_add_left _ _) hFB
    exact ⟨⟨k1, by omega, k3⟩, hBvd⟩
  -- the digit hypotheses
  have hRle : ∀ l, sr2lvkdpeR Bt pre.length l ≤ Bt := fun l => sr2vpe_R_le _ _ _
  have hHD : ∀ l, Sr2vpeHD Sm Z Dz ν FR dg l (sr2lvkdpeR Bt pre.length l) (pv 4) := by
    intro l
    refine ⟨fun i hi hli => ?_⟩
    rw [h4] at hi hli
    have hin := sr2vpe_R_in hi hli
    obtain ⟨d1, d2, d3⟩ := hdig i hin
    exact ⟨d1, d2, d3, by have := hdg2 i; omega⟩
  have hFl : ∀ l < 2 ^ nK, FR + l * pv 4 + sr2lvkdpeR Bt pre.length l ≤ B := by
    intro l hl
    rw [h4]
    have : l * Bt ≤ 2 ^ nK * Bt := Nat.mul_le_mul_right _ hl.le
    have := hRle l
    omega
  -- the group constants
  have hG : ∀ g ∈ sr2vpeGs L W, Sr2vpeHG (sr2lvkpYc L W) (sr2lvkpAc L W) (sr2lvkprpNp L.nb) B
      (sr2vpeC L W) (sr2vpeQ L W) (sr2vpeTabs L W α) g := by
    intro g hg
    have hgl := sr2vpe_gs_lt hg
    have hT := le_trans (sr2vpe_KG_term (L := L) (W := W) α hgl) hKG
    have : 1 ≤ 2 ^ sr2lvkpAc L W g := Nat.one_le_two_pow
    have hQQ : sr2vpeQ L W g ≤ sr2vpeQ L W g * sr2vpeQ L W g :=
      Nat.le_mul_of_pos_left _ (sr2vpe_Q_pos g)
    refine ⟨by omega, by omega, by omega, by omega, by omega, fun y hy => ?_, by omega,
      by unfold sr2lvkprpNp; omega⟩
    have := List.le_sum_of_mem hy
    omega
  have hTm : ∀ g ∈ sr2vpeGs L W, ∀ y ∈ sr2vpeTabs L W α g, y ≤ sr2vpeKG L W α + 1 := by
    intro g hg y hy
    have hT := sr2vpe_KG_term (L := L) (W := W) α (sr2vpe_gs_lt hg)
    have : 1 ≤ 2 ^ sr2lvkpAc L W g := Nat.one_le_two_pow
    have := List.le_sum_of_mem hy
    omega
  have hcells : pv 12 * ((sr2vpeGs L W).map fun g => pv (32 + 16 * g + 7)).sum =
      sr2lvkpT L W η N es * ((sr2vpeGs L W).map (sr2lvkpKk L W η N es)).sum := by
    rw [h12]
    congr 2
    exact List.map_congr_left fun g hg => (hgrp g hg).1
  -- the G lemma
  have G := sr2vpe_Proj_G (sr2lvkpYc L W) (sr2lvkpAc L W) H (FR := FR) (dg := dg)
    (C := sr2vpeC L W) (Q := sr2vpeQ L W) (tabs := sr2vpeTabs L W α) (gs := sr2vpeGs L W)
    (kFR := kFR) (by unfold sr2lvkprpNp; omega) hkR₁ hR₁ hkL₁ hL₁ hkR₂ hR₂ hkL₂ hL₂ hkFR hFR
    (hHD l₁) (hHD l₂) (hFl l₁ hl₁) (hFl l₂ hl₂) hG
    (fun s hs g hg c hc => by
      obtain ⟨k1, -⟩ := hKcell hl₁ s hs g hg c hc
      obtain ⟨k2, -⟩ := hKcell hl₂ s hs g hg c hc
      have q1 := hKVQ l₁ R₁ s g c hg
      have q2 := hKVQ l₂ R₂ s g c hg
      have hT := le_trans (sr2vpe_KG_term (L := L) (W := W) α (sr2vpe_gs_lt hg)) hKG
      have : 1 ≤ 2 ^ sr2lvkpAc L W g := Nat.one_le_two_pow
      have := sr2vpe_idx_lt q1 q2
      exact ⟨k1, k2, by omega⟩)
    (b0 := nK) (fun s hs g hg c hc => by have := hOY s hs g hg c hc; omega)
    (Tm := sr2vpeKG L W α + 1) (by omega) hTm (by rw [hcells]; exact hTB)
    (Bv := sr2vpeBv nK)
    (fun s hs g hg c hc => ⟨(hKcell (R := 0) hl₁ s hs g hg c hc).2,
      (hKcell (R := 0) hl₂ s hs g hg c hc).2⟩)
  -- the value
  have hpvf : pv = fun o => (ν (PB + o)).toNat := funext fun o => (H.hpv o).symm
  have hv := sr2vpe_proj_val (S := S) (η := η) (N := N) (es := es) α ν E H.hn dg hdg2 H.hk hkFR
    hkL₁ hkR₁ hkL₂ hkR₂ H.hPB hFR hL₁ hR₁ hL₂ hR₂ hS (by rw [← hBt]; exact hRle l₁)
    (by rw [← hBt]; exact hRle l₂)
    (fun i hi hli => by rw [← hBt] at hi hli; exact (hdig i (sr2vpe_R_in hi hli)).2.2)
    (fun i hi hli => by rw [← hBt] at hi hli; exact (hdig i (sr2vpe_R_in hi hli)).2.2)
  refine ⟨?_, G.2.1, G.2.2⟩
  rw [hv]
  unfold sr2vpePSC
  rw [← hBt]
  congr 1 <;> funext q <;> simp only [hdgd, sr2lvkdpeD] <;> congr 1 <;> ring

end Xi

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
# Projected visible kind RAM, pe: the factor builder of a tag pair (`ModSr2LayVisKindProjRamPeFe`)

Prefix `sr2vpe`. `sr2vpeXFe L W α kPB kFR kBt kNF kNc kBd l₁ R₁ l₂ R₂ n` is the `fE` sub-builder of
`sr2vpeXA` (ModSr2LayVisKindProjRamPeAs): it binds `B_i = FR + Bt·l_i` and `r_i = min R_i Bd`, then
multiplies the dense factor sum `sr2lvkdpxDS` (layout `sr2vpeLay`: field `k` of group `j` at
`PB + 32 + k + 16 j`, the separate-floor factor `sr2lvkdpxFacS` over `sr2vpeTA/TQ/TS L α`) by
the string-cell product `sr2vpeXProj`.

**`sr2vpe_Fe_G`**: its value is `sr2vpeDS (sr2vpeFD α) pre l₁ l₂ · sr2vpePSC α pre l₁ l₂`
(the factor `DS · PSC` of `sr2vpeA`), it is safe, and it runs in
`sr2lvkdpxTDS … + sr2vpeTProj … + 400` steps.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-- The layout of the dense geometry fields in the projected param block. -/
def sr2vpeLay : Sr2lvkdpxLay := ⟨fun k => 32 + k, fun _ => 16⟩

/-- **The factor builder** (levels of `l₁, R₁, l₂, R₂`, environment length `n`). -/
noncomputable def sr2vpeXFe (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (α kPB kFR kBt kNF kNc kBd : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Sr2lnkrexE := fun l₁ R₁ l₂ R₂ n =>
  .lett (.add (.v kFR) (.mul (.v kBt) (.v l₁)))
  (.lett (.lt (.v R₁) (.v kBd) (.v R₁) (.v kBd))
  (.lett (.add (.v kFR) (.mul (.v kBt) (.v l₂)))
  (.lett (.lt (.v R₂) (.v kBd) (.v R₂) (.v kBd))
    (.mul (sr2lvkdpxDS L.nb sr2vpeLay ⟨kPB, kNF, kNc, n, n + 1, n + 2, n + 3⟩
        (sr2lvkdpxFacS (sr2vpeTA L α) (sr2vpeTQ L α) (sr2vpeTS L α)) (n + 4))
      (sr2vpeXProj kPB kFR (sr2lvkpYc L W) (sr2lvkpAc L W) (sr2vpeC L W) (sr2vpeQ L W)
        (sr2vpeTabs L W α) (sr2vpeGs L W) (n + 4) l₁ R₁ l₂ R₂)))))

/-- The table bound of alternative `α`. -/
noncomputable def sr2vpeKf (L : Sr2LaySpec) (α : ℕ) : ℕ :=
  ∑ j ∈ range L.nb, ((sr2lvkpzxU L α j).num.natAbs + (sr2lvkpzxU L α j).den) + L.nb + 1

/-- The maximal cell width of the dense geometry. -/
noncomputable def sr2vpeWm (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (N : ℕ) (es : List ℕ) : ℕ :=
  (range L.nb).sup fun j => (range ((sr2lvkpGd L W N es).nc + 1)).sup fun c =>
    max (sr2lvkdpxCwF (sr2lvkdpxFG (sr2lvkpGd L W N es)) ((sr2lvkpGd L W N es).nc + 1) j c)
      (sr2lvkdpxCwO (sr2lvkdpxFG (sr2lvkpGd L W N es)) ((sr2lvkpGd L W N es).nc + 1) j c)

/-- The time of the factor builder. -/
noncomputable def sr2vpeTFe (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (N : ℕ) (es : List ℕ)
    (α : ℕ) (pv : ℕ → ℕ) (nK : ℕ) : ℕ :=
  sr2lvkdpxTDS L.nb (sr2lvkpGd L W N es).nc (sr2lvkpGd L W N es).Bt (sr2vpeWm L W N es)
      (sr2lvkdpxTFJ L.nb (sr2vpeKf L α) (sr2vpeWm L W N es)) +
    sr2vpeTProj (sr2lvkpAc L W) (sr2vpeTabs L W α) (sr2vpeGs L W) pv nK (sr2vpeBv nK) + 400

section Fe

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ} {N : ℕ}
  {es : List ℕ}

theorem sr2vpe_wm_le {j c : ℕ} (hj : j < L.nb) (hc : c < (sr2lvkpGd L W N es).nc + 1) :
    sr2lvkdpxCwF (sr2lvkdpxFG (sr2lvkpGd L W N es)) ((sr2lvkpGd L W N es).nc + 1) j c ≤
      sr2vpeWm L W N es ∧
    sr2lvkdpxCwO (sr2lvkdpxFG (sr2lvkpGd L W N es)) ((sr2lvkpGd L W N es).nc + 1) j c ≤
      sr2vpeWm L W N es := by
  have h1 := Finset.le_sup (f := fun c =>
    max (sr2lvkdpxCwF (sr2lvkdpxFG (sr2lvkpGd L W N es)) ((sr2lvkpGd L W N es).nc + 1) j c)
      (sr2lvkdpxCwO (sr2lvkdpxFG (sr2lvkpGd L W N es)) ((sr2lvkpGd L W N es).nc + 1) j c))
    (mem_range.2 hc)
  have h2 := Finset.le_sup (f := fun j => (range ((sr2lvkpGd L W N es).nc + 1)).sup fun c =>
    max (sr2lvkdpxCwF (sr2lvkdpxFG (sr2lvkpGd L W N es)) ((sr2lvkpGd L W N es).nc + 1) j c)
      (sr2lvkdpxCwO (sr2lvkdpxFG (sr2lvkpGd L W N es)) ((sr2lvkpGd L W N es).nc + 1) j c))
    (mem_range.2 hj)
  have h := le_trans h1 h2
  unfold sr2vpeWm
  exact ⟨le_trans (le_max_left _ _) h, le_trans (le_max_right _ _) h⟩

theorem sr2vpe_tabOk (α : ℕ) :
    Sr2lvkdpxTabOk (sr2vpeTA L α) (sr2vpeTQ L α) (sr2vpeTS L α) L.nb (sr2vpeKf L α) := by
  have hle : ∀ j < L.nb, (sr2lvkpzxU L α j).num.natAbs + (sr2lvkpzxU L α j).den ≤
      sr2vpeKf L α := fun j hj => by
    unfold sr2vpeKf
    have := single_le_sum (f := fun j => (sr2lvkpzxU L α j).num.natAbs + (sr2lvkpzxU L α j).den)
      (fun _ _ => Nat.zero_le _) (mem_range.2 hj)
    omega
  refine ⟨by simp [sr2vpeTA, sr2lvkdpxTA], by simp [sr2vpeTQ, sr2lvkdpxTQ],
    by simp [sr2vpeTS, sr2lvkdpxTS], fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    by unfold sr2vpeKf; omega⟩
  · simp only [sr2vpeTA, sr2lvkdpxTA, List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    have := hle j j.isLt; omega
  · simp only [sr2vpeTQ, sr2lvkdpxTQ, List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    have := hle j j.isLt; have := (sr2lvkpzxU L α j).den_pos; omega
  · simp only [sr2vpeTS, sr2lvkdpxTS, List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    split_ifs <;> omega

/-- The dense geometry fields in the param block. -/
theorem sr2vpe_geo_mem {ν : ℕ → ℤ} {PB : ℕ} (hS : Seg ν PB (sr2lvkpRamPar S L W η N es)) {k j : ℕ}
    (hk : k < 6) (hj : j < L.nb) :
    ν (PB + (sr2vpeLay.oa k + sr2vpeLay.st k * j)) =
      (sr2lvkdpxFG (sr2lvkpGd L W N es) k j : ℤ) := by
  have e : sr2vpeLay.oa k + sr2vpeLay.st k * j = sr2lvkprpOffG j k := by
    simp only [sr2vpeLay, sr2lvkprpOffG]; ring
  rw [e, sr2lvkpRamPar_get hS (by unfold sr2lvkprpOffG sr2lvkprpNp; omega),
    sr2lvkprpF_grp _ _ _ _ _ _ j k (by omega)]
  interval_cases k <;> simp [sr2lvkprpGrp, hj, sr2lvkdpxFG]

variable {W' : ℤ} {Sm Z Dz : ℕ} {ν : ℕ → ℤ} {kPB n : ℕ} {E : List ℕ} {PB B : ℕ} {pv : ℕ → ℕ}

/-- The param hypotheses survive extending the environment. -/
theorem Sr2vpeHP.app {np : ℕ} (H : Sr2vpeHP W' Sm Z Dz ν kPB n E PB np B pv) (xs : List ℕ) :
    Sr2vpeHP W' Sm Z Dz ν kPB (n + xs.length) (E ++ xs) PB np B pv :=
  ⟨by simp [H.hn], by have := H.hk; omega, by rw [sr2vpe_getD_E H.hn xs H.hk]; exact H.hPB, H.hpv,
    H.hrd, H.hB, H.hBW⟩

set_option maxHeartbeats 8000000 in
/-- **The factor builder at the instance.** -/
theorem sr2vpe_Fe_G (H : Sr2vpeHP W' Sm Z Dz ν kPB n E PB (sr2lvkprpNp L.nb) B pv)
    (hS : Seg ν PB (sr2lvkpRamPar S L W η N es)) (α : ℕ) {pre : List ℕ} {FR l₁ l₂ : ℕ}
    {kFR kBt kNF kNc kBd kL₁ kR₁ kL₂ kR₂ : ℕ}
    (hkFR : kFR < n) (hFR : E.getD kFR 0 = FR)
    (hkBt : kBt < n) (hBt : E.getD kBt 0 = sr2lvkpBt L W η N es)
    (hkNF : kNF < n) (hNF : E.getD kNF 0 = (sr2lvkpGd L W N es).NF)
    (hkNc : kNc < n) (hNc : E.getD kNc 0 = (sr2lvkpGd L W N es).nc)
    (hkBd : kBd < n) (hBd : E.getD kBd 0 = (sr2lvkpGd L W N es).Bt)
    (hkL₁ : kL₁ < n) (hL₁ : E.getD kL₁ 0 = l₁) (hkR₁ : kR₁ < n)
    (hR₁ : E.getD kR₁ 0 = sr2lvkdpeR (sr2lvkpBt L W η N es) pre.length l₁)
    (hkL₂ : kL₂ < n) (hL₂ : E.getD kL₂ 0 = l₂) (hkR₂ : kR₂ < n)
    (hR₂ : E.getD kR₂ 0 = sr2lvkdpeR (sr2lvkpBt L W η N es) pre.length l₂)
    (hl₁ : l₁ < 2 ^ (sr2lvkpGd L W N es).nK) (hl₂ : l₂ < 2 ^ (sr2lvkpGd L W N es).nK)
    (hpre : ∀ x ∈ pre, x < 2)
    (hdig : ∀ i < pre.length, FR + i < Sm ∧ (FR + i < Z ∨ Z + Dz ≤ FR + i) ∧
      ν (FR + i) = (pre.getD i 0 : ℤ))
    (hchunk : sr2lvkpChunkBits L W η N es ≤ (sr2lvkpGd L W N es).nK)
    (hBv : sr2vpeBv (sr2lvkpGd L W N es).nK ≤ B) (hKG : sr2vpeKG L W α ≤ B)
    (hTB : (sr2vpeKG L W α + 1) ^ (sr2lvkpT L W η N es *
      ((sr2vpeGs L W).map (sr2lvkpKk L W η N es)).sum) ≤ B)
    (hFB : FR + 2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es + sr2lvkpBt L W η N es ≤ B)
    (hWY : (sr2lvkdpxWY (sr2vpeKf L α) (sr2vpeWm L W N es) : ℤ) ≤ W')
    (hWB : (sr2lvkdpxWB L.nb (sr2lvkpGd L W N es).nc (sr2lvkpGd L W N es).Bt (sr2vpeKf L α) : ℤ) ≤
      W')
    (hSW : (Sm : ℤ) ≤ W') (h16 : (16 : ℤ) ≤ W')
    (hMW : ((sr2vpeDS L W η N es (sr2vpeFD L W N es α) pre l₁ l₂ *
      sr2vpePSC L W η N es α pre l₁ l₂ : ℕ) : ℤ) ≤ W') :
    Sr2lnkrexG W' Sm Z Dz ν (sr2vpeXFe L W α kPB kFR kBt kNF kNc kBd kL₁ kR₁ kL₂ kR₂ n) E
      (sr2vpeDS L W η N es (sr2vpeFD L W N es α) pre l₁ l₂ * sr2vpePSC L W η N es α pre l₁ l₂)
      (sr2vpeTFe L W N es α pv (sr2lvkpGd L W N es).nK) := by
  set Bt := sr2lvkpBt L W η N es with hBtd
  set G := sr2lvkpGd L W N es with hG
  set R₁ := sr2lvkdpeR Bt pre.length l₁ with hR₁d
  set R₂ := sr2lvkdpeR Bt pre.length l₂ with hR₂d
  clear_value Bt
  have hw : ∀ a ≤ B, (a : ℤ) ≤ W' := fun a h => H.w h
  have hnE : E.length = n := H.hn
  have hR₁le : R₁ ≤ Bt := sr2vpe_R_le _ _ _
  have hR₂le : R₂ ≤ Bt := sr2vpe_R_le _ _ _
  have hBtB : Bt ≤ B := le_trans (Nat.le_add_left _ _) hFB
  have hlB : ∀ l < 2 ^ G.nK, FR + Bt * l ≤ B := fun l hl => by
    have : Bt * l ≤ 2 ^ G.nK * Bt := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hl.le
    omega
  have hlB' : ∀ l < 2 ^ G.nK, l ≤ B := fun l hl => by
    have : 2 ^ G.nK ≤ sr2vpeBv G.nK := by unfold sr2vpeBv; omega
    omega
  have hBdB : G.Bt ≤ B := by
    have : G.Bt ≤ Bt := by rw [hBtd]; exact Nat.le_add_right _ _
    omega
  -- the four bindings
  set B₁ := FR + Bt * l₁ with hB₁
  set B₂ := FR + Bt * l₂ with hB₂
  set r₁ := min R₁ G.Bt with hr₁
  set r₂ := min R₂ G.Bt with hr₂
  have gB : ∀ (xs : List ℕ) (l k : ℕ), k < n → E.getD k 0 = l → l < 2 ^ G.nK →
      Sr2lnkrexG W' Sm Z Dz ν (.add (.v kFR) (.mul (.v kBt) (.v k))) (E ++ xs) (FR + Bt * l) 85 := by
    intro xs l k hk hkl hl
    have v1 := Sr2lnkrexG.vat (W := W') (S := Sm) (PB := Z) (D := Dz) (ν := ν) (env := E ++ xs)
      (k := kFR) (by simp; omega) (by rw [sr2vpe_getD_E hnE xs hkFR, hFR]) (hw FR (by omega))
    have v2 := Sr2lnkrexG.vat (W := W') (S := Sm) (PB := Z) (D := Dz) (ν := ν) (env := E ++ xs)
      (k := kBt) (by simp; omega) (by rw [sr2vpe_getD_E hnE xs hkBt, hBt]) (hw Bt hBtB)
    have v3 := Sr2lnkrexG.vat (W := W') (S := Sm) (PB := Z) (D := Dz) (ν := ν) (env := E ++ xs)
      (k := k) (by simp; omega) (by rw [sr2vpe_getD_E hnE xs hk, hkl]) (hw l (hlB' l hl))
    have m := Sr2lnkrexG.mul v2 v3 (hw _ (by have := hlB l hl; omega))
    exact Sr2lnkrexG.add v1 m (hw _ (hlB l hl))
  have gr : ∀ (xs : List ℕ) (R k : ℕ), k < n → E.getD k 0 = R → R ≤ Bt →
      Sr2lnkrexG W' Sm Z Dz ν (.lt (.v k) (.v kBd) (.v k) (.v kBd)) (E ++ xs) (min R G.Bt) 57 := by
    intro xs R k hk hkR hR
    have v1 := Sr2lnkrexG.vat (W := W') (S := Sm) (PB := Z) (D := Dz) (ν := ν) (env := E ++ xs)
      (k := k) (by simp; omega) (by rw [sr2vpe_getD_E hnE xs hk, hkR]) (hw R (by omega))
    have v2 := Sr2lnkrexG.vat (W := W') (S := Sm) (PB := Z) (D := Dz) (ν := ν) (env := E ++ xs)
      (k := kBd) (by simp; omega) (by rw [sr2vpe_getD_E hnE xs hkBd, hBd]) (hw _ hBdB)
    have := Sr2lnkrexG.lt v1 v2 (fun _ => v1) (fun _ => v2)
    rw [sr2vpe_lt_min] at this
    exact this.mono (by omega)
  have g1 := gB [] l₁ kL₁ hkL₁ hL₁ hl₁
  have g2 := gr [B₁] R₁ kR₁ hkR₁ hR₁ hR₁le
  have g3 := gB [B₁, r₁] l₂ kL₂ hkL₂ hL₂ hl₂
  have g4 := gr [B₁, r₁, B₂] R₂ kR₂ hkR₂ hR₂ hR₂le
  rw [List.append_nil] at g1
  -- the body environment
  set E4 := E ++ [B₁, r₁, B₂, r₂] with hE4
  have hl4 : E4.length = n + 4 := by simp [hE4, hnE]
  have gl : ∀ {k}, k < n → E4.getD k 0 = E.getD k 0 := fun hk => sr2vpe_getD_E hnE _ hk
  have gi : ∀ i < 4, E4.getD (n + i) 0 = [B₁, r₁, B₂, r₂].getD i 0 := fun i _ => by
    rw [hE4, ← hnE]; exact sr2vpe_getD_r E _ i
  -- the dense factor sum
  have hdg2 : ∀ i, pre.getD i 0 < 2 := sr2vpe_getD_lt2 hpre
  have hdig' : ∀ (l : ℕ) (R : ℕ), R = sr2lvkdpeR Bt pre.length l →
      Sr2lvkdpxDig Sm Z Dz ν (FR + Bt * l) (min R G.Bt) (sr2lvkdpeD Bt pre l) := by
    intro l R hR i hi
    have hiR : i < R := lt_of_lt_of_le hi (min_le_left _ _)
    have hin : Bt * l + i < pre.length := by
      have := sr2vpe_R_in (Bt := Bt) (len := pre.length) (l := l) (i := l * Bt + i)
        (by rw [← hR]; omega) (by omega)
      rw [Nat.mul_comm] at this; exact this
    obtain ⟨d1, d2, d3⟩ := hdig _ hin
    refine ⟨?_, hdg2 _, by rw [Nat.add_assoc]; exact ⟨d1, d2⟩⟩
    rw [Nat.add_assoc, d3]; rfl
  have hgeo := sr2lvkdpx_geo_ok (S := Sm) (Z := Z) (D := Dz) (ν := ν) G (lay := sr2vpeLay)
    (PB := PB) (wm := sr2vpeWm L W N es)
    (fun k hk j hj => by
      refine ⟨sr2vpe_geo_mem hS hk hj, ?_⟩
      have ho : sr2vpeLay.oa k + sr2vpeLay.st k * j < sr2lvkprpNp L.nb := by
        simp only [sr2vpeLay, sr2lvkprpNp]; omega
      obtain ⟨r1, r2, -⟩ := H.hrd _ ho
      exact ⟨r1, r2⟩)
    (fun j hj c hc => sr2vpe_wm_le hj hc)
  have hDS := sr2lvkdpx_ds_G (W := W') (S := Sm) (Z := Z) (D := Dz) (ν := ν) (env := E4)
    (nb := L.nb) (lay := sr2vpeLay) (lv := ⟨kPB, kNF, kNc, n, n + 1, n + 2, n + 3⟩)
    (facE := sr2lvkdpxFacS (sr2vpeTA L α) (sr2vpeTQ L α) (sr2vpeTS L α))
    (fac := sr2vpeFac L α) (n := n + 4) (PB := PB) (NF := G.NF) (nc := G.nc)
    (R1 := r₁) (R2 := r₂) (B1 := B₁) (B2 := B₂) (Bt := G.Bt) (wm := sr2vpeWm L W N es)
    (Kf := sr2vpeKf L α) (d1 := sr2lvkdpeD Bt pre l₁) (d2 := sr2lvkdpeD Bt pre l₂)
    hl4 ⟨by dsimp only; have := H.hk; omega, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    (by rw [gl H.hk]; exact H.hPB) (by rw [gl hkNF]; exact hNF) (by rw [gl hkNc]; exact hNc)
    (by rw [gi 1 (by omega)]; rfl) (by rw [show n = n + 0 by rfl, gi 0 (by omega)]; rfl)
    (by rw [gi 3 (by omega)]; rfl) (by rw [gi 2 (by omega)]; rfl)
    hgeo (min_le_right _ _) (min_le_right _ _) (hdig' l₁ R₁ rfl) (hdig' l₂ R₂ rfl)
    (sr2lvkdpx_facS_ok (n + 4) (sr2vpe_tabOk α) hWY) hWY hWB hSW
    (fun _ _ => by simp only [sr2vpeLay]; exact h16)
  have hdsv := sr2lvkdpx_dsv_eq G (sr2vpeFac L α) (R1 := r₁) (R2 := r₂)
    (d1 := sr2lvkdpeD Bt pre l₁) (d2 := sr2lvkdpeD Bt pre l₂) (min_le_right _ _) (min_le_right _ _)
    (fun q _ => hdg2 _) (fun q _ => hdg2 _)
  -- the string-cell product
  have H4 := H.app [B₁, r₁, B₂, r₂]
  have hP := sr2vpe_XI_G (W' := W') (S := S) (η := η) H4 hS α (pre := pre) (FR := FR)
    (kFR := kFR) (kL₁ := kL₁) (kR₁ := kR₁) (kL₂ := kL₂) (kR₂ := kR₂) (l₁ := l₁) (l₂ := l₂)
    (by simp; omega) (by rw [gl hkFR, hFR]) (by simp; omega) (by rw [gl hkL₁, hL₁])
    (by simp; omega) (by rw [gl hkR₁, hR₁, hR₁d, hBtd]) (by simp; omega) (by rw [gl hkL₂, hL₂])
    (by simp; omega) (by rw [gl hkR₂, hR₂, hR₂d, hBtd]) hl₁ hl₂ hpre hdig hchunk hBv hKG hTB
    (by rw [← hBtd]; exact hFB)
  -- the product
  have hval : sr2lvkdpxDSv L.nb (sr2vpeFac L α) (sr2lvkdpxFG G) G.NF (G.nc + 1) r₁ r₂
      (sr2lvkdpeD Bt pre l₁) (sr2lvkdpeD Bt pre l₂) = sr2vpeDS L W η N es (sr2vpeFD L W N es α) pre l₁ l₂ := by
    rw [hdsv, sr2vpe_cyl_FD]
    unfold sr2vpeDS
    rw [← hBtd]
  rw [hval] at hDS
  have hm := Sr2lnkrexG.mul hDS hP hMW
  have l4 := Sr2lnkrexG.lett g4 (by rw [show E ++ [B₁, r₁, B₂] ++ [r₂] = E4 by simp [hE4]]; exact hm)
  have l3 := Sr2lnkrexG.lett g3 (by rw [show E ++ [B₁, r₁] ++ [B₂] = E ++ [B₁, r₁, B₂] by simp]; exact l4)
  have l2 := Sr2lnkrexG.lett g2 (by rw [show E ++ [B₁] ++ [r₁] = E ++ [B₁, r₁] by simp]; exact l3)
  have l1 := Sr2lnkrexG.lett g1 l2
  unfold sr2vpeXFe sr2vpeTFe
  refine l1.mono ?_
  simp only [hG]
  omega

end Fe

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
# Dense visible kind pe: `x mod M` in polylogarithmic time (`ModSr2LayVisKindDenseRamPeMd`)

Prefix `sr2lvkdpe`. The expression division `.div a b` costs `30 (a / b) + 35` steps, so the tag
`π j mod 2^{nK}` of a pool value costs `≈ nP / nT` by `.div`. `sr2lvkdpeXMod lx lM n` computes
`x mod M` by binary remainder reduction: with `S = log₂ x + 1`, the fold over `i < S` replaces
`a` by `a − M 2^{S−1−i}` when `a ≥ M 2^{S−1−i}`. The iterate after `i` rounds is
`x mod (M 2^{S−i})`. **`sr2lvkdpe_mod_G`**: value `x % M`, time `sr2lvkdpeTMod x`
(`O(log² x)`).
-/

namespace APSPResearch.Modular.SharedRows

/-- **`x mod M`** (levels `lx` of `x`, `lM` of `M`; environment length `n`). -/
def sr2lvkdpeXMod (lx lM n : ℕ) : Sr2lnkrexE :=
  .lett (.add (.log2 (.v lx)) (.c 1))
    (.red .fold (.v n) (.v lx)
      (.lett (.mul (.v lM) (.pow2 (.sub (.sub (.v n) (.c 1)) (.v (n + 1)))))
        (.lt (.v (n + 2)) (.v (n + 3)) (.v (n + 2)) (.sub (.v (n + 2)) (.v (n + 3))))))

/-- Its time. -/
def sr2lvkdpeTMod (x : ℕ) : ℕ :=
  1000 + 60 * Nat.log2 x + (Nat.log2 x + 1) * (1000 + 30 * Nat.log2 x)

theorem sr2lvkdpe_tmod_mono {x y : ℕ} (h : x ≤ y) : sr2lvkdpeTMod x ≤ sr2lvkdpeTMod y := by
  have := sr2lvkdwb_log2_mono h
  unfold sr2lvkdpeTMod
  have := Nat.mul_le_mul (Nat.add_le_add_right this 1)
    (Nat.add_le_add_left (Nat.mul_le_mul_left 30 this) 1000)
  omega

theorem sr2lvkdpe_pow_log2_le (x : ℕ) : 2 ^ Nat.log2 x ≤ x + 1 := by
  rcases Nat.eq_zero_or_pos x with h | h
  · subst h; simp
  · exact (Nat.log2_self_le (by omega)).trans (Nat.le_succ x)

theorem sr2lvkdpe_mod_step (x Ms : ℕ) :
    (if x % (2 * Ms) < Ms then x % (2 * Ms) else x % (2 * Ms) - Ms) = x % Ms := by
  have hd : Ms ∣ 2 * Ms := Dvd.intro_left 2 rfl
  rw [← Nat.mod_mod_of_dvd x hd]
  rcases Nat.eq_zero_or_pos Ms with h0 | hpos
  · subst h0; simp
  have hlt : x % (2 * Ms) < 2 * Ms := Nat.mod_lt _ (by omega)
  generalize x % (2 * Ms) = a at hlt ⊢
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · rw [Nat.mod_eq_sub_mod (by omega : Ms ≤ a), Nat.mod_eq_of_lt (by omega : a - Ms < Ms)]

section G

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **The fast remainder**: value, safety and time. -/
theorem sr2lvkdpe_mod_G {env : List ℕ} {n lx lM x M : ℕ} (hn : env.length = n)
    (hlx : lx < n) (hx : env.getD lx 0 = x) (hlM : lM < n) (hM : env.getD lM 0 = M)
    (hM1 : 1 ≤ M) (hW : ((M * (x + 1) + 2 * x + M + 4 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lvkdpeXMod lx lM n) env (x % M) (sr2lvkdpeTMod x) := by
  have hle : ∀ y ≤ M * (x + 1) + 2 * x + M + 4, (y : ℤ) ≤ W := fun y hy =>
    le_trans (by exact_mod_cast hy) hW
  have hMx : M ≤ M * (x + 1) := Nat.le_mul_of_pos_right _ (by omega)
  set Sb := Nat.log2 x + 1 with hSb
  have hSx : Nat.log2 x ≤ x := sr2lvkdwb_log2_le x
  -- the bit count
  have vx := sr2lvkdpx_v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (by omega : lx < env.length)
    hx (hle x (by omega))
  have gS := Sr2lnkrexG.add (Sr2lnkrexG.log2 vx (by have := hle (2 * x + 2) (by omega); push_cast at this; linarith))
    (Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (n := 1)
      (hle 1 (by omega))) (hle _ (by omega))
  set E1 := env ++ [Sb] with hE1
  have hl1 : E1.length = n + 1 := by simp [hE1, hn]
  have r1 : ∀ k < n, E1.getD k 0 = env.getD k 0 := fun k hk => sr2lvkdpx_getD_lo (by omega)
  -- the iterates
  set It : ℕ → ℕ := fun i => x % (M * 2 ^ (Sb - i)) with hIt
  have hx0 : x < M * 2 ^ Sb :=
    lt_of_lt_of_le Nat.lt_log2_self (Nat.le_mul_of_pos_left _ (by omega))
  have hI0 : It 0 = x := by simp only [hIt, Nat.sub_zero]; exact Nat.mod_eq_of_lt hx0
  have hIx : ∀ i, It i ≤ x := fun i => Nat.mod_le _ _
  have hIj : ∀ j < Sb, It j = x % (2 * (M * 2 ^ (Sb - 1 - j))) := fun j hj => by
    simp only [hIt]
    congr 1
    rw [show Sb - j = (Sb - 1 - j) + 1 by omega, pow_succ]; ring
  have hIj1 : ∀ j < Sb, It (j + 1) = x % (M * 2 ^ (Sb - 1 - j)) := fun j hj => by
    simp only [hIt]; rw [show Sb - (j + 1) = Sb - 1 - j by omega]
  have hIS : It Sb = x % M := by simp [hIt]
  clear_value It
  have vSb := sr2lvkdpx_v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E1) (k := n)
    (by omega) (sr2lvkdpx_getD_last hn Sb) (hle Sb (by omega))
  have vx1 := sr2lvkdpx_v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E1) (k := lx)
    (by omega) (by rw [r1 _ hlx, hx]) (hle x (by omega))
  have hb : ∀ j < Sb, ∃ y, Sr2lnkrexG W S PB D ν
      (.lett (.mul (.v lM) (.pow2 (.sub (.sub (.v n) (.c 1)) (.v (n + 1)))))
        (.lt (.v (n + 2)) (.v (n + 3)) (.v (n + 2)) (.sub (.v (n + 2)) (.v (n + 3)))))
      (sr2lnkrexBE .fold E1 j (It j)) y (400 + 30 * Nat.log2 x) ∧
      It (j + 1) = sr2lnkrexCmb .fold (It j) y ∧ ((It (j + 1) : ℕ) : ℤ) ≤ W := by
    intro j hj
    set s := Sb - 1 - j with hs
    have hsx : s ≤ Nat.log2 x := by omega
    have h2s : 2 ^ s ≤ x + 1 :=
      (Nat.pow_le_pow_right (by norm_num) hsx).trans (sr2lvkdpe_pow_log2_le x)
    have hMs : M * 2 ^ s ≤ M * (x + 1) := Nat.mul_le_mul_left _ h2s
    set E2 := sr2lnkrexBE .fold E1 j (It j) with hE2
    have hE2' : E2 = E1 ++ [j, It j] := rfl
    have hl2 : E2.length = n + 3 := by simp [hE2', hl1]
    have r2 : ∀ k < n + 1, E2.getD k 0 = E1.getD k 0 := fun k hk => by
      rw [hE2']; exact sr2lvkdpx_getD_lo (by omega)
    have vM := sr2lvkdpx_v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E2) (k := lM)
      (by omega) (by rw [r2 _ (by omega), r1 _ hlM, hM]) (hle M (by omega))
    have vS2 := sr2lvkdpx_v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E2) (k := n)
      (by omega) (by rw [r2 _ (by omega)]; exact sr2lvkdpx_getD_last hn Sb) (hle Sb (by omega))
    have vj := sr2lvkdpx_v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E2) (k := n + 1) (x := j)
      (by omega) (by rw [hE2']; try exact sr2lvkdpx_getD_hi hl1 (l := [j, It j]) (i := 0))
      (hle j (by omega))
    have va := sr2lvkdpx_v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E2) (k := n + 2) (x := It j)
      (by omega) (by rw [hE2']; try exact sr2lvkdpx_getD_hi hl1 (l := [j, It j]) (i := 1))
      (hle _ (by have := hIx j; omega))
    have s1 := Sr2lnkrexG.sub vS2 (Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := E2) (n := 1) (hle 1 (by omega)))
    have s2 := Sr2lnkrexG.sub s1 vj
    rw [show Sb - 1 - j = s from rfl] at s2
    have p2 := Sr2lnkrexG.pow2 s2 (hle _ (by omega))
    have mMs := Sr2lnkrexG.mul vM p2 (hle _ (le_trans hMs (by omega)))
    set E3 := E2 ++ [M * 2 ^ s] with hE3
    have hl3 : E3.length = n + 4 := by simp [hE3, hl2]
    have va3 := sr2lvkdpx_v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E3) (k := n + 2) (x := It j)
      (by omega) (by rw [hE3, sr2lvkdpx_getD_lo (by omega)]; exact va.1)
      (hle _ (by have := hIx j; omega))
    have vm3 := sr2lvkdpx_v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E3) (k := n + 3)
      (by omega) (sr2lvkdpx_getD_last hl2 _) (hle _ (le_trans hMs (by omega)))
    have gl := Sr2lnkrexG.lt va3 vm3 (fun _ => va3) (fun _ => Sr2lnkrexG.sub va3 vm3)
    have gb := Sr2lnkrexG.lett mMs gl
    refine ⟨_, gb.mono ?_, ?_, hle _ (by have := hIx (j + 1); omega)⟩
    · simp only [max_def]; split_ifs <;> omega
    · simp only [sr2lnkrexCmb]
      rw [hIj1 j hj, hIj j hj, sr2lvkdpe_mod_step]
  have gF := Sr2lnkrexG.red (k := .fold) It vx1 vSb (by exact_mod_cast hle (Sb + 1) (by omega))
    hI0 hb
  have := Sr2lnkrexG.lett gS gF
  rw [hIS] at this
  unfold sr2lvkdpeXMod
  refine this.mono ?_
  unfold sr2lvkdpeTMod srLog2Steps
  have : Sb * (400 + 30 * Nat.log2 x + 50) ≤ (Nat.log2 x + 1) * (1000 + 30 * Nat.log2 x) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

end G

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
# Dense visible kind pe: the pair weight with a fast tag test (`ModSr2LayVisKindDenseRamPeWm`)

Prefix `sr2lvkdpe`. `sr2lvkdpeWT` is `sr2lvkdpxWT` (ModSr2LayVisKindDenseRamPeWt) with the tag
`π j mod M` computed by `sr2lvkdpeXMod` (ModSr2LayVisKindDenseRamPeMd) instead of `.div`. Same value
`sr2lvkdpxWTv`; the time `sr2lvkdpeTWT NR NJ P E` is `O(NJ (NR + log² P))` (`sr2lvkdpxTWT` has
`NJ · P`, which does not fit the cost budget without an upper bound on `B`).
**`sr2lvkdpe_wt_G`**.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The outer mass body (environment length `n + 1`, `j` at `n`) with the fast tag. -/
def sr2lvkdpeMOut (lM lNR lNJ lPO lLO ll n : ℕ) : Sr2lnkrexE :=
  .lett (.ld (.add (.v lPO) (.v n)))
    (.eq (sr2lvkdpeXMod (n + 1) lM (n + 2)) (.v ll)
      (.red .sum (.v lNR) (.c 0) (sr2lvkdpxMIn lNJ lLO n)) (.c 0))

/-- **The pair weight** with the fast tag (environment length `n`). -/
def sr2lvkdpeWT (lH lL lE lM lNR lNJ lPO lLO ll n : ℕ) : Sr2lnkrexE :=
  .add (.add (.v lH) (.mul (.mul (.pow2 (.v lE)) (.add (.div (.v lNR) (.pow2 (.v lE))) (.c 1)))
    (.v lL)))
    (.red .sum (.v lNJ) (.c 0) (sr2lvkdpeMOut lM lNR lNJ lPO lLO ll n))

/-- Its time. -/
def sr2lvkdpeTWT (NR NJ P E : ℕ) : ℕ :=
  400 + 60 * E + 30 * NR + NJ * (500 + sr2lvkdpeTMod P + NR * 400)

variable {W : ℤ} {S Z D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **The weight builder.** `X` bounds every intermediate value. -/
theorem sr2lvkdpe_wt_G {env : List ℕ} {n lH lL lE lM lNR lNJ lPO lLO ll : ℕ}
    {H Lp E M NR NJ PO LO l P T X : ℕ} {pj lo : ℕ → ℕ}
    (hn : env.length = n)
    (hlv : lH < n ∧ lL < n ∧ lE < n ∧ lM < n ∧ lNR < n ∧ lNJ < n ∧ lPO < n ∧ lLO < n ∧ ll < n)
    (hH : env.getD lH 0 = H) (hL : env.getD lL 0 = Lp) (hE : env.getD lE 0 = E)
    (hM : env.getD lM 0 = M) (hNR : env.getD lNR 0 = NR) (hNJ : env.getD lNJ 0 = NJ)
    (hPO : env.getD lPO 0 = PO) (hLO : env.getD lLO 0 = LO) (hl : env.getD ll 0 = l)
    (hM1 : 1 ≤ M) (hmem : Sr2lvkdpxWtMem S Z D ν NR NJ PO LO pj lo)
    (hP : ∀ j < NJ, pj j ≤ P) (hT : ∀ i ≤ NR * NJ, lo i ≤ T)
    (hTs : ∀ j < NJ, ∑ v ∈ range NR, sr2lvkdpxLc lo NJ v j ≤ T)
    (hTm : sr2lvkdpxMassV NR NJ M l pj lo ≤ T)
    (hX : H + 2 ^ E * (NR + 1) * (Lp + 1) + T + S + NR * NJ + NJ + NR + P + M + E + l + 2 ≤ X)
    (hXM : M * (P + 1) + 2 * P + M + 4 ≤ X) (hXW : (X : ℤ) ≤ W) (hpw : ((2 ^ E + E + 1 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S Z D ν (sr2lvkdpeWT lH lL lE lM lNR lNJ lPO lLO ll n) env
      (sr2lvkdpxWTv H Lp E NR NJ M l pj lo) (sr2lvkdpeTWT NR NJ P E) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hlv
  have hle : ∀ y, y ≤ X → (y : ℤ) ≤ W := fun y hy => le_trans (by exact_mod_cast hy) hXW
  have hSX : S ≤ X := by omega
  have hNRNJ : NR * NJ ≤ X := by omega
  have hpE' : 2 ^ E ≤ 2 ^ E * (NR + 1) * (Lp + 1) := by
    rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hLp : Lp + 1 ≤ 2 ^ E * (NR + 1) * (Lp + 1) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have hpE : 2 ^ E ≤ X := by omega
  -- the head term
  have vH := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (by omega : lH < env.length)
    hH (hle H (by omega))
  have vL := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (by omega : lL < env.length)
    hL (hle Lp (by omega))
  have vE := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (by omega : lE < env.length)
    hE (hle E (by omega))
  have vNR := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν)
    (by omega : lNR < env.length) hNR (hle NR (by omega))
  have pE := Sr2lnkrexG.pow2 vE hpw
  have hq : NR / 2 ^ E ≤ NR := Nat.div_le_self _ _
  have dq := Sr2lnkrexG.div vNR pE (Nat.one_le_two_pow) (hle _ (by omega))
  have aq := Sr2lnkrexG.add dq (Sr2lnkrexG.c (W := W) (S := S) (PB := Z) (D := D) (ν := ν)
    (env := env) (n := 1) (hle 1 (by omega))) (hle _ (by omega))
  have hm1 : 2 ^ E * (NR / 2 ^ E + 1) ≤ 2 ^ E * (NR + 1) := Nat.mul_le_mul_left _ (by omega)
  have hm2 : 2 ^ E * (NR / 2 ^ E + 1) * Lp ≤ 2 ^ E * (NR + 1) * (Lp + 1) :=
    Nat.mul_le_mul hm1 (by omega)
  have hm3 : 2 ^ E * (NR + 1) ≤ 2 ^ E * (NR + 1) * (Lp + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have mq := Sr2lnkrexG.mul pE aq (hle _ (by omega))
  have mL := Sr2lnkrexG.mul mq vL (hle _ (by omega))
  have hd := Sr2lnkrexG.add vH mL (hle _ (by omega))
  -- the mass
  have vNJ := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν)
    (by omega : lNJ < env.length) hNJ (hle NJ (by omega))
  have gO : ∀ j < NJ, Sr2lnkrexG W S Z D ν (sr2lvkdpeMOut lM lNR lNJ lPO lLO ll n) (env ++ [j])
      (if pj j % M = l then ∑ v ∈ range NR, sr2lvkdpxLc lo NJ v j else 0)
      (400 + sr2lvkdpeTMod P + NR * 400) := by
    intro j hj
    set E1 := env ++ [j] with hE1
    have hl1 : E1.length = n + 1 := by simp [hE1, hn]
    have r1 : ∀ k < n, E1.getD k 0 = env.getD k 0 := fun k hk => sr2lvkdpx_getD_lo (by omega)
    have vj := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (env := E1) (k := n)
      (by omega) (sr2lvkdpx_getD_last hn j) (hle j (by omega))
    have vPO := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (env := E1) (k := lPO)
      (by omega : lPO < E1.length) (by rw [r1 _ h7, hPO]) (hle PO (by
        have := (hmem.pool j hj).2.1; omega))
    obtain ⟨mp, op⟩ := hmem.pool j hj
    have gp := Sr2lnkrexG.ldv (Sr2lnkrexG.add vPO vj (hle _ (by have := op.1; omega))) op.1
      op.2 mp (hle _ (by have := hP j hj; omega))
    set E2 := E1 ++ [pj j] with hE2
    have hl2 : E2.length = n + 2 := by simp [hE2, hl1]
    have r2 : ∀ k < n, E2.getD k 0 = env.getD k 0 := fun k hk => by
      rw [hE2, sr2lvkdpx_getD_lo (by omega), r1 _ hk]
    have vx := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (env := E2) (k := n + 1)
      (by omega) (sr2lvkdpx_getD_last hl1 _) (hle _ (by have := hP j hj; omega))
    have vM := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (env := E2) (k := lM)
      (by omega : lM < E2.length) (by rw [r2 _ h4, hM]) (hle M (by omega))
    have vl := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (env := E2) (k := ll)
      (by omega : ll < E2.length) (by rw [r2 _ h9, hl]) (hle l (by omega))
    have vNR2 := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (env := E2) (k := lNR)
      (by omega : lNR < E2.length) (by rw [r2 _ h5, hNR]) (hle NR (by omega))
    have hMP : M * (pj j + 1) ≤ M * (P + 1) := Nat.mul_le_mul_left _ (by have := hP j hj; omega)
    have sM := sr2lvkdpe_mod_G (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (env := E2)
      (lx := n + 1) (lM := lM) (x := pj j) (M := M) hl2 (by omega) (sr2lvkdpx_getD_last hl1 _)
      (by omega) (by rw [r2 _ h4, hM]) hM1 (hle _ (by have := hP j hj; omega))
    have gI : ∀ v < NR, Sr2lnkrexG W S Z D ν (sr2lvkdpxMIn lNJ lLO n) (E2 ++ [v])
        (sr2lvkdpxLc lo NJ v j) 350 := by
      intro v hv
      set E3 := E2 ++ [v] with hE3
      have r3 : ∀ k < n, E3.getD k 0 = env.getD k 0 := fun k hk => by
        rw [hE3, sr2lvkdpx_getD_lo (by omega), r2 _ hk]
      have hj3 : E3.getD n 0 = j := by
        rw [hE3, sr2lvkdpx_getD_lo (by omega), hE2, sr2lvkdpx_getD_lo (by omega)]
        exact sr2lvkdpx_getD_last hn j
      have hb := sr2lvkdpx_mul_lt hv hj
      have hvNJ : v * NJ ≤ NR * NJ := by omega
      have vv := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (env := E3) (k := n + 2)
        (by simp [hE3, hl2]) (sr2lvkdpx_getD_last hl2 v) (hle v (by omega))
      have vj3 := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (env := E3) (k := n)
        (by simp [hE3, hl2]) hj3 (hle j (by omega))
      have vNJ3 := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (env := E3) (k := lNJ)
        (by simp [hE3, hl2]; omega : lNJ < E3.length) (by rw [r3 _ h6, hNJ]) (hle NJ (by omega))
      obtain ⟨m1, o1⟩ := hmem.lo _ hb
      obtain ⟨m0, o0⟩ := hmem.lo _ (by omega : v * NJ + j ≤ NR * NJ)
      have vLO := sr2lvkdpx_v (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (env := E3) (k := lLO)
        (by simp [hE3, hl2]; omega : lLO < E3.length) (by rw [r3 _ h8, hLO])
        (hle LO (by have := o0.1; omega))
      have mv := Sr2lnkrexG.mul vv vNJ3 (hle _ (by omega))
      have a0 := Sr2lnkrexG.add mv vj3 (hle _ (by omega))
      have a1 := Sr2lnkrexG.add a0 (Sr2lnkrexG.c (W := W) (S := S) (PB := Z) (D := D) (ν := ν)
        (env := E3) (n := 1) (hle 1 (by omega))) (hle _ (by omega))
      have A1 := Sr2lnkrexG.add vLO a1 (hle _ (by have := o1.1; omega))
      have A0 := Sr2lnkrexG.add vLO a0 (hle _ (by have := o0.1; omega))
      have l1 := Sr2lnkrexG.ldv A1 o1.1 o1.2 m1 (hle _ (by have := hT _ hb; omega))
      have hb0 : v * NJ + j ≤ NR * NJ := by omega
      have l0 := Sr2lnkrexG.ldv A0 o0.1 o0.2 m0 (hle _ (by have := hT _ hb0; omega))
      have := Sr2lnkrexG.sub l1 l0
      exact this.mono (by omega)
    have gS := Sr2lnkrexG.sum (fun v => sr2lvkdpxLc lo NJ v j) vNR2 (by exact_mod_cast hle (NR + 1) (by omega)) gI
      (hle _ ((show _ ≤ T from hTs j hj).trans (by omega)))
    have g0 := Sr2lnkrexG.c (W := W) (S := S) (PB := Z) (D := D) (ν := ν) (env := E2) (n := 0)
      (hle 0 (by omega))
    have ge := Sr2lnkrexG.eq sM vl (fun _ => gS) (fun _ => g0)
    have := Sr2lnkrexG.lett gp ge
    unfold sr2lvkdpeMOut
    refine this.mono ?_
    have := sr2lvkdpe_tmod_mono (hP j hj)
    simp only [max_def]
    split_ifs <;> omega
  have gM := Sr2lnkrexG.sum (fun j => if pj j % M = l then
      ∑ v ∈ range NR, sr2lvkdpxLc lo NJ v j else 0) vNJ (by exact_mod_cast hle (NJ + 1) (by omega)) gO
    (hle _ ((show _ ≤ T from hTm).trans (by omega)))
  have := Sr2lnkrexG.add hd gM (hle _ (by
    have h0 : sr2lvkdpxMassV NR NJ M l pj lo ≤ T := hTm
    unfold sr2lvkdpxMassV at h0
    omega))
  refine ⟨this.1, this.2.1, le_trans this.2.2 ?_⟩
  unfold sr2lvkdpeTWT srDivNatSteps
  have h1 : 30 * (NR / 2 ^ E) ≤ 30 * NR := by omega
  have h2 := Nat.mul_le_mul_left NJ
    (show 400 + sr2lvkdpeTMod P + NR * 400 + 50 ≤ 500 + sr2lvkdpeTMod P + NR * 400 by omega)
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
# Projected visible kind RAM, pe: the tag pair sum at the instance (`ModSr2LayVisKindProjRamPeTa`)

Prefix `sr2vpe`.

**`sr2vpe_AE_G`**: its value is
`sr2vpeAv nK Bt len (sr2lvkdpxWTv H Lp E NR NJ 2^nK · pj lo) (DS · PSC)` and it runs in
`sr2vpeAT nK Bt (sr2lvkdpeTWT NR NJ P E) tf` for any `tf ≥ sr2vpeTFe … α`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-- The tag pair sum of alternative `α` at the instance. -/
noncomputable def sr2vpeAE (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord)
    (kPB kFR kBt kNF kNc kBd kH kL kE kM kNK : ℕ) (α lLen n : ℕ) : Sr2lnkrexE :=
  sr2vpeXA (fun l n => sr2lvkdpeWT kH kL kE kM 1 3 12 9 l n)
    (sr2vpeXFe L W α kPB kFR kBt kNF kNc kBd) kNK kBt lLen n

/-- A bound of the tag pair sum value. -/
theorem sr2vpe_Av_le {nK Bt len Mw Mf : ℕ} {wq : ℕ → ℕ} {fv : ℕ → ℕ → ℕ}
    (hwq : ∀ l < 2 ^ nK, wq l ≤ Mw) (hf : ∀ l₁ < 2 ^ nK, ∀ l₂ < 2 ^ nK, fv l₁ l₂ ≤ Mf) :
    sr2vpeAv nK Bt len wq fv ≤ 2 ^ nK * 2 ^ nK * (Mw * 2 ^ (2 * Bt) * Mf) := by
  unfold sr2vpeAv
  have ht : ∀ l₁ ∈ range (2 ^ nK), ∀ l₂ ∈ range (2 ^ nK), (if l₁ = l₂ then 0 else
      wq l₁ * 2 ^ (sr2lvkdpeR Bt len l₁ + sr2lvkdpeR Bt len l₂) * fv l₁ l₂) ≤
      Mw * 2 ^ (2 * Bt) * Mf := by
    intro l₁ h₁ l₂ h₂
    have h₁ := mem_range.1 h₁; have h₂ := mem_range.1 h₂
    split_ifs
    · exact Nat.zero_le _
    · have hR : sr2lvkdpeR Bt len l₁ + sr2lvkdpeR Bt len l₂ ≤ 2 * Bt := by
        have := sr2vpe_R_le Bt len l₁; have := sr2vpe_R_le Bt len l₂; omega
      exact Nat.mul_le_mul (Nat.mul_le_mul (hwq l₁ h₁) (Nat.pow_le_pow_right (by norm_num) hR))
        (hf l₁ h₁ l₂ h₂)
  calc _ ≤ ∑ _l₁ ∈ range (2 ^ nK), ∑ _l₂ ∈ range (2 ^ nK), Mw * 2 ^ (2 * Bt) * Mf :=
        sum_le_sum fun l₁ h₁ => sum_le_sum fun l₂ h₂ => ht l₁ h₁ l₂ h₂
    _ = _ := by simp [mul_assoc]

section AE

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ} {N : ℕ}
  {es : List ℕ}
variable {W' : ℤ} {Sm Z Dz : ℕ} {ν : ℕ → ℤ} {kPB n : ℕ} {Ee : List ℕ} {PB B : ℕ} {pv : ℕ → ℕ}

set_option maxHeartbeats 8000000 in
/-- **The tag pair sum of alternative `α` at the instance.** -/
theorem sr2vpe_AE_G (H : Sr2vpeHP W' Sm Z Dz ν kPB n Ee PB (sr2lvkprpNp L.nb) B pv)
    (hS : Seg ν PB (sr2lvkpRamPar S L W η N es)) (α : ℕ) {pre : List ℕ} {FR : ℕ}
    {kFR kBt kNF kNc kBd kH kL kE kM kNK kLen : ℕ}
    (hkFR : kFR < n) (hFR : Ee.getD kFR 0 = FR)
    (hkBt : kBt < n) (hBt : Ee.getD kBt 0 = sr2lvkpBt L W η N es)
    (hkNF : kNF < n) (hNF : Ee.getD kNF 0 = (sr2lvkpGd L W N es).NF)
    (hkNc : kNc < n) (hNc : Ee.getD kNc 0 = (sr2lvkpGd L W N es).nc)
    (hkBd : kBd < n) (hBd : Ee.getD kBd 0 = (sr2lvkpGd L W N es).Bt)
    (hkNK : kNK < n) (hNK : Ee.getD kNK 0 = (sr2lvkpGd L W N es).nK)
    (hkLen : kLen < n) (hLen : Ee.getD kLen 0 = pre.length)
    {Hh Lp Ew NR NJ PO LO P T X : ℕ} {pj lo : ℕ → ℕ}
    (hkH : kH < n) (hH : Ee.getD kH 0 = Hh) (hkL : kL < n) (hL : Ee.getD kL 0 = Lp)
    (hkE : kE < n) (hE : Ee.getD kE 0 = Ew)
    (hkM : kM < n) (hM : Ee.getD kM 0 = 2 ^ (sr2lvkpGd L W N es).nK)
    (h12 : 12 < n) (hNR : Ee.getD 1 0 = NR) (hNJ : Ee.getD 3 0 = NJ)
    (hPO : Ee.getD 12 0 = PO) (hLO : Ee.getD 9 0 = LO)
    (hmem : Sr2lvkdpxWtMem Sm Z Dz ν NR NJ PO LO pj lo)
    (hP : ∀ j < NJ, pj j ≤ P) (hT : ∀ i ≤ NR * NJ, lo i ≤ T)
    (hTs : ∀ j < NJ, ∑ v ∈ range NR, sr2lvkdpxLc lo NJ v j ≤ T)
    (hTm : ∀ l, sr2lvkdpxMassV NR NJ (2 ^ (sr2lvkpGd L W N es).nK) l pj lo ≤ T)
    (hX : Hh + 2 ^ Ew * (NR + 1) * (Lp + 1) + T + Sm + NR * NJ + NJ + NR + P +
      2 ^ (sr2lvkpGd L W N es).nK + Ew + 2 ^ (sr2lvkpGd L W N es).nK + 2 ≤ X)
    (hXM : 2 ^ (sr2lvkpGd L W N es).nK * (P + 1) + 2 * P + 2 ^ (sr2lvkpGd L W N es).nK + 4 ≤ X)
    (hXB : X ≤ B) (hEw : 2 ^ Ew + Ew + 1 ≤ B)
    (hpre : ∀ x ∈ pre, x < 2)
    (hdig : ∀ i < pre.length, FR + i < Sm ∧ (FR + i < Z ∨ Z + Dz ≤ FR + i) ∧
      ν (FR + i) = (pre.getD i 0 : ℤ))
    (hchunk : sr2lvkpChunkBits L W η N es ≤ (sr2lvkpGd L W N es).nK)
    (hBv : sr2vpeBv (sr2lvkpGd L W N es).nK ≤ B) (hKG : sr2vpeKG L W α ≤ B)
    (hTB : (sr2vpeKG L W α + 1) ^ (sr2lvkpT L W η N es *
      ((sr2vpeGs L W).map (sr2lvkpKk L W η N es)).sum) ≤ B)
    (hFB : FR + 2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es + sr2lvkpBt L W η N es ≤ B)
    (hWY : (sr2lvkdpxWY (sr2vpeKf L α) (sr2vpeWm L W N es) : ℤ) ≤ W')
    (hWB : (sr2lvkdpxWB L.nb (sr2lvkpGd L W N es).nc (sr2lvkpGd L W N es).Bt (sr2vpeKf L α) : ℤ) ≤
      W')
    (hSW : (Sm : ℤ) ≤ W') (h16 : (16 : ℤ) ≤ W')
    {Mf : ℕ} (hMf1 : 1 ≤ Mf)
    (hMf : ∀ l₁ < 2 ^ (sr2lvkpGd L W N es).nK, ∀ l₂ < 2 ^ (sr2lvkpGd L W N es).nK,
      sr2vpeDS L W η N es (sr2vpeFD L W N es α) pre l₁ l₂ * sr2vpePSC L W η N es α pre l₁ l₂ ≤ Mf)
    {Mw : ℕ} (hMw1 : 1 ≤ Mw) (hMw : Hh + 2 ^ Ew * (NR + 1) * (Lp + 1) + T ≤ Mw)
    (hV : ((sr2vpeAW (sr2lvkpGd L W N es).nK (sr2lvkpBt L W η N es) pre.length Mw Mf : ℕ) : ℤ) ≤ W')
    {tf : ℕ} (htf : sr2vpeTFe L W N es α pv (sr2lvkpGd L W N es).nK ≤ tf) :
    Sr2lnkrexG W' Sm Z Dz ν (sr2vpeAE L W kPB kFR kBt kNF kNc kBd kH kL kE kM kNK α kLen n) Ee
      (sr2vpeAv (sr2lvkpGd L W N es).nK (sr2lvkpBt L W η N es) pre.length
        (fun l => sr2lvkdpxWTv Hh Lp Ew NR NJ (2 ^ (sr2lvkpGd L W N es).nK) l pj lo)
        (fun l₁ l₂ => sr2vpeDS L W η N es (sr2vpeFD L W N es α) pre l₁ l₂ *
          sr2vpePSC L W η N es α pre l₁ l₂))
      (sr2vpeAT (sr2lvkpGd L W N es).nK (sr2lvkpBt L W η N es) (sr2lvkdpeTWT NR NJ P Ew) tf) := by
  have hnE : Ee.length = n := H.hn
  have hw : ∀ a ≤ B, (a : ℤ) ≤ W' := fun a h => H.w h
  have hBW : (B : ℤ) ≤ W' := H.hBW
  have hgE : ∀ (xs : List ℕ) {k}, k < n → (Ee ++ xs).getD k 0 = Ee.getD k 0 :=
    fun xs _ hk => sr2vpe_getD_E hnE xs hk
  unfold sr2vpeAE
  rw [← hnE]
  refine sr2vpe_A_G _ _ Ee (by omega) hNK (by omega) hBt (by omega) hLen hMf1 hV ?_ ?_
  · -- the weight
    intro l₁ hl₁
    have hX' : X ≤ B := hXB
    have hWv : sr2lvkdpxWTv Hh Lp Ew NR NJ (2 ^ (sr2lvkpGd L W N es).nK) l₁ pj lo ≤ Mw := by
      unfold sr2lvkdpxWTv
      have h1 : 2 ^ Ew * (NR / 2 ^ Ew + 1) * Lp ≤ 2 ^ Ew * (NR + 1) * (Lp + 1) := by
        apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (by have := Nat.div_le_self NR (2 ^ Ew); omega))
        omega
      have := hTm l₁
      omega
    refine ⟨hWv, ?_⟩
    have g := sr2lvkdpe_wt_G (W := W') (S := Sm) (Z := Z) (D := Dz) (ν := ν)
      (env := Ee ++ [l₁]) (n := Ee.length + 1) (lH := kH) (lL := kL) (lE := kE) (lM := kM)
      (lNR := 1) (lNJ := 3) (lPO := 12) (lLO := 9) (ll := Ee.length)
      (H := Hh) (Lp := Lp) (E := Ew) (M := 2 ^ (sr2lvkpGd L W N es).nK) (NR := NR) (NJ := NJ)
      (PO := PO) (LO := LO) (l := l₁) (P := P) (T := T) (X := X) (pj := pj) (lo := lo)
      (by simp)
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      (by rw [hgE _ hkH, hH]) (by rw [hgE _ hkL, hL]) (by rw [hgE _ hkE, hE])
      (by rw [hgE _ hkM, hM]) (by rw [hgE _ (by omega), hNR]) (by rw [hgE _ (by omega), hNJ])
      (by rw [hgE _ h12, hPO]) (by rw [hgE _ (by omega), hLO])
      (by rw [show Ee.length = Ee.length + 0 by rfl, sr2vpe_getD_r]; rfl)
      Nat.one_le_two_pow hmem hP hT hTs (hTm l₁) (by omega) hXM (hw X hXB) (hw _ hEw)
    exact g
  · -- the factor
    intro l₁ hl₁ l₂ hl₂ _
    refine ⟨hMf l₁ hl₁ l₂ hl₂, ?_⟩
    set w := sr2lvkdpxWTv Hh Lp Ew NR NJ (2 ^ (sr2lvkpGd L W N es).nK) l₁ pj lo
    set R₁ := sr2lvkdpeR (sr2lvkpBt L W η N es) pre.length l₁ with hR₁
    set R₂ := sr2lvkdpeR (sr2lvkpBt L W η N es) pre.length l₂ with hR₂
    have H5 : Sr2vpeHP W' Sm Z Dz ν kPB (n + 5) (Ee ++ [l₁, w, l₂, R₁, R₂]) PB
        (sr2lvkprpNp L.nb) B pv := H.app [l₁, w, l₂, R₁, R₂]
    have gr : ∀ i < 5, (Ee ++ [l₁, w, l₂, R₁, R₂]).getD (Ee.length + i) 0 =
        [l₁, w, l₂, R₁, R₂].getD i 0 := fun i _ => sr2vpe_getD_r _ _ i
    have hMW : ((sr2vpeDS L W η N es (sr2vpeFD L W N es α) pre l₁ l₂ *
        sr2vpePSC L W η N es α pre l₁ l₂ : ℕ) : ℤ) ≤ W' := by
      have hF := (sr2vpe_AW_facts (sr2lvkpGd L W N es).nK (sr2lvkpBt L W η N es) pre.length Mw
        Mf).2.2.2.2.1
      have h1 : Mf ≤ 2 ^ (sr2lvkpGd L W N es).nK * 2 ^ (sr2lvkpGd L W N es).nK *
          (Mw * 2 ^ (2 * sr2lvkpBt L W η N es) * Mf) := by
        have : 1 ≤ 2 ^ (sr2lvkpGd L W N es).nK * 2 ^ (sr2lvkpGd L W N es).nK *
            (Mw * 2 ^ (2 * sr2lvkpBt L W η N es)) := by
          have a1 : 1 ≤ Mw := hMw1
          have a2 := Nat.one_le_two_pow (n := (sr2lvkpGd L W N es).nK)
          have a3 := Nat.one_le_two_pow (n := 2 * sr2lvkpBt L W η N es)
          exact Nat.mul_le_mul (Nat.mul_le_mul a2 a2) (Nat.mul_le_mul a1 a3)
        calc Mf ≤ (2 ^ (sr2lvkpGd L W N es).nK * 2 ^ (sr2lvkpGd L W N es).nK *
              (Mw * 2 ^ (2 * sr2lvkpBt L W η N es))) * Mf := Nat.le_mul_of_pos_left _ this
          _ = _ := by ring
      exact le_trans (by exact_mod_cast le_trans (hMf l₁ hl₁ l₂ hl₂) (le_trans h1 hF)) hV
    have g := sr2vpe_Fe_G (S := S) (η := η) H5 hS α (pre := pre) (FR := FR) (l₁ := l₁) (l₂ := l₂)
      (kFR := kFR) (kBt := kBt) (kNF := kNF) (kNc := kNc) (kBd := kBd)
      (kL₁ := Ee.length) (kR₁ := Ee.length + 3) (kL₂ := Ee.length + 2) (kR₂ := Ee.length + 4)
      (by omega) (by rw [hgE _ hkFR, hFR]) (by omega) (by rw [hgE _ hkBt, hBt])
      (by omega) (by rw [hgE _ hkNF, hNF]) (by omega) (by rw [hgE _ hkNc, hNc])
      (by omega) (by rw [hgE _ hkBd, hBd])
      (by omega) (by simp) (by omega) (by rw [gr 3 (by omega)]; rfl)
      (by omega) (by rw [gr 2 (by omega)]; rfl) (by omega) (by rw [gr 4 (by omega)]; rfl)
      hl₁ hl₂ hpre hdig hchunk hBv hKG hTB hFB hWY hWB hSW h16 hMW
    rw [← hnE] at g
    exact g.mono htf

end AE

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
# Projected visible kind RAM, pe: the top expression (`ModSr2LayVisKindProjRamPeTop`)

Prefix `sr2vpe`. `sr2vpeXTop L W m` is the whole projected pe, at the argument environment
`sr2lcArgs (14) ++ [len, FR, BASE] ++ es (m) ++ [PBpar]` (length `18 + m`, `PBpar` at `17 + m`).
It binds the header values (levels `18 + m …`): `nK` (slot 3), `Bt` (4), `0`, `NF` (5), `nc` (15),
`Gd.Bt = NF + NO` (5, 7), `H` (16), `Lp` (17), `E = (NF − FF) + (g.NO − g.FO)` (5, 6, 9, 10),
`2^nK`. Then it runs the alternative fraction sum `sr2vpeXAc` over the tag pair sums
`sr2vpeAEm L W m` (prefix length at level 14, `0` at level `20 + m`).

**`sr2vpe_Top_G`**: value `sr2lnkreVal 1 (na + 1) (α ↦ pair (A_α pre) (A_α [])) na` with
`A_α q = sr2vpeAv nK Bt |q| wq (DS·PSC)`, time `sr2vpeTTop`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-- The tag pair sums at the fixed levels. -/
noncomputable def sr2vpeAEm (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (m : ℕ) :
    ℕ → ℕ → ℕ → Sr2lnkrexE :=
  sr2vpeAE L W (17 + m) 15 (19 + m) (21 + m) (22 + m) (23 + m) (24 + m) (25 + m) (26 + m)
    (27 + m) (18 + m)

/-- **The projected pe expression.** -/
noncomputable def sr2vpeXTop (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (m : ℕ) : Sr2lnkrexE :=
  .lett (sr2vpeXP (17 + m) 3) (.lett (sr2vpeXP (17 + m) 4) (.lett (.c 0)
  (.lett (sr2vpeXP (17 + m) 5) (.lett (sr2vpeXP (17 + m) 15)
  (.lett (.add (sr2vpeXP (17 + m) 5) (sr2vpeXP (17 + m) 7))
  (.lett (sr2vpeXP (17 + m) 16) (.lett (sr2vpeXP (17 + m) 17)
  (.lett (.add (.sub (sr2vpeXP (17 + m) 5) (sr2vpeXP (17 + m) 6))
    (.sub (sr2vpeXP (17 + m) 9) (sr2vpeXP (17 + m) 10)))
  (.lett (.pow2 (.v (18 + m)))
    (sr2vpeXAc (sr2vpeAEm L W m) 14 (20 + m) 1 (L.na 0 + 1) (28 + m) (L.na 0) (L.na 0) 0
      (28 + m)))))))))))

/-- The head weight `N^{R + B − k}` (header slot 16). -/
noncomputable def sr2vpeHh (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lvkdPw N ((S.st (sr2lvkdXs N es)).R + (S.st (sr2lvkdXs N es)).B - L.k (sr2lvkdXs N es))

/-- The low weight `N^{B − k}` (header slot 17). -/
noncomputable def sr2vpeLp (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lvkdPw N ((S.st (sr2lvkdXs N es)).B - L.k (sr2lvkdXs N es))

/-- The weight exponent `MF + MO`. -/
noncomputable def sr2vpeEw (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) : ℕ :=
  (sr2lvkpPar L W η N es fun _ => 0).MF + (sr2lvkpPar L W η N es fun _ => 0).MO

/-- The time of one factor, uniform in the alternative. -/
noncomputable def sr2vpeTFs (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (N : ℕ) (es : List ℕ)
    (pv : ℕ → ℕ) (nK : ℕ) : ℕ :=
  ∑ α ∈ range (L.na 0), sr2vpeTFe L W N es α pv nK

/-- The time of one tag pair sum. -/
noncomputable def sr2vpeTAE (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (NR NJ P : ℕ) (pv : ℕ → ℕ) : ℕ :=
  sr2vpeAT (sr2lvkpGd L W N es).nK (sr2lvkpBt L W η N es)
    (sr2lvkdpeTWT NR NJ P (sr2vpeEw L W η N es)) (sr2vpeTFs L W N es pv (sr2lvkpGd L W N es).nK)

/-- **The time of the pe expression.** -/
noncomputable def sr2vpeTTop (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (NR NJ P : ℕ) (pv : ℕ → ℕ) : ℕ :=
  2000 + 30 * (sr2lvkpGd L W N es).nK +
    (L.na 0 * (2 * sr2vpeTAE L W η N es NR NJ P pv + 30) + sr2vpeValT (L.na 0 + 1) (L.na 0))

section Top

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ} {N : ℕ}
  {es : List ℕ} {ν : ℕ → ℤ} {PB : ℕ}

theorem sr2vpe_pv_hdr2 (hS : Seg ν PB (sr2lvkpRamPar S L W η N es)) :
    (ν (PB + 3)).toNat = (sr2lvkpGd L W N es).nK ∧
    (ν (PB + 6)).toNat = (sr2lvkpGd L W N es).FF ∧
    (ν (PB + 9)).toNat = (sr2lvkpPar L W η N es fun _ => 0).NO ∧
    (ν (PB + 10)).toNat = (sr2lvkpPar L W η N es fun _ => 0).FO ∧
    (ν (PB + 15)).toNat = (sr2lvkpGd L W N es).nc ∧
    (ν (PB + 16)).toNat = sr2vpeHh S L N es ∧
    (ν (PB + 17)).toNat = sr2vpeLp S L N es := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [sr2lvkpRamPar_get hS (by unfold sr2lvkprpNp; omega), sr2lvkprpF_hdr _ _ _ _ _ _ (by norm_num)]
    rfl

/-- The weight value is below its word bound. -/
theorem sr2vpe_WTv_le {Hh Lp Ew NR NJ M T X l : ℕ} {pj lo : ℕ → ℕ}
    (hTm : sr2lvkdpxMassV NR NJ M l pj lo ≤ T)
    (hX : Hh + 2 ^ Ew * (NR + 1) * (Lp + 1) + T ≤ X) :
    sr2lvkdpxWTv Hh Lp Ew NR NJ M l pj lo ≤ X := by
  unfold sr2lvkdpxWTv
  have h1 : 2 ^ Ew * (NR / 2 ^ Ew + 1) * Lp ≤ 2 ^ Ew * (NR + 1) * (Lp + 1) := by
    apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (by have := Nat.div_le_self NR (2 ^ Ew); omega))
    omega
  omega

theorem sr2vpe_AW_len (nK Bt X Mf : ℕ) {a b : ℕ} (h : a ≤ b) :
    sr2vpeAW nK Bt a X Mf ≤ sr2vpeAW nK Bt b X Mf := by
  unfold sr2vpeAW; omega

theorem sr2vpe_ValW_ge (D cap na V : ℕ) : V ≤ sr2vpeValW D cap na V := by
  unfold sr2vpeValW
  calc V ≤ (na + 1) * V ^ na + V + 2 := by omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)

variable {W' : ℤ} {Sm Z Dz : ℕ} {m : ℕ} {E0 : List ℕ} {B : ℕ} {pv : ℕ → ℕ}

set_option maxHeartbeats 16000000 in
/-- **The projected pe expression at the instance.** -/
theorem sr2vpe_Top_G (H : Sr2vpeHP W' Sm Z Dz ν (17 + m) (18 + m) E0 PB (sr2lvkprpNp L.nb) B pv)
    (hS : Seg ν PB (sr2lvkpRamPar S L W η N es)) {pre : List ℕ}
    {FR NR NJ PO LO P T X Mf : ℕ} {pj lo : ℕ → ℕ}
    (hNR : E0.getD 1 0 = NR) (hNJ : E0.getD 3 0 = NJ) (hLO : E0.getD 9 0 = LO)
    (hPO : E0.getD 12 0 = PO) (hLen : E0.getD 14 0 = pre.length) (hFR : E0.getD 15 0 = FR)
    (hmem : Sr2lvkdpxWtMem Sm Z Dz ν NR NJ PO LO pj lo)
    (hP : ∀ j < NJ, pj j ≤ P) (hT : ∀ i ≤ NR * NJ, lo i ≤ T)
    (hTs : ∀ j < NJ, ∑ v ∈ range NR, sr2lvkdpxLc lo NJ v j ≤ T)
    (hTm : ∀ l, sr2lvkdpxMassV NR NJ (2 ^ (sr2lvkpGd L W N es).nK) l pj lo ≤ T)
    (hX : sr2vpeHh S L N es + 2 ^ sr2vpeEw L W η N es * (NR + 1) * (sr2vpeLp S L N es + 1) + T +
      Sm + NR * NJ + NJ + NR + P + 2 ^ (sr2lvkpGd L W N es).nK + sr2vpeEw L W η N es +
      2 ^ (sr2lvkpGd L W N es).nK + 2 ≤ X)
    (hXM : 2 ^ (sr2lvkpGd L W N es).nK * (P + 1) + 2 * P + 2 ^ (sr2lvkpGd L W N es).nK + 4 ≤ X)
    (hXB : X ≤ B) (hEw : 2 ^ sr2vpeEw L W η N es + sr2vpeEw L W η N es + 1 ≤ B)
    (hpre : ∀ x ∈ pre, x < 2)
    (hdig : ∀ i < pre.length, FR + i < Sm ∧ (FR + i < Z ∨ Z + Dz ≤ FR + i) ∧
      ν (FR + i) = (pre.getD i 0 : ℤ))
    (hchunk : sr2lvkpChunkBits L W η N es ≤ (sr2lvkpGd L W N es).nK)
    (hBv : sr2vpeBv (sr2lvkpGd L W N es).nK ≤ B)
    (hKG : ∀ α < L.na 0, sr2vpeKG L W α ≤ B)
    (hTB : ∀ α < L.na 0, (sr2vpeKG L W α + 1) ^ (sr2lvkpT L W η N es *
      ((sr2vpeGs L W).map (sr2lvkpKk L W η N es)).sum) ≤ B)
    (hFB : FR + 2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es + sr2lvkpBt L W η N es ≤ B)
    (hWY : ∀ α < L.na 0, (sr2lvkdpxWY (sr2vpeKf L α) (sr2vpeWm L W N es) : ℤ) ≤ W')
    (hWB : ∀ α < L.na 0, (sr2lvkdpxWB L.nb (sr2lvkpGd L W N es).nc (sr2lvkpGd L W N es).Bt
      (sr2vpeKf L α) : ℤ) ≤ W')
    (hSW : (Sm : ℤ) ≤ W') (h16 : (16 : ℤ) ≤ W')
    (hMf1 : 1 ≤ Mf)
    (hMf : ∀ α < L.na 0, ∀ q : List ℕ, (q = pre ∨ q = []) →
      ∀ l₁ < 2 ^ (sr2lvkpGd L W N es).nK, ∀ l₂ < 2 ^ (sr2lvkpGd L W N es).nK,
      sr2vpeDS L W η N es (sr2vpeFD L W N es α) q l₁ l₂ * sr2vpePSC L W η N es α q l₁ l₂ ≤ Mf)
    {Mw : ℕ} (hMw1 : 1 ≤ Mw)
    (hMw : sr2vpeHh S L N es + 2 ^ sr2vpeEw L W η N es * (NR + 1) * (sr2vpeLp S L N es + 1) + T ≤ Mw)
    (hV : ((sr2vpeValW 1 (L.na 0 + 1) (L.na 0) (sr2vpeAW (sr2lvkpGd L W N es).nK
      (sr2lvkpBt L W η N es) pre.length Mw Mf) : ℕ) : ℤ) ≤ W') :
    Sr2lnkrexG W' Sm Z Dz ν (sr2vpeXTop L W m) E0
      (sr2lnkreVal 1 (L.na 0 + 1) (fun α => sr2lnkrePair
        (sr2vpeAv (sr2lvkpGd L W N es).nK (sr2lvkpBt L W η N es) pre.length
          (fun l => sr2lvkdpxWTv (sr2vpeHh S L N es) (sr2vpeLp S L N es) (sr2vpeEw L W η N es)
            NR NJ (2 ^ (sr2lvkpGd L W N es).nK) l pj lo)
          (fun l₁ l₂ => sr2vpeDS L W η N es (sr2vpeFD L W N es α) pre l₁ l₂ *
            sr2vpePSC L W η N es α pre l₁ l₂))
        (sr2vpeAv (sr2lvkpGd L W N es).nK (sr2lvkpBt L W η N es) 0
          (fun l => sr2lvkdpxWTv (sr2vpeHh S L N es) (sr2vpeLp S L N es) (sr2vpeEw L W η N es)
            NR NJ (2 ^ (sr2lvkpGd L W N es).nK) l pj lo)
          (fun l₁ l₂ => sr2vpeDS L W η N es (sr2vpeFD L W N es α) [] l₁ l₂ *
            sr2vpePSC L W η N es α [] l₁ l₂))) (L.na 0))
      (sr2vpeTTop L W η N es NR NJ P pv) := by
  set G := sr2lvkpGd L W N es with hG
  set Bt := sr2lvkpBt L W η N es with hBtd
  set Hh := sr2vpeHh S L N es with hHh
  set Lp := sr2vpeLp S L N es with hLp
  set Ew := sr2vpeEw L W η N es with hEwd
  have hnE : E0.length = 18 + m := H.hn
  have hw : ∀ a ≤ B, (a : ℤ) ≤ W' := fun a h => H.w h
  -- header values
  obtain ⟨p4, p5, p7, -, -, -, -⟩ := sr2vpe_pv_hdr hS
  obtain ⟨p3, p6, p9, p10, p15, p16, p17⟩ := sr2vpe_pv_hdr2 hS
  have q : ∀ o, pv o = (ν (PB + o)).toNat := fun o => (H.hpv o).symm
  have v3 : pv 3 = G.nK := by rw [q, p3]
  have v4 : pv 4 = Bt := by rw [q, p4]
  have v5 : pv 5 = G.NF := by rw [q, p5]
  have v6 : pv 6 = G.FF := by rw [q, p6]
  have v7 : pv 7 = G.NO := by rw [q, p7]
  have v9 : pv 9 = (sr2lvkpPar L W η N es fun _ => 0).NO := by rw [q, p9]
  have v10 : pv 10 = (sr2lvkpPar L W η N es fun _ => 0).FO := by rw [q, p10]
  have v15 : pv 15 = G.nc := by rw [q, p15]
  have v16 : pv 16 = Hh := by rw [q, p16]
  have v17 : pv 17 = Lp := by rw [q, p17]
  have vBd : pv 5 + pv 7 = G.Bt := by rw [v5, v7]; rfl
  have vEw : pv 5 - pv 6 + (pv 9 - pv 10) = Ew := by rw [v5, v6, v9, v10]; rfl
  have hBdBt : G.Bt ≤ Bt := by rw [hBtd]; exact Nat.le_add_right _ _
  have hBtB : Bt ≤ B := le_trans (Nat.le_add_left _ _) hFB
  have hnKB : 2 ^ G.nK + G.nK + 1 ≤ B := le_trans (by unfold sr2vpeBv; omega) hBv
  have hnp : ∀ o < 18, o < sr2lvkprpNp L.nb := fun o ho => by unfold sr2lvkprpNp; omega
  -- the bound environment
  set E1 := E0 ++ [G.nK, Bt, 0, G.NF, G.nc, G.Bt, Hh, Lp, Ew, 2 ^ G.nK] with hE1
  have hl1 : E1.length = 28 + m := by simp [hE1, hnE]; omega
  have H1 : Sr2vpeHP W' Sm Z Dz ν (17 + m) (28 + m) E1 PB (sr2lvkprpNp L.nb) B pv := by
    have := H.app [G.nK, Bt, 0, G.NF, G.nc, G.Bt, Hh, Lp, Ew, 2 ^ G.nK]
    simpa [show 18 + m + 10 = 28 + m by omega] using this
  have g0 : ∀ (xs : List ℕ) {k}, k < 18 + m → (E1 ++ xs).getD k 0 = E0.getD k 0 := by
    intro xs k hk
    rw [sr2vpe_getD_E hl1 xs (by omega), hE1, sr2vpe_getD_E hnE _ hk]
  have g1 : ∀ (xs : List ℕ) (i : ℕ), i < 10 → (E1 ++ xs).getD (18 + m + i) 0 =
      [G.nK, Bt, 0, G.NF, G.nc, G.Bt, Hh, Lp, Ew, 2 ^ G.nK].getD i 0 := by
    intro xs i hi
    rw [sr2vpe_getD_E hl1 xs (by omega), hE1, ← hnE, sr2vpe_getD_r]
  -- the tag pair sums
  set na := L.na 0
  set wq : ℕ → ℕ := fun l => sr2lvkdpxWTv Hh Lp Ew NR NJ (2 ^ G.nK) l pj lo with hwq
  set tA := sr2vpeTAE L W η N es NR NJ P pv with htA
  set V := sr2vpeAW G.nK Bt pre.length Mw Mf with hVd
  have hVW : (V : ℤ) ≤ W' := le_trans (by exact_mod_cast sr2vpe_ValW_ge _ _ _ _) hV
  have hAE : ∀ α < na, ∀ (qq : List ℕ), (qq = pre ∨ qq = []) → ∀ kLen,
      (∀ xs : List ℕ, (E1 ++ xs).getD kLen 0 = qq.length) → kLen < 28 + m →
      ∀ xs : List ℕ, Sr2lnkrexG W' Sm Z Dz ν (sr2vpeAEm L W m α kLen (28 + m + xs.length))
        (E1 ++ xs) (sr2vpeAv G.nK Bt qq.length wq (fun l₁ l₂ =>
          sr2vpeDS L W η N es (sr2vpeFD L W N es α) qq l₁ l₂ * sr2vpePSC L W η N es α qq l₁ l₂))
        tA := by
    intro α hα qq hqq kLen hkLen hkl xs
    have Hx := H1.app xs
    have hpq : ∀ x ∈ qq, x < 2 := by
      rcases hqq with rfl | rfl
      · exact hpre
      · simp
    have hdq : ∀ i < qq.length, FR + i < Sm ∧ (FR + i < Z ∨ Z + Dz ≤ FR + i) ∧
        ν (FR + i) = (qq.getD i 0 : ℤ) := by
      rcases hqq with rfl | rfl
      · exact hdig
      · simp
    have hlq : qq.length ≤ pre.length := by rcases hqq with rfl | rfl <;> simp
    have hVq : ((sr2vpeAW G.nK Bt qq.length Mw Mf : ℕ) : ℤ) ≤ W' :=
      le_trans (by exact_mod_cast sr2vpe_AW_len _ _ _ _ hlq) hVW
    have hb : ∀ i < 10, 18 + m + i < 28 + m + xs.length := fun i hi => by omega
    have r := sr2vpe_AE_G (S := S) (η := η) (N := N) (es := es) Hx hS α (pre := qq) (FR := FR)
      (kFR := 15) (kBt := 19 + m) (kNF := 21 + m) (kNc := 22 + m) (kBd := 23 + m)
      (kH := 24 + m) (kL := 25 + m) (kE := 26 + m) (kM := 27 + m) (kNK := 18 + m) (kLen := kLen)
      (Hh := Hh) (Lp := Lp) (Ew := Ew) (NR := NR) (NJ := NJ) (PO := PO) (LO := LO) (P := P)
      (T := T) (X := X) (pj := pj) (lo := lo) (Mf := Mf) (Mw := Mw)
      (tf := sr2vpeTFs L W N es pv G.nK)
      (by omega) (by rw [g0 xs (by omega), hFR])
      (by omega) (by rw [show 19 + m = 18 + m + 1 by omega, g1 xs 1 (by omega)]; rfl)
      (by omega) (by rw [show 21 + m = 18 + m + 3 by omega, g1 xs 3 (by omega)]; rfl)
      (by omega) (by rw [show 22 + m = 18 + m + 4 by omega, g1 xs 4 (by omega)]; rfl)
      (by omega) (by rw [show 23 + m = 18 + m + 5 by omega, g1 xs 5 (by omega)]; rfl)
      (by omega) (by rw [show 18 + m = 18 + m + 0 by rfl, g1 xs 0 (by omega)]; rfl)
      (by omega) (hkLen xs)
      (by omega) (by rw [show 24 + m = 18 + m + 6 by omega, g1 xs 6 (by omega)]; rfl)
      (by omega) (by rw [show 25 + m = 18 + m + 7 by omega, g1 xs 7 (by omega)]; rfl)
      (by omega) (by rw [show 26 + m = 18 + m + 8 by omega, g1 xs 8 (by omega)]; rfl)
      (by omega) (by rw [show 27 + m = 18 + m + 9 by omega, g1 xs 9 (by omega)]; rfl)
      (by omega) (by rw [g0 xs (by omega), hNR]) (by rw [g0 xs (by omega), hNJ])
      (by rw [g0 xs (by omega), hPO]) (by rw [g0 xs (by omega), hLO])
      hmem hP hT hTs hTm hX hXM hXB hEw hpq hdq hchunk hBv (hKG α hα) (hTB α hα) hFB
      (hWY α hα) (hWB α hα) hSW h16 hMf1 (hMf α hα qq hqq) hMw1 hMw hVq
      (single_le_sum (f := fun α => sr2vpeTFe L W N es α pv G.nK) (fun _ _ => Nat.zero_le _)
        (mem_range.2 hα))
    exact r
  -- the alternative sum
  have hAc := sr2vpe_Ac_G (W := W') (Sm := Sm) (Z := Z) (Dz := Dz) (ν := ν) (sr2vpeAEm L W m) 14
    (20 + m) 1 (na + 1) na E1
    (Ap := fun α => sr2vpeAv G.nK Bt pre.length wq (fun l₁ l₂ =>
      sr2vpeDS L W η N es (sr2vpeFD L W N es α) pre l₁ l₂ * sr2vpePSC L W η N es α pre l₁ l₂))
    (A0 := fun α => sr2vpeAv G.nK Bt 0 wq (fun l₁ l₂ =>
      sr2vpeDS L W η N es (sr2vpeFD L W N es α) [] l₁ l₂ * sr2vpePSC L W η N es α [] l₁ l₂))
    (tA := tA) (V := V)
    (fun α hα xs hxs => by
      constructor
      · have := hAE α hα pre (Or.inl rfl) 14 (fun xs => by rw [g0 xs (by omega), hLen]) (by omega) xs
        rw [hl1]; rw [hxs] at this; exact this
      · have := hAE α hα [] (Or.inr rfl) (20 + m)
          (fun xs => by rw [show 20 + m = 18 + m + 2 by omega, g1 xs 2 (by omega)]; rfl)
          (by omega) (xs ++ [sr2vpeAv G.nK Bt pre.length wq (fun l₁ l₂ =>
            sr2vpeDS L W η N es (sr2vpeFD L W N es α) pre l₁ l₂ * sr2vpePSC L W η N es α pre l₁ l₂)])
        rw [← List.append_assoc] at this
        simp only [List.length_append, List.length_singleton, hxs, List.length_nil] at this
        rw [hl1]; exact this)
    (fun i hi => by
      have hwq' : ∀ l < 2 ^ G.nK, wq l ≤ Mw := fun l _ =>
        sr2vpe_WTv_le (hTm l) hMw
      have F := (sr2vpe_AW_facts G.nK Bt pre.length Mw Mf).2.2.2.2.1
      constructor
      · exact le_trans (sr2vpe_Av_le hwq' (fun l₁ h₁ l₂ h₂ => hMf i hi pre (Or.inl rfl) l₁ h₁ l₂ h₂)) F
      · exact le_trans (sr2vpe_Av_le hwq' (fun l₁ h₁ l₂ h₂ => hMf i hi [] (Or.inr rfl) l₁ h₁ l₂ h₂)) F)
    (le_trans (Nat.le_add_left 1 _) (sr2vpe_AW_facts G.nK Bt pre.length Mw Mf).1) hV
  rw [hl1] at hAc
  -- the header loads
  have rd : ∀ (xs : List ℕ) (o : ℕ), o < 18 →
      Sr2lnkrexG W' Sm Z Dz ν (sr2vpeXP (17 + m) o) (E0 ++ xs) (pv o) 60 :=
    fun xs o ho => sr2vpe_XP_G H xs (hnp o ho)
  have hpvB : ∀ o < 18, pv o ≤ B := fun o ho => by have := H.hB o (hnp o ho); omega
  have l10 : Sr2lnkrexG W' Sm Z Dz ν (.pow2 (.v (18 + m)))
      (E0 ++ [G.nK, Bt, 0, G.NF, G.nc, G.Bt, Hh, Lp, Ew]) (2 ^ G.nK) (15 + 50 + 30 * G.nK) := by
    have hv := Sr2lnkrexG.vat (W := W') (S := Sm) (PB := Z) (D := Dz) (ν := ν)
      (env := E0 ++ [G.nK, Bt, 0, G.NF, G.nc, G.Bt, Hh, Lp, Ew]) (k := 18 + m) (y := G.nK) (by simp; omega)
      (by rw [← hnE, show E0.length = E0.length + 0 by rfl, sr2vpe_getD_r]; rfl)
      (hw _ (le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ 1) hnKB)))
    exact Sr2lnkrexG.pow2 hv (hw _ hnKB)
  have l9 : Sr2lnkrexG W' Sm Z Dz ν
      (.add (.sub (sr2vpeXP (17 + m) 5) (sr2vpeXP (17 + m) 6))
        (.sub (sr2vpeXP (17 + m) 9) (sr2vpeXP (17 + m) 10)))
      (E0 ++ [G.nK, Bt, 0, G.NF, G.nc, G.Bt, Hh, Lp]) Ew (60 + 60 + 27 + (60 + 60 + 27) + 20) := by
    have := Sr2lnkrexG.add (Sr2lnkrexG.sub (rd [G.nK, Bt, 0, G.NF, G.nc, G.Bt, Hh, Lp] 5 (by omega)) (rd [G.nK, Bt, 0, G.NF, G.nc, G.Bt, Hh, Lp] 6 (by omega)))
      (Sr2lnkrexG.sub (rd [G.nK, Bt, 0, G.NF, G.nc, G.Bt, Hh, Lp] 9 (by omega)) (rd [G.nK, Bt, 0, G.NF, G.nc, G.Bt, Hh, Lp] 10 (by omega)))
      (by rw [vEw]; exact hw Ew (le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ 1) hEw)))
    rwa [vEw] at this
  have l6 : Sr2lnkrexG W' Sm Z Dz ν (.add (sr2vpeXP (17 + m) 5) (sr2vpeXP (17 + m) 7))
      (E0 ++ [G.nK, Bt, 0, G.NF, G.nc]) G.Bt (60 + 60 + 20) := by
    have := Sr2lnkrexG.add (rd [G.nK, Bt, 0, G.NF, G.nc] 5 (by omega)) (rd [G.nK, Bt, 0, G.NF, G.nc] 7 (by omega))
      (by rw [vBd]; exact hw _ (le_trans hBdBt hBtB))
    rwa [vBd] at this
  have e1 : ∀ (xs : List ℕ) (y : ℕ), E0 ++ xs ++ [y] = E0 ++ (xs ++ [y]) := fun _ _ => by simp
  have t10 := Sr2lnkrexG.lett l10 (by rw [e1]; exact hAc)
  have t9 := Sr2lnkrexG.lett l9 (by rw [e1]; exact t10)
  have t8 := Sr2lnkrexG.lett (by have := rd [G.nK, Bt, 0, G.NF, G.nc, G.Bt, Hh] 17 (by omega); rwa [v17] at this) (by rw [e1]; exact t9)
  have t7 := Sr2lnkrexG.lett (by have := rd [G.nK, Bt, 0, G.NF, G.nc, G.Bt] 16 (by omega); rwa [v16] at this) (by rw [e1]; exact t8)
  have t6 := Sr2lnkrexG.lett l6 (by rw [e1]; exact t7)
  have t5 := Sr2lnkrexG.lett (by have := rd [G.nK, Bt, 0, G.NF] 15 (by omega); rwa [v15] at this) (by rw [e1]; exact t6)
  have t4 := Sr2lnkrexG.lett (by have := rd [G.nK, Bt, 0] 5 (by omega); rwa [v5] at this) (by rw [e1]; exact t5)
  have t3 := Sr2lnkrexG.lett (Sr2lnkrexG.c (W := W') (S := Sm) (PB := Z) (D := Dz) (ν := ν)
    (env := E0 ++ [G.nK, Bt]) (n := 0) (by have := hw 0 (Nat.zero_le _); simpa using this))
    (by rw [e1]; exact t4)
  have t2 := Sr2lnkrexG.lett (by have := rd [G.nK] 4 (by omega); rwa [v4] at this) (by rw [e1]; exact t3)
  have t1 := Sr2lnkrexG.lett (by have := rd [] 3 (by omega); rwa [v3, List.append_nil] at this) (by simpa using t2)
  unfold sr2vpeXTop sr2vpeTTop
  refine t1.mono ?_
  show _ ≤ 2000 + 30 * G.nK + (na * (2 * tA + 30) + sr2vpeValT (na + 1) na)
  omega

end Top

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Projected visible kind RAM, pe: the value of the top expression (`ModSr2LayVisKindProjRamPeVq`)

Prefix `sr2vpe`. **`sr2vpe_top_val`**: the value of `sr2vpe_Top_G` (with the CSR mass,
`pj = sr2lvkdpxPj π`, `lo = csr.lOff`) is the projected `pe pre`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

section Vq

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ} {N : ℕ}
  {es : List ℕ}

/-- The weight builder value is the projected pair weight. -/
theorem sr2vpe_WTv_eq {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (lo : ℕ → ℕ)
    (hcard : ∀ (v : Fin numR) (j : Fin numJ),
      (inst.L v j).card = lo (v.val * numJ + j.val + 1) - lo (v.val * numJ + j.val)) (l₁ l₂ : ℕ) :
    sr2lvkdpxWTv (sr2vpeHh S L N es) (sr2vpeLp S L N es) (sr2vpeEw L W η N es) numR numJ
        (2 ^ (sr2lvkpGd L W N es).nK) l₁ (sr2lvkdpxPj π) lo =
      sr2lvkpWq S L W η N es inst π l₁ l₂ := by
  unfold sr2lvkdpxWTv
  rw [sr2lvkdpx_mass_eq inst π _ l₁ lo hcard]
  rfl

/-- The tag pair sum value is `sr2vpeA`. -/
theorem sr2vpe_Av_eq {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (lo : ℕ → ℕ)
    (hcard : ∀ (v : Fin numR) (j : Fin numJ),
      (inst.L v j).card = lo (v.val * numJ + j.val + 1) - lo (v.val * numJ + j.val))
    (α : ℕ) (q : List ℕ) :
    sr2vpeAv (sr2lvkpGd L W N es).nK (sr2lvkpBt L W η N es) q.length
        (fun l => sr2lvkdpxWTv (sr2vpeHh S L N es) (sr2vpeLp S L N es) (sr2vpeEw L W η N es)
          numR numJ (2 ^ (sr2lvkpGd L W N es).nK) l (sr2lvkdpxPj π) lo)
        (fun l₁ l₂ => sr2vpeDS L W η N es (sr2vpeFD L W N es α) q l₁ l₂ *
          sr2vpePSC L W η N es α q l₁ l₂) =
      sr2vpeA L W η N es S inst π (sr2vpeFD L W N es) α q := by
  unfold sr2vpeAv sr2vpeA
  refine sum_congr rfl fun l₁ _ => sum_congr rfl fun l₂ _ => ?_
  dsimp only
  rw [sr2vpe_WTv_eq (S := S) (W := W) (η := η) (N := N) (es := es) inst π lo hcard l₁ l₂]

/-- **The value of the top expression is the projected `pe`.** -/
theorem sr2vpe_top_val {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w) (lo : ℕ → ℕ)
    (hcard : ∀ (v : Fin numR) (j : Fin numJ),
      (inst.L v j).card = lo (v.val * numJ + j.val + 1) - lo (v.val * numJ + j.val))
    {pre : List ℕ} (hlen : pre.length ≤ 2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es)
    (hlt : ∀ x ∈ pre, x < 2) :
    sr2lnkreVal 1 (L.na 0 + 1) (fun α => sr2lnkrePair
        (sr2vpeAv (sr2lvkpGd L W N es).nK (sr2lvkpBt L W η N es) pre.length
          (fun l => sr2lvkdpxWTv (sr2vpeHh S L N es) (sr2vpeLp S L N es) (sr2vpeEw L W η N es)
            numR numJ (2 ^ (sr2lvkpGd L W N es).nK) l (sr2lvkdpxPj π) lo)
          (fun l₁ l₂ => sr2vpeDS L W η N es (sr2vpeFD L W N es α) pre l₁ l₂ *
            sr2vpePSC L W η N es α pre l₁ l₂))
        (sr2vpeAv (sr2lvkpGd L W N es).nK (sr2lvkpBt L W η N es) 0
          (fun l => sr2lvkdpxWTv (sr2vpeHh S L N es) (sr2vpeLp S L N es) (sr2vpeEw L W η N es)
            numR numJ (2 ^ (sr2lvkpGd L W N es).nK) l (sr2lvkdpxPj π) lo)
          (fun l₁ l₂ => sr2vpeDS L W η N es (sr2vpeFD L W N es α) [] l₁ l₂ *
            sr2vpePSC L W η N es α [] l₁ l₂))) (L.na 0) =
      (sr2lvkpFamAt S L W η N es inst π rd).pe pre := by
  rw [sr2vpe_pe_val L W η N es S inst π rd (sr2vpeFD L W N es) (sr2vpeED L W N es)
    (fun α a b _ _ => sr2vpe_FD_cast L W N es α a b) hlen hlt]
  congr 1
  funext α
  rw [sr2vpe_Av_eq inst π lo hcard α pre]
  have := sr2vpe_Av_eq (S := S) (W := W) (η := η) (N := N) (es := es) inst π lo hcard α []
  simp only [List.length_nil] at this
  rw [this]

end Vq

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
# Dense visible kind pe: the estimator as integer fraction pairs (`ModSr2LayVisKindDenseRamPeVa`)

Prefix `sr2lvkdpe`. The dense family's `pe` (`sr2lvePeC G.nT G.Bt 1 (range na) id wt T`) is the
capped fraction sum `sr2lnkreVal 1 (na + 1) (pairs A_α(pre) A_α([])) na` of the integers

`A_α(pre) = sr2vpeAv nK Bt |pre| wq (fun l₁ l₂ => sr2lvkdpxCyl G (sr2lvkdpeFac L α) R₁ R₂ d₁ d₂)`

(`sr2lvkdpeA`, **`sr2lvkdpe_pe_val`**): the weight `wq l = sr2lvkdWq … l 0`, the joint-floor unit
factor `sr2lvkdpxFJf` over the tables `sr2vpeTA/TQ/TS L α`, `R_i = sr2lvkdpeR Bt |pre| l_i`,
`d_i = sr2lvkdpeD Bt pre l_i`. The scale is `2^{sr2lvkdpeKK α}` (constant per `α`).

* `sr2lvkdpe_peC_bridge`: the dense estimator is the projected-shape estimator `sr2lvkpePeC`
  with a factor that ignores the tags.
* `sr2lvkdpe_cyl_cast`: `Cyl G (Fac α) = 2^{KK α} · Σ_{Cyl₁} Σ_{Cyl₂} Tq`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. The bridge to the projected-shape estimator -/

section Bridge

variable {ι : Type*}

theorem sr2lvkdpe_peC_bridge (nT Bt D : ℕ) (A : Finset ι) (wt : ℕ → ℕ → ℝ)
    (T : ι → ℕ → ℕ → ℝ) (pre : List ℕ) :
    sr2lvePeC nT Bt D A id wt T pre =
      sr2lvkpePeC nT Bt D A wt (fun α _ _ x y => T α x y) pre := by
  have hZ : ∀ α, sr2lveZ nT Bt id wt T α = sr2lvkpeZ nT Bt wt (fun α _ _ x y => T α x y) α := by
    intro α
    unfold sr2lveZ sr2lvkpeZ sr2lvkpePm sr2lvePm
    rw [sum_mul]
    refine sum_congr rfl fun l₁ _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun l₂ _ => ?_
    split_ifs <;> simp
  have hP : sr2lvePot (nT := nT) (Bt := Bt) A id wt T =
      sr2lvkpePot (nT := nT) (Bt := Bt) A wt (fun α _ _ x y => T α x y) := by
    funext φ
    unfold sr2lvePot sr2lvkpePot
    refine sum_congr rfl fun α _ => ?_
    rw [hZ α]
    rfl
  unfold sr2lvePeC sr2lvkpePeC sr2lvePe sr2lvkpePe
  rw [hP]

end Bridge

/-! ## 2. The unit factor and its scale -/

/-- The joint-floor unit factor of alternative `α`. -/
noncomputable def sr2lvkdpeFac (L : Sr2LaySpec) (α : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  sr2lvkdpxFJf (sr2vpeTA L α) (sr2vpeTQ L α) (sr2vpeTS L α)

/-- The scale exponent of alternative `α` (a sum over the units). -/
noncomputable def sr2lvkdpeKK (L : Sr2LaySpec) (G : Sr2lvkdGeo L.nb) (α : ℕ) : ℕ :=
  ∑ j : Fin L.nb, ∑ c : Fin (G.nc + 1),
    sr2lvkdpxKJ (sr2lvkpzxU L α j).num.natAbs (sr2lvkpzxU L α j).den
      (if 0 ≤ (sr2lvkpzxU L α j).num then 1 else 0)
      (sr2lvkdCw (G.mF j) (G.fF j) (G.nc + 1) c + sr2lvkdCw (G.mO j) (G.fO j) (G.nc + 1) c)

theorem sr2lvkdpe_tab (L : Sr2LaySpec) (α : ℕ) (j : Fin L.nb) :
    (sr2vpeTA L α).getD j 0 = (sr2lvkpzxU L α j).num.natAbs ∧
    (sr2vpeTQ L α).getD j 0 = (sr2lvkpzxU L α j).den ∧
    (sr2vpeTS L α).getD j 0 = (if 0 ≤ (sr2lvkpzxU L α j).num then 1 else 0) :=
  sr2lvkdpx_tab_get L.nb (sr2lvkpzxU L α) j.isLt

theorem sr2lvkdpe_sdiff_cw (m f C X₁ X₂ : ℕ) (c : Fin C) :
    (sr2lvkdCell m f C X₁ c \ sr2lvkdCell m f C X₂ c).card ≤ sr2lvkdCw m f C c :=
  (card_le_card (sdiff_subset.trans (sr2lvkd_cell_mem m f C X₁ c).1)).trans (card_range _).le

/-- **The unit product in `ℚ`**: the scale times the local factor. -/
theorem sr2lvkdpe_unit_cast (L : Sr2LaySpec) (G : Sr2lvkdGeo L.nb) (α X₁ X₂ : ℕ) :
    ((∏ j : Fin L.nb, ∏ c : Fin (G.nc + 1),
      sr2lvkdpeFac L α j (sr2lvkdCw (G.mF j) (G.fF j) (G.nc + 1) c)
        (sr2lvkdCw (G.mO j) (G.fO j) (G.nc + 1) c) (sr2lvkdpxSF G X₁ X₂ j c)
        (sr2lvkdpxSO G X₁ X₂ j c) : ℕ) : ℚ) =
      2 ^ sr2lvkdpeKK L G α * sr2lvkdTq L G 0 α X₁ X₂ := by
  push_cast
  unfold sr2lvkdpeKK sr2lvkdTq
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun c _ => ?_
  obtain ⟨tA, tQ, tS⟩ := sr2lvkdpe_tab L α j
  unfold sr2lvkdpeFac sr2lvkdpxFJf
  rw [tA, tQ, tS]
  have hs : sr2lvkdpxSF G X₁ X₂ j c + sr2lvkdpxSO G X₁ X₂ j c ≤
      sr2lvkdCw (G.mF j) (G.fF j) (G.nc + 1) c + sr2lvkdCw (G.mO j) (G.fO j) (G.nc + 1) c :=
    Nat.add_le_add (sr2lvkdpe_sdiff_cw _ _ _ _ _ c) (sr2lvkdpe_sdiff_cw _ _ _ _ _ c)
  rw [sr2lvkdpx_fj_cast (sr2lvkpzxU L α j) hs, sr2lvkpzx_U_fin]
  rfl

/-- **The cylinder pair sum** of the unit factor: the scale times the cylinder sum of `Tq`. -/
theorem sr2lvkdpe_cyl_cast (L : Sr2LaySpec) (G : Sr2lvkdGeo L.nb) (α R1 R2 : ℕ)
    (d1 d2 : ℕ → ℕ) :
    ((sr2lvkdpxCyl G (sr2lvkdpeFac L α) R1 R2 d1 d2 : ℕ) : ℝ) =
      2 ^ sr2lvkdpeKK L G α * ∑ x ∈ sr2lvkdpeCmp G.Bt R1 d1, ∑ y ∈ sr2lvkdpeCmp G.Bt R2 d2,
        ((sr2lvkdTq L G 0 α x y : ℚ) : ℝ) := by
  unfold sr2lvkdpxCyl
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have h := sr2lvkdpe_unit_cast L G α x y
  have h' := congrArg (fun q : ℚ => (q : ℝ)) h
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] at h'
  rw [← h']
  push_cast
  rfl

/-! ## 3. The integer numerators -/

section Inst

variable (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (N : ℕ) (es : List ℕ)

/-- **The integer numerator** `A_α(pre)` of the dense kind. -/
noncomputable def sr2lvkdpeA {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (α : ℕ) (pre : List ℕ) : ℕ :=
  sr2vpeAv (sr2lvkdGeoOf L W N es).nK (sr2lvkdGeoOf L W N es).Bt pre.length
    (fun l => sr2lvkdWq S L (sr2lvkdGeoOf L W N es) N es inst π l 0)
    (fun l₁ l₂ => sr2lvkdpxCyl (sr2lvkdGeoOf L W N es) (sr2lvkdpeFac L α)
      (sr2lvkdpeR (sr2lvkdGeoOf L W N es).Bt pre.length l₁)
      (sr2lvkdpeR (sr2lvkdGeoOf L W N es).Bt pre.length l₂)
      (sr2lvkdpeD (sr2lvkdGeoOf L W N es).Bt pre l₁)
      (sr2lvkdpeD (sr2lvkdGeoOf L W N es).Bt pre l₂))

theorem sr2lvkdpe_A_cast {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (α : ℕ) (pre : List ℕ) :
    (sr2lvkdpeA S L W N es inst π α pre : ℝ) =
      2 ^ sr2lvkdpeKK L (sr2lvkdGeoOf L W N es) α *
        sr2vpeM (sr2lvkdGeoOf L W N es).nT (sr2lvkdGeoOf L W N es).Bt
          (sr2lvkdWt S L (sr2lvkdGeoOf L W N es) N es inst π)
          (fun α _ _ x y => sr2lvkdT0 L (sr2lvkdGeoOf L W N es) N α x y) α pre := by
  unfold sr2lvkdpeA sr2vpeAv sr2vpeM
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun l₁ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l₂ _ => ?_
  split_ifs
  · simp
  · rw [sr2lvkdpe_cyl_cast]
    have hq : sr2lvkdWq S L (sr2lvkdGeoOf L W N es) N es inst π l₁ l₂ =
        sr2lvkdWq S L (sr2lvkdGeoOf L W N es) N es inst π l₁ 0 := rfl
    unfold sr2lvkdWt sr2lvkdT0 sr2lvkdpeCyl sr2lvkdTq
    rw [hq]
    ring

/-- **The dense `pe` as integer fraction pairs.** -/
theorem sr2lvkdpe_pe_val (η : ℚ) {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w) {pre : List ℕ}
    (hlen : pre.length ≤ (sr2lvkdGeoOf L W N es).nT * (sr2lvkdGeoOf L W N es).Bt)
    (hlt : ∀ x ∈ pre, x < 2) :
    (sr2lvkdFamAt S L W η N es inst π rd).pe pre =
      sr2lnkreVal 1 (L.na 0 + 1) (fun α => sr2lnkrePair (sr2lvkdpeA S L W N es inst π α pre)
        (sr2lvkdpeA S L W N es inst π α [])) (L.na 0) := by
  show sr2lvePeC _ _ 1 (range (L.na 0)) id _ _ pre = _
  rw [sr2lvkdpe_peC_bridge]
  exact sr2vpe_peC_eq hlen hlt _ _ _ _ (fun α => 2 ^ sr2lvkdpeKK L (sr2lvkdGeoOf L W N es) α)
    (fun _ _ => by positivity)
    (fun α _ => sr2lvkdpe_A_cast S L W N es inst π α pre)
    (fun α _ => sr2lvkdpe_A_cast S L W N es inst π α [])

end Inst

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
# Projected visible kind RAM, pe: the factor value bound (`ModSr2LayVisKindProjRamPeWf`)

Prefix `sr2vpw`. A pre-independent bound `sr2vpwMf` on the per-pair factor `DS · PSC` of the
projected pe (`sr2vpw_Mf`), for every alternative `α < na`, prefix and tags:
* `DS(FD α) ≤ 2^Bd · 2^Bd · 2^{Kf · Bd}` (`Bd = Gd.Bt`, `Kf = Σ_α sr2vpeKf α`);
* `PSC α ≤ 2^Q · 2^Q · 2^{Ec · B · nb · T}` (`Q = T · RepW Ac`, `Ec = Σ_{g, α} sr2vpeE g α`,
  `B = sr2lvkdB` bounds the copies `Kk`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The table constant (bounds every `sr2vpeKf α`, `α < na`). -/
noncomputable def sr2vpwKf (L : Sr2LaySpec) : ℕ := ∑ α ∈ range (L.na 0), sr2vpeKf L α

/-- The exponent constant (bounds every `sr2vpeE g α`, `g < nb`, `α < na`). -/
noncomputable def sr2vpwEc (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℕ :=
  ∑ g ∈ range L.nb, ∑ α ∈ range (L.na 0), sr2vpeE L W g α

/-- The high-cylinder width `T · RepW Ac`. -/
noncomputable def sr2vpwQ (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) : ℕ :=
  sr2lvkpT L W η N es * sr2lvkpRepW L W η N es (sr2lvkpAc L W)

/-- **The factor value bound.** -/
noncomputable def sr2vpwMf (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) : ℕ :=
  (2 ^ (sr2lvkpGd L W N es).Bt * 2 ^ (sr2lvkpGd L W N es).Bt *
      2 ^ (sr2vpwKf L * (sr2lvkpGd L W N es).Bt)) *
    (2 ^ sr2vpwQ L W η N es * 2 ^ sr2vpwQ L W η N es *
      2 ^ (sr2vpwEc L W * sr2lvkdB L W * L.nb * sr2lvkpT L W η N es))

section Wf

variable (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) (es : List ℕ)

theorem sr2vpw_Kf_le {α : ℕ} (hα : α < L.na 0) : sr2vpeKf L α ≤ sr2vpwKf L :=
  single_le_sum (f := fun α => sr2vpeKf L α) (fun _ _ => Nat.zero_le _) (mem_range.2 hα)

theorem sr2vpw_E_le {g α : ℕ} (hg : g < L.nb) (hα : α < L.na 0) :
    sr2vpeE L W g α ≤ sr2vpwEc L W := by
  have h1 := single_le_sum (f := fun α => sr2vpeE L W g α) (fun _ _ => Nat.zero_le _)
    (mem_range.2 hα)
  have h2 := single_le_sum (f := fun g => ∑ α ∈ range (L.na 0), sr2vpeE L W g α)
    (fun _ _ => Nat.zero_le _) (mem_range.2 hg)
  exact h1.trans h2

theorem sr2vpw_cmp_card (w c : ℕ) (d : ℕ → ℕ) : (sr2lvkdpeCmp w c d).card ≤ 2 ^ w :=
  (card_filter_le _ _).trans (card_range _).le

theorem sr2vpw_sum2_le {s t : Finset ℕ} {f : ℕ → ℕ → ℕ} {M a b : ℕ} (hs : s.card ≤ a)
    (ht : t.card ≤ b) (hf : ∀ x ∈ s, ∀ y ∈ t, f x y ≤ M) :
    ∑ x ∈ s, ∑ y ∈ t, f x y ≤ a * b * M := by
  calc ∑ x ∈ s, ∑ y ∈ t, f x y ≤ ∑ _x ∈ s, ∑ _y ∈ t, M :=
        sum_le_sum fun x hx => sum_le_sum fun y hy => hf x hx y hy
    _ = s.card * (t.card * M) := by simp [sum_const, smul_eq_mul]
    _ ≤ a * (b * M) := Nat.mul_le_mul hs (Nat.mul_le_mul_right _ ht)
    _ = a * b * M := by ring

/-- The dense factor of one word pair. -/
theorem sr2vpw_FD_le {α : ℕ} (hα : α < L.na 0) (a b : ℕ) :
    sr2vpeFD L W N es α a b ≤ 2 ^ (sr2vpwKf L * (sr2lvkpGd L W N es).Bt) := by
  set G := sr2lvkpGd L W N es with hG
  have hT := sr2vpe_tabOk (L := L) α
  have hK := sr2vpw_Kf_le L hα
  unfold sr2vpeFD
  calc _ ≤ ∏ j : Fin L.nb, ∏ c : Fin (G.nc + 1), 2 ^ (sr2vpwKf L *
        (sr2lvkdCw (G.mF j) (G.fF j) (G.nc + 1) c + sr2lvkdCw (G.mO j) (G.fO j) (G.nc + 1) c)) := by
        refine prod_le_prod (fun _ _ => Nat.zero_le _) fun j _ => ?_
        refine prod_le_prod (fun _ _ => Nat.zero_le _) fun c _ => ?_
        have hja : (j : ℕ) < (sr2vpeTA L α).length := by rw [hT.lenA]; exact j.isLt
        unfold sr2vpeFac sr2lvkdpxFSf
        exact sr2lvkdpx_fs_le (sr2lvkdpe_sdiff_cw _ _ _ _ _ c) (sr2lvkdpe_sdiff_cw _ _ _ _ _ c)
          ((hT.a _ (sr2lvkdpx_tab_mem hja)).trans hK)
    _ = 2 ^ (sr2vpwKf L * G.Bt) := by
        simp only [prod_pow_eq_pow_sum, ← mul_sum]
        congr 2
        have hBt : G.Bt = ∑ j, G.wF j + ∑ j, G.wO j := rfl
        rw [hBt, ← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_add_distrib, sr2lvkd_cw_sum _ _ _ (by omega), sr2lvkd_cw_sum _ _ _ (by omega)]
        rfl

/-- The dense pair sum. -/
theorem sr2vpw_DS_le {α : ℕ} (hα : α < L.na 0) (q : List ℕ) (l₁ l₂ : ℕ) :
    sr2vpeDS L W η N es (sr2vpeFD L W N es α) q l₁ l₂ ≤
      2 ^ (sr2lvkpGd L W N es).Bt * 2 ^ (sr2lvkpGd L W N es).Bt *
        2 ^ (sr2vpwKf L * (sr2lvkpGd L W N es).Bt) := by
  unfold sr2vpeDS
  exact sr2vpw_sum2_le (sr2vpw_cmp_card _ _ _) (sr2vpw_cmp_card _ _ _)
    fun a _ b _ => sr2vpw_FD_le L W N es hα a b

/-- The string-cell product of one pair of high words. -/
theorem sr2vpw_PP_le {α : ℕ} (hα : α < L.na 0) (l₁ l₂ x y : ℕ) :
    sr2vpePP L W η N es α l₁ l₂ x y ≤
      2 ^ (sr2vpwEc L W * sr2lvkdB L W * L.nb * sr2lvkpT L W η N es) := by
  set E := sr2vpwEc L W
  set B := sr2lvkdB L W
  have hg : ∀ s : ℕ, ∀ g ∈ range L.nb, (if sr2lvkpIsP L W g then
      ∏ c ∈ range (sr2lvkpKk L W η N es g),
        sr2vpeV L W g α (sr2vpeCh L W η N es l₁ s g c)
          (sr2vpeWin (sr2lvkpOff L W η N es (sr2lvkpAc L W) s g c) (sr2lvkpAc L W g) x)
          (sr2vpeCh L W η N es l₂ s g c)
          (sr2vpeWin (sr2lvkpOff L W η N es (sr2lvkpAc L W) s g c) (sr2lvkpAc L W g) y)
      else 1) ≤ 2 ^ (E * B) := fun s g hg' => by
    have hgl := mem_range.1 hg'
    split_ifs
    · calc _ ≤ ∏ _c ∈ range (sr2lvkpKk L W η N es g), 2 ^ E := by
            refine prod_le_prod (fun _ _ => Nat.zero_le _) fun c _ => ?_
            unfold sr2vpeV
            exact Nat.pow_le_pow_right (by norm_num)
              ((Nat.sub_le _ _).trans (sr2vpw_E_le L W hgl hα))
        _ = 2 ^ (E * sr2lvkpKk L W η N es g) := by rw [prod_const, card_range, ← pow_mul]
        _ ≤ 2 ^ (E * B) := Nat.pow_le_pow_right (by norm_num)
            (Nat.mul_le_mul_left _ (sr2lvkprw_kk_le L W η N es g))
    · exact Nat.one_le_two_pow
  unfold sr2vpePP
  calc _ ≤ ∏ _s ∈ range (sr2lvkpT L W η N es), ∏ _g ∈ range L.nb, 2 ^ (E * B) :=
        prod_le_prod (fun _ _ => Nat.zero_le _) fun s _ =>
          prod_le_prod (fun _ _ => Nat.zero_le _) fun g hg' => hg s g hg'
    _ = 2 ^ (E * B * L.nb * sr2lvkpT L W η N es) := by
        rw [prod_const, prod_const, card_range, card_range, ← pow_mul, ← pow_mul, mul_assoc (E * B)]

/-- The projected pair sum. -/
theorem sr2vpw_PSC_le {α : ℕ} (hα : α < L.na 0) (q : List ℕ) (l₁ l₂ : ℕ) :
    sr2vpePSC L W η N es α q l₁ l₂ ≤
      2 ^ sr2vpwQ L W η N es * 2 ^ sr2vpwQ L W η N es *
        2 ^ (sr2vpwEc L W * sr2lvkdB L W * L.nb * sr2lvkpT L W η N es) := by
  unfold sr2vpePSC sr2vpePS
  exact sr2vpw_sum2_le (sr2vpw_cmp_card _ _ _) (sr2vpw_cmp_card _ _ _)
    fun x _ y _ => sr2vpw_PP_le L W η N es hα l₁ l₂ x y

/-- **The per-pair factor bound** (pre-independent). -/
theorem sr2vpw_Mf {α : ℕ} (hα : α < L.na 0) (q : List ℕ) (l₁ l₂ : ℕ) :
    sr2vpeDS L W η N es (sr2vpeFD L W N es α) q l₁ l₂ * sr2vpePSC L W η N es α q l₁ l₂ ≤
      sr2vpwMf L W η N es :=
  Nat.mul_le_mul (sr2vpw_DS_le L W η N es hα q l₁ l₂) (sr2vpw_PSC_le L W η N es hα q l₁ l₂)

theorem sr2vpw_Mf_pos : 1 ≤ sr2vpwMf L W η N es := by
  unfold sr2vpwMf
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

end Wf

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
# Projected visible kind RAM, pe: the word sum of the call (`ModSr2LayVisKindProjRamPeWa`)

Prefix `sr2vpw`. Helpers of the call lemma (ModSr2LayVisKindProjRamPeW):
* `sr2vpw_F_nn`: every param-block entry is a natural number; `sr2vpwVp` (the sum of the
  entries) bounds each (`sr2vpw_F_le`);
* `sr2vpwMw` (the weight bound `Hh + 2^Ew (numR+1)(Lp+1) + T`, **no addresses**) and
  `sr2vpwQv`: the sum of every value the pe expression must hold in a word, besides the
  addresses (`PB + np` and below). The need makes `PB + np + Qv ≤ space ≤ word`;
* the argument list `sr2vpwArgs` and its entries.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-! ## 1. The param block entries -/

theorem sr2vpw_getD_nn {l : List ℤ} (h : ∀ x ∈ l, 0 ≤ x) (i : ℕ) : 0 ≤ l.getD i 0 := by
  rw [List.getD_eq_getElem?_getD]
  rcases hx : l[i]? with _ | x
  · simp
  · simpa using h x (List.mem_of_getElem? hx)

theorem sr2vpw_F_nn (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (N : ℕ) (es : List ℕ) (i : ℕ) : 0 ≤ sr2lvkprpF S L W η N es i := by
  unfold sr2lvkprpF
  split_ifs
  · exact sr2vpw_getD_nn (by simp [sr2lvkprpHdr]; positivity) _
  · refine sr2vpw_getD_nn ?_ _
    unfold sr2lvkprpGrp
    split_ifs
    · simp
    · simp

/-- The sum of the param block entries. -/
noncomputable def sr2vpwVp (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (N : ℕ) (es : List ℕ) : ℕ :=
  ∑ i ∈ range (sr2lvkprpNp L.nb), (sr2lvkprpF S L W η N es i).toNat

theorem sr2vpw_F_le (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (N : ℕ) (es : List ℕ) {i : ℕ} (hi : i < sr2lvkprpNp L.nb) :
    (sr2lvkprpF S L W η N es i).toNat ≤ sr2vpwVp S L W η N es :=
  single_le_sum (f := fun i => (sr2lvkprpF S L W η N es i).toNat) (fun _ _ => Nat.zero_le _)
    (mem_range.2 hi)

/-! ## 2. The word sum -/

/-- The weight bound (no addresses). -/
noncomputable def sr2vpwMw (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (N : ℕ) (es : List ℕ) (numR numJ w : ℕ) : ℕ :=
  sr2vpeHh S L N es + 2 ^ sr2vpeEw L W η N es * (numR + 1) * (sr2vpeLp S L N es + 1) +
    numR * numJ * 2 ^ w

/-- The per-alternative word terms. -/
noncomputable def sr2vpwAl (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) (α : ℕ) : ℕ :=
  sr2vpeKG L W α + (sr2vpeKG L W α + 1) ^ (sr2lvkpT L W η N es *
      ((sr2vpeGs L W).map (sr2lvkpKk L W η N es)).sum) +
    sr2lvkdpxWY (sr2vpeKf L α) (sr2vpeWm L W N es) +
    sr2lvkdpxWB L.nb (sr2lvkpGd L W N es).nc (sr2lvkpGd L W N es).Bt (sr2vpeKf L α)

/-- The value of the fraction sum at the largest prefix. -/
noncomputable def sr2vpwVW (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (N : ℕ) (es : List ℕ) (numR numJ w : ℕ) : ℕ :=
  sr2vpeValW 1 (L.na 0 + 1) (L.na 0) (sr2vpeAW (sr2lvkpGd L W N es).nK (sr2lvkpBt L W η N es)
    (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es) (sr2vpwMw S L W η N es numR numJ w)
    (sr2vpwMf L W η N es))

/-- **The word sum** (every value besides the addresses). -/
noncomputable def sr2vpwQv (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (N : ℕ) (es : List ℕ) (numR numJ w nP : ℕ) : ℕ :=
  sr2vpwMw S L W η N es numR numJ w + numR * numJ + numJ + numR + nP +
    2 * 2 ^ (sr2lvkpGd L W N es).nK + sr2vpeEw L W η N es + 2 +
    (2 ^ (sr2lvkpGd L W N es).nK * (nP + 1) + 2 * nP + 2 ^ (sr2lvkpGd L W N es).nK + 4) +
    (2 ^ sr2vpeEw L W η N es + sr2vpeEw L W η N es + 1) + sr2vpeBv (sr2lvkpGd L W N es).nK +
    ∑ α ∈ range (L.na 0), sr2vpwAl L W η N es α +
    (2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es + sr2lvkpBt L W η N es) + 16 +
    sr2vpwVW S L W η N es numR numJ w + sr2vpwVp S L W η N es

theorem sr2vpw_Al_le (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) {α : ℕ} (hα : α < L.na 0) :
    sr2vpwAl L W η N es α ≤ ∑ α ∈ range (L.na 0), sr2vpwAl L W η N es α :=
  single_le_sum (f := fun α => sr2vpwAl L W η N es α) (fun _ _ => Nat.zero_le _) (mem_range.2 hα)

theorem sr2vpw_ValW_mono (D cap na : ℕ) {V V' : ℕ} (h : V ≤ V') :
    sr2vpeValW D cap na V ≤ sr2vpeValW D cap na V' := by
  unfold sr2vpeValW
  have := Nat.pow_le_pow_left h na
  gcongr

theorem sr2vpw_Mw_pos (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (N : ℕ) (es : List ℕ) (numR numJ w : ℕ) : 1 ≤ sr2vpwMw S L W η N es numR numJ w := by
  unfold sr2vpwMw sr2vpeHh sr2lvkdPw
  have := Nat.one_le_two_pow (n := ⌈((S.st (sr2lvkdXs N es)).R + (S.st (sr2lvkdXs N es)).B -
    L.k (sr2lvkdXs N es)) * ((Nat.log2 N : ℚ) + 1)⌉₊)
  omega


set_option maxHeartbeats 1000000 in
/-- The parts of the word sum. -/
theorem sr2vpw_Qv_parts (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (N : ℕ) (es : List ℕ) (numR numJ w nP : ℕ) :
    sr2vpwMw S L W η N es numR numJ w + numR * numJ + numJ + numR + nP +
      2 * 2 ^ (sr2lvkpGd L W N es).nK + sr2vpeEw L W η N es + 2 ≤ sr2vpwQv S L W η N es numR numJ w nP ∧
    2 ^ (sr2lvkpGd L W N es).nK * (nP + 1) + 2 * nP + 2 ^ (sr2lvkpGd L W N es).nK + 4 ≤ sr2vpwQv S L W η N es numR numJ w nP ∧
    2 ^ sr2vpeEw L W η N es + sr2vpeEw L W η N es + 1 ≤ sr2vpwQv S L W η N es numR numJ w nP ∧
    sr2vpeBv (sr2lvkpGd L W N es).nK ≤ sr2vpwQv S L W η N es numR numJ w nP ∧
    ∑ α ∈ range (L.na 0), sr2vpwAl L W η N es α ≤ sr2vpwQv S L W η N es numR numJ w nP ∧
    2 ^ (sr2lvkpGd L W N es).nK * sr2lvkpBt L W η N es + sr2lvkpBt L W η N es ≤ sr2vpwQv S L W η N es numR numJ w nP ∧
    16 ≤ sr2vpwQv S L W η N es numR numJ w nP ∧ sr2vpwVW S L W η N es numR numJ w ≤ sr2vpwQv S L W η N es numR numJ w nP ∧ sr2vpwVp S L W η N es ≤ sr2vpwQv S L W η N es numR numJ w nP := by
  unfold sr2vpwQv
  generalize 2 ^ (sr2lvkpGd L W N es).nK = a
  generalize 2 ^ sr2vpeEw L W η N es = b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ## 3. The arguments -/

/-- The first 17 arguments. -/
def sr2vpwA17 {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (N nP POOL SLOTS len FR BASE : ℕ) : List ℤ :=
  sr2lcArgs csr N nP POOL SLOTS ++ [(len : ℤ), (FR : ℤ), (BASE : ℤ)]

theorem sr2vpw_A17_len {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (N nP POOL SLOTS len FR BASE : ℕ) :
    (sr2vpwA17 csr N nP POOL SLOTS len FR BASE).length = 17 := by
  simp [sr2vpwA17, sr2lkrw_args_len]

theorem sr2vpw_args_eq {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (N nP POOL SLOTS len FR BASE PB : ℕ) (es : List ℕ) :
    sr2lcArgs csr N nP POOL SLOTS ++ [(len : ℤ), (FR : ℤ), (BASE : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [((PB : ℕ) : ℤ)] =
      sr2vpwA17 csr N nP POOL SLOTS len FR BASE ++
        (es.map (fun e : ℕ => (e : ℤ)) ++ [((PB : ℕ) : ℤ)]) := by
  simp [sr2vpwA17, List.append_assoc]

theorem sr2vpw_args_len {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (N nP POOL SLOTS len FR BASE PB : ℕ) (es : List ℕ) :
    (sr2lcArgs csr N nP POOL SLOTS ++ [(len : ℤ), (FR : ℤ), (BASE : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [((PB : ℕ) : ℤ)]).length = 18 + es.length := by
  rw [sr2vpw_args_eq]; simp [sr2vpw_A17_len]; omega

theorem sr2vpw_args_nn {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (N nP POOL SLOTS len FR BASE PB : ℕ) (es : List ℕ) :
    ∀ a ∈ sr2lcArgs csr N nP POOL SLOTS ++ [(len : ℤ), (FR : ℤ), (BASE : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [((PB : ℕ) : ℤ)], 0 ≤ a := by
  simp [sr2lcArgs, sr2stCsrArgs]
  rintro a (⟨e, -, rfl⟩ | rfl) <;> positivity

/-- The entries `k < 17` of the arguments. -/
theorem sr2vpw_args_lo {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (N nP POOL SLOTS len FR BASE PB : ℕ) (es : List ℕ) {k : ℕ}
    (hk : k < 17) :
    (sr2lcArgs csr N nP POOL SLOTS ++ [(len : ℤ), (FR : ℤ), (BASE : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [((PB : ℕ) : ℤ)]).getD k 0 =
      (sr2vpwA17 csr N nP POOL SLOTS len FR BASE).getD k 0 := by
  rw [sr2vpw_args_eq]
  exact List.getD_append _ _ _ _ (by rw [sr2vpw_A17_len]; exact hk)

theorem sr2vpw_args_pb {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (N nP POOL SLOTS len FR BASE PB : ℕ) (es : List ℕ) :
    (sr2lcArgs csr N nP POOL SLOTS ++ [(len : ℤ), (FR : ℤ), (BASE : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [((PB : ℕ) : ℤ)]).getD (17 + es.length) 0 = (PB : ℤ) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by
    simp [sr2lkrw_args_len]; omega)]
  simp [sr2lkrw_args_len, show 17 + es.length - (14 + (es.length + 1 + 1 + 1)) = 0 by omega]

theorem sr2vpw_map_getD (l : List ℤ) (k : ℕ) :
    (l.map Int.toNat).getD k 0 = (l.getD k 0).toNat := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[k]? <;> simp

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
# Projected visible kind RAM, pe need: the exponents (`ModSr2LayVisKindProjRamPeNdA`)

Prefix `sr2vpn`. On the domain (`0 ≤ η`, the setup invariant, `F ≤ 3`), with
`n = log₂ N + 1` and the constant `M = sr2vpnM L W η`, every word quantity of the projected pe
that is not an instance size is at most `2^{M n}` (`sr2vpn_pow`): `2^nK`, `2^{2 Bt}`, `2^Ew`,
`Hh`, `Lp`, `Mf`, every alternative term `sr2vpwAl α`; and `nK, Bt, Ew ≤ M n`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-- `KG` summed over the alternatives. -/
noncomputable def sr2vpnKG (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℕ :=
  ∑ α ∈ range (L.na 0), sr2vpeKG L W α

/-- The slope of every exponent. -/
noncomputable def sr2vpnM (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) : ℕ :=
  let a := sr2lvkpefA L W η
  let C := sr2lvkpefCc L W
  let K := sr2vpwKf L
  12 + 4 * (a * (1 + C)) + (2 * a + K * a + 2 * (a * C) + sr2vpwEc L W * sr2lvkdB L W * L.nb * a) +
    (sr2vpnKG L W + 1) * (a * (L.nb * sr2lvkdB L W)) + sr2vpnKG L W + (K + 4) * (2 * a + 2) +
    (L.nb + 3 + a + (K + 4) * (a + 2)) + 4

section Exp

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
  (hF : Sr2StepFBound S) (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) {N : ℕ}
  {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))

theorem sr2vpn_part_le {a c i : ℕ} (h : i < c) : sr2lvkdPart a c i ≤ a := by
  unfold sr2lvkdPart
  refine (Nat.sub_le _ _).trans (Nat.div_le_of_le_mul ?_)
  exact Nat.mul_le_mul_right _ h

theorem sr2vpn_Wm_le (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (N : ℕ) (es : List ℕ) :
    sr2vpeWm L W N es ≤ (sr2lvkpGd L W N es).Bt := by
  unfold sr2vpeWm
  refine Finset.sup_le fun j hj => Finset.sup_le fun c hc => ?_
  have hj' := mem_range.1 hj
  have hc' := mem_range.1 hc
  have hF : (sr2lvkpGd L W N es).wF ⟨j, hj'⟩ ≤ (sr2lvkpGd L W N es).NF :=
    single_le_sum (f := fun j => (sr2lvkpGd L W N es).wF j) (fun _ _ => Nat.zero_le _) (mem_univ _)
  have hO : (sr2lvkpGd L W N es).wO ⟨j, hj'⟩ ≤ (sr2lvkpGd L W N es).NO :=
    single_le_sum (f := fun j => (sr2lvkpGd L W N es).wO j) (fun _ _ => Nat.zero_le _) (mem_univ _)
  have hB : (sr2lvkpGd L W N es).Bt = (sr2lvkpGd L W N es).NF + (sr2lvkpGd L W N es).NO := rfl
  have eF : (sr2lvkpGd L W N es).wF ⟨j, hj'⟩ = (sr2lvkpGd L W N es).mF ⟨j, hj'⟩ + (sr2lvkpGd L W N es).fF ⟨j, hj'⟩ := rfl
  have eO : (sr2lvkpGd L W N es).wO ⟨j, hj'⟩ = (sr2lvkpGd L W N es).mO ⟨j, hj'⟩ + (sr2lvkpGd L W N es).fO ⟨j, hj'⟩ := rfl
  refine max_le ?_ ?_
  · unfold sr2lvkdpxCwF
    simp only [sr2lvkdpxFG, hj', dite_true]
    have := sr2vpn_part_le (a := (sr2lvkpGd L W N es).mF ⟨j, hj'⟩) hc'
    have := sr2vpn_part_le (a := (sr2lvkpGd L W N es).fF ⟨j, hj'⟩) hc'
    omega
  · unfold sr2lvkdpxCwO
    simp only [sr2lvkdpxFG, hj', dite_true]
    have := sr2vpn_part_le (a := (sr2lvkpGd L W N es).mO ⟨j, hj'⟩) hc'
    have := sr2vpn_part_le (a := (sr2lvkpGd L W N es).fO ⟨j, hj'⟩) hc'
    omega

theorem sr2vpn_kk_sum (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ)
    (es : List ℕ) :
    ((sr2vpeGs L W).map (sr2lvkpKk L W η N es)).sum ≤ L.nb * sr2lvkdB L W := by
  have h1 : ∀ x ∈ (sr2vpeGs L W).map (sr2lvkpKk L W η N es), x ≤ sr2lvkdB L W := by
    intro x hx
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
    exact sr2lvkprw_kk_le L W η N es g
  have h2 := List.sum_le_card_nsmul _ _ h1
  have h3 : ((sr2vpeGs L W).map (sr2lvkpKk L W η N es)).length ≤ L.nb := by
    rw [List.length_map]; unfold sr2vpeGs
    exact (List.length_filter_le _ _).trans (by simp)
  rw [smul_eq_mul] at h2
  exact h2.trans (Nat.mul_le_mul_right _ h3)

theorem sr2vpn_KG_le (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) {α : ℕ} (hα : α < L.na 0) :
    sr2vpeKG L W α ≤ sr2vpnKG L W :=
  single_le_sum (f := fun α => sr2vpeKG L W α) (fun _ _ => Nat.zero_le _) (mem_range.2 hα)

theorem sr2vpn_self_le_pow (x : ℕ) : x ≤ 2 ^ x := (Nat.lt_two_pow_self).le

include hL hη hdom in
set_option maxHeartbeats 4000000 in
/-- **The linear counts.** -/
theorem sr2vpn_lin :
    let n := Nat.log2 N + 1
    let a := sr2lvkpefA L W η
    let C := sr2lvkpefCc L W
    (sr2lvkpGd L W N es).nK ≤ a * n ∧ (sr2lvkpGd L W N es).Bt ≤ a * n ∧
    (sr2lvkpGd L W N es).nc ≤ a * n ∧ sr2lvkpT L W η N es ≤ a * n ∧
    sr2lvkpBt L W η N es ≤ a * (1 + C) * n ∧
    sr2vpeEw L W η N es ≤ (2 * a + a * C) * n ∧
    sr2vpwQ L W η N es ≤ a * C * n := by
  intro n a C
  obtain ⟨hK, hNF, -, -, hB, hc, ht, -⟩ := sr2lvkpef_lin2 hL W hη hdom
  replace hK : (sr2lvkpGd L W N es).nK ≤ a * n := hK
  replace hNF : (sr2lvkpGd L W N es).NF ≤ a * n := hNF
  replace hB : (sr2lvkpGd L W N es).Bt ≤ a * n := hB
  replace hc : (sr2lvkpGd L W N es).nc ≤ a * n := hc
  replace ht : sr2lvkpT L W η N es ≤ a * n := ht
  set G := sr2lvkpGd L W N es
  set t := sr2lvkpT L W η N es
  have hRa : sr2lvkpRepW L W η N es (sr2lvkpAc L W) ≤ C :=
    sr2lvkpef_repW L W η N es (x := 3) (by norm_num)
  have hR0 : sr2lvkpRepW L W η N es (fun g => (sr2lvkpLAB L W g).1 + (sr2lvkpLAB L W g).2.1) ≤ C :=
    sr2lvkpef_repW L W η N es (x := 0) (by norm_num)
  have hQ : sr2vpwQ L W η N es ≤ a * C * n := by
    unfold sr2vpwQ
    calc t * sr2lvkpRepW L W η N es (sr2lvkpAc L W) ≤ (a * n) * C := Nat.mul_le_mul ht hRa
      _ = a * C * n := by ring
  have hBt : sr2lvkpBt L W η N es ≤ a * (1 + C) * n := by
    have e : sr2lvkpBt L W η N es = G.Bt + sr2vpwQ L W η N es := rfl
    rw [e]
    calc G.Bt + sr2vpwQ L W η N es ≤ a * n + a * C * n := Nat.add_le_add hB hQ
      _ = a * (1 + C) * n := by ring
  have hNO : G.NO ≤ G.Bt := by
    have : G.Bt = G.NF + G.NO := rfl
    omega
  have hEw : sr2vpeEw L W η N es ≤ (2 * a + a * C) * n := by
    have e : sr2vpeEw L W η N es = (G.NF - G.FF) + ((G.NO + t * sr2lvkpRepW L W η N es
        (fun g => (sr2lvkpLAB L W g).1 + (sr2lvkpLAB L W g).2.1)) -
        (G.FO + t * sr2lvkpRepW L W η N es (sr2lvkpFc L W))) := rfl
    have h2 := Nat.mul_le_mul ht hR0
    have e2 : (2 * a + a * C) * n = a * n + a * n + a * n * C := by ring
    rw [e, e2]
    omega
  exact ⟨hK, hB, hc, ht, hBt, hEw, hQ⟩

end Exp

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
# Projected visible kind RAM, pe need: the `2^{M n}` bounds (`ModSr2LayVisKindProjRamPeNdB`)

Prefix `sr2vpn`. With `n = log₂ N + 1` and `Y = 2^{M n}` (`M = sr2vpnM L W η`), on the domain:
`Hh, Lp ≤ 2^{3n}` (`sr2vpn_HL`: `R + B ≤ 3`, `k > 0`), and `sr2vpn_Y`: `nK, Bt, Ew ≤ M n`,
`2^nK, 2^{2Bt}, 2^Ew, Hh, Lp, Mf ≤ Y`, every `sr2vpwAl α ≤ 4 Y` (`α < na`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

theorem sr2vpn_Pw_le (N : ℕ) {r : ℚ} {c : ℕ} (h : r ≤ c) :
    sr2lvkdPw N r ≤ 2 ^ (c * (Nat.log2 N + 1)) := by
  unfold sr2lvkdPw
  refine Nat.pow_le_pow_right (by norm_num) (Nat.ceil_le.2 ?_)
  push_cast
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem sr2vpn_HL {S : Sr2NodeSpec} {L : Sr2LaySpec} (hset : Sr2StepSetup S L)
    (hF : Sr2StepFBound S) {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es)) :
    sr2vpeHh S L N es ≤ 2 ^ (3 * (Nat.log2 N + 1)) ∧
      sr2vpeLp S L N es ≤ 2 ^ (3 * (Nat.log2 N + 1)) := by
  obtain ⟨parent, t, ht, hinv⟩ := hset _ hdom
  have hF3 := hF _ hdom
  unfold sr2fsF at hF3
  have := hinv.A_gt; have := hinv.B_gt; have := hinv.RG; have := hinv.G_lt; have := hinv.w_lt
  have := hinv.k_pos; have := hinv.X_nonneg; have := hinv.X_le
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  refine ⟨sr2vpn_Pw_le N ?_, sr2vpn_Pw_le N ?_⟩ <;> push_cast <;> linarith

section Y

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
  (hF : Sr2StepFBound S) (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) {N : ℕ}
  {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))

theorem sr2vpn_pow_mono {x y : ℕ} (h : x ≤ y) : 2 ^ x ≤ 2 ^ y :=
  Nat.pow_le_pow_right (by norm_num) h

include hL hset hF hη hdom in
set_option maxHeartbeats 8000000 in
/-- **The `2^{M n}` bounds.** -/
theorem sr2vpn_Y :
    let n := Nat.log2 N + 1
    let Y := 2 ^ (sr2vpnM L W η * n)
    (sr2lvkpGd L W N es).nK ≤ sr2vpnM L W η * n ∧ sr2lvkpBt L W η N es ≤ sr2vpnM L W η * n ∧
    sr2vpeEw L W η N es ≤ sr2vpnM L W η * n ∧
    2 ^ (sr2lvkpGd L W N es).nK ≤ Y ∧ 2 ^ (2 * sr2lvkpBt L W η N es) ≤ Y ∧
    2 ^ sr2vpeEw L W η N es ≤ Y ∧ sr2vpeHh S L N es ≤ Y ∧ sr2vpeLp S L N es ≤ Y ∧
    sr2vpwMf L W η N es ≤ Y ∧ ∀ α < L.na 0, sr2vpwAl L W η N es α ≤ 4 * Y := by
  intro n Y
  obtain ⟨hK, hB, hc, ht, hBt, hEw, hQ⟩ := sr2vpn_lin hL W hη hdom (N := N) (es := es)
  obtain ⟨hH, hLp⟩ := sr2vpn_HL hset hF hdom (L := L)
  set a := sr2lvkpefA L W η with ha
  set C := sr2lvkpefCc L W with hC
  set K := sr2vpwKf L with hKd
  set M := sr2vpnM L W η with hM
  set G := sr2lvkpGd L W N es with hG
  set t := sr2lvkpT L W η N es with htd
  set KG := sr2vpnKG L W with hKG
  set B := sr2lvkdB L W with hBd
  set E := sr2vpwEc L W with hE
  have eM : M = 12 + 4 * (a * (1 + C)) + (2 * a + K * a + 2 * (a * C) + E * B * L.nb * a) +
      (KG + 1) * (a * (L.nb * B)) + KG + (K + 4) * (2 * a + 2) +
      (L.nb + 3 + a + (K + 4) * (a + 2)) + 4 := rfl
  replace hK : G.nK ≤ a * n := hK
  replace hB : G.Bt ≤ a * n := hB
  replace ht : t ≤ a * n := ht
  replace hBt : sr2lvkpBt L W η N es ≤ a * (1 + C) * n := hBt
  replace hEw : sr2vpeEw L W η N es ≤ (2 * a + a * C) * n := hEw
  replace hQ : sr2vpwQ L W η N es ≤ a * C * n := hQ
  replace hc : G.nc ≤ a * n := hc
  replace hH : sr2vpeHh S L N es ≤ 2 ^ (3 * n) := hH
  replace hLp : sr2vpeLp S L N es ≤ 2 ^ (3 * n) := hLp
  have hn : 1 ≤ n := by omega
  -- coefficient comparisons
  have le_M : ∀ c : ℕ, c ≤ M → c * n ≤ M * n := fun c h => Nat.mul_le_mul_right _ h
  have h1 : a * (1 + C) * n ≤ M * n := le_M _ (by rw [eM]; omega)
  have hK' : G.nK ≤ M * n := hK.trans ((Nat.mul_le_mul_right _ (show a ≤ a * (1 + C) from
    Nat.le_mul_of_pos_right _ (by omega))).trans h1)
  have hBt' : sr2lvkpBt L W η N es ≤ M * n := hBt.trans h1
  have hEw' : sr2vpeEw L W η N es ≤ M * n := hEw.trans (le_M _ (by rw [eM]; omega))
  have h2Bt : 2 * sr2lvkpBt L W η N es ≤ M * n := by
    have : 2 * (a * (1 + C) * n) ≤ M * n := by
      rw [← mul_assoc]; exact le_M _ (by rw [eM]; omega)
    omega
  have hH' : sr2vpeHh S L N es ≤ Y := hH.trans (sr2vpn_pow_mono (le_M 3 (by rw [eM]; omega)))
  have hLp' : sr2vpeLp S L N es ≤ Y := hLp.trans (sr2vpn_pow_mono (le_M 3 (by rw [eM]; omega)))
  -- Mf
  have hMf : sr2vpwMf L W η N es ≤ Y := by
    have eMf : sr2vpwMf L W η N es = 2 ^ G.Bt * 2 ^ G.Bt * 2 ^ (K * G.Bt) *
        (2 ^ sr2vpwQ L W η N es * 2 ^ sr2vpwQ L W η N es * 2 ^ (E * B * L.nb * t)) := rfl
    rw [eMf, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    refine sr2vpn_pow_mono (show _ ≤ M * n from ?_)
    have e1 : K * G.Bt ≤ K * (a * n) := Nat.mul_le_mul_left _ hB
    have e2 : E * B * L.nb * t ≤ E * B * L.nb * (a * n) := Nat.mul_le_mul_left _ ht
    have e3 : (2 * a + K * a + 2 * (a * C) + E * B * L.nb * a) * n ≤ M * n :=
      le_M _ (by rw [eM]; omega)
    have e4 : (2 * a + K * a + 2 * (a * C) + E * B * L.nb * a) * n =
        a * n + a * n + K * (a * n) + (a * C * n + a * C * n) + E * B * L.nb * (a * n) := by ring
    omega
  -- the alternative terms
  have hAl : ∀ α < L.na 0, sr2vpwAl L W η N es α ≤ 4 * Y := by
    intro α hα
    have hKGa := sr2vpn_KG_le L W hα
    have hKf := sr2vpw_Kf_le L hα
    have hWm : sr2vpeWm L W N es ≤ G.Bt := sr2vpn_Wm_le L W N es
    have hks := sr2vpn_kk_sum L W η N es
    have t1 : sr2vpeKG L W α ≤ Y := by
      refine hKGa.trans ((sr2vpn_self_le_pow KG).trans (sr2vpn_pow_mono ?_))
      exact (Nat.le_mul_of_pos_right _ hn).trans (le_M _ (by rw [eM]; omega))
    have t2 : (sr2vpeKG L W α + 1) ^ (t * ((sr2vpeGs L W).map (sr2lvkpKk L W η N es)).sum) ≤ Y := by
      calc _ ≤ (2 ^ (KG + 1)) ^ (t * ((sr2vpeGs L W).map (sr2lvkpKk L W η N es)).sum) :=
            Nat.pow_le_pow_left ((Nat.add_le_add_right hKGa 1).trans (sr2vpn_self_le_pow _)) _
        _ = 2 ^ ((KG + 1) * (t * ((sr2vpeGs L W).map (sr2lvkpKk L W η N es)).sum)) := by
            rw [← pow_mul]
        _ ≤ Y := by
            refine sr2vpn_pow_mono (show _ ≤ M * n from ?_)
            have e1 : t * ((sr2vpeGs L W).map (sr2lvkpKk L W η N es)).sum ≤ (a * n) * (L.nb * B) :=
              Nat.mul_le_mul ht hks
            have e2 := Nat.mul_le_mul_left (KG + 1) e1
            have e3 : (KG + 1) * (a * (L.nb * B)) * n ≤ M * n := le_M _ (by rw [eM]; omega)
            have e4 : (KG + 1) * (a * n * (L.nb * B)) = (KG + 1) * (a * (L.nb * B)) * n := by ring
            omega
    have t3 : sr2lvkdpxWY (sr2vpeKf L α) (sr2vpeWm L W N es) ≤ Y := by
      unfold sr2lvkdpxWY
      refine sr2vpn_pow_mono (show _ ≤ M * n from ?_)
      have e1 : (sr2vpeKf L α + 4) * (2 * sr2vpeWm L W N es + 2) ≤ (K + 4) * (2 * (a * n) + 2) :=
        Nat.mul_le_mul (by omega) (by omega)
      have e2 : (K + 4) * (2 * (a * n) + 2) ≤ (K + 4) * (2 * a + 2) * n := by
        have : 2 * (a * n) + 2 ≤ (2 * a + 2) * n := by nlinarith
        calc (K + 4) * (2 * (a * n) + 2) ≤ (K + 4) * ((2 * a + 2) * n) :=
              Nat.mul_le_mul_left _ this
          _ = (K + 4) * (2 * a + 2) * n := by ring
      have e3 : (K + 4) * (2 * a + 2) * n ≤ M * n := le_M _ (by rw [eM]; omega)
      omega
    have t4 : sr2lvkdpxWB L.nb G.nc G.Bt (sr2vpeKf L α) ≤ Y := by
      unfold sr2lvkdpxWB
      have e0 : L.nb + G.nc + 3 ≤ 2 ^ (L.nb + G.nc + 3) := sr2vpn_self_le_pow _
      calc (L.nb + G.nc + 3) * 2 ^ ((sr2vpeKf L α + 4) * (G.Bt + 2)) ≤
            2 ^ (L.nb + G.nc + 3) * 2 ^ ((sr2vpeKf L α + 4) * (G.Bt + 2)) :=
            Nat.mul_le_mul_right _ e0
        _ = 2 ^ (L.nb + G.nc + 3 + (sr2vpeKf L α + 4) * (G.Bt + 2)) := by rw [← pow_add]
        _ ≤ Y := by
            refine sr2vpn_pow_mono (show _ ≤ M * n from ?_)
            have e1 : (sr2vpeKf L α + 4) * (G.Bt + 2) ≤ (K + 4) * (a * n + 2) :=
              Nat.mul_le_mul (by omega) (by omega)
            have e2 : L.nb + G.nc + 3 + (K + 4) * (a * n + 2) ≤
                (L.nb + 3 + a + (K + 4) * (a + 2)) * n := by
              have : (K + 4) * (a * n + 2) ≤ (K + 4) * ((a + 2) * n) :=
                Nat.mul_le_mul_left _ (by nlinarith)
              have e5 : (L.nb + 3 + a + (K + 4) * (a + 2)) * n =
                  L.nb * n + 3 * n + a * n + (K + 4) * ((a + 2) * n) := by ring
              have : L.nb ≤ L.nb * n := Nat.le_mul_of_pos_right _ hn
              omega
            have e3 : (L.nb + 3 + a + (K + 4) * (a + 2)) * n ≤ M * n := le_M _ (by rw [eM]; omega)
            omega
    have eAl : sr2vpwAl L W η N es α = sr2vpeKG L W α +
        (sr2vpeKG L W α + 1) ^ (t * ((sr2vpeGs L W).map (sr2lvkpKk L W η N es)).sum) +
        sr2lvkdpxWY (sr2vpeKf L α) (sr2vpeWm L W N es) +
        sr2lvkdpxWB L.nb G.nc G.Bt (sr2vpeKf L α) := rfl
    rw [eAl]
    omega
  exact ⟨hK', hBt', hEw', sr2vpn_pow_mono hK', sr2vpn_pow_mono h2Bt, sr2vpn_pow_mono hEw',
    hH', hLp', hMf, hAl⟩

end Y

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
# Projected visible kind RAM, pe need: the param block values (`ModSr2LayVisKindProjRamPeNdP`)

Prefix `sr2vpn`. Every entry of the param block `sr2lvkpRamPar` is at most the param machine
word `sr2lvkproVeng L W η N` (on the domain, `0 ≤ η`): it is the final block `c.fin A` of the
param machine (`sr2lvkpro_par`, `sr2lvkprw_run`), and every entry of `c.fin A` is at most
`sr2lvkproVm c V` (`sr2vpn_fin_le`). Hence `sr2vpwVp ≤ np · Veng` (`sr2vpn_Vp_le`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

theorem sr2vpn_getD_le {l : List ℤ} {M : ℕ} (h : ∀ y ∈ l, y ≤ (M : ℤ)) (i : ℕ) :
    l.getD i 0 ≤ (M : ℤ) := by
  rw [List.getD_eq_getElem?_getD]
  rcases hx : l[i]? with _ | x
  · simp
  · simpa using h x (List.mem_of_getElem? hx)

theorem sr2vpn_tab_le (l : List ℕ) (i : ℕ) : l.getD i 0 ≤ l.sum := by
  rw [List.getD_eq_getElem?_getD]
  rcases hx : l[i]? with _ | x
  · simp
  · simpa using List.le_sum_of_mem (List.mem_of_getElem? hx)

theorem sr2vpn_si_le (cap a b d : ℕ) : sr2lvkprvSi cap a b d ≤ (cap + 1) ^ 3 := by
  unfold sr2lvkprvSi
  have h1 := min_le_right a cap
  have h2 := min_le_right b cap
  have h3 := min_le_right d cap
  have e1 : min a cap * (cap + 1) + min b cap ≤ cap * (cap + 1) + cap :=
    Nat.add_le_add (Nat.mul_le_mul_right _ h1) h2
  have e2 := Nat.mul_le_mul_right (cap + 1) e1
  have e3 : (cap * (cap + 1) + cap) * (cap + 1) + cap + 1 = (cap + 1) ^ 3 := by ring
  omega

section Fin

variable {c : Sr2lvkprvC} {A : ℕ → ℕ} {V : ℕ} (h : Sr2lvkproBd c A V)
include h

set_option maxHeartbeats 4000000 in
/-- **Every entry of the final block** is at most the machine word. -/
theorem sr2vpn_fin_le (x : ℕ) : c.fin A x ≤ (sr2lvkproVm c V : ℤ) := by
  have s := sr2lvkpro_sums h le_rfl
  have ht := sr2lvkpro_t h
  have hw4 := sr2lvkpro_w4 h
  have w4 := sr2lvkprv_w4_le c A
  have pn : ∀ y < 4, ∀ j ≤ c.nb, c.pre A y j ≤ (c.nb * V) * (sr2lvkproCx c + 1) :=
    fun y hy j hj => sr2lvkpro_pre h y hy hj
  have hbt : c.bt A ≤ 4 * (c.nb * V) + (c.nb * V) * ((c.nb * V) * (sr2lvkproCx c + 1)) := by
    unfold Sr2lvkprvC.bt
    have := Nat.mul_le_mul ht (pn 3 (by omega) c.nb le_rfl)
    omega
  have q16 : 2 ^ A 16 ≤ 2 ^ V := Nat.pow_le_pow_right (by omega) h.2.2.1
  have q17 : 2 ^ A 17 ≤ 2 ^ V := Nat.pow_le_pow_right (by omega) h.2.2.2.1
  have hsi := sr2vpn_si_le c.cap (A 23) (A 24) (A 25)
  have htab := sr2vpn_tab_le c.tab (c.key A c.nb)
  have hdv : A 14 / (Nat.log2 (A 14) + 1) ≤ A 14 := Nat.div_le_self _ _
  have h3 := h.1; have h14 := h.2.1
  have hVm : ∀ y : ℕ, y ≤ 4 * (c.nb * V) + (c.nb * V) * ((c.nb * V) * (sr2lvkproCx c + 1)) +
      3 * 2 ^ V + c.tab.sum + (c.cap + 1) ^ 3 + 16 * (c.nb * V) +
      4 * ((c.nb * V) * (sr2lvkproCx c + 1)) + 8 * V + 8 →
      y ≤ sr2lvkproVm c V := fun y hy => by
    have e : 4 * (c.nb * V) + (c.nb * V) * ((c.nb * V) * (sr2lvkproCx c + 1)) ≤
        2 ^ V * (4 * (c.nb * V) + (c.nb * V) * ((c.nb * V) * (sr2lvkproCx c + 1))) :=
      Nat.le_mul_of_pos_left _ (Nat.two_pow_pos V)
    unfold sr2lvkproVm sr2lvkproQ
    generalize 2 ^ V * (4 * (c.nb * V) + (c.nb * V) * ((c.nb * V) * (sr2lvkproCx c + 1))) = z1 at *
    generalize 2 ^ V = z2 at *
    generalize (c.nb * V) * ((c.nb * V) * (sr2lvkproCx c + 1)) = z3 at *
    omega
  have hVm' : ∀ y : ℕ, y ≤ c.w4 A → (y : ℤ) ≤ (sr2lvkproVm c V : ℤ) := fun y hy => by
    exact_mod_cast hy.trans hw4
  have hVc : ∀ y : ℕ, y ≤ 4 * (c.nb * V) + (c.nb * V) * ((c.nb * V) * (sr2lvkproCx c + 1)) +
      3 * 2 ^ V + c.tab.sum + (c.cap + 1) ^ 3 + 16 * (c.nb * V) +
      4 * ((c.nb * V) * (sr2lvkproCx c + 1)) + 8 * V + 8 →
      (y : ℤ) ≤ (sr2lvkproVm c V : ℤ) := fun y hy => by exact_mod_cast hVm y hy
  unfold Sr2lvkprvC.fin
  split_ifs with hx
  · refine sr2vpn_getD_le ?_ x
    unfold Sr2lvkprvC.hdr
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact hVm' _ w4.2.2.2.2.2.1
    · exact hVc 2 (by omega)
    · exact hVc _ (by omega)
    · exact hVc _ (by omega)
    · exact hVc _ (by omega)
    · exact hVc _ (by omega)
    · exact hVc _ (by omega)
    · exact hVc _ (by omega)
    · exact hVc _ (by omega)
    · exact hVm' _ (by omega)
    · exact hVm' _ (by omega)
    · exact hVc _ (by omega)
    · exact hVc _ (by omega)
    · exact hVc _ (by omega)
    · exact hVc _ (by omega)
    · exact hVc _ (by omega)
    · exact hVc _ (by omega)
    · exact hVc _ (by omega)
    · exact hVc _ (by have := pn 0 (by omega) c.nb le_rfl; omega)
    · exact hVc _ (by have := pn 1 (by omega) c.nb le_rfl; omega)
    · exact hVc _ (by have := pn 2 (by omega) c.nb le_rfl; omega)
    · exact hVc _ (by have := pn 3 (by omega) c.nb le_rfl; omega)
    · exact hVc _ (by omega)
  · refine sr2vpn_getD_le ?_ _
    unfold Sr2lvkprvC.grp
    split_ifs with hi
    · have si := sr2lvkpro_sums h (j := (x - 32) / 16) hi.le
      have hk := sr2lvkpro_kk h hi
      have ha := fun r hr => h.2.2.2.2 _ hi r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro y (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact hVc _ (by have := ha 0 (by omega); omega)
      · exact hVc _ (by have := ha 1 (by omega); omega)
      · exact hVc _ (by have := ha 2 (by omega); omega)
      · exact hVc _ (by have := ha 3 (by omega); omega)
      · exact hVc _ (by omega)
      · exact hVc _ (by omega)
      · exact hVc _ (by have := ha 6 (by omega); omega)
      · exact hVc _ (by omega)
      · exact hVc _ (by have := pn 0 (by omega) _ hi.le; omega)
      · exact hVc _ (by have := pn 1 (by omega) _ hi.le; omega)
      · exact hVc _ (by have := pn 2 (by omega) _ hi.le; omega)
      · exact hVc _ (by have := pn 3 (by omega) _ hi.le; omega)
    · simp

end Fin

/-- **The param block entries** are at most the machine word. -/
theorem sr2vpn_F_le (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) (N : ℕ) (es : List ℕ)
    (hdom : S.dom (es.map (srExchRate N))) {x : ℕ} (hx : x < sr2lvkprpNp L.nb) :
    (sr2lvkprpF S L W η N es x).toNat ≤ sr2lvkproVeng L W η N := by
  obtain ⟨a, b, d⟩ := sr2lvkpro_words S L hL W hη N es _ hdom le_rfl
  have hr := (sr2lvkprw_run L W η N es a b d).2 x hx
  have hp := sr2lvkpro_par S L hL W hη N es hdom
  have e1 : (sr2lvkprqPar L W η N es)[x]'(by rw [sr2lvkprqPar_length]; exact hx) =
      sr2lvkprqRun L W η N es x := by simp [sr2lvkprqPar]
  have e2 : (sr2lvkpRamPar S L W η N es)[x]'(by rw [sr2lvkpRamPar_length]; exact hx) =
      sr2lvkprpF S L W η N es x := by simp [sr2lvkpRamPar]
  have e3 : sr2lvkprpF S L W η N es x = (sr2lvkprwC L W η).fin (sr2lvkprwA L W η N es) x := by
    rw [← e2, ← hr, ← e1]
    simp only [hp]
  have hf := sr2vpn_fin_le (sr2lvkpro_bdI S L hL W hη N es hdom) x
  rw [e3]
  unfold sr2lvkproVeng
  omega

theorem sr2vpn_Vp_le (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) (N : ℕ) (es : List ℕ)
    (hdom : S.dom (es.map (srExchRate N))) :
    sr2vpwVp S L W η N es ≤ sr2lvkprpNp L.nb * sr2lvkproVeng L W η N := by
  unfold sr2vpwVp
  calc _ ≤ ∑ _i ∈ range (sr2lvkprpNp L.nb), sr2lvkproVeng L W η N :=
        sum_le_sum fun i hi => sr2vpn_F_le S L hL W hη N es hdom (mem_range.1 hi)
    _ = _ := by simp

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
# Projected visible kind RAM, pe need: the cell bound (`ModSr2LayVisKindProjRamPeNdC`)

Prefix `sr2vpn`. **`sr2vpn_cells`**: on the domain (`0 ≤ η`), for `nP ≤ numJ + 1`,
`sr2vpwQv … ≤ polyBound (sr2vpnS L W η) (sr2vpnK L W η) [N, numR, numI, numJ, 2^w]`.
With `U = Π (p + 1)`, `Y = 2^{M n} ≤ 2^M U^M` and `Z = 2^M U^{M+3}` (`≥ Y, U³`), every part of
`Qv` is at most a constant times `Z^D`, `D = 7 na + 9 + At`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-- The machine word constant of the param procedure. -/
noncomputable def sr2vpnAv (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) : ℕ :=
  Classical.choose (sr2lvkprn_veng L W η)

theorem sr2vpn_Av (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (N : ℕ) :
    sr2lvkproVeng L W η N ≤ sr2vpnAv L W η * (N + 1) ^ (sr2lvkproAt L W η + 2) :=
  Classical.choose_spec (sr2lvkprn_veng L W η) N

/-- The power of `Z`. -/
noncomputable def sr2vpnD (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) : ℕ :=
  7 * L.na 0 + 9 + sr2lvkproAt L W η

/-- The constant factor. -/
noncomputable def sr2vpnCq (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) : ℕ :=
  200 + 4 * L.na 0 + (L.na 0 + 4) * ((L.na 0 + 1) * 13 ^ L.na 0 + 15) +
    sr2lvkprpNp L.nb * sr2vpnAv L W η

/-- The cell bound exponents. -/
noncomputable def sr2vpnS (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) : ℕ :=
  sr2vpnCq L W η + sr2vpnM L W η * sr2vpnD L W η

noncomputable def sr2vpnK (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) : ℕ :=
  (sr2vpnM L W η + 3) * sr2vpnD L W η

theorem sr2vpn_U_fac (N numR numI numJ w : ℕ) :
    let U := (N + 1) * ((numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1))))
    N + 1 ≤ U ∧ numR + 1 ≤ U ∧ numJ + 1 ≤ U ∧ 2 ^ w + 1 ≤ U := by
  intro U
  have p0 : 1 ≤ 2 ^ w + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have p1 : 1 ≤ (numJ + 1) * (2 ^ w + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have p2 : 1 ≤ (numI + 1) * ((numJ + 1) * (2 ^ w + 1)) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have p3 : 1 ≤ (numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1))) :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  have q1 : numJ + 1 ≤ (numJ + 1) * (2 ^ w + 1) := Nat.le_mul_of_pos_right _ p0
  have q2 : 2 ^ w + 1 ≤ (numJ + 1) * (2 ^ w + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have q3 : (numJ + 1) * (2 ^ w + 1) ≤ (numI + 1) * ((numJ + 1) * (2 ^ w + 1)) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have q4 : (numI + 1) * ((numJ + 1) * (2 ^ w + 1)) ≤ (numR + 1) * ((numI + 1) * ((numJ + 1) *
      (2 ^ w + 1))) := Nat.le_mul_of_pos_left _ (by omega)
  have q5 : numR + 1 ≤ (numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1))) :=
    Nat.le_mul_of_pos_right _ p2
  have q6 : (numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1))) ≤ U :=
    Nat.le_mul_of_pos_left _ (by omega)
  have q7 : N + 1 ≤ U := Nat.le_mul_of_pos_right _ p3
  exact ⟨q7, q5.trans q6, q1.trans (q3.trans (q4.trans q6)), q2.trans (q3.trans (q4.trans q6))⟩


theorem sr2vpn_pow_ge {Z : ℕ} (hZ : 1 ≤ Z) {i j : ℕ} (h : i ≤ j) : Z ^ i ≤ Z ^ j :=
  Nat.pow_le_pow_right hZ h

theorem sr2vpn_Mw_arith {Hh Lp E2 R T Z : ℕ} (hZ : 1 ≤ Z) (hH : Hh ≤ Z) (hL : Lp ≤ Z)
    (hE : E2 ≤ Z) (hR : R + 1 ≤ Z) (hT : T ≤ Z) :
    Hh + E2 * (R + 1) * (Lp + 1) + T ≤ 4 * Z ^ 3 := by
  have e1 : E2 * (R + 1) * (Lp + 1) ≤ Z * Z * (2 * Z) :=
    Nat.mul_le_mul (Nat.mul_le_mul hE hR) (by omega)
  have e2 : Z ≤ Z ^ 3 := by simpa using sr2vpn_pow_ge hZ (show 1 ≤ 3 by norm_num)
  have e3 : Z * Z * (2 * Z) = 2 * Z ^ 3 := by ring
  omega

theorem sr2vpn_AW_arith {nK Bt Mw Mf K2 B2 Z : ℕ} (hZ : 1 ≤ Z) (hK : nK ≤ Z) (hB : Bt ≤ Z)
    (hK2 : K2 ≤ Z) (hB2 : B2 ≤ Z) (hMw : Mw ≤ 4 * Z ^ 3) (hMf : Mf ≤ Z) :
    K2 * K2 * (Mw * B2 * Mf) + Bt * K2 + K2 * Bt + K2 + B2 + 2 * Bt + nK + 2 ≤ 13 * Z ^ 7 := by
  have e1 : K2 * K2 * (Mw * B2 * Mf) ≤ Z * Z * (4 * Z ^ 3 * Z * Z) :=
    Nat.mul_le_mul (Nat.mul_le_mul hK2 hK2) (Nat.mul_le_mul (Nat.mul_le_mul hMw hB2) hMf)
  have e2 : Bt * K2 ≤ Z * Z := Nat.mul_le_mul hB hK2
  have e3 : K2 * Bt ≤ Z * Z := Nat.mul_le_mul hK2 hB
  have e4 : Z * Z * (4 * Z ^ 3 * Z * Z) = 4 * Z ^ 7 := by ring
  have e5 : Z * Z ≤ Z ^ 7 := by
    rw [← pow_two]; exact sr2vpn_pow_ge hZ (by norm_num)
  have e6 : Z ≤ Z ^ 7 := by simpa using sr2vpn_pow_ge hZ (show 1 ≤ 7 by norm_num)
  have e7 : 1 ≤ Z ^ 7 := Nat.one_le_pow _ _ hZ
  omega

theorem sr2vpn_VW_arith {na V Z D : ℕ} (hZ : 1 ≤ Z) (hV : V ≤ 13 * Z ^ 7) (hD : 7 * na + 7 ≤ D) :
    (1 + (na + 1) + 2) * ((na + 1) * V ^ na + V + 2) ≤
      (na + 4) * ((na + 1) * 13 ^ na + 15) * Z ^ D := by
  have e1 : V ^ na ≤ 13 ^ na * Z ^ (7 * na) := by
    calc V ^ na ≤ (13 * Z ^ 7) ^ na := Nat.pow_le_pow_left hV na
      _ = 13 ^ na * Z ^ (7 * na) := by rw [mul_pow, ← pow_mul]
  have e2 : Z ^ (7 * na) ≤ Z ^ D := sr2vpn_pow_ge hZ (by omega)
  have e3 : Z ^ 7 ≤ Z ^ D := sr2vpn_pow_ge hZ (by omega)
  have e4 : 1 ≤ Z ^ D := Nat.one_le_pow _ _ hZ
  have e5 : (na + 1) * V ^ na ≤ (na + 1) * 13 ^ na * Z ^ D := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (e1.trans (Nat.mul_le_mul_left _ e2))
  have e6 : (na + 1) * V ^ na + V + 2 ≤ ((na + 1) * 13 ^ na + 15) * Z ^ D := by
    have : ((na + 1) * 13 ^ na + 15) * Z ^ D = (na + 1) * 13 ^ na * Z ^ D + 15 * Z ^ D := by
      ring
    omega
  calc (1 + (na + 1) + 2) * ((na + 1) * V ^ na + V + 2) ≤
        (na + 4) * (((na + 1) * 13 ^ na + 15) * Z ^ D) :=
        Nat.mul_le_mul (by omega) e6
    _ = _ := by ring

theorem sr2vpn_Qv_arith {Mw R J nP K2 nK Ew E2 Bt Bv As VW Vp Z D c1 c2 na : ℕ} (hZ : 1 ≤ Z)
    (hD : 3 ≤ D) (hMw : Mw ≤ 4 * Z ^ 3) (hR : R + 1 ≤ Z) (hJ : J + 1 ≤ Z) (hP : nP ≤ Z)
    (hK2 : K2 ≤ Z) (hnK : nK ≤ Z) (hEw : Ew ≤ Z) (hE2 : E2 ≤ Z) (hB : Bt ≤ Z)
    (hBv : Bv ≤ 100 * Z) (hAs : As ≤ 4 * na * Z) (hVW : VW ≤ c1 * Z ^ D) (hVp : Vp ≤ c2 * Z ^ D) :
    Mw + R * J + J + R + nP + 2 * K2 + Ew + 2 + (K2 * (nP + 1) + 2 * nP + K2 + 4) +
      (E2 + Ew + 1) + Bv + As + (K2 * Bt + Bt) + 16 + VW + Vp ≤
      (200 + 4 * na + c1 + c2) * Z ^ D := by
  have f1 : R * J ≤ Z * Z := Nat.mul_le_mul (by omega) (by omega)
  have f2 : K2 * (nP + 1) ≤ Z * (2 * Z) := Nat.mul_le_mul hK2 (by omega)
  have f3 : K2 * Bt ≤ Z * Z := Nat.mul_le_mul hK2 hB
  have f4 : Z ^ 3 ≤ Z ^ D := sr2vpn_pow_ge hZ hD
  have z1 : Z ≤ Z ^ D := by simpa using sr2vpn_pow_ge hZ (show 1 ≤ D by omega)
  have z2 : Z * Z ≤ Z ^ D := by rw [← pow_two]; exact sr2vpn_pow_ge hZ (by omega)
  have e1 : Z * (2 * Z) = 2 * (Z * Z) := by ring
  have f6 : 4 * na * Z ≤ 4 * na * Z ^ D := Nat.mul_le_mul_left _ z1
  have e2 : (200 + 4 * na + c1 + c2) * Z ^ D = 200 * Z ^ D + 4 * na * Z ^ D + c1 * Z ^ D +
      c2 * Z ^ D := by ring
  have e3 : 1 ≤ Z ^ D := Nat.one_le_pow _ _ hZ
  rw [e2]
  omega

theorem sr2vpn_Zfacts {N U M : ℕ} (hU1 : 1 ≤ U) (uN : N + 1 ≤ U) :
    2 ^ (M * (Nat.log2 N + 1)) ≤ 2 ^ M * U ^ (M + 3) ∧ U ^ 3 ≤ 2 ^ M * U ^ (M + 3) ∧
      U ≤ 2 ^ M * U ^ (M + 3) ∧ 1 ≤ 2 ^ M * U ^ (M + 3) := by
  have hYU : 2 ^ (M * (Nat.log2 N + 1)) ≤ 2 ^ M * U ^ M := sr2lvkpef_pow_le uN le_rfl
  have hUM : U ^ M ≤ U ^ (M + 3) := Nat.pow_le_pow_right hU1 (by omega)
  have hU3 : U ^ 3 ≤ U ^ (M + 3) := Nat.pow_le_pow_right hU1 (by omega)
  have h2M : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  have hZU3 : U ^ 3 ≤ 2 ^ M * U ^ (M + 3) := hU3.trans (Nat.le_mul_of_pos_left _ h2M)
  have hUU : U ≤ U ^ 3 := by simpa using Nat.pow_le_pow_right hU1 (show 1 ≤ 3 by norm_num)
  have hUZ : U ≤ 2 ^ M * U ^ (M + 3) := hUU.trans hZU3
  exact ⟨hYU.trans (Nat.mul_le_mul_left _ hUM), hZU3, hUZ, hU1.trans hUZ⟩

set_option maxHeartbeats 8000000 in
/-- **The cell bound.** -/
theorem sr2vpn_cells {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (W : Fin L.nb → Sr2VisWord) {η : ℚ}
    (hη : 0 ≤ η) {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))
    {numR numI numJ w nP : ℕ} (hP1 : nP ≤ numJ + 1) :
    sr2vpwQv S L W η N es numR numJ w nP ≤
      polyBound (sr2vpnS L W η) (sr2vpnK L W η) [N, numR, numI, numJ, 2 ^ w] := by
  obtain ⟨hK, hBt, hEw, h2K, h2B, h2E, hH, hLp, hMf, hAl⟩ :=
    sr2vpn_Y hL hset hF W hη hdom (N := N) (es := es)
  obtain ⟨uN, uR, uJ, uW⟩ := sr2vpn_U_fac N numR numI numJ w
  obtain ⟨U, hUd⟩ : ∃ U, U = (N + 1) * ((numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1)))) :=
    ⟨_, rfl⟩
  rw [← hUd] at uN uR uJ uW
  have hU1 : 1 ≤ U := by omega
  obtain ⟨hYZ, hZU3, hUZ, hZ1⟩ := sr2vpn_Zfacts (M := sr2vpnM L W η) hU1 uN
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = 2 ^ sr2vpnM L W η * U ^ (sr2vpnM L W η + 3) := ⟨_, rfl⟩
  rw [← hZd] at hYZ hZU3 hUZ hZ1
  have hYn : sr2vpnM L W η * (Nat.log2 N + 1) ≤ 2 ^ (sr2vpnM L W η * (Nat.log2 N + 1)) :=
    sr2vpn_self_le_pow _
  have hn := hYn.trans hYZ
  have bT : numR * numJ * 2 ^ w ≤ Z := by
    refine le_trans ?_ hZU3
    calc numR * numJ * 2 ^ w ≤ U * U * U :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      _ = U ^ 3 := by ring
  have bMw := sr2vpn_Mw_arith hZ1 (hH.trans hYZ) (hLp.trans hYZ) (h2E.trans hYZ) (uR.trans hUZ) bT
  have bAW := sr2vpn_AW_arith hZ1 (hK.trans hn) (hBt.trans hn) (h2K.trans hYZ) (h2B.trans hYZ)
    bMw (hMf.trans hYZ)
  have hD : sr2vpnD L W η = 7 * L.na 0 + 9 + sr2lvkproAt L W η := rfl
  have bVW := sr2vpn_VW_arith (na := L.na 0) hZ1 bAW (D := sr2vpnD L W η) (by omega)
  have bVp : sr2vpwVp S L W η N es ≤ sr2lvkprpNp L.nb * sr2vpnAv L W η * Z ^ sr2vpnD L W η := by
    have h1 := sr2vpn_Vp_le S L hL W hη N es hdom
    have h2 := sr2vpn_Av L W η N
    have h3 : (N + 1) ^ (sr2lvkproAt L W η + 2) ≤ Z ^ sr2vpnD L W η :=
      (Nat.pow_le_pow_left (uN.trans hUZ) _).trans (sr2vpn_pow_ge hZ1 (by omega))
    calc _ ≤ sr2lvkprpNp L.nb * sr2lvkproVeng L W η N := h1
      _ ≤ sr2lvkprpNp L.nb * (sr2vpnAv L W η * Z ^ sr2vpnD L W η) :=
          Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_left _ h3))
      _ = _ := by ring
  have bAl : ∑ α ∈ range (L.na 0), sr2vpwAl L W η N es α ≤ 4 * L.na 0 * Z := by
    calc _ ≤ ∑ _α ∈ range (L.na 0), 4 * Z :=
          sum_le_sum fun α hα => (hAl α (mem_range.1 hα)).trans (Nat.mul_le_mul_left _ hYZ)
      _ = 4 * L.na 0 * Z := by rw [sum_const, card_range, smul_eq_mul]; ring
  have hQ : sr2vpwQv S L W η N es numR numJ w nP ≤ sr2vpnCq L W η * Z ^ sr2vpnD L W η := by
    unfold sr2vpwQv sr2vpnCq
    refine sr2vpn_Qv_arith hZ1 (by omega) bMw (uR.trans hUZ) (uJ.trans hUZ)
      (hP1.trans (uJ.trans hUZ)) (h2K.trans hYZ) (hK.trans hn) (hEw.trans hn) (h2E.trans hYZ)
      (hBt.trans hn) ?_ bAl bVW bVp
    unfold sr2vpeBv
    have := h2K.trans hYZ
    have := hK.trans hn
    omega
  have hC : sr2vpnCq L W η ≤ 2 ^ sr2vpnCq L W η := sr2vpn_self_le_pow _
  have hPB : polyBound (sr2vpnS L W η) (sr2vpnK L W η) [N, numR, numI, numJ, 2 ^ w] =
      2 ^ sr2vpnCq L W η * Z ^ sr2vpnD L W η := by
    unfold polyBound sr2vpnS sr2vpnK
    rw [sr2lvkpef_U, ← hUd, hZd, mul_pow, ← pow_mul, ← pow_mul, pow_add]
    ring
  rw [hPB]
  exact hQ.trans (Nat.mul_le_mul_right _ hC)

/-- **The need of the projected pe** (`⟨0, polyBound S K ps, 1⟩`). -/
noncomputable def sr2vpnNeed (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (ps : List ℕ) : Need :=
  ⟨0, polyBound (sr2vpnS L W η) (sr2vpnK L W η) ps, 1⟩

theorem sr2vpn_need_poly (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) :
    PolyNeedN (sr2vpnNeed L W η) :=
  ⟨sr2vpnS L W η, sr2vpnK L W η, fun ps =>
    ⟨Nat.zero_le _, le_rfl, Light.one_le_polyBound _ _ ps⟩⟩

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
# Projected visible kind RAM, pe time: instance-free form (`ModSr2LayVisKindProjRamPeTm`)

Prefix `sr2vpt`. `sr2vpt_TTop_le`: `sr2vpeTTop` is monotone in the instance sizes `NR NJ P` and
depends on `pv` only through the slots `12` and `32 + 16 g + 7` (`g` a projected group).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

theorem sr2vpt_Proj_congr {ac : ℕ → ℕ} {tabs : ℕ → List ℕ} {gs : List ℕ} {pv pv' : ℕ → ℕ}
    {b0 B : ℕ} (h12 : pv 12 = pv' 12) (hg : ∀ g ∈ gs, pv (32 + 16 * g + 7) = pv' (32 + 16 * g + 7)) :
    sr2vpeTProj ac tabs gs pv b0 B = sr2vpeTProj ac tabs gs pv' b0 B := by
  unfold sr2vpeTProj
  rw [h12]
  have : (gs.map fun g => 100 + pv (32 + 16 * g + 7) *
      (sr2vpeTCB b0 B (ac g) (tabs g).length + 50) + 20) =
      (gs.map fun g => 100 + pv' (32 + 16 * g + 7) *
      (sr2vpeTCB b0 B (ac g) (tabs g).length + 50) + 20) :=
    List.map_congr_left fun g hg' => by rw [hg g hg']
  rw [this]

theorem sr2vpt_AT_mono {nK Bt tw tw' tf tf' : ℕ} (h1 : tw ≤ tw') (h2 : tf ≤ tf') :
    sr2vpeAT nK Bt tw tf ≤ sr2vpeAT nK Bt tw' tf' := by
  unfold sr2vpeAT
  gcongr

theorem sr2vpt_TWT_mono {NR NR' NJ NJ' P P' E : ℕ} (h1 : NR ≤ NR') (h2 : NJ ≤ NJ') (h3 : P ≤ P') :
    sr2lvkdpeTWT NR NJ P E ≤ sr2lvkdpeTWT NR' NJ' P' E := by
  unfold sr2lvkdpeTWT
  have := sr2lvkdpe_tmod_mono h3
  have e : NJ * (500 + sr2lvkdpeTMod P + NR * 400) ≤ NJ' * (500 + sr2lvkdpeTMod P' + NR' * 400) :=
    Nat.mul_le_mul h2 (by omega)
  omega

theorem sr2vpt_TTop_le {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ} {N : ℕ} {es : List ℕ}
    {NR NR' NJ NJ' P P' : ℕ} {pv pv' : ℕ → ℕ} (h1 : NR ≤ NR') (h2 : NJ ≤ NJ') (h3 : P ≤ P')
    (h12 : pv 12 = pv' 12)
    (hg : ∀ g < L.nb, pv (32 + 16 * g + 7) = pv' (32 + 16 * g + 7)) :
    sr2vpeTTop L W η N es NR NJ P pv ≤ sr2vpeTTop L W η N es NR' NJ' P' pv' := by
  have hF : sr2vpeTFs L W N es pv (sr2lvkpGd L W N es).nK =
      sr2vpeTFs L W N es pv' (sr2lvkpGd L W N es).nK := by
    unfold sr2vpeTFs sr2vpeTFe
    refine sum_congr rfl fun α _ => ?_
    rw [sr2vpt_Proj_congr h12 (fun g hgs => hg g (sr2vpe_gs_lt hgs))]
  have hA : sr2vpeTAE L W η N es NR NJ P pv ≤ sr2vpeTAE L W η N es NR' NJ' P' pv' := by
    unfold sr2vpeTAE
    rw [hF]
    exact sr2vpt_AT_mono (sr2vpt_TWT_mono h1 h2 h3) le_rfl
  unfold sr2vpeTTop
  have := Nat.mul_le_mul_left (L.na 0) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hA) 30)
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
# Projected visible kind RAM, pe time: the unit builder polynomial (`ModSr2LayVisKindProjRamPeTz`)

Prefix `sr2vpz`. The dense unit time `sr2lvkdpxTU` with `2^wm` replaced by a variable `Y`
(`sr2vpz_TU_eq`), monotone, and bounded by `C · Z^8` when every argument is at most `Z`
(`sr2vpz_TU_le`).
-/

namespace APSPResearch.Modular.SharedRows

def sr2vpzCh (Y w : ℕ) : ℕ := 55 + (w + 1) * (30 * Y + 400)
def sr2vpzStep (Y w : ℕ) : ℕ := 700 + 30 * Y + sr2vpzCh Y w
def sr2vpzMem (Y w : ℕ) : ℕ := 400 + w * (sr2vpzStep Y w + 50) + sr2vpzStep Y w
def sr2vpzSg (Y w : ℕ) : ℕ := sr2vpzCh Y w + 2 * (200 + 30 * Y) + 200 + w * (2 * sr2vpzMem Y w + 150)
def sr2vpzT4 (Y wm tF : ℕ) : ℕ :=
  10 + sr2lvkdpxTC wm + 30 + Y * (sr2lvkdpxTW wm + (sr2vpzSg Y wm + tF + 15) + 15 + 50)
def sr2vpzT3 (Y wm tF : ℕ) : ℕ :=
  10 + sr2lvkdpxTC wm + 30 + Y * (sr2lvkdpxTW wm + sr2vpzT4 Y wm tF + 15 + 50)
def sr2vpzT2 (Y wm tF : ℕ) : ℕ :=
  10 + sr2lvkdpxTC wm + 30 +
    Y * (sr2lvkdpxTW wm + (sr2vpzSg Y wm + sr2vpzT3 Y wm tF + 15) + 15 + 50)
def sr2vpzT1 (Y wm tF : ℕ) : ℕ :=
  10 + sr2lvkdpxTC wm + 30 + Y * (sr2lvkdpxTW wm + sr2vpzT2 Y wm tF + 15 + 50)
def sr2vpzTU (Y Bt wm tF : ℕ) : ℕ :=
  3500 + 500 * Bt + 4 * sr2lvkdpxTFp wm + sr2vpzT1 Y wm tF

theorem sr2vpz_TU_eq (Bt wm tF : ℕ) :
    sr2lvkdpxTU Bt wm tF = sr2vpzTU (2 ^ wm) Bt wm tF := rfl


theorem sr2vpz_TU_mono {Y Y' Bt Bt' wm wm' tF tF' : ℕ} (h1 : Y ≤ Y') (h2 : Bt ≤ Bt') (h3 : wm ≤ wm')
    (h4 : tF ≤ tF') : sr2vpzTU Y Bt wm tF ≤ sr2vpzTU Y' Bt' wm' tF' := by
  unfold sr2vpzTU sr2vpzT1 sr2vpzT2 sr2vpzT3 sr2vpzT4 sr2vpzSg sr2vpzMem sr2vpzStep sr2vpzCh
    sr2lvkdpxTC sr2lvkdpxTW sr2lvkdpxTFp
  gcongr

theorem sr2vpz_TU_poly {Z : ℕ} (hZ : 1 ≤ Z) : sr2vpzTU Z Z Z Z ≤ 25349 * Z ^ 8 := by
  unfold sr2vpzTU sr2vpzT1 sr2vpzT2 sr2vpzT3 sr2vpzT4 sr2vpzSg sr2vpzMem sr2vpzStep sr2vpzCh
    sr2lvkdpxTC sr2lvkdpxTW sr2lvkdpxTFp
  have h : ∀ i ≤ 8, Z ^ i ≤ Z ^ 8 := fun i hi => Nat.pow_le_pow_right hZ hi
  have h0 := h 0 (by norm_num); have h1 := h 1 (by norm_num); have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num); have h4 := h 4 (by norm_num); have h5 := h 5 (by norm_num)
  have h6 := h 6 (by norm_num); have h7 := h 7 (by norm_num)
  ring_nf
  linarith

/-- **The unit time polynomial.** -/
theorem sr2vpz_TU_le {Bt wm tF Z : ℕ} (hZ : 1 ≤ Z) (hB : Bt ≤ Z) (hw : wm ≤ Z) (ht : tF ≤ Z)
    (hY : 2 ^ wm ≤ Z) : sr2lvkdpxTU Bt wm tF ≤ 25349 * Z ^ 8 := by
  rw [sr2vpz_TU_eq]
  exact (sr2vpz_TU_mono hY hB hw ht).trans (sr2vpz_TU_poly hZ)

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
# Projected visible kind RAM, pe time: polynomial bounds (`ModSr2LayVisKindProjRamPeTy`)

Prefix `sr2vpz`. With every count at most `Z`: `sr2vpz_TDS_le` (`TDS ≤ 30000 Z^10`),
`sr2vpz_TProj_le`, `sr2vpz_TFe_le`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2vpz_TDS_le {nb nc Bt wm tF Z : ℕ} (hZ : 1 ≤ Z) (hb : nb ≤ Z) (hc : nc + 1 ≤ Z)
    (hB : Bt ≤ Z) (hw : wm ≤ Z) (hY : 2 ^ wm ≤ Z) (ht : tF ≤ Z) :
    sr2lvkdpxTDS nb nc Bt wm tF ≤ 30000 * Z ^ 10 := by
  have hU := sr2vpz_TU_le hZ hB hw ht hY
  unfold sr2lvkdpxTDS sr2lvkdpxTJ
  have h1 : (nc + 1) * (sr2lvkdpxTU Bt wm tF + 50) ≤ Z * (25349 * Z ^ 8 + 50) :=
    Nat.mul_le_mul hc (by omega)
  have h2 : nb * (1000 + (nc + 1) * (sr2lvkdpxTU Bt wm tF + 50) + 50) ≤
      Z * (1000 + Z * (25349 * Z ^ 8 + 50) + 50) := Nat.mul_le_mul hb (by omega)
  have h : ∀ i ≤ 10, Z ^ i ≤ Z ^ 10 := fun i hi => Nat.pow_le_pow_right hZ hi
  have h0 := h 0 (by norm_num); have h1' := h 1 (by norm_num); have h2' := h 2 (by norm_num)
  have h3 := h 3 (by norm_num); have h4 := h 4 (by norm_num); have h5 := h 5 (by norm_num)
  have h6 := h 6 (by norm_num); have h7 := h 7 (by norm_num); have h8 := h 8 (by norm_num)
  have h9 := h 9 (by norm_num)
  have e : Z * (1000 + Z * (25349 * Z ^ 8 + 50) + 50) = 1050 * Z + 50 * Z ^ 2 + 25349 * Z ^ 10 := by
    ring
  linarith

theorem sr2vpz_TKB_le {b0 B a Z : ℕ} (hZ : 1 ≤ Z) (hb : b0 ≤ Z) (hlg : Nat.log2 B ≤ Z) (ha : a ≤ Z) :
    sr2vpeTKB b0 B a ≤ 9000 * Z ^ 2 := by
  unfold sr2vpeTKB sr2lnkrexmLdT srLog2Steps
  have e1 : (Nat.log2 B + 2) * (30 * Nat.log2 B + 700) ≤ (Z + 2) * (30 * Z + 700) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e2 : (Z + 2) * (30 * Z + 700) = 30 * Z ^ 2 + 760 * Z + 1400 := by ring
  have h2 : Z ≤ Z ^ 2 := by simpa using Nat.pow_le_pow_right hZ (show 1 ≤ 2 by norm_num)
  have h0 : 1 ≤ Z ^ 2 := Nat.one_le_pow _ _ hZ
  linarith

theorem sr2vpz_TProj_le {ac : ℕ → ℕ} {tabs : ℕ → List ℕ} {gs : List ℕ} {pv : ℕ → ℕ} {b0 B Z : ℕ}
    (hZ : 1 ≤ Z) (hb : b0 ≤ Z) (hlg : Nat.log2 B ≤ Z) (h12 : pv 12 ≤ Z) (hgl : gs.length ≤ Z)
    (hp : ∀ g ∈ gs, pv (32 + 16 * g + 7) ≤ Z) (hac : ∀ g ∈ gs, ac g ≤ Z)
    (htl : ∀ g ∈ gs, (tabs g).length ≤ Z) :
    sr2vpeTProj ac tabs gs pv b0 B ≤ 200000 * Z ^ 5 := by
  have hT : ∀ g ∈ gs, sr2vpeTCB b0 B (ac g) (tabs g).length ≤ 20000 * Z ^ 2 := fun g hg => by
    have := sr2vpz_TKB_le hZ hb hlg (hac g hg)
    have := htl g hg
    unfold sr2vpeTCB
    have h2 : Z ≤ Z ^ 2 := by simpa using Nat.pow_le_pow_right hZ (show 1 ≤ 2 by norm_num)
    omega
  have hTerm : ∀ g ∈ gs, 100 + pv (32 + 16 * g + 7) * (sr2vpeTCB b0 B (ac g) (tabs g).length + 50)
      + 20 ≤ 100000 * Z ^ 3 := fun g hg => by
    have h1 : pv (32 + 16 * g + 7) * (sr2vpeTCB b0 B (ac g) (tabs g).length + 50) ≤
        Z * (20000 * Z ^ 2 + 50) := Nat.mul_le_mul (hp g hg) (by have := hT g hg; omega)
    have e : Z * (20000 * Z ^ 2 + 50) = 20000 * Z ^ 3 + 50 * Z := by ring
    have h3 : Z ≤ Z ^ 3 := by simpa using Nat.pow_le_pow_right hZ (show 1 ≤ 3 by norm_num)
    have h0 : 1 ≤ Z ^ 3 := Nat.one_le_pow _ _ hZ
    omega
  have hS : (gs.map fun g => 100 + pv (32 + 16 * g + 7) *
      (sr2vpeTCB b0 B (ac g) (tabs g).length + 50) + 20).sum ≤ gs.length * (100000 * Z ^ 3) := by
    have := List.sum_le_card_nsmul (gs.map fun g => 100 + pv (32 + 16 * g + 7) *
      (sr2vpeTCB b0 B (ac g) (tabs g).length + 50) + 20) (100000 * Z ^ 3) (by
      intro x hx
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
      exact hTerm g hg)
    rwa [List.length_map, smul_eq_mul] at this
  unfold sr2vpeTProj
  have h1 : gs.length * (100000 * Z ^ 3) ≤ Z * (100000 * Z ^ 3) := Nat.mul_le_mul_right _ hgl
  have h2 : pv 12 * ((gs.map fun g => 100 + pv (32 + 16 * g + 7) *
      (sr2vpeTCB b0 B (ac g) (tabs g).length + 50) + 20).sum + 10 + 50) ≤
      Z * (Z * (100000 * Z ^ 3) + 10 + 50) := Nat.mul_le_mul h12 (by omega)
  have e : Z * (Z * (100000 * Z ^ 3) + 10 + 50) = 100000 * Z ^ 5 + 60 * Z := by ring
  have h5 : Z ≤ Z ^ 5 := by simpa using Nat.pow_le_pow_right hZ (show 1 ≤ 5 by norm_num)
  have h0 : 1 ≤ Z ^ 5 := Nat.one_le_pow _ _ hZ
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
# Projected visible kind RAM, pe time: the adapter polynomial (`ModSr2LayVisKindProjRamPeTx`)

Prefix `sr2vpz`. `sr2vpz_AT_le`: with `2^nK = T`, `tw ≤ K2 Z^2 R`, `tf ≤ K1 Z^21`, every count at
most `Z`: `sr2vpeAT nK Bt tw tf ≤ (K1 + K2 + 2000) Z^22 (T R + T T)`.
`sr2vpz_TWT_le`: the weight time `≤ 3000 Z^2 · NR NJ`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2vpz_AT_le {nK Bt tw tf R K1 K2 Z : ℕ} (hZ : 1 ≤ Z) (hK : nK ≤ Z) (hB : Bt ≤ Z)
    (hR : 1 ≤ R) (htw : tw ≤ K2 * Z ^ 2 * R) (htf : tf ≤ K1 * Z ^ 21) :
    sr2vpeAT nK Bt tw tf ≤ (K1 + K2 + 2000) * Z ^ 22 * (2 ^ nK * R + 2 ^ nK * 2 ^ nK) := by
  obtain ⟨T, hT⟩ : ∃ T, T = 2 ^ nK := ⟨_, rfl⟩
  rw [← hT]
  have hT1 : 1 ≤ T := by rw [hT]; exact Nat.one_le_two_pow
  unfold sr2vpeAT
  rw [← hT]
  have z1 : Z ≤ Z ^ 21 := by simpa using Nat.pow_le_pow_right hZ (show 1 ≤ 21 by norm_num)
  have z2 : Z ^ 2 ≤ Z ^ 22 := Nat.pow_le_pow_right hZ (by norm_num)
  have z21 : Z ^ 21 ≤ Z ^ 22 := Nat.pow_le_pow_right hZ (by norm_num)
  have z0 : 1 ≤ Z ^ 21 := Nat.one_le_pow _ _ hZ
  have a1 : T * tw ≤ K2 * Z ^ 22 * (T * R) := by
    calc T * tw ≤ T * (K2 * Z ^ 2 * R) := Nat.mul_le_mul_left _ htw
      _ = K2 * Z ^ 2 * (T * R) := by ring
      _ ≤ K2 * Z ^ 22 * (T * R) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ z2)
  have a2 : T * (T * (tf + 60 * Bt + 1000)) ≤ (K1 + 1060) * Z ^ 21 * (T * T) := by
    have : tf + 60 * Bt + 1000 ≤ (K1 + 1060) * Z ^ 21 := by nlinarith
    calc T * (T * (tf + 60 * Bt + 1000)) ≤ T * (T * ((K1 + 1060) * Z ^ 21)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
      _ = (K1 + 1060) * Z ^ 21 * (T * T) := by ring
  have a3 : T * (30 * nK + 400) ≤ 430 * Z ^ 21 * (T * T) := by
    have : 30 * nK + 400 ≤ 430 * Z ^ 21 := by nlinarith
    calc T * (30 * nK + 400) ≤ T * (430 * Z ^ 21) := Nat.mul_le_mul_left _ this
      _ ≤ T * T * (430 * Z ^ 21) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hT1)
      _ = 430 * Z ^ 21 * (T * T) := by ring
  have a4 : 130 + 30 * nK ≤ 160 * Z ^ 21 * (T * T) := by
    have h1 : 130 + 30 * nK ≤ 160 * Z ^ 21 := by nlinarith
    have h2 : 1 ≤ T * T := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc _ ≤ 160 * Z ^ 21 := h1
      _ ≤ 160 * Z ^ 21 * (T * T) := Nat.le_mul_of_pos_right _ h2
  have e : 130 + 30 * nK + T * (tw + T * (tf + 60 * Bt + 1000) + 30 * nK + 400) =
      (130 + 30 * nK) + T * tw + T * (T * (tf + 60 * Bt + 1000)) + T * (30 * nK + 400) := by ring
  rw [e]
  have g1 : K2 * Z ^ 22 * (T * R) ≤ (K1 + K2 + 2000) * Z ^ 22 * (T * R) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have g2 : (K1 + 1060 + 430 + 160) * Z ^ 21 * (T * T) ≤ (K1 + K2 + 2000) * Z ^ 22 * (T * T) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) z21)
  have g3 : (K1 + K2 + 2000) * Z ^ 22 * (T * R) + (K1 + K2 + 2000) * Z ^ 22 * (T * T) =
      (K1 + K2 + 2000) * Z ^ 22 * (T * R + T * T) := by ring
  have g4 : (K1 + 1060 + 430 + 160) * Z ^ 21 * (T * T) = (K1 + 1060) * Z ^ 21 * (T * T) +
      430 * Z ^ 21 * (T * T) + 160 * Z ^ 21 * (T * T) := by ring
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
# Projected visible kind RAM, pe time: the polynomial shape (`ModSr2LayVisKindProjRamPeTv`)

Prefix `sr2vpz`. **`sr2vpz_TTop_le`**: with every count at most `Z`, `sr2vpeTTop L W η N es NR NJ P pv
≤ Ktop · Z^23 · (2^nK · (NR · NJ) + 2^nK · 2^nK)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The constant of `sr2vpz_TFe_le`. -/
def sr2vpzCF : ℕ := 30000 * 1850 ^ 10 + 200400

theorem sr2vpz_TWT_le {NR NJ P E Z : ℕ} (hZ : 1 ≤ Z) (hE : E ≤ Z) (hlg : Nat.log2 P ≤ Z)
    (hR : 1 ≤ NR) (hJ : 1 ≤ NJ) : sr2lvkdpeTWT NR NJ P E ≤ 5000 * Z ^ 2 * (NR * NJ) := by
  unfold sr2lvkdpeTWT sr2lvkdpeTMod
  have e1 : (Nat.log2 P + 1) * (1000 + 30 * Nat.log2 P) ≤ (Z + 1) * (1000 + 30 * Z) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e2 : (Z + 1) * (1000 + 30 * Z) = 30 * Z ^ 2 + 1030 * Z + 1000 := by ring
  have z2 : Z ≤ Z ^ 2 := by simpa using Nat.pow_le_pow_right hZ (show 1 ≤ 2 by norm_num)
  have z0 : 1 ≤ Z ^ 2 := Nat.one_le_pow _ _ hZ
  have hm : 500 + (1000 + 60 * Nat.log2 P + (Nat.log2 P + 1) * (1000 + 30 * Nat.log2 P)) ≤
      4000 * Z ^ 2 := by nlinarith
  have f1 : NJ * (500 + (1000 + 60 * Nat.log2 P + (Nat.log2 P + 1) * (1000 + 30 * Nat.log2 P)) +
      NR * 400) ≤ NJ * (4000 * Z ^ 2 + NR * 400) := Nat.mul_le_mul_left _ (by omega)
  have f2 : NJ * (4000 * Z ^ 2 + NR * 400) = 4000 * Z ^ 2 * NJ + 400 * (NR * NJ) := by ring
  have f3 : NJ ≤ NR * NJ := Nat.le_mul_of_pos_left _ hR
  have f4 : NR ≤ NR * NJ := Nat.le_mul_of_pos_right _ hJ
  have f5 : 4000 * Z ^ 2 * NJ ≤ 4000 * Z ^ 2 * (NR * NJ) := Nat.mul_le_mul_left _ f3
  have f6 : 1 ≤ NR * NJ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have f7 : (Z ^ 2) * 1 ≤ Z ^ 2 * (NR * NJ) := Nat.mul_le_mul_left _ f6
  have f8 : Z * (NR * NJ) ≤ Z ^ 2 * (NR * NJ) := Nat.mul_le_mul_right _ z2
  have f9 : 400 * (NR * NJ) ≤ 400 * (Z ^ 2 * (NR * NJ)) := by
    have : NR * NJ ≤ Z ^ 2 * (NR * NJ) := Nat.le_mul_of_pos_left _ z0
    omega
  nlinarith


theorem sr2vpz_log2_Bv {nK Z : ℕ} (h : nK + 7 ≤ Z) : Nat.log2 (sr2vpeBv nK) ≤ Z := by
  have h1 : nK < 2 ^ nK := Nat.lt_two_pow_self
  have h2 : sr2vpeBv nK < 2 ^ (nK + 7) := by
    unfold sr2vpeBv
    rw [pow_add]
    omega
  have := (Nat.log2_lt (by unfold sr2vpeBv; omega)).2 h2
  omega

set_option maxHeartbeats 4000000 in
theorem sr2vpz_TFe_le {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {N : ℕ} {es : List ℕ} {α : ℕ}
    {pv : ℕ → ℕ} {Z : ℕ} (hZ : 1 ≤ Z) (hnb : L.nb ≤ Z)
    (hnc : (sr2lvkpGd L W N es).nc + 1 ≤ Z) (hBt : (sr2lvkpGd L W N es).Bt ≤ Z)
    (hwm : sr2vpeWm L W N es ≤ Z) (hY : 2 ^ sr2vpeWm L W N es ≤ Z) (hKf : sr2vpeKf L α ≤ Z)
    (hnK : (sr2lvkpGd L W N es).nK + 7 ≤ Z) (h12 : pv 12 ≤ Z)
    (hpg : ∀ g < L.nb, pv (32 + 16 * g + 7) ≤ Z) (hac : ∀ g < L.nb, sr2lvkpAc L W g ≤ Z)
    (htab : ∀ g < L.nb, (sr2vpeTabs L W α g).length ≤ Z) :
    sr2vpeTFe L W N es α pv (sr2lvkpGd L W N es).nK ≤ sr2vpzCF * Z ^ 20 := by
  unfold sr2vpeTFe
  have hZ1 : 1 ≤ 1850 * Z ^ 2 := by
    have : 1 ≤ Z ^ 2 := Nat.one_le_pow _ _ hZ
    omega
  have z2 : Z ≤ Z ^ 2 := by simpa using Nat.pow_le_pow_right hZ (show 1 ≤ 2 by norm_num)
  have hF : sr2lvkdpxTFJ L.nb (sr2vpeKf L α) (sr2vpeWm L W N es) ≤ 1850 * Z ^ 2 := by
    unfold sr2lvkdpxTFJ
    have : 400 * sr2vpeKf L α * (sr2vpeWm L W N es + 1) ≤ 400 * Z * (Z + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hKf) (by omega)
    have e : 400 * Z * (Z + 1) = 400 * Z ^ 2 + 400 * Z := by ring
    nlinarith
  have hD := sr2vpz_TDS_le (nb := L.nb) (nc := (sr2lvkpGd L W N es).nc)
    (Bt := (sr2lvkpGd L W N es).Bt) (wm := sr2vpeWm L W N es)
    (tF := sr2lvkdpxTFJ L.nb (sr2vpeKf L α) (sr2vpeWm L W N es)) hZ1 (by nlinarith) (by nlinarith)
    (by nlinarith) (by nlinarith) (by nlinarith) hF
  have hGs : (sr2vpeGs L W).length ≤ Z := by
    unfold sr2vpeGs
    exact ((List.length_filter_le _ _).trans (by simpa using hnb))
  have hP := sr2vpz_TProj_le (ac := sr2lvkpAc L W) (tabs := sr2vpeTabs L W α) (gs := sr2vpeGs L W)
    (pv := pv) (b0 := (sr2lvkpGd L W N es).nK) (B := sr2vpeBv (sr2lvkpGd L W N es).nK) (Z := Z)
    hZ (by omega) (sr2vpz_log2_Bv hnK) h12 hGs
    (fun g hg => hpg g (sr2vpe_gs_lt hg)) (fun g hg => hac g (sr2vpe_gs_lt hg))
    (fun g hg => htab g (sr2vpe_gs_lt hg))
  have e1 : (1850 * Z ^ 2) ^ 10 = 1850 ^ 10 * Z ^ 20 := by rw [mul_pow, ← pow_mul]
  have z5 : Z ^ 5 ≤ Z ^ 20 := Nat.pow_le_pow_right hZ (by norm_num)
  have z0 : 1 ≤ Z ^ 20 := Nat.one_le_pow _ _ hZ
  unfold sr2vpzCF
  rw [e1] at hD
  nlinarith


/-- The constant of `sr2vpz_TTop_le`. -/
def sr2vpzKt : ℕ := 4 * (sr2vpzCF + 7000) + 4000

set_option maxHeartbeats 4000000 in
/-- **The polynomial shape of the pe time.** -/
theorem sr2vpz_TTop_le {L : Sr2LaySpec} {W : Fin L.nb → Sr2VisWord} {η : ℚ} {N : ℕ} {es : List ℕ}
    {NR NJ P : ℕ} {pv : ℕ → ℕ} {Z : ℕ} (hZ : 1 ≤ Z) (hnb : L.nb ≤ Z) (hna : L.na 0 ≤ Z)
    (hnc : (sr2lvkpGd L W N es).nc + 1 ≤ Z) (hBt : (sr2lvkpGd L W N es).Bt ≤ Z)
    (hBt' : sr2lvkpBt L W η N es ≤ Z)
    (hwm : sr2vpeWm L W N es ≤ Z) (hY : 2 ^ sr2vpeWm L W N es ≤ Z)
    (hKf : ∀ α < L.na 0, sr2vpeKf L α ≤ Z) (hnK : (sr2lvkpGd L W N es).nK + 7 ≤ Z)
    (hEw : sr2vpeEw L W η N es ≤ Z) (hP : Nat.log2 P ≤ Z) (hR : 1 ≤ NR) (hJ : 1 ≤ NJ)
    (h12 : pv 12 ≤ Z) (hpg : ∀ g < L.nb, pv (32 + 16 * g + 7) ≤ Z)
    (hac : ∀ g < L.nb, sr2lvkpAc L W g ≤ Z)
    (htab : ∀ α < L.na 0, ∀ g < L.nb, (sr2vpeTabs L W α g).length ≤ Z) :
    sr2vpeTTop L W η N es NR NJ P pv ≤ sr2vpzKt * Z ^ 23 *
      (2 ^ (sr2lvkpGd L W N es).nK * (NR * NJ) +
        2 ^ (sr2lvkpGd L W N es).nK * 2 ^ (sr2lvkpGd L W N es).nK) := by
  have hFs : sr2vpeTFs L W N es pv (sr2lvkpGd L W N es).nK ≤ sr2vpzCF * Z ^ 21 := by
    unfold sr2vpeTFs
    have := Finset.sum_le_card_nsmul (range (L.na 0)) (fun α => sr2vpeTFe L W N es α pv
      (sr2lvkpGd L W N es).nK) (sr2vpzCF * Z ^ 20) (fun α hα =>
      sr2vpz_TFe_le hZ hnb hnc hBt hwm hY (hKf α (mem_range.1 hα)) hnK h12 hpg hac
        (htab α (mem_range.1 hα)))
    rw [card_range, smul_eq_mul] at this
    refine this.trans ?_
    calc L.na 0 * (sr2vpzCF * Z ^ 20) ≤ Z * (sr2vpzCF * Z ^ 20) := Nat.mul_le_mul_right _ hna
      _ = sr2vpzCF * Z ^ 21 := by ring
  have hW := sr2vpz_TWT_le (E := sr2vpeEw L W η N es) hZ hEw hP hR hJ
  have hA := sr2vpz_AT_le (nK := (sr2lvkpGd L W N es).nK) (Bt := sr2lvkpBt L W η N es)
    (R := NR * NJ) (K1 := sr2vpzCF) (K2 := 5000) hZ (by omega) hBt'
    (Nat.one_le_iff_ne_zero.mpr (by positivity)) hW hFs
  have hAE : sr2vpeTAE L W η N es NR NJ P pv ≤ (sr2vpzCF + 5000 + 2000) * Z ^ 22 *
      (2 ^ (sr2lvkpGd L W N es).nK * (NR * NJ) +
        2 ^ (sr2lvkpGd L W N es).nK * 2 ^ (sr2lvkpGd L W N es).nK) := hA
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ (sr2lvkpGd L W N es).nK * (NR * NJ) +
      2 ^ (sr2lvkpGd L W N es).nK * 2 ^ (sr2lvkpGd L W N es).nK := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by
    have h1 : 1 ≤ 2 ^ (sr2lvkpGd L W N es).nK := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (sr2lvkpGd L W N es).nK * 2 ^ (sr2lvkpGd L W N es).nK :=
      Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  rw [← hX] at hAE ⊢
  unfold sr2vpeTTop sr2vpeValT
  have z1 : Z ≤ Z ^ 23 := by simpa using Nat.pow_le_pow_right hZ (show 1 ≤ 23 by norm_num)
  have z22 : Z ^ 22 ≤ Z ^ 22 := le_rfl
  have z23 : Z * Z ^ 22 = Z ^ 23 := by ring
  have m1 : L.na 0 * (2 * sr2vpeTAE L W η N es NR NJ P pv + 30) ≤
      Z * (2 * ((sr2vpzCF + 5000 + 2000) * Z ^ 22 * X) + 30) :=
    Nat.mul_le_mul hna (by omega)
  have e : Z * (2 * ((sr2vpzCF + 5000 + 2000) * Z ^ 22 * X) + 30) =
      2 * (sr2vpzCF + 7000) * Z ^ 23 * X + 30 * Z := by ring
  have hK7 : (sr2lvkpGd L W N es).nK ≤ Z := by omega
  have hz0 : 1 ≤ Z ^ 23 := Nat.one_le_pow _ _ hZ
  have hzx : Z ≤ Z ^ 23 * X := by nlinarith
  unfold sr2vpzKt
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
# Projected visible kind RAM, pe time: the cell width (`ModSr2LayVisKindProjRamPeTw`)

Prefix `sr2vpz`. `sr2vpz_wm_le`: the maximal cell width is `≤ a (log₂ log₂ N + 1) + 2` when
`Bt ≤ a (log₂ N + 1)`, and `sr2vpz_pow_wm_le`: `2^wm ≤ 4 · 2^a · (log₂ N + 1)^a`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2vpz_part_le (a C i : ℕ) (hC : 0 < C) : sr2lvkdPart a C i ≤ a / C + 1 := by
  unfold sr2lvkdPart
  have h : (i + 1) * a = i * a + a := by ring
  rw [h, Nat.add_div hC]
  obtain ⟨q1, hq1⟩ : ∃ q, q = i * a / C := ⟨_, rfl⟩
  obtain ⟨q2, hq2⟩ : ∃ q, q = a / C := ⟨_, rfl⟩
  rw [← hq1, ← hq2]
  split_ifs <;> omega

theorem sr2vpz_cw_le (a b C i : ℕ) (hC : 0 < C) :
    sr2lvkdPart a C i + sr2lvkdPart b C i ≤ (a + b) / C + 2 := by
  have h1 := sr2vpz_part_le a C i hC
  have h2 := sr2vpz_part_le b C i hC
  have h3 : a / C + b / C ≤ (a + b) / C := by
    rw [Nat.add_div hC]
    obtain ⟨q1, hq1⟩ : ∃ q, q = a / C := ⟨_, rfl⟩
    obtain ⟨q2, hq2⟩ : ∃ q, q = b / C := ⟨_, rfl⟩
    rw [← hq1, ← hq2]
    split_ifs <;> omega
  omega

theorem sr2vpz_wm_le (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (N : ℕ) (es : List ℕ) {a : ℕ}
    (hBt : (sr2lvkpGd L W N es).Bt ≤ a * (Nat.log2 N + 1)) :
    sr2vpeWm L W N es ≤ a * (Nat.log2 (Nat.log2 N) + 1) + 2 := by
  have hC : 0 < (sr2lvkpGd L W N es).nc + 1 := Nat.succ_pos _
  have hnc : (sr2lvkpGd L W N es).nc = Nat.log2 N / (Nat.log2 (Nat.log2 N) + 1) := rfl
  have hq : a * (Nat.log2 N + 1) / ((sr2lvkpGd L W N es).nc + 1) ≤
      a * (Nat.log2 (Nat.log2 N) + 1) := by
    refine Nat.div_le_of_le_mul ?_
    have h1 : Nat.log2 N + 1 ≤ ((sr2lvkpGd L W N es).nc + 1) * (Nat.log2 (Nat.log2 N) + 1) := by
      rw [hnc]
      have := Nat.div_add_mod (Nat.log2 N) (Nat.log2 (Nat.log2 N) + 1)
      have := Nat.mod_lt (Nat.log2 N) (Nat.succ_pos (Nat.log2 (Nat.log2 N)))
      nlinarith
    calc a * (Nat.log2 N + 1) ≤ a * (((sr2lvkpGd L W N es).nc + 1) * (Nat.log2 (Nat.log2 N) + 1)) :=
          Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  have hdiv : ∀ x, x ≤ (sr2lvkpGd L W N es).Bt → x / ((sr2lvkpGd L W N es).nc + 1) ≤
      a * (Nat.log2 (Nat.log2 N) + 1) := fun x hx =>
    (Nat.div_le_div_right (hx.trans hBt)).trans hq
  unfold sr2vpeWm
  refine Finset.sup_le fun j hj => Finset.sup_le fun c hc => ?_
  have hj' := mem_range.1 hj
  have hF : (sr2lvkpGd L W N es).wF ⟨j, hj'⟩ ≤ (sr2lvkpGd L W N es).NF :=
    single_le_sum (f := fun j => (sr2lvkpGd L W N es).wF j) (fun _ _ => Nat.zero_le _) (mem_univ _)
  have hO : (sr2lvkpGd L W N es).wO ⟨j, hj'⟩ ≤ (sr2lvkpGd L W N es).NO :=
    single_le_sum (f := fun j => (sr2lvkpGd L W N es).wO j) (fun _ _ => Nat.zero_le _) (mem_univ _)
  have hB : (sr2lvkpGd L W N es).Bt = (sr2lvkpGd L W N es).NF + (sr2lvkpGd L W N es).NO := rfl
  have eF : (sr2lvkpGd L W N es).wF ⟨j, hj'⟩ =
      (sr2lvkpGd L W N es).mF ⟨j, hj'⟩ + (sr2lvkpGd L W N es).fF ⟨j, hj'⟩ := rfl
  have eO : (sr2lvkpGd L W N es).wO ⟨j, hj'⟩ =
      (sr2lvkpGd L W N es).mO ⟨j, hj'⟩ + (sr2lvkpGd L W N es).fO ⟨j, hj'⟩ := rfl
  refine max_le ?_ ?_
  · unfold sr2lvkdpxCwF
    have := sr2vpz_cw_le ((sr2lvkpGd L W N es).mF ⟨j, hj'⟩) ((sr2lvkpGd L W N es).fF ⟨j, hj'⟩)
      ((sr2lvkpGd L W N es).nc + 1) c hC
    have := hdiv ((sr2lvkpGd L W N es).mF ⟨j, hj'⟩ + (sr2lvkpGd L W N es).fF ⟨j, hj'⟩) (by omega)
    simp only [sr2lvkdpxFG, hj', dite_true]
    omega
  · unfold sr2lvkdpxCwO
    have := sr2vpz_cw_le ((sr2lvkpGd L W N es).mO ⟨j, hj'⟩) ((sr2lvkpGd L W N es).fO ⟨j, hj'⟩)
      ((sr2lvkpGd L W N es).nc + 1) c hC
    have := hdiv ((sr2lvkpGd L W N es).mO ⟨j, hj'⟩ + (sr2lvkpGd L W N es).fO ⟨j, hj'⟩) (by omega)
    simp only [sr2lvkdpxFG, hj', dite_true]
    omega

theorem sr2vpz_pow_wm_le (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (N : ℕ) (es : List ℕ)
    {a : ℕ} (hBt : (sr2lvkpGd L W N es).Bt ≤ a * (Nat.log2 N + 1)) :
    2 ^ sr2vpeWm L W N es ≤ 4 * 2 ^ a * (Nat.log2 N + 1) ^ a := by
  have h := sr2vpz_wm_le L W N es hBt
  have h2 : 2 ^ Nat.log2 (Nat.log2 N) ≤ Nat.log2 N + 1 :=
    by
      rcases Nat.eq_zero_or_pos (Nat.log2 N) with h0 | h0
      · rw [h0]; simp
      · exact (Nat.log2_self_le h0.ne').trans (Nat.le_succ _)
  calc 2 ^ sr2vpeWm L W N es ≤ 2 ^ (a * (Nat.log2 (Nat.log2 N) + 1) + 2) :=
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
# W16(a) affine kind RAM, class tests: a polynomial need (`ModSr2LayAffineKindRamQNXn`)

Prefix `sr2lakqnx`. A need `⟨F(N) (r j w + 2), F(N) (r j w + 2) + G(N), 21⟩` with `F`, `G` polynomial
in `N` is polynomial in the parameters `[N, r, i, j, w]`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2lakqnx_poly_need {F G : ℕ → ℕ} (hF : Sr2lakrvPB F) (hG : Sr2lakrvPB G)
    {need : List ℕ → Need}
    (he : ∀ ps, need ps = ⟨F (ps.getD 0 0) * (ps.getD 1 0 * ps.getD 3 0 * ps.getD 4 0 + 2),
      F (ps.getD 0 0) * (ps.getD 1 0 * ps.getD 3 0 * ps.getD 4 0 + 2) + G (ps.getD 0 0), 21⟩) :
    PolyNeedN need := by
  obtain ⟨A, e, hA⟩ := hF
  obtain ⟨B, d, hB⟩ := hG
  refine ⟨2 * A + B + 21, e + d + 3, fun ps => ?_⟩
  set PP := (ps.map (· + 1)).prod with hPP
  have hpos : 1 ≤ PP := List.one_le_prod_of_one_le (by simp)
  have h0 := sr2lakrv_getD_le_prod ps 0
  have h1 := sr2lakrv_getD_le_prod ps 1
  have h3 := sr2lakrv_getD_le_prod ps 3
  have h4 := sr2lakrv_getD_le_prod ps 4
  have hs : 2 * A + B + 21 ≤ 2 ^ (2 * A + B + 21) := Nat.lt_two_pow_self.le
  set N := ps.getD 0 0
  set r := ps.getD 1 0
  set j := ps.getD 3 0
  set w := ps.getD 4 0
  have hp1 : (N + 1) ^ e ≤ PP ^ e := Nat.pow_le_pow_left h0 e
  have hp2 : (N + 1) ^ d ≤ PP ^ d := Nat.pow_le_pow_left h0 d
  have hrjw : r * j * w + 2 ≤ 2 * PP ^ 3 := by
    have : (r + 1) * (j + 1) * (w + 1) ≤ PP * PP * PP :=
      Nat.mul_le_mul (Nat.mul_le_mul h1 h3) h4
    have e1 : r * j * w + 2 ≤ 2 * ((r + 1) * (j + 1) * (w + 1)) := by nlinarith [Nat.zero_le (r * j * w), Nat.zero_le (r * j), Nat.zero_le (r * w), Nat.zero_le (j * w), Nat.zero_le r, Nat.zero_le j, Nat.zero_le w]
    calc _ ≤ _ := e1
      _ ≤ 2 * (PP * PP * PP) := Nat.mul_le_mul_left _ this
      _ = 2 * PP ^ 3 := by ring
  have hw : F N * (r * j * w + 2) ≤ (2 * A) * PP ^ (e + 3) := by
    calc F N * (r * j * w + 2) ≤ (A * (N + 1) ^ e) * (2 * PP ^ 3) := Nat.mul_le_mul (hA N) hrjw
      _ ≤ (A * PP ^ e) * (2 * PP ^ 3) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp1)
      _ = (2 * A) * PP ^ (e + 3) := by ring
  have hc : G N ≤ B * PP ^ (e + d + 3) := by
    calc G N ≤ B * (N + 1) ^ d := hB N
      _ ≤ B * PP ^ d := Nat.mul_le_mul_left _ hp2
      _ ≤ B * PP ^ (e + d + 3) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (by omega))
  have hk : PP ^ (e + 3) ≤ PP ^ (e + d + 3) := Nat.pow_le_pow_right hpos (by omega)
  have hk0 : 1 ≤ PP ^ (e + d + 3) := Nat.one_le_pow _ _ hpos
  rw [he ps]
  simp only [polyBound]
  have m1 : (2 * A) * PP ^ (e + 3) ≤ (2 * A) * PP ^ (e + d + 3) := Nat.mul_le_mul_left _ hk
  have m2 : (2 * A + B + 21) * PP ^ (e + d + 3) ≤
      2 ^ (2 * A + B + 21) * PP ^ (e + d + 3) := Nat.mul_le_mul_right _ hs
  change F N * (r * j * w + 2) ≤ 2 ^ (2 * A + B + 21) * PP ^ (e + d + 3) ∧
    F N * (r * j * w + 2) + G N ≤ 2 ^ (2 * A + B + 21) * PP ^ (e + d + 3) ∧
    21 ≤ 2 ^ (2 * A + B + 21) * PP ^ (e + d + 3)
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

end APSPResearch.Modular.SharedRows
end
end

section

@[expose] public section


/-!
# Projected wFrame fit, part E: the menu index (`ModSr2LayVisKindProjRamFrFitE`)

Prefix `sr2lvkpaff`. `sr2lvkpaff_hie`: the menu entry sits at the stored index (for
`log₂ N` large: hypothesis `hN` of `sr2lvkprf_ent`).
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lvkpaff_hie {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {W : Fin L.nb → Sr2VisWord} (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es))
    (hN : ((sr2lvkdK L W * sr2lvkpMB L W : ℕ) : ℝ) ≤ (sr2LSlack : ℝ) * (Nat.log2 N : ℕ)) :
    (sr2lvkpMenu L W)[sr2lvkprpIe L W η N es]? = some (sr2lvkpEnt L W η N es) := by
  classical
  have h := sr2lvkprf_ent hL hW hη hdom hN
  unfold sr2lvkprpIe
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 h)]
  simp

end APSPResearch.Modular.SharedRows

end
end

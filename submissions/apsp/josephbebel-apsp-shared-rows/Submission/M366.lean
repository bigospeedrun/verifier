module

public import Submission.M10
public import Submission.M11
public import Submission.M164
public import Submission.M356
public import Submission.M364
public import Submission.M365
public import Submission.M39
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
# Hub planner core, stage F, part K: key emission (`ModSr2Hub2PlanQCoreFRamKKey`)

Prefix `sr2h2qcfke`. Args `[0 CSA, 1 nCs, 2 BR, 3 LO, 4 OB, 5 nSub, 6 KO, 7 tau, 8 cc, 9 nCh]`,
counter `10`. For each chunk `cr < nCh` of `BR` packed rows (counts `Cs` at `CSA`), if the window
has a layer, emit `(tau, tag, cr, cc)` (4 words at `KO + 4 k`), where `tag = OB[R.1 * nSub + R.2]`
of the first layer of the window (the layers at `LO`, 4 words each). Returns the number of keys.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The window sum of chunk `cr`. -/
def sr2h2qcfkeWin (Cs : List ℕ) (BR cr : ℕ) : ℕ := ((Cs.drop (cr * BR)).take BR).sum

/-- The layers before chunk `cr`. -/
def sr2h2qcfkePre (Cs : List ℕ) (BR cr : ℕ) : ℕ := (Cs.take (cr * BR)).sum

/-- The emitted words of one chunk. -/
def sr2h2qcfkeEmit (Cs : List ℕ) (BR : ℕ) (tg : ℕ → ℕ) (τ cc cr : ℕ) : List ℕ :=
  if sr2h2qcfkeWin Cs BR cr = 0 then [] else [τ, tg (sr2h2qcfkePre Cs BR cr), cr, cc]

/-- The emitted words of the first `n` chunks. -/
def sr2h2qcfkeWords (Cs : List ℕ) (BR : ℕ) (tg : ℕ → ℕ) (τ cc : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => sr2h2qcfkeWords Cs BR tg τ cc n ++ sr2h2qcfkeEmit Cs BR tg τ cc n

/-- Locals. -/
def sr2h2qcfkeL (CSA nCs BR LO OB nSub KO τ cc nCh cr pre kp s lo w i t : ℕ) : List ℤ :=
  [(CSA : ℤ), nCs, BR, LO, OB, nSub, KO, τ, cc, nCh, cr, pre, kp, s, lo, w, i, t]

/-- The inner window sum. -/
def sr2h2qcfkeInner : Stmt :=
  Stmt.for 16 (v 15) (.set 13 (v 13 +' M (v 0 +' v 14 +' v 16)))

/-- The window bounds of one chunk: `lo = cr * BR` (local 14), `w = min BR (nCs - lo)` (15). -/
def sr2h2qcfkeHead : Stmt :=
  .set 14 (v 10 *' v 2) ;; .set 15 (v 1 -' v 14) ;;
  .ite (v 2 <' v 15) (.set 15 (v 2)) .skip

/-- Emitting one key. -/
def sr2h2qcfkeEmS : Stmt :=
  .set 17 (M (v 4 +' M (v 3 +' v 11 *' k 4) *' v 5 +' M (v 3 +' v 11 *' k 4 +' k 1))) ;;
  .store (v 6 +' v 12 *' k 4) (v 7) ;; .store (v 6 +' v 12 *' k 4 +' k 1) (v 17) ;;
  .store (v 6 +' v 12 *' k 4 +' k 2) (v 10) ;; .store (v 6 +' v 12 *' k 4 +' k 3) (v 8) ;;
  .set 12 (v 12 +' k 1)

/-- The rest of one chunk. -/
def sr2h2qcfkeTail : Stmt :=
  .set 13 (k 0) ;; sr2h2qcfkeInner ;;
  .ite (v 13 =' k 0) .skip sr2h2qcfkeEmS ;;
  .set 11 (v 11 +' v 13)

/-- One chunk. -/
def sr2h2qcfkeRound : Stmt := sr2h2qcfkeHead ;; sr2h2qcfkeTail

/-- The key emission. -/
def sr2h2qcfkeBody : Stmt :=
  .set 11 (k 0) ;; .set 12 (k 0) ;;
  Stmt.for 10 (v 9) sr2h2qcfkeRound ;;
  .set 0 (v 12)

theorem sr2h2qcfke_win_pre (Cs : List ℕ) (BR cr : ℕ) :
    sr2h2qcfkePre Cs BR (cr + 1) = sr2h2qcfkePre Cs BR cr + sr2h2qcfkeWin Cs BR cr := by
  unfold sr2h2qcfkePre sr2h2qcfkeWin
  rw [show (cr + 1) * BR = cr * BR + BR by ring, List.take_add, List.sum_append]


section Inner
variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The window sum.** -/
theorem sr2h2qcfke_inner_ends {CSA nCs BR LO OB nSub KO τ cc nCh cr pre kp lo i0 t : ℕ}
    {μ : ℕ → ℤ} (W : List ℕ) (hSW : SegN μ (CSA + lo) W)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hsp : CSA + lo + W.length ≤ lim.space) (hW : (W.sum : ℤ) + 1 ≤ lim.word)
    (hn : (W.length : ℤ) + 1 ≤ lim.word) :
    Ends lim P d sr2h2qcfkeInner
      ⟨frame (sr2h2qcfkeL CSA nCs BR LO OB nSub KO τ cc nCh cr pre kp 0 lo W.length i0 t), μ⟩
      (W.length * 20 + 20)
      fun σ' => σ'.loc = frame (sr2h2qcfkeL CSA nCs BR LO OB nSub KO τ cc nCh cr pre kp W.sum lo
        W.length W.length t) ∧ σ'.mem = μ := by
  unfold sr2h2qcfkeInner
  refine sr2h2qcfkl_forVar (fun j σ => σ.loc = frame (sr2h2qcfkeL CSA nCs BR LO OB nSub KO τ cc
      nCh cr pre kp (W.take j).sum lo W.length j t) ∧ σ.mem = μ) W.length (fun _ => 12) ?_ ?_ ?_ ?_
    (by omega) ?_
  · refine ⟨?_, rfl⟩
    simp only [update_frame_setLocal, sr2h2qcfkeL, setLocal]
    simp
  · rintro j σ hj h16 ⟨hl, hm⟩
    obtain ⟨σl, σm⟩ := σ
    dsimp only at hl hm h16
    subst hl; subst hm
    have hr : σm (CSA + lo + j) = (W.getD j 0 : ℕ) := hSW.read hj
    have hpart : ((W.take (j + 1)).sum : ℤ) = (W.take j).sum + (W.getD j 0 : ℕ) := by
      rw [List.sum_take_succ _ _ hj]; push_cast
      rw [List.getD_eq_getElem _ _ hj]
    have hs1 : W.sum = (W.take (j + 1)).sum + (W.drop (j + 1)).sum := by
      rw [← List.sum_append, List.take_append_drop]
    have hs1' : ((W.take (j + 1)).sum : ℤ) ≤ W.sum := by
      have : (W.take (j + 1)).sum ≤ W.sum := by omega
      exact_mod_cast this
    have hs2 : (W.take j).sum ≤ (W.take (j + 1)).sum := by
      rw [List.sum_take_succ _ _ hj]; omega
    have hadr : ((CSA : ℤ) + lo + j).toNat = CSA + lo + j := by omega
    have hr' : σm (((CSA : ℤ) + lo + j).toNat) = (W.getD j 0 : ℕ) := by rw [hadr]; exact hr
    have hnn : (0 : ℤ) ≤ (W.take j).sum := by positivity
    have hnn2 : (0 : ℤ) ≤ (W.getD j 0 : ℕ) := by positivity
    unfold sr2h2qcfkeL
    clear hr hs1 hSW
    generalize (W.take j).sum = sj at *
    generalize (W.take (j + 1)).sum = sj1 at *
    generalize W.getD j 0 = wj at *
    generalize W.sum = Ws at *
    light_set (sj1 : ℤ) using hr', hpart
    refine ⟨by simp [frame], ?_, rfl⟩
    rw [update_frame_setLocal]
    simp [setLocal]
  · rintro σ h16 ⟨hl, hm⟩
    refine ⟨?_, hm⟩
    rw [hl, List.take_length]
  · rintro j σ hj h16 ⟨hl, hm⟩
    have h15 : σ.loc 15 = (W.length : ℤ) := by rw [hl]; simp [sr2h2qcfkeL, frame]
    simp [Expr.Safe, Expr.val, h15]
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    omega

end Inner


/-- The number of keys among the first `n` chunks. -/
def sr2h2qcfkeKp (Cs : List ℕ) (BR : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sr2h2qcfkeKp Cs BR n + (if sr2h2qcfkeWin Cs BR n = 0 then 0 else 1)

theorem sr2h2qcfke_words_len (Cs : List ℕ) (BR : ℕ) (tg : ℕ → ℕ) (τ cc : ℕ) (n : ℕ) :
    (sr2h2qcfkeWords Cs BR tg τ cc n).length = 4 * sr2h2qcfkeKp Cs BR n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sr2h2qcfkeWords, sr2h2qcfkeKp, List.length_append, ih, sr2h2qcfkeEmit]
    split_ifs <;> simp <;> omega

theorem sr2h2qcfke_kp_le (Cs : List ℕ) (BR n : ℕ) : sr2h2qcfkeKp Cs BR n ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sr2h2qcfkeKp]; split_ifs <;> omega

/-- Layout and data of the key emission. -/
structure Sr2h2qcfkeP (lim : Limits) where
  CSA : ℕ
  BR : ℕ
  LO : ℕ
  OB : ℕ
  nSub : ℕ
  KO : ℕ
  τ : ℕ
  cc : ℕ
  Cs : List ℕ
  tg : ℕ → ℕ
  lw0 : ℕ → ℕ
  lw1 : ℕ → ℕ
  μ0 : ℕ → ℤ

namespace Sr2h2qcfkeP
variable {lim : Limits} (q : Sr2h2qcfkeP lim)

/-- The number of chunks. -/
def nCh : ℕ := (q.Cs.length + q.BR - 1) / q.BR

/-- Facts about the memory and the layout. -/
structure Ok : Prop where
  sw : (lim.space : ℤ) ≤ lim.word
  c100 : (100 : ℤ) ≤ lim.word
  BR_pos : 0 < q.BR
  mCs : SegN q.μ0 q.CSA q.Cs
  mLw : ∀ t < q.Cs.sum, q.μ0 (q.LO + 4 * t) = (q.lw0 t : ℤ) ∧ q.μ0 (q.LO + 4 * t + 1) = (q.lw1 t : ℤ)
  mTg : ∀ t < q.Cs.sum, q.μ0 (q.OB + q.lw0 t * q.nSub + q.lw1 t) = (q.tg t : ℤ)
  spCs : q.CSA + q.Cs.length ≤ lim.space
  spKO : q.KO + 4 * q.nCh ≤ lim.space
  spLO : ∀ t < q.Cs.sum, q.LO + 4 * t + 1 < lim.space
  spOB : ∀ t < q.Cs.sum, q.OB + q.lw0 t * q.nSub + q.lw1 t < lim.space
  dCs : q.KO + 4 * q.nCh ≤ q.CSA ∨ q.CSA + q.Cs.length ≤ q.KO
  dLO : ∀ t < q.Cs.sum, q.KO + 4 * q.nCh ≤ q.LO + 4 * t ∨ q.LO + 4 * t + 1 < q.KO
  dOB : ∀ t < q.Cs.sum, q.KO + 4 * q.nCh ≤ q.OB + q.lw0 t * q.nSub + q.lw1 t ∨
    q.OB + q.lw0 t * q.nSub + q.lw1 t < q.KO
  hW : q.Cs.sum + q.Cs.length + 5 * q.nCh + q.τ + q.cc + 20 ≤ lim.word
  hT : ∀ t < q.Cs.sum, (q.tg t : ℤ) ≤ lim.word
  hAd : ∀ t < q.Cs.sum, ((q.OB + q.lw0 t * q.nSub + q.lw1 t : ℕ) : ℤ) ≤ lim.word
  hBRw : (q.BR : ℤ) + 1 ≤ lim.word

/-- The loop invariant before chunk `cr`. -/
def I (cr : ℕ) (σ : State) : Prop :=
  ∃ s0 lo0 w0 i0 t0 : ℕ, σ.loc = frame (sr2h2qcfkeL q.CSA q.Cs.length q.BR q.LO q.OB q.nSub q.KO
      q.τ q.cc q.nCh cr (sr2h2qcfkePre q.Cs q.BR cr) (sr2h2qcfkeKp q.Cs q.BR cr) s0 lo0 w0 i0 t0) ∧
    SegN σ.mem q.KO (sr2h2qcfkeWords q.Cs q.BR q.tg q.τ q.cc cr) ∧
    ∀ a, (a < q.KO ∨ q.KO + 4 * q.nCh ≤ a) → σ.mem a = q.μ0 a

end Sr2h2qcfkeP


/-- The window of chunk `cr`, as a list. -/
def sr2h2qcfkeWinL (Cs : List ℕ) (BR cr : ℕ) : List ℕ := (Cs.drop (cr * BR)).take BR

theorem sr2h2qcfke_win_eq (Cs : List ℕ) (BR cr : ℕ) :
    sr2h2qcfkeWin Cs BR cr = (sr2h2qcfkeWinL Cs BR cr).sum := rfl

theorem sr2h2qcfke_winL_len (Cs : List ℕ) (BR cr : ℕ) :
    (sr2h2qcfkeWinL Cs BR cr).length = min BR (Cs.length - cr * BR) := by
  simp [sr2h2qcfkeWinL]

theorem sr2h2qcfke_pre_win_le (Cs : List ℕ) (BR cr : ℕ) :
    sr2h2qcfkePre Cs BR cr + sr2h2qcfkeWin Cs BR cr ≤ Cs.sum := by
  rw [← sr2h2qcfke_win_pre]
  unfold sr2h2qcfkePre
  conv_rhs => rw [← List.take_append_drop ((cr + 1) * BR) Cs]
  rw [List.sum_append]; omega

namespace Sr2h2qcfkeP
variable {lim : Limits} (q : Sr2h2qcfkeP lim)

theorem lo_lt (hok : q.Ok) {cr : ℕ} (hcr : cr < q.nCh) : cr * q.BR < q.Cs.length := by
  have h1 : (cr + 1) * q.BR ≤ q.Cs.length + q.BR - 1 := by
    have : cr + 1 ≤ (q.Cs.length + q.BR - 1) / q.BR := hcr
    exact (Nat.le_div_iff_mul_le hok.BR_pos).1 this
  have h2 := hok.BR_pos
  rw [show (cr + 1) * q.BR = cr * q.BR + q.BR by ring] at h1
  omega

end Sr2h2qcfkeP


section Round
variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The window bounds.** -/
theorem sr2h2qcfke_head_ends {CSA nCs BR LO OB nSub KO τ cc nCh cr pre kp s0 lo0 w0 i0 t0 : ℕ}
    {μ : ℕ → ℤ} (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hlo : cr * BR < nCs) (hn : (nCs : ℤ) + 1 ≤ lim.word) (hb : (BR : ℤ) + 1 ≤ lim.word) :
    Ends lim P d sr2h2qcfkeHead
      ⟨frame (sr2h2qcfkeL CSA nCs BR LO OB nSub KO τ cc nCh cr pre kp s0 lo0 w0 i0 t0), μ⟩ 40
      fun σ' => σ'.loc = frame (sr2h2qcfkeL CSA nCs BR LO OB nSub KO τ cc nCh cr pre kp s0
        (cr * BR) (min BR (nCs - cr * BR)) i0 t0) ∧ σ'.mem = μ := by
  unfold sr2h2qcfkeHead sr2h2qcfkeL
  light_set ((cr * BR : ℕ) : ℤ)
  light_set ((nCs - cr * BR : ℕ) : ℤ)
  light_if h1 h2 : (BR : ℤ) < ((nCs - cr * BR : ℕ) : ℤ)
  · light_set (BR : ℤ)
    have : min BR (nCs - cr * BR) = BR := by omega
    rw [this]
    refine ⟨by simp [setLocal], rfl⟩
  · light_skip
    have : min BR (nCs - cr * BR) = nCs - cr * BR := by omega
    rw [this]
    refine ⟨by simp [setLocal], rfl⟩

theorem sr2h2qcfke_segN_congr {μ μ' : ℕ → ℤ} {a : ℕ} {l : List ℕ} (h : SegN μ a l)
    (hs : ∀ i, i < l.length → μ' (a + i) = μ (a + i)) : SegN μ' a l := by
  intro i hi
  have hi' : i < l.length := by simpa using hi
  rw [hs i hi']; exact h i hi

set_option maxHeartbeats 8000000 in
/-- **The emission of one key** (a window with a layer). -/
theorem sr2h2qcfke_emit_ends (q : Sr2h2qcfkeP lim) (hok : q.Ok) {cr : ℕ} (hcr : cr < q.nCh)
    {s0 lo0 w0 i0 t0 : ℕ} {μ : ℕ → ℤ}
    (hSK : SegN μ q.KO (sr2h2qcfkeWords q.Cs q.BR q.tg q.τ q.cc cr))
    (hfr : ∀ a, (a < q.KO ∨ q.KO + 4 * q.nCh ≤ a) → μ a = q.μ0 a)
    (hne : sr2h2qcfkeWin q.Cs q.BR cr ≠ 0) :
    Ends lim P d sr2h2qcfkeEmS
      ⟨frame (sr2h2qcfkeL q.CSA q.Cs.length q.BR q.LO q.OB q.nSub q.KO q.τ q.cc q.nCh cr
        (sr2h2qcfkePre q.Cs q.BR cr) (sr2h2qcfkeKp q.Cs q.BR cr) s0 lo0 w0 i0 t0), μ⟩ 100
      fun σ' => σ'.loc = frame (sr2h2qcfkeL q.CSA q.Cs.length q.BR q.LO q.OB q.nSub q.KO q.τ q.cc
        q.nCh cr (sr2h2qcfkePre q.Cs q.BR cr) (sr2h2qcfkeKp q.Cs q.BR cr + 1) s0 lo0 w0 i0
        (q.tg (sr2h2qcfkePre q.Cs q.BR cr))) ∧
        SegN σ'.mem q.KO (sr2h2qcfkeWords q.Cs q.BR q.tg q.τ q.cc (cr + 1)) ∧
        ∀ a, (a < q.KO ∨ q.KO + 4 * q.nCh ≤ a) → σ'.mem a = q.μ0 a := by
  obtain ⟨hsw, h100, hBR, mCs, mLw, mTg, spCs, spKO, spLO, spOB, dCs, dLO, dOB, hW, hT, hAd, hBRw⟩ := hok
  set pre := sr2h2qcfkePre q.Cs q.BR cr with hpre
  set kp := sr2h2qcfkeKp q.Cs q.BR cr with hkp
  have hpl : pre < q.Cs.sum := by
    have := sr2h2qcfke_pre_win_le q.Cs q.BR cr
    omega
  have hkpl : kp ≤ cr := sr2h2qcfke_kp_le _ _ _
  have hlen := sr2h2qcfke_words_len q.Cs q.BR q.tg q.τ q.cc cr
  obtain ⟨h0, h1⟩ := mLw pre hpl
  have h2 := mTg pre hpl
  have e1 := dLO pre hpl
  have e2 := dOB pre hpl
  have s1 := spLO pre hpl
  have s2 := spOB pre hpl
  have a1 := hAd pre hpl
  have a2 := hT pre hpl
  have hr0 : μ (((q.LO : ℤ) + (pre : ℤ) * 4).toNat) = (q.lw0 pre : ℤ) := by
    rw [hfr _ (by omega)]; rw [show ((q.LO : ℤ) + (pre : ℤ) * 4).toNat = q.LO + 4 * pre by omega]; exact h0
  have hr1 : μ (((q.LO : ℤ) + (pre : ℤ) * 4 + 1).toNat) = (q.lw1 pre : ℤ) := by
    rw [hfr _ (by omega)]; rw [show ((q.LO : ℤ) + (pre : ℤ) * 4 + 1).toNat = q.LO + 4 * pre + 1 by omega]; exact h1
  have hr2 : μ (((q.OB : ℤ) + (q.lw0 pre : ℤ) * (q.nSub : ℤ) + (q.lw1 pre : ℤ)).toNat) =
      (q.tg pre : ℤ) := by
    have e : ((q.OB : ℤ) + (q.lw0 pre : ℤ) * (q.nSub : ℤ) + (q.lw1 pre : ℤ)).toNat =
        q.OB + q.lw0 pre * q.nSub + q.lw1 pre := by
      have : (0 : ℤ) ≤ (q.lw0 pre : ℤ) * (q.nSub : ℤ) := by positivity
      omega
    rw [e, hfr _ (by omega)]; exact h2
  unfold sr2h2qcfkeEmS sr2h2qcfkeL
  light_set (q.tg pre : ℤ) using hr0, hr1, hr2
  have b0 : ((q.KO : ℤ) + (kp : ℤ) * 4).toNat = q.KO + 4 * kp := by omega
  have b1 : ((q.KO : ℤ) + (kp : ℤ) * 4 + 1).toNat = q.KO + 4 * kp + 1 := by omega
  have b2 : ((q.KO : ℤ) + (kp : ℤ) * 4 + 2).toNat = q.KO + 4 * kp + 2 := by omega
  have b3 : ((q.KO : ℤ) + (kp : ℤ) * 4 + 3).toNat = q.KO + 4 * kp + 3 := by omega
  light_store (q.KO + 4 * kp) (q.τ : ℤ) using b0
  light_store (q.KO + 4 * kp + 1) (q.tg pre : ℤ) using b1
  light_store (q.KO + 4 * kp + 2) (cr : ℤ) using b2
  light_store (q.KO + 4 * kp + 3) (q.cc : ℤ) using b3
  light_set ((kp + 1 : ℕ) : ℤ)
  have hw : sr2h2qcfkeWords q.Cs q.BR q.tg q.τ q.cc (cr + 1) =
      sr2h2qcfkeWords q.Cs q.BR q.tg q.τ q.cc cr ++ [q.τ, q.tg pre, cr, q.cc] := by
    simp only [sr2h2qcfkeWords, sr2h2qcfkeEmit, if_neg hne]
    rfl
  refine ⟨by simp [setLocal], ?_, fun a ha => ?_⟩
  · have t1 := hSK.snoc q.τ
    have t2 := t1.snoc (q.tg pre)
    have t3 := t2.snoc cr
    have t4 := t3.snoc q.cc
    rw [hw]
    simpa [hlen, hkp, Nat.add_assoc, List.append_assoc] using t4
  · simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact hfr a ha

set_option maxHeartbeats 8000000 in
/-- **The rest of one chunk.** -/
theorem sr2h2qcfke_tail_ends (q : Sr2h2qcfkeP lim) (hok : q.Ok) {cr : ℕ} (hcr : cr < q.nCh)
    {s0 i0 t0 : ℕ} {μ : ℕ → ℤ}
    (hSK : SegN μ q.KO (sr2h2qcfkeWords q.Cs q.BR q.tg q.τ q.cc cr))
    (hfr : ∀ a, (a < q.KO ∨ q.KO + 4 * q.nCh ≤ a) → μ a = q.μ0 a) :
    Ends lim P d sr2h2qcfkeTail
      ⟨frame (sr2h2qcfkeL q.CSA q.Cs.length q.BR q.LO q.OB q.nSub q.KO q.τ q.cc q.nCh cr
        (sr2h2qcfkePre q.Cs q.BR cr) (sr2h2qcfkeKp q.Cs q.BR cr) s0 (cr * q.BR)
        (sr2h2qcfkeWinL q.Cs q.BR cr).length i0 t0), μ⟩
      (20 * (sr2h2qcfkeWinL q.Cs q.BR cr).length + 200)
      fun σ' => ∃ s lo w i t : ℕ, σ'.loc = frame (sr2h2qcfkeL q.CSA q.Cs.length q.BR q.LO q.OB
        q.nSub q.KO q.τ q.cc q.nCh cr (sr2h2qcfkePre q.Cs q.BR (cr + 1))
        (sr2h2qcfkeKp q.Cs q.BR (cr + 1)) s lo w i t) ∧
        SegN σ'.mem q.KO (sr2h2qcfkeWords q.Cs q.BR q.tg q.τ q.cc (cr + 1)) ∧
        ∀ a, (a < q.KO ∨ q.KO + 4 * q.nCh ≤ a) → σ'.mem a = q.μ0 a := by
  have hok' := hok
  obtain ⟨hsw, h100, hBR, mCs, mLw, mTg, spCs, spKO, spLO, spOB, dCs, dLO, dOB, hW, hT, hAd, hBRw⟩ := hok'
  have hlo := q.lo_lt hok hcr
  set W := sr2h2qcfkeWinL q.Cs q.BR cr with hWd
  have hWl := sr2h2qcfke_winL_len q.Cs q.BR cr
  rw [← hWd] at hWl
  have hWs : W.sum ≤ q.Cs.sum := by
    have := sr2h2qcfke_pre_win_le q.Cs q.BR cr
    rw [sr2h2qcfke_win_eq, ← hWd] at this
    omega
  have hSW : SegN μ (q.CSA + cr * q.BR) W := by
    refine sr2h2qcfke_segN_congr (mCs.drop_take (cr * q.BR) q.BR) fun i hi => ?_
    have hi' : i < W.length := by simpa using hi
    exact hfr (q.CSA + cr * q.BR + i) (by omega)
  have hsp : q.CSA + cr * q.BR + W.length ≤ lim.space := by omega
  have hnn : (W.length : ℤ) + 1 ≤ lim.word := by omega
  have hWw : (W.sum : ℤ) + 1 ≤ lim.word := by
    have : (W.sum : ℤ) ≤ q.Cs.sum := by exact_mod_cast hWs
    omega
  have hinner := sr2h2qcfke_inner_ends (lim := lim) (P := P) (d := d) (CSA := q.CSA)
    (nCs := q.Cs.length) (BR := q.BR) (LO := q.LO) (OB := q.OB) (nSub := q.nSub) (KO := q.KO)
    (τ := q.τ) (cc := q.cc) (nCh := q.nCh) (cr := cr) (pre := sr2h2qcfkePre q.Cs q.BR cr)
    (kp := sr2h2qcfkeKp q.Cs q.BR cr) (lo := cr * q.BR) (i0 := i0) (t := t0) W hSW hsw h100 hsp
    hWw hnn
  unfold sr2h2qcfkeTail
  light_set ((0 : ℕ) : ℤ)
  have e0 : setLocal (sr2h2qcfkeL q.CSA q.Cs.length q.BR q.LO q.OB q.nSub q.KO q.τ q.cc q.nCh cr
      (sr2h2qcfkePre q.Cs q.BR cr) (sr2h2qcfkeKp q.Cs q.BR cr) s0 (cr * q.BR) W.length i0 t0)
      13 ((0 : ℕ) : ℤ) = sr2h2qcfkeL q.CSA q.Cs.length q.BR q.LO q.OB q.nSub q.KO q.τ q.cc q.nCh cr
      (sr2h2qcfkePre q.Cs q.BR cr) (sr2h2qcfkeKp q.Cs q.BR cr) 0 (cr * q.BR) W.length i0 t0 := by
    simp [sr2h2qcfkeL, setLocal]
  rw [e0]
  light_piece hinner with σ ⟨hl, hm⟩
  obtain ⟨σl, σm⟩ := σ
  dsimp only at hl hm
  subst hl; subst hm
  have hWin : sr2h2qcfkeWin q.Cs q.BR cr = W.sum := rfl
  have hpw := sr2h2qcfke_win_pre q.Cs q.BR cr
  have hpl2 := sr2h2qcfke_pre_win_le q.Cs q.BR cr
  have hkp1 : sr2h2qcfkeKp q.Cs q.BR (cr + 1) = sr2h2qcfkeKp q.Cs q.BR cr +
      (if sr2h2qcfkeWin q.Cs q.BR cr = 0 then 0 else 1) := rfl
  have hbw : (List.map (Nat.cast : ℕ → ℤ) W).sum + 1 ≤ lim.word := by
    have := hWw; push_cast at this; exact this
  have hbw0 : (0 : ℤ) ≤ (List.map (Nat.cast : ℕ → ℤ) W).sum :=
    List.sum_nonneg (by simp)
  have ecast : ((W.sum : ℕ) : ℤ) = (List.map (Nat.cast : ℕ → ℤ) W).sum := Nat.cast_list_sum W
  have hpb : ((sr2h2qcfkePre q.Cs q.BR cr : ℕ) : ℤ) + (List.map (Nat.cast : ℕ → ℤ) W).sum + 1 ≤
      lim.word := by
    have h1 : sr2h2qcfkePre q.Cs q.BR cr + W.sum ≤ q.Cs.sum := by omega
    omega
  light_head
  refine Ends.iteIffThen (((W.sum : ℕ) : ℤ) = ((0 : ℕ) : ℤ)) (fun h1 => ?_) (fun h2 => ?_) ?_ ?_
  rotate_left 2
  · simp only [Cond.Safe, Cond.Holds, Expr.Safe, Expr.val, frame]
    simp [sr2h2qcfkeL]
    omega
  · light_time
  all_goals light_assoc
  · have hz : W.sum = 0 := by exact_mod_cast h1
    light_set ((sr2h2qcfkePre q.Cs q.BR cr + W.sum : ℕ) : ℤ) using sr2h2qcfkeL
    refine ⟨W.sum, cr * q.BR, W.length, W.length, t0, ?_, ?_, hfr⟩
    · rw [hpw, hkp1, hWin, if_pos hz]
      simp [sr2h2qcfkeL, setLocal, hz]
    · have : sr2h2qcfkeWords q.Cs q.BR q.tg q.τ q.cc (cr + 1) =
          sr2h2qcfkeWords q.Cs q.BR q.tg q.τ q.cc cr := by
        simp only [sr2h2qcfkeWords, sr2h2qcfkeEmit, hWin, if_pos hz, List.append_nil]
      rw [this]; exact hSK
  · have hnz : W.sum ≠ 0 := by intro h; apply h2; rw [h]
    have hne : sr2h2qcfkeWin q.Cs q.BR cr ≠ 0 := by rw [hWin]; exact hnz
    have hemit := sr2h2qcfke_emit_ends (lim := lim) (P := P) (d := d) q hok hcr
      (s0 := W.sum) (lo0 := cr * q.BR) (w0 := W.length) (i0 := W.length) (t0 := t0) hSK hfr hne
    light_piece hemit with σ ⟨hl, hS, hf⟩
    obtain ⟨σl, σm'⟩ := σ
    dsimp only at hl hS hf
    subst hl
    light_set ((sr2h2qcfkePre q.Cs q.BR cr + W.sum : ℕ) : ℤ) using sr2h2qcfkeL
    refine ⟨W.sum, cr * q.BR, W.length, W.length, q.tg (sr2h2qcfkePre q.Cs q.BR cr), ?_, hS, hf⟩
    rw [hpw, hkp1, hWin, if_neg hnz]
    simp [sr2h2qcfkeL, setLocal]

set_option maxHeartbeats 8000000 in
/-- **One chunk.** -/
theorem sr2h2qcfke_round_ends (q : Sr2h2qcfkeP lim) (hok : q.Ok) {cr : ℕ} (hcr : cr < q.nCh)
    {σ : State} (hI : q.I cr σ) :
    Ends lim P d sr2h2qcfkeRound σ (20 * (sr2h2qcfkeWinL q.Cs q.BR cr).length + 300) fun σ' =>
      σ'.loc 10 = cr ∧
        q.I (cr + 1) { σ' with loc := Function.update σ'.loc 10 ((cr : ℤ) + 1) } := by
  obtain ⟨s0, lo0, w0, i0, t0, hl, hSK, hfr⟩ := hI
  obtain ⟨σl, σm⟩ := σ
  dsimp only at hl hSK hfr
  subst hl
  have hlo := q.lo_lt hok hcr
  have hok' := hok
  obtain ⟨hsw, h100, hBR, mCs, mLw, mTg, spCs, spKO, spLO, spOB, dCs, dLO, dOB, hW, hT, hAd, hBRw⟩ := hok'
  have hWl := sr2h2qcfke_winL_len q.Cs q.BR cr
  have hhead := sr2h2qcfke_head_ends (lim := lim) (P := P) (d := d) (CSA := q.CSA)
    (nCs := q.Cs.length) (BR := q.BR) (LO := q.LO) (OB := q.OB) (nSub := q.nSub) (KO := q.KO)
    (τ := q.τ) (cc := q.cc) (nCh := q.nCh) (cr := cr) (pre := sr2h2qcfkePre q.Cs q.BR cr)
    (kp := sr2h2qcfkeKp q.Cs q.BR cr) (s0 := s0) (lo0 := lo0) (w0 := w0) (i0 := i0) (t0 := t0)
    (μ := σm) hsw h100 hlo (by omega) hBRw
  unfold sr2h2qcfkeRound
  light_piece hhead with σ ⟨hl, hm⟩
  obtain ⟨σl', σm'⟩ := σ
  dsimp only at hl hm
  subst hl; subst hm
  rw [← hWl] at *
  have htail := sr2h2qcfke_tail_ends (lim := lim) (P := P) (d := d) q hok hcr (s0 := s0)
    (i0 := i0) (t0 := t0) hSK hfr
  light_piece htail with σ ⟨s, lo, w, i, t, hl, hS, hf⟩
  obtain ⟨σl, σm⟩ := σ
  dsimp only at hl hS hf
  subst hl
  refine ⟨by simp [frame, sr2h2qcfkeL], s, lo, w, i, t, ?_, hS, hf⟩
  rw [update_frame_setLocal]
  simp [sr2h2qcfkeL, setLocal]

theorem sr2h2qcfke_sum_wl (Cs : List ℕ) (BR : ℕ) (n : ℕ) :
    ∑ cr ∈ Finset.range n, (sr2h2qcfkeWinL Cs BR cr).length = min (n * BR) Cs.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, sr2h2qcfke_winL_len, show (n + 1) * BR = n * BR + BR by ring]
    omega

theorem sr2h2qcfke_sum_wl_nch (q : Sr2h2qcfkeP lim) (hok : q.Ok) :
    ∑ cr ∈ Finset.range q.nCh, (sr2h2qcfkeWinL q.Cs q.BR cr).length = q.Cs.length := by
  rw [sr2h2qcfke_sum_wl]
  have : q.Cs.length ≤ q.nCh * q.BR := by
    have h1 := Nat.div_add_mod (q.Cs.length + q.BR - 1) q.BR
    have h2 := Nat.mod_lt (q.Cs.length + q.BR - 1) hok.BR_pos
    have h3 : q.nCh = (q.Cs.length + q.BR - 1) / q.BR := rfl
    rw [← h3] at h1
    rw [show q.BR * q.nCh = q.nCh * q.BR by ring] at h1
    omega
  omega

set_option maxHeartbeats 8000000 in
/-- **The key emission.** -/
theorem sr2h2qcfke_meets (q : Sr2h2qcfkeP lim) (hok : q.Ok) {pi : ℕ}
    (hp : P[pi]? = some sr2h2qcfkeBody) :
    Meets lim P pi d [(q.CSA : ℤ), q.Cs.length, q.BR, q.LO, q.OB, q.nSub, q.KO, q.τ, q.cc, q.nCh]
      q.μ0 (20 * q.Cs.length + 310 * q.nCh + 50) fun r μ' =>
      r = (sr2h2qcfkeKp q.Cs q.BR q.nCh : ℤ) ∧
        SegN μ' q.KO (sr2h2qcfkeWords q.Cs q.BR q.tg q.τ q.cc q.nCh) ∧
        ∀ a, (a < q.KO ∨ q.KO + 4 * q.nCh ≤ a) → μ' a = q.μ0 a := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfkeBody
  have hok' := hok
  obtain ⟨hsw, h100, hBR, mCs, mLw, mTg, spCs, spKO, spLO, spOB, dCs, dLO, dOB, hW, hT, hAd, hBRw⟩ :=
    hok'
  light_set ((0 : ℕ) : ℤ)
  light_set ((0 : ℕ) : ℤ)
  have hloop : Ends lim P d (Stmt.for 10 (v 9) sr2h2qcfkeRound)
      ⟨frame (setLocal (setLocal [(q.CSA : ℤ), q.Cs.length, q.BR, q.LO, q.OB, q.nSub, q.KO, q.τ,
        q.cc, q.nCh] 11 ((0 : ℕ) : ℤ)) 12 ((0 : ℕ) : ℤ)), q.μ0⟩
      (20 * q.Cs.length + 308 * q.nCh + 6)
      (fun σ => q.I q.nCh σ ∧ σ.loc 10 = q.nCh) := by
    refine sr2h2qcfkl_forVar (fun j σ => q.I j σ) q.nCh
      (fun j => 20 * (sr2h2qcfkeWinL q.Cs q.BR j).length + 300) ?_ ?_ ?_ ?_ (by omega) ?_
    rotate_left 4
    · have hs := sr2h2qcfke_sum_wl_nch q hok
      have e : ∑ j ∈ Finset.range q.nCh, ((v 9).cost + (20 * (sr2h2qcfkeWinL q.Cs q.BR j).length +
          300) + 7) = ∑ j ∈ Finset.range q.nCh, (20 * (sr2h2qcfkeWinL q.Cs q.BR j).length + 308) :=
        Finset.sum_congr rfl fun j _ => by simp only [Expr.cost]; omega
      rw [e, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
      omega
    · refine ⟨0, 0, 0, 0, 0, ?_, ?_, fun _ _ => rfl⟩
      · rw [update_frame_setLocal]
        have e : sr2h2qcfkeL q.CSA q.Cs.length q.BR q.LO q.OB q.nSub q.KO q.τ q.cc q.nCh 0
            (sr2h2qcfkePre q.Cs q.BR 0) (sr2h2qcfkeKp q.Cs q.BR 0) 0 0 0 0 0 =
            setLocal (setLocal (setLocal [(q.CSA : ℤ), q.Cs.length, q.BR, q.LO, q.OB, q.nSub,
              q.KO, q.τ, q.cc, q.nCh] 11 ((0 : ℕ) : ℤ)) 12 ((0 : ℕ) : ℤ)) 10 ((0 : ℕ) : ℤ) ++
              List.replicate 5 0 := by
          simp [sr2h2qcfkeL, setLocal, sr2h2qcfkePre, sr2h2qcfkeKp]
        rw [e, frame_append_zeros]
        rfl
      · show SegN _ _ []
        intro i hi; simp at hi
    · rintro j σ hj h10 hI
      exact sr2h2qcfke_round_ends q hok hj hI
    · rintro σ h10 hI
      exact ⟨hI, h10⟩
    · rintro j σ hj h10 hI
      obtain ⟨s0, lo0, w0, i0, t0, hl, -⟩ := hI
      have h9 : σ.loc 9 = (q.nCh : ℤ) := by rw [hl]; simp [sr2h2qcfkeL, frame]
      simp [Expr.Safe, Expr.val, h9]
  light_piece hloop with σ ⟨hI, h10⟩
  obtain ⟨σl, σm⟩ := σ
  obtain ⟨s0, lo0, w0, i0, t0, hl, hS, hf⟩ := hI
  dsimp only at hl hS hf
  subst hl
  light_set ((sr2h2qcfkeKp q.Cs q.BR q.nCh : ℕ) : ℤ) using sr2h2qcfkeL
  refine ⟨rfl, hS, hf⟩

end Round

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
# Hub planner core, stage F, part K: the 6-word key records (`ModSr2Hub2PlanQCoreFRamKFin`)

Prefix `sr2h2qcfkx`. Args `[0 KO, 1 nk, 2 KEYS, 3 pb, 4 BR, 5 nCs]`, counter `6`. From the 4-word key
records `(tau, b, cr, cc)` at `KO + 4 i` writes `(tau, b, cr, cc, pb + cr BR, min BR (nCs - cr BR))` at
`KEYS + 6 i`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The 6-word key records. -/
def sr2h2qcfkxBody : Stmt :=
  Stmt.for 6 (v 1)
    (.set 10 (M (v 0 +' v 6 *' k 4)) ;; .set 11 (M (v 0 +' v 6 *' k 4 +' k 1)) ;;
      .set 7 (M (v 0 +' v 6 *' k 4 +' k 2)) ;; .set 12 (M (v 0 +' v 6 *' k 4 +' k 3)) ;;
      .set 8 (v 7 *' v 4) ;; .set 9 (v 5 -' v 8) ;;
      .ite (v 4 <' v 9) (.set 9 (v 4)) .skip ;;
      .store (v 2 +' v 6 *' k 6) (v 10) ;; .store (v 2 +' v 6 *' k 6 +' k 1) (v 11) ;;
      .store (v 2 +' v 6 *' k 6 +' k 2) (v 7) ;; .store (v 2 +' v 6 *' k 6 +' k 3) (v 12) ;;
      .store (v 2 +' v 6 *' k 6 +' k 4) (v 3 +' v 8) ;; .store (v 2 +' v 6 *' k 6 +' k 5) (v 9)) ;;
  .set 0 (k 0)

section Run
variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
/-- **The 6-word key records.** -/
theorem sr2h2qcfkx_meets {KO nk KEYS pb BR nCs : ℕ} (kw : ℕ → ℕ → ℕ)
    {μ0 : ℕ → ℤ} {pi : ℕ}
    (hp : P[pi]? = some sr2h2qcfkxBody) (hsw : (lim.space : ℤ) ≤ lim.word)
    (h100 : (100 : ℤ) ≤ lim.word)
    (hKO : ∀ i < nk, ∀ t < 4, μ0 (KO + 4 * i + t) = (kw i t : ℕ))
    (hkw : ∀ i < nk, ∀ t < 4, (kw i t : ℤ) ≤ lim.word)
    (hcrb : ∀ i < nk, kw i 2 * BR ≤ nCs)
    (hspK : KO + 4 * nk ≤ lim.space) (hspE : KEYS + 6 * nk ≤ lim.space)
    (hd : KEYS + 6 * nk ≤ KO ∨ KO + 4 * nk ≤ KEYS)
    (hw : nk + pb + BR + nCs + 7 ≤ lim.word) :
    Meets lim P pi d [(KO : ℤ), nk, KEYS, pb, BR, nCs] μ0 (220 * nk + 60) fun r μ' =>
      r = 0 ∧ (∀ i < nk, μ' (KEYS + 6 * i) = (kw i 0 : ℕ) ∧ μ' (KEYS + 6 * i + 1) = (kw i 1 : ℕ) ∧
        μ' (KEYS + 6 * i + 2) = (kw i 2 : ℕ) ∧ μ' (KEYS + 6 * i + 3) = (kw i 3 : ℕ) ∧
        μ' (KEYS + 6 * i + 4) = ((pb + kw i 2 * BR : ℕ) : ℤ) ∧
        μ' (KEYS + 6 * i + 5) = ((min BR (nCs - kw i 2 * BR) : ℕ) : ℤ)) ∧
        ∀ a, (a < KEYS ∨ KEYS + 6 * nk ≤ a) → μ' a = μ0 a := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfkxBody
  have hloop : Ends lim P d (Stmt.for 6 (v 1)
    (.set 10 (M (v 0 +' v 6 *' k 4)) ;; .set 11 (M (v 0 +' v 6 *' k 4 +' k 1)) ;;
      .set 7 (M (v 0 +' v 6 *' k 4 +' k 2)) ;; .set 12 (M (v 0 +' v 6 *' k 4 +' k 3)) ;;
      .set 8 (v 7 *' v 4) ;; .set 9 (v 5 -' v 8) ;;
      .ite (v 4 <' v 9) (.set 9 (v 4)) .skip ;;
      .store (v 2 +' v 6 *' k 6) (v 10) ;; .store (v 2 +' v 6 *' k 6 +' k 1) (v 11) ;;
      .store (v 2 +' v 6 *' k 6 +' k 2) (v 7) ;; .store (v 2 +' v 6 *' k 6 +' k 3) (v 12) ;;
      .store (v 2 +' v 6 *' k 6 +' k 4) (v 3 +' v 8) ;; .store (v 2 +' v 6 *' k 6 +' k 5) (v 9)))
      ⟨frame [(KO : ℤ), nk, KEYS, pb, BR, nCs], μ0⟩ (220 * nk + 50)
      (fun σ => (∃ x7 x8 x9 x10 x11 x12 : ℤ, σ.loc = frame [(KO : ℤ), nk, KEYS, pb, BR, nCs, nk,
          x7, x8, x9, x10, x11, x12]) ∧
        (∀ i < nk, σ.mem (KEYS + 6 * i) = (kw i 0 : ℕ) ∧ σ.mem (KEYS + 6 * i + 1) = (kw i 1 : ℕ) ∧
          σ.mem (KEYS + 6 * i + 2) = (kw i 2 : ℕ) ∧ σ.mem (KEYS + 6 * i + 3) = (kw i 3 : ℕ) ∧
          σ.mem (KEYS + 6 * i + 4) = ((pb + kw i 2 * BR : ℕ) : ℤ) ∧
          σ.mem (KEYS + 6 * i + 5) = ((min BR (nCs - kw i 2 * BR) : ℕ) : ℤ)) ∧
        ∀ a, (a < KEYS ∨ KEYS + 6 * nk ≤ a) → σ.mem a = μ0 a) := by
    refine sr2h2qcfkl_forVar (fun j σ => (∃ x7 x8 x9 x10 x11 x12 : ℤ, σ.loc = frame [(KO : ℤ), nk, KEYS,
          pb, BR, nCs, j, x7, x8, x9, x10, x11, x12]) ∧
        (∀ i < j, σ.mem (KEYS + 6 * i) = (kw i 0 : ℕ) ∧ σ.mem (KEYS + 6 * i + 1) = (kw i 1 : ℕ) ∧
          σ.mem (KEYS + 6 * i + 2) = (kw i 2 : ℕ) ∧ σ.mem (KEYS + 6 * i + 3) = (kw i 3 : ℕ) ∧
          σ.mem (KEYS + 6 * i + 4) = ((pb + kw i 2 * BR : ℕ) : ℤ) ∧
          σ.mem (KEYS + 6 * i + 5) = ((min BR (nCs - kw i 2 * BR) : ℕ) : ℤ)) ∧
        ∀ a, (a < KEYS ∨ KEYS + 6 * j ≤ a) → σ.mem a = μ0 a) nk (fun _ => 210)
      ?_ ?_ ?_ ?_ (by omega) ?_
    rotate_left 4
    · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
      omega
    · refine ⟨⟨0, 0, 0, 0, 0, 0, ?_⟩, fun i hi => absurd hi (by omega), fun a _ => rfl⟩
      funext x
      simp only [update_frame_setLocal, setLocal, frame]
      by_cases hx : x < 13
      · interval_cases x <;> simp
      · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    · rintro j σ hj h6 ⟨⟨x7, x8, x9, x10, x11, x12, hl⟩, hr, hf⟩
      obtain ⟨σl, σm⟩ := σ
      dsimp only at hl hr hf h6
      subst hl
      have hrd : ∀ t < 4, σm (KO + 4 * j + t) = (kw j t : ℕ) := fun t ht => by
        rw [hf _ (by omega)]; exact hKO j hj t ht
      have hl0 : ((KO : ℤ) + (j : ℤ) * 4).toNat = KO + 4 * j := by omega
      have hl1 : ((KO : ℤ) + (j : ℤ) * 4 + 1).toNat = KO + 4 * j + 1 := by omega
      have hl2 : ((KO : ℤ) + (j : ℤ) * 4 + 2).toNat = KO + 4 * j + 2 := by omega
      have hl3 : ((KO : ℤ) + (j : ℤ) * 4 + 3).toNat = KO + 4 * j + 3 := by omega
      have r0 : σm (((KO : ℤ) + (j : ℤ) * 4).toNat) = (kw j 0 : ℕ) := by rw [hl0]; exact hrd 0 (by omega)
      have r1 : σm (((KO : ℤ) + (j : ℤ) * 4 + 1).toNat) = (kw j 1 : ℕ) := by rw [hl1]; exact hrd 1 (by omega)
      have r2 : σm (((KO : ℤ) + (j : ℤ) * 4 + 2).toNat) = (kw j 2 : ℕ) := by rw [hl2]; exact hrd 2 (by omega)
      have r3 : σm (((KO : ℤ) + (j : ℤ) * 4 + 3).toNat) = (kw j 3 : ℕ) := by rw [hl3]; exact hrd 3 (by omega)
      have hb0 := hkw j hj 0 (by omega)
      have hb1 := hkw j hj 1 (by omega)
      have hb2 := hkw j hj 2 (by omega)
      have hb3 := hkw j hj 3 (by omega)
      have hcb := hcrb j hj
      obtain ⟨cr, hcr⟩ : ∃ cr, kw j 2 = cr := ⟨_, rfl⟩
      rw [hcr] at r2 hb2 hcb
      light_set ((kw j 0 : ℕ) : ℤ) using r0
      light_set ((kw j 1 : ℕ) : ℤ) using r1
      light_set ((cr : ℕ) : ℤ) using r2
      light_set ((kw j 3 : ℕ) : ℤ) using r3
      light_set ((cr * BR : ℕ) : ℤ)
      light_set ((nCs - cr * BR : ℕ) : ℤ)
      light_if h1 h2 : (BR : ℤ) < ((nCs - cr * BR : ℕ) : ℤ)
      · light_set (BR : ℤ)
        have hmin : ((min BR (nCs - cr * BR) : ℕ) : ℤ) = (BR : ℤ) := by
          have : min BR (nCs - cr * BR) = BR := by omega
          rw [this]
        have hk0 : ((KEYS : ℤ) + (j : ℤ) * 6).toNat = KEYS + 6 * j := by omega
        have hk1 : ((KEYS : ℤ) + (j : ℤ) * 6 + 1).toNat = KEYS + 6 * j + 1 := by omega
        have hk2 : ((KEYS : ℤ) + (j : ℤ) * 6 + 2).toNat = KEYS + 6 * j + 2 := by omega
        have hk3 : ((KEYS : ℤ) + (j : ℤ) * 6 + 3).toNat = KEYS + 6 * j + 3 := by omega
        have hk4 : ((KEYS : ℤ) + (j : ℤ) * 6 + 4).toNat = KEYS + 6 * j + 4 := by omega
        have hk5 : ((KEYS : ℤ) + (j : ℤ) * 6 + 5).toNat = KEYS + 6 * j + 5 := by omega
        have hpbw : ((pb + cr * BR : ℕ) : ℤ) ≤ lim.word := by omega
        light_store (KEYS + 6 * j) ((kw j 0 : ℕ) : ℤ) using hk0
        light_store (KEYS + 6 * j + 1) ((kw j 1 : ℕ) : ℤ) using hk1
        light_store (KEYS + 6 * j + 2) ((cr : ℕ) : ℤ) using hk2
        light_store (KEYS + 6 * j + 3) ((kw j 3 : ℕ) : ℤ) using hk3
        light_store (KEYS + 6 * j + 4) ((pb + cr * BR : ℕ) : ℤ) using hk4
        light_store (KEYS + 6 * j + 5) ((min BR (nCs - cr * BR) : ℕ) : ℤ) using hk5, hmin
        refine ⟨?_, ⟨(cr : ℤ), ((cr * BR : ℕ) : ℤ), (BR : ℤ), ((kw j 0 : ℕ) : ℤ), ((kw j 1 : ℕ) : ℤ),
          ((kw j 3 : ℕ) : ℤ), ?_⟩, ?_, ?_⟩
        · simp [frame, setLocal]
        · dsimp only
          rw [update_frame_setLocal]
          simp [setLocal]
        · intro i hi
          dsimp only
          by_cases hij : i = j
          · subst hij
            rw [hcr]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
          · obtain ⟨h1, h2, h3, h4, h5, h6'⟩ := hr i (by omega)
            simp only [Function.update_apply]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega)]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega)]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega)]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega)]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega)]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega)]
            exact ⟨h1, h2, h3, h4, h5, h6'⟩
        · intro a ha
          dsimp only
          simp only [Function.update_apply]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega)]
          exact hf a (by omega)
      · have hmin : ((min BR (nCs - cr * BR) : ℕ) : ℤ) = ((nCs - cr * BR : ℕ) : ℤ) := by
          have : min BR (nCs - cr * BR) = nCs - cr * BR := by omega
          rw [this]
        have hk0 : ((KEYS : ℤ) + (j : ℤ) * 6).toNat = KEYS + 6 * j := by omega
        have hk1 : ((KEYS : ℤ) + (j : ℤ) * 6 + 1).toNat = KEYS + 6 * j + 1 := by omega
        have hk2 : ((KEYS : ℤ) + (j : ℤ) * 6 + 2).toNat = KEYS + 6 * j + 2 := by omega
        have hk3 : ((KEYS : ℤ) + (j : ℤ) * 6 + 3).toNat = KEYS + 6 * j + 3 := by omega
        have hk4 : ((KEYS : ℤ) + (j : ℤ) * 6 + 4).toNat = KEYS + 6 * j + 4 := by omega
        have hk5 : ((KEYS : ℤ) + (j : ℤ) * 6 + 5).toNat = KEYS + 6 * j + 5 := by omega
        have hpbw : ((pb + cr * BR : ℕ) : ℤ) ≤ lim.word := by omega
        light_store (KEYS + 6 * j) ((kw j 0 : ℕ) : ℤ) using hk0
        light_store (KEYS + 6 * j + 1) ((kw j 1 : ℕ) : ℤ) using hk1
        light_store (KEYS + 6 * j + 2) ((cr : ℕ) : ℤ) using hk2
        light_store (KEYS + 6 * j + 3) ((kw j 3 : ℕ) : ℤ) using hk3
        light_store (KEYS + 6 * j + 4) ((pb + cr * BR : ℕ) : ℤ) using hk4
        light_store (KEYS + 6 * j + 5) ((min BR (nCs - cr * BR) : ℕ) : ℤ) using hk5, hmin
        refine ⟨?_, ⟨(cr : ℤ), ((cr * BR : ℕ) : ℤ), ((nCs - cr * BR : ℕ) : ℤ), ((kw j 0 : ℕ) : ℤ), ((kw j 1 : ℕ) : ℤ),
          ((kw j 3 : ℕ) : ℤ), ?_⟩, ?_, ?_⟩
        · simp [frame, setLocal]
        · dsimp only
          rw [update_frame_setLocal]
          simp [setLocal]
        · intro i hi
          dsimp only
          by_cases hij : i = j
          · subst hij
            rw [hcr]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
          · obtain ⟨h1, h2, h3, h4, h5, h6'⟩ := hr i (by omega)
            simp only [Function.update_apply]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega)]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega)]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega)]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega)]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega)]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega)]
            exact ⟨h1, h2, h3, h4, h5, h6'⟩
        · intro a ha
          dsimp only
          simp only [Function.update_apply]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega)]
          exact hf a (by omega)
    · rintro σ h6 ⟨⟨x7, x8, x9, x10, x11, x12, hl⟩, hr, hf⟩
      exact ⟨⟨x7, x8, x9, x10, x11, x12, hl⟩, hr, hf⟩
    · rintro j σ hj h6 ⟨⟨x7, x8, x9, x10, x11, x12, hl⟩, hr, hf⟩
      have h1 : σ.loc 1 = (nk : ℤ) := by rw [hl]; simp [frame]
      simp [Expr.Safe, Expr.val, h1]
  light_piece hloop with σ ⟨⟨x7, x8, x9, x10, x11, x12, hl⟩, hr, hf⟩
  obtain ⟨σl, σm⟩ := σ
  dsimp only at hl hr hf
  subst hl
  light_set ((0 : ℕ) : ℤ)
  exact ⟨by simp [setLocal], hr, hf⟩

end Run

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
# Hub planner core, stage F, part K: pure facts for the per-block glue (`ModSr2Hub2PlanQCoreFRamKZMath`)

Prefix `sr2h2qcfkz`. Sum of the walk's counts, the copied layer words when every mass is positive,
the key words from the 4-word records, strided segments.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## The sum of the fold -/

theorem sr2h2qcfkz_step_inv (cap : ℕ) (st : Sr2h2qcfkfS) (x : ℕ × ℕ) (h0 : st.cur = 0 → st.c = 0) :
    ((sr2h2qcfkfStep cap st x).cur = 0 → (sr2h2qcfkfStep cap st x).c = 0) ∧
      (sr2h2qcfkfStep cap st x).out.sum + (sr2h2qcfkfStep cap st x).c =
        st.out.sum + st.c + (if x.2 = 0 then 0 else 1) := by
  by_cases hx : x.2 = 0
  · simp [sr2h2qcfkfStep, hx]; exact h0
  · simp only [sr2h2qcfkfStep, hx, if_false]
    unfold sr2h2qcfkfAdd sr2h2qcfkfNew
    by_cases hc : st.cur = x.1 + 1
    · simp only [hc, if_true]
      split_ifs <;> simp <;> omega
    · simp only [hc, if_false]
      by_cases h2 : st.cur = 0
      · have := h0 h2
        simp only [h2, if_true]
        split_ifs <;> simp <;> omega
      · simp only [h2, if_false]
        split_ifs <;> simp <;> omega

theorem sr2h2qcfkz_foldl_inv (cap : ℕ) (ls : List (ℕ × ℕ)) : ∀ st : Sr2h2qcfkfS,
    (st.cur = 0 → st.c = 0) →
    ((ls.foldl (sr2h2qcfkfStep cap) st).cur = 0 → (ls.foldl (sr2h2qcfkfStep cap) st).c = 0) ∧
    (ls.foldl (sr2h2qcfkfStep cap) st).out.sum + (ls.foldl (sr2h2qcfkfStep cap) st).c =
      st.out.sum + st.c + (ls.map fun x => if x.2 = 0 then 0 else 1).sum := by
  induction ls with
  | nil => intro st h; exact ⟨h, by simp⟩
  | cons x t ih =>
    intro st h0
    have := sr2h2qcfkz_step_inv cap st x h0
    obtain ⟨h1, h2⟩ := ih _ this.1
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2, this.2]
    simp only [List.map_cons, List.sum_cons]; omega

theorem sr2h2qcfkz_fold_sum (cap : ℕ) (ls : List (ℕ × ℕ)) :
    (sr2h2qcfkfFold cap ls).sum = (ls.map fun x => if x.2 = 0 then 0 else 1).sum := by
  unfold sr2h2qcfkfFold
  obtain ⟨h1, h2⟩ := sr2h2qcfkz_foldl_inv cap ls ⟨[], 0, 0, 0⟩ (by simp)
  simp only [List.sum_nil, Nat.zero_add] at h2
  rw [List.sum_append]
  split_ifs with h
  · have := h1 h; simp only [List.sum_nil]; omega
  · simp; omega

theorem sr2h2qcfkz_fold_sum_pos (cap : ℕ) (ls : List (ℕ × ℕ)) (h : ∀ x ∈ ls, 0 < x.2) :
    (sr2h2qcfkfFold cap ls).sum = ls.length := by
  rw [sr2h2qcfkz_fold_sum]
  have : (ls.map fun x => if x.2 = 0 then 0 else 1) = ls.map fun _ => 1 := by
    refine List.map_congr_left fun x hx => ?_
    have := h x hx; simp; omega
  rw [this]; simp

/-! ## The copied layer words -/

theorem sr2h2qcfkz_la_pos (mm : ℕ → ℕ) (n : ℕ) (h : ∀ j < n, 0 < mm j) :
    sr2h2qcfwLa mm n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sr2h2qcfwLa, ih (fun j hj => h j (by omega)), if_pos (h n (by omega))]

theorem sr2h2qcfkz_ly_get (mm : ℕ → ℕ) (lw : ℕ → Fin 4 → ℕ) (n : ℕ) (h : ∀ j < n, 0 < mm j) :
    ∀ t < n, ∀ i : Fin 4, (sr2h2qcfwLy mm lw n).getD (4 * t + i.val) 0 = lw t i := by
  induction n with
  | zero => intro t ht; omega
  | succ n ih =>
    intro t ht i
    have hl := sr2h2qcfw_ly_len mm lw n
    have hla := sr2h2qcfkz_la_pos mm n (fun j hj => h j (by omega))
    have hpos := h n (by omega)
    simp only [sr2h2qcfwLy, if_pos hpos]
    by_cases htn : t < n
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact ih (fun j hj => h j (by omega)) t htn i
    · have : t = n := by omega
      subst this
      rw [List.getD_append_right _ _ _ _ (by omega)]
      have e : 4 * t + i.val - (sr2h2qcfwLy mm lw t).length = i.val := by omega
      rw [e]
      obtain ⟨i, hi⟩ := i
      interval_cases i <;> simp

theorem sr2h2qcfkz_ly_len (mm : ℕ → ℕ) (lw : ℕ → Fin 4 → ℕ) (n : ℕ) (h : ∀ j < n, 0 < mm j) :
    (sr2h2qcfwLy mm lw n).length = 4 * n := by
  rw [sr2h2qcfw_ly_len, sr2h2qcfkz_la_pos mm n h]


/-! ## Strided segments -/

theorem sr2h2qcfkz_segN_append {μ : ℕ → ℤ} {a : ℕ} {l l' : List ℕ} (h : SegN μ a l)
    (h' : SegN μ (a + l.length) l') : SegN μ a (l ++ l') := by
  intro i hi
  simp only [List.map_append, List.length_append, List.length_map] at hi ⊢
  by_cases hl : i < l.length
  · rw [List.getElem_append_left (by simpa using hl)]
    exact h i (by simpa using hl)
  · rw [List.getElem_append_right (by simpa using (by omega : l.length ≤ i))]
    have := h' (i - l.length) (by simp; omega)
    rw [show a + i = a + l.length + (i - l.length) by omega, this]
    simp

theorem sr2h2qcfkz_segN_stride {μ : ℕ → ℤ} {a s : ℕ} (g : ℕ → List ℕ) (hg : ∀ i, (g i).length = s) :
    ∀ n, (∀ i < n, ∀ t < s, μ (a + s * i + t) = ((g i).getD t 0 : ℕ)) →
      SegN μ a ((List.range n).flatMap g) := by
  intro n
  induction n with
  | zero => intro _; exact Seg.nil
  | succ n ih =>
    intro h
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have h1 := ih (fun i hi t ht => h i (by omega) t ht)
    have hl : ((List.range n).flatMap g).length = s * n := by
      rw [List.length_flatMap]
      simp [hg]
      rw [Nat.mul_comm]
    refine sr2h2qcfkz_segN_append h1 ?_
    intro t ht
    simp only [List.length_map] at ht
    rw [hl, show a + s * n + t = a + s * n + t from rfl]
    have := h n (by omega) t (by rw [hg] at ht; exact ht)
    rw [this, List.getElem_map, List.getD_eq_getElem _ _ (by rw [hg] at ht ⊢; omega)]

/-! ## The key words -/

/-- The 6-word key records made from the 4-word records. -/
def sr2h2qcfkzK6 (ws : List ℕ) (pb BR nCs : ℕ) : List ℕ :=
  (List.range (ws.length / 4)).flatMap fun i =>
    [ws.getD (4 * i) 0, ws.getD (4 * i + 1) 0, ws.getD (4 * i + 2) 0, ws.getD (4 * i + 3) 0,
      pb + ws.getD (4 * i + 2) 0 * BR, min BR (nCs - ws.getD (4 * i + 2) 0 * BR)]

/-- The packed-row records of a block. -/
def sr2h2qcfkzPrw (Cs : List ℕ) (vl : ℕ → ℕ) (lb : ℕ) : List ℕ :=
  (List.range Cs.length).flatMap fun r =>
    [sr2h2qcfkwV Cs vl (r + 1), lb + (Cs.take r).sum, Cs.getD r 0]

theorem sr2h2qcfkz_k6_seg {μ : ℕ → ℤ} {KEYS pb BR nCs : ℕ} (ws : List ℕ) (hl : 4 ∣ ws.length)
    (h : ∀ i < ws.length / 4, μ (KEYS + 6 * i) = (ws.getD (4 * i) 0 : ℕ) ∧
        μ (KEYS + 6 * i + 1) = (ws.getD (4 * i + 1) 0 : ℕ) ∧
        μ (KEYS + 6 * i + 2) = (ws.getD (4 * i + 2) 0 : ℕ) ∧
        μ (KEYS + 6 * i + 3) = (ws.getD (4 * i + 3) 0 : ℕ) ∧
        μ (KEYS + 6 * i + 4) = ((pb + ws.getD (4 * i + 2) 0 * BR : ℕ) : ℤ) ∧
        μ (KEYS + 6 * i + 5) = ((min BR (nCs - ws.getD (4 * i + 2) 0 * BR) : ℕ) : ℤ)) :
    SegN μ KEYS (sr2h2qcfkzK6 ws pb BR nCs) := by
  unfold sr2h2qcfkzK6
  refine sr2h2qcfkz_segN_stride (s := 6) (fun i => [ws.getD (4 * i) 0, ws.getD (4 * i + 1) 0,
    ws.getD (4 * i + 2) 0, ws.getD (4 * i + 3) 0, pb + ws.getD (4 * i + 2) 0 * BR,
    min BR (nCs - ws.getD (4 * i + 2) 0 * BR)]) (fun _ => rfl) _ ?_
  intro i hi t ht
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h i hi
  interval_cases t <;> simp [h0, h1, h2, h3, h4, h5]

theorem sr2h2qcfkz_prw_seg {μ : ℕ → ℤ} {PRW lb : ℕ} (Cs : List ℕ) (vl : ℕ → ℕ)
    (h : ∀ i < Cs.length, μ (PRW + 3 * i) = ((sr2h2qcfkwV Cs vl (i + 1) : ℕ) : ℤ) ∧
        μ (PRW + 3 * i + 1) = ((lb + (Cs.take i).sum : ℕ) : ℤ) ∧
        μ (PRW + 3 * i + 2) = ((Cs.getD i 0 : ℕ) : ℤ)) :
    SegN μ PRW (sr2h2qcfkzPrw Cs vl lb) := by
  unfold sr2h2qcfkzPrw
  refine sr2h2qcfkz_segN_stride (s := 3) (fun r => [sr2h2qcfkwV Cs vl (r + 1), lb + (Cs.take r).sum,
    Cs.getD r 0]) (fun _ => rfl) _ ?_
  intro i hi t ht
  obtain ⟨h0, h1, h2⟩ := h i hi
  interval_cases t <;> simp [h0, h1, h2]

theorem sr2h2qcfkz_words_mem (Cs : List ℕ) (BR : ℕ) (tg : ℕ → ℕ) (τ cc : ℕ) (n : ℕ) :
    ∀ x ∈ sr2h2qcfkeWords Cs BR tg τ cc n,
      x = τ ∨ x = cc ∨ (∃ cr < n, x = cr ∧ cr * BR < Cs.length) ∨ ∃ t < Cs.sum, x = tg t := by
  induction n with
  | zero => simp [sr2h2qcfkeWords]
  | succ n ih =>
    intro x hx
    simp only [sr2h2qcfkeWords, List.mem_append] at hx
    rcases hx with hx | hx
    · rcases ih x hx with h | h | ⟨cr, hcr, h⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl ⟨cr, by omega, h⟩))
      · exact Or.inr (Or.inr (Or.inr h))
    · unfold sr2h2qcfkeEmit at hx
      split_ifs at hx with hw
      · simp at hx
      · have hlen : n * BR < Cs.length := by
          by_contra hge
          apply hw
          unfold sr2h2qcfkeWin
          rw [List.drop_of_length_le (by omega)]; simp
        have hpre : sr2h2qcfkePre Cs BR n < Cs.sum := by
          have := sr2h2qcfke_pre_win_le Cs BR n
          omega
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr ⟨_, hpre, h⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨n, by omega, h, hlen⟩))
        · exact Or.inr (Or.inl h)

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
# Hub planner core, stage F, part K: merging adjacent cell entries (`ModSr2Hub2PlanQCoreFRamKMerge`)

Prefix `sr2h2qcfkm`. The incremental form of `sr2h2qcfkpMerge` (one entry at a time, the last output
group is extended or a new group is appended), and the Light code that does it.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- One entry: extend the last group or append a new one. -/
def sr2h2qcfkmStep (acc : List (ℕ × ℕ)) (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  match acc.getLast? with
  | some q => if q.1 = p.1 then acc.dropLast ++ [(q.1, q.2 + p.2)] else acc ++ [p]
  | none => [p]

theorem sr2h2qcfkm_foldl_mergeG : ∀ (t : List (ℕ × ℕ)) (acc : List (ℕ × ℕ)) (cur : ℕ × ℕ),
    t.foldl sr2h2qcfkmStep (acc ++ [cur]) = acc ++ sr2h2qcfkpMergeG cur t
  | [], acc, cur => by simp [sr2h2qcfkpMergeG]
  | p :: t, acc, cur => by
    by_cases h : p.1 = cur.1
    · have e : sr2h2qcfkmStep (acc ++ [cur]) p = acc ++ [(cur.1, cur.2 + p.2)] := by
        simp [sr2h2qcfkmStep, h]
      rw [List.foldl_cons, e, sr2h2qcfkm_foldl_mergeG t acc, sr2h2qcfkpMergeG, if_pos h]
    · have e : sr2h2qcfkmStep (acc ++ [cur]) p = (acc ++ [cur]) ++ [p] := by
        have : cur.1 ≠ p.1 := fun h' => h h'.symm
        simp [sr2h2qcfkmStep, this]
      rw [List.foldl_cons, e, sr2h2qcfkm_foldl_mergeG t (acc ++ [cur]) p, sr2h2qcfkpMergeG,
        if_neg h]
      simp

theorem sr2h2qcfkm_foldl_merge (l : List (ℕ × ℕ)) :
    l.foldl sr2h2qcfkmStep [] = sr2h2qcfkpMerge l := by
  cases l with
  | nil => rfl
  | cons p t =>
    have := sr2h2qcfkm_foldl_mergeG t [] p
    simp only [List.nil_append] at this
    have e : sr2h2qcfkmStep [] p = [p] := rfl
    rw [List.foldl_cons, e]
    exact this

/-- The previous group's row plus one (`0` if none). -/
def sr2h2qcfkmPrev (acc : List (ℕ × ℕ)) : ℕ := (acc.getLast?.map fun q => q.1 + 1).getD 0

theorem sr2h2qcfkm_prev_iff (acc : List (ℕ × ℕ)) (i : ℕ) :
    sr2h2qcfkmPrev acc = i + 1 ↔ ∃ q, acc.getLast? = some q ∧ q.1 = i := by
  unfold sr2h2qcfkmPrev
  cases h : acc.getLast? with
  | none => simp
  | some q => simp

theorem sr2h2qcfkm_step_same (acc : List (ℕ × ℕ)) (i m : ℕ) (q : ℕ × ℕ) (hq : acc.getLast? = some q)
    (h : q.1 = i) : sr2h2qcfkmStep acc (i, m) = acc.dropLast ++ [(i, q.2 + m)] := by
  simp [sr2h2qcfkmStep, hq, h]

theorem sr2h2qcfkm_step_new (acc : List (ℕ × ℕ)) (i m : ℕ) (h : sr2h2qcfkmPrev acc ≠ i + 1) :
    sr2h2qcfkmStep acc (i, m) = acc ++ [(i, m)] := by
  rw [Ne, sr2h2qcfkm_prev_iff] at h
  unfold sr2h2qcfkmStep
  cases hq : acc.getLast? with
  | none => 
    have : acc = [] := List.getLast?_eq_none_iff.1 hq
    simp [this]
  | some q =>
    simp only
    rw [if_neg]
    intro hq1
    exact h ⟨q, hq, hq1⟩

theorem sr2h2qcfkm_prev_step (acc : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    sr2h2qcfkmPrev (sr2h2qcfkmStep acc p) = p.1 + 1 := by
  unfold sr2h2qcfkmStep
  cases hq : acc.getLast? with
  | none => simp [sr2h2qcfkmPrev]
  | some q =>
    simp only
    split_ifs with h
    · simp [sr2h2qcfkmPrev, h]
    · simp [sr2h2qcfkmPrev]

theorem sr2h2qcfkm_segN_iff {μ : ℕ → ℤ} {a : ℕ} {l : List ℕ} :
    SegN μ a l ↔ ∀ i (hi : i < l.length), μ (a + i) = (l[i] : ℕ) := by
  constructor
  · intro h i hi
    exact SegN.getElem h hi
  · intro H i hi
    have hi' : i < l.length := by simpa using hi
    rw [List.getElem_map]
    exact H i hi'

theorem sr2h2qcfkm_segN_last {μ : ℕ → ℤ} {a : ℕ} {l : List ℕ} (h : SegN μ a l) (hne : l ≠ []) (x : ℕ) :
    SegN (Function.update μ (a + (l.length - 1)) (x : ℤ)) a (l.dropLast ++ [x]) := by
  have hpos : 0 < l.length := List.length_pos_iff.2 hne
  rw [sr2h2qcfkm_segN_iff] at h ⊢
  intro i hi
  simp only [List.length_append, List.length_dropLast, List.length_singleton] at hi
  by_cases hil : i = l.length - 1
  · subst hil
    rw [Function.update_self, List.getElem_append_right (by simp [List.length_dropLast])]
    simp [List.length_dropLast]
  · rw [Function.update_of_ne (by omega), List.getElem_append_left (by simp [List.length_dropLast]; omega)]
    rw [h i (by omega), List.getElem_dropLast]

/-- Opening a new group. -/
def sr2h2qcfkmNew : Stmt :=
  .store (v 4 +' v 7) (v 10) ;;
  .store (v 5 +' v 7 *' k 6 +' k 1) (M (v 3 +' v 9 *' k 6 +' k 1)) ;;
  .store (v 5 +' v 7 *' k 6 +' k 2) (M (v 3 +' v 9 *' k 6 +' k 2)) ;;
  .store (v 5 +' v 7 *' k 6 +' k 3) (M (v 3 +' v 9 *' k 6 +' k 3)) ;;
  .store (v 5 +' v 7 *' k 6 +' k 4) (M (v 3 +' v 9 *' k 6 +' k 4)) ;;
  .set 7 (v 7 +' k 1) ;; .set 8 (v 9 +' k 1)

/-- The merge code. Args `[0 RI, 1 ne, 2 MS0, 3 RW, 4 MSo, 5 LYo]`, counter `6`, locals `7 nL, 8 prev, 9 i, 10 m`. -/
def sr2h2qcfkmRound : Stmt :=
  .set 9 (M (v 0 +' v 6)) ;; .set 10 (M (v 2 +' v 6)) ;;
  .ite (v 8 =' v 9 +' k 1)
    (.store (v 4 +' v 7 -' k 1) (M (v 4 +' v 7 -' k 1) +' v 10))
    sr2h2qcfkmNew

/-- The merge. -/
def sr2h2qcfkmBody : Stmt :=
  .set 7 (k 0) ;; .set 8 (k 0) ;; Stmt.for 6 (v 1) sr2h2qcfkmRound ;; .set 0 (v 7)

/-- Locals. -/
def sr2h2qcfkmL (RI ne MS0 RW MSo LYo e nL pv i m : ℕ) : List ℤ :=
  [(RI : ℤ), ne, MS0, RW, MSo, LYo, e, nL, pv, i, m]

/-- Data and layout of the merge. -/
structure Sr2h2qcfkmP (lim : Limits) where
  RI : ℕ
  MS0 : ℕ
  RW : ℕ
  MSo : ℕ
  LYo : ℕ
  Rs : List ℕ
  Ms : List ℕ
  rw : ℕ → ℕ → ℕ
  μ0 : ℕ → ℤ

namespace Sr2h2qcfkmP
variable {lim : Limits} (q : Sr2h2qcfkmP lim)

/-- The number of entries. -/
def ne : ℕ := q.Rs.length

/-- The entries. -/
def L : List (ℕ × ℕ) := q.Rs.zip q.Ms

/-- The merged groups after `e` entries. -/
def acc (e : ℕ) : List (ℕ × ℕ) := (q.L.take e).foldl sr2h2qcfkmStep []

/-- In the output regions. -/
def InA (a : ℕ) : Prop := q.MSo ≤ a ∧ a < q.MSo + q.ne
def InB (a : ℕ) : Prop := q.LYo ≤ a ∧ a < q.LYo + 6 * q.ne

structure Ok : Prop where
  sw : (lim.space : ℤ) ≤ lim.word
  c100 : (100 : ℤ) ≤ lim.word
  len : q.Ms.length = q.Rs.length
  mRI : SegN q.μ0 q.RI q.Rs
  mMS : SegN q.μ0 q.MS0 q.Ms
  mRW : ∀ i ∈ q.Rs, ∀ t < 4, q.μ0 (q.RW + 6 * i + 1 + t) = (q.rw i t : ℕ)
  spRI : q.RI + q.ne ≤ lim.space
  spMS : q.MS0 + q.ne ≤ lim.space
  spA : q.MSo + q.ne ≤ lim.space
  spB : q.LYo + 6 * q.ne ≤ lim.space
  spRW : ∀ i ∈ q.Rs, q.RW + 6 * i + 5 ≤ lim.space
  dAB : q.MSo + q.ne ≤ q.LYo ∨ q.LYo + 6 * q.ne ≤ q.MSo
  dRI : ∀ t < q.ne, ¬ q.InA (q.RI + t) ∧ ¬ q.InB (q.RI + t)
  dMS : ∀ t < q.ne, ¬ q.InA (q.MS0 + t) ∧ ¬ q.InB (q.MS0 + t)
  dRW : ∀ i ∈ q.Rs, ∀ t < 4, ¬ q.InA (q.RW + 6 * i + 1 + t) ∧ ¬ q.InB (q.RW + 6 * i + 1 + t)
  hW : (q.Ms.sum : ℤ) + q.ne + q.Rs.sum + 6 * q.ne + 20 ≤ lim.word
  hAd : ∀ i ∈ q.Rs, ((q.RW + 6 * i + 6 : ℕ) : ℤ) ≤ lim.word
  hRsW : ∀ i ∈ q.Rs, (i : ℤ) + 1 ≤ lim.word
  hRW : ∀ i ∈ q.Rs, ∀ t < 4, ((q.rw i t : ℕ) : ℤ) ≤ lim.word

/-- The loop invariant after `e` entries. -/
def I (e : ℕ) (σ : State) : Prop :=
  ∃ i0 m0 : ℕ, σ.loc = frame (sr2h2qcfkmL q.RI q.ne q.MS0 q.RW q.MSo q.LYo e (q.acc e).length
      (sr2h2qcfkmPrev (q.acc e)) i0 m0) ∧
    SegN σ.mem q.MSo ((q.acc e).map Prod.snd) ∧
    (∀ k (hk : k < (q.acc e).length), ∀ t < 4,
      σ.mem (q.LYo + 6 * k + 1 + t) = (q.rw (q.acc e)[k].1 t : ℕ)) ∧
    ∀ a, ¬ q.InA a → ¬ q.InB a → σ.mem a = q.μ0 a

end Sr2h2qcfkmP


section Round
variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- Extending the last group. -/
theorem sr2h2qcfkm_same_ends {RI ne MS0 RW MSo LYo e nL pv i m x : ℕ} {μ : ℕ → ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word) (hn : 1 ≤ nL)
    (hsp : MSo + nL ≤ lim.space) (hx : μ (MSo + (nL - 1)) = (x : ℤ))
    (hw : (x : ℤ) + m + nL ≤ lim.word) :
    Ends lim P d (.store (v 4 +' v 7 -' k 1) (M (v 4 +' v 7 -' k 1) +' v 10))
      ⟨frame (sr2h2qcfkmL RI ne MS0 RW MSo LYo e nL pv i m), μ⟩ 20
      fun σ' => σ'.loc = frame (sr2h2qcfkmL RI ne MS0 RW MSo LYo e nL pv i m) ∧
        σ'.mem = Function.update μ (MSo + (nL - 1)) ((x + m : ℕ) : ℤ) := by
  unfold sr2h2qcfkmL
  have hadr : ((MSo : ℤ) + nL - 1).toNat = MSo + (nL - 1) := by omega
  have hr : μ (((MSo : ℤ) + nL - 1).toNat) = (x : ℤ) := by rw [hadr]; exact hx
  light_store (MSo + (nL - 1)) ((x + m : ℕ) : ℤ) using hr, hadr
  exact ⟨rfl, rfl⟩

set_option maxHeartbeats 8000000 in
/-- Opening a new group: its mass and its record. -/
theorem sr2h2qcfkm_new_ends {RI ne MS0 RW MSo LYo e nL pv i m : ℕ} {μ : ℕ → ℤ} (w : Fin 4 → ℕ)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hw : ∀ t : Fin 4, μ (RW + 6 * i + 1 + t.val) = (w t : ℕ))
    (hwd : ∀ t : Fin 4, (w t : ℤ) ≤ lim.word)
    (hspA : MSo + nL < lim.space) (hspB : LYo + 6 * nL + 5 ≤ lim.space)
    (hspR : RW + 6 * i + 5 ≤ lim.space)
    (hm : (m : ℤ) ≤ lim.word) (hbig1 : (RW : ℤ) + 6 * i + 6 ≤ lim.word)
    (hbig2 : (6 : ℤ) * nL + nL + i + 2 ≤ lim.word)
    (d1 : ∀ t : Fin 4, RW + 6 * i + 1 + t.val ≠ MSo + nL)
    (d2 : ∀ t t' : Fin 4, RW + 6 * i + 1 + t.val ≠ LYo + 6 * nL + 1 + t'.val)
    (d3 : ∀ t : Fin 4, MSo + nL ≠ LYo + 6 * nL + 1 + t.val) :
    Ends lim P d sr2h2qcfkmNew
      ⟨frame (sr2h2qcfkmL RI ne MS0 RW MSo LYo e nL pv i m), μ⟩ 120
      fun σ' => σ'.loc = frame (sr2h2qcfkmL RI ne MS0 RW MSo LYo e (nL + 1) (i + 1) i m) ∧
        σ'.mem (MSo + nL) = (m : ℤ) ∧ (∀ t : Fin 4, σ'.mem (LYo + 6 * nL + 1 + t.val) = (w t : ℕ)) ∧
        ∀ a, a ≠ MSo + nL → (∀ t : Fin 4, a ≠ LYo + 6 * nL + 1 + t.val) → σ'.mem a = μ a := by
  have e0 := hw 0
  have e1 := hw 1
  have e2 := hw 2
  have e3 := hw 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at e0 e1 e2
  replace e3 : μ (RW + 6 * i + 1 + 3) = (w 3 : ℕ) := by simpa using e3
  have a0 : ((MSo : ℤ) + nL).toNat = MSo + nL := by omega
  have r0 : μ (((RW : ℤ) + (i : ℤ) * 6 + 1).toNat) = (w 0 : ℕ) := by
    have : ((RW : ℤ) + (i : ℤ) * 6 + 1).toNat = RW + 6 * i + 1 + 0 := by omega
    rw [this]; exact e0
  have r1 : μ (((RW : ℤ) + (i : ℤ) * 6 + 2).toNat) = (w 1 : ℕ) := by
    have : ((RW : ℤ) + (i : ℤ) * 6 + 2).toNat = RW + 6 * i + 1 + 1 := by omega
    rw [this]; exact e1
  have r2 : μ (((RW : ℤ) + (i : ℤ) * 6 + 3).toNat) = (w 2 : ℕ) := by
    have : ((RW : ℤ) + (i : ℤ) * 6 + 3).toNat = RW + 6 * i + 1 + 2 := by omega
    rw [this]; exact e2
  have r3 : μ (((RW : ℤ) + (i : ℤ) * 6 + 4).toNat) = (w 3 : ℕ) := by
    have : ((RW : ℤ) + (i : ℤ) * 6 + 4).toNat = RW + 6 * i + 1 + 3 := by omega
    rw [this]; exact e3
  have b0 : ((LYo : ℤ) + (nL : ℤ) * 6 + 1).toNat = LYo + 6 * nL + 1 + 0 := by omega
  have b1 : ((LYo : ℤ) + (nL : ℤ) * 6 + 2).toNat = LYo + 6 * nL + 1 + 1 := by omega
  have b2 : ((LYo : ℤ) + (nL : ℤ) * 6 + 3).toNat = LYo + 6 * nL + 1 + 2 := by omega
  have b3 : ((LYo : ℤ) + (nL : ℤ) * 6 + 4).toNat = LYo + 6 * nL + 1 + 3 := by omega
  have d1' := fun t : Fin 4 => d1 t
  have d2' := fun t t' : Fin 4 => d2 t t'
  have q0 : ∀ (c : ℕ), (c = RW + 6 * i + 1 + 0 ∨ c = RW + 6 * i + 1 + 1 ∨ c = RW + 6 * i + 1 + 2 ∨
      c = RW + 6 * i + 1 + 3) → c ≠ MSo + nL := by
    intro c hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact d1 0
    · exact d1 1
    · exact d1 2
    · exact d1 3
  have r0' : Function.update μ (MSo + nL) (m : ℤ) (((RW : ℤ) + (i : ℤ) * 6 + 1).toNat) =
      (w 0 : ℕ) := by
    rw [Function.update_of_ne (by rw [show ((RW : ℤ) + (i : ℤ) * 6 + 1).toNat = RW + 6 * i + 1 + 0 by omega]; exact d1 0)]
    exact r0
  have r1' : Function.update (Function.update μ (MSo + nL) (m : ℤ)) (LYo + 6 * nL + 1 + 0) (w 0 : ℕ)
      (((RW : ℤ) + (i : ℤ) * 6 + 2).toNat) = (w 1 : ℕ) := by
    rw [Function.update_of_ne (by rw [show ((RW : ℤ) + (i : ℤ) * 6 + 2).toNat = RW + 6 * i + 1 + 1 by omega]; exact d2 1 0),
      Function.update_of_ne (by rw [show ((RW : ℤ) + (i : ℤ) * 6 + 2).toNat = RW + 6 * i + 1 + 1 by omega]; exact d1 1)]
    exact r1
  have r2' : Function.update (Function.update (Function.update μ (MSo + nL) (m : ℤ))
      (LYo + 6 * nL + 1 + 0) (w 0 : ℕ)) (LYo + 6 * nL + 1 + 1) (w 1 : ℕ)
      (((RW : ℤ) + (i : ℤ) * 6 + 3).toNat) = (w 2 : ℕ) := by
    have h3 : ((RW : ℤ) + (i : ℤ) * 6 + 3).toNat = RW + 6 * i + 1 + 2 := by omega
    rw [Function.update_of_ne (by rw [h3]; exact d2 2 1), Function.update_of_ne (by rw [h3]; exact d2 2 0),
      Function.update_of_ne (by rw [h3]; exact d1 2)]
    exact r2
  have r3' : Function.update (Function.update (Function.update (Function.update μ (MSo + nL) (m : ℤ))
      (LYo + 6 * nL + 1 + 0) (w 0 : ℕ)) (LYo + 6 * nL + 1 + 1) (w 1 : ℕ))
      (LYo + 6 * nL + 1 + 2) (w 2 : ℕ) (((RW : ℤ) + (i : ℤ) * 6 + 4).toNat) = (w 3 : ℕ) := by
    have h3 : ((RW : ℤ) + (i : ℤ) * 6 + 4).toNat = RW + 6 * i + 1 + 3 := by omega
    rw [Function.update_of_ne (by rw [h3]; exact d2 3 2), Function.update_of_ne (by rw [h3]; exact d2 3 1),
      Function.update_of_ne (by rw [h3]; exact d2 3 0), Function.update_of_ne (by rw [h3]; exact d1 3)]
    exact r3
  have h0w := hwd 0
  have h1w := hwd 1
  have h2w := hwd 2
  have h3w := hwd 3
  unfold sr2h2qcfkmNew sr2h2qcfkmL
  light_store (MSo + nL) (m : ℤ) using a0
  light_store (LYo + 6 * nL + 1 + 0) (w 0 : ℕ) using r0', b0
  light_store (LYo + 6 * nL + 1 + 1) (w 1 : ℕ) using r1', b1
  light_store (LYo + 6 * nL + 1 + 2) (w 2 : ℕ) using r2', b2
  light_store (LYo + 6 * nL + 1 + 3) (w 3 : ℕ) using r3', b3
  light_set ((nL + 1 : ℕ) : ℤ)
  light_set ((i + 1 : ℕ) : ℤ)
  refine ⟨by simp [setLocal], ?_, ?_, fun a ha1 ha2 => ?_⟩
  · have n0 : MSo + nL ≠ LYo + 6 * nL + 1 + 0 := by simpa using d3 0
    have n1 : MSo + nL ≠ LYo + 6 * nL + 1 + 1 := by simpa using d3 1
    have n2 : MSo + nL ≠ LYo + 6 * nL + 1 + 2 := by simpa using d3 2
    have n3 : MSo + nL ≠ LYo + 6 * nL + 1 + 3 := by simpa using d3 3
    show Function.update (Function.update (Function.update (Function.update (Function.update μ
      (MSo + nL) (m : ℤ)) (LYo + 6 * nL + 1 + 0) (w 0 : ℕ)) (LYo + 6 * nL + 1 + 1) (w 1 : ℕ))
      (LYo + 6 * nL + 1 + 2) (w 2 : ℕ)) (LYo + 6 * nL + 1 + 3) (w 3 : ℕ) (MSo + nL) = m
    rw [Function.update_of_ne n3, Function.update_of_ne n2, Function.update_of_ne n1,
      Function.update_of_ne n0, Function.update_self]
  · intro t
    simp only [Function.update_apply]
    fin_cases t <;> simp <;> omega
  · simp only [Function.update_apply]
    rw [if_neg (by have := ha2 3; simp at this; omega), if_neg (by have := ha2 2; simp at this; omega),
      if_neg (by have := ha2 1; simp at this; omega), if_neg (by have := ha2 0; simp at this; omega),
      if_neg ha1]

theorem sr2h2qcfkm_step_len (acc : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    (sr2h2qcfkmStep acc p).length ≤ acc.length + 1 := by
  unfold sr2h2qcfkmStep
  cases hq : acc.getLast? with
  | none => simp
  | some r =>
    simp only
    split_ifs
    · simp [List.length_dropLast]
    · simp

theorem sr2h2qcfkm_foldl_len : ∀ (l acc : List (ℕ × ℕ)),
    (l.foldl sr2h2qcfkmStep acc).length ≤ acc.length + l.length
  | [], acc => by simp
  | p :: t, acc => by
    rw [List.foldl_cons]
    have := sr2h2qcfkm_foldl_len t (sr2h2qcfkmStep acc p)
    have := sr2h2qcfkm_step_len acc p
    simp only [List.length_cons]; omega

theorem sr2h2qcfkm_len_le (q : Sr2h2qcfkmP lim) (e : ℕ) : (q.acc e).length ≤ e := by
  unfold Sr2h2qcfkmP.acc
  have := sr2h2qcfkm_foldl_len (q.L.take e) []
  have h2 : (q.L.take e).length ≤ e := by simp
  simp only [List.length_nil, zero_add] at this
  omega

theorem sr2h2qcfkm_acc_succ (q : Sr2h2qcfkmP lim) (hlen : q.Ms.length = q.Rs.length) {e : ℕ}
    (he : e < q.Rs.length) :
    q.acc (e + 1) = sr2h2qcfkmStep (q.acc e) (q.Rs[e], q.Ms[e]'(by omega)) := by
  unfold Sr2h2qcfkmP.acc Sr2h2qcfkmP.L
  have h : e < (q.Rs.zip q.Ms).length := by simp; omega
  rw [List.take_succ, List.foldl_append, List.getElem?_eq_getElem h]
  simp


theorem sr2h2qcfkm_step_sum (acc : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    ((sr2h2qcfkmStep acc p).map Prod.snd).sum = (acc.map Prod.snd).sum + p.2 := by
  unfold sr2h2qcfkmStep
  cases hq : acc.getLast? with
  | none =>
    have : acc = [] := List.getLast?_eq_none_iff.1 hq
    simp [this]
  | some r =>
    simp only
    split_ifs
    · have hacc : acc = acc.dropLast ++ [r] := by
        rcases List.eq_nil_or_concat acc with h | ⟨L, b, h⟩
        · simp [h] at hq
        · rw [h] at hq ⊢
          simp at hq
          subst hq
          simp
      conv_rhs => rw [hacc]
      simp [List.sum_append]
      omega
    · simp

theorem sr2h2qcfkm_acc_sum (q : Sr2h2qcfkmP lim) (hlen : q.Ms.length = q.Rs.length) :
    ∀ e, e ≤ q.Rs.length → ((q.acc e).map Prod.snd).sum + (q.Ms.drop e).sum = q.Ms.sum := by
  intro e
  induction e with
  | zero => intro _; simp [Sr2h2qcfkmP.acc]
  | succ e ih =>
    intro he
    have h1 := ih (by omega)
    rw [sr2h2qcfkm_acc_succ q hlen (by omega), sr2h2qcfkm_step_sum]
    rw [List.drop_eq_getElem_cons (by omega)] at h1
    rw [List.sum_cons] at h1
    simp only
    omega


set_option maxHeartbeats 8000000 in
/-- **One entry.** -/
theorem sr2h2qcfkm_round_ends (q : Sr2h2qcfkmP lim) (hok : q.Ok) {e : ℕ} (he : e < q.ne)
    {σ : State} (hI : q.I e σ) :
    Ends lim P d sr2h2qcfkmRound σ 200 fun σ' =>
      σ'.loc 6 = e ∧ q.I (e + 1) { σ' with loc := Function.update σ'.loc 6 ((e : ℤ) + 1) } := by
  obtain ⟨i0, m0, hl, hSA, hLY, hfr⟩ := hI
  obtain ⟨σl, σm⟩ := σ
  dsimp only at hl hSA hLY hfr
  subst hl
  have hok' := hok
  obtain ⟨hsw, h100, hlen, mRI, mMS, mRW, spRI, spMS, spA, spB, spRW, dAB, dRI, dMS, dRW, hW, hAd,
    hRsW, hRW⟩ := hok'
  have heR : e < q.Rs.length := he
  have heM : e < q.Ms.length := by omega
  set acc := q.acc e with hacc
  have hsucc := sr2h2qcfkm_acc_succ q hlen heR
  have hlenacc := sr2h2qcfkm_len_le q e
  rw [← hacc] at hlenacc hsucc
  set i := q.Rs[e] with hi
  set mm := q.Ms[e] with hmm
  have hiR : i ∈ q.Rs := List.getElem_mem heR
  have hRIe : σm (q.RI + e) = (i : ℤ) := by
    rw [hfr _ (dRI e he).1 (dRI e he).2]; exact mRI.getElem heR
  have hMSe : σm (q.MS0 + e) = (mm : ℤ) := by
    rw [hfr _ (dMS e he).1 (dMS e he).2]; exact mMS.getElem heM
  have hadr1 : ((q.RI : ℤ) + e).toNat = q.RI + e := by omega
  have hadr2 : ((q.MS0 : ℤ) + e).toNat = q.MS0 + e := by omega
  have hr1 : σm (((q.RI : ℤ) + e).toNat) = (i : ℤ) := by rw [hadr1]; exact hRIe
  have hr2 : σm (((q.MS0 : ℤ) + e).toNat) = (mm : ℤ) := by rw [hadr2]; exact hMSe
  unfold sr2h2qcfkmRound sr2h2qcfkmL
  light_set (i : ℤ) using hr1, hadr1
  light_set (mm : ℤ) using hr2, hadr2
  simp only [setLocal]
  have hiw := hRsW i hiR
  light_if h1 h2 : ((sr2h2qcfkmPrev acc : ℕ) : ℤ) = (i : ℤ) + 1
  · have hP : sr2h2qcfkmPrev acc = i + 1 := by exact_mod_cast h1
    obtain ⟨r, hr, hr1⟩ := (sr2h2qcfkm_prev_iff acc i).1 hP
    have hne : acc ≠ [] := by intro h; rw [h] at hr; simp at hr
    have hpos : 1 ≤ acc.length := List.length_pos_iff.2 hne
    have hsum := sr2h2qcfkm_acc_sum q hlen e (by omega)
    rw [← hacc] at hsum
    have hrmem : r ∈ acc := List.mem_of_getLast? hr
    have hrle : r.2 ≤ (acc.map Prod.snd).sum :=
      List.le_sum_of_mem (List.mem_map.2 ⟨r, hrmem, rfl⟩)
    have hmle : mm ≤ (q.Ms.drop e).sum := by
      rw [List.drop_eq_getElem_cons heM, List.sum_cons]; omega
    have hx : σm (q.MSo + (acc.length - 1)) = (r.2 : ℤ) := by
      have := hSA.getElem (i := acc.length - 1) (by simp; omega)
      rw [this]
      simp only [List.getElem_map]
      have hg : acc[acc.length - 1] = r := by
        rw [List.getLast?_eq_getElem?] at hr
        rw [List.getElem?_eq_getElem (by omega)] at hr
        exact Option.some.inj hr
      rw [hg]
    have hsame := sr2h2qcfkm_same_ends (lim := lim) (P := P) (d := d) (RI := q.RI) (ne := q.ne)
      (MS0 := q.MS0) (RW := q.RW) (MSo := q.MSo) (LYo := q.LYo) (e := e) (nL := acc.length)
      (pv := sr2h2qcfkmPrev acc) (i := i) (m := mm) (x := r.2) (μ := σm) hsw h100 hpos
      (by omega) hx (by omega)
    light_piece hsame with σ ⟨hl, hm⟩
    obtain ⟨σl', σm'⟩ := σ
    dsimp only at hl hm
    subst hl; subst hm
    light_skip
    have hacc' : q.acc (e + 1) = acc.dropLast ++ [(i, r.2 + mm)] := by
      rw [hsucc]; exact sr2h2qcfkm_step_same acc i mm r hr hr1
    have hprev' : sr2h2qcfkmPrev (q.acc (e + 1)) = i + 1 := by
      rw [hsucc, sr2h2qcfkm_prev_step]
    have hlen' : (q.acc (e + 1)).length = acc.length := by
      rw [hacc']; simp [List.length_dropLast]; omega
    have hAd1 : q.MSo + (acc.length - 1) < q.MSo + q.ne := by omega
    refine ⟨by simp [frame, sr2h2qcfkmL], i, mm, ?_, ?_, ?_, ?_⟩
    · rw [update_frame_setLocal, hprev', hlen']
      simp [sr2h2qcfkmL, setLocal, hP]
    · dsimp only
      rw [hacc']
      have := sr2h2qcfkm_segN_last hSA (by simpa using hne) (r.2 + mm)
      simpa [List.map_dropLast] using this
    · intro k hk t ht
      dsimp only
      have hk' : k < acc.length := by rw [hlen'] at hk; exact hk
      have hg : acc[acc.length - 1]'(by omega) = r := by
        rw [List.getLast?_eq_getElem?] at hr
        rw [List.getElem?_eq_getElem (by omega)] at hr
        exact Option.some.inj hr
      have hrow : ∀ (l : List (ℕ × ℕ)) (hl : l = acc.dropLast ++ [(i, r.2 + mm)])
          (hk2 : k < l.length), (l[k]'hk2).1 = (acc[k]'hk').1 := by
        intro l hl hk2
        subst hl
        by_cases hkl : k = acc.length - 1
        · subst hkl
          rw [List.getElem_append_right (by simp [List.length_dropLast])]
          simp [List.length_dropLast, hg, hr1]
        · rw [List.getElem_append_left (by simp [List.length_dropLast]; omega), List.getElem_dropLast]
      rw [Function.update_of_ne (by rcases dAB with h | h <;> omega), hrow _ hacc' hk, hLY k hk' t ht]
    · intro a ha1 ha2
      dsimp only
      rw [Function.update_of_ne (by intro h; apply ha1; unfold Sr2h2qcfkmP.InA; omega)]
      exact hfr a ha1 ha2
  · have hP2 : sr2h2qcfkmPrev acc ≠ i + 1 := by
      intro h; apply h2; exact_mod_cast congrArg (fun n : ℕ => (n : ℤ)) h
    have hnew := sr2h2qcfkm_step_new acc i mm hP2
    have hsum := sr2h2qcfkm_acc_sum q hlen e (by omega)
    rw [← hacc] at hsum
    have hmle : mm ≤ (q.Ms.drop e).sum := by
      rw [List.drop_eq_getElem_cons heM, List.sum_cons]; omega
    have hnL : acc.length < q.ne := by omega
    have hA1 : q.InA (q.MSo + acc.length) := by unfold Sr2h2qcfkmP.InA; omega
    have hB1 : ∀ t : Fin 4, q.InB (q.LYo + 6 * acc.length + 1 + t.val) := by
      intro t; unfold Sr2h2qcfkmP.InB; have := t.isLt; omega
    have hspA' : q.MSo + acc.length < lim.space := by omega
    have hspB' : q.LYo + 6 * acc.length + 5 ≤ lim.space := by omega
    have hmw' : (mm : ℤ) ≤ lim.word := by omega
    have hbig2' : (6 : ℤ) * acc.length + acc.length + i + 2 ≤ lim.word := by
      have := List.le_sum_of_mem hiR
      omega
    have hnewE := sr2h2qcfkm_new_ends (lim := lim) (P := P) (d := d) (RI := q.RI) (ne := q.ne)
      (MS0 := q.MS0) (RW := q.RW) (MSo := q.MSo) (LYo := q.LYo) (e := e) (nL := acc.length)
      (pv := sr2h2qcfkmPrev acc) (i := i) (m := mm) (μ := σm) (fun t => q.rw i t.val) hsw h100
      (fun t => by
        rw [hfr _ (dRW i hiR t.val t.isLt).1 (dRW i hiR t.val t.isLt).2]
        exact mRW i hiR t.val t.isLt)
      (fun t => hRW i hiR t.val t.isLt) hspA' hspB' (spRW i hiR) hmw'
      (by have := hAd i hiR; push_cast at this ⊢; omega) hbig2'
      (fun t h => (dRW i hiR t.val t.isLt).1 (by rw [h]; exact hA1))
      (fun t t' h => (dRW i hiR t.val t.isLt).2 (by rw [h]; exact hB1 t'))
      (fun t h => by
        have h3 := hB1 t
        have h4 := hA1
        unfold Sr2h2qcfkmP.InB at h3
        unfold Sr2h2qcfkmP.InA at h4
        rcases dAB with h' | h' <;> omega)
    light_piece hnewE with σ ⟨hl, hm0, hmw, hmo⟩
    obtain ⟨σl', σm'⟩ := σ
    dsimp only at hl hm0 hmw hmo
    subst hl
    light_skip
    have hacc' : q.acc (e + 1) = acc ++ [(i, mm)] := by rw [hsucc]; exact hnew
    have hlen' : (q.acc (e + 1)).length = acc.length + 1 := by rw [hacc']; simp
    have hprev' : sr2h2qcfkmPrev (q.acc (e + 1)) = i + 1 := by rw [hsucc, sr2h2qcfkm_prev_step]
    refine ⟨by simp [frame, sr2h2qcfkmL], i, mm, ?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [update_frame_setLocal, hprev', hlen']
      simp [sr2h2qcfkmL, setLocal]
    · dsimp only
      rw [hacc', sr2h2qcfkm_segN_iff]
      intro k hk
      have hk1 : k < acc.length + 1 := by simpa using hk
      simp only [List.getElem_map]
      by_cases hkl : k = acc.length
      · subst hkl
        rw [List.getElem_append_right (by simp)]
        simp [hm0]
      · have hk' : k < acc.length := by omega
        rw [List.getElem_append_left hk']
        rw [hmo _ (by intro h; omega) (fun t h => by
          have := hB1 t
          unfold Sr2h2qcfkmP.InB at this
          rcases dAB with h' | h' <;> omega)]
        have := sr2h2qcfkm_segN_iff.1 hSA k (by simpa using hk')
        simpa using this
    · intro k hk t ht
      dsimp only
      rw [hlen'] at hk
      have hk2 : k < acc.length + 1 := hk
      by_cases hkl : k = acc.length
      · subst hkl
        have := hmw ⟨t, ht⟩
        simp only at this
        rw [this]
        have hrow2 : ∀ (l : List (ℕ × ℕ)) (hl : l = acc ++ [(i, mm)]) (hk3 : acc.length < l.length),
            (l[acc.length]'hk3).1 = i := by
          intro l hl hk3
          subst hl
          rw [List.getElem_append_right (by simp)]
          simp
        rw [hrow2 _ hacc' (by rw [hlen']; omega)]
      · have hk' : k < acc.length := by omega
        rw [hmo _ (by intro h; omega) (fun t' h => by omega)]
        have hrow : ∀ (l : List (ℕ × ℕ)) (hl : l = acc ++ [(i, mm)]) (hk2' : k < l.length),
            (l[k]'hk2').1 = (acc[k]'hk').1 := by
          intro l hl hk2'
          subst hl
          rw [List.getElem_append_left hk']
        rw [hrow _ hacc' (by rw [hlen']; exact hk), hLY k hk' t ht]
    · intro a ha1 ha2
      dsimp only
      rw [hmo a (by intro h; apply ha1; unfold Sr2h2qcfkmP.InA; omega)
        (fun t h => by apply ha2; unfold Sr2h2qcfkmP.InB; have := t.isLt; omega)]
      exact hfr a ha1 ha2

set_option maxHeartbeats 4000000 in
/-- **The merge.** -/
theorem sr2h2qcfkm_meets (q : Sr2h2qcfkmP lim) (hok : q.Ok) {pi : ℕ}
    (hp : P[pi]? = some sr2h2qcfkmBody) :
    Meets lim P pi d [(q.RI : ℤ), q.ne, q.MS0, q.RW, q.MSo, q.LYo] q.μ0 (210 * q.ne + 20)
      fun r μ' => r = ((q.acc q.ne).length : ℤ) ∧
        SegN μ' q.MSo ((q.acc q.ne).map Prod.snd) ∧
        (∀ k (hk : k < (q.acc q.ne).length), ∀ t < 4,
          μ' (q.LYo + 6 * k + 1 + t) = (q.rw (q.acc q.ne)[k].1 t : ℕ)) ∧
        ∀ a, ¬ q.InA a → ¬ q.InB a → μ' a = q.μ0 a := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfkmBody
  have hw := hok.hW
  have hlen := hok.len
  light_set ((0 : ℕ) : ℤ)
  light_set ((0 : ℕ) : ℤ)
  have hloop : Ends lim P d (Stmt.for 6 (v 1) sr2h2qcfkmRound)
      ⟨frame (setLocal (setLocal [(q.RI : ℤ), q.ne, q.MS0, q.RW, q.MSo, q.LYo] 7 ((0 : ℕ) : ℤ)) 8
        ((0 : ℕ) : ℤ)), q.μ0⟩ (210 * q.ne + 10)
      (fun σ => q.I q.ne σ ∧ σ.loc 6 = q.ne) := by
    refine sr2h2qcfkl_forVar (fun j σ => q.I j σ) q.ne (fun _ => 200) ?_ ?_ ?_ ?_ (by omega) ?_
    rotate_left 4
    · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
      omega
    · refine ⟨0, 0, ?_, ?_, ?_, fun _ _ _ => rfl⟩
      · rw [update_frame_setLocal]
        have e : sr2h2qcfkmL q.RI q.ne q.MS0 q.RW q.MSo q.LYo 0 (q.acc 0).length
            (sr2h2qcfkmPrev (q.acc 0)) 0 0 =
            setLocal (setLocal (setLocal [(q.RI : ℤ), q.ne, q.MS0, q.RW, q.MSo, q.LYo] 7
              ((0 : ℕ) : ℤ)) 8 ((0 : ℕ) : ℤ)) 6 ((0 : ℕ) : ℤ) ++ List.replicate 2 0 := by
          simp [sr2h2qcfkmL, setLocal, sr2h2qcfkmPrev, Sr2h2qcfkmP.acc]
        rw [e, frame_append_zeros]
        rfl
      · show SegN _ _ []
        intro i hi; simp [Sr2h2qcfkmP.acc] at hi
      · intro k hk; simp [Sr2h2qcfkmP.acc] at hk
    · rintro j σ hj h6 hI
      exact sr2h2qcfkm_round_ends q hok hj hI
    · rintro σ h6 hI
      exact ⟨hI, h6⟩
    · rintro j σ hj h6 hI
      obtain ⟨i0, m0, hl, -⟩ := hI
      have h1 : σ.loc 1 = (q.ne : ℤ) := by rw [hl]; simp [sr2h2qcfkmL, frame]
      simp [Expr.Safe, Expr.val, h1]
  light_piece hloop with σ ⟨hI, h6⟩
  obtain ⟨σl, σm⟩ := σ
  obtain ⟨i0, m0, hl, hA, hB, hf⟩ := hI
  dsimp only at hl hA hB hf
  subst hl
  have hlw : (((q.acc q.ne).length : ℕ) : ℤ) ≤ lim.word := by
    have := sr2h2qcfkm_len_le q q.ne
    have : (q.ne : ℤ) ≤ lim.word := by unfold Sr2h2qcfkmP.ne at *; omega
    omega
  light_set (((q.acc q.ne).length : ℕ) : ℤ) using sr2h2qcfkmL
  exact ⟨by simp [frame, setLocal, sr2h2qcfkmL], hA, hB, hf⟩

end Round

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
# Hub planner core, stage F, part K: the chunk table (`ModSr2Hub2PlanQCoreFRamKChk`)

Prefix `sr2h2qcfkq`. Args `[0 CW, 1 lo, 2 len, 3 bC, 4 CHK]`, locals `5 = k`, `6 = ch`, `7 = w`.
The records `CW + 6 (lo + i) + 1` hold the names `col i`, `i < len` (distinct). Writes
`CHK + col i := i / bC` using counters (no division). Time `70 len + 40`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The chunk table. -/
def sr2h2qcfkqBody : Stmt :=
  .set 6 (k 0) ;; .set 7 (k 0) ;;
  Stmt.for 5 (v 2)
    (.store (v 4 +' M (v 0 +' (v 1 +' v 5) *' k 6 +' k 1)) (v 6) ;;
      .set 7 (v 7 +' k 1) ;;
      .ite (v 7 =' v 3) (.set 6 (v 6 +' k 1) ;; .set 7 (k 0)) .skip) ;;
  .set 0 (k 0)

section Run
variable {lim : Limits} {P : Program} {d : ℕ}

theorem sr2h2qcfkq_step (bC j : ℕ) (hb : 0 < bC) :
    (j % bC + 1 = bC → (j + 1) / bC = j / bC + 1 ∧ (j + 1) % bC = 0) ∧
    (j % bC + 1 ≠ bC → (j + 1) / bC = j / bC ∧ (j + 1) % bC = j % bC + 1) := by
  have h1 := Nat.div_add_mod j bC
  have h2 := Nat.mod_lt j hb
  obtain ⟨q, r, hq, hr, hj⟩ : ∃ q r, q = j / bC ∧ r = j % bC ∧ j = bC * q + r :=
    ⟨_, _, rfl, rfl, h1.symm⟩
  rw [← hq, ← hr]
  rw [← hr] at h2
  constructor
  · intro h
    have : j + 1 = bC * (q + 1) + 0 := by rw [hj]; nlinarith
    rw [this, Nat.mul_add_div hb, Nat.mul_add_mod]
    simp
  · intro h
    have : j + 1 = bC * q + (r + 1) := by omega
    have hlt : r + 1 < bC := by omega
    rw [this, Nat.mul_add_div hb, Nat.mul_add_mod, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
    simp

set_option maxHeartbeats 8000000 in
/-- **The chunk table.** -/
theorem sr2h2qcfkq_meets {CW lo len bC CHK : ℕ} (col : ℕ → ℕ)
    (hinj : ∀ i < len, ∀ i' < len, col i = col i' → i = i') (hb : 0 < bC) {μ0 : ℕ → ℤ} {pi : ℕ}
    (hp : P[pi]? = some sr2h2qcfkqBody) (hsw : (lim.space : ℤ) ≤ lim.word)
    (h100 : (100 : ℤ) ≤ lim.word)
    (hCW : ∀ i < len, μ0 (CW + 6 * (lo + i) + 1) = (col i : ℕ))
    (hspc : ∀ i < len, CW + 6 * (lo + i) + 1 < lim.space)
    (hrk : ∀ i < len, CHK + col i < lim.space)
    (hdis : ∀ i < len, ∀ i' < len, CHK + col i ≠ CW + 6 * (lo + i') + 1)
    (hw : len + lo + bC + 7 ≤ lim.word) :
    Meets lim P pi d [(CW : ℤ), lo, len, bC, CHK] μ0 (70 * len + 40) fun r μ' =>
      r = 0 ∧ (∀ i < len, μ' (CHK + col i) = ((i / bC : ℕ) : ℤ)) ∧
        ∀ a, (∀ i < len, a ≠ CHK + col i) → μ' a = μ0 a := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfkqBody
  have hst : frame (setLocal (setLocal [(CW : ℤ), lo, len, bC, CHK] 6 ((0 : ℕ) : ℤ)) 7 ((0 : ℕ) : ℤ)) =
      frame [(CW : ℤ), lo, len, bC, CHK, 0, 0, 0] := by
    funext j
    simp only [frame, setLocal]
    by_cases hj : j < 8
    · interval_cases j <;> simp
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
  light_set ((0 : ℕ) : ℤ)
  light_set ((0 : ℕ) : ℤ)
  rw [hst]
  have hloop : Ends lim P d (Stmt.for 5 (v 2)
    (.store (v 4 +' M (v 0 +' (v 1 +' v 5) *' k 6 +' k 1)) (v 6) ;;
      .set 7 (v 7 +' k 1) ;;
      .ite (v 7 =' v 3) (.set 6 (v 6 +' k 1) ;; .set 7 (k 0)) .skip))
      ⟨frame [(CW : ℤ), lo, len, bC, CHK, 0, 0, 0], μ0⟩ (70 * len + 30)
      (fun σ => σ.loc = frame [(CW : ℤ), lo, len, bC, CHK, len, ((len / bC : ℕ) : ℤ), ((len % bC : ℕ) : ℤ)] ∧
        (∀ i < len, σ.mem (CHK + col i) = ((i / bC : ℕ) : ℤ)) ∧
        ∀ a, (∀ i < len, a ≠ CHK + col i) → σ.mem a = μ0 a) := by
    refine sr2h2qcfkl_forVar (fun j σ => σ.loc = frame [(CW : ℤ), lo, len, bC, CHK, j,
        ((j / bC : ℕ) : ℤ), ((j % bC : ℕ) : ℤ)] ∧
        (∀ i < j, σ.mem (CHK + col i) = ((i / bC : ℕ) : ℤ)) ∧
        ∀ a, (∀ i < j, a ≠ CHK + col i) → σ.mem a = μ0 a) len (fun _ => 60)
      ?_ ?_ ?_ ?_ (by omega) ?_
    rotate_left 4
    · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
      omega
    · refine ⟨?_, fun i hi => absurd hi (by omega), fun a _ => rfl⟩
      simp only [update_frame_setLocal, setLocal]
      simp [frame]
    · rintro j σ hj h5 ⟨hl, hr, hf⟩
      obtain ⟨σl, σm⟩ := σ
      dsimp only at hl hr hf h5
      subst hl
      have hAj : σm (CW + 6 * (lo + j) + 1) = (col j : ℕ) := by
        rw [hf (CW + 6 * (lo + j) + 1) (fun i hi => hdis i (by omega) j hj |>.symm)]
        exact hCW j hj
      have hrk' := hrk j hj
      have hsp' := hspc j hj
      obtain ⟨cj, hcj⟩ : ∃ cj, col j = cj := ⟨_, rfl⟩
      rw [hcj] at hAj hrk'
      have hadr : ((CW : ℤ) + ((lo : ℤ) + (j : ℤ)) * 6 + 1).toNat = CW + 6 * (lo + j) + 1 := by omega
      have hr' : σm (((CW : ℤ) + ((lo : ℤ) + (j : ℤ)) * 6 + 1).toNat) = (cj : ℕ) := by
        rw [hadr]; exact hAj
      have hb' : ((CHK : ℤ) + (cj : ℕ)).toNat = CHK + cj := by omega
      light_store (CHK + cj) ((j / bC : ℕ) : ℤ) using hr', hb', hAj
      have hmem1 : ∀ i < j + 1, Function.update σm (CHK + cj) ((j / bC : ℕ) : ℤ) (CHK + col i) =
          ((i / bC : ℕ) : ℤ) := by
        intro i hi
        by_cases hij : i = j
        · subst hij; rw [hcj, Function.update_self]
        · have hne : CHK + col i ≠ CHK + cj := by
            intro h
            have h2 : col i = col j := by rw [hcj]; omega
            exact hij (hinj i (by omega) j hj h2)
          rw [Function.update_of_ne hne]
          exact hr i (by omega)
      have hmem2 : ∀ a, (∀ i < j + 1, a ≠ CHK + col i) →
          Function.update σm (CHK + cj) ((j / bC : ℕ) : ℤ) a = μ0 a := by
        intro a ha
        rw [Function.update_of_ne (by have := ha j (by omega); rw [hcj] at this; exact this)]
        exact hf a (fun i hi => ha i (by omega))
      have hmod := Nat.mod_lt j hb
      have hdv : j / bC ≤ j := Nat.div_le_self _ _
      have hbw : (bC : ℤ) ≤ lim.word := by omega
      have hjw : (j : ℤ) + 1 ≤ lim.word := by omega
      have hdz : (0 : ℤ) ≤ ((j / bC : ℕ) : ℤ) := Int.natCast_nonneg _
      have hdw : ((j / bC : ℕ) : ℤ) + 1 ≤ lim.word := by omega
      light_set ((j % bC + 1 : ℕ) : ℤ)
      light_if h1 h2 : ((j % bC + 1 : ℕ) : ℤ) = (bC : ℤ)
      · have h1' : j % bC + 1 = bC := by exact_mod_cast h1
        light_set ((j / bC + 1 : ℕ) : ℤ)
        light_set ((0 : ℕ) : ℤ)
        obtain ⟨hd1, hd2⟩ := (sr2h2qcfkq_step bC j hb).1 h1'
        rw [hd1, hd2]
        refine ⟨by simp [setLocal], ?_, hmem1, hmem2⟩
        dsimp only
        rw [update_frame_setLocal]
        simp [setLocal]
      · have h2' : j % bC + 1 ≠ bC := fun h => h2 (by exact_mod_cast h)
        light_skip
        obtain ⟨hd1, hd2⟩ := (sr2h2qcfkq_step bC j hb).2 h2'
        rw [hd1, hd2]
        refine ⟨by simp [setLocal], ?_, hmem1, hmem2⟩
        dsimp only
        rw [update_frame_setLocal]
        simp [setLocal]
    · rintro σ h5 ⟨hl, hr, hf⟩
      exact ⟨hl, hr, hf⟩
    · rintro j σ hj h5 ⟨hl, hr, hf⟩
      have h1 : σ.loc 2 = (len : ℤ) := by rw [hl]; simp [frame]
      simp [Expr.Safe, Expr.val, h1]
  light_piece hloop with σ ⟨hl, hr, hf⟩
  obtain ⟨σl, σm⟩ := σ
  dsimp only at hl hr hf
  subst hl
  light_set ((0 : ℕ) : ℤ)
  exact ⟨by simp [frame, setLocal], hr, hf⟩

end Run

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
# Hub planner core, stage F, part K: the number of chunks (`ModSr2Hub2PlanQCoreFRamKCe`)

Prefix `sr2h2qcfkd`. Args `[0 nCs, 1 BR]`, locals `2 = i`, `3 = w`, `4 = res`. Returns `ceil (nCs / BR)`
(`(nCs + BR - 1) / BR`) by counters, the memory is unchanged. Time `40 nCs + 60`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The chunk count by counters. -/
def sr2h2qcfkdBody : Stmt :=
  .set 4 (k 0) ;; .set 3 (k 0) ;;
  Stmt.for 2 (v 0)
    (.set 3 (v 3 +' k 1) ;;
      .ite (v 3 =' v 1) (.set 4 (v 4 +' k 1) ;; .set 3 (k 0)) .skip) ;;
  .ite (v 3 =' k 0) .skip (.set 4 (v 4 +' k 1)) ;;
  .set 0 (v 4)

theorem sr2h2qcfkd_ceil (n b : ℕ) (hb : 0 < b) :
    (if n % b = 0 then n / b else n / b + 1) = (n + b - 1) / b := by
  have h1 := Nat.div_add_mod n b
  have h2 := Nat.mod_lt n hb
  rw [Nat.mul_comm] at h1
  split_ifs with h
  · symm
    apply Nat.div_eq_of_lt_le <;> (try simp only [Nat.add_mul, Nat.one_mul]) <;> omega
  · symm
    apply Nat.div_eq_of_lt_le <;> (try simp only [Nat.add_mul, Nat.one_mul]) <;> omega

section Run
variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
/-- **The chunk count.** -/
theorem sr2h2qcfkd_meets {nCs BR : ℕ} (hb : 0 < BR) {μ0 : ℕ → ℤ} {pi : ℕ}
    (hp : P[pi]? = some sr2h2qcfkdBody) (hsw : (lim.space : ℤ) ≤ lim.word)
    (h100 : (100 : ℤ) ≤ lim.word) (hw : nCs + BR + 7 ≤ lim.word) :
    Meets lim P pi d [(nCs : ℤ), BR] μ0 (40 * nCs + 60) fun r μ' =>
      r = (((nCs + BR - 1) / BR : ℕ) : ℤ) ∧ μ' = μ0 := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfkdBody
  have hst : frame (setLocal (setLocal [(nCs : ℤ), BR] 4 ((0 : ℕ) : ℤ)) 3 ((0 : ℕ) : ℤ)) =
      frame [(nCs : ℤ), BR, 0, 0, 0] := by
    funext j
    simp only [frame, setLocal]
    by_cases hj : j < 5
    · interval_cases j <;> simp
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
  light_set ((0 : ℕ) : ℤ)
  light_set ((0 : ℕ) : ℤ)
  rw [hst]
  have hloop : Ends lim P d (Stmt.for 2 (v 0)
    (.set 3 (v 3 +' k 1) ;;
      .ite (v 3 =' v 1) (.set 4 (v 4 +' k 1) ;; .set 3 (k 0)) .skip))
      ⟨frame [(nCs : ℤ), BR, 0, 0, 0], μ0⟩ (40 * nCs + 30)
      (fun σ => σ.loc = frame [(nCs : ℤ), BR, nCs, ((nCs % BR : ℕ) : ℤ), ((nCs / BR : ℕ) : ℤ)] ∧
        σ.mem = μ0) := by
    refine sr2h2qcfkl_forVar (fun j σ => σ.loc = frame [(nCs : ℤ), BR, j,
        ((j % BR : ℕ) : ℤ), ((j / BR : ℕ) : ℤ)] ∧ σ.mem = μ0) nCs (fun _ => 30)
      ?_ ?_ ?_ ?_ (by omega) ?_
    rotate_left 4
    · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
      omega
    · refine ⟨?_, rfl⟩
      simp only [update_frame_setLocal, setLocal]
      simp [frame]
    · rintro j σ hj h2 ⟨hl, hm⟩
      obtain ⟨σl, σm⟩ := σ
      dsimp only at hl hm h2
      subst hl; subst hm
      have hmod := Nat.mod_lt j hb
      have hdv : j / BR ≤ j := Nat.div_le_self _ _
      have hbw : (BR : ℤ) ≤ lim.word := by omega
      have hjw : (j : ℤ) + 1 ≤ lim.word := by omega
      have hdz : (0 : ℤ) ≤ ((j / BR : ℕ) : ℤ) := Int.natCast_nonneg _
      have hdw : ((j / BR : ℕ) : ℤ) + 1 ≤ lim.word := by omega
      light_set ((j % BR + 1 : ℕ) : ℤ)
      light_if h1 h2 : ((j % BR + 1 : ℕ) : ℤ) = (BR : ℤ)
      · have h1' : j % BR + 1 = BR := by exact_mod_cast h1
        light_set ((j / BR + 1 : ℕ) : ℤ)
        light_set ((0 : ℕ) : ℤ)
        obtain ⟨hd1, hd2⟩ := (sr2h2qcfkq_step BR j hb).1 h1'
        rw [hd1, hd2]
        refine ⟨by simp [setLocal], ?_, rfl⟩
        dsimp only
        rw [update_frame_setLocal]
        simp [setLocal]
      · have h2' : j % BR + 1 ≠ BR := fun h => h2 (by exact_mod_cast h)
        light_skip
        obtain ⟨hd1, hd2⟩ := (sr2h2qcfkq_step BR j hb).2 h2'
        rw [hd1, hd2]
        refine ⟨by simp [setLocal], ?_, rfl⟩
        dsimp only
        rw [update_frame_setLocal]
        simp [setLocal]
    · rintro σ h2 ⟨hl, hm⟩
      exact ⟨hl, hm⟩
    · rintro j σ hj h2 ⟨hl, hm⟩
      have h1 : σ.loc 0 = (nCs : ℤ) := by rw [hl]; simp [frame]
      simp [Expr.Safe, Expr.val, h1]
  light_piece hloop with σ ⟨hl, hm⟩
  obtain ⟨σl, σm⟩ := σ
  dsimp only at hl hm
  subst hl; subst hm
  have hmod := Nat.mod_lt nCs hb
  have hdv : nCs / BR ≤ nCs := Nat.div_le_self _ _
  have hdz : (0 : ℤ) ≤ ((nCs / BR : ℕ) : ℤ) := Int.natCast_nonneg _
  have hdw : ((nCs / BR : ℕ) : ℤ) + 1 ≤ lim.word := by omega
  have hc := sr2h2qcfkd_ceil nCs BR hb
  generalize nCs / BR = q at *
  generalize nCs % BR = r at *
  light_if h1 h2 : ((r : ℕ) : ℤ) = ((0 : ℕ) : ℤ)
  · have h1' : r = 0 := by exact_mod_cast h1
    light_set ((q : ℕ) : ℤ)
    refine ⟨?_, rfl⟩
    rw [← hc, if_pos h1']
    simp [frame, setLocal]
  · have h2' : r ≠ 0 := fun h => h2 (by rw [h])
    light_set ((q + 1 : ℕ) : ℤ)
    light_set ((q + 1 : ℕ) : ℤ)
    refine ⟨?_, rfl⟩
    rw [← hc, if_neg h2']
    simp [frame, setLocal]

end Run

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
# Hub planner core, stage F, part K: pure data of one block (`ModSr2Hub2PlanQCoreFRamKZDef`)

Prefix `sr2h2qcfkz`. The pure data `Sr2h2qcfkzD` of a block `(tau, c)`: the entries `(row, mass)`
(`Rs`, `Ms`), the row words `rw`, the tag of a row, `cap`, `BR`, `tau`, `cc`; the merged groups, the
walk's counts, the key words.
-/

namespace APSPResearch.Modular.SharedRows

open Light

structure Sr2h2qcfkzD where
  Rs : List ℕ
  Ms : List ℕ
  rw : ℕ → ℕ → ℕ
  tgR : ℕ → ℕ
  cap : ℕ
  BR : ℕ
  τ : ℕ
  cc : ℕ

namespace Sr2h2qcfkzD
variable (D : Sr2h2qcfkzD)

/-- The merged groups. -/
def acc : List (ℕ × ℕ) := (D.Rs.zip D.Ms).foldl sr2h2qcfkmStep []
def nE : ℕ := D.Rs.length
def nL : ℕ := D.acc.length
def mm : ℕ → ℕ := fun j => (D.acc.getD j (0, 0)).2
def lw : ℕ → Fin 4 → ℕ := fun j i => D.rw (D.acc.getD j (0, 0)).1 i
/-- The items of the walk: `(block, mass)`. -/
def items : List (ℕ × ℕ) := D.acc.map fun p => (D.rw p.1 0, p.2)
def Cs : List ℕ := sr2h2qcfkfFold D.cap D.items
def nCs : ℕ := D.Cs.length
def tg : ℕ → ℕ := fun t => D.tgR (D.acc.getD t (0, 0)).1
def nCh : ℕ := (D.nCs + D.BR - 1) / D.BR
def W0 : List ℕ := sr2h2qcfkeWords D.Cs D.BR D.tg D.τ D.cc D.nCh
def W1 : List ℕ := sr2h2qcfkeWords D.Cs D.BR D.tg D.τ (D.cc + 1) D.nCh
def nk0 : ℕ := sr2h2qcfkeKp D.Cs D.BR D.nCh
def vl : ℕ → ℕ := fun t => D.lw t 0
/-- The layer words. -/
def Ly : List ℕ := sr2h2qcfwLy D.mm D.lw D.nL
/-- The key words of the block (both halves). -/
def K6 (pb : ℕ) : List ℕ := sr2h2qcfkzK6 D.W0 pb D.BR D.nCs ++ sr2h2qcfkzK6 D.W1 pb D.BR D.nCs
/-- The packed rows of the block. -/
def Prw (lb : ℕ) : List ℕ := sr2h2qcfkzPrw D.Cs D.vl lb

structure Good : Prop where
  len : D.Ms.length = D.Rs.length
  pos : ∀ m ∈ D.Ms, 0 < m
  capPos : 0 < D.cap
  BRpos : 0 < D.BR

theorem step_pos (acc : List (ℕ × ℕ)) (p : ℕ × ℕ) (ha : ∀ x ∈ acc, 0 < x.2) (hp : 0 < p.2) :
    ∀ x ∈ sr2h2qcfkmStep acc p, 0 < x.2 := by
  unfold sr2h2qcfkmStep
  cases hq : acc.getLast? with
  | none => simpa using hp
  | some r =>
    simp only
    split_ifs
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact ha x (List.mem_of_mem_dropLast hx)
      · simp at hx; subst hx
        have := ha r (List.mem_of_getLast? hq)
        simp; omega
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact ha x hx
      · simp at hx; subst hx; exact hp

theorem step_fst (acc : List (ℕ × ℕ)) (p : ℕ × ℕ) (S : ℕ → Prop) (ha : ∀ x ∈ acc, S x.1)
    (hp : S p.1) : ∀ x ∈ sr2h2qcfkmStep acc p, S x.1 := by
  unfold sr2h2qcfkmStep
  cases hq : acc.getLast? with
  | none => simpa using hp
  | some r =>
    simp only
    split_ifs with h
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact ha x (List.mem_of_mem_dropLast hx)
      · simp at hx; subst hx
        exact ha r (List.mem_of_getLast? hq)
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact ha x hx
      · simp at hx; subst hx; exact hp

theorem foldl_pos : ∀ (l acc : List (ℕ × ℕ)), (∀ x ∈ acc, 0 < x.2) → (∀ x ∈ l, 0 < x.2) →
    ∀ x ∈ l.foldl sr2h2qcfkmStep acc, 0 < x.2
  | [], acc, ha, _ => by simpa using ha
  | p :: t, acc, ha, hl => by
    rw [List.foldl_cons]
    exact foldl_pos t _ (step_pos acc p ha (hl p (by simp))) (fun x hx => hl x (by simp [hx]))

theorem foldl_fst (S : ℕ → Prop) : ∀ (l acc : List (ℕ × ℕ)), (∀ x ∈ acc, S x.1) → (∀ x ∈ l, S x.1) →
    ∀ x ∈ l.foldl sr2h2qcfkmStep acc, S x.1
  | [], acc, ha, _ => by simpa using ha
  | p :: t, acc, ha, hl => by
    rw [List.foldl_cons]
    exact foldl_fst S t _ (step_fst acc p S ha (hl p (by simp))) (fun x hx => hl x (by simp [hx]))

theorem acc_pos (h : D.Good) : ∀ p ∈ D.acc, 0 < p.2 := by
  unfold acc
  refine foldl_pos _ [] (by simp) fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  simp only [List.getElem_zip]
  exact h.pos _ (List.getElem_mem _)

theorem acc_fst (h : D.Good) : ∀ p ∈ D.acc, p.1 ∈ D.Rs := by
  unfold acc
  refine foldl_fst (fun i => i ∈ D.Rs) _ [] (by simp) fun x hx => ?_
  exact (List.of_mem_zip hx).1

/-- The merge of the `Sr2h2qcfkmP` view. -/
def mP {lim : Limits} (RI MS0 RW MSo LYo : ℕ) (μ0 : ℕ → ℤ) : Sr2h2qcfkmP lim :=
  ⟨RI, MS0, RW, MSo, LYo, D.Rs, D.Ms, D.rw, μ0⟩

theorem acc_eq {lim : Limits} (h : D.Good) (RI MS0 RW MSo LYo : ℕ) (μ0 : ℕ → ℤ) :
    (D.mP (lim := lim) RI MS0 RW MSo LYo μ0).acc (D.mP (lim := lim) RI MS0 RW MSo LYo μ0).ne =
      D.acc := by
  unfold Sr2h2qcfkmP.acc Sr2h2qcfkmP.ne Sr2h2qcfkmP.L mP acc
  simp only
  rw [List.take_of_length_le (by simp [h.len])]

theorem nL_le (h : D.Good) : D.nL ≤ D.nE := by
  have := sr2h2qcfkm_len_le (D.mP (lim := ⟨0, 0, 0⟩) 0 0 0 0 0 (fun _ => 0))
    (D.mP (lim := ⟨0, 0, 0⟩) 0 0 0 0 0 (fun _ => 0)).ne
  rw [acc_eq D h] at this
  exact this

theorem acc_sum (h : D.Good) : (D.acc.map Prod.snd).sum = D.Ms.sum := by
  have := sr2h2qcfkm_acc_sum (D.mP (lim := ⟨0, 0, 0⟩) 0 0 0 0 0 (fun _ => 0)) h.len
    D.Rs.length le_rfl
  have h2 : (D.mP (lim := ⟨0, 0, 0⟩) 0 0 0 0 0 (fun _ => 0)).acc D.Rs.length = D.acc := by
    have := acc_eq D (lim := ⟨0, 0, 0⟩) h 0 0 0 0 0 (fun _ => 0)
    exact this
  rw [h2] at this
  have hd : D.Ms.drop D.Rs.length = [] := List.drop_of_length_le (by have := h.len; omega)
  simp only [mP, hd, List.sum_nil, Nat.add_zero] at this
  exact this

theorem mm_pos (h : D.Good) : ∀ j < D.nL, 0 < D.mm j := by
  intro j hj
  unfold mm
  rw [List.getD_eq_getElem _ _ hj]
  exact acc_pos D h _ (List.getElem_mem _)

theorem items_eq : (List.range D.nL).map (fun j => (D.lw j 0, D.mm j)) = D.items := by
  unfold items nL
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  have hi : i < D.acc.length := by simpa using h1
  simp [lw, mm, List.getElem?_eq_getElem hi]

theorem Cs_sum (h : D.Good) : D.Cs.sum = D.nL := by
  unfold Cs
  rw [sr2h2qcfkz_fold_sum_pos]
  · simp [items, nL]
  · intro x hx
    simp only [items, List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact acc_pos D h p hp

theorem nCh_le : D.nCh ≤ D.nCs := by
  unfold nCh
  rcases Nat.eq_zero_or_pos D.BR with h | h
  · simp [h]
  · rcases Nat.eq_zero_or_pos D.nCs with h0 | h0
    · rw [h0, Nat.zero_add]; exact (Nat.div_eq_of_lt (by omega)).le
    · apply Nat.div_le_of_le_mul
      obtain ⟨x, hx⟩ : ∃ x, D.BR = x + 1 := ⟨D.BR - 1, by omega⟩
      obtain ⟨y, hy⟩ : ∃ y, D.nCs = y + 1 := ⟨D.nCs - 1, by omega⟩
      rw [hx, hy]
      have : y + 1 + (x + 1) - 1 = x + y + 1 := by omega
      rw [this]
      nlinarith [Nat.zero_le (x * y)]

theorem sum_mm (h : D.Good) : ∑ j ∈ Finset.range D.nL, D.mm j = D.Ms.sum := by
  rw [← acc_sum D h]
  have : ∀ n, n ≤ D.nL → ∑ j ∈ Finset.range n, D.mm j = ((D.acc.take n).map Prod.snd).sum := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ih (by omega), List.take_succ, List.map_append, List.sum_append]
      have hn' : n < D.acc.length := hn
      simp [mm, List.getD_eq_getElem _ _ hn', List.getElem?_eq_getElem hn']
  rw [this D.nL le_rfl]
  simp [nL]


theorem lw_bound (h : D.Good) (B : ℤ) (hb : ∀ i ∈ D.Rs, ∀ t < 4, ((D.rw i t : ℕ) : ℤ) + 1 ≤ B) :
    ∀ j < D.nL, ∀ i : Fin 4, ((D.lw j i : ℕ) : ℤ) + 1 ≤ B := by
  intro j hj i
  have hm : D.acc.getD j (0, 0) ∈ D.acc := by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
  exact hb _ (acc_fst D h _ hm) i.val i.isLt

end Sr2h2qcfkzD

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
# Part K, pure math: row counts (`ModSr2Hub2PlanQCoreFRamKM1`)

Prefix `sr2h2qcfkm2`. `nCs <= 2 nL` (NOT `nCs <= nL`: a layer of mass exactly `cap` gives the counts `[1, 0]`).
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcfkm2_div_le (acc m cap : ℕ) (hc : 0 < cap) (hm : m ≤ cap) :
    (acc + m) / cap ≤ acc / cap + 1 := by
  have : (acc + m) / cap ≤ (acc + cap) / cap := Nat.div_le_div_right (by omega)
  rwa [Nat.add_div_right _ hc] at this

/-- Potential: output length (+1 if a block is open) is at most twice (output sum + open count). -/
def sr2h2qcfkm2Inv (st : Sr2h2qcfkfS) : Prop :=
  (st.cur = 0 → st.c = 0 ∧ st.out = []) ∧
  st.out.length + (if st.cur = 0 then 0 else 1) ≤ 2 * (st.out.sum + st.c)

theorem sr2h2qcfkm2_step (cap : ℕ) (hc : 0 < cap) (st : Sr2h2qcfkfS) (x : ℕ × ℕ)
    (hx : x.2 ≤ cap) (h : sr2h2qcfkm2Inv st) : sr2h2qcfkm2Inv (sr2h2qcfkfStep cap st x) := by
  obtain ⟨h0, h1⟩ := h
  by_cases hz : x.2 = 0
  · simp [sr2h2qcfkfStep, hz]; exact ⟨h0, h1⟩
  · simp only [sr2h2qcfkfStep, hz, if_false]
    unfold sr2h2qcfkfAdd sr2h2qcfkfNew
    by_cases hb : st.cur = x.1 + 1
    · simp only [hb, if_true]
      have hd3 := sr2h2qcfkm2_div_le st.acc x.2 cap hc hx
      simp only [hb] at h1
      by_cases hq : (st.acc + x.2) / cap = st.acc / cap
      · simp only [hq, if_true, sr2h2qcfkm2Inv]
        refine ⟨fun h => by omega, ?_⟩
        simp; omega
      · have e : (st.acc + x.2) / cap - st.acc / cap - 1 = 0 := by omega
        simp only [hq, if_false, e, List.replicate_zero, List.append_nil, sr2h2qcfkm2Inv]
        refine ⟨fun h => by omega, ?_⟩
        simp; omega
    · simp only [hb, if_false]
      have hd3 := sr2h2qcfkm2_div_le 0 x.2 cap hc hx
      simp only [Nat.zero_div, Nat.zero_add] at hd3 ⊢
      by_cases h2 : st.cur = 0
      · have h3 := (h0 h2).2
        by_cases hq : x.2 / cap = 0
        · simp only [h2, hq, ite_true, h3, sr2h2qcfkm2Inv]
          refine ⟨fun h => by omega, ?_⟩
          simp
        · have e : x.2 / cap - 1 = 0 := by omega
          simp only [h2, hq, ite_true, ite_false, h3, e, List.replicate_zero, sr2h2qcfkm2Inv]
          refine ⟨fun h => by omega, ?_⟩
          simp; omega
      · simp only [h2, ite_false] at h1
        by_cases hq : x.2 / cap = 0
        · simp only [h2, hq, ite_true, ite_false, sr2h2qcfkm2Inv]
          refine ⟨fun h => by omega, ?_⟩
          simp; omega
        · have e : x.2 / cap - 1 = 0 := by omega
          simp only [h2, hq, ite_false, e, List.replicate_zero, sr2h2qcfkm2Inv]
          refine ⟨fun h => by omega, ?_⟩
          simp; omega

theorem sr2h2qcfkm2_foldl (cap : ℕ) (hc : 0 < cap) :
    ∀ (ls : List (ℕ × ℕ)) (st : Sr2h2qcfkfS), (∀ x ∈ ls, x.2 ≤ cap) → sr2h2qcfkm2Inv st →
      sr2h2qcfkm2Inv (ls.foldl (sr2h2qcfkfStep cap) st)
  | [], st, _, h => h
  | x :: t, st, hl, h => by
    rw [List.foldl_cons]
    exact sr2h2qcfkm2_foldl cap hc t _ (fun y hy => hl y (by simp [hy]))
      (sr2h2qcfkm2_step cap hc st x (hl x (by simp)) h)

/-- Counts of a fold: length at most twice the sum. -/
theorem sr2h2qcfkm2_fold_len (cap : ℕ) (hc : 0 < cap) (ls : List (ℕ × ℕ))
    (hl : ∀ x ∈ ls, x.2 ≤ cap) : (sr2h2qcfkfFold cap ls).length ≤ 2 * (sr2h2qcfkfFold cap ls).sum := by
  unfold sr2h2qcfkfFold
  have := sr2h2qcfkm2_foldl cap hc ls ⟨[], 0, 0, 0⟩ hl ⟨fun _ => ⟨rfl, rfl⟩, by simp⟩
  obtain ⟨h0, h1⟩ := this
  generalize ls.foldl (sr2h2qcfkfStep cap) ⟨[], 0, 0, 0⟩ = st at *
  by_cases h : st.cur = 0
  · simp [h, (h0 h).1]; simp [h] at h1; omega
  · simp [h]; simp [h] at h1; omega

theorem sr2h2qcfkm2_nCs_le (D : Sr2h2qcfkzD) (h : D.Good) (hm : ∀ p ∈ D.acc, p.2 ≤ D.cap) :
    D.nCs ≤ 2 * D.nL := by
  have := sr2h2qcfkm2_fold_len D.cap h.capPos D.items (fun x hx => by
    simp only [Sr2h2qcfkzD.items, List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx; exact hm p hp)
  have h2 := D.Cs_sum h
  unfold Sr2h2qcfkzD.nCs; rw [← h2]; exact this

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
# Part K, the bridge, block level (`ModSr2Hub2PlanQCoreFRamKM6`)

Prefix `sr2h2qcfkm2`. `Sr2h2qcfkm2Blk E sub Fr lab τ c D`: the facts tying the pure block data `D` of the
tau-loop program to the geometry (what the bucket sort and the row-record reads provide). Block results:
`D.Cs = sr2h2qcfkCs` and `D.Ly = ` the words of the layers of the packed rows.
-/

namespace APSPResearch.Modular.SharedRows

section Geo

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

/-- The cell masses of row `i` of `tau` on chunk `c` (as in `sr2h2qcfkp_cs_pipe`). -/
noncomputable def sr2h2qcfkm2Cells (τ c : ℕ) : ℕ → List ℕ := fun i =>
  (((sr2hpcRows E sub Fr lab τ)[i]?).map (sr2h2qcfkpCellsC E sub Fr lab τ c)).getD []

/-- **The block hypotheses**: what the tau-loop program establishes about the block data `D` of `(τ, c)`. -/
structure Sr2h2qcfkm2Blk (τ c : ℕ) (D : Sr2h2qcfkzD) : Prop where
  hs : ((sr2hpcRows E sub Fr lab τ).map fun x => x.1.1.val).Pairwise (· ≤ ·)
  hb : 0 < sr2hpcBC (sr2hpcParT E lab τ)
  hbucket : D.Rs.zip D.Ms = sr2h2qcfkpBucket (sr2h2qcfkm2Cells E sub Fr lab τ c)
    (sr2hpcRows E sub Fr lab τ).length
  good : D.Good
  hlen : D.Ms.length = D.Rs.length
  hrw0 : ∀ (i : ℕ) (h : i < (sr2hpcRows E sub Fr lab τ).length),
    D.rw i 0 = ((sr2hpcRows E sub Fr lab τ)[i]'h).1.1.val
  hrw1 : ∀ (i : ℕ) (h : i < (sr2hpcRows E sub Fr lab τ).length),
    D.rw i 1 = ((sr2hpcRows E sub Fr lab τ)[i]'h).1.2.val
  hrw2 : ∀ (i : ℕ) (h : i < (sr2hpcRows E sub Fr lab τ).length),
    D.rw i 2 = ((sr2hpcRows E sub Fr lab τ)[i]'h).2.1.val
  hrw3 : ∀ (i : ℕ) (h : i < (sr2hpcRows E sub Fr lab τ).length),
    D.rw i 3 = ((sr2hpcRows E sub Fr lab τ)[i]'h).2.2.val
  htg : ∀ (i : ℕ) (h : i < (sr2hpcRows E sub Fr lab τ).length),
    D.tgR i = Fr.outer ((sr2hpcRows E sub Fr lab τ)[i]'h).1
  hcap : D.cap = sr2hp2cCap E (sr2hpcParT E lab τ)
  hBR : D.BR = sr2hpcBR (sr2hpcParT E lab τ)
  hτ : D.τ = τ
  hcc : D.cc = 2 * c

theorem sr2h2qcfkm2_flatMap_filter {α β : Type*} (P : α → Bool) (w : α → List β) :
    ∀ l : List α, (l.filter P).flatMap w = l.flatMap fun x => if P x then w x else []
  | [] => by simp
  | x :: t => by
    by_cases h : P x = true
    · simp [List.filter_cons, h, sr2h2qcfkm2_flatMap_filter P w t]
    · simp [List.filter_cons, h, sr2h2qcfkm2_flatMap_filter P w t]

variable {E sub Fr lab}

theorem Sr2h2qcfkm2Blk.cells_pos {τ c : ℕ} {D : Sr2h2qcfkzD} (h : Sr2h2qcfkm2Blk E sub Fr lab τ c D) :
    ∀ i < (sr2hpcRows E sub Fr lab τ).length, ∀ m ∈ sr2h2qcfkm2Cells E sub Fr lab τ c i, 0 < m := by
  intro i hi m hm
  unfold sr2h2qcfkm2Cells at hm
  rw [List.getElem?_eq_getElem hi] at hm
  exact sr2h2qcfkp_cellsC_pos E sub Fr lab τ c _ m hm

theorem Sr2h2qcfkm2Blk.mass_eq {τ c : ℕ} {D : Sr2h2qcfkzD} (h : Sr2h2qcfkm2Blk E sub Fr lab τ c D)
    (i : ℕ) (hi : i < (sr2hpcRows E sub Fr lab τ).length) :
    (sr2h2qcfkm2Cells E sub Fr lab τ c i).sum =
      sr2hp2cMass E sub Fr lab τ c ((sr2hpcRows E sub Fr lab τ)[i]'hi) := by
  unfold sr2h2qcfkm2Cells
  rw [List.getElem?_eq_getElem hi]
  exact (sr2h2qcfkp_mass_eq E sub Fr lab τ c _ (List.getElem_mem hi) h.hb).symm

/-- The merged groups of the block data. -/
theorem Sr2h2qcfkm2Blk.acc_eq {τ c : ℕ} {D : Sr2h2qcfkzD} (h : Sr2h2qcfkm2Blk E sub Fr lab τ c D) :
    D.acc = ((List.range (sr2hpcRows E sub Fr lab τ).length).map fun i =>
      (i, (sr2h2qcfkm2Cells E sub Fr lab τ c i).sum)).filter fun y => 0 < y.2 := by
  unfold Sr2h2qcfkzD.acc
  rw [sr2h2qcfkm_foldl_merge, h.hbucket]
  exact sr2h2qcfkp_merge_bucket _ _ h.cells_pos

theorem Sr2h2qcfkm2Blk.Cs_eq {τ c : ℕ} {D : Sr2h2qcfkzD} (h : Sr2h2qcfkm2Blk E sub Fr lab τ c D) :
    D.Cs = sr2h2qcfkCs E sub Fr lab τ c := by
  rw [sr2h2qcfkp_cs_pipe E sub Fr lab τ c h.hs h.hb]
  have hm : sr2h2qcfkpMerge (sr2h2qcfkpBucket (sr2h2qcfkm2Cells E sub Fr lab τ c)
      (sr2hpcRows E sub Fr lab τ).length) = D.acc := by
    rw [h.acc_eq]; exact (sr2h2qcfkp_merge_bucket _ _ h.cells_pos)
  unfold sr2h2qcfkm2Cells at hm
  rw [hm]
  unfold Sr2h2qcfkzD.Cs Sr2h2qcfkzD.items
  rw [h.hcap]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  have hp' := hp
  rw [h.acc_eq] at hp'
  simp only [List.mem_filter, List.mem_map, List.mem_range] at hp'
  obtain ⟨⟨i, hi, rfl⟩, -⟩ := hp'
  simp only
  rw [List.getElem?_eq_getElem hi, h.hrw0 i hi]
  simp

theorem sr2h2qcfkm2_ly_flat (mm : ℕ → ℕ) (lw : ℕ → Fin 4 → ℕ) (n : ℕ) (h : ∀ j < n, 0 < mm j) :
    sr2h2qcfwLy mm lw n = (List.range n).flatMap fun j => [lw j 0, lw j 1, lw j 2, lw j 3] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sr2h2qcfwLy, ih (fun j hj => h j (by omega)), if_pos (h n (by omega)), List.range_succ,
      List.flatMap_append]
    simp

theorem sr2h2qcfkm2_range_flatMap {α β : Type*} (l : List α) (g : Option α → List β) :
    (List.range l.length).flatMap (fun i => g l[i]?) = l.flatMap fun x => g (some x) := by
  rw [List.flatMap_def, List.flatMap_def, sr2h2qcfkp_range_map]

theorem Sr2h2qcfkm2Blk.ly_eq {τ c : ℕ} {D : Sr2h2qcfkzD} (h : Sr2h2qcfkm2Blk E sub Fr lab τ c D) :
    D.Ly = (sr2h2qcfkLays E sub Fr lab τ c).flatMap
      fun x => [x.1.1.val, x.1.2.val, x.2.1.val, x.2.2.val] := by
  rw [sr2h2qcfkl2_lays_eq E sub Fr lab τ c h.hs]
  unfold Sr2h2qcfkzD.Ly
  rw [sr2h2qcfkm2_ly_flat _ _ _ (D.mm_pos h.good)]
  set R := sr2hpcRows E sub Fr lab τ
  have h1 : (List.range D.nL).flatMap (fun j => [D.lw j 0, D.lw j 1, D.lw j 2, D.lw j 3]) =
      D.acc.flatMap fun p => [D.rw p.1 0, D.rw p.1 1, D.rw p.1 2, D.rw p.1 3] := by
    have := sr2h2qcfkm2_range_flatMap D.acc (fun o => o.elim [] fun p =>
      [D.rw p.1 0, D.rw p.1 1, D.rw p.1 2, D.rw p.1 3])
    simp only [Sr2h2qcfkzD.nL]
    refine Eq.trans (List.flatMap_congr fun j hj => ?_) this
    have hj' := List.mem_range.1 hj
    simp [Sr2h2qcfkzD.lw, List.getElem?_eq_getElem hj']
  rw [h1, h.acc_eq, sr2h2qcfkm2_flatMap_filter, List.flatMap_map,
    sr2h2qcfkm2_flatMap_filter]
  have h2 := sr2h2qcfkm2_range_flatMap R (fun o => o.elim [] fun x =>
    if 0 < sr2hp2cMass E sub Fr lab τ c x then [x.1.1.val, x.1.2.val, x.2.1.val, x.2.2.val] else [])
  simp only [Option.elim_some] at h2
  simp only [decide_eq_true_eq]
  refine Eq.trans ?_ h2
  refine List.flatMap_congr fun i hi => ?_
  have hi' := List.mem_range.1 hi
  rw [show R[i]? = some (R[i]'hi') from List.getElem?_eq_getElem hi', Option.elim_some,
    h.mass_eq i hi', h.hrw0 i hi', h.hrw1 i hi', h.hrw2 i hi', h.hrw3 i hi']

end Geo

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
# Part K, the bridge: the block of each packed row (`ModSr2Hub2PlanQCoreFRamKM8`)

Prefix `sr2h2qcfkm2`. Pure lemmas: `sr2h2qcfkwV` (the `v` of the `PRW` records, empty rows inherit) is the
block of the row, if every nonempty row starts a block with a positive count (`F1`, `F2`).
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcfkm2_wV (Cs : List ℕ) (vl rv : ℕ → ℕ)
    (F1 : ∀ r < Cs.length, 0 < Cs.getD r 0 → vl (Cs.take r).sum = rv r)
    (F2 : ∀ r < Cs.length, Cs.getD r 0 = 0 → 0 < r ∧ rv (r - 1) = rv r) :
    ∀ r < Cs.length, sr2h2qcfkwV Cs vl (r + 1) = rv r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr
    simp only [sr2h2qcfkwV]
    by_cases h : 0 < Cs.getD r 0
    · rw [if_pos h]; exact F1 r hr h
    · rw [if_neg h]
      obtain ⟨h1, h2⟩ := F2 r hr (by omega)
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      rw [ih s (by omega) (by omega)]
      simpa using h2

/-- The first count of a nonempty flattened list of per-block counts is not zero. -/
theorem sr2h2qcfkm2_flat_head {α : Type*} (bl : List α) (cnt : α → List ℕ)
    (h : ∀ v ∈ bl, (cnt v).head? ≠ some 0) : (bl.flatMap cnt).head? ≠ some 0 := by
  induction bl with
  | nil => simp
  | cons v t ih =>
    have h1 := h v List.mem_cons_self
    have h2 := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
    rw [List.flatMap_cons]
    cases hc : cnt v with
    | nil => simpa using h2
    | cons a l =>
      rw [hc] at h1
      simpa using h1

/-- In a flattened list of per-block counts, a zero entry has a predecessor of the same block. -/
theorem sr2h2qcfkm2_flat_zero {α : Type*} (cnt : α → List ℕ) (bl : List α)
    (h : ∀ v ∈ bl, (cnt v).head? ≠ some 0) :
    ∀ r < (bl.flatMap cnt).length, (bl.flatMap cnt).getD r 0 = 0 →
      0 < r ∧ (bl.flatMap fun v => (cnt v).map fun _ => v)[r - 1]? =
        (bl.flatMap fun v => (cnt v).map fun _ => v)[r]? := by
  induction bl with
  | nil => intro r hr; simp at hr
  | cons v t ih =>
    intro r hr hz
    have h1 := h v List.mem_cons_self
    have h2 := sr2h2qcfkm2_flat_head t cnt fun w hw => h w (List.mem_cons_of_mem _ hw)
    have ih' := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [List.flatMap_cons] at hr hz ⊢
    by_cases hrl : r < (cnt v).length
    · rw [List.getD_append _ _ _ _ hrl] at hz
      have hr0 : 0 < r := by
        rcases Nat.eq_zero_or_pos r with rfl | h0
        · exfalso
          apply h1
          cases hc : cnt v with
          | nil => rw [hc] at hrl; simp at hrl
          | cons a l =>
            rw [hc] at hz
            simp at hz; simp [hz]
        · exact h0
      refine ⟨hr0, ?_⟩
      have hl : ((cnt v).map fun _ => v).length = (cnt v).length := by simp
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
      simp [List.getElem?_map, hrl, show r - 1 < (cnt v).length by omega]
    · have hrl := Nat.le_of_not_lt hrl
      rw [List.getD_append_right _ _ _ _ hrl] at hz
      have hr' : r - (cnt v).length < (t.flatMap cnt).length := by
        rw [List.length_append] at hr; omega
      by_cases h0 : r = (cnt v).length
      · exfalso
        apply h2
        rw [h0, Nat.sub_self] at hz
        cases hc : t.flatMap cnt with
        | nil => rw [hc] at hr'; simp at hr'
        | cons a l => rw [hc] at hz; simp at hz; simp [hz]
      · obtain ⟨hp, he⟩ := ih' _ hr' hz
        have hl : ((cnt v).map fun _ => v).length = (cnt v).length := by simp
        refine ⟨by omega, ?_⟩
        rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
        simp only [List.length_map]
        have e : r - 1 - (cnt v).length = r - (cnt v).length - 1 := by omega
        rw [e]; exact he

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
# Part K, the bridge: the `PRW` words of a block (`ModSr2Hub2PlanQCoreFRamKM9`)

Prefix `sr2h2qcfkm2`. `Sr2h2qcfkm2Blk.prw_eq`: `D.Prw lb` is the list of `(v, lb + #layers before, #layers)`
of the packed rows of the block.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcfkm2_run_head_pos {α : Type*} (m : α → ℕ) (cap : ℕ) :
    ∀ (l : List α) (acc c : ℕ), 0 < c → (sr2h2qcfkRun m cap acc c l).head? ≠ some 0
  | [], acc, c, hc => by simp [sr2h2qcfkRun]; omega
  | x :: t, acc, c, hc => by
    simp only [sr2h2qcfkRun]
    split_ifs with h
    · exact sr2h2qcfkm2_run_head_pos m cap t _ _ (by omega)
    · simp

theorem sr2h2qcfkm2_flat4 {α : Type*} (w : α → List ℕ) (hw : ∀ x, (w x).length = 4) :
    ∀ (l : List α) (t : ℕ) (ht : t < l.length) (j : ℕ), j < 4 →
      (l.flatMap w).getD (4 * t + j) 0 = (w (l[t]'ht)).getD j 0
  | [], t, ht, j, hj => by simp at ht
  | x :: l, t, ht, j, hj => by
    rw [List.flatMap_cons]
    cases t with
    | zero =>
      rw [List.getD_append _ _ _ _ (by rw [hw]; omega)]
      simp
    | succ t =>
      rw [show 4 * (t + 1) + j = (w x).length + (4 * t + j) by rw [hw]; ring,
        List.getD_append_right _ _ _ _ (by omega)]
      simp only [Nat.add_sub_cancel_left]
      exact sr2h2qcfkm2_flat4 w hw l t (by simpa using ht) j hj

theorem sr2h2qcfkm2_flat4_len {α : Type*} (w : α → List ℕ) (hw : ∀ x, (w x).length = 4)
    (l : List α) : (l.flatMap w).length = 4 * l.length := by
  induction l with
  | nil => simp
  | cons x t ih => simp [List.flatMap_cons, hw, ih]; omega

theorem sr2h2qcfkm2_tagM_mem {α : Type*} (m : α → ℕ) (cap : ℕ) (l : List α) (acc : ℕ) :
    ∀ y ∈ sr2hp2cTagM m cap l acc, y.1 ∈ l := by
  induction l generalizing acc with
  | nil => simp [sr2hp2cTagM]
  | cons x t ih =>
    intro y hy
    simp only [sr2hp2cTagM, List.mem_cons] at hy
    rcases hy with rfl | hy
    · simp
    · exact List.mem_cons_of_mem _ (ih _ y hy)

theorem sr2h2qcfkm2_flat_at {γ β : Type*} (rows : List (γ × List β)) (r : ℕ) (hr : r < rows.length)
    (j : ℕ) (hj : j < (rows[r]'hr).2.length) :
    ∃ hs : ((rows.take r).map fun x => x.2.length).sum + j < (rows.flatMap Prod.snd).length,
      (rows.flatMap Prod.snd)[((rows.take r).map fun x => x.2.length).sum + j]'hs = (rows[r]'hr).2[j] := by
  have e : rows.flatMap Prod.snd = (rows.take r).flatMap Prod.snd ++
      (rows.drop r).flatMap Prod.snd := by
    rw [← List.flatMap_append, List.take_append_drop]
  have hl : ((rows.take r).flatMap Prod.snd).length = ((rows.take r).map fun x => x.2.length).sum := by
    rw [List.length_flatMap]
  have hd : rows.drop r = rows[r] :: rows.drop (r + 1) := List.drop_eq_getElem_cons hr
  have e2 : rows.flatMap Prod.snd = (rows.take r).flatMap Prod.snd ++
      ((rows[r]'hr).2 ++ (rows.drop (r + 1)).flatMap Prod.snd) := by
    rw [e, hd, List.flatMap_cons]
  have hs : ((rows.take r).map fun x => x.2.length).sum + j < (rows.flatMap Prod.snd).length := by
    rw [e2, List.length_append, List.length_append, hl]; omega
  refine ⟨hs, ?_⟩
  simp only [e2]
  rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
  simp [hl]

section Geo

variable {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
  {lab : Sr2lvtLab E.x.n E.x.n nSub}

theorem sr2h2qcfkm2_row_lay_block (τ c : ℕ)
    (row : Fin E.x.n × List ((Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)))
    (hr : row ∈ sr2hp2cRowPcs E sub Fr lab τ c) : ∀ x ∈ row.2, x.1.1 = row.1 := by
  unfold sr2hp2cRowPcs at hr
  obtain ⟨v, -, hr⟩ := List.mem_flatMap.1 hr
  obtain ⟨cl, -, rfl⟩ := List.mem_map.1 hr
  intro x hx
  unfold sr2hp2cLayCh sr2hp2cMCh at hx
  simp only [List.mem_map, List.mem_filter] at hx
  obtain ⟨y, ⟨hy, -⟩, rfl⟩ := hx
  have := sr2h2qcfkm2_tagM_mem _ _ _ _ y hy
  unfold sr2hp2cLays at this
  rw [List.mem_filter] at this
  have h2 := this.2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  exact h2.1

theorem Sr2h2qcfkm2Blk.lays_len {τ c : ℕ} {D : Sr2h2qcfkzD} (h : Sr2h2qcfkm2Blk E sub Fr lab τ c D) :
    (sr2h2qcfkLays E sub Fr lab τ c).length = D.nL := by
  have h2 := sr2h2qcfkz_ly_len D.mm D.lw D.nL (D.mm_pos h.good)
  have h3 : D.Ly.length = 4 * D.nL := h2
  rw [h.ly_eq, sr2h2qcfkm2_flat4_len _ (fun _ => rfl)] at h3
  omega

/-- The block of the first layer of a packed row. -/
theorem Sr2h2qcfkm2Blk.vl_eq {τ c : ℕ} {D : Sr2h2qcfkzD} (h : Sr2h2qcfkm2Blk E sub Fr lab τ c D)
    (t : ℕ) (ht : t < (sr2h2qcfkLays E sub Fr lab τ c).length) :
    D.vl t = ((sr2h2qcfkLays E sub Fr lab τ c)[t]'ht).1.1.val := by
  have hnL := h.lays_len
  have g := sr2h2qcfkz_ly_get D.mm D.lw D.nL (D.mm_pos h.good) t (by omega) 0
  have h4 := sr2h2qcfkm2_flat4 (fun x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub) =>
    [x.1.1.val, x.1.2.val, x.2.1.val, x.2.2.val]) (fun _ => rfl)
    (sr2h2qcfkLays E sub Fr lab τ c) t ht 0 (by norm_num)
  rw [← h.ly_eq] at h4
  simp only [Fin.val_zero, Nat.add_zero] at g h4
  unfold Sr2h2qcfkzD.vl
  rw [← g]
  exact h4.trans (by simp)

theorem Sr2h2qcfkm2Blk.prw_F1 {τ c : ℕ} {D : Sr2h2qcfkzD} (h : Sr2h2qcfkm2Blk E sub Fr lab τ c D) :
    ∀ r < (sr2h2qcfkCs E sub Fr lab τ c).length, 0 < (sr2h2qcfkCs E sub Fr lab τ c).getD r 0 →
      D.vl ((sr2h2qcfkCs E sub Fr lab τ c).take r).sum =
        (((sr2hp2cRowPcs E sub Fr lab τ c)[r]?).map fun x => x.1.val).getD 0 := by
  intro r hr hpos
  set rows := sr2hp2cRowPcs E sub Fr lab τ c with hrows
  have hcs := sr2h2qcfk_cs_eq E sub Fr lab τ c
  have hrl : r < rows.length := by rw [← hcs] at hr; simpa using hr
  have hpos' : 0 < (rows[r]'hrl).2.length := by
    have e : (sr2h2qcfkCs E sub Fr lab τ c).getD r 0 = (rows[r]'hrl).2.length := by
      rw [← hcs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hrl]; rfl
    omega
  have hs : ((sr2h2qcfkCs E sub Fr lab τ c).take r).sum =
      ((rows.take r).map fun x => x.2.length).sum := by
    rw [← hcs, List.map_take]
  obtain ⟨hlt, hat⟩ := sr2h2qcfkm2_flat_at rows r hrl 0 hpos'
  rw [hs]
  have hL : sr2h2qcfkLays E sub Fr lab τ c = rows.flatMap Prod.snd := rfl
  have hlt' : ((rows.take r).map fun x => x.2.length).sum < (sr2h2qcfkLays E sub Fr lab τ c).length := by
    rw [hL]; simpa using hlt
  rw [h.vl_eq _ hlt']
  have : (sr2h2qcfkLays E sub Fr lab τ c)[((rows.take r).map fun x => x.2.length).sum]'hlt' =
      (rows[r]'hrl).2[0]'hpos' := by
    simp only [hL]; simpa using hat
  rw [this, List.getElem?_eq_getElem hrl]
  have hb := sr2h2qcfkm2_row_lay_block τ c (rows[r]'hrl) (List.getElem_mem hrl) _ (List.getElem_mem hpos')
  simp [hb]

theorem Sr2h2qcfkm2_counts_head (τ c : ℕ) (v : Fin E.x.n) :
    (sr2h2qcfkCounts E sub Fr lab τ c v).head? ≠ some 0 := by
  unfold sr2h2qcfkCounts
  split_ifs with hn
  · simp
  · cases hl : sr2hp2cLays E sub Fr lab τ c v with
    | nil => exact absurd hl hn
    | cons x t =>
      simp only [sr2h2qcfkRun]
      split_ifs with hd
      · exact sr2h2qcfkm2_run_head_pos _ _ _ _ _ (by omega)
      · simp

end Geo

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
# Part K, the bridge: `Prw` of a block (`ModSr2Hub2PlanQCoreFRamKM10`)

Prefix `sr2h2qcfkm2`. `Sr2h2qcfkm2Blk.prw_eq`.
-/

namespace APSPResearch.Modular.SharedRows

section Geo

variable {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
  {lab : Sr2lvtLab E.x.n E.x.n nSub}

theorem sr2h2qcfkm2_prw_F2 (τ c : ℕ) :
    ∀ r < (sr2h2qcfkCs E sub Fr lab τ c).length, (sr2h2qcfkCs E sub Fr lab τ c).getD r 0 = 0 →
      0 < r ∧ ((((sr2hp2cRowPcs E sub Fr lab τ c)[r - 1]?).map fun x => x.1.val).getD 0) =
        (((sr2hp2cRowPcs E sub Fr lab τ c)[r]?).map fun x => x.1.val).getD 0 := by
  intro r hr hz
  have hfz := sr2h2qcfkm2_flat_zero (sr2h2qcfkCounts E sub Fr lab τ c)
    (sr2hp2cBlocks E sub Fr lab τ) (fun v _ => Sr2h2qcfkm2_counts_head τ c v) r hr hz
  refine ⟨hfz.1, ?_⟩
  have hrc := congrArg (List.map Prod.fst) (sr2h2qcfk_rowPcs_counts E sub Fr lab τ c)
  rw [List.map_map, List.map_flatMap] at hrc
  have e : (sr2hp2cRowPcs E sub Fr lab τ c).map Prod.fst =
      (sr2hp2cBlocks E sub Fr lab τ).flatMap fun v =>
        (sr2h2qcfkCounts E sub Fr lab τ c v).map fun _ => v := by
    have : (sr2hp2cRowPcs E sub Fr lab τ c).map ((Prod.fst : _ × ℕ → _) ∘
        fun r => (r.1, r.2.length)) = _ := hrc
    rw [← List.map_map] at this
    simpa [List.map_map, Function.comp_def] using this
  have h2 := hfz.2
  rw [← e] at h2
  simp only [List.getElem?_map] at h2
  rw [show (sr2hp2cRowPcs E sub Fr lab τ c)[r - 1]? = _ from rfl]
  cases h1 : (sr2hp2cRowPcs E sub Fr lab τ c)[r - 1]? <;>
    cases h3 : (sr2hp2cRowPcs E sub Fr lab τ c)[r]? <;> simp_all

theorem Sr2h2qcfkm2Blk.prw_eq {τ c : ℕ} {D : Sr2h2qcfkzD} (h : Sr2h2qcfkm2Blk E sub Fr lab τ c D)
    (lb : ℕ) :
    D.Prw lb = (List.range (sr2hp2cRowPcs E sub Fr lab τ c).length).flatMap fun r =>
      [(((sr2hp2cRowPcs E sub Fr lab τ c)[r]?).map fun x => x.1.val).getD 0,
        lb + (((sr2hp2cRowPcs E sub Fr lab τ c).take r).map fun x => x.2.length).sum,
        (((sr2hp2cRowPcs E sub Fr lab τ c)[r]?).map fun x => x.2.length).getD 0] := by
  have hcs := sr2h2qcfk_cs_eq E sub Fr lab τ c
  have hCs := h.Cs_eq
  have hlen : D.Cs.length = (sr2hp2cRowPcs E sub Fr lab τ c).length := by
    rw [hCs, ← hcs]; simp
  unfold Sr2h2qcfkzD.Prw sr2h2qcfkzPrw
  rw [hlen]
  refine List.flatMap_congr fun r hr => ?_
  have hr' := List.mem_range.1 hr
  have hrC : r < D.Cs.length := by omega
  have hw := sr2h2qcfkm2_wV D.Cs D.vl _ (by rw [hCs]; exact h.prw_F1) (by rw [hCs]; exact sr2h2qcfkm2_prw_F2 τ c)
    r hrC
  rw [hw, hCs]
  have e1 : ((sr2h2qcfkCs E sub Fr lab τ c).take r).sum =
      (((sr2hp2cRowPcs E sub Fr lab τ c).take r).map fun x => x.2.length).sum := by
    rw [← hcs, List.map_take]
  have e2 : (sr2h2qcfkCs E sub Fr lab τ c).getD r 0 =
      (((sr2hp2cRowPcs E sub Fr lab τ c)[r]?).map fun x => x.2.length).getD 0 := by
    rw [← hcs, List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [e1, e2]

end Geo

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
# Part K, the bridge: positions in the block list (`ModSr2Hub2PlanQCoreFRamKM13`)

Prefix `sr2h2qcfkm2`. Pure lemmas on `TC = (range m).flatMap fun τ => (range (N τ)).map (τ, ·)`.
`ix N τ c = Σ_{τ'<τ} N τ' + c` is the position of `(τ, c)`.
-/

namespace APSPResearch.Modular.SharedRows

/-- Position of block `(τ, c)`. -/
def sr2h2qcfkm2Ix (N : ℕ → ℕ) (τ c : ℕ) : ℕ := (∑ τ' ∈ Finset.range τ, N τ') + c

/-- The block list. -/
def sr2h2qcfkm2TC (m : ℕ) (N : ℕ → ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun τ => (List.range (N τ)).map fun c => (τ, c)

theorem sr2h2qcfkm2_tc_length (m : ℕ) (N : ℕ → ℕ) :
    (sr2h2qcfkm2TC m N).length = ∑ τ ∈ Finset.range m, N τ := by
  induction m with
  | zero => simp [sr2h2qcfkm2TC]
  | succ m ih =>
    simp only [sr2h2qcfkm2TC, List.range_succ, List.flatMap_append] at ih ⊢
    simp [List.length_append, ih, Finset.sum_range_succ]

theorem sr2h2qcfkm2_tc_succ (m : ℕ) (N : ℕ → ℕ) :
    sr2h2qcfkm2TC (m + 1) N = sr2h2qcfkm2TC m N ++ (List.range (N m)).map fun c => (m, c) := by
  simp [sr2h2qcfkm2TC, List.range_succ]

/-- Reindexing a flat map over positions. -/
theorem sr2h2qcfkm2_reindex (N : ℕ → ℕ) (H : ℕ → List ℕ) (m : ℕ) :
    (List.range (∑ τ ∈ Finset.range m, N τ)).flatMap H =
      (List.range m).flatMap fun τ => (List.range (N τ)).flatMap fun c => H (sr2h2qcfkm2Ix N τ c) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, List.range_add, List.flatMap_append, ih, List.range_succ,
      List.flatMap_append, List.flatMap_map]
    simp [sr2h2qcfkm2Ix]

theorem sr2h2qcfkm2_tc_getElem (m : ℕ) (N : ℕ → ℕ) (τ c : ℕ) (hτ : τ < m) (hc : c < N τ)
    (h : sr2h2qcfkm2Ix N τ c < (sr2h2qcfkm2TC m N).length) :
    (sr2h2qcfkm2TC m N)[sr2h2qcfkm2Ix N τ c] = (τ, c) := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [sr2h2qcfkm2_tc_succ] at h ⊢
    by_cases hlt : τ < m
    · have hix : sr2h2qcfkm2Ix N τ c < (sr2h2qcfkm2TC m N).length := by
        rw [sr2h2qcfkm2_tc_length]
        unfold sr2h2qcfkm2Ix
        have : ∑ τ' ∈ Finset.range (τ + 1), N τ' ≤ ∑ τ' ∈ Finset.range m, N τ' :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        rw [Finset.sum_range_succ] at this; omega
      rw [List.getElem_append_left hix]; exact ih hlt hix
    · have : τ = m := by omega
      subst this
      have hl := sr2h2qcfkm2_tc_length τ N
      rw [List.getElem_append_right (by rw [hl]; simp [sr2h2qcfkm2Ix])]
      simp [hl, sr2h2qcfkm2Ix]

theorem sr2h2qcfkm2_list_sum_range (g : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem sr2h2qcfkm2_tc_sum_all (N : ℕ → ℕ) (f : ℕ × ℕ → ℕ) (m : ℕ) :
    ((sr2h2qcfkm2TC m N).map f).sum = ∑ τ' ∈ Finset.range m, ∑ c' ∈ Finset.range (N τ'), f (τ', c') := by
  induction m with
  | zero => simp [sr2h2qcfkm2TC]
  | succ m ih =>
    rw [sr2h2qcfkm2_tc_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ,
      List.map_map, sr2h2qcfkm2_list_sum_range]
    rfl

/-- Sum of a block function over the first `ix τ c` blocks. -/
theorem sr2h2qcfkm2_tc_take_sum (m : ℕ) (N : ℕ → ℕ) (f : ℕ × ℕ → ℕ) (τ c : ℕ) (hτ : τ < m)
    (hc : c ≤ N τ) :
    (((sr2h2qcfkm2TC m N).take (sr2h2qcfkm2Ix N τ c)).map f).sum =
      ∑ τ' ∈ Finset.range τ, ∑ c' ∈ Finset.range (N τ'), f (τ', c') +
        ∑ c' ∈ Finset.range c, f (τ, c') := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hlt : τ < m
    · have hlen : sr2h2qcfkm2Ix N τ c ≤ (sr2h2qcfkm2TC m N).length := by
        rw [sr2h2qcfkm2_tc_length]
        unfold sr2h2qcfkm2Ix
        have : ∑ τ' ∈ Finset.range (τ + 1), N τ' ≤ ∑ τ' ∈ Finset.range m, N τ' :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        rw [Finset.sum_range_succ] at this; omega
      rw [sr2h2qcfkm2_tc_succ, List.take_append_of_le_length hlen]
      exact ih hlt
    · have : τ = m := by omega
      subst this
      rw [sr2h2qcfkm2_tc_succ]
      have hl := sr2h2qcfkm2_tc_length τ N
      have e : sr2h2qcfkm2Ix N τ c = (sr2h2qcfkm2TC τ N).length + c := by
        rw [hl]; rfl
      rw [e, List.take_append, List.take_of_length_le (by omega)]
      simp only [Nat.add_sub_cancel_left, List.map_append, List.sum_append]
      rw [sr2h2qcfkm2_tc_sum_all, ← List.map_take, List.take_range, min_eq_left hc, List.map_map,
        sr2h2qcfkm2_list_sum_range]
      rfl

theorem sr2h2qcfkm2_tc_nodup (m : ℕ) (N : ℕ → ℕ) : (sr2h2qcfkm2TC m N).Nodup := by
  induction m with
  | zero => simp [sr2h2qcfkm2TC]
  | succ m ih =>
    rw [sr2h2qcfkm2_tc_succ, List.nodup_append]
    refine ⟨ih, (List.nodup_range).map (fun a b h => by simpa using h), ?_⟩
    intro x hx y hy hxy
    subst hxy
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy
    simp only [sr2h2qcfkm2TC, List.mem_flatMap, List.mem_range, List.mem_map] at hx
    obtain ⟨τ, hτ, c', -, he⟩ := hx
    have : τ = m := (Prod.mk.inj he).1
    omega

theorem sr2h2qcfkm2_tc_idxOf (m : ℕ) (N : ℕ → ℕ) (τ c : ℕ) (hτ : τ < m) (hc : c < N τ) :
    (sr2h2qcfkm2TC m N).idxOf (τ, c) = sr2h2qcfkm2Ix N τ c := by
  have hlen : sr2h2qcfkm2Ix N τ c < (sr2h2qcfkm2TC m N).length := by
    rw [sr2h2qcfkm2_tc_length]
    unfold sr2h2qcfkm2Ix
    have : ∑ τ' ∈ Finset.range (τ + 1), N τ' ≤ ∑ τ' ∈ Finset.range m, N τ' :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    rw [Finset.sum_range_succ] at this; omega
  have := (sr2h2qcfkm2_tc_nodup m N).idxOf_getElem (sr2h2qcfkm2Ix N τ c) hlen
  rw [sr2h2qcfkm2_tc_getElem m N τ c hτ hc hlen] at this
  exact this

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
# Part K, the bridge: layers and `PRW` (`ModSr2Hub2PlanQCoreFRamKM15`)

Prefix `sr2h2qcfkm2`. Global equalities of the appended per-block lists with `sr2h2qcfkLayW`, `sr2h2qcfkPrwW`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcfkm2_tc_flatMap {β : Type*} (m : ℕ) (N : ℕ → ℕ) (g : ℕ × ℕ → List β) :
    (sr2h2qcfkm2TC m N).flatMap g =
      (List.range m).flatMap fun τ => (List.range (N τ)).flatMap fun c => g (τ, c) := by
  simp [sr2h2qcfkm2TC, List.flatMap_assoc, List.flatMap_map]

section Geo

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

/-- The number of column chunks of `τ`. -/
noncomputable def sr2h2qcfkm2N (τ : ℕ) : ℕ :=
  sr2hpcNCh (sr2hpcCols E sub Fr lab τ) (sr2hpcBC (sr2hpcParT E lab τ))

theorem sr2h2qcfkm2_TC_eq :
    sr2h2qcfkTC E sub Fr lab = sr2h2qcfkm2TC lab.nT (sr2h2qcfkm2N E sub Fr lab) := rfl

/-- A cursor: the sum of `f` over the blocks before `(τ, c)`. -/
def sr2h2qcfkm2Cur (N : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (τ c : ℕ) : ℕ :=
  ∑ τ' ∈ Finset.range τ, ∑ c' ∈ Finset.range (N τ'), f τ' c' + ∑ c' ∈ Finset.range c, f τ c'

variable {E sub Fr lab}

/-- **Bridge, layers.** -/
theorem sr2h2qcfkm2_bridge_lay (Ds : ℕ → ℕ → Sr2h2qcfkzD)
    (hblk : ∀ τ < lab.nT, ∀ c < sr2h2qcfkm2N E sub Fr lab τ, Sr2h2qcfkm2Blk E sub Fr lab τ c (Ds τ c)) :
    (List.range lab.nT).flatMap (fun τ =>
      (List.range (sr2h2qcfkm2N E sub Fr lab τ)).flatMap fun c => (Ds τ c).Ly) =
      sr2h2qcfkLayW E sub Fr lab := by
  unfold sr2h2qcfkLayW
  rw [sr2h2qcfkm2_TC_eq, sr2h2qcfkm2_tc_flatMap]
  refine List.flatMap_congr fun τ hτ => List.flatMap_congr fun c hc => ?_
  have hb := hblk τ (List.mem_range.1 hτ) c (List.mem_range.1 hc)
  rw [hb.ly_eq]
  unfold sr2h2qcfkLays
  rw [List.flatMap_assoc]

theorem sr2h2qcfkm2_NL_eq {τ c : ℕ} {D : Sr2h2qcfkzD} (h : Sr2h2qcfkm2Blk E sub Fr lab τ c D) :
    sr2h2qcfkNL E sub Fr lab (τ, c) = D.nL := by
  unfold sr2h2qcfkNL
  have := sr2h2qcfk_cs_eq E sub Fr lab τ c
  have h2 : ((sr2hp2cRowPcs E sub Fr lab τ c).map fun r => r.2.length).sum = D.nL := by
    rw [this, ← h.Cs_eq]; exact D.Cs_sum h.good
  exact h2

theorem sr2h2qcfkm2_NR_eq {τ c : ℕ} {D : Sr2h2qcfkzD} (h : Sr2h2qcfkm2Blk E sub Fr lab τ c D) :
    sr2h2qcfkNR E sub Fr lab (τ, c) = D.nCs := by
  unfold sr2h2qcfkNR
  have := sr2h2qcfk_cs_eq E sub Fr lab τ c
  have h2 : (sr2hp2cRowPcs E sub Fr lab τ c).length = D.Cs.length := by
    rw [h.Cs_eq, ← this]; simp
  exact h2

theorem sr2h2qcfkm2_cur_eq (Ds : ℕ → ℕ → Sr2h2qcfkzD) (f : ℕ × ℕ → ℕ) (g : ℕ → ℕ → ℕ)
    (hblk : ∀ τ < lab.nT, ∀ c < sr2h2qcfkm2N E sub Fr lab τ, Sr2h2qcfkm2Blk E sub Fr lab τ c (Ds τ c))
    (hf : ∀ τ < lab.nT, ∀ c < sr2h2qcfkm2N E sub Fr lab τ, f (τ, c) = g τ c)
    (τ c : ℕ) (hτ : τ < lab.nT) (hc : c ≤ sr2h2qcfkm2N E sub Fr lab τ) :
    ((((sr2h2qcfkTC E sub Fr lab).take (sr2h2qcfkm2Ix (sr2h2qcfkm2N E sub Fr lab) τ c)).map f).sum) =
      sr2h2qcfkm2Cur (sr2h2qcfkm2N E sub Fr lab) g τ c := by
  rw [sr2h2qcfkm2_TC_eq, sr2h2qcfkm2_tc_take_sum _ _ _ τ c hτ hc]
  unfold sr2h2qcfkm2Cur
  congr 1
  · refine Finset.sum_congr rfl fun τ' h1 => Finset.sum_congr rfl fun c' h2 => ?_
    exact hf τ' (lt_trans (Finset.mem_range.1 h1) hτ) c' (Finset.mem_range.1 h2)
  · refine Finset.sum_congr rfl fun c' h2 => ?_
    exact hf τ hτ c' (lt_of_lt_of_le (Finset.mem_range.1 h2) hc)

/-- **Bridge, `PRW`.** `lb` of a block is the number of layers of the earlier blocks. -/
theorem sr2h2qcfkm2_bridge_prw (Ds : ℕ → ℕ → Sr2h2qcfkzD)
    (hblk : ∀ τ < lab.nT, ∀ c < sr2h2qcfkm2N E sub Fr lab τ, Sr2h2qcfkm2Blk E sub Fr lab τ c (Ds τ c)) :
    (List.range lab.nT).flatMap (fun τ =>
      (List.range (sr2h2qcfkm2N E sub Fr lab τ)).flatMap fun c =>
        (Ds τ c).Prw (sr2h2qcfkm2Cur (sr2h2qcfkm2N E sub Fr lab) (fun τ c => (Ds τ c).nL) τ c)) =
      sr2h2qcfkPrwW E sub Fr lab := by
  unfold sr2h2qcfkPrwW
  rw [sr2h2qcfkm2_TC_eq, sr2h2qcfkm2_tc_length, sr2h2qcfkm2_reindex]
  refine List.flatMap_congr fun τ hτ => List.flatMap_congr fun c hc => ?_
  have hτ' := List.mem_range.1 hτ
  have hc' := List.mem_range.1 hc
  have hb := hblk τ hτ' c hc'
  have hlen : sr2h2qcfkm2Ix (sr2h2qcfkm2N E sub Fr lab) τ c <
      (sr2h2qcfkTC E sub Fr lab).length := by
    rw [sr2h2qcfkm2_TC_eq]
    rw [sr2h2qcfkm2_tc_length]
    unfold sr2h2qcfkm2Ix
    have : ∑ τ' ∈ Finset.range (τ + 1), sr2h2qcfkm2N E sub Fr lab τ' ≤
        ∑ τ' ∈ Finset.range lab.nT, sr2h2qcfkm2N E sub Fr lab τ' :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    rw [Finset.sum_range_succ] at this; omega
  have hget : (sr2h2qcfkTC E sub Fr lab).getD (sr2h2qcfkm2Ix (sr2h2qcfkm2N E sub Fr lab) τ c) (0, 0) = (τ, c) := by
    rw [List.getD_eq_getElem _ _ hlen]
    exact sr2h2qcfkm2_tc_getElem lab.nT (sr2h2qcfkm2N E sub Fr lab) τ c hτ' hc' hlen
  unfold sr2h2qcfkPrwB
  simp only [hget]
  unfold sr2h2qcfkLayOff
  rw [sr2h2qcfkm2_cur_eq Ds _ (fun τ c => (Ds τ c).nL) hblk
    (fun τ hτ c hc => sr2h2qcfkm2_NL_eq (hblk τ hτ c hc)) τ c hτ' hc'.le]
  rw [hb.prw_eq]

end Geo

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
`Sr2h2qcfzkIn`: ALL word-level facts about the memory `μ` at entry of K (= after OB) that the K bridge needs (never a sum of two distinct
addresses against `word`). The stage-F prefix (ZE2, `Sr2h2qcfzqPre`) must provide a value of this structure for the memory after OB.
Notation: `All = sr2h2qcfzbAll E sub Fr lab` (RD records `[τ, v, s, d1, d2, key]`), `clo` = the root CSR offsets read by G, `sb` = G's sub-pool map.
Fields (exactly): layout ties `hn hnSub hnT`; R: `hRD hRO`; G: `hsbl hsb hpos hcard hCO hPre hSeg hSegM`; P/C: `hCP` (= `Sr2h2qcfzkCP`: ZB10's `Sr2h2qcfzbCP` WITHOUT `prt`; `.toZb` adds it for W; par0-5,7, COFF/SOFF/CW/SW)
+ `hpar6 hpar8 hpar9` (BR, cap, nCh words); OB: `hOB`; counts: `hAll` (`|All| ≤ nE`); word/space: `hsw hWd`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The memory facts of P and C at entry of K: `Sr2h2qcfzbCP` WITHOUT `prt` (PRT is written by W's own ParB, K does not read it). -/
structure Sr2h2qcfzkCP {E : Sr2PlanEnv} {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
    (lab : Sr2lvtLab E.x.n E.x.n nSub) (μ : ℕ → ℤ) (PAR COFF CW SW SOFF : ℕ) : Prop where
  par0 : ∀ τ < lab.nT, μ (PAR + 10 * τ) = (((if (sr2hpcParT E lab τ).tail then 1 else 0 : ℕ)) : ℤ)
  par1 : ∀ τ < lab.nT, μ (PAR + 10 * τ + 1) = (sr2hpcParT E lab τ).N
  par2 : ∀ τ < lab.nT, μ (PAR + 10 * τ + 2) = ((sr2hpcParT E lab τ).f.val : ℕ)
  par3 : ∀ τ < lab.nT, μ (PAR + 10 * τ + 3) = (sr2hpcParT E lab τ).e
  par4 : ∀ τ < lab.nT, μ (PAR + 10 * τ + 4) = (sr2hpcParT E lab τ).wRed
  par5 : ∀ τ < lab.nT, μ (PAR + 10 * τ + 5) = (sr2hpcParT E lab τ).s
  par7 : ∀ τ < lab.nT, μ (PAR + 10 * τ + 7) = sr2hpcBC (sr2hpcParT E lab τ)
  coff : ∀ τ ≤ lab.nT, μ (COFF + τ) = sr2h2qcfzbC0 sub Fr lab τ
  soff : ∀ τ ≤ lab.nT, μ (SOFF + τ) = sr2h2qcfzbS0 sub Fr lab τ
  cw : ∀ τ < lab.nT, ∀ u (hu : u < (sr2hpcCols E sub Fr lab τ).length),
    μ (CW + 6 * (sr2h2qcfzbC0 sub Fr lab τ + u) + 1) = ((sr2hpcCols E sub Fr lab τ)[u]).val
  sw : ∀ τ < lab.nT, ∀ u (hu : u < (sr2hpcSlab E sub Fr lab τ).length),
    μ (SW + 6 * (sr2h2qcfzbS0 sub Fr lab τ + u) + 1) = ((sr2hpcSlab E sub Fr lab τ)[u]).val

/-- With the PRT parity table (written later by W's ParB), the full `Sr2h2qcfzbCP` of W's bridge. -/
theorem Sr2h2qcfzkCP.toZb {E : Sr2PlanEnv} {nSub : ℕ} {sub : Fin E.x.n → Fin nSub} {Fr : Sr2hpxFr E nSub}
    {lab : Sr2lvtLab E.x.n E.x.n nSub} {μ : ℕ → ℤ} {PAR COFF CW SW SOFF PRT : ℕ}
    (h : Sr2h2qcfzkCP sub Fr lab μ PAR COFF CW SW SOFF) (hp : ∀ i < E.x.n, μ (PRT + i) = ((i % 2 : ℕ) : ℤ)) :
    Sr2h2qcfzbCP sub Fr lab μ PAR COFF CW SW SOFF PRT :=
  ⟨h.par0, h.par1, h.par2, h.par3, h.par4, h.par5, h.par7, h.coff, h.soff, h.cw, h.sw, hp⟩

structure Sr2h2qcfzkIn {E : Sr2PlanEnv} {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
    (lab : Sr2lvtLab E.x.n E.x.n nSub) (lim : Limits) (μ : ℕ → ℤ) (z : Sr2h2qcfzlLay) (clo sb : ℕ → ℕ) : Prop where
  hn : z.n = E.x.n
  hnSub : z.nSub = nSub
  hnT : z.nT = lab.nT
  hspace : z.space = lim.space
  -- R
  hRD : sr2h2qcfrrRows μ z.RD (sr2h2qcfzbAll E sub Fr lab)
  hRO : ∀ τ ≤ lab.nT, μ (z.RO + τ) =
    ((sr2h2qcfrrLt ((sr2h2qcfzbAll E sub Fr lab).map fun r => r.getD 0 0) τ : ℕ) : ℤ)
  hAll : (sr2h2qcfzbAll E sub Fr lab).length ≤ z.nE
  -- G
  hsbl : ∀ j, sb j < nSub
  hsb : ∀ (j : ℕ) (h : j < E.x.n), sb j = (sub ⟨j, h⟩).val
  hpos : ∀ (d1 j : ℕ) (h1 : d1 < E.x.n) (hj : j < E.x.n),
    0 < sr2h2qcfgD clo (d1 * E.x.n + j) ↔ ((rootInstOfListInst E.x E.w).L ⟨d1, h1⟩ ⟨j, hj⟩).Nonempty
  hcard : ∀ (d1 j : ℕ) (h1 : d1 < E.x.n) (hj : j < E.x.n),
    sr2h2qcfgD clo (d1 * E.x.n + j) = ((rootInstOfListInst E.x E.w).L ⟨d1, h1⟩ ⟨j, hj⟩).card
  hCO : ∀ i ≤ E.x.n * nSub, μ (z.CO + i) = (sr2h2qcfgPre clo E.x.n nSub sb i : ℕ)
  hPre : sr2h2qcfgPre clo E.x.n nSub sb (E.x.n * nSub) ≤ E.x.n * E.x.n
  hSeg : ∀ k < E.x.n * nSub, SegN μ (z.CJ + sr2h2qcfgPre clo E.x.n nSub sb k)
    ((sr2h2qcfgCl clo E.x.n nSub sb (E.x.n * E.x.n) k).map (· % E.x.n))
  hSegM : ∀ k < E.x.n * nSub, SegN μ (z.CM + sr2h2qcfgPre clo E.x.n nSub sb k)
    ((sr2h2qcfgCl clo E.x.n nSub sb (E.x.n * E.x.n) k).map (sr2h2qcfgD clo))
  -- P, C
  hCP : Sr2h2qcfzkCP sub Fr lab μ z.PAR z.COFF z.CW z.SW z.SOFF
  hpar6 : ∀ τ < lab.nT, μ (z.PAR + 10 * τ + 6) = (sr2hpcBR (sr2hpcParT E lab τ) : ℕ)
  hpar8 : ∀ τ < lab.nT, μ (z.PAR + 10 * τ + 8) = (sr2hp2cCap E (sr2hpcParT E lab τ) : ℕ)
  hpar9 : ∀ τ < lab.nT, μ (z.PAR + 10 * τ + 9) = (sr2h2qcfkm2N E sub Fr lab τ : ℕ)
  -- OB
  hOB : ∀ (v : Fin E.x.n) (s : Fin nSub), μ (z.OB + v.val * nSub + s.val) = ((Fr.outer (v, s)).val : ℤ)
  -- word bounds (per value)
  hsw : (lim.space : ℤ) ≤ lim.word
  hWd : 10 ^ 11 * (E.x.n + 1) ^ 4 ≤ lim.word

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
## The stage body (exact statement)
`sr2h2qcfzpBody o kp lc : Stmt` (procedure `o`; helpers `sr2h2qcfzaH o` at `o+1 .. o+37`; the OB body `sr2h2qcfobBody (o+1+1)` is at
`o + 1 + 37` (NOT in `sr2h2qcfzaH`; the library list must be `sr2h2qcfzaH o ++ [sr2h2qcfobBody (o+1+1)] ++ Kc (o+2+37) ++ ...`);
K entry procedure `kp`; `lc` = the LAYI pass call (K's `LAYI` array, KL's statement still moving: `lc` is a parameter, `.skip` allowed).
Args of the stage: `[TALLY_CTX, nPools, POOL_IN, BASE, RA, RB, RC, RD, RE]` (locals `0..8`), result `μ[RE+3]` (PEND) in local 0.
Local registers (index = name; the value of every register after the prologue is in `sr2h2qcfzpRegs`):
`9=n 10=MW 11=LOFF 12=nRd 13=RBLK 14=RI 15=nSub 16=SUB 17=ORIGs 18=FRM 19=nCls 20=clsS 21=EDGh 22=nE 23=EDG 24=CLS 25=nT 26=PHs 27=B 28=LO 29=cap 30=Itot 31=capC 32=capS 33=LayCap 34=PrwCap 35=KeyCap 36=SCRsz 37=RW 38=WS 39=RD 40=RO 41=PRJ 42=BLK 43=BO 44=CNTR 45=PCL 46=PH 47=ORIG 48=CO 49=CJ 50=JINV 51=CM 52=POS 53=PAR 54=RS 55=WSR 56=RBO 57=CB 58=WSC 59=CW 60=COFF 61=CNTC 62=SB 63=WSS 64=SW 65=SOFF 66=CNTS 67=OB 68=SCR 69=LAY 70=KEYS 71=PRW 72=LAYI 73=PRT 74=CNT 75=TJ`, `76` = scratch result of the calls.
Body = prologue `sr2h2qcfzpPro` ;; copies (3 calls of `sr2h2qcfw2Copy` at `o+1+33`: PCL <- class map, `[n nSub, FRM[10], 1, PCL]`; PH <- `[nCls, μ RD, 1, PH]`;
ORIG <- `[nSub, μ(BASE+8), 1, ORIG]`) ;; P (`o+1+19`, args `[n, MW, nT, CLS, PAR]`) ;; R (`o+1+20`, `[nE, EDG=hdr+1, SUB, n, nSub, nT, RW, WS, RD, RO, PRJ, BLK, BO, CNTR]`)
;; G (`o+1+18`, `[LOFF, n, nSub, SUB, CO, CJ, CM, POS]`) ;; C (`o+1+21`, `[μ CNTR (nR), RD, nT, CO, CJ, nSub, nRd, RBLK, RI, n, CB, WSC, CW, COFF, SB, WSS, SW, SOFF, RS, WSR, RBO, PAR, CNTC, CNTS]`)
;; OB (`o+1+37`, `[RB, OB, n nSub]`) ;; K (`kp`, args of `Sr2h2qcfzaKHyp`: `[RD, RO, nT, PAR, CW, COFF, CO, CJ, CM, n, nSub, OB, KEYS, PRW, LAY, CNT, SCR]`)
;; `lc` ;; W (`o+1+36`, `[RE, KEYS, PRW, LAYI, RD, PAR, CW, COFF, SW, SOFF, CO, CJ, n, nSub, PCL, PH, ORIG, MW, CNT, JINV, PRT, TJ, cap]`) ;; `0 := μ[RE+3]`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Address arithmetic. -/
theorem sr2h2qcfzp_tn1 (a : ℕ) : (((a : ℕ) : ℤ) + 1).toNat = a + 1 := by omega
theorem sr2h2qcfzp_tn3 (a : ℕ) : (((a : ℕ) : ℤ) + 3).toNat = a + 3 := by omega
theorem sr2h2qcfzp_tn5 (a : ℕ) : (((a : ℕ) : ℤ) + 5).toNat = a + 5 := by omega
theorem sr2h2qcfzp_tn6 (a : ℕ) : (((a : ℕ) : ℤ) + 6).toNat = a + 6 := by omega
theorem sr2h2qcfzp_tn7 (a : ℕ) : (((a : ℕ) : ℤ) + 7).toNat = a + 7 := by omega
theorem sr2h2qcfzp_tn8 (a : ℕ) : (((a : ℕ) : ℤ) + 8).toNat = a + 8 := by omega
theorem sr2h2qcfzp_tn9 (a : ℕ) : (((a : ℕ) : ℤ) + 9).toNat = a + 9 := by omega
theorem sr2h2qcfzp_tn10 (a : ℕ) : (((a : ℕ) : ℤ) + 10).toNat = a + 10 := by omega
theorem sr2h2qcfzp_tn16 (a : ℕ) : (((a : ℕ) : ℤ) + 16).toNat = a + 16 := by omega
theorem sr2h2qcfzp_tn20 (a : ℕ) : (((a : ℕ) : ℤ) + 20).toNat = a + 20 := by omega
theorem sr2h2qcfzp_tn21 (a : ℕ) : (((a : ℕ) : ℤ) + 21).toNat = a + 21 := by omega

/-- The values read by the prologue that are not fields of the layout record (and the stage arguments). -/
structure Sr2h2qcfzpVals where
  TC : ℕ
  nPools : ℕ
  POOLIN : ℕ
  BASE : ℕ
  RA : ℕ
  RB : ℕ
  RC : ℕ
  RD : ℕ
  RE : ℕ
  MW : ℕ
  LOFF : ℕ
  RBLK : ℕ
  RI : ℕ
  SUB : ℕ
  ORIGs : ℕ
  FRM : ℕ
  clsS : ℕ
  EDGh : ℕ
  CLS : ℕ
  PHs : ℕ
  /-- `E.w` (ctx word 9 is `w + 1`); passed to part P. -/
  w : ℕ

/-- The reads of the prologue, as per-value facts. `TC = TALLY_CTX`: ctx words `7 n, 8 MW, 16 L_OFF, 0 R, 20 READ_BLK, 21 READ_I`;
region A header at `BASE + 5` (`nSub, SUB, SRK, ORIG`); `RB` holds `FRM` (nCls at `FRM+9`, class map at `FRM+10`); `RC` holds the edge header `EDGh`
(count `nE`) and `CLS` (count `nT`); `RD` holds the phase pointer. -/
structure Sr2h2qcfzpRd (lim : Limits) (μ : ℕ → ℤ) (z : Sr2h2qcfzlLay) (a : Sr2h2qcfzpVals) : Prop where
  hRE : a.RE = z.RE
  hsp : lim.space = z.space
  hn1 : 1 ≤ z.n
  hTCb : a.TC + 22 ≤ z.RE
  hn : μ (a.TC + 7) = z.n
  hMW : μ (a.TC + 8) = a.MW
  hLOFF : μ (a.TC + 16) = a.LOFF
  hR : μ a.TC = z.nRd
  hBLK : μ (a.TC + 20) = a.RBLK
  hRI : μ (a.TC + 21) = a.RI
  hBASEb : a.BASE + 9 ≤ z.RE
  hnSub : μ (a.BASE + 5) = z.nSub
  hSUB : μ (a.BASE + 6) = a.SUB
  hORIG : μ (a.BASE + 8) = a.ORIGs
  hRBb : a.RB < z.RE
  hFRM : μ a.RB = a.FRM
  hFRMb : a.FRM + 11 ≤ z.RE
  hnCls : μ (a.FRM + 9) = z.nCls
  hcls : μ (a.FRM + 10) = a.clsS
  hRCb : a.RC + 2 ≤ z.RE
  hEDG : μ a.RC = a.EDGh
  hEDGb : a.EDGh + 1 ≤ z.RE
  hnE : μ a.EDGh = z.nE
  hCLS : μ (a.RC + 1) = a.CLS
  hCLSb : a.CLS + 1 ≤ z.RE
  hnT : μ a.CLS = z.nT
  hRDb : a.RD < z.RE
  hPH : μ a.RD = a.PHs
  hw : μ (a.TC + 9) = (a.w : ℤ) + 1

/-- The per-value arithmetic facts of the record (all `ℤ` forms; every address is at most `word`, one fact each). -/
structure Sr2h2qcfzpZ (lim : Limits) (z : Sr2h2qcfzlLay) : Prop where
  e_hB : (z.B : ℤ) = z.n * z.n * z.n
  e_hLO : (z.LO : ℤ) = z.RE + 4 + z.B
  e_hcap : (z.cap : ℤ) = z.B + z.n + 1
  e_hItot : (z.Itot : ℤ) = z.nE * z.n
  e_hcapC : (z.capC : ℤ) = z.nE * z.n
  e_hcapS : (z.capS : ℤ) = z.nE * z.nRd
  e_hLayCap : (z.LayCap : ℤ) = z.Itot
  e_hPrwCap : (z.PrwCap : ℤ) = 2 * z.Itot
  e_hKeyCap : (z.KeyCap : ℤ) = 4 * z.Itot
  e_hSCRsz : (z.SCRsz : ℤ) = 6 + z.n + 2 * (z.capC + 1) + 19 * z.Itot
  e_hRW : (z.RW : ℤ) = z.LO
  e_hWS : (z.WS : ℤ) = z.RW + 6 * z.nE
  e_hRD : (z.RD : ℤ) = z.WS + 6 * z.nE
  e_hRO : (z.RO : ℤ) = z.RD + 6 * z.nE
  e_hPRJ : (z.PRJ : ℤ) = z.RO + (z.nT + 1)
  e_hBLK : (z.BLK : ℤ) = z.PRJ + 6 * z.nE
  e_hBO : (z.BO : ℤ) = z.BLK + 6 * z.nE
  e_hCNTR : (z.CNTR : ℤ) = z.BO + (z.nT + 1)
  e_hPCL : (z.PCL : ℤ) = z.CNTR + 2
  e_hPH : (z.PH : ℤ) = z.PCL + z.n * z.nSub
  e_hORIG : (z.ORIG : ℤ) = z.PH + z.nCls
  e_hCO : (z.CO : ℤ) = z.ORIG + z.nSub
  e_hCJ : (z.CJ : ℤ) = z.CO + (z.n * z.nSub + 1)
  e_hJINV : (z.JINV : ℤ) = z.CJ + z.n * z.n
  e_hCM : (z.CM : ℤ) = z.JINV + z.n
  e_hPOS : (z.POS : ℤ) = z.CM + z.n * z.n
  e_hPAR : (z.PAR : ℤ) = z.POS + z.n * z.nSub
  e_hRS : (z.RS : ℤ) = z.PAR + (10 * z.nT + 8)
  e_hWSR : (z.WSR : ℤ) = z.RS + 6 * z.nRd
  e_hRBO : (z.RBO : ℤ) = z.WSR + 6 * z.nRd
  e_hCB : (z.CB : ℤ) = z.RBO + (z.n + 1)
  e_hWSC : (z.WSC : ℤ) = z.CB + 6 * z.capC
  e_hCW : (z.CW : ℤ) = z.WSC + 6 * z.capC
  e_hCOFF : (z.COFF : ℤ) = z.CW + 6 * z.capC
  e_hCNTC : (z.CNTC : ℤ) = z.COFF + (z.nT + 1)
  e_hSB : (z.SB : ℤ) = z.CNTC + 1
  e_hWSS : (z.WSS : ℤ) = z.SB + 6 * z.capS
  e_hSW : (z.SW : ℤ) = z.WSS + 6 * z.capS
  e_hSOFF : (z.SOFF : ℤ) = z.SW + 6 * z.capS
  e_hCNTS : (z.CNTS : ℤ) = z.SOFF + (z.nT + 1)
  e_hOB : (z.OB : ℤ) = z.CNTS + 1
  e_hSCR : (z.SCR : ℤ) = z.OB + z.n * z.nSub
  e_hLAY : (z.LAY : ℤ) = z.SCR + z.SCRsz
  e_hKEYS : (z.KEYS : ℤ) = z.LAY + 4 * z.LayCap
  e_hPRW : (z.PRW : ℤ) = z.KEYS + 6 * z.KeyCap
  e_hLAYI : (z.LAYI : ℤ) = z.PRW + (3 * z.PrwCap + 3)
  e_hPRT : (z.PRT : ℤ) = z.LAYI + (z.LayCap + 1)
  e_hCNT : (z.CNT : ℤ) = z.PRT + z.n
  e_hTJ : (z.TJ : ℤ) = z.CNT + 1
  b_B : (z.B : ℤ) ≤ lim.word
  b_LO : (z.LO : ℤ) ≤ lim.word
  b_cap : (z.cap : ℤ) ≤ lim.word
  b_Itot : (z.Itot : ℤ) ≤ lim.word
  b_capC : (z.capC : ℤ) ≤ lim.word
  b_capS : (z.capS : ℤ) ≤ lim.word
  b_LayCap : (z.LayCap : ℤ) ≤ lim.word
  b_PrwCap : (z.PrwCap : ℤ) ≤ lim.word
  b_KeyCap : (z.KeyCap : ℤ) ≤ lim.word
  b_SCRsz : (z.SCRsz : ℤ) ≤ lim.word
  b_RW : (z.RW : ℤ) ≤ lim.word
  b_WS : (z.WS : ℤ) ≤ lim.word
  b_RD : (z.RD : ℤ) ≤ lim.word
  b_RO : (z.RO : ℤ) ≤ lim.word
  b_PRJ : (z.PRJ : ℤ) ≤ lim.word
  b_BLK : (z.BLK : ℤ) ≤ lim.word
  b_BO : (z.BO : ℤ) ≤ lim.word
  b_CNTR : (z.CNTR : ℤ) ≤ lim.word
  b_PCL : (z.PCL : ℤ) ≤ lim.word
  b_PH : (z.PH : ℤ) ≤ lim.word
  b_ORIG : (z.ORIG : ℤ) ≤ lim.word
  b_CO : (z.CO : ℤ) ≤ lim.word
  b_CJ : (z.CJ : ℤ) ≤ lim.word
  b_JINV : (z.JINV : ℤ) ≤ lim.word
  b_CM : (z.CM : ℤ) ≤ lim.word
  b_POS : (z.POS : ℤ) ≤ lim.word
  b_PAR : (z.PAR : ℤ) ≤ lim.word
  b_RS : (z.RS : ℤ) ≤ lim.word
  b_WSR : (z.WSR : ℤ) ≤ lim.word
  b_RBO : (z.RBO : ℤ) ≤ lim.word
  b_CB : (z.CB : ℤ) ≤ lim.word
  b_WSC : (z.WSC : ℤ) ≤ lim.word
  b_CW : (z.CW : ℤ) ≤ lim.word
  b_COFF : (z.COFF : ℤ) ≤ lim.word
  b_CNTC : (z.CNTC : ℤ) ≤ lim.word
  b_SB : (z.SB : ℤ) ≤ lim.word
  b_WSS : (z.WSS : ℤ) ≤ lim.word
  b_SW : (z.SW : ℤ) ≤ lim.word
  b_SOFF : (z.SOFF : ℤ) ≤ lim.word
  b_CNTS : (z.CNTS : ℤ) ≤ lim.word
  b_OB : (z.OB : ℤ) ≤ lim.word
  b_SCR : (z.SCR : ℤ) ≤ lim.word
  b_LAY : (z.LAY : ℤ) ≤ lim.word
  b_KEYS : (z.KEYS : ℤ) ≤ lim.word
  b_PRW : (z.PRW : ℤ) ≤ lim.word
  b_LAYI : (z.LAYI : ℤ) ≤ lim.word
  b_PRT : (z.PRT : ℤ) ≤ lim.word
  b_CNT : (z.CNT : ℤ) ≤ lim.word
  b_TJ : (z.TJ : ℤ) ≤ lim.word
  s_B : z.B ≤ z.space
  s_LO : z.LO ≤ z.space
  s_cap : z.cap ≤ z.space
  s_Itot : z.Itot ≤ z.space
  s_capC : z.capC ≤ z.space
  s_capS : z.capS ≤ z.space
  s_LayCap : z.LayCap ≤ z.space
  s_PrwCap : z.PrwCap ≤ z.space
  s_KeyCap : z.KeyCap ≤ z.space
  s_SCRsz : z.SCRsz ≤ z.space
  s_RW : z.RW ≤ z.space
  s_WS : z.WS ≤ z.space
  s_RD : z.RD ≤ z.space
  s_RO : z.RO ≤ z.space
  s_PRJ : z.PRJ ≤ z.space
  s_BLK : z.BLK ≤ z.space
  s_BO : z.BO ≤ z.space
  s_CNTR : z.CNTR ≤ z.space
  s_PCL : z.PCL ≤ z.space
  s_PH : z.PH ≤ z.space
  s_ORIG : z.ORIG ≤ z.space
  s_CO : z.CO ≤ z.space
  s_CJ : z.CJ ≤ z.space
  s_JINV : z.JINV ≤ z.space
  s_CM : z.CM ≤ z.space
  s_POS : z.POS ≤ z.space
  s_PAR : z.PAR ≤ z.space
  s_RS : z.RS ≤ z.space
  s_WSR : z.WSR ≤ z.space
  s_RBO : z.RBO ≤ z.space
  s_CB : z.CB ≤ z.space
  s_WSC : z.WSC ≤ z.space
  s_CW : z.CW ≤ z.space
  s_COFF : z.COFF ≤ z.space
  s_CNTC : z.CNTC ≤ z.space
  s_SB : z.SB ≤ z.space
  s_WSS : z.WSS ≤ z.space
  s_SW : z.SW ≤ z.space
  s_SOFF : z.SOFF ≤ z.space
  s_CNTS : z.CNTS ≤ z.space
  s_OB : z.OB ≤ z.space
  s_SCR : z.SCR ≤ z.space
  s_LAY : z.LAY ≤ z.space
  s_KEYS : z.KEYS ≤ z.space
  s_PRW : z.PRW ≤ z.space
  s_LAYI : z.LAYI ≤ z.space
  s_PRT : z.PRT ≤ z.space
  s_CNT : z.CNT ≤ z.space
  s_TJ : z.TJ ≤ z.space
  hREsp : z.RE + 4 ≤ z.space
  hREw : (z.RE : ℤ) + 4 ≤ lim.word
  h1 : (1 : ℤ) ≤ z.n
  hnn : (z.n : ℤ) ≤ (z.n : ℤ) * z.n * z.n
  hn2 : (z.n : ℤ) * z.n ≤ (z.n : ℤ) * z.n * z.n
  hp1 : 0 ≤ (z.n : ℤ) * z.nSub
  hp2 : 0 ≤ (z.n : ℤ) * z.n
  hp3 : 0 ≤ (z.nE : ℤ) * z.n
  hp4 : 0 ≤ (z.nE : ℤ) * z.nRd
  hp5 : 0 ≤ (z.n : ℤ) * z.n * z.n

set_option maxHeartbeats 8000000 in
theorem sr2h2qcfzp_le (z : Sr2h2qcfzlLay) : z.B ≤ z.space ∧ z.LO ≤ z.space ∧ z.cap ≤ z.space ∧ z.Itot ≤ z.space ∧ z.capC ≤ z.space ∧ z.capS ≤ z.space ∧ z.LayCap ≤ z.space ∧ z.PrwCap ≤ z.space ∧ z.KeyCap ≤ z.space ∧ z.SCRsz ≤ z.space ∧ z.RW ≤ z.space ∧ z.WS ≤ z.space ∧ z.RD ≤ z.space ∧ z.RO ≤ z.space ∧ z.PRJ ≤ z.space ∧ z.BLK ≤ z.space ∧ z.BO ≤ z.space ∧ z.CNTR ≤ z.space ∧ z.PCL ≤ z.space ∧ z.PH ≤ z.space ∧ z.ORIG ≤ z.space ∧ z.CO ≤ z.space ∧ z.CJ ≤ z.space ∧ z.JINV ≤ z.space ∧ z.CM ≤ z.space ∧ z.POS ≤ z.space ∧ z.PAR ≤ z.space ∧ z.RS ≤ z.space ∧ z.WSR ≤ z.space ∧ z.RBO ≤ z.space ∧ z.CB ≤ z.space ∧ z.WSC ≤ z.space ∧ z.CW ≤ z.space ∧ z.COFF ≤ z.space ∧ z.CNTC ≤ z.space ∧ z.SB ≤ z.space ∧ z.WSS ≤ z.space ∧ z.SW ≤ z.space ∧ z.SOFF ≤ z.space ∧ z.CNTS ≤ z.space ∧ z.OB ≤ z.space ∧ z.SCR ≤ z.space ∧ z.LAY ≤ z.space ∧ z.KEYS ≤ z.space ∧ z.PRW ≤ z.space ∧ z.LAYI ≤ z.space ∧ z.PRT ≤ z.space ∧ z.CNT ≤ z.space ∧ z.TJ ≤ z.space := by
  have bTJ : z.TJ ≤ z.space := by have := z.hfit; omega
  have bCNT : z.CNT ≤ z.space := le_trans (by have := z.hTJ; omega) bTJ
  have bPRT : z.PRT ≤ z.space := le_trans (by have := z.hCNT; omega) bCNT
  have bLAYI : z.LAYI ≤ z.space := le_trans (by have := z.hPRT; omega) bPRT
  have bPRW : z.PRW ≤ z.space := le_trans (by have := z.hLAYI; omega) bLAYI
  have bKEYS : z.KEYS ≤ z.space := le_trans (by have := z.hPRW; omega) bPRW
  have bLAY : z.LAY ≤ z.space := le_trans (by have := z.hKEYS; omega) bKEYS
  have bSCR : z.SCR ≤ z.space := le_trans (by have := z.hLAY; omega) bLAY
  have bOB : z.OB ≤ z.space := le_trans (by have := z.hSCR; omega) bSCR
  have bCNTS : z.CNTS ≤ z.space := le_trans (by have := z.hOB; omega) bOB
  have bSOFF : z.SOFF ≤ z.space := le_trans (by have := z.hCNTS; omega) bCNTS
  have bSW : z.SW ≤ z.space := le_trans (by have := z.hSOFF; omega) bSOFF
  have bWSS : z.WSS ≤ z.space := le_trans (by have := z.hSW; omega) bSW
  have bSB : z.SB ≤ z.space := le_trans (by have := z.hWSS; omega) bWSS
  have bCNTC : z.CNTC ≤ z.space := le_trans (by have := z.hSB; omega) bSB
  have bCOFF : z.COFF ≤ z.space := le_trans (by have := z.hCNTC; omega) bCNTC
  have bCW : z.CW ≤ z.space := le_trans (by have := z.hCOFF; omega) bCOFF
  have bWSC : z.WSC ≤ z.space := le_trans (by have := z.hCW; omega) bCW
  have bCB : z.CB ≤ z.space := le_trans (by have := z.hWSC; omega) bWSC
  have bRBO : z.RBO ≤ z.space := le_trans (by have := z.hCB; omega) bCB
  have bWSR : z.WSR ≤ z.space := le_trans (by have := z.hRBO; omega) bRBO
  have bRS : z.RS ≤ z.space := le_trans (by have := z.hWSR; omega) bWSR
  have bPAR : z.PAR ≤ z.space := le_trans (by have := z.hRS; omega) bRS
  have bPOS : z.POS ≤ z.space := le_trans (by have := z.hPAR; omega) bPAR
  have bCM : z.CM ≤ z.space := le_trans (by have := z.hPOS; omega) bPOS
  have bJINV : z.JINV ≤ z.space := le_trans (by have := z.hCM; omega) bCM
  have bCJ : z.CJ ≤ z.space := le_trans (by have := z.hJINV; omega) bJINV
  have bCO : z.CO ≤ z.space := le_trans (by have := z.hCJ; omega) bCJ
  have bORIG : z.ORIG ≤ z.space := le_trans (by have := z.hCO; omega) bCO
  have bPH : z.PH ≤ z.space := le_trans (by have := z.hORIG; omega) bORIG
  have bPCL : z.PCL ≤ z.space := le_trans (by have := z.hPH; omega) bPH
  have bCNTR : z.CNTR ≤ z.space := le_trans (by have := z.hPCL; omega) bPCL
  have bBO : z.BO ≤ z.space := le_trans (by have := z.hCNTR; omega) bCNTR
  have bBLK : z.BLK ≤ z.space := le_trans (by have := z.hBO; omega) bBO
  have bPRJ : z.PRJ ≤ z.space := le_trans (by have := z.hBLK; omega) bBLK
  have bRO : z.RO ≤ z.space := le_trans (by have := z.hPRJ; omega) bPRJ
  have bRD : z.RD ≤ z.space := le_trans (by have := z.hRO; omega) bRO
  have bWS : z.WS ≤ z.space := le_trans (by have := z.hRD; omega) bRD
  have bRW : z.RW ≤ z.space := le_trans (by have := z.hWS; omega) bWS
  have bLO : z.LO ≤ z.space := le_trans (by have := z.hRW; omega) bRW
  have bB : z.B ≤ z.space := le_trans (by have := z.hLO; omega) bLO
  have bSCRsz : z.SCRsz ≤ z.space := le_trans (by have := z.hLAY; omega) bLAY
  have bItot : z.Itot ≤ z.space := le_trans (by have := z.hSCRsz; omega) bSCRsz
  have bcapC : z.capC ≤ z.space := le_trans (by have := z.hItot; have := z.hcapC; omega) bItot
  have bLayCap : z.LayCap ≤ z.space := le_trans (by have := z.hLayCap; omega) bItot
  have bPrwCap : z.PrwCap ≤ z.space := le_trans (by have := z.hLAYI; omega) bLAYI
  have bKeyCap : z.KeyCap ≤ z.space := le_trans (by have := z.hPRW; omega) bPRW
  have bcapS : z.capS ≤ z.space := le_trans (by have := z.hWSS; omega) bWSS
  have bcap : z.cap ≤ z.space := by have := z.hfit; omega
  exact ⟨bB, bLO, bcap, bItot, bcapC, bcapS, bLayCap, bPrwCap, bKeyCap, bSCRsz, bRW, bWS, bRD, bRO, bPRJ, bBLK, bBO, bCNTR, bPCL, bPH, bORIG, bCO, bCJ, bJINV, bCM, bPOS, bPAR, bRS, bWSR, bRBO, bCB, bWSC, bCW, bCOFF, bCNTC, bSB, bWSS, bSW, bSOFF, bCNTS, bOB, bSCR, bLAY, bKEYS, bPRW, bLAYI, bPRT, bCNT, bTJ⟩

set_option maxHeartbeats 8000000 in
theorem sr2h2qcfzp_Z {lim : Limits} (hStd : Std lim) (z : Sr2h2qcfzlLay) (hsp : lim.space = z.space)
    (hn1 : 1 ≤ z.n) : Sr2h2qcfzpZ lim z := by
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29, l30, l31, l32, l33, l34, l35, l36, l37, l38, l39, l40, l41, l42, l43, l44, l45, l46, l47, l48⟩ := sr2h2qcfzp_le z
  have hwz : (z.space : ℤ) ≤ lim.word := by have := hStd.space_le; rw [hsp] at this; exact this
  have hnn' : z.n ≤ z.n * z.n * z.n := by nlinarith
  have hn2' : z.n * z.n ≤ z.n * z.n * z.n := by nlinarith
  exact {
    e_hB := by exact_mod_cast z.hB,
    e_hLO := by exact_mod_cast z.hLO,
    e_hcap := by exact_mod_cast z.hcap,
    e_hItot := by exact_mod_cast z.hItot,
    e_hcapC := by exact_mod_cast z.hcapC,
    e_hcapS := by exact_mod_cast z.hcapS,
    e_hLayCap := by exact_mod_cast z.hLayCap,
    e_hPrwCap := by exact_mod_cast z.hPrwCap,
    e_hKeyCap := by exact_mod_cast z.hKeyCap,
    e_hSCRsz := by exact_mod_cast z.hSCRsz,
    e_hRW := by exact_mod_cast z.hRW,
    e_hWS := by exact_mod_cast z.hWS,
    e_hRD := by exact_mod_cast z.hRD,
    e_hRO := by exact_mod_cast z.hRO,
    e_hPRJ := by exact_mod_cast z.hPRJ,
    e_hBLK := by exact_mod_cast z.hBLK,
    e_hBO := by exact_mod_cast z.hBO,
    e_hCNTR := by exact_mod_cast z.hCNTR,
    e_hPCL := by exact_mod_cast z.hPCL,
    e_hPH := by exact_mod_cast z.hPH,
    e_hORIG := by exact_mod_cast z.hORIG,
    e_hCO := by exact_mod_cast z.hCO,
    e_hCJ := by exact_mod_cast z.hCJ,
    e_hJINV := by exact_mod_cast z.hJINV,
    e_hCM := by exact_mod_cast z.hCM,
    e_hPOS := by exact_mod_cast z.hPOS,
    e_hPAR := by exact_mod_cast z.hPAR,
    e_hRS := by exact_mod_cast z.hRS,
    e_hWSR := by exact_mod_cast z.hWSR,
    e_hRBO := by exact_mod_cast z.hRBO,
    e_hCB := by exact_mod_cast z.hCB,
    e_hWSC := by exact_mod_cast z.hWSC,
    e_hCW := by exact_mod_cast z.hCW,
    e_hCOFF := by exact_mod_cast z.hCOFF,
    e_hCNTC := by exact_mod_cast z.hCNTC,
    e_hSB := by exact_mod_cast z.hSB,
    e_hWSS := by exact_mod_cast z.hWSS,
    e_hSW := by exact_mod_cast z.hSW,
    e_hSOFF := by exact_mod_cast z.hSOFF,
    e_hCNTS := by exact_mod_cast z.hCNTS,
    e_hOB := by exact_mod_cast z.hOB,
    e_hSCR := by exact_mod_cast z.hSCR,
    e_hLAY := by exact_mod_cast z.hLAY,
    e_hKEYS := by exact_mod_cast z.hKEYS,
    e_hPRW := by exact_mod_cast z.hPRW,
    e_hLAYI := by exact_mod_cast z.hLAYI,
    e_hPRT := by exact_mod_cast z.hPRT,
    e_hCNT := by exact_mod_cast z.hCNT,
    e_hTJ := by exact_mod_cast z.hTJ,
    b_B := le_trans (by exact_mod_cast l0) hwz,
    b_LO := le_trans (by exact_mod_cast l1) hwz,
    b_cap := le_trans (by exact_mod_cast l2) hwz,
    b_Itot := le_trans (by exact_mod_cast l3) hwz,
    b_capC := le_trans (by exact_mod_cast l4) hwz,
    b_capS := le_trans (by exact_mod_cast l5) hwz,
    b_LayCap := le_trans (by exact_mod_cast l6) hwz,
    b_PrwCap := le_trans (by exact_mod_cast l7) hwz,
    b_KeyCap := le_trans (by exact_mod_cast l8) hwz,
    b_SCRsz := le_trans (by exact_mod_cast l9) hwz,
    b_RW := le_trans (by exact_mod_cast l10) hwz,
    b_WS := le_trans (by exact_mod_cast l11) hwz,
    b_RD := le_trans (by exact_mod_cast l12) hwz,
    b_RO := le_trans (by exact_mod_cast l13) hwz,
    b_PRJ := le_trans (by exact_mod_cast l14) hwz,
    b_BLK := le_trans (by exact_mod_cast l15) hwz,
    b_BO := le_trans (by exact_mod_cast l16) hwz,
    b_CNTR := le_trans (by exact_mod_cast l17) hwz,
    b_PCL := le_trans (by exact_mod_cast l18) hwz,
    b_PH := le_trans (by exact_mod_cast l19) hwz,
    b_ORIG := le_trans (by exact_mod_cast l20) hwz,
    b_CO := le_trans (by exact_mod_cast l21) hwz,
    b_CJ := le_trans (by exact_mod_cast l22) hwz,
    b_JINV := le_trans (by exact_mod_cast l23) hwz,
    b_CM := le_trans (by exact_mod_cast l24) hwz,
    b_POS := le_trans (by exact_mod_cast l25) hwz,
    b_PAR := le_trans (by exact_mod_cast l26) hwz,
    b_RS := le_trans (by exact_mod_cast l27) hwz,
    b_WSR := le_trans (by exact_mod_cast l28) hwz,
    b_RBO := le_trans (by exact_mod_cast l29) hwz,
    b_CB := le_trans (by exact_mod_cast l30) hwz,
    b_WSC := le_trans (by exact_mod_cast l31) hwz,
    b_CW := le_trans (by exact_mod_cast l32) hwz,
    b_COFF := le_trans (by exact_mod_cast l33) hwz,
    b_CNTC := le_trans (by exact_mod_cast l34) hwz,
    b_SB := le_trans (by exact_mod_cast l35) hwz,
    b_WSS := le_trans (by exact_mod_cast l36) hwz,
    b_SW := le_trans (by exact_mod_cast l37) hwz,
    b_SOFF := le_trans (by exact_mod_cast l38) hwz,
    b_CNTS := le_trans (by exact_mod_cast l39) hwz,
    b_OB := le_trans (by exact_mod_cast l40) hwz,
    b_SCR := le_trans (by exact_mod_cast l41) hwz,
    b_LAY := le_trans (by exact_mod_cast l42) hwz,
    b_KEYS := le_trans (by exact_mod_cast l43) hwz,
    b_PRW := le_trans (by exact_mod_cast l44) hwz,
    b_LAYI := le_trans (by exact_mod_cast l45) hwz,
    b_PRT := le_trans (by exact_mod_cast l46) hwz,
    b_CNT := le_trans (by exact_mod_cast l47) hwz,
    b_TJ := le_trans (by exact_mod_cast l48) hwz,
    s_B := l0,
    s_LO := l1,
    s_cap := l2,
    s_Itot := l3,
    s_capC := l4,
    s_capS := l5,
    s_LayCap := l6,
    s_PrwCap := l7,
    s_KeyCap := l8,
    s_SCRsz := l9,
    s_RW := l10,
    s_WS := l11,
    s_RD := l12,
    s_RO := l13,
    s_PRJ := l14,
    s_BLK := l15,
    s_BO := l16,
    s_CNTR := l17,
    s_PCL := l18,
    s_PH := l19,
    s_ORIG := l20,
    s_CO := l21,
    s_CJ := l22,
    s_JINV := l23,
    s_CM := l24,
    s_POS := l25,
    s_PAR := l26,
    s_RS := l27,
    s_WSR := l28,
    s_RBO := l29,
    s_CB := l30,
    s_WSC := l31,
    s_CW := l32,
    s_COFF := l33,
    s_CNTC := l34,
    s_SB := l35,
    s_WSS := l36,
    s_SW := l37,
    s_SOFF := l38,
    s_CNTS := l39,
    s_OB := l40,
    s_SCR := l41,
    s_LAY := l42,
    s_KEYS := l43,
    s_PRW := l44,
    s_LAYI := l45,
    s_PRT := l46,
    s_CNT := l47,
    s_TJ := l48,
    hREsp := by have := l1; have := z.hLO; omega,
    hREw := le_trans (by have := l1; have := z.hLO; omega) hwz,
    h1 := by exact_mod_cast hn1,
    hnn := by exact_mod_cast hnn',
    hn2 := by exact_mod_cast hn2',
    hp1 := by positivity,
    hp2 := by positivity,
    hp3 := by positivity,
    hp4 := by positivity,
    hp5 := by positivity
  }

/-- Register file after the prologue (registers `0 .. 75`; the calls put their result in `76`). -/
def sr2h2qcfzpRegs (z : Sr2h2qcfzlLay) (a : Sr2h2qcfzpVals) : List ℤ :=
  [((a.TC : ℕ) : ℤ),
   ((a.nPools : ℕ) : ℤ),
   ((a.POOLIN : ℕ) : ℤ),
   ((a.BASE : ℕ) : ℤ),
   ((a.RA : ℕ) : ℤ),
   ((a.RB : ℕ) : ℤ),
   ((a.RC : ℕ) : ℤ),
   ((a.RD : ℕ) : ℤ),
   ((a.RE : ℕ) : ℤ),
   ((z.n : ℕ) : ℤ),
   ((a.MW : ℕ) : ℤ),
   ((a.LOFF : ℕ) : ℤ),
   ((z.nRd : ℕ) : ℤ),
   ((a.RBLK : ℕ) : ℤ),
   ((a.RI : ℕ) : ℤ),
   ((z.nSub : ℕ) : ℤ),
   ((a.SUB : ℕ) : ℤ),
   ((a.ORIGs : ℕ) : ℤ),
   ((a.FRM : ℕ) : ℤ),
   ((z.nCls : ℕ) : ℤ),
   ((a.clsS : ℕ) : ℤ),
   ((a.EDGh : ℕ) : ℤ),
   ((z.nE : ℕ) : ℤ),
   ((a.EDGh + 1 : ℕ) : ℤ),
   ((a.CLS : ℕ) : ℤ),
   ((z.nT : ℕ) : ℤ),
   ((a.PHs : ℕ) : ℤ),
   ((z.B : ℕ) : ℤ),
   ((z.LO : ℕ) : ℤ),
   ((z.cap : ℕ) : ℤ),
   ((z.Itot : ℕ) : ℤ),
   ((z.capC : ℕ) : ℤ),
   ((z.capS : ℕ) : ℤ),
   ((z.LayCap : ℕ) : ℤ),
   ((z.PrwCap : ℕ) : ℤ),
   ((z.KeyCap : ℕ) : ℤ),
   ((z.SCRsz : ℕ) : ℤ),
   ((z.RW : ℕ) : ℤ),
   ((z.WS : ℕ) : ℤ),
   ((z.RD : ℕ) : ℤ),
   ((z.RO : ℕ) : ℤ),
   ((z.PRJ : ℕ) : ℤ),
   ((z.BLK : ℕ) : ℤ),
   ((z.BO : ℕ) : ℤ),
   ((z.CNTR : ℕ) : ℤ),
   ((z.PCL : ℕ) : ℤ),
   ((z.PH : ℕ) : ℤ),
   ((z.ORIG : ℕ) : ℤ),
   ((z.CO : ℕ) : ℤ),
   ((z.CJ : ℕ) : ℤ),
   ((z.JINV : ℕ) : ℤ),
   ((z.CM : ℕ) : ℤ),
   ((z.POS : ℕ) : ℤ),
   ((z.PAR : ℕ) : ℤ),
   ((z.RS : ℕ) : ℤ),
   ((z.WSR : ℕ) : ℤ),
   ((z.RBO : ℕ) : ℤ),
   ((z.CB : ℕ) : ℤ),
   ((z.WSC : ℕ) : ℤ),
   ((z.CW : ℕ) : ℤ),
   ((z.COFF : ℕ) : ℤ),
   ((z.CNTC : ℕ) : ℤ),
   ((z.SB : ℕ) : ℤ),
   ((z.WSS : ℕ) : ℤ),
   ((z.SW : ℕ) : ℤ),
   ((z.SOFF : ℕ) : ℤ),
   ((z.CNTS : ℕ) : ℤ),
   ((z.OB : ℕ) : ℤ),
   ((z.SCR : ℕ) : ℤ),
   ((z.LAY : ℕ) : ℤ),
   ((z.KEYS : ℕ) : ℤ),
   ((z.PRW : ℕ) : ℤ),
   ((z.LAYI : ℕ) : ℤ),
   ((z.PRT : ℕ) : ℤ),
   ((z.CNT : ℕ) : ℤ),
   ((z.TJ : ℕ) : ℤ)]

def sr2h2qcfzpP0 : Stmt :=
  .set 9 (M (v 0 +' k 7)) ;;
  .set 10 (M (v 0 +' k 8)) ;;
  .set 11 (M (v 0 +' k 16)) ;;
  .set 12 (M (v 0)) ;;
  .set 13 (M (v 0 +' k 20)) ;;
  .set 14 (M (v 0 +' k 21)) ;;
  .set 15 (M (v 3 +' k 5)) ;;
  .set 16 (M (v 3 +' k 6)) ;;
  .set 17 (M (v 3 +' k 8))

def sr2h2qcfzpP1 : Stmt :=
  .set 18 (M (v 5)) ;;
  .set 19 (M (v 18 +' k 9)) ;;
  .set 20 (M (v 18 +' k 10)) ;;
  .set 21 (M (v 6)) ;;
  .set 22 (M (v 21)) ;;
  .set 23 (v 21 +' k 1) ;;
  .set 24 (M (v 6 +' k 1)) ;;
  .set 25 (M (v 24)) ;;
  .set 26 (M (v 7))

def sr2h2qcfzpP2 : Stmt :=
  .set 27 (v 9 *' v 9 *' v 9) ;;
  .set 28 (v 8 +' k 4 +' v 27) ;;
  .set 29 (v 27 +' v 9 +' k 1) ;;
  .set 30 (v 22 *' v 9) ;;
  .set 31 (v 22 *' v 9) ;;
  .set 32 (v 22 *' v 12) ;;
  .set 33 (v 30) ;;
  .set 34 (k 2 *' v 30) ;;
  .set 35 (k 4 *' v 30) ;;
  .set 36 (k 6 +' v 9 +' k 2 *' (v 31 +' k 1) +' k 19 *' v 30)

def sr2h2qcfzpP3 : Stmt :=
  .set 37 (v 28) ;;
  .set 38 (v 37 +' k 6 *' v 22) ;;
  .set 39 (v 38 +' k 6 *' v 22) ;;
  .set 40 (v 39 +' k 6 *' v 22) ;;
  .set 41 (v 40 +' (v 25 +' k 1)) ;;
  .set 42 (v 41 +' k 6 *' v 22) ;;
  .set 43 (v 42 +' k 6 *' v 22) ;;
  .set 44 (v 43 +' (v 25 +' k 1)) ;;
  .set 45 (v 44 +' k 2)

def sr2h2qcfzpP4 : Stmt :=
  .set 46 (v 45 +' v 9 *' v 15) ;;
  .set 47 (v 46 +' v 19) ;;
  .set 48 (v 47 +' v 15) ;;
  .set 49 (v 48 +' (v 9 *' v 15 +' k 1)) ;;
  .set 50 (v 49 +' v 9 *' v 9) ;;
  .set 51 (v 50 +' v 9) ;;
  .set 52 (v 51 +' v 9 *' v 9) ;;
  .set 53 (v 52 +' v 9 *' v 15) ;;
  .set 54 (v 53 +' (k 10 *' v 25 +' k 8))

def sr2h2qcfzpP5 : Stmt :=
  .set 55 (v 54 +' k 6 *' v 12) ;;
  .set 56 (v 55 +' k 6 *' v 12) ;;
  .set 57 (v 56 +' (v 9 +' k 1)) ;;
  .set 58 (v 57 +' k 6 *' v 31) ;;
  .set 59 (v 58 +' k 6 *' v 31) ;;
  .set 60 (v 59 +' k 6 *' v 31) ;;
  .set 61 (v 60 +' (v 25 +' k 1)) ;;
  .set 62 (v 61 +' k 1) ;;
  .set 63 (v 62 +' k 6 *' v 32)

def sr2h2qcfzpP6 : Stmt :=
  .set 64 (v 63 +' k 6 *' v 32) ;;
  .set 65 (v 64 +' k 6 *' v 32) ;;
  .set 66 (v 65 +' (v 25 +' k 1)) ;;
  .set 67 (v 66 +' k 1) ;;
  .set 68 (v 67 +' v 9 *' v 15) ;;
  .set 69 (v 68 +' v 36) ;;
  .set 70 (v 69 +' k 4 *' v 33) ;;
  .set 71 (v 70 +' k 6 *' v 35) ;;
  .set 72 (v 71 +' (k 3 *' v 34 +' k 3)) ;;
  .set 73 (v 72 +' (v 33 +' k 1)) ;;
  .set 74 (v 73 +' v 9) ;;
  .set 75 (v 74 +' k 1)

def sr2h2qcfzpPro : Stmt :=
  sr2h2qcfzpP0 ;;
  sr2h2qcfzpP1 ;;
  sr2h2qcfzpP2 ;;
  sr2h2qcfzpP3 ;;
  sr2h2qcfzpP4 ;;
  sr2h2qcfzpP5 ;;
  sr2h2qcfzpP6

/-- The three copies. -/
def sr2h2qcfzpCopies (o : ℕ) : Stmt :=
  .call (o + 1 + 33) [v 9 *' v 15, v 20, k 1, v 45] 76 ;;
  .call (o + 1 + 33) [v 19, v 26, k 1, v 46] 76 ;;
  .call (o + 1 + 33) [v 15, v 17, k 1, v 47] 76

def sr2h2qcfzpCallP (o : ℕ) : Stmt :=
  .call (o + 1 + 19) [v 9, (M (v 0 +' k 9)) -' k 1, v 25, v 24, v 53] 76

def sr2h2qcfzpCallR (o : ℕ) : Stmt :=
  .call (o + 1 + 20) [v 22, v 23, v 16, v 9, v 15, v 25, v 37, v 38, v 39, v 40, v 41, v 42, v 43, v 44] 76

def sr2h2qcfzpCallG (o : ℕ) : Stmt :=
  .call (o + 1 + 18) [v 11, v 9, v 15, v 16, v 48, v 49, v 51, v 52] 76

def sr2h2qcfzpCallC (o : ℕ) : Stmt :=
  .call (o + 1 + 21) [M (v 44), v 39, v 25, v 48, v 49, v 15, v 12, v 13, v 14, v 9, v 57, v 58, v 59, v 60, v 62, v 63, v 64, v 65, v 54, v 55, v 56, v 53, v 61, v 66] 76

def sr2h2qcfzpCallOB (o : ℕ) : Stmt :=
  .call (o + 1 + 37) [v 5, v 67, v 9 *' v 15] 76


def sr2h2qcfzpCallW (o : ℕ) : Stmt :=
  .call (o + 1 + 36) [v 8, v 70, v 71, v 72, v 39, v 53, v 59, v 60, v 64, v 65, v 48, v 49, v 9, v 15, v 45, v 46, v 47, v 10, v 74, v 50, v 73, v 75, v 29] 76


variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem sr2h2qcfzp_c0 (hStd : Std lim) {μ : ℕ → ℤ} (z : Sr2h2qcfzlLay) (a : Sr2h2qcfzpVals)
    (hrd : Sr2h2qcfzpRd lim μ z a) (hz : Sr2h2qcfzpZ lim z) :
    Ends lim P d sr2h2qcfzpP0 ⟨frame [((a.TC : ℕ) : ℤ), ((a.nPools : ℕ) : ℤ), ((a.POOLIN : ℕ) : ℤ), ((a.BASE : ℕ) : ℤ), ((a.RA : ℕ) : ℤ), ((a.RB : ℕ) : ℤ), ((a.RC : ℕ) : ℤ), ((a.RD : ℕ) : ℤ), ((a.RE : ℕ) : ℤ)], μ⟩ 425
      fun σ => σ = ⟨frame ([((a.TC : ℕ) : ℤ), ((a.nPools : ℕ) : ℤ), ((a.POOLIN : ℕ) : ℤ), ((a.BASE : ℕ) : ℤ), ((a.RA : ℕ) : ℤ), ((a.RB : ℕ) : ℤ), ((a.RC : ℕ) : ℤ), ((a.RD : ℕ) : ℤ), ((a.RE : ℕ) : ℤ), ((z.n : ℕ) : ℤ), ((a.MW : ℕ) : ℤ), ((a.LOFF : ℕ) : ℤ), ((z.nRd : ℕ) : ℤ), ((a.RBLK : ℕ) : ℤ), ((a.RI : ℕ) : ℤ), ((z.nSub : ℕ) : ℤ), ((a.SUB : ℕ) : ℤ), ((a.ORIGs : ℕ) : ℤ)]), μ⟩ := by
  have h2 := hrd.hsp
  have h3 := hrd.hRE
  have h4 := hrd.hTCb
  have h5 := hrd.hBASEb
  have h6 := hrd.hRBb
  have h7 := hrd.hFRMb
  have h8 := hrd.hRCb
  have h9 := hrd.hEDGb
  have h10 := hrd.hCLSb
  have h11 := hrd.hRDb
  have := hz.hREsp
  have := hz.h1
  have := hz.hnn
  have := hz.hn2
  have := hz.hp1
  have := hz.hp2
  have := hz.hp3
  have := hz.hp4
  have := hz.hp5

  unfold sr2h2qcfzpP0
  ram_light_begin
  ram_light_set ((z.n : ℕ) : ℤ) using hrd.hn, sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((a.MW : ℕ) : ℤ) using hrd.hMW, sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((a.LOFF : ℕ) : ℤ) using hrd.hLOFF, sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.nRd : ℕ) : ℤ) using hrd.hR, sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((a.RBLK : ℕ) : ℤ) using hrd.hBLK, sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((a.RI : ℕ) : ℤ) using hrd.hRI, sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.nSub : ℕ) : ℤ) using hrd.hnSub, sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((a.SUB : ℕ) : ℤ) using hrd.hSUB, sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((a.ORIGs : ℕ) : ℤ) using hrd.hORIG, sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  first | rfl | simp [sr2h2qcfzpRegs, setLocal]
  ram_time? []


set_option maxHeartbeats 8000000 in
theorem sr2h2qcfzp_c1 (hStd : Std lim) {μ : ℕ → ℤ} (z : Sr2h2qcfzlLay) (a : Sr2h2qcfzpVals)
    (hrd : Sr2h2qcfzpRd lim μ z a) (hz : Sr2h2qcfzpZ lim z) :
    Ends lim P d sr2h2qcfzpP1 ⟨frame [((a.TC : ℕ) : ℤ), ((a.nPools : ℕ) : ℤ), ((a.POOLIN : ℕ) : ℤ), ((a.BASE : ℕ) : ℤ), ((a.RA : ℕ) : ℤ), ((a.RB : ℕ) : ℤ), ((a.RC : ℕ) : ℤ), ((a.RD : ℕ) : ℤ), ((a.RE : ℕ) : ℤ), ((z.n : ℕ) : ℤ), ((a.MW : ℕ) : ℤ), ((a.LOFF : ℕ) : ℤ), ((z.nRd : ℕ) : ℤ), ((a.RBLK : ℕ) : ℤ), ((a.RI : ℕ) : ℤ), ((z.nSub : ℕ) : ℤ), ((a.SUB : ℕ) : ℤ), ((a.ORIGs : ℕ) : ℤ)], μ⟩ 425
      fun σ => σ = ⟨frame ([((a.TC : ℕ) : ℤ), ((a.nPools : ℕ) : ℤ), ((a.POOLIN : ℕ) : ℤ), ((a.BASE : ℕ) : ℤ), ((a.RA : ℕ) : ℤ), ((a.RB : ℕ) : ℤ), ((a.RC : ℕ) : ℤ), ((a.RD : ℕ) : ℤ), ((a.RE : ℕ) : ℤ), ((z.n : ℕ) : ℤ), ((a.MW : ℕ) : ℤ), ((a.LOFF : ℕ) : ℤ), ((z.nRd : ℕ) : ℤ), ((a.RBLK : ℕ) : ℤ), ((a.RI : ℕ) : ℤ), ((z.nSub : ℕ) : ℤ), ((a.SUB : ℕ) : ℤ), ((a.ORIGs : ℕ) : ℤ), ((a.FRM : ℕ) : ℤ), ((z.nCls : ℕ) : ℤ), ((a.clsS : ℕ) : ℤ), ((a.EDGh : ℕ) : ℤ), ((z.nE : ℕ) : ℤ), ((a.EDGh + 1 : ℕ) : ℤ), ((a.CLS : ℕ) : ℤ), ((z.nT : ℕ) : ℤ), ((a.PHs : ℕ) : ℤ)]), μ⟩ := by
  have h2 := hrd.hsp
  have h3 := hrd.hRE
  have h4 := hrd.hTCb
  have h5 := hrd.hBASEb
  have h6 := hrd.hRBb
  have h7 := hrd.hFRMb
  have h8 := hrd.hRCb
  have h9 := hrd.hEDGb
  have h10 := hrd.hCLSb
  have h11 := hrd.hRDb
  have := hz.hREsp
  have := hz.h1
  have := hz.hnn
  have := hz.hn2
  have := hz.hp1
  have := hz.hp2
  have := hz.hp3
  have := hz.hp4
  have := hz.hp5

  unfold sr2h2qcfzpP1
  ram_light_begin
  ram_light_set ((a.FRM : ℕ) : ℤ) using hrd.hFRM, sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.nCls : ℕ) : ℤ) using hrd.hnCls, sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((a.clsS : ℕ) : ℤ) using hrd.hcls, sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((a.EDGh : ℕ) : ℤ) using hrd.hEDG, sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.nE : ℕ) : ℤ) using hrd.hnE, sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((a.EDGh + 1 : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((a.CLS : ℕ) : ℤ) using hrd.hCLS, sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.nT : ℕ) : ℤ) using hrd.hnT, sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((a.PHs : ℕ) : ℤ) using hrd.hPH, sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  first | rfl | simp [sr2h2qcfzpRegs, setLocal]
  ram_time? []


set_option maxHeartbeats 8000000 in
theorem sr2h2qcfzp_c2 (hStd : Std lim) {μ : ℕ → ℤ} (z : Sr2h2qcfzlLay) (a : Sr2h2qcfzpVals)
    (hrd : Sr2h2qcfzpRd lim μ z a) (hz : Sr2h2qcfzpZ lim z) :
    Ends lim P d sr2h2qcfzpP2 ⟨frame [((a.TC : ℕ) : ℤ), ((a.nPools : ℕ) : ℤ), ((a.POOLIN : ℕ) : ℤ), ((a.BASE : ℕ) : ℤ), ((a.RA : ℕ) : ℤ), ((a.RB : ℕ) : ℤ), ((a.RC : ℕ) : ℤ), ((a.RD : ℕ) : ℤ), ((a.RE : ℕ) : ℤ), ((z.n : ℕ) : ℤ), ((a.MW : ℕ) : ℤ), ((a.LOFF : ℕ) : ℤ), ((z.nRd : ℕ) : ℤ), ((a.RBLK : ℕ) : ℤ), ((a.RI : ℕ) : ℤ), ((z.nSub : ℕ) : ℤ), ((a.SUB : ℕ) : ℤ), ((a.ORIGs : ℕ) : ℤ), ((a.FRM : ℕ) : ℤ), ((z.nCls : ℕ) : ℤ), ((a.clsS : ℕ) : ℤ), ((a.EDGh : ℕ) : ℤ), ((z.nE : ℕ) : ℤ), ((a.EDGh + 1 : ℕ) : ℤ), ((a.CLS : ℕ) : ℤ), ((z.nT : ℕ) : ℤ), ((a.PHs : ℕ) : ℤ)], μ⟩ 470
      fun σ => σ = ⟨frame ([((a.TC : ℕ) : ℤ), ((a.nPools : ℕ) : ℤ), ((a.POOLIN : ℕ) : ℤ), ((a.BASE : ℕ) : ℤ), ((a.RA : ℕ) : ℤ), ((a.RB : ℕ) : ℤ), ((a.RC : ℕ) : ℤ), ((a.RD : ℕ) : ℤ), ((a.RE : ℕ) : ℤ), ((z.n : ℕ) : ℤ), ((a.MW : ℕ) : ℤ), ((a.LOFF : ℕ) : ℤ), ((z.nRd : ℕ) : ℤ), ((a.RBLK : ℕ) : ℤ), ((a.RI : ℕ) : ℤ), ((z.nSub : ℕ) : ℤ), ((a.SUB : ℕ) : ℤ), ((a.ORIGs : ℕ) : ℤ), ((a.FRM : ℕ) : ℤ), ((z.nCls : ℕ) : ℤ), ((a.clsS : ℕ) : ℤ), ((a.EDGh : ℕ) : ℤ), ((z.nE : ℕ) : ℤ), ((a.EDGh + 1 : ℕ) : ℤ), ((a.CLS : ℕ) : ℤ), ((z.nT : ℕ) : ℤ), ((a.PHs : ℕ) : ℤ), ((z.B : ℕ) : ℤ), ((z.LO : ℕ) : ℤ), ((z.cap : ℕ) : ℤ), ((z.Itot : ℕ) : ℤ), ((z.capC : ℕ) : ℤ), ((z.capS : ℕ) : ℤ), ((z.LayCap : ℕ) : ℤ), ((z.PrwCap : ℕ) : ℤ), ((z.KeyCap : ℕ) : ℤ), ((z.SCRsz : ℕ) : ℤ)]), μ⟩ := by
  have h2 := hrd.hsp
  have h3 := hrd.hRE
  have h4 := hrd.hTCb
  have h5 := hrd.hBASEb
  have h6 := hrd.hRBb
  have h7 := hrd.hFRMb
  have h8 := hrd.hRCb
  have h9 := hrd.hEDGb
  have h10 := hrd.hCLSb
  have h11 := hrd.hRDb
  have := hz.hREsp
  have := hz.h1
  have := hz.hnn
  have := hz.hn2
  have := hz.hp1
  have := hz.hp2
  have := hz.hp3
  have := hz.hp4
  have := hz.hp5
  have := hz.e_hB
  have := hz.b_B
  have := hz.e_hLO
  have := hz.b_LO
  have := hz.e_hcap
  have := hz.b_cap
  have := hz.e_hItot
  have := hz.b_Itot
  have := hz.e_hcapC
  have := hz.b_capC
  have := hz.e_hcapS
  have := hz.b_capS
  have := hz.e_hLayCap
  have := hz.b_LayCap
  have := hz.e_hPrwCap
  have := hz.b_PrwCap
  have := hz.e_hKeyCap
  have := hz.b_KeyCap
  have := hz.e_hSCRsz
  have := hz.b_SCRsz
  unfold sr2h2qcfzpP2
  ram_light_begin
  ram_light_set ((z.B : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.LO : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.cap : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.Itot : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.capC : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.capS : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.LayCap : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.PrwCap : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.KeyCap : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.SCRsz : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  first | rfl | simp [sr2h2qcfzpRegs, setLocal]
  ram_time? []


set_option maxHeartbeats 8000000 in
theorem sr2h2qcfzp_c3 (hStd : Std lim) {μ : ℕ → ℤ} (z : Sr2h2qcfzlLay) (a : Sr2h2qcfzpVals)
    (hrd : Sr2h2qcfzpRd lim μ z a) (hz : Sr2h2qcfzpZ lim z) :
    Ends lim P d sr2h2qcfzpP3 ⟨frame [((a.TC : ℕ) : ℤ), ((a.nPools : ℕ) : ℤ), ((a.POOLIN : ℕ) : ℤ), ((a.BASE : ℕ) : ℤ), ((a.RA : ℕ) : ℤ), ((a.RB : ℕ) : ℤ), ((a.RC : ℕ) : ℤ), ((a.RD : ℕ) : ℤ), ((a.RE : ℕ) : ℤ), ((z.n : ℕ) : ℤ), ((a.MW : ℕ) : ℤ), ((a.LOFF : ℕ) : ℤ), ((z.nRd : ℕ) : ℤ), ((a.RBLK : ℕ) : ℤ), ((a.RI : ℕ) : ℤ), ((z.nSub : ℕ) : ℤ), ((a.SUB : ℕ) : ℤ), ((a.ORIGs : ℕ) : ℤ), ((a.FRM : ℕ) : ℤ), ((z.nCls : ℕ) : ℤ), ((a.clsS : ℕ) : ℤ), ((a.EDGh : ℕ) : ℤ), ((z.nE : ℕ) : ℤ), ((a.EDGh + 1 : ℕ) : ℤ), ((a.CLS : ℕ) : ℤ), ((z.nT : ℕ) : ℤ), ((a.PHs : ℕ) : ℤ), ((z.B : ℕ) : ℤ), ((z.LO : ℕ) : ℤ), ((z.cap : ℕ) : ℤ), ((z.Itot : ℕ) : ℤ), ((z.capC : ℕ) : ℤ), ((z.capS : ℕ) : ℤ), ((z.LayCap : ℕ) : ℤ), ((z.PrwCap : ℕ) : ℤ), ((z.KeyCap : ℕ) : ℤ), ((z.SCRsz : ℕ) : ℤ)], μ⟩ 425
      fun σ => σ = ⟨frame ([((a.TC : ℕ) : ℤ), ((a.nPools : ℕ) : ℤ), ((a.POOLIN : ℕ) : ℤ), ((a.BASE : ℕ) : ℤ), ((a.RA : ℕ) : ℤ), ((a.RB : ℕ) : ℤ), ((a.RC : ℕ) : ℤ), ((a.RD : ℕ) : ℤ), ((a.RE : ℕ) : ℤ), ((z.n : ℕ) : ℤ), ((a.MW : ℕ) : ℤ), ((a.LOFF : ℕ) : ℤ), ((z.nRd : ℕ) : ℤ), ((a.RBLK : ℕ) : ℤ), ((a.RI : ℕ) : ℤ), ((z.nSub : ℕ) : ℤ), ((a.SUB : ℕ) : ℤ), ((a.ORIGs : ℕ) : ℤ), ((a.FRM : ℕ) : ℤ), ((z.nCls : ℕ) : ℤ), ((a.clsS : ℕ) : ℤ), ((a.EDGh : ℕ) : ℤ), ((z.nE : ℕ) : ℤ), ((a.EDGh + 1 : ℕ) : ℤ), ((a.CLS : ℕ) : ℤ), ((z.nT : ℕ) : ℤ), ((a.PHs : ℕ) : ℤ), ((z.B : ℕ) : ℤ), ((z.LO : ℕ) : ℤ), ((z.cap : ℕ) : ℤ), ((z.Itot : ℕ) : ℤ), ((z.capC : ℕ) : ℤ), ((z.capS : ℕ) : ℤ), ((z.LayCap : ℕ) : ℤ), ((z.PrwCap : ℕ) : ℤ), ((z.KeyCap : ℕ) : ℤ), ((z.SCRsz : ℕ) : ℤ), ((z.RW : ℕ) : ℤ), ((z.WS : ℕ) : ℤ), ((z.RD : ℕ) : ℤ), ((z.RO : ℕ) : ℤ), ((z.PRJ : ℕ) : ℤ), ((z.BLK : ℕ) : ℤ), ((z.BO : ℕ) : ℤ), ((z.CNTR : ℕ) : ℤ), ((z.PCL : ℕ) : ℤ)]), μ⟩ := by
  have h2 := hrd.hsp
  have h3 := hrd.hRE
  have h4 := hrd.hTCb
  have h5 := hrd.hBASEb
  have h6 := hrd.hRBb
  have h7 := hrd.hFRMb
  have h8 := hrd.hRCb
  have h9 := hrd.hEDGb
  have h10 := hrd.hCLSb
  have h11 := hrd.hRDb
  have := hz.hREsp
  have := hz.h1
  have := hz.hnn
  have := hz.hn2
  have := hz.hp1
  have := hz.hp2
  have := hz.hp3
  have := hz.hp4
  have := hz.hp5
  have := hz.e_hRW
  have := hz.b_RW
  have := hz.e_hWS
  have := hz.b_WS
  have := hz.e_hRD
  have := hz.b_RD
  have := hz.e_hRO
  have := hz.b_RO
  have := hz.e_hPRJ
  have := hz.b_PRJ
  have := hz.e_hBLK
  have := hz.b_BLK
  have := hz.e_hBO
  have := hz.b_BO
  have := hz.e_hCNTR
  have := hz.b_CNTR
  have := hz.e_hPCL
  have := hz.b_PCL
  unfold sr2h2qcfzpP3
  ram_light_begin
  ram_light_set ((z.RW : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.WS : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.RD : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.RO : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.PRJ : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.BLK : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.BO : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.CNTR : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.PCL : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  first | rfl | simp [sr2h2qcfzpRegs, setLocal]
  ram_time? []


set_option maxHeartbeats 8000000 in
theorem sr2h2qcfzp_c4 (hStd : Std lim) {μ : ℕ → ℤ} (z : Sr2h2qcfzlLay) (a : Sr2h2qcfzpVals)
    (hrd : Sr2h2qcfzpRd lim μ z a) (hz : Sr2h2qcfzpZ lim z) :
    Ends lim P d sr2h2qcfzpP4 ⟨frame [((a.TC : ℕ) : ℤ), ((a.nPools : ℕ) : ℤ), ((a.POOLIN : ℕ) : ℤ), ((a.BASE : ℕ) : ℤ), ((a.RA : ℕ) : ℤ), ((a.RB : ℕ) : ℤ), ((a.RC : ℕ) : ℤ), ((a.RD : ℕ) : ℤ), ((a.RE : ℕ) : ℤ), ((z.n : ℕ) : ℤ), ((a.MW : ℕ) : ℤ), ((a.LOFF : ℕ) : ℤ), ((z.nRd : ℕ) : ℤ), ((a.RBLK : ℕ) : ℤ), ((a.RI : ℕ) : ℤ), ((z.nSub : ℕ) : ℤ), ((a.SUB : ℕ) : ℤ), ((a.ORIGs : ℕ) : ℤ), ((a.FRM : ℕ) : ℤ), ((z.nCls : ℕ) : ℤ), ((a.clsS : ℕ) : ℤ), ((a.EDGh : ℕ) : ℤ), ((z.nE : ℕ) : ℤ), ((a.EDGh + 1 : ℕ) : ℤ), ((a.CLS : ℕ) : ℤ), ((z.nT : ℕ) : ℤ), ((a.PHs : ℕ) : ℤ), ((z.B : ℕ) : ℤ), ((z.LO : ℕ) : ℤ), ((z.cap : ℕ) : ℤ), ((z.Itot : ℕ) : ℤ), ((z.capC : ℕ) : ℤ), ((z.capS : ℕ) : ℤ), ((z.LayCap : ℕ) : ℤ), ((z.PrwCap : ℕ) : ℤ), ((z.KeyCap : ℕ) : ℤ), ((z.SCRsz : ℕ) : ℤ), ((z.RW : ℕ) : ℤ), ((z.WS : ℕ) : ℤ), ((z.RD : ℕ) : ℤ), ((z.RO : ℕ) : ℤ), ((z.PRJ : ℕ) : ℤ), ((z.BLK : ℕ) : ℤ), ((z.BO : ℕ) : ℤ), ((z.CNTR : ℕ) : ℤ), ((z.PCL : ℕ) : ℤ)], μ⟩ 425
      fun σ => σ = ⟨frame ([((a.TC : ℕ) : ℤ), ((a.nPools : ℕ) : ℤ), ((a.POOLIN : ℕ) : ℤ), ((a.BASE : ℕ) : ℤ), ((a.RA : ℕ) : ℤ), ((a.RB : ℕ) : ℤ), ((a.RC : ℕ) : ℤ), ((a.RD : ℕ) : ℤ), ((a.RE : ℕ) : ℤ), ((z.n : ℕ) : ℤ), ((a.MW : ℕ) : ℤ), ((a.LOFF : ℕ) : ℤ), ((z.nRd : ℕ) : ℤ), ((a.RBLK : ℕ) : ℤ), ((a.RI : ℕ) : ℤ), ((z.nSub : ℕ) : ℤ), ((a.SUB : ℕ) : ℤ), ((a.ORIGs : ℕ) : ℤ), ((a.FRM : ℕ) : ℤ), ((z.nCls : ℕ) : ℤ), ((a.clsS : ℕ) : ℤ), ((a.EDGh : ℕ) : ℤ), ((z.nE : ℕ) : ℤ), ((a.EDGh + 1 : ℕ) : ℤ), ((a.CLS : ℕ) : ℤ), ((z.nT : ℕ) : ℤ), ((a.PHs : ℕ) : ℤ), ((z.B : ℕ) : ℤ), ((z.LO : ℕ) : ℤ), ((z.cap : ℕ) : ℤ), ((z.Itot : ℕ) : ℤ), ((z.capC : ℕ) : ℤ), ((z.capS : ℕ) : ℤ), ((z.LayCap : ℕ) : ℤ), ((z.PrwCap : ℕ) : ℤ), ((z.KeyCap : ℕ) : ℤ), ((z.SCRsz : ℕ) : ℤ), ((z.RW : ℕ) : ℤ), ((z.WS : ℕ) : ℤ), ((z.RD : ℕ) : ℤ), ((z.RO : ℕ) : ℤ), ((z.PRJ : ℕ) : ℤ), ((z.BLK : ℕ) : ℤ), ((z.BO : ℕ) : ℤ), ((z.CNTR : ℕ) : ℤ), ((z.PCL : ℕ) : ℤ), ((z.PH : ℕ) : ℤ), ((z.ORIG : ℕ) : ℤ), ((z.CO : ℕ) : ℤ), ((z.CJ : ℕ) : ℤ), ((z.JINV : ℕ) : ℤ), ((z.CM : ℕ) : ℤ), ((z.POS : ℕ) : ℤ), ((z.PAR : ℕ) : ℤ), ((z.RS : ℕ) : ℤ)]), μ⟩ := by
  have h2 := hrd.hsp
  have h3 := hrd.hRE
  have h4 := hrd.hTCb
  have h5 := hrd.hBASEb
  have h6 := hrd.hRBb
  have h7 := hrd.hFRMb
  have h8 := hrd.hRCb
  have h9 := hrd.hEDGb
  have h10 := hrd.hCLSb
  have h11 := hrd.hRDb
  have := hz.hREsp
  have := hz.h1
  have := hz.hnn
  have := hz.hn2
  have := hz.hp1
  have := hz.hp2
  have := hz.hp3
  have := hz.hp4
  have := hz.hp5
  have := hz.e_hPH
  have := hz.b_PH
  have := hz.e_hORIG
  have := hz.b_ORIG
  have := hz.e_hCO
  have := hz.b_CO
  have := hz.e_hCJ
  have := hz.b_CJ
  have := hz.e_hJINV
  have := hz.b_JINV
  have := hz.e_hCM
  have := hz.b_CM
  have := hz.e_hPOS
  have := hz.b_POS
  have := hz.e_hPAR
  have := hz.b_PAR
  have := hz.e_hRS
  have := hz.b_RS
  unfold sr2h2qcfzpP4
  ram_light_begin
  ram_light_set ((z.PH : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.ORIG : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.CO : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.CJ : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.JINV : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.CM : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.POS : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.PAR : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.RS : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  first | rfl | simp [sr2h2qcfzpRegs, setLocal]
  ram_time? []


set_option maxHeartbeats 8000000 in
theorem sr2h2qcfzp_c5 (hStd : Std lim) {μ : ℕ → ℤ} (z : Sr2h2qcfzlLay) (a : Sr2h2qcfzpVals)
    (hrd : Sr2h2qcfzpRd lim μ z a) (hz : Sr2h2qcfzpZ lim z) :
    Ends lim P d sr2h2qcfzpP5 ⟨frame [((a.TC : ℕ) : ℤ), ((a.nPools : ℕ) : ℤ), ((a.POOLIN : ℕ) : ℤ), ((a.BASE : ℕ) : ℤ), ((a.RA : ℕ) : ℤ), ((a.RB : ℕ) : ℤ), ((a.RC : ℕ) : ℤ), ((a.RD : ℕ) : ℤ), ((a.RE : ℕ) : ℤ), ((z.n : ℕ) : ℤ), ((a.MW : ℕ) : ℤ), ((a.LOFF : ℕ) : ℤ), ((z.nRd : ℕ) : ℤ), ((a.RBLK : ℕ) : ℤ), ((a.RI : ℕ) : ℤ), ((z.nSub : ℕ) : ℤ), ((a.SUB : ℕ) : ℤ), ((a.ORIGs : ℕ) : ℤ), ((a.FRM : ℕ) : ℤ), ((z.nCls : ℕ) : ℤ), ((a.clsS : ℕ) : ℤ), ((a.EDGh : ℕ) : ℤ), ((z.nE : ℕ) : ℤ), ((a.EDGh + 1 : ℕ) : ℤ), ((a.CLS : ℕ) : ℤ), ((z.nT : ℕ) : ℤ), ((a.PHs : ℕ) : ℤ), ((z.B : ℕ) : ℤ), ((z.LO : ℕ) : ℤ), ((z.cap : ℕ) : ℤ), ((z.Itot : ℕ) : ℤ), ((z.capC : ℕ) : ℤ), ((z.capS : ℕ) : ℤ), ((z.LayCap : ℕ) : ℤ), ((z.PrwCap : ℕ) : ℤ), ((z.KeyCap : ℕ) : ℤ), ((z.SCRsz : ℕ) : ℤ), ((z.RW : ℕ) : ℤ), ((z.WS : ℕ) : ℤ), ((z.RD : ℕ) : ℤ), ((z.RO : ℕ) : ℤ), ((z.PRJ : ℕ) : ℤ), ((z.BLK : ℕ) : ℤ), ((z.BO : ℕ) : ℤ), ((z.CNTR : ℕ) : ℤ), ((z.PCL : ℕ) : ℤ), ((z.PH : ℕ) : ℤ), ((z.ORIG : ℕ) : ℤ), ((z.CO : ℕ) : ℤ), ((z.CJ : ℕ) : ℤ), ((z.JINV : ℕ) : ℤ), ((z.CM : ℕ) : ℤ), ((z.POS : ℕ) : ℤ), ((z.PAR : ℕ) : ℤ), ((z.RS : ℕ) : ℤ)], μ⟩ 425
      fun σ => σ = ⟨frame ([((a.TC : ℕ) : ℤ), ((a.nPools : ℕ) : ℤ), ((a.POOLIN : ℕ) : ℤ), ((a.BASE : ℕ) : ℤ), ((a.RA : ℕ) : ℤ), ((a.RB : ℕ) : ℤ), ((a.RC : ℕ) : ℤ), ((a.RD : ℕ) : ℤ), ((a.RE : ℕ) : ℤ), ((z.n : ℕ) : ℤ), ((a.MW : ℕ) : ℤ), ((a.LOFF : ℕ) : ℤ), ((z.nRd : ℕ) : ℤ), ((a.RBLK : ℕ) : ℤ), ((a.RI : ℕ) : ℤ), ((z.nSub : ℕ) : ℤ), ((a.SUB : ℕ) : ℤ), ((a.ORIGs : ℕ) : ℤ), ((a.FRM : ℕ) : ℤ), ((z.nCls : ℕ) : ℤ), ((a.clsS : ℕ) : ℤ), ((a.EDGh : ℕ) : ℤ), ((z.nE : ℕ) : ℤ), ((a.EDGh + 1 : ℕ) : ℤ), ((a.CLS : ℕ) : ℤ), ((z.nT : ℕ) : ℤ), ((a.PHs : ℕ) : ℤ), ((z.B : ℕ) : ℤ), ((z.LO : ℕ) : ℤ), ((z.cap : ℕ) : ℤ), ((z.Itot : ℕ) : ℤ), ((z.capC : ℕ) : ℤ), ((z.capS : ℕ) : ℤ), ((z.LayCap : ℕ) : ℤ), ((z.PrwCap : ℕ) : ℤ), ((z.KeyCap : ℕ) : ℤ), ((z.SCRsz : ℕ) : ℤ), ((z.RW : ℕ) : ℤ), ((z.WS : ℕ) : ℤ), ((z.RD : ℕ) : ℤ), ((z.RO : ℕ) : ℤ), ((z.PRJ : ℕ) : ℤ), ((z.BLK : ℕ) : ℤ), ((z.BO : ℕ) : ℤ), ((z.CNTR : ℕ) : ℤ), ((z.PCL : ℕ) : ℤ), ((z.PH : ℕ) : ℤ), ((z.ORIG : ℕ) : ℤ), ((z.CO : ℕ) : ℤ), ((z.CJ : ℕ) : ℤ), ((z.JINV : ℕ) : ℤ), ((z.CM : ℕ) : ℤ), ((z.POS : ℕ) : ℤ), ((z.PAR : ℕ) : ℤ), ((z.RS : ℕ) : ℤ), ((z.WSR : ℕ) : ℤ), ((z.RBO : ℕ) : ℤ), ((z.CB : ℕ) : ℤ), ((z.WSC : ℕ) : ℤ), ((z.CW : ℕ) : ℤ), ((z.COFF : ℕ) : ℤ), ((z.CNTC : ℕ) : ℤ), ((z.SB : ℕ) : ℤ), ((z.WSS : ℕ) : ℤ)]), μ⟩ := by
  have h2 := hrd.hsp
  have h3 := hrd.hRE
  have h4 := hrd.hTCb
  have h5 := hrd.hBASEb
  have h6 := hrd.hRBb
  have h7 := hrd.hFRMb
  have h8 := hrd.hRCb
  have h9 := hrd.hEDGb
  have h10 := hrd.hCLSb
  have h11 := hrd.hRDb
  have := hz.hREsp
  have := hz.h1
  have := hz.hnn
  have := hz.hn2
  have := hz.hp1
  have := hz.hp2
  have := hz.hp3
  have := hz.hp4
  have := hz.hp5
  have := hz.e_hWSR
  have := hz.b_WSR
  have := hz.e_hRBO
  have := hz.b_RBO
  have := hz.e_hCB
  have := hz.b_CB
  have := hz.e_hWSC
  have := hz.b_WSC
  have := hz.e_hCW
  have := hz.b_CW
  have := hz.e_hCOFF
  have := hz.b_COFF
  have := hz.e_hCNTC
  have := hz.b_CNTC
  have := hz.e_hSB
  have := hz.b_SB
  have := hz.e_hWSS
  have := hz.b_WSS
  unfold sr2h2qcfzpP5
  ram_light_begin
  ram_light_set ((z.WSR : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.RBO : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.CB : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.WSC : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.CW : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.COFF : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.CNTC : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.SB : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.WSS : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  first | rfl | simp [sr2h2qcfzpRegs, setLocal]
  ram_time? []


set_option maxHeartbeats 8000000 in
theorem sr2h2qcfzp_c6 (hStd : Std lim) {μ : ℕ → ℤ} (z : Sr2h2qcfzlLay) (a : Sr2h2qcfzpVals)
    (hrd : Sr2h2qcfzpRd lim μ z a) (hz : Sr2h2qcfzpZ lim z) :
    Ends lim P d sr2h2qcfzpP6 ⟨frame [((a.TC : ℕ) : ℤ), ((a.nPools : ℕ) : ℤ), ((a.POOLIN : ℕ) : ℤ), ((a.BASE : ℕ) : ℤ), ((a.RA : ℕ) : ℤ), ((a.RB : ℕ) : ℤ), ((a.RC : ℕ) : ℤ), ((a.RD : ℕ) : ℤ), ((a.RE : ℕ) : ℤ), ((z.n : ℕ) : ℤ), ((a.MW : ℕ) : ℤ), ((a.LOFF : ℕ) : ℤ), ((z.nRd : ℕ) : ℤ), ((a.RBLK : ℕ) : ℤ), ((a.RI : ℕ) : ℤ), ((z.nSub : ℕ) : ℤ), ((a.SUB : ℕ) : ℤ), ((a.ORIGs : ℕ) : ℤ), ((a.FRM : ℕ) : ℤ), ((z.nCls : ℕ) : ℤ), ((a.clsS : ℕ) : ℤ), ((a.EDGh : ℕ) : ℤ), ((z.nE : ℕ) : ℤ), ((a.EDGh + 1 : ℕ) : ℤ), ((a.CLS : ℕ) : ℤ), ((z.nT : ℕ) : ℤ), ((a.PHs : ℕ) : ℤ), ((z.B : ℕ) : ℤ), ((z.LO : ℕ) : ℤ), ((z.cap : ℕ) : ℤ), ((z.Itot : ℕ) : ℤ), ((z.capC : ℕ) : ℤ), ((z.capS : ℕ) : ℤ), ((z.LayCap : ℕ) : ℤ), ((z.PrwCap : ℕ) : ℤ), ((z.KeyCap : ℕ) : ℤ), ((z.SCRsz : ℕ) : ℤ), ((z.RW : ℕ) : ℤ), ((z.WS : ℕ) : ℤ), ((z.RD : ℕ) : ℤ), ((z.RO : ℕ) : ℤ), ((z.PRJ : ℕ) : ℤ), ((z.BLK : ℕ) : ℤ), ((z.BO : ℕ) : ℤ), ((z.CNTR : ℕ) : ℤ), ((z.PCL : ℕ) : ℤ), ((z.PH : ℕ) : ℤ), ((z.ORIG : ℕ) : ℤ), ((z.CO : ℕ) : ℤ), ((z.CJ : ℕ) : ℤ), ((z.JINV : ℕ) : ℤ), ((z.CM : ℕ) : ℤ), ((z.POS : ℕ) : ℤ), ((z.PAR : ℕ) : ℤ), ((z.RS : ℕ) : ℤ), ((z.WSR : ℕ) : ℤ), ((z.RBO : ℕ) : ℤ), ((z.CB : ℕ) : ℤ), ((z.WSC : ℕ) : ℤ), ((z.CW : ℕ) : ℤ), ((z.COFF : ℕ) : ℤ), ((z.CNTC : ℕ) : ℤ), ((z.SB : ℕ) : ℤ), ((z.WSS : ℕ) : ℤ)], μ⟩ 560
      fun σ => σ = ⟨frame (sr2h2qcfzpRegs z a), μ⟩ := by
  have h2 := hrd.hsp
  have h3 := hrd.hRE
  have h4 := hrd.hTCb
  have h5 := hrd.hBASEb
  have h6 := hrd.hRBb
  have h7 := hrd.hFRMb
  have h8 := hrd.hRCb
  have h9 := hrd.hEDGb
  have h10 := hrd.hCLSb
  have h11 := hrd.hRDb
  have := hz.hREsp
  have := hz.h1
  have := hz.hnn
  have := hz.hn2
  have := hz.hp1
  have := hz.hp2
  have := hz.hp3
  have := hz.hp4
  have := hz.hp5
  have := hz.e_hSW
  have := hz.b_SW
  have := hz.e_hSOFF
  have := hz.b_SOFF
  have := hz.e_hCNTS
  have := hz.b_CNTS
  have := hz.e_hOB
  have := hz.b_OB
  have := hz.e_hSCR
  have := hz.b_SCR
  have := hz.e_hLAY
  have := hz.b_LAY
  have := hz.e_hKEYS
  have := hz.b_KEYS
  have := hz.e_hPRW
  have := hz.b_PRW
  have := hz.e_hLAYI
  have := hz.b_LAYI
  have := hz.e_hPRT
  have := hz.b_PRT
  have := hz.e_hCNT
  have := hz.b_CNT
  have := hz.e_hTJ
  have := hz.b_TJ
  unfold sr2h2qcfzpP6
  ram_light_begin
  ram_light_set ((z.SW : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.SOFF : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.CNTS : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.OB : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.SCR : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.LAY : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.KEYS : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.PRW : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.LAYI : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.PRT : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.CNT : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  ram_light_set ((z.TJ : ℕ) : ℤ) using sr2h2qcfzp_tn1, sr2h2qcfzp_tn3, sr2h2qcfzp_tn5, sr2h2qcfzp_tn6, sr2h2qcfzp_tn7, sr2h2qcfzp_tn8, sr2h2qcfzp_tn9, sr2h2qcfzp_tn10, sr2h2qcfzp_tn16, sr2h2qcfzp_tn20, sr2h2qcfzp_tn21
  first | rfl | simp [sr2h2qcfzpRegs, setLocal]
  ram_time? []

set_option maxHeartbeats 8000000 in
/-- **The prologue.** -/
theorem sr2h2qcfzp_pro (hStd : Std lim) {μ : ℕ → ℤ} (z : Sr2h2qcfzlLay) (a : Sr2h2qcfzpVals)
    (hrd : Sr2h2qcfzpRd lim μ z a) :
    Ends lim P d sr2h2qcfzpPro ⟨frame [((a.TC : ℕ) : ℤ), ((a.nPools : ℕ) : ℤ), ((a.POOLIN : ℕ) : ℤ), ((a.BASE : ℕ) : ℤ), ((a.RA : ℕ) : ℤ), ((a.RB : ℕ) : ℤ), ((a.RC : ℕ) : ℤ), ((a.RD : ℕ) : ℤ), ((a.RE : ℕ) : ℤ)], μ⟩ 3155
      fun σ => σ = ⟨frame (sr2h2qcfzpRegs z a), μ⟩ := by
  have hz := sr2h2qcfzp_Z hStd z hrd.hsp hrd.hn1
  unfold sr2h2qcfzpPro
  light_piece (sr2h2qcfzp_c0 hStd z a hrd hz) with σ rfl
  light_piece (sr2h2qcfzp_c1 hStd z a hrd hz) with σ rfl
  light_piece (sr2h2qcfzp_c2 hStd z a hrd hz) with σ rfl
  light_piece (sr2h2qcfzp_c3 hStd z a hrd hz) with σ rfl
  light_piece (sr2h2qcfzp_c4 hStd z a hrd hz) with σ rfl
  light_piece (sr2h2qcfzp_c5 hStd z a hrd hz) with σ rfl
  light_piece (sr2h2qcfzp_c6 hStd z a hrd hz)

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
# Stage F RAM, body, the three copies (`ModSr2Hub2PlanQCoreFRamZP2`), prefix `sr2h2qcfzp`

`sr2h2qcfzp_copies`: from the state after the prologue (`⟨frame (sr2h2qcfzpRegs z a), μ⟩`), the three calls of
`sr2h2qcfw2Copy` (at `o+1+33`) copy the class map (`n nSub` words from `clsS`) to `PCL`, the phases (`nCls` words from `PHs`) to `PH`, the pools
(`nSub` words from `ORIGs`) to `ORIG`. Post: registers `regs ++ [0]` (scratch `76 = 0`), memory `μ3` with the three copied ranges and
`μ3 x = μ x` outside `[PCL, ORIG + nSub)` (the three destinations are adjacent).
Hypotheses beyond the prologue's: the sources lie below `RE` (`hs1 hs2 hs3`), `d < lim.depth`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Time of the three copies. -/
def sr2h2qcfzpCopiesT (n nSub nCls : ℕ) : ℕ :=
  sr2h2qcfw2CopyT (n * nSub) + sr2h2qcfw2CopyT nCls + sr2h2qcfw2CopyT nSub + 100

set_option maxHeartbeats 16000000 in
theorem sr2h2qcfzp_copies {o : ℕ} (hStd : Std lim) (hpl : P[o + 1 + 33]? = some sr2h2qcfw2Copy)
    (hd : d < lim.depth) {μ : ℕ → ℤ} (z : Sr2h2qcfzlLay) (a : Sr2h2qcfzpVals)
    (hrd : Sr2h2qcfzpRd lim μ z a) (hz : Sr2h2qcfzpZ lim z)
    (hs1 : a.clsS + z.n * z.nSub ≤ z.RE) (hs2 : a.PHs + z.nCls ≤ z.RE)
    (hs3 : a.ORIGs + z.nSub ≤ z.RE) :
    Ends lim P d (sr2h2qcfzpCopies o) ⟨frame (sr2h2qcfzpRegs z a), μ⟩
      (sr2h2qcfzpCopiesT z.n z.nSub z.nCls + 300)
      fun σ => ∃ μ3 : ℕ → ℤ, σ = ⟨frame (sr2h2qcfzpRegs z a ++ [0]), μ3⟩ ∧
        (∀ i < z.n * z.nSub, μ3 (z.PCL + i) = μ (a.clsS + i)) ∧
        (∀ i < z.nCls, μ3 (z.PH + i) = μ (a.PHs + i)) ∧
        (∀ i < z.nSub, μ3 (z.ORIG + i) = μ (a.ORIGs + i)) ∧
        ∀ x, (x < z.PCL ∨ z.ORIG + z.nSub ≤ x) → μ3 x = μ x := by
  have h2 := hrd.hsp
  have h3 := hrd.hRE
  have hsw : (lim.space : ℤ) ≤ lim.word := hStd.space_le
  have hsp : z.TJ + 5 * z.cap ≤ z.space := z.hfit
  have hREsp := hz.hREsp
  have sPH := hz.s_PH
  have sORIG := hz.s_ORIG
  have sCO := hz.s_CO
  have ePH := z.hPH
  have eORIG := z.hORIG
  have eCO := z.hCO
  have hn1 := hrd.hn1
  have hRE4 : z.RE + 4 ≤ z.PCL := by
    have := z.hWS; have := z.hRO; have := z.hPRJ; have := z.hBLK; have := z.hBO; have := z.hRD
    have := z.hCNTR; have := z.hPCL; have := z.hRW; have := z.hLO
    omega
  unfold sr2h2qcfzpCopies sr2h2qcfzpRegs
  -- copy 1
  light_call (sr2h2qcfw2Copy_meets (d := d + 1) (cnt := z.n * z.nSub) (SRC := a.clsS) (st := 1)
    (DST := z.PCL) hpl (μ := μ)
    (by intro i hi i' hi'; omega) (by omega) (by intro i hi; omega) hsw)
    using sr2h2qcfzpCopiesT, sr2h2qcfw2CopyT with r μ1 ⟨-, hc1, hf1⟩
  light_call (sr2h2qcfw2Copy_meets (d := d + 1) (cnt := z.nCls) (SRC := a.PHs) (st := 1)
    (DST := z.PH) hpl (μ := μ1)
    (by intro i hi i' hi'; omega) (by omega) (by intro i hi; omega) hsw)
    using sr2h2qcfzpCopiesT, sr2h2qcfw2CopyT with r μ2 ⟨-, hc2, hf2⟩
  light_call (sr2h2qcfw2Copy_meets (d := d + 1) (cnt := z.nSub) (SRC := a.ORIGs) (st := 1)
    (DST := z.ORIG) hpl (μ := μ2)
    (by intro i hi i' hi'; omega) (by omega) (by intro i hi; omega) hsw)
    using sr2h2qcfzpCopiesT, sr2h2qcfw2CopyT with r μ3 ⟨hr3, hc3, hf3⟩
  refine ⟨μ3, ?_, ?_, ?_, ?_, ?_⟩
  · subst hr3
    simp [setLocal]
  · intro i hi
    rw [hf3 _ (by omega), hf2 _ (by omega), hc1 i hi]; simp
  · intro i hi
    rw [hf3 _ (by omega), hc2 i hi, hf1 _ (by omega)]; simp
  · intro i hi
    rw [hc3 i hi, hf2 _ (by omega), hf1 _ (by omega)]; simp
  · intro x hx
    rw [hf3 _ (by omega), hf2 _ (by omega), hf1 _ (by omega)]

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
# Hub planner core, stage F RAM, part P: the loop over tuples (`ModSr2Hub2PlanQCoreFRamParTop`)

Prefix `sr2h2qcfrp`. `sr2h2qcfrpBody` (args `[n, w, nT, CLS, PAR]`): computes `L`, `L'`, `N = 2^L` and
`cap`, then runs `sr2h2qcfrpTup` for each tuple, reading `e = CLS[2 + 2τ]` (class table with
`nb = 1`) and writing nine words at `PAR + 10 τ` (word 9, `nCh`, is left untouched).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The top procedure. Locals: `0..4` args, `5` log, `6` L, `7` L', `8` N, `9` cap, `10` counter,
`11` e, `12` scratch. -/
def sr2h2qcfrpBody (pLog pQ pPow pTup : ℕ) : Stmt :=
  .call pLog [v 0] 5 ;;
  .call pQ [v 5 *' k 199401, k 200000] 6 ;;
  .set 7 (v 6) ;;
  .ite (v 6 <' k 1) (.set 7 (k 1)) .skip ;;
  .call pPow [v 6] 8 ;;
  .call pQ [v 6 *' k 6217, k 6250] 12 ;;
  .call pPow [v 12] 9 ;;
  .set 12 (k 0) ;;
  Stmt.for 10 (v 2) (
    .set 11 (M (v 3 +' k 2 +' k 2 *' v 10)) ;;
    .call pTup [v 6, v 7, v 11, v 1, v 4 +' k 10 *' v 10, v 8, v 9] 12) ;;
  .set 0 (k 0)

/-- Time of the top procedure. -/
def sr2h2qcfrpT (n nT : ℕ) : ℕ :=
  20 * Nat.log 2 n + 2 * a1sKQT (Nat.size (sr2h2qcfrpL n)) + 30 * sr2h2qcfrpL n + 400 +
    nT * (sr2h2qcfrpTupT (sr2h2qcfrpL n) + 60)

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `7 := max 1 (v 6)` after `7 := v 6`. -/
theorem sr2h2qcfrpMax_ends {μ : ℕ → ℤ} {x0 x1 x2 x3 x4 x5 x8 x9 x10 x11 x12 : ℤ} {L : ℕ} (hw1 : (1 : ℤ) ≤ lim.word) :
    Ends lim P d (Stmt.ite (v 6 <' k 1) (Stmt.set 7 (k 1)) Stmt.skip)
      ⟨frame [x0, x1, x2, x3, x4, x5, (L : ℤ), (L : ℤ), x8, x9, x10, x11, x12], μ⟩ 20
      fun σ => σ = ⟨frame [x0, x1, x2, x3, x4, x5, (L : ℤ), ((max 1 L : ℕ) : ℤ), x8, x9, x10, x11, x12],
        μ⟩ := by
  light_if h1 h2 : L < 1
  · light_set (1 : ℤ)
    have : L = 0 := by omega
    subst this
    simp [setLocal]
  · light_skip
    have : max 1 L = L := by omega
    rw [this]

/-- The loop invariant: `τ` tuples are done. -/
def sr2h2qcfrpInv (μ : ℕ → ℤ) (n w nT CLS PAR L : ℕ) (τ : ℕ) (σ : State) : Prop :=
  ∃ μc : ℕ → ℤ, σ = ⟨frame [(n : ℤ), w, nT, CLS, PAR, (Nat.log 2 n : ℕ), L, ((max 1 L : ℕ) : ℤ),
      ((2 ^ L : ℕ) : ℤ), ((2 ^ (L * 6217 / 6250) : ℕ) : ℤ), τ,
      (if τ = 0 then 0 else (((μ (CLS + 2 + 2 * (τ - 1))).toNat : ℕ) : ℤ)), 0], μc⟩ ∧
    (∀ i < τ, ∀ j < 9, μc (PAR + 10 * i + j) =
      ((sr2h2qcfrpWords' L (max 1 L) w (μ (CLS + 2 + 2 * i)).toNat).getD j 0 : ℕ)) ∧
    ∀ x, (x < PAR ∨ PAR + 10 * τ ≤ x ∨ (PAR ≤ x ∧ (x - PAR) % 10 = 9)) → μc x = μ x

set_option maxHeartbeats 4000000 in
/-- One round of the loop. -/
theorem sr2h2qcfrpRound {pQ pPow pTup : ℕ}
    (hQ : P[pQ]? = some a1sKQBody)
    (hPow : P[pPow]? = some niPow2Body) (hTup : P[pTup]? = some (sr2h2qcfrpTup pQ pPow))
    {μ : ℕ → ℤ} {n w nT CLS PAR L τ : ℕ} {σ : State} (hn : 1 ≤ n) (hd : d + 3 ≤ lim.depth)
    (hLn : L ≤ n)
    (hW : (10 ^ 10 : ℤ) * ((n : ℤ) * n + 1) ≤ lim.word)
    (hE : ∀ τ < nT, 0 ≤ μ (CLS + 2 + 2 * τ) ∧
      (10 ^ 10 : ℤ) * (μ (CLS + 2 + 2 * τ) + n * n + 1) ≤ lim.word)
    (hLw : (2 ^ L : ℤ) ≤ lim.word)
    (hsp : PAR + 10 * nT ≤ lim.space) (hCsp : CLS + 2 + 2 * nT ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hdisj : CLS + 2 + 2 * nT ≤ PAR ∨ PAR + 10 * nT ≤ CLS) (hτ : τ < nT)
    (h : sr2h2qcfrpInv μ n w nT CLS PAR L τ σ) :
    Ends lim P d
      (Stmt.set 11 (M (Expr.op Op.add (Expr.op Op.add (v 3) (k 2)) (Expr.op Op.mul (k 2) (v 10)))) ;;
        Stmt.call pTup [v 6, v 7, v 11, v 1, Expr.op Op.add (v 4) (Expr.op Op.mul (k 10) (v 10)),
          v 8, v 9] 12)
      σ (sr2h2qcfrpTupT L + 50) fun σ' =>
      σ'.loc 10 = ↑τ ∧ sr2h2qcfrpInv μ n w nT CLS PAR L (τ + 1)
        { loc := Function.update σ'.loc 10 (↑τ + 1), mem := σ'.mem } := by
  obtain ⟨μc, rfl, hm1, hm2⟩ := h
  have hcell : μc (CLS + 2 + 2 * τ) = μ (CLS + 2 + 2 * τ) :=
    hm2 _ (by rcases hdisj with h | h
              · left; omega
              · right; left; omega)
  obtain ⟨he0, heW⟩ := hE τ hτ
  have hcell' : μc (((CLS : ℤ) + 2 + 2 * (τ : ℤ)).toNat) = μ (CLS + 2 + 2 * τ) := by
    rw [show ((CLS : ℤ) + 2 + 2 * (τ : ℤ)).toNat = CLS + 2 + 2 * τ by omega]; exact hcell
  have hLn1 : max 1 L ≤ n := by omega
  have hsq : ((max 1 L : ℕ) : ℤ) * ((max 1 L : ℕ) : ℤ) ≤ (n : ℤ) * n := by
    have : ((max 1 L : ℕ) : ℤ) ≤ n := by exact_mod_cast hLn1
    have h0 : (0 : ℤ) ≤ ((max 1 L : ℕ) : ℤ) := Nat.cast_nonneg _
    nlinarith
  have heZ : (((μ (CLS + 2 + 2 * τ)).toNat : ℕ) : ℤ) = μ (CLS + 2 + 2 * τ) := Int.toNat_of_nonneg he0
  light_set (μ (CLS + 2 + 2 * τ)) using hcell'
  have hWt : (10 ^ 10 : ℤ) * ((((μ (CLS + 2 + 2 * τ)).toNat : ℕ) : ℤ) +
      ((max 1 L : ℕ) : ℤ) * ((max 1 L : ℕ) : ℤ) + 1) ≤ lim.word := by
    rw [heZ]; nlinarith
  have hPB : PAR + 10 * τ + 9 ≤ lim.space := by omega
  light_call (sr2h2qcfrpTup_meets (d := d + 1) hTup hQ hPow (μ := μc) (L := L) (L' := max 1 L)
    (e := (μ (CLS + 2 + 2 * τ)).toNat) (w := w) (PB := PAR + 10 * τ) (by omega) (by omega)
    (by omega) hWt hLw hPB hsw) using heZ with r μ' ⟨hr, hws, hfr⟩
  subst hr
  refine ⟨by simp [setLocal], μ', ?_, ?_, ?_⟩
  · show _ = _
    simp only [update_frame_setLocal]
    simp [setLocal, heZ]
  · intro i hi j hj
    rcases Nat.lt_or_ge i τ with h1 | h1
    · rw [hfr _ (by omega)]; exact hm1 i h1 j hj
    · obtain rfl : i = τ := by omega
      have := hws j hj
      rw [show PAR + 10 * i + j = PAR + 10 * i + j from rfl]
      exact this
  · intro x hx
    rw [hfr x (by omega)]
    exact hm2 x (by omega)

set_option maxHeartbeats 4000000 in
theorem sr2h2qcfrpTop_meets {p pLog pQ pPow pTup : ℕ}
    (hp : P[p]? = some (sr2h2qcfrpBody pLog pQ pPow pTup))
    (hLog : P[pLog]? = some hiLog2Body) (hQ : P[pQ]? = some a1sKQBody)
    (hPow : P[pPow]? = some niPow2Body) (hTup : P[pTup]? = some (sr2h2qcfrpTup pQ pPow))
    {μ : ℕ → ℤ} {n w nT CLS PAR : ℕ} (hn : 1 ≤ n) (hd : d + 3 ≤ lim.depth)
    (hW : (10 ^ 10 : ℤ) * ((n : ℤ) * n + 1) ≤ lim.word)
    (hE : ∀ τ < nT, 0 ≤ μ (CLS + 2 + 2 * τ) ∧
      (10 ^ 10 : ℤ) * (μ (CLS + 2 + 2 * τ) + n * n + 1) ≤ lim.word)
    (hsp : PAR + 10 * nT ≤ lim.space) (hCsp : CLS + 2 + 2 * nT ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hdisj : CLS + 2 + 2 * nT ≤ PAR ∨ PAR + 10 * nT ≤ CLS) :
    Meets lim P p d [(n : ℤ), w, nT, CLS, PAR] μ (sr2h2qcfrpT n nT) fun r μ' => r = 0 ∧
      (∀ τ < nT, ∀ j < 9, μ' (PAR + 10 * τ + j) =
        ((sr2h2qcfrpWords n w (μ (CLS + 2 + 2 * τ)).toNat).getD j 0 : ℕ)) ∧
      ∀ x, (x < PAR ∨ PAR + 10 * nT ≤ x ∨ (PAR ≤ x ∧ (x - PAR) % 10 = 9)) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfrpBody
  rw [show frame [(n : ℤ), w, nT, CLS, PAR] = frame [(n : ℤ), w, nT, CLS, PAR, 0, 0, 0, 0, 0, 0, 0, 0]
    from (frame_append_zeros _ 8).symm]
  obtain ⟨L, hL⟩ : ∃ L, L = sr2h2qcfrpL n := ⟨_, rfl⟩
  have hLg : Nat.log 2 n * 199401 / 200000 = L := by
    rw [hL]; unfold sr2h2qcfrpL; rw [Nat.log2_eq_log_two]
  have hlgn : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  have hLlg : L ≤ Nat.log 2 n := by omega
  have hLn : L ≤ n := le_trans hLlg hlgn
  have hn0 : (n : ℤ) ≤ lim.word := by nlinarith
  have hnn : (n : ℤ) ≤ (n : ℤ) * n := by nlinarith
  have hLw : (2 ^ L : ℤ) ≤ lim.word := by
    have h1 : 2 ^ L ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) hLlg
    have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have : (2 ^ L : ℤ) ≤ n := by exact_mod_cast h1.trans h2
    omega
  have hTdef : sr2h2qcfrpT n nT = 20 * Nat.log 2 n + 2 * a1sKQT (Nat.size L) + 30 * L + 400 +
      nT * (sr2h2qcfrpTupT L + 60) := by unfold sr2h2qcfrpT; rw [← hL]
  rw [hTdef]
  have hw1 : (1 : ℤ) ≤ lim.word := by nlinarith
  have hTq1 : a1sKQT (Nat.size (Nat.log 2 n * 199401 / 200000)) ≤ a1sKQT (Nat.size L) := by
    rw [hLg]
  have hqa : ((Nat.log 2 n * 199401 : ℕ) : ℤ) = ((Nat.log 2 n : ℕ) : ℤ) * 199401 := by
    push_cast; ring
  have hlgZ : ((Nat.log 2 n : ℕ) : ℤ) ≤ n := by exact_mod_cast hlgn
  light_call (hiLog2_meets (d := d + 1) hLog hn hn0) with r μ1 ⟨rfl, rfl⟩
  light_call (a1sKQ_meets (d := d + 1) hQ _ (a := Nat.log 2 n * 199401) (b := 200000)
    (by norm_num) (by push_cast; nlinarith)) using hqa with r μ2 ⟨hr, rfl⟩
  rw [hLg] at hr
  subst hr
  light_set (L : ℤ)
  light_piece (sr2h2qcfrpMax_ends (L := L) hw1) with σ hσ
  subst hσ
  light_call (niPow2_meets (d := d + 1) hPow (μ := _) (k := L) (by exact_mod_cast hLw))
    with r μ3 ⟨rfl, rfl⟩
  have hqb : ((L * 6217 : ℕ) : ℤ) = (L : ℤ) * 6217 := by push_cast; ring
  have hq6L : L * 6217 / 6250 ≤ L := by omega
  have hTq2 : a1sKQT (Nat.size (L * 6217 / 6250)) ≤ a1sKQT (Nat.size L) := a1sKQT_size_mono hq6L
  light_call (a1sKQ_meets (d := d + 1) hQ _ (a := L * 6217) (b := 6250)
    (by norm_num) (by push_cast; nlinarith)) using hqb with r μ4 ⟨hr, rfl⟩
  subst hr
  have hp6 : (2 ^ (L * 6217 / 6250) : ℤ) ≤ lim.word := by
    have : 2 ^ (L * 6217 / 6250) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hq6L
    have h2 : (2 ^ (L * 6217 / 6250) : ℤ) ≤ 2 ^ L := by exact_mod_cast this
    omega
  light_call (niPow2_meets (d := d + 1) hPow (μ := _) (k := L * 6217 / 6250) hp6) with r μ5 ⟨rfl, rfl⟩
  light_set (0 : ℤ)
  have hnT : (nT : ℤ) ≤ lim.word := by
    have : nT ≤ lim.space := by omega
    have : (nT : ℤ) ≤ lim.space := by exact_mod_cast this
    omega
  refine Ends.pieceThen (Ends.forVar (lim := lim) (P := P) (d := d) (i := 10) (hi := v 2)
    (T := nT * (sr2h2qcfrpTupT L + 60) + 10)
    (Q := fun σ => sr2h2qcfrpInv μ5 n w nT CLS PAR L nT σ)
    (sr2h2qcfrpInv μ5 n w nT CLS PAR L) nT (fun _ => sr2h2qcfrpTupT L + 50)
    ?start ?round ?done ?bound hnT ?hT) ?_ ?_
  case start =>
    refine ⟨μ5, ?_, fun i hi => absurd hi (by omega), fun x _ => rfl⟩
    simp only [update_frame_setLocal]
    simp [setLocal]
  case round =>
    intro j σ hj hl hI
    exact sr2h2qcfrpRound hQ hPow hTup hn hd hLn hW hE hLw hsp hCsp hsw hdisj hj hI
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
    have hW' : ∀ e, sr2h2qcfrpWords n w e = sr2h2qcfrpWords' L (max 1 L) w e := by
      intro e; unfold sr2h2qcfrpWords sr2h2qcfrpL'; rw [← hL]
    refine ⟨by simp [setLocal], fun τ hτ j hj => ?_, fun x hx => hm2 x hx⟩
    rw [hW']
    exact hm1 τ hτ j hj
  · simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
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
# Hub planner core, stage F RAM, the outer table (`ModSr2Hub2PlanQCoreFRamOB`)

Prefix `sr2h2qcfob`.  Core: this file (`sr2h2qcfob_core_meets`). Final form with the frame
`Sr2h2qcFrmAt` and `Fr.outer`: `ModSr2Hub2PlanQCoreFRamOBTop` (`sr2h2qcfob_meets`). Assembler: place `sr2h2qcfobBody pQ` as a
procedure, `pQ` = index of `a1sKQBody` (division), call with args `[RB, OB, nV*nSub]` at depth `d` with `d + 2 ≤ depth`.

**Final statement** (`sr2h2qcfob_meets`, in OBTop): hypotheses `hC : Sr2h2qcFrmAt Fr RB μ`, `2 ACU^t + 2 ≤ word`, `2 nBin + 2 ≤ word`,
`t ≤ word`, disjointness `OB + nV nSub ≤ BIN0 ∨ BIN0 + nV nSub ≤ OB` (`BIN0 = sr2h2qcfobBin μ RB = μ[μ[RB]+5]`),
`BIN0 + nV nSub ≤ space`, `OB + nV nSub ≤ space`, `RB + 7 ≤ space`, `FRM0 + 6 ≤ space` (`FRM0 = sr2h2qcfobFrm μ RB = μ[RB]`),
`space ≤ word`, `d + 2 ≤ depth`. Conclusion: `Meets lim P p d [RB, OB, nV*nSub] μ (sr2h2qcfobT (nV*nSub) t (size nBin))` with post
`r = 0 ∧ (∀ v s, μ'[OB + v nSub + s] = Fr.outer (v,s)) ∧ ∀ y, (y < OB ∨ OB + nV nSub ≤ y) → μ' y = μ y` (nV = E.x.n).
Time `≤ (nV nSub + t + 1)(30 (size nBin + 1)^2 + 60)` (`sr2h2qcfobT_le`). The proof of `2 ACU^t + 2 ≤ word` is the assembler's
(math: `ACU^t ≤ 2^c0 n`, see `ModSr2Hub2PlanQCoreCMath`); `ACU^t` is computed by `t` multiplications (no saturation).

## Statement (core form `sr2h2qcfob_core_meets`)
`sr2h2qcfobBody pQ` (args `[RB, OB, N]`, procedure `pQ` = `a1sKQBody`; locals `3 FRM`, `4 t`, `5 ACU`, `6 BIN`,
`7` the power `ACU^j`, `8` counter, `9` quotient) reads `FRM = μ[RB]` (region C header word 0), `t = μ[FRM+1]`,
`ACU = μ[RB+6]`, `BIN = μ[FRM+5]`, computes `nIn = ACU^t` by `t` multiplications, and writes
`μ'[OB + i] = μ[BIN + i] / ACU^t` for `i < N` (`N = nV * nSub`, row-major `i = v * nSub + s`).
Result `0`; everything outside `[OB, OB + N)` unchanged. Time `sr2h2qcfobT N t S = N (a1sKQT S + 20) + 12 t + 60` where
`S` bounds `Nat.size (BIN[i] / ACU^t)`. Word hypotheses: `2 ACU^t + 2 ≤ word`, `2 BIN[i] + 2 ≤ word`,
`space ≤ word`, `fr + cells ≤ space` for every region separately; depth `d + 2 ≤ lim.depth`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The body. -/
def sr2h2qcfobBody (pQ : ℕ) : Stmt :=
  .set 3 (M (v 0)) ;; .set 4 (M (v 3 +' k 1)) ;; .set 5 (M (v 0 +' k 6)) ;; .set 6 (M (v 3 +' k 5)) ;;
  .set 7 (k 1) ;;
  Stmt.for 8 (v 4) (.set 7 (v 7 *' v 5)) ;;
  Stmt.for 8 (v 2) (.call pQ [M (v 6 +' v 8), v 7] 9 ;; .store (v 1 +' v 8) (v 9)) ;;
  .set 0 (k 0)

/-- Total time; `S` bounds the bit size of every quotient. -/
def sr2h2qcfobT (N t S : ℕ) : ℕ := N * (a1sKQT S + 20) + 12 * t + 60

/-- Power loop invariant. -/
def sr2h2qcfobPInv (μ : ℕ → ℤ) (RB OB N FRM t ACU BIN : ℕ) (j : ℕ) (σ : State) : Prop :=
  σ = ⟨frame [(RB : ℤ), OB, N, FRM, t, ACU, BIN, ((ACU ^ j : ℕ) : ℤ), j, 0], μ⟩

/-- Table loop invariant. -/
def sr2h2qcfobInv (μ : ℕ → ℤ) (RB OB N FRM t ACU BIN : ℕ) (b : ℕ → ℕ) (j : ℕ) (σ : State) : Prop :=
  ∃ (μc : ℕ → ℤ) (x : ℤ), σ = ⟨frame [(RB : ℤ), OB, N, FRM, t, ACU, BIN, ((ACU ^ t : ℕ) : ℤ), j, x], μc⟩ ∧
    (∀ i < j, μc (OB + i) = ((b i / ACU ^ t : ℕ) : ℤ)) ∧
    ∀ y, (∀ i < j, y ≠ OB + i) → μc y = μ y

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem sr2h2qcfob_round {pQ : ℕ} (hQ : P[pQ]? = some a1sKQBody)
    {μ : ℕ → ℤ} {RB OB N FRM t ACU BIN : ℕ} {b : ℕ → ℕ} {S j : ℕ} {σ : State}
    (hb : ∀ i < N, μ (BIN + i) = (b i : ℤ)) (hnpos : 1 ≤ ACU ^ t)
    (hbw : ∀ i < N, (2 * (b i : ℤ) + 2) ≤ lim.word)
    (hS : ∀ i < N, Nat.size (b i / ACU ^ t) ≤ S)
    (hdis : OB + N ≤ BIN ∨ BIN + N ≤ OB) (hBs : BIN + N ≤ lim.space) (hOs : OB + N ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 ≤ lim.depth) (hj : j < N)
    (h : sr2h2qcfobInv μ RB OB N FRM t ACU BIN b j σ) :
    Ends lim P d (.call pQ [M (v 6 +' v 8), v 7] 9 ;; .store (v 1 +' v 8) (v 9)) σ (a1sKQT S + 12)
      fun σ' => σ'.loc 8 = ↑j ∧ sr2h2qcfobInv μ RB OB N FRM t ACU BIN b (j + 1)
        { loc := Function.update σ'.loc 8 (↑j + 1), mem := σ'.mem } := by
  obtain ⟨μc, x, rfl, h1, h2⟩ := h
  have hrd : μc (BIN + j) = (b j : ℤ) := by
    rw [h2 _ (fun i hi => by omega)]; exact hb j hj
  have hrd' : μc (((BIN : ℤ) + j).toNat) = (b j : ℤ) := by
    have : ((BIN : ℤ) + j).toNat = BIN + j := by omega
    rw [this]; exact hrd
  have hTL : a1sKQT (Nat.size (b j / ACU ^ t)) ≤ a1sKQT S := by
    unfold a1sKQT; gcongr; exact hS j hj
  have hbj := hbw j hj
  light_call (a1sKQ_meets (d := d + 1) hQ μc (a := b j) (b := ACU ^ t) hnpos hbj) using hrd' with r μ' ⟨hr, hμ⟩
  subst hr hμ
  light_store (OB + j) (((b j / ACU ^ t : ℕ)) : ℤ)
  refine ⟨by simp [setLocal, frame], Function.update μ' (OB + j) (((b j / ACU ^ t : ℕ)) : ℤ),
    (((b j / ACU ^ t : ℕ)) : ℤ), ?_, ?_, ?_⟩
  · show _ = _
    simp only [update_frame_setLocal]
    simp only [setLocal, Nat.cast_add, Nat.cast_one]
  · intro i hi
    by_cases e : i = j
    · subst e
      rw [Function.update_self]
    · rw [Function.update_of_ne (by omega), h1 i (by omega)]
  · intro y hy
    rw [Function.update_of_ne (hy j (by omega))]
    exact h2 y (fun i hi => hy i (by omega))

set_option maxHeartbeats 8000000 in
/-- **The outer table, core form.** -/
theorem sr2h2qcfob_core_meets {p pQ : ℕ} (hp : P[p]? = some (sr2h2qcfobBody pQ))
    (hQ : P[pQ]? = some a1sKQBody)
    {μ : ℕ → ℤ} {RB OB N FRM t ACU BIN : ℕ} {b : ℕ → ℕ} {S : ℕ}
    (hFRM : μ RB = (FRM : ℤ)) (ht : μ (FRM + 1) = (t : ℤ)) (hA : μ (RB + 6) = (ACU : ℤ))
    (hBN : μ (FRM + 5) = (BIN : ℤ))
    (hb : ∀ i < N, μ (BIN + i) = (b i : ℤ)) (hnpos : 1 ≤ ACU ^ t)
    (hpw : (2 * ((ACU ^ t : ℕ) : ℤ) + 2) ≤ lim.word) (htw : (t : ℤ) ≤ lim.word)
    (hbw : ∀ i < N, (2 * (b i : ℤ) + 2) ≤ lim.word)
    (hS : ∀ i < N, Nat.size (b i / ACU ^ t) ≤ S)
    (hdis : OB + N ≤ BIN ∨ BIN + N ≤ OB) (hBs : BIN + N ≤ lim.space) (hOs : OB + N ≤ lim.space)
    (hRs : RB + 7 ≤ lim.space) (hFs : FRM + 6 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 ≤ lim.depth) :
    Meets lim P p d [(RB : ℤ), OB, N] μ (sr2h2qcfobT N t S) fun r μ' => r = 0 ∧
      (∀ i < N, μ' (OB + i) = ((b i / ACU ^ t : ℕ) : ℤ)) ∧
      ∀ y, (y < OB ∨ OB + N ≤ y) → μ' y = μ y := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfobBody sr2h2qcfobT
  rw [show frame [(RB : ℤ), OB, N] = frame [(RB : ℤ), OB, N, 0, 0, 0, 0, 0, 0, 0] from
    (frame_append_zeros _ 7).symm]
  have hnw : (N : ℤ) ≤ lim.word := by
    have : (N : ℤ) ≤ lim.space := by exact_mod_cast (by omega : N ≤ lim.space)
    omega
  have hFRM' : μ (((RB : ℤ)).toNat) = (FRM : ℤ) := by simpa using hFRM
  have ht' : μ (((FRM : ℤ) + 1).toNat) = (t : ℤ) := by
    have : ((FRM : ℤ) + 1).toNat = FRM + 1 := by omega
    rw [this]; exact ht
  have hA' : μ (((RB : ℤ) + 6).toNat) = (ACU : ℤ) := by
    have : ((RB : ℤ) + 6).toNat = RB + 6 := by omega
    rw [this]; exact hA
  have hBN' : μ (((FRM : ℤ) + 5).toNat) = (BIN : ℤ) := by
    have : ((FRM : ℤ) + 5).toNat = FRM + 5 := by omega
    rw [this]; exact hBN
  have hFw : (FRM : ℤ) ≤ lim.word := by
    have : (FRM : ℤ) ≤ lim.space := by exact_mod_cast (by omega : FRM ≤ lim.space)
    omega
  light_set (FRM : ℤ) using hFRM'
  light_set (t : ℤ) using ht'
  light_set (ACU : ℤ) using hA'
  light_set (BIN : ℤ) using hBN'
  light_set (1 : ℤ)
  refine Ends.pieceThen (Ends.forVar (lim := lim) (P := P) (d := d) (i := 8) (hi := v 4)
    (T := t * 12 + 6)
    (Q := fun σ => sr2h2qcfobPInv μ RB OB N FRM t ACU BIN t σ)
    (sr2h2qcfobPInv μ RB OB N FRM t ACU BIN) t (fun _ => 4) ?s ?r ?dn ?b htw ?tt) ?_ ?_
  case s =>
    simp only [update_frame_setLocal, sr2h2qcfobPInv]
    simp [setLocal]
  case r =>
    rintro j σ hj hl rfl
    have hACU : 1 ≤ ACU := by
      rcases Nat.eq_zero_or_pos ACU with h0 | h0
      · subst h0
        rw [zero_pow (by omega)] at hnpos
        omega
      · exact h0
    have hle : ACU ^ (j + 1) ≤ ACU ^ t := Nat.pow_le_pow_right hACU hj
    have hle2 : ACU ^ j ≤ ACU ^ t := Nat.pow_le_pow_right hACU hj.le
    have hc : ((ACU ^ (j + 1) : ℕ) : ℤ) ≤ ((ACU ^ t : ℕ) : ℤ) := by exact_mod_cast hle
    have hc2 : ((ACU ^ j : ℕ) : ℤ) ≤ ((ACU ^ t : ℕ) : ℤ) := by exact_mod_cast hle2
    have hz : (0 : ℤ) ≤ ((ACU ^ j : ℕ) : ℤ) := Nat.cast_nonneg _
    have hm : ((ACU ^ j : ℕ) : ℤ) * ACU = ((ACU ^ (j + 1) : ℕ) : ℤ) := by push_cast; ring
    have hm' : (ACU : ℤ) ^ j * ACU = ((ACU ^ (j + 1) : ℕ) : ℤ) := by push_cast; ring
    have hz2 : (0 : ℤ) ≤ ((ACU ^ (j + 1) : ℕ) : ℤ) := Nat.cast_nonneg _
    have hm'' : (ACU : ℤ) ^ (j + 1) = ((ACU ^ (j + 1) : ℕ) : ℤ) := by push_cast; ring
    light_set ((ACU ^ (j + 1) : ℕ) : ℤ) using hm, hm'
    refine ⟨by simp [setLocal, frame], ?_⟩
    simp only [sr2h2qcfobPInv, update_frame_setLocal]
    simp only [setLocal, Nat.cast_add, Nat.cast_one]
  case dn =>
    intro σ hσ hI
    exact hI
  case b =>
    rintro j σ hj hl rfl
    exact ⟨trivial, by simp [Expr.val, frame]⟩
  case tt =>
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    omega
  · rintro σ' hσ'
    unfold sr2h2qcfobPInv at hσ'
    subst hσ'
    refine Ends.pieceThen (Ends.forVar (lim := lim) (P := P) (d := d) (i := 8) (hi := v 2)
      (T := N * (a1sKQT S + 20) + 6)
      (Q := fun σ => sr2h2qcfobInv μ RB OB N FRM t ACU BIN b N σ)
      (sr2h2qcfobInv μ RB OB N FRM t ACU BIN b) N (fun _ => a1sKQT S + 12) ?s2 ?r2 ?dn2 ?b2 hnw
      ?tt2) ?_ ?_
    case s2 =>
      refine ⟨μ, 0, ?_, fun i hi => absurd hi (by omega), fun y _ => rfl⟩
      simp only [update_frame_setLocal]
      simp [setLocal]
    case r2 =>
      intro j σ hj hl hI
      exact sr2h2qcfob_round hQ hb hnpos hbw hS hdis hBs hOs hsw (by omega) hj hI
    case dn2 =>
      intro σ hσ hI
      exact hI
    case b2 =>
      rintro j σ hj hl ⟨μc, x, rfl, -⟩
      exact ⟨trivial, by simp [Expr.val, frame]⟩
    case tt2 =>
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
      nlinarith
    · rintro σ' ⟨μc, x, rfl, h1, h2⟩
      light_set (0 : ℤ)
      refine ⟨by simp [setLocal, frame], h1, fun y hy => h2 y (fun i hi => ?_)⟩
      omega
    · simp only [Expr.cost]; omega
  · simp only [Expr.cost]; omega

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
# Hub planner core, stage F RAM, the outer table, final form (`ModSr2Hub2PlanQCoreFRamOBTop`)

Prefix `sr2h2qcfob`. See `ModSr2Hub2PlanQCoreFRamOB` for the program and the core theorem.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The address of the frame, `μ[RB]`. -/
def sr2h2qcfobFrm (μ : ℕ → ℤ) (RB : ℕ) : ℕ := (μ RB).toNat

/-- The address of the `BIN` table, `μ[FRM + 5]`. -/
def sr2h2qcfobBin (μ : ℕ → ℤ) (RB : ℕ) : ℕ := (μ (sr2h2qcfobFrm μ RB + 5)).toNat


variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
/-- **The outer table (`sr2h2qcfob_meets`).** Region C at `RB` (`Sr2h2qcFrmAt Fr RB μ`); args `[RB, OB, nV * nSub]`.
Post: `r = 0`, `μ'[OB + v nSub + s] = Fr.outer (v, s)` for all `v < nV`, `s < nSub`, nothing else changes
(outside `[OB, OB + nV nSub)`). Time `sr2h2qcfobT (nV nSub) t (size nBin) ≤ (nV nSub + t + 1)(30 (size nBin + 1)^2 + 60)`. -/
theorem sr2h2qcfob_meets {E : Sr2PlanEnv} {nSub : ℕ} (Fr : Sr2hpxFr E nSub)
    {p pQ : ℕ} (hp : P[p]? = some (sr2h2qcfobBody pQ)) (hQ : P[pQ]? = some a1sKQBody)
    {μ : ℕ → ℤ} {RB OB : ℕ} (hC : Sr2h2qcFrmAt Fr RB μ)
    (hpw : (2 * ((Fr.F.dims.ACU ^ Fr.F.t : ℕ) : ℤ) + 2) ≤ lim.word)
    (hnb : (2 * (Fr.F.nBin : ℤ) + 2) ≤ lim.word) (htw : (Fr.F.t : ℤ) ≤ lim.word)
    (hdis : OB + E.x.n * nSub ≤ sr2h2qcfobBin μ RB ∨ sr2h2qcfobBin μ RB + E.x.n * nSub ≤ OB)
    (hBs : sr2h2qcfobBin μ RB + E.x.n * nSub ≤ lim.space) (hOs : OB + E.x.n * nSub ≤ lim.space)
    (hRs : RB + 7 ≤ lim.space) (hFs : sr2h2qcfobFrm μ RB + 6 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 ≤ lim.depth) :
    Meets lim P p d [(RB : ℤ), OB, ((E.x.n * nSub : ℕ) : ℤ)] μ
      (sr2h2qcfobT (E.x.n * nSub) Fr.F.t (Nat.size Fr.F.nBin)) fun r μ' => r = 0 ∧
      (∀ (v : Fin E.x.n) (s : Fin nSub), μ' (OB + v.val * nSub + s.val) = ((Fr.outer (v, s)).val : ℤ)) ∧
      ∀ y, (y < OB ∨ OB + E.x.n * nSub ≤ y) → μ' y = μ y := by
  obtain ⟨FRM, DEC, h0, h1, h2, h3, h4, h5, hA, h7, h8, ⟨ie, BIN, ROW, MID, PHI, PCL, -, hie, ht, hnB, hnR, hnM, hBN, -, -, -, -, -, -, -, hbin, -, -, -⟩, -⟩ := hC
  have hFRM : sr2h2qcfobFrm μ RB = FRM := by simp [sr2h2qcfobFrm, h0]
  have hBIN : sr2h2qcfobBin μ RB = BIN := by simp [sr2h2qcfobBin, hFRM, hBN]
  rw [hFRM] at hFs
  rw [hBIN] at hdis hBs
  set nV := E.x.n with hnV
  let b : ℕ → ℕ := fun i => if h : i / nSub < nV ∧ i % nSub < nSub then
    (Fr.F.bin (⟨i / nSub, h.1⟩, ⟨i % nSub, h.2⟩)).val else 0
  have hbN : ∀ i < nV * nSub, 0 < nSub ∧ b i < Fr.F.nBin ∧ ∀ (v : Fin nV) (s : Fin nSub),
      i = v.val * nSub + s.val → b i = (Fr.F.bin (v, s)).val := by
    intro i hi
    have hn0 : 0 < nSub := by
      rcases Nat.eq_zero_or_pos nSub with h | h
      · subst h; simp at hi
      · exact h
    have hv : i / nSub < nV := (Nat.div_lt_iff_lt_mul hn0).2 hi
    have hs : i % nSub < nSub := Nat.mod_lt _ hn0
    have hbi : b i = (Fr.F.bin (⟨i / nSub, hv⟩, ⟨i % nSub, hs⟩)).val := by
      simp only [b, dif_pos (And.intro hv hs)]
    refine ⟨hn0, by rw [hbi]; exact (Fr.F.bin _).isLt, fun v s hvs => ?_⟩
    have e1 : i / nSub = v.val := by
      rw [hvs, Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hn0, Nat.div_eq_of_lt s.isLt]; simp
    have e2 : i % nSub = s.val := by
      rw [hvs, Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt s.isLt
    rw [hbi]
    have : ((⟨i / nSub, hv⟩ : Fin nV), (⟨i % nSub, hs⟩ : Fin nSub)) = (v, s) :=
      Prod.ext (Fin.ext e1) (Fin.ext e2)
    rw [this]
  have hb : ∀ i < nV * nSub, μ (BIN + i) = (b i : ℤ) := by
    intro i hi
    obtain ⟨hn0, -, hv⟩ := hbN i hi
    have hv' : i / nSub < nV := (Nat.div_lt_iff_lt_mul hn0).2 hi
    have := hbin ⟨i / nSub, hv'⟩ ⟨i % nSub, Nat.mod_lt _ hn0⟩
    have e : i = (i / nSub) * nSub + i % nSub := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod i nSub).symm
    rw [hv ⟨i / nSub, hv'⟩ ⟨i % nSub, Nat.mod_lt _ hn0⟩ e]
    rw [← this]
    congr 1
    simp only []
    omega
  have hnpos : 1 ≤ Fr.F.dims.ACU ^ Fr.F.t := Fr.hA
  have core := sr2h2qcfob_core_meets (d := d) (lim := lim) (P := P) hp hQ (μ := μ) (RB := RB) (OB := OB)
    (N := nV * nSub) (FRM := FRM) (t := Fr.F.t) (ACU := Fr.F.dims.ACU) (BIN := BIN) (b := b)
    (S := Nat.size Fr.F.nBin) h0 ht hA hBN hb hnpos hpw htw
    (fun i hi => by
      have := (hbN i hi).2.1
      have : (b i : ℤ) ≤ Fr.F.nBin := by exact_mod_cast this.le
      omega)
    (fun i hi => by
      refine Nat.size_le_size ((Nat.div_le_self _ _).trans (hbN i hi).2.1.le))
    hdis hBs hOs hRs hFs hsw hd
  refine core.mono le_rfl ?_
  rintro r μ' ⟨hr, hpost, hfr⟩
  refine ⟨hr, fun v s => ?_, hfr⟩
  have hi : v.val * nSub + s.val < nV * nSub := by
    have := v.isLt; have := s.isLt
    nlinarith
  have := hpost _ hi
  rw [← Nat.add_assoc] at this
  rw [this, (hbN _ hi).2.2 v s rfl]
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
# Stage F RAM, body, call pieces P (`ModSr2Hub2PlanQCoreFRamZP3`), prefix `sr2h2qcfzp`
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Placement facts of the helpers used by the calls P, R, G, C, OB (a subset of `Sr2h2qcfzaPl`, plus OB at `o+1+37`). -/
structure Sr2h2qcfzpPl (P : Program) (o : ℕ) : Prop where
  hLog : P[o + 1 + 0]? = some hiLog2Body
  hQ : P[o + 1 + 1]? = some a1sKQBody
  hPow : P[o + 1 + 2]? = some niPow2Body
  hTup : P[o + 1 + 3]? = some (sr2h2qcfrpTup (o + 1 + 1) (o + 1 + 2))
  hEdge : P[o + 1 + 4]? = some sr2h2qcfrrEdge
  hRecs : P[o + 1 + 5]? = some (sr2h2qcfrrRecs (o + 1 + 4))
  hSort : P[o + 1 + 6]? = some APSPResearch.Frontier.h2q3sSortBody
  hDd : P[o + 1 + 7]? = some sr2h2qcfrrDdBody
  hRoff : P[o + 1 + 8]? = some sr2h2qcfrrRoffBody
  hPrj : P[o + 1 + 9]? = some sr2h2qcfrrPrjBody
  hRdRecs : P[o + 1 + 10]? = some sr2h2qcfcRdRecs
  hRb : P[o + 1 + 11]? = some (sr2h2qcfcRb (o + 1 + 10) (o + 1 + 6) (o + 1 + 8))
  hSdo : P[o + 1 + 12]? = some (sr2h2qcfcSdo (o + 1 + 6) (o + 1 + 7) (o + 1 + 8))
  hColRow : P[o + 1 + 13]? = some sr2h2qcfcColRow
  hLoopC : P[o + 1 + 14]? = some (sr2h2qcfcLoop (o + 1 + 13))
  hSlRow : P[o + 1 + 15]? = some sr2h2qcfcSlRow
  hLoopS : P[o + 1 + 16]? = some (sr2h2qcfcLoop (o + 1 + 15))
  hNch : P[o + 1 + 17]? = some (sr2h2qcfcNch (o + 1 + 1))
  hG : P[o + 1 + 18]? = some sr2h2qcfgBody
  hPtop : P[o + 1 + 19]? = some (sr2h2qcfrpBody (o + 1 + 0) (o + 1 + 1) (o + 1 + 2) (o + 1 + 3))
  hRbody : P[o + 1 + 20]? = some (sr2h2qcfrrBody (o + 1 + 5) (o + 1 + 6) (o + 1 + 7) (o + 1 + 8) (o + 1 + 9))
  hCbody : P[o + 1 + 21]? = some
    (sr2h2qcfcBody (o + 1 + 11) (o + 1 + 14) (o + 1 + 16) (o + 1 + 12) (o + 1 + 17))
  hOB : P[o + 1 + 37]? = some (sr2h2qcfobBody (o + 1 + 1))



/-- The parameter record of part G at the stage's registers (`LO := LOFF`, `SB := SUB`). -/
def sr2h2qcfzpGq (lim : Limits) (z : Sr2h2qcfzlLay) (a : Sr2h2qcfzpVals) (lo sb : ℕ → ℕ) (μ : ℕ → ℤ) :
    Sr2h2qcfgP lim :=
  ⟨a.LOFF, z.n, z.nSub, a.SUB, z.CO, z.CJ, z.CM, z.POS, lo, sb, μ⟩




/-- The prologue's reads survive any memory that agrees below `RE` (all reads lie below `RE`). -/
theorem sr2h2qcfzp_rd_keep {μ μ' : ℕ → ℤ} {z : Sr2h2qcfzlLay} {a : Sr2h2qcfzpVals}
    (h : Sr2h2qcfzpRd lim μ z a) (hk : ∀ x, x < z.RE → μ' x = μ x) : Sr2h2qcfzpRd lim μ' z a := by
  obtain ⟨hRE, hsp, hn1, hTCb, hn, hMW, hLOFF, hR, hBLK, hRI, hBASEb, hnSub, hSUB, hORIG, hRBb, hFRM, hFRMb,
    hnCls, hcls, hRCb, hEDG, hEDGb, hnE, hCLS, hCLSb, hnT, hRDb, hPH, hw⟩ := h
  refine ⟨hRE, hsp, hn1, hTCb, ?_, ?_, ?_, ?_, ?_, ?_, hBASEb, ?_, ?_, ?_, hRBb, ?_, hFRMb, ?_, ?_, hRCb, ?_,
    hEDGb, ?_, ?_, hCLSb, ?_, hRDb, ?_, ?_⟩
  · rw [hk _ (by omega)]; exact hn
  · rw [hk _ (by omega)]; exact hMW
  · rw [hk _ (by omega)]; exact hLOFF
  · rw [hk _ (by omega)]; exact hR
  · rw [hk _ (by omega)]; exact hBLK
  · rw [hk _ (by omega)]; exact hRI
  · rw [hk _ (by omega)]; exact hnSub
  · rw [hk _ (by omega)]; exact hSUB
  · rw [hk _ (by omega)]; exact hORIG
  · rw [hk _ (by omega)]; exact hFRM
  · rw [hk _ (by omega)]; exact hnCls
  · rw [hk _ (by omega)]; exact hcls
  · rw [hk _ (by omega)]; exact hEDG
  · rw [hk _ (by omega)]; exact hnE
  · rw [hk _ (by omega)]; exact hCLS
  · rw [hk _ (by omega)]; exact hnT
  · rw [hk _ (by omega)]; exact hPH
  · rw [hk _ (by omega)]; exact hw

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


namespace APSPResearch.Modular.SharedRows

open Light

variable {lim : Limits} {P : Program} {d : ℕ}



/-- Time of part C (without slack). -/
def Sr2h2qcfzpCT (z : Sr2h2qcfzlLay) (nR : ℕ) (tq : ℕ → ℤ) (blk : ℕ → ℕ) (run : ℕ → List ℕ) (bl ri : ℕ → ℕ) : ℕ :=
  sr2h2qcfcBodyT z.nT z.n z.nRd nR z.capC (sr2h2qcfcColL nR tq run).length
        (sr2h2qcfcSlL nR tq blk (sr2h2qcfcRdq z.nRd bl ri blk)).length
        (fun q => (run q).length) (fun q => (sr2h2qcfcSlRd tq blk (sr2h2qcfcRdq z.nRd bl ri blk) q).length) 


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Stage F RAM, body, the chain P;;R;;G;;C;;OB (`ModSr2Hub2PlanQCoreFRamZP5`), prefix `sr2h2qcfzp`
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Post of part P (as a predicate of the memories before/after). -/
def Sr2h2qcfzpPPost (z : Sr2h2qcfzlLay) (a : Sr2h2qcfzpVals) (μ μ' : ℕ → ℤ) : Prop :=
  (∀ τ < z.nT, ∀ j < 9, μ' (z.PAR + 10 * τ + j) =
    ((sr2h2qcfrpWords z.n a.w (μ (a.CLS + 2 + 2 * τ)).toNat).getD j 0 : ℕ)) ∧
  ∀ x, (x < z.PAR ∨ z.PAR + 10 * z.nT ≤ x ∨ (z.PAR ≤ x ∧ (x - z.PAR) % 10 = 9)) → μ' x = μ x

/-- Post of part R. -/
def Sr2h2qcfzpRPost (z : Sr2h2qcfzlLay) (ed : ℕ → ℕ → ℕ) (sb : ℕ → ℕ) (μ μ' : ℕ → ℤ) : Prop :=
  sr2h2qcfrrRows μ' z.RD (sr2h2qcfrrDl z.n z.nSub z.nE ed sb) ∧
  (∀ τ ≤ z.nT, μ' (z.RO + τ) =
    (sr2h2qcfrrLt ((sr2h2qcfrrDl z.n z.nSub z.nE ed sb).map fun r => r.getD 0 0) τ : ℕ)) ∧
  sr2h2qcfrrRows μ' z.BLK (sr2h2qcfrrBl z.n z.nSub z.nE ed sb) ∧
  (∀ τ ≤ z.nT, μ' (z.BO + τ) =
    (sr2h2qcfrrLt ((sr2h2qcfrrBl z.n z.nSub z.nE ed sb).map fun r => r.getD 0 0) τ : ℕ)) ∧
  μ' z.CNTR = (sr2h2qcfrrDl z.n z.nSub z.nE ed sb).length ∧
  μ' (z.CNTR + 1) = (sr2h2qcfrrBl z.n z.nSub z.nE ed sb).length ∧
  ∀ x, (x < z.RW ∨ z.CNTR + 2 ≤ x) → μ' x = μ x

/-- Post of part G. -/
def Sr2h2qcfzpGPost (z : Sr2h2qcfzlLay) (lo gsb : ℕ → ℕ) (μ μ' : ℕ → ℤ) : Prop :=
  (∀ i ≤ z.n * z.nSub, μ' (z.CO + i) = (sr2h2qcfgPre lo z.n z.nSub gsb i : ℕ)) ∧
  sr2h2qcfgPre lo z.n z.nSub gsb (z.n * z.nSub) ≤ z.n * z.n ∧
  (∀ k < z.n * z.nSub, SegN μ' (z.CJ + sr2h2qcfgPre lo z.n z.nSub gsb k)
    ((sr2h2qcfgCl lo z.n z.nSub gsb (z.n * z.n) k).map (· % z.n)) ∧
    SegN μ' (z.CM + sr2h2qcfgPre lo z.n z.nSub gsb k)
      ((sr2h2qcfgCl lo z.n z.nSub gsb (z.n * z.n) k).map (sr2h2qcfgD lo))) ∧
  ∀ x, ¬ ((z.CO ≤ x ∧ x < z.CO + z.n * z.nSub + 1) ∨ (z.POS ≤ x ∧ x < z.POS + z.n * z.nSub) ∨
    (z.CJ ≤ x ∧ x < z.CJ + z.n * z.n) ∨ (z.CM ≤ x ∧ x < z.CM + z.n * z.n)) → μ' x = μ x

/-- G writes only at or above `CO`. -/
theorem sr2h2qcfzp_G_below (z : Sr2h2qcfzlLay) {lo gsb : ℕ → ℕ} {μ μ' : ℕ → ℤ}
    (h : Sr2h2qcfzpGPost z lo gsb μ μ') (hCJ : z.CO ≤ z.CJ) (hCM : z.CO ≤ z.CM) (hPOS : z.CO ≤ z.POS) (x : ℕ) (hx : x < z.CO) : μ' x = μ x := by
  apply h.2.2.2 x
  omega


/-- Post of part OB. -/
def Sr2h2qcfzpOBPost {E : Sr2PlanEnv} (z : Sr2h2qcfzlLay) (Fr : Sr2hpxFr E z.nSub) (μ μ' : ℕ → ℤ) : Prop :=
  (∀ (v : Fin E.x.n) (s : Fin z.nSub), μ' (z.OB + v.val * z.nSub + s.val) = ((Fr.outer (v, s)).val : ℤ)) ∧
  ∀ y, (y < z.OB ∨ z.OB + E.x.n * z.nSub ≤ y) → μ' y = μ y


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
# Hub planner core, stage F, part K: one block `(tau, c)` (`ModSr2Hub2PlanQCoreFRamKBlk`)

Prefix `sr2h2qcfkz`. The procedure `sr2h2qcfkzBody` runs, for one block: merge, walk, chunk count, key
emission and `Fin` for the two slab halves `cc`, `cc + 1`, and the packed-row records.

Args `[0 RI, 1 nE, 2 MS0, 3 RW, 4 cap, 5 BR, 6 OB, 7 nSub, 8 tau, 9 cc, 10 LAYb, 11 PRWb, 12 lb, 13 pb,
14 KEYSb, 15 nC, 16 SC]`; locals `17 nL, 18 nCs, 19 -, 20 nCh, 21 kp0, 22 kp1, 23 tmp, 24 MSo, 25 LYo,
26 CSo, 27 KO, 29 cc + 1`. Scratch at `SC`: `HD (2) | MSo (nE) | LYo (6 nE) | CS (nC) | KO (4 nC)`.
Post: `r = 2 nk0`, `SC = nCs`, `SC + 1 = nL`, the layer words at `LAYb`, the packed rows at `PRWb`,
the key words at `KEYSb`, all else outside the scratch and the outputs unchanged.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The block. -/
def sr2h2qcfkzBody (pM pW pC pK pP pF : ℕ) : Stmt :=
  .set 24 (v 16 +' k 2) ;;
  .set 25 (v 24 +' v 1) ;;
  .set 26 (v 25 +' k 6 *' v 1) ;;
  .set 27 (v 26 +' v 15) ;;
  .call pM [v 0, v 1, v 2, v 3, v 24, v 25] 17 ;;
  .call pW [v 24, v 25, v 17, v 4, v 26, v 10, v 16] 23 ;;
  .set 18 (M (v 16)) ;;
  .call pC [v 18, v 5] 20 ;;
  .call pK [v 26, v 18, v 5, v 10, v 6, v 7, v 27, v 8, v 9, v 20] 21 ;;
  .call pP [v 26, v 18, v 10, v 11, v 12] 23 ;;
  .call pF [v 27, v 21, v 14, v 13, v 5, v 18] 23 ;;
  .set 29 (v 9 +' k 1) ;;
  .call pK [v 26, v 18, v 5, v 10, v 6, v 7, v 27, v 8, v 29, v 20] 22 ;;
  .call pF [v 27, v 22, v 14 +' k 6 *' v 21, v 13, v 5, v 18] 23 ;;
  .set 0 (v 21 +' v 22)

/-- The time of a block. -/
def sr2h2qcfkzT (nE nCs : ℕ) : ℕ := 600 * nE + 1300 * nCs + 1300

/-- Layout and data of a block. -/
structure Sr2h2qcfkzP (lim : Limits) where
  D : Sr2h2qcfkzD
  RI : ℕ
  MS0 : ℕ
  RW : ℕ
  OB : ℕ
  nSub : ℕ
  LAYb : ℕ
  PRWb : ℕ
  lb : ℕ
  pb : ℕ
  KEYSb : ℕ
  nC : ℕ
  SC : ℕ
  Inp : ℕ → Prop
  μ0 : ℕ → ℤ

namespace Sr2h2qcfkzP
variable {lim : Limits} (z : Sr2h2qcfkzP lim)

def Sz : ℕ := 2 + 7 * z.D.nE + 5 * z.nC
def MSo : ℕ := z.SC + 2
def LYo : ℕ := z.SC + 2 + z.D.nE
def CSo : ℕ := z.SC + 2 + 7 * z.D.nE
def KO : ℕ := z.SC + 2 + 7 * z.D.nE + z.nC

structure Ok : Prop where
  sw : (lim.space : ℤ) ≤ lim.word
  c100 : (100 : ℤ) ≤ lim.word
  good : z.D.Good
  hnC : z.D.nCs ≤ z.nC
  mRI : SegN z.μ0 z.RI z.D.Rs
  mMS : SegN z.μ0 z.MS0 z.D.Ms
  mRW : ∀ i ∈ z.D.Rs, ∀ t < 4, z.μ0 (z.RW + 6 * i + 1 + t) = (z.D.rw i t : ℕ)
  mOB : ∀ i ∈ z.D.Rs, z.μ0 (z.OB + z.D.rw i 0 * z.nSub + z.D.rw i 1) = (z.D.tgR i : ℕ)
  inRI : ∀ t < z.D.nE, z.Inp (z.RI + t)
  inMS : ∀ t < z.D.nE, z.Inp (z.MS0 + t)
  inRW : ∀ i ∈ z.D.Rs, ∀ t < 4, z.Inp (z.RW + 6 * i + 1 + t)
  inOB : ∀ i ∈ z.D.Rs, z.Inp (z.OB + z.D.rw i 0 * z.nSub + z.D.rw i 1)
  hInp : ∀ a, z.Inp a → a < lim.space ∧ (a < z.SC ∨ z.SC + z.Sz ≤ a) ∧
    (a < z.LAYb ∨ z.LAYb + 4 * z.D.nL ≤ a) ∧ (a < z.PRWb ∨ z.PRWb + 3 * z.D.nCs ≤ a) ∧
    (a < z.KEYSb ∨ z.KEYSb + 12 * z.D.nk0 ≤ a)
  spRI : z.RI + z.D.nE ≤ lim.space
  spMS : z.MS0 + z.D.nE ≤ lim.space
  spS : z.SC + z.Sz ≤ lim.space
  spL : z.LAYb + 4 * z.D.nL ≤ lim.space
  spP : z.PRWb + 3 * z.D.nCs ≤ lim.space
  spK : z.KEYSb + 12 * z.D.nk0 ≤ lim.space
  dSL : z.SC + z.Sz ≤ z.LAYb ∨ z.LAYb + 4 * z.D.nL ≤ z.SC
  dSP : z.SC + z.Sz ≤ z.PRWb ∨ z.PRWb + 3 * z.D.nCs ≤ z.SC
  dSK : z.SC + z.Sz ≤ z.KEYSb ∨ z.KEYSb + 12 * z.D.nk0 ≤ z.SC
  dLP : z.LAYb + 4 * z.D.nL ≤ z.PRWb ∨ z.PRWb + 3 * z.D.nCs ≤ z.LAYb
  dLK : z.LAYb + 4 * z.D.nL ≤ z.KEYSb ∨ z.KEYSb + 12 * z.D.nk0 ≤ z.LAYb
  dPK : z.PRWb + 3 * z.D.nCs ≤ z.KEYSb ∨ z.KEYSb + 12 * z.D.nk0 ≤ z.PRWb
  hbig : ((z.Sz + 4 * z.D.nL + 3 * z.D.nCs + 12 * z.D.nk0 +
    z.nSub + 2 * z.D.cap + z.D.BR + z.D.τ + z.D.cc + z.lb + z.pb +
    8 * z.D.nE + 8 * z.nC + 2 * z.D.Ms.sum + z.D.Rs.sum + 100 : ℕ) : ℤ) ≤ lim.word
  hRW : ∀ i ∈ z.D.Rs, ((z.RW + 6 * i + 6 : ℕ) : ℤ) ≤ lim.word ∧ (i : ℤ) + 1 ≤ lim.word ∧
    ∀ t < 4, ((z.D.rw i t : ℕ) : ℤ) + 1 ≤ lim.word
  hOBw : ∀ i ∈ z.D.Rs, ((z.OB + z.D.rw i 0 * z.nSub + z.D.rw i 1 : ℕ) : ℤ) ≤ lim.word ∧
    ((z.D.tgR i : ℕ) : ℤ) ≤ lim.word

/-- Everything in `Inp` is outside the scratch. -/
theorem inp_out (hok : z.Ok) {a : ℕ} (h : z.Inp a) : a < z.SC ∨ z.SC + z.Sz ≤ a := (hok.hInp a h).2.1

theorem okM (hok : z.Ok) : (z.D.mP (lim := lim) z.RI z.MS0 z.RW z.MSo z.LYo z.μ0).Ok := by
  have hg := hok.good
  have hnE : z.D.nE = z.D.Rs.length := rfl
  have hS := hok.spS
  have hbig := hok.hbig
  have hSz : z.Sz = 2 + 7 * z.D.nE + 5 * z.nC := rfl
  have hMSo : z.MSo = z.SC + 2 := rfl
  have hLYo : z.LYo = z.SC + 2 + z.D.nE := rfl
  refine ⟨hok.sw, hok.c100, hg.len, hok.mRI, hok.mMS, hok.mRW, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · exact hok.spRI
  · exact hok.spMS
  · show z.MSo + z.D.Rs.length ≤ lim.space; omega
  · show z.LYo + 6 * z.D.Rs.length ≤ lim.space; omega
  · intro i hi
    have := (hok.hInp _ (hok.inRW i hi 3 (by omega))).1
    show z.RW + 6 * i + 5 ≤ lim.space
    omega
  · show z.MSo + z.D.Rs.length ≤ z.LYo ∨ _; left; omega
  · intro t ht
    have ht' : t < z.D.nE := ht
    have := z.inp_out hok (hok.inRI t ht')
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      simp only [Sr2h2qcfkmP.InA, Sr2h2qcfkmP.InB, Sr2h2qcfkmP.ne, Sr2h2qcfkzD.mP] at h <;> omega
  · intro t ht
    have ht' : t < z.D.nE := ht
    have := z.inp_out hok (hok.inMS t ht')
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      simp only [Sr2h2qcfkmP.InA, Sr2h2qcfkmP.InB, Sr2h2qcfkmP.ne, Sr2h2qcfkzD.mP] at h <;> omega
  · intro i hi t ht
    have := z.inp_out hok (hok.inRW i hi t ht)
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      simp only [Sr2h2qcfkmP.InA, Sr2h2qcfkmP.InB, Sr2h2qcfkmP.ne, Sr2h2qcfkzD.mP] at h <;> omega
  · have h1 : (z.D.Ms.sum : ℤ) + z.D.Rs.length + z.D.Rs.sum +
        6 * z.D.Rs.length + 20 ≤ lim.word := by
      have : ((z.D.Ms.sum + z.D.Rs.length + z.D.Rs.sum +
        6 * z.D.Rs.length + 20 : ℕ) : ℤ) ≤ lim.word := by
        refine le_trans ?_ hbig
        exact_mod_cast (by omega : _ ≤ _)
      exact_mod_cast this
    exact h1
  · intro i hi; exact (hok.hRW i hi).1
  · intro i hi; exact (hok.hRW i hi).2.1
  · intro i hi t ht
    have := (hok.hRW i hi).2.2 t ht
    show ((z.D.rw i t : ℕ) : ℤ) ≤ lim.word
    omega

/-- The walk's data. -/
def wP (μ1 : ℕ → ℤ) : Sr2h2qcfwP lim :=
  ⟨z.MSo, z.LYo, z.D.nL, z.D.cap, z.CSo, z.LAYb, z.SC, z.nC, z.D.nL, z.D.mm, z.D.lw, μ1⟩

theorem wP_fold (μ1 : ℕ → ℤ) :
    sr2h2qcfkfFold (z.wP μ1).cap ((List.range (z.wP μ1).nL).map (z.wP μ1).it) = z.D.Cs := by
  have := z.D.items_eq
  show sr2h2qcfkfFold z.D.cap ((List.range z.D.nL).map fun j => (z.D.lw j 0, z.D.mm j)) = _
  rw [this]; rfl

theorem wP_out_le (μ1 : ℕ → ℤ) : ∀ j ≤ z.D.nL,
    (sr2h2qcfwSt z.D.cap (z.wP μ1).it j).out.length ≤ z.D.nCs := by
  have hf := sr2h2qcfw_fold_eq z.D.cap (z.wP μ1).it z.D.nL
  have hf2 := z.wP_fold μ1
  have hlen : (sr2h2qcfwSt z.D.cap (z.wP μ1).it z.D.nL).out.length ≤ z.D.nCs := by
    have e : sr2h2qcfkfFold z.D.cap ((List.range z.D.nL).map (z.wP μ1).it) = z.D.Cs := hf2
    rw [hf] at e
    have := congrArg List.length e
    simp only [List.length_append] at this
    show _ ≤ z.D.Cs.length
    omega
  intro j hj
  have : ∀ a b, a ≤ b → (sr2h2qcfwSt z.D.cap (z.wP μ1).it a).out.length ≤
      (sr2h2qcfwSt z.D.cap (z.wP μ1).it b).out.length := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact ih.trans (sr2h2qcfw_out_mono _ _ b)
  exact (this j z.D.nL hj).trans hlen

theorem okW (hok : z.Ok) (μ1 : ℕ → ℤ) (hMS : SegN μ1 z.MSo (z.D.acc.map Prod.snd))
    (hLY : ∀ k (hk : k < z.D.acc.length), ∀ t < 4,
      μ1 (z.LYo + 6 * k + 1 + t) = (z.D.rw (z.D.acc[k]).1 t : ℕ)) : (z.wP μ1).Ok := by
  have hg := hok.good
  have hnE : z.D.nE = z.D.Rs.length := rfl
  have hnL := z.D.nL_le hg
  have hS := hok.spS
  have hbig := hok.hbig
  have hSz : z.Sz = 2 + 7 * z.D.nE + 5 * z.nC := rfl
  have hMSo : z.MSo = z.SC + 2 := rfl
  have hLYo : z.LYo = z.SC + 2 + z.D.nE := rfl
  have hCSo : z.CSo = z.SC + 2 + 7 * z.D.nE := rfl
  have hout := z.wP_out_le μ1
  have hf := sr2h2qcfw_fold_eq z.D.cap (z.wP μ1).it z.D.nL
  have hf2 := z.wP_fold μ1
  have hmmsum := z.D.sum_mm hg
  have hla := sr2h2qcfkz_la_pos z.D.mm z.D.nL (z.D.mm_pos hg)
  have hnCs : z.D.nCs = z.D.Cs.length := rfl
  refine ⟨hok.sw, hok.c100, hg.capPos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hj' : j < z.D.acc.length := hj
    have := hMS.read (i := j) (by simpa using hj')
    show μ1 (z.MSo + j) = ((z.D.mm j : ℕ) : ℤ)
    rw [this]
    simp [Sr2h2qcfkzD.mm, List.getD_eq_getElem _ _ hj', List.getElem?_eq_getElem hj']
  · intro j hj i
    have hj' : j < z.D.acc.length := hj
    show μ1 (z.LYo + 6 * j + 1 + i.val) = ((z.D.lw j i : ℕ) : ℤ)
    rw [hLY j hj' i.val i.isLt]
    simp [Sr2h2qcfkzD.lw, List.getD_eq_getElem _ _ hj', List.getElem?_eq_getElem hj']
  · show z.MSo + z.D.nL ≤ lim.space; omega
  · show z.LYo + 6 * z.D.nL ≤ lim.space; omega
  · show z.CSo + z.nC ≤ lim.space; omega
  · exact hok.spL
  · show z.MSo + z.D.nL ≤ z.LYo ∨ _; left; omega
  · show z.MSo + z.D.nL ≤ z.CSo ∨ _; left; omega
  · show z.MSo + z.D.nL ≤ z.LAYb ∨ z.LAYb + 4 * z.D.nL ≤ z.MSo
    have := hok.dSL; omega
  · show z.LYo + 6 * z.D.nL ≤ z.CSo ∨ _; left; omega
  · show z.LYo + 6 * z.D.nL ≤ z.LAYb ∨ z.LAYb + 4 * z.D.nL ≤ z.LYo
    have := hok.dSL; omega
  · show z.CSo + z.nC ≤ z.LAYb ∨ z.LAYb + 4 * z.D.nL ≤ z.CSo
    have := hok.dSL; omega
  · intro j hj
    have hj2 : j ≤ z.D.nL := hj
    show (sr2h2qcfwSt z.D.cap (z.wP μ1).it j).out.length ≤ z.nC
    have := hout j hj2
    have := hok.hnC
    omega
  · show sr2h2qcfwLa z.D.mm z.D.nL ≤ z.D.nL
    omega
  · have hs : ∑ j ∈ Finset.range (z.wP μ1).nL, (z.wP μ1).mm j = z.D.Ms.sum := hmmsum
    show ((2 * (∑ j ∈ Finset.range (z.wP μ1).nL, (z.wP μ1).mm j) + 2 * z.D.cap + z.nC + z.D.nL +
      z.D.nL + 10 : ℕ) : ℤ) ≤ lim.word
    rw [hs]
    have key : 2 * z.D.Ms.sum + 2 * z.D.cap + z.nC + z.D.nL + z.D.nL + 10 ≤
        z.Sz + 4 * z.D.nL + 3 * z.D.nCs + 12 * z.D.nk0 +
        z.nSub + 2 * z.D.cap + z.D.BR + z.D.τ + z.D.cc + z.lb + z.pb +
        8 * z.D.nE + 8 * z.nC + 2 * z.D.Ms.sum + z.D.Rs.sum + 100 := by omega
    exact le_trans (by exact_mod_cast key) hbig
  · exact z.D.lw_bound hg lim.word (fun i hi t ht => (hok.hRW i hi).2.2 t ht)
  · have e : sr2h2qcfkfFold z.D.cap ((List.range z.D.nL).map (z.wP μ1).it) = z.D.Cs := hf2
    rw [hf] at e
    have := congrArg List.length e
    simp only [List.length_append] at this
    have h3 := hok.hnC
    show (sr2h2qcfwSt z.D.cap (z.wP μ1).it z.D.nL).out.length +
      (if (sr2h2qcfwSt z.D.cap (z.wP μ1).it z.D.nL).cur = 0 then 0 else 1) ≤ z.nC
    have h4 : (if (sr2h2qcfwSt z.D.cap (z.wP μ1).it z.D.nL).cur = 0 then ([] : List ℕ) else
        [(sr2h2qcfwSt z.D.cap (z.wP μ1).it z.D.nL).c]).length =
        (if (sr2h2qcfwSt z.D.cap (z.wP μ1).it z.D.nL).cur = 0 then 0 else 1) := by
      split_ifs <;> simp
    rw [h4] at this
    omega

/-- The key emission's data. -/
def kP (cc : ℕ) (μ : ℕ → ℤ) : Sr2h2qcfkeP lim :=
  ⟨z.CSo, z.D.BR, z.LAYb, z.OB, z.nSub, z.KO, z.D.τ, cc, z.D.Cs, z.D.tg,
    fun t => z.D.lw t 0, fun t => z.D.lw t 1, μ⟩

theorem okK (hok : z.Ok) (cc : ℕ) (hcc : cc ≤ z.D.cc + 1) (μ : ℕ → ℤ) (hCS : SegN μ z.CSo z.D.Cs)
    (hLO : SegN μ z.LAYb z.D.Ly)
    (hOBμ : ∀ i ∈ z.D.Rs, μ (z.OB + z.D.rw i 0 * z.nSub + z.D.rw i 1) = (z.D.tgR i : ℕ)) :
    (z.kP cc μ).Ok := by
  have hg := hok.good
  have hnE : z.D.nE = z.D.Rs.length := rfl
  have hnL := z.D.nL_le hg
  have hS := hok.spS
  have hbig := hok.hbig
  have hSz : z.Sz = 2 + 7 * z.D.nE + 5 * z.nC := rfl
  have hKO : z.KO = z.SC + 2 + 7 * z.D.nE + z.nC := rfl
  have hCSo : z.CSo = z.SC + 2 + 7 * z.D.nE := rfl
  have hcs := z.D.Cs_sum hg
  have hnCh := z.D.nCh_le
  have hnC := hok.hnC
  have hnCs : z.D.nCs = z.D.Cs.length := rfl
  have hnChd : (z.kP cc μ).nCh = z.D.nCh := rfl
  have hlylen : z.D.Ly.length = 4 * z.D.nL := sr2h2qcfkz_ly_len _ _ _ (z.D.mm_pos hg)
  have hmem : ∀ t < z.D.nL, z.D.acc.getD t (0, 0) ∈ z.D.acc := fun t ht => by
    rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem _
  refine ⟨hok.sw, hok.c100, hg.BRpos, hCS, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have ht' : t < z.D.nL := by rw [← hcs]; exact ht
    refine ⟨?_, ?_⟩
    · have := hLO.read (i := 4 * t) (by omega)
      show μ (z.LAYb + 4 * t) = ((z.D.lw t 0 : ℕ) : ℤ)
      rw [this]
      have := sr2h2qcfkz_ly_get z.D.mm z.D.lw z.D.nL (z.D.mm_pos hg) t ht' 0
      simpa [Sr2h2qcfkzD.Ly] using this
    · have := hLO.read (i := 4 * t + 1) (by omega)
      show μ (z.LAYb + 4 * t + 1) = ((z.D.lw t 1 : ℕ) : ℤ)
      rw [show z.LAYb + 4 * t + 1 = z.LAYb + (4 * t + 1) by ring, this]
      have := sr2h2qcfkz_ly_get z.D.mm z.D.lw z.D.nL (z.D.mm_pos hg) t ht' 1
      simpa [Sr2h2qcfkzD.Ly] using this
  · intro t ht
    have ht' : t < z.D.nL := by rw [← hcs]; exact ht
    exact hOBμ _ (z.D.acc_fst hg _ (hmem t ht'))
  · show z.CSo + z.D.Cs.length ≤ lim.space; omega
  · show z.KO + 4 * ((z.D.Cs.length + z.D.BR - 1) / z.D.BR) ≤ lim.space
    have : (z.D.Cs.length + z.D.BR - 1) / z.D.BR = z.D.nCh := rfl
    rw [this]; omega
  · intro t ht
    have ht' : t < z.D.nL := by rw [← hcs]; exact ht
    show z.LAYb + 4 * t + 1 < lim.space
    have := hok.spL; omega
  · intro t ht
    have ht' : t < z.D.nL := by rw [← hcs]; exact ht
    have := (hok.hInp _ (hok.inOB _ (z.D.acc_fst hg _ (hmem t ht')))).1
    exact this
  · show z.KO + 4 * ((z.D.Cs.length + z.D.BR - 1) / z.D.BR) ≤ z.CSo ∨ z.CSo + z.D.Cs.length ≤ z.KO
    right; omega
  · intro t ht
    have ht' : t < z.D.nL := by rw [← hcs]; exact ht
    show z.KO + 4 * ((z.D.Cs.length + z.D.BR - 1) / z.D.BR) ≤ z.LAYb + 4 * t ∨ z.LAYb + 4 * t + 1 < z.KO
    have : (z.D.Cs.length + z.D.BR - 1) / z.D.BR = z.D.nCh := rfl
    rw [this]
    have := hok.dSL; omega
  · intro t ht
    have ht' : t < z.D.nL := by rw [← hcs]; exact ht
    have hi := z.inp_out hok (hok.inOB _ (z.D.acc_fst hg _ (hmem t ht')))
    show z.KO + 4 * ((z.D.Cs.length + z.D.BR - 1) / z.D.BR) ≤ z.OB + z.D.rw (z.D.acc.getD t (0, 0)).1 0 * z.nSub +
      z.D.rw (z.D.acc.getD t (0, 0)).1 1 ∨ _ < z.KO
    have : (z.D.Cs.length + z.D.BR - 1) / z.D.BR = z.D.nCh := rfl
    rw [this]
    have key : ∀ A, (A < z.SC ∨ z.SC + z.Sz ≤ A) → z.KO + 4 * z.D.nCh ≤ A ∨ A < z.KO := by
      intro A hA; omega
    exact key _ hi
  · show ((z.D.Cs.sum + z.D.Cs.length + 5 * ((z.D.Cs.length + z.D.BR - 1) / z.D.BR) + z.D.τ + cc +
      20 : ℕ) : ℤ) ≤ lim.word
    have : (z.D.Cs.length + z.D.BR - 1) / z.D.BR = z.D.nCh := rfl
    rw [this]
    refine le_trans ?_ hbig
    exact_mod_cast (by omega : _ ≤ _)
  · intro t ht
    have ht' : t < z.D.nL := by rw [← hcs]; exact ht
    exact (hok.hOBw _ (z.D.acc_fst hg _ (hmem t ht'))).2
  · intro t ht
    have ht' : t < z.D.nL := by rw [← hcs]; exact ht
    exact (hok.hOBw _ (z.D.acc_fst hg _ (hmem t ht'))).1
  · show ((z.D.BR : ℕ) : ℤ) + 1 ≤ lim.word
    have : ((z.Sz + 4 * z.D.nL + 3 * z.D.nCs + 12 * z.D.nk0 +
    z.nSub + 2 * z.D.cap + z.D.BR + z.D.τ + z.D.cc + z.lb + z.pb +
    8 * z.D.nE + 8 * z.nC + 2 * z.D.Ms.sum + z.D.Rs.sum + 100 : ℕ) : ℤ) ≤ lim.word := hbig
    omega

theorem lo_read {μ : ℕ → ℤ} (hLO : SegN μ z.LAYb z.D.Ly) (hg : z.D.Good) :
    ∀ t < z.D.nL, ∀ i : Fin 4, μ (z.LAYb + 4 * t + i.val) = ((z.D.lw t i : ℕ) : ℤ) := by
  intro t ht i
  have hl : z.D.Ly.length = 4 * z.D.nL := sr2h2qcfkz_ly_len _ _ _ (z.D.mm_pos hg)
  have := hLO.read (i := 4 * t + i.val) (by have := i.isLt; omega)
  rw [show z.LAYb + 4 * t + i.val = z.LAYb + (4 * t + i.val) by ring, this]
  have := sr2h2qcfkz_ly_get z.D.mm z.D.lw z.D.nL (z.D.mm_pos hg) t ht i
  simpa [Sr2h2qcfkzD.Ly] using this

end Sr2h2qcfkzP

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
# Hub planner core, stage F, part K: one block, the Meets (`ModSr2Hub2PlanQCoreFRamKBlk2`)

Prefix `sr2h2qcfkz`. `sr2h2qcfkz_meets`: see `ModSr2Hub2PlanQCoreFRamKBlk` for the body and the data.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcfkz_k6_len (ws : List ℕ) (pb BR nCs : ℕ) :
    (sr2h2qcfkzK6 ws pb BR nCs).length = 6 * (ws.length / 4) := by
  unfold sr2h2qcfkzK6
  rw [List.length_flatMap]
  simp [Nat.mul_comm]

theorem sr2h2qcfkz_words_cr (Cs : List ℕ) (BR : ℕ) (tg : ℕ → ℕ) (τ cc : ℕ) :
    ∀ n i, 4 * i + 2 < (sr2h2qcfkeWords Cs BR tg τ cc n).length →
      (sr2h2qcfkeWords Cs BR tg τ cc n).getD (4 * i + 2) 0 * BR < Cs.length := by
  intro n
  induction n with
  | zero => intro i hi; simp [sr2h2qcfkeWords] at hi
  | succ n ih =>
    intro i hi
    have hl := sr2h2qcfke_words_len Cs BR tg τ cc n
    simp only [sr2h2qcfkeWords]
    by_cases hlt : 4 * i + 2 < (sr2h2qcfkeWords Cs BR tg τ cc n).length
    · rw [List.getD_append _ _ _ _ hlt]; exact ih i hlt
    · simp only [sr2h2qcfkeWords, List.length_append] at hi
      unfold sr2h2qcfkeEmit at hi ⊢
      split_ifs at hi ⊢ with hw
      · simp at hi; omega
      · have hlen : n * BR < Cs.length := by
          by_contra hge
          apply hw
          unfold sr2h2qcfkeWin
          rw [List.drop_of_length_le (by omega)]; simp
        have hk : sr2h2qcfkeKp Cs BR n ≤ n := sr2h2qcfke_kp_le Cs BR n
        simp only [List.length_cons, List.length_nil] at hi
        have hi' : i = sr2h2qcfkeKp Cs BR n := by omega
        rw [List.getD_append_right _ _ _ _ (by omega)]
        have : 4 * i + 2 - (sr2h2qcfkeWords Cs BR tg τ cc n).length = 2 := by omega
        rw [this]
        simpa using hlen

theorem sr2h2qcfkz_prw_len (Cs : List ℕ) (vl : ℕ → ℕ) (lb : ℕ) :
    (sr2h2qcfkzPrw Cs vl lb).length = 3 * Cs.length := by
  unfold sr2h2qcfkzPrw
  rw [List.length_flatMap]
  simp [Nat.mul_comm]

section Run
variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
/-- **One block.** -/
theorem sr2h2qcfkz_meets (z : Sr2h2qcfkzP lim) (hok : z.Ok) {pi pM pW pC pK pP pF : ℕ}
    (hp : P[pi]? = some (sr2h2qcfkzBody pM pW pC pK pP pF))
    (hM : P[pM]? = some sr2h2qcfkmBody) (hW : P[pW]? = some sr2h2qcfwBody)
    (hC : P[pC]? = some sr2h2qcfkdBody) (hK : P[pK]? = some sr2h2qcfkeBody)
    (hP : P[pP]? = some sr2h2qcfkwBody) (hF : P[pF]? = some sr2h2qcfkxBody)
    (hd : d + 1 ≤ lim.depth) :
    Meets lim P pi d [(z.RI : ℤ), z.D.nE, z.MS0, z.RW, z.D.cap, z.D.BR, z.OB, z.nSub, z.D.τ, z.D.cc,
      z.LAYb, z.PRWb, z.lb, z.pb, z.KEYSb, z.nC, z.SC] z.μ0 (sr2h2qcfkzT z.D.nE z.D.nCs)
      fun r μ' => r = ((2 * z.D.nk0 : ℕ) : ℤ) ∧ μ' z.SC = (z.D.nCs : ℤ) ∧
        μ' (z.SC + 1) = (z.D.nL : ℤ) ∧ SegN μ' z.LAYb z.D.Ly ∧ SegN μ' z.PRWb (z.D.Prw z.lb) ∧
        SegN μ' z.KEYSb (z.D.K6 z.pb) ∧
        ∀ a, (a < z.SC ∨ z.SC + z.Sz ≤ a) → (a < z.LAYb ∨ z.LAYb + 4 * z.D.nL ≤ a) →
          (a < z.PRWb ∨ z.PRWb + 3 * z.D.nCs ≤ a) → (a < z.KEYSb ∨ z.KEYSb + 12 * z.D.nk0 ≤ a) →
          μ' a = z.μ0 a := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfkzBody
  have hg := hok.good
  have hnE : z.D.nE = z.D.Rs.length := rfl
  have hnL := z.D.nL_le hg
  have hSz : z.Sz = 2 + 7 * z.D.nE + 5 * z.nC := rfl
  have hMSo : z.MSo = z.SC + 2 := rfl
  have hLYo : z.LYo = z.SC + 2 + z.D.nE := rfl
  have hCSo : z.CSo = z.SC + 2 + 7 * z.D.nE := rfl
  have hKO : z.KO = z.SC + 2 + 7 * z.D.nE + z.nC := rfl
  have hbig := hok.hbig
  have hnC := hok.hnC
  have hnCh := z.D.nCh_le
  have hS := hok.spS
  have hsw := hok.sw
  have hspL := hok.spL
  have hspP := hok.spP
  have hspK := hok.spK
  have hspRI := hok.spRI
  have hspMS := hok.spMS
  rw [show frame [(z.RI : ℤ), z.D.nE, z.MS0, z.RW, z.D.cap, z.D.BR, z.OB, z.nSub, z.D.τ, z.D.cc,
      z.LAYb, z.PRWb, z.lb, z.pb, z.KEYSb, z.nC, z.SC] = frame [(z.RI : ℤ), z.D.nE, z.MS0, z.RW,
      z.D.cap, z.D.BR, z.OB, z.nSub, z.D.τ, z.D.cc, z.LAYb, z.PRWb, z.lb, z.pb, z.KEYSb, z.nC, z.SC,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] from (frame_append_zeros _ 13).symm]
  light_set ((z.MSo : ℕ) : ℤ) using sr2h2qcfkzT
  light_set ((z.LYo : ℕ) : ℤ) using sr2h2qcfkzT
  light_set ((z.CSo : ℕ) : ℤ) using sr2h2qcfkzT
  light_set ((z.KO : ℕ) : ℤ) using sr2h2qcfkzT
  -- merge
  have hq := z.okM hok
  have hqa := z.D.acc_eq (lim := lim) hg z.RI z.MS0 z.RW z.MSo z.LYo z.μ0
  light_call (sr2h2qcfkm_meets (d := d + 1) (z.D.mP (lim := lim) z.RI z.MS0 z.RW z.MSo z.LYo z.μ0)
    hq hM) using sr2h2qcfkzT, Sr2h2qcfkmP.ne, Sr2h2qcfkzD.mP, Sr2h2qcfkzD.nE
    with r μ1 ⟨hr1, hMS1, hLY1, hf1⟩
  rw [hqa] at hr1 hMS1 hLY1
  subst hr1
  -- walk
  have hwk := z.okW hok μ1 hMS1 hLY1
  have houtF : (sr2h2qcfwSt z.D.cap (z.wP μ1).it z.D.nL).out.length ≤ z.D.nCs :=
    z.wP_out_le μ1 _ le_rfl
  have hnLdef : z.D.nL = z.D.acc.length := rfl
  have w1 : (z.wP μ1).MS = z.MSo := rfl
  have w2 : (z.wP μ1).LY = z.LYo := rfl
  have w3 : (z.wP μ1).nL = z.D.nL := rfl
  have w4 : (z.wP μ1).cap = z.D.cap := rfl
  have w5 : (z.wP μ1).CS = z.CSo := rfl
  have w6 : (z.wP μ1).LO = z.LAYb := rfl
  have w7 : (z.wP μ1).HD = z.SC := rfl
  have e1 : z.SC + 2 ≤ lim.space := by omega
  have e2 : z.SC + 2 ≤ z.CSo := by omega
  have e3 : z.SC + 2 ≤ z.LAYb ∨ z.LAYb + 4 * z.D.nL ≤ z.SC := by have := hok.dSL; omega
  light_call (sr2h2qcfw_meets (d := d + 1) (z.wP μ1) hwk hW e1 (Or.inl e2) e3)
    using sr2h2qcfkzT, sr2h2qcfwT, Sr2h2qcfkmP.ne, Sr2h2qcfkzD.mP, w1, w2, w3, w4, w5, w6, w7
    with r μ2 ⟨hr2, hCS2, hLO2, hHD2, hHD12, hf2⟩
  subst hr2
  have hCS2' : SegN μ2 z.CSo z.D.Cs := by
    have := hCS2; rwa [z.wP_fold μ1] at this
  have hLO2' : SegN μ2 z.LAYb z.D.Ly := hLO2
  have hnCs2 : μ2 z.SC = (z.D.nCs : ℤ) := by
    have := hHD2; rw [z.wP_fold μ1] at this; exact this
  have hnL2 : μ2 (z.SC + 1) = (z.D.nL : ℤ) := by
    have := hHD12
    rw [show sr2h2qcfwLa (z.wP μ1).mm (z.wP μ1).nL = z.D.nL from
      sr2h2qcfkz_la_pos z.D.mm z.D.nL (z.D.mm_pos hg)] at this
    exact this
  have hμ20 : ∀ a, (a < z.SC ∨ z.SC + z.Sz ≤ a) → (a < z.LAYb ∨ z.LAYb + 4 * z.D.nL ≤ a) →
      μ2 a = z.μ0 a := by
    intro a h2 h3
    have e1 := hf2 a (by show a < z.CSo ∨ z.CSo + z.nC ≤ a; omega)
      (by show a < z.LAYb ∨ z.LAYb + 4 * z.D.nL ≤ a; omega) (by show a ≠ z.SC; omega)
      (by show a ≠ z.SC + 1; omega)
    have e2 := hf1 a (by simp only [Sr2h2qcfkmP.InA, Sr2h2qcfkmP.ne, Sr2h2qcfkzD.mP]; omega)
      (by simp only [Sr2h2qcfkmP.InB, Sr2h2qcfkmP.ne, Sr2h2qcfkzD.mP]; omega)
    rw [e1]; exact e2
  have hinp2 : ∀ a, z.Inp a → μ2 a = z.μ0 a := by
    intro a ha
    obtain ⟨h1, h2, h3, h4, h5⟩ := hok.hInp a ha
    exact hμ20 a h2 h3
  have hnCsdef : z.D.nCs = z.D.Cs.length := rfl
  have hHD3 : μ2 (((z.SC : ℕ) : ℤ).toNat) = (z.D.nCs : ℤ) := by
    rw [Int.toNat_natCast]; exact hnCs2
  have hbig' : ((z.Sz + 4 * z.D.nL + 3 * z.D.nCs +
    12 * z.D.nk0 + z.nSub + 2 * z.D.cap + z.D.BR + z.D.τ + z.D.cc +
    z.lb + z.pb + 8 * z.D.nE + 8 * z.nC + 2 * z.D.Ms.sum + z.D.Rs.sum + 100 : ℕ) : ℤ) ≤ lim.word :=
    hbig
  light_set (z.D.nCs : ℤ) using sr2h2qcfkzT, sr2h2qcfwT, Sr2h2qcfkmP.ne, Sr2h2qcfkzD.mP, w1, w2, w3, w4, w5, w6, w7, hHD3
  -- the chunk count
  light_call (sr2h2qcfkd_meets (d := d + 1) (nCs := z.D.nCs) (BR := z.D.BR) hg.BRpos (μ0 := μ2) hC
    hok.sw hok.c100 (by omega)) using sr2h2qcfkzT, sr2h2qcfwT, Sr2h2qcfkmP.ne, Sr2h2qcfkzD.mP, w1, w2, w3, w4, w5, w6, w7 with r μ3 ⟨hr3, hμ3⟩
  subst hμ3
  have hr3' : r = (z.D.nCh : ℤ) := hr3
  subst hr3'
  -- key emission, first half
  have hOB2 : ∀ i ∈ z.D.Rs, μ3 (z.OB + z.D.rw i 0 * z.nSub + z.D.rw i 1) = (z.D.tgR i : ℕ) :=
    fun i hi => by rw [hinp2 _ (hok.inOB i hi)]; exact hok.mOB i hi
  have hkK := sr2h2qcfke_meets (d := d + 1) (z.kP z.D.cc μ3)
    (z.okK hok z.D.cc (Nat.le_succ _) μ3 hCS2' hLO2' hOB2) hK
  have k1 : (z.kP z.D.cc μ3).CSA = z.CSo := rfl
  have k2 : (z.kP z.D.cc μ3).BR = z.D.BR := rfl
  have k3 : (z.kP z.D.cc μ3).LO = z.LAYb := rfl
  have k4 : (z.kP z.D.cc μ3).OB = z.OB := rfl
  have k5 : (z.kP z.D.cc μ3).nSub = z.nSub := rfl
  have k6 : (z.kP z.D.cc μ3).KO = z.KO := rfl
  have k7 : (z.kP z.D.cc μ3).τ = z.D.τ := rfl
  have k8 : (z.kP z.D.cc μ3).cc = z.D.cc := rfl
  have k9 : (z.kP z.D.cc μ3).nCh = z.D.nCh := rfl
  have k10 : (z.kP z.D.cc μ3).Cs.length = z.D.nCs := rfl
  light_call hkK using sr2h2qcfkzT, sr2h2qcfwT, Sr2h2qcfkmP.ne, Sr2h2qcfkzD.mP, w1, w2, w3, w4, w5, w6, w7,
    k1, k2, k3, k4, k5, k6, k7, k8, k9, k10 with r μ4 ⟨hr4, hW4, hf4⟩
  have hnk0 : z.D.nk0 = sr2h2qcfkeKp z.D.Cs z.D.BR z.D.nCh := rfl
  have hr4' : r = (z.D.nk0 : ℤ) := hr4
  subst hr4'
  have hkpl : z.D.nk0 ≤ z.D.nCh := sr2h2qcfke_kp_le _ _ _
  have hW0len : z.D.W0.length = 4 * z.D.nk0 := sr2h2qcfke_words_len _ _ _ _ _ _
  have hW1len : z.D.W1.length = 4 * z.D.nk0 := sr2h2qcfke_words_len _ _ _ _ _ _
  have hSc : z.D.Cs.sum = z.D.nL := z.D.Cs_sum hg
  have hspL := hok.spL
  have hspP := hok.spP
  have hspK := hok.spK
  have hdSL := hok.dSL
  have hdSP := hok.dSP
  have hdSK := hok.dSK
  have hdLP := hok.dLP
  have hdLK := hok.dLK
  have hdPK := hok.dPK
  have hCS4 : SegN μ4 z.CSo z.D.Cs := sr2h2qcfw_segN_congr hCS2'
    (fun i hi => hf4 _ (Or.inl (by show z.CSo + i < z.KO; omega)))
  have hLO4 : SegN μ4 z.LAYb z.D.Ly := sr2h2qcfw_segN_congr hLO2' (fun i hi => by
    have hl : z.D.Ly.length = 4 * z.D.nL := sr2h2qcfkz_ly_len _ _ _ (z.D.mm_pos hg)
    exact hf4 _ (by show z.LAYb + i < z.KO ∨ _; omega))
  have hvlw : ∀ t < z.D.Cs.sum, ((z.D.vl t : ℕ) : ℤ) ≤ lim.word := fun t ht => by
    have := z.D.lw_bound hg lim.word (fun i hi t ht => (hok.hRW i hi).2.2 t ht) t (by omega) 0
    show ((z.D.lw t 0 : ℕ) : ℤ) ≤ lim.word
    omega
  have hkP := sr2h2qcfkw_meets (d := d + 1) (CS := z.CSo) (nCs := z.D.nCs) (LO := z.LAYb)
    (PRW := z.PRWb) (lb := z.lb) z.D.Cs rfl z.D.vl (μ0 := μ4) hP hok.sw hok.c100 hCS4
    (fun t ht => by
      have := z.lo_read hLO4 hg t (by omega) 0
      exact this)
    hvlw (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  light_call hkP using sr2h2qcfkzT, sr2h2qcfwT, Sr2h2qcfkmP.ne, Sr2h2qcfkzD.mP, w1, w2, w3, w4, w5, w6, w7, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10 with r μ5 ⟨hr5, hP5, hf5⟩
  have hW4' : SegN μ4 z.KO z.D.W0 := hW4
  have hKO5 : SegN μ5 z.KO z.D.W0 := sr2h2qcfw_segN_congr hW4' (fun i hi => hf5 _ (by
    show z.KO + i < z.PRWb ∨ _; omega))
  have hkwbG : ∀ cc', cc' ≤ z.D.cc + 1 → ∀ i < z.D.nk0, ∀ t < 4,
      ((sr2h2qcfkeWords z.D.Cs z.D.BR z.D.tg z.D.τ cc' z.D.nCh).getD (4 * i + t) 0 : ℤ) ≤ lim.word := by
    intro cc' hcc' i hi t ht
    have hlen := sr2h2qcfke_words_len z.D.Cs z.D.BR z.D.tg z.D.τ cc' z.D.nCh
    have hidx : 4 * i + t < (sr2h2qcfkeWords z.D.Cs z.D.BR z.D.tg z.D.τ cc' z.D.nCh).length := by
      have : sr2h2qcfkeKp z.D.Cs z.D.BR z.D.nCh = z.D.nk0 := rfl
      omega
    have hmem : (sr2h2qcfkeWords z.D.Cs z.D.BR z.D.tg z.D.τ cc' z.D.nCh).getD (4 * i + t) 0 ∈
        sr2h2qcfkeWords z.D.Cs z.D.BR z.D.tg z.D.τ cc' z.D.nCh := by
      rw [List.getD_eq_getElem _ _ hidx]; exact List.getElem_mem _
    rcases sr2h2qcfkz_words_mem z.D.Cs z.D.BR z.D.tg z.D.τ cc' z.D.nCh _ hmem with
      h | h | ⟨cr, hcr, h, -⟩ | ⟨t', ht', h⟩
    · rw [h]; omega
    · rw [h]; omega
    · rw [h]; omega
    · rw [h]
      have ht'' : t' < z.D.nL := by omega
      have hm : z.D.acc.getD t' (0, 0) ∈ z.D.acc := by
        rw [List.getD_eq_getElem _ _ ht'']; exact List.getElem_mem _
      exact (hok.hOBw _ (z.D.acc_fst hg _ hm)).2
  have hkwb : ∀ i < z.D.nk0, ∀ t < 4, ((z.D.W0.getD (4 * i + t) 0 : ℕ) : ℤ) ≤ lim.word :=
    hkwbG z.D.cc le_self_add
  have hfin := sr2h2qcfkx_meets (d := d + 1) (KO := z.KO) (nk := z.D.nk0) (KEYS := z.KEYSb)
    (pb := z.pb) (BR := z.D.BR) (nCs := z.D.nCs) (fun i t => z.D.W0.getD (4 * i + t) 0)
    (μ0 := μ5) hF hok.sw hok.c100
    (fun i hi t ht => by
      have := hKO5.read (i := 4 * i + t) (by omega)
      rw [show z.KO + 4 * i + t = z.KO + (4 * i + t) by ring]
      exact this)
    hkwb
    (fun i hi => by
      have := sr2h2qcfkz_words_cr z.D.Cs z.D.BR z.D.tg z.D.τ z.D.cc z.D.nCh i
        (by show 4 * i + 2 < z.D.W0.length; omega)
      have h2 : z.D.W0.getD (4 * i + 2) 0 * z.D.BR < z.D.Cs.length := this
      show z.D.W0.getD (4 * i + 2) 0 * z.D.BR ≤ z.D.nCs
      omega)
    (by omega) (by omega) (by omega) (by omega)
  light_call hfin using sr2h2qcfkzT, sr2h2qcfwT, Sr2h2qcfkmP.ne, Sr2h2qcfkzD.mP, w1, w2, w3, w4, w5, w6, w7, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10 with r μ6 ⟨hr6, hK6, hf6⟩
  have hcc1 : ((z.D.cc : ℕ) : ℤ) + 1 ≤ lim.word := by omega
  light_set ((z.D.cc + 1 : ℕ) : ℤ) using sr2h2qcfkzT, sr2h2qcfwT, Sr2h2qcfkmP.ne, Sr2h2qcfkzD.mP, w1, w2, w3, w4, w5, w6, w7, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10
  have hμ63 : ∀ a, (a < z.KO ∨ z.KO + 4 * z.D.nCh ≤ a) → (a < z.PRWb ∨ z.PRWb + 3 * z.D.nCs ≤ a) →
      (a < z.KEYSb ∨ z.KEYSb + 6 * z.D.nk0 ≤ a) → μ6 a = μ3 a := fun a h1 h2 h3 => by
    rw [hf6 a h3, hf5 a h2]; exact hf4 a h1
  have hCS6 : SegN μ6 z.CSo z.D.Cs := sr2h2qcfw_segN_congr hCS2' (fun i hi =>
    hμ63 _ (Or.inl (by show z.CSo + i < z.KO; omega)) (by omega) (by omega))
  have hLO6 : SegN μ6 z.LAYb z.D.Ly := sr2h2qcfw_segN_congr hLO2' (fun i hi => by
    have hl : z.D.Ly.length = 4 * z.D.nL := sr2h2qcfkz_ly_len _ _ _ (z.D.mm_pos hg)
    exact hμ63 _ (by show z.LAYb + i < z.KO ∨ _; omega) (by omega) (by omega))
  have hOB6 : ∀ i ∈ z.D.Rs, μ6 (z.OB + z.D.rw i 0 * z.nSub + z.D.rw i 1) = (z.D.tgR i : ℕ) :=
    fun i hi => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hok.hInp _ (hok.inOB i hi)
      rw [hμ63 _ (by show _ < z.KO ∨ _; omega) (by omega) (by omega),
        hinp2 _ (hok.inOB i hi)]
      exact hok.mOB i hi
  have hkK2 := sr2h2qcfke_meets (d := d + 1) (z.kP (z.D.cc + 1) μ6)
    (z.okK hok (z.D.cc + 1) le_rfl μ6 hCS6 hLO6 hOB6) hK
  have j1 : (z.kP (z.D.cc + 1) μ6).CSA = z.CSo := rfl
  have j2 : (z.kP (z.D.cc + 1) μ6).BR = z.D.BR := rfl
  have j3 : (z.kP (z.D.cc + 1) μ6).LO = z.LAYb := rfl
  have j4 : (z.kP (z.D.cc + 1) μ6).OB = z.OB := rfl
  have j5 : (z.kP (z.D.cc + 1) μ6).nSub = z.nSub := rfl
  have j6 : (z.kP (z.D.cc + 1) μ6).KO = z.KO := rfl
  have j7 : (z.kP (z.D.cc + 1) μ6).τ = z.D.τ := rfl
  have j8 : (z.kP (z.D.cc + 1) μ6).cc = z.D.cc + 1 := rfl
  have j9 : (z.kP (z.D.cc + 1) μ6).nCh = z.D.nCh := rfl
  have j10 : (z.kP (z.D.cc + 1) μ6).Cs.length = z.D.nCs := rfl
  light_call hkK2 using sr2h2qcfkzT, sr2h2qcfwT, Sr2h2qcfkmP.ne, Sr2h2qcfkzD.mP, w1, w2, w3, w4, w5, w6, w7, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, j1, j2, j3, j4, j5, j6, j7, j8, j9, j10
    with r μ7 ⟨hr7, hW7, hf7⟩
  have hr7' : r = (z.D.nk0 : ℤ) := hr7
  subst hr7'
  have hW7' : SegN μ7 z.KO z.D.W1 := hW7
  have hfin2 := sr2h2qcfkx_meets (d := d + 1) (KO := z.KO) (nk := z.D.nk0)
    (KEYS := z.KEYSb + 6 * z.D.nk0) (pb := z.pb) (BR := z.D.BR) (nCs := z.D.nCs)
    (fun i t => z.D.W1.getD (4 * i + t) 0) (μ0 := μ7) hF hok.sw hok.c100
    (fun i hi t ht => by
      have := hW7'.read (i := 4 * i + t) (by omega)
      rw [show z.KO + 4 * i + t = z.KO + (4 * i + t) by ring]
      exact this)
    (hkwbG (z.D.cc + 1) le_rfl)
    (fun i hi => by
      have := sr2h2qcfkz_words_cr z.D.Cs z.D.BR z.D.tg z.D.τ (z.D.cc + 1) z.D.nCh i
        (by show 4 * i + 2 < z.D.W1.length; omega)
      have h2 : z.D.W1.getD (4 * i + 2) 0 * z.D.BR < z.D.Cs.length := this
      show z.D.W1.getD (4 * i + 2) 0 * z.D.BR ≤ z.D.nCs
      omega)
    (by omega) (by omega) (by omega) (by omega)
  light_call hfin2 using sr2h2qcfkzT, sr2h2qcfwT, Sr2h2qcfkmP.ne, Sr2h2qcfkzD.mP, w1, w2, w3, w4, w5, w6, w7, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, j1, j2, j3, j4, j5, j6, j7, j8, j9, j10 with r μ8 ⟨hr8, hK8, hf8⟩
  light_set ((2 * z.D.nk0 : ℕ) : ℤ) using sr2h2qcfkzT, sr2h2qcfwT, Sr2h2qcfkmP.ne, Sr2h2qcfkzD.mP, w1, w2, w3, w4, w5, w6, w7, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, j1, j2, j3, j4, j5, j6, j7, j8, j9, j10
  have hX : ∀ a, (a < z.KO ∨ z.KO + 4 * z.D.nCh ≤ a) → (a < z.PRWb ∨ z.PRWb + 3 * z.D.nCs ≤ a) →
      (a < z.KEYSb ∨ z.KEYSb + 12 * z.D.nk0 ≤ a) → μ8 a = μ3 a := fun a h1 h2 h3 => by
    have g8 : ∀ a, (a < z.KEYSb + 6 * z.D.nk0 ∨ z.KEYSb + 6 * z.D.nk0 + 6 * z.D.nk0 ≤ a) →
      μ8 a = μ7 a := hf8
    have g7 : ∀ a, (a < z.KO ∨ z.KO + 4 * z.D.nCh ≤ a) → μ7 a = μ6 a := hf7
    have g6 : ∀ a, (a < z.KEYSb ∨ z.KEYSb + 6 * z.D.nk0 ≤ a) → μ6 a = μ5 a := hf6
    have g5 : ∀ a, (a < z.PRWb ∨ z.PRWb + 3 * z.D.nCs ≤ a) → μ5 a = μ4 a := hf5
    have g4 : ∀ a, (a < z.KO ∨ z.KO + 4 * z.D.nCh ≤ a) → μ4 a = μ3 a := hf4
    rw [g8 a (by omega), g7 a h1, g6 a (by omega), g5 a h2]; exact g4 a h1
  have hP5' : SegN μ5 z.PRWb (z.D.Prw z.lb) := sr2h2qcfkz_prw_seg z.D.Cs z.D.vl hP5
  have hK6' : SegN μ6 z.KEYSb (sr2h2qcfkzK6 z.D.W0 z.pb z.D.BR z.D.nCs) :=
    sr2h2qcfkz_k6_seg z.D.W0 (by rw [hW0len]; exact Dvd.intro _ rfl) (by
      intro i hi
      exact hK6 i (by omega))
  have hK8' : SegN μ8 (z.KEYSb + 6 * z.D.nk0) (sr2h2qcfkzK6 z.D.W1 z.pb z.D.BR z.D.nCs) :=
    sr2h2qcfkz_k6_seg z.D.W1 (by rw [hW1len]; exact Dvd.intro _ rfl) (by
      intro i hi
      exact hK8 i (by omega))
  have hl6 : (sr2h2qcfkzK6 z.D.W0 z.pb z.D.BR z.D.nCs).length = 6 * z.D.nk0 := by
    rw [sr2h2qcfkz_k6_len, hW0len]; omega
  refine ⟨by simp [frame, setLocal], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show μ8 z.SC = (z.D.nCs : ℤ)
    rw [hX z.SC (Or.inl (by show z.SC < z.KO; omega)) (by omega) (by omega)]; exact hnCs2
  · show μ8 (z.SC + 1) = (z.D.nL : ℤ)
    rw [hX (z.SC + 1) (Or.inl (by show z.SC + 1 < z.KO; omega)) (by omega) (by omega)]; exact hnL2
  · show SegN μ8 z.LAYb z.D.Ly
    refine sr2h2qcfw_segN_congr hLO2' (fun i hi => ?_)
    have hl : z.D.Ly.length = 4 * z.D.nL := sr2h2qcfkz_ly_len _ _ _ (z.D.mm_pos hg)
    exact hX _ (by show z.LAYb + i < z.KO ∨ _; omega) (by omega) (by omega)
  · show SegN μ8 z.PRWb (z.D.Prw z.lb)
    refine sr2h2qcfw_segN_congr hP5' (fun i hi => ?_)
    have hl : (z.D.Prw z.lb).length = 3 * z.D.nCs := sr2h2qcfkz_prw_len _ _ _
    have g8 : ∀ a, (a < z.KEYSb + 6 * z.D.nk0 ∨ z.KEYSb + 6 * z.D.nk0 + 6 * z.D.nk0 ≤ a) →
      μ8 a = μ7 a := hf8
    have g7 : ∀ a, (a < z.KO ∨ z.KO + 4 * z.D.nCh ≤ a) → μ7 a = μ6 a := hf7
    have g6 : ∀ a, (a < z.KEYSb ∨ z.KEYSb + 6 * z.D.nk0 ≤ a) → μ6 a = μ5 a := hf6
    rw [g8 _ (by omega), g7 _ (by omega), g6 _ (by omega)]
  · show SegN μ8 z.KEYSb (z.D.K6 z.pb)
    unfold Sr2h2qcfkzD.K6
    refine sr2h2qcfkz_segN_append ?_ ?_
    · refine sr2h2qcfw_segN_congr hK6' (fun i hi => ?_)
      have hl := hl6
      have g8 : ∀ a, (a < z.KEYSb + 6 * z.D.nk0 ∨ z.KEYSb + 6 * z.D.nk0 + 6 * z.D.nk0 ≤ a) →
        μ8 a = μ7 a := hf8
      have g7 : ∀ a, (a < z.KO ∨ z.KO + 4 * z.D.nCh ≤ a) → μ7 a = μ6 a := hf7
      rw [g8 _ (by omega), g7 _ (by omega)]
    · rw [hl6]; exact hK8'
  · intro a h1 h2 h3 h4
    show μ8 a = z.μ0 a
    rw [hX a (by omega) h3 h4]
    exact hμ20 a h1 h2

end Run

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage F, part K: the c loop, definitions (`ModSr2Hub2PlanQCoreFRamKTc1`)

Prefix `sr2h2qcfktc`. Procedure `sr2h2qcfktcBody pZ` runs the blocks `c < nCh` of one `tau`.
Args `[0 RI, 1 MS0, 2 ST, 3 nCh, 4 RW, 5 cap, 6 BR, 7 OB, 8 nSub, 9 tau, 10 LAY, 11 PRW, 12 KEYS, 13 nC,
14 SC, 15 lb, 16 pb, 17 kc, 18 CTR]`; locals `19 c, 20 pre, 21 nE, 22 cc, 23 r, 24 tmp`.
`ST[c]` = start of chunk `c` in `RI/MS0` (bucket sort output). `LAY + 4 lb`, `PRW + 3 pb`, `KEYS + 6 kc` are the
output cursors. The final cursors are stored at `CTR, CTR+1, CTR+2`. Returns 0.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- One round of the c loop. -/
def sr2h2qcfktcRound (pZ : ℕ) : Stmt :=
  .set 20 (M (v 2 +' v 19)) ;;
  .set 21 (M (v 2 +' v 19 +' k 1) -' v 20) ;;
  .set 22 (v 19 +' v 19) ;;
  .call pZ [v 0 +' v 20, v 21, v 1 +' v 20, v 4, v 5, v 6, v 7, v 8, v 9, v 22,
    v 10 +' k 4 *' v 15, v 11 +' k 3 *' v 16, v 15, v 16, v 12 +' k 6 *' v 17, v 13, v 14] 23 ;;
  .set 24 (M (v 14 +' k 1)) ;;
  .set 15 (v 15 +' v 24) ;;
  .set 24 (M (v 14)) ;;
  .set 16 (v 16 +' v 24) ;;
  .set 17 (v 17 +' v 23)

/-- The c loop. -/
def sr2h2qcfktcBody (pZ : ℕ) : Stmt :=
  Stmt.for 19 (v 3) (sr2h2qcfktcRound pZ) ;;
  .store (v 18) (v 15) ;;
  .store (v 18 +' k 1) (v 16) ;;
  .store (v 18 +' k 2) (v 17) ;;
  .set 0 (k 0)

/-- Data of the c loop. -/
structure Sr2h2qcfktcP (lim : Limits) where
  nCh : ℕ
  τ : ℕ
  RI : ℕ
  MS0 : ℕ
  ST : ℕ
  RW : ℕ
  cap : ℕ
  BR : ℕ
  OB : ℕ
  nSub : ℕ
  LAY : ℕ
  PRW : ℕ
  KEYS : ℕ
  nC : ℕ
  SC : ℕ
  CTR : ℕ
  lb0 : ℕ
  pb0 : ℕ
  kc0 : ℕ
  SzM : ℕ
  Ds : ℕ → Sr2h2qcfkzD
  pre : ℕ → ℕ
  Inp : ℕ → ℕ → Prop
  μ0 : ℕ → ℤ

namespace Sr2h2qcfktcP
variable {lim : Limits} (q : Sr2h2qcfktcP lim)

def lbc (c : ℕ) : ℕ := q.lb0 + ∑ c' ∈ Finset.range c, (q.Ds c').nL
def pbc (c : ℕ) : ℕ := q.pb0 + ∑ c' ∈ Finset.range c, (q.Ds c').nCs
def kcc (c : ℕ) : ℕ := q.kc0 + ∑ c' ∈ Finset.range c, 2 * (q.Ds c').nk0

/-- The block `c`, in the memory `μ`. -/
def zOf (c : ℕ) (μ : ℕ → ℤ) : Sr2h2qcfkzP lim :=
  ⟨q.Ds c, q.RI + q.pre c, q.MS0 + q.pre c, q.RW, q.OB, q.nSub, q.LAY + 4 * q.lbc c,
    q.PRW + 3 * q.pbc c, q.lbc c, q.pbc c, q.KEYS + 6 * q.kcc c, q.nC, q.SC, q.Inp c, μ⟩

/-- The layer words of the first `c` blocks. -/
def layAll (c : ℕ) : List ℕ := (List.range c).flatMap fun c' => (q.Ds c').Ly
def prwAll (c : ℕ) : List ℕ := (List.range c).flatMap fun c' => (q.Ds c').Prw (q.lbc c')
def keyAll (c : ℕ) : List ℕ := (List.range c).flatMap fun c' => (q.Ds c').K6 (q.pbc c')

/-- Everything that the loop may write. -/
def W (a : ℕ) : Prop :=
  (q.SC ≤ a ∧ a < q.SC + q.SzM) ∨ (q.LAY + 4 * q.lb0 ≤ a ∧ a < q.LAY + 4 * q.lbc q.nCh) ∨
  (q.PRW + 3 * q.pb0 ≤ a ∧ a < q.PRW + 3 * q.pbc q.nCh) ∨
  (q.KEYS + 6 * q.kc0 ≤ a ∧ a < q.KEYS + 6 * q.kcc q.nCh) ∨ (q.CTR ≤ a ∧ a < q.CTR + 3)

structure Ok : Prop where
  sw : (lim.space : ℤ) ≤ lim.word
  c100 : (100 : ℤ) ≤ lim.word
  hbig : ((q.nCh + q.τ + q.cap + q.BR + q.nSub + q.nC + q.SzM +
    4 * q.lbc q.nCh + 3 * q.pbc q.nCh + 6 * q.kcc q.nCh + q.pre q.nCh +
    2 * q.nCh + 100 : ℕ) : ℤ) ≤ lim.word
  spSC : q.SC + q.SzM ≤ lim.space
  spLAY : q.LAY + 4 * q.lbc q.nCh ≤ lim.space
  spPRW : q.PRW + 3 * q.pbc q.nCh ≤ lim.space
  spKEYS : q.KEYS + 6 * q.kcc q.nCh ≤ lim.space
  spRIe : q.RI + q.pre q.nCh ≤ lim.space
  spMSe : q.MS0 + q.pre q.nCh ≤ lim.space
  spRW : q.RW ≤ lim.space
  spOB : q.OB ≤ lim.space
  spST : q.ST + q.nCh + 1 ≤ lim.space
  spCTR : q.CTR + 3 ≤ lim.space
  hST : ∀ c ≤ q.nCh, q.μ0 (q.ST + c) = (q.pre c : ℕ)
  hpre : ∀ c < q.nCh, q.pre c + (q.Ds c).nE = q.pre (c + 1)
  hDs : ∀ c < q.nCh, (q.Ds c).τ = q.τ ∧ (q.Ds c).cc = 2 * c ∧ (q.Ds c).cap = q.cap ∧ (q.Ds c).BR = q.BR
  hzOk : ∀ c < q.nCh, ∀ μ, (∀ a, q.Inp c a → μ a = q.μ0 a) → (q.zOf c μ).Ok
  hInpW : ∀ c < q.nCh, ∀ a, q.Inp c a → ¬ q.W a
  hSTW : ∀ c ≤ q.nCh, ¬ q.W (q.ST + c)
  hSz : ∀ c < q.nCh, 2 + 7 * (q.Ds c).nE + 5 * q.nC ≤ q.SzM
  dSL : q.SC + q.SzM ≤ q.LAY + 4 * q.lb0 ∨ q.LAY + 4 * q.lbc q.nCh ≤ q.SC
  dSP : q.SC + q.SzM ≤ q.PRW + 3 * q.pb0 ∨ q.PRW + 3 * q.pbc q.nCh ≤ q.SC
  dSK : q.SC + q.SzM ≤ q.KEYS + 6 * q.kc0 ∨ q.KEYS + 6 * q.kcc q.nCh ≤ q.SC
  dLP : q.LAY + 4 * q.lbc q.nCh ≤ q.PRW + 3 * q.pb0 ∨ q.PRW + 3 * q.pbc q.nCh ≤ q.LAY + 4 * q.lb0
  dLK : q.LAY + 4 * q.lbc q.nCh ≤ q.KEYS + 6 * q.kc0 ∨ q.KEYS + 6 * q.kcc q.nCh ≤ q.LAY + 4 * q.lb0
  dPK : q.PRW + 3 * q.pbc q.nCh ≤ q.KEYS + 6 * q.kc0 ∨ q.KEYS + 6 * q.kcc q.nCh ≤ q.PRW + 3 * q.pb0
  dCS : q.CTR + 3 ≤ q.SC ∨ q.SC + q.SzM ≤ q.CTR
  dCL : q.CTR + 3 ≤ q.LAY + 4 * q.lb0 ∨ q.LAY + 4 * q.lbc q.nCh ≤ q.CTR
  dCP : q.CTR + 3 ≤ q.PRW + 3 * q.pb0 ∨ q.PRW + 3 * q.pbc q.nCh ≤ q.CTR
  dCK : q.CTR + 3 ≤ q.KEYS + 6 * q.kc0 ∨ q.KEYS + 6 * q.kcc q.nCh ≤ q.CTR

/-- The time of the c loop. -/
def T : ℕ := ∑ c ∈ Finset.range q.nCh, (sr2h2qcfkzT (q.Ds c).nE (q.Ds c).nCs + 220) + 120

end Sr2h2qcfktcP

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
# Hub planner core, stage F, part K: the c loop, helper lemmas (`ModSr2Hub2PlanQCoreFRamKTc2`)
-/

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2h2qcfktcP
variable {lim : Limits} (q : Sr2h2qcfktcP lim)

theorem lbc_succ (c : ℕ) : q.lbc (c + 1) = q.lbc c + (q.Ds c).nL := by
  unfold lbc; rw [Finset.sum_range_succ]; omega
theorem pbc_succ (c : ℕ) : q.pbc (c + 1) = q.pbc c + (q.Ds c).nCs := by
  unfold pbc; rw [Finset.sum_range_succ]; omega
theorem kcc_succ (c : ℕ) : q.kcc (c + 1) = q.kcc c + 2 * (q.Ds c).nk0 := by
  unfold kcc; rw [Finset.sum_range_succ]; omega
theorem lbc_zero : q.lbc 0 = q.lb0 := by simp [lbc]
theorem pbc_zero : q.pbc 0 = q.pb0 := by simp [pbc]
theorem kcc_zero : q.kcc 0 = q.kc0 := by simp [kcc]

theorem lbc_mono {c c' : ℕ} (h : c ≤ c') : q.lbc c ≤ q.lbc c' := by
  unfold lbc
  have := Finset.sum_le_sum_of_subset (f := fun c' => (q.Ds c').nL) (Finset.range_mono h)
  omega
theorem pbc_mono {c c' : ℕ} (h : c ≤ c') : q.pbc c ≤ q.pbc c' := by
  unfold pbc
  have := Finset.sum_le_sum_of_subset (f := fun c' => (q.Ds c').nCs) (Finset.range_mono h)
  omega
theorem kcc_mono {c c' : ℕ} (h : c ≤ c') : q.kcc c ≤ q.kcc c' := by
  unfold kcc
  have := Finset.sum_le_sum_of_subset (f := fun c' => 2 * (q.Ds c').nk0) (Finset.range_mono h)
  omega
theorem lb0_le (c : ℕ) : q.lb0 ≤ q.lbc c := by have := q.lbc_mono (Nat.zero_le c); rw [lbc_zero] at this; exact this
theorem pb0_le (c : ℕ) : q.pb0 ≤ q.pbc c := by have := q.pbc_mono (Nat.zero_le c); rw [pbc_zero] at this; exact this
theorem kc0_le (c : ℕ) : q.kc0 ≤ q.kcc c := by have := q.kcc_mono (Nat.zero_le c); rw [kcc_zero] at this; exact this

theorem good (hok : q.Ok) {c : ℕ} (hc : c < q.nCh) : (q.Ds c).Good :=
  (hok.hzOk c hc q.μ0 (fun _ _ => rfl)).good

theorem ly_len (hok : q.Ok) {c : ℕ} (hc : c < q.nCh) : (q.Ds c).Ly.length = 4 * (q.Ds c).nL :=
  sr2h2qcfkz_ly_len _ _ _ ((q.Ds c).mm_pos (q.good hok hc))

theorem prw_len (D : Sr2h2qcfkzD) (lb : ℕ) : (D.Prw lb).length = 3 * D.nCs := by
  unfold Sr2h2qcfkzD.Prw; exact sr2h2qcfkz_prw_len _ _ _

theorem k6_len (D : Sr2h2qcfkzD) (pb : ℕ) : (D.K6 pb).length = 12 * D.nk0 := by
  unfold Sr2h2qcfkzD.K6
  rw [List.length_append, sr2h2qcfkz_k6_len, sr2h2qcfkz_k6_len]
  have h0 : D.W0.length = 4 * D.nk0 := sr2h2qcfke_words_len _ _ _ _ _ _
  have h1 : D.W1.length = 4 * D.nk0 := sr2h2qcfke_words_len _ _ _ _ _ _
  rw [h0, h1]; omega

theorem layAll_succ (c : ℕ) : q.layAll (c + 1) = q.layAll c ++ (q.Ds c).Ly := by
  simp [layAll, List.range_succ]
theorem prwAll_succ (c : ℕ) : q.prwAll (c + 1) = q.prwAll c ++ (q.Ds c).Prw (q.lbc c) := by
  simp [prwAll, List.range_succ]
theorem keyAll_succ (c : ℕ) : q.keyAll (c + 1) = q.keyAll c ++ (q.Ds c).K6 (q.pbc c) := by
  simp [keyAll, List.range_succ]

theorem layAll_len (hok : q.Ok) : ∀ c ≤ q.nCh, (q.layAll c).length = 4 * (q.lbc c - q.lb0)
  | 0, _ => by simp [layAll, lbc_zero]
  | c + 1, h => by
    rw [layAll_succ, List.length_append, layAll_len hok c (by omega), q.ly_len hok (by omega),
      lbc_succ]
    have := q.lb0_le c; omega
theorem prwAll_len (hok : q.Ok) : ∀ c ≤ q.nCh, (q.prwAll c).length = 3 * (q.pbc c - q.pb0)
  | 0, _ => by simp [prwAll, pbc_zero]
  | c + 1, h => by
    rw [prwAll_succ, List.length_append, prwAll_len hok c (by omega), prw_len, pbc_succ]
    have := q.pb0_le c; omega
theorem keyAll_len (hok : q.Ok) : ∀ c ≤ q.nCh, (q.keyAll c).length = 6 * (q.kcc c - q.kc0)
  | 0, _ => by simp [keyAll, kcc_zero]
  | c + 1, h => by
    rw [keyAll_succ, List.length_append, keyAll_len hok c (by omega), k6_len, kcc_succ]
    have := q.kc0_le c; omega

theorem pre_le (hok : q.Ok) : ∀ c ≤ q.nCh, q.pre c ≤ q.pre q.nCh := by
  have key : ∀ k, ∀ c, c + k = q.nCh → q.pre c ≤ q.pre q.nCh := by
    intro k
    induction k with
    | zero => intro c hc; subst hc; simp
    | succ k ih =>
      intro c hc
      have := hok.hpre c (by omega)
      have := ih (c + 1) (by omega)
      omega
  intro c hc
  exact key (q.nCh - c) c (by omega)

end Sr2h2qcfktcP

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage F, part K: the c loop, the round (`ModSr2Hub2PlanQCoreFRamKTc3`)
-/

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2h2qcfktcP
variable {lim : Limits} (q : Sr2h2qcfktcP lim)

/-- The locals of the c loop. -/
def L (lb pb kc j : ℕ) (x20 x21 x22 x23 x24 : ℤ) : List ℤ :=
  [(q.RI : ℤ), q.MS0, q.ST, q.nCh, q.RW, q.cap, q.BR, q.OB, q.nSub, q.τ, q.LAY, q.PRW, q.KEYS,
    q.nC, q.SC, lb, pb, kc, q.CTR, j, x20, x21, x22, x23, x24]

/-- The loop invariant. -/
def Inv (j : ℕ) (σ : State) : Prop :=
  (∃ x20 x21 x22 x23 x24, σ.loc = frame (q.L (q.lbc j) (q.pbc j) (q.kcc j) j x20 x21 x22 x23 x24)) ∧
  (∀ a, ¬ q.W a → σ.mem a = q.μ0 a) ∧ SegN σ.mem (q.LAY + 4 * q.lb0) (q.layAll j) ∧
  SegN σ.mem (q.PRW + 3 * q.pb0) (q.prwAll j) ∧ SegN σ.mem (q.KEYS + 6 * q.kc0) (q.keyAll j)

end Sr2h2qcfktcP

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
# Hub planner core, stage F, part K: the c loop, one round (`ModSr2Hub2PlanQCoreFRamKTc4`)
-/

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2h2qcfktcP
section Run
variable {lim : Limits} {P : Program} {d : ℕ} (q : Sr2h2qcfktcP lim)

set_option maxHeartbeats 16000000 in
theorem round (hok : q.Ok) {pZ pM pW pC pK pP pF : ℕ}
    (hz : P[pZ]? = some (sr2h2qcfkzBody pM pW pC pK pP pF))
    (hM : P[pM]? = some sr2h2qcfkmBody) (hW : P[pW]? = some sr2h2qcfwBody)
    (hC : P[pC]? = some sr2h2qcfkdBody) (hK : P[pK]? = some sr2h2qcfkeBody)
    (hP : P[pP]? = some sr2h2qcfkwBody) (hF : P[pF]? = some sr2h2qcfkxBody)
    (hd : d + 2 ≤ lim.depth) (j : ℕ) (hj : j < q.nCh) (σ : State) (hI : q.Inv j σ) :
    Ends lim P d (sr2h2qcfktcRound pZ) σ (sr2h2qcfkzT (q.Ds j).nE (q.Ds j).nCs + 200) fun σ' =>
      σ'.loc 19 = j ∧ q.Inv (j + 1) { σ' with loc := Function.update σ'.loc 19 ((j : ℤ) + 1) } := by
  obtain ⟨σl, σm⟩ := σ
  obtain ⟨⟨x20, x21, x22, x23, x24, hl⟩, F1, F2, F3, F4⟩ := hI
  dsimp only at hl F1 F2 F3 F4
  subst hl
  have hsw := hok.sw
  have h100 := hok.c100
  have hbig := hok.hbig
  have hsSC := hok.spSC
  have hsLAY := hok.spLAY
  have hsPRW := hok.spPRW
  have hsKEYS := hok.spKEYS
  have hsRI := hok.spRIe
  have hsMS := hok.spMSe
  have hsRW := hok.spRW
  have hsOB := hok.spOB
  have hmono := hok.hpre j hj
  have hmono1 := hok.hpre
  obtain ⟨hτ, hcc, hcap, hBR⟩ := hok.hDs j hj
  have hST0 : σm (q.ST + j) = (q.pre j : ℕ) := by
    rw [F1 _ (hok.hSTW j hj.le)]; exact hok.hST j hj.le
  have hST1 : σm (q.ST + j + 1) = (q.pre (j + 1) : ℕ) := by
    rw [F1 (q.ST + j + 1) (hok.hSTW (j + 1) hj)]; exact hok.hST (j + 1) hj
  have hpl := q.pre_le hok j hj.le
  have hpl1 := q.pre_le hok (j + 1) hj
  have hspST := hok.spST
  have hspCTR := hok.spCTR
  have hpm : q.pre j ≤ q.pre (j + 1) := by omega
  have hST0' : σm ((q.ST : ℤ) + (j : ℤ)).toNat = (q.pre j : ℕ) := by
    have : ((q.ST : ℤ) + (j : ℤ)).toNat = q.ST + j := by omega
    rw [this]; exact hST0
  have hST1' : σm ((q.ST : ℤ) + (j : ℤ) + 1).toNat = (q.pre (j + 1) : ℕ) := by
    have : ((q.ST : ℤ) + (j : ℤ) + 1).toNat = q.ST + j + 1 := by omega
    rw [this]; exact hST1
  have hlbm := q.lbc_mono (Nat.le_succ j)
  have hpbm := q.pbc_mono (Nat.le_succ j)
  have hkcm := q.kcc_mono (Nat.le_succ j)
  have hlbn := q.lbc_mono (show j + 1 ≤ q.nCh from hj)
  have hpbn := q.pbc_mono (show j + 1 ≤ q.nCh from hj)
  have hkcn := q.kcc_mono (show j + 1 ≤ q.nCh from hj)
  have hlb0 := q.lb0_le j
  have hpb0 := q.pb0_le j
  have hkc0 := q.kc0_le j
  have e1 := q.lbc_succ j
  have e2 := q.pbc_succ j
  have e3 := q.kcc_succ j
  have hSz := hok.hSz j hj
  unfold sr2h2qcfktcRound
  light_set ((q.pre j : ℕ) : ℤ) using sr2h2qcfkzT, Sr2h2qcfktcP.L, hST0, hST0'
  light_set (((q.Ds j).nE : ℕ) : ℤ) using sr2h2qcfkzT, Sr2h2qcfktcP.L, hST0, hST0', hST1, hST1'
  light_set ((2 * j : ℕ) : ℤ) using sr2h2qcfkzT, Sr2h2qcfktcP.L
  have hzo := hok.hzOk j hj σm (fun a ha => F1 a (hok.hInpW j hj a ha))
  have hBlk := sr2h2qcfkz_meets (d := d + 1) (q.zOf j σm) hzo hz hM hW hC hK hP hF (by omega)
  light_call hBlk using sr2h2qcfkzT, Sr2h2qcfktcP.L, Sr2h2qcfktcP.zOf, hcap, hBR, hτ, hcc
    with r μ1 ⟨hr, hSC, hSC1, hLy, hPr, hKe, hf⟩
  simp only [Sr2h2qcfktcP.zOf, Sr2h2qcfkzP.Sz] at hr hSC hSC1 hLy hPr hKe hf
  have hspS : q.SC + (2 + 7 * (q.Ds j).nE + 5 * q.nC) ≤ lim.space := hzo.spS
  have hz' : ∀ a, (a < q.SC ∨ q.SC + (2 + 7 * (q.Ds j).nE + 5 * q.nC) ≤ a) →
      (a < q.LAY + 4 * q.lbc j ∨ q.LAY + 4 * q.lbc j + 4 * (q.Ds j).nL ≤ a) →
      (a < q.PRW + 3 * q.pbc j ∨ q.PRW + 3 * q.pbc j + 3 * (q.Ds j).nCs ≤ a) →
      (a < q.KEYS + 6 * q.kcc j ∨ q.KEYS + 6 * q.kcc j + 12 * (q.Ds j).nk0 ≤ a) → μ1 a = σm a := hf
  have hSC1' : μ1 ((q.SC : ℤ) + 1).toNat = ((q.Ds j).nL : ℕ) := by
    have : ((q.SC : ℤ) + 1).toNat = q.SC + 1 := by omega
    rw [this]; exact hSC1
  have hSC' : μ1 (q.SC : ℤ).toNat = ((q.Ds j).nCs : ℕ) := by
    rw [Int.toNat_natCast]; exact hSC
  subst hr
  light_set (((q.Ds j).nL : ℕ) : ℤ) using sr2h2qcfkzT, Sr2h2qcfktcP.L, Sr2h2qcfktcP.zOf, hSC1, hSC1'
  light_set ((q.lbc j + (q.Ds j).nL : ℕ) : ℤ) using sr2h2qcfkzT, Sr2h2qcfktcP.L, Sr2h2qcfktcP.zOf, hSC1, hSC1', hSC, hSC'
  light_set (((q.Ds j).nCs : ℕ) : ℤ) using sr2h2qcfkzT, Sr2h2qcfktcP.L, Sr2h2qcfktcP.zOf, hSC1, hSC1', hSC, hSC'
  light_set ((q.pbc j + (q.Ds j).nCs : ℕ) : ℤ) using sr2h2qcfkzT, Sr2h2qcfktcP.L, Sr2h2qcfktcP.zOf, hSC1, hSC1', hSC, hSC'
  light_set ((q.kcc j + 2 * (q.Ds j).nk0 : ℕ) : ℤ) using sr2h2qcfkzT, Sr2h2qcfktcP.L, Sr2h2qcfktcP.zOf, hSC1, hSC1', hSC, hSC'
  have dSL := hok.dSL
  have dSP := hok.dSP
  have dSK := hok.dSK
  have dLP := hok.dLP
  have dLK := hok.dLK
  have dPK := hok.dPK
  have dCS := hok.dCS
  have dCL := hok.dCL
  have dCP := hok.dCP
  have dCK := hok.dCK
  have hLL := q.layAll_len hok j hj.le
  have hPL := q.prwAll_len hok j hj.le
  have hKL := q.keyAll_len hok j hj.le
  have hF1 : ∀ a, ¬ q.W a → μ1 a = q.μ0 a := by
    intro a ha
    unfold Sr2h2qcfktcP.W at ha
    push_neg at ha
    rw [hz' a (by omega) (by omega) (by omega) (by omega)]
    exact F1 a (by unfold Sr2h2qcfktcP.W; push_neg; exact ha)
  have hF2 : SegN μ1 (q.LAY + 4 * q.lb0) (q.layAll (j + 1)) := by
    rw [q.layAll_succ]
    refine sr2h2qcfkz_segN_append ?_ ?_
    · refine sr2h2qcfw_segN_congr F2 (fun i hi => ?_)
      exact hz' _ (by omega) (by omega) (by omega) (by omega)
    · have hLa : q.LAY + 4 * q.lb0 + (q.layAll j).length = q.LAY + 4 * q.lbc j := by omega
      rw [hLa]; exact hLy
  have hF3 : SegN μ1 (q.PRW + 3 * q.pb0) (q.prwAll (j + 1)) := by
    rw [q.prwAll_succ]
    refine sr2h2qcfkz_segN_append ?_ ?_
    · refine sr2h2qcfw_segN_congr F3 (fun i hi => ?_)
      exact hz' _ (by omega) (by omega) (by omega) (by omega)
    · have hLa : q.PRW + 3 * q.pb0 + (q.prwAll j).length = q.PRW + 3 * q.pbc j := by omega
      rw [hLa]; exact hPr
  have hF4 : SegN μ1 (q.KEYS + 6 * q.kc0) (q.keyAll (j + 1)) := by
    rw [q.keyAll_succ]
    refine sr2h2qcfkz_segN_append ?_ ?_
    · refine sr2h2qcfw_segN_congr F4 (fun i hi => ?_)
      exact hz' _ (by omega) (by omega) (by omega) (by omega)
    · have hLa : q.KEYS + 6 * q.kc0 + (q.keyAll j).length = q.KEYS + 6 * q.kcc j := by omega
      rw [hLa]; exact hKe
  dsimp only
  refine ⟨by simp [frame, setLocal, Sr2h2qcfktcP.L], ?_⟩
  refine ⟨⟨(q.pre j : ℕ), ((q.Ds j).nE : ℕ), (2 * j : ℕ), (2 * (q.Ds j).nk0 : ℕ), ((q.Ds j).nCs : ℕ), ?_⟩,
    hF1, hF2, hF3, hF4⟩
  rw [e1, e2, e3]
  simp only [update_frame_setLocal]
  simp [Sr2h2qcfktcP.L, setLocal]

end Run
end Sr2h2qcfktcP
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
# Hub planner core, stage F, part K: the c loop, the Meets (`ModSr2Hub2PlanQCoreFRamKTc5`)

`sr2h2qcfktc_meets`: the blocks `c < nCh` of one `tau`; posts: the cursors at `CTR..CTR+2`, the layer /
packed-row / key words of all blocks as `SegN` of the appended lists, the frame outside `q.W`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

namespace Sr2h2qcfktcP
section Run
variable {lim : Limits} {P : Program} {d : ℕ} (q : Sr2h2qcfktcP lim)

set_option maxHeartbeats 16000000 in
theorem meets (hok : q.Ok) {pi pZ pM pW pC pK pP pF : ℕ}
    (hp : P[pi]? = some (sr2h2qcfktcBody pZ))
    (hz : P[pZ]? = some (sr2h2qcfkzBody pM pW pC pK pP pF))
    (hM : P[pM]? = some sr2h2qcfkmBody) (hW : P[pW]? = some sr2h2qcfwBody)
    (hC : P[pC]? = some sr2h2qcfkdBody) (hK : P[pK]? = some sr2h2qcfkeBody)
    (hP : P[pP]? = some sr2h2qcfkwBody) (hF : P[pF]? = some sr2h2qcfkxBody)
    (hd : d + 2 ≤ lim.depth) :
    Meets lim P pi d [(q.RI : ℤ), q.MS0, q.ST, q.nCh, q.RW, q.cap, q.BR, q.OB, q.nSub, q.τ, q.LAY,
      q.PRW, q.KEYS, q.nC, q.SC, q.lb0, q.pb0, q.kc0, q.CTR] q.μ0 q.T
      fun r μ' => r = 0 ∧ μ' q.CTR = (q.lbc q.nCh : ℕ) ∧ μ' (q.CTR + 1) = (q.pbc q.nCh : ℕ) ∧
        μ' (q.CTR + 2) = (q.kcc q.nCh : ℕ) ∧ SegN μ' (q.LAY + 4 * q.lb0) (q.layAll q.nCh) ∧
        SegN μ' (q.PRW + 3 * q.pb0) (q.prwAll q.nCh) ∧ SegN μ' (q.KEYS + 6 * q.kc0) (q.keyAll q.nCh) ∧
        ∀ a, ¬ q.W a → μ' a = q.μ0 a := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfktcBody
  have hsw := hok.sw
  have h100 := hok.c100
  have hbig := hok.hbig
  have hsSC := hok.spSC
  have hsLAY := hok.spLAY
  have hsPRW := hok.spPRW
  have hsKEYS := hok.spKEYS
  have hsRI := hok.spRIe
  have hsMS := hok.spMSe
  have hsRW := hok.spRW
  have hsOB := hok.spOB
  have hspCTR := hok.spCTR
  have hlb0 := q.lb0_le q.nCh
  have hpb0 := q.pb0_le q.nCh
  have hkc0 := q.kc0_le q.nCh
  have hfr : frame [(q.RI : ℤ), q.MS0, q.ST, q.nCh, q.RW, q.cap, q.BR, q.OB, q.nSub, q.τ, q.LAY,
      q.PRW, q.KEYS, q.nC, q.SC, q.lb0, q.pb0, q.kc0, q.CTR] =
      frame (q.L (q.lbc 0) (q.pbc 0) (q.kcc 0) 0 0 0 0 0 0) := by
    rw [lbc_zero, pbc_zero, kcc_zero]
    funext j
    simp only [frame, Sr2h2qcfktcP.L]
    by_cases hj : j < 25
    · interval_cases j <;> simp
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
  rw [hfr]
  have hloop : Ends lim P d (Stmt.for 19 (v 3) (sr2h2qcfktcRound pZ))
      ⟨frame (q.L (q.lbc 0) (q.pbc 0) (q.kcc 0) 0 0 0 0 0 0), q.μ0⟩
      (∑ c ∈ Finset.range q.nCh, (sr2h2qcfkzT (q.Ds c).nE (q.Ds c).nCs + 220) + 60)
      (fun σ => q.Inv q.nCh σ ∧ σ.loc 19 = q.nCh) := by
    refine sr2h2qcfkl_forVar (fun j σ => q.Inv j σ ∧ j ≤ q.nCh) q.nCh
      (fun j => sr2h2qcfkzT (q.Ds j).nE (q.Ds j).nCs + 200) ?_ ?_ ?_ ?_ (by omega) ?_
    rotate_left 4
    · have h1 : ∑ j ∈ Finset.range q.nCh, ((v 3).cost + (sr2h2qcfkzT (q.Ds j).nE (q.Ds j).nCs + 200) + 7) ≤
          ∑ c ∈ Finset.range q.nCh, (sr2h2qcfkzT (q.Ds c).nE (q.Ds c).nCs + 220) :=
        Finset.sum_le_sum (fun j _ => by simp [Expr.cost]; omega)
      simp only [Expr.cost] at h1 ⊢
      omega
    · refine ⟨⟨⟨0, 0, 0, 0, 0, ?_⟩, fun a _ => rfl, ?_, ?_, ?_⟩, Nat.zero_le _⟩
      · rw [update_frame_setLocal]
        simp only [Sr2h2qcfktcP.L, setLocal]
        exact rfl
      · intro i hi; simp [layAll] at hi
      · intro i hi; simp [prwAll] at hi
      · intro i hi; simp [keyAll] at hi
    · rintro j σ hj h19 ⟨hI, hjn⟩
      refine ((q.round hok hz hM hW hC hK hP hF hd j hj σ hI).mono le_rfl ?_)
      rintro σ' ⟨h1, h2⟩
      exact ⟨h1, h2, by omega⟩
    · rintro σ h19 ⟨hI, -⟩
      exact ⟨hI, h19⟩
    · rintro j σ hj h19 ⟨⟨⟨x20, x21, x22, x23, x24, hl⟩, -⟩, -⟩
      have h3 : σ.loc 3 = (q.nCh : ℤ) := by rw [hl]; simp [frame, Sr2h2qcfktcP.L]
      have hw : (q.nCh : ℤ) ≤ lim.word := by omega
      simp [Expr.Safe, Expr.val, h3]
  light_piece hloop using Sr2h2qcfktcP.T with σ ⟨⟨⟨x20, x21, x22, x23, x24, hl⟩, F1, F2, F3, F4⟩, h19⟩
  obtain ⟨σl, σm⟩ := σ
  dsimp only at hl F1 F2 F3 F4
  subst hl
  have hLL := q.layAll_len hok q.nCh le_rfl
  have hPL := q.prwAll_len hok q.nCh le_rfl
  have hKL := q.keyAll_len hok q.nCh le_rfl
  have dCS := hok.dCS
  have dCL := hok.dCL
  have dCP := hok.dCP
  have dCK := hok.dCK
  have hCa : ((q.CTR : ℤ)).toNat = q.CTR := by omega
  have hCb : ((q.CTR : ℤ) + 1).toNat = q.CTR + 1 := by omega
  have hCc : ((q.CTR : ℤ) + 2).toNat = q.CTR + 2 := by omega
  light_store q.CTR ((q.lbc q.nCh : ℕ) : ℤ) using Sr2h2qcfktcP.T, Sr2h2qcfktcP.L
  light_store (q.CTR + 1) ((q.pbc q.nCh : ℕ) : ℤ) using Sr2h2qcfktcP.T, Sr2h2qcfktcP.L
  light_store (q.CTR + 2) ((q.kcc q.nCh : ℕ) : ℤ) using Sr2h2qcfktcP.T, Sr2h2qcfktcP.L
  light_set ((0 : ℕ) : ℤ) using Sr2h2qcfktcP.T
  have hWc : ∀ a, ¬ q.W a → a ≠ q.CTR ∧ a ≠ q.CTR + 1 ∧ a ≠ q.CTR + 2 := by
    intro a ha
    unfold Sr2h2qcfktcP.W at ha
    push_neg at ha
    omega
  refine ⟨by simp [frame, setLocal, Sr2h2qcfktcP.L], by simp, by simp, by simp, ?_, ?_, ?_, ?_⟩
  · refine sr2h2qcfw_segN_congr F2 (fun i hi => ?_)
    simp only [Function.update_apply]
    split_ifs <;> first | rfl | omega
  · refine sr2h2qcfw_segN_congr F3 (fun i hi => ?_)
    simp only [Function.update_apply]
    split_ifs <;> first | rfl | omega
  · refine sr2h2qcfw_segN_congr F4 (fun i hi => ?_)
    simp only [Function.update_apply]
    split_ifs <;> first | rfl | omega
  · intro a ha
    obtain ⟨h1, h2, h3⟩ := hWc a ha
    simp only [Function.update_apply]
    split_ifs <;> first | exact F1 a ha | omega

end Run
end Sr2h2qcfktcP
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Part K, the `LAYI` pass, pure part (`ModSr2Hub2PlanQCoreFRamKL1`)

Prefix `sr2h2qcfkl`. `sr2h2qclDD Rs` = the rows of the merged groups of the entries `Rs` (adjacent equal rows
are one group); it equals `(acc).map Prod.fst` of `sr2h2qcfkmStep` (`sr2h2qcl_acc_fst`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- One entry: a new group unless the row equals the last group's row. -/
def sr2h2qclStep (acc : List ℕ) (i : ℕ) : List ℕ :=
  if acc.getLast? = some i then acc else acc ++ [i]

/-- The rows of the merged groups. -/
def sr2h2qclDD (Rs : List ℕ) : List ℕ := Rs.foldl sr2h2qclStep []

/-- The previous group's row plus one (`0` if none). -/
def sr2h2qclPrev (acc : List ℕ) : ℕ := (acc.getLast?.map fun q => q + 1).getD 0

theorem sr2h2qcl_prev_eq (acc : List ℕ) (i : ℕ) : sr2h2qclPrev acc = i + 1 ↔ acc.getLast? = some i := by
  unfold sr2h2qclPrev
  cases h : acc.getLast? with
  | none => simp
  | some q => simp

theorem sr2h2qcl_step_fst (acc : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    (sr2h2qcfkmStep acc p).map Prod.fst = sr2h2qclStep (acc.map Prod.fst) p.1 := by
  rcases List.eq_nil_or_concat acc with rfl | ⟨l, x, rfl⟩
  · simp [sr2h2qcfkmStep, sr2h2qclStep]
  · by_cases h : x.1 = p.1
    · simp [sr2h2qcfkmStep, sr2h2qclStep, h]
    · simp [sr2h2qcfkmStep, sr2h2qclStep, h]

theorem sr2h2qcl_acc_fst : ∀ (Rs Ms : List ℕ) (acc : List (ℕ × ℕ)), Ms.length = Rs.length →
    ((Rs.zip Ms).foldl sr2h2qcfkmStep acc).map Prod.fst = Rs.foldl sr2h2qclStep (acc.map Prod.fst)
  | [], Ms, acc, h => by simp
  | r :: Rs, [], acc, h => by simp at h
  | r :: Rs, m :: Ms, acc, h => by
    simp only [List.zip_cons_cons, List.foldl_cons]
    rw [sr2h2qcl_acc_fst Rs Ms _ (by simpa using h), sr2h2qcl_step_fst]

theorem sr2h2qcl_dd_eq (Rs Ms : List ℕ) (h : Ms.length = Rs.length) :
    ((Rs.zip Ms).foldl sr2h2qcfkmStep []).map Prod.fst = sr2h2qclDD Rs := by
  simpa [sr2h2qclDD] using sr2h2qcl_acc_fst Rs Ms [] h

theorem sr2h2qcl_segN_congr {μ μ' : ℕ → ℤ} {a : ℕ} {l : List ℕ} (h : SegN μ a l)
    (he : ∀ i < l.length, μ' (a + i) = μ (a + i)) : SegN μ' a l :=
  Seg.congr h (by simpa using he)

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
# Part K, the `LAYI` pass for one block (`ModSr2Hub2PlanQCoreFRamKL2`)

Prefix `sr2h2qcfkl` (`sr2h2qcli` for this procedure). `sr2h2qcliBody`: args `[0 RI, 1 nE, 2 OUT, 3 base]`, counter `4`,
locals `5 cnt, 6 prev, 7 i`. Reads the rows `RI[e]` (`e < nE`); a new group starts when `prev ≠ RI[e] + 1`
(`prev` = last group's row plus one); then `OUT[cnt] := base + RI[e]`, `cnt++`. Returns `cnt`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

def sr2h2qcliRound : Stmt :=
  .set 7 (M (v 0 +' v 4)) ;;
  .ite (v 6 =' v 7 +' k 1) .skip
    (.store (v 2 +' v 5) (v 3 +' v 7) ;; .set 5 (v 5 +' k 1) ;; .set 6 (v 7 +' k 1))

def sr2h2qcliBody : Stmt :=
  .set 5 (k 0) ;; .set 6 (k 0) ;;
  Stmt.for 4 (v 1) sr2h2qcliRound ;;
  .set 0 (v 5)

theorem sr2h2qcl_dd_succ (Rs : List ℕ) (e : ℕ) (he : e < Rs.length) :
    sr2h2qclDD (Rs.take (e + 1)) = sr2h2qclStep (sr2h2qclDD (Rs.take e)) Rs[e] := by
  unfold sr2h2qclDD
  rw [List.take_succ_eq_append_getElem he, List.foldl_append]
  rfl

theorem sr2h2qcl_step_len (acc : List ℕ) (i : ℕ) :
    acc.length ≤ (sr2h2qclStep acc i).length ∧ (sr2h2qclStep acc i).length ≤ acc.length + 1 := by
  unfold sr2h2qclStep
  split_ifs <;> simp

theorem sr2h2qcl_dd_len (Rs : List ℕ) (e : ℕ) : (sr2h2qclDD (Rs.take e)).length ≤ e := by
  induction e with
  | zero => simp [sr2h2qclDD]
  | succ e ih =>
    by_cases he : e < Rs.length
    · rw [sr2h2qcl_dd_succ Rs e he]
      have := (sr2h2qcl_step_len (sr2h2qclDD (Rs.take e)) Rs[e]).2
      omega
    · rw [List.take_of_length_le (by omega : Rs.length ≤ e + 1)]
      rw [List.take_of_length_le (by omega : Rs.length ≤ e)] at ih
      have : (Rs.length ≤ e + 1) := by omega
      omega

theorem sr2h2qcl_dd_mono (Rs : List ℕ) {e n : ℕ} (h : e ≤ n) (hn : n ≤ Rs.length) :
    (sr2h2qclDD (Rs.take e)).length ≤ (sr2h2qclDD (Rs.take n)).length := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hen ih =>
    rw [sr2h2qcl_dd_succ Rs n (by omega)]
    exact (ih (by omega)).trans (sr2h2qcl_step_len _ _).1

/-- The invariant after `e` entries. -/
def Sr2h2qcliI (RI nE OUT base : ℕ) (Rs : List ℕ) (μ0 : ℕ → ℤ) (e : ℕ) (σ : State) : Prop :=
  (∃ x : ℤ, σ.loc = frame [(RI : ℤ), nE, OUT, base, e, (sr2h2qclDD (Rs.take e)).length,
      sr2h2qclPrev (sr2h2qclDD (Rs.take e)), x]) ∧
    SegN σ.mem OUT ((sr2h2qclDD (Rs.take e)).map fun i => base + i) ∧
    ∀ a, (a < OUT ∨ OUT + (sr2h2qclDD (Rs.take e)).length ≤ a) → σ.mem a = μ0 a

section Run
variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem sr2h2qcli_round {RI nE OUT base : ℕ} (Rs : List ℕ) (hlen : Rs.length = nE) {μ0 : ℕ → ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hRI : SegN μ0 RI Rs) (spR : RI + nE ≤ lim.space) (spO : OUT + (sr2h2qclDD Rs).length ≤ lim.space)
    (hd : OUT + (sr2h2qclDD Rs).length ≤ RI ∨ RI + nE ≤ OUT)
    (hw : base + Rs.sum + 2 * nE + 10 ≤ lim.word) (e : ℕ) (he : e < nE) (σ : State)
    (hI : Sr2h2qcliI RI nE OUT base Rs μ0 e σ) :
    Ends lim P d sr2h2qcliRound σ 100 fun σ' =>
      σ'.loc 4 = e ∧ Sr2h2qcliI RI nE OUT base Rs μ0 (e + 1)
        { σ' with loc := Function.update σ'.loc 4 ((e : ℤ) + 1) } := by
  obtain ⟨σl, σm⟩ := σ
  obtain ⟨⟨x, hl⟩, hS, hf⟩ := hI
  dsimp only at hl hS hf
  subst hl
  have heR : e < Rs.length := by omega
  set acc := sr2h2qclDD (Rs.take e) with hacc
  have hlenacc : acc.length ≤ e := sr2h2qcl_dd_len Rs e
  have hlenfull : acc.length ≤ (sr2h2qclDD Rs).length := by
    have := sr2h2qcl_dd_mono Rs (e := e) (n := Rs.length) (by omega) le_rfl
    simpa using this
  have hsucc := sr2h2qcl_dd_succ Rs e heR
  rw [← hacc] at hsucc
  set i := Rs[e] with hi
  have hiR : i ∈ Rs := List.getElem_mem heR
  have hile : i ≤ Rs.sum := List.le_sum_of_mem hiR
  have hRIe : σm (RI + e) = (i : ℤ) := by
    rw [hf _ (by rcases hd with h | h <;> omega)]; exact hRI.getElem heR
  have hadr1 : ((RI : ℤ) + e).toNat = RI + e := by omega
  have hr1 : σm (((RI : ℤ) + e).toNat) = (i : ℤ) := by rw [hadr1]; exact hRIe
  unfold sr2h2qcliRound
  light_set (i : ℤ) using hr1, hadr1
  light_if h1 h2 : ((sr2h2qclPrev acc : ℕ) : ℤ) = (i : ℤ) + 1
  · have hP : sr2h2qclPrev acc = i + 1 := by exact_mod_cast h1
    have hl := (sr2h2qcl_prev_eq acc i).1 hP
    light_skip
    have hstep : sr2h2qclStep acc i = acc := by simp [sr2h2qclStep, hl]
    rw [hstep] at hsucc
    refine ⟨by simp [frame], ⟨i, ?_⟩, ?_, ?_⟩
    · dsimp only
      rw [update_frame_setLocal, hsucc]
      simp [setLocal, hP]
    · dsimp only; rw [hsucc]; exact hS
    · intro a ha; dsimp only; rw [hsucc] at ha; exact hf a ha
  · have hP2 : sr2h2qclPrev acc ≠ i + 1 := by
      intro h; apply h2; exact_mod_cast congrArg (fun n : ℕ => (n : ℤ)) h
    have hl : ¬ acc.getLast? = some i := fun h => hP2 ((sr2h2qcl_prev_eq acc i).2 h)
    have hstep : sr2h2qclStep acc i = acc ++ [i] := by simp [sr2h2qclStep, hl]
    rw [hstep] at hsucc
    have hmono := sr2h2qcl_dd_mono Rs (e := e + 1) (n := Rs.length) (by omega) le_rfl
    rw [hsucc] at hmono
    simp only [List.take_length, List.length_append, List.length_singleton] at hmono
    have ha0 : ((OUT : ℤ) + (acc.length : ℤ)).toNat = OUT + acc.length := by omega
    have hbase : ((base : ℤ) + (i : ℤ)) = ((base + i : ℕ) : ℤ) := by push_cast; ring
    light_store (OUT + acc.length) ((base + i : ℕ) : ℤ) using ha0
    light_set ((acc.length + 1 : ℕ) : ℤ)
    light_set ((i + 1 : ℕ) : ℤ)
    refine ⟨by simp [frame], ⟨i, ?_⟩, ?_, ?_⟩
    · dsimp only
      rw [update_frame_setLocal, hsucc]
      simp [setLocal, sr2h2qclPrev]
    · dsimp only
      rw [hsucc, sr2h2qcfkm_segN_iff]
      intro k hk
      simp only [List.length_map, List.length_append, List.length_singleton] at hk
      simp only [List.map_append, List.getElem_map]
      by_cases hkl : k = acc.length
      · subst hkl
        rw [List.getElem_append_right (by simp)]
        simp
      · have hk' : k < acc.length := by omega
        rw [List.getElem_append_left (by simpa using hk'), Function.update_of_ne (by omega)]
        have := sr2h2qcfkm_segN_iff.1 hS k (by simpa using hk')
        simpa using this
    · intro a ha
      dsimp only
      rw [hsucc] at ha
      simp only [List.length_append, List.length_singleton] at ha
      rw [Function.update_of_ne (by omega)]
      exact hf a (by omega)

set_option maxHeartbeats 8000000 in
/-- **The `LAYI` pass of one block.** -/
theorem sr2h2qcli_meets {RI nE OUT base : ℕ} (Rs : List ℕ) (hlen : Rs.length = nE) {μ0 : ℕ → ℤ}
    {pi : ℕ} (hp : P[pi]? = some sr2h2qcliBody)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hRI : SegN μ0 RI Rs) (spR : RI + nE ≤ lim.space) (spO : OUT + (sr2h2qclDD Rs).length ≤ lim.space)
    (hd : OUT + (sr2h2qclDD Rs).length ≤ RI ∨ RI + nE ≤ OUT)
    (hw : base + Rs.sum + 2 * nE + 10 ≤ lim.word) :
    Meets lim P pi d [(RI : ℤ), nE, OUT, base] μ0 (110 * nE + 40) fun r μ' =>
      r = ((sr2h2qclDD Rs).length : ℕ) ∧ SegN μ' OUT ((sr2h2qclDD Rs).map fun i => base + i) ∧
        ∀ a, (a < OUT ∨ OUT + (sr2h2qclDD Rs).length ≤ a) → μ' a = μ0 a := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcliBody
  have hst : frame (setLocal (setLocal [(RI : ℤ), nE, OUT, base] 5 ((0 : ℕ) : ℤ)) 6 ((0 : ℕ) : ℤ)) =
      frame [(RI : ℤ), nE, OUT, base, 0, 0, 0, 0] := by
    funext j
    simp only [frame, setLocal]
    by_cases hj : j < 8
    · interval_cases j <;> simp
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
  light_set ((0 : ℕ) : ℤ)
  light_set ((0 : ℕ) : ℤ)
  rw [hst]
  have hloop : Ends lim P d (Stmt.for 4 (v 1) sr2h2qcliRound)
      ⟨frame [(RI : ℤ), nE, OUT, base, 0, 0, 0, 0], μ0⟩ (110 * nE + 30)
      (fun σ => Sr2h2qcliI RI nE OUT base Rs μ0 nE σ) := by
    refine sr2h2qcfkl_forVar (Sr2h2qcliI RI nE OUT base Rs μ0) nE (fun _ => 100) ?_ ?_ ?_ ?_ (by omega) ?_
    rotate_left 4
    · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
      omega
    · refine ⟨⟨0, ?_⟩, ?_, ?_⟩
      · simp only [update_frame_setLocal, setLocal]
        simp [sr2h2qclDD, sr2h2qclPrev]
      · rw [sr2h2qcfkm_segN_iff]; intro i hi; simp [sr2h2qclDD] at hi
      · intro a _; rfl
    · intro j σ hj h4 hI
      exact sr2h2qcli_round Rs hlen hsw h100 hRI spR spO hd hw j hj σ hI
    · intro σ h4 hI; exact hI
    · intro j σ hj h4 hI
      obtain ⟨⟨x, hl⟩, _⟩ := hI
      have h1 : σ.loc 1 = (nE : ℤ) := by rw [hl]; simp [frame]
      simp [Expr.Safe, Expr.val, h1]
  light_piece hloop with σ ⟨⟨c8, hl⟩, hS, hf⟩
  obtain ⟨σl, σm⟩ := σ
  dsimp only at hl hS hf
  have ht : Rs.take nE = Rs := by rw [← hlen]; exact List.take_length
  rw [ht] at hl hS hf
  subst hl
  have hlq : (sr2h2qclDD Rs).length ≤ nE := by
    have := sr2h2qcl_dd_len Rs nE
    rwa [ht] at this
  light_set (((sr2h2qclDD Rs).length : ℕ) : ℤ)
  exact ⟨by simp [setLocal], hS, hf⟩

end Run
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
# Part K, the `LAYI` pass of one tuple (`ModSr2Hub2PlanQCoreFRamKL3`)

Prefix `sr2h2qcfkl` (`sr2h2qcll` here). `sr2h2qcllBody pI`: args `[0 RI, 1 ST, 2 nCh, 3 OUT, 4 base]`, counter `5`,
locals `6 pre, 7 nE, 8 cnt, 9 r`. For every chunk `c < nCh` (rows `RI[ST[c] .. ST[c+1])`) it calls
`sr2h2qcliBody` on `RI + pre`, `nE`, `OUT + cnt`, `base`, and `cnt += r`. Returns `cnt`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

def sr2h2qcllRound (pI : ℕ) : Stmt :=
  .set 6 (M (v 1 +' v 5)) ;;
  .set 7 (M (v 1 +' v 5 +' k 1) -' v 6) ;;
  .call pI [v 0 +' v 6, v 7, v 3 +' v 8, v 4] 9 ;;
  .set 8 (v 8 +' v 9)

def sr2h2qcllBody (pI : ℕ) : Stmt :=
  .set 8 (k 0) ;;
  Stmt.for 5 (v 2) (sr2h2qcllRound pI) ;;
  .set 0 (v 8)

/-- Data of the pass: the chunk row lists `Rs c`, the chunk starts `pre c`. -/
structure Sr2h2qcllP (lim : Limits) where
  RI : ℕ
  ST : ℕ
  nCh : ℕ
  OUT : ℕ
  base : ℕ
  pre : ℕ → ℕ
  Rs : ℕ → List ℕ
  /-- a bound of the row sums of the chunks -/
  S : ℕ
  μ0 : ℕ → ℤ

namespace Sr2h2qcllP
variable {lim : Limits} (q : Sr2h2qcllP lim)

/-- The output list of chunk `c`. -/
def Lc (c : ℕ) : List ℕ := (sr2h2qclDD (q.Rs c)).map fun i => q.base + i
/-- The output list of the first `c` chunks. -/
def acc (c : ℕ) : List ℕ := (List.range c).flatMap q.Lc
def tot : ℕ := (q.acc q.nCh).length
/-- The time. -/
def T : ℕ := 110 * q.pre q.nCh + 210 * q.nCh + 40

theorem acc_succ (c : ℕ) : q.acc (c + 1) = q.acc c ++ q.Lc c := by
  simp [acc, List.range_succ]

theorem Lc_len (c : ℕ) : (q.Lc c).length = (sr2h2qclDD (q.Rs c)).length := by simp [Lc]

structure Ok : Prop where
  sw : (lim.space : ℤ) ≤ lim.word
  c100 : (100 : ℤ) ≤ lim.word
  pre0 : q.pre 0 = 0
  hpre : ∀ c < q.nCh, q.pre (c + 1) = q.pre c + (q.Rs c).length
  mRI : ∀ c < q.nCh, SegN q.μ0 (q.RI + q.pre c) (q.Rs c)
  mST : ∀ c ≤ q.nCh, q.μ0 (q.ST + c) = (q.pre c : ℕ)
  spRI : q.RI + q.pre q.nCh ≤ lim.space
  spST : q.ST + q.nCh + 1 ≤ lim.space
  spO : q.OUT + q.tot ≤ lim.space
  dR : q.OUT + q.tot ≤ q.RI ∨ q.RI + q.pre q.nCh ≤ q.OUT
  dS : q.OUT + q.tot ≤ q.ST ∨ q.ST + q.nCh + 1 ≤ q.OUT
  hw : q.base + q.S + 3 * q.pre q.nCh + 2 * q.nCh + 20 ≤ lim.word
  hS : ∀ c < q.nCh, (q.Rs c).sum ≤ q.S

theorem acc_len_le (c : ℕ) (hc : c ≤ q.nCh) (hpre : ∀ c < q.nCh, q.pre (c + 1) = q.pre c + (q.Rs c).length)
    (h0 : q.pre 0 = 0) : (q.acc c).length ≤ q.pre c := by
  induction c with
  | zero => simp [acc, h0]
  | succ c ih =>
    have := ih (by omega)
    rw [acc_succ, List.length_append, Lc_len, hpre c (by omega)]
    have := sr2h2qcl_dd_len (q.Rs c) (q.Rs c).length
    rw [List.take_length] at this
    omega

theorem tot_eq : q.tot = ∑ c ∈ Finset.range q.nCh, (sr2h2qclDD (q.Rs c)).length := by
  unfold tot
  have : ∀ n, (q.acc n).length = ∑ c ∈ Finset.range n, (sr2h2qclDD (q.Rs c)).length := by
    intro n
    induction n with
    | zero => simp [acc]
    | succ n ih => rw [acc_succ, List.length_append, ih, Lc_len, Finset.sum_range_succ]
  exact this _

theorem acc_len_mono {c n : ℕ} (h : c ≤ n) : (q.acc c).length ≤ (q.acc n).length := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => rw [acc_succ, List.length_append]; omega

theorem pre_mono (hpre : ∀ c < q.nCh, q.pre (c + 1) = q.pre c + (q.Rs c).length) {c n : ℕ} (h : c ≤ n)
    (hn : n ≤ q.nCh) : q.pre c ≤ q.pre n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hcn ih => have := hpre n (by omega); have := ih (by omega); omega

/-- The loop invariant after `c` chunks. -/
def Inv (c : ℕ) (σ : State) : Prop :=
  (∃ x6 x7 x9 : ℤ, σ.loc = frame [(q.RI : ℤ), q.ST, q.nCh, q.OUT, q.base, c, x6, x7,
      (q.acc c).length, x9]) ∧
    SegN σ.mem q.OUT (q.acc c) ∧ ∀ a, (a < q.OUT ∨ q.OUT + (q.acc c).length ≤ a) → σ.mem a = q.μ0 a

section Run
variable (P : Program) (d : ℕ)

set_option maxHeartbeats 8000000 in
theorem round (hok : q.Ok) {pI : ℕ} (hI : P[pI]? = some sr2h2qcliBody) (hd : d + 1 ≤ lim.depth)
    (c : ℕ) (hc : c < q.nCh) (σ : State) (hIv : q.Inv c σ) :
    Ends lim P d (sr2h2qcllRound pI) σ (110 * (q.Rs c).length + 200) fun σ' =>
      σ'.loc 5 = c ∧ q.Inv (c + 1) { σ' with loc := Function.update σ'.loc 5 ((c : ℤ) + 1) } := by
  obtain ⟨σl, σm⟩ := σ
  obtain ⟨⟨x6, x7, x9, hl⟩, hS, hf⟩ := hIv
  dsimp only at hl hS hf
  subst hl
  have hsw := hok.sw
  have h100 := hok.c100
  have hpc := hok.hpre c hc
  have hp0 := hok.pre0
  have hlenc := q.acc_len_mono (c := c) (n := q.nCh) hc.le
  have hlenc1 := q.acc_len_mono (c := c + 1) (n := q.nCh) hc
  have hsucc := q.acc_succ c
  have hLl := q.Lc_len c
  have hmonoP : ∀ c' ≤ q.nCh, q.pre c' ≤ q.pre q.nCh := by
    intro c' hc'
    exact q.pre_mono hok.hpre hc' le_rfl
  have hpm := hmonoP (c + 1) hc
  have htot : q.tot = (q.acc q.nCh).length := rfl
  have hl1 : (q.acc (c + 1)).length = (q.acc c).length + (sr2h2qclDD (q.Rs c)).length := by
    rw [hsucc, List.length_append, hLl]
  have hdR := hok.dR
  have hdS := hok.dS
  have hspRI := hok.spRI
  have hspST := hok.spST
  have hspO := hok.spO
  have hw := hok.hw
  have hSumle := hok.hS c hc
  have hcnt := q.acc_len_le c hc.le hok.hpre hp0
  have hdd := sr2h2qcl_dd_len (q.Rs c) (q.Rs c).length
  rw [List.take_length] at hdd
  have hST0 : σm (q.ST + c) = (q.pre c : ℕ) := by
    rw [hf _ (by rcases hdS with h | h <;> omega)]; exact hok.mST c hc.le
  have hST1 : σm (q.ST + c + 1) = (q.pre (c + 1) : ℕ) := by
    rw [hf _ (by rcases hdS with h | h <;> omega)]; exact hok.mST (c + 1) hc
  have hST0' : σm ((q.ST : ℤ) + (c : ℤ)).toNat = (q.pre c : ℕ) := by
    have : ((q.ST : ℤ) + (c : ℤ)).toNat = q.ST + c := by omega
    rw [this]; exact hST0
  have hST1' : σm ((q.ST : ℤ) + (c : ℤ) + 1).toNat = (q.pre (c + 1) : ℕ) := by
    have : ((q.ST : ℤ) + (c : ℤ) + 1).toNat = q.ST + c + 1 := by omega
    rw [this]; exact hST1
  unfold sr2h2qcllRound
  light_set ((q.pre c : ℕ) : ℤ) using hST0, hST0'
  light_set (((q.Rs c).length : ℕ) : ℤ) using hST0, hST0', hST1, hST1'
  have hRIseg : SegN σm (q.RI + q.pre c) (q.Rs c) :=
    sr2h2qcl_segN_congr (hok.mRI c hc) (fun i hi => by
      have hi' : i < (q.Rs c).length := hi
      exact hf _ (by rcases hdR with h | h <;> omega))
  have hdi : (q.OUT + (q.acc c).length) + (sr2h2qclDD (q.Rs c)).length ≤ q.RI + q.pre c ∨
      q.RI + q.pre c + (q.Rs c).length ≤ q.OUT + (q.acc c).length := by
    rcases hdR with h | h
    · left; omega
    · right; omega
  have hIm := sr2h2qcli_meets (P := P) (d := d + 1) (lim := lim) (RI := q.RI + q.pre c)
    (nE := (q.Rs c).length) (OUT := q.OUT + (q.acc c).length) (base := q.base) (q.Rs c) rfl
    (μ0 := σm) hI hsw h100 hRIseg (by omega) (by omega) hdi (by omega)
  light_call hIm using Sr2h2qcllP.Inv with r μ1 ⟨hr, hS1, hf1⟩
  subst hr
  light_set (((q.acc c).length + (sr2h2qclDD (q.Rs c)).length : ℕ) : ℤ)
  have hF1 : ∀ i < (q.acc c).length, μ1 (q.OUT + i) = σm (q.OUT + i) := fun i hi =>
    hf1 _ (by omega)
  refine ⟨by simp [frame, setLocal], ?_⟩
  refine ⟨⟨(q.pre c : ℕ), ((q.Rs c).length : ℕ), ((sr2h2qclDD (q.Rs c)).length : ℕ), ?_⟩, ?_, ?_⟩
  · dsimp only
    rw [update_frame_setLocal, hl1]
    simp [setLocal]
  · dsimp only
    rw [hsucc]
    refine sr2h2qcfkz_segN_append (sr2h2qcl_segN_congr hS (fun i hi => hF1 i hi)) ?_
    exact hS1
  · intro a ha
    dsimp only
    rw [hl1] at ha
    rw [hf1 a (by omega)]
    exact hf a (by omega)

theorem sum_len (hpre : ∀ c < q.nCh, q.pre (c + 1) = q.pre c + (q.Rs c).length) (h0 : q.pre 0 = 0) :
    ∀ n ≤ q.nCh, ∑ c ∈ Finset.range n, (q.Rs c).length = q.pre n
  | 0, _ => by simp [h0]
  | n + 1, h => by
    rw [Finset.sum_range_succ, sum_len hpre h0 n (by omega), hpre n (by omega)]

variable {pi : ℕ}

set_option maxHeartbeats 8000000 in
/-- **The `LAYI` pass of one tuple.** -/
theorem meets (hok : q.Ok) {pI : ℕ} (hp : P[pi]? = some (sr2h2qcllBody pI))
    (hI : P[pI]? = some sr2h2qcliBody) (hd : d + 1 ≤ lim.depth) :
    Meets lim P pi d [(q.RI : ℤ), q.ST, q.nCh, q.OUT, q.base] q.μ0 q.T
      fun r μ' => r = (q.tot : ℕ) ∧ SegN μ' q.OUT (q.acc q.nCh) ∧
        ∀ a, (a < q.OUT ∨ q.OUT + q.tot ≤ a) → μ' a = q.μ0 a := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcllBody
  have hsw := hok.sw
  have h100 := hok.c100
  have hw := hok.hw
  have hp0 := hok.pre0
  have hsl := q.sum_len hok.hpre hp0 q.nCh le_rfl
  have hst : frame (setLocal [(q.RI : ℤ), q.ST, q.nCh, q.OUT, q.base] 8 ((0 : ℕ) : ℤ)) =
      frame [(q.RI : ℤ), q.ST, q.nCh, q.OUT, q.base, 0, 0, 0, ((q.acc 0).length : ℕ), 0] := by
    funext j
    simp only [frame, setLocal]
    by_cases hj : j < 10
    · interval_cases j <;> simp [acc]
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
  light_set ((0 : ℕ) : ℤ) using Sr2h2qcllP.T
  rw [hst]
  have hloop : Ends lim P d (Stmt.for 5 (v 2) (sr2h2qcllRound pI))
      ⟨frame [(q.RI : ℤ), q.ST, q.nCh, q.OUT, q.base, 0, 0, 0, ((q.acc 0).length : ℕ), 0], q.μ0⟩
      (110 * q.pre q.nCh + 210 * q.nCh + 30)
      (fun σ => q.Inv q.nCh σ) := by
    refine sr2h2qcfkl_forVar (fun j σ => q.Inv j σ ∧ j ≤ q.nCh) q.nCh
      (fun j => 110 * (q.Rs j).length + 200) ?_ ?_ ?_ ?_ (by omega) ?_
    rotate_left 4
    · have h1 : ∑ j ∈ Finset.range q.nCh, ((v 2).cost + (110 * (q.Rs j).length + 200) + 7) =
          110 * ∑ j ∈ Finset.range q.nCh, (q.Rs j).length + q.nCh * ((v 2).cost + 207) := by
        have : ∀ j ∈ Finset.range q.nCh, (v 2).cost + (110 * (q.Rs j).length + 200) + 7 =
            110 * (q.Rs j).length + ((v 2).cost + 207) := fun j _ => by omega
        rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
      rw [hsl] at h1
      simp only [Expr.cost] at h1 ⊢
      omega
    · refine ⟨⟨⟨0, 0, 0, ?_⟩, ?_, fun a _ => rfl⟩, Nat.zero_le _⟩
      · rw [update_frame_setLocal]
        simp only [setLocal]
        exact rfl
      · intro i hi; simp [acc] at hi
    · rintro j σ hj h5 ⟨hIv, hjn⟩
      refine ((q.round P d hok hI hd j hj σ hIv).mono le_rfl ?_)
      rintro σ' ⟨h1, h2⟩
      exact ⟨h1, h2, by omega⟩
    · rintro σ h5 ⟨hIv, -⟩
      exact hIv
    · rintro j σ hj h5 ⟨⟨⟨x6, x7, x9, hl⟩, -⟩, -⟩
      have h2 : σ.loc 2 = (q.nCh : ℤ) := by rw [hl]; simp [frame]
      simp [Expr.Safe, Expr.val, h2]
  light_piece hloop using Sr2h2qcllP.T with σ ⟨⟨x6, x7, x9, hl⟩, hS, hf⟩
  obtain ⟨σl, σm⟩ := σ
  dsimp only at hl hS hf
  subst hl
  light_set (((q.acc q.nCh).length : ℕ) : ℤ) using Sr2h2qcllP.T
  exact ⟨by simp [setLocal]; rfl, hS, hf⟩

end Run
end Sr2h2qcllP
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage F, part K: the tau loop, pure data (`ModSr2Hub2PlanQCoreFRamKTau1`)

Prefix `sr2h2qcfkt`. Everything is read off the *initial memory* `g.μ0` (the inputs are never written).
`Sr2h2qcfkG` holds the base addresses; `rd a` = the natural number at `a`.
For tuple `τ`: rows at `RD0 τ` (6-word records), columns `col τ i`, parameters `PAR[10 τ + k]`
(`6 = BR, 7 = bC, 8 = cap, 9 = nCh`), the items of the bucket sort `itemsT τ` (chunk, row, mass),
the block data `Ds τ c`, the cursors `cur τ` and the lists written by tuple `τ`.
-/

namespace APSPResearch.Modular.SharedRows

structure Sr2h2qcfkG where
  RD : ℕ
  RO : ℕ
  nT : ℕ
  PAR : ℕ
  CW : ℕ
  COFF : ℕ
  CO : ℕ
  CJ : ℕ
  CM : ℕ
  n : ℕ
  nSub : ℕ
  OB : ℕ
  KEYS : ℕ
  PRW : ℕ
  LAY : ℕ
  /-- the array of global RD row indices of the layers (1 word per layer) -/
  LAYI : ℕ
  CNT : ℕ
  SCR : ℕ
  /-- size of the scratch region at `SCR` -/
  SCRsz : ℕ
  /-- capacities (in layers, packed rows, keys) of the three output arrays -/
  LayCap : ℕ
  PrwCap : ℕ
  KeyCap : ℕ
  μ0 : ℕ → ℤ

namespace Sr2h2qcfkG
variable (g : Sr2h2qcfkG)

def rd (a : ℕ) : ℕ := (g.μ0 a).toNat
def ro (τ : ℕ) : ℕ := g.rd (g.RO + τ)
def nR (τ : ℕ) : ℕ := g.ro (τ + 1) - g.ro τ
def RD0 (τ : ℕ) : ℕ := g.RD + 6 * g.ro τ
def lo (τ : ℕ) : ℕ := g.rd (g.COFF + τ)
def len (τ : ℕ) : ℕ := g.rd (g.COFF + (τ + 1)) - g.lo τ
def PA (τ k : ℕ) : ℕ := g.rd (g.PAR + (10 * τ + k))
def BR (τ : ℕ) : ℕ := g.PA τ 6
def bC (τ : ℕ) : ℕ := g.PA τ 7
def cap (τ : ℕ) : ℕ := g.PA τ 8
def nCh (τ : ℕ) : ℕ := g.PA τ 9
def col (τ i : ℕ) : ℕ := g.rd (g.CW + (6 * (g.lo τ + i) + 1))
def colsL (τ : ℕ) : List ℕ := (List.range (g.len τ)).map (g.col τ)
/-- The column chunk of the name `j` (index among the columns, divided by `bC`). -/
def chkF (τ j : ℕ) : ℕ := (g.colsL τ).idxOf j / g.bC τ
def d1 (τ i : ℕ) : ℕ := g.rd (g.RD0 τ + 6 * i + 3)
def d2 (τ i : ℕ) : ℕ := g.rd (g.RD0 τ + 6 * i + 4)
def kr (τ i : ℕ) : ℕ := g.d1 τ i * g.nSub + g.d2 τ i
def coF (k : ℕ) : ℕ := g.rd (g.CO + k)
def cj (p : ℕ) : ℕ := g.rd (g.CJ + p)
def cm (p : ℕ) : ℕ := g.rd (g.CM + p)
def lenR (τ i : ℕ) : ℕ := g.coF (g.kr τ i + 1) - g.coF (g.kr τ i)
/-- The item (chunk, row, mass) of cell `jj` of row `i`. -/
def item (τ i jj : ℕ) : ℕ × ℕ × ℕ :=
  (g.chkF τ (g.cj (g.coF (g.kr τ i) + jj)), i, g.cm (g.coF (g.kr τ i) + jj))
/-- All items of tuple `τ`, row by row. -/
def itemsT (τ : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (g.nR τ)).flatMap fun i => (List.range (g.lenR τ i)).map (g.item τ i)
def nTot (τ : ℕ) : ℕ := (g.itemsT τ).length
def rw (τ i t : ℕ) : ℕ := g.rd (g.RD0 τ + 6 * i + 1 + t)
def tgR (τ i : ℕ) : ℕ := g.rd (g.OB + g.rw τ i 0 * g.nSub + g.rw τ i 1)

/-- The block data of `(τ, c)`. -/
def Ds (τ c : ℕ) : Sr2h2qcfkzD :=
  ⟨((g.itemsT τ).filter fun x => decide (x.1 = c)).map fun x => x.2.1,
   ((g.itemsT τ).filter fun x => decide (x.1 = c)).map fun x => x.2.2,
   g.rw τ, g.tgR τ, g.cap τ, g.BR τ, τ, 2 * c⟩

def nLτ (τ : ℕ) : ℕ := ∑ c ∈ Finset.range (g.nCh τ), (g.Ds τ c).nL
def nCsτ (τ : ℕ) : ℕ := ∑ c ∈ Finset.range (g.nCh τ), (g.Ds τ c).nCs
def nkτ (τ : ℕ) : ℕ := ∑ c ∈ Finset.range (g.nCh τ), 2 * (g.Ds τ c).nk0

/-- The cursors `(lb, pb, kc)` before tuple `τ`. -/
def cur (g : Sr2h2qcfkG) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 0, 0)
  | τ + 1 => ((cur g τ).1 + g.nLτ τ, (cur g τ).2.1 + g.nCsτ τ, (cur g τ).2.2 + g.nkτ τ)

def layT (τ : ℕ) : List ℕ := (List.range (g.nCh τ)).flatMap fun c => (g.Ds τ c).Ly
/-- The `LAYI` words of tuple `τ`: the global RD row of each layer (merged group). -/
def layIT (τ : ℕ) : List ℕ :=
  (List.range (g.nCh τ)).flatMap fun c => (sr2h2qclDD (g.Ds τ c).Rs).map fun i => g.ro τ + i
def prwT (τ lb : ℕ) : List ℕ :=
  (List.range (g.nCh τ)).flatMap fun c =>
    (g.Ds τ c).Prw (lb + ∑ c' ∈ Finset.range c, (g.Ds τ c').nL)
def keyT (τ pb : ℕ) : List ℕ :=
  (List.range (g.nCh τ)).flatMap fun c =>
    (g.Ds τ c).K6 (pb + ∑ c' ∈ Finset.range c, (g.Ds τ c').nCs)

/-- The three output lists of all tuples `< t`. -/
def layG (t : ℕ) : List ℕ := (List.range t).flatMap g.layT
def layIG (t : ℕ) : List ℕ := (List.range t).flatMap g.layIT
def prwG (t : ℕ) : List ℕ := (List.range t).flatMap fun τ => g.prwT τ (g.cur τ).1
def keyG (t : ℕ) : List ℕ := (List.range t).flatMap fun τ => g.keyT τ (g.cur τ).2.1

theorem layG_succ (t : ℕ) : g.layG (t + 1) = g.layG t ++ g.layT t := by simp [layG, List.range_succ]
theorem layIG_succ (t : ℕ) : g.layIG (t + 1) = g.layIG t ++ g.layIT t := by simp [layIG, List.range_succ]
theorem prwG_succ (t : ℕ) : g.prwG (t + 1) = g.prwG t ++ g.prwT t (g.cur t).1 := by
  simp [prwG, List.range_succ]
theorem keyG_succ (t : ℕ) : g.keyG (t + 1) = g.keyG t ++ g.keyT t (g.cur t).2.1 := by
  simp [keyG, List.range_succ]

theorem nTot_eq (τ : ℕ) : g.nTot τ = ∑ i ∈ Finset.range (g.nR τ), g.lenR τ i := by
  unfold nTot itemsT
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_range]
  rfl

end Sr2h2qcfkG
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
# Hub planner core, stage F, part K: the tau loop, the cell total (`ModSr2Hub2PlanQCoreFRamKTau2`)

Prefix `sr2h2qcfkt`. `sr2h2qcfktnBody`: args `[0 RD0, 1 nR, 2 CO, 3 nSub]`, locals `4 i, 5 key, 6 acc`.
Returns `r = sum_i (CO[key_i + 1] - CO[key_i])` (the total number of cells of the rows), memory unchanged.
Time `60 nR + 40`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

def sr2h2qcfktnBody : Stmt :=
  .set 6 (k 0) ;;
  Stmt.for 4 (v 1)
    (.set 5 (M (v 0 +' v 4 *' k 6 +' k 3) *' v 3 +' M (v 0 +' v 4 *' k 6 +' k 4)) ;;
      .set 6 (v 6 +' (M (v 2 +' v 5 +' k 1) -' M (v 2 +' v 5)))) ;;
  .set 0 (v 6)

section Run
variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem sr2h2qcfktn_meets {RD0 nR CO nSub : ℕ} (d1 d2 coF : ℕ → ℕ) {μ : ℕ → ℤ} {pi : ℕ}
    (hp : P[pi]? = some sr2h2qcfktnBody) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hd1 : ∀ i < nR, μ (RD0 + 6 * i + 3) = (d1 i : ℕ))
    (hd2 : ∀ i < nR, μ (RD0 + 6 * i + 4) = (d2 i : ℕ))
    (hc0 : ∀ i < nR, μ (CO + (d1 i * nSub + d2 i)) = (coF (d1 i * nSub + d2 i) : ℕ))
    (hc1 : ∀ i < nR, μ (CO + (d1 i * nSub + d2 i) + 1) = (coF (d1 i * nSub + d2 i + 1) : ℕ))
    (hmono : ∀ i < nR, coF (d1 i * nSub + d2 i) ≤ coF (d1 i * nSub + d2 i + 1))
    (hspR : ∀ i < nR, RD0 + 6 * i + 4 < lim.space)
    (hspC : ∀ i < nR, CO + (d1 i * nSub + d2 i) + 1 < lim.space)
    (hk : ∀ i < nR, ((d1 i + d2 i + d1 i * nSub + coF (d1 i * nSub + d2 i) +
      coF (d1 i * nSub + d2 i + 1) + 10 : ℕ) : ℤ) ≤ lim.word)
    (hsum : ((nR + nSub + ∑ i ∈ Finset.range nR,
      (coF (d1 i * nSub + d2 i + 1) - coF (d1 i * nSub + d2 i)) + 10 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P pi d [(RD0 : ℤ), nR, CO, nSub] μ (60 * nR + 40) fun r μ' =>
      r = ((∑ i ∈ Finset.range nR, (coF (d1 i * nSub + d2 i + 1) - coF (d1 i * nSub + d2 i)) : ℕ) : ℤ) ∧
        μ' = μ := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcfktnBody
  have hst : frame (setLocal [(RD0 : ℤ), nR, CO, nSub] 6 ((0 : ℕ) : ℤ)) =
      frame [(RD0 : ℤ), nR, CO, nSub, 0, 0, 0] := by
    funext j
    simp only [frame, setLocal]
    by_cases hj : j < 7
    · interval_cases j <;> simp
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
  have hnR : (nR : ℤ) ≤ lim.word := by
    have := hsum; push_cast at this; omega
  light_set ((0 : ℕ) : ℤ)
  rw [hst]
  have hloop : Ends lim P d (Stmt.for 4 (v 1)
      (.set 5 (M (v 0 +' v 4 *' k 6 +' k 3) *' v 3 +' M (v 0 +' v 4 *' k 6 +' k 4)) ;;
        .set 6 (v 6 +' (M (v 2 +' v 5 +' k 1) -' M (v 2 +' v 5)))))
      ⟨frame [(RD0 : ℤ), nR, CO, nSub, 0, 0, 0], μ⟩ (60 * nR + 30)
      (fun σ => (∃ k5 : ℤ, σ.loc = frame [(RD0 : ℤ), nR, CO, nSub, nR, k5,
          ((∑ i ∈ Finset.range nR, (coF (d1 i * nSub + d2 i + 1) - coF (d1 i * nSub + d2 i)) : ℕ) : ℤ)]) ∧
        σ.mem = μ) := by
    refine sr2h2qcfkl_forVar (fun j σ => (∃ k5 : ℤ, σ.loc = frame [(RD0 : ℤ), nR, CO, nSub, j, k5,
          ((∑ i ∈ Finset.range j, (coF (d1 i * nSub + d2 i + 1) - coF (d1 i * nSub + d2 i)) : ℕ) : ℤ)]) ∧
        σ.mem = μ) nR (fun _ => 50) ?_ ?_ ?_ ?_ (by omega) ?_
    rotate_left 4
    · simp only [Expr.cost]
      simp
      omega
    · refine ⟨⟨0, ?_⟩, rfl⟩
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
      funext j
      simp only [frame, Function.update_apply]
      by_cases hj : j = 4
      · subst hj; simp
      · by_cases hj2 : j < 7
        · interval_cases j <;> simp_all
        · rw [if_neg hj, List.getD_eq_default _ _ (by simp; omega)]
    · rintro j σ hj h4 ⟨⟨k5, hl⟩, hm⟩
      obtain ⟨σl, σm⟩ := σ
      dsimp only at hl hm
      subst hl hm
      have a1 := hd1 j hj
      have a2 := hd2 j hj
      have a3 := hc0 j hj
      have a4 := hc1 j hj
      have a5 := hmono j hj
      have a6 := hspR j hj
      have a7 := hspC j hj
      have a8 := hk j hj
      have r1 : σm (((RD0 : ℤ) + (j : ℤ) * 6 + 3).toNat) = (d1 j : ℕ) := by
        rw [show ((RD0 : ℤ) + (j : ℤ) * 6 + 3).toNat = RD0 + 6 * j + 3 by omega]; exact a1
      have r2 : σm (((RD0 : ℤ) + (j : ℤ) * 6 + 4).toNat) = (d2 j : ℕ) := by
        rw [show ((RD0 : ℤ) + (j : ℤ) * 6 + 4).toNat = RD0 + 6 * j + 4 by omega]; exact a2
      have hkk : (((d1 j : ℕ) : ℤ) * nSub + ((d2 j : ℕ) : ℤ)) = ((d1 j * nSub + d2 j : ℕ) : ℤ) := by
        push_cast; ring
      have hp0 : (0 : ℤ) ≤ ((d1 j : ℕ) : ℤ) * nSub := by positivity
      have a11 := hsum
      light_set ((d1 j * nSub + d2 j : ℕ) : ℤ) using r1, r2
      have a9 : ∑ i ∈ Finset.range (j + 1), (coF (d1 i * nSub + d2 i + 1) - coF (d1 i * nSub + d2 i)) ≤
          ∑ i ∈ Finset.range nR, (coF (d1 i * nSub + d2 i + 1) - coF (d1 i * nSub + d2 i)) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      have a10 : ∑ i ∈ Finset.range (j + 1), (coF (d1 i * nSub + d2 i + 1) - coF (d1 i * nSub + d2 i)) =
          ∑ i ∈ Finset.range j, (coF (d1 i * nSub + d2 i + 1) - coF (d1 i * nSub + d2 i)) +
            (coF (d1 j * nSub + d2 j + 1) - coF (d1 j * nSub + d2 j)) := Finset.sum_range_succ _ _
      have r3 : σm (((CO : ℤ) + ((d1 j * nSub + d2 j : ℕ) : ℤ)).toNat) = (coF (d1 j * nSub + d2 j) : ℕ) := by
        rw [show ((CO : ℤ) + ((d1 j * nSub + d2 j : ℕ) : ℤ)).toNat = CO + (d1 j * nSub + d2 j) by omega]; exact a3
      have r4 : σm (((CO : ℤ) + ((d1 j * nSub + d2 j : ℕ) : ℤ) + 1).toNat) =
          (coF (d1 j * nSub + d2 j + 1) : ℕ) := by
        rw [show ((CO : ℤ) + ((d1 j * nSub + d2 j : ℕ) : ℤ) + 1).toNat = CO + (d1 j * nSub + d2 j) + 1 by omega]
        exact a4
      have r3b := r3
      have r4b := r4
      push_cast at r3b r4b
      have a12 : ((∑ i ∈ Finset.range j, (coF (d1 i * nSub + d2 i + 1) - coF (d1 i * nSub + d2 i)) : ℕ) : ℤ) =
          ∑ i ∈ Finset.range j, ((coF (d1 i * nSub + d2 i + 1) - coF (d1 i * nSub + d2 i) : ℕ) : ℤ) :=
        Nat.cast_sum _ _
      have a13 : ((∑ i ∈ Finset.range (j + 1), (coF (d1 i * nSub + d2 i + 1) - coF (d1 i * nSub + d2 i)) : ℕ) : ℤ) =
          ∑ i ∈ Finset.range (j + 1), ((coF (d1 i * nSub + d2 i + 1) - coF (d1 i * nSub + d2 i) : ℕ) : ℤ) :=
        Nat.cast_sum _ _
      have a14 : ∑ i ∈ Finset.range (j + 1), ((coF (d1 i * nSub + d2 i + 1) - coF (d1 i * nSub + d2 i) : ℕ) : ℤ) =
          ∑ i ∈ Finset.range j, ((coF (d1 i * nSub + d2 i + 1) - coF (d1 i * nSub + d2 i) : ℕ) : ℤ) +
            ((coF (d1 j * nSub + d2 j + 1) - coF (d1 j * nSub + d2 j) : ℕ) : ℤ) := Finset.sum_range_succ _ _
      have hdf : ((coF (d1 j * nSub + d2 j + 1) : ℕ) : ℤ) - ((coF (d1 j * nSub + d2 j) : ℕ) : ℤ) =
          ((coF (d1 j * nSub + d2 j + 1) - coF (d1 j * nSub + d2 j) : ℕ) : ℤ) := by
        rw [Nat.cast_sub a5]
      light_set ((∑ i ∈ Finset.range (j + 1), (coF (d1 i * nSub + d2 i + 1) - coF (d1 i * nSub + d2 i)) : ℕ) : ℤ)
        using r3, r4, r3b, r4b, hdf, a10, a12, a13, a14
      refine ⟨by simp [frame, setLocal], ⟨((d1 j * nSub + d2 j : ℕ) : ℤ), ?_⟩, rfl⟩
      rw [update_frame_setLocal]
      simp [setLocal]
    · rintro σ h4 ⟨hl, hm⟩
      exact ⟨hl, hm⟩
    · rintro j σ hj h4 ⟨⟨k5, hl⟩, hm⟩
      have h1 : σ.loc 1 = (nR : ℤ) := by rw [hl]; simp [frame]
      simp [Expr.Safe, Expr.val, h1]
  light_piece hloop with σ ⟨⟨k5, hl⟩, hm⟩
  obtain ⟨σl, σm⟩ := σ
  dsimp only at hl hm
  subst hl hm
  light_set ((∑ i ∈ Finset.range nR, (coF (d1 i * nSub + d2 i + 1) - coF (d1 i * nSub + d2 i)) : ℕ) : ℤ)
  exact ⟨by simp [frame, setLocal], rfl⟩

end Run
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
# Hub planner core, stage F, part K, stage C/F: counting sort of a stream (`ModSr2Hub2PlanQCoreFRamKCMath`)

Prefix `sr2h2qcfc`. Generic counting sort math. Items `t < T` with `E t = (key, payload1, payload2)`;
`Cl t k` = the items below `t` of key `k`, `Cnt` its length, `Pre k` = the number of items of the
keys below `k` (among all `T` items).
-/

namespace APSPResearch.Modular.SharedRows

variable (E : ℕ → ℕ × ℕ × ℕ)

/-- The items below `t` of key `k`. -/
def sr2h2qcfcCl (t k : ℕ) : List ℕ := (List.range t).filter fun q => decide ((E q).1 = k)

/-- Its length. -/
def sr2h2qcfcCnt (t k : ℕ) : ℕ := (sr2h2qcfcCl E t k).length

/-- The offsets. -/
def sr2h2qcfcPre (T k : ℕ) : ℕ := ∑ i ∈ Finset.range k, sr2h2qcfcCnt E T i

theorem sr2h2qcfc_cl_succ (t k : ℕ) :
    sr2h2qcfcCl E (t + 1) k = sr2h2qcfcCl E t k ++ (if (E t).1 = k then [t] else []) := by
  unfold sr2h2qcfcCl
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases h : (E t).1 = k <;> simp [h]

theorem sr2h2qcfc_cnt_succ (t k : ℕ) :
    sr2h2qcfcCnt E (t + 1) k = sr2h2qcfcCnt E t k + (if (E t).1 = k then 1 else 0) := by
  unfold sr2h2qcfcCnt
  rw [sr2h2qcfc_cl_succ, List.length_append]
  split_ifs <;> simp

theorem sr2h2qcfc_cnt_zero (k : ℕ) : sr2h2qcfcCnt E 0 k = 0 := by
  simp [sr2h2qcfcCnt, sr2h2qcfcCl]

theorem sr2h2qcfc_cnt_mono {t N : ℕ} (h : t ≤ N) (k : ℕ) :
    sr2h2qcfcCnt E t k ≤ sr2h2qcfcCnt E N k := by
  induction N, h using Nat.le_induction with
  | base => exact le_rfl
  | succ N _ ih => rw [sr2h2qcfc_cnt_succ]; omega

theorem sr2h2qcfc_cnt_lt {t N : ℕ} (h : t < N) (k : ℕ) (hs : (E t).1 = k) :
    sr2h2qcfcCnt E t k < sr2h2qcfcCnt E N k := by
  have h1 := sr2h2qcfc_cnt_mono E (Nat.succ_le_of_lt h) k
  rw [sr2h2qcfc_cnt_succ, if_pos hs] at h1
  omega

theorem sr2h2qcfc_cnt_le (t k : ℕ) : sr2h2qcfcCnt E t k ≤ t :=
  (List.length_filter_le _ _).trans (by simp)

theorem sr2h2qcfc_pre_succ (T k : ℕ) :
    sr2h2qcfcPre E T (k + 1) = sr2h2qcfcPre E T k + sr2h2qcfcCnt E T k := by
  simp [sr2h2qcfcPre, Finset.sum_range_succ]


theorem sr2h2qcfc_pre_mono (T : ℕ) {k k' : ℕ} (h : k ≤ k') :
    sr2h2qcfcPre E T k ≤ sr2h2qcfcPre E T k' :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem sr2h2qcfc_sum_le (K t : ℕ) : ∑ i ∈ Finset.range K, sr2h2qcfcCnt E t i ≤ t := by
  induction t with
  | zero => simp [sr2h2qcfc_cnt_zero]
  | succ t ih =>
    have e : ∀ i, sr2h2qcfcCnt E (t + 1) i = sr2h2qcfcCnt E t i + (if (E t).1 = i then 1 else 0) :=
      fun i => sr2h2qcfc_cnt_succ E t i
    simp only [e, Finset.sum_add_distrib]
    have h2 : ∑ i ∈ Finset.range K, (if (E t).1 = i then 1 else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq]
      split_ifs <;> omega
    omega

theorem sr2h2qcfc_pre_le (K T : ℕ) : sr2h2qcfcPre E T K ≤ T := sr2h2qcfc_sum_le E K T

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
# Hub planner core, stage F, part K, stage C/F: the fill invariant (`ModSr2Hub2PlanQCoreFRamKCSteps`)

Prefix `sr2h2qcfc`. Memory model of the counting sort: start array `ST[0..nK]`, cursor `PS[0..nK)`,
payload arrays `A1`, `A2` (`T` words each). `FillI t`: the first `t` items are placed.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Layout and data of a counting sort of `T` items into `nK` keys. -/
structure Sr2h2qcfcP (lim : Limits) where
  ST : ℕ
  A1 : ℕ
  A2 : ℕ
  PS : ℕ
  nK : ℕ
  T : ℕ
  E : ℕ → ℕ × ℕ × ℕ
  μ0 : ℕ → ℤ

namespace Sr2h2qcfcP
variable {lim : Limits} (q : Sr2h2qcfcP lim)

def Out (a : ℕ) : Prop :=
  (q.ST ≤ a ∧ a < q.ST + q.nK + 1) ∨ (q.PS ≤ a ∧ a < q.PS + q.nK) ∨
    (q.A1 ≤ a ∧ a < q.A1 + q.T) ∨ (q.A2 ≤ a ∧ a < q.A2 + q.T)

/-- The layout facts. -/
structure Lay : Prop where
  spST : q.ST + q.nK + 1 ≤ lim.space
  spPS : q.PS + q.nK ≤ lim.space
  spA1 : q.A1 + q.T ≤ lim.space
  spA2 : q.A2 + q.T ≤ lim.space
  dSP : q.ST + q.nK + 1 ≤ q.PS ∨ q.PS + q.nK ≤ q.ST
  dS1 : q.ST + q.nK + 1 ≤ q.A1 ∨ q.A1 + q.T ≤ q.ST
  dS2 : q.ST + q.nK + 1 ≤ q.A2 ∨ q.A2 + q.T ≤ q.ST
  dP1 : q.PS + q.nK ≤ q.A1 ∨ q.A1 + q.T ≤ q.PS
  dP2 : q.PS + q.nK ≤ q.A2 ∨ q.A2 + q.T ≤ q.PS
  d12 : q.A1 + q.T ≤ q.A2 ∨ q.A2 + q.T ≤ q.A1

/-- The offsets. -/
def pre (k : ℕ) : ℕ := sr2h2qcfcPre q.E q.T k

theorem pre_succ (k : ℕ) : q.pre (k + 1) = q.pre k + sr2h2qcfcCnt q.E q.T k :=
  sr2h2qcfc_pre_succ q.E q.T k

/-- Memory outside the output regions is the initial one. -/
def Fr (μ : ℕ → ℤ) : Prop := ∀ a, ¬ q.Out a → μ a = q.μ0 a

theorem Fr.upd {q : Sr2h2qcfcP lim} {μ : ℕ → ℤ} (h : q.Fr μ) {a : ℕ} (ha : q.Out a) (x : ℤ) :
    q.Fr (Function.update μ a x) := by
  intro b hb
  rw [Function.update_of_ne (by rintro rfl; exact hb ha)]
  exact h b hb

/-- The fill invariant after `t` items. -/
def FillI (t : ℕ) (μ : ℕ → ℤ) : Prop :=
  q.Fr μ ∧ (∀ i ≤ q.nK, μ (q.ST + i) = (q.pre i : ℕ)) ∧
    (∀ k < q.nK, μ (q.PS + k) = ((q.pre k + sr2h2qcfcCnt q.E t k : ℕ) : ℤ)) ∧
    (∀ k < q.nK, SegN μ (q.A1 + q.pre k) ((sr2h2qcfcCl q.E t k).map fun x => (q.E x).2.1)) ∧
    (∀ k < q.nK, SegN μ (q.A2 + q.pre k) ((sr2h2qcfcCl q.E t k).map fun x => (q.E x).2.2))

end Sr2h2qcfcP

theorem sr2h2qcfc_segN_upd {μ : ℕ → ℤ} {a w : ℕ} {l : List ℕ} (h : SegN μ a l) (x : ℤ)
    (hw : ∀ i < l.length, a + i ≠ w) : SegN (Function.update μ w x) a l := by
  intro i hi
  have hi' : i < l.length := by simpa using hi
  rw [Function.update_of_ne (hw i hi')]
  exact h i hi

section Step
variable {lim : Limits}

theorem sr2h2qcfc_pre_room (q : Sr2h2qcfcP lim) {t key : ℕ} (hlt : t < q.T)
    (hs : (q.E t).1 = key) (hkn : key < q.nK) :
    (∀ k < key, q.pre k + sr2h2qcfcCnt q.E q.T k ≤ q.pre key) ∧
    (∀ k, key < k → k < q.nK → q.pre key + sr2h2qcfcCnt q.E t key < q.pre k) ∧
    q.pre key + sr2h2qcfcCnt q.E t key < q.T := by
  have hcl := sr2h2qcfc_cnt_lt q.E hlt key hs
  have hsucc := q.pre_succ key
  refine ⟨fun k hk => ?_, fun k hk1 hk2 => ?_, ?_⟩
  · have h2 := q.pre_succ k
    have h3 := sr2h2qcfc_pre_mono q.E q.T (show k + 1 ≤ key by omega)
    change q.pre (k + 1) ≤ q.pre key at h3
    omega
  · have h3 := sr2h2qcfc_pre_mono q.E q.T (show key + 1 ≤ k by omega)
    change q.pre (key + 1) ≤ q.pre k at h3
    omega
  · have h3 := sr2h2qcfc_pre_mono q.E q.T (show key + 1 ≤ q.nK by omega)
    change q.pre (key + 1) ≤ q.pre q.nK at h3
    have h4 := sr2h2qcfc_pre_le q.E q.nK q.T
    change q.pre q.nK ≤ q.T at h4
    omega

set_option maxHeartbeats 8000000 in
/-- **The step of the counting sort** (item `t`, key `key`). -/
theorem sr2h2qcfc_fill_step (q : Sr2h2qcfcP lim) (hl : q.Lay) {t key : ℕ} (hlt : t < q.T)
    (hs : (q.E t).1 = key) (hkn : key < q.nK) {μ : ℕ → ℤ} (hI : q.FillI t μ) :
    q.FillI (t + 1) (Function.update (Function.update (Function.update μ (q.PS + key)
      ((q.pre key + sr2h2qcfcCnt q.E t key + 1 : ℕ) : ℤ))
      (q.A1 + (q.pre key + sr2h2qcfcCnt q.E t key)) (((q.E t).2.1 : ℕ) : ℤ))
      (q.A2 + (q.pre key + sr2h2qcfcCnt q.E t key)) (((q.E t).2.2 : ℕ) : ℤ)) := by
  obtain ⟨hF, hCO, hPOS, hCJ, hCM⟩ := hI
  obtain ⟨hlo, hhi, hpN⟩ := sr2h2qcfc_pre_room q hlt hs hkn
  obtain ⟨spST, spPS, spA1, spA2, dSP, dS1, dS2, dP1, dP2, d12⟩ := hl
  generalize hp : q.pre key + sr2h2qcfcCnt q.E t key = p at *
  have hlen : ∀ k, ((sr2h2qcfcCl q.E t k).map fun x => (q.E x).2.1).length =
      sr2h2qcfcCnt q.E t k := fun k => by simp [sr2h2qcfcCnt]
  have hlen' : ∀ k, ((sr2h2qcfcCl q.E t k).map fun x => (q.E x).2.2).length =
      sr2h2qcfcCnt q.E t k := fun k => by simp [sr2h2qcfcCnt]
  have hcl : ∀ k, sr2h2qcfcCl q.E (t + 1) k =
      sr2h2qcfcCl q.E t k ++ (if k = key then [t] else []) := by
    intro k
    rw [sr2h2qcfc_cl_succ]
    by_cases hk : k = key
    · rw [if_pos hk, if_pos (by rw [hs, hk])]
    · rw [if_neg hk, if_neg (by rw [hs]; exact fun h => hk h.symm)]
  have hcn : ∀ k, sr2h2qcfcCnt q.E (t + 1) k =
      sr2h2qcfcCnt q.E t k + (if k = key then 1 else 0) := by
    intro k
    unfold sr2h2qcfcCnt
    rw [hcl]; split_ifs <;> simp
  have hprek : ∀ k < q.nK, q.pre k + sr2h2qcfcCnt q.E t k ≤ q.T := by
    intro k hk
    have h1 := sr2h2qcfc_cnt_mono q.E (Nat.le_of_lt hlt) k
    have h2 := q.pre_succ k
    have h3 := sr2h2qcfc_pre_mono q.E q.T (show k + 1 ≤ q.nK by omega)
    change q.pre (k + 1) ≤ q.pre q.nK at h3
    have h4 := sr2h2qcfc_pre_le q.E q.nK q.T
    change q.pre q.nK ≤ q.T at h4
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ((hF.upd (Or.inr (Or.inl ⟨by omega, by omega⟩)) _).upd
      (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))) _).upd
      (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))) _
  · intro i hi
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact hCO i hi
  · intro k hk
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    by_cases hkk : k = key
    · subst hkk
      rw [Function.update_self, hcn, if_pos rfl]
      push_cast; omega
    · rw [Function.update_of_ne (by omega), hPOS k hk, hcn, if_neg hkk]
      simp
  · intro k hk
    rw [hcl k, List.map_append]
    have s0 := hCJ k hk
    have hk1 := hprek k hk
    by_cases hkk : k = key
    · subst hkk
      rw [if_pos rfl, List.map_singleton]
      have s1 := sr2h2qcfc_segN_upd s0 (((p + 1 : ℕ) : ℤ))
        (w := q.PS + k) (fun i hi => by rw [hlen] at hi; omega)
      have s2 := s1.snoc (q.E t).2.1
      rw [hlen, show q.A1 + q.pre k + sr2h2qcfcCnt q.E t k = q.A1 + p by omega] at s2
      exact sr2h2qcfc_segN_upd s2 _ (w := q.A2 + p) (fun i hi => by
        simp only [List.length_append, hlen, List.length_singleton] at hi; omega)
    · rw [if_neg hkk, List.map_nil, List.append_nil]
      have h1 : q.pre k + sr2h2qcfcCnt q.E t k ≤ p ∨ p < q.pre k := by
        rcases Nat.lt_or_gt_of_ne hkk with h | h
        · left; have := hlo k h
          have := sr2h2qcfc_cnt_mono q.E (Nat.le_of_lt hlt) k; omega
        · right; exact hhi k h hk
      refine sr2h2qcfc_segN_upd (sr2h2qcfc_segN_upd (sr2h2qcfc_segN_upd s0 _
        (w := q.PS + key) (fun i hi => by rw [hlen] at hi; omega)) _ (w := q.A1 + p)
        (fun i hi => by rw [hlen] at hi; omega)) _ (w := q.A2 + p)
        (fun i hi => by rw [hlen] at hi; omega)
  · intro k hk
    rw [hcl k, List.map_append]
    have s0 := hCM k hk
    have hk1 := hprek k hk
    by_cases hkk : k = key
    · subst hkk
      rw [if_pos rfl, List.map_singleton]
      have s1 := sr2h2qcfc_segN_upd s0 (((p + 1 : ℕ) : ℤ))
        (w := q.PS + k) (fun i hi => by rw [hlen'] at hi; omega)
      have s2 := sr2h2qcfc_segN_upd s1 (((q.E t).2.1 : ℕ) : ℤ) (w := q.A1 + p)
        (fun i hi => by rw [hlen'] at hi; omega)
      have s3 := s2.snoc (q.E t).2.2
      rw [hlen', show q.A2 + q.pre k + sr2h2qcfcCnt q.E t k = q.A2 + p by omega] at s3
      exact s3
    · rw [if_neg hkk, List.map_nil, List.append_nil]
      have h1 : q.pre k + sr2h2qcfcCnt q.E t k ≤ p ∨ p < q.pre k := by
        rcases Nat.lt_or_gt_of_ne hkk with h | h
        · left; have := hlo k h
          have := sr2h2qcfc_cnt_mono q.E (Nat.le_of_lt hlt) k; omega
        · right; exact hhi k h hk
      refine sr2h2qcfc_segN_upd (sr2h2qcfc_segN_upd (sr2h2qcfc_segN_upd s0 _
        (w := q.PS + key) (fun i hi => by rw [hlen'] at hi; omega)) _ (w := q.A1 + p)
        (fun i hi => by rw [hlen'] at hi; omega)) _ (w := q.A2 + p)
        (fun i hi => by rw [hlen'] at hi; omega)

end Step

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
# Hub planner core, stage F, part K, stage C/F: the row-cell loop (`ModSr2Hub2PlanQCoreFRamKCLoop`)

Prefix `sr2h2qcfcrc`. `for i < v 1 (local 12): setup ;; for jj (local 16) < v 15: body` where `setup`
computes the row's `key` (local 13), start `s` (14) and length `len` (15) and `body` handles the cell
`s + jj`. The invariant counts the cells handled so far (`off i + jj`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The twelve arguments. -/
structure Sr2h2qcfcrcA where
  a0 : ℤ
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  a4 : ℤ
  a5 : ℤ
  a6 : ℤ
  a7 : ℤ
  a8 : ℤ
  a9 : ℤ
  a10 : ℤ
  a11 : ℤ

/-- The locals: arguments, `i, key, s, len, jj`, three scratch. -/
def sr2h2qcfcrcL (a : Sr2h2qcfcrcA) (i key s ln jj x17 x18 x19 : ℤ) : List ℤ :=
  [a.a0, a.a1, a.a2, a.a3, a.a4, a.a5, a.a6, a.a7, a.a8, a.a9, a.a10, a.a11, i, key, s, ln, jj,
    x17, x18, x19]

/-- The number of cells of the first `i` rows. -/
def sr2h2qcfcrcOff (len : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ Finset.range i, len j

/-- The time. -/
def sr2h2qcfcrcT (nR : ℕ) (len : ℕ → ℕ) (b bs : ℕ) : ℕ :=
  ∑ i ∈ Finset.range nR, (bs + len i * (b + 8) + 14) + 6

section Run
variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
/-- **The row-cell loop.** -/
theorem sr2h2qcfcrc_loop (a : Sr2h2qcfcrcA) {nR : ℕ} (hnR : (a.a1 = nR)) (hw : (nR : ℤ) ≤ lim.word)
    {setup body : Stmt} {b bs : ℕ} (len : ℕ → ℕ) (hlen : ∀ i < nR, (len i : ℤ) ≤ lim.word)
    (Q : ℕ → (ℕ → ℤ) → Prop) (Rk : ℕ → ℕ → ℕ → Prop)
    (hsetup : ∀ i < nR, ∀ (x13 x14 x15 x16 x17 x18 x19 : ℤ) (μ : ℕ → ℤ),
      Q (sr2h2qcfcrcOff len i) μ →
      Ends lim P d setup ⟨frame (sr2h2qcfcrcL a i x13 x14 x15 x16 x17 x18 x19), μ⟩ bs
        fun σ' => ∃ key s : ℕ, σ'.loc = frame (sr2h2qcfcrcL a i key s (len i) x16 x17 x18 x19) ∧
          σ'.mem = μ ∧ Rk i key s)
    (hround : ∀ i < nR, ∀ (key s jj : ℕ) (x17 x18 x19 : ℤ) (μ : ℕ → ℤ), Rk i key s → jj < len i →
      Q (sr2h2qcfcrcOff len i + jj) μ →
      Ends lim P d body ⟨frame (sr2h2qcfcrcL a i key s (len i) jj x17 x18 x19), μ⟩ b
        fun σ' => ∃ y17 y18 y19 : ℤ,
          σ'.loc = frame (sr2h2qcfcrcL a i key s (len i) jj y17 y18 y19) ∧
            Q (sr2h2qcfcrcOff len i + jj + 1) σ'.mem)
    (x12 x13 x14 x15 x16 x17 x18 x19 : ℤ) (μ : ℕ → ℤ) (h0 : Q 0 μ) :
    Ends lim P d (Stmt.for 12 (v 1) (setup ;; Stmt.for 16 (v 15) body))
      ⟨frame (sr2h2qcfcrcL a x12 x13 x14 x15 x16 x17 x18 x19), μ⟩ (sr2h2qcfcrcT nR len b bs)
      fun σ' => ∃ y13 y14 y15 y16 y17 y18 y19 : ℤ,
        σ'.loc = frame (sr2h2qcfcrcL a nR y13 y14 y15 y16 y17 y18 y19) ∧
          Q (sr2h2qcfcrcOff len nR) σ'.mem := by
  have h1 : ∀ (σ : State) (i key s ln jj x17 x18 x19 : ℤ),
      σ.loc = frame (sr2h2qcfcrcL a i key s ln jj x17 x18 x19) →
        (v 1).Safe lim σ ∧ (v 1).val σ = nR := by
    intro σ i key s ln jj x17 x18 x19 hl
    simp [Expr.Safe, Expr.val, hl, sr2h2qcfcrcL, frame, hnR]
  have hoff : ∀ i, sr2h2qcfcrcOff len (i + 1) = sr2h2qcfcrcOff len i + len i := fun i => by
    simp [sr2h2qcfcrcOff, Finset.sum_range_succ]
  refine sr2h2qcfkl_forVar (fun i σ => ∃ x13 x14 x15 x16 x17 x18 x19 : ℤ,
      σ.loc = frame (sr2h2qcfcrcL a i x13 x14 x15 x16 x17 x18 x19) ∧
        Q (sr2h2qcfcrcOff len i) σ.mem) nR (fun i => bs + len i * (b + 8) + 6) ?_ ?_ ?_ ?_ hw ?_
  rotate_left 4
  · have e : ∑ i ∈ Finset.range nR, ((v 1).cost + (bs + len i * (b + 8) + 6) + 7) =
        ∑ i ∈ Finset.range nR, (bs + len i * (b + 8) + 14) :=
      Finset.sum_congr rfl fun i _ => by simp [Expr.cost]; ring
    rw [e]
    simp [Expr.cost, sr2h2qcfcrcT]
  · refine ⟨x13, x14, x15, x16, x17, x18, x19, ?_, by simpa [sr2h2qcfcrcOff] using h0⟩
    rw [update_frame_setLocal]
    simp [sr2h2qcfcrcL, setLocal]
  · rintro i σ hi h12 ⟨x13', x14', x15', x16', x17', x18', x19', hl, hQ⟩
    obtain ⟨σl, σm⟩ := σ
    dsimp only at hl hQ h12
    subst hl
    refine Ends.seq bs (len i * (b + 8) + 6) ((hsetup i hi _ _ _ _ _ _ _ σm hQ).mono le_rfl ?_) (by omega)
    rintro σ' ⟨key, s, hl2, hm2, hR⟩
    obtain ⟨σl2, σm2⟩ := σ'
    dsimp only at hl2 hm2
    subst hl2 hm2
    have hin : Ends lim P d (Stmt.for 16 (v 15) body)
        ⟨frame (sr2h2qcfcrcL a i key s (len i) x16' x17' x18' x19'), σm2⟩ (len i * (b + 8) + 6)
        (fun σ => ∃ y17 y18 y19 : ℤ,
          σ.loc = frame (sr2h2qcfcrcL a i key s (len i) (len i) y17 y18 y19) ∧
            Q (sr2h2qcfcrcOff len i + len i) σ.mem) := by
      refine sr2h2qcfkl_forVar (fun jj σ => ∃ y17 y18 y19 : ℤ,
        σ.loc = frame (sr2h2qcfcrcL a i key s (len i) jj y17 y18 y19) ∧
          Q (sr2h2qcfcrcOff len i + jj) σ.mem) (len i) (fun _ => b) ?_ ?_ ?_ ?_ (hlen i hi) ?_
      rotate_left 4
      · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
        nlinarith
      · refine ⟨x17', x18', x19', ?_, by simpa using hQ⟩
        rw [update_frame_setLocal]
        simp [sr2h2qcfcrcL, setLocal]
      · rintro jj σ hj h16 ⟨z17, z18, z19, hl3, hQ3⟩
        obtain ⟨σl3, σm3⟩ := σ
        dsimp only at hl3 hQ3 h16
        subst hl3
        refine (hround i hi key s jj z17 z18 z19 σm3 hR hj hQ3).mono le_rfl ?_
        rintro σ' ⟨w17, w18, w19, hl4, hQ4⟩
        refine ⟨by rw [hl4]; simp [sr2h2qcfcrcL, frame], w17, w18, w19, ?_, hQ4⟩
        rw [hl4, update_frame_setLocal]
        simp [sr2h2qcfcrcL, setLocal]
      · rintro σ h16 ⟨z17, z18, z19, hl3, hQ3⟩
        exact ⟨z17, z18, z19, hl3, hQ3⟩
      · rintro jj σ hj h16 ⟨z17, z18, z19, hl3, hQ3⟩
        simp [Expr.Safe, Expr.val, hl3, sr2h2qcfcrcL, frame]
    refine hin.mono le_rfl ?_
    rintro σ' ⟨w17, w18, w19, hl4, hQ4⟩
    refine ⟨by rw [hl4]; simp [sr2h2qcfcrcL, frame], (key : ℤ), (s : ℤ), (len i : ℤ), (len i : ℤ),
      w17, w18, w19, ?_, ?_⟩
    · rw [hl4, update_frame_setLocal]
      simp [sr2h2qcfcrcL, setLocal]
    · rw [hoff]; exact hQ4
  · rintro σ h12 ⟨x13', x14', x15', x16', x17', x18', x19', hl, hQ⟩
    exact ⟨_, _, _, _, _, _, _, by rw [hl], hQ⟩
  · rintro i σ hi h12 ⟨x13', x14', x15', x16', x17', x18', x19', hl, hQ⟩
    exact h1 σ i _ _ _ _ _ _ _ hl

end Run

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage F, part K, stage C/F: the bucket sort (`ModSr2Hub2PlanQCoreFRamKCDef`)

Prefix `sr2h2qcfb`. Args `[0 RD0, 1 nR, 2 CO, 3 CJ, 4 CM, 5 nSub, 6 CHK, 7 nCh, 8 ST, 9 RI, 10 MS0,
11 PS]`. Rows of `τ` (6-word records at `RD0`, `D.1` word 3, `D.2` word 4), the cell index `CO/CJ/CM`
of stage G, and `CHK[j]` = the column chunk of `j`. The cells of all rows are sorted by chunk
(stable, row order): `ST[c]` = start of chunk `c` (`ST[nCh]` = total), `RI[pos]` = the row index,
`MS0[pos]` = the cell size. Scratch `PS` (`nCh` words). Locals as in `sr2h2qcfcrcL`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

def sr2h2qcfbKey : Stmt :=
  .set 13 (M (v 0 +' v 12 *' k 6 +' k 3) *' v 5 +' M (v 0 +' v 12 *' k 6 +' k 4)) ;;
  .set 14 (M (v 2 +' v 13)) ;;
  .set 15 (M (v 2 +' v 13 +' k 1) -' v 14)

def sr2h2qcfbChunk : Stmt := .set 17 (M (v 6 +' M (v 3 +' v 14 +' v 16)))

def sr2h2qcfbCntR : Stmt :=
  sr2h2qcfbChunk ;; .store (v 8 +' v 17 +' k 1) (M (v 8 +' v 17 +' k 1) +' k 1)

def sr2h2qcfbFillR : Stmt :=
  sr2h2qcfbChunk ;; .set 18 (M (v 11 +' v 17)) ;;
  .store (v 11 +' v 17) (v 18 +' k 1) ;;
  .store (v 9 +' v 18) (v 12) ;;
  .store (v 10 +' v 18) (M (v 4 +' v 14 +' v 16))

def sr2h2qcfbZero : Stmt := Stmt.for 20 (v 7 +' k 1) (.store (v 8 +' v 20) (k 0))
def sr2h2qcfbCount : Stmt := Stmt.for 12 (v 1) (sr2h2qcfbKey ;; Stmt.for 16 (v 15) sr2h2qcfbCntR)
def sr2h2qcfbPref : Stmt :=
  Stmt.for 20 (v 7) (.store (v 8 +' v 20 +' k 1) (M (v 8 +' v 20 +' k 1) +' M (v 8 +' v 20)))
def sr2h2qcfbCopy : Stmt := Stmt.for 20 (v 7) (.store (v 11 +' v 20) (M (v 8 +' v 20)))
def sr2h2qcfbFill : Stmt := Stmt.for 12 (v 1) (sr2h2qcfbKey ;; Stmt.for 16 (v 15) sr2h2qcfbFillR)

/-- The bucket sort of the cells of the rows by chunk. -/
def sr2h2qcfbBody : Stmt :=
  sr2h2qcfbZero ;; .set 20 (k 0) ;; sr2h2qcfbCount ;; sr2h2qcfbPref ;; sr2h2qcfbCopy ;; .set 20 (k 0) ;;
    sr2h2qcfbFill ;; .set 0 (k 0)

/-- Layout and data. -/
structure Sr2h2qcfbP (lim : Limits) where
  RD0 : ℕ
  nR : ℕ
  CO : ℕ
  CJ : ℕ
  CM : ℕ
  nSub : ℕ
  CHK : ℕ
  nCh : ℕ
  ST : ℕ
  RI : ℕ
  MS0 : ℕ
  PS : ℕ
  /-- the key `D.1 nSub + D.2` of row `i`, `D.1`, `D.2` -/
  d1 : ℕ → ℕ
  d2 : ℕ → ℕ
  K1 : ℕ
  coF : ℕ → ℕ
  cj : ℕ → ℕ
  cm : ℕ → ℕ
  chk : ℕ → ℕ
  μ0 : ℕ → ℤ

namespace Sr2h2qcfbP
variable {lim : Limits} (b : Sr2h2qcfbP lim)

def kr (i : ℕ) : ℕ := b.d1 i * b.nSub + b.d2 i
def len (i : ℕ) : ℕ := b.coF (b.kr i + 1) - b.coF (b.kr i)
def off (i : ℕ) : ℕ := sr2h2qcfcrcOff b.len i
/-- The item of row `i`, cell number `jj`. -/
def item (i jj : ℕ) : ℕ × ℕ × ℕ :=
  (b.chk (b.cj (b.coF (b.kr i) + jj)), i, b.cm (b.coF (b.kr i) + jj))

/-- The sort data. -/
def S (E : ℕ → ℕ × ℕ × ℕ) : Sr2h2qcfcP lim :=
  ⟨b.ST, b.RI, b.MS0, b.PS, b.nCh, b.off b.nR, E, b.μ0⟩

end Sr2h2qcfbP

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
# Part K, pure math: the columns are bounded by the cells (`ModSr2Hub2PlanQCoreFRamKM3`)

Prefix `sr2h2qcfkm2`. `|cols tau| <= sum over rows x of tau of |cells x|` where `|cells x|` is the number
of nonempty cells of `x` (`= sr2h2qcfzcG x`, the length of the run of row `x`).
-/

namespace APSPResearch.Modular.SharedRows

section Geo

variable (E : Sr2PlanEnv) {nSub : ℕ} (sub : Fin E.x.n → Fin nSub) (Fr : Sr2hpxFr E nSub)
  (lab : Sr2lvtLab E.x.n E.x.n nSub)

/-- The number of nonempty cells of a row is the enabled-name count of the layer. -/
theorem sr2h2qcfkm2_cells_len (x : (Fin E.x.n × Fin nSub) × (Fin E.x.n × Fin nSub)) :
    (sr2h2qcfkpCells E sub x.2.1 x.2.2).length = sr2h2qcfzcG E sub x := by
  unfold sr2h2qcfkpCells sr2h2qcfzcG sr2hpcEn
  rw [List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1
  ext j
  simp

theorem sr2h2qcfkm2_cols_le (τ : ℕ) :
    (sr2hpcCols E sub Fr lab τ).length ≤
      ((sr2hpcRows E sub Fr lab τ).map (sr2h2qcfzcG E sub)).sum := by
  set L := (sr2hpcRows E sub Fr lab τ).flatMap fun x =>
    (sr2h2qcfkpCells E sub x.2.1 x.2.2).map Prod.fst with hL
  have h1 : (sr2hpcCols E sub Fr lab τ).length = (sr2hpcCols E sub Fr lab τ).toFinset.card :=
    (List.toFinset_card_of_nodup (sr2hpc_cols_nodup E sub Fr lab τ)).symm
  have h2 : (sr2hpcCols E sub Fr lab τ).toFinset ⊆ L.toFinset := by
    intro j hj
    rw [List.mem_toFinset] at hj ⊢
    have hj' := hj
    unfold sr2hpcCols at hj'
    rw [List.mem_filter, List.any_eq_true] at hj'
    obtain ⟨-, x, hx, hen⟩ := hj'
    rw [hL, List.mem_flatMap]
    refine ⟨x, hx, ?_⟩
    rw [List.mem_map]
    refine ⟨(j, ((rootInstOfListInst E.x E.w).L x.2.1 j).card), ?_, rfl⟩
    unfold sr2h2qcfkpCells
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    refine ⟨j, ⟨List.mem_finRange _, ?_⟩, rfl⟩
    unfold sr2hpcEn at hen
    simpa using hen
  have h3 : L.length = ((sr2hpcRows E sub Fr lab τ).map (sr2h2qcfzcG E sub)).sum := by
    rw [hL, List.length_flatMap]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    rw [List.length_map]; exact sr2h2qcfkm2_cells_len E sub x
  rw [h1, ← h3]
  exact (Finset.card_le_card h2).trans (List.toFinset_card_le L)

end Geo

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
# Part K, the `LAYI` words against the `LAY` words (`ModSr2Hub2PlanQCoreFRamKL6`)

Prefix `sr2h2qcfkl`. `Sr2h2qcfkG.layI_row`: for every layer `k` of the block `(τ, c)`, the 4 words of `D.Ly` at `4k+t`
are the words `1 + t` of the RD row `ro τ + (sr2h2qclDD Rs)[k]`, i.e. of the row `layIT`-entry `k`.
`sr2h2qcfkl_flat_get`: the same for a flat concatenation.
-/

namespace APSPResearch.Modular.SharedRows

namespace Sr2h2qcfkG
variable (g : Sr2h2qcfkG)

theorem nL_eq_dd (τ c : ℕ) : (g.Ds τ c).nL = (sr2h2qclDD (g.Ds τ c).Rs).length := by
  have h : (g.Ds τ c).Ms.length = (g.Ds τ c).Rs.length := by simp [Ds]
  rw [← sr2h2qcl_dd_eq _ _ h]
  simp [Sr2h2qcfkzD.nL, Sr2h2qcfkzD.acc]

theorem layI_row (τ c : ℕ) (hg : (g.Ds τ c).Good) (k : ℕ) (hk : k < (sr2h2qclDD (g.Ds τ c).Rs).length)
    (t : ℕ) (ht : t < 4) :
    (g.Ds τ c).Ly.getD (4 * k + t) 0 = g.rd (g.RD + 6 * (g.ro τ + (sr2h2qclDD (g.Ds τ c).Rs).getD k 0) + 1 + t) := by
  have hnL : k < (g.Ds τ c).nL := by rw [g.nL_eq_dd]; exact hk
  have := sr2h2qcfkz_ly_get (g.Ds τ c).mm (g.Ds τ c).lw (g.Ds τ c).nL ((g.Ds τ c).mm_pos hg) k hnL ⟨t, ht⟩
  unfold Sr2h2qcfkzD.Ly
  rw [this]
  have h : (g.Ds τ c).Ms.length = (g.Ds τ c).Rs.length := by simp [Ds]
  have hacc : (g.Ds τ c).acc.map Prod.fst = sr2h2qclDD (g.Ds τ c).Rs := sr2h2qcl_dd_eq _ _ h
  have hk' : k < (g.Ds τ c).acc.length := hnL
  have hrow : ((g.Ds τ c).acc.getD k (0, 0)).1 = (sr2h2qclDD (g.Ds τ c).Rs).getD k 0 := by
    have h1 := congrArg (fun l => l.getD k 0) hacc
    rw [← h1, List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ (by simpa using hk')]
    simp
  show g.rw τ ((g.Ds τ c).acc.getD k (0, 0)).1 t = _
  rw [hrow]
  unfold rw RD0
  congr 1
  omega

/-- Parallel lists: `a` has 4 words per entry of `b`, the words of entry `x` being `F x 0..3`. -/
def LRel (F : ℕ → ℕ → ℕ) (a b : List ℕ) : Prop :=
  a.length = 4 * b.length ∧ ∀ k < b.length, ∀ s < 4, a.getD (4 * k + s) 0 = F (b.getD k 0) s

theorem LRel.nil (F : ℕ → ℕ → ℕ) : LRel F [] [] := by simp [LRel]

theorem LRel.append {F : ℕ → ℕ → ℕ} {a b a' b' : List ℕ} (h : LRel F a b) (h' : LRel F a' b') :
    LRel F (a ++ a') (b ++ b') := by
  obtain ⟨hl, hk⟩ := h
  obtain ⟨hl', hk'⟩ := h'
  refine ⟨by simp [hl, hl']; omega, fun k hk0 s hs => ?_⟩
  rw [List.length_append] at hk0
  by_cases hkb : k < b.length
  · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ hkb]
    exact hk k hkb s hs
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
    have := hk' (k - b.length) (by omega) s hs
    rw [show 4 * k + s - a.length = 4 * (k - b.length) + s by omega, show k - b.length = k - b.length from rfl]
    exact this

theorem LRel.flat {F : ℕ → ℕ → ℕ} {A B : ℕ → List ℕ} :
    ∀ n, (∀ i < n, LRel F (A i) (B i)) → LRel F ((List.range n).flatMap A) ((List.range n).flatMap B)
  | 0, _ => by simpa using LRel.nil F
  | n + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append]
    simpa using (LRel.flat n (fun i hi => h i (by omega))).append (h n (by omega))

/-- The words of one RD row (words `1..4`). -/
def rdW (g : Sr2h2qcfkG) (x s : ℕ) : ℕ := g.rd (g.RD + 6 * x + 1 + s)

theorem layI_rel (τ c : ℕ) (hg : (g.Ds τ c).Good) :
    LRel g.rdW (g.Ds τ c).Ly ((sr2h2qclDD (g.Ds τ c).Rs).map fun i => g.ro τ + i) := by
  have hnL := g.nL_eq_dd τ c
  have hly : (g.Ds τ c).Ly.length = 4 * (g.Ds τ c).nL :=
    sr2h2qcfkz_ly_len _ _ _ ((g.Ds τ c).mm_pos hg)
  refine ⟨by simp [hly, hnL], fun k hk s hs => ?_⟩
  simp only [List.length_map] at hk
  have hm : ((sr2h2qclDD (g.Ds τ c).Rs).map fun i => g.ro τ + i).getD k 0 =
      g.ro τ + (sr2h2qclDD (g.Ds τ c).Rs).getD k 0 := by
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ hk]
    simp
  rw [hm, g.layI_row τ c hg k hk s hs]
  rfl

theorem layG_rel (T : ℕ) (hg : ∀ τ < T, ∀ c < g.nCh τ, (g.Ds τ c).Good) :
    LRel g.rdW (g.layG T) (g.layIG T) := by
  unfold layG layIG layT layIT
  refine LRel.flat T (fun τ hτ => LRel.flat _ (fun c hc => g.layI_rel τ c (hg τ hτ c hc)))

end Sr2h2qcfkG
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
# Part K, the bridge: the key words (`ModSr2Hub2PlanQCoreFRamKM11`)

Prefix `sr2h2qcfkm2`. `sr2h2qcfkzK6` of the emitted words, the tag bin of a layer.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcfkm2_k6_append (ws : List ℕ) (a b c d pb BR nCs : ℕ) (h : 4 ∣ ws.length) :
    sr2h2qcfkzK6 (ws ++ [a, b, c, d]) pb BR nCs =
      sr2h2qcfkzK6 ws pb BR nCs ++ [a, b, c, d, pb + c * BR, min BR (nCs - c * BR)] := by
  obtain ⟨k, hk⟩ := h
  unfold sr2h2qcfkzK6
  have hl : (ws ++ [a, b, c, d]).length / 4 = k + 1 := by simp [hk]
  have hl2 : ws.length / 4 = k := by omega
  rw [hl, hl2, List.range_succ, List.flatMap_append]
  congr 1
  · refine List.flatMap_congr fun i hi => ?_
    have hi' := List.mem_range.1 hi
    simp only [List.getD_append _ _ _ _ (show 4 * i < ws.length by omega),
      List.getD_append _ _ _ _ (show 4 * i + 1 < ws.length by omega),
      List.getD_append _ _ _ _ (show 4 * i + 2 < ws.length by omega),
      List.getD_append _ _ _ _ (show 4 * i + 3 < ws.length by omega)]
  · simp [hk]

theorem sr2h2qcfkm2_k6_words (Cs : List ℕ) (BR : ℕ) (tg : ℕ → ℕ) (τ cc pb nCs : ℕ) :
    ∀ n, sr2h2qcfkzK6 (sr2h2qcfkeWords Cs BR tg τ cc n) pb BR nCs =
      (List.range n).flatMap fun cr =>
        if sr2h2qcfkeWin Cs BR cr = 0 then [] else
          [τ, tg (sr2h2qcfkePre Cs BR cr), cr, cc, pb + cr * BR, min BR (nCs - cr * BR)]
  | 0 => by simp [sr2h2qcfkeWords, sr2h2qcfkzK6]
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append]
    simp only [sr2h2qcfkeWords]
    by_cases hw : sr2h2qcfkeWin Cs BR n = 0
    · simp [sr2h2qcfkeEmit, hw, sr2h2qcfkm2_k6_words Cs BR tg τ cc pb nCs n]
    · have hl : 4 ∣ (sr2h2qcfkeWords Cs BR tg τ cc n).length := by
        rw [sr2h2qcfke_words_len]; exact Dvd.intro _ rfl
      simp only [sr2h2qcfkeEmit, hw, if_false]
      rw [sr2h2qcfkm2_k6_append _ _ _ _ _ _ _ _ hl, sr2h2qcfkm2_k6_words Cs BR tg τ cc pb nCs n]
      simp [hw]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
`sr2h2qcfzk_bucket_pure`: for per-row cell lists `cells i : List (ℕ × ℕ)` (name, size) and a chunk function, the items
`(chunk name, i, size)` of rows `i < N` in row order, restricted to chunk `c`, zipped as `(Rs, Ms)`, are the flat bucket of the chunk-`c` sizes.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcfzk_bucket_pure (N : ℕ) (cells : ℕ → List (ℕ × ℕ)) (chunk : ℕ → ℕ) (c : ℕ) :
    let items := (List.range N).flatMap fun i => (cells i).map fun p => (chunk p.1, i, p.2)
    let F := items.filter fun x => decide (x.1 = c)
    (F.map fun x => x.2.1).zip (F.map fun x => x.2.2) =
      sr2h2qcfkpBucket (fun i => (((cells i).filter fun p => decide (chunk p.1 = c)).map Prod.snd)) N := by
  intro items F
  rw [List.zip_map']
  unfold sr2h2qcfkpBucket sr2h2qcfkpFlat
  simp only [F, items, List.filter_flatMap, List.map_flatMap, List.map_map, List.flatMap_map]
  refine List.flatMap_congr fun a _ => ?_
  rw [List.filter_map, List.map_map]
  rfl

end APSPResearch.Modular.SharedRows

end
end

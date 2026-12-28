module

public import Submission.M13
public import Submission.M134
public import Submission.M141
public import Submission.M145
public import Submission.M147
public import Submission.M160
public import Submission.M167
public import Submission.M172
public import Submission.M18
public import Submission.M196
public import Submission.M201
public meta import Submission.M3
public import Submission.M50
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
# Shared-rows 2.8532298: S1b-2a phases, the one-edge procedure (`ModSr2BandRound2PhasePE`)

`sr2bppPEBody` (args as `Sr2lcpPESpec`: `0 BUF, 1 Q, 2 w, 3 RED, 4 LV, 5 qlo, 6 qhi, 7 HBr,
8 ξo, 9 dir, 10 wt`): for every `s < Q`, `BUF[s] += M[qlo + sr2bppIdx Q qhi ξo dir s]`, where the
index is `(qhi + ξo − s) mod Q` (`dir = 1`) or `(qhi − ξo + s) mod Q` (`dir = 0`).
Locals: `11 s`, `12 index`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The table index of value `s` (before reduction it lies in `[1, 3Q)`). -/
def sr2bppIdx (Q e ξo dir s : ℕ) : ℕ :=
  (if dir = 1 then e + ξo + Q - s else e + Q - ξo + s) % Q

def sr2bppPEBody : Stmt :=
  Stmt.for 11 (v 1)
    (.ite (v 9 =' k 1) (.set 12 (v 6 +' v 8 +' v 1 -' v 11)) (.set 12 (v 6 +' v 1 -' v 8 +' v 11)) ;;
     .ite (v 12 <' v 1) .skip (.set 12 (v 12 -' v 1)) ;;
     .ite (v 12 <' v 1) .skip (.set 12 (v 12 -' v 1)) ;;
     .store (v 0 +' v 11) (M (v 0 +' v 11) +' M (v 5 +' v 12))) ;;
  .set 0 (k 0)

theorem sr2bpp_red (Q t : ℕ) (ht : t < 3 * Q) :
    (if (if t < Q then t else t - Q) < Q then (if t < Q then t else t - Q)
      else (if t < Q then t else t - Q) - Q) = t % Q := by
  by_cases h1 : t < Q
  · simp [h1, Nat.mod_eq_of_lt h1]
  · by_cases h2 : t - Q < Q
    · simp only [h1, if_false, h2, if_true]
      have : t % Q = (t - Q + Q) % Q := by rw [Nat.sub_add_cancel (by omega)]
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    · simp only [h1, if_false, h2]
      have h3 : t - Q - Q < Q := by omega
      have : t % Q = (t - Q - Q + Q + Q) % Q := by congr 1; omega
      rw [this, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt h3]

def sr2bppPETime (Q : ℕ) : ℕ := 60 * Q + 10

theorem sr2bpp_frame0 (l : List ℤ) : frame (l ++ [0]) = frame l := by
  simpa using frame_append_zeros l 1

set_option maxHeartbeats 1000000 in
theorem sr2bppPE_ends {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {BUF Q w RED LV qlo e HBr ξo dir wt : ℕ} (b0 : ℕ → ℤ)
    (hQ : 0 < Q) (he : e < Q) (hξo : ξo < Q) (hdir : dir = 0 ∨ dir = 1)
    (hbuf : ∀ s < Q, μ (BUF + s) = b0 s)
    (hdisj : BUF + Q ≤ qlo ∨ qlo + Q ≤ BUF)
    (hspB : BUF + Q ≤ lim.space) (hspT : qlo + Q ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hQw : ((3 * Q : ℕ) : ℤ) ≤ lim.word)
    (hval : ∀ s < Q, |b0 s + μ (qlo + sr2bppIdx Q e ξo dir s)| ≤ lim.word) :
    Ends lim P d sr2bppPEBody
      ⟨frame [(BUF : ℤ), (Q : ℤ), (w : ℤ), (RED : ℤ), (LV : ℤ), (qlo : ℤ), (e : ℤ), (HBr : ℤ),
        (ξo : ℤ), (dir : ℤ), (wt : ℤ)], μ⟩ (sr2bppPETime Q)
      (fun σ => σ.loc 0 = 0 ∧
        (∀ s < Q, σ.mem (BUF + s) = b0 s + μ (qlo + sr2bppIdx Q e ξo dir s)) ∧
        ∀ a, (a < BUF ∨ BUF + Q ≤ a) → σ.mem a = μ a) := by
  unfold sr2bppPEBody sr2bppPETime
  have hspw : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word :=
    fun a ha => le_trans (by exact_mod_cast ha) hsw
  let I : ℕ → (ℕ → ℤ) → Prop := fun j μ' =>
    (∀ s < j, μ' (BUF + s) = b0 s + μ (qlo + sr2bppIdx Q e ξo dir s)) ∧
    ∀ a, (a < BUF ∨ BUF + j ≤ a) → μ' a = μ a
  have hloop : Ends lim P d (Stmt.for 11 (v 1)
      (.ite (v 9 =' k 1) (.set 12 (v 6 +' v 8 +' v 1 -' v 11))
        (.set 12 (v 6 +' v 1 -' v 8 +' v 11)) ;;
       .ite (v 12 <' v 1) .skip (.set 12 (v 12 -' v 1)) ;;
       .ite (v 12 <' v 1) .skip (.set 12 (v 12 -' v 1)) ;;
       .store (v 0 +' v 11) (M (v 0 +' v 11) +' M (v 5 +' v 12))))
      ⟨frame [(BUF : ℤ), (Q : ℤ), (w : ℤ), (RED : ℤ), (LV : ℤ), (qlo : ℤ), (e : ℤ), (HBr : ℤ),
        (ξo : ℤ), (dir : ℤ), (wt : ℤ)], μ⟩ (60 * Q + 5) (fun σ => I Q σ.mem) := by
    refine Ends.forShape (fun j (s : ℤ) μ' => ⟨frame [(BUF : ℤ), (Q : ℤ), (w : ℤ), (RED : ℤ),
        (LV : ℤ), (qlo : ℤ), (e : ℤ), (HBr : ℤ), (ξo : ℤ), (dir : ℤ), (wt : ℤ), (j : ℤ), s], μ'⟩)
      I Q 50 0 ⟨fun _ h => absurd h (by omega), fun _ _ => rfl⟩ ?_ (fun _ _ h => h)
      (by simp only [update_frame_setLocal, setLocal, Nat.cast_zero]
          rw [← sr2bpp_frame0]; rfl)
      (by intros; simp [Expr.Safe, frame])
      (by intros; simp [frame])
      (by intros; simp only [update_frame_setLocal, setLocal]; push_cast; rfl)
      (hspw Q (by omega)) (by simp only [Expr.cost]; omega)
    intro j s μ' hj ⟨hdone, hout⟩
    have hbj : μ' (BUF + j) = b0 j := by rw [hout _ (by omega)]; exact hbuf j hj
    set t : ℕ := if dir = 1 then e + ξo + Q - j else e + Q - ξo + j with ht
    have ht3 : t < 3 * Q := by rw [ht]; split_ifs <;> omega
    set r1 : ℕ := if t < Q then t else t - Q with hr1
    set r2 : ℕ := if r1 < Q then r1 else r1 - Q with hr2
    have hr13 : r1 < 3 * Q := by rw [hr1]; split_ifs <;> omega
    have hr2v : r2 = sr2bppIdx Q e ξo dir j := by
      rw [hr2, hr1, sr2bpp_red Q t ht3, ht]; rfl
    have hr2Q : r2 < Q := by rw [hr2v, sr2bppIdx]; exact Nat.mod_lt _ hQ
    have hT : μ' (qlo + r2) = μ (qlo + r2) := hout _ (by omega)
    have hstep1 : Ends lim P d
        (.ite (v 9 =' k 1) (.set 12 (v 6 +' v 8 +' v 1 -' v 11))
          (.set 12 (v 6 +' v 1 -' v 8 +' v 11)))
        ⟨frame [(BUF : ℤ), (Q : ℤ), (w : ℤ), (RED : ℤ), (LV : ℤ), (qlo : ℤ), (e : ℤ), (HBr : ℤ),
          (ξo : ℤ), (dir : ℤ), (wt : ℤ), (j : ℤ), s], μ'⟩ 12
        (fun σ => σ = ⟨frame [(BUF : ℤ), (Q : ℤ), (w : ℤ), (RED : ℤ), (LV : ℤ), (qlo : ℤ),
          (e : ℤ), (HBr : ℤ), (ξo : ℤ), (dir : ℤ), (wt : ℤ), (j : ℤ), (t : ℤ)], μ'⟩) := by
      refine Ends.ite 8 (by simp [Cond.Safe, Expr.Safe]; omega) (fun hc => ?_) (fun hc => ?_)
        (by simp [Cond.cost])
      · have h1 : dir = 1 := by
          simp [Cond.Holds, frame] at hc; exact_mod_cast hc
        have htv : ((t : ℕ) : ℤ) = (e : ℤ) + ξo + Q - j := by rw [ht, if_pos h1]; omega
        refine Ends.set ?_ (by simp [Expr.cost]) ?_
        · simp [Expr.Safe, frame, Op.eval, abs_le]; omega
        · simp only [update_frame_setLocal]
          simp [setLocal, Expr.val, Op.eval, frame, htv]
      · have h1 : dir ≠ 1 := by
          intro h; apply hc; simp [Cond.Holds, frame, h]
        have htv : ((t : ℕ) : ℤ) = (e : ℤ) + Q - ξo + j := by rw [ht, if_neg h1]; omega
        refine Ends.set ?_ (by simp [Expr.cost]) ?_
        · simp [Expr.Safe, frame, Op.eval, abs_le]; omega
        · simp only [update_frame_setLocal]
          simp [setLocal, Expr.val, Op.eval, frame, htv]
    have hred : ∀ (u : ℕ), u < 3 * Q → Ends lim P d
        (.ite (v 12 <' v 1) .skip (.set 12 (v 12 -' v 1)))
        ⟨frame [(BUF : ℤ), (Q : ℤ), (w : ℤ), (RED : ℤ), (LV : ℤ), (qlo : ℤ), (e : ℤ), (HBr : ℤ),
          (ξo : ℤ), (dir : ℤ), (wt : ℤ), (j : ℤ), (u : ℤ)], μ'⟩ 8
        (fun σ => σ = ⟨frame [(BUF : ℤ), (Q : ℤ), (w : ℤ), (RED : ℤ), (LV : ℤ), (qlo : ℤ),
          (e : ℤ), (HBr : ℤ), (ξo : ℤ), (dir : ℤ), (wt : ℤ), (j : ℤ),
          ((if u < Q then u else u - Q : ℕ) : ℤ)], μ'⟩) := by
      intro u hu
      refine Ends.ite 4 (by simp [Cond.Safe, Expr.Safe]) (fun hc => ?_) (fun hc => ?_)
        (by simp [Cond.cost])
      · have h1 : u < Q := by simp [Cond.Holds, frame] at hc; exact_mod_cast hc
        exact Ends.skip (by simp [h1])
      · have h1 : ¬ u < Q := by
          intro h; apply hc; simp [Cond.Holds, frame]; exact_mod_cast h
        have huv : ((u - Q : ℕ) : ℤ) = (u : ℤ) - Q := by omega
        refine Ends.set ?_ (by simp [Expr.cost]) ?_
        · simp [Expr.Safe, frame, Op.eval, abs_le]; omega
        · simp only [update_frame_setLocal, if_neg h1]
          simp [setLocal, Expr.val, Op.eval, frame, huv]
    refine Ends.seq 12 38 (hstep1.mono le_rfl fun σ h => h ▸ ?_) (by omega)
    refine Ends.seq 8 30 ((hred t ht3).mono le_rfl fun σ h => h ▸ ?_) (by omega)
    refine Ends.seq 8 22 ((hred r1 hr13).mono le_rfl fun σ h => h ▸ ?_) (by omega)
    rw [← hr2]
    have hv := hval j hj
    rw [← hr2v] at hv
    have eA : ((BUF : ℤ) + (j : ℤ)).toNat = BUF + j := by omega
    have eB : ((qlo : ℤ) + (r2 : ℤ)).toNat = qlo + r2 := by omega
    refine Ends.store ?_ ?_ ?_ (by simp [Expr.cost]) ?_
    · simp [Expr.Safe, frame, Op.eval, abs_le]; omega
    · rw [abs_le] at hv
      simp [Expr.Safe, Expr.val, Op.eval, frame, Limits.Addr, abs_le, eA, eB, hbj, hT]
      omega
    · simp [Expr.val, Op.eval, frame, Limits.Addr]; omega
    refine ⟨(r2 : ℤ), _, rfl, ?_, ?_⟩
    · intro y hy
      simp only [Expr.val, Op.eval, frame, List.getD_cons_succ, List.getD_cons_zero, eA, eB]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hy with h | rfl
      · rw [Function.update_of_ne (by omega)]; exact hdone y h
      · rw [Function.update_self, hbj, hT, hr2v]
    · intro a ha
      simp only [Expr.val, Op.eval, frame, List.getD_cons_succ, List.getD_cons_zero, eA]
      rw [Function.update_of_ne (by omega)]; exact hout a (by omega)
  refine Ends.next _ (hloop.mono le_rfl fun σ h => ?_) (by omega)
  exact Ends.set (by simp [Expr.Safe]; omega) (by simp [Expr.cost]) ⟨by simp, h.1, h.2⟩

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
# Shared-rows 2.8532298: S1b-2a phases, the pending-read driver (`ModSr2BandRound2PhaseDrv`)

`sr2bppDrvBody iF`, args `0 nG, 1 ROWS, 2 GOFF, 3 E_OFF, 4 FLAG, 5–14 pass`: for every group `g`,
batch index `k ∈ [GOFF[g], GOFF[g+1])` and position `p ∈ [E_OFF[ROWS[k]], E_OFF[ROWS[k]+1])` with
`FLAG[p] = 1`, calls `iF [k, p, GOFF[g], GOFF[g+1], pass…]`. The callee carries an invariant `J`
on the prefix of visited items (`sr2bppOrd`). Locals: `15 g, 16 k, 18 p, 19 p end, 20 glo,
21 ghi, 22 row, 23 junk`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

def sr2bppDrvPL (iF : ℕ) : Stmt :=
  .while (v 18 <' v 19)
    (.ite (M (v 4 +' v 18) =' k 1)
       (.call iF [v 16, v 18, v 20, v 21, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13,
         v 14] 23)
       .skip ;;
     .set 18 (v 18 +' k 1))

def sr2bppDrvKL (iF : ℕ) : Stmt :=
  .while (v 16 <' v 21)
    (.set 22 (M (v 1 +' v 16)) ;;
     .set 18 (M (v 3 +' v 22)) ;;
     .set 19 (M (v 3 +' v 22 +' k 1)) ;;
     sr2bppDrvPL iF ;;
     .set 16 (v 16 +' k 1))

def sr2bppDrvGL (iF : ℕ) : Stmt :=
  .while (v 15 <' v 0)
    (.set 20 (M (v 2 +' v 15)) ;;
     .set 21 (M (v 2 +' v 15 +' k 1)) ;;
     .set 16 (v 20) ;;
     sr2bppDrvKL iF ;;
     .set 15 (v 15 +' k 1))

def sr2bppDrvBody (iF : ℕ) : Stmt :=
  .set 15 (k 0) ;; sr2bppDrvGL iF ;; .set 0 (k 0)

/-- The locals of the driver. -/
def sr2bppDL (nG ROWS GOFF E_OFF FLAG : ℕ) (a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : ℤ)
    (g kk z p pe glo ghi row jk : ℤ) : List ℤ :=
  [(nG : ℤ), (ROWS : ℤ), (GOFF : ℤ), (E_OFF : ℤ), (FLAG : ℤ), a5, a6, a7, a8, a9, a10, a11, a12,
    a13, a14, g, kk, z, p, pe, glo, ghi, row, jk]

/-- Hypotheses of the driver. -/
structure Sr2bppDrvHyp (lim : Limits) (P : Program) (d iF : ℕ) {numR nB nG eb : ℕ}
    (G : Sr2bd2Grp numR nB nG eb) (eOff : ℕ → ℕ) (μ : ℕ → ℤ)
    (ROWS GOFF E_OFF FLAG LOW : ℕ) (a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : ℤ)
    (J : List Sr2bppIt → (ℕ → ℤ) → Prop) (Tc : ℕ) : Prop where
  call : ∀ (pre : List Sr2bppIt) (x : Sr2bppIt) (μ' : ℕ → ℤ),
    pre ++ [x] <+: sr2bppOrd G eOff (fun p => decide (μ (FLAG + p) = 1)) → J pre μ' →
    Meets lim P iF (d + 1) [(x.1 : ℤ), (x.2.1 : ℤ), (x.2.2.1 : ℤ), (x.2.2.2 : ℤ), a5, a6, a7, a8,
      a9, a10, a11, a12, a13, a14] μ' Tc (fun _ μ'' => J (pre ++ [x]) μ'')
  frz : ∀ pre μ', J pre μ' → ∀ a < LOW, μ' a = μ a
  mem : G.Mem μ ROWS GOFF
  eoff : ∀ r ≤ numR, μ (E_OFF + r) = (eOff r : ℤ)
  emono : ∀ a b, a ≤ b → b ≤ numR → eOff a ≤ eOff b
  lG : GOFF + nG + 1 ≤ LOW
  lR : ROWS + nB ≤ LOW
  lE : E_OFF + numR + 1 ≤ LOW
  lF : ∀ p < eOff numR, FLAG + p < LOW
  sp : LOW ≤ lim.space
  sw : (lim.space : ℤ) ≤ lim.word
  dp : d < lim.depth

/-- Time of the driver. -/
def sr2bppDrvTime {numR nB nG eb : ℕ} (G : Sr2bd2Grp numR nB nG eb) (eOff : ℕ → ℕ) (Tc : ℕ) : ℕ :=
  ∑ g ∈ Finset.range nG, (60 + ∑ k ∈ Finset.Ico (G.goff g) (G.goff (g + 1)),
    (60 + (eOff (G.rowN k + 1) - eOff (G.rowN k)) * (Tc + 40))) + 20

section
variable {lim : Limits} {P : Program} {d iF : ℕ} {numR nB nG eb : ℕ}
  {G : Sr2bd2Grp numR nB nG eb} {eOff : ℕ → ℕ} {μ : ℕ → ℤ}
  {ROWS GOFF E_OFF FLAG LOW : ℕ} {a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : ℤ}
  {J : List Sr2bppIt → (ℕ → ℤ) → Prop} {Tc : ℕ}

theorem Sr2bppDrvHyp.goff_le (H : Sr2bppDrvHyp lim P d iF G eOff μ ROWS GOFF E_OFF FLAG LOW
    a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 J Tc) {g : ℕ} (hg : g ≤ nG) : G.goff g ≤ nB := by
  have := G.goff_mono' hg le_rfl
  rw [G.goff_end] at this; exact this

theorem Sr2bppDrvHyp.rowN_lt (H : Sr2bppDrvHyp lim P d iF G eOff μ ROWS GOFF E_OFF FLAG LOW
    a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 J Tc) {k : ℕ} (hk : k < nB) : G.rowN k < numR := by
  simp [Sr2bd2Grp.rowN, hk]

set_option maxHeartbeats 1000000 in
/-- The position loop. -/
theorem sr2bppDrvPL_ends (H : Sr2bppDrvHyp lim P d iF G eOff μ ROWS GOFF E_OFF FLAG LOW
    a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 J Tc) (g z row jk : ℤ) (kk glo ghi : ℕ) (hk : kk < nB)
    (Pk : List Sr2bppIt)
    (hPk : Pk ++ sr2bppOrdK G eOff (fun p => decide (μ (FLAG + p) = 1)) glo ghi kk <+:
      sr2bppOrd G eOff (fun p => decide (μ (FLAG + p) = 1)))
    (μ1 : ℕ → ℤ) (hJ : J Pk μ1) :
    Ends lim P d (sr2bppDrvPL iF)
      ⟨frame (sr2bppDL nG ROWS GOFF E_OFF FLAG a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 g kk z
        (eOff (G.rowN kk)) (eOff (G.rowN kk + 1)) glo ghi row jk), μ1⟩
      ((eOff (G.rowN kk + 1) - eOff (G.rowN kk)) * (Tc + 40) + 4)
      (fun σ => ∃ jk' μ', σ = ⟨frame (sr2bppDL nG ROWS GOFF E_OFF FLAG a5 a6 a7 a8 a9 a10 a11
        a12 a13 a14 g kk z (eOff (G.rowN kk + 1)) (eOff (G.rowN kk + 1)) glo ghi row jk'), μ'⟩ ∧
        J (Pk ++ sr2bppOrdK G eOff (fun p => decide (μ (FLAG + p) = 1)) glo ghi kk) μ') := by
  set pd : ℕ → Bool := fun p => decide (μ (FLAG + p) = 1) with hpd
  have hrN := H.rowN_lt hk
  have hpp : eOff (G.rowN kk) ≤ eOff (G.rowN kk + 1) := H.emono _ _ (by omega) (by omega)
  have hpE : eOff (G.rowN kk + 1) ≤ eOff numR := H.emono _ _ (by omega) le_rfl
  have sp := H.sp; have sw := H.sw
  generalize hplo : eOff (G.rowN kk) = plo at hpp ⊢
  generalize hphi : eOff (G.rowN kk + 1) = phi at hpp hpE ⊢
  obtain ⟨n, hn⟩ : ∃ x, phi = plo + x := ⟨phi - plo, by omega⟩
  subst hn
  have hpL : ∀ u < n, FLAG + (plo + u) < LOW := fun u hu => H.lF _ (by omega)
  rw [show plo + n - plo = n by omega]
  let C : ℕ → List Sr2bppIt := fun u => ((List.range' plo u).filter pd).map
    fun p => (kk, p, glo, ghi)
  have hC : ∀ u ≤ n, Pk ++ C u <+: sr2bppOrd G eOff pd := fun u hu =>
    (List.prefix_append_right_inj Pk |>.2 (sr2bpp_filter_map_prefix pd _ plo u n hu)).trans (by
      unfold sr2bppOrdK at hPk; rw [hplo, hphi, show plo + n - plo = n by omega] at hPk
      exact hPk)
  let I : ℕ → State → Prop := fun u σ => ∃ jk' μ', σ = ⟨frame (sr2bppDL nG ROWS GOFF E_OFF FLAG
    a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 g kk z ((plo + u : ℕ) : ℤ) (plo + n) glo ghi row jk'), μ'⟩ ∧
    J (Pk ++ C u) μ'
  refine Ends.whileConst I n (Tc + 35) ⟨jk, μ1, by simp, by simpa [C] using hJ⟩ ?_ ?_
    (by simp only [Cond.cost, Expr.cost]; nlinarith)
  · rintro u σ hu ⟨jk', μ', rfl, hJu⟩
    have hfz := H.frz _ _ hJu
    have hpu : plo + u < plo + n := by omega
    refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, sr2bppDL, frame]; omega, ?_⟩
    have hFL : μ' ((FLAG : ℤ) + ((plo : ℤ) + (u : ℤ))).toNat = μ (FLAG + (plo + u)) := by
      rw [show ((FLAG : ℤ) + ((plo : ℤ) + (u : ℤ))).toNat = FLAG + (plo + u) by omega]
      have hlt : FLAG + (plo + u) < LOW := by
        exact hpL u (by omega)
      exact hfz _ hlt
    have hCs : C (u + 1) = C u ++ (if pd (plo + u) then [(kk, plo + u, glo, ghi)] else []) :=
      sr2bpp_filter_map_succ pd _ plo u
    have hinc : ∀ (jk'' : ℤ) (μ'' : ℕ → ℤ), J (Pk ++ C (u + 1)) μ'' →
        Ends lim P d (.set 18 (v 18 +' k 1))
          ⟨frame (sr2bppDL nG ROWS GOFF E_OFF FLAG a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 g kk z
            ((plo + u : ℕ) : ℤ) (plo + n) glo ghi row jk''), μ''⟩ 4 (I (u + 1)) := by
      intro jk'' μ'' hJ''
      have hw : ((plo + u : ℕ) : ℤ) + 1 ≤ lim.word := by
        have := hpu; have := hpL u (by omega); have := H.sp; have := H.sw; omega
      refine Ends.set (by simp [Expr.Safe, sr2bppDL, frame, abs_le]; omega) (by simp [Expr.cost])
        ⟨jk'', μ'', ?_, hJ''⟩
      simp only [update_frame_setLocal, sr2bppDL]
      simp [setLocal, Expr.val, Op.eval, add_assoc]
    have hite : Ends lim P d (.ite (M (v 4 +' v 18) =' k 1)
        (.call iF [v 16, v 18, v 20, v 21, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13,
          v 14] 23) .skip)
        ⟨frame (sr2bppDL nG ROWS GOFF E_OFF FLAG a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 g kk z
          ((plo + u : ℕ) : ℤ) (plo + n) glo ghi row jk'), μ'⟩ (Tc + 30)
        (fun σ => ∃ jk'' μ'', σ = ⟨frame (sr2bppDL nG ROWS GOFF E_OFF FLAG a5 a6 a7 a8 a9 a10
          a11 a12 a13 a14 g kk z ((plo + u : ℕ) : ℤ) (plo + n) glo ghi row jk''), μ''⟩ ∧
          J (Pk ++ C (u + 1)) μ'') := by
      have hFu := hpL u (by omega)
      have hsafe : (Cond.eq (M (v 4 +' v 18)) (k 1)).Safe lim ⟨frame (sr2bppDL nG ROWS GOFF
          E_OFF FLAG a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 g kk z ((plo + u : ℕ) : ℤ) (plo + n) glo ghi
          row jk'), μ'⟩ := by
        simp [Cond.Safe, Expr.Safe, sr2bppDL, frame, Limits.Addr, abs_le]; omega
      by_cases hf : μ (FLAG + (plo + u)) = 1
      · have hpdt : pd (plo + u) = true := by simp [hpd, hf]
        rw [hpdt, if_pos rfl] at hCs
        refine Ends.ite (Tc + 20) hsafe (fun _ => ?_)
          (fun hc => absurd (by simp [Cond.Holds, sr2bppDL, frame, hFL, hf]) hc)
          (by simp [Cond.cost, Expr.cost]; omega)
        have hpre : Pk ++ C u ++ [(kk, plo + u, glo, ghi)] <+: sr2bppOrd G eOff pd := by
          rw [List.append_assoc, ← hCs]; exact hC (u + 1) (by omega)
        refine Ends.callTo (H.call _ _ _ hpre hJu) (fun r μ'' hJ'' => ⟨r, μ'', ?_, ?_⟩) ?_ H.dp
          (by simp [Expr.cost]; omega)
        · simp [sr2bppDL, setLocal]
        · rw [hCs, ← List.append_assoc]; exact hJ''
        · refine ⟨fun e he => ?_, ?_⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl <;> simp [Expr.Safe]
          · simp [sr2bppDL, frame, Expr.val]
      · have hpdf : pd (plo + u) = false := by simp [hpd, hf]
        rw [hpdf] at hCs
        simp only [Bool.false_eq_true, if_false, List.append_nil] at hCs
        refine Ends.ite (Tc + 20) hsafe
          (fun hc => absurd (by simpa [Cond.Holds, sr2bppDL, frame, hFL] using hc) hf)
          (fun _ => Ends.skip ⟨jk', μ', rfl, by rw [hCs]; exact hJu⟩)
          (by simp [Cond.cost, Expr.cost]; omega)
    exact Ends.seq _ _ (hite.mono le_rfl fun σ ⟨jk'', μ'', he, hJ''⟩ => he ▸ hinc jk'' μ'' hJ'')
      (by omega)
  · rintro σ ⟨jk', μ', rfl, hJn⟩
    refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, sr2bppDL, frame],
      jk', μ', ?_, ?_⟩
    · simp
    · unfold sr2bppOrdK; rw [hplo, hphi, show plo + n - plo = n by omega]; exact hJn

theorem sr2bppDL_eq (nG ROWS GOFF E_OFF FLAG : ℕ) (a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : ℤ)
    (g kk z p pe glo ghi row jk x : ℤ) :
    setLocal (sr2bppDL nG ROWS GOFF E_OFF FLAG a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 g kk z p pe glo
      ghi row jk) 22 x = sr2bppDL nG ROWS GOFF E_OFF FLAG a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 g kk
      z p pe glo ghi x jk ∧
    setLocal (sr2bppDL nG ROWS GOFF E_OFF FLAG a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 g kk z p pe glo
      ghi row jk) 18 x = sr2bppDL nG ROWS GOFF E_OFF FLAG a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 g kk
      z x pe glo ghi row jk ∧
    setLocal (sr2bppDL nG ROWS GOFF E_OFF FLAG a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 g kk z p pe glo
      ghi row jk) 19 x = sr2bppDL nG ROWS GOFF E_OFF FLAG a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 g kk
      z p x glo ghi row jk ∧
    setLocal (sr2bppDL nG ROWS GOFF E_OFF FLAG a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 g kk z p pe glo
      ghi row jk) 16 x = sr2bppDL nG ROWS GOFF E_OFF FLAG a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 g x
      z p pe glo ghi row jk ∧
    setLocal (sr2bppDL nG ROWS GOFF E_OFF FLAG a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 g kk z p pe glo
      ghi row jk) 15 x = sr2bppDL nG ROWS GOFF E_OFF FLAG a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 x kk
      z p pe glo ghi row jk ∧
    setLocal (sr2bppDL nG ROWS GOFF E_OFF FLAG a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 g kk z p pe glo
      ghi row jk) 20 x = sr2bppDL nG ROWS GOFF E_OFF FLAG a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 g kk
      z p pe x ghi row jk ∧
    setLocal (sr2bppDL nG ROWS GOFF E_OFF FLAG a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 g kk z p pe glo
      ghi row jk) 21 x = sr2bppDL nG ROWS GOFF E_OFF FLAG a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 g kk
      z p pe glo x row jk := by
  simp [sr2bppDL]

/-- Time of the position loops of a group. -/
def sr2bppKT {numR nB nG eb : ℕ} (G : Sr2bd2Grp numR nB nG eb) (eOff : ℕ → ℕ) (Tc k : ℕ) : ℕ :=
  (eOff (G.rowN k + 1) - eOff (G.rowN k)) * (Tc + 40) + 50

set_option maxHeartbeats 1000000 in
/-- The batch-index loop of group `g`. -/
theorem sr2bppDrvKL_ends (H : Sr2bppDrvHyp lim P d iF G eOff μ ROWS GOFF E_OFF FLAG LOW
    a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 J Tc) (g z p pe row jk : ℤ) (gg : ℕ) (hg : gg < nG)
    (Pg : List Sr2bppIt)
    (hPg : Pg ++ sr2bppOrdG G eOff (fun p => decide (μ (FLAG + p) = 1)) gg <+:
      sr2bppOrd G eOff (fun p => decide (μ (FLAG + p) = 1)))
    (μ1 : ℕ → ℤ) (hJ : J Pg μ1) :
    Ends lim P d (sr2bppDrvKL iF)
      ⟨frame (sr2bppDL nG ROWS GOFF E_OFF FLAG a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 g
        (G.goff gg) z p pe (G.goff gg) (G.goff (gg + 1)) row jk), μ1⟩
      (∑ t ∈ Finset.range (G.goff (gg + 1) - G.goff gg),
        (4 + sr2bppKT G eOff Tc (G.goff gg + t)) + 4)
      (fun σ => ∃ kk' p' pe' row' jk' μ', σ = ⟨frame (sr2bppDL nG ROWS GOFF E_OFF FLAG a5 a6 a7
        a8 a9 a10 a11 a12 a13 a14 g kk' z p' pe' (G.goff gg) (G.goff (gg + 1)) row' jk'), μ'⟩ ∧
        J (Pg ++ sr2bppOrdG G eOff (fun p => decide (μ (FLAG + p) = 1)) gg) μ') := by
  set pd : ℕ → Bool := fun p => decide (μ (FLAG + p) = 1) with hpd
  have hle : G.goff gg ≤ G.goff (gg + 1) := G.goff_mono gg hg
  have hnB : G.goff (gg + 1) ≤ nB := H.goff_le (by omega)
  have lR := H.lR; have lE := H.lE; have sp := H.sp; have sw := H.sw
  generalize hglo : G.goff gg = glo at hle hnB ⊢
  generalize hghi : G.goff (gg + 1) = ghi at hle hnB ⊢
  obtain ⟨m, hm⟩ : ∃ x, ghi = glo + x := ⟨ghi - glo, by omega⟩
  subst hm
  rw [show glo + m - glo = m by omega]
  let B : ℕ → List Sr2bppIt := fun t => (List.range' glo t).flatMap
    (sr2bppOrdK G eOff pd glo (glo + m))
  have hOG : sr2bppOrdG G eOff pd gg = B m := by
    unfold sr2bppOrdG; rw [hglo, hghi, show glo + m - glo = m by omega]
  let I : ℕ → State → Prop := fun t σ => ∃ p' pe' row' jk' μ', σ = ⟨frame (sr2bppDL nG ROWS
    GOFF E_OFF FLAG a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 g ((glo + t : ℕ) : ℤ) z p' pe' glo
    (glo + m : ℕ) row' jk'), μ'⟩ ∧ J (Pg ++ B t) μ'
  refine (Ends.while (Q := I m) I m (fun t => sr2bppKT G eOff Tc (glo + t))
    ⟨p, pe, row, jk, μ1, by simp, by simpa [B] using hJ⟩ ?_ ?_).mono
    (by simp only [Cond.cost, Expr.cost]; rfl) ?_
  · rintro t σ ht ⟨p', pe', row', jk', μ', rfl, hJt⟩
    have hfz := H.frz _ _ hJt
    set kk := glo + t with hkk
    have hk : kk < nB := by omega
    have hrN := H.rowN_lt hk
    obtain ⟨hmR, -⟩ := H.mem
    have hRw : μ' (ROWS + kk) = ((G.rowN kk : ℕ) : ℤ) := by
      rw [hfz (ROWS + kk) (by omega)]
      have := hmR ⟨kk, hk⟩
      simpa [Sr2bd2Grp.rowN, hk] using this
    have hE0 : μ' (E_OFF + G.rowN kk) = ((eOff (G.rowN kk) : ℕ) : ℤ) := by
      rw [hfz (E_OFF + G.rowN kk) (by omega)]
      exact H.eoff (G.rowN kk) (by omega)
    have hE1 : μ' (E_OFF + G.rowN kk + 1) = ((eOff (G.rowN kk + 1) : ℕ) : ℤ) := by
      rw [hfz (E_OFF + G.rowN kk + 1) (by omega)]
      exact H.eoff (G.rowN kk + 1) (by omega)
    have hww : ∀ a : ℕ, a ≤ LOW → ((a : ℕ) : ℤ) ≤ lim.word := fun a ha => by
      have := H.sp; have := H.sw; omega
    have hpre : Pg ++ B t ++ sr2bppOrdK G eOff pd glo (glo + m) kk <+: sr2bppOrd G eOff pd := by
      refine List.IsPrefix.trans ?_ hPg
      rw [List.append_assoc, List.prefix_append_right_inj, hOG]
      rw [show B t ++ sr2bppOrdK G eOff pd glo (glo + m) kk = B (t + 1) from
        (sr2bpp_flatMap_succ _ _ _).symm]
      exact sr2bpp_flatMap_prefix _ (sr2bpp_range'_prefix _ _ _ (by omega))
    have hPL := sr2bppDrvPL_ends H g z (G.rowN kk : ℤ) jk' kk glo (glo + m) hk (Pg ++ B t) hpre
      μ' hJt
    refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, sr2bppDL, frame]; omega, ?_⟩
    unfold sr2bppKT
    refine Ends.setToThen (G.rowN kk : ℤ) ?_
      (sr_gv_load (sr_gv_addN (sr_gv_var rfl) (sr_gv_var rfl) (hww _ (by omega))) (by omega) hRw)
      (by simp [Expr.cost])
    rw [(sr2bppDL_eq ..).1]
    refine Ends.setToThen (eOff (G.rowN kk) : ℤ) ?_
      (sr_gv_load (sr_gv_addN (sr_gv_var rfl) (sr_gv_var rfl) (hww _ (by omega))) (by omega) hE0)
      (by simp [Expr.cost])
    rw [(sr2bppDL_eq ..).2.1]
    refine Ends.setToThen (eOff (G.rowN kk + 1) : ℤ) ?_
      (sr_gv_load (sr_gv_addN (sr_gv_addN (sr_gv_var rfl) (sr_gv_var rfl) (hww _ (by omega)))
        (sr_gv_const (hww 1 (by omega))) (hww _ (by omega))) (by omega) hE1)
      (by simp [Expr.cost])
    rw [(sr2bppDL_eq ..).2.2.1]
    refine Ends.seq ((eOff (G.rowN kk + 1) - eOff (G.rowN kk)) * (Tc + 40) + 4) 6
      (hPL.mono le_rfl fun σ ⟨jk'', μ'', he, hJ''⟩ => he ▸ ?_) (by simp [Expr.cost])
    refine Ends.set (by simp [Expr.Safe, sr2bppDL, frame, abs_le]; omega) (by simp [Expr.cost])
      ⟨eOff (G.rowN kk + 1), eOff (G.rowN kk + 1), G.rowN kk, jk'', μ'', ?_, ?_⟩
    · simp only [update_frame_setLocal, sr2bppDL]
      simp [setLocal, Expr.val, Op.eval, frame, hkk, add_assoc]
    · have : B (t + 1) = B t ++ sr2bppOrdK G eOff pd glo (glo + m) kk := sr2bpp_flatMap_succ _ _ _
      rw [this, ← List.append_assoc]; exact hJ''
  · rintro σ ⟨p', pe', row', jk', μ', rfl, hJm⟩
    exact ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, sr2bppDL, frame],
      p', pe', row', jk', μ', rfl, hJm⟩
  · rintro σ ⟨p', pe', row', jk', μ', rfl, hJm⟩
    exact ⟨_, p', pe', row', jk', μ', rfl, by rw [hOG]; exact hJm⟩

/-- Time of the batch-index loop of group `g`. -/
def sr2bppGT {numR nB nG eb : ℕ} (G : Sr2bd2Grp numR nB nG eb) (eOff : ℕ → ℕ) (Tc g : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (G.goff (g + 1) - G.goff g), (4 + sr2bppKT G eOff Tc (G.goff g + t)) + 4

set_option maxHeartbeats 1000000 in
/-- The group loop. -/
theorem sr2bppDrvGL_ends (H : Sr2bppDrvHyp lim P d iF G eOff μ ROWS GOFF E_OFF FLAG LOW
    a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 J Tc) (hJ : J [] μ) :
    Ends lim P d (sr2bppDrvGL iF)
      ⟨frame (sr2bppDL nG ROWS GOFF E_OFF FLAG a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 0 0 0 0 0 0 0 0
        0), μ⟩
      (∑ g ∈ Finset.range nG, (4 + (sr2bppGT G eOff Tc g + 30)) + 4)
      (fun σ => J (sr2bppOrd G eOff (fun p => decide (μ (FLAG + p) = 1))) σ.mem) := by
  set pd : ℕ → Bool := fun p => decide (μ (FLAG + p) = 1) with hpd
  have lG := H.lG; have sp := H.sp; have sw := H.sw
  have hww : ∀ a : ℕ, a ≤ LOW → ((a : ℕ) : ℤ) ≤ lim.word := fun a ha => by omega
  let A : ℕ → List Sr2bppIt := fun g => (List.range g).flatMap (sr2bppOrdG G eOff pd)
  let I : ℕ → State → Prop := fun g σ => ∃ kk p pe glo ghi row jk μ', σ = ⟨frame (sr2bppDL nG
    ROWS GOFF E_OFF FLAG a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 (g : ℤ) kk 0 p pe glo ghi row jk),
    μ'⟩ ∧ J (A g) μ'
  refine (Ends.while (Q := I nG) I nG (fun g => sr2bppGT G eOff Tc g + 30)
    ⟨0, 0, 0, 0, 0, 0, 0, μ, by simp, by simpa [A] using hJ⟩ ?_ ?_).mono
    (by simp only [Cond.cost, Expr.cost]; rfl) ?_
  · rintro g σ hg ⟨kk, p, pe, glo, ghi, row, jk, μ', rfl, hJg⟩
    have hfz := H.frz _ _ hJg
    obtain ⟨-, hmG⟩ := H.mem
    have hG0 : μ' (GOFF + g) = ((G.goff g : ℕ) : ℤ) := by
      rw [hfz (GOFF + g) (by omega)]; exact hmG g (by omega)
    have hG1 : μ' (GOFF + g + 1) = ((G.goff (g + 1) : ℕ) : ℤ) := by
      rw [hfz (GOFF + g + 1) (by omega)]; exact hmG (g + 1) (by omega)
    have hpre : A g ++ sr2bppOrdG G eOff pd g <+: sr2bppOrd G eOff pd :=
      sr2bpp_ord_prefix G eOff pd g hg
    have hKL := sr2bppDrvKL_ends H (g : ℤ) 0 p pe row jk g hg (A g) hpre μ' hJg
    refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, sr2bppDL, frame]; omega, ?_⟩
    unfold sr2bppGT
    refine Ends.setToThen (G.goff g : ℤ) ?_
      (sr_gv_load (sr_gv_addN (sr_gv_var rfl) (sr_gv_var rfl) (hww _ (by omega))) (by omega) hG0)
      (by simp [Expr.cost])
    rw [(sr2bppDL_eq ..).2.2.2.2.2.1]
    refine Ends.setToThen (G.goff (g + 1) : ℤ) ?_
      (sr_gv_load (sr_gv_addN (sr_gv_addN (sr_gv_var rfl) (sr_gv_var rfl) (hww _ (by omega)))
        (sr_gv_const (hww 1 (by omega))) (hww _ (by omega))) (by omega) hG1)
      (by simp [Expr.cost])
    rw [(sr2bppDL_eq ..).2.2.2.2.2.2]
    refine Ends.setToThen (G.goff g : ℤ) ?_ (sr_gv_var rfl) (by simp [Expr.cost])
    rw [(sr2bppDL_eq ..).2.2.2.1]
    refine Ends.seq (sr2bppGT G eOff Tc g) 6
      (hKL.mono le_rfl fun σ ⟨kk', p', pe', row', jk', μ'', he, hJ''⟩ => he ▸ ?_)
      (by unfold sr2bppGT; simp [Expr.cost])
    have hgw : ((g : ℤ) + 1) ≤ lim.word := by
      have := H.goff_le (g := nG) le_rfl; have := H.lG; omega
    refine Ends.set (by simp [Expr.Safe, sr2bppDL, frame, abs_le]; omega) (by simp [Expr.cost])
      ⟨kk', p', pe', G.goff g, G.goff (g + 1), row', jk', μ'', ?_, ?_⟩
    · simp only [update_frame_setLocal, sr2bppDL]
      simp [setLocal, Expr.val, Op.eval]
    · have : A (g + 1) = A g ++ sr2bppOrdG G eOff pd g := by
        simp only [A, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [this]; exact hJ''
  · rintro σ ⟨kk, p, pe, glo, ghi, row, jk, μ', rfl, hJm⟩
    exact ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, sr2bppDL, frame],
      kk, p, pe, glo, ghi, row, jk, μ', rfl, hJm⟩
  · rintro σ ⟨kk, p, pe, glo, ghi, row, jk, μ', rfl, hJm⟩
    exact hJm

theorem sr2bpp_time_le {numR nB nG eb : ℕ} (G : Sr2bd2Grp numR nB nG eb) (eOff : ℕ → ℕ)
    (Tc : ℕ) :
    2 + ((∑ g ∈ Finset.range nG, (4 + (sr2bppGT G eOff Tc g + 30)) + 4) + 2) ≤
      sr2bppDrvTime G eOff Tc := by
  unfold sr2bppDrvTime
  have : ∀ g ∈ Finset.range nG, 4 + (sr2bppGT G eOff Tc g + 30) ≤
      60 + ∑ k ∈ Finset.Ico (G.goff g) (G.goff (g + 1)),
        (60 + (eOff (G.rowN k + 1) - eOff (G.rowN k)) * (Tc + 40)) := by
    intro g _
    unfold sr2bppGT sr2bppKT
    rw [Finset.sum_Ico_eq_sum_range]
    have : ∑ t ∈ Finset.range (G.goff (g + 1) - G.goff g),
        (4 + ((eOff (G.rowN (G.goff g + t) + 1) - eOff (G.rowN (G.goff g + t))) * (Tc + 40) + 50))
        ≤ ∑ t ∈ Finset.range (G.goff (g + 1) - G.goff g),
        (60 + (eOff (G.rowN (G.goff g + t) + 1) - eOff (G.rowN (G.goff g + t))) * (Tc + 40)) :=
      Finset.sum_le_sum fun t _ => by omega
    omega
  have h2 := Finset.sum_le_sum this
  omega

/-- **The driver.** -/
theorem sr2bppDrv_meets {iD : ℕ} (H : Sr2bppDrvHyp lim P d iF G eOff μ ROWS GOFF E_OFF FLAG LOW
    a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 J Tc) (hP : P[iD]? = some (sr2bppDrvBody iF))
    (hJ : J [] μ) :
    Meets lim P iD d [(nG : ℤ), (ROWS : ℤ), (GOFF : ℤ), (E_OFF : ℤ), (FLAG : ℤ), a5, a6, a7, a8,
      a9, a10, a11, a12, a13, a14] μ (sr2bppDrvTime G eOff Tc)
      (fun _ μ' => J (sr2bppOrd G eOff (fun p => decide (μ (FLAG + p) = 1))) μ') := by
  refine Meets.of_body hP ?_
  unfold sr2bppDrvBody
  have hsw := H.sw
  have hT := sr2bpp_time_le G eOff Tc
  refine Ends.setToThen 0 ?_ (sr_gv_const (by have := H.sp; omega)) (by simp [Expr.cost]; omega)
  have hfr : frame (setLocal [(nG : ℤ), (ROWS : ℤ), (GOFF : ℤ), (E_OFF : ℤ), (FLAG : ℤ), a5, a6,
      a7, a8, a9, a10, a11, a12, a13, a14] 15 0) =
      frame (sr2bppDL nG ROWS GOFF E_OFF FLAG a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 0 0 0 0 0 0 0 0
        0) := by
    rw [show sr2bppDL nG ROWS GOFF E_OFF FLAG a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 0 0 0 0 0 0 0 0
      0 = setLocal [(nG : ℤ), (ROWS : ℤ), (GOFF : ℤ), (E_OFF : ℤ), (FLAG : ℤ), a5, a6,
      a7, a8, a9, a10, a11, a12, a13, a14] 15 0 ++ List.replicate 8 0 by simp [sr2bppDL],
      frame_append_zeros]
  rw [hfr]
  refine Ends.seq _ 2 ((sr2bppDrvGL_ends H hJ).mono le_rfl fun σ h => ?_)
    (by simp [Expr.cost]; omega)
  exact Ends.set (by simp [Expr.Safe]; omega) (by simp [Expr.cost]) h

end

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
# Shared-rows 2.8532298: S1b-2a phases, the edge records (`ModSr2BandRound2PhaseEdge`)

`sr2bpeBody`, the driver callee of the first pass. Args `0 k, 1 p, 2 glo, 3 ghi, 4 HIST, 5 numI,
6 Q, 7 ROWS, 8 E_I, 9 E_D, 10 EA, 11 NXT, 12 HEAD, 13 ECNT`. For every `k' ∈ [glo, ghi)`, `k' ≠ k`:
with `E = M[ECNT]`, write the record `EA[6E ..] = (k, k', HIST + (ROWS[k']·numI + E_I[p])·Q,
E_D[p], 0, 0)`, push `E` on the list of `max k k'` (`NXT[E] := HEAD[m]; HEAD[m] := E`) and
`M[ECNT] := E + 1`. Locals: `14 i, 15 e, 16 k', 17 E, 18 EA + 6E, 19 m`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

def sr2bpeRec : Stmt :=
  .set 17 (M (v 13)) ;;
  .set 18 (v 10 +' (v 17 +' v 17 +' v 17 +' v 17 +' v 17 +' v 17)) ;;
  .store (v 18) (v 0) ;;
  .store (v 18 +' k 1) (v 16) ;;
  .store (v 18 +' k 2) (v 4 +' (M (v 7 +' v 16) *' v 5 +' v 14) *' v 6) ;;
  .store (v 18 +' k 3) (v 15) ;;
  .store (v 18 +' k 4) (k 0) ;;
  .store (v 18 +' k 5) (k 0) ;;
  .ite (v 0 <' v 16) (.set 19 (v 16)) (.set 19 (v 0)) ;;
  .store (v 11 +' v 17) (M (v 12 +' v 19)) ;;
  .store (v 12 +' v 19) (v 17) ;;
  .store (v 13) (v 17 +' k 1)

def sr2bpeBody : Stmt :=
  .set 14 (M (v 8 +' v 1)) ;;
  .set 15 (M (v 9 +' v 1)) ;;
  .set 16 (v 2) ;;
  .while (v 16 <' v 3)
    (.ite (v 16 =' v 0) .skip sr2bpeRec ;;
     .set 16 (v 16 +' k 1)) ;;
  .set 0 (k 0)

/-- The max endpoint of edge `idx` of `L`. -/
def sr2bpeMx (L : List (ℕ × ℕ × ℕ)) (idx : ℕ) : ℕ :=
  max (L.getD idx (0, 0, 0)).1 (L.getD idx (0, 0, 0)).2.1

/-- The record fields. -/
def sr2bpeQlo (rowN fI : ℕ → ℕ) (HIST numI Q : ℕ) (y : ℕ × ℕ × ℕ) : ℕ :=
  HIST + (rowN y.2.1 * numI + fI y.2.2) * Q

/-- The invariant of the edge records over the list `L` of edges written so far. -/
def Sr2bpeInv (μ0 μ : ℕ → ℤ) (rowN fI fD : ℕ → ℕ) (HIST numI Q EA NXT HEAD ECNT nB : ℕ)
    (L : List (ℕ × ℕ × ℕ)) : Prop :=
  μ ECNT = (L.length : ℤ) ∧
  (∀ idx (h : idx < L.length), μ (EA + 6 * idx) = (L[idx].1 : ℤ) ∧
    μ (EA + 6 * idx + 1) = (L[idx].2.1 : ℤ) ∧
    μ (EA + 6 * idx + 2) = (sr2bpeQlo rowN fI HIST numI Q L[idx] : ℤ) ∧
    μ (EA + 6 * idx + 3) = (fD L[idx].2.2 : ℤ) ∧ μ (EA + 6 * idx + 4) = 0 ∧
    μ (EA + 6 * idx + 5) = 0) ∧
  (∀ c < nB, Sr2lcpLL μ NXT (μ (HEAD + c)) (sr2lcpBk (sr2bpeMx L) L.length c)) ∧
  ∀ a, a ≠ ECNT → (a < EA ∨ EA + 6 * L.length ≤ a) → (a < NXT ∨ NXT + L.length ≤ a) →
    (a < HEAD ∨ HEAD + nB ≤ a) → μ a = μ0 a

theorem sr2bpe_bk_congr (f f' : ℕ → ℕ) (n c : ℕ) (h : ∀ i < n, f i = f' i) :
    sr2lcpBk f n c = sr2lcpBk f' n c := by
  unfold sr2lcpBk
  congr 1
  refine List.filter_congr fun i hi => ?_
  rw [h i (List.mem_range.1 hi)]

theorem sr2bpe_mx_append (L : List (ℕ × ℕ × ℕ)) (y : ℕ × ℕ × ℕ) :
    (∀ i < L.length, sr2bpeMx (L ++ [y]) i = sr2bpeMx L i) ∧
      sr2bpeMx (L ++ [y]) L.length = max y.1 y.2.1 := by
  refine ⟨fun i hi => ?_, ?_⟩
  · unfold sr2bpeMx; rw [List.getD_append _ _ _ _ hi]
  · unfold sr2bpeMx; simp

/-- Pushing the edge `y = (k, k', p)`: the invariant for `L ++ [y]` from the memory after the
writes. -/
theorem sr2bpe_push {μ0 μ μ' : ℕ → ℤ} {rowN fI fD : ℕ → ℕ} {HIST numI Q EA NXT HEAD ECNT nB : ℕ}
    {L : List (ℕ × ℕ × ℕ)} (hI : Sr2bpeInv μ0 μ rowN fI fD HIST numI Q EA NXT HEAD ECNT nB L)
    (y : ℕ × ℕ × ℕ) (hy : max y.1 y.2.1 < nB)
    (hl1 : ECNT < HEAD) (hl2 : HEAD + nB ≤ NXT) (hl3 : NXT + L.length + 1 ≤ EA)
    (w0 : μ' (EA + 6 * L.length) = (y.1 : ℤ)) (w1 : μ' (EA + 6 * L.length + 1) = (y.2.1 : ℤ))
    (w2 : μ' (EA + 6 * L.length + 2) = (sr2bpeQlo rowN fI HIST numI Q y : ℤ))
    (w3 : μ' (EA + 6 * L.length + 3) = (fD y.2.2 : ℤ)) (w4 : μ' (EA + 6 * L.length + 4) = 0)
    (w5 : μ' (EA + 6 * L.length + 5) = 0) (wN : μ' (NXT + L.length) = μ (HEAD + max y.1 y.2.1))
    (wH : μ' (HEAD + max y.1 y.2.1) = (L.length : ℤ)) (wC : μ' ECNT = (L.length : ℤ) + 1)
    (wo : ∀ a, (a < EA + 6 * L.length ∨ EA + 6 * L.length + 6 ≤ a) → a ≠ NXT + L.length →
      a ≠ HEAD + max y.1 y.2.1 → a ≠ ECNT → μ' a = μ a) :
    Sr2bpeInv μ0 μ' rowN fI fD HIST numI Q EA NXT HEAD ECNT nB (L ++ [y]) := by
  obtain ⟨h0, hrec, hbk, hout⟩ := hI
  obtain ⟨hmx1, hmx2⟩ := sr2bpe_mx_append L y
  refine ⟨by simp [wC], fun idx hidx => ?_, fun c hc => ?_, fun a h1 h2 h3 h4 => ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil] at hidx
    rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with h | rfl
    · obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hrec idx h
      rw [List.getElem_append_left h]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [wo _ (by omega) (by omega) (by omega) (by omega)] <;>
        assumption
    · rw [List.getElem_append_right (by omega)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      exact ⟨w0, w1, w2, w3, w4, w5⟩
  · rw [List.length_append, List.length_singleton, sr2lcpBk_succ, hmx2,
      sr2bpe_bk_congr _ (sr2bpeMx L) L.length c hmx1]
    have hagree : ∀ q ∈ sr2lcpBk (sr2bpeMx L) L.length c, μ' (NXT + q) = μ (NXT + q) := by
      intro q hq
      have := (sr2lcpBk_mem _ _ _ _).1 hq
      exact wo _ (by omega) (by omega) (by omega) (by omega)
    by_cases hcm : max y.1 y.2.1 = c
    · rw [if_pos hcm]
      refine ⟨by rw [← hcm, wH], ?_⟩
      rw [wN, hcm]
      exact Sr2lcpLL.congr _ _ (fun q hq => hagree q hq) (hbk c hc)
    · rw [if_neg hcm, wo _ (by omega) (by omega) (by omega) (by omega)]
      exact Sr2lcpLL.congr _ _ (fun q hq => hagree q hq) (hbk c hc)
  · simp only [List.length_append, List.length_singleton] at h2 h3
    rw [wo _ (by omega) (by omega) (by omega) h1]
    exact hout a h1 (by omega) (by omega) h4

/-- The locals of the edge callee. -/
def sr2bpeEL (k p glo ghi HIST numI Q ROWS E_I E_D EA NXT HEAD ECNT : ℕ) (i e k' E b m : ℤ) :
    List ℤ :=
  [(k : ℤ), (p : ℤ), (glo : ℤ), (ghi : ℤ), (HIST : ℤ), (numI : ℤ), (Q : ℤ), (ROWS : ℤ), (E_I : ℤ),
    (E_D : ℤ), (EA : ℤ), (NXT : ℤ), (HEAD : ℤ), (ECNT : ℤ), i, e, k', E, b, m]

/-- Layout and input facts of the edge callee. -/
structure Sr2bpeHyp (lim : Limits) (μ0 : ℕ → ℤ) (rowN : ℕ → ℕ)
    (HIST numI Q ROWS EA NXT HEAD ECNT nB numR Emax LOW : ℕ) : Prop where
  rows : ∀ k' < nB, μ0 (ROWS + k') = (rowN k' : ℤ) ∧ rowN k' < numR
  lR : ROWS + nB ≤ LOW
  lH : HIST + numR * numI * Q ≤ LOW
  lC : LOW ≤ ECNT
  lCH : ECNT < HEAD
  lHN : HEAD + nB ≤ NXT
  lNE : NXT + Emax ≤ EA
  sp : EA + 6 * Emax ≤ lim.space
  sw : (lim.space : ℤ) ≤ lim.word
  w6 : (6 : ℤ) ≤ lim.word
  Qpos : 0 < Q

theorem sr2bpe_frz {μ0 μ : ℕ → ℤ} {rowN fI fD : ℕ → ℕ} {HIST numI Q EA NXT HEAD ECNT nB : ℕ}
    {L : List (ℕ × ℕ × ℕ)} (hI : Sr2bpeInv μ0 μ rowN fI fD HIST numI Q EA NXT HEAD ECNT nB L)
    {LOW : ℕ} (h1 : LOW ≤ ECNT) (h2 : ECNT < HEAD) (h3 : HEAD + nB ≤ NXT) (h4 : NXT ≤ EA) :
    ∀ a < LOW, μ a = μ0 a := fun a ha => hI.2.2.2 a (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 2000000 in
/-- One edge record and push. -/
theorem sr2bpeRec_ends {lim : Limits} {P : Program} {d : ℕ} {μ0 μ : ℕ → ℤ}
    {rowN fI fD : ℕ → ℕ} {HIST numI Q ROWS E_I E_D EA NXT HEAD ECNT nB numR Emax LOW : ℕ}
    (H : Sr2bpeHyp lim μ0 rowN HIST numI Q ROWS EA NXT HEAD ECNT nB numR Emax LOW)
    {L : List (ℕ × ℕ × ℕ)} (hI : Sr2bpeInv μ0 μ rowN fI fD HIST numI Q EA NXT HEAD ECNT nB L)
    (k p glo ghi k' : ℕ) (hk : k < nB) (hk' : k' < nB) (hne : k' ≠ k) (hi : fI p < numI)
    (he : fD p < Q) (hlen : L.length + 1 ≤ Emax) (E0 b0 m0 : ℤ) :
    Ends lim P d sr2bpeRec
      ⟨frame (sr2bpeEL k p glo ghi HIST numI Q ROWS E_I E_D EA NXT HEAD ECNT (fI p) (fD p) k'
        E0 b0 m0), μ⟩ 150
      (fun σ => ∃ b' m' μ', σ = ⟨frame (sr2bpeEL k p glo ghi HIST numI Q ROWS E_I E_D EA NXT
        HEAD ECNT (fI p) (fD p) k' (L.length : ℤ) b' m'), μ'⟩ ∧
        Sr2bpeInv μ0 μ' rowN fI fD HIST numI Q EA NXT HEAD ECNT nB (L ++ [(k, k', p)])) := by
  obtain ⟨hrows, lR, lH, lC, lCH, lHN, lNE, sp, sw, w6, hQ⟩ := H
  have hww : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word := fun a ha => by omega
  have hc : ∀ c : ℕ, c ≤ 6 → ((c : ℕ) : ℤ) ≤ lim.word := fun c hc => by omega
  set n := L.length with hn
  obtain ⟨hr, hrN⟩ := hrows k' hk'
  have hfz := sr2bpe_frz hI lC lCH lHN (by omega)
  have hRk : μ (ROWS + k') = (rowN k' : ℤ) := by rw [hfz _ (by omega)]; exact hr
  have hq1 : rowN k' * numI + fI p < numR * numI := by nlinarith
  have hq2 : (rowN k' * numI + fI p) * Q + Q ≤ numR * numI * Q := by
    have := Nat.mul_le_mul_right Q (show rowN k' * numI + fI p + 1 ≤ numR * numI by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  have hq3 : numR * numI ≤ numR * numI * Q := Nat.le_mul_of_pos_right _ hQ
  set qlo := sr2bpeQlo rowN fI HIST numI Q (k, k', p) with hqlo
  have hqv : qlo = HIST + (rowN k' * numI + fI p) * Q := rfl
  have hE : μ ECNT = (n : ℤ) := hI.1
  have h6 : n + n + n + n + n + n = 6 * n := by ring
  unfold sr2bpeRec
  refine Ends.setToThen (n : ℤ) ?_ (sr_gv_load (sr_gv_var rfl) (by omega) hE)
    (by simp [Expr.cost])
  refine Ends.setToThen ((EA + 6 * n : ℕ) : ℤ) ?_
    (by rw [← h6]; exact sr_gv_addN (sr_gv_var rfl) (sr_gv_addN (sr_gv_addN (sr_gv_addN
      (sr_gv_addN (sr_gv_addN (sr_gv_var rfl) (sr_gv_var rfl) (hww _ (by omega)))
      (sr_gv_var rfl) (hww _ (by omega))) (sr_gv_var rfl) (hww _ (by omega))) (sr_gv_var rfl)
      (hww _ (by omega))) (sr_gv_var rfl) (hww _ (by omega))) (hww _ (by omega)))
    (by simp [Expr.cost])
  simp only [sr2bpeEL, setLocal]
  set b := EA + 6 * n with hb
  have hbs : b + 6 ≤ lim.space := by omega
  refine Ends.storeToThen b (k : ℤ) ?_ ⟨sr_gv_var rfl, sr_gv_var rfl, by omega⟩
    (by simp [Expr.cost])
  refine Ends.storeToThen (b + 1) (k' : ℤ) ?_
    ⟨sr_gv_addN (sr_gv_var rfl) (sr_gv_const (hc 1 (by omega))) (hww _ (by omega)),
      sr_gv_var rfl, by omega⟩ (by simp [Expr.cost])
  have hR2 : Function.update (Function.update μ b (k : ℤ)) (b + 1) (k' : ℤ) (ROWS + k') =
      (rowN k' : ℤ) := by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hRk
  refine Ends.storeToThen (b + 2) (qlo : ℤ) ?_
    ⟨sr_gv_addN (sr_gv_var rfl) (sr_gv_const (hc 2 (by omega))) (hww _ (by omega)),
      by rw [hqv]; exact sr_gv_addN (sr_gv_var rfl) (sr_gv_mulN (sr_gv_addN (sr_gv_mulN
        (sr_gv_load (sr_gv_addN (sr_gv_var rfl) (sr_gv_var rfl) (hww _ (by omega))) (by omega) hR2)
        (sr_gv_var rfl) (hww _ (by nlinarith))) (sr_gv_var rfl) (hww _ (by nlinarith)))
        (sr_gv_var rfl) (hww _ (by nlinarith))) (hww _ (by omega)), by omega⟩
    (by simp [Expr.cost])
  refine Ends.storeToThen (b + 3) (fD p : ℤ) ?_
    ⟨sr_gv_addN (sr_gv_var rfl) (sr_gv_const (hc 3 (by omega))) (hww _ (by omega)),
      sr_gv_var rfl, by omega⟩ (by simp [Expr.cost])
  refine Ends.storeToThen (b + 4) ((0 : ℕ) : ℤ) ?_
    ⟨sr_gv_addN (sr_gv_var rfl) (sr_gv_const (hc 4 (by omega))) (hww _ (by omega)),
      sr_gv_const (hc 0 (by omega)), by omega⟩ (by simp [Expr.cost])
  refine Ends.storeToThen (b + 5) ((0 : ℕ) : ℤ) ?_
    ⟨sr_gv_addN (sr_gv_var rfl) (sr_gv_const (hc 5 (by omega))) (hww _ (by omega)),
      sr_gv_const (hc 0 (by omega)), by omega⟩ (by simp [Expr.cost])
  set μ6 := Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update μ b (k : ℤ)) (b + 1) (k' : ℤ)) (b + 2) (qlo : ℤ)) (b + 3) (fD p : ℤ))
    (b + 4) ((0 : ℕ) : ℤ)) (b + 5) ((0 : ℕ) : ℤ) with hμ6
  set m := max k k' with hm
  have hmB : m < nB := by omega
  have hite : Ends lim P d (.ite (v 0 <' v 16) (.set 19 (v 16)) (.set 19 (v 0)))
      ⟨frame [(k : ℤ), (p : ℤ), (glo : ℤ), (ghi : ℤ), (HIST : ℤ), (numI : ℤ), (Q : ℤ),
        (ROWS : ℤ), (E_I : ℤ), (E_D : ℤ), (EA : ℤ), (NXT : ℤ), (HEAD : ℤ), (ECNT : ℤ),
        (fI p : ℤ), (fD p : ℤ), (k' : ℤ), (n : ℤ), (b : ℤ), m0], μ6⟩ 6
      (fun σ => σ = ⟨frame [(k : ℤ), (p : ℤ), (glo : ℤ), (ghi : ℤ), (HIST : ℤ), (numI : ℤ),
        (Q : ℤ), (ROWS : ℤ), (E_I : ℤ), (E_D : ℤ), (EA : ℤ), (NXT : ℤ), (HEAD : ℤ), (ECNT : ℤ),
        (fI p : ℤ), (fD p : ℤ), (k' : ℤ), (n : ℤ), (b : ℤ), (m : ℤ)], μ6⟩) := by
    refine Ends.ite 2 (by simp [Cond.Safe, Expr.Safe]) (fun hc => ?_) (fun hc => ?_)
      (by simp [Cond.cost, Expr.cost])
    · have h1 : k < k' := by simp [Cond.Holds, frame] at hc; exact_mod_cast hc
      refine Ends.set (by simp [Expr.Safe]) (by simp [Expr.cost]) ?_
      simp only [update_frame_setLocal]
      simp [setLocal, Expr.val, frame, hm, max_eq_right h1.le]
    · have h1 : ¬ k < k' := by
        intro h; apply hc; simp [Cond.Holds, frame]; exact_mod_cast h
      refine Ends.set (by simp [Expr.Safe]) (by simp [Expr.cost]) ?_
      simp only [update_frame_setLocal]
      simp [setLocal, Expr.val, frame, hm, max_eq_left (not_lt.1 h1)]
  refine Ends.pieceThen hite (fun σ h => ?_) (by simp [Expr.cost])
  subst h
  have hH6 : μ6 (HEAD + m) = μ (HEAD + m) := by
    simp only [hμ6, Function.update_apply]
    repeat rw [if_neg (by omega)]
  refine Ends.storeToThen (NXT + n) (μ (HEAD + m)) ?_
    ⟨sr_gv_addN (sr_gv_var rfl) (sr_gv_var rfl) (hww _ (by omega)),
      sr_gv_load (sr_gv_addN (sr_gv_var rfl) (sr_gv_var rfl) (hww _ (by omega))) (by omega) hH6,
      by omega⟩ (by simp [Expr.cost])
  refine Ends.storeToThen (HEAD + m) (n : ℤ) ?_
    ⟨sr_gv_addN (sr_gv_var rfl) (sr_gv_var rfl) (hww _ (by omega)), sr_gv_var rfl, by omega⟩
    (by simp [Expr.cost])
  refine Ends.storeTo ECNT ((n + 1 : ℕ) : ℤ) ?_
    ⟨sr_gv_var rfl, sr_gv_addN (sr_gv_var rfl) (sr_gv_const (hc 1 (by omega))) (hww _ (by omega)),
      by omega⟩ (by simp [Expr.cost])
  refine ⟨b, m, _, rfl, ?_⟩
  refine sr2bpe_push hI (k, k', p) (by simp only; omega) lCH lHN (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ <;> simp only [Function.update_apply, ← hn, ← hb, ← hm]
  all_goals first
    | (intro a h1 h2 h3 h4; simp only [hμ6, Function.update_apply]
       split_ifs <;> first | rfl | (exfalso; omega))
    | (simp only [hμ6, Function.update_apply]
       split_ifs <;> first | rfl | (exfalso; omega) | (push_cast; ring) | simp_all)

/-- The edges of the item `(k, p, glo, ·)` over the first `t` rows. -/
def sr2bpeEdT (k p glo t : ℕ) : List (ℕ × ℕ × ℕ) :=
  ((List.range' glo t).filter (fun k' => k' ≠ k)).map fun k' => (k, k', p)

theorem sr2bpeEdT_succ (k p glo t : ℕ) :
    sr2bpeEdT k p glo (t + 1) =
      sr2bpeEdT k p glo t ++ (if glo + t ≠ k then [(k, glo + t, p)] else []) := by
  unfold sr2bpeEdT
  rw [sr2bpp_filter_map_succ]
  simp

theorem sr2bpeEdT_len (k p glo t : ℕ) : (sr2bpeEdT k p glo t).length ≤ t := by
  unfold sr2bpeEdT
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

/-- Time of the edge callee. -/
def sr2bpeTime (n : ℕ) : ℕ := n * 164 + 30

set_option maxHeartbeats 1000000 in
/-- **The edge callee.** -/
theorem sr2bpe_meets {lim : Limits} {P : Program} {iE d : ℕ} (hP : P[iE]? = some sr2bpeBody)
    {μ0 μ : ℕ → ℤ}
    {rowN fI fD : ℕ → ℕ} {HIST numI Q ROWS E_I E_D EA NXT HEAD ECNT nB numR Emax LOW : ℕ}
    (H : Sr2bpeHyp lim μ0 rowN HIST numI Q ROWS EA NXT HEAD ECNT nB numR Emax LOW)
    {L : List (ℕ × ℕ × ℕ)} (hI : Sr2bpeInv μ0 μ rowN fI fD HIST numI Q EA NXT HEAD ECNT nB L)
    (k p glo ghi : ℕ) (hk : k < nB) (hgh : glo ≤ ghi) (hghi : ghi ≤ nB) (hi : fI p < numI)
    (he : fD p < Q) (hEI : E_I + p < LOW) (hED : E_D + p < LOW)
    (hvI : μ0 (E_I + p) = (fI p : ℤ)) (hvD : μ0 (E_D + p) = (fD p : ℤ))
    (hlen : L.length + (ghi - glo) ≤ Emax) :
    Meets lim P iE d [(k : ℤ), (p : ℤ), (glo : ℤ), (ghi : ℤ), (HIST : ℤ), (numI : ℤ), (Q : ℤ),
      (ROWS : ℤ), (E_I : ℤ), (E_D : ℤ), (EA : ℤ), (NXT : ℤ), (HEAD : ℤ), (ECNT : ℤ)] μ
      (sr2bpeTime (ghi - glo))
      (fun _ μ' => Sr2bpeInv μ0 μ' rowN fI fD HIST numI Q EA NXT HEAD ECNT nB
        (L ++ sr2bppEdgesOf (k, p, glo, ghi))) := by
  refine Meets.of_body hP ?_
  have H' := H
  obtain ⟨hrows, lR, lH, lC, lCH, lHN, lNE, sp, sw, w6, hQ⟩ := H'
  have hww : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word := fun a ha => by omega
  have hfz := sr2bpe_frz hI lC lCH lHN (by omega)
  have hmI : μ (E_I + p) = (fI p : ℤ) := by rw [hfz _ hEI]; exact hvI
  have hmD : μ (E_D + p) = (fD p : ℤ) := by rw [hfz _ hED]; exact hvD
  unfold sr2bpeBody sr2bpeTime
  refine Ends.setToThen (fI p : ℤ) ?_
    (sr_gv_load (sr_gv_addN (sr_gv_var rfl) (sr_gv_var rfl) (hww _ (by omega))) (by omega) hmI)
    (by simp [Expr.cost])
  simp only [setLocal]
  refine Ends.setToThen (fD p : ℤ) ?_
    (sr_gv_load (sr_gv_addN (sr_gv_var rfl) (sr_gv_var rfl) (hww _ (by omega))) (by omega) hmD)
    (by simp [Expr.cost])
  simp only [setLocal]
  refine Ends.setToThen (glo : ℤ) ?_ (sr_gv_var rfl) (by simp [Expr.cost])
  simp only [setLocal]
  have hfr : ∀ x y z : ℤ, frame [(k : ℤ), (p : ℤ), (glo : ℤ), (ghi : ℤ), (HIST : ℤ), (numI : ℤ),
      (Q : ℤ), (ROWS : ℤ), (E_I : ℤ), (E_D : ℤ), (EA : ℤ), (NXT : ℤ), (HEAD : ℤ), (ECNT : ℤ),
      x, y, z] = frame (sr2bpeEL k p glo ghi HIST numI Q ROWS E_I E_D EA NXT HEAD ECNT x y z 0 0 0)
      := fun x y z => by
    rw [show sr2bpeEL k p glo ghi HIST numI Q ROWS E_I E_D EA NXT HEAD ECNT x y z 0 0 0 =
      [(k : ℤ), (p : ℤ), (glo : ℤ), (ghi : ℤ), (HIST : ℤ), (numI : ℤ),
      (Q : ℤ), (ROWS : ℤ), (E_I : ℤ), (E_D : ℤ), (EA : ℤ), (NXT : ℤ), (HEAD : ℤ), (ECNT : ℤ),
      x, y, z] ++ List.replicate 3 0 by simp [sr2bpeEL], frame_append_zeros]
  rw [hfr]
  simp only [Expr.cost]
  let I : ℕ → State → Prop := fun t σ => ∃ (E b m : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame (sr2bpeEL k p glo ghi HIST numI Q ROWS E_I E_D EA NXT HEAD ECNT (fI p) (fD p)
      ((glo + t : ℕ) : ℤ) E b m), μ'⟩ ∧
    Sr2bpeInv μ0 μ' rowN fI fD HIST numI Q EA NXT HEAD ECNT nB (L ++ sr2bpeEdT k p glo t)
  have hloop : Ends lim P d (Stmt.while (v 16 <' v 3)
      (Stmt.ite (v 16 =' v 0) Stmt.skip sr2bpeRec ;; Stmt.set 16 (v 16 +' Light.k 1)))
      ⟨frame (sr2bpeEL k p glo ghi HIST numI Q ROWS E_I E_D EA NXT HEAD ECNT (fI p) (fD p)
        (glo : ℤ) 0 0 0), μ⟩ ((ghi - glo) * 164 + 4) (I (ghi - glo)) := by
    refine Ends.whileConst (Q := I (ghi - glo)) I (ghi - glo) 160
      ⟨0, 0, 0, μ, by simp, by simpa [sr2bpeEdT] using hI⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost])
    · rintro t σ ht ⟨E, b, m, μ', rfl, hJ⟩
      refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, sr2bpeEL, frame]; omega, ?_⟩
      have hlt : (L ++ sr2bpeEdT k p glo t).length + 1 ≤ Emax := by
        have := sr2bpeEdT_len k p glo t; simp only [List.length_append]; omega
      refine Ends.seq 154 6 (Ends.ite 150 (by simp [Cond.Safe, Expr.Safe]) (fun hc => ?_)
        (fun hc => ?_) (by simp [Cond.cost, Expr.cost])) (by omega)
      · have hkk : glo + t = k := by
          simp [Cond.Holds, sr2bpeEL, frame] at hc; exact_mod_cast hc
        refine Ends.skip ?_
        refine Ends.set (by simp [Expr.Safe, sr2bpeEL, frame, abs_le]; omega)
          (by simp [Expr.cost]) ⟨E, b, m, μ', ?_, ?_⟩
        · simp only [update_frame_setLocal, sr2bpeEL]
          simp [setLocal, Expr.val, Op.eval]; ring_nf
        · rw [sr2bpeEdT_succ, if_neg (by omega), List.append_nil]; exact hJ
      · have hkk : glo + t ≠ k := by
          intro h; apply hc; simp [Cond.Holds, sr2bpeEL, frame]; omega
        refine (sr2bpeRec_ends H hJ k p glo ghi (glo + t) hk (by omega) hkk hi he hlt E b m).mono
          le_rfl fun σ ⟨b', m', μ'', hσ, hJ'⟩ => ?_
        subst hσ
        refine Ends.set (by simp [Expr.Safe, sr2bpeEL, frame, abs_le]; omega)
          (by simp [Expr.cost]) ⟨(((L ++ sr2bpeEdT k p glo t).length : ℕ) : ℤ), b', m', μ'', ?_, ?_⟩
        · simp only [update_frame_setLocal, sr2bpeEL]
          simp [setLocal, Expr.val, Op.eval]; ring_nf
        · rw [sr2bpeEdT_succ, if_pos hkk, ← List.append_assoc]; exact hJ'
    · rintro σ hσ
      refine ⟨?_, ?_, hσ⟩ <;> obtain ⟨E, b, m, μ', rfl, hJ⟩ := hσ
      · simp [Cond.Safe, Expr.Safe]
      · simp [Cond.Holds, sr2bpeEL, frame]; omega
  refine Ends.seq ((ghi - glo) * 164 + 4) 2 (hloop.mono le_rfl fun σ hσ => ?_) (by omega)
  obtain ⟨E, b, m, μ', rfl, hJ⟩ := hσ
  refine Ends.set (by simp [Expr.Safe]; omega) (by simp [Expr.cost]) ?_
  exact hJ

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
# Shared-rows 2.8532298: S1b-2a phases, the table masses (`ModSr2BandRound2PhaseMass`)

`sr2bpmBody`, the driver callee of the second pass. Args `0 k, 1 p, 2 glo, 3 ghi, 4 HIST, 5 numI,
6 Q, 7 ROWS, 8 E_I, 9 E_D, 10 THETA` (`11–13` unused): the table mass of the item,
`Σ_{k' ∈ [glo, ghi), k' ≠ k} Σ_{δ < Q} HIST[(ROWS[k']·numI + E_I[p])·Q + δ]`, and
`M[THETA] := max (M[THETA], mass)`. Locals: `14 i, 15 acc, 16 k', 17 base, 18 δ`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

def sr2bpmInner : Stmt :=
  .set 17 (v 4 +' (M (v 7 +' v 16) *' v 5 +' v 14) *' v 6) ;;
  .set 18 (k 0) ;;
  .while (v 18 <' v 6) (.set 15 (v 15 +' M (v 17 +' v 18)) ;; .set 18 (v 18 +' k 1))

def sr2bpmBody : Stmt :=
  .set 14 (M (v 8 +' v 1)) ;;
  .set 15 (k 0) ;;
  .set 16 (v 2) ;;
  .while (v 16 <' v 3)
    (.ite (v 16 =' v 0) .skip sr2bpmInner ;;
     .set 16 (v 16 +' k 1)) ;;
  .ite (M (v 10) <' v 15) (.store (v 10) (v 15)) .skip ;;
  .set 0 (k 0)

/-- The table of row `k'` at column `i`. -/
def sr2bpmRowSum (μ0 : ℕ → ℤ) (rowN : ℕ → ℕ) (HIST numI Q i k' j : ℕ) : ℤ :=
  ∑ δ ∈ Finset.range j, μ0 (HIST + (rowN k' * numI + i) * Q + δ)

/-- The table mass of the item `x` (over its first `t` rows). -/
def sr2bpmMassT (μ0 : ℕ → ℤ) (rowN fI : ℕ → ℕ) (HIST numI Q : ℕ) (x : Sr2bppIt) (t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range t, if x.2.2.1 + j ≠ x.1 then
    sr2bpmRowSum μ0 rowN HIST numI Q (fI x.2.1) (x.2.2.1 + j) Q else 0

def sr2bpmMass (μ0 : ℕ → ℤ) (rowN fI : ℕ → ℕ) (HIST numI Q : ℕ) (x : Sr2bppIt) : ℤ :=
  sr2bpmMassT μ0 rowN fI HIST numI Q x (x.2.2.2 - x.2.2.1)

/-- The largest mass of a list of items. -/
def sr2bpmMax (μ0 : ℕ → ℤ) (rowN fI : ℕ → ℕ) (HIST numI Q : ℕ) (l : List Sr2bppIt) : ℤ :=
  (l.map (sr2bpmMass μ0 rowN fI HIST numI Q)).foldl max 0

theorem sr2bpm_max_append (μ0 : ℕ → ℤ) (rowN fI : ℕ → ℕ) (HIST numI Q : ℕ) (l : List Sr2bppIt)
    (x : Sr2bppIt) :
    sr2bpmMax μ0 rowN fI HIST numI Q (l ++ [x]) =
      max (sr2bpmMax μ0 rowN fI HIST numI Q l) (sr2bpmMass μ0 rowN fI HIST numI Q x) := by
  simp [sr2bpmMax, List.foldl_append]

theorem sr2bpm_le_max (μ0 : ℕ → ℤ) (rowN fI : ℕ → ℕ) (HIST numI Q : ℕ) (l : List Sr2bppIt)
    (x : Sr2bppIt) (hx : x ∈ l) :
    sr2bpmMass μ0 rowN fI HIST numI Q x ≤ sr2bpmMax μ0 rowN fI HIST numI Q l := by
  induction l using List.reverseRecOn with
  | nil => simp at hx
  | append_singleton l a ih =>
    rw [sr2bpm_max_append]
    rcases List.mem_append.1 hx with h | h
    · exact (ih h).trans (le_max_left _ _)
    · rw [List.mem_singleton] at h; subst h; exact le_max_right _ _

theorem sr2bpm_max_le (μ0 : ℕ → ℤ) (rowN fI : ℕ → ℕ) (HIST numI Q : ℕ) (l : List Sr2bppIt)
    (B : ℤ) (h0 : 0 ≤ B) (h : ∀ x ∈ l, sr2bpmMass μ0 rowN fI HIST numI Q x ≤ B) :
    sr2bpmMax μ0 rowN fI HIST numI Q l ≤ B := by
  induction l using List.reverseRecOn with
  | nil => simp [sr2bpmMax, h0]
  | append_singleton l a ih =>
    rw [sr2bpm_max_append]
    exact max_le (ih fun x hx => h x (List.mem_append_left _ hx)) (h a (by simp))

theorem sr2bpm_max_nonneg (μ0 : ℕ → ℤ) (rowN fI : ℕ → ℕ) (HIST numI Q : ℕ) (l : List Sr2bppIt) :
    0 ≤ sr2bpmMax μ0 rowN fI HIST numI Q l := by
  induction l using List.reverseRecOn with
  | nil => simp [sr2bpmMax]
  | append_singleton l a ih => rw [sr2bpm_max_append]; exact ih.trans (le_max_left _ _)

/-- Layout and input facts of the mass callee. -/
structure Sr2bpmHyp (lim : Limits) (μ0 : ℕ → ℤ) (rowN : ℕ → ℕ)
    (HIST numI Q ROWS nB numR capB LOW THETA : ℕ) : Prop where
  rows : ∀ k' < nB, μ0 (ROWS + k') = (rowN k' : ℤ) ∧ rowN k' < numR
  lR : ROWS + nB ≤ LOW
  lH : HIST + numR * numI * Q ≤ LOW
  lT : LOW ≤ THETA
  sp : THETA < lim.space
  sw : (lim.space : ℤ) ≤ lim.word
  nn : ∀ r < numR, ∀ i < numI, ∀ δ < Q, 0 ≤ μ0 (HIST + (r * numI + i) * Q + δ)
  rs : ∀ r < numR, ∀ i < numI, sr2bpmRowSum μ0 (fun r => r) HIST numI Q i r Q ≤ (capB : ℤ)
  cw : ((nB * capB : ℕ) : ℤ) ≤ lim.word
  Qpos : 0 < Q

theorem sr2bpm_row_le {lim : Limits} {μ0 : ℕ → ℤ} {rowN : ℕ → ℕ}
    {HIST numI Q ROWS nB numR capB LOW THETA : ℕ}
    (H : Sr2bpmHyp lim μ0 rowN HIST numI Q ROWS nB numR capB LOW THETA) {k' i j : ℕ}
    (hk : k' < nB) (hi : i < numI) (hj : j ≤ Q) :
    0 ≤ sr2bpmRowSum μ0 rowN HIST numI Q i k' j ∧
      sr2bpmRowSum μ0 rowN HIST numI Q i k' j ≤ (capB : ℤ) := by
  have hr := (H.rows k' hk).2
  have hnn : ∀ δ ∈ Finset.range Q, 0 ≤ μ0 (HIST + (rowN k' * numI + i) * Q + δ) :=
    fun δ hδ => H.nn _ hr _ hi _ (Finset.mem_range.1 hδ)
  have h1 : sr2bpmRowSum μ0 rowN HIST numI Q i k' j ≤ sr2bpmRowSum μ0 rowN HIST numI Q i k' Q :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hj)
      fun δ hδ _ => hnn δ hδ
  refine ⟨Finset.sum_nonneg fun δ hδ => hnn δ (Finset.range_subset_range.2 hj hδ),
    h1.trans ?_⟩
  exact H.rs _ hr _ hi

theorem sr2bpm_massT_le {lim : Limits} {μ0 : ℕ → ℤ} {rowN fI : ℕ → ℕ}
    {HIST numI Q ROWS nB numR capB LOW THETA : ℕ}
    (H : Sr2bpmHyp lim μ0 rowN HIST numI Q ROWS nB numR capB LOW THETA) (x : Sr2bppIt)
    (hi : fI x.2.1 < numI) {t : ℕ} (ht : x.2.2.1 + t ≤ nB) :
    0 ≤ sr2bpmMassT μ0 rowN fI HIST numI Q x t ∧
      sr2bpmMassT μ0 rowN fI HIST numI Q x t ≤ (t * capB : ℕ) := by
  induction t with
  | zero => simp [sr2bpmMassT]
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    unfold sr2bpmMassT at ih1 ih2 ⊢
    rw [Finset.sum_range_succ]
    have := sr2bpm_row_le H (k' := x.2.2.1 + t) (by omega) hi le_rfl
    split_ifs
    · constructor
      · linarith [this.1]
      · push_cast [Nat.succ_mul] at ih2 ⊢; linarith [this.2]
    · constructor
      · linarith
      · push_cast [Nat.succ_mul] at ih2 ⊢; have : (0 : ℤ) ≤ capB := by positivity
        linarith

theorem sr2bpm_gv_add {lim : Limits} {σ : State} {e1 e2 : Expr} {a b : ℤ}
    (h1 : SrGives lim σ e1 a) (h2 : SrGives lim σ e2 b) (h : |a + b| ≤ lim.word) :
    SrGives lim σ (e1 +' e2) (a + b) :=
  ⟨⟨h1.1, h2.1, by simp only [Op.eval, h1.2, h2.2]; exact h⟩, by simp [Expr.val, Op.eval, h1.2, h2.2]⟩

/-- The locals of the mass callee. -/
def sr2bpmEL (k p glo ghi HIST numI Q ROWS E_I E_D THETA : ℕ) (i acc k' b δ : ℤ) : List ℤ :=
  [(k : ℤ), (p : ℤ), (glo : ℤ), (ghi : ℤ), (HIST : ℤ), (numI : ℤ), (Q : ℤ), (ROWS : ℤ), (E_I : ℤ),
    (E_D : ℤ), (THETA : ℤ), 0, 0, 0, i, acc, k', b, δ]

theorem sr2bpmEL_eq (k p glo ghi HIST numI Q ROWS E_I E_D THETA : ℕ) (i acc k' b δ x : ℤ) :
    setLocal (sr2bpmEL k p glo ghi HIST numI Q ROWS E_I E_D THETA i acc k' b δ) 15 x =
      sr2bpmEL k p glo ghi HIST numI Q ROWS E_I E_D THETA i x k' b δ ∧
    setLocal (sr2bpmEL k p glo ghi HIST numI Q ROWS E_I E_D THETA i acc k' b δ) 16 x =
      sr2bpmEL k p glo ghi HIST numI Q ROWS E_I E_D THETA i acc x b δ ∧
    setLocal (sr2bpmEL k p glo ghi HIST numI Q ROWS E_I E_D THETA i acc k' b δ) 17 x =
      sr2bpmEL k p glo ghi HIST numI Q ROWS E_I E_D THETA i acc k' x δ ∧
    setLocal (sr2bpmEL k p glo ghi HIST numI Q ROWS E_I E_D THETA i acc k' b δ) 18 x =
      sr2bpmEL k p glo ghi HIST numI Q ROWS E_I E_D THETA i acc k' b x := by
  simp [sr2bpmEL, setLocal]

set_option maxHeartbeats 1000000 in
/-- One row of the table: `acc += Σ_δ HIST[base + δ]`. -/
theorem sr2bpmInner_ends {lim : Limits} {P : Program} {d : ℕ} {μ0 μ : ℕ → ℤ} {rowN : ℕ → ℕ}
    {HIST numI Q ROWS nB numR capB LOW THETA : ℕ}
    (H : Sr2bpmHyp lim μ0 rowN HIST numI Q ROWS nB numR capB LOW THETA)
    (hfz : ∀ a < LOW, μ a = μ0 a) (k p glo ghi E_I E_D k' i : ℕ) (hk' : k' < nB) (hi : i < numI)
    (A : ℤ) (hA0 : 0 ≤ A) (hA : A + capB ≤ ((nB * capB : ℕ) : ℤ)) (b0 δ0 : ℤ) :
    Ends lim P d sr2bpmInner
      ⟨frame (sr2bpmEL k p glo ghi HIST numI Q ROWS E_I E_D THETA (i : ℤ) A (k' : ℤ) b0 δ0), μ⟩
      (15 * Q + 21)
      (fun σ => ∃ b δ : ℤ, σ = ⟨frame (sr2bpmEL k p glo ghi HIST numI Q ROWS E_I E_D THETA (i : ℤ)
        (A + sr2bpmRowSum μ0 rowN HIST numI Q i k' Q) (k' : ℤ) b δ), μ⟩) := by
  have H' := H
  obtain ⟨hrows, lR, lH, lT, sp, sw, hnn, hrs, cw, hQ⟩ := H'
  have hww : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word := fun a ha => by omega
  obtain ⟨hr0, hrN⟩ := hrows k' hk'
  have hr : μ (ROWS + k') = ((rowN k' : ℕ) : ℤ) := by rw [hfz _ (by omega)]; exact hr0
  have hq1 : rowN k' * numI + i < numR * numI := by nlinarith
  have hq2 : (rowN k' * numI + i) * Q + Q ≤ numR * numI * Q := by
    have := Nat.mul_le_mul_right Q (show rowN k' * numI + i + 1 ≤ numR * numI by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  have hq3 : numR * numI ≤ numR * numI * Q := Nat.le_mul_of_pos_right _ hQ
  set base := HIST + (rowN k' * numI + i) * Q with hbase
  unfold sr2bpmInner
  refine Ends.setToThen ((HIST + (rowN k' * numI + i) * Q : ℕ) : ℤ) ?_
    (sr_gv_addN (sr_gv_var rfl) (sr_gv_mulN (sr_gv_addN (sr_gv_mulN
        (sr_gv_load (sr_gv_addN (sr_gv_var rfl) (sr_gv_var rfl) (hww _ (by omega))) (by omega) hr)
        (sr_gv_var rfl) (hww _ (by nlinarith))) (sr_gv_var rfl) (hww _ (by nlinarith)))
        (sr_gv_var rfl) (hww _ (by nlinarith))) (hww _ (by omega)))
    (by simp [Expr.cost])
  rw [(sr2bpmEL_eq ..).2.2.1, ← hbase]
  refine Ends.setToThen ((0 : ℕ) : ℤ) ?_ (sr_gv_const (by omega)) (by simp [Expr.cost])
  rw [(sr2bpmEL_eq ..).2.2.2]
  let I : ℕ → State → Prop := fun j σ => σ = ⟨frame (sr2bpmEL k p glo ghi HIST numI Q ROWS E_I E_D
    THETA (i : ℤ) (A + sr2bpmRowSum μ0 rowN HIST numI Q i k' j) (k' : ℤ) (base : ℤ) ((j : ℕ) : ℤ)), μ⟩
  refine Ends.whileConst I Q 11 (by simp [I, sr2bpmRowSum]) ?_ ?_
    (by simp [Cond.cost, Expr.cost]; omega)
  · rintro j σ hj rfl
    refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, sr2bpmEL, frame]; omega, ?_⟩
    have hrl := sr2bpm_row_le H (k' := k') (i := i) (j := j + 1) hk' hi (by omega)
    have hsucc : A + sr2bpmRowSum μ0 rowN HIST numI Q i k' (j + 1) =
        (A + sr2bpmRowSum μ0 rowN HIST numI Q i k' j) + μ (base + j) := by
      rw [hfz _ (by omega)]; simp only [sr2bpmRowSum, Finset.sum_range_succ, hbase]; ring
    refine Ends.setToThen (A + sr2bpmRowSum μ0 rowN HIST numI Q i k' (j + 1)) ?_
      (by
        rw [hsucc]
        exact sr2bpm_gv_add (sr_gv_var rfl)
          (sr_gv_load (sr_gv_addN (sr_gv_var rfl) (sr_gv_var rfl) (hww _ (by omega))) (by omega)
            rfl)
          (by rw [← hsucc, abs_le]; constructor <;> push_cast at hA cw ⊢ <;> linarith))
      (by simp [Expr.cost])
    rw [(sr2bpmEL_eq ..).1]
    refine Ends.set (by simp [Expr.Safe, sr2bpmEL, frame, abs_le]; omega) (by simp [Expr.cost]) ?_
    simp only [I, update_frame_setLocal, sr2bpmEL]
    simp [setLocal, Expr.val, Op.eval]
  · rintro σ rfl
    exact ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, sr2bpmEL, frame], _, _, rfl⟩

/-- Time of the mass callee. -/
def sr2bpmTime (n Q : ℕ) : ℕ := n * (15 * Q + 50) + 40

theorem sr2bpm_massT_succ (μ0 : ℕ → ℤ) (rowN fI : ℕ → ℕ) (HIST numI Q : ℕ) (x : Sr2bppIt)
    (t : ℕ) : sr2bpmMassT μ0 rowN fI HIST numI Q x (t + 1) =
      sr2bpmMassT μ0 rowN fI HIST numI Q x t + if x.2.2.1 + t ≠ x.1 then
        sr2bpmRowSum μ0 rowN HIST numI Q (fI x.2.1) (x.2.2.1 + t) Q else 0 := by
  simp only [sr2bpmMassT, Finset.sum_range_succ]

set_option maxHeartbeats 1000000 in
/-- **The mass callee.** -/
theorem sr2bpm_meets {lim : Limits} {P : Program} {iM d : ℕ} (hP : P[iM]? = some sr2bpmBody)
    {μ0 μ : ℕ → ℤ} {rowN fI : ℕ → ℕ} {HIST numI Q ROWS nB numR capB LOW THETA : ℕ}
    (H : Sr2bpmHyp lim μ0 rowN HIST numI Q ROWS nB numR capB LOW THETA)
    (hfz : ∀ a < LOW, μ a = μ0 a) (k p glo ghi E_I E_D : ℕ) (hgh : glo ≤ ghi) (hghi : ghi ≤ nB)
    (hi : fI p < numI) (hEI : E_I + p < LOW) (hvI : μ0 (E_I + p) = (fI p : ℤ)) :
    Meets lim P iM d [(k : ℤ), (p : ℤ), (glo : ℤ), (ghi : ℤ), (HIST : ℤ), (numI : ℤ), (Q : ℤ),
      (ROWS : ℤ), (E_I : ℤ), (E_D : ℤ), (THETA : ℤ), 0, 0, 0] μ (sr2bpmTime (ghi - glo) Q)
      (fun _ μ' => μ' THETA = max (μ THETA) (sr2bpmMass μ0 rowN fI HIST numI Q (k, p, glo, ghi)) ∧
        ∀ a, a ≠ THETA → μ' a = μ a) := by
  refine Meets.of_body hP ?_
  have H' := H
  obtain ⟨hrows, lR, lH, lT, sp, sw, hnn, hrs, cw, hQ⟩ := H'
  have hww : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word := fun a ha => by omega
  have hmI : μ (E_I + p) = ((fI p : ℕ) : ℤ) := by rw [hfz _ hEI]; exact hvI
  set x : Sr2bppIt := (k, p, glo, ghi) with hx
  unfold sr2bpmBody sr2bpmTime
  refine Ends.setToThen (fI p : ℤ) ?_
    (sr_gv_load (sr_gv_addN (sr_gv_var rfl) (sr_gv_var rfl) (hww _ (by omega))) (by omega) hmI)
    (by simp [Expr.cost])
  simp only [setLocal]
  refine Ends.setToThen ((0 : ℕ) : ℤ) ?_ (sr_gv_const (by omega)) (by simp [Expr.cost])
  simp only [setLocal]
  refine Ends.setToThen (glo : ℤ) ?_ (sr_gv_var rfl) (by simp [Expr.cost])
  simp only [setLocal]
  have hfr : ∀ a b c : ℤ, frame [(k : ℤ), (p : ℤ), (glo : ℤ), (ghi : ℤ), (HIST : ℤ), (numI : ℤ),
      (Q : ℤ), (ROWS : ℤ), (E_I : ℤ), (E_D : ℤ), (THETA : ℤ), 0, 0, 0, a, b, c] =
      frame (sr2bpmEL k p glo ghi HIST numI Q ROWS E_I E_D THETA a b c 0 0) := fun a b c => by
    rw [show sr2bpmEL k p glo ghi HIST numI Q ROWS E_I E_D THETA a b c 0 0 =
      [(k : ℤ), (p : ℤ), (glo : ℤ), (ghi : ℤ), (HIST : ℤ), (numI : ℤ),
      (Q : ℤ), (ROWS : ℤ), (E_I : ℤ), (E_D : ℤ), (THETA : ℤ), 0, 0, 0, a, b, c] ++
        List.replicate 2 0 by simp [sr2bpmEL], frame_append_zeros]
  rw [hfr]
  simp only [Expr.cost]
  let I : ℕ → State → Prop := fun t σ => ∃ b δ : ℤ, σ = ⟨frame (sr2bpmEL k p glo ghi HIST numI Q
    ROWS E_I E_D THETA (fI p : ℤ) (sr2bpmMassT μ0 rowN fI HIST numI Q x t) ((glo + t : ℕ) : ℤ)
    b δ), μ⟩
  have hloop : Ends lim P d (Stmt.while (v 16 <' v 3)
      (Stmt.ite (v 16 =' v 0) Stmt.skip sr2bpmInner ;; Stmt.set 16 (v 16 +' Light.k 1)))
      ⟨frame (sr2bpmEL k p glo ghi HIST numI Q ROWS E_I E_D THETA (fI p : ℤ) ((0 : ℕ) : ℤ)
        (glo : ℤ) 0 0), μ⟩ ((ghi - glo) * (15 * Q + 44) + 4) (I (ghi - glo)) := by
    refine Ends.whileConst (Q := I (ghi - glo)) I (ghi - glo) (15 * Q + 40)
      ⟨0, 0, by simp [sr2bpmMassT]⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost]; ring_nf; omega)
    · rintro t σ ht ⟨b, δ, rfl⟩
      refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, sr2bpmEL, frame]; omega, ?_⟩
      have hMt := sr2bpm_massT_le H x hi (t := t) (by simp only [hx]; omega)
      refine Ends.seq (15 * Q + 25) 6 (Ends.ite (15 * Q + 21) (by simp [Cond.Safe, Expr.Safe])
        (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost, Expr.cost]; omega)) (by omega)
      · have hkk : glo + t = k := by
          simp [Cond.Holds, sr2bpmEL, frame] at hc; exact_mod_cast hc
        refine Ends.skip ?_
        refine Ends.set (by simp [Expr.Safe, sr2bpmEL, frame, abs_le]; omega)
          (by simp [Expr.cost]) ⟨b, δ, ?_⟩
        rw [sr2bpm_massT_succ, if_neg (by simp only [hx]; omega), add_zero]
        simp only [update_frame_setLocal, sr2bpmEL]
        simp [setLocal, Expr.val, Op.eval]; ring_nf
      · have hkk : glo + t ≠ k := by
          intro h; apply hc; simp [Cond.Holds, sr2bpmEL, frame]; omega
        have hA : sr2bpmMassT μ0 rowN fI HIST numI Q x t + capB ≤ ((nB * capB : ℕ) : ℤ) := by
          have h1 : t * capB + capB ≤ nB * capB := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
          have h2 := hMt.2; push_cast at h1 h2 ⊢; linarith
        refine (sr2bpmInner_ends H hfz k p glo ghi E_I E_D (glo + t) (fI p) (by omega) hi _ hMt.1
          hA b δ).mono le_rfl fun σ ⟨b', δ', hσ⟩ => ?_
        subst hσ
        refine Ends.set (by simp [Expr.Safe, sr2bpmEL, frame, abs_le]; omega)
          (by simp [Expr.cost]) ⟨b', δ', ?_⟩
        rw [sr2bpm_massT_succ, if_pos (by simp only [hx]; omega)]
        simp only [update_frame_setLocal, sr2bpmEL]
        simp [setLocal, Expr.val, Op.eval, hx]; ring_nf
    · rintro σ hσ
      refine ⟨?_, ?_, hσ⟩ <;> obtain ⟨b, δ, rfl⟩ := hσ
      · simp [Cond.Safe, Expr.Safe]
      · simp [Cond.Holds, sr2bpmEL, frame]; omega
  refine Ends.seq ((ghi - glo) * (15 * Q + 44) + 4) 10 (hloop.mono le_rfl fun σ hσ => ?_)
    (by ring_nf; omega)
  obtain ⟨b, δ, rfl⟩ := hσ
  have hM := sr2bpm_massT_le H x hi (t := ghi - glo) (by simp only [hx]; omega)
  have hMw : sr2bpmMassT μ0 rowN fI HIST numI Q x (ghi - glo) ≤ lim.word := by
    have h1 : (ghi - glo) * capB ≤ nB * capB := Nat.mul_le_mul_right _ (by omega)
    have h2 := hM.2; push_cast at h1 h2 cw ⊢; linarith
  have hmass : sr2bpmMass μ0 rowN fI HIST numI Q x =
      sr2bpmMassT μ0 rowN fI HIST numI Q x (ghi - glo) := rfl
  refine Ends.seq 8 2 (Ends.ite 3 (by simp [Cond.Safe, Expr.Safe, sr2bpmEL, frame, Limits.Addr]; omega)
    (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost, Expr.cost])) (by omega)
  · have hlt : μ THETA < sr2bpmMassT μ0 rowN fI HIST numI Q x (ghi - glo) := by
      simpa [Cond.Holds, sr2bpmEL, frame, Expr.val] using hc
    refine Ends.store (by simp [Expr.Safe]) (by simp [Expr.Safe, sr2bpmEL, frame]) (by
      simp [Limits.Addr, sr2bpmEL, frame]; omega) (by simp [Expr.cost]) ?_
    refine Ends.set (by simp [Expr.Safe]; omega) (by simp [Expr.cost]) ?_
    simp only [sr2bpmEL, frame, Expr.val]
    refine ⟨?_, fun a ha => ?_⟩
    · simp [hmass, max_eq_right hlt.le]
    · simp [Function.update_apply, ha]
  · have hlt : ¬ μ THETA < sr2bpmMassT μ0 rowN fI HIST numI Q x (ghi - glo) := by
      simpa [Cond.Holds, sr2bpmEL, frame, Expr.val] using hc
    refine Ends.skip ?_
    refine Ends.set (by simp [Expr.Safe]; omega) (by simp [Expr.cost]) ?_
    exact ⟨by rw [hmass, max_eq_left (not_lt.1 hlt)], fun a _ => rfl⟩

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
# Shared-rows 2.8532298: S1b-2a phases, the registration (`ModSr2BandRound2PhaseReg`)

`sr2bprBody`, the driver callee of the third pass. Args `0 k, 1 p, 2 glo, 3 ghi, 4 HIST,
5 numI, 6 Q, 7 ROWS, 8 E_I, 9 E_D, 10 XI, 11 REG, 12 THETA, 13 XC`: the interference
`t = Σ_{k' ∈ [glo, ghi), k' ≠ k} HIST[(ROWS[k']·numI + E_I[p])·Q + (E_D[p] + Q − XI[k] + XI[k']) % Q]`;
if `Q·t < 2·M[THETA] + 1`: `REG[p] := 1`, `M[XC] := max (M[XC], t)`.
Locals: `14 i, 15 e, 16 k', 17 acc, 18 ξk, 19 r`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

def sr2bprRow : Stmt :=
  .set 19 (v 15 +' v 6 -' v 18 +' M (v 10 +' v 16)) ;;
  .ite (v 19 <' v 6) .skip (.set 19 (v 19 -' v 6)) ;;
  .ite (v 19 <' v 6) .skip (.set 19 (v 19 -' v 6)) ;;
  .set 17 (v 17 +' M (v 4 +' (M (v 7 +' v 16) *' v 5 +' v 14) *' v 6 +' v 19))

def sr2bprBody : Stmt :=
  .set 14 (M (v 8 +' v 1)) ;;
  .set 15 (M (v 9 +' v 1)) ;;
  .set 16 (v 2) ;;
  .set 17 (k 0) ;;
  .set 18 (M (v 10 +' v 0)) ;;
  .while (v 16 <' v 3) (.ite (v 16 =' v 0) .skip sr2bprRow ;; .set 16 (v 16 +' k 1)) ;;
  .ite (v 6 *' v 17 <' M (v 12) +' M (v 12) +' k 1)
    (.store (v 11 +' v 1) (k 1) ;; .ite (M (v 13) <' v 17) (.store (v 13) (v 17)) .skip) .skip ;;
  .set 0 (k 0)

/-- The interference cell of row `k'` for a read `(i, e)` of row `k`. -/
def sr2bprCell (μ0 : ℕ → ℤ) (rowN ξn : ℕ → ℕ) (HIST numI Q i e k k' : ℕ) : ℤ :=
  μ0 (HIST + (rowN k' * numI + i) * Q + (e + Q - ξn k + ξn k') % Q)

/-- The interference of the item `x` over its first `t` rows. -/
def sr2bprIntT (μ0 : ℕ → ℤ) (rowN fI fD ξn : ℕ → ℕ) (HIST numI Q : ℕ) (x : Sr2bppIt) (t : ℕ) :
    ℤ :=
  ∑ j ∈ Finset.range t, if x.2.2.1 + j ≠ x.1 then
    sr2bprCell μ0 rowN ξn HIST numI Q (fI x.2.1) (fD x.2.1) x.1 (x.2.2.1 + j) else 0

def sr2bprInt (μ0 : ℕ → ℤ) (rowN fI fD ξn : ℕ → ℕ) (HIST numI Q : ℕ) (x : Sr2bppIt) : ℤ :=
  sr2bprIntT μ0 rowN fI fD ξn HIST numI Q x (x.2.2.2 - x.2.2.1)

/-- Layout and input facts of the registration callee. -/
structure Sr2bprHyp (lim : Limits) (μ0 : ℕ → ℤ) (rowN : ℕ → ℕ)
    (HIST numI Q ROWS nB numR capB LOW XI REG NP THETA XC : ℕ) : Prop where
  rows : ∀ k' < nB, μ0 (ROWS + k') = (rowN k' : ℤ) ∧ rowN k' < numR
  lR : ROWS + nB ≤ LOW
  lH : HIST + numR * numI * Q ≤ LOW
  lX : LOW ≤ XI
  lXR : XI + nB ≤ REG
  lRT : REG + NP ≤ THETA
  lTC : THETA < XC
  sp : XC < lim.space
  sw : (lim.space : ℤ) ≤ lim.word
  nn : ∀ r < numR, ∀ i < numI, ∀ δ < Q, 0 ≤ μ0 (HIST + (r * numI + i) * Q + δ)
  rs : ∀ r < numR, ∀ i < numI, sr2bpmRowSum μ0 (fun r => r) HIST numI Q i r Q ≤ (capB : ℤ)
  cw : ((Q * (nB * capB) + 2 * (nB * capB) + 1 : ℕ) : ℤ) ≤ lim.word
  qw : ((3 * Q : ℕ) : ℤ) ≤ lim.word
  Qpos : 0 < Q

theorem sr2bpr_cell_le {lim : Limits} {μ0 : ℕ → ℤ} {rowN : ℕ → ℕ}
    {HIST numI Q ROWS nB numR capB LOW XI REG NP THETA XC : ℕ}
    (H : Sr2bprHyp lim μ0 rowN HIST numI Q ROWS nB numR capB LOW XI REG NP THETA XC)
    {k' i δ : ℕ} (hk : k' < nB) (hi : i < numI) (hδ : δ < Q) :
    0 ≤ μ0 (HIST + (rowN k' * numI + i) * Q + δ) ∧
      μ0 (HIST + (rowN k' * numI + i) * Q + δ) ≤ (capB : ℤ) := by
  have hr := (H.rows k' hk).2
  have hnn : ∀ δ ∈ Finset.range Q, 0 ≤ μ0 (HIST + (rowN k' * numI + i) * Q + δ) :=
    fun δ hδ => H.nn _ hr _ hi _ (Finset.mem_range.1 hδ)
  refine ⟨hnn δ (Finset.mem_range.2 hδ), le_trans ?_ (H.rs _ hr _ hi)⟩
  exact Finset.single_le_sum (f := fun δ => μ0 (HIST + (rowN k' * numI + i) * Q + δ)) hnn
    (Finset.mem_range.2 hδ)

theorem sr2bpr_intT_le {lim : Limits} {μ0 : ℕ → ℤ} {rowN fI fD ξn : ℕ → ℕ}
    {HIST numI Q ROWS nB numR capB LOW XI REG NP THETA XC : ℕ}
    (H : Sr2bprHyp lim μ0 rowN HIST numI Q ROWS nB numR capB LOW XI REG NP THETA XC)
    (x : Sr2bppIt) (hi : fI x.2.1 < numI) {t : ℕ} (ht : x.2.2.1 + t ≤ nB) :
    0 ≤ sr2bprIntT μ0 rowN fI fD ξn HIST numI Q x t ∧
      sr2bprIntT μ0 rowN fI fD ξn HIST numI Q x t ≤ (t * capB : ℕ) := by
  induction t with
  | zero => simp [sr2bprIntT]
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    unfold sr2bprIntT at ih1 ih2 ⊢
    rw [Finset.sum_range_succ]
    have hcc : 0 ≤ sr2bprCell μ0 rowN ξn HIST numI Q (fI x.2.1) (fD x.2.1) x.1 (x.2.2.1 + t) ∧
        sr2bprCell μ0 rowN ξn HIST numI Q (fI x.2.1) (fD x.2.1) x.1 (x.2.2.1 + t) ≤ capB :=
      sr2bpr_cell_le H (k' := x.2.2.1 + t) (i := fI x.2.1)
        (δ := (fD x.2.1 + Q - ξn x.1 + ξn (x.2.2.1 + t)) % Q) (by omega) hi (Nat.mod_lt _ H.Qpos)
    have hc0 : (0 : ℤ) ≤ capB := by positivity
    split_ifs
    · constructor
      · linarith [hcc.1]
      · push_cast [Nat.succ_mul] at ih2 ⊢; linarith [hcc.2]
    · constructor
      · linarith
      · push_cast [Nat.succ_mul] at ih2 ⊢; linarith

theorem sr2bpr_intT_succ (μ0 : ℕ → ℤ) (rowN fI fD ξn : ℕ → ℕ) (HIST numI Q : ℕ) (x : Sr2bppIt)
    (t : ℕ) : sr2bprIntT μ0 rowN fI fD ξn HIST numI Q x (t + 1) =
      sr2bprIntT μ0 rowN fI fD ξn HIST numI Q x t + if x.2.2.1 + t ≠ x.1 then
        sr2bprCell μ0 rowN ξn HIST numI Q (fI x.2.1) (fD x.2.1) x.1 (x.2.2.1 + t) else 0 := by
  simp only [sr2bprIntT, Finset.sum_range_succ]

/-- The locals of the registration callee. -/
def sr2bprEL (k p glo ghi HIST numI Q ROWS E_I E_D XI REG THETA XC : ℕ) (i e k' acc ξk r : ℤ) :
    List ℤ :=
  [(k : ℤ), (p : ℤ), (glo : ℤ), (ghi : ℤ), (HIST : ℤ), (numI : ℤ), (Q : ℤ), (ROWS : ℤ), (E_I : ℤ),
    (E_D : ℤ), (XI : ℤ), (REG : ℤ), (THETA : ℤ), (XC : ℤ), i, e, k', acc, ξk, r]

theorem sr2bprEL_eq (k p glo ghi HIST numI Q ROWS E_I E_D XI REG THETA XC : ℕ)
    (i e k' acc ξk r x : ℤ) :
    setLocal (sr2bprEL k p glo ghi HIST numI Q ROWS E_I E_D XI REG THETA XC i e k' acc ξk r) 16 x =
      sr2bprEL k p glo ghi HIST numI Q ROWS E_I E_D XI REG THETA XC i e x acc ξk r ∧
    setLocal (sr2bprEL k p glo ghi HIST numI Q ROWS E_I E_D XI REG THETA XC i e k' acc ξk r) 17 x =
      sr2bprEL k p glo ghi HIST numI Q ROWS E_I E_D XI REG THETA XC i e k' x ξk r ∧
    setLocal (sr2bprEL k p glo ghi HIST numI Q ROWS E_I E_D XI REG THETA XC i e k' acc ξk r) 19 x =
      sr2bprEL k p glo ghi HIST numI Q ROWS E_I E_D XI REG THETA XC i e k' acc ξk x := by
  simp [sr2bprEL, setLocal]

set_option maxHeartbeats 1000000 in
/-- One row: `acc += HIST[base + (e + Q − ξk + ξk') % Q]`. -/
theorem sr2bprRow_ends {lim : Limits} {P : Program} {d : ℕ} {μ0 μ : ℕ → ℤ} {rowN ξn : ℕ → ℕ}
    {HIST numI Q ROWS nB numR capB LOW XI REG NP THETA XC : ℕ}
    (H : Sr2bprHyp lim μ0 rowN HIST numI Q ROWS nB numR capB LOW XI REG NP THETA XC)
    (hfz : ∀ a < LOW, μ a = μ0 a) (hξ : ∀ k' < nB, μ (XI + k') = (ξn k' : ℤ) ∧ ξn k' < Q)
    (k p glo ghi E_I E_D k' i e : ℕ) (hk : k < nB) (hk' : k' < nB) (hi : i < numI) (he : e < Q)
    (A : ℤ) (hA0 : 0 ≤ A) (hA : A + capB ≤ ((nB * capB : ℕ) : ℤ)) (r0 : ℤ) :
    Ends lim P d sr2bprRow
      ⟨frame (sr2bprEL k p glo ghi HIST numI Q ROWS E_I E_D XI REG THETA XC (i : ℤ) (e : ℤ)
        (k' : ℤ) A (ξn k : ℤ) r0), μ⟩ 45
      (fun σ => ∃ r : ℤ, σ = ⟨frame (sr2bprEL k p glo ghi HIST numI Q ROWS E_I E_D XI REG THETA XC
        (i : ℤ) (e : ℤ) (k' : ℤ) (A + sr2bprCell μ0 rowN ξn HIST numI Q i e k k') (ξn k : ℤ) r),
        μ⟩) := by
  have H' := H
  obtain ⟨hrows, lR, lH, lX, lXR, lRT, lTC, sp, sw, hnn, hrs, cw, hQw, hQ⟩ := H'
  have hnbw : ((nB * capB : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : nB * capB ≤ Q * (nB * capB) + 2 * (nB * capB) + 1)) cw
  have hww : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word := fun a ha => by omega
  obtain ⟨hr0, hrN⟩ := hrows k' hk'
  have hr : μ (ROWS + k') = ((rowN k' : ℕ) : ℤ) := by rw [hfz _ (by omega)]; exact hr0
  obtain ⟨hξk', hξk'Q⟩ := hξ k' hk'
  obtain ⟨-, hξkQ⟩ := hξ k hk
  have hq1 : rowN k' * numI + i < numR * numI := by nlinarith
  have hq2 : (rowN k' * numI + i) * Q + Q ≤ numR * numI * Q := by
    have := Nat.mul_le_mul_right Q (show rowN k' * numI + i + 1 ≤ numR * numI by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  have hq3 : numR * numI ≤ numR * numI * Q := Nat.le_mul_of_pos_right _ hQ
  set t := e + Q - ξn k + ξn k' with htdef
  have ht3 : t < 3 * Q := by omega
  unfold sr2bprRow
  refine Ends.setToThen ((e + Q - ξn k + ξn k' : ℕ) : ℤ) ?_
    (sr_gv_addN (sr_gv_subN (sr_gv_addN (sr_gv_var rfl) (sr_gv_var rfl) (by push_cast at hQw ⊢; omega))
      (sr_gv_var rfl) (by omega) (by push_cast at hQw ⊢; omega))
      (sr_gv_load (sr_gv_addN (sr_gv_var rfl) (sr_gv_var rfl) (hww _ (by omega))) (by omega)
        hξk') (by push_cast at hQw ⊢; omega))
    (by simp [Expr.cost])
  rw [(sr2bprEL_eq ..).2.2, ← htdef]
  have hred : ∀ u : ℕ, u < 3 * Q → Ends lim P d (.ite (v 19 <' v 6) .skip (.set 19 (v 19 -' v 6)))
      ⟨frame (sr2bprEL k p glo ghi HIST numI Q ROWS E_I E_D XI REG THETA XC (i : ℤ) (e : ℤ)
        (k' : ℤ) A (ξn k : ℤ) (u : ℤ)), μ⟩ 8
      (fun σ => σ = ⟨frame (sr2bprEL k p glo ghi HIST numI Q ROWS E_I E_D XI REG THETA XC (i : ℤ)
        (e : ℤ) (k' : ℤ) A (ξn k : ℤ) ((if u < Q then u else u - Q : ℕ) : ℤ)), μ⟩) := by
    intro u hu
    refine Ends.ite 4 (by simp [Cond.Safe, Expr.Safe]) (fun hc => ?_) (fun hc => ?_)
      (by simp [Cond.cost])
    · have h1 : u < Q := by simp [Cond.Holds, sr2bprEL, frame] at hc; exact_mod_cast hc
      exact Ends.skip (by simp [h1])
    · have h1 : ¬ u < Q := by
        intro h; apply hc; simp [Cond.Holds, sr2bprEL, frame]; exact_mod_cast h
      have huv : ((u - Q : ℕ) : ℤ) = (u : ℤ) - Q := by omega
      refine Ends.set ?_ (by simp [Expr.cost]) ?_
      · simp [Expr.Safe, sr2bprEL, frame, Op.eval, abs_le]; omega
      · simp only [update_frame_setLocal, if_neg h1, sr2bprEL]
        simp [setLocal, Expr.val, Op.eval, frame, huv]
  set r1 : ℕ := if t < Q then t else t - Q with hr1
  have hr13 : r1 < 3 * Q := by rw [hr1]; split_ifs <;> omega
  refine Ends.pieceThen (hred t ht3) (fun σ h => ?_) (by simp [Expr.cost])
  subst h
  refine Ends.pieceThen (hred r1 hr13) (fun σ h => ?_) (by simp [Expr.cost])
  subst h
  set r2 : ℕ := if r1 < Q then r1 else r1 - Q with hr2
  have hr2v : r2 = t % Q := by rw [hr2, hr1, sr2bpp_red Q t ht3]
  have hr2Q : r2 < Q := by rw [hr2v]; exact Nat.mod_lt _ hQ
  set base := HIST + (rowN k' * numI + i) * Q with hbase
  have hcell : sr2bprCell μ0 rowN ξn HIST numI Q i e k k' = μ (base + r2) := by
    rw [hfz _ (by omega), hr2v]; rfl
  have hcl := sr2bpr_cell_le H (k' := k') (i := i) (δ := r2) hk' hi hr2Q
  have b1 : rowN k' * numI ≤ lim.space := by nlinarith
  have b2 : rowN k' * numI + i ≤ lim.space := by nlinarith
  have b3 : (rowN k' * numI + i) * Q ≤ lim.space := by nlinarith
  have b4 : HIST + (rowN k' * numI + i) * Q ≤ lim.space := by omega
  have b5 : HIST + (rowN k' * numI + i) * Q + r2 ≤ lim.space := by omega
  refine Ends.setTo (A + sr2bprCell μ0 rowN ξn HIST numI Q i e k k') ⟨(r2 : ℤ), ?_⟩ ?_
    (by simp [Expr.cost])
  · rw [(sr2bprEL_eq ..).2.1]
  · rw [hcell]
    refine sr2bpm_gv_add (sr_gv_var rfl)
      (sr_gv_load (sr_gv_addN (sr_gv_addN (sr_gv_var rfl) (sr_gv_mulN (sr_gv_addN (sr_gv_mulN
        (sr_gv_load (sr_gv_addN (sr_gv_var rfl) (sr_gv_var rfl) (hww _ (by omega))) (by omega) hr)
        (sr_gv_var rfl) (hww _ b1)) (sr_gv_var rfl) (hww _ b2))
        (sr_gv_var rfl) (hww _ b3)) (hww _ b4)) (sr_gv_var rfl)
        (hww _ b5)) (by omega) rfl) ?_
    have hcl' : 0 ≤ sr2bprCell μ0 rowN ξn HIST numI Q i e k k' ∧
        sr2bprCell μ0 rowN ξn HIST numI Q i e k k' ≤ capB := by
      rw [hcell, hfz _ (by omega)]; exact hcl
    rw [← hcell, abs_le]
    constructor <;> push_cast at hA hnbw hcl' ⊢ <;> linarith

/-- Time of the registration callee. -/
def sr2bprTime (n : ℕ) : ℕ := n * 60 + 60

set_option maxHeartbeats 2000000 in
/-- **The registration callee.** -/
theorem sr2bpr_meets {lim : Limits} {P : Program} {iR d : ℕ} (hP : P[iR]? = some sr2bprBody)
    {μ0 μ : ℕ → ℤ} {rowN fI fD ξn : ℕ → ℕ}
    {HIST numI Q ROWS nB numR capB LOW XI REG NP THETA XC : ℕ}
    (H : Sr2bprHyp lim μ0 rowN HIST numI Q ROWS nB numR capB LOW XI REG NP THETA XC)
    (hfz : ∀ a < LOW, μ a = μ0 a) (hξ : ∀ k' < nB, μ (XI + k') = (ξn k' : ℤ) ∧ ξn k' < Q)
    (k p glo ghi E_I E_D : ℕ) (hk : k < nB) (hgh : glo ≤ ghi) (hghi : ghi ≤ nB)
    (hi : fI p < numI) (he : fD p < Q) (hEI : E_I + p < LOW) (hED : E_D + p < LOW)
    (hvI : μ0 (E_I + p) = (fI p : ℤ)) (hvD : μ0 (E_D + p) = (fD p : ℤ)) (hp : p < NP)
    (hΘ0 : 0 ≤ μ THETA) (hΘ1 : μ THETA ≤ ((nB * capB : ℕ) : ℤ)) :
    Meets lim P iR d [(k : ℤ), (p : ℤ), (glo : ℤ), (ghi : ℤ), (HIST : ℤ), (numI : ℤ), (Q : ℤ),
      (ROWS : ℤ), (E_I : ℤ), (E_D : ℤ), (XI : ℤ), (REG : ℤ), (THETA : ℤ), (XC : ℤ)] μ
      (sr2bprTime (ghi - glo))
      (fun _ μ' =>
        ((Q : ℤ) * sr2bprInt μ0 rowN fI fD ξn HIST numI Q (k, p, glo, ghi) ≤ 2 * μ THETA →
          μ' (REG + p) = 1 ∧
            μ' XC = max (μ XC) (sr2bprInt μ0 rowN fI fD ξn HIST numI Q (k, p, glo, ghi))) ∧
        (¬ (Q : ℤ) * sr2bprInt μ0 rowN fI fD ξn HIST numI Q (k, p, glo, ghi) ≤ 2 * μ THETA →
          μ' (REG + p) = μ (REG + p) ∧ μ' XC = μ XC) ∧
        ∀ a, a ≠ REG + p → a ≠ XC → μ' a = μ a) := by
  refine Meets.of_body hP ?_
  have H' := H
  obtain ⟨hrows, lR, lH, lX, lXR, lRT, lTC, sp, sw, hnn, hrs, cw, hQw, hQ⟩ := H'
  have hnbw : ((nB * capB : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : nB * capB ≤ Q * (nB * capB) + 2 * (nB * capB) + 1)) cw
  have hww : ∀ a : ℕ, a ≤ lim.space → ((a : ℕ) : ℤ) ≤ lim.word := fun a ha => by omega
  have hmI : μ (E_I + p) = ((fI p : ℕ) : ℤ) := by rw [hfz _ hEI]; exact hvI
  have hmD : μ (E_D + p) = ((fD p : ℕ) : ℤ) := by rw [hfz _ hED]; exact hvD
  obtain ⟨hξk, hξkQ⟩ := hξ k hk
  set x : Sr2bppIt := (k, p, glo, ghi) with hx
  unfold sr2bprBody sr2bprTime
  refine Ends.setToThen (fI p : ℤ) ?_
    (sr_gv_load (sr_gv_addN (sr_gv_var rfl) (sr_gv_var rfl) (hww _ (by omega))) (by omega) hmI)
    (by simp [Expr.cost])
  simp only [setLocal]
  refine Ends.setToThen (fD p : ℤ) ?_
    (sr_gv_load (sr_gv_addN (sr_gv_var rfl) (sr_gv_var rfl) (hww _ (by omega))) (by omega) hmD)
    (by simp [Expr.cost])
  simp only [setLocal]
  refine Ends.setToThen (glo : ℤ) ?_ (sr_gv_var rfl) (by simp [Expr.cost])
  simp only [setLocal]
  refine Ends.setToThen ((0 : ℕ) : ℤ) ?_ (sr_gv_const (by omega)) (by simp [Expr.cost])
  simp only [setLocal]
  refine Ends.setToThen (ξn k : ℤ) ?_
    (sr_gv_load (sr_gv_addN (sr_gv_var rfl) (sr_gv_var rfl) (hww _ (by omega))) (by omega) hξk)
    (by simp [Expr.cost])
  simp only [setLocal]
  have hfr : ∀ a b c d' f : ℤ, frame [(k : ℤ), (p : ℤ), (glo : ℤ), (ghi : ℤ), (HIST : ℤ),
      (numI : ℤ), (Q : ℤ), (ROWS : ℤ), (E_I : ℤ), (E_D : ℤ), (XI : ℤ), (REG : ℤ), (THETA : ℤ),
      (XC : ℤ), a, b, c, d', f] =
      frame (sr2bprEL k p glo ghi HIST numI Q ROWS E_I E_D XI REG THETA XC a b c d' f 0) :=
    fun a b c d' f => by
    rw [show sr2bprEL k p glo ghi HIST numI Q ROWS E_I E_D XI REG THETA XC a b c d' f 0 =
      [(k : ℤ), (p : ℤ), (glo : ℤ), (ghi : ℤ), (HIST : ℤ),
      (numI : ℤ), (Q : ℤ), (ROWS : ℤ), (E_I : ℤ), (E_D : ℤ), (XI : ℤ), (REG : ℤ), (THETA : ℤ),
      (XC : ℤ), a, b, c, d', f] ++ List.replicate 1 0 by simp [sr2bprEL], frame_append_zeros]
  rw [hfr]
  simp only [Expr.cost]
  let I : ℕ → State → Prop := fun t σ => ∃ r : ℤ, σ = ⟨frame (sr2bprEL k p glo ghi HIST numI Q
    ROWS E_I E_D XI REG THETA XC (fI p : ℤ) (fD p : ℤ) ((glo + t : ℕ) : ℤ)
    (sr2bprIntT μ0 rowN fI fD ξn HIST numI Q x t) (ξn k : ℤ) r), μ⟩
  have hloop : Ends lim P d (Stmt.while (v 16 <' v 3)
      (Stmt.ite (v 16 =' v 0) Stmt.skip sr2bprRow ;; Stmt.set 16 (v 16 +' Light.k 1)))
      ⟨frame (sr2bprEL k p glo ghi HIST numI Q ROWS E_I E_D XI REG THETA XC (fI p : ℤ)
        (fD p : ℤ) (glo : ℤ) ((0 : ℕ) : ℤ) (ξn k : ℤ) 0), μ⟩ ((ghi - glo) * 57 + 4)
      (I (ghi - glo)) := by
    refine Ends.whileConst (Q := I (ghi - glo)) I (ghi - glo) 53
      ⟨0, by simp [sr2bprIntT]⟩ ?_ ?_ (by simp only [Cond.cost, Expr.cost]; omega)
    · rintro t σ ht ⟨r, rfl⟩
      refine ⟨by simp [Cond.Safe, Expr.Safe], by simp [Cond.Holds, sr2bprEL, frame]; omega, ?_⟩
      have hMt := sr2bpr_intT_le H (fD := fD) (ξn := ξn) x hi (t := t) (by simp only [hx]; omega)
      refine Ends.seq 49 4 (Ends.ite 45 (by simp [Cond.Safe, Expr.Safe])
        (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost, Expr.cost])) (by omega)
      · have hkk : glo + t = k := by
          simp [Cond.Holds, sr2bprEL, frame] at hc; exact_mod_cast hc
        refine Ends.skip ?_
        refine Ends.set (by simp [Expr.Safe, sr2bprEL, frame, abs_le]; omega)
          (by simp [Expr.cost]) ⟨r, ?_⟩
        rw [sr2bpr_intT_succ, if_neg (by simp only [hx]; omega), add_zero]
        simp only [update_frame_setLocal, sr2bprEL]
        simp [setLocal, Expr.val, Op.eval]; ring_nf
      · have hkk : glo + t ≠ k := by
          intro h; apply hc; simp [Cond.Holds, sr2bprEL, frame]; omega
        have hA : sr2bprIntT μ0 rowN fI fD ξn HIST numI Q x t + capB ≤ ((nB * capB : ℕ) : ℤ) := by
          have h1 : t * capB + capB ≤ nB * capB := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
          have h2 := hMt.2; push_cast at h1 h2 ⊢; linarith
        refine (sr2bprRow_ends H hfz hξ k p glo ghi E_I E_D (glo + t) (fI p) (fD p) hk (by omega)
          hi he _ hMt.1 hA r).mono le_rfl fun σ ⟨r', hσ⟩ => ?_
        subst hσ
        refine Ends.set (by simp [Expr.Safe, sr2bprEL, frame, abs_le]; omega)
          (by simp [Expr.cost]) ⟨r', ?_⟩
        rw [sr2bpr_intT_succ, if_pos (by simp only [hx]; omega)]
        simp only [update_frame_setLocal, sr2bprEL]
        simp [setLocal, Expr.val, Op.eval, hx]; ring_nf
    · rintro σ hσ
      refine ⟨?_, ?_, hσ⟩ <;> obtain ⟨r, rfl⟩ := hσ
      · simp [Cond.Safe, Expr.Safe]
      · simp [Cond.Holds, sr2bprEL, frame]; omega
  refine Ends.seq ((ghi - glo) * 57 + 4) 27 (hloop.mono le_rfl fun σ hσ => ?_)
    (by ring_nf; omega)
  obtain ⟨r, rfl⟩ := hσ
  set T := sr2bprIntT μ0 rowN fI fD ξn HIST numI Q x (ghi - glo) with hTdef
  have hM := sr2bpr_intT_le H (fD := fD) (ξn := ξn) x hi (t := ghi - glo) (by simp only [hx]; omega)
  have hTnb : T ≤ ((nB * capB : ℕ) : ℤ) := by
    have h1 : (ghi - glo) * capB ≤ nB * capB := Nat.mul_le_mul_right _ (by omega)
    have h2 := hM.2; push_cast at h1 h2 ⊢; linarith
  have hint : sr2bprInt μ0 rowN fI fD ξn HIST numI Q x = T := rfl
  rw [hint]
  have hQT : (Q : ℤ) * T ≤ ((Q * (nB * capB) : ℕ) : ℤ) := by
    push_cast at hTnb ⊢; exact mul_le_mul_of_nonneg_left hTnb (by positivity)
  push_cast at cw
  have hc0 : (0 : ℤ) ≤ nB * capB := by positivity
  refine Ends.seq 25 2 (Ends.ite 13 ?_ (fun hc => ?_) (fun hc => ?_)
    (by simp [Cond.cost, Expr.cost])) (by omega)
  · have hT0 := hM.1
    have hQT' : (Q : ℤ) * T ≤ lim.word := by push_cast at hQT; linarith
    have hQn : (0 : ℤ) ≤ Q * (nB * capB) := by positivity
    have hΘw : 2 * μ THETA + 1 ≤ lim.word := by push_cast at hΘ1; linarith
    have hQ0 : (0 : ℤ) ≤ Q * T := by positivity
    simp [Cond.Safe, Expr.Safe, sr2bprEL, frame, Limits.Addr, Op.eval, Expr.val, abs_le,
      abs_of_nonneg hT0]
    and_intros <;> first | (rw [abs_of_nonneg hT0]; exact hQT') | omega | linarith
  · have hlt : (Q : ℤ) * T ≤ 2 * μ THETA := by
      simp [Cond.Holds, sr2bprEL, frame, Expr.val, Op.eval] at hc; omega
    refine Ends.storeToThen (REG + p) ((1 : ℕ) : ℤ) ?_
      ⟨sr_gv_addN (sr_gv_var rfl) (sr_gv_var rfl) (hww _ (by omega)), sr_gv_const (by omega),
        by omega⟩ (by simp [Expr.cost])
    refine Ends.ite 3 (by simp [Cond.Safe, Expr.Safe, sr2bprEL, frame, Limits.Addr]; omega)
      (fun hc2 => ?_) (fun hc2 => ?_) (by simp [Cond.cost, Expr.cost])
    · have hlt2 : μ XC < T := by
        simpa [Cond.Holds, sr2bprEL, frame, Expr.val, Function.update_of_ne
          (show XC ≠ REG + p by omega)] using hc2
      refine Ends.storeTo XC T ?_ ⟨sr_gv_var rfl, sr_gv_var rfl, by omega⟩ (by simp [Expr.cost])
      refine Ends.set (by simp [Expr.Safe]; omega) (by simp [Expr.cost]) ?_
      refine ⟨fun _ => ⟨?_, ?_⟩, fun h => absurd hlt h, fun a h1 h2 => ?_⟩
      · simp [Function.update_apply, show REG + p ≠ XC by omega]
      · simp [max_eq_right hlt2.le]
      · simp [Function.update_apply, h1, h2]
    · have hlt2 : ¬ μ XC < T := by
        simpa [Cond.Holds, sr2bprEL, frame, Expr.val, Function.update_of_ne
          (show XC ≠ REG + p by omega)] using hc2
      refine Ends.skip ?_
      refine Ends.set (by simp [Expr.Safe]; omega) (by simp [Expr.cost]) ?_
      refine ⟨fun _ => ⟨?_, ?_⟩, fun h => absurd hlt h, fun a h1 h2 => ?_⟩
      · simp
      · simp [Function.update_of_ne (show XC ≠ REG + p by omega), max_eq_left (not_lt.1 hlt2)]
      · simp [Function.update_apply, h1]
  · have hlt : ¬ (Q : ℤ) * T ≤ 2 * μ THETA := by
      intro h; apply hc; simp [Cond.Holds, sr2bprEL, frame, Expr.val, Op.eval]; omega
    refine Ends.skip ?_
    refine Ends.set (by simp [Expr.Safe]; omega) (by simp [Expr.cost]) ?_
    exact ⟨fun h => absurd h hlt, fun _ => ⟨rfl, rfl⟩, fun a _ _ => rfl⟩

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
# Shared-rows 2.8532298: S1b-2a phases, conversions (`ModSr2BandRound2PhaseConv`)

The contract's `sr2bd2Interf` as the registration callee's `sr2bprInt`; group sums over `Fin nB`
as sums over the group's index range.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2bpc_zmod_val {w : ℕ} (e a b : ZMod (2 ^ w)) :
    (e - a + b).val = (e.val + 2 ^ w - a.val + b.val) % 2 ^ w := by
  haveI : NeZero (2 ^ w) := ⟨by positivity⟩
  have ha : a.val < 2 ^ w := ZMod.val_lt a
  have h : e - a + b = ((e.val + 2 ^ w - a.val + b.val : ℕ) : ZMod (2 ^ w)) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_add]
    simp [ZMod.natCast_zmod_val, ZMod.natCast_self]
  rw [h, ZMod.val_natCast]

variable {numR nB nG eb : ℕ} (G : Sr2bd2Grp numR nB nG eb)

theorem sr2bpc_grp_sum {k : ℕ} (hk : k < nB) (f : ℕ → ℤ) :
    ∑ k' ∈ Finset.univ.filter (fun k' : Fin nB => G.gidx k'.val = G.gidx k ∧ k' ≠ ⟨k, hk⟩),
      f k'.val =
    ∑ j ∈ Finset.range (G.goff (G.gidx k + 1) - G.goff (G.gidx k)),
      if G.goff (G.gidx k) + j ≠ k then f (G.goff (G.gidx k) + j) else 0 := by
  obtain ⟨s1, s2, s3⟩ := G.gidx_spec hk
  have hend : G.goff (G.gidx k + 1) ≤ nB := by
    have h := G.goff_mono' (a := G.gidx k + 1) (b := nG) (by omega) le_rfl
    rwa [G.goff_end] at h
  set lo := G.goff (G.gidx k)
  set hi := G.goff (G.gidx k + 1)
  calc _ = ∑ j ∈ (Finset.Ico lo hi).filter (· ≠ k), f j := by
        refine Finset.sum_bij (fun k' _ => k'.val) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro k' hk'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
          obtain ⟨t1, t2, t3⟩ := G.gidx_spec k'.isLt
          simp only [Finset.mem_filter, Finset.mem_Ico]
          have e1 : lo = G.goff (G.gidx k'.val) := by rw [hk'.1]
          have e2 : hi = G.goff (G.gidx k'.val + 1) := by rw [hk'.1]
          refine ⟨⟨by rw [e1]; exact t2, by rw [e2]; exact t3⟩, fun h => hk'.2 (Fin.ext h)⟩
        · intro a _ b _ h; exact Fin.ext h
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_Ico] at hj
          refine ⟨⟨j, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨G.gidx_eq s1 hj.1.1 hj.1.2, fun h => hj.2 (congrArg Fin.val h)⟩
    _ = ∑ j ∈ Finset.Ico lo (lo + (hi - lo)), if j ≠ k then f j else 0 := by
        rw [Finset.sum_filter, Nat.add_sub_cancel' (by omega)]
    _ = _ := by rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

/-- The rotations as naturals. -/
def sr2bpcXi {w : ℕ} (ξ : Fin nB → ZMod (2 ^ w)) (k' : ℕ) : ℕ :=
  if h : k' < nB then (ξ ⟨k', h⟩).val else 0

/-- **The interference of the contract is the callee's.** -/
theorem sr2bpc_interf_eq {numI w : ℕ} (μ : ℕ → ℤ) (HIST : ℕ) (ξ : Fin nB → ZMod (2 ^ w))
    {k : ℕ} (hk : k < nB) (fI fD : ℕ → ℕ) (p i : ℕ) (e : ZMod (2 ^ w)) (hfI : fI p = i)
    (hfD : fD p = e.val) :
    sr2bd2Interf μ HIST numI G ξ ⟨k, hk⟩ i e =
      sr2bprInt μ G.rowN fI fD (sr2bpcXi ξ) HIST numI (2 ^ w)
        (k, p, G.goff (G.gidx k), G.goff (G.gidx k + 1)) := by
  obtain ⟨s1, s2, s3⟩ := G.gidx_spec hk
  have hend : G.goff (G.gidx k + 1) ≤ nB := by
    have h := G.goff_mono' (a := G.gidx k + 1) (b := nG) (by omega) le_rfl
    rwa [G.goff_end] at h
  let f : ℕ → ℤ := fun k' => if h : k' < nB then
    μ (HIST + ((G.rows ⟨k', h⟩).val * numI + i) * 2 ^ w + (e - ξ ⟨k, hk⟩ + ξ ⟨k', h⟩).val) else 0
  have h1 := sr2bpc_grp_sum G hk f
  unfold sr2bd2Interf
  rw [show ∑ k' ∈ Finset.univ.filter (fun k' : Fin nB => G.gidx k'.val = G.gidx k ∧
      k' ≠ ⟨k, hk⟩), μ (HIST + ((G.rows k').val * numI + i) * 2 ^ w + (e - ξ ⟨k, hk⟩ + ξ k').val) =
      ∑ k' ∈ Finset.univ.filter (fun k' : Fin nB => G.gidx k'.val = G.gidx k ∧ k' ≠ ⟨k, hk⟩),
        f k'.val from Finset.sum_congr rfl fun k' _ => by simp [f, k'.isLt], h1]
  unfold sr2bprInt sr2bprIntT
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  dsimp only at hj
  have hjn : G.goff (G.gidx k) + j < nB := by omega
  dsimp only
  split_ifs with hne
  · simp only [f, hjn, dif_pos, sr2bprCell, Sr2bd2Grp.rowN, sr2bpcXi, hk, hfI, hfD,
      sr2bpc_zmod_val]
  · rfl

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
# Shared-rows 2.8532298: S1b-2a phases, the greedy edges (`ModSr2BandRound2PhaseGrd`)

The phase edges of the edge list `L` (`sr2bpgEdges`) and the one-edge procedure as
`Sr2lcpPESpec` (`sr2bpg_pe_spec`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2bpg_mod (Q a b c : ℕ) (hb : b < Q) (hc : c < Q) :
    (a + Q - (Q - c + b) % Q) % Q = (a + Q - b + c) % Q := by
  rw [show Q - c + b = b + (Q - c) by omega]
  by_cases h : c ≤ b
  · have h1 : (b + (Q - c)) % Q = b - c := by
      rw [show b + (Q - c) = (b - c) + Q by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1]; congr 1; omega
  · have h1 : (b + (Q - c)) % Q = b + (Q - c) := Nat.mod_eq_of_lt (by omega)
    rw [h1, show a + Q - b + c = (a + Q - (b + (Q - c))) + Q by omega, Nat.add_mod_right]

/-- Well-formed edge lists: endpoints below `nB`, distinct. -/
def Sr2bpgOK (nB : ℕ) (L : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ y ∈ L, y.1 < nB ∧ y.2.1 < nB ∧ y.1 ≠ y.2.1

/-- The phase edges of `L`: endpoints `y.1, y.2.1`, cost `δ ↦ M[qlo + (qhi + Q − δ) % Q]`. -/
def sr2bpgEdges {nB Q : ℕ} (μ0 : ℕ → ℤ) (L : List (ℕ × ℕ × ℕ)) (hL : Sr2bpgOK nB L)
    (qlo qhi : ℕ → ℕ) : Fin L.length → PhaseEdge nB Q := fun e =>
  { a := ⟨L[e].1, (hL _ (List.getElem_mem _)).1⟩
    b := ⟨L[e].2.1, (hL _ (List.getElem_mem _)).2.1⟩
    hne := fun h => (hL _ (List.getElem_mem _)).2.2 (congrArg Fin.val h)
    cost := fun d => (μ0 (qlo e + (qhi e + Q - d.val) % Q)).toNat }

theorem sr2bpg_ecost {nB Q : ℕ} [NeZero Q] (μ0 : ℕ → ℤ) (L : List (ℕ × ℕ × ℕ))
    (hL : Sr2bpgOK nB L) (qlo qhi : ℕ → ℕ) (p : ℕ) (hp : p < L.length) (ξo dir s : ℕ)
    (hξo : ξo < Q) (hs : s < Q) (hq : qhi p < Q) (hdir : dir = 0 ∨ dir = 1) :
    sr2lcpECost (sr2bpgEdges (Q := Q) μ0 L hL qlo qhi) p ξo dir s =
      (μ0 (qlo p + sr2bppIdx Q (qhi p) ξo dir s)).toNat := by
  unfold sr2lcpECost sr2bppIdx
  rw [dif_pos hp]
  simp only [sr2bpgEdges, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hξo]
  rcases hdir with rfl | rfl
  · simp only [Fin.sub_def, if_neg (show (0 : ℕ) ≠ 1 by omega)]
    rw [sr2bpg_mod Q (qhi p) ξo s hξo hs]
  · simp only [Fin.sub_def, ite_true]
    rw [sr2bpg_mod Q (qhi p) s ξo hs hξo, show qhi p + Q - s + ξo = qhi p + ξo + Q - s by omega]

/-- The frozen memory of the greedy: everything outside `PH` and `BUF` as in `μg`. -/
def sr2bpgFrz (μg : ℕ → ℤ) (PH V BUF Q : ℕ) (μ' : ℕ → ℤ) : Prop :=
  ∀ a, (a < PH ∨ PH + V ≤ a) → (a < BUF ∨ BUF + Q ≤ a) → μ' a = μg a

theorem sr2bpg_frzG (μg : ℕ → ℤ) (PH V BUF Q : ℕ) (μ' μ'' : ℕ → ℤ)
    (h1 : sr2bpgFrz μg PH V BUF Q μ')
    (h2 : ∀ a, (a < PH ∨ PH + V ≤ a) → (a < BUF ∨ BUF + Q ≤ a) → μ'' a = μ' a) :
    sr2bpgFrz μg PH V BUF Q μ'' := fun a ha hb => (h2 a ha hb).trans (h1 a ha hb)

/-- **The one-edge procedure meets the greedy's edge specification.** -/
theorem sr2bpg_pe_spec {lim : Limits} {P : Program} {iPE nB Q : ℕ} [NeZero Q]
    (hP : P[iPE]? = some sr2bppPEBody) (μg : ℕ → ℤ) (L : List (ℕ × ℕ × ℕ)) (hL : Sr2bpgOK nB L)
    (qlo qhi : ℕ → ℕ) {PH BUF w RED LV : ℕ}
    (hq : ∀ p < L.length, qhi p < Q) (hqB : ∀ p < L.length, qlo p + Q ≤ BUF)
    (hqP : ∀ p < L.length, qlo p + Q ≤ PH)
    (hnn : ∀ p < L.length, ∀ δ < Q, 0 ≤ μg (qlo p + δ))
    (hspB : BUF + Q ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hQw : ((3 * Q : ℕ) : ℤ) ≤ lim.word) :
    Sr2lcpPESpec lim P iPE (sr2bpgEdges (Q := Q) μg L hL qlo qhi) w BUF RED LV qlo qhi
      (fun _ => 0) (fun _ => 0) (fun _ => sr2bppPETime Q) (sr2bpgFrz μg PH nB BUF Q) := by
  intro d p μ' b0 ξo dir hp hfrz hξo hdir hbuf hword
  have hQ : 0 < Q := NeZero.pos Q
  have hidx : ∀ s, sr2bppIdx Q (qhi p) ξo dir s < Q := fun s => Nat.mod_lt _ hQ
  have hT : ∀ s, μ' (qlo p + sr2bppIdx Q (qhi p) ξo dir s) =
      μg (qlo p + sr2bppIdx Q (qhi p) ξo dir s) := fun s =>
    hfrz _ (Or.inl (by have := hqP p hp; have := hidx s; omega))
      (Or.inl (by have := hqB p hp; have := hidx s; omega))
  have hcost : ∀ s < Q, (sr2lcpECost (sr2bpgEdges (Q := Q) μg L hL qlo qhi) p ξo dir s : ℤ) =
      μ' (qlo p + sr2bppIdx Q (qhi p) ξo dir s) := fun s hs => by
    rw [sr2bpg_ecost μg L hL qlo qhi p hp ξo dir s hξo hs (hq p hp) hdir, hT,
      Int.toNat_of_nonneg (hnn p hp _ (hidx s))]
  refine Meets.of_body hP ?_
  refine (sr2bppPE_ends (fun s => (b0 s : ℤ)) hQ (hq p hp) hξo hdir hbuf
    (Or.inr (hqB p hp)) hspB (by have := hqB p hp; omega) hsw hQw fun s hs => ?_).mono le_rfl
    fun σ ⟨_, h1, h2⟩ => ⟨fun s hs => ?_, h2⟩
  · show |(b0 s : ℤ) + μ' (qlo p + sr2bppIdx Q (qhi p) ξo dir s)| ≤ lim.word
    rw [← hcost s hs, abs_of_nonneg (by positivity)]
    exact_mod_cast hword s hs
  · simp only [h1 s hs, Nat.cast_add, hcost s hs]

/-- Sums over the edges owned by the position of item `x`. -/
theorem sr2bpg_own_sum (l : List Sr2bppIt) (hnd : (l.map fun x => x.2.1).Nodup) {x : Sr2bppIt}
    (hx : x ∈ l) (h : ℕ × ℕ × ℕ → ℕ) :
    ∑ e ∈ Finset.univ.filter (fun e : Fin (sr2bppL l).length => (sr2bppL l)[e].2.2 = x.2.1),
      h (sr2bppL l)[e] =
    ∑ j ∈ Finset.range (x.2.2.2 - x.2.2.1),
      if x.2.2.1 + j ≠ x.1 then h (x.1, x.2.2.1 + j, x.2.1) else 0 := by
  rw [Finset.sum_filter, sr2bpp_sum_idx (sr2bppL l) (fun y => y.2.2 = x.2.1) h,
    sr2bpp_filter_L l hnd hx, sr2bpp_sum_edgesOf, Finset.sum_filter]
  by_cases hle : x.2.2.1 ≤ x.2.2.2
  · rw [show Finset.Ico x.2.2.1 x.2.2.2 = Finset.Ico x.2.2.1 (x.2.2.1 + (x.2.2.2 - x.2.2.1)) by
      rw [Nat.add_sub_cancel' hle], Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  · rw [Finset.Ico_eq_empty (by omega), show x.2.2.2 - x.2.2.1 = 0 by omega]; simp

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: S1b-2a phases, the main procedure (`ModSr2BandRound2PhaseMain`)

* `ModSr2BandRound2PhaseMath`: the pending items `sr2bppOrd` (loop order), prefixes, nodup,
  edges `sr2bppL`, sums over edges of an item (`sr2bpp_filter_L`, `sr2bpp_sum_idx`,
  `sr2bpp_sum_edgesOf`).
* `ModSr2BandRound2PhasePE`: the one-edge procedure `sr2bppPEBody` (`sr2bppPE_ends`).
* `ModSr2BandRound2PhaseDrv`: the generic pending-read driver `sr2bppDrvBody iF`
  (`sr2bppDrv_meets`, callee invariant `J` on prefixes of `sr2bppOrd`).
* `ModSr2BandRound2PhaseEdge`: edge-record callee `sr2bpeBody` (`sr2bpe_meets`, invariant
  `Sr2bpeInv`: records, bucket lists `sr2lcpBk (sr2bpeMx L)`, frame).
* `ModSr2BandRound2PhaseMass`: mass callee `sr2bpmBody` (`sr2bpm_meets`: `M[THETA] := max`).
* `ModSr2BandRound2PhaseReg`: registration callee `sr2bprBody` (`sr2bpr_meets`).
* `ModSr2BandRound2PhaseConv`: `sr2bpc_interf_eq` (contract `sr2bd2Interf` = callee `sr2bprInt`
  with `ξn = sr2bpcXi ξ`, `rowN = G.rowN`), `sr2bpc_grp_sum`, `sr2bpc_zmod_val`.
* `ModSr2BandRound2PhaseGrd`: phase edges `sr2bpgEdges μg L hL qlo qhi` of the edge list,
  `sr2bpg_pe_spec` (the PE procedure meets `Sr2lcpPESpec` with frz `sr2bpgFrz`, `sr2bpg_frzG`),
  `sr2bpg_own_sum` (sum over the edges owned by item `x`'s position = range-sum over its group,
  the form of `sr2bpmMassT`/`sr2bprIntT`; use it for `sr2bdTabMass`/`sr2bdInterf` with
  `own e := (sr2bppL ord)[e].2.2`).
* This file: the program `sr2bpProg` (main at index 0; drivers 1–3 with callees 4–6; greedy 7,
  PE 8, fill 9; depth `cD = 2`) and `sr2bpProg_get`.

Plan notes kept for reference (all carried out in the files above): the main body `sr2bpMainBody`
layout ECNT = SC, THETA = SC+1, XC = SC+2, HEAD = SC+3, BUF = HEAD+nB, NXT = BUF+Q,
EA = NXT+nRd·nB.
Pitfalls: in `refine` chains give explicit values to `hww _ (by omega)` bounds (metavariables
make omega/nlinarith fail); use `Ends.pieceThen … ; subst h` instead of `h ▸ ?_`; frame
equalities of `↑a + ↑t + 1` vs `↑a + (↑t + 1)` need `ring_nf`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The main procedure (index 0). Locals: `15 nRd, 16 ECNT, 17 THETA, 18 XC, 19 HEAD, 20 BUF,
21 NXT, 22 EA, 23 junk`. -/
def sr2bpMainBody : Stmt :=
  .set 15 (M (v 3 +' v 0)) ;;
  .set 16 (v 14) ;;
  .set 17 (v 14 +' k 1) ;;
  .set 18 (v 14 +' k 2) ;;
  .set 19 (v 14 +' k 3) ;;
  .set 20 (v 19 +' v 7) ;;
  .set 21 (v 20 +' v 2) ;;
  .set 22 (v 21 +' v 15 *' v 7) ;;
  .set 23 (k 0) ;;
  .store (v 16) (k 0) ;; .store (v 17) (k 0) ;; .store (v 18) (k 0) ;;
  .call 9 [v 13, v 15, k 0] 23 ;;
  .call 9 [v 19, v 7, k 0 -' k 1] 23 ;;
  .call 1 [v 8, v 9, v 10, v 3, v 11, v 6, v 1, v 2, v 9, v 4, v 5, v 22, v 21, v 19, v 16] 23 ;;
  .call 7 [v 7, v 2, k 0, v 12, v 19, v 21, v 20, v 22, k 0, k 0] 23 ;;
  .call 2 [v 8, v 9, v 10, v 3, v 11, v 6, v 1, v 2, v 9, v 4, v 5, v 17, k 0, k 0, k 0] 23 ;;
  .call 3 [v 8, v 9, v 10, v 3, v 11, v 6, v 1, v 2, v 9, v 4, v 5, v 12, v 13, v 17, v 18] 23 ;;
  .set 0 (M (v 18))

/-- The program of S1b-2a. -/
def sr2bpProg : Program :=
  [sr2bpMainBody, sr2bppDrvBody 4, sr2bppDrvBody 5, sr2bppDrvBody 6, sr2bpeBody, sr2bpmBody,
    sr2bprBody, sr2lcpGBody 8, sr2bppPEBody, sr2lcpFillBody]

theorem sr2bpProg_get (R : Program) :
    (sr2bpProg ++ R)[0]? = some sr2bpMainBody ∧ (sr2bpProg ++ R)[1]? = some (sr2bppDrvBody 4) ∧
    (sr2bpProg ++ R)[2]? = some (sr2bppDrvBody 5) ∧ (sr2bpProg ++ R)[3]? = some (sr2bppDrvBody 6) ∧
    (sr2bpProg ++ R)[4]? = some sr2bpeBody ∧ (sr2bpProg ++ R)[5]? = some sr2bpmBody ∧
    (sr2bpProg ++ R)[6]? = some sr2bprBody ∧ (sr2bpProg ++ R)[7]? = some (sr2lcpGBody 8) ∧
    (sr2bpProg ++ R)[8]? = some sr2bppPEBody ∧ (sr2bpProg ++ R)[9]? = some sr2lcpFillBody := by
  simp [sr2bpProg]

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
# Shared-rows 2.8532298: S1b-2a phases, auxiliary facts (`ModSr2BandRound2PhaseAux`)

Pure facts for the main procedure of the phase part:
* items of the loop order (`sr2bpa_item`), independence of the flag test off the reads
  (`sr2bpa_ord_congr`), the number of items and edges (`sr2bpa_ord_len`, `sr2bpa_L_len`);
* the driver time (`sr2bpa_drvTime_le`);
* the edge fields `sr2bpaQlo`/`sr2bpaQhi`, the phase edges `sr2bpaEdges`, and the table mass and
  interference of a pending read as the callees' `sr2bpmMass`/`sr2bprInt`
  (`sr2bpa_tabMass_eq`, `sr2bpa_interf_eq`), the table sum (`sr2bpa_tab_le`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Items
variable {numR nB nG eb : ℕ} (G : Sr2bd2Grp numR nB nG eb)

theorem sr2bpa_item {eOff : ℕ → ℕ} {pd : ℕ → Bool} {x : Sr2bppIt}
    (hx : x ∈ sr2bppOrd G eOff pd) :
    x.1 < nB ∧ x.2.2.1 ≤ x.1 ∧ x.1 < x.2.2.2 ∧ x.2.2.2 ≤ nB ∧ x.2.2.2 - x.2.2.1 ≤ 2 ^ eb ∧
      G.rowN x.1 < numR ∧ eOff (G.rowN x.1) ≤ x.2.1 ∧ x.2.1 < eOff (G.rowN x.1 + 1) ∧
      pd x.2.1 = true ∧ x.2.2.1 = G.goff (G.gidx x.1) ∧ x.2.2.2 = G.goff (G.gidx x.1 + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sr2bpp_mem_ord G hx
  obtain ⟨s1, s2, s3⟩ := G.gidx_spec h1
  have hend : G.goff (G.gidx x.1 + 1) ≤ nB := by
    have h := G.goff_mono' (a := G.gidx x.1 + 1) (b := nG) (by omega) le_rfl
    rwa [G.goff_end] at h
  have hgr := G.grp_rows _ s1
  refine ⟨h1, by omega, by omega, by omega, by omega, ?_, h4, h5, h6, h2, h3⟩
  simp [Sr2bd2Grp.rowN, h1]

theorem sr2bpa_item_pos {eOff : ℕ → ℕ} {pd : ℕ → Bool}
    (hmono : ∀ a b, a ≤ b → b ≤ numR → eOff a ≤ eOff b) {x : Sr2bppIt}
    (hx : x ∈ sr2bppOrd G eOff pd) : x.2.1 < eOff numR := by
  obtain ⟨-, -, -, -, -, hr, -, h2, -⟩ := sr2bpa_item G hx
  have := hmono (G.rowN x.1 + 1) numR (by omega) le_rfl
  omega

theorem sr2bpa_ord_congr {eOff : ℕ → ℕ} (hmono : ∀ a b, a ≤ b → b ≤ numR → eOff a ≤ eOff b)
    {pd pd' : ℕ → Bool} (h : ∀ p < eOff numR, pd p = pd' p) :
    sr2bppOrd G eOff pd = sr2bppOrd G eOff pd' := by
  unfold sr2bppOrd sr2bppOrdG
  refine List.flatMap_congr fun g hg => List.flatMap_congr fun k hk => ?_
  have hgn : g < nG := List.mem_range.1 hg
  have hk' := List.mem_range'_1.1 hk
  have hend : G.goff (g + 1) ≤ nB := by
    have h := G.goff_mono' (a := g + 1) (b := nG) (by omega) le_rfl
    rwa [G.goff_end] at h
  have hkB : k < nB := by omega
  have hr : G.rowN k < numR := by simp [Sr2bd2Grp.rowN, hkB]
  have he := hmono (G.rowN k + 1) numR (by omega) le_rfl
  unfold sr2bppOrdK
  congr 1
  refine List.filter_congr fun p hp => ?_
  have := List.mem_range'_1.1 hp
  exact h p (by omega)

theorem sr2bpa_ord_len {eOff : ℕ → ℕ} (pd : ℕ → Bool)
    (hmono : ∀ a b, a ≤ b → b ≤ numR → eOff a ≤ eOff b) :
    (sr2bppOrd G eOff pd).length ≤ eOff numR := by
  have hnd := sr2bpp_ord_nodup G pd hmono
  have hsub : ((sr2bppOrd G eOff pd).map fun x => x.2.1).toFinset ⊆
      Finset.range (eOff numR) := by
    intro p hp
    simp only [List.mem_toFinset, List.mem_map] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    exact Finset.mem_range.2 (sr2bpa_item_pos G hmono hx)
  have := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup hnd, List.length_map, Finset.card_range] at this

theorem sr2bpa_L_len (l : List Sr2bppIt) (m : ℕ) (h : ∀ x ∈ l, x.2.2.2 - x.2.2.1 ≤ m) :
    (sr2bppL l).length ≤ l.length * m := by
  induction l with
  | nil => simp [sr2bppL]
  | cons x t ih =>
    have h1 := sr2bpp_edgesOf_length x
    have h2 := h x (by simp)
    have h3 := ih (fun y hy => h y (by simp [hy]))
    simp only [sr2bppL, List.flatMap_cons, List.length_append, List.length_cons] at h3 ⊢
    rw [add_mul, one_mul]
    omega

/-- The phase edges of items of the loop order are well formed. -/
theorem sr2bpa_ok {eOff : ℕ → ℕ} {pd : ℕ → Bool} (l : List Sr2bppIt)
    (hl : ∀ x ∈ l, x ∈ sr2bppOrd G eOff pd) : Sr2bpgOK nB (sr2bppL l) := by
  intro y hy
  obtain ⟨x, hx, hyx⟩ := List.mem_flatMap.1 hy
  obtain ⟨e1, e2, e3, e4, -⟩ := sr2bpp_mem_edgesOf hyx
  obtain ⟨i1, -, -, i4, -⟩ := sr2bpa_item G (hl x hx)
  exact ⟨by omega, by omega, by omega⟩

/-- Sum over the groups of sums over their index ranges. -/
theorem sr2bpa_grp_sum (f : ℕ → ℕ) :
    ∑ g ∈ Finset.range nG, ∑ k ∈ Finset.Ico (G.goff g) (G.goff (g + 1)), f k =
      ∑ k ∈ Finset.range nB, f k := by
  have h2 : ∀ n ≤ nG, ∑ k ∈ Finset.range (G.goff n), f k =
      ∑ g ∈ Finset.range n, ∑ k ∈ Finset.Ico (G.goff g) (G.goff (g + 1)), f k := by
    intro n hn
    induction n with
    | zero => simp [G.goff_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih (by omega), Finset.range_eq_Ico, Finset.range_eq_Ico,
        Finset.sum_Ico_consecutive _ (Nat.zero_le _) (G.goff_mono n (by omega))]
  rw [← h2 nG le_rfl, G.goff_end]

theorem sr2bpa_bReads {numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) :
    G.bReads csr = ∑ k ∈ Finset.range nB, (csr.eOff (G.rowN k + 1) - csr.eOff (G.rowN k)) := by
  unfold Sr2bd2Grp.bReads
  rw [← Fin.sum_univ_eq_sum_range (fun k => csr.eOff (G.rowN k + 1) - csr.eOff (G.rowN k)) nB]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Sr2bd2Grp.rowN, k.2]

/-- The driver time. -/
theorem sr2bpa_drvTime_le {numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (Tc : ℕ) :
    sr2bppDrvTime G csr.eOff Tc ≤ 60 * nG + 60 * nB + 20 + G.bReads csr * (Tc + 40) := by
  unfold sr2bppDrvTime
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    sr2bpa_grp_sum G (fun k => 60 + (csr.eOff (G.rowN k + 1) - csr.eOff (G.rowN k)) * (Tc + 40)),
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.sum_mul,
    ← sr2bpa_bReads G csr]
  omega

end Items

/-! ## Sums -/

theorem sr2bpa_sum_zmod {m : ℕ} (f : ℕ → ℤ) :
    ∑ x : ZMod (2 ^ m), f x.val = ∑ t ∈ Finset.range (2 ^ m), f t := by
  refine Finset.sum_nbij' (fun x => x.val) (fun t => (t : ZMod (2 ^ m))) ?_ ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro t _; exact Finset.mem_univ _
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro t ht; exact ZMod.val_cast_of_lt (Finset.mem_range.mp ht)
  · intro x _; rfl

/-- A cast of a sum of `toNat`s of nonnegative terms. -/
theorem sr2bpa_cast_sum {α : Type*} (s : Finset α) (f : α → ℤ) (h : ∀ i ∈ s, 0 ≤ f i) :
    ((∑ i ∈ s, (f i).toNat : ℕ) : ℤ) = ∑ i ∈ s, f i := by
  push_cast
  exact Finset.sum_congr rfl fun i hi => Int.toNat_of_nonneg (h i hi)

/-- Sum over `Fin Q` of a table read at `(c + Q − d) % Q`, `c < Q`. -/
theorem sr2bpa_sum_rot {Q : ℕ} [NeZero Q] (F : ℕ → ℕ) {c : ℕ} (hc : c < Q) :
    ∑ d : Fin Q, F ((c + Q - d.val) % Q) = ∑ δ ∈ Finset.range Q, F δ := by
  have h1 : ∀ d : Fin Q, (c + Q - d.val) % Q = ((⟨c, hc⟩ : Fin Q) - d).val := fun d => by
    rw [Fin.sub_def]; simp only; congr 1; have := d.isLt; omega
  simp_rw [h1]
  exact (Equiv.sum_comp (Equiv.subLeft (⟨c, hc⟩ : Fin Q)) (fun d : Fin Q => F d.val)).trans
    (Fin.sum_univ_eq_sum_range F Q)

/-! ## The phase edges -/

/-- Table start of edge `e` of `L`. -/
def sr2bpaQlo (rowN fI : ℕ → ℕ) (HIST numI Q : ℕ) (L : List (ℕ × ℕ × ℕ)) (e : ℕ) : ℕ :=
  sr2bpeQlo rowN fI HIST numI Q (L.getD e (0, 0, 0))

/-- Read value of edge `e` of `L`. -/
def sr2bpaQhi (fD : ℕ → ℕ) (L : List (ℕ × ℕ × ℕ)) (e : ℕ) : ℕ := fD (L.getD e (0, 0, 0)).2.2

theorem sr2bpa_getD (L : List (ℕ × ℕ × ℕ)) {e : ℕ} (he : e < L.length) :
    L.getD e (0, 0, 0) = L[e] := by
  simp [List.getD_eq_getElem?_getD, he]

section Edges
variable {nB Q : ℕ} [NeZero Q]

/-- The phase edges of the items `l`. -/
def sr2bpaEdges (μ : ℕ → ℤ) (rowN fI fD : ℕ → ℕ) (HIST numI : ℕ) (l : List Sr2bppIt)
    (hL : Sr2bpgOK nB (sr2bppL l)) : Fin (sr2bppL l).length → PhaseEdge nB Q :=
  sr2bpgEdges (Q := Q) μ (sr2bppL l) hL (sr2bpaQlo rowN fI HIST numI Q (sr2bppL l))
    (sr2bpaQhi fD (sr2bppL l))

/-- The phases as naturals. -/
def sr2bpaXn (ξ : Fin nB → Fin Q) (k : ℕ) : ℕ := if h : k < nB then (ξ ⟨k, h⟩).val else 0

/-- The owner (read position) of an edge. -/
def sr2bpaOwn (l : List Sr2bppIt) (e : Fin (sr2bppL l).length) : ℕ := (sr2bppL l)[e].2.2

theorem sr2bpa_cost (μ : ℕ → ℤ) (rowN fI fD : ℕ → ℕ) (HIST numI : ℕ) (l : List Sr2bppIt)
    (hL : Sr2bpgOK nB (sr2bppL l)) (e : Fin (sr2bppL l).length) (d : Fin Q) :
    (sr2bpaEdges (Q := Q) μ rowN fI fD HIST numI l hL e).cost d =
      (μ (HIST + (rowN (sr2bppL l)[e.val].2.1 * numI + fI (sr2bppL l)[e.val].2.2) * Q +
        (fD (sr2bppL l)[e.val].2.2 + Q - d.val) % Q)).toNat := by
  simp only [sr2bpaEdges, sr2bpgEdges, sr2bpaQlo, sr2bpaQhi, sr2bpa_getD _ e.isLt, sr2bpeQlo]
  try rfl

/-- The table mass of the read of item `x` is the callee's mass. -/
theorem sr2bpa_tabMass_eq (μ : ℕ → ℤ) (rowN fI fD : ℕ → ℕ) (HIST numI : ℕ)
    (l : List Sr2bppIt) (hL : Sr2bpgOK nB (sr2bppL l)) (hnd : (l.map fun x => x.2.1).Nodup)
    {x : Sr2bppIt} (hx : x ∈ l) (hfD : fD x.2.1 < Q)
    (hnn : ∀ j < x.2.2.2 - x.2.2.1, ∀ δ < Q,
      0 ≤ μ (HIST + (rowN (x.2.2.1 + j) * numI + fI x.2.1) * Q + δ)) :
    (sr2bdTabMass (sr2bpaEdges (Q := Q) μ rowN fI fD HIST numI l hL) (sr2bpaOwn l) x.2.1 : ℤ) =
      sr2bpmMass μ rowN fI HIST numI Q x := by
  let h : ℕ × ℕ × ℕ → ℕ := fun y =>
    ∑ δ ∈ Finset.range Q, (μ (HIST + (rowN y.2.1 * numI + fI y.2.2) * Q + δ)).toNat
  have hc : ∀ e : Fin (sr2bppL l).length, sr2bpaOwn l e = x.2.1 →
      ∑ d : Fin Q, (sr2bpaEdges (Q := Q) μ rowN fI fD HIST numI l hL e).cost d =
        h (sr2bppL l)[e] := by
    intro e he
    simp only [sr2bpa_cost, h]
    unfold sr2bpaOwn at he
    simp only [Fin.getElem_fin] at he ⊢
    rw [he]
    exact sr2bpa_sum_rot (fun δ => (μ (HIST + (rowN (sr2bppL l)[e.val].2.1 * numI + fI x.2.1) *
      Q + δ)).toNat) hfD
  unfold sr2bdTabMass
  rw [Finset.sum_congr rfl fun e he => hc e (Finset.mem_filter.1 he).2]
  have hown := sr2bpg_own_sum l hnd hx h
  unfold sr2bpaOwn
  rw [hown]
  unfold sr2bpmMass sr2bpmMassT
  push_cast
  refine Finset.sum_congr rfl fun j hj => ?_
  split_ifs
  · simp only [h, sr2bpmRowSum]
    exact sr2bpa_cast_sum _ _ fun δ hδ => hnn j (Finset.mem_range.1 hj) δ (Finset.mem_range.1 hδ)
  · rfl

/-- The interference of the read of item `x` under phases `ξ` is the callee's. -/
theorem sr2bpa_interf_eq (μ : ℕ → ℤ) (rowN fI fD : ℕ → ℕ) (HIST numI : ℕ)
    (l : List Sr2bppIt) (hL : Sr2bpgOK nB (sr2bppL l)) (hnd : (l.map fun x => x.2.1).Nodup)
    (ξ : Fin nB → Fin Q) {x : Sr2bppIt} (hx : x ∈ l) (hfD : fD x.2.1 < Q)
    (hnn : ∀ j < x.2.2.2 - x.2.2.1, ∀ δ < Q,
      0 ≤ μ (HIST + (rowN (x.2.2.1 + j) * numI + fI x.2.1) * Q + δ)) :
    (sr2bdInterf (sr2bpaEdges (Q := Q) μ rowN fI fD HIST numI l hL) (sr2bpaOwn l) ξ x.2.1 : ℤ) =
      sr2bprInt μ rowN fI fD (sr2bpaXn ξ) HIST numI Q x := by
  let h : ℕ × ℕ × ℕ → ℕ := fun y =>
    (μ (HIST + (rowN y.2.1 * numI + fI y.2.2) * Q +
      (fD y.2.2 + Q - sr2bpaXn ξ y.1 + sr2bpaXn ξ y.2.1) % Q)).toNat
  have hc : ∀ e : Fin (sr2bppL l).length, sr2bpaOwn l e = x.2.1 →
      (sr2bpaEdges (Q := Q) μ rowN fI fD HIST numI l hL e).cost
        (ξ (sr2bpaEdges (Q := Q) μ rowN fI fD HIST numI l hL e).a -
          ξ (sr2bpaEdges (Q := Q) μ rowN fI fD HIST numI l hL e).b) = h (sr2bppL l)[e] := by
    intro e he
    unfold sr2bpaOwn at he
    have hok := hL _ (List.getElem_mem e.isLt)
    have ha : (sr2bpaEdges (Q := Q) μ rowN fI fD HIST numI l hL e).a =
        ⟨(sr2bppL l)[e.val].1, hok.1⟩ := rfl
    have hb : (sr2bpaEdges (Q := Q) μ rowN fI fD HIST numI l hL e).b =
        ⟨(sr2bppL l)[e.val].2.1, hok.2.1⟩ := rfl
    rw [ha, hb, sr2bpa_cost, Fin.sub_def]
    simp only [h, sr2bpaXn, Fin.getElem_fin, Fin.val_mk] at he ⊢
    rw [he, dif_pos hok.1, dif_pos hok.2.1, sr2bpg_mod Q _ _ _ (ξ _).isLt (ξ _).isLt]
  unfold sr2bdInterf
  rw [Finset.sum_congr rfl fun e he => hc e (Finset.mem_filter.1 he).2]
  have hown := sr2bpg_own_sum l hnd hx h
  unfold sr2bpaOwn
  rw [hown]
  unfold sr2bprInt sr2bprIntT
  push_cast
  refine Finset.sum_congr rfl fun j hj => ?_
  split_ifs
  · simp only [h, sr2bprCell]
    exact Int.toNat_of_nonneg (hnn j (Finset.mem_range.1 hj) _ (Nat.mod_lt _ (NeZero.pos Q)))
  · rfl

/-- The table sum of the phase edges: at most `capB` per edge. -/
theorem sr2bpa_tab_le (μ : ℕ → ℤ) (rowN fI fD : ℕ → ℕ) (HIST numI capB : ℕ)
    (l : List Sr2bppIt) (hL : Sr2bpgOK nB (sr2bppL l))
    (hfD : ∀ y ∈ sr2bppL l, fD y.2.2 < Q)
    (hrs : ∀ y ∈ sr2bppL l, ∑ δ ∈ Finset.range Q,
      (μ (HIST + (rowN y.2.1 * numI + fI y.2.2) * Q + δ)).toNat ≤ capB) :
    phaseTableSum (sr2bpaEdges (Q := Q) μ rowN fI fD HIST numI l hL) ≤
      (sr2bppL l).length * capB := by
  unfold phaseTableSum
  have : ∀ e : Fin (sr2bppL l).length,
      ∑ d : Fin Q, (sr2bpaEdges (Q := Q) μ rowN fI fD HIST numI l hL e).cost d ≤ capB := by
    intro e
    simp only [sr2bpa_cost, Fin.getElem_fin]
    rw [sr2bpa_sum_rot (fun δ => (μ (HIST + (rowN (sr2bppL l)[e.val].2.1 * numI +
      fI (sr2bppL l)[e.val].2.2) * Q + δ)).toNat) (hfD _ (List.getElem_mem e.isLt))]
    exact hrs _ (List.getElem_mem e.isLt)
  calc _ ≤ ∑ _e : Fin (sr2bppL l).length, capB := Finset.sum_le_sum fun e _ => this e
    _ = _ := by simp

end Edges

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
# Shared-rows 2.8532298: S1b-2a phases, the inputs of the main procedure (`ModSr2BandRound2PhaseLay`)

`Sr2bpIn`: the facts about the inputs and the layout that the passes of the main procedure use
(table size `Q`, scratch start `SC`), derived from the hypotheses of `Sr2bd2PhaseSpec` with
`Q = 2^w`, `cS = 8`, `cW = 8` (`sr2bp_in_of`). The scratch layout from `SC`: `ECNT = SC`,
`THETA = SC+1`, `XC = SC+2`, `HEAD = SC+3`, `BUF = HEAD+nB`, `NXT = BUF+Q`, `EA = NXT+E0·nB`
(`E0 = eOff numR`), records up to `EA + 6·E0·nB`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The column of read `p`. -/
def sr2bpFI {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (p : ℕ) : ℕ := (csr.eI p).val

/-- The value of read `p`. -/
def sr2bpFD {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (p : ℕ) : ℕ := (csr.eD p).val

/-- The flag test. -/
def sr2bpPd (μ : ℕ → ℤ) (FLAG : ℕ) (p : ℕ) : Bool := decide (μ (FLAG + p) = 1)

/-- Inputs and layout of the main procedure. -/
structure Sr2bpIn (lim : Limits) {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) (Q HIST eb nB nG ROWS GOFF FLAG XI REG SC : ℕ)
    (G : Sr2bd2Grp numR nB nG eb) : Prop where
  Qpos : 0 < Q
  nB0 : 0 < nB
  mem : G.Mem μ ROWS GOFF
  rows : ∀ k' < nB, μ (ROWS + k') = (G.rowN k' : ℤ) ∧ G.rowN k' < numR
  nn : ∀ r < numR, ∀ i < numI, ∀ δ < Q, 0 ≤ μ (HIST + (r * numI + i) * Q + δ)
  rs : ∀ r < numR, ∀ i < numI, sr2bpmRowSum μ (fun r => r) HIST numI Q i r Q ≤ (inst.capB : ℤ)
  eD : ∀ p, (csr.eD p).val < Q
  lR : ROWS + nB ≤ XI
  lH : HIST + numR * numI * Q ≤ XI
  lG : GOFF + nG + 1 ≤ XI
  lE : csr.E_OFF + numR + 1 ≤ XI
  lEI : ∀ p < csr.eOff numR, csr.E_I + p < XI
  lED : ∀ p < csr.eOff numR, csr.E_D + p < XI
  lF : ∀ p < csr.eOff numR, FLAG + p < XI
  lXR : XI + nB ≤ REG
  lRS : REG + csr.eOff numR ≤ SC
  spE : SC + 3 + nB + Q + 7 * (csr.eOff numR * nB) ≤ lim.space
  sw : (lim.space : ℤ) ≤ lim.word
  wB : ((nB * inst.capB : ℕ) : ℤ) ≤ lim.word
  wR : ((Q * (nB * inst.capB) + 2 * (nB * inst.capB) + 1 : ℕ) : ℤ) ≤ lim.word
  w3 : ((3 * Q : ℕ) : ℤ) ≤ lim.word
  w6 : (6 : ℤ) ≤ lim.word
  wT : ((csr.eOff numR * nB * inst.capB : ℕ) : ℤ) ≤ lim.word

theorem sr2bp_cell_le {r i numR numI Q : ℕ} (hr : r < numR) (hi : i < numI) :
    (r * numI + i) * Q + Q ≤ numR * numI * Q := by
  have h1 : r * numI + i + 1 ≤ numR * numI := by
    have : (r + 1) * numI ≤ numR * numI := Nat.mul_le_mul_right _ hr
    rw [add_mul, one_mul] at this; omega
  calc (r * numI + i) * Q + Q = (r * numI + i + 1) * Q := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h1

/-- The inputs of the main procedure from the hypotheses of the contract. -/
theorem sr2bp_in_of (lim : Limits) {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    {μ : ℕ → ℤ} (csr : SrListCsr inst μ) {HIST eb nB nG ROWS GOFF FLAG XI REG SC : ℕ}
    (G : Sr2bd2Grp numR nB nG eb) (hB : 0 < nB) (hGM : G.Mem μ ROWS GOFF)
    (hH : Sr2bdHistIn inst μ HIST)
    (hlow : ∀ a, sr2bd2PhaseIn csr HIST nB nG ROWS GOFF FLAG a → a < XI)
    (hXR : XI + nB ≤ REG) (hRS : REG + csr.eOff numR ≤ SC)
    (hsp : SC + 8 * (1 + nB + 2 ^ w + csr.eOff numR * nB * 2 ^ w) ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hww : ((8 * ((1 + csr.eOff numR) * (1 + nB) * 2 ^ w * (1 + inst.capB)) : ℕ) : ℤ) ≤
      lim.word) :
    Sr2bpIn lim csr (2 ^ w) HIST eb nB nG ROWS GOFF FLAG XI REG SC G := by
  have hQ : 0 < 2 ^ w := Nat.two_pow_pos w
  have hnR : 0 < numR := Fin.pos (G.rows ⟨0, hB⟩)
  have hnI : 0 < numI := (csr.eI 0).pos
  have hRIQ : 0 < numR * numI * 2 ^ w := Nat.mul_pos (Nat.mul_pos hnR hnI) hQ
  -- word facts
  have hW : ∀ n : ℕ, n ≤ 8 * ((1 + csr.eOff numR) * (1 + nB) * 2 ^ w * (1 + inst.capB)) →
      ((n : ℕ) : ℤ) ≤ lim.word := fun n hn => le_trans (by exact_mod_cast hn) hww
  obtain ⟨A, hA⟩ : ∃ A, A = 2 ^ w + nB * 2 ^ w + 2 ^ w * inst.capB + 2 ^ w * (nB * inst.capB) := ⟨_, rfl⟩
  have e1 : (1 + csr.eOff numR) * (1 + nB) * 2 ^ w * (1 + inst.capB) = A + csr.eOff numR * A := by rw [hA]; ring
  have h12 : nB * inst.capB ≤ 2 ^ w * (nB * inst.capB) := Nat.le_mul_of_pos_left _ hQ
  have hE : csr.eOff numR * (nB * inst.capB) ≤ csr.eOff numR * A := Nat.mul_le_mul_left _ (by omega)
  have hE' : csr.eOff numR * nB * inst.capB = csr.eOff numR * (nB * inst.capB) := by ring
  refine
    { Qpos := hQ
      nB0 := hB
      mem := hGM
      rows := fun k' hk => ⟨by simpa [Sr2bd2Grp.rowN, hk] using hGM.1 ⟨k', hk⟩,
        by simp [Sr2bd2Grp.rowN, hk]⟩
      nn := fun r hr i hi δ hδ => ?_
      rs := fun r hr i hi => ?_
      eD := fun p => ZMod.val_lt _
      lR := ?_
      lH := ?_
      lG := ?_
      lE := ?_
      lEI := fun p hp => hlow _ (Or.inr (Or.inl ⟨by omega, by omega⟩))
      lED := fun p hp => hlow _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      lF := fun p hp => hlow _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by omega, by omega⟩))))))
      lXR := hXR
      lRS := hRS
      spE := ?_
      sw := hsw
      wB := hW _ (by rw [e1]; omega)
      wR := hW _ ?_
      w3 := hW _ (by rw [e1]; omega)
      w6 := le_trans (by norm_num) (hW 8 (by rw [e1]; omega))
      wT := hW _ (by rw [e1]; omega) }
  · have h := hH.1 ⟨r, hr⟩ ⟨i, hi⟩ (δ : ZMod (2 ^ w))
    rw [ZMod.val_cast_of_lt hδ] at h
    exact le_trans (by positivity) h
  · have h := hH.2 ⟨r, hr⟩ ⟨i, hi⟩
    rw [sr2bpa_sum_zmod (fun t => μ (HIST + (r * numI + i) * 2 ^ w + t))] at h
    exact h
  · have := hlow (ROWS + nB - 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
    omega
  · have := hlow (HIST + numR * numI * 2 ^ w - 1)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
    omega
  · have := hlow (GOFF + nG) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by omega, by omega⟩))))))
    omega
  · have := hlow (csr.E_OFF + numR) (Or.inl ⟨by omega, by omega⟩)
    omega
  · have : csr.eOff numR * nB ≤ csr.eOff numR * nB * 2 ^ w := Nat.le_mul_of_pos_right _ hQ
    omega
  · rw [e1]; omega

section
variable {lim : Limits} {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  {csr : SrListCsr inst μ} {Q HIST eb nB nG ROWS GOFF FLAG XI REG SC : ℕ}
  {G : Sr2bd2Grp numR nB nG eb}

theorem Sr2bpIn.mono (_hin : Sr2bpIn lim csr Q HIST eb nB nG ROWS GOFF FLAG XI REG SC G) :
    ∀ a b, a ≤ b → b ≤ numR → csr.eOff a ≤ csr.eOff b := fun _ _ h1 h2 => csr.eOff_mono_le h1 h2

/-- The loop order does not depend on the memory above `XI`. -/
theorem Sr2bpIn.ord_eq (hin : Sr2bpIn lim csr Q HIST eb nB nG ROWS GOFF FLAG XI REG SC G)
    {μ' : ℕ → ℤ} (hfz : ∀ a < XI, μ' a = μ a) :
    sr2bppOrd G csr.eOff (fun p => decide (μ' (FLAG + p) = 1)) =
      sr2bppOrd G csr.eOff (sr2bpPd μ FLAG) :=
  sr2bpa_ord_congr G hin.mono fun p hp => by simp [sr2bpPd, hfz _ (hin.lF p hp)]

/-- The driver hypotheses from the inputs. -/
theorem Sr2bpIn.drvHyp (hin : Sr2bpIn lim csr Q HIST eb nB nG ROWS GOFF FLAG XI REG SC G)
    {P : Program} {d iF : ℕ} {μ' : ℕ → ℤ} (hfz : ∀ a < XI, μ' a = μ a)
    {a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : ℤ} {J : List Sr2bppIt → (ℕ → ℤ) → Prop} {Tc : ℕ}
    (hcall : ∀ (pre : List Sr2bppIt) (x : Sr2bppIt) (μ'' : ℕ → ℤ),
      pre ++ [x] <+: sr2bppOrd G csr.eOff (sr2bpPd μ FLAG) → J pre μ'' →
      Meets lim P iF (d + 1) [(x.1 : ℤ), (x.2.1 : ℤ), (x.2.2.1 : ℤ), (x.2.2.2 : ℤ), a5, a6, a7,
        a8, a9, a10, a11, a12, a13, a14] μ'' Tc (fun _ μ''' => J (pre ++ [x]) μ'''))
    (hfrz : ∀ pre μ'', J pre μ'' → ∀ a < XI, μ'' a = μ' a) (hd : d < lim.depth) :
    Sr2bppDrvHyp lim P d iF G csr.eOff μ' ROWS GOFF csr.E_OFF FLAG XI a5 a6 a7 a8 a9 a10 a11
      a12 a13 a14 J Tc where
  call := fun pre x μ'' hp hJ => hcall pre x μ'' (by rwa [hin.ord_eq hfz] at hp) hJ
  frz := hfrz
  mem := ⟨fun k => by
      rw [hfz _ (by have := k.2; have := hin.lR; omega)]; exact hin.mem.1 k,
    fun g hg => by rw [hfz _ (by have := hin.lG; omega)]; exact hin.mem.2 g hg⟩
  eoff := fun r hr => by rw [hfz _ (by have := hin.lE; omega)]; exact csr.heOff_mem r hr
  emono := hin.mono
  lG := hin.lG
  lR := hin.lR
  lE := hin.lE
  lF := hin.lF
  sp := by have := hin.spE; have := hin.lXR; have := hin.lRS; omega
  sw := hin.sw
  dp := hd

/-- Facts about an item of the loop order. -/
theorem Sr2bpIn.item (hin : Sr2bpIn lim csr Q HIST eb nB nG ROWS GOFF FLAG XI REG SC G)
    {pre : List Sr2bppIt} {x : Sr2bppIt}
    (hp : pre ++ [x] <+: sr2bppOrd G csr.eOff (sr2bpPd μ FLAG)) :
    x ∈ sr2bppOrd G csr.eOff (sr2bpPd μ FLAG) ∧ x.1 < nB ∧ x.2.2.1 ≤ x.2.2.2 ∧
      x.2.2.2 ≤ nB ∧ x.2.2.2 - x.2.2.1 ≤ 2 ^ eb ∧ x.2.1 < csr.eOff numR ∧
      pre.length + 1 ≤ csr.eOff numR := by
  have hx : x ∈ sr2bppOrd G csr.eOff (sr2bpPd μ FLAG) :=
    hp.subset (List.mem_append_right _ (List.mem_singleton_self x))
  obtain ⟨i1, i2, i3, i4, i5, -⟩ := sr2bpa_item G hx
  have hl := hp.length_le.trans (sr2bpa_ord_len G _ hin.mono)
  simp only [List.length_append, List.length_singleton] at hl
  exact ⟨hx, i1, by omega, i4, i5, sr2bpa_item_pos G hin.mono hx, hl⟩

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
# Shared-rows 2.8532298: S1b-2a phases, the edge pass (`ModSr2BandRound2PhaseP1`)

`sr2bp1_meets`: driver 1 with the edge callee writes the records, next table and bucket heads
of all phase edges `sr2bppL ord` (`Sr2bpeInv`), from `ECNT = 0` and `HEAD[c] = −1`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section
variable {lim : Limits} {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  {csr : SrListCsr inst μ} {Q HIST eb nB nG ROWS GOFF FLAG XI REG SC : ℕ}
  {G : Sr2bd2Grp numR nB nG eb}

theorem sr2bp_L_append (pre : List Sr2bppIt) (x : Sr2bppIt) :
    sr2bppL (pre ++ [x]) = sr2bppL pre ++ sr2bppEdgesOf (x.1, x.2.1, x.2.2.1, x.2.2.2) := by
  simp [sr2bppL]

/-- Edges of a prefix of the loop order: at most `|prefix| · nB`. -/
theorem Sr2bpIn.L_len (hin : Sr2bpIn lim csr Q HIST eb nB nG ROWS GOFF FLAG XI REG SC G)
    {pre : List Sr2bppIt} (hp : pre <+: sr2bppOrd G csr.eOff (sr2bpPd μ FLAG)) :
    (sr2bppL pre).length ≤ pre.length * nB :=
  sr2bpa_L_len pre nB fun y hy => by
    have := sr2bpa_item G (hp.subset hy); omega

set_option maxHeartbeats 1000000 in
/-- **The edge pass.** -/
theorem sr2bp1_meets (hin : Sr2bpIn lim csr Q HIST eb nB nG ROWS GOFF FLAG XI REG SC G)
    {P : Program} {dp : ℕ} (hP1 : P[1]? = some (sr2bppDrvBody 4))
    (hP4 : P[4]? = some sr2bpeBody) {μ3 : ℕ → ℤ} (hfz : ∀ a < XI, μ3 a = μ a)
    (hC : μ3 SC = 0) (hH : ∀ c < nB, μ3 (SC + 3 + c) = -1) (hd : dp + 1 < lim.depth) :
    Meets lim P 1 (dp + 1) [(nG : ℤ), (ROWS : ℤ), (GOFF : ℤ), (csr.E_OFF : ℤ), (FLAG : ℤ),
      (HIST : ℤ), (numI : ℤ), (Q : ℤ), (ROWS : ℤ), (csr.E_I : ℤ), (csr.E_D : ℤ),
      ((SC + 3 + nB + Q + csr.eOff numR * nB : ℕ) : ℤ), ((SC + 3 + nB + Q : ℕ) : ℤ),
      ((SC + 3 : ℕ) : ℤ), (SC : ℤ)] μ3
      (sr2bppDrvTime G csr.eOff (sr2bpeTime (2 ^ eb)))
      (fun _ μ' => Sr2bpeInv μ3 μ' G.rowN (sr2bpFI csr) (sr2bpFD csr) HIST numI Q
        (SC + 3 + nB + Q + csr.eOff numR * nB) (SC + 3 + nB + Q) (SC + 3) SC nB
        (sr2bppL (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG)))) := by
  have lXR := hin.lXR; have lRS := hin.lRS; have spE := hin.spE
  let J : List Sr2bppIt → (ℕ → ℤ) → Prop := fun pre μ' =>
    Sr2bpeInv μ3 μ' G.rowN (sr2bpFI csr) (sr2bpFD csr) HIST numI Q
      (SC + 3 + nB + Q + csr.eOff numR * nB) (SC + 3 + nB + Q) (SC + 3) SC nB (sr2bppL pre)
  have Hy : Sr2bpeHyp lim μ3 G.rowN HIST numI Q ROWS (SC + 3 + nB + Q + csr.eOff numR * nB)
      (SC + 3 + nB + Q) (SC + 3) SC nB numR (csr.eOff numR * nB) XI :=
    { rows := fun k' hk => by
        rw [hfz _ (by have := hin.lR; omega)]; exact hin.rows k' hk
      lR := hin.lR
      lH := hin.lH
      lC := by omega
      lCH := by omega
      lHN := by omega
      lNE := by omega
      sp := by omega
      sw := hin.sw
      w6 := hin.w6
      Qpos := hin.Qpos }
  have H := hin.drvHyp (P := P) (d := dp + 1) (iF := 4) hfz (a5 := (HIST : ℤ)) (a6 := (numI : ℤ)) (a7 := (Q : ℤ)) (a8 := (ROWS : ℤ))
    (a9 := (csr.E_I : ℤ)) (a10 := (csr.E_D : ℤ)) (a11 := ((SC + 3 + nB + Q + csr.eOff numR * nB : ℕ) : ℤ))
    (a12 := ((SC + 3 + nB + Q : ℕ) : ℤ)) (a13 := ((SC + 3 : ℕ) : ℤ)) (a14 := (SC : ℤ))
    (J := J)
    (Tc := sr2bpeTime (2 ^ eb)) ?_
    (fun pre μ' hJ => sr2bpe_frz hJ (by omega) (by omega) (by omega) (by omega)) hd
  · have hm := sr2bppDrv_meets H hP1 ⟨by simp [sr2bppL, hC], fun idx h => absurd h (by simp [sr2bppL]),
      fun c hc => by simp [sr2bppL, sr2lcpBk, Sr2lcpLL, hH c hc], fun _ _ _ _ _ => rfl⟩
    rwa [hin.ord_eq hfz] at hm
  · intro pre x μ' hp hJ
    obtain ⟨hx, i1, i2, i3, i4, hpE, hl⟩ := hin.item hp
    have hLp := hin.L_len (List.IsPrefix.trans (List.prefix_append pre [x]) hp)
    have hm1 : (pre.length + 1) * nB ≤ csr.eOff numR * nB := Nat.mul_le_mul_right _ hl
    rw [add_mul, one_mul] at hm1
    have hm := sr2bpe_meets (d := dp + 1 + 1) hP4 Hy hJ x.1 x.2.1 x.2.2.1 x.2.2.2 i1 i2 i3 (csr.eI _).isLt
      (hin.eD _) (hin.lEI _ hpE) (hin.lED _ hpE)
      (by rw [hfz _ (hin.lEI _ hpE)]; exact (csr.he_mem _ hpE).1)
      (by rw [hfz _ (hin.lED _ hpE)]; exact (csr.he_mem _ hpE).2) (by omega)
    refine hm.mono (by unfold sr2bpeTime; omega) fun _ μ'' h => ?_
    show J (pre ++ [x]) μ''
    simp only [J]
    rw [sr2bp_L_append]
    exact h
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
# Shared-rows 2.8532298: S1b-2a phases, the greedy pass (`ModSr2BandRound2PhaseP2`)

`sr2bp2_meets`: from the edge records of the edge pass (`Sr2bpeInv`), the generic class loop
`sr2lcpGBody 8` with the one-edge procedure `sr2bppPEBody` writes the greedy phases
`greedyPhase (sr2bpaEdges …)` of the phase edges at `XI`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section
variable {lim : Limits} {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  {csr : SrListCsr inst μ} {Q HIST eb nB nG ROWS GOFF FLAG XI REG SC : ℕ}
  {G : Sr2bd2Grp numR nB nG eb}

/-- The phase edges of the loop order are well formed. -/
theorem sr2bp_okL (G : Sr2bd2Grp numR nB nG eb) (csr : SrListCsr inst μ) (μ0 : ℕ → ℤ)
    (FLAG : ℕ) : Sr2bpgOK nB (sr2bppL (sr2bppOrd G csr.eOff (sr2bpPd μ0 FLAG))) :=
  sr2bpa_ok G _ fun _ hx => hx

/-- Facts about an edge of the loop order. -/
theorem Sr2bpIn.edge (hin : Sr2bpIn lim csr Q HIST eb nB nG ROWS GOFF FLAG XI REG SC G)
    {y : ℕ × ℕ × ℕ} (hy : y ∈ sr2bppL (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG))) :
    y.2.1 < nB ∧ G.rowN y.2.1 < numR ∧ y.2.2 < csr.eOff numR := by
  obtain ⟨x, hx, hyx⟩ := List.mem_flatMap.1 hy
  obtain ⟨e1, e2, e3, e4, e5⟩ := sr2bpp_mem_edgesOf hyx
  obtain ⟨i1, -, -, i4, -⟩ := sr2bpa_item G hx
  have hp := sr2bpa_item_pos G hin.mono hx
  have h1 : y.2.1 < nB := by omega
  exact ⟨h1, (hin.rows _ h1).2, by omega⟩

/-- The number of phase edges. -/
theorem Sr2bpIn.L_le (hin : Sr2bpIn lim csr Q HIST eb nB nG ROWS GOFF FLAG XI REG SC G) :
    (sr2bppL (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG))).length ≤ csr.eOff numR * nB := by
  have h1 := sr2bpa_L_len (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG)) nB fun y hy => by
    have := sr2bpa_item G hy; omega
  have h2 := sr2bpa_ord_len G (sr2bpPd μ FLAG) hin.mono
  exact h1.trans (Nat.mul_le_mul_right _ h2)

theorem sr2bp_max_val {n : ℕ} (a b : Fin n) : (max a b).val = max a.val b.val := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (Fin.le_iff_val_le_val.1 h)]
  · rw [max_eq_left h, max_eq_left (Fin.le_iff_val_le_val.1 h)]

set_option maxHeartbeats 2000000 in
/-- **The greedy pass.** -/
theorem sr2bp2_meets [NeZero Q]
    (hin : Sr2bpIn lim csr Q HIST eb nB nG ROWS GOFF FLAG XI REG SC G)
    {P : Program} {dp : ℕ} (hP7 : P[7]? = some (sr2lcpGBody 8))
    (hP8 : P[8]? = some sr2bppPEBody) {μ3 μ4 : ℕ → ℤ} (hfz : ∀ a < XI, μ3 a = μ a)
    (hI : Sr2bpeInv μ3 μ4 G.rowN (sr2bpFI csr) (sr2bpFD csr) HIST numI Q
        (SC + 3 + nB + Q + csr.eOff numR * nB) (SC + 3 + nB + Q) (SC + 3) SC nB
        (sr2bppL (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG))))
    (hd : dp + 1 < lim.depth) :
    Meets lim P 7 (dp + 1) [(nB : ℤ), (Q : ℤ), ((0 : ℕ) : ℤ), (XI : ℤ), ((SC + 3 : ℕ) : ℤ),
      ((SC + 3 + nB + Q : ℕ) : ℤ), ((SC + 3 + nB : ℕ) : ℤ),
      ((SC + 3 + nB + Q + csr.eOff numR * nB : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ)] μ4
      (40 * nB + 10 + (sr2bppL (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG))).length * (104 * Q + 191))
      (fun _ μ' => (∀ k (hk : k < nB), μ' (XI + k) =
          ((greedyPhase (sr2bpaEdges (Q := Q) μ G.rowN (sr2bpFI csr) (sr2bpFD csr) HIST numI
            (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG)) (sr2bp_okL G csr μ FLAG)) ⟨k, hk⟩).val : ℤ)) ∧
        ∀ a, (a < XI ∨ XI + nB ≤ a) → (a < SC + 3 + nB ∨ SC + 3 + nB + Q ≤ a) → μ' a = μ4 a) := by
  have hQ : 0 < Q := NeZero.pos Q
  have lXR := hin.lXR; have lRS := hin.lRS; have spE := hin.spE; have lH := hin.lH
  set ord := sr2bppOrd G csr.eOff (sr2bpPd μ FLAG) with hord
  have hL := sr2bp_okL G csr μ FLAG
  rw [← hord] at hL
  set L := sr2bppL ord with hLdef
  have hLlen : L.length ≤ csr.eOff numR * nB := hin.L_le
  set qlo := sr2bpaQlo G.rowN (sr2bpFI csr) HIST numI Q L with hqlo
  set qhi := sr2bpaQhi (sr2bpFD csr) L with hqhi
  have hy : ∀ e (he : e < L.length), qlo e = HIST + (G.rowN L[e].2.1 * numI +
      sr2bpFI csr L[e].2.2) * Q ∧ G.rowN L[e].2.1 < numR ∧ sr2bpFI csr L[e].2.2 < numI ∧
      qhi e = sr2bpFD csr L[e].2.2 ∧ qhi e < Q := by
    intro e he
    obtain ⟨-, h2, -⟩ := hin.edge (List.getElem_mem he)
    refine ⟨by simp only [hqlo, sr2bpaQlo, sr2bpa_getD _ he, sr2bpeQlo], h2, (csr.eI _).isLt,
      by simp only [hqhi, sr2bpaQhi, sr2bpa_getD _ he], ?_⟩
    simp only [hqhi, sr2bpaQhi, sr2bpa_getD _ he]; exact hin.eD _
  have hq1 : ∀ e < L.length, qlo e + Q ≤ XI := fun e he => by
    obtain ⟨h1, h2, h3, -⟩ := hy e he
    have := sr2bp_cell_le (Q := Q) h2 h3
    omega
  have hfz4 : ∀ a < XI, μ4 a = μ3 a := sr2bpe_frz hI (by omega) (by omega) (by omega) (by omega)
  have hcell : ∀ e < L.length, ∀ δ < Q, μ4 (qlo e + δ) = μ (qlo e + δ) := fun e he δ hδ => by
    have := hq1 e he
    rw [hfz4 _ (by omega), hfz _ (by omega)]
  have hedges : sr2bpgEdges (Q := Q) μ4 L hL qlo qhi =
      sr2bpaEdges (Q := Q) μ G.rowN (sr2bpFI csr) (sr2bpFD csr) HIST numI ord hL := by
    unfold sr2bpaEdges
    funext e
    simp only [sr2bpgEdges]
    congr 1
    funext d
    rw [hcell e e.isLt _ (Nat.mod_lt _ hQ)]
  -- buckets and records
  have hbk : Sr2lcpBuckets μ4 (SC + 3) (SC + 3 + nB + Q) (sr2bpgEdges (Q := Q) μ4 L hL qlo qhi)
      (sr2lcpBk (sr2bpeMx L) L.length) := by
    intro c hc
    refine ⟨hI.2.2.1 c hc, sr2lcpBk_nodup _ _ _, fun p => ?_⟩
    rw [sr2lcpBk_mem]
    constructor
    · rintro ⟨hp, hm⟩
      refine ⟨hp, Fin.ext ?_⟩
      rw [sr2bp_max_val]
      unfold sr2bpeMx at hm
      rw [sr2bpa_getD _ hp] at hm
      exact hm
    · rintro ⟨hp, hm⟩
      refine ⟨hp, ?_⟩
      have := congrArg Fin.val hm
      rw [sr2bp_max_val] at this
      unfold sr2bpeMx
      rw [sr2bpa_getD _ hp]
      exact this
  have hEA : Sr2lcpEA μ4 (SC + 3 + nB + Q + csr.eOff numR * nB)
      (sr2bpgEdges (Q := Q) μ4 L hL qlo qhi) qlo qhi (fun _ => 0) (fun _ => 0) := by
    intro p hp
    obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hI.2.1 p hp
    obtain ⟨-, -, -, h4, -⟩ := hy p hp
    refine ⟨e0, e1, ?_, ?_, by simpa using e4, by simpa using e5⟩
    · rw [e2]; simp only [hqlo, sr2bpaQlo, sr2bpa_getD _ hp]
    · rw [e3, h4]
  -- the one-edge procedure
  have hPE := sr2bpg_pe_spec (lim := lim) (P := P) (Q := Q) (iPE := 8) (nB := nB) hP8 μ4 L hL
    qlo qhi (PH := XI) (BUF := SC + 3 + nB) (w := 0) (RED := 0) (LV := 0)
    (fun e he => (hy e he).2.2.2.2) (fun e he => by have := hq1 e he; omega) hq1
    (fun e he δ hδ => by
      rw [hcell e he δ hδ]
      obtain ⟨h1, h2, h3, -⟩ := hy e he
      rw [h1]; exact hin.nn _ h2 _ h3 _ hδ)
    (by omega) hin.sw hin.w3
  -- the table sum
  have htab : (phaseTableSum (sr2bpgEdges (Q := Q) μ4 L hL qlo qhi) : ℤ) ≤ lim.word := by
    rw [hedges]
    have h1 := sr2bpa_tab_le (Q := Q) μ G.rowN (sr2bpFI csr) (sr2bpFD csr) HIST numI inst.capB
      ord hL (fun y _ => hin.eD _) (fun y hy' => by
        obtain ⟨-, h2, -⟩ := hin.edge hy'
        have hrs := hin.rs _ h2 _ (csr.eI y.2.2).isLt
        have hc := sr2bpa_cast_sum (Finset.range Q)
          (fun δ => μ (HIST + (G.rowN y.2.1 * numI + sr2bpFI csr y.2.2) * Q + δ))
          (fun δ hδ => hin.nn _ h2 _ (csr.eI y.2.2).isLt _ (Finset.mem_range.1 hδ))
        have : ((∑ δ ∈ Finset.range Q,
            (μ (HIST + (G.rowN y.2.1 * numI + sr2bpFI csr y.2.2) * Q + δ)).toNat : ℕ) : ℤ) ≤
            (inst.capB : ℤ) := by rw [hc]; exact hrs
        exact_mod_cast this)
    have h2 : L.length * inst.capB ≤ csr.eOff numR * nB * inst.capB :=
      Nat.mul_le_mul_right _ hLlen
    exact le_trans (by exact_mod_cast h1.trans h2) hin.wT
  have gE := sr2lcpG_ends (lim := lim) (P := P) (d := dp + 1) (μ := μ4)
    (sr2bpgEdges (Q := Q) μ4 L hL qlo qhi) 8 (w := 0) (PH := XI) (HEAD := SC + 3)
    (NXT := SC + 3 + nB + Q) (BUF := SC + 3 + nB) (EA := SC + 3 + nB + Q + csr.eOff numR * nB)
    (LV := 0) (RED := 0) qlo qhi (fun _ => 0) (fun _ => 0) (fun _ => sr2bppPETime Q)
    (sr2bpgFrz μ4 XI nB (SC + 3 + nB) Q) (sr2lcpBk (sr2bpeMx L) L.length) hbk hEA
    (fun _ _ _ => rfl) (fun μ' μ'' h1 h2 => sr2bpg_frzG μ4 XI nB (SC + 3 + nB) Q μ' μ'' h1 h2)
    (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inr (by omega))
    (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (by omega) (by omega)
    (by omega) (by omega) (by omega) hin.sw hin.w6 hPE htab hd
  have hT := sr2lcpGTime_le (sr2bpeMx L) L.length nB Q (fun _ => sr2bppPETime Q)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, sr2bppPETime] at hT
  refine Meets.of_body (Q := fun _ μ' => (∀ k (hk : k < nB), μ' (XI + k) =
          ((greedyPhase (sr2bpaEdges (Q := Q) μ G.rowN (sr2bpFI csr) (sr2bpFD csr) HIST numI
            ord hL) ⟨k, hk⟩).val : ℤ)) ∧
        ∀ a, (a < XI ∨ XI + nB ≤ a) → (a < SC + 3 + nB ∨ SC + 3 + nB + Q ≤ a) → μ' a = μ4 a)
    hP7 (gE.mono (hT.trans (le_of_eq (by ring))) fun σ h => ⟨fun k hk => ?_, h.2⟩)
  rw [← hedges]; exact h.1 k hk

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
# Shared-rows 2.8532298: S1b-2a phases, the mass pass (`ModSr2BandRound2PhaseP3`)

`sr2bp3_meets`: driver 2 with the mass callee writes `THETA := Θ`, the largest table mass of the
pending reads (`sr2bpmMax` over the loop order), from `THETA = 0`. `Sr2bpIn.theta`: bounds on `Θ`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section
variable {lim : Limits} {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  {csr : SrListCsr inst μ} {Q HIST eb nB nG ROWS GOFF FLAG XI REG SC : ℕ}
  {G : Sr2bd2Grp numR nB nG eb}

/-- The mass callee's hypotheses (with `THETA = SC + 1`). -/
theorem Sr2bpIn.massHyp (hin : Sr2bpIn lim csr Q HIST eb nB nG ROWS GOFF FLAG XI REG SC G) :
    Sr2bpmHyp lim μ G.rowN HIST numI Q ROWS nB numR inst.capB XI (SC + 1) where
  rows := hin.rows
  lR := hin.lR
  lH := hin.lH
  lT := by have := hin.lXR; have := hin.lRS; omega
  sp := by have := hin.spE; omega
  sw := hin.sw
  nn := hin.nn
  rs := hin.rs
  cw := hin.wB
  Qpos := hin.Qpos

/-- The mass of an item: nonnegative, at most `(ghi − glo) · capB`. -/
theorem Sr2bpIn.mass_le (hin : Sr2bpIn lim csr Q HIST eb nB nG ROWS GOFF FLAG XI REG SC G)
    {x : Sr2bppIt} (hx : x ∈ sr2bppOrd G csr.eOff (sr2bpPd μ FLAG)) :
    0 ≤ sr2bpmMass μ G.rowN (sr2bpFI csr) HIST numI Q x ∧
      sr2bpmMass μ G.rowN (sr2bpFI csr) HIST numI Q x ≤ ((2 ^ eb * inst.capB : ℕ) : ℤ) ∧
      sr2bpmMass μ G.rowN (sr2bpFI csr) HIST numI Q x ≤ ((nB * inst.capB : ℕ) : ℤ) := by
  obtain ⟨i1, i2, i3, i4, i5, -⟩ := sr2bpa_item G hx
  have h := sr2bpm_massT_le hin.massHyp (fI := sr2bpFI csr) x (csr.eI _).isLt
    (t := x.2.2.2 - x.2.2.1) (by omega)
  have h1 : (x.2.2.2 - x.2.2.1) * inst.capB ≤ 2 ^ eb * inst.capB := Nat.mul_le_mul_right _ i5
  have h2 : (x.2.2.2 - x.2.2.1) * inst.capB ≤ nB * inst.capB :=
    Nat.mul_le_mul_right _ (by omega)
  refine ⟨h.1, le_trans h.2 (by exact_mod_cast h1), le_trans h.2 (by exact_mod_cast h2)⟩

/-- Bounds on `Θ`. -/
theorem Sr2bpIn.theta (hin : Sr2bpIn lim csr Q HIST eb nB nG ROWS GOFF FLAG XI REG SC G) :
    0 ≤ sr2bpmMax μ G.rowN (sr2bpFI csr) HIST numI Q (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG)) ∧
      sr2bpmMax μ G.rowN (sr2bpFI csr) HIST numI Q (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG)) ≤
        ((2 ^ eb * inst.capB : ℕ) : ℤ) ∧
      sr2bpmMax μ G.rowN (sr2bpFI csr) HIST numI Q (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG)) ≤
        ((nB * inst.capB : ℕ) : ℤ) :=
  ⟨sr2bpm_max_nonneg _ _ _ _ _ _ _,
    sr2bpm_max_le _ _ _ _ _ _ _ _ (by positivity) fun x hx => (hin.mass_le hx).2.1,
    sr2bpm_max_le _ _ _ _ _ _ _ _ (by positivity) fun x hx => (hin.mass_le hx).2.2⟩

set_option maxHeartbeats 1000000 in
/-- **The mass pass.** -/
theorem sr2bp3_meets (hin : Sr2bpIn lim csr Q HIST eb nB nG ROWS GOFF FLAG XI REG SC G)
    {P : Program} {dp : ℕ} (hP2 : P[2]? = some (sr2bppDrvBody 5))
    (hP5 : P[5]? = some sr2bpmBody) {μ5 : ℕ → ℤ} (hfz : ∀ a < XI, μ5 a = μ a)
    (hT : μ5 (SC + 1) = 0) (hd : dp + 1 < lim.depth) :
    Meets lim P 2 (dp + 1) [(nG : ℤ), (ROWS : ℤ), (GOFF : ℤ), (csr.E_OFF : ℤ), (FLAG : ℤ),
      (HIST : ℤ), (numI : ℤ), (Q : ℤ), (ROWS : ℤ), (csr.E_I : ℤ), (csr.E_D : ℤ),
      ((SC + 1 : ℕ) : ℤ), 0, 0, 0] μ5
      (sr2bppDrvTime G csr.eOff (sr2bpmTime (2 ^ eb) Q))
      (fun _ μ' => μ' (SC + 1) = sr2bpmMax μ G.rowN (sr2bpFI csr) HIST numI Q
          (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG)) ∧ ∀ a, a ≠ SC + 1 → μ' a = μ5 a) := by
  have lXR := hin.lXR; have lRS := hin.lRS
  let J : List Sr2bppIt → (ℕ → ℤ) → Prop := fun pre μ' =>
    μ' (SC + 1) = sr2bpmMax μ G.rowN (sr2bpFI csr) HIST numI Q pre ∧
      ∀ a, a ≠ SC + 1 → μ' a = μ5 a
  have H := hin.drvHyp (P := P) (d := dp + 1) (iF := 5) hfz (a5 := (HIST : ℤ)) (a6 := (numI : ℤ)) (a7 := (Q : ℤ)) (a8 := (ROWS : ℤ))
    (a9 := (csr.E_I : ℤ)) (a10 := (csr.E_D : ℤ)) (a11 := ((SC + 1 : ℕ) : ℤ)) (a12 := 0) (a13 := 0)
    (a14 := 0)
    (J := J)
    (Tc := sr2bpmTime (2 ^ eb) Q) ?_
    (fun pre μ' hJ a ha => hJ.2 a (by omega)) hd
  · have hm := sr2bppDrv_meets H hP2 ⟨by simp [sr2bpmMax, hT], fun _ _ => rfl⟩
    rwa [hin.ord_eq hfz] at hm
  · intro pre x μ' hp hJ
    obtain ⟨hx, i1, i2, i3, i4, hpE, hl⟩ := hin.item hp
    have hfz' : ∀ a < XI, μ' a = μ a := fun a ha => by rw [hJ.2 a (by omega)]; exact hfz a ha
    have hm := sr2bpm_meets (d := dp + 1 + 1) hP5 hin.massHyp hfz' x.1 x.2.1 x.2.2.1 x.2.2.2 csr.E_I csr.E_D i2 i3
      (fI := sr2bpFI csr) (csr.eI _).isLt (hin.lEI _ hpE) (csr.he_mem _ hpE).1
    have ht : (x.2.2.2 - x.2.2.1) * (15 * Q + 50) ≤ 2 ^ eb * (15 * Q + 50) :=
      Nat.mul_le_mul_right _ i4
    refine hm.mono (by unfold sr2bpmTime; omega) fun _ μ'' h => ⟨?_, fun a ha => ?_⟩
    · rw [h.1, hJ.1, sr2bpm_max_append]
    · rw [h.2 a ha, hJ.2 a ha]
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
# Shared-rows 2.8532298: S1b-2a phases, the registration pass (`ModSr2BandRound2PhaseP4`)

`sr2bp4_meets`: driver 3 with the registration callee, from `REG = 0`, `XC = 0`,
`THETA = Θ` and the phases at `XI`, registers exactly the items with `Q · interference ≤ 2Θ`
(`sr2bpRegL`) and writes `XC := ` their largest interference (`sr2bpRegMax`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The registered items of `l`. -/
def sr2bpRegL (μ : ℕ → ℤ) (rowN fI fD ξn : ℕ → ℕ) (HIST numI Q : ℕ) (Θ : ℤ)
    (l : List Sr2bppIt) : List Sr2bppIt :=
  l.filter fun x => decide ((Q : ℤ) * sr2bprInt μ rowN fI fD ξn HIST numI Q x ≤ 2 * Θ)

/-- The largest interference of the registered items of `l`. -/
def sr2bpRegMax (μ : ℕ → ℤ) (rowN fI fD ξn : ℕ → ℕ) (HIST numI Q : ℕ) (Θ : ℤ)
    (l : List Sr2bppIt) : ℤ :=
  ((sr2bpRegL μ rowN fI fD ξn HIST numI Q Θ l).map
    (sr2bprInt μ rowN fI fD ξn HIST numI Q)).foldl max 0

section
variable {lim : Limits} {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  {csr : SrListCsr inst μ} {Q HIST eb nB nG ROWS GOFF FLAG XI REG SC : ℕ}
  {G : Sr2bd2Grp numR nB nG eb}

/-- The registration callee's hypotheses. -/
theorem Sr2bpIn.regHyp (hin : Sr2bpIn lim csr Q HIST eb nB nG ROWS GOFF FLAG XI REG SC G) :
    Sr2bprHyp lim μ G.rowN HIST numI Q ROWS nB numR inst.capB XI XI REG (csr.eOff numR)
      (SC + 1) (SC + 2) where
  rows := hin.rows
  lR := hin.lR
  lH := hin.lH
  lX := le_rfl
  lXR := hin.lXR
  lRT := by have := hin.lRS; omega
  lTC := by omega
  sp := by have := hin.spE; omega
  sw := hin.sw
  nn := hin.nn
  rs := hin.rs
  cw := hin.wR
  qw := hin.w3
  Qpos := hin.Qpos

set_option maxHeartbeats 2000000 in
/-- **The registration pass.** -/
theorem sr2bp4_meets (hin : Sr2bpIn lim csr Q HIST eb nB nG ROWS GOFF FLAG XI REG SC G)
    {P : Program} {dp : ℕ} (hP3 : P[3]? = some (sr2bppDrvBody 6))
    (hP6 : P[6]? = some sr2bprBody) {μ6 : ℕ → ℤ} (hfz : ∀ a < XI, μ6 a = μ a) {ξn : ℕ → ℕ}
    (hξ : ∀ k < nB, μ6 (XI + k) = (ξn k : ℤ) ∧ ξn k < Q)
    (hR0 : ∀ p < csr.eOff numR, μ6 (REG + p) = 0) (hX0 : μ6 (SC + 2) = 0)
    (hΘ : μ6 (SC + 1) = sr2bpmMax μ G.rowN (sr2bpFI csr) HIST numI Q
      (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG)))
    (hd : dp + 1 < lim.depth) :
    Meets lim P 3 (dp + 1) [(nG : ℤ), (ROWS : ℤ), (GOFF : ℤ), (csr.E_OFF : ℤ), (FLAG : ℤ),
      (HIST : ℤ), (numI : ℤ), (Q : ℤ), (ROWS : ℤ), (csr.E_I : ℤ), (csr.E_D : ℤ), (XI : ℤ),
      (REG : ℤ), ((SC + 1 : ℕ) : ℤ), ((SC + 2 : ℕ) : ℤ)] μ6
      (sr2bppDrvTime G csr.eOff (sr2bprTime (2 ^ eb)))
      (fun _ μ' => (∀ p < csr.eOff numR, μ' (REG + p) =
          if p ∈ (sr2bpRegL μ G.rowN (sr2bpFI csr) (sr2bpFD csr) ξn HIST numI Q
            (sr2bpmMax μ G.rowN (sr2bpFI csr) HIST numI Q (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG)))
            (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG))).map (fun x => x.2.1) then 1 else 0) ∧
        μ' (SC + 2) = sr2bpRegMax μ G.rowN (sr2bpFI csr) (sr2bpFD csr) ξn HIST numI Q
            (sr2bpmMax μ G.rowN (sr2bpFI csr) HIST numI Q (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG)))
            (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG)) ∧
        ∀ a, (a < REG ∨ REG + csr.eOff numR ≤ a) → a ≠ SC + 2 → μ' a = μ6 a) := by
  have lXR := hin.lXR; have lRS := hin.lRS
  set Θ := sr2bpmMax μ G.rowN (sr2bpFI csr) HIST numI Q (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG))
    with hΘdef
  obtain ⟨hΘ0, -, hΘ1⟩ := hin.theta
  rw [← hΘdef] at hΘ0 hΘ1
  set E0 := csr.eOff numR with hE0
  let RL := sr2bpRegL μ G.rowN (sr2bpFI csr) (sr2bpFD csr) ξn HIST numI Q Θ
  let RM := sr2bpRegMax μ G.rowN (sr2bpFI csr) (sr2bpFD csr) ξn HIST numI Q Θ
  let J : List Sr2bppIt → (ℕ → ℤ) → Prop := fun pre μ' =>
    (∀ p < E0, μ' (REG + p) = if p ∈ (RL pre).map (fun x => x.2.1) then 1 else 0) ∧
      μ' (SC + 2) = RM pre ∧ ∀ a, (a < REG ∨ REG + E0 ≤ a) → a ≠ SC + 2 → μ' a = μ6 a
  have H := hin.drvHyp (P := P) (d := dp + 1) (iF := 6) hfz (a5 := (HIST : ℤ)) (a6 := (numI : ℤ)) (a7 := (Q : ℤ)) (a8 := (ROWS : ℤ))
    (a9 := (csr.E_I : ℤ)) (a10 := (csr.E_D : ℤ)) (a11 := (XI : ℤ)) (a12 := (REG : ℤ))
    (a13 := ((SC + 1 : ℕ) : ℤ)) (a14 := ((SC + 2 : ℕ) : ℤ))
    (J := J)
    (Tc := sr2bprTime (2 ^ eb)) ?_
    (fun pre μ' hJ a ha => hJ.2.2 a (Or.inl (by omega)) (by omega)) hd
  · have hm := sr2bppDrv_meets H hP3 ⟨fun p hp => by simp [RL, sr2bpRegL, hR0 p hp],
      by simp [RM, sr2bpRegMax, sr2bpRegL, hX0], fun _ _ _ => rfl⟩
    rwa [hin.ord_eq hfz] at hm
  · intro pre x μ' hp hJ
    obtain ⟨hx, i1, i2, i3, i4, hpE, hl⟩ := hin.item hp
    obtain ⟨hJR, hJX, hJo⟩ := hJ
    have hfz' : ∀ a < XI, μ' a = μ a := fun a ha => by
      rw [hJo a (Or.inl (by omega)) (by omega)]; exact hfz a ha
    have hξ' : ∀ k' < nB, μ' (XI + k') = (ξn k' : ℤ) ∧ ξn k' < Q := fun k' hk => by
      rw [hJo _ (Or.inl (by omega)) (by omega)]; exact hξ k' hk
    have hT' : μ' (SC + 1) = Θ := by rw [hJo _ (Or.inr (by omega)) (by omega)]; exact hΘ
    have hm := sr2bpr_meets (d := dp + 1 + 1) hP6 hin.regHyp hfz' hξ' x.1 x.2.1 x.2.2.1 x.2.2.2 csr.E_I csr.E_D
      (fI := sr2bpFI csr) (fD := sr2bpFD csr) i1 i2 i3 (csr.eI _).isLt (hin.eD _)
      (hin.lEI _ hpE) (hin.lED _ hpE) (csr.he_mem _ hpE).1 (csr.he_mem _ hpE).2 hpE
      (by rw [hT']; exact hΘ0) (by rw [hT']; exact hΘ1)
    rw [hT'] at hm
    refine hm.mono (by unfold sr2bprTime; omega) fun _ μ'' h => ?_
    obtain ⟨hyes, hno, hfr⟩ := h
    have hRLs : RL (pre ++ [x]) = RL pre ++
        (if (Q : ℤ) * sr2bprInt μ G.rowN (sr2bpFI csr) (sr2bpFD csr) ξn HIST numI Q x ≤ 2 * Θ
          then [x] else []) := by
      simp only [RL, sr2bpRegL, List.filter_append]
      split_ifs with hc <;> simp [hc]
    have hRMs : RM (pre ++ [x]) = if (Q : ℤ) * sr2bprInt μ G.rowN (sr2bpFI csr) (sr2bpFD csr)
        ξn HIST numI Q x ≤ 2 * Θ then
        max (RM pre) (sr2bprInt μ G.rowN (sr2bpFI csr) (sr2bpFD csr) ξn HIST numI Q x)
        else RM pre := by
      show List.foldl max 0 (List.map (sr2bprInt μ G.rowN (sr2bpFI csr) (sr2bpFD csr) ξn HIST
        numI Q) (RL (pre ++ [x]))) = _
      rw [hRLs]
      split_ifs with hc
      · rw [List.map_append, List.foldl_append]; rfl
      · rw [List.append_nil]; rfl
    by_cases hc : (Q : ℤ) * sr2bprInt μ G.rowN (sr2bpFI csr) (sr2bpFD csr) ξn HIST numI Q x ≤
      2 * Θ
    · obtain ⟨h1, h2⟩ := hyes hc
      rw [if_pos hc] at hRLs hRMs
      refine ⟨fun p hp' => ?_, by rw [hRMs, h2, hJX], fun a ha1 ha2 => ?_⟩
      · rw [hRLs, List.map_append]
        by_cases hpx : p = x.2.1
        · subst hpx; rw [h1]; simp
        · rw [hfr _ (by omega) (by omega), hJR p hp']
          exact if_congr (by rw [List.mem_append, List.map_singleton, List.mem_singleton,
            or_iff_left hpx]) rfl rfl
      · rw [hfr _ (by omega) ha2]; exact hJo a ha1 ha2
    · obtain ⟨h1, h2⟩ := hno hc
      rw [if_neg hc] at hRLs hRMs
      refine ⟨fun p hp' => ?_, by rw [hRMs, h2, hJX], fun a ha1 ha2 => ?_⟩
      · rw [hRLs, List.append_nil]
        by_cases hpx : p = x.2.1
        · subst hpx; rw [h1]; exact hJR _ hp'
        · rw [hfr _ (by omega) (by omega)]; exact hJR p hp'
      · rw [hfr _ (by omega) ha2]; exact hJo a ha1 ha2
end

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
# Shared-rows 2.8532298: S1b-2a phases, the main body (`ModSr2BandRound2PhaseBody`)

`sr2bpBody_meets`: the main procedure `sr2bpMainBody` (index 0 of `sr2bpProg`) on the inputs
`Sr2bpIn` returns the largest interference of the registered items and leaves the greedy phases
at `XI`, the registration flags at `REG`, every cell below `XI` unchanged (`Sr2bpOut`), within
`2000 · (1 + nB + nG + eOff numR + Q + bReads · 2^eb · Q)` steps.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- What the main procedure computes. -/
def Sr2bpOut {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (Q HIST eb nB nG FLAG XI REG : ℕ) (G : Sr2bd2Grp numR nB nG eb)
    [NeZero Q] (res : ℤ) (μ' : ℕ → ℤ) : Prop :=
  res = sr2bpRegMax μ G.rowN (sr2bpFI csr) (sr2bpFD csr)
      (sr2bpaXn (greedyPhase (sr2bpaEdges (Q := Q) μ G.rowN (sr2bpFI csr) (sr2bpFD csr) HIST
        numI (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG)) (sr2bp_okL G csr μ FLAG))))
      HIST numI Q
      (sr2bpmMax μ G.rowN (sr2bpFI csr) HIST numI Q (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG)))
      (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG)) ∧
  (∀ k (hk : k < nB), μ' (XI + k) =
    ((greedyPhase (sr2bpaEdges (Q := Q) μ G.rowN (sr2bpFI csr) (sr2bpFD csr) HIST numI
      (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG)) (sr2bp_okL G csr μ FLAG)) ⟨k, hk⟩).val : ℤ)) ∧
  (∀ p < csr.eOff numR, μ' (REG + p) =
    if p ∈ (sr2bpRegL μ G.rowN (sr2bpFI csr) (sr2bpFD csr)
      (sr2bpaXn (greedyPhase (sr2bpaEdges (Q := Q) μ G.rowN (sr2bpFI csr) (sr2bpFD csr) HIST
        numI (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG)) (sr2bp_okL G csr μ FLAG))))
      HIST numI Q
      (sr2bpmMax μ G.rowN (sr2bpFI csr) HIST numI Q (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG)))
      (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG))).map (fun x => x.2.1) then 1 else 0) ∧
  ∀ a < XI, μ' a = μ a

section
variable {lim : Limits} {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  {csr : SrListCsr inst μ} {Q HIST eb nB nG ROWS GOFF FLAG XI REG SC : ℕ}
  {G : Sr2bd2Grp numR nB nG eb}

/-- The time bounds of the four passes. -/
theorem Sr2bpIn.times (hin : Sr2bpIn lim csr Q HIST eb nB nG ROWS GOFF FLAG XI REG SC G) :
    sr2bppDrvTime G csr.eOff (sr2bpeTime (2 ^ eb)) ≤
        400 * (1 + nB + nG + csr.eOff numR + Q + G.bReads csr * 2 ^ eb * Q) ∧
      40 * nB + 10 + (sr2bppL (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG))).length *
        (104 * Q + 191) ≤ 400 * (1 + nB + nG + csr.eOff numR + Q + G.bReads csr * 2 ^ eb * Q) ∧
      sr2bppDrvTime G csr.eOff (sr2bpmTime (2 ^ eb) Q) ≤
        300 * (1 + nB + nG + csr.eOff numR + Q + G.bReads csr * 2 ^ eb * Q) ∧
      sr2bppDrvTime G csr.eOff (sr2bprTime (2 ^ eb)) ≤
        300 * (1 + nB + nG + csr.eOff numR + Q + G.bReads csr * 2 ^ eb * Q) := by
  have hQ := hin.Qpos
  have hBP : G.bReads csr ≤ G.bReads csr * 2 ^ eb := Nat.le_mul_of_pos_right _ (by positivity)
  have hBPQ : G.bReads csr * 2 ^ eb ≤ G.bReads csr * 2 ^ eb * Q := Nat.le_mul_of_pos_right _ hQ
  have t1 := sr2bpa_drvTime_le G csr (sr2bpeTime (2 ^ eb))
  have e1 : G.bReads csr * (sr2bpeTime (2 ^ eb) + 40) =
      164 * (G.bReads csr * 2 ^ eb) + 70 * G.bReads csr := by unfold sr2bpeTime; ring
  have t3 := sr2bpa_drvTime_le G csr (sr2bpmTime (2 ^ eb) Q)
  have e3 : G.bReads csr * (sr2bpmTime (2 ^ eb) Q + 40) =
      15 * (G.bReads csr * 2 ^ eb * Q) + 50 * (G.bReads csr * 2 ^ eb) + 80 * G.bReads csr := by
    unfold sr2bpmTime; ring
  have t4 := sr2bpa_drvTime_le G csr (sr2bprTime (2 ^ eb))
  have e4 : G.bReads csr * (sr2bprTime (2 ^ eb) + 40) =
      60 * (G.bReads csr * 2 ^ eb) + 100 * G.bReads csr := by unfold sr2bprTime; ring
  have hL1 : (sr2bppL (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG))).length ≤
      G.bReads csr * 2 ^ eb :=
    (sr2bpa_L_len _ (2 ^ eb) fun x hx => (sr2bpa_item G hx).2.2.2.2.1).trans
      (Nat.mul_le_mul_right _ (sr2bpp_ord_length_le G csr _))
  have hLQ := Nat.mul_le_mul_right Q hL1
  have e2 : (sr2bppL (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG))).length * (104 * Q + 191) =
      104 * ((sr2bppL (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG))).length * Q) +
        191 * (sr2bppL (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG))).length := by ring
  refine ⟨by omega, by omega, by omega, by omega⟩

end

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 40000 in
/-- **The main body.** -/
theorem sr2bpBody_meets (R : Program) (lim : Limits) (dp : ℕ) {numR numI numJ w : ℕ}
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    {Q HIST eb nB nG ROWS GOFF FLAG XI REG SC : ℕ} (G : Sr2bd2Grp numR nB nG eb) [NeZero Q]
    (hin : Sr2bpIn lim csr Q HIST eb nB nG ROWS GOFF FLAG XI REG SC G)
    (hd : dp + 2 ≤ lim.depth) :
    Meets lim (sr2bpProg ++ R) 0 dp
      [(numR : ℤ), (numI : ℤ), (Q : ℤ), (csr.E_OFF : ℤ), (csr.E_I : ℤ), (csr.E_D : ℤ),
        (HIST : ℤ), (nB : ℤ), (nG : ℤ), (ROWS : ℤ), (GOFF : ℤ), (FLAG : ℤ), (XI : ℤ), (REG : ℤ),
        (SC : ℤ)] μ
      (2000 * (1 + nB + nG + csr.eOff numR + Q + G.bReads csr * 2 ^ eb * Q))
      (fun res μ' => Sr2bpOut csr Q HIST eb nB nG FLAG XI REG G res μ') := by
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9⟩ := sr2bpProg_get R
  obtain ⟨hT1, hT2, hT3, hT4⟩ := hin.times
  refine Meets.of_body hp0 ?_
  unfold sr2bpMainBody
  have hQ : 0 < Q := hin.Qpos
  have lXR := hin.lXR; have lRS := hin.lRS; have spE := hin.spE; have sw := hin.sw
  have lE := hin.lE; have w6 := hin.w6; have lR := hin.lR; have lG := hin.lG
  have hEn0 : (0 : ℤ) ≤ (csr.eOff numR : ℤ) * (nB : ℤ) := by positivity
  have hEnS : (SC : ℤ) + 3 + nB + Q + (csr.eOff numR : ℤ) * (nB : ℤ) ≤ lim.word := by
    have h0 : SC + 3 + nB + Q + csr.eOff numR * nB ≤ lim.space := by omega
    have h1 : ((SC + 3 + nB + Q + csr.eOff numR * nB : ℕ) : ℤ) ≤ (lim.space : ℤ) := by
      exact_mod_cast h0
    push_cast at h1; omega
  have hEnw : (csr.eOff numR : ℤ) * (nB : ℤ) ≤ lim.word := by omega
  have mE : μ ((csr.E_OFF : ℤ) + (numR : ℤ)).toNat = ((csr.eOff numR : ℕ) : ℤ) := by
    rw [show ((csr.E_OFF : ℤ) + (numR : ℤ)).toNat = csr.E_OFF + numR by omega]
    exact csr.heOff_mem numR le_rfl
  have hEN : (((csr.eOff numR * nB : ℕ) : ℤ)) = (csr.eOff numR : ℤ) * (nB : ℤ) := by push_cast; ring
  -- the layout
  have mE' : μ (csr.E_OFF + numR) = ((csr.eOff numR : ℕ) : ℤ) := csr.heOff_mem numR le_rfl
  light_set ((csr.eOff numR : ℕ) : ℤ) using mE, mE'
  light_set ((SC : ℕ) : ℤ)
  light_set ((SC + 1 : ℕ) : ℤ)
  light_set ((SC + 2 : ℕ) : ℤ)
  light_set ((SC + 3 : ℕ) : ℤ)
  light_set ((SC + 3 + nB : ℕ) : ℤ)
  light_set ((SC + 3 + nB + Q : ℕ) : ℤ)
  light_set ((SC + 3 + nB + Q + csr.eOff numR * nB : ℕ) : ℤ) using hEN
  light_set (0 : ℤ)
  light_store SC 0
  light_store (SC + 1) 0
  light_store (SC + 2) 0
  have h1a : ∀ a, a ≠ SC → a ≠ SC + 1 → a ≠ SC + 2 → Function.update (Function.update
      (Function.update μ SC 0) (SC + 1) 0) (SC + 2) 0 a = μ a := by
    intro a h1 h2 h3; simp [h1, h2, h3]
  have h1C : Function.update (Function.update (Function.update μ SC 0) (SC + 1) 0) (SC + 2) 0
      SC = 0 := by simp
  have h1T : Function.update (Function.update (Function.update μ SC 0) (SC + 1) 0) (SC + 2) 0
      (SC + 1) = 0 := by simp
  have h1X : Function.update (Function.update (Function.update μ SC 0) (SC + 1) 0) (SC + 2) 0
      (SC + 2) = 0 := by simp
  generalize Function.update (Function.update (Function.update μ SC 0) (SC + 1) 0) (SC + 2) 0 =
    μ1 at h1a h1C h1T h1X ⊢
  -- REG := 0, HEAD := −1
  have hF1 := sr2lcpFill_meets (lim := lim) (P := sr2bpProg ++ R) (d := dp + 1) (μ := μ1) hp9
    (A := REG) (n := csr.eOff numR) (c := 0) (by omega) sw (by rw [abs_le]; constructor <;> omega)
  light_call hF1 with r2 μ2 ⟨h2z, h2f⟩
  have hF2 := sr2lcpFill_meets (lim := lim) (P := sr2bpProg ++ R) (d := dp + 1) (μ := μ2) hp9
    (A := SC + 3) (n := nB) (c := -1) (by omega) sw (by rw [abs_le]; constructor <;> omega)
  light_call hF2 with r3 μ3 ⟨h3z, h3f⟩
  have hfz3 : ∀ a < XI, μ3 a = μ a := fun a ha => by
    rw [h3f a (Or.inl (by omega)), h2f a (Or.inl (by omega)), h1a a (by omega) (by omega)
      (by omega)]
  have hC3 : μ3 SC = 0 := by
    rw [h3f _ (Or.inl (by omega)), h2f _ (Or.inr (by omega)), h1C]
  -- the edge pass
  have hm1 := (sr2bp1_meets (dp := dp) hin hp1 hp4 hfz3 hC3 h3z (by omega)).mono hT1 fun _ _ h => h
  light_call hm1 using hEN with r4 μ4 hI
  have hfz4 : ∀ a < XI, μ4 a = μ3 a := sr2bpe_frz hI (by omega) (by omega) (by omega) (by omega)
  -- the greedy
  have hm2 := (sr2bp2_meets (dp := dp) hin hp7 hp8 hfz3 hI (by omega)).mono hT2 fun _ _ h => h
  light_call hm2 using hEN with r5 μ5 ⟨h5ξ, h5f⟩
  have hfz5 : ∀ a < XI, μ5 a = μ a := fun a ha => by
    rw [h5f a (Or.inl ha) (Or.inl (by omega)), hfz4 a ha, hfz3 a ha]
  have hS5 : ∀ a, XI + nB ≤ a → a < SC + 3 → a ≠ SC →
      μ5 a = μ1 a ∨ (REG ≤ a ∧ a < REG + csr.eOff numR) :=
    fun a h1 h2 h3 => by
      rw [h5f a (Or.inr h1) (Or.inl (by omega))]
      by_cases hr : REG ≤ a ∧ a < REG + csr.eOff numR
      · exact Or.inr hr
      · left
        rw [hI.2.2.2 a (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
          h3f a (Or.inl h2), h2f a (by omega)]
  have hT5 : μ5 (SC + 1) = 0 := by
    rcases hS5 (SC + 1) (by omega) (by omega) (by omega) with h | h
    · rw [h, h1T]
    · omega
  -- the mass pass
  have hm3 := (sr2bp3_meets (dp := dp) hin hp2 hp5 hfz5 hT5 (by omega)).mono hT3 fun _ _ h => h
  light_call hm3 with r6 μ6 ⟨h6T, h6f⟩
  -- the registration pass
  have hfz6 : ∀ a < XI, μ6 a = μ a := fun a ha => by rw [h6f a (by omega), hfz5 a ha]
  have hξ6 : ∀ k < nB, μ6 (XI + k) = (sr2bpaXn (greedyPhase (sr2bpaEdges (Q := Q) μ G.rowN
      (sr2bpFI csr) (sr2bpFD csr) HIST numI (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG))
      (sr2bp_okL G csr μ FLAG))) k : ℤ) ∧ sr2bpaXn (greedyPhase (sr2bpaEdges (Q := Q) μ G.rowN
      (sr2bpFI csr) (sr2bpFD csr) HIST numI (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG))
      (sr2bp_okL G csr μ FLAG))) k < Q := fun k hk => by
    rw [h6f _ (by omega), h5ξ k hk]
    simp only [sr2bpaXn, dif_pos hk]
    exact ⟨by trivial, Fin.isLt _⟩
  have hR6 : ∀ p < csr.eOff numR, μ6 (REG + p) = 0 := fun p hp => by
    rw [h6f _ (by omega), h5f _ (Or.inr (by omega)) (Or.inl (by omega)),
      hI.2.2.2 _ (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)),
      h3f _ (Or.inl (by omega))]
    exact h2z p hp
  have hX6 : μ6 (SC + 2) = 0 := by
    rcases hS5 (SC + 2) (by omega) (by omega) (by omega) with h | h
    · rw [h6f _ (by omega), h, h1X]
    · omega
  have hm4 := (sr2bp4_meets (dp := dp) hin hp3 hp6 hfz6 hξ6 hR6 hX6 h6T (by omega)).mono hT4
    fun _ _ h => h
  light_call hm4 with r7 μ7 ⟨h7R, h7X, h7f⟩
  have h7X' : μ7 (((SC : ℤ) + 2).toNat) = sr2bpRegMax μ G.rowN (sr2bpFI csr) (sr2bpFD csr)
      (sr2bpaXn (greedyPhase (sr2bpaEdges (Q := Q) μ G.rowN (sr2bpFI csr) (sr2bpFD csr) HIST
        numI (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG)) (sr2bp_okL G csr μ FLAG))))
      HIST numI Q
      (sr2bpmMax μ G.rowN (sr2bpFI csr) HIST numI Q (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG)))
      (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG)) := by
    rw [show ((SC : ℤ) + 2).toNat = SC + 2 by omega]; exact h7X
  -- the result
  light_head
  refine Ends.setToThen (sr2bpRegMax μ G.rowN (sr2bpFI csr) (sr2bpFD csr)
      (sr2bpaXn (greedyPhase (sr2bpaEdges (Q := Q) μ G.rowN (sr2bpFI csr) (sr2bpFD csr) HIST
        numI (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG)) (sr2bp_okL G csr μ FLAG))))
      HIST numI Q
      (sr2bpmMax μ G.rowN (sr2bpFI csr) HIST numI Q (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG)))
      (sr2bppOrd G csr.eOff (sr2bpPd μ FLAG))) ?_ ?_ ?_
  · light_skip
    dsimp only [Sr2bpOut]
    refine ⟨by simp [frame], fun k hk => ?_, h7R, fun a ha => ?_⟩
    · rw [h7f _ (Or.inl (by omega)) (by omega), h6f _ (by omega), h5ξ k hk]
    · rw [h7f a (Or.inl (by omega)) (by omega), hfz6 a ha]
  · light_side [h7X, h7X']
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
# Shared-rows 2.8532298: S1b-2a phases, the contract's conclusion (`ModSr2BandRound2PhaseFin`)

`sr2bp_fin`: from what the main procedure computes (`Sr2bpOut`, with `Q = 2^w`) the conclusion of
`Sr2bd2PhaseSpec`: `ξ k` = the greedy phases, `reg` = the positions of the registered items,
`X` = their largest interference; at least half of the pending reads are registered by
`sr2bd_greedy_half` (table masses `≤ Θ` and interference as the callees' sums by
`sr2bpa_tabMass_eq`/`sr2bpa_interf_eq`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2bpf_foldl_ge (l : List ℤ) (a : ℤ) :
    a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons y t ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (max a y)
    refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
    rcases hx with rfl | hx
    · exact le_trans (le_max_right _ _) h1
    · exact h2 x hx

theorem sr2bpf_foldl_le (l : List ℤ) (a c B : ℤ) (ha : c * a ≤ B) (h : ∀ x ∈ l, c * x ≤ B) :
    c * l.foldl max a ≤ B := by
  induction l generalizing a with
  | nil => simpa
  | cons y t ih =>
    simp only [List.foldl_cons]
    refine ih (max a y) ?_ (fun x hx => h x (by simp [hx]))
    rcases le_total a y with hle | hle
    · rw [max_eq_right hle]; exact h y (by simp)
    · rw [max_eq_left hle]; exact ha

section
variable {lim : Limits} {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  {csr : SrListCsr inst μ} {HIST eb nB nG ROWS GOFF FLAG XI REG SC : ℕ}
  {G : Sr2bd2Grp numR nB nG eb}

theorem Sr2bpIn.ordU (hin : Sr2bpIn lim csr (2 ^ w) HIST eb nB nG ROWS GOFF FLAG XI REG SC G)
    {x : Sr2bppIt} (hx : x ∈ sr2bppOrd G csr.eOff (sr2bpPd μ FLAG)) :
    x.2.1 ∈ sr2bdPend csr μ FLAG := by
  have h1 := sr2bpa_item_pos G hin.mono hx
  obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := sr2bpa_item G hx
  unfold sr2bdPend
  simp only [sr2bpPd, decide_eq_true_eq] at h9
  exact Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, h9⟩

theorem Sr2bpIn.Uord (hin : Sr2bpIn lim csr (2 ^ w) HIST eb nB nG ROWS GOFF FLAG XI REG SC G)
    (hpend : ↑(sr2bdPend csr μ FLAG) ⊆ G.pos csr) {p : ℕ} (hp : p ∈ sr2bdPend csr μ FLAG) :
    ∃ x ∈ sr2bppOrd G csr.eOff (sr2bpPd μ FLAG), x.2.1 = p := by
  obtain ⟨k, hk1, hk2⟩ := hpend hp
  have hpd : sr2bpPd μ FLAG p = true := by
    unfold sr2bdPend at hp
    simp only [sr2bpPd, decide_eq_true_eq]
    exact (Finset.mem_filter.1 hp).2
  have hr : G.rowN k.val = (G.rows k).val := by simp [Sr2bd2Grp.rowN, k.isLt]
  exact ⟨_, sr2bpp_mem_ord_of G k.isLt (by rw [hr]; exact hk1) (by rw [hr]; exact hk2) hpd, rfl⟩

theorem Sr2bpIn.nnI (hin : Sr2bpIn lim csr (2 ^ w) HIST eb nB nG ROWS GOFF FLAG XI REG SC G)
    {x : Sr2bppIt} (hx : x ∈ sr2bppOrd G csr.eOff (sr2bpPd μ FLAG)) :
    ∀ j < x.2.2.2 - x.2.2.1, ∀ δ < 2 ^ w,
      0 ≤ μ (HIST + (G.rowN (x.2.2.1 + j) * numI + sr2bpFI csr x.2.1) * 2 ^ w + δ) := by
  intro j hj δ hδ
  obtain ⟨-, -, -, i4, -⟩ := sr2bpa_item G hx
  exact hin.nn _ (hin.rows _ (by omega)).2 _ (csr.eI _).isLt _ hδ

set_option maxHeartbeats 4000000 in
/-- **The conclusion of the contract.** -/
theorem sr2bp_fin [NeZero (2 ^ w)]
    (hin : Sr2bpIn lim csr (2 ^ w) HIST eb nB nG ROWS GOFF FLAG XI REG SC G)
    (hpend : ↑(sr2bdPend csr μ FLAG) ⊆ G.pos csr) (res : ℤ) (μ' : ℕ → ℤ)
    (h : Sr2bpOut csr (2 ^ w) HIST eb nB nG FLAG XI REG G res μ') :
    ∃ (ξ : Fin nB → ZMod (2 ^ w)) (reg : Finset ℕ) (X : ℕ),
      res = (X : ℤ) ∧ reg ⊆ sr2bdPend csr μ FLAG ∧
      2 * (sr2bdPend csr μ FLAG \ reg).card ≤ (sr2bdPend csr μ FLAG).card ∧
      (∀ k : Fin nB, μ' (XI + k.val) = ((ξ k).val : ℤ)) ∧
      (∀ p < csr.eOff numR, μ' (REG + p) = if p ∈ reg then 1 else 0) ∧
      X * 2 ^ w ≤ 2 * (2 ^ eb * inst.capB) ∧
      (∀ p ∈ reg, ∀ k : Fin nB, Sr2bdAtRow csr p (G.rows k) →
        sr2bd2Interf μ HIST numI G ξ k (csr.eI p).val (csr.eD p) ≤ X) ∧
      ∀ a < XI, μ' a = μ a := by
  obtain ⟨hres, hXI, hREG, hlow⟩ := h
  have hL := sr2bp_okL G csr μ FLAG
  have hnd := sr2bpp_ord_nodup G (sr2bpPd μ FLAG) hin.mono
  obtain ⟨hΘ0, hΘ1, -⟩ := hin.theta
  set ord := sr2bppOrd G csr.eOff (sr2bpPd μ FLAG) with hord
  set ed := sr2bpaEdges (Q := 2 ^ w) μ G.rowN (sr2bpFI csr) (sr2bpFD csr) HIST numI ord hL
    with hed
  set ξg := greedyPhase ed with hξg
  set Θ := sr2bpmMax μ G.rowN (sr2bpFI csr) HIST numI (2 ^ w) ord with hΘ
  set RL := sr2bpRegL μ G.rowN (sr2bpFI csr) (sr2bpFD csr) (sr2bpaXn ξg) HIST numI (2 ^ w) Θ ord
    with hRL
  set RM := sr2bpRegMax μ G.rowN (sr2bpFI csr) (sr2bpFD csr) (sr2bpaXn ξg) HIST numI (2 ^ w) Θ
    ord with hRM
  have hRMe : RM = (RL.map (sr2bprInt μ G.rowN (sr2bpFI csr) (sr2bpFD csr) (sr2bpaXn ξg) HIST
      numI (2 ^ w))).foldl max 0 := rfl
  have hRM0 : 0 ≤ RM := by rw [hRMe]; exact (sr2bpf_foldl_ge _ 0).1
  have hmemRL : ∀ x, x ∈ RL ↔ x ∈ ord ∧ ((2 ^ w : ℕ) : ℤ) *
      sr2bprInt μ G.rowN (sr2bpFI csr) (sr2bpFD csr) (sr2bpaXn ξg) HIST numI (2 ^ w) x ≤
        2 * Θ := fun x => by
    rw [hRL, sr2bpRegL, List.mem_filter, decide_eq_true_eq]
  let ξ : Fin nB → ZMod (2 ^ w) := fun k => ((ξg k).val : ZMod (2 ^ w))
  have hξv : ∀ k, (ξ k).val = (ξg k).val := fun k => ZMod.val_cast_of_lt (ξg k).isLt
  refine ⟨ξ, (RL.map (fun x => x.2.1)).toFinset, RM.toNat, ?_, ?_, ?_, fun k => ?_,
    fun p hp => ?_, ?_, ?_, hlow⟩
  · rw [hres, Int.toNat_of_nonneg hRM0]
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
    exact hin.ordU ((hmemRL x).1 hx).1
  · -- at least half registered
    set U := sr2bdPend csr μ FLAG with hU
    have hown : ∀ e, sr2bpaOwn ord e ∈ U := fun e => by
      have hm : (sr2bppL ord)[e.val] ∈ ord.flatMap sr2bppEdgesOf := List.getElem_mem e.isLt
      obtain ⟨x, hx, hyx⟩ := List.mem_flatMap.1 hm
      have := (sr2bpp_mem_edgesOf hyx).2.2.2.2
      unfold sr2bpaOwn
      rw [Fin.getElem_fin, this]; exact hin.ordU hx
    have hm : ∀ p ∈ U, sr2bdTabMass ed (sr2bpaOwn ord) p ≤ Θ.toNat := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := hin.Uord hpend hp
      have e1 : (sr2bdTabMass ed (sr2bpaOwn ord) x.2.1 : ℤ) = sr2bpmMass μ G.rowN (sr2bpFI csr)
          HIST numI (2 ^ w) x :=
        sr2bpa_tabMass_eq μ G.rowN (sr2bpFI csr) (sr2bpFD csr) HIST numI ord hL hnd hx
          (hin.eD _) (hin.nnI hx)
      have : (sr2bdTabMass ed (sr2bpaOwn ord) x.2.1 : ℤ) ≤ (Θ.toNat : ℤ) := by
        rw [e1, Int.toNat_of_nonneg hΘ0]; exact sr2bpm_le_max _ _ _ _ _ _ _ _ hx
      exact_mod_cast this
    have hhalf := sr2bd_greedy_half ed (sr2bpaOwn ord) U hown hm
    have hsub : U \ (RL.map (fun x => x.2.1)).toFinset ⊆ U.filter fun p =>
        2 * Θ.toNat < 2 ^ w * sr2bdInterf ed (sr2bpaOwn ord) (greedyPhase ed) p := by
      intro p hp
      obtain ⟨hpU, hpR⟩ := Finset.mem_sdiff.1 hp
      refine Finset.mem_filter.2 ⟨hpU, ?_⟩
      obtain ⟨x, hx, rfl⟩ := hin.Uord hpend hpU
      have hnt : ¬ (((2 ^ w : ℕ) : ℤ) * sr2bprInt μ G.rowN (sr2bpFI csr) (sr2bpFD csr)
          (sr2bpaXn ξg) HIST numI (2 ^ w) x ≤ 2 * Θ) := fun ht =>
        hpR (List.mem_toFinset.2 (List.mem_map.2 ⟨x, (hmemRL x).2 ⟨hx, ht⟩, rfl⟩))
      have e1 : (sr2bdInterf ed (sr2bpaOwn ord) ξg x.2.1 : ℤ) = sr2bprInt μ G.rowN (sr2bpFI csr)
          (sr2bpFD csr) (sr2bpaXn ξg) HIST numI (2 ^ w) x :=
        sr2bpa_interf_eq μ G.rowN (sr2bpFI csr) (sr2bpFD csr) HIST numI ord hL hnd ξg hx
          (hin.eD _) (hin.nnI hx)
      have : (2 * (Θ.toNat : ℤ)) < ((2 ^ w : ℕ) : ℤ) *
          (sr2bdInterf ed (sr2bpaOwn ord) ξg x.2.1 : ℤ) := by
        rw [e1, Int.toNat_of_nonneg hΘ0]; exact lt_of_not_ge hnt
      exact_mod_cast this
    calc 2 * (U \ (RL.map (fun x => x.2.1)).toFinset).card
        ≤ 2 * (U.filter fun p =>
          2 * Θ.toNat < 2 ^ w * sr2bdInterf ed (sr2bpaOwn ord) (greedyPhase ed) p).card :=
          Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
      _ ≤ U.card := hhalf
  · rw [hξv]; exact hXI k.val k.isLt
  · rw [hREG p hp]
    simp only [List.mem_toFinset]
  · -- the bound on X
    have hQRM : ((2 ^ w : ℕ) : ℤ) * RM ≤ 2 * Θ := by
      rw [hRMe]
      refine sr2bpf_foldl_le _ 0 _ _ (by simp; linarith) fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact ((hmemRL x).1 hx).2
    have h1 : ((RM.toNat * 2 ^ w : ℕ) : ℤ) ≤ ((2 * (2 ^ eb * inst.capB) : ℕ) : ℤ) := by
      have e : ((RM.toNat * 2 ^ w : ℕ) : ℤ) = ((2 ^ w : ℕ) : ℤ) * RM := by
        rw [Nat.cast_mul, Int.toNat_of_nonneg hRM0]; ring
      rw [e]
      calc ((2 ^ w : ℕ) : ℤ) * RM ≤ 2 * Θ := hQRM
        _ ≤ _ := by push_cast at hΘ1 ⊢; linarith
    exact_mod_cast h1
  · -- interference of the registered reads
    intro p hp k hk
    obtain ⟨x, hxRL, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hp)
    obtain ⟨hxo, htest⟩ := (hmemRL x).1 hxRL
    obtain ⟨i1, -, -, -, -, -, i7, i8, -, hglo, hghi⟩ := sr2bpa_item G hxo
    have hr : G.rowN x.1 = (G.rows ⟨x.1, i1⟩).val := by simp [Sr2bd2Grp.rowN, i1]
    have hat : Sr2bdAtRow csr x.2.1 (G.rows ⟨x.1, i1⟩) := ⟨by rw [← hr]; exact i7,
      by rw [← hr]; exact i8⟩
    have hkk : k = ⟨x.1, i1⟩ := G.rows_inj (sr2bd2_atRow_unique csr hk hat)
    subst hkk
    rw [sr2bpc_interf_eq G μ HIST ξ i1 (sr2bpFI csr) (sr2bpFD csr) x.2.1 (csr.eI x.2.1).val
      (csr.eD x.2.1) rfl rfl]
    have hxe : (x.1, x.2.1, G.goff (G.gidx x.1), G.goff (G.gidx x.1 + 1)) = x := by
      rw [← hglo, ← hghi]
    have hxi : sr2bpcXi ξ = sr2bpaXn ξg := by
      funext k'
      unfold sr2bpcXi sr2bpaXn
      split_ifs
      · exact hξv _
      · rfl
    rw [hxe, hxi, Int.toNat_of_nonneg hRM0, hRMe]
    exact (sr2bpf_foldl_ge _ 0).2 _ (List.mem_map.2 ⟨x, hxRL, rfl⟩)

end

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# S1b-2a: phases and registration

The main body is `sr2bpBody_meets` (`ModSr2BandRound2PhaseBody`),
the inputs come from `sr2bp_in_of` (`ModSr2BandRound2PhaseLay`), the conclusion from `sr2bp_fin`
(`ModSr2BandRound2PhaseFin`).
-/

namespace APSPResearch.Modular.SharedRows

/-- **S1b-2a. Phases and registration.** -/
theorem sr2bd2_phase_done : Sr2bd2PhaseSpec :=
  ⟨sr2bpProg, 0, 2000, 8, 8, 2,
    fun R lim dp numR numI numJ w inst μ csr HIST eb nB nG ROWS GOFF FLAG XI REG SCRATCH G
      hB hGM hH _hfl hpend hlow hXR hRS hsp hsw hww hd => by
      haveI : NeZero (2 ^ w) := ⟨by positivity⟩
      have hin := sr2bp_in_of lim csr G hB hGM hH hlow hXR hRS hsp hsw hww
      exact (sr2bpBody_meets R lim dp csr G hin hd).mono le_rfl
        fun res μ' h => sr2bp_fin hin hpend res μ' h⟩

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
# Dense visible kind RAM: the cost of the wFrame consumer (`ModSr2LayVisKindDenseRamCostFr`)

Prefix `sr2lvkdacf`. The frame time `sr2lvkdwcT = sr2lvkdgpT G + Rest`, where
`Rest = srLog2Steps (A + B + (B+1)) + sr2lvkdwbFwT A B Wb + 200`, `A = srExpSizeExact N (R + η)`,
`B = srExpSizeExact N (B − G + η)` and `Wb = nK + Bt + log₂(A + B + (B+1)) + 1`.
* `sr2lvkdacf_poly`: `Rest ≤ c0 (A+1)(B+1)(Wb+1)`;
* `sr2lvkdacf_wb`: `Wb + 1 ≤ cW (log₂ N + 1)` (rates bounded by the block constants, `hL.st`);
* `sr2lvkdacf_rest`: `Rest ≤ C (log N + 1) N^{F − d + kη η}`, since
  `(R + η) + (B − G + η) ≤ F − d + kη η` (`d < 1/3 < A`, `G ≥ 0`, `kη ≥ 16`);
* `sr2lvkdacf_frcost_of_gp`: the frame cost from a bound on `sr2lvkdgpT` (the G procedure).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. The polynomial bound -/

theorem sr2lvkdacf_fw_le (A B Wb : ℕ) :
    sr2lvkdwbFwT A B Wb ≤ 20000 * ((A + 1) * (B + 1) * (Wb + 1)) := by
  unfold sr2lvkdwbFwT sr2lvkdfwST sr2lnkrfAllT sr2lnkrfRowT sr2lvkdfqT' sr2lvkdfpT sr2lvkdfmT
    sr2lkrfwT sr2lkrePowT srDivNatSteps
  simp only [Nat.div_one]
  ring_nf
  nlinarith [Nat.zero_le (A * B * Wb), Nat.zero_le (A * B), Nat.zero_le (A * Wb),
    Nat.zero_le (B * Wb), Nat.zero_le A, Nat.zero_le B, Nat.zero_le Wb]

/-- The non-G part of the frame time. -/
noncomputable def sr2lvkdacfRest (A B Wb : ℕ) : ℕ :=
  srLog2Steps (A + B + (B + 1)) + sr2lvkdwbFwT A B Wb + 200

theorem sr2lvkdacf_poly (A B Wb : ℕ) (hW : Nat.log2 (A + B + (B + 1)) ≤ Wb) :
    sr2lvkdacfRest A B Wb ≤ 20300 * ((A + 1) * (B + 1) * (Wb + 1)) := by
  have h1 := sr2lvkdacf_fw_le A B Wb
  have h2 : Wb + 1 ≤ (A + 1) * (B + 1) * (Wb + 1) := by
    have : 1 ≤ (A + 1) * (B + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  unfold sr2lvkdacfRest srLog2Steps
  omega

theorem sr2lvkdacf_wcT (S : Sr2NodeSpec) (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ)
    (N : ℕ) (es : List ℕ) :
    sr2lvkdwcT S L W η N es = sr2lvkdgpT (sr2lvkdGeoOf L W N es) +
      sr2lvkdacfRest (srExpSizeExact N ((S.st (sr2lvkdXs N es)).R + η))
        (srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η))
        ((sr2lvkdGeoOf L W N es).nK + (sr2lvkdGeoOf L W N es).Bt +
          Nat.log2 (srExpSizeExact N ((S.st (sr2lvkdXs N es)).R + η) +
            srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η) +
            (srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η) + 1)) +
          1) := by
  unfold sr2lvkdwcT sr2lvkdwbT sr2lvkdacfRest; omega

/-! ## 2. Rates -/

/-- A bound on a mixed rate. -/
theorem sr2lvkdacf_mix_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    {xs : List ℚ} (hdom : S.dom xs) (f : Fin L.nb → ℚ) :
    L.mix xs f ≤ ((∑ j, ⌈|f j|⌉₊ : ℕ) : ℚ) := by
  have hl0 := hL.lam_nonneg _ hdom
  have hl1 : ∀ j, L.lam xs j ≤ 1 := fun j => by
    have hs := hL.lam_sum _ hdom
    have := Finset.single_le_sum (f := fun j => L.lam xs j) (fun i _ => hl0 i) (Finset.mem_univ j)
    linarith
  unfold Sr2LaySpec.mix
  push_cast
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := (le_abs_self (f j)).trans (Nat.le_ceil (|f j|))
  have h2 : (0 : ℚ) ≤ ⌈|f j|⌉₊ := Nat.cast_nonneg _
  rcases le_or_gt (f j) 0 with h | h
  · nlinarith [hl0 j]
  · nlinarith [hl0 j, hl1 j]

/-- The rate constant `cR`. -/
noncomputable def sr2lvkdacfCR (L : Sr2LaySpec) : ℕ := ∑ j, ⌈|(L.blk j).s.R|⌉₊
/-- The rate constant `cB`. -/
noncomputable def sr2lvkdacfCB (L : Sr2LaySpec) : ℕ := ∑ j, ⌈|(L.blk j).s.B|⌉₊

/-- `2^{⌊n r⌋} ≤ 2^{c n}` for `0 ≤ r ≤ c`. -/
theorem sr2lvkdacf_size_le (N : ℕ) {r : ℚ} {c : ℕ} (hr : 0 ≤ r) (hc : r ≤ c) :
    srExpSizeExact N r ≤ 2 ^ (c * Nat.log2 N) := by
  unfold srExpSizeExact
  apply Nat.pow_le_pow_right (by norm_num)
  have h := srDyadicExpExact_le_mul (Nat.log2 N) hr
  have : ((srDyadicExpExact (Nat.log2 N) r : ℕ) : ℝ) ≤ ((c * Nat.log2 N : ℕ) : ℝ) := by
    push_cast
    have hn : (0 : ℝ) ≤ Nat.log2 N := Nat.cast_nonneg _
    have hc' : (r : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    nlinarith
  exact_mod_cast this

/-- The width constant. -/
noncomputable def sr2lvkdacfCW (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℕ :=
  sr2lvkdszK L + sr2lvkdszB L W + sr2lvkdacfCR L + sr2lvkdacfCB L + 6

theorem sr2lvkdacf_wb {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 < η) (hη1 : η ≤ 1) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (sr2lvkdXs N es)) {A B : ℕ}
    (hA : A = srExpSizeExact N ((S.st (sr2lvkdXs N es)).R + η))
    (hB : B = srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η))
    (hR0 : 0 ≤ (S.st (sr2lvkdXs N es)).R + η)
    (hB0 : 0 ≤ (S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η)
    (hG0 : 0 ≤ (S.st (sr2lvkdXs N es)).G) :
    (sr2lvkdGeoOf L W N es).nK + (sr2lvkdGeoOf L W N es).Bt + Nat.log2 (A + B + (B + 1)) + 1 + 1 ≤
      sr2lvkdacfCW L W * (Nat.log2 N + 1) := by
  have hK := sr2lvkdsz_nK hL W hdom
  have hBt := sr2lvkdsz_Bt hL W hdom
  have hst := hL.st _ hdom
  have hRc : (S.st (sr2lvkdXs N es)).R + η ≤ ((sr2lvkdacfCR L + 1 : ℕ) : ℚ) := by
    have := sr2lvkdacf_mix_le hL hdom (fun j => (L.blk j).s.R)
    rw [hst]; push_cast; unfold sr2lvkdacfCR; simp only [Sr2LaySpec.st] at this ⊢; linarith
  have hBc : (S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η ≤
      ((sr2lvkdacfCB L + 1 : ℕ) : ℚ) := by
    have := sr2lvkdacf_mix_le hL hdom (fun j => (L.blk j).s.B)
    have hG := hG0
    rw [hst] at hG ⊢; push_cast; unfold sr2lvkdacfCB; simp only [Sr2LaySpec.st] at this hG ⊢
    linarith
  have hAe := sr2lvkdacf_size_le N hR0 hRc
  have hBe := sr2lvkdacf_size_le N hB0 hBc
  rw [← hA] at hAe; rw [← hB] at hBe
  set n := Nat.log2 N
  set e := (sr2lvkdacfCR L + 1) * n + (sr2lvkdacfCB L + 1) * n
  have hsum : A + B + (B + 1) ≤ 2 ^ (e + 2) := by
    have a1 : 2 ^ ((sr2lvkdacfCR L + 1) * n) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
    have a2 : 2 ^ ((sr2lvkdacfCB L + 1) * n) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
    have a3 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    have : 2 ^ (e + 2) = 4 * 2 ^ e := by rw [pow_add]; ring
    omega
  have hlog : Nat.log2 (A + B + (B + 1)) ≤ e + 2 := by
    have := sr2lvkdwb_log2_mono hsum
    rwa [Nat.log2_two_pow] at this
  unfold sr2lvkdacfCW
  have e1 : e = (sr2lvkdacfCR L + sr2lvkdacfCB L + 2) * n := by simp only [e]; ring
  rw [e1] at hlog
  nlinarith

/-! ## 3. The non-G part -/

theorem sr2lvkdacf_rest {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ (N : ℕ) (es : List ℕ), 1 ≤ N → S.dom (es.map (srExchRate N)) →
      ((sr2lvkdacfRest (srExpSizeExact N ((S.st (sr2lvkdXs N es)).R + η))
        (srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η))
        ((sr2lvkdGeoOf L W N es).nK + (sr2lvkdGeoOf L W N es).Bt +
          Nat.log2 (srExpSizeExact N ((S.st (sr2lvkdXs N es)).R + η) +
            srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η) +
            (srExpSizeExact N ((S.st (sr2lvkdXs N es)).B - (S.st (sr2lvkdXs N es)).G + η) + 1)) +
          1) : ℕ) : ℝ) ≤ sr2lcPow C K N (sr2lvkdamE S L W η N es) := by
  refine ⟨20300 * 4 * (4 * sr2lvkdacfCW L W), 1, by positivity, fun N es hN hdom => ?_⟩
  have hdom' : S.dom (sr2lvkdXs N es) := hdom
  obtain ⟨parent, t, ht, hinv⟩ := hset _ hdom
  have hs : (0 : ℚ) < sr2LSlack := by sr2_slack
  set st := S.st (es.map (srExchRate N)) with hst
  have hR0 : 0 ≤ st.R + η := by
    have := hinv.RG; have := hinv.G_lt; have := hinv.w_lt; linarith
  have hB0 : 0 ≤ st.B - st.G + η := by
    have := hinv.B_gt; have := hinv.G_lt; have := hinv.w_lt; linarith
  have hG0 : 0 ≤ st.G := hinv.G_nonneg
  obtain ⟨A, hA⟩ : ∃ A, A = srExpSizeExact N (st.R + η) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = srExpSizeExact N (st.B - st.G + η) := ⟨_, rfl⟩
  have hwb := sr2lvkdacf_wb hL W hη hη1 hdom' hA hB hR0 hB0 hG0
  have hXs : sr2lvkdXs N es = es.map (srExchRate N) := rfl
  simp only [hXs, ← hst]
  rw [← hA, ← hB]
  set Wb := (sr2lvkdGeoOf L W N es).nK + (sr2lvkdGeoOf L W N es).Bt +
    Nat.log2 (A + B + (B + 1)) + 1
  have hp := sr2lvkdacf_poly A B Wb (by simp only [Wb]; omega)
  -- real bounds
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hA1 : ((A : ℕ) : ℝ) + 1 ≤ 2 * (N : ℝ) ^ ((st.R + η : ℚ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ A := by rw [hA]; exact_mod_cast srExpSizeExact_pos N _
    have h2 : (A : ℝ) ≤ (N : ℝ) ^ ((st.R + η : ℚ) : ℝ) := by
      rw [hA]; exact srExpSizeExact_le_rpow hN hR0
    linarith
  have hB1 : ((B : ℕ) : ℝ) + 1 ≤ 2 * (N : ℝ) ^ ((st.B - st.G + η : ℚ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ B := by rw [hB]; exact_mod_cast srExpSizeExact_pos N _
    have h2 : (B : ℝ) ≤ (N : ℝ) ^ ((st.B - st.G + η : ℚ) : ℝ) := by
      rw [hB]; exact srExpSizeExact_le_rpow hN hB0
    linarith
  have hW1 : ((Wb : ℕ) : ℝ) + 1 ≤ 4 * sr2lvkdacfCW L W * (Real.log (N : ℝ) + 1) := by
    have h1 : ((Wb + 1 : ℕ) : ℝ) ≤ ((sr2lvkdacfCW L W * (Nat.log2 N + 1) : ℕ) : ℝ) := by
      exact_mod_cast (show Wb + 1 ≤ sr2lvkdacfCW L W * (Nat.log2 N + 1) by simp only [Wb]; omega)
    have h2 := sr2lvkdam_log2 hN
    push_cast at h1
    have hc : (0 : ℝ) ≤ sr2lvkdacfCW L W := Nat.cast_nonneg _
    calc ((Wb : ℕ) : ℝ) + 1 ≤ (sr2lvkdacfCW L W : ℝ) * ((Nat.log2 N : ℝ) + 1) := h1
      _ ≤ (sr2lvkdacfCW L W : ℝ) * (4 * (Real.log (N : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h2 hc
      _ = 4 * sr2lvkdacfCW L W * (Real.log (N : ℝ) + 1) := by ring
  -- the exponent
  have hk : (16 : ℚ) ≤ (sr2lvkdKeta L W : ℚ) := by
    unfold sr2lvkdKeta; push_cast; have := Nat.cast_nonneg (α := ℚ)
      ⌈(∑ j, |(sr2lvkdTy L W j).price| + 4) / (sr2LSlack : ℝ)⌉₊; linarith
  have hE : (st.R + η) + (st.B - st.G + η) ≤ sr2lvkdamE S L W η N es := by
    unfold sr2lvkdamE sr2fsF
    rw [← hst]
    have := hinv.A_gt; have := hinv.dk; have := hinv.w_lt; have := hinv.k_pos
    have : (16 : ℚ) * η ≤ (sr2lvkdKeta L W : ℚ) * η := mul_le_mul_of_nonneg_right hk hη.le
    linarith
  have hpow : (N : ℝ) ^ ((st.R + η : ℚ) : ℝ) * (N : ℝ) ^ ((st.B - st.G + η : ℚ) : ℝ) ≤
      (N : ℝ) ^ ((sr2lvkdamE S L W η N es : ℚ) : ℝ) := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; exact_mod_cast hE)
  have hcast : ((sr2lvkdacfRest A B Wb : ℕ) : ℝ) ≤
      20300 * ((((A : ℕ) : ℝ) + 1) * (((B : ℕ) : ℝ) + 1) * (((Wb : ℕ) : ℝ) + 1)) := by
    exact_mod_cast hp
  refine hcast.trans ?_
  unfold sr2lcPow
  have p1 : (0 : ℝ) ≤ (N : ℝ) ^ ((st.R + η : ℚ) : ℝ) := by positivity
  have p2 : (0 : ℝ) ≤ (N : ℝ) ^ ((st.B - st.G + η : ℚ) : ℝ) := by positivity
  have hl : (0 : ℝ) ≤ Real.log (N : ℝ) + 1 := by have := Real.log_nonneg hN1; linarith
  have hab : ((((A : ℕ) : ℝ) + 1) * (((B : ℕ) : ℝ) + 1)) ≤
      4 * (N : ℝ) ^ ((sr2lvkdamE S L W η N es : ℚ) : ℝ) := by
    have h := mul_le_mul hA1 hB1 (by positivity) (by positivity)
    calc _ ≤ (2 * (N : ℝ) ^ ((st.R + η : ℚ) : ℝ)) * (2 * (N : ℝ) ^ ((st.B - st.G + η : ℚ) : ℝ)) := h
      _ = 4 * ((N : ℝ) ^ ((st.R + η : ℚ) : ℝ) * (N : ℝ) ^ ((st.B - st.G + η : ℚ) : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by norm_num)
  have h3 := mul_le_mul hab hW1 (by positivity) (by positivity)
  simp only [pow_one]
  calc (20300 : ℝ) * ((((A : ℕ) : ℝ) + 1) * (((B : ℕ) : ℝ) + 1) * (((Wb : ℕ) : ℝ) + 1))
      ≤ 20300 * ((4 * (N : ℝ) ^ ((sr2lvkdamE S L W η N es : ℚ) : ℝ)) *
          (4 * sr2lvkdacfCW L W * (Real.log (N : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ = _ := by ring

/-! ## 4. The frame cost from the G procedure's cost -/

theorem sr2lvkdacf_frcost_of_gp {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hgp : ∃ (N1 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ (N : ℕ) (es : List ℕ), N1 ≤ N →
      S.dom (es.map (srExchRate N)) →
      ((sr2lvkdgpT (sr2lvkdGeoOf L W N es) : ℕ) : ℝ) ≤ sr2lcPow C K N (sr2lvkdamE S L W η N es)) :
    ∃ (N1 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧
      ∀ (N : ℕ) (es : List ℕ), N1 ≤ N → S.dom (es.map (srExchRate N)) →
        ((sr2lvkdwcT S L W η N es : ℕ) : ℝ) ≤ sr2lcPow C K N (sr2lvkdamE S L W η N es) := by
  obtain ⟨N1, C1, K1, hC1, h1⟩ := hgp
  obtain ⟨C2, K2, hC2, h2⟩ := sr2lvkdacf_rest hL hset W η hη hη1
  refine ⟨max 1 N1, C1 + C2, K1 + K2, by positivity, fun N es hN hdom => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have b1 := h1 N es (le_trans (le_max_right _ _) hN) hdom
  have b2 := h2 N es hN1 hdom
  have r1 := sr2lvkdam_ple hN1 hC1 le_rfl (show K1 ≤ K1 + K2 by omega)
    (le_refl (sr2lvkdamE S L W η N es))
  have r2 := sr2lvkdam_ple hN1 hC2 le_rfl (show K2 ≤ K1 + K2 by omega)
    (le_refl (sr2lvkdamE S L W η N es))
  have e : sr2lcPow (C1 + C2) (K1 + K2) N (sr2lvkdamE S L W η N es) =
      sr2lcPow C1 (K1 + K2) N (sr2lvkdamE S L W η N es) +
        sr2lcPow C2 (K1 + K2) N (sr2lvkdamE S L W η N es) := by unfold sr2lcPow; ring
  rw [sr2lvkdacf_wcT, e]
  push_cast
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
# Dense visible kind RAM: the cost of the G procedure, and the frame cost (`ModSr2LayVisKindDenseRamCostGp`)

Prefix `sr2lvkdacg`.
* `sr2lvkdacg_poly`: `sr2lvkdgpT G ≤ 2000 (nT + 1)² u³` with `u = Bt + nc + nb + 2`;
* `sr2lvkdacg_nT`: `nT = 2^{⌊k log₂ N⌋} ≤ N^k`;
* **`sr2lvkdacg_gp`**: `sr2lvkdgpT ≤ C (log N + 1)^3 N^{2k}` and `2k ≤ F − d + kη η` (from the setup estimate:
  `2k + d ≤ 2w ≤ 2/3 < A`);
* **`sr2lvkdam_frcost_done : type_of% @sr2lvkdam_frcost`** (with `sr2lvkdacf_frcost_of_gp`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. The polynomial bound -/

theorem sr2lvkdacg_poly {nb : ℕ} (G : Sr2lvkdGeo nb) :
    sr2lvkdgpT G ≤ 2000 * ((G.nT + 1) ^ 2 * (G.Bt + G.nc + nb + 2) ^ 3) := by
  obtain ⟨t, ht⟩ : ∃ t, t = G.nT + 1 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = G.Bt + G.nc + nb + 2 := ⟨_, rfl⟩
  rw [← ht, ← hu]
  have hT : G.nT ≤ t := by omega
  have hB : G.Bt + 1 ≤ u := by omega
  have hc : G.nc + 1 ≤ u := by omega
  have hn : nb ≤ u := by omega
  have ht1 : 1 ≤ t := by omega
  have hu1 : 1 ≤ u := by omega
  have e1 : sr2lvkdptT (G.Bt + 1) (G.Bt + 1) ≤ u * u * 55 + 10 := by
    unfold sr2lvkdptT; gcongr
  have e2 : sr2lvkdtlT nb G.Bt (G.nc + 1) G.nT ≤
      t * (u * (u * (113 * u + 416) + 128) + 40 + 24 * u + 78) + 40 := by
    unfold sr2lvkdtlT sr2lvkdtT; gcongr <;> omega
  have e3 : sr2lvkdslT nb G.Bt G.nT ≤ t * t * (u * (26 * u + 128) + 30 + 40) + 30 := by
    unfold sr2lvkdslT sr2lvkdsgT; gcongr <;> omega
  unfold sr2lvkdgpT
  have p1 : u ≤ u ^ 2 := by nlinarith
  have p2 : u ^ 2 ≤ u ^ 3 := by nlinarith
  have p3 : 1 ≤ u ^ 3 := by nlinarith
  have p4 : u * u ≤ u ^ 3 := by nlinarith
  have q1 : u ^ 3 ≤ t * u ^ 3 := Nat.le_mul_of_pos_left _ ht1
  have q2 : t * u ^ 3 ≤ t ^ 2 * u ^ 3 := by
    rw [pow_two, mul_assoc]; exact Nat.le_mul_of_pos_left _ ht1
  have r1 : t * u ≤ t * u ^ 3 := Nat.mul_le_mul_left _ (p1.trans p2)
  have r2 : t * u ^ 2 ≤ t * u ^ 3 := Nat.mul_le_mul_left _ p2
  have r3 : t ^ 2 * u ≤ t ^ 2 * u ^ 3 := Nat.mul_le_mul_left _ (p1.trans p2)
  have r4 : t ^ 2 * u ^ 2 ≤ t ^ 2 * u ^ 3 := Nat.mul_le_mul_left _ p2
  have r5 : t ≤ t * u ^ 3 := Nat.le_mul_of_pos_right _ (by omega)
  have r6 : t ^ 2 ≤ t ^ 2 * u ^ 3 := Nat.le_mul_of_pos_right _ (by omega)
  have s1 : t * (u * (u * (113 * u + 416) + 128) + 40 + 24 * u + 78) + 40 =
      113 * (t * u ^ 3) + 416 * (t * u ^ 2) + 152 * (t * u) + 118 * t + 40 := by ring
  have s2 : t * t * (u * (26 * u + 128) + 30 + 40) + 30 =
      26 * (t ^ 2 * u ^ 2) + 128 * (t ^ 2 * u) + 70 * t ^ 2 + 30 := by ring
  have s3 : u * u * 55 + 10 = 55 * u ^ 2 + 10 := by ring
  rw [s1] at e2; rw [s2] at e3; rw [s3] at e1
  omega

/-! ## 2. `nT ≤ N^k` and the polylog factor -/

theorem sr2lvkdacg_nT {L : Sr2LaySpec} (W : Fin L.nb → Sr2VisWord) {N : ℕ} (hN : 1 ≤ N)
    (es : List ℕ) (hk : 0 ≤ L.k (sr2lvkdXs N es)) :
    ((sr2lvkdGeoOf L W N es).nT : ℝ) ≤ (N : ℝ) ^ ((L.k (sr2lvkdXs N es) : ℚ) : ℝ) := by
  set k := L.k (sr2lvkdXs N es)
  have hnK : ((sr2lvkdGeoOf L W N es).nK : ℝ) ≤ (Nat.log2 N : ℝ) * (k : ℝ) := by
    have h := Nat.floor_le (show (0 : ℚ) ≤ k * (Nat.log2 N : ℚ) by positivity)
    have : ((sr2lvkdGeoOf L W N es).nK : ℚ) ≤ (Nat.log2 N : ℚ) * k := by
      simp only [sr2lvkdGeoOf]; linarith
    exact_mod_cast this
  have h2pow : ((2 ^ Nat.log2 N : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.log2_self_le (by omega)
  unfold Sr2lvkdGeo.nT
  have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  calc (((2 ^ (sr2lvkdGeoOf L W N es).nK : ℕ)) : ℝ)
      = (2 : ℝ) ^ (((sr2lvkdGeoOf L W N es).nK : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; push_cast; ring
    _ ≤ (2 : ℝ) ^ ((Nat.log2 N : ℝ) * (k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hnK
    _ = ((2 : ℝ) ^ (Nat.log2 N : ℝ)) ^ (k : ℝ) := by rw [Real.rpow_mul (by norm_num)]
    _ = ((2 ^ Nat.log2 N : ℕ) : ℝ) ^ (k : ℝ) := by rw [Real.rpow_natCast]; push_cast; ring
    _ ≤ (N : ℝ) ^ (k : ℝ) := Real.rpow_le_rpow (by positivity) h2pow hk'

/-- The polylog constant of the G procedure. -/
noncomputable def sr2lvkdacgCU (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) : ℕ :=
  sr2lvkdszB L W + L.nb + 3

theorem sr2lvkdacg_u {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {N : ℕ} {es : List ℕ} (hdom : S.dom (sr2lvkdXs N es)) :
    (sr2lvkdGeoOf L W N es).Bt + (sr2lvkdGeoOf L W N es).nc + L.nb + 2 ≤
      sr2lvkdacgCU L W * (Nat.log2 N + 1) := by
  have h1 := sr2lvkdsz_Bt hL W hdom
  have h2 := sr2lvkdsz_nc L W N es
  unfold sr2lvkdacgCU
  nlinarith

/-! ## 3. The cost of the G procedure -/

theorem sr2lvkdacg_gp {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) (W : Fin L.nb → Sr2VisWord) (η : ℚ) (hη : 0 < η) :
    ∃ (N1 : ℕ) (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ (N : ℕ) (es : List ℕ), N1 ≤ N →
      S.dom (es.map (srExchRate N)) →
      ((sr2lvkdgpT (sr2lvkdGeoOf L W N es) : ℕ) : ℝ) ≤ sr2lcPow C K N (sr2lvkdamE S L W η N es) := by
  refine ⟨1, 2000 * 4 * (4 * sr2lvkdacgCU L W) ^ 3, 3, by positivity, fun N es hN hdom => ?_⟩
  have hdom' : S.dom (sr2lvkdXs N es) := hdom
  obtain ⟨parent, t, ht, hinv⟩ := hset _ hdom
  have hs : (0 : ℚ) < sr2LSlack := by sr2_slack
  have hk0 : 0 ≤ L.k (sr2lvkdXs N es) := by have := hinv.k_pos; exact le_trans hs.le this
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  -- the exponent
  have hk16 : (0 : ℚ) ≤ (sr2lvkdKeta L W : ℚ) * η := mul_nonneg (Nat.cast_nonneg _) hη.le
  have hE : 2 * L.k (sr2lvkdXs N es) ≤ sr2lvkdamE S L W η N es := by
    unfold sr2lvkdamE sr2fsF
    have := hinv.A_gt; have := hinv.dk; have := hinv.w_lt; have := hinv.k_pos
    have := hinv.B_gt; have := hinv.RG; have := hinv.G_lt; have := hinv.d_pos
    have e : sr2lvkdXs N es = es.map (srExchRate N) := rfl
    rw [e]
    linarith
  -- the pieces
  have hp := sr2lvkdacg_poly (sr2lvkdGeoOf L W N es)
  have hu := sr2lvkdacg_u hL W hdom'
  have hT := sr2lvkdacg_nT W hN es hk0
  have hl := sr2lvkdam_log2 hN
  obtain ⟨nT, hnT⟩ : ∃ x, x = (sr2lvkdGeoOf L W N es).nT := ⟨_, rfl⟩
  obtain ⟨u, hu'⟩ : ∃ x, x = (sr2lvkdGeoOf L W N es).Bt + (sr2lvkdGeoOf L W N es).nc + L.nb + 2 :=
    ⟨_, rfl⟩
  obtain ⟨k, hkk⟩ : ∃ x, x = L.k (sr2lvkdXs N es) := ⟨_, rfl⟩
  rw [← hnT, ← hu'] at hp
  rw [← hu'] at hu
  rw [← hnT, ← hkk] at hT
  rw [← hkk] at hE hk0
  have hcast : ((sr2lvkdgpT (sr2lvkdGeoOf L W N es) : ℕ) : ℝ) ≤
      2000 * (((nT : ℝ) + 1) ^ 2 * (u : ℝ) ^ 3) := by exact_mod_cast hp
  have ht1 : (nT : ℝ) + 1 ≤ 2 * (N : ℝ) ^ ((k : ℚ) : ℝ) := by
    have hNk1 : (1 : ℝ) ≤ (N : ℝ) ^ ((k : ℚ) : ℝ) :=
      Real.one_le_rpow hN1 (by exact_mod_cast hk0)
    linarith
  have hu1 : (u : ℝ) ≤ 4 * sr2lvkdacgCU L W * (Real.log (N : ℝ) + 1) := by
    have h1 : (u : ℝ) ≤ (sr2lvkdacgCU L W : ℝ) * ((Nat.log2 N : ℝ) + 1) := by exact_mod_cast hu
    have hc : (0 : ℝ) ≤ sr2lvkdacgCU L W := Nat.cast_nonneg _
    calc (u : ℝ) ≤ (sr2lvkdacgCU L W : ℝ) * ((Nat.log2 N : ℝ) + 1) := h1
      _ ≤ (sr2lvkdacgCU L W : ℝ) * (4 * (Real.log (N : ℝ) + 1)) := mul_le_mul_of_nonneg_left hl hc
      _ = _ := by ring
  have hpow : (N : ℝ) ^ ((k : ℚ) : ℝ) * (N : ℝ) ^ ((k : ℚ) : ℝ) ≤
      (N : ℝ) ^ ((sr2lvkdamE S L W η N es : ℚ) : ℝ) := by
    rw [← Real.rpow_add (by linarith)]
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    have : ((k : ℚ) : ℝ) + ((k : ℚ) : ℝ) = ((2 * k : ℚ) : ℝ) := by push_cast; ring
    rw [this]; exact_mod_cast hE
  have ht2 : ((nT : ℝ) + 1) ^ 2 ≤ 4 * (N : ℝ) ^ ((sr2lvkdamE S L W η N es : ℚ) : ℝ) := by
    have h := mul_le_mul ht1 ht1 (by positivity) (by positivity)
    calc ((nT : ℝ) + 1) ^ 2 = ((nT : ℝ) + 1) * ((nT : ℝ) + 1) := by ring
      _ ≤ (2 * (N : ℝ) ^ ((k : ℚ) : ℝ)) * (2 * (N : ℝ) ^ ((k : ℚ) : ℝ)) := h
      _ = 4 * ((N : ℝ) ^ ((k : ℚ) : ℝ) * (N : ℝ) ^ ((k : ℚ) : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by norm_num)
  have hu3 : (u : ℝ) ^ 3 ≤ (4 * sr2lvkdacgCU L W * (Real.log (N : ℝ) + 1)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hu1 3
  have hl0 : (0 : ℝ) ≤ Real.log (N : ℝ) + 1 := by have := Real.log_nonneg hN1; linarith
  have h3 := mul_le_mul ht2 hu3 (by positivity) (by positivity)
  refine hcast.trans ?_
  unfold sr2lcPow
  calc (2000 : ℝ) * (((nT : ℝ) + 1) ^ 2 * (u : ℝ) ^ 3)
      ≤ 2000 * ((4 * (N : ℝ) ^ ((sr2lvkdamE S L W η N es : ℚ) : ℝ)) *
          (4 * sr2lvkdacgCU L W * (Real.log (N : ℝ) + 1)) ^ 3) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ = _ := by ring

/-! ## 4. The frame cost -/

theorem sr2lvkdam_frcost_done : stub_pi% @sr2lvkdam_frcost.stmt := by
  intro S L hL hset W _hW _hcap _hdense η hη hη1
  exact sr2lvkdacf_frcost_of_gp hL hset W η hη hη1 (sr2lvkdacg_gp hL hset W η hη)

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
# Dense visible kind RAM: the param procedure is polylogarithmic (`ModSr2LayVisKindDenseRamCostPar`)

Prefix `sr2lvkdac`. **`sr2lvkdam_tpar_done : type_of% @sr2lvkdam_tpar`**: the time
`sr2lvkdqTpar` of the dense param procedure is at most `A (log₂ N + Σ es + 2)^(KL + 1)`.

* `sr2lvkdac_tl_inv`: the time of a machine run is at most `c · |l|` if an invariant `P` of the
  block bounds every instruction's time by `c` and is preserved.
* `sr2lvkdac_mach`: the machine `sr2lvkdqL` runs in `cU · |L|`, `cU = 75 + 15(|tab|+1) + 60 M`, where
  `M = V + nb V` bounds every cell a costly instruction reads (`V = sr2lvkdyV`: the linear-form cells).
* `sr2lvkdac_linT`: the linear forms take `≤ Σ (40|c| + 30 A_s + 150) · (log₂ N + 1)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Runs under an invariant -/

theorem sr2lvkdac_tl_inv (P : (ℕ → ℤ) → Prop) (c : ℕ) :
    ∀ (l : List Sr2lkriIns) (g : ℕ → ℤ), P g →
      (∀ i ∈ l, ∀ g, P g → i.T (sr2lkriG 0 g) ≤ c ∧ P (sr2lkriStep 0 i g)) →
      sr2lkriTL 0 l g ≤ c * l.length
  | [], _, _, _ => by simp [sr2lkriTL]
  | i :: t, g, hg, h => by
    obtain ⟨h1, h2⟩ := h i (by simp) g hg
    have := sr2lvkdac_tl_inv P c t _ h2 (fun i' hi' g' hg' => h i' (by simp [hi']) g' hg')
    simp only [sr2lkriTL, List.length_cons]
    rw [mul_add, mul_one]; omega

theorem sr2lvkdac_step (i : Sr2lkriIns) (g : ℕ → ℤ) {x : ℕ} (h : x ≠ i.o) :
    sr2lkriStep 0 i g x = g x := sr2lvkdv_step_ne h g

/-! ## 2. The phases -/

section Phases

variable (nb K B cap : ℕ) (tab : List ℕ) (M : ℕ)

/-- The uniform instruction bound. -/
def sr2lvkdacC (Tb M : ℕ) : ℕ := 75 + 15 * (Tb + 1) + 60 * M

theorem sr2lvkdac_z (g : ℕ → ℤ) :
    sr2lkriTL 0 (sr2lvkdqZ nb) g ≤ sr2lvkdacC tab.length M * (sr2lvkdqZ nb).length := by
  refine sr2lvkdac_tl_inv (fun _ => True) _ _ g trivial fun i hi g _ => ⟨?_, trivial⟩
  simp only [sr2lvkdqZ, List.mem_map] at hi
  obtain ⟨x, -, rfl⟩ := hi
  simp only [Sr2lkriIns.T, sr2lvkdacC]; omega

theorem sr2lvkdac_p1 (g : ℕ → ℤ) :
    sr2lkriTL 0 ((List.range nb).flatMap (sr2lvkdqP1 nb)) g ≤
      sr2lvkdacC tab.length M * ((List.range nb).flatMap (sr2lvkdqP1 nb)).length := by
  refine sr2lvkdac_tl_inv (fun _ => True) _ _ g trivial fun i hi g _ => ⟨?_, trivial⟩
  simp only [List.mem_flatMap, List.mem_range, sr2lvkdqP1, List.mem_cons, List.not_mem_nil,
    or_false] at hi
  obtain ⟨j, -, hi⟩ := hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Sr2lkriIns.T, sr2lvkdacC] <;> omega

theorem sr2lvkdac_p4 (g : ℕ → ℤ) :
    sr2lkriTL 0 ((List.range nb).reverse.flatMap (sr2lvkdqP4 nb B)) g ≤
      sr2lvkdacC tab.length M * ((List.range nb).reverse.flatMap (sr2lvkdqP4 nb B)).length := by
  refine sr2lvkdac_tl_inv (fun _ => True) _ _ g trivial fun i hi g _ => ⟨?_, trivial⟩
  simp only [List.mem_flatMap, List.mem_reverse, List.mem_range, sr2lvkdqP4, List.mem_cons,
    List.not_mem_nil, or_false] at hi
  obtain ⟨j, -, hi⟩ := hi
  rcases hi with rfl | rfl <;> simp only [Sr2lkriIns.T, sr2lvkdacC] <;> omega

theorem sr2lvkdac_p2 (g : ℕ → ℤ) (h4 : (g 4).toNat ≤ M)
    (h10 : (g (sr2lvkdqE nb + 10)).toNat ≤ M) :
    sr2lkriTL 0 (sr2lvkdqP2 nb K) g ≤ sr2lvkdacC tab.length M * (sr2lvkdqP2 nb K).length := by
  have hE : 10 ≤ sr2lvkdqE nb := by unfold sr2lvkdqE; omega
  refine sr2lvkdac_tl_inv (fun g => (g 4).toNat ≤ M ∧ (g (sr2lvkdqE nb + 10)).toNat ≤ M) _ _ g
    ⟨h4, h10⟩ fun i hi g hg => ?_
  obtain ⟨g4, g10⟩ := hg
  simp only [sr2lvkdqP2, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    (try rw [sr2lvkdac_step _ _ (by simp only [Sr2lkriIns.o]; omega)]) <;>
    (try assumption) <;>
    simp only [Sr2lkriIns.T, sr2lvkdacC, sr2lkriG, Nat.zero_add, srDivNatSteps] at * <;>
    (try have := Nat.div_le_self (g (sr2lvkdqE nb + 10)).toNat (g (sr2lvkdqE nb + 15)).toNat) <;>
    omega

theorem sr2lvkdac_p3 (g : ℕ → ℤ) (hb : ∀ j < nb, (g (10 + 5 * j + 4)).toNat ≤ M)
    (ht : (g (sr2lvkdqE nb + 5)).toNat ≤ M) :
    sr2lkriTL 0 ((List.range nb).flatMap (sr2lvkdqP3 nb)) g ≤
      sr2lvkdacC tab.length M * ((List.range nb).flatMap (sr2lvkdqP3 nb)).length := by
  refine sr2lvkdac_tl_inv (fun g => (∀ j < nb, (g (10 + 5 * j + 4)).toNat ≤ M) ∧
    (g (sr2lvkdqE nb + 5)).toNat ≤ M) _ _ g ⟨hb, ht⟩ fun i hi g hg => ?_
  obtain ⟨gb, gt⟩ := hg
  simp only [List.mem_flatMap, List.mem_range, sr2lvkdqP3, List.mem_cons, List.not_mem_nil,
    or_false] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  refine ⟨?_, fun j' hj' => ?_, ?_⟩
  · have a1 := gb j hj
    simp only [Sr2lkriIns.T, sr2lvkdacC, sr2lkriG, Nat.zero_add, srDivNatSteps]
    have := Nat.div_le_self ((g (10 + 5 * j + 4)).toNat + (g (sr2lvkdqE nb + 5)).toNat - 1)
      (g (sr2lvkdqE nb + 5)).toNat
    omega
  · rw [sr2lvkdac_step _ _ (by simp only [Sr2lkriIns.o]; unfold sr2lvkdqE; omega)]
    exact gb j' hj'
  · rw [sr2lvkdac_step _ _ (by simp only [Sr2lkriIns.o]; omega)]
    exact gt

theorem sr2lvkdac_p5 (g : ℕ → ℤ) (h3 : (g 3).toNat ≤ M) (h5 : (g 5).toNat ≤ M)
    (h6 : (g 6).toNat ≤ M) :
    sr2lkriTL 0 (sr2lvkdqP5 nb cap tab) g ≤
      sr2lvkdacC tab.length M * (sr2lvkdqP5 nb cap tab).length := by
  have hE : 10 ≤ sr2lvkdqE nb := by unfold sr2lvkdqE; omega
  refine sr2lvkdac_tl_inv (fun g => (g 3).toNat ≤ M ∧ (g 5).toNat ≤ M ∧ (g 6).toNat ≤ M) _ _ g
    ⟨h3, h5, h6⟩ fun i hi g hg => ?_
  obtain ⟨g3, g5, g6⟩ := hg
  simp only [sr2lvkdqP5, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (try rw [sr2lvkdac_step _ _ (by simp only [Sr2lkriIns.o]; omega)]) <;>
    (try assumption) <;>
    simp only [Sr2lkriIns.T, sr2lvkdacC, sr2lkriG, Nat.zero_add, srDivNatSteps,
      srLog2Steps] at * <;>
    (try have := Nat.div_le_self (g 3).toNat (g (sr2lvkdqE nb + 14)).toNat) <;>
    (try have := Nat.log2_le_self (g 3).toNat) <;>
    omega

end Phases

/-! ## 3. The machine -/

set_option maxHeartbeats 2000000 in
/-- **Time of the machine**: `cU · |L|`. -/
theorem sr2lvkdac_mach (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) (N : ℕ) (es : List ℕ)
    (hdom : S.dom (es.map (srExchRate N))) :
    sr2lkriTL 0 (sr2lvkdqL L W η) (sr2lvkdqG0 L W η N es) ≤
      sr2lvkdacC (sr2lvkdqTab L W).length (sr2lvkdyV L W η N + L.nb * sr2lvkdyV L W η N) *
        (sr2lvkdqL L W η).length := by
  set c := sr2lvkdyC L W η with hc
  set V := sr2lvkdyV L W η N
  set M := V + L.nb * V with hM
  have hcnb : c.nb = L.nb := rfl
  have hctab : c.tab = sr2lvkdqTab L W := rfl
  set gz := sr2lkriRun 0 (sr2lvkdqZ L.nb) (sr2lvkdqG0 L W η N es) with hgz
  have hz : Sr2lvkdwZ c.nb gz := by
    intro x hx
    rw [hgz]; unfold sr2lvkdqZ
    rw [sr2lvkdq_runZ_aux, if_pos]
    rw [hcnb] at hx
    simp only [List.mem_append, List.mem_range, List.mem_map]
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr ⟨x - sr2lvkdqE L.nb, by omega, by omega⟩
  have hgz_lin : ∀ x, 3 ≤ x → x < sr2lvkdqE L.nb → gz x = sr2lvkdqG0 L W η N es x := by
    intro x h3 hx
    rw [hgz]; unfold sr2lvkdqZ
    rw [sr2lvkdq_runZ_aux, if_neg]
    simp only [List.mem_append, List.mem_range, List.mem_map, not_or, not_exists, not_and]
    exact ⟨by omega, fun y _ => by omega⟩
  have hV : Sr2lvkdvBd c.nb gz V := by
    intro x h3 hx
    rw [hcnb] at hx
    rw [hgz_lin x h3 hx]
    refine ⟨by simp only [sr2lvkdqG0]; split_ifs <;> positivity,
      by exact_mod_cast sr2lvkdy_bd S L hL W hη N es hdom x h3 hx⟩
  have hlin : ∀ x, 3 ≤ x → x < sr2lvkdqE L.nb → (gz x).toNat ≤ M := by
    intro x h3 hx
    have := hV x h3 (by rw [hcnb]; exact hx)
    have : (gz x).toNat ≤ V := by omega
    omega
  have hE : 10 ≤ sr2lvkdqE L.nb := by unfold sr2lvkdqE; omega
  -- phase facts
  have h1 := sr2lvkdw_h1 c hz
  have hnS := sr2lvkdv_pre_bd hV [4] (by simp) c.nb le_rfl
  simp only [List.length_cons, List.length_nil] at hnS
  have hnSM : (sr2lvkdvPre gz [4] c.nb).toNat ≤ M := by
    have h2 : sr2lvkdvPre gz [4] L.nb ≤ (L.nb : ℤ) * V := by
      have := hnS.2; simp only [Nat.zero_add, Nat.cast_one, one_mul] at this; exact this
    have : (sr2lvkdvPre gz [4] c.nb) ≤ ((L.nb * V : ℕ) : ℤ) := by push_cast; exact h2
    omega
  have hg1_4 : (sr2lvkdwG1 c gz 4).toNat ≤ M := by
    rw [sr2lvkdw_k1 c hz 4 (by sr2lvkdw_ne) (fun i hi => ⟨by omega, by omega⟩)]
    exact hlin 4 (by omega) (by omega)
  have hg1_10 : (sr2lvkdwG1 c gz (sr2lvkdqE L.nb + 10)).toNat ≤ M := by
    rw [← hcnb, h1.ns]; exact hnSM
  have htn : c.t gz ≤ M := by
    unfold Sr2lvkdvC.t Sr2lvkdvC.nS
    exact le_trans (Nat.div_le_self _ _) hnSM
  have hg2_t : (sr2lvkdwG2 c gz (sr2lvkdqE L.nb + 5)).toNat ≤ M := by
    rw [← hcnb, (sr2lvkdw_f2 c hz).t]; simpa using htn
  have hg2_b : ∀ j < L.nb, (sr2lvkdwG2 c gz (10 + 5 * j + 4)).toNat ≤ M := by
    intro j hj
    rw [sr2lvkdw_hb c hz j hj]
    exact hlin _ (by omega) (by unfold sr2lvkdqE; omega)
  have hg4 : ∀ x, 3 ≤ x → x < sr2lvkdqE L.nb → (sr2lvkdwG4 c gz x).toNat ≤ M := by
    intro x h3 hx
    rw [sr2lvkdw_low c hz x h3 (by rw [hcnb]; exact hx)]
    exact hlin x h3 hx
  -- the phases
  have t0 := sr2lvkdac_z L.nb (sr2lvkdqTab L W) M (sr2lvkdqG0 L W η N es)
  have t1 := sr2lvkdac_p1 L.nb (sr2lvkdqTab L W) M gz
  have t2 := sr2lvkdac_p2 L.nb (sr2lvkdK L W) (sr2lvkdqTab L W) M (sr2lvkdwG1 c gz) hg1_4
    hg1_10
  have t3 := sr2lvkdac_p3 L.nb (sr2lvkdqTab L W) M (sr2lvkdwG2 c gz) hg2_b hg2_t
  have t4 := sr2lvkdac_p4 L.nb (sr2lvkdB L W) (sr2lvkdqTab L W) M (sr2lvkdwG3 c gz)
  have t5 := sr2lvkdac_p5 L.nb (sr2lvkdCap η) (sr2lvkdqTab L W) M (sr2lvkdwG4 c gz)
    (hg4 3 le_rfl (by omega)) (hg4 5 (by omega) (by omega)) (hg4 6 (by omega) (by omega))
  unfold sr2lvkdqL sr2lvkdqRest
  simp only [sr2lkriTL_append, sr2lkriRun_append, List.length_append]
  have e1 : sr2lkriRun 0 ((List.range L.nb).flatMap (sr2lvkdqP1 L.nb)) gz = sr2lvkdwG1 c gz := rfl
  have e2 : sr2lkriRun 0 (sr2lvkdqP2 L.nb (sr2lvkdK L W)) (sr2lvkdwG1 c gz) = sr2lvkdwG2 c gz :=
    rfl
  have e3 : sr2lkriRun 0 ((List.range L.nb).flatMap (sr2lvkdqP3 L.nb)) (sr2lvkdwG2 c gz) =
    sr2lvkdwG3 c gz := rfl
  have e4 : sr2lkriRun 0 ((List.range L.nb).reverse.flatMap (sr2lvkdqP4 L.nb (sr2lvkdB L W)))
    (sr2lvkdwG3 c gz) = sr2lvkdwG4 c gz := rfl
  rw [← hgz, e1, e2, e3, e4]
  rw [mul_add, mul_add, mul_add, mul_add, mul_add]
  omega

/-! ## 4. The linear forms -/

theorem sr2lvkdac_sum_le {α : Type*} (n : ℕ) (f g : α → ℕ) :
    ∀ ss : List α, (∀ s ∈ ss, f s ≤ g s * (n + 1)) → (ss.map f).sum ≤ (ss.map g).sum * (n + 1)
  | [], _ => by simp
  | s :: t, h => by
    have ih := sr2lvkdac_sum_le n f g t (fun s hs => h s (by simp [hs]))
    have hs := h s (by simp)
    simp only [List.map_cons, List.sum_cons]
    rw [add_mul]; omega

/-- The time constant of the linear forms. -/
noncomputable def sr2lvkdacAL (L : Sr2LaySpec) (W : Fin L.nb → Sr2VisWord) (η : ℚ) : ℕ :=
  ((sr2lvkdqSs L W η).map fun s => 40 * s.c.length + 30 * sr2lvkdyA s + 150).sum

theorem sr2lvkdac_linT (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (W : Fin L.nb → Sr2VisWord) {η : ℚ} (hη : 0 ≤ η) (N : ℕ) (es : List ℕ)
    (hdom : S.dom (es.map (srExchRate N))) :
    sr2lvkdrLinT (sr2lvkdqLf0 L N es) (Nat.log2 N) (sr2lvkdqSs L W η) ≤
      sr2lvkdacAL L W η * (Nat.log2 N + 1) := by
  have hl := sr2lvkdy_lam S L hL N es hdom
  unfold sr2lvkdrLinT sr2lvkdacAL
  refine sr2lvkdac_sum_le _ _ _ _ fun s hs => ?_
  obtain ⟨x, -, -, rfl⟩ := sr2lvkdq_ss_mem hs
  obtain ⟨hc, hp, hq, -⟩ := sr2lvkdq_sp_shape L W hη x
  have hv := sr2lvkdy_val_le _ hp hq _ (fun r hr => (hl r (by omega)).1)
    (fun r hr => (hl r (by omega)).2) (Nat.log2 N)
  have : 40 * (sr2lvkdqSp L W η x).c.length + 150 ≤
      (40 * (sr2lvkdqSp L W η x).c.length + 150) * (Nat.log2 N + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have e : (40 * (sr2lvkdqSp L W η x).c.length + 30 * sr2lvkdyA (sr2lvkdqSp L W η x) + 150) *
      (Nat.log2 N + 1) = (40 * (sr2lvkdqSp L W η x).c.length + 150) * (Nat.log2 N + 1) +
        30 * (sr2lvkdyA (sr2lvkdqSp L W η x) * (Nat.log2 N + 1)) := by ring
  rw [e]; omega

/-! ## 5. The param procedure -/

set_option maxHeartbeats 1000000 in
theorem sr2lvkdam_tpar_done : stub_pi% @sr2lvkdam_tpar.stmt := by
  intro S L hL W η hη _hη1 m CL KL
  refine ⟨CL + 100 + sr2lvkdacAL L W η + m +
      (75 + 15 * ((sr2lvkdqTab L W).length + 1)) * (sr2lvkdqL L W η).length +
      60 * (sr2lvkdyAt L W η + L.nb * sr2lvkdyAt L W η) * (sr2lvkdqL L W η).length,
    fun N es hdom => ?_⟩
  have hm := sr2lvkdac_mach S L hL W hη.le N es hdom
  have hlin := sr2lvkdac_linT S L hL W hη.le N es hdom
  have hlog : srLog2Steps N ≤ 65 * (Nat.log2 N + 1) := by unfold srLog2Steps; omega
  have hV : sr2lvkdyV L W η N = sr2lvkdyAt L W η * (Nat.log2 N + 1) := rfl
  obtain ⟨X, hX⟩ : ∃ X, X = (Nat.log2 N + es.sum + 2) ^ (KL + 1) := ⟨_, rfl⟩
  have hu1 : Nat.log2 N + 1 ≤ Nat.log2 N + es.sum + 2 := by omega
  have hpow : Nat.log2 N + es.sum + 2 ≤ X := by
    rw [hX]
    calc Nat.log2 N + es.sum + 2 = (Nat.log2 N + es.sum + 2) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow1 : (Nat.log2 N + es.sum + 2) ^ KL ≤ X := by
    rw [hX]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hn1X : Nat.log2 N + 1 ≤ X := hu1.trans hpow
  have h1X : 1 ≤ X := by omega
  rw [← hX]
  unfold sr2lvkdqTpar
  obtain ⟨A1, hA1⟩ : ∃ A, A = 75 + 15 * ((sr2lvkdqTab L W).length + 1) := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A, A = 60 * (sr2lvkdyAt L W η + L.nb * sr2lvkdyAt L W η) := ⟨_, rfl⟩
  obtain ⟨nL, hnL⟩ : ∃ n, n = (sr2lvkdqL L W η).length := ⟨_, rfl⟩
  rw [← hA1, ← hA2, ← hnL]
  have hmach : sr2lkriTL 0 (sr2lvkdqL L W η) (sr2lvkdqG0 L W η N es) ≤
      A1 * nL * X + A2 * nL * X := by
    refine hm.trans ?_
    unfold sr2lvkdacC
    rw [hV, ← hnL]
    have e : (75 + 15 * ((sr2lvkdqTab L W).length + 1) +
        60 * (sr2lvkdyAt L W η * (Nat.log2 N + 1) + L.nb * (sr2lvkdyAt L W η * (Nat.log2 N + 1)))) *
          nL = A1 * nL + A2 * nL * (Nat.log2 N + 1) := by rw [hA1, hA2]; ring
    rw [e]
    have a1 : A1 * nL ≤ A1 * nL * X := Nat.le_mul_of_pos_right _ h1X
    have a2 : A2 * nL * (Nat.log2 N + 1) ≤ A2 * nL * X := Nat.mul_le_mul_left _ hn1X
    omega
  have e1 : sr2lvkdacAL L W η * (Nat.log2 N + 1) ≤ sr2lvkdacAL L W η * X :=
    Nat.mul_le_mul_left _ hn1X
  have e5 : CL * (Nat.log2 N + es.sum + 2) ^ KL ≤ CL * X := Nat.mul_le_mul_left _ hpow1
  have e7 : m ≤ m * X := Nat.le_mul_of_pos_right _ h1X
  have e8 : 65 * (Nat.log2 N + 1) ≤ 65 * X := Nat.mul_le_mul_left _ hn1X
  calc _ ≤ CL * X + 100 * X + sr2lvkdacAL L W η * X + m * X + A1 * nL * X + A2 * nL * X := by
        omega
    _ = _ := by ring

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
# Hub planner, piece materializer: small array loops (`ModSr2Hub2PlanWLoop`)

Prefix `sr2h2w`. One-cell-per-round loops over `i < n` (args `[n, DST, x, y]`, counter local `4`),
each writing exactly `[DST, DST + n)`, time `30 n + 10` (`sr2lkrtLoopT`):
* `sr2h2wSgBody` `[n, DST, SRC, s]`: `DST[i] := SRC[s·i]` (strided gather; copies with `s = 1`);
* `sr2h2wEiBody` `[n, DST, SRC, IDX]`: `DST[i] := SRC[8·IDX[i]]`;
* `sr2h2wScBody` `[n, DST, SRC, c]`: `DST[i] := SRC[i]·c`;
* `sr2h2wCstBody` `[n, DST, a, b]`: `DST[i] := a − b`;
* `sr2h2wMkBody` `[n, DST, SRC, IDX]`: `DST[i] := if SRC[IDX[i]] < 0 then 0 else 1`.
`sr2h2w_loopR` is the generic loop for a block body that writes one cell.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- **Generic loop** with a block body writing cell `D + i` with `val i`. -/
theorem sr2h2w_loopR {lim : Limits} {P : Program} {d : ℕ} {A : List ℤ} {μ : ℕ → ℤ}
    {D n : ℕ} {hi : Expr} {b : Stmt} (val : ℕ → ℤ)
    (hn : (n : ℤ) ≤ lim.word) (hcost : b.blockCost ≤ 21) (hcost' : hi.cost ≤ 1)
    (hhi : ∀ (loc μc : ℕ → ℤ), (∀ t < 4, loc t = A.getD t 0) →
      hi.Safe lim ⟨loc, μc⟩ ∧ hi.val ⟨loc, μc⟩ = n)
    (hb : ∀ (loc μc : ℕ → ℤ) (i : ℕ), i < n → (∀ t < 4, loc t = A.getD t 0) → loc 4 = i →
      (∀ x, x < D ∨ D + i ≤ x → μc x = μ x) →
      b.Runs lim ⟨loc, μc⟩ fun σ' => σ'.loc = loc ∧ σ'.mem = Function.update μc (D + i) (val i)) :
    Ends lim P d (Stmt.for 4 hi b ;; .set 0 (k 0)) ⟨frame A, μ⟩
      (sr2lkrtLoopT n) fun σ' => σ'.loc 0 = 0 ∧ (∀ i < n, σ'.mem (D + i) = val i) ∧
        ∀ x, x < D ∨ D + n ≤ x → σ'.mem x = μ x := by
  have hw0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg n) hn
  let I : ℕ → State → Prop := fun i σ => ∃ (loc μc : ℕ → ℤ), σ = ⟨loc, μc⟩ ∧
    (∀ t < 4, loc t = A.getD t 0) ∧ (∀ i' < i, μc (D + i') = val i') ∧
    (∀ x, x < D ∨ D + i ≤ x → μc x = μ x)
  refine Ends.next (29 * n + 6)
    (Ends.forVar I n (fun _ => 21) ?start ?round ?done ?bound hn
      (by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
          have := hcost'; nlinarith)) (by unfold sr2lkrtLoopT; omega)
  case start =>
    refine ⟨_, μ, rfl, fun t ht => ?_, fun i' hi' => absurd hi' (by omega), fun _ _ => rfl⟩
    simp only [Function.update_apply]
    rw [if_neg (by omega)]; rfl
  case bound =>
    rintro i σ - - ⟨loc, μc, rfl, hl, -⟩
    exact hhi loc μc hl
  case done =>
    rintro σ - ⟨loc, μc, rfl, hl, hw, hfr⟩
    exact Ends.setLast ⟨by simp [Expr.val], hw, hfr⟩ (by simp [Expr.Safe]; omega)
      (by simp [Expr.cost, sr2lkrtLoopT]; omega)
  case round =>
    rintro i σ hi h4 ⟨loc, μc, rfl, hl, hw, hfr⟩
    replace h4 : loc 4 = i := h4
    have hr := hb loc μc i hi hl h4 (fun x hx => hfr x (by omega))
    refine Ends.block ⟨hr.1, ?_⟩ hcost
    obtain ⟨e1, e2⟩ := hr.2
    refine ⟨by rw [e1]; exact h4, _, _, rfl, fun t ht => ?_, fun i' hi' => ?_, fun x hx => ?_⟩
    · simp only [Function.update_apply]; rw [if_neg (by omega), e1]; exact hl t ht
    · rw [e2]; simp only [Function.update_apply]
      by_cases h : i' = i
      · subst h; simp
      · rw [if_neg (by omega)]; exact hw i' (by omega)
    · rw [e2]; simp only [Function.update_apply]
      rw [if_neg (by omega)]; exact hfr x (by omega)

/-- Args `[n, DST, SRC, s]`: `DST[i] := SRC[s·i]`. -/
def sr2h2wSgBody : Stmt :=
  Stmt.for 4 (v 0) (.store (v 1 +' v 4) (M (v 2 +' v 3 *' v 4))) ;;
  .set 0 (k 0)

/-- Args `[n, DST, SRC, IDX]`: `DST[i] := SRC[8·IDX[i]]`. -/
def sr2h2wEiBody : Stmt :=
  Stmt.for 4 (v 0) (.store (v 1 +' v 4) (M (v 2 +' k 8 *' M (v 3 +' v 4)))) ;;
  .set 0 (k 0)

/-- Args `[n, DST, SRC, c]`: `DST[i] := SRC[i]·c`. -/
def sr2h2wScBody : Stmt :=
  Stmt.for 4 (v 0) (.store (v 1 +' v 4) (M (v 2 +' v 4) *' v 3)) ;;
  .set 0 (k 0)

/-- Args `[n, DST, a, b]`: `DST[i] := a − b`. -/
def sr2h2wCstBody : Stmt :=
  Stmt.for 4 (v 0) (.store (v 1 +' v 4) (v 2 -' v 3)) ;;
  .set 0 (k 0)

/-- Args `[n, DST, SRC, IDX]`: `DST[i] := if SRC[IDX[i]] < 0 then 0 else 1`. -/
def sr2h2wMkBody : Stmt :=
  Stmt.for 4 (v 0) (.ite (M (v 2 +' M (v 3 +' v 4)) <' k 0)
    (.store (v 1 +' v 4) (k 0)) (.store (v 1 +' v 4) (k 1))) ;;
  .set 0 (k 0)

section specs

variable {lim : Limits} {P : Program} {p d : ℕ}

theorem sr2h2w_nw {n DST : ℕ} (hsp : DST + n ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) : (n : ℤ) ≤ lim.word := by
  have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
  omega

theorem sr2h2w_abs {a : ℕ} (ha : a ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    |((a : ℕ) : ℤ)| ≤ lim.word := by
  have : ((a : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast ha
  rw [abs_le]; constructor <;> omega

/-- Frame lookups of the 4 loop arguments. -/
theorem sr2h2w_l4 {loc : ℕ → ℤ} {a b c e : ℤ} (hl : ∀ t < 4, loc t = [a, b, c, e].getD t 0) :
    loc 0 = a ∧ loc 1 = b ∧ loc 2 = c ∧ loc 3 = e :=
  ⟨hl 0 (by norm_num), hl 1 (by norm_num), hl 2 (by norm_num), hl 3 (by norm_num)⟩

theorem sr2h2w_ea {loc μc : ℕ → ℤ} {DST n i : ℕ} (h1 : loc 1 = (DST : ℤ)) (h4 : loc 4 = i)
    (hi : i < n) (hsp : DST + n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    (v 1 +' v 4).Gives lim ⟨loc, μc⟩ ((DST + i : ℕ) : ℤ) :=
  sr2lkrt_gadd (sr2lkrt_gv h1) (sr2lkrt_gv h4) (by push_cast; ring) (sr2h2w_abs (by omega) hsw)

/-- **Strided gather** `DST[i] := SRC[s·i]`. -/
theorem sr2h2wSg_meets (hp : P[p]? = some sr2h2wSgBody) {μ : ℕ → ℤ} {n DST SRC s : ℕ}
    (hsp : DST + n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hrd : ∀ i < n, (SRC + s * i < DST ∨ DST + n ≤ SRC + s * i) ∧ SRC + s * i < lim.space) :
    Meets lim P p d [(n : ℤ), (DST : ℤ), (SRC : ℤ), (s : ℤ)] μ (sr2lkrtLoopT n) fun r μ' =>
      r = 0 ∧ (∀ i < n, μ' (DST + i) = μ (SRC + s * i)) ∧
        ∀ x, x < DST ∨ DST + n ≤ x → μ' x = μ x := by
  refine Meets.of_body hp ?_
  have hn := sr2h2w_nw hsp hsw
  refine sr2lkrt_loop1 (A := [(n : ℤ), (DST : ℤ), (SRC : ℤ), (s : ℤ)])
    (fun i => μ (SRC + s * i)) hn hsp (by simp [Expr.cost]) (by simp [Expr.cost])
    (fun loc μc hl => ?_) (fun loc μc i hi hl h4 => ?_) (fun loc μc i hi hl h4 hfr => ?_)
  · obtain ⟨h0, -⟩ := sr2h2w_l4 hl
    exact ⟨trivial, by simp [Expr.val, h0]⟩
  · obtain ⟨-, h1, -⟩ := sr2h2w_l4 hl
    exact sr2h2w_ea h1 h4 hi hsp hsw
  · obtain ⟨-, -, h2, h3⟩ := sr2h2w_l4 hl
    obtain ⟨hd, hs⟩ := hrd i hi
    exact sr2lkrt_gM (sr2lkrt_gadd (sr2lkrt_gv h2) (sr2lkrt_gmul (z := ((s * i : ℕ) : ℤ))
      (sr2lkrt_gv h3) (sr2lkrt_gv h4) (by push_cast; ring) (sr2h2w_abs (by omega) hsw))
      (by push_cast; ring) (sr2h2w_abs hs.le hsw)) hs (hfr _ (by omega))

/-- **Indirect gather** `DST[i] := SRC[8·IDX[i]]`. -/
theorem sr2h2wEi_meets (hp : P[p]? = some sr2h2wEiBody) {μ : ℕ → ℤ} {n DST SRC IDX : ℕ}
    (idx : ℕ → ℕ) (hsp : DST + n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (h8 : (8 : ℤ) ≤ lim.word)
    (hrd : ∀ i < n, μ (IDX + i) = (idx i : ℤ) ∧ (IDX + i < DST ∨ DST + n ≤ IDX + i) ∧
      IDX + i < lim.space ∧
      (SRC + 8 * idx i < DST ∨ DST + n ≤ SRC + 8 * idx i) ∧ SRC + 8 * idx i < lim.space) :
    Meets lim P p d [(n : ℤ), (DST : ℤ), (SRC : ℤ), (IDX : ℤ)] μ (sr2lkrtLoopT n) fun r μ' =>
      r = 0 ∧ (∀ i < n, μ' (DST + i) = μ (SRC + 8 * idx i)) ∧
        ∀ x, x < DST ∨ DST + n ≤ x → μ' x = μ x := by
  refine Meets.of_body hp ?_
  have hn := sr2h2w_nw hsp hsw
  refine sr2lkrt_loop1 (A := [(n : ℤ), (DST : ℤ), (SRC : ℤ), (IDX : ℤ)])
    (fun i => μ (SRC + 8 * idx i)) hn hsp (by simp [Expr.cost]) (by simp [Expr.cost])
    (fun loc μc hl => ?_) (fun loc μc i hi hl h4 => ?_) (fun loc μc i hi hl h4 hfr => ?_)
  · obtain ⟨h0, -⟩ := sr2h2w_l4 hl
    exact ⟨trivial, by simp [Expr.val, h0]⟩
  · obtain ⟨-, h1, -⟩ := sr2h2w_l4 hl
    exact sr2h2w_ea h1 h4 hi hsp hsw
  · obtain ⟨-, -, h2, h3⟩ := sr2h2w_l4 hl
    obtain ⟨hix, hd1, hs1, hd2, hs2⟩ := hrd i hi
    have gI : (M (v 3 +' v 4)).Gives lim ⟨loc, μc⟩ (idx i : ℤ) :=
      sr2lkrt_gM (sr2lkrt_gadd (sr2lkrt_gv h3) (sr2lkrt_gv h4) (z := ((IDX + i : ℕ) : ℤ))
        (by push_cast; ring) (sr2h2w_abs hs1.le hsw)) hs1 ((hfr _ (by omega)).trans hix)
    exact sr2lkrt_gM (sr2lkrt_gadd (sr2lkrt_gv h2) (sr2lkrt_gmul (z := ((8 * idx i : ℕ) : ℤ))
      (sr2lkrt_gk (c := 8) (by exact_mod_cast h8)) gI (by push_cast; ring)
      (sr2h2w_abs (by omega) hsw)) (by push_cast; ring) (sr2h2w_abs hs2.le hsw)) hs2
      (hfr _ (by omega))

/-- **Scaled copy** `DST[i] := SRC[i]·c`. -/
theorem sr2h2wSc_meets (hp : P[p]? = some sr2h2wScBody) {μ : ℕ → ℤ} {n DST SRC c : ℕ}
    (src : ℕ → ℕ) (hsp : DST + n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hc : (c : ℤ) ≤ lim.word)
    (hrd : ∀ i < n, μ (SRC + i) = (src i : ℤ) ∧ (SRC + i < DST ∨ DST + n ≤ SRC + i) ∧
      SRC + i < lim.space ∧ ((src i * c : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(n : ℤ), (DST : ℤ), (SRC : ℤ), (c : ℤ)] μ (sr2lkrtLoopT n) fun r μ' =>
      r = 0 ∧ (∀ i < n, μ' (DST + i) = ((src i * c : ℕ) : ℤ)) ∧
        ∀ x, x < DST ∨ DST + n ≤ x → μ' x = μ x := by
  refine Meets.of_body hp ?_
  have hn := sr2h2w_nw hsp hsw
  refine sr2lkrt_loop1 (A := [(n : ℤ), (DST : ℤ), (SRC : ℤ), (c : ℤ)])
    (fun i => ((src i * c : ℕ) : ℤ)) hn hsp (by simp [Expr.cost]) (by simp [Expr.cost])
    (fun loc μc hl => ?_) (fun loc μc i hi hl h4 => ?_) (fun loc μc i hi hl h4 hfr => ?_)
  · obtain ⟨h0, -⟩ := sr2h2w_l4 hl
    exact ⟨trivial, by simp [Expr.val, h0]⟩
  · obtain ⟨-, h1, -⟩ := sr2h2w_l4 hl
    exact sr2h2w_ea h1 h4 hi hsp hsw
  · obtain ⟨-, -, h2, h3⟩ := sr2h2w_l4 hl
    obtain ⟨hv, hd, hs, hw⟩ := hrd i hi
    have hw' : |((src i * c : ℕ) : ℤ)| ≤ lim.word := by
      have : (0 : ℤ) ≤ ((src i * c : ℕ) : ℤ) := by positivity
      rw [abs_le]; constructor <;> omega
    exact sr2lkrt_gmul (sr2lkrt_gM (sr2lkrt_gadd (sr2lkrt_gv h2) (sr2lkrt_gv h4)
      (z := ((SRC + i : ℕ) : ℤ)) (by push_cast; ring) (sr2h2w_abs hs.le hsw)) hs
      ((hfr _ (by omega)).trans hv)) (sr2lkrt_gv h3) (by push_cast; ring) hw'

/-- **Constant fill** `DST[i] := a − b`. -/
theorem sr2h2wCst_meets (hp : P[p]? = some sr2h2wCstBody) {μ : ℕ → ℤ} {n DST : ℕ} {a b : ℤ}
    (hsp : DST + n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (ha : |a| ≤ lim.word) (hb : |b| ≤ lim.word) (hab : |a - b| ≤ lim.word) :
    Meets lim P p d [(n : ℤ), (DST : ℤ), a, b] μ (sr2lkrtLoopT n) fun r μ' =>
      r = 0 ∧ (∀ i < n, μ' (DST + i) = a - b) ∧ ∀ x, x < DST ∨ DST + n ≤ x → μ' x = μ x := by
  refine Meets.of_body hp ?_
  have hn := sr2h2w_nw hsp hsw
  refine sr2lkrt_loop1 (A := [(n : ℤ), (DST : ℤ), a, b])
    (fun _ => a - b) hn hsp (by simp [Expr.cost]) (by simp [Expr.cost])
    (fun loc μc hl => ?_) (fun loc μc i hi hl h4 => ?_) (fun loc μc i hi hl h4 hfr => ?_)
  · obtain ⟨h0, -⟩ := sr2h2w_l4 hl
    exact ⟨trivial, by simp [Expr.val, h0]⟩
  · obtain ⟨-, h1, -⟩ := sr2h2w_l4 hl
    exact sr2h2w_ea h1 h4 hi hsp hsw
  · obtain ⟨-, -, h2, h3⟩ := sr2h2w_l4 hl
    exact sr2lkrt_gsub (sr2lkrt_gv h2) (sr2lkrt_gv h3) rfl hab

/-- **Mask row** `DST[i] := if SRC[IDX[i]] < 0 then 0 else 1`. -/
theorem sr2h2wMk_meets (hp : P[p]? = some sr2h2wMkBody) {μ : ℕ → ℤ} {n DST SRC IDX : ℕ}
    (idx : ℕ → ℕ) (hsp : DST + n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (h1 : (1 : ℤ) ≤ lim.word)
    (hrd : ∀ i < n, μ (IDX + i) = (idx i : ℤ) ∧ (IDX + i < DST ∨ DST + n ≤ IDX + i) ∧
      IDX + i < lim.space ∧
      (SRC + idx i < DST ∨ DST + n ≤ SRC + idx i) ∧ SRC + idx i < lim.space ∧
      |μ (SRC + idx i)| ≤ lim.word) :
    Meets lim P p d [(n : ℤ), (DST : ℤ), (SRC : ℤ), (IDX : ℤ)] μ (sr2lkrtLoopT n) fun r μ' =>
      r = 0 ∧ (∀ i < n, μ' (DST + i) = if μ (SRC + idx i) < 0 then 0 else 1) ∧
        ∀ x, x < DST ∨ DST + n ≤ x → μ' x = μ x := by
  refine Meets.of_body hp ?_
  have hn := sr2h2w_nw hsp hsw
  have hw0 : (0 : ℤ) ≤ lim.word := le_trans (by norm_num) h1
  refine sr2h2w_loopR (A := [(n : ℤ), (DST : ℤ), (SRC : ℤ), (IDX : ℤ)])
    (fun i => if μ (SRC + idx i) < 0 then 0 else 1) hn
    (by simp [Stmt.blockCost, Expr.cost, Cond.cost]) (by simp [Expr.cost])
    (fun loc μc hl => ?_) (fun loc μc i hi hl h4 hfr => ?_)
  · obtain ⟨h0, -⟩ := sr2h2w_l4 hl
    exact ⟨trivial, by simp [Expr.val, h0]⟩
  · obtain ⟨-, hD, h2, h3⟩ := sr2h2w_l4 hl
    obtain ⟨hix, hd1, hs1, hd2, hs2, hw⟩ := hrd i hi
    have gI : (M (v 3 +' v 4)).Gives lim ⟨loc, μc⟩ (idx i : ℤ) :=
      sr2lkrt_gM (sr2lkrt_gadd (sr2lkrt_gv h3) (sr2lkrt_gv h4) (z := ((IDX + i : ℕ) : ℤ))
        (by push_cast; ring) (sr2h2w_abs hs1.le hsw)) hs1 ((hfr _ (by omega)).trans hix)
    have gS : (M (v 2 +' M (v 3 +' v 4))).Gives lim ⟨loc, μc⟩ (μ (SRC + idx i)) :=
      sr2lkrt_gM (sr2lkrt_gadd (sr2lkrt_gv h2) gI (z := ((SRC + idx i : ℕ) : ℤ))
        (by push_cast; ring) (sr2h2w_abs hs2.le hsw)) hs2 (hfr _ (by omega))
    have gA := sr2h2w_ea (μc := μc) hD h4 hi hsp hsw
    have hDi : DST + i < lim.space := by omega
    by_cases hneg : μ (SRC + idx i) < 0
    · refine Stmt.Runs.ite_pos ?_ (by
        show (M (v 2 +' M (v 3 +' v 4))).val _ < (k 0).val _
        rw [gS.2]; simpa [Expr.val] using hneg) ⟨gS.1, (sr2lkrt_gk (c := 0) (by simpa using hw0)).1⟩
      refine sr2lkrt_rstore (DST + i) 0 gA (sr2lkrt_gk (c := 0) (by simpa using hw0)) hDi ?_
      exact ⟨rfl, by simp [hneg]⟩
    · refine Stmt.Runs.ite_neg ?_ (by
        show ¬ (M (v 2 +' M (v 3 +' v 4))).val _ < (k 0).val _
        rw [gS.2]; simpa [Expr.val] using hneg) ⟨gS.1, (sr2lkrt_gk (c := 0) (by simpa using hw0)).1⟩
      refine sr2lkrt_rstore (DST + i) 1 gA (sr2lkrt_gk (c := 1) (by simpa using h1)) hDi ?_
      exact ⟨rfl, by simp [hneg]⟩

end specs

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
# Hub planner, piece materializer: the donor records (`ModSr2Hub2PlanWRec`)

Prefix `sr2h2w`. `sr2h2wRecBody` (args `[R, J, INC_OFF, INC_J, INC_D, INC_SH, INC_POOL, COLS, DON,
n, W, REC]`): for every child row `r < R` and incidence `t ∈ [off r, off (r+1))` with donor key
`l = DON[v'·n + j] ≥ 0` (`v' = INC_D[t]`, `j = COLS[INC_J[t]]`) it writes the 8-word record
`[r·J + j', j', 0, (l + sh) mod W, v', j, l, pool]` (`j' = INC_J[t]`, `sh = INC_SH[t]`,
`pool = INC_POOL[t]`) at `REC + 8·cnt`, and returns the count. **`sr2h2wRec_meets`**: the records
form the segment `(sr2h2wRecs D R).flatten` at `REC`, nothing else changes.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## The program -/

/-- Store one record (locals `14 cnt, 20 key, 21` address). -/
def sr2h2wRecSt : Stmt :=
  .set 21 (v 11 +' k 8 *' v 14) ;;
  .store (v 21) (v 12 *' v 1 +' v 16) ;;
  .store (v 21 +' k 1) (v 16) ;;
  .store (v 21 +' k 2) (k 0) ;;
  .store (v 21 +' k 3) (v 20) ;;
  .store (v 21 +' k 4) (v 17) ;;
  .store (v 21 +' k 5) (v 18) ;;
  .store (v 21 +' k 6) (v 19) ;;
  .store (v 21 +' k 7) (M (v 6 +' v 15)) ;;
  .set 14 (v 14 +' k 1)

/-- Write one record (locals `15 t, 16 j', 17 v', 18 j, 19 l, 20 key`). -/
def sr2h2wRecWr : Stmt :=
  .set 20 (v 19 +' M (v 5 +' v 15)) ;;
  .ite (v 20 <' v 10) .skip (.set 20 (v 20 -' v 10)) ;;
  sr2h2wRecSt

/-- One incidence: read it, then write its record if the donor cell is nonempty. -/
def sr2h2wRecRd : Stmt :=
  .set 15 (M (v 2 +' v 12) +' v 13) ;;
  .set 16 (M (v 3 +' v 15)) ;; .set 17 (M (v 4 +' v 15)) ;; .set 18 (M (v 7 +' v 16)) ;;
  .set 19 (M (v 8 +' v 17 *' v 9 +' v 18)) ;;
  .ite (v 19 <' k 0) .skip sr2h2wRecWr

/-- The inner bound `off (r+1) − off r`. -/
def sr2h2wRecHi : Expr := M (v 2 +' v 12 +' k 1) -' M (v 2 +' v 12)

/-- Args `[R, J, INC_OFF, INC_J, INC_D, INC_SH, INC_POOL, COLS, DON, n, W, REC]`. -/
def sr2h2wRecBody : Stmt :=
  .set 14 (k 0) ;;
  Stmt.for 12 (v 0) (Stmt.for 13 sr2h2wRecHi sr2h2wRecRd) ;;
  .set 0 (v 14)

def sr2h2wRecA (R J INC_OFF INC_J INC_D INC_SH INC_POOL COLS DON n W REC : ℕ) : List ℤ :=
  [R, J, INC_OFF, INC_J, INC_D, INC_SH, INC_POOL, COLS, DON, n, W, REC].map fun x : ℕ => (x : ℤ)

/-! ## The records (math) -/

/-- The data read by the record loop. -/
structure Sr2h2wRD where
  J : ℕ
  W : ℕ
  off : ℕ → ℕ
  jj : ℕ → ℕ
  vv : ℕ → ℕ
  sh : ℕ → ℕ
  pl : ℕ → ℕ
  col : ℕ → ℕ
  don : ℕ → ℕ → ℤ

namespace Sr2h2wRD

variable (D : Sr2h2wRD)

/-- Donor key of incidence `t`. -/
def dk (t : ℕ) : ℤ := D.don (D.vv t) (D.col (D.jj t))

/-- Shifted key of incidence `t`. -/
def key (t : ℕ) : ℤ :=
  if D.dk t + D.sh t < D.W then D.dk t + D.sh t else D.dk t + D.sh t - D.W

/-- The record of incidence `t` of row `r`. -/
def row (r t : ℕ) : List ℤ :=
  [((r * D.J + D.jj t : ℕ) : ℤ), D.jj t, 0, D.key t, D.vv t, D.col (D.jj t), D.dk t, D.pl t]

/-- The records of incidence `t` of row `r` (none if the donor cell is empty). -/
def recsOf (r t : ℕ) : List (List ℤ) := if 0 ≤ D.dk t then [D.row r t] else []

/-- Records of row `r`, first `u` incidences. -/
def rowRecs (r u : ℕ) : List (List ℤ) :=
  (List.range u).flatMap fun u' => D.recsOf r (D.off r + u')

/-- Records before row `r` and incidence `u` of row `r`. -/
def pre (r u : ℕ) : List (List ℤ) :=
  ((List.range r).flatMap fun r' => D.rowRecs r' (D.off (r' + 1) - D.off r')) ++ D.rowRecs r u

/-- **All records** of `R` rows. -/
def recs (R : ℕ) : List (List ℤ) := D.pre R 0

theorem pre_succ (r u : ℕ) : D.pre r (u + 1) = D.pre r u ++ D.recsOf r (D.off r + u) := by
  simp [pre, rowRecs, List.range_succ, List.flatMap_append]

theorem pre_next (r : ℕ) : D.pre r (D.off (r + 1) - D.off r) = D.pre (r + 1) 0 := by
  simp [pre, rowRecs, List.range_succ, List.flatMap_append]

theorem recsOf_len (r t : ℕ) : (D.recsOf r t).length ≤ 1 := by
  unfold recsOf; split_ifs <;> simp

theorem pre_len_mono {r u : ℕ} (hu : u ≤ D.off (r + 1) - D.off r) :
    (D.pre r u).length ≤ (D.pre (r + 1) 0).length := by
  rw [← D.pre_next]
  have key : ∀ c, (D.pre r u).length ≤ (D.pre r (u + c)).length := by
    intro c
    induction c with
    | zero => exact le_rfl
    | succ c ih => rw [← add_assoc, D.pre_succ, List.length_append]; omega
  have := key (D.off (r + 1) - D.off r - u)
  rwa [Nat.add_sub_cancel' hu] at this

theorem pre0_mono {r r' : ℕ} (h : r ≤ r') : (D.pre r 0).length ≤ (D.pre r' 0).length := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (D.pre_len_mono (Nat.zero_le _))

theorem pre_len_le {R r u : ℕ} (hr : r < R) (hu : u ≤ D.off (r + 1) - D.off r) :
    (D.pre r u).length ≤ (D.recs R).length :=
  (D.pre_len_mono hu).trans (D.pre0_mono hr)


theorem recs_rows {R : ℕ} : ∀ x ∈ D.recs R, x.length = 8 := by
  intro x hx
  unfold recs pre rowRecs at hx
  simp only [List.range_zero, List.flatMap_nil, List.append_nil, List.mem_flatMap,
    List.mem_range] at hx
  obtain ⟨r, -, u, -, hu⟩ := hx
  unfold recsOf at hu
  split_ifs at hu
  · simp only [List.mem_singleton] at hu; subst hu; rfl
  · simp at hu

end Sr2h2wRD

/-! ## The RAM inputs -/

/-- Inputs of the record loop at memory `μ`. -/
structure Sr2h2wRecIn (lim : Limits) (μ : ℕ → ℤ) (R INC_OFF INC_J INC_D INC_SH INC_POOL COLS DON
    n REC : ℕ) (D : Sr2h2wRD) : Prop where
  hoff : ∀ r ≤ R, μ (INC_OFF + r) = D.off r
  hmono : ∀ r < R, D.off r ≤ D.off (r + 1)
  hinc : ∀ r < R, ∀ u < D.off (r + 1) - D.off r, μ (INC_J + (D.off r + u)) = D.jj (D.off r + u) ∧
    μ (INC_D + (D.off r + u)) = D.vv (D.off r + u) ∧
    μ (INC_SH + (D.off r + u)) = D.sh (D.off r + u) ∧
    μ (INC_POOL + (D.off r + u)) = D.pl (D.off r + u) ∧ D.jj (D.off r + u) < D.J ∧
    D.vv (D.off r + u) < n ∧ D.sh (D.off r + u) < D.W ∧ (D.pl (D.off r + u) : ℤ) ≤ lim.word
  hcol : ∀ j < D.J, μ (COLS + j) = D.col j ∧ D.col j < n
  hdon : ∀ v < n, ∀ j < n, μ (DON + v * n + j) = D.don v j ∧
    (0 ≤ D.don v j → D.don v j < D.W)
  /-- Every cell read lies outside the record region and in space. -/
  hout : ∀ x, ((∃ r ≤ R, x = INC_OFF + r) ∨ (∃ t < D.off R, x = INC_J + t ∨ x = INC_D + t ∨
      x = INC_SH + t ∨ x = INC_POOL + t) ∨ (∃ j < D.J, x = COLS + j) ∨
      (∃ v < n, ∃ j < n, x = DON + v * n + j)) →
    (x < REC ∨ REC + 8 * (D.recs R).length ≤ x) ∧ x < lim.space
  hsp : REC + 8 * (D.recs R).length ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hW : 0 < D.W ∧ 2 * (D.W : ℤ) ≤ lim.word
  hRJ : R * D.J ≤ lim.space
  hc : (100 : ℤ) ≤ lim.word
  hoffw : D.off R ≤ lim.space

/-- Time of the record loop. -/
def sr2h2wRecT (R nI : ℕ) : ℕ := 200 * nI + 60 * R + 20

/-! ## One record -/

section blk

variable {lim : Limits}

/-- Local lookups through `Function.update`. -/
macro "sr2h2w_l" : tactic => `(tactic| (simp (disch := (set_option lincert false in omega)) only
  [APSPResearch.Modular.SharedRows.sr2lkrt_upd_ne, APSPResearch.Modular.SharedRows.sr2lkrt_upd_eq]))

set_option maxHeartbeats 4000000 in
/-- **The store tail**: the 8 words of the record at `REC + 8·cnt`, then `cnt + 1`. -/
theorem sr2h2w_st_runs {loc μc : ℕ → ℤ} {J INC_POOL REC r cnt t jj vv col pl : ℕ} {dk key : ℤ}
    (h1 : loc 1 = J) (h6 : loc 6 = INC_POOL) (h11 : loc 11 = REC) (h12 : loc 12 = r)
    (h14 : loc 14 = cnt) (h15 : loc 15 = t) (h16 : loc 16 = jj) (h17 : loc 17 = vv)
    (h18 : loc 18 = col) (h19 : loc 19 = dk) (h20 : loc 20 = key)
    (hpl : μc (INC_POOL + t) = pl) (hps : INC_POOL + t < lim.space)
    (hpo : INC_POOL + t < REC + 8 * cnt ∨ REC + 8 * cnt + 8 ≤ INC_POOL + t)
    (hsp : REC + 8 * cnt + 8 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hc : (100 : ℤ) ≤ lim.word) (hrj : r * J + jj ≤ lim.space)
    (hw : |(jj : ℤ)| ≤ lim.word ∧ |key| ≤ lim.word ∧ |(vv : ℤ)| ≤ lim.word ∧
      |(col : ℤ)| ≤ lim.word ∧ |dk| ≤ lim.word ∧ |(pl : ℤ)| ≤ lim.word) :
    sr2h2wRecSt.Runs lim ⟨loc, μc⟩ fun σ' => (∀ i < 14, σ'.loc i = loc i) ∧
      σ'.loc 14 = cnt + 1 ∧
      (∀ f < 8, σ'.mem (REC + 8 * cnt + f) =
        [((r * J + jj : ℕ) : ℤ), jj, 0, key, vv, col, dk, pl].getD f 0) ∧
      ∀ x, (x < REC + 8 * cnt ∨ REC + 8 * cnt + 8 ≤ x) → σ'.mem x = μc x := by
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hw
  have ab := fun a (ha : a ≤ lim.space) => sr2h2w_abs (lim := lim) ha hsw
  unfold sr2h2wRecSt
  refine Stmt.Runs.seq (sr2lkrt_rset ((REC + 8 * cnt : ℕ) : ℤ) (sr2lkrt_gadd (sr2lkrt_gv h11)
    (sr2lkrt_gmul (z := ((8 * cnt : ℕ) : ℤ)) (sr2lkrt_gk (c := 8) (by push_cast; omega))
      (sr2lkrt_gv h14) (by push_cast; ring) (ab _ (by omega))) (by push_cast; ring)
      (ab _ (by omega))) ?_)
  set L1 := Function.update loc 21 ((REC + 8 * cnt : ℕ) : ℤ) with hL1
  have a21 : L1 21 = ((REC + 8 * cnt : ℕ) : ℤ) := by rw [hL1]; sr2h2w_l
  have ga : ∀ f : ℕ, f < 8 → (v 21 +' k f).Gives lim ⟨L1, μc⟩ ((REC + 8 * cnt + f : ℕ) : ℤ) ∧
      ∀ μ' : ℕ → ℤ, (v 21 +' k f).Gives lim ⟨L1, μ'⟩ ((REC + 8 * cnt + f : ℕ) : ℤ) := by
    intro f hf
    have g : ∀ μ' : ℕ → ℤ, (v 21 +' k f).Gives lim ⟨L1, μ'⟩ ((REC + 8 * cnt + f : ℕ) : ℤ) :=
      fun μ' => sr2lkrt_gadd (sr2lkrt_gv a21) (sr2lkrt_gk (by push_cast; omega))
        (by push_cast; ring) (ab _ (by omega))
    exact ⟨g μc, g⟩
  have g0 : ∀ μ' : ℕ → ℤ, (v 21).Gives lim ⟨L1, μ'⟩ ((REC + 8 * cnt + 0 : ℕ) : ℤ) :=
    fun μ' => sr2lkrt_gv (by show L1 21 = _; exact a21)
  have l1 : L1 1 = J := by rw [hL1]; sr2h2w_l; exact h1
  have l6 : L1 6 = INC_POOL := by rw [hL1]; sr2h2w_l; exact h6
  have l12 : L1 12 = r := by rw [hL1]; sr2h2w_l; exact h12
  have l14 : L1 14 = cnt := by rw [hL1]; sr2h2w_l; exact h14
  have l15 : L1 15 = t := by rw [hL1]; sr2h2w_l; exact h15
  have l16 : L1 16 = jj := by rw [hL1]; sr2h2w_l; exact h16
  have l17 : L1 17 = vv := by rw [hL1]; sr2h2w_l; exact h17
  have l18 : L1 18 = col := by rw [hL1]; sr2h2w_l; exact h18
  have l19 : L1 19 = dk := by rw [hL1]; sr2h2w_l; exact h19
  have l20 : L1 20 = key := by rw [hL1]; sr2h2w_l; exact h20
  set B := REC + 8 * cnt with hB
  refine Stmt.Runs.seq (sr2lkrt_rstore (B + 0) ((r * J + jj : ℕ) : ℤ) (g0 _)
    (sr2lkrt_gadd (sr2lkrt_gmul (z := ((r * J : ℕ) : ℤ)) (sr2lkrt_gv l12) (sr2lkrt_gv l1)
      (by push_cast; ring) (ab _ (by nlinarith))) (sr2lkrt_gv l16) (by push_cast; ring)
      (ab _ hrj)) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (B + 1) jj ((ga 1 (by norm_num)).2 _) (sr2lkrt_gv l16)
    (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (B + 2) 0 ((ga 2 (by norm_num)).2 _)
    (sr2lkrt_gk (c := 0) (by push_cast; omega)) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (B + 3) key ((ga 3 (by norm_num)).2 _) (sr2lkrt_gv l20)
    (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (B + 4) vv ((ga 4 (by norm_num)).2 _) (sr2lkrt_gv l17)
    (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (B + 5) col ((ga 5 (by norm_num)).2 _) (sr2lkrt_gv l18)
    (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (B + 6) dk ((ga 6 (by norm_num)).2 _) (sr2lkrt_gv l19)
    (by omega) ?_)
  set μ7 := Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update μc (B + 0) ((r * J + jj : ℕ) : ℤ)) (B + 1) (jj : ℤ))
    (B + 2) 0) (B + 3) key) (B + 4) (vv : ℤ)) (B + 5) (col : ℤ)) (B + 6) dk with hμ7
  have hpl7 : μ7 (INC_POOL + t) = pl := by
    rw [hμ7]; simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact hpl
  refine Stmt.Runs.seq (sr2lkrt_rstore (B + 7) pl ((ga 7 (by norm_num)).2 _)
    (sr2lkrt_gM (sr2lkrt_gadd (sr2lkrt_gv l6) (sr2lkrt_gv l15) (z := ((INC_POOL + t : ℕ) : ℤ))
      (by push_cast; ring) (ab _ hps.le)) hps hpl7) (by omega) ?_)
  refine sr2lkrt_rset ((cnt + 1 : ℕ) : ℤ) (sr2lkrt_gadd (sr2lkrt_gv l14)
    (sr2lkrt_gk (c := 1) (by push_cast; omega)) (by push_cast; ring) (ab _ (by omega))) ?_
  refine ⟨fun i hi => ?_, by sr2h2w_l; push_cast; ring, fun f hf => ?_, fun x hx => ?_⟩
  · show Function.update L1 14 _ i = loc i
    rw [hL1]; sr2h2w_l
  · show Function.update μ7 (B + 7) (pl : ℤ) (B + f) = _
    rw [hμ7]
    interval_cases f <;> simp [Function.update_apply]
  · show Function.update μ7 (B + 7) (pl : ℤ) x = _
    rw [hμ7]; simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

set_option maxHeartbeats 4000000 in
/-- **One record write**: the shifted key, then the store tail. -/
theorem sr2h2w_wr_runs {loc μc : ℕ → ℤ} {J INC_SH INC_POOL REC r cnt t jj vv col pl sh W : ℕ}
    {dk : ℤ}
    (h1 : loc 1 = J) (h5 : loc 5 = INC_SH) (h6 : loc 6 = INC_POOL) (h10 : loc 10 = W)
    (h11 : loc 11 = REC) (h12 : loc 12 = r)
    (h14 : loc 14 = cnt) (h15 : loc 15 = t) (h16 : loc 16 = jj) (h17 : loc 17 = vv)
    (h18 : loc 18 = col) (h19 : loc 19 = dk)
    (hshm : μc (INC_SH + t) = sh) (hss : INC_SH + t < lim.space)
    (hpl : μc (INC_POOL + t) = pl) (hps : INC_POOL + t < lim.space)
    (hpo : INC_POOL + t < REC + 8 * cnt ∨ REC + 8 * cnt + 8 ≤ INC_POOL + t)
    (hsp : REC + 8 * cnt + 8 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hc : (100 : ℤ) ≤ lim.word) (hrj : r * J + jj ≤ lim.space)
    (hdk : 0 ≤ dk ∧ dk < W) (hsh : sh < W) (hW : 2 * (W : ℤ) ≤ lim.word)
    (hw : |(jj : ℤ)| ≤ lim.word ∧ |(vv : ℤ)| ≤ lim.word ∧
      |(col : ℤ)| ≤ lim.word ∧ |(pl : ℤ)| ≤ lim.word) :
    sr2h2wRecWr.Runs lim ⟨loc, μc⟩ fun σ' => (∀ i < 14, σ'.loc i = loc i) ∧
      σ'.loc 14 = cnt + 1 ∧
      (∀ f < 8, σ'.mem (REC + 8 * cnt + f) =
        [((r * J + jj : ℕ) : ℤ), jj, 0, if dk + sh < W then dk + sh else dk + sh - W, vv, col,
          dk, pl].getD f 0) ∧
      ∀ x, (x < REC + 8 * cnt ∨ REC + 8 * cnt + 8 ≤ x) → σ'.mem x = μc x := by
  obtain ⟨w1, w3, w4, w6⟩ := hw
  have hdkw : |dk| ≤ lim.word := by rw [abs_le]; constructor <;> omega
  have hsw' : |dk + sh| ≤ lim.word := by rw [abs_le]; constructor <;> omega
  unfold sr2h2wRecWr
  refine Stmt.Runs.seq (sr2lkrt_rset (dk + sh) (sr2lkrt_gadd (sr2lkrt_gv h19)
    (sr2lkrt_gM (sr2lkrt_gadd (sr2lkrt_gv h5) (sr2lkrt_gv h15) (z := ((INC_SH + t : ℕ) : ℤ))
      (by push_cast; ring) (sr2h2w_abs hss.le hsw)) hss hshm) rfl hsw') ?_)
  set L1 := Function.update loc 20 (dk + sh) with hL1
  have l : ∀ i, i ≠ 20 → L1 i = loc i := fun i hi => by rw [hL1]; sr2h2w_l
  have l20 : L1 20 = dk + sh := by rw [hL1]; sr2h2w_l
  have hst := fun (L : ℕ → ℤ) (hL : ∀ i, i ≠ 20 → L i = loc i) (key : ℤ) (hk : L 20 = key)
      (hkw : |key| ≤ lim.word) =>
    sr2h2w_st_runs (μc := μc) (key := key) ((hL 1 (by omega)).trans h1)
      ((hL 6 (by omega)).trans h6) ((hL 11 (by omega)).trans h11) ((hL 12 (by omega)).trans h12)
      ((hL 14 (by omega)).trans h14) ((hL 15 (by omega)).trans h15)
      ((hL 16 (by omega)).trans h16) ((hL 17 (by omega)).trans h17)
      ((hL 18 (by omega)).trans h18) ((hL 19 (by omega)).trans h19) hk hpl hps hpo hsp hsw hc hrj
      ⟨w1, hkw, w3, w4, hdkw, w6⟩
  have post : ∀ (L : ℕ → ℤ) (hL : ∀ i, i ≠ 20 → L i = loc i) (σ' : State),
      ((∀ i < 14, σ'.loc i = L i) ∧ σ'.loc 14 = cnt + 1 ∧
        (∀ f < 8, σ'.mem (REC + 8 * cnt + f) =
          [((r * J + jj : ℕ) : ℤ), jj, 0, if dk + sh < W then dk + sh else dk + sh - W, vv, col,
            dk, pl].getD f 0) ∧
        ∀ x, (x < REC + 8 * cnt ∨ REC + 8 * cnt + 8 ≤ x) → σ'.mem x = μc x) →
      (∀ i < 14, σ'.loc i = loc i) ∧ σ'.loc 14 = cnt + 1 ∧
        (∀ f < 8, σ'.mem (REC + 8 * cnt + f) =
          [((r * J + jj : ℕ) : ℤ), jj, 0, if dk + sh < W then dk + sh else dk + sh - W, vv, col,
            dk, pl].getD f 0) ∧
        ∀ x, (x < REC + 8 * cnt ∨ REC + 8 * cnt + 8 ≤ x) → σ'.mem x = μc x :=
    fun L hL σ' ⟨a, b, c, e⟩ => ⟨fun i hi => (a i hi).trans (hL i (by omega)), b, c, e⟩
  have hsafe : (v 20 <' v 10).Safe lim ⟨L1, μc⟩ := ⟨trivial, trivial⟩
  by_cases hlt : dk + sh < W
  · refine Stmt.Runs.seq (Stmt.Runs.ite_pos ⟨trivial, ?_⟩ (by
      show L1 20 < L1 10; rw [l20, l 10 (by omega), h10]; exact hlt) hsafe)
    show sr2h2wRecSt.Runs lim ⟨L1, μc⟩ _
    have := hst L1 l (dk + sh) l20 hsw'
    refine ⟨this.1, ?_⟩
    exact post L1 l _ (by simpa only [if_pos hlt] using this.2)
  · have hk : |dk + sh - W| ≤ lim.word := by rw [abs_le]; constructor <;> omega
    refine Stmt.Runs.seq (Stmt.Runs.ite_neg (sr2lkrt_rset (dk + sh - W) (sr2lkrt_gsub
      (sr2lkrt_gv l20) (sr2lkrt_gv ((l 10 (by omega)).trans h10)) rfl hk) ?_) (by
      show ¬ L1 20 < L1 10; rw [l20, l 10 (by omega), h10]; exact hlt) hsafe)
    set L2 := Function.update L1 20 (dk + sh - W) with hL2
    have l2 : ∀ i, i ≠ 20 → L2 i = loc i := fun i hi => by rw [hL2]; sr2h2w_l; exact l i hi
    have l22 : L2 20 = dk + sh - W := by rw [hL2]; sr2h2w_l
    have := hst L2 l2 _ l22 hk
    refine ⟨this.1, ?_⟩
    exact post L2 l2 _ (by simpa only [if_neg hlt] using this.2)

theorem sr2h2w_mono_top {f : ℕ → ℕ} {N : ℕ} (h : ∀ c < N, f c ≤ f (c + 1)) :
    ∀ c ≤ N, f c ≤ f N := by
  intro c hc
  induction' hk : N - c with k ih generalizing c
  · have : c = N := by omega
    rw [this]
  · exact (h c (by omega)).trans (ih (c + 1) (by omega) (by omega))

/-- The record rows written so far: rows of `l` at `REC`, and `μ` elsewhere. -/
def sr2h2wRecMem (μ μc : ℕ → ℤ) (REC : ℕ) (l : List (List ℤ)) : Prop :=
  (∀ i < l.length, ∀ f < 8, μc (REC + 8 * i + f) = (l.getD i []).getD f 0) ∧
    ∀ x, x < REC ∨ REC + 8 * l.length ≤ x → μc x = μ x

theorem sr2h2w_recA_l {loc : ℕ → ℤ} {R J INC_OFF INC_J INC_D INC_SH INC_POOL COLS DON n W REC : ℕ}
    (hl : ∀ i < 12, loc i =
      (sr2h2wRecA R J INC_OFF INC_J INC_D INC_SH INC_POOL COLS DON n W REC).getD i 0) :
    loc 0 = R ∧ loc 1 = J ∧ loc 2 = INC_OFF ∧ loc 3 = INC_J ∧ loc 4 = INC_D ∧ loc 5 = INC_SH ∧
      loc 6 = INC_POOL ∧ loc 7 = COLS ∧ loc 8 = DON ∧ loc 9 = n ∧ loc 10 = W ∧ loc 11 = REC := by
  refine ⟨hl 0 (by norm_num), hl 1 (by norm_num), hl 2 (by norm_num), hl 3 (by norm_num),
    hl 4 (by norm_num), hl 5 (by norm_num), hl 6 (by norm_num), hl 7 (by norm_num),
    hl 8 (by norm_num), hl 9 (by norm_num), hl 10 (by norm_num), hl 11 (by norm_num)⟩


set_option maxHeartbeats 4000000 in
/-- The branch of one incidence. -/
theorem sr2h2w_rd_tail {μ μc : ℕ → ℤ} {REC : ℕ} {D : Sr2h2wRD} {r u : ℕ} {loc L : ℕ → ℤ}
    {J INC_SH INC_POOL W : ℕ}
    (hJ : D.J = J) (hWW : D.W = W)
    (h1 : L 1 = J) (h5 : L 5 = INC_SH) (h6 : L 6 = INC_POOL) (h10 : L 10 = W)
    (h11 : L 11 = REC) (h12 : L 12 = r) (h14 : L 14 = (D.pre r u).length)
    (h15 : L 15 = (D.off r + u : ℕ)) (h16 : L 16 = D.jj (D.off r + u))
    (h17 : L 17 = D.vv (D.off r + u)) (h18 : L 18 = D.col (D.jj (D.off r + u)))
    (h19 : L 19 = D.dk (D.off r + u)) (hL : ∀ i < 14, L i = loc i)
    (hshm : μc (INC_SH + (D.off r + u)) = D.sh (D.off r + u))
    (hss : INC_SH + (D.off r + u) < lim.space)
    (hpl : μc (INC_POOL + (D.off r + u)) = D.pl (D.off r + u))
    (hps : INC_POOL + (D.off r + u) < lim.space)
    (hpo : INC_POOL + (D.off r + u) < REC ∨ REC + 8 * (D.pre r (u + 1)).length ≤
      INC_POOL + (D.off r + u))
    (hsp : REC + 8 * (D.pre r (u + 1)).length ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hc : (100 : ℤ) ≤ lim.word) (hrj : r * J + D.jj (D.off r + u) ≤ lim.space)
    (hdk : 0 ≤ D.dk (D.off r + u) → D.dk (D.off r + u) < W) (hsh : D.sh (D.off r + u) < W)
    (hW : 2 * (W : ℤ) ≤ lim.word)
    (hw : |(D.jj (D.off r + u) : ℤ)| ≤ lim.word ∧ |(D.vv (D.off r + u) : ℤ)| ≤ lim.word ∧
      |(D.col (D.jj (D.off r + u)) : ℤ)| ≤ lim.word ∧ |(D.pl (D.off r + u) : ℤ)| ≤ lim.word)
    (hm : sr2h2wRecMem μ μc REC (D.pre r u)) :
    (Stmt.ite (v 19 <' k 0) .skip sr2h2wRecWr).Runs lim ⟨L, μc⟩ fun σ' =>
      (∀ i < 14, σ'.loc i = loc i) ∧
      σ'.loc 14 = (D.pre r (u + 1)).length ∧ sr2h2wRecMem μ σ'.mem REC (D.pre r (u + 1)) := by
  have hps1 := D.pre_succ r u
  have hsafe : (v 19 <' k 0).Safe lim ⟨L, μc⟩ := ⟨trivial, by simp [Expr.Safe]; omega⟩
  by_cases hneg : D.dk (D.off r + u) < 0
  · have e0 : D.recsOf r (D.off r + u) = [] := by unfold Sr2h2wRD.recsOf; rw [if_neg (by omega)]
    rw [e0, List.append_nil] at hps1
    refine Stmt.Runs.ite_pos ⟨trivial, ?_⟩ (by
      show L 19 < (0 : ℤ); rw [h19]; exact hneg) hsafe
    refine ⟨hL, ?_, ?_⟩
    · show L 14 = _; rw [h14, hps1]
    · rw [hps1]; exact hm
  · push_neg at hneg
    have e0 : D.recsOf r (D.off r + u) = [D.row r (D.off r + u)] := by
      unfold Sr2h2wRD.recsOf; rw [if_pos hneg]
    rw [e0] at hps1
    have hl1 : (D.pre r (u + 1)).length = (D.pre r u).length + 1 := by
      rw [hps1, List.length_append, List.length_singleton]
    rw [hl1] at hsp hpo
    refine Stmt.Runs.ite_neg ?_ (by
      show ¬ L 19 < (0 : ℤ); rw [h19]; exact not_lt.2 hneg) hsafe
    have hr := sr2h2w_wr_runs (lim := lim) (μc := μc) h1 h5 h6 h10 h11 h12 h14 h15 h16 h17 h18
      h19 hshm hss hpl hps (by omega) (by omega) hsw hc hrj ⟨hneg, hdk hneg⟩ hsh hW hw
    refine ⟨hr.1, ?_⟩
    obtain ⟨a, b, c, e⟩ := hr.2
    refine ⟨fun i hi => (a i hi).trans (hL i hi), by rw [b, hl1]; push_cast; ring, ?_, ?_⟩
    · intro i hi f hf
      rw [hps1, List.length_append, List.length_singleton] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [e _ (Or.inl (by omega)), hm.1 i hi f hf, hps1, List.getD_append _ _ _ _ hi]
      · have eg : (D.pre r u ++ [D.row r (D.off r + u)]).getD (D.pre r u).length [] =
            D.row r (D.off r + u) := by simp
        rw [c f hf, hps1, eg]
        simp only [Sr2h2wRD.row, Sr2h2wRD.key, hJ, hWW]
    · intro x hx
      rw [hl1] at hx
      rw [e x (by omega)]
      exact hm.2 x (by omega)

set_option maxHeartbeats 8000000 in
/-- **One incidence** `t = off r + u`: reads, and the record if the donor cell is nonempty. -/
theorem sr2h2w_rd_runs {μ : ℕ → ℤ} {R INC_OFF INC_J INC_D INC_SH INC_POOL COLS DON n REC : ℕ}
    {D : Sr2h2wRD} (hin : Sr2h2wRecIn lim μ R INC_OFF INC_J INC_D INC_SH INC_POOL COLS DON n REC D)
    {loc μc : ℕ → ℤ}
    (hl : ∀ i < 12, loc i =
      (sr2h2wRecA R D.J INC_OFF INC_J INC_D INC_SH INC_POOL COLS DON n D.W REC).getD i 0)
    {r u : ℕ} (hr : r < R) (hu : u < D.off (r + 1) - D.off r) (h12 : loc 12 = r)
    (h13 : loc 13 = u) (h14 : loc 14 = (D.pre r u).length)
    (hm : sr2h2wRecMem μ μc REC (D.pre r u)) :
    sr2h2wRecRd.Runs lim ⟨loc, μc⟩ fun σ' => (∀ i < 14, σ'.loc i = loc i) ∧
      σ'.loc 14 = (D.pre r (u + 1)).length ∧ sr2h2wRecMem μ σ'.mem REC (D.pre r (u + 1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := sr2h2w_recA_l hl
  have hsw := hin.hsw
  have hc := hin.hc
  obtain ⟨hW0, hW⟩ := hin.hW
  have hlen1 := D.pre_len_le (R := R) hr (show u + 1 ≤ _ by omega)
  have hlen0 := D.pre_len_le (R := R) hr hu.le
  have hNL := hin.hsp
  set NL := (D.recs R).length with hNLd
  set cnt := (D.pre r u).length with hcnt
  have hrd : ∀ x, ((∃ r ≤ R, x = INC_OFF + r) ∨ (∃ t < D.off R, x = INC_J + t ∨ x = INC_D + t ∨
      x = INC_SH + t ∨ x = INC_POOL + t) ∨ (∃ j < D.J, x = COLS + j) ∨
      (∃ v < n, ∃ j < n, x = DON + v * n + j)) →
      μc x = μ x ∧ x < lim.space ∧ (x < REC ∨ REC + 8 * NL ≤ x) := by
    intro x hx
    obtain ⟨ho, hs⟩ := hin.hout x hx
    exact ⟨hm.2 x (by omega), hs, ho⟩
  -- the incidence
  have hoffR : D.off (r + 1) ≤ D.off R := sr2h2w_mono_top hin.hmono _ (by omega)
  set t := D.off r + u with ht
  have htR : t < D.off R := by omega
  obtain ⟨ej, ev, esh, epl, hjj, hvv, hsh, hplw⟩ := hin.hinc r hr u hu
  rw [← ht] at ej ev esh epl hjj hvv hsh hplw
  obtain ⟨ecol, hcol⟩ := hin.hcol _ hjj
  obtain ⟨edon, hdonW⟩ := hin.hdon _ hvv _ hcol
  obtain ⟨m1, s1, -⟩ := hrd (INC_OFF + r) (Or.inl ⟨r, hr.le, rfl⟩)
  obtain ⟨m2, s2, -⟩ := hrd (INC_J + t) (Or.inr (Or.inl ⟨t, htR, Or.inl rfl⟩))
  obtain ⟨m3, s3, -⟩ := hrd (INC_D + t) (Or.inr (Or.inl ⟨t, htR, Or.inr (Or.inl rfl)⟩))
  obtain ⟨m4, s4, -⟩ := hrd (INC_SH + t) (Or.inr (Or.inl ⟨t, htR, Or.inr (Or.inr (Or.inl rfl))⟩))
  obtain ⟨m5, s5, o5⟩ := hrd (INC_POOL + t)
    (Or.inr (Or.inl ⟨t, htR, Or.inr (Or.inr (Or.inr rfl))⟩))
  obtain ⟨m6, s6, -⟩ := hrd (COLS + D.jj t) (Or.inr (Or.inr (Or.inl ⟨_, hjj, rfl⟩)))
  obtain ⟨m7, s7, -⟩ := hrd (DON + D.vv t * n + D.col (D.jj t))
    (Or.inr (Or.inr (Or.inr ⟨_, hvv, _, hcol, rfl⟩)))
  have ab := fun a (ha : a ≤ lim.space) => sr2h2w_abs (lim := lim) ha hsw
  have hoff_r : μ (INC_OFF + r) = D.off r := hin.hoff r hr.le
  unfold sr2h2wRecRd
  refine Stmt.Runs.seq (sr2lkrt_rset (t : ℤ) (sr2lkrt_gadd (sr2lkrt_gM (sr2lkrt_gadd
    (sr2lkrt_gv h2) (sr2lkrt_gv h12) (z := ((INC_OFF + r : ℕ) : ℤ)) (by push_cast; ring)
    (ab _ s1.le)) s1 (m1.trans hoff_r)) (sr2lkrt_gv h13) (by rw [ht]; push_cast; ring)
    (ab _ (by omega))) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rset (D.jj t : ℤ) (sr2lkrt_gM (sr2lkrt_gadd
    (sr2lkrt_gv (by sr2h2w_l; exact h3)) (sr2lkrt_gv (z := (t : ℤ)) (by sr2h2w_l)) (z := ((INC_J + t : ℕ) : ℤ))
    (by push_cast; ring) (ab _ s2.le)) s2 (m2.trans ej)) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rset (D.vv t : ℤ) (sr2lkrt_gM (sr2lkrt_gadd
    (sr2lkrt_gv (by sr2h2w_l; exact h4)) (sr2lkrt_gv (z := (t : ℤ)) (by sr2h2w_l)) (z := ((INC_D + t : ℕ) : ℤ))
    (by push_cast; ring) (ab _ s3.le)) s3 (m3.trans ev)) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rset (D.col (D.jj t) : ℤ) (sr2lkrt_gM (sr2lkrt_gadd
    (sr2lkrt_gv (by sr2h2w_l; exact h7)) (sr2lkrt_gv (z := (D.jj t : ℤ)) (by sr2h2w_l))
    (z := ((COLS + D.jj t : ℕ) : ℤ)) (by push_cast; ring) (ab _ s6.le)) s6 (m6.trans ecol)) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rset (D.dk t) (sr2lkrt_gM (sr2lkrt_gadd (sr2lkrt_gadd
    (sr2lkrt_gv (by sr2h2w_l; exact h8)) (sr2lkrt_gmul (sr2lkrt_gv (z := (D.vv t : ℤ)) (by sr2h2w_l))
      (sr2lkrt_gv (by sr2h2w_l; exact h9)) (z := ((D.vv t * n : ℕ) : ℤ)) (by push_cast; ring)
      (ab _ (by nlinarith))) (z := ((DON + D.vv t * n : ℕ) : ℤ)) (by push_cast; ring)
      (ab _ (by omega))) (sr2lkrt_gv (z := (D.col (D.jj t) : ℤ)) (by sr2h2w_l))
    (z := ((DON + D.vv t * n + D.col (D.jj t) : ℕ) : ℤ)) (by push_cast; ring) (ab _ s7.le))
    s7 (m7.trans edon)) ?_)
  have hRJ := hin.hRJ
  have hrj : r * D.J + D.jj t ≤ lim.space := by
    have : (r + 1) * D.J ≤ R * D.J := Nat.mul_le_mul_right _ hr
    rw [add_mul] at this; omega
  have hJs : D.J ≤ lim.space := by
    have : 1 * D.J ≤ R * D.J := Nat.mul_le_mul_right _ (by omega)
    omega
  have hvn : D.vv t ≤ D.vv t * n := Nat.le_mul_of_pos_right _ (by omega)
  have hplw0 : (0 : ℤ) ≤ D.pl t := by positivity
  refine sr2h2w_rd_tail (loc := loc) (J := D.J) (INC_SH := INC_SH) (INC_POOL := INC_POOL)
    (W := D.W) rfl rfl
    (by sr2h2w_l; exact h1) (by sr2h2w_l; exact h5) (by sr2h2w_l; exact h6)
    (by sr2h2w_l; exact h10) (by sr2h2w_l; exact h11) (by sr2h2w_l; exact h12)
    (by sr2h2w_l; exact h14) (by sr2h2w_l; rfl) (by sr2h2w_l; rfl) (by sr2h2w_l; rfl)
    (by sr2h2w_l; rfl) (by sr2h2w_l; rfl) (fun i hi => by sr2h2w_l) (m4.trans esh) s4 (m5.trans epl) s5
    (by omega) (by omega) hsw hc hrj hdonW hsh hW
    ⟨show |(D.jj t : ℤ)| ≤ lim.word from ab _ (by omega),
      show |(D.vv t : ℤ)| ≤ lim.word from ab _ (by omega),
      show |(D.col (D.jj t) : ℤ)| ≤ lim.word from ab _ (by omega),
      show |(D.pl t : ℤ)| ≤ lim.word by rw [abs_le]; constructor <;> omega⟩ hm

theorem sr2h2w_rd_cost : sr2h2wRecRd.blockCost ≤ 130 := by
  simp [sr2h2wRecRd, sr2h2wRecWr, sr2h2wRecSt, Stmt.blockCost, Expr.cost, Cond.cost]

theorem sr2h2w_hi_cost : sr2h2wRecHi.cost ≤ 13 := by
  simp [sr2h2wRecHi, Expr.cost]

theorem sr2h2w_sum_len {f : ℕ → ℕ} {R : ℕ} (h : ∀ r < R, f r ≤ f (r + 1)) :
    ∑ r ∈ Finset.range R, (f (r + 1) - f r) ≤ f R := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ]
    have := ih fun r hr => h r (by omega)
    have := h R (by omega)
    omega

set_option maxHeartbeats 8000000 in
/-- **One row** `r`: the inner loop over its incidences. -/
theorem sr2h2w_row_ends {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {R INC_OFF INC_J INC_D INC_SH INC_POOL COLS DON n REC : ℕ}
    {D : Sr2h2wRD} (hin : Sr2h2wRecIn lim μ R INC_OFF INC_J INC_D INC_SH INC_POOL COLS DON n REC D)
    {loc μc : ℕ → ℤ}
    (hl : ∀ i < 12, loc i =
      (sr2h2wRecA R D.J INC_OFF INC_J INC_D INC_SH INC_POOL COLS DON n D.W REC).getD i 0)
    {r : ℕ} (hr : r < R) (h12 : loc 12 = r) (h14 : loc 14 = (D.pre r 0).length)
    (hm : sr2h2wRecMem μ μc REC (D.pre r 0)) :
    Ends lim P d (Stmt.for 13 sr2h2wRecHi sr2h2wRecRd) ⟨loc, μc⟩
      (150 * (D.off (r + 1) - D.off r) + 20) fun σ' =>
      (∀ i < 12, σ'.loc i =
        (sr2h2wRecA R D.J INC_OFF INC_J INC_D INC_SH INC_POOL COLS DON n D.W REC).getD i 0) ∧
      σ'.loc 12 = r ∧ σ'.loc 14 = (D.pre (r + 1) 0).length ∧
      sr2h2wRecMem μ σ'.mem REC (D.pre (r + 1) 0) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := sr2h2w_recA_l hl
  set len := D.off (r + 1) - D.off r with hlen
  have hmono := hin.hmono r hr
  have hoffR : D.off (r + 1) ≤ D.off R := sr2h2w_mono_top hin.hmono _ (by omega)
  have hoffw := hin.hoffw
  have hsw := hin.hsw
  let I : ℕ → State → Prop := fun u σ => ∃ (L μ' : ℕ → ℤ), σ = ⟨L, μ'⟩ ∧
    (∀ i < 12, L i =
      (sr2h2wRecA R D.J INC_OFF INC_J INC_D INC_SH INC_POOL COLS DON n D.W REC).getD i 0) ∧
    L 12 = r ∧ L 14 = (D.pre r u).length ∧ sr2h2wRecMem μ μ' REC (D.pre r u)
  have hb := sr2h2w_rd_cost
  have hhc := sr2h2w_hi_cost
  refine Ends.forVar I len (fun _ => 130) ?start ?round ?done ?bound
    (by push_cast; omega) ?_
  case start =>
    refine ⟨_, μc, rfl, fun i hi => ?_, ?_, ?_, hm⟩
    · sr2h2w_l; exact hl i hi
    · sr2h2w_l; exact h12
    · sr2h2w_l; exact h14
  case round =>
    rintro u σ hu hc13 ⟨L, μ', rfl, hL, hL12, hL14, hm'⟩
    refine Ends.block ((sr2h2w_rd_runs hin hL hr hu hL12 hc13 hL14 hm').mono ?_) (by omega)
    rintro σ' ⟨a, b, c⟩
    refine ⟨(a 13 (by norm_num)).trans hc13, _, _, rfl, fun i hi => ?_, ?_, ?_, c⟩
    · sr2h2w_l; exact (a i (by omega)).trans (hL i hi)
    · sr2h2w_l; exact (a 12 (by omega)).trans hL12
    · sr2h2w_l; exact b
  case done =>
    rintro σ - ⟨L, μ', rfl, hL, hL12, hL14, hm'⟩
    rw [D.pre_next] at hL14 hm'
    exact ⟨hL, hL12, hL14, hm'⟩
  case bound =>
    rintro u σ hu - ⟨L, μ', rfl, hL, hL12, -, hm'⟩
    obtain ⟨-, -, l2, -⟩ := sr2h2w_recA_l hL
    have hlenu := D.pre_len_le (R := R) hr hu
    obtain ⟨o1, s1⟩ := hin.hout (INC_OFF + r) (Or.inl ⟨r, hr.le, rfl⟩)
    obtain ⟨o2, s2⟩ := hin.hout (INC_OFF + (r + 1)) (Or.inl ⟨r + 1, hr, rfl⟩)
    have m1 : μ' (INC_OFF + r) = D.off r := (hm'.2 _ (by omega)).trans (hin.hoff r hr.le)
    have m2 : μ' (INC_OFF + r + 1) = D.off (r + 1) :=
      (hm'.2 _ (by omega)).trans (hin.hoff (r + 1) hr)
    have ab := fun a (ha : a ≤ lim.space) => sr2h2w_abs (lim := lim) ha hsw
    exact sr2lkrt_gsub (sr2lkrt_gM (sr2lkrt_gadd (sr2lkrt_gadd (sr2lkrt_gv l2) (sr2lkrt_gv hL12)
        (z := ((INC_OFF + r : ℕ) : ℤ)) (by push_cast; ring) (ab _ (by omega)))
        (sr2lkrt_gk (c := 1) (by push_cast; have := hin.hc; omega))
        (z := ((INC_OFF + r + 1 : ℕ) : ℤ)) (by push_cast; ring) (ab _ (by omega))) s2 m2)
      (sr2lkrt_gM (sr2lkrt_gadd (sr2lkrt_gv l2) (sr2lkrt_gv hL12) (z := ((INC_OFF + r : ℕ) : ℤ))
        (by push_cast; ring) (ab _ (by omega))) s1 m1)
      (by rw [hlen, Nat.cast_sub hmono]) (ab _ (by omega))
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    nlinarith

theorem sr2h2w_recs_seg {μ' : ℕ → ℤ} {REC : ℕ} {l : List (List ℤ)} (hl8 : ∀ x ∈ l, x.length = 8)
    (h : ∀ i < l.length, ∀ f < 8, μ' (REC + 8 * i + f) = (l.getD i []).getD f 0) :
    Seg μ' REC l.flatten := by
  have e : (List.range l.length).map (fun c => l.getD c (List.replicate 8 0)) = l := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h2, Option.getD_some]
  have hF : ∀ c, (l.getD c (List.replicate 8 0)).length = 8 := by
    intro c
    by_cases hc : c < l.length
    · rw [List.getD_eq_getElem _ _ hc]; exact hl8 _ (List.getElem_mem hc)
    · rw [List.getD_eq_default _ _ (by omega)]; simp
  have := sr2lkrt_seg_rows (μ := μ') (a := REC) (fun c => l.getD c (List.replicate 8 0)) hF
    l.length (fun c hc f hf => by
      rw [h c hc f hf, List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ hc])
  rwa [e] at this

set_option maxHeartbeats 8000000 in
/-- **The donor records.** -/
theorem sr2h2wRec_meets {P : Program} {p d : ℕ} (hp : P[p]? = some sr2h2wRecBody) {μ : ℕ → ℤ}
    {R INC_OFF INC_J INC_D INC_SH INC_POOL COLS DON n REC : ℕ}
    {D : Sr2h2wRD} (hin : Sr2h2wRecIn lim μ R INC_OFF INC_J INC_D INC_SH INC_POOL COLS DON n REC D) :
    Meets lim P p d (sr2h2wRecA R D.J INC_OFF INC_J INC_D INC_SH INC_POOL COLS DON n D.W REC) μ
      (sr2h2wRecT R (D.off R)) fun r μ' =>
      r = ((D.recs R).length : ℤ) ∧ Seg μ' REC (D.recs R).flatten ∧
        ∀ x, x < REC ∨ REC + 8 * (D.recs R).length ≤ x → μ' x = μ x := by
  refine Meets.of_body hp ?_
  have hsw := hin.hsw
  have hc := hin.hc
  have hoffw := hin.hoffw
  set A := sr2h2wRecA R D.J INC_OFF INC_J INC_D INC_SH INC_POOL COLS DON n D.W REC with hA
  have hfA : ∀ i < 12, frame A i = A.getD i 0 := fun i _ => rfl
  let I : ℕ → State → Prop := fun r σ => ∃ (L μ' : ℕ → ℤ), σ = ⟨L, μ'⟩ ∧
    (∀ i < 12, L i = A.getD i 0) ∧ L 14 = (D.pre r 0).length ∧ sr2h2wRecMem μ μ' REC (D.pre r 0)
  have hR : (R : ℤ) ≤ lim.word := by
    have := hin.hsp
    obtain ⟨ho, hs⟩ := hin.hout (INC_OFF + R) (Or.inl ⟨R, le_rfl, rfl⟩)
    have : ((R : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show R ≤ lim.space by omega)
    omega
  have hsum := sr2h2w_sum_len hin.hmono
  unfold sr2h2wRecBody
  refine Ends.setThen ?_ (by simp [Expr.Safe]; omega) (by simp [Expr.cost, sr2h2wRecT])
  refine Ends.next (150 * D.off R + 28 * R + 6)
    (Ends.forVar I R (fun r => 150 * (D.off (r + 1) - D.off r) + 20) ?start ?round ?done ?bound
      hR ?time) (by simp [Expr.cost, sr2h2wRecT]; omega)
  case start =>
    refine ⟨_, μ, rfl, fun i hi => ?_, ?_, ⟨fun i hi => ?_, fun _ _ => rfl⟩⟩
    · sr2h2w_l; rfl
    · sr2h2w_l; simp [Sr2h2wRD.pre, Sr2h2wRD.rowRecs]
    · simp [Sr2h2wRD.pre, Sr2h2wRD.rowRecs] at hi
  case round =>
    rintro r σ hr hc12 ⟨L, μ', rfl, hL, hL14, hm⟩
    refine (sr2h2w_row_ends hin hL hr hc12 hL14 hm).mono le_rfl ?_
    rintro σ' ⟨a, b, c, e⟩
    refine ⟨b, _, _, rfl, fun i hi => ?_, ?_, e⟩
    · sr2h2w_l; exact a i hi
    · sr2h2w_l; exact c
  case done =>
    rintro σ - ⟨L, μ', rfl, hL, hL14, hm⟩
    refine Ends.setLast ⟨?_, ?_, ?_⟩ (by simp [Expr.Safe]) (by simp [Expr.cost, sr2h2wRecT]; omega)
    · simp [Expr.val, hL14, Sr2h2wRD.recs]
    · exact sr2h2w_recs_seg D.recs_rows hm.1
    · exact hm.2
  case bound =>
    rintro r σ - - ⟨L, μ', rfl, hL, -⟩
    exact ⟨trivial, by show L 0 = _; exact (sr2h2w_recA_l hL).1⟩
  case time =>
    simp only [Expr.cost, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul, ← Finset.mul_sum]
    omega

end blk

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
# Hub planner, piece materializer: gather and scatter loops for the maps (`ModSr2Hub2PlanWMpL`)

Prefix `sr2h2wMp`. Two one-cell-per-round loops (counter local `4`):
* `sr2h2wGx_meets`: the gather `sr2lkrtGatherBody` (`DST[i] := SRC[IDX[i]]`) with general
  disjointness (the sources may lie above `DST`);
* `sr2h2wIv_meets`: the scatter `sr2h2wIvBody` `[n, DST, SRC, _]`: `DST[SRC[i]] := i`, for
  pairwise distinct `SRC[i]`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Args `[n, DST, SRC, _]`: `DST[SRC[i]] := i`. -/
def sr2h2wIvBody : Stmt :=
  Stmt.for 4 (v 0) (.store (v 1 +' M (v 2 +' v 4)) (v 4)) ;;
  .set 0 (k 0)

section specs

variable {lim : Limits} {P : Program} {p d : ℕ}

/-- **Gather** `DST[i] := SRC[IDX[i]]`, sources anywhere outside `[DST, DST + n)`. -/
theorem sr2h2wGx_meets (hp : P[p]? = some sr2lkrtGatherBody) {μ : ℕ → ℤ} {n DST SRC IDX : ℕ}
    (idx : ℕ → ℕ) (hsp : DST + n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hrd : ∀ i < n, μ (IDX + i) = (idx i : ℤ) ∧ (IDX + i < DST ∨ DST + n ≤ IDX + i) ∧
      IDX + i < lim.space ∧
      (SRC + idx i < DST ∨ DST + n ≤ SRC + idx i) ∧ SRC + idx i < lim.space) :
    Meets lim P p d [(n : ℤ), (DST : ℤ), (SRC : ℤ), (IDX : ℤ)] μ (sr2lkrtLoopT n) fun r μ' =>
      r = 0 ∧ (∀ i < n, μ' (DST + i) = μ (SRC + idx i)) ∧
        ∀ x, x < DST ∨ DST + n ≤ x → μ' x = μ x := by
  refine Meets.of_body hp ?_
  have hn := sr2h2w_nw hsp hsw
  refine sr2lkrt_loop1 (A := [(n : ℤ), (DST : ℤ), (SRC : ℤ), (IDX : ℤ)])
    (fun i => μ (SRC + idx i)) hn hsp (by simp [Expr.cost]) (by simp [Expr.cost])
    (fun loc μc hl => ?_) (fun loc μc i hi hl h4 => ?_) (fun loc μc i hi hl h4 hfr => ?_)
  · obtain ⟨h0, -⟩ := sr2h2w_l4 hl
    exact ⟨trivial, by simp [Expr.val, h0]⟩
  · obtain ⟨-, h1, -⟩ := sr2h2w_l4 hl
    exact sr2h2w_ea h1 h4 hi hsp hsw
  · obtain ⟨-, -, h2, h3⟩ := sr2h2w_l4 hl
    obtain ⟨hix, hd1, hs1, hd2, hs2⟩ := hrd i hi
    have gI : (M (v 3 +' v 4)).Gives lim ⟨loc, μc⟩ (idx i : ℤ) :=
      sr2lkrt_gM (sr2lkrt_gadd (sr2lkrt_gv h3) (sr2lkrt_gv h4) (z := ((IDX + i : ℕ) : ℤ))
        (by push_cast; ring) (sr2h2w_abs hs1.le hsw)) hs1 ((hfr _ (by omega)).trans hix)
    exact sr2lkrt_gM (sr2lkrt_gadd (sr2lkrt_gv h2) gI (z := ((SRC + idx i : ℕ) : ℤ))
      (by push_cast; ring) (sr2h2w_abs hs2.le hsw)) hs2 (hfr _ (by omega))

/-- **Scatter** `DST[SRC[i]] := i` for pairwise distinct `src i < K`. Writes only the cells
`DST + src i`. -/
theorem sr2h2wIv_meets (hp : P[p]? = some sr2h2wIvBody) {μ : ℕ → ℤ} {n DST SRC K : ℕ} {b : ℤ}
    (src : ℕ → ℕ) (hsp : DST + K ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hn : (n : ℤ) ≤ lim.word)
    (hrd : ∀ i < n, μ (SRC + i) = (src i : ℤ) ∧ src i < K ∧
      (SRC + i < DST ∨ DST + K ≤ SRC + i) ∧ SRC + i < lim.space)
    (hinj : ∀ i < n, ∀ i' < n, src i = src i' → i = i') :
    Meets lim P p d [(n : ℤ), (DST : ℤ), (SRC : ℤ), b] μ (sr2lkrtLoopT n) fun r μ' =>
      r = 0 ∧ (∀ i < n, μ' (DST + src i) = (i : ℤ)) ∧
        ∀ x, (∀ i < n, x ≠ DST + src i) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  have hw0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg n) hn
  let A : List ℤ := [(n : ℤ), (DST : ℤ), (SRC : ℤ), b]
  let I : ℕ → State → Prop := fun i σ => ∃ (loc μc : ℕ → ℤ), σ = ⟨loc, μc⟩ ∧
    (∀ t < 4, loc t = A.getD t 0) ∧ (∀ i' < i, μc (DST + src i') = i') ∧
    (∀ x, (∀ i' < i, x ≠ DST + src i') → μc x = μ x)
  unfold sr2h2wIvBody
  refine Ends.next (29 * n + 6)
    (Ends.forVar I n (fun _ => 21) ?start ?round ?done ?bound hn
      (by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]; omega))
    (by unfold sr2lkrtLoopT; omega)
  case start =>
    refine ⟨_, μ, rfl, fun t ht => ?_, fun i' hi' => absurd hi' (by omega), fun _ _ => rfl⟩
    simp only [Function.update_apply]
    rw [if_neg (by omega)]; rfl
  case bound =>
    rintro i σ - - ⟨loc, μc, rfl, hl, -⟩
    obtain ⟨h0, -⟩ := sr2h2w_l4 hl
    exact ⟨trivial, by simp [Expr.val, h0]⟩
  case done =>
    rintro σ - ⟨loc, μc, rfl, hl, hw, hfr⟩
    exact Ends.setLast ⟨by simp [Expr.val], hw, hfr⟩ (by simp [Expr.Safe]; omega)
      (by simp [Expr.cost, sr2lkrtLoopT]; omega)
  case round =>
    rintro i σ hi h4 ⟨loc, μc, rfl, hl, hw, hfr⟩
    replace h4 : loc 4 = i := h4
    obtain ⟨-, h1, h2, -⟩ := sr2h2w_l4 hl
    obtain ⟨hs, hK, hd, hsl⟩ := hrd i hi
    have hne : ∀ i' < i, SRC + i ≠ DST + src i' := fun i' hi' => by
      have := (hrd i' (by omega)).2.1; omega
    have gS : (M (v 2 +' v 4)).Gives lim ⟨loc, μc⟩ (src i : ℤ) :=
      sr2lkrt_gM (sr2lkrt_gadd (sr2lkrt_gv h2) (sr2lkrt_gv h4) (z := ((SRC + i : ℕ) : ℤ))
        (by push_cast; ring) (sr2h2w_abs hsl.le hsw)) hsl ((hfr _ hne).trans hs)
    have gA : (v 1 +' M (v 2 +' v 4)).Gives lim ⟨loc, μc⟩ ((DST + src i : ℕ) : ℤ) :=
      sr2lkrt_gadd (sr2lkrt_gv h1) gS (by push_cast; ring) (sr2h2w_abs (by omega) hsw)
    have gV : (v 4).Gives lim ⟨loc, μc⟩ (i : ℤ) := sr2lkrt_gv h4
    refine Ends.block (sr2lkrt_rstore (DST + src i) (i : ℤ) gA gV (by omega) ?_)
      (by simp [Stmt.blockCost, Expr.cost])
    refine ⟨h4, _, _, rfl, fun t ht => ?_, fun i' hi' => ?_, fun x hx => ?_⟩
    · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact hl t ht
    · simp only [Function.update_apply]
      by_cases h : i' = i
      · subst h; simp
      · have : DST + src i' ≠ DST + src i := fun e =>
          h (hinj i' (by omega) i hi (by omega))
        rw [if_neg this]; exact hw i' (by omega)
    · simp only [Function.update_apply]
      rw [if_neg (hx i (by omega))]; exact hfr x fun i' hi' => hx i' (by omega)

end specs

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
# Hub planner, piece materializer: the `T` and `MASK` rows (`ModSr2Hub2PlanWMpR`)

Prefix `sr2h2wMp`. The row loop of `sr2h2wMaps_meets` (locals of `sr2h2wMpBody`: `1` I, `2` J,
`6` COLS, `7` TROOT, `8` TMASK, `10` SN, `12` TT, `13` MK = TT + J·I, `14` j, `15` call
results, `16` COLS[j]). For `j < J`:

    c := COLS[j] ; TT[j·I + ·] := gather(TROOT + c, SN) ; MK[j·I + ·] := mask(TMASK + c, SN)

with `SN[i] = sl i · n`. `sr2h2wMp_loop`: afterwards `TT + j·I + i ↦ TROOT[sl i · n + cl j]` and
`MK + j·I + i ↦ (TMASK[sl i · n + cl j] < 0 ? 0 : 1)` (`Sr2h2wMpRows`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Procedure numbers of the maps procedure. -/
structure Sr2h2wMpProcs where
  sg : ℕ
  sc : ℕ
  cst : ℕ
  iv : ℕ
  gx : ℕ
  msk : ℕ

/-- One row `j` of `T` and `MASK`. -/
def sr2h2wMpRound (q : Sr2h2wMpProcs) : Stmt :=
  .set 16 (M (v 6 +' v 14)) ;;
  .call q.gx [v 1, v 12 +' v 14 *' v 1, v 7 +' v 16, v 10] 15 ;;
  .call q.msk [v 1, v 13 +' v 14 *' v 1, v 8 +' v 16, v 10] 15

/-- Time of one row. -/
def sr2h2wMpB (I : ℕ) : ℕ := 2 * sr2lkrtLoopT I + 40

/-- The locals the row loop reads. -/
def Sr2h2wMpLoc (loc : ℕ → ℤ) (I J COLS TROOT TMASK SN TT : ℕ) : Prop :=
  loc 1 = I ∧ loc 2 = J ∧ loc 6 = COLS ∧ loc 7 = TROOT ∧ loc 8 = TMASK ∧ loc 10 = SN ∧
    loc 12 = TT ∧ loc 13 = ((TT + J * I : ℕ) : ℤ)

/-- Inputs of the row loop (`μ6` the memory at its start). -/
structure Sr2h2wMpLp (lim : Limits) (μ6 : ℕ → ℤ) (I J n COLS TROOT TMASK SN TT : ℕ)
    (sl cl : ℕ → ℕ) : Prop where
  hsn : ∀ i < I, μ6 (SN + i) = ((sl i * n : ℕ) : ℤ) ∧ sl i < n
  hcol : ∀ j < J, μ6 (COLS + j) = cl j ∧ cl j < n ∧
    (COLS + j < TT ∨ TT + 2 * (J * I) ≤ COLS + j) ∧ COLS + j < lim.space
  hsrc : ∀ a < n * n, (TROOT + a < TT ∨ TT + 2 * (J * I) ≤ TROOT + a) ∧ TROOT + a < lim.space ∧
    (TMASK + a < TT ∨ TT + 2 * (J * I) ≤ TMASK + a) ∧ TMASK + a < lim.space ∧
    |μ6 (TMASK + a)| ≤ lim.word
  hlay : SN + I ≤ TT
  hsp : TT + 2 * (J * I) ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hc : (100 : ℤ) ≤ lim.word
  hJw : (J : ℤ) ≤ lim.word

/-- Rows `j' < j` written; the rest of the memory as at the start. -/
def Sr2h2wMpRows (μ6 μc : ℕ → ℤ) (I J n TROOT TMASK TT : ℕ) (sl cl : ℕ → ℕ) (j : ℕ) : Prop :=
  (∀ j' < j, ∀ i < I, μc (TT + j' * I + i) = μ6 (TROOT + sl i * n + cl j') ∧
    μc (TT + J * I + j' * I + i) = if μ6 (TMASK + sl i * n + cl j') < 0 then 0 else 1) ∧
  ∀ x, (x < TT ∨ TT + j * I ≤ x) → (x < TT + J * I ∨ TT + J * I + j * I ≤ x) → μc x = μ6 x

theorem sr2h2wMp_cell {a b n : ℕ} (ha : a < n) (hb : b < n) : a * n + b < n * n := by
  have : (a + 1) * n ≤ n * n := Nat.mul_le_mul_right _ ha
  rw [add_mul, one_mul] at this; omega

macro "sr2h2wMp_l" : tactic => `(tactic| (simp (disch := (set_option lincert false in omega)) only
  [APSPResearch.Modular.SharedRows.sr2lkrt_upd_ne, APSPResearch.Modular.SharedRows.sr2lkrt_upd_eq]
  <;> assumption))

section loop

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- **One row.** -/
theorem sr2h2wMp_round (q : Sr2h2wMpProcs) (hGx : P[q.gx]? = some sr2lkrtGatherBody)
    (hMk : P[q.msk]? = some sr2h2wMkBody) (hd : d < lim.depth)
    {μ6 μc loc : ℕ → ℤ} {I J n COLS TROOT TMASK SN TT : ℕ} {sl cl : ℕ → ℕ}
    (hlp : Sr2h2wMpLp lim μ6 I J n COLS TROOT TMASK SN TT sl cl)
    (hl : Sr2h2wMpLoc loc I J COLS TROOT TMASK SN TT) {j : ℕ} (hj : j < J) (h14 : loc 14 = j)
    (hm : Sr2h2wMpRows μ6 μc I J n TROOT TMASK TT sl cl j) :
    Ends lim P d (sr2h2wMpRound q) ⟨loc, μc⟩ (sr2h2wMpB I) fun σ' =>
      σ'.loc 14 = j ∧ (∀ t < 14, σ'.loc t = loc t) ∧
        Sr2h2wMpRows μ6 σ'.mem I J n TROOT TMASK TT sl cl (j + 1) := by
  obtain ⟨l1, l2, l6, l7, l8, l10, l12, l13⟩ := hl
  obtain ⟨hrows, hfr⟩ := hm
  have hsw := hlp.hsw
  have hc := hlp.hc
  have hsp := hlp.hsp
  have hlay := hlp.hlay
  obtain ⟨hcj, hcn, hco, hcs⟩ := hlp.hcol j hj
  have hjI : j * I + I ≤ J * I := by
    have : (j + 1) * I ≤ J * I := Nat.mul_le_mul_right _ hj
    rw [add_mul, one_mul] at this; exact this
  have ab := fun a (ha : a ≤ lim.space) => sr2h2w_abs (lim := lim) ha hsw
  have hn0 : 0 < n := by omega
  have hcnn : cl j < n * n := lt_of_lt_of_le hcn (Nat.le_mul_of_pos_left n hn0)
  obtain ⟨-, htr0, -, htm0, -⟩ := hlp.hsrc (cl j) hcnn
  -- c := COLS[j]
  unfold sr2h2wMpRound
  refine Ends.setValThen (cl j : ℤ) ?_
    (sr2lkrt_gM (sr2lkrt_gadd (sr2lkrt_gv l6) (sr2lkrt_gv h14) (z := ((COLS + j : ℕ) : ℤ))
      (by push_cast; ring) (ab _ hcs.le)) hcs ((hfr _ (by omega) (by omega)).trans hcj))
    (by simp [Expr.cost, sr2h2wMpB, sr2lkrtLoopT])
  -- the T row
  have hrd1 : ∀ i < I, μc (SN + i) = (((fun i => sl i * n) i : ℕ) : ℤ) ∧
      (SN + i < TT + j * I ∨ TT + j * I + I ≤ SN + i) ∧ SN + i < lim.space ∧
      (TROOT + cl j + (fun i => sl i * n) i < TT + j * I ∨
        TT + j * I + I ≤ TROOT + cl j + (fun i => sl i * n) i) ∧
      TROOT + cl j + (fun i => sl i * n) i < lim.space := by
    intro i hi
    obtain ⟨hs, hsn⟩ := hlp.hsn i hi
    have hcell := sr2h2wMp_cell hsn hcn
    obtain ⟨o1, o2, -⟩ := hlp.hsrc _ hcell
    have e : TROOT + cl j + sl i * n = TROOT + (sl i * n + cl j) := by ring
    dsimp only
    rw [e]
    exact ⟨(hfr _ (by omega) (by omega)).trans hs, by omega, by omega, by omega, o2⟩
  refine Ends.callThen (sr2h2wGx_meets (d := d + 1) hGx (μ := μc) (n := I) (DST := TT + j * I)
      (SRC := TROOT + cl j) (IDX := SN) (fun i => sl i * n) (by omega) hsw hrd1)
    (fun r1 μ1 ⟨_, hw1, hf1⟩ => ?_)
    (sr2lkrt_argsC (sr2lkrt_gv (by sr2h2wMp_l))
      (sr2lkrt_argsC (sr2lkrt_gadd (z := ((TT + j * I : ℕ) : ℤ)) (sr2lkrt_gv (by sr2h2wMp_l))
        (sr2lkrt_gmul (z := ((j * I : ℕ) : ℤ)) (sr2lkrt_gv (by sr2h2wMp_l))
          (sr2lkrt_gv (by sr2h2wMp_l)) (by push_cast; ring) (ab _ (by omega)))
        (by push_cast; ring) (ab _ (by omega)))
      (sr2lkrt_argsC (sr2lkrt_gadd (z := ((TROOT + cl j : ℕ) : ℤ))
        (sr2lkrt_gv (z := (TROOT : ℤ)) (by sr2h2wMp_l))
        (sr2lkrt_gv (z := ((cl j : ℕ) : ℤ)) (by sr2h2wMp_l)) (by push_cast; ring) (ab _ htr0.le))
      (sr2lkrt_argsC (sr2lkrt_gv (by sr2h2wMp_l)) sr2lkrt_argsN))))
    hd (by simp [Expr.cost, sr2h2wMpB, sr2lkrtLoopT]; omega)
  -- the MASK row
  have hrd2 : ∀ i < I, μ1 (SN + i) = (((fun i => sl i * n) i : ℕ) : ℤ) ∧
      (SN + i < TT + J * I + j * I ∨ TT + J * I + j * I + I ≤ SN + i) ∧ SN + i < lim.space ∧
      (TMASK + cl j + (fun i => sl i * n) i < TT + J * I + j * I ∨
        TT + J * I + j * I + I ≤ TMASK + cl j + (fun i => sl i * n) i) ∧
      TMASK + cl j + (fun i => sl i * n) i < lim.space ∧
      |μ1 (TMASK + cl j + (fun i => sl i * n) i)| ≤ lim.word := by
    intro i hi
    obtain ⟨hs, hsn⟩ := hlp.hsn i hi
    have hcell := sr2h2wMp_cell hsn hcn
    obtain ⟨-, -, o1, o2, o3⟩ := hlp.hsrc _ hcell
    have e : TMASK + cl j + sl i * n = TMASK + (sl i * n + cl j) := by ring
    dsimp only
    refine ⟨(hf1 _ (by omega)).trans ((hfr _ (by omega) (by omega)).trans hs), by omega, by omega,
      by rw [e]; omega, by rw [e]; exact o2, ?_⟩
    rw [e, hf1 _ (by omega), hfr _ (by omega) (by omega)]
    exact o3
  refine Ends.callLast (sr2h2wMk_meets (d := d + 1) hMk (μ := μ1) (n := I)
      (DST := TT + J * I + j * I) (SRC := TMASK + cl j) (IDX := SN) (fun i => sl i * n)
      (by omega) hsw (by omega) hrd2)
    (fun r2 μ2 ⟨_, hw2, hf2⟩ => ?_)
    (sr2lkrt_argsC (sr2lkrt_gv (by sr2h2wMp_l))
      (sr2lkrt_argsC (sr2lkrt_gadd (z := ((TT + J * I + j * I : ℕ) : ℤ))
        (sr2lkrt_gv (by sr2h2wMp_l))
        (sr2lkrt_gmul (z := ((j * I : ℕ) : ℤ)) (sr2lkrt_gv (by sr2h2wMp_l))
          (sr2lkrt_gv (by sr2h2wMp_l)) (by push_cast; ring) (ab _ (by omega)))
        (by push_cast; ring) (ab _ (by omega)))
      (sr2lkrt_argsC (sr2lkrt_gadd (z := ((TMASK + cl j : ℕ) : ℤ))
        (sr2lkrt_gv (z := (TMASK : ℤ)) (by sr2h2wMp_l))
        (sr2lkrt_gv (z := ((cl j : ℕ) : ℤ)) (by sr2h2wMp_l)) (by push_cast; ring) (ab _ htm0.le))
      (sr2lkrt_argsC (sr2lkrt_gv (by sr2h2wMp_l)) sr2lkrt_argsN))))
    hd (by simp [Expr.cost, sr2h2wMpB, sr2lkrtLoopT]; omega)
  -- the post
  refine ⟨by sr2h2wMp_l, fun t ht => by sr2h2wMp_l, fun j' hj' i hi => ?_, fun x hx1 hx2 => ?_⟩
  · dsimp only
    obtain ⟨hs, hsn⟩ := hlp.hsn i hi
    have hcell := sr2h2wMp_cell hsn hcn
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hlt | rfl
    · have hj'I : j' * I + I ≤ j * I := by
        have : (j' + 1) * I ≤ j * I := Nat.mul_le_mul_right _ hlt
        rw [add_mul, one_mul] at this; exact this
      obtain ⟨e1, e2⟩ := hrows j' hlt i hi
      refine ⟨?_, ?_⟩
      · rw [hf2 _ (by omega), hf1 _ (by omega)]; exact e1
      · rw [hf2 _ (by omega), hf1 _ (by omega)]; exact e2
    · obtain ⟨o1, -, o3, -, -⟩ := hlp.hsrc _ hcell
      have e : ∀ B, B + cl j' + sl i * n = B + (sl i * n + cl j') := fun B => by ring
      refine ⟨?_, ?_⟩
      · rw [hf2 _ (by omega), hw1 i hi]
        rw [e, hfr _ (by omega) (by omega), Nat.add_assoc]
      · rw [hw2 i hi]
        rw [e, hf1 _ (by omega), hfr _ (by omega) (by omega), Nat.add_assoc]
  · dsimp only
    have e1 : (j + 1) * I = j * I + I := by ring
    rw [e1] at hx1 hx2
    rw [hf2 _ (by omega), hf1 _ (by omega)]
    exact hfr x (by omega) (by omega)

set_option maxHeartbeats 2000000 in
/-- **The row loop.** -/
theorem sr2h2wMp_loop (q : Sr2h2wMpProcs) (hGx : P[q.gx]? = some sr2lkrtGatherBody)
    (hMk : P[q.msk]? = some sr2h2wMkBody) (hd : d < lim.depth)
    {μ6 loc : ℕ → ℤ} {I J n COLS TROOT TMASK SN TT : ℕ} {sl cl : ℕ → ℕ}
    (hlp : Sr2h2wMpLp lim μ6 I J n COLS TROOT TMASK SN TT sl cl)
    (hl : Sr2h2wMpLoc loc I J COLS TROOT TMASK SN TT) :
    Ends lim P d (Stmt.for 14 (v 2) (sr2h2wMpRound q)) ⟨loc, μ6⟩ (J * (sr2h2wMpB I + 8) + 6)
      fun σ' => Sr2h2wMpRows μ6 σ'.mem I J n TROOT TMASK TT sl cl J := by
  have hJ : (J : ℤ) ≤ lim.word := hlp.hJw
  let Iv : ℕ → State → Prop := fun j σ => ∃ (loc' μc : ℕ → ℤ), σ = ⟨loc', μc⟩ ∧
    (∀ t < 14, loc' t = loc t) ∧ Sr2h2wMpRows μ6 μc I J n TROOT TMASK TT sl cl j
  refine Ends.for Iv J (sr2h2wMpB I) ?start ?round ?done ?bound hJ
    (le_of_eq (by simp only [Expr.cost]; ring))
  case start =>
    refine ⟨_, μ6, rfl, fun t ht => sr2lkrt_upd_ne (by omega),
      fun j' hj' => absurd hj' (by omega), fun _ _ _ => rfl⟩
  case bound =>
    rintro j σ - - ⟨loc', μc, rfl, hl', -⟩
    refine ⟨trivial, ?_⟩
    show loc' 2 = J
    rw [hl' 2 (by norm_num)]; exact hl.2.1
  case done =>
    rintro σ - ⟨loc', μc, rfl, -, hm⟩
    exact hm
  case round =>
    rintro j σ hj h14 ⟨loc', μc, rfl, hl', hm⟩
    obtain ⟨l1, l2, l6, l7, l8, l10, l12, l13⟩ := hl
    have hl2 : Sr2h2wMpLoc loc' I J COLS TROOT TMASK SN TT := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hl' _ (by norm_num)] <;> assumption
    refine (sr2h2wMp_round q hGx hMk hd hlp hl2 hj h14 hm).mono le_rfl ?_
    rintro ⟨loc'', μ''⟩ ⟨e14, el, hm'⟩
    refine ⟨e14, _, _, rfl, fun t ht => ?_, hm'⟩
    rw [sr2lkrt_upd_ne (by omega), el t ht, hl' t ht]

end loop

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
# Hub planner, piece materializer: maps, `I_INV`, `T` and `MASK` (`ModSr2Hub2PlanWMp`)

Prefix `sr2h2wMp`. **`sr2h2wMaps_meets`**: one procedure, args
`[R, I, J, n, ROWV, SLAB, COLS, TROOT, TMASK, F]`, contiguous layout from `F`:

| address | size | contents |
|---|---|---|
| `VR = F` | `R` | `ROWV[r]` |
| `IM = F + R` | `I` | `SLAB[i]` |
| `JM = F + R + I` | `J` | `COLS[j]` |
| `SN = F + R + I + J` | `I` | scratch `SLAB[i]·n` |
| `IINV = F + R + 2I + J` | `n` | `i` at `SLAB[i]`, else `−1` |
| `TT = IINV + n` | `J·I` | `TT[j·I + i] = TROOT[SLAB[i]·n + COLS[j]]` |
| `MK = TT + J·I` | `J·I` | `MK[j·I + i] = (TMASK[SLAB[i]·n + COLS[j]] < 0 ? 0 : 1)` |

End `F + R + 2I + J + n + 2·J·I` (`sr2h2wMpEnd`), time `sr2h2wMpT`. Locals: `10` SN, `11` IINV,
`12` TT, `13` MK, `14` j, `15` call results, `16` COLS[j].
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The maps procedure. -/
def sr2h2wMpBody (q : Sr2h2wMpProcs) : Stmt :=
  .set 10 (v 9 +' v 0 +' v 1 +' v 2) ;;
  .set 11 (v 10 +' v 1) ;;
  .set 12 (v 11 +' v 3) ;;
  .set 13 (v 12 +' v 2 *' v 1) ;;
  .call q.sg [v 0, v 9, v 4, k 1] 15 ;;
  .call q.sg [v 1, v 9 +' v 0, v 5, k 1] 15 ;;
  .call q.sg [v 2, v 9 +' v 0 +' v 1, v 6, k 1] 15 ;;
  .call q.sc [v 1, v 10, v 5, v 3] 15 ;;
  .call q.cst [v 3, v 11, k 0, k 1] 15 ;;
  .call q.iv [v 1, v 11, v 5, k 0] 15 ;;
  Stmt.for 14 (v 2) (sr2h2wMpRound q) ;;
  .set 0 (k 0)

/-- End of the maps area. -/
def sr2h2wMpEnd (R I J n F : ℕ) : ℕ := F + R + 2 * I + J + n + 2 * (J * I)

/-- Time of the maps procedure. -/
def sr2h2wMpT (R I J n : ℕ) : ℕ := 200 * (R + I + J + n + J * I) + 500

/-- Inputs of the maps procedure. -/
structure Sr2h2wMpIn (lim : Limits) (μ : ℕ → ℤ) (R I J n ROWV SLAB COLS TROOT TMASK F : ℕ)
    (sl cl : ℕ → ℕ) : Prop where
  hsl : ∀ i < I, μ (SLAB + i) = sl i ∧ sl i < n
  hcl : ∀ j < J, μ (COLS + j) = cl j ∧ cl j < n
  hinj : ∀ i < I, ∀ i' < I, sl i = sl i' → i = i'
  hrow : ∀ r < R, (ROWV + r < F ∨ sr2h2wMpEnd R I J n F ≤ ROWV + r) ∧ ROWV + r < lim.space
  hslab : ∀ i < I, (SLAB + i < F ∨ sr2h2wMpEnd R I J n F ≤ SLAB + i) ∧ SLAB + i < lim.space
  hcols : ∀ j < J, (COLS + j < F ∨ sr2h2wMpEnd R I J n F ≤ COLS + j) ∧ COLS + j < lim.space
  htr : ∀ a < n * n, (TROOT + a < F ∨ sr2h2wMpEnd R I J n F ≤ TROOT + a) ∧ TROOT + a < lim.space
  htm : ∀ a < n * n, (TMASK + a < F ∨ sr2h2wMpEnd R I J n F ≤ TMASK + a) ∧
    TMASK + a < lim.space ∧ |μ (TMASK + a)| ≤ lim.word
  hsp : sr2h2wMpEnd R I J n F ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hc : (100 : ℤ) ≤ lim.word
  hnn : ((n * n : ℕ) : ℤ) ≤ lim.word

/-- What the maps procedure leaves. -/
structure Sr2h2wMpOut (μ μ' : ℕ → ℤ) (R I J n ROWV SLAB COLS TROOT TMASK F : ℕ)
    (sl cl : ℕ → ℕ) (r : ℤ) : Prop where
  hr : r = 0
  hVR : ∀ r < R, μ' (F + r) = μ (ROWV + r)
  hIM : ∀ i < I, μ' (F + R + i) = μ (SLAB + i)
  hJM : ∀ j < J, μ' (F + R + I + j) = μ (COLS + j)
  hII : ∀ i < I, μ' (F + R + 2 * I + J + sl i) = i
  hIIn : ∀ x < n, (∀ i < I, sl i ≠ x) → μ' (F + R + 2 * I + J + x) = -1
  hT : ∀ j < J, ∀ i < I, μ' (F + R + 2 * I + J + n + j * I + i) = μ (TROOT + sl i * n + cl j)
  hMk : ∀ j < J, ∀ i < I, μ' (F + R + 2 * I + J + n + J * I + j * I + i) =
    if μ (TMASK + sl i * n + cl j) < 0 then 0 else 1
  hfr : ∀ x, (x < F ∨ sr2h2wMpEnd R I J n F ≤ x) → μ' x = μ x

macro "sr2h2wMp_tm" : tactic => `(tactic| (simp only [Expr.cost, List.map_cons, List.map_nil,
  List.sum_cons, List.sum_nil, sr2lkrtLoopT, sr2h2wMpT, sr2h2wMpB]; omega))

section main

variable {lim : Limits} {P : Program} {p d : ℕ}

set_option maxHeartbeats 16000000 in
/-- **Maps, `I_INV`, `T` and `MASK`.** -/
theorem sr2h2wMaps_meets (q : Sr2h2wMpProcs) (hp : P[p]? = some (sr2h2wMpBody q))
    (hSg : P[q.sg]? = some sr2h2wSgBody) (hSc : P[q.sc]? = some sr2h2wScBody)
    (hCst : P[q.cst]? = some sr2h2wCstBody) (hIv : P[q.iv]? = some sr2h2wIvBody)
    (hGx : P[q.gx]? = some sr2lkrtGatherBody) (hMk : P[q.msk]? = some sr2h2wMkBody)
    (hd : d < lim.depth) {μ : ℕ → ℤ} {R I J n ROWV SLAB COLS TROOT TMASK F : ℕ}
    {sl cl : ℕ → ℕ} (hin : Sr2h2wMpIn lim μ R I J n ROWV SLAB COLS TROOT TMASK F sl cl) :
    Meets lim P p d [(R : ℤ), (I : ℤ), (J : ℤ), (n : ℤ), (ROWV : ℤ), (SLAB : ℤ), (COLS : ℤ),
        (TROOT : ℤ), (TMASK : ℤ), (F : ℤ)] μ (sr2h2wMpT R I J n) fun r μ' =>
      Sr2h2wMpOut μ μ' R I J n ROWV SLAB COLS TROOT TMASK F sl cl r := by
  have hsp := hin.hsp
  have hsw := hin.hsw
  have hc := hin.hc
  unfold sr2h2wMpEnd at hsp
  obtain ⟨JI, hJI⟩ : ∃ t, J * I = t := ⟨_, rfl⟩
  rw [hJI] at hsp
  have ab := fun a (ha : a ≤ lim.space) => sr2h2w_abs (lim := lim) ha hsw
  have kw : ∀ c : ℕ, c ≤ 1 → ((c : ℕ) : ℤ) ≤ lim.word := fun c hc' => by push_cast; omega
  have hE : sr2h2wMpEnd R I J n F = F + R + 2 * I + J + n + 2 * JI := by
    unfold sr2h2wMpEnd; rw [hJI]
  have hrow := hin.hrow
  have hslab := hin.hslab
  have hcols := hin.hcols
  simp only [hE] at hrow hslab hcols
  refine Meets.of_body hp ?_
  unfold sr2h2wMpBody
  -- addresses
  refine Ends.setValThen ((F + R + I + J : ℕ) : ℤ) ?_
    (sr2lkrt_gadd (z := ((F + R + I + J : ℕ) : ℤ))
      (sr2lkrt_gadd (z := ((F + R + I : ℕ) : ℤ))
        (sr2lkrt_gadd (z := ((F + R : ℕ) : ℤ)) (sr2lkrt_gv (z := (F : ℤ)) (by sr2lkrt_l))
          (sr2lkrt_gv (z := (R : ℤ)) (by sr2lkrt_l)) (by push_cast; ring) (ab _ (by omega)))
        (sr2lkrt_gv (z := (I : ℤ)) (by sr2lkrt_l)) (by push_cast; ring) (ab _ (by omega)))
      (sr2lkrt_gv (z := (J : ℤ)) (by sr2lkrt_l)) (by push_cast; ring) (ab _ (by omega)))
    (by sr2h2wMp_tm)
  refine Ends.setValThen ((F + R + 2 * I + J : ℕ) : ℤ) ?_
    (sr2lkrt_gadd (z := ((F + R + 2 * I + J : ℕ) : ℤ))
      (sr2lkrt_gv (z := ((F + R + I + J : ℕ) : ℤ)) (by sr2lkrt_l))
      (sr2lkrt_gv (z := (I : ℤ)) (by sr2lkrt_l)) (by push_cast; ring) (ab _ (by omega)))
    (by sr2h2wMp_tm)
  refine Ends.setValThen ((F + R + 2 * I + J + n : ℕ) : ℤ) ?_
    (sr2lkrt_gadd (z := ((F + R + 2 * I + J + n : ℕ) : ℤ))
      (sr2lkrt_gv (z := ((F + R + 2 * I + J : ℕ) : ℤ)) (by sr2lkrt_l))
      (sr2lkrt_gv (z := (n : ℤ)) (by sr2lkrt_l)) (by push_cast; ring) (ab _ (by omega)))
    (by sr2h2wMp_tm)
  refine Ends.setValThen ((F + R + 2 * I + J + n + JI : ℕ) : ℤ) ?_
    (sr2lkrt_gadd (z := ((F + R + 2 * I + J + n + JI : ℕ) : ℤ))
      (sr2lkrt_gv (z := ((F + R + 2 * I + J + n : ℕ) : ℤ)) (by sr2lkrt_l))
      (sr2lkrt_gmul (z := ((JI : ℕ) : ℤ)) (sr2lkrt_gv (z := (J : ℤ)) (by sr2lkrt_l))
        (sr2lkrt_gv (z := (I : ℤ)) (by sr2lkrt_l)) (by rw [← hJI]; push_cast; ring)
        (ab _ (by omega)))
      (by push_cast; ring) (ab _ (by omega)))
    (by sr2h2wMp_tm)
  -- VR, IM, JM
  refine Ends.callThen (sr2h2wSg_meets (d := d + 1) hSg (μ := μ) (n := R) (DST := F)
      (SRC := ROWV) (s := 1) (by omega) hsw (fun i hi => by
        rw [one_mul]; obtain ⟨a, b⟩ := hrow i hi; exact ⟨by omega, b⟩))
    (fun r1 μ1 ⟨_, hw1, hf1⟩ => ?_)
    (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
      (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
        (sr2lkrt_argsC (sr2lkrt_gk (c := 1) (kw 1 le_rfl)) sr2lkrt_argsN))))
    hd (by sr2h2wMp_tm)
  refine Ends.callThen (sr2h2wSg_meets (d := d + 1) hSg (μ := μ1) (n := I) (DST := F + R)
      (SRC := SLAB) (s := 1) (by omega) hsw (fun i hi => by
        rw [one_mul]; obtain ⟨a, b⟩ := hslab i hi; exact ⟨by omega, b⟩))
    (fun r2 μ2 ⟨_, hw2, hf2⟩ => ?_)
    (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) (sr2lkrt_argsC
      (sr2lkrt_gadd (z := ((F + R : ℕ) : ℤ)) (sr2lkrt_gv (z := (F : ℤ)) (by sr2lkrt_l))
        (sr2lkrt_gv (z := (R : ℤ)) (by sr2lkrt_l)) (by push_cast; ring) (ab _ (by omega)))
      (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
        (sr2lkrt_argsC (sr2lkrt_gk (c := 1) (kw 1 le_rfl)) sr2lkrt_argsN))))
    hd (by sr2h2wMp_tm)
  refine Ends.callThen (sr2h2wSg_meets (d := d + 1) hSg (μ := μ2) (n := J) (DST := F + R + I)
      (SRC := COLS) (s := 1) (by omega) hsw (fun i hi => by
        rw [one_mul]; obtain ⟨a, b⟩ := hcols i hi; exact ⟨by omega, b⟩))
    (fun r3 μ3 ⟨_, hw3, hf3⟩ => ?_)
    (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) (sr2lkrt_argsC
      (sr2lkrt_gadd (z := ((F + R + I : ℕ) : ℤ))
        (sr2lkrt_gadd (z := ((F + R : ℕ) : ℤ)) (sr2lkrt_gv (z := (F : ℤ)) (by sr2lkrt_l))
          (sr2lkrt_gv (z := (R : ℤ)) (by sr2lkrt_l)) (by push_cast; ring) (ab _ (by omega)))
        (sr2lkrt_gv (z := (I : ℤ)) (by sr2lkrt_l)) (by push_cast; ring) (ab _ (by omega)))
      (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
        (sr2lkrt_argsC (sr2lkrt_gk (c := 1) (kw 1 le_rfl)) sr2lkrt_argsN))))
    hd (by sr2h2wMp_tm)
  -- frames so far: everything below `F + R + I + J` or above
  have e3 : ∀ x, (x < F ∨ F + R + I + J ≤ x) → μ3 x = μ x := fun x hx =>
    (hf3 x (by omega)).trans ((hf2 x (by omega)).trans (hf1 x (by omega)))
  -- SN
  have hslw : ∀ i < I, ((sl i * n : ℕ) : ℤ) ≤ lim.word := fun i hi => by
    have := (hin.hsl i hi).2
    have : sl i * n ≤ n * n := Nat.mul_le_mul_right _ this.le
    have : ((sl i * n : ℕ) : ℤ) ≤ ((n * n : ℕ) : ℤ) := by exact_mod_cast this
    have := hin.hnn; omega
  refine Ends.callThen (sr2h2wSc_meets (d := d + 1) hSc (μ := μ3) (n := I)
      (DST := F + R + I + J) (SRC := SLAB) (c := n) sl (by omega) hsw
      (by have := hin.hnn; have : ((n : ℕ) : ℤ) ≤ ((n * n : ℕ) : ℤ) := by
            exact_mod_cast Nat.le_mul_self n
          omega)
      (fun i hi => by
        obtain ⟨a, b⟩ := hslab i hi
        exact ⟨(e3 _ (by omega)).trans (hin.hsl i hi).1, by omega, b, hslw i hi⟩))
    (fun r4 μ4 ⟨_, hw4, hf4⟩ => ?_)
    (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
      (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
        (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) sr2lkrt_argsN))))
    hd (by sr2h2wMp_tm)
  -- IINV
  refine Ends.callThen (sr2h2wCst_meets (d := d + 1) hCst (μ := μ4) (n := n)
      (DST := F + R + 2 * I + J) (a := ((0 : ℕ) : ℤ)) (b := ((1 : ℕ) : ℤ)) (by omega) hsw
      (by simp; omega) (by simp; omega) (by simp; omega))
    (fun r5 μ5 ⟨_, hw5, hf5⟩ => ?_)
    (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
      (sr2lkrt_argsC (sr2lkrt_gk (c := 0) (kw 0 (by norm_num)))
        (sr2lkrt_argsC (sr2lkrt_gk (c := 1) (kw 1 le_rfl)) sr2lkrt_argsN))))
    hd (by sr2h2wMp_tm)
  have e5 : ∀ x, (x < F ∨ F + R + 2 * I + J + n ≤ x) → μ5 x = μ x := fun x hx =>
    (hf5 x (by omega)).trans ((hf4 x (by omega)).trans (e3 x (by omega)))
  refine Ends.callThen (sr2h2wIv_meets (d := d + 1) hIv (μ := μ5) (n := I)
      (DST := F + R + 2 * I + J) (SRC := SLAB) (K := n) (b := ((0 : ℕ) : ℤ)) sl (by omega) hsw
      (by have : (I : ℤ) ≤ lim.space := by exact_mod_cast (show I ≤ lim.space by omega)
          omega)
      (fun i hi => by
        obtain ⟨a, b⟩ := hslab i hi
        exact ⟨(e5 _ (by omega)).trans (hin.hsl i hi).1, (hin.hsl i hi).2, by omega, b⟩)
      hin.hinj)
    (fun r6 μ6 ⟨_, hw6, hf6⟩ => ?_)
    (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
      (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
        (sr2lkrt_argsC (sr2lkrt_gk (c := 0) (kw 0 (by norm_num))) sr2lkrt_argsN))))
    hd (by sr2h2wMp_tm)
  have hf6' : ∀ x, (x < F + R + 2 * I + J ∨ F + R + 2 * I + J + n ≤ x) → μ6 x = μ5 x :=
    fun x hx => hf6 x fun i hi => by have := (hin.hsl i hi).2; omega
  have e6 : ∀ x, (x < F ∨ F + R + 2 * I + J + n ≤ x) → μ6 x = μ x := fun x hx =>
    (hf6' x (by omega)).trans (e5 x hx)
  -- the rows
  have hlp : Sr2h2wMpLp lim μ6 I J n COLS TROOT TMASK (F + R + I + J) (F + R + 2 * I + J + n)
      sl cl := by
    refine ⟨fun i hi => ?_, fun j hj => ?_, fun a ha => ?_, by omega, by rw [hJI]; omega, hsw,
      hc, ?_⟩
    · rw [hf6' _ (by omega), hf5 _ (by omega)]
      exact ⟨hw4 i hi, (hin.hsl i hi).2⟩
    · obtain ⟨a, b⟩ := hcols j hj
      rw [hJI]
      exact ⟨(e6 _ (by omega)).trans (hin.hcl j hj).1, (hin.hcl j hj).2, by omega, b⟩
    · obtain ⟨a1, b1⟩ := hin.htr a ha
      obtain ⟨a2, b2, c2⟩ := hin.htm a ha
      simp only [hE] at a1 a2
      rw [hJI, e6 _ (by omega)]
      exact ⟨by omega, b1, by omega, b2, c2⟩
    · have : (J : ℤ) ≤ lim.space := by exact_mod_cast (show J ≤ lim.space by omega)
      omega
  have hm : J * (2 * (30 * I + 10) + 40 + 8) = 60 * (J * I) + 68 * J := by ring
  refine Ends.next (J * (sr2h2wMpB I + 8) + 6) ((sr2h2wMp_loop q hGx hMk hd hlp
    ⟨by sr2lkrt_l, by sr2lkrt_l, by sr2lkrt_l, by sr2lkrt_l, by sr2lkrt_l, by sr2lkrt_l,
      by sr2lkrt_l, by rw [hJI]; sr2lkrt_l⟩).mono le_rfl ?_) (by sr2h2wMp_tm)
  rintro ⟨loc7, μ7⟩ ⟨hrows, hf7⟩
  dsimp only at hrows hf7
  rw [hJI] at hrows hf7
  have e7 : ∀ x, (x < F + R + 2 * I + J + n ∨ F + R + 2 * I + J + n + 2 * JI ≤ x) →
      μ7 x = μ6 x := fun x hx => hf7 x (by omega) (by omega)
  have hE' : sr2h2wMpEnd R I J n F = F + R + 2 * I + J + n + 2 * (J * I) := rfl
  refine Ends.setLast ⟨by simp [Expr.val], fun r hr => ?_, fun i hi => ?_, fun j hj => ?_,
    fun i hi => ?_, fun x hx hne => ?_, fun j hj i hi => ?_, fun j hj i hi => ?_,
    fun x hx => ?_⟩ (by simp [Expr.Safe]; omega) (by sr2h2wMp_tm)
  · dsimp only
    have := hrow r hr
    rw [e7 _ (by omega), hf6' _ (by omega), hf5 _ (by omega), hf4 _ (by omega),
      hf3 _ (by omega), hf2 _ (by omega), hw1 r hr, one_mul]
  · dsimp only
    have := hslab i hi
    rw [e7 _ (by omega), hf6' _ (by omega), hf5 _ (by omega), hf4 _ (by omega),
      hf3 _ (by omega), hw2 i hi, one_mul, hf1 _ (by omega)]
  · dsimp only
    have := hcols j hj
    rw [e7 _ (by omega), hf6' _ (by omega), hf5 _ (by omega), hf4 _ (by omega),
      hw3 j hj, one_mul, hf2 _ (by omega), hf1 _ (by omega)]
  · dsimp only
    have := (hin.hsl i hi).2
    rw [e7 _ (by omega), hw6 i hi]
  · dsimp only
    rw [e7 _ (by omega), hf6 _ (fun i hi => by
      have := hne i hi; omega), hw5 x hx]; simp
  · dsimp only
    obtain ⟨t1, -⟩ := hrows j hj i hi
    have hcell := sr2h2wMp_cell (hin.hsl i hi).2 (hin.hcl j hj).2
    obtain ⟨a1, -⟩ := hin.htr _ hcell
    simp only [hE] at a1
    rw [t1]; exact e6 _ (by omega)
  · dsimp only
    obtain ⟨-, t2⟩ := hrows j hj i hi
    have hcell := sr2h2wMp_cell (hin.hsl i hi).2 (hin.hcl j hj).2
    obtain ⟨a2, -⟩ := hin.htm _ hcell
    simp only [hE] at a2
    rw [hJI, t2, e6 _ (by omega)]
  · dsimp only
    rw [hE] at hx
    rw [e7 _ (by omega), e6 _ (by omega)]

end main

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
# Hub planner, piece materializer: store chains for the descriptor (`ModSr2Hub2PlanWDs`)

Prefix `sr2h2w`. `sr2h2wSt e B j n` stores `e i` at `loc B + i` for `i ∈ [j, j+n)` (one block).
`sr2h2w_st_chain`: its memory effect; `sr2h2w_st_cost`: its block cost.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Store chain: `M[loc B + i] := e i` for `i = j, …, j + n - 1`. -/
def sr2h2wSt (e : ℕ → Expr) (B : ℕ) : ℕ → ℕ → Stmt
  | _, 0 => .skip
  | j, n + 1 => .store (v B +' k j) (e j) ;; sr2h2wSt e B (j + 1) n

theorem sr2h2w_st_cost (e : ℕ → Expr) (B : ℕ) (he : ∀ i, (e i).cost ≤ 1) :
    ∀ j n, (sr2h2wSt e B j n).blockCost ≤ 6 * n + 1 := by
  intro j n
  induction n generalizing j with
  | zero => simp [sr2h2wSt, Stmt.blockCost]
  | succ n ih =>
    have h1 := ih (j + 1)
    have h2 := he j
    simp only [sr2h2wSt, Stmt.blockCost, Expr.cost] at h1 ⊢
    omega

section chain

variable {lim : Limits}

theorem sr2h2w_st_chain (e : ℕ → Expr) (B DESC : ℕ) (z : ℕ → ℤ) {loc : ℕ → ℤ}
    (hB : loc B = DESC) (hsw : (lim.space : ℤ) ≤ lim.word) :
    ∀ n j (μ : ℕ → ℤ), DESC + j + n ≤ lim.space →
      (∀ i, j ≤ i → i < j + n → ∀ μ' : ℕ → ℤ, (e i).Gives lim ⟨loc, μ'⟩ (z i)) →
      (sr2h2wSt e B j n).Runs lim ⟨loc, μ⟩ fun σ' => σ'.loc = loc ∧
        (∀ i, j ≤ i → i < j + n → σ'.mem (DESC + i) = z i) ∧
        ∀ x, (x < DESC + j ∨ DESC + j + n ≤ x) → σ'.mem x = μ x := by
  intro n
  induction n with
  | zero =>
    intro j μ _ _
    exact ⟨trivial, rfl, fun i h1 h2 => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    intro j μ hsp he
    have ab := fun a (ha : a ≤ lim.space) => sr2h2w_abs (lim := lim) ha hsw
    refine Stmt.Runs.seq (sr2lkrt_rstore (DESC + j) (z j)
      (sr2lkrt_gadd (sr2lkrt_gv hB) (sr2lkrt_gk (c := j) (by
        have : ((j : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show j ≤ lim.space by omega)
        omega)) (by push_cast; ring) (ab (DESC + j) (by omega)))
      (he j le_rfl (by omega) μ) (by omega) ?_)
    refine (ih (j + 1) _ (by omega) fun i h1 h2 μ' => he i (by omega) (by omega) μ').mono ?_
    rintro σ' ⟨a, b, c⟩
    refine ⟨a, fun i h1 h2 => ?_, fun x hx => ?_⟩
    · rcases Nat.lt_or_eq_of_le h1 with h | rfl
      · exact b i (by omega) (by omega)
      · rw [c _ (by omega), Function.update_self]
    · rw [c x (by omega), Function.update_of_ne (by omega)]

end chain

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
# Hub planner, piece materializer: load chains (`ModSr2Hub2PlanWLd`)

Prefix `sr2h2w`. `sr2h2wLd e L j n` sets the locals `L + i := e i` for `i ∈ [j, j+n)`.
`sr2h2w_ld_chain`: the effect (memory untouched, other locals untouched); `sr2h2w_ld_cost`.
Each `e i` must give `z i` at every state whose locals agree with the start below `L`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Load chain: `loc (L + i) := e i`. -/
def sr2h2wLd (e : ℕ → Expr) (L : ℕ) : ℕ → ℕ → Stmt
  | _, 0 => .skip
  | j, n + 1 => .set (L + j) (e j) ;; sr2h2wLd e L (j + 1) n

theorem sr2h2w_ld_cost (e : ℕ → Expr) (L c : ℕ) (he : ∀ i, (e i).cost ≤ c) :
    ∀ j n, (sr2h2wLd e L j n).blockCost ≤ (c + 1) * n + 1 := by
  intro j n
  induction n generalizing j with
  | zero => simp [sr2h2wLd, Stmt.blockCost]
  | succ n ih =>
    have h1 := ih (j + 1)
    have h2 := he j
    have h3 : (c + 1) * (n + 1) = (c + 1) * n + (c + 1) := by ring
    simp only [sr2h2wLd, Stmt.blockCost] at h1 ⊢
    omega

section chain

variable {lim : Limits}

theorem sr2h2w_ld_chain (e : ℕ → Expr) (L : ℕ) (z : ℕ → ℤ) :
    ∀ n j (loc μ : ℕ → ℤ),
      (∀ i, j ≤ i → i < j + n → ∀ loc' : ℕ → ℤ, (∀ t, t < L + j → loc' t = loc t) →
        (e i).Gives lim ⟨loc', μ⟩ (z i)) →
      (sr2h2wLd e L j n).Runs lim ⟨loc, μ⟩ fun σ' => σ'.mem = μ ∧
        (∀ t, (t < L + j ∨ L + j + n ≤ t) → σ'.loc t = loc t) ∧
        ∀ i, j ≤ i → i < j + n → σ'.loc (L + i) = z i := by
  intro n
  induction n with
  | zero =>
    intro j loc μ _
    exact ⟨trivial, rfl, fun t _ => rfl, fun i h1 h2 => by omega⟩
  | succ n ih =>
    intro j loc μ he
    refine Stmt.Runs.seq (sr2lkrt_rset (z j) (he j le_rfl (by omega) loc fun _ _ => rfl) ?_)
    refine (ih (j + 1) _ μ fun i h1 h2 loc' hl => he i (by omega) (by omega) loc' fun t ht => ?_).mono ?_
    · rw [hl t (by omega), Function.update_of_ne (by omega)]
    · rintro σ' ⟨a, b, c⟩
      refine ⟨a, fun t ht => ?_, fun i h1 h2 => ?_⟩
      · rw [b t (by omega), Function.update_of_ne (by omega)]
      · rcases Nat.lt_or_eq_of_le h1 with h | rfl
        · exact c i (by omega) (by omega)
        · rw [b _ (by omega), Function.update_self]

/-- Load `n` consecutive memory words from the address held in local `B` (`B < L`). -/
theorem sr2h2w_ldM (B L base n : ℕ) (loc μ : ℕ → ℤ) (hB : loc B = base) (hL : B < L)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hr : base + n ≤ lim.space) :
    (sr2h2wLd (fun i => M (v B +' k i)) L 0 n).Runs lim ⟨loc, μ⟩ fun σ' => σ'.mem = μ ∧
      (∀ t, (t < L ∨ L + n ≤ t) → σ'.loc t = loc t) ∧
      ∀ i, i < n → σ'.loc (L + i) = μ (base + i) := by
  have ab := fun a (ha : a ≤ lim.space) => sr2h2w_abs (lim := lim) ha hsw
  refine (sr2h2w_ld_chain (lim := lim) _ L (fun i => μ (base + i)) n 0 loc μ
    fun i _ hi loc' hl => ?_).mono ?_
  · have hB' : loc' B = base := by rw [hl B (by omega), hB]
    have hi' : (i : ℤ) ≤ lim.space := by exact_mod_cast (show i ≤ lim.space by omega)
    exact sr2lkrt_gM (b := base + i) (sr2lkrt_gadd (sr2lkrt_gv hB') (sr2lkrt_gk (c := i) (by omega))
      (by push_cast; ring) (ab _ (by omega))) (by omega) rfl
  · rintro σ' ⟨a, b, c⟩
    exact ⟨a, fun t ht => b t (by omega), fun i hi => c i (by omega) (by omega)⟩

end chain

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
# W16(a) affine kind RAM, class tests: the per-block enumeration (`ModSr2LayAffineKindRamQNEnum`)

Prefix `sr2lakqn` (E4c). The procedure `sr2lakqnEnumBody`, args `[DEC, TAB, PR, nC, WS, LAW, SPAN]`,
runs over the local configurations `v < PR` of a block type: with the decoded coordinates
`DEC[v · nC + k] = dec v k`, the type table `TAB[v] = tab v ≤ SPAN` and the coordinate laws
`WS[3k], WS[3k+1], WS[3k+2] = kd k, xs k, ws k` (`kd = 0`: uniform with weight `ws`; otherwise a
point mass `ws` at `xs`), it writes
`LAW[σ] = Σ_{v < PR} [tab v = σ] Π_{k < nC} ev_k (dec v k)` for `σ ≤ SPAN`
(`sr2lakqnEnum_meets`). With the constant tables of `sr2lakqbRs`, `sr2lakqbTab` and the
encoding of `sr2lakqbWs` this is `sr2lakqbLaw` (`sr2lakqn_lw_law`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Math -/

/-- The weight of value `val` under the encoded law `(kd, x, w)`. -/
def sr2lakqnEv (kd x w val : ℕ) : ℕ := if kd = 0 then w else if val = x then w else 0

/-- The partial product of the first `j` coordinate weights of configuration `v`. -/
def sr2lakqnPr (dec : ℕ → ℕ → ℕ) (kd xs ws : ℕ → ℕ) (v j : ℕ) : ℕ :=
  ∏ k ∈ range j, sr2lakqnEv (kd k) (xs k) (ws k) (dec v k)

/-- The law over the first `n` configurations. -/
def sr2lakqnLw (dec : ℕ → ℕ → ℕ) (tab kd xs ws : ℕ → ℕ) (nC n σ : ℕ) : ℕ :=
  ∑ v ∈ range n, if tab v = σ then sr2lakqnPr dec kd xs ws v nC else 0

theorem sr2lakqn_ev_le {kd x w : ℕ} (val : ℕ) : sr2lakqnEv kd x w val ≤ w := by
  unfold sr2lakqnEv; split_ifs <;> omega

theorem sr2lakqn_pr_le (dec : ℕ → ℕ → ℕ) (kd xs ws : ℕ → ℕ) (v : ℕ) {nC : ℕ}
    (hw : ∀ k < nC, 1 ≤ ws k) {j : ℕ} (hj : j ≤ nC) :
    sr2lakqnPr dec kd xs ws v j ≤ ∏ k ∈ range nC, ws k := by
  unfold sr2lakqnPr
  calc ∏ k ∈ range j, sr2lakqnEv (kd k) (xs k) (ws k) (dec v k) ≤ ∏ k ∈ range j, ws k :=
        prod_le_prod' fun k _ => sr2lakqn_ev_le _
    _ ≤ ∏ k ∈ range nC, ws k :=
        prod_le_prod_of_subset_of_one_le' (range_subset_range.2 hj) fun k hk _ =>
          hw k (mem_range.1 hk)

theorem sr2lakqn_lw_le (dec : ℕ → ℕ → ℕ) (tab kd xs ws : ℕ → ℕ) {nC : ℕ}
    (hw : ∀ k < nC, 1 ≤ ws k) (n σ : ℕ) :
    sr2lakqnLw dec tab kd xs ws nC n σ ≤ n * ∏ k ∈ range nC, ws k := by
  unfold sr2lakqnLw
  calc ∑ v ∈ range n, (if tab v = σ then sr2lakqnPr dec kd xs ws v nC else 0)
      ≤ ∑ _v ∈ range n, ∏ k ∈ range nC, ws k := sum_le_sum fun v _ => by
        split_ifs
        · exact sr2lakqn_pr_le dec kd xs ws v hw le_rfl
        · exact Nat.zero_le _
    _ = n * ∏ k ∈ range nC, ws k := by rw [sum_const, card_range, smul_eq_mul]

/-! ## 2. The procedure -/

/-- One coordinate weight. Locals: `0 DEC, 1 TAB, 2 PR, 3 nC, 4 WS, 5 LAW, 6 SPAN, 7 v, 8 k,
9 prod, 10 v·nC`. -/
def sr2lakqnEvStep : Stmt :=
  .ite (M (v 4 +' v 8 +' v 8 +' v 8) =' k 0)
    (.set 9 (v 9 *' M (v 4 +' v 8 +' v 8 +' v 8 +' k 2)))
    (.ite (M (v 0 +' v 10 +' v 8) =' M (v 4 +' v 8 +' v 8 +' v 8 +' k 1))
      (.set 9 (v 9 *' M (v 4 +' v 8 +' v 8 +' v 8 +' k 2)))
      (.set 9 (k 0)))

/-- One configuration: its weight, added at `LAW[TAB[v]]`. -/
def sr2lakqnCfg : Stmt :=
  .set 9 (k 1) ;; .set 10 (v 7 *' v 3) ;; Stmt.for 8 (v 3) sr2lakqnEvStep ;;
    .store (v 5 +' M (v 1 +' v 7)) (M (v 5 +' M (v 1 +' v 7)) +' v 9)

/-- **The per-block enumeration**: args `[DEC, TAB, PR, nC, WS, LAW, SPAN]`. -/
def sr2lakqnEnumBody : Stmt :=
  Stmt.for 7 (v 6 +' k 1) (.store (v 5 +' v 7) (k 0)) ;; Stmt.for 7 (v 2) sr2lakqnCfg ;;
    .set 0 (k 0)

/-- Time of the enumeration. -/
def sr2lakqnEnumT (PR nC SPAN : ℕ) : ℕ := PR * (50 * nC + 40) + 15 * SPAN + 40

set_option maxHeartbeats 8000000 in
/-- **The per-block enumeration meets** its contract. -/
theorem sr2lakqnEnum_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lakqnEnumBody) (hstd : Std lim) {μ : ℕ → ℤ}
    {DEC TAB PR nC WS LAW SPAN W : ℕ} (dec : ℕ → ℕ → ℕ) (tab kd xs ws : ℕ → ℕ)
    (hdec : ∀ v < PR, ∀ k < nC, μ (DEC + v * nC + k) = dec v k)
    (htab : ∀ v < PR, μ (TAB + v) = tab v) (htabs : ∀ v < PR, tab v ≤ SPAN)
    (hws : ∀ k < nC, μ (WS + 3 * k) = kd k ∧ μ (WS + 3 * k + 1) = xs k ∧
      μ (WS + 3 * k + 2) = ws k)
    (hw1 : ∀ k < nC, 1 ≤ ws k)
    (hDEC : DEC + PR * nC ≤ LAW) (hTAB : TAB + PR ≤ LAW) (hWS : WS + 3 * nC ≤ LAW)
    (hsp : LAW + SPAN + 1 ≤ lim.space)
    (hW : PR * ∏ k ∈ range nC, ws k ≤ W) (hWw : (W : ℤ) + lim.space ≤ lim.word) :
    Meets lim P p d [(DEC : ℤ), (TAB : ℤ), (PR : ℤ), (nC : ℤ), (WS : ℤ), (LAW : ℤ), (SPAN : ℤ)] μ
      (sr2lakqnEnumT PR nC SPAN) fun r μ' => r = 0 ∧
        (∀ σ ≤ SPAN, μ' (LAW + σ) = (sr2lakqnLw dec tab kd xs ws nC PR σ : ℤ)) ∧
        ∀ a, (a < LAW ∨ LAW + SPAN + 1 ≤ a) → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lakqnEnumBody sr2lakqnEnumT
  have hsw := hstd.space_le
  set Wm := ∏ k ∈ range nC, ws k with hWm
  have hWm1 : 1 ≤ Wm := one_le_prod' fun k hk => hw1 k (mem_range.1 hk)
  have hPRW : PR ≤ W := le_trans (Nat.le_mul_of_pos_right _ hWm1) hW
  have hWmW : Wm ≤ W ∨ PR = 0 := by
    rcases Nat.eq_zero_or_pos PR with h | h
    · exact Or.inr h
    · exact Or.inl (le_trans (Nat.le_mul_of_pos_left _ h) hW)
  set L0 : List ℤ := [(DEC : ℤ), (TAB : ℤ), (PR : ℤ), (nC : ℤ), (WS : ℤ), (LAW : ℤ), (SPAN : ℤ)]
    with hL0
  -- zero loop
  refine Ends.next (15 * (SPAN + 1) + 8) (Ends.forFrame (l := L0)
    (fun j μ' => (∀ y < j, μ' (LAW + y) = 0) ∧ ∀ a, (a < LAW ∨ LAW + j ≤ a) → μ' a = μ a)
    (SPAN + 1) ⟨fun y hy => absurd hy (by omega), fun _ _ => rfl⟩ ?zr ?zd ?zb (by omega)
    (by simp only [Stmt.blockCost, Expr.cost]; omega)) (by omega)
  case zb => intro j μ' hj _; light_side [hL0]
  case zr =>
    rintro j μ' hj ⟨h1, h2⟩
    light_store (LAW + j) 0 using hL0
    refine ⟨rfl, fun y hy => ?_, fun a ha => ?_⟩
    · by_cases e : y = j
      · subst e; simp
      · dsimp only; rw [Function.update_of_ne (by omega)]; exact h1 y (by omega)
    · dsimp only; rw [Function.update_of_ne (by omega)]; exact h2 a (by omega)
  case zd =>
    rintro μ1 ⟨hz1, hz2⟩
    let I : ℕ → (ℕ → ℤ) → Prop := fun v μ' =>
      (∀ σ ≤ SPAN, μ' (LAW + σ) = (sr2lakqnLw dec tab kd xs ws nC v σ : ℤ)) ∧
        ∀ a, (a < LAW ∨ LAW + SPAN + 1 ≤ a) → μ' a = μ a
    have hI0 : I 0 μ1 := ⟨fun σ hσ => by rw [hz1 σ (by omega)]; simp [sr2lakqnLw], hz2⟩
    have hPRw : (PR : ℤ) ≤ lim.word := by
      have : (PR : ℤ) ≤ W := by exact_mod_cast hPRW
      have : (0 : ℤ) ≤ lim.space := by positivity
      omega
    refine Ends.next (PR * (50 * nC + 36) + 6) (Ends.forScratch (l := setLocal L0 7 (SPAN + 1 : ℕ))
      [8, 9, 10] I PR (50 * nC + 28) hI0 ?or ?od ?ob
      (by simp [sr2lakqnCfg, sr2lakqnEvStep, Stmt.assigns]) (by simp) hPRw
      (by simp only [Expr.cost]; ring_nf; omega)) (by ring_nf; omega)
    case ob => intro j loc' μ' hj _; light_side [hL0]
    case od =>
      rintro loc' μ' ⟨h1, h2⟩
      exact Ends.setLast ⟨by simp, h1, h2⟩ (by light_side) (by simp only [Expr.cost]; ring_nf; omega)
    case or =>
      rintro v loc' μ' hv ⟨h1, h2⟩
      have hfr : setLocal (refreshLocals (setLocal L0 7 (SPAN + 1 : ℕ)) loc' [8, 9, 10]) 7 (v : ℤ) =
          L0 ++ [(v : ℤ), loc' 8, loc' 9, loc' 10] := by simp [hL0]
      rw [hfr]
      unfold sr2lakqnCfg
      have hvn : v * nC + nC ≤ PR * nC := by
        have := Nat.mul_le_mul_right nC (show v + 1 ≤ PR by omega); rw [Nat.add_mul, one_mul] at this
        exact this
      light_set 1 using hL0
      light_set ((v * nC : ℕ) : ℤ) using hL0
      have hWmW' : Wm ≤ W := hWmW.resolve_right (by omega)
      have hnCw : (nC : ℤ) ≤ lim.word := by
        have : nC ≤ lim.space := by omega
        have : (nC : ℤ) ≤ lim.space := by exact_mod_cast this
        omega
      refine Ends.next (nC * 50 + 6) (Ends.for (fun j σ => σ = ⟨frame (L0 ++ [(v : ℤ), (j : ℤ),
          (sr2lakqnPr dec kd xs ws v j : ℤ), ((v * nC : ℕ) : ℤ)]), μ'⟩) nC 42 ?ist ?ird ?idn ?ibd
          hnCw (by simp only [Expr.cost]; omega)) (by simp only [Expr.cost]; omega)
      case ist =>
        simp only [State.mk.injEq, and_true]
        funext i
        simp only [frame, Function.update_apply, setLocal, hL0]
        rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [sr2lakqnPr]
      case ibd => rintro j σ - - rfl; simp [hL0]
      case ird =>
        rintro j σ hj - rfl
        obtain ⟨hk0, hk1, hk2⟩ := hws j hj
        have hkept : ∀ a, a < LAW → μ' a = μ a := fun a ha => h2 a (Or.inl ha)
        have hl0 : μ' ((WS : ℤ) + j + j + j).toNat = (kd j : ℤ) := by
          rw [show ((WS : ℤ) + j + j + j).toNat = WS + 3 * j by omega, hkept _ (by omega)]; exact hk0
        have hl1 : μ' ((WS : ℤ) + j + j + j + 1).toNat = (xs j : ℤ) := by
          rw [show ((WS : ℤ) + j + j + j + 1).toNat = WS + 3 * j + 1 by omega, hkept _ (by omega)]
          exact hk1
        have hl2 : μ' ((WS : ℤ) + j + j + j + 2).toNat = (ws j : ℤ) := by
          rw [show ((WS : ℤ) + j + j + j + 2).toNat = WS + 3 * j + 2 by omega, hkept _ (by omega)]
          exact hk2
        have hld : μ' ((DEC : ℤ) + ((v * nC : ℕ) : ℤ) + j).toNat = (dec v j : ℤ) := by
          rw [show ((DEC : ℤ) + ((v * nC : ℕ) : ℤ) + j).toNat = DEC + v * nC + j by omega,
            hkept _ (by omega)]
          exact hdec v hv j hj
        have hPr : sr2lakqnPr dec kd xs ws v (j + 1) =
            sr2lakqnPr dec kd xs ws v j * sr2lakqnEv (kd j) (xs j) (ws j) (dec v j) := by
          unfold sr2lakqnPr; rw [prod_range_succ]
        have hPrle := sr2lakqn_pr_le dec kd xs ws v hw1 (show j + 1 ≤ nC by omega)
        rw [hPr] at hPrle
        obtain ⟨pj, hpj⟩ : ∃ pj, sr2lakqnPr dec kd xs ws v j = pj := ⟨_, rfl⟩
        rw [hpj] at hPrle hPr ⊢
        have hfr2 : ∀ z : ℤ, Function.update (frame (L0 ++ [(v : ℤ), (j : ℤ), (pj : ℤ),
            ((v * nC : ℕ) : ℤ)])) 9 z = frame (L0 ++ [(v : ℤ), (j : ℤ), z, ((v * nC : ℕ) : ℤ)]) := by
          intro z; funext i; simp only [Function.update_apply, frame, hL0]
          rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp
        have hfin : ∀ z : ℤ, z = (sr2lakqnPr dec kd xs ws v (j + 1) : ℤ) →
            (⟨frame (L0 ++ [(v : ℤ), (j : ℤ), z, ((v * nC : ℕ) : ℤ)]), μ'⟩ : State).loc 8 = j ∧
            ({ (⟨frame (L0 ++ [(v : ℤ), (j : ℤ), z, ((v * nC : ℕ) : ℤ)]), μ'⟩ : State) with
              loc := Function.update (frame (L0 ++ [(v : ℤ), (j : ℤ), z, ((v * nC : ℕ) : ℤ)])) 8
                ((j : ℤ) + 1) } : State) = ⟨frame (L0 ++ [(v : ℤ), ((j + 1 : ℕ) : ℤ),
                  (sr2lakqnPr dec kd xs ws v (j + 1) : ℤ), ((v * nC : ℕ) : ℤ)]), μ'⟩ := by
          rintro z rfl
          refine ⟨by simp [hL0], ?_⟩
          simp only [State.mk.injEq, and_true]
          funext i; simp only [Function.update_apply, frame, hL0]
          rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp
        have hW0 : (0 : ℤ) ≤ lim.space := by positivity
        have hsW : ((W : ℕ) : ℤ) ≤ lim.word := by omega
        unfold sr2lakqnEvStep
        by_cases hkd : kd j = 0
        · have hev : sr2lakqnEv (kd j) (xs j) (ws j) (dec v j) = ws j := by
            simp [sr2lakqnEv, hkd]
          rw [hev] at hPr hPrle
          refine Ends.iteLast (fun _ => ?_) (fun hc => absurd ?_ hc) ?_ (by light_time)
          · refine Ends.set ?_ (by light_time) ?_
            · simp only [Expr.Safe, Expr.val, Op.eval, frame, hL0, List.cons_append,
                List.getD_cons_succ, List.getD_cons_zero, List.nil_append, Nat.cast_ofNat, hl2, Limits.Addr,
                true_and, abs_le]
              have : ((pj * ws j : ℕ) : ℤ) ≤ W := by exact_mod_cast hPrle.trans hWmW'
              push_cast at this
              have h0 : (0 : ℤ) ≤ (pj : ℤ) * (ws j : ℤ) := by positivity
              refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> omega
            · simp only [Expr.val, Op.eval, frame, hL0, List.cons_append, List.getD_cons_succ,
                List.getD_cons_zero, List.nil_append, Nat.cast_ofNat, hl2]
              refine ⟨by simp, ?_⟩
              simp only [State.mk.injEq, and_true]
              funext i; simp only [Function.update_apply, frame]
              rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [hPr]
          · simp only [Cond.Holds, Expr.val, Op.eval, frame, hL0, List.cons_append,
              List.getD_cons_succ, List.getD_cons_zero, List.nil_append, hl0, hkd]
          · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, frame, hL0, List.cons_append,
              List.getD_cons_succ, List.getD_cons_zero, List.nil_append, Limits.Addr, true_and,
              abs_le]
            refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> omega
        · have hsafe1 : Cond.Safe lim ⟨frame (L0 ++ [(v : ℤ), (j : ℤ), (pj : ℤ), ((v * nC : ℕ) : ℤ)]),
              μ'⟩ (M (Light.v 4 +' Light.v 8 +' Light.v 8 +' Light.v 8) =' k 0) := by
            simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, frame, hL0, List.cons_append,
              List.getD_cons_succ, List.getD_cons_zero, List.nil_append, Limits.Addr, true_and,
              abs_le]
            refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> omega
          refine Ends.iteLast (fun hc => absurd hc ?_) (fun _ => ?_) hsafe1 (by light_time)
          · simp only [Cond.Holds, Expr.val, Op.eval, frame, hL0, List.cons_append,
              List.getD_cons_succ, List.getD_cons_zero, List.nil_append, hl0]
            exact_mod_cast hkd
          have hsafe2 : Cond.Safe lim ⟨frame (L0 ++ [(v : ℤ), (j : ℤ), (pj : ℤ), ((v * nC : ℕ) : ℤ)]),
              μ'⟩ (M (Light.v 0 +' Light.v 10 +' Light.v 8) =' M (Light.v 4 +' Light.v 8 +'
                Light.v 8 +' Light.v 8 +' k 1)) := by
            simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, frame, hL0, List.cons_append,
              List.getD_cons_succ, List.getD_cons_zero, List.nil_append, Limits.Addr, true_and,
              abs_le, Nat.cast_one]
            refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;>
              omega
          have hcond : Cond.Holds ⟨frame (L0 ++ [(v : ℤ), (j : ℤ), (pj : ℤ), ((v * nC : ℕ) : ℤ)]),
              μ'⟩ (M (Light.v 0 +' Light.v 10 +' Light.v 8) =' M (Light.v 4 +' Light.v 8 +'
                Light.v 8 +' Light.v 8 +' k 1)) ↔ dec v j = xs j := by
            simp only [Cond.Holds, Expr.val, Op.eval, frame, hL0, List.cons_append,
              List.getD_cons_succ, List.getD_cons_zero, List.nil_append, Nat.cast_one, hld, hl1]
            exact_mod_cast Iff.rfl
          refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) hsafe2 (by light_time)
          · have hev : sr2lakqnEv (kd j) (xs j) (ws j) (dec v j) = ws j := by
              simp [sr2lakqnEv, hkd, hcond.1 hc]
            rw [hev] at hPr hPrle
            refine Ends.set ?_ (by light_time) ?_
            · simp only [Expr.Safe, Expr.val, Op.eval, frame, hL0, List.cons_append,
                List.getD_cons_succ, List.getD_cons_zero, List.nil_append, Nat.cast_ofNat, hl2,
                Limits.Addr, true_and, abs_le]
              have : ((pj * ws j : ℕ) : ℤ) ≤ W := by exact_mod_cast hPrle.trans hWmW'
              push_cast at this
              have h0 : (0 : ℤ) ≤ (pj : ℤ) * (ws j : ℤ) := by positivity
              refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> omega
            · simp only [Expr.val, Op.eval, frame, hL0, List.cons_append, List.getD_cons_succ,
                List.getD_cons_zero, List.nil_append, Nat.cast_ofNat, hl2]
              refine ⟨by simp, ?_⟩
              simp only [State.mk.injEq, and_true]
              funext i; simp only [Function.update_apply, frame]
              rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [hPr]
          · have hev : sr2lakqnEv (kd j) (xs j) (ws j) (dec v j) = 0 := by
              have : ¬ dec v j = xs j := fun h => hc (hcond.2 h)
              simp [sr2lakqnEv, hkd, this]
            rw [hev] at hPr
            refine Ends.set (by simp; omega) (by light_time) ?_
            refine ⟨by simp [hL0], ?_⟩
            simp only [State.mk.injEq, and_true]
            funext i; simp only [Function.update_apply, frame, Expr.val, hL0]
            rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [hPr]
      case idn =>
        rintro σ - rfl
        have hv1 := htab v hv
        have hts := htabs v hv
        have htab' : μ' ((TAB : ℤ) + (v : ℤ)).toNat = (tab v : ℤ) := by
          rw [toNat_natCast_add_natCast, h2 _ (Or.inl (by omega))]; exact hv1
        have hcur := h1 (tab v) hts
        have hcur' : μ' ((LAW : ℤ) + (tab v : ℤ)).toNat = (sr2lakqnLw dec tab kd xs ws nC v (tab v) : ℤ) := by
          rw [toNat_natCast_add_natCast]; exact hcur
        have hLw : sr2lakqnLw dec tab kd xs ws nC (v + 1) (tab v) =
            sr2lakqnLw dec tab kd xs ws nC v (tab v) + sr2lakqnPr dec kd xs ws v nC := by
          unfold sr2lakqnLw; rw [sum_range_succ, if_pos rfl]
        have hLwle := sr2lakqn_lw_le dec tab kd xs ws hw1 (v + 1) (tab v)
        have hLwW : ((sr2lakqnLw dec tab kd xs ws nC (v + 1) (tab v) : ℕ) : ℤ) ≤ W := by
          exact_mod_cast hLwle.trans (le_trans (Nat.mul_le_mul_right _ (by omega)) hW)
        rw [hLw] at hLwW
        push_cast at hLwW
        have h0 : (0 : ℤ) ≤ (sr2lakqnPr dec kd xs ws v nC : ℤ) := by positivity
        have h0' : (0 : ℤ) ≤ (sr2lakqnLw dec tab kd xs ws nC v (tab v) : ℤ) := by positivity
        refine Ends.storeLast ?_ ?_ (by light_time)
        · simp only [Expr.val, Op.eval, frame, hL0, List.cons_append, List.getD_cons_succ,
            List.getD_cons_zero, List.nil_append, htab', hcur']
          refine ⟨fun σ hσ => ?_, fun a ha => ?_⟩
          · by_cases e : σ = tab v
            · subst e
              rw [show ((LAW : ℤ) + (tab v : ℤ)).toNat = LAW + tab v by omega]
              simp only [Function.update_self]
              rw [hLw]; push_cast; ring
            · rw [Function.update_of_ne (by omega), h1 σ hσ]
              unfold sr2lakqnLw; rw [sum_range_succ, if_neg (Ne.symm e), add_zero]
          · rw [Function.update_of_ne (by omega)]; exact h2 a ha
        · simp only [Expr.Safe, Expr.val, Op.eval, frame, hL0, List.cons_append,
            List.getD_cons_succ, List.getD_cons_zero, List.nil_append, htab', hcur', Limits.Addr,
            true_and, abs_le]
          constructorm* _ ∧ _ <;> omega

/-! ## 3. The link to `sr2lakqbLaw` -/

/-- Encoding of a coordinate law: kind (`0` uniform, `1` point mass). -/
def sr2lakqnKd : Sr2lakqbOm → ℕ
  | .unif _ => 0
  | .pt _ _ => 1

/-- Encoding of a coordinate law: the point. -/
def sr2lakqnXs : Sr2lakqbOm → ℕ
  | .unif _ => 0
  | .pt x _ => x

/-- Encoding of a coordinate law: the weight. -/
def sr2lakqnWs : Sr2lakqbOm → ℕ
  | .unif m => m
  | .pt _ w => w

theorem sr2lakqn_ev_enc (o : Sr2lakqbOm) (val : ℕ) :
    sr2lakqnEv (sr2lakqnKd o) (sr2lakqnXs o) (sr2lakqnWs o) val = o.ev val := by
  cases o with
  | unif m => rfl
  | pt x w =>
    simp only [sr2lakqnEv, sr2lakqnKd, sr2lakqnXs, sr2lakqnWs, Sr2lakqbOm.ev, one_ne_zero, if_false]
    by_cases h : val = x <;> simp [h]

theorem sr2lakqn_zip_prod : ∀ (l1 : List Sr2lakqbOm) (l2 : List ℕ), l1.length = l2.length →
    (List.zipWith Sr2lakqbOm.ev l1 l2).prod =
      ∏ k ∈ range l1.length, (l1.getD k default).ev (l2.getD k 0)
  | [], [], _ => by simp
  | a :: l1, b :: l2, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [List.zipWith_cons_cons, List.prod_cons, sr2lakqn_zip_prod l1 l2 h, List.length_cons,
      prod_range_succ']
    simp [mul_comm]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem sr2lakqn_dec_length : ∀ (rs : List ℕ) (v : ℕ), (sr2lakqbDec rs v).length = rs.length
  | [], _ => rfl
  | r :: rs, v => by simp [sr2lakqbDec, sr2lakqn_dec_length rs]

/-- **The per-block law is the enumeration** over the constant tables, with the encoded laws. -/
theorem sr2lakqn_lw_law (lay : Sr2lakLay) (τ : Sr2lagTb) (pre : List ℕ) (β σ : ℕ)
    (hlen : (sr2lakqbWs lay τ pre β).length = (sr2lakqbRs (lay.ty β)).length) :
    sr2lakqbLaw lay τ pre β σ =
      sr2lakqnLw (fun v k => (sr2lakqbDec (sr2lakqbRs (lay.ty β)) v).getD k 0)
        (fun v => sr2lakqbTab (lay.ty β) (sr2lakqbDec (sr2lakqbRs (lay.ty β)) v))
        (fun k => sr2lakqnKd ((sr2lakqbWs lay τ pre β).getD k default))
        (fun k => sr2lakqnXs ((sr2lakqbWs lay τ pre β).getD k default))
        (fun k => sr2lakqnWs ((sr2lakqbWs lay τ pre β).getD k default))
        (sr2lakqbRs (lay.ty β)).length (sr2lakqbRs (lay.ty β)).prod σ := by
  unfold sr2lakqbLaw sr2lakqnLw sr2lakqnPr
  refine sum_congr rfl fun v _ => ?_
  split_ifs
  · rw [sr2lakqn_zip_prod _ _ (by rw [hlen, sr2lakqn_dec_length]), hlen]
    exact prod_congr rfl fun k _ => (sr2lakqn_ev_enc _ _).symm
  · rfl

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
# W16(a) affine kind RAM, class tests: the laws of one frame (`ModSr2LayAffineKindRamQNFr`)

Prefix `sr2lakqn` (E4c). Coordinate laws are stored as triples `(kd, x, w)` (`sr2lakqnKd/Xs/Ws`,
`ModSr2LayAffineKindRamQNEnum`). `sr2lakqnTrip f OUT n μ` is the memory `μ` with the triples
`f 0, …, f (n-1)` written at `OUT`; `sr2lakqn_trip_succ` adds one triple.

`sr2lakqnFrBody iDiv`, args `[n, nf, base, LP, FR, R, Rqf, Rq, OUT]` (`nf = n!`, `Rqf = R / n!`,
`Rq = R / 272`, the prefix digits at `FR`, `LP = |pre|`) writes the `n + 1` encoded laws of
`sr2lakqbFrW pre R n base` (`sr2lakqnFr_meets`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Triples in memory -/

/-- The encoding of a law as a triple. -/
def sr2lakqnEnc (o : Sr2lakqbOm) : ℕ × ℕ × ℕ := (sr2lakqnKd o, sr2lakqnXs o, sr2lakqnWs o)

/-- Memory `μ` with the triples `f i` (`i < n`) at `OUT + 3 i`. -/
def sr2lakqnTrip (f : ℕ → ℕ × ℕ × ℕ) (OUT n : ℕ) (μ : ℕ → ℤ) : ℕ → ℤ := fun a =>
  if OUT ≤ a ∧ a < OUT + 3 * n then
    (if (a - OUT) % 3 = 0 then ((f ((a - OUT) / 3)).1 : ℤ)
      else if (a - OUT) % 3 = 1 then ((f ((a - OUT) / 3)).2.1 : ℤ)
      else ((f ((a - OUT) / 3)).2.2 : ℤ))
  else μ a

theorem sr2lakqn_trip_zero (f : ℕ → ℕ × ℕ × ℕ) (OUT : ℕ) (μ : ℕ → ℤ) :
    sr2lakqnTrip f OUT 0 μ = μ := by
  funext a; simp [sr2lakqnTrip]

theorem sr2lakqn_trip_succ (f : ℕ → ℕ × ℕ × ℕ) (OUT j : ℕ) (μ : ℕ → ℤ) :
    Function.update (Function.update (Function.update (sr2lakqnTrip f OUT j μ) (OUT + 3 * j)
      ((f j).1 : ℤ)) (OUT + 3 * j + 1) ((f j).2.1 : ℤ)) (OUT + 3 * j + 2) ((f j).2.2 : ℤ) =
      sr2lakqnTrip f OUT (j + 1) μ := by
  funext a
  simp only [Function.update_apply, sr2lakqnTrip]
  by_cases h2 : a = OUT + 3 * j + 2
  · rw [if_pos h2, if_pos (show OUT ≤ a ∧ a < OUT + 3 * (j + 1) by omega)]
    have e1 : (a - OUT) % 3 = 2 := by omega
    have e2 : (a - OUT) / 3 = j := by omega
    rw [e1, e2]; simp
  rw [if_neg h2]
  by_cases h1 : a = OUT + 3 * j + 1
  · rw [if_pos h1, if_pos (show OUT ≤ a ∧ a < OUT + 3 * (j + 1) by omega)]
    have e1 : (a - OUT) % 3 = 1 := by omega
    have e2 : (a - OUT) / 3 = j := by omega
    rw [e1, e2]; simp
  rw [if_neg h1]
  by_cases h0 : a = OUT + 3 * j
  · rw [if_pos h0, if_pos (show OUT ≤ a ∧ a < OUT + 3 * (j + 1) by omega)]
    have e1 : (a - OUT) % 3 = 0 := by omega
    have e2 : (a - OUT) / 3 = j := by omega
    rw [e1, e2]; simp
  rw [if_neg h0]
  by_cases hin : OUT ≤ a ∧ a < OUT + 3 * j
  · rw [if_pos hin, if_pos (show OUT ≤ a ∧ a < OUT + 3 * (j + 1) by omega)]
  · rw [if_neg hin, if_neg (show ¬ (OUT ≤ a ∧ a < OUT + 3 * (j + 1)) by omega)]

theorem sr2lakqn_trip_get (f : ℕ → ℕ × ℕ × ℕ) (OUT n : ℕ) (μ : ℕ → ℤ) (i : ℕ) (hi : i < n) :
    sr2lakqnTrip f OUT n μ (OUT + 3 * i) = (f i).1 ∧
      sr2lakqnTrip f OUT n μ (OUT + 3 * i + 1) = (f i).2.1 ∧
      sr2lakqnTrip f OUT n μ (OUT + 3 * i + 2) = (f i).2.2 := by
  simp only [sr2lakqnTrip]
  refine ⟨?_, ?_, ?_⟩
  · rw [if_pos (show OUT ≤ OUT + 3 * i ∧ OUT + 3 * i < OUT + 3 * n by omega)]
    have e1 : (OUT + 3 * i - OUT) % 3 = 0 := by omega
    have e2 : (OUT + 3 * i - OUT) / 3 = i := by omega
    rw [e1, e2]; simp
  · rw [if_pos (show OUT ≤ OUT + 3 * i + 1 ∧ OUT + 3 * i + 1 < OUT + 3 * n by omega)]
    have e1 : (OUT + 3 * i + 1 - OUT) % 3 = 1 := by omega
    have e2 : (OUT + 3 * i + 1 - OUT) / 3 = i := by omega
    rw [e1, e2]; simp
  · rw [if_pos (show OUT ≤ OUT + 3 * i + 2 ∧ OUT + 3 * i + 2 < OUT + 3 * n by omega)]
    have e1 : (OUT + 3 * i + 2 - OUT) % 3 = 2 := by omega
    have e2 : (OUT + 3 * i + 2 - OUT) / 3 = i := by omega
    rw [e1, e2]; simp

theorem sr2lakqn_trip_out (f : ℕ → ℕ × ℕ × ℕ) (OUT n : ℕ) (μ : ℕ → ℤ) (a : ℕ)
    (ha : a < OUT ∨ OUT + 3 * n ≤ a) : sr2lakqnTrip f OUT n μ a = μ a := by
  simp only [sr2lakqnTrip]; rw [if_neg (show ¬ (OUT ≤ a ∧ a < OUT + 3 * n) by omega)]

/-! ## 2. The frame -/

/-- The encoded frame law `j` (as `sr2lakqbFrW`), from the prefix digits `prd`. -/
def sr2lakqnFrF (prd : ℕ → ℕ) (LP R n base : ℕ) (j : ℕ) : ℕ × ℕ × ℕ :=
  let r := if j = 0 then Nat.factorial n else 272
  if base + j < LP then (1, prd (base + j) % r, R) else (0, 0, R / r)


/-- One slot. Locals: `0 n, 1 nf, 2 base, 3 LP, 4 FR, 5 R, 6 Rqf, 7 Rq, 8 OUT, 9 j, 10 r,
11 rq, 12 q`. -/
def sr2lakqnFrStep (iDiv : ℕ) : Stmt :=
  .ite (v 9 =' k 0) (.set 10 (v 1) ;; .set 11 (v 6)) (.set 10 (k 272) ;; .set 11 (v 7)) ;;
  .ite (v 2 +' v 9 <' v 3)
    (.call iDiv [M (v 4 +' v 2 +' v 9), v 10] 12 ;;
      .store (v 8 +' v 9 +' v 9 +' v 9) (k 1) ;;
      .store (v 8 +' v 9 +' v 9 +' v 9 +' k 1) (M (v 4 +' v 2 +' v 9) -' v 10 *' v 12) ;;
      .store (v 8 +' v 9 +' v 9 +' v 9 +' k 2) (v 5))
    (.store (v 8 +' v 9 +' v 9 +' v 9) (k 0) ;;
      .store (v 8 +' v 9 +' v 9 +' v 9 +' k 1) (k 0) ;;
      .store (v 8 +' v 9 +' v 9 +' v 9 +' k 2) (v 11))

/-- **The laws of a frame**: args `[n, nf, base, LP, FR, R, Rqf, Rq, OUT]`. -/
def sr2lakqnFrBody (iDiv : ℕ) : Stmt := Stmt.for 9 (v 0 +' k 1) (sr2lakqnFrStep iDiv) ;; .set 0 (k 0)

/-- Time of a frame. -/
def sr2lakqnFrT (n Rb : ℕ) : ℕ := (n + 1) * (30 * Rb + 300) + 20

set_option maxHeartbeats 16000000 in
/-- **The frame laws meet** their contract. -/
theorem sr2lakqnFr_meets {lim : Limits} {P : Program} {p iDiv d : ℕ}
    (hp : P[p]? = some (sr2lakqnFrBody iDiv)) (hdiv : P[iDiv]? = some srDivNatBody)
    (hstd : Std lim) {μ : ℕ → ℤ} {n base LP FR R OUT Rb : ℕ} (prd : ℕ → ℕ)
    (hpre : ∀ j < LP, μ (FR + j) = prd j) (hRb : ∀ j < LP, prd j ≤ Rb)
    (hsF : FR + LP ≤ lim.space) (hsO : OUT + 3 * (n + 1) ≤ lim.space)
    (hdj : FR + LP ≤ OUT ∨ OUT + 3 * (n + 1) ≤ FR)
    (hw : ((Rb + R + Nat.factorial n + base + n + 400 : ℕ) : ℤ) + lim.space ≤ lim.word)
    (hd : d + 1 < lim.depth) :
    Meets lim P p d [(n : ℤ), (Nat.factorial n : ℤ), (base : ℤ), (LP : ℤ), (FR : ℤ), (R : ℤ),
        ((R / Nat.factorial n : ℕ) : ℤ), ((R / 272 : ℕ) : ℤ), (OUT : ℤ)] μ
      (sr2lakqnFrT n Rb) fun r μ' => r = 0 ∧
        μ' = sr2lakqnTrip (sr2lakqnFrF prd LP R n base) OUT (n + 1) μ := by
  refine Meets.of_body hp ?_
  unfold sr2lakqnFrBody sr2lakqnFrT
  have hsw := hstd.space_le
  have hc100 := hstd.const_le
  have hsp0 : (0 : ℤ) ≤ lim.space := by positivity
  have hf1 := Nat.factorial_pos n
  have hRqf : R / Nat.factorial n ≤ R := Nat.div_le_self _ _
  have hRq : R / 272 ≤ R := Nat.div_le_self _ _
  push_cast at hw
  have hnW : ((n : ℤ) + 1) ≤ lim.word := by
    have : (n : ℤ) + 1 ≤ lim.space := by
      have : n + 1 ≤ lim.space := by omega
      exact_mod_cast this
    omega
  set F := sr2lakqnFrF prd LP R n base with hF
  set Lf : ℕ → ℤ → ℤ → ℤ → List ℤ := fun j a b c => [(n : ℤ), (Nat.factorial n : ℤ), (base : ℤ),
    (LP : ℤ), (FR : ℤ), (R : ℤ), ((R / Nat.factorial n : ℕ) : ℤ), ((R / 272 : ℕ) : ℤ), (OUT : ℤ),
    (j : ℤ), a, b, c] with hLf
  refine Ends.next ((n + 1) * (30 * Rb + 300) + 8) (Ends.for (fun j σ => ∃ a b c : ℤ,
      σ = ⟨frame (Lf j a b c), sr2lakqnTrip F OUT j μ⟩)
      (n + 1) (30 * Rb + 290) ?st ?rd ?dn ?bd (by push_cast; exact hnW)
      (by simp only [Expr.cost]; ring_nf; omega))
    (by ring_nf; omega)
  case st =>
    refine ⟨0, 0, 0, ?_⟩
    rw [sr2lakqn_trip_zero]
    simp only [State.mk.injEq, and_true]
    funext i
    simp only [frame, Function.update_apply, hLf]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp
  case bd =>
    rintro j σ - - ⟨a, b, c, rfl⟩
    simp [hLf, abs_le]
    constructorm* _ ∧ _ <;> omega
  case dn =>
    rintro σ - ⟨a, b, c, rfl⟩
    exact Ends.setLast ⟨by simp, rfl⟩ (by simp; omega) (by simp only [Expr.cost]; omega)
  case rd =>
    rintro j σ hj - ⟨a, b, c, rfl⟩
    have hjn : j ≤ n := by omega
    set rv : ℕ := if j = 0 then Nat.factorial n else 272 with hrv
    set qv : ℕ := if j = 0 then R / Nat.factorial n else R / 272 with hqv
    have hrv1 : 1 ≤ rv := by rw [hrv]; split_ifs <;> omega
    have hrvW : rv ≤ Nat.factorial n + 272 := by rw [hrv]; split_ifs <;> omega
    have hqvR : qv ≤ R := by rw [hqv]; split_ifs <;> omega
    have hFj : F j = if base + j < LP then (1, prd (base + j) % rv, R) else (0, 0, R / rv) := by
      rw [hF]; rfl
    have hqvF : qv = R / rv := by rw [hqv, hrv]; split_ifs <;> rfl
    -- the second branch, from the normalized state
    have key : ∀ c : ℤ, Ends lim P d (.ite (Light.v 2 +' Light.v 9 <' Light.v 3)
        (.call iDiv [M (Light.v 4 +' Light.v 2 +' Light.v 9), Light.v 10] 12 ;;
          .store (Light.v 8 +' Light.v 9 +' Light.v 9 +' Light.v 9) (k 1) ;;
          .store (Light.v 8 +' Light.v 9 +' Light.v 9 +' Light.v 9 +' k 1)
            (M (Light.v 4 +' Light.v 2 +' Light.v 9) -' Light.v 10 *' Light.v 12) ;;
          .store (Light.v 8 +' Light.v 9 +' Light.v 9 +' Light.v 9 +' k 2) (Light.v 5))
        (.store (Light.v 8 +' Light.v 9 +' Light.v 9 +' Light.v 9) (k 0) ;;
          .store (Light.v 8 +' Light.v 9 +' Light.v 9 +' Light.v 9 +' k 1) (k 0) ;;
          .store (Light.v 8 +' Light.v 9 +' Light.v 9 +' Light.v 9 +' k 2) (Light.v 11)))
        ⟨frame (Lf j rv qv c), sr2lakqnTrip F OUT j μ⟩ (30 * Rb + 270)
        (fun σ' => σ'.loc 9 = j ∧ ∃ a b c : ℤ, { σ' with loc := Function.update σ'.loc 9 (j + 1) } =
          ⟨frame (Lf (j + 1) a b c), sr2lakqnTrip F OUT (j + 1) μ⟩) := by
      intro c
      have hsafe : Cond.Safe lim ⟨frame (Lf j rv qv c), sr2lakqnTrip F OUT j μ⟩
          (Light.v 2 +' Light.v 9 <' Light.v 3) := by
        simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, frame, hLf, List.getD_cons_succ,
          List.getD_cons_zero, Limits.Addr, true_and, abs_le]
        constructorm* _ ∧ _ <;> first | trivial | omega
      by_cases hl : base + j < LP
      · have hpj := hpre (base + j) hl
        have hRj := hRb (base + j) hl
        have hmem : sr2lakqnTrip F OUT j μ (FR + (base + j)) = (prd (base + j) : ℤ) := by
          rw [sr2lakqn_trip_out _ _ _ _ _ (by omega), hpj]
        have hlp : sr2lakqnTrip F OUT j μ ((FR : ℤ) + (base : ℤ) + (j : ℤ)).toNat =
            (prd (base + j) : ℤ) := by
          rw [show ((FR : ℤ) + (base : ℤ) + (j : ℤ)).toNat = FR + (base + j) by omega]; exact hmem
        have hq : prd (base + j) / rv ≤ Rb := le_trans (Nat.div_le_self _ _) hRj
        have hdv := srDivNat_meets (lim := lim) (d := d + 1) (μ := sr2lakqnTrip F OUT j μ)
          (a := prd (base + j)) (b := rv) hdiv hrv1 (by push_cast; omega)
        refine Ends.iteLast (fun _ => ?_) (fun hc => absurd ?_ hc) hsafe (by light_time)
        · refine Ends.callToThen hdv ?_ ?_ (by omega) ?_
          · rintro r μ'' ⟨rfl, hr⟩
            have hmod : (prd (base + j) : ℤ) - (rv : ℤ) * r = ((prd (base + j) % rv : ℕ) : ℤ) := by
              rw [hr]; have := Nat.div_add_mod (prd (base + j)) rv; push_cast
              have h2 : ((prd (base + j) : ℕ) : ℤ) = (rv : ℤ) * ((prd (base + j) / rv : ℕ) : ℤ) +
                  ((prd (base + j) % rv : ℕ) : ℤ) := by exact_mod_cast this.symm
              push_cast at h2; linarith
            have hm : prd (base + j) % rv < rv := Nat.mod_lt _ (by omega)
            have hr0 : (0 : ℤ) ≤ r := by rw [hr]; positivity
            have hr1 : (rv : ℤ) * r ≤ (prd (base + j) : ℤ) := by
              have := hmod; have : (0 : ℤ) ≤ ((prd (base + j) % rv : ℕ) : ℤ) := by positivity
              linarith
            refine Ends.storeToThen (OUT + 3 * j) 1 ?_ ?_
              (by simp only [Expr.cost, Cond.cost, srDivNatSteps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
            rotate_left
            · simp only [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, hLf, setLocal,
                List.getD_cons_succ, List.getD_cons_zero, Limits.Addr, true_and, abs_le]
              constructorm* _ ∧ _ <;> first | trivial | omega
            refine Ends.storeToThen (OUT + 3 * j + 1) ((prd (base + j) % rv : ℕ) : ℤ) ?_ ?_
              (by simp only [Expr.cost, Cond.cost, srDivNatSteps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
            rotate_left
            · have hlp' : Function.update (sr2lakqnTrip F OUT j μ) (OUT + 3 * j) 1
                  ((FR : ℤ) + (base : ℤ) + (j : ℤ)).toNat = (prd (base + j) : ℤ) := by
                rw [Function.update_of_ne (by omega), hlp]
              simp only [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, hLf, setLocal,
                List.getD_cons_succ, List.getD_cons_zero, Limits.Addr, true_and, abs_le, hlp',
                Nat.cast_ofNat]
              rw [hmod]
              have hb2 : (((prd (base + j) % rv : ℕ) : ℤ)) < rv := by exact_mod_cast hm
              have hb3 : (rv : ℤ) * r ≤ (Rb : ℤ) := by
                have : (prd (base + j) : ℤ) ≤ Rb := by exact_mod_cast hRj
                linarith
              have hb4 : (0 : ℤ) ≤ (rv : ℤ) * r := by positivity
              constructorm* _ ∧ _ <;> first | trivial | omega
            refine Ends.storeTo (OUT + 3 * j + 2) (R : ℤ) ?_ ?_
              (by simp only [Expr.cost, Cond.cost, srDivNatSteps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
            · refine ⟨by simp [hLf, setLocal], ?_⟩
              refine ⟨rv, qv, r, ?_⟩
              simp only [State.mk.injEq]
              refine ⟨?_, ?_⟩
              · funext i
                simp only [frame, Function.update_apply, hLf, setLocal]
                rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp
              · rw [← sr2lakqn_trip_succ, hFj, if_pos hl]; simp
            · simp only [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, hLf, setLocal,
                List.getD_cons_succ, List.getD_cons_zero, Limits.Addr, true_and, abs_le,
                Nat.cast_ofNat]
              constructorm* _ ∧ _ <;> first | trivial | omega
          · simp [hLf, hlp, Limits.Addr, abs_le]; omega
          · simp only [Expr.cost, Cond.cost, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, srDivNatSteps]
            omega
        · simp only [Cond.Holds, Expr.val, Op.eval, frame, hLf, List.getD_cons_succ,
            List.getD_cons_zero]
          exact_mod_cast hl
      · refine Ends.iteLast (fun hc => absurd hc ?_) (fun _ => ?_) hsafe (by light_time)
        · simp only [Cond.Holds, Expr.val, Op.eval, frame, hLf, List.getD_cons_succ,
            List.getD_cons_zero]
          exact_mod_cast hl
        refine Ends.storeToThen (OUT + 3 * j) 0 ?_ ?_ (by light_time)
        rotate_left
        · simp only [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, hLf,
            List.getD_cons_succ, List.getD_cons_zero, Limits.Addr, true_and, abs_le]
          constructorm* _ ∧ _ <;> first | trivial | omega
        refine Ends.storeToThen (OUT + 3 * j + 1) 0 ?_ ?_ (by light_time)
        rotate_left
        · simp only [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, hLf,
            List.getD_cons_succ, List.getD_cons_zero, Limits.Addr, true_and, abs_le,
            Nat.cast_ofNat]
          constructorm* _ ∧ _ <;> first | trivial | omega
        refine Ends.storeTo (OUT + 3 * j + 2) (qv : ℤ) ?_ ?_ (by light_time)
        · refine ⟨by simp [hLf], ?_⟩
          refine ⟨rv, qv, c, ?_⟩
          simp only [State.mk.injEq]
          refine ⟨?_, ?_⟩
          · funext i
            simp only [frame, Function.update_apply, hLf]
            rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp
          · rw [← sr2lakqn_trip_succ, hFj, if_neg hl, hqvF]; simp
        · simp only [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, hLf,
            List.getD_cons_succ, List.getD_cons_zero, Limits.Addr, true_and, abs_le,
            Nat.cast_ofNat]
          constructorm* _ ∧ _ <;> first | trivial | omega
    unfold sr2lakqnFrStep
    refine Ends.next 20 ?_ (by omega)
    have hsafe0 : Cond.Safe lim ⟨frame (Lf j a b c), sr2lakqnTrip F OUT j μ⟩
        (Light.v 9 =' k 0) := by simp [hLf]; omega
    refine Ends.iteLast (fun h0 => ?_) (fun h0 => ?_) hsafe0 (by light_time)
    · have hj0 : j = 0 := by simpa [hLf] using h0
      refine Ends.setThen (Ends.set (by simp [hLf]) (by light_time) ?_) (by simp [hLf])
        (by light_time)
      convert key c using 2
      · simp only [State.mk.injEq, and_true]
        funext i
        simp only [frame, Function.update_apply, hLf, Expr.val]
        rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [hrv, hqv, hj0]
      · omega
    · have hj0 : j ≠ 0 := by simpa [hLf] using h0
      refine Ends.setThen (Ends.set (by simp [hLf]) (by light_time) ?_) (by simp; omega)
        (by light_time)
      convert key c using 2
      · simp only [State.mk.injEq, and_true]
        funext i
        simp only [frame, Function.update_apply, hLf, Expr.val]
        rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp [hrv, hqv, hj0]
      · omega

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
# W16(a) affine kind RAM, class tests: the law of a linear form (`ModSr2LayAffineKindRamQNForm`)

Prefix `sr2lakqn` (E4c). The coordinate laws `E_q`, `J_c`, `PO_r` of `sr2lakqbWs` are laws of
linear forms `c0 + Σ_{i<n} coef_i · (digit (base + i) mod 17)` (`sr2lakqbForm`). The procedure
`sr2lakqnFormBody iDiv`, args `[n, COEF, base, c0, LP, FR, OUT]` (`COEF[i] = coef i < 17`, the
prefix digits at `FR`, `LP = |pre|`), writes the encoded law
`(kd, x, w) = (0, 0, 1)` (some free digit with a nonzero coefficient) or `(1, A mod 17, 17)`
(`A = c0 + Σ_{coef_i ≠ 0} coef_i (pre_{base+i} mod 17)`) at `OUT, OUT+1, OUT+2`
(`sr2lakqnForm_meets`). `sr2lakqn_form_enc` identifies it with `sr2lakqbForm`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Math -/

/-- Some free digit has a nonzero coefficient. -/
def sr2lakqnFU (coef : ℕ → ℕ) (n base LP : ℕ) : Prop := ∃ i < n, coef i ≠ 0 ∧ LP ≤ base + i

instance (coef : ℕ → ℕ) (n base LP : ℕ) : Decidable (sr2lakqnFU coef n base LP) := by
  unfold sr2lakqnFU; infer_instance

/-- The fixed part of the form after the first `j` terms. -/
def sr2lakqnFA (coef pre : ℕ → ℕ) (base LP c0 j : ℕ) : ℕ :=
  c0 + ∑ i ∈ range j, if coef i ≠ 0 ∧ base + i < LP then coef i * (pre (base + i) % 17) else 0

/-- The encoded law of the form. -/
def sr2lakqnFL (coef pre : ℕ → ℕ) (n base LP c0 : ℕ) : ℕ × ℕ × ℕ :=
  if sr2lakqnFU coef n base LP then (0, 0, 1) else (1, sr2lakqnFA coef pre base LP c0 n % 17, 17)

theorem sr2lakqn_fa_le (coef pre : ℕ → ℕ) (base LP c0 : ℕ) (hc : ∀ i, coef i < 17) (j : ℕ) :
    sr2lakqnFA coef pre base LP c0 j ≤ c0 + 256 * j := by
  unfold sr2lakqnFA
  have : ∑ i ∈ range j, (if coef i ≠ 0 ∧ base + i < LP then coef i * (pre (base + i) % 17) else 0)
      ≤ ∑ _i ∈ range j, 256 := sum_le_sum fun i _ => by
    split_ifs
    · have h1 := hc i
      have h2 : pre (base + i) % 17 < 17 := Nat.mod_lt _ (by norm_num)
      nlinarith
    · exact Nat.zero_le _
  simp only [sum_const, card_range, smul_eq_mul] at this
  omega

theorem sr2lakqn_list_sum {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∀ n, ((List.range n).map g).sum = ∑ i ∈ range n, g i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sr2lakqn_list_sum g n, sum_range_succ]
    simp

/-- **The encoded form law is `sr2lakqbForm`.** -/
theorem sr2lakqn_form_enc (pre : List ℕ) (coef : ℕ → ℕ) (n base c0 : ℕ) (hc : ∀ i, coef i < 17) :
    sr2lakqbForm pre (c0 : ZMod 17) ((List.range n).map fun i => ((coef i : ZMod 17), base + i)) =
      if sr2lakqnFU coef n base pre.length then Sr2lakqbOm.unif 1
      else Sr2lakqbOm.pt (sr2lakqnFA coef (fun j => pre.getD j 0) base pre.length c0 n % 17) 17 := by
  unfold sr2lakqbForm
  have hany : ((List.range n).map fun i => ((coef i : ZMod 17), base + i)).any
      (fun p => decide (p.1 ≠ 0 ∧ pre.length ≤ p.2)) = true ↔ sr2lakqnFU coef n base pre.length := by
    simp only [List.any_map, List.any_eq_true, List.mem_range, Function.comp, decide_eq_true_eq,
      sr2lakqnFU]
    constructor
    · rintro ⟨i, hi, h1, h2⟩
      refine ⟨i, hi, fun h => h1 (by rw [h]; rfl), h2⟩
    · rintro ⟨i, hi, h1, h2⟩
      refine ⟨i, hi, fun h => h1 ?_, h2⟩
      exact Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).1 h) (hc i)
  by_cases hU : sr2lakqnFU coef n base pre.length
  · rw [if_pos (hany.2 hU), if_pos hU]
  · rw [if_neg (fun h => hU (hany.1 h)), if_neg hU]
    congr 1
    rw [← ZMod.val_natCast (n := 17)]
    congr 1
    unfold sr2lakqnFA
    rw [List.map_map, sr2lakqn_list_sum]
    push_cast
    congr 1
    refine sum_congr rfl fun i hi => ?_
    simp only [Function.comp]
    by_cases h0 : coef i = 0
    · simp [h0]
    · have hlt : base + i < pre.length := by
        by_contra h; exact hU ⟨i, mem_range.1 hi, h0, by omega⟩
      rw [if_pos ⟨h0, hlt⟩]

/-! ## 2. The procedure -/

/-- One term. Locals: `0 n, 1 COEF, 2 base, 3 c0, 4 LP, 5 FR, 6 OUT, 7 i, 8 acc, 9 unif, 10 q`. -/
def sr2lakqnFormStep (iDiv : ℕ) : Stmt :=
  .ite (M (v 1 +' v 7) =' k 0) .skip
    (.ite (v 2 +' v 7 <' v 4)
      (.call iDiv [M (v 5 +' v 2 +' v 7), k 17] 10 ;;
        .set 8 (v 8 +' M (v 1 +' v 7) *' (M (v 5 +' v 2 +' v 7) -' k 17 *' v 10)))
      (.set 9 (k 1)))

/-- **The law of a linear form**: args `[n, COEF, base, c0, LP, FR, OUT]`. -/
def sr2lakqnFormBody (iDiv : ℕ) : Stmt :=
  .set 8 (v 3) ;; .set 9 (k 0) ;; Stmt.for 7 (v 0) (sr2lakqnFormStep iDiv) ;;
  .ite (v 9 =' k 0)
    (.call iDiv [v 8, k 17] 10 ;; .store (v 6) (k 1) ;; .store (v 6 +' k 1) (v 8 -' k 17 *' v 10) ;;
      .store (v 6 +' k 2) (k 17))
    (.store (v 6) (k 0) ;; .store (v 6 +' k 1) (k 0) ;; .store (v 6 +' k 2) (k 1)) ;;
  .set 0 (k 0)

/-- Time of the form law. -/
def sr2lakqnFormT (n Rb c0 : ℕ) : ℕ := n * (30 * Rb + 8500) + 30 * c0 + 300

/-- The flag after `j` terms. -/
def sr2lakqnFUj (coef : ℕ → ℕ) (base LP j : ℕ) : ℕ :=
  if ∃ i < j, coef i ≠ 0 ∧ LP ≤ base + i then 1 else 0

theorem sr2lakqn_fu_succ (coef : ℕ → ℕ) (base LP j : ℕ) (h0 : coef j ≠ 0) (hl : LP ≤ base + j) :
    sr2lakqnFUj coef base LP (j + 1) = 1 := by
  unfold sr2lakqnFUj; rw [if_pos ⟨j, by omega, h0, hl⟩]

theorem sr2lakqn_fu_same (coef : ℕ → ℕ) (base LP j : ℕ) (h : coef j = 0 ∨ base + j < LP) :
    sr2lakqnFUj coef base LP (j + 1) = sr2lakqnFUj coef base LP j := by
  unfold sr2lakqnFUj
  congr 1
  apply propext
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    refine ⟨i, ?_, h1, h2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact hi
    · rcases h with h | h
      · exact absurd h h1
      · omega
  · rintro ⟨i, hi, h1, h2⟩; exact ⟨i, by omega, h1, h2⟩

theorem sr2lakqn_fa_succ (coef pre : ℕ → ℕ) (base LP c0 j : ℕ) :
    sr2lakqnFA coef pre base LP c0 (j + 1) = sr2lakqnFA coef pre base LP c0 j +
      if coef j ≠ 0 ∧ base + j < LP then coef j * (pre (base + j) % 17) else 0 := by
  unfold sr2lakqnFA; rw [sum_range_succ]; ring

set_option maxHeartbeats 8000000 in
/-- **The form law meets** its contract. -/
theorem sr2lakqnForm_meets {lim : Limits} {P : Program} {p iDiv d : ℕ}
    (hp : P[p]? = some (sr2lakqnFormBody iDiv)) (hdiv : P[iDiv]? = some srDivNatBody)
    (hstd : Std lim) {μ : ℕ → ℤ} {n COEF base c0 LP FR OUT Rb : ℕ} (coef prd : ℕ → ℕ)
    (hcoef : ∀ i < n, μ (COEF + i) = coef i) (hc17 : ∀ i, coef i < 17)
    (hpre : ∀ j < LP, μ (FR + j) = prd j) (hRb : ∀ j < LP, prd j ≤ Rb)
    (hsC : COEF + n ≤ lim.space) (hsF : FR + LP ≤ lim.space) (hsO : OUT + 3 ≤ lim.space)
    (hw : ((c0 + 256 * n + Rb + base + n + 100 : ℕ) : ℤ) + lim.space ≤ lim.word) (hd : d + 1 < lim.depth) :
    Meets lim P p d [(n : ℤ), (COEF : ℤ), (base : ℤ), (c0 : ℤ), (LP : ℤ), (FR : ℤ), (OUT : ℤ)] μ
      (sr2lakqnFormT n Rb c0) fun r μ' => r = 0 ∧
        μ' OUT = ((sr2lakqnFL coef prd n base LP c0).1 : ℤ) ∧
        μ' (OUT + 1) = ((sr2lakqnFL coef prd n base LP c0).2.1 : ℤ) ∧
        μ' (OUT + 2) = ((sr2lakqnFL coef prd n base LP c0).2.2 : ℤ) ∧
        ∀ a, (a < OUT ∨ OUT + 3 ≤ a) → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lakqnFormBody sr2lakqnFormT
  have hsw := hstd.space_le
  have hsp0 : (0 : ℤ) ≤ lim.space := by positivity
  push_cast at hw
  have hnW : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  have hFAle := sr2lakqn_fa_le coef prd base LP c0 hc17
  set Lf : ℕ → ℕ → ℕ → ℤ → List ℤ := fun j a u q => [(n : ℤ), (COEF : ℤ), (base : ℤ), (c0 : ℤ),
    (LP : ℤ), (FR : ℤ), (OUT : ℤ), (j : ℤ), (a : ℤ), (u : ℤ), q] with hLf
  refine Ends.setThen (Ends.setThen ?_ (by light_side) (by light_time)) (by light_side)
    (by light_time)
  refine Ends.next (n * (30 * Rb + 7993) + 6) (Ends.for (fun j σ => ∃ q : ℤ,
      σ = ⟨frame (Lf j (sr2lakqnFA coef prd base LP c0 j) (sr2lakqnFUj coef base LP j) q), μ⟩)
      n (30 * Rb + 7985) ?st ?rd ?dn ?bd hnW (by simp only [Expr.cost]; ring_nf; omega))
    (by simp only [Expr.cost]; ring_nf; omega)
  case st =>
    refine ⟨0, ?_⟩
    simp only [State.mk.injEq, and_true]
    funext i
    simp only [frame, Function.update_apply, hLf]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      simp [sr2lakqnFA, sr2lakqnFUj]
  case bd => rintro j σ - - ⟨q, rfl⟩; simp [hLf]
  case rd =>
    rintro j σ hj - ⟨q, rfl⟩
    have hcj := hcoef j hj
    have hc1 := hc17 j
    have hlc : μ ((COEF : ℤ) + (j : ℤ)).toNat = (coef j : ℤ) := by
      rw [toNat_natCast_add_natCast]; exact hcj
    have hFAj := hFAle j
    have hFAj1 := hFAle (j + 1)
    unfold sr2lakqnFormStep
    by_cases h0 : coef j = 0
    · refine Ends.iteLast (fun _ => Ends.skip ?_) (fun hc => absurd ?_ hc) ?_ (by light_time)
      · refine ⟨by simp [hLf], q, ?_⟩
        simp only [State.mk.injEq, and_true]
        funext i
        simp only [frame, Function.update_apply, hLf]
        rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
          simp [sr2lakqn_fa_succ, h0, sr2lakqn_fu_same coef base LP j (Or.inl h0)]
      · simp [hLf, hlc, hcj, h0]
      · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, frame, hLf, List.getD_cons_succ,
          List.getD_cons_zero, Limits.Addr, true_and, abs_le]
        constructorm* _ ∧ _ <;> first | trivial | omega
    · have hsafe : Cond.Safe lim ⟨frame (Lf j (sr2lakqnFA coef prd base LP c0 j)
          (sr2lakqnFUj coef base LP j) q), μ⟩ (M (Light.v 1 +' Light.v 7) =' k 0) := by
        simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, frame, hLf, List.getD_cons_succ,
          List.getD_cons_zero, Limits.Addr, true_and, abs_le]
        constructorm* _ ∧ _ <;> first | trivial | omega
      refine Ends.iteLast (fun hc => absurd hc ?_) (fun _ => ?_) hsafe (by light_time)
      · simp only [Cond.Holds, Expr.val, Op.eval, frame, hLf, List.getD_cons_succ,
          List.getD_cons_zero, hlc]
        exact_mod_cast h0
      by_cases hl : base + j < LP
      · have hpj := hpre (base + j) hl
        have hRj := hRb (base + j) hl
        have hlp : μ ((FR : ℤ) + (base : ℤ) + (j : ℤ)).toNat = (prd (base + j) : ℤ) := by
          rw [show ((FR : ℤ) + (base : ℤ) + (j : ℤ)).toNat = FR + (base + j) by omega]; exact hpj
        have hq17 : prd (base + j) / 17 ≤ Rb := le_trans (Nat.div_le_self _ _) hRj
        have hdv := srDivNat_meets (lim := lim) (d := d + 1) (μ := μ) (a := prd (base + j))
          (b := 17) hdiv (by norm_num) (by push_cast; omega)
        refine Ends.iteLast (fun _ => ?_) (fun hc => absurd ?_ hc) ?_ (by light_time)
        · refine Ends.callToThen hdv ?_ ?_ (by omega) ?_
          · rintro r μ'' ⟨rfl, hr⟩
            have hmod : (prd (base + j) : ℤ) - 17 * r = ((prd (base + j) % 17 : ℕ) : ℤ) := by
              rw [hr]; have := Nat.div_add_mod (prd (base + j)) 17; push_cast; omega
            have hFA1 : sr2lakqnFA coef prd base LP c0 (j + 1) =
                sr2lakqnFA coef prd base LP c0 j + coef j * (prd (base + j) % 17) := by
              rw [sr2lakqn_fa_succ, if_pos ⟨h0, hl⟩]
            have hm17 : prd (base + j) % 17 < 17 := Nat.mod_lt _ (by norm_num)
            refine Ends.set ?_ (by light_time [srDivNatSteps]) ?_
            · simp only [Expr.Safe, Expr.val, Op.eval, frame, hLf, setLocal, List.getD_cons_succ,
                List.getD_cons_zero, hlc, hlp, Limits.Addr, true_and, abs_le, Nat.cast_ofNat]
              rw [show (prd (base + j) : ℤ) - 17 * r = ((prd (base + j) % 17 : ℕ) : ℤ) from hmod]
              have hprod : (coef j : ℤ) * ((prd (base + j) % 17 : ℕ) : ℤ) ≤ 256 := by
                have : coef j * (prd (base + j) % 17) ≤ 256 := by nlinarith
                exact_mod_cast this
              have hp0 : (0 : ℤ) ≤ (coef j : ℤ) * ((prd (base + j) % 17 : ℕ) : ℤ) := by positivity
              have hr0 : (0 : ℤ) ≤ r := by rw [hr]; positivity
              have hr1 : 17 * r ≤ (prd (base + j) : ℤ) := by omega
              constructorm* _ ∧ _ <;> first | trivial | omega
            · refine ⟨by simp [hLf], r, ?_⟩
              simp only [State.mk.injEq, and_true]
              funext i
              simp only [frame, Function.update_apply, hLf, setLocal, Expr.val, Op.eval,
                List.getD_cons_succ, List.getD_cons_zero, hlc, hlp, Nat.cast_ofNat]
              rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
                simp [hFA1, sr2lakqn_fu_same coef base LP j (Or.inr hl), hmod]
          · simp [hLf, hlp, Limits.Addr, abs_le]; omega
          · light_time [srDivNatSteps]
        · simp only [Cond.Holds, Expr.val, Op.eval, frame, hLf, List.getD_cons_succ,
            List.getD_cons_zero]
          exact_mod_cast hl
        · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, frame, hLf, List.getD_cons_succ,
            List.getD_cons_zero, Limits.Addr, true_and, abs_le]
          constructorm* _ ∧ _ <;> first | trivial | omega
      · refine Ends.iteLast (fun hc => absurd hc ?_) (fun _ => ?_) ?_ (by light_time)
        · simp only [Cond.Holds, Expr.val, Op.eval, frame, hLf, List.getD_cons_succ,
            List.getD_cons_zero]
          exact_mod_cast hl
        · refine Ends.set (by simp; omega) (by light_time) ⟨by simp [hLf], q, ?_⟩
          simp only [State.mk.injEq, and_true]
          funext i
          simp only [frame, Function.update_apply, hLf, Expr.val]
          rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
            simp [sr2lakqn_fa_succ, hl, sr2lakqn_fu_succ coef base LP j h0 (by omega)]
        · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, frame, hLf, List.getD_cons_succ,
            List.getD_cons_zero, Limits.Addr, true_and, abs_le]
          constructorm* _ ∧ _ <;> first | trivial | omega
  case dn =>
    rintro σ - ⟨q, rfl⟩
    have hFAn := hFAle n
    have hFU : sr2lakqnFUj coef base LP n = if sr2lakqnFU coef n base LP then 1 else 0 := rfl
    have hO0 : OUT < lim.space := by omega
    by_cases hU : sr2lakqnFU coef n base LP
    · have hu1 : sr2lakqnFUj coef base LP n = 1 := by rw [hFU, if_pos hU]
      rw [hu1]
      refine Ends.iteThen (fun hc => absurd hc (by simp [hLf])) (fun _ => ?_) (by simp [hLf]; omega)
        (by light_time)
      light_store OUT 0 using hLf
      light_store (OUT + 1) 0 using hLf
      light_store (OUT + 2) 1 using hLf
      light_set 0 using hLf
      simp only [sr2lakqnFL, if_pos hU]
      refine ⟨by simp [setLocal, hLf], ?_, ?_, ?_, fun a ha => ?_⟩
      · simp [Function.update_apply]
      · simp [Function.update_apply]
      · simp [Function.update_apply]
      · simp only [Function.update_apply]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · have hu0 : sr2lakqnFUj coef base LP n = 0 := by rw [hFU, if_neg hU]
      rw [hu0]
      refine Ends.iteThen (fun _ => ?_) (fun hc => absurd (by simp [hLf]) hc) (by simp [hLf]; omega)
        (by light_time)
      have hdv := srDivNat_meets (lim := lim) (d := d + 1) (μ := μ)
        (a := sr2lakqnFA coef prd base LP c0 n) (b := 17) hdiv (by norm_num) (by push_cast; omega)
      have hst : srDivNatSteps (sr2lakqnFA coef prd base LP c0 n) 17 ≤ 30 * c0 + 452 * n + 35 := by
        unfold srDivNatSteps; omega
      light_call hdv using hLf with r μ'' ⟨hμ, hr⟩
      subst hμ
      have hmod : (sr2lakqnFA coef prd base LP c0 n : ℤ) - 17 * r =
          ((sr2lakqnFA coef prd base LP c0 n % 17 : ℕ) : ℤ) := by
        rw [hr]; have := Nat.div_add_mod (sr2lakqnFA coef prd base LP c0 n) 17; push_cast; omega
      have hr0 : (0 : ℤ) ≤ r := by rw [hr]; positivity
      have hm17 : sr2lakqnFA coef prd base LP c0 n % 17 < 17 := Nat.mod_lt _ (by norm_num)
      light_store OUT 1 using hLf
      light_store (OUT + 1) ((sr2lakqnFA coef prd base LP c0 n % 17 : ℕ) : ℤ) using hLf, hmod
      light_store (OUT + 2) 17 using hLf
      light_set 0 using hLf
      simp only [sr2lakqnFL, if_neg hU]
      refine ⟨by simp [setLocal, hLf], ?_, ?_, ?_, fun a ha => ?_⟩
      · simp [Function.update_apply]
      · simp [Function.update_apply]
      · simp [Function.update_apply]
      · simp only [Function.update_apply]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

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
# W16(a) affine kind RAM, class tests: the encoded coordinate laws of a block (`ModSr2LayAffineKindRamQNWsL`)

Prefix `sr2lakqn` (E4c). Math only. The coordinate laws `sr2lakqbWs lay τ pre β` of block `β`,
encoded as triples (`sr2lakqnEnc`), are the list `sr2lakqnWsE w` of eleven segments. It depends on
the per-block scalars and the digit functions collected in `w : Sr2lakqnWP`:

1. the `R` frame (`sr2lakqnFrF`), 2. the `D` frame or `nF + 1` triples `(1, 0, R)`, 3. the flag,
4.–6. the same for the omitted frames, 7. `E_q` forms (`sr2lakqnFL` over the `dx` digits),
8. `AP` and 9. `TP` bit differences (`sr2lakqnSub17`), 10. `J_c` (a `dx` digit or a form),
11. `PO_r` forms (over the pure input weights `pw`).

`sr2lakqn_ws_enc`: `(sr2lakqbWs lay τ pre β).map sr2lakqnEnc = sr2lakqnWsE (sr2lakqnWPOf …)`.
`sr2lakqn_trip_app` composes triples written segment by segment.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. The scalars of a block -/

/-- The per-block scalars and digit functions of the Ws writer. -/
structure Sr2lakqnWP where
  nF : ℕ
  nO : ℕ
  ap : ℕ
  tp : ℕ
  nJ : ℕ
  rho : ℕ
  R : ℕ
  LP : ℕ
  FRb : ℕ
  FDb : ℕ
  ORb : ℕ
  ODb : ℕ
  eqF : Bool
  eqO : Bool
  dX : ℕ
  offnF : ℕ
  offnJ : ℕ
  OffT : ℕ
  dIn : ℕ
  OffP : ℕ
  offrho : ℕ
  prd : ℕ → ℕ
  dxd : ℕ → ℕ
  apR : ℕ → ℕ
  apD : ℕ → ℕ
  tpR : ℕ → ℕ
  tpD : ℕ → ℕ
  spR : ℕ → ℕ
  spD : ℕ → ℕ
  pw : ℕ → ℕ

/-- `(a − b) mod 17` without division, for `a, b < 17`. -/
def sr2lakqnSub17 (a b : ℕ) : ℕ := if b ≤ a then a - b else a + 17 - b

theorem sr2lakqn_sub17_cast {a b : ℕ} (hb : b < 17) :
    ((sr2lakqnSub17 a b : ℕ) : ZMod 17) = (a : ZMod 17) - (b : ZMod 17) := by
  unfold sr2lakqnSub17
  split_ifs with h
  · rw [Nat.cast_sub h]
  · rw [show a + 17 - b = a + (17 - b) by omega, Nat.cast_add, Nat.cast_sub hb.le]
    rw [show ((17 : ℕ) : ZMod 17) = 0 by decide]; ring

theorem sr2lakqn_sub17_lt {a b : ℕ} (ha : a < 17) (hb : b < 17) : sr2lakqnSub17 a b < 17 := by
  unfold sr2lakqnSub17; split_ifs <;> omega

theorem sr2lakqn_sub17_val {a b : ℕ} (ha : a < 17) (hb : b < 17) :
    ((a : ZMod 17) - (b : ZMod 17)).val = sr2lakqnSub17 a b := by
  rw [← sr2lakqn_sub17_cast hb, ZMod.val_natCast, Nat.mod_eq_of_lt (sr2lakqn_sub17_lt ha hb)]

section Seg

variable (w : Sr2lakqnWP)

/-- Segments 1–3: the fixed frames and their flag. -/
def sr2lakqnSgF : List (ℕ × ℕ × ℕ) :=
  (List.range (w.nF + 1)).map (sr2lakqnFrF w.prd w.LP w.R w.nF w.FRb) ++
    (List.range (w.nF + 1)).map (fun j =>
      if w.eqF then (1, 0, w.R) else sr2lakqnFrF w.prd w.LP w.R w.nF w.FDb j) ++
    [(1, if w.eqF then 1 else 0, 1)]

/-- Segments 4–6: the omitted frames and their flag. -/
def sr2lakqnSgO : List (ℕ × ℕ × ℕ) :=
  (List.range (w.nO + 1)).map (sr2lakqnFrF w.prd w.LP w.R w.nO w.ORb) ++
    (List.range (w.nO + 1)).map (fun j =>
      if w.eqO then (1, 0, w.R) else sr2lakqnFrF w.prd w.LP w.R w.nO w.ODb j) ++
    [(1, if w.eqO then 1 else 0, 1)]

/-- Segment 7: the `E_q` forms. -/
def sr2lakqnSgE : List (ℕ × ℕ × ℕ) :=
  (List.range w.nF).map fun q => sr2lakqnFL w.dxd w.prd w.dX ((w.offnF + q) * w.dX) w.LP 0

/-- Segments 8–9: the label bit differences. -/
def sr2lakqnSgL : List (ℕ × ℕ × ℕ) :=
  (List.range w.ap).map (fun c => (1, sr2lakqnSub17 (w.apR c) (w.apD c), 1)) ++
    (List.range w.tp).map (fun c => (1, sr2lakqnSub17 (w.tpR c) (w.tpD c), 1))

/-- The `J_c` triple. -/
def sr2lakqnJF (c : ℕ) : ℕ × ℕ × ℕ :=
  if w.offnJ + c < w.dX then (1, w.dxd (w.offnJ + c), 17)
  else sr2lakqnFL w.dxd w.prd w.dX (w.OffT + (w.offnJ + c - w.dX) * w.dX) w.LP
    (sr2lakqnSub17 (w.spR (w.offnJ + c - w.dX)) (w.spD (w.offnJ + c - w.dX)))

/-- Segments 10–11: the `J_c` and `PO_r` laws. -/
def sr2lakqnSgJ : List (ℕ × ℕ × ℕ) :=
  (List.range w.nJ).map (sr2lakqnJF w) ++
    (List.range w.rho).map fun r => sr2lakqnFL w.pw w.prd w.dIn (w.OffP + (w.offrho + r) * w.dIn) w.LP 0

/-- **The encoded coordinate laws** of a block. -/
def sr2lakqnWsE : List (ℕ × ℕ × ℕ) :=
  sr2lakqnSgF w ++ sr2lakqnSgO w ++ sr2lakqnSgE w ++ sr2lakqnSgL w ++ sr2lakqnSgJ w

theorem sr2lakqn_wsE_length : (sr2lakqnWsE w).length =
    2 * (w.nF + 1) + 1 + (2 * (w.nO + 1) + 1) + w.nF + (w.ap + w.tp) + (w.nJ + w.rho) := by
  simp [sr2lakqnWsE, sr2lakqnSgF, sr2lakqnSgO, sr2lakqnSgE, sr2lakqnSgL, sr2lakqnSgJ]; ring

end Seg

/-! ## 2. The scalars of block `β` at base tuple `τ` -/

/-- The scalars of block `β` at base tuple `τ` and prefix `pre`. -/
noncomputable def sr2lakqnWPOf (lay : Sr2lakLay) (τ : Sr2lagTb) (pre : List ℕ) (β : ℕ) :
    Sr2lakqnWP where
  nF := (lay.ty β).nF
  nO := (lay.ty β).nO
  ap := (lay.ty β).ap
  tp := (lay.ty β).tp
  nJ := (lay.ty β).nJ
  rho := (lay.ty β).rho
  R := sr2lagRad lay
  LP := pre.length
  FRb := sr2lagFFix lay τ.lsR β
  FDb := sr2lagFFix lay τ.lsD β
  ORb := sr2lagOFix lay β (sr2lagKap (lay := lay) τ.lsR τ.ltR β)
  ODb := sr2lagOFix lay β (sr2lagKap (lay := lay) τ.lsD τ.ltD β)
  eqF := decide (τ.lsD = τ.lsR)
  eqO := decide (sr2lagKap (lay := lay) τ.lsD τ.ltD β = sr2lagKap (lay := lay) τ.lsR τ.ltR β)
  dX := lay.dX
  offnF := lay.off (·.nF) β
  offnJ := lay.off (·.nJ) β
  OffT := sr2lagOffT lay
  dIn := lay.dIn
  OffP := sr2lagOffP lay
  offrho := lay.off (·.rho) β
  prd := fun j => pre.getD j 0
  dxd := fun i => τ.dx / 17 ^ i % 17
  apR := fun c => if sr2lagAPb lay τ.lsR (lay.off (·.ap) β + c) then 1 else 0
  apD := fun c => if sr2lagAPb lay τ.lsD (lay.off (·.ap) β + c) then 1 else 0
  tpR := fun c => if sr2lagTPb lay τ.ltR (lay.off (·.tp) β + c) then 1 else 0
  tpD := fun c => if sr2lagTPb lay τ.ltD (lay.off (·.tp) β + c) then 1 else 0
  spR := fun m => (sr2lagSPd lay τ.lsR m).val
  spD := fun m => (sr2lagSPd lay τ.lsD m).val
  pw := fun c => (sr2lakqbPw lay τ c).val

/-! ## 3. The encoding -/

section Enc

variable (lay : Sr2lakLay) (τ : Sr2lagTb) (pre : List ℕ) (β : ℕ)

theorem sr2lakqn_frW_enc (R n base : ℕ) :
    (sr2lakqbFrW pre R n base).map sr2lakqnEnc =
      (List.range (n + 1)).map (sr2lakqnFrF (fun j => pre.getD j 0) pre.length R n base) := by
  unfold sr2lakqbFrW
  rw [List.map_map]
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp, sr2lakqbDig, sr2lakqnFrF]
  split_ifs <;> simp [sr2lakqnEnc, sr2lakqnKd, sr2lakqnXs, sr2lakqnWs]

theorem sr2lakqn_rep_enc (n R : ℕ) :
    (List.replicate (n + 1) (Sr2lakqbOm.pt 0 R)).map sr2lakqnEnc =
      (List.range (n + 1)).map fun _ => ((1, 0, R) : ℕ × ℕ × ℕ) := by
  rw [List.map_replicate]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [sr2lakqnEnc, sr2lakqnKd, sr2lakqnXs, sr2lakqnWs]

theorem sr2lakqn_form_enc' (coef : ℕ → ℕ) (n base c0 : ℕ) (hc : ∀ i, coef i < 17)
    (c : ZMod 17) (hc0 : (c0 : ZMod 17) = c) (cs : List (ZMod 17 × ℕ))
    (hcs : cs = (List.range n).map fun i => ((coef i : ZMod 17), base + i)) :
    sr2lakqnEnc (sr2lakqbForm pre c cs) =
      sr2lakqnFL coef (fun j => pre.getD j 0) n base pre.length c0 := by
  subst hcs hc0
  rw [sr2lakqn_form_enc pre coef n base c0 hc]
  unfold sr2lakqnFL
  split_ifs <;> simp [sr2lakqnEnc, sr2lakqnKd, sr2lakqnXs, sr2lakqnWs]

theorem sr2lakqn_V_eq (x i : ℕ) : sr2lakqbV x i = (((x / 17 ^ i % 17 : ℕ)) : ZMod 17) := rfl

theorem sr2lakqn_bit_cast (b : Bool) :
    ((if b then 1 else 0 : ZMod 17)) = (((if b then 1 else 0 : ℕ)) : ZMod 17) := by
  cases b <;> simp

/-- **The encoded coordinate laws.** -/
theorem sr2lakqn_ws_enc :
    (sr2lakqbWs lay τ pre β).map sr2lakqnEnc = sr2lakqnWsE (sr2lakqnWPOf lay τ pre β) := by
  have h17 : ∀ x : ℕ, x % 17 < 17 := fun x => Nat.mod_lt _ (by norm_num)
  have hb : ∀ b : Bool, (if b then 1 else 0 : ℕ) < 17 := fun b => by cases b <;> simp
  unfold sr2lakqbWs sr2lakqnWsE sr2lakqnSgF sr2lakqnSgO sr2lakqnSgE sr2lakqnSgL sr2lakqnSgJ
  simp only [List.map_append, List.append_assoc]
  congr 1
  · exact sr2lakqn_frW_enc pre _ _ _
  congr 1
  · simp only [sr2lakqnWPOf]
    by_cases h : τ.lsD = τ.lsR
    · rw [if_pos h, sr2lakqn_rep_enc]; simp [h]
    · rw [if_neg h, sr2lakqn_frW_enc]; simp [h]
  congr 1
  · simp only [sr2lakqnWPOf]
    by_cases h : τ.lsD = τ.lsR <;> simp [h, sr2lakqnEnc, sr2lakqnKd, sr2lakqnXs, sr2lakqnWs]
  congr 1
  · exact sr2lakqn_frW_enc pre _ _ _
  congr 1
  · simp only [sr2lakqnWPOf]
    by_cases h : sr2lagKap (lay := lay) τ.lsD τ.ltD β = sr2lagKap (lay := lay) τ.lsR τ.ltR β
    · rw [if_pos h, sr2lakqn_rep_enc]; simp [h]
    · rw [if_neg h, sr2lakqn_frW_enc]; simp [h]
  congr 1
  · simp only [sr2lakqnWPOf]
    by_cases h : sr2lagKap (lay := lay) τ.lsD τ.ltD β = sr2lagKap (lay := lay) τ.lsR τ.ltR β <;>
      simp [h, sr2lakqnEnc, sr2lakqnKd, sr2lakqnXs, sr2lakqnWs]
  congr 1
  · rw [List.map_map]
    refine List.map_congr_left fun q _ => ?_
    exact sr2lakqn_form_enc' pre _ _ _ 0 (fun i => h17 _) 0 Nat.cast_zero _ rfl
  congr 1
  · rw [List.map_map]
    refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp, sr2lakqnWPOf, sr2lakqbApb]
    rw [sr2lakqn_bit_cast, sr2lakqn_bit_cast, sr2lakqn_sub17_val (hb _) (hb _)]
    simp [sr2lakqnEnc, sr2lakqnKd, sr2lakqnXs, sr2lakqnWs]
  congr 1
  · rw [List.map_map]
    refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp, sr2lakqnWPOf, sr2lakqbTpb]
    rw [sr2lakqn_bit_cast, sr2lakqn_bit_cast, sr2lakqn_sub17_val (hb _) (hb _)]
    simp [sr2lakqnEnc, sr2lakqnKd, sr2lakqnXs, sr2lakqnWs]
  congr 1
  · rw [List.map_map]
    refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp, sr2lakqnJF, sr2lakqnWPOf]
    by_cases hm : lay.off (·.nJ) β + c < lay.dX
    · simp only [hm, ↓reduceIte]
      simp [sr2lakqnEnc, sr2lakqnKd, sr2lakqnXs, sr2lakqnWs, sr2lakqn_V_eq, ZMod.val_natCast]
    · simp only [hm, ↓reduceIte]
      refine sr2lakqn_form_enc' pre _ _ _ _ (fun i => h17 _) _ ?_ _ rfl
      rw [sr2lakqn_sub17_cast (ZMod.val_lt _), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  · rw [List.map_map]
    refine List.map_congr_left fun r _ => ?_
    simp only [Function.comp, sr2lakqbPcs]
    refine sr2lakqn_form_enc' pre _ _ _ 0 (fun i => ZMod.val_lt _) 0 Nat.cast_zero _ ?_
    refine List.map_congr_left fun c _ => ?_
    simp [sr2lakqnWPOf]

end Enc

/-! ## 4. Writing triples segment by segment -/

/-- **Appending a segment** of triples. -/
theorem sr2lakqn_trip_app (F g : ℕ → ℕ × ℕ × ℕ) (OUT a b : ℕ) (μ : ℕ → ℤ)
    (hg : ∀ j < b, g j = F (a + j)) :
    sr2lakqnTrip g (OUT + 3 * a) b (sr2lakqnTrip F OUT a μ) = sr2lakqnTrip F OUT (a + b) μ := by
  funext x
  simp only [sr2lakqnTrip]
  by_cases h1 : OUT + 3 * a ≤ x ∧ x < OUT + 3 * a + 3 * b
  · rw [if_pos h1, if_pos (show OUT ≤ x ∧ x < OUT + 3 * (a + b) by omega)]
    have e1 : (x - (OUT + 3 * a)) % 3 = (x - OUT) % 3 := by omega
    have e2 : (x - OUT) / 3 = a + (x - (OUT + 3 * a)) / 3 := by omega
    rw [e1, e2, hg _ (by omega)]
  · rw [if_neg h1]
    by_cases h2 : OUT ≤ x ∧ x < OUT + 3 * a
    · rw [if_pos h2, if_pos (show OUT ≤ x ∧ x < OUT + 3 * (a + b) by omega)]
    · rw [if_neg h2, if_neg (show ¬ (OUT ≤ x ∧ x < OUT + 3 * (a + b)) by omega)]

/-- The triples of a list. -/
theorem sr2lakqn_trip_list (l1 l2 : List (ℕ × ℕ × ℕ)) (OUT : ℕ) (μ : ℕ → ℤ) :
    sr2lakqnTrip (fun j => l2.getD j default) (OUT + 3 * l1.length) l2.length
        (sr2lakqnTrip (fun j => l1.getD j default) OUT l1.length μ) =
      sr2lakqnTrip (fun j => (l1 ++ l2).getD j default) OUT (l1 ++ l2).length μ := by
  have e : sr2lakqnTrip (fun j => l1.getD j default) OUT l1.length μ =
      sr2lakqnTrip (fun j => (l1 ++ l2).getD j default) OUT l1.length μ := by
    funext x; simp only [sr2lakqnTrip]
    split_ifs with h
    all_goals first | rfl | (rw [List.getD_append _ _ _ _ (by omega)])
  rw [e, List.length_append]
  exact sr2lakqn_trip_app _ _ _ _ _ _ fun j hj => by
    rw [List.getD_append_right _ _ _ _ (by omega)]; congr 1; omega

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
# W16(a) affine kind RAM, class tests: segment writers of the Ws laws (`ModSr2LayAffineKindRamQNWsP`)

Prefix `sr2lakqn` (E4c). Light procedures that write a segment of encoded coordinate laws
(triples at `OUT + 3 j`, `sr2lakqnTrip`):

* `sr2lakqnCstBody`, args `[n, a, b, c, OUT]`: `n` copies of `(a, b, c)` (`sr2lakqnCst_meets`).
* `sr2lakqnDLBody`, args `[n, A, B, OUT]`: `(1, Sub17 A[j] B[j], 1)` (`sr2lakqnDL_meets`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- Trailing zero locals do not matter. -/
theorem sr2lakqn_frame_app0 (l : List ℤ) : frame (l ++ [0]) = frame l := by
  funext i
  simp only [frame]
  by_cases h : i < l.length
  · rw [List.getD_append _ _ _ _ h]
  · rw [List.getD_eq_default l _ (by omega)]
    by_cases h' : i = l.length
    · subst h'; simp
    · rw [List.getD_eq_default _ _ (by simp; omega)]

/-! ## 1. Constant triples -/

/-- **Constant triples**: args `[n, a, b, c, OUT]`. Locals: `5 j`. -/
def sr2lakqnCstBody : Stmt :=
  Stmt.for 5 (v 0) (.store (v 4 +' v 5 +' v 5 +' v 5) (v 1) ;;
    .store (v 4 +' v 5 +' v 5 +' v 5 +' k 1) (v 2) ;;
    .store (v 4 +' v 5 +' v 5 +' v 5 +' k 2) (v 3)) ;;
  .set 0 (k 0)

/-- Time of the constant triples. -/
def sr2lakqnCstT (n : ℕ) : ℕ := 40 * n + 20

set_option maxHeartbeats 4000000 in
theorem sr2lakqnCst_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lakqnCstBody) (hstd : Std lim) {μ : ℕ → ℤ} {n a b c OUT : ℕ}
    (hsO : OUT + 3 * n ≤ lim.space)
    (hw : ((a + b + c : ℕ) : ℤ) + lim.space ≤ lim.word) :
    Meets lim P p d [(n : ℤ), (a : ℤ), (b : ℤ), (c : ℤ), (OUT : ℤ)] μ (sr2lakqnCstT n)
      fun r μ' => r = 0 ∧ μ' = sr2lakqnTrip (fun _ => (a, b, c)) OUT n μ := by
  refine Meets.of_body hp ?_
  unfold sr2lakqnCstBody sr2lakqnCstT
  have hsw := hstd.space_le
  have hc100 := hstd.const_le
  push_cast at hw
  have hnW : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  refine Ends.next _ (Ends.forFrame (fun j μ' => μ' = sr2lakqnTrip (fun _ => (a, b, c)) OUT j μ) n
    (sr2lakqn_trip_zero _ _ _).symm ?_ ?_ ?_ hnW le_rfl) ?_
  · rintro j μ' hj rfl
    light_store (OUT + 3 * j) (a : ℤ)
    light_store (OUT + 3 * j + 1) (b : ℤ)
    light_store (OUT + 3 * j + 2) (c : ℤ)
    refine ⟨rfl, ?_⟩
    rw [← sr2lakqn_trip_succ]
  · rintro μ' rfl
    light_set (0 : ℤ)
    exact ⟨rfl, rfl⟩
  · intro j μ' hj _; light_side
  · light_time

/-! ## 2. Label bit differences -/

/-- One difference. Locals: `0 n, 1 A, 2 B, 3 OUT, 4 j`. -/
def sr2lakqnDLStep : Stmt :=
  .store (v 3 +' v 4 +' v 4 +' v 4) (k 1) ;;
  .ite (M (v 1 +' v 4) <' M (v 2 +' v 4))
    (.store (v 3 +' v 4 +' v 4 +' v 4 +' k 1) (M (v 1 +' v 4) +' k 17 -' M (v 2 +' v 4)))
    (.store (v 3 +' v 4 +' v 4 +' v 4 +' k 1) (M (v 1 +' v 4) -' M (v 2 +' v 4))) ;;
  .store (v 3 +' v 4 +' v 4 +' v 4 +' k 2) (k 1)

/-- **Differences** `(1, (A[j] − B[j]) mod 17, 1)`: args `[n, A, B, OUT]`. -/
def sr2lakqnDLBody : Stmt := Stmt.for 4 (v 0) sr2lakqnDLStep ;; .set 0 (k 0)

/-- Time of the differences. -/
def sr2lakqnDLT (n : ℕ) : ℕ := 90 * n + 20

set_option maxHeartbeats 4000000 in
theorem sr2lakqnDL_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lakqnDLBody) (hstd : Std lim) {μ : ℕ → ℤ} {n A B OUT : ℕ}
    (fa fb : ℕ → ℕ) (hA : ∀ j < n, μ (A + j) = fa j) (hB : ∀ j < n, μ (B + j) = fb j)
    (ha : ∀ j < n, fa j < 17) (hb : ∀ j < n, fb j < 17)
    (hdA : A + n ≤ OUT ∨ OUT + 3 * n ≤ A) (hdB : B + n ≤ OUT ∨ OUT + 3 * n ≤ B)
    (hsA : A + n ≤ lim.space) (hsB : B + n ≤ lim.space) (hsO : OUT + 3 * n ≤ lim.space) :
    Meets lim P p d [(n : ℤ), (A : ℤ), (B : ℤ), (OUT : ℤ)] μ (sr2lakqnDLT n)
      fun r μ' => r = 0 ∧
        μ' = sr2lakqnTrip (fun j => (1, sr2lakqnSub17 (fa j) (fb j), 1)) OUT n μ := by
  refine Meets.of_body hp ?_
  unfold sr2lakqnDLBody sr2lakqnDLT sr2lakqnDLStep
  have hsw := hstd.space_le
  have hc100 := hstd.const_le
  have hnW : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  set F : ℕ → ℕ × ℕ × ℕ := fun j => (1, sr2lakqnSub17 (fa j) (fb j), 1) with hF
  refine Ends.next _ (Ends.forFrame (fun j μ' => μ' = sr2lakqnTrip F OUT j μ) n
    (sr2lakqn_trip_zero _ _ _).symm ?_ ?_ ?_ hnW le_rfl) ?_
  · rintro j μ' hj rfl
    have hfa := ha j hj
    have hfb := hb j hj
    have hrA : Function.update (sr2lakqnTrip F OUT j μ) (OUT + 3 * j) 1 ((A : ℤ) + (j : ℤ)).toNat =
        (fa j : ℤ) := by
      rw [show ((A : ℤ) + (j : ℤ)).toNat = A + j by omega, Function.update_of_ne (by omega),
        sr2lakqn_trip_out _ _ _ _ _ (by omega), hA j hj]
    have hrB : Function.update (sr2lakqnTrip F OUT j μ) (OUT + 3 * j) 1 ((B : ℤ) + (j : ℤ)).toNat =
        (fb j : ℤ) := by
      rw [show ((B : ℤ) + (j : ℤ)).toNat = B + j by omega, Function.update_of_ne (by omega),
        sr2lakqn_trip_out _ _ _ _ _ (by omega), hB j hj]
    have hrA' : Function.update (sr2lakqnTrip F OUT j μ) (OUT + 3 * j) 1 (A + j) = (fa j : ℤ) := by
      rw [← hrA, show ((A : ℤ) + (j : ℤ)).toNat = A + j by omega]
    have hrB' : Function.update (sr2lakqnTrip F OUT j μ) (OUT + 3 * j) 1 (B + j) = (fb j : ℤ) := by
      rw [← hrB, show ((B : ℤ) + (j : ℤ)).toNat = B + j by omega]
    light_store (OUT + 3 * j) (1 : ℤ)
    light_if h1 h2 : fa j < fb j using hrA, hrB, hrA', hrB'
    · light_store (OUT + 3 * j + 1) ((fa j + 17 - fb j : ℕ) : ℤ) using hrA, hrB, hrA', hrB'
      light_store (OUT + 3 * j + 2) (1 : ℤ)
      refine ⟨rfl, ?_⟩
      rw [← sr2lakqn_trip_succ]
      simp only [hF, sr2lakqnSub17, if_neg (show ¬ fb j ≤ fa j by omega)]
      push_cast; rfl
    · light_store (OUT + 3 * j + 1) ((fa j - fb j : ℕ) : ℤ) using hrA, hrB, hrA', hrB'
      light_store (OUT + 3 * j + 2) (1 : ℤ)
      refine ⟨rfl, ?_⟩
      rw [← sr2lakqn_trip_succ]
      simp only [hF, sr2lakqnSub17, if_pos (show fb j ≤ fa j by omega)]
      push_cast; rfl
  · rintro μ' rfl
    light_set (0 : ℤ)
    exact ⟨rfl, rfl⟩
  · intro j μ' hj _; light_side
  · light_time

/-! ## 3. A row of forms -/

/-- **Forms** `FL coef prd n (b0 + q·st) LP 0` for `q < cnt`: args
`[cnt, n, COEF, b0, st, LP, FR, OUT]`. Locals: `8 q, 9 r`. -/
def sr2lakqnFLBody (iForm : ℕ) : Stmt :=
  Stmt.for 8 (v 0) (.call iForm [v 1, v 2, v 3 +' (v 8 *' v 4), k 0, v 5, v 6,
    v 7 +' v 8 +' v 8 +' v 8] 9) ;; .set 0 (k 0)

/-- Time of a row of forms. -/
def sr2lakqnFLT (cnt n Rb : ℕ) : ℕ := cnt * (n * (30 * Rb + 8500) + 400) + 30

set_option maxHeartbeats 8000000 in
theorem sr2lakqnFL_meets {lim : Limits} {P : Program} {p iForm iDiv d : ℕ}
    (hp : P[p]? = some (sr2lakqnFLBody iForm)) (hform : P[iForm]? = some (sr2lakqnFormBody iDiv))
    (hdiv : P[iDiv]? = some srDivNatBody) (hstd : Std lim) {μ : ℕ → ℤ}
    {cnt n COEF b0 st LP FR OUT Rb : ℕ} (coef prd : ℕ → ℕ)
    (hcoef : ∀ i < n, μ (COEF + i) = coef i) (hc17 : ∀ i, coef i < 17)
    (hpre : ∀ j < LP, μ (FR + j) = prd j) (hRb : ∀ j < LP, prd j ≤ Rb)
    (hdC : COEF + n ≤ OUT ∨ OUT + 3 * cnt ≤ COEF) (hdF : FR + LP ≤ OUT ∨ OUT + 3 * cnt ≤ FR)
    (hsC : COEF + n ≤ lim.space) (hsF : FR + LP ≤ lim.space) (hsO : OUT + 3 * cnt ≤ lim.space)
    (hw : ((256 * n + Rb + b0 + cnt * st + n + 100 : ℕ) : ℤ) + lim.space ≤ lim.word)
    (hd : d + 2 < lim.depth) :
    Meets lim P p d [(cnt : ℤ), (n : ℤ), (COEF : ℤ), (b0 : ℤ), (st : ℤ), (LP : ℤ), (FR : ℤ),
        (OUT : ℤ)] μ (sr2lakqnFLT cnt n Rb)
      fun r μ' => r = 0 ∧
        μ' = sr2lakqnTrip (fun q => sr2lakqnFL coef prd n (b0 + q * st) LP 0) OUT cnt μ := by
  refine Meets.of_body hp ?_
  unfold sr2lakqnFLBody sr2lakqnFLT
  have hsw := hstd.space_le
  have hc100 := hstd.const_le
  push_cast at hw
  have hcW : (cnt : ℤ) ≤ lim.word := by
    have : (cnt : ℤ) ≤ lim.space := by exact_mod_cast (show cnt ≤ lim.space by omega)
    omega
  have hu0 : (0 : ℤ) ≤ (cnt : ℤ) * (st : ℤ) := by positivity
  set F : ℕ → ℕ × ℕ × ℕ := fun q => sr2lakqnFL coef prd n (b0 + q * st) LP 0 with hF
  refine Ends.next _ (Ends.forShape (β := ℤ)
    (fun j s μ' => ⟨frame [(cnt : ℤ), (n : ℤ), (COEF : ℤ), (b0 : ℤ), (st : ℤ), (LP : ℤ),
      (FR : ℤ), (OUT : ℤ), (j : ℤ), s], μ'⟩)
    (fun j μ' => μ' = sr2lakqnTrip F OUT j μ) cnt (n * (30 * Rb + 8500) + 360) 0
    (sr2lakqn_trip_zero _ _ _).symm (round := ?_) (done := ?_) (hn := hcW) (hT := le_rfl)
    (first := by
      simp only [update_frame_setLocal, setLocal, Nat.cast_zero, State.mk.injEq, and_true]
      exact (sr2lakqn_frame_app0 _).symm)) ?_
  · rintro j s μ' hj rfl
    have hjs : j * st ≤ cnt * st := Nat.mul_le_mul_right _ hj.le
    have hjsZ : (j : ℤ) * (st : ℤ) ≤ (cnt : ℤ) * (st : ℤ) := by exact_mod_cast hjs
    have hfm := sr2lakqnForm_meets (lim := lim) (d := d + 1) (n := n) (COEF := COEF)
      (base := b0 + j * st) (c0 := 0) (LP := LP) (FR := FR) (OUT := OUT + 3 * j) (Rb := Rb)
      (μ := sr2lakqnTrip F OUT j μ) hform hdiv hstd coef prd
      (fun i hi => by rw [sr2lakqn_trip_out _ _ _ _ _ (by omega), hcoef i hi]) hc17
      (fun i hi => by rw [sr2lakqn_trip_out _ _ _ _ _ (by omega), hpre i hi]) hRb hsC hsF
      (by omega) (by push_cast; nlinarith) (by omega)
    refine Ends.callTo hfm ?_ ?_ (by omega) ?_
    · rintro r μ'' ⟨-, h0, h1, h2, hk⟩
      refine ⟨r, μ'', ?_, ?_⟩
      · simp
      · rw [← sr2lakqn_trip_succ]
        funext x
        simp only [Function.update_apply]
        split_ifs with e2 e1 e0
        · subst e2; rw [h2]
        · subst e1; rw [h1]
        · subst e0; rw [h0]
        · exact hk x (by omega)
    · refine ⟨?_, ?_⟩
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [Expr.Safe, Expr.val, Op.eval, frame, abs_le] <;>
          first | omega | (constructor <;> nlinarith) | nlinarith
      · simp [Expr.val, Op.eval, frame]; ring_nf
    · simp [Expr.cost, sr2lakqnFormT]; omega
  · intro s μ' _; light_set (0 : ℤ); simp_all
  · simp only [Expr.cost]; nlinarith

/-! ## 4. The `J` laws -/

/-- The `J_c` triple at the RAM level (`= sr2lakqnJF`). -/
def sr2lakqnJR (offnJ dX OffT LP : ℕ) (dxd prd spR spD : ℕ → ℕ) (c : ℕ) : ℕ × ℕ × ℕ :=
  if offnJ + c < dX then (1, dxd (offnJ + c), 17)
  else sr2lakqnFL dxd prd dX (OffT + (offnJ + c - dX) * dX) LP
    (sr2lakqnSub17 (spR (offnJ + c - dX)) (spD (offnJ + c - dX)))

/-- One `J` law. Locals: `0 cnt, 1 offnJ, 2 dX, 3 DXA, 4 SPRA, 5 SPDA, 6 OffT, 7 LP, 8 FR,
9 OUT, 10 c, 11 m, 12 a, 13 b, 14 c0, 15 r`. -/
def sr2lakqnJLStep (iForm : ℕ) : Stmt :=
  .set 11 (v 1 +' v 10) ;;
  .ite (v 11 <' v 2)
    (.store (v 9 +' v 10 +' v 10 +' v 10) (k 1) ;;
      .store (v 9 +' v 10 +' v 10 +' v 10 +' k 1) (M (v 3 +' v 11)) ;;
      .store (v 9 +' v 10 +' v 10 +' v 10 +' k 2) (k 17))
    (.set 12 (M (v 4 +' (v 11 -' v 2))) ;; .set 13 (M (v 5 +' (v 11 -' v 2))) ;;
      .ite (v 12 <' v 13) (.set 14 (v 12 +' k 17 -' v 13)) (.set 14 (v 12 -' v 13)) ;;
      .call iForm [v 2, v 3, v 6 +' ((v 11 -' v 2) *' v 2), v 14, v 7, v 8,
        v 9 +' v 10 +' v 10 +' v 10] 15)

/-- **The `J` laws**: args `[cnt, offnJ, dX, DXA, SPRA, SPDA, OffT, LP, FR, OUT]`. -/
def sr2lakqnJLBody (iForm : ℕ) : Stmt := Stmt.for 10 (v 0) (sr2lakqnJLStep iForm) ;; .set 0 (k 0)

/-- Time of the `J` laws. -/
def sr2lakqnJLT (cnt dX Rb : ℕ) : ℕ := cnt * (dX * (30 * Rb + 8500) + 1500) + 30

set_option maxHeartbeats 16000000 in
theorem sr2lakqnJL_meets {lim : Limits} {P : Program} {p iForm iDiv d : ℕ}
    (hp : P[p]? = some (sr2lakqnJLBody iForm)) (hform : P[iForm]? = some (sr2lakqnFormBody iDiv))
    (hdiv : P[iDiv]? = some srDivNatBody) (hstd : Std lim) {μ : ℕ → ℤ}
    {cnt offnJ dX DXA SPRA SPDA OffT LP FR OUT Rb MJ : ℕ} (dxd prd spR spD : ℕ → ℕ)
    (hdx : ∀ i < dX, μ (DXA + i) = dxd i) (hdx17 : ∀ i, dxd i < 17)
    (hsr : ∀ m < MJ, μ (SPRA + m) = spR m) (hsd : ∀ m < MJ, μ (SPDA + m) = spD m)
    (hsr17 : ∀ m < MJ, spR m < 17) (hsd17 : ∀ m < MJ, spD m < 17) (hMJ : offnJ + cnt ≤ dX + MJ)
    (hpre : ∀ j < LP, μ (FR + j) = prd j) (hRb : ∀ j < LP, prd j ≤ Rb)
    (hdD : DXA + dX ≤ OUT ∨ OUT + 3 * cnt ≤ DXA) (hdF : FR + LP ≤ OUT ∨ OUT + 3 * cnt ≤ FR)
    (hdR : SPRA + MJ ≤ OUT ∨ OUT + 3 * cnt ≤ SPRA) (hdS : SPDA + MJ ≤ OUT ∨ OUT + 3 * cnt ≤ SPDA)
    (hsD : DXA + dX ≤ lim.space) (hsF : FR + LP ≤ lim.space) (hsO : OUT + 3 * cnt ≤ lim.space)
    (hsR : SPRA + MJ ≤ lim.space) (hsS : SPDA + MJ ≤ lim.space)
    (hw : ((256 * dX + Rb + OffT + (offnJ + cnt) * dX + dX + 200 : ℕ) : ℤ) + lim.space ≤ lim.word)
    (hd : d + 2 < lim.depth) :
    Meets lim P p d [(cnt : ℤ), (offnJ : ℤ), (dX : ℤ), (DXA : ℤ), (SPRA : ℤ), (SPDA : ℤ),
        (OffT : ℤ), (LP : ℤ), (FR : ℤ), (OUT : ℤ)] μ (sr2lakqnJLT cnt dX Rb)
      fun r μ' => r = 0 ∧
        μ' = sr2lakqnTrip (sr2lakqnJR offnJ dX OffT LP dxd prd spR spD) OUT cnt μ := by
  refine Meets.of_body hp ?_
  unfold sr2lakqnJLBody sr2lakqnJLT
  have hsw := hstd.space_le
  have hc100 := hstd.const_le
  push_cast at hw
  have hcW : (cnt : ℤ) ≤ lim.word := by
    have : (cnt : ℤ) ≤ lim.space := by exact_mod_cast (show cnt ≤ lim.space by omega)
    omega
  have hu0 : (0 : ℤ) ≤ ((offnJ : ℤ) + (cnt : ℤ)) * (dX : ℤ) := by positivity
  set F := sr2lakqnJR offnJ dX OffT LP dxd prd spR spD with hF
  refine Ends.next _ (Ends.forShape (β := ℤ × ℤ × ℤ × ℤ × ℤ)
    (fun j s μ' => ⟨frame [(cnt : ℤ), (offnJ : ℤ), (dX : ℤ), (DXA : ℤ), (SPRA : ℤ), (SPDA : ℤ),
      (OffT : ℤ), (LP : ℤ), (FR : ℤ), (OUT : ℤ), (j : ℤ), s.1, s.2.1, s.2.2.1, s.2.2.2.1,
      s.2.2.2.2], μ'⟩)
    (fun j μ' => μ' = sr2lakqnTrip F OUT j μ) cnt (dX * (30 * Rb + 8500) + 1450) (0, 0, 0, 0, 0)
    (sr2lakqn_trip_zero _ _ _).symm (round := ?_) (done := ?_) (hn := hcW) (hT := le_rfl)
    (first := by
      simp only [update_frame_setLocal, setLocal, Nat.cast_zero, State.mk.injEq, and_true]
      funext i; simp only [frame]
      rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> simp)) ?_
  · rintro j ⟨s1, s2, s3, s4, s5⟩ μ' hj rfl
    unfold sr2lakqnJLStep
    refine Ends.setToThen ((offnJ + j : ℕ) : ℤ) ?_ ?_ ?_
    rotate_left
    · light_side
    · light_time
    light_if h1 h2 : offnJ + j < dX
    · have hm : sr2lakqnTrip F OUT j μ ((DXA : ℤ) + ((offnJ + j : ℕ) : ℤ)).toNat =
          (dxd (offnJ + j) : ℤ) := by
        rw [show ((DXA : ℤ) + ((offnJ + j : ℕ) : ℤ)).toNat = DXA + (offnJ + j) by omega,
          sr2lakqn_trip_out _ _ _ _ _ (by omega), hdx _ h1]
      have hm' : Function.update (sr2lakqnTrip F OUT j μ) (OUT + 3 * j) 1
          ((DXA : ℤ) + ((offnJ + j : ℕ) : ℤ)).toNat = (dxd (offnJ + j) : ℤ) := by
        rw [Function.update_of_ne (by omega), hm]
      have hm'' : Function.update (sr2lakqnTrip F OUT j μ) (OUT + 3 * j) 1
          ((DXA : ℤ) + ((offnJ : ℤ) + (j : ℤ))).toNat = (dxd (offnJ + j) : ℤ) := by
        rw [← hm']; push_cast; rfl
      have h17 := hdx17 (offnJ + j)
      light_store (OUT + 3 * j) (1 : ℤ)
      light_store (OUT + 3 * j + 1) (dxd (offnJ + j) : ℤ) using hm', hm''
      light_store (OUT + 3 * j + 2) (17 : ℤ)
      refine ⟨(((offnJ + j : ℕ) : ℤ), s2, s3, s4, s5), _, rfl, ?_⟩
      rw [← sr2lakqn_trip_succ]
      simp only [hF, sr2lakqnJR, if_pos h1]
      push_cast; rfl
    · set mm := offnJ + j - dX with hmm
      have hmMJ : mm < MJ := by omega
      have ha17 := hsr17 mm hmMJ
      have hb17 := hsd17 mm hmMJ
      have hra : sr2lakqnTrip F OUT j μ ((SPRA : ℤ) + (((offnJ + j : ℕ) : ℤ) - (dX : ℤ))).toNat =
          (spR mm : ℤ) := by
        rw [show ((SPRA : ℤ) + (((offnJ + j : ℕ) : ℤ) - (dX : ℤ))).toNat = SPRA + mm by omega,
          sr2lakqn_trip_out _ _ _ _ _ (by omega), hsr _ hmMJ]
      have hrb : sr2lakqnTrip F OUT j μ ((SPDA : ℤ) + (((offnJ + j : ℕ) : ℤ) - (dX : ℤ))).toNat =
          (spD mm : ℤ) := by
        rw [show ((SPDA : ℤ) + (((offnJ + j : ℕ) : ℤ) - (dX : ℤ))).toNat = SPDA + mm by omega,
          sr2lakqn_trip_out _ _ _ _ _ (by omega), hsd _ hmMJ]
      have hra' : sr2lakqnTrip F OUT j μ ((SPRA : ℤ) + ((offnJ : ℤ) + (j : ℤ) - (dX : ℤ))).toNat =
          (spR mm : ℤ) := by rw [← hra]; push_cast; rfl
      have hrb' : sr2lakqnTrip F OUT j μ ((SPDA : ℤ) + ((offnJ : ℤ) + (j : ℤ) - (dX : ℤ))).toNat =
          (spD mm : ℤ) := by rw [← hrb]; push_cast; rfl
      light_set (spR mm : ℤ) using hra, hra'
      light_set (spD mm : ℤ) using hrb, hrb'
      have hc0 : ∃ c0 : ℕ, c0 = sr2lakqnSub17 (spR mm) (spD mm) := ⟨_, rfl⟩
      obtain ⟨c0, hc0⟩ := hc0
      have hc0le : c0 ≤ 33 := by rw [hc0]; unfold sr2lakqnSub17; split_ifs <;> omega
      have hjd : j * dX ≤ cnt * dX := Nat.mul_le_mul_right _ hj.le
      have hmd : mm * dX ≤ (offnJ + cnt) * dX := Nat.mul_le_mul_right _ (by omega)
      have hmdZ : ((mm * dX : ℕ) : ℤ) ≤ ((offnJ : ℤ) + (cnt : ℤ)) * (dX : ℤ) := by
        exact_mod_cast hmd
      have hprod : ((offnJ : ℤ) + (j : ℤ) - (dX : ℤ)) * (dX : ℤ) = ((mm * dX : ℕ) : ℤ) := by
        rw [hmm]; push_cast [Nat.cast_sub (show dX ≤ offnJ + j by omega)]; ring
      have hprod' : (((offnJ + j : ℕ) : ℤ) - (dX : ℤ)) * (dX : ℤ) = ((mm * dX : ℕ) : ℤ) := by
        rw [← hprod]; push_cast; ring
      have hfm := sr2lakqnForm_meets (lim := lim) (d := d + 1) (n := dX) (COEF := DXA)
        (base := OffT + mm * dX) (c0 := c0) (LP := LP) (FR := FR) (OUT := OUT + 3 * j) (Rb := Rb)
        (μ := sr2lakqnTrip F OUT j μ) hform hdiv hstd dxd prd
        (fun i hi => by rw [sr2lakqn_trip_out _ _ _ _ _ (by omega), hdx i hi]) hdx17
        (fun i hi => by rw [sr2lakqn_trip_out _ _ _ _ _ (by omega), hpre i hi]) hRb hsD hsF
        (by omega) (by push_cast; nlinarith) (by omega)
      have key : ∀ s : ℤ, Ends lim P d (.call iForm [v 2, v 3, v 6 +' ((v 11 -' v 2) *' v 2), v 14,
          v 7, v 8, v 9 +' v 10 +' v 10 +' v 10] 15)
          ⟨frame [(cnt : ℤ), (offnJ : ℤ), (dX : ℤ), (DXA : ℤ), (SPRA : ℤ), (SPDA : ℤ),
            (OffT : ℤ), (LP : ℤ), (FR : ℤ), (OUT : ℤ), (j : ℤ), ((offnJ + j : ℕ) : ℤ),
            (spR mm : ℤ), (spD mm : ℤ), (c0 : ℤ), s], sr2lakqnTrip F OUT j μ⟩
          (dX * (30 * Rb + 8500) + 30 * 33 + 300 + 60)
          (fun σ' => ∃ (s' : ℤ × ℤ × ℤ × ℤ × ℤ) (μ'' : ℕ → ℤ), σ' = ⟨frame [(cnt : ℤ), (offnJ : ℤ), (dX : ℤ), (DXA : ℤ),
            (SPRA : ℤ), (SPDA : ℤ), (OffT : ℤ), (LP : ℤ), (FR : ℤ), (OUT : ℤ), (j : ℤ), s'.1,
            s'.2.1, s'.2.2.1, s'.2.2.2.1, s'.2.2.2.2], μ''⟩ ∧ μ'' = sr2lakqnTrip F OUT (j + 1) μ) := by
        intro s
        refine Ends.callTo hfm ?_ ?_ (by omega) ?_
        · rintro r μ'' ⟨-, q0, q1, q2, hk⟩
          refine ⟨(((offnJ + j : ℕ) : ℤ), (spR mm : ℤ), (spD mm : ℤ), (c0 : ℤ), r), μ'', by simp, ?_⟩
          rw [← sr2lakqn_trip_succ]
          have hFj : F j = sr2lakqnFL dxd prd dX (OffT + mm * dX) LP c0 := by
            simp only [hF, sr2lakqnJR, if_neg h2, hc0, hmm]
          funext x
          simp only [Function.update_apply]
          split_ifs with e2 e1 e0
          · subst e2; rw [q2, hFj]
          · subst e1; rw [q1, hFj]
          · subst e0; rw [q0, hFj]
          · exact hk x (by omega)
        · refine ⟨?_, ?_⟩
          · intro e he
            simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [Expr.Safe, Expr.val, Op.eval, frame, abs_le, hprod, hprod'] <;>
              first | omega | (constructor <;> nlinarith) | nlinarith
          · simp [Expr.val, Op.eval, frame, hprod, hprod']; omega
        · simp [Expr.cost, sr2lakqnFormT]; omega
      light_if h3 h4 : spR mm < spD mm
      · light_set ((spR mm + 17 - spD mm : ℕ) : ℤ)
        have hc : c0 = spR mm + 17 - spD mm := by
          rw [hc0]; unfold sr2lakqnSub17; rw [if_neg (by omega)]
        rw [← hc]
        simp only [setLocal]
        refine Ends.next _ ((key s5).mono le_rfl fun σ h => Ends.skip h) ?_
        simp only [Expr.cost, Cond.cost]; omega
      · light_set ((spR mm - spD mm : ℕ) : ℤ)
        have hc : c0 = spR mm - spD mm := by
          rw [hc0]; unfold sr2lakqnSub17; rw [if_pos (by omega)]
        rw [← hc]
        simp only [setLocal]
        refine Ends.next _ ((key s5).mono le_rfl fun σ h => Ends.skip h) ?_
        simp only [Expr.cost, Cond.cost]; omega
  · intro s μ' _; light_set (0 : ℤ); simp_all
  · simp only [Expr.cost]; nlinarith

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
# W16(a) affine kind RAM, class tests: gathered digit differences (`ModSr2LayAffineKindRamQNPw`)

Prefix `sr2lakqn` (E4c/E4d). `sr2lakqnPwBody`, args `[n, n0, PA, G, DEL, OUT]`, writes
`OUT[i] = G[PA[i]]` for `i < n0` and `OUT[i] = (G[PA[i]] − G[PA[i] + DEL]) mod 17` for
`n0 ≤ i < n` (`sr2lakqnPw_meets`). With the position table `sr2lakqnPwA lay`, `n = dIn`,
`n0 = dX + dZ`, `DEL = sr2lakqnDel lay` and `G` the code digits this is the `pw` vector
(`sr2lakqn_wp_pw`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- An array written at `OUT[0 .. n)`. -/
def sr2lakqnArr (f : ℕ → ℕ) (OUT n : ℕ) (μ : ℕ → ℤ) : ℕ → ℤ := fun a =>
  if OUT ≤ a ∧ a < OUT + n then (f (a - OUT) : ℤ) else μ a

theorem sr2lakqn_arr_zero (f : ℕ → ℕ) (OUT : ℕ) (μ : ℕ → ℤ) : sr2lakqnArr f OUT 0 μ = μ := by
  funext a; simp [sr2lakqnArr]

theorem sr2lakqn_arr_succ (f : ℕ → ℕ) (OUT j : ℕ) (μ : ℕ → ℤ) :
    Function.update (sr2lakqnArr f OUT j μ) (OUT + j) (f j : ℤ) = sr2lakqnArr f OUT (j + 1) μ := by
  funext a
  simp only [Function.update, sr2lakqnArr]
  by_cases h : a = OUT + j
  · subst h; simp
  · rw [dif_neg h]
    by_cases h1 : OUT ≤ a ∧ a < OUT + j
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]

theorem sr2lakqn_arr_out (f : ℕ → ℕ) (OUT n : ℕ) (μ : ℕ → ℤ) (a : ℕ) (h : a < OUT ∨ OUT + n ≤ a) :
    sr2lakqnArr f OUT n μ a = μ a := by
  simp only [sr2lakqnArr]; rw [if_neg (by omega)]

theorem sr2lakqn_arr_in (f : ℕ → ℕ) (OUT n : ℕ) (μ : ℕ → ℤ) (i : ℕ) (h : i < n) :
    sr2lakqnArr f OUT n μ (OUT + i) = f i := by
  simp only [sr2lakqnArr]; rw [if_pos (by omega)]; simp

/-- The gathered value. -/
def sr2lakqnGv (n0 DEL : ℕ) (g pa : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < n0 then g (pa i) else sr2lakqnSub17 (g (pa i)) (g (pa i + DEL))

/-- One entry (no locals change). -/
def sr2lakqnPwStep : Stmt :=
  .ite (v 6 <' v 1) (.store (v 5 +' v 6) (M (v 3 +' M (v 2 +' v 6))))
    (.ite (M (v 3 +' M (v 2 +' v 6)) <' M (v 3 +' M (v 2 +' v 6) +' v 4))
      (.store (v 5 +' v 6) (M (v 3 +' M (v 2 +' v 6)) +' k 17 -' M (v 3 +' M (v 2 +' v 6) +' v 4)))
      (.store (v 5 +' v 6) (M (v 3 +' M (v 2 +' v 6)) -' M (v 3 +' M (v 2 +' v 6) +' v 4))))

/-- **Gathered differences**: args `[n, n0, PA, G, DEL, OUT]`; local `6 i`. -/
def sr2lakqnPwBody : Stmt := Stmt.for 6 (v 0) sr2lakqnPwStep ;; .set 0 (k 0)

/-- Time of the gathered differences. -/
def sr2lakqnPwT (n : ℕ) : ℕ := 150 * n + 20

set_option maxHeartbeats 8000000 in
theorem sr2lakqnPw_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lakqnPwBody) (hstd : Std lim) {μ : ℕ → ℤ} {n n0 PA G DEL OUT K : ℕ}
    (g pa : ℕ → ℕ) (hG : ∀ k < K, μ (G + k) = g k) (hg : ∀ k < K, g k < 17)
    (hPA : ∀ i < n, μ (PA + i) = pa i) (hpa : ∀ i < n, pa i < K)
    (hpaD : ∀ i < n, n0 ≤ i → pa i + DEL < K)
    (hdG : G + K ≤ OUT ∨ OUT + n ≤ G) (hdP : PA + n ≤ OUT ∨ OUT + n ≤ PA)
    (hsG : G + K ≤ lim.space) (hsP : PA + n ≤ lim.space) (hsO : OUT + n ≤ lim.space)
    (hDw : (DEL : ℤ) ≤ lim.word) (hn0 : (n0 : ℤ) ≤ lim.word) :
    Meets lim P p d [(n : ℤ), (n0 : ℤ), (PA : ℤ), (G : ℤ), (DEL : ℤ), (OUT : ℤ)] μ (sr2lakqnPwT n)
      fun r μ' => r = 0 ∧ μ' = sr2lakqnArr (sr2lakqnGv n0 DEL g pa) OUT n μ := by
  refine Meets.of_body hp ?_
  unfold sr2lakqnPwBody sr2lakqnPwT sr2lakqnPwStep
  have hsw := hstd.space_le
  have hc100 := hstd.const_le
  have hnW : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  set F := sr2lakqnGv n0 DEL g pa with hF
  refine Ends.next _ (Ends.forFrame (fun j μ' => μ' = sr2lakqnArr F OUT j μ) n
    (sr2lakqn_arr_zero _ _ _).symm ?_ ?_ ?_ hnW le_rfl) ?_
  · rintro j μ' hj rfl
    have hpj := hpa j hj
    have hrP : sr2lakqnArr F OUT j μ ((PA : ℤ) + (j : ℤ)).toNat = (pa j : ℤ) := by
      rw [show ((PA : ℤ) + (j : ℤ)).toNat = PA + j by omega,
        sr2lakqn_arr_out _ _ _ _ _ (by omega), hPA j hj]
    have hrP' : sr2lakqnArr F OUT j μ (PA + j) = (pa j : ℤ) := by
      rw [sr2lakqn_arr_out _ _ _ _ _ (by omega), hPA j hj]
    have hrA : sr2lakqnArr F OUT j μ ((G : ℤ) + (pa j : ℤ)).toNat = (g (pa j) : ℤ) := by
      rw [show ((G : ℤ) + (pa j : ℤ)).toNat = G + pa j by omega,
        sr2lakqn_arr_out _ _ _ _ _ (by omega), hG _ hpj]
    have hrA' : sr2lakqnArr F OUT j μ (G + pa j) = (g (pa j) : ℤ) := by
      rw [sr2lakqn_arr_out _ _ _ _ _ (by omega), hG _ hpj]
    have hga := hg _ hpj
    light_if h1 h2 : j < n0 using hrP, hrP', hrA, hrA'
    · light_store (OUT + j) (g (pa j) : ℤ) using hrP, hrP', hrA, hrA'
      refine ⟨rfl, ?_⟩
      show Function.update _ _ _ = _
      rw [← sr2lakqn_arr_succ]
      simp only [hF, sr2lakqnGv, if_pos h1]
    · have hpd := hpaD j hj (by omega)
      have hrB : sr2lakqnArr F OUT j μ ((G : ℤ) + (pa j : ℤ) + (DEL : ℤ)).toNat =
          (g (pa j + DEL) : ℤ) := by
        rw [show ((G : ℤ) + (pa j : ℤ) + (DEL : ℤ)).toNat = G + (pa j + DEL) by omega,
          sr2lakqn_arr_out _ _ _ _ _ (by omega), hG _ hpd]
      have hrB' : sr2lakqnArr F OUT j μ (G + pa j + DEL) = (g (pa j + DEL) : ℤ) := by
        rw [show G + pa j + DEL = G + (pa j + DEL) by omega,
          sr2lakqn_arr_out _ _ _ _ _ (by omega), hG _ hpd]
      have hgb := hg _ hpd
      light_if h3 h4 : g (pa j) < g (pa j + DEL) using hrP, hrP', hrA, hrA', hrB, hrB'
      · light_store (OUT + j) ((g (pa j) + 17 - g (pa j + DEL) : ℕ) : ℤ)
          using hrP, hrP', hrA, hrA', hrB, hrB'
        refine ⟨rfl, ?_⟩
        show Function.update _ _ _ = _
        rw [← sr2lakqn_arr_succ]
        simp only [hF, sr2lakqnGv, if_neg (show ¬ j < n0 by omega), sr2lakqnSub17,
          if_neg (show ¬ g (pa j + DEL) ≤ g (pa j) by omega)]
      · light_store (OUT + j) ((g (pa j) - g (pa j + DEL) : ℕ) : ℤ)
          using hrP, hrP', hrA, hrA', hrB, hrB'
        refine ⟨rfl, ?_⟩
        show Function.update _ _ _ = _
        rw [← sr2lakqn_arr_succ]
        simp only [hF, sr2lakqnGv, if_neg (show ¬ j < n0 by omega), sr2lakqnSub17,
          if_pos (show g (pa j + DEL) ≤ g (pa j) by omega)]
  · rintro μ' rfl
    light_set (0 : ℤ)
    exact ⟨rfl, rfl⟩
  · intro j μ' hj _; light_side
  · light_time

end APSPResearch.Modular.SharedRows

end
end

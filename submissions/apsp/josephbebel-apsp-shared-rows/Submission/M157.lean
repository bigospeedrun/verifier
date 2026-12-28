module

public import Submission.M128
public import Submission.M131
public import Submission.M138
public import Submission.M141
public import Submission.M142
public import Submission.M145
public import Submission.M147
public import Submission.M154
public import Submission.M155
public import Submission.M156
public meta import Submission.M3
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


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
# TP12b: the front set block run, and its post (`ModSr2LayNestedKindRamTuAsTP12b`)

Prefix `sr2lnkrtTuAsTP12`. Agent TP12, 2026-12-24.

`sr2lnkrtTuAsTP12_meets`: `PSets (TP12Sets c K2)` ends in `1500` with post `GYLocs PB loc' (TLFL B0 z h hb Q qf) (TD11J c jFR jPOOL jPB K2 (TP12Kd B0 z h) 0)`
(i.e. the stage-argument locals of all 19 provisional front stages hold the stage args), `Hdr` preserved, frame (`x < K2 ∨ K2 + 16*19 ≤ x` unchanged).
Hypotheses: `Pre` (layout-block locals `c+25..c+49` hold the totals-0 layout `z`, `h` agrees with the layout), header `Hdr c jFR jPOOL loc h`, word bounds.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

structure Sr2lnkrtTuAsTP12Pre (c : ℕ) (loc : ℕ → ℤ) (B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) : Prop where
  b0 : loc (c + 25) = B0
  nT : loc (c + 26) = z.nT
  nE : loc (c + 27) = z.nE
  nW : loc (c + 28) = z.nW
  nMK : loc (c + 34) = z.nMK
  ow : loc (c + 35) = sr2lnkrtTuLayOW B0
  on : loc (c + 36) = sr2lnkrtTuLayON B0 z
  oj : loc (c + 37) = sr2lnkrtTuLayOJ B0 z
  cx : loc (c + 39) = sr2lnkrtTuLayCx B0 z
  ck : loc (c + 40) = sr2lnkrtTuLayCk B0 z
  cb : loc (c + 41) = sr2lnkrtTuLayCb B0 z
  cl : loc (c + 42) = sr2lnkrtTuLayCl B0 z
  cd : loc (c + 43) = sr2lnkrtTuLayCd B0 z
  ck1 : loc (c + 44) = sr2lnkrtTuLayCk1 B0 z
  dwe : loc (c + 45) = sr2lnkrtTuLayDWE B0 z
  wb : loc (c + 46) = sr2lnkrtTuLayWB B0 z
  nb : loc (c + 47) = sr2lnkrtTuLayNB B0 z
  mkt : loc (c + 48) = sr2lnkrtTuLayMKT B0 z
  mkx : loc (c + 49) = sr2lnkrtTuLayMKX B0 z
  totW : z.totW = 0
  totN : z.totN = 0
  hnT : h.nT = z.nT
  hnW : h.nW = z.nW
  hO : h.O = sr2lnkrtTuLayOW B0
  hNO : h.NO = sr2lnkrtTuLayON B0 z
  hWB : h.WB = sr2lnkrtTuLayWB B0 z
  hNB : h.NB = sr2lnkrtTuLayNB B0 z

theorem sr2lnkrtTuAsTP12_Hv_ok (B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (hb : ℕ) (Q : Sr2lnkrtTuAsTLFDat) (qf : ℕ → ℕ) :
    ∀ j (hj : j < (sr2lnkrtTuAsTLFL B0 z h hb Q qf).length),
      sr2lnkrtTuAsTD11HvOk h (sr2lnkrtTuAsTLFL B0 z h hb Q qf)[j] ((sr2lnkrtTuAsTP12Kd B0 z h)[j]'(by
        have : (sr2lnkrtTuAsTLFL B0 z h hb Q qf).length = 19 := rfl
        have h2 : (sr2lnkrtTuAsTP12Kd B0 z h).length = 19 := rfl
        omega)) := by
  intro j hj
  have : j < 19 := hj
  interval_cases j <;> rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem sr2lnkrtTuAsTP12_ok {c K jPB PB : ℕ} {loc loc' μ : ℕ → ℤ} {B0 : ℕ} {z : Sr2lnkrtTuSz} {h : Sr2lnkrtTuHv}
    {hb : ℕ} {Q : Sr2lnkrtTuAsTLFDat} {qf : ℕ → ℕ}
    (hpost : ∀ j (hj : j < 19), ∀ p ∈ (sr2lnkrtTuAsTP12F c)[j]'(by simpa [sr2lnkrtTuAsTP12_F_len] using hj),
        loc' (K + 16 * j + p.1) = p.2.val ⟨loc, μ⟩)
    (hPB : loc' jPB = PB) (hpre : Sr2lnkrtTuAsTP12Pre c loc B0 z h) :
    sr2lnkrtTuAsTD11Ok jPB K PB loc' h (sr2lnkrtTuAsTLFL B0 z h hb Q qf) (sr2lnkrtTuAsTP12Kd B0 z h) 0 := by
  refine sr2lnkrtTuAsTD11_ok_of _ _ 0 rfl (sr2lnkrtTuAsTP12_Hv_ok B0 z h hb Q qf) ?_
  intro j hj
  have hj' : j < 19 := hj
  have hp := hpost j hj'
  obtain ⟨b0, nT, nE, nW, nMK, ow, on, oj, cx, ck, cb, cl, cd, ck1, dwe, wb, nb, mkt, mkx, totW, totN, hnT, hnW, hO, hNO, hWB, hNB⟩ := hpre
  interval_cases j
  all_goals
    simp only [sr2lnkrtTuAsTP12F, List.getElem_cons_succ, List.getElem_cons_zero, sr2lnkrtTuAsTD12Hv, sr2lnkrtTuAsTD12Pk,
      sr2lnkrtTuAsTP12ID, sr2lnkrtTuAsTP12CR, sr2lnkrtTuAsTP12CN, sr2lnkrtTuAsTP12CJ, sr2lnkrtTuAsTP12ON,
      List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Expr.val, Op.eval, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.zero_add, Nat.mul_zero,
      Nat.add_zero, Nat.reduceMul, Nat.reduceAdd, b0, nT, nE, nW, nMK, ow, on, oj, cx, ck, cb, cl, cd, ck1, dwe, wb, nb, mkt, mkx] at hp
    simp only [sr2lnkrtTuAsTLFL, sr2lnkrtTuAsTP12Kd, List.getElem_cons_succ, List.getElem_cons_zero, sr2lnkrtTuAsTD11Facts,
      sr2lnkrtTuAsTLFsId, sr2lnkrtTuAsTLFsOnes, sr2lnkrtTuAsTLFsCol, sr2lnkrtTuAsTLFsCd, sr2lnkrtTuAsTLFsSix, sr2lnkrtTuAsTLFsPk,
      sr2lnkrtTuAsTLFsDwe, sr2lnkrtTuAsTLFsWb, sr2lnkrtTuAsTLFsNb, sr2lnkrtTuAsTLFsMkx, sr2lnkrtTuAsTLFsMkt,
      sr2lnkrtTuChAID, sr2lnkrtTuChACR, sr2lnkrtTuChACN, sr2lnkrtTuChACJ, sr2lnkrtTuChAONES,
      sr2lnkrtTuAsTD11L, totW, totN, hnT, hnW, hO, hNO, hWB, hNB, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd]
    (try constructorm* _ ∧ _) <;> first | omega | skip

set_option maxRecDepth 100000 in
theorem sr2lnkrtTuAsTP12_safe {lim : Limits} {μ loc : ℕ → ℤ} (c : ℕ)
    (hw : (16 : ℤ) ≤ lim.word)
    (hsrc : ∀ x, c + 25 ≤ x → x < c + 50 → 0 ≤ loc x ∧ loc x + 16 ≤ lim.word)
    (hprod : 0 ≤ loc (c + 27) * loc (c + 28))
    (hbd : loc (c + 45) + loc (c + 27) * loc (c + 28) + 4 * loc (c + 26) + 1 + 16 ≤ lim.word) :
    ∀ fs ∈ sr2lnkrtTuAsTP12F c, ∀ p ∈ fs, p.2.Safe lim ⟨loc, μ⟩ := by
  simp only [sr2lnkrtTuAsTP12F, sr2lnkrtTuAsTD12Hv, sr2lnkrtTuAsTD12Pk, sr2lnkrtTuAsTP12ID, sr2lnkrtTuAsTP12CR,
    sr2lnkrtTuAsTP12CN, sr2lnkrtTuAsTP12CJ, sr2lnkrtTuAsTP12ON,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Expr.Safe, Expr.val, Op.eval, abs_le]
  have hs : ∀ j, 25 ≤ j → j < 50 → 0 ≤ loc (c + j) ∧ loc (c + j) + 16 ≤ lim.word := fun j h1 h2 =>
    hsrc (c + j) (by omega) (by omega)
  have e1 := hs 45 (by norm_num) (by norm_num)
  have e2 := hs 27 (by norm_num) (by norm_num)
  have e3 := hs 26 (by norm_num) (by norm_num)
  have e4 := hs 28 (by norm_num) (by norm_num)
  have e5 := hs 25 (by norm_num) (by norm_num)
  have e6 := hs 34 (by norm_num) (by norm_num)
  have e7 := hs 35 (by norm_num) (by norm_num)
  have e8 := hs 36 (by norm_num) (by norm_num)
  have e9 := hs 37 (by norm_num) (by norm_num)
  have e10 := hs 39 (by norm_num) (by norm_num)
  have e11 := hs 40 (by norm_num) (by norm_num)
  have e12 := hs 41 (by norm_num) (by norm_num)
  have e13 := hs 42 (by norm_num) (by norm_num)
  have e14 := hs 43 (by norm_num) (by norm_num)
  have e15 := hs 44 (by norm_num) (by norm_num)
  have e16 := hs 46 (by norm_num) (by norm_num)
  have e17 := hs 47 (by norm_num) (by norm_num)
  have e18 := hs 48 (by norm_num) (by norm_num)
  have e19 := hs 49 (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, true_and, and_true]
  omega

theorem sr2lnkrtTuAsTP12_Flat_pre (c K : ℕ) :
    ∀ p ∈ sr2lnkrtTuAsTD12Flat K 0 (sr2lnkrtTuAsTP12F c), ∃ fs ∈ sr2lnkrtTuAsTP12F c, ∃ q ∈ fs, q.2 = p.2 :=
  fun p hp => sr2lnkrtTuAsTD12_Flat_expr K _ 0 p hp

/-- **The set block, run.** -/
theorem sr2lnkrtTuAsTP12_block {lim : Limits} {P : Program} {d : ℕ} {μ loc : ℕ → ℤ} (c K : ℕ) (hK : c + 170 ≤ K)
    (hS : ∀ fs ∈ sr2lnkrtTuAsTP12F c, ∀ p ∈ fs, p.2.Safe lim ⟨loc, μ⟩) (Q : State → Prop)
    (hQ : ∀ loc' : ℕ → ℤ,
      (∀ j (hj : j < 19), ∀ p ∈ (sr2lnkrtTuAsTP12F c)[j]'(by simpa [sr2lnkrtTuAsTP12_F_len] using hj),
        loc' (K + 16 * j + p.1) = p.2.val ⟨loc, μ⟩) →
      (∀ x, (x < K ∨ K + 16 * 19 ≤ x) → loc' x = loc x) → Q ⟨loc', μ⟩) :
    Ends lim P d (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTP12Sets c K)) ⟨loc, μ⟩
      (sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTP12Sets c K)) Q := by
  have hb := sr2lnkrtTuAsTD12_Flat_bounds K (sr2lnkrtTuAsTP12F c) 0
    (fun fs h p hp => (sr2lnkrtTuAsTP12_fnd c fs h).2 p.1 (List.mem_map_of_mem hp))
  refine sr2lnkrtTuAsTD12_sets _ loc Q (sr2lnkrtTuAsTD12_Flat_nodup K _ 0 (sr2lnkrtTuAsTP12_fnd c)) ?_ ?_ ?_
  · intro p hp x hx hxm
    obtain ⟨q, hq, hqx⟩ := List.mem_map.1 hxm
    have h1 := (hb q hq).1
    obtain ⟨fs, hfs, r, hr, he⟩ := sr2lnkrtTuAsTP12_Flat_pre c K p hp
    have h2 := sr2lnkrtTuAsTP12_vars_lt c fs hfs r hr x (by rw [he]; exact hx)
    omega
  · intro p hp
    obtain ⟨fs, hfs, r, hr, he⟩ := sr2lnkrtTuAsTP12_Flat_pre c K p hp
    rw [← he]; exact hS fs hfs r hr
  · intro loc' h1 h2
    refine hQ loc' (fun j hj p hp => ?_) (fun x hx => h2 x (fun hm => ?_))
    · have := sr2lnkrtTuAsTD12_Flat_mem K (sr2lnkrtTuAsTP12F c) 0 j (by simpa [sr2lnkrtTuAsTP12_F_len] using hj) p hp
      have h := h1 _ this
      simpa [Nat.zero_add] using h
    · obtain ⟨q, hq, hqx⟩ := List.mem_map.1 hm
      have := hb q hq
      simp only [sr2lnkrtTuAsTP12_F_len] at this
      omega

/-- **The front set block as a Hoare triple.** -/
theorem sr2lnkrtTuAsTP12_meets {lim : Limits} {P : Program} {d : ℕ} {μ loc : ℕ → ℤ} {c K jFR jPOOL jPB PB : ℕ}
    {B0 : ℕ} {z : Sr2lnkrtTuSz} {h : Sr2lnkrtTuHv} {hb : ℕ} {Q0 : Sr2lnkrtTuAsTLFDat} {qf : ℕ → ℕ}
    (hc : c ≠ 0) (h1 : jFR ≠ 0) (h2 : jPOOL ≠ 0) (hP : jPB ≠ 0) (hK : c + 170 ≤ K)
    (hF1 : jFR < K) (hF2 : jPOOL < K) (hPK : jPB < K)
    (hh : Sr2lnkrtTuAsTD8Hdr c jFR jPOOL loc h) (hPB : loc jPB = PB)
    (hpre : Sr2lnkrtTuAsTP12Pre c loc B0 z h)
    (hw : (16 : ℤ) ≤ lim.word)
    (hsrc : ∀ x, c + 25 ≤ x → x < c + 50 → 0 ≤ loc x ∧ loc x + 16 ≤ lim.word)
    (hprod : 0 ≤ loc (c + 27) * loc (c + 28))
    (hbd : loc (c + 45) + loc (c + 27) * loc (c + 28) + 4 * loc (c + 26) + 1 + 16 ≤ lim.word) (Q : State → Prop)
    (hQ : ∀ loc' : ℕ → ℤ,
      Sr2lnkrtTuAsGYLocs PB loc' (sr2lnkrtTuAsTLFL B0 z h hb Q0 qf)
        (sr2lnkrtTuAsTD11J c jFR jPOOL jPB K (sr2lnkrtTuAsTP12Kd B0 z h) 0) →
      Sr2lnkrtTuAsTD8Hdr c jFR jPOOL loc' h →
      (∀ x, (x < K ∨ K + 16 * 19 ≤ x) → loc' x = loc x) → Q ⟨loc', μ⟩) :
    Ends lim P d (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTP12Sets c K)) ⟨loc, μ⟩ 1500 Q := by
  refine Ends.mono (T := sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTP12Sets c K)) ?_ (sr2lnkrtTuAsTP12_cost c K) (fun _ h => h)
  refine sr2lnkrtTuAsTP12_block c K hK (sr2lnkrtTuAsTP12_safe c hw hsrc hprod hbd) Q (fun loc' hpost hfr => ?_)
  have hh' := sr2lnkrtTuAsTD12_hdr_frame (by omega) hF1 hF2 hh (fun x hx => hfr x (Or.inl hx))
  have hPB' : loc' jPB = PB := by rw [hfr jPB (Or.inl hPK)]; exact hPB
  exact hQ loc' (sr2lnkrtTuAsTD11_gy hc h1 h2 hP (by omega) hh' _ _ 0 (sr2lnkrtTuAsTP12_ok hpost hPB' hpre)) hh' hfr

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
# TP12c: the B-chain argument set block (`ModSr2LayNestedKindRamTuAsTP12c`)

Prefix `sr2lnkrtTuAsTP12`. Agent TP12, 2026-12-24.

The five `pB` calls (`pR pV pZ pJ pO`) of GX14d/TQ3c as pseudo stage records `TP12BL` (so that `TD11_gy` gives `GYLocs`):
`R = StArgs RCL (nI*totW) B0 PB (HvL h O nT nI)`, `V` (VOF), `Z = StArgs INV nInv B0 PB [POOL,numJ,nP,nPv]` (kind raw), `J = [INV,numJ,B0,PB]` (kind nil),
`O = StArgs JOF (1*totJ) B0 PB (HvL h OJ nT 1)`. Constants live in `[K3, K3 + 16*5)`. Runs AFTER QP2 (layout locals `c+25..` hold the REAL layout).
`sr2lnkrtTuAsTP12B_meets`: `PSets (TP12BSets c jPOOL K3)` ends in `1500` with post `GYLocs PB loc' (TP12BL ..) (TD11J c jFR jPOOL jPB K3 (TP12BKd ..) 0)`, `Hdr`, frame.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

def sr2lnkrtTuAsTP12BF (c jPOOL : ℕ) : List (List (ℕ × Expr)) :=
  [sr2lnkrtTuAsTD12Hv (v (c + 50)) (v (c + 12) *' v (c + 29)) (v (c + 25)) (v (c + 35)) (v (c + 26)) (v (c + 12)),
   sr2lnkrtTuAsTD12Hv (v (c + 51)) (v (c + 12) *' v (c + 29)) (v (c + 25)) (v (c + 35)) (v (c + 26)) (v (c + 12)),
   sr2lnkrtTuAsTD12Raw (v (c + 52)) (v (c + 16)) (v (c + 25)) (v jPOOL) (v (c + 1)) (v (c + 2)) (v (c + 11)) (k 0) (k 0) (k 0) (k 0),
   sr2lnkrtTuAsTD12Nil (v (c + 52)) (v (c + 1)) (v (c + 25)),
   sr2lnkrtTuAsTD12Hv (v (c + 53)) (k 1 *' v (c + 31)) (v (c + 25)) (v (c + 37)) (v (c + 26)) (k 1)]

def sr2lnkrtTuAsTP12BSets (c jPOOL K : ℕ) : List (ℕ × Expr) := sr2lnkrtTuAsTD12Flat K 0 (sr2lnkrtTuAsTP12BF c jPOOL)

theorem sr2lnkrtTuAsTP12BF_len (c jPOOL : ℕ) : (sr2lnkrtTuAsTP12BF c jPOOL).length = 5 := rfl

def sr2lnkrtTuAsTP12BKd (B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (numJ nP nPv POOL : ℕ) : List Sr2lnkrtTuAsTD11Kd :=
  [.hv h.O h.nT h.nI, .hv h.O h.nT h.nI, .raw [POOL, numJ, nP, nPv], .nil, .hv (sr2lnkrtTuLayOJ B0 z) h.nT 1]

/-- The five B calls as stage records (`p` and `val`, `T` are dummies). -/
def sr2lnkrtTuAsTP12BL (B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (numJ nP nPv POOL : ℕ) : List Sr2lnkrtTuChAStg :=
  [⟨0, sr2lnkrtTuLayRCL B0 z, h.nI * z.totW, B0, sr2lnkrtTuHvL h h.O h.nT h.nI, fun _ => 0, 0⟩,
   ⟨0, sr2lnkrtTuLayVOF B0 z, h.nI * z.totW, B0, sr2lnkrtTuHvL h h.O h.nT h.nI, fun _ => 0, 0⟩,
   ⟨0, sr2lnkrtTuLayINV B0 z, (numJ / nP + 1) * nPv, B0, [POOL, numJ, nP, nPv], fun _ => 0, 0⟩,
   ⟨0, sr2lnkrtTuLayINV B0 z, numJ, B0, [], fun _ => 0, 0⟩,
   ⟨0, sr2lnkrtTuLayJOF B0 z, 1 * z.totJ, B0, sr2lnkrtTuHvL h (sr2lnkrtTuLayOJ B0 z) h.nT 1, fun _ => 0, 0⟩]

/-- The concatenated B call arguments (after the leading `x0`). -/
def sr2lnkrtTuAsTP12BArgs (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (numJ nP nPv POOL : ℕ) : List ℤ :=
  ((sr2lnkrtTuAsTP12BL B0 z h numJ nP nPv POOL).map fun s => sr2lake3sStArgs s.A s.n s.H PB s.hv).flatten

set_option maxRecDepth 100000 in
theorem sr2lnkrtTuAsTP12B_cost (c jPOOL K : ℕ) : sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTP12BSets c jPOOL K) ≤ 1500 := by
  simp [sr2lnkrtTuAsTP12BSets, sr2lnkrtTuAsTD12Flat, sr2lnkrtTuAsTD12Stg, sr2lnkrtTuAsTP12BF, sr2lnkrtTuAsTD12Hv,
    sr2lnkrtTuAsTD12Raw, sr2lnkrtTuAsTD12Nil, sr2lnkrtTuAsTDPCost, Expr.cost]

set_option maxRecDepth 100000 in
theorem sr2lnkrtTuAsTP12B_vars_lt (c jPOOL : ℕ) : ∀ fs ∈ sr2lnkrtTuAsTP12BF c jPOOL, ∀ p ∈ fs, ∀ x ∈ sr2lnkrtTuAsTDPVars p.2,
    x < c + 170 ∨ x = jPOOL := by
  simp only [sr2lnkrtTuAsTP12BF, sr2lnkrtTuAsTD12Hv, sr2lnkrtTuAsTD12Raw, sr2lnkrtTuAsTD12Nil,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, sr2lnkrtTuAsTDPVars, List.mem_append,
    List.mem_singleton, List.append_nil, forall_const]
  simp only [or_imp, forall_and, forall_eq, false_implies, implies_true, and_true, true_and, false_or, and_self, or_true, true_or]
  omega

set_option maxRecDepth 100000 in
theorem sr2lnkrtTuAsTP12B_fnd (c jPOOL : ℕ) : ∀ fs ∈ sr2lnkrtTuAsTP12BF c jPOOL, (fs.map Prod.fst).Nodup ∧ ∀ f ∈ fs.map Prod.fst, f < 16 := by
  intro fs hfs
  simp only [sr2lnkrtTuAsTP12BF, List.mem_cons, List.not_mem_nil, or_false] at hfs
  rcases hfs with rfl | rfl | rfl | rfl | rfl <;>
  (try simp only [sr2lnkrtTuAsTD12Hv, sr2lnkrtTuAsTD12Raw, sr2lnkrtTuAsTD12Nil, List.map_cons, List.map_nil]) <;> decide

structure Sr2lnkrtTuAsTP12PreB (c jPOOL : ℕ) (loc : ℕ → ℤ) (B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv)
    (numJ nP nPv POOL : ℕ) : Prop where
  b0 : loc (c + 25) = B0
  nT : loc (c + 26) = h.nT
  nI : loc (c + 12) = h.nI
  totW : loc (c + 29) = z.totW
  totJ : loc (c + 31) = z.totJ
  ow : loc (c + 35) = h.O
  oj : loc (c + 37) = sr2lnkrtTuLayOJ B0 z
  rcl : loc (c + 50) = sr2lnkrtTuLayRCL B0 z
  vof : loc (c + 51) = sr2lnkrtTuLayVOF B0 z
  inv : loc (c + 52) = sr2lnkrtTuLayINV B0 z
  jof : loc (c + 53) = sr2lnkrtTuLayJOF B0 z
  fnJ : loc (c + 1) = numJ
  fnP : loc (c + 2) = nP
  fnPv : loc (c + 11) = nPv
  nInv : loc (c + 16) = (((numJ / nP + 1) * nPv : ℕ) : ℤ)
  pool : loc jPOOL = POOL

theorem sr2lnkrtTuAsTP12B_Hv_ok (B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (numJ nP nPv POOL : ℕ) :
    ∀ j (hj : j < (sr2lnkrtTuAsTP12BL B0 z h numJ nP nPv POOL).length),
      sr2lnkrtTuAsTD11HvOk h (sr2lnkrtTuAsTP12BL B0 z h numJ nP nPv POOL)[j]
        ((sr2lnkrtTuAsTP12BKd B0 z h numJ nP nPv POOL)[j]'(by
          have : (sr2lnkrtTuAsTP12BL B0 z h numJ nP nPv POOL).length = 5 := rfl
          have h2 : (sr2lnkrtTuAsTP12BKd B0 z h numJ nP nPv POOL).length = 5 := rfl
          omega)) := by
  intro j hj
  have : j < 5 := hj
  interval_cases j <;> rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem sr2lnkrtTuAsTP12B_ok {c K jPB jPOOL PB : ℕ} {loc loc' μ : ℕ → ℤ} {B0 : ℕ} {z : Sr2lnkrtTuSz} {h : Sr2lnkrtTuHv}
    {numJ nP nPv POOL : ℕ}
    (hpost : ∀ j (hj : j < 5), ∀ p ∈ (sr2lnkrtTuAsTP12BF c jPOOL)[j]'(by simpa [sr2lnkrtTuAsTP12BF_len] using hj),
        loc' (K + 16 * j + p.1) = p.2.val ⟨loc, μ⟩)
    (hPB : loc' jPB = PB) (hpre : Sr2lnkrtTuAsTP12PreB c jPOOL loc B0 z h numJ nP nPv POOL) :
    sr2lnkrtTuAsTD11Ok jPB K PB loc' h (sr2lnkrtTuAsTP12BL B0 z h numJ nP nPv POOL)
      (sr2lnkrtTuAsTP12BKd B0 z h numJ nP nPv POOL) 0 := by
  refine sr2lnkrtTuAsTD11_ok_of _ _ 0 rfl (sr2lnkrtTuAsTP12B_Hv_ok B0 z h numJ nP nPv POOL) ?_
  intro j hj
  have hj' : j < 5 := hj
  have hp := hpost j hj'
  obtain ⟨b0, nT, nI, totW, totJ, ow, oj, rcl, vof, inv, jof, hnJ, hnP, hnPv, nInv, pool⟩ := hpre
  interval_cases j
  all_goals
    simp only [sr2lnkrtTuAsTP12BF, List.getElem_cons_succ, List.getElem_cons_zero, sr2lnkrtTuAsTD12Hv, sr2lnkrtTuAsTD12Raw,
      sr2lnkrtTuAsTD12Nil,
      List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Expr.val, Op.eval, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.zero_add, Nat.mul_zero,
      Nat.add_zero, Nat.reduceMul, Nat.reduceAdd, b0, nT, nI, totW, totJ, ow, oj, rcl, vof, inv, jof, hnJ, hnP, hnPv, nInv, pool] at hp
    simp only [sr2lnkrtTuAsTP12BL, sr2lnkrtTuAsTP12BKd, List.getElem_cons_succ, List.getElem_cons_zero, sr2lnkrtTuAsTD11Facts,
      sr2lnkrtTuAsTD11L, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
      Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd, Nat.one_mul, one_mul]
    (try constructorm* _ ∧ _) <;> first | omega | skip
  all_goals
    first
    | (simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hp ⊢; omega)
    | (intro j hj; simp only [List.length_cons, List.length_nil] at hj
       interval_cases j <;> simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd, Nat.cast_add] <;> omega)

set_option maxRecDepth 100000 in
theorem sr2lnkrtTuAsTP12B_safe {lim : Limits} {μ loc : ℕ → ℤ} (c jPOOL : ℕ)
    (hw : (16 : ℤ) ≤ lim.word) (hp : 0 ≤ loc (c + 12) * loc (c + 29) ∧ loc (c + 12) * loc (c + 29) ≤ lim.word)
    (hj : 0 ≤ loc (c + 31) ∧ loc (c + 31) ≤ lim.word) :
    ∀ fs ∈ sr2lnkrtTuAsTP12BF c jPOOL, ∀ p ∈ fs, p.2.Safe lim ⟨loc, μ⟩ := by
  simp only [sr2lnkrtTuAsTP12BF, sr2lnkrtTuAsTD12Hv, sr2lnkrtTuAsTD12Raw, sr2lnkrtTuAsTD12Nil,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Expr.Safe, Expr.val, Op.eval, abs_le]
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, true_and, and_true]
  omega

/-- **The B set block, run.** -/
theorem sr2lnkrtTuAsTP12B_block {lim : Limits} {P : Program} {d : ℕ} {μ loc : ℕ → ℤ} (c jPOOL K : ℕ) (hK : c + 170 ≤ K)
    (hpk : jPOOL < K)
    (hS : ∀ fs ∈ sr2lnkrtTuAsTP12BF c jPOOL, ∀ p ∈ fs, p.2.Safe lim ⟨loc, μ⟩) (Q : State → Prop)
    (hQ : ∀ loc' : ℕ → ℤ,
      (∀ j (hj : j < 5), ∀ p ∈ (sr2lnkrtTuAsTP12BF c jPOOL)[j]'(by simpa [sr2lnkrtTuAsTP12BF_len] using hj),
        loc' (K + 16 * j + p.1) = p.2.val ⟨loc, μ⟩) →
      (∀ x, (x < K ∨ K + 16 * 5 ≤ x) → loc' x = loc x) → Q ⟨loc', μ⟩) :
    Ends lim P d (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTP12BSets c jPOOL K)) ⟨loc, μ⟩
      (sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTP12BSets c jPOOL K)) Q := by
  have hb := sr2lnkrtTuAsTD12_Flat_bounds K (sr2lnkrtTuAsTP12BF c jPOOL) 0
    (fun fs h p hp => (sr2lnkrtTuAsTP12B_fnd c jPOOL fs h).2 p.1 (List.mem_map_of_mem hp))
  refine sr2lnkrtTuAsTD12_sets _ loc Q (sr2lnkrtTuAsTD12_Flat_nodup K _ 0 (sr2lnkrtTuAsTP12B_fnd c jPOOL)) ?_ ?_ ?_
  · intro p hp x hx hxm
    obtain ⟨q, hq, hqx⟩ := List.mem_map.1 hxm
    have h1 := (hb q hq).1
    obtain ⟨fs, hfs, r, hr, he⟩ := sr2lnkrtTuAsTD12_Flat_expr K _ 0 p hp
    have h2 := sr2lnkrtTuAsTP12B_vars_lt c jPOOL fs hfs r hr x (by rw [he]; exact hx)
    omega
  · intro p hp
    obtain ⟨fs, hfs, r, hr, he⟩ := sr2lnkrtTuAsTD12_Flat_expr K _ 0 p hp
    rw [← he]; exact hS fs hfs r hr
  · intro loc' h1 h2
    refine hQ loc' (fun j hj p hp => ?_) (fun x hx => h2 x (fun hm => ?_))
    · have := sr2lnkrtTuAsTD12_Flat_mem K (sr2lnkrtTuAsTP12BF c jPOOL) 0 j (by simpa [sr2lnkrtTuAsTP12BF_len] using hj) p hp
      have h := h1 _ this
      simpa [Nat.zero_add] using h
    · obtain ⟨q, hq, hqx⟩ := List.mem_map.1 hm
      have := hb q hq
      simp only [sr2lnkrtTuAsTP12BF_len] at this
      omega

/-- **The B set block as a Hoare triple.** -/
theorem sr2lnkrtTuAsTP12B_meets {lim : Limits} {P : Program} {d : ℕ} {μ loc : ℕ → ℤ} {c K jFR jPOOL jPB PB : ℕ}
    {B0 : ℕ} {z : Sr2lnkrtTuSz} {h : Sr2lnkrtTuHv} {numJ nP nPv POOL : ℕ}
    (hc : c ≠ 0) (h1 : jFR ≠ 0) (h2 : jPOOL ≠ 0) (hP : jPB ≠ 0) (hK : c + 170 ≤ K)
    (hF1 : jFR < K) (hF2 : jPOOL < K) (hPK : jPB < K)
    (hh : Sr2lnkrtTuAsTD8Hdr c jFR jPOOL loc h) (hPB : loc jPB = PB)
    (hpre : Sr2lnkrtTuAsTP12PreB c jPOOL loc B0 z h numJ nP nPv POOL)
    (hw : (16 : ℤ) ≤ lim.word) (hp : 0 ≤ loc (c + 12) * loc (c + 29) ∧ loc (c + 12) * loc (c + 29) ≤ lim.word)
    (hj : 0 ≤ loc (c + 31) ∧ loc (c + 31) ≤ lim.word) (Q : State → Prop)
    (hQ : ∀ loc' : ℕ → ℤ,
      Sr2lnkrtTuAsGYLocs PB loc' (sr2lnkrtTuAsTP12BL B0 z h numJ nP nPv POOL)
        (sr2lnkrtTuAsTD11J c jFR jPOOL jPB K (sr2lnkrtTuAsTP12BKd B0 z h numJ nP nPv POOL) 0) →
      Sr2lnkrtTuAsTD8Hdr c jFR jPOOL loc' h →
      (∀ x, (x < K ∨ K + 16 * 5 ≤ x) → loc' x = loc x) → Q ⟨loc', μ⟩) :
    Ends lim P d (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTP12BSets c jPOOL K)) ⟨loc, μ⟩ 1500 Q := by
  refine Ends.mono (T := sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTP12BSets c jPOOL K)) ?_ (sr2lnkrtTuAsTP12B_cost c jPOOL K) (fun _ h => h)
  refine sr2lnkrtTuAsTP12B_block c jPOOL K hK hF2 (sr2lnkrtTuAsTP12B_safe c jPOOL hw hp hj) Q (fun loc' hpost hfr => ?_)
  have hh' := sr2lnkrtTuAsTD12_hdr_frame (by omega) hF1 hF2 hh (fun x hx => hfr x (Or.inl hx))
  have hPB' : loc' jPB = PB := by rw [hfr jPB (Or.inl hPK)]; exact hPB
  exact hQ loc' (sr2lnkrtTuAsTD11_gy hc h1 h2 hP (by omega) hh' _ _ 0 (sr2lnkrtTuAsTP12B_ok hpost hPB' hpre)) hh' hfr

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# TP12d: the call lemma with an argument guard, `FrOk`/`BOk` from the set blocks (`ModSr2LayNestedKindRamTuAsTP12d`)

Prefix `sr2lnkrtTuAsTP12`. Agent TP12, 2026-12-24.

* `sr2lnkrtTuAsTP12_call` (= TD14_call with `∀ args, Ok args → Meets`, and `Ok (js.map loc)`), time `js.length + 2 + T + T2`.
* `sr2lnkrtTuAsTP12FrJs c jFR jPOOL jPB K2 B0 z h` = `c :: [c+38, c+27, c+25, jPB, c+19] ++ (TD11J ..).flatten` (caller's argument locals of `pF`; `c` = the arbitrary `x0`).
* `FrOk args := ∃ x0, args = x0 :: (aRep ++ (L.map StArgs).flatten)` with `aRep = StArgs REP nE B0 PB [EDGE]`.
* `sr2lnkrtTuAsTP12_frok`: `GYLocs PB loc L (TD11J ..)` and the five Rep locals hold `aRep` => `FrOk (FrJs.map loc)`.
* `sr2lnkrtTuAsTP12_bok`: likewise `BOk (BJs.map loc)`, `BOk args := ∃ x0, args = x0 :: BArgs`.
OPEN DESIGN POINT (for main): the ex-slot locals `c+55+i` of the header at the time of the pB call hold only the slots set so far (slots 5..11,14..28,37,41..53 are set by the tail block AFTER pB);
so the pB header `exB` is `i ↦ loc (c+55+i)` at that time and TQ3c's hypotheses on `ex` (slot 37 = lamB, `hexS`) must be stated for `exB` (or slot 37 := lamB = ChAE must be added to the B set block).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsTP12_call {lim : Limits} {P : Program} {d p T T2 : ℕ} {μ : ℕ → ℤ} {R : ℤ → (ℕ → ℤ) → Prop}
    {Ok : List ℤ → Prop} (hm : ∀ args : List ℤ, Ok args → Meets lim P p (d + 1) args μ T R) (hd : d < lim.depth)
    (js : List ℕ) (loc : ℕ → ℤ) (hOk : Ok (js.map loc))
    {s : Stmt} {Q : State → Prop}
    (ht : ∀ r μ', R r μ' → Ends lim P d s ⟨Function.update loc 0 r, μ'⟩ T2 Q) :
    Ends lim P d (sr2lnkrtTuAsTDCall p js ;; s) ⟨loc, μ⟩ (js.length + 2 + T + T2) Q := by
  have := sr2lnkrtTuAsGY_cons (js := js) (args := js.map loc) (loc := loc) (μ := μ) (R1 := R) (s := s) (Q := Q)
    rfl (hm _ hOk) hd ht
  simpa using this

/-- Caller-side argument locals of `pF`. -/
def sr2lnkrtTuAsTP12FrJs (c jFR jPOOL jPB K2 B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) : List ℕ :=
  c :: ([c + 38, c + 27, c + 25, jPB, c + 19] ++
    (sr2lnkrtTuAsTD11J c jFR jPOOL jPB K2 (sr2lnkrtTuAsTP12Kd B0 z h) 0).flatten)

/-- The argument list of the front call after the leading `x0`. -/
def sr2lnkrtTuAsTP12FrArgs (PB B0 EDGE : ℕ) (z : Sr2lnkrtTuSz) (L : List Sr2lnkrtTuChAStg) : List ℤ :=
  sr2lake3sStArgs (sr2lnkrtTuLayREP B0 z) z.nE B0 PB [EDGE] ++ (L.map fun s => sr2lake3sStArgs s.A s.n s.H PB s.hv).flatten

def Sr2lnkrtTuAsTP12FrOk (PB B0 EDGE : ℕ) (z : Sr2lnkrtTuSz) (L : List Sr2lnkrtTuChAStg) (args : List ℤ) : Prop :=
  ∃ x0 : ℤ, args = x0 :: sr2lnkrtTuAsTP12FrArgs PB B0 EDGE z L

theorem sr2lnkrtTuAsTP12_flat_locs {PB : ℕ} {loc : ℕ → ℤ} :
    ∀ {L : List Sr2lnkrtTuChAStg} {J : List (List ℕ)}, Sr2lnkrtTuAsGYLocs PB loc L J →
      (J.flatten).map loc = (L.map fun s => sr2lake3sStArgs s.A s.n s.H PB s.hv).flatten
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | s :: L, j :: J, ⟨h1, h0, h2⟩ => by
    simp only [List.flatten_cons, List.map_append, List.map_cons]
    rw [show j.map loc = _ from h1, sr2lnkrtTuAsTP12_flat_locs h2]

theorem sr2lnkrtTuAsTP12_frok {c jFR jPOOL jPB K2 PB B0 EDGE : ℕ} {z : Sr2lnkrtTuSz} {h : Sr2lnkrtTuHv} {loc : ℕ → ℤ}
    {L : List Sr2lnkrtTuChAStg}
    (hrep : Sr2lnkrtTuAsTDLocs loc [c + 38, c + 27, c + 25, jPB, c + 19] (sr2lake3sStArgs (sr2lnkrtTuLayREP B0 z) z.nE B0 PB [EDGE]))
    (hgy : Sr2lnkrtTuAsGYLocs PB loc L (sr2lnkrtTuAsTD11J c jFR jPOOL jPB K2 (sr2lnkrtTuAsTP12Kd B0 z h) 0)) :
    Sr2lnkrtTuAsTP12FrOk PB B0 EDGE z L ((sr2lnkrtTuAsTP12FrJs c jFR jPOOL jPB K2 B0 z h).map loc) := by
  refine ⟨loc c, ?_⟩
  unfold sr2lnkrtTuAsTP12FrJs sr2lnkrtTuAsTP12FrArgs
  rw [List.map_cons, List.map_append, show List.map loc [c + 38, c + 27, c + 25, jPB, c + 19] = _ from hrep,
    sr2lnkrtTuAsTP12_flat_locs hgy]

/-- Caller-side argument locals of `pB`. -/
def sr2lnkrtTuAsTP12BJs (c jFR jPOOL jPB K3 B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (numJ nP nPv POOL : ℕ) : List ℕ :=
  c :: (sr2lnkrtTuAsTD11J c jFR jPOOL jPB K3 (sr2lnkrtTuAsTP12BKd B0 z h numJ nP nPv POOL) 0).flatten

def Sr2lnkrtTuAsTP12BOk (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (numJ nP nPv POOL : ℕ) (args : List ℤ) : Prop :=
  ∃ x0 : ℤ, args = x0 :: sr2lnkrtTuAsTP12BArgs PB B0 z h numJ nP nPv POOL

theorem sr2lnkrtTuAsTP12_bok {c jFR jPOOL jPB K3 PB B0 : ℕ} {z : Sr2lnkrtTuSz} {h : Sr2lnkrtTuHv} {numJ nP nPv POOL : ℕ}
    {loc : ℕ → ℤ}
    (hgy : Sr2lnkrtTuAsGYLocs PB loc (sr2lnkrtTuAsTP12BL B0 z h numJ nP nPv POOL)
      (sr2lnkrtTuAsTD11J c jFR jPOOL jPB K3 (sr2lnkrtTuAsTP12BKd B0 z h numJ nP nPv POOL) 0)) :
    Sr2lnkrtTuAsTP12BOk PB B0 z h numJ nP nPv POOL ((sr2lnkrtTuAsTP12BJs c jFR jPOOL jPB K3 B0 z h numJ nP nPv POOL).map loc) := by
  refine ⟨loc c, ?_⟩
  simp only [sr2lnkrtTuAsTP12BJs, List.map_cons, sr2lnkrtTuAsTP12BArgs]
  rw [sr2lnkrtTuAsTP12_flat_locs hgy]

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
# TP13a: primed prologue, layer 1 (`ModSr2LayNestedKindRamTuAsTP13a`)

Prefix `sr2lnkrtTuAsTP13`. Agent TP13, 2026-12-24.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 4000000 in
/-- Copy of `sr2lnkrtTuAsTDQ_p1b` with a stronger frame (slots 5..11, 14..28 untouched). -/
theorem sr2lnkrtTuAsTP13_p1b {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ}
    (a nP pO nW nI nInv nMK EDG nE CLS nT TUP N B0 : ℕ) (z : Sr2lnkrtTuSz)
    (hz1 : z.nT = nT) (hz2 : z.nE = nE) (hz3 : z.nW = nW) (hz4 : z.totW = 0)
    (hz5 : z.totN = 0) (hz6 : z.totJ = 0) (hz7 : z.nInv = nInv) (hz8 : z.nI = nI) (hz9 : z.nMK = nMK)
    (hB0 : B0 = TUP + 1 + 16 * nT) (hw : (sr2lnkrtTuLayEnd B0 z : ℤ) ≤ lim.word)
    (h16 : (16 : ℤ) ≤ lim.word) (hnP1 : 1 ≤ nP) (hnPw : (nP : ℤ) ≤ lim.word) (hpO : (pO : ℤ) ≤ lim.word)
    (hlP : loc (a + 2) = nP) (hlW : loc (a + 10) = nW) (hlI : loc (a + 12) = nI)
    (hlV : loc (a + 16) = nInv) (hlM : loc (a + 17) = nMK) (hlE : loc (a + 19) = EDG)
    (hlU : loc (a + 23) = TUP) (hlN : loc (a + 24) = N)
    (h1 : 1 ≤ EDG) (hEs : EDG < lim.space) (hCs : CLS < lim.space) (hw1 : (1 : ℤ) ≤ lim.word)
    (hwE : (EDG : ℤ) ≤ lim.word) (hE : μ EDG = nE) (hC : μ (EDG - 1) = CLS) (hT : μ CLS = nT)
    (hwnE : (nE : ℤ) ≤ lim.word) (hwC : (CLS : ℤ) ≤ lim.word) (hwT : (nT : ℤ) ≤ lim.word)
    {Q : State → Prop}
    (hQ : ∀ loc' : ℕ → ℤ, loc' (a + 20) = nE → loc' (a + 21) = CLS → loc' (a + 22) = nT →
      (∀ i < 30, loc' (a + 25 + i) = (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0) →
      (∀ i ∈ sr2lnkrtTuAsTDQKnown, loc' (a + 55 + i) = sr2lnkrtTuAsTDQSlot N nE EDG CLS nI nP pO i) →
      (∀ i, (i < a + 20 ∨ (a + 23 ≤ i ∧ i < a + 25) ∨ a + 85 ≤ i ∨ (a + 60 ≤ i ∧ i < a + 67) ∨ (a + 69 ≤ i ∧ i < a + 84)) → loc' i = loc i) → Q ⟨loc', μ⟩) :
    Ends lim P d (sr2lnkrtTuAsTDQP1b a pO) ⟨loc, μ⟩ 371 Q := by
  have hBle : (B0 : ℤ) ≤ lim.word := by
    refine le_trans ?_ hw
    simp only [sr2lnkrtTuLayEnd, sr2lnkrtTuLayJOF, sr2lnkrtTuLayINV, sr2lnkrtTuLayVOF, sr2lnkrtTuLayRCL,
      sr2lnkrtTuLayMKX, sr2lnkrtTuLayMKT, sr2lnkrtTuLayNB, sr2lnkrtTuLayWB, sr2lnkrtTuLayDWE, sr2lnkrtTuLayCk1,
      sr2lnkrtTuLayCd, sr2lnkrtTuLayCl, sr2lnkrtTuLayCb, sr2lnkrtTuLayCk, sr2lnkrtTuLayCx, sr2lnkrtTuLayREP,
      sr2lnkrtTuLayOJ, sr2lnkrtTuLayON, sr2lnkrtTuLayOW, sr2lnkrtTuLayH]
    exact_mod_cast (by omega : B0 ≤ _)
  have hs0 := sr2lnkrtTuAsTDQ_s0_ok (lim := lim) (μ := μ) a nP pO nW nI nInv nMK EDG nE CLS nT TUP N B0 z hz1 hz2 hz3 hz4 hz5
    hz6 hz7 hz8 hz9 hB0 hBle h16 hnP1 hnPw hpO
  have tA := sr2lnkrtTuAsTDQ_tA a (sr2lnkrtTuAsTDQHead nP nW nI nInv nMK EDG nE CLS nT TUP N)
    (sr2lnkrtTuAsTDQLay B0 z) (sr2lnkrtTuAsTDQSlot N nE EDG CLS nI nP pO)
  have tL := sr2lnkrtTuAsTDQ_tL a (sr2lnkrtTuAsTDQHead nP nW nI nInv nMK EDG nE CLS nT TUP N)
    (sr2lnkrtTuAsTDQLay B0 z) (sr2lnkrtTuAsTDQSlot N nE EDG CLS nI nP pO)
  have tS := sr2lnkrtTuAsTDQ_tS a (sr2lnkrtTuAsTDQHead nP nW nI nInv nMK EDG nE CLS nT TUP N)
    (sr2lnkrtTuAsTDQLay B0 z) (sr2lnkrtTuAsTDQSlot N nE EDG CLS nI nP pO)
  generalize sr2lnkrtTuAsTDQTgt a (sr2lnkrtTuAsTDQHead nP nW nI nInv nMK EDG nE CLS nT TUP N)
    (sr2lnkrtTuAsTDQLay B0 z) (sr2lnkrtTuAsTDQSlot N nE EDG CLS nI nP pO) = tgt at *
  unfold sr2lnkrtTuAsTDQP1b
  refine Ends.mono (T := 11 + sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTDQS0 a pO) + 240) ?_
    (by have := sr2lnkrtTuAsTDQ_s0_cost a pO; omega) fun _ h => h
  refine Ends.next 11 (sr2lnkrtTuAsTDN_read_ends (lE := a + 19) (jE := a + 20) (jC := a + 21) (jT := a + 22)
    hlE h1 hEs hCs hw1 hwE hE hC hT (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hwnE hwC hwT ?_)
    (by omega)
  intro loc1 e1 e2 e3 hF1
  refine Ends.next (sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTDQS0 a pO))
    (sr2lnkrtTuAsTD_sets (tgt := tgt) (μ := μ) (sr2lnkrtTuAsTDQS0 a pO)
      [a + 2, a + 10, a + 12, a + 16, a + 17, a + 19, a + 20, a + 21, a + 22, a + 23, a + 24] loc1 _ ?_ hs0 ?_)
    (by omega)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [tA 2 (by norm_num), hF1 _ (by omega) (by omega) (by omega), hlP]; rfl
    · rw [tA 10 (by norm_num), hF1 _ (by omega) (by omega) (by omega), hlW]; rfl
    · rw [tA 12 (by norm_num), hF1 _ (by omega) (by omega) (by omega), hlI]; rfl
    · rw [tA 16 (by norm_num), hF1 _ (by omega) (by omega) (by omega), hlV]; rfl
    · rw [tA 17 (by norm_num), hF1 _ (by omega) (by omega) (by omega), hlM]; rfl
    · rw [tA 19 (by norm_num), hF1 _ (by omega) (by omega) (by omega), hlE]; rfl
    · rw [tA 20 (by norm_num), e1]; rfl
    · rw [tA 21 (by norm_num), e2]; rfl
    · rw [tA 22 (by norm_num), e3]; rfl
    · rw [tA 23 (by norm_num), hF1 _ (by omega) (by omega) (by omega), hlU]; rfl
    · rw [tA 24 (by norm_num), hF1 _ (by omega) (by omega) (by omega), hlN]; rfl
  intro loc2 h2 hF2
  have hin : ∀ i < 10, loc2 (a + 25 + i) = (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 := by
    intro i hi
    rw [h2 _ (by simp only [sr2lnkrtTuAsTDQS0, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false]; interval_cases i <;> simp), tL i (by omega)]
    rfl
  refine Ends.mono (sr2lnkrtTuAsTDP_lay (a + 25) B0 z hw hin ?_) (by omega) (fun _ h => h)
  intro loc3 h3 hF3
  have hF3' : ∀ j, (j < a + 25 ∨ a + 55 ≤ j) → loc3 j = loc2 j := fun j hj => hF3 j (by omega)
  refine hQ loc3 ?_ ?_ ?_ h3 ?_ ?_
  · rw [hF3' _ (by omega)]
    rw [h2 (a + 20) (by simp [sr2lnkrtTuAsTDQS0]), tA 20 (by norm_num)]; rfl
  · rw [hF3' _ (by omega)]
    rw [h2 (a + 21) (by simp [sr2lnkrtTuAsTDQS0]), tA 21 (by norm_num)]; rfl
  · rw [hF3' _ (by omega)]
    rw [h2 (a + 22) (by simp [sr2lnkrtTuAsTDQS0]), tA 22 (by norm_num)]; rfl
  · intro i hi
    rw [hF3' _ (by omega)]
    rw [h2 _ ?_, tS i]
    simp only [sr2lnkrtTuAsTDQKnown, List.mem_cons, List.not_mem_nil, or_false] at hi
    simp only [sr2lnkrtTuAsTDQS0, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro i hi
    rw [hF3' _ (by omega), hF2 _ ?_, hF1 _ (by omega) (by omega) (by omega)]
    simp only [sr2lnkrtTuAsTDQS0, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
    omega




/-- `TP12Pre` from the layout locals (z0 or real `z`; totals-0 only needed by the front). -/
theorem sr2lnkrtTuAsTP13_pre0 {c : ℕ} {loc : ℕ → ℤ} {B0 : ℕ} {z : Sr2lnkrtTuSz} {h : Sr2lnkrtTuHv}
    (hL : ∀ i < 30, loc (c + 25 + i) = (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0)
    (htW : z.totW = 0) (htN : z.totN = 0) (hnT : h.nT = z.nT) (hnW : h.nW = z.nW)
    (hO : h.O = sr2lnkrtTuLayOW B0) (hNO : h.NO = sr2lnkrtTuLayON B0 z) (hWB : h.WB = sr2lnkrtTuLayWB B0 z)
    (hNB : h.NB = sr2lnkrtTuLayNB B0 z) : Sr2lnkrtTuAsTP12Pre c loc B0 z h := by
  have g : ∀ i (hi : i < 30), loc (c + 25 + i) = (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 := hL
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, htW, htN, hnT, hnW, hO, hNO, hWB, hNB⟩
  · have := g 0 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals] using this
  · have := g 1 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals] using this
  · have := g 2 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals] using this
  · have := g 3 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals] using this
  · have := g 9 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals] using this
  · have := g 10 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals] using this
  · have := g 11 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals] using this
  · have := g 12 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals] using this
  · have := g 14 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals] using this
  · have := g 15 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals] using this
  · have := g 16 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals] using this
  · have := g 17 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals] using this
  · have := g 18 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals] using this
  · have := g 19 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals] using this
  · have := g 20 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals] using this
  · have := g 21 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals] using this
  · have := g 22 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals] using this
  · have := g 23 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals] using this
  · have := g 24 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals] using this

/-- `TP12PreB` from the (real) layout locals and the stage-A locals. -/
theorem sr2lnkrtTuAsTP13_preB {c jPOOL : ℕ} {loc : ℕ → ℤ} {B0 : ℕ} {z : Sr2lnkrtTuSz} {h : Sr2lnkrtTuHv}
    {numJ nP nPv POOL : ℕ}
    (hL : ∀ i < 30, loc (c + 25 + i) = (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0)
    (hnT : h.nT = z.nT) (hnI : h.nI = z.nI) (hO : h.O = sr2lnkrtTuLayOW B0)
    (h12 : loc (c + 12) = h.nI) (h1 : loc (c + 1) = numJ) (h2 : loc (c + 2) = nP) (h11 : loc (c + 11) = nPv)
    (h16 : loc (c + 16) = (((numJ / nP + 1) * nPv : ℕ) : ℤ)) (hpool : loc jPOOL = POOL) :
    Sr2lnkrtTuAsTP12PreB c jPOOL loc B0 z h numJ nP nPv POOL := by
  have g : ∀ i (hi : i < 30), loc (c + 25 + i) = (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 := hL
  refine ⟨?_, ?_, h12, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h1, h2, h11, h16, hpool⟩
  · have := g 0 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals] using this
  · have := g 1 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals, hnT] using this
  · have := g 4 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals] using this
  · have := g 6 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals] using this
  · have := g 10 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals, hO] using this
  · have := g 12 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals] using this
  · have := g 25 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals] using this
  · have := g 26 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals] using this
  · have := g 27 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals] using this
  · have := g 28 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals] using this


theorem sr2lnkrtTuAsTP13_hsrc0 {c : ℕ} {loc : ℕ → ℤ} {B0 : ℕ} {z : Sr2lnkrtTuSz} {W : ℤ}
    (hL : ∀ i < 30, loc (c + 25 + i) = (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0)
    (hbL : ∀ i < 30, 0 ≤ (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 ∧ (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 + 16 ≤ W) :
    ∀ x, c + 25 ≤ x → x < c + 50 → 0 ≤ loc x ∧ loc x + 16 ≤ W := by
  intro x h1 h2
  have e : x = c + 25 + (x - c - 25) := by omega
  rw [e, hL _ (by omega)]
  exact hbL _ (by omega)

theorem sr2lnkrtTuAsTP13_hbd0 {c : ℕ} {loc : ℕ → ℤ} {B0 : ℕ} {z : Sr2lnkrtTuSz} {W : ℤ}
    (hL : ∀ i < 30, loc (c + 25 + i) = (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0)
    (hbL : ∀ i < 30, 0 ≤ (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 ∧ (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 + 16 ≤ W) :
    0 ≤ loc (c + 27) * loc (c + 28) ∧
    loc (c + 45) + loc (c + 27) * loc (c + 28) + 4 * loc (c + 26) + 1 + 16 ≤ W := by
  have g : ∀ i (hi : i < 30), loc (c + 25 + i) = (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 := hL
  have a1 := g 20 (by norm_num)
  have a2 := g 2 (by norm_num)
  have a3 := g 3 (by norm_num)
  have a4 := g 1 (by norm_num)
  have b2 := hbL 2 (by norm_num)
  have b3 := hbL 3 (by norm_num)
  have b21 := hbL 21 (by norm_num)
  simp only [sr2lnkrtTuAsTDPLayVals, List.getD_cons_succ, List.getD_cons_zero] at a1 a2 a3 a4 b2 b3 b21
  have e9 : sr2lnkrtTuLayWB B0 z = sr2lnkrtTuLayDWE B0 z + z.nE * z.nW + (5 * z.nT + 2) := rfl
  have e : ((sr2lnkrtTuLayWB B0 z : ℕ) : ℤ) = (sr2lnkrtTuLayDWE B0 z : ℤ) + z.nE * z.nW + (5 * z.nT + 2) := by
    rw [e9]; push_cast; ring
  have e1 : c + 25 + 20 = c + 45 := rfl
  have e2 : c + 25 + 2 = c + 27 := rfl
  have e3 : c + 25 + 3 = c + 28 := rfl
  have e4 : c + 25 + 1 = c + 26 := rfl
  rw [e1] at a1; rw [e2] at a2; rw [e3] at a3; rw [e4] at a4
  rw [a1, a2, a3, a4]
  refine ⟨by positivity, ?_⟩
  have : (0 : ℤ) ≤ z.nT := by positivity
  linarith


/-- The totals-0 provisional size record. -/
def sr2lnkrtTuAsTP13z0 (z : Sr2lnkrtTuSz) : Sr2lnkrtTuSz := { z with totW := 0, totN := 0, totJ := 0 }

/-- Header ex slots at the front call: the phase-1 slots, all others 0. -/
def sr2lnkrtTuAsTP13Ex0 (N nE EDG CLS nI nP pO : ℕ) (i : ℕ) : ℕ :=
  if i = 0 then N else if i = 1 then nE else if i = 2 then EDG else if i = 3 then CLS else if i = 4 then nI
  else if i = 13 then pO else if i = 29 then nP else 0

/-- Header ex slots at the B call: additionally slot 37 = `ChAE`. -/
def sr2lnkrtTuAsTP13ExB (N nE EDG CLS nI nP pO E : ℕ) (i : ℕ) : ℕ :=
  if i = 37 then E else sr2lnkrtTuAsTP13Ex0 N nE EDG CLS nI nP pO i

/-- The front header (totals-0 layout). -/
def sr2lnkrtTuAsTP13h0 (B0 : ℕ) (z : Sr2lnkrtTuSz) (P t Kc FR nF nB PV PA numJ nP EDG POOL numR : ℕ) (Ex : ℕ → ℕ) : Sr2lnkrtTuHv :=
  { sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP13z0 z) P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL numR with ex := Ex }

/-- The B-call header (real layout). -/
def sr2lnkrtTuAsTP13hB (B0 : ℕ) (z : Sr2lnkrtTuSz) (P t Kc FR nF nB PV PA numJ nP EDG POOL numR : ℕ) (Ex : ℕ → ℕ) : Sr2lnkrtTuHv :=
  { sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL numR with ex := Ex }

/-- The slot-frame set (cells untouched by `QPro` besides the c+85.. region). -/
def Sr2lnkrtTuAsTP13Fr (c i : ℕ) : Prop :=
  i < c ∨ i = c + 19 ∨ (c + 23 ≤ i ∧ i < c + 25) ∨ c + 85 ≤ i ∨ (c + 60 ≤ i ∧ i < c + 67) ∨ (c + 69 ≤ i ∧ i < c + 84)

/-- State after the primed prologue, front call and phase 2. -/
def Sr2lnkrtTuAsTP13S1 (c K2 P numJ nP Scr t Kc nTg nF nB PA PV nE CLS nT EDG N pO B0 : ℕ) (z : Sr2lnkrtTuSz)
    (loc0 loc : ℕ → ℤ) : Prop :=
  (∀ i < 19, loc (c + i) = (sr2lnkrtTuAsTDPA19 P numJ nP Scr t Kc nTg nF nB PA PV).getD i 0) ∧
  loc (c + 20) = nE ∧ loc (c + 21) = CLS ∧ loc (c + 22) = nT ∧
  (∀ i < 30, loc (c + 25 + i) = (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0) ∧
  (∀ i ∈ sr2lnkrtTuAsTDQKnown, loc (c + 55 + i) = sr2lnkrtTuAsTDQSlot N nE EDG CLS (nTg / nF) nP pO i) ∧
  (∀ i, i ≠ 0 → Sr2lnkrtTuAsTP13Fr c i → (i < K2 ∨ K2 + 304 ≤ i) → loc i = loc0 i)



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
# TP13b: the B block with the extra `ChAE` slot set (`ModSr2LayNestedKindRamTuAsTP13b`)

Prefix `sr2lnkrtTuAsTP13`. Agent TP13, 2026-12-24.

`sr2lnkrtTuAsTP13BSets c jPOOL K3 = (c+92, v(c+54) + (5*v(c+26) + 2)) :: TP12BSets c jPOOL K3`:
slot 37 of the header (= local `c+92`) is set to `ChAE = End + 5 nT + 2` first (real layout locals, after QP2).
`sr2lnkrtTuAsTP13B_meets`: time `1520`; the TP12B block runs on the updated locals.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

def sr2lnkrtTuAsTP13ChAEe (c : ℕ) : Expr := v (c + 54) +' (k 5 *' v (c + 26) +' k 2)

def sr2lnkrtTuAsTP13BSets (c jPOOL K : ℕ) : List (ℕ × Expr) :=
  (c + 92, sr2lnkrtTuAsTP13ChAEe c) :: sr2lnkrtTuAsTP12BSets c jPOOL K

theorem sr2lnkrtTuAsTP13_cons_sets {lim : Limits} {P : Program} {d : ℕ} {μ loc : ℕ → ℤ} {j : ℕ} {e : Expr}
    {l : List (ℕ × Expr)} {T : ℕ} {Q : State → Prop} (hs : e.Safe lim ⟨loc, μ⟩)
    (h : Ends lim P d (sr2lnkrtTuAsTDPSets l) ⟨Function.update loc j (e.val ⟨loc, μ⟩), μ⟩ T Q) :
    Ends lim P d (sr2lnkrtTuAsTDPSets ((j, e) :: l)) ⟨loc, μ⟩ (e.cost + 1 + T) Q := by
  simp only [sr2lnkrtTuAsTDPSets]
  refine Ends.next (e.cost + 1) (Ends.set hs le_rfl ?_) (by omega)
  have hT : e.cost + 1 + T - (e.cost + 1) = T := by omega
  rw [hT]; exact h

theorem sr2lnkrtTuAsTP13_ChAEe_cost (c : ℕ) : (sr2lnkrtTuAsTP13ChAEe c).cost + 1 ≤ 20 := by
  simp [sr2lnkrtTuAsTP13ChAEe, Expr.cost]

theorem sr2lnkrtTuAsTP13_ChAEe_val (c : ℕ) (σ : State) :
    (sr2lnkrtTuAsTP13ChAEe c).val σ = σ.loc (c + 54) + (5 * σ.loc (c + 26) + 2) := by
  simp [sr2lnkrtTuAsTP13ChAEe, Expr.val, Op.eval]

theorem sr2lnkrtTuAsTP13_ChAEe_safe {lim : Limits} (c : ℕ) (σ : State) (hw : (16 : ℤ) ≤ lim.word)
    (h1 : 0 ≤ σ.loc (c + 54)) (h2 : 0 ≤ σ.loc (c + 26))
    (hb : σ.loc (c + 54) + (5 * σ.loc (c + 26) + 2) ≤ lim.word) : (sr2lnkrtTuAsTP13ChAEe c).Safe lim σ := by
  simp only [sr2lnkrtTuAsTP13ChAEe, Expr.Safe, Expr.val, Op.eval, abs_le]
  simp only [Nat.cast_ofNat]
  (try constructorm* _ ∧ _) <;> first | trivial | omega


/-- **The B block (with the slot-37 set) as a Hoare triple.** -/
theorem sr2lnkrtTuAsTP13B_meets {lim : Limits} {P : Program} {d : ℕ} {μ loc : ℕ → ℤ} {c K jFR jPOOL jPB PB : ℕ}
    {B0 : ℕ} {z : Sr2lnkrtTuSz} {h : Sr2lnkrtTuHv} {numJ nP nPv POOL : ℕ}
    (hc : c ≠ 0) (h1 : jFR ≠ 0) (h2 : jPOOL ≠ 0) (hP : jPB ≠ 0) (hK : c + 170 ≤ K)
    (hF1 : jFR < K) (hF2 : jPOOL < K) (hPK : jPB < K)
    (hw : (16 : ℤ) ≤ lim.word) (hEnd0 : 0 ≤ loc (c + 54)) (hnT0 : 0 ≤ loc (c + 26))
    (hbE : loc (c + 54) + (5 * loc (c + 26) + 2) ≤ lim.word)
    (hh : Sr2lnkrtTuAsTD8Hdr c jFR jPOOL (Function.update loc (c + 92) (loc (c + 54) + (5 * loc (c + 26) + 2))) h)
    (hPB : Function.update loc (c + 92) (loc (c + 54) + (5 * loc (c + 26) + 2)) jPB = PB)
    (hpre : Sr2lnkrtTuAsTP12PreB c jPOOL (Function.update loc (c + 92) (loc (c + 54) + (5 * loc (c + 26) + 2)))
      B0 z h numJ nP nPv POOL)
    (hp : 0 ≤ loc (c + 12) * loc (c + 29) ∧ loc (c + 12) * loc (c + 29) ≤ lim.word)
    (hj : 0 ≤ loc (c + 31) ∧ loc (c + 31) ≤ lim.word) (Q : State → Prop)
    (hQ : ∀ loc' : ℕ → ℤ,
      Sr2lnkrtTuAsGYLocs PB loc' (sr2lnkrtTuAsTP12BL B0 z h numJ nP nPv POOL)
        (sr2lnkrtTuAsTD11J c jFR jPOOL jPB K (sr2lnkrtTuAsTP12BKd B0 z h numJ nP nPv POOL) 0) →
      Sr2lnkrtTuAsTD8Hdr c jFR jPOOL loc' h →
      (∀ x, (x < K ∨ K + 16 * 5 ≤ x) →
        loc' x = Function.update loc (c + 92) (loc (c + 54) + (5 * loc (c + 26) + 2)) x) → Q ⟨loc', μ⟩) :
    Ends lim P d (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTP13BSets c jPOOL K)) ⟨loc, μ⟩ 1520 Q := by
  refine Ends.mono (T := (sr2lnkrtTuAsTP13ChAEe c).cost + 1 + 1500) ?_
    (by have := sr2lnkrtTuAsTP13_ChAEe_cost c; omega) (fun _ h => h)
  refine sr2lnkrtTuAsTP13_cons_sets (sr2lnkrtTuAsTP13_ChAEe_safe c ⟨loc, μ⟩ hw hEnd0 hnT0 hbE) ?_
  rw [sr2lnkrtTuAsTP13_ChAEe_val]
  exact sr2lnkrtTuAsTP12B_meets hc h1 h2 hP hK hF1 hF2 hPK hh hPB hpre hw
    (by simpa [Function.update, show c + 12 ≠ c + 92 by omega, show c + 29 ≠ c + 92 by omega] using hp)
    (by simpa [Function.update, show c + 31 ≠ c + 92 by omega] using hj) Q hQ


set_option maxHeartbeats 16000000 in
/-- Header at the B call (real layout, slot 37 = `ChAE`), from the state after phase 2 (`S1'`) and the slot-37 set. -/
theorem sr2lnkrtTuAsTP13_hdrB {c K2 P numJ nP Scr t Kc nTg nF nB PA PV nE CLS nT EDG N pO B0 : ℕ} {z : Sr2lnkrtTuSz}
    {loc0 loc2 : ℕ → ℤ} {jFR jPOOL FR POOL numR : ℕ}
    (hS1 : Sr2lnkrtTuAsTP13S1 c K2 P numJ nP Scr t Kc nTg nF nB PA PV nE CLS nT EDG N pO B0 z loc0 loc2)
    (hz3 : z.nW = 3 * nB) (hz8 : z.nI = nTg / nF) (hzg : z.nTg = nTg)
    (hjF : 0 < jFR ∧ (jFR < c ∨ c + 170 ≤ jFR)) (hjO : 0 < jPOOL ∧ (jPOOL < c ∨ c + 170 ≤ jPOOL))
    (hK2 : c + 170 ≤ K2) (hFK : jFR < K2) (hOK : jPOOL < K2)
    (hFRv : loc0 jFR = FR) (hPOv : loc0 jPOOL = POOL) (hR : loc0 (c + 125) = numR) (hlE : loc0 (c + 19) = EDG)
    (hzI0 : ∀ x, c + 85 ≤ x → x < c + 170 → (∀ k ∈ [125, 126, 127, 128, 129, 130, 131, 132, 162], x ≠ c + k) → loc0 x = 0)
    (hzS : ∀ i < 30, i ∉ sr2lnkrtTuAsTDQKnown → loc0 (c + 55 + i) = 0) :
    Sr2lnkrtTuAsTD8Hdr c jFR jPOOL (Function.update loc2 (c + 92) (loc2 (c + 54) + (5 * loc2 (c + 26) + 2)))
      (sr2lnkrtTuAsTP13hB B0 z P t Kc FR nF nB PV PA numJ nP EDG POOL numR
        (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z))) := by
  obtain ⟨hA, h20, h21, h22, hL, hK, hF⟩ := hS1
  have hFq : ∀ i, i ≠ 0 → Sr2lnkrtTuAsTP13Fr c i → i < K2 → loc2 i = loc0 i := fun i h1 h2 h3 => hF i h1 h2 (Or.inl h3)
  have hE : loc2 (c + 54) + (5 * loc2 (c + 26) + 2) = ((sr2lnkrtTuChAE B0 z : ℕ) : ℤ) := by
    have e1 := hL 29 (by norm_num)
    have e2 := hL 1 (by norm_num)
    simp only [sr2lnkrtTuAsTDPLayVals, List.getD_cons_succ, List.getD_cons_zero] at e1 e2
    rw [show c + 54 = c + 25 + 29 from rfl, e1, show c + 26 = c + 25 + 1 from rfl, e2]
    rw [sr2lnkrtTuChAE_eq]; push_cast; ring
  have hs : ∀ i < 64, Function.update loc2 (c + 92) (loc2 (c + 54) + (5 * loc2 (c + 26) + 2)) (c + 55 + i) =
      ((sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z) i : ℕ) : ℤ) := by
    intro i hi
    by_cases h37 : i = 37
    · subst h37
      rw [show c + 55 + 37 = c + 92 from rfl, Function.update_self, hE]
      simp [sr2lnkrtTuAsTP13ExB]
    · rw [Function.update_of_ne (by omega)]
      simp only [sr2lnkrtTuAsTP13ExB, if_neg h37]
      by_cases hk : i ∈ sr2lnkrtTuAsTDQKnown
      · rw [hK i hk]
        simp only [sr2lnkrtTuAsTDQKnown, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [sr2lnkrtTuAsTDQSlot, sr2lnkrtTuAsTP13Ex0]
      · have e0 : sr2lnkrtTuAsTP13Ex0 N nE EDG CLS (nTg / nF) nP pO i = 0 := by
          simp only [sr2lnkrtTuAsTDQKnown, List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
          unfold sr2lnkrtTuAsTP13Ex0
          split_ifs <;> first | rfl | omega
        rw [e0]
        have hk' := hk
        simp only [sr2lnkrtTuAsTDQKnown, List.mem_cons, List.not_mem_nil, or_false, not_or] at hk'
        by_cases h30 : i < 30
        · rw [hFq (c + 55 + i) (by omega) (by unfold Sr2lnkrtTuAsTP13Fr; omega) (by omega)]
          simpa using hzS i h30 hk
        · rw [hFq (c + 55 + i) (by omega) (by unfold Sr2lnkrtTuAsTP13Fr; omega) (by omega)]
          rw [hzI0 _ (by omega) (by omega) (fun k hk' => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'; omega)]
          simp
  have := sr2lnkrtTuAsTD9_hdr c jFR jPOOL (Function.update loc2 (c + 92) (loc2 (c + 54) + (5 * loc2 (c + 26) + 2))) B0 z P numJ nP
    Scr t Kc nTg nF nB PA PV FR POOL numR EDG (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z)) hz3 hz8 hzg
    (fun i hi => by rw [Function.update_of_ne (by omega)]; exact hA i hi)
    (fun i hi => by rw [Function.update_of_ne (by omega)]; exact hL i hi) hs
    (by rw [Function.update_of_ne (by omega), hFq jFR (by omega) (by unfold Sr2lnkrtTuAsTP13Fr; omega) hFK]; exact hFRv)
    (by rw [Function.update_of_ne (by omega), hFq jPOOL (by omega) (by unfold Sr2lnkrtTuAsTP13Fr; omega) hOK]; exact hPOv)
    (by rw [Function.update_of_ne (by omega), hFq (c + 125) (by omega) (by unfold Sr2lnkrtTuAsTP13Fr; omega) (by omega)]; exact hR)
    (by rw [Function.update_of_ne (by omega), hFq (c + 19) (by omega) (by unfold Sr2lnkrtTuAsTP13Fr; omega) (by omega)]; exact hlE)
  exact this


set_option maxHeartbeats 16000000 in
/-- B set block, chain B call, then the tail set block. -/
theorem sr2lnkrtTuAsTP13_s2a {lim : Limits} {P' : Program} {d : ℕ} {μ2 loc0 loc2 : ℕ → ℤ}
    (c P numJ nP Scr t Kc nTg nF nB PA PV nE CLS nT EDG N pO B0 K2 K3 jFR jPOOL jPB PB FR POOL numR : ℕ) (z : Sr2lnkrtTuSz)
    (hc : 0 < c)
    (hS1 : Sr2lnkrtTuAsTP13S1 c K2 P numJ nP Scr t Kc nTg nF nB PA PV nE CLS nT EDG N pO B0 z loc0 loc2)
    (hz3 : z.nW = 3 * nB) (hz8 : z.nI = nTg / nF) (hzg : z.nTg = nTg)
    (hjF : 0 < jFR ∧ (jFR < c ∨ c + 170 ≤ jFR)) (hjO : 0 < jPOOL ∧ (jPOOL < c ∨ c + 170 ≤ jPOOL))
    (hjB : 0 < jPB ∧ (jPB < c ∨ c + 170 ≤ jPB))
    (hK2 : c + 170 ≤ K2) (hFK : jFR < K2) (hOK : jPOOL < K2) (hBK : jPB < K2)
    (hK3 : c + 170 ≤ K3) (hFK3 : jFR < K3) (hOK3 : jPOOL < K3) (hBK3 : jPB < K3)
    (hFRv : loc0 jFR = FR) (hPOv : loc0 jPOOL = POOL) (hPBv : loc0 jPB = PB) (hR : loc0 (c + 125) = numR)
    (hlE : loc0 (c + 19) = EDG)
    (hzI0 : ∀ x, c + 85 ≤ x → x < c + 170 → (∀ k ∈ [125, 126, 127, 128, 129, 130, 131, 132, 162], x ≠ c + k) → loc0 x = 0)
    (hzS : ∀ i < 30, i ∉ sr2lnkrtTuAsTDQKnown → loc0 (c + 55 + i) = 0)
    (hbL : ∀ i < 30, 0 ≤ (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 ∧ (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 + 16 ≤ lim.word)
    (hw16 : (16 : ℤ) ≤ lim.word) (hbCh : ((sr2lnkrtTuChAE B0 z : ℕ) : ℤ) ≤ lim.word)
    (hbIW : ((z.nI * z.totW : ℕ) : ℤ) ≤ lim.word) (hbJ : (z.totJ : ℤ) ≤ lim.word)
    (q : Sr2lnkrtTuAsTDQTIn) (pB : ℕ) (Tb : ℕ) (Mb Mt : (ℕ → ℤ) → Prop) (hM : Mb μ2)
    (hB : ∀ μ2, Mb μ2 → ∀ args : List ℤ,
      Sr2lnkrtTuAsTP12BOk PB B0 z
        (sr2lnkrtTuAsTP13hB B0 z P t Kc FR nF nB PV PA numJ nP EDG POOL numR
          (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z))) numJ nP PA POOL args →
      Meets lim P' pB (d + 1) args μ2 Tb (fun r μ3 => r = 0 ∧ Mt μ3))
    (hd : d < lim.depth)
    (hw : (q.sigA : ℤ) ≤ lim.word) (hw1 : ((q.EO + q.numR : ℕ) : ℤ) ≤ lim.word)
    (hw2 : ((q.LO + q.numRJ : ℕ) : ℤ) ≤ lim.word) (hwD : (q.DD : ℤ) ≤ lim.word)
    (hnG : (q.nGc : ℤ) ≤ lim.word) (hW3 : ((3 * q.Wc : ℕ) : ℤ) ≤ lim.word)
    (hnI : (q.numJ : ℤ) + 1 ≤ lim.word) (hs1 : q.EO + q.numR < lim.space) (hs2 : q.LO + q.numRJ < lim.space)
    (hMt : ∀ μ3, Mt μ3 → μ3 (q.EO + q.numR) = q.psEIc ∧ μ3 (q.LO + q.numRJ) = q.lvN)
    (hin : ∀ k ∈ [1, 5, 6, 9, 12, 26, 27, 37, 50, 51, 53, 54, 162, 125, 126, 127, 128, 129, 130, 131, 132],
      loc2 (c + k) = sr2lnkrtTuAsTDQTVals q k)
    {rest : Stmt} {T2 : ℕ} {Q : State → Prop}
    (ht : ∀ (loc3 μ3 : ℕ → ℤ), Mt μ3 →
      (∀ x ∈ (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown c, loc3 x = sr2lnkrtTuAsTDQTTgt c q x) →
      (∀ x, x ≠ 0 → x ∉ (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc).map Prod.fst → (x < K3 ∨ K3 + 80 ≤ x) → loc3 x = loc2 x) →
      Ends lim P' d rest ⟨loc3, μ3⟩ T2 Q) :
    Ends lim P' d (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTP13BSets c jPOOL K3) ;;
      (sr2lnkrtTuAsTDCall pB (sr2lnkrtTuAsTP12BJs c jFR jPOOL jPB K3 B0 z
        (sr2lnkrtTuAsTP13hB B0 z P t Kc FR nF nB PV PA numJ nP EDG POOL numR
          (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z))) numJ nP PA POOL) ;;
      (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc) ;; rest))) ⟨loc2, μ2⟩
      (1520 + (((sr2lnkrtTuAsTP12BJs c jFR jPOOL jPB K3 B0 z
        (sr2lnkrtTuAsTP13hB B0 z P t Kc FR nF nB PV PA numJ nP EDG POOL numR
          (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z))) numJ nP PA POOL).length + 2 + Tb) +
        (500 + T2))) Q := by
  have hdr := sr2lnkrtTuAsTP13_hdrB (jFR := jFR) (jPOOL := jPOOL) (FR := FR) (POOL := POOL) (numR := numR) hS1 hz3 hz8 hzg hjF hjO hK2 hFK hOK
    hFRv hPOv hR hlE hzI0 hzS
  obtain ⟨hA, h20, h21, h22, hL, hK, hF⟩ := hS1
  have hFq : ∀ i, i ≠ 0 → Sr2lnkrtTuAsTP13Fr c i → i < K2 → loc2 i = loc0 i := fun i h1 h2 h3 => hF i h1 h2 (Or.inl h3)
  have gL : ∀ i (hi : i < 30), loc2 (c + 25 + i) = (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 := hL
  have hE : loc2 (c + 54) + (5 * loc2 (c + 26) + 2) = ((sr2lnkrtTuChAE B0 z : ℕ) : ℤ) := by
    have e1 := gL 29 (by norm_num)
    have e2 := gL 1 (by norm_num)
    simp only [sr2lnkrtTuAsTDPLayVals, List.getD_cons_succ, List.getD_cons_zero] at e1 e2
    rw [show c + 54 = c + 25 + 29 from rfl, e1, show c + 26 = c + 25 + 1 from rfl, e2]
    rw [sr2lnkrtTuChAE_eq]; push_cast; ring
  have hEnd0 : 0 ≤ loc2 (c + 54) := by
    have := hbL 29 (by norm_num); have e1 := gL 29 (by norm_num)
    rw [show c + 54 = c + 25 + 29 from rfl, e1]; exact this.1
  have hnT0 : 0 ≤ loc2 (c + 26) := by
    have := hbL 1 (by norm_num); have e1 := gL 1 (by norm_num)
    rw [show c + 26 = c + 25 + 1 from rfl, e1]; exact this.1
  have hbE : loc2 (c + 54) + (5 * loc2 (c + 26) + 2) ≤ lim.word := by rw [hE]; exact hbCh
  set Eu := loc2 (c + 54) + (5 * loc2 (c + 26) + 2) with hEu
  have e12 : loc2 (c + 12) = (z.nI : ℤ) := by
    have := hA 12 (by norm_num)
    simpa [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals, hz8] using this
  have hPB1 : Function.update loc2 (c + 92) Eu jPB = PB := by
    rw [Function.update_of_ne (by omega), hFq jPB (by omega) (by unfold Sr2lnkrtTuAsTP13Fr; omega) hBK]; exact hPBv
  have hpre := sr2lnkrtTuAsTP13_preB (c := c) (jPOOL := jPOOL) (loc := Function.update loc2 (c + 92) Eu) (B0 := B0) (z := z)
    (h := sr2lnkrtTuAsTP13hB B0 z P t Kc FR nF nB PV PA numJ nP EDG POOL numR
      (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z)))
    (numJ := numJ) (nP := nP) (nPv := PA) (POOL := POOL)
    (fun i hi => by rw [Function.update_of_ne (by omega)]; exact hL i hi) rfl rfl rfl
    (by rw [Function.update_of_ne (by omega), e12]; try rfl)
    (by rw [Function.update_of_ne (by omega)]
        have := hA 1 (by norm_num)
        simpa [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] using this)
    (by rw [Function.update_of_ne (by omega)]
        have := hA 2 (by norm_num)
        simpa [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] using this)
    (by rw [Function.update_of_ne (by omega)]
        have := hA 11 (by norm_num)
        simpa [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] using this)
    (by rw [Function.update_of_ne (by omega)]
        have := hA 16 (by norm_num)
        simpa [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] using this)
    (by rw [Function.update_of_ne (by omega), hFq jPOOL (by omega) (by unfold Sr2lnkrtTuAsTP13Fr; omega) hOK]; exact hPOv)
  have e29 : loc2 (c + 29) = (z.totW : ℤ) := by
    have := gL 4 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals] using this
  have e31 : loc2 (c + 31) = (z.totJ : ℤ) := by
    have := gL 6 (by norm_num); simpa [sr2lnkrtTuAsTDPLayVals] using this
  refine sr2lnkrtTuAsTD15_seq ?_
  refine Ends.mono (T := 1520) ?_ le_rfl fun _ h => h
  refine sr2lnkrtTuAsTP13B_meets (c := c) (K := K3) (jFR := jFR) (jPOOL := jPOOL) (jPB := jPB) (PB := PB) (B0 := B0) (z := z)
    (numJ := numJ) (nP := nP) (nPv := PA) (POOL := POOL) (by omega) (by omega) (by omega) (by omega) hK3 hFK3 hOK3 hBK3 hw16
    hEnd0 hnT0 hbE hdr hPB1 hpre
    (by rw [e12, e29]; exact ⟨by positivity, by exact_mod_cast hbIW⟩)
    (by rw [e31]; exact ⟨by positivity, hbJ⟩) _ ?_
  intro loc' hgy hh' hfr
  refine sr2lnkrtTuAsTP12_call (fun args hok => hB μ2 hM args hok) hd _ loc' (sr2lnkrtTuAsTP12_bok hgy) ?_
  intro r μ3 ⟨hr, hM3⟩
  have hup : ∀ i, i ≠ 0 → Function.update loc' 0 r i = loc' i := fun i hi => Function.update_of_ne hi _ _
  obtain ⟨hm1, hm2⟩ := hMt μ3 hM3
  have hn92 : c + 92 ∈ (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc).map Prod.fst := by
    simp [sr2lnkrtTuAsTDQTSets]
  refine sr2lnkrtTuAsTD15_seq ?_
  refine sr2lnkrtTuAsTD13_tail (d := d) c q hw hw1 hw2 hwD hnG hW3 hnI hs1 hs2 hm1 hm2 ?_ ?_
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rw [hup _ (by omega), hfr _ (Or.inl (by omega)), Function.update_of_ne (by omega)]
    exact hin k (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hk)
  · intro loc3 h1 h2
    refine ht loc3 μ3 hM3 h1 (fun x hx0 hx hxK => ?_)
    have hx92 : x ≠ c + 92 := fun hh => hx (hh ▸ hn92)
    rw [h2 x hx, hup x hx0, hfr x hxK, Function.update_of_ne hx92]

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
# TP13c: tail-input lemmas of the primed prologue (`ModSr2LayNestedKindRamTuAsTP13c`)

Prefix `sr2lnkrtTuAsTP13`. Agent TP13, 2026-12-24. Copies of TD15's `_slots/_tailin/_hsrc` adapted to `TP13S1` (extra premise `i < K2 ∨ K2+304 ≤ i`)
and to the K3 frame (`x < K3 ∨ K3 + 80 ≤ x`) between the states before/after the B block.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light









private theorem sr2lnkrtTuAsTP13_relNotMem {L0 : List ℕ} {c k : ℕ} (hk : L0.contains k = false) :
    c + k ∉ L0.map (fun x => c + x) := by
  intro h
  obtain ⟨x, hx, he⟩ := List.mem_map.1 h
  have hxk : x = k := Nat.add_left_cancel he
  subst hxk
  simp [hx] at hk

private theorem sr2lnkrtTuAsTP13_TSets_map (c nGc Wc : ℕ) :
    (sr2lnkrtTuAsTDQTSets c nGc Wc).map Prod.fst =
      ((sr2lnkrtTuAsTDQTSets 0 0 0).map Prod.fst).map (fun x => c + x) := by
  simp only [sr2lnkrtTuAsTDQTSets, List.map_cons, List.map_nil, Nat.zero_add]

private theorem sr2lnkrtTuAsTP13_USets_map (c nGc : ℕ) :
    (sr2lnkrtTuAsTDQUSets c nGc).map Prod.fst =
      ((sr2lnkrtTuAsTDQUSets 0 0).map Prod.fst).map (fun x => c + x) := by
  simp only [sr2lnkrtTuAsTDQUSets, List.map_cons, List.map_nil, Nat.zero_add]

private theorem sr2lnkrtTuAsTP13_TKeys : ∀ i, i < 64 → i ∉ sr2lnkrtTuAsTDQTSlots →
    ((sr2lnkrtTuAsTDQTSets 0 0 0).map Prod.fst).contains (55 + i) = false := by
  decide +kernel

private theorem sr2lnkrtTuAsTP13_UKeys : ∀ i, i < 64 → i ∉ sr2lnkrtTuAsTDQUSlots →
    ((sr2lnkrtTuAsTDQUSets 0 0).map Prod.fst).contains (55 + i) = false := by
  decide +kernel

private theorem sr2lnkrtTuAsTP13_K1 : ∀ i, i ∈ [0, 1, 2, 3, 4, 13, 29] →
    i ∉ sr2lnkrtTuAsTDQTSlots ∧ i ∉ sr2lnkrtTuAsTDQUSlots ∧ i ∈ sr2lnkrtTuAsTDQKnown := by
  decide +kernel

private theorem sr2lnkrtTuAsTP13_K2 : ∀ i, i ∈ sr2lnkrtTuAsTDQTSlots → i ∉ sr2lnkrtTuAsTDQUSlots := by
  decide +kernel

private theorem sr2lnkrtTuAsTP13_Kz0 : ∀ i, i < 64 →
    ((i ∈ [0, 1, 2, 3, 4, 13, 29] ∨ i ∈ sr2lnkrtTuAsTDQTSlots ∨ i ∈ sr2lnkrtTuAsTDQUSlots) ∨
      (i = 12 ∨ (30 ≤ i ∧ i ≤ 36) ∨ (38 ≤ i ∧ i ≤ 40) ∨ 54 ≤ i)) := by
  decide +kernel

private theorem sr2lnkrtTuAsTP13_Kz (i : ℕ) (hi : i < 64) (h1 : i ∉ [0, 1, 2, 3, 4, 13, 29])
    (h2 : i ∉ sr2lnkrtTuAsTDQTSlots) (h3 : i ∉ sr2lnkrtTuAsTDQUSlots) :
    (i = 12 ∨ (30 ≤ i ∧ i ≤ 36) ∨ (38 ≤ i ∧ i ≤ 40) ∨ 54 ≤ i) := by
  rcases sr2lnkrtTuAsTP13_Kz0 i hi with (h | h | h) | h
  · exact absurd h h1
  · exact absurd h h2
  · exact absurd h h3
  · exact h

private theorem sr2lnkrtTuAsTP13_notT (c nGc Wc i : ℕ) (hi : i < 64) (h : i ∉ sr2lnkrtTuAsTDQTSlots) :
    c + 55 + i ∉ (sr2lnkrtTuAsTDQTSets c nGc Wc).map Prod.fst := by
  rw [sr2lnkrtTuAsTP13_TSets_map, Nat.add_assoc]
  exact sr2lnkrtTuAsTP13_relNotMem (sr2lnkrtTuAsTP13_TKeys i hi h)

private theorem sr2lnkrtTuAsTP13_notU (c nGc i : ℕ) (hi : i < 64) (h : i ∉ sr2lnkrtTuAsTDQUSlots) :
    c + 55 + i ∉ (sr2lnkrtTuAsTDQUSets c nGc).map Prod.fst := by
  rw [sr2lnkrtTuAsTP13_USets_map, Nat.add_assoc]
  exact sr2lnkrtTuAsTP13_relNotMem (sr2lnkrtTuAsTP13_UKeys i hi h)

theorem sr2lnkrtTuAsTP13_slots (c : ℕ) (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn) (loc2 loc3 loc4 : ℕ → ℤ)
    (N nE EDG CLS nI nP pO K3 : ℕ) (hK3 : c + 170 ≤ K3)
    (hK : ∀ i ∈ sr2lnkrtTuAsTDQKnown, loc2 (c + 55 + i) = sr2lnkrtTuAsTDQSlot N nE EDG CLS nI nP pO i)
    (hz : ∀ i < 64, ((30 ≤ i ∧ i ≤ 36) ∨ (38 ≤ i ∧ i ≤ 40) ∨ 54 ≤ i) → loc2 (c + 55 + i) = 0)
    (hT : ∀ x ∈ (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown c, loc3 x = sr2lnkrtTuAsTDQTTgt c q x)
    (hTf : ∀ x, x ≠ 0 → x ∉ (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc).map Prod.fst → (x < K3 ∨ K3 + 80 ≤ x) → loc3 x = loc2 x)
    (hU : ∀ x ∈ (sr2lnkrtTuAsTDQUSets c u.nGc).map Prod.fst ++ sr2lnkrtTuAsTDQUKnown c, loc4 x = sr2lnkrtTuAsTDQUTgt c u x)
    (hUf : ∀ x, x ≠ 0 → x ∉ (sr2lnkrtTuAsTDQUSets c u.nGc).map Prod.fst → loc4 x = loc3 x)
    (hc : 0 < c) :
    ∀ i < 64, loc4 (c + 55 + i) = ((sr2lnkrtTuAsTDQEx N nE EDG CLS nI nP pO q u i : ℕ) : ℤ) := by
  intro i hi
  have hc55 : c + 55 + i = c + (55 + i) := by omega
  have hne : c + 55 + i ≠ 0 := by omega
  have hK3' : c + 55 + i < K3 ∨ K3 + 80 ≤ c + 55 + i := by omega
  by_cases h1 : i ∈ [0, 1, 2, 3, 4, 13, 29]
  · have hk := sr2lnkrtTuAsTP13_K1 i h1
    rw [hUf _ hne (sr2lnkrtTuAsTP13_notU c u.nGc i hi hk.2.1),
      hTf _ hne (sr2lnkrtTuAsTP13_notT c q.nGc q.Wc i hi hk.1) hK3',
      hK i hk.2.2]
    exact (sr2lnkrtTuAsTDQEx_cast1 N nE EDG CLS nI nP pO q u i h1).symm
  · by_cases h2 : i ∈ sr2lnkrtTuAsTDQTSlots
    · rw [hUf _ hne (sr2lnkrtTuAsTP13_notU c u.nGc i hi (sr2lnkrtTuAsTP13_K2 i h2)), hc55,
        hT _ (sr2lnkrtTuAsTD15_slotT_mem c q.nGc q.Wc i h2), sr2lnkrtTuAsTDQT_key,
        sr2lnkrtTuAsTD15_TVals_slot q i h2]
      exact (sr2lnkrtTuAsTDQEx_cast2 N nE EDG CLS nI nP pO q u i h2 (Or.inr trivial)).symm
    · by_cases h3 : i ∈ sr2lnkrtTuAsTDQUSlots
      · rw [hc55, hU _ (sr2lnkrtTuAsTD15_slotU_mem c u.nGc i h3), sr2lnkrtTuAsTDQU_key,
          sr2lnkrtTuAsTD15_UVals_slot u i h3]
        exact (sr2lnkrtTuAsTDQEx_cast3 N nE EDG CLS nI nP pO q u i h3).symm
      · have hz' := sr2lnkrtTuAsTP13_Kz i hi h1 h2 h3
        rw [hUf _ hne (sr2lnkrtTuAsTP13_notU c u.nGc i hi h3),
          hTf _ hne (sr2lnkrtTuAsTP13_notT c q.nGc q.Wc i hi h2) hK3',
          sr2lnkrtTuAsTDQEx_zero N nE EDG CLS nI nP pO q u i hz']
        rcases hz' with h12 | hz'
        · subst h12
          rw [hK 12 (by simp [sr2lnkrtTuAsTDQKnown])]
          simp [sr2lnkrtTuAsTDQSlot]
        · rw [hz i hi hz']; simp


set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuAsTP13_tailin (c K2 P numJ nP Scr t Kc nTg nF nB PA PV nE CLS nT EDG N pO B0 : ℕ) (z : Sr2lnkrtTuSz)
    (loc0 loc2 : ℕ → ℤ) (q : Sr2lnkrtTuAsTDQTIn)
    (hS : Sr2lnkrtTuAsTP13S1 c K2 P numJ nP Scr t Kc nTg nF nB PA PV nE CLS nT EDG N pO B0 z loc0 loc2)
    (hin0 : ∀ k ∈ [125, 126, 127, 128, 129, 130, 131, 132, 162], loc0 (c + k) = sr2lnkrtTuAsTDQTVals q k)
    (hc : 0 < c) (hK2 : c + 170 ≤ K2)
    (hqJ : q.numJ = numJ) (hqK : q.Kc = Kc) (hqG : q.nTg = nTg) (hqP : q.PA = PA) (hqI : q.nI = nTg / nF)
    (hqT : q.nT = z.nT) (hqE : q.nE = z.nE) (hqOJ : q.OJ = sr2lnkrtTuLayOJ B0 z) (hqJO : q.JOF = sr2lnkrtTuLayJOF B0 z)
    (hqV : q.VOF = sr2lnkrtTuLayVOF B0 z) (hqR : q.RCL = sr2lnkrtTuLayRCL B0 z) (hqEnd : q.End = sr2lnkrtTuLayEnd B0 z) :
    ∀ k ∈ [1, 5, 6, 9, 12, 26, 27, 37, 50, 51, 53, 54, 162, 125, 126, 127, 128, 129, 130, 131, 132],
      loc2 (c + k) = sr2lnkrtTuAsTDQTVals q k := by
  obtain ⟨hA, h20, h21, h22, hL, hK, hF⟩ := hS
  intro k hk
  have gA : ∀ i (hi : i < 19), loc2 (c + i) = (sr2lnkrtTuAsTDPA19 P numJ nP Scr t Kc nTg nF nB PA PV).getD i 0 := hA
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [gA 1 (by norm_num)]; simp [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals, sr2lnkrtTuAsTDQTVals, hqJ]
  · rw [gA 5 (by norm_num)]; simp [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals, sr2lnkrtTuAsTDQTVals, hqK]
  · rw [gA 6 (by norm_num)]; simp [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals, sr2lnkrtTuAsTDQTVals, hqG]
  · rw [gA 9 (by norm_num)]; simp [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals, sr2lnkrtTuAsTDQTVals, hqP]
  · rw [gA 12 (by norm_num)]; simp [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals, sr2lnkrtTuAsTDQTVals, hqI]
  · have := hL 1 (by norm_num)
    have e : c + 26 = c + 25 + 1 := rfl
    rw [e, this]; simp [sr2lnkrtTuAsTDPLayVals, sr2lnkrtTuAsTDQTVals, hqT]
  · have := hL 2 (by norm_num)
    have e : c + 27 = c + 25 + 2 := rfl
    rw [e, this]; simp [sr2lnkrtTuAsTDPLayVals, sr2lnkrtTuAsTDQTVals, hqE]
  · have := hL 12 (by norm_num)
    have e : c + 37 = c + 25 + 12 := rfl
    rw [e, this]; simp [sr2lnkrtTuAsTDPLayVals, sr2lnkrtTuAsTDQTVals, hqOJ]
  · have := hL 25 (by norm_num)
    have e : c + 50 = c + 25 + 25 := rfl
    rw [e, this]; simp [sr2lnkrtTuAsTDPLayVals, sr2lnkrtTuAsTDQTVals, hqR]
  · have := hL 26 (by norm_num)
    have e : c + 51 = c + 25 + 26 := rfl
    rw [e, this]; simp [sr2lnkrtTuAsTDPLayVals, sr2lnkrtTuAsTDQTVals, hqV]
  · have := hL 28 (by norm_num)
    have e : c + 53 = c + 25 + 28 := rfl
    rw [e, this]; simp [sr2lnkrtTuAsTDPLayVals, sr2lnkrtTuAsTDQTVals, hqJO]
  · have := hL 29 (by norm_num)
    have e : c + 54 = c + 25 + 29 := rfl
    rw [e, this]; simp [sr2lnkrtTuAsTDPLayVals, sr2lnkrtTuAsTDQTVals, hqEnd]
  · rw [hF _ (by omega) (by unfold Sr2lnkrtTuAsTP13Fr; omega) (Or.inl (by omega))]; exact hin0 162 (by simp)
  · rw [hF _ (by omega) (by unfold Sr2lnkrtTuAsTP13Fr; omega) (Or.inl (by omega))]; exact hin0 125 (by simp)
  · rw [hF _ (by omega) (by unfold Sr2lnkrtTuAsTP13Fr; omega) (Or.inl (by omega))]; exact hin0 126 (by simp)
  · rw [hF _ (by omega) (by unfold Sr2lnkrtTuAsTP13Fr; omega) (Or.inl (by omega))]; exact hin0 127 (by simp)
  · rw [hF _ (by omega) (by unfold Sr2lnkrtTuAsTP13Fr; omega) (Or.inl (by omega))]; exact hin0 128 (by simp)
  · rw [hF _ (by omega) (by unfold Sr2lnkrtTuAsTP13Fr; omega) (Or.inl (by omega))]; exact hin0 129 (by simp)
  · rw [hF _ (by omega) (by unfold Sr2lnkrtTuAsTP13Fr; omega) (Or.inl (by omega))]; exact hin0 130 (by simp)
  · rw [hF _ (by omega) (by unfold Sr2lnkrtTuAsTP13Fr; omega) (Or.inl (by omega))]; exact hin0 131 (by simp)
  · rw [hF _ (by omega) (by unfold Sr2lnkrtTuAsTP13Fr; omega) (Or.inl (by omega))]; exact hin0 132 (by simp)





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
# Nested kind RAM, wTups package: decomposition of `meets` (`ModSr2LayNestedKindRamTuAsTP4a`)

Prefix `sr2lnkrtTuAsTP4`. Agent TP4, 2026-12-24.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

/-- The body after the loader (TD15's statement; `tailS` free). -/
def sr2lnkrtTuAsTP4Rest (c M pdiv ppv pO pFr pB pIB K : ℕ) (jsFr jsB jsIB : List ℕ)
    (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn) (tailS : Stmt) : Stmt :=
  sr2lnkrtTuAsTDQPro c M pdiv ppv pO ;; (sr2lnkrtTuAsTDCall pFr jsFr ;;
      (sr2lnkrtTuAsTDQP2 (c + 25) ;; (sr2lnkrtTuAsTDCall pB jsB ;; (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc) ;;
      (sr2lnkrtTuAsTDCall pIB jsIB ;; (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTDQUSets c u.nGc) ;;
      (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTD12Sets c K) ;; tailS)))))))

/-- The tail statement (GY driver with local arguments). -/
def sr2lnkrtTuAsTP4TailS {numR numJ nPv : ℕ} (c jFR jPOOL jPB K pS pG : ℕ) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (B0 : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) (fin : Stmt) : Stmt :=
  sr2lnkrtTuAsGYTMStmt pS pG h z B0 pl (sr2lnkrtTuAsTD11J c jFR jPOOL jPB K (sr2lnkrtTuAsTD11KdL1 h pl) 0)
    (sr2lnkrtTuAsTD12JS K) (sr2lnkrtTuAsTD11J c jFR jPOOL jPB K sr2lnkrtTuAsTD11KdL2 26)
    (sr2lnkrtTuAsTD12JG c jFR jPOOL jPB K) fin

/-- The prologue time of TD15. -/
def sr2lnkrtTuAsTP4Tpro (nTg nF numJ nP Tpv : ℕ) : ℕ :=
  (60 + (75 + sr2lnkrexmLdT nTg nF) + (75 + sr2lnkrexmLdT numJ nP) + 30 + (45 + Tpv)) + 371

/-! ### The prologue bundle (all hypotheses of `sr2lnkrtTuAsTD15_meets`) -/

structure Sr2lnkrtTuAsTP4Pro
    (lim : Limits)
    (P' : Program)
    (d : ℕ)
    (μ loc : ℕ → ℤ)
    (c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv : ℕ)
    (ePV : Sr2lnkrexE)
    (EDG nE CLS nT TUP N B0 : ℕ)
    (z : Sr2lnkrtTuSz)
    (pFr pB pIB : ℕ)
    (jsFr jsB jsIB : List ℕ)
    (Tfr Tb Tib : ℕ)
    (Mfr Mb Mt Mu : (ℕ → ℤ) → Prop)
    (q : Sr2lnkrtTuAsTDQTIn)
    (FiIB : ℕ)
    (u : Sr2lnkrtTuAsTDQUIn)
    (PB D E : ℕ)
    (done0 : List Sr2lnkrtTuChATab)
    (numR' numJ' nPv' : ℕ)
    (jFR jPOOL jPB K FR POOL : ℕ)
    (h : Sr2lnkrtTuHv)
    (pl : Sr2lnkrtTuTLPl numR' numJ' nPv')
    : Prop where
  /-- CODE(placement: Sr2lnkraAt + H layout/AsH2 _loc_*; pdiv/ppv/iDiv/iPow/iLog are library+prologue helper indices) -/
  hpd : P'[pdiv]? = some (sr2lnkrtTuAsTDPDivBody iDiv iPow iLog)
  /-- CODE(placement: Sr2lnkraAt + H layout/AsH2 _loc_*; pdiv/ppv/iDiv/iPow/iLog are library+prologue helper indices) -/
  hpp : P'[ppv]? = some (sr2lnkrexBody 3 2 iDiv iPow iLog ePV)
  /-- CODE(placement: Sr2lnkraAt + H layout/AsH2 _loc_*; pdiv/ppv/iDiv/iPow/iLog are library+prologue helper indices) -/
  hdiv : P'[iDiv]? = some srDivNatBody
  /-- CODE(placement: Sr2lnkraAt + H layout/AsH2 _loc_*; pdiv/ppv/iDiv/iPow/iLog are library+prologue helper indices) -/
  hpow : P'[iPow]? = some paPow2Body
  /-- CODE(placement: Sr2lnkraAt + H layout/AsH2 _loc_*; pdiv/ppv/iDiv/iPow/iLog are library+prologue helper indices) -/
  hlog : P'[iLog]? = some srLog2Body
  /-- MEM/SPACE(contract: Sr2lcPre.hdr/Seg memory cells, lim.space/depth from Need.Ok, SZ9 counts) -/
  h2 : μ (P + (M + 2)) = t
  /-- MEM/SPACE(contract: Sr2lcPre.hdr/Seg memory cells, lim.space/depth from Need.Ok, SZ9 counts) -/
  h3 : μ (P + (M + 3)) = Kc
  /-- MEM/SPACE(contract: Sr2lcPre.hdr/Seg memory cells, lim.space/depth from Need.Ok, SZ9 counts) -/
  h9 : μ (P + (M + 9)) = nTg
  /-- MEM/SPACE(contract: Sr2lcPre.hdr/Seg memory cells, lim.space/depth from Need.Ok, SZ9 counts) -/
  h11 : μ (P + (M + 11)) = nF
  /-- MEM/SPACE(contract: Sr2lcPre.hdr/Seg memory cells, lim.space/depth from Need.Ok, SZ9 counts) -/
  h14 : μ (P + (M + 14)) = nB
  /-- MEM/SPACE(contract: Sr2lcPre.hdr/Seg memory cells, lim.space/depth from Need.Ok, SZ9 counts) -/
  hpa : μ (P + 3) = PA
  /-- MEM/SPACE(contract: Sr2lcPre.hdr/Seg memory cells, lim.space/depth from Need.Ok, SZ9 counts) -/
  hs : P + (M + 14) < lim.space
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hw0 : ((P + (M + 14) : ℕ) : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hwt : (t : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hwK : (Kc : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hwT : (nTg : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hwF : (nF : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hwB : ((3 * nB : ℕ) : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hwA : (PA : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hnF : 1 ≤ nF
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hnP : 1 ≤ nP
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hPA : 1 ≤ PA
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hnJ : (numJ : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hnPw : (nP : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hpO : (pO : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hScr : (Scr : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hW1 : ((16 * (nTg + nF + 2) : ℕ) : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hW2 : ((16 * (numJ + nP + 2) : ℕ) : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hw1 : (((numJ / nP + 1) * PA : ℕ) : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hw2 : ((nF * (nTg / nF) : ℕ) : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hw3 : ((numJ / nP + 1 : ℕ) : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hw4 : (2 : ℤ) ≤ lim.word
  /-- MEM/SPACE(contract: Sr2lcPre.hdr/Seg memory cells, lim.space/depth from Need.Ok, SZ9 counts) -/
  hsp : Scr + (3 + sr2lnkrtTuAsTDPDivD) ≤ lim.space
  /-- MEM/SPACE(contract: Sr2lcPre.hdr/Seg memory cells, lim.space/depth from Need.Ok, SZ9 counts) -/
  hsw : (lim.space : ℤ) ≤ lim.word
  /-- MEM/SPACE(contract: Sr2lcPre.hdr/Seg memory cells, lim.space/depth from Need.Ok, SZ9 counts) -/
  hd : d + 1 < lim.depth
  hG : ∀ μ'' : ℕ → ℤ, (∀ a < Scr, μ'' a = μ a) → Sr2lnkrexG lim.word lim.space Scr Dpv (sr2lnkrtEdIn Scr [(P : ℤ), t, Scr] μ'') ePV [P, t, Scr] PV Tpv
  hD : 3 + sr2lnkrexDep ePV ≤ Dpv
  /-- MEM/SPACE(contract: Sr2lcPre.hdr/Seg memory cells, lim.space/depth from Need.Ok, SZ9 counts) -/
  hspP : Scr + Dpv ≤ lim.space
  /-- LOADER(locals: a loader prefix of `body` writing P numJ nP Scr / EDG / TUP / N into c.., jFR jPOOL jPB; writer-frame; `c0 <= c`) -/
  hin : ∀ i < 4, loc (c + i) = (sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA).getD i 0
  /-- TIES(layout `z`/`q`/`u`/`h` = values of SZ9/PL1/NU1 placement; hTie needs `itm.PH := pl.ph.A`) -/
  hz1 : z.nT = nT
  /-- TIES(layout `z`/`q`/`u`/`h` = values of SZ9/PL1/NU1 placement; hTie needs `itm.PH := pl.ph.A`) -/
  hz2 : z.nE = nE
  /-- TIES(layout `z`/`q`/`u`/`h` = values of SZ9/PL1/NU1 placement; hTie needs `itm.PH := pl.ph.A`) -/
  hz3 : z.nW = 3 * nB
  /-- TIES(layout `z`/`q`/`u`/`h` = values of SZ9/PL1/NU1 placement; hTie needs `itm.PH := pl.ph.A`) -/
  hz7 : z.nInv = (numJ / nP + 1) * PA
  /-- TIES(layout `z`/`q`/`u`/`h` = values of SZ9/PL1/NU1 placement; hTie needs `itm.PH := pl.ph.A`) -/
  hz8 : z.nI = nTg / nF
  /-- TIES(layout `z`/`q`/`u`/`h` = values of SZ9/PL1/NU1 placement; hTie needs `itm.PH := pl.ph.A`) -/
  hz9 : z.nMK = nF * (nTg / nF)
  /-- TIES(layout `z`/`q`/`u`/`h` = values of SZ9/PL1/NU1 placement; hTie needs `itm.PH := pl.ph.A`) -/
  hB0 : B0 = TUP + 1 + 16 * nT
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hwL : (sr2lnkrtTuLayEnd B0 z : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  h16 : (16 : ℤ) ≤ lim.word
  /-- LOADER(locals: a loader prefix of `body` writing P numJ nP Scr / EDG / TUP / N into c.., jFR jPOOL jPB; writer-frame; `c0 <= c`) -/
  hlE : loc (c + 19) = EDG
  /-- LOADER(locals: a loader prefix of `body` writing P numJ nP Scr / EDG / TUP / N into c.., jFR jPOOL jPB; writer-frame; `c0 <= c`) -/
  hlU : loc (c + 23) = TUP
  /-- LOADER(locals: a loader prefix of `body` writing P numJ nP Scr / EDG / TUP / N into c.., jFR jPOOL jPB; writer-frame; `c0 <= c`) -/
  hlN : loc (c + 24) = N
  /-- MEM/SPACE(contract: Sr2lcPre.hdr/Seg memory cells, lim.space/depth from Need.Ok, SZ9 counts) -/
  h1 : 1 ≤ EDG
  /-- MEM/SPACE(contract: Sr2lcPre.hdr/Seg memory cells, lim.space/depth from Need.Ok, SZ9 counts) -/
  hEs : EDG < lim.space
  /-- MEM/SPACE(contract: Sr2lcPre.hdr/Seg memory cells, lim.space/depth from Need.Ok, SZ9 counts) -/
  hCs : CLS < lim.space
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hw1' : (1 : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hwE : (EDG : ℤ) ≤ lim.word
  /-- MEM/SPACE(contract: Sr2lcPre.hdr/Seg memory cells, lim.space/depth from Need.Ok, SZ9 counts) -/
  hE : μ EDG = nE
  /-- MEM/SPACE(contract: Sr2lcPre.hdr/Seg memory cells, lim.space/depth from Need.Ok, SZ9 counts) -/
  hC : μ (EDG - 1) = CLS
  /-- MEM/SPACE(contract: Sr2lcPre.hdr/Seg memory cells, lim.space/depth from Need.Ok, SZ9 counts) -/
  hT : μ CLS = nT
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hwnE : (nE : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hwC : (CLS : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hwT' : (nT : ℤ) ≤ lim.word
  /-- MEM/SPACE(contract: Sr2lcPre.hdr/Seg memory cells, lim.space/depth from Need.Ok, SZ9 counts) -/
  hEDs : EDG < Scr
  /-- MEM/SPACE(contract: Sr2lcPre.hdr/Seg memory cells, lim.space/depth from Need.Ok, SZ9 counts) -/
  hCLSs : CLS < Scr
  /-- LOADER(locals: a loader prefix of `body` writing P numJ nP Scr / EDG / TUP / N into c.., jFR jPOOL jPB; writer-frame; `c0 <= c`) -/
  c0 : 0 < c
  /-- CHAIN-MEETS(front GX11 via TD14, chain B GX14d, IB TQ3c, weakened with Meets.mono to predicates Mfr Mb Mt Mu) -/
  hMfr : ∀ μ1 : ℕ → ℤ, (∀ a < Scr, μ1 a = μ a) → Mfr μ1
  /-- CHAIN-MEETS(front GX11 via TD14, chain B GX14d, IB TQ3c, weakened with Meets.mono to predicates Mfr Mb Mt Mu) -/
  hFr : ∀ μ1, Mfr μ1 → ∀ args : List ℤ, Meets lim P' pFr (d + 1) args μ1 Tfr (fun r μ2 => r = 0 ∧ Mb μ2)
  /-- CHAIN-MEETS(front GX11 via TD14, chain B GX14d, IB TQ3c, weakened with Meets.mono to predicates Mfr Mb Mt Mu) -/
  hMb : ∀ μ2, Mb μ2 → μ2 (sr2lnkrtTuLayOW B0 + z.nT) = z.totW ∧ μ2 (sr2lnkrtTuLayON B0 z + z.nT) = z.totN ∧ μ2 (sr2lnkrtTuLayOJ B0 z + z.nT) = z.totJ
  /-- MEM/SPACE(contract: Sr2lcPre.hdr/Seg memory cells, lim.space/depth from Need.Ok, SZ9 counts) -/
  hspO : sr2lnkrtTuLayOJ B0 z + z.nT < lim.space
  /-- CHAIN-MEETS(front GX11 via TD14, chain B GX14d, IB TQ3c, weakened with Meets.mono to predicates Mfr Mb Mt Mu) -/
  hB : ∀ μ2, Mb μ2 → ∀ args : List ℤ, Meets lim P' pB (d + 1) args μ2 Tb (fun r μ3 => r = 0 ∧ Mt μ3)
  /-- CHAIN-MEETS(front GX11 via TD14, chain B GX14d, IB TQ3c, weakened with Meets.mono to predicates Mfr Mb Mt Mu) -/
  hIB : ∀ μ3, Mt μ3 → ∀ args : List ℤ, Meets lim P' pIB (d + 1) args μ3 Tib (fun r μ4 => r = 0 ∧ Mu μ4)
  /-- TIES(layout `z`/`q`/`u`/`h` = values of SZ9/PL1/NU1 placement; hTie needs `itm.PH := pl.ph.A`) -/
  hqJ : q.numJ = numJ
  /-- TIES(layout `z`/`q`/`u`/`h` = values of SZ9/PL1/NU1 placement; hTie needs `itm.PH := pl.ph.A`) -/
  hqK : q.Kc = Kc
  /-- TIES(layout `z`/`q`/`u`/`h` = values of SZ9/PL1/NU1 placement; hTie needs `itm.PH := pl.ph.A`) -/
  hqG : q.nTg = nTg
  /-- TIES(layout `z`/`q`/`u`/`h` = values of SZ9/PL1/NU1 placement; hTie needs `itm.PH := pl.ph.A`) -/
  hqP : q.PA = PA
  /-- TIES(layout `z`/`q`/`u`/`h` = values of SZ9/PL1/NU1 placement; hTie needs `itm.PH := pl.ph.A`) -/
  hqI : q.nI = nTg / nF
  /-- TIES(layout `z`/`q`/`u`/`h` = values of SZ9/PL1/NU1 placement; hTie needs `itm.PH := pl.ph.A`) -/
  hqT : q.nT = z.nT
  /-- TIES(layout `z`/`q`/`u`/`h` = values of SZ9/PL1/NU1 placement; hTie needs `itm.PH := pl.ph.A`) -/
  hqE : q.nE = z.nE
  /-- TIES(layout `z`/`q`/`u`/`h` = values of SZ9/PL1/NU1 placement; hTie needs `itm.PH := pl.ph.A`) -/
  hqOJ : q.OJ = sr2lnkrtTuLayOJ B0 z
  /-- TIES(layout `z`/`q`/`u`/`h` = values of SZ9/PL1/NU1 placement; hTie needs `itm.PH := pl.ph.A`) -/
  hqJO : q.JOF = sr2lnkrtTuLayJOF B0 z
  /-- TIES(layout `z`/`q`/`u`/`h` = values of SZ9/PL1/NU1 placement; hTie needs `itm.PH := pl.ph.A`) -/
  hqV : q.VOF = sr2lnkrtTuLayVOF B0 z
  /-- TIES(layout `z`/`q`/`u`/`h` = values of SZ9/PL1/NU1 placement; hTie needs `itm.PH := pl.ph.A`) -/
  hqR : q.RCL = sr2lnkrtTuLayRCL B0 z
  /-- TIES(layout `z`/`q`/`u`/`h` = values of SZ9/PL1/NU1 placement; hTie needs `itm.PH := pl.ph.A`) -/
  hqEnd : q.End = sr2lnkrtTuLayEnd B0 z
  /-- LOADER(locals: a loader prefix of `body` writing P numJ nP Scr / EDG / TUP / N into c.., jFR jPOOL jPB; writer-frame; `c0 <= c`) -/
  hin0 : ∀ k ∈ [125, 126, 127, 128, 129, 130, 131, 132, 162], loc (c + k) = sr2lnkrtTuAsTDQTVals q k
  /-- LOADER(locals: a loader prefix of `body` writing P numJ nP Scr / EDG / TUP / N into c.., jFR jPOOL jPB; writer-frame; `c0 <= c`) -/
  hzI : ∀ x, c + 85 ≤ x → x < c + 170 → (∀ k ∈ [125, 126, 127, 128, 129, 130, 131, 132, 162], x ≠ c + k) → loc x = 0
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hwT0 : (q.sigA : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hwT1 : ((q.EO + q.numR : ℕ) : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hwT2 : ((q.LO + q.numRJ : ℕ) : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hwD : (q.DD : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hnGq0 : (q.nGc : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hW3 : ((3 * q.Wc : ℕ) : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hnI : (q.numJ : ℤ) + 1 ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hs1 : q.EO + q.numR < lim.space
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hs2 : q.LO + q.numRJ < lim.space
  /-- CHAIN-MEETS(front GX11 via TD14, chain B GX14d, IB TQ3c, weakened with Meets.mono to predicates Mfr Mb Mt Mu) -/
  hMt : ∀ μ3, Mt μ3 → μ3 (q.EO + q.numR) = q.psEIc ∧ μ3 (q.LO + q.numRJ) = q.lvN
  /-- TIES(layout `z`/`q`/`u`/`h` = values of SZ9/PL1/NU1 placement; hTie needs `itm.PH := pl.ph.A`) -/
  hu : u = ⟨q.nTg, q.nI, q.nT, q.nE, q.nGc, q.sigA, q.ibA, FiIB, q.lamB⟩
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hwu : ((u.rzA + (u.nI * u.nE + 1) : ℕ) : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hnGu : (u.nGc : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hsu : u.ibA + u.nT < lim.space
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hwau : ((u.ibA + u.nT : ℕ) : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  hibu : u.ibA + u.nT ≤ u.sigA
  /-- CHAIN-MEETS(front GX11 via TD14, chain B GX14d, IB TQ3c, weakened with Meets.mono to predicates Mfr Mb Mt Mu) -/
  hMu : ∀ μ4, Mu μ4 → μ4 (u.ibA + u.nT) = u.FiIB ∧ Sr2lnkrtTuExt PB D B0 E μ μ4 ∧ Sr2lnkrtTuChACHolds μ4 done0
  /-- TIES(layout `z`/`q`/`u`/`h` = values of SZ9/PL1/NU1 placement; hTie needs `itm.PH := pl.ph.A`) -/
  hhdef : h = { sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR with ex := sr2lnkrtTuAsTDQEx N nE EDG CLS (nTg / nF) nP pO q u }
  /-- TIES(layout `z`/`q`/`u`/`h` = values of SZ9/PL1/NU1 placement; hTie needs `itm.PH := pl.ph.A`) -/
  hzg : z.nTg = nTg
  /-- LOADER(locals: a loader prefix of `body` writing P numJ nP Scr / EDG / TUP / N into c.., jFR jPOOL jPB; writer-frame; `c0 <= c`) -/
  hFRv : loc jFR = FR
  /-- LOADER(locals: a loader prefix of `body` writing P numJ nP Scr / EDG / TUP / N into c.., jFR jPOOL jPB; writer-frame; `c0 <= c`) -/
  hPOv : loc jPOOL = POOL
  /-- LOADER(locals: a loader prefix of `body` writing P numJ nP Scr / EDG / TUP / N into c.., jFR jPOOL jPB; writer-frame; `c0 <= c`) -/
  hPBv : loc jPB = PB
  /-- LOADER(locals: a loader prefix of `body` writing P numJ nP Scr / EDG / TUP / N into c.., jFR jPOOL jPB; writer-frame; `c0 <= c`) -/
  hjF : 0 < jFR ∧ (jFR < c ∨ c + 170 ≤ jFR)
  /-- LOADER(locals: a loader prefix of `body` writing P numJ nP Scr / EDG / TUP / N into c.., jFR jPOOL jPB; writer-frame; `c0 <= c`) -/
  hjO : 0 < jPOOL ∧ (jPOOL < c ∨ c + 170 ≤ jPOOL)
  /-- LOADER(locals: a loader prefix of `body` writing P numJ nP Scr / EDG / TUP / N into c.., jFR jPOOL jPB; writer-frame; `c0 <= c`) -/
  hjB : 0 < jPB ∧ (jPB < c ∨ c + 170 ≤ jPB)
  /-- LOADER(locals: a loader prefix of `body` writing P numJ nP Scr / EDG / TUP / N into c.., jFR jPOOL jPB; writer-frame; `c0 <= c`) -/
  hK : c + 170 ≤ K
  /-- LOADER(locals: a loader prefix of `body` writing P numJ nP Scr / EDG / TUP / N into c.., jFR jPOOL jPB; writer-frame; `c0 <= c`) -/
  hFK : jFR < K
  /-- LOADER(locals: a loader prefix of `body` writing P numJ nP Scr / EDG / TUP / N into c.., jFR jPOOL jPB; writer-frame; `c0 <= c`) -/
  hOK : jPOOL < K
  /-- LOADER(locals: a loader prefix of `body` writing P numJ nP Scr / EDG / TUP / N into c.., jFR jPOOL jPB; writer-frame; `c0 <= c`) -/
  hBK : jPB < K
  /-- TIES(layout `z`/`q`/`u`/`h` = values of SZ9/PL1/NU1 placement; hTie needs `itm.PH := pl.ph.A`) -/
  hTie : Sr2lnkrtTuAsTD12Pre c (sr2lnkrtTuAsTD13Ideal c q u B0 (sr2lnkrtTuLayOW B0)) h B0 pl
  /-- WORD-VALUES(per value `v + 16 <= word`; `need.word` dominates) -/
  hbA : ∀ i < 19, 0 ≤ (sr2lnkrtTuAsTDPA19 P numJ nP Scr t Kc nTg nF nB PA PV).getD i 0 ∧ (sr2lnkrtTuAsTDPA19 P numJ nP Scr t Kc nTg nF nB PA PV).getD i 0 + 16 ≤ lim.word
  /-- WORD-VALUES(per value `v + 16 <= word`; `need.word` dominates) -/
  hbX : (EDG : ℤ) + 16 ≤ lim.word ∧ (nE : ℤ) + 16 ≤ lim.word ∧ (CLS : ℤ) + 16 ≤ lim.word ∧ (nT : ℤ) + 16 ≤ lim.word ∧ (TUP : ℤ) + 16 ≤ lim.word ∧ (N : ℤ) + 16 ≤ lim.word
  /-- WORD-VALUES(per value `v + 16 <= word`; `need.word` dominates) -/
  hbL : ∀ i < 30, 0 ≤ (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 ∧ (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 + 16 ≤ lim.word
  /-- WORD-VALUES(per value `v + 16 <= word`; `need.word` dominates) -/
  hbEx : ∀ i, ((sr2lnkrtTuAsTDQEx N nE EDG CLS (nTg / nF) nP pO q u i : ℕ) : ℤ) + 16 ≤ lim.word
  /-- WORD-VALUES(per value `v + 16 <= word`; `need.word` dominates) -/
  hbT : ∀ k, 0 ≤ sr2lnkrtTuAsTDQTVals q k ∧ sr2lnkrtTuAsTDQTVals q k + 16 ≤ lim.word
  /-- WORD-VALUES(per value `v + 16 <= word`; `need.word` dominates) -/
  hbU : ∀ k, 0 ≤ sr2lnkrtTuAsTDQUVals u k ∧ sr2lnkrtTuAsTDQUVals u k + 16 ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  p1 : ((q.nGc * q.nT : ℕ) : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  p2 : ((8 * q.nT : ℕ) : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  p3 : ((4 * u.FiIB : ℕ) : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  p4 : ((8 * q.nE : ℕ) : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  p5 : ((9 * q.nE : ℕ) : ℤ) ≤ lim.word
  /-- WORD/POS(`value <= lim.word`, `1 <= x`: per-value word conditions; supplier: `need` (PolyNeedN) + SZ9 sizes) -/
  p6 : ((q.nI * q.nE + 1 : ℕ) : ℤ) ≤ lim.word



/-! ### Tail, back end, counts, time -/

/-- **Tail bundle**: the numeric/program hypotheses of the whole tail (NU9: `sr2lnkrtTuAsNU9_num`). -/
structure Sr2lnkrtTuAsTP4Tail {numR numJ nPv : ℕ} (lim : Limits) (P' : Program) (d : ℕ) (h : Sr2lnkrtTuHv)
    (z : Sr2lnkrtTuSz) (PB D B0 E Zb : ℕ) (μ : ℕ → ℤ) (done0 : List Sr2lnkrtTuChATab) (Λ : Sr2lnkrexrL)
    (ks dg : ℕ → ℕ) (Dm : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) (pS pG : ℕ) : Prop where
  /-- supplier: NU9 (`Sr2lnkrtTuNum` instance; `μ0 := μ`) -/
  num : Sr2lnkrtTuNum lim P' h z d PB D B0 E Zb μ done0 Λ ks dg Dm pl pS pG

/-- **Back-end bundle**: the continuation `fin` after the tail ends with the contract post `Q`. -/
structure Sr2lnkrtTuAsTP4BackEnd {numR numJ nPv : ℕ} (lim : Limits) (P' : Program) (d : ℕ) (μ : ℕ → ℤ)
    (c jFR jPOOL jPB K PB D B0 E : ℕ) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) (done0 : List Sr2lnkrtTuChATab) (fin : Stmt) (Tfin : ℕ)
    (Q : State → Prop) : Prop where
  hfin : ∀ loc : ℕ → ℤ, Sr2lnkrtTuAsTD12Out c jFR jPOOL jPB K PB loc h z B0 pl →
    ∀ loc' : ℕ → ℤ, (∀ x, x ≠ 0 → loc' x = loc x) → ∀ μ', Sr2lnkrtTuExt PB D B0 E μ μ' →
      Sr2lnkrtTuChACHolds μ' (sr2lnkrtTuAsTMDone h z B0 pl done0) →
      (∀ x < pl.nLm * pl.nE + 1, μ' (pl.rz.A + x) =
        sr2lnkrtTuSvC (sr2lnkrtTuGsAd (sr2lnkrtTuAsTLRowOf pl) pl.nLm pl.nE)
          (fun i => ((sr2lnkrtTuAsTLRowOf pl i 2 : ℕ) : ℤ)) (fun _ => 0) pl.nE x) →
      Ends lim P' d fin ⟨loc', μ'⟩ Tfin Q

/-- **Back-end count bundle** (hypotheses of `sr2lnkrtTuAsTP_beT_le`; supplier SZ9 counts). -/
structure Sr2lnkrtTuAsTP4BeCount (nU mE nSE nE mL nSL nI nT Z Q : ℕ) (cR cJ : ℕ → ℕ) : Prop where
  hQ : Nat.log 2 Z + 1 ≤ Q
  h1 : nU ≤ Z
  h2 : mE ≤ Z
  h3 : nSE ≤ Z
  h4 : nE ≤ Z
  h5 : mL ≤ Z
  h6 : nSL ≤ Z
  h7 : nT ≤ Z
  h8 : nI * ∑ τ ∈ Finset.range nT, cJ τ ≤ Z
  h9 : nI * nT ≤ Z
  h10 : ∑ τ ∈ Finset.range nT, cR τ ≤ Z
  h11 : ∑ τ ∈ Finset.range nT, cR τ * cJ τ ≤ Z

theorem sr2lnkrtTuAsTP4_be_le {nU mE nSE nE mL nSL nI nT Z Q : ℕ} {cR cJ : ℕ → ℕ}
    (B : Sr2lnkrtTuAsTP4BeCount nU mE nSE nE mL nSL nI nT Z Q cR cJ) :
    sr2lnkrtTuBeT nU mE nSE nE mL nSL nI cR cJ nT ≤ 100000 * ((Z + 1) * Q) :=
  sr2lnkrtTuAsTP_beT_le B.hQ B.h1 B.h2 B.h3 B.h4 B.h5 B.h6 B.h7 B.h8 B.h9 B.h10 B.h11

/-- **Time bundle** (pieces of the total; suppliers TT1a/TT1b/TW2). -/
structure Sr2lnkrtTuAsTP4Time (Tproa Tfra Tba Tt Tfin Tbe X0 cP cF : ℕ) : Prop where
  hP : Tproa ≤ cP * X0
  hF : Tfra ≤ 22 * X0
  hB : Tba ≤ 6 * X0
  hM : Tt ≤ 40 * X0 + Tfin
  hFin : Tfin ≤ cF * X0 + Tbe
  hX : 1 ≤ X0

theorem sr2lnkrtTuAsTP4_total {Tproa Tfra Tba Tt Tfin Tbe X0 cP cF : ℕ}
    (TM : Sr2lnkrtTuAsTP4Time Tproa Tfra Tba Tt Tfin Tbe X0 cP cF) (hE : Tbe ≤ 100000 * X0) :
    Tproa + Tfra + Tba + 2580 + Tt ≤ (cP + cF + 102648) * X0 := by
  obtain ⟨hP, hF, hB, hM, hFin, hX⟩ := TM
  have e : (cP + cF + 102648) * X0 = cP * X0 + cF * X0 + 102648 * X0 := by ring
  rw [e]
  generalize cP * X0 = a at hP ⊢
  generalize cF * X0 = b at hFin ⊢
  omega

/-! ### The packaged run -/

/-- **One run of the wTups body**: all data and bundles (see the file docstring). -/
structure Sr2lnkrtTuAsTP4Sys (lim : Limits) (P' : Program) (d : ℕ) (μ : ℕ → ℤ) (args : List ℤ)
    (R : ℤ → (ℕ → ℤ) → Prop) (T0 i : ℕ) : Type where
  loc : ℕ → ℤ
  c : ℕ
  M : ℕ
  P : ℕ
  numJ : ℕ
  nP : ℕ
  pO : ℕ
  Scr : ℕ
  t : ℕ
  Kc : ℕ
  nTg : ℕ
  nF : ℕ
  nB : ℕ
  PA : ℕ
  PV : ℕ
  pdiv : ℕ
  ppv : ℕ
  iDiv : ℕ
  iPow : ℕ
  iLog : ℕ
  Dpv : ℕ
  Tpv : ℕ
  ePV : Sr2lnkrexE
  EDG : ℕ
  nE : ℕ
  CLS : ℕ
  nT : ℕ
  TUP : ℕ
  N : ℕ
  B0 : ℕ
  z : Sr2lnkrtTuSz
  pFr : ℕ
  pB : ℕ
  pIB : ℕ
  jsFr : List ℕ
  jsB : List ℕ
  jsIB : List ℕ
  Tfr : ℕ
  Tb : ℕ
  Tib : ℕ
  Mfr : (ℕ → ℤ) → Prop
  Mb : (ℕ → ℤ) → Prop
  Mt : (ℕ → ℤ) → Prop
  Mu : (ℕ → ℤ) → Prop
  q : Sr2lnkrtTuAsTDQTIn
  FiIB : ℕ
  u : Sr2lnkrtTuAsTDQUIn
  PB : ℕ
  D : ℕ
  E : ℕ
  done0 : List Sr2lnkrtTuChATab
  numR' : ℕ
  numJ' : ℕ
  nPv' : ℕ
  jFR : ℕ
  jPOOL : ℕ
  jPB : ℕ
  K : ℕ
  FR : ℕ
  POOL : ℕ
  h : Sr2lnkrtTuHv
  pl : Sr2lnkrtTuTLPl numR' numJ' nPv'
  Zb : ℕ
  Λ : Sr2lnkrexrL
  ks : ℕ → ℕ
  dg : ℕ → ℕ
  Dm : ℕ
  pS : ℕ
  pG : ℕ
  Ld : Stmt
  fin : Stmt
  Tld : ℕ
  Tfin : ℕ
  cP : ℕ
  cF : ℕ
  Zc : ℕ
  Y1 : ℕ
  Q0 : ℕ
  nU : ℕ
  mE : ℕ
  nSE : ℕ
  nE2 : ℕ
  mL : ℕ
  nSL : ℕ
  nI : ℕ
  nT2 : ℕ
  cR : ℕ → ℕ
  cJ : ℕ → ℕ
  /-- the loader: from the call frame to the locals `loc` -/
  hld : Ends lim P' d Ld ⟨Light.frame args, μ⟩ Tld (fun σ => σ = ⟨loc, μ⟩)
  hcode : P'[i]? = some (Ld ;; sr2lnkrtTuAsTP4Rest c M pdiv ppv pO pFr pB pIB K jsFr jsB jsIB q u
    (sr2lnkrtTuAsTP4TailS c jFR jPOOL jPB K pS pG h z B0 pl fin))
  PR : Sr2lnkrtTuAsTP4Pro lim P' d μ loc c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv ePV EDG nE CLS nT TUP N B0 z pFr pB pIB jsFr jsB jsIB Tfr Tb Tib Mfr Mb Mt Mu q FiIB u PB D E done0 numR' numJ' nPv' jFR jPOOL jPB K FR POOL h pl
  TL : Sr2lnkrtTuAsTP4Tail lim P' d h z PB D B0 E Zb μ done0 Λ ks dg Dm pl pS pG
  BE : Sr2lnkrtTuAsTP4BackEnd lim P' d μ c jFR jPOOL jPB K PB D B0 E h z pl done0 fin Tfin
    (fun σ => R (σ.loc 0) σ.mem)
  BC : Sr2lnkrtTuAsTP4BeCount nU mE nSE nE2 mL nSL nI nT2 (Zc * Y1) Q0 cR cJ
  hY1 : 1 ≤ Y1
  TM : Sr2lnkrtTuAsTP4Time (Tld + sr2lnkrtTuAsTP4Tpro nTg nF numJ nP Tpv) (jsFr.length + 2 + Tfr)
    ((jsB.length + 2 + Tb) + (jsIB.length + 2 + Tib)) (sr2lnkrtTuAsTMT PB h z B0 pl Tfin) Tfin
    (sr2lnkrtTuBeT nU mE nSE nE2 mL nSL nI cR cJ nT2) ((Zc + 1) * (Y1 * Q0)) cP cF
  habs : (cP + cF + 102648) * ((Zc + 1) * (Y1 * Q0)) ≤ T0




section Contracts
variable (S : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc)



end Contracts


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
# TP10a: instantiation plumbing of the split front (`ModSr2LayNestedKindRamTuAsTP10a`)

Prefix `sr2lnkrtTuAsTP10`. Agent TP10, 2026-12-24.

## INTENDED STATEMENTS (written first)
```
def TP10z0 z := {z with totW := 0, totN := 0, totJ := 0}
def TP10L1 B0 z h0 hb Q qf := (TLFL B0 (TP10z0 z) h0 hb Q qf).take 14     -- provisional stages 0..13 (h0 := GXHx (LayHv B0 z0 ..) ex)
def TP10L2 B0 z h  hb Q qf := (TLFL B0 z h hb Q qf).drop 14               -- real stages 14..18
TP10_hL  : (L1 qf).map tab ++ (L2 qf).map tab = (FinTabs B0 z ..).tail                 (z, not z0)
TP10_hp1 : (L1 qf).map p = (L1 0).map p ∧ ∀ x, TLT PB x (L1 qf) = TLT PB x (L1 0)      (hp2 likewise; Lp1 := L1 .. (fun _ => 0))
TP10_locs : Rg-based `GYLocs` of the frame `x0 :: (aRep ++ (As1 ++ As2) ++ rest)` for L1 (J1 = Rg (1+|aRep|) lens1) and
            for L2 (J2 = Rg (1+|aRep ++ As1|) lens2) (As_i = flatten of `sr2lake3sStArgs`), copies of TP8_locs/TP8_slice
ChAC_ok_drop : ChAC_ok (L1 ++ L2) done -> ChAC_ok L2 (L1.reverse.map tab ++ done)
TP10_hok2 : ChAC_ok E (TLFL B0 z h hb Q qf) [tab0] -> ChAC_ok E (L2 qf) ((L1 qf).reverse.map tab ++ [tab0])   -- hok2 (from GX9 okAt at z)
TP10b: FNum z -> FNum (TP10z0 z) (z0 version) ; Ctx E-weakening (E1 <= E) with `h` of z0.
TP10c: `sr2lnkrtTuAsTP10_chain14` = ChAInst_ok for the first 14 stages (no h15..h19).
TP10d: `sr2lnkrtTuAsTP10_okAt14` = GX9 okAt for the first 14 stages (generic z; instantiate at z0 with FNum/Ctx from TP10b) = hok1.
```
-/

namespace APSPResearch.Modular.SharedRows

open Light

def sr2lnkrtTuAsTP10z0 (z : Sr2lnkrtTuSz) : Sr2lnkrtTuSz := { z with totW := 0, totN := 0, totJ := 0 }

def sr2lnkrtTuAsTP10L1 (B0 : ℕ) (z : Sr2lnkrtTuSz) (h0 : Sr2lnkrtTuHv) (hb : ℕ) (Q : Sr2lnkrtTuAsTLFDat)
    (qf : ℕ → ℕ) : List Sr2lnkrtTuChAStg :=
  (sr2lnkrtTuAsTLFL B0 (sr2lnkrtTuAsTP10z0 z) h0 hb Q qf).take 14

def sr2lnkrtTuAsTP10L2 (B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (hb : ℕ) (Q : Sr2lnkrtTuAsTLFDat)
    (qf : ℕ → ℕ) : List Sr2lnkrtTuChAStg :=
  (sr2lnkrtTuAsTLFL B0 z h hb Q qf).drop 14

theorem sr2lnkrtTuAsTP10_L1_tabs (B0 : ℕ) (z : Sr2lnkrtTuSz) (h0 h : Sr2lnkrtTuHv) (hb : ℕ) (Q : Sr2lnkrtTuAsTLFDat)
    (qf : ℕ → ℕ) : (sr2lnkrtTuAsTP10L1 B0 z h0 hb Q qf).map sr2lnkrtTuChACTab =
      ((sr2lnkrtTuAsTLFL B0 z h hb Q qf).take 14).map sr2lnkrtTuChACTab := rfl

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuAsTP10_hL (B0 : ℕ) (z : Sr2lnkrtTuSz) {P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ}
    (ex : ℕ → ℕ) (hb : ℕ) (Q : Sr2lnkrtTuAsTLFDat) (qf : ℕ → ℕ) :
    (sr2lnkrtTuAsTP10L1 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf).map sr2lnkrtTuChACTab ++
      (sr2lnkrtTuAsTP10L2 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf).map sr2lnkrtTuChACTab =
    (sr2lnkrtTuChAFinTabs B0 z (Q.dweV qf) (Q.wV qf) (Q.nV qf) qf (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf)
      (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) (Q.k1 qf) Q.cr Q.cn Q.cj (Q.mkT qf) (Q.mkX qf)).tail := by
  have e1 : (sr2lnkrtTuAsTP10L1 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf).map sr2lnkrtTuChACTab =
      ((sr2lnkrtTuAsTLFL B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf).take 14).map sr2lnkrtTuChACTab := rfl
  rw [e1, sr2lnkrtTuAsTP10L2, ← List.map_append, List.take_append_drop]
  rfl

/-- The shape of a record (everything but the values). -/
def sr2lnkrtTuAsTP10shape (s : Sr2lnkrtTuChAStg) : ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ := (s.p, s.A, s.n, s.H, s.hv, s.T)

theorem sr2lnkrtTuAsTP10_TLT_congr (PB x : ℕ) : ∀ (L L' : List Sr2lnkrtTuChAStg),
    L.map sr2lnkrtTuAsTP10shape = L'.map sr2lnkrtTuAsTP10shape → sr2lnkrtTuAsTLT PB x L = sr2lnkrtTuAsTLT PB x L'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | s :: L, s' :: L', h => by
    simp only [List.map_cons, List.cons.injEq, sr2lnkrtTuAsTP10shape, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ := h
    have := sr2lnkrtTuAsTP10_TLT_congr PB x L L' (by simpa only [sr2lnkrtTuAsTP10shape] using h7)
    simp only [sr2lnkrtTuAsTLT, h2, h3, h4, h5, h6, this]

theorem sr2lnkrtTuAsTP10_p_of_shape {L L' : List Sr2lnkrtTuChAStg}
    (h : L.map sr2lnkrtTuAsTP10shape = L'.map sr2lnkrtTuAsTP10shape) :
    L.map Sr2lnkrtTuChAStg.p = L'.map Sr2lnkrtTuChAStg.p := by
  have := congrArg (List.map Prod.fst) h
  simpa [List.map_map, Function.comp_def, sr2lnkrtTuAsTP10shape] using this

theorem sr2lnkrtTuAsTP10_hp1 (B0 : ℕ) (z : Sr2lnkrtTuSz) (h0 : Sr2lnkrtTuHv) (hb : ℕ) (Q : Sr2lnkrtTuAsTLFDat)
    (PB : ℕ) (qf : ℕ → ℕ) :
    (sr2lnkrtTuAsTP10L1 B0 z h0 hb Q qf).map Sr2lnkrtTuChAStg.p =
      (sr2lnkrtTuAsTP10L1 B0 z h0 hb Q (fun _ => 0)).map Sr2lnkrtTuChAStg.p ∧
    ∀ x, sr2lnkrtTuAsTLT PB x (sr2lnkrtTuAsTP10L1 B0 z h0 hb Q qf) =
      sr2lnkrtTuAsTLT PB x (sr2lnkrtTuAsTP10L1 B0 z h0 hb Q (fun _ => 0)) := by
  have hs : (sr2lnkrtTuAsTP10L1 B0 z h0 hb Q qf).map sr2lnkrtTuAsTP10shape =
      (sr2lnkrtTuAsTP10L1 B0 z h0 hb Q (fun _ => 0)).map sr2lnkrtTuAsTP10shape := rfl
  exact ⟨sr2lnkrtTuAsTP10_p_of_shape hs, fun x => sr2lnkrtTuAsTP10_TLT_congr PB x _ _ hs⟩

theorem sr2lnkrtTuAsTP10_hp2 (B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (hb : ℕ) (Q : Sr2lnkrtTuAsTLFDat)
    (PB : ℕ) (qf : ℕ → ℕ) :
    (sr2lnkrtTuAsTP10L2 B0 z h hb Q qf).map Sr2lnkrtTuChAStg.p =
      (sr2lnkrtTuAsTP10L2 B0 z h hb Q (fun _ => 0)).map Sr2lnkrtTuChAStg.p ∧
    ∀ x, sr2lnkrtTuAsTLT PB x (sr2lnkrtTuAsTP10L2 B0 z h hb Q qf) =
      sr2lnkrtTuAsTLT PB x (sr2lnkrtTuAsTP10L2 B0 z h hb Q (fun _ => 0)) := by
  have hs : (sr2lnkrtTuAsTP10L2 B0 z h hb Q qf).map sr2lnkrtTuAsTP10shape =
      (sr2lnkrtTuAsTP10L2 B0 z h hb Q (fun _ => 0)).map sr2lnkrtTuAsTP10shape := rfl
  exact ⟨sr2lnkrtTuAsTP10_p_of_shape hs, fun x => sr2lnkrtTuAsTP10_TLT_congr PB x _ _ hs⟩

/-- Stage arguments of a record list. -/
def sr2lnkrtTuAsTP10As (PB : ℕ) (L : List Sr2lnkrtTuChAStg) : List ℤ :=
  (L.map fun s => sr2lake3sStArgs s.A s.n s.H PB s.hv).flatten

/-- Lengths of the stage argument lists. -/
def sr2lnkrtTuAsTP10lens (PB : ℕ) (L : List Sr2lnkrtTuChAStg) : List ℕ :=
  L.map fun s => (sr2lake3sStArgs s.A s.n s.H PB s.hv).length

/-- Consecutive local-index ranges starting at `b` with lengths `ns`. -/
def sr2lnkrtTuAsTP10Rg : ℕ → List ℕ → List (List ℕ)
  | _, [] => []
  | b, n :: ns => List.range' b n :: sr2lnkrtTuAsTP10Rg (b + n) ns

theorem sr2lnkrtTuAsTP10_slice (x0 : ℤ) (pre A rest : List ℤ) :
    (List.range' (1 + pre.length) A.length).map (frame (x0 :: (pre ++ (A ++ rest)))) = A := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_range'] at h1
  simp only [List.getElem_map, List.getElem_range', frame, List.getD_eq_getElem?_getD]
  rw [show 1 + pre.length + 1 * i = (pre.length + i) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left h2]
  rw [List.getElem?_eq_getElem h2]; rfl

theorem sr2lnkrtTuAsTP10_locs (PB : ℕ) (x0 : ℤ) : ∀ (L : List Sr2lnkrtTuChAStg) (pre rest : List ℤ),
    Sr2lnkrtTuAsGYLocs PB (frame (x0 :: (pre ++ (sr2lnkrtTuAsTP10As PB L ++ rest)))) L
      (sr2lnkrtTuAsTP10Rg (1 + pre.length) (sr2lnkrtTuAsTP10lens PB L))
  | [], _, _ => trivial
  | s :: L, pre, rest => by
    simp only [sr2lnkrtTuAsTP10As, sr2lnkrtTuAsTP10lens, List.map_cons, List.flatten_cons, sr2lnkrtTuAsTP10Rg]
    refine ⟨?_, ?_, ?_⟩
    · unfold Sr2lnkrtTuAsTDLocs
      have := sr2lnkrtTuAsTP10_slice x0 pre (sr2lake3sStArgs s.A s.n s.H PB s.hv)
        ((L.map fun s => sr2lake3sStArgs s.A s.n s.H PB s.hv).flatten ++ rest)
      simpa [List.append_assoc] using this
    · intro h
      have := List.mem_range'.1 h
      omega
    · have := sr2lnkrtTuAsTP10_locs PB x0 L (pre ++ sr2lake3sStArgs s.A s.n s.H PB s.hv) rest
      simpa only [sr2lnkrtTuAsTP10As, sr2lnkrtTuAsTP10lens, List.append_assoc, List.length_append, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using this

/-- `GYLocs` for the first block `L1` of a frame `x0 :: (aRep ++ (As L1 ++ As L2))`. -/
theorem sr2lnkrtTuAsTP10_locs1 (PB : ℕ) (x0 : ℤ) (aRep : List ℤ) (L1 L2 : List Sr2lnkrtTuChAStg) :
    Sr2lnkrtTuAsGYLocs PB (frame (x0 :: (aRep ++ (sr2lnkrtTuAsTP10As PB L1 ++ sr2lnkrtTuAsTP10As PB L2)))) L1
      (sr2lnkrtTuAsTP10Rg (1 + aRep.length) (sr2lnkrtTuAsTP10lens PB L1)) :=
  sr2lnkrtTuAsTP10_locs PB x0 L1 aRep _


theorem sr2lnkrtTuAsTP10_ChAC_ok_drop {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ}
    (L2 : List Sr2lnkrtTuChAStg) : ∀ (L1 : List Sr2lnkrtTuChAStg) (done : List Sr2lnkrtTuChATab),
    Sr2lnkrtTuChAC_ok lim P d PB D B0 E μ0 (L1 ++ L2) done →
    Sr2lnkrtTuChAC_ok lim P d PB D B0 E μ0 L2 (L1.reverse.map sr2lnkrtTuChACTab ++ done)
  | [], done, h => by simpa using h
  | s :: L1, done, h => by
    have := sr2lnkrtTuAsTP10_ChAC_ok_drop L2 L1 _ h.2.2.2.2.2
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using this

/-- **`hok2`** from the full-chain `okAt` at `z` (GX9). -/
theorem sr2lnkrtTuAsTP10_hok2 {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ}
    (z : Sr2lnkrtTuSz) (h0 h : Sr2lnkrtTuHv) (hb : ℕ) (Q : Sr2lnkrtTuAsTLFDat) (qf : ℕ → ℕ) (tab0 : Sr2lnkrtTuChATab)
    (hfull : Sr2lnkrtTuChAC_ok lim P d PB D B0 E μ0 (sr2lnkrtTuAsTLFL B0 z h hb Q qf) [tab0]) :
    Sr2lnkrtTuChAC_ok lim P d PB D B0 E μ0 (sr2lnkrtTuAsTP10L2 B0 z h hb Q qf)
      ((sr2lnkrtTuAsTP10L1 B0 z h0 hb Q qf).reverse.map sr2lnkrtTuChACTab ++ [tab0]) := by
  have e : (sr2lnkrtTuAsTP10L1 B0 z h0 hb Q qf).reverse.map sr2lnkrtTuChACTab =
      ((sr2lnkrtTuAsTLFL B0 z h hb Q qf).take 14).reverse.map sr2lnkrtTuChACTab := by
    rw [List.map_reverse, List.map_reverse, sr2lnkrtTuAsTP10_L1_tabs B0 z h0 h hb Q qf]
  rw [e]
  exact sr2lnkrtTuAsTP10_ChAC_ok_drop _ (sr2lnkrtTuAsTLFL B0 z h hb Q qf |>.take 14) [tab0]
    (by rw [sr2lnkrtTuAsTP10L2, List.take_append_drop]; exact hfull)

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
# TP10c: the 14-stage copy of `sr2lnkrtTuChAInst_ok` (`ModSr2LayNestedKindRamTuAsTP10c`)

Prefix `sr2lnkrtTuAsTP10`. Agent TP10. `sr2lnkrtTuAsTP10_chain14`: as `sr2lnkrtTuChAInst_ok` but only the stage hypotheses `h1 .. h14`
(`sId .. sOJ`); the records `sDwe .. sMkt` only occur in `hL` (tying the tables to `FinTabs`), no hypothesis on them. Conclusion: `ChAC_ok` of the first 14 stages.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option hygiene false in
/-- Close the `Good` side goal of a stage by cases on the explicit `done` list. -/
macro "chai14_good" : tactic => `(tactic| (
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (simp only [Sr2lnkrtTuChAIGood, sr2lnkrtTuChACTab, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10, hA11, hA12, hA13, hA14, hA15, hA16, hA17, hA18, hA19, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hn11, hn12, hn13, hn14, hn15, hn16, hn17, hn18, hn19, sr2lnkrtTuLayOW, sr2lnkrtTuLayH, sr2lnkrtTuLayON, sr2lnkrtTuLayOJ, sr2lnkrtTuLayREP, sr2lnkrtTuLayCx, sr2lnkrtTuLayCk, sr2lnkrtTuLayCb, sr2lnkrtTuLayCl, sr2lnkrtTuLayCd, sr2lnkrtTuLayCk1, sr2lnkrtTuLayDWE, sr2lnkrtTuLayWB, sr2lnkrtTuLayNB, sr2lnkrtTuLayMKT, sr2lnkrtTuLayMKX, sr2lnkrtTuLayRCL, sr2lnkrtTuLayVOF, sr2lnkrtTuLayINV, sr2lnkrtTuLayJOF, sr2lnkrtTuLayEnd, sr2lnkrtTuLayK, sr2lnkrtTuChAID, sr2lnkrtTuChACR, sr2lnkrtTuChACN, sr2lnkrtTuChACJ, sr2lnkrtTuChAONES, sr2lnkrtTuChAE]; clear * - hE; omega)))

set_option hygiene false in
/-- Close the membership side goal of a stage. -/
macro "chai14_mem" : tactic => `(tactic| (
  intro t ht
  simp only [sr2lnkrtTuChAIPre, hF, List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero, List.mem_cons,
    List.not_mem_nil, or_false] at ht ⊢
  tauto))

set_option maxHeartbeats 8000000 in
/-- **The chain hypothesis of the front chain from one hypothesis per stage.** -/
theorem sr2lnkrtTuAsTP10_chain14 {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ} {z : Sr2lnkrtTuSz}
    (hE : E = sr2lnkrtTuChAE B0 z)
    (dweV : ℕ → ℕ) (wV nV : ℕ → ℕ → ℕ → ℕ) (qf xv κv bv lv dw k1 cr cn cj : ℕ → ℕ) (mkT mkX : ℕ → ℕ → ℕ)
    (sId sOnes sCx sCk sCb sCl sCd sCk1 sCR sCN sCJ sOW sON sOJ sDwe sWb sNb sMkx sMkt : Sr2lnkrtTuChAStg)
    (hL : [sId, sOnes, sCx, sCk, sCb, sCl, sCd, sCk1, sCR, sCN, sCJ, sOW, sON, sOJ, sDwe, sWb, sNb, sMkx, sMkt].map sr2lnkrtTuChACTab =
      (sr2lnkrtTuChAFinTabs B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX).tail)
    (h1 : Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0 sId [(sr2lnkrtTuLayREP B0 z, z.nT, qf)])
    (h2 : Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0 sOnes [sr2lnkrtTuChACTab sId, (sr2lnkrtTuLayREP B0 z, z.nT, qf)])
    (h3 : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 sCx (sr2lnkrtTuChAIPre B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX 3))
    (h4 : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 sCk (sr2lnkrtTuChAIPre B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX 4))
    (h5 : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 sCb (sr2lnkrtTuChAIPre B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX 5))
    (h6 : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 sCl (sr2lnkrtTuChAIPre B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX 6))
    (h7 : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 sCd (sr2lnkrtTuChAIPre B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX 7))
    (h8 : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 sCk1 (sr2lnkrtTuChAIPre B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX 8))
    (h9 : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 sCR (sr2lnkrtTuChAIPre B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX 9))
    (h10 : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 sCN (sr2lnkrtTuChAIPre B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX 10))
    (h11 : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 sCJ (sr2lnkrtTuChAIPre B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX 11))
    (h12 : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 sOW (sr2lnkrtTuChAIPre B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX 12))
    (h13 : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 sON (sr2lnkrtTuChAIPre B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX 13))
    (h14 : Sr2lnkrtTuChAIG lim P d PB D B0 E μ0 sOJ (sr2lnkrtTuChAIPre B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX 14))
    
    : Sr2lnkrtTuChAC_ok lim P d PB D B0 E μ0 [sId, sOnes, sCx, sCk, sCb, sCl, sCd, sCk1, sCR, sCN, sCJ, sOW, sON, sOJ] [(sr2lnkrtTuLayREP B0 z, z.nT, qf)] := by
  have hF : sr2lnkrtTuChAFinTabs B0 z dweV wV nV qf xv κv bv lv dw k1 cr cn cj mkT mkX =
      (sr2lnkrtTuLayREP B0 z, z.nT, qf) :: [sId, sOnes, sCx, sCk, sCb, sCl, sCd, sCk1, sCR, sCN, sCJ, sOW, sON, sOJ, sDwe, sWb, sNb, sMkx, sMkt].map sr2lnkrtTuChACTab := by
    rw [hL]; rfl
  have hAn := congrArg (List.map fun t : Sr2lnkrtTuChATab => (t.1, t.2.1)) hL
  simp only [List.map_cons, List.map_nil, sr2lnkrtTuChACTab, sr2lnkrtTuChAFinTabs, List.tail_cons, List.cons.injEq,
    Prod.mk.injEq, and_true] at hAn
  obtain ⟨⟨hA1, hn1⟩, ⟨hA2, hn2⟩, ⟨hA3, hn3⟩, ⟨hA4, hn4⟩, ⟨hA5, hn5⟩, ⟨hA6, hn6⟩, ⟨hA7, hn7⟩, ⟨hA8, hn8⟩, ⟨hA9, hn9⟩, ⟨hA10, hn10⟩, ⟨hA11, hn11⟩, ⟨hA12, hn12⟩, ⟨hA13, hn13⟩, ⟨hA14, hn14⟩, ⟨hA15, hn15⟩, ⟨hA16, hn16⟩, ⟨hA17, hn17⟩, ⟨hA18, hn18⟩, ⟨hA19, hn19⟩⟩ := hAn
  simp only [sr2lnkrtTuLayOW, sr2lnkrtTuLayH, sr2lnkrtTuLayON, sr2lnkrtTuLayOJ, sr2lnkrtTuLayREP, sr2lnkrtTuLayCx, sr2lnkrtTuLayCk, sr2lnkrtTuLayCb, sr2lnkrtTuLayCl, sr2lnkrtTuLayCd, sr2lnkrtTuLayCk1, sr2lnkrtTuLayDWE, sr2lnkrtTuLayWB, sr2lnkrtTuLayNB, sr2lnkrtTuLayMKT, sr2lnkrtTuLayMKX, sr2lnkrtTuLayRCL, sr2lnkrtTuLayVOF, sr2lnkrtTuLayINV, sr2lnkrtTuLayJOF, sr2lnkrtTuLayEnd, sr2lnkrtTuLayK, sr2lnkrtTuChAID, sr2lnkrtTuChACR, sr2lnkrtTuChACN, sr2lnkrtTuChACJ, sr2lnkrtTuChAONES, sr2lnkrtTuChAE] at hA1 hA2 hA3 hA4 hA5 hA6 hA7 hA8 hA9 hA10 hA11 hA12 hA13 hA14 hA15 hA16 hA17 hA18 hA19 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hE
  generalize z.nE * z.nW = nEW at hA1 hA2 hA3 hA4 hA5 hA6 hA7 hA8 hA9 hA10 hA11 hA12 hA13 hA14 hA15 hA16 hA17 hA18 hA19 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hE
  generalize z.nW * z.totW = nWW at hA1 hA2 hA3 hA4 hA5 hA6 hA7 hA8 hA9 hA10 hA11 hA12 hA13 hA14 hA15 hA16 hA17 hA18 hA19 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hE
  generalize z.nW * z.totN = nWN at hA1 hA2 hA3 hA4 hA5 hA6 hA7 hA8 hA9 hA10 hA11 hA12 hA13 hA14 hA15 hA16 hA17 hA18 hA19 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hE
  generalize z.nI * z.totW = nIW at hA1 hA2 hA3 hA4 hA5 hA6 hA7 hA8 hA9 hA10 hA11 hA12 hA13 hA14 hA15 hA16 hA17 hA18 hA19 hn1 hn2 hn3 hn4 hn5 hn6 hn7 hn8 hn9 hn10 hn11 hn12 hn13 hn14 hn15 hn16 hn17 hn18 hn19 hE
  refine sr2lnkrtTuChAS_ok_cons h1 ?_
  refine sr2lnkrtTuChAS_ok_cons h2 ?_
  refine sr2lnkrtTuChAS_ok_cons (h3 _ ?_ ?_) ?_
  · chai14_mem
  · chai14_good
  refine sr2lnkrtTuChAS_ok_cons (h4 _ ?_ ?_) ?_
  · chai14_mem
  · chai14_good
  refine sr2lnkrtTuChAS_ok_cons (h5 _ ?_ ?_) ?_
  · chai14_mem
  · chai14_good
  refine sr2lnkrtTuChAS_ok_cons (h6 _ ?_ ?_) ?_
  · chai14_mem
  · chai14_good
  refine sr2lnkrtTuChAS_ok_cons (h7 _ ?_ ?_) ?_
  · chai14_mem
  · chai14_good
  refine sr2lnkrtTuChAS_ok_cons (h8 _ ?_ ?_) ?_
  · chai14_mem
  · chai14_good
  refine sr2lnkrtTuChAS_ok_cons (h9 _ ?_ ?_) ?_
  · chai14_mem
  · chai14_good
  refine sr2lnkrtTuChAS_ok_cons (h10 _ ?_ ?_) ?_
  · chai14_mem
  · chai14_good
  refine sr2lnkrtTuChAS_ok_cons (h11 _ ?_ ?_) ?_
  · chai14_mem
  · chai14_good
  refine sr2lnkrtTuChAS_ok_cons (h12 _ ?_ ?_) ?_
  · chai14_mem
  · chai14_good
  refine sr2lnkrtTuChAS_ok_cons (h13 _ ?_ ?_) ?_
  · chai14_mem
  · chai14_good
  refine sr2lnkrtTuChAS_ok_cons (h14 _ ?_ ?_) ?_
  · chai14_mem
  · chai14_good
  trivial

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
# TP14a: primed helper list (local-argument `pF`/`pB` bodies), locators, primed stage lemmas (`ModSr2LayNestedKindRamTuAsTP14a`)

Prefix `sr2lnkrtTuAsTP14`. Agent TP14, 2026-12-24.
-/


set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

/-- The shapes of the primed helper list. -/
def sr2lnkrtTuAsTP14Sh (sp : Sr2lnkrtTuAsHSpec) (F B : Stmt) : List Sr2lnkrtTuAsHSh :=
  .sv4 sr2lnkrtTuRpAE (.v 2) :: (sr2lnkrtTuAsHFrontShs sp.fx ++
    (.proc F :: (sr2lnkrtTuAsHBShs sp.bx ++ (.proc B :: (sp.tail.map (·.sh) ++ [.be])))))

/-- The primed helper list. -/
def sr2lnkrtTuAsTP14H (sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) (F B : Stmt) : List Stmt :=
  sr2lnkrtTuAsHLay sp.nl hb (sr2lnkrtTuAsTP14Sh sp F B)

section
variable (sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) {P : Program} {F B : Stmt}

theorem sr2lnkrtTuAsTP14_loc_rep (hP : ∀ j < (sr2lnkrtTuAsTP14H sp hb F B).length, P[hb + j]? = (sr2lnkrtTuAsTP14H sp hb F B)[j]?) :
    ∀ k < 4, P[hb + k]? = (sr2lnkrtTuAsHBlk sp.nl (.sv4 sr2lnkrtTuRpAE (.v 2)) hb)[k]? := by
  have := sr2lnkrtTuAsH_split_loc (A := []) (s := .sv4 sr2lnkrtTuRpAE (.v 2)) (C := _)
    (l := sr2lnkrtTuAsTP14Sh sp F B) rfl hP
  intro k hk
  simpa using this k (by simpa [sr2lnkrtTuAsHSz] using hk)

theorem sr2lnkrtTuAsTP14_loc_front (hP : ∀ j < (sr2lnkrtTuAsTP14H sp hb F B).length, P[hb + j]? = (sr2lnkrtTuAsTP14H sp hb F B)[j]?) (i : ℕ)
    (hi : i < 19) : ∀ k < 3, P[hb + 4 + 3 * i + k]? =
      (sr2lnkrtTuAsHBlk sp.nl ((sr2lnkrtTuAsHFrontShs sp.fx)[i]'(by rw [sr2lnkrtTuAsHFrontShs_len]; exact hi))
        (hb + 4 + 3 * i))[k]? := by
  have hi' : i < (sr2lnkrtTuAsHFrontShs sp.fx).length := by rw [sr2lnkrtTuAsHFrontShs_len]; exact hi
  have hs : sr2lnkrtTuAsTP14Sh sp F B = (.sv4 sr2lnkrtTuRpAE (.v 2) :: (sr2lnkrtTuAsHFrontShs sp.fx).take i) ++
      (sr2lnkrtTuAsHFrontShs sp.fx)[i] :: ((sr2lnkrtTuAsHFrontShs sp.fx).drop (i + 1) ++
        (.proc F :: (sr2lnkrtTuAsHBShs sp.bx ++ (.proc B :: (sp.tail.map (·.sh) ++ [.be]))))) := by
    unfold sr2lnkrtTuAsTP14Sh
    rw [sr2lnkrtTuAsH_append_split (sr2lnkrtTuAsHFrontShs sp.fx) _ i hi']
    simp
  have hsum : ((.sv4 sr2lnkrtTuRpAE (.v 2) :: (sr2lnkrtTuAsHFrontShs sp.fx).take i).map sr2lnkrtTuAsHSz).sum = 4 + 3 * i := by
    rw [List.map_cons, List.sum_cons, List.map_take, sr2lnkrtTuAsHFrontShs_sz, List.take_replicate]
    simp [sr2lnkrtTuAsHSz, List.sum_replicate]
    omega
  have := sr2lnkrtTuAsH_split_loc hs hP
  rw [hsum] at this
  intro k hk
  have hsz : sr2lnkrtTuAsHSz (sr2lnkrtTuAsHFrontShs sp.fx)[i] = 3 := by
    have hm : sr2lnkrtTuAsHSz (sr2lnkrtTuAsHFrontShs sp.fx)[i] ∈ (sr2lnkrtTuAsHFrontShs sp.fx).map sr2lnkrtTuAsHSz :=
      List.mem_map_of_mem (List.getElem_mem hi')
    rw [sr2lnkrtTuAsHFrontShs_sz] at hm
    exact (List.mem_replicate.1 hm).2
  have := this k (by omega)
  rwa [← Nat.add_assoc] at this

theorem sr2lnkrtTuAsTP14_loc_pF (hP : ∀ j < (sr2lnkrtTuAsTP14H sp hb F B).length, P[hb + j]? = (sr2lnkrtTuAsTP14H sp hb F B)[j]?) :
    P[hb + 61]? = some F := by
  have hs : sr2lnkrtTuAsTP14Sh sp F B = (.sv4 sr2lnkrtTuRpAE (.v 2) :: sr2lnkrtTuAsHFrontShs sp.fx) ++
      .proc F :: (sr2lnkrtTuAsHBShs sp.bx ++ (.proc B :: (sp.tail.map (·.sh) ++ [.be]))) := by
    unfold sr2lnkrtTuAsTP14Sh; simp
  have hsum : ((.sv4 sr2lnkrtTuRpAE (.v 2) :: sr2lnkrtTuAsHFrontShs sp.fx).map sr2lnkrtTuAsHSz).sum = 61 := by
    simp [sr2lnkrtTuAsHFrontShs_sz, sr2lnkrtTuAsHSz, List.sum_replicate]
  have := sr2lnkrtTuAsH_split_loc hs hP 0 (by simp [sr2lnkrtTuAsHSz])
  rw [hsum] at this
  simpa [sr2lnkrtTuAsHBlk] using this

theorem sr2lnkrtTuAsTP14_loc_b (hP : ∀ j < (sr2lnkrtTuAsTP14H sp hb F B).length, P[hb + j]? = (sr2lnkrtTuAsTP14H sp hb F B)[j]?) (j : ℕ) (hj : j < 5) :
    ∀ k < 3, P[hb + 62 + 3 * j + k]? =
      (sr2lnkrtTuAsHBlk sp.nl ((sr2lnkrtTuAsHBShs sp.bx)[j]'(by rw [sr2lnkrtTuAsHBShs_len]; exact hj))
        (hb + 62 + 3 * j))[k]? := by
  have hj' : j < (sr2lnkrtTuAsHBShs sp.bx).length := by rw [sr2lnkrtTuAsHBShs_len]; exact hj
  have hs : sr2lnkrtTuAsTP14Sh sp F B = (.sv4 sr2lnkrtTuRpAE (.v 2) :: (sr2lnkrtTuAsHFrontShs sp.fx ++
      .proc F :: (sr2lnkrtTuAsHBShs sp.bx).take j)) ++
      (sr2lnkrtTuAsHBShs sp.bx)[j] :: ((sr2lnkrtTuAsHBShs sp.bx).drop (j + 1) ++
      (.proc B :: (sp.tail.map (·.sh) ++ [.be]))) := by
    unfold sr2lnkrtTuAsTP14Sh
    rw [sr2lnkrtTuAsH_append_split (sr2lnkrtTuAsHBShs sp.bx) _ j hj']
    simp
  have hsum : ((.sv4 sr2lnkrtTuRpAE (.v 2) :: (sr2lnkrtTuAsHFrontShs sp.fx ++
      .proc F :: (sr2lnkrtTuAsHBShs sp.bx).take j)).map sr2lnkrtTuAsHSz).sum = 62 + 3 * j := by
    simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append, List.map_take,
      sr2lnkrtTuAsHFrontShs_sz, sr2lnkrtTuAsHBShs_sz, List.take_replicate]
    simp [sr2lnkrtTuAsHSz, List.sum_replicate]
    omega
  have hsz : sr2lnkrtTuAsHSz (sr2lnkrtTuAsHBShs sp.bx)[j] = 3 := by
    have hm : sr2lnkrtTuAsHSz (sr2lnkrtTuAsHBShs sp.bx)[j] ∈ (sr2lnkrtTuAsHBShs sp.bx).map sr2lnkrtTuAsHSz :=
      List.mem_map_of_mem (List.getElem_mem hj')
    rw [sr2lnkrtTuAsHBShs_sz] at hm
    exact (List.mem_replicate.1 hm).2
  have := sr2lnkrtTuAsH_split_loc hs hP
  rw [hsum] at this
  intro k hk
  have := this k (by omega)
  rwa [← Nat.add_assoc] at this

theorem sr2lnkrtTuAsTP14_loc_pB (hP : ∀ j < (sr2lnkrtTuAsTP14H sp hb F B).length, P[hb + j]? = (sr2lnkrtTuAsTP14H sp hb F B)[j]?) :
    P[hb + 77]? = some B := by
  have hs : sr2lnkrtTuAsTP14Sh sp F B = (.sv4 sr2lnkrtTuRpAE (.v 2) :: (sr2lnkrtTuAsHFrontShs sp.fx ++
      .proc F :: sr2lnkrtTuAsHBShs sp.bx)) ++ .proc B :: (sp.tail.map (·.sh) ++ [.be]) := by
    unfold sr2lnkrtTuAsTP14Sh; simp
  have hsum : ((.sv4 sr2lnkrtTuRpAE (.v 2) :: (sr2lnkrtTuAsHFrontShs sp.fx ++
      .proc F :: sr2lnkrtTuAsHBShs sp.bx)).map sr2lnkrtTuAsHSz).sum = 77 := by
    simp [sr2lnkrtTuAsHFrontShs_sz, sr2lnkrtTuAsHBShs_sz, sr2lnkrtTuAsHSz, List.sum_replicate]
  have := sr2lnkrtTuAsH_split_loc hs hP 0 (by simp [sr2lnkrtTuAsHSz])
  rw [hsum] at this
  simpa [sr2lnkrtTuAsHBlk] using this

theorem sr2lnkrtTuAsTP14_front_pr {nl D : ℕ} (hnl : nl = sp.nl) (hlib : Sr2lnkrtTuAsHLib P nl)
    (hP : ∀ j < (sr2lnkrtTuAsTP14H sp hb F B).length, P[hb + j]? = (sr2lnkrtTuAsTP14H sp hb F B)[j]?) (i : ℕ) (hi : i < 19) {hl : ℕ} {e : Sr2lnkrexE}
    (hs : (sr2lnkrtTuAsHFrontShs sp.fx)[i]'(by rw [sr2lnkrtTuAsHFrontShs_len]; exact hi) = .s3 hl e)
    (hD : 3 + sr2lnkrexDep e ≤ D) :
    ∃ fp q iDiv iPow iLog, P[hb + 4 + 3 * i]? = some (sr2lake3sStBody fp hl) ∧ P[fp]? = some (sr2lake3FillBody q) ∧
      P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog e) ∧
      P[iDiv]? = some srDivNatBody ∧ P[iPow]? = some paPow2Body ∧ P[iLog]? = some srLog2Body ∧ 3 + sr2lnkrexDep e ≤ D := by
  subst hnl
  have h := sr2lnkrtTuAsTP14_loc_front sp hb hP i hi
  rw [hs] at h
  exact sr2lnkrtTuAsH_pr_s3 (hl := hl) (e := e) (D := D) hlib h hD


end

section
variable {W : ℤ} {S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ} {z : Sr2lnkrtTuSz}
  {Ds : List Sr2lnkrexE}

theorem sr2lnkrtTuAsTP14_pr (N : Sr2lnkrtTuFNum W S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    (sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) {Pg : Program} {nl : ℕ} (hnl : nl = sp.nl)
    (hlib : Sr2lnkrtTuAsHLib Pg nl) {F B : Stmt}
    (hP : ∀ j < (sr2lnkrtTuAsTP14H sp hb F B).length, Pg[hb + j]? = (sr2lnkrtTuAsTP14H sp hb F B)[j]?) (i : ℕ) (hi : i < 19) {hl : ℕ} {e : Sr2lnkrexE}
    (hs : (sr2lnkrtTuAsHFrontShs sp.fx)[i]'(by rw [sr2lnkrtTuAsHFrontShs_len]; exact hi) = .s3 hl e)
    (he : e ∈ Ds) :
    ∃ fp q iDiv iPow iLog, Pg[hb + 4 + 3 * i]? = some (sr2lake3sStBody fp hl) ∧
      Pg[fp]? = some (sr2lake3FillBody q) ∧ Pg[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog e) ∧
      Pg[iDiv]? = some srDivNatBody ∧ Pg[iPow]? = some paPow2Body ∧ Pg[iLog]? = some srLog2Body ∧
      3 + sr2lnkrexDep e ≤ D :=
  sr2lnkrtTuAsTP14_front_pr sp hb hnl hlib hP i hi hs (N.hD e he)

theorem sr2lnkrtTuAsTP14_rep (N : Sr2lnkrtTuFNum W S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    (sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) {Pg : Program} {nl : ℕ} (hnl : nl = sp.nl)
    (hlib : Sr2lnkrtTuAsHLib Pg nl) {F B : Stmt}
    (hP : ∀ j < (sr2lnkrtTuAsTP14H sp hb F B).length, Pg[hb + j]? = (sr2lnkrtTuAsTP14H sp hb F B)[j]?) :
    Pg[hb]? = some (sr2lake3sStBody (hb + 1) 1) ∧ Pg[hb + 1]? = some (sr2lnkrtTuSvBody (hb + 2) (hb + 3)) ∧
      Pg[hb + 2]? = some (sr2lnkrexBody 3 1 (nl + 1) (nl + 2) nl sr2lnkrtTuRpAE) ∧
      Pg[hb + 3]? = some (sr2lnkrexBody 3 1 (nl + 1) (nl + 2) nl (.v 2)) ∧
      Pg[nl + 1]? = some srDivNatBody ∧ Pg[nl + 2]? = some paPow2Body ∧ Pg[nl]? = some srLog2Body ∧
      3 + sr2lnkrexDep sr2lnkrtTuRpAE ≤ D ∧ 3 + sr2lnkrexDep (.v 2) ≤ D := by
  subst hnl
  obtain ⟨a, b, c, d⟩ := sr2lnkrtTuAsH_at_sv4 (sr2lnkrtTuAsTP14_loc_rep sp hb hP)
  exact ⟨a, b, c, d, hlib.2.1, hlib.2.2, hlib.1, N.hD₁, N.hD₂⟩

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
# TP15a: loader `Ld`, primed body shapes, helper list `H'`, `Rest'`, tail bridge (`ModSr2LayNestedKindRamTuAsTP15a`)

Prefix `sr2lnkrtTuAsTP15`. Agent TP15, 2026-12-24.

## INTENDED STATEMENTS (written first)
### The loader `Ld` (concrete program; correctness `hld` is a RESIDUAL for TP16)
Call frame (locals; `Light.frame args`): `0 N, 1 numR, 2 numI, 3 numJ, 4 2^w, 5 T_TAB, 6 E_OFF, 7 E_I, 8 E_D, 9 L_OFF, 10 L_VAL, 11 nP, 12 POOL, 13 SLOTS, 14 FR, 15 PH, 16 TUP,
17 .. 16+ne = es, jL = 17+ne = Scr0 = TUP + bnd_tu` (`ne = es.length`, a constant of `S`, parameter `ne`). Requires `jL < c`.
`TP15LdSets c ne np cE dE` (all sets read only arg locals and `local 0 = N`, so they run before the Ed call):
`c+24 := N`, `c+0 := v jL` (= P), `c+1 := numJ`, `c+2 := nP`, `c+3 := v jL + np` (= Scr, `np = sr2lnkrmNp L.nb nX`), `c+23 := TUP`,
`c+125 := numR`, `c+126 := T_TAB (TS)`, `c+127 := E_OFF (EO)`, `c+128 := E_I (EI)`, `c+129 := E_D (ED)`, `c+130 := L_OFF (LO)`, `c+131 := L_VAL (LV)`, `c+132 := PH`, `c+162 := numI`,
`c+19 := v jL - sr2lkrwPolyE cE dE` (EDG = Scr0 - bnd_ed, `bnd_ed = cE * S^dE` with `cE dE` = the constants `QE.c0 η, QE.d0 η` of the wEdges package, `sr2lkrwPolyE_val`), `c+20 := v (c+19) - 1` (OUTC = EDG - 1).
`TP15Ld c nl ne np cE dE = PSets (LdSets ..) ;; call (nl+7) (LdJs c ne)` with embedded wEdges call (`iEd = nl+7`), args
`LdJs = [c+24, 1..13, 14, c+20, c+19] ++ [17..16+ne] ++ [jL]` = `sr2lcArgs ++ [FR, OUTC, EDG] ++ es ++ [Scr0]` (Ed's last arg `EDG + bnd_ed = Scr0`).
`jFR = 14`, `jPOOL = 12`, `jPB = jL` (so PB must equal `Scr0 = TUP + bnd_tu`, the param-block base; P = PB is assumed: `c+0 = v jL`).
**What `hld : Ends Ld ⟨frame args, mu0⟩ Tld (σ = ⟨loc, mu1⟩)` must establish (TP16)**: `loc (c+i)` as listed (zeros elsewhere: all other locals `> jL` untouched, so `hzI hzS` need `c0 > |args|`);
`loc jFR = FR`, `loc jPOOL = POOL`, `loc jPB = PB`; memory `mu1`: the wEdges post (`Sr2lcEdgesLoc mu1 EDG CLS ..`, `mu1 (EDG-1) = CLS`, `mu1 EDG = nE`, `mu1 CLS = nT`), `mu1 a = mu0 a` for `a < FR`-region/`TUP` (below `TUP`), the param block at `Scr0` unchanged;
`P`-header cells (`mu1 (P+(M+k))`) from `Seg mu0 Scr0 (parOf N es)`; `FR + nd <= OUTC`, `Sr2lcPre` at base `OUTC`; `time Tld = |sets| cost + (ne+17+2) + Ted`.
### Bodies and H
* `TP15Lp hb lo n`: dummy placed stage records (only `.p = hb+4+3*i` matters; `GYStmt` reads only `.p`).
* `TP15FBody hb = TDCall hb (range' 1 5) ;; GYStmt (PSets (TP11fl 1160) ;; GYStmt (.set 0 (k 0)) (Lp hb 14 5) J2) (Lp hb 0 14) J1`
  (`J1 = TP11Rg 6 (replicate 11 103 ++ [7,7,7])`, `J2 = TP11Rg 1160 (replicate 5 103)`), body of `pF = hb+61`.
* `TP15BBody hb` = TP8's `BBody (hb+62) (hb+65) (hb+68) (hb+71) (hb+74) 103 103 8 4 103`, body of `pB = hb+77`.
* `TP15Shapes sp hb` = `sp.shapes hb` with the two `.proc` bodies replaced; `TP15H sp hb`; `TP15Spec nl PB fx bx tailSh : Sr2lnkrtTuAsHSpec` (only `nl PB fx bx` and tail shapes are read). `TP15H_len`; location lemmas are TP14a's `_loc_*` (`TP15H sp hb = TP14H sp hb FBody BBody`).
* `TP15Rest`: TP13's body; `TP15TailS` (dummy placed lists), `TP15_tail_eq` (equals `TP4TailS` given `.p` equalities and `J1 = TD11J ..`).
* TP15c: `Sr2lnkrtTuAsTP15Pro/Tail/BackEnd/BeCount/Time`, `Sr2lnkrtTuAsTP15Res`, `sr2lnkrtTuAsTP15_meets` (from `sr2lnkrtTuAsTP13_meets`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

/-! ### The loader -/

/-- The arg-copy sets of the loader (see the docstring). `ne = es.length`. -/
def sr2lnkrtTuAsTP15LdSets (c ne np cE dE : ℕ) : List (ℕ × Expr) :=
  [(c + 24, v 0), (c + 0, v (17 + ne)), (c + 1, v 3), (c + 2, v 11), (c + 3, v (17 + ne) +' k np), (c + 23, v 16),
   (c + 125, v 1), (c + 126, v 5), (c + 127, v 6), (c + 128, v 7), (c + 129, v 8), (c + 130, v 9), (c + 131, v 10),
   (c + 132, v 15), (c + 162, v 2),
   (c + 19, v (17 + ne) -' sr2lkrwPolyE cE dE), (c + 20, v (c + 19) -' k 1)]

/-- The argument locals of the embedded wEdges call. -/
def sr2lnkrtTuAsTP15LdJs (c ne : ℕ) : List ℕ :=
  [c + 24] ++ List.range' 1 13 ++ [14, c + 20, c + 19] ++ List.range' 17 ne ++ [17 + ne]

/-- **The loader**: arg copies, then the embedded wEdges call (`iEd = nl + 7`). -/
def sr2lnkrtTuAsTP15Ld (c nl ne np cE dE : ℕ) : Stmt :=
  sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTP15LdSets c ne np cE dE) ;;
    sr2lnkrtTuAsTDCall (nl + 7) (sr2lnkrtTuAsTP15LdJs c ne)

theorem sr2lnkrtTuAsTP15LdJs_len (c ne : ℕ) : (sr2lnkrtTuAsTP15LdJs c ne).length = 18 + ne := by
  simp [sr2lnkrtTuAsTP15LdJs]; omega

/-! ### Primed helper list -/

/-- Dummy placed stage records `lo, .., lo+n-1` (only `.p` is meaningful). -/
def sr2lnkrtTuAsTP15Lp (hb lo n : ℕ) : List Sr2lnkrtTuChAStg :=
  (List.range' lo n).map fun i => ⟨hb + 4 + 3 * i, 0, 0, 0, [], fun _ => 0, 0⟩

/-- Body of the local-argument `pF` (uniform in `N`). -/
def sr2lnkrtTuAsTP15FBody (hb : ℕ) : Stmt :=
  sr2lnkrtTuAsTDCall hb (List.range' 1 5) ;;
    sr2lnkrtTuAsGYStmt (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTP11fl 1160) ;;
      sr2lnkrtTuAsGYStmt (.set 0 (k 0)) (sr2lnkrtTuAsTP15Lp hb 14 5) (sr2lnkrtTuAsTP11Rg 1160 (List.replicate 5 103)))
      (sr2lnkrtTuAsTP15Lp hb 0 14) (sr2lnkrtTuAsTP11Rg 6 (List.replicate 11 103 ++ [7, 7, 7]))

/-- Body of the local-argument `pB`. -/
def sr2lnkrtTuAsTP15BBody (hb : ℕ) : Stmt :=
  sr2lnkrtTuAsTDCall (hb + 62) (List.range' 1 103) ;; sr2lnkrtTuAsTDCall (hb + 65) (List.range' 104 103) ;;
  sr2lnkrtTuAsTDCall (hb + 68) (List.range' 207 8) ;; sr2lnkrtTuAsTDCall (hb + 71) (List.range' 215 4) ;;
  sr2lnkrtTuAsTDCall (hb + 74) (List.range' 219 103) ;; .set 0 (k 0)


/-- **The primed helper list** (uniform in `N`) = `TP14H sp hb FBody BBody`. -/
def sr2lnkrtTuAsTP15H (sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) : List Stmt :=
  sr2lnkrtTuAsTP14H sp hb (sr2lnkrtTuAsTP15FBody hb) (sr2lnkrtTuAsTP15BBody hb)

/-- The spec instance: only `nl PB fx bx` and the tail shapes are meaningful. -/
def sr2lnkrtTuAsTP15Spec (nl PB : ℕ) (fx : Sr2lnkrtTuAsHFx) (bx : Sr2lnkrtTuAsHBx) (tailSh : List Sr2lnkrtTuAsHSh) :
    Sr2lnkrtTuAsHSpec where
  nl := nl
  PB := PB
  fx := fx
  bx := bx
  front := []
  aRep := []
  aB := ⟨[], [], [], [], []⟩
  TF := 0
  TB := 0
  tail := tailSh.map fun s => ⟨s, [], 0⟩
  aBe := []

theorem sr2lnkrtTuAsTP15H_len (sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) :
    (sr2lnkrtTuAsTP15H sp hb).length = 100 + sr2lnkrtTuAsHTailSz sp.tail := by
  unfold sr2lnkrtTuAsTP15H sr2lnkrtTuAsTP14H
  rw [sr2lnkrtTuAsHLay_len]
  simp only [sr2lnkrtTuAsTP14Sh, sr2lnkrtTuAsHTot, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.map_map, sr2lnkrtTuAsHTailSz, sr2lnkrtTuAsHFrontShs_sz, sr2lnkrtTuAsHBShs]
  simp [sr2lnkrtTuAsHSz, Function.comp_def]
  omega

theorem sr2lnkrtTuAsTP15_Lp_p (hb : ℕ) (B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (Q : Sr2lnkrtTuAsTLFDat)
    (qf : ℕ → ℕ) :
    ((sr2lnkrtTuAsTLFL B0 z h hb Q qf).take 14).map Sr2lnkrtTuChAStg.p =
      (sr2lnkrtTuAsTP15Lp hb 0 14).map Sr2lnkrtTuChAStg.p ∧
    ((sr2lnkrtTuAsTLFL B0 z h hb Q qf).drop 14).map Sr2lnkrtTuChAStg.p =
      (sr2lnkrtTuAsTP15Lp hb 14 5).map Sr2lnkrtTuChAStg.p := by
  constructor <;> rfl

/-- TP13's body after the loader (both set blocks). -/
def sr2lnkrtTuAsTP15Rest (c M pdiv ppv pO pFr pB pIB K K2 K3 jPOOL : ℕ) (jsFr jsB jsIB : List ℕ)
    (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn) (tailS : Stmt) : Stmt :=
  sr2lnkrtTuAsTDQPro c M pdiv ppv pO ;; (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTP12Sets c K2) ;;
      (sr2lnkrtTuAsTDCall pFr jsFr ;;
      (sr2lnkrtTuAsTDQP2 (c + 25) ;; (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTP13BSets c jPOOL K3) ;;
      (sr2lnkrtTuAsTDCall pB jsB ;; (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc) ;;
      (sr2lnkrtTuAsTDCall pIB jsIB ;; (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTDQUSets c u.nGc) ;;
      (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTD12Sets c K) ;; tailS)))))))))

/-- The tail statement with dummy placed lists. -/
def sr2lnkrtTuAsTP15TailS (pS pG : ℕ) (Lp1 Lp2 : List Sr2lnkrtTuChAStg) (J1 : List (List ℕ)) (jS : List ℕ)
    (J2 : List (List ℕ)) (jG : List ℕ) (fin : Stmt) : Stmt :=
  sr2lnkrtTuAsGYStmt (sr2lnkrtTuAsTDCall pS jS ;; sr2lnkrtTuAsGYStmt (sr2lnkrtTuAsTDCall pG jG ;; fin) Lp2 J2) Lp1 J1

theorem sr2lnkrtTuAsTP15_tail_eq {numR numJ nPv : ℕ} (c jFR jPOOL jPB K pS pG : ℕ) (h : Sr2lnkrtTuHv)
    (z : Sr2lnkrtTuSz) (B0 : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) (fin : Stmt) (Lp1 Lp2 : List Sr2lnkrtTuChAStg)
    (J1 : List (List ℕ))
    (hp1 : (sr2lnkrtTuTLL1 h z B0 pl).map Sr2lnkrtTuChAStg.p = Lp1.map Sr2lnkrtTuChAStg.p)
    (hp2 : (sr2lnkrtTuTLL2 B0 pl).map Sr2lnkrtTuChAStg.p = Lp2.map Sr2lnkrtTuChAStg.p)
    (hJ1 : J1 = sr2lnkrtTuAsTD11J c jFR jPOOL jPB K (sr2lnkrtTuAsTD11KdL1 h pl) 0) :
    sr2lnkrtTuAsTP4TailS c jFR jPOOL jPB K pS pG h z B0 pl fin =
      sr2lnkrtTuAsTP15TailS pS pG Lp1 Lp2 J1 (sr2lnkrtTuAsTD12JS K)
        (sr2lnkrtTuAsTD11J c jFR jPOOL jPB K sr2lnkrtTuAsTD11KdL2 26) (sr2lnkrtTuAsTD12JG c jFR jPOOL jPB K) fin := by
  unfold sr2lnkrtTuAsTP4TailS sr2lnkrtTuAsGYTMStmt sr2lnkrtTuAsTP15TailS
  rw [← hJ1, sr2lnkrtTuAsTP9_GYStmt_congr _ _ Lp1 J1 hp1, sr2lnkrtTuAsTP9_GYStmt_congr _ _ Lp2 _ hp2]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# TP15c: primed bundles, the residual structure `Sr2lnkrtTuAsTP15Res`, and the composition (`ModSr2LayNestedKindRamTuAsTP15c`)

Prefix `sr2lnkrtTuAsTP15`. Agent TP15, 2026-12-24.

`Sr2lnkrtTuAsTP15Pro` = ALL hypotheses of `sr2lnkrtTuAsTP13_meets` (except `htail`) as named fields (generated from its statement); `Tail/BackEnd/BeCount/Time` = TP4's bundles (identical statements).
`Sr2lnkrtTuAsTP15Res` = one run: data, `Ld` (`hld` with post memory `mu1`), `hcode` (body = `Ld ;; TP15Rest .. (TP15TailS ..)`), the tail equation fields `hp1 hp2 hJ1`, `PR`, `TL`, `BE`, `BC`, `TM`, `habs`.
`TM.hP : Tld + Tpro + 3020 <= cP*X0` (the two extra set blocks 1500 + 1520 are absorbed into `cP`); the total stays `(cP+cF+102648) * X0` (TP6: hB constant 7 gives 102649).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

abbrev Sr2lnkrtTuAsTP15Tail := @Sr2lnkrtTuAsTP4Tail
abbrev Sr2lnkrtTuAsTP15BackEnd := @Sr2lnkrtTuAsTP4BackEnd
abbrev Sr2lnkrtTuAsTP15BeCount := @Sr2lnkrtTuAsTP4BeCount
abbrev Sr2lnkrtTuAsTP15Time := @Sr2lnkrtTuAsTP4Time

/-- Argument locals of the front call (TP13's term). -/
def sr2lnkrtTuAsTP15JsFr (c jFR jPOOL jPB K2 B0 P t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO : ℕ)
    (z : Sr2lnkrtTuSz) (q : Sr2lnkrtTuAsTDQTIn) : List ℕ :=
  sr2lnkrtTuAsTP12FrJs c jFR jPOOL jPB K2 B0 (sr2lnkrtTuAsTP13z0 z)
    (sr2lnkrtTuAsTP13h0 B0 z P t Kc FR nF nB PV PA numJ nP EDG POOL q.numR (sr2lnkrtTuAsTP13Ex0 N nE EDG CLS (nTg / nF) nP pO))

/-- Argument locals of the B call (TP13's term). -/
def sr2lnkrtTuAsTP15JsB (c jFR jPOOL jPB K3 B0 P t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO : ℕ)
    (z : Sr2lnkrtTuSz) (q : Sr2lnkrtTuAsTDQTIn) : List ℕ :=
  sr2lnkrtTuAsTP12BJs c jFR jPOOL jPB K3 B0 z (sr2lnkrtTuAsTP13hB B0 z P t Kc FR nF nB PV PA numJ nP EDG POOL q.numR
    (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z))) numJ nP PA POOL

/-- **The prologue bundle** (all hypotheses of `sr2lnkrtTuAsTP13_meets`). -/
structure Sr2lnkrtTuAsTP15Pro
    (lim : Limits)
    (P' : Program)
    (d : ℕ)
    (μ loc : ℕ → ℤ)
    (c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv : ℕ)
    (ePV : Sr2lnkrexE)
    (EDG nE CLS nT TUP N B0 : ℕ)
    (z : Sr2lnkrtTuSz)
    (pFr pB pIB : ℕ)
    (jsIB : List ℕ)
    (Tfr Tb Tib : ℕ)
    (Mfr Mb Mt Mu : (ℕ → ℤ) → Prop)
    (q : Sr2lnkrtTuAsTDQTIn)
    (FiIB : ℕ)
    (u : Sr2lnkrtTuAsTDQUIn)
    (PB D E : ℕ)
    (done0 : List Sr2lnkrtTuChATab)
    (numR' numJ' nPv' : ℕ)
    (jFR jPOOL jPB K FR POOL : ℕ)
    (h : Sr2lnkrtTuHv)
    (pl : Sr2lnkrtTuTLPl numR' numJ' nPv')
    (K2 K3 hb : ℕ)
    (Q0 : Sr2lnkrtTuAsTLFDat)
    (qf : ℕ → ℕ)
    : Prop where
  hpd : P'[pdiv]? = some (sr2lnkrtTuAsTDPDivBody iDiv iPow iLog)
  hpp : P'[ppv]? = some (sr2lnkrexBody 3 2 iDiv iPow iLog ePV)
  hdiv : P'[iDiv]? = some srDivNatBody
  hpow : P'[iPow]? = some paPow2Body
  hlog : P'[iLog]? = some srLog2Body
  h2 : μ (P + (M + 2)) = t
  h3 : μ (P + (M + 3)) = Kc
  h9 : μ (P + (M + 9)) = nTg
  h11 : μ (P + (M + 11)) = nF
  h14 : μ (P + (M + 14)) = nB
  hpa : μ (P + 3) = PA
  hs : P + (M + 14) < lim.space
  hw0 : ((P + (M + 14) : ℕ) : ℤ) ≤ lim.word
  hwt : (t : ℤ) ≤ lim.word
  hwK : (Kc : ℤ) ≤ lim.word
  hwT : (nTg : ℤ) ≤ lim.word
  hwF : (nF : ℤ) ≤ lim.word
  hwB : ((3 * nB : ℕ) : ℤ) ≤ lim.word
  hwA : (PA : ℤ) ≤ lim.word
  hnF : 1 ≤ nF
  hnP : 1 ≤ nP
  hPA : 1 ≤ PA
  hnJ : (numJ : ℤ) ≤ lim.word
  hnPw : (nP : ℤ) ≤ lim.word
  hpO : (pO : ℤ) ≤ lim.word
  hScr : (Scr : ℤ) ≤ lim.word
  hW1 : ((16 * (nTg + nF + 2) : ℕ) : ℤ) ≤ lim.word
  hW2 : ((16 * (numJ + nP + 2) : ℕ) : ℤ) ≤ lim.word
  hw1 : (((numJ / nP + 1) * PA : ℕ) : ℤ) ≤ lim.word
  hw2 : ((nF * (nTg / nF) : ℕ) : ℤ) ≤ lim.word
  hw3 : ((numJ / nP + 1 : ℕ) : ℤ) ≤ lim.word
  hw4 : (2 : ℤ) ≤ lim.word
  hsp : Scr + (3 + sr2lnkrtTuAsTDPDivD) ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hd : d + 1 < lim.depth
  hG : ∀ μ'' : ℕ → ℤ, (∀ a < Scr, μ'' a = μ a) → Sr2lnkrexG lim.word lim.space Scr Dpv (sr2lnkrtEdIn Scr [(P : ℤ), t, Scr] μ'') ePV [P, t, Scr] PV Tpv
  hD : 3 + sr2lnkrexDep ePV ≤ Dpv
  hspP : Scr + Dpv ≤ lim.space
  hin : ∀ i < 4, loc (c + i) = (sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA).getD i 0
  hz1 : z.nT = nT
  hz2 : z.nE = nE
  hz3 : z.nW = 3 * nB
  hz7 : z.nInv = (numJ / nP + 1) * PA
  hz8 : z.nI = nTg / nF
  hz9 : z.nMK = nF * (nTg / nF)
  hB0 : B0 = TUP + 1 + 16 * nT
  hwL : (sr2lnkrtTuLayEnd B0 z : ℤ) ≤ lim.word
  h16 : (16 : ℤ) ≤ lim.word
  hlE : loc (c + 19) = EDG
  hlU : loc (c + 23) = TUP
  hlN : loc (c + 24) = N
  h1 : 1 ≤ EDG
  hEs : EDG < lim.space
  hCs : CLS < lim.space
  hw1' : (1 : ℤ) ≤ lim.word
  hwE : (EDG : ℤ) ≤ lim.word
  hE : μ EDG = nE
  hC : μ (EDG - 1) = CLS
  hT : μ CLS = nT
  hwnE : (nE : ℤ) ≤ lim.word
  hwC : (CLS : ℤ) ≤ lim.word
  hwT' : (nT : ℤ) ≤ lim.word
  hEDs : EDG < Scr
  hCLSs : CLS < Scr
  c0 : 0 < c
  hMfr : ∀ μ1 : ℕ → ℤ, (∀ a < Scr, μ1 a = μ a) → Mfr μ1
  hMb : ∀ μ2, Mb μ2 → μ2 (sr2lnkrtTuLayOW B0 + z.nT) = z.totW ∧ μ2 (sr2lnkrtTuLayON B0 z + z.nT) = z.totN ∧ μ2 (sr2lnkrtTuLayOJ B0 z + z.nT) = z.totJ
  hspO : sr2lnkrtTuLayOJ B0 z + z.nT < lim.space
  hIB : ∀ μ3, Mt μ3 → ∀ args : List ℤ, Meets lim P' pIB (d + 1) args μ3 Tib (fun r μ4 => r = 0 ∧ Mu μ4)
  hqJ : q.numJ = numJ
  hqK : q.Kc = Kc
  hqG : q.nTg = nTg
  hqP : q.PA = PA
  hqI : q.nI = nTg / nF
  hqT : q.nT = z.nT
  hqE : q.nE = z.nE
  hqOJ : q.OJ = sr2lnkrtTuLayOJ B0 z
  hqJO : q.JOF = sr2lnkrtTuLayJOF B0 z
  hqV : q.VOF = sr2lnkrtTuLayVOF B0 z
  hqR : q.RCL = sr2lnkrtTuLayRCL B0 z
  hqEnd : q.End = sr2lnkrtTuLayEnd B0 z
  hin0 : ∀ k ∈ [125, 126, 127, 128, 129, 130, 131, 132, 162], loc (c + k) = sr2lnkrtTuAsTDQTVals q k
  hzI : ∀ x, c + 85 ≤ x → x < c + 170 → (∀ k ∈ [125, 126, 127, 128, 129, 130, 131, 132, 162], x ≠ c + k) → loc x = 0
  hwT0 : (q.sigA : ℤ) ≤ lim.word
  hwT1 : ((q.EO + q.numR : ℕ) : ℤ) ≤ lim.word
  hwT2 : ((q.LO + q.numRJ : ℕ) : ℤ) ≤ lim.word
  hwD : (q.DD : ℤ) ≤ lim.word
  hnGq0 : (q.nGc : ℤ) ≤ lim.word
  hW3 : ((3 * q.Wc : ℕ) : ℤ) ≤ lim.word
  hnI : (q.numJ : ℤ) + 1 ≤ lim.word
  hs1 : q.EO + q.numR < lim.space
  hs2 : q.LO + q.numRJ < lim.space
  hMt : ∀ μ3, Mt μ3 → μ3 (q.EO + q.numR) = q.psEIc ∧ μ3 (q.LO + q.numRJ) = q.lvN
  hu : u = ⟨q.nTg, q.nI, q.nT, q.nE, q.nGc, q.sigA, q.ibA, FiIB, q.lamB⟩
  hwu : ((u.rzA + (u.nI * u.nE + 1) : ℕ) : ℤ) ≤ lim.word
  hnGu : (u.nGc : ℤ) ≤ lim.word
  hsu : u.ibA + u.nT < lim.space
  hwau : ((u.ibA + u.nT : ℕ) : ℤ) ≤ lim.word
  hibu : u.ibA + u.nT ≤ u.sigA
  hMu : ∀ μ4, Mu μ4 → μ4 (u.ibA + u.nT) = u.FiIB ∧ Sr2lnkrtTuExt PB D B0 E μ μ4 ∧ Sr2lnkrtTuChACHolds μ4 done0
  hhdef : h = { sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR with ex := sr2lnkrtTuAsTDQEx N nE EDG CLS (nTg / nF) nP pO q u }
  hzg : z.nTg = nTg
  hFRv : loc jFR = FR
  hPOv : loc jPOOL = POOL
  hPBv : loc jPB = PB
  hjF : 0 < jFR ∧ (jFR < c ∨ c + 170 ≤ jFR)
  hjO : 0 < jPOOL ∧ (jPOOL < c ∨ c + 170 ≤ jPOOL)
  hjB : 0 < jPB ∧ (jPB < c ∨ c + 170 ≤ jPB)
  hK : c + 170 ≤ K
  hFK : jFR < K
  hOK : jPOOL < K
  hBK : jPB < K
  hTie : Sr2lnkrtTuAsTD12Pre c (sr2lnkrtTuAsTD13Ideal c q u B0 (sr2lnkrtTuLayOW B0)) h B0 pl
  hK2 : c + 170 ≤ K2
  hK3 : c + 170 ≤ K3
  hjK2 : jFR < K2 ∧ jPOOL < K2 ∧ jPB < K2
  hjK3 : jFR < K3 ∧ jPOOL < K3 ∧ jPB < K3
  hzS : ∀ i < 30, i ∉ sr2lnkrtTuAsTDQKnown → loc (c + 55 + i) = 0
  hbL0 : ∀ i < 30, 0 ≤ (sr2lnkrtTuAsTDPLayVals B0 (sr2lnkrtTuAsTP13z0 z)).getD i 0 ∧ (sr2lnkrtTuAsTDPLayVals B0 (sr2lnkrtTuAsTP13z0 z)).getD i 0 + 16 ≤ lim.word
  hbCh : ((sr2lnkrtTuChAE B0 z : ℕ) : ℤ) ≤ lim.word
  hbIW : ((z.nI * z.totW : ℕ) : ℤ) ≤ lim.word
  hbJ : (z.totJ : ℤ) ≤ lim.word
  hFr : ∀ μ1, Mfr μ1 → ∀ args : List ℤ, Sr2lnkrtTuAsTP12FrOk PB B0 EDG (sr2lnkrtTuAsTP13z0 z) (sr2lnkrtTuAsTLFL B0 (sr2lnkrtTuAsTP13z0 z) (sr2lnkrtTuAsTP13h0 B0 z P t Kc FR nF nB PV PA numJ nP EDG POOL q.numR (sr2lnkrtTuAsTP13Ex0 N nE EDG CLS (nTg / nF) nP pO)) hb Q0 qf) args → Meets lim P' pFr (d + 1) args μ1 Tfr (fun r μ2 => r = 0 ∧ Mb μ2)
  hB : ∀ μ2, Mb μ2 → ∀ args : List ℤ, Sr2lnkrtTuAsTP12BOk PB B0 z (sr2lnkrtTuAsTP13hB B0 z P t Kc FR nF nB PV PA numJ nP EDG POOL q.numR (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z))) numJ nP PA POOL args → Meets lim P' pB (d + 1) args μ2 Tb (fun r μ3 => r = 0 ∧ Mt μ3)
  hbA : ∀ i < 19, 0 ≤ (sr2lnkrtTuAsTDPA19 P numJ nP Scr t Kc nTg nF nB PA PV).getD i 0 ∧ (sr2lnkrtTuAsTDPA19 P numJ nP Scr t Kc nTg nF nB PA PV).getD i 0 + 16 ≤ lim.word
  hbX : (EDG : ℤ) + 16 ≤ lim.word ∧ (nE : ℤ) + 16 ≤ lim.word ∧ (CLS : ℤ) + 16 ≤ lim.word ∧ (nT : ℤ) + 16 ≤ lim.word ∧ (TUP : ℤ) + 16 ≤ lim.word ∧ (N : ℤ) + 16 ≤ lim.word
  hbL : ∀ i < 30, 0 ≤ (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 ∧ (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 + 16 ≤ lim.word
  hbEx : ∀ i, ((sr2lnkrtTuAsTDQEx N nE EDG CLS (nTg / nF) nP pO q u i : ℕ) : ℤ) + 16 ≤ lim.word
  hbT : ∀ k, 0 ≤ sr2lnkrtTuAsTDQTVals q k ∧ sr2lnkrtTuAsTDQTVals q k + 16 ≤ lim.word
  hbU : ∀ k, 0 ≤ sr2lnkrtTuAsTDQUVals u k ∧ sr2lnkrtTuAsTDQUVals u k + 16 ≤ lim.word
  p1 : ((q.nGc * q.nT : ℕ) : ℤ) ≤ lim.word
  p2 : ((8 * q.nT : ℕ) : ℤ) ≤ lim.word
  p3 : ((4 * u.FiIB : ℕ) : ℤ) ≤ lim.word
  p4 : ((8 * q.nE : ℕ) : ℤ) ≤ lim.word
  p5 : ((9 * q.nE : ℕ) : ℤ) ≤ lim.word
  p6 : ((q.nI * q.nE + 1 : ℕ) : ℤ) ≤ lim.word


/-! ### The residual structure -/

/-- **ALL residuals of one run of the wTups body** (TP4's `Sys` adapted to the TP13 prologue and the concrete loader).
`Ld` is concrete (`TP15Ld`); `hld` is its correctness statement (TP16). -/
structure Sr2lnkrtTuAsTP15Res (lim : Limits) (P' : Program) (d : ℕ) (μ0 : ℕ → ℤ) (args : List ℤ)
    (R : ℤ → (ℕ → ℤ) → Prop) (T0 i : ℕ) : Type where
  loc : ℕ → ℤ
  μ1 : ℕ → ℤ
  c : ℕ
  M : ℕ
  P : ℕ
  numJ : ℕ
  nP : ℕ
  pO : ℕ
  Scr : ℕ
  t : ℕ
  Kc : ℕ
  nTg : ℕ
  nF : ℕ
  nB : ℕ
  PA : ℕ
  PV : ℕ
  pdiv : ℕ
  ppv : ℕ
  iDiv : ℕ
  iPow : ℕ
  iLog : ℕ
  Dpv : ℕ
  Tpv : ℕ
  ePV : Sr2lnkrexE
  EDG : ℕ
  nE : ℕ
  CLS : ℕ
  nT : ℕ
  TUP : ℕ
  N : ℕ
  B0 : ℕ
  z : Sr2lnkrtTuSz
  pFr : ℕ
  pB : ℕ
  pIB : ℕ
  jsIB : List ℕ
  Tfr : ℕ
  Tb : ℕ
  Tib : ℕ
  Mfr : (ℕ → ℤ) → Prop
  Mb : (ℕ → ℤ) → Prop
  Mt : (ℕ → ℤ) → Prop
  Mu : (ℕ → ℤ) → Prop
  q : Sr2lnkrtTuAsTDQTIn
  FiIB : ℕ
  u : Sr2lnkrtTuAsTDQUIn
  PB : ℕ
  D : ℕ
  E : ℕ
  done0 : List Sr2lnkrtTuChATab
  numR' : ℕ
  numJ' : ℕ
  nPv' : ℕ
  jFR : ℕ
  jPOOL : ℕ
  jPB : ℕ
  K : ℕ
  FR : ℕ
  POOL : ℕ
  h : Sr2lnkrtTuHv
  pl : Sr2lnkrtTuTLPl numR' numJ' nPv'
  K2 : ℕ
  K3 : ℕ
  hb : ℕ
  Q0d : Sr2lnkrtTuAsTLFDat
  qf : ℕ → ℕ
  Zb : ℕ
  Λ : Sr2lnkrexrL
  ks : ℕ → ℕ
  dg : ℕ → ℕ
  Dm : ℕ
  pS : ℕ
  pG : ℕ
  fin : Stmt
  Tld : ℕ
  Tfin : ℕ
  cP : ℕ
  cF : ℕ
  Zc : ℕ
  Y1 : ℕ
  Q0 : ℕ
  nU : ℕ
  mE : ℕ
  nSE : ℕ
  nE2 : ℕ
  mL : ℕ
  nSL : ℕ
  nI : ℕ
  nT2 : ℕ
  cR : ℕ → ℕ
  cJ : ℕ → ℕ
  /-- loader parameters (`ne = es.length`, `np`, wEdges bound constants) -/
  nl : ℕ
  ne : ℕ
  np : ℕ
  cE : ℕ
  dE : ℕ
  /-- dummy placed lists and tail index lists of the uniform tail statement -/
  Lp1 : List Sr2lnkrtTuChAStg
  Lp2 : List Sr2lnkrtTuChAStg
  J1 : List (List ℕ)
  /-- **loader correctness** (TP16): see the TP15a docstring -/
  hld : Ends lim P' d (sr2lnkrtTuAsTP15Ld c nl ne np cE dE) ⟨Light.frame args, μ0⟩ Tld (fun σ => σ = ⟨loc, μ1⟩)
  hcode : P'[i]? = some (sr2lnkrtTuAsTP15Ld c nl ne np cE dE ;; sr2lnkrtTuAsTP15Rest c M pdiv ppv pO pFr pB pIB K K2 K3 jPOOL
    (sr2lnkrtTuAsTP15JsFr c jFR jPOOL jPB K2 B0 P t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q)
    (sr2lnkrtTuAsTP15JsB c jFR jPOOL jPB K3 B0 P t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q) jsIB q u
    (sr2lnkrtTuAsTP15TailS pS pG Lp1 Lp2 J1 (sr2lnkrtTuAsTD12JS K)
      (sr2lnkrtTuAsTD11J c jFR jPOOL jPB K sr2lnkrtTuAsTD11KdL2 26) (sr2lnkrtTuAsTD12JG c jFR jPOOL jPB K) fin))
  /-- the tail equation (`TP15_tail_eq` hypotheses) -/
  hp1 : (sr2lnkrtTuTLL1 h z B0 pl).map Sr2lnkrtTuChAStg.p = Lp1.map Sr2lnkrtTuChAStg.p
  hp2 : (sr2lnkrtTuTLL2 B0 pl).map Sr2lnkrtTuChAStg.p = Lp2.map Sr2lnkrtTuChAStg.p
  hJ1 : J1 = sr2lnkrtTuAsTD11J c jFR jPOOL jPB K (sr2lnkrtTuAsTD11KdL1 h pl) 0
  PR : Sr2lnkrtTuAsTP15Pro lim P' d μ1 loc c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv ePV EDG nE CLS nT TUP N B0 z pFr pB pIB jsIB Tfr Tb Tib Mfr Mb Mt Mu q FiIB u PB D E done0 numR' numJ' nPv' jFR jPOOL jPB K FR POOL h pl K2 K3 hb Q0d qf
  TL : Sr2lnkrtTuAsTP15Tail lim P' d h z PB D B0 E Zb μ1 done0 Λ ks dg Dm pl pS pG
  BE : Sr2lnkrtTuAsTP15BackEnd lim P' d μ1 c jFR jPOOL jPB K PB D B0 E h z pl done0 fin Tfin
    (fun σ => R (σ.loc 0) σ.mem)
  BC : Sr2lnkrtTuAsTP15BeCount nU mE nSE nE2 mL nSL nI nT2 (Zc * Y1) Q0 cR cJ
  hY1 : 1 ≤ Y1
  TM : Sr2lnkrtTuAsTP15Time (Tld + sr2lnkrtTuAsTP4Tpro nTg nF numJ nP Tpv + 3020)
    ((sr2lnkrtTuAsTP15JsFr c jFR jPOOL jPB K2 B0 P t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q).length + 2 + Tfr)
    (((sr2lnkrtTuAsTP15JsB c jFR jPOOL jPB K3 B0 P t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q).length + 2 + Tb) +
      (jsIB.length + 2 + Tib)) (sr2lnkrtTuAsTMT PB h z B0 pl Tfin) Tfin
    (sr2lnkrtTuBeT nU mE nSE nE2 mL nSL nI cR cJ nT2) ((Zc + 1) * (Y1 * Q0)) cP cF
  habs : (cP + cF + 102648) * ((Zc + 1) * (Y1 * Q0)) ≤ T0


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
# TP14b: primed copies of the stage lemmas (`ModSr2LayNestedKindRamTuAsTP14b`)

Prefix `sr2lnkrtTuAsTP14`. Agent TP14. `sr2lnkrtTuAsTP14_okAt14` (= TP10d `okAt14`) and `sr2lnkrtTuAsTP14_okAt` (= GX9 `sr2lnkrtTuAsGXTLF_okAt`) with `hP` over
the primed helper list `TP14H sp hb Fb Bb` (pF/pB bodies free); everything else verbatim.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 16000000 in
theorem sr2lnkrtTuAsTP14_okAt14 {W : ℤ} {S Zb : ℕ} {Ds : List Sr2lnkrexE} (ex : ℕ → ℕ) (hex : ∀ i < 64, ((ex i : ℕ) : ℤ) ≤ W)
    {lim : Limits} {Pg : Program} {Fb Bb : Stmt} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ}
    {z : Sr2lnkrtTuSz} {P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ}
    (N : Sr2lnkrtTuFNum W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    (hlim : lim.space = S) (hword : lim.word = W)
    (hE : E = sr2lnkrtTuChAE B0 z) (hd : d + 3 < lim.depth)
    {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0
      (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ks dg Dm)
    (Q : Sr2lnkrtTuAsTLFDat)
    (sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) {nl : ℕ} (hnl : nl = sp.nl) (hlib : Sr2lnkrtTuAsHLib Pg nl)
    (hP : ∀ j < (sr2lnkrtTuAsTP14H sp hb Fb Bb).length, Pg[hb + j]? = (sr2lnkrtTuAsTP14H sp hb Fb Bb)[j]?)
    (hDs : ∀ (i : ℕ) (hi : i < 19) {hl : ℕ} {e : Sr2lnkrexE},
      (sr2lnkrtTuAsHFrontShs sp.fx)[i]'(by rw [sr2lnkrtTuAsHFrontShs_len]; exact hi) = .s3 hl e → e ∈ Ds)
    (hfxbd : sp.fx.bd = sr2lnkrtTuPtDE sr2lnkrtTuSlDWE sr2lnkrtTuSlnW (3 + sr2lnkrtTuLayK))
    {qf : ℕ → ℕ} (hqf : ∀ τ < z.nT, qf τ < z.nE) (hq0 : ∀ τ, z.nT ≤ τ → qf τ = 0)
    (CD : Sr2lnkrtTuAsTLFColD PB B0 E μ0 (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) Zb z.nT z.nE qf)
    -- column stages
    (hcx : Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) z.nT Λ ks
      sp.fx.bx (Q.xv qf) Q.tX CD.af CD.a1f)
    (hck : Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) z.nT Λ ks
      sp.fx.bk (Q.κv qf) Q.tK CD.af CD.a1f)
    (hcb : Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) z.nT Λ ks
      sp.fx.bb (Q.bv qf) Q.tB CD.af CD.a1f)
    (hcl : Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) z.nT Λ ks
      sp.fx.bl (Q.lv qf) Q.tL CD.af CD.a1f)
    (hc1 : Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) z.nT Λ ks
      sp.fx.bk1 (Q.k1 qf) Q.tK1 CD.af CD.a1f)
    -- column bounds (per value; `dw` is an address `≤ S`)
    (hxZ : ∀ τ, Q.xv qf τ ≤ Zb) (hκZ : ∀ τ, Q.κv qf τ ≤ Zb) (hbZ : ∀ τ, Q.bv qf τ ≤ Zb) (hlZ : ∀ τ, Q.lv qf τ ≤ Zb)
    (h1Z : ∀ τ, Q.k1 qf τ ≤ Zb)
    -- six-column stages
    (VR VN VJ : ℕ → ℕ → ℕ → ℕ) (hVR : ∀ i < z.nT, VR i 0 0 = Q.cr i) (hVN : ∀ i < z.nT, VN i 0 0 = Q.cn i)
    (hVJ : ∀ i < z.nT, VJ i 0 0 = Q.cj i)
    (hbR : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → ∀ done, (∀ t ∈ sr2lnkrtTuAsTLFIPre B0 z Q qf 9, t ∈ done) →
      Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D (sr2lnkrtTuChACR B0 z) z.nT B0 sr2lnkrtTuLayK
        (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex)
          (sr2lnkrtTuChAID B0 z) z.nT 1) μ z.nT 1
        (fun c => c) (fun τ => [Q.xv qf τ, Q.κv qf τ, Q.bv qf τ, Q.lv qf τ, sr2lnkrtTuLayDWE B0 z + qf τ * z.nW, Q.k1 qf τ])
        fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν sp.fx.cr env (VR τ ρ f) Q.tR)
    (hbN : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → ∀ done, (∀ t ∈ sr2lnkrtTuAsTLFIPre B0 z Q qf 10, t ∈ done) →
      Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D (sr2lnkrtTuChACN B0 z) z.nT B0 sr2lnkrtTuLayK
        (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex)
          (sr2lnkrtTuChAID B0 z) z.nT 1) μ z.nT 1
        (fun c => c) (fun τ => [Q.xv qf τ, Q.κv qf τ, Q.bv qf τ, Q.lv qf τ, sr2lnkrtTuLayDWE B0 z + qf τ * z.nW, Q.k1 qf τ])
        fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν sp.fx.cn env (VN τ ρ f) Q.tN)
    (hbJ : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → ∀ done, (∀ t ∈ sr2lnkrtTuAsTLFIPre B0 z Q qf 11, t ∈ done) →
      Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D (sr2lnkrtTuChACJ B0 z) z.nT B0 sr2lnkrtTuLayK
        (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex)
          (sr2lnkrtTuChAID B0 z) z.nT 1) μ z.nT 1
        (fun c => c) (fun τ => [Q.xv qf τ, Q.κv qf τ, Q.bv qf τ, Q.lv qf τ, sr2lnkrtTuLayDWE B0 z + qf τ * z.nW, Q.k1 qf τ])
        fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν sp.fx.cj env (VJ τ ρ f) Q.tJ)
    -- prefix-sum stages
    (hcrZ : ∀ j, Q.cr j ≤ Zb) (hcnZ : ∀ j, Q.cn j ≤ Zb) (hcjZ : ∀ j, Q.cj j ≤ Zb)
    (hsR : sr2lnkrtTuXpV Q.cr (fun _ => 1) (z.nT + 1) ≤ Zb) (hsN : sr2lnkrtTuXpV Q.cn (fun _ => 1) (z.nT + 1) ≤ Zb)
    (hsJ : sr2lnkrtTuXpV Q.cj (fun _ => 1) (z.nT + 1) ≤ Zb) :
    Sr2lnkrtTuChAC_ok lim Pg d PB D B0 E μ0
      ((sr2lnkrtTuAsTLFL B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf).take 14)
      [(sr2lnkrtTuLayREP B0 z, z.nT, qf)] := by
  have hc : ∀ x, x ≤ Zb → (x : ℤ) ≤ lim.word := fun x hx => by rw [hword]; exact N.cast (by omega)
  have hdS : ∀ τ, sr2lnkrtTuLayDWE B0 z + qf τ * z.nW ≤ S := by
    intro τ
    have h1 : qf τ * z.nW ≤ z.nE * z.nW := by
      by_cases hτ : τ < z.nT
      · exact Nat.mul_le_mul_right _ (le_of_lt (hqf τ hτ))
      · rw [hq0 τ (not_lt.1 hτ)]; simp
    have h2 := N.hEPB
    have h3 := N.hPD
    have h4 : sr2lnkrtTuLayDWE B0 z + z.nE * z.nW ≤ sr2lnkrtTuChAE B0 z := by
      simp only [sr2lnkrtTuChAE, sr2lnkrtTuLayDWE, sr2lnkrtTuLayCd, sr2lnkrtTuLayCl, sr2lnkrtTuLayCb, sr2lnkrtTuLayCk,
        sr2lnkrtTuLayCx, sr2lnkrtTuLayCk1, sr2lnkrtTuLayWB, sr2lnkrtTuLayNB, sr2lnkrtTuLayMKX, sr2lnkrtTuLayMKT,
        sr2lnkrtTuLayRCL, sr2lnkrtTuLayVOF, sr2lnkrtTuLayJOF, sr2lnkrtTuLayINV, sr2lnkrtTuLayEnd,
        sr2lnkrtTuChAID, sr2lnkrtTuChAONES, sr2lnkrtTuChACJ, sr2lnkrtTuChACN, sr2lnkrtTuChACR]
      generalize z.nE * z.nW = a
      generalize z.nW * z.totW = b
      generalize z.nW * z.totN = c
      generalize z.nI * z.totW = d
      omega
    omega
  have pr : ∀ (i : ℕ) (hi : i < 19) {hl : ℕ} {e : Sr2lnkrexE},
      (sr2lnkrtTuAsHFrontShs sp.fx)[i]'(by rw [sr2lnkrtTuAsHFrontShs_len]; exact hi) = .s3 hl e →
      ∃ fp q iDiv iPow iLog, Pg[hb + 4 + 3 * i]? = some (sr2lake3sStBody fp hl) ∧ Pg[fp]? = some (sr2lake3FillBody q) ∧
        Pg[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog e) ∧ Pg[iDiv]? = some srDivNatBody ∧
        Pg[iPow]? = some paPow2Body ∧ Pg[iLog]? = some srLog2Body ∧ 3 + sr2lnkrexDep e ≤ D :=
    fun i hi hl e hs => sr2lnkrtTuAsTP14_pr N sp hb hnl hlib hP i hi hs (hDs i hi hs)
  obtain ⟨sl1, sl2, sl3⟩ := sr2lnkrtTuAsF_sixLay B0 z
  unfold sr2lnkrtTuAsTLFL
  refine sr2lnkrtTuAsTP10_chain14 hE (Q.dweV qf) (Q.wV qf) (Q.nV qf) qf (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) (Q.k1 qf) Q.cr Q.cn Q.cj (Q.mkT qf) (Q.mkX qf)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (sr2lnkrtTuAsTLFsDwe B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 14) (Q.dweV qf) Q.tDw)
    (sr2lnkrtTuAsTLFsWb B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 15) Q.cr (Q.wV qf) Q.nbW Q.tWb)
    (sr2lnkrtTuAsTLFsNb B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 16) Q.cn (Q.nV qf) Q.nbN Q.tNb)
    (sr2lnkrtTuAsTLFsMkx B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 17) (Q.mkX qf) Q.tMkx)
    (sr2lnkrtTuAsTLFsMkt B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 18) (Q.mkT qf) Q.tMkt)
    (rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact sr2lnkrtTuAsGXF_id ex hex N hlim hword hE hd (pr 0 (by norm_num) rfl)
  · exact sr2lnkrtTuAsGXF_ones ex hex N hlim hword hE hd (pr 1 (by norm_num) rfl)
  · exact sr2lnkrtTuAsGXTLF_col ex hex N C hlim hword hE hd (Or.inl rfl) hqf CD _ (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (pr 2 (by norm_num) rfl) hcx
  · exact sr2lnkrtTuAsGXTLF_col ex hex N C hlim hword hE hd (Or.inr (Or.inl rfl)) hqf CD _ (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (pr 3 (by norm_num) rfl) hck
  · exact sr2lnkrtTuAsGXTLF_col ex hex N C hlim hword hE hd (Or.inr (Or.inr (Or.inl rfl))) hqf CD _ (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (pr 4 (by norm_num) rfl) hcb
  · exact sr2lnkrtTuAsGXTLF_col ex hex N C hlim hword hE hd (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hqf CD _ (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (pr 5 (by norm_num) rfl) hcl
  · have hprd := pr 6 (by norm_num) rfl
    rw [sr2lnkrtTuAsHColE, hfxbd] at hprd
    exact sr2lnkrtTuAsGXTLF_cd ex hex N C hlim hword hE hd hqf CD _ (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) hprd
  · exact sr2lnkrtTuAsGXTLF_col ex hex N C hlim hword hE hd (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hqf CD _ (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (pr 7 (by norm_num) rfl) hc1
  · obtain ⟨fp, q, iDiv, iPow, iLog, hp, hfp, hq, hdiv, hpow, hlog, -⟩ := pr 8 (by norm_num) rfl
    exact sr2lnkrtTuAsGXTLF_sixS ex hex N C hlim hword hE hd hVR sl1.1 sl1.2 hxZ hκZ hbZ hlZ hdS h1Z _ (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs])
      hp hfp hq hdiv hpow hlog (hDs 8 (by norm_num) rfl) hbR
  · obtain ⟨fp, q, iDiv, iPow, iLog, hp, hfp, hq, hdiv, hpow, hlog, -⟩ := pr 9 (by norm_num) rfl
    exact sr2lnkrtTuAsGXTLF_sixS ex hex N C hlim hword hE hd hVN sl2.1 sl2.2 hxZ hκZ hbZ hlZ hdS h1Z _ (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs])
      hp hfp hq hdiv hpow hlog (hDs 9 (by norm_num) rfl) hbN
  · obtain ⟨fp, q, iDiv, iPow, iLog, hp, hfp, hq, hdiv, hpow, hlog, -⟩ := pr 10 (by norm_num) rfl
    exact sr2lnkrtTuAsGXTLF_sixS ex hex N C hlim hword hE hd hVJ sl3.1 sl3.2 hxZ hκZ hbZ hlZ hdS h1Z _ (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs])
      hp hfp hq hdiv hpow hlog (hDs 10 (by norm_num) rfl) hbJ
  · exact sr2lnkrtTuAsF_ow N hlim hword hE hd (pr 11 (by norm_num) rfl)
      (fun j => hc _ (hcrZ j)) (fun j => hc 1 (by have := N.one; omega)) hsR _ (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs])
  · exact sr2lnkrtTuAsF_on N hlim hword hE hd (pr 12 (by norm_num) rfl)
      (fun j => hc _ (hcnZ j)) (fun j => hc 1 (by have := N.one; omega)) hsN _ (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs])
  · exact sr2lnkrtTuAsF_oj N hlim hword hE hd (pr 13 (by norm_num) rfl)
      (fun j => hc _ (hcjZ j)) (fun j => hc 1 (by have := N.one; omega)) hsJ _ (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs])


set_option maxHeartbeats 16000000 in
theorem sr2lnkrtTuAsTP14_okAt {W : ℤ} {S Zb : ℕ} {Ds : List Sr2lnkrexE} (ex : ℕ → ℕ) (hex : ∀ i < 64, ((ex i : ℕ) : ℤ) ≤ W)
    {lim : Limits} {Pg : Program} {Fb Bb : Stmt} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ}
    {z : Sr2lnkrtTuSz} {P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ}
    (N : Sr2lnkrtTuFNum W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    (hlim : lim.space = S) (hword : lim.word = W)
    (hE : E = sr2lnkrtTuChAE B0 z) (hd : d + 3 < lim.depth)
    {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0
      (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ks dg Dm)
    (Q : Sr2lnkrtTuAsTLFDat)
    (sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) {nl : ℕ} (hnl : nl = sp.nl) (hlib : Sr2lnkrtTuAsHLib Pg nl)
    (hP : ∀ j < (sr2lnkrtTuAsTP14H sp hb Fb Bb).length, Pg[hb + j]? = (sr2lnkrtTuAsTP14H sp hb Fb Bb)[j]?)
    (hDs : ∀ (i : ℕ) (hi : i < 19) {hl : ℕ} {e : Sr2lnkrexE},
      (sr2lnkrtTuAsHFrontShs sp.fx)[i]'(by rw [sr2lnkrtTuAsHFrontShs_len]; exact hi) = .s3 hl e → e ∈ Ds)
    (hfxbd : sp.fx.bd = sr2lnkrtTuPtDE sr2lnkrtTuSlDWE sr2lnkrtTuSlnW (3 + sr2lnkrtTuLayK))
    {qf : ℕ → ℕ} (hqf : ∀ τ < z.nT, qf τ < z.nE) (hq0 : ∀ τ, z.nT ≤ τ → qf τ = 0)
    (CD : Sr2lnkrtTuAsTLFColD PB B0 E μ0 (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) Zb z.nT z.nE qf)
    -- column stages
    (hcx : Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) z.nT Λ ks
      sp.fx.bx (Q.xv qf) Q.tX CD.af CD.a1f)
    (hck : Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) z.nT Λ ks
      sp.fx.bk (Q.κv qf) Q.tK CD.af CD.a1f)
    (hcb : Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) z.nT Λ ks
      sp.fx.bb (Q.bv qf) Q.tB CD.af CD.a1f)
    (hcl : Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) z.nT Λ ks
      sp.fx.bl (Q.lv qf) Q.tL CD.af CD.a1f)
    (hc1 : Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) z.nT Λ ks
      sp.fx.bk1 (Q.k1 qf) Q.tK1 CD.af CD.a1f)
    -- column bounds (per value; `dw` is an address `≤ S`)
    (hxZ : ∀ τ, Q.xv qf τ ≤ Zb) (hκZ : ∀ τ, Q.κv qf τ ≤ Zb) (hbZ : ∀ τ, Q.bv qf τ ≤ Zb) (hlZ : ∀ τ, Q.lv qf τ ≤ Zb)
    (h1Z : ∀ τ, Q.k1 qf τ ≤ Zb)
    -- six-column stages
    (VR VN VJ : ℕ → ℕ → ℕ → ℕ) (hVR : ∀ i < z.nT, VR i 0 0 = Q.cr i) (hVN : ∀ i < z.nT, VN i 0 0 = Q.cn i)
    (hVJ : ∀ i < z.nT, VJ i 0 0 = Q.cj i)
    (hbR : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → ∀ done, (∀ t ∈ sr2lnkrtTuAsTLFIPre B0 z Q qf 9, t ∈ done) →
      Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D (sr2lnkrtTuChACR B0 z) z.nT B0 sr2lnkrtTuLayK
        (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex)
          (sr2lnkrtTuChAID B0 z) z.nT 1) μ z.nT 1
        (fun c => c) (fun τ => [Q.xv qf τ, Q.κv qf τ, Q.bv qf τ, Q.lv qf τ, sr2lnkrtTuLayDWE B0 z + qf τ * z.nW, Q.k1 qf τ])
        fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν sp.fx.cr env (VR τ ρ f) Q.tR)
    (hbN : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → ∀ done, (∀ t ∈ sr2lnkrtTuAsTLFIPre B0 z Q qf 10, t ∈ done) →
      Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D (sr2lnkrtTuChACN B0 z) z.nT B0 sr2lnkrtTuLayK
        (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex)
          (sr2lnkrtTuChAID B0 z) z.nT 1) μ z.nT 1
        (fun c => c) (fun τ => [Q.xv qf τ, Q.κv qf τ, Q.bv qf τ, Q.lv qf τ, sr2lnkrtTuLayDWE B0 z + qf τ * z.nW, Q.k1 qf τ])
        fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν sp.fx.cn env (VN τ ρ f) Q.tN)
    (hbJ : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → ∀ done, (∀ t ∈ sr2lnkrtTuAsTLFIPre B0 z Q qf 11, t ∈ done) →
      Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D (sr2lnkrtTuChACJ B0 z) z.nT B0 sr2lnkrtTuLayK
        (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex)
          (sr2lnkrtTuChAID B0 z) z.nT 1) μ z.nT 1
        (fun c => c) (fun τ => [Q.xv qf τ, Q.κv qf τ, Q.bv qf τ, Q.lv qf τ, sr2lnkrtTuLayDWE B0 z + qf τ * z.nW, Q.k1 qf τ])
        fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν sp.fx.cj env (VJ τ ρ f) Q.tJ)
    -- prefix-sum stages
    (hcrZ : ∀ j, Q.cr j ≤ Zb) (hcnZ : ∀ j, Q.cn j ≤ Zb) (hcjZ : ∀ j, Q.cj j ≤ Zb)
    (hsR : sr2lnkrtTuXpV Q.cr (fun _ => 1) (z.nT + 1) ≤ Zb) (hsN : sr2lnkrtTuXpV Q.cn (fun _ => 1) (z.nT + 1) ≤ Zb)
    (hsJ : sr2lnkrtTuXpV Q.cj (fun _ => 1) (z.nT + 1) ≤ Zb)
    -- the remaining stages (conclusions of `sr2lnkrtTuAsGXTLF_dwe ex hex / _wbS / _nbS / _mkx / _mkt`)
    (h15 : Sr2lnkrtTuChAIG lim Pg d PB D B0 E μ0
      (sr2lnkrtTuAsTLFsDwe B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 14)
        (Q.dweV qf) Q.tDw) (sr2lnkrtTuAsTLFIPre B0 z Q qf 15))
    (h16 : Sr2lnkrtTuChAIG lim Pg d PB D B0 E μ0
      (sr2lnkrtTuAsTLFsWb B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 15)
        Q.cr (Q.wV qf) Q.nbW Q.tWb) (sr2lnkrtTuAsTLFIPre B0 z Q qf 16))
    (h17 : Sr2lnkrtTuChAIG lim Pg d PB D B0 E μ0
      (sr2lnkrtTuAsTLFsNb B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 16)
        Q.cn (Q.nV qf) Q.nbN Q.tNb) (sr2lnkrtTuAsTLFIPre B0 z Q qf 17))
    (h18 : Sr2lnkrtTuChAIG lim Pg d PB D B0 E μ0
      (sr2lnkrtTuAsTLFsMkx B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 17)
        (Q.mkX qf) Q.tMkx) (sr2lnkrtTuAsTLFIPre B0 z Q qf 18))
    (h19 : Sr2lnkrtTuChAIG lim Pg d PB D B0 E μ0
      (sr2lnkrtTuAsTLFsMkt B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 18)
        (Q.mkT qf) Q.tMkt) (sr2lnkrtTuAsTLFIPre B0 z Q qf 19)) :
    Sr2lnkrtTuChAC_ok lim Pg d PB D B0 E μ0
      (sr2lnkrtTuAsTLFL B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf)
      [(sr2lnkrtTuLayREP B0 z, z.nT, qf)] := by
  have hc : ∀ x, x ≤ Zb → (x : ℤ) ≤ lim.word := fun x hx => by rw [hword]; exact N.cast (by omega)
  have hdS : ∀ τ, sr2lnkrtTuLayDWE B0 z + qf τ * z.nW ≤ S := by
    intro τ
    have h1 : qf τ * z.nW ≤ z.nE * z.nW := by
      by_cases hτ : τ < z.nT
      · exact Nat.mul_le_mul_right _ (le_of_lt (hqf τ hτ))
      · rw [hq0 τ (not_lt.1 hτ)]; simp
    have h2 := N.hEPB
    have h3 := N.hPD
    have h4 : sr2lnkrtTuLayDWE B0 z + z.nE * z.nW ≤ sr2lnkrtTuChAE B0 z := by
      simp only [sr2lnkrtTuChAE, sr2lnkrtTuLayDWE, sr2lnkrtTuLayCd, sr2lnkrtTuLayCl, sr2lnkrtTuLayCb, sr2lnkrtTuLayCk,
        sr2lnkrtTuLayCx, sr2lnkrtTuLayCk1, sr2lnkrtTuLayWB, sr2lnkrtTuLayNB, sr2lnkrtTuLayMKX, sr2lnkrtTuLayMKT,
        sr2lnkrtTuLayRCL, sr2lnkrtTuLayVOF, sr2lnkrtTuLayJOF, sr2lnkrtTuLayINV, sr2lnkrtTuLayEnd,
        sr2lnkrtTuChAID, sr2lnkrtTuChAONES, sr2lnkrtTuChACJ, sr2lnkrtTuChACN, sr2lnkrtTuChACR]
      generalize z.nE * z.nW = a
      generalize z.nW * z.totW = b
      generalize z.nW * z.totN = c
      generalize z.nI * z.totW = d
      omega
    omega
  have pr : ∀ (i : ℕ) (hi : i < 19) {hl : ℕ} {e : Sr2lnkrexE},
      (sr2lnkrtTuAsHFrontShs sp.fx)[i]'(by rw [sr2lnkrtTuAsHFrontShs_len]; exact hi) = .s3 hl e →
      ∃ fp q iDiv iPow iLog, Pg[hb + 4 + 3 * i]? = some (sr2lake3sStBody fp hl) ∧ Pg[fp]? = some (sr2lake3FillBody q) ∧
        Pg[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog e) ∧ Pg[iDiv]? = some srDivNatBody ∧
        Pg[iPow]? = some paPow2Body ∧ Pg[iLog]? = some srLog2Body ∧ 3 + sr2lnkrexDep e ≤ D :=
    fun i hi hl e hs => sr2lnkrtTuAsTP14_pr N sp hb hnl hlib hP i hi hs (hDs i hi hs)
  obtain ⟨sl1, sl2, sl3⟩ := sr2lnkrtTuAsF_sixLay B0 z
  unfold sr2lnkrtTuAsTLFL
  refine sr2lnkrtTuChAInst_ok hE (Q.dweV qf) (Q.wV qf) (Q.nV qf) qf (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) (Q.k1 qf) Q.cr Q.cn Q.cj (Q.mkT qf) (Q.mkX qf)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h15 h16 h17 h18 h19
  · exact sr2lnkrtTuAsGXF_id ex hex N hlim hword hE hd (pr 0 (by norm_num) rfl)
  · exact sr2lnkrtTuAsGXF_ones ex hex N hlim hword hE hd (pr 1 (by norm_num) rfl)
  · exact sr2lnkrtTuAsGXTLF_col ex hex N C hlim hword hE hd (Or.inl rfl) hqf CD _ (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (pr 2 (by norm_num) rfl) hcx
  · exact sr2lnkrtTuAsGXTLF_col ex hex N C hlim hword hE hd (Or.inr (Or.inl rfl)) hqf CD _ (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (pr 3 (by norm_num) rfl) hck
  · exact sr2lnkrtTuAsGXTLF_col ex hex N C hlim hword hE hd (Or.inr (Or.inr (Or.inl rfl))) hqf CD _ (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (pr 4 (by norm_num) rfl) hcb
  · exact sr2lnkrtTuAsGXTLF_col ex hex N C hlim hword hE hd (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hqf CD _ (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (pr 5 (by norm_num) rfl) hcl
  · have hprd := pr 6 (by norm_num) rfl
    rw [sr2lnkrtTuAsHColE, hfxbd] at hprd
    exact sr2lnkrtTuAsGXTLF_cd ex hex N C hlim hword hE hd hqf CD _ (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) hprd
  · exact sr2lnkrtTuAsGXTLF_col ex hex N C hlim hword hE hd (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hqf CD _ (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (pr 7 (by norm_num) rfl) hc1
  · obtain ⟨fp, q, iDiv, iPow, iLog, hp, hfp, hq, hdiv, hpow, hlog, -⟩ := pr 8 (by norm_num) rfl
    exact sr2lnkrtTuAsGXTLF_sixS ex hex N C hlim hword hE hd hVR sl1.1 sl1.2 hxZ hκZ hbZ hlZ hdS h1Z _ (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs])
      hp hfp hq hdiv hpow hlog (hDs 8 (by norm_num) rfl) hbR
  · obtain ⟨fp, q, iDiv, iPow, iLog, hp, hfp, hq, hdiv, hpow, hlog, -⟩ := pr 9 (by norm_num) rfl
    exact sr2lnkrtTuAsGXTLF_sixS ex hex N C hlim hword hE hd hVN sl2.1 sl2.2 hxZ hκZ hbZ hlZ hdS h1Z _ (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs])
      hp hfp hq hdiv hpow hlog (hDs 9 (by norm_num) rfl) hbN
  · obtain ⟨fp, q, iDiv, iPow, iLog, hp, hfp, hq, hdiv, hpow, hlog, -⟩ := pr 10 (by norm_num) rfl
    exact sr2lnkrtTuAsGXTLF_sixS ex hex N C hlim hword hE hd hVJ sl3.1 sl3.2 hxZ hκZ hbZ hlZ hdS h1Z _ (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs])
      hp hfp hq hdiv hpow hlog (hDs 10 (by norm_num) rfl) hbJ
  · exact sr2lnkrtTuAsF_ow N hlim hword hE hd (pr 11 (by norm_num) rfl)
      (fun j => hc _ (hcrZ j)) (fun j => hc 1 (by have := N.one; omega)) hsR _ (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs])
  · exact sr2lnkrtTuAsF_on N hlim hword hE hd (pr 12 (by norm_num) rfl)
      (fun j => hc _ (hcnZ j)) (fun j => hc 1 (by have := N.one; omega)) hsN _ (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs])
  · exact sr2lnkrtTuAsF_oj N hlim hword hE hd (pr 13 (by norm_num) rfl)
      (fun j => hc _ (hcjZ j)) (fun j => hc 1 (by have := N.one; omega)) hsJ _ (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs]) (by simp [sr2lnkrtTuChAIPre, sr2lnkrtTuChAFinTabs])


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
# TP11b: the fixup expressions evaluate correctly at the target valuation (`ModSr2LayNestedKindRamTuAsTP11b`)

Prefix `sr2lnkrtTuAsTP11`. Agent TP11. Abstract in the naturals `nT nF WB O nW NO nI totW totN` (the 7 header cells and the 2 memory cells).
`Sr2lnkrtTuAsTP11Env` = the cells hold the values, memory holds the totals, addresses `< space`, per-value word bounds (each a single value: `O+nT`, `NO+nT`, and the layout address `INV`).
`sr2lnkrtTuAsTP11_all`: every expression of `fl` is `Safe` with value NB / MKT / MKX / INV / `nW totW` / `nW totN` as naturals.
-/

namespace APSPResearch.Modular.SharedRows

open Light

structure Sr2lnkrtTuAsTP11Env (lim : Limits) (tgt μ : ℕ → ℤ) (b nT nF WB O nW NO nI tW tN : ℕ) : Prop where
  c108 : tgt (b + 108) = nT
  c115 : tgt (b + 115) = nF
  c117 : tgt (b + 117) = WB
  c118 : tgt (b + 118) = O
  c119 : tgt (b + 119) = nW
  c122 : tgt (b + 122) = NO
  c140 : tgt (b + 140) = nI
  mW : μ (O + nT) = tW
  mN : μ (NO + nT) = tN
  sW : O + nT < lim.space
  sN : NO + nT < lim.space
  wW : ((O + nT : ℕ) : ℤ) ≤ lim.word
  wN : ((NO + nT : ℕ) : ℤ) ≤ lim.word
  wd : ((WB + nW * tW + nW * tN + nF * nI + nF * nI + nI * tW + nI * tW : ℕ) : ℤ) ≤ lim.word

theorem sr2lnkrtTuAsTP11_opS {lim : Limits} {s : State} {o : Op} {a b : Expr} (sa : a.Safe lim s) (sb : b.Safe lim s)
    (h : |(Expr.op o a b).val s| ≤ lim.word) : (Expr.op o a b).Safe lim s := ⟨sa, sb, h⟩

theorem sr2lnkrtTuAsTP11_ldS {lim : Limits} {s : State} {a : Expr} (sa : a.Safe lim s) (h0 : 0 ≤ a.val s)
    (h1 : a.val s < (lim.space : ℤ)) : (Expr.load a).Safe lim s := ⟨sa, h0, h1⟩

section Abs

variable {lim : Limits} {tgt μ : ℕ → ℤ} {b nT nF WB O nW NO nI tW tN : ℕ}

theorem sr2lnkrtTuAsTP11_bd (E : Sr2lnkrtTuAsTP11Env lim tgt μ b nT nF WB O nW NO nI tW tN) (x : ℕ)
    (hx : x ≤ WB + nW * tW + nW * tN + nF * nI + nF * nI + nI * tW + nI * tW) : |(x : ℤ)| ≤ lim.word := by
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact le_trans (by exact_mod_cast hx) E.wd

theorem sr2lnkrtTuAsTP11_eW (E : Sr2lnkrtTuAsTP11Env lim tgt μ b nT nF WB O nW NO nI tW tN) :
    (sr2lnkrtTuAsTP11eW b).Safe lim ⟨tgt, μ⟩ ∧ (sr2lnkrtTuAsTP11eW b).val ⟨tgt, μ⟩ = tW := by
  have hv : (v (b + 118) +' v (b + 108)).val ⟨tgt, μ⟩ = ((O + nT : ℕ) : ℤ) := by
    simp [Expr.val, Op.eval, E.c118, E.c108]
  have hw := E.wW
  have hs := E.sW
  refine ⟨sr2lnkrtTuAsTP11_ldS (sr2lnkrtTuAsTP11_opS trivial trivial (by rw [hv]; rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hw))
    (by rw [hv]; exact Nat.cast_nonneg _) (by rw [hv]; exact_mod_cast hs), ?_⟩
  show μ _ = _
  rw [show ((v (b + 118) +' v (b + 108)).val ⟨tgt, μ⟩).toNat = O + nT by rw [hv]; exact Int.toNat_natCast _]
  exact E.mW

theorem sr2lnkrtTuAsTP11_eN (E : Sr2lnkrtTuAsTP11Env lim tgt μ b nT nF WB O nW NO nI tW tN) :
    (sr2lnkrtTuAsTP11eN b).Safe lim ⟨tgt, μ⟩ ∧ (sr2lnkrtTuAsTP11eN b).val ⟨tgt, μ⟩ = tN := by
  have hv : (v (b + 122) +' v (b + 108)).val ⟨tgt, μ⟩ = ((NO + nT : ℕ) : ℤ) := by
    simp [Expr.val, Op.eval, E.c122, E.c108]
  have hw := E.wN
  have hs := E.sN
  refine ⟨sr2lnkrtTuAsTP11_ldS (sr2lnkrtTuAsTP11_opS trivial trivial (by rw [hv]; rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hw))
    (by rw [hv]; exact Nat.cast_nonneg _) (by rw [hv]; exact_mod_cast hs), ?_⟩
  show μ _ = _
  rw [show ((v (b + 122) +' v (b + 108)).val ⟨tgt, μ⟩).toNat = NO + nT by rw [hv]; exact Int.toNat_natCast _]
  exact E.mN

theorem sr2lnkrtTuAsTP11_all (E : Sr2lnkrtTuAsTP11Env lim tgt μ b nT nF WB O nW NO nI tW tN) :
    let s : State := ⟨tgt, μ⟩
    ((sr2lnkrtTuAsTP11eNB b).Safe lim s ∧ (sr2lnkrtTuAsTP11eNB b).val s = ((WB + nW * tW : ℕ) : ℤ)) ∧
    ((sr2lnkrtTuAsTP11eMKT b).Safe lim s ∧ (sr2lnkrtTuAsTP11eMKT b).val s = ((WB + nW * tW + nW * tN : ℕ) : ℤ)) ∧
    ((sr2lnkrtTuAsTP11eMKX b).Safe lim s ∧
      (sr2lnkrtTuAsTP11eMKX b).val s = ((WB + nW * tW + nW * tN + nF * nI : ℕ) : ℤ)) ∧
    ((sr2lnkrtTuAsTP11eINV b).Safe lim s ∧
      (sr2lnkrtTuAsTP11eINV b).val s = ((WB + nW * tW + nW * tN + nF * nI + nF * nI + nI * tW + nI * tW : ℕ) : ℤ)) ∧
    ((v (b + 119) *' sr2lnkrtTuAsTP11eW b).Safe lim s ∧ (v (b + 119) *' sr2lnkrtTuAsTP11eW b).val s = ((nW * tW : ℕ) : ℤ)) ∧
    ((v (b + 119) *' sr2lnkrtTuAsTP11eN b).Safe lim s ∧ (v (b + 119) *' sr2lnkrtTuAsTP11eN b).val s = ((nW * tN : ℕ) : ℤ)) := by
  intro s
  obtain ⟨sW, vW⟩ := sr2lnkrtTuAsTP11_eW E
  obtain ⟨sN, vN⟩ := sr2lnkrtTuAsTP11_eN E
  have vW : (sr2lnkrtTuAsTP11eW b).val s = tW := vW
  have vN : (sr2lnkrtTuAsTP11eN b).val s = tN := vN
  have e1 : (v (b + 119) *' sr2lnkrtTuAsTP11eW b).val s = ((nW * tW : ℕ) : ℤ) := by
    have c : s.loc (b + 119) = (nW : ℤ) := E.c119
    show s.loc (b + 119) * (sr2lnkrtTuAsTP11eW b).val s = _
    rw [c, vW]; push_cast; rfl
  have e2 : (v (b + 119) *' sr2lnkrtTuAsTP11eN b).val s = ((nW * tN : ℕ) : ℤ) := by
    have c : s.loc (b + 119) = (nW : ℤ) := E.c119
    show s.loc (b + 119) * (sr2lnkrtTuAsTP11eN b).val s = _
    rw [c, vN]; push_cast; rfl
  have s1 : (v (b + 119) *' sr2lnkrtTuAsTP11eW b).Safe lim s :=
    sr2lnkrtTuAsTP11_opS trivial sW (by rw [e1]; exact sr2lnkrtTuAsTP11_bd E _ (by omega))
  have s2 : (v (b + 119) *' sr2lnkrtTuAsTP11eN b).Safe lim s :=
    sr2lnkrtTuAsTP11_opS trivial sN (by rw [e2]; exact sr2lnkrtTuAsTP11_bd E _ (by omega))
  have e3 : (sr2lnkrtTuAsTP11eNB b).val s = ((WB + nW * tW : ℕ) : ℤ) := by
    have : (sr2lnkrtTuAsTP11eNB b).val s = s.loc (b + 117) + (v (b + 119) *' sr2lnkrtTuAsTP11eW b).val s := rfl
    rw [this, e1]; simp only [s, E.c117]; push_cast; rfl
  have s3 : (sr2lnkrtTuAsTP11eNB b).Safe lim s :=
    sr2lnkrtTuAsTP11_opS trivial s1 (by show |(sr2lnkrtTuAsTP11eNB b).val s| ≤ lim.word; rw [e3]; exact sr2lnkrtTuAsTP11_bd E _ (by omega))
  have e4 : (sr2lnkrtTuAsTP11eMKT b).val s = ((WB + nW * tW + nW * tN : ℕ) : ℤ) := by
    have : (sr2lnkrtTuAsTP11eMKT b).val s = (sr2lnkrtTuAsTP11eNB b).val s + (v (b + 119) *' sr2lnkrtTuAsTP11eN b).val s := rfl
    rw [this, e3, e2]; push_cast; rfl
  have s4 : (sr2lnkrtTuAsTP11eMKT b).Safe lim s :=
    sr2lnkrtTuAsTP11_opS s3 s2 (by show |(sr2lnkrtTuAsTP11eMKT b).val s| ≤ lim.word; rw [e4]; exact sr2lnkrtTuAsTP11_bd E _ (by omega))
  have f1 : (v (b + 115) *' v (b + 140)).val s = ((nF * nI : ℕ) : ℤ) := by
    simp only [Expr.val, Op.eval, s, E.c115, E.c140]; push_cast; rfl
  have f1s : (v (b + 115) *' v (b + 140)).Safe lim s :=
    sr2lnkrtTuAsTP11_opS trivial trivial (by rw [f1]; exact sr2lnkrtTuAsTP11_bd E _ (by omega))
  have e5 : (sr2lnkrtTuAsTP11eMKX b).val s = ((WB + nW * tW + nW * tN + nF * nI : ℕ) : ℤ) := by
    have : (sr2lnkrtTuAsTP11eMKX b).val s = (sr2lnkrtTuAsTP11eMKT b).val s + (v (b + 115) *' v (b + 140)).val s := rfl
    rw [this, e4, f1]; push_cast; rfl
  have s5 : (sr2lnkrtTuAsTP11eMKX b).Safe lim s :=
    sr2lnkrtTuAsTP11_opS s4 f1s (by show |(sr2lnkrtTuAsTP11eMKX b).val s| ≤ lim.word; rw [e5]; exact sr2lnkrtTuAsTP11_bd E _ (by omega))
  have g1 : (v (b + 140) *' sr2lnkrtTuAsTP11eW b).val s = ((nI * tW : ℕ) : ℤ) := by
    have : (v (b + 140) *' sr2lnkrtTuAsTP11eW b).val s = s.loc (b + 140) * (sr2lnkrtTuAsTP11eW b).val s := rfl
    rw [this, vW]; simp only [s, E.c140]; push_cast; rfl
  have g1s : (v (b + 140) *' sr2lnkrtTuAsTP11eW b).Safe lim s :=
    sr2lnkrtTuAsTP11_opS trivial sW (by rw [g1]; exact sr2lnkrtTuAsTP11_bd E _ (by omega))
  have h1 : (sr2lnkrtTuAsTP11eMKX b +' (v (b + 115) *' v (b + 140))).val s =
      ((WB + nW * tW + nW * tN + nF * nI + nF * nI : ℕ) : ℤ) := by
    have : (sr2lnkrtTuAsTP11eMKX b +' (v (b + 115) *' v (b + 140))).val s =
      (sr2lnkrtTuAsTP11eMKX b).val s + (v (b + 115) *' v (b + 140)).val s := rfl
    rw [this, e5, f1]; push_cast; rfl
  have h1s : (sr2lnkrtTuAsTP11eMKX b +' (v (b + 115) *' v (b + 140))).Safe lim s :=
    sr2lnkrtTuAsTP11_opS s5 f1s (by rw [h1]; exact sr2lnkrtTuAsTP11_bd E _ (by omega))
  have h2 : ((sr2lnkrtTuAsTP11eMKX b +' (v (b + 115) *' v (b + 140))) +' (v (b + 140) *' sr2lnkrtTuAsTP11eW b)).val s =
      ((WB + nW * tW + nW * tN + nF * nI + nF * nI + nI * tW : ℕ) : ℤ) := by
    have : ((sr2lnkrtTuAsTP11eMKX b +' (v (b + 115) *' v (b + 140))) +' (v (b + 140) *' sr2lnkrtTuAsTP11eW b)).val s =
      (sr2lnkrtTuAsTP11eMKX b +' (v (b + 115) *' v (b + 140))).val s + (v (b + 140) *' sr2lnkrtTuAsTP11eW b).val s := rfl
    rw [this, h1, g1]; push_cast; rfl
  have h2s : ((sr2lnkrtTuAsTP11eMKX b +' (v (b + 115) *' v (b + 140))) +' (v (b + 140) *' sr2lnkrtTuAsTP11eW b)).Safe lim s :=
    sr2lnkrtTuAsTP11_opS h1s g1s (by rw [h2]; exact sr2lnkrtTuAsTP11_bd E _ (by omega))
  have h3 : (sr2lnkrtTuAsTP11eINV b).val s =
      ((WB + nW * tW + nW * tN + nF * nI + nF * nI + nI * tW + nI * tW : ℕ) : ℤ) := by
    have : (sr2lnkrtTuAsTP11eINV b).val s =
      ((sr2lnkrtTuAsTP11eMKX b +' (v (b + 115) *' v (b + 140))) +' (v (b + 140) *' sr2lnkrtTuAsTP11eW b)).val s +
        (v (b + 140) *' sr2lnkrtTuAsTP11eW b).val s := rfl
    rw [this, h2, g1]; push_cast; rfl
  exact ⟨⟨s3, e3⟩, ⟨s4, e4⟩, ⟨s5, e5⟩,
    ⟨sr2lnkrtTuAsTP11_opS h2s g1s (by show |(sr2lnkrtTuAsTP11eINV b).val s| ≤ lim.word; rw [h3]; exact sr2lnkrtTuAsTP11_bd E _ le_rfl), h3⟩, ⟨s1, e1⟩, ⟨s2, e2⟩⟩

end Abs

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
# TP11c: the flat argument list of the real stages 14..18 (`ModSr2LayNestedKindRamTuAsTP11c`)

Prefix `sr2lnkrtTuAsTP11`. Agent TP11. `F := Flat PB (drop 14 (TLFL B0 z h hb Q qf))` has length `515 = 5*103`; `F.getD (103 k + (4+s)) 0 = Hvf h off m dv s` for some `off m dv` (slot `s < 99`);
`F.getD (103 k) 0` / `+1` are the `A`/`n` of stage `14+k`. The real values of the 25 dest cells and the 7 header cells are read off in TP11d.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsTP11_flatten_len (m : ℕ) : ∀ LL : List (List ℤ), (∀ l ∈ LL, l.length = m) →
    LL.flatten.length = m * LL.length
  | [], _ => by simp
  | l :: LL, h => by
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [h l (by simp), sr2lnkrtTuAsTP11_flatten_len m LL (fun l' hl' => h l' (by simp [hl']))]
    ring

theorem sr2lnkrtTuAsTP11_flatten_getD (m : ℕ) : ∀ (LL : List (List ℤ)), (∀ l ∈ LL, l.length = m) →
    ∀ k < LL.length, ∀ j < m, LL.flatten.getD (m * k + j) 0 = (LL.getD k []).getD j 0
  | [], _, k, hk, _, _ => by simp at hk
  | l :: LL, h, 0, _, j, hj => by
    simp only [List.flatten_cons, Nat.mul_zero, Nat.zero_add, List.getD_cons_zero]
    exact sr2lnkrtTuAsTP11_getD_append_left _ _ (by rw [h l (by simp)]; exact hj)
  | l :: LL, h, k + 1, hk, j, hj => by
    simp only [List.flatten_cons, List.getD_cons_succ]
    have hl := h l (by simp)
    rw [show m * (k + 1) + j = l.length + (m * k + j) by rw [hl]; ring, sr2lnkrtTuAsTP11_getD_append_right]
    exact sr2lnkrtTuAsTP11_flatten_getD m LL (fun l' hl' => h l' (by simp [hl'])) k (by simpa using hk) j hj

theorem sr2lnkrtTuAsTP11_slot (A n H PB : ℕ) (h : Sr2lnkrtTuHv) (off m dv s : ℕ) (hs : s < 99) :
    (sr2lake3sStArgs A n H PB (sr2lnkrtTuHvL h off m dv)).getD (4 + s) 0 = ((sr2lnkrtTuHvf h off m dv s : ℕ) : ℤ) := by
  have h1 : s < (sr2lnkrtTuHvL h off m dv).length := by rw [sr2lnkrtTuHvL_len]; exact hs
  have := sr2lake3s_frame_getD (A := A) (n := n) (H := H) (PB := PB) h1
  simp only [frame] at this
  rw [this, sr2lnkrtTuHvL_getD h off m dv s hs]

theorem sr2lnkrtTuAsTP11_stlen (A n H PB : ℕ) (h : Sr2lnkrtTuHv) (off m dv : ℕ) :
    (sr2lake3sStArgs A n H PB (sr2lnkrtTuHvL h off m dv)).length = 103 := by
  simp [sr2lake3sStArgs, sr2lnkrtTuHvL_len, sr2lnkrtTuLayK]

/-- The five argument lists of the real stages 14..18. -/
def sr2lnkrtTuAsTP11LL (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) : List (List ℤ) :=
  [sr2lake3sStArgs (sr2lnkrtTuLayDWE B0 z) (z.nE * z.nW) B0 PB (sr2lnkrtTuHvL h 0 0 0),
   sr2lake3sStArgs h.WB (z.nW * z.totW) B0 PB (sr2lnkrtTuHvL h h.O h.nT h.nW),
   sr2lake3sStArgs h.NB (z.nW * z.totN) B0 PB (sr2lnkrtTuHvL h h.NO h.nT h.nW),
   sr2lake3sStArgs (sr2lnkrtTuLayMKX B0 z) z.nMK B0 PB (sr2lnkrtTuHvL h 0 0 0),
   sr2lake3sStArgs (sr2lnkrtTuLayMKT B0 z) z.nMK B0 PB (sr2lnkrtTuHvL h 0 0 0)]

theorem sr2lnkrtTuAsTP11_flat_eq (PB B0 hb : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (Q : Sr2lnkrtTuAsTLFDat) (qf : ℕ → ℕ) :
    sr2lnkrtTuAsTP11Flat PB (List.drop 14 (sr2lnkrtTuAsTLFL B0 z h hb Q qf)) = (sr2lnkrtTuAsTP11LL PB B0 z h).flatten := rfl

theorem sr2lnkrtTuAsTP11_LL_len (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) : ∀ l ∈ sr2lnkrtTuAsTP11LL PB B0 z h, l.length = 103 := by
  intro l hl
  simp only [sr2lnkrtTuAsTP11LL, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl <;> exact sr2lnkrtTuAsTP11_stlen _ _ _ _ _ _ _ _

theorem sr2lnkrtTuAsTP11_F_len (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) :
    (sr2lnkrtTuAsTP11LL PB B0 z h).flatten.length = 515 := by
  rw [sr2lnkrtTuAsTP11_flatten_len 103 _ (sr2lnkrtTuAsTP11_LL_len PB B0 z h)]; rfl

/-- Slots of the header: every flat cell `103 k + 4 + s` is `Hvf h off m dv s` for some `off m dv`. -/
theorem sr2lnkrtTuAsTP11_F_slot (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (k : ℕ) (hk : k < 5) (s : ℕ) (hs : s < 99) :
    ∃ off m dv, (sr2lnkrtTuAsTP11LL PB B0 z h).flatten.getD (103 * k + (4 + s)) 0 = ((sr2lnkrtTuHvf h off m dv s : ℕ) : ℤ) := by
  rw [sr2lnkrtTuAsTP11_flatten_getD 103 _ (sr2lnkrtTuAsTP11_LL_len PB B0 z h) k (by simpa [sr2lnkrtTuAsTP11LL] using hk) (4 + s) (by omega)]
  interval_cases k
  · exact ⟨_, _, _, sr2lnkrtTuAsTP11_slot _ _ _ _ _ _ _ _ _ hs⟩
  · exact ⟨_, _, _, sr2lnkrtTuAsTP11_slot _ _ _ _ _ _ _ _ _ hs⟩
  · exact ⟨_, _, _, sr2lnkrtTuAsTP11_slot _ _ _ _ _ _ _ _ _ hs⟩
  · exact ⟨_, _, _, sr2lnkrtTuAsTP11_slot _ _ _ _ _ _ _ _ _ hs⟩
  · exact ⟨_, _, _, sr2lnkrtTuAsTP11_slot _ _ _ _ _ _ _ _ _ hs⟩

/-- The `A` cell of stage `14+k`. -/
theorem sr2lnkrtTuAsTP11_F_A (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) :
    (sr2lnkrtTuAsTP11LL PB B0 z h).flatten.getD (103 * 2) 0 = (h.NB : ℤ) ∧
    (sr2lnkrtTuAsTP11LL PB B0 z h).flatten.getD (103 * 3) 0 = (sr2lnkrtTuLayMKX B0 z : ℤ) ∧
    (sr2lnkrtTuAsTP11LL PB B0 z h).flatten.getD (103 * 4) 0 = (sr2lnkrtTuLayMKT B0 z : ℤ) := by
  have e := fun k (hk : k < 5) => sr2lnkrtTuAsTP11_flatten_getD 103 _ (sr2lnkrtTuAsTP11_LL_len PB B0 z h) k
    (by simpa [sr2lnkrtTuAsTP11LL] using hk) 0 (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [← Nat.add_zero (103 * 2), e 2 (by omega)]; exact (sr2lake3s_frame_lt).1
  · rw [← Nat.add_zero (103 * 3), e 3 (by omega)]; exact (sr2lake3s_frame_lt).1
  · rw [← Nat.add_zero (103 * 4), e 4 (by omega)]; exact (sr2lake3s_frame_lt).1

/-- The `n` cell of stages 15, 16. -/
theorem sr2lnkrtTuAsTP11_F_n (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) :
    (sr2lnkrtTuAsTP11LL PB B0 z h).flatten.getD (103 * 1 + 1) 0 = ((z.nW * z.totW : ℕ) : ℤ) ∧
    (sr2lnkrtTuAsTP11LL PB B0 z h).flatten.getD (103 * 2 + 1) 0 = ((z.nW * z.totN : ℕ) : ℤ) := by
  have e := fun k (hk : k < 5) => sr2lnkrtTuAsTP11_flatten_getD 103 _ (sr2lnkrtTuAsTP11_LL_len PB B0 z h) k
    (by simpa [sr2lnkrtTuAsTP11LL] using hk) 1 (by omega)
  refine ⟨?_, ?_⟩
  · rw [e 1 (by omega)]; exact (sr2lake3s_frame_lt).2.1
  · rw [e 2 (by omega)]; exact (sr2lake3s_frame_lt).2.1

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
# TP11d: `hfix` of the split front (`ModSr2LayNestedKindRamTuAsTP11d`)

Prefix `sr2lnkrtTuAsTP11`. Agent TP11. `sr2lnkrtTuAsTP11_hfix` is TP9b's `hfix` hypothesis (for every `qf`, with `fl := sr2lnkrtTuAsTP11fl b2`,
`L2 qf := drop 14 (TLFL B0 z h hb Q qf)`, `J2 := Rg b2 (lens)`), under the hypotheses
* `hb2 : 1 ≤ b2` (frame base of stage 14), header facts `h.WB = LayWB ..` etc, `hMK : z.nMK = h.nF * z.nI`, `hW hN` (totals as prefix sums),
* `hT11 hT12`: the `OW`/`ON` prefix-sum tabs are among the tabs of `L1 qf`,
* `hprov`: the frame holds the REAL argument values on `[b2, b2+515)` off the 25 dest cells (the loader's provisional values agree with the real ones there),
* `hEnd : LayEnd ≤ word`, `hEndS : LayEnd ≤ space`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsTP11_PkOk_of (lim : Limits) (tgt μ : ℕ → ℤ) (K0 : List ℕ) :
    ∀ (l : List (ℕ × Expr)) (known : List ℕ),
      (∀ p ∈ l, (∀ x ∈ sr2lnkrtTuAsTDPVars p.2, x ∈ K0) ∧ p.2.Safe lim ⟨tgt, μ⟩ ∧ p.2.val ⟨tgt, μ⟩ = tgt p.1) →
      (∀ x ∈ K0, x ∈ known) → sr2lnkrtTuAsTDPOk lim tgt μ l known
  | [], _, _, _ => trivial
  | (j, e) :: l, known, h, hk => by
    obtain ⟨h1, h2, h3⟩ := h (j, e) (by simp)
    refine ⟨fun x hx => hk x (h1 x hx), h2, h3, ?_⟩
    exact sr2lnkrtTuAsTP11_PkOk_of lim tgt μ K0 l (j :: known) (fun p hp => h p (by simp [hp]))
      (fun x hx => List.mem_cons_of_mem _ (hk x hx))

theorem sr2lnkrtTuAsTP11_F_k1 (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (s j : ℕ) (hj : j = 103 + 4 + s) (hs : s < 99) :
    (sr2lnkrtTuAsTP11LL PB B0 z h).flatten.getD j 0 = ((sr2lnkrtTuHvf h h.O h.nT h.nW s : ℕ) : ℤ) := by
  have e : j = 103 * 1 + (4 + s) := by omega
  rw [e, sr2lnkrtTuAsTP11_flatten_getD 103 _ (sr2lnkrtTuAsTP11_LL_len PB B0 z h) 1 (by simp [sr2lnkrtTuAsTP11LL]) (4 + s) (by omega)]
  exact sr2lnkrtTuAsTP11_slot _ _ _ _ _ _ _ _ _ hs

theorem sr2lnkrtTuAsTP11_F_hv (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (k s j : ℕ) (hk : k < 5) (hs : s < 99)
    (hj : j = 103 * k + (4 + s)) : ∃ off m dv,
    (sr2lnkrtTuAsTP11LL PB B0 z h).flatten.getD j 0 = ((sr2lnkrtTuHvf h off m dv s : ℕ) : ℤ) := by
  subst hj; exact sr2lnkrtTuAsTP11_F_slot PB B0 z h k hk s hs

def sr2lnkrtTuAsTP11K0 (b : ℕ) : List ℕ := [b + 108, b + 115, b + 117, b + 118, b + 119, b + 122, b + 140]

theorem sr2lnkrtTuAsTP11_vars (b : ℕ) :
    (∀ x ∈ sr2lnkrtTuAsTDPVars (sr2lnkrtTuAsTP11eNB b), x ∈ sr2lnkrtTuAsTP11K0 b) ∧
    (∀ x ∈ sr2lnkrtTuAsTDPVars (sr2lnkrtTuAsTP11eMKT b), x ∈ sr2lnkrtTuAsTP11K0 b) ∧
    (∀ x ∈ sr2lnkrtTuAsTDPVars (sr2lnkrtTuAsTP11eMKX b), x ∈ sr2lnkrtTuAsTP11K0 b) ∧
    (∀ x ∈ sr2lnkrtTuAsTDPVars (sr2lnkrtTuAsTP11eINV b), x ∈ sr2lnkrtTuAsTP11K0 b) ∧
    (∀ x ∈ sr2lnkrtTuAsTDPVars (v (b + 119) *' sr2lnkrtTuAsTP11eW b), x ∈ sr2lnkrtTuAsTP11K0 b) ∧
    (∀ x ∈ sr2lnkrtTuAsTDPVars (v (b + 119) *' sr2lnkrtTuAsTP11eN b), x ∈ sr2lnkrtTuAsTP11K0 b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x hx <;>
  simp only [sr2lnkrtTuAsTDPVars, sr2lnkrtTuAsTP11eNB, sr2lnkrtTuAsTP11eMKT, sr2lnkrtTuAsTP11eMKX, sr2lnkrtTuAsTP11eINV,
    sr2lnkrtTuAsTP11eW, sr2lnkrtTuAsTP11eN, List.mem_append, List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
  simp only [sr2lnkrtTuAsTP11K0, List.mem_cons, List.not_mem_nil, or_false] <;> omega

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
# TP11e: `hfix` of the split front, assembled (`ModSr2LayNestedKindRamTuAsTP11e`)

See TP11d's docstring for the hypotheses.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuAsTP11_hfix {lim : Limits} {PB D B0 E1 hb b2 : ℕ} {μ0 : ℕ → ℤ} {z : Sr2lnkrtTuSz} {h : Sr2lnkrtTuHv}
    {Q : Sr2lnkrtTuAsTLFDat} (L1 : (ℕ → ℕ) → List Sr2lnkrtTuChAStg) (tab0 : (ℕ → ℕ) → Sr2lnkrtTuChATab)
    (args : List ℤ) (hb2 : 1 ≤ b2)
    (hWB : h.WB = sr2lnkrtTuLayWB B0 z) (hO : h.O = sr2lnkrtTuLayOW B0) (hnT : h.nT = z.nT) (hnW : h.nW = z.nW)
    (hNO : h.NO = sr2lnkrtTuLayON B0 z) (hnI : h.nI = z.nI) (hNB : h.NB = sr2lnkrtTuLayNB B0 z)
    (hMKT : h.MKT = sr2lnkrtTuLayMKT B0 z) (hMKX : h.MKX = sr2lnkrtTuLayMKX B0 z) (hINV : h.INV = sr2lnkrtTuLayINV B0 z)
    (hMK : z.nMK = h.nF * z.nI)
    (hW : sr2lnkrtTuXpV Q.cr (fun _ => 1) z.nT = z.totW) (hN : sr2lnkrtTuXpV Q.cn (fun _ => 1) z.nT = z.totN)
    (hT11 : ∀ qf, (sr2lnkrtTuLayOW B0, z.nT + 1, sr2lnkrtTuXpV Q.cr (fun _ => 1)) ∈ (L1 qf).map sr2lnkrtTuChACTab)
    (hT12 : ∀ qf, (sr2lnkrtTuLayON B0 z, z.nT + 1, sr2lnkrtTuXpV Q.cn (fun _ => 1)) ∈ (L1 qf).map sr2lnkrtTuChACTab)
    (hEnd : (sr2lnkrtTuLayEnd B0 z : ℤ) ≤ lim.word) (hEndS : sr2lnkrtTuLayEnd B0 z ≤ lim.space)
    (hprov : ∀ qf, ∀ i < 515, b2 + i ∉ (sr2lnkrtTuAsTP11fl b2).map Prod.fst →
      frame args (b2 + i) = (sr2lnkrtTuAsTP11Flat PB (List.drop 14 (sr2lnkrtTuAsTLFL B0 z h hb Q qf))).getD i 0)
    (qf : ℕ → ℕ) (tab : Sr2lnkrtTuChATab) (loc' μ' : ℕ → ℤ) (hloc : ∀ x, x ≠ 0 → loc' x = frame args x)
    (hh : Sr2lnkrtTuChACHolds μ' ((L1 qf).reverse.map sr2lnkrtTuChACTab ++ [tab])) :
    ∃ (tgt : ℕ → ℤ) (known : List ℕ), (∀ x ∈ known, loc' x = tgt x) ∧
      sr2lnkrtTuAsTDPOk lim tgt μ' (sr2lnkrtTuAsTP11fl b2) known ∧
      ∀ loc'' : ℕ → ℤ, (∀ x ∈ (sr2lnkrtTuAsTP11fl b2).map Prod.fst ++ known, loc'' x = tgt x) →
        (∀ i, i ∉ (sr2lnkrtTuAsTP11fl b2).map Prod.fst → loc'' i = loc' i) →
        Sr2lnkrtTuAsGYLocs PB loc'' (List.drop 14 (sr2lnkrtTuAsTLFL B0 z h hb Q qf))
          (sr2lnkrtTuAsTP11Rg b2 ((List.drop 14 (sr2lnkrtTuAsTLFL B0 z h hb Q qf)).map
            fun s => (sr2lake3sStArgs s.A s.n s.H PB s.hv).length)) := by
  set F := (sr2lnkrtTuAsTP11LL PB B0 z h).flatten with hFdef
  have hFlat : sr2lnkrtTuAsTP11Flat PB (List.drop 14 (sr2lnkrtTuAsTLFL B0 z h hb Q qf)) = F := rfl
  have hFlen : F.length = 515 := sr2lnkrtTuAsTP11_F_len PB B0 z h
  let tgt : ℕ → ℤ := fun x => if b2 ≤ x ∧ x < b2 + 515 then F.getD (x - b2) 0 else loc' x
  have tgtAt : ∀ i < 515, tgt (b2 + i) = F.getD i 0 := by
    intro i hi
    simp only [tgt]
    rw [if_pos (by omega), Nat.add_sub_cancel_left]
  have hprov' : ∀ i < 515, b2 + i ∉ (sr2lnkrtTuAsTP11fl b2).map Prod.fst → frame args (b2 + i) = F.getD i 0 :=
    fun i hi hd => by rw [← hFlat]; exact hprov qf i hi hd
  -- layout facts
  have hlay1 : sr2lnkrtTuLayON B0 z + z.nT < sr2lnkrtTuLayEnd B0 z := by
    simp only [sr2lnkrtTuLayEnd, sr2lnkrtTuLayJOF, sr2lnkrtTuLayINV, sr2lnkrtTuLayVOF, sr2lnkrtTuLayRCL, sr2lnkrtTuLayMKX,
      sr2lnkrtTuLayMKT, sr2lnkrtTuLayNB, sr2lnkrtTuLayWB, sr2lnkrtTuLayDWE, sr2lnkrtTuLayCk1, sr2lnkrtTuLayCd,
      sr2lnkrtTuLayCl, sr2lnkrtTuLayCb, sr2lnkrtTuLayCk, sr2lnkrtTuLayCx, sr2lnkrtTuLayREP, sr2lnkrtTuLayOJ,
      sr2lnkrtTuLayON, sr2lnkrtTuLayOW, sr2lnkrtTuLayH] <;> omega
  have hlay2 : sr2lnkrtTuLayOW B0 + z.nT < sr2lnkrtTuLayON B0 z := by
    simp only [sr2lnkrtTuLayON]; omega
  have hINVn : sr2lnkrtTuLayWB B0 z + z.nW * z.totW + z.nW * z.totN + h.nF * z.nI + h.nF * z.nI + z.nI * z.totW + z.nI * z.totW
      = sr2lnkrtTuLayINV B0 z := by
    simp only [sr2lnkrtTuLayINV, sr2lnkrtTuLayVOF, sr2lnkrtTuLayRCL, sr2lnkrtTuLayMKX, sr2lnkrtTuLayMKT, sr2lnkrtTuLayNB, hMK] <;> ring
  have hINVle : sr2lnkrtTuLayINV B0 z ≤ sr2lnkrtTuLayEnd B0 z := by
    simp only [sr2lnkrtTuLayEnd, sr2lnkrtTuLayJOF]; omega
  have hEnd' : (sr2lnkrtTuLayEnd B0 z : ℤ) ≤ lim.word := hEnd
  -- the memory cells
  have hmem : ∀ t, t ∈ (L1 qf).map sr2lnkrtTuChACTab → ∀ i < t.2.1, μ' (t.1 + i) = (t.2.2 i : ℤ) := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht
    exact hh _ (List.mem_append_left _ (List.mem_map.2 ⟨s, List.mem_reverse.2 hs, rfl⟩))
  have mW : μ' (sr2lnkrtTuLayOW B0 + z.nT) = z.totW := by
    have := hmem _ (hT11 qf) z.nT (by simp)
    simp only at this
    rw [this, hW]
  have mN : μ' (sr2lnkrtTuLayON B0 z + z.nT) = z.totN := by
    have := hmem _ (hT12 qf) z.nT (by simp)
    simp only at this
    rw [this, hN]
  -- header cells
  have c108 : tgt (b2 + 108) = (z.nT : ℤ) := by
    rw [tgtAt 108 (by omega), sr2lnkrtTuAsTP11_F_k1 PB B0 z h 1 108 rfl (by omega)]
    show ((h.nT : ℕ) : ℤ) = _; rw [hnT]
  have c115 : tgt (b2 + 115) = (h.nF : ℤ) := by
    rw [tgtAt 115 (by omega), sr2lnkrtTuAsTP11_F_k1 PB B0 z h 8 115 rfl (by omega)]; rfl
  have c117 : tgt (b2 + 117) = (sr2lnkrtTuLayWB B0 z : ℤ) := by
    rw [tgtAt 117 (by omega), sr2lnkrtTuAsTP11_F_k1 PB B0 z h 10 117 rfl (by omega)]
    show ((h.WB : ℕ) : ℤ) = _; rw [hWB]
  have c118 : tgt (b2 + 118) = (sr2lnkrtTuLayOW B0 : ℤ) := by
    rw [tgtAt 118 (by omega), sr2lnkrtTuAsTP11_F_k1 PB B0 z h 11 118 rfl (by omega)]
    show ((h.O : ℕ) : ℤ) = _; rw [hO]
  have c119 : tgt (b2 + 119) = (z.nW : ℤ) := by
    rw [tgtAt 119 (by omega), sr2lnkrtTuAsTP11_F_k1 PB B0 z h 12 119 rfl (by omega)]
    show ((h.nW : ℕ) : ℤ) = _; rw [hnW]
  have c122 : tgt (b2 + 122) = (sr2lnkrtTuLayON B0 z : ℤ) := by
    rw [tgtAt 122 (by omega), sr2lnkrtTuAsTP11_F_k1 PB B0 z h 15 122 rfl (by omega)]
    show ((h.NO : ℕ) : ℤ) = _; rw [hNO]
  have c140 : tgt (b2 + 140) = (z.nI : ℤ) := by
    rw [tgtAt 140 (by omega), sr2lnkrtTuAsTP11_F_k1 PB B0 z h 33 140 rfl (by omega)]
    show ((h.nI : ℕ) : ℤ) = _; rw [hnI]
  have E : Sr2lnkrtTuAsTP11Env lim tgt μ' b2 z.nT h.nF (sr2lnkrtTuLayWB B0 z) (sr2lnkrtTuLayOW B0) z.nW
      (sr2lnkrtTuLayON B0 z) z.nI z.totW z.totN :=
    ⟨c108, c115, c117, c118, c119, c122, c140, mW, mN, by omega, by omega,
      le_trans (by exact_mod_cast (show sr2lnkrtTuLayOW B0 + z.nT ≤ sr2lnkrtTuLayEnd B0 z by omega)) hEnd', le_trans (by exact_mod_cast hlay1.le) hEnd',
      by rw [hINVn]; exact le_trans (by exact_mod_cast hINVle) hEnd'⟩
  obtain ⟨⟨sNB, vNB⟩, ⟨sMKT, vMKT⟩, ⟨sMKX, vMKX⟩, ⟨sINV, vINV⟩, ⟨sWW, vWW⟩, ⟨sWN, vWN⟩⟩ := sr2lnkrtTuAsTP11_all E
  obtain ⟨xNB, xMKT, xMKX, xINV, xWW, xWN⟩ := sr2lnkrtTuAsTP11_vars b2
  -- values of the dest cells
  have hNBn : h.NB = sr2lnkrtTuLayWB B0 z + z.nW * z.totW := by rw [hNB]; rfl
  have hMKTn : h.MKT = sr2lnkrtTuLayWB B0 z + z.nW * z.totW + z.nW * z.totN := by rw [hMKT]; rfl
  have hMKXn : h.MKX = sr2lnkrtTuLayWB B0 z + z.nW * z.totW + z.nW * z.totN + h.nF * z.nI := by
    rw [hMKX, ← hMK]; rfl
  have hINVn' : h.INV = sr2lnkrtTuLayWB B0 z + z.nW * z.totW + z.nW * z.totN + h.nF * z.nI + h.nF * z.nI + z.nI * z.totW + z.nI * z.totW := by
    rw [hINV, hINVn]
  have gNB : ∀ k < 5, tgt (b2 + 103 * k + 18) = ((sr2lnkrtTuLayWB B0 z + z.nW * z.totW : ℕ) : ℤ) := by
    intro k hk
    obtain ⟨off, m, dv, e⟩ := sr2lnkrtTuAsTP11_F_hv PB B0 z h k 14 (103 * k + 18) hk (by omega) (by omega)
    rw [show b2 + 103 * k + 18 = b2 + (103 * k + 18) by omega, tgtAt _ (by omega), e]
    show ((h.NB : ℕ) : ℤ) = _; rw [hNBn]
  have gINV : ∀ k < 5, tgt (b2 + 103 * k + 23) = ((sr2lnkrtTuLayWB B0 z + z.nW * z.totW + z.nW * z.totN + h.nF * z.nI + h.nF * z.nI + z.nI * z.totW + z.nI * z.totW : ℕ) : ℤ) := by
    intro k hk
    obtain ⟨off, m, dv, e⟩ := sr2lnkrtTuAsTP11_F_hv PB B0 z h k 19 (103 * k + 23) hk (by omega) (by omega)
    rw [show b2 + 103 * k + 23 = b2 + (103 * k + 23) by omega, tgtAt _ (by omega), e]
    show ((h.INV : ℕ) : ℤ) = _; rw [hINVn']
  have gMKT : ∀ k < 5, tgt (b2 + 103 * k + 35) = ((sr2lnkrtTuLayWB B0 z + z.nW * z.totW + z.nW * z.totN : ℕ) : ℤ) := by
    intro k hk
    obtain ⟨off, m, dv, e⟩ := sr2lnkrtTuAsTP11_F_hv PB B0 z h k 31 (103 * k + 35) hk (by omega) (by omega)
    rw [show b2 + 103 * k + 35 = b2 + (103 * k + 35) by omega, tgtAt _ (by omega), e]
    show ((h.MKT : ℕ) : ℤ) = _; rw [hMKTn]
  have gMKX : ∀ k < 5, tgt (b2 + 103 * k + 36) = ((sr2lnkrtTuLayWB B0 z + z.nW * z.totW + z.nW * z.totN + h.nF * z.nI : ℕ) : ℤ) := by
    intro k hk
    obtain ⟨off, m, dv, e⟩ := sr2lnkrtTuAsTP11_F_hv PB B0 z h k 32 (103 * k + 36) hk (by omega) (by omega)
    rw [show b2 + 103 * k + 36 = b2 + (103 * k + 36) by omega, tgtAt _ (by omega), e]
    show ((h.MKX : ℕ) : ℤ) = _; rw [hMKXn]
  obtain ⟨fA2, fA3, fA4⟩ := sr2lnkrtTuAsTP11_F_A PB B0 z h
  obtain ⟨fn1, fn2⟩ := sr2lnkrtTuAsTP11_F_n PB B0 z h
  have t104 : tgt (b2 + 104) = ((z.nW * z.totW : ℕ) : ℤ) := by rw [tgtAt 104 (by omega)]; exact fn1
  have t207 : tgt (b2 + 207) = ((z.nW * z.totN : ℕ) : ℤ) := by rw [tgtAt 207 (by omega)]; exact fn2
  have t206 : tgt (b2 + 206) = ((sr2lnkrtTuLayWB B0 z + z.nW * z.totW : ℕ) : ℤ) := by
    rw [tgtAt 206 (by omega), fA2, hNBn]
  have t309 : tgt (b2 + 309) = ((sr2lnkrtTuLayWB B0 z + z.nW * z.totW + z.nW * z.totN + h.nF * z.nI : ℕ) : ℤ) := by
    rw [tgtAt 309 (by omega), fA3]; show ((sr2lnkrtTuLayMKT B0 z + z.nMK : ℕ) : ℤ) = _; rw [hMK]; rfl
  have t412 : tgt (b2 + 412) = ((sr2lnkrtTuLayWB B0 z + z.nW * z.totW + z.nW * z.totN : ℕ) : ℤ) := by
    rw [tgtAt 412 (by omega), fA4]; rfl
  refine ⟨tgt, sr2lnkrtTuAsTP11K0 b2, ?_, ?_, ?_⟩
  · intro x hx
    simp only [sr2lnkrtTuAsTP11K0, List.mem_cons, List.not_mem_nil, or_false] at hx
    have hx0 : x ≠ 0 := by omega
    have hd : ∀ i, x = b2 + i → i < 515 → b2 + i ∉ (sr2lnkrtTuAsTP11fl b2).map Prod.fst → loc' x = tgt x := by
      intro i hxi hi hnd
      rw [hxi, hloc _ (by omega), hprov' i hi hnd, tgtAt i hi]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact hd _ rfl (by omega) (by
      simp only [sr2lnkrtTuAsTP11fl, sr2lnkrtTuAsTP11Four, List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false]
      omega)
  · refine sr2lnkrtTuAsTP11_PkOk_of lim tgt μ' _ _ _ ?_ (fun x hx => hx)
    intro p hp
    have four : ∀ k < 5, p ∈ sr2lnkrtTuAsTP11Four b2 k → (∀ x ∈ sr2lnkrtTuAsTDPVars p.2, x ∈ sr2lnkrtTuAsTP11K0 b2) ∧
        p.2.Safe lim ⟨tgt, μ'⟩ ∧ p.2.val ⟨tgt, μ'⟩ = tgt p.1 := by
      intro k hk hpk
      simp only [sr2lnkrtTuAsTP11Four, List.mem_cons, List.not_mem_nil, or_false] at hpk
      rcases hpk with rfl | rfl | rfl | rfl
      · exact ⟨xNB, sNB, by rw [vNB, gNB k hk]⟩
      · exact ⟨xINV, sINV, by rw [vINV, gINV k hk]⟩
      · exact ⟨xMKT, sMKT, by rw [vMKT, gMKT k hk]⟩
      · exact ⟨xMKX, sMKX, by rw [vMKX, gMKX k hk]⟩
    simp only [sr2lnkrtTuAsTP11fl, List.mem_append] at hp
    rcases hp with (((((hp | hp) | hp) | hp) | hp) | hp)
    · exact four 0 (by omega) hp
    · exact four 1 (by omega) hp
    · exact four 2 (by omega) hp
    · exact four 3 (by omega) hp
    · exact four 4 (by omega) hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact ⟨xWW, sWW, by rw [vWW, t104]⟩
      · exact ⟨xWN, sWN, by rw [vWN, t207]⟩
      · exact ⟨xNB, sNB, by rw [vNB, t206]⟩
      · exact ⟨xMKX, sMKX, by rw [vMKX, t309]⟩
      · exact ⟨xMKT, sMKT, by rw [vMKT, t412]⟩
  · intro loc'' h1 h2
    refine sr2lnkrtTuAsTP11_locs_of_flat PB loc'' _ b2 hb2 fun i hi => ?_
    rw [hFlat] at hi ⊢
    rw [hFlen] at hi
    by_cases hd : b2 + i ∈ (sr2lnkrtTuAsTP11fl b2).map Prod.fst
    · rw [h1 _ (List.mem_append_left _ hd), tgtAt i hi]
    · rw [h2 _ hd, hloc _ (by omega), hprov' i hi hd]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# TP14c: front definitions and the stage-data structure (`ModSr2LayNestedKindRamTuAsTP14c`)

Prefix `sr2lnkrtTuAsTP14`. Agent TP14.
`Sr2lnkrtTuAsTP14Stg`: the stage hypotheses of GX11 (`CD hcx .. hsJ`) for a size record `zz` and layout end `EE` (instantiated at `z0, E1` and at `z, E`).
`sr2lnkrtTuAsTP14FBody`: the primed pF body.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

structure Sr2lnkrtTuAsTP14Stg (lim : Limits) (S Zb PB D B0 EE : ℕ) (μ0 : ℕ → ℤ) (zz : Sr2lnkrtTuSz)
    (P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat)
    (sp : Sr2lnkrtTuAsHSpec) (Λ : Sr2lnkrexrL) (ks : ℕ → ℕ) : Type where
  CD : ∀ qf, sr2lnkrtTuAsTFBV zz tau qf → Sr2lnkrtTuAsTLFColD PB B0 EE μ0 (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) Zb zz.nT zz.nE qf
  hcx : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) zz.nT Λ ks
      sp.fx.bx (Q.xv qf) Q.tX (CD qf hv).af (CD qf hv).a1f
  hck : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) zz.nT Λ ks
      sp.fx.bk (Q.κv qf) Q.tK (CD qf hv).af (CD qf hv).a1f
  hcb : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) zz.nT Λ ks
      sp.fx.bb (Q.bv qf) Q.tB (CD qf hv).af (CD qf hv).a1f
  hcl : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) zz.nT Λ ks
      sp.fx.bl (Q.lv qf) Q.tL (CD qf hv).af (CD qf hv).a1f
  hc1 : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), Sr2lnkrtTuAsTLFHcol lim PB D B0 S Zb (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) zz.nT Λ ks
      sp.fx.bk1 (Q.k1 qf) Q.tK1 (CD qf hv).af (CD qf hv).a1f
  hxZ : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ τ, Q.xv qf τ ≤ Zb
  hκZ : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ τ, Q.κv qf τ ≤ Zb
  hbZ : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ τ, Q.bv qf τ ≤ Zb
  hlZ : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ τ, Q.lv qf τ ≤ Zb
  h1Z : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ τ, Q.k1 qf τ ≤ Zb
  VR : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ
  VN : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ
  VJ : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ
  hVR : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ i < zz.nT, VR qf i 0 0 = Q.cr i
  hVN : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ i < zz.nT, VN qf i 0 0 = Q.cn i
  hVJ : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ i < zz.nT, VJ qf i 0 0 = Q.cj i
  hbR : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ μ, Sr2lnkrtTuExt PB D B0 EE μ0 μ → ∀ done, (∀ t ∈ (sr2lnkrtTuAsTLFIPre B0 zz Q qf 9), t ∈ done) →
      Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D (sr2lnkrtTuChACR B0 zz) zz.nT B0 sr2lnkrtTuLayK
        (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuChAID B0 zz) zz.nT 1) μ zz.nT 1
        (fun c => c) (fun τ => [Q.xv qf τ, Q.κv qf τ, Q.bv qf τ, Q.lv qf τ, sr2lnkrtTuLayDWE B0 zz + qf τ * zz.nW, Q.k1 qf τ])
        fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν sp.fx.cr env (VR qf τ ρ f) Q.tR
  hbN : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ μ, Sr2lnkrtTuExt PB D B0 EE μ0 μ → ∀ done, (∀ t ∈ (sr2lnkrtTuAsTLFIPre B0 zz Q qf 10), t ∈ done) →
      Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D (sr2lnkrtTuChACN B0 zz) zz.nT B0 sr2lnkrtTuLayK
        (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuChAID B0 zz) zz.nT 1) μ zz.nT 1
        (fun c => c) (fun τ => [Q.xv qf τ, Q.κv qf τ, Q.bv qf τ, Q.lv qf τ, sr2lnkrtTuLayDWE B0 zz + qf τ * zz.nW, Q.k1 qf τ])
        fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν sp.fx.cn env (VN qf τ ρ f) Q.tN
  hbJ : ∀ qf (hv : sr2lnkrtTuAsTFBV zz tau qf), ∀ μ, Sr2lnkrtTuExt PB D B0 EE μ0 μ → ∀ done, (∀ t ∈ (sr2lnkrtTuAsTLFIPre B0 zz Q qf 11), t ∈ done) →
      Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D (sr2lnkrtTuChACJ B0 zz) zz.nT B0 sr2lnkrtTuLayK
        (sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 zz P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuChAID B0 zz) zz.nT 1) μ zz.nT 1
        (fun c => c) (fun τ => [Q.xv qf τ, Q.κv qf τ, Q.bv qf τ, Q.lv qf τ, sr2lnkrtTuLayDWE B0 zz + qf τ * zz.nW, Q.k1 qf τ])
        fun ν τ ρ f env => Sr2lnkrexG lim.word lim.space PB D ν sp.fx.cj env (VJ qf τ ρ f) Q.tJ
  hcrZ : ∀ j, Q.cr j ≤ Zb
  hcnZ : ∀ j, Q.cn j ≤ Zb
  hcjZ : ∀ j, Q.cj j ≤ Zb
  hsR : sr2lnkrtTuXpV Q.cr (fun _ => 1) (zz.nT + 1) ≤ Zb
  hsN : sr2lnkrtTuXpV Q.cn (fun _ => 1) (zz.nT + 1) ≤ Zb
  hsJ : sr2lnkrtTuXpV Q.cj (fun _ => 1) (zz.nT + 1) ≤ Zb

def sr2lnkrtTuAsTP14Lp1 (B0 : ℕ) (z : Sr2lnkrtTuSz) (h0 : Sr2lnkrtTuHv) (hb : ℕ) (Q : Sr2lnkrtTuAsTLFDat) :
    List Sr2lnkrtTuChAStg := sr2lnkrtTuAsTP10L1 B0 z h0 hb Q (fun _ => 0)

def sr2lnkrtTuAsTP14Lp2 (B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (hb : ℕ) (Q : Sr2lnkrtTuAsTLFDat) :
    List Sr2lnkrtTuChAStg := sr2lnkrtTuAsTP10L2 B0 z h hb Q (fun _ => 0)

/-- Start of the second block of stage arguments in the frame. -/
def sr2lnkrtTuAsTP14b2 (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h0 : Sr2lnkrtTuHv) (hb : ℕ) (Q : Sr2lnkrtTuAsTLFDat) : ℕ :=
  1 + 5 + (sr2lnkrtTuAsTP10lens PB (sr2lnkrtTuAsTP14Lp1 B0 z h0 hb Q)).sum

/-- **The primed `pF` body.** -/
def sr2lnkrtTuAsTP14FBody (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h0 h : Sr2lnkrtTuHv) (hb : ℕ) (Q : Sr2lnkrtTuAsTLFDat) : Stmt :=
  sr2lnkrtTuAsTDCall hb (List.range' 1 5) ;;
    sr2lnkrtTuAsGYStmt (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTP11fl (sr2lnkrtTuAsTP14b2 PB B0 z h0 hb Q)) ;;
      sr2lnkrtTuAsGYStmt (.set 0 (k 0)) (sr2lnkrtTuAsTP14Lp2 B0 z h hb Q)
        (sr2lnkrtTuAsTP11Rg (sr2lnkrtTuAsTP14b2 PB B0 z h0 hb Q) (sr2lnkrtTuAsTP10lens PB (sr2lnkrtTuAsTP14Lp2 B0 z h hb Q))))
      (sr2lnkrtTuAsTP14Lp1 B0 z h0 hb Q) (sr2lnkrtTuAsTP10Rg (1 + 5) (sr2lnkrtTuAsTP10lens PB (sr2lnkrtTuAsTP14Lp1 B0 z h0 hb Q)))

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
# TP10b: `FNum` and `Ctx` weakening to the provisional record `z0` (`ModSr2LayNestedKindRamTuAsTP10b`)

Prefix `sr2lnkrtTuAsTP10`. Agent TP10.
`sr2lnkrtTuAsTP10_ChAE_le : ChAE B0 (z0 z) ≤ ChAE B0 z`; `sr2lnkrtTuAsTP10_fnum : FNum .. z → FNum .. (z0 z)`;
`sr2lnkrtTuAsTP10_ctx : E1 ≤ E → Ctx .. E .. (GXHx (LayHv B0 z ..) ex) → Ctx .. E1 .. (GXHx (LayHv B0 (z0 z) ..) ex)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsTP10_ChAE_le (B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z) ≤ sr2lnkrtTuChAE B0 z := by
  simp only [sr2lnkrtTuChAE, sr2lnkrtTuLayDWE, sr2lnkrtTuLayCd, sr2lnkrtTuLayCl, sr2lnkrtTuLayCb, sr2lnkrtTuLayCk,
    sr2lnkrtTuLayCx, sr2lnkrtTuLayCk1, sr2lnkrtTuLayWB, sr2lnkrtTuLayNB, sr2lnkrtTuLayMKX, sr2lnkrtTuLayMKT,
    sr2lnkrtTuLayRCL, sr2lnkrtTuLayVOF, sr2lnkrtTuLayJOF, sr2lnkrtTuLayINV, sr2lnkrtTuLayEnd,
    sr2lnkrtTuChAID, sr2lnkrtTuChAONES, sr2lnkrtTuChACJ, sr2lnkrtTuChACN, sr2lnkrtTuChACR, sr2lnkrtTuAsTP10z0,
    sr2lnkrtTuLayREP, sr2lnkrtTuLayOJ, sr2lnkrtTuLayON, sr2lnkrtTuLayOW, sr2lnkrtTuLayH, sr2lnkrtTuLayK,
    Nat.mul_zero]
  omega

theorem sr2lnkrtTuAsTP10_fnum {W : ℤ} {S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D : ℕ}
    {z : Sr2lnkrtTuSz} {Ds : List Sr2lnkrexE}
    (N : Sr2lnkrtTuFNum W S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds) :
    Sr2lnkrtTuFNum W S Zb B0 P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D (sr2lnkrtTuAsTP10z0 z) Ds :=
  { N with
    hEPB := le_trans (sr2lnkrtTuAsTP10_ChAE_le B0 z) N.hEPB
    aE := le_trans (sr2lnkrtTuAsTP10_ChAE_le B0 z) N.aE
    zW := Nat.zero_le _
    zN := Nat.zero_le _
    zJ := Nat.zero_le _
    zWW := by simp [sr2lnkrtTuAsTP10z0]
    zWN := by simp [sr2lnkrtTuAsTP10z0] }

theorem sr2lnkrtTuAsTP10_ctx {Λ : Sr2lnkrexrL} {W : ℤ} {S PB D B0 E E1 : ℕ} {μ0 : ℕ → ℤ} {ks dg : ℕ → ℕ} {Dm : ℕ}
    {z : Sr2lnkrtTuSz} {P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ} (ex : ℕ → ℕ)
    (hEE : E1 ≤ E) (hB : B0 ≤ E1)
    (C : Sr2lnkrtTuCtx Λ W S PB D B0 E μ0
      (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) ks dg Dm) :
    Sr2lnkrtTuCtx Λ W S PB D B0 E1 μ0
      (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) ks dg Dm :=
  ⟨C.R, C.F, C.hnB, C.extR.imp (le_trans hEE) id,
    C.extF.imp (le_trans hEE) id, C.lP, C.lt, C.lK, hB, le_trans hEE C.EPB⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# TP14d: the front `Meets` of the primed `pF` (`ModSr2LayNestedKindRamTuAsTP14d`)

Prefix `sr2lnkrtTuAsTP14`. Agent TP14. `sr2lnkrtTuAsTP14_front`: `Meets lim Pg (hb + 61) d args μ0 T Post` for the primed body `TP14FBody`, from the GX11 hypotheses at `z` (stage data `R1`, `h15..h19`),
the stage data at `z0, E1` (`R0`), `hprov`, and `FrOk args`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

/-- inverse of `GX_ctx_ex` -/
theorem sr2lnkrtTuAsTP14_ctx_inv {Λ : Sr2lnkrexrL} {W : ℤ} {S PB D B0 E : ℕ} {μ0 : ℕ → ℤ} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ}
    {Dm : ℕ} (ex : ℕ → ℕ) (C : Sr2lnkrtTuCtx Λ W S PB D B0 E μ0 (sr2lnkrtTuAsGXHx h ex) ks dg Dm) :
    Sr2lnkrtTuCtx Λ W S PB D B0 E μ0 h ks dg Dm :=
  ⟨C.R, C.F, C.hnB, C.extR, C.extF, C.lP, C.lt, C.lK, C.BE, C.EPB⟩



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
# TP14e: `TP14FBody = TP15FBody` (`ModSr2LayNestedKindRamTuAsTP14e`)

Prefix `sr2lnkrtTuAsTP14`. Agent TP14.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsTP14_lens1 (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h0 : Sr2lnkrtTuHv) (hb : ℕ) (Q : Sr2lnkrtTuAsTLFDat) :
    sr2lnkrtTuAsTP10lens PB (sr2lnkrtTuAsTP14Lp1 B0 z h0 hb Q) = List.replicate 11 103 ++ [7, 7, 7] := by
  simp [sr2lnkrtTuAsTP10lens, sr2lnkrtTuAsTP14Lp1, sr2lnkrtTuAsTP10L1, sr2lnkrtTuAsTLFL, sr2lake3sStArgs,
    sr2lnkrtTuAsTLFsId, sr2lnkrtTuAsTLFsOnes, sr2lnkrtTuAsTLFsCol, sr2lnkrtTuAsTLFsCd, sr2lnkrtTuAsTLFsSix,
    sr2lnkrtTuAsTLFsPk, sr2lnkrtTuHvL_len, sr2lnkrtTuLayK, List.replicate]

theorem sr2lnkrtTuAsTP14_lens2 (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (hb : ℕ) (Q : Sr2lnkrtTuAsTLFDat) :
    sr2lnkrtTuAsTP10lens PB (sr2lnkrtTuAsTP14Lp2 B0 z h hb Q) = List.replicate 5 103 := by
  simp [sr2lnkrtTuAsTP10lens, sr2lnkrtTuAsTP14Lp2, sr2lnkrtTuAsTP10L2, sr2lnkrtTuAsTLFL, sr2lake3sStArgs,
    sr2lnkrtTuAsTLFsDwe, sr2lnkrtTuAsTLFsWb, sr2lnkrtTuAsTLFsNb, sr2lnkrtTuAsTLFsMkx, sr2lnkrtTuAsTLFsMkt,
    sr2lnkrtTuHvL_len, sr2lnkrtTuLayK, List.replicate]

theorem sr2lnkrtTuAsTP14_FBody_eq (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h0 h : Sr2lnkrtTuHv) (hb : ℕ) (Q : Sr2lnkrtTuAsTLFDat) :
    sr2lnkrtTuAsTP14FBody PB B0 z h0 h hb Q = sr2lnkrtTuAsTP15FBody hb := by
  have e1 := sr2lnkrtTuAsTP14_lens1 PB B0 z h0 hb Q
  have e2 := sr2lnkrtTuAsTP14_lens2 PB B0 z h hb Q
  have hb2 : sr2lnkrtTuAsTP14b2 PB B0 z h0 hb Q = 1160 := by
    unfold sr2lnkrtTuAsTP14b2; rw [e1]; simp
  have p1 := (sr2lnkrtTuAsTP15_Lp_p hb B0 z h0 Q (fun _ => 0)).1
  have p2 := (sr2lnkrtTuAsTP15_Lp_p hb B0 z h Q (fun _ => 0)).2
  unfold sr2lnkrtTuAsTP14FBody sr2lnkrtTuAsTP15FBody
  rw [hb2, e1, e2]
  rw [sr2lnkrtTuAsTP9_GYStmt_congr _ (sr2lnkrtTuAsTP14Lp1 B0 z h0 hb Q) (sr2lnkrtTuAsTP15Lp hb 0 14) _ p1,
    sr2lnkrtTuAsTP9_GYStmt_congr (.set 0 (k 0)) (sr2lnkrtTuAsTP14Lp2 B0 z h hb Q) (sr2lnkrtTuAsTP15Lp hb 14 5) _ p2]
  simp [sr2lnkrtTuAsTP10Rg, sr2lnkrtTuAsTP11Rg]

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
EN1 copy of the corresponding GX14b file with log-time row/pool encodings (EN1d-f stage lemmas); new hyps hWR (row) / hWA (pool).

# GX14 (part b): the TP chain-B RCL stage at the `ex`-header with the runtime `Lam` table (`sr2lnkrtTuAsENGB9Rcl_meets`)

`sr2lnkrtTuAsGL3Rcl_meets` with the TP row `sr2lnkrtTuAsENB9Row` and the TP row rule `sr2lnkrtTuAsENB7_pfq` (hypotheses `hBq hBn hBP hW16 hWR`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

set_option linter.unusedTactic false

set_option maxHeartbeats 8000000 in
/-- **The RCL stage at the instance.** -/
theorem sr2lnkrtTuAsENGB9Rcl_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {Λ : Sr2lnkrexrL} {PB B0 E : ℕ} {μ0 μ : ℕ → ℤ} {z : Sr2lnkrtTuSz} {h : Sr2lnkrtTuHv}
    {P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ}
    (hh : h = sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) (ex : ℕ → ℕ)
    {ks dg : ℕ → ℕ} {Dm : ℕ} (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    {off noff pj cr cn cj : ℕ → ℕ} {qf xv κv bv lv dw k1 : ℕ → ℕ} {mkT mkX : ℕ → ℕ → ℕ}
    {wd nd : ℕ → ℕ → ℕ → ℕ → ℕ}
    (Po : Sr2lnkrtTuChAPost PB D B0 E μ0 μ h z off noff pj qf xv κv bv lv dw k1 mkT mkX wd nd cr cn cj)
    {Tab Meta : List ℕ} {FV FT : Sr2lnkrexrF} {J Wm Rm M wm wmV nb : ℕ} {c2 : ℕ → ℕ}
    (R : Sr2lnkrtTuChB7I lim.word lim.space Λ FV FT Tab Meta h ks off h.nT h.nI J Dm Wm Rm M wm wmV
      (sr2lnkrtTuChB8Fl h.nI mkX) (sr2lnkrtTuChB8Cl h.nT xv) (sr2lnkrtTuChB8Cl h.nT κv)
      (sr2lnkrtTuChB8Cl h.nT bv) (sr2lnkrtTuChB8Cl h.nT lv) wd c2)
    (lamx : ℕ → ℕ) {T1 : ℕ} (hmkT : ∀ i < h.nF * h.nI, sr2lnkrtTuChB8Fl h.nI mkT i ≤ T1)
    (hLamT : ∀ i, lamx i ≤ T1) (hbig2 : h.MKT + h.nF * h.nI + 2 * T1 + 2 * h.nTg + h.nF + 2 * h.nI + 10 ≤ M)
    (hT1M : T1 ≤ M) (hLBM : max (ex 37) h.MKT + h.nF * h.nI + 2 * T1 + 2 * h.nTg + h.nF + 2 * h.nI + 10 ≤ M)
    (hLS : ex 37 + h.nTg ≤ lim.space)
    (hLK : Sr2lnkrtTuKeep PB D (sr2lnkrtTuLayRCL B0 z) (h.nI * off h.nT) B0 sr2lnkrtTuLayK (ex 37) h.nTg)
    (hLμ : ∀ i < h.nTg, μ (ex 37 + i) = (lamx i : ℤ))
    (hrclW : ∀ τ < h.nT, ∀ ρ < off (τ + 1) - off τ, ∀ f < h.nI,
      ((sr2lnkrtTuChB8Cl h.nT bv τ * sr2lnkrtTuChB8ClN (h.nF * h.nI) (sr2lnkrtTuChB8Fl h.nI mkT)
          (sr2lnkrtTuChB8Cl h.nT κv τ * h.nI + f) +
        (1 - sr2lnkrtTuChB8Cl h.nT bv τ) * lamx (sr2lnkrtTuChB8Cl h.nT xv τ) +
        h.PA * sr2lnkrtTuChB7RvC Λ FV FT Tab Meta h ks dg (sr2lnkrtTuChB8Fl h.nI mkX)
          (sr2lnkrtTuChB8Cl h.nT xv) (sr2lnkrtTuChB8Cl h.nT κv) (sr2lnkrtTuChB8Cl h.nT bv) wd c2 off h.nT h.nI
          τ ρ f : ℕ) : ℤ) ≤ lim.word)
    (hMK : z.nMK = nF * z.nI)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsGLRclE (sr2lnkrtTuAsENB9Row Λ FV FT Tab Meta))))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hnb : h.nI * off h.nT ≤ nb)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsGLRclE (sr2lnkrtTuAsENB9Row Λ FV FT Tab Meta)))) ≤ D)
    (hd : d + 2 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI s : ℕ) : ℤ) ≤ lim.word)
    {BB : ℕ} (hBq : ∀ τ < h.nT, off (τ + 1) - off τ ≤ BB) (hBn : h.nR ≤ BB) (hBP : h.PV ≤ BB)
    (hW16 : 16 * (BB + BB + 2) ≤ M) (hWR : 16 * (Wm + 2 ^ wmV + 2) ≤ M)
    (hW : ((lim.space + 16 * (2 * nb + h.nT + 8) : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d (sr2lake3sStArgs (sr2lnkrtTuLayRCL B0 z) (h.nI * off h.nT) B0 PB (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI)) μ
      (sr2lnkrtTuKT sr2lnkrtTuLayK (h.nI * off h.nT) (sr2lnkrtTuBqT sr2lnkrtTuLayK nb h.nT
        (130 + (130 + (130 + (130 + (400 +
          (15 + sr2lnkrtTuAsENB7Tw Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV BB + 20) + 20) + 15) + 15) + 15) + 15)))
      (sr2lnkrtTuKPost PB D (sr2lnkrtTuLayRCL B0 z) (h.nI * off h.nT) B0 (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI)
        (sr2lnkrtTuBqSVal off h.nT h.nI fun τ ρ f =>
          sr2lnkrtTuChB8Cl h.nT bv τ * sr2lnkrtTuChB8ClN (h.nF * h.nI) (sr2lnkrtTuChB8Fl h.nI mkT)
            (sr2lnkrtTuChB8Cl h.nT κv τ * h.nI + f) +
          (1 - sr2lnkrtTuChB8Cl h.nT bv τ) * lamx (sr2lnkrtTuChB8Cl h.nT xv τ) +
          h.PA * sr2lnkrtTuChB7RvC Λ FV FT Tab Meta h ks dg (sr2lnkrtTuChB8Fl h.nI mkX)
            (sr2lnkrtTuChB8Cl h.nT xv) (sr2lnkrtTuChB8Cl h.nT κv) (sr2lnkrtTuChB8Cl h.nT bv) wd c2 off h.nT h.nI
            τ ρ f) μ) := by
  subst hh
  have hx := Po.ext
  have lay := sr2lnkrtTuLay_mono B0 z
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩ := lay
  have hE := Po.lay.1
  rw [sr2lnkrtTuChAE_eq] at hE
  have hoffE : off z.nT = z.totW := Po.offEnd
  have eCk : sr2lnkrtTuLayCk B0 z = sr2lnkrtTuLayCx B0 z + z.nT := rfl
  have eCb : sr2lnkrtTuLayCb B0 z = sr2lnkrtTuLayCk B0 z + z.nT := rfl
  have eCl : sr2lnkrtTuLayCl B0 z = sr2lnkrtTuLayCb B0 z + z.nT := rfl
  have eCd : sr2lnkrtTuLayCd B0 z = sr2lnkrtTuLayCl B0 z + z.nT := rfl
  have eCk1 : sr2lnkrtTuLayCk1 B0 z = sr2lnkrtTuLayCd B0 z + z.nT := rfl
  have eRCL : sr2lnkrtTuLayRCL B0 z = sr2lnkrtTuLayMKX B0 z + z.nMK := rfl
  have hEP := C.EPB
  have hB0 := C.BE
  have hAE : sr2lnkrtTuLayRCL B0 z + z.nI * off z.nT ≤ E := by rw [hoffE]; omega
  have pk := sr2lnkrtTuChB8_pack (P := P0) (t := t) (Kc := Kc) (FR := FR) (nF := nF) (nB := nB) (PV := PV) (PA := PA) (SL := SL) (AO := AO) (nPv := nPv) (EDGE := EDGE) (POOL := POOL) (numR := numR) C hsp (A := sr2lnkrtTuLayRCL B0 z) (n := z.nI * off z.nT) le_rfl hAE hMK Po R
  have R'x := sr2lnkrtTuAsGX_b7i_ex R ex
  have hw := sr2lnkrtTuAsENB7_pfq (h := sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGX_ctx_ex C ex) hx (H := B0) (A := sr2lnkrtTuLayRCL B0 z) (n := z.nI * off z.nT)
    (offA := sr2lnkrtTuLayOW B0) (m := z.nT) (dv := z.nI) (by omega)
    (by rw [hoffE]; omega) R'x pk.B pk.hOS pk.hOK pk.hOμ pk.hMXS pk.hMXK pk.hMXμ hBq hBn hBP hW16 hWR
  have hMW := R.MW
  have hbC : ∀ τ, sr2lnkrtTuChB8Cl z.nT bv τ ≤ 1 := by
    intro τ; unfold sr2lnkrtTuChB8Cl; split_ifs with h1
    · simpa [sr2lnkrtTuChB8Cl, h1, sr2lnkrtTuLayHv] using R.hbb τ h1
    · omega
  have hmk : ∀ i, sr2lnkrtTuChB8ClN (nF * z.nI) (sr2lnkrtTuChB8Fl z.nI mkT) i ≤ T1 := by
    intro i; unfold sr2lnkrtTuChB8ClN; split_ifs with h1
    · exact hmkT i h1
    · omega
  have hT1W : (T1 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hT1M) hMW
  have hb := sr2lnkrtTuAsGL3_rclW (W := lim.word) (T1 := T1) (PA := PA) (nI := z.nI)
    (sr2lnkrtTuChB8Cl z.nT bv) (sr2lnkrtTuChB8Cl z.nT xv) (sr2lnkrtTuChB8Cl z.nT κv) hbC
    (sr2lnkrtTuChB8ClN (nF * z.nI) (sr2lnkrtTuChB8Fl z.nI mkT)) lamx hmk hLamT hT1W
    (sr2lnkrtTuChB7RvC Λ FV FT Tab Meta (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ks dg
      (sr2lnkrtTuChB8Fl z.nI mkX) (sr2lnkrtTuChB8Cl z.nT xv) (sr2lnkrtTuChB8Cl z.nT κv)
      (sr2lnkrtTuChB8Cl z.nT bv) wd c2 off z.nT z.nI)
    (fun τ ρ f => τ < z.nT ∧ ρ < off (τ + 1) - off τ ∧ f < z.nI)
    (fun τ ρ f hv => by unfold sr2lnkrtTuChB7RvC; rw [if_neg hv])
    (fun τ ρ f hv => hrclW τ hv.1 ρ hv.2.1 f hv.2.2)
  have hxgM : ∀ τ < z.nT, ∀ f < z.nI, max (ex 37) (sr2lnkrtTuLayMKT B0 z) +
      (sr2lnkrtTuChB8Cl z.nT κv τ * z.nI + f) +
      sr2lnkrtTuChB8ClN (nF * z.nI) (sr2lnkrtTuChB8Fl z.nI mkT) (sr2lnkrtTuChB8Cl z.nT κv τ * z.nI + f) +
      lamx (sr2lnkrtTuChB8Cl z.nT xv τ) + sr2lnkrtTuChB8Cl z.nT xv τ + sr2lnkrtTuChB8Cl z.nT κv τ + f + z.nI +
      sr2lnkrtTuChB8Cl z.nT bv τ + 5 ≤ M := by
    intro τ hτ f hf
    have hκ := R.hκF τ hτ
    have hκn : sr2lnkrtTuChB8Cl z.nT κv τ * z.nI + f < nF * z.nI := by
      have h2 : (sr2lnkrtTuChB8Cl z.nT κv τ + 1) * z.nI ≤ nF * z.nI := Nat.mul_le_mul_right _ hκ
      nlinarith
    have h1 := hmk (sr2lnkrtTuChB8Cl z.nT κv τ * z.nI + f)
    have h2 := hLamT (sr2lnkrtTuChB8Cl z.nT xv τ)
    have h3 := R.hxT τ hτ
    have h4 := hbC τ
    dsimp only [sr2lnkrtTuLayHv] at hbig2 hLBM h3 hκ
    omega
  exact sr2lnkrtTuAsGLRcl_meets (h := sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGX_ctx_ex C ex) lamx
    (row := sr2lnkrtTuAsENB9Row Λ FV FT Tab Meta)
    (sr2lnkrtTuChB7RvC Λ FV FT Tab Meta (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ks dg
      (sr2lnkrtTuChB8Fl z.nI mkX) (sr2lnkrtTuChB8Cl z.nT xv) (sr2lnkrtTuChB8Cl z.nT κv)
      (sr2lnkrtTuChB8Cl z.nT bv) wd c2 off z.nT z.nI) off
    (by omega) (by dsimp only [sr2lnkrtTuLayHv]; rw [hoffE]; omega) (by omega) hp hfp hq hdiv hpow hlog Po.offMono Po.off0 rfl hnb hD hsp hsw hd
    hvW (fun c hc => Po.hOW c hc) (by dsimp only [sr2lnkrtTuLayHv]; omega) (by dsimp only [sr2lnkrtTuLayHv]; omega) (by dsimp only [sr2lnkrtTuLayHv]; omega) hW hMW pk.c1 pk.c2 pk.c3 pk.c4
    (nF := nF) _ pk.hMTS pk.hMTK pk.hMTμ le_rfl R.hbb R.hκF
    hLS hLK hLμ (fun τ hτ => R.hxT τ hτ) hxgM hw hb.1 hb.2


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
EN1 copy of the corresponding GX14d file with log-time row/pool encodings (EN1d-f stage lemmas); new hyps hWR (row) / hWA (pool).

# GX14d: TP (long-division) chain B (RCL VOF INV0 INV JOF) with every header list at `{h with ex := ex}` (`ModSr2LayNestedKindRamTuAsEN2d`)

Analogue of `sr2lnkrtTuAsGL4Front_meets` where stages 2 and 5 also use the `ex`-header (GL4 used `HvL h`, i.e. `ex = 0`, there).
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option linter.unusedTactic false

/-- Time of the RCL stage (TP row). -/
def sr2lnkrtTuAsENGTR (Λ : Sr2lnkrexrL) (FV FT : Sr2lnkrexrF) (Tab Meta : List ℕ) (h : Sr2lnkrtTuHv)
    (ks : ℕ → ℕ) (Dm Rm Wm wm wmV nb BR : ℕ) (off : ℕ → ℕ) : ℕ :=
  sr2lnkrtTuKT sr2lnkrtTuLayK (h.nI * off h.nT) (sr2lnkrtTuBqT sr2lnkrtTuLayK nb h.nT
        (130 + (130 + (130 + (130 + (400 +
          (15 + sr2lnkrtTuAsENB7Tw Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV BR + 20) + 20) + 15) + 15) + 15) + 15))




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
# TP14f: local-argument chain B (`ModSr2LayNestedKindRamTuAsTP14f`)

Prefix `sr2lnkrtTuAsTP14`. Agent TP14. Copy of `sr2lnkrtTuAsENGBFront_meets` (EN2d) for the local-argument body
`TP8BBody pR pV pZ pJ pO 103 103 8 4 103` (= `TP15BBody hb`): `hbody` is the local body, the frame is `x0 :: (BA1 ++ ... ++ BA5)`.
Only the stage sequencing changes (`GY_cons`/`TP14_last` in place of `ChASeq_cons/_last`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option linter.unusedTactic false
set_option linter.unusedVariables false

def sr2lnkrtTuAsTP14BA1 (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (offT : ℕ) : List ℤ :=
  sr2lake3sStArgs (sr2lnkrtTuLayRCL B0 z) (h.nI * offT) B0 PB (sr2lnkrtTuHvL h h.O h.nT h.nI)
def sr2lnkrtTuAsTP14BA2 (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (offT : ℕ) : List ℤ :=
  sr2lake3sStArgs (sr2lnkrtTuLayVOF B0 z) (h.nI * offT) B0 PB (sr2lnkrtTuHvL h h.O h.nT h.nI)
def sr2lnkrtTuAsTP14BA3 (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (numJ nP nPv POOL : ℕ) : List ℤ :=
  sr2lake3sStArgs (sr2lnkrtTuLayINV B0 z) ((numJ / nP + 1) * nPv) B0 PB [POOL, numJ, nP, nPv]
def sr2lnkrtTuAsTP14BA4 (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (numJ : ℕ) : List ℤ :=
  [(sr2lnkrtTuLayINV B0 z : ℤ), (numJ : ℤ), (B0 : ℤ), (PB : ℤ)]
def sr2lnkrtTuAsTP14BA5 (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (pjT : ℕ) : List ℤ :=
  sr2lake3sStArgs (sr2lnkrtTuLayJOF B0 z) (1 * pjT) B0 PB (sr2lnkrtTuHvL h (sr2lnkrtTuLayOJ B0 z) h.nT 1)

/-- The whole argument list (after `x0`). -/
def sr2lnkrtTuAsTP14BA (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (offT pjT numJ nP nPv POOL : ℕ) : List ℤ :=
  sr2lnkrtTuAsTP14BA1 PB B0 z h offT ++ (sr2lnkrtTuAsTP14BA2 PB B0 z h offT ++
    (sr2lnkrtTuAsTP14BA3 PB B0 z numJ nP nPv POOL ++ (sr2lnkrtTuAsTP14BA4 PB B0 z numJ ++
      sr2lnkrtTuAsTP14BA5 PB B0 z h pjT)))

theorem sr2lnkrtTuAsTP14_ba1_len (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (offT : ℕ) :
    (sr2lnkrtTuAsTP14BA1 PB B0 z h offT).length = 103 := by
  simp [sr2lnkrtTuAsTP14BA1, sr2lake3sStArgs, sr2lnkrtTuHvL_len, sr2lnkrtTuLayK]
theorem sr2lnkrtTuAsTP14_ba2_len (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (offT : ℕ) :
    (sr2lnkrtTuAsTP14BA2 PB B0 z h offT).length = 103 := by
  simp [sr2lnkrtTuAsTP14BA2, sr2lake3sStArgs, sr2lnkrtTuHvL_len, sr2lnkrtTuLayK]
theorem sr2lnkrtTuAsTP14_ba3_len (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (numJ nP nPv POOL : ℕ) :
    (sr2lnkrtTuAsTP14BA3 PB B0 z numJ nP nPv POOL).length = 8 := by
  simp [sr2lnkrtTuAsTP14BA3, sr2lake3sStArgs]
theorem sr2lnkrtTuAsTP14_ba4_len (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (numJ : ℕ) :
    (sr2lnkrtTuAsTP14BA4 PB B0 z numJ).length = 4 := rfl
theorem sr2lnkrtTuAsTP14_ba5_len (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (pjT : ℕ) :
    (sr2lnkrtTuAsTP14BA5 PB B0 z h pjT).length = 103 := by
  simp [sr2lnkrtTuAsTP14BA5, sr2lake3sStArgs, sr2lnkrtTuHvL_len, sr2lnkrtTuLayK]

/-- Local-argument body of `pB` with the five stage procedures as parameters (`= TP15BBody hb`). -/
def sr2lnkrtTuAsTP14BBody (pR pV pZ pJ pO : ℕ) : Stmt :=
  sr2lnkrtTuAsTDCall pR (List.range' 1 103) ;; sr2lnkrtTuAsTDCall pV (List.range' (1 + 103) 103) ;;
  sr2lnkrtTuAsTDCall pZ (List.range' (1 + 103 + 103) 8) ;; sr2lnkrtTuAsTDCall pJ (List.range' (1 + 103 + 103 + 8) 4) ;;
  sr2lnkrtTuAsTDCall pO (List.range' (1 + 103 + 103 + 8 + 4) 103) ;; .set 0 (k 0)

theorem sr2lnkrtTuAsTP14_slice (x0 : ℤ) (pre A rest : List ℤ) :
    (List.range' (1 + pre.length) A.length).map (frame (x0 :: (pre ++ (A ++ rest)))) = A := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_range'] at h1
  simp only [List.getElem_map, List.getElem_range', frame, List.getD_eq_getElem?_getD]
  rw [show 1 + pre.length + 1 * i = (pre.length + i) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left h2]
  rw [List.getElem?_eq_getElem h2]; rfl

theorem sr2lnkrtTuAsTP14_blk {x0 : ℤ} {args pre A rest : List ℤ} {loc : ℕ → ℤ}
    (hargs : args = x0 :: (pre ++ (A ++ rest))) (hl : ∀ x, x ≠ 0 → loc x = frame args x) (b m : ℕ)
    (hb : b = 1 + pre.length) (hm : m = A.length) :
    Sr2lnkrtTuAsTDLocs loc (List.range' b m) A := by
  subst hb hm hargs
  unfold Sr2lnkrtTuAsTDLocs
  refine Eq.trans (List.map_congr_left fun x hx => hl x ?_) (sr2lnkrtTuAsTP14_slice x0 pre A rest)
  have := List.mem_range'.1 hx
  omega

theorem sr2lnkrtTuAsTP14_locs5 {x0 : ℤ} {args : List ℤ} {PB B0 : ℕ} {z : Sr2lnkrtTuSz} {h : Sr2lnkrtTuHv}
    {offT pjT numJ nP nPv POOL : ℕ}
    (hargs : args = x0 :: sr2lnkrtTuAsTP14BA PB B0 z h offT pjT numJ nP nPv POOL) {loc : ℕ → ℤ}
    (hl : ∀ x, x ≠ 0 → loc x = frame args x) :
    Sr2lnkrtTuAsTDLocs loc (List.range' 1 103) (sr2lnkrtTuAsTP14BA1 PB B0 z h offT) ∧
    Sr2lnkrtTuAsTDLocs loc (List.range' (1 + 103) 103) (sr2lnkrtTuAsTP14BA2 PB B0 z h offT) ∧
    Sr2lnkrtTuAsTDLocs loc (List.range' (1 + 103 + 103) 8) (sr2lnkrtTuAsTP14BA3 PB B0 z numJ nP nPv POOL) ∧
    Sr2lnkrtTuAsTDLocs loc (List.range' (1 + 103 + 103 + 8) 4) (sr2lnkrtTuAsTP14BA4 PB B0 z numJ) ∧
    Sr2lnkrtTuAsTDLocs loc (List.range' (1 + 103 + 103 + 8 + 4) 103) (sr2lnkrtTuAsTP14BA5 PB B0 z h pjT) := by
  have l1 := sr2lnkrtTuAsTP14_ba1_len PB B0 z h offT
  have l2 := sr2lnkrtTuAsTP14_ba2_len PB B0 z h offT
  have l3 := sr2lnkrtTuAsTP14_ba3_len PB B0 z numJ nP nPv POOL
  have l4 := sr2lnkrtTuAsTP14_ba4_len PB B0 z numJ
  have l5 := sr2lnkrtTuAsTP14_ba5_len PB B0 z h pjT
  unfold sr2lnkrtTuAsTP14BA at hargs
  refine ⟨sr2lnkrtTuAsTP14_blk (pre := []) (rest := _) (by simpa using hargs) hl _ _ (by simp) l1.symm,
    sr2lnkrtTuAsTP14_blk (pre := sr2lnkrtTuAsTP14BA1 PB B0 z h offT) (rest := _) (by simpa using hargs) hl _ _
      (by simp [l1]) l2.symm,
    sr2lnkrtTuAsTP14_blk (pre := sr2lnkrtTuAsTP14BA1 PB B0 z h offT ++ sr2lnkrtTuAsTP14BA2 PB B0 z h offT) (rest := _)
      (by simpa using hargs) hl _ _ (by simp [l1, l2]) l3.symm,
    sr2lnkrtTuAsTP14_blk (pre := sr2lnkrtTuAsTP14BA1 PB B0 z h offT ++ sr2lnkrtTuAsTP14BA2 PB B0 z h offT ++
      sr2lnkrtTuAsTP14BA3 PB B0 z numJ nP nPv POOL) (rest := _) (by simpa using hargs) hl _ _
      (by simp [l1, l2, l3]) l4.symm,
    sr2lnkrtTuAsTP14_blk (pre := sr2lnkrtTuAsTP14BA1 PB B0 z h offT ++ sr2lnkrtTuAsTP14BA2 PB B0 z h offT ++
      sr2lnkrtTuAsTP14BA3 PB B0 z numJ nP nPv POOL ++ sr2lnkrtTuAsTP14BA4 PB B0 z numJ) (rest := []) (by simpa using hargs) hl _ _
      (by simp [l1, l2, l3, l4]) l5.symm⟩

theorem sr2lnkrtTuAsTP14_upd {loc f : ℕ → ℤ} (hl : ∀ x, x ≠ 0 → loc x = f x) (r : ℤ) :
    ∀ x, x ≠ 0 → Function.update loc 0 r x = f x := fun x hx => by
  rw [Function.update_of_ne hx]; exact hl x hx

theorem sr2lnkrtTuAsTP14_last {lim : Limits} {P : Program} {d p T1 : ℕ} {js : List ℕ} {args : List ℤ}
    {loc μ : ℕ → ℤ} {R1 : ℤ → (ℕ → ℤ) → Prop} {Q : State → Prop}
    (hl : Sr2lnkrtTuAsTDLocs loc js args) (hm : Meets lim P p (d + 1) args μ T1 R1) (hd : d < lim.depth)
    (hW : (0 : ℤ) ≤ lim.word)
    (ht : ∀ r μ', R1 r μ' → Q ⟨Function.update (Function.update loc 0 r) 0 0, μ'⟩) :
    Ends lim P d (sr2lnkrtTuAsTDCall p js ;; .set 0 (k 0)) ⟨loc, μ⟩ (args.length + 2 + T1 + 2) Q := by
  refine sr2lnkrtTuAsGY_cons hl hm hd (fun r μ' hR => ?_)
  refine Ends.setLast ?_ (by simp [Expr.Safe]; omega) (by simp [Expr.cost])
  simpa [Expr.val] using ht r μ' hR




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
# Nested kind RAM, wTups package: the lab B chain at the `ex`-header with the Lam table (`ModSr2LayNestedKindRamTuAsTQ2a`)

Prefix `sr2lnkrtTuAsTQ`. Agent TQ2. `sr2lnkrtTuAsTQBchain` = `sr2lnkrtTuAsTFBbchain` (TF9b) redone with `sr2lnkrtTuAsGXTPBFront_meets` (GX14d):
header lists at `{h with ex := ex}`, `lamx` table, time `GXTPTR`. `hbig2/hvW/hvWO/hLBM` are discharged from `B` (`hexS : ex i ≤ S`,
`hLB0 : ex 37 + h.MKT ≤ S + 3000 * Zb`). Package-level layout facts: `hexS hLB0 hLS hLK hLμ`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsTQ_rcl_le {M T1 : ℕ} {Λ : Sr2lnkrexrL} {FV FT : Sr2lnkrexrF} {Tab Meta : List ℕ} {h : Sr2lnkrtTuHv}
    {ks dg : ℕ → ℕ} {mkT mkX : ℕ → ℕ → ℕ} {xv κv bv : ℕ → ℕ} {wd : ℕ → ℕ → ℕ → ℕ → ℕ} {c2 off : ℕ → ℕ} {lamx : ℕ → ℕ}
    (hbb : ∀ τ < h.nT, bv τ ≤ 1)
    (hmkT : ∀ i < h.nF * h.nI, sr2lnkrtTuChB8Fl h.nI mkT i ≤ T1) (hLamT : ∀ i, lamx i ≤ T1)
    (hPA : h.PA ≤ M)
    (hRv : ∀ τ ρ f, sr2lnkrtTuChB7RvC Λ FV FT Tab Meta h ks dg (sr2lnkrtTuChB8Fl h.nI mkX)
      (sr2lnkrtTuChB8Cl h.nT xv) (sr2lnkrtTuChB8Cl h.nT κv) (sr2lnkrtTuChB8Cl h.nT bv) wd c2 off h.nT h.nI τ ρ f ≤ 2 * M)
    (τ ρ f : ℕ) :
    sr2lnkrtTuAsGL4RclV Λ FV FT Tab Meta h ks dg mkT mkX xv κv bv wd c2 off lamx τ ρ f ≤ 2 * T1 + M * (2 * M) := by
  unfold sr2lnkrtTuAsGL4RclV
  have hb : sr2lnkrtTuChB8Cl h.nT bv τ ≤ 1 := by
    unfold sr2lnkrtTuChB8Cl; split_ifs with hτ
    · exact hbb τ hτ
    · omega
  have hm : sr2lnkrtTuChB8ClN (h.nF * h.nI) (sr2lnkrtTuChB8Fl h.nI mkT)
      (sr2lnkrtTuChB8Cl h.nT κv τ * h.nI + f) ≤ T1 := by
    unfold sr2lnkrtTuChB8ClN; split_ifs with hi
    · exact hmkT _ hi
    · omega
  have hl : lamx (sr2lnkrtTuChB8Cl h.nT xv τ) ≤ T1 := hLamT _
  have hr := hRv τ ρ f
  have hp : h.PA * sr2lnkrtTuChB7RvC Λ FV FT Tab Meta h ks dg (sr2lnkrtTuChB8Fl h.nI mkX)
      (sr2lnkrtTuChB8Cl h.nT xv) (sr2lnkrtTuChB8Cl h.nT κv) (sr2lnkrtTuChB8Cl h.nT bv) wd c2 off h.nT h.nI τ ρ f ≤ M * (2 * M) :=
    Nat.mul_le_mul hPA hr
  have h1 : sr2lnkrtTuChB8Cl h.nT bv τ * sr2lnkrtTuChB8ClN (h.nF * h.nI) (sr2lnkrtTuChB8Fl h.nI mkT)
      (sr2lnkrtTuChB8Cl h.nT κv τ * h.nI + f) ≤ T1 :=
    le_trans (Nat.mul_le_mul hb hm) (by omega)
  have h2 : (1 - sr2lnkrtTuChB8Cl h.nT bv τ) * lamx (sr2lnkrtTuChB8Cl h.nT xv τ) ≤ T1 :=
    le_trans (Nat.mul_le_mul (Nat.sub_le _ _) hl) (by omega)
  omega

theorem sr2lnkrtTuAsTQ_hrclW {M T1 S : ℕ} {W : ℤ} {Λ : Sr2lnkrexrL} {FV FT FA : Sr2lnkrexrF} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ}
    {Dm Wm wm wmV wf : ℕ} {FTl OTl : List ℕ} {totW totN totJ numJ nPJ nPv : ℕ}
    (A : Sr2lnkrtTuAsB4At M Λ FV FT FA h ks Dm Wm wm wmV wf FTl OTl totW totN totJ numJ nPJ nPv)
    (hW : ((S + 4000 * (4 * M ^ 3) : ℕ) : ℤ) ≤ W)
    {Tab Meta : List ℕ} {mkT mkX : ℕ → ℕ → ℕ} {xv κv bv : ℕ → ℕ} {wd : ℕ → ℕ → ℕ → ℕ → ℕ} {c2 off : ℕ → ℕ} {lamx : ℕ → ℕ}
    (hPV1 : 1 ≤ h.PV)
    (hc2 : ∀ τ < h.nT, 1 ≤ c2 τ ∧ off (τ + 1) = off τ + c2 τ * (h.nR / h.PV + 1))
    (hbb : ∀ τ < h.nT, bv τ ≤ 1)
    (hmkT : ∀ i < h.nF * h.nI, sr2lnkrtTuChB8Fl h.nI mkT i ≤ T1) (hLamT : ∀ i, lamx i ≤ T1) (hT1Z : T1 ≤ 4 * M ^ 3)
    (τ ρ f : ℕ) :
    ((sr2lnkrtTuAsGL4RclV Λ FV FT Tab Meta h ks dg mkT mkX xv κv bv wd c2 off lamx τ ρ f : ℕ) : ℤ) ≤ W := by
  refine sr2lnkrtTuAsB_cast hW ?_
  have h1 := sr2lnkrtTuAsTQ_rcl_le (Λ := Λ) (FV := FV) (FT := FT) (Tab := Tab) (Meta := Meta) (ks := ks) (dg := dg)
    (mkT := mkT) (mkX := mkX) (xv := xv) (κv := κv) (bv := bv) (wd := wd) (c2 := c2) (off := off) (lamx := lamx) hbb hmkT hLamT
    A.zPA (fun τ ρ f => sr2lnkrtTuAsTLD_rvC_le A hPV1 hc2 τ ρ f) τ ρ f
  have hM := A.one
  have hMM : M * (2 * M) ≤ 2 * M ^ 3 := by
    calc M * (2 * M) = 2 * (M * M) := by ring
      _ ≤ 2 * (M * M * M) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hM)
      _ = 2 * M ^ 3 := by ring
  omega




end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# TP14j: the residual structure `Sr2lnkrtTuAsTP14Res` and the TP13 `hFr` / `hB` discharge (`ModSr2LayNestedKindRamTuAsTP14j`)

Prefix `sr2lnkrtTuAsTP14`. Agent TP14. GENERATED from the signatures of `sr2lnkrtTuAsTP14_front` (TP14d) and
`sr2lnkrtTuAsTP14_etoB` (TP14i): every hypothesis of those theorems that is not a TP13-visible core parameter is a field.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option linter.unusedVariables false
set_option maxHeartbeats 16000000

/-- Front residuals at the start memory `μ0` (the TP14d premises). -/
structure Sr2lnkrtTuAsTP14FrRes (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ0 : ℕ → ℤ) (Tfr : ℕ) : Type where

  hex : ∀ i < 64, ((ex i : ℕ) : ℤ) ≤ W
  N : Sr2lnkrtTuFNum W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds
  hlim : lim.space = S
  hword : lim.word = W
  hE : E = sr2lnkrtTuChAE B0 z
  hhas : ∀ τ < z.nT, ∃ i < z.nE, tau i = τ
  sp : Sr2lnkrtTuAsHSpec
  nl : ℕ
  hnl : nl = sp.nl
  hlib : Sr2lnkrtTuAsHLib P nl
  Bb : Stmt
  hP : ∀ j < (sr2lnkrtTuAsTP14H sp hb (sr2lnkrtTuAsTP14FBody PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q) Bb).length, P[hb + j]? = (sr2lnkrtTuAsTP14H sp hb (sr2lnkrtTuAsTP14FBody PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q) Bb)[j]?
  hnE : z.nE ≤ lim.space
  hed : ∀ i < z.nE, (EDGE + 1 + 5 * i + 4 < B0 ∨ E ≤ EDGE + 1 + 5 * i + 4) ∧
      EDGE + 1 + 5 * i + 4 < PB ∧ μ0 (EDGE + 1 + 5 * i + 4) = (tau i : ℤ) ∧ tau i < z.nT
  hW : sr2lnkrtTuXpV Q.cr (fun _ => 1) z.nT = z.totW
  hN : sr2lnkrtTuXpV Q.cn (fun _ => 1) z.nT = z.totN
  hJ : sr2lnkrtTuXpV Q.cj (fun _ => 1) z.nT = z.totJ
  hnW : z.nW = 3 * nB
  hMK : z.nMK = nF * z.nI
  Λ : Sr2lnkrexrL
  ks : ℕ → ℕ
  dg : ℕ → ℕ
  Dm : ℕ
  C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ks dg Dm
  hDs : ∀ (i : ℕ) (hi : i < 19) {hl : ℕ} {e : Sr2lnkrexE},
      (sr2lnkrtTuAsHFrontShs sp.fx)[i]'(by rw [sr2lnkrtTuAsHFrontShs_len]; exact hi) = .s3 hl e → e ∈ Ds
  hfxbd : sp.fx.bd = sr2lnkrtTuPtDE sr2lnkrtTuSlDWE sr2lnkrtTuSlnW (3 + sr2lnkrtTuLayK)
  R0 : Sr2lnkrtTuAsTP14Stg lim S Zb PB D B0 (sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z)) μ0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks
  R1 : Sr2lnkrtTuAsTP14Stg lim S Zb PB D B0 E μ0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks
  h15 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsDwe B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 14) (Q.dweV qf) Q.tDw) (sr2lnkrtTuAsTLFIPre B0 z Q qf 15)
  h16 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsWb B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 15) Q.cr (Q.wV qf) Q.nbW Q.tWb) (sr2lnkrtTuAsTLFIPre B0 z Q qf 16)
  h17 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsNb B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 16) Q.cn (Q.nV qf) Q.nbN Q.tNb) (sr2lnkrtTuAsTLFIPre B0 z Q qf 17)
  h18 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsMkx B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 17) (Q.mkX qf) Q.tMkx) (sr2lnkrtTuAsTLFIPre B0 z Q qf 18)
  h19 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim P (d + 1) PB D B0 E μ0
      (sr2lnkrtTuAsTLFsMkt B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 18) (Q.mkT qf) Q.tMkt) (sr2lnkrtTuAsTLFIPre B0 z Q qf 19)
  hprov : ∀ (qf0 : ℕ → ℕ) (args : List ℤ), Sr2lnkrtTuAsTP12FrOk PB B0 EDGE (sr2lnkrtTuAsTP10z0 z) (sr2lnkrtTuAsTLFL B0 (sr2lnkrtTuAsTP10z0 z) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf0) args →
    ∀ qf, ∀ i < 515, sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q + i ∉
        (sr2lnkrtTuAsTP11fl (sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)).map Prod.fst →
      frame args (sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q + i) =
        (sr2lnkrtTuAsTP11Flat PB (List.drop 14 (sr2lnkrtTuAsTLFL B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf))).getD i 0
  hT : ((sr2lake3sStArgs (sr2lnkrtTuLayREP B0 z) z.nE B0 PB [EDGE]).length + 2 + sr2lnkrtTuQrT z.nE +
        sr2lnkrtTuAsTLT PB (sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTP11fl (sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)) +
          sr2lnkrtTuAsTLT PB 2 (sr2lnkrtTuAsTP14Lp2 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)) (sr2lnkrtTuAsTP14Lp1 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)) ≤ Tfr

/-- Back-end residuals for the start memory `μ1` of the front call and the memory `μ2` after it. -/
structure Sr2lnkrtTuAsTP14BRes (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (Mt : (ℕ → ℤ) → Prop) (Tb : ℕ) (μ1 μ2 : ℕ → ℤ) : Type where

  S0 : Sr2NodeSpec
  L : Sr2LaySpec
  hk : L.kind = .nested
  hL : Sr2LaySpecOK S0 L
  nc : ℕ
  om : Sr2lnkxOm L nc
  η : ℚ
  N : ℕ
  es : List ℕ
  hnc : 0 < nc
  hη : 0 ≤ η
  hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N
  hdom : S0.dom (es.map (srExchRate N))
  numI : ℕ
  w : ℕ
  inst : SrListInst numR numI numJ w
  π : Fin numJ → Fin nPv
  F : Sr2lcFrame numR numJ nPv
  lst : List (Sr2lcEdge numR numJ nPv)
  φ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es) →
      Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es)
  pR : ℕ
  fpR : ℕ
  qR : ℕ
  pV : ℕ
  fpV : ℕ
  qV : ℕ
  pZ : ℕ
  fpZ : ℕ
  qZ : ℕ
  pJ : ℕ
  q1 : ℕ
  q2 : ℕ
  pO : ℕ
  fpO : ℕ
  qO : ℕ
  iDiv : ℕ
  iPow : ℕ
  iLog : ℕ
  h : Sr2lnkrtTuHv
  nE : ℕ
  nI : ℕ
  hz : z = (sr2lnkrtTuAsPSz (sr2lnktLab (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F 0 (L.np - 1) nP) Q.cn nE nB nI nF numJ nP nPv ((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es)))
  hPV : PV = (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es)
  hSL : SL = sr2lvgSL numJ nP
  hAO : AO = sr2lnktAO (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) nPv
  dg : ℕ → ℕ
  C : Sr2lnkrtTuCtx (sr2lnkreΛ L) lim.word lim.space PB D B0 E μ1 h (sr2lnkreΓ hk hL nc om η N es).ks dg (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es))
  hsp : PB + D ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hcrL : Q.cr = ((sr2lnktLab (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F 0 (L.np - 1) nP)).cR
  hcjL : Q.cj = ((sr2lnktLab (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F 0 (L.np - 1) nP)).cJ
  hcnL : ∀ τ < h.nT, Q.cn τ = 2 ^ (sr2lnktNS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card
  hnF : nF = (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es)
  FTl : List ℕ
  OTl : List ℕ
  hFTn : FTl.length = L.nb
  hOTn : OTl.length = L.nb
  hFTg : ∀ g < L.nb, FTl.getD g 0 = (sr2lnkreΓ hk hL nc om η N es).fT g
  hOTg : ∀ g < L.nb, OTl.getD g 0 = (sr2lnkreΓ hk hL nc om η N es).oT g
  totW : ℕ
  totN : ℕ
  totJ : ℕ
  hlim : lim.space = S
  hword : lim.word = W
  hzW : z.totW = totW
  hzN : z.totN = totN
  hzJ : z.totJ = totJ
  nb : ℕ
  nbO : ℕ
  hnbE : nb = h.nI * totW + h.nI
  hnbOE : nbO = totJ + 1
  B : Sr2lnkrtTuBNum W S Zb (sr2lnkreΛ L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc) h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) FTl OTl totW totN totJ numJ nP nPv
  A : Sr2lnkrtTuAsB4At (N ^ sr2lnkrtTuAsTSK L nc om η) (sr2lnkreΛ L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc) h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) FTl OTl totW totN totJ numJ nP nPv
  hZb : Zb = 4 * (N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3
  N' : Sr2lnkrtTuFNum W S Zb B0 P0 (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds
  hPV1 : 1 ≤ h.PV
  hSL1 : 1 ≤ h.SL
  hAO1 : 1 ≤ h.AO
  lamx : ℕ → ℕ
  T1 : ℕ
  hLamT : ∀ i, lamx i ≤ T1
  hT1Z : T1 ≤ Zb
  hexS : ∀ i < 64, ex i ≤ S
  hLB0 : ex 37 + h.MKT ≤ S + 3000 * Zb
  hLS : ex 37 + h.nTg ≤ lim.space
  hLK : Sr2lnkrtTuKeep PB D (sr2lnkrtTuLayRCL B0 z) (h.nI * sr2lnkrtTuXpV Q.cr (fun _ => 1) h.nT) B0 sr2lnkrtTuLayK (ex 37) h.nTg
  hMK : z.nMK = nF * z.nI
  hQx : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Q.xv qf = sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf
  hQk : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Q.κv qf = sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf
  hQb : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Q.bv qf = sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf
  hQl : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Q.lv qf = sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf
  hQ1 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Q.k1 qf = sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf
  hQw : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → ∀ τ < h.nT, ∀ ρ < (sr2lnkrtTuXpV Q.cr fun _ => 1) (τ + 1) - (sr2lnkrtTuXpV Q.cr fun _ => 1) τ, ∀ β < h.nB, ∀ k < 3,
      Q.wV qf τ ρ (3 * β + k) = sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ)) τ ρ (3 * β + k)
  hQn : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → ∀ τ < h.nT, ∀ ρ < (sr2lnkrtTuXpV Q.cn fun _ => 1) (τ + 1) - (sr2lnkrtTuXpV Q.cn fun _ => 1) τ, ∀ β < h.nB, ∀ k < 3,
      Q.nV qf τ ρ (3 * β + k) = sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ)) τ ρ (3 * β + k)
  hQmk : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → ∀ κ g, Q.mkX qf κ g = (sr2lnkreZ hk hL nc om η N es).tagIx (sr2lnksT L nc η N es) (sr2lnktMk (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) κ g)
  hmkTq : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → ∀ i < h.nF * h.nI, sr2lnkrtTuChB8Fl h.nI (Q.mkT qf) i ≤ T1
  hpR : P[pR]? = some (sr2lake3sStBody fpR (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI).length)
  hfpR : P[fpR]? = some (sr2lake3FillBody qR)
  hqR : P[qR]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsGLRclE (sr2lnkrtTuAsENB9Row (sr2lnkreΛ L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc))))))
  hpV : P[pV]? = some (sr2lake3sStBody fpV (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI).length)
  hfpV : P[fpV]? = some (sr2lake3FillBody qV)
  hqV : P[qV]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuChBVofE (sr2lnkrtTuAsENB9Row (sr2lnkreΛ L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc))))))
  hdiv : P[iDiv]? = some srDivNatBody
  hpow : P[iPow]? = some paPow2Body
  hlog : P[iLog]? = some srLog2Body
  hDR : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsGLRclE (sr2lnkrtTuAsENB9Row (sr2lnkreΛ L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc))))) ≤ D
  hDV : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuChBVofE (sr2lnkrtTuAsENB9Row (sr2lnkreΛ L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc))))) ≤ D
  hnInv : z.nInv = (numJ / nP + 1) * nPv
  hpZ : P[pZ]? = some (sr2lake3sStBody fpZ 4)
  hfpZ : P[fpZ]? = some (sr2lake3FillBody qZ)
  hqZ : P[qZ]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (.c 0))
  hDZ : 3 + sr2lnkrexDep (.c 0) ≤ D
  hpJ : P[pJ]? = some (sr2lnkrtTuSvBody q1 q2)
  hq1 : P[q1]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuJiAdE)
  hq2 : P[q2]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuJiValE)
  hDJ1 : 3 + sr2lnkrexDep sr2lnkrtTuJiAdE ≤ D
  hDJ2 : 3 + sr2lnkrexDep sr2lnkrtTuJiValE ≤ D
  hnP : 1 ≤ nP
  hpool0 : ∀ j < numJ, μ1 (POOL + j) = (sr2lnkrtTuJiPv π j : ℤ) ∧ POOL + j < PB ∧
      (POOL + j < B0 ∨ E ≤ POOL + j)
  hpO : P[pO]? = some (sr2lake3sStBody fpO (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) (sr2lnkrtTuLayOJ B0 z) h.nT 1).length)
  hfpO : P[fpO]? = some (sr2lake3FillBody qO)
  hqO : P[qO]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsTPChBJofE (sr2lnkrtTuAsENDpIE (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreΛ L) FTl OTl sr2lnkrtTuLayK sr2lnkrtTuSlFR sr2lnkrtTuSlnT
          sr2lnkrtTuSlnF sr2lnkrtTuSlnB sr2lnkrtTuSlNB sr2lnkrtTuSlNO sr2lnkrtTuSlnW sr2lnkrtTuSlPA sr2lnkrtTuSlSL
          sr2lnkrtTuSlAO)))))
  hDO : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsTPChBJofE (sr2lnkrtTuAsENDpIE (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkreΛ L) FTl OTl sr2lnkrtTuLayK sr2lnkrtTuSlFR sr2lnkrtTuSlnT
          sr2lnkrtTuSlnF sr2lnkrtTuSlnB sr2lnkrtTuSlNB sr2lnkrtTuSlNO sr2lnkrtTuSlnW sr2lnkrtTuSlPA sr2lnkrtTuSlSL
          sr2lnkrtTuSlAO)))) ≤ D
  hbody : P[pB]? = some (sr2lnkrtTuAsTP14BBody pR pV pZ pJ pO)
  hh : h = (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR)
  ht : sr2lnksT L nc η N es = t
  hKc : (sr2lnkreΓ hk hL nc om η N es).Kc = Kc
  hoffW : sr2lnkrtTuXpV Q.cr (fun _ => 1) h.nT = z.totW
  hoffJ : sr2lnkrtTuXpV Q.cj (fun _ => 1) h.nT = z.totJ
  hLμ : ∀ i < h.nTg, μ2 (ex 37 + i) = (lamx i : ℤ)
  hpost : ∃ qf : ℕ → ℕ, (∀ τ < z.nT, qf τ < z.nE ∧ tau (qf τ) = τ) ∧ (∀ τ, z.nT ≤ τ → qf τ = 0) ∧
        Sr2lnkrtTuChAPost PB D B0 E μ1 μ2 h z
          (sr2lnkrtTuXpV Q.cr fun _ => 1) (sr2lnkrtTuXpV Q.cn fun _ => 1) (sr2lnkrtTuXpV Q.cj fun _ => 1)
          qf (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) (Q.k1 qf) (Q.mkT qf) (Q.mkX qf)
          (fun τ ρ β k => Q.wV qf τ ρ (3 * β + k)) (fun τ ρ β k => Q.nV qf τ ρ (3 * β + k)) Q.cr Q.cn Q.cj
  hT : ((sr2lake3sStArgs (sr2lnkrtTuLayRCL B0 z) (h.nI * (sr2lnkrtTuXpV Q.cr fun _ => 1) h.nT) B0 PB (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI)).length + 2 +
        sr2lnkrtTuAsENGTR (sr2lnkreΛ L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreTbR L nc) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) nb Zb (sr2lnkrtTuXpV Q.cr fun _ => 1) +
      ((sr2lake3sStArgs (sr2lnkrtTuLayVOF B0 z) (h.nI * (sr2lnkrtTuXpV Q.cr fun _ => 1) h.nT) B0 PB (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI)).length + 2 +
        sr2lnkrtTuAsENBFrTV (sr2lnkreΛ L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreTbR L nc) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) nb Zb (sr2lnkrtTuXpV Q.cr fun _ => 1) +
      ((sr2lake3sStArgs (sr2lnkrtTuLayINV B0 z) ((numJ / nP + 1) * nPv) B0 PB [POOL, numJ, nP, nPv]).length + 2 +
        sr2lnkrtTuChBInvZT ((numJ / nP + 1) * nPv) +
      (([(sr2lnkrtTuLayINV B0 z : ℤ), (numJ : ℤ), (B0 : ℤ), (PB : ℤ)] : List ℤ).length + 2 +
        sr2lnkrtTuXsT numJ (sr2lnkrtTuJiAdT numJ nP) +
      ((sr2lake3sStArgs (sr2lnkrtTuLayJOF B0 z) (1 * (sr2lnkrtTuXpV Q.cj fun _ => 1) h.nT) B0 PB (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) (sr2lnkrtTuLayOJ B0 z) h.nT 1)).length
        + 2 + sr2lnkrtTuAsENBFrTO (sr2lnkreΛ L) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) FTl OTl h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreTbR L nc) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) nbO Zb (sr2lnkrtTuXpV Q.cj fun _ => 1) + 2))))) ≤ Tb
  mtIn : ∀ (μ3 : ℕ → ℤ), (∃ qf : ℕ → ℕ, (∀ τ < z.nT, qf τ < z.nE ∧ tau (qf τ) = τ) ∧ (∀ τ, z.nT ≤ τ → qf τ = 0) ∧ Sr2lnkrtTuChBPost PB D B0 E μ1 μ3 h z (sr2lnkrtTuXpV Q.cr fun _ => 1) (sr2lnkrtTuXpV Q.cn fun _ => 1) (sr2lnkrtTuXpV Q.cj fun _ => 1) qf (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (Q.mkT qf) (Q.mkX qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) (fun τ ρ β k => sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) Q.cr Q.cn Q.cj
        (sr2lnkrtTuAsGL4RclV (sr2lnkreΛ L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks dg (Q.mkT qf) (Q.mkX qf) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card) (sr2lnkrtTuXpV Q.cr fun _ => 1) lamx)
        (sr2lnkrtTuChBFrVofV (sr2lnkreΛ L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks dg (Q.mkX qf) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card) (sr2lnkrtTuXpV Q.cr fun _ => 1))
        (sr2lnkrtTuChBFrInv π nP)
        (sr2lnkrtTuChBFrJofV (sr2lnkrtTuChBFrInv π nP) (sr2lnkreΛ L) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) FTl OTl h (sr2lnkreΓ hk hL nc om η N es).ks dg (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)))) → Mt μ3

/-- **The one residual structure of TP14.** -/
structure Sr2lnkrtTuAsTP14Res (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (Mfr Mb Mt : (ℕ → ℤ) → Prop) (Tfr Tb : ℕ) : Type where
  hd4 : d + 4 < lim.depth
  fr : ∀ μ1, Mfr μ1 → Sr2lnkrtTuAsTP14FrRes W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb μ1 Tfr
  mbIn : ∀ (μ1 μ2 : ℕ → ℤ), Mfr μ1 → (
    ∃ qf : ℕ → ℕ, (∀ τ < z.nT, qf τ < z.nE ∧ tau (qf τ) = τ) ∧ (∀ τ, z.nT ≤ τ → qf τ = 0) ∧
        Sr2lnkrtTuChAPost PB D B0 E μ1 μ2 (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) z
          (sr2lnkrtTuXpV Q.cr fun _ => 1) (sr2lnkrtTuXpV Q.cn fun _ => 1) (sr2lnkrtTuXpV Q.cj fun _ => 1)
          qf (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) (Q.k1 qf) (Q.mkT qf) (Q.mkX qf)
          (fun τ ρ β k => Q.wV qf τ ρ (3 * β + k)) (fun τ ρ β k => Q.nV qf τ ρ (3 * β + k))
          Q.cr Q.cn Q.cj) → Mb μ2
  b : ∀ μ2, Mb μ2 → ∃ μ1, Mfr μ1 ∧ Nonempty (Sr2lnkrtTuAsTP14BRes W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb Mt Tb μ1 μ2)




theorem sr2lnkrtTuAsTP14_ba_eq (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (offT pjT numJ nP nPv POOL : ℕ)
    (ho : offT = z.totW) (hj : pjT = z.totJ) :
    sr2lnkrtTuAsTP14BA PB B0 z h offT pjT numJ nP nPv POOL = sr2lnkrtTuAsTP12BArgs PB B0 z h numJ nP nPv POOL := by
  subst ho hj
  simp [sr2lnkrtTuAsTP14BA, sr2lnkrtTuAsTP14BA1, sr2lnkrtTuAsTP14BA2, sr2lnkrtTuAsTP14BA3, sr2lnkrtTuAsTP14BA4,
    sr2lnkrtTuAsTP14BA5, sr2lnkrtTuAsTP12BArgs, sr2lnkrtTuAsTP12BL, sr2lake3sStArgs]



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
# WP8a: stage memory invariants `Mfr Mb Mt Mu` and glue (`ModSr2LayNestedKindRamTuAsWP8a`)

Prefix `sr2lnkrtTuAsWP8`. Agent WP8, 2026-12-24.

## FINDING (for main/WP1): `hMfr` + `hMu` are inconsistent as stated
`hMfr : ∀ μ1, (∀ a < Scr, μ1 a = μ a) → Mfr μ1` only controls memory below `Scr`, but `hMu` demands
`Sr2lnkrtTuExt PB D B0 E μ μ4` (equality with `μ` at EVERY cell outside the layout and `[PB,PB+D)`, including cells `>= Scr`
and in `[E,PB)`). That is not derivable. Fix: the front is only ever called at the actual memory `μ`; take
`hMfr' : Mfr μ` with `Mfr := fun μ1 => μ1 = μ` (`sr2lnkrtTuAsWP8Mfr`, `_hMfr`), and the call lemma `TP13a` line ~454 uses
`hFr μ (hMfr') args hok` (no `hμ` agreement needed). All glue below is generic in `Mfr` with the hypothesis `hFo`
(`Mfr μ1 → μ1 = μ off the layout`), satisfied by `sr2lnkrtTuAsWP8Mfr`.
Also: `Mt` carries `ChACHolds μ3 doneIB` (the IB/RB/NL/PH/VOF/RCL tables before the IB stage). `mtIn` (TP14 BRes) must then
supply that Holds fact (from `ChBPost` + the ID cells, cf. NU1d `_holds`); `ChBPost` alone does not give IB/RB/NL/PH.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option linter.unusedVariables false

/-- The argument list of the IB stage's call. -/
def Sr2lnkrtTuAsWP8IBArgs (A n H PB : ℕ) (hv : List ℕ) (args : List ℤ) : Prop :=
  args = sr2lake3sStArgs A n H PB hv



/-- `Mb`: the memory is the `ChAPost` of a front call from an `Mfr` memory (data existential). -/
def sr2lnkrtTuAsWP8Mb (Mfr : (ℕ → ℤ) → Prop) (PB D B0 E : ℕ) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (μ2 : ℕ → ℤ) : Prop :=
  ∃ μ1, Mfr μ1 ∧ ∃ (off noff pj qf xv κv bv lv dw k1 : ℕ → ℕ) (mkT mkX : ℕ → ℕ → ℕ)
    (wd nd : ℕ → ℕ → ℕ → ℕ → ℕ) (cr cn cj : ℕ → ℕ),
    Sr2lnkrtTuChAPost PB D B0 E μ1 μ2 h z off noff pj qf xv κv bv lv dw k1 mkT mkX wd nd cr cn cj

theorem sr2lnkrtTuAsWP8_Mb_of_post {Mfr : (ℕ → ℤ) → Prop} {PB D B0 E : ℕ} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz}
    {μ1 μ2 : ℕ → ℤ} (hm : Mfr μ1) {off noff pj qf xv κv bv lv dw k1 : ℕ → ℕ} {mkT mkX : ℕ → ℕ → ℕ}
    {wd nd : ℕ → ℕ → ℕ → ℕ → ℕ} {cr cn cj : ℕ → ℕ}
    (hp : Sr2lnkrtTuChAPost PB D B0 E μ1 μ2 h z off noff pj qf xv κv bv lv dw k1 mkT mkX wd nd cr cn cj) :
    sr2lnkrtTuAsWP8Mb Mfr PB D B0 E h z μ2 :=
  ⟨μ1, hm, off, noff, pj, qf, xv, κv, bv, lv, dw, k1, mkT, mkX, wd, nd, cr, cn, cj, hp⟩

/-- `hMb`. -/
theorem sr2lnkrtTuAsWP8_hMb {Mfr : (ℕ → ℤ) → Prop} {PB D B0 E : ℕ} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz}
    (hO : h.O = sr2lnkrtTuLayOW B0) (hNO : h.NO = sr2lnkrtTuLayON B0 z) :
    ∀ μ2, sr2lnkrtTuAsWP8Mb Mfr PB D B0 E h z μ2 →
      μ2 (sr2lnkrtTuLayOW B0 + z.nT) = z.totW ∧ μ2 (sr2lnkrtTuLayON B0 z + z.nT) = z.totN ∧
        μ2 (sr2lnkrtTuLayOJ B0 z + z.nT) = z.totJ := by
  rintro μ2 ⟨μ1, -, off, noff, pj, qf, xv, κv, bv, lv, dw, k1, mkT, mkX, wd, nd, cr, cn, cj, hp⟩
  have hn : h.nT = z.nT := hp.lay.2.1
  refine ⟨?_, ?_, ?_⟩
  · have := hp.hOW h.nT le_rfl
    rw [hO, hn] at this
    rw [this, ← hn]; exact_mod_cast congrArg (fun x : ℕ => (x : ℤ)) hp.offEnd
  · have := hp.hON h.nT le_rfl
    rw [hNO, hn] at this
    rw [this, ← hn]; exact_mod_cast congrArg (fun x : ℕ => (x : ℤ)) hp.noffEnd
  · have := hp.hOJ h.nT le_rfl
    rw [hn] at this
    rw [this, ← hn]; exact_mod_cast congrArg (fun x : ℕ => (x : ℤ)) hp.pjEnd

/-- `Mt`: `Ext` from an `Mfr` start and the tables `doneIB` hold. -/
def sr2lnkrtTuAsWP8Mt (Mfr : (ℕ → ℤ) → Prop) (PB D B0 E : ℕ) (doneIB : List Sr2lnkrtTuChATab)
    (μ3 : ℕ → ℤ) : Prop :=
  (∃ μ1, Mfr μ1 ∧ Sr2lnkrtTuExt PB D B0 E μ1 μ3) ∧ Sr2lnkrtTuChACHolds μ3 doneIB

/-- `mtIn` (the post of the B stage gives `Mt`). -/
theorem sr2lnkrtTuAsWP8_Mt_of_post {Mfr : (ℕ → ℤ) → Prop} {PB D B0 E : ℕ} {doneIB : List Sr2lnkrtTuChATab}
    {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {μ1 μ3 : ℕ → ℤ} (hm : Mfr μ1)
    {off noff pj qf xv κv bv lv dw k1 : ℕ → ℕ} {mkT mkX : ℕ → ℕ → ℕ}
    {wd nd : ℕ → ℕ → ℕ → ℕ → ℕ} {cr cn cj : ℕ → ℕ} {rclv vofv : ℕ → ℕ → ℕ → ℕ} {inv0 : ℕ → ℕ} {jofv : ℕ → ℕ → ℕ}
    (hp : Sr2lnkrtTuChBPost PB D B0 E μ1 μ3 h z off noff pj qf xv κv bv lv dw k1 mkT mkX wd nd cr cn cj
      rclv vofv inv0 jofv)
    (hh : Sr2lnkrtTuChACHolds μ3 doneIB) : sr2lnkrtTuAsWP8Mt Mfr PB D B0 E doneIB μ3 :=
  ⟨⟨μ1, hm, hp.A.ext⟩, hh⟩



/-- `Mu` = the right-hand side of `hMu`. -/
def sr2lnkrtTuAsWP8Mu (PB D B0 E : ℕ) (μ : ℕ → ℤ) (done0 : List Sr2lnkrtTuChATab) (cell : ℕ) (FiIB : ℕ)
    (μ4 : ℕ → ℤ) : Prop :=
  μ4 cell = FiIB ∧ Sr2lnkrtTuExt PB D B0 E μ μ4 ∧ Sr2lnkrtTuChACHolds μ4 done0



end APSPResearch.Modular.SharedRows

namespace APSPResearch.Modular.SharedRows
/-- `hMb` instantiated at the TP14 front header (ties by `rfl`). -/
theorem sr2lnkrtTuAsWP8_hMb_lay {Mfr : (ℕ → ℤ) → Prop} {PB D B0 E : ℕ} (z : Sr2lnkrtTuSz)
    (P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ) :
    ∀ μ2, sr2lnkrtTuAsWP8Mb Mfr PB D B0 E (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) z μ2 →
      μ2 (sr2lnkrtTuLayOW B0 + z.nT) = z.totW ∧ μ2 (sr2lnkrtTuLayON B0 z + z.nT) = z.totN ∧
        μ2 (sr2lnkrtTuLayOJ B0 z + z.nT) = z.totJ :=
  sr2lnkrtTuAsWP8_hMb rfl rfl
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
# WP1e-a: strengthened scratch-window frame for the prologue (`ModSr2LayNestedKindRamTuAsWP1ea`)

Prefix `sr2lnkrtTuAsWP1e`. Agent WP1e, 2026-12-24.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 1000000 in
/-- **An expression as a procedure**: it returns the value of `e` at the arguments and keeps
every cell below the block. -/
theorem sr2lnkrtTuAsWP1e_rex_meets {lim : Limits} {P : Program} {dp p na pb iDiv iPow iLog PB D : ℕ}
    {e : Sr2lnkrexE} (hp : P[p]? = some (sr2lnkrexBody na pb iDiv iPow iLog e))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {args : List ℤ} {μ : ℕ → ℤ}
    (hlen : args.length = na) (hpb : pb < na) (hPB : args.getD pb 0 = (PB : ℤ))
    (hD : na + sr2lnkrexDep e ≤ D) (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hd : dp < lim.depth) (hnn : ∀ a ∈ args, 0 ≤ a)
    (hok : sr2lnkrexOk lim.word lim.space PB D (sr2lnkrtEdIn PB args μ) e
      (args.map Int.toNat)) :
    Meets lim P p dp args μ
      (10 * na + sr2lnkrexT (sr2lnkrtEdIn PB args μ) e (args.map Int.toNat) + 10)
      fun res μ' => res = (sr2lnkrexEv (sr2lnkrtEdIn PB args μ) e (args.map Int.toNat) : ℤ) ∧
        ∀ a, (a < PB ∨ PB + D ≤ a) → μ' a = μ a := by
  subst hlen
  set μ0 := sr2lnkrtEdIn PB args μ with hμ0
  have hR := sr2lnkrex_rel_args (PB := PB) (μ := μ) hnn
  have hsq := sr2lnkrex_spec (S := lim.space) (PB := PB) (D := D) e args.length _ _ _ μ0 hR
    (by omega) hok
  obtain ⟨hok', hT, ⟨g', ν', hrep, hv, hval, -⟩, hkeep⟩ := hsq μ0 ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hwf := sr2lnkrex_wf (D := D) e args.length (List.range args.length)
    (fun x hx => by have := List.mem_range.1 hx; omega) hD
  have hm := sr2lnkrtEdBw_meets (lim := lim) (dp := dp) (PB := PB) (D := D) hp hdiv hpow hlog
    rfl hpb hPB le_rfl (by have := sr2lnkrex_dep_pos e; omega)
    (by have := sr2lnkrex_dep_pos e; omega) hsp hsw hd hwf hok'
  rw [← hμ0] at hm
  refine hm.mono (by unfold sr2lnkrtEdBwT; omega) fun res μ' ⟨h1, h2⟩ => ⟨?_, fun a ha => ?_⟩
  · rw [h2, hrep.1 _ (by have := sr2lnkrex_dep_pos e; omega), hval]
  · rcases ha with ha | ha
    · rw [h1, hkeep a ha, hμ0, sr2lnkrtEd_in_out (Or.inl ha)]
    · have hdp := sr2lnkrex_dep_pos e
      rw [h1, hrep.2 a (Or.inr ha), congrFun hv a, hμ0, sr2lnkrtEd_in_out (Or.inr (by omega))]


theorem sr2lnkrtTuAsWP1e_ex3_meets {lim : Limits} {P : Program} {dp p iDiv iPow iLog x0 x1 PB D v T : ℕ}
    {μ : ℕ → ℤ} {e : Sr2lnkrexE} (hp : P[p]? = some (sr2lnkrexBody 3 2 iDiv iPow iLog e))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hG : Sr2lnkrexG lim.word lim.space PB D (sr2lnkrtEdIn PB [(x0 : ℤ), x1, PB] μ) e [x0, x1, PB] v T)
    (hD : 3 + sr2lnkrexDep e ≤ D) (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hd : dp < lim.depth) :
    Meets lim P p dp [(x0 : ℤ), x1, PB] μ (30 + T + 10)
      (fun r μ' => r = (v : ℤ) ∧ ∀ a, (a < PB ∨ PB + D ≤ a) → μ' a = μ a) := by
  have hmap : [(x0 : ℤ), x1, PB].map Int.toNat = [x0, x1, PB] := by simp
  have hG' := hG
  rw [← hmap] at hG'
  refine (sr2lnkrtTuAsWP1e_rex_meets (na := 3) (pb := 2) (PB := PB) (D := D) hp hdiv hpow hlog (by simp)
    (by norm_num) (by simp) hD hsp hsw hd (by simp) hG'.2.1).mono
    (by have := hG'.2.2; omega) fun r μ' ⟨h1, h2⟩ => ⟨?_, h2⟩
  rw [h1, hG'.1]


theorem sr2lnkrtTuAsWP1e_ex3Step {lim : Limits} {P : Program} {d p iDiv iPow iLog ja jb jS dst x0 x1 Scr D v T T' : ℕ}
    {loc μ : ℕ → ℤ} {e : Sr2lnkrexE} {s : Stmt} {Q : State → Prop}
    (hp : P[p]? = some (sr2lnkrexBody 3 2 iDiv iPow iLog e))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) (hl : loc ja = x0 ∧ loc jb = x1 ∧ loc jS = Scr)
    (hG : ∀ μ'' : ℕ → ℤ, (∀ a < Scr, μ'' a = μ a) →
      Sr2lnkrexG lim.word lim.space Scr D (sr2lnkrtEdIn Scr [(x0 : ℤ), x1, Scr] μ'') e [x0, x1, Scr] v T)
    (hD : 3 + sr2lnkrexDep e ≤ D) (hsp : Scr + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hd : d + 1 < lim.depth)
    (h : ∀ μ' : ℕ → ℤ, (∀ a, (a < Scr ∨ Scr + D ≤ a) → μ' a = μ a) →
      Ends lim P d s ⟨Function.update loc dst (v : ℤ), μ'⟩ T' Q) :
    Ends lim P d (.call p ([ja, jb, jS].map Expr.var) dst ;; s) ⟨loc, μ⟩ (3 + 2 + (30 + T + 10) + T') Q := by
  have hm : Meets lim P p (d + 1) [(x0 : ℤ), x1, Scr] μ (30 + T + 10)
      (fun r μ' => r = (v : ℤ) ∧ ∀ a, (a < Scr ∨ Scr + D ≤ a) → μ' a = μ a) :=
    sr2lnkrtTuAsWP1e_ex3_meets hp hdiv hpow hlog (hG μ (fun _ _ => rfl)) hD hsp hsw hd
  have hl' : [ja, jb, jS].map loc = [(x0 : ℤ), x1, Scr] := by
    simp [hl.1, hl.2.1, hl.2.2]
  have := sr2lnkrtTuAsTDP_callThen (js := [ja, jb, jS]) (dst := dst) (T' := T') hm hl' (by omega)
    (fun r μ' hr => by rw [hr.1]; exact h μ' hr.2)
  simpa using this

theorem sr2lnkrtTuAsWP1e_divStep {lim : Limits} {P : Program} {d pdiv iDiv iPow iLog ja jb jS dst x y Scr T' : ℕ}
    {loc μ : ℕ → ℤ} {s : Stmt} {Q : State → Prop}
    (hp : P[pdiv]? = some (sr2lnkrtTuAsTDPDivBody iDiv iPow iLog))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) (hl : loc ja = x ∧ loc jb = y ∧ loc jS = Scr) (hy : 1 ≤ y)
    (hx : (x : ℤ) ≤ lim.word) (hyW : (y : ℤ) ≤ lim.word) (hScr : (Scr : ℤ) ≤ lim.word)
    (hW : ((16 * (x + y + 2) : ℕ) : ℤ) ≤ lim.word)
    (hsp : Scr + (3 + sr2lnkrtTuAsTDPDivD) ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hd : d + 1 < lim.depth)
    (h : ∀ μ' : ℕ → ℤ, (∀ a, (a < Scr ∨ Scr + (3 + sr2lnkrtTuAsTDPDivD) ≤ a) → μ' a = μ a) →
      Ends lim P d s ⟨Function.update loc dst ((x / y : ℕ) : ℤ), μ'⟩ T' Q) :
    Ends lim P d (.call pdiv ([ja, jb, jS].map Expr.var) dst ;; s) ⟨loc, μ⟩
      (3 + 2 + (30 + (15 + 15 + sr2lnkrexmLdT x y) + 10) + T') Q :=
  sr2lnkrtTuAsWP1e_ex3Step (D := 3 + sr2lnkrtTuAsTDPDivD) hp hdiv hpow hlog hl
    (fun μ'' _ => sr2lnkrtTuAsTDP_divG hy hx hyW hScr hW) le_rfl hsp hsw hd h


set_option maxHeartbeats 4000000 in
/-- **Stage A.** From locals `c + i = (P, numJ, nP, Scr)` the block ends within
`60 + (75 + LdT nTg nF) + (75 + LdT numJ nP) + 30 + (45 + Tpv)` steps with locals `c + i`, `i < 19` equal to `sr2lnkrtTuAsTDPA19`,
every other local unchanged, memory unchanged below `Scr` (the divisions and `PV` use the scratch block `[Scr, ..)`). -/
theorem sr2lnkrtTuAsWP1e_stageA {lim : Limits} {P' : Program} {d : ℕ} {μ loc : ℕ → ℤ}
    (c M P numJ nP Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv : ℕ) {ePV : Sr2lnkrexE}
    (hpd : P'[pdiv]? = some (sr2lnkrtTuAsTDPDivBody iDiv iPow iLog))
    (hpp : P'[ppv]? = some (sr2lnkrexBody 3 2 iDiv iPow iLog ePV))
    (hdiv : P'[iDiv]? = some srDivNatBody) (hpow : P'[iPow]? = some paPow2Body)
    (hlog : P'[iLog]? = some srLog2Body)
    (h2 : μ (P + (M + 2)) = t) (h3 : μ (P + (M + 3)) = Kc) (h9 : μ (P + (M + 9)) = nTg)
    (h11 : μ (P + (M + 11)) = nF) (h14 : μ (P + (M + 14)) = nB) (hpa : μ (P + 3) = PA)
    (hs : P + (M + 14) < lim.space) (hw0 : ((P + (M + 14) : ℕ) : ℤ) ≤ lim.word)
    (hwt : (t : ℤ) ≤ lim.word) (hwK : (Kc : ℤ) ≤ lim.word) (hwT : (nTg : ℤ) ≤ lim.word)
    (hwF : (nF : ℤ) ≤ lim.word) (hwB : ((3 * nB : ℕ) : ℤ) ≤ lim.word) (hwA : (PA : ℤ) ≤ lim.word)
    (hnF : 1 ≤ nF) (hnP : 1 ≤ nP) (hPA : 1 ≤ PA) (hnJ : (numJ : ℤ) ≤ lim.word) (hnPw : (nP : ℤ) ≤ lim.word)
    (hScr : (Scr : ℤ) ≤ lim.word)
    (hW1 : ((16 * (nTg + nF + 2) : ℕ) : ℤ) ≤ lim.word) (hW2 : ((16 * (numJ + nP + 2) : ℕ) : ℤ) ≤ lim.word)
    (hw1 : (((numJ / nP + 1) * PA : ℕ) : ℤ) ≤ lim.word) (hw2 : ((nF * (nTg / nF) : ℕ) : ℤ) ≤ lim.word)
    (hw3 : ((numJ / nP + 1 : ℕ) : ℤ) ≤ lim.word) (hw4 : (2 : ℤ) ≤ lim.word)
    (hsp : Scr + (3 + sr2lnkrtTuAsTDPDivD) ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hd : d + 1 < lim.depth)
    (hG : ∀ μ'' : ℕ → ℤ, (∀ a < Scr, μ'' a = μ a) →
      Sr2lnkrexG lim.word lim.space Scr Dpv (sr2lnkrtEdIn Scr [(P : ℤ), t, Scr] μ'') ePV [P, t, Scr] PV Tpv)
    (hD : 3 + sr2lnkrexDep ePV ≤ Dpv) (hDdiv : 3 + sr2lnkrtTuAsTDPDivD ≤ Dpv) (hspP : Scr + Dpv ≤ lim.space)
    (hin : ∀ i < 4, loc (c + i) = (sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA).getD i 0)
    {Q : State → Prop}
    (hQ : ∀ (loc' μ' : ℕ → ℤ), (∀ i < 19, loc' (c + i) = (sr2lnkrtTuAsTDPA19 P numJ nP Scr t Kc nTg nF nB PA PV).getD i 0) →
      (∀ i, (i < c ∨ c + 19 ≤ i) → loc' i = loc i) → (∀ a, (a < Scr ∨ Scr + Dpv ≤ a) → μ' a = μ a) → Q ⟨loc', μ'⟩) :
    Ends lim P' d (sr2lnkrtTuAsTDPStageA c M pdiv ppv) ⟨loc, μ⟩
      (60 + (75 + sr2lnkrexmLdT nTg nF) + (75 + sr2lnkrexmLdT numJ nP) + 30 + (45 + Tpv)) Q := by
  have hAV : ∀ i < 12, (sr2lnkrtTuAsTDPAVals P numJ nP Scr t Kc nTg nF nB PA).getD i 0 =
      (sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA).getD i 0 := by
    intro i hi
    unfold sr2lnkrtTuAsTDPAVals
    rw [List.getD_append _ _ _ _ (by simp [sr2lnkrtTuAsTDPRdVals]; omega)]
  have hA19 : ∀ i < 18, (sr2lnkrtTuAsTDPA19 P numJ nP Scr t Kc nTg nF nB PA PV).getD i 0 =
      (sr2lnkrtTuAsTDPAVals P numJ nP Scr t Kc nTg nF nB PA).getD i 0 := by
    intro i hi
    unfold sr2lnkrtTuAsTDPA19
    rw [List.getD_append _ _ _ _ (by simp [sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals]; omega)]
  unfold sr2lnkrtTuAsTDPStageA
  refine Ends.next 60 (sr2lnkrtTuAsTDP_rd c M P numJ nP Scr t Kc nTg nF nB PA h2 h3 h9 h11 h14 hpa hs hw0
    hwt hwK hwT hwF hwB hwA hin ?_) (by omega)
  intro loc1 hI1 hF1
  have hI1' : ∀ i < 12, loc1 (c + i) = (sr2lnkrtTuAsTDPAVals P numJ nP Scr t Kc nTg nF nB PA).getD i 0 :=
    fun i hi => by rw [hI1 i hi, hAV i hi]
  have hF1' : ∀ i, (i < c ∨ c + 19 ≤ i) → loc1 i = loc i := fun i hi => hF1 i (by omega)
  have e1 : loc1 (c + 6) = (nTg : ℤ) := by simpa [sr2lnkrtTuAsTDPRdVals] using hI1 6 (by norm_num)
  have e2 : loc1 (c + 7) = (nF : ℤ) := by simpa [sr2lnkrtTuAsTDPRdVals] using hI1 7 (by norm_num)
  have e3 : loc1 (c + 3) = (Scr : ℤ) := by simpa [sr2lnkrtTuAsTDPRdVals] using hI1 3 (by norm_num)
  have e4 : loc1 (c + 1) = (numJ : ℤ) := by simpa [sr2lnkrtTuAsTDPRdVals] using hI1 1 (by norm_num)
  have e5 : loc1 (c + 2) = (nP : ℤ) := by simpa [sr2lnkrtTuAsTDPRdVals] using hI1 2 (by norm_num)
  refine (sr2lnkrtTuAsWP1e_divStep (T' := 75 + sr2lnkrexmLdT numJ nP + 30 + (45 + Tpv)) hpd hdiv hpow hlog
    ⟨e1, e2, e3⟩ hnF (x := nTg) hwT hwF hScr hW1 hsp hsw hd ?_).mono (by omega) (fun _ h => h)
  intro μ2 hμ2
  have hI2 : ∀ i < 13, Function.update loc1 (c + 12) (((nTg / nF : ℕ)) : ℤ) (c + i) =
      (sr2lnkrtTuAsTDPAVals P numJ nP Scr t Kc nTg nF nB PA).getD i 0 :=
    sr2lnkrtTuAsTDP_upd_inv (n := 12) hI1' _ rfl
  have hF2 := sr2lnkrtTuAsTDP_upd_frame (n := 12) (m := 19) (by norm_num) hF1' (((nTg / nF : ℕ)) : ℤ)
  have f1 : Function.update loc1 (c + 12) (((nTg / nF : ℕ)) : ℤ) (c + 1) = (numJ : ℤ) := by
    rw [Function.update_of_ne (by omega)]; exact e4
  have f2 : Function.update loc1 (c + 12) (((nTg / nF : ℕ)) : ℤ) (c + 2) = (nP : ℤ) := by
    rw [Function.update_of_ne (by omega)]; exact e5
  have f3 : Function.update loc1 (c + 12) (((nTg / nF : ℕ)) : ℤ) (c + 3) = (Scr : ℤ) := by
    rw [Function.update_of_ne (by omega)]; exact e3
  refine (sr2lnkrtTuAsWP1e_divStep (T' := 30 + (45 + Tpv)) hpd hdiv hpow hlog
    ⟨f1, f2, f3⟩ hnP (x := numJ) hnJ hnPw hScr hW2 hsp hsw hd ?_).mono (by omega) (fun _ h => h)
  intro μ3 hμ3
  have hI3 : ∀ i < 14, Function.update (Function.update loc1 (c + 12) (((nTg / nF : ℕ)) : ℤ)) (c + 13)
      (((numJ / nP : ℕ)) : ℤ) (c + i) =
      (sr2lnkrtTuAsTDPAVals P numJ nP Scr t Kc nTg nF nB PA).getD i 0 :=
    sr2lnkrtTuAsTDP_upd_inv (n := 13) hI2 _ rfl
  have hF3 := sr2lnkrtTuAsTDP_upd_frame (n := 13) (m := 19) (by norm_num) hF2 (((numJ / nP : ℕ)) : ℤ)
  refine Ends.next 30 (sr2lnkrtTuAsTDP_der c P numJ nP Scr t Kc nTg nF nB PA hw1 hw2 hw3 hw4 hI3 ?_)
    (by omega)
  intro loc4 hI4 hF4
  have hF4' : ∀ i, (i < c ∨ c + 19 ≤ i) → loc4 i = loc i := fun i hi => by
    rw [hF4 i (by omega), hF3 i hi]
  have g1 : loc4 (c + 0) = (P : ℤ) := by simpa [sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] using hI4 0 (by norm_num)
  have g2 : loc4 (c + 4) = (t : ℤ) := by simpa [sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] using hI4 4 (by norm_num)
  have g3 : loc4 (c + 3) = (Scr : ℤ) := by simpa [sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] using hI4 3 (by norm_num)
  refine (sr2lnkrtTuAsWP1e_ex3Step (T' := 0) (D := Dpv) hpp hdiv hpow hlog
    (hl := ⟨g1, g2, g3⟩) (fun μ'' hμ'' => (hG μ'' (fun a ha => by rw [hμ'' a ha, hμ3 a (Or.inl ha), hμ2 a (Or.inl ha)]))) hD hspP hsw hd ?_).mono
    (by omega) (fun _ h => h)
  intro μ4 hμ4
  refine Ends.skip (hQ _ μ4 ?_ ?_ ?_)
  · have := sr2lnkrtTuAsTDP_upd_inv (loc := loc4) (c := c) (n := 18)
      (f := fun i => (sr2lnkrtTuAsTDPA19 P numJ nP Scr t Kc nTg nF nB PA PV).getD i 0)
      (fun i hi => by rw [hI4 i hi, hA19 i hi]) (PV : ℤ) (by simp [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals])
    exact this
  · exact sr2lnkrtTuAsTDP_upd_frame (n := 18) (m := 19) (by norm_num) hF4' _
  · intro a ha
    have hw : a < Scr ∨ Scr + (3 + sr2lnkrtTuAsTDPDivD) ≤ a := by omega
    rw [hμ4 a ha, hμ3 a hw, hμ2 a hw]


set_option maxHeartbeats 4000000 in
/-- `sr2lnkrtTuAsTDQ_pro` with an extra frame in the post. -/
theorem sr2lnkrtTuAsWP1e_pro {lim : Limits} {P' : Program} {d : ℕ} {μ loc : ℕ → ℤ}
    (c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv : ℕ) {ePV : Sr2lnkrexE}
    (hpd : P'[pdiv]? = some (sr2lnkrtTuAsTDPDivBody iDiv iPow iLog))
    (hpp : P'[ppv]? = some (sr2lnkrexBody 3 2 iDiv iPow iLog ePV))
    (hdiv : P'[iDiv]? = some srDivNatBody) (hpow : P'[iPow]? = some paPow2Body)
    (hlog : P'[iLog]? = some srLog2Body)
    (h2 : μ (P + (M + 2)) = t) (h3 : μ (P + (M + 3)) = Kc) (h9 : μ (P + (M + 9)) = nTg)
    (h11 : μ (P + (M + 11)) = nF) (h14 : μ (P + (M + 14)) = nB) (hpa : μ (P + 3) = PA)
    (hs : P + (M + 14) < lim.space) (hw0 : ((P + (M + 14) : ℕ) : ℤ) ≤ lim.word)
    (hwt : (t : ℤ) ≤ lim.word) (hwK : (Kc : ℤ) ≤ lim.word) (hwT : (nTg : ℤ) ≤ lim.word)
    (hwF : (nF : ℤ) ≤ lim.word) (hwB : ((3 * nB : ℕ) : ℤ) ≤ lim.word) (hwA : (PA : ℤ) ≤ lim.word)
    (hnF : 1 ≤ nF) (hnP : 1 ≤ nP) (hPA : 1 ≤ PA) (hnJ : (numJ : ℤ) ≤ lim.word) (hnPw : (nP : ℤ) ≤ lim.word) (hpO : (pO : ℤ) ≤ lim.word)
    (hScr : (Scr : ℤ) ≤ lim.word)
    (hW1 : ((16 * (nTg + nF + 2) : ℕ) : ℤ) ≤ lim.word) (hW2 : ((16 * (numJ + nP + 2) : ℕ) : ℤ) ≤ lim.word)
    (hw1 : (((numJ / nP + 1) * PA : ℕ) : ℤ) ≤ lim.word) (hw2 : ((nF * (nTg / nF) : ℕ) : ℤ) ≤ lim.word)
    (hw3 : ((numJ / nP + 1 : ℕ) : ℤ) ≤ lim.word) (hw4 : (2 : ℤ) ≤ lim.word)
    (hsp : Scr + (3 + sr2lnkrtTuAsTDPDivD) ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hd : d + 1 < lim.depth)
    (hG : ∀ μ'' : ℕ → ℤ, (∀ a < Scr, μ'' a = μ a) →
      Sr2lnkrexG lim.word lim.space Scr Dpv (sr2lnkrtEdIn Scr [(P : ℤ), t, Scr] μ'') ePV [P, t, Scr] PV Tpv)
    (hD : 3 + sr2lnkrexDep ePV ≤ Dpv) (hDdiv : 3 + sr2lnkrtTuAsTDPDivD ≤ Dpv) (hspP : Scr + Dpv ≤ lim.space)
    (hin : ∀ i < 4, loc (c + i) = (sr2lnkrtTuAsTDPRdVals P numJ nP Scr t Kc nTg nF nB PA).getD i 0)
    (EDG nE CLS nT TUP N B0 : ℕ) (z : Sr2lnkrtTuSz)
    (hz1 : z.nT = nT) (hz2 : z.nE = nE) (hz3 : z.nW = 3 * nB) (hz4 : z.totW = 0)
    (hz5 : z.totN = 0) (hz6 : z.totJ = 0) (hz7 : z.nInv = (numJ / nP + 1) * PA) (hz8 : z.nI = nTg / nF)
    (hz9 : z.nMK = nF * (nTg / nF))
    (hB0 : B0 = TUP + 1 + 16 * nT) (hwL : (sr2lnkrtTuLayEnd B0 z : ℤ) ≤ lim.word)
    (h16 : (16 : ℤ) ≤ lim.word)
    (hlE : loc (c + 19) = EDG) (hlU : loc (c + 23) = TUP) (hlN : loc (c + 24) = N)
    (h1 : 1 ≤ EDG) (hEs : EDG < lim.space) (hCs : CLS < lim.space) (hw1' : (1 : ℤ) ≤ lim.word)
    (hwE : (EDG : ℤ) ≤ lim.word) (hE : μ EDG = nE) (hC : μ (EDG - 1) = CLS) (hT : μ CLS = nT)
    (hwnE : (nE : ℤ) ≤ lim.word) (hwC : (CLS : ℤ) ≤ lim.word) (hwT' : (nT : ℤ) ≤ lim.word)
    (hEDs : EDG < Scr) (hCLSs : CLS < Scr)
    {Q : State → Prop}
    (hQ : ∀ (loc' μ' : ℕ → ℤ), (∀ i < 19, loc' (c + i) = (sr2lnkrtTuAsTDPA19 P numJ nP Scr t Kc nTg nF nB PA PV).getD i 0) →
      loc' (c + 20) = nE → loc' (c + 21) = CLS → loc' (c + 22) = nT →
      (∀ i < 30, loc' (c + 25 + i) = (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0) →
      (∀ i ∈ sr2lnkrtTuAsTDQKnown, loc' (c + 55 + i) = sr2lnkrtTuAsTDQSlot N nE EDG CLS (nTg / nF) nP pO i) →
      (∀ a, (a < Scr ∨ Scr + Dpv ≤ a) → μ' a = μ a) →
      (∀ i, (i < c ∨ i = c + 19 ∨ (c + 23 ≤ i ∧ i < c + 25) ∨ c + 85 ≤ i ∨ (c + 60 ≤ i ∧ i < c + 67) ∨ (c + 69 ≤ i ∧ i < c + 84)) → loc' i = loc i) → Q ⟨loc', μ'⟩) :
    Ends lim P' d (sr2lnkrtTuAsTDQPro c M pdiv ppv pO) ⟨loc, μ⟩
      ((60 + (75 + sr2lnkrexmLdT nTg nF) + (75 + sr2lnkrexmLdT numJ nP) + 30 + (45 + Tpv)) + 371) Q := by
  have g := fun i (hi : i < 19) => i
  unfold sr2lnkrtTuAsTDQPro
  refine Ends.mono (T := (60 + (75 + sr2lnkrexmLdT nTg nF) + (75 + sr2lnkrexmLdT numJ nP) + 30 + (45 + Tpv)) + 371) ?_
    le_rfl fun _ h => h
  refine Ends.next (60 + (75 + sr2lnkrexmLdT nTg nF) + (75 + sr2lnkrexmLdT numJ nP) + 30 + (45 + Tpv))
    (sr2lnkrtTuAsWP1e_stageA c M P numJ nP Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv hpd hpp hdiv hpow hlog
      h2 h3 h9 h11 h14 hpa hs hw0 hwt hwK hwT hwF hwB hwA hnF hnP hPA hnJ hnPw hScr hW1 hW2 hw1 hw2 hw3 hw4 hsp hsw hd
      hG hD hDdiv hspP hin ?_) (by omega)
  intro loc1 μ1 hI hF hμ
  have gv : ∀ i (hi : i < 19), loc1 (c + i) = (sr2lnkrtTuAsTDPA19 P numJ nP Scr t Kc nTg nF nB PA PV).getD i 0 := hI
  refine Ends.mono (sr2lnkrtTuAsTP13_p1b (lim := lim) (P := P') (d := d) (loc := loc1) (μ := μ1) c nP pO (3 * nB) (nTg / nF)
    ((numJ / nP + 1) * PA) (nF * (nTg / nF)) EDG nE CLS nT TUP N B0 z hz1 hz2 hz3 hz4 hz5 hz6 hz7 hz8 hz9 hB0 hwL h16 hnP hnPw hpO
    (by simpa [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] using gv 2 (by norm_num))
    (by simpa [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] using gv 10 (by norm_num))
    (by simpa [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] using gv 12 (by norm_num))
    (by simpa [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] using gv 16 (by norm_num))
    (by simpa [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals] using gv 17 (by norm_num))
    (by rw [hF _ (by omega)]; exact hlE) (by rw [hF _ (by omega)]; exact hlU) (by rw [hF _ (by omega)]; exact hlN)
    h1 hEs hCs hw1' hwE (by rw [hμ _ (Or.inl hEDs)]; exact hE) (by rw [hμ _ (Or.inl (by omega))]; exact hC) (by rw [hμ _ (Or.inl hCLSs)]; exact hT)
    hwnE hwC hwT' ?_) (by omega) fun _ h => h
  intro loc2 e1 e2 e3 e4 e5 e6
  refine hQ loc2 μ1 (fun i hi => ?_) e1 e2 e3 e4 e5 hμ (fun i hi => ?_)
  · rw [e6 (c + i) (by omega), gv i hi]
  · rw [e6 i (by omega)]; exact hF i (by omega)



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
# ASM bucket I: the ID-address fix (`ModSr2LayNestedKindRamTuAsASMIa`)

Prefix `sr2lnkrtTuAsASMI`. Agent I, 2026-12-24.

PROBLEM: `TD12Pre.idl : loc (c+54) = pl.ID` cannot hold at the prologue post, since `c+54 = q.End = LayEnd` while `pl.ID = LayDWE + nE*nW`.
DESIGN (approved by main): `c+54` is dead after the QU block (readers: TP13b lamB set, TD6a tail block (both earlier), TD12 stages 7,17,18 (want ID);
the header `TD8HW` never reads it). So one extra set block `PSets (ASMIIDSet c)` = `[(c+54, v(c+45) +' v(c+27) *' v(c+28))]` (DWE + nE*nW) is inserted
between `PSets (QUSets ..)` and `PSets (TD12Sets c K)`. `TD12Pre`/`TD12Sets`/`TD12_meets`/WP7 files are UNCHANGED.
Changed statements (WP1ca `_s3`, `_meets`; WP1cb `Pro`, `_pro_ends`; WP1cc `Res`):
* `hTie : TD12Pre c (sr2lnkrtTuAsASMIIdeal c q u B0 (LayOW B0) pl.ID) h B0 pl` (Ideal = `Function.update (TD13Ideal ..) (c+54) pl.ID`).
* new `hID : (pl.ID : ℤ) = (TDPLayVals B0 z).getD 20 0 + (TDPLayVals B0 z).getD 2 0 * (TDPLayVals B0 z).getD 3 0` (DWE + nE*nW) and `hbID : (pl.ID : ℤ) + 16 ≤ lim.word`.
* body: `... ;; PSets (QUSets) ;; (PSets (ASMIIDSet c) ;; (PSets (TD12Sets c K) ;; tailS))`; time `340 -> 360` in `_meets`, `3060 -> 3080` in `_pro_ends`/`TM`.
Lemmas here: `IDe`, `Ideal`, `_HW_ne`, `_hdr`, `_pre`. (Final design: the three overwrites c+54, c+61, c+62 live in the WP1c IB set block, see WP1ca.)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

/-- The ID address `DWE + nE * nW` (locals `c+45`, `c+27`, `c+28`). -/
def sr2lnkrtTuAsASMIIDe (c : ℕ) : Expr := v (c + 45) +' v (c + 27) *' v (c + 28)

/-- The tie valuation: the old Ideal with `c+54 := pl.ID`. -/
def sr2lnkrtTuAsASMIIdeal (c : ℕ) (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn) (B0 OW ID CR CJ : ℕ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update (sr2lnkrtTuAsTD13Ideal c q u B0 OW) (c + 54) (ID : ℤ)) (c + 61) (CR : ℤ))
    (c + 62) (CJ : ℤ)

theorem sr2lnkrtTuAsASMI_HW_ne {c jFR jPOOL : ℕ} (h1 : jFR ≠ c + 54) (h2 : jPOOL ≠ c + 54) (s : ℕ) (h3 : 3 ≤ s)
    (hs : s < 99) : sr2lnkrtTuAsTD8HW c jFR jPOOL s ≠ c + 54 := by
  unfold sr2lnkrtTuAsTD8HW
  by_cases e3 : s = 3
  · rw [if_pos e3]; omega
  rw [if_neg e3]
  by_cases e4 : s = 4
  · rw [if_pos e4]; omega
  rw [if_neg e4]
  by_cases e5 : s = 5
  · rw [if_pos e5]; omega
  rw [if_neg e5]
  by_cases e6 : s = 6
  · rw [if_pos e6]; omega
  rw [if_neg e6]
  by_cases e7 : s = 7
  · rw [if_pos e7]; omega
  rw [if_neg e7]
  by_cases e8 : s = 8
  · rw [if_pos e8]; omega
  rw [if_neg e8]
  by_cases e9 : s = 9
  · rw [if_pos e9]; omega
  rw [if_neg e9]
  by_cases e10 : s = 10
  · rw [if_pos e10]; omega
  rw [if_neg e10]
  by_cases e11 : s = 11
  · rw [if_pos e11]; omega
  rw [if_neg e11]
  by_cases e12 : s = 12
  · rw [if_pos e12]; omega
  rw [if_neg e12]
  by_cases e13 : s = 13
  · rw [if_pos e13]; omega
  rw [if_neg e13]
  by_cases e14 : s = 14
  · rw [if_pos e14]; omega
  rw [if_neg e14]
  by_cases e15 : s = 15
  · rw [if_pos e15]; omega
  rw [if_neg e15]
  by_cases e16 : s = 16
  · rw [if_pos e16]; omega
  rw [if_neg e16]
  by_cases e17 : s = 17
  · rw [if_pos e17]; omega
  rw [if_neg e17]
  by_cases e18 : s = 18
  · rw [if_pos e18]; omega
  rw [if_neg e18]
  by_cases e19 : s = 19
  · rw [if_pos e19]; omega
  rw [if_neg e19]
  by_cases e20 : s = 20
  · rw [if_pos e20]; omega
  rw [if_neg e20]
  by_cases e21 : s = 21
  · rw [if_pos e21]; omega
  rw [if_neg e21]
  by_cases e22 : s = 22
  · rw [if_pos e22]; omega
  rw [if_neg e22]
  by_cases e23 : s = 23
  · rw [if_pos e23]; omega
  rw [if_neg e23]
  by_cases e24 : s = 24
  · rw [if_pos e24]; omega
  rw [if_neg e24]
  by_cases e25 : s = 25
  · rw [if_pos e25]; omega
  rw [if_neg e25]
  by_cases e26 : s = 26
  · rw [if_pos e26]; omega
  rw [if_neg e26]
  by_cases e27 : s = 27
  · rw [if_pos e27]; omega
  rw [if_neg e27]
  by_cases e28 : s = 28
  · rw [if_pos e28]; omega
  rw [if_neg e28]
  by_cases e29 : s = 29
  · rw [if_pos e29]; omega
  rw [if_neg e29]
  by_cases e30 : s = 30
  · rw [if_pos e30]; omega
  rw [if_neg e30]
  by_cases e31 : s = 31
  · rw [if_pos e31]; omega
  rw [if_neg e31]
  by_cases e32 : s = 32
  · rw [if_pos e32]; omega
  rw [if_neg e32]
  by_cases e33 : s = 33
  · rw [if_pos e33]; omega
  rw [if_neg e33]
  by_cases e34 : s = 34
  · rw [if_pos e34]; omega
  rw [if_neg e34]
  omega

/-- The header facts survive the ID set. -/
theorem sr2lnkrtTuAsASMI_hdr {c jFR jPOOL : ℕ} {loc loc' : ℕ → ℤ} {h : Sr2lnkrtTuHv} (h1 : jFR ≠ c + 54) (h2 : jPOOL ≠ c + 54)
    (hh : Sr2lnkrtTuAsTD8Hdr c jFR jPOOL loc h) (hf : ∀ x, x ≠ c + 54 → loc' x = loc x) :
    Sr2lnkrtTuAsTD8Hdr c jFR jPOOL loc' h := by
  intro s h3 hs
  rw [hf _ (sr2lnkrtTuAsASMI_HW_ne h1 h2 s h3 (by simpa [sr2lnkrtTuLayK] using hs))]
  exact hh s h3 hs

section
variable {numR numJ nPv : ℕ}

/-- `Pre` at the post-overwrite locals (`c+54, c+61, c+62` overwritten), from the QT/QU posts away from those, and the primed tie. -/
theorem sr2lnkrtTuAsASMI_pre {c : ℕ} {loc : ℕ → ℤ} {h : Sr2lnkrtTuHv} {B0 OW : ℕ} {pl : Sr2lnkrtTuTLPl numR numJ nPv}
    {q : Sr2lnkrtTuAsTDQTIn} {u : Sr2lnkrtTuAsTDQUIn}
    (hT : ∀ x ∈ (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown c, x ≠ c + 54 → x ≠ c + 61 → x ≠ c + 62 →
      loc x = sr2lnkrtTuAsTDQTTgt c q x)
    (hU : ∀ x ∈ (sr2lnkrtTuAsTDQUSets c u.nGc).map Prod.fst ++ sr2lnkrtTuAsTDQUKnown c, loc x = sr2lnkrtTuAsTDQUTgt c u x)
    (h25 : loc (c + 25) = B0) (h35 : loc (c + 35) = OW) (h54 : loc (c + 54) = (pl.ID : ℤ))
    (h61 : loc (c + 61) = (pl.CRa : ℤ)) (h62 : loc (c + 62) = (pl.CJa : ℤ))
    (hTie : Sr2lnkrtTuAsTD12Pre c (sr2lnkrtTuAsASMIIdeal c q u B0 OW pl.ID pl.CRa pl.CJa) h B0 pl) :
    Sr2lnkrtTuAsTD12Pre c loc h B0 pl := by
  refine sr2lnkrtTuAsTD13_preCongr (fun k hk => ?_) hTie
  by_cases hk54 : k = 54
  · subst hk54; simp [sr2lnkrtTuAsASMIIdeal, h54]
  by_cases hk61 : k = 61
  · subst hk61; simp [sr2lnkrtTuAsASMIIdeal, h61]
  by_cases hk62 : k = 62
  · subst hk62; simp [sr2lnkrtTuAsASMIIdeal, h62]
  unfold sr2lnkrtTuAsASMIIdeal
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  unfold sr2lnkrtTuAsTD13Ideal
  rcases sr2lnkrtTuAsTD13_keys k hk with e | e | e | e
  · subst e; simp [h25]
  · subst e; simp [h35]
  · have hk1 : c + k ≠ c + 25 := by
      simp only [sr2lnkrtTuAsTD13UOwn, List.mem_cons, List.not_mem_nil, or_false] at e; omega
    have hk2 : c + k ≠ c + 35 := by
      simp only [sr2lnkrtTuAsTD13UOwn, List.mem_cons, List.not_mem_nil, or_false] at e; omega
    rw [if_neg hk1, if_neg hk2, if_pos ⟨k, e, rfl⟩]
    exact hU _ (sr2lnkrtTuAsTD13_mem_U c k e _)
  · have hd : ∀ k ∈ sr2lnkrtTuAsTD13TKeys, k ≠ 25 ∧ k ≠ 35 ∧ k ∉ sr2lnkrtTuAsTD13UOwn := by decide
    obtain ⟨d1, d2, d3⟩ := hd k e
    have hn : ¬ ∃ k' ∈ sr2lnkrtTuAsTD13UOwn, c + k = c + k' := by
      rintro ⟨k', hk', hkk⟩
      exact d3 (by have : k = k' := by omega
                   exact this ▸ hk')
    rw [if_neg (by omega), if_neg (by omega), if_neg hn]
    exact hT _ (sr2lnkrtTuAsTD13_mem_T c k e q _ _) (by omega) (by omega) (by omega)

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
Prefix `sr2lnkrtTuAsASMW`. 2026-12-24. See the docstring of `ModSr2LayNestedKindRamTuAsASMWa` for the finding.
`sr2lnkrtTuAsTD12_safe` / `_meets` take `hsrc : ∀ x ∈ [c, c+170), 0 <= loc x ∧ loc x + 16 <= word`, but their proofs
use `hsrc` only at `c + j`, `j ∈ [1, 12, 26, 27, 60, 125, 137, 151]`.  The primed versions below assume exactly these
(`Sr2lnkrtTuAsASMWSrc`); in particular `loc (c+126) (= T_TAB)`, `loc (c+128) (= E_I)`, `loc (c+129) (= E_D)` need no word bound.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch.Modular.SharedRows

open Light

/-- The eight source offsets actually read with arithmetic by the TD12 set block. -/
def sr2lnkrtTuAsASMWJ : List ℕ := [1, 12, 26, 27, 60, 125, 137, 151]

def Sr2lnkrtTuAsASMWSrc (c : ℕ) (loc : ℕ → ℤ) (W : ℤ) : Prop :=
  ∀ j ∈ sr2lnkrtTuAsASMWJ, 0 ≤ loc (c + j) ∧ loc (c + j) + 16 ≤ W

set_option maxRecDepth 100000 in
theorem sr2lnkrtTuAsASMW_safe {lim : Limits} {μ loc : ℕ → ℤ} (c : ℕ)
    (hsrc : Sr2lnkrtTuAsASMWSrc c loc lim.word)
    (hw : (16 : ℤ) ≤ lim.word)
    (h1 : loc (c + 60) * loc (c + 26) ≤ lim.word) (h2 : 8 * loc (c + 26) ≤ lim.word)
    (h3 : 4 * loc (c + 151) ≤ lim.word) (h4 : 8 * loc (c + 27) ≤ lim.word) (h5 : 9 * loc (c + 27) ≤ lim.word)
    (h6 : loc (c + 12) * loc (c + 27) + 1 ≤ lim.word) :
    ∀ fs ∈ sr2lnkrtTuAsTD12F c, ∀ p ∈ fs, p.2.Safe lim ⟨loc, μ⟩ := by
  simp only [sr2lnkrtTuAsTD12F, sr2lnkrtTuAsTD12Hv, sr2lnkrtTuAsTD12Nil, sr2lnkrtTuAsTD12Pk, sr2lnkrtTuAsTD12Raw,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Expr.Safe, Expr.val, Op.eval, abs_le]
  have hs : ∀ j, j ∈ sr2lnkrtTuAsASMWJ → 0 ≤ loc (c + j) ∧ loc (c + j) + 16 ≤ lim.word := hsrc
  have e1 := hs 137 (by simp [sr2lnkrtTuAsASMWJ])
  have e2 := hs 27 (by simp [sr2lnkrtTuAsASMWJ])
  have e3 := hs 26 (by simp [sr2lnkrtTuAsASMWJ])
  have e4 := hs 125 (by simp [sr2lnkrtTuAsASMWJ])
  have e5 := hs 1 (by simp [sr2lnkrtTuAsASMWJ])
  have e6 := hs 151 (by simp [sr2lnkrtTuAsASMWJ])
  have p1 : 0 ≤ loc (c + 60) * loc (c + 26) := mul_nonneg (hs 60 (by simp [sr2lnkrtTuAsASMWJ])).1 e3.1
  have p2 : 0 ≤ loc (c + 12) * loc (c + 27) := mul_nonneg (hs 12 (by simp [sr2lnkrtTuAsASMWJ])).1 e2.1
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, true_and, and_true]
  omega

section pre
variable {numR numJ nPv : ℕ}

theorem sr2lnkrtTuAsASMW_td12_meets {lim : Limits} {P : Program} {d : ℕ} {μ loc : ℕ → ℤ} {c K jFR jPOOL jPB PB : ℕ}
    {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {B0 : ℕ} {pl : Sr2lnkrtTuTLPl numR numJ nPv}
    (hc : c ≠ 0) (h1 : jFR ≠ 0) (h2 : jPOOL ≠ 0) (hP : jPB ≠ 0) (hK : c + 170 ≤ K)
    (hF1 : jFR < K) (hF2 : jPOOL < K) (hPK : jPB < K)
    (hh : Sr2lnkrtTuAsTD8Hdr c jFR jPOOL loc h) (hz : h.nT = z.nT) (hPB : loc jPB = PB)
    (hpre : Sr2lnkrtTuAsTD12Pre c loc h B0 pl)
    (hsrc : Sr2lnkrtTuAsASMWSrc c loc lim.word) (hw : (16 : ℤ) ≤ lim.word)
    (p1 : loc (c + 60) * loc (c + 26) ≤ lim.word) (p2 : 8 * loc (c + 26) ≤ lim.word)
    (p3 : 4 * loc (c + 151) ≤ lim.word) (p4 : 8 * loc (c + 27) ≤ lim.word) (p5 : 9 * loc (c + 27) ≤ lim.word)
    (p6 : loc (c + 12) * loc (c + 27) + 1 ≤ lim.word) (Q : State → Prop)
    (hQ : ∀ loc' : ℕ → ℤ, Sr2lnkrtTuAsTD12Out c jFR jPOOL jPB K PB loc' h z B0 pl → Sr2lnkrtTuAsTD8Hdr c jFR jPOOL loc' h →
      (∀ x, (x < K ∨ K + 16 * 33 ≤ x) → loc' x = loc x) → Q ⟨loc', μ⟩) :
    Ends lim P d (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTD12Sets c K)) ⟨loc, μ⟩ 1500 Q := by
  refine Ends.mono (T := sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTD12Sets c K)) ?_ (sr2lnkrtTuAsTD12_cost c K) (fun _ h => h)
  refine sr2lnkrtTuAsTD12_block c K hK (sr2lnkrtTuAsASMW_safe c hsrc hw p1 p2 p3 p4 p5 p6) Q (fun loc' hpost hfr => ?_)
  have hh' := sr2lnkrtTuAsTD12_hdr_frame (by omega) hF1 hF2 hh (fun x hx => hfr x (Or.inl hx))
  have hPB' : loc' jPB = PB := by rw [hfr jPB (Or.inl hPK)]; exact hPB
  exact hQ loc' (sr2lnkrtTuAsTD12_out hc h1 h2 hP (by omega) hh' hpost hz hPB' hpre) hh' hfr

end pre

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
# Nested kind RAM, wTups tail: closed-form tail time, generic part (`ModSr2LayNestedKindRamTuAsTW2a`)

Prefix `sr2lnkrtTuAsTW`. Agent TW2.

## THE FINAL TAIL TIME (`ModSr2LayNestedKindRamTuAsTW2b`, `sr2lnkrtTuAsTW_tmt_le`)
`sr2lnkrtTuAsTMT PB h z B0 pl Tfin ≤ 40 * ((Z + 1) * Q) + Tfin` where (hypotheses of the theorem, see there)
* `B` bounds every block-count / long-division argument: `nT, nlNb, ei/ed/ph/lo/lv'.nb, ox.nb, st.nb, nG*nT, tt.nb, 4 nU + 4, 9 nE + 8`;
  `Q ≥ 2 * (Qb B) + SgMT2 Q' tT tE tP + qe + 20000 + 4500 (log2 B + 1)` with `Qb B = LdT (B+1) (B+1) + DcTm B ≤ 4500 (log2 (B+1) + 1)^2` (`AsTWQb_le`);
* `Z ≥` the element counts: `2, nE+1, nT, psEI/PH/LO/LV.c, (ox.nJ+1), (st.nJ+1)*psST.c, nG*nT*(N+1) [SIG], 8 nT, 4 nU, nE*(Ne+1) [edge stages], 8 nE, 9 nE, nLm*nE+1, 100`
  (`nU = FiIB`, `N` = SIG position count, `Ne` = edge position count);
* edge row times `D.tb ≤ (Ne+1) * qe` for `eg er en ec` (EGL: TW2c `_egl_le`; ERW `_erw_le`: `qe ≥ 2 tS + tF + 30 Cb + LdT X Y + 1500`;
  ENM `_enm_le`: `qe ≥ tS + tF + 4 LdT X Y + 1500`; ECL `_ecl_le`: `qe ≥ 400`).
Stage times that are NOT polylog x (polylog-size count): SIG (count `nG nT (N+1)`, `N = nktNPos`, per-position `SgMT2 Q = tP+tT+tE+90 Q+...`, `Q = N/DD`),
ERW/ENM (`nE (Ne+1)`, `Ne` = position count of an edge mask, per position `2 tS + tF + polylog`; `tS` = mask time of the RS/NS builders, `tF` = donor-bit time), EGL/ECL (`nE (Ne + 1)` formally,
real cost `nE * polylog`: take `Ne := 0` for these if the uniform `Z` is not wanted; the theorem uses one `Ne` for all four). Sort: `500 (nE+1)(log nE + 1) 9`; scatter `XsT nE 800 = 1720 nE + 10`.
All other stages (PS, NL, PK, CP, CZ, ST, TT, ITM, HD, SR, ET, GS, RZ) are (count + 1) * (polylog): lemmas `sr2lnkrtTuAsTW_r*` of this file.
Cost lemma pattern: `sr2lnkrtTuAsTCT Z Q = (Z + 1) * Q`; the tail adds the factor `40`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The polylog per-element envelope: `LdT (B+1) (B+1) + DcTm B` (both are quadratic in `log2 B`). -/
def sr2lnkrtTuAsTWQb (B : ℕ) : ℕ := sr2lnkrexmLdT (B + 1) (B + 1) + sr2lnkrtTuDcTm B

theorem sr2lnkrtTuAsTW_bqT_le {K n m t B : ℕ} (hn : n ≤ B) (hm : m ≤ B) :
    sr2lnkrtTuBqT K n m t ≤ 80 * K + sr2lnkrtTuAsTWQb B + t + 300 := by
  unfold sr2lnkrtTuBqT sr2lnkrtTuAsTWQb
  have h1 := sr2lnkrexm_ldT_mono (x := n + 1) (y := n + 1) (X := B + 1) (Y := B + 1) (by omega) (by omega)
  have h2 := sr2lnkrtTuDc_tm_mono hm
  omega

/-- Quadratic-in-`log2` closed form of the envelope (`L = Nat.log2 (B+1)`). -/
theorem sr2lnkrtTuAsTWQb_le (B : ℕ) : sr2lnkrtTuAsTWQb B ≤ 4500 * (Nat.log2 (B + 1) + 1) ^ 2 := by
  unfold sr2lnkrtTuAsTWQb sr2lnkrexmLdT sr2lnkrtTuDcTm sr2lake3BsT srLog2Steps
  have h : Nat.log2 B ≤ Nat.log2 (B + 1) := by
    rcases Nat.eq_zero_or_pos B with h0 | h0
    · subst h0; simp
    · exact (Nat.le_log2 (by omega)).2 (le_trans (Nat.log2_self_le (by omega)) (by omega))
  set L := Nat.log2 (B + 1)
  set l := Nat.log2 B
  have e1 : (l + 1) * (600 + 30 * l) ≤ (L + 1) * (600 + 30 * L) := Nat.mul_le_mul (by omega) (by omega)
  nlinarith [Nat.zero_le L, e1]

/-- Stage time with an inner time `tq ≤ (m + 1) * q1`. -/
theorem sr2lnkrtTuAsTW_kt_le {K' K n m tq q1 q : ℕ} (hq : tq ≤ (m + 1) * q1) (hqq : q1 + 100 + 10 * K + K' ≤ q) :
    K' + 6 + sr2lnkrtTuKT K n tq ≤ (n * (m + 1) + 1) * q := by
  unfold sr2lnkrtTuKT sr2lnkrtTuXfT sr2lake3FillT
  have h1 : n * tq ≤ n * ((m + 1) * q1) := Nat.mul_le_mul_left _ hq
  have h2 : n * (m + 1) * q1 ≤ n * (m + 1) * q := Nat.mul_le_mul_left _ (by omega)
  have h3 : n * (m + 1) * 70 ≤ n * (m + 1) * q := Nat.mul_le_mul_left _ (by omega)
  have h4 : n * 70 ≤ n * (m + 1) * 70 := by nlinarith [Nat.zero_le (n * m)]
  have : n * (tq + (10 * 3 + 10 + 30)) = n * tq + n * 70 := by ring
  have h5 : n * (m + 1) * q + q = (n * (m + 1) + 1) * q := by ring
  nlinarith

/-- Header-less stage (`XfT`). -/
theorem sr2lnkrtTuAsTW_xf_le {K' n m tq q1 q : ℕ} (hq : tq ≤ (m + 1) * q1) (hqq : q1 + 100 + K' ≤ q) :
    K' + 6 + sr2lnkrtTuXfT n tq ≤ (n * (m + 1) + 1) * q := by
  unfold sr2lnkrtTuXfT sr2lake3FillT
  have h1 : n * tq ≤ n * ((m + 1) * q1) := Nat.mul_le_mul_left _ hq
  have h2 : n * (m + 1) * q1 ≤ n * (m + 1) * q := Nat.mul_le_mul_left _ (by omega)
  have h3 : n * (m + 1) * 70 ≤ n * (m + 1) * q := Nat.mul_le_mul_left _ (by omega)
  have h4 : n * 70 ≤ n * (m + 1) * 70 := by nlinarith [Nat.zero_le (n * m)]
  have : n * (tq + (10 * 3 + 10 + 30)) = n * tq + n * 70 := by ring
  have h5 : n * (m + 1) * q + q = (n * (m + 1) + 1) * q := by ring
  nlinarith

/-- The stage call cost (arguments `4 + hv.length`, `+ 2`) plus the stage time. -/
def sr2lnkrtTuAsTWw (PB : ℕ) (s : Sr2lnkrtTuChAStg) : ℕ :=
  (sr2lake3sStArgs s.A s.n s.H PB s.hv).length + 2 + s.T

theorem sr2lnkrtTuAsTLT_le_sum (PB Tfin W : ℕ) (L : List Sr2lnkrtTuChAStg)
    (h : ∀ s ∈ L, sr2lnkrtTuAsTWw PB s ≤ W) : sr2lnkrtTuAsTLT PB Tfin L ≤ Tfin + L.length * W := by
  induction L with
  | nil => simp [sr2lnkrtTuAsTLT]
  | cons s L ih =>
    have h1 := h s (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    simp only [sr2lnkrtTuAsTLT, List.length_cons]
    unfold sr2lnkrtTuAsTWw at h1
    nlinarith

theorem sr2lnkrtTuAsTWw_eq (PB : ℕ) (s : Sr2lnkrtTuChAStg) : sr2lnkrtTuAsTWw PB s = s.hv.length + 6 + s.T := by
  unfold sr2lnkrtTuAsTWw sr2lake3sStArgs; simp

section stages

variable {numR numJ nPv : ℕ}

theorem sr2lnkrtTuAsTW_layK : sr2lnkrtTuLayK = 99 := rfl

/-- PS: `n` elements, polylog-free (`3400`). -/
theorem sr2lnkrtTuAsTW_rps (PB : ℕ) (h : Sr2lnkrtTuHv) (B0 : ℕ) (D : Sr2lnkrtTuTLPsD) (n : ℕ) :
    sr2lnkrtTuAsTWw PB (sr2lnkrtTuAsTLRps h B0 D n) ≤ (n * (0 + 1) + 1) * 9200 := by
  rw [sr2lnkrtTuAsTWw_eq]
  simp only [sr2lnkrtTuAsTLRps, sr2lnkrtTuHvL_len, sr2lnkrtTuAsTW_layK]
  exact sr2lnkrtTuAsTW_kt_le (m := 0) (q1 := 60 + 80 * 99) (by norm_num) (by omega)

/-- NL: `nT` elements. -/
theorem sr2lnkrtTuAsTW_rnl (PB : ℕ) (h : Sr2lnkrtTuHv) (B0 : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) {B : ℕ}
    (hn : pl.nlNb ≤ B) (hm : h.nT ≤ B) :
    sr2lnkrtTuAsTWw PB (sr2lnkrtTuAsTLRnl h B0 pl) ≤ (h.nT * (0 + 1) + 1) * (sr2lnkrtTuAsTWQb B + 9900) := by
  rw [sr2lnkrtTuAsTWw_eq]
  have := sr2lnkrtTuAsTW_bqT_le (K := sr2lnkrtTuLayK) (t := 200) hn hm
  rw [sr2lnkrtTuAsTW_layK] at this
  simp only [sr2lnkrtTuAsTLRnl, sr2lnkrtTuHvL_len]
  rw [sr2lnkrtTuAsTW_layK]
  exact sr2lnkrtTuAsTW_kt_le (m := 0) (q1 := sr2lnkrtTuAsTWQb B + 8520) (by rw [zero_add, one_mul]; linarith) (by omega)

/-- PK: `nT + 1` elements. -/
theorem sr2lnkrtTuAsTW_rpk (PB : ℕ) (z : Sr2lnkrtTuSz) (B0 p A X Y : ℕ) (xs ys : ℕ → ℕ) :
    sr2lnkrtTuAsTWw PB (sr2lnkrtTuAsTLRpk z B0 p A X Y xs ys) ≤ ((z.nT + 1) * (0 + 1) + 1) * 700 := by
  rw [sr2lnkrtTuAsTWw_eq]
  simp only [sr2lnkrtTuAsTLRpk, List.length_cons, List.length_nil]
  have := sr2lnkrtTuAsTW_xf_le (K' := 53) (n := z.nT + 1) (m := 0) (tq := 500) (q1 := 500) (q := 700) (by omega) (by omega)
  omega

/-- CP / CZ: `nI` elements (inner `t ≤ 200`). -/
theorem sr2lnkrtTuAsTW_rcp (PB : ℕ) (h : Sr2lnkrtTuHv) (B0 : ℕ) (D : Sr2lnkrtTuTLCpD) (offA nI : ℕ) {B : ℕ}
    (hn : D.nb ≤ B) (hB : 1 ≤ B) :
    sr2lnkrtTuAsTWw PB (sr2lnkrtTuAsTLRcp h B0 D offA nI) ≤ (nI * (0 + 1) + 1) * (sr2lnkrtTuAsTWQb B + 9900) := by
  rw [sr2lnkrtTuAsTWw_eq]
  have := sr2lnkrtTuAsTW_bqT_le (K := sr2lnkrtTuLayK) (t := 100) hn hB
  rw [sr2lnkrtTuAsTW_layK] at this
  simp only [sr2lnkrtTuAsTLRcp, sr2lnkrtTuHvL_len]
  rw [sr2lnkrtTuAsTW_layK]
  exact sr2lnkrtTuAsTW_kt_le (m := 0) (q1 := sr2lnkrtTuAsTWQb B + 8520) (by rw [zero_add, one_mul]; linarith) (by omega)

theorem sr2lnkrtTuAsTW_rcz (PB : ℕ) (h : Sr2lnkrtTuHv) (B0 : ℕ) (D : Sr2lnkrtTuTLCpD) (offA nI : ℕ) {B : ℕ}
    (hn : D.nb ≤ B) (hB : 1 ≤ B) :
    sr2lnkrtTuAsTWw PB (sr2lnkrtTuAsTLRcz h B0 D offA nI) ≤ (nI * (0 + 1) + 1) * (sr2lnkrtTuAsTWQb B + 9900) := by
  rw [sr2lnkrtTuAsTWw_eq]
  have := sr2lnkrtTuAsTW_bqT_le (K := sr2lnkrtTuLayK) (t := 200) hn hB
  rw [sr2lnkrtTuAsTW_layK] at this
  simp only [sr2lnkrtTuAsTLRcz, sr2lnkrtTuHvL_len]
  rw [sr2lnkrtTuAsTW_layK]
  exact sr2lnkrtTuAsTW_kt_le (m := 0) (q1 := sr2lnkrtTuAsTWQb B + 8520) (by rw [zero_add, one_mul]; linarith) (by omega)

/-- ST: `(nJ + 1) * nI` elements. -/
theorem sr2lnkrtTuAsTW_rst (PB : ℕ) (h : Sr2lnkrtTuHv) (B0 : ℕ) (D : Sr2lnkrtTuTLStD) (offA nI : ℕ) {B : ℕ}
    (hn : D.nb ≤ B) (hB : 1 ≤ B) :
    sr2lnkrtTuAsTWw PB (sr2lnkrtTuAsTLRst h B0 D offA nI) ≤
      ((D.nJ + 1) * nI * (0 + 1) + 1) * (sr2lnkrtTuAsTWQb B + 9900) := by
  rw [sr2lnkrtTuAsTWw_eq]
  have := sr2lnkrtTuAsTW_bqT_le (K := sr2lnkrtTuLayK) (t := 300) hn hB
  rw [sr2lnkrtTuAsTW_layK] at this
  simp only [sr2lnkrtTuAsTLRst, sr2lnkrtTuHvL_len]
  rw [sr2lnkrtTuAsTW_layK]
  exact sr2lnkrtTuAsTW_kt_le (m := 0) (q1 := sr2lnkrtTuAsTWQb B + 8520) (by rw [zero_add, one_mul]; linarith) (by omega)

/-- TT: `8 nT` elements. -/
theorem sr2lnkrtTuAsTW_rtt (PB : ℕ) (h : Sr2lnkrtTuHv) (B0 : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) {B : ℕ}
    (hn : pl.tt.nb ≤ B) (hm : h.nT ≤ B) :
    sr2lnkrtTuAsTWw PB (sr2lnkrtTuAsTLRtt h B0 pl) ≤ (8 * h.nT * (0 + 1) + 1) * (sr2lnkrtTuAsTWQb B + 10400) := by
  rw [sr2lnkrtTuAsTWw_eq]
  have := sr2lnkrtTuAsTW_bqT_le (K := sr2lnkrtTuLayK) (t := 600) hn hm
  rw [sr2lnkrtTuAsTW_layK] at this
  simp only [sr2lnkrtTuAsTLRtt, sr2lnkrtTuHvL_len]
  rw [sr2lnkrtTuAsTW_layK]
  exact sr2lnkrtTuAsTW_kt_le (m := 0) (q1 := sr2lnkrtTuAsTWQb B + 8820) (by rw [zero_add, one_mul]; linarith) (by omega)

/-- ITM: `4 nU` elements (`nU = FiIB`; header length `k ≤ 100`). -/
theorem sr2lnkrtTuAsTW_ritm (PB : ℕ) (h : Sr2lnkrtTuHv) (B0 : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) {B : ℕ}
    (hn : 4 * sr2lnkrtTuFiIB pl.lab h.nT + 4 ≤ B + 1) (hm : h.nT ≤ B) (hk : pl.itm.hv.length ≤ 100) :
    sr2lnkrtTuAsTWw PB (sr2lnkrtTuAsTLRitm h B0 pl) ≤
      (4 * sr2lnkrtTuFiIB pl.lab h.nT * (0 + 1) + 1) * (2 * sr2lnkrtTuAsTWQb B + 13000) := by
  rw [sr2lnkrtTuAsTWw_eq]
  have h1 := sr2lnkrexm_ldT_mono (x := 4 * sr2lnkrtTuFiIB pl.lab h.nT + 4) (y := 4 * sr2lnkrtTuFiIB pl.lab h.nT + 4)
    (X := B + 1) (Y := B + 1) hn hn
  have h2 := sr2lnkrtTuDc_tm_mono hm
  simp only [sr2lnkrtTuAsTLRitm]
  refine sr2lnkrtTuAsTW_kt_le (m := 0) (q1 := 2 * sr2lnkrtTuAsTWQb B + 3300 + 80 * pl.itm.hv.length) ?_ (by omega)
  unfold sr2lnkrtTuIpT sr2lnkrtTuAsTWQb
  rw [zero_add, one_mul]
  omega

/-- ED (EGL / ERW / ENM / ECL): `nE (N + 1)` elements, edge row time `tb ≤ (N + 1) * qe`. -/
theorem sr2lnkrtTuAsTW_red (PB : ℕ) (h : Sr2lnkrtTuHv) (B0 : ℕ) (D : Sr2lnkrtTuTLEdD) (offA nE N qe : ℕ) {B : ℕ}
    (hn : nE ≤ B) (hb : D.tb ≤ (N + 1) * qe) :
    sr2lnkrtTuAsTWw PB (sr2lnkrtTuAsTLRed h B0 D offA nE) ≤
      (nE * (N + 1) + 1) * (sr2lnkrtTuAsTWQb B + qe + 11900) := by
  rw [sr2lnkrtTuAsTWw_eq]
  have := sr2lnkrtTuAsTW_bqT_le (K := sr2lnkrtTuLayK) (t := 400 + (400 + (400 + (400 + (200 + (400 + D.tb + 15) + 15) + 15) + 15) + 15) + 15) hn hn
  rw [sr2lnkrtTuAsTW_layK] at this
  simp only [sr2lnkrtTuAsTLRed, sr2lnkrtTuHvL_len]
  rw [sr2lnkrtTuAsTW_layK]
  refine sr2lnkrtTuAsTW_kt_le (m := N) (q1 := sr2lnkrtTuAsTWQb B + qe + 10620) ?_ (by omega)
  have e : (sr2lnkrtTuAsTWQb B + qe + 10620) * (N + 1) = sr2lnkrtTuAsTWQb B * (N + 1) + qe * (N + 1) + 10620 * (N + 1) := by ring
  have e2 : (N + 1) * qe = qe * (N + 1) := by ring
  nlinarith [Nat.zero_le N]

/-- HD: a short header `hd.length ≤ 37` (time `160 n + 20`). -/
theorem sr2lnkrtTuAsTW_rhd (PB B0 p A : ℕ) (hd : List ℕ) (hl : hd.length ≤ 37) :
    sr2lnkrtTuAsTWw PB (sr2lnkrtTuAsTLRhd B0 p A hd) ≤ (hd.length * (0 + 1) + 1) * 6200 := by
  rw [sr2lnkrtTuAsTWw_eq]
  simp only [sr2lnkrtTuAsTLRhd, List.length_nil]
  exact sr2lnkrtTuAsTW_xf_le (K' := 0) (m := 0) (q1 := 6020) (by omega) (by omega)

theorem sr2lnkrtTuAsTW_rrz (PB B0 p A n : ℕ) :
    sr2lnkrtTuAsTWw PB (sr2lnkrtTuAsTLRrz B0 p A n) ≤ (n * (0 + 1) + 1) * 200 := by
  rw [sr2lnkrtTuAsTWw_eq]
  simp only [sr2lnkrtTuAsTLRrz, List.length_nil]
  exact sr2lnkrtTuAsTW_xf_le (K' := 0) (m := 0) (q1 := 10) (by omega) (by omega)

/-- SR: `8 nE` elements. -/
theorem sr2lnkrtTuAsTW_rsr (PB : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) {B : ℕ} (hn : 8 * pl.nE + 8 ≤ B + 1) (hB : 8 ≤ B + 1) :
    sr2lnkrtTuAsTWw PB (sr2lnkrtTuAsTLRsr pl) ≤ (8 * pl.nE * (0 + 1) + 1) * (sr2lnkrtTuAsTWQb B + 5300) := by
  rw [sr2lnkrtTuAsTWw_eq]
  have h1 := sr2lnkrexm_ldT_mono (x := 8 * pl.nE + 8) (y := 8) (X := B + 1) (Y := B + 1) hn hB
  simp only [sr2lnkrtTuAsTLRsr, List.length_nil]
  refine sr2lnkrtTuAsTW_xf_le (K' := 0) (m := 0) (q1 := sr2lnkrtTuAsTWQb B + 5200) ?_ (by omega)
  unfold sr2lnkrtTuSrT sr2lnkrtTuAsTWQb
  rw [zero_add, one_mul]
  omega

/-- ET: `9 nE` elements. -/
theorem sr2lnkrtTuAsTW_ret (PB B0 : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) {B : ℕ} (hn : 9 * pl.nE ≤ B + 1) (hB : 9 ≤ B + 1) :
    sr2lnkrtTuAsTWw PB (sr2lnkrtTuAsTLRet B0 pl) ≤ (9 * pl.nE * (0 + 1) + 1) * (sr2lnkrtTuAsTWQb B + 3300) := by
  rw [sr2lnkrtTuAsTWw_eq]
  have h1 := sr2lnkrexm_ldT_mono (x := 9 * pl.nE) (y := 9) (X := B + 1) (Y := B + 1) hn hB
  simp only [sr2lnkrtTuAsTLRet, List.length_nil]
  refine sr2lnkrtTuAsTW_xf_le (K' := 0) (m := 0) (q1 := sr2lnkrtTuAsTWQb B + 3200) ?_ (by omega)
  unfold sr2lnkrtTuEtT sr2lnkrtTuAsTWQb
  rw [zero_add, one_mul]
  omega

/-- GsSt: `nE` elements. -/
theorem sr2lnkrtTuAsTW_rgs (PB : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) :
    sr2lnkrtTuAsTWw PB (sr2lnkrtTuAsTLRgs pl) ≤ (pl.nE * (0 + 1) + 1) * 800 := by
  rw [sr2lnkrtTuAsTWw_eq]
  simp only [sr2lnkrtTuAsTLRgs, List.length_nil]
  exact sr2lnkrtTuAsTW_xf_le (K' := 0) (m := 0) (q1 := 600) (by omega) (by omega)

end stages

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
# Nested kind RAM, wTups package: closed-form time of the FRONT chain, reduction (`ModSr2LayNestedKindRamTuAsNU4k`)

Prefix `sr2lnkrtTuAsNU4`. Agent NU4. The time in `sr2lnkrtTuAsGXTFB_front` (GX11) is
`(sr2lake3sStArgs REP nE B0 PB [EDGE]).length + 2 + QrT nE + ChACT PB (sr2lnkrtTuAsTLFL ..)`.
* `_chact_eq` : `ChACT PB L = AsTLT PB 2 L`.
* `_front_le` : if every stage of `L` has `AsTWw PB s ≤ (Z+1)*Q` and `L.length ≤ c` then `ChACT PB L ≤ 2 + c * ((Z+1)*Q)`.
* `_qrT_le` : `5 + 2 + QrT nE ≤ (nE+1) * 2000 ≤ (Z+1)*Q` when `nE ≤ Z`, `2000 ≤ Q`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsNU4_chact_eq (PB : ℕ) : ∀ L : List Sr2lnkrtTuChAStg,
    sr2lnkrtTuChACT PB L = sr2lnkrtTuAsTLT PB 2 L
  | [] => rfl
  | s :: L => by simp [sr2lnkrtTuChACT, sr2lnkrtTuAsTLT, sr2lnkrtTuAsNU4_chact_eq PB L]

theorem sr2lnkrtTuAsNU4_front_le (PB Z Q c : ℕ) (L : List Sr2lnkrtTuChAStg)
    (h : ∀ s ∈ L, sr2lnkrtTuAsTWw PB s ≤ (Z + 1) * Q) (hc : L.length ≤ c) :
    sr2lnkrtTuChACT PB L ≤ 2 + c * ((Z + 1) * Q) := by
  rw [sr2lnkrtTuAsNU4_chact_eq]
  have := sr2lnkrtTuAsTLT_le_sum PB 2 ((Z + 1) * Q) L h
  nlinarith [Nat.mul_le_mul_right ((Z + 1) * Q) hc]

theorem sr2lnkrtTuAsNU4_qrT_le (nE Z Q : ℕ) (hZ : nE ≤ Z) (hQ : 2000 ≤ Q) :
    (sr2lake3sStArgs 0 nE 0 0 [0]).length + 2 + sr2lnkrtTuQrT nE ≤ (Z + 1) * Q := by
  unfold sr2lnkrtTuQrT sr2lnkrtTuXsT sr2lnkrtTuSvT sr2lake3sStArgs
  have : (nE + 1) * 2000 ≤ (Z + 1) * Q := Nat.mul_le_mul (by omega) hQ
  simp only [List.length_append, List.length_cons, List.length_nil, List.map_nil, List.length_map]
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
If every size parameter is `≤ Y` (and the `log2` of every long-division argument is `≤ Y`), then
`ENB7Tw ≤ 10^6 (Y+1)^3` and `ENB12Td ≤ 10^6 (Y+1)^3` (cubic: `n * TS`, `TS = n * TR`). `Y = c (log2 N + 1)^k` in the package.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsTT_ldT_le {x y Y : ℕ} (hx : Nat.log2 x ≤ Y) (hy : Nat.log2 y ≤ Y) :
    sr2lnkrexmLdT x y ≤ 3000 * (Y + 1) ^ 2 := by
  unfold sr2lnkrexmLdT srLog2Steps
  generalize Nat.log2 x = a at hx ⊢
  generalize Nat.log2 y = b at hy ⊢
  nlinarith [Nat.zero_le Y, Nat.mul_le_mul hx hx]

theorem sr2lnkrtTuAsTT_TR_le {n len wm Y : ℕ} (hn : n ≤ Y) (hl : len ≤ Y) (hw : wm ≤ Y) :
    sr2lnkrexrTR n len wm ≤ 2300 * (Y + 1) := by
  unfold sr2lnkrexrTR; omega

theorem sr2lnkrtTuAsTT_TS_le {n len wm Y : ℕ} (hn : n ≤ Y) (hl : len ≤ Y) (hw : wm ≤ Y) :
    Sr2lnkrexG.sr2lnkrexrTS n len wm ≤ 3000 * (Y + 1) ^ 2 := by
  unfold Sr2lnkrexG.sr2lnkrexrTS
  have h1 := sr2lnkrtTuAsTT_TR_le hn hl hw
  have h2 : n * (sr2lnkrexrTR n len wm + 200) ≤ Y * (2300 * (Y + 1) + 200) := Nat.mul_le_mul hn (by omega)
  nlinarith [Nat.zero_le Y]

/-- `TEL` with an inner value time `tv ≤ Tv`. -/
theorem sr2lnkrtTuAsTT_TEL_le {n len wm V tv Tv Y : ℕ} (hn : n ≤ Y) (hl : len ≤ Y) (hw : wm ≤ Y) (hV : Nat.log2 V ≤ Y)
    (htv : tv ≤ Tv) :
    sr2lnkrexeTEL n len wm V tv ≤ 200 + Y * (Tv + 2300 * (Y + 1) + 3000 * (Y + 1) ^ 2 + 3000 * (Y + 1) ^ 2 + 450) := by
  unfold sr2lnkrexeTEL
  have h1 := sr2lnkrtTuAsTT_TR_le hn hl hw
  have h2 := sr2lnkrtTuAsTT_TS_le hn hl hw
  have h3 : sr2lnkrexmLdT V (2 ^ wm) ≤ 3000 * (Y + 1) ^ 2 :=
    sr2lnkrtTuAsTT_ldT_le hV (by rw [Nat.log2_two_pow]; exact hw)
  have h4 : n * (tv + sr2lnkrexrTR n len wm + Sr2lnkrexG.sr2lnkrexrTS n len wm + sr2lnkrexmLdT V (2 ^ wm) + 450) ≤
      Y * (Tv + 2300 * (Y + 1) + 3000 * (Y + 1) ^ 2 + 3000 * (Y + 1) ^ 2 + 450) := Nat.mul_le_mul hn (by omega)
  omega

/-- The digit time `TDL` and the field time `EdXRFT` (both `≤ 30000 (Y+1)^2`). -/
theorem sr2lnkrtTuAsTT_tv_le {nB' lT lM d R Xp P n2 len2 wm Y : ℕ} (hnB : nB' ≤ Y) (hlT : lT ≤ Y) (hlM : lM ≤ Y)
    (hd : Nat.log2 d ≤ Y) (hR : Nat.log2 R ≤ Y) (hX : Nat.log2 Xp ≤ Y) (hP : Nat.log2 P ≤ Y)
    (hn : n2 ≤ Y) (hl : len2 ≤ Y) (hw : wm ≤ Y) :
    sr2lnkrtEdXRFT nB' (sr2lnkrtEdXTET lT lM d R) (sr2lnkrexeTDL Xp P n2 len2 wm) ≤ 30000 * (Y + 1) ^ 2 := by
  have hTT : sr2lnkrtEdXTET lT lM d R ≤ 4100 * (Y + 1) ^ 2 := by
    unfold sr2lnkrtEdXTET
    have := sr2lnkrtTuAsTT_ldT_le hd hR
    nlinarith [Nat.zero_le Y]
  have hTD : sr2lnkrexeTDL Xp P n2 len2 wm ≤ 12000 * (Y + 1) ^ 2 := by
    unfold sr2lnkrexeTDL
    have h1 := sr2lnkrtTuAsTT_TR_le hn hl hw
    have h2 := sr2lnkrtTuAsTT_TS_le hn hl hw
    have h3 := sr2lnkrtTuAsTT_ldT_le hX hP
    have h4 : sr2lnkrexmLdT Xp (2 ^ wm) ≤ 3000 * (Y + 1) ^ 2 :=
      sr2lnkrtTuAsTT_ldT_le hX (by rw [Nat.log2_two_pow]; exact hw)
    nlinarith [Nat.zero_le Y]
  unfold sr2lnkrtEdXRFT sr2lnkrtEdXDFT sr2lnkrtEdXDOT
  nlinarith [Nat.zero_le Y]

/-- **The row rule time is cubic in the sizes.** -/
theorem sr2lnkrtTuAsTT_B7Tw_le (Λ : Sr2lnkrexrL) (FV FT : Sr2lnkrexrF) (Tab Meta : List ℕ) (h : Sr2lnkrtTuHv)
    (ks : ℕ → ℕ) (Dm Rm Wm wm wmV BB Y : ℕ)
    (hn1 : h.t * Λ.G * h.Kc * FV.nk ≤ Y) (hlV : FV.wl.length ≤ Y) (hwV : wmV ≤ Y) (hWm : Nat.log2 Wm ≤ Y)
    (hBB : Nat.log2 BB ≤ Y) (hnB : h.nB * 2 ≤ Y) (hlT : Tab.length ≤ Y) (hlM : Meta.length ≤ Y)
    (hDm : Nat.log2 Dm ≤ Y) (hRm : Nat.log2 Rm ≤ Y) (hnTg : Nat.log2 h.nTg ≤ Y)
    (hprod : Nat.log2 (FT.bs Λ h.t h.Kc ks).prod ≤ Y)
    (hn2 : h.t * Λ.G * h.Kc * FT.nk ≤ Y) (hl2 : FT.wl.length ≤ Y) (hw : wm ≤ Y) :
    sr2lnkrtTuAsENB7Tw Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV BB ≤ 60000 * (Y + 1) ^ 3 := by
  unfold sr2lnkrtTuAsENB7Tw sr2lnkreDn19XRT sr2lnkrtTuAsTPvoT
  have htv := sr2lnkrtTuAsTT_tv_le hnB hlT hlM hDm hRm hnTg hprod hn2 hl2 hw
  have hTEL := sr2lnkrtTuAsTT_TEL_le hn1 hlV hwV hWm htv
  have hv := sr2lnkrtTuAsTT_ldT_le hBB hBB
  generalize sr2lnkrtEdXRFT (h.nB * 2) (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
    (sr2lnkrexeTDL h.nTg (FT.bs Λ h.t h.Kc ks).prod (h.t * Λ.G * h.Kc * FT.nk) FT.wl.length wm) = tv at *
  generalize sr2lnkrexeTEL (h.t * Λ.G * h.Kc * FV.nk) FV.wl.length wmV Wm tv = tel at *
  generalize sr2lnkrexmLdT BB BB = ld at *
  have e1 : Y * (30000 * (Y + 1) ^ 2 + 2300 * (Y + 1) + 3000 * (Y + 1) ^ 2 + 3000 * (Y + 1) ^ 2 + 450) ≤ 40000 * (Y + 1) ^ 3 := by
    nlinarith [Nat.zero_le Y, Nat.zero_le (Y * Y), Nat.zero_le (Y * Y * Y)]
  have e2 : 3000 * (Y + 1) ^ 2 ≤ 3000 * (Y + 1) ^ 3 := by
    have : (Y + 1) ^ 2 ≤ (Y + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have e3 : 1 ≤ (Y + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  clear * - hTEL hv e1 e2 e3
  omega

set_option maxHeartbeats 3200000 in
/-- **The pool-decode rule time is cubic in the sizes.** -/
theorem sr2lnkrtTuAsTT_B12Td_le (Λ : Sr2lnkrexrL) (FA FT : Sr2lnkrexrF) (Tab Meta FTl OTl : List ℕ) (h : Sr2lnkrtTuHv)
    (ks : ℕ → ℕ) (Dm Rm Wm wm wmV wf BB Y : ℕ)
    (hn3 : h.t * Λ.G * h.Kc * FA.nk ≤ Y) (hlA : FA.wl.length ≤ Y) (hwV : wmV ≤ Y) (hWD : Nat.log2 (Wm + Dm) ≤ Y)
    (hWm : Nat.log2 Wm ≤ Y) (hwf : wf ≤ Y) (hBB : Nat.log2 BB ≤ Y) (hnB : h.nB * 5 ≤ Y) (hlT : Tab.length ≤ Y)
    (hlM : Meta.length ≤ Y) (hDm : Nat.log2 Dm ≤ Y) (hRm : Nat.log2 Rm ≤ Y) (hnTg : Nat.log2 h.nTg ≤ Y)
    (hprod : Nat.log2 (FT.bs Λ h.t h.Kc ks).prod ≤ Y) (hn2 : h.t * Λ.G * h.Kc * FT.nk ≤ Y) (hl2 : FT.wl.length ≤ Y)
    (hw : wm ≤ Y) (hlF : FTl.length + OTl.length ≤ Y) :
    sr2lnkrtTuAsENB12Td Λ FA FT Tab Meta FTl OTl h ks Dm Rm Wm wm wmV wf BB ≤ 70000 * (Y + 1) ^ 3 := by
  unfold sr2lnkrtTuAsENB12Td sr2lnkreDn19XAT sr2lnkrtTuAsTPTdQ sr2lnkrtTuAsTPTdM
  have hTT : sr2lnkrtEdXTET Tab.length Meta.length Dm Rm ≤ 4100 * (Y + 1) ^ 2 := by
    unfold sr2lnkrtEdXTET
    have := sr2lnkrtTuAsTT_ldT_le hDm hRm
    nlinarith [Nat.zero_le Y]
  have hTD : sr2lnkrexeTDL h.nTg (FT.bs Λ h.t h.Kc ks).prod (h.t * Λ.G * h.Kc * FT.nk) FT.wl.length wm ≤ 12000 * (Y + 1) ^ 2 := by
    unfold sr2lnkrexeTDL
    have h1 := sr2lnkrtTuAsTT_TR_le hn2 hl2 hw
    have h2 := sr2lnkrtTuAsTT_TS_le hn2 hl2 hw
    have h3 := sr2lnkrtTuAsTT_ldT_le hnTg hprod
    have h4 : sr2lnkrexmLdT h.nTg (2 ^ wm) ≤ 3000 * (Y + 1) ^ 2 :=
      sr2lnkrtTuAsTT_ldT_le hnTg (by rw [Nat.log2_two_pow]; exact hw)
    nlinarith [Nat.zero_le Y]
  have hAF : sr2lnkrtEdXAFT (h.nB * 5) (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
      (sr2lnkrexeTDL h.nTg (FT.bs Λ h.t h.Kc ks).prod (h.t * Λ.G * h.Kc * FT.nk) FT.wl.length wm)
      (FTl.length + OTl.length) wf Wm ≤ 50000 * (Y + 1) ^ 2 := by
    unfold sr2lnkrtEdXAFT sr2lnkrtEdXDFT sr2lnkrtEdXDOT
    have h4 : sr2lnkrexmLdT Wm (2 ^ wf) ≤ 3000 * (Y + 1) ^ 2 :=
      sr2lnkrtTuAsTT_ldT_le hWm (by rw [Nat.log2_two_pow]; exact hwf)
    nlinarith [Nat.zero_le Y]
  have hTEL := sr2lnkrtTuAsTT_TEL_le hn3 hlA hwV hWD hAF
  have hv := sr2lnkrtTuAsTT_ldT_le hBB hBB
  generalize sr2lnkrtEdXAFT (h.nB * 5) (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
      (sr2lnkrexeTDL h.nTg (FT.bs Λ h.t h.Kc ks).prod (h.t * Λ.G * h.Kc * FT.nk) FT.wl.length wm)
      (FTl.length + OTl.length) wf Wm = tv at *
  generalize sr2lnkrexeTEL (h.t * Λ.G * h.Kc * FA.nk) FA.wl.length wmV (Wm + Dm) tv = tel at *
  generalize sr2lnkrexmLdT BB BB = ld at *
  have e1 : Y * (50000 * (Y + 1) ^ 2 + 2300 * (Y + 1) + 3000 * (Y + 1) ^ 2 + 3000 * (Y + 1) ^ 2 + 450) ≤ 60000 * (Y + 1) ^ 3 := by
    have hX1 : Y + 1 ≤ (Y + 1) ^ 2 := by nlinarith [Nat.zero_le Y]
    have hX0 : 1 ≤ (Y + 1) ^ 2 := by nlinarith [Nat.zero_le Y]
    have h1 : 50000 * (Y + 1) ^ 2 + 2300 * (Y + 1) + 3000 * (Y + 1) ^ 2 + 3000 * (Y + 1) ^ 2 + 450 ≤ 60000 * (Y + 1) ^ 2 := by omega
    have h2 := Nat.mul_le_mul_left Y h1
    have h3 : Y * (60000 * (Y + 1) ^ 2) ≤ 60000 * (Y + 1) ^ 3 := by
      have : Y * (Y + 1) ^ 2 ≤ (Y + 1) ^ 3 := by nlinarith [Nat.zero_le Y]
      nlinarith
    omega
  have e2 : 3000 * (Y + 1) ^ 2 ≤ 3000 * (Y + 1) ^ 3 := by
    have : (Y + 1) ^ 2 ≤ (Y + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have e3 : 1 ≤ (Y + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  clear * - hTEL hv e1 e2 e3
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
# Nested kind RAM, wTups package: pair splitting by population (`ModSr2LayNestedKindRamTuAsSZ7a`)

Prefix `sr2lnkrtTuAsSZG`. Agent SZ7. Generic over the geometry `Γ` and the family structure `Y`.

## Statements (published)
* `sr2lnkrtTuAsSZG_pair_sum_bool`: for `G : Bool × ℕ × ℕ → ℕ` and `U0 U1 : ℕ`, if
  `2^{|ZS|} * G k ≤ U0` for every inside pair `k ∈ sr2lnkrtTuAsSZGIn Γ t Y` and `≤ U1` for every outside pair
  `k ∈ sr2lnkrtTuAsSZGOut Γ t Y`, then `Σ_τ G(pair τ) ≤ |In| * U0 + |Out| * U1`
  (the sum is the one of `sr2lnkrtTuAsSZ_pair_sum`).
* `sr2lnkrtTuAsSZG_in_len`: `|In| ≤ |tags| * Y.nInd` (given `Sr2lnktFSOK`);
  `sr2lnkrtTuAsSZG_out_len`: `|Out| ≤ |tags| * m` if `fam x < m` on the tags.
* `sr2lnkrtTuAsSZG_in_len_inst`, `_out_len_inst`: instance forms,
  `|In| ≤ nTag * sr2lnktNI`, `|Out| ≤ nTag * nFam`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Gen

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)

/-- The inside pairs `(false, λ, λ')`. -/
def sr2lnkrtTuAsSZGIn : List (Bool × ℕ × ℕ) :=
  (sr2lnktTags Γ t).flatMap fun l =>
    ((sr2lnktTags Γ t).filter fun l' => Y.fam l' == Y.fam l && l' != l).map fun l' =>
      (false, l, l')

/-- The outside pairs `(true, λ, κ)`. -/
def sr2lnkrtTuAsSZGOut : List (Bool × ℕ × ℕ) :=
  (sr2lnktTags Γ t).flatMap fun l =>
    (((sr2lnktTags Γ t).map Y.fam).dedup.filter fun κ => κ != Y.fam l).map fun κ =>
      (true, l, κ)

theorem sr2lnkrtTuAsSZG_pairs_eq :
    sr2lnktPairs Γ t Y = sr2lnkrtTuAsSZGIn Γ t Y ++ sr2lnkrtTuAsSZGOut Γ t Y := rfl

theorem sr2lnkrtTuAsSZG_in_fst {k : Bool × ℕ × ℕ} (hk : k ∈ sr2lnkrtTuAsSZGIn Γ t Y) : k.1 = false := by
  unfold sr2lnkrtTuAsSZGIn at hk
  simp only [List.mem_flatMap, List.mem_map] at hk
  obtain ⟨_, _, _, _, rfl⟩ := hk
  rfl

theorem sr2lnkrtTuAsSZG_out_fst {k : Bool × ℕ × ℕ} (hk : k ∈ sr2lnkrtTuAsSZGOut Γ t Y) : k.1 = true := by
  unfold sr2lnkrtTuAsSZGOut at hk
  simp only [List.mem_flatMap, List.mem_map] at hk
  obtain ⟨_, _, _, _, rfl⟩ := hk
  rfl

variable {Γ t Y} {fp}

theorem sr2lnkrtTuAsSZG_tag_fix {x : ℕ} (hx : x ∈ sr2lnktTags Γ t) : Γ.tag t x = x := by
  unfold sr2lnktTags at hx
  simpa using (List.mem_filter.1 hx).2

theorem sr2lnkrtTuAsSZG_nodup_len {l : List ℕ} {n : ℕ} (hnd : l.Nodup) (h : ∀ x ∈ l, x < n) :
    l.length ≤ n := by
  have h1 : l.toFinset.card = l.length := List.toFinset_card_of_nodup hnd
  have h2 : l.toFinset ⊆ range n := fun x hx => mem_range.2 (h x (List.mem_toFinset.1 hx))
  have := card_le_card h2
  simpa [h1] using this

theorem sr2lnkrtTuAsSZG_tags_nodup : (sr2lnktTags Γ t).Nodup :=
  List.nodup_range.filter _

/-- **Inside pairs per donor**: at most `nInd` receivers in the family (`ind` is injective on a family). -/
theorem sr2lnkrtTuAsSZG_in_per
    (hY : Sr2lnktFSOK Γ t fp Y) (l : ℕ) :
    ((sr2lnktTags Γ t).filter fun l' => Y.fam l' == Y.fam l && l' != l).length ≤ Y.nInd := by
  set F := (sr2lnktTags Γ t).filter fun l' => Y.fam l' == Y.fam l && l' != l with hF
  have hnd : F.Nodup := sr2lnkrtTuAsSZG_tags_nodup.filter _
  have hmem : ∀ x ∈ F, x ∈ sr2lnktTags Γ t ∧ Y.fam x = Y.fam l := by
    intro x hx
    rw [hF, List.mem_filter] at hx
    refine ⟨hx.1, ?_⟩
    simpa using (Bool.and_eq_true_iff.1 hx.2).1
  have hnd' : (F.map Y.ind).Nodup := by
    refine hnd.map_on ?_
    intro x hx y hy hxy
    obtain ⟨hx1, hx2⟩ := hmem x hx
    obtain ⟨hy1, hy2⟩ := hmem y hy
    have e1 := hY.mk_tag x
    have e2 := hY.mk_tag y
    rw [sr2lnkrtTuAsSZG_tag_fix hx1] at e1
    rw [sr2lnkrtTuAsSZG_tag_fix hy1] at e2
    rw [← e1, ← e2, hx2, hy2, hxy]
  have := sr2lnkrtTuAsSZG_nodup_len hnd' (n := Y.nInd) (by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    have := hY.ind_lt x
    rwa [sr2lnkrtTuAsSZG_tag_fix (hmem x hx).1] at this)
  simpa using this

theorem sr2lnkrtTuAsSZG_in_len (hY : Sr2lnktFSOK Γ t fp Y) :
    (sr2lnkrtTuAsSZGIn Γ t Y).length ≤ (sr2lnktTags Γ t).length * Y.nInd := by
  unfold sr2lnkrtTuAsSZGIn
  rw [List.length_flatMap]
  simp only [List.length_map]
  have := List.sum_le_card_nsmul ((sr2lnktTags Γ t).map fun l =>
    ((sr2lnktTags Γ t).filter fun l' => Y.fam l' == Y.fam l && l' != l).length) Y.nInd (by
    simp only [List.mem_map]
    rintro _ ⟨l, -, rfl⟩
    exact sr2lnkrtTuAsSZG_in_per hY l)
  simpa [List.length_map, smul_eq_mul] using this

theorem sr2lnkrtTuAsSZG_out_len {m : ℕ} (hm : ∀ x ∈ sr2lnktTags Γ t, Y.fam x < m) :
    (sr2lnkrtTuAsSZGOut Γ t Y).length ≤ (sr2lnktTags Γ t).length * m := by
  unfold sr2lnkrtTuAsSZGOut
  rw [List.length_flatMap]
  simp only [List.length_map]
  have hd : ((sr2lnktTags Γ t).map Y.fam).dedup.length ≤ m :=
    sr2lnkrtTuAsSZG_nodup_len (List.nodup_dedup _) (by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hz)
      exact hm x hx)
  have := List.sum_le_card_nsmul ((sr2lnktTags Γ t).map fun l =>
    ((((sr2lnktTags Γ t).map Y.fam).dedup.filter fun κ => κ != Y.fam l)).length) m (by
    simp only [List.mem_map]
    rintro _ ⟨l, -, rfl⟩
    exact (List.length_filter_le _ _).trans hd)
  simpa [List.length_map, smul_eq_mul] using this

end Gen

section Sum

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)

/-- **Pair sums, function form.** -/
theorem sr2lnkrtTuAsSZG_pair_sum_fn {numR numI numJ w nP nPv : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv) (G : Bool × ℕ × ℕ → ℕ) (U : Bool × ℕ × ℕ → ℕ)
    (hU : ∀ k ∈ sr2lnktPairs Γ t Y, 2 ^ (sr2lnktZS Γ t fp Y k.1 k.2.1 k.2.2).card * G k ≤ U k) :
    ∑ τ ∈ range (sr2lnktTrips Γ t fp Y inst π
        (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis)).length,
      G ((sr2lnktTr Γ t fp Y inst π
          (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) τ).1,
        (sr2lnktTr Γ t fp Y inst π
          (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) τ).2.1,
        (sr2lnktTr Γ t fp Y inst π
          (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) τ).2.2.1) ≤
      ∑ k ∈ (sr2lnktPairs Γ t Y).toFinset, U k := by
  set F := sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis
  set T := sr2lnktTrips Γ t fp Y inst π F with hT
  have hnd : T.Nodup := sr2lnkt_trips_nodup Γ t fp Y inst π F
  set f : Bool × ℕ × ℕ × ℕ → ℕ := fun e => G (e.1, e.2.1, e.2.2.1) with hf
  have h1 : ∑ τ ∈ range T.length, G ((sr2lnktTr Γ t fp Y inst π F τ).1,
      (sr2lnktTr Γ t fp Y inst π F τ).2.1, (sr2lnktTr Γ t fp Y inst π F τ).2.2.1) =
      ∑ e ∈ T.toFinset, f e := by
    rw [List.sum_toFinset _ hnd]
    have e1 : ∑ τ ∈ range T.length, G ((sr2lnktTr Γ t fp Y inst π F τ).1,
      (sr2lnktTr Γ t fp Y inst π F τ).2.1, (sr2lnktTr Γ t fp Y inst π F τ).2.2.1) =
        ∑ τ : Fin T.length, f (T.get τ) := by
      rw [← Fin.sum_univ_eq_sum_range (fun τ => G ((sr2lnktTr Γ t fp Y inst π F τ).1,
        (sr2lnktTr Γ t fp Y inst π F τ).2.1, (sr2lnktTr Γ t fp Y inst π F τ).2.2.1)) T.length]
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp [hf, sr2lnktTr, ← hT, List.getD_eq_getElem?_getD]
    rw [e1]
    conv_rhs => rw [← List.ofFn_get T, List.map_ofFn]
    rw [List.sum_ofFn]
    rfl
  rw [h1]
  have hmaps : ∀ e ∈ T.toFinset, (e.1, e.2.1, e.2.2.1) ∈ (sr2lnktPairs Γ t Y).toFinset := by
    intro e he
    exact List.mem_toFinset.2 (sr2lnkt_trips_pr Γ t fp Y inst π (nP := nP) (List.mem_toFinset.1 he))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' := hU k (List.mem_toFinset.1 hk)
  have hc : (T.toFinset.filter fun e => (e.1, e.2.1, e.2.2.1) = k).card ≤
      2 ^ (sr2lnktZS Γ t fp Y k.1 k.2.1 k.2.2).card := by
    have := sr2lnkt_trips_count Γ t fp Y inst π F k
    rw [List.countP_eq_length_filter] at this
    have e2 : (T.toFinset.filter fun e => (e.1, e.2.1, e.2.2.1) = k).card =
        (T.filter fun e => decide ((e.1, e.2.1, e.2.2.1) = k)).length := by
      rw [← List.toFinset_card_of_nodup (hnd.filter _)]
      congr 1
      ext e; simp
    rw [e2]; exact this
  calc ∑ e ∈ T.toFinset with (e.1, e.2.1, e.2.2.1) = k, f e
      = ∑ e ∈ T.toFinset with (e.1, e.2.1, e.2.2.1) = k, G k := by
        refine Finset.sum_congr rfl fun e he => ?_
        simp only [Finset.mem_filter] at he
        simp only [hf, he.2]
    _ = (T.toFinset.filter fun e => (e.1, e.2.1, e.2.2.1) = k).card * G k := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ (sr2lnktZS Γ t fp Y k.1 k.2.1 k.2.2).card * G k := Nat.mul_le_mul_right _ hc
    _ ≤ U k := hk'

/-- **Pair sums by population.** -/
theorem sr2lnkrtTuAsSZG_pair_sum_bool {numR numI numJ w nP nPv : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv) (G : Bool × ℕ × ℕ → ℕ) (U0 U1 : ℕ)
    (hU0 : ∀ k ∈ sr2lnkrtTuAsSZGIn Γ t Y, 2 ^ (sr2lnktZS Γ t fp Y k.1 k.2.1 k.2.2).card * G k ≤ U0)
    (hU1 : ∀ k ∈ sr2lnkrtTuAsSZGOut Γ t Y, 2 ^ (sr2lnktZS Γ t fp Y k.1 k.2.1 k.2.2).card * G k ≤ U1) :
    ∑ τ ∈ range (sr2lnktTrips Γ t fp Y inst π
        (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis)).length,
      G ((sr2lnktTr Γ t fp Y inst π
          (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) τ).1,
        (sr2lnktTr Γ t fp Y inst π
          (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) τ).2.1,
        (sr2lnktTr Γ t fp Y inst π
          (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) τ).2.2.1) ≤
      (sr2lnkrtTuAsSZGIn Γ t Y).length * U0 + (sr2lnkrtTuAsSZGOut Γ t Y).length * U1 := by
  have h := sr2lnkrtTuAsSZG_pair_sum_fn Γ t fp Y (nP := nP) inst π G (fun k => if k.1 then U1 else U0)
    (fun k hk => by
      rw [sr2lnkrtTuAsSZG_pairs_eq, List.mem_append] at hk
      rcases hk with hk | hk
      · have := sr2lnkrtTuAsSZG_in_fst Γ t Y hk
        simp only [this, Bool.false_eq_true, ↓reduceIte]
        have h := hU0 k hk
        rw [this] at h
        exact h
      · have := sr2lnkrtTuAsSZG_out_fst Γ t Y hk
        simp only [this, ↓reduceIte]
        have h := hU1 k hk
        rw [this] at h
        exact h)
  refine h.trans ?_
  rw [sr2lnkrtTuAsSZG_pairs_eq, List.toFinset_append]
  have hu := Finset.sum_union_inter (s₁ := (sr2lnkrtTuAsSZGIn Γ t Y).toFinset)
    (s₂ := (sr2lnkrtTuAsSZGOut Γ t Y).toFinset) (f := fun k : Bool × ℕ × ℕ => if k.1 then U1 else U0)
  have e1 : ∑ k ∈ (sr2lnkrtTuAsSZGIn Γ t Y).toFinset, (if k.1 then U1 else U0) =
      (sr2lnkrtTuAsSZGIn Γ t Y).toFinset.card * U0 := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [sr2lnkrtTuAsSZG_in_fst Γ t Y (List.mem_toFinset.1 hk)]
  have e2 : ∑ k ∈ (sr2lnkrtTuAsSZGOut Γ t Y).toFinset, (if k.1 then U1 else U0) =
      (sr2lnkrtTuAsSZGOut Γ t Y).toFinset.card * U1 := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [sr2lnkrtTuAsSZG_out_fst Γ t Y (List.mem_toFinset.1 hk)]
  have c1 := Nat.mul_le_mul_right U0 (List.toFinset_card_le (sr2lnkrtTuAsSZGIn Γ t Y))
  have c2 := Nat.mul_le_mul_right U1 (List.toFinset_card_le (sr2lnkrtTuAsSZGOut Γ t Y))
  omega

end Sum

section Inst

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)

theorem sr2lnkrtTuAsSZG_in_len_inst (hZ : ∀ g, Z.hi g ≤ Γ.tg g ∧ Z.yi g ≤ Γ.ch g)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) :
    (sr2lnkrtTuAsSZGIn Γ t (sr2lnktYOf Z t fp)).length ≤ Z.nTag t * sr2lnktNI Z t := by
  have := sr2lnkrtTuAsSZG_in_len (fp := fp) (sr2lnkt_yOf_ok (t := t) hZ fp)
  rw [sr2lnkrtTuAsSZ_tags_len Γ t Z] at this
  exact this

theorem sr2lnkrtTuAsSZG_out_len_inst
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) :
    (sr2lnkrtTuAsSZGOut Γ t (sr2lnktYOf Z t fp)).length ≤ Z.nTag t * Z.nFam t := by
  have := sr2lnkrtTuAsSZG_out_len (Γ := Γ) (t := t) (Y := sr2lnktYOf Z t fp) (m := Z.nFam t)
    (fun x _ => sr2lnkec_famIx_lt Z t x)
  rw [sr2lnkrtTuAsSZ_tags_len Γ t Z] at this
  exact this

end Inst

end APSPResearch.Modular.SharedRows

end
end

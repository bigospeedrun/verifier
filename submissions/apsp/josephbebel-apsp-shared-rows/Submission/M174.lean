module

public import Submission.M128
public import Submission.M13
public import Submission.M131
public import Submission.M135
public import Submission.M138
public import Submission.M141
public import Submission.M144
public import Submission.M145
public import Submission.M146
public import Submission.M147
public import Submission.M15
public import Submission.M153
public import Submission.M156
public import Submission.M157
public import Submission.M158
public import Submission.M159
public import Submission.M163
public import Submission.M173
public import Submission.M175
public import Submission.M195
public meta import Submission.M3
public import Submission.M50
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-!
# WP5b: the word-slack base `S0 = PB + D` by shrinking `lim.space` (`ModSr2LayNestedKindRamTuAsWP5bd`)

Prefix `sr2lnkrtTuAsWP5b`. `Sr2lnkrtTuTLG.hW : lim.space + 4000 * Zb <= lim.word` is baked into ~45 TL/NU files (S = `lim.space`) and is FALSE from
`Need.Ok` (`lim.space` is unconstrained above). FIX WITHOUT TOUCHING THEM: run the whole NU9/TL stack at the limits
`lim0 := sr2lnkrtTuAsWP5bLim0 lim S0 = {lim with space := S0}` with `S0 := PB + D` (so `hsp : PB + D <= lim0.space` is `le_rfl`), and lift the final
tail statement (`Sr2lnkrtTuChATail lim0 ..`) back to `lim` by monotonicity (`_tail_lift`; `S0 <= lim.space`). The only new numeric facts for the NU9 hypotheses at `lim0`:
`hW : PB + D + 4000 * Zb <= lim.word` (WP4: add to `need.word`: it is a polynomial in `ps`), `hZsp : 2 * Zb <= PB + D`, `hES : E <= PB + D`, `hdW, hJB, hSG <= PB + D`
(all from the layout `<= PB`), and `hS4000 hHv hMl` with `lim0.space = PB + D` as base (they follow from the layout bounds `x <= PB + ...`).
Also `Std lim0` (check: `Std` mentions word/space?) and `Need.Ok`-derived `hd` unchanged (`depth` same).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The shrunk limits: same word and depth, space `S0`. -/
def sr2lnkrtTuAsWP5bLim0 (lim : Limits) (S0 : ℕ) : Limits := { lim with space := S0 }




/-- `Meets` lifts. -/
theorem sr2lnkrtTuAsWP5b_meets_lift {lim : Limits} {S0 : ℕ} (hS : S0 ≤ lim.space) {P : Program} {p d : ℕ}
    {vals : List ℤ} {μ : ℕ → ℤ} {T : ℕ} {R : ℤ → (ℕ → ℤ) → Prop}
    (h : Meets (sr2lnkrtTuAsWP5bLim0 lim S0) P p d vals μ T R) : Meets lim P p d vals μ T R :=
  sr2h2qccf_meets_mono (lim := sr2lnkrtTuAsWP5bLim0 lim S0) (lim' := lim) le_rfl hS le_rfl h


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
Export the own polynomial with shift s+1. The first copy supports the full
original need at the smaller limit. The second copy supplies the word reserve.
The edge need occurs just once.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace APSPResearch.Modular.SharedRows
open Light

/-- D includes the whole edge need and the whole original own need. -/
def sr2lnkrtTuAsASMSpaceD (needE : List ℕ → Need) (s k : ℕ) (ps : List ℕ) (np : ℕ) : ℕ :=
  np + (sr2lnkrtTuAsWP4Need needE s k ps).cells

theorem sr2lnkrtTuAsASMSpace_split {needE : List ℕ → Need} {s k : ℕ}
    {ps : List ℕ} {lim : Limits} {PB np d : ℕ}
    (h : (sr2lnkrtTuAsWP4Need needE (s+1) k ps).Ok lim (PB + np) d) :
    let D := sr2lnkrtTuAsASMSpaceD needE s k ps np
    let lim0 := sr2lnkrtTuAsWP5bLim0 lim (PB + D)
    PB + D ≤ lim.space ∧ (sr2lnkrtTuAsWP4Need needE s k ps).Ok lim0 (PB + np) d ∧
      ((PB + D + polyBound s k ps : ℕ) : ℤ) ≤ lim0.word ∧ np + polyBound s k ps ≤ D := by
  intro D lim0
  have hc := h.cells
  have hw := h.word
  have hd := h.depth
  have hs := h.space
  simp only [sr2lnkrtTuAsWP4Need, sr2lnkraAdd, sr2lnkrtTuAsWP4Own, ← sr2lnkrtTuAsWP4b_pb_add] at hc hw hd
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [D, lim0, sr2lnkrtTuAsWP5bLim0, sr2lnkrtTuAsASMSpaceD,
      sr2lnkrtTuAsWP4Need, sr2lnkraAdd, sr2lnkrtTuAsWP4Own] <;> omega

/-- Both TLBRes word fields follow from the same reserve.
The product in the second bound may be much larger than Zb. -/
theorem sr2lnkrtTuAsASMSpace_word {s k sY kY Y : ℕ} {ps : List ℕ} {lim : Limits}
    {PB D Zb nT numR numJ : ℕ}
    (hword : ((PB + D + polyBound s k ps : ℕ) : ℤ) ≤ lim.word)
    (hs : 3 * sY + 12 ≤ s) (hk : 3 * kY ≤ k)
    (hp : Y ≤ polyBound sY kY ps)
    (hZ : Zb ≤ Y) (ht : nT ≤ Y) (hr : numR ≤ Y) (hj : numJ ≤ Y) :
    ((PB + D + 4000 * Zb : ℕ) : ℤ) ≤ lim.word ∧
    ((PB + D + (Zb + nT * (numR * numJ)) : ℕ) : ℤ) ≤ lim.word := by
  have hp3 := sr2lnkrtTuAsWP4_pow_le 3 hp
  have h3 : 4000 * Y ^ 3 ≤ polyBound s k ps := (Nat.mul_le_mul_left _ hp3).trans
    ((sr2lnkrtTuAsWP4b_pb_mul_const 4000 12 _ _ ps (by decide)).trans
      (sr2lnkrtTuAsWP4b_pb_mono ps (by omega) (by omega)))
  have hz3 : Zb ≤ Y ^ 3 := hZ.trans (Nat.le_self_pow (by decide) _)
  have hm : nT * (numR * numJ) ≤ Y ^ 3 := by
    calc _ ≤ Y * (Y * Y) := Nat.mul_le_mul ht (Nat.mul_le_mul hr hj)
         _ = Y ^ 3 := by ring
  omega

/-- The saved sentinel fits as soon as the inner polynomial covers twice 2^w. -/
theorem sr2lnkrtTuAsASMSpace_sentinel {s k : ℕ} (N numR numI numJ w : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    2 ^ (w+1) ≤ polyBound s k (sr2lkrwPs N numR numI numJ w) := by
  rw [pow_succ, Nat.mul_comm]
  exact (Nat.mul_le_mul_left 2 (sr2lnkrtTuAsWP4_ps_le N numR numI numJ w).2).trans
    ((sr2lnkrtTuAsWP4b_pb_mul_const 2 1 0 1 _ (by decide)).trans
      (sr2lnkrtTuAsWP4b_pb_mono _ hs hk))

/-- Room for the clamped CSR under the smaller limit, including empty arrays. -/
theorem sr2lnkrtTuAsASMSpace_pre {S : Sr2NodeSpec} {η : ℚ} {N numR numI numJ w nP : ℕ}
    {es : List ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} {csr : SrListCsr inst μ}
    {π : Fin numJ → Fin nP} {POOL SLOTS TUP : ℕ} {lim lim0 : Limits}
    (h : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS TUP)
    (hs : TUP + 2 ^ (w+1) ≤ lim0.space) :
    Sr2lcPre S η N es inst μ (sr2lkrcCsr csr) lim0 π POOL SLOTS TUP := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := sr2lkrc_blw csr h.room.below
  refine ⟨h.dom, h.size, h.ord, h.pool, ⟨?_, ?_, ?_⟩, h.pool_below⟩
  · intro a ha
    unfold sr2stIn at ha
    omega
  · exact le_trans (Nat.add_le_add_right h2 _) hs
  · intro p hp
    change p < csr.lOff (numR * numJ) at hp
    change 0 ≤ μ (sr2lkrcSel (csr.lOff (numR * numJ)) csr.L_VAL + p) ∧
      μ (sr2lkrcSel (csr.lOff (numR * numJ)) csr.L_VAL + p) < 2 ^ w
    rw [sr2lkrc_sel_of_ne (by omega)]
    exact h.room.lrange p hp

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
Run the clamp on the caller's arguments and run the ordinary loader on the
canonical CSR. Only the positive branch needs an EZRes. Use the unpadded
loader time for the actual run and the padded time for the record.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace APSPResearch.Modular.SharedRows
open Light

/-- The outer coefficient pays for the clamp. -/
theorem sr2lnkrtTuAsASMWrap_shift (Zc Y cT N : ℕ) :
    (Zc + 1) * (cT * (sr2lnkrtTuAsTP5Y N * sr2lnkrtTuAsWP6Q0 Y)) + 40 ≤
    (Zc + 1) * ((cT + 1) * (sr2lnkrtTuAsTP5Y N * sr2lnkrtTuAsWP6Q0 Y)) := by
  rw [Nat.add_mul cT 1, one_mul, Nat.mul_add (Zc + 1)]
  exact Nat.add_le_add_left ((show 40 ≤ 800000 by decide).trans
    ((sr2lnkrtTuAsWP6_Q0_ge Y).1.trans (sr2lnkrtTuAsWP6_X0_ge (sr2lnkrtTuAsWP6_hY1 N)))) _

/-- The resulting program body. The helper list is unchanged. -/
def sr2lnkrtTuAsASMWrapBody (Ld : Stmt) (c : ℕ) (Rest : Stmt) : Stmt :=
  sr2lnkrtTuAsASMEZBody (sr2lnkrtTuAsASMClamp ;; Ld) c Rest

/-- The clamped and original frames may differ. T0 covers the two branches at
the clamped frame. T is the exported time. -/
theorem sr2lnkrtTuAsASMWrap_meets {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
    {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc} {η : ℚ} {N : ℕ} {es : List ℕ}
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ} {csr : SrListCsr inst μ0}
    {π : Fin numJ → Fin nP}
    {φ : Fin (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).rad}
    (ξ : ℕ → ZMod (2 ^ w)) {lim : Limits} {P' : Program} {d : ℕ} {args args' : List ℤ}
    {T0 i Tld T : ℕ} {Ld Rest : Stmt} {loc μ1 : ℕ → ℤ}
    {nX c M P Scr t Kc nTg nF nB PA PV EDG nE CLS nT TUP FR POOL PH PB jFR jPOOL jPB bT bE : ℕ}
    {q : Sr2lnkrtTuAsTDQTIn}
    (H : Sr2lnkrtTuAsWP2Hdr hk hL nc om η N es lim inst μ0 csr π φ nX c M P Scr t Kc nTg nF nB PA PV EDG nE CLS nT TUP FR POOL PH
      PB jFR jPOOL jPB bT bE q loc μ1)
    (hcode : P'[i]? = some (sr2lnkrtTuAsASMWrapBody Ld c Rest))
    (hcl : Ends lim P' d sr2lnkrtTuAsASMClamp ⟨frame args, μ0⟩ 40 (fun σ => σ = ⟨frame args', μ0⟩))
    (hld : Ends lim P' d Ld ⟨frame args', μ0⟩ Tld (fun σ => σ = ⟨loc, μ1⟩))
    (hsp : PB ≤ lim.space) (hw : (PB : ℤ) ≤ lim.word) (hT : T0 + 40 ≤ T)
    (hTe : Tld + 12 ≤ T0)
    (hne : 0 < nE → ∃ T2, Tld + 5 + T2 ≤ T0 ∧
      Ends lim P' d Rest ⟨loc, μ1⟩ T2 (fun σ => sr2lnkrtTuAsASMGuardPost hk hL nc om η N es inst μ0 csr π φ ξ TUP bT (σ.loc 0) σ.mem)) :
    Meets lim P' i d args μ0 T (sr2lnkrtTuAsASMGuardPost hk hL nc om η N es inst μ0 csr π φ ξ TUP bT) := by
  have hEP := H.hEDGlt
  have hPP := H.hPP
  have hPB := H.hPBt
  have hEd := H.hEDGe
  have hbE := H.hbE
  have he := H.hE
  have hrun : Ends lim P' d (sr2lnkrtTuAsASMClamp ;; Ld) ⟨frame args, μ0⟩
      (40 + Tld) (fun σ => σ = ⟨loc, μ1⟩) := by
    refine Ends.seq 40 Tld (Ends.mono hcl le_rfl ?_) le_rfl
    rintro σ rfl
    exact hld
  unfold sr2lnkrtTuAsASMWrapBody at hcode
  refine sr2lnkrtTuAsASMEZ_meets hcode hrun H.hlE H.hlU (by omega) (by omega) (by omega) ?_ (fun _ => by omega) ?_
  · intro hz
    have hz' : nE = 0 := by omega
    exact sr2lnkrtTuAsASMEZ_empty_post hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr) φ ξ
      (H.hnE.symm.trans hz') (by omega) (fun a ha => H.hmem a (by omega) (by omega))
  · intro hp
    obtain ⟨T2, ht2, hrun2⟩ := hne (by omega)
    exact ⟨T2, by omega, hrun2⟩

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
# RPprog: statement-level copy-stage program (`ModSr2LayNestedKindRamTuAsASMRPprog`)

Agent BLDRP, 2026-12-24. Statement-level (`Stmt`/`Expr`) definitions ONLY, copied from `BldCpya/d/f` (prefix `sr2lnkrtTuAsASMRP`),
so that `ASMInput` (which cannot import the Cpy chain: cycle) can use the copy-stage program. `BldRPc` proves `RP.. = Cpy..` by `rfl`.
Differences to `BldCpyf`: `RPRestC` takes the copy constant `c0` as a PARAMETER (`ASMCpyRestC` hard-wires `c0' = 1`, which makes
`Ph = PB + prod^K0` smaller than `PB + polyBound (WP4eS+6) WideK`; see the FINDING in `BldRPa`).
-/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace APSPResearch.Modular.SharedRows
open Light

/-- `∏ (loc_i + 1)` over the five frame locals. -/
def sr2lnkrtTuAsASMRPPi : Expr :=
  (((v 0 +' k 1) *' (v 1 +' k 1)) *' (v 2 +' k 1) *' (v 3 +' k 1)) *' (v 4 +' k 1)

/-- `c * Pi^d`. -/
def sr2lnkrtTuAsASMRPPoly (c : ℕ) : ℕ → Expr
  | 0 => k c
  | d + 1 => sr2lnkrtTuAsASMRPPi *' sr2lnkrtTuAsASMRPPoly c d


def sr2lnkrtTuAsASMRPStage (c pSh jX jD jN jB c0 K np : ℕ) : Stmt :=
  Stmt.set 0 (v (c + 24)) ;; (Stmt.set jX (sr2lnkrtTuAsASMRPPoly c0 K) ;; (Stmt.set jD (v c +' v jX) ;;
    (Stmt.set jN (k np) ;; (Stmt.set jB (k 0) ;;
      (Stmt.call pSh [v jN, v jD, v c, v jB] 0 ;; (Stmt.set c (v jD) ;; (Stmt.set jX (k 0) ;; (Stmt.set jD (k 0) ;;
        (Stmt.set jN (k 0) ;; Stmt.set jB (k 0))))))))))

/-- TP15's `Rest` with the IB `nT+1` set (`K3`) before the IB call; the IB call locals are `WP1cJsIB c K3 jPB`. -/
def sr2lnkrtTuAsASMRPRest (Wc c M pdiv ppv pO pSh jX jD jN jB c0' K0 np pFr pB pIB K K2 K3 jPB jPOOL : ℕ) (jsFr jsB : List ℕ)
    (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn) (tailS : Stmt) : Stmt :=
  sr2lnkrtTuAsTDQPro c M pdiv ppv pO ;; (sr2lnkrtTuAsASMRPStage c pSh jX jD jN jB c0' K0 np ;; (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTP12Sets c K2) ;;
      (sr2lnkrtTuAsTDCall pFr jsFr ;;
      (sr2lnkrtTuAsTDQP2 (c + 25) ;; (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTP13BSets c jPOOL K3) ;;
      (sr2lnkrtTuAsTDCall pB jsB ;; (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc) ;;
      (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsWP1cIBSet c K3 Wc) ;;
      (sr2lnkrtTuAsTDCall pIB (sr2lnkrtTuAsWP1cJsIB c K3 jPB) ;; (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTDQUSets c u.nGc) ;;
      (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTD12Sets c K) ;; tailS)))))))))))

def sr2lnkrtTuAsASMRPJX (m : ℕ) : ℕ := sr2lnkrtTuAsWP1K m + 3000
def sr2lnkrtTuAsASMRPJD (m : ℕ) : ℕ := sr2lnkrtTuAsWP1K m + 3001
def sr2lnkrtTuAsASMRPJN (m : ℕ) : ℕ := sr2lnkrtTuAsWP1K m + 3002
def sr2lnkrtTuAsASMRPJB (m : ℕ) : ℕ := sr2lnkrtTuAsWP1K m + 3003

/-- The canonical (explicit, N-free) `Rest'`. -/
def sr2lnkrtTuAsASMRPRestC (W0 G0 m nb hT tsz pO0 pSh c0 K0 np : ℕ) (pB : ℕ := sr2lnkrtTuAsWP1pB hT) : Stmt :=
  sr2lnkrtTuAsASMRPRest W0 (sr2lnkrtTuAsWP1c m) (sr2lnkrmM nb) (sr2lnkrtTuAsWP1pdiv hT tsz) (sr2lnkrtTuAsWP1ppv hT tsz)
    pO0 pSh (sr2lnkrtTuAsASMRPJX m) (sr2lnkrtTuAsASMRPJD m) (sr2lnkrtTuAsASMRPJN m) (sr2lnkrtTuAsASMRPJB m) c0 K0 np
    (sr2lnkrtTuAsWP1pFr hT) pB (sr2lnkrtTuAsWP1pIB hT)
    (sr2lnkrtTuAsWP1K m) (sr2lnkrtTuAsWP1K2 m) (sr2lnkrtTuAsWP1K3 m) (sr2lnkrtTuAsWP1jPB m) sr2lnkrtTuAsWP1jPOOL
    (sr2lnkrtTuAsASMGJsFr (sr2lnkrtTuAsWP1c m) sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K2 m))
    (sr2lnkrtTuAsASMGJsB (sr2lnkrtTuAsWP1c m) sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K3 m))
    (sr2lnkrtTuAsASMGq G0 W0) (sr2lnkrtTuAsASMGu G0)
    (sr2lnkrtTuAsTP15TailS (sr2lnkrtTuAsWP1pS hT) (sr2lnkrtTuAsWP1pG hT) (sr2lnkrtTuAsWP1Lp1 hT) (sr2lnkrtTuAsWP1Lp2 hT)
      (sr2lnkrtTuAsTD11J (sr2lnkrtTuAsWP1c m) sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K m)
        sr2lnkrtTuAsASMGKdL1 0)
      (sr2lnkrtTuAsTD12JS (sr2lnkrtTuAsWP1K m))
      (sr2lnkrtTuAsTD11J (sr2lnkrtTuAsWP1c m) sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K m)
        sr2lnkrtTuAsTD11KdL2 26)
      (sr2lnkrtTuAsTD12JG (sr2lnkrtTuAsWP1c m) sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) (sr2lnkrtTuAsWP1K m))
      (sr2lnkrtTuAsTP6Fin (sr2lnkrtTuAsWP7Fl (sr2lnkrtTuAsWP1c m) (sr2lnkrtTuAsWP1K m + 528) 4) (hT + 78 + tsz)
        (sr2lnkrtTuAsWP7Js (sr2lnkrtTuAsWP1K m + 528))))

open Sr2lnkrtTuAsPrefill in
/-- The appended helpers plus the shift helper at the end. -/
def sr2lnkrtTuAsASMRPExtra (L : Sr2LaySpec) (nc nl hT tsz : ℕ) : List Stmt :=
  extra L nc nl hT tsz ++ [sr2lkrtShiftBody]

/-- Program index of the shift helper. -/
def sr2lnkrtTuAsASMRPPSh (hT tsz : ℕ) : ℕ := Sr2lnkrtTuAsPrefill.entry hT tsz + 1

open Sr2lnkrtTuAsPrefill in
theorem sr2lnkrtTuAsASMRP_lookup {P : Program} {nl i hb nc hT tsz : ℕ} {b Eb pdivB ppvB : Stmt} {HE : List Stmt}
    {L : Sr2LaySpec} {sp : Sr2lnkrtTuAsHSpec}
    (ha : Sr2lnkraAt P nl i hb b
      (sr2lnkrtTuAsTP17H Eb HE sp hb pdivB ppvB ++ sr2lnkrtTuAsASMRPExtra L nc nl hT tsz))
    (ht : hT = hb + 1 + HE.length) (hz : tsz = sr2lnkrtTuAsHTailSz sp.tail) :
    P[first hT tsz]? = some (sr2lake3sStBody (first hT tsz + 1) sr2lnkrtTuLayK) ∧
    P[first hT tsz + 1]? = some (sr2lake3FillBody (first hT tsz + 2)) ∧
    P[first hT tsz + 2]? = some (sr2lnkrexBody 3 1 (nl + 1) (nl + 2) nl (lamE L nc)) ∧
    P[entry hT tsz]? = some (body hT (first hT tsz)) ∧
    P[sr2lnkrtTuAsASMRPPSh hT tsz]? = some sr2lkrtShiftBody := by
  have ha' : Sr2lnkraAt P nl i hb b
      (sr2lnkrtTuAsTP17H Eb HE sp hb pdivB ppvB ++ (extra L nc nl hT tsz ++ [sr2lkrtShiftBody])) := ha
  let H := sr2lnkrtTuAsTP17H Eb HE sp hb pdivB ppvB
  have hbase : first hT tsz = hb + H.length := by
    simp only [first, sr2lnkrtTuAsWP1ppv, H, sr2lnkrtTuAsTP17H, List.length_cons,
      List.length_append, List.length_nil, sr2lnkrtTuAsTP15H_len, ht, hz]
    omega
  have he : ∀ j < 5, P[first hT tsz + j]? = (extra L nc nl hT tsz ++ [sr2lkrtShiftBody])[j]? := by
    intro j hj
    rw [hbase, Nat.add_assoc, ha'.2.2.2.2 (H.length + j)
      (by rw [List.length_append]; change H.length + j < H.length + (4 + 1); omega),
      List.getElem?_append_right (Nat.le_add_right H.length j), Nat.add_sub_cancel_left]
  have e4 : sr2lnkrtTuAsASMRPPSh hT tsz = first hT tsz + 4 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [extra] using he 0 (by decide)
  · simpa [extra] using he 1 (by decide)
  · simpa [extra] using he 2 (by decide)
  · simpa [extra, entry] using he 3 (by decide)
  · rw [e4]; simpa [extra] using he 4 (by decide)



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
The public program takes arbitrary extensions of the parameter block.
Internally use the base block, the canonical CSR and the smaller space limit.
The program and the size bound are fixed before any run is supplied.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace APSPResearch.Modular.SharedRows
open Light

/-- Only the spatial reserve grows. The count and time functions stay fixed. -/
noncomputable def sr2lnkrtTuAsASMWideK (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) :=
  sr2lnkrtTuAsWP4eK L nc η + 9 * sr2lnkrtTuAsTSK L nc om η

/-- BLDRC: the (N-independent) time of the copy stage, `= sr2lnkrtTuAsASMCpyT WideK np` definitionally
(`20 K + 36 + (30 np + 10)`); absorbed into `cP`/`cT`. -/
noncomputable def sr2lnkrtTuAsASMCpyC (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) : ℕ :=
  20 * sr2lnkrtTuAsASMWideK L nc om η + 36 + (30 * sr2lnkrmNp L.nb 0 + 10)

/-- Keep the edge input alive at the top of the tuple allocation. The extra
term is solely a lower bound on the caller's buffer exponent. -/
noncomputable def sr2lnkrtTuAsASMWideD0 (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc)
    (dE : ℚ → ℕ) (η : ℚ) :=
  max (sr2lnkrtTuAsWP4eD0 L nc dE η)
    (5 * (sr2lnkrtTuAsWP4eKY L nc η + 3 * sr2lnkrtTuAsTSK L nc om η)
      + (sr2lnkrtTuAsWP4eSY L nc η + 2 + 10) + 1)

theorem sr2lnkrtTuAsASMWide_shrink {need : List ℕ → Need} {ps : List ℕ} {lim : Limits} {x d s k u v : ℕ}
    (hs : s ≤ u) (hk : k ≤ v) (h : (sr2lnkrtTuAsWP4Need need u v ps).Ok lim x d) :
    (sr2lnkrtTuAsWP4Need need s k ps).Ok lim x d := by
  have hm := sr2lnkrtTuAsWP4b_pb_mono ps hs hk
  apply Light.Need.Ok.mono h <;> simp only [sr2lnkrtTuAsWP4Need, sr2lnkraAdd, sr2lnkrtTuAsWP4Own] <;> omega

/-- The code and time data for a fixed tolerance. -/
structure Sr2lnkrtTuAsASMPlan {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
    {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
    (QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)) (m : ℕ) (η : ℚ) where
  sp : ℕ → Sr2lnkrtTuAsHSpec
  sz : ℕ → List ℕ → sr2lnkrtTuAsWP6cSz
  Ce : ℝ
  Ke : ℕ
  Ne : ℕ

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}

namespace Sr2lnkrtTuAsASMPlan
variable (A : Sr2lnkrtTuAsASMPlan QE m η)
include A

noncomputable def Z (_A : Sr2lnkrtTuAsASMPlan QE m η) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lnkrtTuAsTP5Zc (sr2lnkrtTuAsWP4bC L nc η) N (sr2lnkraE S L η N es)

noncomputable def Ysz (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lnkrtTuAsWP6c_Ysz (sr2lnkrtTuAsWP4bCn L nc η) (sr2lnkrtTuAsWP4bEb L η) A.Ke N (A.sz N es)

noncomputable def cT : ℕ := ⌈A.Ce⌉₊ + 21 + sr2lnkrtTuAsASMCpyC L nc om η + 125 + 102648

/-- b = 0 for the internal time, b = 1 for the exported time. -/
noncomputable def Q (b N : ℕ) (es : List ℕ) : ℕ :=
  (A.cT + b) * (sr2lnkrtTuAsTP5Y N * sr2lnkrtTuAsWP6Q0 (A.Ysz N es))

noncomputable def T (b N : ℕ) (es : List ℕ) : ℕ := (A.Z N es + 1) * A.Q b N es

noncomputable def N0 : ℕ := max (sr2lnkrtTuAsWP4eN0 L nc QE.N0 η) A.Ne

noncomputable def need (_A : Sr2lnkrtTuAsASMPlan QE m η) : List ℕ → Need :=
  sr2lnkrtTuAsWP4Need (QE.need η) (sr2lnkrtTuAsWP4eS L nc η + 6 + 1) (sr2lnkrtTuAsASMWideK L nc om η)

noncomputable def ld (_A : Sr2lnkrtTuAsASMPlan QE m η) (hb : ℕ) : Stmt :=
  sr2lnkrtTuAsWP1cLd (sr2lnkrtTuAsWP1c m) hb m (sr2lnkrmNp L.nb 0)
    (sr2lnkrtTuAsASMEdC QE.c0 η) (sr2lnkrtTuAsASMEdD L nc om QE.d0 η) (sr2lnkrtTuAsWP1sb m)

/-- The rest code: `QPro ;; (CpyStage ;; rest1)` (BLDRP: the parameter block is copied to `Ph = PB + polyBound (WP4eS+6) WideK ps`
after `QPro`; the statement-level definitions live in `ASMRPprog`). -/
noncomputable def rest (nl hb : ℕ) : Stmt :=
  sr2lnkrtTuAsASMRPRestC (sr2lnkreDn18WnC L nc) L.nb m L.nb
    (hb + 1 + (QE.H η nl (hb + 1) (sr2lnkrmNp L.nb 0)).length)
    (sr2lnkrtTuAsHTailSz (A.sp nl).tail) (L.np - 1)
    (sr2lnkrtTuAsASMRPPSh (hb + 1 + (QE.H η nl (hb + 1) (sr2lnkrmNp L.nb 0)).length)
      (sr2lnkrtTuAsHTailSz (A.sp nl).tail))
    (2 ^ (sr2lnkrtTuAsWP4eS L nc η + 6)) (sr2lnkrtTuAsASMWideK L nc om η) (sr2lnkrmNp L.nb 0)
    (Sr2lnkrtTuAsPrefill.entry (hb + 1 + (QE.H η nl (hb + 1) (sr2lnkrmNp L.nb 0)).length)
      (sr2lnkrtTuAsHTailSz (A.sp nl).tail))

noncomputable def body (nl hb _np : ℕ) : Stmt :=
  sr2lnkrtTuAsASMWrapBody (A.ld hb) (sr2lnkrtTuAsWP1c m) (A.rest nl hb)

noncomputable def helpers (nl hb _np : ℕ) : List Stmt :=
  sr2lnkrtTuAsTP17H (QE.body η nl (hb + 1) (sr2lnkrmNp L.nb 0))
    (QE.H η nl (hb + 1) (sr2lnkrmNp L.nb 0)) (A.sp nl) hb
    (sr2lnkrtTuAsTDPDivBody (nl + 1) (nl + 2) nl)
    (sr2lnkrexBody 3 2 (nl + 1) (nl + 2) nl (sr2lnkrtTuAsWP3E L nc)) ++
  sr2lnkrtTuAsASMRPExtra L nc nl
    (hb + 1 + (QE.H η nl (hb + 1) (sr2lnkrmNp L.nb 0)).length)
    (sr2lnkrtTuAsHTailSz (A.sp nl).tail)

/-- Rate, size and loader facts. The first size clause has the shape of ASMZ_hsz_inst. -/
structure Good : Prop where
  hCe : 0 ≤ A.Ce
  hTed : ∀ N es, A.Ne ≤ N → S.dom (es.map (srExchRate N)) →
    (QE.T η N es : ℝ) ≤ sr2lcPow A.Ce A.Ke N (sr2lnkraE S L η N es)
  hsz : ∃ (csz : ℝ) (k N1 : ℕ), 0 ≤ csz ∧ 1 ≤ N1 ∧
    ∀ N es, N1 ≤ N → S.dom (es.map (srExchRate N)) → ∀ x ∈ (A.sz N es).items,
      (x : ℝ) ≤ csz * (Real.log N + 1) ^ k
  hload : ∀ N es, A.N0 ≤ N → S.dom (es.map (srExchRate N)) →
    m ≤ (A.sz N es).ne ∧ sr2lnkrmNp L.nb 0 ≤ (A.sz N es).np ∧
    (sr2lkrwPolyE (sr2lnkrtTuAsASMEdC QE.c0 η) (sr2lnkrtTuAsASMEdD L nc om QE.d0 η)).cost ≤ (A.sz N es).pe

theorem shift (N : ℕ) (es : List ℕ) : A.T 0 N es + 40 ≤ A.T 1 N es :=
  sr2lnkrtTuAsASMWrap_shift (A.Z N es) (A.Ysz N es) A.cT N

theorem cost_Q (h : A.Good) :
    ∃ (N1 : ℕ) (cq : ℝ) (K : ℕ), 0 ≤ cq ∧ ∀ N es, N1 ≤ N → S.dom (es.map (srExchRate N)) →
      (A.Q 1 N es : ℝ) ≤ cq * (Real.log N + 1) ^ K := by
  obtain ⟨csz, k, N1, hc, _, hz⟩ := h.hsz
  obtain ⟨cq, hcq, hq⟩ := sr2lnkrtTuAsWP6c_ZQ (Pd := fun N es => S.dom (es.map (srExchRate N)))
    (Cn := sr2lnkrtTuAsWP4bCn L nc η) (Eb := sr2lnkrtTuAsWP4bEb L η) (Ke := A.Ke)
    (sz := A.sz) (cT := A.cT + 1) (k := k) (N1 := N1) hc
    (fun N es hN hd => hz N es (le_trans (le_max_right _ _) hN) hd)
  exact ⟨max 1 N1, cq, 3 * (k + A.Ke + 1) + 1, hcq, hq⟩

theorem cost_Z (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hη : 0 < η) :
    ∃ (N1 : ℕ) (cz : ℝ), 0 ≤ cz ∧ ∀ N es, N1 ≤ N → S.dom (es.map (srExchRate N)) →
      ((A.Z N es + 1 : ℕ) : ℝ) ≤ cz * (N : ℝ) ^ ((sr2lnkraE S L η N es : ℚ) : ℝ) :=
  sr2lnkrtTuAsWP6_hZ (Pd := fun N es => S.dom (es.map (srExchRate N)))
    (Ef := sr2lnkraE S L η) (sr2lnkrtTuAsASMG_WP4bC_nonneg L nc η) (fun _ _ hd => by
      have hh := sr2lnkre_exps hset hF hη hd
      linarith [hh.1, hh.2.2.1])

theorem loader_time (h : A.Good) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hη : 0 < η) {N : ℕ} {es : List ℕ} (hN : A.N0 ≤ N) (hd : S.dom (es.map (srExchRate N)))
    (h1 : 1 ≤ N) :
    sr2lnkrtTuAsTP16Time (sr2lnkrtTuAsWP1c m) m (sr2lnkrmNp L.nb 0)
      (sr2lnkrtTuAsASMEdC QE.c0 η) (sr2lnkrtTuAsASMEdD L nc om QE.d0 η) (sr2lnkrtTuAsWP1sb m) (QE.T η N es) + 12 ≤ A.T 0 N es := by
  obtain ⟨hne, hnp, hpe⟩ := h.hload N es hN hd
  have hh := sr2lnkre_exps hset hF hη hd
  refine le_trans (sr2lnkrtTuAsASMGuard_empty_time (sz := A.sz N es) (sr2lnkrtTuAsWP1c m) (sr2lnkrtTuAsWP1sb m)
    (sr2lnkrtTuAsWP4bCn L nc η) (sr2lnkrtTuAsWP4bEb L η) 125
    (sr2lnkrtTuAsASMG_WP4bC_nonneg L nc η) h.hCe h1 (by linarith [hh.1, hh.2.2.1])
    (h.hTed N es (le_trans (le_max_right _ _) hN) hd) hne hnp hpe) ?_
  unfold Sr2lnkrtTuAsASMPlan.T Sr2lnkrtTuAsASMPlan.Q Sr2lnkrtTuAsASMPlan.cT
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

end Sr2lnkrtTuAsASMPlan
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
Separate the data shared by the loader and the positive-edge construction.
The loader only observes the CSR coordinates of q, so its header is available
for the actual layout chosen after the loader runs.
-/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
namespace APSPResearch.Modular.SharedRows
open Light

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}

structure Sr2lnkrtTuAsASMCase (A : Sr2lnkrtTuAsASMPlan QE m η) where
  P : Program
  nl : ℕ
  i : ℕ
  hb : ℕ
  c : ℕ
  d : ℕ
  lim : Limits
  dp : ℕ
  N : ℕ
  es : List ℕ
  numR : ℕ
  numI : ℕ
  numJ : ℕ
  w : ℕ
  nP : ℕ
  inst : SrListInst numR numI numJ w
  μ : ℕ → ℤ
  csr : SrListCsr inst μ
  π : Fin numJ → Fin nP
  POOL : ℕ
  SLOTS : ℕ
  FR : ℕ
  PH : ℕ
  TUP : ℕ
  φ : Fin (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lnkraFam S L hk hL nc om η N es inst π (Sr2lcRd.ofCsr csr)).rad
  ξ : ℕ → ZMod (2 ^ w)

namespace Sr2lnkrtTuAsASMCase
variable {A : Sr2lnkrtTuAsASMPlan QE m η} (I : Sr2lnkrtTuAsASMCase A)
noncomputable section

def ps := sr2lkrwPs I.N I.numR I.numI I.numJ I.w
def bT := sr2lkrwBnd I.c I.d I.ps
def bE := sr2lkrwBnd (sr2lnkrtTuAsASMEdC QE.c0 η) (sr2lnkrtTuAsASMEdD L nc om QE.d0 η) I.ps
def PB := I.TUP + I.bT
def EDG := I.PB - I.bE
def D := sr2lnkrtTuAsASMSpaceD (QE.need η) (sr2lnkrtTuAsWP4eS L nc η + 6)
  (sr2lnkrtTuAsASMWideK L nc om η) I.ps (sr2lnkrmNp L.nb 0)
def fam := sr2lnkraFam S L hk hL nc om η I.N I.es I.inst I.π (Sr2lcRd.ofCsr I.csr)
def args := sr2lcArgs I.csr I.N I.nP I.POOL I.SLOTS ++ [(I.FR : ℤ), I.PH, I.TUP] ++
  I.es.map (fun e : ℕ => (e : ℤ)) ++ [(I.PB : ℤ)]
def Tld := sr2lnkrtTuAsTP16Time (sr2lnkrtTuAsWP1c m) m (sr2lnkrmNp L.nb 0)
  (sr2lnkrtTuAsASMEdC QE.c0 η) (sr2lnkrtTuAsASMEdD L nc om QE.d0 η) (sr2lnkrtTuAsWP1sb m) (QE.T η I.N I.es)
def loc (r : ℤ) := sr2lnkrtTuAsTP16Fin (sr2lnkrtTuAsWP1c m) m (sr2lnkrmNp L.nb 0)
  I.bE (sr2lnkrtTuAsWP1sb m) (frame I.args) r
def mem (μ' : ℕ → ℤ) := sr2lnkrtTuAsTP16Mem I.PB (sr2lnkrmNp L.nb 0) I.μ μ'
def post := sr2lnkrtTuAsASMGuardPost hk hL nc om η I.N I.es I.inst I.μ I.csr I.π I.φ I.ξ I.TUP I.bT

/-- All hypotheses refer to the inner limit and the canonical CSR. -/
structure Ok : Prop where
  hin : Sr2lnkraAt I.P I.nl I.i I.hb (A.body I.nl I.hb (sr2lnkrmNp L.nb 0))
    (A.helpers I.nl I.hb (sr2lnkrmNp L.nb 0))
  hc : sr2lnkrtTuAsWP4eC0 (sr2lnkrtTuAsASMEdC QE.c0) η ≤ I.c
  hd : sr2lnkrtTuAsWP4eD0 L nc (sr2lnkrtTuAsASMEdD L nc om QE.d0) η ≤ I.d
  hN : A.N0 ≤ I.N
  pre : Sr2lcPre S η I.N I.es I.inst I.μ I.csr I.lim I.π I.POOL I.SLOTS I.TUP
  hpe : I.fam.pe (sr2lcDigits I.φ) ≤ I.fam.peB
  hdig : Sr2lcDigitsAt I.μ I.FR (sr2lcDigits I.φ)
  hfr : I.FR + I.fam.nd ≤ I.TUP
  hph : Sr2lcPhasesAt I.μ I.PH (I.fam.frame I.φ).nCls I.ξ
  hpb : I.PH + (I.fam.frame I.φ).nCls ≤ I.TUP
  hseg : Seg I.μ I.PB (sr2lnkraPar L nc η 0 [] I.N I.es)
  hok : (sr2lnkrtTuAsWP4eNeed L nc QE.need η I.ps).Ok I.lim (I.PB + sr2lnkrmNp L.nb 0) I.dp
  hokWide : (sr2lnkrtTuAsWP4Need (QE.need η) (sr2lnkrtTuAsWP4eS L nc η + 6)
    (sr2lnkrtTuAsASMWideK L nc om η) I.ps).Ok I.lim (I.PB + sr2lnkrmNp L.nb 0) I.dp
  hdWide : 5 * (sr2lnkrtTuAsWP4eKY L nc η + 3 * sr2lnkrtTuAsTSK L nc om η)
    + (sr2lnkrtTuAsWP4eSY L nc η + 2 + 10) + 1 ≤ I.d
  hlim : I.lim.space = I.PB + I.D
  hword : ((I.PB + I.D + polyBound (sr2lnkrtTuAsWP4eS L nc η)
    (sr2lnkrtTuAsWP4eK L nc η) I.ps : ℕ) : ℤ) ≤ I.lim.word
  hwide : ((I.PB + I.D + polyBound (sr2lnkrtTuAsWP4eS L nc η + 6)
    (sr2lnkrtTuAsASMWideK L nc om η) I.ps : ℕ) : ℤ) ≤ I.lim.word
  hblw : I.csr.L_OFF + I.numR * I.numJ < I.TUP ∧ I.csr.L_VAL + I.csr.lOff (I.numR * I.numJ) ≤ I.TUP ∧
    I.csr.T_TAB + I.numI * I.numJ ≤ I.TUP ∧ I.csr.E_OFF + I.numR + 1 ≤ I.TUP ∧
    I.csr.E_I + I.csr.eOff I.numR ≤ I.TUP ∧ I.csr.E_D + I.csr.eOff I.numR ≤ I.TUP

def q0 : Sr2lnkrtTuAsTDQTIn :=
  { sr2lnkrtTuAsASMGq L.nb (sr2lnkreDn18WnC L nc) with
    numR := I.numR, numJ := I.numJ, nIc := I.numI, TS := I.csr.T_TAB, EO := I.csr.E_OFF
    EI := I.csr.E_I, ED := I.csr.E_D, LO := I.csr.L_OFF, LV := I.csr.L_VAL, PH := I.PH
    psEIc := I.csr.eOff I.numR, lvN := I.csr.lOff (I.numR * I.numJ) }

theorem q0_ok : sr2lnkrtTuAsWP2Qc I.csr I.PH I.q0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def Hdr (r : ℤ) (μ' : ℕ → ℤ) (CLS nE nT : ℕ) (q : Sr2lnkrtTuAsTDQTIn) : Prop :=
  let t := sr2lnksT L nc η I.N I.es
  let Γ := sr2lnkreΓ hk hL nc om η I.N I.es
  let Z := sr2lnkreZ hk hL nc om η I.N I.es
  Sr2lnkrtTuAsWP2Hdr hk hL nc om η I.N I.es I.lim I.inst I.μ I.csr I.π I.φ 0
    (sr2lnkrtTuAsWP1c m) (sr2lnkrmM L.nb) I.PB (I.PB + sr2lnkrmNp L.nb 0) t Γ.Kc
    (Z.nTag t) (Z.nFam t) (Z.nBlk t) (Γ.PA t) (Γ.PV t) I.EDG nE CLS nT I.TUP I.FR I.POOL I.PH I.PB
    sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) I.bT I.bE q (I.loc r) (I.mem μ')

/-- A genuine header at every layout with the same input fields. -/
theorem hdr_for {r : ℤ} {μ' : ℕ → ℤ} {CLS nE nT : ℕ}
    (h : I.Hdr r μ' CLS nE nT I.q0) (q : Sr2lnkrtTuAsTDQTIn)
    (hc : sr2lnkrtTuAsWP2Qc I.csr I.PH q) : I.Hdr r μ' CLS nE nT q := by
  unfold Hdr at *
  obtain ⟨a,b,c,d,e,f,g,u,v,i,j,k⟩ := hc
  refine { h with hMt1 := ?_, hEO := ?_, hnI := ?_, hin0 := ?_ }
  · simp only [Sr2lnkrtTuAsTDQTIn.numRJ, d, a, b, g, j, k]
    exact h.hMt1
  · simp only [Sr2lnkrtTuAsTDQTIn.numRJ, d, a, b, g]
    exact h.hEO
  · rw [b]
    exact h.hnI
  · intro x hx
    rw [h.hin0 x hx]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [sr2lnkrtTuAsTDQTVals, q0, a, c, d, e, f, g, u, v, i]

structure Loaded (r : ℤ) (μ' : ℕ → ℤ) (CLS nE nT : ℕ) : Prop where
  ld : Ends I.lim I.P I.dp (A.ld I.hb) ⟨frame I.args, I.μ⟩ I.Tld
    (fun σ => σ = ⟨I.loc r, I.mem μ'⟩)
  header : ∀ q, sr2lnkrtTuAsWP2Qc I.csr I.PH q → I.Hdr r μ' CLS nE nT q
  edges : ∃ END : ℕ, CLS ≤ END ∧ END ≤ I.EDG + I.bE ∧
    Sr2lcEdgesLoc (I.mem μ') I.EDG CLS L.nb END I.inst (I.fam.pv I.π)
      (I.fam.frame I.φ) (I.fam.etup I.φ) ((I.fam.tups I.φ sr2lcξ0).map fun c => (c.pop, c.sig))

/-- The only run-specific construction still required (BLDRP: stated semantically, independent of the record type that produces it).
The positive hypothesis is discharged by the RAM branch.
The old form `∃ sy : EZRes .., EZRest sy = A.rest` is
`Positive_of_ez` (BldRPb, for `CpyEZRes`). -/
def Positive : Prop :=
  ∀ (r : ℤ) (μ' : ℕ → ℤ) (CLS nE nT : ℕ), I.Loaded r μ' CLS nE nT → 0 < nE →
    ∃ T2, (I.Tld + 5) + T2 ≤ A.T 0 I.N I.es ∧
      Ends I.lim I.P I.dp (A.rest I.nl I.hb) ⟨I.loc r, I.mem μ'⟩ T2 (fun σ => I.post (σ.loc 0) σ.mem)

end
end Sr2lnkrtTuAsASMCase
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
Run the existing edge package, then either write the empty output immediately
or use the supplied positive construction. Only this last construction is
parametric in the actual realization of the nonempty suffix.
-/
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 4096
namespace APSPResearch.Modular.SharedRows
open Light

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om)} {m : ℕ} {η : ℚ}
  {A : Sr2lnkrtTuAsASMPlan QE m η}

namespace Sr2lnkrtTuAsASMCase
variable (I : Sr2lnkrtTuAsASMCase A)

theorem load (hnc : 0 < nc) (har : Sr2Arity S m) (hη : 0 < η) (hη' : η ≤ sr2lnkEmax L)
    (H : I.Ok) : ∃ r μ' CLS nE nT, I.Loaded r μ' CLS nE nT := by
  have he : I.es.length = m := by simpa using har _ H.pre.dom
  have hX := sr2lnkrtTuAsASMPrefix_nil L.nb 0
  have hAt := H.hin
  unfold Sr2lnkrtTuAsASMPlan.helpers at hAt
  have hEd := QE.meets η I.P I.nl I.hb (I.hb + 1) 0 [] hη hη' hX
    (sr2lnkrtTuAsASML_edAt (Sr2lnkrtTuAsPrefill.prefix_at hAt)) (sr2lnkrtTuAsASMEdC QE.c0 η) (sr2lnkrtTuAsASMEdD L nc om QE.d0 η)
    (sr2lnkrtTuAsASMEdC_ge QE.c0 η) (sr2lnkrtTuAsASMEdD_ge L nc om QE.d0 η)
  let PK := sr2lnkrtTuAsWP4e_pkgNeed L nc QE.need (sr2lnkrtTuAsASMEdC QE.c0) (sr2lnkrtTuAsASMEdD L nc om QE.d0) QE.N0
  have hn := PK.hN0 η I.N (le_trans (le_max_left _ _) H.hN)
  have hc : (sr2lnkrtTuAsASMEdC QE.c0) η + 1 ≤ I.c := H.hc
  have hd : (sr2lnkrtTuAsASMEdD L nc om QE.d0) η + 1 ≤ I.d := (PK.hd0 η).1.trans H.hd
  have hOk := H.hok
  unfold sr2lnkrtTuAsWP4eNeed ps at hOk
  obtain ⟨r, μ', CLS, nE, nT, hld, hhdr, hedges⟩ :=
    sr2lnkrtTuAsASML_main hk hL nc hnc om hη hX hEd hc hd I.lim I.dp I.N I.es
      I.inst I.μ I.csr I.π I.POOL I.SLOTS I.FR I.PH I.TUP I.φ hn.1 hn.2.1
      H.pre H.hpe H.hdig H.hfr H.hseg (sr2lnkrtTuAsASML_hed1 hOk)
      (sr2lnkrtTuAsWP1c m) (sr2lnkrtTuAsWP1sb m) (by rw [he]; exact le_rfl) le_rfl
      I.q0 I.q0_ok (sr2lnkrtTuAsASML_hnJw hOk)
      sr2lnkrtTuAsWP1jFR sr2lnkrtTuAsWP1jPOOL (sr2lnkrtTuAsWP1jPB m) rfl rfl (by rw [he]; rfl)
  rw [he] at hld hhdr
  exact ⟨r, μ', CLS, nE, nT, hld, I.hdr_for hhdr, hedges⟩

theorem run (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (har : Sr2Arity S m)
    (hη : 0 < η) (hη' : η ≤ sr2lnkEmax L) (hA : A.Good) (H : I.Ok) (positive : I.Positive)
    (raw : List ℤ) (hcl : Ends I.lim I.P I.dp sr2lnkrtTuAsASMClamp ⟨frame raw, I.μ⟩ 40
      (fun σ => σ = ⟨frame I.args, I.μ⟩)) :
    Meets I.lim I.P I.i I.dp raw I.μ (A.T 1 I.N I.es) I.post := by
  obtain ⟨r, μ', CLS, nE, nT, HH⟩ := I.load hnc har hη hη' H
  have hdr := HH.header I.q0 I.q0_ok
  unfold Hdr at hdr
  have hn := (sr2lnkrtTuAsWP4e_pkgNeed L nc QE.need (sr2lnkrtTuAsASMEdC QE.c0) (sr2lnkrtTuAsASMEdD L nc om QE.d0) QE.N0).hN0 η I.N
    (le_trans (le_max_left _ _) H.hN)
  have hsp : I.PB ≤ I.lim.space := H.hlim.symm ▸ Nat.le_add_right _ _
  have hw : (I.PB : ℤ) ≤ I.lim.word := le_trans (by exact_mod_cast hsp) H.hok.space
  have htime : I.Tld + 12 ≤ A.T 0 I.N I.es :=
    A.loader_time hA hset hF hη H.hN H.pre.dom hn.2.2.2
  have hcode := H.hin.2.2.2.1
  unfold Sr2lnkrtTuAsASMPlan.body at hcode
  exact sr2lnkrtTuAsASMWrap_meets I.ξ hdr hcode hcl HH.ld hsp hw
    (A.shift I.N I.es) htime (positive r μ' CLS nE nT HH)

end Sr2lnkrtTuAsASMCase

namespace Sr2lnkrtTuAsASMPlan

/-- Full TuC for the uniform body, including arbitrary estimator extensions. -/
theorem meets (A : Sr2lnkrtTuAsASMPlan QE m η)
    (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (har : Sr2Arity S m)
    (hη : 0 < η) (hη' : η ≤ sr2lnkEmax L) (hA : A.Good)
    (positive : ∀ I : Sr2lnkrtTuAsASMCase A, I.Ok → I.Positive)
    (Q' : Program) (nl i hb nX : ℕ) (ssX : List Sr2lvkdrLS) (hX : Sr2lnkrbXOk L.nb nX ssX)
    (hAt : Sr2lnkraAt Q' nl i hb (A.body nl hb (sr2lnkrmNp L.nb nX)) (A.helpers nl hb (sr2lnkrmNp L.nb nX)))
    (c d : ℕ) (hc : sr2lnkrtTuAsWP4eC0 (sr2lnkrtTuAsASMEdC QE.c0) η ≤ c) (hd : sr2lnkrtTuAsASMWideD0 L nc om (sr2lnkrtTuAsASMEdD L nc om QE.d0) η ≤ d) :
    Sr2lnkraTuC S L hk hL nc om η Q' i (sr2lnkrmNp L.nb nX) c d (sr2lnkraPar L nc η nX ssX)
      A.need (A.T 1) A.N0 := by
  apply sr2lnkrtTuAsASMPrefix_tu hX
  intro lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR PH TUP φ ξ
    hN hpre hpe hdig hfr hph hpb hseg hok
  let ps := sr2lkrwPs N numR numI numJ w
  let PB := TUP + sr2lkrwBnd c d ps
  let np := sr2lnkrmNp L.nb 0
  let s := sr2lnkrtTuAsWP4eS L nc η + 6
  let k := sr2lnkrtTuAsASMWideK L nc om η
  let D := sr2lnkrtTuAsASMSpaceD (QE.need η) s k ps np
  let lim0 := sr2lnkrtTuAsWP5bLim0 lim (PB + D)
  unfold need at hok
  obtain ⟨hS, hok0, hword, hD⟩ := sr2lnkrtTuAsASMSpace_split hok
  have hs : 1 ≤ s := by
    have := sr2lnkrtTuAsWP4e_hs L nc η
    unfold s
    omega
  have hk0 : 1 ≤ k := by
    have hY : 1 ≤ sr2lnkrtTuAsWP4eKY L nc η := by unfold sr2lnkrtTuAsWP4eKY; omega
    have := sr2lnkrtTuAsWP4e_hk L nc η
    unfold k sr2lnkrtTuAsASMWideK
    omega
  have hsent : TUP + 2^(w+1) ≤ lim0.space := by
    change TUP + 2^(w+1) ≤ PB + D
    have hb : TUP ≤ PB := Nat.le_add_right _ _
    have hsen : 2^(w+1) ≤ polyBound s k ps := sr2lnkrtTuAsASMSpace_sentinel N numR numI numJ w hs hk0
    change np + polyBound s k ps ≤ D at hD
    omega
  let I : Sr2lnkrtTuAsASMCase A :=
    ⟨Q', nl, i, hb, c, d, lim0, dp, N, es, numR, numI, numJ, w, nP, inst, μ, sr2lkrcCsr csr,
      π, POOL, SLOTS, FR, PH, TUP, φ, ξ⟩
  have hs0 : sr2lnkrtTuAsWP4eS L nc η ≤ s := Nat.le_add_right _ _
  have hk1 : sr2lnkrtTuAsWP4eK L nc η ≤ k := Nat.le_add_right _ _
  have hsm := sr2lnkrtTuAsASMWide_shrink hs0 hk1 hok0
  have hwsm : ((I.PB + I.D + polyBound (sr2lnkrtTuAsWP4eS L nc η)
      (sr2lnkrtTuAsWP4eK L nc η) I.ps : ℕ) : ℤ) ≤ I.lim.word :=
    le_trans (Int.ofNat_le.mpr (Nat.add_le_add_left (sr2lnkrtTuAsWP4b_pb_mono _ hs0 hk1) _)) hword
  have H : I.Ok :=
    ⟨hAt, hc, (max_le_iff.mp hd).1, hN, sr2lnkrtTuAsASMSpace_pre hpre hsent, hpe, hdig, hfr, hph, hpb, hseg, hsm,
      hok0, (max_le_iff.mp hd).2, rfl, hwsm, hword, sr2lkrc_blw csr hpre.room.below⟩
  apply sr2lnkrtTuAsWP5b_meets_lift hS
  refine I.run hset hF hnc har hη hη' hA H (positive I H) _ ?_
  have hcl := sr2lnkrtTuAsASMClamp_ends (lim := lim0) (P := Q') (d := dp) csr N nP POOL SLOTS
    ([(FR : ℤ), PH, TUP] ++ es.map (fun x : ℕ => (x : ℤ)) ++ [(PB : ℤ)]) hpre.room.below ((Nat.le_add_right _ _).trans hsent) hok0.space
  simp only [Sr2lnkrtTuAsASMCase.args, List.append_assoc] at hcl ⊢
  exact hcl

end Sr2lnkrtTuAsASMPlan

/-- A single valid-tolerance plan is chosen before all run-specific witnesses. -/
theorem sr2lnkrtTuAsASM_package (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hnc : 0 < nc) (har : Sr2Arity S m)
    (plans : ∀ η : ℚ, Sr2lnkrtTuAsASMPlan QE m η)
    (good : ∀ η, 0 < η → η ≤ sr2lnkEmax L → (plans η).Good)
    (positive : ∀ η, 0 < η → η ≤ sr2lnkEmax L →
      ∀ I : Sr2lnkrtTuAsASMCase (plans η), I.Ok → I.Positive) :
    Nonempty (Sr2lnkraPkg S L nc (Sr2lnkraTuC S L hk hL nc om)) := by
  refine sr2lnkra_tu_of_parts
    { body := fun η => (plans η).body
      H := fun η => (plans η).helpers
      c0 := sr2lnkrtTuAsWP4eC0 (sr2lnkrtTuAsASMEdC QE.c0)
      d0 := sr2lnkrtTuAsASMWideD0 L nc om (sr2lnkrtTuAsASMEdD L nc om QE.d0)
      need := fun η => (plans η).need
      hneed := fun η hη => sr2lnkrtTuAsWP4_hneed (QE.hneed η hη) _ _
      N0 := fun η => (plans η).N0
      Z := fun η => (plans η).Z
      Q := fun η => (plans η).Q 1
      hZ := fun η hη _ => (plans η).cost_Z hset hF hη
      hQ := fun η hη hη' => (plans η).cost_Q (good η hη hη')
      meets := ?_ }
  intro η Q' nl i hb nX ssX hη hη'
  exact (plans η).meets hset hF hnc har hη hη' (good η hη hη') (positive η hη hη') Q' nl i hb nX ssX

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
# ASM bucket Z, part b: geometry size bounds from `dom` alone (`ModSr2LayNestedKindRamTuAsASMZb`)

Prefix `sr2lnkrtTuAsASMZ`. Agent Z. Copies of `sr2lnkrpa_t/_Kc/_BT/_BF/_BI/_BA` (PeNdA/PeCs) with `hpre : Sr2lcPre ..` replaced by `hdom : S.dom (es.map (srExchRate N))`
(their proofs use `hpre.dom` only), so they apply to `N es` with only `dom`, as `hsz` needs. Bounds are linear in `log2 N + 1`
(`geo_log2_prod`: `log2 prod <= e (log2 N + 1)`), i.e. polylog of degree 1.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Finset

section Geo

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ} (hnc : 0 < nc) (hη : 0 ≤ η)
  (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) (hdom : S.dom (sr2lnksXs N es))

include hk hL hnc hη hN hdom

theorem sr2lnkrtTuAsASMZ_N2 : 2 ≤ N := by
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  exact le_trans (by
    have : 1 ≤ sr2lnkK L * sr2lnkBp L nc := Nat.mul_pos (sr2lnkK_pos L) hbp
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right two_pos this) hN

theorem sr2lnkrtTuAsASMZ_geo_t : sr2lnksT L nc η N es ≤ sr2lnkvKt L η * (Nat.log2 N + 1) := by
  have h := sr2lnkv_tlog hk hL nc hnc hη hdom
  have hM := sr2lnkM_pos L
  nlinarith

theorem sr2lnkrtTuAsASMZ_geo_ks : ∀ j, sr2lnksKs L nc η N es j ≤ sr2lnkB L := by
  have hLr := sr2lnkq_Lr hk hL nc hη hN
  exact (sr2lnks_group hL hnc hdom hLr).2.1

theorem sr2lnkrtTuAsASMZ_geo_Kc (om : Sr2lnkxOm L nc) :
    (sr2lnkreΓ hk hL nc om η N es).Kc ≤ L.nb * sr2lnkB L :=
  sr2lnkw_Kc_le L _ nc _ η N es om (sr2lnkrtTuAsASMZ_geo_ks hk hL nc hnc hη hN hdom)

theorem sr2lnkrtTuAsASMZ_geo_nTag (om : Sr2lnkxOm L nc) :
    (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es) ≤ sr2lnkrpd2X L nc η N := by
  have hN2 := sr2lnkrtTuAsASMZ_N2 hk hL nc hnc hη hN hdom
  have hks := sr2lnkrtTuAsASMZ_geo_ks hk hL nc hnc hη hN hdom
  have htl := sr2lnkrtTuAsASMZ_geo_t hk hL nc hnc hη hN hdom
  exact (sr2lnkw_nTag_le hks _).trans (sr2lnkw_two_pow_le hN2 htl _)

theorem sr2lnkrtTuAsASMZ_geo_nFam (om : Sr2lnkxOm L nc) :
    (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es) ≤ sr2lnkrpd2X L nc η N := by
  have h := sr2lnkrtTuAsASMZ_geo_nTag hk hL nc hnc hη hN hdom om
  have e := sr2lnkrpd_nTag_eq (sr2lnkreZ hk hL nc om η N es)
    (fun g => sr2lnkt_split_hZ hk hL _ _ _ η N es om g) (sr2lnksT L nc η N es)
  have hpos : 0 < sr2lnktNI (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) := by
    have := sr2lnkw_nTag_eq L _ nc (sr2lnkp_caps hk hL nc) η N es om (sr2lnksT L nc η N es)
    have h0 : 0 < (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es) := by
      rw [this]; positivity
    rw [e] at h0
    exact Nat.pos_of_mul_pos_left h0
  rw [e] at h
  exact le_trans (Nat.le_mul_of_pos_right _ hpos) h

theorem sr2lnkrtTuAsASMZ_geo_NI (om : Sr2lnkxOm L nc) :
    sr2lnktNI (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ≤ sr2lnkrpd2X L nc η N := by
  have h := sr2lnkrtTuAsASMZ_geo_nTag hk hL nc hnc hη hN hdom om
  have e := sr2lnkrpd_nTag_eq (sr2lnkreZ hk hL nc om η N es)
    (fun g => sr2lnkt_split_hZ hk hL _ _ _ η N es om g) (sr2lnksT L nc η N es)
  rw [e] at h
  exact le_trans (Nat.le_mul_of_pos_left _ (sr2lnkrpd_nFam_pos _ _)) h

theorem sr2lnkrtTuAsASMZ_geo_PA (om : Sr2lnkxOm L nc) :
    (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) ≤ sr2lnkrpd2X L nc η N := by
  have hN2 := sr2lnkrtTuAsASMZ_N2 hk hL nc hnc hη hN hdom
  have htl := sr2lnkrtTuAsASMZ_geo_t hk hL nc hnc hη hN hdom
  exact (sr2lnkw_PA_le (sr2lnkrtTuAsASMZ_geo_ks hk hL nc hnc hη hN hdom) _).trans
    (sr2lnkw_two_pow_le hN2 htl _)

end Geo

/-- `log2 (N^e) <= e (log2 N + 1)`. -/
theorem sr2lnkrtTuAsASMZ_log2_pow (N e : ℕ) : Nat.log2 (N ^ e) ≤ e * (Nat.log2 N + 1) := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp; rfl
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [Nat.zero_pow he]
  · have h1 : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
    have h2 : N ^ e < 2 ^ ((Nat.log2 N + 1) * e) := by
      rw [pow_mul]; exact Nat.pow_lt_pow_left h1 (by omega)
    have := (Nat.log2_lt (by positivity)).2 h2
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
# ASM bucket Z, part c: `PL` combinators and the explicit stage times (`ModSr2LayNestedKindRamTuAsASMZc`)

Prefix `sr2lnkrtTuAsASMZ`. Agent Z. `PL` (ASMZa) closed under `mul`, `ldT` (long division time), conditional `of_le`; `plsolve` tactic closes `PL S (fun N es => <sum/product of atoms>)`.
Then the explicit stage times (the CHOSEN values of the free fields) and their `PL` from `PL` of the atoms.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch.Modular.SharedRows

open Light

variable {S : Sr2NodeSpec}

theorem sr2lnkrtTuAsASMZ_PL_mul' {f g : ℕ → List ℕ → ℕ} (hf : sr2lnkrtTuAsASMZPL S f)
    (hg : sr2lnkrtTuAsASMZPL S g) : sr2lnkrtTuAsASMZPL S (fun N es => f N es * g N es) := by
  obtain ⟨c1, k1, n1, hc1, h11, hb1⟩ := hf
  obtain ⟨c2, k2, n2, hc2, h12, hb2⟩ := hg
  refine ⟨c1 * c2, k1 + k2, max n1 n2, by positivity, le_trans h11 (le_max_left _ _), fun N es hN hd => ?_⟩
  have e1 := hb1 N es (le_trans (le_max_left _ _) hN) hd
  have e2 := hb2 N es (le_trans (le_max_right _ _) hN) hd
  push_cast
  calc (f N es : ℝ) * g N es ≤ (c1 * (Real.log N + 1) ^ k1) * (c2 * (Real.log N + 1) ^ k2) :=
        mul_le_mul e1 e2 (Nat.cast_nonneg _) (by positivity)
    _ = c1 * c2 * (Real.log N + 1) ^ (k1 + k2) := by rw [pow_add]; ring

theorem sr2lnkrtTuAsASMZ_PL_add' {f g : ℕ → List ℕ → ℕ} (hf : sr2lnkrtTuAsASMZPL S f)
    (hg : sr2lnkrtTuAsASMZPL S g) : sr2lnkrtTuAsASMZPL S (fun N es => f N es + g N es) :=
  sr2lnkrtTuAsASMZ_PL_add hf hg

theorem sr2lnkrtTuAsASMZ_PL_const' (c : ℕ) : sr2lnkrtTuAsASMZPL S (fun _ _ => c) :=
  sr2lnkrtTuAsASMZ_PL_const S c

/-- conditional comparison -/
theorem sr2lnkrtTuAsASMZ_PL_of_le_cond {f g : ℕ → List ℕ → ℕ} (hg : sr2lnkrtTuAsASMZPL S g) (N0 : ℕ)
    (h : ∀ N es, N0 ≤ N → S.dom (es.map (srExchRate N)) → f N es ≤ g N es) : sr2lnkrtTuAsASMZPL S f := by
  obtain ⟨c, k, N1, hc, h1, hb⟩ := hg
  exact ⟨c, k, max N1 N0, hc, le_trans h1 (le_max_left _ _), fun N es hN hd =>
    le_trans (by exact_mod_cast h N es (le_trans (le_max_right _ _) hN) hd)
      (hb N es (le_trans (le_max_left _ _) hN) hd)⟩

/-- `log2 N + 1` is polylog. -/
theorem sr2lnkrtTuAsASMZ_PL_log2N : sr2lnkrtTuAsASMZPL S (fun N _ => Nat.log2 N + 1) := by
  refine ⟨2, 1, 1, by norm_num, le_rfl, fun N es hN _ => ?_⟩
  have := (sr2lnkrtTuAsTP5_logY hN).2
  unfold sr2lnkrtTuAsTP5Y at this
  push_cast at this ⊢
  linarith

theorem sr2lnkrtTuAsASMZ_log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [Nat.log2_zero]
  · exact (Nat.le_log2 (by omega)).2 (le_trans (Nat.log2_self_le (by omega)) h)

theorem sr2lnkrtTuAsASMZ_PL_log2_of_pow {q : ℕ → List ℕ → ℕ} (e N0 : ℕ)
    (h : ∀ N es, N0 ≤ N → S.dom (es.map (srExchRate N)) → q N es ≤ N ^ e) :
    sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (q N es)) := by
  refine sr2lnkrtTuAsASMZ_PL_of_le_cond (g := fun N es => e * (Nat.log2 N + 1))
    (sr2lnkrtTuAsASMZ_PL_mulc e sr2lnkrtTuAsASMZ_PL_log2N) N0 (fun N es hN hd => ?_)
  exact le_trans (sr2lnkrtTuAsASMZ_log2_mono (h N es hN hd)) (sr2lnkrtTuAsASMZ_log2_pow N e)

theorem sr2lnkrtTuAsASMZ_PL_ldT' {x y : ℕ → List ℕ → ℕ} (hx : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (x N es)))
    (hy : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (y N es))) :
    sr2lnkrtTuAsASMZPL S (fun N es => sr2lnkrexmLdT (x N es) (y N es)) :=
  sr2lnkrtTuAsASMZ_PL_of_le (sr2lnkrtTuAsASMZ_PL_mulc 3000
    (sr2lnkrtTuAsASMZ_PL_poly 2 (sr2lnkrtTuAsASMZ_PL_add' hx hy)))
    (fun N es => sr2lnkrtTuAsTT_ldT_le (x := x N es) (y := y N es) (Y := Nat.log2 (x N es) + Nat.log2 (y N es))
      (by omega) (by omega))

macro "plsolve" : tactic => `(tactic| repeat (first
  | with_reducible assumption
  | with_reducible exact sr2lnkrtTuAsASMZ_PL_const' _
  | with_reducible apply sr2lnkrtTuAsASMZ_PL_add'
  | with_reducible apply sr2lnkrtTuAsASMZ_PL_mul'
  | with_reducible apply sr2lnkrtTuAsASMZ_PL_ldT'))

/-! ### Time forms -/

section Times

variable {X PA n tv : ℕ → List ℕ → ℕ} (len wm : ℕ)

theorem sr2lnkrtTuAsASMZ_PL_TE (hn : sr2lnkrtTuAsASMZPL S n) (hv : sr2lnkrtTuAsASMZPL S tv) :
    sr2lnkrtTuAsASMZPL S (fun N es => sr2lnkrexeTE (n N es) len wm (2 ^ wm) (tv N es)) := by
  unfold sr2lnkrexeTE sr2lnkrexrTR Sr2lnkrexG.sr2lnkrexrTS sr2lnkrexrTR
  plsolve

theorem sr2lnkrtTuAsASMZ_PL_TDL (hX : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (X N es)))
    (hP : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (PA N es))) (hn : sr2lnkrtTuAsASMZPL S n) :
    sr2lnkrtTuAsASMZPL S (fun N es => sr2lnkrexeTDL (X N es) (PA N es) (n N es) len wm) := by
  unfold sr2lnkrexeTDL Sr2lnkrexG.sr2lnkrexrTS sr2lnkrexrTR
  plsolve

end Times


section Times2

variable {X PA nT nA : ℕ → List ℕ → ℕ} (lA lT wm lH : ℕ)

theorem sr2lnkrtTuAsASMZ_PL_TxT (hX : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (X N es)))
    (hP : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (PA N es))) (hT : sr2lnkrtTuAsASMZPL S nT)
    (hA : sr2lnkrtTuAsASMZPL S nA) :
    sr2lnkrtTuAsASMZPL S (fun N es => sr2lnkrtEdStTxT (nT N es) (nA N es) lA lT wm (X N es) (PA N es)) := by
  unfold sr2lnkrtEdStTxT
  refine sr2lnkrtTuAsASMZ_PL_TE lT wm hT ?_
  have := sr2lnkrtTuAsASMZ_PL_TDL (len := lA) (wm := wm) hX hP hA
  plsolve

theorem sr2lnkrtTuAsASMZ_PL_FxT (hX : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (X N es)))
    (hP : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (PA N es))) (hT : sr2lnkrtTuAsASMZPL S nT)
    (hA : sr2lnkrtTuAsASMZPL S nA) :
    sr2lnkrtTuAsASMZPL S (fun N es => sr2lnkrtEdStFxT (nT N es) (nA N es) lA lT wm (X N es) (PA N es) lH) := by
  unfold sr2lnkrtEdStFxT sr2lnkrtEdStFvT
  refine sr2lnkrtTuAsASMZ_PL_TE lT wm hT ?_
  have := sr2lnkrtTuAsASMZ_PL_TDL (len := lA) (wm := wm) hX hP hA
  plsolve

theorem sr2lnkrtTuAsASMZ_PL_TgT (hX : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (X N es)))
    (hP : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (PA N es)))
    (hA : sr2lnkrtTuAsASMZPL S nA) :
    sr2lnkrtTuAsASMZPL S (fun N es => sr2lnkrtEdStTgT (nA N es) lA wm (X N es) (PA N es)) := by
  unfold sr2lnkrtEdStTgT
  refine sr2lnkrtTuAsASMZ_PL_TE lA wm hA ?_
  have := sr2lnkrtTuAsASMZ_PL_TDL (len := lA) (wm := wm) hX hP hA
  plsolve

theorem sr2lnkrtTuAsASMZ_PL_TtLT (hX : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (X N es)))
    (hP : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (PA N es))) (hT : sr2lnkrtTuAsASMZPL S nT)
    (hA : sr2lnkrtTuAsASMZPL S nA) :
    sr2lnkrtTuAsASMZPL S (fun N es => sr2lnkrtEdTtLT (nA N es) (nT N es) lA lT wm (X N es) 0 (PA N es)) := by
  unfold sr2lnkrtEdTtLT
  refine sr2lnkrtTuAsASMZ_PL_TE lA wm hA ?_
  have := sr2lnkrtTuAsASMZ_PL_TDL (len := lT) (wm := wm) hX hP hT
  plsolve

theorem sr2lnkrtTuAsASMZ_PL_SgMT2 {Q tT tE tP : ℕ → List ℕ → ℕ} (hQ : sr2lnkrtTuAsASMZPL S Q)
    (h1 : sr2lnkrtTuAsASMZPL S tT) (h2 : sr2lnkrtTuAsASMZPL S tE) (h3 : sr2lnkrtTuAsASMZPL S tP) :
    sr2lnkrtTuAsASMZPL S (fun N es => sr2lnkrtTuTlSgMT2 (Q N es) (tT N es) (tE N es) (tP N es)) := by
  unfold sr2lnkrtTuTlSgMT2
  plsolve

end Times2


section Times3

variable {Wn Nn Wm Cb R tR tZ tD tT tE tP X PA nT nA : ℕ → List ℕ → ℕ}

theorem sr2lnkrtTuAsASMZ_PL_log2_pow2 (h : sr2lnkrtTuAsASMZPL S Cb) :
    sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (2 ^ Cb N es)) := by
  simpa [Nat.log2_two_pow] using h

theorem sr2lnkrtTuAsASMZ_PL_log2_self (h : sr2lnkrtTuAsASMZPL S Cb) :
    sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (Cb N es)) :=
  sr2lnkrtTuAsASMZ_PL_of_le h (fun N es => Nat.log2_le_self _)

theorem sr2lnkrtTuAsASMZ_PL_QTDbT (hW : sr2lnkrtTuAsASMZPL S Wn) (hN : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (Nn N es + 1)))
    (hM : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (Wm N es))) :
    sr2lnkrtTuAsASMZPL S (fun N es => sr2lnkrtTuAsQTDbT (Wn N es) (Nn N es) (Wm N es)) := by
  unfold sr2lnkrtTuAsQTDbT
  have h1 := sr2lnkrtTuAsASMZ_PL_log2_self hW
  have h2 := sr2lnkrtTuAsASMZ_PL_log2_pow2 hW
  have h3 : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 2) := sr2lnkrtTuAsASMZ_PL_const' _
  plsolve

theorem sr2lnkrtTuAsASMZ_PL_NxWbT (hW : sr2lnkrtTuAsASMZPL S Wn) (hN : sr2lnkrtTuAsASMZPL S Nn)
    (h1 : sr2lnkrtTuAsASMZPL S tR) (h2 : sr2lnkrtTuAsASMZPL S tZ) (h3 : sr2lnkrtTuAsASMZPL S tD)
    (hC : sr2lnkrtTuAsASMZPL S Cb) (hR : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (R N es))) :
    sr2lnkrtTuAsASMZPL S (fun N es => sr2lnkrtTuNxWbT (Wn N es) (Nn N es) (tR N es) (tZ N es) (tD N es) (Cb N es) (R N es)) := by
  unfold sr2lnkrtTuNxWbT sr2lnkrtTuNxWbFT sr2lnkrtTuNxCtT
  have h4 := sr2lnkrtTuAsASMZ_PL_log2_pow2 hC
  have h5 : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 2) := sr2lnkrtTuAsASMZ_PL_const' _
  plsolve


end Times3


section Times4

variable {X pV pA nV n5 n2 nB Dm Rm NE NW : ℕ → List ℕ → ℕ}

/-- `ChADwTD` plus the `LdT` and 2000 of the DWE stage record (`tDw`). -/
theorem sr2lnkrtTuAsASMZ_PL_tDw (lV lA lT lF lWF lWO lTab lMeta wm : ℕ)
    (hX : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (X N es)))
    (hpV : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (pV N es)))
    (hpA : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (pA N es)))
    (hnV : sr2lnkrtTuAsASMZPL S nV) (hn5 : sr2lnkrtTuAsASMZPL S n5) (hn2 : sr2lnkrtTuAsASMZPL S n2)
    (hnB : sr2lnkrtTuAsASMZPL S nB) (hDm : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (Dm N es)))
    (hRm : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (Rm N es)))
    (hNE : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (NE N es))) (hNW : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (NW N es))) :
    sr2lnkrtTuAsASMZPL S (fun N es =>
      sr2lnkrtTuNxDwT
        (sr2lnkrtEdW5T (sr2lnkrtEdDwFdT (X N es) (pV N es) (nV N es) lV wm) (sr2lnkrtEdDwFdT (X N es) (pA N es) (n5 N es) lA wm)
          lWF lWO wm (sr2lnkrtEdXTET lTab lMeta (Dm N es) (Rm N es)) (nB N es))
        (sr2lnkrtEdStTxT (n2 N es) (n5 N es) lA lT wm (X N es) (pA N es))
        (sr2lnkrtEdStFxT (n2 N es) (n5 N es) lA lF wm (X N es) (pA N es) lTab)
        (nB N es) + 2 * sr2lnkrexmLdT (NE N es) (NW N es) + 2000) := by
  have e1 := sr2lnkrtTuAsASMZ_PL_TxT (lA := lA) (lT := lT) (wm := wm) hX hpA hn2 hn5
  have e2 := sr2lnkrtTuAsASMZ_PL_FxT (lA := lA) (lT := lF) (wm := wm) (lH := lTab) hX hpA hn2 hn5
  have e3 := sr2lnkrtTuAsASMZ_PL_TDL (len := lV) (wm := wm) hX hpV hnV
  have e4 := sr2lnkrtTuAsASMZ_PL_TDL (len := lA) (wm := wm) hX hpA hn5
  unfold sr2lnkrtTuNxDwT sr2lnkrtEdW5T sr2lnkrtEdDwFdT sr2lnkrtEdXTET
  plsolve

end Times4


/-! ### The assembled family -/

def sr2lnkrtTuAsASMZs7Sum (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : ℕ) : ℕ :=
  a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15

def sr2lnkrtTuAsASMZs12Sum (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 : ℕ) : ℕ :=
  a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16 + a17 + a18

/-- The size contract at the instance: PL facts for the atoms. Instance values: `n2 = t*G*Kc*2`, `n5 = t*G*Kc*5`, `nV = t*G*Kc*FV.nk` (ASMZb `geo_t/_Kc`),
`nB` (SZ1h `nBlk <= Kt (log2 N+1) (nb (nb B))`), `X <= N^c` (Dn20d: `PkX * N^K0`), `pA = (FA.bs..).prod = Gamma.PA`, `pV`, `pT = (FT.bs..).prod` (<= `sr2lnkrpd2X`, ASMZb), `Dm = X*2^wm`,
`Wm = TbW + 2 PkX`, `Rm = TbR` (constant), `lenTab lenMeta` constants (`sr2lnkrfTab/Meta L nc om`), `wm = wmV = wf = sr2lnkreWm L nc` (constant). -/
structure Sr2lnkrtTuAsASMZAt (S : Sr2NodeSpec) where
  lV : ℕ
  lA : ℕ
  lT : ℕ
  lF : ℕ
  lWF : ℕ
  lWO : ℕ
  lTab : ℕ
  lMeta : ℕ
  wm : ℕ
  wf : ℕ
  lFO : ℕ
  X : ℕ → List ℕ → ℕ
  pV : ℕ → List ℕ → ℕ
  pA : ℕ → List ℕ → ℕ
  pT : ℕ → List ℕ → ℕ
  nV : ℕ → List ℕ → ℕ
  n5 : ℕ → List ℕ → ℕ
  n2 : ℕ → List ℕ → ℕ
  nB : ℕ → List ℕ → ℕ
  Dm : ℕ → List ℕ → ℕ
  Rm : ℕ → List ℕ → ℕ
  Wm : ℕ → List ℕ → ℕ
  BB : ℕ → List ℕ → ℕ
  nTg : ℕ → List ℕ → ℕ
  NE : ℕ → List ℕ → ℕ
  NW : ℕ → List ℕ → ℕ
  Qs : ℕ → List ℕ → ℕ
  tTs : ℕ → List ℕ → ℕ
  tEs : ℕ → List ℕ → ℕ
  tPs : ℕ → List ℕ → ℕ
  hX : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (X N es))
  hpV : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (pV N es))
  hpA : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (pA N es))
  hpT : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (pT N es))
  hnV : sr2lnkrtTuAsASMZPL S nV
  hn5 : sr2lnkrtTuAsASMZPL S n5
  hn2 : sr2lnkrtTuAsASMZPL S n2
  hnB : sr2lnkrtTuAsASMZPL S nB
  hDm : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (Dm N es))
  hRm : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (Rm N es))
  hWm : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (Wm N es))
  hWD : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (Wm N es + Dm N es))
  hBB : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (BB N es))
  hnTg : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (nTg N es))
  hNE : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (NE N es))
  hNW : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (NW N es))
  hQs : sr2lnkrtTuAsASMZPL S Qs
  htTs : sr2lnkrtTuAsASMZPL S tTs
  htEs : sr2lnkrtTuAsASMZPL S tEs
  htPs : sr2lnkrtTuAsASMZPL S tPs

/-- The chosen `szf` fields (explicit expressions), residual-time fields as parameters. -/
def Sr2lnkrtTuAsASMZAt.fns (A : Sr2lnkrtTuAsASMZAt S) (tR tN tJ tWb tNb tMkx Tpv qe : ℕ → List ℕ → ℕ) (m np pe Kk Lfr Lb Lib : ℕ) :
    Sr2lnkrtTuAsASMZFns where
  tX := fun N es => 2 * sr2lnkrtEdStTxT (A.n2 N es) (A.n5 N es) A.lA A.lT A.wm (A.X N es) (A.pA N es) +
    2 * sr2lnkrtEdStFxT (A.n2 N es) (A.n5 N es) A.lA A.lF A.wm (A.X N es) (A.pA N es) A.lTab +
    2 * sr2lnkrtEdStTgT (A.n5 N es) A.lA A.wm (A.X N es) (A.pA N es) + 1000
  tK := fun N es => 2 * sr2lnkrtEdStTxT (A.n2 N es) (A.n5 N es) A.lA A.lT A.wm (A.X N es) (A.pA N es) +
    2 * sr2lnkrtEdStFxT (A.n2 N es) (A.n5 N es) A.lA A.lF A.wm (A.X N es) (A.pA N es) A.lTab +
    2 * sr2lnkrtEdStTgT (A.n5 N es) A.lA A.wm (A.X N es) (A.pA N es) + 1000
  tB := fun N es => 2 * sr2lnkrtEdStTxT (A.n2 N es) (A.n5 N es) A.lA A.lT A.wm (A.X N es) (A.pA N es) +
    2 * sr2lnkrtEdStFxT (A.n2 N es) (A.n5 N es) A.lA A.lF A.wm (A.X N es) (A.pA N es) A.lTab +
    2 * sr2lnkrtEdStTgT (A.n5 N es) A.lA A.wm (A.X N es) (A.pA N es) + 1000
  tL := fun N es => 2 * sr2lnkrtEdStTxT (A.n2 N es) (A.n5 N es) A.lA A.lT A.wm (A.X N es) (A.pA N es) +
    2 * sr2lnkrtEdStFxT (A.n2 N es) (A.n5 N es) A.lA A.lF A.wm (A.X N es) (A.pA N es) A.lTab +
    2 * sr2lnkrtEdStTgT (A.n5 N es) A.lA A.wm (A.X N es) (A.pA N es) + 1000
  tK1 := fun N es => 2 * sr2lnkrtEdStTxT (A.n2 N es) (A.n5 N es) A.lA A.lT A.wm (A.X N es) (A.pA N es) +
    2 * sr2lnkrtEdStFxT (A.n2 N es) (A.n5 N es) A.lA A.lF A.wm (A.X N es) (A.pA N es) A.lTab +
    2 * sr2lnkrtEdStTgT (A.n5 N es) A.lA A.wm (A.X N es) (A.pA N es) + 1000
  tR := tR
  tN := tN
  tJ := tJ
  tDw := fun N es =>
      sr2lnkrtTuNxDwT
        (sr2lnkrtEdW5T (sr2lnkrtEdDwFdT (A.X N es) (A.pV N es) (A.nV N es) A.lV A.wm) (sr2lnkrtEdDwFdT (A.X N es) (A.pA N es) (A.n5 N es) A.lA A.wm)
          A.lWF A.lWO A.wm (sr2lnkrtEdXTET A.lTab A.lMeta (A.Dm N es) (A.Rm N es)) (A.nB N es))
        (sr2lnkrtEdStTxT (A.n2 N es) (A.n5 N es) A.lA A.lT A.wm (A.X N es) (A.pA N es))
        (sr2lnkrtEdStFxT (A.n2 N es) (A.n5 N es) A.lA A.lF A.wm (A.X N es) (A.pA N es) A.lTab)
        (A.nB N es) + 2 * sr2lnkrexmLdT (A.NE N es) (A.NW N es) + 2000
  tWb := tWb
  tNb := tNb
  tMkx := tMkx
  tMkt := fun N es => 200 + sr2lnkrtEdTtLT (A.n5 N es) (A.n2 N es) A.lA A.lT A.wm (A.X N es) 0 (A.pT N es)
  sg := fun N es => sr2lnkrtTuTlSgMT2 (A.Qs N es) (A.tTs N es) (A.tEs N es) (A.tPs N es)
  qe := qe
  Kk := fun _ _ => Kk
  Lfr := fun _ _ => Lfr
  Lb := fun _ _ => Lb
  Lib := fun _ _ => Lib
  Tpv := Tpv
  ne := fun _ _ => m
  np := fun _ _ => np
  pe := fun _ _ => pe
  s7 := fun N es => sr2lnkrtTuAsASMZs7Sum (A.nV N es) A.lV A.wm (Nat.log2 (A.Wm N es)) (Nat.log2 (A.BB N es)) (A.nB N es * 2)
    A.lTab A.lMeta (Nat.log2 (A.Dm N es)) (Nat.log2 (A.Rm N es)) (Nat.log2 (A.nTg N es)) (Nat.log2 (A.pT N es)) (A.n2 N es) A.lT A.wm
  s12 := fun N es => sr2lnkrtTuAsASMZs12Sum (A.n5 N es) A.lA A.wm (Nat.log2 (A.Wm N es + A.Dm N es)) (Nat.log2 (A.Wm N es)) A.wf
    (Nat.log2 (A.BB N es)) (A.nB N es * 5) A.lTab A.lMeta (Nat.log2 (A.Dm N es)) (Nat.log2 (A.Rm N es)) (Nat.log2 (A.nTg N es))
    (Nat.log2 (A.pT N es)) (A.n2 N es) A.lT A.wm A.lFO

theorem sr2lnkrtTuAsASMZ_all (A : Sr2lnkrtTuAsASMZAt S) {tR tN tJ tWb tNb tMkx Tpv qe : ℕ → List ℕ → ℕ} {m np pe Kk Lfr Lb Lib : ℕ}
    (h1 : sr2lnkrtTuAsASMZPL S tR) (h2 : sr2lnkrtTuAsASMZPL S tN) (h3 : sr2lnkrtTuAsASMZPL S tJ)
    (h4 : sr2lnkrtTuAsASMZPL S tWb) (h5 : sr2lnkrtTuAsASMZPL S tNb) (h6 : sr2lnkrtTuAsASMZPL S tMkx)
    (h7 : sr2lnkrtTuAsASMZPL S Tpv) (h8 : sr2lnkrtTuAsASMZPL S qe) :
    Sr2lnkrtTuAsASMZAll S (A.fns tR tN tJ tWb tNb tMkx Tpv qe m np pe Kk Lfr Lb Lib) := by
  have hX := A.hX
  have hpA := A.hpA
  have hpT := A.hpT
  have hn2 := A.hn2
  have hn5 := A.hn5
  have col : sr2lnkrtTuAsASMZPL S (fun N es =>
      2 * sr2lnkrtEdStTxT (A.n2 N es) (A.n5 N es) A.lA A.lT A.wm (A.X N es) (A.pA N es) +
      2 * sr2lnkrtEdStFxT (A.n2 N es) (A.n5 N es) A.lA A.lF A.wm (A.X N es) (A.pA N es) A.lTab +
      2 * sr2lnkrtEdStTgT (A.n5 N es) A.lA A.wm (A.X N es) (A.pA N es) + 1000) := by
    have e1 := sr2lnkrtTuAsASMZ_PL_TxT (lA := A.lA) (lT := A.lT) (wm := A.wm) hX hpA hn2 hn5
    have e2 := sr2lnkrtTuAsASMZ_PL_FxT (lA := A.lA) (lT := A.lF) (wm := A.wm) (lH := A.lTab) hX hpA hn2 hn5
    have e3 := sr2lnkrtTuAsASMZ_PL_TgT (lA := A.lA) (wm := A.wm) hX hpA hn5
    plsolve
  have tt : sr2lnkrtTuAsASMZPL S (fun N es =>
      sr2lnkrtEdTtLT (A.n5 N es) (A.n2 N es) A.lA A.lT A.wm (A.X N es) 0 (A.pT N es)) :=
    sr2lnkrtTuAsASMZ_PL_TtLT (lA := A.lA) (lT := A.lT) (wm := A.wm) A.hX A.hpT A.hn2 A.hn5
  have hw := A.hWm
  refine ⟨col, col, col, col, col, h1, h2, h3, ?_, h4, h5, h6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h7, ?_, ?_, ?_, ?_, ?_⟩
  · exact sr2lnkrtTuAsASMZ_PL_tDw A.lV A.lA A.lT A.lF A.lWF A.lWO A.lTab A.lMeta A.wm A.hX A.hpV A.hpA A.hnV A.hn5 A.hn2 A.hnB
      A.hDm A.hRm A.hNE A.hNW
  · show sr2lnkrtTuAsASMZPL S (fun N es => 200 + _)
    plsolve
  · exact sr2lnkrtTuAsASMZ_PL_SgMT2 A.hQs A.htTs A.htEs A.htPs
  · exact h8
  · exact sr2lnkrtTuAsASMZ_PL_const' _
  · exact sr2lnkrtTuAsASMZ_PL_const' _
  · exact sr2lnkrtTuAsASMZ_PL_const' _
  · exact sr2lnkrtTuAsASMZ_PL_const' _
  · exact sr2lnkrtTuAsASMZ_PL_const' _
  · exact sr2lnkrtTuAsASMZ_PL_const' _
  · exact sr2lnkrtTuAsASMZ_PL_const' _
  · show sr2lnkrtTuAsASMZPL S (fun N es => sr2lnkrtTuAsASMZs7Sum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    unfold sr2lnkrtTuAsASMZs7Sum
    have := A.hDm; have := A.hRm; have := A.hBB; have := A.hnTg; have := A.hnV; have := A.hnB; have := A.hpT
    plsolve
  · show sr2lnkrtTuAsASMZPL S (fun N es => sr2lnkrtTuAsASMZs12Sum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    unfold sr2lnkrtTuAsASMZs12Sum
    have := A.hDm; have := A.hRm; have := A.hBB; have := A.hnTg; have := A.hWD; have := A.hnB; have := A.hpT
    plsolve


/-! ### Instance atoms (from ASMZb) -/

section Inst

variable {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L) (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ}
  (hnc : 0 < nc) (hη : 0 ≤ η)

include hk hL hnc hη

theorem sr2lnkrtTuAsASMZ_PL_t :
    sr2lnkrtTuAsASMZPL S (fun N es => sr2lnksT L nc η N es) := by
  refine sr2lnkrtTuAsASMZ_PL_of_le_cond (g := fun N es => sr2lnkvKt L η * (Nat.log2 N + 1))
    (sr2lnkrtTuAsASMZ_PL_mulc _ sr2lnkrtTuAsASMZ_PL_log2N) (2 ^ (sr2lnkK L * sr2lnkBp L nc)) (fun N es hN hd => ?_)
  exact sr2lnkrtTuAsASMZ_geo_t hk hL nc hnc hη hN hd

theorem sr2lnkrtTuAsASMZ_PL_nblk (k : ℕ) (om : Sr2lnkxOm L nc) :
    sr2lnkrtTuAsASMZPL S (fun N es => sr2lnksT L nc η N es * (sr2lnkreΛ L).G *
      (sr2lnkreΓ hk hL nc om η N es).Kc * k) := by
  have h := sr2lnkrtTuAsASMZ_PL_mul' (sr2lnkrtTuAsASMZ_PL_t (S := S) hk hL nc hnc hη)
    (sr2lnkrtTuAsASMZ_PL_const' (S := S) ((sr2lnkreΛ L).G * (L.nb * sr2lnkB L) * k))
  refine sr2lnkrtTuAsASMZ_PL_of_le_cond h (2 ^ (sr2lnkK L * sr2lnkBp L nc)) (fun N es hN hd => ?_)
  have hKc := sr2lnkrtTuAsASMZ_geo_Kc hk hL nc hnc hη hN hd om
  calc sr2lnksT L nc η N es * (sr2lnkreΛ L).G * (sr2lnkreΓ hk hL nc om η N es).Kc * k
      ≤ sr2lnksT L nc η N es * (sr2lnkreΛ L).G * (L.nb * sr2lnkB L) * k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hKc)
    _ = _ := by ring

theorem sr2lnkrtTuAsASMZ_PL_logprods (om : Sr2lnkxOm L nc) :
    sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 ((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es))) ∧
    sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 ((sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es))) ∧
    sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (sr2lnktNI (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es))) ∧
    sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es))) := by
  have e := fun {q : ℕ → List ℕ → ℕ} (h : ∀ N es, 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N → S.dom (es.map (srExchRate N)) →
      q N es ≤ sr2lnkrpd2X L nc η N) => sr2lnkrtTuAsASMZ_PL_log2_of_pow (S := S) (q := q)
    (2 * sr2lnkvKt L η * sr2lnkwC L nc) (2 ^ (sr2lnkK L * sr2lnkBp L nc)) h
  exact ⟨e (fun N es hN hd => sr2lnkrtTuAsASMZ_geo_nTag hk hL nc hnc hη hN hd om),
    e (fun N es hN hd => sr2lnkrtTuAsASMZ_geo_nFam hk hL nc hnc hη hN hd om),
    e (fun N es hN hd => sr2lnkrtTuAsASMZ_geo_NI hk hL nc hnc hη hN hd om),
    e (fun N es hN hd => sr2lnkrtTuAsASMZ_geo_PA hk hL nc hnc hη hN hd om)⟩

end Inst

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# ASM bucket Z, part d: decoder-rule times `tR tN tJ tWb tNb` (`ModSr2LayNestedKindRamTuAsASMZd`)

Prefix `sr2lnkrtTuAsASMZ`. Agent Z. Traced from the bodies:
* `cr`  = `ChACrB`: time `15 + NxCT N t0 Cb X Y + 15`, `N = nktNPos t`, `t0 = er_tS8 = 40+tT+tE+tP+20`, `Cb` card bound, `X ≥ numR`, `Y ≥ PV`.
* `cn`/`cj` = `ChACnB/ChACjB`: `15 + (ChACnT N t0 Cb + 100) + 15`, `t0 = en_tS8 = tR+tP+(40+tT+tE)+120`.
* `wb`/`nb`: `sr2lnkrtTuWbTf Wn N Wm Cb R tT tE tP` / `NbTf .. tR` (= `NxWbT` at the above masks).
Each is `PL` from `PL` of its atoms (`N`, masks times, `Cb`, `log2 X`, `log2 Y`, `Wn`, `log2 Wm`, `log2 R`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch.Modular.SharedRows

open Light

variable {S : Sr2NodeSpec}

section Dd

variable {Nn tT tE tP tR Cb X Y Wn Wm R : ℕ → List ℕ → ℕ}

/-- The `er`/`Ter` mask-rule time. -/
def sr2lnkrtTuAsASMZ_erS (tT tE tP : ℕ) : ℕ := 40 + tT + tE + tP + 20
/-- The `en` mask-rule time. -/
def sr2lnkrtTuAsASMZ_enS (tT tE tP tR : ℕ) : ℕ := tR + tP + (40 + tT + tE) + 120

theorem sr2lnkrtTuAsASMZ_PL_erS (h1 : sr2lnkrtTuAsASMZPL S tT) (h2 : sr2lnkrtTuAsASMZPL S tE)
    (h3 : sr2lnkrtTuAsASMZPL S tP) :
    sr2lnkrtTuAsASMZPL S (fun N es => sr2lnkrtTuAsASMZ_erS (tT N es) (tE N es) (tP N es)) := by
  unfold sr2lnkrtTuAsASMZ_erS; plsolve

theorem sr2lnkrtTuAsASMZ_PL_enS (h1 : sr2lnkrtTuAsASMZPL S tT) (h2 : sr2lnkrtTuAsASMZPL S tE)
    (h3 : sr2lnkrtTuAsASMZPL S tP) (h4 : sr2lnkrtTuAsASMZPL S tR) :
    sr2lnkrtTuAsASMZPL S (fun N es => sr2lnkrtTuAsASMZ_enS (tT N es) (tE N es) (tP N es) (tR N es)) := by
  unfold sr2lnkrtTuAsASMZ_enS; plsolve

/-- `tR`: the `cr` column body (`15 + NxCT + 15`, plus slack 100 for the `lett`). -/
theorem sr2lnkrtTuAsASMZ_PL_tR (hN : sr2lnkrtTuAsASMZPL S Nn) (hS : sr2lnkrtTuAsASMZPL S tR)
    (hC : sr2lnkrtTuAsASMZPL S Cb)
    (hX : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (X N es)))
    (hY : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (Y N es))) :
    sr2lnkrtTuAsASMZPL S (fun N es => sr2lnkrtTuNxCT (Nn N es) (tR N es) (Cb N es) (X N es) (Y N es) + 130) := by
  unfold sr2lnkrtTuNxCT sr2lnkrtTuNxCtT
  plsolve

/-- `tN`, `tJ`: the `cn`/`cj` column bodies (`15 + (ChACnT + 100) + 15`). -/
theorem sr2lnkrtTuAsASMZ_PL_tN (hN : sr2lnkrtTuAsASMZPL S Nn) (hS : sr2lnkrtTuAsASMZPL S tR)
    (hC : sr2lnkrtTuAsASMZPL S Cb) :
    sr2lnkrtTuAsASMZPL S (fun N es => sr2lnkrtTuChACnT (Nn N es) (tR N es) (Cb N es) + 230) := by
  unfold sr2lnkrtTuChACnT sr2lnkrtTuNxCtT
  plsolve

/-- `tWb` (`WbTf`). -/
theorem sr2lnkrtTuAsASMZ_PL_tWb (hW : sr2lnkrtTuAsASMZPL S Wn) (hN : sr2lnkrtTuAsASMZPL S Nn)
    (hM : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (Wm N es)))
    (hNl : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (Nn N es + 1)))
    (hC : sr2lnkrtTuAsASMZPL S Cb) (hR : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (R N es)))
    (h1 : sr2lnkrtTuAsASMZPL S tT) (h2 : sr2lnkrtTuAsASMZPL S tE) (h3 : sr2lnkrtTuAsASMZPL S tP) :
    sr2lnkrtTuAsASMZPL S (fun N es => sr2lnkrtTuWbTf (Wn N es) (Nn N es) (Wm N es) (Cb N es) (R N es)
      (tT N es) (tE N es) (tP N es)) := by
  unfold sr2lnkrtTuWbTf
  refine sr2lnkrtTuAsASMZ_PL_NxWbT hW hN ?_ ?_ ?_ hC hR
  · plsolve
  · plsolve
  · exact sr2lnkrtTuAsASMZ_PL_QTDbT hW hNl hM

/-- `tNb` (`NbTf`). -/
theorem sr2lnkrtTuAsASMZ_PL_tNb (hW : sr2lnkrtTuAsASMZPL S Wn) (hN : sr2lnkrtTuAsASMZPL S Nn)
    (hM : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (Wm N es)))
    (hNl : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (Nn N es + 1)))
    (hC : sr2lnkrtTuAsASMZPL S Cb) (hR : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (R N es)))
    (h1 : sr2lnkrtTuAsASMZPL S tT) (h2 : sr2lnkrtTuAsASMZPL S tE) (h3 : sr2lnkrtTuAsASMZPL S tP)
    (h4 : sr2lnkrtTuAsASMZPL S tR) :
    sr2lnkrtTuAsASMZPL S (fun N es => sr2lnkrtTuNbTf (Wn N es) (Nn N es) (Wm N es) (Cb N es) (R N es)
      (tT N es) (tE N es) (tP N es) (tR N es)) := by
  unfold sr2lnkrtTuNbTf
  refine sr2lnkrtTuAsASMZ_PL_NxWbT hW hN ?_ ?_ ?_ hC hR
  · plsolve
  · plsolve
  · exact sr2lnkrtTuAsASMZ_PL_QTDbT hW hNl hM

end Dd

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
# ASM bucket Z, part e: the instance size contract (`ModSr2LayNestedKindRamTuAsASMZe`)

Prefix `sr2lnkrtTuAsASMZ`. Agent Z. Helper lemmas on `Nat.log2` of sums/products, and the `PL` facts of the instance atoms
(`X pV pA pT nB Dm Rm Wm BB Qs`) from `sr2lnkrfd_pk_at` (all `<= N^Ka`), `sr2lnkre_nBlk_le`, and the Dn20d values.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch.Modular.SharedRows

open Light

section Log

theorem sr2lnkrtTuAsASMZ_log2_le_of_lt {n k : ℕ} (h : n < 2 ^ (k + 1)) : Nat.log2 n ≤ k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := (Nat.log2_lt (by omega : n ≠ 0)).2 h
    omega

theorem sr2lnkrtTuAsASMZ_log2_mul_le (a b : ℕ) : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  apply sr2lnkrtTuAsASMZ_log2_le_of_lt
  have h1 := Nat.lt_log2_self (n := a)
  have h2 := Nat.lt_log2_self (n := b)
  calc a * b < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) := Nat.mul_lt_mul'' h1 h2
    _ = 2 ^ (Nat.log2 a + Nat.log2 b + 1 + 1) := by rw [← pow_add]; congr 1; omega

theorem sr2lnkrtTuAsASMZ_log2_add_le (a b : ℕ) : Nat.log2 (a + b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  apply sr2lnkrtTuAsASMZ_log2_le_of_lt
  have h1 := Nat.lt_log2_self (n := a)
  have h2 := Nat.lt_log2_self (n := b)
  have p1 : 2 ^ (Nat.log2 a + 1) ≤ 2 ^ (Nat.log2 a + Nat.log2 b + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have p2 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ (Nat.log2 a + Nat.log2 b + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  calc a + b < 2 ^ (Nat.log2 a + Nat.log2 b + 1) + 2 ^ (Nat.log2 a + Nat.log2 b + 1) := by omega
    _ = 2 ^ (Nat.log2 a + Nat.log2 b + 1 + 1) := by rw [pow_succ]; ring

variable {S : Sr2NodeSpec} {f g : ℕ → List ℕ → ℕ}

theorem sr2lnkrtTuAsASMZ_PL_log2_mul (hf : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (f N es)))
    (hg : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (g N es))) :
    sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (f N es * g N es)) :=
  sr2lnkrtTuAsASMZ_PL_of_le (sr2lnkrtTuAsASMZ_PL_add' (sr2lnkrtTuAsASMZ_PL_add' hf hg)
    (sr2lnkrtTuAsASMZ_PL_const' 1)) (fun N es => sr2lnkrtTuAsASMZ_log2_mul_le _ _)

theorem sr2lnkrtTuAsASMZ_PL_log2_add (hf : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (f N es)))
    (hg : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (g N es))) :
    sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (f N es + g N es)) :=
  sr2lnkrtTuAsASMZ_PL_of_le (sr2lnkrtTuAsASMZ_PL_add' (sr2lnkrtTuAsASMZ_PL_add' hf hg)
    (sr2lnkrtTuAsASMZ_PL_const' 1)) (fun N es => sr2lnkrtTuAsASMZ_log2_add_le _ _)

end Log


section Msk

variable {S : Sr2NodeSpec} {X pF n Dm Rm Wm m : ℕ → List ℕ → ℕ}

/-- The (dominating) time form of the sig mask builders `NxTB/NxEB/NxTB` (`tT`,`tE`,`tP`): `NxMkT (T0T ..) (T1T ..) Wm Wn m` at the
sig-table constants (`E0T <= T0T`, so the `T`-form dominates the `E`-form after the `+15 lHY + 30 wy + 600`). -/
def sr2lnkrtTuAsASMZ_msk (lW0 wm0 lW1 wm1 lTab lMeta lFS wms lHY wy Wn : ℕ) (X pF n Dm Rm Wm m : ℕ) : ℕ :=
  sr2lnkrtTuNxMkT (Sr2lnkrexG.sr2lnkrtTuNxT0T lW0 wm0 (sr2lnkrtEdXTET lTab lMeta Dm Rm))
    (Sr2lnkrexG.sr2lnkrtTuNxT1T lW1 wm1 (sr2lnkrtEdXTET lTab lMeta Dm Rm)
      (95 + sr2lnkrexeTDL X pF n lFS wms + 15 * lHY + 30 * wy + 600)) Wm Wn m

theorem sr2lnkrtTuAsASMZ_PL_msk (lW0 wm0 lW1 wm1 lTab lMeta lFS wms lHY wy Wn : ℕ)
    (hX : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (X N es)))
    (hF : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (pF N es)))
    (hn : sr2lnkrtTuAsASMZPL S n)
    (hDm : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (Dm N es)))
    (hRm : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (Rm N es)))
    (hWm : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (Wm N es)))
    (hm : sr2lnkrtTuAsASMZPL S m) :
    sr2lnkrtTuAsASMZPL S (fun N es => sr2lnkrtTuAsASMZ_msk lW0 wm0 lW1 wm1 lTab lMeta lFS wms lHY wy Wn
      (X N es) (pF N es) (n N es) (Dm N es) (Rm N es) (Wm N es) (m N es)) := by
  have e1 := sr2lnkrtTuAsASMZ_PL_TDL (len := lFS) (wm := wms) hX hF hn
  have h5 : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (2 ^ Wn)) := sr2lnkrtTuAsASMZ_PL_const' _
  have h6 : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 2) := sr2lnkrtTuAsASMZ_PL_const' _
  unfold sr2lnkrtTuAsASMZ_msk sr2lnkrtTuNxMkT Sr2lnkrexG.sr2lnkrtTuNxT0T Sr2lnkrexG.sr2lnkrtTuNxT1T sr2lnkrtEdXTET sr2lnkrtEdXPDT
  plsolve

end Msk


section Inst

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L) (nc : ℕ)
  (om : Sr2lnkxOm L nc) {η : ℚ} (hnc : 0 < nc) (hη : 0 ≤ η)

include hk hL hnc hη

theorem sr2lnkrtTuAsASMZ_PL_PkX :
    sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (sr2lnkrfdPkX L nc η N)) :=
  sr2lnkrtTuAsASMZ_PL_log2_of_pow (sr2lnkrfdPkKa L nc η * 8) 0 (fun N es _ _ => by
    unfold sr2lnkrfdPkX; rw [pow_mul])

theorem sr2lnkrtTuAsASMZ_PL_X :
    sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (sr2lnkrfdPkX L nc η N * N ^ sr2lnkreK0 L nc η)) :=
  sr2lnkrtTuAsASMZ_PL_log2_of_pow (sr2lnkrfdPkKa L nc η * 8 + sr2lnkreK0 L nc η) 0 (fun N es _ _ => by
    unfold sr2lnkrfdPkX; rw [pow_add, pow_mul])

theorem sr2lnkrtTuAsASMZ_PL_pV :
    sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (((sr2lnkreFV L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod)) :=
  sr2lnkrtTuAsASMZ_PL_log2_of_pow (sr2lnkrfdPkKa L nc η) (2 ^ (sr2lnkK L * sr2lnkBp L nc))
    (fun N es hN hd => (sr2lnkrfd_pk_at hk hL nc om hnc hη hN hd).fV)

theorem sr2lnkrtTuAsASMZ_PL_pA :
    sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod)) :=
  sr2lnkrtTuAsASMZ_PL_log2_of_pow (sr2lnkrfdPkKa L nc η) (2 ^ (sr2lnkK L * sr2lnkBp L nc))
    (fun N es hN hd => (sr2lnkrfd_pk_at hk hL nc om hnc hη hN hd).fA)

theorem sr2lnkrtTuAsASMZ_PL_pT :
    sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (((sr2lnkreFT L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod)) :=
  sr2lnkrtTuAsASMZ_PL_log2_of_pow (sr2lnkrfdPkKa L nc η) (2 ^ (sr2lnkK L * sr2lnkBp L nc))
    (fun N es hN hd => (sr2lnkrfd_pk_at hk hL nc om hnc hη hN hd).fT)

theorem sr2lnkrtTuAsASMZ_PL_nB :
    sr2lnkrtTuAsASMZPL S (fun N es => (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) := by
  have h := sr2lnkrtTuAsASMZ_PL_mul' (sr2lnkrtTuAsASMZ_PL_t (S := S) hk hL nc hnc hη)
    (sr2lnkrtTuAsASMZ_PL_const' (S := S) (L.nb * (L.nb * sr2lnkB L)))
  refine sr2lnkrtTuAsASMZ_PL_of_le_cond h (2 ^ (sr2lnkK L * sr2lnkBp L nc)) (fun N es hN hd => ?_)
  exact sr2lnkre_nBlk_le hk hL nc om η N es (sr2lnkrtTuAsASMZ_geo_Kc hk hL nc hnc hη hN hd om)

theorem sr2lnkrtTuAsASMZ_PL_Dm :
    sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (sr2lnkrfdPkX L nc η N * N ^ sr2lnkreK0 L nc η * 2 ^ sr2lnkreWm L nc)) :=
  sr2lnkrtTuAsASMZ_PL_log2_mul (sr2lnkrtTuAsASMZ_PL_X (S := S) hk hL nc hnc hη)
    (sr2lnkrtTuAsASMZ_PL_log2_pow2 (Cb := fun _ _ => sr2lnkreWm L nc) (sr2lnkrtTuAsASMZ_PL_const' _))

theorem sr2lnkrtTuAsASMZ_PL_Wm :
    sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η N)) :=
  sr2lnkrtTuAsASMZ_PL_log2_add (sr2lnkrtTuAsASMZ_PL_const' _)
    (sr2lnkrtTuAsASMZ_PL_log2_mul (sr2lnkrtTuAsASMZ_PL_const' _) (sr2lnkrtTuAsASMZ_PL_PkX (S := S) hk hL nc hnc hη))

theorem sr2lnkrtTuAsASMZ_PL_WD :
    sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η N +
      sr2lnkrfdPkX L nc η N * N ^ sr2lnkreK0 L nc η * 2 ^ sr2lnkreWm L nc)) :=
  sr2lnkrtTuAsASMZ_PL_log2_add (sr2lnkrtTuAsASMZ_PL_Wm (S := S) hk hL nc om hnc hη)
    (sr2lnkrtTuAsASMZ_PL_Dm (S := S) hk hL nc hnc hη)

theorem sr2lnkrtTuAsASMZ_PL_BB :
    sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (sr2lnkreEAB ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es))
      ((sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es)) (sr2lnkreWn3 L nc)
      ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)))) := by
  obtain ⟨-, hF, -, hP⟩ := sr2lnkrtTuAsASMZ_PL_logprods (S := S) hk hL nc hnc hη om
  unfold sr2lnkreEAB
  exact sr2lnkrtTuAsASMZ_PL_log2_mul (sr2lnkrtTuAsASMZ_PL_log2_mul hP hF)
    (sr2lnkrtTuAsASMZ_PL_log2_pow2 (Cb := fun N es => sr2lnkreWn3 L nc *
      (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es))
      (sr2lnkrtTuAsASMZ_PL_mul' (sr2lnkrtTuAsASMZ_PL_const' _) (sr2lnkrtTuAsASMZ_PL_nB (S := S) hk hL nc om hnc hη)))

theorem sr2lnkrtTuAsASMZ_PL_Qs :
    sr2lnkrtTuAsASMZPL S (fun N es => (sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es)) := by
  have h := sr2lnkrtTuAsASMZ_PL_mul' (sr2lnkrtTuAsASMZ_PL_const' (S := S) (sr2lnkreWn3 L nc))
    (sr2lnkrtTuAsASMZ_PL_nB (S := S) hk hL nc om hnc hη)
  exact sr2lnkrtTuAsASMZ_PL_of_le h (fun N es => sr2lnkre_npos_le hk hL nc om η N es)


/-- **The instance size contract.** Concrete geometry atoms (`Γ`, `Z`, Dn20d values); the residual inputs are the edge/target counts
`nE nTg` (`<= N^e`, from `Sr2lnkrtTuSzTightAll`) and the sig-table constants of the `tTs/tEs/tPs` mask builders (T2's tables). -/
noncomputable def sr2lnkrtTuAsASMZ_inst (nE nTg pFs : ℕ → List ℕ → ℕ) (en eg : ℕ)
    (hnE : ∀ N es, 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N → S.dom (es.map (srExchRate N)) → nE N es ≤ N ^ en)
    (hnTg : ∀ N es, 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N → S.dom (es.map (srExchRate N)) → nTg N es ≤ N ^ eg)
    (hpFs : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (pFs N es)))
    (Xm : ℕ → List ℕ → ℕ) (hXm : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (Xm N es)))
    (lW0 wm0 lW1 wm1 lTabS lMetaS lFS wms lHY wy Wn : ℕ) : Sr2lnkrtTuAsASMZAt S where
  lV := (sr2lnkreFV L nc).wl.length
  lA := (sr2lnkreFA L nc).wl.length
  lT := (sr2lnkreFT L nc).wl.length
  lF := (sr2lnkreFF L nc).wl.length
  lWF := (sr2lnkreWF L nc).length
  lWO := (sr2lnkreWO L nc).length
  lTab := (sr2lnkrfTab L nc om).length
  lMeta := (sr2lnkrfMeta L nc).length
  wm := sr2lnkreWm L nc
  wf := sr2lnkreWm L nc
  lFO := 2 * L.nb
  X := fun N es => sr2lnkrfdPkX L nc η N * N ^ sr2lnkreK0 L nc η
  pV := fun N es => ((sr2lnkreFV L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod
  pA := fun N es => ((sr2lnkreFA L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod
  pT := fun N es => ((sr2lnkreFT L nc).bs (sr2lnkreΛ L) (sr2lnksT L nc η N es)
      (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreΓ hk hL nc om η N es).ks).prod
  nV := fun N es => sr2lnksT L nc η N es * (sr2lnkreΛ L).G * (sr2lnkreΓ hk hL nc om η N es).Kc * (sr2lnkreFV L nc).nk
  n5 := fun N es => sr2lnksT L nc η N es * (sr2lnkreΛ L).G * (sr2lnkreΓ hk hL nc om η N es).Kc * 5
  n2 := fun N es => sr2lnksT L nc η N es * (sr2lnkreΛ L).G * (sr2lnkreΓ hk hL nc om η N es).Kc * 2
  nB := fun N es => (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)
  Dm := fun N es => sr2lnkrfdPkX L nc η N * N ^ sr2lnkreK0 L nc η * 2 ^ sr2lnkreWm L nc
  Rm := fun N es => sr2lnkreTbR L nc
  Wm := fun N es => sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η N
  BB := fun N es => sr2lnkreEAB ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es))
      ((sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es)) (sr2lnkreWn3 L nc)
      ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es))
  nTg := nTg
  NE := fun N es => nE N es * (3 * (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es))
  NW := fun N es => 3 * (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)
  Qs := fun N es => (sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es)
  tTs := fun N es => sr2lnkrtTuAsASMZ_msk lW0 wm0 lW1 wm1 lTabS lMetaS lFS wms lHY wy Wn
    (Xm N es) (pFs N es)
    (sr2lnksT L nc η N es * (sr2lnkreΛ L).G * (sr2lnkreΓ hk hL nc om η N es).Kc * 2)
    (sr2lnkrfdPkX L nc η N * N ^ sr2lnkreK0 L nc η * 2 ^ sr2lnkreWm L nc) (sr2lnkreTbR L nc)
    (sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η N) ((sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es))
  tEs := fun N es => sr2lnkrtTuAsASMZ_msk lW0 wm0 lW1 wm1 lTabS lMetaS lFS wms lHY wy Wn
    (Xm N es) (pFs N es)
    (sr2lnksT L nc η N es * (sr2lnkreΛ L).G * (sr2lnkreΓ hk hL nc om η N es).Kc * 2)
    (sr2lnkrfdPkX L nc η N * N ^ sr2lnkreK0 L nc η * 2 ^ sr2lnkreWm L nc) (sr2lnkreTbR L nc)
    (sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η N) ((sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es))
  tPs := fun N es => sr2lnkrtTuAsASMZ_msk lW0 wm0 lW1 wm1 lTabS lMetaS lFS wms lHY wy Wn
    (Xm N es) (pFs N es)
    (sr2lnksT L nc η N es * (sr2lnkreΛ L).G * (sr2lnkreΓ hk hL nc om η N es).Kc * 2)
    (sr2lnkrfdPkX L nc η N * N ^ sr2lnkreK0 L nc η * 2 ^ sr2lnkreWm L nc) (sr2lnkreTbR L nc)
    (sr2lnkreTbW L nc om + 2 * sr2lnkrfdPkX L nc η N) ((sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es))
  hX := sr2lnkrtTuAsASMZ_PL_X hk hL nc hnc hη
  hpV := sr2lnkrtTuAsASMZ_PL_pV hk hL nc om hnc hη
  hpA := sr2lnkrtTuAsASMZ_PL_pA hk hL nc om hnc hη
  hpT := sr2lnkrtTuAsASMZ_PL_pT hk hL nc om hnc hη
  hnV := sr2lnkrtTuAsASMZ_PL_nblk hk hL nc hnc hη _ om
  hn5 := sr2lnkrtTuAsASMZ_PL_nblk hk hL nc hnc hη _ om
  hn2 := sr2lnkrtTuAsASMZ_PL_nblk hk hL nc hnc hη _ om
  hnB := sr2lnkrtTuAsASMZ_PL_nB hk hL nc om hnc hη
  hDm := sr2lnkrtTuAsASMZ_PL_Dm hk hL nc hnc hη
  hRm := sr2lnkrtTuAsASMZ_PL_const' _
  hWm := sr2lnkrtTuAsASMZ_PL_Wm hk hL nc om hnc hη
  hWD := sr2lnkrtTuAsASMZ_PL_WD hk hL nc om hnc hη
  hBB := sr2lnkrtTuAsASMZ_PL_BB hk hL nc om hnc hη
  hnTg := sr2lnkrtTuAsASMZ_PL_log2_of_pow eg (2 ^ (sr2lnkK L * sr2lnkBp L nc)) hnTg
  hNE := sr2lnkrtTuAsASMZ_PL_log2_mul
    (sr2lnkrtTuAsASMZ_PL_log2_of_pow en (2 ^ (sr2lnkK L * sr2lnkBp L nc)) hnE)
    (sr2lnkrtTuAsASMZ_PL_log2_self (sr2lnkrtTuAsASMZ_PL_mulc 3 (sr2lnkrtTuAsASMZ_PL_nB hk hL nc om hnc hη)))
  hNW := sr2lnkrtTuAsASMZ_PL_log2_self (sr2lnkrtTuAsASMZ_PL_mulc 3 (sr2lnkrtTuAsASMZ_PL_nB hk hL nc om hnc hη))
  hQs := sr2lnkrtTuAsASMZ_PL_Qs hk hL nc om hnc hη
  htTs := sr2lnkrtTuAsASMZ_PL_msk lW0 wm0 lW1 wm1 lTabS lMetaS lFS wms lHY wy Wn
    hXm hpFs (sr2lnkrtTuAsASMZ_PL_nblk hk hL nc hnc hη _ om)
    (sr2lnkrtTuAsASMZ_PL_Dm hk hL nc hnc hη) (sr2lnkrtTuAsASMZ_PL_const' _)
    (sr2lnkrtTuAsASMZ_PL_Wm hk hL nc om hnc hη) (sr2lnkrtTuAsASMZ_PL_Qs hk hL nc om hnc hη)
  htEs := sr2lnkrtTuAsASMZ_PL_msk lW0 wm0 lW1 wm1 lTabS lMetaS lFS wms lHY wy Wn
    hXm hpFs (sr2lnkrtTuAsASMZ_PL_nblk hk hL nc hnc hη _ om)
    (sr2lnkrtTuAsASMZ_PL_Dm hk hL nc hnc hη) (sr2lnkrtTuAsASMZ_PL_const' _)
    (sr2lnkrtTuAsASMZ_PL_Wm hk hL nc om hnc hη) (sr2lnkrtTuAsASMZ_PL_Qs hk hL nc om hnc hη)
  htPs := sr2lnkrtTuAsASMZ_PL_msk lW0 wm0 lW1 wm1 lTabS lMetaS lFS wms lHY wy Wn
    hXm hpFs (sr2lnkrtTuAsASMZ_PL_nblk hk hL nc hnc hη _ om)
    (sr2lnkrtTuAsASMZ_PL_Dm hk hL nc hnc hη) (sr2lnkrtTuAsASMZ_PL_const' _)
    (sr2lnkrtTuAsASMZ_PL_Wm hk hL nc om hnc hη) (sr2lnkrtTuAsASMZ_PL_Qs hk hL nc om hnc hη)

end Inst

/-! ### The decoder-rule times from the atoms -/

section Dec

variable {S : Sr2NodeSpec} (A : Sr2lnkrtTuAsASMZAt S)

/-- `en_hR`: the `Rl` rule time (`NxMkT3`) at the `WM0/WM1/WM2` tables of constant lengths/widths. -/
def sr2lnkrtTuAsASMZ_tRdec (lR0 wr0 lR1 wr1 lR2 wr2 Wn : ℕ) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lnkrtTuNxMkT3 (15 * lR0 + 30 * wr0 + 200) (15 * lR1 + 30 * wr1 + 200) (15 * lR2 + 30 * wr2 + 200)
    (A.Wm N es) Wn (A.Qs N es)

/-- `tR` (column `cr`): exact stage time `15 + NxCT + 15` bounded by `NxCT + 130`; `Cb = N = nktNPos`, `X = Y = X`. -/
def sr2lnkrtTuAsASMZ_cr (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lnkrtTuNxCT (A.Qs N es) (sr2lnkrtTuAsASMZ_erS (A.tTs N es) (A.tEs N es) (A.tPs N es)) (A.Qs N es) (A.X N es) (A.X N es) + 130

/-- `tN = tJ` (columns `cn`, `cj`): `15 + (ChACnT + 100) + 15 <= ChACnT + 230`. -/
def sr2lnkrtTuAsASMZ_cn (lR0 wr0 lR1 wr1 lR2 wr2 Wn : ℕ) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lnkrtTuChACnT (A.Qs N es)
    (sr2lnkrtTuAsASMZ_enS (A.tTs N es) (A.tEs N es) (A.tPs N es) (sr2lnkrtTuAsASMZ_tRdec A lR0 wr0 lR1 wr1 lR2 wr2 Wn N es))
    (A.Qs N es) + 230

/-- `tWb` (column `wb`). BLDFIN2: the row bound slot is the parameter `Rw` (the WB/NB records' `R := Zb`, the
design passes `Rw N _ := 4 * (N^TSK)^3 = Zfront`); `Cb := Qs`. -/
def sr2lnkrtTuAsASMZ_wb (Rw : ℕ → List ℕ → ℕ) (Wn : ℕ) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lnkrtTuWbTf Wn (A.Qs N es) (A.Wm N es) (A.Qs N es) (Rw N es) (A.tTs N es) (A.tEs N es) (A.tPs N es)

def sr2lnkrtTuAsASMZ_nb (Rw : ℕ → List ℕ → ℕ) (lR0 wr0 lR1 wr1 lR2 wr2 Wn : ℕ) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lnkrtTuNbTf Wn (A.Qs N es) (A.Wm N es) (A.Qs N es) (Rw N es) (A.tTs N es) (A.tEs N es) (A.tPs N es)
    (sr2lnkrtTuAsASMZ_tRdec A lR0 wr0 lR1 wr1 lR2 wr2 Wn N es)

theorem sr2lnkrtTuAsASMZ_PL_tRdec (lR0 wr0 lR1 wr1 lR2 wr2 Wn : ℕ) :
    sr2lnkrtTuAsASMZPL S (sr2lnkrtTuAsASMZ_tRdec A lR0 wr0 lR1 wr1 lR2 wr2 Wn) := by
  have hQ := A.hQs
  have hW := A.hWm
  have h5 : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (2 ^ Wn)) := sr2lnkrtTuAsASMZ_PL_const' _
  have h6 : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 2) := sr2lnkrtTuAsASMZ_PL_const' _
  unfold sr2lnkrtTuAsASMZ_tRdec sr2lnkrtTuNxMkT3 sr2lnkrtEdXPDT
  plsolve

theorem sr2lnkrtTuAsASMZ_PL_cr : sr2lnkrtTuAsASMZPL S (sr2lnkrtTuAsASMZ_cr A) := by
  have := sr2lnkrtTuAsASMZ_PL_tR (Nn := A.Qs) (tR := fun N es => sr2lnkrtTuAsASMZ_erS (A.tTs N es) (A.tEs N es) (A.tPs N es))
    (Cb := A.Qs) (X := A.X) (Y := A.X) A.hQs
    (sr2lnkrtTuAsASMZ_PL_erS A.htTs A.htEs A.htPs) A.hQs A.hX A.hX
  exact this

theorem sr2lnkrtTuAsASMZ_PL_cn (lR0 wr0 lR1 wr1 lR2 wr2 Wn : ℕ) :
    sr2lnkrtTuAsASMZPL S (sr2lnkrtTuAsASMZ_cn A lR0 wr0 lR1 wr1 lR2 wr2 Wn) :=
  sr2lnkrtTuAsASMZ_PL_tN (Nn := A.Qs) (Cb := A.Qs) A.hQs
    (sr2lnkrtTuAsASMZ_PL_enS A.htTs A.htEs A.htPs (sr2lnkrtTuAsASMZ_PL_tRdec A lR0 wr0 lR1 wr1 lR2 wr2 Wn)) A.hQs

theorem sr2lnkrtTuAsASMZ_PL_wb {Rw : ℕ → List ℕ → ℕ} (hRw : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (Rw N es)))
    (Wn : ℕ) : sr2lnkrtTuAsASMZPL S (sr2lnkrtTuAsASMZ_wb A Rw Wn) :=
  sr2lnkrtTuAsASMZ_PL_tWb (Wn := fun _ _ => Wn) (Nn := A.Qs) (Wm := A.Wm) (Cb := A.Qs) (R := Rw) (sr2lnkrtTuAsASMZ_PL_const' _)
    A.hQs A.hWm (sr2lnkrtTuAsASMZ_PL_log2_self (sr2lnkrtTuAsASMZ_PL_add' A.hQs (sr2lnkrtTuAsASMZ_PL_const' 1))) A.hQs hRw
    A.htTs A.htEs A.htPs

theorem sr2lnkrtTuAsASMZ_PL_nb {Rw : ℕ → List ℕ → ℕ} (hRw : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (Rw N es)))
    (lR0 wr0 lR1 wr1 lR2 wr2 Wn : ℕ) :
    sr2lnkrtTuAsASMZPL S (sr2lnkrtTuAsASMZ_nb A Rw lR0 wr0 lR1 wr1 lR2 wr2 Wn) :=
  sr2lnkrtTuAsASMZ_PL_tNb (Wn := fun _ _ => Wn) (Nn := A.Qs) (Wm := A.Wm) (Cb := A.Qs) (R := Rw) (sr2lnkrtTuAsASMZ_PL_const' _)
    A.hQs A.hWm (sr2lnkrtTuAsASMZ_PL_log2_self (sr2lnkrtTuAsASMZ_PL_add' A.hQs (sr2lnkrtTuAsASMZ_PL_const' 1))) A.hQs hRw
    A.htTs A.htEs A.htPs (sr2lnkrtTuAsASMZ_PL_tRdec A lR0 wr0 lR1 wr1 lR2 wr2 Wn)

/-- PL of the E-stage time forms (`TWInT` = EGL, `NxErT` = ERL, `NxEnT` = ENL). -/
theorem sr2lnkrtTuAsASMZ_PL_TWInT {X PA nT nA : ℕ → List ℕ → ℕ} (lA lT wm lH : ℕ)
    (hX : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (X N es)))
    (hP : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (PA N es))) (hT : sr2lnkrtTuAsASMZPL S nT)
    (hA : sr2lnkrtTuAsASMZPL S nA) :
    sr2lnkrtTuAsASMZPL S (fun N es => sr2lnkrtTuAsTWInT (nT N es) (nA N es) lA lT wm (X N es) (PA N es) lH) := by
  have e1 := sr2lnkrtTuAsASMZ_PL_TDL (len := lA) (wm := wm) hX hP hA
  have h5 : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (2 ^ wm)) := sr2lnkrtTuAsASMZ_PL_const' _
  unfold sr2lnkrtTuAsTWInT sr2lnkrexeTEL sr2lnkrtTuNxIvT Sr2lnkrexG.sr2lnkrexrTS sr2lnkrexrTR
  plsolve

theorem sr2lnkrtTuAsASMZ_PL_NxErT {m tS tF Cb X Y : ℕ → List ℕ → ℕ} (hm : sr2lnkrtTuAsASMZPL S m)
    (hS : sr2lnkrtTuAsASMZPL S tS) (hF : sr2lnkrtTuAsASMZPL S tF) (hC : sr2lnkrtTuAsASMZPL S Cb)
    (hX : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (X N es))) (hY : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (Y N es))) :
    sr2lnkrtTuAsASMZPL S (fun N es => sr2lnkrtTuNxErT (m N es) (tS N es) (tF N es) (Cb N es) (X N es) (Y N es)) := by
  unfold sr2lnkrtTuNxErT sr2lnkrtTuNxPkT sr2lnkrtTuNxCtT
  plsolve

theorem sr2lnkrtTuAsASMZ_PL_NxEnT {m tS tF X Y : ℕ → List ℕ → ℕ} (hm : sr2lnkrtTuAsASMZPL S m)
    (hS : sr2lnkrtTuAsASMZPL S tS) (hF : sr2lnkrtTuAsASMZPL S tF)
    (hX : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (X N es))) (hY : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (Y N es))) :
    sr2lnkrtTuAsASMZPL S (fun N es => sr2lnkrtTuNxEnT (m N es) (tS N es) (tF N es) (X N es) (Y N es)) := by
  unfold sr2lnkrtTuNxEnT sr2lnkrtTuNxPkT
  plsolve

/-- `qe` (BLDFIN2 2026-12-25): one budget dominating each of the four rule-table evaluator times of the cfg
(`tbEc = NU8ClT ..` = `TtLT .. + 500`, `tbEg = TWInT .. + 400`, `tbEr = NxErT .. + 405`, `tbEn = NxEnT .. + 815`) at the
E-stage row bound `Xe` (the design passes `Xe = max Zfront (4 edgeBound) = Ztail`), the mask times `tTs tEs tPs`,
`tF = QTDbT Wn Qs Wm`, `tRdec`, `Y := X`, and the eg table length `lH := lT` (`|egFT.wl| = |FT.wl| = 2 nb`). -/
def sr2lnkrtTuAsASMZ_qe (Xe : ℕ → List ℕ → ℕ) (lR0 wr0 lR1 wr1 lR2 wr2 Wn : ℕ) (N : ℕ) (es : List ℕ) : ℕ :=
  (sr2lnkrtEdTtLT (A.n5 N es) (A.n2 N es) A.lA A.lT A.wm (Xe N es) 0 (A.pT N es) + 500) +
  (sr2lnkrtTuAsTWInT (A.n2 N es) (A.n5 N es) A.lA A.lT A.wm (Xe N es) (A.pA N es) A.lT + 400) +
  (sr2lnkrtTuNxErT (A.Qs N es) (sr2lnkrtTuAsASMZ_erS (A.tTs N es) (A.tEs N es) (A.tPs N es))
    (sr2lnkrtTuAsQTDbT Wn (A.Qs N es) (A.Wm N es)) (A.Qs N es) (Xe N es) (A.X N es) + 405) +
  (sr2lnkrtTuNxEnT (A.Qs N es) (sr2lnkrtTuAsASMZ_enS (A.tTs N es) (A.tEs N es) (A.tPs N es)
    (sr2lnkrtTuAsASMZ_tRdec A lR0 wr0 lR1 wr1 lR2 wr2 Wn N es))
    (sr2lnkrtTuAsQTDbT Wn (A.Qs N es) (A.Wm N es)) (Xe N es) (A.X N es) + 815)

theorem sr2lnkrtTuAsASMZ_PL_qe {Xe : ℕ → List ℕ → ℕ} (hXe : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (Xe N es)))
    (lR0 wr0 lR1 wr1 lR2 wr2 Wn : ℕ) :
    sr2lnkrtTuAsASMZPL S (sr2lnkrtTuAsASMZ_qe A Xe lR0 wr0 lR1 wr1 lR2 wr2 Wn) := by
  have hF : sr2lnkrtTuAsASMZPL S (fun N es => sr2lnkrtTuAsQTDbT Wn (A.Qs N es) (A.Wm N es)) :=
    sr2lnkrtTuAsASMZ_PL_QTDbT (Wn := fun _ _ => Wn) (sr2lnkrtTuAsASMZ_PL_const' _)
      (sr2lnkrtTuAsASMZ_PL_log2_self (sr2lnkrtTuAsASMZ_PL_add' A.hQs (sr2lnkrtTuAsASMZ_PL_const' 1))) A.hWm
  have e1 := sr2lnkrtTuAsASMZ_PL_TtLT (lA := A.lA) (lT := A.lT) (wm := A.wm) hXe A.hpT A.hn2 A.hn5
  have e2 := sr2lnkrtTuAsASMZ_PL_TWInT A.lA A.lT A.wm A.lT hXe A.hpA A.hn2 A.hn5
  have e3 := sr2lnkrtTuAsASMZ_PL_NxErT A.hQs (sr2lnkrtTuAsASMZ_PL_erS A.htTs A.htEs A.htPs) hF A.hQs hXe A.hX
  have e4 := sr2lnkrtTuAsASMZ_PL_NxEnT A.hQs
    (sr2lnkrtTuAsASMZ_PL_enS A.htTs A.htEs A.htPs (sr2lnkrtTuAsASMZ_PL_tRdec A lR0 wr0 lR1 wr1 lR2 wr2 Wn)) hF hXe A.hX
  unfold sr2lnkrtTuAsASMZ_qe
  plsolve

end Dec

/-! ### Dominance checks against the exact stage lemmas -/





/-! ### The final statement -/

/-- Per-cell time for the flattened MKX table, including both radix digit lookups. -/
theorem sr2lnkrtTuAsASMZ_PL_mkx {S : Sr2NodeSpec} {n X PF PI : ℕ → List ℕ → ℕ}
    (lT lF lI wm : ℕ) (hn : sr2lnkrtTuAsASMZPL S n)
    (hX : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (X N es)))
    (hF : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (PF N es)))
    (hI : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (PI N es))) :
    sr2lnkrtTuAsASMZPL S (fun N es => sr2lnkrtTuChAMkxT (X N es)
      (sr2lnkretxT (n N es) lT lF lI wm (PF N es) (PI N es) (X N es))) := by
  have hf := sr2lnkrtTuAsASMZ_PL_TDL lF wm hX hF hn
  have hi := sr2lnkrtTuAsASMZ_PL_TDL lI wm hX hI hn
  unfold sr2lnkrtTuChAMkxT sr2lnkretxT sr2lnkren0TE sr2lnkretxTv
    Sr2lnkrexG.sr2lnkrexrTS sr2lnkrexrTR
  plsolve

/-- Instantiate X with exactly the number of table cells. This is independent of
the input contents, and the bound required by the front stage holds by reflexivity. -/
noncomputable def sr2lnkrtTuAsASMZ_mkx {S : Sr2NodeSpec} {L : Sr2LaySpec}
    (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L) (nc : ℕ) (om : Sr2lnkxOm L nc)
    (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  let t := sr2lnksT L nc η N es
  let Y := sr2lnkreZ hk hL nc om η N es
  let X := Y.nFam t * sr2lnktNI Y t
  sr2lnkrtTuChAMkxT X (sr2lnkretxT (t * (sr2lnkreΛ L).G * (sr2lnkreΓ hk hL nc om η N es).Kc * 2)
    (sr2lnkreFT L nc).wl.length (sr2lnkreFF L nc).wl.length (sr2lnkrpdFI L nc).wl.length
    (sr2lnkreWm L nc) (sr2lnkretxBF Y t).prod (sr2lnkretxBI Y t).prod X)

theorem sr2lnkrtTuAsASMZ_PL_mkx_inst {S : Sr2NodeSpec} {L : Sr2LaySpec}
    (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L) (nc : ℕ) (om : Sr2lnkxOm L nc)
    {η : ℚ} (hnc : 0 < nc) (hη : 0 ≤ η) :
    sr2lnkrtTuAsASMZPL S (sr2lnkrtTuAsASMZ_mkx hk hL nc om η) := by
  obtain ⟨_, hF, hI, _⟩ := sr2lnkrtTuAsASMZ_PL_logprods hk hL nc hnc hη om
  exact sr2lnkrtTuAsASMZ_PL_mkx (sr2lnkreFT L nc).wl.length (sr2lnkreFF L nc).wl.length
    (sr2lnkrpdFI L nc).wl.length (sr2lnkreWm L nc)
    (sr2lnkrtTuAsASMZ_PL_nblk hk hL nc hnc hη 2 om)
    (sr2lnkrtTuAsASMZ_PL_log2_mul hF hI) hF hI

section Final

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L) (nc : ℕ)
  (om : Sr2lnkxOm L nc) {η : ℚ} (hnc : 0 < nc) (hη : 0 ≤ η)

include hk hL hnc hη

/-- **`hsz` at the instance, including the MKX time.** `nE nTg` (`<= N^e`, from
`Sr2lnkrtTuSzTightAll`), `pFs` (log-PL) and the sig/rule-table constants are the explicit residual data. -/
theorem sr2lnkrtTuAsASMZ_hsz_inst (nE nTg pFs : ℕ → List ℕ → ℕ) (en eg : ℕ)
    (hnE : ∀ N es, 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N → S.dom (es.map (srExchRate N)) → nE N es ≤ N ^ en)
    (hnTg : ∀ N es, 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N → S.dom (es.map (srExchRate N)) → nTg N es ≤ N ^ eg)
    (hpFs : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (pFs N es)))
    (lW0 wm0 lW1 wm1 lTabS lMetaS lFS wms lHY wy Wn lR0 wr0 lR1 wr1 lR2 wr2 : ℕ)
    (m np pe Kk Lfr Lb Lib : ℕ) (Rw : ℕ → List ℕ → ℕ) (hRw : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (Rw N es)))
    (Xm : ℕ → List ℕ → ℕ) (hXm : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (Xm N es)))
    (Xe : ℕ → List ℕ → ℕ) (hXe : sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (Xe N es))) :
    let A := sr2lnkrtTuAsASMZ_inst hk hL nc om hnc hη nE nTg pFs en eg hnE hnTg hpFs Xm hXm lW0 wm0 lW1 wm1 lTabS lMetaS lFS wms lHY wy Wn
    let F := A.fns (sr2lnkrtTuAsASMZ_cr A) (sr2lnkrtTuAsASMZ_cn A lR0 wr0 lR1 wr1 lR2 wr2 Wn)
      (sr2lnkrtTuAsASMZ_cn A lR0 wr0 lR1 wr1 lR2 wr2 Wn) (sr2lnkrtTuAsASMZ_wb A Rw Wn)
      (sr2lnkrtTuAsASMZ_nb A Rw lR0 wr0 lR1 wr1 lR2 wr2 Wn) (sr2lnkrtTuAsASMZ_mkx hk hL nc om η)
      (fun N es => sr2lnkrtTuAsWP3Tpv L nc (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreWm L nc))
      (sr2lnkrtTuAsASMZ_qe A Xe lR0 wr0 lR1 wr1 lR2 wr2 Wn)
      m np pe Kk Lfr Lb Lib
    ∃ (csz : ℝ) (k N1 : ℕ), 0 ≤ csz ∧ 1 ≤ N1 ∧
      ∀ N es, N1 ≤ N → S.dom (es.map (srExchRate N)) → ∀ x ∈ (F.szf N es).items,
        (x : ℝ) ≤ csz * (Real.log N + 1) ^ k := by
  intro A F
  have hTpv : sr2lnkrtTuAsASMZPL S
      (fun N es => sr2lnkrtTuAsWP3Tpv L nc (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreWm L nc)) := by
    refine sr2lnkrtTuAsASMZ_Tpv (S := S) L nc (fun N es => sr2lnksT L nc η N es)
      (fun N es => (sr2lnkreΓ hk hL nc om η N es).Kc) (fun _ _ => sr2lnkreWm L nc)
      (fun N es => sr2lnksT L nc η N es * (sr2lnkreΛ L).G * (sr2lnkreΓ hk hL nc om η N es).Kc * (sr2lnkreFV L nc).nk + sr2lnkreWm L nc + (sr2lnkreFV L nc).wl.length) ?_ ?_ ?_ ?_
    · exact sr2lnkrtTuAsASMZ_PL_add' (sr2lnkrtTuAsASMZ_PL_add' (sr2lnkrtTuAsASMZ_PL_nblk (S := S) hk hL nc hnc hη _ om) (sr2lnkrtTuAsASMZ_PL_const' _)) (sr2lnkrtTuAsASMZ_PL_const' _)
    · intro N es; omega
    · intro N es; omega
    · intro N es; omega
  exact sr2lnkrtTuAsASMZ_hsz (sr2lnkrtTuAsASMZ_all A (sr2lnkrtTuAsASMZ_PL_cr A)
    (sr2lnkrtTuAsASMZ_PL_cn A lR0 wr0 lR1 wr1 lR2 wr2 Wn) (sr2lnkrtTuAsASMZ_PL_cn A lR0 wr0 lR1 wr1 lR2 wr2 Wn)
    (sr2lnkrtTuAsASMZ_PL_wb A hRw Wn) (sr2lnkrtTuAsASMZ_PL_nb A hRw lR0 wr0 lR1 wr1 lR2 wr2 Wn)
    (sr2lnkrtTuAsASMZ_PL_mkx_inst hk hL nc om hnc hη) hTpv (sr2lnkrtTuAsASMZ_PL_qe A hXe lR0 wr0 lR1 wr1 lR2 wr2 Wn))

end Final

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
A family of uniform program choices. The only free data are the helpers, their
fixed table sizes and the IB parameter. The time bound is the checked instance
bound from ASMZe, with the edge-count argument set to the common count bound.
-/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
namespace APSPResearch.Modular.SharedRows
open Light

structure Sr2lnkrtTuAsASMDesign where
  sp : ℕ → Sr2lnkrtTuAsHSpec
  lW0 : ℕ
  wm0 : ℕ
  lW1 : ℕ
  wm1 : ℕ
  lTabS : ℕ
  lMetaS : ℕ
  lFS : ℕ
  wms : ℕ
  lHY : ℕ
  wy : ℕ
  Wn : ℕ
  lR0 : ℕ
  wr0 : ℕ
  lR1 : ℕ
  wr1 : ℕ
  lR2 : ℕ
  wr2 : ℕ
  Kk : ℕ

namespace Sr2lnkrtTuAsASMDesign

/-- Drop the artificial input dimensions in the polynomial bound. -/
theorem power (s k : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    polyBound s k (sr2lkrwPs N 0 0 0 0) ≤ N ^ (s + 3 * k) := by
  have hb : (N + 1) * 2 ≤ N ^ 3 := by
    have hh : N^2 ≤ N^3 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith [Nat.mul_le_mul_left (N^2) hN]
  have he : polyBound s k (sr2lkrwPs N 0 0 0 0) = 2^s * ((N+1) * 2)^k := by
    simp [polyBound, sr2lkrwPs]
  rw [he, pow_add, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hN _) (Nat.pow_le_pow_left hb _)

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
  {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
  {η : ℚ}

noncomputable def edgeBound (S : Sr2NodeSpec) (L : Sr2LaySpec) (nc : ℕ) (η : ℚ)
    (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lnkrtTuAsTP5Zc (sr2lnkrtTuAsWP4bC L nc η) N (sr2lnkraE S L η N es) * sr2lnkrtTuAsTP5Y N

theorem edgeBound_le (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η)
    (N : ℕ) (es : List ℕ) (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N)
    (hd : S.dom (es.map (srExchRate N))) :
    edgeBound S L nc η N es ≤ N ^ (sr2lnkrtTuAsWP4bCn L nc η + 3 * (sr2lnkrtTuAsWP4bEb L η + 1)) := by
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have h2 : 2 ≤ N := le_trans (show 2^1 ≤ _ from Nat.pow_le_pow_right two_pos
    (Nat.mul_pos (sr2lnkK_pos L) hbp)) hN
  obtain ⟨hE, he⟩ := sr2lnkrtTuAsWP4e_E_bounds hset hF hη hd
  exact le_trans (sr2lnkrtTuAsWP4_Zb_le (numR := 0) (numI := 0) (numJ := 0) (w := 0)
    (sr2lnkrtTuAsASMG_WP4bC_nonneg L nc η) (by omega : 1 ≤ N) hE he
    (sr2lnkrtTuAsWP4b_Cn_ge L nc η) (sr2lnkrtTuAsWP4b_Cn_le L nc η)) (power _ _ h2)

/-- BLDFIN2: the WB/NB row bound of the budget, `= I.Zfront` at the instance (the records' `R := Zb`). -/
noncomputable def wbR (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (_es : List ℕ) : ℕ :=
  4 * (N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3

theorem wbR_PL {S : Sr2NodeSpec} (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) :
    sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (wbR L nc om η N es)) :=
  sr2lnkrtTuAsASMZ_PL_log2_of_pow (3 * sr2lnkrtTuAsTSK L nc om η + 2) 2 (fun N es hN _ => by
    unfold wbR
    have h4 : 4 ≤ N ^ 2 := by nlinarith
    calc 4 * (N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3 ≤ N ^ 2 * (N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3 :=
          Nat.mul_le_mul_right _ h4
      _ = N ^ (3 * sr2lnkrtTuAsTSK L nc om η + 2) := by rw [← pow_mul, ← pow_add]; ring_nf)

/-- BLDFIN2: the E-stage row bound of `qe` (the cfg's `ec/eg/er/en_X`), `= I.Ztail = max Zfront (4 Zb)` at the instance. -/
noncomputable def qeX (S : Sr2NodeSpec) (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  max (wbR L nc om η N es) (4 * edgeBound S L nc η N es)

theorem qeX_PL (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η) :
    sr2lnkrtTuAsASMZPL S (fun N es => Nat.log2 (qeX S L nc om η N es)) := by
  set e := sr2lnkrtTuAsWP4bCn L nc η + 3 * (sr2lnkrtTuAsWP4bEb L η + 1)
  refine sr2lnkrtTuAsASMZ_PL_log2_of_pow (3 * sr2lnkrtTuAsTSK L nc om η + e + 2) (2 ^ (sr2lnkK L * sr2lnkBp L nc))
    (fun N es hN hd => ?_)
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have h2 : 2 ≤ N := le_trans (show 2^1 ≤ _ from Nat.pow_le_pow_right two_pos
    (Nat.mul_pos (sr2lnkK_pos L) hbp)) hN
  have h1 : 1 ≤ N := by omega
  have h4 : 4 ≤ N ^ 2 := by nlinarith
  have hE := edgeBound_le hset hF hnc hη N es hN hd
  unfold qeX wbR
  refine max_le ?_ ?_
  · calc 4 * (N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3 ≤ N ^ 2 * (N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3 :=
          Nat.mul_le_mul_right _ h4
      _ = N ^ (3 * sr2lnkrtTuAsTSK L nc om η + 2) := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right h1 (by omega)
  · calc 4 * edgeBound S L nc η N es ≤ N ^ 2 * N ^ e := Nat.mul_le_mul h4 hE
      _ = N ^ (e + 2) := by rw [← pow_add]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right h1 (by omega)

variable (D : Sr2lnkrtTuAsASMDesign) (QE : Sr2lnkraPkg S L nc (Sr2lnkraEdC S L hk hL nc om))
  (m : ℕ) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) (hnc : 0 < nc) (hη : 0 < η)
  (Ce : ℝ) (Ke Ne : ℕ)

noncomputable def sizes : ℕ → List ℕ → sr2lnkrtTuAsWP6cSz :=
  let A := sr2lnkrtTuAsASMZ_inst hk hL nc om hnc hη.le
    (edgeBound S L nc η)
    (fun N es => (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es))
    (fun N _ => N ^ sr2lnkrfdPkKa L nc η)
    (sr2lnkrtTuAsWP4bCn L nc η + 3 * (sr2lnkrtTuAsWP4bEb L η + 1))
    (sr2lnkrfdPkKa L nc η) (edgeBound_le hset hF hnc hη)
    (fun N es hN hd => (sr2lnkrfd_pk_at hk hL nc om hnc hη.le hN hd).hnT)
    (sr2lnkrtTuAsASMZ_PL_log2_of_pow _ 0 (fun _ _ _ _ => le_rfl))
    (wbR L nc om η) (wbR_PL L nc om η)
    D.lW0 D.wm0 D.lW1 D.wm1 D.lTabS D.lMetaS D.lFS D.wms D.lHY D.wy D.Wn
  let F := A.fns (sr2lnkrtTuAsASMZ_cr A) (sr2lnkrtTuAsASMZ_cn A D.lR0 D.wr0 D.lR1 D.wr1 D.lR2 D.wr2 D.Wn)
    (sr2lnkrtTuAsASMZ_cn A D.lR0 D.wr0 D.lR1 D.wr1 D.lR2 D.wr2 D.Wn) (sr2lnkrtTuAsASMZ_wb A (wbR L nc om η) D.Wn)
    (sr2lnkrtTuAsASMZ_nb A (wbR L nc om η) D.lR0 D.wr0 D.lR1 D.wr1 D.lR2 D.wr2 D.Wn) (sr2lnkrtTuAsASMZ_mkx hk hL nc om η)
    (fun N es => sr2lnkrtTuAsWP3Tpv L nc (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc (sr2lnkreWm L nc))
    (sr2lnkrtTuAsASMZ_qe A (qeX S L nc om η) D.lR0 D.wr0 D.lR1 D.wr1 D.lR2 D.wr2 D.Wn)
    m (sr2lnkrmNp L.nb 0) (sr2lkrwPolyE (sr2lnkrtTuAsASMEdC QE.c0 η) (sr2lnkrtTuAsASMEdD L nc om QE.d0 η)).cost D.Kk
    (sr2lnkrtTuAsASMGJsFr 0 0 0 0 0).length (sr2lnkrtTuAsASMGJsB 0 0 0 0 0).length 7
  F.szf

noncomputable def plan : Sr2lnkrtTuAsASMPlan QE m η :=
  ⟨D.sp, D.sizes QE m hset hF hnc hη, Ce, Ke, Ne⟩

theorem good (hCe : 0 ≤ Ce)
    (hTed : ∀ N es, Ne ≤ N → S.dom (es.map (srExchRate N)) →
      (QE.T η N es : ℝ) ≤ sr2lcPow Ce Ke N (sr2lnkraE S L η N es)) :
    (D.plan QE m hset hF hnc hη Ce Ke Ne).Good := by
  refine ⟨hCe, hTed, ?_, fun _ _ _ _ => ⟨le_rfl, le_rfl, le_rfl⟩⟩
  exact sr2lnkrtTuAsASMZ_hsz_inst hk hL nc om hnc hη.le
    (edgeBound S L nc η)
    (fun N es => (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es))
    (fun N _ => N ^ sr2lnkrfdPkKa L nc η)
    (sr2lnkrtTuAsWP4bCn L nc η + 3 * (sr2lnkrtTuAsWP4bEb L η + 1))
    (sr2lnkrfdPkKa L nc η) (edgeBound_le hset hF hnc hη)
    (fun N es hN hd => (sr2lnkrfd_pk_at hk hL nc om hnc hη.le hN hd).hnT)
    (sr2lnkrtTuAsASMZ_PL_log2_of_pow _ 0 (fun _ _ _ _ => le_rfl))
    D.lW0 D.wm0 D.lW1 D.wm1 D.lTabS D.lMetaS D.lFS D.wms D.lHY D.wy D.Wn
    D.lR0 D.wr0 D.lR1 D.wr1 D.lR2 D.wr2 m (sr2lnkrmNp L.nb 0) (sr2lkrwPolyE (sr2lnkrtTuAsASMEdC QE.c0 η) (sr2lnkrtTuAsASMEdD L nc om QE.d0 η)).cost D.Kk
    (sr2lnkrtTuAsASMGJsFr 0 0 0 0 0).length (sr2lnkrtTuAsASMGJsB 0 0 0 0 0).length 7
    (wbR L nc om η) (wbR_PL L nc om η) (wbR L nc om η) (wbR_PL L nc om η) (qeX S L nc om η) (qeX_PL hset hF hnc hη)

end Sr2lnkrtTuAsASMDesign
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-! The front contract ends at ChAE. Its prefix sums for the output
count live strictly above that address, so the B call and the IB stage
must return a frame with the later endpoint E. The B call must make
the NL values available before it returns. Keep its implementation
separate from the small front postcondition. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace APSPResearch.Modular.SharedRows
open Light
structure Sr2lnkrtTuAsASMLive {W : ℤ} {S Zb : ℕ} {Ds : List Sr2lnkrexE} (lim : Limits) (P' : Program) (d pB PB D B0 E : ℕ)
    (z : Sr2lnkrtTuSz) (P t Kc FR nF nB PV PA EDG POOL numJ nP N nE CLS nTg pO : ℕ) (tau : ℕ → ℕ)
    (Q0 : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (μ : ℕ → ℤ) (Scr Dpv : ℕ) (q : Sr2lnkrtTuAsTDQTIn)
    (u : Sr2lnkrtTuAsTDQUIn) (doneIB done0 : List Sr2lnkrtTuChATab) (nT pIB Tfr Tb Tib CRa : ℕ)
    (S0 : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (Nr : ℕ) (es : List ℕ) (hnc : 0 < nc) (hη : 0 ≤ η) (numI w : ℕ) (inst : SrListInst q.numR numI numJ w) : Type where
  R0 : Sr2lnkrtTuAsASMS7R0Res W S Zb Ds lim P' d pB PB D B0 (sr2lnkrtTuChAE B0 z) z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR numJ nP
    (sr2lnkrtTuAsTP13Ex0 N nE EDG CLS (nTg / nF) nP pO) tau Q0 hb Tfr (sr2lnkrtTuAsWP1cMfrDef μ Scr Dpv) (sr2lnkrtTuAsASMR1Mb (sr2lnkrtTuAsWP1cMfrDef μ Scr Dpv) PB D B0 (sr2lnkrtTuChAE B0 z) z (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR) tau Q0)
  hB : ∀ μ2, sr2lnkrtTuAsASMR1Mb (sr2lnkrtTuAsWP1cMfrDef μ Scr Dpv) PB D B0 (sr2lnkrtTuChAE B0 z) z
      (sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR) tau Q0 μ2 → ∀ args : List ℤ, Sr2lnkrtTuAsTP12BOk PB B0 z (sr2lnkrtTuAsTP13hB B0 z P t Kc FR nF nB PV PA numJ nP EDG POOL q.numR (sr2lnkrtTuAsTP13ExB N nE EDG CLS (nTg / nF) nP pO (sr2lnkrtTuChAE B0 z))) numJ nP PA POOL args → Meets lim P' pB (d + 1) args μ2 Tb (fun r μ3 => r = 0 ∧ sr2lnkrtTuAsWP8Mt
        (sr2lnkrtTuAsWP1cMfrDef μ Scr Dpv) PB D B0 E doneIB μ3)
  ib : ∃ s : Sr2lnkrtTuChAStg, Sr2lnkrtTuChAStuff lim P' d PB D B0 E μ s doneIB ∧
      s.A = q.ibA ∧ s.n = nT + 1 ∧ s.H = B0 ∧ s.hv = [q.ibA, CRa, q.nlA] ∧ s.p = pIB ∧ s.T ≤ Tib ∧
      (∃ i < s.n, s.A + i = q.ibA + nT ∧ (s.val i : ℤ) = (u.FiIB : ℤ))
  hqu : q.ibA = u.ibA
  hnTu : u.nT = nT
  hd0 : ∀ t ∈ done0, t ∈ doneIB
  eEO : μ (q.EO + q.numR) = q.psEIc
  xEO : sr2lnkrtTuXzO PB D (q.EO + q.numR)
  yEO : q.EO + q.numR < B0 ∨ E ≤ q.EO + q.numR
  eLO : μ (q.LO + q.numRJ) = q.lvN
  xLO : sr2lnkrtTuXzO PB D (q.LO + q.numRJ)
  yLO : q.LO + q.numRJ < B0 ∨ E ≤ q.LO + q.numRJ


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
Route: every address `x <= PB + 250 * Y` satisfies `x + 16 <= lim.word` and `x < lim.space` (`_addr`; `WP4_hW_of`/`_ok_own`, `256*pb <= pb(s+8)`).
All layout/q/u/pl addresses are `End + (sum of <= 60 atoms <= Y)`; the atoms are the bundle `Sr2lnkrtTuAsASMPAd`.
-/

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

namespace APSPResearch.Modular.SharedRows

open Light

/-- Address words: `x <= PB + 200 Y` is a word (with slack 16) and below `lim.space`. -/
theorem sr2lnkrtTuAsASMP_addr {needE : List ℕ → Need} {s k sY kY Y PB np dp : ℕ} {ps : List ℕ} {lim : Limits}
    (hok : (sr2lnkrtTuAsWP4Need needE s k ps).Ok lim (PB + np) dp) (hYp : Y ≤ polyBound sY kY ps)
    (hs : sY + 10 ≤ s) (hkk : kY ≤ k) (hY : 1 ≤ Y) {x : ℕ} (hx : x ≤ PB + 500 * Y) :
    ((x : ℤ) + 16 ≤ lim.word) ∧ x < lim.space := by
  obtain ⟨_, h2, h3, _⟩ := sr2lnkrtTuAsWP4_ok_own hok
  have a1 : 1024 * polyBound sY kY ps ≤ polyBound (sY + 10) kY ps :=
    sr2lnkrtTuAsWP4b_pb_mul_const 1024 10 sY kY ps (by norm_num)
  have a2 : polyBound (sY + 10) kY ps ≤ polyBound s k ps := sr2lnkrtTuAsWP4b_pb_mono ps hs hkk
  have a3 : Y ≤ polyBound sY kY ps := hYp
  have hlt : x + 16 ≤ lim.space := by nlinarith
  exact ⟨le_trans (by exact_mod_cast hlt) h3, by omega⟩

/-- The count atoms of the `q`/`u` records (all `<= Y`). -/
structure Sr2lnkrtTuAsASMPAd (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn) (Y : ℕ) : Prop where
  hnT : q.nT ≤ Y
  hnE : q.nE ≤ Y
  hnTg : q.nTg ≤ Y
  hEIc : q.psEIc ≤ Y
  hR : q.numR ≤ Y
  hSt : q.stLen ≤ Y
  hCz : q.cZ ≤ Y
  hRJ : q.numRJ ≤ Y
  hLv : q.lvN ≤ Y
  hKc : q.Kc ≤ Y
  hPA : q.PA ≤ Y
  hJ : q.numJ ≤ Y
  hI : q.nI ≤ Y
  hIc : q.nIc ≤ Y
  hWc : q.Wc ≤ Y
  hGc : q.nGc ≤ Y
  huT : u.nT ≤ Y
  huE : u.nE ≤ Y
  huGT : u.nGc * u.nT ≤ Y
  hFi : u.FiIB ≤ Y
  hsig : u.sigA = q.sigA
  hib : u.ibA = q.ibA
  hlam : u.lamB = q.lamB
  hTg : u.nTg ≤ Y
  huI : u.nI ≤ Y

/-- Every derived `q`/`u` address is `<= PB + 250 Y` (`End <= PB`). -/
structure Sr2lnkrtTuAsASMPQB (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn) (PB Y : ℕ) : Prop where
  lamB : q.lamB ≤ PB + 250 * Y
  E0 : q.E0 ≤ PB + 250 * Y
  idA : q.idA ≤ PB + 250 * Y
  nlA : q.nlA ≤ PB + 250 * Y
  ibA : q.ibA ≤ PB + 250 * Y
  sbA : q.sbA ≤ PB + 250 * Y
  eiA : q.eiA ≤ PB + 250 * Y
  edA : q.edA ≤ PB + 250 * Y
  oxA : q.oxA ≤ PB + 250 * Y
  stA : q.stA ≤ PB + 250 * Y
  phA : q.phA ≤ PB + 250 * Y
  loA : q.loA ≤ PB + 250 * Y
  lvA : q.lvA ≤ PB + 250 * Y
  sigA : q.sigA ≤ PB + 250 * Y
  Cr : q.Cr ≤ PB + 250 * Y
  Cj : q.Cj ≤ PB + 250 * Y
  ttA : u.ttA ≤ PB + 250 * Y
  itmA : u.itmA ≤ PB + 250 * Y
  egA : u.egA ≤ PB + 250 * Y
  erA : u.erA ≤ PB + 250 * Y
  enA : u.enA ≤ PB + 250 * Y
  ecA : u.ecA ≤ PB + 250 * Y
  hdSrA : u.hdSrA ≤ PB + 250 * Y
  srA : u.srA ≤ PB + 250 * Y
  wsA : u.wsA ≤ PB + 250 * Y
  hdEtA : u.hdEtA ≤ PB + 250 * Y
  etA : u.etA ≤ PB + 250 * Y
  hdGsA : u.hdGsA ≤ PB + 250 * Y
  gsA : u.gsA ≤ PB + 250 * Y
  rzA : u.rzA ≤ PB + 250 * Y

theorem sr2lnkrtTuAsASMP_qb {q : Sr2lnkrtTuAsTDQTIn} {u : Sr2lnkrtTuAsTDQUIn} {PB Y : ℕ}
    (A : Sr2lnkrtTuAsASMPAd q u Y) (hY : 1 ≤ Y) (hEnd : q.End ≤ PB) :
    Sr2lnkrtTuAsASMPQB q u PB Y := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25⟩ := A
  have hE0 : q.E0 = q.End + (5 * q.nT + 2) + q.nTg := rfl
  have hid : q.idA = q.E0 + 12 := rfl
  have hnl : q.nlA = q.idA + (q.nE + 1) := rfl
  have hib' : q.ibA = q.nlA + q.nT + 1 := rfl
  have hsb : q.sbA = q.ibA + (q.nT + 1) := rfl
  have hei : q.eiA = q.sbA + (q.nT + 1) := rfl
  have hed : q.edA = q.eiA + q.psEIc := rfl
  have hox : q.oxA = q.edA + q.psEIc := rfl
  have hst : q.stA = q.oxA + (q.numR + 2) := rfl
  have hph : q.phA = q.stA + q.stLen := rfl
  have hlo : q.loA = q.phA + (q.cZ + 1) := rfl
  have hlv : q.lvA = q.loA + (q.numRJ + 3) := rfl
  have hsg : q.sigA = q.lvA + q.lvN := rfl
  have hCr : q.Cr = q.End + (q.nT + 1) := rfl
  have hCj : q.Cj = q.Cr + (q.nT + q.nT) := rfl
  have hlm : q.lamB = q.End + (5 * q.nT + 2) := rfl
  have htt : u.ttA = u.sigA + u.nGc * u.nT := rfl
  have hit : u.itmA = u.ttA + 8 * u.nT := rfl
  have heg : u.egA = u.itmA + 4 * u.FiIB := rfl
  have her : u.erA = u.egA + u.nE := rfl
  have hen : u.enA = u.erA + u.nE := rfl
  have hec : u.ecA = u.enA + u.nE := rfl
  have hhs : u.hdSrA = u.ecA + u.nE := rfl
  have hsr : u.srA = u.hdSrA + 14 := rfl
  have hws : u.wsA = u.srA + 8 * u.nE := rfl
  have hhe : u.hdEtA = u.wsA + 8 * u.nE := rfl
  have het : u.etA = u.hdEtA + 5 := rfl
  have hhg : u.hdGsA = u.etA + 9 * u.nE := rfl
  have hgs : u.gsA = u.hdGsA + 4 := rfl
  have hrz : u.rzA = u.gsA + u.nE := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    omega


theorem sr2lnkrtTuAsASMP_hbT {lim : Limits} {PB Y : ℕ} {q : Sr2lnkrtTuAsTDQTIn} {u : Sr2lnkrtTuAsTDQUIn}
    (hw : ∀ x : ℕ, x ≤ PB + 250 * Y → 0 ≤ (x : ℤ) ∧ (x : ℤ) + 16 ≤ lim.word) (h16 : (16 : ℤ) ≤ lim.word) (hY : 1 ≤ Y)
    (A : Sr2lnkrtTuAsASMPAd q u Y) (B : Sr2lnkrtTuAsASMPQB q u PB Y) (hEnd : q.End ≤ PB)
    (hOJ : q.OJ ≤ PB) (hJOF : q.JOF ≤ PB) (hVOF : q.VOF ≤ PB) (hRCL : q.RCL ≤ PB)
    (hEO : 0 ≤ (q.EO : ℤ) ∧ (q.EO : ℤ) + 16 ≤ lim.word)
    (hLO : 0 ≤ (q.LO : ℤ) ∧ (q.LO : ℤ) + 16 ≤ lim.word) (hLV : 0 ≤ (q.LV : ℤ) ∧ (q.LV : ℤ) + 16 ≤ lim.word)
    (hPH : 0 ≤ (q.PH : ℤ) ∧ (q.PH : ℤ) + 16 ≤ lim.word)
    (hDD : 0 ≤ (q.DD : ℤ) ∧ (q.DD : ℤ) + 16 ≤ lim.word) :
    ∀ k, k ≠ 126 → k ≠ 128 → k ≠ 129 → k ≠ 69 → k ≠ 71 → k ≠ 72 → 0 ≤ sr2lnkrtTuAsTDQTVals q k ∧ sr2lnkrtTuAsTDQTVals q k + 16 ≤ lim.word := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25⟩ := A
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30⟩ := B
  intro k hk126 hk128 hk129 hk69 hk71 hk72
  unfold sr2lnkrtTuAsTDQTVals
  by_cases e0 : k = 1
  · rw [if_pos e0]; exact hw (q.numJ) (by omega)
  rw [if_neg e0]
  by_cases e1 : k = 5
  · rw [if_pos e1]; exact hw (q.Kc) (by omega)
  rw [if_neg e1]
  by_cases e2 : k = 6
  · rw [if_pos e2]; exact hw (q.nTg) (by omega)
  rw [if_neg e2]
  by_cases e3 : k = 92
  · rw [if_pos e3]; exact hw (q.lamB) (by omega)
  rw [if_neg e3]
  by_cases e4 : k = 9
  · rw [if_pos e4]; exact hw (q.PA) (by omega)
  rw [if_neg e4]
  by_cases e5 : k = 12
  · rw [if_pos e5]; exact hw (q.nI) (by omega)
  rw [if_neg e5]
  by_cases e6 : k = 162
  · rw [if_pos e6]; exact hw (q.nIc) (by omega)
  rw [if_neg e6]
  by_cases e7 : k = 26
  · rw [if_pos e7]; exact hw (q.nT) (by omega)
  rw [if_neg e7]
  by_cases e8 : k = 27
  · rw [if_pos e8]; exact hw (q.nE) (by omega)
  rw [if_neg e8]
  by_cases e9 : k = 37
  · rw [if_pos e9]; exact hw (q.OJ) (by omega)
  rw [if_neg e9]
  by_cases e10 : k = 50
  · rw [if_pos e10]; exact hw (q.RCL) (by omega)
  rw [if_neg e10]
  by_cases e11 : k = 51
  · rw [if_pos e11]; exact hw (q.VOF) (by omega)
  rw [if_neg e11]
  by_cases e12 : k = 53
  · rw [if_pos e12]; exact hw (q.JOF) (by omega)
  rw [if_neg e12]
  by_cases e13 : k = 54
  · rw [if_pos e13]; exact hw (q.End) (by omega)
  rw [if_neg e13]
  by_cases e14 : k = 125
  · rw [if_pos e14]; exact hw (q.numR) (by omega)
  rw [if_neg e14]
  by_cases e15 : k = 126
  · exact absurd e15 (hk126)
  rw [if_neg e15]
  by_cases e16 : k = 127
  · rw [if_pos e16]; exact hEO
  rw [if_neg e16]
  by_cases e17 : k = 128
  · exact absurd e17 (hk128)
  rw [if_neg e17]
  by_cases e18 : k = 129
  · exact absurd e18 (hk129)
  rw [if_neg e18]
  by_cases e19 : k = 130
  · rw [if_pos e19]; exact hLO
  rw [if_neg e19]
  by_cases e20 : k = 131
  · rw [if_pos e20]; exact hLV
  rw [if_neg e20]
  by_cases e21 : k = 132
  · rw [if_pos e21]; exact hPH
  rw [if_neg e21]
  by_cases e22 : k = 133
  · rw [if_pos e22]; exact hw (q.psEIc) (by omega)
  rw [if_neg e22]
  by_cases e23 : k = 134
  · rw [if_pos e23]; exact hw (q.numRJ) (by omega)
  rw [if_neg e23]
  by_cases e24 : k = 135
  · rw [if_pos e24]; exact hw (q.lvN) (by omega)
  rw [if_neg e24]
  by_cases e25 : k = 136
  · rw [if_pos e25]; exact hw (q.cZ) (by omega)
  rw [if_neg e25]
  by_cases e26 : k = 137
  · rw [if_pos e26]; exact hw (q.E0) (by omega)
  rw [if_neg e26]
  by_cases e27 : k = 138
  · rw [if_pos e27]; exact hw (q.idA) (by omega)
  rw [if_neg e27]
  by_cases e28 : k = 139
  · rw [if_pos e28]; exact hw (q.nlA) (by omega)
  rw [if_neg e28]
  by_cases e29 : k = 140
  · rw [if_pos e29]; exact hw (q.ibA) (by omega)
  rw [if_neg e29]
  by_cases e30 : k = 141
  · rw [if_pos e30]; exact hw (q.sbA) (by omega)
  rw [if_neg e30]
  by_cases e31 : k = 142
  · rw [if_pos e31]; exact hw (q.eiA) (by omega)
  rw [if_neg e31]
  by_cases e32 : k = 143
  · rw [if_pos e32]; exact hw (q.edA) (by omega)
  rw [if_neg e32]
  by_cases e33 : k = 144
  · rw [if_pos e33]; exact hw (q.oxA) (by omega)
  rw [if_neg e33]
  by_cases e34 : k = 145
  · rw [if_pos e34]; exact hw (q.stA) (by omega)
  rw [if_neg e34]
  by_cases e35 : k = 146
  · rw [if_pos e35]; exact hw (q.stLen) (by omega)
  rw [if_neg e35]
  by_cases e36 : k = 147
  · rw [if_pos e36]; exact hw (q.phA) (by omega)
  rw [if_neg e36]
  by_cases e37 : k = 96
  · rw [if_pos e37]; exact hEO
  rw [if_neg e37]
  by_cases e38 : k = 97
  · rw [if_pos e38]; exact hw (q.numR + 1) (by omega)
  rw [if_neg e38]
  by_cases e39 : k = 98
  · rw [if_pos e39]; exact hw (q.psEIc) (by omega)
  rw [if_neg e39]
  by_cases e40 : k = 99
  · rw [if_pos e40]; exact hw (q.cZ + 1) (by omega)
  rw [if_neg e40]
  by_cases e41 : k = 100
  · rw [if_pos e41]; exact hw (q.numRJ + 3) (by omega)
  rw [if_neg e41]
  by_cases e42 : k = 101
  · rw [if_pos e42]; exact hw (q.lvN) (by omega)
  rw [if_neg e42]
  by_cases e43 : k = 148
  · rw [if_pos e43]; exact hw (q.loA) (by omega)
  rw [if_neg e43]
  by_cases e44 : k = 149
  · rw [if_pos e44]; exact hw (q.lvA) (by omega)
  rw [if_neg e44]
  by_cases e45 : k = 150
  · rw [if_pos e45]; exact hw (q.sigA) (by omega)
  rw [if_neg e45]
  by_cases e46 : k = 60
  · rw [if_pos e46]; exact hw (q.nGc) (by omega)
  rw [if_neg e46]
  by_cases e47 : k = 61
  · rw [if_pos e47]; exact hw (q.Cr) (by omega)
  rw [if_neg e47]
  by_cases e48 : k = 62
  · rw [if_pos e48]; exact hw (q.Cj) (by omega)
  rw [if_neg e48]
  by_cases e49 : k = 63
  · rw [if_pos e49]; exact hw (q.OJ) (by omega)
  rw [if_neg e49]
  by_cases e50 : k = 64
  · rw [if_pos e50]; exact hw (q.sbA) (by omega)
  rw [if_neg e50]
  by_cases e51 : k = 65
  · rw [if_pos e51]; exact hw (q.JOF) (by omega)
  rw [if_neg e51]
  by_cases e52 : k = 66
  · rw [if_pos e52]; exact hw (q.sigA) (by omega)
  rw [if_neg e52]
  by_cases e53 : k = 69
  · exact absurd e53 (hk69)
  rw [if_neg e53]
  by_cases e54 : k = 70
  · rw [if_pos e54]; exact hw (q.numJ) (by omega)
  rw [if_neg e54]
  by_cases e55 : k = 71
  · exact absurd e55 (hk71)
  rw [if_neg e55]
  by_cases e56 : k = 72
  · exact absurd e56 (hk72)
  rw [if_neg e56]
  by_cases e57 : k = 73
  · rw [if_pos e57]; exact hPH
  rw [if_neg e57]
  by_cases e58 : k = 74
  · rw [if_pos e58]; exact hLO
  rw [if_neg e58]
  by_cases e59 : k = 75
  · rw [if_pos e59]; exact hLV
  rw [if_neg e59]
  by_cases e60 : k = 76
  · rw [if_pos e60]; exact hw (q.cZ) (by omega)
  rw [if_neg e60]
  by_cases e61 : k = 77
  · rw [if_pos e61]; exact hw (q.numRJ + 1) (by omega)
  rw [if_neg e61]
  by_cases e62 : k = 78
  · rw [if_pos e62]; exact hw (q.lvN) (by omega)
  rw [if_neg e62]
  by_cases e63 : k = 79
  · rw [if_pos e63]; exact hDD
  rw [if_neg e63]
  by_cases e64 : k = 80
  · rw [if_pos e64]; exact hw (q.nIc) (by omega)
  rw [if_neg e64]
  by_cases e65 : k = 81
  · rw [if_pos e65]; exact hw (q.VOF) (by omega)
  rw [if_neg e65]
  by_cases e66 : k = 82
  · rw [if_pos e66]; exact hw (q.RCL) (by omega)
  rw [if_neg e66]
  by_cases e67 : k = 83
  · rw [if_pos e67]; exact hw (q.phA) (by omega)
  rw [if_neg e67]
  exact ⟨le_rfl, by linarith⟩

theorem sr2lnkrtTuAsASMP_hbU {lim : Limits} {PB Y : ℕ} {q : Sr2lnkrtTuAsTDQTIn} {u : Sr2lnkrtTuAsTDQUIn}
    (hw : ∀ x : ℕ, x ≤ PB + 250 * Y → 0 ≤ (x : ℤ) ∧ (x : ℤ) + 16 ≤ lim.word) (h16 : (16 : ℤ) ≤ lim.word) (hY : 1 ≤ Y)
    (A : Sr2lnkrtTuAsASMPAd q u Y) (B : Sr2lnkrtTuAsASMPQB q u PB Y) :
    ∀ k, 0 ≤ sr2lnkrtTuAsTDQUVals u k ∧ sr2lnkrtTuAsTDQUVals u k + 16 ≤ lim.word := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25⟩ := A
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30⟩ := B
  intro k
  unfold sr2lnkrtTuAsTDQUVals
  by_cases e0 : k = 6
  · rw [if_pos e0]; exact hw (u.nTg) (by omega)
  rw [if_neg e0]
  by_cases e1 : k = 12
  · rw [if_pos e1]; exact hw (u.nI) (by omega)
  rw [if_neg e1]
  by_cases e2 : k = 26
  · rw [if_pos e2]; exact hw (u.nT) (by omega)
  rw [if_neg e2]
  by_cases e3 : k = 27
  · rw [if_pos e3]; exact hw (u.nE) (by omega)
  rw [if_neg e3]
  by_cases e4 : k = 66
  · rw [if_pos e4]; exact hw (u.sigA) (by omega)
  rw [if_neg e4]
  by_cases e5 : k = 140
  · rw [if_pos e5]; exact hw (u.ibA) (by omega)
  rw [if_neg e5]
  by_cases e6 : k = 151
  · rw [if_pos e6]; exact hw (u.FiIB) (by omega)
  rw [if_neg e6]
  by_cases e7 : k = 152
  · rw [if_pos e7]; exact hw (u.ttA) (by omega)
  rw [if_neg e7]
  by_cases e8 : k = 153
  · rw [if_pos e8]; exact hw (u.itmA) (by omega)
  rw [if_neg e8]
  by_cases e9 : k = 102
  · rw [if_pos e9]; exact hw (u.egA) (by omega)
  rw [if_neg e9]
  by_cases e10 : k = 103
  · rw [if_pos e10]; exact hw (u.erA) (by omega)
  rw [if_neg e10]
  by_cases e11 : k = 104
  · rw [if_pos e11]; exact hw (u.enA) (by omega)
  rw [if_neg e11]
  by_cases e12 : k = 105
  · rw [if_pos e12]; exact hw (u.ecA) (by omega)
  rw [if_neg e12]
  by_cases e13 : k = 155
  · rw [if_pos e13]; exact hw (u.hdSrA) (by omega)
  rw [if_neg e13]
  by_cases e14 : k = 106
  · rw [if_pos e14]; exact hw (u.srA) (by omega)
  rw [if_neg e14]
  by_cases e15 : k = 157
  · rw [if_pos e15]; exact hw (u.wsA) (by omega)
  rw [if_neg e15]
  by_cases e16 : k = 158
  · rw [if_pos e16]; exact hw (u.hdEtA) (by omega)
  rw [if_neg e16]
  by_cases e17 : k = 159
  · rw [if_pos e17]; exact hw (u.etA) (by omega)
  rw [if_neg e17]
  by_cases e18 : k = 160
  · rw [if_pos e18]; exact hw (u.hdGsA) (by omega)
  rw [if_neg e18]
  by_cases e19 : k = 108
  · rw [if_pos e19]; exact hw (u.gsA) (by omega)
  rw [if_neg e19]
  by_cases e20 : k = 107
  · rw [if_pos e20]; exact hw (u.rzA) (by omega)
  rw [if_neg e20]
  by_cases e21 : k = 92
  · rw [if_pos e21]; exact hw (u.lamB) (by omega)
  rw [if_neg e21]
  exact ⟨le_rfl, by linarith⟩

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
`Sr2lnkrtTuAsASMPAdOut` = `Pro` fields `hwL hwE hwnE hwC hwT' hspO hwT0 hwT1 hwT2 hwD hnGq0 hW3 hs1 hs2 hwu hnGu hsu hwau hibu hwWc hbNW hbIW hbJ hbCh
hbX p1..p6` (verbatim), from named atom hypotheses (all `<= Y` or `<= PB`), `Need.Ok`, `WP4d_word_of` (products) and `_addr` (addresses).
-/

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

namespace APSPResearch.Modular.SharedRows

open Light

structure Sr2lnkrtTuAsASMPAdOut (lim : Limits) (B0 : ℕ) (z : Sr2lnkrtTuSz) (Wc EDG nE CLS nT TUP N : ℕ)
    (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn) : Prop where
  hwL : (sr2lnkrtTuLayEnd B0 z : ℤ) ≤ lim.word
  hw1' : (1 : ℤ) ≤ lim.word
  hwE : (EDG : ℤ) ≤ lim.word
  hwnE : (nE : ℤ) ≤ lim.word
  hwC : (CLS : ℤ) ≤ lim.word
  hwT' : (nT : ℤ) ≤ lim.word
  hspO : sr2lnkrtTuLayOJ B0 z + z.nT < lim.space
  hwT0 : (q.sigA : ℤ) ≤ lim.word
  hwT1 : ((q.EO + q.numR : ℕ) : ℤ) ≤ lim.word
  hwT2 : ((q.LO + q.numRJ : ℕ) : ℤ) ≤ lim.word
  hwD : (q.DD : ℤ) ≤ lim.word
  hnGq0 : (q.nGc : ℤ) ≤ lim.word
  hW3 : ((3 * q.Wc : ℕ) : ℤ) ≤ lim.word
  hnI : (q.numJ : ℤ) + 1 ≤ lim.word
  hs1 : q.EO + q.numR < lim.space
  hs2 : q.LO + q.numRJ < lim.space
  hwu : ((u.rzA + (u.nI * u.nE + 1) : ℕ) : ℤ) ≤ lim.word
  hnGu : (u.nGc : ℤ) ≤ lim.word
  hsu : u.ibA + u.nT < lim.space
  hwau : ((u.ibA + u.nT : ℕ) : ℤ) ≤ lim.word
  hibu : u.ibA + u.nT ≤ u.sigA
  hbCh : ((sr2lnkrtTuChAE B0 z : ℕ) : ℤ) ≤ lim.word
  hbIW : ((z.nI * z.totW : ℕ) : ℤ) ≤ lim.word
  hbJ : (z.totJ : ℤ) ≤ lim.word
  hwWc : (Wc : ℤ) ≤ lim.word
  hbNW : ((z.nW * Wc : ℕ) : ℤ) + 16 ≤ lim.word
  hbX : (EDG : ℤ) + 16 ≤ lim.word ∧ (nE : ℤ) + 16 ≤ lim.word ∧ (CLS : ℤ) + 16 ≤ lim.word ∧ (nT : ℤ) + 16 ≤ lim.word ∧
    (TUP : ℤ) + 16 ≤ lim.word ∧ (N : ℤ) + 16 ≤ lim.word
  p1 : ((q.nGc * q.nT : ℕ) : ℤ) ≤ lim.word
  p2 : ((8 * q.nT : ℕ) : ℤ) ≤ lim.word
  p3 : ((4 * u.FiIB : ℕ) : ℤ) ≤ lim.word
  p4 : ((8 * q.nE : ℕ) : ℤ) ≤ lim.word
  p5 : ((9 * q.nE : ℕ) : ℤ) ≤ lim.word
  p6 : ((q.nI * q.nE + 1 : ℕ) : ℤ) ≤ lim.word

theorem sr2lnkrtTuAsASMP_ib_le_sig (q : Sr2lnkrtTuAsTDQTIn) : q.ibA + q.nT + 1 ≤ q.sigA := by
  unfold Sr2lnkrtTuAsTDQTIn.sigA Sr2lnkrtTuAsTDQTIn.lvA Sr2lnkrtTuAsTDQTIn.loA Sr2lnkrtTuAsTDQTIn.phA
    Sr2lnkrtTuAsTDQTIn.stA Sr2lnkrtTuAsTDQTIn.oxA Sr2lnkrtTuAsTDQTIn.edA Sr2lnkrtTuAsTDQTIn.eiA Sr2lnkrtTuAsTDQTIn.sbA
  omega

theorem sr2lnkrtTuAsASMP_adOut {needE : List ℕ → Need} {s k sY kY Y PB np dp : ℕ} {ps : List ℕ} {lim : Limits}
    {B0 Wc EDG nE CLS nT TUP N nB : ℕ} {z : Sr2lnkrtTuSz} {q : Sr2lnkrtTuAsTDQTIn} {u : Sr2lnkrtTuAsTDQUIn}
    (hok : (sr2lnkrtTuAsWP4Need needE s k ps).Ok lim (PB + np) dp) (hYp : Y ≤ polyBound sY kY ps)
    (hs : sY * 3 + 10 ≤ s) (hkk : kY * 3 ≤ k) (hY : 1 ≤ Y)
    (A : Sr2lnkrtTuAsASMPAd q u Y) (B : Sr2lnkrtTuAsASMPQB q u PB Y)
    -- ties
    (hqT : q.nT = z.nT) (hqE : q.nE = z.nE) (hzE : z.nE = nE) (hzT : z.nT = nT) (hz3 : z.nW = 3 * nB) (hqW : q.Wc = Wc)
    (huT : u.nT = q.nT) (huE : u.nE = q.nE) (huG : u.nGc = q.nGc) (huI : u.nI = q.nI) (huF : u.FiIB ≤ Y)
    -- named atoms
    (hOJ : q.OJ = sr2lnkrtTuLayOJ B0 z) (hnBY : nB ≤ Y) (hnGuY : u.nGc ≤ Y)
    (hGT : q.nGc * q.nT ≤ Y) (hIE : q.nI * q.nE ≤ Y) (hIW : z.nI * z.totW ≤ Y) (hJ : z.totJ ≤ Y)
    -- addresses below PB
    (hLay : sr2lnkrtTuLayEnd B0 z ≤ PB) (hCh : sr2lnkrtTuChAE B0 z ≤ PB) (hEDG : EDG ≤ PB) (hCLS : CLS ≤ PB)
    (hTUP : TUP ≤ PB) (hNY : N ≤ Y) (hEO : q.EO + q.numR ≤ PB) (hLO : q.LO + q.numRJ ≤ PB) (hOJle : sr2lnkrtTuLayOJ B0 z ≤ PB) :
    Sr2lnkrtTuAsASMPAdOut lim B0 z Wc EDG nE CLS nT TUP N q u := by
  have ad : ∀ {x : ℕ}, x ≤ PB + 500 * Y → ((x : ℤ) + 16 ≤ lim.word) ∧ x < lim.space := fun {x} hx =>
    sr2lnkrtTuAsASMP_addr hok hYp (by omega) (by omega) hY hx
  have wd : ∀ {x : ℕ}, x ≤ PB + 500 * Y → (x : ℤ) ≤ lim.word := fun {x} hx => by
    have := (ad hx).1; omega
  have G0 := sr2lnkrtTuAsASMP_G0 hok (by omega : 7 ≤ s)
  have j1 : ∀ {v c : ℕ}, v ≤ c * Y ^ 1 → c ≤ 2 ^ 7 → (v : ℤ) ≤ lim.word := fun hv hc =>
    sr2lnkrtTuAsWP4d_word_of (j := 1) (b := 7) hok hv hc hYp (by omega) (by omega)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25⟩ := A
  have hDD : (q.DD : ℤ) ≤ lim.word := by
    refine sr2lnkrtTuAsWP4d_word_of (c := 3) (j := 2) (b := 2) (Y := Y) hok ?_ (by norm_num) hYp (by omega) (by omega)
    unfold Sr2lnkrtTuAsTDQTIn.DD
    calc 3 * q.Wc * q.Kc ≤ 3 * Y * Y := Nat.mul_le_mul (Nat.mul_le_mul le_rfl a15) a10
      _ = 3 * Y ^ 2 := by ring
  have hNW : ((z.nW * Wc : ℕ) : ℤ) + 16 ≤ lim.word := by
    have : ((z.nW * Wc + 16 : ℕ) : ℤ) ≤ lim.word := by
      refine sr2lnkrtTuAsWP4d_word_of (c := 19) (j := 2) (b := 5) (Y := Y) hok ?_ (by norm_num) hYp (by omega) (by omega)
      have hW : Wc ≤ Y := hqW ▸ a15
      have : 3 * nB * Wc ≤ 3 * Y * Y := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hnBY) hW
      have h2 : Y ≤ Y ^ 2 := by nlinarith
      rw [hz3]; nlinarith
    push_cast at this; exact this
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30⟩ := B
  have hnE' : nE ≤ Y := by rw [← hzE, ← hqE]; exact a2
  have hnT' : nT ≤ Y := by rw [← hzT, ← hqT]; exact a1
  have hibs := sr2lnkrtTuAsASMP_ib_le_sig q
  exact
    { hwL := wd (by omega)
      hw1' := G0.hw1
      hwE := wd (by omega)
      hwnE := wd (by omega)
      hwC := wd (by omega)
      hwT' := wd (by omega)
      hspO := (ad (x := sr2lnkrtTuLayOJ B0 z + z.nT) (by omega)).2
      hwT0 := wd (by omega)
      hwT1 := wd (by omega)
      hwT2 := wd (by omega)
      hwD := hDD
      hnGq0 := j1 (c := 1) (by simpa using a16) (by norm_num)
      hW3 := j1 (c := 3) (by have : q.Wc ≤ Y := a15; simp only [pow_one]; omega) (by norm_num)
      hnI := by have := wd (x := q.numJ + 1) (by omega); exact_mod_cast this
      hs1 := (ad (by omega)).2
      hs2 := (ad (by omega)).2
      hwu := wd (by rw [huI, huE]; omega)
      hnGu := j1 (c := 1) (by simpa using hnGuY) (by norm_num)
      hsu := (ad (x := u.ibA + u.nT) (by omega)).2
      hwau := wd (by omega)
      hibu := by omega
      hbCh := wd (by omega)
      hbIW := wd (by omega)
      hbJ := wd (by omega)
      hwWc := j1 (c := 1) (by simpa using (hqW ▸ a15 : Wc ≤ Y)) (by norm_num)
      hbNW := hNW
      hbX := ⟨(ad (by omega)).1, (ad (by omega)).1, (ad (by omega)).1, (ad (by omega)).1, (ad (by omega)).1, (ad (by omega)).1⟩
      p1 := wd (by omega)
      p2 := wd (by omega)
      p3 := wd (by omega)
      p4 := wd (by omega)
      p5 := wd (by omega)
      p6 := wd (by omega) }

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


set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

namespace APSPResearch.Modular.SharedRows

open Light

/-- Every layout address is at most `LayEnd`. -/
theorem sr2lnkrtTuAsASMP_lay_le (B0 : ℕ) (z : Sr2lnkrtTuSz) :
    B0 ≤ sr2lnkrtTuLayEnd B0 z ∧ sr2lnkrtTuLayOW B0 ≤ sr2lnkrtTuLayEnd B0 z ∧ sr2lnkrtTuLayON B0 z ≤ sr2lnkrtTuLayEnd B0 z ∧
    sr2lnkrtTuLayOJ B0 z ≤ sr2lnkrtTuLayEnd B0 z ∧ sr2lnkrtTuLayREP B0 z ≤ sr2lnkrtTuLayEnd B0 z ∧
    sr2lnkrtTuLayCx B0 z ≤ sr2lnkrtTuLayEnd B0 z ∧ sr2lnkrtTuLayCk B0 z ≤ sr2lnkrtTuLayEnd B0 z ∧
    sr2lnkrtTuLayCb B0 z ≤ sr2lnkrtTuLayEnd B0 z ∧ sr2lnkrtTuLayCl B0 z ≤ sr2lnkrtTuLayEnd B0 z ∧
    sr2lnkrtTuLayCd B0 z ≤ sr2lnkrtTuLayEnd B0 z ∧ sr2lnkrtTuLayCk1 B0 z ≤ sr2lnkrtTuLayEnd B0 z ∧
    sr2lnkrtTuLayDWE B0 z ≤ sr2lnkrtTuLayEnd B0 z ∧ sr2lnkrtTuLayWB B0 z ≤ sr2lnkrtTuLayEnd B0 z ∧
    sr2lnkrtTuLayNB B0 z ≤ sr2lnkrtTuLayEnd B0 z ∧ sr2lnkrtTuLayMKT B0 z ≤ sr2lnkrtTuLayEnd B0 z ∧
    sr2lnkrtTuLayMKX B0 z ≤ sr2lnkrtTuLayEnd B0 z ∧ sr2lnkrtTuLayRCL B0 z ≤ sr2lnkrtTuLayEnd B0 z ∧
    sr2lnkrtTuLayVOF B0 z ≤ sr2lnkrtTuLayEnd B0 z ∧ sr2lnkrtTuLayINV B0 z ≤ sr2lnkrtTuLayEnd B0 z ∧
    sr2lnkrtTuLayJOF B0 z ≤ sr2lnkrtTuLayEnd B0 z := by
  have f20 : sr2lnkrtTuLayJOF B0 z ≤ sr2lnkrtTuLayEnd B0 z := Nat.le_add_right _ _
  have f19 : sr2lnkrtTuLayINV B0 z ≤ sr2lnkrtTuLayEnd B0 z := (Nat.le_add_right _ _).trans f20
  have f18 : sr2lnkrtTuLayVOF B0 z ≤ sr2lnkrtTuLayEnd B0 z := (Nat.le_add_right _ _).trans f19
  have f17 : sr2lnkrtTuLayRCL B0 z ≤ sr2lnkrtTuLayEnd B0 z := (Nat.le_add_right _ _).trans f18
  have f16 : sr2lnkrtTuLayMKX B0 z ≤ sr2lnkrtTuLayEnd B0 z := (Nat.le_add_right _ _).trans f17
  have f15 : sr2lnkrtTuLayMKT B0 z ≤ sr2lnkrtTuLayEnd B0 z := (Nat.le_add_right _ _).trans f16
  have f14 : sr2lnkrtTuLayNB B0 z ≤ sr2lnkrtTuLayEnd B0 z := (Nat.le_add_right _ _).trans f15
  have f13 : sr2lnkrtTuLayWB B0 z ≤ sr2lnkrtTuLayEnd B0 z := (Nat.le_add_right _ _).trans f14
  have f12 : sr2lnkrtTuLayDWE B0 z ≤ sr2lnkrtTuLayEnd B0 z :=
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans f13
  have f11 : sr2lnkrtTuLayCk1 B0 z ≤ sr2lnkrtTuLayEnd B0 z := (Nat.le_add_right _ _).trans f12
  have f10 : sr2lnkrtTuLayCd B0 z ≤ sr2lnkrtTuLayEnd B0 z := (Nat.le_add_right _ _).trans f11
  have f9 : sr2lnkrtTuLayCl B0 z ≤ sr2lnkrtTuLayEnd B0 z := (Nat.le_add_right _ _).trans f10
  have f8 : sr2lnkrtTuLayCb B0 z ≤ sr2lnkrtTuLayEnd B0 z := (Nat.le_add_right _ _).trans f9
  have f7 : sr2lnkrtTuLayCk B0 z ≤ sr2lnkrtTuLayEnd B0 z := (Nat.le_add_right _ _).trans f8
  have f6 : sr2lnkrtTuLayCx B0 z ≤ sr2lnkrtTuLayEnd B0 z := (Nat.le_add_right _ _).trans f7
  have f5 : sr2lnkrtTuLayREP B0 z ≤ sr2lnkrtTuLayEnd B0 z := (Nat.le_add_right _ _).trans f6
  have f4 : sr2lnkrtTuLayOJ B0 z ≤ sr2lnkrtTuLayEnd B0 z := (Nat.le_add_right _ _).trans f5
  have f3 : sr2lnkrtTuLayON B0 z ≤ sr2lnkrtTuLayEnd B0 z := (Nat.le_add_right _ _).trans f4
  have f2 : sr2lnkrtTuLayOW B0 ≤ sr2lnkrtTuLayEnd B0 z := (Nat.le_add_right _ _).trans f3
  have f1 : B0 ≤ sr2lnkrtTuLayEnd B0 z := (Nat.le_add_right (sr2lnkrtTuLayH B0) _).trans f2
  exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20⟩

/-- The `z`-with-zero-totals layout ends below the real one. -/
theorem sr2lnkrtTuAsASMP_lay0_le (B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuLayEnd B0 (sr2lnkrtTuAsTP13z0 z) ≤ sr2lnkrtTuLayEnd B0 z := by
  unfold sr2lnkrtTuAsTP13z0 sr2lnkrtTuLayEnd sr2lnkrtTuLayJOF sr2lnkrtTuLayINV sr2lnkrtTuLayVOF sr2lnkrtTuLayRCL
    sr2lnkrtTuLayMKX sr2lnkrtTuLayMKT sr2lnkrtTuLayNB sr2lnkrtTuLayWB sr2lnkrtTuLayDWE sr2lnkrtTuLayCk1
    sr2lnkrtTuLayCd sr2lnkrtTuLayCl sr2lnkrtTuLayCb sr2lnkrtTuLayCk sr2lnkrtTuLayCx sr2lnkrtTuLayREP
    sr2lnkrtTuLayOJ sr2lnkrtTuLayON sr2lnkrtTuLayOW sr2lnkrtTuLayH
  simp only [Nat.mul_zero, Nat.add_zero]
  generalize z.nE * z.nW = a
  generalize z.nW * z.totW = b
  generalize z.nW * z.totN = c
  generalize z.nI * z.totW = d
  omega


/-- `hbEx` (weakened shape: slots 13, 14, 16, 17 excluded). `hw` bounds every address `<= PB + 500 Y`;
the scalar slots come from `hsc`. -/
theorem sr2lnkrtTuAsASMP_hbEx {lim : Limits} {PB Y N nE EDG CLS nI nP pO : ℕ} {q : Sr2lnkrtTuAsTDQTIn}
    {u : Sr2lnkrtTuAsTDQUIn}
    (hw : ∀ x : ℕ, x ≤ PB + 500 * Y → (x : ℤ) + 16 ≤ lim.word)
    (A : Sr2lnkrtTuAsASMPAd q u Y) (B : Sr2lnkrtTuAsASMPQB q u PB Y) (hY : 1 ≤ Y)
    (hN : N ≤ Y) (hnE : nE ≤ Y) (hEDG : EDG ≤ PB) (hCLS : CLS ≤ PB) (hnI : nI ≤ Y) (hnP : nP ≤ Y)
    (hOJ : q.OJ ≤ PB) (hJOF : q.JOF ≤ PB) (hVOF : q.VOF ≤ PB) (hRCL : q.RCL ≤ PB) (hEnd : q.End ≤ PB)
    (hEO : q.EO + q.numR ≤ PB) (hPH : q.PH ≤ PB) (hLO : q.LO ≤ PB) (hLV : q.LV ≤ PB)
    (hDD : q.DD ≤ PB + 500 * Y) (hnJ : q.numJ ≤ Y) (hcZ : q.cZ ≤ Y) (hRJ : q.numRJ ≤ Y) (hR : q.numR ≤ Y)
    (hnGc : q.nGc ≤ Y) :
    ∀ i, i ≠ 13 → i ≠ 14 → i ≠ 16 → i ≠ 17 →
      ((sr2lnkrtTuAsTDQEx N nE EDG CLS nI nP pO q u i : ℕ) : ℤ) + 16 ≤ lim.word := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25⟩ := A
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30⟩ := B
  intro i h13 h14 h16 h17
  unfold sr2lnkrtTuAsTDQEx
  by_cases c0 : i = 0
  · rw [if_pos c0]; exact hw _ (by omega)
  rw [if_neg c0]
  by_cases c1 : i = 1
  · rw [if_pos c1]; exact hw _ (by omega)
  rw [if_neg c1]
  by_cases c2 : i = 2
  · rw [if_pos c2]; exact hw _ (by omega)
  rw [if_neg c2]
  by_cases c3 : i = 3
  · rw [if_pos c3]; exact hw _ (by omega)
  rw [if_neg c3]
  by_cases c4 : i = 4
  · rw [if_pos c4]; exact hw _ (by omega)
  rw [if_neg c4]
  by_cases c5 : i = 13
  · exact absurd c5 h13
  rw [if_neg c5]
  by_cases c6 : i = 29
  · rw [if_pos c6]; exact hw _ (by omega)
  rw [if_neg c6]
  by_cases c7 : i = 5
  · rw [if_pos c7]; exact hw _ (by omega)
  rw [if_neg c7]
  by_cases c8 : i = 6
  · rw [if_pos c8]; exact hw _ (by omega)
  rw [if_neg c8]
  by_cases c9 : i = 7
  · rw [if_pos c9]; exact hw _ (by omega)
  rw [if_neg c9]
  by_cases c10 : i = 8
  · rw [if_pos c10]; exact hw _ (by omega)
  rw [if_neg c10]
  by_cases c11 : i = 9
  · rw [if_pos c11]; exact hw _ (by omega)
  rw [if_neg c11]
  by_cases c12 : i = 10
  · rw [if_pos c12]; exact hw _ (by omega)
  rw [if_neg c12]
  by_cases c13 : i = 11
  · rw [if_pos c13]; exact hw _ (by omega)
  rw [if_neg c13]
  by_cases c14 : i = 14
  · exact absurd c14 h14
  rw [if_neg c14]
  by_cases c15 : i = 15
  · rw [if_pos c15]; exact hw _ (by omega)
  rw [if_neg c15]
  by_cases c16 : i = 16
  · exact absurd c16 h16
  rw [if_neg c16]
  by_cases c17 : i = 17
  · exact absurd c17 h17
  rw [if_neg c17]
  by_cases c18 : i = 18
  · rw [if_pos c18]; exact hw _ (by omega)
  rw [if_neg c18]
  by_cases c19 : i = 19
  · rw [if_pos c19]; exact hw _ (by omega)
  rw [if_neg c19]
  by_cases c20 : i = 20
  · rw [if_pos c20]; exact hw _ (by omega)
  rw [if_neg c20]
  by_cases c21 : i = 21
  · rw [if_pos c21]; exact hw _ (by omega)
  rw [if_neg c21]
  by_cases c22 : i = 22
  · rw [if_pos c22]; exact hw _ (by omega)
  rw [if_neg c22]
  by_cases c23 : i = 23
  · rw [if_pos c23]; exact hw _ (by omega)
  rw [if_neg c23]
  by_cases c24 : i = 24
  · rw [if_pos c24]; exact hw _ (by omega)
  rw [if_neg c24]
  by_cases c25 : i = 25
  · rw [if_pos c25]; exact hw _ (by omega)
  rw [if_neg c25]
  by_cases c26 : i = 26
  · rw [if_pos c26]; exact hw _ (by omega)
  rw [if_neg c26]
  by_cases c27 : i = 27
  · rw [if_pos c27]; exact hw _ (by omega)
  rw [if_neg c27]
  by_cases c28 : i = 28
  · rw [if_pos c28]; exact hw _ (by omega)
  rw [if_neg c28]
  by_cases c29 : i = 41
  · rw [if_pos c29]; exact hw _ (by omega)
  rw [if_neg c29]
  by_cases c30 : i = 42
  · rw [if_pos c30]; exact hw _ (by omega)
  rw [if_neg c30]
  by_cases c31 : i = 43
  · rw [if_pos c31]; exact hw _ (by omega)
  rw [if_neg c31]
  by_cases c32 : i = 44
  · rw [if_pos c32]; exact hw _ (by omega)
  rw [if_neg c32]
  by_cases c33 : i = 45
  · rw [if_pos c33]; exact hw _ (by omega)
  rw [if_neg c33]
  by_cases c34 : i = 46
  · rw [if_pos c34]; exact hw _ (by omega)
  rw [if_neg c34]
  by_cases c35 : i = 37
  · rw [if_pos c35]; exact hw _ (by omega)
  rw [if_neg c35]
  by_cases c36 : i = 47
  · rw [if_pos c36]; exact hw _ (by omega)
  rw [if_neg c36]
  by_cases c37 : i = 48
  · rw [if_pos c37]; exact hw _ (by omega)
  rw [if_neg c37]
  by_cases c38 : i = 49
  · rw [if_pos c38]; exact hw _ (by omega)
  rw [if_neg c38]
  by_cases c39 : i = 50
  · rw [if_pos c39]; exact hw _ (by omega)
  rw [if_neg c39]
  by_cases c40 : i = 51
  · rw [if_pos c40]; exact hw _ (by omega)
  rw [if_neg c40]
  by_cases c41 : i = 52
  · rw [if_pos c41]; exact hw _ (by omega)
  rw [if_neg c41]
  by_cases c42 : i = 53
  · rw [if_pos c42]; exact hw _ (by omega)
  rw [if_neg c42]
  exact hw 0 (by omega)


/-- `hpO`: `pO = np0 - 1` is a word when `np0 <= s` (WP4ea's `s` now includes `L.np`). -/
theorem sr2lnkrtTuAsASMP_hpO {needE : List ℕ → Need} {s k A dp np0 : ℕ} {ps : List ℕ} {lim : Limits}
    (hok : (sr2lnkrtTuAsWP4Need needE s k ps).Ok lim A dp) (hnp : np0 ≤ s) : ((np0 - 1 : ℕ) : ℤ) ≤ lim.word := by
  have h1 := (sr2lnkrtTuAsWP4_ok_own hok).1
  have h2 := sr2lnkrtTuAsWP4_pb_ge s k ps
  have h3 : s < 2 ^ s := Nat.lt_two_pow_self
  have : ((np0 - 1 : ℕ) : ℤ) ≤ (polyBound s k ps : ℤ) := by exact_mod_cast (by omega : np0 - 1 ≤ polyBound s k ps)
  exact this.trans h1

/-- Layer-e bundle: the weakened `hbT`/`hbEx`/`hpO` shapes of `Pro`. -/
structure Sr2lnkrtTuAsASMPLists (lim : Limits) (N nE EDG CLS nI nP pO : ℕ) (q : Sr2lnkrtTuAsTDQTIn)
    (u : Sr2lnkrtTuAsTDQUIn) : Prop where
  hbEx : ∀ i, i ≠ 13 → i ≠ 14 → i ≠ 16 → i ≠ 17 →
    ((sr2lnkrtTuAsTDQEx N nE EDG CLS nI nP pO q u i : ℕ) : ℤ) + 16 ≤ lim.word
  hbT : ∀ k, k ≠ 126 → k ≠ 128 → k ≠ 129 → k ≠ 69 → k ≠ 71 → k ≠ 72 → 0 ≤ sr2lnkrtTuAsTDQTVals q k ∧ sr2lnkrtTuAsTDQTVals q k + 16 ≤ lim.word
  hbU : ∀ k, 0 ≤ sr2lnkrtTuAsTDQUVals u k ∧ sr2lnkrtTuAsTDQUVals u k + 16 ≤ lim.word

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
`Sr2lnkrtTuAsASMPOut` = scalar words, `G0`, `hDdiv`, address bundle, lists (`hbEx hbT hbU`), `hpO`, residuals.
-/

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

namespace APSPResearch.Modular.SharedRows

open Light

/-- The `hID`/`hbID` and layout residuals as ONE named input. -/
structure Sr2lnkrtTuAsASMPRes (lim : Limits) (ID nT ChAE EDG PB LayEnd LayWB ChAID : ℕ) : Prop where
  hbID : (ID : ℤ) + (5 * nT + 2) + 16 ≤ lim.word
  hChE : ChAE + 1 ≤ EDG
  hIDlay : ChAID + (5 * nT + 2) = LayWB
  hWBlay : LayWB ≤ LayEnd
  hLayPB : LayEnd ≤ PB

/-- The assembled output. -/
structure Sr2lnkrtTuAsASMPOut (lim : Limits) (PB np dp : ℕ) (t Kc nTg nF nB PA numJ nP : ℕ)
    (N nE EDG CLS nI pO : ℕ) (B0 Wc TUP : ℕ) (z : Sr2lnkrtTuSz) (q : Sr2lnkrtTuAsTDQTIn)
    (u : Sr2lnkrtTuAsTDQUIn) : Prop where
  sc : Sr2lnkrtTuAsASMPScOut lim t Kc nTg nF nB PA numJ nP
  g0 : Sr2lnkrtTuAsASMPG0 lim PB np dp
  hDdiv : 3 + sr2lnkrtTuAsTDPDivD ≤ sr2lnkrtTuAsWP3Dpv
  ad : Sr2lnkrtTuAsASMPAdOut lim B0 z Wc EDG nE CLS (z.nT) TUP N q u
  lists : Sr2lnkrtTuAsASMPLists lim N nE EDG CLS nI nP pO q u
  hpO : (pO : ℤ) ≤ lim.word


/-- Assembly. `hpO` takes `pO = np0 - 1` with `np0 <= s`; TS/EI/ED slots are exempt in `hbT`. -/
theorem sr2lnkrtTuAsASMP_out {needE : List ℕ → Need} {s k sY kY Y dp : ℕ} {ps : List ℕ} {lim : Limits}
    {PB np : ℕ} {t Kc nTg nF nB PA numJ nP N nE EDG CLS nI np0 B0 Wc TUP : ℕ}
    {z : Sr2lnkrtTuSz} {q : Sr2lnkrtTuAsTDQTIn} {u : Sr2lnkrtTuAsTDQUIn}
    (hok : (sr2lnkrtTuAsWP4Need needE s k ps).Ok lim (PB + np) dp) (hYp : Y ≤ polyBound sY kY ps)
    (hs3 : sY * 3 + 10 ≤ s) (hk3 : kY * 3 ≤ k) (hY : 1 ≤ Y)
    (Sc : Sr2lnkrtTuAsASMPSc t Kc nTg nF nB PA numJ nP Y) (hnp : np0 ≤ s)
    (A : Sr2lnkrtTuAsASMPAd q u Y) (B : Sr2lnkrtTuAsASMPQB q u PB Y)
    (hqT : q.nT = z.nT) (hqE : q.nE = z.nE) (hzE : z.nE = nE) (hzT : z.nT = z.nT) (hz3 : z.nW = 3 * nB)
    (hqW : q.Wc = Wc) (huT : u.nT = q.nT) (huE : u.nE = q.nE) (huG : u.nGc = q.nGc) (huI : u.nI = q.nI)
    (huF : u.FiIB ≤ Y) (hOJ : q.OJ = sr2lnkrtTuLayOJ B0 z) (hnBY : nB ≤ Y) (hnGuY : u.nGc ≤ Y)
    (hGT : q.nGc * q.nT ≤ Y) (hIE : q.nI * q.nE ≤ Y) (hIW : z.nI * z.totW ≤ Y) (hJ : z.totJ ≤ Y)
    (hLay : sr2lnkrtTuLayEnd B0 z ≤ PB) (hCh : sr2lnkrtTuChAE B0 z ≤ PB) (hEDG : EDG ≤ PB) (hCLS : CLS ≤ PB)
    (hTUP : TUP ≤ PB) (hNY : N ≤ Y) (hEO : q.EO + q.numR ≤ PB) (hLO : q.LO + q.numRJ ≤ PB)
    (hOJle : sr2lnkrtTuLayOJ B0 z ≤ PB) (hnE' : nE ≤ Y) (hnI : nI ≤ Y) (hnP : nP ≤ Y)
    (hJOF : q.JOF ≤ PB) (hVOF : q.VOF ≤ PB) (hRCL : q.RCL ≤ PB) (hEnd : q.End ≤ PB)
    (hPH : q.PH ≤ PB) (hLV : q.LV ≤ PB) (hLO' : q.LO ≤ PB) (hnJ : q.numJ ≤ Y) (hcZ : q.cZ ≤ Y)
    (hRJ : q.numRJ ≤ Y) (hR : q.numR ≤ Y) (hnGc : q.nGc ≤ Y) (hDDle : q.DD ≤ PB + 500 * Y)
    (hEO' : 0 ≤ (q.EO : ℤ) ∧ (q.EO : ℤ) + 16 ≤ lim.word)
    (hLOw : 0 ≤ (q.LO : ℤ) ∧ (q.LO : ℤ) + 16 ≤ lim.word) (hLVw : 0 ≤ (q.LV : ℤ) ∧ (q.LV : ℤ) + 16 ≤ lim.word)
    (hPHw : 0 ≤ (q.PH : ℤ) ∧ (q.PH : ℤ) + 16 ≤ lim.word) (hDDw : 0 ≤ (q.DD : ℤ) ∧ (q.DD : ℤ) + 16 ≤ lim.word)
    (hOJ' : q.OJ ≤ PB) :
    Sr2lnkrtTuAsASMPOut lim PB np dp t Kc nTg nF nB PA numJ nP N nE EDG CLS nI (np0 - 1) B0 Wc TUP z q u := by
  have ad : ∀ {x : ℕ}, x ≤ PB + 500 * Y → ((x : ℤ) + 16 ≤ lim.word) ∧ x < lim.space := fun {x} hx =>
    sr2lnkrtTuAsASMP_addr hok hYp (by omega) (by omega) hY hx
  have hw : ∀ x : ℕ, x ≤ PB + 500 * Y → (x : ℤ) + 16 ≤ lim.word := fun x hx => (ad hx).1
  have hw0 : ∀ x : ℕ, x ≤ PB + 250 * Y → 0 ≤ (x : ℤ) ∧ (x : ℤ) + 16 ≤ lim.word := fun x hx =>
    ⟨by positivity, hw x (by omega)⟩
  have h16 : (16 : ℤ) ≤ lim.word := by have := hw 0 (by omega); simpa using this
  have hAd := sr2lnkrtTuAsASMP_adOut (z := z) (nB := nB) hok hYp hs3 hk3 hY A B hqT hqE hzE hzT hz3 hqW huT huE huG huI
    huF hOJ hnBY hnGuY hGT hIE hIW hJ hLay hCh hEDG hCLS hTUP hNY hEO hLO hOJle
  exact
    { sc := sr2lnkrtTuAsASMP_sc hok hYp (by omega) (by omega) Sc
      g0 := sr2lnkrtTuAsASMP_G0 hok (by omega)
      hDdiv := sr2lnkrtTuAsASMP_hDdiv
      ad := hAd
      lists := ⟨sr2lnkrtTuAsASMP_hbEx hw A B hY hNY hnE' hEDG hCLS hnI hnP hOJ' hJOF hVOF hRCL hEnd hEO hPH hLO' hLV
                  hDDle hnJ hcZ hRJ hR hnGc,
                fun k h1 h2 h3 h4 h5 h6 => sr2lnkrtTuAsASMP_hbT hw0 h16 hY A B hEnd hOJ' hJOF hVOF hRCL hEO' hLOw hLVw hPHw hDDw k h1 h2 h3 h4 h5 h6,
                sr2lnkrtTuAsASMP_hbU hw0 h16 hY A B⟩
      hpO := sr2lnkrtTuAsASMP_hpO hok hnp }

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# FIN a: second assembly layer, TABLE and residual structure (`ModSr2LayNestedKindRamTuAsASMFa`)

Prefix `sr2lnkrtTuAsASMF`. Agent FIN, 2026-12-24. Target: `Sr2lnkrtTuAsASMFRes .. -> Sr2lnkrtTuAsASMEZRes ..` (theorem `sr2lnkrtTuAsASMF_res`, in later files
`ASMFb..` as the buckets stabilise: T6, Z (time) and BD are still being edited; no bucket file is edited here).

## TABLE of `Sr2lnkrtTuAsASMEZRes` (118 top-level fields = 102 data + 16 proofs; PR = `WP1cPro`, 144 fields)
Status key: **P** = produced by a proved bucket lemma from the run hypotheses (+ that bucket's own residual structure), **G** = assembler glue (a choice of data
plus an existing `rfl`/tie lemma; to be written in FIN), **R** = residual (a field of `Sr2lnkrtTuAsASMFRes`), **M** = MISMATCH (see below).

### EZRes top-level
* loader outputs, B0 (L: `ASML_B0`, via `ASML_main`): `loc μ1 CLS nE nT` and `hld` (P); `hnE0` (**R**: hypothesis `0 < nE`, derivable from `0 < card (sr2lcEdges ..)` and `Hdr.hE`/`Sr2lcEdgesLoc`; main states it as a run hypothesis).
* `Wc c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv ePV EDG TUP N B0 pFr pB pIB jFR jPOOL jPB K K2 K3 hb iE ne np cE dE sb numR' numJ' nPv'`:
  G (numerals `WP1c ne`, `WP1jFR`.., `WP1pFr hb`.., `iLog = nl`, `iDiv = nl+1`, `iPow = nl+2`, `pO := L.np - 1` (ASMGb `pO0`), `Dpv := WP3Dpv = 23`, `ePV := WP3E L nc`, `Scr := PB + np`, `P := PB`, `B0 := TUP+1+16 nT`;
  header values `t Kc nTg nF nB PA PV EDG TUP N` are the `Hdr` arguments of `ASML_B0`).
* `z q u h pl Q0d qf`: G (`z := PSz ..`, `q := TP17q ..`, `u := TP17u ..`, `h := TP17h ..`, `pl := NU5Pl` of ASMT5/T4; `qf` of ASMC (`Qf0`: needs ASMC `qfc`), `Q0d := Q0` of ASMR).
* `Mfr Mb Mt Mu Tfr Tb Tib FiIB doneIB`: P (S7: `ASMS7_B6`, `Mfr := WP1cMfrDef`, `Mb := ASMR1Mb`, `Mt := WP8Mt`, `Mu := WP8Mu`), times `Tfr Tb Tib` = parameters of `S7Res` (R, time bucket Z).
* `PB D E done0 Zb Λ ks dg Dm pS pG RECE numI w Lp1 Lp2 J1`: B11 (`ASMLData`) P for `D Zb done0 RECE E` (hE: `E+1 = EDG`, **M1**); `Λ ks dg Dm pS pG` from the NU9 data `WP5dSig` (G); `Lp1 Lp2` dummy lists (G); `J1` (G, ASMG `J1_eq`).
* `fin Tld Tfin`: `fin := TP6Fin (WP7Fl c (K+528) 4) (hb+78+TailSz) (WP7Js (K+528))` (G, ASMGb); `Tld` from `ASML_B0` (P); `Tfin` (E, `ASME_B9` `hT`) (P).
* `hp1 hp2` (`NU5_ties`) and `hJ1` (`WP1_hJ1`/`ASMG_J1_eq`): G (need `pl`).
* `mtIn` (P: S7 `ib`/`ASMC_hHolds`), `hDpv` (P/R: `ASMLData.hnpD` with the residual `Dpv <= polyBound S0 K0 ps`), `hd4` (P: `ASMPG0.hd4`), `hLoc0` (P: E `WP7b_loader`).
* `TL` (B8) : see below. `BE` (B9): P (`ASME_B9`; input record `ASMEIn`: residual). `BC TM habs hY1 cP cF Zc Y1 Q0 nU mE nSE nE2 mL nSL nI nT2 cR cJ` (B10): **R** (time bucket Z/BD, `tMkx` blocked).

### PR (`WP1cPro`, 144 fields)
* P-from-L (45): `hpd hpp hdiv hpow hlog` (`ASML_place`), `hjF hjO hjB hK hFK hOK hBK hK2 hK3 hjK2 hjK3 c0 hc4` (`ASML_num`), and the Hdr/B3 facts
  `h2 h3 h9 h11 h14 hpa hin hin0 hzS hzI hlE hlU hlN hFRv hPOv hPBv hE hC hT h1 hnF hnP hPA hEs hCs hEDs hCLSs` (`ASML_B0`.Hdr, `ASML_B3`).
* G (22) TP17 rfl ties of the choice `z q u h` (+ `WP2Qc` of `ASML_B0`'s `hq`): `hz1 hz2 hz3 hz7 hz8 hz9 hzg hqJ hqK hqG hqP hqI hqT hqE hqOJ hqJO hqV hqR hqEnd hu hhdef hB0`.
* P-from-P (62): `ASMP_out` (`ASMPOut`): `hwt hwK hwT hwF hwB hwA hnJ hnPw hW1 hW2 hw1 hw2 hw3`, G0 `hs hw0 hsp hsw hd hspP hScr h16 hw4 hw1'`, `hDdiv hD hG`, AdOut
  `hwL hwE hwnE hwC hwT' hspO hwT0 hwT1 hwT2 hwD hnGq0 hW3 hnI hs1 hs2 hwu hnGu hsu hwau hibu hbCh hbIW hbJ hwWc hbNW hbX p1..p6`, lists `hbEx hbT hbU`, `hpO`.
  Residual inputs of `ASMP_out` (atoms `<= Y` / `<= PB`, `Sc A B`, `hnp`, ties `hqT hqE ..`): **R**, struct `Sr2lnkrtTuAsASMFResP` (FINb).
* P-from-S7 (7): `hMfr hMb hMt hMu hIB hFr hB` (`ASMS7_B6`). From S3 (1): `hTie` (`ASMS3_hTie`).
**M2**.

### TL (B8) = `Sr2lnkrtTuNum` via `ASMT_B8`
Input record `Sr2lnkrtTuAsASMTRes` (155 fields; ASMT3 `_res` proves 59 from `Pg Sz Rs`), `WP5bOut` (32 prologue ties, `WP5b_ties`: G), atoms `ASMTAtoms` (9: R), decoder `Dd` (`ASMT2_Dd`; input `ASMT2Hyp`
(51: T6 proves the staged-word / mask-rule / hbit / bridges; rest R), `ASMT2Wb` (3, P), `ASMTWord` (P)). Residual groups (exact in `ASMT3a` docstring): TP17 ties, space budget (`hsub hS hE hlow hZsp C hEPB hHv hd hDW hdW hJB hSG hS4000`), SZ atoms `<= Zb`,
`hpIn hpOut` (**M3**), loader memory (`ASMT5` In/Res), edge words (`ASMT5Out`), depth `hDall` (`ASMDep_hDall`, constant), `hAr`.

## MISMATCHES (both exact statements)
* **M1 (E choice)**: `ASMLData.hE : E + 1 = EDG` and `ASMEIn.hEDG : E + 1 = EDG`, `hRECE : RECE = EDG` versus `ASMR0Rem.hE`/`ASMR1FrRes.hE`/`ASMCRes`: `E = sr2lnkrtTuChAE B0 z` (and TP14 `FrRes.hE`).
  Both hold only if `ChAE B0 z + 1 = EDG`; the P residual gives only `ASMPRes.hChE : ChAE B0 z + 1 ≤ EDG`, and `EDG = TUP + bnd c d - bnd cE dE` is far above the layout end. NEEDS A DECISION:
  weaken `FrRes.hE` to `ChAE B0 z ≤ E` (TP14j copy), or give the E/L bucket `E := ChAE B0 z` with `E + 1 ≤ EDG` (then `ASME_B9`'s `hEDG`/`sr2lnkrtTuAsWP7d_hER` need `E ≤ RECE` only).
* **M2 (missing producers)**: `hbL hbL0 hbA` (EZ PR) not in `ASMPOut`; `hID hCR hCJ` have no producer (`pl.ID = DWE + nE*nW`, `pl.CRa = pl.ID + nT + 1`, `pl.CJa = pl.ID + 3 nT + 1`).
* **M3**: `hpIn hpOut : <= Zb` are cell addresses (`ASMT4Res.hpInZ hpOutZ`); known open (WP5bc note).
* **M4**: `tMkx` (Z): `sr2lnkrtTuChAMkxT X Ttix = 2 (30 X + 35) + 500 + Ttix` with `X ~ N^E` not polylog; blocked on the user decision.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

namespace APSPResearch.Modular.SharedRows

open Light

/-- Residuals of buckets B2/B11 that no lemma produces (exact types of `ASML_B2`, `ASMPRes`). -/
structure Sr2lnkrtTuAsASMFResL {numR numJ nPv : ℕ} (h : Sr2lnkrtTuHv) (pl : Sr2lnkrtTuTLPl numR numJ nPv)
    (par : Sr2lnkrtTuAsWP1dPar) (B0 D E : ℕ) : Prop where
  /-- bucket S, `hlay.2` -/
  hAr : ∀ s ∈ sr2lnkrtTuTLSlots h pl, B0 + sr2lnkrtTuLayK ≤ s.1 ∧ s.1 + s.2 ≤ E
  /-- bucket P (`ASMDep_hDall`): constant depth of the 33 bodies -/
  hDall : ∀ sh ∈ sr2lnkrtTuAsWP1dShs par, ∀ e ∈ sr2lnkrtTuAsWP1dExprs sh, 3 + sr2lnkrexDep e ≤ D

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
# ASM EM a: E choice seam and missing producers (`ModSr2LayNestedKindRamTuAsASMEMa`)

Prefix `sr2lnkrtTuAsASMEM`. Agent EM, 2026-12-24.

## TASK A: the E choice (decision, no record statement is changed)
FINDING. There are TWO different "E" in the run, and they are NOT equal:
* chain phase (ChA front chain, ChB, IB stage; records `ASMR0Rem`, `ASMR1FrRes`, `ASMCRes`, `TP14FrRes`, `ASMS7Res`, `ASMS2Out` minus `hMu`):
  `E1 = ChAE B0 z` EXACTLY (`ChAPost.lay : E = ChAE`, `ChAFin_post hE`, `TP14_okAt hE` use the equation; the chain only writes `[B0, ChAE)`);
* TL/loader/back-end phase (`ASMLData.E`, `ASMEIn`, `TP15Tail`, `T4_budget`): `E = EDG - 1`. The budget lemma `ASMT4_budget` needs
  `PL1S0 + Tot + 1 <= E` with `PL1S0 >= ChAE + nTg`, i.e. `E > ChAE` strictly (the TL tables lie between `ChAE` and `E`), and
  `E + 1 + bnd cE dE = PB` (= `EDG + bnd cE dE`, consistent with `EDG = TUP + bnd c d - bnd cE dE`, `PB = TUP + bnd c d`).
  Hence `E := ChAE B0 z` (option 2) is FALSE for the TL budget; weakening every chain lemma to `ChAE <= E` (option 1) is a 30-file cascade.
DECISION (sound, zero cascade): keep `ASMLData` (`E = EDG - 1`, `hE : E + 1 = EDG`, `ASMEIn.hEDG`, `WP7d_hER`, all unchanged and sound given
`ASMPRes.hChE : ChAE + 1 <= EDG`, which gives `Data.hEge : ChAE <= E`). Instantiate the chain-phase buckets (C, R0, R1, S2/S7: everything under
`ASMS7Res`) with `E := sr2lnkrtTuChAE B0 z` (their `hE : E = ChAE` is then `rfl`), and join at the single place where the chain phase meets `E`:
`Sr2lnkrtTuAsASMS2Out.hMu : ... Sr2lnkrtTuExt PB D B0 E μ μ4 ...` (the ONLY field of `PR` whose type mentions `E`; `Mb/Mt/Mu` are free predicates):
  `sr2lnkrtTuAsASMEM_Ext_mono : Ext PB D B0 E1 μ μ4 -> E1 <= E -> Ext PB D B0 E μ μ4` and the wrapper
  `sr2lnkrtTuAsASMEM_B6` = `ASMS7_B6` at `E1 = ChAE B0 z`, conclusion `ASMS2Out` with `Mu := WP8Mu PB D B0 (ChAE B0 z) ..` and `E := E` (big) in the Out parameter
  (hypothesis `hE : ChAE B0 z <= E`). Side conditions of the chain phase at `E1` are weaker than at `E` (`E1 <= x` follows from `E <= x`), producers need `ChAE <= PB`
  (`ASMPf` `hCh`) only. For the assembler: `Mb := ASMR1Mb .. (ChAE B0 z) ..`, `Mt := WP8Mt .. (ChAE B0 z) doneIB`, `Mu := WP8Mu PB D B0 (ChAE B0 z) ..`, `R0 R1 s hS` at `E1`;
  `E` in `ASMLData/TL/BE/PR.hMu` is the big `E`.

## TASK B: missing producers (all TRUE, derived)
* `hID`: `pl.ID = ChAID B0 z` (NU5_tabs, `rfl`) and `TDPLayVals B0 z`.getD 20 = `LayDWE`, getD 2 = `nE`, getD 3 = `nW`: `_hID`. 
* `hCR hCJ`: `CRa = ChACR = ChAID + (nT+1)`, `CJa = ChACJ = ChACN + nT = ChAID + 3nT + 1` (definitional): `_hCR _hCJ`.
* `hbID`: `ChAID + (5nT+2) = LayWB <= LayEnd <= M`, `M + 16 <= word`: `_hbID`.
* `hbL hbL0`: all 30 entries of `TDPLayVals B0 z'` are `<= M` (atoms `B0 nT nE nW totW totN totJ nInv nI nMK <= M`, layout addresses `<= LayEnd <= M`): `_hbLay`, instantiated at `z` (`_hbL`) and `TP13z0 z` (`_hbL0`; totals 0, `lay0_le`).
* `hbA`: entries of `TDPA19`: `P numJ nP Scr t Kc nTg nF nB PA PV 3nB`, `nTg/nF`, `numJ/nP (+1)`, `(numJ/nP+1)*PA`, `nF*(nTg/nF)`, all `<= M`: `_hbA`.
Here `M := PB + 500 * Y` and `hw : forall x <= M, x + 16 <= lim.word` is `ASMP_addr` (as in `ASMP_hbEx`). Atom residuals (explicit hypotheses, not in `ASMPOut`):
`z.nW z.totW z.totN z.nInv z.nI z.nMK <= M` (derivable from the `<= Zb` atoms `nW*totW nW*totN nMK nInv nI*totW` only when `1 <= nW`, `1 <= nI`), `PV <= M`, `nB <= M`,
`np <= 500 Y` (Scr = PB + np), `P = PB`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

namespace APSPResearch.Modular.SharedRows

open Light

/-! ### Task A: the seam -/



/-! ### Task B: `hID hCR hCJ hbID hbL hbL0 hbA` -/

theorem sr2lnkrtTuAsASMEM_hID {B0 : ℕ} {z : Sr2lnkrtTuSz} {ID : ℕ} (h : ID = sr2lnkrtTuChAID B0 z) :
    (ID : ℤ) = (sr2lnkrtTuAsTDPLayVals B0 z).getD 20 0 + (sr2lnkrtTuAsTDPLayVals B0 z).getD 2 0 * (sr2lnkrtTuAsTDPLayVals B0 z).getD 3 0 := by
  subst h
  simp [sr2lnkrtTuAsTDPLayVals, sr2lnkrtTuChAID]

theorem sr2lnkrtTuAsASMEM_hCR {B0 nT : ℕ} {z : Sr2lnkrtTuSz} {ID CRa : ℕ} (hnT : nT = z.nT) (hID : ID = sr2lnkrtTuChAID B0 z)
    (hCR : CRa = sr2lnkrtTuChACR B0 z) : CRa = ID + (nT + 1) := by
  subst hnT hID hCR; rfl

theorem sr2lnkrtTuAsASMEM_hCJ {B0 nT : ℕ} {z : Sr2lnkrtTuSz} {ID CJa : ℕ} (hnT : nT = z.nT) (hID : ID = sr2lnkrtTuChAID B0 z)
    (hCJ : CJa = sr2lnkrtTuChACJ B0 z) : CJa = ID + (3 * nT + 1) := by
  subst hnT hID hCJ
  unfold sr2lnkrtTuChACJ sr2lnkrtTuChACN sr2lnkrtTuChACR
  omega

theorem sr2lnkrtTuAsASMEM_hbID {lim : Limits} {B0 nT M : ℕ} {z : Sr2lnkrtTuSz} {ID : ℕ} (hnT : nT = z.nT)
    (hID : ID = sr2lnkrtTuChAID B0 z) (hLay : sr2lnkrtTuLayEnd B0 z ≤ M)
    (hw : ∀ x : ℕ, x ≤ M → (x : ℤ) + 16 ≤ lim.word) :
    (ID : ℤ) + (5 * (nT : ℤ) + 2) + 16 ≤ lim.word := by
  subst hnT hID
  have h1 : sr2lnkrtTuChAID B0 z + (5 * z.nT + 2) = sr2lnkrtTuLayWB B0 z := rfl
  have h2 := (sr2lnkrtTuAsASMP_lay_le B0 z).2.2.2.2.2.2.2.2.2.2.2.2.1
  have h3 := hw (sr2lnkrtTuChAID B0 z + (5 * z.nT + 2)) (by omega)
  push_cast at h3
  linarith

/-- All 30 layout values are words. -/
theorem sr2lnkrtTuAsASMEM_hbLay {lim : Limits} {B0 M : ℕ} {z' : Sr2lnkrtTuSz}
    (hw : ∀ x : ℕ, x ≤ M → (x : ℤ) + 16 ≤ lim.word) (hB0 : B0 ≤ M)
    (h1 : z'.nT ≤ M) (h2 : z'.nE ≤ M) (h3 : z'.nW ≤ M) (h4 : z'.totW ≤ M) (h5 : z'.totN ≤ M) (h6 : z'.totJ ≤ M)
    (h7 : z'.nInv ≤ M) (h8 : z'.nI ≤ M) (h9 : z'.nMK ≤ M) (hL : sr2lnkrtTuLayEnd B0 z' ≤ M) :
    ∀ i < 30, 0 ≤ (sr2lnkrtTuAsTDPLayVals B0 z').getD i 0 ∧ (sr2lnkrtTuAsTDPLayVals B0 z').getD i 0 + 16 ≤ lim.word := by
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19⟩ :=
    sr2lnkrtTuAsASMP_lay_le B0 z'
  have hm : ∀ v ∈ sr2lnkrtTuAsTDPLayVals B0 z', 0 ≤ v ∧ v + 16 ≤ lim.word := by
    simp only [sr2lnkrtTuAsTDPLayVals, List.forall_mem_cons, List.forall_mem_nil, and_true]
    and_intros <;> first | exact Int.natCast_nonneg _ | exact hw _ (by omega) | exact fun x hx => absurd hx List.not_mem_nil
  intro i hi
  by_cases hl : i < (sr2lnkrtTuAsTDPLayVals B0 z').length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
    exact hm _ (List.getElem_mem hl)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    have := hw 0 (by omega)
    simpa using this

theorem sr2lnkrtTuAsASMEM_hbL0 {lim : Limits} {B0 M : ℕ} {z : Sr2lnkrtTuSz}
    (hw : ∀ x : ℕ, x ≤ M → (x : ℤ) + 16 ≤ lim.word) (hB0 : B0 ≤ M)
    (h1 : z.nT ≤ M) (h2 : z.nE ≤ M) (h3 : z.nW ≤ M) (h7 : z.nInv ≤ M) (h8 : z.nI ≤ M) (h9 : z.nMK ≤ M)
    (hL : sr2lnkrtTuLayEnd B0 z ≤ M) :
    ∀ i < 30, 0 ≤ (sr2lnkrtTuAsTDPLayVals B0 (sr2lnkrtTuAsTP13z0 z)).getD i 0 ∧
      (sr2lnkrtTuAsTDPLayVals B0 (sr2lnkrtTuAsTP13z0 z)).getD i 0 + 16 ≤ lim.word :=
  sr2lnkrtTuAsASMEM_hbLay hw hB0 h1 h2 h3 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) h7 h8 h9
    (le_trans (sr2lnkrtTuAsASMP_lay0_le B0 z) hL)

/-- **`hbA`**: the 19 reader values. `hPV` and the quotient/product entries are the explicit atoms. -/
theorem sr2lnkrtTuAsASMEM_hbA {lim : Limits} {M P numJ nP Scr t Kc nTg nF nB PA PV : ℕ}
    (hw : ∀ x : ℕ, x ≤ M → (x : ℤ) + 16 ≤ lim.word)
    (hM2 : 2 ≤ M) (hP : P ≤ M) (hJ : numJ ≤ M) (hnP : nP ≤ M) (hScr : Scr ≤ M) (ht : t ≤ M) (hKc : Kc ≤ M) (hTg : nTg ≤ M)
    (hF : nF ≤ M) (hB : 3 * nB ≤ M) (hPA : PA ≤ M) (hInv : (numJ / nP + 1) * PA ≤ M) (hq4 : numJ / nP + 1 ≤ M) (hPV : PV ≤ M) :
    ∀ i < 19, 0 ≤ (sr2lnkrtTuAsTDPA19 P numJ nP Scr t Kc nTg nF nB PA PV).getD i 0 ∧
      (sr2lnkrtTuAsTDPA19 P numJ nP Scr t Kc nTg nF nB PA PV).getD i 0 + 16 ≤ lim.word := by
  have hq1 : nTg / nF ≤ nTg := Nat.div_le_self _ _
  have hq2 : numJ / nP ≤ numJ := Nat.div_le_self _ _
  have hq3 : nF * (nTg / nF) ≤ nTg := Nat.mul_div_le _ _
  have hm : ∀ v ∈ sr2lnkrtTuAsTDPA19 P numJ nP Scr t Kc nTg nF nB PA PV, 0 ≤ v ∧ v + 16 ≤ lim.word := by
    simp only [sr2lnkrtTuAsTDPA19, sr2lnkrtTuAsTDPAVals, sr2lnkrtTuAsTDPRdVals, List.cons_append, List.nil_append,
      List.forall_mem_cons, List.forall_mem_nil, and_true]
    and_intros <;> first | exact Int.natCast_nonneg _ | exact hw _ (by omega) | (have := hw 2 hM2; push_cast at this ⊢; linarith) | (norm_num; done) | exact fun x hx => absurd hx List.not_mem_nil
  intro i hi
  by_cases hl : i < (sr2lnkrtTuAsTDPA19 P numJ nP Scr t Kc nTg nF nB PA PV).length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
    exact hm _ (List.getElem_mem hl)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    have := hw 0 (by omega)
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
# FIN b: section P (word/space, B4/B5) + EM producers (`ModSr2LayNestedKindRamTuAsASMFb`)

Prefix `sr2lnkrtTuAsASMF`. `Sr2lnkrtTuAsASMFResP` = the residual atoms of `sr2lnkrtTuAsASMP_out` (verbatim types, `Y` the polylog envelope, `PB` the
base) PLUS the extra atoms of `ASMEM` (`hbL hbL0 hbA`): everything of section P that is not derivable from the run hypotheses `hok hYp hs3 hk3`.
The tie hypotheses of `ASMP_out` (`hqT hqE hzE hzT hz3 hqW huT huE huG huI hOJ`) are glue (G) and stay hypotheses of `sr2lnkrtTuAsASMF_P`.
`sr2lnkrtTuAsASMF_P` returns `ASMPOut` together with the four EM producers (`hID hCR hCJ hbID hbL hbL0 hbA`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 8000000

namespace APSPResearch.Modular.SharedRows

open Light

structure Sr2lnkrtTuAsASMFResP (lim : Limits) (PB Y t Kc nTg nF nB PA numJ nP N nE EDG CLS nI B0 TUP P Scr PV : ℕ)
    (z : Sr2lnkrtTuSz) (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn) : Type where
  Sc : Sr2lnkrtTuAsASMPSc t Kc nTg nF nB PA numJ nP Y
  A : Sr2lnkrtTuAsASMPAd q u Y
  B : Sr2lnkrtTuAsASMPQB q u PB Y
  huF : u.FiIB ≤ Y
  hnBY : nB ≤ Y
  hnGuY : u.nGc ≤ Y
  hGT : q.nGc * q.nT ≤ Y
  hIE : q.nI * q.nE ≤ Y
  hIW : z.nI * z.totW ≤ Y
  hJ : z.totJ ≤ Y
  hLay : sr2lnkrtTuLayEnd B0 z ≤ PB
  hCh : sr2lnkrtTuChAE B0 z ≤ PB
  hEDG : EDG ≤ PB
  hCLS : CLS ≤ PB
  hTUP : TUP ≤ PB
  hNY : N ≤ Y
  hEO : q.EO + q.numR ≤ PB
  hLO : q.LO + q.numRJ ≤ PB
  hOJle : sr2lnkrtTuLayOJ B0 z ≤ PB
  hnE' : nE ≤ Y
  hnI : nI ≤ Y
  hnP : nP ≤ Y
  hJOF : q.JOF ≤ PB
  hVOF : q.VOF ≤ PB
  hRCL : q.RCL ≤ PB
  hEnd : q.End ≤ PB
  hPH : q.PH ≤ PB
  hLV : q.LV ≤ PB
  hLO' : q.LO ≤ PB
  hnJ : q.numJ ≤ Y
  hcZ : q.cZ ≤ Y
  hRJ : q.numRJ ≤ Y
  hR : q.numR ≤ Y
  hnGc : q.nGc ≤ Y
  hDDle : q.DD ≤ PB + 500 * Y
  hEO' : 0 ≤ (q.EO : ℤ) ∧ (q.EO : ℤ) + 16 ≤ lim.word
  hLOw : 0 ≤ (q.LO : ℤ) ∧ (q.LO : ℤ) + 16 ≤ lim.word
  hLVw : 0 ≤ (q.LV : ℤ) ∧ (q.LV : ℤ) + 16 ≤ lim.word
  hPHw : 0 ≤ (q.PH : ℤ) ∧ (q.PH : ℤ) + 16 ≤ lim.word
  hDDw : 0 ≤ (q.DD : ℤ) ∧ (q.DD : ℤ) + 16 ≤ lim.word
  hOJ' : q.OJ ≤ PB
  /-- ASMEM atoms (derivable from the `<= Zb` atoms only when `1 <= nW`, `1 <= nI`: FLAG) -/
  hzM : z.nW ≤ PB + 500 * Y ∧ z.nInv ≤ PB + 500 * Y ∧ z.nI ≤ PB + 500 * Y ∧ z.nMK ≤ PB + 500 * Y
  hTUPM : B0 ≤ PB + 500 * Y ∧ z.nT ≤ PB + 500 * Y ∧ z.nE ≤ PB + 500 * Y
  hbA : P ≤ PB + 500 * Y ∧ Scr ≤ PB + 500 * Y ∧ PV ≤ PB + 500 * Y ∧ 3 * nB ≤ PB + 500 * Y ∧ numJ / nP + 1 ≤ PB + 500 * Y
  hM2 : 2 ≤ PB + 500 * Y

/-- **Section P**: `ASMPOut` and the EM producers from `FResP` (ties as hypotheses). -/
theorem sr2lnkrtTuAsASMF_P {needE : List ℕ → Need} {s k sY kY dp : ℕ} {ps : List ℕ} {lim : Limits}
    {PB np Y t Kc nTg nF nB PA numJ nP N nE EDG CLS nI np0 B0 Wc TUP P Scr PV : ℕ}
    {z : Sr2lnkrtTuSz} {q : Sr2lnkrtTuAsTDQTIn} {u : Sr2lnkrtTuAsTDQUIn}
    (hok : (sr2lnkrtTuAsWP4Need needE s k ps).Ok lim (PB + np) dp) (hYp : Y ≤ polyBound sY kY ps)
    (hs3 : sY * 3 + 10 ≤ s) (hk3 : kY * 3 ≤ k) (hnp : np0 ≤ s)
    (R : Sr2lnkrtTuAsASMFResP lim PB Y t Kc nTg nF nB PA numJ nP N nE EDG CLS nI B0 TUP P Scr PV z q u)
    (hqT : q.nT = z.nT) (hqE : q.nE = z.nE) (hzE : z.nE = nE) (hzT : z.nT = z.nT) (hz3 : z.nW = 3 * nB)
    (hqW : q.Wc = Wc) (huT : u.nT = q.nT) (huE : u.nE = q.nE) (huG : u.nGc = q.nGc) (huI : u.nI = q.nI)
    (hOJ : q.OJ = sr2lnkrtTuLayOJ B0 z) :
    Sr2lnkrtTuAsASMPOut lim PB np dp t Kc nTg nF nB PA numJ nP N nE EDG CLS nI (np0 - 1) B0 Wc TUP z q u ∧
    (∀ i < 19, 0 ≤ (sr2lnkrtTuAsTDPA19 P numJ nP Scr t Kc nTg nF nB PA PV).getD i 0 ∧
      (sr2lnkrtTuAsTDPA19 P numJ nP Scr t Kc nTg nF nB PA PV).getD i 0 + 16 ≤ lim.word) := by
  refine ⟨sr2lnkrtTuAsASMP_out hok hYp hs3 hk3 R.Sc.hY R.Sc hnp R.A R.B hqT hqE hzE hzT hz3 hqW huT huE huG huI R.huF hOJ
    R.hnBY R.hnGuY R.hGT R.hIE R.hIW R.hJ R.hLay R.hCh R.hEDG R.hCLS R.hTUP R.hNY R.hEO R.hLO R.hOJle R.hnE' R.hnI R.hnP
    R.hJOF R.hVOF R.hRCL R.hEnd R.hPH R.hLV R.hLO' R.hnJ R.hcZ R.hRJ R.hR R.hnGc R.hDDle R.hEO' R.hLOw R.hLVw R.hPHw R.hDDw R.hOJ', ?_⟩
  have ad : ∀ {x : ℕ}, x ≤ PB + 500 * Y → ((x : ℤ) + 16 ≤ lim.word) :=
    fun {x} hx => (sr2lnkrtTuAsASMP_addr hok hYp (by omega) (by omega) R.Sc.hY hx).1
  obtain ⟨a1, a2, a3, a4, a5⟩ := R.hbA
  have hInv : (numJ / nP + 1) * PA ≤ PB + 500 * Y := by have := R.Sc.hInv; omega
  exact sr2lnkrtTuAsASMEM_hbA (fun x hx => ad hx) R.hM2 a1 (by have := R.Sc.hJ; omega) (by have := R.Sc.hP; omega) a2
    (by have := R.Sc.ht; omega) (by have := R.Sc.hKc; omega) (by have := R.Sc.hTg; omega) (by have := R.Sc.hF; omega) a4
    (by have := R.Sc.hPA; omega) hInv a5 a3

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# FIN c: section EM producers `hID hCR hCJ hbID hbL hbL0` (`ModSr2LayNestedKindRamTuAsASMFc`)

`Sr2lnkrtTuAsASMFResP2` = the two extra atoms for `ASMEM_hbL`: `z.totW z.totN <= PB + 500 Y`. They are NOT consequences of `Sr2lnkrtTuSzTight`
(which bounds only the products `totW*nI`, `totW*nW`, `totN*nW`, valid at `nI = 0` / `nW = 0` instances); source: SZ1 `_of_atoms` hypotheses
`hW : totW <= 2 T^2 (PA (2 PV))`, `hNn : totN <= 2 T^2 (PV PA)` with `T PA PV <= Y`. `z.nW z.nI` are bounded via `hz3 : z.nW = 3 nB`, `hz8 : z.nI = nTg / nF` (FResP `hzM`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 8000000

namespace APSPResearch.Modular.SharedRows

open Light

structure Sr2lnkrtTuAsASMFResP2 (PB Y : ℕ) (z : Sr2lnkrtTuSz) : Prop where
  htotW : z.totW ≤ PB + 500 * Y
  htotN : z.totN ≤ PB + 500 * Y
  hnT : z.nT ≤ PB + 500 * Y
  hnE : z.nE ≤ PB + 500 * Y
  hnW : z.nW ≤ PB + 500 * Y
  hnInv : z.nInv ≤ PB + 500 * Y
  hnI : z.nI ≤ PB + 500 * Y
  hnMK : z.nMK ≤ PB + 500 * Y
  hB0 : ∀ B0 : ℕ, B0 ≤ PB → B0 ≤ PB + 500 * Y
  htotJ : z.totJ ≤ PB + 500 * Y

theorem sr2lnkrtTuAsASMF_EM {needE : List ℕ → Need} {s k sY kY Y dp : ℕ} {ps : List ℕ} {lim : Limits}
    {PB np B0 nT ID CRa CJa : ℕ} {z : Sr2lnkrtTuSz}
    (hok : (sr2lnkrtTuAsWP4Need needE s k ps).Ok lim (PB + np) dp) (hYp : Y ≤ polyBound sY kY ps)
    (hs3 : sY * 3 + 10 ≤ s) (hk3 : kY * 3 ≤ k) (hY : 1 ≤ Y)
    (R2 : Sr2lnkrtTuAsASMFResP2 PB Y z) (hLay : sr2lnkrtTuLayEnd B0 z ≤ PB) (hB0 : B0 ≤ PB)
    (hnT : nT = z.nT) (hID : ID = sr2lnkrtTuChAID B0 z) (hCR : CRa = sr2lnkrtTuChACR B0 z)
    (hCJ : CJa = sr2lnkrtTuChACJ B0 z) :
    ((ID : ℤ) = (sr2lnkrtTuAsTDPLayVals B0 z).getD 20 0 + (sr2lnkrtTuAsTDPLayVals B0 z).getD 2 0 * (sr2lnkrtTuAsTDPLayVals B0 z).getD 3 0) ∧
    CRa = ID + (nT + 1) ∧ CJa = ID + (3 * nT + 1) ∧
    ((ID : ℤ) + (5 * (nT : ℤ) + 2) + 16 ≤ lim.word) ∧
    (∀ i < 30, 0 ≤ (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 ∧ (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 + 16 ≤ lim.word) ∧
    (∀ i < 30, 0 ≤ (sr2lnkrtTuAsTDPLayVals B0 (sr2lnkrtTuAsTP13z0 z)).getD i 0 ∧
      (sr2lnkrtTuAsTDPLayVals B0 (sr2lnkrtTuAsTP13z0 z)).getD i 0 + 16 ≤ lim.word) := by
  have hw : ∀ x : ℕ, x ≤ PB + 500 * Y → (x : ℤ) + 16 ≤ lim.word := fun x hx =>
    (sr2lnkrtTuAsASMP_addr hok hYp (by omega) (by omega) hY hx).1
  have hM : B0 ≤ PB + 500 * Y := R2.hB0 B0 hB0
  have hL' : sr2lnkrtTuLayEnd B0 z ≤ PB + 500 * Y := by omega
  refine ⟨sr2lnkrtTuAsASMEM_hID hID, sr2lnkrtTuAsASMEM_hCR hnT hID hCR, sr2lnkrtTuAsASMEM_hCJ hnT hID hCJ,
    sr2lnkrtTuAsASMEM_hbID hnT hID hL' hw,
    sr2lnkrtTuAsASMEM_hbLay hw hM R2.hnT R2.hnE R2.hnW R2.htotW R2.htotN R2.htotJ R2.hnInv R2.hnI R2.hnMK hL',
    sr2lnkrtTuAsASMEM_hbL0 hw hM R2.hnT R2.hnE R2.hnW R2.hnInv R2.hnI R2.hnMK hL'⟩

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
# ASM S3 (a): address chain of `NU5Pl`; files a (this), b (`Pre` ties), c (`sr2lnkrtTuAsASMS3_hTie`)

Prefix `sr2lnkrtTuAsASMS3`. Agent S3, 2026-12-24.

## Pre fields (TD12Pre, 55) and producers
* nT nE nI nLm: `q.nT = h.nT`, `q.nE = z.nE`, `q.nI = h.nI` (Pro `hqT hqE hqI`), `NU5Pl` fields definitional (`Fld.nE nI nLm`).
* e0 idA nlA ibA sbA eiA edA oxA stA phA loA lvA sigA: `q.E0 = lamB + nTg`, `lamB = End + 5nT+2 = ChAE`; `pl.psEI.A = S0 = PL1S0 = ChAE + nTg` (`_S0`, from `hdn : done0 tables end <= ChAE`, i.e. `ASMLData.hdone`);
  the bump chain `Fld` (`_addr_gen`, `_fld`: lens of the 32 slots + one-cell gap after the NL slot) equals the q-chain. Needs `q.psEIc = eOff numR`, `q.lvN = lOff (numR*numJ)`, `q.nIc = numI`, `q.numR/numJ` (WP2Qc `hQc`), `q.cZ = F.nCls` (`hcZ`).
* aPH aLO aLV aST aOX hdSrLen: `Fld` (pure placement).
* stLen: `(numJ+1)*numI` (Qc).
* fiib ttA itmA egA..rzA: `u` fields (Pro `hu`), `FiIB = sr2lnkrtTuFiIB pl.lab h.nT` (`hFi`, IB-stage fact: value of cell ibA+nT), `q.nGc = sr2lnklG ent` (`hnGc`).
* nGc psEIc cZ1 lo3 lvN numR numJ vof rcl: Qc + `hnGc hcZ hqV hqR`; itmPH: `PHa = q.phA` (`hPHa`, NU5Pl choice); itmHv: definitional.
## Theorem (file c)
`sr2lnkrtTuAsASMS3_hTie`: hypotheses `hpl : pl = NU5Pl .. (PL1S0 B0 z done0)`, `hdn`, `hhT hqT hqE hqEnd hqV hqR hqI hqG`, `hQc : WP2Qc csr PH q`, `hnGc : q.nGc = sr2lnklG ent`, `hcZ : q.cZ = F.nCls`, `hu`, `hFi`, `hPHa : PHa = q.phA`;
conclusion `TD12Pre c (ASMIIdeal c q u B0 (LayOW B0) pl.ID pl.CRa pl.CJa) h B0 pl`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)
  {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
  (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
  (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
  (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
  (vofB rclB : ℕ → ℕ → ℕ → ℕ) (S0 : ℕ)

variable {numR numJ nPv : ℕ} in
theorem sr2lnkrtTuAsASMS3_lens (h : Sr2lnkrtTuHv) (pl0 : Sr2lnkrtTuTLPl numR numJ nPv) :
    sr2lnkrtTuAsTP2Lens h pl0 = [2, 2, 2, 2, 2, 2, pl0.nE + 1, h.nT, h.nT + 1, h.nT + 1, pl0.psEI.c, pl0.psEI.c,
      pl0.ox.nJ + 1, (pl0.st.nJ + 1) * pl0.psST.c, pl0.psPH.c, pl0.psLO.c, pl0.psLV.c, pl0.sig.nG * h.nT, 8 * h.nT,
      4 * sr2lnkrtTuFiIB pl0.lab h.nT, pl0.nE, pl0.nE, pl0.nE, pl0.nE, pl0.hdSrL.length, 8 * pl0.nE, 8 * pl0.nE, 5,
      9 * pl0.nE, 4, pl0.nE, pl0.nLm * pl0.nE + 1] := rfl

variable {numR numJ nPv : ℕ} in
/-- Generic address chain of `NU1Fix (NU2Pl1 pl0 S0)`, in terms of the fields of the base placement `pl0`. -/
theorem sr2lnkrtTuAsASMS3_addr_gen (h : Sr2lnkrtTuHv) (pl0 : Sr2lnkrtTuTLPl numR numJ nPv) (S0 nP : ℕ) :
    let pl := sr2lnkrtTuAsNU1Fix h nP (sr2lnkrtTuAsNU2Pl1 h pl0 S0)
    pl.psEI.A = S0 ∧ pl.psPH.A = pl.psEI.A + 2 ∧ pl.psLO.A = pl.psEI.A + 4 ∧ pl.psLV.A = pl.psEI.A + 6 ∧
    pl.psST.A = pl.psEI.A + 8 ∧ pl.psOX.A = pl.psEI.A + 10 ∧ pl.psID.A = S0 + 12 ∧
    pl.nlA = pl.psID.A + (pl0.nE + 1) ∧ pl.ibA = pl.nlA + h.nT + 1 ∧ pl.sbA = pl.ibA + (h.nT + 1) ∧
    pl.ei.A = pl.sbA + (h.nT + 1) ∧ pl.ed.A = pl.ei.A + pl0.psEI.c ∧ pl.ox.A = pl.ed.A + pl0.psEI.c ∧
    pl.st.A = pl.ox.A + (pl0.ox.nJ + 1) ∧ pl.ph.A = pl.st.A + (pl0.st.nJ + 1) * pl0.psST.c ∧
    pl.lo.A = pl.ph.A + pl0.psPH.c ∧ pl.lv'.A = pl.lo.A + pl0.psLO.c ∧ pl.sig.A = pl.lv'.A + pl0.psLV.c ∧
    pl.tt.A = pl.sig.A + pl0.sig.nG * h.nT ∧ pl.itm.A = pl.tt.A + 8 * h.nT ∧
    pl.eg.A = pl.itm.A + 4 * sr2lnkrtTuFiIB pl0.lab h.nT ∧ pl.er.A = pl.eg.A + pl0.nE ∧
    pl.en.A = pl.er.A + pl0.nE ∧ pl.ec.A = pl.en.A + pl0.nE ∧ pl.hdSr.A = pl.ec.A + pl0.nE ∧
    pl.srA = pl.hdSr.A + pl0.hdSrL.length ∧ pl.ws = pl.srA + 8 * pl0.nE ∧ pl.hdEt.A = pl.ws + 8 * pl0.nE ∧
    pl.etA = pl.hdEt.A + 5 ∧ pl.hdGs.A = pl.etA + 9 * pl0.nE ∧ pl.gsA = pl.hdGs.A + 4 ∧
    pl.rz.A = pl.gsA + pl0.nE := by
  intro pl
  have hl := sr2lnkrtTuAsASMS3_lens h pl0
  simp only [pl, sr2lnkrtTuAsNU1Fix, sr2lnkrtTuAsNU2Pl1, sr2lnkrtTuAsNU2Shift, sr2lnkrtTuAsTP2Place,
    sr2lnkrtTuAsTP2Ad, hl]
  simp only [List.take, List.sum_cons, List.sum_nil]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega


end

section pre
variable {numR numJ nPv : ℕ}

/-- Abstract field facts of the placement `pl` (addresses + sizes), with `eO = eOff numR`, `lO = lOff (numR*numJ)`, `nCls = F.nCls`, `G = sr2lnklG ent`. -/
structure Sr2lnkrtTuAsASMS3Fld (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz) (B0 PHa S0 eO lO nCls G numI : ℕ)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) : Prop where
  psEI : pl.psEI.A = S0
  psPH : pl.psPH.A = pl.psEI.A + 2
  psLO : pl.psLO.A = pl.psEI.A + 4
  psLV : pl.psLV.A = pl.psEI.A + 6
  psST : pl.psST.A = pl.psEI.A + 8
  psOX : pl.psOX.A = pl.psEI.A + 10
  psID : pl.psID.A = S0 + 12
  nlA : pl.nlA = pl.psID.A + (z.nE + 1)
  ibA : pl.ibA = pl.nlA + h.nT + 1
  sbA : pl.sbA = pl.ibA + (h.nT + 1)
  eiA : pl.ei.A = pl.sbA + (h.nT + 1)
  edA : pl.ed.A = pl.ei.A + eO
  oxA : pl.ox.A = pl.ed.A + eO
  stA : pl.st.A = pl.ox.A + (numR + 2)
  phA : pl.ph.A = pl.st.A + (numJ + 1) * numI
  loA : pl.lo.A = pl.ph.A + (nCls + 1)
  lvA : pl.lv'.A = pl.lo.A + (numR * numJ + 3)
  sigA : pl.sig.A = pl.lv'.A + lO
  ttA : pl.tt.A = pl.sig.A + G * h.nT
  itmA : pl.itm.A = pl.tt.A + 8 * h.nT
  egA : pl.eg.A = pl.itm.A + 4 * sr2lnkrtTuFiIB pl.lab h.nT
  erA : pl.er.A = pl.eg.A + z.nE
  enA : pl.en.A = pl.er.A + z.nE
  ecA : pl.ec.A = pl.en.A + z.nE
  hdSrA : pl.hdSr.A = pl.ec.A + z.nE
  srA : pl.srA = pl.hdSr.A + 14
  ws : pl.ws = pl.srA + 8 * z.nE
  hdEtA : pl.hdEt.A = pl.ws + 8 * z.nE
  etA : pl.etA = pl.hdEt.A + 5
  hdGsA : pl.hdGs.A = pl.etA + 9 * z.nE
  gsA : pl.gsA = pl.hdGs.A + 4
  rzA : pl.rz.A = pl.gsA + z.nE
  hdSrLen : pl.hdSrL.length = 14
  nE : pl.nE = z.nE
  nI : pl.nI = h.nI
  nLm : pl.nLm = pl.nI
  ow : pl.OWa = sr2lnkrtTuLayOW B0
  psEIc : pl.psEI.c = eO
  psPHc : pl.psPH.c = nCls + 1
  psLOc : pl.psLO.c = numR * numJ + 3
  psLVc : pl.psLV.c = lO
  oxnJ : pl.ox.nJ = numR + 1
  stnJ : pl.st.nJ = numJ
  psSTc : pl.psST.c = numI
  sigG : pl.sig.nG = G
  itmVOF : pl.itm.VOF = sr2lnkrtTuLayVOF B0 z
  itmRCL : pl.itm.RCL = sr2lnkrtTuLayRCL B0 z
  itmPH : pl.itm.PH = PHa
  itmHv : pl.itm.hv = [pl.ibA, h.nT, pl.OWa, pl.nlA, pl.nI, pl.itm.VOF, pl.itm.RCL, pl.itm.PH]

end pre

section fld

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)
  {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
  (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
  (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
  (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
  (vofB rclB : ℕ → ℕ → ℕ → ℕ) (S0 : ℕ)

/-- The field facts of `NU5Pl` (every one is definitional once the address chain is computed). -/
theorem sr2lnkrtTuAsASMS3_fld :
    Sr2lnkrtTuAsASMS3Fld h z B0 PHa S0 (csr.eOff numR) (csr.lOff (numR * numJ)) F.nCls (sr2lnklG ent) numI
      (sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23,
    a24, a25, a26, a27, a28, a29, a30, a31⟩ :=
    sr2lnkrtTuAsASMS3_addr_gen h (sr2lnkrtTuAsPL1Pl0 Z t fp inst π F h z B0 pIn pOut nP lst qf off pj ER xq a1q PHa
      (sr2lnkrtTuAsNU1Pl00 Z t fp inst π F cfg h z csr ξ pIn pOut nP ER xq a1q vofB rclB)) S0 nP
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23,
    a24, a25, a26, a27, a28, a29, a30, a31, by simp [sr2lnkrtTuAsNU5Pl, sr2lnkrtTuAsNU2Pl, sr2lnkrtTuAsNU2Pl1,
      sr2lnkrtTuAsNU2Shift, sr2lnkrtTuAsTP2Place, sr2lnkrtTuAsPL1Pl0, sr2lnkrtTuAsNU1Fix, sr2lnkrtTuAsNU1Pl00,
      sr2lnkrtTuSrHd], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end fld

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
# ASM S3 b: `Pre` ties of `hTie` (`ModSr2LayNestedKindRamTuAsASMS3b`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {numR numJ nPv : ℕ}

/-- `PL1S0 = ChAE + nTg` when the `done0` tables end at or before `ChAE` (`ASMLData.hdone`). -/
theorem sr2lnkrtTuAsASMS3_S0 (B0 : ℕ) (z : Sr2lnkrtTuSz) (done0 : List Sr2lnkrtTuChATab)
    (hdn : ∀ t ∈ done0, t.1 + t.2.1 ≤ sr2lnkrtTuChAE B0 z) :
    sr2lnkrtTuAsPL1S0 B0 z done0 = sr2lnkrtTuChAE B0 z + z.nTg := by
  unfold sr2lnkrtTuAsPL1S0
  refine max_eq_left ?_
  clear * - hdn
  induction done0 with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, max_le_iff]
    exact ⟨by have := hdn a (by simp); omega, ih (fun t ht => hdn t (by simp [ht]))⟩

theorem sr2lnkrtTuAsASMS3_q_unfold (q : Sr2lnkrtTuAsTDQTIn) :
    q.lamB = q.End + (5 * q.nT + 2) ∧ q.E0 = q.lamB + q.nTg ∧ q.idA = q.E0 + 12 ∧ q.nlA = q.idA + (q.nE + 1) ∧
    q.ibA = q.nlA + q.nT + 1 ∧ q.sbA = q.ibA + (q.nT + 1) ∧ q.eiA = q.sbA + (q.nT + 1) ∧ q.edA = q.eiA + q.psEIc ∧
    q.oxA = q.edA + q.psEIc ∧ q.stA = q.oxA + (q.numR + 2) ∧ q.stLen = (q.numJ + 1) * q.nIc ∧ q.phA = q.stA + q.stLen ∧
    q.loA = q.phA + (q.cZ + 1) ∧ q.lvA = q.loA + (q.numR * q.numJ + 3) ∧ q.sigA = q.lvA + q.lvN ∧ q.cZ = q.cZ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sr2lnkrtTuAsASMS3_u_unfold (u : Sr2lnkrtTuAsTDQUIn) :
    u.ttA = u.sigA + u.nGc * u.nT ∧ u.itmA = u.ttA + 8 * u.nT ∧ u.egA = u.itmA + 4 * u.FiIB ∧ u.erA = u.egA + u.nE ∧
    u.enA = u.erA + u.nE ∧ u.ecA = u.enA + u.nE ∧ u.hdSrA = u.ecA + u.nE ∧ u.srA = u.hdSrA + 14 ∧
    u.wsA = u.srA + 8 * u.nE ∧ u.hdEtA = u.wsA + 8 * u.nE ∧ u.etA = u.hdEtA + 5 ∧ u.hdGsA = u.etA + 9 * u.nE ∧
    u.gsA = u.hdGsA + 4 ∧ u.rzA = u.gsA + u.nE :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

structure Sr2lnkrtTuAsASMS3Nat (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz) (pl : Sr2lnkrtTuTLPl numR numJ nPv)
    (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn) (eO nCls G numI : ℕ) : Prop where
  e137 : q.E0 = pl.psEI.A
  e138 : q.idA = pl.psID.A
  e139 : q.nlA = pl.nlA
  e140 : q.ibA = pl.ibA
  e141 : q.sbA = pl.sbA
  e142 : q.eiA = pl.ei.A
  e143 : q.edA = pl.ed.A
  e144 : q.oxA = pl.ox.A
  e145 : q.stA = pl.st.A
  e146 : q.stLen = (pl.st.nJ + 1) * pl.psST.c
  e147 : q.phA = pl.ph.A
  e148 : q.loA = pl.lo.A
  e149 : q.lvA = pl.lv'.A
  e150 : q.sigA = pl.sig.A
  e152 : u.ttA = pl.tt.A
  e153 : u.itmA = pl.itm.A
  e102 : u.egA = pl.eg.A
  e103 : u.erA = pl.er.A
  e104 : u.enA = pl.en.A
  e105 : u.ecA = pl.ec.A
  e155 : u.hdSrA = pl.hdSr.A
  e106 : u.srA = pl.srA
  e157 : u.wsA = pl.ws
  e158 : u.hdEtA = pl.hdEt.A
  e159 : u.etA = pl.etA
  e160 : u.hdGsA = pl.hdGs.A
  e108 : u.gsA = pl.gsA
  e107 : u.rzA = pl.rz.A

theorem sr2lnkrtTuAsASMS3_nat {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {pl : Sr2lnkrtTuTLPl numR numJ nPv}
    {B0 PHa S0 eO lO nCls G numI FiIB : ℕ} {q : Sr2lnkrtTuAsTDQTIn} {u : Sr2lnkrtTuAsTDQUIn}
    (A : Sr2lnkrtTuAsASMS3Fld h z B0 PHa S0 eO lO nCls G numI pl)
    (hS0 : S0 = q.lamB + q.nTg)
    (hqT : q.nT = h.nT) (hqE : q.nE = z.nE)
    (hqNR : q.numR = numR) (hqJ : q.numJ = numJ) (hqEc : q.psEIc = eO) (hqLv : q.lvN = lO) (hqNI : q.nIc = numI)
    (hnGc : q.nGc = G) (hcZ : q.cZ = nCls)
    (hu : u = ⟨q.nTg, q.nI, q.nT, q.nE, q.nGc, q.sigA, q.ibA, FiIB, q.lamB⟩)
    (hFi : FiIB = sr2lnkrtTuFiIB pl.lab h.nT) :
    Sr2lnkrtTuAsASMS3Nat h z pl q u eO nCls G numI := by
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14⟩ := sr2lnkrtTuAsASMS3_u_unfold u
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, -⟩ := sr2lnkrtTuAsASMS3_q_unfold q
  have hu1 : u.sigA = q.sigA := by rw [hu]
  have hu2 : u.nGc * u.nT = G * h.nT := by rw [hu]; simp only; rw [hnGc, hqT]
  have hu3 : u.nT = h.nT := by rw [hu]; exact hqT
  have hu4 : u.nE = z.nE := by rw [hu]; exact hqE
  have hu5 : u.FiIB = sr2lnkrtTuFiIB pl.lab h.nT := by rw [hu]; exact hFi
  have hst : (q.numJ + 1) * q.nIc = (numJ + 1) * numI := by rw [hqJ, hqNI]
  have hlo : q.numR * q.numJ = numR * numJ := by rw [hqNR, hqJ]
  obtain ⟨a0, aPH, aLO, aLV, aST, aOX, aID, aNL, aIB, aSB, aEI, aED, aOX', aST', aPH', aLO', aLV', aSIG, aTT, aITM, aEG, aER,
    aEN, aEC, aHD, aSR, aWS, aHE, aET, aHG, aGS, aRZ, aHL, fnE, fnI, fnLm, fow, fpe, fpp, fpl, fpv, fox, fst, fps, fsg,
    fvof, frcl, fph, fhv⟩ := A
  have hst2 : (pl.st.nJ + 1) * pl.psST.c = (numJ + 1) * numI := by rw [fst, fps]
  have e137 : q.E0 = pl.psEI.A := by clear * - q2 hS0 a0; omega
  have e138 : q.idA = pl.psID.A := by clear * - q3 e137 aID a0; omega
  have e139 : q.nlA = pl.nlA := by clear * - q4 hqE aNL e138; omega
  have e140 : q.ibA = pl.ibA := by clear * - q5 hqT aIB e139; omega
  have e141 : q.sbA = pl.sbA := by clear * - q6 hqT aSB e140; omega
  have e142 : q.eiA = pl.ei.A := by clear * - q7 hqT aEI e141; omega
  have e143 : q.edA = pl.ed.A := by clear * - q8 hqEc aED e142; omega
  have e144 : q.oxA = pl.ox.A := by clear * - q9 hqEc aOX' e143; omega
  have e145 : q.stA = pl.st.A := by clear * - q10 hqNR aST' e144; omega
  have e146 : q.stLen = (pl.st.nJ + 1) * pl.psST.c := by rw [q11, hst, hst2]
  have e147 : q.phA = pl.ph.A := by clear * - q12 e145 e146 hst2 aPH'; omega
  have e148 : q.loA = pl.lo.A := by clear * - q13 e147 hcZ aLO' hlo; omega
  have e149 : q.lvA = pl.lv'.A := by clear * - q14 e148 hlo aLV'; omega
  have e150 : q.sigA = pl.sig.A := by clear * - q15 e149 hqLv aSIG; omega
  have e152 : u.ttA = pl.tt.A := by clear * - u1 hu1 e150 hu2 aTT; omega
  have e153 : u.itmA = pl.itm.A := by clear * - u2 e152 hu3 aITM; omega
  have e102 : u.egA = pl.eg.A := by clear * - u3 e153 hu5 aEG; omega
  have e103 : u.erA = pl.er.A := by clear * - u4 e102 hu4 aER; omega
  have e104 : u.enA = pl.en.A := by clear * - u5 e103 hu4 aEN; omega
  have e105 : u.ecA = pl.ec.A := by clear * - u6 e104 hu4 aEC; omega
  have e155 : u.hdSrA = pl.hdSr.A := by clear * - u7 e105 hu4 aHD; omega
  have e106 : u.srA = pl.srA := by clear * - u8 e155 aSR; omega
  have e157 : u.wsA = pl.ws := by clear * - u9 e106 hu4 aWS; omega
  have e158 : u.hdEtA = pl.hdEt.A := by clear * - u10 e157 hu4 aHE; omega
  have e159 : u.etA = pl.etA := by clear * - u11 e158 aET; omega
  have e160 : u.hdGsA = pl.hdGs.A := by clear * - u12 e159 hu4 aHG; omega
  have e108 : u.gsA = pl.gsA := by clear * - u13 e160 aGS; omega
  have e107 : u.rzA = pl.rz.A := by clear * - u14 e108 hu4 aRZ; omega
  exact ⟨e137, e138, e139, e140, e141, e142, e143, e144, e145, e146, e147, e148, e149, e150, e152, e153, e102, e103, e104,
    e105, e155, e106, e157, e158, e159, e160, e108, e107⟩

/-- **`hTie` minus the three locals `c+54, c+61, c+62`** (those are the loader/ID-set facts `h54 h61 h62`).
`loc` agrees with `TD13Ideal` off `{c+54, c+61, c+62}` (this is exactly `ASMIIdeal`). -/
theorem sr2lnkrtTuAsASMS3_pre {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {pl : Sr2lnkrtTuTLPl numR numJ nPv}
    {c B0 PHa S0 eO lO nCls G numI FiIB : ℕ} {q : Sr2lnkrtTuAsTDQTIn} {u : Sr2lnkrtTuAsTDQUIn} {loc : ℕ → ℤ}
    (A : Sr2lnkrtTuAsASMS3Fld h z B0 PHa S0 eO lO nCls G numI pl)
    (hS0 : S0 = q.lamB + q.nTg)
    (hqT : q.nT = h.nT) (hqE : q.nE = z.nE) (hqEnd : q.End = sr2lnkrtTuLayEnd B0 z)
    (hqV : q.VOF = sr2lnkrtTuLayVOF B0 z) (hqR : q.RCL = sr2lnkrtTuLayRCL B0 z) (hqI : q.nI = h.nI)
    (hqNR : q.numR = numR) (hqJ : q.numJ = numJ) (hqEc : q.psEIc = eO) (hqLv : q.lvN = lO) (hqNI : q.nIc = numI)
    (hnGc : q.nGc = G) (hcZ : q.cZ = nCls)
    (hu : u = ⟨q.nTg, q.nI, q.nT, q.nE, q.nGc, q.sigA, q.ibA, FiIB, q.lamB⟩)
    (hFi : FiIB = sr2lnkrtTuFiIB pl.lab h.nT) (hPHa : PHa = q.phA)
    (hL : ∀ x, x ≠ c + 54 → x ≠ c + 61 → x ≠ c + 62 → loc x = sr2lnkrtTuAsTD13Ideal c q u B0 (sr2lnkrtTuLayOW B0) x)
    (h54 : loc (c + 54) = (pl.ID : ℤ)) (h61 : loc (c + 61) = (pl.CRa : ℤ)) (h62 : loc (c + 62) = (pl.CJa : ℤ)) :
    Sr2lnkrtTuAsTD12Pre c loc h B0 pl := by
  have N := sr2lnkrtTuAsASMS3_nat A hS0 hqT hqE hqNR hqJ hqEc hqLv hqNI hnGc hcZ hu hFi
  have Tv : ∀ k, k ∉ [25, 35, 54, 61, 62] ++ sr2lnkrtTuAsTD13UOwn → loc (c + k) = sr2lnkrtTuAsTDQTVals q k := by
    intro k hk
    have hk' : k ≠ 25 ∧ k ≠ 35 ∧ k ≠ 54 ∧ k ≠ 61 ∧ k ≠ 62 ∧ k ∉ sr2lnkrtTuAsTD13UOwn := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hk ⊢; tauto
    rw [hL (c + k) (by omega) (by omega) (by omega)]
    unfold sr2lnkrtTuAsTD13Ideal
    have hn : ¬ ∃ k' ∈ sr2lnkrtTuAsTD13UOwn, c + k = c + k' := by
      rintro ⟨k', hk'', hkk⟩
      exact hk'.2.2.2.2.2 (by have : k = k' := by omega
                              exact this ▸ hk'')
    rw [if_neg (by omega), if_neg (by omega), if_neg hn]
    simp [sr2lnkrtTuAsTDQTTgt]
  have Uv : ∀ k, k ∈ sr2lnkrtTuAsTD13UOwn → loc (c + k) = sr2lnkrtTuAsTDQUVals u k := by
    intro k hk
    have h25 : k ≠ 25 := by simp only [sr2lnkrtTuAsTD13UOwn, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
    have h35 : k ≠ 35 := by simp only [sr2lnkrtTuAsTD13UOwn, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
    have h54' : k ≠ 54 := by simp only [sr2lnkrtTuAsTD13UOwn, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
    have h61' : k ≠ 61 := by simp only [sr2lnkrtTuAsTD13UOwn, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
    have h62' : k ≠ 62 := by simp only [sr2lnkrtTuAsTD13UOwn, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
    rw [hL (c + k) (by omega) (by omega) (by omega)]
    unfold sr2lnkrtTuAsTD13Ideal
    rw [if_neg (by omega), if_neg (by omega), if_pos ⟨k, hk, rfl⟩]
    simp [sr2lnkrtTuAsTDQUTgt]
  have h25 : loc (c + 25) = (B0 : ℤ) := by
    rw [hL (c + 25) (by omega) (by omega) (by omega)]; simp [sr2lnkrtTuAsTD13Ideal]
  have h35 : loc (c + 35) = (sr2lnkrtTuLayOW B0 : ℤ) := by
    rw [hL (c + 35) (by omega) (by omega) (by omega)]; simp [sr2lnkrtTuAsTD13Ideal]
  have hu5 : u.FiIB = sr2lnkrtTuFiIB pl.lab h.nT := by rw [hu]; exact hFi
  have hlo : q.numR * q.numJ = numR * numJ := by rw [hqNR, hqJ]
  have hfph := A.itmPH
  have hsig := A.sigG
  have hfnI := A.nI
  have hfnE := A.nE
  have hfpe := A.psEIc
  have hfpp := A.psPHc
  have hfpl := A.psLOc
  have hfpv := A.psLVc
  have hfox := A.oxnJ
  have hfst := A.stnJ
  have hfow := A.ow
  have hfvof := A.itmVOF
  have hfrcl := A.itmRCL
  have hfhv := A.itmHv
  have hfLm := A.nLm
  have hfHL := A.hdSrLen
  have hfph2 := A.phA
  refine ⟨h25,
    (by rw [Tv 26 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQTVals]; first | exact hqT | omega),
    (by rw [Tv 27 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQTVals]; first | exact (hqE.trans hfnE.symm) | omega),
    (by rw [Tv 12 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQTVals]; first | exact (hqI.trans hfnI.symm) | omega),
    hfLm,
    (h35.trans (by rw [hfow])),
    h54,
    (by rw [Tv 137 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQTVals]; first | exact N.e137 | omega),
    A.psPH,
    A.psLO,
    A.psLV,
    A.psST,
    A.psOX,
    (by rw [Tv 138 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQTVals]; first | exact N.e138 | omega),
    (by rw [Tv 139 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQTVals]; first | exact N.e139 | omega),
    (by rw [Tv 140 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQTVals]; first | exact N.e140 | omega),
    (by rw [Tv 141 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQTVals]; first | exact N.e141 | omega),
    (by rw [Tv 142 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQTVals]; first | exact N.e142 | omega),
    (by rw [Tv 143 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQTVals]; first | exact N.e143 | omega),
    (by rw [Tv 144 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQTVals]; first | exact N.e144 | omega),
    (by rw [Tv 145 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQTVals]; first | exact N.e145 | omega),
    (by rw [Tv 146 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQTVals]; exact_mod_cast N.e146),
    (by rw [Tv 147 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQTVals]; first | exact N.e147 | omega),
    (by rw [Tv 148 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQTVals]; first | exact N.e148 | omega),
    (by rw [Tv 149 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQTVals]; first | exact N.e149 | omega),
    (by rw [Tv 150 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQTVals]; first | exact N.e150 | omega),
    (by rw [Uv 151 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQUVals]; exact hu5),
    (by rw [Uv 152 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQUVals]; first | exact N.e152 | omega),
    (by rw [Uv 153 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQUVals]; first | exact N.e153 | omega),
    (by rw [Uv 102 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQUVals]; first | exact N.e102 | omega),
    (by rw [Uv 103 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQUVals]; first | exact N.e103 | omega),
    (by rw [Uv 104 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQUVals]; first | exact N.e104 | omega),
    (by rw [Uv 105 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQUVals]; first | exact N.e105 | omega),
    (by rw [Uv 155 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQUVals]; first | exact N.e155 | omega),
    (by rw [Uv 106 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQUVals]; first | exact N.e106 | omega),
    (by rw [Uv 157 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQUVals]; first | exact N.e157 | omega),
    (by rw [Uv 158 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQUVals]; first | exact N.e158 | omega),
    (by rw [Uv 159 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQUVals]; first | exact N.e159 | omega),
    (by rw [Uv 160 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQUVals]; first | exact N.e160 | omega),
    (by rw [Uv 108 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQUVals]; first | exact N.e108 | omega),
    (by rw [Uv 107 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQUVals]; first | exact N.e107 | omega),
    h61,
    h62,
    (by rw [Tv 60 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQTVals]; first | exact (hnGc.trans hsig.symm) | omega),
    (by rw [Tv 133 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQTVals]; first | exact (hqEc.trans hfpe.symm) | omega),
    (by rw [Tv 99 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQTVals]; first | exact (by omega) | omega),
    (by rw [Tv 100 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQTVals, Sr2lnkrtTuAsTDQTIn.numRJ]; rw [hqNR, hqJ]; have := hfpl; zify at this; omega),
    (by rw [Tv 101 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQTVals]; first | exact (hqLv.trans hfpv.symm) | omega),
    (by rw [Tv 125 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQTVals]; omega),
    (by rw [Tv 1 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQTVals]; omega),
    (by rw [Tv 51 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQTVals]; first | exact (hqV.trans hfvof.symm) | omega),
    (by rw [Tv 50 (by decide)]; simp [↓RamLib.litIte, sr2lnkrtTuAsTDQTVals]; first | exact (hqR.trans hfrcl.symm) | omega),
    (by rw [hfph, hPHa]; exact N.e147),
    hfhv,
    hfHL⟩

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
# ASM S3 c: `sr2lnkrtTuAsASMS3_hTie` (`ModSr2LayNestedKindRamTuAsASMS3c`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)
  {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
  (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
  (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
  (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
  (vofB rclB : ℕ → ℕ → ℕ → ℕ)

theorem sr2lnkrtTuAsASMS3_hTie {PH : ℕ} {c : ℕ} {done0 : List Sr2lnkrtTuChATab}
    {pl : Sr2lnkrtTuTLPl numR numJ nPv} {q : Sr2lnkrtTuAsTDQTIn} {u : Sr2lnkrtTuAsTDQUIn} {FiIB : ℕ}
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB
      (sr2lnkrtTuAsPL1S0 B0 z done0))
    (hdn : ∀ t' ∈ done0, t'.1 + t'.2.1 ≤ sr2lnkrtTuChAE B0 z)
    (hhT : h.nT = z.nT)
    (hqT : q.nT = h.nT) (hqE : q.nE = z.nE) (hqEnd : q.End = sr2lnkrtTuLayEnd B0 z)
    (hqV : q.VOF = sr2lnkrtTuLayVOF B0 z) (hqR : q.RCL = sr2lnkrtTuLayRCL B0 z) (hqI : q.nI = h.nI)
    (hqG : q.nTg = z.nTg)
    (hQc : sr2lnkrtTuAsWP2Qc csr PH q)
    (hnGc : q.nGc = sr2lnklG ent) (hcZ : q.cZ = F.nCls)
    (hu : u = ⟨q.nTg, q.nI, q.nT, q.nE, q.nGc, q.sigA, q.ibA, FiIB, q.lamB⟩)
    (hFi : FiIB = sr2lnkrtTuFiIB pl.lab h.nT) (hPHa : PHa = q.phA) :
    Sr2lnkrtTuAsTD12Pre c
      (sr2lnkrtTuAsASMIIdeal c q u B0 (sr2lnkrtTuLayOW B0) pl.ID pl.CRa pl.CJa) h B0 pl := by
  obtain ⟨hqNR, hqJ, -, -, -, -, -, -, -, hqNI, hqEc, hqLv⟩ := hQc
  have hA : Sr2lnkrtTuAsASMS3Fld h z B0 PHa (sr2lnkrtTuAsPL1S0 B0 z done0) (csr.eOff numR) (csr.lOff (numR * numJ)) F.nCls
      (sr2lnklG ent) numI pl := by
    subst hpl; exact sr2lnkrtTuAsASMS3_fld Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB _
  have hS0 : sr2lnkrtTuAsPL1S0 B0 z done0 = q.lamB + q.nTg := by
    rw [sr2lnkrtTuAsASMS3_S0 B0 z done0 hdn, hqG]
    show _ = q.End + (5 * q.nT + 2) + _
    rw [hqEnd, hqT, hhT]; rfl
  refine sr2lnkrtTuAsASMS3_pre hA hS0 hqT hqE hqEnd hqV hqR hqI hqNR hqJ hqEc hqLv hqNI hnGc hcZ hu hFi hPHa ?_ ?_ ?_ ?_
  · intro x h1 h2 h3
    simp [sr2lnkrtTuAsASMIIdeal, Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
  · simp [sr2lnkrtTuAsASMIIdeal]
  · simp [sr2lnkrtTuAsASMIIdeal]
  · simp [sr2lnkrtTuAsASMIIdeal]

end

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# FIN d (part 1): the PR record (`ModSr2LayNestedKindRamTuAsASMFd`)

`Sr2lnkrtTuAsASMFPRRes` = the fields of `WP1cPro` with NO producer yet (tag G: TP17 rfl ties `hz1 hz2 hz3 hz7 hz8 hz9 hzg hqJ hqK hqG hqP hqI hqT hqE hqOJ hqJO hqV hqR hqEnd hu hhdef hB0`,
producer: choice of `z q u h` (`TP17_zties/_qties/_hhdef`, `WP2Qc`); `hD`/`hG`: `WP3_hD` and `ASMP_hG` (atoms of `ASMP_pvB`); `hTie`: `ASMS3_hTie`).
`sr2lnkrtTuAsASMF_PR` builds `WP1cPro` from: the loader header `H`, the numerals `ASMLNum`, the place facts, `ASMPOut`, `hbA`, the EM facts, `ASMS2Out` (chain phase via `ASMEM_B6`) and `PRRes`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 16000000

namespace APSPResearch.Modular.SharedRows

open Light

structure Sr2lnkrtTuAsASMFPRRes
    (lim : Limits)
    (P' : Program)
    (d : ℕ)
    (μ loc : ℕ → ℤ)
    (Wc c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv : ℕ)
    (ePV : Sr2lnkrexE)
    (EDG nE CLS nT TUP N B0 : ℕ)
    (z : Sr2lnkrtTuSz)
    (pFr pB pIB : ℕ)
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
  hz1 : z.nT = nT
  hz2 : z.nE = nE
  hz3 : z.nW = 3 * nB
  hz7 : z.nInv = (numJ / nP + 1) * PA
  hz8 : z.nI = nTg / nF
  hz9 : z.nMK = nF * (nTg / nF)
  hzg : z.nTg = nTg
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
  hu : u = ⟨q.nTg, q.nI, q.nT, q.nE, q.nGc, q.sigA, q.ibA, FiIB, q.lamB⟩
  hhdef : h = { sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR with ex := sr2lnkrtTuAsWP1cEx Wc pl.ID z N nE EDG CLS (nTg / nF) nP pO q u }
  hB0 : B0 = TUP + 1 + 16 * nT
  hD : 3 + sr2lnkrexDep ePV ≤ Dpv
  hG : ∀ μ'' : ℕ → ℤ, (∀ a < Scr, μ'' a = μ a) → Sr2lnkrexG lim.word lim.space Scr Dpv (sr2lnkrtEdIn Scr [(P : ℤ), t, Scr] μ'') ePV [P, t, Scr] PV Tpv
  hTie : Sr2lnkrtTuAsTD12Pre c (sr2lnkrtTuAsASMIIdeal c q u B0 (sr2lnkrtTuLayOW B0) pl.ID pl.CRa pl.CJa) h B0 pl



end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# FIN e: the residual structure `Sr2lnkrtTuAsASMFRes` and `sr2lnkrtTuAsASMF_res` (`ModSr2LayNestedKindRamTuAsASMFe`)

`Sr2lnkrtTuAsASMFRes` (parameters: the 104 data fields of `Sr2lnkrtTuAsASMEZRes`, the run `Y`, `par`): every residual hypothesis, by bucket:
* B1 glue (tag G; producer `TP17_zties/_qties/_hhdef`, `WP2Qc`, `ASMS3_hTie`, `ASMP_hG`): `pr : Sr2lnkrtTuAsASMFPRRes` (the 22 TP17 ties, `hD hG hTie`), `hqW`, `hIDt hCRt hCJt` (`NU5_tabs`), `hp1 hp2 hJ1` (`NU5_ties`, `WP1_hJ1`).
* B2/B11 (L): `l : FResL` (`hAr` bucket S; `hDall` `ASMDep_hDall`), `hDpv : np + Dpv ≤ D` (`ASMLData.hnpD` + `Dpv ≤ polyBound`), `hEge : ChAE B0 z ≤ E` (`ASMPRes.hChE` + `ASMLData.hEge`).
* B4/B5 (P, EM): `p : FResP` (atoms), `p2 : FResP2` (`z.totW z.totN` etc. atoms).
* B6 (S): `hS7 ..`: not in this file (the chain-phase output `O : ASMS2Out` is a hypothesis of `sr2lnkrtTuAsASMF_res`, produced by `sr2lnkrtTuAsASMEM_B6` from `ASMS7Res`).
* B8 `TL`, B9 `BE`, `hLoc0` (`WP7b_loader`), B10 `BC hY1 TM habs`, `hnE0`: carried verbatim at the EZRes field type.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 16000000

namespace APSPResearch.Modular.SharedRows

open Light

structure Sr2lnkrtTuAsASMFRes (lim : Limits) (P' : Program) (d : ℕ) (μ0 : ℕ → ℤ) (args : List ℤ)
    (R : ℤ → (ℕ → ℤ) → Prop) (T0 i : ℕ) (Y : ℕ) (par : Sr2lnkrtTuAsWP1dPar)
    (Wc : ℕ)
    (loc : ℕ → ℤ)
    (μ1 : ℕ → ℤ)
    (c : ℕ)
    (M : ℕ)
    (P : ℕ)
    (numJ : ℕ)
    (nP : ℕ)
    (pO : ℕ)
    (Scr : ℕ)
    (t : ℕ)
    (Kc : ℕ)
    (nTg : ℕ)
    (nF : ℕ)
    (nB : ℕ)
    (PA : ℕ)
    (PV : ℕ)
    (pdiv : ℕ)
    (ppv : ℕ)
    (iDiv : ℕ)
    (iPow : ℕ)
    (iLog : ℕ)
    (Dpv : ℕ)
    (Tpv : ℕ)
    (ePV : Sr2lnkrexE)
    (EDG : ℕ)
    (nE : ℕ)
    (CLS : ℕ)
    (nT : ℕ)
    (TUP : ℕ)
    (N : ℕ)
    (B0 : ℕ)
    (z : Sr2lnkrtTuSz)
    (pFr : ℕ)
    (pB : ℕ)
    (pIB : ℕ)
    (Tfr : ℕ)
    (Tb : ℕ)
    (Tib : ℕ)
    (Mfr : (ℕ → ℤ) → Prop)
    (Mb : (ℕ → ℤ) → Prop)
    (Mt : (ℕ → ℤ) → Prop)
    (Mu : (ℕ → ℤ) → Prop)
    (q : Sr2lnkrtTuAsTDQTIn)
    (FiIB : ℕ)
    (u : Sr2lnkrtTuAsTDQUIn)
    (PB : ℕ)
    (D : ℕ)
    (E : ℕ)
    (done0 : List Sr2lnkrtTuChATab)
    (numR' : ℕ)
    (numJ' : ℕ)
    (nPv' : ℕ)
    (jFR : ℕ)
    (jPOOL : ℕ)
    (jPB : ℕ)
    (K : ℕ)
    (FR : ℕ)
    (POOL : ℕ)
    (h : Sr2lnkrtTuHv)
    (pl : Sr2lnkrtTuTLPl numR' numJ' nPv')
    (K2 : ℕ)
    (K3 : ℕ)
    (hb : ℕ)
    (Q0d : Sr2lnkrtTuAsTLFDat)
    (qf : ℕ → ℕ)
    (Zb : ℕ)
    (Λ : Sr2lnkrexrL)
    (ks : ℕ → ℕ)
    (dg : ℕ → ℕ)
    (Dm : ℕ)
    (pS : ℕ)
    (pG : ℕ)
    (fin : Stmt)
    (Tld : ℕ)
    (Tfin : ℕ)
    (cP : ℕ)
    (cF : ℕ)
    (Zc : ℕ)
    (Y1 : ℕ)
    (Q0 : ℕ)
    (nU : ℕ)
    (mE : ℕ)
    (nSE : ℕ)
    (nE2 : ℕ)
    (mL : ℕ)
    (nSL : ℕ)
    (nI : ℕ)
    (nT2 : ℕ)
    (cR : ℕ → ℕ)
    (cJ : ℕ → ℕ)
    (iE : ℕ)
    (ne : ℕ)
    (np : ℕ)
    (cE : ℕ)
    (dE : ℕ)
    (sb : ℕ)
    (RECE : ℕ)
    (numI : ℕ)
    (w : ℕ)
    (doneIB : List Sr2lnkrtTuChATab)
    (Lp1 : List Sr2lnkrtTuChAStg)
    (Lp2 : List Sr2lnkrtTuChAStg)
    (J1 : List (List ℕ)) : Type where
  hnE0 : 0 < nE
  hp1 : (sr2lnkrtTuTLL1 h z B0 pl).map Sr2lnkrtTuChAStg.p = Lp1.map Sr2lnkrtTuChAStg.p
  hp2 : (sr2lnkrtTuTLL2 B0 pl).map Sr2lnkrtTuChAStg.p = Lp2.map Sr2lnkrtTuChAStg.p
  hJ1 : J1 = sr2lnkrtTuAsTD11J c jFR jPOOL jPB K (sr2lnkrtTuAsTD11KdL1 h pl) 0
  pr : Sr2lnkrtTuAsASMFPRRes lim P' d μ1 loc Wc c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv ePV
    EDG nE CLS nT TUP N B0 z pFr pB pIB Tfr Tb Tib Mfr Mb Mt Mu q FiIB u PB D E done0 numR' numJ' nPv' jFR jPOOL jPB K FR POOL h pl K2 K3 hb Q0d qf
  hqW : q.Wc = Wc
  hIDt : pl.ID = sr2lnkrtTuChAID B0 z
  hCRt : pl.CRa = sr2lnkrtTuChACR B0 z
  hCJt : pl.CJa = sr2lnkrtTuChACJ B0 z
  l : Sr2lnkrtTuAsASMFResL h pl par B0 D E
  hDpv : np + Dpv ≤ D
  hEge : sr2lnkrtTuChAE B0 z ≤ E
  p : Sr2lnkrtTuAsASMFResP lim PB Y t Kc nTg nF nB PA numJ nP N nE EDG CLS (nTg / nF) B0 TUP P Scr PV z q u
  p2 : Sr2lnkrtTuAsASMFResP2 PB Y z
  TL : Sr2lnkrtTuAsTP15Tail lim P' d h z PB D B0 E Zb μ1 done0 Λ ks dg Dm pl pS pG
  BE : Sr2lnkrtTuAsWP7bBackEnd lim P' d μ1 c jFR jPOOL jPB K PB D B0 E 4 RECE TUP numI w h z pl done0 fin Tfin (fun σ => R (σ.loc 0) σ.mem)
  hLoc0 : Sr2lnkrtTuAsWP7bLoc c 4 loc RECE TUP numI w
  BC : Sr2lnkrtTuAsTP15BeCount nU mE nSE nE2 mL nSL nI nT2 (Zc * Y1) Q0 cR cJ
  hY1 : 1 ≤ Y1
  TM : Sr2lnkrtTuAsTP15Time (Tld + sr2lnkrtTuAsTP4Tpro nTg nF numJ nP Tpv + 3180) ((sr2lnkrtTuAsTP15JsFr c jFR jPOOL jPB K2 B0 P t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q).length + 2 + Tfr) (((sr2lnkrtTuAsTP15JsB c jFR jPOOL jPB K3 B0 P t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q).length + 2 + Tb) + ((sr2lnkrtTuAsWP1cJsIB c K3 jPB).length + 2 + Tib)) (sr2lnkrtTuAsTMT PB h z B0 pl Tfin) Tfin (sr2lnkrtTuBeT nU mE nSE nE2 mL nSL nI cR cJ nT2) ((Zc + 1) * (Y1 * Q0)) cP cF
  habs : (cP + cF + 102648) * ((Zc + 1) * (Y1 * Q0)) ≤ T0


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
# GL a: glue lemmas for the PR fields (`ModSr2LayNestedKindRamTuAsASMGLa`)

Prefix `sr2lnkrtTuAsASMGL`. Agent GL, 2026-12-24. No ASMF* file is edited. Part 2 (`qf`, `hID3`) is in `ASMGLb`.

## TABLE field -> lemma  (PR = `Sr2lnkrtTuAsWP1cPro`; chosen data below)

Chosen data (all explicit, N-uniform):
* `z := sr2lnkrtTuAsTP17z lab cn nE nB nF numJ nP PA nTg` (`= PSz lab cn nE nB (nTg/nF) nF numJ nP PA nTg`),
* `q := sr2lnkrtTuAsTP17q B0 z numR numJ nF Kc PA nTg TS EO EI ED LO LV PH psEIc lvN nGc Wc nIc`  (`hq : WP2Qc csr PH q` is `WP2_Qc_of`),
* `u := sr2lnkrtTuAsTP17u q FiIB`,
* `h := sr2lnkrtTuAsASMGLh ..` = `{ LayHv B0 z P t Kc FR nF nB PV PA (numJ/nP+1) 2 PA EDG POOL q.numR with ex := sr2lnkrtTuAsWP1cEx Wc pl.ID z N nE EDG CLS (nTg/nF) nP pO q u }`.
  **NOTE (correction to FIN's TABLE)**: PR's `hhdef` uses `WP1cEx` (slots 54, 6, 7 differ from `TP17h`'s `TDQEx`), so `h := TP17h ..` does NOT satisfy `hhdef`; use `ASMGLh`.
* `B0 := TUP + 1 + 16 * nT` (then `hB0` is `rfl`),
* `J1 := WP1J1 c jFR jPOOL jPB K h pl`, `Lp1 := WP1Lp1 hb'`, `Lp2 := WP1Lp2 hb'` with `hb' = hT` the tail base (`cfg.hb = hT`).

| PR field | lemma | status |
|---|---|---|
| `hz2 hz3 hz7 hz8 hz9 hzg` | `_hz2 _hz3 _hz7 _hz8 _hz9 _hzg` | proved, `rfl` |
| `hB0 : B0 = TUP+1+16*nT` | `_hB0` | proved, `rfl` for the chosen `B0` |
| `hqJ hqK hqG hqP hqI hqT hqE hqOJ hqJO hqV hqR hqEnd` | `_hqJ ..` | proved, `rfl` |
| `hu` | `_hu` | proved, `rfl` |
| `hhdef` | `_hhdef` | proved, `rfl` (for `ASMGLh`) |
| `hp1 hp2` | `_hp1 _hp2` from `Sr2lnkrtTuAsWP1dPTies pl hT` | proved; `PTies` at `NU5Pl` is `WP1d_pties_of (cfg.hb = hT)` |
| `hJ1` | `_hJ1` | proved, `rfl` |
| `hs : P + (M+14) < space` | `_hs` | proved from `ASMPG0.hsc`, `Hdr.hM hPP hScr`, `ASMP_np_ge` |
| `hw0` | `_hw0` | proved from `_hs`, `ASMPG0.hsw` |
| `hEs hCs` | `_hEs _hCs` | proved from `Hdr.hEDGlt hCLSlt`, `hPP`, `ASMPG0.hsc` |

`qf`, `Qf0`, `hID3`: see `ASMGLb`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 8000000

namespace APSPResearch.Modular.SharedRows

open Light

/-- The chosen header record (`WP1cEx` version, as in `Sr2lnkrtTuAsWP1cPro.hhdef`). -/
def sr2lnkrtTuAsASMGLh {numR' numJ' nPv' : ℕ} (B0 : ℕ) (z : Sr2lnkrtTuSz) (P t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO Wc : ℕ)
    (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn) (pl : Sr2lnkrtTuTLPl numR' numJ' nPv') : Sr2lnkrtTuHv :=
  { sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR with
    ex := sr2lnkrtTuAsWP1cEx Wc pl.ID z N nE EDG CLS (nTg / nF) nP pO q u }

section zq
variable {numR numJ nPv : ℕ} (lab : Sr2ltmLab numR numJ nPv) (cn : ℕ → ℕ) (nE nB nF numJ' nP PA nTg : ℕ)

end zq


section qq
variable (B0 : ℕ) (z : Sr2lnkrtTuSz) (numR numJ nF Kc PA nTg TS EO EI ED LO LV PH psEIc lvN nGc Wc nIc : ℕ)


end qq


/-! ### `hp1 hp2 hJ1` -/

theorem sr2lnkrtTuAsASMGL_hp1 {numR numJ nPv : ℕ} (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz) (B0 : ℕ)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) {hT : ℕ} (P : Sr2lnkrtTuAsWP1dPTies pl hT) :
    (sr2lnkrtTuTLL1 h z B0 pl).map Sr2lnkrtTuChAStg.p = (sr2lnkrtTuAsWP1Lp1 hT).map Sr2lnkrtTuChAStg.p := by
  simp [sr2lnkrtTuTLL1, sr2lnkrtTuAsWP1Lp1, sr2lnkrtTuAsWP1Lp, List.range'_succ, sr2lnkrtTuAsTLRps, sr2lnkrtTuAsTLRnl,
    sr2lnkrtTuAsTLRpk, sr2lnkrtTuAsTLRcp, sr2lnkrtTuAsTLRst, sr2lnkrtTuAsTLRcz, sr2lnkrtTuAsTLRsig, sr2lnkrtTuAsTLRtt,
    sr2lnkrtTuAsTLRitm, sr2lnkrtTuAsTLRed, sr2lnkrtTuAsTLRhd, sr2lnkrtTuAsTLRsr, P.p0, P.p1, P.p2, P.p3, P.p4, P.p5, P.p6,
    P.p7, P.p8, P.p9, P.p10, P.p11, P.p12, P.p13, P.p14, P.p15, P.p16, P.p17, P.p18, P.p19, P.p20, P.p21, P.p22, P.p23,
    P.p24, P.p25]

theorem sr2lnkrtTuAsASMGL_hp2 {numR numJ nPv : ℕ} (B0 : ℕ)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) {hT : ℕ} (P : Sr2lnkrtTuAsWP1dPTies pl hT) :
    (sr2lnkrtTuTLL2 B0 pl).map Sr2lnkrtTuChAStg.p = (sr2lnkrtTuAsWP1Lp2 hT).map Sr2lnkrtTuChAStg.p := by
  simp [sr2lnkrtTuTLL2, sr2lnkrtTuAsWP1Lp2, sr2lnkrtTuAsWP1Lp, List.range'_succ, sr2lnkrtTuAsTLRhd, sr2lnkrtTuAsTLRet,
    sr2lnkrtTuAsTLRgs, sr2lnkrtTuAsTLRrz, P.p27, P.p28, P.p29, P.p30, P.p31]

theorem sr2lnkrtTuAsASMGL_hJ1 {numR numJ nPv : ℕ} (c jFR jPOOL jPB K : ℕ) (h : Sr2lnkrtTuHv)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) :
    sr2lnkrtTuAsWP1J1 c jFR jPOOL jPB K h pl = sr2lnkrtTuAsTD11J c jFR jPOOL jPB K (sr2lnkrtTuAsTD11KdL1 h pl) 0 := rfl

/-! ### `hs hw0 hEs hCs` from the `Ok` facts (`ASMPG0`) and the loaded header -/





end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# FIN f: the PR ties from the GL lemmas (`ModSr2LayNestedKindRamTuAsASMFf`)

`sr2lnkrtTuAsASMF_PRRes` builds `Sr2lnkrtTuAsASMFPRRes` from the DEFINING EQUATIONS of the data choices (hypotheses `hzd hqd hud hhd hB0d`, `rfl` at the instantiation)
and the four remaining residuals (`hD hG hTie`, `hlab : lab.nT = nT`): all 22 TP17 ties are `rfl` (`ASMGL_hz2 .. _hhdef`, GL docstring); `z := TP17z lab cn ..`, `q := TP17q ..`, `u := TP17u q FiIB`,
`h := ASMGLh ..` (NOT `TP17h`, GL correction), `B0 := TUP + 1 + 16 nT`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 16000000

namespace APSPResearch.Modular.SharedRows

open Light



structure Sr2lnkrtTuAsASMFRes2 (lim : Limits) (P' : Program) (d : ℕ) (μ0 : ℕ → ℤ) (args : List ℤ)
    (R : ℤ → (ℕ → ℤ) → Prop) (T0 i : ℕ) (Y : ℕ) (par : Sr2lnkrtTuAsWP1dPar)
    (Wc : ℕ)
    (loc : ℕ → ℤ)
    (μ1 : ℕ → ℤ)
    (c : ℕ)
    (M : ℕ)
    (P : ℕ)
    (numJ : ℕ)
    (nP : ℕ)
    (pO : ℕ)
    (Scr : ℕ)
    (t : ℕ)
    (Kc : ℕ)
    (nTg : ℕ)
    (nF : ℕ)
    (nB : ℕ)
    (PA : ℕ)
    (PV : ℕ)
    (pdiv : ℕ)
    (ppv : ℕ)
    (iDiv : ℕ)
    (iPow : ℕ)
    (iLog : ℕ)
    (Dpv : ℕ)
    (Tpv : ℕ)
    (ePV : Sr2lnkrexE)
    (EDG : ℕ)
    (nE : ℕ)
    (CLS : ℕ)
    (nT : ℕ)
    (TUP : ℕ)
    (N : ℕ)
    (B0 : ℕ)
    (z : Sr2lnkrtTuSz)
    (pFr : ℕ)
    (pB : ℕ)
    (pIB : ℕ)
    (Tfr : ℕ)
    (Tb : ℕ)
    (Tib : ℕ)
    (Mfr : (ℕ → ℤ) → Prop)
    (Mb : (ℕ → ℤ) → Prop)
    (Mt : (ℕ → ℤ) → Prop)
    (Mu : (ℕ → ℤ) → Prop)
    (q : Sr2lnkrtTuAsTDQTIn)
    (FiIB : ℕ)
    (u : Sr2lnkrtTuAsTDQUIn)
    (PB : ℕ)
    (D : ℕ)
    (E : ℕ)
    (done0 : List Sr2lnkrtTuChATab)
    (numR' : ℕ)
    (numJ' : ℕ)
    (nPv' : ℕ)
    (jFR : ℕ)
    (jPOOL : ℕ)
    (jPB : ℕ)
    (K : ℕ)
    (FR : ℕ)
    (POOL : ℕ)
    (h : Sr2lnkrtTuHv)
    (pl : Sr2lnkrtTuTLPl numR' numJ' nPv')
    (K2 : ℕ)
    (K3 : ℕ)
    (hb : ℕ)
    (Q0d : Sr2lnkrtTuAsTLFDat)
    (qf : ℕ → ℕ)
    (Zb : ℕ)
    (Λ : Sr2lnkrexrL)
    (ks : ℕ → ℕ)
    (dg : ℕ → ℕ)
    (Dm : ℕ)
    (pS : ℕ)
    (pG : ℕ)
    (fin : Stmt)
    (Tld : ℕ)
    (Tfin : ℕ)
    (cP : ℕ)
    (cF : ℕ)
    (Zc : ℕ)
    (Y1 : ℕ)
    (Q0 : ℕ)
    (nU : ℕ)
    (mE : ℕ)
    (nSE : ℕ)
    (nE2 : ℕ)
    (mL : ℕ)
    (nSL : ℕ)
    (nI : ℕ)
    (nT2 : ℕ)
    (cR : ℕ → ℕ)
    (cJ : ℕ → ℕ)
    (iE : ℕ)
    (ne : ℕ)
    (np : ℕ)
    (cE : ℕ)
    (dE : ℕ)
    (sb : ℕ)
    (RECE : ℕ)
    (numI : ℕ)
    (w : ℕ)
    (doneIB : List Sr2lnkrtTuChATab)
    (Lp1 : List Sr2lnkrtTuChAStg)
    (Lp2 : List Sr2lnkrtTuChAStg)
    (J1 : List (List ℕ))
    (S0 : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ)
    (es : List ℕ) (hnc : 0 < nc) (hη : 0 ≤ η) (Ds : List Sr2lnkrexE) (tau : ℕ → ℕ)
    (lab : Sr2ltmLab numR' numJ' nPv') (cn : ℕ → ℕ) (numRq TS EO EI ED LO LV PH psEIc lvN nGc nIc : ℕ)
    : Type where
  hnE0 : 0 < nE
  hD : 3 + sr2lnkrexDep ePV ≤ Dpv
  hG : ∀ μ'' : ℕ → ℤ, (∀ a < Scr, μ'' a = μ1 a) → Sr2lnkrexG lim.word lim.space Scr Dpv (sr2lnkrtEdIn Scr [(P : ℤ), t, Scr] μ'') ePV [P, t, Scr] PV Tpv
  hTie : Sr2lnkrtTuAsTD12Pre c (sr2lnkrtTuAsASMIIdeal c q u B0 (sr2lnkrtTuLayOW B0) pl.ID pl.CRa pl.CJa) h B0 pl
  hlab : lab.nT = nT
  pt : Sr2lnkrtTuAsWP1dPTies pl hb
  hIDt : pl.ID = sr2lnkrtTuChAID B0 z
  hCRt : pl.CRa = sr2lnkrtTuChACR B0 z
  hCJt : pl.CJa = sr2lnkrtTuChACJ B0 z
  l : Sr2lnkrtTuAsASMFResL h pl par B0 D E
  hDpv : np + Dpv ≤ D
  hEge : sr2lnkrtTuChAE B0 z ≤ E
  p : Sr2lnkrtTuAsASMFResP lim PB Y t Kc nTg nF nB PA numJ nP N nE EDG CLS (nTg / nF) B0 TUP P Scr PV z q u
  p2 : Sr2lnkrtTuAsASMFResP2 PB Y z
  inst' : SrListInst q.numR numI numJ w
  /-- ASMR1BRes fixes the front bound to 4 * (N ^ TSK)^3.
  The tail bound Zb is independent of it. -/
  Zfront : ℕ
  s7 : Sr2lnkrtTuAsASMLive (W := lim.word) (S := lim.space) (Zb := Zfront) (Ds := Ds) lim P' d pB PB D B0 E z
    P t Kc FR nF nB PV PA EDG POOL numJ nP N nE CLS nTg pO tau Q0d hb μ1 Scr Dpv q u doneIB done0 nT pIB Tfr Tb Tib pl.CRa S0 L hk hL nc om η N es hnc hη numI w inst'
  TL : Sr2lnkrtTuAsTP15Tail lim P' d h z PB D B0 E Zb μ1 done0 Λ ks dg Dm pl pS pG
  BE : Sr2lnkrtTuAsWP7bBackEnd lim P' d μ1 c jFR jPOOL jPB K PB D B0 E 4 RECE TUP numI w h z pl done0 fin Tfin (fun σ => R (σ.loc 0) σ.mem)
  hLoc0 : Sr2lnkrtTuAsWP7bLoc c 4 loc RECE TUP numI w
  BC : Sr2lnkrtTuAsTP15BeCount nU mE nSE nE2 mL nSL nI nT2 (Zc * Y1) Q0 cR cJ
  hY1 : 1 ≤ Y1
  TM : Sr2lnkrtTuAsTP15Time (Tld + sr2lnkrtTuAsTP4Tpro nTg nF numJ nP Tpv + 3180) ((sr2lnkrtTuAsTP15JsFr c jFR jPOOL jPB K2 B0 P t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q).length + 2 + Tfr) (((sr2lnkrtTuAsTP15JsB c jFR jPOOL jPB K3 B0 P t Kc FR nF nB PV PA numJ nP EDG POOL N nE CLS nTg pO z q).length + 2 + Tb) + ((sr2lnkrtTuAsWP1cJsIB c K3 jPB).length + 2 + Tib)) (sr2lnkrtTuAsTMT PB h z B0 pl Tfin) Tfin (sr2lnkrtTuBeT nU mE nSE nE2 mL nSL nI cR cJ nT2) ((Zc + 1) * (Y1 * Q0)) cP cF
  habs : (cP + cF + 102648) * ((Zc + 1) * (Y1 * Q0)) ≤ T0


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
# WP5b (SZ9 / LOADER / PACKAGE side of the NU9 hypotheses) (`ModSr2LayNestedKindRamTuAsWP5bc`)

Prefix `sr2lnkrtTuAsWP5b`. Agent WP5b, 2026-12-24.

## DECISIONS / FINDINGS (for main)
1. `hnIeq : h.nI = numI` is dropped. NU9Hyp' (`Sr2lnkrtTuAsWP5bHyp`) has `hnIZb : h.nI <= Zb` instead; NU9b' (`sr2lnkrtTuAsWP5b_num`) re-proved with it
   (its only two uses were `pl.nI <= Zb`, `pl.nLm <= Zb`). Supply: `sr2lnkrtTuAsWP5b_hnI` (from `SZ.tight.totW_nI`, atom `hZa`, `hnIz`, `1 <= totW`).
   The PROLOGUE ties without `hnIeq` and without the false tie `nTg/nF = numI`: `sr2lnkrtTuAsWP5b_ties` (`Sr2lnkrtTuAsWP5bOut`, 32 facts; `TD16_hvf_ex` unchanged).
2. NU9's `hnEd : 9 * pl.nE <= SZnEd` is FALSE as stated: `sr2lnkrtTuAsSZI_all` fixes `nEd = (sr2lcEdges ..).card = nE`. Replaced in NU9Hyp' by `hnEd : pl.nE <= SZnEd`
   and `hZ0 : 16 * sr2lcPow SZC4 0 SZN SZE <= Zb` (was `8 *`); NU9b' derives `9 nE <= Zb` from it. With `Zb = Zc * Y1 >= (9 C1 + 100) N^E` and `C4 = 24 SZIM^7`: need `16 C4 <= Zc/N^E const` (WP6 choose Zc large).
3.
4. `hnE1 : 1 <= pl.nE` CANNOT be proved and the instance with NO edges (`nE = 0`) is LEGAL: `Sr2lcPre` only bounds `numR numI numJ` above and
   `sr2lcEdges inst pi F = {x | (inst.L x.1 x.2.1).Nonempty ∧ ...}` can be empty (e.g. all `L` empty, or `numR = 0`). `hnE1` is a hypothesis of
   `sr2lnkrtTuAsNU8_{ec,eg,er,en}_of`.
   Exact term: `hnE1 : 1 <= pl.nE` with `pl.nE = h.ex 1 = mu EDG = (sr2lcEdges inst pi F).card`.
5. `hnT1 : 1 <= h.nT` does NOT need an edge (`hxqT : forall q, etup (xq q) < h.nT` at `q = 0`): NU10 `_edge`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {numR numJ nPv : ℕ}

/-- The 32 non-`Hvf` PROLOGUE facts of `Sr2lnkrtTuAsWP5bHyp` (NU9a names, without `hnIeq`). -/
structure Sr2lnkrtTuAsWP5bOut (h : Sr2lnkrtTuHv) (numR numJ : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) : Prop where
  ps0v : h.ex 43 = pl.psEI.c
  ps1v : h.ex 44 = pl.psPH.c
  ps2v : h.ex 45 = pl.psLO.c
  ps3v : h.ex 46 = pl.psLV.c
  ps4v : h.ex 25 = pl.psST.c
  nlv : h.ex 4 = pl.nI
  eiv : h.ex 16 = pl.ei.Src
  edv : h.ex 17 = pl.ed.Src
  oxv : h.ex 41 = pl.ox.Tt ∧ h.ex 42 = pl.ox.nJ
  stv : h.ex 14 = pl.st.Tt ∧ h.ex 15 = pl.st.nJ
  phv : h.ex 18 = pl.ph.Src ∧ h.ex 21 = pl.ph.nC
  lov : h.ex 19 = pl.lo.Src ∧ h.ex 22 = pl.lo.nC
  lvv : h.ex 20 = pl.lv'.Src ∧ h.ex 23 = pl.lv'.nC
  sigv : h.ex 54 = pl.sig.N ∧ h.ex 24 = pl.sig.DD
  ttv : h.ex 6 = pl.CRa ∧ h.ex 7 = pl.CJa ∧ h.ex 8 = pl.OJa ∧ h.ex 9 = pl.sbA ∧ h.ex 10 = pl.tt.JB ∧ h.ex 11 = pl.tt.SG ∧ h.O = pl.OWa
  e47 : h.ex 47 = pl.eg.A
  e48 : h.ex 48 = pl.er.A
  e49 : h.ex 49 = pl.en.A
  e50 : h.ex 50 = pl.ec.A
  e6 : h.ex 6 = pl.CRa
  e7 : h.ex 7 = pl.CJa
  e9 : h.ex 9 = pl.sbA
  enR : h.nR = numR
  e15 : h.ex 15 = numJ
  e29 : h.ex 29 = pl.nP
  e1 : h.ex 51 = pl.srA
  e2 : h.ex 52 = pl.R0
  e3 : h.ex 4 = pl.nLm
  e4 : h.ex 21 = pl.cZ
  e5 : h.ex 22 = pl.DUMJ
  hdGsv_e2 : h.ex 53 = pl.gsA
  hdGsv_e4 : h.ex 1 = pl.nE



end

section Lem

theorem sr2lnkrtTuAsWP5b_hnI {N Zb totW totN totJ nI nW nInv nMK n : ℕ} {E : ℚ} {C : ℝ}
    (T : Sr2lnkrtTuSzTight N E C totW totN totJ nI nW nInv nMK) (hZ : sr2lcPow C 0 N E ≤ (Zb : ℝ))
    (h1 : 1 ≤ totW) (hle : n ≤ nI) : n ≤ Zb := by
  have a : nI ≤ totW * nI := Nat.le_mul_of_pos_left _ h1
  have b : ((totW * nI : ℕ) : ℝ) ≤ Zb := T.totW_nI.trans hZ
  have c : totW * nI ≤ Zb := by exact_mod_cast b
  omega

theorem sr2lnkrtTuAsWP5b_hw {N w Zb : ℕ} {wo E : ℚ} {C : ℝ} (hN : 1 ≤ N)
    (hord : 2 ^ w ≤ 32 * srExpSizeExact N wo) (hwo : 0 ≤ wo) (hwE : wo ≤ E) (hC : 4 ≤ C)
    (hZ : 8 * sr2lcPow C 0 N E ≤ (Zb : ℝ)) : 2 ^ w ≤ Zb := by
  have h1 : (srExpSizeExact N wo : ℝ) ≤ (N : ℝ) ^ (wo : ℝ) := srExpSizeExact_le_rpow hN hwo
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (N : ℝ) ^ (wo : ℝ) ≤ (N : ℝ) ^ (E : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by exact_mod_cast hwE)
  have h3 : (0 : ℝ) ≤ (N : ℝ) ^ (E : ℝ) := by positivity
  have h4 : ((2 ^ w : ℕ) : ℝ) ≤ 32 * (srExpSizeExact N wo : ℝ) := by exact_mod_cast hord
  have h5 : sr2lcPow C 0 N E = C * (N : ℝ) ^ (E : ℝ) := by simp [sr2lcPow]
  rw [h5] at hZ
  have h6 : ((2 ^ w : ℕ) : ℝ) ≤ Zb := by nlinarith
  exact_mod_cast h6

theorem sr2lnkrtTuAsWP5b_wo_le_E {S : Sr2NodeSpec} {L : Sr2LaySpec} (hset : Sr2StepSetup S L)
    (hF : Sr2StepFBound S) {η : ℚ} (hη : 0 < η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    0 ≤ S.w (es.map (srExchRate N)) ∧ S.w (es.map (srExchRate N)) ≤ sr2lnkraE S L η N es := by
  obtain ⟨parent, tt, htt, hinv⟩ := hset _ hdom
  have ex := sr2lnkre_exps hset hF hη hdom
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have i2 := hinv.G_lt
  have i3 := hinv.dk
  have i4 := hinv.k_pos
  have i5 := hinv.d_pos
  have i6 := hinv.w_lt
  have i8 := hinv.B_gt
  obtain ⟨_, _, _, e4, _⟩ := ex
  constructor <;> linarith

theorem sr2lnkrtTuAsWP5b_atoms {N Zb : ℕ} {E : ℚ} {C1 C3 C4 : ℝ} (hN : 1 ≤ N) (h1 : 0 ≤ C1) (h3 : 0 ≤ C3)
    (hC1 : C1 ≤ C4) (hC3 : C3 ≤ C4)
    (hbig : 16 * sr2lcPow C4 1 N E ≤ (Zb : ℝ)) :
    16 * sr2lcPow C4 0 N E ≤ (Zb : ℝ) ∧ sr2lcPow C4 1 N E ≤ (Zb : ℝ) ∧ sr2lcPow C3 0 N E ≤ (Zb : ℝ) ∧
      sr2lcPow C1 0 N E ≤ (Zb : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl : (0 : ℝ) ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hp : (0 : ℝ) ≤ (N : ℝ) ^ ((E : ℚ) : ℝ) := by positivity
  have hC4 : 0 ≤ C4 := le_trans h1 hC1
  have e0 : ∀ C : ℝ, sr2lcPow C 0 N E = C * (N : ℝ) ^ ((E : ℚ) : ℝ) := by intro C; simp [sr2lcPow]
  have e1 : sr2lcPow C4 1 N E = C4 * (Real.log (N : ℝ) + 1) * (N : ℝ) ^ ((E : ℚ) : ℝ) := by simp [sr2lcPow]
  have k1 : C4 * (N : ℝ) ^ ((E : ℚ) : ℝ) ≤ sr2lcPow C4 1 N E := by
    rw [e1]; nlinarith [mul_nonneg hC4 hp, mul_nonneg (mul_nonneg hC4 hp) hl]
  have k0 : 0 ≤ C4 * (N : ℝ) ^ ((E : ℚ) : ℝ) := mul_nonneg hC4 hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e0]; linarith
  · linarith
  · rw [e0]; nlinarith [mul_le_mul_of_nonneg_right hC3 hp]
  · rw [e0]; nlinarith [mul_le_mul_of_nonneg_right hC1 hp]

end Lem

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
# WP5d, layer 1: the N-slot design gap, the canonical `Free` data, the mask-rule combinators (`ModSr2LayNestedKindRamTuAsWP5da`)

Prefix `sr2lnkrtTuAsWP5d`. Agent WP5d, 2026-12-24.

## DECISION on the DESIGN GAP (`hsN hvN hsN' hvN' en_hsN en_hvN`)

(a) `en_hvN` (`nPv`): `h.nPv = h.PA` in `TP17h` (`nPv := PA`) and the instance box is `nPv = max nP (PA t) = PA t`
(`sr2lnkdNPv`, `Dims2Sz` line 209 `hPv`, from `sr2lnks_nP_lt`), so `en_snPv8 := 20` (header word 20 = `h.nPv`) and `en_hvN` is the hypothesis `h.nPv = nPv`
(`Sr2lnkrtTuAsWP5dGap.hnPv`; at the instance `h.nPv = PA = Γ.PA t = nPv`).
(b)
FIX (WP1 must add it to the primed prologue): a NEW extra slot **`ex 54` (header word `89 = 35 + 54`)**
(free in `TDQEx`: `54 ≤ i` is never set) set to `nW * Wc` where `nW` is the head local `a + 10` (`z.nW = 3 nB`, `TDQHead` index 10) and `Wc` a
program NUMERAL `= Γ.nktW` (a function of `(L, nc)`, same kind of literal as `DD = Wc*3*Kc`): the extra set is
`(a + 55 + 54, v (a + 10) *' k Wc)` in the phase-1 set block `TDQS0` (cost 5; `Expr.cost` of `v *' k`), i.e. `ex 54 = nW * Wc = 3 nB nktW = t*G*Kc*3*nktW = Γ.nktNPos t`.
Then `er_sN8 = en_sN8 = 89`. In my files: `sr2lnkrtTuAsWP5dH` = `TP17h` with `ex := fun i => if i = 54 then z.nW * Wc else TDQEx .. i`
(WP1's primed `TDQEx` just has to satisfy `ex 54 = nW * Wc`, nothing else changes; stage bodies read `.v (3 + 35 + 54)`).
Statement: `sr2lnkrtTuAsWP5d_hvN : Sr2lnkrtTuAsWP5dGap Γ t nPv Wc h → Hvf h off m dv 89 = Γ.nktNPos t` and `_hvPv : .. Hvf h off m dv 20 = nPv`.
(Same problem for the SIG stage `sN` slot of `TlSg` if it reads slot 35: check with the front chain; use slot 89 there.)

## Canonical `Fr` (`sr2lnkrtTuAsWP5dFr sg hb phSrc N Wm tT tE tP tR tF Λ wr0 wr1 wr2`): slots `er_sPV8 = 13, er_sN8 = en_sN8 = 89, en_snPv8 = 20, en_snP8 = 64, en_snJ8 = 50, en_sPOOL8 = 23, en_sPA8 = 16`
(proved `sr2lnkrtTuAsWP5d_Fr_slots : WP5cSlots Fr` and `_Fr_slotsD`), mask builders `er_eS8 = And (QB (9+K) eT eE) eP` (RS = Q ∩ P; `eT/eE/eP` = the sig builders of `sg`),
`en_eS8 = Ns eR eP (QB (9+K) eT eE)` (NS), `*_eF8 = QTDbE (7+K+4) Wn` (donor bit of the staged words at level `11+K`), times `er_tS8 = 40+tT+tE+tP+20`, `en_tS8 = tR+tP+(40+tT+tE)+120`,
`*_tF8 = QTDbT Wn N Wm`. `sg : Free` carries ONLY the sig tables (`sig_*`), `hb`/`phSrc` are the `meets` binder `hb` and the phase source (structural, from TP17).
Concrete sig tables: `sr2lnkrtTuAsWP5dSig L nc om ..` (Tab = `sr2lnkrfTab L nc om`, Meta = `sr2lnkrfMeta L nc`, WM0 = `sr2lnkreWF`, WM1 = `sr2lnkreWO`, E: `sr2lnkreWE0/WE1/HY`, FT=FP = `sr2lnkreFT`, FE = `sr2lnkreFF`).

## Mask rules (generic, proved here): `_pfq_app` (4-list rule to 6-list rule), `_rs` (hRS shape from `Fq_rsB` + value tie `hrs`), `_ns`, `_db` (from `QT_dbQ`, j = 4).
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

/-! ## 1. the N-slot -/


/-- Hypotheses on the header `h` under which `ex 54 = Γ.nktNPos t` and `nPv = h.nPv`. -/
structure Sr2lnkrtTuAsWP5dGap {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t nPv Wc : ℕ) (h : Sr2lnkrtTuHv) : Prop where
  hex54 : h.ex 54 = h.nW * Wc
  hWc : Wc = Γ.nktW
  hnW : h.nW = 3 * h.nB
  hnB : h.nB = t * sr2lnklG ent * Γ.Kc
  hnPv : h.nPv = nPv

theorem sr2lnkrtTuAsWP5d_ex54 {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {t nPv Wc : ℕ} {h : Sr2lnkrtTuHv}
    (G : Sr2lnkrtTuAsWP5dGap Γ t nPv Wc h) : h.ex 54 = Γ.nktNPos t := by
  rw [G.hex54, G.hnW, G.hnB, G.hWc]
  unfold Sr2lnklGeo.nktNPos; ring

theorem sr2lnkrtTuAsWP5d_hvN {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {t nPv Wc : ℕ} {h : Sr2lnkrtTuHv}
    (G : Sr2lnkrtTuAsWP5dGap Γ t nPv Wc h) (off m dv : ℕ) :
    sr2lnkrtTuHvf h off m dv 89 = Γ.nktNPos t := by
  have e : sr2lnkrtTuHvf h off m dv 89 = h.ex 54 := by simp [sr2lnkrtTuHvf]
  rw [e]; exact sr2lnkrtTuAsWP5d_ex54 G

theorem sr2lnkrtTuAsWP5d_hvPv {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} {t nPv Wc : ℕ} {h : Sr2lnkrtTuHv}
    (G : Sr2lnkrtTuAsWP5dGap Γ t nPv Wc h) (off m dv : ℕ) :
    sr2lnkrtTuHvf h off m dv 20 = nPv := by
  simpa [sr2lnkrtTuHvf] using G.hnPv



/-! ## 2. canonical `Free` -/

section Free
variable (sg : Sr2lnkrtTuAsWP5aFree) (Λ : Sr2lnkrexrL)

/-- The T-mask builder of the sig tables (receiver tag at levels `7+K`, `8+K`). -/
def sr2lnkrtTuAsWP5d_eT : ℕ → ℕ → Sr2lnkrexE :=
  sr2lnkrtTuNxTB sg.sig_TabT sg.sig_MetaT sg.sig_WM0T sg.sig_WM1T sg.sig_FT Λ sg.sig_WnT (3 + sr2lnkrtTuSlFR)
    (3 + sr2lnkrtTuSlnT) (3 + sr2lnkrtTuSlnF) (3 + sr2lnkrtTuSlnB) (7 + sr2lnkrtTuLayK) (8 + sr2lnkrtTuLayK)

/-- The E-mask builder. -/
def sr2lnkrtTuAsWP5d_eE : ℕ → ℕ → Sr2lnkrexE :=
  sr2lnkrtTuNxEB sg.sig_TabE sg.sig_MetaE sg.sig_WM0E sg.sig_WM1E sg.sig_HYE sg.sig_FE Λ sg.sig_WnE (3 + sr2lnkrtTuSlFR)
    (3 + sr2lnkrtTuSlnT) (3 + sr2lnkrtTuSlnF) (3 + sr2lnkrtTuSlnB) (8 + sr2lnkrtTuLayK)

/-- The P-mask builder (donor tag at levels `10+K`, `12+K`). -/
def sr2lnkrtTuAsWP5d_eP : ℕ → ℕ → Sr2lnkrexE :=
  sr2lnkrtTuNxTB sg.sig_TabP sg.sig_MetaP sg.sig_WM0P sg.sig_WM1P sg.sig_FP Λ sg.sig_WnP (3 + sr2lnkrtTuSlFR)
    (3 + sr2lnkrtTuSlnT) (3 + sr2lnkrtTuSlnF) (3 + sr2lnkrtTuSlnB) (10 + sr2lnkrtTuLayK) (12 + sr2lnkrtTuLayK)

/-- **The canonical `Free`**: slots and builders fixed, sig tables from `sg`. -/
def sr2lnkrtTuAsWP5dFr (hb phSrc N Wm tT tE tP tR tF : ℕ) (wr0 wr1 wr2 : List ℕ) : Sr2lnkrtTuAsWP5aFree :=
  { sg with
    cfg_hb := hb
    cfg_phSrc := phSrc
    er_sPV8 := 13
    er_sN8 := 89
    er_tS8 := 40 + tT + tE + tP + 20
    er_tF8 := tF
    er_eS8 := fun ℓ lp => sr2lnkrtTuNxAnd (sr2lnkrtTuNxQB (9 + sr2lnkrtTuLayK) (sr2lnkrtTuAsWP5d_eT sg Λ)
      (sr2lnkrtTuAsWP5d_eE sg Λ)) (sr2lnkrtTuAsWP5d_eP sg Λ) ℓ lp
    er_eF8 := fun ℓ lp => sr2lnkrtTuAsQTDbE (7 + sr2lnkrtTuLayK + 4) sg.sig_WnT ℓ lp
    en_sPOOL8 := 23
    en_sPA8 := 16
    en_snPv8 := 20
    en_sN8 := 89
    en_snP8 := 64
    en_snJ8 := 50
    en_tS8 := tR + tP + (40 + tT + tE) + 120
    en_tF8 := tF
    en_eS8 := fun ℓ lp => sr2lnkrtTuNxNs (sr2lnkrtTuNxRlB wr0 wr1 wr2 Λ sg.sig_WnT) (sr2lnkrtTuAsWP5d_eP sg Λ)
      (sr2lnkrtTuNxQB (9 + sr2lnkrtTuLayK) (sr2lnkrtTuAsWP5d_eT sg Λ) (sr2lnkrtTuAsWP5d_eE sg Λ)) ℓ lp
    en_eF8 := fun ℓ lp => sr2lnkrtTuAsQTDbE (7 + sr2lnkrtTuLayK + 4) sg.sig_WnT ℓ lp }

theorem sr2lnkrtTuAsWP5d_Fr_slots (hb phSrc N Wm tT tE tP tR tF : ℕ) (wr0 wr1 wr2 : List ℕ) :
    Sr2lnkrtTuAsWP5cSlots (sr2lnkrtTuAsWP5dFr sg Λ hb phSrc N Wm tT tE tP tR tF wr0 wr1 wr2) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩


end Free

/-- **The concrete sig tables** of the instance `(L, nc, om)` (numeric fields `J Wm Rm M X wm wm0 wm1 wy Wn` are the explicit choice `nu`). -/
structure Sr2lnkrtTuAsWP5dNum : Type where
  J : ℕ
  Wm : ℕ
  Rm : ℕ
  M : ℕ
  X : ℕ
  wm : ℕ
  wm0 : ℕ
  wm1 : ℕ
  wy : ℕ
  Wn : ℕ

/-- The sig data of `Free` (all stage fields are filled by `sr2lnkrtTuAsWP5dFr`; here dummies). -/
def sr2lnkrtTuAsWP5dSig (L : Sr2LaySpec) (nc : ℕ) (om : Sr2lnkxOm L nc) (nu : Sr2lnkrtTuAsWP5dNum) :
    Sr2lnkrtTuAsWP5aFree where
  cfg_hb := 0
  cfg_phSrc := 0
  er_sPV8 := 13
  er_sN8 := 89
  er_tS8 := 0
  er_tF8 := 0
  er_eS8 := fun _ _ => .c 0
  er_eF8 := fun _ _ => .c 0
  en_sPOOL8 := 23
  en_sPA8 := 16
  en_snPv8 := 20
  en_sN8 := 89
  en_snP8 := 64
  en_snJ8 := 50
  en_tS8 := 0
  en_tF8 := 0
  en_eS8 := fun _ _ => .c 0
  en_eF8 := fun _ _ => .c 0
  sig_FT := sr2lnkreFT L nc
  sig_TabT := sr2lnkrfTab L nc om
  sig_MetaT := sr2lnkrfMeta L nc
  sig_WM0T := sr2lnkreWF L nc
  sig_WM1T := sr2lnkreWO L nc
  sig_JT := nu.J
  sig_WmT := nu.Wm
  sig_RmT := nu.Rm
  sig_MT := nu.M
  sig_WnT := nu.Wn
  sig_XT := nu.X
  sig_wmT := nu.wm
  sig_wm0T := nu.wm0
  sig_wm1T := nu.wm1
  sig_FP := sr2lnkreFT L nc
  sig_TabP := sr2lnkrfTab L nc om
  sig_MetaP := sr2lnkrfMeta L nc
  sig_WM0P := sr2lnkreWF L nc
  sig_WM1P := sr2lnkreWO L nc
  sig_JP := nu.J
  sig_WmP := nu.Wm
  sig_RmP := nu.Rm
  sig_MP := nu.M
  sig_WnP := nu.Wn
  sig_XP := nu.X
  sig_wmP := nu.wm
  sig_wm0P := nu.wm0
  sig_wm1P := nu.wm1
  sig_FE := sr2lnkreFF L nc
  sig_TabE := sr2lnkrfTab L nc om
  sig_MetaE := sr2lnkrfMeta L nc
  sig_WM0E := sr2lnkreWE0 L nc
  sig_WM1E := sr2lnkreWE1 L nc
  sig_HYE := sr2lnkreHY L nc
  sig_JE := nu.J
  sig_WmE := nu.Wm
  sig_RmE := nu.Rm
  sig_ME := nu.M
  sig_WnE := nu.Wn
  sig_XE := nu.X
  sig_wmE := nu.wm
  sig_wm0E := nu.wm0
  sig_wm1E := nu.wm1
  sig_wyE := nu.wy

/-! ## 3. mask-rule combinators -/

section Rules

theorem sr2lnkrtTuAsWP5d_pfq_app {PB D A n H K : ℕ} {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {m dv : ℕ} {off : ℕ → ℕ}
    {pf : ℕ → List ℕ} (ys : ℕ → List ℕ) {W : ℤ} {S : ℕ} {eS : ℕ → ℕ → Sr2lnkrexE} {N : ℕ} {val : ℕ → ℕ → ℕ} {t : ℕ}
    (h : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ _ _ env => Sr2lnkrtTuNxB W S PB D ν eS env N (val τ) t) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off (fun τ => pf τ ++ ys τ)
      fun ν τ _ _ env => Sr2lnkrtTuNxB W S PB D ν eS env N (val τ) t := by
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  have := h ν hh hk τ hτ ρ hρ f hf xs hxs
  show Sr2lnkrtTuNxB W S PB D ν eS (xs ++ (pf τ ++ ys τ)) N (val τ) t
  rw [← List.append_assoc]
  exact Sr2lnkrtTuNxB.sr2lnkrtTuNx_app this (ys τ)

/-- **`hRS` shape**: `RS = Q ∩ P` from the three mask rules (any pf with the flag at index 2). -/
theorem sr2lnkrtTuAsWP5d_rs {W : ℤ} {S PB D A n H K : ℕ} {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {off : ℕ → ℕ}
    {mb dv mk : ℕ} {pf : ℕ → List ℕ} {bb : ℕ → Bool} {eT eE eP : ℕ → ℕ → Sr2lnkrexE}
    {T E Pm rs : ℕ → ℕ → Bool} {tT tE tP : ℕ}
    (hpf : ∀ τ, (pf τ).getD 2 0 = if bb τ then 1 else 0) (hpl : ∀ τ, 3 ≤ (pf τ).length)
    (hW1 : (1 : ℤ) ≤ W)
    (hT : Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eT env mk (fun p => if T τ p then 1 else 0) tT)
    (hE : Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eE env mk (fun p => if E τ p then 1 else 0) tE)
    (hP : Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eP env mk (fun p => if Pm τ p then 1 else 0) tP)
    (hrs : ∀ τ < mb, ∀ p < mk, ((if bb τ then E τ p else T τ p) && Pm τ p) = rs τ p) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν (sr2lnkrtTuNxAnd (sr2lnkrtTuNxQB (9 + K) eT eE) eP) env mk
        (fun p => if rs τ p then 1 else 0) (40 + tT + tE + tP + 20) :=
  sr2lnkrtTuAsNU5_pfq_congr
    (v := fun τ p => if ((if bb τ then E τ p else T τ p) && Pm τ p) = true then 1 else 0)
    (sr2lnkrtTuFq_rsB hpf hpl hW1 hT hE hP)
    (fun τ hτ p hp => by rw [hrs τ hτ p hp])

/-- **`hns` shape**: `NS = R ∧ ¬P ∧ ¬Q`. -/
theorem sr2lnkrtTuAsWP5d_ns {W : ℤ} {S PB D A n H K : ℕ} {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {off : ℕ → ℕ}
    {mb dv mk : ℕ} {pf : ℕ → List ℕ} {bb : ℕ → Bool} {eT eE eP eR : ℕ → ℕ → Sr2lnkrexE}
    {T E Pm Rm ns : ℕ → ℕ → Bool} {tT tE tP tR : ℕ}
    (hpf : ∀ τ, (pf τ).getD 2 0 = if bb τ then 1 else 0) (hpl : ∀ τ, 3 ≤ (pf τ).length)
    (hW1 : (1 : ℤ) ≤ W)
    (hT : Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eT env mk (fun p => if T τ p then 1 else 0) tT)
    (hE : Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eE env mk (fun p => if E τ p then 1 else 0) tE)
    (hP : Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eP env mk (fun p => if Pm τ p then 1 else 0) tP)
    (hR : Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν eR env mk (fun p => if Rm τ p then 1 else 0) tR)
    (hns : ∀ τ < mb, ∀ p < mk, (Rm τ p && !Pm τ p && !(if bb τ then E τ p else T τ p)) = ns τ p) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν (sr2lnkrtTuNxNs eR eP (sr2lnkrtTuNxQB (9 + K) eT eE)) env mk
        (fun p => if ns τ p then 1 else 0) (tR + tP + (40 + tT + tE) + 120) :=
  sr2lnkrtTuAsNU5_pfq_congr
    (v := fun τ p => if (Rm τ p && !Pm τ p && !(if bb τ then E τ p else T τ p)) = true then 1 else 0)
    (sr2lnkrtTuFq_nsB hpf hpl hW1 hT hE hP hR)
    (fun τ hτ p hp => by rw [hns τ hτ p hp])

/-- **`hF` shape**: the donor-bit mask at level `7 + K + 4` (`dw` at index 4 of the 6-list). -/
theorem sr2lnkrtTuAsWP5d_db {W : ℤ} {S PB D A n H K : ℕ} {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {off : ℕ → ℕ}
    {mb dv N Wn nW Wm M : ℕ} {pf : ℕ → List ℕ} {dw : ℕ → ℕ} {wd : ℕ → ℕ → ℕ} {fb : ℕ → ℕ → Bool}
    (hpf : ∀ τ, (pf τ).getD 4 0 = dw τ) (hpl : ∀ τ, 4 < (pf τ).length)
    (hW1 : 1 ≤ Wn) (hN : N ≤ nW * Wn)
    (hwd : ∀ τ < mb, ∀ i < nW, μ (dw τ + i) = wd τ i)
    (hKeep : ∀ τ < mb, Sr2lnkrtTuKeep PB D A n H K (dw τ) nW)
    (hwm : ∀ τ < mb, ∀ i < nW, wd τ i ≤ Wm)
    (hDS : ∀ τ < mb, dw τ + nW ≤ S) (hSW : (S : ℤ) ≤ W) (hMW : (M : ℤ) ≤ W)
    (hM : ∀ τ < mb, 16 * (Wm + 2 ^ Wn + N + 4) + Wn + dw τ + nW + 2 ≤ M)
    (hbit : ∀ τ < mb, ∀ p < N, sr2lnkrtTuNxDbV Wn (wd τ) p = if fb τ p then 1 else 0) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off pf fun ν τ _ _ env =>
      Sr2lnkrtTuNxB W S PB D ν (fun ℓ lp => sr2lnkrtTuAsQTDbE (7 + K + 4) Wn ℓ lp) env N
        (fun p => if fb τ p then 1 else 0) (sr2lnkrtTuAsQTDbT Wn N Wm) :=
  sr2lnkrtTuAsNU5_pfq_congr
    (v := fun τ p => sr2lnkrtTuNxDbV Wn (wd τ) p)
    (sr2lnkrtTuAsQT_dbQ (j := 4) hpf hpl hW1 hN hwd hKeep hwm hDS hSW hMW hM)
    hbit

end Rules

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
# WP5d, layer 2: the reduced residual `Sr2lnkrtTuAsWP5dPar` (as theorem premises) and `sr2lnkrtTuAsWP5d_toPar` (`ModSr2LayNestedKindRamTuAsWP5db`)

Prefix `sr2lnkrtTuAsWP5d`. Agent WP5d.
`sr2lnkrtTuAsWP5d_toPar` : `Sr2lnkrtTuAsWP5cPar .. Fr` from (i) the unchanged WP5c-Par fields (copied), (ii) `Fr = sr2lnkrtTuAsWP5dFr ..` (canonical data),
(iii) the N-gap hypothesis `Sr2lnkrtTuAsWP5dGap Γ t nPv Wc h` (slot 89 / header 20), (iv) the 6-list mask rules in INDICATOR form (T, E, P, and R for NS) at `pf6` plus the set-ties `er_hrs en_hns`
(`sr2lnkrtTuAsWP5d_rs/_ns` do the rest) and (v) for the donor bit (`hF`, `en_hF`): staged word content `hwd`, `Keep`, bounds, `hbit` (`sr2lnkrtTuAsTLD_hdb`).
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

section

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)
  {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
  (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
  (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
  (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
  (vofB rclB : ℕ → ℕ → ℕ → ℕ)
  (lim : Limits) (P : Program) (d PB D E Zb : ℕ) (done0 : List Sr2lnkrtTuChATab)
  (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) (pS pG : ℕ)
  (pl : Sr2lnkrtTuTLPl numR numJ nPv) (w8 : ℕ → ℕ → ℕ)


/-- The six-slot prefix of a per-edge stage (`te` = the stage's tuple map). -/
def sr2lnkrtTuAsWP5d_pf6 {numR numJ nPv : ℕ} (pl : Sr2lnkrtTuTLPl numR numJ nPv) (h : Sr2lnkrtTuHv) (te : ℕ → ℕ) :
    ℕ → List ℕ := fun q => [pl.xv (te q), pl.κv (te q), sr2lnkrtTuAsTMBbf pl (te q), pl.lv (te q), h.DWE + q * h.nW, pl.k1 (te q)]

theorem sr2lnkrtTuAsWP5d_pf6_get2 {numR numJ nPv : ℕ} (pl : Sr2lnkrtTuTLPl numR numJ nPv) (h : Sr2lnkrtTuHv) (te : ℕ → ℕ) (q : ℕ) :
    (sr2lnkrtTuAsWP5d_pf6 pl h te q).getD 2 0 = if pl.bb (te q) then 1 else 0 := by
  simp [sr2lnkrtTuAsWP5d_pf6, sr2lnkrtTuAsTMBbf]

theorem sr2lnkrtTuAsWP5d_pf6_get4 {numR numJ nPv : ℕ} (pl : Sr2lnkrtTuTLPl numR numJ nPv) (h : Sr2lnkrtTuHv) (te : ℕ → ℕ) (q : ℕ) :
    (sr2lnkrtTuAsWP5d_pf6 pl h te q).getD 4 0 = h.DWE + q * h.nW := by
  simp [sr2lnkrtTuAsWP5d_pf6]

theorem sr2lnkrtTuAsWP5d_pf6_len {numR numJ nPv : ℕ} (pl : Sr2lnkrtTuTLPl numR numJ nPv) (h : Sr2lnkrtTuHv) (te : ℕ → ℕ) (q : ℕ) :
    (sr2lnkrtTuAsWP5d_pf6 pl h te q).length = 6 := by
  simp [sr2lnkrtTuAsWP5d_pf6]

/-- A block-decode rule of a stage after the stage-`n` tables (`n = 21` er, `22` en). -/
def sr2lnkrtTuAsWP5d_Rule (PB D B0 E : ℕ) (μ0 : ℕ → ℤ) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) (done0 : List Sr2lnkrtTuChATab) (n A : ℕ) (te : ℕ → ℕ)
    (Pr : (ℕ → ℤ) → ℕ → ℕ → ℕ → List ℕ → Prop) : Prop :=
  ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) n done0) →
    Sr2lnkrtTuPfQ PB D A pl.nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h pl.psID.A pl.nE 1) μ pl.nE 1 (fun c => c)
      (sr2lnkrtTuAsWP5d_pf6 pl h te) Pr

theorem sr2lnkrtTuAsWP5d_toPar (Fr : Sr2lnkrtTuAsWP5aFree)
    (sg : Sr2lnkrtTuAsWP5aFree) (hb phSrc Nn Wm tT tE tP tR tF : ℕ) (wr0 wr1 wr2 : List ℕ)
    (hFr : Fr = sr2lnkrtTuAsWP5dFr sg Λ hb phSrc Nn Wm tT tE tP tR tF wr0 wr1 wr2)
    (Wc : ℕ) (G : Sr2lnkrtTuAsWP5dGap Γ t nPv Wc h)
    (hW1 : (1 : ℤ) ≤ lim.word) (hSW : (lim.space : ℤ) ≤ lim.word)
    (Ter Eer Per Ten Een Pen Ren : ℕ → ℕ → Bool) (er_wd en_wd : ℕ → ℕ → ℕ) (M : ℕ) (hMW : (M : ℤ) ≤ lim.word)
    (hNn : Nn = Γ.nktNPos t) (hWnT : sg.sig_WnT = Γ.nktW)
    (hNW : Γ.nktNPos t ≤ h.nW * sg.sig_WnT)
    (htF : tF = sr2lnkrtTuAsQTDbT sg.sig_WnT (Γ.nktNPos t) Wm)
    (er_hT : sr2lnkrtTuAsWP5d_Rule PB D B0 E μ0 h z pl done0 21 pl.er.A pl.er.te
      fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν (sr2lnkrtTuAsWP5d_eT sg Λ) env (Γ.nktNPos t) (fun p => if Ter q p then 1 else 0) tT)
    (er_hE : sr2lnkrtTuAsWP5d_Rule PB D B0 E μ0 h z pl done0 21 pl.er.A pl.er.te
      fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν (sr2lnkrtTuAsWP5d_eE sg Λ) env (Γ.nktNPos t) (fun p => if Eer q p then 1 else 0) tE)
    (er_hP : sr2lnkrtTuAsWP5d_Rule PB D B0 E μ0 h z pl done0 21 pl.er.A pl.er.te
      fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν (sr2lnkrtTuAsWP5d_eP sg Λ) env (Γ.nktNPos t) (fun p => if Per q p then 1 else 0) tP)
    (er_hrs : ∀ q < pl.nE, ∀ p < Γ.nktNPos t, ((if pl.bb (pl.er.te q) then Eer q p else Ter q p) && Per q p) = sr2lnkrtTuAsNU11_rs8 Γ Z t fp π xq q p)
    (en_hT : sr2lnkrtTuAsWP5d_Rule PB D B0 E μ0 h z pl done0 22 pl.en.A pl.en.te
      fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν (sr2lnkrtTuAsWP5d_eT sg Λ) env (Γ.nktNPos t) (fun p => if Ten q p then 1 else 0) tT)
    (en_hE : sr2lnkrtTuAsWP5d_Rule PB D B0 E μ0 h z pl done0 22 pl.en.A pl.en.te
      fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν (sr2lnkrtTuAsWP5d_eE sg Λ) env (Γ.nktNPos t) (fun p => if Een q p then 1 else 0) tE)
    (en_hP : sr2lnkrtTuAsWP5d_Rule PB D B0 E μ0 h z pl done0 22 pl.en.A pl.en.te
      fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν (sr2lnkrtTuAsWP5d_eP sg Λ) env (Γ.nktNPos t) (fun p => if Pen q p then 1 else 0) tP)
    (en_hR : sr2lnkrtTuAsWP5d_Rule PB D B0 E μ0 h z pl done0 22 pl.en.A pl.en.te
      fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν (sr2lnkrtTuNxRlB wr0 wr1 wr2 Λ sg.sig_WnT) env (Γ.nktNPos t) (fun p => if Ren q p then 1 else 0) tR)
    (en_hns : ∀ q < pl.nE, ∀ p < Γ.nktNPos t, (Ren q p && !Pen q p && !(if pl.bb (pl.en.te q) then Een q p else Ten q p)) = sr2lnkrtTuAsWP5a_nsMask Γ Z t fp π xq q p)
    (er_hwd : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 21 done0) →
      ∀ q < pl.nE, ∀ i < h.nW, μ (h.DWE + q * h.nW + i) = er_wd q i)
    (er_hKeep : ∀ q < pl.nE, Sr2lnkrtTuKeep PB D pl.er.A pl.nE B0 sr2lnkrtTuLayK (h.DWE + q * h.nW) h.nW)
    (er_hwm : ∀ q < pl.nE, ∀ i < h.nW, er_wd q i ≤ Wm)
    (er_hDS : ∀ q < pl.nE, h.DWE + q * h.nW + h.nW ≤ lim.space)
    (er_hM : ∀ q < pl.nE, 16 * (Wm + 2 ^ sg.sig_WnT + Γ.nktNPos t + 4) + sg.sig_WnT + (h.DWE + q * h.nW) + h.nW + 2 ≤ M)
    (er_hbit : ∀ q < pl.nE, ∀ p < Γ.nktNPos t, sr2lnkrtTuNxDbV sg.sig_WnT (er_wd q) p = if sr2lnkrtTuAsNU11_fb8 Γ t fp π xq q p then 1 else 0)
    (en_hwd : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 22 done0) →
      ∀ q < pl.nE, ∀ i < h.nW, μ (h.DWE + q * h.nW + i) = en_wd q i)
    (en_hKeep : ∀ q < pl.nE, Sr2lnkrtTuKeep PB D pl.en.A pl.nE B0 sr2lnkrtTuLayK (h.DWE + q * h.nW) h.nW)
    (en_hwm : ∀ q < pl.nE, ∀ i < h.nW, en_wd q i ≤ Wm)
    (en_hDS : ∀ q < pl.nE, h.DWE + q * h.nW + h.nW ≤ lim.space)
    (en_hM : ∀ q < pl.nE, 16 * (Wm + 2 ^ sg.sig_WnT + Γ.nktNPos t + 4) + sg.sig_WnT + (h.DWE + q * h.nW) + h.nW + 2 ≤ M)
    (en_hbit : ∀ q < pl.nE, ∀ p < Γ.nktNPos t, sr2lnkrtTuNxDbV sg.sig_WnT (en_wd q) p = if sr2lnkrtTuAsNU11_fb8 Γ t fp π xq q p then 1 else 0)
    (hks : ks = Γ.ks)
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0))
    (hcfg : cfg = sr2lnkrtTuAsNU11_cfg { hb := Fr.cfg_hb, Zb := Zb, phSrc := Fr.cfg_phSrc, ec_FT := (sr2lnkrtTuAsNU11_ecFT Γ), ec_FA := (sr2lnkrtTuAsNU11_FA Γ), ec_wm := (sr2lnkrtTuAsNU11_wm Γ Z), ec_X := Zb, eg_FT := (sr2lnkrtTuAsNU11_egFT Γ Z), eg_FA := (sr2lnkrtTuAsNU11_FA Γ), eg_wm := (sr2lnkrtTuAsNU11_wm Γ Z), eg_X := Zb, eg_HY := (sr2lnkrtTuAsNU11_HY Γ Z), er_X := Zb, er_N8 := (Γ.nktNPos t), er_Cb8 := (Γ.nktNPos t), er_Y8 := (Γ.PV t), er_sPV8 := Fr.er_sPV8, er_sN8 := Fr.er_sN8, er_tS8 := Fr.er_tS8, er_tF8 := Fr.er_tF8, er_eS8 := Fr.er_eS8, er_eF8 := Fr.er_eF8, en_X := Zb, en_N8 := (Γ.nktNPos t), en_Y8 := (max nP (Γ.PA t)), en_sPOOL8 := Fr.en_sPOOL8, en_sPA8 := Fr.en_sPA8, en_snPv8 := Fr.en_snPv8, en_sN8 := Fr.en_sN8, en_snP8 := Fr.en_snP8, en_snJ8 := Fr.en_snJ8, en_tS8 := Fr.en_tS8, en_tF8 := Fr.en_tF8, en_eS8 := Fr.en_eS8, en_eF8 := Fr.en_eF8 } { sig_FT := Fr.sig_FT, sig_TabT := Fr.sig_TabT, sig_MetaT := Fr.sig_MetaT, sig_WM0T := Fr.sig_WM0T, sig_WM1T := Fr.sig_WM1T, sig_WmT := Fr.sig_WmT, sig_RmT := Fr.sig_RmT, sig_WnT := Fr.sig_WnT, sig_mkT := (Γ.nktNPos t), sig_XT := Fr.sig_XT, sig_wmT := Fr.sig_wmT, sig_wm0T := Fr.sig_wm0T, sig_wm1T := Fr.sig_wm1T, sig_FP := Fr.sig_FP, sig_TabP := Fr.sig_TabP, sig_MetaP := Fr.sig_MetaP, sig_WM0P := Fr.sig_WM0P, sig_WM1P := Fr.sig_WM1P, sig_WmP := Fr.sig_WmP, sig_RmP := Fr.sig_RmP, sig_WnP := Fr.sig_WnP, sig_mkP := (Γ.nktNPos t), sig_XP := Fr.sig_XP, sig_wmP := Fr.sig_wmP, sig_wm0P := Fr.sig_wm0P, sig_wm1P := Fr.sig_wm1P, sig_FE := Fr.sig_FE, sig_TabE := Fr.sig_TabE, sig_MetaE := Fr.sig_MetaE, sig_WM0E := Fr.sig_WM0E, sig_WM1E := Fr.sig_WM1E, sig_WmE := Fr.sig_WmE, sig_RmE := Fr.sig_RmE, sig_WnE := Fr.sig_WnE, sig_mkE := (Γ.nktNPos t), sig_XE := Fr.sig_XE, sig_wmE := Fr.sig_wmE, sig_wm0E := Fr.sig_wm0E, sig_wm1E := Fr.sig_wm1E, sig_HYE := Fr.sig_HYE, sig_wyE := Fr.sig_wyE } Dm h Λ ks)
    (hwb : ∀ q < pl.nE, w8 q 1 ≤ Zb)
    (eg_hwb : ∀ q < pl.nE, w8 q 4 ≤ Zb)
    (en_hwb : ∀ q < pl.nE, w8 q 2 ≤ Zb)
    (ha1b : ∀ q < pl.nE, (π (xq q).2.1).val ≤ Zb)
    (hlW : ∀ τ, pl.lv τ ≤ Zb)
    (hnJZ : numJ ≤ Zb)
    (hnPvZ : nPv ≤ Zb)
    (hPA : h.PA = Γ.PA t)
    (hth : h.t = t)
    (eg_hKc : h.Kc = Γ.Kc)
    (hG : Λ.G = sr2lnklG ent)
    (hnP1 : 1 ≤ nP)
    (htG : 1 ≤ t * sr2lnklG ent)
    (hKc : 1 ≤ Γ.Kc)
    (sig_NT : Sr2lnkrtTuChAMkT lim.word Λ Fr.sig_FT h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.xv pl.κv Fr.sig_TabT Fr.sig_MetaT Fr.sig_WM0T Fr.sig_WM1T Fr.sig_JT Fr.sig_WmT Fr.sig_RmT Fr.sig_MT Fr.sig_WnT (Γ.nktNPos t) Fr.sig_XT Fr.sig_wmT Fr.sig_wm0T Fr.sig_wm1T)
    (sig_NP : Sr2lnkrtTuChAMkT lim.word Λ Fr.sig_FP h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.lv pl.k1 Fr.sig_TabP Fr.sig_MetaP Fr.sig_WM0P Fr.sig_WM1P Fr.sig_JP Fr.sig_WmP Fr.sig_RmP Fr.sig_MP Fr.sig_WnP (Γ.nktNPos t) Fr.sig_XP Fr.sig_wmP Fr.sig_wm0P Fr.sig_wm1P)
    (sig_NE : Sr2lnkrtTuChAMkE lim.word Λ Fr.sig_FE h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.κv Fr.sig_TabE Fr.sig_MetaE Fr.sig_WM0E Fr.sig_WM1E Fr.sig_HYE Fr.sig_JE Fr.sig_WmE Fr.sig_RmE Fr.sig_ME Fr.sig_WnE (Γ.nktNPos t) Fr.sig_XE Fr.sig_wmE Fr.sig_wm0E Fr.sig_wm1E Fr.sig_wyE)
    (hvT : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vT τ p = sr2lnkrtTuNxMkV ks Fr.sig_WnT Λ.G h.Kc p (sr2lnkrtTuNxTW0 Fr.sig_TabT Fr.sig_MetaT Fr.sig_WM0T Fr.sig_WnT Λ.G h.Kc h.nTg h.nF h.nB (pl.xv τ) (pl.κv τ) dg p) (sr2lnkrtTuNxTW1 Fr.sig_TabT Fr.sig_MetaT Fr.sig_WM1T Fr.sig_FT Λ h.t h.Kc ks Fr.sig_WnT (pl.xv τ) p))
    (hvP : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vP τ p = sr2lnkrtTuNxMkV ks Fr.sig_WnP Λ.G h.Kc p (sr2lnkrtTuNxTW0 Fr.sig_TabP Fr.sig_MetaP Fr.sig_WM0P Fr.sig_WnP Λ.G h.Kc h.nTg h.nF h.nB (pl.lv τ) (pl.k1 τ) dg p) (sr2lnkrtTuNxTW1 Fr.sig_TabP Fr.sig_MetaP Fr.sig_WM1P Fr.sig_FP Λ h.t h.Kc ks Fr.sig_WnP (pl.lv τ) p))
    (hvE : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vE τ p = sr2lnkrtTuNxMkV ks Fr.sig_WnE Λ.G h.Kc p (sr2lnkrtTuNxEW0 Fr.sig_TabE Fr.sig_MetaE Fr.sig_WM0E Fr.sig_WnE Λ.G h.Kc h.nTg h.nF h.nB (pl.κv τ) dg p) (sr2lnkrtTuNxEW1 Fr.sig_TabE Fr.sig_MetaE Fr.sig_WM1E Fr.sig_HYE Fr.sig_FE Λ h.t h.Kc ks Fr.sig_WnE (pl.κv τ) p))
    (hPVh : h.PV = Γ.PV t)
    :
    Sr2lnkrtTuAsWP5cPar Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim PB D E Zb done0 Λ ks dg Dm pl w8 Fr := by
  subst hFr
  subst htF
  have hWn1 : 1 ≤ sg.sig_WnT := by
    rw [hWnT]; exact sr2lnkrtTuAsWP5c_hWpos Γ
  have hlt : ∀ s, s < 99 → s < sr2lnkrtTuLayK := fun s hs => by unfold sr2lnkrtTuLayK; omega
  refine
  { hks := hks, hpl := hpl, hcfg := hcfg, hwb := hwb, eg_hwb := eg_hwb, en_hwb := en_hwb, ha1b := ha1b, hlW := hlW,
    hnJZ := hnJZ, hnPvZ := hnPvZ, hPA := hPA, hth := hth, eg_hKc := eg_hKc, hG := hG,
    hsN := hlt 89 (by norm_num), hvN := sr2lnkrtTuAsWP5d_hvN G _ _ _,
    hRS := ?_, hF := ?_, hsN' := hlt 89 (by norm_num), hvN' := sr2lnkrtTuAsWP5d_hvN G _ _ _,
    en_hsN := hlt 20 (by norm_num), en_hvN := sr2lnkrtTuAsWP5d_hvPv G _ _ _, en_hRS := ?_, en_hF := ?_,
    hnP1 := hnP1, htG := htG, hKc := hKc, sig_NT := sig_NT, sig_NP := sig_NP, sig_NE := sig_NE,
    hvT := hvT, hvP := hvP, hvE := hvE, hPVh := hPVh }
  · intro μ hx hc
    exact sr2lnkrtTuAsWP5d_rs (bb := fun q => pl.bb (pl.er.te q)) (rs := sr2lnkrtTuAsNU11_rs8 Γ Z t fp π xq)
      (sr2lnkrtTuAsWP5d_pf6_get2 pl h pl.er.te) (fun q => by simp) hW1
      (er_hT μ hx hc) (er_hE μ hx hc) (er_hP μ hx hc) er_hrs
  · intro μ hx hc
    exact sr2lnkrtTuAsWP5d_db (pf := sr2lnkrtTuAsWP5d_pf6 pl h pl.er.te) (dw := fun q => h.DWE + q * h.nW)
      (wd := er_wd) (fb := sr2lnkrtTuAsNU11_fb8 Γ t fp π xq) (mb := pl.nE)
      (sr2lnkrtTuAsWP5d_pf6_get4 pl h pl.er.te) (fun q => by rw [sr2lnkrtTuAsWP5d_pf6_len]; omega)
      hWn1 hNW (er_hwd μ hx hc) er_hKeep er_hwm er_hDS hSW hMW er_hM er_hbit
  · intro μ hx hc
    exact sr2lnkrtTuAsWP5d_ns (bb := fun q => pl.bb (pl.en.te q)) (ns := sr2lnkrtTuAsWP5a_nsMask Γ Z t fp π xq)
      (sr2lnkrtTuAsWP5d_pf6_get2 pl h pl.en.te) (fun q => by simp) hW1
      (en_hT μ hx hc) (en_hE μ hx hc) (en_hP μ hx hc) (en_hR μ hx hc) en_hns
  · intro μ hx hc
    exact sr2lnkrtTuAsWP5d_db (pf := sr2lnkrtTuAsWP5d_pf6 pl h pl.en.te) (dw := fun q => h.DWE + q * h.nW)
      (wd := en_wd) (fb := sr2lnkrtTuAsNU11_fb8 Γ t fp π xq) (mb := pl.nE)
      (sr2lnkrtTuAsWP5d_pf6_get4 pl h pl.en.te) (fun q => by rw [sr2lnkrtTuAsWP5d_pf6_len]; omega)
      hWn1 hNW (en_hwd μ hx hc) en_hKeep en_hwm en_hDS hSW hMW en_hM en_hbit

end

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

@[expose] public section


/-!
Prefix `sr2lnkrtTuAsASMT`. Agent T, 2026-12-24.

## FIELD MAP of `Sr2lnkrtTuAsWP5bHyp` (386 fields + `w8`), generated from `WP5ba`:
* PROLOGUE ties (32 fields `ps0v .. hdGsv_e4`): `sr2lnkrtTuAsWP5b_ties` -> `Sr2lnkrtTuAsWP5bOut` (inputs: `hhdef` = the TP17 `rfl` tie of `h`, `hz8 : z.nI = nTg/nF`, `TD16Tie`), consumed as `O`.
* DECODER (191 fields = `Sr2lnkrtTuAsWP5aDec`: all `ec_* eg_* er_* en_* sig_*` data and facts, `hv* hmk* he* ht*`, `hRS hF en_hRS en_hF`, `hCb hX hSm hfm ..`, `hcls htG hWpos hKc hZb` and the 8 stage-cfg ties):
  `sr2lnkrtTuAsWP5a_dec Fr R` with `R := sr2lnkrtTuAsWP5c_res Fr Wd Pa Sl ..` (14 of 47 facts proved there), `Pa := sr2lnkrtTuAsWP5d_toPar ..` (canonical `Fr := sr2lnkrtTuAsWP5dFr ..`,
  slot design `WP5dGap` (slot 89 = `ex 54 = nW * Wc`, header word 20 = `nPv`), mask rules (iv) T/E/P/R in indicator form, staged-word facts `hwd` from `ChACHolds` of `TLDn` tables at 21/22 (v)),
  `Wd := Sr2lnkrtTuAsASMTWord` (WP4 word/space facts; bucket P).  Consumed as `Dd`.
* SZ9-ATOMS (`hZ0 hZ1 hZ0c hnIZb hw`): `sr2lnkrtTuAsWP5b_atoms/_hnI/_hw` from `Sr2lnkrtTuAsASMTAtoms` (below), proved here in `sr2lnkrtTuAsASMT_hyp`.
* EVERYTHING ELSE (157 fields) = the structure `Sr2lnkrtTuAsASMTRes` below (the ONE residual structure; fields in file order of WP5ba), by producer:
  - `hpl hz hsub hS hE hlow hZsp ps0Pr..ps6Pr eiPr..lvPr nl_Pr tt_Pr sb_Pr ib_Pr sig_Pr itm_Pr hPr eg_hPr er_hPr en_hPr rz_Pr gsSt_Pr et_Pr sr_hPr hdSr_Pr hdEt_Pr hdGs_Pr hpS_nl hb gsSc_nl hlib gsSc_hb h1 h2`:
    NU9 PROGRAM bucket (`WP1d_program`: the 33 program blocks of `P`, depths `<= D`), residual `hStd` from WP4 `Ok`;
  - `C : Sr2lnkrtTuCtx ..`, `hStd hsp hd hW hES hEPB hHv hHr hJB hSG hdW hS4000 hDW hZsp`: space budget `WP4d_layout` at `lim0 = WP5bLim0 lim (PB + D)` (`WP5bd`); `hW : PB + D + 4000 Zb <= word` is a `need.word` item;
  - `SZN .. SZeRec SZ hnEd hnGb hNpos hnIz znU zRB hnLab htot htotR hnI hnT1 hRB hSB hIB hc1 hnl hxW hκW hlW h1W hXb hKb hBb hLb h1b hpj hoff hpIn hpOut`: SZ9 instance (`sr2lnkrtTuAsSZI_all` needs `hcn hnB hnF hnI hnPv` and `hom`);
    NOTE `hpIn hpOut : <= Zb` are cell addresses, see WP5bc docstring (must be `<= lim.word`: change needed in NU9 if false);
  - loader memory `ei_hloc ed_hloc ph_hloc hμ lo_hloc lv_hloc hLnn hLw ox_hloc st_hloc hpool0 hPool hmV hmR hmP hvofB hrclB hvofBW hrclBW hun hoff0 hoffS`: WP2 `Hdr/_main` loader post and WP7b `_loader`;
  - edge word facts `S hw1 hw2 hw4 hw5 hwb eg_hwb en_hwb ha1b hxqE hrep hxqT sr_w sr_S sr_hw sr_ha1 hnCR hnCJ hxt hbK hbv hbS hER hK hg hrow_hnP hs hc ha1`: NU10 word bounds + `hrow_hnP hnP hz`;
  - `hnG hnT1 ... ` positivity from SZ9/`htG hKc hnP1` (instance Γ = `sr2lnkreΓ ..`).
  Nothing here is known FALSE; known open point: `hpIn hpOut` (cell addresses vs `Zb`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 16000000

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

section

/-- **Atom inputs of B8** (from WP6 `Zc` large + the SZ9 constants): `N^E` envelope arithmetic for `hZ0 hZ1 hZ0c hnIZb hw`.
`hbig : 16 * C4 (log N + 1) N^E <= Zb` is the `Zb = Zc * Y1` choice (`Zc >= 16 C4 /...`), `hex` is `2^w <= 32 * srExpSizeExact N wo` with `0 <= wo <= E` (`WP5b_wo_le_E`, `Sr2TightOrd`). -/
structure Sr2lnkrtTuAsASMTAtoms (N : ℕ) (E : ℚ) (C1 C3 C4 : ℝ) (Zb w totW : ℕ) : Prop where
  hN : 1 ≤ N
  h1 : 0 ≤ C1
  h3 : 0 ≤ C3
  hC1 : C1 ≤ C4
  hC3 : C3 ≤ C4
  hC4 : 4 ≤ C4
  hbig : 16 * sr2lcPow C4 1 N E ≤ (Zb : ℝ)
  hex : ∃ wo : ℚ, 0 ≤ wo ∧ wo ≤ E ∧ 2 ^ w ≤ 32 * srExpSizeExact N wo
  htotW : 1 ≤ totW

/-- The word facts of WP4 for the decoder stage bounds (verbatim `Sr2lnkrtTuAsWP5cWord`; bucket P supplies it). -/
abbrev Sr2lnkrtTuAsASMTWord := @Sr2lnkrtTuAsWP5cWord

/-- **Residual of B8** (`Sr2lnkrtTuAsWP5bHyp` minus: the 191 decoder fields `WP5aDec` (built by `WP5a_dec` from `WP5c_res`/`WP5d_toPar`), the 32 prologue ties `WP5bOut`, and `hw hZ0 hZ1 hZ0c hnIZb` (from `Sr2lnkrtTuAsASMTAtoms`)). Generated verbatim from `WP5ba`; a reference to a decoder data field `x` reads `Dd.x`. -/
structure Sr2lnkrtTuAsASMTRes {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv)
    {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
    (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
    (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
    (vofB rclB : ℕ → ℕ → ℕ → ℕ)
    (lim : Limits) (P : Program) (d PB D E Zb : ℕ) (done0 : List Sr2lnkrtTuChATab)
    (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) (pS pG : ℕ)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) (w8 : ℕ → ℕ → ℕ)
    (Dd : Sr2lnkrtTuAsWP5aDec (μ0 := μ0) Z t fp π F cfg h z B0 nP xq lim PB D E Zb done0 Λ ks dg Dm pl w8) : Type where
  hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0)
  hz : h.nT = z.nT
  hsub : ∀ t' ∈ sr2lnkrtTuAsNU1Tabs h pl, t' ∈ done0
  hS : B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuAsPL1S0 B0 z done0
  hE : sr2lnkrtTuAsPL1S0 B0 z done0 + sr2lnkrtTuAsTP2Total h (sr2lnkrtTuAsPL1Pl0 Z t fp inst π F h z B0 pIn pOut nP lst qf off pj ER xq a1q PHa (sr2lnkrtTuAsNU1Pl00 Z t fp inst π F cfg h z csr ξ pIn pOut nP ER xq a1q vofB rclB)) + 1 ≤ E
  hlow : ∀ t' ∈ done0, B0 + sr2lnkrtTuLayK ≤ t'.1
  hZsp : 2 * Zb ≤ lim.space
  ps0Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psEI.p (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 43)))
  ps1Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psPH.p (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 44)))
  ps2Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psLO.p (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 45)))
  ps3Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psLV.p (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 46)))
  ps4Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psST.p (.mul (.v 2) (.v (3 + sr2lnkrtTuSlEx 25)))
  ps5Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psOX.p (.mul (.v 2) (.c 1))
  ps6Pr : Sr2lnkrtTuChAPr P D sr2lnkrtTuLayK pl.psID.p (.mul (.v 2) (.c 1))
  C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm
  eiPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.ei.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCpE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 16)))
  edPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.ed.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCpE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 17)))
  oxPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.ox.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlSTE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 41) (sr2lnkrtTuSlEx 42)))
  stPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.st.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlSTE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 14) (sr2lnkrtTuSlEx 15)))
  phPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.ph.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCzE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 18) (sr2lnkrtTuSlEx 21)))
  loPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.lo.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCzE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 19) (sr2lnkrtTuSlEx 22)))
  lvPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.lv'.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlCzE sr2lnkrtTuLayK (sr2lnkrtTuSlEx 20) (sr2lnkrtTuSlEx 23)))
  hStd : Std lim
  SZN : ℕ
  SZE : ℚ
  SZEe : ℚ
  SZC1 : ℝ
  SZC3 : ℝ
  SZC4 : ℝ
  SZnU : ℕ
  SZnSE : ℕ
  SZnSL : ℕ
  SZnEd : ℕ
  SZnPos : ℕ
  SZnGb : ℕ
  SZnUb : ℕ
  SZcapA : ℕ
  SZeRec : ℕ
  SZ : Sr2lnkrtTuSzTightAll SZN SZE SZEe z SZC1 SZC3 SZC4 SZnU SZnSE SZnSL numR numJ numI SZnEd (csr.eOff numR) (csr.lOff (numR * numJ)) F.nCls SZnPos SZnGb SZnUb SZcapA SZeRec
  hnEd : pl.nE ≤ SZnEd
  hnGb : pl.sig.nG ≤ SZnGb
  hNpos : pl.sig.N ≤ SZnPos
  hnIz : h.nI ≤ z.nI
  ei_hloc : csr.E_I + csr.eOff numR ≤ B0
  ed_hloc : csr.E_D + csr.eOff numR ≤ B0
  ph_hloc : cfg.phSrc + F.nCls ≤ B0
  hμ : ∀ i < F.nCls, μ0 (cfg.phSrc + i) = (((ξ i).val : ℕ) : ℤ)
  lo_hloc : csr.L_OFF + (numR * numJ + 1) ≤ B0
  lv_hloc : csr.L_VAL + csr.lOff (numR * numJ) ≤ B0
  hLnn : ∀ q < csr.lOff (numR * numJ), 0 ≤ μ0 (csr.L_VAL + q)
  hLw : ∀ p < csr.lOff (numR * numJ), (μ0 (csr.L_VAL + p)).toNat ≤ Zb
  ox_hloc : csr.E_OFF + (numR + 1) ≤ B0
  st_hloc : csr.T_TAB + numI * numJ ≤ B0
  nl_Pr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.nlP (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlNlE sr2lnkrtTuLayK sr2lnkrtTuSlCb (sr2lnkrtTuSlEx 4)))
  tt_Pr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.tt.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlTTE sr2lnkrtTuLayK pl.tt.pIn pl.tt.pOut pl.sig.nG sr2lnkrtTuSlCb (sr2lnkrtTuSlEx 6) (sr2lnkrtTuSlEx 7) (sr2lnkrtTuSlEx 10) (sr2lnkrtTuSlEx 8) (sr2lnkrtTuSlEx 11) sr2lnkrtTuSlO (sr2lnkrtTuSlEx 9)))
  hnT1 : 1 ≤ h.nT
  hRB : sr2lnkrtTuFeRB pl.lab h.nT ≤ Zb
  hSB : sr2lnkrtTuFeSB pl.lab h.nT ≤ Zb
  hc1 : ∀ τ < h.nT, 1 ≤ pl.lab.cR τ
  hpj : ∀ τ ≤ h.nT, pj τ ≤ Zb
  hoff : ∀ τ ≤ h.nT, off τ ≤ Zb
  hpIn : pl.tt.pIn ≤ Zb
  hpOut : pl.tt.pOut ≤ Zb
  hJB : pl.tt.JB ≤ lim.space
  hSG : pl.tt.SG ≤ lim.space
  sb_Pr : sr2lnkrtTuAsG2Pr P D 3 pl.sbP sr2lnkrtTuXpE
  ib_Pr : sr2lnkrtTuAsG2Pr P D 3 pl.ibP sr2lnkrtTuXpE
  hIB : sr2lnkrtTuFiIB pl.lab h.nT ≤ Zb
  hnl : ∀ τ < h.nT, pl.lab.nLab τ = if pl.bb τ then pl.nI else 1
  sig_Pr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.sig.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuP6E (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCd) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1) (sr2lnkrtTuTlSgB sr2lnkrtTuLayK (sr2lnkrtTuSlEx 54) (sr2lnkrtTuSlEx 24) pl.sig.eT pl.sig.eE pl.sig.eP pl.sig.nG)))
  hnG : 1 ≤ pl.sig.nG
  hxW : ∀ τ, pl.xv τ ≤ Zb
  hκW : ∀ τ, pl.κv τ ≤ Zb
  hlW : ∀ τ, pl.lv τ ≤ Zb
  hdW : ∀ τ, pl.dw τ ≤ lim.space
  h1W : ∀ τ, pl.k1 τ ≤ Zb
  hES : E ≤ lim.space
  hmV : (pl.itm.VOF, pl.itm.nV, pl.itm.vofv) ∈ done0
  hmR : (pl.itm.RCL, pl.itm.nR, pl.itm.rclv) ∈ done0
  hmP : pl.itm.PH = pl.ph.A
  itm_Pr : sr2lnkrtTuAsG2Pr P D pl.itm.hv.length pl.itm.p (sr2lnkrtTuIpE pl.itm.hv.length (sr2lnkrtTuTlItE2 pl.itm.hv.length 4 5) (sr2lnkrtTuTlItE3 pl.itm.hv.length 4 5 6 7))
  hnI : 0 < pl.nI
  znU : sr2lnkrtTuFiIB pl.lab h.nT ≤ Zb
  zRB : sr2lnkrtTuFeRB pl.lab h.nT ≤ Zb
  hnLab : ∀ τ < h.nT, pl.lab.nLab τ ≤ pl.nI
  htot : sr2lnkrtTuFeRB pl.lab h.nT * pl.nI ≤ pl.itm.nV
  htotR : sr2lnkrtTuFeRB pl.lab h.nT * pl.nI ≤ pl.itm.nR
  hS4000 : pl.itm.nV + pl.nI + sr2lnkrtTuFeRB pl.lab h.nT + h.nT + 1 ≤ lim.space + 4000 * Zb
  hvofB : ∀ τ < h.nT, ∀ ρ < pl.lab.cR τ, ∀ g < pl.lab.nLab τ, vofB τ ρ g = (pl.lab.vOf τ ρ g).elim 0 (fun v => v.val + 1)
  hrclB : ∀ τ < h.nT, ∀ ρ < pl.lab.cR τ, ∀ g < pl.lab.nLab τ, (pl.lab.vOf τ ρ g).isSome → rclB τ ρ g = pl.lab.rcl τ ρ g ∧ pl.lab.rcl τ ρ g < F.nCls
  hvofBW : ∀ τ ρ g, vofB τ ρ g ≤ Zb
  hrclBW : ∀ τ ρ g, rclB τ ρ g ≤ Zb
  hun : ∀ τ, pl.lab.un τ = true
  hoff0 : off 0 = 0
  hoffS : ∀ τ < h.nT, off (τ + 1) = off τ + pl.lab.cR τ
  hW : ((lim.space + 4000 * Zb : ℕ) : ℤ) ≤ lim.word
  hsp : PB + D ≤ lim.space
  hd : d + 3 < lim.depth
  hEPB : E ≤ PB
  hHv : ∀ s, 3 ≤ s → s < sr2lnkrtTuLayK → sr2lnkrtTuHvf h 0 0 0 s ≤ lim.space + 4000 * Zb
  hPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.ec.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlEdP sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlCx sr2lnkrtTuSlCk sr2lnkrtTuSlCb sr2lnkrtTuSlCl sr2lnkrtTuSlDWE sr2lnkrtTuSlnW sr2lnkrtTuSlCk1 pl.ec.body))
  hDW : h.DWE + pl.nE * h.nW ≤ lim.space
  S : Sr2lnkrtTuAsNU3Src PB B0 E μ0 h pl.nE w8
  hw1 : ∀ q < pl.nE, w8 q 1 = (xq q).1.val
  hw5 : ∀ q < pl.nE, w8 q 5 = (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q)
  hwb : ∀ q < pl.nE, w8 q 1 ≤ Zb
  hxqE : ∀ q < pl.nE, xq q ∈ sr2lcEdges inst π F
  hrep : ∀ q < pl.nE, sr2lnkrtTuAsTLBRep Z t fp inst π F lst pIn pOut nP qf ((sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q))
  hxqT : ∀ q, (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q) < h.nT
  hXb : ∀ τ < h.nT, pl.xv τ ≤ Zb
  hKb : ∀ τ < h.nT, pl.κv τ ≤ Zb
  hBb : ∀ τ < h.nT, sr2lnkrtTuAsTMBbf pl τ ≤ Zb
  hLb : ∀ τ < h.nT, pl.lv τ ≤ Zb
  h1b : ∀ τ < h.nT, pl.k1 τ ≤ Zb
  eg_hPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.eg.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlEdP sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlCx sr2lnkrtTuSlCk sr2lnkrtTuSlCb sr2lnkrtTuSlCl sr2lnkrtTuSlDWE sr2lnkrtTuSlnW sr2lnkrtTuSlCk1 pl.eg.body))
  hw4 : ∀ q < pl.nE, w8 q 4 = (xq q).2.2.2.val
  eg_hwb : ∀ q < pl.nE, w8 q 4 ≤ Zb
  er_hPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.er.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlEdP sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlCx sr2lnkrtTuSlCk sr2lnkrtTuSlCb sr2lnkrtTuSlCl sr2lnkrtTuSlDWE sr2lnkrtTuSlnW sr2lnkrtTuSlCk1 pl.er.body))
  en_hPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.en.p (sr2lnkrtTuBqE sr2lnkrtTuLayK (sr2lnkrtTuTlEdP sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlCx sr2lnkrtTuSlCk sr2lnkrtTuSlCb sr2lnkrtTuSlCl sr2lnkrtTuSlDWE sr2lnkrtTuSlnW sr2lnkrtTuSlCk1 pl.en.body))
  hw2 : ∀ q < pl.nE, w8 q 2 = (xq q).2.1.val
  en_hwb : ∀ q < pl.nE, w8 q 2 ≤ Zb
  hPool : ∀ q < pl.nE, (h.POOL + w8 q 2 < B0 ∨ E ≤ h.POOL + w8 q 2) ∧ h.POOL + w8 q 2 < PB ∧ μ0 (h.POOL + w8 q 2) = (Dd.en_a18 q : ℤ)
  ha1b : ∀ q < pl.nE, Dd.en_a18 q ≤ Zb
  sr_w : ℕ → ℕ → ℕ
  sr_hPr : Sr2lnkrtTuTLPrF P D pl.srP sr2lnkrtTuSrE
  hHr : B0 ≤ pl.hdSr.A ∧ pl.hdSr.A ≤ E
  hnB : 16 * (8 * pl.nE + 10) ≤ pl.Bd
  sr_hdW : ∀ a ∈ pl.hdSrL, a ≤ lim.space + Zb
  hnCR : h.nT ≤ pl.nCR
  hnCJ : h.nT ≤ pl.nCJ
  hxt : ∀ q < pl.nE, pl.lab.etup (pl.xq q) < h.nT
  sr_S : Sr2lnkrtTuAsNU3Src PB B0 E μ0 h pl.nE sr_w
  sr_hw : ∀ q < pl.nE, ∀ f < 5, sr_w q (f + 1) = ([(pl.xq q).1.val, (pl.xq q).2.1.val, (pl.xq q).2.2.1.val, (pl.xq q).2.2.2.val, pl.lab.etup (pl.xq q)] : List ℕ).getD f 0
  hpool0 : ∀ j < numJ, μ0 (h.POOL + j) = (sr2lnkrtTuJiPv pl.π j : ℤ) ∧ h.POOL + j < PB ∧ (h.POOL + j < B0 ∨ E ≤ h.POOL + j)
  sr_ha1 : ∀ q < pl.nE, pl.a1q q = sr2lnkrtTuJiPv pl.π (pl.xq q).2.1.val
  hbK : ∀ q < pl.nE, sr2lnkrtTuFeK pl.lab (pl.xq q) ≤ pl.Bd ∧ 1 ≤ numJ
  hbv : ∀ q < pl.nE, pl.lab.eg (pl.xq q) ≤ pl.Bd ∧ (pl.F.cls ((pl.xq q).1, pl.π (pl.xq q).2.1)).val ≤ pl.Bd ∧ pl.lab.erow (pl.xq q) ≤ pl.Bd ∧ pl.lab.ename (pl.xq q) ≤ pl.Bd ∧ pl.a1q q ≤ pl.Bd ∧ h.DWE + q * h.nW ≤ lim.space ∧ pl.lab.cR (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ pl.lab.cJ (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ numR ≤ pl.Bd ∧ pl.nP ≤ pl.Bd ∧ numJ ≤ pl.Bd ∧ nPv ≤ pl.Bd ∧ h.nW ≤ pl.Bd
  hBW : ((lim.space + (Zb + h.nT * (numR * numJ)) : ℕ) : ℤ) ≤ lim.word
  hbS : ∀ q < pl.nE, sr2lnkrtTuFeSB pl.lab (pl.lab.etup (pl.xq q)) + pl.lab.cR (pl.lab.etup (pl.xq q)) * pl.lab.cJ (pl.lab.etup (pl.xq q)) ≤ pl.Bd
  hdSr_Pr : Sr2lnkrtTuTLPrF P D pl.hdSr.p (sr2lnkrtTuAsTD4bHdE 0 sr2lnkrtTuAsTD4bHdSrW)
  hdEt_Pr : Sr2lnkrtTuTLPrF P D pl.hdEt.p (sr2lnkrtTuAsTD4bHdE 0 sr2lnkrtTuAsTD4bHdEtW)
  hdGs_Pr : Sr2lnkrtTuTLPrF P D pl.hdGs.p (sr2lnkrtTuAsTD4bHdE 0 sr2lnkrtTuAsTD4bHdGsW)
  hER : pl.ER = sr2lnkrtTuAsNU4ER pl.lab pl.π pl.F pl.nP pl.xq pl.nE
  hK : ∀ c < pl.nE, sr2lnkrtTuFeK pl.lab (pl.xq c) ≤ pl.Bd
  hg : ∀ c < pl.nE, pl.lab.eg (pl.xq c) ≤ pl.Bd
  hrow_hnP : pl.nP ≤ Zb
  hs : ∀ c < pl.nE, sr2lnkrtTuEwS1 pl.lab (pl.xq c) ≤ Zb
  hc : ∀ c < pl.nE, (pl.F.cls ((pl.xq c).1, pl.π (pl.xq c).2.1)).val ≤ pl.Bd
  rz_Pr : Sr2lnkrtTuTLPrF P D pl.rz.p (.c 0)
  gsSt_Pr : Sr2lnkrtTuTLPrF P D pl.gsP sr2lnkrtTuGsStE
  et_Pr : Sr2lnkrtTuTLPrF P D pl.etP sr2lnkrtTuEtE
  hpS_nl : ℕ
  hb : ∀ k < 1, P[pS + k]? = (sr2lnkrtTuAsHBlk hpS_nl .sort pS)[k]?
  gsSc_nl : ℕ
  hlib : Sr2lnkrtTuAsHLib P gsSc_nl
  gsSc_hb : ∀ k < 3, P[pG + k]? = (sr2lnkrtTuAsHBlk gsSc_nl (.sv3 sr2lnkrtTuGsAdE sr2lnkrtTuGsRvE) pG)[k]?
  h1 : 3 + sr2lnkrexDep sr2lnkrtTuGsAdE ≤ D
  h2 : 3 + sr2lnkrexDep sr2lnkrtTuGsRvE ≤ D

noncomputable def sr2lnkrtTuAsASMT_hyp {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv)
    {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
    (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
    (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
    (vofB rclB : ℕ → ℕ → ℕ → ℕ)
    (lim : Limits) (P : Program) (d PB D E Zb : ℕ) (done0 : List Sr2lnkrtTuChATab)
    (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) (pS pG : ℕ)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) (w8 : ℕ → ℕ → ℕ)
    (Dd : Sr2lnkrtTuAsWP5aDec (μ0 := μ0) Z t fp π F cfg h z B0 nP xq lim PB D E Zb done0 Λ ks dg Dm pl w8)
    (R : Sr2lnkrtTuAsASMTRes Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim P d PB D E Zb done0 Λ ks dg Dm pS pG pl w8 Dd)
    (O : Sr2lnkrtTuAsWP5bOut h numR numJ pl) (A : Sr2lnkrtTuAsASMTAtoms R.SZN R.SZE R.SZC1 R.SZC3 R.SZC4 Zb w z.totW) :
    (Sr2lnkrtTuAsWP5bHyp Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim P d PB D E Zb done0 Λ ks dg Dm pS pG pl) := by
  have at4 := sr2lnkrtTuAsWP5b_atoms A.hN A.h1 A.h3 A.hC1 A.hC3 A.hbig
  have hsp := Classical.choose_spec A.hex
  obtain ⟨hwo, hwE, hord⟩ := hsp
  have hC4 : (0 : ℝ) ≤ R.SZC4 := by linarith [A.hC4]
  have hp : (0 : ℝ) ≤ sr2lcPow R.SZC4 0 R.SZN R.SZE := by
    have hN1 : (1 : ℝ) ≤ R.SZN := by exact_mod_cast A.hN
    have : (0 : ℝ) ≤ (R.SZN : ℝ) ^ ((R.SZE : ℚ) : ℝ) := by positivity
    simp only [sr2lcPow]; positivity
  have hZ8 : 8 * sr2lcPow R.SZC4 0 R.SZN R.SZE ≤ (Zb : ℝ) := by linarith [at4.1]
  have hw' := sr2lnkrtTuAsWP5b_hw A.hN hord hwo hwE A.hC4 hZ8
  have hnI' := sr2lnkrtTuAsWP5b_hnI R.SZ.tight at4.2.2.2 A.htotW R.hnIz
  exact {
    hpl := R.hpl
    hz := R.hz
    hsub := R.hsub
    hS := R.hS
    hE := R.hE
    hlow := R.hlow
    hZsp := R.hZsp
    ps0Pr := R.ps0Pr
    ps1Pr := R.ps1Pr
    ps2Pr := R.ps2Pr
    ps3Pr := R.ps3Pr
    ps4Pr := R.ps4Pr
    ps5Pr := R.ps5Pr
    ps6Pr := R.ps6Pr
    C := R.C
    ps0v := O.ps0v
    ps1v := O.ps1v
    ps2v := O.ps2v
    ps3v := O.ps3v
    ps4v := O.ps4v
    nlv := O.nlv
    eiPr := R.eiPr
    eiv := O.eiv
    edPr := R.edPr
    edv := O.edv
    oxPr := R.oxPr
    oxv := O.oxv
    stPr := R.stPr
    stv := O.stv
    phPr := R.phPr
    phv := O.phv
    loPr := R.loPr
    lov := O.lov
    lvPr := R.lvPr
    lvv := O.lvv
    sigv := O.sigv
    ttv := O.ttv
    hStd := R.hStd
    SZN := R.SZN
    SZE := R.SZE
    SZEe := R.SZEe
    SZC1 := R.SZC1
    SZC3 := R.SZC3
    SZC4 := R.SZC4
    SZnU := R.SZnU
    SZnSE := R.SZnSE
    SZnSL := R.SZnSL
    SZnEd := R.SZnEd
    SZnPos := R.SZnPos
    SZnGb := R.SZnGb
    SZnUb := R.SZnUb
    SZcapA := R.SZcapA
    SZeRec := R.SZeRec
    SZ := R.SZ
    hZ0 := at4.1
    hnEd := R.hnEd
    hnIZb := hnI'
    hZ1 := at4.2.1
    hZ0c := at4.2.2.1
    hnGb := R.hnGb
    hNpos := R.hNpos
    hnIz := R.hnIz
    hZb := Dd.hZb
    ei_hloc := R.ei_hloc
    ed_hloc := R.ed_hloc
    hw := hw'
    ph_hloc := R.ph_hloc
    hμ := R.hμ
    lo_hloc := R.lo_hloc
    lv_hloc := R.lv_hloc
    hLnn := R.hLnn
    hLw := R.hLw
    ox_hloc := R.ox_hloc
    st_hloc := R.st_hloc
    nl_Pr := R.nl_Pr
    tt_Pr := R.tt_Pr
    hnT1 := R.hnT1
    hRB := R.hRB
    hSB := R.hSB
    hc1 := R.hc1
    hpj := R.hpj
    hoff := R.hoff
    hpIn := R.hpIn
    hpOut := R.hpOut
    hJB := R.hJB
    hSG := R.hSG
    sb_Pr := R.sb_Pr
    ib_Pr := R.ib_Pr
    hIB := R.hIB
    hnl := R.hnl
    sig_Pr := R.sig_Pr
    hnG := R.hnG
    htG := Dd.htG
    hWpos := Dd.hWpos
    hKc := Dd.hKc
    hxW := R.hxW
    hκW := R.hκW
    hlW := R.hlW
    hdW := R.hdW
    h1W := R.h1W
    sig_FT := Dd.sig_FT
    sig_TabT := Dd.sig_TabT
    sig_MetaT := Dd.sig_MetaT
    sig_WM0T := Dd.sig_WM0T
    sig_WM1T := Dd.sig_WM1T
    sig_JT := Dd.sig_JT
    sig_WmT := Dd.sig_WmT
    sig_RmT := Dd.sig_RmT
    sig_MT := Dd.sig_MT
    sig_WnT := Dd.sig_WnT
    sig_mkT := Dd.sig_mkT
    sig_XT := Dd.sig_XT
    sig_wmT := Dd.sig_wmT
    sig_wm0T := Dd.sig_wm0T
    sig_wm1T := Dd.sig_wm1T
    sig_NT := Dd.sig_NT
    hmkT := Dd.hmkT
    heT := Dd.heT
    htT := Dd.htT
    hvT := Dd.hvT
    sig_FP := Dd.sig_FP
    sig_TabP := Dd.sig_TabP
    sig_MetaP := Dd.sig_MetaP
    sig_WM0P := Dd.sig_WM0P
    sig_WM1P := Dd.sig_WM1P
    sig_JP := Dd.sig_JP
    sig_WmP := Dd.sig_WmP
    sig_RmP := Dd.sig_RmP
    sig_MP := Dd.sig_MP
    sig_WnP := Dd.sig_WnP
    sig_mkP := Dd.sig_mkP
    sig_XP := Dd.sig_XP
    sig_wmP := Dd.sig_wmP
    sig_wm0P := Dd.sig_wm0P
    sig_wm1P := Dd.sig_wm1P
    sig_NP := Dd.sig_NP
    hmkP := Dd.hmkP
    heP := Dd.heP
    htP := Dd.htP
    hvP := Dd.hvP
    sig_FE := Dd.sig_FE
    sig_TabE := Dd.sig_TabE
    sig_MetaE := Dd.sig_MetaE
    sig_WM0E := Dd.sig_WM0E
    sig_WM1E := Dd.sig_WM1E
    sig_HYE := Dd.sig_HYE
    sig_JE := Dd.sig_JE
    sig_WmE := Dd.sig_WmE
    sig_RmE := Dd.sig_RmE
    sig_ME := Dd.sig_ME
    sig_WnE := Dd.sig_WnE
    sig_mkE := Dd.sig_mkE
    sig_XE := Dd.sig_XE
    sig_wmE := Dd.sig_wmE
    sig_wm0E := Dd.sig_wm0E
    sig_wm1E := Dd.sig_wm1E
    sig_wyE := Dd.sig_wyE
    sig_NE := Dd.sig_NE
    hmkE := Dd.hmkE
    heE := Dd.heE
    htE := Dd.htE
    hvE := Dd.hvE
    hES := R.hES
    hmV := R.hmV
    hmR := R.hmR
    hmP := R.hmP
    itm_Pr := R.itm_Pr
    hnI := R.hnI
    znU := R.znU
    zRB := R.zRB
    hnLab := R.hnLab
    htot := R.htot
    htotR := R.htotR
    hS4000 := R.hS4000
    hvofB := R.hvofB
    hrclB := R.hrclB
    hvofBW := R.hvofBW
    hrclBW := R.hrclBW
    hun := R.hun
    hoff0 := R.hoff0
    hoffS := R.hoffS
    hW := R.hW
    hsp := R.hsp
    hd := R.hd
    hEPB := R.hEPB
    hHv := R.hHv
    ec_FT := Dd.ec_FT
    ec_FA := Dd.ec_FA
    ec_wm := Dd.ec_wm
    ec_X := Dd.ec_X
    w8 := w8
    hbody := Dd.hbody
    htb := Dd.htb
    hPr := R.hPr
    hDW := R.hDW
    S := R.S
    hw1 := R.hw1
    hw5 := R.hw5
    hwb := R.hwb
    hxqE := R.hxqE
    hrep := R.hrep
    hxqT := R.hxqT
    hXb := R.hXb
    hKb := R.hKb
    hBb := R.hBb
    hLb := R.hLb
    h1b := R.h1b
    hth := Dd.hth
    hT := Dd.hT
    hA := Dd.hA
    hbA := Dd.hbA
    hbT := Dd.hbT
    hMl := Dd.hMl
    hlX := Dd.hlX
    hwA := Dd.hwA
    hwT := Dd.hwT
    ec_hW := Dd.ec_hW
    hPA := Dd.hPA
    hcls := Dd.hcls
    eg_FT := Dd.eg_FT
    eg_FA := Dd.eg_FA
    eg_wm := Dd.eg_wm
    eg_X := Dd.eg_X
    eg_HY := Dd.eg_HY
    eg_hbody := Dd.eg_hbody
    eg_htb := Dd.eg_htb
    eg_hPr := R.eg_hPr
    hw4 := R.hw4
    eg_hwb := R.eg_hwb
    eg_hKc := Dd.eg_hKc
    hG := Dd.hG
    hFT := Dd.hFT
    hFA := Dd.hFA
    hHY := Dd.hHY
    eg_hT := Dd.eg_hT
    eg_hA := Dd.eg_hA
    haX := Dd.haX
    eg_hwA := Dd.eg_hwA
    eg_hwT := Dd.eg_hwT
    hwY := Dd.hwY
    hW16 := Dd.hW16
    eg_hW := Dd.eg_hW
    er_X := Dd.er_X
    er_N8 := Dd.er_N8
    er_PV8 := Dd.er_PV8
    er_Cb8 := Dd.er_Cb8
    er_Y8 := Dd.er_Y8
    er_sPV8 := Dd.er_sPV8
    er_sN8 := Dd.er_sN8
    er_tS8 := Dd.er_tS8
    er_tF8 := Dd.er_tF8
    er_eS8 := Dd.er_eS8
    er_eF8 := Dd.er_eF8
    er_rs8 := Dd.er_rs8
    er_fb8 := Dd.er_fb8
    er_hbody := Dd.er_hbody
    er_htb := Dd.er_htb
    er_hPr := R.er_hPr
    hsN := Dd.hsN
    hvN := Dd.hvN
    hsP := Dd.hsP
    er_hvP := Dd.er_hvP
    hRS := Dd.hRS
    hF := Dd.hF
    hCb := Dd.hCb
    hX := Dd.hX
    hP1 := Dd.hP1
    hY := Dd.hY
    er_hW := Dd.er_hW
    hNW := Dd.hNW
    hPV := Dd.hPV
    hSm := Dd.hSm
    hfm := Dd.hfm
    en_X := Dd.en_X
    en_N8 := Dd.en_N8
    en_nP8 := Dd.en_nP8
    en_nJ8 := Dd.en_nJ8
    en_PA8 := Dd.en_PA8
    en_nPv8 := Dd.en_nPv8
    en_Cb8 := Dd.en_Cb8
    en_Y8 := Dd.en_Y8
    en_sPOOL8 := Dd.en_sPOOL8
    en_sPA8 := Dd.en_sPA8
    en_snPv8 := Dd.en_snPv8
    en_sN8 := Dd.en_sN8
    en_snP8 := Dd.en_snP8
    en_snJ8 := Dd.en_snJ8
    en_tS8 := Dd.en_tS8
    en_tF8 := Dd.en_tF8
    en_eS8 := Dd.en_eS8
    en_eF8 := Dd.en_eF8
    en_rs8 := Dd.en_rs8
    en_fb8 := Dd.en_fb8
    en_a18 := Dd.en_a18
    en_hbody := Dd.en_hbody
    en_htb := Dd.en_htb
    en_hPr := R.en_hPr
    hw2 := R.hw2
    en_hwb := R.en_hwb
    hsN' := Dd.hsN'
    hvN' := Dd.hvN'
    hsP' := Dd.hsP'
    hvP' := Dd.hvP'
    hsJ' := Dd.hsJ'
    hvJ' := Dd.hvJ'
    hsO := Dd.hsO
    hvO := Dd.hvO
    hsA := Dd.hsA
    hvA := Dd.hvA
    en_hsN := Dd.en_hsN
    en_hvN := Dd.en_hvN
    hPool := R.hPool
    ha1b := R.ha1b
    en_hRS := Dd.en_hRS
    en_hF := Dd.en_hF
    en_hCb := Dd.en_hCb
    hj := Dd.hj
    hJ := Dd.hJ
    ha := Dd.ha
    hPv := Dd.hPv
    hnP1 := Dd.hnP1
    hnP := Dd.hnP
    hPA1 := Dd.hPA1
    en_hPA := Dd.en_hPA
    en_hW := Dd.en_hW
    en_hNW := Dd.en_hNW
    hnPW := Dd.hnPW
    hnJW := Dd.hnJW
    hnP8 := Dd.hnP8
    hnJ8 := Dd.hnJ8
    hPA8 := Dd.hPA8
    hnPv8 := Dd.hnPv8
    ha1 := Dd.ha1
    en_hSm := Dd.en_hSm
    en_hfm := Dd.en_hfm
    sr_w := R.sr_w
    sr_hPr := R.sr_hPr
    hHr := R.hHr
    hnB := R.hnB
    sr_hdW := R.sr_hdW
    hnCR := R.hnCR
    hnCJ := R.hnCJ
    hxt := R.hxt
    sr_S := R.sr_S
    sr_hw := R.sr_hw
    hpool0 := R.hpool0
    sr_ha1 := R.sr_ha1
    hbK := R.hbK
    hBW := R.hBW
    hbv := R.hbv
    hbS := R.hbS
    hdSr_Pr := R.hdSr_Pr
    e47 := O.e47
    e48 := O.e48
    e49 := O.e49
    e50 := O.e50
    e6 := O.e6
    e7 := O.e7
    e9 := O.e9
    enR := O.enR
    e15 := O.e15
    e29 := O.e29
    hdEt_Pr := R.hdEt_Pr
    hdGs_Pr := R.hdGs_Pr
    e1 := O.e1
    e2 := O.e2
    e3 := O.e3
    e4 := O.e4
    e5 := O.e5
    hdGsv_e2 := O.hdGsv_e2
    hdGsv_e4 := O.hdGsv_e4
    hER := R.hER
    hK := R.hK
    hg := R.hg
    hrow_hnP := R.hrow_hnP
    hs := R.hs
    hc := R.hc
    rz_Pr := R.rz_Pr
    gsSt_Pr := R.gsSt_Pr
    et_Pr := R.et_Pr
    hpS_nl := R.hpS_nl
    hb := R.hb
    gsSc_nl := R.gsSc_nl
    hlib := R.hlib
    gsSc_hb := R.gsSc_hb
    h1 := R.h1
    h2 := R.h2
  }


end

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

@[expose] public section


/-!
# ASM bucket T3: the 157-field residual `Sr2lnkrtTuAsASMTRes` (`ModSr2LayNestedKindRamTuAsASMT3a`)

Prefix `sr2lnkrtTuAsASMT3`. Agent T3, 2026-12-24.  (see the table; bucket T `ModSr2LayNestedKindRamTuAsASMTa` defines `Sr2lnkrtTuAsASMTRes`, 157 fields).

## FIELD TABLE: `Sr2lnkrtTuAsASMTRes` = Pg (40) + Sz (19) + derived (13) + `Sr2lnkrtTuAsASMT3Rest` (85)
`sr2lnkrtTuAsASMT3_res Pg Sz Rs hlim hWb hBd : Sr2lnkrtTuAsASMTRes ..` assembles all 157 (extra scalars: `hlim : lim.space = PB + D` (lim = `WP5bLim0 lim (PB+D)`),
`hWb : PB + D + 4000 Zb <= word` (a `need.word` item of bucket P), `hBd : pl.Bd = Zb` (`NU5_ties`: `pl.Bd = cfg.Zb`, `cfg.Zb = Zb`)).
  Inputs: `hpl`, `hAt : Sr2lnkraAt P nl i hb body (TP17H Eb HE sp hb pdivB ppvB)`, `hnl : sp.nl = nl`, `hsh` (the choice of `sp.tail`, `gap_sp`),
  `hhb : cfg.hb = hb + 1 + HE.length`, `hpS hpG`, and `WP1dRes` (`hStd` = `WP1d_std_of_ok` / bucket P `_G0`, `hAr` = slots in `[B0+LayK, E)` (`hlay.2`), `hDall` = depth of the 33 bodies `<= D`).
  Inputs (exact): `hzdef` (TP17 rfl tie of `z`), `hcn hnB hnF hnI hnPv` (SZ9f), `hpl`, `hFcl : F.nCls = PA * numR` (frame class count), `hnEc : nE <= (sr2lcEdges ..).card` (loader/Ed post `mu EDG = nE`; `hnEd : pl.nE <= SZnEd` follows by `NU5_ties` `pl.nE = z.nE`);
  `hnGb` is `rfl` + `sr2lnks_G` (`sr2lnklG ent = L.nb`), `hNpos` is `rfl` (`sig.N = nktNPos`).
* DERIVED (13, proved in `_res`): `hnT1` (from `hxqT 0`), `hsp hES hW` (from `hlim hWb hEPB`), `hXb hKb hLb h1b` (restrictions of `hxW hκW hlW h1W`), `znU zRB` (= `hIB hRB`), `hK hg hc` (from `hbK hbv` and `hBd`).
* RESIDUAL (`Rest`, producer of each field; none is known false):
  - TP17 rfl ties / run definitions: `hpl hz hnIz hER hxt` (`hz`: from `hhdef`; `hnIz : h.nI <= z.nI`: from `hhdef` + `hz8`), `hoff0 hoffS` (`off` is the prefix-sum of `lab.cR`);
  - SPACE BUDGET (`WP4d_layout` `_layout_bnd`, `WP4e_layout_lt` at `lim0`, `WP5bd`; `hdone` from TD9 `_tabs_le`): `hsub hS hE hlow hZsp C hEPB hHv hd hDW hdW hJB hSG hS4000` (`hd : d+3 < depth` from `Ok`: bucket P `_G0`);
  - SZ atoms `<= Zb` (SZ9 `tightD`, `Zb = Zc*Y1`): `hRB hSB hIB hc1 hpj hoff hnl hnG hxW hκW hlW h1W hnI hnLab htot htotR hBb hbK hbv hbS hs hnB hrow_hnP hnCR hnCJ`
    (`hrow_hnP` and `hbv`'s `nP <= Bd` need an edge: `nE = 0` legal, so `hrow_hnP : pl.nP <= Zb` comes from `nP <= Zb` of bucket P, not from `hbv`; `hnG : 1 <= L.nb` from `Sr2LaySpecOK.nb_pos`);
  - `hpIn hpOut`: cell addresses `<= Zb`: KNOWN OPEN (WP5bc note), kept as stated in `Res`;
  - LOADER memory (`WP2Hdr` / `WP7b_loader`): `ei_hloc ed_hloc ph_hloc hμ lo_hloc lv_hloc hLnn hLw ox_hloc st_hloc hmV hmR hmP hvofB hrclB hvofBW hrclBW hun hPool hpool0`;
  - EDGE WORDS (NU10 edge word bounds, `hrow_hnP hnP hz`): `S hw1 hw2 hw4 hw5 hwb eg_hwb en_hwb hxqE hrep hxqT ha1b sr_w sr_S sr_hw sr_hdW sr_ha1`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 16000000

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

structure Sr2lnkrtTuAsASMT3Rest {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv)
    {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
    (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
    (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
    (vofB rclB : ℕ → ℕ → ℕ → ℕ)
    (lim : Limits) (P : Program) (d PB D E Zb : ℕ) (done0 : List Sr2lnkrtTuChATab)
    (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) (pS pG : ℕ)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) (w8 : ℕ → ℕ → ℕ)
    (Dd : Sr2lnkrtTuAsWP5aDec (μ0 := μ0) Z t fp π F cfg h z B0 nP xq lim PB D E Zb done0 Λ ks dg Dm pl w8) : Type where
  hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0)
  hz : h.nT = z.nT
  hsub : ∀ t' ∈ sr2lnkrtTuAsNU1Tabs h pl, t' ∈ done0
  hS : B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuAsPL1S0 B0 z done0
  hE : sr2lnkrtTuAsPL1S0 B0 z done0 + sr2lnkrtTuAsTP2Total h (sr2lnkrtTuAsPL1Pl0 Z t fp inst π F h z B0 pIn pOut nP lst qf off pj ER xq a1q PHa (sr2lnkrtTuAsNU1Pl00 Z t fp inst π F cfg h z csr ξ pIn pOut nP ER xq a1q vofB rclB)) + 1 ≤ E
  hlow : ∀ t' ∈ done0, B0 + sr2lnkrtTuLayK ≤ t'.1
  hZsp : 2 * Zb ≤ lim.space
  C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm
  hnIz : h.nI ≤ z.nI
  ei_hloc : csr.E_I + csr.eOff numR ≤ B0
  ed_hloc : csr.E_D + csr.eOff numR ≤ B0
  ph_hloc : cfg.phSrc + F.nCls ≤ B0
  hμ : ∀ i < F.nCls, μ0 (cfg.phSrc + i) = (((ξ i).val : ℕ) : ℤ)
  lo_hloc : csr.L_OFF + (numR * numJ + 1) ≤ B0
  lv_hloc : csr.L_VAL + csr.lOff (numR * numJ) ≤ B0
  hLnn : ∀ q < csr.lOff (numR * numJ), 0 ≤ μ0 (csr.L_VAL + q)
  hLw : ∀ p < csr.lOff (numR * numJ), (μ0 (csr.L_VAL + p)).toNat ≤ Zb
  ox_hloc : csr.E_OFF + (numR + 1) ≤ B0
  st_hloc : csr.T_TAB + numI * numJ ≤ B0
  hRB : sr2lnkrtTuFeRB pl.lab h.nT ≤ Zb
  hSB : sr2lnkrtTuFeSB pl.lab h.nT ≤ Zb
  hc1 : ∀ τ < h.nT, 1 ≤ pl.lab.cR τ
  hpj : ∀ τ ≤ h.nT, pj τ ≤ Zb
  hoff : ∀ τ ≤ h.nT, off τ ≤ Zb
  hpIn : pl.tt.pIn ≤ Zb
  hpOut : pl.tt.pOut ≤ Zb
  hJB : pl.tt.JB ≤ lim.space
  hSG : pl.tt.SG ≤ lim.space
  hIB : sr2lnkrtTuFiIB pl.lab h.nT ≤ Zb
  hnl : ∀ τ < h.nT, pl.lab.nLab τ = if pl.bb τ then pl.nI else 1
  hnG : 1 ≤ pl.sig.nG
  hxW : ∀ τ, pl.xv τ ≤ Zb
  hκW : ∀ τ, pl.κv τ ≤ Zb
  hlW : ∀ τ, pl.lv τ ≤ Zb
  hdW : ∀ τ, pl.dw τ ≤ lim.space
  h1W : ∀ τ, pl.k1 τ ≤ Zb
  hmV : (pl.itm.VOF, pl.itm.nV, pl.itm.vofv) ∈ done0
  hmR : (pl.itm.RCL, pl.itm.nR, pl.itm.rclv) ∈ done0
  hmP : pl.itm.PH = pl.ph.A
  hnI : 0 < pl.nI
  hnLab : ∀ τ < h.nT, pl.lab.nLab τ ≤ pl.nI
  htot : sr2lnkrtTuFeRB pl.lab h.nT * pl.nI ≤ pl.itm.nV
  htotR : sr2lnkrtTuFeRB pl.lab h.nT * pl.nI ≤ pl.itm.nR
  hS4000 : pl.itm.nV + pl.nI + sr2lnkrtTuFeRB pl.lab h.nT + h.nT + 1 ≤ lim.space + 4000 * Zb
  hvofB : ∀ τ < h.nT, ∀ ρ < pl.lab.cR τ, ∀ g < pl.lab.nLab τ, vofB τ ρ g = (pl.lab.vOf τ ρ g).elim 0 (fun v => v.val + 1)
  hrclB : ∀ τ < h.nT, ∀ ρ < pl.lab.cR τ, ∀ g < pl.lab.nLab τ, (pl.lab.vOf τ ρ g).isSome → rclB τ ρ g = pl.lab.rcl τ ρ g ∧ pl.lab.rcl τ ρ g < F.nCls
  hvofBW : ∀ τ ρ g, vofB τ ρ g ≤ Zb
  hrclBW : ∀ τ ρ g, rclB τ ρ g ≤ Zb
  hun : ∀ τ, pl.lab.un τ = true
  hoff0 : off 0 = 0
  hoffS : ∀ τ < h.nT, off (τ + 1) = off τ + pl.lab.cR τ
  hd : d + 3 < lim.depth
  hEPB : E ≤ PB
  hHv : ∀ s, 3 ≤ s → s < sr2lnkrtTuLayK → sr2lnkrtTuHvf h 0 0 0 s ≤ lim.space + 4000 * Zb
  hDW : h.DWE + pl.nE * h.nW ≤ lim.space
  S : Sr2lnkrtTuAsNU3Src PB B0 E μ0 h pl.nE w8
  hw1 : ∀ q < pl.nE, w8 q 1 = (xq q).1.val
  hw5 : ∀ q < pl.nE, w8 q 5 = (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q)
  hwb : ∀ q < pl.nE, w8 q 1 ≤ Zb
  hxqE : ∀ q < pl.nE, xq q ∈ sr2lcEdges inst π F
  hrep : ∀ q < pl.nE, sr2lnkrtTuAsTLBRep Z t fp inst π F lst pIn pOut nP qf ((sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q))
  hxqT : ∀ q, (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q) < h.nT
  hBb : ∀ τ < h.nT, sr2lnkrtTuAsTMBbf pl τ ≤ Zb
  hw4 : ∀ q < pl.nE, w8 q 4 = (xq q).2.2.2.val
  eg_hwb : ∀ q < pl.nE, w8 q 4 ≤ Zb
  hw2 : ∀ q < pl.nE, w8 q 2 = (xq q).2.1.val
  en_hwb : ∀ q < pl.nE, w8 q 2 ≤ Zb
  hPool : ∀ q < pl.nE, (h.POOL + w8 q 2 < B0 ∨ E ≤ h.POOL + w8 q 2) ∧ h.POOL + w8 q 2 < PB ∧ μ0 (h.POOL + w8 q 2) = (Dd.en_a18 q : ℤ)
  ha1b : ∀ q < pl.nE, Dd.en_a18 q ≤ Zb
  sr_w : ℕ → ℕ → ℕ
  hnB : 16 * (8 * pl.nE + 10) ≤ pl.Bd
  sr_hdW : ∀ a ∈ pl.hdSrL, a ≤ lim.space + Zb
  hnCR : h.nT ≤ pl.nCR
  hnCJ : h.nT ≤ pl.nCJ
  hxt : ∀ q < pl.nE, pl.lab.etup (pl.xq q) < h.nT
  sr_S : Sr2lnkrtTuAsNU3Src PB B0 E μ0 h pl.nE sr_w
  sr_hw : ∀ q < pl.nE, ∀ f < 5, sr_w q (f + 1) = ([(pl.xq q).1.val, (pl.xq q).2.1.val, (pl.xq q).2.2.1.val, (pl.xq q).2.2.2.val, pl.lab.etup (pl.xq q)] : List ℕ).getD f 0
  hpool0 : ∀ j < numJ, μ0 (h.POOL + j) = (sr2lnkrtTuJiPv pl.π j : ℤ) ∧ h.POOL + j < PB ∧ (h.POOL + j < B0 ∨ E ≤ h.POOL + j)
  sr_ha1 : ∀ q < pl.nE, pl.a1q q = sr2lnkrtTuJiPv pl.π (pl.xq q).2.1.val
  hbK : ∀ q < pl.nE, sr2lnkrtTuFeK pl.lab (pl.xq q) ≤ pl.Bd ∧ 1 ≤ numJ
  hbv : ∀ q < pl.nE, pl.lab.eg (pl.xq q) ≤ pl.Bd ∧ (pl.F.cls ((pl.xq q).1, pl.π (pl.xq q).2.1)).val ≤ pl.Bd ∧ pl.lab.erow (pl.xq q) ≤ pl.Bd ∧ pl.lab.ename (pl.xq q) ≤ pl.Bd ∧ pl.a1q q ≤ pl.Bd ∧ h.DWE + q * h.nW ≤ lim.space ∧ pl.lab.cR (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ pl.lab.cJ (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ numR ≤ pl.Bd ∧ pl.nP ≤ pl.Bd ∧ numJ ≤ pl.Bd ∧ nPv ≤ pl.Bd ∧ h.nW ≤ pl.Bd
  hbS : ∀ q < pl.nE, sr2lnkrtTuFeSB pl.lab (pl.lab.etup (pl.xq q)) + pl.lab.cR (pl.lab.etup (pl.xq q)) * pl.lab.cJ (pl.lab.etup (pl.xq q)) ≤ pl.Bd
  hER : pl.ER = sr2lnkrtTuAsNU4ER pl.lab pl.π pl.F pl.nP pl.xq pl.nE
  hrow_hnP : pl.nP ≤ Zb
  hs : ∀ c < pl.nE, sr2lnkrtTuEwS1 pl.lab (pl.xq c) ≤ Zb

structure Sr2lnkrtTuAsASMT3Sz {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv)
    {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
    (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
    (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
    (vofB rclB : ℕ → ℕ → ℕ → ℕ)
    (lim : Limits) (P : Program) (d PB D E Zb : ℕ) (done0 : List Sr2lnkrtTuChATab)
    (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) (pS pG : ℕ)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) (w8 : ℕ → ℕ → ℕ)
    (Dd : Sr2lnkrtTuAsWP5aDec (μ0 := μ0) Z t fp π F cfg h z B0 nP xq lim PB D E Zb done0 Λ ks dg Dm pl w8) : Type where
  SZN : ℕ
  SZE : ℚ
  SZEe : ℚ
  SZC1 : ℝ
  SZC3 : ℝ
  SZC4 : ℝ
  SZnU : ℕ
  SZnSE : ℕ
  SZnSL : ℕ
  SZnEd : ℕ
  SZnPos : ℕ
  SZnGb : ℕ
  SZnUb : ℕ
  SZcapA : ℕ
  SZeRec : ℕ
  SZ : Sr2lnkrtTuSzTightAll SZN SZE SZEe z SZC1 SZC3 SZC4 SZnU SZnSE SZnSL numR numJ numI SZnEd (csr.eOff numR) (csr.lOff (numR * numJ)) F.nCls SZnPos SZnGb SZnUb SZcapA SZeRec
  hnEd : pl.nE ≤ SZnEd
  hnGb : pl.sig.nG ≤ SZnGb
  hNpos : pl.sig.N ≤ SZnPos


/-- **Program group** (38 fields + `hStd hHr`): `WP1d_program` with the family constants of `NU5Pl` (`_tie_of`, `_pties_of`, both `rfl`). -/
noncomputable def sr2lnkrtTuAsASMT3_prog {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv)
    {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
    (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
    (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
    (vofB rclB : ℕ → ℕ → ℕ → ℕ)
    (lim : Limits) (P : Program) (d PB D E Zb : ℕ) (done0 : List Sr2lnkrtTuChATab)
    (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) (pS pG : ℕ)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) (w8 : ℕ → ℕ → ℕ)
    (Dd : Sr2lnkrtTuAsWP5aDec (μ0 := μ0) Z t fp π F cfg h z B0 nP xq lim PB D E Zb done0 Λ ks dg Dm pl w8) 
    {body Eb pdivB ppvB : Stmt} {HE : List Stmt} {sp : Sr2lnkrtTuAsHSpec} {nl i hb : ℕ}
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0))
    (hAt : Sr2lnkraAt P nl i hb body (sr2lnkrtTuAsTP17H Eb HE sp hb pdivB ppvB))
    (hnl : sp.nl = nl)
    (hsh : sp.tail.map (·.sh) = sr2lnkrtTuAsWP1dShs ⟨pIn, pOut, sr2lnklG ent, cfg.eT, cfg.eE, cfg.eP, 8, cfg.bEg, cfg.bEr, cfg.bEn, cfg.bEc⟩)
    (hhb : cfg.hb = hb + 1 + HE.length)
    (hpS : pS = sr2lnkrtTuAsNU1P (hb + 1 + HE.length) 26) (hpG : pG = sr2lnkrtTuAsNU1P (hb + 1 + HE.length) 32)
    (Res : Sr2lnkrtTuAsWP1dRes lim D B0 E h pl ⟨pIn, pOut, sr2lnklG ent, cfg.eT, cfg.eE, cfg.eP, 8, cfg.bEg, cfg.bEr, cfg.bEn, cfg.bEc⟩) :
    Sr2lnkrtTuAsWP1dProg lim P D B0 E pS pG pl := by
  have ht := sr2lnkrtTuAsWP1d_tie_of Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0)
  have hp := sr2lnkrtTuAsWP1d_pties_of Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0) hhb
  subst hpl
  exact sr2lnkrtTuAsWP1d_program hAt hnl hsh ht hp hpS hpG Res

section SZ

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (hset : Sr2StepSetup S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (hnc : 0 < nc) {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lnkEmax L) {N : ℕ}
  (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
  {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  {csr : SrListCsr inst μ} {lim : Light.Limits} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}
  (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE)
  (rd : Sr2lcRd numI w)
  (φ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es) →
    Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es))
  (hom : Sr2lnkxOmOK L nc om)
  {cn : ℕ → ℕ} {nE nB nI nF nPv nTg : ℕ}

include hk hL hset om hnc hη hηm hN hpre hom

/-- **SZ group, the bundle at `z = PSz ..`**: `sr2lnkrtTuAsSZI_all` with `z` named by its defining tie `hzdef` (the TP17 `rfl` tie). -/
theorem sr2lnkrtTuAsASMT3_SZ (z : Sr2lnkrtTuSz)
    (hzdef : z = sr2lnkrtTuAsPSz (sr2lnkiLab hk hL nc om η N es inst π rd φ) cn nE nB nI nF numJ nP nPv nTg)
    (hcn : ∀ τ, cn τ ≤ 2 ^ (sr2lnktNS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
      ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
      (sr2lnkreY hk hL nc om η N es φ)
      (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
        ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
        (sr2lnkreY hk hL nc om η N es φ) inst
        (fun j => (Fin.castLE (le_max_left _ _) (π j) :
          Fin (sr2lnkdNPv L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es nP)))
        (sr2lnkdFrame L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es (numR := numR) π φ)
        τ).1
      (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
        ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
        (sr2lnkreY hk hL nc om η N es φ) inst
        (fun j => (Fin.castLE (le_max_left _ _) (π j) :
          Fin (sr2lnkdNPv L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es nP)))
        (sr2lnkdFrame L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es (numR := numR) π φ)
        τ).2.1
      (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
        ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
        (sr2lnkreY hk hL nc om η N es φ) inst
        (fun j => (Fin.castLE (le_max_left _ _) (π j) :
          Fin (sr2lnkdNPv L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es nP)))
        (sr2lnkdFrame L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es (numR := numR) π φ)
        τ).2.2.1).card)
    (hnB : nB = (sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es))
    (hnF : nF = (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es))
    (hnI : nI = sr2lnktNI (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es))
    (hnPv : nPv = max nP ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es))) :
    Sr2lnkrtTuSzTightAll N (sr2lnkraE S L η N es)
      (sr2lnkraE S L η N es - (S.st (es.map (srExchRate N))).A - η) z
      (24 * (sr2lnkrtTuAsSZM L nc η : ℝ) ^ 6) (24 * (sr2lnkrtTuAsSZHM L nc η : ℝ) ^ 6)
      (24 * (sr2lnkrtTuAsSZIM L nc η : ℝ) ^ 7)
      (sr2lnkrtTuFiIB (sr2lnkiLab hk hL nc om η N es inst π rd φ) (sr2lnkiLab hk hL nc om η N es inst π rd φ).nT)
      (sr2lnkrtTuFeRB (sr2lnkiLab hk hL nc om η N es inst π rd φ) (sr2lnkiLab hk hL nc om η N es inst π rd φ).nT)
      (sr2lnkrtTuFeSB (sr2lnkiLab hk hL nc om η N es inst π rd φ) (sr2lnkiLab hk hL nc om η N es inst π rd φ).nT)
      numR numJ numI
      (sr2lcEdges inst (fun j => Fin.castLE (le_max_left _ _) (π j))
        (sr2lnkdFrame L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es (numR := numR) π φ)).card
      (csr.eOff numR) (csr.lOff (numR * numJ))
      ((sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es) * numR)
      ((sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es)) L.nb
      (sr2lnkrtTuFiIB (sr2lnkiLab hk hL nc om η N es inst π rd φ) (sr2lnkiLab hk hL nc om η N es inst π rd φ).nT)
      inst.capA
      (sr2lnkrtTuFiIB (sr2lnkiLab hk hL nc om η N es inst π rd φ) (sr2lnkiLab hk hL nc om η N es inst π rd φ).nT) := by
  subst hzdef
  exact sr2lnkrtTuAsSZI_all hk hL hset nc om hnc hη hηm hN hpre rd φ hom hcn hnB hnF hnI hnPv

end SZ

/-- **Packaging of the SZ group**: `Sz` from the bundle (at `nCls := F.nCls`, use `hFcl : F.nCls = PA * numR` to rewrite) and the three count ties. -/
def sr2lnkrtTuAsASMT3_szOf {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv)
    {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
    (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
    (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
    (vofB rclB : ℕ → ℕ → ℕ → ℕ)
    (lim : Limits) (P : Program) (d PB D E Zb : ℕ) (done0 : List Sr2lnkrtTuChATab)
    (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) (pS pG : ℕ)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) (w8 : ℕ → ℕ → ℕ)
    (Dd : Sr2lnkrtTuAsWP5aDec (μ0 := μ0) Z t fp π F cfg h z B0 nP xq lim PB D E Zb done0 Λ ks dg Dm pl w8) 
    {SZN : ℕ} {SZE SZEe : ℚ} {SZC1 SZC3 SZC4 : ℝ} {SZnU SZnSE SZnSL SZnEd SZnPos SZnGb SZnUb SZcapA SZeRec : ℕ}
    (SZ : Sr2lnkrtTuSzTightAll SZN SZE SZEe z SZC1 SZC3 SZC4 SZnU SZnSE SZnSL numR numJ numI SZnEd (csr.eOff numR) (csr.lOff (numR * numJ)) F.nCls SZnPos SZnGb SZnUb SZcapA SZeRec)
    (hnEd : pl.nE ≤ SZnEd) (hnGb : pl.sig.nG ≤ SZnGb) (hNpos : pl.sig.N ≤ SZnPos) :
    Sr2lnkrtTuAsASMT3Sz Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim P d PB D E Zb done0 Λ ks dg Dm pS pG pl w8 Dd :=
  { SZN := SZN, SZE := SZE, SZEe := SZEe, SZC1 := SZC1, SZC3 := SZC3, SZC4 := SZC4, SZnU := SZnU, SZnSE := SZnSE,
    SZnSL := SZnSL, SZnEd := SZnEd, SZnPos := SZnPos, SZnGb := SZnGb, SZnUb := SZnUb, SZcapA := SZcapA, SZeRec := SZeRec,
    SZ := SZ, hnEd := hnEd, hnGb := hnGb, hNpos := hNpos }

section SZRes

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (hset : Sr2StepSetup S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (hnc : 0 < nc) {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lnkEmax L) {N : ℕ}
  (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
  {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  {csr : SrListCsr inst μ} {limS : Light.Limits} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}
  (hpre : Sr2lcPre S η N es inst μ csr limS π POOL SLOTS BASE)
  (rd : Sr2lcRd numI w)
  (φ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es) →
    Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es))
  (hom : Sr2lnkxOmOK L nc om)
  {cn : ℕ → ℕ} {nE nB nI nF nPv nTg : ℕ}

include hk hL hset om hnc hη hηm hN hpre hom


end SZRes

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
# Nested kind RAM, wTups package: deriving NU9 LAB/NUMERIC bounds (`ModSr2LayNestedKindRamTuAsNU10a`)

Prefix `sr2lnkrtTuAsNU10`. Agent NU10. Fields are those of `Sr2lnkrtTuAsNU9Hyp` (ModSr2LayNestedKindRamTuAsNU9a).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section Nat

theorem sr2lnkrtTuAsNU10_nat_le {x Zb K N : ℕ} {C : ℝ} {E : ℚ} (h : (x : ℝ) ≤ sr2lcPow C K N E)
    (hZ : sr2lcPow C K N E ≤ (Zb : ℝ)) : x ≤ Zb := by
  exact_mod_cast h.trans hZ

/-- the `hZ0`-style atom `8 * p ≤ Zb` gives `p ≤ Zb`. -/
theorem sr2lnkrtTuAsNU10_atom8 {p : ℝ} {Zb : ℕ} (h : 8 * p ≤ (Zb : ℝ)) (hp : 0 ≤ p) : p ≤ (Zb : ℝ) := by
  linarith

end Nat

section Sums

theorem sr2lnkrtTuAsNU10_sums {N : ℕ} {E : ℚ} {C : ℝ} {numR numJ nPv : ℕ} {lab : Sr2ltmLab numR numJ nPv}
    {nT Zb nU nSE nSL : ℕ} (B : Sr2lnkrtTuSzTightB N E C nU nSE nSL) (hZ : sr2lcPow C 0 N E ≤ (Zb : ℝ))
    (hU : sr2lnkrtTuFiIB lab nT ≤ nU) (hE : sr2lnkrtTuFeRB lab nT ≤ nSE) (hL : sr2lnkrtTuFeSB lab nT ≤ nSL) :
    sr2lnkrtTuFiIB lab nT ≤ Zb ∧ sr2lnkrtTuFeRB lab nT ≤ Zb ∧ sr2lnkrtTuFeSB lab nT ≤ Zb :=
  ⟨hU.trans (sr2lnkrtTuAsNU10_nat_le B.nU hZ), hE.trans (sr2lnkrtTuAsNU10_nat_le B.nSE hZ),
    hL.trans (sr2lnkrtTuAsNU10_nat_le B.nSL hZ)⟩

/-- the ties `FeRB lab lab.nT = totW`, `XpV cJ 1 lab.nT = totJ` for `z = sr2lnkrtTuAsPSz lab ..`. -/
theorem sr2lnkrtTuAsNU10_psz {numR numJ nPv : ℕ} (lab : Sr2ltmLab numR numJ nPv) (cn : ℕ → ℕ)
    (nE nB nI nF numJ' nPJ nPv' nTg : ℕ) :
    sr2lnkrtTuFeRB lab lab.nT = (sr2lnkrtTuAsPSz lab cn nE nB nI nF numJ' nPJ nPv' nTg).totW ∧
    sr2lnkrtTuXpV lab.cJ (fun _ => 1) lab.nT = (sr2lnkrtTuAsPSz lab cn nE nB nI nF numJ' nPJ nPv' nTg).totJ := by
  refine ⟨?_, rfl⟩
  simp [sr2lnkrtTuFeRB, sr2lnkrtTuAsPSz, sr2lnkrtTuXpV]

end Sums

section Itm

/-- `htot htotR hS4000` (with `nV = nR = nI * totW`). -/
theorem sr2lnkrtTuAsNU10_itm {N : ℕ} {E : ℚ} {C1 C4 : ℝ} {z : Sr2lnkrtTuSz}
    {nU nSE nSL numR numJ numI nEd nEr nLv nCls nPos nGb nUb capA Zb : ℕ}
    (T : Sr2lnkrtTuSzTight N E C1 z.totW z.totN z.totJ z.nI z.nW z.nInv z.nMK)
    (D : Sr2lnkrtTuSzTightD N E C4 z numR numJ numI nEd nEr nLv nCls nPos nGb nUb capA)
    (hZa : sr2lcPow C1 0 N E ≤ (Zb : ℝ)) (hZ0 : 8 * sr2lcPow C4 0 N E ≤ (Zb : ℝ))
    {nI nT RB space : ℕ} (hnIz : nI ≤ z.nI) (hnT : nT = z.nT)
    (hRB : RB ≤ Zb) (hRBw : RB ≤ z.totW) (hRB1 : 1 ≤ RB) :
    RB * nI ≤ nI * z.totW ∧
    nI * z.totW + nI + RB + nT + 1 ≤ space + 4000 * Zb := by
  have h0 : 0 ≤ sr2lcPow C4 0 N E := by have := D.one; linarith
  have hD := sr2lnkrtTuAsNU10_atom8 hZ0 h0
  have hV : z.totW * z.nI ≤ Zb := sr2lnkrtTuAsNU10_nat_le T.totW_nI hZa
  have hN : nT ≤ Zb := sr2lnkrtTuAsNU10_nat_le (hnT ▸ D.nT) hD
  have hI : nI ≤ Zb := by
    have h2 : z.nI ≤ z.totW * z.nI := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h1Z : 1 ≤ Zb := by
    have : (1 : ℕ) ≤ Zb := sr2lnkrtTuAsNU10_nat_le (by simpa using D.one) hD
    exact this
  have hV' : nI * z.totW ≤ Zb := by
    calc nI * z.totW ≤ z.nI * z.totW := Nat.mul_le_mul_right _ hnIz
      _ = z.totW * z.nI := Nat.mul_comm _ _
      _ ≤ Zb := hV
  refine ⟨by rw [Nat.mul_comm nI]; exact Nat.mul_le_mul_right _ hRBw, ?_⟩
  clear * - hV' hI hRB hN h1Z
  omega

end Itm

section Off

/-- `hoff`, `hpj`. -/
theorem sr2lnkrtTuAsNU10_off {numR numJ nPv : ℕ} {lab : Sr2ltmLab numR numJ nPv} {nT Zb totJ : ℕ} {off pj : ℕ → ℕ}
    (hRB : sr2lnkrtTuFeRB lab nT ≤ Zb) (h0 : off 0 = 0)
    (hs : ∀ τ < nT, off (τ + 1) = off τ + lab.cR τ)
    (hp0 : pj 0 = 0) (hps : ∀ τ < nT, pj (τ + 1) = pj τ + lab.cJ τ)
    (htJ : sr2lnkrtTuXpV lab.cJ (fun _ => 1) nT ≤ totJ) (hT : totJ ≤ Zb) :
    (∀ τ ≤ nT, off τ ≤ Zb) ∧ (∀ τ ≤ nT, pj τ ≤ Zb) := by
  refine ⟨?_, ?_⟩
  · have := sr2lnkrtTuAsNU5_off_eq_RB (lab := lab) (cr := lab.cR) h0 hs (fun _ _ => rfl)
    intro τ hτ
    rw [this τ hτ]
    exact (sr2lnkrtTuAsNU5_RB_le hRB).1 τ hτ
  · have e : ∀ τ ≤ nT, pj τ = ∑ j ∈ range τ, lab.cJ j := by
      intro τ
      induction τ with
      | zero => intro _; simp [hp0]
      | succ n ih =>
        intro hn
        rw [hps n (by omega), ih (by omega), Finset.sum_range_succ]
    intro τ hτ
    rw [e τ hτ]
    calc ∑ j ∈ range τ, lab.cJ j ≤ ∑ j ∈ range nT, lab.cJ j :=
          Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hτ)
      _ = sr2lnkrtTuXpV lab.cJ (fun _ => 1) nT := by simp [sr2lnkrtTuXpV]
      _ ≤ Zb := htJ.trans hT

end Off


section Cols

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)
  {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
  (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
  (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
  (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
  (vofB rclB : ℕ → ℕ → ℕ → ℕ) (S0 : ℕ)

/-- `hxW hκW hlW h1W` (all `τ`; `hXb hKb hLb h1b` by restriction), `hBb`. -/
theorem sr2lnkrtTuAsNU10_cols {Zb : ℕ} (hTag : Z.nTag t ≤ Zb) (hFam : Z.nFam t ≤ Zb) (h1 : 1 ≤ Zb) :
    let pl := sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0
    (∀ τ, pl.xv τ ≤ Zb) ∧ (∀ τ, pl.κv τ ≤ Zb) ∧ (∀ τ, pl.lv τ ≤ Zb) ∧ (∀ τ, pl.k1 τ ≤ Zb) ∧
    (∀ τ, sr2lnkrtTuAsTMBbf pl τ ≤ Zb) := by
  intro pl
  have T := sr2lnkrtTuAsNU5_tabs Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0
  obtain ⟨-, -, -, -, -, -, -, -, -, hx, hk, hl, h1', -, hbb, -⟩ := T
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro τ; rw [hx]; exact (sr2lnkec_tagIx_lt Z t _).le.trans hTag
  · intro τ; rw [hk]; exact (sr2lnkec_famIx_lt Z t _).le.trans hFam
  · intro τ; rw [hl]; exact (sr2lnkec_tagIx_lt Z t _).le.trans hTag
  · intro τ; rw [h1']; exact (sr2lnkec_famIx_lt Z t _).le.trans hFam
  · intro τ; unfold sr2lnkrtTuAsTMBbf; split_ifs <;> omega

end Cols

section Edge



/-- `nPv ≤ Zb` from `tight.nInv` and the tie `nPv ≤ z.nInv` (`nInv = (numJ/nP + 1) * nPv`). -/
theorem sr2lnkrtTuAsNU10_nPv {N : ℕ} {E : ℚ} {C1 : ℝ} {z : Sr2lnkrtTuSz} {Zb nPv : ℕ}
    (T : Sr2lnkrtTuSzTight N E C1 z.totW z.totN z.totJ z.nI z.nW z.nInv z.nMK)
    (hZa : sr2lcPow C1 0 N E ≤ (Zb : ℝ)) (hn : nPv ≤ z.nInv) : nPv ≤ Zb :=
  hn.trans (sr2lnkrtTuAsNU10_nat_le T.nInv hZa)

/-- `hnT1 hxt hs`. -/
theorem sr2lnkrtTuAsNU10_edge {numR numJ nPv nT Zb : ℕ} {lab : Sr2ltmLab numR numJ nPv}
    {xq : ℕ → Sr2lcEdge numR numJ nPv} (hxqT : ∀ q, lab.etup (xq q) < nT)
    (hSB : sr2lnkrtTuFeSB lab nT ≤ Zb) :
    1 ≤ nT ∧ (∀ c, sr2lnkrtTuEwS1 lab (xq c) ≤ Zb) := by
  refine ⟨by have := hxqT 0; omega, fun c => ?_⟩
  unfold sr2lnkrtTuEwS1
  split_ifs with hc
  · have := sr2lnkrtTuFe_slot_lt (lab := lab) (hxqT c) hc.1 hc.2
    omega
  · exact Nat.zero_le _

end Edge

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
# ASM bucket T4: TP17 ties, space budget, SZ atoms of `Sr2lnkrtTuAsASMT3Rest` (`ModSr2LayNestedKindRamTuAsASMT4a`)

Prefix `sr2lnkrtTuAsASMT4`. Agent T4, 2026-12-24. Partner T5 does loader memory and edge words.

## FIELD TABLE (field of `Sr2lnkrtTuAsASMT3Rest` -> producer -> lemma in this bucket)

### (a) TP17 ties (layer a, this file)
| field | producer | lemma |
| `hpl` | run definition `pl := NU5Pl ..` (`rfl` at TP17; NO derivation possible, it is the definition of `pl`) | input `hpl` |
| `hz : h.nT = z.nT` | `hhdef : h = TP17h ..` (`LayHv.nT := z.nT`) | `_hties` |
| `hnIz : h.nI <= z.nI` | same (`LayHv.nI := z.nI`, so `le_rfl`) | `_hties` |
| `hER : pl.ER = NU4ER pl.lab pl.π pl.F pl.nP pl.xq pl.nE` | run definition `hERdef : ER = NU4ER (sr2lnktLab ..) π F nP xq z.nE` (`ER` = the sorted edge list; `pl.ER = ER`, `pl.nE = z.nE` are `rfl` fields of `NU5Pl`) | `_hER` |
| `hxt : forall q < pl.nE, pl.lab.etup (pl.xq q) < h.nT` | `hxqT` (T5's field `hxqT`, applied to `q`) | `_hxt` |
| `hoff0 hoffS` | run definition `hoffdef : forall tau, off tau = sum_{i<tau} lab.cR i` | `_hoff` |
(`hER` is NOT a tie but the DEFINITION of the sorted list `ER`: it is the TP17 choice `ER := NU4ER ..`, `NU4ER` = insertion sort of `xq 0 .. xq (nE-1)` by row order; consumers `NU4_hrowW`, `NU8_hrow`.)

### (b) space budget (layer b: `ModSr2LayNestedKindRamTuAsASMT4b`)
see that file's docstring.

### (c) SZ atoms (layer a here, `_nat` group)
| field | producer | lemma |
| `hRB hSB hIB` | `NU10_sums` from `SZ.tightB` + atom `hZa` + ties `FiIB/FeRB/FeSB pl.lab h.nT <= SZnU/SZnSE/SZnSL` | `_sums` |
| `hc1` | `lab.cR = 2^card * (numR / PV + 1) >= 1` (definition of `sr2lnktLab`) | `_hc1` |
| `hpj hoff` | `NU10_off`, ties `hoff0 hoffS hpj0 hpjS`, `XpV cJ 1 nT <= totJ` (`_psz`), `SZ.tight.totJ`, atom `hZa` | `_off` |
| `hnl` | `lab.nLab = if bb then nInd else 1` with `nInd = sr2lnktNI`, input tie `h.nI = sr2lnktNI Z t` (= `z.nI`, SZ9 `hnI`) | `_hnl` |
| `hnG : 1 <= pl.sig.nG` | `pl.sig.nG = sr2lnklG ent = L.nb > 0` (`Sr2LaySpecOK.nb_pos`, `sr2lnks_G`) | `_hnG` (generic in `1 <= sr2lnklG ent`), `_nG_inst` |
| `hxW hκW hlW h1W hBb` | `NU10_cols` from `Z.nTag t <= Zb`, `Z.nFam t <= Zb`, `1 <= Zb` | `_cols` |
| `hnI : 0 < pl.nI` | `pl.nI = h.nI`; input `0 < h.nI` | `_hnI` |
| `hnLab` | `nLab tau <= nI` (`if bb then nI else 1`, `1 <= nI`) | `_hnLab` |
| `htot htotR hS4000` | `NU10_itm` | `_itm` |
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 16000000

namespace APSPResearch.Modular.SharedRows

open Light

section A

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)
  {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
  (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
  (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
  (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
  (vofB rclB : ℕ → ℕ → ℕ → ℕ) (S0 : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv)


/-- `hxt` from `hxqT` (T5's field). -/
theorem sr2lnkrtTuAsASMT4_hxt
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0)
    (hxqT : ∀ q, (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q) < h.nT) :
    ∀ q < pl.nE, pl.lab.etup (pl.xq q) < h.nT := by
  intro q _; subst hpl; exact hxqT q

/-- `hER`: the sorted list is the definition `ER := NU4ER ..`. -/
theorem sr2lnkrtTuAsASMT4_hER
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0)
    (hERdef : ER = sr2lnkrtTuAsNU4ER (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP) π F nP xq z.nE) :
    pl.ER = sr2lnkrtTuAsNU4ER pl.lab pl.π pl.F pl.nP pl.xq pl.nE := by
  subst hpl; exact hERdef

/-- `hoff0 hoffS` from the prefix-sum definition of `off`. -/
theorem sr2lnkrtTuAsASMT4_hoff
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0)
    (hoffdef : ∀ τ, off τ = ∑ i ∈ Finset.range τ, (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).cR i) :
    off 0 = 0 ∧ ∀ τ < h.nT, off (τ + 1) = off τ + pl.lab.cR τ := by
  subst hpl
  refine ⟨by rw [hoffdef]; simp, fun τ _ => ?_⟩
  rw [hoffdef, hoffdef, Finset.sum_range_succ]; rfl

/-- `hc1`: every tuple has at least one row. -/
theorem sr2lnkrtTuAsASMT4_hc1
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0) :
    ∀ τ < h.nT, 1 ≤ pl.lab.cR τ := by
  intro τ _; subst hpl
  show 1 ≤ 2 ^ _ * (numR / Γ.PV t + 1)
  exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)

/-- `hnl`: the label count (`nLab = if bb then nInd else 1`, `nInd = sr2lnktNI`, tie `h.nI = sr2lnktNI`). -/
theorem sr2lnkrtTuAsASMT4_hnl
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0)
    (hnI : h.nI = sr2lnktNI Z t) :
    ∀ τ < h.nT, pl.lab.nLab τ = if pl.bb τ then pl.nI else 1 := by
  intro τ _; subst hpl
  show (if (sr2lnktTr Γ t fp (sr2lnktYOf Z t fp) inst π F τ).1 then (sr2lnktYOf Z t fp).nInd else 1) =
    if sr2lnkrtTuAsTQbb Z t fp inst π F τ then h.nI else 1
  rw [hnI]; rfl

/-- `hnG` from positivity of the group count. -/
theorem sr2lnkrtTuAsASMT4_hnG
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0)
    (hG : 1 ≤ sr2lnklG ent) : 1 ≤ pl.sig.nG := by
  subst hpl; exact hG

/-- `hnI`, `hnLab`, `hnCR`, `hnCJ`. -/
theorem sr2lnkrtTuAsASMT4_hnI
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0)
    (hI : 0 < h.nI) : 0 < pl.nI := by
  subst hpl; exact hI

theorem sr2lnkrtTuAsASMT4_hnLab
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0)
    (hI : 0 < h.nI) (hnI : h.nI = sr2lnktNI Z t) :
    ∀ τ < h.nT, pl.lab.nLab τ ≤ pl.nI := by
  intro τ hτ
  rw [sr2lnkrtTuAsASMT4_hnl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0 pl hpl hnI τ hτ]
  have : pl.nI = h.nI := by subst hpl; rfl
  split_ifs <;> omega

theorem sr2lnkrtTuAsASMT4_nC
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0)
    (hz : h.nT = z.nT) : h.nT ≤ pl.nCR ∧ h.nT ≤ pl.nCJ := by
  subst hpl; exact ⟨hz.le, hz.le⟩

/-- `1 ≤ FeRB lab nT` for `1 ≤ nT` and `cR >= 1` on the live range. -/
theorem sr2lnkrtTuAsASMT4_RBpos {numR numJ nPv : ℕ} {lab : Sr2ltmLab numR numJ nPv} {nT : ℕ} (hnT : 1 ≤ nT)
    (hc1 : ∀ τ < nT, 1 ≤ lab.cR τ) : 1 ≤ sr2lnkrtTuFeRB lab nT := by
  unfold sr2lnkrtTuFeRB
  have := Finset.single_le_sum (f := lab.cR) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (show 0 < nT by omega))
  exact (hc1 0 (by omega)).trans this

/-- **SZ atoms, nat group**: `hRB hSB hIB hpj hoff htot htotR hS4000` from the SZ9 bundle (`SZ`), the atoms `hZa hZ0`, and the ties. -/
theorem sr2lnkrtTuAsASMT4_sz {N : ℕ} {E Ee : ℚ} {C1 C3 C4 : ℝ}
    {nU nSE nSL numR' numJ' numI' nEd nEr nLv nCls nPos nGb nUb capA eRec : ℕ}
    {Zb space : ℕ} {cn : ℕ → ℕ} {nE nB nI nF numJ'' nPJ nPv' nTg : ℕ}
    (SZ : Sr2lnkrtTuSzTightAll N E Ee z C1 C3 C4 nU nSE nSL numR' numJ' numI' nEd nEr nLv nCls nPos nGb nUb capA eRec)
    (hZa : sr2lcPow C1 0 N E ≤ (Zb : ℝ)) (hZ0 : 8 * sr2lcPow C4 0 N E ≤ (Zb : ℝ))
    (hzdef : z = sr2lnkrtTuAsPSz pl.lab cn nE nB nI nF numJ'' nPJ nPv' nTg)
    (hz : h.nT = z.nT) (hnIz : h.nI ≤ z.nI) (hnT1 : 1 ≤ h.nT)
    (hU : sr2lnkrtTuFiIB pl.lab h.nT ≤ nU) (hE : sr2lnkrtTuFeRB pl.lab h.nT ≤ nSE) (hL : sr2lnkrtTuFeSB pl.lab h.nT ≤ nSL)
    (hc1 : ∀ τ < h.nT, 1 ≤ pl.lab.cR τ)
    (hoff0 : off 0 = 0) (hoffS : ∀ τ < h.nT, off (τ + 1) = off τ + pl.lab.cR τ)
    (hpjdef : ∀ τ, pj τ = ∑ i ∈ Finset.range τ, pl.lab.cJ i)
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0) :
    sr2lnkrtTuFeRB pl.lab h.nT ≤ Zb ∧ sr2lnkrtTuFeSB pl.lab h.nT ≤ Zb ∧ sr2lnkrtTuFiIB pl.lab h.nT ≤ Zb ∧
    (∀ τ ≤ h.nT, pj τ ≤ Zb) ∧ (∀ τ ≤ h.nT, off τ ≤ Zb) ∧
    sr2lnkrtTuFeRB pl.lab h.nT * pl.nI ≤ pl.itm.nV ∧ sr2lnkrtTuFeRB pl.lab h.nT * pl.nI ≤ pl.itm.nR ∧
    pl.itm.nV + pl.nI + sr2lnkrtTuFeRB pl.lab h.nT + h.nT + 1 ≤ space + 4000 * Zb := by
  have hnT : h.nT = pl.lab.nT := by rw [hz, hzdef]; rfl
  obtain ⟨hpsz1, hpsz2⟩ := sr2lnkrtTuAsNU10_psz pl.lab cn nE nB nI nF numJ'' nPJ nPv' nTg
  rw [← hzdef] at hpsz1 hpsz2
  rw [← hnT] at hpsz1 hpsz2
  obtain ⟨hI, hRB, hSB⟩ := sr2lnkrtTuAsNU10_sums SZ.tightB hZa hU hE hL
  have hRBw : sr2lnkrtTuFeRB pl.lab h.nT ≤ z.totW := hpsz1.le
  have hRB1 := sr2lnkrtTuAsASMT4_RBpos hnT1 hc1
  have hnIe : pl.nI = h.nI := by subst hpl; rfl
  have hV : pl.itm.nV = h.nI * z.totW := by subst hpl; rfl
  have hR : pl.itm.nR = h.nI * z.totW := by subst hpl; rfl
  obtain ⟨i1, i2⟩ := sr2lnkrtTuAsNU10_itm (space := space) (nU := nU) (nSE := nSE) (nSL := nSL) SZ.tight SZ.tightD hZa hZ0 hnIz hz hRB hRBw hRB1
  have htJ : sr2lnkrtTuXpV pl.lab.cJ (fun _ => 1) h.nT ≤ z.totJ := hpsz2.le
  have hTJ : z.totJ ≤ Zb := sr2lnkrtTuAsNU10_nat_le SZ.tight.totJ hZa
  have hoo := sr2lnkrtTuAsNU10_off (off := off) (pj := pj) hRB hoff0 hoffS (by rw [hpjdef]; simp)
    (fun τ _ => by rw [hpjdef, hpjdef, Finset.sum_range_succ]) htJ hTJ
  refine ⟨hRB, hSB, hI, hoo.2, hoo.1, ?_, ?_, ?_⟩
  · rw [hV, hnIe]; exact i1
  · rw [hR, hnIe]; exact i1
  · rw [hV, hnIe]; exact i2


/-- `hxW hκW hlW h1W hBb` (NU10 `_cols` at `pl`). -/
theorem sr2lnkrtTuAsASMT4_cols {Zb : ℕ} (hTag : Z.nTag t ≤ Zb) (hFam : Z.nFam t ≤ Zb) (h1 : 1 ≤ Zb)
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0) :
    (∀ τ, pl.xv τ ≤ Zb) ∧ (∀ τ, pl.κv τ ≤ Zb) ∧ (∀ τ, pl.lv τ ≤ Zb) ∧ (∀ τ, pl.k1 τ ≤ Zb) ∧
    (∀ τ, sr2lnkrtTuAsTMBbf pl τ ≤ Zb) := by
  subst hpl
  exact sr2lnkrtTuAsNU10_cols Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0 hTag hFam h1

/-- `hs`. -/
theorem sr2lnkrtTuAsASMT4_hs {Zb : ℕ}
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0)
    (hxqT : ∀ q, (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q) < h.nT)
    (hSB : sr2lnkrtTuFeSB pl.lab h.nT ≤ Zb) : ∀ c < pl.nE, sr2lnkrtTuEwS1 pl.lab (pl.xq c) ≤ Zb := by
  intro c _
  subst hpl
  exact (sr2lnkrtTuAsNU10_edge hxqT hSB).2 c

/-- `hbS`: `FeSB (etup) + cR * cJ = FeSB (etup + 1) <= FeSB nT <= Zb`. -/
theorem sr2lnkrtTuAsASMT4_hbS {Zb : ℕ} (hBd : pl.Bd = Zb)
    (hxt : ∀ q < pl.nE, pl.lab.etup (pl.xq q) < h.nT)
    (hSB : sr2lnkrtTuFeSB pl.lab h.nT ≤ Zb) :
    ∀ q < pl.nE, sr2lnkrtTuFeSB pl.lab (pl.lab.etup (pl.xq q)) +
      pl.lab.cR (pl.lab.etup (pl.xq q)) * pl.lab.cJ (pl.lab.etup (pl.xq q)) ≤ pl.Bd := by
  intro q hq
  rw [hBd]
  have h1 := hxt q hq
  have e : sr2lnkrtTuFeSB pl.lab (pl.lab.etup (pl.xq q) + 1) =
      sr2lnkrtTuFeSB pl.lab (pl.lab.etup (pl.xq q)) + pl.lab.cR (pl.lab.etup (pl.xq q)) * pl.lab.cJ (pl.lab.etup (pl.xq q)) := by
    unfold sr2lnkrtTuFeSB; rw [Finset.sum_range_succ]
  have hm : sr2lnkrtTuFeSB pl.lab (pl.lab.etup (pl.xq q) + 1) ≤ sr2lnkrtTuFeSB pl.lab h.nT :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h1)
  omega

/-- `hrow_hnP : nP <= Zb`: `nP <= nPv <= z.nInv = (numJ/nPJ+1) * nPv <= Zb` (`tight.nInv`). -/
theorem sr2lnkrtTuAsASMT4_hnP {N : ℕ} {E : ℚ} {C1 : ℝ} {Zb nPv' : ℕ}
    (T : Sr2lnkrtTuSzTight N E C1 z.totW z.totN z.totJ z.nI z.nW z.nInv z.nMK)
    (hZa : sr2lcPow C1 0 N E ≤ (Zb : ℝ)) (hnP : nP ≤ nPv') (hn : nPv' ≤ z.nInv)
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0) :
    pl.nP ≤ Zb := by
  have : pl.nP = nP := by subst hpl; rfl
  rw [this]
  exact hnP.trans (sr2lnkrtTuAsNU10_nPv T hZa hn)

/-- `pl.nCR`-type ties, `Bd`: `pl.Bd = cfg.Zb`. -/
theorem sr2lnkrtTuAsASMT4_Bd
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0) :
    pl.Bd = cfg.Zb + h.nT * (numR * numJ) := by subst hpl; rfl

end A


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
# ASM bucket T4, layer b: the space budget (`ModSr2LayNestedKindRamTuAsASMT4b`)

Prefix `sr2lnkrtTuAsASMT4`.  Fields of `Sr2lnkrtTuAsASMT3Rest` handled here (`lim = WP5bLim0 lim' (PB + D)`, `hlim : lim.space = PB + D`):
`hS hE hlow hZsp hEPB hDW hdW hJB hSG hHv hd C hsub`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 16000000

namespace APSPResearch.Modular.SharedRows

open Light

/-- The layout regions that the NU9 fields name end before `ChAE`. -/
theorem sr2lnkrtTuAsASMT4_lay_le (B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuLayDWE B0 z + z.nE * z.nW ≤ sr2lnkrtTuChAE B0 z ∧ sr2lnkrtTuLayJOF B0 z ≤ sr2lnkrtTuChAE B0 z ∧
    sr2lnkrtTuLayOW B0 ≤ sr2lnkrtTuChAE B0 z ∧ B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuChAE B0 z := by
  unfold sr2lnkrtTuChAE sr2lnkrtTuLayEnd sr2lnkrtTuLayJOF sr2lnkrtTuLayINV sr2lnkrtTuLayVOF sr2lnkrtTuLayRCL
    sr2lnkrtTuLayMKX sr2lnkrtTuLayMKT sr2lnkrtTuLayNB sr2lnkrtTuLayWB sr2lnkrtTuLayDWE sr2lnkrtTuLayCk1
    sr2lnkrtTuLayCd sr2lnkrtTuLayCl sr2lnkrtTuLayCb sr2lnkrtTuLayCk sr2lnkrtTuLayCx sr2lnkrtTuLayREP
    sr2lnkrtTuLayOJ sr2lnkrtTuLayON sr2lnkrtTuLayOW sr2lnkrtTuLayH
  generalize z.nE * z.nW = a
  generalize z.nW * z.totW = b
  generalize z.nW * z.totN = c
  generalize z.nI * z.totW = d
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega


section Addr

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)
  {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
  (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
  (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
  (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
  (vofB rclB : ℕ → ℕ → ℕ → ℕ) (S0 : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv)

/-- `hJB hSG hdW hDW` (the four address fields): all lie below `E <= PB`, `lim.space = PB + D`.
Inputs: the layout (`NU5_lay`, `hS hE`), `hqf : qf τ <= nE` (the REP table values are edge indices), `hhdef` for `h.DWE`. -/
theorem sr2lnkrtTuAsASMT4_addr {E space : ℕ}
    (hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB S0)
    (hlay : Sr2lnkrtTuTLLay h B0 E pl) (hEsp : E ≤ space)
    (hJOF : sr2lnkrtTuLayJOF B0 z ≤ E) (hDWE : sr2lnkrtTuLayDWE B0 z + z.nE * z.nW ≤ E)
    (hqf : ∀ τ, qf τ ≤ z.nE) (hDWh : h.DWE = sr2lnkrtTuLayDWE B0 z) (hWh : h.nW = z.nW) :
    pl.tt.JB ≤ space ∧ pl.tt.SG ≤ space ∧ (∀ τ, pl.dw τ ≤ space) ∧ h.DWE + pl.nE * h.nW ≤ space := by
  have hJB : pl.tt.JB = sr2lnkrtTuLayJOF B0 z := by subst hpl; rfl
  have hSG : pl.tt.SG = pl.sig.A := by subst hpl; rfl
  have hdw : ∀ τ, pl.dw τ = sr2lnkrtTuLayDWE B0 z + qf τ * z.nW := by intro τ; subst hpl; rfl
  have hnE : pl.nE = z.nE := by subst hpl; rfl
  refine ⟨by omega, ?_, fun τ => ?_, by rw [hDWh, hWh, hnE]; omega⟩
  · have hm : (pl.sig.A, pl.sig.nG * h.nT) ∈ sr2lnkrtTuTLSlots h pl := by simp [sr2lnkrtTuTLSlots]
    have := (hlay.2 _ hm).2
    simp only at this
    rw [hSG]; omega
  · rw [hdw]
    have := Nat.mul_le_mul_right z.nW (hqf τ)
    omega

end Addr

section Tot

variable {numR numJ nPv : ℕ}

/-- **`Tot <= 82 Zb`** (`hTot` of `_budget`) from the SZ9 bundle and the field ties of the placement. -/
theorem sr2lnkrtTuAsASMT4_hTot {N : ℕ} {E Ee : ℚ} {C1 C3 C4 : ℝ}
    {nU nSE nSL numR' numJ' numI' nEd nEr nLv nCls nPos nGb nUb capA eRec Zb : ℕ}
    (h : Sr2lnkrtTuHv) (pl0 : Sr2lnkrtTuTLPl numR numJ nPv) (z : Sr2lnkrtTuSz)
    (SZ : Sr2lnkrtTuSzTightAll N E Ee z C1 C3 C4 nU nSE nSL numR' numJ' numI' nEd nEr nLv nCls nPos nGb nUb capA eRec)
    (hZ0 : 16 * sr2lcPow C4 0 N E ≤ (Zb : ℝ)) (hZ1 : sr2lcPow C4 1 N E ≤ (Zb : ℝ)) (hZ0c : sr2lcPow C3 0 N E ≤ (Zb : ℝ))
    (hz : h.nT = z.nT) (hnE : pl0.nE ≤ nEd) (hnG : pl0.sig.nG ≤ nGb) (hnLm : pl0.nLm ≤ z.nI)
    (hcEI : pl0.psEI.c ≤ nEr) (hcLV : pl0.psLV.c ≤ nLv) (hcPH : pl0.psPH.c = nCls + 1)
    (hcLO : pl0.psLO.c = numR' * numJ' + 3) (hox : pl0.ox.nJ + 1 = numR' + 2)
    (hst : (pl0.st.nJ + 1) * pl0.psST.c = (numJ' + 1) * numI')
    (hhd : pl0.hdSrL.length ≤ 16)
    (hitm : sr2lnkrtTuFiIB pl0.lab h.nT ≤ Zb) :
    sr2lnkrtTuAsTP2Total h pl0 ≤ 82 * Zb := by
  have D := SZ.tightD
  have h0 : 0 ≤ sr2lcPow C4 0 N E := by have := D.one; linarith
  have hD : sr2lcPow C4 0 N E ≤ (Zb : ℝ) := by linarith
  have h16 : 16 ≤ Zb := by
    have : (16 : ℝ) ≤ Zb := by have := D.one; linarith
    exact_mod_cast this
  have hnat : ∀ {x : ℕ}, (x : ℝ) ≤ sr2lcPow C4 0 N E → x ≤ Zb := fun hx => sr2lnkrtTuAsNU10_nat_le hx hD
  refine sr2lnkrtTuAsTP2_total_le h pl0 (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hitm (by omega) ?_
  · exact (sr2lnkrtTuAsNU10_nat_le (D.nE _ hnE) hD)
  · rw [hz]; exact hnat D.nT
  · exact hnat (D.nEr _ hcEI)
  · have := D.nCls; have h' : ((pl0.psPH.c : ℕ) : ℝ) ≤ sr2lcPow C4 0 N E := by rw [hcPH]; exact_mod_cast this
    exact hnat h'
  · have := D.numRJ; have h' : ((pl0.psLO.c : ℕ) : ℝ) ≤ sr2lcPow C4 0 N E := by rw [hcLO]; exact_mod_cast this
    exact hnat h'
  · exact hnat (D.nLv _ hcLV)
  · have := D.numR2
    have h' : ((pl0.ox.nJ : ℕ) : ℝ) ≤ sr2lcPow C4 0 N E := by
      have e : (pl0.ox.nJ : ℝ) ≤ ((numR' + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : pl0.ox.nJ ≤ numR' + 2)
      linarith
    exact hnat h'
  · have := D.stIJ
    have h' : (((pl0.st.nJ + 1) * pl0.psST.c : ℕ) : ℝ) ≤ sr2lcPow C4 0 N E := by rw [hst]; exact this
    exact hnat h'
  · have := D.sigCnt pl0.sig.nG 0 hnG (Nat.zero_le _)
    have h' : ((pl0.sig.nG * h.nT : ℕ) : ℝ) ≤ (Zb : ℝ) := by
      rw [hz]; simpa using this.trans hZ1
    exact_mod_cast h'
  · have := SZ.tightC.nE_nLm pl0.nE pl0.nLm hnE hnLm
    have h' : ((pl0.nLm * pl0.nE : ℕ) : ℝ) ≤ (Zb : ℝ) := by rw [Nat.mul_comm]; exact this.trans hZ0c
    exact_mod_cast h'

end Tot

section Hv

/-- **`hHv`**: every header value `Hvf h 0 0 0 s` (`3 <= s < LayK`) is `<= S`, from the 32 named fields and the 64 `ex` slots. -/
theorem sr2lnkrtTuAsASMT4_hHv {S : ℕ} (h : Sr2lnkrtTuHv)
    (hP : h.P ≤ S) (ht : h.t ≤ S) (hKc : h.Kc ≤ S) (hFR : h.FR ≤ S) (hnTg : h.nTg ≤ S) (hnF : h.nF ≤ S)
    (hnB : h.nB ≤ S) (hWB : h.WB ≤ S) (hO : h.O ≤ S) (hnW : h.nW ≤ S) (hPV : h.PV ≤ S) (hNB : h.NB ≤ S)
    (hNO : h.NO ≤ S) (hPA : h.PA ≤ S) (hSL : h.SL ≤ S) (hAO : h.AO ≤ S) (hINV : h.INV ≤ S) (hnPv : h.nPv ≤ S)
    (hREP : h.REP ≤ S) (hEDGE : h.EDGE ≤ S) (hPOOL : h.POOL ≤ S) (hDWE : h.DWE ≤ S) (hCx : h.Cx ≤ S)
    (hCk : h.Ck ≤ S) (hCb : h.Cb ≤ S) (hCl : h.Cl ≤ S) (hCd : h.Cd ≤ S) (hCk1 : h.Ck1 ≤ S)
    (hMKT : h.MKT ≤ S) (hMKX : h.MKX ≤ S) (hnI : h.nI ≤ S) (hnR : h.nR ≤ S) (hex : ∀ i, h.ex i ≤ S) :
    ∀ s, 3 ≤ s → s < sr2lnkrtTuLayK → sr2lnkrtTuHvf h 0 0 0 s ≤ S := by
  intro s h3 hs
  by_cases h35 : s < 35
  · interval_cases s <;> simp only [sr2lnkrtTuHvf] <;> assumption
  · obtain ⟨k, rfl⟩ : ∃ k, s = k + 35 := ⟨s - 35, by omega⟩
    simp only [sr2lnkrtTuHvf]
    split_ifs
    · exact hex k
    · exact Nat.zero_le _

end Hv

section Low

/-- **`hlow`** for `done0 = Lc.map ChACTab` (`Lc = TLFL ..`, the 19 front stages): every table starts at `>= B0 + LayK`
(the three `h`-addresses `WB NB` are layout addresses). -/
theorem sr2lnkrtTuAsASMT4_hlow (B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (hb : ℕ) (Q : Sr2lnkrtTuAsTLFDat) (qf : ℕ → ℕ)
    (hWB : B0 + sr2lnkrtTuLayK ≤ h.WB) (hNB : B0 + sr2lnkrtTuLayK ≤ h.NB) :
    ∀ t ∈ (sr2lnkrtTuAsTLFL B0 z h hb Q qf).map sr2lnkrtTuChACTab, B0 + sr2lnkrtTuLayK ≤ t.1 := by
  intro t ht
  simp only [sr2lnkrtTuAsTLFL, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    sr2lnkrtTuChACTab, sr2lnkrtTuAsTLFsId, sr2lnkrtTuAsTLFsOnes, sr2lnkrtTuAsTLFsCol, sr2lnkrtTuAsTLFsCd,
    sr2lnkrtTuAsTLFsSix, sr2lnkrtTuAsTLFsPk, sr2lnkrtTuAsTLFsDwe, sr2lnkrtTuAsTLFsWb, sr2lnkrtTuAsTLFsNb,
    sr2lnkrtTuAsTLFsMkx, sr2lnkrtTuAsTLFsMkt] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only <;>
    (try simp only [sr2lnkrtTuChAID, sr2lnkrtTuChACR, sr2lnkrtTuChACN, sr2lnkrtTuChACJ, sr2lnkrtTuChAONES, sr2lnkrtTuLayDWE,
      sr2lnkrtTuLayCk1, sr2lnkrtTuLayCd, sr2lnkrtTuLayCl, sr2lnkrtTuLayCb, sr2lnkrtTuLayCk, sr2lnkrtTuLayCx, sr2lnkrtTuLayREP,
      sr2lnkrtTuLayOJ, sr2lnkrtTuLayON, sr2lnkrtTuLayOW, sr2lnkrtTuLayH, sr2lnkrtTuLayMKX, sr2lnkrtTuLayMKT, sr2lnkrtTuLayNB,
      sr2lnkrtTuLayWB]) <;> omega

end Low

section Ctx


end Ctx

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
# ASM bucket T4, layer c: `Sr2lnkrtTuAsASMT4Out`, the residual `Sr2lnkrtTuAsASMT4Res` and `sr2lnkrtTuAsASMT4_out` (`ModSr2LayNestedKindRamTuAsASMT4c`)

Prefix `sr2lnkrtTuAsASMT4`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 16000000

namespace APSPResearch.Modular.SharedRows

open Light

section C

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)
  {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
  (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
  (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
  (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
  (vofB rclB : ℕ → ℕ → ℕ → ℕ)
  (lim : Limits) (d PB D E Zb : ℕ) (done0 : List Sr2lnkrtTuChATab)
  (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ)
  (pl : Sr2lnkrtTuTLPl numR numJ nPv)

/-- The base placement `pl0` of the tail (as in `Rest.hE`). -/
abbrev sr2lnkrtTuAsASMT4Pl0 : Sr2lnkrtTuTLPl numR numJ nPv :=
  sr2lnkrtTuAsPL1Pl0 Z t fp inst π F h z B0 pIn pOut nP lst qf off pj ER xq a1q PHa
    (sr2lnkrtTuAsNU1Pl00 Z t fp inst π F cfg h z csr ξ pIn pOut nP ER xq a1q vofB rclB)

structure Sr2lnkrtTuAsASMT4Res : Type where
  hsub : ∀ t' ∈ sr2lnkrtTuAsNU1Tabs h pl, t' ∈ done0
  /-- all tables of `done0` start at `>= B0 + LayK`: `sr2lnkrtTuAsASMT4_hlow` for `done0 = Lc.map ChACTab`. -/
  hlow : ∀ t' ∈ done0, B0 + sr2lnkrtTuLayK ≤ t'.1
  /-- the REP table values are edge indices -/
  hqf : ∀ τ, qf τ ≤ z.nE
  /-- the 32 header fields and the 64 `ex` slots are `<= lim.space + 4000 * Zb`: `sr2lnkrtTuAsASMT4_hHv` (hypotheses), `sr2lnkrtTuAsTDQEx_le` -/
  hHv : ∀ s, 3 ≤ s → s < sr2lnkrtTuLayK → sr2lnkrtTuHvf h 0 0 0 s ≤ lim.space + 4000 * Zb
  /-- context memory facts and `Λ` ties (`Sr2lnkrtTuCtx` without `BE EPB extR`) -/
  ctxR : Sr2lnkrtTuFmR Λ lim.word lim.space PB D μ0 h.P h.Kc ks
  ctxF : Sr2lnkrtTuNxFr lim.space PB D μ0 h.FR h.nTg h.nF h.nB dg Dm
  ctxnB : h.nB = h.t * Λ.G * h.Kc
  ctxextF : E ≤ h.FR ∨ h.FR + h.nB * (h.nTg + h.nF) ≤ B0
  ctxlP : Λ.lP = 3 + sr2lnkrtTuSlP
  ctxlt : Λ.lt = 3 + sr2lnkrtTuSlt
  ctxlK : Λ.lK = 3 + sr2lnkrtTuSlK
  /-- `Z.nTag t <= Zb`, `Z.nFam t <= Zb` (NU10 `_cols`) -/
  hTag : Z.nTag t ≤ Zb
  hFam : Z.nFam t ≤ Zb
  /-- `0 < h.nI`, `h.nI = sr2lnktNI Z t` (= `z.nI`, SZ9 `hnI`) -/
  hnI0 : 0 < h.nI
  hnIdef : h.nI = sr2lnktNI Z t
  /-- `1 <= numJ` (the second conjunct of `hbK`); the first conjunct is `sr2lnkrtTuAsASMT4_hbK` under the decoupled `Bd`. -/
  h1J : 1 ≤ numJ
  /-- the DECOUPLED `Bd` (see `sr2lnkrtTuAsASMT4_hbK`): `pl.Bd = cfg.Zb + h.nT * (numR * numJ)` and `Zb = cfg.Zb` -/
  hBd : pl.Bd = cfg.Zb + h.nT * (numR * numJ)
  hbv : ∀ q < pl.nE, pl.lab.eg (pl.xq q) ≤ pl.Bd ∧ (pl.F.cls ((pl.xq q).1, pl.π (pl.xq q).2.1)).val ≤ pl.Bd ∧ pl.lab.erow (pl.xq q) ≤ pl.Bd ∧ pl.lab.ename (pl.xq q) ≤ pl.Bd ∧ pl.a1q q ≤ pl.Bd ∧ h.DWE + q * h.nW ≤ lim.space ∧ pl.lab.cR (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ pl.lab.cJ (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ numR ≤ pl.Bd ∧ pl.nP ≤ pl.Bd ∧ numJ ≤ pl.Bd ∧ nPv ≤ pl.Bd ∧ h.nW ≤ pl.Bd
  hnB : 16 * (8 * pl.nE + 10) ≤ pl.Bd
  /-- `pIn pOut` are POPULATION COUNTS (`sr2lnkiLab .. 0 (L.np - 1) nP`), not cell addresses: `hpIO` below. -/
  hpInZ : pIn ≤ Zb
  hpOutZ : pOut ≤ Zb

/-- **Output of T4**: the fields of `Sr2lnkrtTuAsASMT3Rest` of my half, same names and types. -/
structure Sr2lnkrtTuAsASMT4Out : Type where
  hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0)
  hz : h.nT = z.nT
  hnIz : h.nI ≤ z.nI
  hER : pl.ER = sr2lnkrtTuAsNU4ER pl.lab pl.π pl.F pl.nP pl.xq pl.nE
  hxt : ∀ q < pl.nE, pl.lab.etup (pl.xq q) < h.nT
  hoff0 : off 0 = 0
  hoffS : ∀ τ < h.nT, off (τ + 1) = off τ + pl.lab.cR τ
  hsub : ∀ t' ∈ sr2lnkrtTuAsNU1Tabs h pl, t' ∈ done0
  hS : B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuAsPL1S0 B0 z done0
  hE : sr2lnkrtTuAsPL1S0 B0 z done0 + sr2lnkrtTuAsTP2Total h (sr2lnkrtTuAsASMT4Pl0 Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB) + 1 ≤ E
  hlow : ∀ t' ∈ done0, B0 + sr2lnkrtTuLayK ≤ t'.1
  hZsp : 2 * Zb ≤ lim.space
  C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm
  hEPB : E ≤ PB
  hHv : ∀ s, 3 ≤ s → s < sr2lnkrtTuLayK → sr2lnkrtTuHvf h 0 0 0 s ≤ lim.space + 4000 * Zb
  hd : d + 3 < lim.depth
  hDW : h.DWE + pl.nE * h.nW ≤ lim.space
  hdW : ∀ τ, pl.dw τ ≤ lim.space
  hJB : pl.tt.JB ≤ lim.space
  hSG : pl.tt.SG ≤ lim.space
  hS4000 : pl.itm.nV + pl.nI + sr2lnkrtTuFeRB pl.lab h.nT + h.nT + 1 ≤ lim.space + 4000 * Zb
  hRB : sr2lnkrtTuFeRB pl.lab h.nT ≤ Zb
  hSB : sr2lnkrtTuFeSB pl.lab h.nT ≤ Zb
  hIB : sr2lnkrtTuFiIB pl.lab h.nT ≤ Zb
  hc1 : ∀ τ < h.nT, 1 ≤ pl.lab.cR τ
  hpj : ∀ τ ≤ h.nT, pj τ ≤ Zb
  hoff : ∀ τ ≤ h.nT, off τ ≤ Zb
  hpIn : pl.tt.pIn ≤ Zb
  hpOut : pl.tt.pOut ≤ Zb
  hnl : ∀ τ < h.nT, pl.lab.nLab τ = if pl.bb τ then pl.nI else 1
  hnG : 1 ≤ pl.sig.nG
  hxW : ∀ τ, pl.xv τ ≤ Zb
  hκW : ∀ τ, pl.κv τ ≤ Zb
  hlW : ∀ τ, pl.lv τ ≤ Zb
  h1W : ∀ τ, pl.k1 τ ≤ Zb
  hnI : 0 < pl.nI
  hnLab : ∀ τ < h.nT, pl.lab.nLab τ ≤ pl.nI
  htot : sr2lnkrtTuFeRB pl.lab h.nT * pl.nI ≤ pl.itm.nV
  htotR : sr2lnkrtTuFeRB pl.lab h.nT * pl.nI ≤ pl.itm.nR
  hBb : ∀ τ < h.nT, sr2lnkrtTuAsTMBbf pl τ ≤ Zb
  /-- `1 <= numJ` (the second conjunct of `hbK`); the first conjunct is `sr2lnkrtTuAsASMT4_hbK` under the decoupled `Bd`. -/
  h1J : 1 ≤ numJ
  /-- the DECOUPLED `Bd` (see `sr2lnkrtTuAsASMT4_hbK`): `pl.Bd = cfg.Zb + h.nT * (numR * numJ)` and `Zb = cfg.Zb` -/
  hBd : pl.Bd = cfg.Zb + h.nT * (numR * numJ)
  hbv : ∀ q < pl.nE, pl.lab.eg (pl.xq q) ≤ pl.Bd ∧ (pl.F.cls ((pl.xq q).1, pl.π (pl.xq q).2.1)).val ≤ pl.Bd ∧ pl.lab.erow (pl.xq q) ≤ pl.Bd ∧ pl.lab.ename (pl.xq q) ≤ pl.Bd ∧ pl.a1q q ≤ pl.Bd ∧ h.DWE + q * h.nW ≤ lim.space ∧ pl.lab.cR (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ pl.lab.cJ (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ numR ≤ pl.Bd ∧ pl.nP ≤ pl.Bd ∧ numJ ≤ pl.Bd ∧ nPv ≤ pl.Bd ∧ h.nW ≤ pl.Bd
  hbS : ∀ q < pl.nE, sr2lnkrtTuFeSB pl.lab (pl.lab.etup (pl.xq q)) + pl.lab.cR (pl.lab.etup (pl.xq q)) * pl.lab.cJ (pl.lab.etup (pl.xq q)) ≤ pl.Bd
  hnB : 16 * (8 * pl.nE + 10) ≤ pl.Bd
  hrow_hnP : pl.nP ≤ Zb
  hs : ∀ c < pl.nE, sr2lnkrtTuEwS1 pl.lab (pl.xq c) ≤ Zb
  hnCR : h.nT ≤ pl.nCR
  hnCJ : h.nT ≤ pl.nCJ

/-- **`hbK` under the decoupled `Bd`** (`Bd := Zb + nT * (numR * numJ)`): `FeK < nT * numR * numJ <= Bd`. -/
theorem sr2lnkrtTuAsASMT4_hbK {numR numJ nPv : ℕ} (lab : Sr2ltmLab numR numJ nPv) (nT Zb n : ℕ)
    (xq : ℕ → Sr2lcEdge numR numJ nPv) (hxt : ∀ q < n, lab.etup (xq q) < nT) (h1J : 1 ≤ numJ) :
    ∀ q < n, sr2lnkrtTuFeK lab (xq q) ≤ Zb + nT * (numR * numJ) ∧ 1 ≤ numJ := by
  intro q hq
  refine ⟨?_, h1J⟩
  have ht := hxt q hq
  have h1 := (xq q).1.isLt
  have h2 := (xq q).2.1.isLt
  unfold sr2lnkrtTuFeK
  have : ((lab.etup (xq q)) * numR + (xq q).1.val) * numJ + (xq q).2.1.val < nT * (numR * numJ) := by
    have a : (lab.etup (xq q) * numR + (xq q).1.val) + 1 ≤ (lab.etup (xq q) + 1) * numR := by
      rw [Nat.add_mul]; omega
    have b : ((lab.etup (xq q) * numR + (xq q).1.val) + 1) * numJ ≤ (lab.etup (xq q) + 1) * numR * numJ :=
      Nat.mul_le_mul_right _ a
    have c : (lab.etup (xq q) + 1) * numR * numJ ≤ nT * numR * numJ :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)
    have e1 : ((lab.etup (xq q) * numR + (xq q).1.val) + 1) * numJ = (lab.etup (xq q) * numR + (xq q).1.val) * numJ + numJ := by ring
    have e2 : (lab.etup (xq q) + 1) * numR * numJ = nT * numR * numJ → False ∨ True := fun _ => Or.inr trivial
    have e3 : nT * numR * numJ = nT * (numR * numJ) := Nat.mul_assoc _ _ _
    have e4 : (lab.etup (xq q) * numR + (xq q).1.val) * numJ + numJ ≤ nT * (numR * numJ) := by
      rw [← e3, ← e1]; exact le_trans b c
    omega
  omega

end C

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
# ASM bucket T5, layer b: loader-memory and edge-word lemmas (`ModSr2LayNestedKindRamTuAsASMT5b`)

Prefix `sr2lnkrtTuAsASMT5`. Generic (pl-free) lemmas; the aggregator `sr2lnkrtTuAsASMT5_out` is in `ASMT5c`; the table is in `ASMT5a`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 16000000

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

section Ld

variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0) {lim : Limits}

theorem sr2lnkrtTuAsASMT5_rng {S n TUP : ℕ} (h : ∀ a, S ≤ a → a < S + n → a < TUP) (hn : 0 < n) : S + n ≤ TUP := by
  have := h (S + n - 1) (by omega) (by omega); omega

/-- The six `csr`-array address bounds `<= B0` (from `Sr2Room.below`, `TUP <= B0`); for the possibly EMPTY arrays
`E_I/E_D` (`eOff numR = 0`), `L_VAL` (`lOff = 0`), `T_TAB` (`numI * numJ = 0`) the room hypothesis says nothing, so the guards are residual. -/
theorem sr2lnkrtTuAsASMT5_hloc {TUP B0 : ℕ} (Room : Sr2Room csr lim TUP) (hB : TUP ≤ B0)
    (hEI0 : csr.eOff numR = 0 → csr.E_I ≤ B0 ∧ csr.E_D ≤ B0)
    (hLV0 : csr.lOff (numR * numJ) = 0 → csr.L_VAL ≤ B0)
    (hST0 : numI * numJ = 0 → csr.T_TAB ≤ B0) :
    csr.E_I + csr.eOff numR ≤ B0 ∧ csr.E_D + csr.eOff numR ≤ B0 ∧ csr.L_OFF + (numR * numJ + 1) ≤ B0 ∧
    csr.L_VAL + csr.lOff (numR * numJ) ≤ B0 ∧ csr.E_OFF + (numR + 1) ≤ B0 ∧ csr.T_TAB + numI * numJ ≤ B0 := by
  have hb := Room.below
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h0 : csr.eOff numR = 0
    · have := (hEI0 h0).1; omega
    · have := sr2lnkrtTuAsASMT5_rng (S := csr.E_I) (n := csr.eOff numR) (TUP := TUP)
        (fun a h1 h2 => hb a (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))) (by omega); omega
  · by_cases h0 : csr.eOff numR = 0
    · have := (hEI0 h0).2; omega
    · have := sr2lnkrtTuAsASMT5_rng (S := csr.E_D) (n := csr.eOff numR) (TUP := TUP)
        (fun a h1 h2 => hb a (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))) (by omega); omega
  · have := sr2lnkrtTuAsASMT5_rng (S := csr.L_OFF) (n := numR * numJ + 1) (TUP := TUP)
        (fun a h1 h2 => hb a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩)))))) (by omega); omega
  · by_cases h0 : csr.lOff (numR * numJ) = 0
    · have := hLV0 h0; omega
    · have := sr2lnkrtTuAsASMT5_rng (S := csr.L_VAL) (n := csr.lOff (numR * numJ)) (TUP := TUP)
        (fun a h1 h2 => hb a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))))) (by omega); omega
  · have := sr2lnkrtTuAsASMT5_rng (S := csr.E_OFF) (n := numR + 1) (TUP := TUP)
        (fun a h1 h2 => hb a (Or.inr (Or.inl ⟨h1, h2⟩))) (by omega); omega
  · by_cases h0 : numI * numJ = 0
    · have := hST0 h0; omega
    · have := sr2lnkrtTuAsASMT5_rng (S := csr.T_TAB) (n := numI * numJ) (TUP := TUP)
        (fun a h1 h2 => hb a (Or.inl ⟨h1, h2⟩)) (by omega); omega

/-- `hLnn`, `hLw` from `Sr2Room.lrange` and `2^w <= Zb`. -/
theorem sr2lnkrtTuAsASMT5_hL {TUP Zb : ℕ} (Room : Sr2Room csr lim TUP) (hw : 2 ^ w ≤ Zb) :
    (∀ q < csr.lOff (numR * numJ), 0 ≤ μ0 (csr.L_VAL + q)) ∧
    (∀ p < csr.lOff (numR * numJ), (μ0 (csr.L_VAL + p)).toNat ≤ Zb) := by
  refine ⟨fun q hq => (Room.lrange q hq).1, fun p hp => ?_⟩
  obtain ⟨a, b⟩ := Room.lrange p hp
  refine Int.toNat_le.mpr ?_
  have : ((2 ^ w : ℕ) : ℤ) ≤ (Zb : ℤ) := by exact_mod_cast hw
  push_cast at this
  linarith

end Ld

section Pool

variable {numJ nPv : ℕ} {μ0 : ℕ → ℤ} (π : Fin numJ → Fin nPv)

theorem sr2lnkrtTuAsASMT5_JiPv (j : Fin numJ) : sr2lnkrtTuJiPv π j.val = (π j).val := by
  simp [sr2lnkrtTuJiPv, j.isLt]

/-- `hpool0`. -/
theorem sr2lnkrtTuAsASMT5_pool0 {POOL hPOOL TUP B0 PB E : ℕ}
    (hP : ∀ j : Fin numJ, μ0 (POOL + j.val) = ((π j).val : ℤ)) (hPT : POOL + numJ ≤ TUP) (hTB : TUP ≤ B0)
    (hBP : B0 ≤ PB) (hPh : hPOOL = POOL) :
    ∀ j < numJ, μ0 (hPOOL + j) = (sr2lnkrtTuJiPv π j : ℤ) ∧ hPOOL + j < PB ∧ (hPOOL + j < B0 ∨ E ≤ hPOOL + j) := by
  intro j hj
  subst hPh
  refine ⟨?_, by omega, Or.inl (by omega)⟩
  have := hP ⟨j, hj⟩
  simpa [sr2lnkrtTuJiPv, hj] using this

end Pool

section Edges

variable {numR numI numJ w nPv : ℕ}

/-- The edge word `k` (`1..5` = `v', j, v, a, τ`) of edge `q`. -/
def sr2lnkrtTuAsASMT5w (etup : Sr2lcEdge numR numJ nPv → ℕ) (xq : ℕ → Sr2lcEdge numR numJ nPv) (q k : ℕ) : ℕ :=
  if k = 1 then (xq q).1.val else if k = 2 then (xq q).2.1.val else if k = 3 then (xq q).2.2.1.val
  else if k = 4 then (xq q).2.2.2.val else if k = 5 then etup (xq q) else 0

/-- The body of `Sr2lcEdgesAt` for a given listing `lst`. -/
def Sr2lnkrtTuAsASMT5Lst (μ : ℕ → ℤ) (EDG : ℕ) (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (etup : Sr2lcEdge numR numJ nPv → ℕ) (lst : List (Sr2lcEdge numR numJ nPv)) : Prop :=
  lst.Nodup ∧ lst.toFinset = sr2lcEdges inst π F ∧ μ EDG = (lst.length : ℤ) ∧
    ∀ q (hq : q < lst.length),
      μ (EDG + 1 + 5 * q) = ((lst[q]).1.val : ℤ) ∧
      μ (EDG + 1 + 5 * q + 1) = ((lst[q]).2.1.val : ℤ) ∧
      μ (EDG + 1 + 5 * q + 2) = ((lst[q]).2.2.1.val : ℤ) ∧
      μ (EDG + 1 + 5 * q + 3) = ((lst[q]).2.2.2.val : ℤ) ∧
      μ (EDG + 1 + 5 * q + 4) = (etup lst[q] : ℤ)

theorem sr2lnkrtTuAsASMT5_lst_of_at {μ : ℕ → ℤ} {EDG CLS nb : ℕ} {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nPv}
    {F : Sr2lcFrame numR numJ nPv} {etup : Sr2lcEdge numR numJ nPv → ℕ} {cls : List (ℕ × List ℕ)}
    (H : Sr2lcEdgesAt μ EDG CLS nb inst π F etup cls) : ∃ lst, Sr2lnkrtTuAsASMT5Lst μ EDG inst π F etup lst := by
  obtain ⟨lst, a, b, c, d, -⟩ := H
  exact ⟨lst, a, b, c, d⟩

/-- All edge cells lie below `END` (from the `Loc` post: a cell outside `[EDG, END)` could be set to `-1`). -/
theorem sr2lnkrtTuAsASMT5_cell_lt {μ : ℕ → ℤ} {EDG CLS nb END : ℕ} {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nPv}
    {F : Sr2lcFrame numR numJ nPv} {etup : Sr2lcEdge numR numJ nPv → ℕ} {cls : List (ℕ × List ℕ)}
    {lst : List (Sr2lcEdge numR numJ nPv)}
    (Loc : Sr2lcEdgesLoc μ EDG CLS nb END inst π F etup cls) (L : Sr2lnkrtTuAsASMT5Lst μ EDG inst π F etup lst) :
    ∀ q < lst.length, EDG + 1 + 5 * q + 4 < END := by
  intro q hq
  by_contra hc
  rw [not_lt] at hc
  obtain ⟨-, -, hlen, -⟩ := L
  obtain ⟨lst2, -, -, h3, h4, -⟩ := Loc (fun a => if a = EDG + 1 + 5 * q + 4 then -1 else μ a) (by
    intro a h1 h2
    rw [if_neg (by omega)])
  simp only [] at h3 h4
  rw [if_neg (by omega)] at h3
  have hl : lst2.length = lst.length := by rw [hlen] at h3; exact_mod_cast h3.symm
  have := (h4 q (by omega)).2.2.2.2
  rw [if_pos rfl] at this
  omega

end Edges

section Src

variable {numR numI numJ w nPv : ℕ}

/-- `S` / `sr_S`: the edge cells of the loaded table, `NU3Src` with the words `T5w` (`xq q = lst[q]`). -/
theorem sr2lnkrtTuAsASMT5_src {μ : ℕ → ℤ} {EDG CLS nb END PB B0 E n : ℕ} {h : Sr2lnkrtTuHv}
    {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nPv}
    {F : Sr2lcFrame numR numJ nPv} {etup : Sr2lcEdge numR numJ nPv → ℕ} {cls : List (ℕ × List ℕ)}
    {lst : List (Sr2lcEdge numR numJ nPv)} {xq : ℕ → Sr2lcEdge numR numJ nPv}
    (Loc : Sr2lcEdgesLoc μ EDG CLS nb END inst π F etup cls) (L : Sr2lnkrtTuAsASMT5Lst μ EDG inst π F etup lst)
    (hn : n = lst.length) (hxq : ∀ q < lst.length, lst[q]? = some (xq q))
    (hEDGE : h.EDGE = EDG) (hEE : E ≤ EDG) (hEND : END ≤ PB) :
    Sr2lnkrtTuAsNU3Src PB B0 E μ h n (sr2lnkrtTuAsASMT5w etup xq) := by
  subst hn
  have hcl := sr2lnkrtTuAsASMT5_cell_lt Loc L
  refine ⟨fun q hq k h1 h5 => ?_, fun q hq k h1 h5 => ?_⟩
  · have := hcl q hq
    rw [hEDGE]
    exact ⟨Or.inr (by omega), by omega⟩
  · have hx : lst[q] = xq q := by
      have := hxq q hq
      rw [List.getElem?_eq_getElem hq] at this
      exact Option.some.inj this
    have hc := L.2.2.2 q hq
    rw [hEDGE]
    rw [hx] at hc
    obtain ⟨c1, c2, c3, c4, c5⟩ := hc
    obtain rfl | rfl | rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    · rw [show EDG + (q * 5 + 1) = EDG + 1 + 5 * q by omega, c1]; simp [sr2lnkrtTuAsASMT5w]
    · rw [show EDG + (q * 5 + 2) = EDG + 1 + 5 * q + 1 by omega, c2]; simp [sr2lnkrtTuAsASMT5w]
    · rw [show EDG + (q * 5 + 3) = EDG + 1 + 5 * q + 2 by omega, c3]; simp [sr2lnkrtTuAsASMT5w]
    · rw [show EDG + (q * 5 + 4) = EDG + 1 + 5 * q + 3 by omega, c4]; simp [sr2lnkrtTuAsASMT5w]
    · rw [show EDG + (q * 5 + 5) = EDG + 1 + 5 * q + 4 by omega, c5]; simp [sr2lnkrtTuAsASMT5w]

/-- `sr_hw`: the 5-word list of the `Sr` row. -/
theorem sr2lnkrtTuAsASMT5_hw (etup : Sr2lcEdge numR numJ nPv → ℕ) (xq : ℕ → Sr2lcEdge numR numJ nPv) (q : ℕ) :
    ∀ f < 5, sr2lnkrtTuAsASMT5w etup xq q (f + 1) =
      ([(xq q).1.val, (xq q).2.1.val, (xq q).2.2.1.val, (xq q).2.2.2.val, etup (xq q)] : List ℕ).getD f 0 := by
  intro f hf
  obtain rfl | rfl | rfl | rfl | rfl : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4 := by omega
  all_goals simp [sr2lnkrtTuAsASMT5w]

/-- Word bounds `w q k <= Zb` from the sizes `numR numJ nPv <= Zb`. -/
theorem sr2lnkrtTuAsASMT5_wb {Zb : ℕ} (hnR : numR ≤ Zb) (hnJ : numJ ≤ Zb) (hnPv : nPv ≤ Zb)
    (x : Sr2lcEdge numR numJ nPv) :
    x.1.val ≤ Zb ∧ x.2.1.val ≤ Zb ∧ x.2.2.2.val ≤ Zb := by
  have a := x.1.isLt; have b := x.2.1.isLt; have c := x.2.2.2.isLt
  omega

/-- `hrep` from a choice `qf` of tuple representatives in the listing. -/
theorem sr2lnkrtTuAsASMT5_rep {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv)
    (lst : List (Sr2lcEdge numR numJ nPv)) (pIn pOut nP : ℕ) (qf : ℕ → ℕ) {nT : ℕ}
    (hlst : lst.toFinset = sr2lcEdges inst π F)
    (hqf : ∀ τ < nT, ∃ x, lst[qf τ]? = some x ∧
      (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup x = τ)
    {τ : ℕ} (hτ : τ < nT) : sr2lnkrtTuAsTLBRep Z t fp inst π F lst pIn pOut nP qf τ := by
  obtain ⟨x, hx, he⟩ := hqf τ hτ
  refine ⟨x, hx, ?_, he⟩
  rw [← hlst]
  exact List.mem_toFinset.mpr (List.mem_of_getElem? hx)

end Src

section VofB

variable {numR numJ nPv : ℕ}







end VofB

section HdW

/-- `sr_hdW`: the 14 header words of the `Sr` stage are `<= space + Zb`. -/
theorem sr2lnkrtTuAsASMT5_hdW {numR numJ nPv : ℕ} {pl : Sr2lnkrtTuTLPl numR numJ nPv} {h : Sr2lnkrtTuHv} {S Zb : ℕ}
    (hdLe : pl.hdSrL = sr2lnkrtTuSrHd h.EDGE h.POOL h.DWE h.nW pl.eg.A pl.er.A pl.en.A pl.ec.A pl.CRa pl.CJa pl.sbA numR numJ pl.nP)
    (h1 : h.EDGE ≤ S) (h2 : h.POOL ≤ S) (h3 : h.DWE ≤ S) (h4 : h.nW ≤ Zb) (h5 : pl.eg.A ≤ S) (h6 : pl.er.A ≤ S)
    (h7 : pl.en.A ≤ S) (h8 : pl.ec.A ≤ S) (h9 : pl.CRa ≤ S) (h10 : pl.CJa ≤ S) (h11 : pl.sbA ≤ S)
    (hnR : numR ≤ Zb) (hnJ : numJ ≤ Zb) (hnP : pl.nP ≤ Zb) : ∀ a ∈ pl.hdSrL, a ≤ S + Zb := by
  rw [hdLe]
  intro a ha
  simp only [sr2lnkrtTuSrHd, List.mem_cons, List.not_mem_nil, or_false] at ha
  omega

end HdW

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# BLDR1 N h: the option-(a) VOF/RCL predicates (`ModSr2LayNestedKindRamTuAsASMBldR1Nh`)

Agent BLDR1, 2026-12-25 (option (a), approved by main). Backups `/tmp/asmBLDR1bak/optA/`.

## TABLE
| name | statement | status |
|---|---|---|
| `sr2lnkrtTuAsASMVofOK lab nT vofB` | live agreement `vofB τ ρ g = (lab.vOf τ ρ g).elim 0 (·+1)` on `τ < nT, ρ < cR τ, g < nLab τ`, and `vofB ≤ numR` everywhere | DEF |
| `sr2lnkrtTuAsASMRclOK lab nT Zb rclB` | live agreement `rclB τ ρ g = lab.rcl τ ρ g` where `vOf` is some, and `rclB ≤ Zb` everywhere | DEF |

These replace the equations `vofB = T5vofB lab nT` / `rclB = T5rclB lab nT` in the `In`/`Res` records (T5c, Db, RTa, RTc, TLBa)
and the `toRT` hypotheses (MWd, RAa..RAi, WMd). The values at dead points (`g ≥ nLab`, `vOf = none`) are unconstrained, so the
chain-B values (`bldR1N_vofC/rclC`, BldR1Ni) qualify.
-/
set_option autoImplicit false

namespace APSPResearch.Modular.SharedRows

section OK
variable {numR numJ nPv : ℕ}

/-- **VOF table predicate** (option (a)). -/
def sr2lnkrtTuAsASMVofOK (lab : Sr2ltmLab numR numJ nPv) (nT : ℕ) (vofB : ℕ → ℕ → ℕ → ℕ) : Prop :=
  (∀ τ < nT, ∀ ρ < lab.cR τ, ∀ g < lab.nLab τ, vofB τ ρ g = (lab.vOf τ ρ g).elim 0 (fun v => v.val + 1)) ∧
    ∀ τ ρ g, vofB τ ρ g ≤ numR

/-- **RCL table predicate** (option (a)). -/
def sr2lnkrtTuAsASMRclOK (lab : Sr2ltmLab numR numJ nPv) (nT Zb : ℕ) (rclB : ℕ → ℕ → ℕ → ℕ) : Prop :=
  (∀ τ < nT, ∀ ρ < lab.cR τ, ∀ g < lab.nLab τ, (lab.vOf τ ρ g).isSome → rclB τ ρ g = lab.rcl τ ρ g) ∧
    ∀ τ ρ g, rclB τ ρ g ≤ Zb



end OK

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
# ASM bucket T5, layer c: the aggregator `sr2lnkrtTuAsASMT5_out` (`ModSr2LayNestedKindRamTuAsASMT5c`)

See `ASMT5a` for the field table. `In` = facts from other buckets, `Res` = the residual, `Out` = the 37 `Sr2lnkrtTuAsASMT3Rest` fields of half T5.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 16000000

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

structure Sr2lnkrtTuAsASMT5In {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv)
    {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
    (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
    (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
    (vofB rclB : ℕ → ℕ → ℕ → ℕ)
    (lim : Limits) (P : Program) (d PB D E Zb : ℕ) (done0 : List Sr2lnkrtTuChATab)
    (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) (pS pG : ℕ)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) (w8 : ℕ → ℕ → ℕ)
    (Dd : Sr2lnkrtTuAsWP5aDec (μ0 := μ0) Z t fp π F cfg h z B0 nP xq lim PB D E Zb done0 Λ ks dg Dm pl w8)  (TUP PH POOL EDG CLS nbc END : ℕ) (cls : List (ℕ × List ℕ)) : Prop where
  hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0)
  hsub : ∀ t' ∈ sr2lnkrtTuAsNU1Tabs h pl, t' ∈ done0
  Room : Sr2Room csr lim TUP
  hTB : TUP ≤ B0
  hB0PB : B0 ≤ PB
  hEE : E ≤ EDG
  hEND : END ≤ PB
  hEDGPB : EDG ≤ PB
  hPBsp : PB ≤ lim.space
  hPHle : PH + F.nCls ≤ TUP
  hphSrc : cfg.phSrc = PH
  hPH : Sr2lcPhasesAt μ0 PH F.nCls ξ
  hw2Z : 2 ^ w ≤ Zb
  hPoolIn : ∀ j : Fin numJ, μ0 (POOL + j.val) = ((π j).val : ℤ)
  hPoolB : POOL + numJ ≤ TUP
  hhPOOL : h.POOL = POOL
  hEDGE : h.EDGE = EDG
  Loc : Sr2lcEdgesLoc μ0 EDG CLS nbc END inst π F (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup cls
  hLst : Sr2lnkrtTuAsASMT5Lst μ0 EDG inst π F (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup lst
  hnE : pl.nE = lst.length
  hxq : ∀ q < lst.length, lst[q]? = some (xq q)
  hxqmem : ∀ q, xq q ∈ lst
  hLab : ∀ x ∈ sr2lcEdges inst π F, (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup x < h.nT
  hqf : ∀ τ < h.nT, ∃ x, lst[qf τ]? = some x ∧ (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup x = τ
  hnR : numR ≤ Zb
  hnJ : numJ ≤ Zb
  hnPv : nPv ≤ Zb
  hnW : h.nW ≤ Zb
  hnPz : pl.nP ≤ Zb
  hnCls : F.nCls ≤ Zb
  hw8 : w8 = sr2lnkrtTuAsASMT5w (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup xq
  ha1def : a1q = fun q => sr2lnkrtTuJiPv π (xq q).2.1.val
  hvB : sr2lnkrtTuAsASMVofOK pl.lab h.nT vofB
  hrB : sr2lnkrtTuAsASMRclOK pl.lab h.nT Zb rclB
  hdLe : pl.hdSrL = sr2lnkrtTuSrHd h.EDGE h.POOL h.DWE h.nW pl.eg.A pl.er.A pl.en.A pl.ec.A pl.CRa pl.CJa pl.sbA numR numJ pl.nP
  hAr : ∀ s ∈ sr2lnkrtTuTLSlots h pl, B0 + sr2lnkrtTuLayK ≤ s.1 ∧ s.1 + s.2 ≤ E
  hEsp : E ≤ lim.space
  hdoneE : ∀ t' ∈ done0, t'.1 + t'.2.1 ≤ E
  hDWEsp : h.DWE ≤ lim.space

structure Sr2lnkrtTuAsASMT5Res {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv)
    {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
    (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
    (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
    (vofB rclB : ℕ → ℕ → ℕ → ℕ)
    (lim : Limits) (P : Program) (d PB D E Zb : ℕ) (done0 : List Sr2lnkrtTuChATab)
    (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) (pS pG : ℕ)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) (w8 : ℕ → ℕ → ℕ)
    (Dd : Sr2lnkrtTuAsWP5aDec (μ0 := μ0) Z t fp π F cfg h z B0 nP xq lim PB D E Zb done0 Λ ks dg Dm pl w8)  : Prop where
  hEI0 : csr.eOff numR = 0 → csr.E_I ≤ B0 ∧ csr.E_D ≤ B0
  hLV0 : csr.lOff (numR * numJ) = 0 → csr.L_VAL ≤ B0
  hST0 : numI * numJ = 0 → csr.T_TAB ≤ B0
  hmV : (pl.itm.VOF, pl.itm.nV, pl.itm.vofv) ∈ done0
  hmR : (pl.itm.RCL, pl.itm.nR, pl.itm.rclv) ∈ done0
  hmP : pl.itm.PH = pl.ph.A
  hrclLt : ∀ τ < h.nT, ∀ ρ < pl.lab.cR τ, ∀ g < pl.lab.nLab τ, (pl.lab.vOf τ ρ g).isSome → pl.lab.rcl τ ρ g < F.nCls

structure Sr2lnkrtTuAsASMT5Out {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv)
    {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
    (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
    (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
    (vofB rclB : ℕ → ℕ → ℕ → ℕ)
    (lim : Limits) (P : Program) (d PB D E Zb : ℕ) (done0 : List Sr2lnkrtTuChATab)
    (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) (pS pG : ℕ)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) (w8 : ℕ → ℕ → ℕ)
    (Dd : Sr2lnkrtTuAsWP5aDec (μ0 := μ0) Z t fp π F cfg h z B0 nP xq lim PB D E Zb done0 Λ ks dg Dm pl w8) : Type where
  ei_hloc : csr.E_I + csr.eOff numR ≤ B0
  ed_hloc : csr.E_D + csr.eOff numR ≤ B0
  ph_hloc : cfg.phSrc + F.nCls ≤ B0
  hμ : ∀ i < F.nCls, μ0 (cfg.phSrc + i) = (((ξ i).val : ℕ) : ℤ)
  lo_hloc : csr.L_OFF + (numR * numJ + 1) ≤ B0
  lv_hloc : csr.L_VAL + csr.lOff (numR * numJ) ≤ B0
  hLnn : ∀ q < csr.lOff (numR * numJ), 0 ≤ μ0 (csr.L_VAL + q)
  hLw : ∀ p < csr.lOff (numR * numJ), (μ0 (csr.L_VAL + p)).toNat ≤ Zb
  ox_hloc : csr.E_OFF + (numR + 1) ≤ B0
  st_hloc : csr.T_TAB + numI * numJ ≤ B0
  hmV : (pl.itm.VOF, pl.itm.nV, pl.itm.vofv) ∈ done0
  hmR : (pl.itm.RCL, pl.itm.nR, pl.itm.rclv) ∈ done0
  hmP : pl.itm.PH = pl.ph.A
  hvofB : ∀ τ < h.nT, ∀ ρ < pl.lab.cR τ, ∀ g < pl.lab.nLab τ, vofB τ ρ g = (pl.lab.vOf τ ρ g).elim 0 (fun v => v.val + 1)
  hrclB : ∀ τ < h.nT, ∀ ρ < pl.lab.cR τ, ∀ g < pl.lab.nLab τ, (pl.lab.vOf τ ρ g).isSome → rclB τ ρ g = pl.lab.rcl τ ρ g ∧ pl.lab.rcl τ ρ g < F.nCls
  hvofBW : ∀ τ ρ g, vofB τ ρ g ≤ Zb
  hrclBW : ∀ τ ρ g, rclB τ ρ g ≤ Zb
  hun : ∀ τ, pl.lab.un τ = true
  hPool : ∀ q < pl.nE, (h.POOL + w8 q 2 < B0 ∨ E ≤ h.POOL + w8 q 2) ∧ h.POOL + w8 q 2 < PB ∧ μ0 (h.POOL + w8 q 2) = (Dd.en_a18 q : ℤ)
  hpool0 : ∀ j < numJ, μ0 (h.POOL + j) = (sr2lnkrtTuJiPv pl.π j : ℤ) ∧ h.POOL + j < PB ∧ (h.POOL + j < B0 ∨ E ≤ h.POOL + j)
  S : Sr2lnkrtTuAsNU3Src PB B0 E μ0 h pl.nE w8
  hw1 : ∀ q < pl.nE, w8 q 1 = (xq q).1.val
  hw2 : ∀ q < pl.nE, w8 q 2 = (xq q).2.1.val
  hw4 : ∀ q < pl.nE, w8 q 4 = (xq q).2.2.2.val
  hw5 : ∀ q < pl.nE, w8 q 5 = (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q)
  hwb : ∀ q < pl.nE, w8 q 1 ≤ Zb
  eg_hwb : ∀ q < pl.nE, w8 q 4 ≤ Zb
  en_hwb : ∀ q < pl.nE, w8 q 2 ≤ Zb
  hxqE : ∀ q < pl.nE, xq q ∈ sr2lcEdges inst π F
  hrep : ∀ q < pl.nE, sr2lnkrtTuAsTLBRep Z t fp inst π F lst pIn pOut nP qf ((sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q))
  hxqT : ∀ q, (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q) < h.nT
  ha1b : ∀ q < pl.nE, Dd.en_a18 q ≤ Zb
  sr_w : ℕ → ℕ → ℕ
  sr_S : Sr2lnkrtTuAsNU3Src PB B0 E μ0 h pl.nE sr_w
  sr_hw : ∀ q < pl.nE, ∀ f < 5, sr_w q (f + 1) = ([(pl.xq q).1.val, (pl.xq q).2.1.val, (pl.xq q).2.2.1.val, (pl.xq q).2.2.2.val, pl.lab.etup (pl.xq q)] : List ℕ).getD f 0
  sr_hdW : ∀ a ∈ pl.hdSrL, a ≤ lim.space + Zb
  sr_ha1 : ∀ q < pl.nE, pl.a1q q = sr2lnkrtTuJiPv pl.π (pl.xq q).2.1.val

noncomputable def sr2lnkrtTuAsASMT5_out {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv)
    {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
    (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
    (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
    (vofB rclB : ℕ → ℕ → ℕ → ℕ)
    (lim : Limits) (P : Program) (d PB D E Zb : ℕ) (done0 : List Sr2lnkrtTuChATab)
    (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) (pS pG : ℕ)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) (w8 : ℕ → ℕ → ℕ)
    (Dd : Sr2lnkrtTuAsWP5aDec (μ0 := μ0) Z t fp π F cfg h z B0 nP xq lim PB D E Zb done0 Λ ks dg Dm pl w8) 
    (TUP PH POOL EDG CLS nbc END : ℕ) (cls : List (ℕ × List ℕ))
    (I : Sr2lnkrtTuAsASMT5In Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim P d PB D E Zb done0 Λ ks dg Dm pS pG pl w8 Dd TUP PH POOL EDG CLS nbc END cls)
    (R : Sr2lnkrtTuAsASMT5Res Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim P d PB D E Zb done0 Λ ks dg Dm pS pG pl w8 Dd) :
    Sr2lnkrtTuAsASMT5Out Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim P d PB D E Zb done0 Λ ks dg Dm pS pG pl w8 Dd := by
  have hlab : pl.lab = sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP := by rw [I.hpl]; rfl
  have hxq' : pl.xq = xq := by rw [I.hpl]; rfl
  have ha1' : pl.a1q = a1q := by rw [I.hpl]; rfl
  have hπ : pl.π = π := by rw [I.hpl]; rfl
  have hhB := sr2lnkrtTuAsASMT5_hloc csr I.Room I.hTB R.hEI0 R.hLV0 R.hST0
  have hL := sr2lnkrtTuAsASMT5_hL csr I.Room I.hw2Z
  have hp0 := sr2lnkrtTuAsASMT5_pool0 (E := E) π I.hPoolIn I.hPoolB I.hTB I.hB0PB I.hhPOOL
  have hxE : ∀ q, xq q ∈ sr2lcEdges inst π F := fun q => by
    rw [← I.hLst.2.1]; exact List.mem_toFinset.mpr (I.hxqmem q)
  have hxT : ∀ q, (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q) < h.nT :=
    fun q => I.hLab _ (hxE q)
  have hlt := R.hrclLt
  have hw : ∀ q k, w8 q k = sr2lnkrtTuAsASMT5w (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup xq q k :=
    fun q k => by rw [I.hw8]
  have hwq := fun q => sr2lnkrtTuAsASMT5_wb I.hnR I.hnJ I.hnPv (xq q)
  have hslot : ∀ a b : ℕ, (a, b) ∈ sr2lnkrtTuTLSlots h pl → a + b ≤ E := fun a b hm => (I.hAr _ hm).2
  have hdone : ∀ a b c, (a, b, c) ∈ done0 → a + b ≤ E := fun a b c hm => I.hdoneE _ hm
  have hCR : pl.CRa ≤ E := by
    have := hdone _ _ _ (I.hsub (pl.CRa, pl.nCR, pl.cr) (by simp [sr2lnkrtTuAsNU1Tabs])); omega
  have hCJ : pl.CJa ≤ E := by
    have := hdone _ _ _ (I.hsub (pl.CJa, pl.nCJ, pl.cj) (by simp [sr2lnkrtTuAsNU1Tabs])); omega
  have hEg : pl.eg.A ≤ E := by have := hslot _ _ (by simp [sr2lnkrtTuTLSlots] : (pl.eg.A, pl.nE) ∈ _); omega
  have hEr : pl.er.A ≤ E := by have := hslot _ _ (by simp [sr2lnkrtTuTLSlots] : (pl.er.A, pl.nE) ∈ _); omega
  have hEn : pl.en.A ≤ E := by have := hslot _ _ (by simp [sr2lnkrtTuTLSlots] : (pl.en.A, pl.nE) ∈ _); omega
  have hEc : pl.ec.A ≤ E := by have := hslot _ _ (by simp [sr2lnkrtTuTLSlots] : (pl.ec.A, pl.nE) ∈ _); omega
  have hSb : pl.sbA ≤ E := by have := hslot _ _ (by simp [sr2lnkrtTuTLSlots] : (pl.sbA, h.nT + 1) ∈ _); omega
  have hS1 : h.EDGE ≤ lim.space := by have := I.hEDGE; have := I.hEDGPB; have := I.hPBsp; omega
  have hS2 : h.POOL ≤ lim.space := by
    have := I.hhPOOL; have := I.hPoolB; have := I.hTB; have := I.hB0PB; have := I.hPBsp; omega
  have hE1 := I.hEsp
  refine {
    ei_hloc := hhB.1
    ed_hloc := hhB.2.1
    ph_hloc := by have := I.hphSrc; have := I.hPHle; have := I.hTB; omega
    hμ := fun i hi => by rw [I.hphSrc]; exact I.hPH i hi
    lo_hloc := hhB.2.2.1
    lv_hloc := hhB.2.2.2.1
    hLnn := hL.1
    hLw := hL.2
    ox_hloc := hhB.2.2.2.2.1
    st_hloc := hhB.2.2.2.2.2
    hmV := R.hmV
    hmR := R.hmR
    hmP := R.hmP
    hvofB := I.hvB.1
    hrclB := fun τ hτ ρ hρ g hg hs => ⟨I.hrB.1 τ hτ ρ hρ g hg hs, hlt τ hτ ρ hρ g hg hs⟩
    hvofBW := fun τ ρ g => (I.hvB.2 τ ρ g).trans I.hnR
    hrclBW := I.hrB.2
    hun := fun τ => by rw [hlab]; rfl
    hPool := fun q hq => by
      have h2 : w8 q 2 = (xq q).2.1.val := by rw [hw]; simp [sr2lnkrtTuAsASMT5w]
      have hj : w8 q 2 < numJ := by rw [h2]; exact (xq q).2.1.isLt
      obtain ⟨a1, a2, a3⟩ := hp0 (w8 q 2) hj
      refine ⟨a3, a2, ?_⟩
      rw [a1, Dd.ha1 q hq, h2]
      congr 1
      exact_mod_cast sr2lnkrtTuAsASMT5_JiPv π (xq q).2.1
    hpool0 := by rw [hπ]; exact hp0
    S := by rw [I.hw8]; exact sr2lnkrtTuAsASMT5_src I.Loc I.hLst I.hnE I.hxq I.hEDGE I.hEE I.hEND
    hw1 := fun q _ => by rw [hw]; simp [sr2lnkrtTuAsASMT5w]
    hw2 := fun q _ => by rw [hw]; simp [sr2lnkrtTuAsASMT5w]
    hw4 := fun q _ => by rw [hw]; simp [sr2lnkrtTuAsASMT5w]
    hw5 := fun q _ => by rw [hw]; simp [sr2lnkrtTuAsASMT5w]
    hwb := fun q _ => by rw [hw]; simp [sr2lnkrtTuAsASMT5w]; exact (hwq q).1
    eg_hwb := fun q _ => by rw [hw]; simp [sr2lnkrtTuAsASMT5w]; exact (hwq q).2.2
    en_hwb := fun q _ => by rw [hw]; simp [sr2lnkrtTuAsASMT5w]; exact (hwq q).2.1
    hxqE := fun q _ => hxE q
    hrep := fun q _ => sr2lnkrtTuAsASMT5_rep Z t fp inst π F lst pIn pOut nP qf I.hLst.2.1 I.hqf (hxT q)
    hxqT := hxT
    ha1b := fun q hq => by
      rw [Dd.ha1 q hq]; have := (π (xq q).2.1).isLt; have := I.hnPv; omega
    sr_w := sr2lnkrtTuAsASMT5w (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup xq
    sr_S := by rw [hlab] at *; exact sr2lnkrtTuAsASMT5_src I.Loc I.hLst I.hnE I.hxq I.hEDGE I.hEE I.hEND
    sr_hw := fun q _ f hf => by rw [hxq', hlab]; exact sr2lnkrtTuAsASMT5_hw _ xq q f hf
    sr_hdW := sr2lnkrtTuAsASMT5_hdW (S := lim.space) I.hdLe hS1 hS2 I.hDWEsp I.hnW (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) I.hnR I.hnJ I.hnPz
    sr_ha1 := fun q _ => by rw [ha1', hπ, hxq', I.ha1def]
  }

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
# ASM bucket T2: the decoder `Dd` (`ModSr2LayNestedKindRamTuAsASMT2a`)

Prefix `sr2lnkrtTuAsASMT2`. Agent T2, 2026-12-24.

## STATEMENT TABLE
* `sr2lnkrtTuAsASMT2_Dd (H : Sr2lnkrtTuAsASMT2Hyp ..) (Wb : Sr2lnkrtTuAsASMT2Wb ..) (Wd : Sr2lnkrtTuAsASMTWord ..) .. : Sr2lnkrtTuAsWP5aDec ..`
  `:= sr2lnkrtTuAsWP5a_dec Fr (sr2lnkrtTuAsASMT2_res' .. Wd (sr2lnkrtTuAsWP5d_toPar ..) ..)`, `Fr := WP5dFr sg Λ hb phSrc Nn Wm tT tE tP tR tF wr0 wr1 wr2` (`H.hFr`).
* `Sr2lnkrtTuAsASMT2Wb` (bucket P): `hW1 : 1 <= lim.word`, `hSW : lim.space <= lim.word`, `hMW : (M:Z) <= lim.word` (the mask-record word cap `M`).
* `Sr2lnkrtTuAsASMT2Hyp` (the ONE residual structure): the 54 other premises of `WP5d_toPar` verbatim (gap `G`, ties `hks hpl hcfg ..`, mask rules `er_hT.. en_hR`, set ties, staged-word facts `*_hwd *_hKeep *_hwm *_hDS *_hM *_hbit`, records `sig_NT sig_NP sig_NE`, `hvT hvP hvE`).
* `Sr2lnkrtTuAsASMT2_res'` = copy of `WP5c_res` with `hh : h = TP17h ..` replaced by `hex : h.ex 29 = nP /\ h.ex 15 = numJ` (needed because `WP5dGap` forces the primed header with `ex 54`).
* FINDING (approved by main): `ChAMkT/E.hJ : 6 G + 4 <= J` contradicts `HT.R1` for `Meta = sr2lnkrfMeta` (6G sections); the sig tables use the padded `Meta' = sr2lnkrfMeta ++ [0,1,1,0,1,1,0,1,1,0,1,1]`, `J := 6G+4`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

section

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)
  {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
  (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
  (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
  (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
  (vofB rclB : ℕ → ℕ → ℕ → ℕ)
  (lim : Limits) (P : Program) (d PB D E Zb : ℕ) (done0 : List Sr2lnkrtTuChATab)
  (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ)
  (pl : Sr2lnkrtTuTLPl numR numJ nPv) (w8 : ℕ → ℕ → ℕ)



/-- **The residual hypotheses of bucket T for the decoder `Dd`** (verbatim the premises of `sr2lnkrtTuAsWP5d_toPar`; parameters = the free data). -/
structure Sr2lnkrtTuAsASMT2Hyp {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv)
    {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
    (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
    (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
    (vofB rclB : ℕ → ℕ → ℕ → ℕ)
    (lim : Limits) (PB D E Zb : ℕ) (done0 : List Sr2lnkrtTuChATab)
    (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) (w8 : ℕ → ℕ → ℕ)
    (Fr : Sr2lnkrtTuAsWP5aFree)
    (sg : Sr2lnkrtTuAsWP5aFree)
    (hb : ℕ)
    (phSrc : ℕ)
    (Nn : ℕ)
    (Wm : ℕ)
    (tT : ℕ)
    (tE : ℕ)
    (tP : ℕ)
    (tR : ℕ)
    (tF : ℕ)
    (wr0 : List ℕ)
    (wr1 : List ℕ)
    (wr2 : List ℕ)
    (Wc : ℕ)
    (Ter : ℕ → ℕ → Bool)
    (Eer : ℕ → ℕ → Bool)
    (Per : ℕ → ℕ → Bool)
    (Ten : ℕ → ℕ → Bool)
    (Een : ℕ → ℕ → Bool)
    (Pen : ℕ → ℕ → Bool)
    (Ren : ℕ → ℕ → Bool)
    (er_wd : ℕ → ℕ → ℕ)
    (en_wd : ℕ → ℕ → ℕ)
    (M : ℕ)
    : Prop where
  hFr : Fr = sr2lnkrtTuAsWP5dFr sg Λ hb phSrc Nn Wm tT tE tP tR tF wr0 wr1 wr2
  G : Sr2lnkrtTuAsWP5dGap Γ t nPv Wc h
  hNn : Nn = Γ.nktNPos t
  hWnT : sg.sig_WnT = Γ.nktW
  hNW : Γ.nktNPos t ≤ h.nW * sg.sig_WnT
  htF : tF = sr2lnkrtTuAsQTDbT sg.sig_WnT (Γ.nktNPos t) Wm
  er_hT : sr2lnkrtTuAsWP5d_Rule PB D B0 E μ0 h z pl done0 21 pl.er.A pl.er.te
      fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν (sr2lnkrtTuAsWP5d_eT sg Λ) env (Γ.nktNPos t) (fun p => if Ter q p then 1 else 0) tT
  er_hE : sr2lnkrtTuAsWP5d_Rule PB D B0 E μ0 h z pl done0 21 pl.er.A pl.er.te
      fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν (sr2lnkrtTuAsWP5d_eE sg Λ) env (Γ.nktNPos t) (fun p => if Eer q p then 1 else 0) tE
  er_hP : sr2lnkrtTuAsWP5d_Rule PB D B0 E μ0 h z pl done0 21 pl.er.A pl.er.te
      fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν (sr2lnkrtTuAsWP5d_eP sg Λ) env (Γ.nktNPos t) (fun p => if Per q p then 1 else 0) tP
  er_hrs : ∀ q < pl.nE, ∀ p < Γ.nktNPos t, ((if pl.bb (pl.er.te q) then Eer q p else Ter q p) && Per q p) = sr2lnkrtTuAsNU11_rs8 Γ Z t fp π xq q p
  en_hT : sr2lnkrtTuAsWP5d_Rule PB D B0 E μ0 h z pl done0 22 pl.en.A pl.en.te
      fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν (sr2lnkrtTuAsWP5d_eT sg Λ) env (Γ.nktNPos t) (fun p => if Ten q p then 1 else 0) tT
  en_hE : sr2lnkrtTuAsWP5d_Rule PB D B0 E μ0 h z pl done0 22 pl.en.A pl.en.te
      fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν (sr2lnkrtTuAsWP5d_eE sg Λ) env (Γ.nktNPos t) (fun p => if Een q p then 1 else 0) tE
  en_hP : sr2lnkrtTuAsWP5d_Rule PB D B0 E μ0 h z pl done0 22 pl.en.A pl.en.te
      fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν (sr2lnkrtTuAsWP5d_eP sg Λ) env (Γ.nktNPos t) (fun p => if Pen q p then 1 else 0) tP
  en_hR : sr2lnkrtTuAsWP5d_Rule PB D B0 E μ0 h z pl done0 22 pl.en.A pl.en.te
      fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν (sr2lnkrtTuNxRlB wr0 wr1 wr2 Λ sg.sig_WnT) env (Γ.nktNPos t) (fun p => if Ren q p then 1 else 0) tR
  en_hns : ∀ q < pl.nE, ∀ p < Γ.nktNPos t, (Ren q p && !Pen q p && !(if pl.bb (pl.en.te q) then Een q p else Ten q p)) = sr2lnkrtTuAsWP5a_nsMask Γ Z t fp π xq q p
  er_hwd : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 21 done0) →
      ∀ q < pl.nE, ∀ i < h.nW, μ (h.DWE + q * h.nW + i) = er_wd q i
  er_hKeep : ∀ q < pl.nE, Sr2lnkrtTuKeep PB D pl.er.A pl.nE B0 sr2lnkrtTuLayK (h.DWE + q * h.nW) h.nW
  er_hwm : ∀ q < pl.nE, ∀ i < h.nW, er_wd q i ≤ Wm
  er_hDS : ∀ q < pl.nE, h.DWE + q * h.nW + h.nW ≤ lim.space
  er_hM : ∀ q < pl.nE, 16 * (Wm + 2 ^ sg.sig_WnT + Γ.nktNPos t + 4) + sg.sig_WnT + (h.DWE + q * h.nW) + h.nW + 2 ≤ M
  er_hbit : ∀ q < pl.nE, ∀ p < Γ.nktNPos t, sr2lnkrtTuNxDbV sg.sig_WnT (er_wd q) p = if sr2lnkrtTuAsNU11_fb8 Γ t fp π xq q p then 1 else 0
  en_hwd : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 22 done0) →
      ∀ q < pl.nE, ∀ i < h.nW, μ (h.DWE + q * h.nW + i) = en_wd q i
  en_hKeep : ∀ q < pl.nE, Sr2lnkrtTuKeep PB D pl.en.A pl.nE B0 sr2lnkrtTuLayK (h.DWE + q * h.nW) h.nW
  en_hwm : ∀ q < pl.nE, ∀ i < h.nW, en_wd q i ≤ Wm
  en_hDS : ∀ q < pl.nE, h.DWE + q * h.nW + h.nW ≤ lim.space
  en_hM : ∀ q < pl.nE, 16 * (Wm + 2 ^ sg.sig_WnT + Γ.nktNPos t + 4) + sg.sig_WnT + (h.DWE + q * h.nW) + h.nW + 2 ≤ M
  en_hbit : ∀ q < pl.nE, ∀ p < Γ.nktNPos t, sr2lnkrtTuNxDbV sg.sig_WnT (en_wd q) p = if sr2lnkrtTuAsNU11_fb8 Γ t fp π xq q p then 1 else 0
  hks : ks = Γ.ks
  hpl : pl = sr2lnkrtTuAsNU5Pl Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB (sr2lnkrtTuAsPL1S0 B0 z done0)
  hcfg : cfg = sr2lnkrtTuAsNU11_cfg { hb := Fr.cfg_hb, Zb := Zb, phSrc := Fr.cfg_phSrc, ec_FT := (sr2lnkrtTuAsNU11_ecFT Γ), ec_FA := (sr2lnkrtTuAsNU11_FA Γ), ec_wm := (sr2lnkrtTuAsNU11_wm Γ Z), ec_X := Zb, eg_FT := (sr2lnkrtTuAsNU11_egFT Γ Z), eg_FA := (sr2lnkrtTuAsNU11_FA Γ), eg_wm := (sr2lnkrtTuAsNU11_wm Γ Z), eg_X := Zb, eg_HY := (sr2lnkrtTuAsNU11_HY Γ Z), er_X := Zb, er_N8 := (Γ.nktNPos t), er_Cb8 := (Γ.nktNPos t), er_Y8 := (Γ.PV t), er_sPV8 := Fr.er_sPV8, er_sN8 := Fr.er_sN8, er_tS8 := Fr.er_tS8, er_tF8 := Fr.er_tF8, er_eS8 := Fr.er_eS8, er_eF8 := Fr.er_eF8, en_X := Zb, en_N8 := (Γ.nktNPos t), en_Y8 := (max nP (Γ.PA t)), en_sPOOL8 := Fr.en_sPOOL8, en_sPA8 := Fr.en_sPA8, en_snPv8 := Fr.en_snPv8, en_sN8 := Fr.en_sN8, en_snP8 := Fr.en_snP8, en_snJ8 := Fr.en_snJ8, en_tS8 := Fr.en_tS8, en_tF8 := Fr.en_tF8, en_eS8 := Fr.en_eS8, en_eF8 := Fr.en_eF8 } { sig_FT := Fr.sig_FT, sig_TabT := Fr.sig_TabT, sig_MetaT := Fr.sig_MetaT, sig_WM0T := Fr.sig_WM0T, sig_WM1T := Fr.sig_WM1T, sig_WmT := Fr.sig_WmT, sig_RmT := Fr.sig_RmT, sig_WnT := Fr.sig_WnT, sig_mkT := (Γ.nktNPos t), sig_XT := Fr.sig_XT, sig_wmT := Fr.sig_wmT, sig_wm0T := Fr.sig_wm0T, sig_wm1T := Fr.sig_wm1T, sig_FP := Fr.sig_FP, sig_TabP := Fr.sig_TabP, sig_MetaP := Fr.sig_MetaP, sig_WM0P := Fr.sig_WM0P, sig_WM1P := Fr.sig_WM1P, sig_WmP := Fr.sig_WmP, sig_RmP := Fr.sig_RmP, sig_WnP := Fr.sig_WnP, sig_mkP := (Γ.nktNPos t), sig_XP := Fr.sig_XP, sig_wmP := Fr.sig_wmP, sig_wm0P := Fr.sig_wm0P, sig_wm1P := Fr.sig_wm1P, sig_FE := Fr.sig_FE, sig_TabE := Fr.sig_TabE, sig_MetaE := Fr.sig_MetaE, sig_WM0E := Fr.sig_WM0E, sig_WM1E := Fr.sig_WM1E, sig_WmE := Fr.sig_WmE, sig_RmE := Fr.sig_RmE, sig_WnE := Fr.sig_WnE, sig_mkE := (Γ.nktNPos t), sig_XE := Fr.sig_XE, sig_wmE := Fr.sig_wmE, sig_wm0E := Fr.sig_wm0E, sig_wm1E := Fr.sig_wm1E, sig_HYE := Fr.sig_HYE, sig_wyE := Fr.sig_wyE } Dm h Λ ks
  hwb : ∀ q < pl.nE, w8 q 1 ≤ Zb
  eg_hwb : ∀ q < pl.nE, w8 q 4 ≤ Zb
  en_hwb : ∀ q < pl.nE, w8 q 2 ≤ Zb
  ha1b : ∀ q < pl.nE, (π (xq q).2.1).val ≤ Zb
  hlW : ∀ τ, pl.lv τ ≤ Zb
  hnJZ : numJ ≤ Zb
  hnPvZ : nPv ≤ Zb
  hPA : h.PA = Γ.PA t
  hth : h.t = t
  eg_hKc : h.Kc = Γ.Kc
  hG : Λ.G = sr2lnklG ent
  hnP1 : 1 ≤ nP
  htG : 1 ≤ t * sr2lnklG ent
  hKc : 1 ≤ Γ.Kc
  sig_NT : Sr2lnkrtTuChAMkT lim.word Λ Fr.sig_FT h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.xv pl.κv Fr.sig_TabT Fr.sig_MetaT Fr.sig_WM0T Fr.sig_WM1T Fr.sig_JT Fr.sig_WmT Fr.sig_RmT Fr.sig_MT Fr.sig_WnT (Γ.nktNPos t) Fr.sig_XT Fr.sig_wmT Fr.sig_wm0T Fr.sig_wm1T
  sig_NP : Sr2lnkrtTuChAMkT lim.word Λ Fr.sig_FP h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.lv pl.k1 Fr.sig_TabP Fr.sig_MetaP Fr.sig_WM0P Fr.sig_WM1P Fr.sig_JP Fr.sig_WmP Fr.sig_RmP Fr.sig_MP Fr.sig_WnP (Γ.nktNPos t) Fr.sig_XP Fr.sig_wmP Fr.sig_wm0P Fr.sig_wm1P
  sig_NE : Sr2lnkrtTuChAMkE lim.word Λ Fr.sig_FE h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.κv Fr.sig_TabE Fr.sig_MetaE Fr.sig_WM0E Fr.sig_WM1E Fr.sig_HYE Fr.sig_JE Fr.sig_WmE Fr.sig_RmE Fr.sig_ME Fr.sig_WnE (Γ.nktNPos t) Fr.sig_XE Fr.sig_wmE Fr.sig_wm0E Fr.sig_wm1E Fr.sig_wyE
  hvT : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vT τ p = sr2lnkrtTuNxMkV ks Fr.sig_WnT Λ.G h.Kc p (sr2lnkrtTuNxTW0 Fr.sig_TabT Fr.sig_MetaT Fr.sig_WM0T Fr.sig_WnT Λ.G h.Kc h.nTg h.nF h.nB (pl.xv τ) (pl.κv τ) dg p) (sr2lnkrtTuNxTW1 Fr.sig_TabT Fr.sig_MetaT Fr.sig_WM1T Fr.sig_FT Λ h.t h.Kc ks Fr.sig_WnT (pl.xv τ) p)
  hvP : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vP τ p = sr2lnkrtTuNxMkV ks Fr.sig_WnP Λ.G h.Kc p (sr2lnkrtTuNxTW0 Fr.sig_TabP Fr.sig_MetaP Fr.sig_WM0P Fr.sig_WnP Λ.G h.Kc h.nTg h.nF h.nB (pl.lv τ) (pl.k1 τ) dg p) (sr2lnkrtTuNxTW1 Fr.sig_TabP Fr.sig_MetaP Fr.sig_WM1P Fr.sig_FP Λ h.t h.Kc ks Fr.sig_WnP (pl.lv τ) p)
  hvE : ∀ τ < h.nT, ∀ p < (Γ.nktNPos t), pl.sig.vE τ p = sr2lnkrtTuNxMkV ks Fr.sig_WnE Λ.G h.Kc p (sr2lnkrtTuNxEW0 Fr.sig_TabE Fr.sig_MetaE Fr.sig_WM0E Fr.sig_WnE Λ.G h.Kc h.nTg h.nF h.nB (pl.κv τ) dg p) (sr2lnkrtTuNxEW1 Fr.sig_TabE Fr.sig_MetaE Fr.sig_WM1E Fr.sig_HYE Fr.sig_FE Λ h.t h.Kc ks Fr.sig_WnE (pl.κv τ) p)
  hPVh : h.PV = Γ.PV t

/-- **Word bounds of the mask records (bucket P).** -/
structure Sr2lnkrtTuAsASMT2Wb (lim : Limits) (M : ℕ) : Prop where
  hW1 : (1 : ℤ) ≤ lim.word
  hSW : (lim.space : ℤ) ≤ lim.word
  hMW : (M : ℤ) ≤ lim.word

theorem sr2lnkrtTuAsASMT2_res' (Fr : Sr2lnkrtTuAsWP5aFree)
    (Wd : Sr2lnkrtTuAsWP5cWord Z t h nP lim Zb Λ ks pl w8 Fr)
    (Pa : Sr2lnkrtTuAsWP5cPar Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim PB D E Zb done0 Λ ks dg Dm pl w8 Fr)
    (Sl : Sr2lnkrtTuAsWP5cSlots Fr)
    (φs : ℕ → ℕ → ℕ → ℕ → ℤ) (hFrame : F = sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) φs)
    (hex : h.ex 29 = nP ∧ h.ex 15 = numJ) :
    Sr2lnkrtTuAsWP5aRes Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim PB D E Zb done0 Λ ks dg Dm pl w8 Fr := by
  obtain ⟨e29, e15⟩ := hex
  have hlk : sr2lnkrtTuLayK = 99 := rfl
  exact
  { hks := Pa.hks, hpl := Pa.hpl, hcfg := Pa.hcfg, hwb := Pa.hwb, eg_hwb := Pa.eg_hwb, en_hwb := Pa.en_hwb,
    ha1b := Pa.ha1b, hlW := Pa.hlW, hnJZ := Pa.hnJZ, hnPvZ := Pa.hnPvZ
    hMl := Wd.hMl, ec_hW := Wd.ec_hW, hPA := Pa.hPA, hth := Pa.hth
    hcls := sr2lnkrtTuAsNU11_hcls Γ t fp π φs F hFrame
    eg_hKc := Pa.eg_hKc, hG := Pa.hG, hW16 := Wd.hW16, eg_hW := Wd.eg_hW
    hsN := Pa.hsN, hvN := Pa.hvN
    hsP := by rw [Sl.er_sPV8, hlk]; omega
    er_hvP := by rw [Sl.er_sPV8]; simp [sr2lnkrtTuHvf, Pa.hPVh]
    hRS := Pa.hRS, hF := Pa.hF, hP1 := Sr2lnklGeo.PV_pos Γ t, er_hW := Wd.er_hW, hNW := Wd.hNW
    hsN' := Pa.hsN', hvN' := Pa.hvN'
    hsP' := by rw [Sl.en_snP8, hlk]; omega
    hvP' := by rw [Sl.en_snP8]; simpa [sr2lnkrtTuHvf] using e29
    hsJ' := by rw [Sl.en_snJ8, hlk]; omega
    hvJ' := by rw [Sl.en_snJ8]; simpa [sr2lnkrtTuHvf] using e15
    hsO := by rw [Sl.en_sPOOL8, hlk]; omega
    hvO := by rw [Sl.en_sPOOL8]; simp [sr2lnkrtTuHvf]
    hsA := by rw [Sl.en_sPA8, hlk]; omega
    hvA := by rw [Sl.en_sPA8]; simp [sr2lnkrtTuHvf, Pa.hPA]
    en_hsN := Pa.en_hsN, en_hvN := Pa.en_hvN, en_hRS := Pa.en_hRS, en_hF := Pa.en_hF
    hnP1 := Pa.hnP1, hPA1 := Sr2lnklGeo.PA_pos Γ t
    en_hW := Wd.en_hW, en_hNW := Wd.en_hNW, hnPW := Wd.hnPW, hnJW := Wd.hnJW
    htG := Pa.htG, hWpos := sr2lnkrtTuAsWP5c_hWpos Γ, hKc := Pa.hKc
    sig_NT := Pa.sig_NT, sig_NP := Pa.sig_NP, sig_NE := Pa.sig_NE
    hvT := Pa.hvT, hvP := Pa.hvP, hvE := Pa.hvE }

/-- **`Dd` for bucket T.** -/
noncomputable def sr2lnkrtTuAsASMT2_Dd
    {Fr : Sr2lnkrtTuAsWP5aFree} {sg : Sr2lnkrtTuAsWP5aFree} {hb phSrc Nn Wm tT tE tP tR tF : ℕ} {wr0 wr1 wr2 : List ℕ}
    {Wc : ℕ} {Ter Eer Per Ten Een Pen Ren : ℕ → ℕ → Bool} {er_wd en_wd : ℕ → ℕ → ℕ} {M : ℕ}
    (H : Sr2lnkrtTuAsASMT2Hyp Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim PB D E Zb done0 Λ ks dg Dm pl w8 Fr sg hb phSrc Nn Wm tT tE tP tR tF wr0 wr1 wr2 Wc Ter Eer Per Ten Een Pen Ren er_wd en_wd M)
    (Wb : Sr2lnkrtTuAsASMT2Wb lim M)
    (Wd : Sr2lnkrtTuAsWP5cWord Z t h nP lim Zb Λ ks pl w8 Fr)
    (φs : ℕ → ℕ → ℕ → ℕ → ℤ) (hFrame : F = sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) φs)
    (hex : h.ex 29 = nP ∧ h.ex 15 = numJ) :
    Sr2lnkrtTuAsWP5aDec (μ0 := μ0) Z t fp π F cfg h z B0 nP xq lim PB D E Zb done0 Λ ks dg Dm pl w8 :=
  have Pa : Sr2lnkrtTuAsWP5cPar Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim PB D E Zb done0 Λ ks dg Dm pl w8 Fr :=
    sr2lnkrtTuAsWP5d_toPar Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim PB D E Zb done0 Λ ks dg Dm pl w8
      Fr sg hb phSrc Nn Wm tT tE tP tR tF wr0 wr1 wr2 H.hFr Wc H.G Wb.hW1 Wb.hSW Ter Eer Per Ten Een Pen Ren er_wd en_wd M Wb.hMW
      H.hNn H.hWnT H.hNW H.htF H.er_hT H.er_hE H.er_hP H.er_hrs H.en_hT H.en_hE H.en_hP H.en_hR H.en_hns
      H.er_hwd H.er_hKeep H.er_hwm H.er_hDS H.er_hM H.er_hbit H.en_hwd H.en_hKeep H.en_hwm H.en_hDS H.en_hM H.en_hbit
      H.hks H.hpl H.hcfg H.hwb H.eg_hwb H.en_hwb H.ha1b H.hlW H.hnJZ H.hnPvZ H.hPA H.hth H.eg_hKc H.hG H.hnP1 H.htG H.hKc
      H.sig_NT H.sig_NP H.sig_NE H.hvT H.hvP H.hvE H.hPVh
  sr2lnkrtTuAsWP5a_dec Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim PB D E Zb done0 Λ ks dg Dm pl w8 Fr
    (sr2lnkrtTuAsASMT2_res' Z t fp inst π F cfg h z csr ξ B0 pIn pOut nP lst qf off pj ER xq a1q PHa vofB rclB lim PB D E Zb done0 Λ ks dg Dm pl w8 Fr Wd Pa
      (by rw [H.hFr]; exact sr2lnkrtTuAsWP5d_Fr_slots sg Λ hb phSrc Nn Wm tT tE tP tR tF wr0 wr1 wr2) φs hFrame hex)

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
# ASM bucket T6, layer a: staged-word facts of `Sr2lnkrtTuAsASMT2Hyp` (`ModSr2LayNestedKindRamTuAsASMT6a`)

Prefix `sr2lnkrtTuAsASMT6`. Agent T6, 2026-12-24.

## FIELD TABLE (field of `Sr2lnkrtTuAsASMT2Hyp` -> producer)
CHOICES (no proof needed, definitions): `Nn := Γ.nktNPos t`; `sg := sr2lnkrtTuAsASMT2Sig L nc om nu` (so `sg.sig_WnT = nu.Wn`, hence `hWnT` is the numeric choice `nu.Wn = Γ.nktW`);
`tF := sr2lnkrtTuAsQTDbT sg.sig_WnT (Γ.nktNPos t) Wm` (`htF` rfl after `hNn`); `Wc := Γ.nktW`; `M := lim.space`; `er_wd = en_wd := sr2lnkrtTuAsTQwe Z t fp π lst` (the lab donor words of edge `q` of `lst`);
`hFr` is `rfl` (definition of `Fr`), `hNW` = `sr2lnkrtTuAsASMT2_nW` (T2c) rewritten by `hWnT`.
STAGED WORDS (this file, layer a): lemma name -> fields
* `sr2lnkrtTuAsASMT6_hwd`        -> `er_hwd en_hwd`   (table `(LayDWE B0 z, z.nE*z.nW, dweV) ∈ done0` + `ChACHolds` of `TLDn .. n done0` (`n = 21, 22`), `dweV idx = TQwe lst (idx/(3 nBlk)) (idx%(3 nBlk))`: `rfl` for `TQQ`)
* `sr2lnkrtTuAsASMT6_hKeep`      -> `er_hKeep en_hKeep` (layout: `DWE + nE*nW <= ChAE <= every tail slot`, `ChAE <= PB`, `B0 + LayK <= DWE`)
* `sr2lnkrtTuAsASMT6_hwm`        -> `er_hwm en_hwm`   (`Γ.nktRd < 2^nktWd g k`, bound `Num.hWmd`)
* `sr2lnkrtTuAsASMT6_hDS/_hM`    -> `er_hDS en_hDS er_hM en_hM` (`Num.hSp`)
* `sr2lnkrtTuAsASMT6_hbit`       -> `er_hbit en_hbit` : **the semantic tie EXISTS**: `sr2lnkrtTuAsTQ_we_blk` (`TQwe lst i (3 bIx s g c + k) = nktRd (nktBit fp t x.1 (π x.2.1)) s g c k` for `lst[i]? = some x`)
  + `sr2lnkrtTuAsTLD_hdb` (`NxDbV Γ.nktW wd p = nktBit ..` on `p < nktNPos t`). The DWE table is DEFINED (TQ1 `sr2lnkrtTuAsTQQ.dweV`) as the words of edge `lst[i]`; the donor bit of stage edge `q` is that of `xq q`,
  so the tie needs `lst[q]? = some (xq q)` for `q < nE` (field `hxl`; the run definition `xq q = lst[q]`, `nE = lst.length`, cf. ASMLb / WP7ea).
Layers b/c: see `ModSr2LayNestedKindRamTuAsASMT6b/c` docstrings.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000

namespace APSPResearch.Modular.SharedRows

open Light

/-- **Word / space bounds of the staged-word fields (bucket P)**: exactly two numeric facts. -/
structure Sr2lnkrtTuAsASMT6Num {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ) (h : Sr2lnkrtTuHv) (nE : ℕ)
    (lim : Limits) (Wm Wn : ℕ) : Prop where
  /-- every donor word of the lab is at most `Wm` -/
  hWmd : ∀ g < sr2lnklG ent, ∀ k < 3, 2 ^ Γ.nktWd g k ≤ Wm + 1
  /-- `16 (Wm + 2^Wn + N + 4) + Wn + (DWE + nE nW) + 2 <= lim.space` -/
  hSp : 16 * (Wm + 2 ^ Wn + Γ.nktNPos t + 4) + Wn + (h.DWE + nE * h.nW) + 2 ≤ lim.space

section

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numJ nPv : ℕ} (π : Fin numJ → Fin nPv) (lst : List (Sr2lcEdge numR numJ nPv))

/-- **`*_hwd`**: the staged rows read back from memory. -/
theorem sr2lnkrtTuAsASMT6_hwd {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {B0 PB D E : ℕ} {μ0 : ℕ → ℤ}
    {pl : Sr2lnkrtTuTLPl numR numJ nPv} {done0 : List Sr2lnkrtTuChATab} {dweV : ℕ → ℕ} (n : ℕ)
    (hmem : (sr2lnkrtTuLayDWE B0 z, z.nE * z.nW, dweV) ∈ done0)
    (hDWE : h.DWE = sr2lnkrtTuLayDWE B0 z) (hnW : h.nW = z.nW) (hnE : pl.nE = z.nE)
    (hnW3 : z.nW = 3 * Z.nBlk t)
    (hdv : ∀ idx, dweV idx = sr2lnkrtTuAsTQwe Z t fp π lst (idx / (3 * Z.nBlk t)) (idx % (3 * Z.nBlk t))) :
    ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) n done0) →
      ∀ q < pl.nE, ∀ i < h.nW, μ (h.DWE + q * h.nW + i) = (sr2lnkrtTuAsTQwe Z t fp π lst q i : ℕ) := by
  intro μ _ hH q hq i hi
  have hm : (sr2lnkrtTuLayDWE B0 z, z.nE * z.nW, dweV) ∈ sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) n done0 :=
    List.mem_append_right _ hmem
  have hlt : q * h.nW + i < z.nE * z.nW := by
    rw [hnW] at hi ⊢
    rw [hnE] at hq
    calc q * z.nW + i < q * z.nW + z.nW := by omega
      _ = (q + 1) * z.nW := by ring
      _ ≤ z.nE * z.nW := Nat.mul_le_mul_right _ hq
  have := hH _ hm (q * h.nW + i) hlt
  simp only at this
  rw [hDWE, hnW]
  rw [hnW] at hi
  have e : sr2lnkrtTuLayDWE B0 z + q * z.nW + i = sr2lnkrtTuLayDWE B0 z + (q * z.nW + i) := by ring
  rw [e, hnW] at *
  rw [this, hdv, hnW3]
  have hpos : 0 < 3 * Z.nBlk t := by rw [← hnW3]; omega
  rw [hnW3] at hi
  have h1 : (q * (3 * Z.nBlk t) + i) / (3 * Z.nBlk t) = q := by
    rw [Nat.mul_comm q, Nat.mul_add_div hpos, Nat.div_eq_of_lt hi]; simp
  have h2 : (q * (3 * Z.nBlk t) + i) % (3 * Z.nBlk t) = i := by
    rw [Nat.mul_comm q, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hi
  rw [h1, h2]

/-- **`*_hbit`**: the donor bits of the staged row of edge `q` are the bits of `xq q`. -/
theorem sr2lnkrtTuAsASMT6_hbit {nE : ℕ} {xq : ℕ → Sr2lcEdge numR numJ nPv} {Wn : ℕ} (hWn : Wn = Γ.nktW)
    (hxl : ∀ q < nE, lst[q]? = some (xq q)) :
    ∀ q < nE, ∀ p < Γ.nktNPos t, sr2lnkrtTuNxDbV Wn (fun i => sr2lnkrtTuAsTQwe Z t fp π lst q i) p =
      if sr2lnkrtTuAsNU11_fb8 Γ t fp π xq q p then 1 else 0 := by
  intro q hq p hp
  subst hWn
  have := sr2lnkrtTuAsTLD_hdb Z t fp (v := (xq q).1.val) (a := (π (xq q).2.1).val)
    (wd := fun i => sr2lnkrtTuAsTQwe Z t fp π lst q i)
    (fun s hs g hg c hc k hk => sr2lnkrtTuAsTQ_we_blk (Z := Z) (hxl q hq) hs hg hc hk) hp
  rw [this]
  rfl

theorem sr2lnkrtTuAsASMT6_dwe_le (B0 : ℕ) (z : Sr2lnkrtTuSz) :
    sr2lnkrtTuLayDWE B0 z + z.nE * z.nW ≤ sr2lnkrtTuChAE B0 z ∧ B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuLayDWE B0 z := by
  unfold sr2lnkrtTuChAE sr2lnkrtTuLayEnd sr2lnkrtTuLayJOF sr2lnkrtTuLayINV sr2lnkrtTuLayVOF sr2lnkrtTuLayRCL
    sr2lnkrtTuLayMKX sr2lnkrtTuLayMKT sr2lnkrtTuLayNB sr2lnkrtTuLayWB
    sr2lnkrtTuLayDWE sr2lnkrtTuLayCk1 sr2lnkrtTuLayCd sr2lnkrtTuLayCl sr2lnkrtTuLayCb sr2lnkrtTuLayCk sr2lnkrtTuLayCx
    sr2lnkrtTuLayREP sr2lnkrtTuLayOJ sr2lnkrtTuLayON sr2lnkrtTuLayOW sr2lnkrtTuLayH
  constructor <;> omega

/-- **`*_hKeep`**: the staged row of edge `q` is untouched by the stage (`A` = the stage table, `H = B0`). -/
theorem sr2lnkrtTuAsASMT6_hKeep {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {B0 PB D E A : ℕ} {nE : ℕ}
    (hDWE : h.DWE = sr2lnkrtTuLayDWE B0 z) (hnW : h.nW = z.nW) (hnE : nE = z.nE)
    (hA : sr2lnkrtTuChAE B0 z ≤ A) (hEB : sr2lnkrtTuChAE B0 z ≤ E) (hEPB : E ≤ PB) :
    ∀ q < nE, Sr2lnkrtTuKeep PB D A nE B0 sr2lnkrtTuLayK (h.DWE + q * h.nW) h.nW := by
  intro q hq
  obtain ⟨h1, h2⟩ := sr2lnkrtTuAsASMT6_dwe_le B0 z
  have hlt : (q + 1) * z.nW ≤ z.nE * z.nW := Nat.mul_le_mul_right _ (by omega)
  rw [hDWE, hnW]
  have e : (q + 1) * z.nW = q * z.nW + z.nW := by ring
  refine ⟨Or.inl ?_, Or.inr ?_, Or.inl ?_⟩ <;> omega

variable {Z t}

/-- **`*_hwm`**. -/
theorem sr2lnkrtTuAsASMT6_hwm {Wm : ℕ} (hG : 0 < sr2lnklG ent) (hW : ∀ g < sr2lnklG ent, ∀ k < 3, 2 ^ Γ.nktWd g k ≤ Wm + 1) :
    ∀ q i, sr2lnkrtTuAsTQwe Z t fp π lst q i ≤ Wm := by
  intro q i
  unfold sr2lnkrtTuAsTQwe
  cases hl : lst[q]? with
  | none => simp
  | some x =>
    dsimp only
    split_ifs with hi
    · have h1 := Γ.sr2lnkrtEdNb_rd_lt (Γ.nktBit fp t x.1.val (π x.2.1).val) (i / 3 / Γ.Kc / sr2lnklG ent)
        (i / 3 / Γ.Kc % sr2lnklG ent) (i / 3 % Γ.Kc) (i % 3)
      have h2 := hW (i / 3 / Γ.Kc % sr2lnklG ent) (Nat.mod_lt _ hG) (i % 3) (Nat.mod_lt _ (by norm_num))
      omega
    · simp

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
# ASM bucket T6, layer b: the mask rules `er_hT .. en_hR` (`ModSr2LayNestedKindRamTuAsASMT6b`)

Prefix `sr2lnkrtTuAsASMT6`.
* `Sr2lnkrtTuChAMkT.comp / Sr2lnkrtTuChAMkE.comp`: the records at `mb := h.nT, xv := pl.xv` restrict to `mb := pl.nE, xv := pl.xv ∘ te` (needs `te q < h.nT`).
* `_hT _hE _hP _hR`: the `WP5d_Rule` of the T / E / P / R mask with the CHOICES
  `Ter q p := decide (vT-builder (te q) p = 1)`, `Eer`, `Per` likewise (the builder value is a bit, `_mkV_le`), `Ren q p := decide (p ∈ Γ.nktReal t)` (`NxRl_real`);
  times `tT tE tP tR` = defs `_tT _tE _tP _tR`. Proof: `Ctx.frame` + `ChAMkT/E.rule4/.rule6` + `WP5d_pfq_app` + `NU5_pfq_congr`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

theorem Sr2lnkrtTuChAMkT.comp {W : ℤ} {Λ : Sr2lnkrexrL} {FT : Sr2lnkrexrF} {t Kc : ℕ} {ks : ℕ → ℕ}
    {FR nT nF nB : ℕ} {dg : ℕ → ℕ} {Dm mb : ℕ} {xv κv : ℕ → ℕ} {Tab Meta WM0 WM1 : List ℕ}
    {J Wm Rm M Wn mk X wm wm0 wm1 : ℕ}
    (N : Sr2lnkrtTuChAMkT W Λ FT t Kc ks FR nT nF nB dg Dm mb xv κv Tab Meta WM0 WM1 J Wm Rm M Wn mk X wm wm0 wm1)
    {mb' : ℕ} (te : ℕ → ℕ) (hte : ∀ q < mb', te q < mb) :
    Sr2lnkrtTuChAMkT W Λ FT t Kc ks FR nT nF nB dg Dm mb' (fun q => xv (te q)) (fun q => κv (te q)) Tab Meta WM0 WM1 J Wm Rm M Wn mk X wm wm0 wm1 :=
  { N with
    hx := fun q hq => N.hx _ (hte q hq)
    hκ := fun q hq => N.hκ _ (hte q hq)
    hxX := fun q hq => N.hxX _ (hte q hq)
    hxM := fun q hq => N.hxM _ (hte q hq)
    hdD := fun q hq => N.hdD _ (hte q hq) }

theorem Sr2lnkrtTuChAMkE.comp {W : ℤ} {Λ : Sr2lnkrexrL} {FF : Sr2lnkrexrF} {t Kc : ℕ} {ks : ℕ → ℕ}
    {FR nT nF nB : ℕ} {dg : ℕ → ℕ} {Dm mb : ℕ} {κv : ℕ → ℕ} {Tab Meta WM0 WM1 HY : List ℕ}
    {J Wm Rm M Wn mk X wm wm0 wm1 wy : ℕ}
    (N : Sr2lnkrtTuChAMkE W Λ FF t Kc ks FR nT nF nB dg Dm mb κv Tab Meta WM0 WM1 HY J Wm Rm M Wn mk X wm wm0 wm1 wy)
    {mb' : ℕ} (te : ℕ → ℕ) (hte : ∀ q < mb', te q < mb) :
    Sr2lnkrtTuChAMkE W Λ FF t Kc ks FR nT nF nB dg Dm mb' (fun q => κv (te q)) Tab Meta WM0 WM1 HY J Wm Rm M Wn mk X wm wm0 wm1 wy :=
  { N with
    hκ := fun q hq => N.hκ _ (hte q hq)
    hκX := fun q hq => N.hκX _ (hte q hq)
    hκM := fun q hq => N.hκM _ (hte q hq)
    hdD := fun q hq => N.hdD _ (hte q hq) }

theorem sr2lnkrtTuAsASMT6_ind {v : ℕ} (h : v ≤ 1) : (if decide (v = 1) = true then 1 else 0) = v := by
  by_cases h1 : v = 1
  · simp [h1]
  · simp [h1]; omega

theorem sr2lnkrtTuAsASMT6_mkV_le (ks : ℕ → ℕ) (Wn G Kc p w0 w1 : ℕ) : sr2lnkrtTuNxMkV ks Wn G Kc p w0 w1 ≤ 1 := by
  unfold sr2lnkrtTuNxMkV
  have a0 := Nat.mod_lt (w0 / 2 ^ (p % Wn)) (show 0 < 2 by norm_num)
  have a1 := Nat.mod_lt (w1 / 2 ^ (p % Wn)) (show 0 < 2 by norm_num)
  split_ifs <;> omega

section Rules

variable (sg : Sr2lnkrtTuAsWP5aFree) (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) (h : Sr2lnkrtTuHv)

/-- The T-mask builder value at tuple `τ`. -/
def sr2lnkrtTuAsASMT6_vT (xv κv : ℕ → ℕ) (τ p : ℕ) : ℕ :=
  sr2lnkrtTuNxMkV ks sg.sig_WnT Λ.G h.Kc p
    (sr2lnkrtTuNxTW0 sg.sig_TabT sg.sig_MetaT sg.sig_WM0T sg.sig_WnT Λ.G h.Kc h.nTg h.nF h.nB (xv τ) (κv τ) dg p)
    (sr2lnkrtTuNxTW1 sg.sig_TabT sg.sig_MetaT sg.sig_WM1T sg.sig_FT Λ h.t h.Kc ks sg.sig_WnT (xv τ) p)

def sr2lnkrtTuAsASMT6_vP (lv k1 : ℕ → ℕ) (τ p : ℕ) : ℕ :=
  sr2lnkrtTuNxMkV ks sg.sig_WnP Λ.G h.Kc p
    (sr2lnkrtTuNxTW0 sg.sig_TabP sg.sig_MetaP sg.sig_WM0P sg.sig_WnP Λ.G h.Kc h.nTg h.nF h.nB (lv τ) (k1 τ) dg p)
    (sr2lnkrtTuNxTW1 sg.sig_TabP sg.sig_MetaP sg.sig_WM1P sg.sig_FP Λ h.t h.Kc ks sg.sig_WnP (lv τ) p)

def sr2lnkrtTuAsASMT6_vE (κv : ℕ → ℕ) (τ p : ℕ) : ℕ :=
  sr2lnkrtTuNxMkV ks sg.sig_WnE Λ.G h.Kc p
    (sr2lnkrtTuNxEW0 sg.sig_TabE sg.sig_MetaE sg.sig_WM0E sg.sig_WnE Λ.G h.Kc h.nTg h.nF h.nB (κv τ) dg p)
    (sr2lnkrtTuNxEW1 sg.sig_TabE sg.sig_MetaE sg.sig_WM1E sg.sig_HYE sg.sig_FE Λ h.t h.Kc ks sg.sig_WnE (κv τ) p)

/-- The times of the mask rules. -/
def sr2lnkrtTuAsASMT6_tT (mk : ℕ) : ℕ :=
  sr2lnkrtTuNxMkT (sr2lnkrtTuNxT0T sg.sig_WM0T.length sg.sig_wm0T
      (sr2lnkrtEdXTET sg.sig_TabT.length sg.sig_MetaT.length Dm sg.sig_RmT))
    (sr2lnkrtTuNxT1T sg.sig_WM1T.length sg.sig_wm1T (sr2lnkrtEdXTET sg.sig_TabT.length sg.sig_MetaT.length Dm sg.sig_RmT)
      (15 + 80 + sr2lnkrexeTDL sg.sig_XT (sg.sig_FT.bs Λ h.t h.Kc ks).prod (h.t * Λ.G * h.Kc * sg.sig_FT.nk)
        sg.sig_FT.wl.length sg.sig_wmT)) sg.sig_WmT sg.sig_WnT mk

def sr2lnkrtTuAsASMT6_tP (mk : ℕ) : ℕ :=
  sr2lnkrtTuNxMkT (sr2lnkrtTuNxT0T sg.sig_WM0P.length sg.sig_wm0P
      (sr2lnkrtEdXTET sg.sig_TabP.length sg.sig_MetaP.length Dm sg.sig_RmP))
    (sr2lnkrtTuNxT1T sg.sig_WM1P.length sg.sig_wm1P (sr2lnkrtEdXTET sg.sig_TabP.length sg.sig_MetaP.length Dm sg.sig_RmP)
      (15 + 80 + sr2lnkrexeTDL sg.sig_XP (sg.sig_FP.bs Λ h.t h.Kc ks).prod (h.t * Λ.G * h.Kc * sg.sig_FP.nk)
        sg.sig_FP.wl.length sg.sig_wmP)) sg.sig_WmP sg.sig_WnP mk

def sr2lnkrtTuAsASMT6_tE (mk : ℕ) : ℕ :=
  sr2lnkrtTuNxMkT (sr2lnkrtTuNxE0T sg.sig_WM0E.length sg.sig_wm0E
      (sr2lnkrtEdXTET sg.sig_TabE.length sg.sig_MetaE.length Dm sg.sig_RmE))
    (sr2lnkrtTuNxT1T sg.sig_WM1E.length sg.sig_wm1E (sr2lnkrtEdXTET sg.sig_TabE.length sg.sig_MetaE.length Dm sg.sig_RmE)
      (15 + 80 + sr2lnkrexeTDL sg.sig_XE (sg.sig_FE.bs Λ h.t h.Kc ks).prod (h.t * Λ.G * h.Kc * sg.sig_FE.nk)
        sg.sig_FE.wl.length sg.sig_wmE + 15 * sg.sig_HYE.length + 30 * sg.sig_wyE + 600)) sg.sig_WmE sg.sig_WnE mk

variable {lim : Limits} {PB D B0 E : ℕ} {μ0 : ℕ → ℤ} {z : Sr2lnkrtTuSz} {numR numJ nPv : ℕ}
  (pl : Sr2lnkrtTuTLPl numR numJ nPv) (done0 : List Sr2lnkrtTuChATab) (n A : ℕ) (te : ℕ → ℕ)
  (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
  (hA : B0 ≤ A ∧ A + pl.nE ≤ E) (hH : B0 + sr2lnkrtTuLayK ≤ E) (hte : ∀ q < pl.nE, te q < h.nT)

include C hA hH hte

/-- **`er_hT / en_hT`**. -/
theorem sr2lnkrtTuAsASMT6_hT {mk : ℕ}
    (NT : Sr2lnkrtTuChAMkT lim.word Λ sg.sig_FT h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.xv pl.κv sg.sig_TabT
      sg.sig_MetaT sg.sig_WM0T sg.sig_WM1T sg.sig_JT sg.sig_WmT sg.sig_RmT sg.sig_MT sg.sig_WnT mk sg.sig_XT sg.sig_wmT
      sg.sig_wm0T sg.sig_wm1T) :
    sr2lnkrtTuAsWP5d_Rule PB D B0 E μ0 h z pl done0 n A te
      fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν (sr2lnkrtTuAsWP5d_eT sg Λ) env mk
        (fun p => if decide (sr2lnkrtTuAsASMT6_vT sg Λ ks dg h pl.xv pl.κv (te q) p = 1) then 1 else 0)
        (sr2lnkrtTuAsASMT6_tT sg Λ ks Dm h mk) := by
  intro μ hx _
  have Fm := C.frame hx hA ⟨le_rfl, hH⟩ pl.psID.A pl.nE 1
  have R := (NT.comp te hte).rule4 (dv := 1) (off := fun c => c) Fm (fun q => sr2lnkrtTuAsTMBbf pl (te q)) (fun q => pl.lv (te q))
  have R2 := sr2lnkrtTuAsWP5d_pfq_app (fun q => [h.DWE + q * h.nW, pl.k1 (te q)]) R
  refine sr2lnkrtTuAsNU5_pfq_congr R2 ?_
  intro q _ p _
  exact (sr2lnkrtTuAsASMT6_ind (sr2lnkrtTuAsASMT6_mkV_le _ _ _ _ _ _ _)).symm

/-- **`er_hE / en_hE`**. -/
theorem sr2lnkrtTuAsASMT6_hE {mk : ℕ}
    (NE : Sr2lnkrtTuChAMkE lim.word Λ sg.sig_FE h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.κv sg.sig_TabE
      sg.sig_MetaE sg.sig_WM0E sg.sig_WM1E sg.sig_HYE sg.sig_JE sg.sig_WmE sg.sig_RmE sg.sig_ME sg.sig_WnE mk sg.sig_XE
      sg.sig_wmE sg.sig_wm0E sg.sig_wm1E sg.sig_wyE) :
    sr2lnkrtTuAsWP5d_Rule PB D B0 E μ0 h z pl done0 n A te
      fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν (sr2lnkrtTuAsWP5d_eE sg Λ) env mk
        (fun p => if decide (sr2lnkrtTuAsASMT6_vE sg Λ ks dg h pl.κv (te q) p = 1) then 1 else 0)
        (sr2lnkrtTuAsASMT6_tE sg Λ ks Dm h mk) := by
  intro μ hx _
  have Fm := C.frame hx hA ⟨le_rfl, hH⟩ pl.psID.A pl.nE 1
  have R := (NE.comp te hte).rule4 (dv := 1) (off := fun c => c) Fm (fun q => pl.xv (te q))
    (fun q => sr2lnkrtTuAsTMBbf pl (te q)) (fun q => pl.lv (te q))
  have R2 := sr2lnkrtTuAsWP5d_pfq_app (fun q => [h.DWE + q * h.nW, pl.k1 (te q)]) R
  refine sr2lnkrtTuAsNU5_pfq_congr R2 ?_
  intro q _ p _
  exact (sr2lnkrtTuAsASMT6_ind (sr2lnkrtTuAsASMT6_mkV_le _ _ _ _ _ _ _)).symm

/-- **`er_hP / en_hP`**. -/
theorem sr2lnkrtTuAsASMT6_hP {mk : ℕ}
    (NP : Sr2lnkrtTuChAMkT lim.word Λ sg.sig_FP h.t h.Kc ks h.FR h.nTg h.nF h.nB dg Dm h.nT pl.lv pl.k1 sg.sig_TabP
      sg.sig_MetaP sg.sig_WM0P sg.sig_WM1P sg.sig_JP sg.sig_WmP sg.sig_RmP sg.sig_MP sg.sig_WnP mk sg.sig_XP sg.sig_wmP
      sg.sig_wm0P sg.sig_wm1P) :
    sr2lnkrtTuAsWP5d_Rule PB D B0 E μ0 h z pl done0 n A te
      fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν (sr2lnkrtTuAsWP5d_eP sg Λ) env mk
        (fun p => if decide (sr2lnkrtTuAsASMT6_vP sg Λ ks dg h pl.lv pl.k1 (te q) p = 1) then 1 else 0)
        (sr2lnkrtTuAsASMT6_tP sg Λ ks Dm h mk) := by
  intro μ hx _
  have Fm := C.frame hx hA ⟨le_rfl, hH⟩ pl.psID.A pl.nE 1
  have R := (NP.comp te hte).rule6 (dv := 1) (off := fun c => c) Fm (fun q => pl.xv (te q)) (fun q => pl.κv (te q))
    (fun q => sr2lnkrtTuAsTMBbf pl (te q)) (fun q => h.DWE + q * h.nW)
  refine sr2lnkrtTuAsNU5_pfq_congr R ?_
  intro q _ p _
  exact (sr2lnkrtTuAsASMT6_ind (sr2lnkrtTuAsASMT6_mkV_le _ _ _ _ _ _ _)).symm

end Rules

section RealRule

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)

/-- Width lists `wr_k g = nktWd g k` (the real mask builder's tables). -/
def sr2lnkrtTuAsASMT6_wr (k : ℕ) : List ℕ := (List.range (sr2lnklG ent)).map fun g => Γ.nktWd g k

theorem sr2lnkrtTuAsASMT6_wr_get (k : ℕ) {g : ℕ} (hg : g < sr2lnklG ent) :
    (sr2lnkrtTuAsASMT6_wr Γ k).getD g 0 = Γ.nktWd g k := by
  simp [sr2lnkrtTuAsASMT6_wr, List.getD_eq_getElem?_getD, hg]

variable (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ) (h : Sr2lnkrtTuHv) (sg : Sr2lnkrtTuAsWP5aFree)
  {lim : Limits} {PB D B0 E : ℕ} {μ0 : ℕ → ℤ} {z : Sr2lnkrtTuSz} {numR numJ nPv : ℕ}
  (pl : Sr2lnkrtTuTLPl numR numJ nPv) (done0 : List Sr2lnkrtTuChATab) (n A : ℕ) (te : ℕ → ℕ)
  (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
  (hA : B0 ≤ A ∧ A + pl.nE ≤ E) (hH : B0 + sr2lnkrtTuLayK ≤ E)

include C hA hH

/-- **`en_hR`**: the real-position mask, `Ren q p := decide (p ∈ Γ.nktReal t)`. The record `NR` is the `Sr2lnkrtTuChAMkR` numerics. -/
theorem sr2lnkrtTuAsASMT6_hR {Wm w0 w1 w2 M : ℕ} (hΛG : Λ.G = sr2lnklG ent) (hWn : sg.sig_WnT = Γ.nktW)
    (hks : ks = Γ.ks) (hKc : h.Kc = Γ.Kc)
    (NR : Sr2lnkrtTuChAMkR lim.word Λ h.t h.Kc h.nB (sr2lnkrtTuAsASMT6_wr Γ 0) (sr2lnkrtTuAsASMT6_wr Γ 1)
      (sr2lnkrtTuAsASMT6_wr Γ 2) M sg.sig_WnT (Γ.nktNPos t) Wm w0 w1 w2) :
    sr2lnkrtTuAsWP5d_Rule PB D B0 E μ0 h z pl done0 n A te
      fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν
        (sr2lnkrtTuNxRlB (sr2lnkrtTuAsASMT6_wr Γ 0) (sr2lnkrtTuAsASMT6_wr Γ 1) (sr2lnkrtTuAsASMT6_wr Γ 2) Λ sg.sig_WnT) env
        (Γ.nktNPos t) (fun p => if decide (p ∈ Γ.nktReal t) then 1 else 0)
        (sr2lnkrtTuNxMkT3 (15 * (sr2lnkrtTuAsASMT6_wr Γ 0).length + 30 * w0 + 200)
          (15 * (sr2lnkrtTuAsASMT6_wr Γ 1).length + 30 * w1 + 200)
          (15 * (sr2lnkrtTuAsASMT6_wr Γ 2).length + 30 * w2 + 200) Wm sg.sig_WnT (Γ.nktNPos t)) := by
  intro μ hx _
  have Fm := C.frame hx hA ⟨le_rfl, hH⟩ pl.psID.A pl.nE 1
  have R := NR.rule4 (mb := pl.nE) (dv := 1) (off := fun c => c) Fm (fun q => pl.xv (te q)) (fun q => pl.κv (te q))
    (fun q => sr2lnkrtTuAsTMBbf pl (te q)) (fun q => pl.lv (te q))
  have R2 := sr2lnkrtTuAsWP5d_pfq_app (fun q => [h.DWE + q * h.nW, pl.k1 (te q)]) R
  refine sr2lnkrtTuAsNU5_pfq_congr R2 ?_
  intro q _ p hp
  have := sr2lnkrtTuNxRl_real Γ t (WM0 := sr2lnkrtTuAsASMT6_wr Γ 0) (WM1 := sr2lnkrtTuAsASMT6_wr Γ 1)
    (WM2 := sr2lnkrtTuAsASMT6_wr Γ 2) hp (fun g hg => sr2lnkrtTuAsASMT6_wr_get Γ 0 hg)
    (fun g hg => sr2lnkrtTuAsASMT6_wr_get Γ 1 hg) (fun g hg => sr2lnkrtTuAsASMT6_wr_get Γ 2 hg)
  rw [hWn, hΛG, hks, hKc]
  have this' := this
  rw [hWn, hΛG, hks, hKc] at *
  rw [this]
  by_cases hm : p ∈ Γ.nktReal t <;> simp [hm]

end RealRule

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
`sr2lnkrtTuAsASMC_ibStage`: the record `s := ⟨pIB, ibA, nT+1, B0, [ibA, CRa, nlA], XpV cr nl, XfT (nT+1) 500 + 30 + 20⟩`
is a `ChAStuff` (via `sr2lnkrtTuChAS_pk`, the IB table is the pairwise sum `XpV cr nl`), the ties `hsA hsn hsH hsv hsp` hold by `rfl`,
`hcell` from `XpV cr nl nT = FiIB`, `hT` from the time bound.  `hd0` is not produced (it is the relation `done0 / doneIB`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsASMC_ibStage {lim : Limits} {P : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ} {z : Sr2lnkrtTuSz}
    {p fp q iDiv iPow iLog A X Y : ℕ} {xs ys : ℕ → ℕ} {done : List Sr2lnkrtTuChATab} {Tib FiIB nT : ℕ}
    (hEPB : E ≤ PB) (hBE : B0 + 3 ≤ E)
    (hp : P[p]? = some (sr2lake3sStBody fp 3)) (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuXpE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) (hD : 3 + sr2lnkrexDep sr2lnkrtTuXpE ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 3 < lim.depth)
    (hAr : B0 ≤ A ∧ A + (z.nT + 1) ≤ E) (hHA : B0 + 2 < A)
    (hXr : X + (z.nT + 1) ≤ E ∧ (X + (z.nT + 1) ≤ A ∨ A + (z.nT + 1) ≤ X))
    (hYr : Y + (z.nT + 1) ≤ E ∧ (Y + (z.nT + 1) ≤ A ∨ A + (z.nT + 1) ≤ Y))
    (hXH : B0 + 3 ≤ X) (hYH : B0 + 3 ≤ Y)
    {nX nY : ℕ} (hmx : (X, nX, xs) ∈ done) (hmy : (Y, nY, ys) ∈ done) (hnX : z.nT ≤ nX) (hnY : z.nT ≤ nY)
    (hxW : ∀ j, (xs j : ℤ) ≤ lim.word) (hyW : ∀ j, (ys j : ℤ) ≤ lim.word)
    (hb : (sr2lnkrtTuXpV xs ys (z.nT + 1) : ℤ) ≤ lim.word)
    (hdis : ∀ t ∈ done, Sr2lnkrtTuChACDisj PB D
      ⟨p, A, z.nT + 1, B0, [A, X, Y], sr2lnkrtTuXpV xs ys, sr2lnkrtTuXfT (z.nT + 1) 500 + 10 * 3 + 20⟩ t)
    (hnT : nT = z.nT) (hFi : sr2lnkrtTuXpV xs ys nT = FiIB)
    (hTib : sr2lnkrtTuXfT (z.nT + 1) 500 + 10 * 3 + 20 ≤ Tib) :
    ∃ s : Sr2lnkrtTuChAStg, Sr2lnkrtTuChAStuff lim P d PB D B0 E μ0 s done ∧
      s.A = A ∧ s.n = nT + 1 ∧ s.H = B0 ∧ s.hv = [A, X, Y] ∧ s.p = p ∧ s.T ≤ Tib ∧
      (∃ i < s.n, s.A + i = A + nT ∧ (s.val i : ℤ) = (FiIB : ℤ)) := by
  subst hnT
  refine ⟨⟨p, A, z.nT + 1, B0, [A, X, Y], sr2lnkrtTuXpV xs ys, sr2lnkrtTuXfT (z.nT + 1) 500 + 10 * 3 + 20⟩, ?_,
    rfl, rfl, rfl, rfl, rfl, hTib, ⟨z.nT, Nat.lt_succ_self _, rfl, ?_⟩⟩
  · exact sr2lnkrtTuChAS_pk hEPB hBE hp hfp hq hdiv hpow hlog hD hsp hsw hd hAr hHA hXr hYr hXH hYH hmx hmy hnX hnY hxW hyW hb hdis
  · show ((sr2lnkrtTuXpV xs ys z.nT : ℕ) : ℤ) = _
    rw [hFi]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Projected visible kind RAM: the wEdges arithmetic, done (`ModSr2LayVisKindProjRamEdFit`)
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lvkpa_edfit_done : stub_pi% @sr2lvkpa_edfit.stmt := by
  intro S L hL hset m har hF hlam hbd W hW hcap hproj
  exact ⟨sr2lvkpefNeed L W, sr2lvkpefT S L W, fun _ => sr2lvkpefC0 L, sr2lvkpefD0 L W,
    fun _ => 0, fun η _ => sr2lvkpef_need_poly L W η, fun η hη _ => sr2lvkpef_fits hL W hη.le,
    sr2lvkpef_cost hL hset hF hW⟩

end APSPResearch.Modular.SharedRows

end
end

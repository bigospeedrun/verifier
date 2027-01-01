module

public import Submission.M127
public import Submission.M128
public import Submission.M133
public import Submission.M135
public import Submission.M138
public import Submission.M139
public import Submission.M14
public import Submission.M140
public import Submission.M141
public import Submission.M142
public import Submission.M143
public import Submission.M145
public import Submission.M146
public import Submission.M147
public import Submission.M154
public import Submission.M155
public import Submission.M156
public import Submission.M157
public meta import Submission.M3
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
# WP1c: primed prologue/assembly copy (`ModSr2LayNestedKindRamTuAsWP1ca/cb/cc`)

Prefix `sr2lnkrtTuAsWP1c`. Agent WP1c, 2026-12-24.

## FINDING (for main/WP8): `Mfr := (· = μ)` does NOT work; `hMfr` kept in its general form
The front call is executed at the POST-PROLOGUE memory `μ1` of `TP13_pro` (the PV expression `pdiv/ppv` writes scratch), which only satisfies `∀ a < Scr, μ1 a = μ a` (`TP13a` line ~454, `hFr μ1 (hMfr μ1 hμ)`).
`hFr μ rfl` would call the front at `μ`, which is not the memory the program has. So `Pro.hMfr : ∀ μ1, (∀ a < Scr, μ1 a = μ a) → Mfr μ1` stays. For `Ext PB D B0 E μ μ4` at the end the right `Mfr` is
"`μ1` agrees with `μ` outside the scratch window `[Scr, Scr+Dpv)` that lies inside `[PB, PB+D)`" which needs one more FRAME fact of the PV stage (`Sr2lnkrexG`/`TP13_pro` post only gives `< Scr`): either strengthen
`hμ` of `TP13a._pro` (`∀ a, ¬(Scr ≤ a ∧ a < Scr + Dpv) → μ' a = μ a`) in a primed copy, or define `Mfr μ1 := ∀ a < Scr, μ1 a = μ a` and get `Ext` from the layout (`Scr >= PB + D`?). Decision needed (main/WP8): `hMu` as stated is only
provable with such a frame.

## RESIDUAL HYPOTHESES (all in `Sr2lnkrtTuAsWP1cRes`; what the final package must supply)
Data: every field `loc μ1 c M P numJ nP pO Scr t Kc nTg nF nB PA PV pdiv ppv iDiv iPow iLog Dpv Tpv ePV EDG nE CLS nT TUP N B0 z pFr pB pIB Tfr Tb Tib Mfr Mb Mt Mu q FiIB u PB D E done0 numR' numJ' nPv' jFR jPOOL jPB K FR POOL h pl K2 K3 hb Q0d qf Zb Λ ks dg Dm pS pG fin Tld Tfin cP cF Zc Y1 Q0 nU mE nSE nE2 mL nSL nI nT2 cR cJ iE ne np cE dE sb RECE numI w doneIB Lp1 Lp2 J1`.
Facts: `hld` (TP16), `hcode` (placement, body = `WP1cLd ;; WP1cRest ..`), `hp1 hp2 hJ1` (tail eq), `PR : WP1cPro` (the 136 prologue facts: `hpd hpp hdiv hpow hlog`, header cells, word/space bounds, `hd`, `hG hD hspP`, loader-local facts `hin hin0 hzI hzS hlE hlU hlN hFRv hPOv hPBv`, size ties, q/u ties, Ed post cells, `hMfr hMb hMt hMu hspO hIB`, numerals `hjF.. hK2 hK3 hjK2 hjK3`, `hTie`, `hFr hB`, word bounds `hbA..p6`),
`TL` (NU9 `num`), `BE` (WP7b), `BC`, `hY1`, `TM`, `habs`, plus the new `mtIn hd4 hLoc0 hkeep`.
Numerals to choose: `K3 >= c+170` with `jFR jPOOL jPB < K3` (and `K3` disjoint from every `QTSets/QUSets/TD12`-read local; `TD12Sets` later overwrites `K+0`).

## UPDATE 2 (main's decisions A, B)
(B) `WP1cIBSet c K3 Wc = [(K3, v (c+26) +' k 1), (c+55+54, v (c+10) *' k Wc)]` (time 40: `340` in `_meets`, `3060` in `TM`/`_pro_ends`); `WP1cEx Wc z N nE EDG CLS nI nP pO q u i = if i = 54 then z.nW * Wc else TDQEx ..`
(= `WP5dH`'s `ex`); `Pro.hhdef` has `ex := WP1cEx ..`; new `Pro` fields `hwWc : (Wc:ℤ) ≤ word`, `hbNW : ((z.nW * Wc : ℕ):ℤ) + 16 ≤ word` (WP4 supplies; `Pro.hbEx` stays about the OLD `TDQEx`, which is unchanged for `i ≠ 54`); `Res.Wc` (= `Γ.nktW`).
`sr2lnkrtTuAsWP1c_s3` = TP13_s3 primed: the old `TP13_slots`/`TP13_hsrc` are reused on VIRTUAL locals `loc3v/loc4v` (= real with `c+109` reset to `loc2 (c+109)`), slot 54 is proved directly (`loc4 (c+109) = nW*Wc`), `hsrc` at `c+109` from `hbNW`; `hTf` gains `x ≠ c+109`.
`c+10` still holds `nW = 3*nB` at the set (from `hS1.hA 10`, frame `hTf3`). `TD5a/5c/TP13a` untouched; the pro frame is unaffected since the set is after the QT block (slot 54 = local `c+109` is not set by `QPro`).
(A) PARTIAL. `Mfr` stays a free field with `hMfr : ∀ μ1, (∀ a < Scr, μ1 a = μ a) → Mfr μ1`. `WP1cMfrDef μ Scr Dpv μ1 := ∀ a, (a < Scr ∨ Scr+Dpv ≤ a) → μ1 a = μ a` is defined, and `Res.hDpv : np + Dpv ≤ D` added.
Needed: the
strengthened posts `∀ a, (a < PB ∨ PB + D ≤ a) → μ' a = μ a` for BOTH the ppv body (`sr2lnkrex_meets`, writes only inside `[PB, PB+D)` by `sr2lnkrexOk`) and the pdiv body, then threaded through `TD3j.stageA` -> `TD5c.Q_pro` -> `TP13a._pro` (post `hμ`) -> `TP13a._s1`.
That is a chain of 5 lemma copies plus a PeEx-level frame proof; NOT done.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

private theorem whTRel (c nGc Wc x : ℕ)
    (hx : x ∈ (sr2lnkrtTuAsTDQTSets c nGc Wc).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown c) :
    ∃ k ∈ (sr2lnkrtTuAsTDQTSets 0 0 0).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown 0, x = c + k := by
  have e : (sr2lnkrtTuAsTDQTSets c nGc Wc).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown c =
      ((sr2lnkrtTuAsTDQTSets 0 0 0).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown 0).map (fun k => c + k) := by
    simp only [sr2lnkrtTuAsTDQTSets, sr2lnkrtTuAsTDQTKnown, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, Nat.zero_add]
  rw [e] at hx
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
  exact ⟨k, hk, rfl⟩

private theorem whTKeys : ∀ k ∈ (sr2lnkrtTuAsTDQTSets 0 0 0).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown 0,
    1 ≤ k ∧ k ≤ 162 ∧ k ≠ 109 := by
  decide +kernel

private theorem whPreLt : ∀ k ∈ sr2lnkrtTuAsTD13PreKeys, k < 170 := by
  decide +kernel

private theorem whURel (c nGc x : ℕ)
    (hx : x ∈ (sr2lnkrtTuAsTDQUSets c nGc).map Prod.fst ++ sr2lnkrtTuAsTDQUKnown c) :
    ∃ k ∈ (sr2lnkrtTuAsTDQUSets 0 0).map Prod.fst ++ sr2lnkrtTuAsTDQUKnown 0, x = c + k := by
  have e : (sr2lnkrtTuAsTDQUSets c nGc).map Prod.fst ++ sr2lnkrtTuAsTDQUKnown c =
      ((sr2lnkrtTuAsTDQUSets 0 0).map Prod.fst ++ sr2lnkrtTuAsTDQUKnown 0).map (fun k => c + k) := by
    simp only [sr2lnkrtTuAsTDQUSets, sr2lnkrtTuAsTDQUKnown, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, Nat.zero_add]
  rw [e] at hx
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
  exact ⟨k, hk, rfl⟩

private theorem whUKeys : ∀ k ∈ (sr2lnkrtTuAsTDQUSets 0 0).map Prod.fst ++ sr2lnkrtTuAsTDQUKnown 0,
    k ≠ 109 ∧ k ≠ 54 ∧ k ≠ 61 ∧ k ≠ 62 := by
  decide +kernel


private theorem whTBnd {c nGc Wc x : ℕ}
    (hx : x ∈ (sr2lnkrtTuAsTDQTSets c nGc Wc).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown c) :
    c + 1 ≤ x ∧ x ≤ c + 162 ∧ x ≠ c + 109 := by
  obtain ⟨k, hk, rfl⟩ := whTRel c nGc Wc x hx
  have := whTKeys k hk
  omega

/-- The IB `nT+1` set and the `ex 54` set (`Wc = Γ.nktW`): `c+109 := nW * Wc` (`c+10` still holds `nW`). -/
def sr2lnkrtTuAsWP1cIBSet (c K3 Wc : ℕ) : List (ℕ × Expr) :=
  [(K3, v (c + 26) +' k 1), (c + 55 + 54, v (c + 10) *' k Wc), (c + 54, sr2lnkrtTuAsASMIIDe c),
   (c + 61, sr2lnkrtTuAsASMIIDe c +' (v (c + 26) +' k 1)), (c + 62, sr2lnkrtTuAsASMIIDe c +' (k 3 *' v (c + 26) +' k 1))]

/-- The IB call locals. -/
def sr2lnkrtTuAsWP1cJsIB (c K3 jPB : ℕ) : List ℕ := [c + 140, K3, c + 25, jPB, c + 140, c + 61, c + 139]

/-- The primed `TDQEx`: slot `ex 54 = nW * Wc`. -/
def sr2lnkrtTuAsWP1cEx (Wc ID : ℕ) (z : Sr2lnkrtTuSz) (N nE EDG CLS nI nP pO : ℕ) (q : Sr2lnkrtTuAsTDQTIn)
    (u : Sr2lnkrtTuAsTDQUIn) (i : ℕ) : ℕ :=
  if i = 54 then z.nW * Wc else if i = 6 then ID + (z.nT + 1) else if i = 7 then ID + (3 * z.nT + 1) else sr2lnkrtTuAsTDQEx N nE EDG CLS nI nP pO q u i

theorem sr2lnkrtTuAsWP1c_ibset {lim : Limits} {P : Program} {d : ℕ} {μ loc : ℕ → ℤ} (c K3 Wc : ℕ) (hK3 : c + 170 ≤ K3)
    (hw : loc (c + 26) + 16 ≤ lim.word) (h0 : 0 ≤ loc (c + 26)) (h16 : (16 : ℤ) ≤ lim.word)
    (m : ℕ) (h10 : loc (c + 10) = (m : ℤ)) (hm : (m : ℤ) + 16 ≤ lim.word) (hWc : (Wc : ℤ) ≤ lim.word)
    (hmW : ((m * Wc : ℕ) : ℤ) ≤ lim.word)
    (A B W : ℤ) (ID : ℕ) (ha : loc (c + 45) = A) (hb : loc (c + 27) = B) (hwW : loc (c + 28) = W)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hW0 : 0 ≤ W) (hID : A + B * W = (ID : ℤ))
    (hbID : (ID : ℤ) + (5 * loc (c + 26) + 2) + 16 ≤ lim.word)
    {Q : State → Prop}
    (hQ : ∀ loc' : ℕ → ℤ, loc' K3 = loc (c + 26) + 1 → loc' (c + 55 + 54) = ((m * Wc : ℕ) : ℤ) →
      loc' (c + 54) = (ID : ℤ) → loc' (c + 61) = (ID : ℤ) + (loc (c + 26) + 1) → loc' (c + 62) = (ID : ℤ) + (3 * loc (c + 26) + 1) →
      (∀ x, x ≠ K3 → x ≠ c + 55 + 54 → x ≠ c + 54 → x ≠ c + 61 → x ≠ c + 62 → loc' x = loc x) → Q ⟨loc', μ⟩) :
    Ends lim P d (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsWP1cIBSet c K3 Wc)) ⟨loc, μ⟩ 160 Q := by
  refine Ends.mono (sr2lnkrtTuAsTD12_sets (P := P) (d := d) (μ := μ) (sr2lnkrtTuAsWP1cIBSet c K3 Wc) loc Q ?_ ?_ ?_ ?_) ?_ fun _ h => h
  · simp [sr2lnkrtTuAsWP1cIBSet]; omega
  · intro p hp x hx
    simp only [sr2lnkrtTuAsWP1cIBSet, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [sr2lnkrtTuAsTDPVars, List.mem_cons, List.not_mem_nil, or_false, List.append_nil, sr2lnkrtTuAsWP1cIBSet,
        sr2lnkrtTuAsASMIIDe, List.map_cons, List.map_nil, List.mem_singleton, List.mem_append, false_or] at hx ⊢
      omega
  · intro p hp
    have hBW : 0 ≤ B * W := mul_nonneg hB0 hW0
    have hID0 : (0 : ℤ) ≤ ID := by positivity
    simp only [sr2lnkrtTuAsWP1cIBSet, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · simp only [Expr.Safe, Expr.val, Op.eval, Limits.Addr, abs_le]
      refine ⟨trivial, ?_, ?_, ?_⟩ <;> push_cast <;> omega
    · simp only [Expr.Safe, Expr.val, Op.eval, Limits.Addr, abs_le, h10]
      have hp : (0 : ℤ) ≤ (m : ℤ) * Wc := by positivity
      push_cast at hmW
      refine ⟨trivial, hWc, ?_, hmW⟩
      linarith
    · simp only [sr2lnkrtTuAsASMIIDe, Expr.Safe, Expr.val, Op.eval, Limits.Addr, abs_le, ha, hb, hwW]
      and_intros <;> first | trivial | (push_cast; linarith)
    · simp only [sr2lnkrtTuAsASMIIDe, Expr.Safe, Expr.val, Op.eval, Limits.Addr, abs_le, ha, hb, hwW]
      and_intros <;> first | trivial | (push_cast; linarith)
    · simp only [sr2lnkrtTuAsASMIIDe, Expr.Safe, Expr.val, Op.eval, Limits.Addr, abs_le, ha, hb, hwW]
      and_intros <;> first | trivial | (push_cast; linarith)
  · intro loc' h1 h2
    refine hQ loc' ?_ ?_ ?_ ?_ ?_ (fun x hx1 hx2 hx3 hx4 hx5 => h2 x (by simp [sr2lnkrtTuAsWP1cIBSet]; omega))
    · have := h1 (K3, v (c + 26) +' k 1) (by simp [sr2lnkrtTuAsWP1cIBSet])
      simpa [Expr.val, Op.eval] using this
    · have := h1 (c + 55 + 54, v (c + 10) *' k Wc) (by simp [sr2lnkrtTuAsWP1cIBSet])
      simpa [Expr.val, Op.eval, h10] using this
    · have := h1 (c + 54, sr2lnkrtTuAsASMIIDe c) (by simp [sr2lnkrtTuAsWP1cIBSet])
      simp only [sr2lnkrtTuAsASMIIDe, Expr.val, Op.eval, ha, hb, hwW] at this
      rw [this]; exact hID
    · have := h1 (c + 61, sr2lnkrtTuAsASMIIDe c +' (v (c + 26) +' k 1)) (by simp [sr2lnkrtTuAsWP1cIBSet])
      simp only [sr2lnkrtTuAsASMIIDe, Expr.val, Op.eval, ha, hb, hwW] at this
      rw [this, hID]; push_cast; ring
    · have := h1 (c + 62, sr2lnkrtTuAsASMIIDe c +' (k 3 *' v (c + 26) +' k 1)) (by simp [sr2lnkrtTuAsWP1cIBSet])
      simp only [sr2lnkrtTuAsASMIIDe, Expr.val, Op.eval, ha, hb, hwW] at this
      rw [this, hID]; push_cast; ring
  · simp [sr2lnkrtTuAsWP1cIBSet, sr2lnkrtTuAsASMIIDe, sr2lnkrtTuAsTDPCost, Expr.cost]

/-- `TD14_call` with the `Meets` only at the actual arguments. -/
theorem sr2lnkrtTuAsWP1c_call {lim : Limits} {P : Program} {d p T T2 : ℕ} {μ : ℕ → ℤ} {R : ℤ → (ℕ → ℤ) → Prop}
    (js : List ℕ) (loc : ℕ → ℤ) (hm : Meets lim P p (d + 1) (js.map loc) μ T R) (hd : d < lim.depth)
    {s : Stmt} {Q : State → Prop}
    (ht : ∀ r μ', R r μ' → Ends lim P d s ⟨Function.update loc 0 r, μ'⟩ T2 Q) :
    Ends lim P d (sr2lnkrtTuAsTDCall p js ;; s) ⟨loc, μ⟩ (js.length + 2 + T + T2) Q := by
  have := sr2lnkrtTuAsGY_cons (js := js) (args := js.map loc) (loc := loc) (μ := μ) (R1 := R) (s := s) (Q := Q)
    rfl hm hd ht
  simpa using this

set_option maxHeartbeats 8000000 in
/-- **Primed `TD15_s2b`**: the IB `nT+1` set, then the IB call (with the `IBArgs` premise), then the second set block. -/
theorem sr2lnkrtTuAsWP1c_s2b {lim : Limits} {P : Program} {d : ℕ} {μ3 loc3 : ℕ → ℤ} (c : ℕ) (hc : 0 < c)
    (u : Sr2lnkrtTuAsTDQUIn) (pIB K3 jPB Wc : ℕ) (hK3 : c + 170 ≤ K3) (Tib : ℕ) (Mt Mu : (ℕ → ℤ) → Prop) (hM : Mt μ3)
    (A n H PB : ℕ) (hv : List ℕ)
    (hIB : ∀ μ3, Mt μ3 → ∀ args : List ℤ, Sr2lnkrtTuAsWP8IBArgs A n H PB hv args →
      Meets lim P pIB (d + 1) args μ3 Tib (fun r μ4 => r = 0 ∧ Mu μ4))
    (hd : d < lim.depth)
    (hw : ((u.rzA + (u.nI * u.nE + 1) : ℕ) : ℤ) ≤ lim.word) (hnG : (u.nGc : ℤ) ≤ lim.word) (hs : u.ibA + u.nT < lim.space)
    (hwa : ((u.ibA + u.nT : ℕ) : ℤ) ≤ lim.word) (hib : u.ibA + u.nT ≤ u.sigA)
    (hMu : ∀ μ4, Mu μ4 → μ4 (u.ibA + u.nT) = u.FiIB)
    (hin : ∀ k ∈ [6, 12, 26, 27, 66, 92, 140], loc3 (c + k) = sr2lnkrtTuAsTDQUVals u k)
    (hwn : loc3 (c + 26) + 16 ≤ lim.word) (hn0 : 0 ≤ loc3 (c + 26)) (h16 : (16 : ℤ) ≤ lim.word)
    (m : ℕ) (h10 : loc3 (c + 10) = (m : ℤ)) (hm : (m : ℤ) + 16 ≤ lim.word) (hWc : (Wc : ℤ) ≤ lim.word)
    (hmW : ((m * Wc : ℕ) : ℤ) ≤ lim.word)
    (Av Bv Wv : ℤ) (ID : ℕ) (ha : loc3 (c + 45) = Av) (hb : loc3 (c + 27) = Bv) (hwW : loc3 (c + 28) = Wv)
    (hA0 : 0 ≤ Av) (hB0 : 0 ≤ Bv) (hW0 : 0 ≤ Wv) (hID : Av + Bv * Wv = (ID : ℤ))
    (hbID : (ID : ℤ) + (5 * loc3 (c + 26) + 2) + 16 ≤ lim.word)
    (hIA : ∀ loc3' : ℕ → ℤ, loc3' K3 = loc3 (c + 26) + 1 → loc3' (c + 61) = (ID : ℤ) + (loc3 (c + 26) + 1) →
      (∀ x, x ≠ K3 → x ≠ c + 55 + 54 → x ≠ c + 54 → x ≠ c + 61 → x ≠ c + 62 → loc3' x = loc3 x) →
      Sr2lnkrtTuAsWP8IBArgs A n H PB hv ((sr2lnkrtTuAsWP1cJsIB c K3 jPB).map loc3'))
    {rest : Stmt} {T2 : ℕ} {Q : State → Prop}
    (ht : ∀ (loc3' loc4 μ4 : ℕ → ℤ), loc3' K3 = loc3 (c + 26) + 1 → loc3' (c + 55 + 54) = ((m * Wc : ℕ) : ℤ) →
      loc3' (c + 54) = (ID : ℤ) → loc3' (c + 61) = (ID : ℤ) + (loc3 (c + 26) + 1) →
      loc3' (c + 62) = (ID : ℤ) + (3 * loc3 (c + 26) + 1) →
      (∀ x, x ≠ K3 → x ≠ c + 55 + 54 → x ≠ c + 54 → x ≠ c + 61 → x ≠ c + 62 → loc3' x = loc3 x) → Mu μ4 →
      (∀ x ∈ (sr2lnkrtTuAsTDQUSets c u.nGc).map Prod.fst ++ sr2lnkrtTuAsTDQUKnown c, loc4 x = sr2lnkrtTuAsTDQUTgt c u x) →
      (∀ x, x ≠ 0 → x ∉ (sr2lnkrtTuAsTDQUSets c u.nGc).map Prod.fst → loc4 x = loc3' x) →
      Ends lim P d rest ⟨loc4, μ4⟩ T2 Q) :
    Ends lim P d (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsWP1cIBSet c K3 Wc) ;;
      (sr2lnkrtTuAsTDCall pIB (sr2lnkrtTuAsWP1cJsIB c K3 jPB) ;; (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTDQUSets c u.nGc) ;; rest)))
      ⟨loc3, μ3⟩ (160 + (((sr2lnkrtTuAsWP1cJsIB c K3 jPB).length + 2 + Tib) + (300 + T2))) Q := by
  refine sr2lnkrtTuAsTD15_seq ?_
  refine sr2lnkrtTuAsWP1c_ibset (d := d) c K3 Wc hK3 hwn hn0 h16 m h10 hm hWc hmW Av Bv Wv ID ha hb hwW hA0 hB0 hW0 hID hbID ?_
  intro loc3' hK hK54 hK54' hK61 hK62 hf
  refine sr2lnkrtTuAsWP1c_call _ loc3' (hIB μ3 hM _ (hIA loc3' hK hK61 hf)) hd ?_
  intro r μ4 ⟨hr, hM4⟩
  have hup : ∀ i, i ≠ 0 → Function.update loc3' 0 r i = loc3' i := fun i hi => Function.update_of_ne hi _ _
  have hm := hMu μ4 hM4
  refine sr2lnkrtTuAsTD15_seq ?_
  refine sr2lnkrtTuAsTD13_second (d := d) c u hw hnG hs hwa hm hib ?_ ?_
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rw [hup _ (by omega), hf _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hin k (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  · intro loc4 h1 h2
    refine ht loc3' loc4 μ4 hK hK54 hK54' hK61 hK62 hf hM4 h1 (fun x hx0 hx => ?_)
    rw [h2 x hx, hup x hx0]


/-- WP1e: the four locals `4, c+19, c+23, c+162` of the loader post `loc` survive to the tail locals `loc'`. -/
def sr2lnkrtTuAsWP1eKeep (c : ℕ) (loc loc' : ℕ → ℤ) : Prop :=
  loc' 4 = loc 4 ∧ loc' (c + 19) = loc (c + 19) ∧ loc' (c + 23) = loc (c + 23) ∧ loc' (c + 162) = loc (c + 162)

set_option maxHeartbeats 16000000 in
/-- Primed `TP13_s3` (`ex 54`); WP1e: `ht` also receives `sr2lnkrtTuAsWP1eKeep c loc0 loc'`. -/
theorem sr2lnkrtTuAsWP1c_s3 {lim : Limits} {P' : Program} {d : ℕ} {μ4 loc0 loc2 loc3 loc4 : ℕ → ℤ}
    {numR' numJ' nPv' : ℕ} (Wc c K2 K3 P numJ nP Scr t Kc nTg nF nB PA PV nE CLS nT EDG N pO B0 : ℕ) (z : Sr2lnkrtTuSz)
    (q : Sr2lnkrtTuAsTDQTIn) (u : Sr2lnkrtTuAsTDQUIn) (hc : 0 < c) (hc4 : 4 < c) (hK2 : c + 170 ≤ K2) (hK3 : c + 170 ≤ K3)
    {jFR jPOOL jPB K PB FR POOL : ℕ} {h : Sr2lnkrtTuHv} {pl : Sr2lnkrtTuTLPl numR' numJ' nPv'}
    (hhdef : h = { sr2lnkrtTuLayHv B0 z P t Kc FR nF nB PV PA (numJ / nP + 1) 2 PA EDG POOL q.numR with
      ex := sr2lnkrtTuAsWP1cEx Wc pl.ID z N nE EDG CLS (nTg / nF) nP pO q u })
    (hz3 : z.nW = 3 * nB) (hz1 : z.nT = nT) (hz8 : z.nI = nTg / nF) (hzg : z.nTg = nTg)
    (hS1 : Sr2lnkrtTuAsTP13S1 c K2 P numJ nP Scr t Kc nTg nF nB PA PV nE CLS nT EDG N pO B0 z loc0 loc2)
    (hlE : loc0 (c + 19) = EDG) (hFRv : loc0 jFR = FR) (hPOv : loc0 jPOOL = POOL) (hPBv : loc0 jPB = PB)
    (hz0 : ∀ i < 64, ((30 ≤ i ∧ i ≤ 36) ∨ (38 ≤ i ∧ i ≤ 40) ∨ 54 ≤ i) → loc0 (c + 55 + i) = 0)
    (hjF : 0 < jFR ∧ (jFR < c ∨ c + 170 ≤ jFR)) (hjO : 0 < jPOOL ∧ (jPOOL < c ∨ c + 170 ≤ jPOOL))
    (hjB : 0 < jPB ∧ (jPB < c ∨ c + 170 ≤ jPB))
    (hjK2 : jFR < K2 ∧ jPOOL < K2 ∧ jPB < K2) (hjK3 : jFR < K3 ∧ jPOOL < K3 ∧ jPB < K3) (hK : c + 170 ≤ K) (hFK : jFR < K) (hOK : jPOOL < K) (hBK : jPB < K)
    (hT : ∀ x ∈ (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown c, x ≠ c + 54 → x ≠ c + 61 → x ≠ c + 62 →
      loc3 x = sr2lnkrtTuAsTDQTTgt c q x)
    (hTf : ∀ x, x ≠ 0 → x ∉ (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc).map Prod.fst → (x < K3 ∨ K3 + 80 ≤ x) → x ≠ c + 55 + 54 →
      x ≠ c + 54 → loc3 x = loc2 x)
    (h109 : loc3 (c + 55 + 54) = ((z.nW * Wc : ℕ) : ℤ)) (hb54 : ((z.nW * Wc : ℕ) : ℤ) + 16 ≤ lim.word)
    (h54 : loc3 (c + 54) = (pl.ID : ℤ)) (h61 : loc3 (c + 61) = (pl.ID : ℤ) + ((nT : ℤ) + 1))
    (h62 : loc3 (c + 62) = (pl.ID : ℤ) + (3 * (nT : ℤ) + 1)) (h54q : loc2 (c + 54) = sr2lnkrtTuAsTDQTTgt c q (c + 54))
    (hCR : pl.CRa = pl.ID + (nT + 1)) (hCJ : pl.CJa = pl.ID + (3 * nT + 1))
    (hbID : (pl.ID : ℤ) + (5 * (nT : ℤ) + 2) + 16 ≤ lim.word)
    (hU : ∀ x ∈ (sr2lnkrtTuAsTDQUSets c u.nGc).map Prod.fst ++ sr2lnkrtTuAsTDQUKnown c, loc4 x = sr2lnkrtTuAsTDQUTgt c u x)
    (hUf : ∀ x, x ≠ 0 → x ∉ (sr2lnkrtTuAsTDQUSets c u.nGc).map Prod.fst → loc4 x = loc3 x)
    (hnG : u.nGc = q.nGc)
    (hTie : Sr2lnkrtTuAsTD12Pre c (sr2lnkrtTuAsASMIIdeal c q u B0 (sr2lnkrtTuLayOW B0) pl.ID pl.CRa pl.CJa) h B0 pl)
    (TUP : ℕ) (hlU : loc0 (c + 23) = TUP) (hlN : loc0 (c + 24) = N)
    (hzI : ∀ x, c + 85 ≤ x → x < c + 170 → (∀ k ∈ [125, 126, 127, 128, 129, 130, 131, 132, 162], x ≠ c + k) → loc0 x = 0)
    (hbA : ∀ i < 19, 0 ≤ (sr2lnkrtTuAsTDPA19 P numJ nP Scr t Kc nTg nF nB PA PV).getD i 0 ∧
      (sr2lnkrtTuAsTDPA19 P numJ nP Scr t Kc nTg nF nB PA PV).getD i 0 + 16 ≤ lim.word)
    (hbX : (EDG : ℤ) + 16 ≤ lim.word ∧ (nE : ℤ) + 16 ≤ lim.word ∧ (CLS : ℤ) + 16 ≤ lim.word ∧ (nT : ℤ) + 16 ≤ lim.word ∧
      (TUP : ℤ) + 16 ≤ lim.word ∧ (N : ℤ) + 16 ≤ lim.word)
    (hbL : ∀ i < 30, 0 ≤ (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 ∧ (sr2lnkrtTuAsTDPLayVals B0 z).getD i 0 + 16 ≤ lim.word)
    (hbEx : ∀ i, i ≠ 13 → i ≠ 14 → i ≠ 16 → i ≠ 17 → ((sr2lnkrtTuAsTDQEx N nE EDG CLS (nTg / nF) nP pO q u i : ℕ) : ℤ) + 16 ≤ lim.word)
    (hbT : ∀ k, k ≠ 126 → k ≠ 128 → k ≠ 129 → k ≠ 69 → k ≠ 71 → k ≠ 72 → 0 ≤ sr2lnkrtTuAsTDQTVals q k ∧ sr2lnkrtTuAsTDQTVals q k + 16 ≤ lim.word)
    (hbU : ∀ k, 0 ≤ sr2lnkrtTuAsTDQUVals u k ∧ sr2lnkrtTuAsTDQUVals u k + 16 ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word)
    (p1 : ((q.nGc * q.nT : ℕ) : ℤ) ≤ lim.word) (p2 : ((8 * q.nT : ℕ) : ℤ) ≤ lim.word)
    (p3 : ((4 * u.FiIB : ℕ) : ℤ) ≤ lim.word) (p4 : ((8 * q.nE : ℕ) : ℤ) ≤ lim.word) (p5 : ((9 * q.nE : ℕ) : ℤ) ≤ lim.word)
    (p6 : ((q.nI * q.nE + 1 : ℕ) : ℤ) ≤ lim.word)
    {tailS : Stmt} {Tt : ℕ} {Q : State → Prop}
    (ht : ∀ loc' : ℕ → ℤ, Sr2lnkrtTuAsTD12Out c jFR jPOOL jPB K PB loc' h z B0 pl → Sr2lnkrtTuAsTD8Hdr c jFR jPOOL loc' h →
      Sr2lnkrtTuAsTD12Pre c loc' h B0 pl → sr2lnkrtTuAsWP1eKeep c loc0 loc' → Ends lim P' d tailS ⟨loc', μ4⟩ Tt Q) :
    Ends lim P' d (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTD12Sets c K) ;; tailS) ⟨loc4, μ4⟩ (1500 + Tt) Q := by
  have hT4 : ∀ x ∈ (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown c, x ≠ c + 54 → x ≠ c + 61 → x ≠ c + 62 →
      loc4 x = sr2lnkrtTuAsTDQTTgt c q x := by
    intro x hx h1 h2 h3
    have hx0 : x ≠ 0 := by
      have := whTBnd hx
      omega
    rw [hUf x hx0 (hnG ▸ sr2lnkrtTuAsTD15_TU_disj c q u.nGc x hx), hT x hx h1 h2 h3]
  have hl : ∀ x, x ≠ 0 → x ≠ c + 54 → (x < c + 60 ∨ c + 161 ≤ x) → (x < K3 ∨ K3 + 80 ≤ x) → loc4 x = loc2 x := by
    intro x hx0 hx54 hx hxK3
    have n1 : x ∉ (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc).map Prod.fst := fun hh => by
      have := sr2lnkrtTuAsTD15_Tdest c q.nGc q.Wc x hh; omega
    have n2 : x ∉ (sr2lnkrtTuAsTDQUSets c u.nGc).map Prod.fst := fun hh => by
      have := sr2lnkrtTuAsTD15_Udest c u.nGc x hh; omega
    rw [hUf x hx0 n2, hTf x hx0 n1 hxK3 (by omega) hx54]
  obtain ⟨hA, h20, h21, h22, hL, hKn, hF⟩ := hS1
  have hU4 := hU
  have h25 : loc4 (c + 25) = (B0 : ℤ) := by
    rw [hl _ (by omega) (by omega) (by omega) (by omega)]
    have := hL 0 (by norm_num)
    rw [Nat.add_zero] at this
    rw [this]; rfl
  have h35 : loc4 (c + 35) = ((sr2lnkrtTuLayOW B0 : ℕ) : ℤ) := by
    rw [hl _ (by omega) (by omega) (by omega) (by omega)]
    have := hL 10 (by norm_num)
    have e : c + 35 = c + 25 + 10 := rfl
    rw [e, this]; rfl
  have n54U : ∀ x, (x = c + 55 + 54 ∨ x = c + 54 ∨ x = c + 61 ∨ x = c + 62) →
      x ∉ (sr2lnkrtTuAsTDQUSets c u.nGc).map Prod.fst := fun x hx hh => by
    have := sr2lnkrtTuAsTD15_Udest c u.nGc _ hh; omega
  have h54' : loc4 (c + 54) = (pl.ID : ℤ) := by rw [hUf _ (by omega) (n54U _ (by omega))]; exact h54
  have h61'' : loc4 (c + 61) = (pl.ID : ℤ) + ((nT : ℤ) + 1) := by rw [hUf _ (by omega) (n54U _ (by omega))]; exact h61
  have h62'' : loc4 (c + 62) = (pl.ID : ℤ) + (3 * (nT : ℤ) + 1) := by rw [hUf _ (by omega) (n54U _ (by omega))]; exact h62
  have hpre := sr2lnkrtTuAsASMI_pre (loc := loc4) hT4 hU4 h25 h35 h54'
    (by rw [h61'', hCR]; push_cast; ring) (by rw [h62'', hCJ]; push_cast; ring) hTie
  have hFR' : ∀ j, 0 < j → (j < c ∨ c + 170 ≤ j) → j < K2 → j < K3 → loc4 j = loc0 j := by
    intro j hj0 hj hj2 hj3
    rw [hl j (by omega) (by omega) (by omega) (by omega), hF j (by omega) (by unfold Sr2lnkrtTuAsTP13Fr; omega) (Or.inl hj2)]
  have n109T : c + 55 + 54 ∉ (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc).map Prod.fst := fun h => by
    have := whTBnd (List.mem_append_left (sr2lnkrtTuAsTDQTKnown c) h); omega
  have n109U : c + 55 + 54 ∉ (sr2lnkrtTuAsTDQUSets c u.nGc).map Prod.fst := fun h => by
    have := sr2lnkrtTuAsTD15_Udest c u.nGc _ h; omega
  have k109T : ∀ x ∈ (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown c, x ≠ c + 55 + 54 := by
    intro x hx
    have := whTBnd hx
    omega
  have k109U : ∀ x ∈ (sr2lnkrtTuAsTDQUSets c u.nGc).map Prod.fst ++ sr2lnkrtTuAsTDQUKnown c,
      x ≠ c + 55 + 54 ∧ x ≠ c + 54 ∧ x ≠ c + 61 ∧ x ≠ c + 62 := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := whURel c u.nGc x hx
    have := whUKeys k hk
    omega
  obtain ⟨loc3v, hl3v⟩ : ∃ f : ℕ → ℤ, f = fun x => if x = c + 55 + 54 ∨ x = c + 54 then loc2 x
      else if x = c + 61 ∨ x = c + 62 then sr2lnkrtTuAsTDQTTgt c q x else loc3 x := ⟨_, rfl⟩
  obtain ⟨loc4v, hl4v⟩ : ∃ f : ℕ → ℤ, f = fun x => if x = c + 55 + 54 ∨ x = c + 54 ∨ x = c + 61 ∨ x = c + 62 then loc3v x
      else loc4 x := ⟨_, rfl⟩
  have e3v : ∀ x, x ≠ c + 55 + 54 → x ≠ c + 54 → x ≠ c + 61 → x ≠ c + 62 → loc3v x = loc3 x := fun x h1 h2 h3 h4 => by
    rw [hl3v]; dsimp only; rw [if_neg (by omega), if_neg (by omega)]
  have e4v : ∀ x, x ≠ c + 55 + 54 → x ≠ c + 54 → x ≠ c + 61 → x ≠ c + 62 → loc4v x = loc4 x := fun x h1 h2 h3 h4 => by
    rw [hl4v]; dsimp only; rw [if_neg (by omega)]
  have e3v' : loc3v (c + 55 + 54) = loc2 (c + 55 + 54) := by rw [hl3v]; dsimp only; rw [if_pos (by omega)]
  have e3v54 : loc3v (c + 54) = loc2 (c + 54) := by rw [hl3v]; dsimp only; rw [if_pos (by omega)]
  have e3v61 : loc3v (c + 61) = sr2lnkrtTuAsTDQTTgt c q (c + 61) := by
    rw [hl3v]; dsimp only; rw [if_neg (by omega), if_pos (by omega)]
  have e3v62 : loc3v (c + 62) = sr2lnkrtTuAsTDQTTgt c q (c + 62) := by
    rw [hl3v]; dsimp only; rw [if_neg (by omega), if_pos (by omega)]
  have hTv : ∀ x ∈ (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown c, loc3v x = sr2lnkrtTuAsTDQTTgt c q x :=
    fun x hx => by
      by_cases hx54 : x = c + 54
      · subst hx54; rw [e3v54, h54q]
      by_cases hx61 : x = c + 61
      · subst hx61; exact e3v61
      by_cases hx62 : x = c + 62
      · subst hx62; exact e3v62
      rw [e3v x (k109T x hx) hx54 hx61 hx62]; exact hT x hx hx54 hx61 hx62
  have hTfv : ∀ x, x ≠ 0 → x ∉ (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc).map Prod.fst → (x < K3 ∨ K3 + 80 ≤ x) → loc3v x = loc2 x := by
    intro x h0 hn hw
    by_cases hx : x = c + 55 + 54
    · subst hx; exact e3v'
    by_cases hx54 : x = c + 54
    · subst hx54; exact e3v54
    have hx61 : x ≠ c + 61 := fun h => hn (by subst h; simp [sr2lnkrtTuAsTDQTSets])
    have hx62 : x ≠ c + 62 := fun h => hn (by subst h; simp [sr2lnkrtTuAsTDQTSets])
    rw [e3v x hx hx54 hx61 hx62]; exact hTf x h0 hn hw hx hx54
  have hUv : ∀ x ∈ (sr2lnkrtTuAsTDQUSets c u.nGc).map Prod.fst ++ sr2lnkrtTuAsTDQUKnown c, loc4v x = sr2lnkrtTuAsTDQUTgt c u x :=
    fun x hx => by
      obtain ⟨g1, g2, g3, g4⟩ := k109U x hx
      rw [e4v x g1 g2 g3 g4]; exact hU x hx
  have hUfv : ∀ x, x ≠ 0 → x ∉ (sr2lnkrtTuAsTDQUSets c u.nGc).map Prod.fst → loc4v x = loc3v x := by
    intro x h0 hn
    by_cases hs : x = c + 55 + 54 ∨ x = c + 54 ∨ x = c + 61 ∨ x = c + 62
    · rw [hl4v]; dsimp only; rw [if_pos hs]
    · push_neg at hs
      rw [e4v x hs.1 hs.2.1 hs.2.2.1 hs.2.2.2, e3v x hs.1 hs.2.1 hs.2.2.1 hs.2.2.2]; exact hUf x h0 hn
  have hslots : ∀ i < 64, loc4 (c + 55 + i) = ((sr2lnkrtTuAsWP1cEx Wc pl.ID z N nE EDG CLS (nTg / nF) nP pO q u i : ℕ) : ℤ) := by
    intro i hi
    by_cases h54i : i = 54
    · subst h54i
      simp only [sr2lnkrtTuAsWP1cEx, if_true]
      rw [hUf _ (by omega) n109U]; exact h109
    by_cases h6 : i = 6
    · subst h6
      have hex : sr2lnkrtTuAsWP1cEx Wc pl.ID z N nE EDG CLS (nTg / nF) nP pO q u 6 = pl.ID + (z.nT + 1) := by
        simp [↓reduceIteLit, sr2lnkrtTuAsWP1cEx]
      have e : c + 55 + 6 = c + 61 := rfl
      rw [hex, e, h61'', hz1]; push_cast; ring
    by_cases h7 : i = 7
    · subst h7
      have hex : sr2lnkrtTuAsWP1cEx Wc pl.ID z N nE EDG CLS (nTg / nF) nP pO q u 7 = pl.ID + (3 * z.nT + 1) := by
        simp [↓reduceIteLit, sr2lnkrtTuAsWP1cEx]
      have e : c + 55 + 7 = c + 62 := rfl
      rw [hex, e, h62'', hz1]; push_cast; ring
    · have := sr2lnkrtTuAsTP13_slots c q u loc2 loc3v loc4v N nE EDG CLS (nTg / nF) nP pO K3 hK3 hKn
        (fun i hi hz => by rw [hF _ (by omega) (by unfold Sr2lnkrtTuAsTP13Fr; omega) (Or.inl (by omega))]; exact hz0 i hi hz)
        hTv hTfv hUv hUfv hc i hi
      rw [e4v _ (by omega) (by omega) (by omega) (by omega)] at this
      rw [this]; simp only [sr2lnkrtTuAsWP1cEx, if_neg h54i, if_neg h6, if_neg h7]
  obtain ⟨loc4h, hl4h⟩ : ∃ f : ℕ → ℤ, f = Function.update loc4 (c + 54) ((sr2lnkrtTuAsTDPLayVals B0 z).getD 29 0) := ⟨_, rfl⟩
  have e4h : ∀ x, x ≠ c + 54 → loc4h x = loc4 x := fun x hx => by rw [hl4h, Function.update_of_ne hx]
  have hhdr0 := sr2lnkrtTuAsTD9_hdr c jFR jPOOL loc4h B0 z P numJ nP Scr t Kc nTg nF nB PA PV FR POOL q.numR EDG
    (sr2lnkrtTuAsWP1cEx Wc pl.ID z N nE EDG CLS (nTg / nF) nP pO q u) hz3 hz8 hzg
    (fun i hi => by rw [e4h _ (by omega), hl _ (by omega) (by omega) (by omega) (by omega)]; exact hA i hi)
    (fun i hi => by
      by_cases h29 : i = 29
      · subst h29; rw [hl4h]; exact Function.update_self ..
      · rw [e4h _ (by omega), hl _ (by omega) (by omega) (by omega) (by omega)]; exact hL i hi)
    (fun i hi => by rw [e4h _ (by omega)]; exact hslots i hi)
    (by rw [e4h _ (by omega), hFR' jFR hjF.1 hjF.2 hjK2.1 hjK3.1]; exact hFRv)
    (by rw [e4h _ (by omega), hFR' jPOOL hjO.1 hjO.2 hjK2.2.1 hjK3.2.1]; exact hPOv)
    (by rw [e4h _ (by omega), hT4 (c + 125) (by simp [sr2lnkrtTuAsTDQTKnown]) (by omega) (by omega) (by omega), sr2lnkrtTuAsTDQT_key]; simp [↓reduceIteLit, sr2lnkrtTuAsTDQTVals])
    (by rw [e4h _ (by omega), hl _ (by omega) (by omega) (by omega) (by omega), hF _ (by omega) (by unfold Sr2lnkrtTuAsTP13Fr; omega) (Or.inl (by omega))]; exact hlE)
  rw [← hhdef] at hhdr0
  have hhdr := sr2lnkrtTuAsASMI_hdr (by omega) (by omega) hhdr0 (fun x hx => (e4h x hx).symm)

  have hT4v : ∀ x ∈ (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown c, loc4v x = sr2lnkrtTuAsTDQTTgt c q x := by
    intro x hx
    have hx0 : x ≠ 0 := by
      have := whTBnd hx
      omega
    rw [hUfv x hx0 (hnG ▸ sr2lnkrtTuAsTD15_TU_disj c q u.nGc x hx), hTv x hx]
  have vT : ∀ k, c + k ∈ (sr2lnkrtTuAsTDQTSets c q.nGc q.Wc).map Prod.fst ++ sr2lnkrtTuAsTDQTKnown c →
      k ≠ 54 → k ≠ 61 → k ≠ 62 → loc4 (c + k) = sr2lnkrtTuAsTDQTVals q k := fun k hk h1 h2 h3 => by
    rw [hT4 _ hk (by omega) (by omega) (by omega), sr2lnkrtTuAsTDQT_key]
  have v60 := vT 60 (by simp [sr2lnkrtTuAsTDQTSets]) (by omega) (by omega) (by omega)
  have v26 := vT 26 (by simp [sr2lnkrtTuAsTDQTKnown]) (by omega) (by omega) (by omega)
  have v27 := vT 27 (by simp [sr2lnkrtTuAsTDQTKnown]) (by omega) (by omega) (by omega)
  have v12 := vT 12 (by simp [sr2lnkrtTuAsTDQTKnown]) (by omega) (by omega) (by omega)
  have v1 := vT 1 (by simp [sr2lnkrtTuAsTDQTKnown, sr2lnkrtTuAsTDQTSets]) (by omega) (by omega) (by omega)
  have v125 := vT 125 (by simp [sr2lnkrtTuAsTDQTKnown, sr2lnkrtTuAsTDQTSets]) (by omega) (by omega) (by omega)
  have v137 := vT 137 (by simp [sr2lnkrtTuAsTDQTKnown, sr2lnkrtTuAsTDQTSets]) (by omega) (by omega) (by omega)
  have v151 : loc4 (c + 151) = u.FiIB := by
    rw [hU _ (by simp [sr2lnkrtTuAsTDQUSets]), sr2lnkrtTuAsTDQU_key]; simp [↓reduceIteLit, sr2lnkrtTuAsTDQUVals]
  have hsrc : Sr2lnkrtTuAsASMWSrc c loc4 lim.word := by
    intro j hj
    simp only [sr2lnkrtTuAsASMWJ, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [v1]; exact hbT 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [v12]; exact hbT 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [v26]; exact hbT 26 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [v27]; exact hbT 27 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [v60]; exact hbT 60 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [v125]; exact hbT 125 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [v137]; exact hbT 137 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [v151]; exact hbU 151
  simp only [↓reduceIteLit, sr2lnkrtTuAsTDQTVals] at v60 v26 v27 v12
  norm_num at v60 v26 v27 v12
  refine Ends.mono (T := 1500 + Tt) ?_ le_rfl fun _ h => h
  refine sr2lnkrtTuAsTD15_seq ?_
  refine sr2lnkrtTuAsASMW_td12_meets (c := c) (K := K) (jFR := jFR) (jPOOL := jPOOL) (jPB := jPB) (PB := PB) (h := h) (z := z)
    (B0 := B0) (pl := pl) (by omega) (by omega) (by omega) (by omega) hK hFK hOK hBK hhdr
    (by rw [hhdef]; rfl) (by rw [hFR' jPB hjB.1 hjB.2 hjK2.2.2 hjK3.2.2]; exact hPBv) hpre hsrc hw16 (by rw [v60, v26]; exact_mod_cast p1) (by rw [v26]; exact_mod_cast p2) (by rw [v151]; exact_mod_cast p3) (by rw [v27]; exact_mod_cast p4) (by rw [v27]; exact_mod_cast p5) (by rw [v12, v27]; exact_mod_cast p6) (fun σ' => Ends lim P' d tailS σ' Tt Q) ?_
  intro loc' hOut hHdr hfr
  refine ht loc' hOut hHdr ?_ ?_
  · refine sr2lnkrtTuAsTD13_preCongr (fun k hk => ?_) hpre
    rw [hfr (c + k) (Or.inl (by have := whPreLt k hk; omega))]
  · have key : ∀ x, x ≠ 0 → x < c + 170 → (x < c ∨ x = c + 19 ∨ (c + 23 ≤ x ∧ x < c + 25) ∨ c + 85 ≤ x) →
        (x < c + 60 ∨ c + 161 ≤ x) → loc' x = loc0 x := by
      intro x hx0 hx1 hx2 hx3
      rw [hfr x (Or.inl (by omega)), hl x hx0 (by omega) hx3 (Or.inl (by omega)),
        hF x hx0 (by unfold Sr2lnkrtTuAsTP13Fr; omega) (Or.inl (by omega))]
    exact ⟨key 4 (by omega) (by omega) (Or.inl hc4) (Or.inl (by omega)),
      key _ (by omega) (by omega) (Or.inr (Or.inl rfl)) (Or.inl (by omega)),
      key _ (by omega) (by omega) (Or.inr (Or.inr (Or.inl ⟨le_rfl, by omega⟩))) (Or.inl (by omega)),
      key _ (by omega) (by omega) (Or.inr (Or.inr (Or.inr (by omega)))) (Or.inr (by omega))⟩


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
# Nested kind RAM, wTups tail: the final tail time bound (`ModSr2LayNestedKindRamTuAsTW2b`)

Prefix `sr2lnkrtTuAsTW`. Agent TW2.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {numR numJ nPv : ℕ}

theorem sr2lnkrtTuAsTW_fin {w n m q Z Q : ℕ} (h : w ≤ (n * (m + 1) + 1) * q) (hn : n * (m + 1) ≤ Z) (hq : q ≤ Q) :
    w ≤ (Z + 1) * Q :=
  h.trans (Nat.mul_le_mul (by omega) hq)

/-- SIG: `nG nT (N + 1)` elements (`N` = the position count), mask time `SgMT2 Q tT tE tP`. -/
theorem sr2lnkrtTuAsTW_rsig (PB : ℕ) (h : Sr2lnkrtTuHv) (B0 : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) {B : ℕ}
    (hn : pl.sig.nG * h.nT ≤ B) (hm : h.nT ≤ B) :
    sr2lnkrtTuAsTWw PB (sr2lnkrtTuAsTLRsig h B0 pl) ≤
      (pl.sig.nG * h.nT * (pl.sig.N + 1) + 1) *
        (sr2lnkrtTuAsTWQb B + sr2lnkrtTuTlSgMT2 pl.sig.Q pl.sig.tT pl.sig.tE pl.sig.tP + 10600) := by
  rw [sr2lnkrtTuAsTWw_eq]
  simp only [sr2lnkrtTuAsTLRsig, sr2lnkrtTuHvL_len]
  rw [sr2lnkrtTuAsTW_layK]
  set S := sr2lnkrtTuTlSgMT2 pl.sig.Q pl.sig.tT pl.sig.tE pl.sig.tP
  set N := pl.sig.N
  refine sr2lnkrtTuAsTW_kt_le (m := N) (q1 := sr2lnkrtTuAsTWQb B + S + 9400) ?_ (by omega)
  refine le_trans (sr2lnkrtTuAsTW_bqT_le hn hm) ?_
  unfold sr2lnkrtTuNxCtT
  have e : (sr2lnkrtTuAsTWQb B + S + 9400) * (N + 1) =
      sr2lnkrtTuAsTWQb B * (N + 1) + S * (N + 1) + 9400 * (N + 1) := by ring
  have e2 : N * (S + 120) = N * S + 120 * N := by ring
  nlinarith [Nat.zero_le N, Nat.zero_le (N * S), Nat.zero_le (sr2lnkrtTuAsTWQb B * N)]

set_option maxHeartbeats 16000000 in
/-- **The closed-form tail time.** Every stage `s` of the two lists costs `≤ (Z + 1) * Q`; the whole tail is at most
`40 * ((Z + 1) * Q) + Tfin`. Hypotheses: the size bounds `B` of all long-division / block-count arguments, the count bounds `Z`
(`hZ*`), the envelope `Q` (`hQ`), and the edge row times `tb ≤ (Ne + 1) * qe` (EGL/ERW/ENM/ECL). -/
theorem sr2lnkrtTuAsTW_tmt_le (PB : ℕ) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz) (B0 : ℕ)
    (pl : Sr2lnkrtTuTLPl numR numJ nPv) (Tfin : ℕ) {B Z Q Ne qe : ℕ}
    (hz : h.nT = z.nT)
    -- sizes of the arguments
    (hB1 : 1 ≤ B) (hnT : h.nT ≤ B) (hnl : pl.nlNb ≤ B)
    (hei : pl.ei.nb ≤ B) (hed : pl.ed.nb ≤ B) (hph : pl.ph.nb ≤ B) (hlo : pl.lo.nb ≤ B) (hlv : pl.lv'.nb ≤ B)
    (hox : pl.ox.nb ≤ B) (hst : pl.st.nb ≤ B) (hsig : pl.sig.nG * h.nT ≤ B) (htt : pl.tt.nb ≤ B)
    (hitm : 4 * sr2lnkrtTuFiIB pl.lab h.nT + 4 ≤ B + 1) (hnE : 9 * pl.nE + 8 ≤ B)
    (hitmk : pl.itm.hv.length ≤ 100) (hdSr : pl.hdSrL.length ≤ 37)
    -- counts
    (hZ2 : 2 ≤ Z) (hZE : pl.nE + 1 ≤ Z) (hZT : h.nT ≤ Z) (hZI1 : pl.psEI.c ≤ Z) (hZI2 : pl.psPH.c ≤ Z)
    (hZI3 : pl.psLO.c ≤ Z) (hZI4 : pl.psLV.c ≤ Z) (hZox : (pl.ox.nJ + 1) * 1 ≤ Z)
    (hZst : (pl.st.nJ + 1) * pl.psST.c ≤ Z) (hZsig : pl.sig.nG * h.nT * (pl.sig.N + 1) ≤ Z)
    (hZtt : 8 * h.nT ≤ Z) (hZitm : 4 * sr2lnkrtTuFiIB pl.lab h.nT ≤ Z) (hZed : pl.nE * (Ne + 1) ≤ Z)
    (hZsr : 8 * pl.nE ≤ Z) (hZet : 9 * pl.nE ≤ Z) (hZrz : pl.nLm * pl.nE + 1 ≤ Z) (hZhd : 100 ≤ Z)
    -- envelope
    (hQ : 2 * sr2lnkrtTuAsTWQb B + sr2lnkrtTuTlSgMT2 pl.sig.Q pl.sig.tT pl.sig.tE pl.sig.tP + qe + 20000 +
      4500 * (Nat.log 2 B + 1) ≤ Q)
    -- edge row times
    (hEg : pl.eg.tb ≤ (Ne + 1) * qe) (hEr : pl.er.tb ≤ (Ne + 1) * qe) (hEn : pl.en.tb ≤ (Ne + 1) * qe)
    (hEc : pl.ec.tb ≤ (Ne + 1) * qe) :
    sr2lnkrtTuAsTMT PB h z B0 pl Tfin ≤ 40 * ((Z + 1) * Q) + Tfin := by
  have hlog : Nat.log 2 pl.nE ≤ Nat.log 2 B := Nat.log_mono_right (by linarith)
  have hQb : sr2lnkrtTuAsTWQb B ≤ Q := by linarith
  have hQ3 : 3400 ≤ Q := by linarith
  have hW1 : ∀ n m q w, w ≤ (n * (m + 1) + 1) * q → n * (m + 1) ≤ Z → q ≤ Q → w ≤ (Z + 1) * Q :=
    fun n m q w h1 h2 h3 => sr2lnkrtTuAsTW_fin h1 h2 h3
  have hL1 : ∀ s ∈ sr2lnkrtTuTLL1 h z B0 pl, sr2lnkrtTuAsTWw PB s ≤ (Z + 1) * Q := by
    intro s hs
    simp only [sr2lnkrtTuTLL1, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_rps PB h B0 _ 2) (by linarith) (by linarith)
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_rps PB h B0 _ 2) (by linarith) (by linarith)
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_rps PB h B0 _ 2) (by linarith) (by linarith)
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_rps PB h B0 _ 2) (by linarith) (by linarith)
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_rps PB h B0 _ 2) (by linarith) (by linarith)
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_rps PB h B0 _ 2) (by linarith) (by linarith)
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_rps PB h B0 _ (pl.nE + 1)) (by linarith) (by linarith)
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_rnl PB h B0 pl hnl hnT) (by linarith) (by linarith)
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_rpk PB z B0 _ _ _ _ _ _) (by linarith) (by linarith)
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_rpk PB z B0 _ _ _ _ _ _) (by linarith) (by linarith)
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_rcp PB h B0 pl.ei _ _ hei hB1) (by linarith) (by linarith)
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_rcp PB h B0 pl.ed _ _ hed hB1) (by linarith) (by linarith)
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_rst PB h B0 pl.ox _ _ hox hB1) (by linarith) (by linarith)
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_rst PB h B0 pl.st _ _ hst hB1) (by linarith) (by linarith)
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_rcz PB h B0 pl.ph _ _ hph hB1) (by linarith) (by linarith)
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_rcz PB h B0 pl.lo _ _ hlo hB1) (by linarith) (by linarith)
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_rcz PB h B0 pl.lv' _ _ hlv hB1) (by linarith) (by linarith)
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_rsig PB h B0 pl hsig hnT) (by linarith) (by linarith)
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_rtt PB h B0 pl htt hnT) (by linarith) (by linarith)
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_ritm PB h B0 pl hitm hnT hitmk) (by linarith) (by linarith)
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_red PB h B0 pl.eg _ _ Ne qe (B := B) (by linarith) hEg) (by linarith) (by linarith)
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_red PB h B0 pl.er _ _ Ne qe (B := B) (by linarith) hEr) (by linarith) (by linarith)
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_red PB h B0 pl.en _ _ Ne qe (B := B) (by linarith) hEn) (by linarith) (by linarith)
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_red PB h B0 pl.ec _ _ Ne qe (B := B) (by linarith) hEc) (by linarith) (by linarith)
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_rhd PB B0 _ _ _ hdSr) (by linarith) (by linarith)
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_rsr PB pl (B := B) (by linarith) (by linarith)) (by linarith) (by linarith)
  have hL2 : ∀ s ∈ sr2lnkrtTuTLL2 B0 pl, sr2lnkrtTuAsTWw PB s ≤ (Z + 1) * Q := by
    intro s hs
    simp only [sr2lnkrtTuTLL2, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_rhd PB B0 _ _ _ (by simp [sr2lnkrtTuAsTLHdEt])) (by simp [sr2lnkrtTuAsTLHdEt]; linarith) (by linarith)
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_ret PB B0 pl (B := B) (by linarith) (by linarith)) (by linarith) (by linarith)
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_rhd PB B0 _ _ _ (by simp [sr2lnkrtTuAsTLHdGs])) (by simp [sr2lnkrtTuAsTLHdGs]; linarith) (by linarith)
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_rgs PB pl) (by linarith) (by linarith)
    · exact hW1 _ _ _ _ (sr2lnkrtTuAsTW_rrz PB B0 _ _ _) (by linarith) (by linarith)
  have e2 := sr2lnkrtTuAsTLT_le_sum PB ((sr2lake3sStArgs pl.rz.A pl.nE pl.hdGs.A PB []).length + 2 + sr2lnkrtTuXsT pl.nE 800 + Tfin)
    ((Z + 1) * Q) (sr2lnkrtTuTLL2 B0 pl) hL2
  have hsort : 500 * ((pl.nE + 1) * (Nat.log 2 pl.nE + 1) * (8 + 1)) ≤ (Z + 1) * Q := by
    have : (pl.nE + 1) * (4500 * (Nat.log 2 pl.nE + 1)) ≤ (Z + 1) * Q :=
      Nat.mul_le_mul (by linarith) (by linarith)
    nlinarith
  have hxs : (sr2lake3sStArgs pl.rz.A pl.nE pl.hdGs.A PB []).length + 2 + sr2lnkrtTuXsT pl.nE 800 ≤ (Z + 1) * Q := by
    unfold sr2lnkrtTuXsT sr2lnkrtTuSvT sr2lake3sStArgs
    have : (pl.nE + 1) * 1720 ≤ (Z + 1) * Q := Nat.mul_le_mul (by linarith) (by linarith)
    simp only [List.length_append, List.length_cons, List.length_nil, List.map_nil]
    nlinarith
  have hL1len : (sr2lnkrtTuTLL1 h z B0 pl).length ≤ 26 := by simp [sr2lnkrtTuTLL1]
  have hL2len : (sr2lnkrtTuTLL2 B0 pl).length = 5 := by simp [sr2lnkrtTuTLL2]
  unfold sr2lnkrtTuAsTMT
  refine le_trans (sr2lnkrtTuAsTLT_le_sum PB _ ((Z + 1) * Q) (sr2lnkrtTuTLL1 h z B0 pl) hL1) ?_
  simp only [List.length_cons, List.length_nil, List.map_nil] at e2 ⊢
  nlinarith [Nat.mul_le_mul_right ((Z + 1) * Q) hL1len, Nat.zero_le Tfin]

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


namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsTT_ktZ {K' K n tq q1 q Z Q : ℕ} (hq : tq ≤ q1) (hqq : q1 + 100 + 10 * K + K' ≤ q)
    (hn : n ≤ Z) (hQ : q ≤ Q) : K' + 6 + sr2lnkrtTuKT K n tq ≤ (Z + 1) * Q := by
  have := sr2lnkrtTuAsTW_kt_le (m := 0) (q1 := q1) (K' := K') (K := K) (n := n) (tq := tq) (q := q) (by omega) hqq
  exact this.trans (Nat.mul_le_mul (by omega) hQ)

theorem sr2lnkrtTuAsTT_xfZ {K' n tq q1 q Z Q : ℕ} (hq : tq ≤ q1) (hqq : q1 + 100 + K' ≤ q)
    (hn : n ≤ Z) (hQ : q ≤ Q) : K' + 6 + sr2lnkrtTuXfT n tq ≤ (Z + 1) * Q := by
  have := sr2lnkrtTuAsTW_xf_le (m := 0) (q1 := q1) (K' := K') (n := n) (tq := tq) (q := q) (by omega) hqq
  exact this.trans (Nat.mul_le_mul (by omega) hQ)

theorem sr2lnkrtTuAsTT_bqZ {K' K n nb m t B tm Z Q : ℕ} (hnb : nb ≤ B) (hm : m ≤ B) (ht : t ≤ tm)
    (hn : n ≤ Z) (hQ : sr2lnkrtTuAsTWQb B + tm + 80 * K + 300 + 100 + 10 * K + K' ≤ Q) :
    K' + 6 + sr2lnkrtTuKT K n (sr2lnkrtTuBqT K nb m t) ≤ (Z + 1) * Q := by
  have hb := sr2lnkrtTuAsTW_bqT_le (K := K) (t := t) hnb hm
  exact sr2lnkrtTuAsTT_ktZ (q1 := sr2lnkrtTuAsTWQb B + tm + 80 * K + 300) (q := sr2lnkrtTuAsTWQb B + tm + 80 * K + 300 + 100 + 10 * K + K')
    (by omega) (by omega) hn hQ


section stages

variable (B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (PB : ℕ) {Z Q : ℕ}

theorem sr2lnkrtTuAsTT_fId (p : ℕ) (hn : z.nT + 1 ≤ Z) (hQ : 9300 ≤ Q) :
    sr2lnkrtTuAsTWw PB (sr2lnkrtTuAsTLFsId B0 z h p) ≤ (Z + 1) * Q := by
  rw [sr2lnkrtTuAsTWw_eq]
  simp only [sr2lnkrtTuAsTLFsId, sr2lnkrtTuHvL_len, sr2lnkrtTuAsTW_layK]
  exact sr2lnkrtTuAsTT_ktZ (q1 := 15 + 80 * 99) (q := 9300) (by omega) (by omega) hn hQ

theorem sr2lnkrtTuAsTT_fOnes (p : ℕ) (hn : z.nT + 1 ≤ Z) (hQ : 9300 ≤ Q) :
    sr2lnkrtTuAsTWw PB (sr2lnkrtTuAsTLFsOnes B0 z h p) ≤ (Z + 1) * Q := by
  rw [sr2lnkrtTuAsTWw_eq]
  simp only [sr2lnkrtTuAsTLFsOnes, sr2lnkrtTuHvL_len, sr2lnkrtTuAsTW_layK]
  exact sr2lnkrtTuAsTT_ktZ (q1 := 10 + 80 * 99) (q := 9300) (by omega) (by omega) hn hQ

theorem sr2lnkrtTuAsTT_fCol (p A : ℕ) (val : ℕ → ℕ) (tq : ℕ) (hn : z.nT ≤ Z) (hQ : tq + 9200 ≤ Q) :
    sr2lnkrtTuAsTWw PB (sr2lnkrtTuAsTLFsCol B0 z h p A val tq) ≤ (Z + 1) * Q := by
  rw [sr2lnkrtTuAsTWw_eq]
  simp only [sr2lnkrtTuAsTLFsCol, sr2lnkrtTuHvL_len, sr2lnkrtTuAsTW_layK]
  exact sr2lnkrtTuAsTT_ktZ (q1 := tq + 80 * 99) (q := tq + 9200) (by omega) (by omega) hn hQ

theorem sr2lnkrtTuAsTT_fCd (p : ℕ) (qf : ℕ → ℕ) (hn : z.nT ≤ Z) (hQ : 9800 ≤ Q) :
    sr2lnkrtTuAsTWw PB (sr2lnkrtTuAsTLFsCd B0 z h p qf) ≤ (Z + 1) * Q := by
  rw [sr2lnkrtTuAsTWw_eq]
  simp only [sr2lnkrtTuAsTLFsCd, sr2lnkrtTuHvL_len, sr2lnkrtTuAsTW_layK]
  exact sr2lnkrtTuAsTT_ktZ (q1 := (20 + 15 + 15 + 20 + 15 + 600) + 80 * 99) (q := 9800) (by omega) (by omega) hn hQ

theorem sr2lnkrtTuAsTT_fSix (p A : ℕ) (val : ℕ → ℕ) (tb B : ℕ) (hnT : h.nT = z.nT) (hB : z.nT ≤ B)
    (hn : z.nT ≤ Z) (hQ : sr2lnkrtTuAsTWQb B + tb + 11000 ≤ Q) :
    sr2lnkrtTuAsTWw PB (sr2lnkrtTuAsTLFsSix B0 z h p A val tb) ≤ (Z + 1) * Q := by
  rw [sr2lnkrtTuAsTWw_eq]
  simp only [sr2lnkrtTuAsTLFsSix, sr2lnkrtTuHvL_len, sr2lnkrtTuAsTW_layK]
  refine sr2lnkrtTuAsTT_bqZ (K := 99) (K' := 99) (B := B) (Q := Q) (tm := tb + 870) hB hB ?_ hn ?_
  · omega
  · linarith

theorem sr2lnkrtTuAsTT_fPk (p A X Y : ℕ) (xs ys : ℕ → ℕ) (hn : z.nT + 1 ≤ Z) (hQ : 700 ≤ Q) :
    sr2lnkrtTuAsTWw PB (sr2lnkrtTuAsTLFsPk B0 z p A X Y xs ys) ≤ (Z + 1) * Q := by
  rw [sr2lnkrtTuAsTWw_eq]
  simp only [sr2lnkrtTuAsTLFsPk, List.length_cons, List.length_nil]
  have := sr2lnkrtTuAsTT_xfZ (K' := 53) (n := z.nT + 1) (tq := 500) (q1 := 500) (q := 700) (Z := Z) (Q := Q) (by omega) (by omega) hn hQ
  omega

theorem sr2lnkrtTuAsTT_fDwe (p : ℕ) (val : ℕ → ℕ) (tDw : ℕ) (hn : z.nE * z.nW ≤ Z) (hQ : tDw + 9200 ≤ Q) :
    sr2lnkrtTuAsTWw PB (sr2lnkrtTuAsTLFsDwe B0 z h p val tDw) ≤ (Z + 1) * Q := by
  rw [sr2lnkrtTuAsTWw_eq]
  simp only [sr2lnkrtTuAsTLFsDwe, sr2lnkrtTuHvL_len, sr2lnkrtTuAsTW_layK]
  exact sr2lnkrtTuAsTT_ktZ (q1 := tDw + 80 * 99) (q := tDw + 9200) (by omega) (by omega) hn hQ

theorem sr2lnkrtTuAsTT_fWb (p : ℕ) (cr : ℕ → ℕ) (wV : ℕ → ℕ → ℕ → ℕ) (nb tWb B : ℕ) (hnT : h.nT = z.nT)
    (hB : z.nT ≤ B) (hnb : nb ≤ B) (hn : z.nW * z.totW ≤ Z) (hQ : sr2lnkrtTuAsTWQb B + tWb + 11000 ≤ Q) :
    sr2lnkrtTuAsTWw PB (sr2lnkrtTuAsTLFsWb B0 z h p cr wV nb tWb) ≤ (Z + 1) * Q := by
  rw [sr2lnkrtTuAsTWw_eq]
  simp only [sr2lnkrtTuAsTLFsWb, sr2lnkrtTuHvL_len, sr2lnkrtTuAsTW_layK]
  refine sr2lnkrtTuAsTT_bqZ (K := 99) (K' := 99) (B := B) (Q := Q) (tm := tWb + 870) hnb (hnT ▸ hB) ?_ hn ?_
  · omega
  · linarith

theorem sr2lnkrtTuAsTT_fNb (p : ℕ) (cn : ℕ → ℕ) (nV : ℕ → ℕ → ℕ → ℕ) (nb tNb B : ℕ) (hnT : h.nT = z.nT)
    (hB : z.nT ≤ B) (hnb : nb ≤ B) (hn : z.nW * z.totN ≤ Z) (hQ : sr2lnkrtTuAsTWQb B + tNb + 11000 ≤ Q) :
    sr2lnkrtTuAsTWw PB (sr2lnkrtTuAsTLFsNb B0 z h p cn nV nb tNb) ≤ (Z + 1) * Q := by
  rw [sr2lnkrtTuAsTWw_eq]
  simp only [sr2lnkrtTuAsTLFsNb, sr2lnkrtTuHvL_len, sr2lnkrtTuAsTW_layK]
  refine sr2lnkrtTuAsTT_bqZ (K := 99) (K' := 99) (B := B) (Q := Q) (tm := tNb + 870) hnb (hnT ▸ hB) ?_ hn ?_
  · omega
  · linarith

theorem sr2lnkrtTuAsTT_fMkx (p : ℕ) (mkX : ℕ → ℕ → ℕ) (tMkx : ℕ) (hn : z.nMK ≤ Z) (hQ : tMkx + 9200 ≤ Q) :
    sr2lnkrtTuAsTWw PB (sr2lnkrtTuAsTLFsMkx B0 z h p mkX tMkx) ≤ (Z + 1) * Q := by
  rw [sr2lnkrtTuAsTWw_eq]
  simp only [sr2lnkrtTuAsTLFsMkx, sr2lnkrtTuHvL_len, sr2lnkrtTuAsTW_layK]
  exact sr2lnkrtTuAsTT_ktZ (q1 := tMkx + 80 * 99) (q := tMkx + 9200) (by omega) (by omega) hn hQ

theorem sr2lnkrtTuAsTT_fMkt (p : ℕ) (mkT : ℕ → ℕ → ℕ) (tMkt : ℕ) (hn : z.nMK ≤ Z) (hQ : tMkt + 9200 ≤ Q) :
    sr2lnkrtTuAsTWw PB (sr2lnkrtTuAsTLFsMkt B0 z h p mkT tMkt) ≤ (Z + 1) * Q := by
  rw [sr2lnkrtTuAsTWw_eq]
  simp only [sr2lnkrtTuAsTLFsMkt, sr2lnkrtTuHvL_len, sr2lnkrtTuAsTW_layK]
  exact sr2lnkrtTuAsTT_ktZ (q1 := tMkt + 80 * 99) (q := tMkt + 9200) (by omega) (by omega) hn hQ

end stages


theorem sr2lnkrtTuAsTT_front_L (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (hb : ℕ) (D : Sr2lnkrtTuAsTLFDat)
    (qf : ℕ → ℕ) {B Z Q : ℕ} (hnT : h.nT = z.nT) (hB : z.nT ≤ B) (hbW : D.nbW ≤ B) (hbN : D.nbN ≤ B)
    (hz1 : z.nT + 1 ≤ Z) (hdwe : z.nE * z.nW ≤ Z) (hwb : z.nW * z.totW ≤ Z) (hnb : z.nW * z.totN ≤ Z) (hmk : z.nMK ≤ Z)
    (hQc : 9800 ≤ Q)
    (htX : D.tX + 9200 ≤ Q) (htK : D.tK + 9200 ≤ Q) (htB : D.tB + 9200 ≤ Q) (htL : D.tL + 9200 ≤ Q) (htK1 : D.tK1 + 9200 ≤ Q)
    (htDw : D.tDw + 9200 ≤ Q) (htMkx : D.tMkx + 9200 ≤ Q) (htMkt : D.tMkt + 9200 ≤ Q)
    (htR : sr2lnkrtTuAsTWQb B + D.tR + 11000 ≤ Q) (htN : sr2lnkrtTuAsTWQb B + D.tN + 11000 ≤ Q)
    (htJ : sr2lnkrtTuAsTWQb B + D.tJ + 11000 ≤ Q) (htWb : sr2lnkrtTuAsTWQb B + D.tWb + 11000 ≤ Q)
    (htNb : sr2lnkrtTuAsTWQb B + D.tNb + 11000 ≤ Q) :
    ∀ s ∈ sr2lnkrtTuAsTLFL B0 z h hb D qf, sr2lnkrtTuAsTWw PB s ≤ (Z + 1) * Q := by
  have hz : z.nT ≤ Z := by omega
  have h9 : 9300 ≤ Q := by omega
  have h7 : 700 ≤ Q := by omega
  intro s hs
  simp only [sr2lnkrtTuAsTLFL, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sr2lnkrtTuAsTT_fId B0 z h PB _ hz1 h9
  · exact sr2lnkrtTuAsTT_fOnes B0 z h PB _ hz1 h9
  · exact sr2lnkrtTuAsTT_fCol B0 z h PB _ _ _ _ hz (by omega)
  · exact sr2lnkrtTuAsTT_fCol B0 z h PB _ _ _ _ hz (by omega)
  · exact sr2lnkrtTuAsTT_fCol B0 z h PB _ _ _ _ hz (by omega)
  · exact sr2lnkrtTuAsTT_fCol B0 z h PB _ _ _ _ hz (by omega)
  · exact sr2lnkrtTuAsTT_fCd B0 z h PB _ _ hz hQc
  · exact sr2lnkrtTuAsTT_fCol B0 z h PB _ _ _ _ hz (by omega)
  · exact sr2lnkrtTuAsTT_fSix B0 z h PB _ _ _ _ B hnT hB hz htR
  · exact sr2lnkrtTuAsTT_fSix B0 z h PB _ _ _ _ B hnT hB hz htN
  · exact sr2lnkrtTuAsTT_fSix B0 z h PB _ _ _ _ B hnT hB hz htJ
  · exact sr2lnkrtTuAsTT_fPk B0 z PB _ _ _ _ _ _ hz1 h7
  · exact sr2lnkrtTuAsTT_fPk B0 z PB _ _ _ _ _ _ hz1 h7
  · exact sr2lnkrtTuAsTT_fPk B0 z PB _ _ _ _ _ _ hz1 h7
  · exact sr2lnkrtTuAsTT_fDwe B0 z h PB _ _ _ hdwe htDw
  · exact sr2lnkrtTuAsTT_fWb B0 z h PB _ _ _ _ _ B hnT hB hbW hwb htWb
  · exact sr2lnkrtTuAsTT_fNb B0 z h PB _ _ _ _ _ B hnT hB hbN hnb htNb
  · exact sr2lnkrtTuAsTT_fMkx B0 z h PB _ _ _ hmk htMkx
  · exact sr2lnkrtTuAsTT_fMkt B0 z h PB _ _ _ hmk htMkt


/-- **The front chain time (GX11)** `≤ 22 * ((Z+1) * Q)`. -/
theorem sr2lnkrtTuAsTT_front_total (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (h : Sr2lnkrtTuHv) (hb REP EDGE : ℕ) (D : Sr2lnkrtTuAsTLFDat)
    {B Z Q : ℕ} (hnT : h.nT = z.nT) (hB : z.nT ≤ B) (hbW : D.nbW ≤ B) (hbN : D.nbN ≤ B)
    (hz1 : z.nT + 1 ≤ Z) (hnE : z.nE ≤ Z) (hdwe : z.nE * z.nW ≤ Z) (hwb : z.nW * z.totW ≤ Z) (hnb : z.nW * z.totN ≤ Z)
    (hmk : z.nMK ≤ Z) (hQc : 9800 ≤ Q)
    (htX : D.tX + 9200 ≤ Q) (htK : D.tK + 9200 ≤ Q) (htB : D.tB + 9200 ≤ Q) (htL : D.tL + 9200 ≤ Q) (htK1 : D.tK1 + 9200 ≤ Q)
    (htDw : D.tDw + 9200 ≤ Q) (htMkx : D.tMkx + 9200 ≤ Q) (htMkt : D.tMkt + 9200 ≤ Q)
    (htR : sr2lnkrtTuAsTWQb B + D.tR + 11000 ≤ Q) (htN : sr2lnkrtTuAsTWQb B + D.tN + 11000 ≤ Q)
    (htJ : sr2lnkrtTuAsTWQb B + D.tJ + 11000 ≤ Q) (htWb : sr2lnkrtTuAsTWQb B + D.tWb + 11000 ≤ Q)
    (htNb : sr2lnkrtTuAsTWQb B + D.tNb + 11000 ≤ Q) :
    (sr2lake3sStArgs REP z.nE B0 PB [EDGE]).length + 2 + sr2lnkrtTuQrT z.nE +
      sr2lnkrtTuChACT PB (sr2lnkrtTuAsTLFL B0 z h hb D (fun _ => 0)) ≤ 22 * ((Z + 1) * Q) := by
  have h1 := sr2lnkrtTuAsNU4_qrT_le z.nE Z Q hnE (by omega)
  have h2 := sr2lnkrtTuAsNU4_front_le PB Z Q 19 (sr2lnkrtTuAsTLFL B0 z h hb D (fun _ => 0))
    (sr2lnkrtTuAsTT_front_L PB B0 z h hb D _ hnT hB hbW hbN hz1 hdwe hwb hnb hmk hQc htX htK htB htL htK1 htDw htMkx htMkt
      htR htN htJ htWb htNb)
    (by simp [sr2lnkrtTuAsTLFL])
  have e : (sr2lake3sStArgs REP z.nE B0 PB [EDGE]).length = (sr2lake3sStArgs 0 z.nE 0 0 [0]).length := by
    simp [sr2lake3sStArgs]
  have hpos : 1 ≤ (Z + 1) * Q := Nat.mul_pos (by omega) (by omega)
  generalize (Z + 1) * Q = X at h1 h2 hpos ⊢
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
Chain B time (TQ3a/TQ3d form): `RCL + VOF + INV0 + INV + JOF` with `ENGTR`, `ENBFrTV`, `ChBInvZT`, `XsT numJ (JiAdT numJ nPJ)`, `ENBFrTO`.
Each part `≤ (Z+1)*Q`; per-element row time `B7 ≥ sr2lnkrtTuAsENB7Tw .. BR`, pool time `B12 ≥ sr2lnkrtTuAsENB12Td .. BQ` are hypotheses
(polylog in the instance structure sizes; see TT1c).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsTT_stLen (A n H PB : ℕ) (hv : List ℕ) : (sr2lake3sStArgs A n H PB hv).length + 2 = hv.length + 6 := by
  simp [sr2lake3sStArgs]

section chainB

variable (Λ : Sr2lnkrexrL) (FV FT : Sr2lnkrexrF) (Tab Meta : List ℕ) (h : Sr2lnkrtTuHv) (ks : ℕ → ℕ)
  (Dm Rm Wm wm wmV nb BR : ℕ)

theorem sr2lnkrtTuAsTT_rcl (off : ℕ → ℕ) {A H PB : ℕ} {hv : List ℕ} (hl : hv.length = 99) {B Z Q : ℕ}
    (hnb : nb ≤ B) (hnT : h.nT ≤ B) (hn : h.nI * off h.nT ≤ Z)
    (hQ : sr2lnkrtTuAsTWQb B + sr2lnkrtTuAsENB7Tw Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV BR + 11000 ≤ Q) :
    (sr2lake3sStArgs A (h.nI * off h.nT) H PB hv).length + 2 +
      sr2lnkrtTuAsENGTR Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV nb BR off ≤ (Z + 1) * Q := by
  rw [sr2lnkrtTuAsTT_stLen, hl]
  unfold sr2lnkrtTuAsENGTR
  rw [sr2lnkrtTuAsTW_layK]
  refine sr2lnkrtTuAsTT_bqZ (K := 99) (K' := 99) (B := B) (Q := Q) (tm := sr2lnkrtTuAsENB7Tw Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV BR + 1200)
    hnb hnT ?_ hn ?_
  · omega
  · linarith

theorem sr2lnkrtTuAsTT_vof (off : ℕ → ℕ) {A H PB : ℕ} {hv : List ℕ} (hl : hv.length = 99) {B Z Q : ℕ}
    (hnb : nb ≤ B) (hnT : h.nT ≤ B) (hn : h.nI * off h.nT ≤ Z)
    (hQ : sr2lnkrtTuAsTWQb B + 2 * sr2lnkrtTuAsENB7Tw Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV BR + 12000 ≤ Q) :
    (sr2lake3sStArgs A (h.nI * off h.nT) H PB hv).length + 2 +
      sr2lnkrtTuAsENBFrTV Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV nb BR off ≤ (Z + 1) * Q := by
  rw [sr2lnkrtTuAsTT_stLen, hl]
  unfold sr2lnkrtTuAsENBFrTV
  rw [sr2lnkrtTuAsTW_layK]
  refine sr2lnkrtTuAsTT_bqZ (K := 99) (K' := 99) (B := B) (Q := Q) (tm := 2 * sr2lnkrtTuAsENB7Tw Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV BR + 1200)
    hnb hnT ?_ hn ?_
  · omega
  · linarith

theorem sr2lnkrtTuAsTT_jof (FA : Sr2lnkrexrF) (FTl OTl : List ℕ) (wf BQ : ℕ) (pj : ℕ → ℕ)
    {A H PB : ℕ} {hv : List ℕ} (hl : hv.length = 99) {B Z Q : ℕ}
    (hnb : nb ≤ B) (hnT : h.nT ≤ B) (hn : 1 * pj h.nT ≤ Z)
    (hQ : sr2lnkrtTuAsTWQb B + 2 * sr2lnkrtTuAsENB12Td Λ FA FT Tab Meta FTl OTl h ks Dm Rm Wm wm wmV wf BQ +
      sr2lnkrtTuAsTPTdM BQ + 12000 ≤ Q) :
    (sr2lake3sStArgs A (1 * pj h.nT) H PB hv).length + 2 +
      sr2lnkrtTuAsENBFrTO Λ FA FT Tab Meta FTl OTl h ks Dm Rm Wm wm wmV wf nb BQ pj ≤ (Z + 1) * Q := by
  rw [sr2lnkrtTuAsTT_stLen, hl]
  unfold sr2lnkrtTuAsENBFrTO
  rw [sr2lnkrtTuAsTW_layK]
  refine sr2lnkrtTuAsTT_bqZ (K := 99) (K' := 99) (B := B) (Q := Q)
    (tm := 2 * sr2lnkrtTuAsENB12Td Λ FA FT Tab Meta FTl OTl h ks Dm Rm Wm wm wmV wf BQ + sr2lnkrtTuAsTPTdM BQ + 1200)
    hnb hnT ?_ hn ?_
  · omega
  · linarith

/-- The pool-size log-division constant `TdM BQ` is a `Qb` once `BQ ≤ B + 1`. -/
theorem sr2lnkrtTuAsTT_tdM_le {BQ B : ℕ} (h : BQ ≤ B + 1) : sr2lnkrtTuAsTPTdM BQ ≤ sr2lnkrtTuAsTWQb B + 180 := by
  unfold sr2lnkrtTuAsTPTdM sr2lnkrtTuAsTWQb
  have := sr2lnkrexm_ldT_mono (x := BQ) (y := BQ) (X := B + 1) (Y := B + 1) h h
  omega

/-- `INV0` stage (`ChBInvZT`). -/
theorem sr2lnkrtTuAsTT_inv0 {A H PB K Z Q : ℕ} {hv : List ℕ} (hl : hv.length = 4) (hn : K ≤ Z) (hQ : 800 ≤ Q) :
    (sr2lake3sStArgs A K H PB hv).length + 2 + sr2lnkrtTuChBInvZT K ≤ (Z + 1) * Q := by
  rw [sr2lnkrtTuAsTT_stLen, hl]
  unfold sr2lnkrtTuChBInvZT
  have := sr2lnkrtTuAsTT_xfZ (K' := 64) (n := K) (tq := 10) (q1 := 10) (q := 800) (Z := Z) (Q := Q) (by omega) (by omega) hn hQ
  omega

/-- `INV` (`Xs numJ (JiAdT numJ nPJ)`). -/
theorem sr2lnkrtTuAsTT_inv {numJ nPJ B Z Q : ℕ} {l : List ℤ} (hl : l.length = 4) (hnJ : numJ ≤ B) (hP : nPJ ≤ B) (hn : numJ + 1 ≤ Z)
    (hQ : 2 * sr2lnkrtTuAsTWQb B + 1600 ≤ Q) :
    l.length + 2 + sr2lnkrtTuXsT numJ (sr2lnkrtTuJiAdT numJ nPJ) ≤ (Z + 1) * Q := by
  rw [hl]
  unfold sr2lnkrtTuXsT sr2lnkrtTuSvT sr2lnkrtTuJiAdT
  have h1 := sr2lnkrexm_ldT_mono (x := numJ) (y := nPJ) (X := B + 1) (Y := B + 1) (by omega) (by omega)
  have h2 : sr2lnkrexmLdT numJ nPJ ≤ sr2lnkrtTuAsTWQb B := by unfold sr2lnkrtTuAsTWQb; omega
  clear h1
  generalize sr2lnkrtTuAsTWQb B = Qb at h2 hQ ⊢
  generalize sr2lnkrexmLdT numJ nPJ = Ld at h2 ⊢
  have hq : 2 * (10 * 3 + (Ld + 700) + 10) + 40 + 16 ≤ 2 * Qb + 1600 := by
    clear * - h2
    omega
  have h3 := Nat.mul_le_mul_left numJ hq
  have h4 : (numJ + 1) * (2 * Qb + 1600) ≤ (Z + 1) * Q := Nat.mul_le_mul (by omega) hQ
  nlinarith

/-- **Chain B total** (the TQ3a/TQ3d time expression) `≤ 6 * ((Z+1) * Q)`.
Counts: `nI * off nT` (RCL, VOF: `totW * nI`), `(numJ/nPJ+1)*nPv` (INV0), `numJ + 1` (INV), `1 * pj nT` (JOF: `totJ`).
Sizes: `nb nbO nT numJ nPJ ≤ B`, `BQ ≤ B+1`. Per-element times `B7 ≥ ENB7Tw .. BR`, `B12 ≥ ENB12Td .. BQ`. -/
theorem sr2lnkrtTuAsTT_chainB_total (FA : Sr2lnkrexrF) (FTl OTl : List ℕ) (wf BQ nbO : ℕ) (off pj : ℕ → ℕ)
    {AR AV AZ AO HR HV HZ HO PB B0 numJ nPJ nPv POOL : ℕ} {hvR hvV hvO : List ℕ}
    (hlR : hvR.length = 99) (hlV : hvV.length = 99) (hlO : hvO.length = 99) {B Z Q B7 B12 : ℕ}
    (hB7 : sr2lnkrtTuAsENB7Tw Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV BR ≤ B7)
    (hB12 : sr2lnkrtTuAsENB12Td Λ FA FT Tab Meta FTl OTl h ks Dm Rm Wm wm wmV wf BQ ≤ B12)
    (hnb : nb ≤ B) (hnbO : nbO ≤ B) (hnT : h.nT ≤ B) (hnJ : numJ ≤ B) (hnP : nPJ ≤ B) (hBQ : BQ ≤ B + 1)
    (hcR : h.nI * off h.nT ≤ Z) (hcZ : (numJ / nPJ + 1) * nPv ≤ Z) (hcJ1 : numJ + 1 ≤ Z) (hcO : 1 * pj h.nT ≤ Z)
    (hQ0 : 800 ≤ Q)
    (hQR : sr2lnkrtTuAsTWQb B + B7 + 11000 ≤ Q) (hQV : sr2lnkrtTuAsTWQb B + 2 * B7 + 12000 ≤ Q)
    (hQI : 2 * sr2lnkrtTuAsTWQb B + 1600 ≤ Q)
    (hQO : 2 * sr2lnkrtTuAsTWQb B + 2 * B12 + 12180 ≤ Q) :
    (sr2lake3sStArgs AR (h.nI * off h.nT) HR PB hvR).length + 2 +
        sr2lnkrtTuAsENGTR Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV nb BR off +
      ((sr2lake3sStArgs AV (h.nI * off h.nT) HV PB hvV).length + 2 +
        sr2lnkrtTuAsENBFrTV Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV nb BR off +
      ((sr2lake3sStArgs AZ ((numJ / nPJ + 1) * nPv) HZ PB [POOL, numJ, nPJ, nPv]).length + 2 +
        sr2lnkrtTuChBInvZT ((numJ / nPJ + 1) * nPv) +
      (([(AZ : ℤ), (numJ : ℤ), (B0 : ℤ), (PB : ℤ)] : List ℤ).length + 2 +
        sr2lnkrtTuXsT numJ (sr2lnkrtTuJiAdT numJ nPJ) +
      ((sr2lake3sStArgs AO (1 * pj h.nT) HO PB hvO).length + 2 +
        sr2lnkrtTuAsENBFrTO Λ FA FT Tab Meta FTl OTl h ks Dm Rm Wm wm wmV wf nbO BQ pj + 2)))) ≤
      6 * ((Z + 1) * Q) := by
  have e1 := sr2lnkrtTuAsTT_rcl (Λ := Λ) (FV := FV) (FT := FT) (Tab := Tab) (Meta := Meta) (h := h) (ks := ks) (Dm := Dm)
    (Rm := Rm) (Wm := Wm) (wm := wm) (wmV := wmV) (nb := nb) (BR := BR) (off := off) (A := AR) (H := HR) (PB := PB) (hv := hvR)
    hlR (B := B) (Z := Z) (Q := Q) hnb hnT hcR (by clear * - hQR hB7; generalize sr2lnkrtTuAsTWQb B = x at hQR ⊢; omega)
  have e2 := sr2lnkrtTuAsTT_vof (Λ := Λ) (FV := FV) (FT := FT) (Tab := Tab) (Meta := Meta) (h := h) (ks := ks) (Dm := Dm)
    (Rm := Rm) (Wm := Wm) (wm := wm) (wmV := wmV) (nb := nb) (BR := BR) (off := off) (A := AV) (H := HV) (PB := PB) (hv := hvV)
    hlV (B := B) (Z := Z) (Q := Q) hnb hnT hcR (by clear * - hQV hB7; generalize sr2lnkrtTuAsTWQb B = x at hQV ⊢; omega)
  have e3 := sr2lnkrtTuAsTT_inv0 (A := AZ) (H := HZ) (PB := PB) (hv := [POOL, numJ, nPJ, nPv]) (K := (numJ / nPJ + 1) * nPv)
    (Z := Z) (Q := Q) rfl hcZ (by omega)
  have e4 := sr2lnkrtTuAsTT_inv (numJ := numJ) (nPJ := nPJ) (B := B) (Z := Z) (Q := Q)
    (l := [(AZ : ℤ), (numJ : ℤ), (B0 : ℤ), (PB : ℤ)]) rfl hnJ hnP hcJ1 hQI
  have e5 := sr2lnkrtTuAsTT_jof (Λ := Λ) (FT := FT) (Tab := Tab) (Meta := Meta) (h := h) (ks := ks) (Dm := Dm)
    (Rm := Rm) (Wm := Wm) (wm := wm) (wmV := wmV) (nb := nbO) (FA := FA) (FTl := FTl) (OTl := OTl) (wf := wf) (BQ := BQ) (pj := pj)
    (A := AO) (H := HO) (PB := PB) (hv := hvO) hlO (B := B) (Z := Z) (Q := Q) hnbO hnT hcO
    (by
      have := sr2lnkrtTuAsTT_tdM_le hBQ
      clear * - hQO hB12 this
      generalize sr2lnkrtTuAsTWQb B = x at hQO this ⊢
      omega)
  have hpos : 1 ≤ (Z + 1) * Q := Nat.mul_pos (by omega) (by omega)
  generalize (Z + 1) * Q = X at e1 e2 e3 e4 e5 hpos ⊢
  omega

end chainB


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
# Nested kind RAM, wTups package: natural-number bounds of the refined counts, generic (`ModSr2LayNestedKindRamTuAsSZ8d`)

Prefix `sr2lnkrtTuAsSZH`. Agent SZ8. Generic over `Γ t fp Y` (as SZ7a): with the pair identities as hypotheses,
* `_rec_nat`: `Σ_τ cR τ * nLab τ ≤ T I PV + T T (EV PV)` (`numR < PV`, inside `2^|ZS| 2^|RS| = PV`, outside `= PV EV`,
  `|In| ≤ T I`, `|Out| ≤ T nF`, `nF I ≤ T`, `Y.nInd = I`);
* `_totJ_nat`: `Σ_τ cJ τ ≤ (|In| + |Out|) (SL (AO OM))` from `2^|ZS| 2^|NS| ≤ OM`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lnkrtTuAsSZH_arith_aux (z n s ao om : ℕ) (h : z * n ≤ om) :
    z * (s * (ao * n)) ≤ s * (ao * om) := by
  calc z * (s * (ao * n)) = s * (ao * (z * n)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)

theorem sr2lnkrtTuAsSZH_arith_aux2 (z r i pv ev : ℕ) (h : z * r = pv * ev) :
    z * (r * i) ≤ pv * ev * i := by
  calc z * (r * i) = (z * r) * i := by ring
    _ ≤ _ := le_of_eq (by rw [h])

section Gen

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)
  {numR numI numJ w nP nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (pIn pOut : ℕ)

theorem sr2lnkrtTuAsSZH_rec_nat {T I EV nF : ℕ} (hnR : numR < Γ.PV t)
    (hin : ∀ k ∈ sr2lnkrtTuAsSZGIn Γ t Y, 2 ^ (sr2lnktZS Γ t fp Y k.1 k.2.1 k.2.2).card *
      2 ^ (sr2lnktRS Γ t fp Y k.1 k.2.1 k.2.2).card = Γ.PV t)
    (hout : ∀ k ∈ sr2lnkrtTuAsSZGOut Γ t Y, 2 ^ (sr2lnktZS Γ t fp Y k.1 k.2.1 k.2.2).card *
      2 ^ (sr2lnktRS Γ t fp Y k.1 k.2.1 k.2.2).card = Γ.PV t * EV)
    (hlin : (sr2lnkrtTuAsSZGIn Γ t Y).length ≤ T * I) (hlout : (sr2lnkrtTuAsSZGOut Γ t Y).length ≤ T * nF)
    (hFI : nF * I ≤ T) (hI : Y.nInd = I) :
    sr2lnkrtTuFiIB (sr2lnktLab Γ t fp Y inst π
        (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) pIn pOut nP)
      (sr2lnktLab Γ t fp Y inst π
        (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) pIn pOut nP).nT ≤
      T * I * Γ.PV t + T * T * (EV * Γ.PV t) := by
  have hdiv : numR / Γ.PV t = 0 := Nat.div_eq_of_lt hnR
  unfold sr2lnkrtTuFiIB
  have h := sr2lnkrtTuAsSZG_pair_sum_bool Γ t fp Y (nP := nP) inst π
    (fun k => 2 ^ (sr2lnktRS Γ t fp Y k.1 k.2.1 k.2.2).card * (if k.1 then I else 1))
    (Γ.PV t) (Γ.PV t * EV * I) (fun k hk => by
      have h1 := hin k hk
      have hf := sr2lnkrtTuAsSZG_in_fst Γ t Y hk
      rw [hf] at h1
      simp only [hf, Bool.false_eq_true, ↓reduceIte, mul_one]
      exact h1.le)
    (fun k hk => by
      have h1 := hout k hk
      have hf := sr2lnkrtTuAsSZG_out_fst Γ t Y hk
      simp only [hf, ↓reduceIte]
      rw [hf] at h1
      exact sr2lnkrtTuAsSZH_arith_aux2 _ _ _ _ _ h1)
  have e : ∑ τ ∈ range (sr2lnktLab Γ t fp Y inst π
        (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) pIn pOut nP).nT,
      (sr2lnktLab Γ t fp Y inst π
        (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) pIn pOut nP).cR τ *
      (sr2lnktLab Γ t fp Y inst π
        (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) pIn pOut nP).nLab τ =
      ∑ τ ∈ range (sr2lnktTrips Γ t fp Y inst π
        (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis)).length,
      (2 ^ (sr2lnktRS Γ t fp Y
          (sr2lnktTr Γ t fp Y inst π (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) τ).1
          (sr2lnktTr Γ t fp Y inst π (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) τ).2.1
          (sr2lnktTr Γ t fp Y inst π (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) τ).2.2.1).card *
        (if (sr2lnktTr Γ t fp Y inst π (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) τ).1
          then I else 1)) := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [sr2lnktLab, hdiv, zero_add, mul_one, hI]
  rw [e]
  refine h.trans ?_
  have c1 : (sr2lnkrtTuAsSZGIn Γ t Y).length * Γ.PV t ≤ T * I * Γ.PV t := Nat.mul_le_mul_right _ hlin
  have c2 : (sr2lnkrtTuAsSZGOut Γ t Y).length * (Γ.PV t * EV * I) ≤ (T * nF) * (Γ.PV t * EV * I) :=
    Nat.mul_le_mul_right _ hlout
  have c3 : (T * nF) * (Γ.PV t * EV * I) = T * (nF * I) * (EV * Γ.PV t) := by ring
  have c4 : T * (nF * I) * (EV * Γ.PV t) ≤ T * T * (EV * Γ.PV t) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hFI)
  omega

theorem sr2lnkrtTuAsSZH_totJ_nat {OM : ℕ}
    (hzn : ∀ (b : Bool) (l κ : ℕ), 2 ^ (sr2lnktZS Γ t fp Y b l κ).card * 2 ^ (sr2lnktNS Γ t fp Y b l κ).card ≤ OM) :
    sr2lnkrtTuXpV (sr2lnktLab Γ t fp Y inst π
        (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) pIn pOut nP).cJ (fun _ => 1)
      (sr2lnktLab Γ t fp Y inst π
        (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) pIn pOut nP).nT ≤
      ((sr2lnkrtTuAsSZGIn Γ t Y).length + (sr2lnkrtTuAsSZGOut Γ t Y).length) *
        (sr2lvgSL numJ nP * (sr2lnktAO Γ t nPv * OM)) := by
  unfold sr2lnkrtTuXpV
  have hk : ∀ k : Bool × ℕ × ℕ, 2 ^ (sr2lnktZS Γ t fp Y k.1 k.2.1 k.2.2).card *
      (sr2lvgSL numJ nP * (sr2lnktAO Γ t nPv * 2 ^ (sr2lnktNS Γ t fp Y k.1 k.2.1 k.2.2).card)) ≤
      sr2lvgSL numJ nP * (sr2lnktAO Γ t nPv * OM) := fun k => by
    exact sr2lnkrtTuAsSZH_arith_aux _ _ _ _ _ (hzn _ _ _)
  have h := sr2lnkrtTuAsSZG_pair_sum_bool Γ t fp Y (nP := nP) inst π
    (fun k => sr2lvgSL numJ nP * (sr2lnktAO Γ t nPv * 2 ^ (sr2lnktNS Γ t fp Y k.1 k.2.1 k.2.2).card))
    (sr2lvgSL numJ nP * (sr2lnktAO Γ t nPv * OM)) (sr2lvgSL numJ nP * (sr2lnktAO Γ t nPv * OM))
    (fun k _ => hk k) (fun k _ => hk k)
  simp only [mul_one]
  rw [add_mul]
  exact h

end Gen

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
# Nested kind RAM, wTups package: per-pair cardinality identities at the instance (`ModSr2LayNestedKindRamTuAsSZ7c`)

Prefix `sr2lnkrtTuAsSZG`. Agent SZ7. Instance: `Γ = sr2lnksGeo L n nc hcap η N es om`,
`Z = sr2lnkdSplitOf ..`, `t = sr2lnksT L nc η N es`, `fp` any digit permutations with `Sr2lnkteTwo Z t fp`,
`Y = sr2lnktYOf Z t fp`, `PV = Γ.PV t`, `EV = 2^(SZGeE ..)`, `OM = 2^(SZGeO ..)`.

## Statements (published)
* `_tgt_pow`: `2^|Tgt l| = PV`.
* `_in_pow`: for `k ∈ In`: `2^|ZS k| * 2^|RS k| = PV`.
* `_out_pow`: for `k ∈ Out` (needs `Sr2lnkteTwo`, `hk hL`): `2^|ZS k| * 2^|RS k| = PV * 2^(SZGeE ..)`.
* `_zn_le`: for any `b l κ`: `2^|ZS| * 2^|NS| ≤ 2^(SZGeO ..)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Inst

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} {n nc : ℕ} (hcap : Sr2lnksCaps L n nc) (η : ℚ) (N : ℕ)
  (es : List ℕ) (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)))

theorem sr2lnkrtTuAsSZG_sum_ks (t : ℕ) (f : ℕ → ℕ) :
    ∑ g ∈ range (sr2lnklG (sr2lnksEnt L n nc η N es)),
      t * (sr2lnksGeo L n nc hcap η N es om).ks g * f g =
      t * ∑ j : Fin L.nb, sr2lnksKs L nc η N es j * f j := by
  rw [sr2lnks_G, sr2lnks_geo_ks]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  exact sr2lnks_sum_range _ f

theorem sr2lnkrtTuAsSZG_brPc (t : ℕ) :
    sr2lnkbrPc (sr2lnksGeo L n nc hcap η N es om) t =
      t * ∑ j : Fin L.nb, sr2lnksKs L nc η N es j * (sr2lnksFT L nc j + sr2lnksOT L nc j) := by
  unfold sr2lnkbrPc
  have h : ∀ g ∈ range (sr2lnklG (sr2lnksEnt L n nc η N es)),
      ∑ s ∈ range t, ∑ c ∈ range ((sr2lnksGeo L n nc hcap η N es om).ks g),
        ((sr2lnksGeo L n nc hcap η N es om).fT g + (sr2lnksGeo L n nc hcap η N es om).oT g) =
      t * (sr2lnksGeo L n nc hcap η N es om).ks g * (sr2lnksFT L nc g + sr2lnksOT L nc g) := by
    intro g _
    simp only [sum_const, card_range, smul_eq_mul]
    rw [mul_assoc]
    rfl
  rw [sum_congr rfl h]
  exact sr2lnkrtTuAsSZG_sum_ks hcap η N es om t (fun g => sr2lnksFT L nc g + sr2lnksOT L nc g)

theorem sr2lnkrtTuAsSZG_pow_brPc :
    2 ^ sr2lnkbrPc (sr2lnksGeo L n nc hcap η N es om) (sr2lnksT L nc η N es) =
      (sr2lnksGeo L n nc hcap η N es om).PV (sr2lnksT L nc η N es) := by
  rw [sr2lnkrtTuAsSZG_brPc, sr2lnks_PV]

/-- `2^|P| = PV`. -/
theorem sr2lnkrtTuAsSZG_tgt_pow (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin
      ((sr2lnksGeo L n nc hcap η N es om).fT g + (sr2lnksGeo L n nc hcap η N es om).fS g)))
    (l : ℕ) :
    2 ^ ((sr2lnksGeo L n nc hcap η N es om).nktTgt fp (sr2lnksT L nc η N es) l).card =
      (sr2lnksGeo L n nc hcap η N es om).PV (sr2lnksT L nc η N es) := by
  rw [sr2lnkbr_tgt_card, sr2lnkrtTuAsSZG_brPc, sr2lnks_PV]

/-- `|env| = |P| + eE`. -/
theorem sr2lnkrtTuAsSZG_envF_card (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin
      ((sr2lnksGeo L n nc hcap η N es om).fT g + (sr2lnksGeo L n nc hcap η N es om).fS g)))
    (κ : ℕ) :
    (sr2lnktEnvF (sr2lnkdSplitOf L n nc hcap η N es om) (sr2lnksT L nc η N es) fp κ).card =
      sr2lnkbrPc (sr2lnksGeo L n nc hcap η N es om) (sr2lnksT L nc η N es) +
        sr2lnkrtTuAsSZGeE L nc η N es := by
  have hb : ∀ g, (sr2lnkdSplitOf L n nc hcap η N es om).bW g ≤
      (sr2lnksGeo L n nc hcap η N es om).fS g := fun g => by
    show (sr2lnksPos L nc g).b ≤ (sr2lnksPos L nc g).b + (sr2lnksPos L nc g).f; omega
  have ho : ∀ g, (sr2lnkdSplitOf L n nc hcap η N es om).oi g ≤
      (sr2lnksGeo L n nc hcap η N es om).oS g := fun g => by
    show (sr2lnksPos L nc g).oi ≤ (sr2lnksPos L nc g).oi + (sr2lnksPos L nc g).of; omega
  rw [sr2lnkte_envF_card _ _ fp hb ho κ, sr2lnkrtTuAsSZG_brPc]
  have h : ∀ g ∈ range (sr2lnklG (sr2lnksEnt L n nc η N es)),
      ∑ s ∈ range (sr2lnksT L nc η N es), ∑ c ∈ range ((sr2lnksGeo L n nc hcap η N es om).ks g),
        ((sr2lnksGeo L n nc hcap η N es om).fT g + (sr2lnkdSplitOf L n nc hcap η N es om).bW g +
          ((sr2lnksGeo L n nc hcap η N es om).oT g + (sr2lnkdSplitOf L n nc hcap η N es om).oi g)) =
      sr2lnksT L nc η N es * (sr2lnksGeo L n nc hcap η N es om).ks g *
        (sr2lnksFT L nc g + sr2lnksOT L nc g) +
      sr2lnksT L nc η N es * (sr2lnksGeo L n nc hcap η N es om).ks g *
        ((sr2lnksPos L nc g).b + (sr2lnksPos L nc g).oi) := by
    intro g _
    simp only [sum_const, card_range, smul_eq_mul]
    show _ * (_ * ((sr2lnksPos L nc g).m + (sr2lnksPos L nc g).b + ((sr2lnksPos L nc g).no +
      (sr2lnksPos L nc g).oi))) = _
    show _ = _ * _ * ((sr2lnksPos L nc g).m + (sr2lnksPos L nc g).no) + _
    ring
  rw [sum_congr rfl h, sum_add_distrib,
    sr2lnkrtTuAsSZG_sum_ks hcap η N es om _ (fun g => sr2lnksFT L nc g + sr2lnksOT L nc g),
    sr2lnkrtTuAsSZG_sum_ks hcap η N es om _ (fun g => (sr2lnksPos L nc g).b + (sr2lnksPos L nc g).oi)]
  rfl

/-- **Inside pairs**: `2^|ZS| 2^|RS| = PV`. -/
theorem sr2lnkrtTuAsSZG_in_pow (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin
      ((sr2lnksGeo L n nc hcap η N es om).fT g + (sr2lnksGeo L n nc hcap η N es om).fS g)))
    {k : Bool × ℕ × ℕ}
    (hk' : k ∈ sr2lnkrtTuAsSZGIn (sr2lnksGeo L n nc hcap η N es om) (sr2lnksT L nc η N es)
      (sr2lnktYOf (sr2lnkdSplitOf L n nc hcap η N es om) (sr2lnksT L nc η N es) fp)) :
    2 ^ (sr2lnktZS (sr2lnksGeo L n nc hcap η N es om) (sr2lnksT L nc η N es) fp
        (sr2lnktYOf (sr2lnkdSplitOf L n nc hcap η N es om) (sr2lnksT L nc η N es) fp)
        k.1 k.2.1 k.2.2).card *
      2 ^ (sr2lnktRS (sr2lnksGeo L n nc hcap η N es om) (sr2lnksT L nc η N es) fp
        (sr2lnktYOf (sr2lnkdSplitOf L n nc hcap η N es om) (sr2lnksT L nc η N es) fp)
        k.1 k.2.1 k.2.2).card =
      (sr2lnksGeo L n nc hcap η N es om).PV (sr2lnksT L nc η N es) := by
  have hf := sr2lnkrtTuAsSZG_in_fst _ _ _ hk'
  rw [← pow_add]
  unfold sr2lnktZS sr2lnktRS
  rw [Finset.card_sdiff_add_card_inter, hf]
  have : sr2lnktQ (sr2lnksGeo L n nc hcap η N es om) (sr2lnksT L nc η N es) fp
      (sr2lnktYOf (sr2lnkdSplitOf L n nc hcap η N es om) (sr2lnksT L nc η N es) fp) false k.2.2 =
      (sr2lnksGeo L n nc hcap η N es om).nktTgt fp (sr2lnksT L nc η N es) k.2.2 := by
    simp [sr2lnktQ]
  rw [this]
  exact sr2lnkrtTuAsSZG_tgt_pow hcap η N es om fp _

/-- **Outside pairs**: `2^|ZS| 2^|RS| = PV * EV`. -/
theorem sr2lnkrtTuAsSZG_out_pow (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin
      ((sr2lnksGeo L n nc hcap η N es om).fT g + (sr2lnksGeo L n nc hcap η N es om).fS g)))
    (hE : Sr2lnkteTwo (sr2lnkdSplitOf L n nc hcap η N es om) (sr2lnksT L nc η N es) fp)
    {k : Bool × ℕ × ℕ}
    (hk' : k ∈ sr2lnkrtTuAsSZGOut (sr2lnksGeo L n nc hcap η N es om) (sr2lnksT L nc η N es)
      (sr2lnktYOf (sr2lnkdSplitOf L n nc hcap η N es om) (sr2lnksT L nc η N es) fp)) :
    2 ^ (sr2lnktZS (sr2lnksGeo L n nc hcap η N es om) (sr2lnksT L nc η N es) fp
        (sr2lnktYOf (sr2lnkdSplitOf L n nc hcap η N es om) (sr2lnksT L nc η N es) fp)
        k.1 k.2.1 k.2.2).card *
      2 ^ (sr2lnktRS (sr2lnksGeo L n nc hcap η N es om) (sr2lnksT L nc η N es) fp
        (sr2lnktYOf (sr2lnkdSplitOf L n nc hcap η N es om) (sr2lnksT L nc η N es) fp)
        k.1 k.2.1 k.2.2).card =
      (sr2lnksGeo L n nc hcap η N es om).PV (sr2lnksT L nc η N es) *
        2 ^ sr2lnkrtTuAsSZGeE L nc η N es := by
  have hf := sr2lnkrtTuAsSZG_out_fst _ _ _ hk'
  have hZ := fun g => sr2lnkt_split_hZ hk hL n nc hcap η N es om g
  obtain ⟨b, l, κ⟩ := k
  simp only at hf
  subst hf
  unfold sr2lnkrtTuAsSZGOut at hk'
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_dedup, Prod.mk.injEq,
    true_and] at hk'
  obtain ⟨l', _, κ', ⟨hκ, -⟩, hκe⟩ := hk'
  obtain ⟨x, hx, hxκ⟩ := hκ
  have hxt := sr2lnkrtTuAsSZG_tag_fix hx
  have hκx : κ = (sr2lnkdSplitOf L n nc hcap η N es om).famIx (sr2lnksT L nc η N es)
      ((sr2lnksGeo L n nc hcap η N es om).tag (sr2lnksT L nc η N es) x) := by
    rw [hxt, ← hκe.2]; exact hxκ.symm
  rw [← pow_add]
  unfold sr2lnktZS sr2lnktRS
  rw [Finset.card_sdiff_add_card_inter]
  have hQ : sr2lnktQ (sr2lnksGeo L n nc hcap η N es om) (sr2lnksT L nc η N es) fp
      (sr2lnktYOf (sr2lnkdSplitOf L n nc hcap η N es om) (sr2lnksT L nc η N es) fp) true κ =
      sr2lnktEnvF (sr2lnkdSplitOf L n nc hcap η N es om) (sr2lnksT L nc η N es) fp κ := by
    simp only [sr2lnktQ, ↓reduceIte]
    rw [hκx]
    exact sr2lnkte_env_eq _ _ fp hZ hE x
  rw [hQ, sr2lnkrtTuAsSZG_envF_card, pow_add, sr2lnkrtTuAsSZG_pow_brPc]

/-- **`ZS` and `NS`**: `2^|ZS| 2^|NS| ≤ OM`, for every pair. -/
theorem sr2lnkrtTuAsSZG_zn_le (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin
      ((sr2lnksGeo L n nc hcap η N es om).fT g + (sr2lnksGeo L n nc hcap η N es om).fS g)))
    (b : Bool) (l κ : ℕ) :
    2 ^ (sr2lnktZS (sr2lnksGeo L n nc hcap η N es om) (sr2lnksT L nc η N es) fp
        (sr2lnktYOf (sr2lnkdSplitOf L n nc hcap η N es om) (sr2lnksT L nc η N es) fp)
        b l κ).card *
      2 ^ (sr2lnktNS (sr2lnksGeo L n nc hcap η N es om) (sr2lnksT L nc η N es) fp
        (sr2lnktYOf (sr2lnkdSplitOf L n nc hcap η N es om) (sr2lnksT L nc η N es) fp)
        b l κ).card ≤ 2 ^ sr2lnkrtTuAsSZGeO L nc η N es := by
  rw [← pow_add]
  refine Nat.pow_le_pow_right two_pos ?_
  have hQ := sr2lnkrtTuAsSZ_Q_real_inst (Z := sr2lnkdSplitOf L n nc hcap η N es om)
    (sr2lnksT L nc η N es) fp
  have hreal := sr2lnktj_real_card (Γ := sr2lnksGeo L n nc hcap η N es om) (sr2lnksT L nc η N es)
  have e : ∑ g ∈ range (sr2lnklG (sr2lnksEnt L n nc η N es)),
      sr2lnksT L nc η N es * (sr2lnksGeo L n nc hcap η N es om).ks g *
      ((sr2lnksGeo L n nc hcap η N es om).fT g + (sr2lnksGeo L n nc hcap η N es om).fS g +
        ((sr2lnksGeo L n nc hcap η N es om).oT g + (sr2lnksGeo L n nc hcap η N es om).oS g) +
        (sr2lnksGeo L n nc hcap η N es om).us g) =
      sr2lnkbrPc (sr2lnksGeo L n nc hcap η N es om) (sr2lnksT L nc η N es) +
        sr2lnkrtTuAsSZGeO L nc η N es := by
    rw [sr2lnkrtTuAsSZG_brPc]
    have h : ∀ g ∈ range (sr2lnklG (sr2lnksEnt L n nc η N es)),
        sr2lnksT L nc η N es * (sr2lnksGeo L n nc hcap η N es om).ks g *
        ((sr2lnksGeo L n nc hcap η N es om).fT g + (sr2lnksGeo L n nc hcap η N es om).fS g +
          ((sr2lnksGeo L n nc hcap η N es om).oT g + (sr2lnksGeo L n nc hcap η N es om).oS g) +
          (sr2lnksGeo L n nc hcap η N es om).us g) =
        sr2lnksT L nc η N es * (sr2lnksGeo L n nc hcap η N es om).ks g *
          (sr2lnksFT L nc g + sr2lnksOT L nc g) +
        sr2lnksT L nc η N es * (sr2lnksGeo L n nc hcap η N es om).ks g *
          (sr2lnksFS L nc g + sr2lnksOS L nc g + sr2lnksUS L nc g) := by
      intro g _
      show _ * _ * (sr2lnksFT L nc g + sr2lnksFS L nc g + (sr2lnksOT L nc g + sr2lnksOS L nc g) +
        sr2lnksUS L nc g) = _
      ring
    rw [sum_congr rfl h, sum_add_distrib,
      sr2lnkrtTuAsSZG_sum_ks hcap η N es om _ (fun g => sr2lnksFT L nc g + sr2lnksOT L nc g),
      sr2lnkrtTuAsSZG_sum_ks hcap η N es om _
        (fun g => sr2lnksFS L nc g + sr2lnksOS L nc g + sr2lnksUS L nc g)]
    rfl
  exact sr2lnkrtTuAsSZE_ZN_le (sr2lnksGeo L n nc hcap η N es om) (sr2lnksT L nc η N es) fp
    (sr2lnktYOf (sr2lnkdSplitOf L n nc hcap η N es om) (sr2lnksT L nc η N es) fp) hQ
    (l := l) (sr2lnkbr_tgt_card _ fp _ l) (hreal.trans e.le) b κ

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
# Nested kind RAM, wTups package: natural-number bounds of the refined counts at the instance (`ModSr2LayNestedKindRamTuAsSZ8e`)

Prefix `sr2lnkrtTuAsSZH`. Agent SZ8. `sr2lnkrtTuAsSZH_nat`: with `lab = sr2lnkiLab ..`, `T = nTag`, `I = nInd = sr2lnktNI`,
`PV`, `EV = 2^(SZGeE ..)`, `OM = 2^(SZGeO ..)`, the three counts in SZ8b's hypothesis shape.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Inst

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (hnc : 0 < nc) {η : ℚ} (hη : 0 ≤ η) {N : ℕ}
  (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
  {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  {csr : SrListCsr inst μ} {lim : Light.Limits} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}
  (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE)
  (rd : Sr2lcRd numI w)
  (φ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es) →
    Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es))
  (hom : Sr2lnkxOmOK L nc om)

include hk hL om hnc hη hN hpre hom

/-- **The refined natural-number bounds.** -/
theorem sr2lnkrtTuAsSZH_nat :
    let lab := sr2lnkiLab hk hL nc om η N es inst π rd φ
    let T := (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es)
    let I := sr2lnktNI (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es)
    let PV := (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es)
    let EV := 2 ^ sr2lnkrtTuAsSZGeE L nc η N es
    let OM := 2 ^ sr2lnkrtTuAsSZGeO L nc η N es
    sr2lnkrtTuFiIB lab lab.nT ≤ T * I * PV + T * T * (EV * PV) ∧
      I * sr2lnkrtTuXpV lab.cJ (fun _ => 1) lab.nT ≤ 4 * SLOTS * (I * I * T + T * T) * OM := by
  intro lab T I PV EV OM
  have hdom := hpre.dom
  have hLr := sr2lnkq_Lr hk hL nc hη hN
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  have hcap := sr2lnkp_caps hk hL nc
  set Γ := sr2lnkreΓ hk hL nc om η N es with hΓ
  set t := sr2lnksT L nc η N es with ht
  set Z := sr2lnkreZ hk hL nc om η N es with hZ
  set fp := Z.fp t φ with hfp
  have hZ' := fun g => sr2lnkt_split_hZ hk hL (sr2lnkpN L nc) nc hcap η N es om g
  have hE := sr2lnkte_two_inst L (sr2lnkpN L nc) nc hcap η N es om hom hZ' t φ
  have hnumR : numR < PV := sr2lnks_numR_lt hk hL hcap hnc hη hdom hLr om hpre.size.1
  have hnP : nP < Γ.PA t := sr2lnks_nP_lt hk hL hcap hnc hη hdom hLr om hpre.pool.2.2.2.2.2.1
  obtain ⟨-, -, hJS, hnP0, -, -, hS0, -⟩ := hpre.pool
  have hPApos : 0 < Γ.PA t := by
    show 0 < Γ.PA t
    rw [sr2lnks_PA]; exact Nat.two_pow_pos _
  have hSL : sr2lvgSL numJ nP ≤ 2 * SLOTS := by
    unfold sr2lvgSL
    have : numJ / nP ≤ SLOTS := Nat.div_le_of_le_mul hJS
    omega
  have hmax : max nP (Γ.PA t) = Γ.PA t := max_eq_right hnP.le
  have hAO : sr2lnktAO Γ t (max nP (Γ.PA t)) ≤ 2 := by
    unfold sr2lnktAO
    rw [hmax, Nat.div_self hPApos]
  have hFI := sr2lnkrpc_nF_nI_le Z hZ' t
  set π' : Fin numJ → Fin (sr2lnkdNPv L (sr2lnkpN L nc) nc hcap om η N es nP) :=
    fun j => Fin.castLE (le_max_left _ _) (π j) with hπ'
  have hin : ∀ k ∈ sr2lnkrtTuAsSZGIn Γ t (sr2lnktYOf Z t fp),
      2 ^ (sr2lnktZS Γ t fp (sr2lnktYOf Z t fp) k.1 k.2.1 k.2.2).card *
        2 ^ (sr2lnktRS Γ t fp (sr2lnktYOf Z t fp) k.1 k.2.1 k.2.2).card = PV :=
    fun k hk' => sr2lnkrtTuAsSZG_in_pow hcap η N es om fp hk'
  have hout : ∀ k ∈ sr2lnkrtTuAsSZGOut Γ t (sr2lnktYOf Z t fp),
      2 ^ (sr2lnktZS Γ t fp (sr2lnktYOf Z t fp) k.1 k.2.1 k.2.2).card *
        2 ^ (sr2lnktRS Γ t fp (sr2lnktYOf Z t fp) k.1 k.2.1 k.2.2).card = PV * EV :=
    fun k hk' => sr2lnkrtTuAsSZG_out_pow hcap η N es om hk hL fp hE hk'
  have hlin := sr2lnkrtTuAsSZG_in_len_inst Z t hZ' fp
  have hlout := sr2lnkrtTuAsSZG_out_len_inst Z t fp
  have hrec := sr2lnkrtTuAsSZH_rec_nat Γ t fp (sr2lnktYOf Z t fp) inst π' 0 (L.np - 1) (nP := nP) (T := T) (I := I)
    (EV := EV) (nF := Z.nFam t) hnumR hin hout hlin hlout hFI rfl
  have hzn := fun (b : Bool) (l κ : ℕ) => sr2lnkrtTuAsSZG_zn_le hcap η N es om fp b l κ
  have hJ := sr2lnkrtTuAsSZH_totJ_nat Γ t fp (sr2lnktYOf Z t fp) inst π' 0 (L.np - 1) (nP := nP) hzn
  refine ⟨hrec, ?_⟩
  have h1 : sr2lnkrtTuXpV lab.cJ (fun _ => 1) lab.nT ≤
      (T * I + T * Z.nFam t) * ((2 * SLOTS) * (2 * OM)) := by
    refine hJ.trans (Nat.mul_le_mul (Nat.add_le_add hlin hlout) (Nat.mul_le_mul hSL (Nat.mul_le_mul hAO le_rfl)))
  have h2 : I * ((T * I + T * Z.nFam t) * ((2 * SLOTS) * (2 * OM))) ≤
      4 * SLOTS * (I * I * T + T * T) * OM := by
    have e : I * ((T * I + T * Z.nFam t) * ((2 * SLOTS) * (2 * OM))) =
        4 * SLOTS * OM * (T * I * I + T * (Z.nFam t * I)) := by ring
    rw [e]
    have : T * I * I + T * (Z.nFam t * I) ≤ I * I * T + T * T := by
      have := Nat.mul_le_mul_left T hFI
      nlinarith
    calc 4 * SLOTS * OM * (T * I * I + T * (Z.nFam t * I)) ≤ 4 * SLOTS * OM * (I * I * T + T * T) :=
          Nat.mul_le_mul_left _ this
      _ = _ := by ring
  exact (Nat.mul_le_mul_left I h1).trans h2

end Inst

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: the counts of the closed-form time, structure (`ModSr2LayNestedKindRamTuAsSZ9a`)

Prefix `sr2lnkrtTuAsSZI`. Agent SZ9.

## THE TABLE (count -> where it is bounded)
Tail (TW2b hZ*): `2, 100` const; `nE+1, 8nE, 9nE` -> D.nE (+const); `nT, 8nT` -> D.nT; `psEI.c` -> D.nEr; `psPH.c` -> D.nCls; `psLO.c` -> D.numRJ; `psLV.c` -> D.nLv;
`ox.nJ+1` -> D.numR2; `(st.nJ+1)*psST.c` -> D.stIJ; `nG*nT*(N+1)` -> D.sigCnt (NEW); `4 nU` (FiIB) -> TightB.nU (SZ6); `nE*(Ne+1)` -> D.nEPos (NEW);
`nLm*nE+1` -> TightC.nE_nLm (+ D.one). `B` arguments (log of counts) are all <= polynomial: any count above is `<= C N^E`.
Front chain (ChA/ChB): nT stages -> D.nT; REP/DWE `nE * nW` -> D.nEW (K=1); WB `totW*nW`, NB `totN*nW` -> Tight (SZ1, K=1); MKX/MKT `nMK` -> Tight.nMK;
RCL/VOF `nI * totW` -> Tight.totW_nI; INV `nInv` -> Tight.nInv; JOF `totJ`, `numJ` -> Tight.totJ, D.numJ1; ID/ONES etc. `nT`.
Back end (TuBe): Ep `nU, mE, nSE` -> TightB, D.mE (mE <= nU*capA: eRec at E-A-η times capA at A+η); Lp `nE, mL, nSL` -> D.nE, TightC.nE_nLm (mL <= nE*nLm), TightB.nSL;
Tl `Σ_τ (numI (30 cJ + 32) + 10 + (cR+1) + (cR cJ+1))` -> D.numIJ, D.numInT, Tight.totW, TightB.nSL, D.nT. NOTE: the Tcp loop runs over the INSTANCE `numI` (exponent A - X + η), not over `nInd`, so SZ8's `nI * totJ` does not cover it: D.numIJ does.
NOTE: `lab.nT` is the number of triples, not nTag: `nT ≤ totJ` (every `cJ τ ≥ 1`) and `totJ ≤ (T I + T T) 4 SL OM`.
-/

namespace APSPResearch.Modular.SharedRows

/-- **The remaining counts.** `nEd` bounds the edge count `nE`, `nEr` the `psEI.c` (`≤ csr.eOff numR`), `nLv` the `psLV.c`
(`≤ csr.lOff (numR * numJ)`), `nCls` the class count `PA * numR` (`psPH.c`), `nPos` the position count of an edge mask / the
`SIG` stage (`Γ.nktNPos t`, polylog), `nGb` the group count (`L.nb`), `nUb` an upper bound of the number of items `nU = FiIB`,
`capA` the row mass cap. -/
structure Sr2lnkrtTuSzTightD (N : ℕ) (E : ℚ) (C : ℝ) (z : Sr2lnkrtTuSz)
    (numR numJ numI nEd nEr nLv nCls nPos nGb nUb capA : ℕ) : Prop where
  one : (1 : ℝ) ≤ sr2lcPow C 0 N E
  /-- `nT` (every stage over the tuples; `8 nT`, `nG * nT * ..` are constant multiples). -/
  nT : (z.nT : ℝ) ≤ sr2lcPow C 0 N E
  /-- Front/back: `numI * nT` (the `numI * 32` per tuple of `TcpT`). -/
  numInT : ((numI * z.nT : ℕ) : ℝ) ≤ sr2lcPow C 0 N E
  /-- Back end `Σ numI * cJ` (the `TcpT` copy loops). -/
  numIJ : ((numI * z.totJ : ℕ) : ℝ) ≤ sr2lcPow C 0 N E
  /-- `nE`, `nE + 1`, `8 nE`, `9 nE` (edge stages, sort, scatter). -/
  nE : ∀ n : ℕ, n ≤ nEd → (n : ℝ) ≤ sr2lcPow C 0 N E
  /-- `psEI.c` (`nEr`). -/
  nEr : ∀ n : ℕ, n ≤ nEr → (n : ℝ) ≤ sr2lcPow C 0 N E
  /-- `psLV.c`. -/
  nLv : ∀ n : ℕ, n ≤ nLv → (n : ℝ) ≤ sr2lcPow C 0 N E
  /-- `psPH.c ≥ cZ + 1`, `cZ = nCls`. -/
  nCls : ((nCls + 1 : ℕ) : ℝ) ≤ sr2lcPow C 0 N E
  /-- `ox.nJ + 1 = numR + 2`. -/
  numR2 : ((numR + 2 : ℕ) : ℝ) ≤ sr2lcPow C 0 N E
  /-- `psLO.c = numR * numJ + 3`. -/
  numRJ : ((numR * numJ + 3 : ℕ) : ℝ) ≤ sr2lcPow C 0 N E
  /-- `numJ + 1` (the `JOF` / `Xs` stage). -/
  numJ1 : ((numJ + 1 : ℕ) : ℝ) ≤ sr2lcPow C 0 N E
  /-- `(st.nJ + 1) * psST.c = (numJ + 1) * numI` (the `ST` copy of the input table). -/
  stIJ : (((numJ + 1) * numI : ℕ) : ℝ) ≤ sr2lcPow C 0 N E
  /-- The new count `nE * (Ne + 1)` of the edge row stages (ERW/ENM; `Ne ≤ nPos` positions per edge). -/
  nEPos : ∀ n p : ℕ, n ≤ nEd → p ≤ nPos → ((n * (p + 1) : ℕ) : ℝ) ≤ sr2lcPow C 1 N E
  /-- The new count `nG * nT * (N + 1)` of the SIG stage (`N ≤ nPos`). -/
  sigCnt : ∀ g p : ℕ, g ≤ nGb → p ≤ nPos → ((g * z.nT * (p + 1) : ℕ) : ℝ) ≤ sr2lcPow C 1 N E
  /-- Front chain DWE: `nE * nW` (`nW = 3 nB` polylog). -/
  nEW : ∀ n : ℕ, n ≤ nEd → ((n * z.nW : ℕ) : ℝ) ≤ sr2lcPow C 1 N E
  /-- Position count itself (polylog; for `B`-type log arguments). -/
  nPos : (nPos : ℝ) ≤ sr2lcPow C 1 N 0
  /-- E records `mE ≤ nU * capA`. -/
  mE : ∀ m : ℕ, m ≤ nUb * capA → (m : ℝ) ≤ sr2lcPow C 0 N E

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
# Nested kind RAM, wTups package: SZB arithmetic of the remaining counts (`ModSr2LayNestedKindRamTuAsSZ9b`)

Prefix `sr2lnkrtTuAsSZI`. Agent SZ9. `sr2lnkrtTuAsSZI_tightD_of_atoms`: from `SZB` bounds of the atoms
`T = nTag, I = nInd, SL, NR = numR, CB = capB, CA = capA, NI = numI, NJ = numJ, PA, OM, nB (polylog), nPos (polylog)`
(one constant `M`), natural-number bounds and rational exponent facts, all fields of `Sr2lnkrtTuSzTightD` with `C = 24 M^7`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lnkrtTuAsSZI_pow_nonneg {N : ℕ} (hN : 1 ≤ N) (K : ℕ) (f : ℚ) :
    0 ≤ (Real.log (N : ℝ) + 1) ^ K * (N : ℝ) ^ ((f : ℚ) : ℝ) := by
  have := SZB_log1 hN
  positivity

theorem sr2lnkrtTuAsSZI_pow_mono {N : ℕ} (hN : 1 ≤ N) {C C' : ℝ} (h : C ≤ C') (K : ℕ) (f : ℚ) :
    sr2lcPow C K N f ≤ sr2lcPow C' K N f := by
  unfold sr2lcPow
  have := sr2lnkrtTuAsSZI_pow_nonneg hN K f
  nlinarith

theorem sr2lnkrtTuAsSZI_add2 {N K : ℕ} {f : ℚ} {x y C D : ℝ} (hx : x ≤ sr2lcPow C K N f)
    (hy : y ≤ sr2lcPow D K N f) : x + y ≤ sr2lcPow (C + D) K N f := by
  unfold sr2lcPow at *
  nlinarith

/-- A bound `SZB` becomes a bound with the common constant `c * M^7`. -/
theorem sr2lnkrtTuAsSZI_fin {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {x C : ℝ} {K K' : ℕ} {e f : ℚ}
    (h : SZB N x C K e) {c : ℝ} {j d : ℕ} (hC : C ≤ c * (M : ℝ) ^ j) (hj : j ≤ d) (hc : 0 ≤ c)
    (hK : K ≤ K') (he : e ≤ f) : x ≤ sr2lcPow (c * (M : ℝ) ^ d) K' N f := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h1 : (M : ℝ) ^ j ≤ (M : ℝ) ^ d := pow_le_pow_right₀ hM' hj
  exact SZB_fin hN h (hC.trans (mul_le_mul_of_nonneg_left h1 hc)) hK he

theorem sr2lnkrtTuAsSZI_addc {N : ℕ} (hN : 1 ≤ N) {x C : ℝ} {K : ℕ} {e : ℚ} (h : SZB N x C K e) (he : 0 ≤ e)
    (c : ℕ) : SZB N (x + c) (C + c) K e := by
  have h2 : SZB N (c : ℝ) c K e := SZB_mono hN (SZB_nat c) (Nat.zero_le K) he
  exact SZB_add h h2

theorem sr2lnkrtTuAsSZI_one_pos {N : ℕ} (hN : 1 ≤ N) {M : ℕ} (hM : 1 ≤ M) {E : ℚ} (hE : 0 ≤ E) :
    (1 : ℝ) ≤ sr2lcPow (24 * (M : ℝ) ^ 7) 0 N E := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ ((E : ℚ) : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by exact_mod_cast hE)
  have h2 : (1 : ℝ) ≤ (M : ℝ) ^ 7 := one_le_pow₀ hM'
  unfold sr2lcPow
  simp only [pow_zero, mul_one]
  nlinarith


section OfAtoms

variable {N : ℕ} (hN : 1 ≤ N) {M : ℕ} (hM : 1 ≤ M)

include hN hM

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuAsSZI_tightD_of_atoms
    {T I SL NR CB CA NI NJ PA OM nB : ℕ} {a i s r b ca ni nj pa o E Ee : ℚ}
    (hT : SZB N T M 0 a) (hI : SZB N I M 0 i) (hSL : SZB N SL M 0 s) (hNR : SZB N NR M 0 r)
    (hCB : SZB N CB M 0 b) (hCA : SZB N CA M 0 ca) (hNI : SZB N NI M 0 ni) (hNJ : SZB N NJ M 0 nj)
    (hPA : SZB N PA M 0 pa) (hOM : SZB N OM M 0 o) (hnB : SZB N nB M 1 0)
    {z : Sr2lnkrtTuSz} {numR numJ numI nEd nEr nLv nCls nPos nGb nUb capA : ℕ}
    (hPos : SZB N nPos M 1 0) (hGb : nGb ≤ M)
    (hnT : z.nT ≤ z.totJ) (hJ : z.totJ ≤ (T * I + T * T) * (4 * SL * OM))
    (hnW : z.nW ≤ 3 * nB)
    (hEd : nEd ≤ T * (NR * CB)) (hEr : nEr ≤ NR * CA) (hLv : nLv ≤ NR * CB) (hCls : nCls ≤ PA * NR)
    (hR : numR ≤ NR) (hJ' : numJ ≤ NJ) (hI' : numI ≤ NI)
    (hU : (nUb : ℝ) ≤ sr2lcPow (24 * (M : ℝ) ^ 6) 0 N Ee) (hcap : capA ≤ CA)
    (e0 : 0 ≤ E) (e1a : a + i + s + o ≤ E) (e1b : 2 * a + s + o ≤ E)
    (e2a : ni + (a + i + s + o) ≤ E) (e2b : ni + (2 * a + s + o) ≤ E)
    (e4 : a + r + b ≤ E) (e5 : r + ca ≤ E) (e6 : r + b ≤ E) (e7 : pa + r ≤ E) (e8 : r ≤ E)
    (e9 : r + nj ≤ E) (e10 : nj ≤ E) (e11 : nj + ni ≤ E) (e12 : a ≤ E) (e13 : Ee + ca ≤ E)
    (ha0 : 0 ≤ a) (hr0 : 0 ≤ r) (hb0 : 0 ≤ b) (hnj0 : 0 ≤ nj) (hni0 : 0 ≤ ni) (hpa0 : 0 ≤ pa) :
    Sr2lnkrtTuSzTightD N E (24 * (M : ℝ) ^ 7) z numR numJ numI nEd nEr nLv nCls nPos nGb nUb capA := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) ≤ M := by linarith
  have hmul := fun {x y : ℝ} {C D : ℝ} {K K' : ℕ} {e f : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h1 : SZB N x C K e) (h2 : SZB N y D K' f) => SZB_mul hN hx hy h1 h2
  have fin := fun {x C : ℝ} {K K' : ℕ} {e f : ℚ} (h : SZB N x C K e) {c : ℝ} {j : ℕ}
    (hC : C ≤ c * (M : ℝ) ^ j) (hj : j ≤ 7) (hc : 0 ≤ c) (hK : K ≤ K') (he : e ≤ f) =>
    sr2lnkrtTuAsSZI_fin (d := 7) hN hM h hC hj hc hK he
  have cap : ∀ {K : ℕ} {f : ℚ} {x c : ℝ}, x ≤ sr2lcPow (c * (M : ℝ) ^ 7) K N f → 0 ≤ c → c ≤ 24 →
      x ≤ sr2lcPow (24 * (M : ℝ) ^ 7) K N f := fun {K f x c} h h0 h24 =>
    h.trans (sr2lnkrtTuAsSZI_pow_mono hN (by nlinarith [pow_pos (by linarith : (0 : ℝ) < M) 7]) K f)
  have t0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have i0 : (0 : ℝ) ≤ I := Nat.cast_nonneg _
  have s0 : (0 : ℝ) ≤ SL := Nat.cast_nonneg _
  have o0 : (0 : ℝ) ≤ OM := Nat.cast_nonneg _
  have r0 : (0 : ℝ) ≤ NR := Nat.cast_nonneg _
  have b0 : (0 : ℝ) ≤ CB := Nat.cast_nonneg _
  have ca0 : (0 : ℝ) ≤ CA := Nat.cast_nonneg _
  have ni0 : (0 : ℝ) ≤ NI := Nat.cast_nonneg _
  have nj0 : (0 : ℝ) ≤ NJ := Nat.cast_nonneg _
  have pa0 : (0 : ℝ) ≤ PA := Nat.cast_nonneg _
  have nb0 : (0 : ℝ) ≤ nB := Nat.cast_nonneg _
  have np0 : (0 : ℝ) ≤ nPos := Nat.cast_nonneg _
  -- the tuple count
  have hTI := hmul t0 i0 hT hI
  have hTT := hmul t0 t0 hT hT
  have hSO := hmul s0 o0 hSL hOM
  have g1 := hmul (by positivity) (by positivity) hTI hSO
  have g2 := hmul (by positivity) (by positivity) hTT hSO
  -- real bound of totJ
  have hJr : (z.totJ : ℝ) ≤ 4 * ((T : ℝ) * I * ((SL : ℝ) * OM)) + 4 * ((T : ℝ) * T * ((SL : ℝ) * OM)) := by
    have : ((z.totJ : ℕ) : ℝ) ≤ (((T * I + T * T) * (4 * SL * OM) : ℕ) : ℝ) := by exact_mod_cast hJ
    refine this.trans (le_of_eq ?_)
    push_cast; ring
  have hc4 : SZB N (4 : ℝ) 4 0 0 := SZB_const N 4 (by norm_num)
  have g1' := hmul (by norm_num) (by positivity) hc4 g1
  have g2' := hmul (by norm_num) (by positivity) hc4 g2
  have f1 := fin g1' (c := 4) (j := 4) (le_of_eq (by ring)) (by norm_num) (by norm_num) (le_refl 0) (f := E) (by linarith)
  have f2 := fin g2' (c := 4) (j := 4) (le_of_eq (by ring)) (by norm_num) (by norm_num) (le_refl 0) (f := E) (by linarith)
  have hTJ : (z.totJ : ℝ) ≤ sr2lcPow (8 * (M : ℝ) ^ 7) 0 N E := by
    have := sr2lnkrtTuAsSZI_add2 f1 f2
    refine hJr.trans (this.trans (le_of_eq ?_))
    ring_nf
  have hnTr : (z.nT : ℝ) ≤ sr2lcPow (8 * (M : ℝ) ^ 7) 0 N E :=
    (by exact_mod_cast hnT : (z.nT : ℝ) ≤ z.totJ).trans hTJ
  -- numI * totJ
  have h4 : SZB N (4 : ℝ) 4 0 0 := hc4
  have n1 := hmul (by positivity) (by positivity) hNI (hmul (by positivity) (by positivity) hTI hSO)
  have n2 := hmul (by positivity) (by positivity) hNI (hmul (by positivity) (by positivity) hTT hSO)
  have n1' := hmul (by norm_num) (by positivity) h4 n1
  have n2' := hmul (by norm_num) (by positivity) h4 n2
  have m1 := fin n1' (c := 4) (j := 5) (le_of_eq (by ring)) (by norm_num) (by norm_num) (le_refl 0) (f := E) (by linarith)
  have m2 := fin n2' (c := 4) (j := 5) (le_of_eq (by ring)) (by norm_num) (by norm_num) (le_refl 0) (f := E) (by linarith)
  have hIJ : ((numI * z.totJ : ℕ) : ℝ) ≤ sr2lcPow (8 * (M : ℝ) ^ 7) 0 N E := by
    have h0 : ((numI * z.totJ : ℕ) : ℝ) ≤ (((NI * ((T * I + T * T) * (4 * SL * OM)) : ℕ) : ℝ)) := by
      exact_mod_cast Nat.mul_le_mul hI' hJ
    have h1 : (((NI * ((T * I + T * T) * (4 * SL * OM)) : ℕ) : ℝ)) =
        4 * ((NI : ℝ) * ((T : ℝ) * I * ((SL : ℝ) * OM))) + 4 * ((NI : ℝ) * ((T : ℝ) * T * ((SL : ℝ) * OM))) := by
      push_cast; ring
    rw [h1] at h0
    have := sr2lnkrtTuAsSZI_add2 m1 m2
    refine h0.trans (this.trans (le_of_eq ?_))
    ring_nf
  have hInT : ((numI * z.nT : ℕ) : ℝ) ≤ sr2lcPow (8 * (M : ℝ) ^ 7) 0 N E := by
    refine le_trans ?_ hIJ
    exact_mod_cast Nat.mul_le_mul_left numI hnT
  -- edges
  have hTRB := hmul (by positivity) (by positivity) hT (hmul (by positivity) (by positivity) hNR hCB)
  have hEdr : ∀ n : ℕ, n ≤ nEd → (n : ℝ) ≤ sr2lcPow (24 * (M : ℝ) ^ 7) 0 N E := fun n hn => by
    have h0 : (n : ℝ) ≤ (T : ℝ) * ((NR : ℝ) * CB) := by exact_mod_cast hn.trans hEd
    exact cap (h0.trans (fin hTRB (c := 1) (j := 3) (le_of_eq (by ring)) (by norm_num) (by norm_num) (le_refl 0) (f := E) (by linarith))) (by norm_num) (by norm_num)
  have hEnr := hmul (by positivity) (by positivity) hNR hCA
  have hLvr := hmul (by positivity) (by positivity) hNR hCB
  have hClr := hmul (by positivity) (by positivity) hPA hNR
  have hRJ := hmul (by positivity) (by positivity) hNR hNJ
  have hJI := hmul (by positivity) (by positivity) (sr2lnkrtTuAsSZI_addc hN hNJ hnj0 1) hNI
  simp only [Nat.cast_one] at hJI
  have hnP1 := sr2lnkrtTuAsSZI_addc hN hPos (by norm_num) 1
  have hnP1' : SZB N ((nPos : ℝ) + 1) (M + 1) 1 0 := by
    have h2 : SZB N ((1 : ℕ) : ℝ) ((1 : ℕ) : ℝ) 1 0 := SZB_mono hN (SZB_nat 1) (Nat.zero_le 1) le_rfl
    exact SZB_add hPos h2 |> fun h => by simpa using h
  refine ⟨sr2lnkrtTuAsSZI_one_pos hN hM e0, ?_, ?_, ?_, hEdr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact cap hnTr (by norm_num) (by norm_num)
  · exact cap hInT (by norm_num) (by norm_num)
  · exact cap hIJ (by norm_num) (by norm_num)
  · intro n hn
    have h0 : (n : ℝ) ≤ (NR : ℝ) * CA := by exact_mod_cast hn.trans hEr
    exact cap (h0.trans (fin hEnr (c := 1) (j := 2) (le_of_eq (by ring)) (by norm_num) (by norm_num) (le_refl 0) (f := E) (by linarith))) (by norm_num) (by norm_num)
  · intro n hn
    have h0 : (n : ℝ) ≤ (NR : ℝ) * CB := by exact_mod_cast hn.trans hLv
    exact cap (h0.trans (fin hLvr (c := 1) (j := 2) (le_of_eq (by ring)) (by norm_num) (by norm_num) (le_refl 0) (f := E) (by linarith))) (by norm_num) (by norm_num)
  · have h0 : ((nCls + 1 : ℕ) : ℝ) ≤ (PA : ℝ) * NR + 1 := by exact_mod_cast Nat.succ_le_succ hCls
    have h1 := sr2lnkrtTuAsSZI_addc hN hClr (by linarith) 1
    exact cap (h0.trans (by simpa using fin h1 (c := 2) (j := 2) (by push_cast; nlinarith [mul_self_nonneg (M:ℝ), one_le_pow₀ (n := 2) hM']) (by norm_num) (by norm_num) (le_refl 0) (f := E) (by linarith))) (by norm_num) (by norm_num)
  · have h0 : ((numR + 2 : ℕ) : ℝ) ≤ (NR : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hR 2
    have h1 := sr2lnkrtTuAsSZI_addc hN hNR hr0 2
    exact cap (h0.trans (by simpa using fin h1 (c := 3) (j := 1) (by push_cast; nlinarith) (by norm_num) (by norm_num) (le_refl 0) (f := E) (by linarith))) (by norm_num) (by norm_num)
  · have h0 : ((numR * numJ + 3 : ℕ) : ℝ) ≤ (NR : ℝ) * NJ + 3 := by exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul hR hJ') 3
    have h1 := sr2lnkrtTuAsSZI_addc hN hRJ (by linarith) 3
    exact cap (h0.trans (by simpa using fin h1 (c := 4) (j := 2) (by push_cast; nlinarith [mul_self_nonneg (M:ℝ), one_le_pow₀ (n := 2) hM']) (by norm_num) (by norm_num) (le_refl 0) (f := E) (by linarith))) (by norm_num) (by norm_num)
  · have h0 : ((numJ + 1 : ℕ) : ℝ) ≤ (NJ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hJ' 1
    have h1 := sr2lnkrtTuAsSZI_addc hN hNJ hnj0 1
    exact cap (h0.trans (by simpa using fin h1 (c := 2) (j := 1) (by push_cast; nlinarith) (by norm_num) (by norm_num) (le_refl 0) (f := E) (by linarith))) (by norm_num) (by norm_num)
  · have h0 : (((numJ + 1) * numI : ℕ) : ℝ) ≤ ((NJ : ℝ) + 1) * NI := by
      exact_mod_cast Nat.mul_le_mul (Nat.add_le_add_right hJ' 1) hI'
    exact cap (h0.trans (fin hJI (c := 2) (j := 2) (by push_cast; nlinarith [mul_self_nonneg (M:ℝ), one_le_pow₀ (n := 2) hM']) (by norm_num) (by norm_num) (le_refl 0) (f := E) (by linarith))) (by norm_num) (by norm_num)
  · intro n p hn hp
    have h0 : ((n * (p + 1) : ℕ) : ℝ) ≤ (T : ℝ) * ((NR : ℝ) * CB) * ((nPos : ℝ) + 1) := by
      have : n * (p + 1) ≤ T * (NR * CB) * (nPos + 1) := Nat.mul_le_mul (hn.trans hEd) (by omega)
      exact_mod_cast this
    have h1 := hmul (by positivity) (by positivity) hTRB hnP1'
    exact cap (h0.trans (fin h1 (c := 2) (j := 4) (by push_cast; nlinarith [pow_pos (by linarith : (0:ℝ) < M) 3, one_le_pow₀ (n := 3) hM']) (by norm_num) (by norm_num) (le_refl 1) (f := E) (by linarith))) (by norm_num) (by norm_num)
  · intro g p hg hp
    have h0 : ((g * z.nT * (p + 1) : ℕ) : ℝ) ≤ (M : ℝ) * (z.nT : ℝ) * ((nPos : ℝ) + 1) := by
      have : g * z.nT * (p + 1) ≤ M * z.nT * (nPos + 1) := Nat.mul_le_mul (Nat.mul_le_mul_right _ (hg.trans hGb)) (by omega)
      exact_mod_cast this
    have hnTs : SZB N (z.nT : ℝ) (8 * (M : ℝ) ^ 4) 0 E := by
      refine ⟨by positivity, ?_⟩
      have a1 := sr2lnkrtTuAsSZI_fin (d := 4) hN hM g1' (c := 4) (j := 4) (le_of_eq (by ring)) (by norm_num) (by norm_num) (le_refl 0) (f := E) (by linarith)
      have a2 := sr2lnkrtTuAsSZI_fin (d := 4) hN hM g2' (c := 4) (j := 4) (le_of_eq (by ring)) (by norm_num) (by norm_num) (le_refl 0) (f := E) (by linarith)
      have := sr2lnkrtTuAsSZI_add2 a1 a2
      refine (by exact_mod_cast hnT : (z.nT : ℝ) ≤ z.totJ).trans (hJr.trans (this.trans (le_of_eq ?_)))
      ring_nf
    have hMs : SZB N (M : ℝ) M 0 0 := SZB_const N M hM0
    have h1 := hmul (by positivity) (by positivity) (hmul (by positivity) (by positivity) hMs hnTs) hnP1'
    exact cap (h0.trans (fin h1 (c := 16) (j := 6) (by push_cast; nlinarith [pow_pos (by linarith : (0:ℝ) < M) 5, one_le_pow₀ (n := 5) hM', mul_self_nonneg (M:ℝ)]) (by norm_num) (by norm_num) (by norm_num) (f := E) (by linarith))) (by norm_num) (by norm_num)
  · intro n hn
    have h0 : ((n * z.nW : ℕ) : ℝ) ≤ 3 * ((T : ℝ) * ((NR : ℝ) * CB) * (nB : ℝ)) := by
      have : n * z.nW ≤ T * (NR * CB) * (3 * nB) := Nat.mul_le_mul (hn.trans hEd) hnW
      have h2 : ((n * z.nW : ℕ) : ℝ) ≤ ((T * (NR * CB) * (3 * nB) : ℕ) : ℝ) := by exact_mod_cast this
      refine h2.trans (le_of_eq ?_); push_cast; ring
    have h1 := hmul (by positivity) (by positivity) hTRB hnB
    exact cap (h0.trans (by
      have := fin (hmul (by norm_num) (by positivity) (SZB_const N 3 (by norm_num)) h1) (c := 3) (j := 4) (le_of_eq (by ring)) (by norm_num) (by norm_num) (le_refl 1) (f := E) (by linarith)
      exact this)) (by norm_num) (by norm_num)
  · exact cap (fin hPos (c := 1) (j := 1) (by linarith) (by norm_num) (by norm_num) (le_refl 1) (f := 0) le_rfl) (by norm_num) (by norm_num)
  · intro m hm
    have h0 : (m : ℝ) ≤ (nUb : ℝ) * CA := by exact_mod_cast hm.trans (Nat.mul_le_mul_left _ hcap)
    have h1 := hmul (by positivity) (by positivity) (⟨by positivity, hU⟩ : SZB N (nUb : ℝ) (24 * (M : ℝ) ^ 6) 0 Ee) hCA
    exact h0.trans (fin h1 (c := 24) (j := 7) (le_of_eq (by ring)) (le_refl 7) (by norm_num) (le_refl 0) (f := E) (by linarith))


end OfAtoms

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
# Nested kind RAM, wTups package: exponent arithmetic of the remaining counts (`ModSr2LayNestedKindRamTuAsSZ9c`)

Prefix `sr2lnkrtTuAsSZI`. Agent SZ9. Pure rational arithmetic: the exponent facts `e0 .. e13` of
`sr2lnkrtTuAsSZI_tightD_of_atoms` at the atom exponents of SZ8 (`a = k + σ/4 + xk` (nTag), `i = hm + σ/4 + xI` (nInd),
`s = w - G + η` (slots), `r = R + η`, `b = B + η`, `ca = A + η`, `ni = A - X + η` (numI), `nj = B - G + η` (numJ),
`pa = B - w + σ/4 + xp` (PA), `o = B - w - k + σ/4 + xO` (OM)).
-/

namespace APSPResearch.Modular.SharedRows

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuAsSZI_arith (A B R G X d w k hm t η σ xq xk xp xr xI xO : ℚ)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 100)
    (hdk : σ ≤ w - d - k) (hk : σ ≤ k) (hd : σ ≤ d) (hw : σ ≤ 1 / 3 - w) (hA : σ ≤ A - 3 / 4)
    (hB : σ ≤ B - 3 / 4) (hRG : σ ≤ R + G - t - 2 / 3) (ht : 0 ≤ t) (hG0 : 0 ≤ G) (hGw : G < w)
    (hX0 : 0 ≤ X) (hXw : X ≤ w) (hRXG : σ ≤ R + X + G - 9 / 10)
    (hη : 0 < η) (hxq : 0 ≤ xq) (hxk0 : 0 ≤ xk) (hxp0 : 0 ≤ xp) (hxr0 : 0 ≤ xr)
    (hxI0 : 0 ≤ xI) (hxO0 : 0 ≤ xO)
    (hxk : xk ≤ σ / 8) (hxI : xI ≤ σ / 8) (hxO : xO ≤ xp)
    (hm0 : 0 ≤ hm) (hmk : hm ≤ k) :
    let E := R + A + B - d + (xq + xk + xp + 9 * η + xr)
    let a := k + σ / 4 + xk
    let i := hm + σ / 4 + xI
    let s := w - G + η
    let o := B - w - k + σ / 4 + xO
    0 ≤ E ∧ a + i + s + o ≤ E ∧ 2 * a + s + o ≤ E ∧ (A - X + η) + (a + i + s + o) ≤ E ∧
    (A - X + η) + (2 * a + s + o) ≤ E ∧ a + (R + η) + (B + η) ≤ E ∧ (R + η) + (A + η) ≤ E ∧
    (R + η) + (B + η) ≤ E ∧ (B - w + σ / 4 + xp) + (R + η) ≤ E ∧ R + η ≤ E ∧
    (R + η) + (B - G + η) ≤ E ∧ (B - G + η) ≤ E ∧ (B - G + η) + (A - X + η) ≤ E ∧ a ≤ E ∧
    0 ≤ a ∧ 0 ≤ R + η ∧ 0 ≤ B + η ∧ 0 ≤ B - G + η ∧ 0 ≤ A - X + η ∧ 0 ≤ B - w + σ / 4 + xp := by
  intro E a i s o
  have e1 : E = R + A + B - d + (xq + xk + xp + 9 * η + xr) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (simp only [e1, a, i, s, o]; linarith) | (simp only [e1, a]; linarith) | (simp only [e1]; linarith)
    | (simp only [a]; linarith) | linarith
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
# Nested kind RAM, wTups package: natural-number bounds for the new counts (`ModSr2LayNestedKindRamTuAsSZ9d`)

Prefix `sr2lnkrtTuAsSZI`. Agent SZ9. `sr2lnkrtTuAsSZI_nat`: `lab.nT ≤ totJ` (every `cJ τ ≥ 1`) and
`totJ ≤ (T I + T T) * (4 SL OM)` (same atoms as SZ8e).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lnkrtTuAsSZI_nI_pos {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent}
    (Z : Sr2lnkdSplit Γ) (t : ℕ) : 1 ≤ sr2lnktNI Z t := by
  unfold sr2lnktNI
  refine sr2lnkrtTuAsSZ_prod_pos fun x hx => ?_
  unfold sr2lnklBs at hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact sr2lnklR_pos _ _ _ _ _

section Inst

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ) (om : Sr2lnkxOm L nc) (hnc : 0 < nc) {η : ℚ} (hη : 0 ≤ η) {N : ℕ}
  (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
  {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  {csr : SrListCsr inst μ} {lim : Light.Limits} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}
  (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE)
  (rd : Sr2lcRd numI w)
  (φ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es) →
    Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es))
  (hom : Sr2lnkxOmOK L nc om)

include hk hL om hnc hη hN hpre hom

/-- **The tuple count and `totJ` in atoms.** -/
theorem sr2lnkrtTuAsSZI_nat :
    let lab := sr2lnkiLab hk hL nc om η N es inst π rd φ
    let T := (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es)
    let I := sr2lnktNI (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es)
    let OM := 2 ^ sr2lnkrtTuAsSZGeO L nc η N es
    lab.nT ≤ sr2lnkrtTuXpV lab.cJ (fun _ => 1) lab.nT ∧
      sr2lnkrtTuXpV lab.cJ (fun _ => 1) lab.nT ≤ (T * I + T * T) * (4 * SLOTS * OM) := by
  intro lab T I OM
  set PV := (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es) with hPVd
  set EV := 2 ^ sr2lnkrtTuAsSZGeE L nc η N es with hEVd
  have hdom := hpre.dom
  have hLr := sr2lnkq_Lr hk hL nc hη hN
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  have hcap := sr2lnkp_caps hk hL nc
  set Γ := sr2lnkreΓ hk hL nc om η N es with hΓ
  set t := sr2lnksT L nc η N es with ht
  set Z := sr2lnkreZ hk hL nc om η N es with hZ
  set fp := Z.fp t φ with hfp
  have hZ' := fun g => sr2lnkt_split_hZ hk hL (sr2lnkpN L nc) nc hcap η N es om g
  have hE := sr2lnkte_two_inst L (sr2lnkpN L nc) nc hcap η N es om hom hZ' t φ
  have hnumR : numR < PV := sr2lnks_numR_lt hk hL hcap hnc hη hdom hLr om hpre.size.1
  have hnP : nP < Γ.PA t := sr2lnks_nP_lt hk hL hcap hnc hη hdom hLr om hpre.pool.2.2.2.2.2.1
  obtain ⟨-, -, hJS, hnP0, -, -, hS0, -⟩ := hpre.pool
  have hPApos : 0 < Γ.PA t := by
    show 0 < Γ.PA t
    rw [sr2lnks_PA]; exact Nat.two_pow_pos _
  have hSL : sr2lvgSL numJ nP ≤ 2 * SLOTS := by
    unfold sr2lvgSL
    have : numJ / nP ≤ SLOTS := Nat.div_le_of_le_mul hJS
    omega
  have hmax : max nP (Γ.PA t) = Γ.PA t := max_eq_right hnP.le
  have hAO : sr2lnktAO Γ t (max nP (Γ.PA t)) ≤ 2 := by
    unfold sr2lnktAO
    rw [hmax, Nat.div_self hPApos]
  have hFI := sr2lnkrpc_nF_nI_le Z hZ' t
  set π' : Fin numJ → Fin (sr2lnkdNPv L (sr2lnkpN L nc) nc hcap om η N es nP) :=
    fun j => Fin.castLE (le_max_left _ _) (π j) with hπ'
  have hin : ∀ k ∈ sr2lnkrtTuAsSZGIn Γ t (sr2lnktYOf Z t fp),
      2 ^ (sr2lnktZS Γ t fp (sr2lnktYOf Z t fp) k.1 k.2.1 k.2.2).card *
        2 ^ (sr2lnktRS Γ t fp (sr2lnktYOf Z t fp) k.1 k.2.1 k.2.2).card = PV :=
    fun k hk' => sr2lnkrtTuAsSZG_in_pow hcap η N es om fp hk'
  have hout : ∀ k ∈ sr2lnkrtTuAsSZGOut Γ t (sr2lnktYOf Z t fp),
      2 ^ (sr2lnktZS Γ t fp (sr2lnktYOf Z t fp) k.1 k.2.1 k.2.2).card *
        2 ^ (sr2lnktRS Γ t fp (sr2lnktYOf Z t fp) k.1 k.2.1 k.2.2).card = PV * EV :=
    fun k hk' => sr2lnkrtTuAsSZG_out_pow hcap η N es om hk hL fp hE hk'
  have hlin := sr2lnkrtTuAsSZG_in_len_inst Z t hZ' fp
  have hlout := sr2lnkrtTuAsSZG_out_len_inst Z t fp
  have hrec := sr2lnkrtTuAsSZH_rec_nat Γ t fp (sr2lnktYOf Z t fp) inst π' 0 (L.np - 1) (nP := nP) (T := T) (I := I)
    (EV := EV) (nF := Z.nFam t) hnumR hin hout hlin hlout hFI rfl
  have hzn := fun (b : Bool) (l κ : ℕ) => sr2lnkrtTuAsSZG_zn_le hcap η N es om fp b l κ
  have hJ := sr2lnkrtTuAsSZH_totJ_nat Γ t fp (sr2lnktYOf Z t fp) inst π' 0 (L.np - 1) (nP := nP) hzn
  refine ⟨?_, ?_⟩
  · unfold sr2lnkrtTuXpV
    calc lab.nT = ∑ _τ ∈ range lab.nT, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun τ _ => by
        rw [mul_one]
        show 1 ≤ sr2lvgSL numJ nP * (sr2lnktAO Γ t (max nP (Γ.PA t)) * 2 ^ _)
        unfold sr2lvgSL sr2lnktAO
        exact Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _))
  · have h1 : sr2lnkrtTuXpV lab.cJ (fun _ => 1) lab.nT ≤
        (T * I + T * Z.nFam t) * ((2 * SLOTS) * (2 * OM)) :=
      hJ.trans (Nat.mul_le_mul (Nat.add_le_add hlin hlout) (Nat.mul_le_mul hSL (Nat.mul_le_mul hAO le_rfl)))
    refine h1.trans ?_
    have hFT : Z.nFam t ≤ T := by
      have hI1 := sr2lnkrtTuAsSZI_nI_pos Z t
      have := Nat.mul_le_mul_left (Z.nFam t) hI1
      nlinarith
    calc (T * I + T * Z.nFam t) * ((2 * SLOTS) * (2 * OM)) ≤ (T * I + T * T) * ((2 * SLOTS) * (2 * OM)) :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hFT) _)
      _ = (T * I + T * T) * (4 * SLOTS * OM) := by ring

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
# Nested kind RAM, wTups package: SZB arithmetic of the refined counts (`ModSr2LayNestedKindRamTuAsSZ8b`)

Prefix `sr2lnkrtTuAsSZH`. Agent SZ8. `sr2lnkrtTuAsSZH_tightC_of_atoms`: from SZB bounds of the atoms
`T = nTag, I = nInd, EV, PV, OM, SL, numR, capB` (one constant `M`), the natural-number bounds
`rec <= T I PV + T T (EV PV)`, `nI totJ <= 4 SL (I I T + T T) OM`, `nEdges <= T (numR capB)`, `nLm <= I`
and the exponent inequalities, the three fields of `Sr2lnkrtTuSzTightC` (constant `24 M^6`).
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lnkrtTuAsSZH_tightC_of_atoms {N : ℕ} (hN : 1 ≤ N) {M T I EV PV OM SL NR CB : ℕ}
    {a i e c o s r b E Ee : ℚ} (hM : 1 ≤ M)
    (hT : SZB N T M 0 a) (hI : SZB N I M 0 i) (hEV : SZB N EV M 0 e) (hPV : SZB N PV M 0 c)
    (hOM : SZB N OM M 0 o) (hSL : SZB N SL M 0 s) (hNR : SZB N NR M 0 r) (hCB : SZB N CB M 0 b)
    {z : Sr2lnkrtTuSz} {nEd eRec : ℕ}
    (hrec : eRec ≤ T * I * PV + T * T * (EV * PV))
    (hIJ : z.nI * z.totJ ≤ 4 * SL * (I * I * T + T * T) * OM)
    (hEd : nEd ≤ T * (NR * CB)) (hLm : z.nI ≤ I)
    (f1 : a + i + c ≤ Ee) (f2 : 2 * a + e + c ≤ Ee) (f3 : s + 2 * i + a + o ≤ E)
    (f4 : s + 2 * a + o ≤ E) (f5 : a + r + b + i ≤ E) :
    Sr2lnkrtTuSzTightC N E Ee (24 * (M : ℝ) ^ 6) z nEd eRec := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) ≤ M := by linarith
  have hmul := fun {x y : ℝ} {C D : ℝ} {K K' : ℕ} {e f : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h1 : SZB N x C K e) (h2 : SZB N y D K' f) => SZB_mul hN hx hy h1 h2
  have t0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have i0 : (0 : ℝ) ≤ I := Nat.cast_nonneg _
  have e0 : (0 : ℝ) ≤ EV := Nat.cast_nonneg _
  have p0 : (0 : ℝ) ≤ PV := Nat.cast_nonneg _
  have o0 : (0 : ℝ) ≤ OM := Nat.cast_nonneg _
  have s0 : (0 : ℝ) ≤ SL := Nat.cast_nonneg _
  have r0 : (0 : ℝ) ≤ NR := Nat.cast_nonneg _
  have b0 : (0 : ℝ) ≤ CB := Nat.cast_nonneg _
  have c4 : SZB N (4 : ℝ) 4 0 0 := SZB_const N 4 (by norm_num)
  have p3 : (M : ℝ) ^ 3 ≤ M ^ 6 := pow_le_pow_right₀ hM' (by norm_num)
  have p4 : (M : ℝ) ^ 4 ≤ M ^ 6 := pow_le_pow_right₀ hM' (by norm_num)
  have p5 : (M : ℝ) ^ 5 ≤ M ^ 6 := pow_le_pow_right₀ hM' (by norm_num)
  have p6 : (0 : ℝ) ≤ M ^ 6 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · -- nI * totJ
    have h0 : ((z.nI * z.totJ : ℕ) : ℝ) ≤
        4 * ((SL : ℝ) * (((I : ℝ) * I * T) * OM)) + 4 * ((SL : ℝ) * (((T : ℝ) * T) * OM)) := by
      calc ((z.nI * z.totJ : ℕ) : ℝ) ≤ ((4 * SL * (I * I * T + T * T) * OM : ℕ) : ℝ) := by
            exact_mod_cast hIJ
        _ = _ := by push_cast; ring
    have hIIT := hmul (by positivity) (by positivity) (hmul (by positivity) (by positivity) hI hI) hT
    have hTT := hmul (by positivity) (by positivity) hT hT
    have g1 := hmul (by positivity) (by positivity) hSL (hmul (by positivity) (by positivity) hIIT hOM)
    have g2 := hmul (by positivity) (by positivity) hSL (hmul (by positivity) (by positivity) hTT hOM)
    have g1' := SZB_mono hN (hmul (by norm_num) (by positivity) c4 g1) (K' := 0) (by norm_num)
      (f := E) (by linarith)
    have g2' := SZB_mono hN (hmul (by norm_num) (by positivity) c4 g2) (K' := 0) (by norm_num)
      (f := E) (by linarith)
    refine h0.trans (SZB_fin hN (SZB_add g1' g2') ?_ le_rfl le_rfl)
    nlinarith
  · -- nE * nLm
    intro nE nLm hnE hnLm
    have h0 : ((nE * nLm : ℕ) : ℝ) ≤ (T : ℝ) * (((NR : ℝ) * CB) * I) := by
      calc ((nE * nLm : ℕ) : ℝ) ≤ ((T * (NR * CB) * I : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_le_mul (hnE.trans hEd) (hnLm.trans hLm)
        _ = _ := by push_cast; ring
    have g := hmul (by positivity) (by positivity) hT (hmul (by positivity) (by positivity)
      (hmul (by positivity) (by positivity) hNR hCB) hI)
    have g' := SZB_mono hN g (K' := 0) (by norm_num) (f := E) (by linarith)
    refine h0.trans (SZB_fin hN g' ?_ le_rfl le_rfl)
    nlinarith
  · -- E records
    have h0 : (eRec : ℝ) ≤ (T : ℝ) * ((I : ℝ) * PV) + ((T : ℝ) * T) * ((EV : ℝ) * PV) := by
      calc (eRec : ℝ) ≤ ((T * I * PV + T * T * (EV * PV) : ℕ) : ℝ) := by exact_mod_cast hrec
        _ = _ := by push_cast; ring
    have hpp := hmul (by positivity) (by positivity) hI hPV
    have g1 := hmul (by positivity) (by positivity) hT hpp
    have hTT := hmul (by positivity) (by positivity) hT hT
    have hep := hmul (by positivity) (by positivity) hEV hPV
    have g2 := hmul (by positivity) (by positivity) hTT hep
    have g1' := SZB_mono hN g1 (K' := 0) (by norm_num) (f := Ee) (by linarith)
    have g2' := SZB_mono hN g2 (K' := 0) (by norm_num) (f := Ee) (by linarith)
    refine h0.trans (SZB_fin hN (SZB_add g1' g2') ?_ le_rfl le_rfl)
    nlinarith

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: per-block to mixed rates (`ModSr2LayNestedKindRamTuAsSZ8c`)

Prefix `sr2lnkrtTuAsSZH`. Agent SZ8. For a group rate function `c : Fin L.nb → ℚ` that is blockwise the row's `S` (resp. `h`, resp.
`B_j - w_j - k_j`), the mixed rate satisfies, at any `xs` of the domain:
* `_mixS`: `0 <= mix S` and `mix S <= B - w - k - sigma` (`B = (S.st xs).B`, `w = S.w xs`, `k = L.k xs`);
* `_mixH`: `0 <= mix h <= L.k xs`; `_mixO`: `mix (B_j - w_j - k_j) = B - w - k`, rates `>= sigma`;
* `_Kg_le`: `Kg c <= Kg c'` for `0 <= c <= c'` (so `Kg S, Kg Om <= Kg Pr`, `Kg h <= Kk`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Mix

variable {S : Sr2NodeSpec} {L : Sr2LaySpec}

theorem sr2lnkrtTuAsSZH_mix_mono (hL : Sr2LaySpecOK S L) {xs : List ℚ} (hdom : S.dom xs)
    {c c' : Fin L.nb → ℚ} (h : ∀ j, c j ≤ c' j) : L.mix xs c ≤ L.mix xs c' :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hL.lam_nonneg xs hdom j)

theorem sr2lnkrtTuAsSZH_mix_nonneg (hL : Sr2LaySpecOK S L) {xs : List ℚ} (hdom : S.dom xs)
    {c : Fin L.nb → ℚ} (h : ∀ j, 0 ≤ c j) : 0 ≤ L.mix xs c :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hL.lam_nonneg xs hdom j) (h j)






variable (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)





end Mix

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
# Nested kind RAM, wTups package: the assembly `Sr2lnkrtTuSzTightC` at the instance (`ModSr2LayNestedKindRamTuAsSZ8f`)

Prefix `sr2lnkrtTuAsSZH`. Agent SZ8.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lnkrtTuAsSZH_ofle {N : ℕ} (hN : 1 ≤ N) {x C C' : ℝ} {K : ℕ} {e : ℚ}
    (h : x ≤ sr2lcPow C K N e) (hC : C ≤ C') (hC' : 0 ≤ C') : SZB N x C' K e := by
  refine ⟨hC', h.trans ?_⟩
  unfold sr2lcPow
  have := SZB_log1 hN
  have h0 : 0 ≤ (Real.log N + 1) ^ K * (N : ℝ) ^ ((e : ℚ) : ℝ) := by positivity
  nlinarith

/-- The common constant of the refined counts. -/
noncomputable def sr2lnkrtTuAsSZHM (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℕ :=
  ⌈sr2lnkwCk L nc η⌉₊ + ⌈sr2lnkwCg (sr2lnktsHc L) nc η⌉₊ + ⌈sr2lnkwCg (sr2lnkrtTuAsSZGSr L) nc η⌉₊ +
    ⌈sr2lnkwCg (sr2lnkrtTuAsSZRr L) nc η⌉₊ + ⌈sr2lnkwCg (sr2lnkrtTuAsSZGOr L) nc η⌉₊ + 1

section Inst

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

include hk hL hset om hnc hη hηm hN hpre hom

/-- **The refined counts fit** (`Sr2lnkrtTuSzTightC`). `z` is any size record with `z.nI = nInd` and
`z.totJ = Σ cJ` (the fields of `sr2lnkrtTuAsPSz`). -/
theorem sr2lnkrtTuAsSZH_tightC {z : Sr2lnkrtTuSz}
    (hzI : z.nI = sr2lnktNI (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es))
    (hzJ : z.totJ = sr2lnkrtTuXpV (sr2lnkiLab hk hL nc om η N es inst π rd φ).cJ (fun _ => 1)
      (sr2lnkiLab hk hL nc om η N es inst π rd φ).nT) :
    Sr2lnkrtTuSzTightC N (sr2lnkraE S L η N es)
      (sr2lnkraE S L η N es - (S.st (es.map (srExchRate N))).A - η)
      (24 * (sr2lnkrtTuAsSZHM L nc η : ℝ) ^ 6) z
      (sr2lcEdges inst (fun j => Fin.castLE (le_max_left _ _) (π j))
        (sr2lnkdFrame L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es (numR := numR) π φ)).card
      (sr2lnkrtTuFiIB (sr2lnkiLab hk hL nc om η N es inst π rd φ)
        (sr2lnkiLab hk hL nc om η N es inst π rd φ).nT) := by
  have hdom := hpre.dom
  have hη0 : 0 ≤ η := hη.le
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  have hcap := sr2lnkp_caps hk hL nc
  obtain ⟨parent, tt, htt, hinv⟩ := hset _ hdom
  obtain ⟨natRec, natJ⟩ := sr2lnkrtTuAsSZH_nat hk hL nc om hnc hη0 hN hpre rd φ hom
  -- abbreviations
  set M := sr2lnkrtTuAsSZHM L nc η with hMdef
  have hM : 1 ≤ M := by unfold sr2lnkrtTuAsSZHM at hMdef; omega
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) ≤ M := by linarith
  have hcM : ∀ c : ℝ, ∀ n : ℕ, c ≤ n → n ≤ M → c ≤ M := fun c n h1 h2 =>
    h1.trans (by exact_mod_cast h2)
  have hCk : sr2lnkwCk L nc η ≤ M := hcM _ _ (Nat.le_ceil _) (by unfold sr2lnkrtTuAsSZHM at hMdef; omega)
  have hCh : sr2lnkwCg (sr2lnktsHc L) nc η ≤ M := hcM _ _ (Nat.le_ceil _) (by unfold sr2lnkrtTuAsSZHM at hMdef; omega)
  have hCs : sr2lnkwCg (sr2lnkrtTuAsSZGSr L) nc η ≤ M :=
    hcM _ _ (Nat.le_ceil _) (by unfold sr2lnkrtTuAsSZHM at hMdef; omega)
  have hCv : sr2lnkwCg (sr2lnkrtTuAsSZRr L) nc η ≤ M :=
    hcM _ _ (Nat.le_ceil _) (by unfold sr2lnkrtTuAsSZHM at hMdef; omega)
  have hCo : sr2lnkwCg (sr2lnkrtTuAsSZGOr L) nc η ≤ M :=
    hcM _ _ (Nat.le_ceil _) (by unfold sr2lnkrtTuAsSZHM at hMdef; omega)
  have aT := sr2lnkrtTuAsSZH_ofle hN1 (sr2lnkw_nTag_bound hk hL hcap hnc hη0 hN om hdom) hCk hM0
  have aI := sr2lnkrtTuAsSZH_ofle hN1 (sr2lnkrtTuAsSZG_nInd_bound hk hL hcap hnc hη0 hN om hdom) hCh hM0
  have aEV := sr2lnkrtTuAsSZH_ofle hN1 (sr2lnkrtTuAsSZG_EV_bound hk hL hnc hη0 hN hdom) hCs hM0
  have aPV := sr2lnkrtTuAsSZH_ofle hN1 (sr2lnkrtTuAsSZ_PV_bound hk hL hcap hnc hη0 hN om hdom) hCv hM0
  have aOM := sr2lnkrtTuAsSZH_ofle hN1 (sr2lnkrtTuAsSZG_OM_bound hk hL hnc hη0 hN hdom) hCo hM0
  obtain ⟨-, -, -, -, -, -, hS0, hSz⟩ := hpre.pool
  have hs0 : (0 : ℚ) ≤ S.w (es.map (srExchRate N)) - (S.st (es.map (srExchRate N))).G + η := by
    have := hinv.G_lt; linarith
  have aSL : SZB N SLOTS M 0 (S.w (es.map (srExchRate N)) - (S.st (es.map (srExchRate N))).G + η) := by
    refine sr2lnkrtTuAsSZH_ofle hN1 (C := 1) ?_ hMr hM0
    unfold sr2lcPow
    simp only [pow_zero, one_mul, mul_one]
    exact (by exact_mod_cast hSz : (SLOTS : ℝ) ≤ (srExpSizeExact N _ : ℝ)).trans
      (srExpSizeExact_le_rpow hN1 hs0)
  have hR0 : (0 : ℚ) ≤ (S.st (es.map (srExchRate N))).R + η := by have := hinv.RG; have := hinv.G_lt; have := hinv.w_lt; have := sr2LSlack_pos; linarith
  have hB0 : (0 : ℚ) ≤ (S.st (es.map (srExchRate N))).B + η := by have := hinv.B_gt; have := sr2LSlack_pos; linarith
  have aNR : SZB N numR M 0 ((S.st (es.map (srExchRate N))).R + η) := by
    refine sr2lnkrtTuAsSZH_ofle hN1 (C := 1) ?_ hMr hM0
    unfold sr2lcPow
    simp only [pow_zero, one_mul, mul_one]
    exact (Nat.cast_le.2 hpre.size.1).trans (srExpSizeExact_le_rpow hN1 hR0)
  have aCB : SZB N inst.capB M 0 ((S.st (es.map (srExchRate N))).B + η) := by
    refine sr2lnkrtTuAsSZH_ofle hN1 (C := 1) ?_ hMr hM0
    unfold sr2lcPow
    simp only [pow_zero, one_mul, mul_one]
    exact (Nat.cast_le.2 hpre.size.2.2.2.2).trans (srExpSizeExact_le_rpow hN1 hB0)
  -- the edge count
  have hEdge : (sr2lcEdges inst (fun j => Fin.castLE (le_max_left _ _) (π j))
        (sr2lnkdFrame L (sr2lnkpN L nc) nc hcap om η N es (numR := numR) π φ)).card ≤
      (sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om).nTag (sr2lnksT L nc η N es) *
        (numR * inst.capB) := by
    have hkey := sr2lnkw_keycls L hcap η N es om (numR := numR) π φ
    exact (sr2lnkti_edges_card inst _ _).trans (sr2lnkw_edges_le inst _ _ _ hkey)
  -- exponent arithmetic
  obtain ⟨hKk, hηδ, hKv⟩ := sr2lnkrtTuAsSZ_eta_small hk hL hη hηm
  have hSlt := sr2lnkrtTuAsSZG_mix_S_lt hk hL hnc hdom
  have hmixO := sr2lnkrtTuAsSZG_mixO hL hdom
  have hrates := sr2lnkrtTuAsSZG_rates hk hL hnc
  have hhc := fun j => sr2lnkts_h_cnt hk hL nc j
  have hm0 : 0 ≤ L.mix (es.map (srExchRate N)) (sr2lnktsHc L) :=
    sr2lnkrtTuAsSZH_mix_nonneg hL hdom fun j => (hhc j).1
  have hmk : L.mix (es.map (srExchRate N)) (sr2lnktsHc L) ≤ L.k (es.map (srExchRate N)) :=
    sr2lnkrtTuAsSZH_mix_mono hL hdom (c' := fun j => sr2stBlockK (L.blk j)) fun j => (hhc j).2.1
  have hS0' : 0 ≤ L.mix (es.map (srExchRate N)) (sr2lnkrtTuAsSZGSr L) :=
    sr2lnkrtTuAsSZH_mix_nonneg hL hdom fun j => (hrates j).2.2.1
  have hKgI : sr2lnkwKg (sr2lnktsHc L) ≤ sr2lnkwKk L :=
    sr2lnkrtTuAsSZG_Kg_le (sr2lnktsHc L) (fun j => sr2stBlockK (L.blk j)) (fun j => (hhc j).1)
      (fun j => (hhc j).2.1) (sr2lnksDel_pos hk hL).le
  have hKgS := sr2lnkrtTuAsSZG_Kg_S_le hk hL hnc
  have hKgO := sr2lnkrtTuAsSZG_Kg_O_le hk hL hnc
  have hσ0 := sr2LSlack_pos
  have hσ1 : sr2LSlack ≤ 1 / 100 := by sr2_slack
  have hq : ∀ K : ℕ, 0 ≤ (K : ℚ) * η := fun K => mul_nonneg (Nat.cast_nonneg _) hη0
  have hmulle : ∀ K K' : ℕ, K ≤ K' → (K : ℚ) * η ≤ (K' : ℚ) * η := fun K K' h =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) hη0
  have hKv' : (sr2lnkwKg (sr2lnkrtTuAsSZRr L) : ℚ) * η ≤ (sr2lnkwKr L : ℚ) * η - 2 * η + sr2LSlack / 32 := by
    have e : ((sr2lnkwKr L : ℚ) - 2) * η = (sr2lnkwKr L : ℚ) * η - 2 * η := by ring
    linarith
  have key := sr2lnkrtTuAsSZH_arith (S.st (es.map (srExchRate N))).A (S.st (es.map (srExchRate N))).B
    (S.st (es.map (srExchRate N))).R (S.st (es.map (srExchRate N))).G (S.d (es.map (srExchRate N)))
    (S.w (es.map (srExchRate N))) (L.k (es.map (srExchRate N)))
    (L.mix (es.map (srExchRate N)) (sr2lnktsHc L)) (L.mix (es.map (srExchRate N)) (sr2lnkrtTuAsSZGSr L))
    tt η sr2LSlack ((sr2lnkzKq L : ℚ) * η) ((sr2lnkwKk L : ℚ) * η) ((sr2lnkwKg (sr2lnkwPr L) : ℚ) * η)
    ((sr2lnkwKr L : ℚ) * η) ((sr2lnkwKg (sr2lnktsHc L) : ℚ) * η)
    ((sr2lnkwKg (sr2lnkrtTuAsSZGSr L) : ℚ) * η) ((sr2lnkwKg (sr2lnkrtTuAsSZGOr L) : ℚ) * η)
    ((sr2lnkwKg (sr2lnkrtTuAsSZRr L) : ℚ) * η) hσ0 hσ1 hinv.dk hinv.k_pos hinv.d_pos hinv.w_lt hinv.A_gt
    hinv.B_gt hinv.RG htt hinv.G_nonneg hinv.G_lt hη (hq _) (hq _) (hq _) (hq _) (hq _) (hq _) (hq _) (hq _)
    hKk (by have := hmulle _ _ hKgI; linarith) (hmulle _ _ hKgS) (hmulle _ _ hKgO) hKv' hm0 hmk hS0'
    (by have := hmixO; linarith [hSlt, hmixO])
  have hE : sr2lnkraE S L η N es = (S.st (es.map (srExchRate N))).R + (S.st (es.map (srExchRate N))).A +
      (S.st (es.map (srExchRate N))).B - S.d (es.map (srExchRate N)) +
      (((sr2lnkzKq L : ℚ) * η) + ((sr2lnkwKk L : ℚ) * η) + ((sr2lnkwKg (sr2lnkwPr L) : ℚ) * η) + 9 * η +
        ((sr2lnkwKr L : ℚ) * η)) := by
    unfold sr2lnkraE sr2lnkwKeta
    push_cast
    simp only [sr2fsF]
    ring
  obtain ⟨f1, f2, f3, f4, f5⟩ := key
  refine sr2lnkrtTuAsSZH_tightC_of_atoms hN1 hM aT aI aEV aPV aOM aSL aNR aCB (z := z) natRec
    (by rw [hzI, hzJ]; exact natJ) hEdge hzI.le ?_ ?_ ?_ ?_ ?_
  · rw [hE]; linarith
  · rw [hE]; linarith
  · rw [hE, hmixO]; linarith
  · rw [hE, hmixO]; linarith
  · rw [hE]; linarith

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
# Nested kind RAM, wTups package: size bounds of the back end / tail counts, part a (`ModSr2LayNestedKindRamTuAsSZ4a`)

Prefix `sr2lnkrtTuAsSZD`. Agent SZ4.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Gen

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)
  (hQ : ∀ b κ, sr2lnktQ Γ t fp Y b κ ⊆ Γ.nktReal t)

include hQ in
theorem sr2lnkrtTuAsSZD_ZRN_card (b : Bool) (l κ : ℕ) :
    (sr2lnktZS Γ t fp Y b l κ).card + (sr2lnktRS Γ t fp Y b l κ).card + (sr2lnktNS Γ t fp Y b l κ).card ≤
      (Γ.nktReal t).card := by
  have h1 : (sr2lnktZS Γ t fp Y b l κ).card + (sr2lnktRS Γ t fp Y b l κ).card =
      (sr2lnktQ Γ t fp Y b κ).card := by
    unfold sr2lnktZS sr2lnktRS
    exact Finset.card_sdiff_add_card_inter _ _
  have h2 : (sr2lnktNS Γ t fp Y b l κ).card ≤ ((Γ.nktReal t) \ sr2lnktQ Γ t fp Y b κ).card := by
    refine Finset.card_le_card fun p hp => ?_
    unfold sr2lnktNS at hp
    obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 hp
    exact Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 h3).1, h4⟩
  have h3 := Finset.card_sdiff_add_card_eq_card (hQ b κ)
  omega

include hQ in
theorem sr2lnkrtTuAsSZD_ZRN_le (hReal : 2 ^ (Γ.nktReal t).card ≤ Γ.PV t * Γ.PA t) (b : Bool) (l κ : ℕ) :
    2 ^ (sr2lnktZS Γ t fp Y b l κ).card * 2 ^ (sr2lnktRS Γ t fp Y b l κ).card *
      2 ^ (sr2lnktNS Γ t fp Y b l κ).card ≤ Γ.PV t * Γ.PA t := by
  rw [← pow_add, ← pow_add]
  exact (Nat.pow_le_pow_right two_pos (sr2lnkrtTuAsSZD_ZRN_card Γ t fp Y hQ b l κ)).trans hReal

end Gen

section Sum

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)
  (hQ : ∀ b κ, sr2lnktQ Γ t fp Y b κ ⊆ Γ.nktReal t)
  (hReal : 2 ^ (Γ.nktReal t).card ≤ Γ.PV t * Γ.PA t)
  {numR numI numJ w nP nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (pIn pOut : ℕ)

include hQ hReal in
/-- `Σ_τ cR τ * cJ τ ≤ |pairs| * (SL * (AO * (PA * (numR + PV))))`. -/
theorem sr2lnkrtTuAsSZD_sumRJ :
    ∑ τ ∈ range (sr2lnktLab Γ t fp Y inst π
        (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) pIn pOut nP).nT,
      (sr2lnktLab Γ t fp Y inst π (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) pIn pOut nP).cR τ *
      (sr2lnktLab Γ t fp Y inst π (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) pIn pOut nP).cJ τ ≤
      (sr2lnktPairs Γ t Y).length *
        (sr2lvgSL numJ nP * (sr2lnktAO Γ t nPv * (Γ.PA t * (numR + Γ.PV t)))) := by
  have h := sr2lnkrtTuAsSZ_pair_sum Γ t fp Y (nP := nP) inst π
    (fun k => (2 ^ (sr2lnktRS Γ t fp Y k.1 k.2.1 k.2.2).card * (numR / Γ.PV t + 1)) *
      (sr2lvgSL numJ nP * (sr2lnktAO Γ t nPv * 2 ^ (sr2lnktNS Γ t fp Y k.1 k.2.1 k.2.2).card)))
    (sr2lvgSL numJ nP * (sr2lnktAO Γ t nPv * (Γ.PA t * (numR + Γ.PV t)))) (fun k _ => by
      have h2 := sr2lnkrtTuAsSZD_ZRN_le Γ t fp Y hQ hReal k.1 k.2.1 k.2.2
      have h3 : Γ.PV t * (numR / Γ.PV t) ≤ numR := Nat.mul_div_le _ _
      have h4 : (Γ.PV t * Γ.PA t) * (numR / Γ.PV t + 1) ≤ Γ.PA t * (numR + Γ.PV t) := by
        calc (Γ.PV t * Γ.PA t) * (numR / Γ.PV t + 1) = Γ.PA t * (Γ.PV t * (numR / Γ.PV t) + Γ.PV t) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      calc 2 ^ (sr2lnktZS Γ t fp Y k.1 k.2.1 k.2.2).card *
            ((2 ^ (sr2lnktRS Γ t fp Y k.1 k.2.1 k.2.2).card * (numR / Γ.PV t + 1)) *
              (sr2lvgSL numJ nP * (sr2lnktAO Γ t nPv * 2 ^ (sr2lnktNS Γ t fp Y k.1 k.2.1 k.2.2).card)))
          = (sr2lvgSL numJ nP * sr2lnktAO Γ t nPv) *
            ((2 ^ (sr2lnktZS Γ t fp Y k.1 k.2.1 k.2.2).card * 2 ^ (sr2lnktRS Γ t fp Y k.1 k.2.1 k.2.2).card *
              2 ^ (sr2lnktNS Γ t fp Y k.1 k.2.1 k.2.2).card) * (numR / Γ.PV t + 1)) := by ring
        _ ≤ (sr2lvgSL numJ nP * sr2lnktAO Γ t nPv) * ((Γ.PV t * Γ.PA t) * (numR / Γ.PV t + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
        _ ≤ (sr2lvgSL numJ nP * sr2lnktAO Γ t nPv) * (Γ.PA t * (numR + Γ.PV t)) :=
            Nat.mul_le_mul_left _ h4
        _ = _ := by ring)
  exact h

end Sum

/-- **The tight bounds of the crude-able back end counts** (`Form A`, `≤ C N^E`): `nU = Σ cR nLab`, `nSE = Σ cR`,
`nSL = Σ cR cJ`. Fields for the refined counts are in SZ5's structure. -/
structure Sr2lnkrtTuSzTightB (N : ℕ) (E : ℚ) (C : ℝ) (nU nSE nSL : ℕ) : Prop where
  nU : (nU : ℝ) ≤ sr2lcPow C 0 N E
  nSE : (nSE : ℝ) ≤ sr2lcPow C 0 N E
  nSL : (nSL : ℝ) ≤ sr2lcPow C 0 N E

/-- **`_of_atoms`**: the three bounds from natural-number bounds in the atoms `T PA PV SL` (as in `SZ1.._tight_of_atoms`):
`nU ≤ totW * nI`-style product `T^3 PA PV`, `nSE ≤ T^2 PA PV`, `nSL ≤ T^2 SL PA PV`, with exponent facts `f1 f2 f4`. -/
theorem sr2lnkrtTuAsSZD_tightB_of_atoms {N : ℕ} (hN : 1 ≤ N) {M T PA PV SL nU nSE nSL : ℕ}
    {a b c s E : ℚ} (hM : 1 ≤ M)
    (hT : SZB N T M 0 a) (hPA : SZB N PA M 0 b) (hPV : SZB N PV M 0 c) (hSL : SZB N SL M 0 s)
    (hU : nU ≤ 2 * T ^ 2 * (PA * (2 * PV)) * T) (hSE : nSE ≤ 2 * T ^ 2 * (PA * (2 * PV)))
    (hJ : nSL ≤ 2 * T ^ 2 * ((2 * SL) * (2 * (PA * (2 * PV)))))
    (f1 : 3 * a + b + c ≤ E) (f2 : 2 * a + b + c ≤ E) (f4 : 2 * a + s + c + b ≤ E) :
    Sr2lnkrtTuSzTightB N E (24 * (M : ℝ) ^ 6) nU nSE nSL := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) ≤ M := by linarith
  have t0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have pa0 : (0 : ℝ) ≤ PA := Nat.cast_nonneg _
  have pv0 : (0 : ℝ) ≤ PV := Nat.cast_nonneg _
  have s0 : (0 : ℝ) ≤ SL := Nat.cast_nonneg _
  have hmul := fun {x y : ℝ} {C D : ℝ} {K K' : ℕ} {e f : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h1 : SZB N x C K e) (h2 : SZB N y D K' f) => SZB_mul hN hx hy h1 h2
  have hpp : SZB N ((PA : ℝ) * PV) _ _ _ := hmul pa0 pv0 hPA hPV
  have c4 : SZB N (4 : ℝ) 4 0 0 := SZB_const N 4 (by norm_num)
  have c16 : SZB N (16 : ℝ) 16 0 0 := SZB_const N 16 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have h0 : ((nU : ℕ) : ℝ) ≤ 4 * ((T : ℝ) * ((T : ℝ) * ((T : ℝ) * ((PA : ℝ) * PV)))) := by
      calc ((nU : ℕ) : ℝ) ≤ ((2 * T ^ 2 * (PA * (2 * PV)) * T : ℕ) : ℝ) := by exact_mod_cast hU
        _ = _ := by push_cast; ring
    have h1 := hmul (by positivity) (by positivity) hT (hmul (by positivity) (by positivity) hT
      (hmul (by positivity) (by positivity) hT hpp))
    have h2 := hmul (by norm_num) (by positivity) c4 h1
    refine h0.trans (SZB_fin hN h2 ?_ (by norm_num) (by linarith))
    calc (4 : ℝ) * ((M : ℝ) * ((M : ℝ) * ((M : ℝ) * ((M : ℝ) * (M : ℝ))))) = 4 * (M : ℝ) ^ 5 := by ring
      _ ≤ _ := sr2lnkrtTuAsSZ_cle hM' (by norm_num) (by norm_num) (by norm_num)
  · have h0 : ((nSE : ℕ) : ℝ) ≤ 4 * ((T : ℝ) * ((T : ℝ) * ((PA : ℝ) * PV))) := by
      calc ((nSE : ℕ) : ℝ) ≤ ((2 * T ^ 2 * (PA * (2 * PV)) : ℕ) : ℝ) := by exact_mod_cast hSE
        _ = _ := by push_cast; ring
    have h1 := hmul (by positivity) (by positivity) hT (hmul (by positivity) (by positivity) hT hpp)
    have h2 := hmul (by norm_num) (by positivity) c4 h1
    refine h0.trans (SZB_fin hN h2 ?_ (by norm_num) (by linarith))
    calc (4 : ℝ) * ((M : ℝ) * ((M : ℝ) * ((M : ℝ) * (M : ℝ)))) = 4 * (M : ℝ) ^ 4 := by ring
      _ ≤ _ := sr2lnkrtTuAsSZ_cle hM' (by norm_num) (by norm_num) (by norm_num)
  · have h0 : ((nSL : ℕ) : ℝ) ≤ 16 * ((T : ℝ) * ((T : ℝ) * ((SL : ℝ) * ((PA : ℝ) * PV)))) := by
      calc ((nSL : ℕ) : ℝ) ≤ ((2 * T ^ 2 * ((2 * SL) * (2 * (PA * (2 * PV)))) : ℕ) : ℝ) := by exact_mod_cast hJ
        _ = _ := by push_cast; ring
    have h1 := hmul (by positivity) (by positivity) hT (hmul (by positivity) (by positivity) hT
      (hmul (by positivity) (by positivity) hSL hpp))
    have h2 := hmul (by norm_num) (by positivity) c16 h1
    refine h0.trans (SZB_fin hN h2 ?_ (by norm_num) (by linarith))
    calc (16 : ℝ) * ((M : ℝ) * ((M : ℝ) * ((M : ℝ) * ((M : ℝ) * (M : ℝ))))) = 16 * (M : ℝ) ^ 5 := by ring
      _ ≤ _ := sr2lnkrtTuAsSZ_cle hM' (by norm_num) (by norm_num) (by norm_num)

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
# Nested kind RAM, wTups package: instance bounds of the crude back-end counts (`ModSr2LayNestedKindRamTuAsSZ6a`)

Prefix `sr2lnkrtTuAsSZF`. Agent SZ6.
-/


namespace APSPResearch.Modular.SharedRows

open Finset

section Gen

theorem sr2lnkrtTuAsSZF_FiIB_le {numR numJ nPv : ℕ} (lab : Sr2ltmLab numR numJ nPv) (m : ℕ)
    (h : ∀ τ, lab.nLab τ ≤ m) (n : ℕ) :
    sr2lnkrtTuFiIB lab n ≤ sr2lnkrtTuXpV lab.cR (fun _ => 1) n * m := by
  unfold sr2lnkrtTuFiIB sr2lnkrtTuXpV
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun τ _ => by rw [mul_one]; exact Nat.mul_le_mul_left _ (h τ)

theorem sr2lnkrtTuAsSZF_FeRB_eq {numR numJ nPv : ℕ} (lab : Sr2ltmLab numR numJ nPv) (n : ℕ) :
    sr2lnkrtTuFeRB lab n = sr2lnkrtTuXpV lab.cR (fun _ => 1) n := by
  unfold sr2lnkrtTuFeRB sr2lnkrtTuXpV
  simp

theorem sr2lnkrtTuAsSZF_nI_pos {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent}
    (Z : Sr2lnkdSplit Γ) (t : ℕ) : 1 ≤ sr2lnktNI Z t := by
  unfold sr2lnktNI
  refine sr2lnkrtTuAsSZ_prod_pos fun x hx => ?_
  unfold sr2lnklBs at hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact sr2lnklR_pos _ _ _ _ _

end Gen

section Inst

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (hset : Sr2StepSetup S L) (nc : ℕ) (om : Sr2lnkxOm L nc) (hnc : 0 < nc) {η : ℚ} (hη : 0 < η)
  (hηm : η ≤ sr2lnkEmax L) {N : ℕ} (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
  {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
  {csr : SrListCsr inst μ} {lim : Light.Limits} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}
  (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE)
  (rd : Sr2lcRd numI w)
  (φ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es) →
    Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es))
  {cn : ℕ → ℕ} {nE nB nI nF nPv : ℕ}

include hk hL om hnc hη hN hpre

/-- **The natural-number bounds** of `nU = FiIB`, `nSE = FeRB`, `nSL = FeSB`. -/
theorem sr2lnkrtTuAsSZF_nat :
    let lab := sr2lnkiLab hk hL nc om η N es inst π rd φ
    let T := (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es)
    let PA := (sr2lnkreΓ hk hL nc om η N es).PA (sr2lnksT L nc η N es)
    let PV := (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es)
    sr2lnkrtTuFiIB lab lab.nT ≤ (2 * T ^ 2) * (PA * (2 * PV)) * T ∧
      sr2lnkrtTuFeRB lab lab.nT ≤ (2 * T ^ 2) * (PA * (2 * PV)) ∧
      sr2lnkrtTuFeSB lab lab.nT ≤ (2 * T ^ 2) * ((2 * SLOTS) * (2 * (PA * (2 * PV)))) := by
  intro lab T PA PV
  have hdom := hpre.dom
  have hη0 : 0 ≤ η := hη.le
  have hLr := sr2lnkq_Lr hk hL nc hη0 hN
  have hcap := sr2lnkp_caps hk hL nc
  set Γ := sr2lnkreΓ hk hL nc om η N es with hΓ
  set t := sr2lnksT L nc η N es with ht
  set Z := sr2lnkreZ hk hL nc om η N es with hZ
  set fp := Z.fp t φ with hfp
  set Y := sr2lnkreY hk hL nc om η N es φ with hY
  have hQ : ∀ b κ, sr2lnktQ Γ t fp Y b κ ⊆ Γ.nktReal t := fun b κ =>
    sr2lnkrtTuAsSZ_Q_real_inst Z t fp b κ
  have hReal : 2 ^ (Γ.nktReal t).card ≤ Γ.PV t * Γ.PA t :=
    sr2lnkrtTuAsSZ_real_le L (sr2lnkpN L nc) nc hcap η N es om t
  have hpairs : (sr2lnktPairs Γ t Y).length ≤ 2 * T ^ 2 :=
    sr2lnkrtTuAsSZ_pairs_len Γ t Y (m := T) (sr2lnkrtTuAsSZ_tags_len Γ t Z).le
  have hnumR : numR < PV := sr2lnks_numR_lt hk hL hcap hnc hη0 hdom hLr om hpre.size.1
  have hnP : nP < PA := sr2lnks_nP_lt hk hL hcap hnc hη0 hdom hLr om hpre.pool.2.2.2.2.2.1
  obtain ⟨-, -, hJS, hnP0, -, -, hS0, -⟩ := hpre.pool
  have hPApos : 0 < PA := by
    show 0 < Γ.PA t
    rw [sr2lnks_PA]; exact Nat.two_pow_pos _
  have hSL : sr2lvgSL numJ nP ≤ 2 * SLOTS := by
    unfold sr2lvgSL
    have : numJ / nP ≤ SLOTS := Nat.div_le_of_le_mul hJS
    omega
  have hmax : max nP PA = PA := max_eq_right hnP.le
  have hAO : sr2lnktAO Γ t (max nP PA) ≤ 2 := by
    unfold sr2lnktAO
    rw [hmax, Nat.div_self hPApos]
  set π' : Fin numJ → Fin (sr2lnkdNPv L (sr2lnkpN L nc) nc hcap om η N es nP) :=
    fun j => Fin.castLE (le_max_left _ _) (π j) with hπ'
  have hW := sr2lnkrtTuAsSZ_totW Γ t fp Y hQ hReal inst π' 0 (L.np - 1) (nP := nP)
  have hRJ := sr2lnkrtTuAsSZD_sumRJ Γ t fp Y hQ hReal inst π' 0 (L.np - 1) (nP := nP)
  have hFI := sr2lnkrpc_nF_nI_le Z (fun g => sr2lnkt_split_hZ hk hL _ _ hcap η N es om g) t
  have hF1 := sr2lnkrtTuAsSZ_nFam_pos Z t
  have hI1 := sr2lnkrtTuAsSZF_nI_pos Z t
  have hIT : sr2lnktNI Z t ≤ T := (Nat.le_mul_of_pos_left _ hF1).trans hFI
  have hWb : sr2lnkrtTuXpV lab.cR (fun _ => 1) lab.nT ≤ (2 * T ^ 2) * (PA * (2 * PV)) :=
    calc sr2lnkrtTuXpV lab.cR (fun _ => 1) lab.nT ≤ (sr2lnktPairs Γ t Y).length * (PA * (numR + PV)) := hW
      _ ≤ (2 * T ^ 2) * (PA * (2 * PV)) :=
        Nat.mul_le_mul hpairs (Nat.mul_le_mul_left _ (by omega))
  refine ⟨?_, ?_, ?_⟩
  · have h1 := sr2lnkrtTuAsSZF_FiIB_le lab (sr2lnktNI Z t) (fun τ => by
      have : lab.nLab τ ≤ max Y.nInd 1 := sr2lnkrtTuFn_nLab_le Γ t fp Y inst π'
        (sr2lnkdFrame L (sr2lnkpN L nc) nc hcap om η N es (numR := numR) π φ) 0 (L.np - 1) nP τ
      refine this.trans ?_
      show max (sr2lnktNI Z t) 1 ≤ sr2lnktNI Z t
      omega) lab.nT
    exact h1.trans (Nat.mul_le_mul hWb hIT)
  · rw [sr2lnkrtTuAsSZF_FeRB_eq]; exact hWb
  · calc sr2lnkrtTuFeSB lab lab.nT ≤ (sr2lnktPairs Γ t Y).length *
          (sr2lvgSL numJ nP * (sr2lnktAO Γ t (sr2lnkdNPv L (sr2lnkpN L nc) nc hcap om η N es nP) *
            (PA * (numR + PV)))) := hRJ
      _ ≤ (2 * T ^ 2) * ((2 * SLOTS) * (2 * (PA * (2 * PV)))) := by
        refine Nat.mul_le_mul hpairs (Nat.mul_le_mul hSL (Nat.mul_le_mul hAO
          (Nat.mul_le_mul_left _ (by omega))))

include hset hηm

/-- **The tight bounds of the crude back-end counts at the instance**: with `lab = sr2lnkiLab ..` (the labelling of
`z = sr2lnkrtTuAsPSz lab cn nE nB nI nF numJ nP nPv`), `nU = FiIB lab lab.nT`, `nSE = FeRB lab lab.nT`, `nSL = FeSB lab lab.nT`
satisfy `≤ 24 M^6 N^E`, `E = sr2lnkraE S L η N es`. -/
theorem sr2lnkrtTuAsSZF_tightB_inst :
    let lab := sr2lnkiLab hk hL nc om η N es inst π rd φ
    Sr2lnkrtTuSzTightB N (sr2lnkraE S L η N es) (24 * (sr2lnkrtTuAsSZM L nc η : ℝ) ^ 6)
      (sr2lnkrtTuFiIB lab lab.nT) (sr2lnkrtTuFeRB lab lab.nT) (sr2lnkrtTuFeSB lab lab.nT) := by
  intro lab
  have hdom := hpre.dom
  have hη0 : 0 ≤ η := hη.le
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  have hcap := sr2lnkp_caps hk hL nc
  have hLr := sr2lnkq_Lr hk hL nc hη0 hN
  obtain ⟨_parent, tt, htt, hinv⟩ := hset _ hdom
  have hnat := sr2lnkrtTuAsSZF_nat hk hL nc om hnc hη hN hpre rd φ
  dsimp only at hnat
  obtain ⟨n1, n2, n3⟩ := hnat
  obtain ⟨f1, f2, f4, f5, f6⟩ := sr2lnkrtTuAsSZ_facts hk hL hset hη hηm hdom (N := N) (es := es)
  set M := sr2lnkrtTuAsSZM L nc η with hMdef
  have hMu : M = ⌈sr2lnkwCk L nc η⌉₊ + ⌈sr2lnkwCg (sr2lnkwPr L) nc η⌉₊ +
      ⌈sr2lnkwCg (sr2lnkrtTuAsSZRr L) nc η⌉₊ + 2 * sr2lnkvKt L η * (L.nb * (L.nb * sr2lnkB L)) + 1 := rfl
  have hM : 1 ≤ M := by omega
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) ≤ M := by linarith
  have hCk : sr2lnkwCk L nc η ≤ M := by
    have := Nat.le_ceil (sr2lnkwCk L nc η)
    have h2 : ⌈sr2lnkwCk L nc η⌉₊ ≤ M := by omega
    exact this.trans (by exact_mod_cast h2)
  have hCp : sr2lnkwCg (sr2lnkwPr L) nc η ≤ M := by
    have := Nat.le_ceil (sr2lnkwCg (sr2lnkwPr L) nc η)
    have h2 : ⌈sr2lnkwCg (sr2lnkwPr L) nc η⌉₊ ≤ M := by omega
    exact this.trans (by exact_mod_cast h2)
  have hCv : sr2lnkwCg (sr2lnkrtTuAsSZRr L) nc η ≤ M := by
    have := Nat.le_ceil (sr2lnkwCg (sr2lnkrtTuAsSZRr L) nc η)
    have h2 : ⌈sr2lnkwCg (sr2lnkrtTuAsSZRr L) nc η⌉₊ ≤ M := by omega
    exact this.trans (by exact_mod_cast h2)
  -- atoms
  have aT := SZB_ofle hN1 (sr2lnkw_nTag_bound hk hL hcap hnc hη0 hN om hdom) hCk hM0
  have aPA := SZB_ofle hN1 (sr2lnkw_PA_bound hk hL hcap hnc hη0 hN om hdom) hCp hM0
  have aPV := SZB_ofle hN1 (sr2lnkrtTuAsSZ_PV_bound hk hL hcap hnc hη0 hN om hdom) hCv hM0
  obtain ⟨-, -, -, -, -, -, hS0, hSz⟩ := hpre.pool
  have hs0 : (0 : ℚ) ≤ S.w (es.map (srExchRate N)) - (S.st (es.map (srExchRate N))).G + η := by
    have := hinv.G_lt; linarith
  have aSL : SZB N SLOTS M 0 (sr2lnkrtTuAsSZes S L η N es) := by
    refine SZB_ofle hN1 (C := 1) ?_ hMr hM0
    unfold sr2lcPow
    simp only [pow_zero, one_mul, mul_one]
    exact (by exact_mod_cast hSz : (SLOTS : ℝ) ≤ (srExpSizeExact N _ : ℝ)).trans
      (srExpSizeExact_le_rpow hN1 hs0)
  exact sr2lnkrtTuAsSZD_tightB_of_atoms hN1 hM aT aPA aPV aSL n1 n2 n3 f1 f2 f4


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
# Nested kind RAM, wTups tail: `ed lo hi lv ph` from memory (`ModSr2LayNestedKindRamTuTlEnt`)

Prefix `sr2lnkrtTuTlEnt`. The entry-table fields of `Sr2lnkrtTuBeIn` are DEFINED from the memory `μ` after the `Et` stage and the
`TlCz` copy stages:
* `ed q f := sr2lnkrtTuEtV row R0 nLm cZ DUMJ (9 q + f)` (cell `EDG + 9 q + f`), `row q c` = word `c` of the sorted row `q` (`TlSort_cell`);
* `lo q := (μ (LOFF + ed q 0 * numJ + ed q 1)).toNat`, `hi q := (μ (LOFF + ed q 0 * numJ + ed q 1 + 1)).toNat`
  (`LOFF` = `TlCz` of `csr.L_OFF`, `nC = numR * numJ + 1`, two zero cells; `DUMJ = numR * numJ + 1`);
* `lv a := μ (LVAL + a)` (`TlCz` of `csr.L_VAL`, `nC = lOff (numR * numJ)`), `ph c := μ (PH + c)` (`TlCz` of the `ξ` table, `nC = cZ`, so cell `cZ` is `0 = ψ cZ`).
**`sr2lnkrtTuTlEnt_hL`, `_hlv`, `_hph`, `_hok`, `_hdum`, `_hRL`** give the corresponding `Sr2lnkrtTuBeIn` fields.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {numR numI numJ w nPv : ℕ}

/-- `ed`. -/
def sr2lnkrtTuTlEntEd (row : ℕ → ℕ → ℕ) (R0 nLm cZ DUMJ q f : ℕ) : ℕ :=
  sr2lnkrtTuEtV row R0 nLm cZ DUMJ (9 * q + f)

/-- `lo`. -/
def sr2lnkrtTuTlEntLo (μ : ℕ → ℤ) (LOFF numJ : ℕ) (ed : ℕ → ℕ → ℕ) (q : ℕ) : ℕ :=
  (μ (LOFF + ed q 0 * numJ + ed q 1)).toNat

/-- `hi`. -/
def sr2lnkrtTuTlEntHi (μ : ℕ → ℤ) (LOFF numJ : ℕ) (ed : ℕ → ℕ → ℕ) (q : ℕ) : ℕ :=
  (μ (LOFF + ed q 0 * numJ + ed q 1 + 1)).toNat

section

variable {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0)
  {lab : Sr2ltmLab numR numJ nPv} {π : Fin numJ → Fin nPv} {F : Sr2lcFrame numR numJ nPv}
  {X : ℕ → Sr2lcEdge numR numJ nPv} {n nP : ℕ} {row : ℕ → ℕ → ℕ}

/-- The memory facts of the `LOFF` table (a `TlCz` copy of `L_OFF` plus two zero cells). -/
structure Sr2lnkrtTuTlEntL (μ : ℕ → ℤ) (LOFF : ℕ) : Prop where
  hcp : ∀ p ≤ numR * numJ, μ (LOFF + p) = μ0 (csr.L_OFF + p)
  hz1 : μ (LOFF + (numR * numJ + 1)) = 0
  hz2 : μ (LOFF + (numR * numJ + 1) + 1) = 0

theorem sr2lnkrtTuTlEnt_idx (x : Sr2lcEdge numR numJ nPv) : x.1.val * numJ + x.2.1.val < numR * numJ := by
  have h1 := x.1.isLt
  have h2 := x.2.1.isLt
  have : (x.1.val + 1) * numJ ≤ numR * numJ := Nat.mul_le_mul_right _ h1
  rw [add_mul] at this; omega

/-- **Real rows**: the entry words, the `L` slice and the `ph` values. -/
theorem sr2lnkrtTuTlEnt_hok {μ : ℕ → ℤ} {LOFF PH R0 nLm cZ : ℕ} {ξ ψ : ℕ → ZMod (2 ^ w)}
    (hrow : ∀ q < n, ∀ c, row q c = (sr2lnkrtTuEwRow lab π F nP (X q)).getD c 0)
    (hmono : ∀ q q', q ≤ q' → q' < n → sr2lnkrtTuFeK lab (X q) ≤ sr2lnkrtTuFeK lab (X q'))
    (hL : Sr2lnkrtTuTlEntL csr μ LOFF)
    (hPH : ∀ c < cZ, μ (PH + c) = ((ξ c).val : ℤ)) (hPZ : μ (PH + cZ) = 0) (hψ : ψ cZ = 0)
    (hcls : ∀ q < n, (F.cls ((X q).1, π (X q).2.1)).val < cZ)
    {q : ℕ} (hq : q < n) (hok : sr2lnkrtTuFeOk lab X q) :
    (∀ f < 9, sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) q f =
      (sr2lnkrtTuLmW π F (sr2lnkrtTuFeE lab X R0 nLm cZ q)).getD f 0) ∧
    sr2lnkrtTuTlEntLo μ LOFF numJ (sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1)) q =
      sr2lkrtLo csr (X q) ∧
    sr2lnkrtTuTlEntHi μ LOFF numJ (sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1)) q =
      sr2lkrtHi csr (X q) ∧
    μ (PH + sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) q 7) =
      (((ξ (F.cls ((X q).1, π (X q).2.1)).val).val : ℕ) : ℤ) ∧
    μ (PH + sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) q 8) = (((ψ cZ).val : ℕ) : ℤ) := by
  have hed := sr2lnkrtTuEw_ok (R0 := R0) (nLm := nLm) (cZ := cZ) (DUMJ := numR * numJ + 1) hrow hmono hq hok
  have e0 : sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) q 0 = (X q).1.val := by
    have := hed 0 (by norm_num)
    unfold sr2lnkrtTuTlEntEd; simpa [sr2lnkrtTuLmW, sr2lnkrtTuFeE] using this
  have e1 : sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) q 1 = (X q).2.1.val := by
    have := hed 1 (by norm_num)
    unfold sr2lnkrtTuTlEntEd; simpa [sr2lnkrtTuLmW, sr2lnkrtTuFeE] using this
  have e7 : sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) q 7 = (F.cls ((X q).1, π (X q).2.1)).val := by
    have := hed 7 (by norm_num)
    unfold sr2lnkrtTuTlEntEd; simpa [sr2lnkrtTuLmW, sr2lnkrtTuFeE] using this
  have e8 : sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) q 8 = cZ := by
    have := hed 8 (by norm_num)
    unfold sr2lnkrtTuTlEntEd; simpa [sr2lnkrtTuLmW, sr2lnkrtTuFeE] using this
  have hix := sr2lnkrtTuTlEnt_idx (X q)
  refine ⟨hed, ?_, ?_, ?_, ?_⟩
  · unfold sr2lnkrtTuTlEntLo
    rw [e0, e1, show LOFF + (X q).1.val * numJ + (X q).2.1.val = LOFF + ((X q).1.val * numJ + (X q).2.1.val) by ring,
      hL.hcp _ hix.le, csr.hlOff_mem _ hix.le]
    simp [sr2lkrtLo]
  · unfold sr2lnkrtTuTlEntHi
    rw [e0, e1, show LOFF + (X q).1.val * numJ + (X q).2.1.val + 1 =
      LOFF + ((X q).1.val * numJ + (X q).2.1.val + 1) by ring, hL.hcp _ hix, csr.hlOff_mem _ hix]
    simp [sr2lkrtHi]
  · rw [e7, hPH _ (hcls q hq)]
  · rw [e8, hPZ, hψ]; simp

/-- **Dummy rows**: an empty `L` range and the dummy `ph` index. -/
theorem sr2lnkrtTuTlEnt_hdum {μ : ℕ → ℤ} {LOFF R0 nLm cZ : ℕ}
    (hrow : ∀ q < n, ∀ c, row q c = (sr2lnkrtTuEwRow lab π F nP (X q)).getD c 0)
    (hmono : ∀ q q', q ≤ q' → q' < n → sr2lnkrtTuFeK lab (X q) ≤ sr2lnkrtTuFeK lab (X q'))
    (hL : Sr2lnkrtTuTlEntL csr μ LOFF)
    {q : ℕ} (hq : q < n) (hok : ¬ sr2lnkrtTuFeOk lab X q) :
    sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) q 0 = 0 ∧
    sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) q 1 = numR * numJ + 1 ∧
    sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) q 7 = cZ ∧
    sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) q 8 = cZ ∧
    sr2lnkrtTuTlEntLo μ LOFF numJ (sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1)) q = 0 ∧
    sr2lnkrtTuTlEntHi μ LOFF numJ (sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1)) q = 0 := by
  obtain ⟨d0, d1, d7, d8⟩ := sr2lnkrtTuEw_dum (R0 := R0) (nLm := nLm) (cZ := cZ) (DUMJ := numR * numJ + 1)
    hrow hmono hq hok
  refine ⟨d0, d1, d7, d8, ?_, ?_⟩
  · unfold sr2lnkrtTuTlEntLo
    rw [show sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) q 0 = 0 from d0,
      show sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) q 1 = numR * numJ + 1 from d1,
      Nat.zero_mul]
    simp only [Nat.add_zero]
    rw [hL.hz1]; rfl
  · unfold sr2lnkrtTuTlEntHi
    rw [show sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) q 0 = 0 from d0,
      show sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) q 1 = numR * numJ + 1 from d1,
      Nat.zero_mul]
    simp only [Nat.add_zero]
    rw [hL.hz2]; rfl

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
# Nested kind RAM, wTups assembly: `Sr2lnkrtTuBeIn` from the tail tables, part 1 (`ModSr2LayNestedKindRamTuAsBI1`)

Prefix `sr2lnkrtTuAsBI`. Agent TB2.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {numR numJ nPv : ℕ}

/-- The tables of the tail at the end of the chain (as in TB1's `TMDone`). -/
def sr2lnkrtTuAsBITabs (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz) (B0 : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv)
    (done0 : List Sr2lnkrtTuChATab) : List Sr2lnkrtTuChATab :=
  ((sr2lnkrtTuTLL2 B0 pl).dropLast).reverse.map sr2lnkrtTuChACTab ++
    (sr2lnkrtTuAsTLTab (sr2lnkrtTuEwRow pl.lab pl.π pl.F pl.nP) pl.ER pl.srA pl.nE ::
      (((sr2lnkrtTuTLL1 h z B0 pl).dropLast).reverse.map sr2lnkrtTuChACTab ++ done0))

theorem sr2lnkrtTuAsBI_cell {μ : ℕ → ℤ} {done : List Sr2lnkrtTuChATab} (hh : Sr2lnkrtTuChACHolds μ done)
    {s : Sr2lnkrtTuChAStg} (hs : sr2lnkrtTuChACTab s ∈ done) {i : ℕ} (hi : i < s.n) :
    μ (s.A + i) = (s.val i : ℤ) := hh _ hs i hi

theorem sr2lnkrtTuAsBI_mem1 {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {B0 : ℕ} {pl : Sr2lnkrtTuTLPl numR numJ nPv}
    {done0 : List Sr2lnkrtTuChATab} {s : Sr2lnkrtTuChAStg} (hs : s ∈ (sr2lnkrtTuTLL1 h z B0 pl).dropLast) :
    sr2lnkrtTuChACTab s ∈ sr2lnkrtTuAsBITabs h z B0 pl done0 := by
  unfold sr2lnkrtTuAsBITabs
  refine List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
  exact List.mem_map.2 ⟨s, List.mem_reverse.2 hs, rfl⟩

theorem sr2lnkrtTuAsBI_mem2 {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {B0 : ℕ} {pl : Sr2lnkrtTuTLPl numR numJ nPv}
    {done0 : List Sr2lnkrtTuChATab} {s : Sr2lnkrtTuChAStg} (hs : s ∈ (sr2lnkrtTuTLL2 B0 pl).dropLast) :
    sr2lnkrtTuChACTab s ∈ sr2lnkrtTuAsBITabs h z B0 pl done0 := by
  unfold sr2lnkrtTuAsBITabs
  exact List.mem_append_left _ (List.mem_map.2 ⟨s, List.mem_reverse.2 hs, rfl⟩)


theorem sr2lnkrtTuAsBI_memDone0 {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {B0 : ℕ} {pl : Sr2lnkrtTuTLPl numR numJ nPv}
    {done0 : List Sr2lnkrtTuChATab} {t : Sr2lnkrtTuChATab} (ht : t ∈ done0) :
    t ∈ sr2lnkrtTuAsBITabs h z B0 pl done0 := by
  unfold sr2lnkrtTuAsBITabs
  exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ ht))



/-! ### Cells of the stage records -/

theorem sr2lnkrtTuAsBI_mono_c (nI : ℕ) : Monotone (fun c : ℕ => c * nI) := fun a b hab =>
  Nat.mul_le_mul_right _ hab

/-- Copy stage (`Rcp`): `A + i = y i`. -/
theorem sr2lnkrtTuAsBI_rcp {h : Sr2lnkrtTuHv} {B0 : ℕ} {D : Sr2lnkrtTuTLCpD} {offA nI : ℕ} {μ : ℕ → ℤ}
    (hc : ∀ i < nI, μ (D.A + i) = ((sr2lnkrtTuAsTLRcp h B0 D offA nI).val i : ℕ))
    {i : ℕ} (hi : i < nI) : μ (D.A + i) = (D.y i : ℤ) := by
  rw [hc i hi]
  simp only [sr2lnkrtTuAsTLRcp]
  rw [sr2lnkrtTuAsG2_val1 (sr2lnkrtTuAsBI_mono_c nI) (by simp) (by simp) hi]

/-- Zero-padded copy stage (`Rcz`). -/
theorem sr2lnkrtTuAsBI_rcz {h : Sr2lnkrtTuHv} {B0 : ℕ} {D : Sr2lnkrtTuTLCpD} {offA nI : ℕ} {μ : ℕ → ℤ}
    (hc : ∀ i < nI, μ (D.A + i) = ((sr2lnkrtTuAsTLRcz h B0 D offA nI).val i : ℕ))
    {i : ℕ} (hi : i < nI) : μ (D.A + i) = ((if i < D.nC then D.y i else 0 : ℕ) : ℤ) := by
  rw [hc i hi]
  simp only [sr2lnkrtTuAsTLRcz]
  rw [sr2lnkrtTuAsG2_val1 (V := fun ρ => if ρ < D.nC then D.y ρ else 0)
    (sr2lnkrtTuAsBI_mono_c nI) (by simp) (by simp) hi]

/-- `st` stage (`Rst`): the `sT` / `EOX` layout. -/
theorem sr2lnkrtTuAsBI_rst {h : Sr2lnkrtTuHv} {B0 : ℕ} {D : Sr2lnkrtTuTLStD} {offA nI : ℕ} {μ : ℕ → ℤ}
    (hc : ∀ i < (D.nJ + 1) * nI, μ (D.A + i) = ((sr2lnkrtTuAsTLRst h B0 D offA nI).val i : ℕ))
    {i j : ℕ} (hi : i < nI) (hj : j < D.nJ) :
    μ (D.A + i * (D.nJ + 1)) = 0 ∧ μ (D.A + (i * (D.nJ + 1) + (j + 1))) = (D.y i j : ℤ) := by
  have key : ∀ f < D.nJ + 1, μ (D.A + i * (D.nJ + 1) + f) =
      ((if f = 0 then 0 else D.y i (f - 1) : ℕ) : ℤ) := by
    intro f hf
    have hlt : i * (D.nJ + 1) + f < (D.nJ + 1) * nI := by
      have : (i + 1) * (D.nJ + 1) ≤ nI * (D.nJ + 1) := Nat.mul_le_mul_right _ hi
      rw [Nat.succ_mul] at this; nlinarith
    have e := sr2lnkrtTuBqS_val (off := fun c => c * nI) (sr2lnkrtTuAsBI_mono_c nI) (m := 1) (dv := D.nJ + 1)
      (τ := 0) (ρ := i) (f := f) (by omega) (by simp; omega) hf
      (fun _ ρ f => if f = 0 then 0 else D.y ρ (f - 1))
    simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at e
    rw [Nat.add_assoc, hc _ hlt]
    simp only [sr2lnkrtTuAsTLRst]
    rw [e]
  refine ⟨?_, ?_⟩
  · have := key 0 (by omega); simpa using this
  · have := key (j + 1) (by omega); simp only [if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel] at this
    rw [show D.A + (i * (D.nJ + 1) + (j + 1)) = D.A + i * (D.nJ + 1) + (j + 1) by omega]; exact this

/-- `st` stage, the zero cell `i (nJ+1)` (no hypothesis on `nJ`). -/
theorem sr2lnkrtTuAsBI_rst0 {h : Sr2lnkrtTuHv} {B0 : ℕ} {D : Sr2lnkrtTuTLStD} {offA nI : ℕ} {μ : ℕ → ℤ}
    (hc : ∀ i < (D.nJ + 1) * nI, μ (D.A + i) = ((sr2lnkrtTuAsTLRst h B0 D offA nI).val i : ℕ))
    {i : ℕ} (hi : i < nI) : μ (D.A + i * (D.nJ + 1)) = 0 := by
  have hlt : i * (D.nJ + 1) < (D.nJ + 1) * nI := by
    have : (i + 1) * (D.nJ + 1) ≤ nI * (D.nJ + 1) := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at this; nlinarith
  have e := sr2lnkrtTuBqS_val (off := fun c => c * nI) (sr2lnkrtTuAsBI_mono_c nI) (m := 1) (dv := D.nJ + 1)
    (τ := 0) (ρ := i) (f := 0) (by omega) (by simp; omega) (by omega)
    (fun _ ρ f => if f = 0 then 0 else D.y ρ (f - 1))
  simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero] at e
  rw [hc _ hlt]
  simp only [sr2lnkrtTuAsTLRst]
  rw [e]; simp

/-- `itm` stage (`Ritm`). -/
theorem sr2lnkrtTuAsBI_ritm {h : Sr2lnkrtTuHv} {B0 : ℕ} {pl : Sr2lnkrtTuTLPl numR numJ nPv} {μ : ℕ → ℤ}
    (hc : ∀ i < (sr2lnkrtTuAsTLRitm h B0 pl).n, μ (pl.itm.A + i) = ((sr2lnkrtTuAsTLRitm h B0 pl).val i : ℕ))
    {u f : ℕ} (hu : u < sr2lnkrtTuFiIB pl.lab h.nT) (hf : f < 4) :
    μ (pl.itm.A + 4 * u + f) = (sr2lnkrtTuFiIt pl.lab pl.sh h.nT u f : ℤ) := by
  have := hc (4 * u + f) (by simp only [sr2lnkrtTuAsTLRitm]; omega)
  rw [← Nat.add_assoc] at this
  rw [this]
  simp only [sr2lnkrtTuAsTLRitm]
  have e1 : (4 * u + f) / 4 = u := by omega
  have e2 : (4 * u + f) % 4 = f := by omega
  rw [e1, e2]

/-- `tt` stage (`Rtt`): the cell `8 τ + f`. -/
theorem sr2lnkrtTuAsBI_rtt {h : Sr2lnkrtTuHv} {B0 : ℕ} {pl : Sr2lnkrtTuTLPl numR numJ nPv} {μ : ℕ → ℤ}
    (hc : ∀ i < 8 * h.nT, μ (pl.tt.A + i) = ((sr2lnkrtTuAsTLRtt h B0 pl).val i : ℕ))
    {τ f : ℕ} (hτ : τ < h.nT) (hf : f < 8) :
    μ (pl.tt.A + 8 * τ + f) = (sr2lnkrtTuTlTTV pl.tt.pIn pl.tt.pOut pl.tt.JB pl.tt.SG pl.sig.nG
      (fun τ => if pl.bb τ then 1 else 0) pl.cr pl.cj pl.oj pl.ow (sr2lnkrtTuXpV pl.cr pl.cj) τ f : ℕ) := by
  have e := sr2lnkrtTuBqS_val (off := fun c => c) (fun a b hab => hab) (m := h.nT) (dv := 8) (τ := τ) (ρ := 0)
    (f := f) hτ (by simp) hf (fun τ _ f => sr2lnkrtTuTlTTV pl.tt.pIn pl.tt.pOut pl.tt.JB pl.tt.SG pl.sig.nG
      (fun τ => if pl.bb τ then 1 else 0) pl.cr pl.cj pl.oj pl.ow (sr2lnkrtTuXpV pl.cr pl.cj) τ f)
  simp only [Nat.add_zero] at e
  rw [Nat.add_assoc, Nat.mul_comm, hc _ (by omega)]
  simp only [sr2lnkrtTuAsTLRtt]
  rw [e]

/-- `sig` stage (`Rsig`): the cell `τ nG + f`. -/
theorem sr2lnkrtTuAsBI_rsig {h : Sr2lnkrtTuHv} {B0 : ℕ} {pl : Sr2lnkrtTuTLPl numR numJ nPv} {μ : ℕ → ℤ}
    (hc : ∀ i < pl.sig.nG * h.nT, μ (pl.sig.A + i) = ((sr2lnkrtTuAsTLRsig h B0 pl).val i : ℕ))
    {τ f : ℕ} (hτ : τ < h.nT) (hf : f < pl.sig.nG) :
    μ (pl.sig.A + (τ * pl.sig.nG + f)) =
      (((Finset.range pl.sig.N).filter fun p =>
        (pl.sig.Pm τ p && !(if pl.bb τ then pl.sig.E' τ p else pl.sig.T τ p)) &&
          decide ((p / pl.sig.DD) % pl.sig.nG = f)).card : ℕ) := by
  have e := sr2lnkrtTuBqS_val (off := fun c => c) (fun a b hab => hab) (m := h.nT) (dv := pl.sig.nG) (τ := τ)
    (ρ := 0) (f := f) hτ (by simp) hf (fun τ _ f =>
      ((Finset.range pl.sig.N).filter fun p => (pl.sig.Pm τ p && !(if pl.bb τ then pl.sig.E' τ p else pl.sig.T τ p)) &&
        decide ((p / pl.sig.DD) % pl.sig.nG = f)).card)
  simp only [Nat.add_zero] at e
  rw [hc _ (by
    have : (τ + 1) * pl.sig.nG ≤ h.nT * pl.sig.nG := Nat.mul_le_mul_right _ hτ
    rw [Nat.succ_mul] at this; nlinarith)]
  simp only [sr2lnkrtTuAsTLRsig]
  rw [e]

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
# Nested kind RAM, wTups assembly: `Sr2lnkrtTuBeIn` fields from the entries, part 2 (`ModSr2LayNestedKindRamTuAsBI2`)

Prefix `sr2lnkrtTuAsBI`. Agent TB2. Entry-list fields: `hkb`, `llIt`, `nd`, `hSB`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {numR numI numJ w nPv : ℕ}

section

variable {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0)
  {π : Fin numJ → Fin nPv} {F : Sr2lcFrame numR numJ nPv} {lab : Sr2ltmLab numR numJ nPv}
  {X : ℕ → Sr2lcEdge numR numJ nPv}

/-- **`hkb`**: slots `< FeSB nT`, record words `< 2^w`, block bases `≤ word`. -/
theorem sr2lnkrtTuAsBI_hkb (hLR : Sr2lkrtLR csr) {n R0 nLm cZ nT : ℕ} (hX : Sr2lnkrtTuFeX inst π F lab X n)
    (ξ ψ : ℕ → ZMod (2 ^ w)) {W : ℤ}
    (het : ∀ x ∈ sr2lcEdges inst π F, lab.etup x < nT)
    (hRW : ∀ q < n, ((R0 + nLm * q : ℕ) : ℤ) ≤ W) :
    ∀ e ∈ sr2lnkrtTuLlList csr π F ξ ψ (sr2lnkrtTuFeEnt lab X n R0 nLm cZ), e.2.1 < 2 ^ w ∧
      e.1 < sr2lnkrtTuFeSB lab nT ∧ (e.2.2.2 : ℤ) ≤ W := by
  intro r hr
  obtain ⟨e, he, l, hl, rfl⟩ := (sr2lnkrtTuLl_mem hLR).1 hr
  obtain ⟨q, hq, ⟨-, h1, h2⟩, rfl⟩ := sr2lnkrtTuFe_mem_ent.1 he
  refine ⟨ZMod.val_lt _, ?_, ?_⟩
  · exact sr2lnkrtTuFe_slot_lt (het _ (hX.mem q hq)) h1 h2
  · exact hRW q hq


/-- **`llIt`** for every tuple. -/
theorem sr2lnkrtTuAsBI_llIt {n R0 nLm cZ : ℕ} (hX : Sr2lnkrtTuFeX inst π F lab X n)
    {ξ ψ : ℕ → ZMod (2 ^ w)} (hψ : ψ cZ = 0) (hun : ∀ τ, lab.un τ = true) (τ : ℕ) :
    Sr2lnkrtTuLlIt inst π F ξ ψ lab τ (sr2lnkrtTuFeSB lab τ) (sr2lnkrtTuFeEnt lab X n R0 nLm cZ) :=
  sr2lnkrtTuFe_llIt hX hψ hun τ

/-- **The RPB words.** `row` = the sorted table, `hpost` = the post of the scatter at `R0`
(`μ (R0 + x) = SvC (GsAd row nLm n) (fun i => row i 2) (fun _ => 0) n x`, `x < nLm n + 1`). -/
theorem sr2lnkrtTuAsBI_rpb {rd : Sr2lcRd numI w} {μ : ℕ → ℤ} {nP R0 nLm cZ n LO HI : ℕ}
    {row : ℕ → ℕ → ℕ}
    (hOK : Sr2ltmLabOK inst π F lab) (hX : Sr2lnkrtTuFeX inst π F lab X n)
    (hrow : ∀ q < n, ∀ c, row q c = (sr2lnkrtTuEwRow lab π F nP (X q)).getD c 0)
    (hmono : ∀ q q', q ≤ q' → q' < n → sr2lnkrtTuFeK lab (X q) ≤ sr2lnkrtTuFeK lab (X q'))
    (hpost : ∀ x < nLm * n + 1, μ (R0 + x) =
      sr2lnkrtTuSvC (sr2lnkrtTuGsAd row nLm n) (fun i => (row i 2 : ℤ)) (fun _ => 0) n x)
    (hnL : ∀ x ∈ sr2lcEdges inst π F, lab.nLab (lab.etup x) ≤ nLm)
    (hLO : LO ≤ R0) (hHI : R0 + nLm * n ≤ HI) :
    ∀ τ, ∀ e ∈ sr2lnkrtTuFeEnt lab X n R0 nLm cZ, ∀ ρ < lab.cR τ, ∀ j' < lab.cJ τ,
      e.2.1 = sr2lnkrtTuFeSB lab τ + (ρ * lab.cJ τ + j') → ∀ g,
        (∃ p, (p, g) ∈ sr2ltmRL rd lab τ ρ) →
        LO ≤ e.2.2.1 + g ∧ e.2.2.1 + g < HI ∧
          μ (e.2.2.1 + g) = sr2lnkrtTuRpw (sr2ltmRp lab nP τ (e.1.1, e.1.2.1) g) := by
  refine sr2lnkrtTuFe_rpb hOK hX hnL hLO hHI ?_
  intro q hq hst q' hq' hk
  have hr0 : ∀ q < n, row q 0 = sr2lnkrtTuFeK lab (X q) := fun q hq => by rw [hrow q hq]; rfl
  have hr1 : ∀ q < n, row q 1 = lab.eg (X q) := fun q hq => by rw [hrow q hq]; rfl
  have hr2 : ∀ q < n, (row q 2 : ℤ) = sr2lnkrtTuFeRv nP (X q) := fun q hq => by
    rw [hrow q hq]; exact sr2lnkrtTuEw_rv nP (X q)
  have hgl : row q' 1 < nLm := by
    rw [hr1 q' hq']
    exact lt_of_lt_of_le (hOK.lt _ (hX.mem q' hq')).2.2.2 (hnL _ (hX.mem q' hq'))
  have hlt : nLm * q + row q' 1 < nLm * n + 1 := by
    have : nLm * (q + 1) ≤ nLm * n := Nat.mul_le_mul_left _ hq
    nlinarith
  have hGs : sr2lnkrtTuGsIs (fun q => row q 0) q := by
    have := (sr2lnkrtTuFe_st_of_sorted hmono hq).1 hst
    simp only [sr2lnkrtTuGsIs]
    rcases this with h | h
    · exact Or.inl h
    · right; rw [hr0 _ (by omega), hr0 q hq]; exact h
  have hm' : ∀ a b, a ≤ b → b < n → row a 0 ≤ row b 0 := fun a b hab hb => by
    rw [hr0 a (by omega), hr0 b hb]; exact hmono a b hab hb
  have hag : ∀ a < n, ∀ b < n, row a 0 = row b 0 → row a 1 = row b 1 → row a 2 = row b 2 := by
    intro a ha b hb h0 h1
    rw [hr0 a ha, hr0 b hb] at h0
    rw [hr1 a ha, hr1 b hb] at h1
    have := sr2lnkrtTuFe_rv_agree hOK hX (nP := nP) ha hb h0 h1
    exact_mod_cast (hr2 a ha).trans (this.trans (hr2 b hb).symm)
  have hk' : row q' 0 = row q 0 := by rw [hr0 q' hq', hr0 q hq]; exact hk
  have := sr2lnkrtTuGs_final (c0 := fun _ => 0) hm' hag hq hGs hq' hk' hgl
  rw [← hpost _ hlt] at this
  rw [← Nat.add_assoc, hr1 q' hq'] at this
  rw [this, hr2 q' hq']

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
# Nested kind RAM, wTups assembly: the L-phase fields (`ModSr2LayNestedKindRamTuAsBI3`)

Prefix `sr2lnkrtTuAsBI`. Agent TB2. **`sr2lnkrtTuAsBI_Lphase`**: the fields `hRL hed hL hlv hph` of `Sr2lnkrtTuBeIn` with
`ed := TlEntEd row R0 nLm cZ (numR*numJ+1)`, `lo/hi := TlEntLo/Hi μ LOFF numJ ed`, `lv p := μ0 (csr.L_VAL + p)`,
`ph c := μ (PH + c)`, `ent := FeEnt lab X n R0 nLm cZ`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {numR numI numJ w nPv : ℕ}

section

variable {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0)
  {π : Fin numJ → Fin nPv} {F : Sr2lcFrame numR numJ nPv} {lab : Sr2ltmLab numR numJ nPv}
  {X : ℕ → Sr2lcEdge numR numJ nPv}

theorem sr2lnkrtTuAsBI_Lphase {μ : ℕ → ℤ} {ξ ψ : ℕ → ZMod (2 ^ w)} {row : ℕ → ℕ → ℕ}
    {n nP R0 nLm cZ EDG LOFF LVAL PH RECE : ℕ} {W : ℤ}
    (hLR : Sr2lkrtLR csr)
    (hrow : ∀ q < n, ∀ c, row q c = (sr2lnkrtTuEwRow lab π F nP (X q)).getD c 0)
    (hmono : ∀ q q', q ≤ q' → q' < n → sr2lnkrtTuFeK lab (X q) ≤ sr2lnkrtTuFeK lab (X q'))
    (hLc : Sr2lnkrtTuTlEntL csr μ LOFF)
    (hPH : ∀ c < cZ, μ (PH + c) = ((ξ c).val : ℤ)) (hPZ : μ (PH + cZ) = 0) (hψ : ψ cZ = 0)
    (hcls : ∀ q < n, (F.cls ((X q).1, π (X q).2.1)).val < cZ)
    (hEDG : EDG + 9 * n ≤ RECE)
    (hET : ∀ i < 9 * n, μ (EDG + i) = ((sr2lnkrtTuEtV row R0 nLm cZ (numR * numJ + 1) i : ℕ) : ℤ))
    (hedW : ∀ q < n, ∀ f < 9, ((sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) q f : ℕ) : ℤ) ≤ W)
    (hLOFFb : LOFF + (numR * numJ + 3) ≤ RECE) (hPHb : PH + cZ + 1 ≤ RECE)
    (hLVb : LVAL + csr.lOff (numR * numJ) ≤ RECE)
    (hLVc : ∀ p < csr.lOff (numR * numJ), μ (LVAL + p) = μ0 (csr.L_VAL + p)) :
    -- hRL
    sr2lkrtRecList n (sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1))
        (sr2lnkrtTuTlEntLo μ LOFF numJ (sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1)))
        (sr2lnkrtTuTlEntHi μ LOFF numJ (sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1)))
        (fun p => μ0 (csr.L_VAL + p)) (fun c => μ (PH + c)) ((2 ^ w : ℕ) : ℤ) =
      (sr2lnkrtTuLlList csr π F ξ ψ (sr2lnkrtTuFeEnt lab X n R0 nLm cZ)).map sr2lnkrtTuLmRow ∧
    -- hed
    (∀ q < n, ∀ f < 9, μ (EDG + 9 * q + f) = ((sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) q f : ℕ) : ℤ) ∧
      ((sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) q f : ℕ) : ℤ) ≤ W) ∧
    -- hL
    (∀ q < n,
      μ (LOFF + sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) q 0 * numJ +
          sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) q 1) =
        ((sr2lnkrtTuTlEntLo μ LOFF numJ (sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1)) q : ℕ) : ℤ) ∧
      μ (LOFF + sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) q 0 * numJ +
          sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) q 1 + 1) =
        ((sr2lnkrtTuTlEntHi μ LOFF numJ (sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1)) q : ℕ) : ℤ) ∧
      sr2lnkrtTuTlEntLo μ LOFF numJ (sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1)) q ≤
        sr2lnkrtTuTlEntHi μ LOFF numJ (sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1)) q ∧
      LOFF + sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) q 0 * numJ +
          sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) q 1 + 1 < RECE ∧
      LVAL + sr2lnkrtTuTlEntHi μ LOFF numJ (sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1)) q ≤ RECE) ∧
    -- hlv
    (∀ q < n, ∀ c < sr2lnkrtTuTlEntHi μ LOFF numJ (sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1)) q -
        sr2lnkrtTuTlEntLo μ LOFF numJ (sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1)) q,
      μ (LVAL + sr2lnkrtTuTlEntLo μ LOFF numJ (sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1)) q + c) =
        μ0 (csr.L_VAL + (sr2lnkrtTuTlEntLo μ LOFF numJ (sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1)) q + c)) ∧
      0 ≤ μ0 (csr.L_VAL + (sr2lnkrtTuTlEntLo μ LOFF numJ (sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1)) q + c)) ∧
      μ0 (csr.L_VAL + (sr2lnkrtTuTlEntLo μ LOFF numJ (sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1)) q + c)) <
        ((2 ^ w : ℕ) : ℤ)) ∧
    -- hph
    (∀ q < n, ∀ f ∈ [7, 8], μ (PH + sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) q f) =
        μ (PH + sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) q f) ∧
      0 ≤ μ (PH + sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) q f) ∧
      μ (PH + sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) q f) < ((2 ^ w : ℕ) : ℤ) ∧
      PH + sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) q f < RECE) := by
  set ed := sr2lnkrtTuTlEntEd row R0 nLm cZ (numR * numJ + 1) with hedd
  set lo := sr2lnkrtTuTlEntLo μ LOFF numJ ed with hlod
  set hi := sr2lnkrtTuTlEntHi μ LOFF numJ ed with hhid
  have hok := fun q (hq : q < n) (hok : sr2lnkrtTuFeOk lab X q) =>
    sr2lnkrtTuTlEnt_hok csr (μ := μ) (LOFF := LOFF) (PH := PH) (R0 := R0) (nLm := nLm) (cZ := cZ)
      hrow hmono hLc hPH hPZ hψ hcls hq hok
  have hdum := fun q (hq : q < n) (hok : ¬ sr2lnkrtTuFeOk lab X q) =>
    sr2lnkrtTuTlEnt_hdum csr (μ := μ) (LOFF := LOFF) (R0 := R0) (nLm := nLm) (cZ := cZ)
      hrow hmono hLc hq hok
  -- the cell values of `LOFF` are naturals
  have hLOc : ∀ p ≤ numR * numJ, μ (LOFF + p) = (csr.lOff p : ℤ) := fun p hp => by
    rw [hLc.hcp p hp]; exact csr.hlOff_mem p hp
  have hcase : ∀ q < n, ∃ i, i + 1 < numR * numJ + 3 ∧ ed q 0 * numJ + ed q 1 = i ∧
      μ (LOFF + i) = (lo q : ℤ) ∧ μ (LOFF + i + 1) = (hi q : ℤ) ∧ lo q ≤ hi q ∧
      hi q ≤ csr.lOff (numR * numJ) ∧ ed q 7 ≤ cZ ∧ ed q 8 = cZ ∧
      (0 ≤ μ (PH + ed q 7) ∧ μ (PH + ed q 7) < 2 ^ w ∧ 0 ≤ μ (PH + ed q 8) ∧ μ (PH + ed q 8) < 2 ^ w) := by
    intro q hq
    by_cases hr : sr2lnkrtTuFeOk lab X q
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hok q hq hr
      have h2 : lo q = sr2lkrtLo csr (X q) := h2
      have h3 : hi q = sr2lkrtHi csr (X q) := h3
      have e0 : ed q 0 = (X q).1.val := by
        have := h1 0 (by norm_num); simpa [sr2lnkrtTuLmW, sr2lnkrtTuFeE] using this
      have e1 : ed q 1 = (X q).2.1.val := by
        have := h1 1 (by norm_num); simpa [sr2lnkrtTuLmW, sr2lnkrtTuFeE] using this
      have e7 : ed q 7 = (F.cls ((X q).1, π (X q).2.1)).val := by
        have := h1 7 (by norm_num); simpa [sr2lnkrtTuLmW, sr2lnkrtTuFeE] using this
      have e8 : ed q 8 = cZ := by
        have := h1 8 (by norm_num); simpa [sr2lnkrtTuLmW, sr2lnkrtTuFeE] using this
      have hix := sr2lnkrtTuTlEnt_idx (X q)
      have hsl := sr2lkrt_slice_le csr (X q)
      refine ⟨(X q).1.val * numJ + (X q).2.1.val, by omega, by rw [e0, e1], ?_, ?_, ?_, ?_, ?_, e8, ?_⟩
      · rw [hLOc _ hix.le, h2]; rfl
      · rw [show LOFF + ((X q).1.val * numJ + (X q).2.1.val) + 1 =
          LOFF + ((X q).1.val * numJ + (X q).2.1.val + 1) by ring, hLOc _ hix, h3]; rfl
      · rw [h2, h3]; exact hsl.1
      · rw [h3]; exact hsl.2
      · have := hcls q hq; omega
      · have h4' : μ (PH + ed q 7) = ((ξ (F.cls ((X q).1, π (X q).2.1)).val).val : ℕ) := h4
        have h5' : μ (PH + ed q 8) = (((ψ cZ).val : ℕ) : ℤ) := h5
        rw [h4', h5', hψ]
        refine ⟨by positivity, ?_, by simp, by simp⟩
        exact_mod_cast ZMod.val_lt _
    · obtain ⟨d0, d1, d7, d8, d9, d10⟩ := hdum q hq hr
      have d9 : lo q = 0 := d9
      have d10 : hi q = 0 := d10
      have d0 : ed q 0 = 0 := d0
      have d1 : ed q 1 = numR * numJ + 1 := d1
      have d7 : ed q 7 = cZ := d7
      have d8 : ed q 8 = cZ := d8
      refine ⟨numR * numJ + 1, by omega, by rw [d0, d1]; simp, ?_, ?_, ?_, ?_, d7.le, d8, ?_⟩
      · rw [hLc.hz1, d9]; rfl
      · rw [hLc.hz2, d10]; rfl
      · rw [d9, d10]
      · rw [d10]; omega
      · rw [d7, d8, hPZ]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact sr2lnkrtTuFd_recList csr hLR π F ξ ψ lab X n R0 nLm cZ ed lo hi (fun c => μ (PH + c))
      (fun q hq hr => hok q hq hr) (fun q hq hr => by
        obtain ⟨-, -, -, -, d9, d10⟩ := hdum q hq hr
        have d9 : lo q = 0 := d9
        have d10 : hi q = 0 := d10
        omega)
  · intro q hq f hf
    have := hET (9 * q + f) (by omega)
    rw [← Nat.add_assoc] at this
    exact ⟨this, hedW q hq f hf⟩
  · intro q hq
    obtain ⟨i, hi1, hi2, hi3, hi4, hi5, hi6, -, -, -⟩ := hcase q hq
    have e : LOFF + ed q 0 * numJ + ed q 1 = LOFF + i := by rw [Nat.add_assoc, hi2]
    rw [e]
    refine ⟨hi3, hi4, hi5, by omega, by omega⟩
  · intro q hq c hc
    obtain ⟨i, hi1, hi2, hi3, hi4, hi5, hi6, -, -, -⟩ := hcase q hq
    have hlt : lo q + c < csr.lOff (numR * numJ) := by omega
    obtain ⟨g1, g2⟩ := hLR _ hlt
    refine ⟨?_, g1, g2⟩
    rw [Nat.add_assoc]; exact hLVc _ hlt
  · intro q hq f hf
    obtain ⟨-, -, -, -, -, -, -, h7, h8, hpp⟩ := hcase q hq
    obtain ⟨p1, p2, p3, p4⟩ := hpp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨rfl, p1, p2, by omega⟩
    · exact ⟨rfl, p3, p4, by omega⟩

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
# Nested kind RAM, wTups assembly: `sr2lnkrtTuBeIn_of` (`ModSr2LayNestedKindRamTuAsBI5`)

Prefix `sr2lnkrtTuAsBI`. Agent TB2.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {numR numI numJ w nPv : ℕ}

/-- The edge-word functions of the back end as defined from the tail memory. -/
abbrev sr2lnkrtTuAsBIed (pl : Sr2lnkrtTuTLPl numR numJ nPv) : ℕ → ℕ → ℕ :=
  sr2lnkrtTuTlEntEd (sr2lnkrtTuAsTLRowOf pl) pl.R0 pl.nLm pl.cZ (numR * numJ + 1)

theorem sr2lnkrtTuBeIn_of {lim : Limits} {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ}
    (csr : SrListCsr inst μ0) (rd : Sr2lcRd numI w) (ξ ψ : ℕ → ZMod (2 ^ w))
    (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz) (B0 E RECE TUP : ℕ) (pl : Sr2lnkrtTuTLPl numR numJ nPv) (xs : ℕ → Sr2lcEdge numR numJ nPv)
    (done0 : List Sr2lnkrtTuChATab) (μ : ℕ → ℤ)
    (hh : Sr2lnkrtTuChACHolds μ (sr2lnkrtTuAsBITabs h z B0 pl done0))
    -- layout
    (hLay : Sr2lnkrtTuTLLay h B0 E pl) (hER : E ≤ RECE) (hTUP : TUP + 1 + 16 * pl.lab.nT ≤ B0 + sr2lnkrtTuLayK)
    -- ties of the placement data
    (hnT : h.nT = pl.lab.nT) (hox : pl.ox.nJ = numR + 1) (hst : pl.st.nJ = numJ ∧ pl.psST.c = numI)
    (hphc : pl.ph.nC = pl.cZ ∧ pl.cZ + 1 ≤ pl.psPH.c)
    (hloc : pl.lo.nC = numR * numJ + 1 ∧ pl.psLO.c = numR * numJ + 3)
    (hlvc : pl.lv'.nC = csr.lOff (numR * numJ) ∧ csr.lOff (numR * numJ) ≤ pl.psLV.c)
    (hDUMJ : pl.DUMJ = numR * numJ + 1) (hSG : pl.tt.SG = pl.sig.A)
    -- the value functions of the copy stages are the CSR
    (hyEI : ∀ q < pl.psEI.c, pl.ei.y q = (rd.eI q).val) (hyED : ∀ q < pl.psEI.c, pl.ed.y q = (rd.eD q).val)
    (hyOX : ∀ f ≤ numR, pl.ox.y 0 f = rd.eOff f)
    (hySt : ∀ (i : Fin numI) (j : Fin numJ), pl.st.y i.val j.val = (inst.T i j).val)
    (hyLO : ∀ p ≤ numR * numJ, (pl.lo.y p : ℤ) = μ0 (csr.L_OFF + p))
    (hyLV : ∀ p < csr.lOff (numR * numJ), (pl.lv'.y p : ℤ) = μ0 (csr.L_VAL + p))
    (hyPH : ∀ c < pl.cZ, pl.ph.y c = (ξ c).val)
    -- facts on the CSR
    (hEoffM : ∀ x < numR, rd.eOff x ≤ rd.eOff (x + 1)) (hEoffB : ∀ x ≤ numR, rd.eOff x ≤ pl.psEI.c) (h0 : rd.eOff 0 = 0)
    (hLR : Sr2lkrtLR csr)
    -- the sorted listing
    (hxq : ∀ q < pl.nE, pl.ER[q]? = some (xs q))
    (hX : Sr2lnkrtTuFeX inst pl.π pl.F pl.lab xs pl.nE) (hOK : Sr2ltmLabOK inst pl.π pl.F pl.lab)
    (hun : ∀ τ, pl.lab.un τ = true)
    (hmonoS : ∀ q q', q ≤ q' → q' < pl.nE → sr2lnkrtTuFeK pl.lab (xs q) ≤ sr2lnkrtTuFeK pl.lab (xs q'))
    (hnL : ∀ x ∈ sr2lcEdges inst pl.π pl.F, pl.lab.nLab (pl.lab.etup x) ≤ pl.nLm)
    (hcls : ∀ q < pl.nE, (pl.F.cls ((xs q).1, pl.π (xs q).2.1)).val < pl.cZ)
    (hψ : ψ pl.cZ = 0)
    -- RPB: zero fill and scatter
    (hRz : pl.R0 = pl.rz.A) (hRzn : pl.rz.A + (pl.nLm * pl.nE + 1) ≤ E)
    (hpost : ∀ x < pl.nLm * pl.nE + 1, μ (pl.R0 + x) =
      sr2lnkrtTuSvC (sr2lnkrtTuGsAd (sr2lnkrtTuAsTLRowOf pl) pl.nLm pl.nE)
        (fun i => (sr2lnkrtTuAsTLRowOf pl i 2 : ℤ)) (fun _ => 0) pl.nE x)
    -- numerics (`≤ word`)
    (hIW : ((numI * 2 ^ w : ℕ) : ℤ) ≤ lim.word) (h2W : 2 * ((2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hRw : (numR : ℤ) ≤ lim.word ∧ (numJ : ℤ) ≤ lim.word) (hnI : (numI : ℤ) ≤ lim.word)
    (hItW : ∀ u < sr2lnkrtTuFiIB pl.lab pl.lab.nT, ∀ f < 4, (sr2lnkrtTuFiIt pl.lab pl.sh pl.lab.nT u f : ℤ) ≤ lim.word)
    (hshlt : ∀ τ ρ g, pl.sh τ ρ g < 2 ^ w)
    (hshR : ∀ τ < pl.lab.nT, ∀ ρ < pl.lab.cR τ, ∀ g < pl.lab.nLab τ, (pl.lab.vOf τ ρ g).isSome →
      ((pl.sh τ ρ g : ℕ) : ZMod (2 ^ w)) = sr2ltmShR ξ pl.lab τ ρ g)
    (hR0W : ∀ q < pl.nE, ((pl.R0 + pl.nLm * q : ℕ) : ℤ) ≤ lim.word)
    (hedW : ∀ q < pl.nE, ∀ f < 9, ((sr2lnkrtTuAsBIed pl q f : ℕ) : ℤ) ≤ lim.word)
    -- the tuple table, `JOF`, `SIG`
    (hpop : ∀ τ < pl.lab.nT, pl.lab.pop τ = (if (if pl.bb τ then 1 else 0) = 0 then pl.tt.pIn else pl.tt.pOut))
    (hcr : ∀ τ < pl.lab.nT, pl.cr τ = pl.lab.cR τ) (hcj : ∀ τ < pl.lab.nT, pl.cj τ = pl.lab.cJ τ)
    (hOW : ∀ τ < pl.lab.nT, pl.ow τ = sr2lnkrtTuFeRB pl.lab τ)
    (hsigLen : ∀ τ < pl.lab.nT, (pl.lab.sig τ).length = pl.sig.nG)
    (hSigV : ∀ τ < pl.lab.nT, ∀ f < pl.sig.nG,
      ((Finset.range pl.sig.N).filter fun p => (pl.sig.Pm τ p && !(if pl.bb τ then pl.sig.E' τ p else pl.sig.T τ p)) &&
        decide ((p / pl.sig.DD) % pl.sig.nG = f)).card = (pl.lab.sig τ).getD f 0)
    (hsmall : ∀ τ < pl.lab.nT, (pl.lab.pop τ : ℤ) ≤ lim.word ∧ ((pl.lab.sig τ).length : ℤ) ≤ lim.word)
    (hcols : ∀ τ < pl.lab.nT, TUP + 1 + 16 * pl.lab.nT ≤ pl.tt.JB + pl.oj τ ∧
      pl.tt.JB + pl.oj τ + pl.lab.cJ τ ≤ RECE ∧
      ∀ j < pl.lab.cJ τ, μ (pl.tt.JB + pl.oj τ + j) = (((pl.lab.jOf τ j).elim 0 fun j => j.val + 1 : ℕ) : ℤ)) :
    Sr2lnkrtTuBeIn lim μ csr pl.π pl.F rd ξ ψ pl.lab pl.nP
      (sr2lnkrtTuFiIB pl.lab pl.lab.nT) pl.itm.A pl.ox.A pl.ei.A pl.ed.A RECE
      (sr2lnkrtTuFeRB pl.lab pl.lab.nT) (numR + 1) pl.psEI.c (sr2lnkrtTuFiIt pl.lab pl.sh pl.lab.nT)
      pl.nE pl.etA pl.lo.A pl.lv'.A numJ pl.ph.A (sr2lnkrtTuFeSB pl.lab pl.lab.nT)
      (sr2lnkrtTuAsBIed pl)
      (sr2lnkrtTuTlEntLo μ pl.lo.A numJ (sr2lnkrtTuAsBIed pl))
      (sr2lnkrtTuTlEntHi μ pl.lo.A numJ (sr2lnkrtTuAsBIed pl))
      (fun p => μ0 (csr.L_VAL + p)) (fun c => μ (pl.ph.A + c))
      (sr2lnkrtTuFeEnt pl.lab xs pl.nE pl.R0 pl.nLm pl.cZ)
      pl.tt.A TUP pl.st.A (sr2lnkrtTuFeRB pl.lab) (sr2lnkrtTuFeSB pl.lab)
      (fun τ => pl.tt.JB + pl.oj τ) (fun τ => pl.sig.A + τ * pl.sig.nG) := by
  have hsl := hLay.2
  have hnT' := hnT
  -- the cells of the stages
  have mem1 : ∀ {s : Sr2lnkrtTuChAStg}, s ∈ (sr2lnkrtTuTLL1 h z B0 pl).dropLast →
      ∀ i < s.n, μ (s.A + i) = (s.val i : ℤ) := fun hs i hi =>
    sr2lnkrtTuAsBI_cell hh (sr2lnkrtTuAsBI_mem1 (done0 := done0) hs) hi
  have cItm := mem1 (s := sr2lnkrtTuAsTLRitm h B0 pl) (by simp [sr2lnkrtTuTLL1, List.dropLast])
  have cEI := mem1 (s := sr2lnkrtTuAsTLRcp h B0 pl.ei pl.psEI.A pl.psEI.c) (by simp [sr2lnkrtTuTLL1, List.dropLast])
  have cED := mem1 (s := sr2lnkrtTuAsTLRcp h B0 pl.ed pl.psEI.A pl.psEI.c) (by simp [sr2lnkrtTuTLL1, List.dropLast])
  have cOX := mem1 (s := sr2lnkrtTuAsTLRst h B0 pl.ox pl.psOX.A 1) (by simp [sr2lnkrtTuTLL1, List.dropLast])
  have cST := mem1 (s := sr2lnkrtTuAsTLRst h B0 pl.st pl.psST.A pl.psST.c) (by simp [sr2lnkrtTuTLL1, List.dropLast])
  have cPH := mem1 (s := sr2lnkrtTuAsTLRcz h B0 pl.ph pl.psPH.A pl.psPH.c) (by simp [sr2lnkrtTuTLL1, List.dropLast])
  have cLO := mem1 (s := sr2lnkrtTuAsTLRcz h B0 pl.lo pl.psLO.A pl.psLO.c) (by simp [sr2lnkrtTuTLL1, List.dropLast])
  have cLV := mem1 (s := sr2lnkrtTuAsTLRcz h B0 pl.lv' pl.psLV.A pl.psLV.c) (by simp [sr2lnkrtTuTLL1, List.dropLast])
  have cSIG := mem1 (s := sr2lnkrtTuAsTLRsig h B0 pl) (by simp [sr2lnkrtTuTLL1, List.dropLast])
  have cTT := mem1 (s := sr2lnkrtTuAsTLRtt h B0 pl) (by simp [sr2lnkrtTuTLL1, List.dropLast])
  have cET : ∀ i < (sr2lnkrtTuAsTLRet B0 pl).n, μ (pl.etA + i) = ((sr2lnkrtTuAsTLRet B0 pl).val i : ℤ) := fun i hi =>
    sr2lnkrtTuAsBI_cell hh (sr2lnkrtTuAsBI_mem2 (h := h) (z := z) (B0 := B0) (pl := pl) (done0 := done0)
    (s := sr2lnkrtTuAsTLRet B0 pl) (by simp [sr2lnkrtTuTLL2, List.dropLast])) hi
  have slot : ∀ {a n : ℕ}, (a, n) ∈ sr2lnkrtTuTLSlots h pl → B0 + sr2lnkrtTuLayK ≤ a ∧ a + n ≤ E :=
    fun hs => hsl _ hs
  have sItm := slot (a := pl.itm.A) (n := 4 * sr2lnkrtTuFiIB pl.lab h.nT) (by simp [sr2lnkrtTuTLSlots])
  have sOx := slot (a := pl.ox.A) (n := pl.ox.nJ + 1) (by simp [sr2lnkrtTuTLSlots])
  have sEI := slot (a := pl.ei.A) (n := pl.psEI.c) (by simp [sr2lnkrtTuTLSlots])
  have sED := slot (a := pl.ed.A) (n := pl.psEI.c) (by simp [sr2lnkrtTuTLSlots])
  have sEt := slot (a := pl.etA) (n := 9 * pl.nE) (by simp [sr2lnkrtTuTLSlots])
  have sLo := slot (a := pl.lo.A) (n := pl.psLO.c) (by simp [sr2lnkrtTuTLSlots])
  have sLv := slot (a := pl.lv'.A) (n := pl.psLV.c) (by simp [sr2lnkrtTuTLSlots])
  have sPh := slot (a := pl.ph.A) (n := pl.psPH.c) (by simp [sr2lnkrtTuTLSlots])
  have sSt := slot (a := pl.st.A) (n := (pl.st.nJ + 1) * pl.psST.c) (by simp [sr2lnkrtTuTLSlots])
  have sTt := slot (a := pl.tt.A) (n := 8 * h.nT) (by simp [sr2lnkrtTuTLSlots])
  have sSig := slot (a := pl.sig.A) (n := pl.sig.nG * h.nT) (by simp [sr2lnkrtTuTLSlots])
  have sRz := slot (a := pl.rz.A) (n := pl.nLm * pl.nE + 1) (by simp [sr2lnkrtTuTLSlots])
  have hLayL : TUP + 1 + 16 * pl.lab.nT ≤ B0 + sr2lnkrtTuLayK := hTUP
  -- the L phase
  have hLc : Sr2lnkrtTuTlEntL csr μ pl.lo.A := by
    refine ⟨fun p hp => ?_, ?_, ?_⟩
    · have := sr2lnkrtTuAsBI_rcz (h := h) (B0 := B0) (D := pl.lo) (offA := pl.psLO.A) (nI := pl.psLO.c)
        cLO (i := p) (by omega)
      rw [this, if_pos (by omega), ← hyLO p hp]
    · have := sr2lnkrtTuAsBI_rcz (h := h) (B0 := B0) (D := pl.lo) (offA := pl.psLO.A) (nI := pl.psLO.c)
        cLO (i := numR * numJ + 1) (by omega)
      rw [this, if_neg (by omega)]; rfl
    · have := sr2lnkrtTuAsBI_rcz (h := h) (B0 := B0) (D := pl.lo) (offA := pl.psLO.A) (nI := pl.psLO.c)
        cLO (i := numR * numJ + 1 + 1) (by omega)
      rw [show pl.lo.A + (numR * numJ + 1) + 1 = pl.lo.A + (numR * numJ + 1 + 1) by ring, this,
        if_neg (by omega)]; rfl
  have hPHc : ∀ c < pl.cZ, μ (pl.ph.A + c) = ((ξ c).val : ℤ) := fun c hc => by
    have := sr2lnkrtTuAsBI_rcz (h := h) (B0 := B0) (D := pl.ph) (offA := pl.psPH.A) (nI := pl.psPH.c)
      cPH (i := c) (by omega)
    rw [this, if_pos (by omega), hyPH c hc]
  have hPZ : μ (pl.ph.A + pl.cZ) = 0 := by
    have := sr2lnkrtTuAsBI_rcz (h := h) (B0 := B0) (D := pl.ph) (offA := pl.psPH.A) (nI := pl.psPH.c)
      cPH (i := pl.cZ) (by omega)
    rw [this, if_neg (by omega)]; rfl
  have hLVc : ∀ p < csr.lOff (numR * numJ), μ (pl.lv'.A + p) = μ0 (csr.L_VAL + p) := fun p hp => by
    have := sr2lnkrtTuAsBI_rcz (h := h) (B0 := B0) (D := pl.lv') (offA := pl.psLV.A) (nI := pl.psLV.c)
      cLV (i := p) (by omega)
    rw [this, if_pos (by omega), hyLV p hp]
  have hrow : ∀ q < pl.nE, ∀ c, sr2lnkrtTuAsTLRowOf pl q c =
      (sr2lnkrtTuEwRow pl.lab pl.π pl.F pl.nP (xs q)).getD c 0 := fun q hq c => by
    simp only [sr2lnkrtTuAsTLRowOf, sr2lnkrtTuAsTLRow, hxq q hq]
  have hET : ∀ i < 9 * pl.nE, μ (pl.etA + i) =
      ((sr2lnkrtTuEtV (sr2lnkrtTuAsTLRowOf pl) pl.R0 pl.nLm pl.cZ (numR * numJ + 1) i : ℕ) : ℤ) := fun i hi => by
    have := cET i hi
    rw [this]; simp only [sr2lnkrtTuAsTLRet, hDUMJ]
  obtain ⟨LRL, LHED, LHL, LHLV, LHPH⟩ := sr2lnkrtTuAsBI_Lphase csr (μ := μ) (ξ := ξ) (ψ := ψ)
    (row := sr2lnkrtTuAsTLRowOf pl) (n := pl.nE) (nP := pl.nP) (R0 := pl.R0) (nLm := pl.nLm) (cZ := pl.cZ)
    (EDG := pl.etA) (LOFF := pl.lo.A) (LVAL := pl.lv'.A) (PH := pl.ph.A) (RECE := RECE) (W := lim.word)
    hLR hrow hmonoS hLc hPHc hPZ hψ hcls (by omega) hET hedW (by omega) (by omega) (by omega) hLVc
  have hFiIBeq : sr2lnkrtTuFiIB pl.lab h.nT = sr2lnkrtTuFiIB pl.lab pl.lab.nT := by rw [hnT]
  have hsT' : ∀ (i : Fin numI), μ (pl.st.A + i.val * (numJ + 1)) = 0 ∧
      ∀ j : Fin numJ, μ (pl.st.A + (i.val * (numJ + 1) + (j.val + 1))) = ((inst.T i j).val : ℤ) := by
    intro i
    obtain ⟨hs1, hs2⟩ := hst
    have hi : i.val < pl.psST.c := by rw [hs2]; exact i.isLt
    refine ⟨?_, fun j => ?_⟩
    · have := sr2lnkrtTuAsBI_rst0 (h := h) (B0 := B0) (D := pl.st) (offA := pl.psST.A) (nI := pl.psST.c)
        (μ := μ) cST hi
      rw [hs1] at this; exact this
    · have := (sr2lnkrtTuAsBI_rst (h := h) (B0 := B0) (D := pl.st) (offA := pl.psST.A) (nI := pl.psST.c)
        (μ := μ) cST hi (j := j.val) (by rw [hs1]; exact j.isLt)).2
      rw [hs1] at this; rw [this, hySt i j]
  have hw0 : (0 : ℤ) ≤ lim.word := le_trans (Nat.cast_nonneg _) hnI
  refine ⟨hIW, h2W, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, LRL, ?_, hRw, ?_, ?_, ?_, ?_, ?_, ?_, hnI, ?_,
    hsmall, hcols, ?_, ?_, ?_, h0, ?_, ?_, ?_, hLR, ?_, ?_, ?_, ?_⟩
  · rw [← hFiIBeq]; omega
  · intro u hu f hf
    have hu' : u < sr2lnkrtTuFiIB pl.lab h.nT := by rw [hFiIBeq]; exact hu
    have := sr2lnkrtTuAsBI_ritm cItm hu' hf
    rw [hnT] at this
    exact ⟨this, hItW u hu f hf⟩
  · intro u _; simp only [sr2lnkrtTuFiIt]; simpa using hshlt _ _ _
  · intro u _; exact sr2lnkrtTuFi_vx_lt u
  · intro u hu; exact sr2lnkrtTuFi_sl_lt hu
  · -- hEOX
    intro x hx
    have rs : ∀ j, j < pl.ox.nJ → μ (pl.ox.A + 0 * (pl.ox.nJ + 1)) = 0 ∧
        μ (pl.ox.A + (0 * (pl.ox.nJ + 1) + (j + 1))) = (pl.ox.y 0 j : ℤ) := fun j hj =>
      sr2lnkrtTuAsBI_rst (h := h) (B0 := B0) (D := pl.ox) (offA := pl.psOX.A) (nI := 1) (μ := μ) cOX
        (i := 0) (by omega) hj
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · have := (rs 0 (by omega)).1
      simpa [sr2lnkrtTuElEox] using this
    · have := (rs (x - 1) (by omega)).2
      rw [hyOX _ (by omega)] at this
      simp only [Nat.zero_mul, Nat.zero_add, Nat.sub_add_cancel hx0] at this
      refine ⟨?_, ?_⟩
      · simp only [sr2lnkrtTuElEox, if_neg (by omega : x ≠ 0)]; exact this
      · simp only [sr2lnkrtTuElEox, if_neg (by omega : x ≠ 0)]; exact hEoffB _ (by omega)
  · -- hmon
    intro x hx
    by_cases h1 : x = 0
    · subst h1; simp [sr2lnkrtTuElEox]
    · simp only [sr2lnkrtTuElEox, if_neg h1, if_neg (by omega : x + 1 ≠ 0)]
      have hm := hEoffM (x - 1) (by omega)
      rw [show x - 1 + 1 = x by omega] at hm
      simpa using hm
  · omega
  · omega
  · omega
  · -- hv
    intro q hq
    exact ⟨by rw [sr2lnkrtTuAsBI_rcp (h := h) (B0 := B0) (D := pl.ei) (offA := pl.psEI.A) (nI := pl.psEI.c) cEI hq, hyEI q hq],
      by rw [sr2lnkrtTuAsBI_rcp (h := h) (B0 := B0) (D := pl.ed) (offA := pl.psEI.A) (nI := pl.psEI.c) cED hq, hyED q hq]⟩
  · -- hkb
    exact sr2lnkrtTuAsBI_hkb csr hLR hX ξ ψ (fun x hx => (hOK.lt x hx).1) hR0W
  · omega
  · exact LHED
  · exact LHL
  · exact LHLV
  · exact LHPH
  · -- lay
    simp only [hnT] at sTt
    obtain ⟨hs1, hs2⟩ := hst
    rw [hs1, hs2] at sSt
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [Nat.mul_comm numI]; omega
  · -- tab
    intro τ hτ
    have hτ' : τ < h.nT := by rw [hnT]; exact hτ
    have hcell : ∀ f < 8, μ (pl.tt.A + 8 * τ + f) = ((sr2lnkrtTuTlTTV pl.tt.pIn pl.tt.pOut pl.tt.JB pl.tt.SG pl.sig.nG
        (fun τ => if pl.bb τ then 1 else 0) pl.cr pl.cj pl.oj pl.ow (sr2lnkrtTuXpV pl.cr pl.cj) τ f : ℕ) : ℤ) :=
      fun f hf => sr2lnkrtTuAsBI_rtt (h := h) (B0 := B0) (pl := pl) cTT hτ' hf
    have ee := sr2lnkrtTuAs_ttEq (pIn := pl.tt.pIn) (pOut := pl.tt.pOut) (JB := pl.tt.JB) (SG := pl.tt.SG)
      (nG := pl.sig.nG) (nT := pl.lab.nT) (cb := fun τ => if pl.bb τ then 1 else 0) (cr := pl.cr) (cj := pl.cj)
      (oj := pl.oj) (ow := pl.ow) (sb := sr2lnkrtTuXpV pl.cr pl.cj) (pop := fun τ => pl.lab.pop τ)
      (cR := pl.lab.cR) (cJ := pl.lab.cJ) (jof := fun τ => pl.tt.JB + pl.oj τ)
      (sig := fun τ => pl.sig.A + τ * pl.sig.nG) (nsig := fun τ => (pl.lab.sig τ).length)
      (rb := sr2lnkrtTuFeRB pl.lab) (sb' := sr2lnkrtTuFeSB pl.lab)
      (fun τ hτ => ⟨hpop τ hτ, (hcr τ hτ).symm, (hcj τ hτ).symm, rfl, by rw [hSG], hsigLen τ hτ,
        (hOW τ hτ).symm, by
          unfold sr2lnkrtTuFeSB sr2lnkrtTuXpV
          exact Finset.sum_congr rfl fun j hj => by
            have hj' := Finset.mem_range.1 hj
            rw [hcr j (by omega), hcj j (by omega)]⟩) τ hτ
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := ee
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := hcell 0 (by omega); simp only [Nat.add_zero] at this; rw [this, e0]
    · have := hcell 1 (by omega); rw [this, e1]
    · have := hcell 2 (by omega); rw [this, e2]
    · have := hcell 3 (by omega); rw [this, e3]
    · have := hcell 4 (by omega); rw [this, e4]
    · have := hcell 5 (by omega); rw [this, e5]
    · have := hcell 6 (by omega); rw [this, e6]
    · have := hcell 7 (by omega); rw [this, e7]
  · -- tv
    intro q hq
    have hi : q / (numJ + 1) < numI := (Nat.div_lt_iff_lt_mul (by omega)).2 hq
    obtain ⟨h1, h2⟩ := hsT' ⟨q / (numJ + 1), hi⟩
    have hqe : q = q / (numJ + 1) * (numJ + 1) + q % (numJ + 1) := by
      have := Nat.div_add_mod q (numJ + 1); rw [Nat.mul_comm] at this; omega
    have hcl : q % (numJ + 1) < numJ + 1 := Nat.mod_lt _ (by omega)
    rw [hqe]
    by_cases hc : q % (numJ + 1) = 0
    · rw [hc, Nat.add_zero]
      simp only at h1
      rw [h1]; simpa using hw0
    · obtain ⟨j, hj⟩ : ∃ j, q % (numJ + 1) = j + 1 := ⟨q % (numJ + 1) - 1, by omega⟩
      rw [hj]
      have := h2 ⟨j, by omega⟩
      simp only at this
      rw [this, abs_of_nonneg (by positivity)]
      have := ZMod.val_lt (inst.T ⟨q / (numJ + 1), hi⟩ ⟨j, by omega⟩)
      have : (((inst.T ⟨q / (numJ + 1), hi⟩ ⟨j, by omega⟩).val : ℕ) : ℤ) < ((2 ^ w : ℕ) : ℤ) := by exact_mod_cast this
      omega
  · exact hsT'
  · -- sig
    intro τ hτ
    have hτ' : τ < h.nT := by rw [hnT]; exact hτ
    have hle : τ * pl.sig.nG + pl.sig.nG ≤ pl.sig.nG * h.nT := by
      have : (τ + 1) * pl.sig.nG ≤ h.nT * pl.sig.nG := Nat.mul_le_mul_right _ hτ'
      rw [Nat.succ_mul] at this; rw [Nat.mul_comm pl.sig.nG]; exact this
    have hl := hsigLen τ hτ
    refine ⟨by omega, by omega, fun q hq => ?_⟩
    have := sr2lnkrtTuAsBI_rsig (h := h) (B0 := B0) (pl := pl) cSIG hτ' (f := q) (by omega)
    rw [← Nat.add_assoc] at this
    rw [this, hSigV τ hτ q (by omega), List.getD_eq_getElem _ _ hq]
  · intro τ hτ; exact sr2lnkrtTuFi_elIt (sh := pl.sh) (nT := pl.lab.nT) (rd := rd) (ξ := ξ) hshR hτ
  · exact sr2lnkrtTuFi_inj
  · intro τ hτ; exact sr2lnkrtTuFe_RB_le hτ
  · intro τ _; exact sr2lnkrtTuAsBI_llIt hX hψ hun τ
  · exact sr2lnkrtTuFe_nd
  · intro τ hτ; exact sr2lnkrtTuFe_SB_le hτ
  · intro τ _
    exact sr2lnkrtTuAsBI_rpb (rd := rd) (cZ := pl.cZ) (LO := TUP + 1 + 16 * pl.lab.nT) (HI := RECE) hOK hX hrow hmonoS hpost hnL
      (by omega) (by omega) τ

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
# TP16b: the sets block of the loader (`ModSr2LayNestedKindRamTuAsTP16b`)

Prefix `sr2lnkrtTuAsTP16`. Agent TP16, 2026-12-24.
`sr2lnkrtTuAsTP16Tgt c ne np bnd a` = the valuation after `TP15LdSets` from the frame `a` (`bnd = sr2lkrwBnd cE dE ps`);
`sr2lnkrtTuAsTP16_sets`: the block ends in time `PCost` in the state `⟨Tgt, μ⟩`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

def sr2lnkrtTuAsTP16Tgt (c ne np bnd : ℕ) (a : ℕ → ℤ) (x : ℕ) : ℤ :=
  if x = c + 24 then a 0 else if x = c then a (17 + ne) else if x = c + 1 then a 3
  else if x = c + 2 then a 11 else if x = c + 3 then a (17 + ne) + np else if x = c + 23 then a 16
  else if x = c + 125 then a 1 else if x = c + 126 then a 5 else if x = c + 127 then a 6
  else if x = c + 128 then a 7 else if x = c + 129 then a 8 else if x = c + 130 then a 9
  else if x = c + 131 then a 10 else if x = c + 132 then a 15 else if x = c + 162 then a 2
  else if x = c + 19 then a (17 + ne) - bnd else if x = c + 20 then a (17 + ne) - bnd - 1 else a x

theorem sr2lnkrtTuAsTP16Tgt_lt {c ne np bnd : ℕ} {a : ℕ → ℤ} {x : ℕ} (h : x < c) :
    sr2lnkrtTuAsTP16Tgt c ne np bnd a x = a x := by
  unfold sr2lnkrtTuAsTP16Tgt
  repeat rw [if_neg (by omega)]

theorem sr2lnkrtTuAsTP16_polyVars (c d : ℕ) : ∀ x ∈ sr2lnkrtTuAsTDPVars (sr2lkrwPolyE c d), x < 5 := by
  induction d with
  | zero => intro x hx; simp [sr2lkrwPolyE, sr2lnkrtTuAsTDPVars] at hx
  | succ d ih =>
    intro x hx
    have hS : ∀ x ∈ sr2lnkrtTuAsTDPVars sr2lkrwS, x < 5 := by
      intro x hx
      simp [sr2lkrwS, sr2lnkrtTuAsTDPVars] at hx
      omega
    simp only [sr2lkrwPolyE, sr2lnkrtTuAsTDPVars, List.mem_append] at hx
    rcases hx with h | h
    · exact hS x h
    · exact ih x h

theorem sr2lnkrtTuAsTP16_sets {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} (c ne np cE dE : ℕ) (ps : List ℕ)
    (a : ℕ → ℤ) (hc : 17 + ne < c) (hps : ∀ i < 5, a i = (ps.getD i 0 : ℤ))
    (hsp : ((a (17 + ne)).toNat + np ≤ lim.space)) (hspw : (lim.space : ℤ) ≤ lim.word)
    (hj0 : 0 ≤ a (17 + ne))
    (hb : sr2lkrwBnd cE dE ps + 1 ≤ (a (17 + ne)).toNat)
    (hwE : (((cE + 1) * sr2lkrwSum ps ^ (dE + 1) : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTP15LdSets c ne np cE dE)) ⟨a, μ⟩
      (sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTP15LdSets c ne np cE dE))
      (fun σ => σ = ⟨sr2lnkrtTuAsTP16Tgt c ne np (sr2lkrwBnd cE dE ps) a, μ⟩) := by
  set tg := sr2lnkrtTuAsTP16Tgt c ne np (sr2lkrwBnd cE dE ps) a with htg
  have hl : ∀ x, x < c → tg x = a x := fun x hx => sr2lnkrtTuAsTP16Tgt_lt hx
  have hjL : a (17 + ne) = ((a (17 + ne)).toNat : ℤ) := (Int.toNat_of_nonneg hj0).symm
  set jn := (a (17 + ne)).toNat with hjn
  have hword0 : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hspw
  have hjw : (jn : ℤ) + np ≤ lim.word := le_trans (by exact_mod_cast hsp) hspw
  have hbnd : ((sr2lkrwBnd cE dE ps : ℕ) : ℤ) ≤ jn := by exact_mod_cast (by omega : sr2lkrwBnd cE dE ps ≤ jn)
  have hPol : (sr2lkrwPolyE cE dE).val ⟨tg, μ⟩ = (sr2lkrwBnd cE dE ps : ℤ) := by
    refine sr2lkrwPolyE_val (σ := ⟨tg, μ⟩) (fun i hi => ?_) cE dE
    show tg i = _
    rw [hl i (by omega)]; exact hps i hi
  have hPolS : (sr2lkrwPolyE cE dE).Safe lim ⟨tg, μ⟩ := by
    refine sr2lkrwPolyE_safe (σ := ⟨tg, μ⟩) (fun i hi => ?_) cE dE hwE
    show tg i = _
    rw [hl i (by omega)]; exact hps i hi
  have e0 := hl 0 (by omega); have e1 := hl 1 (by omega); have e2 := hl 2 (by omega)
  have e3 := hl 3 (by omega); have e4 := hl 4 (by omega); have e5 := hl 5 (by omega); have e6 := hl 6 (by omega)
  have e7 := hl 7 (by omega); have e8 := hl 8 (by omega); have e9 := hl 9 (by omega)
  have e10 := hl 10 (by omega); have e11 := hl 11 (by omega); have e15 := hl 15 (by omega)
  have e16 := hl 16 (by omega); have e17 := hl (17 + ne) (by omega)
  have t19 : tg (c + 19) = a (17 + ne) - (sr2lkrwBnd cE dE ps : ℤ) := by simp [htg, sr2lnkrtTuAsTP16Tgt]
  have k24 : tg (c + 24) = a 0 := by simp [htg, sr2lnkrtTuAsTP16Tgt]
  have k0 : tg c = a (17 + ne) := by simp [htg, sr2lnkrtTuAsTP16Tgt]
  have k1 : tg (c + 1) = a 3 := by simp [htg, sr2lnkrtTuAsTP16Tgt]
  have k2 : tg (c + 2) = a 11 := by simp [htg, sr2lnkrtTuAsTP16Tgt]
  have k3 : tg (c + 3) = a (17 + ne) + np := by simp [htg, sr2lnkrtTuAsTP16Tgt]
  have k23 : tg (c + 23) = a 16 := by simp [htg, sr2lnkrtTuAsTP16Tgt]
  have k125 : tg (c + 125) = a 1 := by simp [htg, sr2lnkrtTuAsTP16Tgt]
  have k126 : tg (c + 126) = a 5 := by simp [htg, sr2lnkrtTuAsTP16Tgt]
  have k127 : tg (c + 127) = a 6 := by simp [htg, sr2lnkrtTuAsTP16Tgt]
  have k128 : tg (c + 128) = a 7 := by simp [htg, sr2lnkrtTuAsTP16Tgt]
  have k129 : tg (c + 129) = a 8 := by simp [htg, sr2lnkrtTuAsTP16Tgt]
  have k130 : tg (c + 130) = a 9 := by simp [htg, sr2lnkrtTuAsTP16Tgt]
  have k131 : tg (c + 131) = a 10 := by simp [htg, sr2lnkrtTuAsTP16Tgt]
  have k132 : tg (c + 132) = a 15 := by simp [htg, sr2lnkrtTuAsTP16Tgt]
  have k162 : tg (c + 162) = a 2 := by simp [htg, sr2lnkrtTuAsTP16Tgt]
  have k20 : tg (c + 20) = a (17 + ne) - (sr2lkrwBnd cE dE ps : ℤ) - 1 := by simp [htg, sr2lnkrtTuAsTP16Tgt]
  refine Ends.mono (sr2lnkrtTuAsTD_sets (tgt := tg) (μ := μ) (sr2lnkrtTuAsTP15LdSets c ne np cE dE)
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17 + ne] a _ ?_ ?_ ?_) le_rfl fun _ h => h
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e15, e16, e17]
  · simp only [sr2lnkrtTuAsTP15LdSets, sr2lnkrtTuAsTDPOk, sr2lnkrtTuAsTDPVars, List.append_nil, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false, Expr.Safe, Expr.val, Op.eval, Nat.add_zero]
    have hP5 := sr2lnkrtTuAsTP16_polyVars cE dE
    simp only [k24, k0, k1, k2, k3, k23, k125, k126, k127, k128, k129, k130, k131, k132, k162, k20, t19, e0, e1, e2, e3,
      e5, e6, e7, e8, e9, e10, e11, e15, e16, e17, e4, hPol, forall_eq]
    simp (config := {decide := true}) only [true_or, or_true, and_true, true_and, and_self, hPolS]
    refine ⟨⟨by omega, ?_⟩, ?_, ?_⟩
    · rw [hjL, abs_of_nonneg (by positivity)]; exact hjw
    · intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with rfl | hx
      · omega
      · have := hP5 x hx
        omega
    · have hbj : (sr2lkrwBnd cE dE ps : ℤ) ≤ a (17 + ne) := by rw [hjL]; exact hbnd
      refine ⟨?_, ⟨?_, ?_⟩, by push_cast; ring⟩
      · rw [abs_of_nonneg (by linarith)]; linarith
      · push_cast; linarith
      · push_cast
        rw [abs_of_nonneg (by have : (sr2lkrwBnd cE dE ps : ℤ) + 1 ≤ jn := by exact_mod_cast hb
                              linarith)]
        linarith
  · intro loc' h1 h2
    have : loc' = tg := by
      funext x
      by_cases hx : x ∈ (sr2lnkrtTuAsTP15LdSets c ne np cE dE).map Prod.fst
      · exact h1 x (List.mem_append_left _ hx)
      · rw [h2 x hx]
        simp only [sr2lnkrtTuAsTP15LdSets, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
          Nat.add_zero, not_or] at hx
        rw [htg]
        unfold sr2lnkrtTuAsTP16Tgt
        repeat rw [if_neg (by omega)]
    rw [this]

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
# TP16c: save / restore / zero pieces of the loader (`ModSr2LayNestedKindRamTuAsTP16c`)

Prefix `sr2lnkrtTuAsTP16`. Agent TP16, 2026-12-24.
* `TP16Save jj sb np`: `sb+i := M[loc jj + i]` (`i < np`); `_save`: ends in `⟨loc[sb+i := μ (jn+i)], μ⟩`.
* `TP16Store jj sb n`: `M[loc jj + i] := loc (sb+i)` for `i < n`; `_store`: time `5 n`, memory `a ↦ if jn ≤ a < jn+n then loc (sb + (a-jn)) else μ a`.
* `TP16Zero sb np`: `sb+i := 0`; `_zero`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

def sr2lnkrtTuAsTP16Save (jj sb np : ℕ) : List (ℕ × Expr) :=
  (List.range np).map fun i => (sb + i, Expr.load (v jj +' k i))

def sr2lnkrtTuAsTP16Zero (sb np : ℕ) : List (ℕ × Expr) :=
  (List.range np).map fun i => (sb + i, k 0)

def sr2lnkrtTuAsTP16Store (jj sb : ℕ) : ℕ → Stmt
  | 0 => .skip
  | n + 1 => sr2lnkrtTuAsTP16Store jj sb n ;; .store (v jj +' k n) (v (sb + n))

theorem sr2lnkrtTuAsTP16_save {lim : Limits} {P : Program} {d : ℕ} {μ loc : ℕ → ℤ} (jj sb np jn : ℕ)
    (hjb : jj < sb) (hj : loc jj = jn) (hsp : jn + np ≤ lim.space) (hspw : (lim.space : ℤ) ≤ lim.word) :
    Ends lim P d (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTP16Save jj sb np)) ⟨loc, μ⟩
      (sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTP16Save jj sb np))
      (fun σ => σ = ⟨fun x => if sb ≤ x ∧ x < sb + np then μ (jn + (x - sb)) else loc x, μ⟩) := by
  have hw0 : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hspw
  refine sr2lnkrtTuAsTD12_sets _ loc _ ?_ ?_ ?_ ?_
  · unfold sr2lnkrtTuAsTP16Save
    rw [List.map_map]
    exact List.Nodup.map (f := (fun p : ℕ × Expr => p.1) ∘ fun i => (sb + i, Expr.load (v jj +' k i)))
      (fun a b h => by simpa using h) (List.nodup_range)
  · intro p hp x hx hxm
    unfold sr2lnkrtTuAsTP16Save at hp hxm
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hxm
    obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hp'
    have := List.mem_range.1 hi
    simp [sr2lnkrtTuAsTDPVars] at hx
    omega
  · intro p hp
    unfold sr2lnkrtTuAsTP16Save at hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    have hi' := List.mem_range.1 hi
    simp only [Expr.Safe, Expr.val, Op.eval, hj]
    refine ⟨⟨trivial, ?_, ?_⟩, ?_, ?_⟩
    · have : (i : ℤ) ≤ lim.space := by exact_mod_cast (by omega : i ≤ lim.space)
      exact le_trans this hspw
    · rw [abs_of_nonneg (by positivity)]
      have : ((jn + i : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : jn + i ≤ lim.space)
      push_cast at this; linarith
    · positivity
    · have : ((jn + i : ℕ) : ℤ) < lim.space := by exact_mod_cast (by omega : jn + i < lim.space)
      push_cast at this; exact this
  · intro loc' h1 h2
    have : loc' = fun x => if sb ≤ x ∧ x < sb + np then μ (jn + (x - sb)) else loc x := by
      funext x
      by_cases hx : sb ≤ x ∧ x < sb + np
      · rw [if_pos hx]
        have := h1 (x, Expr.load (v jj +' k (x - sb))) (by
          unfold sr2lnkrtTuAsTP16Save
          exact List.mem_map.2 ⟨x - sb, List.mem_range.2 (by omega), by simp <;> omega⟩)
        simp only [Expr.val, Op.eval, hj] at this
        rw [this]
        congr 1
      · rw [if_neg hx]
        apply h2
        unfold sr2lnkrtTuAsTP16Save
        intro hm
        obtain ⟨p, hp, hh⟩ := List.mem_map.1 hm
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
        have := List.mem_range.1 hi
        simp at hh
        omega
    rw [this]

theorem sr2lnkrtTuAsTP16_zero {lim : Limits} {P : Program} {d : ℕ} {μ loc : ℕ → ℤ} (sb np : ℕ)
    (hw0 : (0 : ℤ) ≤ lim.word) :
    Ends lim P d (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTP16Zero sb np)) ⟨loc, μ⟩
      (sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTP16Zero sb np))
      (fun σ => σ = ⟨fun x => if sb ≤ x ∧ x < sb + np then 0 else loc x, μ⟩) := by
  refine sr2lnkrtTuAsTD12_sets _ loc _ ?_ ?_ ?_ ?_
  · unfold sr2lnkrtTuAsTP16Zero
    rw [List.map_map]
    exact List.Nodup.map (f := (fun p : ℕ × Expr => p.1) ∘ fun i => (sb + i, k 0))
      (fun a b h => by simpa using h) (List.nodup_range)
  · intro p hp x hx
    unfold sr2lnkrtTuAsTP16Zero at hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    simp [sr2lnkrtTuAsTDPVars] at hx
  · intro p hp
    unfold sr2lnkrtTuAsTP16Zero at hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    simpa [Expr.Safe] using hw0
  · intro loc' h1 h2
    have : loc' = fun x => if sb ≤ x ∧ x < sb + np then 0 else loc x := by
      funext x
      by_cases hx : sb ≤ x ∧ x < sb + np
      · rw [if_pos hx]
        have := h1 (x, k 0) (by
          unfold sr2lnkrtTuAsTP16Zero
          exact List.mem_map.2 ⟨x - sb, List.mem_range.2 (by omega), by simp <;> omega⟩)
        simpa [Expr.val] using this
      · rw [if_neg hx]
        apply h2
        unfold sr2lnkrtTuAsTP16Zero
        intro hm
        obtain ⟨p, hp, hh⟩ := List.mem_map.1 hm
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
        have := List.mem_range.1 hi
        simp at hh
        omega
    rw [this]

theorem sr2lnkrtTuAsTP16_store {lim : Limits} {P : Program} {d : ℕ} {loc : ℕ → ℤ} (jj sb jn : ℕ) (hj : loc jj = jn)
    (hspw : (lim.space : ℤ) ≤ lim.word) :
    ∀ (n : ℕ) (μ : ℕ → ℤ), jn + n ≤ lim.space →
      Ends lim P d (sr2lnkrtTuAsTP16Store jj sb n) ⟨loc, μ⟩ (5 * n)
        (fun σ => σ = ⟨loc, fun a => if jn ≤ a ∧ a < jn + n then loc (sb + (a - jn)) else μ a⟩)
  | 0, μ, _ => by
    refine Ends.skip ?_
    congr 1
    funext a
    simp
  | n + 1, μ, hsp => by
    have hw0 : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hspw
    refine Ends.seq (5 * n) 5 ?_ (by omega)
    refine Ends.mono (sr2lnkrtTuAsTP16_store jj sb jn hj hspw n μ (by omega)) le_rfl ?_
    intro σ hσ
    subst hσ
    have hnl : (n : ℤ) + jn < lim.space := by
      have : jn + n < lim.space := by omega
      exact_mod_cast (by omega : n + jn < lim.space)
    refine Ends.store (a := v jj +' k n) (e := v (sb + n)) ?_ ?_ ?_ (by simp [Expr.cost]) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, hj]
      refine ⟨trivial, ?_, ?_⟩
      · have : (n : ℤ) ≤ lim.space := by exact_mod_cast (by omega : n ≤ lim.space)
        exact le_trans this hspw
      · rw [abs_of_nonneg (by positivity)]
        push_cast at hnl ⊢
        linarith
    · trivial
    · simp only [Expr.val, Op.eval, hj, Limits.Addr]
      push_cast at hnl ⊢
      constructor
      · positivity
      · linarith
    · congr 1
      funext a
      have hh : ((jn : ℤ) + (n : ℤ)).toNat = jn + n := by
        have : (jn : ℤ) + (n : ℤ) = ((jn + n : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.toNat_natCast]
      simp only [Function.update_apply, Expr.val, Op.eval, hj, hh]
      split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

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
# TP16d: the loader `TP16Ld` and its correctness `hld` from the Ed contract (`ModSr2LayNestedKindRamTuAsTP16d`)

Prefix `sr2lnkrtTuAsTP16`. Agent TP16, 2026-12-24.
`TP16Ld c iE ne np cE dE sb` = `PSets (TP15LdSets ..) ;; PSets Save ;; call iE (TP15LdJs c ne) ;; Store ;; PSets Zero`
(`iE` = procedure index of `QE.body`, a PARAMETER).
`sr2lnkrtTuAsTP16_hld`: from `hEd : Meets lim P' iE (d+1) valsE μ0 Ted R` (the Ed contract instance) the loader ends in the state
`⟨TP16Fin .., TP16Mem ..⟩` with `R r μ'` for some `r μ'`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

def sr2lnkrtTuAsTP16Ld (c iE ne np cE dE sb : ℕ) : Stmt :=
  sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTP15LdSets c ne np cE dE) ;;
    (sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTP16Save (17 + ne) sb np) ;;
      (sr2lnkrtTuAsTDCall iE (sr2lnkrtTuAsTP15LdJs c ne) ;;
        (sr2lnkrtTuAsTP16Store (17 + ne) sb np ;; sr2lnkrtTuAsTDPSets (sr2lnkrtTuAsTP16Zero sb np))))

def sr2lnkrtTuAsTP16Time (c ne np cE dE sb Ted : ℕ) : ℕ :=
  sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTP15LdSets c ne np cE dE) +
    (sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTP16Save (17 + ne) sb np) +
      ((18 + ne) + 2 + Ted + (5 * np + sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTP16Zero sb np))))

/-- Final locals: all `Tgt` values except `0 := r` and the zeroed save block. -/
def sr2lnkrtTuAsTP16Fin (c ne np bnd sb : ℕ) (a : ℕ → ℤ) (r : ℤ) : ℕ → ℤ :=
  fun x => if sb ≤ x ∧ x < sb + np then 0 else Function.update (sr2lnkrtTuAsTP16Tgt c ne np bnd a) 0 r x

/-- Final memory: the Ed output outside the param block, the original param block restored. -/
def sr2lnkrtTuAsTP16Mem (jn np : ℕ) (μ0 μ' : ℕ → ℤ) : ℕ → ℤ :=
  fun a => if jn ≤ a ∧ a < jn + np then μ0 a else μ' a

theorem sr2lnkrtTuAsTP15LdJs_lt (c ne sb : ℕ) (hc : 17 + ne < c) (hsb : c + 163 ≤ sb) :
    ∀ x ∈ sr2lnkrtTuAsTP15LdJs c ne, x < sb := by
  intro x hx
  simp only [sr2lnkrtTuAsTP15LdJs, List.mem_append, List.mem_cons, List.mem_range', List.not_mem_nil, or_false,
    List.mem_singleton] at hx
  omega

theorem sr2lnkrtTuAsTP16_hld {lim : Limits} {P' : Program} {d : ℕ} {μ0 : ℕ → ℤ} {args : List ℤ}
    {R : ℤ → (ℕ → ℤ) → Prop} {Ted : ℕ} {valsE : List ℤ} (c iE ne np cE dE sb : ℕ) (ps : List ℕ)
    (hc : 17 + ne < c) (hsb : c + 163 ≤ sb) (hps : ∀ i < 5, frame args i = (ps.getD i 0 : ℤ))
    (hj0 : 0 ≤ frame args (17 + ne))
    (hsp : (frame args (17 + ne)).toNat + np ≤ lim.space) (hspw : (lim.space : ℤ) ≤ lim.word)
    (hb : sr2lkrwBnd cE dE ps + 1 ≤ (frame args (17 + ne)).toNat)
    (hwE : (((cE + 1) * sr2lkrwSum ps ^ (dE + 1) : ℕ) : ℤ) ≤ lim.word) (hdep : d < lim.depth)
    (hvals : (sr2lnkrtTuAsTP15LdJs c ne).map
      (sr2lnkrtTuAsTP16Tgt c ne np (sr2lkrwBnd cE dE ps) (frame args)) = valsE)
    (hEd : Meets lim P' iE (d + 1) valsE μ0 Ted R) :
    ∃ r μ', R r μ' ∧ Ends lim P' d (sr2lnkrtTuAsTP16Ld c iE ne np cE dE sb) ⟨frame args, μ0⟩
      (sr2lnkrtTuAsTP16Time c ne np cE dE sb Ted)
      (fun σ => σ = ⟨sr2lnkrtTuAsTP16Fin c ne np (sr2lkrwBnd cE dE ps) sb (frame args) r,
        sr2lnkrtTuAsTP16Mem (frame args (17 + ne)).toNat np μ0 μ'⟩) := by
  set a := frame args with ha
  set jn := (a (17 + ne)).toNat with hjn
  set bnd := sr2lkrwBnd cE dE ps with hbnd
  set tg := sr2lnkrtTuAsTP16Tgt c ne np bnd a with htg
  have hword0 : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hspw
  have hjt : tg (17 + ne) = (jn : ℤ) := by
    rw [htg, sr2lnkrtTuAsTP16Tgt_lt (by omega)]; exact (Int.toNat_of_nonneg hj0).symm
  have S1 := sr2lnkrtTuAsTP16_sets (lim := lim) (P := P') (d := d) (μ := μ0) c ne np cE dE ps a hc hps hsp hspw hj0 hb hwE
  have S2 := sr2lnkrtTuAsTP16_save (lim := lim) (P := P') (d := d) (μ := μ0) (loc := tg) (17 + ne) sb np jn
    (by omega) hjt hsp hspw
  set tgS : ℕ → ℤ := fun x => if sb ≤ x ∧ x < sb + np then μ0 (jn + (x - sb)) else tg x with htgS
  have hjS : ∀ y, y < sb → tgS y = tg y := fun y hy => by simp only [htgS]; rw [if_neg (by omega)]
  have hLt := sr2lnkrtTuAsTP15LdJs_lt c ne sb hc hsb
  have hlen := sr2lnkrtTuAsTP15LdJs_len c ne
  have hMap : (sr2lnkrtTuAsTP15LdJs c ne).map tgS = valsE := by
    rw [← hvals]
    exact List.map_congr_left fun x hx => hjS x (hLt x hx)
  have key : Ends lim P' d (sr2lnkrtTuAsTP16Ld c iE ne np cE dE sb) ⟨a, μ0⟩
      (sr2lnkrtTuAsTP16Time c ne np cE dE sb Ted)
      (fun σ => ∃ r μ', R r μ' ∧ σ = ⟨sr2lnkrtTuAsTP16Fin c ne np bnd sb a r,
        sr2lnkrtTuAsTP16Mem jn np μ0 μ'⟩) := by
    unfold sr2lnkrtTuAsTP16Ld sr2lnkrtTuAsTP16Time
    refine Ends.seq _ _ (Ends.mono S1 le_rfl ?_) le_rfl
    intro σ hσ
    subst hσ
    refine Ends.seq _ _ (Ends.mono S2 le_rfl ?_) le_rfl
    intro σ hσ
    subst hσ
    refine Ends.seq ((18 + ne) + 2 + Ted) (5 * np + sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTP16Zero sb np)) ?_ le_rfl
    unfold sr2lnkrtTuAsTDCall
    refine Ends.callLast (x := 0) hEd ?_ ⟨?_, ?_⟩ hdep ?_
    · intro r μ' hR
      refine Ends.seq (5 * np) (sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTP16Zero sb np)) ?_ le_rfl
      have hj : Function.update tgS 0 r (17 + ne) = (jn : ℤ) := by
        rw [Function.update_of_ne (by omega), hjS _ (by omega), hjt]
      refine Ends.mono (sr2lnkrtTuAsTP16_store (lim := lim) (P := P') (d := d) (loc := Function.update tgS 0 r)
        (17 + ne) sb jn hj hspw np μ' hsp) le_rfl ?_
      intro σ hσ
      subst hσ
      refine Ends.mono (sr2lnkrtTuAsTP16_zero (lim := lim) (P := P') (d := d) sb np hword0) le_rfl ?_
      intro σ hσ
      subst hσ
      refine ⟨r, μ', hR, ?_⟩
      simp only [State.mk.injEq]
      constructor
      · funext x
        unfold sr2lnkrtTuAsTP16Fin
        by_cases hx : sb ≤ x ∧ x < sb + np
        · simp only [if_pos hx]
        · simp only [if_neg hx]
          by_cases h0 : x = 0
          · subst h0; simp
          · rw [Function.update_of_ne h0, Function.update_of_ne h0]
            simp only [htgS]; rw [if_neg hx]
      · funext y
        unfold sr2lnkrtTuAsTP16Mem
        by_cases hy : jn ≤ y ∧ y < jn + np
        · rw [if_pos hy, if_pos hy, Function.update_of_ne (by omega)]
          simp only [htgS]
          rw [if_pos (by omega)]
          congr 1; omega
        · rw [if_neg hy, if_neg hy]
    · intro e he
      simp only [List.mem_map] at he
      obtain ⟨j, _, rfl⟩ := he
      trivial
    · rw [List.map_map]
      rw [← hMap]
      exact List.map_congr_left fun x hx => rfl
    · simp [List.map_map, Function.comp_def, Expr.cost, hlen]
  obtain ⟨σ', cc, hex, hcc, r, μ', hR, hσ⟩ := key
  exact ⟨r, μ', hR, σ', cc, hex, hcc, hσ⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: the BASE placement `pl00` (`ModSr2LayNestedKindRamTuAsNU1a`)

Prefix `sr2lnkrtTuAsNU1`. Agent NU1 (2026-12-24).

`sr2lnkrtTuAsNU1Pl00 ..` : the sizes-and-semantics base placement that `sr2lnkrtTuAsPL1Pl0` overwrites (lab, tables) and `sr2lnkrtTuAsTP2Place` re-addresses.
Address fields are `0` (they are overwritten); the fields PL1 overwrites hold dummy values.
Conventions fixed here:
* procedure indices: tail block `j` (`sr2lnkrtTuAsNU1Sz`, 33 blocks incl. sort at 26 and the scatter at 32) starts at `hb + 78 + (sizes before j)`;
* every block-count bound `nb` is `Zb` (the stage times are polylog in `nb`, `n ≤ nb ≤ Zb`);
* `psEI.c = csr.eOff numR`, `psPH.c = nCls + 1`, `psLO.c = numR*numJ+3`, `psLV.c = csr.lOff (numR*numJ)`, `psST.c = numI`;
* `nI = h.nI` (the VOF/RCL stride, `= Y.nInd`; NOT `numI`), `nLm = h.nI`, `cZ = F.nCls`, `DUMJ = numR*numJ + 1`, `Bd = Zb`;
* copy-stage value functions are the CSR / `ξ` reads; per-edge values `eg er en ec` are `lab.eg/erow/ename`, `(cls).val` of the representative edge `xq q`, `te q = etup (xq q)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Procedure-block sizes of the 33 tail blocks in writer order:
PS x7, NL, IB, SB, EI, ED, EOX, sT, PH', LOFF, LVAL, SIG, TT, ITM, EGL, ERW, ENM, ECL, Hd(Sr), Sr, SORT, Hd(Et), Et, Hd(Gs), GsSt, Rz, GsSc. -/
def sr2lnkrtTuAsNU1Sz : List ℕ :=
  [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1, 2, 2, 2, 2, 2, 3]


/-- Procedure index of tail block `j`. -/
def sr2lnkrtTuAsNU1P (hb j : ℕ) : ℕ := hb + 78 + (sr2lnkrtTuAsNU1Sz.take j).sum

/-- If the shapes of the tail list have the sizes `NU1Sz`, `TailOff` is the prefix sum. -/
theorem sr2lnkrtTuAsNU1P_eq_off (tail : List Sr2lnkrtTuAsHTS)
    (hs : tail.map (fun t => sr2lnkrtTuAsHSz t.sh) = sr2lnkrtTuAsNU1Sz) (hb j : ℕ) :
    hb + 78 + sr2lnkrtTuAsHTailOff tail j = sr2lnkrtTuAsNU1P hb j := by
  unfold sr2lnkrtTuAsHTailOff sr2lnkrtTuAsNU1P
  rw [← hs, List.map_take]

/-- The sort procedure `pS` and the scatter procedure `pG` of `Sr2lnkrtTuNum`. -/
def sr2lnkrtTuAsNU1pS (hb : ℕ) : ℕ := sr2lnkrtTuAsNU1P hb 26
def sr2lnkrtTuAsNU1pG (hb : ℕ) : ℕ := sr2lnkrtTuAsNU1P hb 32

/-- The stage-independent free parameters (expression bodies and times that depend on `(L, nc)`/masks only). -/
structure Sr2lnkrtTuAsNU1Cfg where
  hb : ℕ
  Zb : ℕ
  /-- start-memory base of the phase table `ξ` (`ph.Src`) -/
  phSrc : ℕ
  bEg : Sr2lnkrexE
  bEr : Sr2lnkrexE
  bEn : Sr2lnkrexE
  tbEg : ℕ
  tbEr : ℕ
  tbEn : ℕ
  /-- ECL body (decodes `λ` with `sr2lnkrtEdTtLE`; NU8a `sr2lnkrtTuAsNU8ClB`) and its time -/
  bEc : Sr2lnkrexE
  tbEc : ℕ
  eT : ℕ → ℕ → Sr2lnkrexE
  eE : ℕ → ℕ → Sr2lnkrexE
  eP : ℕ → ℕ → Sr2lnkrexE
  tT : ℕ
  tE : ℕ
  tP : ℕ

/-- Flatten a three-index value function `f τ ρ g` to the table index `(off τ + ρ) * nI + g` (`τ` = the last with `off τ ≤ row`). -/
def sr2lnkrtTuAsNU1Flat (off : ℕ → ℕ) (nT nI : ℕ) (f : ℕ → ℕ → ℕ → ℕ) (idx : ℕ) : ℕ :=
  f (Nat.findGreatest (fun τ => off τ ≤ idx / nI) nT) (idx / nI - off (Nat.findGreatest (fun τ => off τ ≤ idx / nI) nT)) (idx % nI)

section

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)

/-- **The base placement `pl00`.** `μ0` = start memory, `csr` its CSR, `ξ` the phases, `off` = the prefix sums of the lab `cR`
(only used to decode `vofB rclB`, the chain-B row functions, to table indices). -/
def sr2lnkrtTuAsNU1Pl00 {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
    (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (pIn pOut nP : ℕ)
    (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ)
    (vofB rclB : ℕ → ℕ → ℕ → ℕ) : Sr2lnkrtTuTLPl numR numJ nPv :=
  let lab := sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP
  let P := sr2lnkrtTuAsNU1P cfg.hb
  let offB := sr2lnkrtTuFeRB lab
  { lab := lab
    sh := fun τ ρ g => if (lab.vOf τ ρ g).isSome then (sr2ltmShR ξ lab τ ρ g).val else 0
    π := π
    F := F
    ER := ER
    xq := xq
    a1q := a1q
    nP := nP
    nE := z.nE
    nI := h.nI
    nLm := h.nI
    R0 := 0
    cZ := F.nCls
    DUMJ := numR * numJ + 1
    Bd := cfg.Zb + h.nT * (numR * numJ)
    ID := 0
    CRa := 0
    CJa := 0
    nCR := 0
    nCJ := 0
    cr := fun _ => 0
    cj := fun _ => 0
    OJa := 0
    OWa := 0
    nOJ := 0
    nOW := 0
    oj := fun _ => 0
    ow := fun _ => 0
    xv := fun _ => 0
    κv := fun _ => 0
    lv := fun _ => 0
    dw := fun _ => 0
    k1 := fun _ => 0
    bb := fun _ => false
    psEI := ⟨P 0, 0, csr.eOff numR⟩
    psPH := ⟨P 1, 0, F.nCls + 1⟩
    psLO := ⟨P 2, 0, numR * numJ + 3⟩
    psLV := ⟨P 3, 0, csr.lOff (numR * numJ)⟩
    psST := ⟨P 4, 0, numI⟩
    psOX := ⟨P 5, 0, 1⟩
    psID := ⟨P 6, 0, 1⟩
    nlP := P 7
    nlA := 0
    nlNb := cfg.Zb
    ibP := P 8
    ibA := 0
    sbP := P 9
    sbA := 0
    ei := ⟨P 10, 0, cfg.Zb, csr.E_I, csr.eOff numR, fun q => (csr.eI q).val⟩
    ed := ⟨P 11, 0, cfg.Zb, csr.E_D, csr.eOff numR, fun q => (csr.eD q).val⟩
    ph := ⟨P 14, 0, cfg.Zb, cfg.phSrc, F.nCls, fun c => (ξ c).val⟩
    lo := ⟨P 15, 0, cfg.Zb, csr.L_OFF, numR * numJ + 1, csr.lOff⟩
    lv' := ⟨P 16, 0, cfg.Zb, csr.L_VAL, csr.lOff (numR * numJ), fun p => (μ0 (csr.L_VAL + p)).toNat⟩
    ox := ⟨P 12, 0, cfg.Zb, csr.E_OFF, numR + 1, fun _ j => csr.eOff j⟩
    st := ⟨P 13, 0, cfg.Zb, csr.T_TAB, numJ, fun i j =>
      if hij : i < numI ∧ j < numJ then (inst.T ⟨i, hij.1⟩ ⟨j, hij.2⟩).val else 0⟩
    sig := ⟨P 17, 0, sr2lnklG ent, Γ.nktNPos t, Γ.nktW * 3 * Γ.Kc, Γ.nktNPos t / (Γ.nktW * 3 * Γ.Kc),
      cfg.tT, cfg.tE, cfg.tP, cfg.eT, cfg.eE, cfg.eP,
      sr2lnkrtTuAsTQT Z t fp inst π F, sr2lnkrtTuAsTQE Z t fp inst π F, sr2lnkrtTuAsTQP Z t fp inst π F,
      fun τ p => if sr2lnkrtTuAsTQT Z t fp inst π F τ p then 1 else 0,
      fun τ p => if sr2lnkrtTuAsTQE Z t fp inst π F τ p then 1 else 0,
      fun τ p => if sr2lnkrtTuAsTQP Z t fp inst π F τ p then 1 else 0⟩
    tt := ⟨P 18, 0, cfg.Zb, pIn, pOut, 0, 0⟩
    itm := ⟨P 19, 0, [], 0, 0, 0, h.nI * z.totW, h.nI * z.totW,
      sr2lnkrtTuAsNU1Flat offB h.nT h.nI vofB, sr2lnkrtTuAsNU1Flat offB h.nT h.nI rclB⟩
    eg := ⟨P 20, 0, cfg.bEg, fun q => lab.eg (xq q), cfg.tbEg, fun q => lab.etup (xq q)⟩
    er := ⟨P 21, 0, cfg.bEr, fun q => lab.erow (xq q), cfg.tbEr, fun q => lab.etup (xq q)⟩
    en := ⟨P 22, 0, cfg.bEn, fun q => lab.ename (xq q), cfg.tbEn, fun q => lab.etup (xq q)⟩
    ec := ⟨P 23, 0, cfg.bEc,
      fun q => (F.cls ((xq q).1, π (xq q).2.1)).val, cfg.tbEc, fun q => lab.etup (xq q)⟩
    hdSr := ⟨P 24, 0⟩
    hdSrL := sr2lnkrtTuSrHd h.EDGE h.POOL h.DWE h.nW 0 0 0 0 0 0 0 numR numJ nP
    srP := P 25
    srA := 0
    ws := 0
    hdEt := ⟨P 27, 0⟩
    etP := P 28
    etA := 0
    hdGs := ⟨P 29, 0⟩
    gsP := P 30
    gsA := 0
    rz := ⟨P 31, 0⟩ }

end

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: the FINAL placement `pl`, layout and ties (`ModSr2LayNestedKindRamTuAsNU1b`)

Prefix `sr2lnkrtTuAsNU1`. Agent NU1. `sr2lnkrtTuAsNU1Pl .. S0` = `PL1Pl` (semantic overwrite + bump addresses) followed by the two address-dependent fixes
`R0 := rz.A` (TBI `hRz`) and `hdSrL := sr2lnkrtTuSrHd EDGE POOL DWE nW eg.A er.A en.A ec.A CRa CJa sbA numR numJ nP` (the `Hd(Sr)` header words; its length is 14 either way,
so the layout lemmas of PL1 transfer: `_slots`, `_lay`, `_d0d`, `_d0b`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)

/-- The two address-dependent fixes. -/
def sr2lnkrtTuAsNU1Fix (h : Sr2lnkrtTuHv) (nP : ℕ) (q : Sr2lnkrtTuTLPl numR numJ nPv) : Sr2lnkrtTuTLPl numR numJ nPv :=
  { q with
    R0 := q.rz.A
    hdSrL := sr2lnkrtTuSrHd h.EDGE h.POOL h.DWE h.nW q.eg.A q.er.A q.en.A q.ec.A q.CRa q.CJa q.sbA numR numJ nP }

theorem sr2lnkrtTuAsNU1Fix_slots (h : Sr2lnkrtTuHv) (nP : ℕ) (q : Sr2lnkrtTuTLPl numR numJ nPv)
    (hq : q.hdSrL.length = 14) :
    sr2lnkrtTuTLSlots h (sr2lnkrtTuAsNU1Fix h nP q) = sr2lnkrtTuTLSlots h q := by
  simp only [sr2lnkrtTuTLSlots, sr2lnkrtTuAsNU1Fix, hq]
  rfl


variable {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
  (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
  (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
  (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
  (vofB rclB : ℕ → ℕ → ℕ → ℕ) (S0 : ℕ)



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
# Nested kind RAM, wTups package: the `done0` tables `mCR..mCk1` and the Q-tie (`ModSr2LayNestedKindRamTuAsNU1d`)

Prefix `sr2lnkrtTuAsNU1`. Agent NU1.
* `sr2lnkrtTuAsNU1Tabs h pl`: the 11 tables of `done0` that `Sr2lnkrtTuNum` names (ID, CR, CJ, OJ, OW, Cx, Ck, Cb, Cl, Cd, Ck1);
  `_mCR .. _mCk1`: the `Num` membership fields, from `Tabs ⊆ done0` (`hsub`).
* `sr2lnkrtTuAsNU1_holds`: `Sr2lnkrtTuChACHolds μ (Tabs h pl)` from the front post (`Sr2lnkrtTuChAPost`), the ID cells (NOT in the post), and pointwise ties of `pl` to the post's functions.
* `sr2lnkrtTuAsNU1_bv`: the Q-tie `bv τ = if bb τ then 1 else 0` for a representative edge (`TLBRep`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {numR numJ nPv : ℕ}

def sr2lnkrtTuAsNU1Tabs (h : Sr2lnkrtTuHv) (pl : Sr2lnkrtTuTLPl numR numJ nPv) : List Sr2lnkrtTuChATab :=
  [(pl.ID, h.nT + 1, fun i => i), (pl.CRa, pl.nCR, pl.cr), (pl.CJa, pl.nCJ, pl.cj), (pl.OJa, pl.nOJ, pl.oj),
    (pl.OWa, pl.nOW, pl.ow), (h.Cx, h.nT, pl.xv), (h.Ck, h.nT, pl.κv), (h.Cb, h.nT, sr2lnkrtTuAsTMBbf pl),
    (h.Cl, h.nT, pl.lv), (h.Cd, h.nT, pl.dw), (h.Ck1, h.nT, pl.k1)]

variable (h : Sr2lnkrtTuHv) (pl : Sr2lnkrtTuTLPl numR numJ nPv) {done0 : List Sr2lnkrtTuChATab}
  (hsub : ∀ t ∈ sr2lnkrtTuAsNU1Tabs h pl, t ∈ done0)

include hsub

theorem sr2lnkrtTuAsNU1_mID : (pl.ID, h.nT + 1, fun i => i) ∈ done0 := hsub _ (by simp [sr2lnkrtTuAsNU1Tabs])
theorem sr2lnkrtTuAsNU1_mCR : (pl.CRa, pl.nCR, pl.cr) ∈ done0 := hsub _ (by simp [sr2lnkrtTuAsNU1Tabs])
theorem sr2lnkrtTuAsNU1_mCJ : (pl.CJa, pl.nCJ, pl.cj) ∈ done0 := hsub _ (by simp [sr2lnkrtTuAsNU1Tabs])
theorem sr2lnkrtTuAsNU1_mOJ : (pl.OJa, pl.nOJ, pl.oj) ∈ done0 := hsub _ (by simp [sr2lnkrtTuAsNU1Tabs])
theorem sr2lnkrtTuAsNU1_mOW : (pl.OWa, pl.nOW, pl.ow) ∈ done0 := hsub _ (by simp [sr2lnkrtTuAsNU1Tabs])
theorem sr2lnkrtTuAsNU1_mCx : (h.Cx, h.nT, pl.xv) ∈ done0 := hsub _ (by simp [sr2lnkrtTuAsNU1Tabs])
theorem sr2lnkrtTuAsNU1_mCk : (h.Ck, h.nT, pl.κv) ∈ done0 := hsub _ (by simp [sr2lnkrtTuAsNU1Tabs])
theorem sr2lnkrtTuAsNU1_mCb : (h.Cb, h.nT, sr2lnkrtTuAsTMBbf pl) ∈ done0 := hsub _ (by simp [sr2lnkrtTuAsNU1Tabs])
theorem sr2lnkrtTuAsNU1_mCl : (h.Cl, h.nT, pl.lv) ∈ done0 := hsub _ (by simp [sr2lnkrtTuAsNU1Tabs])
theorem sr2lnkrtTuAsNU1_mCd : (h.Cd, h.nT, pl.dw) ∈ done0 := hsub _ (by simp [sr2lnkrtTuAsNU1Tabs])
theorem sr2lnkrtTuAsNU1_mCk1 : (h.Ck1, h.nT, pl.k1) ∈ done0 := hsub _ (by simp [sr2lnkrtTuAsNU1Tabs])

omit hsub

/-- **Holds of the 11 tables from the front post.** -/
theorem sr2lnkrtTuAsNU1_holds {PB D B0 E : ℕ} {μ0 μ : ℕ → ℤ} {z : Sr2lnkrtTuSz}
    {off noff pj : ℕ → ℕ} {qf xv κv bv lv dw k1 : ℕ → ℕ} {mkT mkX : ℕ → ℕ → ℕ}
    {wd nd : ℕ → ℕ → ℕ → ℕ → ℕ} {cr cn cj : ℕ → ℕ}
    (Po : Sr2lnkrtTuChAPost PB D B0 E μ0 μ h z off noff pj qf xv κv bv lv dw k1 mkT mkX wd nd cr cn cj)
    (hID : ∀ c ≤ h.nT, μ (sr2lnkrtTuChAID B0 z + c) = (c : ℤ))
    (hO : h.O = sr2lnkrtTuLayOW B0)
    (eID : pl.ID = sr2lnkrtTuChAID B0 z) (eCR : pl.CRa = sr2lnkrtTuChACR B0 z ∧ pl.nCR = z.nT)
    (eCJ : pl.CJa = sr2lnkrtTuChACJ B0 z ∧ pl.nCJ = z.nT)
    (eOJ : pl.OJa = sr2lnkrtTuLayOJ B0 z ∧ pl.nOJ = z.nT + 1) (eOW : pl.OWa = sr2lnkrtTuLayOW B0 ∧ pl.nOW = z.nT + 1)
    (tcr : ∀ τ < h.nT, pl.cr τ = cr τ) (tcj : ∀ τ < h.nT, pl.cj τ = cj τ)
    (toj : ∀ τ ≤ h.nT, pl.oj τ = pj τ) (tow : ∀ τ ≤ h.nT, pl.ow τ = off τ)
    (txv : ∀ τ < h.nT, pl.xv τ = xv τ) (tκ : ∀ τ < h.nT, pl.κv τ = κv τ)
    (tbb : ∀ τ < h.nT, (if pl.bb τ then 1 else 0 : ℕ) = bv τ)
    (tlv : ∀ τ < h.nT, pl.lv τ = lv τ) (tdw : ∀ τ < h.nT, pl.dw τ = dw τ) (tk1 : ∀ τ < h.nT, pl.k1 τ = k1 τ) :
    Sr2lnkrtTuChACHolds μ (sr2lnkrtTuAsNU1Tabs h pl) := by
  have hn := Po.lay.2.1
  intro t ht i hi
  simp only [sr2lnkrtTuAsNU1Tabs, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hi ⊢
  · rw [eID]; exact hID i (by omega)
  · rw [eCR.1, tcr i (by omega)]; exact Po.hCR i (by omega)
  · rw [eCJ.1, tcj i (by omega)]; exact Po.hCJ i (by omega)
  · rw [eOJ.1, toj i (by have := eOJ.2; omega)]; exact Po.hOJ i (by have := eOJ.2; omega)
  · rw [eOW.1, tow i (by have := eOW.2; omega), ← hO]; exact Po.hOW i (by have := eOW.2; omega)
  · rw [txv i hi]; exact Po.hCx i hi
  · rw [tκ i hi]; exact Po.hCk i hi
  · simp only [sr2lnkrtTuAsTMBbf]; rw [tbb i hi]; exact Po.hCb i hi
  · rw [tlv i hi]; exact Po.hCl i hi
  · rw [tdw i hi]; exact Po.hCd i hi
  · rw [tk1 i hi]; exact Po.hCk1 i hi

end

section Q

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)

/-- **The Q-tie** (`mCb`): for a representative edge, `bv τ = if bb τ then 1 else 0`. -/
theorem sr2lnkrtTuAsNU1_bv {lst : List (Sr2lcEdge numR numJ nPv)} {pIn pOut nP : ℕ} {qf : ℕ → ℕ} {τ : ℕ}
    (hr : sr2lnkrtTuAsTLBRep Z t fp inst π F lst pIn pOut nP qf τ) :
    sr2lnkrtTuAsTLBBv Z t π lst qf τ = if sr2lnkrtTuAsTQbb Z t fp inst π F τ then 1 else 0 := by
  obtain ⟨x, hx, htr⟩ := sr2lnkrtTuAsTLB_tr_eq hr
  rw [← sr2lnkrtTuAsTLB_b hx]
  unfold sr2lnkrtTuAsTQbb
  rw [htr]

end Q

section D0

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)
  {μ0 : ℕ → ℤ} (cfg : Sr2lnkrtTuAsNU1Cfg) (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
  (csr : SrListCsr inst μ0) (ξ : ℕ → ZMod (2 ^ w)) (B0 pIn pOut nP : ℕ)
  (lst : List (Sr2lcEdge numR numJ nPv)) (qf off pj : ℕ → ℕ)
  (ER : List (Sr2lcEdge numR numJ nPv)) (xq : ℕ → Sr2lcEdge numR numJ nPv) (a1q : ℕ → ℕ) (PHa : ℕ)
  (vofB rclB : ℕ → ℕ → ℕ → ℕ) (done0 : List Sr2lnkrtTuChATab)



end D0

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
# Nested kind RAM, wTups package: edge-stage numerics, generic part (`ModSr2LayNestedKindRamTuAsNU3a`)

Prefix `sr2lnkrtTuAsNU3`. Agent NU3.
`sr2lnkrtTuAsNU3_ed`: `Sr2lnkrtTuTLEd` (fields of `Num.eg/er/en/ec`, with the EDGE-indexed columns `fun q => Y (te q)`)
from the generic numerics, the start-memory edge table `Sr2lnkrtTuAsNU3Src`, the five column tables in `done`, and the row rule `hb`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsNU3_keep {PB D A n B0 E a : ℕ} (hEPB : E ≤ PB)
    (hAr : B0 + sr2lnkrtTuLayK ≤ A ∧ A + n ≤ E)
    (hloc : (a < B0 ∨ E ≤ a) ∧ a < PB) : Sr2lnkrtTuKeep PB D A n B0 sr2lnkrtTuLayK a 1 := by
  unfold Sr2lnkrtTuKeep
  omega

theorem sr2lnkrtTuAsNU3_keepT {PB D A n B0 E a : ℕ} (hEPB : E ≤ PB)
    (hlo : B0 + sr2lnkrtTuLayK ≤ a) (hhi : a + 1 ≤ E) (hd : a + 1 ≤ A ∨ A + n ≤ a) :
    Sr2lnkrtTuKeep PB D A n B0 sr2lnkrtTuLayK a 1 := by
  unfold Sr2lnkrtTuKeep
  omega

section

variable {lim : Limits} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {d PB D B0 E Zb : ℕ}

/-- **One tuple column read through the edge tuple.** -/
theorem sr2lnkrtTuAsNU3_col (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb) {A nE T nT : ℕ} {Y te : ℕ → ℕ}
    {μ : ℕ → ℤ} {done : List Sr2lnkrtTuChATab}
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + nE ≤ t.1))
    (hm : (T, nT, Y) ∈ done) (hh : Sr2lnkrtTuChACHolds μ done)
    (hte : ∀ q, te q < nT) (hY : ∀ τ < nT, Y τ ≤ Zb) :
    Sr2lnkrtTuTlEdT lim.word lim.space PB D A nE B0 sr2lnkrtTuLayK nE μ T (lim.space + 4000 * Zb) te
      (fun q => Y (te q)) := by
  obtain ⟨a1, a2, a3⟩ := hdone _ hm
  simp only at a1 a2 a3
  have hE := G.hEPB
  have hsp := G.hsp
  refine ⟨fun q _ => ?_, fun q _ => ?_, fun q _ => ?_, fun q => ?_, fun q _ => ?_⟩
  · have := hte q; omega
  · have := hte q
    exact sr2lnkrtTuAsNU3_keepT hE (by omega) (by omega) (by omega)
  · exact hh _ hm (te q) (hte q)
  · exact G.le (by have := hY _ (hte q); omega)
  · have := hte q; omega

/-- **Package hypothesis `hed`** (instance-loader contract): the edge table in the start memory, word `k` of edge `q`
(`k = 1..5`: `v'`, `j`, `v`, `a`, `τ`) lives at `EDGE + (5q + k)`, outside the layout `[B0, E)` and below `PB`. -/
structure Sr2lnkrtTuAsNU3Src (PB B0 E : ℕ) (μ0 : ℕ → ℤ) (h : Sr2lnkrtTuHv) (nE : ℕ) (w : ℕ → ℕ → ℕ) : Prop where
  loc : ∀ q < nE, ∀ k, 1 ≤ k → k ≤ 5 →
    (h.EDGE + (q * 5 + k) < B0 ∨ E ≤ h.EDGE + (q * 5 + k)) ∧ h.EDGE + (q * 5 + k) < PB
  val : ∀ q < nE, ∀ k, 1 ≤ k → k ≤ 5 → μ0 (h.EDGE + (q * 5 + k)) = (w q k : ℤ)

theorem Sr2lnkrtTuAsNU3Src.cell {PB D B0 E : ℕ} {μ0 μ : ℕ → ℤ} {nE : ℕ} {w : ℕ → ℕ → ℕ}
    (S : Sr2lnkrtTuAsNU3Src PB B0 E μ0 h nE w) (hx : Sr2lnkrtTuExt PB D B0 E μ0 μ) {q k : ℕ}
    (hq : q < nE) (hk1 : 1 ≤ k) (hk5 : k ≤ 5) : μ (h.EDGE + (q * 5 + k)) = (w q k : ℤ) := by
  have hl := S.loc q hq k hk1 hk5
  rw [hx _ (Or.inl hl.2) hl.1, S.val q hq k hk1 hk5]

set_option maxHeartbeats 4000000 in
/-- **The generic edge stage** `Sr2lnkrtTuTLEd` (EGL ERW ENM ECL), edge-indexed columns. -/
theorem sr2lnkrtTuAsNU3_ed {P : Program} {μ0 : ℕ → ℤ} {p A offA nE : ℕ} {body : Sr2lnkrexE} {V : ℕ → ℕ}
    {tb : ℕ} {te : ℕ → ℕ} {w : ℕ → ℕ → ℕ} {Xv Kv Bv Lv K1v : ℕ → ℕ} {done : List Sr2lnkrtTuChATab}
    (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb)
    (hPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK p (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuTlEdP sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlCx sr2lnkrtTuSlCk sr2lnkrtTuSlCb
        sr2lnkrtTuSlCl sr2lnkrtTuSlDWE sr2lnkrtTuSlnW sr2lnkrtTuSlCk1 body)))
    (hAr : B0 + sr2lnkrtTuLayK ≤ A ∧ A + nE ≤ E) (hnEZ : nE ≤ Zb)
    (hDW : h.DWE + nE * h.nW ≤ lim.space)
    (S : Sr2lnkrtTuAsNU3Src PB B0 E μ0 h nE w) (hte : ∀ q, te q < h.nT) (hte5 : ∀ q < nE, te q = w q 5)
    (hdone : ∀ t ∈ done, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + nE ≤ t.1))
    (mx : (h.Cx, h.nT, Xv) ∈ done) (mk : (h.Ck, h.nT, Kv) ∈ done) (mb : (h.Cb, h.nT, Bv) ∈ done)
    (ml : (h.Cl, h.nT, Lv) ∈ done) (m1 : (h.Ck1, h.nT, K1v) ∈ done)
    (hXb : ∀ τ < h.nT, Xv τ ≤ Zb) (hKb : ∀ τ < h.nT, Kv τ ≤ Zb) (hBb : ∀ τ < h.nT, Bv τ ≤ Zb)
    (hLb : ∀ τ < h.nT, Lv τ ≤ Zb) (h1b : ∀ τ < h.nT, K1v τ ≤ Zb)
    (hb : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D A nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA nE 1) μ nE 1 (fun c => c)
        (fun q => [Xv (te q), Kv (te q), Bv (te q), Lv (te q), h.DWE + q * h.nW, K1v (te q)])
        fun ν q ρ f env => Sr2lnkrexG lim.word lim.space PB D ν body env (V q) tb) :
    Sr2lnkrtTuTLEd lim P h PB D B0 E Zb μ0 p A offA nE body V tb te (fun q => Xv (te q)) (fun q => Kv (te q))
      (fun q => Bv (te q)) (fun q => Lv (te q)) (fun q => K1v (te q)) done := by
  have hE := G.hEPB
  have hsp := G.hsp
  have hone := G.one
  refine ⟨hPr, hAr, hnEZ, fun μ hx hh => ?_, fun μ hx hh => sr2lnkrtTuAsNU3_col G hdone mx hh hte hXb,
    fun μ hx hh => sr2lnkrtTuAsNU3_col G hdone mk hh hte hKb, fun μ hx hh => sr2lnkrtTuAsNU3_col G hdone mb hh hte hBb,
    fun μ hx hh => sr2lnkrtTuAsNU3_col G hdone ml hh hte hLb, fun μ hx hh => sr2lnkrtTuAsNU3_col G hdone m1 hh hte h1b,
    fun q hq => ?_, hb⟩
  · refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q => ?_, fun q hq => ?_⟩
    · have := (S.loc q hq 5 (by norm_num) le_rfl).2; omega
    · exact sr2lnkrtTuAsNU3_keep hE hAr (S.loc q hq 5 (by norm_num) le_rfl)
    · rw [S.cell hx hq (by norm_num) le_rfl, hte5 q hq]
    · exact G.le (by have := hte q; have := G.znT; omega)
    · have := (S.loc q hq 5 (by norm_num) le_rfl).2; omega
  · have := Nat.mul_le_mul_right h.nW (Nat.succ_le_of_lt hq)
    rw [Nat.succ_mul] at this
    omega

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
# Nested kind RAM, wTups package: `hdSr` and `sr` numerics (`ModSr2LayNestedKindRamTuAsNU3b`)

Prefix `sr2lnkrtTuAsNU3`. Agent NU3.
`sr2lnkrtTuAsNU3_hdSr` (`Sr2lnkrtTuTLHd` of the Sr header), `sr2lnkrtTuAsNU3_sr` (`Sr2lnkrtTuTLSr`).
-/

namespace APSPResearch.Modular.SharedRows

open Light



theorem sr2lnkrtTuAsNU3_cellν {PB E A n : ℕ} {μ ν : ℕ → ℤ} {done : List Sr2lnkrtTuChATab}
    (hE : E ≤ PB) (hdone : ∀ t ∈ done, t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + n ≤ t.1))
    (hh : Sr2lnkrtTuChACHolds μ done) (hν : ∀ x < PB, (x < A ∨ A + n ≤ x) → ν x = μ x)
    {t : Sr2lnkrtTuChATab} (ht : t ∈ done) {i : ℕ} (hi : i < t.2.1) :
    ν (t.1 + i) = (t.2.2 i : ℤ) ∧ t.1 + i < PB := by
  obtain ⟨a1, a2⟩ := hdone t ht
  have h1 : t.1 + i < PB := by omega
  refine ⟨?_, h1⟩
  rw [hν _ h1 (by omega), hh t ht i hi]

theorem sr2lnkrtTuAsNU3_cell0 {PB D B0 E A n : ℕ} {μ0 μ ν : ℕ → ℤ} (hx : Sr2lnkrtTuExt PB D B0 E μ0 μ)
    (hAr : B0 ≤ A ∧ A + n ≤ E) (hν : ∀ x < PB, (x < A ∨ A + n ≤ x) → ν x = μ x) {x : ℕ}
    (hl : (x < B0 ∨ E ≤ x) ∧ x < PB) : ν x = μ0 x := by
  rw [hν x hl.2 (by omega), hx x (Or.inl hl.2) hl.1]

section

variable {numR numJ nPv : ℕ} {lim : Limits} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {d PB D B0 E Zb : ℕ}

set_option maxHeartbeats 8000000 in
/-- **`sr` of `Num`** (`Sr2lnkrtTuTLSr`). Named package hypotheses: `hpool0` (the pool in the start memory), `S` (the edge table
in the start memory, word `k` of edge `q` is `w q k`, `hw`), the lab value bounds `hbK hbv hbS` (`≤ Bd`), `hxt` (`etup < nT`). -/
theorem sr2lnkrtTuAsNU3_sr {P : Program} {μ0 : ℕ → ℤ} {lab : Sr2ltmLab numR numJ nPv} {π : Fin numJ → Fin nPv}
    {F : Sr2lcFrame numR numJ nPv} {p A n H EGL ERW ENM ECL CR CJ SB nP Bd nCR nCJ : ℕ}
    {xq : ℕ → Sr2lcEdge numR numJ nPv} {a1q : ℕ → ℕ} {done : List Sr2lnkrtTuChATab}
    {Veg Ver Ven Vec : ℕ → ℕ} {cr cj : ℕ → ℕ} {hdL : List ℕ} {w : ℕ → ℕ → ℕ}
    (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb)
    (hPr : Sr2lnkrtTuTLPrF P D p sr2lnkrtTuSrE)
    (hAr : B0 + sr2lnkrtTuLayK ≤ A ∧ A + 8 * n ≤ E) (hHr : B0 ≤ H ∧ H ≤ E)
    (hnB : 16 * (8 * n + 10) ≤ Bd) (hBW : ((lim.space + Bd : ℕ) : ℤ) ≤ lim.word) (hZB : Zb ≤ Bd)
    (hdone : ∀ t ∈ done, t.1 + t.2.1 ≤ E ∧ (t.1 + t.2.1 ≤ A ∨ A + 8 * n ≤ t.1))
    (hdLe : hdL = sr2lnkrtTuSrHd h.EDGE h.POOL h.DWE h.nW EGL ERW ENM ECL CR CJ SB numR numJ nP)
    (hdW : ∀ a ∈ hdL, a ≤ lim.space + Zb)
    (mH : (H, hdL.length, fun i => hdL.getD i 0) ∈ done)
    (mG : (EGL, n, sr2lnkrtTuBqSVal (fun c => c) n 1 (fun q _ _ => Veg q)) ∈ done)
    (mR : (ERW, n, sr2lnkrtTuBqSVal (fun c => c) n 1 (fun q _ _ => Ver q)) ∈ done)
    (mN : (ENM, n, sr2lnkrtTuBqSVal (fun c => c) n 1 (fun q _ _ => Ven q)) ∈ done)
    (mC : (ECL, n, sr2lnkrtTuBqSVal (fun c => c) n 1 (fun q _ _ => Vec q)) ∈ done)
    (mCR : (CR, nCR, cr) ∈ done) (mCJ : (CJ, nCJ, cj) ∈ done)
    (mSB : (SB, h.nT + 1, sr2lnkrtTuXpV cr cj) ∈ done)
    (hnCR : h.nT ≤ nCR) (hnCJ : h.nT ≤ nCJ)
    (hVg : ∀ q < n, Veg q = lab.eg (xq q)) (hVr : ∀ q < n, Ver q = lab.erow (xq q))
    (hVn : ∀ q < n, Ven q = lab.ename (xq q))
    (hVc : ∀ q < n, Vec q = (F.cls ((xq q).1, π (xq q).2.1)).val)
    (hcr : ∀ τ < h.nT, cr τ = lab.cR τ) (hcj : ∀ τ < h.nT, cj τ = lab.cJ τ)
    (hxt : ∀ q < n, lab.etup (xq q) < h.nT)
    (S : Sr2lnkrtTuAsNU3Src PB B0 E μ0 h n w)
    (hw : ∀ q < n, ∀ f < 5, w q (f + 1) =
      ([(xq q).1.val, (xq q).2.1.val, (xq q).2.2.1.val, (xq q).2.2.2.val, lab.etup (xq q)] : List ℕ).getD f 0)
    (hpool0 : ∀ j < numJ, μ0 (h.POOL + j) = (sr2lnkrtTuJiPv π j : ℤ) ∧ h.POOL + j < PB ∧
      (h.POOL + j < B0 ∨ E ≤ h.POOL + j))
    (ha1 : ∀ q < n, a1q q = sr2lnkrtTuJiPv π (xq q).2.1.val)
    (hbK : ∀ q < n, sr2lnkrtTuFeK lab (xq q) ≤ Bd ∧ 1 ≤ numJ)
    (hbv : ∀ q < n, lab.eg (xq q) ≤ Bd ∧ (F.cls ((xq q).1, π (xq q).2.1)).val ≤ Bd ∧ lab.erow (xq q) ≤ Bd ∧
      lab.ename (xq q) ≤ Bd ∧ a1q q ≤ Bd ∧ h.DWE + q * h.nW ≤ lim.space ∧ lab.cR (lab.etup (xq q)) ≤ Bd ∧
      lab.cJ (lab.etup (xq q)) ≤ Bd ∧ numR ≤ Bd ∧ nP ≤ Bd ∧ numJ ≤ Bd ∧ nPv ≤ Bd ∧ h.nW ≤ Bd)
    (hbS : ∀ q < n, sr2lnkrtTuFeSB lab (lab.etup (xq q)) + lab.cR (lab.etup (xq q)) * lab.cJ (lab.etup (xq q)) ≤ Bd) :
    Sr2lnkrtTuTLSr lim P lab π F PB D B0 E μ0 p A n H h.EDGE h.POOL h.DWE h.nW EGL ERW ENM ECL CR CJ SB nP Bd xq a1q done := by
  have hE := G.hEPB
  have hsp := G.hsp
  have hlen : hdL.length = 14 := by rw [hdLe]; rfl
  refine ⟨hPr, hAr, hHr, hnB, fun μ hx hh q hq ν hν => ?_⟩
  have tab : ∀ t ∈ done, ∀ i < t.2.1, ν (t.1 + i) = (t.2.2 i : ℤ) ∧ t.1 + i < PB :=
    fun t ht i hi => sr2lnkrtTuAsNU3_cellν hE hdone hh hν ht hi
  have c0 := fun {x : ℕ} (hl : (x < B0 ∨ E ≤ x) ∧ x < PB) => sr2lnkrtTuAsNU3_cell0 (D := D) hx ⟨by omega, hAr.2⟩ hν hl
  have hxt' := hxt q hq
  have hveg := sr2lnkrtTuTlEd_val Veg hq
  have hver := sr2lnkrtTuTlEd_val Ver hq
  have hven := sr2lnkrtTuTlEd_val Ven hq
  have hvec := sr2lnkrtTuTlEd_val Vec hq
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ := hbv q hq
  refine ⟨by omega, (le_trans (by exact_mod_cast (by omega : _ ≤ lim.space + Bd)) hBW), ⟨?_, fun s hs => ?_⟩, fun s hs => ?_, fun f hf => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨(hbK q hq).1, (hbK q hq).2⟩, ⟨b1, b2, b3, b4, b5, by omega, b7, b8, b9, b10, b11, b12, b13⟩, hbS q hq⟩
  · have := (hdone _ mH).1; simp only at this; omega
  · have := (tab _ mH s (by simp only; omega)).1
    rw [hdLe] at this
    simpa [hdLe] using this
  · have hs' : s < hdL.length := by omega
    have := hdW _ (List.getElem_mem hs')
    rw [← hdLe, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs']
    simp only [Option.getD_some]
    omega
  · have e : h.EDGE + 1 + 5 * q + f = h.EDGE + (q * 5 + (f + 1)) := by omega
    have hl := S.loc q hq (f + 1) (by omega) (by omega)
    rw [e, c0 hl, S.val q hq (f + 1) (by omega) (by omega), hw q hq f hf]
    exact ⟨rfl, hl.2⟩
  · have hj := (xq q).2.1.isLt
    obtain ⟨e1, e2, e3⟩ := hpool0 _ hj
    have hl : (h.POOL + (xq q).2.1.val < B0 ∨ E ≤ h.POOL + (xq q).2.1.val) ∧ h.POOL + (xq q).2.1.val < PB := ⟨e3, e2⟩
    rw [c0 hl, e1, ha1 q hq]
    exact ⟨rfl, e2⟩
  · have := tab _ mG q (by simpa using hq)
    simp only at this
    rw [hveg, hVg q hq] at this
    exact this
  · have := tab _ mR q (by simpa using hq)
    simp only at this
    rw [hver, hVr q hq] at this
    exact this
  · have := tab _ mN q (by simpa using hq)
    simp only at this
    rw [hven, hVn q hq] at this
    exact this
  · have := tab _ mC q (by simpa using hq)
    simp only at this
    rw [hvec, hVc q hq] at this
    exact this
  · have := tab _ mCR (lab.etup (xq q)) (by simp only; omega)
    simp only at this
    rw [hcr _ hxt'] at this
    exact this
  · have := tab _ mCJ (lab.etup (xq q)) (by simp only; omega)
    simp only at this
    rw [hcj _ hxt'] at this
    exact this
  · have := tab _ mSB (lab.etup (xq q)) (by simp only; omega)
    simp only at this
    have e : sr2lnkrtTuXpV cr cj (lab.etup (xq q)) = sr2lnkrtTuFeSB lab (lab.etup (xq q)) := by
      unfold sr2lnkrtTuXpV sr2lnkrtTuFeSB
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      rw [hcr j (by omega), hcj j (by omega)]
    rw [e] at this
    exact this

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
# Nested kind RAM, wTups package: the edge row rules `hb` (`ModSr2LayNestedKindRamTuAsNU3c`)

Prefix `sr2lnkrtTuAsNU3`. Agent NU3.
`sr2lnkrtTuAsNU3_pfq_val` (pointwise value congruence of `PfQ`), `sr2lnkrtTuAsNU3_reads` (the memory facts of the edge word `k`),
`sr2lnkrtTuAsNU3_hb_ecl` (the `hb` of `sr2lnkrtTuAsNU3_ed` for ECL, from `sr2lnkrtTuTlCl_hb`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsNU3_pfq_val {PB D A n H K m dv : ℕ} {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {off : ℕ → ℕ} {pf : ℕ → List ℕ}
    {W : ℤ} {S : ℕ} {body : Sr2lnkrexE} {V V' : ℕ → ℕ} {tb : ℕ} (hVV : ∀ q < m, V' q = V q)
    (hb : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf
      fun ν q _ _ env => Sr2lnkrexG W S PB D ν body env (V' q) tb) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf
      fun ν q _ _ env => Sr2lnkrexG W S PB D ν body env (V q) tb := by
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  have := hb ν hh hk τ hτ ρ hρ f hf xs hxs
  simp only at this ⊢
  rwa [hVV τ hτ] at this

section

variable {lim : Limits} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {d PB D B0 E Zb : ℕ}

/-- The memory facts of the edge word `k` (`1 ≤ k ≤ 5`) at a round-start memory. -/
theorem sr2lnkrtTuAsNU3_reads (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb) {A nE : ℕ} {μ0 μ : ℕ → ℤ}
    {w : ℕ → ℕ → ℕ} (hAr : B0 + sr2lnkrtTuLayK ≤ A ∧ A + nE ≤ E) (hnEZ : nE ≤ Zb)
    (hx : Sr2lnkrtTuExt PB D B0 E μ0 μ) (S : Sr2lnkrtTuAsNU3Src PB B0 E μ0 h nE w) {k : ℕ} (hk1 : 1 ≤ k)
    (hk5 : k ≤ 5) (hwb : ∀ q < nE, w q k ≤ Zb) :
    (∀ q < nE, h.EDGE + (q * 5 + k) < lim.space) ∧
    (∀ q < nE, Sr2lnkrtTuKeep PB D A nE B0 sr2lnkrtTuLayK (h.EDGE + (q * 5 + k)) 1) ∧
    (∀ q < nE, μ (h.EDGE + (q * 5 + k)) = ((if q < nE then w q k else 0 : ℕ) : ℤ)) ∧
    (∀ q, (((if q < nE then w q k else 0 : ℕ)) : ℤ) ≤ lim.word) ∧
    (∀ q < nE, h.EDGE + (q * 5 + k) + 5 + q + 1 ≤ lim.space + 4000 * Zb) := by
  have hE := G.hEPB
  have hsp := G.hsp
  have hone := G.one
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q => ?_, fun q hq => ?_⟩
  · have := (S.loc q hq k hk1 hk5).2; omega
  · exact sr2lnkrtTuAsNU3_keep hE hAr (S.loc q hq k hk1 hk5)
  · rw [if_pos hq]; exact S.cell hx hq hk1 hk5
  · by_cases hq : q < nE
    · rw [if_pos hq]; exact G.le (by have := hwb q hq; omega)
    · rw [if_neg hq]; exact G.le (by omega)
  · have := (S.loc q hq k hk1 hk5).2; omega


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
# Nested kind RAM, wTups package: ECL with decoded `λ` (`ModSr2LayNestedKindRamTuAsNU8a`)

Prefix `sr2lnkrtTuAsNU8`. Agent NU8.

FINDING (main decided fix (a)): the `Cl` column is `Z.tagIx t (π x.2.1)` (compact index) while the frame class is `Γ.tag t (π x.2.1) + PA * x.1`;
the old ECL body `TlClB` (`λ + PA * v'`) therefore gave the wrong value. NEW ECL body `sr2lnkrtTuAsNU8ClB` decodes `λ` with `sr2lnkrtEdTtLE`
(= `sr2lnkrtEdTtL FT FA Λ t Kc ks (lv q)`, which is `EnLamOf (tagIx w) = w` by `sr2lnkrtTuChAMk_lamEq/_lam_tagIx`).
* `sr2lnkrtTuAsNU8ClB K sE sPA FT FA Λ`, `sr2lnkrtTuAsNU8_cl_hb` (row rule, value `TtL (lv q) + PA * v'`, time `sr2lnkrtTuAsNU8ClT`),
* `sr2lnkrtTuAsNU8_hb_ecl` (the `hb` of `sr2lnkrtTuAsNU3_ed` for ECL).
CHANGED EXISTING (backups /tmp/nu8bak/): `Sr2lnkrtTuAsNU1Cfg` gets two fields `bEc tbEc` (NU1a); `pl.ec` of `sr2lnkrtTuAsNU1Pl00` uses `cfg.bEc`, `cfg.tbEc`
(was `TlClB ..`, `400`); NU1c/NU5b ties `pl.ec.body = cfg.bEc`, `pl.ec.tb = cfg.tbEc`. Package hypotheses `cfg.bEc = sr2lnkrtTuAsNU8ClB sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlPA FT FA Λ`,
`cfg.tbEc = sr2lnkrtTuAsNU8ClT ..` (time of the ECL stage; TT1 must use this instead of 400).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The ECL body: `lett v'` then `lamOf(λ) + PA * v'` (levels `10 + K`, `3 + sPA`, `13 + K`; environment length `14 + K`). -/
def sr2lnkrtTuAsNU8ClB (K sE sPA : ℕ) (FT FA : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) : Sr2lnkrexE :=
  .lett (sr2lnkrtTuTlEw K sE 1)
    (Sr2lnkrexE.add (sr2lnkrtEdTtLE FT FA Λ (14 + K) (10 + K)) (Sr2lnkrexE.mul (.v (3 + sPA)) (.v (13 + K))))

/-- The time of the ECL stage. -/
def sr2lnkrtTuAsNU8ClT (t : ℕ) (Λ : Sr2lnkrexrL) (Kc : ℕ) (FT FA : Sr2lnkrexrF) (wm X : ℕ) (ks : ℕ → ℕ) : ℕ :=
  sr2lnkrtEdTtLT (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) FA.wl.length FT.wl.length wm X
    (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod + 500

section

variable {lim : Limits} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {d PB D B0 E Zb : ℕ}

set_option maxHeartbeats 8000000 in
/-- **The ECL rule with decoded `λ`.** -/
theorem sr2lnkrtTuAsNU8_cl_hb {W : ℤ} {S A n H K m dv Ee PA M sE sPA : ℕ} {hvf : ℕ → ℕ} {μ : ℕ → ℤ}
    {off : ℕ → ℕ} {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ} {FR nT nF nB Dm : ℕ} {dg : ℕ → ℕ}
    {sP st sK sFR snT snF snB : ℕ}
    (Fm : Sr2lnkrtTuFrame Λ W S PB D A n H K hvf μ P t Kc ks FR nT nF nB Dm dg
      sP st sK sFR snT snF snB) (hnB : nB = t * Λ.G * Kc)
    {xv κv bv lv dw k1 vv : ℕ → ℕ} {FT FA : Sr2lnkrexrF} {X wm : ℕ}
    (hsE : sE < K) (hvE : hvf sE = Ee) (hsA : sPA < K) (hvA : hvf sPA = PA) (hT : FT.nk = 2) (hA : FA.nk = 5)
    (hS : ∀ q < m, Ee + (q * 5 + 1) < S)
    (hKp : ∀ q < m, Sr2lnkrtTuKeep PB D A n H K (Ee + (q * 5 + 1)) 1)
    (hμ : ∀ q < m, μ (Ee + (q * 5 + 1)) = vv q) (hvW : ∀ q, (vv q : ℤ) ≤ W) (hMW : (M : ℤ) ≤ W)
    (hM : ∀ q < m, Ee + (q * 5 + 1) + 5 + q + 1 ≤ M)
    (hMl : ∀ q < m, sr2lnkrtEdTtL FT FA Λ t Kc ks (lv q) + PA * vv q + PA + vv q + q + 2 ≤ M)
    (hlX : ∀ q < m, lv q ≤ X) (hwA : ∀ y ∈ FA.wl, y ≤ wm) (hwT : ∀ y ∈ FT.wl, y ≤ wm)
    (hW : ((16 * sr2lnkrtEdStM (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) Kc Λ.G t FA.wl.length
      FT.wl.length wm (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod X : ℕ) : ℤ) ≤ W) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off (fun q => [xv q, κv q, bv q, lv q, dw q, k1 q])
      fun ν q _ _ env => Sr2lnkrexG W S PB D ν (sr2lnkrtTuAsNU8ClB K sE sPA FT FA Λ) env
        (sr2lnkrtEdTtL FT FA Λ t Kc ks (lv q) + PA * vv q) (sr2lnkrtTuAsNU8ClT t Λ Kc FT FA wm X ks) := by
  have hHq := Fm.toPfQ6 (m := m) (dv := dv) (off := off) hnB xv κv bv lv dw k1
    (Pr := fun ν _ _ _ env => Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) (fun ν τ ρ f env hτ A => A.H)
  intro ν hh hk q hq ρ hρ f hf xs hxs
  have hH0 := hHq ν hh hk q hq ρ hρ f hf xs hxs
  have hxs0 := hxs
  have hl := hxs.1
  have hhv := hxs.2.2.2.1
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have hMq := hMl q hq
  have g1 := sr2lnkrtTuTlEw_G (S := S) (A := A) (n := n) (ex := [xv q, κv q, bv q, lv q, dw q, k1 q]) hxs0 hsE hvE
    (hS q hq) (hKp q hq) hk (hμ q hq) (hvW q) hMW (hM q hq)
  have hlen : (xs ++ [xv q, κv q, bv q, lv q, dw q, k1 q]).length = 13 + K := by simp [hl]; omega
  have hHa := hH0.app [vv q]
  have hlen' : (xs ++ [xv q, κv q, bv q, lv q, dw q, k1 q] ++ [vv q]).length = 14 + K := by
    rw [List.length_append, hlen]; simp; omega
  have hlam : (xs ++ [xv q, κv q, bv q, lv q, dw q, k1 q] ++ [vv q]).getD (10 + K) 0 = lv q := by
    rw [sr2lnkrexm_getD_left [vv q] (show 10 + K < (xs ++ [xv q, κv q, bv q, lv q, dw q, k1 q]).length by omega)]
    have := sr2lnkrexm_getD_app xs [xv q, κv q, bv q, lv q, dw q, k1 q] 3
    rw [hl] at this; simpa [show 7 + K + 3 = 10 + K by omega] using this
  have hPA : (xs ++ [xv q, κv q, bv q, lv q, dw q, k1 q] ++ [vv q]).getD (3 + sPA) 0 = PA := by
    rw [sr2lnkrexm_getD_left [vv q] (show 3 + sPA < (xs ++ [xv q, κv q, bv q, lv q, dw q, k1 q]).length by omega),
      sr2lnkrexm_getD_left [xv q, κv q, bv q, lv q, dw q, k1 q] (show 3 + sPA < xs.length by omega), hhv sPA hsA, hvA]
  have hvv : (xs ++ [xv q, κv q, bv q, lv q, dw q, k1 q] ++ [vv q]).getD (13 + K) 0 = vv q := by
    have := sr2lnkrexm_getD_app (xs ++ [xv q, κv q, bv q, lv q, dw q, k1 q]) [vv q] 0
    rw [hlen] at this; simpa using this
  have gl := Sr2lnkrexG.sr2lnkrtEdTt_lam (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hT hA hHa hlen'
    (by omega) hlam (hlX q hq) hwA hwT hW
  have gP : Sr2lnkrexG W S PB D ν (.v (3 + sPA)) (xs ++ [xv q, κv q, bv q, lv q, dw q, k1 q] ++ [vv q]) PA 15 :=
    Sr2lnkrexG.vat (by omega) hPA (hWn PA (by omega))
  have gv : Sr2lnkrexG W S PB D ν (.v (13 + K)) (xs ++ [xv q, κv q, bv q, lv q, dw q, k1 q] ++ [vv q]) (vv q) 15 :=
    Sr2lnkrexG.vat (by omega) hvv (hvW q)
  have gm := Sr2lnkrexG.mul gP gv (hWn _ (by omega))
  have ga := Sr2lnkrexG.add gl gm (hWn _ (by omega))
  have := Sr2lnkrexG.lett g1 ga
  unfold sr2lnkrtTuAsNU8ClB
  exact this.mono (by unfold sr2lnkrtTuAsNU8ClT; omega)

set_option maxHeartbeats 8000000 in
/-- **ECL row rule** (`hb` of `sr2lnkrtTuAsNU3_ed`, body `NU8ClB`). `hV`: the table value is `TtL (lv) + PA * v'`. -/
theorem sr2lnkrtTuAsNU8_hb_ecl {μ0 : ℕ → ℤ} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb) (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    {A offA nE : ℕ} {te : ℕ → ℕ} {w : ℕ → ℕ → ℕ} {Xv Kv Bv Lv K1v Vec : ℕ → ℕ} {done : List Sr2lnkrtTuChATab}
    {FT FA : Sr2lnkrexrF} {X wm : ℕ}
    (hAr : B0 + sr2lnkrtTuLayK ≤ A ∧ A + nE ≤ E) (hnEZ : nE ≤ Zb)
    (S : Sr2lnkrtTuAsNU3Src PB B0 E μ0 h nE w) (hwb : ∀ q < nE, w q 1 ≤ Zb)
    (hT : FT.nk = 2) (hA : FA.nk = 5)
    (hMl : ∀ q < nE, sr2lnkrtEdTtL FT FA Λ h.t h.Kc ks (Lv (te q)) + h.PA * w q 1 + h.PA + w q 1 + q + 2 ≤ lim.space + 4000 * Zb)
    (hlX : ∀ q < nE, Lv (te q) ≤ X) (hwA : ∀ y ∈ FA.wl, y ≤ wm) (hwT : ∀ y ∈ FT.wl, y ≤ wm)
    (hW : ((16 * sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t FA.wl.length
      FT.wl.length wm (FA.bs Λ h.t h.Kc ks).prod (FT.bs Λ h.t h.Kc ks).prod X : ℕ) : ℤ) ≤ lim.word)
    (hV : ∀ q < nE, Vec q = sr2lnkrtEdTtL FT FA Λ h.t h.Kc ks (Lv (te q)) + h.PA * w q 1) :
    ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D A nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA nE 1) μ nE 1 (fun c => c)
        (fun q => [Xv (te q), Kv (te q), Bv (te q), Lv (te q), h.DWE + q * h.nW, K1v (te q)])
        fun ν q ρ f env => Sr2lnkrexG lim.word lim.space PB D ν
          (sr2lnkrtTuAsNU8ClB sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlPA FT FA Λ) env (Vec q)
          (sr2lnkrtTuAsNU8ClT h.t Λ h.Kc FT FA wm X ks) := by
  intro μ hx hh
  obtain ⟨r1, r2, r3, r4, r5⟩ := sr2lnkrtTuAsNU3_reads G hAr hnEZ hx S (k := 1) le_rfl (by norm_num) hwb
  have hHA : B0 ≤ A ∧ A + nE ≤ E := ⟨by omega, hAr.2⟩
  have hHH : B0 ≤ B0 ∧ B0 + sr2lnkrtTuLayK ≤ E := ⟨le_rfl, G.hKE⟩
  have Fm := C.frame hx hHA hHH offA nE 1
  have := sr2lnkrtTuAsNU8_cl_hb (m := nE) (dv := 1) (Ee := h.EDGE) (PA := h.PA) (M := lim.space + 4000 * Zb)
    (sE := sr2lnkrtTuSlEDGE) (sPA := sr2lnkrtTuSlPA) (hvf := sr2lnkrtTuHvf h offA nE 1) (μ := μ) (off := fun c => c)
    (xv := fun q => Xv (te q)) (κv := fun q => Kv (te q)) (bv := fun q => Bv (te q)) (lv := fun q => Lv (te q))
    (dw := fun q => h.DWE + q * h.nW) (k1 := fun q => K1v (te q)) (vv := fun q => if q < nE then w q 1 else 0)
    (X := X) (wm := wm) Fm C.hnB (by decide) rfl (by decide) rfl hT hA r1 r2 r3 r4 G.hW r5
    (fun q hq => by simpa [hq] using hMl q hq) hlX hwA hwT hW
  exact sr2lnkrtTuAsNU3_pfq_val (fun q hq => by simp [hq, hV q hq]) this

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
# Nested kind RAM, wTups tail: EGL with long-division digits (`ModSr2LayNestedKindRamTuAsTW3`)

Prefix `sr2lnkrtTuAsTW`. Agent TW2. `NxIn`/`TlEg_hb` with `sr2lnkrexeEncL` (binary long division digit) instead of `sr2lnkrexeEnc`:
the per-edge EGL time is `sr2lnkrexeTEL`, i.e. `200 + n (tv + TR + TS + LdT V (2^wm) + 450)` (logarithmic in `PA`), NOT `30 PA`.
Extra per-value word hypothesis `hW16 : 16 * (PA + 2^wm + 2) <= W` where `PA = (FA.bs Λ t Kc ks).prod`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

/-- The individual index (long-division encoding). -/
def sr2lnkrtTuAsTWInE (FT FA : Sr2lnkrexrF) (HY : List ℕ) (Λ : Sr2lnkrexrL) (ℓ la : ℕ) :
    Sr2lnkrexE :=
  sr2lnkrexeEncL FT Λ ℓ (sr2lnkrtTuNxIvE FA HY Λ ℓ la)

/-- Its time. -/
def sr2lnkrtTuAsTWInT (nT nA lA lT wm X PA lH : ℕ) : ℕ :=
  sr2lnkrexeTEL nT lT wm PA (sr2lnkrtTuNxIvT nT X PA nA lA wm lH)

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **The individual index of `a`**, flat form (see `sr2lnkrtTuNx_in_eq`). -/
theorem sr2lnkrtTuAsTW_in {FT FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {HY : List ℕ} (hT : FT.nk = 2)
    (hA : FA.nk = 5) {env : List ℕ} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks)
    {ℓ la a X wm : ℕ} (hℓ : env.length = ℓ) (hla : la < ℓ) (va : env.getD la 0 = a)
    (haX : a ≤ X) (hwA : ∀ y ∈ FA.wl, y ≤ wm) (hwT : ∀ y ∈ FT.wl, y ≤ wm)
    (hwY : ∀ y ∈ HY, y ≤ wm)
    (hW16 : ((16 * ((FA.bs Λ t Kc ks).prod + 2 ^ wm + 2) : ℕ) : ℤ) ≤ W)
    (hW : ((16 * (sr2lnkrtEdStM (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) Kc Λ.G t FA.wl.length
      FT.wl.length wm (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod X + HY.length) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrtTuAsTWInE FT FA HY Λ ℓ la) env
      (sr2itEncS (FT.bs Λ t Kc ks) fun i =>
        incSplitDigit (FA.bs Λ t Kc ks) a (i / 2 * 5 + i % 2) %
          2 ^ HY.getD (i / 2 / Kc % Λ.G * 2 + i % 2) 0 % (FT.bs Λ t Kc ks).getD i 1)
      (sr2lnkrtTuAsTWInT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FT.wl.length wm X
        (FA.bs Λ t Kc ks).prod HY.length) := by
  obtain ⟨nkT, wlT⟩ := FT
  obtain ⟨nkA, wlA⟩ := FA
  obtain rfl : nkT = 2 := hT
  obtain rfl : nkA = 5 := hA
  dsimp only at hW hwA hwT ⊢
  have hWn : ∀ y : ℕ, y ≤ 16 * (sr2lnkrtEdStM (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) Kc Λ.G t
      wlA.length wlT.length wm (Sr2lnkrexrF.bs ⟨5, wlA⟩ Λ t Kc ks).prod
      (Sr2lnkrexrF.bs ⟨2, wlT⟩ Λ t Kc ks).prod X + HY.length) →
      (y : ℤ) ≤ W := fun y hy => le_trans (by exact_mod_cast hy) hW
  have oneA := sr2lnkrexe_bs_one (F := ⟨5, wlA⟩) (Λ := Λ) t Kc ks
  have hp1 : 1 ≤ 2 ^ wm := Nat.one_le_two_pow
  have hK0 : 1 ≤ Kc := H.Kc0
  have hv : ∀ i < t * Λ.G * Kc * 2,
      Sr2lnkrexG W S PB D ν (sr2lnkrtTuNxIvE ⟨5, wlA⟩ HY Λ ℓ la)
        (env ++ [i]) (incSplitDigit (Sr2lnkrexrF.bs ⟨5, wlA⟩ Λ t Kc ks) a (i / 2 * 5 + i % 2) %
          2 ^ HY.getD (i / 2 / Kc % Λ.G * 2 + i % 2) 0)
        (sr2lnkrtTuNxIvT (t * Λ.G * Kc * 2) X (Sr2lnkrexrF.bs ⟨5, wlA⟩ Λ t Kc ks).prod
          (t * Λ.G * Kc * 5) wlA.length wm HY.length) := fun i hi => by
    have hG : 1 ≤ Λ.G := Nat.pos_of_ne_zero fun h => by simp [h] at hi
    have l1 : (env ++ [i]).length = ℓ + 1 := by simp [hℓ]
    have gx := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [i]) (k := la)
      (by omega) (by rw [sr2lnkrexm_getD_left _ (by omega), va])
      (hWn a (by unfold sr2lnkrtEdStM; omega))
    have gi := sr2lnkrtEdSt_i25 (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := env ++ [i] ++ [a]) (ℓ := ℓ + 2) (l := ℓ) (i := i) (by simp [hℓ]) (by omega)
      (by rw [sr2lnkrexm_getD_left _ (by simp; omega)]; exact sr2lnkrexr_getD_last _ _ _ hℓ.symm)
      (hWn _ (by unfold sr2lnkrtEdStM; omega))
    have hd := rDigL (F := ⟨5, wlA⟩) (X := X) (H.app [i]) l1 gx gi haX (by dsimp only; omega)
      hwA (hWn _ (by dsimp only; unfold sr2lnkrtEdStM; omega))
    dsimp only at hd
    set d := incSplitDigit (Sr2lnkrexrF.bs ⟨5, wlA⟩ Λ t Kc ks) a (i / 2 * 5 + i % 2) with hdd
    have hdle : d ≤ (Sr2lnkrexrF.bs ⟨5, wlA⟩ Λ t Kc ks).prod := sr2lnkretx_dig_le oneA a _
    have HH := (H.app [i]).app [d]
    have hwlt : wm < 2 ^ wm := Nat.lt_two_pow_self
    have he := sr2lnkrtEdSt_he (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (Λ := Λ) (HY := HY)
      (env := env ++ [i] ++ [d]) (ℓ := ℓ + 2) (l := ℓ) (i := i) (Kc := Kc) (by simp [hℓ])
      (by omega)
      (by rw [sr2lnkrexm_getD_left _ (by simp; omega)]; exact sr2lnkrexr_getD_last _ _ _ hℓ.symm)
      (by have := H.lK; omega) HH.vK hK0 hG
      (fun y hy => hWn y (by have := hwY y hy; unfold sr2lnkrtEdStM sr2lnkrexrB; omega))
      (hWn _ (by omega)) (hWn _ (by unfold sr2lnkrtEdStM sr2lnkrexrB; omega))
    set e := HY.getD (i / 2 / Kc % Λ.G * 2 + i % 2) 0 with hee
    have hew : e ≤ wm := sr2lnkrtEdSt_getD_le hwY _
    have h2e : 2 ^ e ≤ 2 ^ wm := Nat.pow_le_pow_right (by norm_num) hew
    have gp := pow2 he (hWn _ (by unfold sr2lnkrtEdStM sr2lnkrexrB; omega))
    have gq := lmd l1 hd gp Nat.one_le_two_pow (hWn _ (by
      unfold sr2lnkrtEdStM sr2lnkrexrB; omega))
    have m1 := sr2lnkrexm_ldT_mono hdle h2e
    exact gq.mono (by unfold sr2lnkrtTuNxIvT; omega)
  have hvV : ∀ i < t * Λ.G * Kc * 2,
      incSplitDigit (Sr2lnkrexrF.bs ⟨5, wlA⟩ Λ t Kc ks) a (i / 2 * 5 + i % 2) %
          2 ^ HY.getD (i / 2 / Kc % Λ.G * 2 + i % 2) 0 ≤
        (Sr2lnkrexrF.bs ⟨5, wlA⟩ Λ t Kc ks).prod :=
    fun i _ => le_trans (Nat.mod_le _ _) (sr2lnkretx_dig_le oneA a _)
  exact rEncL (F := ⟨2, wlT⟩) (Λ := Λ) H hℓ hv hvV hwT (hWn _ (by
    dsimp only; unfold sr2lnkrtEdStM; omega)) hW16



end Sr2lnkrexG

open Finset

/-- The EGL body: `lett a` then `b = 0 ? 0 : ind(a)` (levels `9 + K` = `b`, `13 + K` = `a`, environment length `14 + K`). -/
def sr2lnkrtTuAsTWEgB (K sE : ℕ) (FT FA : Sr2lnkrexrF) (HY : List ℕ) (Λ : Sr2lnkrexrL) : Sr2lnkrexE :=
  .lett (sr2lnkrtTuTlEw K sE 4)
    (.eq (.v (9 + K)) (.c 0) (.c 0) (sr2lnkrtTuAsTWInE FT FA HY Λ (14 + K) (13 + K)))


set_option maxHeartbeats 4000000 in
/-- **The EGL rule**: value `b = 0 ? 0 : ind(a)` with `b` the third prefix slot. -/
theorem sr2lnkrtTuAsTWEg_hb {W : ℤ} {S PB D A n H K m dv E M sE : ℕ} {hvf : ℕ → ℕ} {μ : ℕ → ℤ}
    {off : ℕ → ℕ} {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ} {FR nT nF nB Dm : ℕ} {dg : ℕ → ℕ}
    {sP st sK sFR snT snF snB : ℕ}
    (Fm : Sr2lnkrtTuFrame Λ W S PB D A n H K hvf μ P t Kc ks FR nT nF nB Dm dg
      sP st sK sFR snT snF snB) (hnB : nB = t * Λ.G * Kc)
    {xv κv bv lv dw k1 aq : ℕ → ℕ} {FT FA : Sr2lnkrexrF} {HY : List ℕ} {X wm : ℕ}
    (hsE : sE < K) (hvE : hvf sE = E) (hT : FT.nk = 2) (hA : FA.nk = 5)
    (hS : ∀ q < m, E + (q * 5 + 4) < S)
    (hKp : ∀ q < m, Sr2lnkrtTuKeep PB D A n H K (E + (q * 5 + 4)) 1)
    (hμ : ∀ q < m, μ (E + (q * 5 + 4)) = aq q) (haW : ∀ q, (aq q : ℤ) ≤ W) (hMW : (M : ℤ) ≤ W)
    (hM : ∀ q < m, E + (q * 5 + 4) + 5 + q + 1 ≤ M)
    (haX : ∀ q < m, aq q ≤ X) (hwA : ∀ y ∈ FA.wl, y ≤ wm) (hwT : ∀ y ∈ FT.wl, y ≤ wm)
    (hwY : ∀ y ∈ HY, y ≤ wm)
    (hW16 : ((16 * ((FA.bs Λ t Kc ks).prod + 2 ^ wm + 2) : ℕ) : ℤ) ≤ W)
    (hW : ((16 * (sr2lnkrtEdStM (t * Λ.G * Kc * 5) (t * Λ.G * Kc * 2) Kc Λ.G t FA.wl.length
      FT.wl.length wm (FA.bs Λ t Kc ks).prod (FT.bs Λ t Kc ks).prod X + HY.length) : ℕ) : ℤ) ≤ W)
    (hb1 : ∀ q, (bv q : ℤ) ≤ W) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off (fun q => [xv q, κv q, bv q, lv q, dw q, k1 q])
      fun ν q _ _ env => Sr2lnkrexG W S PB D ν (sr2lnkrtTuAsTWEgB K sE FT FA HY Λ) env
        (if bv q = 0 then 0 else sr2lnkrtTuTlInV FT FA HY Λ t Kc ks (aq q))
        (sr2lnkrtTuAsTWInT (t * Λ.G * Kc * 2) (t * Λ.G * Kc * 5) FA.wl.length FT.wl.length wm X
          (FA.bs Λ t Kc ks).prod HY.length + 400) := by
  have hHq := Fm.toPfQ6 (m := m) (dv := dv) (off := off) hnB xv κv bv lv dw k1
    (Pr := fun ν _ _ _ env => Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) (fun ν τ ρ f env hτ A => A.H)
  intro ν hh hk q hq ρ hρ f hf xs hxs
  have hH0 := hHq ν hh hk q hq ρ hρ f hf xs hxs
  have hxs0 := hxs
  have hl := hxs.1
  have hhv := hxs.2.2.2.1
  have g1 := sr2lnkrtTuTlEw_G (S := S) (A := A) (n := n) (ex := [xv q, κv q, bv q, lv q, dw q, k1 q]) hxs0 hsE hvE
    (hS q hq) (hKp q hq) hk (hμ q hq) (haW q) hMW (hM q hq)
  have hlen : (xs ++ [xv q, κv q, bv q, lv q, dw q, k1 q]).length = 13 + K := by simp [hl]; omega
  have hHa := hH0.app [aq q]
  have hlen' : (xs ++ [xv q, κv q, bv q, lv q, dw q, k1 q] ++ [aq q]).length = 14 + K := by rw [List.length_append, hlen]; simp; omega
  have hva : (xs ++ [xv q, κv q, bv q, lv q, dw q, k1 q] ++ [aq q]).getD (13 + K) 0 = aq q := by
    have := sr2lnkrexm_getD_app (xs ++ [xv q, κv q, bv q, lv q, dw q, k1 q]) [aq q] 0
    rw [hlen] at this; simpa using this
  have hvb : (xs ++ [xv q, κv q, bv q, lv q, dw q, k1 q] ++ [aq q]).getD (9 + K) 0 = bv q := by
    rw [sr2lnkrexm_getD_left [aq q] (show 9 + K < (xs ++ [xv q, κv q, bv q, lv q, dw q, k1 q]).length by omega)]
    have := sr2lnkrexm_getD_app xs [xv q, κv q, bv q, lv q, dw q, k1 q] 2
    rw [hl] at this; simpa [show 7 + K + 2 = 9 + K by omega] using this
  have gin := Sr2lnkrexG.sr2lnkrtTuAsTW_in (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hT hA hHa
    hlen' (by omega) hva (haX q hq) hwA hwT hwY hW16 hW
  have gb : Sr2lnkrexG W S PB D ν (.v (9 + K))
      (xs ++ [xv q, κv q, bv q, lv q, dw q, k1 q] ++ [aq q]) (bv q) 15 :=
    Sr2lnkrexG.vat (by omega) hvb (hb1 q)
  have g0 : Sr2lnkrexG W S PB D ν (.c 0)
      (xs ++ [xv q, κv q, bv q, lv q, dw q, k1 q] ++ [aq q]) 0 10 :=
    Sr2lnkrexG.c (by have := hW; push_cast at this ⊢; nlinarith [Nat.zero_le (HY.length)])
  have ge := Sr2lnkrexG.eq gb g0 (vp := 0) (vq := sr2lnkrtTuTlInV FT FA HY Λ t Kc ks (aq q))
    (fun _ => g0) (fun _ => by exact gin)
  have := Sr2lnkrexG.lett g1 ge
  unfold sr2lnkrtTuAsTWEgB
  exact this.mono (by omega)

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
# Nested kind RAM, wTups package: the edge row rules EGL, ERW, ENM (`ModSr2LayNestedKindRamTuAsNU3d`)

Prefix `sr2lnkrtTuAsNU3`. Agent NU3. `sr2lnkrtTuAsNU3_hb_egl` (from `sr2lnkrtTuAsTWEg_hb`, body `sr2lnkrtTuAsTWEgB`),
`_hb_erw` (`sr2lnkrtTuTlEr_hb`, body `TlErB`), `_hb_enm` (`sr2lnkrtTuTlEn_hb`, body `TlEnB`): the `hb` argument of `sr2lnkrtTuAsNU3_ed`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {lim : Limits} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {d PB D B0 E Zb : ℕ}

set_option maxHeartbeats 8000000 in
/-- **EGL row rule.** `hV`: table value is `b = 0 ? 0 : ind(a)` (bridge `sr2lnkrtTuTlEg_eq`, `b = Bv (te q)` by `sr2lnkrtTuAsNU1_bv`, `a = w q 4`). -/
theorem sr2lnkrtTuAsNU3_hb_egl {μ0 : ℕ → ℤ} {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb) (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    {A offA nE : ℕ} {te : ℕ → ℕ} {w : ℕ → ℕ → ℕ} {Xv Kv Bv Lv K1v Veg : ℕ → ℕ} {done : List Sr2lnkrtTuChATab}
    {FT FA : Sr2lnkrexrF} {HY : List ℕ} {X wm : ℕ}
    (hAr : B0 + sr2lnkrtTuLayK ≤ A ∧ A + nE ≤ E) (hnEZ : nE ≤ Zb)
    (S : Sr2lnkrtTuAsNU3Src PB B0 E μ0 h nE w) (hwb : ∀ q < nE, w q 4 ≤ Zb) (hte : ∀ q, te q < h.nT)
    (hBb : ∀ τ < h.nT, Bv τ ≤ Zb)
    (hT : FT.nk = 2) (hA : FA.nk = 5) (haX : ∀ q < nE, w q 4 ≤ X) (hwA : ∀ y ∈ FA.wl, y ≤ wm)
    (hwT : ∀ y ∈ FT.wl, y ≤ wm) (hwY : ∀ y ∈ HY, y ≤ wm)
    (hW16 : ((16 * ((FA.bs Λ h.t h.Kc ks).prod + 2 ^ wm + 2) : ℕ) : ℤ) ≤ lim.word)
    (hW : ((16 * (sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t FA.wl.length
      FT.wl.length wm (FA.bs Λ h.t h.Kc ks).prod (FT.bs Λ h.t h.Kc ks).prod X + HY.length) : ℕ) : ℤ) ≤ lim.word)
    (hV : ∀ q < nE, Veg q = if Bv (te q) = 0 then 0 else sr2lnkrtTuTlInV FT FA HY Λ h.t h.Kc ks (w q 4)) :
    ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D A nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA nE 1) μ nE 1 (fun c => c)
        (fun q => [Xv (te q), Kv (te q), Bv (te q), Lv (te q), h.DWE + q * h.nW, K1v (te q)])
        fun ν q ρ f env => Sr2lnkrexG lim.word lim.space PB D ν
          (sr2lnkrtTuAsTWEgB sr2lnkrtTuLayK sr2lnkrtTuSlEDGE FT FA HY Λ) env (Veg q)
          (sr2lnkrtTuAsTWInT (h.t * Λ.G * h.Kc * 2) (h.t * Λ.G * h.Kc * 5) FA.wl.length FT.wl.length wm X
            (FA.bs Λ h.t h.Kc ks).prod HY.length + 400) := by
  intro μ hx hh
  obtain ⟨r1, r2, r3, r4, r5⟩ := sr2lnkrtTuAsNU3_reads G hAr hnEZ hx S (k := 4) (by norm_num) (by norm_num) hwb
  have hHA : B0 ≤ A ∧ A + nE ≤ E := ⟨by omega, hAr.2⟩
  have hHH : B0 ≤ B0 ∧ B0 + sr2lnkrtTuLayK ≤ E := ⟨le_rfl, G.hKE⟩
  have Fm := C.frame hx hHA hHH offA nE 1
  have := sr2lnkrtTuAsTWEg_hb (m := nE) (dv := 1) (E := h.EDGE) (M := lim.space + 4000 * Zb)
    (sE := sr2lnkrtTuSlEDGE) (off := fun c => c) (aq := fun q => if q < nE then w q 4 else 0)
    (xv := fun q => Xv (te q)) (κv := fun q => Kv (te q)) (bv := fun q => Bv (te q)) (lv := fun q => Lv (te q))
    (dw := fun q => h.DWE + q * h.nW) (k1 := fun q => K1v (te q)) (X := X) (wm := wm) Fm C.hnB (by decide) rfl hT hA
    r1 r2 r3 r4 G.hW r5 (fun q hq => by simpa [hq] using haX q hq) hwA hwT hwY hW16 hW
    (fun q => by have := hBb _ (hte q); exact G.le (by omega))
  exact sr2lnkrtTuAsNU3_pfq_val (fun q hq => by simp [hq, hV q hq]) this

set_option maxHeartbeats 8000000 in
/-- **ERW row rule** (`TlEr_hb`). Mask rules `hRS hF` (`Fq_rsB`, donor bit `AsQT_dbQ`) and slot facts are passed through. -/
theorem sr2lnkrtTuAsNU3_hb_erw {μ0 : ℕ → ℤ} (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb)
    {A offA nE : ℕ} {te : ℕ → ℕ} {w : ℕ → ℕ → ℕ} {Xv Kv Bv Lv K1v Ver : ℕ → ℕ} {done : List Sr2lnkrtTuChATab}
    {N PV Cb X Y sPV sN tS tF : ℕ} {eS eF : ℕ → ℕ → Sr2lnkrexE} {rs fb : ℕ → ℕ → Bool}
    (hAr : B0 + sr2lnkrtTuLayK ≤ A ∧ A + nE ≤ E) (hnEZ : nE ≤ Zb)
    (S : Sr2lnkrtTuAsNU3Src PB B0 E μ0 h nE w) (hwb : ∀ q < nE, w q 1 ≤ Zb)
    (hsN : sN < sr2lnkrtTuLayK) (hvN : sr2lnkrtTuHvf h offA nE 1 sN = N)
    (hsP : sPV < sr2lnkrtTuLayK) (hvP : sr2lnkrtTuHvf h offA nE 1 sPV = PV)
    (hRS : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D A nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA nE 1) μ nE 1 (fun c => c)
        (fun q => [Xv (te q), Kv (te q), Bv (te q), Lv (te q), h.DWE + q * h.nW, K1v (te q)])
        fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eS env N (fun p => if rs q p then 1 else 0) tS)
    (hF : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D A nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA nE 1) μ nE 1 (fun c => c)
        (fun q => [Xv (te q), Kv (te q), Bv (te q), Lv (te q), h.DWE + q * h.nW, K1v (te q)])
        fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eF env N (fun p => if fb q p then 1 else 0) tF)
    (hCb : ∀ q < nE, ((Finset.range N).filter fun p => rs q p).card ≤ Cb) (hX : ∀ q < nE, w q 1 ≤ X)
    (hP1 : 1 ≤ PV) (hY : PV ≤ Y) (hW : (sr2lnkrtTuNxErB N Cb X Y : ℤ) ≤ lim.word) (hNW : (N : ℤ) ≤ lim.word)
    (hV : ∀ q < nE, Ver q = sr2lnkrtTuNxErV N (rs q) (fb q) (w q 1) PV) :
    ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D A nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA nE 1) μ nE 1 (fun c => c)
        (fun q => [Xv (te q), Kv (te q), Bv (te q), Lv (te q), h.DWE + q * h.nW, K1v (te q)])
        fun ν q ρ f env => Sr2lnkrexG lim.word lim.space PB D ν
          (sr2lnkrtTuTlErB sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sPV sN eS eF) env (Ver q)
          (sr2lnkrtTuNxErT N tS tF Cb X Y + 405) := by
  intro μ hx hh
  obtain ⟨r1, r2, r3, r4, r5⟩ := sr2lnkrtTuAsNU3_reads G hAr hnEZ hx S (k := 1) le_rfl (by norm_num) hwb
  have := sr2lnkrtTuTlEr_hb (m := nE) (dv := 1) (E := h.EDGE) (M := lim.space + 4000 * Zb)
    (sE := sr2lnkrtTuSlEDGE) (off := fun c => c) (vv := fun q => if q < nE then w q 1 else 0)
    (pf := fun q => [Xv (te q), Kv (te q), Bv (te q), Lv (te q), h.DWE + q * h.nW, K1v (te q)])
    (rs := rs) (fb := fb) (eS := eS) (eF := eF) hsN hvN (fun q => rfl) (by decide) rfl hsP hvP
    r1 r2 r3 r4 G.hW r5 (hRS μ hx hh) (hF μ hx hh) hCb (fun q hq => by simpa [hq] using hX q hq) hP1 hY hW hNW
  exact sr2lnkrtTuAsNU3_pfq_val (fun q hq => by simp [hq, hV q hq]) this

set_option maxHeartbeats 8000000 in
/-- **ENM row rule** (`TlEn_hb`). `a1 q` is the pool word `POOL[j]` (`hPool`: from `hpool0`, see `sr2lnkrtTuAsNU3_sr`). -/
theorem sr2lnkrtTuAsNU3_hb_enm {μ0 : ℕ → ℤ} (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb)
    {A offA nE : ℕ} {te : ℕ → ℕ} {w : ℕ → ℕ → ℕ} {Xv Kv Bv Lv K1v Ven a1 : ℕ → ℕ} {done : List Sr2lnkrtTuChATab}
    {N nP nJ PA nPv Cb X Y sPOOL sPA snPv sN snP snJ tS tF : ℕ} {eS eF : ℕ → ℕ → Sr2lnkrexE} {rs fb : ℕ → ℕ → Bool}
    (hAr : B0 + sr2lnkrtTuLayK ≤ A ∧ A + nE ≤ E) (hnEZ : nE ≤ Zb)
    (S : Sr2lnkrtTuAsNU3Src PB B0 E μ0 h nE w) (hwb : ∀ q < nE, w q 2 ≤ Zb)
    (hsN' : sN < sr2lnkrtTuLayK) (hvN' : sr2lnkrtTuHvf h offA nE 1 sN = N)
    (hsP' : snP < sr2lnkrtTuLayK) (hvP' : sr2lnkrtTuHvf h offA nE 1 snP = nP)
    (hsJ' : snJ < sr2lnkrtTuLayK) (hvJ' : sr2lnkrtTuHvf h offA nE 1 snJ = nJ)
    (hsO : sPOOL < sr2lnkrtTuLayK) (hvO : sr2lnkrtTuHvf h offA nE 1 sPOOL = h.POOL)
    (hsA : sPA < sr2lnkrtTuLayK) (hvA : sr2lnkrtTuHvf h offA nE 1 sPA = PA)
    (hsN : snPv < sr2lnkrtTuLayK) (hvN : sr2lnkrtTuHvf h offA nE 1 snPv = nPv)
    (hPool : ∀ q < nE, (h.POOL + w q 2 < B0 ∨ E ≤ h.POOL + w q 2) ∧ h.POOL + w q 2 < PB ∧
      μ0 (h.POOL + w q 2) = (a1 q : ℤ)) (ha1b : ∀ q < nE, a1 q ≤ Zb)
    (hRS : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D A nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA nE 1) μ nE 1 (fun c => c)
        (fun q => [Xv (te q), Kv (te q), Bv (te q), Lv (te q), h.DWE + q * h.nW, K1v (te q)])
        fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eS env N (fun p => if rs q p then 1 else 0) tS)
    (hF : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D A nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA nE 1) μ nE 1 (fun c => c)
        (fun q => [Xv (te q), Kv (te q), Bv (te q), Lv (te q), h.DWE + q * h.nW, K1v (te q)])
        fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eF env N (fun p => if fb q p then 1 else 0) tF)
    (hCb : ∀ q < nE, ((Finset.range N).filter fun p => rs q p).card ≤ Cb) (hj : ∀ q < nE, w q 2 ≤ X)
    (hJ : nJ ≤ X) (ha : ∀ q < nE, a1 q ≤ X) (hPv : nPv ≤ X) (hnP1 : 1 ≤ nP) (hnP : nP ≤ Y)
    (hPA1 : 1 ≤ PA) (hPA : PA ≤ Y) (hW : (sr2lnkrtTuNxEnB N Cb X Y : ℤ) ≤ lim.word) (hNW : (N : ℤ) ≤ lim.word)
    (hnPW : (nP : ℤ) ≤ lim.word) (hnJW : (nJ : ℤ) ≤ lim.word)
    (hV : ∀ q < nE, Ven q = sr2lnkrtTuNxEnV N (rs q) (fb q) (w q 2) nP nJ (a1 q) PA nPv) :
    ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ done →
      Sr2lnkrtTuPfQ PB D A nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA nE 1) μ nE 1 (fun c => c)
        (fun q => [Xv (te q), Kv (te q), Bv (te q), Lv (te q), h.DWE + q * h.nW, K1v (te q)])
        fun ν q ρ f env => Sr2lnkrexG lim.word lim.space PB D ν
          (sr2lnkrtTuTlEnB sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sPOOL sPA snPv sN snP snJ eS eF) env (Ven q)
          (sr2lnkrtTuNxEnT N tS tF X Y + 815) := by
  intro μ hx hh
  obtain ⟨r1, r2, r3, r4, r5⟩ := sr2lnkrtTuAsNU3_reads G hAr hnEZ hx S (k := 2) (by norm_num) (by norm_num) hwb
  have hE := G.hEPB
  have hsp := G.hsp
  have hone := G.one
  have := sr2lnkrtTuTlEn_hb (m := nE) (dv := 1) (E := h.EDGE) (M := lim.space + 4000 * Zb)
    (sE := sr2lnkrtTuSlEDGE) (off := fun c => c) (jq := fun q => if q < nE then w q 2 else 0)
    (a1 := fun q => if q < nE then a1 q else 0)
    (pf := fun q => [Xv (te q), Kv (te q), Bv (te q), Lv (te q), h.DWE + q * h.nW, K1v (te q)])
    (rs := rs) (fb := fb) (eS := eS) (eF := eF) (POOL := h.POOL) hsN' hvN' hsP' hvP' hsJ' hvJ' (fun q => rfl)
    (by decide) rfl hsO hvO hsA hvA hsN hvN r1 r2 r3 r4 G.hW r5
    (fun q hq => by simp only [if_pos hq]; have := (hPool q hq).2.1; omega)
    (fun q hq => by simp only [if_pos hq]; exact sr2lnkrtTuAsNU3_keep hE hAr ⟨(hPool q hq).1, (hPool q hq).2.1⟩)
    (fun q hq => by
      simp only [if_pos hq]
      rw [hx _ (Or.inl (hPool q hq).2.1) (hPool q hq).1, (hPool q hq).2.2])
    (fun q => by
      by_cases hq : q < nE
      · simp only [if_pos hq]; exact G.le (by have := ha1b q hq; omega)
      · simp only [if_neg hq]; exact G.le (by omega))
    (fun q hq => by simp only [if_pos hq]; have := (hPool q hq).2.1; omega)
    (hRS μ hx hh) (hF μ hx hh) hCb (fun q hq => by simp only [if_pos hq]; exact hj q hq) hJ
    (fun q hq => by simp only [if_pos hq]; exact ha q hq) hPv hnP1 hnP hPA1 hPA hW hNW hnPW hnJW
  exact sr2lnkrtTuAsNU3_pfq_val (fun q hq => by simp [hq, hV q hq]) this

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
# Nested kind RAM, wTups package: edge-field helpers (`ModSr2LayNestedKindRamTuAsNU8b`)

Prefix `sr2lnkrtTuAsNU8`. Agent NU8.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section Edge

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv) (pIn pOut nP : ℕ)

/-- For an edge `x` of the frame, the lab tuple of `etup x` is the tuple of `x`. -/
theorem sr2lnkrtTuAsNU8_tr {x : Sr2lcEdge numR numJ nPv} (hx : x ∈ sr2lcEdges inst π F) :
    sr2lnktTr Γ t fp (sr2lnktYOf Z t fp) inst π F
      ((sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup x) =
      sr2lnktEdgeT Γ t fp (sr2lnktYOf Z t fp) π x := by
  have hr : sr2lnkrtTuAsTLBRep Z t fp inst π F [x] pIn pOut nP (fun _ => 0)
      ((sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup x) := ⟨x, rfl, hx, rfl⟩
  obtain ⟨y, hy, e⟩ := sr2lnkrtTuAsTLB_tr_eq hr
  have : y = x := by simpa using hy.symm
  subst this
  exact e

/-- The `Cb` column at the edge tuple is the mask bit `b` of the edge. -/
theorem sr2lnkrtTuAsNU8_bq {x : Sr2lcEdge numR numJ nPv} (hx : x ∈ sr2lcEdges inst π F) :
    (if sr2lnkrtTuAsTQbb Z t fp inst π F
      ((sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup x) then 1 else 0 : ℕ) =
    if sr2lnktB Γ (sr2lnktYOf Z t fp) (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val) then 1 else 0 := by
  unfold sr2lnkrtTuAsTQbb
  rw [sr2lnkrtTuAsNU8_tr Z t fp inst π F pIn pOut nP hx]
  rfl

end Edge

section Gen

variable {numR numJ nPv : ℕ} {lim : Limits} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {d PB D B0 E Zb : ℕ}
  {done0 : List Sr2lnkrtTuChATab} {pl : Sr2lnkrtTuTLPl numR numJ nPv}

/-- `hdone` of stage `k` of the first list, from the layout and `done0`. -/
theorem sr2lnkrtTuAsNU8_hdone (hlay : Sr2lnkrtTuTLLay h B0 E pl) (hz : h.nT = z.nT)
    (hd0b : ∀ t ∈ done0, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E)
    (hd0d : ∀ t ∈ done0, ∀ s ∈ sr2lnkrtTuTLSlots h pl, t.1 + t.2.1 ≤ s.1 ∨ s.1 + s.2 ≤ t.1)
    (k : ℕ) (hk : k < (sr2lnkrtTuTLL1 h z B0 pl).length) :
    ∀ t ∈ sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) k done0, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E ∧
      (t.1 + t.2.1 ≤ (sr2lnkrtTuTLL1 h z B0 pl)[k].A ∨ (sr2lnkrtTuTLL1 h z B0 pl)[k].A + (sr2lnkrtTuTLL1 h z B0 pl)[k].n ≤ t.1) := by
  have hsl := sr2lnkrtTuAsTM_slots h z B0 pl hz
  have hpw := sr2lnkrtTuAsTM_pw hlay.1
  have hb := hlay.2
  rw [hsl] at hpw hb
  unfold sr2lnkrtTuAsTMAll at hpw hb
  refine sr2lnkrtTuAsTM_hdone (done0 := done0) (List.pairwise_append.1 hpw).1
    (fun s hs => hb _ (List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩))) (fun t ht => ?_) k hk
  obtain ⟨b1, b2⟩ := hd0b t ht
  refine ⟨b1, b2, fun s hs => ?_⟩
  exact hd0d t ht (sr2lnkrtTuAsTMSl s) (by
    rw [hsl]
    exact List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩))

end Gen

section Lam

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)

/-- `TtL` decodes the tag index of a tag word (here `tag t a`). -/
theorem sr2lnkrtTuAsNU8_lamTag {FT FA : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {tt Kc : ℕ} {ks : ℕ → ℕ} (htt : tt = t)
    (hbA : FA.bs Λ tt Kc ks = sr2lnkrtEdStBA (Γ := Γ) t)
    (hbT : FT.bs Λ tt Kc ks = sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Z.rT) (a : ℕ) :
    sr2lnkrtEdTtL FT FA Λ tt Kc ks (Z.tagIx t (Γ.tag t a)) = Γ.tag t a := by
  subst htt
  rw [sr2lnkrtTuChAMk_lamEq Z tt hbA hbT]
  exact sr2lnkrtTuChAMk_lam_tagIx Z tt (Γ.nkt_tag_tag tt a)

end Lam

section Lv

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv) (pIn pOut nP : ℕ)

/-- The `Cl` column at the edge tuple is the tag index of the donor tag. -/
theorem sr2lnkrtTuAsNU8_lv {lst : List (Sr2lcEdge numR numJ nPv)} {qf : ℕ → ℕ} {x : Sr2lcEdge numR numJ nPv}
    (hx : x ∈ sr2lcEdges inst π F)
    (hrep : sr2lnkrtTuAsTLBRep Z t fp inst π F lst pIn pOut nP qf
      ((sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup x)) :
    sr2lnkrtTuAsTLBLv Z t π lst qf ((sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup x) =
      Z.tagIx t (Γ.tag t (π x.2.1).val) := by
  obtain ⟨y, hy, e⟩ := sr2lnkrtTuAsTLB_tr_eq hrep
  rw [(sr2lnkrtTuAsTLB_lv (Z := Z) (t := t) (fp := fp) (π := π) hy).1]
  rw [sr2lnkrtTuAsNU8_tr Z t fp inst π F pIn pOut nP hx] at e
  rw [← e]
  rfl

end Lv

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
# Nested kind RAM, wTups package: the field `ec` (`ModSr2LayNestedKindRamTuAsNU8c`)

Prefix `sr2lnkrtTuAsNU8`. Agent NU8.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv) {μ0 : ℕ → ℤ} (h : Sr2lnkrtTuHv) (z : Sr2lnkrtTuSz)
  (pIn pOut nP : ℕ) (lst : List (Sr2lcEdge numR numJ nPv)) (qf : ℕ → ℕ)
  (xq : ℕ → Sr2lcEdge numR numJ nPv)
  (lim : Limits) (P : Program) (d PB D B0 E Zb : ℕ) (done0 : List Sr2lnkrtTuChATab)
  (Λ : Sr2lnkrexrL) (ks dg : ℕ → ℕ) (Dm : ℕ)
  (pl : Sr2lnkrtTuTLPl numR numJ nPv)

set_option maxHeartbeats 16000000 in
/-- **The field `ec`.** Ties (rfl at `sr2lnkrtTuAsNU5Pl` by `NU5_ties`): `hte hV hlv hbody htb`; the rest are package hypotheses. -/
theorem sr2lnkrtTuAsNU8_ec_of
    -- ties of the placement
    (hte : pl.ec.te = fun q => (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q))
    (hV : pl.ec.V = fun q => (F.cls ((xq q).1, π (xq q).2.1)).val)
    (hlv : pl.lv = sr2lnkrtTuAsTLBLv Z t π lst qf)
    (hbody : pl.ec.body = sr2lnkrtTuAsNU8ClB sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlPA FT FA Λ)
    (htb : pl.ec.tb = sr2lnkrtTuAsNU8ClT h.t Λ h.Kc FT FA wm X ks)
    -- layout / frame
    (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb) (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    (hlay : Sr2lnkrtTuTLLay h B0 E pl)
    (hd0b : ∀ t ∈ done0, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E)
    (hd0d : ∀ t ∈ done0, ∀ s ∈ sr2lnkrtTuTLSlots h pl, t.1 + t.2.1 ≤ s.1 ∨ s.1 + s.2 ≤ t.1)
    (hPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.ec.p (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuTlEdP sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlCx sr2lnkrtTuSlCk sr2lnkrtTuSlCb
        sr2lnkrtTuSlCl sr2lnkrtTuSlDWE sr2lnkrtTuSlnW sr2lnkrtTuSlCk1 pl.ec.body)))
    (hnEZ : pl.nE ≤ Zb) (hDW : h.DWE + pl.nE * h.nW ≤ lim.space)
    -- the edge table in the start memory
    (S : Sr2lnkrtTuAsNU3Src PB B0 E μ0 h pl.nE w8)
    (hw1 : ∀ q < pl.nE, w8 q 1 = (xq q).1.val) (hw5 : ∀ q < pl.nE, w8 q 5 = (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q))
    (hwb : ∀ q < pl.nE, w8 q 1 ≤ Zb)
    (hxqE : ∀ q < pl.nE, xq q ∈ sr2lcEdges inst π F)
    (hrep : ∀ q < pl.nE, sr2lnkrtTuAsTLBRep Z t fp inst π F lst pIn pOut nP qf
      ((sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q)))
    (hxqT : ∀ q, (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q) < h.nT)
    -- memberships in `done0` and column bounds (SZ9 atoms)
    (mx : (h.Cx, h.nT, pl.xv) ∈ done0) (mk : (h.Ck, h.nT, pl.κv) ∈ done0)
    (mb : (h.Cb, h.nT, sr2lnkrtTuAsTMBbf pl) ∈ done0) (ml : (h.Cl, h.nT, pl.lv) ∈ done0)
    (m1 : (h.Ck1, h.nT, pl.k1) ∈ done0)
    (hXb : ∀ τ < h.nT, pl.xv τ ≤ Zb) (hKb : ∀ τ < h.nT, pl.κv τ ≤ Zb)
    (hBb : ∀ τ < h.nT, sr2lnkrtTuAsTMBbf pl τ ≤ Zb) (hLb : ∀ τ < h.nT, pl.lv τ ≤ Zb)
    (h1b : ∀ τ < h.nT, pl.k1 τ ≤ Zb)
    -- the decoder
    (hth : h.t = t) (hT : FT.nk = 2) (hA : FA.nk = 5)
    (hbA : FA.bs Λ h.t h.Kc ks = sr2lnkrtEdStBA (Γ := Γ) t)
    (hbT : FT.bs Λ h.t h.Kc ks = sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 Z.rT)
    (hMl : ∀ q < pl.nE, sr2lnkrtEdTtL FT FA Λ h.t h.Kc ks (pl.lv (pl.ec.te q)) + h.PA * w8 q 1 + h.PA + w8 q 1 + q + 2 ≤ lim.space + 4000 * Zb)
    (hlX : ∀ q < pl.nE, pl.lv (pl.ec.te q) ≤ X) (hwA : ∀ y ∈ FA.wl, y ≤ wm) (hwT : ∀ y ∈ FT.wl, y ≤ wm)
    (hW : ((16 * sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t FA.wl.length
      FT.wl.length wm (FA.bs Λ h.t h.Kc ks).prod (FT.bs Λ h.t h.Kc ks).prod X : ℕ) : ℤ) ≤ lim.word)
    (hPA : h.PA = Γ.PA t)
    (hcls : ∀ x : Sr2lcEdge numR numJ nPv, (F.cls (x.1, π x.2.1)).val = Γ.tag t (π x.2.1).val + Γ.PA t * x.1.val) :
    Sr2lnkrtTuTLEd lim P h PB D B0 E Zb μ0 pl.ec.p pl.ec.A pl.psID.A pl.nE pl.ec.body pl.ec.V pl.ec.tb pl.ec.te
      (fun q => pl.xv (pl.ec.te q)) (fun q => pl.κv (pl.ec.te q)) (fun q => sr2lnkrtTuAsTMBbf pl (pl.ec.te q))
      (fun q => pl.lv (pl.ec.te q)) (fun q => pl.k1 (pl.ec.te q))
      (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 23 done0) := by
  have hd := sr2lnkrtTuAsNU8_hdone hlay G.hnTz hd0b hd0d 23 (by simp [sr2lnkrtTuTLL1])
  have hAr : B0 + sr2lnkrtTuLayK ≤ pl.ec.A ∧ pl.ec.A + pl.nE ≤ E :=
    hlay.2 (pl.ec.A, pl.nE) (by simp [sr2lnkrtTuTLSlots])
  refine sr2lnkrtTuAsNU3_ed G hPr hAr hnEZ hDW S ?_ ?_ hd
    (sr2lnkrtTuAsTM_memDone0 mx) (sr2lnkrtTuAsTM_memDone0 mk) (sr2lnkrtTuAsTM_memDone0 mb)
    (sr2lnkrtTuAsTM_memDone0 ml) (sr2lnkrtTuAsTM_memDone0 m1) hXb hKb hBb hLb h1b ?_
  · intro q; rw [hte]; exact hxqT q
  · intro q hq; rw [hte, hw5 q hq]
  · intro μ hx hh
    rw [hbody, htb]
    refine sr2lnkrtTuAsNU8_hb_ecl (Vec := pl.ec.V) (te := pl.ec.te) (Xv := pl.xv) (Kv := pl.κv)
      (Bv := sr2lnkrtTuAsTMBbf pl) (Lv := pl.lv) (K1v := pl.k1) G C hAr hnEZ S hwb hT hA hMl hlX hwA hwT hW ?_ μ hx hh
    intro q hq
    have hx' := hxqE q hq
    have e1 : pl.lv (pl.ec.te q) = Z.tagIx t (Γ.tag t (π (xq q).2.1).val) := by
      rw [hte, hlv]; exact sr2lnkrtTuAsNU8_lv Z t fp inst π F pIn pOut nP hx' (hrep q hq)
    rw [hV]; beta_reduce
    rw [e1, sr2lnkrtTuAsNU8_lamTag Z t hth hbA hbT, hw1 q hq, hPA, hcls]

set_option maxHeartbeats 16000000 in
/-- **The field `eg`.** Ties (rfl at `sr2lnkrtTuAsNU5Pl`): `hte hV hbb hbody htb`. Package: the edge table `S`, `hw4 hw5`, the decoder/geometry facts
`hKc hG hFT hFA hHY`, word bounds `hW16 hW`, column bounds. -/
theorem sr2lnkrtTuAsNU8_eg_of {HY : List ℕ}
    (hte : pl.eg.te = fun q => (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q))
    (hV : pl.eg.V = fun q => (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).eg (xq q))
    (hbb : pl.bb = sr2lnkrtTuAsTQbb Z t fp inst π F)
    (hbody : pl.eg.body = sr2lnkrtTuAsTWEgB sr2lnkrtTuLayK sr2lnkrtTuSlEDGE FT FA HY Λ)
    (htb : pl.eg.tb = sr2lnkrtTuAsTWInT (h.t * Λ.G * h.Kc * 2) (h.t * Λ.G * h.Kc * 5) FA.wl.length FT.wl.length wm X
      (FA.bs Λ h.t h.Kc ks).prod HY.length + 400)
    (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb) (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    (hlay : Sr2lnkrtTuTLLay h B0 E pl)
    (hd0b : ∀ t ∈ done0, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E)
    (hd0d : ∀ t ∈ done0, ∀ s ∈ sr2lnkrtTuTLSlots h pl, t.1 + t.2.1 ≤ s.1 ∨ s.1 + s.2 ≤ t.1)
    (hPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.eg.p (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuTlEdP sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlCx sr2lnkrtTuSlCk sr2lnkrtTuSlCb
        sr2lnkrtTuSlCl sr2lnkrtTuSlDWE sr2lnkrtTuSlnW sr2lnkrtTuSlCk1 pl.eg.body)))
    (hnEZ : pl.nE ≤ Zb) (hDW : h.DWE + pl.nE * h.nW ≤ lim.space)
    (S : Sr2lnkrtTuAsNU3Src PB B0 E μ0 h pl.nE w8)
    (hw4 : ∀ q < pl.nE, w8 q 4 = (xq q).2.2.2.val)
    (hw5 : ∀ q < pl.nE, w8 q 5 = (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q))
    (hwb : ∀ q < pl.nE, w8 q 4 ≤ Zb)
    (hxqE : ∀ q < pl.nE, xq q ∈ sr2lcEdges inst π F)
    (hxqT : ∀ q, (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q) < h.nT)
    (mx : (h.Cx, h.nT, pl.xv) ∈ done0) (mk : (h.Ck, h.nT, pl.κv) ∈ done0)
    (mb : (h.Cb, h.nT, sr2lnkrtTuAsTMBbf pl) ∈ done0) (ml : (h.Cl, h.nT, pl.lv) ∈ done0)
    (m1 : (h.Ck1, h.nT, pl.k1) ∈ done0)
    (hXb : ∀ τ < h.nT, pl.xv τ ≤ Zb) (hKb : ∀ τ < h.nT, pl.κv τ ≤ Zb)
    (hBb : ∀ τ < h.nT, sr2lnkrtTuAsTMBbf pl τ ≤ Zb) (hLb : ∀ τ < h.nT, pl.lv τ ≤ Zb)
    (h1b : ∀ τ < h.nT, pl.k1 τ ≤ Zb)
    (hth : h.t = t) (hKc : h.Kc = Γ.Kc) (hG : Λ.G = sr2lnklG ent)
    (hFT : FT.bs Λ t h.Kc ks = sr2lnklBs t (sr2lnklG ent) Γ.Kc 2 (sr2lnktRI Z))
    (hFA : FA.bs Λ t h.Kc ks = sr2lnkrtEdStBA (Γ := Γ) t)
    (hHY : ∀ i, HY.getD (i / 2 / Γ.Kc % sr2lnklG ent * 2 + i % 2) 0 =
      if i % 2 = 0 then Z.hi (i / 2 / Γ.Kc % sr2lnklG ent) else Z.yi (i / 2 / Γ.Kc % sr2lnklG ent))
    (hT : FT.nk = 2) (hA : FA.nk = 5) (haX : ∀ q < pl.nE, w8 q 4 ≤ X) (hwA : ∀ y ∈ FA.wl, y ≤ wm)
    (hwT : ∀ y ∈ FT.wl, y ≤ wm) (hwY : ∀ y ∈ HY, y ≤ wm)
    (hW16 : ((16 * ((FA.bs Λ h.t h.Kc ks).prod + 2 ^ wm + 2) : ℕ) : ℤ) ≤ lim.word)
    (hW : ((16 * (sr2lnkrtEdStM (h.t * Λ.G * h.Kc * 5) (h.t * Λ.G * h.Kc * 2) h.Kc Λ.G h.t FA.wl.length
      FT.wl.length wm (FA.bs Λ h.t h.Kc ks).prod (FT.bs Λ h.t h.Kc ks).prod X + HY.length) : ℕ) : ℤ) ≤ lim.word) :
    Sr2lnkrtTuTLEd lim P h PB D B0 E Zb μ0 pl.eg.p pl.eg.A pl.psID.A pl.nE pl.eg.body pl.eg.V pl.eg.tb pl.eg.te
      (fun q => pl.xv (pl.eg.te q)) (fun q => pl.κv (pl.eg.te q)) (fun q => sr2lnkrtTuAsTMBbf pl (pl.eg.te q))
      (fun q => pl.lv (pl.eg.te q)) (fun q => pl.k1 (pl.eg.te q))
      (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 20 done0) := by
  have hd := sr2lnkrtTuAsNU8_hdone hlay G.hnTz hd0b hd0d 20 (by simp [sr2lnkrtTuTLL1])
  have hAr : B0 + sr2lnkrtTuLayK ≤ pl.eg.A ∧ pl.eg.A + pl.nE ≤ E :=
    hlay.2 (pl.eg.A, pl.nE) (by simp [sr2lnkrtTuTLSlots])
  refine sr2lnkrtTuAsNU3_ed G hPr hAr hnEZ hDW S ?_ ?_ hd
    (sr2lnkrtTuAsTM_memDone0 mx) (sr2lnkrtTuAsTM_memDone0 mk) (sr2lnkrtTuAsTM_memDone0 mb)
    (sr2lnkrtTuAsTM_memDone0 ml) (sr2lnkrtTuAsTM_memDone0 m1) hXb hKb hBb hLb h1b ?_
  · intro q; rw [hte]; exact hxqT q
  · intro q hq; rw [hte, hw5 q hq]
  · intro μ hx hh
    rw [hbody, htb]
    refine sr2lnkrtTuAsNU3_hb_egl (Veg := pl.eg.V) (te := pl.eg.te) (Xv := pl.xv) (Kv := pl.κv)
      (Bv := sr2lnkrtTuAsTMBbf pl) (Lv := pl.lv) (K1v := pl.k1) G C hAr hnEZ S hwb (fun q => hxqT q |>.trans_le' (by rw [hte])) hBb hT hA haX hwA hwT hwY hW16 hW ?_ μ hx hh
    intro q hq
    have hx' := hxqE q hq
    have hb : sr2lnkrtTuAsTMBbf pl (pl.eg.te q) = if sr2lnktB Γ (sr2lnktYOf Z t fp) (Γ.tag t (π (xq q).2.1).val)
        (Γ.tag t (xq q).2.2.2.val) then 1 else 0 := by
      rw [hte]; simp only [sr2lnkrtTuAsTMBbf, hbb]
      exact sr2lnkrtTuAsNU8_bq Z t fp inst π F pIn pOut nP hx'
    have := sr2lnkrtTuTlEg_eq Z t fp inst π F pIn pOut nP (xq q) FT FA HY Λ h.Kc ks hKc hG hFT hFA hHY hb (hw4 q hq)
    rw [hV, hth]
    exact this.symm

set_option maxHeartbeats 16000000 in
/-- **The field `er`.** Ties (rfl): `hte hV hbody htb`. Package: `S`, `hw1 hw5`, mask rules `hRS hF` (`Fq_rsB`, `AsQT_dbQ`) and mask facts `hSm hfm`,
slot facts `hsN hvN hsP hvP`, bounds `hCb hX hP1 hY hW hNW`. -/
theorem sr2lnkrtTuAsNU8_er_of {N8 PV8 Cb8 Y8 sPV8 sN8 tS8 tF8 : ℕ} {eS8 eF8 : ℕ → ℕ → Sr2lnkrexE} {rs8 fb8 : ℕ → ℕ → Bool}
    (hte : pl.er.te = fun q => (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q))
    (hV : pl.er.V = fun q => (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).erow (xq q))
    (hbody : pl.er.body = sr2lnkrtTuTlErB sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sPV8 sN8 eS8 eF8)
    (htb : pl.er.tb = sr2lnkrtTuNxErT N8 tS8 tF8 Cb8 X Y8 + 405)
    (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb)
    (hlay : Sr2lnkrtTuTLLay h B0 E pl)
    (hd0b : ∀ t ∈ done0, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E)
    (hd0d : ∀ t ∈ done0, ∀ s ∈ sr2lnkrtTuTLSlots h pl, t.1 + t.2.1 ≤ s.1 ∨ s.1 + s.2 ≤ t.1)
    (hnEZ : pl.nE ≤ Zb) (hDW : h.DWE + pl.nE * h.nW ≤ lim.space)
    (S : Sr2lnkrtTuAsNU3Src PB B0 E μ0 h pl.nE w8)
    (hw5 : ∀ q < pl.nE, w8 q 5 = (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q))
    (hxqT : ∀ q, (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q) < h.nT)
    (mx : (h.Cx, h.nT, pl.xv) ∈ done0) (mk : (h.Ck, h.nT, pl.κv) ∈ done0)
    (mb : (h.Cb, h.nT, sr2lnkrtTuAsTMBbf pl) ∈ done0) (ml : (h.Cl, h.nT, pl.lv) ∈ done0)
    (m1 : (h.Ck1, h.nT, pl.k1) ∈ done0)
    (hXb : ∀ τ < h.nT, pl.xv τ ≤ Zb) (hKb : ∀ τ < h.nT, pl.κv τ ≤ Zb)
    (hBb : ∀ τ < h.nT, sr2lnkrtTuAsTMBbf pl τ ≤ Zb) (hLb : ∀ τ < h.nT, pl.lv τ ≤ Zb)
    (h1b : ∀ τ < h.nT, pl.k1 τ ≤ Zb)
    (hPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.er.p (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuTlEdP sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlCx sr2lnkrtTuSlCk sr2lnkrtTuSlCb
        sr2lnkrtTuSlCl sr2lnkrtTuSlDWE sr2lnkrtTuSlnW sr2lnkrtTuSlCk1 pl.er.body)))
    (hw1 : ∀ q < pl.nE, w8 q 1 = (xq q).1.val) (hwb : ∀ q < pl.nE, w8 q 1 ≤ Zb)
    (hsN : sN8 < sr2lnkrtTuLayK) (hvN : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 sN8 = N8)
    (hsP : sPV8 < sr2lnkrtTuLayK) (hvP : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 sPV8 = PV8)
    (hRS : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 21 done0) →
      Sr2lnkrtTuPfQ PB D pl.er.A pl.nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h pl.psID.A pl.nE 1) μ pl.nE 1 (fun c => c)
        (fun q => [pl.xv (pl.er.te q), pl.κv (pl.er.te q), sr2lnkrtTuAsTMBbf pl (pl.er.te q), pl.lv (pl.er.te q), h.DWE + q * h.nW, pl.k1 (pl.er.te q)])
        fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eS8 env N8 (fun p => if rs8 q p then 1 else 0) tS8)
    (hF : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 21 done0) →
      Sr2lnkrtTuPfQ PB D pl.er.A pl.nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h pl.psID.A pl.nE 1) μ pl.nE 1 (fun c => c)
        (fun q => [pl.xv (pl.er.te q), pl.κv (pl.er.te q), sr2lnkrtTuAsTMBbf pl (pl.er.te q), pl.lv (pl.er.te q), h.DWE + q * h.nW, pl.k1 (pl.er.te q)])
        fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eF8 env N8 (fun p => if fb8 q p then 1 else 0) tF8)
    (hCb : ∀ q < pl.nE, ((Finset.range N8).filter fun p => rs8 q p).card ≤ Cb8) (hX : ∀ q < pl.nE, w8 q 1 ≤ X)
    (hP1 : 1 ≤ PV8) (hY : PV8 ≤ Y8) (hW : (sr2lnkrtTuNxErB N8 Cb8 X Y8 : ℤ) ≤ lim.word) (hNW : (N8 : ℤ) ≤ lim.word)
    (hPV : PV8 = Γ.PV t)
    (hSm : ∀ q < pl.nE, ∀ p, p ∈ sr2lnktRS Γ t fp (sr2lnktYOf Z t fp)
      (sr2lnktB Γ (sr2lnktYOf Z t fp) (Γ.tag t (π (xq q).2.1).val) (Γ.tag t (xq q).2.2.2.val))
      (Γ.tag t (π (xq q).2.1).val) (sr2lnktK Γ (sr2lnktYOf Z t fp) (Γ.tag t (π (xq q).2.1).val) (Γ.tag t (xq q).2.2.2.val)) ↔
        p < N8 ∧ rs8 q p = true)
    (hfm : ∀ q < pl.nE, ∀ p < N8, fb8 q p = Γ.nktBit fp t (xq q).1.val (π (xq q).2.1).val p) :
    Sr2lnkrtTuTLEd lim P h PB D B0 E Zb μ0 pl.er.p pl.er.A pl.psID.A pl.nE pl.er.body pl.er.V pl.er.tb pl.er.te
      (fun q => pl.xv (pl.er.te q)) (fun q => pl.κv (pl.er.te q)) (fun q => sr2lnkrtTuAsTMBbf pl (pl.er.te q))
      (fun q => pl.lv (pl.er.te q)) (fun q => pl.k1 (pl.er.te q))
      (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 21 done0) := by
  have hd := sr2lnkrtTuAsNU8_hdone hlay G.hnTz hd0b hd0d 21 (by simp [sr2lnkrtTuTLL1])
  have hAr : B0 + sr2lnkrtTuLayK ≤ pl.er.A ∧ pl.er.A + pl.nE ≤ E :=
    hlay.2 (pl.er.A, pl.nE) (by simp [sr2lnkrtTuTLSlots])
  refine sr2lnkrtTuAsNU3_ed G hPr hAr hnEZ hDW S ?_ ?_ hd
    (sr2lnkrtTuAsTM_memDone0 mx) (sr2lnkrtTuAsTM_memDone0 mk) (sr2lnkrtTuAsTM_memDone0 mb)
    (sr2lnkrtTuAsTM_memDone0 ml) (sr2lnkrtTuAsTM_memDone0 m1) hXb hKb hBb hLb h1b ?_
  · intro q; rw [hte]; exact hxqT q
  · intro q hq; rw [hte, hw5 q hq]
  · intro μ hx hh
    rw [hbody, htb]
    refine sr2lnkrtTuAsNU3_hb_erw (Ver := pl.er.V) (te := pl.er.te) (Xv := pl.xv) (Kv := pl.κv)
      (Bv := sr2lnkrtTuAsTMBbf pl) (Lv := pl.lv) (K1v := pl.k1) G hAr hnEZ S hwb hsN hvN hsP hvP hRS hF hCb hX hP1 hY hW hNW ?_ μ hx hh
    intro q hq
    have := sr2lnkrtTuTlEr_eq t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP (xq q) (hSm q hq) (hfm q hq)
    rw [hV]; beta_reduce
    rw [← this, hw1 q hq, hPV]

set_option maxHeartbeats 16000000 in
/-- **The field `en`.** Ties (rfl): `hte hV hbody htb`. Package: `S`, `hw2 hw5`, pool word `hPool ha1b ha1`, mask rules `hRS hF`, mask facts `hSm hfm`, bounds. -/
theorem sr2lnkrtTuAsNU8_en_of {N8 nP8 nJ8 PA8 nPv8 Cb8 Y8 sPOOL8 sPA8 snPv8 sN8 snP8 snJ8 tS8 tF8 : ℕ}
    {eS8 eF8 : ℕ → ℕ → Sr2lnkrexE} {rs8 fb8 : ℕ → ℕ → Bool} {a18 : ℕ → ℕ}
    (hte : pl.en.te = fun q => (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q))
    (hV : pl.en.V = fun q => (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).ename (xq q))
    (hbody : pl.en.body = sr2lnkrtTuTlEnB sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sPOOL8 sPA8 snPv8 sN8 snP8 snJ8 eS8 eF8)
    (htb : pl.en.tb = sr2lnkrtTuNxEnT N8 tS8 tF8 X Y8 + 815)
    (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb)
    (hlay : Sr2lnkrtTuTLLay h B0 E pl)
    (hd0b : ∀ t ∈ done0, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E)
    (hd0d : ∀ t ∈ done0, ∀ s ∈ sr2lnkrtTuTLSlots h pl, t.1 + t.2.1 ≤ s.1 ∨ s.1 + s.2 ≤ t.1)
    (hnEZ : pl.nE ≤ Zb) (hDW : h.DWE + pl.nE * h.nW ≤ lim.space)
    (S : Sr2lnkrtTuAsNU3Src PB B0 E μ0 h pl.nE w8)
    (hw5 : ∀ q < pl.nE, w8 q 5 = (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q))
    (hxqT : ∀ q, (sr2lnktLab Γ t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP).etup (xq q) < h.nT)
    (mx : (h.Cx, h.nT, pl.xv) ∈ done0) (mk : (h.Ck, h.nT, pl.κv) ∈ done0)
    (mb : (h.Cb, h.nT, sr2lnkrtTuAsTMBbf pl) ∈ done0) (ml : (h.Cl, h.nT, pl.lv) ∈ done0)
    (m1 : (h.Ck1, h.nT, pl.k1) ∈ done0)
    (hXb : ∀ τ < h.nT, pl.xv τ ≤ Zb) (hKb : ∀ τ < h.nT, pl.κv τ ≤ Zb)
    (hBb : ∀ τ < h.nT, sr2lnkrtTuAsTMBbf pl τ ≤ Zb) (hLb : ∀ τ < h.nT, pl.lv τ ≤ Zb)
    (h1b : ∀ τ < h.nT, pl.k1 τ ≤ Zb)
    (hPr : sr2lnkrtTuAsG2Pr P D sr2lnkrtTuLayK pl.en.p (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuTlEdP sr2lnkrtTuLayK sr2lnkrtTuSlEDGE sr2lnkrtTuSlCx sr2lnkrtTuSlCk sr2lnkrtTuSlCb
        sr2lnkrtTuSlCl sr2lnkrtTuSlDWE sr2lnkrtTuSlnW sr2lnkrtTuSlCk1 pl.en.body)))
    (hw2 : ∀ q < pl.nE, w8 q 2 = (xq q).2.1.val) (hwb : ∀ q < pl.nE, w8 q 2 ≤ Zb)
    (hsN' : sN8 < sr2lnkrtTuLayK) (hvN' : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 sN8 = N8)
    (hsP' : snP8 < sr2lnkrtTuLayK) (hvP' : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 snP8 = nP8)
    (hsJ' : snJ8 < sr2lnkrtTuLayK) (hvJ' : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 snJ8 = nJ8)
    (hsO : sPOOL8 < sr2lnkrtTuLayK) (hvO : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 sPOOL8 = h.POOL)
    (hsA : sPA8 < sr2lnkrtTuLayK) (hvA : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 sPA8 = PA8)
    (hsN : snPv8 < sr2lnkrtTuLayK) (hvN : sr2lnkrtTuHvf h pl.psID.A pl.nE 1 snPv8 = nPv8)
    (hPool : ∀ q < pl.nE, (h.POOL + w8 q 2 < B0 ∨ E ≤ h.POOL + w8 q 2) ∧ h.POOL + w8 q 2 < PB ∧
      μ0 (h.POOL + w8 q 2) = (a18 q : ℤ)) (ha1b : ∀ q < pl.nE, a18 q ≤ Zb)
    (hRS : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 22 done0) →
      Sr2lnkrtTuPfQ PB D pl.en.A pl.nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h pl.psID.A pl.nE 1) μ pl.nE 1 (fun c => c)
        (fun q => [pl.xv (pl.en.te q), pl.κv (pl.en.te q), sr2lnkrtTuAsTMBbf pl (pl.en.te q), pl.lv (pl.en.te q), h.DWE + q * h.nW, pl.k1 (pl.en.te q)])
        fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eS8 env N8 (fun p => if rs8 q p then 1 else 0) tS8)
    (hF : ∀ μ, Sr2lnkrtTuExt PB D B0 E μ0 μ → Sr2lnkrtTuChACHolds μ (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 22 done0) →
      Sr2lnkrtTuPfQ PB D pl.en.A pl.nE B0 sr2lnkrtTuLayK (sr2lnkrtTuHvf h pl.psID.A pl.nE 1) μ pl.nE 1 (fun c => c)
        (fun q => [pl.xv (pl.en.te q), pl.κv (pl.en.te q), sr2lnkrtTuAsTMBbf pl (pl.en.te q), pl.lv (pl.en.te q), h.DWE + q * h.nW, pl.k1 (pl.en.te q)])
        fun ν q _ _ env => Sr2lnkrtTuNxB lim.word lim.space PB D ν eF8 env N8 (fun p => if fb8 q p then 1 else 0) tF8)
    (hCb : ∀ q < pl.nE, ((Finset.range N8).filter fun p => rs8 q p).card ≤ Cb8) (hj : ∀ q < pl.nE, w8 q 2 ≤ X)
    (hJ : nJ8 ≤ X) (ha : ∀ q < pl.nE, a18 q ≤ X) (hPv : nPv8 ≤ X) (hnP1 : 1 ≤ nP8) (hnP : nP8 ≤ Y8)
    (hPA1 : 1 ≤ PA8) (hPA : PA8 ≤ Y8) (hW : (sr2lnkrtTuNxEnB N8 Cb8 X Y8 : ℤ) ≤ lim.word) (hNW : (N8 : ℤ) ≤ lim.word)
    (hnPW : (nP8 : ℤ) ≤ lim.word) (hnJW : (nJ8 : ℤ) ≤ lim.word)
    (hnP8 : nP8 = nP) (hnJ8 : nJ8 = numJ) (hPA8 : PA8 = Γ.PA t) (hnPv8 : nPv8 = nPv)
    (ha1 : ∀ q < pl.nE, a18 q = (π (xq q).2.1).val)
    (hSm : ∀ q < pl.nE, ∀ p, p ∈ sr2lnktNS Γ t fp (sr2lnktYOf Z t fp)
      (sr2lnktB Γ (sr2lnktYOf Z t fp) (Γ.tag t (π (xq q).2.1).val) (Γ.tag t (xq q).2.2.2.val))
      (Γ.tag t (π (xq q).2.1).val) (sr2lnktK Γ (sr2lnktYOf Z t fp) (Γ.tag t (π (xq q).2.1).val) (Γ.tag t (xq q).2.2.2.val)) ↔
        p < N8 ∧ rs8 q p = true)
    (hfm : ∀ q < pl.nE, ∀ p < N8, fb8 q p = Γ.nktBit fp t (xq q).1.val (π (xq q).2.1).val p) :
    Sr2lnkrtTuTLEd lim P h PB D B0 E Zb μ0 pl.en.p pl.en.A pl.psID.A pl.nE pl.en.body pl.en.V pl.en.tb pl.en.te
      (fun q => pl.xv (pl.en.te q)) (fun q => pl.κv (pl.en.te q)) (fun q => sr2lnkrtTuAsTMBbf pl (pl.en.te q))
      (fun q => pl.lv (pl.en.te q)) (fun q => pl.k1 (pl.en.te q))
      (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 22 done0) := by
  have hd := sr2lnkrtTuAsNU8_hdone hlay G.hnTz hd0b hd0d 22 (by simp [sr2lnkrtTuTLL1])
  have hAr : B0 + sr2lnkrtTuLayK ≤ pl.en.A ∧ pl.en.A + pl.nE ≤ E :=
    hlay.2 (pl.en.A, pl.nE) (by simp [sr2lnkrtTuTLSlots])
  refine sr2lnkrtTuAsNU3_ed G hPr hAr hnEZ hDW S ?_ ?_ hd
    (sr2lnkrtTuAsTM_memDone0 mx) (sr2lnkrtTuAsTM_memDone0 mk) (sr2lnkrtTuAsTM_memDone0 mb)
    (sr2lnkrtTuAsTM_memDone0 ml) (sr2lnkrtTuAsTM_memDone0 m1) hXb hKb hBb hLb h1b ?_
  · intro q; rw [hte]; exact hxqT q
  · intro q hq; rw [hte, hw5 q hq]
  · intro μ hx hh
    rw [hbody, htb]
    refine sr2lnkrtTuAsNU3_hb_enm (Ven := pl.en.V) (te := pl.en.te) (Xv := pl.xv) (Kv := pl.κv)
      (Bv := sr2lnkrtTuAsTMBbf pl) (Lv := pl.lv) (K1v := pl.k1) G hAr hnEZ S hwb hsN' hvN' hsP' hvP' hsJ' hvJ' hsO hvO hsA hvA hsN hvN
      hPool ha1b hRS hF hCb hj hJ ha hPv hnP1 hnP hPA1 hPA hW hNW hnPW hnJW ?_ μ hx hh
    intro q hq
    have := sr2lnkrtTuTlEn_eq t fp (sr2lnktYOf Z t fp) inst π F pIn pOut nP (xq q) (hSm q hq) (hfm q hq)
    rw [hV]; beta_reduce
    rw [← this, hw2 q hq, ha1 q hq, hnP8, hnJ8, hPA8, hnPv8]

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
# Nested kind RAM, wTups package: the field `sr` (`ModSr2LayNestedKindRamTuAsNU8d`)

Prefix `sr2lnkrtTuAsNU8`. Agent NU8.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {numR numJ nPv : ℕ} {lim : Limits} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {d PB D B0 E Zb : ℕ}
  {μ0 : ℕ → ℤ} {P : Program} {done0 : List Sr2lnkrtTuChATab} {pl : Sr2lnkrtTuTLPl numR numJ nPv}

set_option maxHeartbeats 16000000 in
/-- **The field `sr`.** Ties (rfl at `sr2lnkrtTuAsNU5Pl`): `hVg hVr hVn hVc hdLe`, `hcr hcj` (`pl.cr τ = lab.cR τ` for `τ < nT`, from `PL1_tabs` + the NU5 clamp).
Package: the Sr program record `hPr`, `hnB` (`16 (8 nE + 10) ≤ Zb`; `pl.Bd = Zb`), `hdW`, `hpool0`, `S/hw`, lab bounds `hbK hbv hbS` (`≤ Zb`), `hxt`, memberships. -/
theorem sr2lnkrtTuAsNU8_sr_of {w : ℕ → ℕ → ℕ}
    (hVg : ∀ q < pl.nE, pl.eg.V q = pl.lab.eg (pl.xq q)) (hVr : ∀ q < pl.nE, pl.er.V q = pl.lab.erow (pl.xq q))
    (hVn : ∀ q < pl.nE, pl.en.V q = pl.lab.ename (pl.xq q))
    (hVc : ∀ q < pl.nE, pl.ec.V q = (pl.F.cls ((pl.xq q).1, pl.π (pl.xq q).2.1)).val)
    (hdLe : pl.hdSrL = sr2lnkrtTuSrHd h.EDGE h.POOL h.DWE h.nW pl.eg.A pl.er.A pl.en.A pl.ec.A pl.CRa pl.CJa pl.sbA numR numJ pl.nP)
    (hcr : ∀ τ < h.nT, pl.cr τ = pl.lab.cR τ) (hcj : ∀ τ < h.nT, pl.cj τ = pl.lab.cJ τ)
    (hBd : pl.Bd = Zb + h.nT * (numR * numJ))
    (hBW : ((lim.space + pl.Bd : ℕ) : ℤ) ≤ lim.word)
    (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb)
    (hlay : Sr2lnkrtTuTLLay h B0 E pl)
    (hd0b : ∀ t ∈ done0, B0 + sr2lnkrtTuLayK ≤ t.1 ∧ t.1 + t.2.1 ≤ E)
    (hd0d : ∀ t ∈ done0, ∀ s ∈ sr2lnkrtTuTLSlots h pl, t.1 + t.2.1 ≤ s.1 ∨ s.1 + s.2 ≤ t.1)
    (hPr : Sr2lnkrtTuTLPrF P D pl.srP sr2lnkrtTuSrE)
    (hHr : B0 ≤ pl.hdSr.A ∧ pl.hdSr.A ≤ E)
    (hnB : 16 * (8 * pl.nE + 10) ≤ pl.Bd)
    (hdW : ∀ a ∈ pl.hdSrL, a ≤ lim.space + Zb)
    (mCR : (pl.CRa, pl.nCR, pl.cr) ∈ done0) (mCJ : (pl.CJa, pl.nCJ, pl.cj) ∈ done0)
    (hnCR : h.nT ≤ pl.nCR) (hnCJ : h.nT ≤ pl.nCJ)
    (hxt : ∀ q < pl.nE, pl.lab.etup (pl.xq q) < h.nT)
    (S : Sr2lnkrtTuAsNU3Src PB B0 E μ0 h pl.nE w)
    (hw : ∀ q < pl.nE, ∀ f < 5, w q (f + 1) =
      ([(pl.xq q).1.val, (pl.xq q).2.1.val, (pl.xq q).2.2.1.val, (pl.xq q).2.2.2.val, pl.lab.etup (pl.xq q)] : List ℕ).getD f 0)
    (hpool0 : ∀ j < numJ, μ0 (h.POOL + j) = (sr2lnkrtTuJiPv pl.π j : ℤ) ∧ h.POOL + j < PB ∧
      (h.POOL + j < B0 ∨ E ≤ h.POOL + j))
    (ha1 : ∀ q < pl.nE, pl.a1q q = sr2lnkrtTuJiPv pl.π (pl.xq q).2.1.val)
    (hbK : ∀ q < pl.nE, sr2lnkrtTuFeK pl.lab (pl.xq q) ≤ pl.Bd ∧ 1 ≤ numJ)
    (hbv : ∀ q < pl.nE, pl.lab.eg (pl.xq q) ≤ pl.Bd ∧ (pl.F.cls ((pl.xq q).1, pl.π (pl.xq q).2.1)).val ≤ pl.Bd ∧
      pl.lab.erow (pl.xq q) ≤ pl.Bd ∧ pl.lab.ename (pl.xq q) ≤ pl.Bd ∧ pl.a1q q ≤ pl.Bd ∧ h.DWE + q * h.nW ≤ lim.space ∧
      pl.lab.cR (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ pl.lab.cJ (pl.lab.etup (pl.xq q)) ≤ pl.Bd ∧ numR ≤ pl.Bd ∧ pl.nP ≤ pl.Bd ∧
      numJ ≤ pl.Bd ∧ nPv ≤ pl.Bd ∧ h.nW ≤ pl.Bd)
    (hbS : ∀ q < pl.nE, sr2lnkrtTuFeSB pl.lab (pl.lab.etup (pl.xq q)) +
      pl.lab.cR (pl.lab.etup (pl.xq q)) * pl.lab.cJ (pl.lab.etup (pl.xq q)) ≤ pl.Bd) :
    Sr2lnkrtTuTLSr lim P pl.lab pl.π pl.F PB D B0 E μ0 pl.srP pl.srA pl.nE pl.hdSr.A h.EDGE h.POOL h.DWE h.nW pl.eg.A
      pl.er.A pl.en.A pl.ec.A pl.CRa pl.CJa pl.sbA pl.nP pl.Bd pl.xq pl.a1q (sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 25 done0) := by
  have hz := G.hnTz
  have hd := sr2lnkrtTuAsNU8_hdone hlay hz hd0b hd0d 25 (by simp [sr2lnkrtTuTLL1])
  have hAr : B0 + sr2lnkrtTuLayK ≤ pl.srA ∧ pl.srA + 8 * pl.nE ≤ E :=
    hlay.2 (pl.srA, 8 * pl.nE) (by simp [sr2lnkrtTuTLSlots])
  have hlt : ∀ i (hi' : i < (sr2lnkrtTuTLL1 h z B0 pl).length), i < 25 → sr2lnkrtTuChACTab (sr2lnkrtTuTLL1 h z B0 pl)[i] ∈
      sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 25 done0 := fun i hi' hi => sr2lnkrtTuAsTM_memIdx hi hi'
  have hb2 : Zb ≤ pl.Bd := by rw [hBd]; omega
  have mSB : (pl.sbA, h.nT + 1, sr2lnkrtTuXpV pl.cr pl.cj) ∈ sr2lnkrtTuTLDn (sr2lnkrtTuTLL1 h z B0 pl) 25 done0 := by
    rw [hz]; exact hlt 9 (by simp [sr2lnkrtTuTLL1]) (by omega)
  refine sr2lnkrtTuAsNU3_sr (hdone := fun t ht => ⟨(hd t ht).2.1, (hd t ht).2.2⟩) G hPr hAr hHr hnB hBW hb2 hdLe hdW
    (hlt 24 (by simp [sr2lnkrtTuTLL1]) (by omega))
    (hlt 20 (by simp [sr2lnkrtTuTLL1]) (by omega)) (hlt 21 (by simp [sr2lnkrtTuTLL1]) (by omega))
    (hlt 22 (by simp [sr2lnkrtTuTLL1]) (by omega)) (hlt 23 (by simp [sr2lnkrtTuTLL1]) (by omega))
    (sr2lnkrtTuAsTM_memDone0 mCR) (sr2lnkrtTuAsTM_memDone0 mCJ) mSB hnCR hnCJ hVg hVr hVn hVc hcr hcj hxt S hw
    hpool0 ha1 hbK hbv hbS

end

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: the sort spec `hER` (`ModSr2LayNestedKindRamTuAsNU4a`)

Prefix `sr2lnkrtTuAsNU4`. Agent NU4.
* `sr2lnkrtTuAsNU4ER lab π F nP xq nE` : the sorted edge list `ER` (insertion sort of `xq 0 .. xq (nE-1)` by the row order); feed it as the `ER`
  argument of `sr2lnkrtTuAsNU1Pl`/`PL1Pl0`.
* `sr2lnkrtTuAsNU4_hER` : `Num.hER` (`h2Q3NSorted (TMRows pl) = pl.ER.map ..`) for any `pl` whose `lab π F nP xq nE ER` are the data above.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {numR numJ nPv : ℕ}

/-- The sorted edge list. -/
def sr2lnkrtTuAsNU4ER (lab : Sr2ltmLab numR numJ nPv) (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (nP : ℕ)
    (xq : ℕ → Sr2lcEdge numR numJ nPv) (nE : ℕ) : List (Sr2lcEdge numR numJ nPv) :=
  List.insertionSort (fun a b => sr2lnkrtTuTlSortRow lab π F nP a ≤ sr2lnkrtTuTlSortRow lab π F nP b)
    ((List.range nE).map xq)

theorem sr2lnkrtTuAsNU4_hER (pl : Sr2lnkrtTuTLPl numR numJ nPv)
    (hER : pl.ER = sr2lnkrtTuAsNU4ER pl.lab pl.π pl.F pl.nP pl.xq pl.nE) :
    APSPResearch.Frontier.h2Q3NSorted (sr2lnkrtTuAsTMRows pl) =
      pl.ER.map fun e => (sr2lnkrtTuEwRow pl.lab pl.π pl.F pl.nP e).map fun v : ℕ => (v : ℤ) := by
  have key := List.map_insertionSort (r := fun a b => sr2lnkrtTuTlSortRow pl.lab pl.π pl.F pl.nP a ≤
      sr2lnkrtTuTlSortRow pl.lab pl.π pl.F pl.nP b) (s := fun a b : List ℤ => a ≤ b)
    (sr2lnkrtTuTlSortRow pl.lab pl.π pl.F pl.nP) ((List.range pl.nE).map pl.xq) (fun a _ b _ => Iff.rfl)
  rw [hER]
  unfold sr2lnkrtTuAsNU4ER
  have e : sr2lnkrtTuAsTMRows pl = ((List.range pl.nE).map pl.xq).map (sr2lnkrtTuTlSortRow pl.lab pl.π pl.F pl.nP) := by
    simp [sr2lnkrtTuAsTMRows, Function.comp_def]
  rw [e, APSPResearch.Frontier.h2Q3NSorted]
  rw [← key]
  rfl

end

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: slot facts of the sort/Et/Gs tail (`ModSr2LayNestedKindRamTuAsNU4b`)

Prefix `sr2lnkrtTuAsNU4`. Agent NU4.
Address facts read off `Sr2lnkrtTuTLLay` (`Chain'` of the 32 slots plus the range): `sr2lnkrtTuAsNU4_lt` (pairwise `i < j`), `_rng` (range of slot `i`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {numR numJ nPv : ℕ} (h : Sr2lnkrtTuHv) (pl : Sr2lnkrtTuTLPl numR numJ nPv)

theorem sr2lnkrtTuAsNU4_slots_len : (sr2lnkrtTuTLSlots h pl).length = 32 := by
  simp [sr2lnkrtTuTLSlots]

variable {h pl} {B0 E : ℕ}

theorem sr2lnkrtTuAsNU4_lt (hl : Sr2lnkrtTuTLLay h B0 E pl) {i j : ℕ} (hij : i < j) (hj : j < 32) :
    ∀ (a b : ℕ × ℕ), (sr2lnkrtTuTLSlots h pl)[i]? = some a → (sr2lnkrtTuTLSlots h pl)[j]? = some b → a.1 + a.2 ≤ b.1 := by
  intro a b ha hb
  have hpw := sr2lnkrtTuAsTM_pw hl.1
  have hlen := sr2lnkrtTuAsNU4_slots_len h pl
  have hi : i < (sr2lnkrtTuTLSlots h pl).length := by omega
  have hj' : j < (sr2lnkrtTuTLSlots h pl).length := by omega
  have := List.pairwise_iff_getElem.1 hpw i j hi hj' hij
  rw [List.getElem?_eq_getElem hi] at ha
  rw [List.getElem?_eq_getElem hj'] at hb
  cases ha; cases hb
  exact this

theorem sr2lnkrtTuAsNU4_rng (hl : Sr2lnkrtTuTLLay h B0 E pl) {a : ℕ × ℕ} {i : ℕ}
    (ha : (sr2lnkrtTuTLSlots h pl)[i]? = some a) : B0 + sr2lnkrtTuLayK ≤ a.1 ∧ a.1 + a.2 ≤ E :=
  hl.2 a (List.mem_of_getElem? ha)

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
# Nested kind RAM, wTups package: the Et / Gs / Rz / headers fields (`ModSr2LayNestedKindRamTuAsNU4c`)

Prefix `sr2lnkrtTuAsNU4`. Agent NU4. Each theorem is a `Sr2lnkrtTuNum` field (`hdEt et hdGs gsSt rz`), proved from the layout `lay` (the
slots of `sr2lnkrtTuTLSlots`), the global bundle `G`, the program fact `Pr` (package hypothesis: the writer's procedure block compiles to
the expected body, `Sr2lnkrtTuTLPrF`) and the numeric bounds `≤ Zb` named below.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {numR numJ nPv : ℕ} {lim : Limits} {P : Program} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {d PB D B0 E Zb : ℕ}
  {pl : Sr2lnkrtTuTLPl numR numJ nPv}

private theorem s25 : (sr2lnkrtTuTLSlots h pl)[25]? = some (pl.srA, 8 * pl.nE) := rfl
private theorem s27 : (sr2lnkrtTuTLSlots h pl)[27]? = some (pl.hdEt.A, 5) := rfl
private theorem s28 : (sr2lnkrtTuTLSlots h pl)[28]? = some (pl.etA, 9 * pl.nE) := rfl
private theorem s29 : (sr2lnkrtTuTLSlots h pl)[29]? = some (pl.hdGs.A, 4) := rfl
private theorem s30 : (sr2lnkrtTuTLSlots h pl)[30]? = some (pl.gsA, pl.nE) := rfl
private theorem s31 : (sr2lnkrtTuTLSlots h pl)[31]? = some (pl.rz.A, pl.nLm * pl.nE + 1) := rfl

/-- **`rz`**. -/
theorem sr2lnkrtTuAsNU4_rz (hl : Sr2lnkrtTuTLLay h B0 E pl)
    (Pr : Sr2lnkrtTuTLPrF P D pl.rz.p (.c 0)) :
    Sr2lnkrtTuTLRz P D B0 E pl.rz.p pl.rz.A (pl.nLm * pl.nE + 1) :=
  ⟨Pr, sr2lnkrtTuAsNU4_rng hl s31⟩




/-- **`gsSt`**. `hrowW` (all sorted-row words `≤ Zb`), `nLm * nE ≤ Zb` (SZ9 `nE_nLm`), `nE ≤ Zb`. -/
theorem sr2lnkrtTuAsNU4_gsSt (hl : Sr2lnkrtTuTLLay h B0 E pl)
    (Pr : Sr2lnkrtTuTLPrF P D pl.gsP sr2lnkrtTuGsStE)
    (hrowW : ∀ q c, ((sr2lnkrtTuAsTLRow (sr2lnkrtTuEwRow pl.lab pl.π pl.F pl.nP) pl.ER q c : ℕ) : ℤ) ≤ lim.word)
    (hnLm : pl.nLm * pl.nE ≤ Zb) (hnZ : pl.nE ≤ Zb) :
    Sr2lnkrtTuTLGsSt lim P (sr2lnkrtTuEwRow pl.lab pl.π pl.F pl.nP) pl.ER D B0 E Zb pl.gsP pl.gsA pl.nE pl.hdGs.A pl.srA pl.nLm := by
  have a29 := sr2lnkrtTuAsNU4_rng hl s29
  have a30 := sr2lnkrtTuAsNU4_rng hl s30
  have l1 := sr2lnkrtTuAsNU4_lt hl (i := 29) (j := 30) (by norm_num) (by norm_num) _ _ s29 s30
  have l2 := sr2lnkrtTuAsNU4_lt hl (i := 25) (j := 30) (by norm_num) (by norm_num) _ _ s25 s30
  simp only at l1 l2 a29 a30
  exact ⟨Pr, a30, ⟨by omega, by omega⟩, Or.inl l1, Or.inl l2, hrowW, hnLm, hnZ⟩

/-- **`et`**. `zR0 zRn`: `R0 = rz.A`, `rz.A + (nLm nE + 1) ≤ E ≤ lim.space`. -/
theorem sr2lnkrtTuAsNU4_et (G : Sr2lnkrtTuTLG lim h z d PB D B0 E Zb) (hl : Sr2lnkrtTuTLLay h B0 E pl)
    (Pr : Sr2lnkrtTuTLPrF P D pl.etP sr2lnkrtTuEtE) (hR0 : pl.R0 = pl.rz.A)
    (hrowW : ∀ q c, ((sr2lnkrtTuAsTLRow (sr2lnkrtTuEwRow pl.lab pl.π pl.F pl.nP) pl.ER q c : ℕ) : ℤ) ≤ lim.word)
    (hLm : pl.nLm ≤ Zb) (hcZ : pl.cZ ≤ Zb) (hDJ : pl.DUMJ ≤ Zb) (hn : 9 * pl.nE ≤ Zb) :
    Sr2lnkrtTuTLEt lim P (sr2lnkrtTuEwRow pl.lab pl.π pl.F pl.nP) pl.ER D B0 E Zb pl.etP pl.etA pl.nE pl.hdEt.A pl.srA
      pl.R0 pl.nLm pl.cZ pl.DUMJ := by
  have a27 := sr2lnkrtTuAsNU4_rng hl s27
  have a28 := sr2lnkrtTuAsNU4_rng hl s28
  have a31 := sr2lnkrtTuAsNU4_rng hl s31
  have l1 := sr2lnkrtTuAsNU4_lt hl (i := 27) (j := 28) (by norm_num) (by norm_num) _ _ s27 s28
  have l2 := sr2lnkrtTuAsNU4_lt hl (i := 25) (j := 28) (by norm_num) (by norm_num) _ _ s25 s28
  simp only at l1 l2 a27 a28 a31
  have hs := G.hsp
  have hE := G.hEPB
  exact ⟨Pr, a28, ⟨by omega, by omega⟩, Or.inl l1, Or.inl l2, hrowW, by rw [hR0]; omega, hLm, by rw [hR0]; omega,
    hcZ, hDJ, hn⟩

/-- **`hrowW`** from the per-edge row words `≤ Zb` for the edges `xq c`, `c < nE`. -/
theorem sr2lnkrtTuAsNU4_hrowW (hER : pl.ER = sr2lnkrtTuAsNU4ER pl.lab pl.π pl.F pl.nP pl.xq pl.nE)
    (hx : ∀ c < pl.nE, ∀ k, (sr2lnkrtTuEwRow pl.lab pl.π pl.F pl.nP (pl.xq c)).getD k 0 ≤ Zb) :
    ∀ q c, sr2lnkrtTuAsTLRow (sr2lnkrtTuEwRow pl.lab pl.π pl.F pl.nP) pl.ER q c ≤ Zb := by
  intro q c
  unfold sr2lnkrtTuAsTLRow
  cases hq : pl.ER[q]? with
  | none => simp
  | some e =>
    have hm : e ∈ pl.ER := List.mem_of_getElem? hq
    rw [hER] at hm
    unfold sr2lnkrtTuAsNU4ER at hm
    have := (List.mem_insertionSort _).1 hm
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 this
    exact hx c' (List.mem_range.1 hc') c

/-- The 8 words of an edge row are `≤ Zb` from the six component bounds (`K = (etup*numR + i)*numJ + j`, the edge group `eg`, the RPB word `≤ nP`,
the slot word `s1`, the class code, and `numR numJ nP ≤ Zb`). -/
theorem sr2lnkrtTuAsNU4_rowB (x : Sr2lcEdge numR numJ nPv) {nP : ℕ} (lab : Sr2ltmLab numR numJ nPv) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv)
    (hK : sr2lnkrtTuFeK lab x ≤ Zb) (hg : lab.eg x ≤ Zb) (hnP : nP ≤ Zb) (hR : numR ≤ Zb) (hJ : numJ ≤ Zb)
    (hs : sr2lnkrtTuEwS1 lab x ≤ Zb) (hc : (F.cls (x.1, π x.2.1)).val ≤ Zb) :
    ∀ k, (sr2lnkrtTuEwRow lab π F nP x).getD k 0 ≤ Zb := by
  have h1 : x.1.val ≤ Zb := by have := x.1.isLt; omega
  have h2 : x.2.1.val ≤ Zb := by have := x.2.1.isLt; omega
  have h3 : x.2.2.1.val ≤ Zb := by have := x.2.2.1.isLt; omega
  have h4 : sr2lnkrtTuEwRv nP x ≤ Zb := by
    unfold sr2lnkrtTuEwRv; split_ifs with hh <;> omega
  intro k
  simp only [sr2lnkrtTuEwRow]
  rcases Nat.lt_or_ge k 8 with hk | hk
  · interval_cases k <;> simpa using by assumption
  · rw [List.getD_eq_default _ _ (by simp; omega)]; omega

end

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: program facts of the sort/Et/Gs blocks (`ModSr2LayNestedKindRamTuAsNU4d`)

Prefix `sr2lnkrtTuAsNU4`. Agent NU4. From the placed block (`P[p+k]? = (AsHBlk nl sh p)[k]?`, the tail location lemma `AsH_loc_tail`) and the libraries
`AsHLib P nl`: `_prF` (`Sr2lnkrtTuTLPrF` of an `f2` block: `et gsSt rz` `.Pr`), `_hpS` (sort), `_gsSc` (the scatter existential).
-/

namespace APSPResearch.Modular.SharedRows

open Light


theorem sr2lnkrtTuAsNU4_hpS {P : Program} {nl p : ℕ}
    (hb : ∀ k < 1, P[p + k]? = (sr2lnkrtTuAsHBlk nl .sort p)[k]?) :
    P[p]? = some APSPResearch.Frontier.h2q3sSortBody := sr2lnkrtTuAsH_at_sort hb

theorem sr2lnkrtTuAsNU4_gsSc {P : Program} {nl p D : ℕ} (hlib : Sr2lnkrtTuAsHLib P nl)
    (hb : ∀ k < 3, P[p + k]? = (sr2lnkrtTuAsHBlk nl (.sv3 sr2lnkrtTuGsAdE sr2lnkrtTuGsRvE) p)[k]?)
    (h1 : 3 + sr2lnkrexDep sr2lnkrtTuGsAdE ≤ D) (h2 : 3 + sr2lnkrexDep sr2lnkrtTuGsRvE ≤ D) :
    ∃ q₁ q₂ iDiv iPow iLog, P[p]? = some (sr2lnkrtTuSvBody q₁ q₂) ∧
    P[q₁]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuGsAdE) ∧
    P[q₂]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuGsRvE) ∧ P[iDiv]? = some srDivNatBody ∧
    P[iPow]? = some paPow2Body ∧ P[iLog]? = some srLog2Body ∧ 3 + sr2lnkrexDep sr2lnkrtTuGsAdE ≤ D ∧
    3 + sr2lnkrexDep sr2lnkrtTuGsRvE ≤ D := by
  obtain ⟨h0, h1', h2'⟩ := sr2lnkrtTuAsH_at_sv3 hb
  obtain ⟨a, b, c⟩ := hlib
  exact ⟨p + 1, p + 2, nl + 1, nl + 2, nl, h0, h1', h2', b, c, a, h1, h2⟩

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
# Nested kind RAM, wTups package: the NU4 fields `hdSr hdEt hdGs et gsSt rz hER` (`ModSr2LayNestedKindRamTuAsNU8e`)

Prefix `sr2lnkrtTuAsNU8`. Agent NU8.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section

variable {numR numJ nPv : ℕ} {lim : Limits} {P : Program} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz} {d PB D B0 E Zb : ℕ}
  {pl : Sr2lnkrtTuTLPl numR numJ nPv}

theorem sr2lnkrtTuAsNU8_HdSrW_ok : ∀ w ∈ sr2lnkrtTuAsTD4bHdSrW, 8 ≤ w ∧ w < sr2lnkrtTuLayK := by
  decide +kernel

/-- **`hdSr`** (NU4 shape). `Pr`: the program fact of the Hd(Sr) block; `hdLe`: the NU1 tie of `hdSrL`. -/
theorem sr2lnkrtTuAsNU8_hdSr_of (hl : Sr2lnkrtTuTLLay h B0 E pl)
    (hdLe : pl.hdSrL = sr2lnkrtTuSrHd h.EDGE h.POOL h.DWE h.nW pl.eg.A pl.er.A pl.en.A pl.ec.A pl.CRa pl.CJa pl.sbA numR numJ pl.nP)
    (Pr : Sr2lnkrtTuTLPrF P D pl.hdSr.p (sr2lnkrtTuAsTD4bHdE 0 sr2lnkrtTuAsTD4bHdSrW)) :
    Sr2lnkrtTuNU4Hd P D B0 E pl.hdSr.p pl.hdSr.A sr2lnkrtTuAsTD4bHdSrW := by
  have hlen : pl.hdSrL.length = 14 := by rw [hdLe]; rfl
  have := sr2lnkrtTuAsNU4_rng' hl (rfl : (sr2lnkrtTuTLSlots h pl)[24]? = some (pl.hdSr.A, pl.hdSrL.length))
  exact ⟨Pr, by rw [hlen] at this; simpa [sr2lnkrtTuAsTD4bHdSrW] using this, sr2lnkrtTuAsNU8_HdSrW_ok⟩

/-- **`hdSrv`**. Header ties (prologue): `h.ex 47..50 = eg/er/en/ec.A`, `h.ex 6 = CRa`, `h.ex 7 = CJa`, `h.ex 9 = sbA`, `h.nR = numR`, `h.ex 15 = numJ`, `h.ex 29 = nP`. -/
theorem sr2lnkrtTuAsNU8_hdSrv_of
    (hdLe : pl.hdSrL = sr2lnkrtTuSrHd h.EDGE h.POOL h.DWE h.nW pl.eg.A pl.er.A pl.en.A pl.ec.A pl.CRa pl.CJa pl.sbA numR numJ pl.nP)
    (e47 : h.ex 47 = pl.eg.A) (e48 : h.ex 48 = pl.er.A) (e49 : h.ex 49 = pl.en.A) (e50 : h.ex 50 = pl.ec.A)
    (e6 : h.ex 6 = pl.CRa) (e7 : h.ex 7 = pl.CJa) (e9 : h.ex 9 = pl.sbA) (enR : h.nR = numR)
    (e15 : h.ex 15 = numJ) (e29 : h.ex 29 = pl.nP) :
    sr2lnkrtTuAsTD4bHdSrW.map (sr2lnkrtTuHvf h 0 0 0) = pl.hdSrL := by
  rw [hdLe]
  have a := fun i (hi : i < 64) => sr2lnkrtTuHvf_ex h 0 0 0 i hi
  simp only [sr2lnkrtTuAsTD4bHdSrW, sr2lnkrtTuAsTD4bW, sr2lnkrtTuSrHd, List.map_cons, List.map_nil]
  rw [a 47 (by norm_num), a 48 (by norm_num), a 49 (by norm_num), a 50 (by norm_num), a 6 (by norm_num),
    a 7 (by norm_num), a 9 (by norm_num), a 15 (by norm_num), a 29 (by norm_num), e47, e48, e49, e50, e6, e7, e9, e15, e29]
  rw [show sr2lnkrtTuHvf h 0 0 0 sr2lnkrtTuSlnR = numR from enR]
  rfl

/-- **`hdEt`, `hdEtv`, `hdGs`, `hdGsv`** (NU4g). -/
theorem sr2lnkrtTuAsNU8_hdEt_of (hl : Sr2lnkrtTuTLLay h B0 E pl)
    (Pr : Sr2lnkrtTuTLPrF P D pl.hdEt.p (sr2lnkrtTuAsTD4bHdE 0 sr2lnkrtTuAsTD4bHdEtW)) :
    Sr2lnkrtTuNU4Hd P D B0 E pl.hdEt.p pl.hdEt.A sr2lnkrtTuAsTD4bHdEtW := sr2lnkrtTuAsNU4_hdEtW hl Pr

theorem sr2lnkrtTuAsNU8_hdGs_of (hl : Sr2lnkrtTuTLLay h B0 E pl)
    (Pr : Sr2lnkrtTuTLPrF P D pl.hdGs.p (sr2lnkrtTuAsTD4bHdE 0 sr2lnkrtTuAsTD4bHdGsW)) :
    Sr2lnkrtTuNU4Hd P D B0 E pl.hdGs.p pl.hdGs.A sr2lnkrtTuAsTD4bHdGsW := sr2lnkrtTuAsNU4_hdGsW hl Pr

theorem sr2lnkrtTuAsNU8_hdEtv_of (e1 : h.ex 51 = pl.srA) (e2 : h.ex 52 = pl.R0) (e3 : h.ex 4 = pl.nLm)
    (e4 : h.ex 21 = pl.cZ) (e5 : h.ex 22 = pl.DUMJ) :
    sr2lnkrtTuAsTD4bHdEtW.map (sr2lnkrtTuHvf h 0 0 0) = sr2lnkrtTuAsTLHdEt pl := by
  have a := fun i (hi : i < 64) => sr2lnkrtTuHvf_ex h 0 0 0 i hi
  simp only [sr2lnkrtTuAsTD4bHdEtW, sr2lnkrtTuAsTD4bW, sr2lnkrtTuAsTLHdEt, List.map_cons, List.map_nil]
  rw [a 51 (by norm_num), a 52 (by norm_num), a 4 (by norm_num), a 21 (by norm_num), a 22 (by norm_num), e1, e2, e3, e4, e5]

theorem sr2lnkrtTuAsNU8_hdGsv_of (e1 : h.ex 51 = pl.srA) (e2 : h.ex 53 = pl.gsA) (e3 : h.ex 4 = pl.nLm)
    (e4 : h.ex 1 = pl.nE) :
    sr2lnkrtTuAsTD4bHdGsW.map (sr2lnkrtTuHvf h 0 0 0) = sr2lnkrtTuAsTLHdGs pl := by
  have a := fun i (hi : i < 64) => sr2lnkrtTuHvf_ex h 0 0 0 i hi
  simp only [sr2lnkrtTuAsTD4bHdGsW, sr2lnkrtTuAsTD4bW, sr2lnkrtTuAsTLHdGs, List.map_cons, List.map_nil]
  rw [a 51 (by norm_num), a 53 (by norm_num), a 4 (by norm_num), a 1 (by norm_num), e1, e2, e3, e4]

/-- **`et`** (NU4c) with the row words from per-edge component bounds. -/
theorem sr2lnkrtTuAsNU8_hrow (hER : pl.ER = sr2lnkrtTuAsNU4ER pl.lab pl.π pl.F pl.nP pl.xq pl.nE)
    (hK : ∀ c < pl.nE, sr2lnkrtTuFeK pl.lab (pl.xq c) ≤ Zb) (hg : ∀ c < pl.nE, pl.lab.eg (pl.xq c) ≤ Zb)
    (hnP : pl.nP ≤ Zb) (hR : numR ≤ Zb) (hJ : numJ ≤ Zb)
    (hs : ∀ c < pl.nE, sr2lnkrtTuEwS1 pl.lab (pl.xq c) ≤ Zb)
    (hc : ∀ c < pl.nE, (pl.F.cls ((pl.xq c).1, pl.π (pl.xq c).2.1)).val ≤ Zb) :
    ∀ q c, sr2lnkrtTuAsTLRow (sr2lnkrtTuEwRow pl.lab pl.π pl.F pl.nP) pl.ER q c ≤ Zb :=
  sr2lnkrtTuAsNU4_hrowW hER fun c hc' k =>
    sr2lnkrtTuAsNU4_rowB (pl.xq c) pl.lab pl.π pl.F (hK c hc') (hg c hc') hnP hR hJ (hs c hc') (hc c hc') k

theorem sr2lnkrtTuAsNU8_hrowL (hER : pl.ER = sr2lnkrtTuAsNU4ER pl.lab pl.π pl.F pl.nP pl.xq pl.nE)
    (hBW : ((lim.space + pl.Bd : ℕ) : ℤ) ≤ lim.word) (hZB : Zb ≤ pl.Bd)
    (hK : ∀ c < pl.nE, sr2lnkrtTuFeK pl.lab (pl.xq c) ≤ pl.Bd) (hg : ∀ c < pl.nE, pl.lab.eg (pl.xq c) ≤ pl.Bd)
    (hnP : pl.nP ≤ Zb) (hR : numR ≤ Zb) (hJ : numJ ≤ Zb)
    (hs : ∀ c < pl.nE, sr2lnkrtTuEwS1 pl.lab (pl.xq c) ≤ Zb)
    (hc : ∀ c < pl.nE, (pl.F.cls ((pl.xq c).1, pl.π (pl.xq c).2.1)).val ≤ pl.Bd) :
    ∀ q c, ((sr2lnkrtTuAsTLRow (sr2lnkrtTuEwRow pl.lab pl.π pl.F pl.nP) pl.ER q c : ℕ) : ℤ) ≤ lim.word := by
  intro q c
  have := sr2lnkrtTuAsNU8_hrow (Zb := pl.Bd) hER hK hg (by omega) (by omega) (by omega)
    (fun c hc' => le_trans (hs c hc') hZB) hc q c
  exact le_trans (by exact_mod_cast (by omega : _ ≤ lim.space + pl.Bd)) hBW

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
# Nested kind RAM, wTups: lab bridges of chain B (`ModSr2LayNestedKindRamTuChBLab`)

Prefix `sr2lnkrtTuChBLab`.
* **`sr2lnkrtTuChBLab_inv`**: `ChBFrInv π nP (s * nPv + a)` is the `find?` form (the hypothesis of `ChBJofSV_eq`).
* **`sr2lnkrtTuChBLab_jof`**: the JOF value (`JofSV (ChBFrInv π nP) nPv (· % SL) dp τ j' 0`) is `(lab.jOf τ j').elim 0 (·+1)`
  for the lab `sr2lnktLab`, given `dp τ j' = sr2lnktDP …` (`hdp`) and `SL = sr2lvgSL numJ nP`.
* **`sr2lnkrtTuChBLab_dp`**: `ChB12Dp = sr2lnktDP` from `sr2lnkrtTuDp_A_eq`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lnkrtTuChBLab_inv {numJ nPv : ℕ} (π : Fin numJ → Fin nPv) (nP s a : ℕ) (ha : a < nPv) :
    sr2lnkrtTuChBFrInv π nP (s * nPv + a) =
      ((List.finRange numJ).find? fun j => decide ((π j).val = a ∧ j.val / nP = s)).elim 0 fun j => j.val + 1 := by
  have h1 : (s * nPv + a) % nPv = a := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  have h2 : (s * nPv + a) / nPv = s := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha]; simp
  unfold sr2lnkrtTuChBFrInv
  rw [h1, h2]

section JofLab

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)

/-- **The JOF value is the lab's `jOf`.** -/
theorem sr2lnkrtTuChBLab_jof {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (pIn pOut nP : ℕ) (dp : ℕ → ℕ → ℕ) (SL : ℕ)
    (hSL : SL = sr2lvgSL numJ nP)
    (hdp : ∀ τ j', dp τ j' = sr2lnktDP Γ t fp Y (sr2lnktTr Γ t fp Y inst π F τ).1
      (sr2lnktTr Γ t fp Y inst π F τ).2.1 (sr2lnktTr Γ t fp Y inst π F τ).2.2.1
      (sr2lnktTr Γ t fp Y inst π F τ).2.2.2 (j' / SL / sr2lnktAO Γ t nPv) (j' / SL % sr2lnktAO Γ t nPv)) (τ j' : ℕ) :
    sr2lnkrtTuJofSV (sr2lnkrtTuChBFrInv π nP) nPv (fun _ ρ => ρ % SL) dp τ j' 0 =
      ((sr2lnktLab Γ t fp Y inst π F pIn pOut nP).jOf τ j').elim 0 fun j => j.val + 1 := by
  rw [sr2lnkrtTuChBJofSV_eq π nP (sr2lnkrtTuChBFrInv π nP) (fun s a ha => sr2lnkrtTuChBLab_inv π nP s a ha)
    (fun _ ρ => ρ % SL) dp τ j' 0]
  subst hSL
  simp only [sr2lnktLab]
  simp only [hdp]

/-- **The VOF value is the lab's `vOf`** (`rv` = the row value, `nR = numR`). -/
theorem sr2lnkrtTuChBLab_vof {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) (pIn pOut nP : ℕ) (τ ρ g rv nR : ℕ)
    (hn : nR = numR) (hrv : rv = sr2lnktRow Γ t fp Y (sr2lnktTr Γ t fp Y inst π F τ).1
      (sr2lnktTr Γ t fp Y inst π F τ).2.1 (sr2lnktTr Γ t fp Y inst π F τ).2.2.1
      (sr2lnktTr Γ t fp Y inst π F τ).2.2.2 ρ g) :
    (if rv < nR then rv + 1 else 0) =
      ((sr2lnktLab Γ t fp Y inst π F pIn pOut nP).vOf τ ρ g).elim 0 fun v => v.val + 1 := by
  subst hrv; rw [hn]
  simp only [sr2lnktLab]
  by_cases h : sr2lnktRow Γ t fp Y (sr2lnktTr Γ t fp Y inst π F τ).1 (sr2lnktTr Γ t fp Y inst π F τ).2.1
      (sr2lnktTr Γ t fp Y inst π F τ).2.2.1 (sr2lnktTr Γ t fp Y inst π F τ).2.2.2 ρ g < numR
  · simp [h]
  · simp [h]

end JofLab

/-- **The RCL value is the lab's `rcl`** (`bC` the clamped mode bit, `mk` the label-table cell, `lamx = Lam[x]`,
`RT` the receiving tag word of the lab, `rv` the row value). -/
theorem sr2lnkrtTuChBLab_rcl (bC mk lamx rv RT PA : ℕ) (b : Bool) (hb : bC = if b then 1 else 0)
    (hRT : (if b then mk else lamx) = RT) :
    bC * mk + (1 - bC) * lamx + PA * rv = RT + PA * rv := by
  cases b <;> simp at hb hRT <;> subst hb <;> simp [← hRT]

section Geo

variable {L : Sr2LaySpec} {nc : ℕ} {hcap : Sr2lnksCaps L (sr2lnkpN L nc) nc} {om : Sr2lnkxOm L nc}
  {η : ℚ} {N : ℕ} {es : List ℕ}

local notation "Γ" => sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om
local notation "Z" => sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om

/-- **The pool-decode value is the lab's donor pool** (`sr2lnktDP` is `nktPool` at the rebuilt bits `f`). -/
theorem sr2lnkrtTuChBLab_dp (t : ℕ) {rad : ℕ} (φ : Fin ((Z).nd t) → Fin rad)
    {FA FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} (hΛ : Λ.G = L.nb)
    (hks : ∀ g < Λ.G, ks g = (Γ).ks g) (hFA : FA.nk = 5)
    (hwA : ∀ g < Λ.G, ∀ q < 5, FA.w g q = (Γ).wA g q)
    (hbsT : FT.bs Λ t (Γ).Kc ks = sr2lnkretxBT (Z) t) {FTl OTl : List ℕ}
    (hFTl : ∀ g < L.nb, FTl.getD g 0 = (Γ).fT g) (hOTl : ∀ g < L.nb, OTl.getD g 0 = (Γ).oT g)
    {h : Sr2lnkrtTuHv} (ht : h.t = t) (hKc : h.Kc = (Γ).Kc) (hnTg : h.nTg = (Z).nTag t)
    (hnF : h.nF = (Z).nFam t) (hnB : h.nB = (Z).nBlk t) (hPA : h.PA = (Γ).PA t)
    {xv κv : ℕ → ℕ} {nd : ℕ → ℕ → ℕ → ℕ → ℕ} {dg : ℕ → ℕ} (hdg : ∀ i, dg i = Sr2lnkdSplit.dig φ i)
    (τ ρ lam : ℕ) (f : ℕ → Bool) (hxv : xv τ = (Z).tagIx t lam) (hκv : κv τ = (Z).famIx t lam)
    (hnd : ∀ s < t, ∀ g < L.nb, ∀ c < (Γ).Kc, ∀ k < 3,
      nd τ (ρ / h.SL / h.AO) ((Z).bIx s g c) k = (Γ).nktRd f s g c k) :
    sr2lnkrtTuChB12Dp Λ FA FT (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) FTl OTl h ks dg xv κv nd τ ρ =
      (Γ).nktPool ((Z).fp t φ) t lam f (ρ / h.SL % h.AO) := by
  unfold sr2lnkrtTuChB12Dp
  rw [ht, hKc, hnTg, hnF, hnB, hPA, hxv, hκv]
  exact sr2lnkrtTuDp_A_eq t φ hΛ hks hFA hwA hbsT hFTl hOTl lam f
    (wd := nd τ (ρ / h.SL / h.AO)) hnd hdg (ρ / h.SL % h.AO)

/-- **The row value is the lab's row** (`b` the tuple's mode; `κ' = if b then famIx a else a`). -/
theorem sr2lnkrtTuChBLab_row (hZ : ∀ g, (Z).hi g ≤ (Γ).tg g ∧ (Z).yi g ≤ (Γ).ch g)
    (t : ℕ) {rad : ℕ} (φ : Fin ((Z).nd t) → Fin rad)
    {FV FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} (hΛ : Λ.G = L.nb)
    (hks : ∀ g < Λ.G, ks g = (Γ).ks g) (hFV : FV.nk = 2)
    (hwV : ∀ g < Λ.G, ∀ q < 2, FV.w g q = (Γ).wV g q)
    (hbsT : FT.bs Λ t (Γ).Kc ks = sr2lnkretxBT (Z) t)
    {h : Sr2lnkrtTuHv} (ht : h.t = t) (hKc : h.Kc = (Γ).Kc) (hnTg : h.nTg = (Z).nTag t)
    (hnF : h.nF = (Z).nFam t) (hnB : h.nB = (Z).nBlk t) (hPV : h.PV = (Γ).PV t)
    {Tab Meta : List ℕ} (hTab : Tab = sr2lnkrfTab L nc om) (hMeta : Meta = sr2lnkrfMeta L nc)
    {mkx xv κv bv : ℕ → ℕ} {wd : ℕ → ℕ → ℕ → ℕ → ℕ} {c2 dg : ℕ → ℕ} (hdg : ∀ i, dg i = Sr2lnkdSplit.dig φ i)
    (τ ρ f : ℕ) (b : Bool) (a l z g : ℕ)
    (hg : b = true → g < (sr2lnktYOf (Z) t ((Z).fp t φ)).nInd)
    (hxg : bv τ * mkx (κv τ * h.nI + f) + (1 - bv τ) * xv τ =
      if b then (Z).tagIx t ((sr2lnktYOf (Z) t ((Z).fp t φ)).mkT ((Z).famIx t a) g) else (Z).tagIx t a)
    (hκ : κv τ = (Z).famIx t a)
    (hc2 : c2 τ = 2 ^ (sr2lnktRS (Γ) t ((Z).fp t φ) (sr2lnktYOf (Z) t ((Z).fp t φ)) b l
        (if b then (Z).famIx t a else a)).card)
    (hwd : ∀ s < t, ∀ g' < L.nb, ∀ c < (Γ).Kc, ∀ k < 3, wd τ ρ ((Z).bIx s g' c) k =
      (Γ).nktRd (sr2lnktF (Γ) t ((Z).fp t φ) (sr2lnktYOf (Z) t ((Z).fp t φ)) b l
        (if b then (Z).famIx t a else a) z ρ 0) s g' c k) :
    sr2lnkrtTuChB7Rv Λ FV FT Tab Meta h ks dg mkx xv κv bv wd c2 τ ρ f =
      sr2lnktRow (Γ) t ((Z).fp t φ) (sr2lnktYOf (Z) t ((Z).fp t φ)) b l
        (if b then (Z).famIx t a else a) z ρ g := by
  have key := sr2lnkrtTuChB_row_eq hZ t φ hΛ hks hFV hwV hbsT b a l z ρ g (if b then (Z).tagIx t ((sr2lnktYOf (Z) t ((Z).fp t φ)).mkT ((Z).famIx t a) g) else (Z).tagIx t a) hg rfl (wd := wd τ ρ) hwd hdg
  unfold sr2lnkrtTuChB7Rv
  rw [ht, hKc, hnTg, hnF, hnB, hPV, hxg, hκ, hTab, hMeta, hc2]
  exact key

end Geo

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
# Nested kind RAM, wTups assembly: the back-end lab bridges, part 1 (`ModSr2LayNestedKindRamTuAsTBI1`)

Prefix `sr2lnkrtTuAsTBI`. Agent TBI.

Goal: discharge the lab-bridge list of `sr2lnkrtTuBeIn_of` (BI5): `hpop hcr hcj hOW hsigLen hSigV hsmall` and `hcols`, at the lab
`sr2lnktLab Γ t fp Y inst π F pIn pOut nP` (`sr2lnkiLab` is this, by `rfl`/unfolding, with `pIn = 0`, `pOut = L.np - 1`).

* `_prefix`, `_mono_of_step`: prefix sums from the steps `f (τ+1) = f τ + g τ`.
* `_ow`: `hOW` from `ow 0 = 0`, the steps `ow (τ+1) = ow τ + cr τ` (chain A `offStep`) and `cr = lab.cR`.
* `_sigV`: `hSigV` (the crossing counts) from set ties `Pm/E'/T` = membership in `nktTgt`/`sr2lnktQ`, `nktG p = (p / DD) % nG`.
* `_cols`: `hcols` from the JOF table of `done0` and the steps of `oj`.
-/

namespace APSPResearch.Modular.SharedRows

open Light


theorem sr2lnkrtTuAsTBI_mono_of_step (f g : ℕ → ℕ) (n : ℕ)
    (hs : ∀ τ < n, f (τ + 1) = f τ + g τ) : ∀ a b, a ≤ b → b ≤ n → f a ≤ f b := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ k hk ih =>
    intro hkn
    have := hs k (by omega)
    have := ih (by omega)
    omega


/-- The crossing counts: the filtered count over the points `< N` equals the lab's count. -/
theorem sr2lnkrtTuAsTBI_card {S Q : Finset ℕ} {G : ℕ → ℕ} {N DD nG f : ℕ} (hS : S ⊆ Finset.range N)
    (hG : ∀ p ∈ S, G p = (p / DD) % nG) {Pm E : ℕ → Bool}
    (hP : ∀ p < N, Pm p = decide (p ∈ S)) (hE : ∀ p < N, E p = decide (p ∈ Q)) :
    ((Finset.range N).filter fun p => (Pm p && !E p) && decide ((p / DD) % nG = f)).card =
      ((S \ Q).filter fun p => G p = f).card := by
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  constructor
  · rintro ⟨hp, ⟨h1, h2⟩, h3⟩
    have hP' := hP p hp
    have hE' := hE p hp
    rw [h1] at hP'
    have hpS : p ∈ S := by simpa using hP'.symm
    rw [h2] at hE'
    have hpQ : p ∉ Q := by simpa using hE'.symm
    exact ⟨⟨hpS, hpQ⟩, by rw [hG p hpS]; exact h3⟩
  · rintro ⟨⟨hpS, hpQ⟩, h3⟩
    have hp : p < N := Finset.mem_range.1 (hS hpS)
    refine ⟨hp, ⟨?_, ?_⟩, by rw [← hG p hpS]; exact h3⟩
    · rw [hP p hp]; simpa using hpS
    · rw [hE p hp]; simpa using hpQ

/-- `hSigV` at the nested lab: with the set ties of the signature stage. -/
theorem sr2lnkrtTuAsTBI_sigV {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)
    (b : Bool) (l κ N DD nG f : ℕ) (hnG : nG = sr2lnklG ent) (hf : f < nG)
    (hS : Γ.nktTgt fp t l ⊆ Finset.range N)
    (hG : ∀ p ∈ Γ.nktTgt fp t l, Γ.nktG p = (p / DD) % nG) {Pm E : ℕ → Bool}
    (hP : ∀ p < N, Pm p = decide (p ∈ Γ.nktTgt fp t l))
    (hE : ∀ p < N, E p = decide (p ∈ sr2lnktQ Γ t fp Y b κ)) :
    ((Finset.range N).filter fun p => (Pm p && !E p) && decide ((p / DD) % nG = f)).card =
      (sr2lnktSig Γ t fp Y b l κ).getD f 0 := by
  rw [sr2lnkrtTuAsTBI_card hS hG hP hE]
  subst hnG
  simp [sr2lnktSig, hf]

theorem sr2lnkrtTuAsTBI_sigLen {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)
    (b : Bool) (l κ nG : ℕ) (hnG : nG = sr2lnklG ent) :
    (sr2lnktSig Γ t fp Y b l κ).length = nG := by
  subst hnG; simp [sr2lnktSig]

/-- `hcols`: the JOF columns. `vJ` is the value function of the JOF table `(LayJOF, totJ, vJ)` of `done`. -/
theorem sr2lnkrtTuAsTBI_cols {numR numJ nPv : ℕ} (lab : Sr2ltmLab numR numJ nPv) (z : Sr2lnkrtTuSz)
    (B0 TUP RECE JB : ℕ) (oj : ℕ → ℕ) (μ : ℕ → ℤ) (done : List Sr2lnkrtTuChATab)
    (hh : Sr2lnkrtTuChACHolds μ done) (vJ : ℕ → ℕ)
    (hmJ : (sr2lnkrtTuLayJOF B0 z, z.totJ, vJ) ∈ done) (hJB : JB = sr2lnkrtTuLayJOF B0 z)
    (hnT : z.nT = lab.nT) (hTUP : TUP + 1 + 16 * lab.nT ≤ B0 + sr2lnkrtTuLayK)
    (hpjS : ∀ τ < lab.nT, oj (τ + 1) = oj τ + lab.cJ τ) (hpjE : oj lab.nT = z.totJ)
    (hEnd : sr2lnkrtTuLayEnd B0 z ≤ RECE)
    (hjv : ∀ τ < lab.nT, ∀ j < lab.cJ τ, vJ (oj τ + j) = (lab.jOf τ j).elim 0 fun j => j.val + 1) :
    ∀ τ < lab.nT, TUP + 1 + 16 * lab.nT ≤ JB + oj τ ∧ JB + oj τ + lab.cJ τ ≤ RECE ∧
      ∀ j < lab.cJ τ, μ (JB + oj τ + j) = (((lab.jOf τ j).elim 0 fun j => j.val + 1 : ℕ) : ℤ) := by
  intro τ hτ
  have lay := sr2lnkrtTuLay_mono B0 z
  have hJ : B0 + sr2lnkrtTuLayK ≤ sr2lnkrtTuLayJOF B0 z := by
    clear lay hTUP hh hmJ hjv hEnd
    simp only [sr2lnkrtTuLayK, sr2lnkrtTuLayOW, sr2lnkrtTuLayH, sr2lnkrtTuLayON, sr2lnkrtTuLayOJ, sr2lnkrtTuLayREP,
      sr2lnkrtTuLayCx, sr2lnkrtTuLayCk, sr2lnkrtTuLayCb, sr2lnkrtTuLayCl, sr2lnkrtTuLayCd,
      sr2lnkrtTuLayCk1, sr2lnkrtTuLayDWE, sr2lnkrtTuLayWB, sr2lnkrtTuLayNB, sr2lnkrtTuLayMKT, sr2lnkrtTuLayMKX,
      sr2lnkrtTuLayRCL, sr2lnkrtTuLayVOF, sr2lnkrtTuLayINV, sr2lnkrtTuLayJOF]
    omega
  have hJe : sr2lnkrtTuLayJOF B0 z + z.totJ ≤ sr2lnkrtTuLayEnd B0 z := lay.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hmono := sr2lnkrtTuAsTBI_mono_of_step oj lab.cJ lab.nT hpjS
  have hle : oj (τ + 1) ≤ z.totJ := by rw [← hpjE]; exact hmono _ _ (by omega) le_rfl
  have hs := hpjS τ hτ
  subst hJB
  refine ⟨by omega, by omega, fun j hj => ?_⟩
  have := hh _ hmJ (oj τ + j) (by show oj τ + j < z.totJ; omega)
  rw [show sr2lnkrtTuLayJOF B0 z + oj τ + j = sr2lnkrtTuLayJOF B0 z + (oj τ + j) by ring, this]
  show ((vJ (oj τ + j) : ℕ) : ℤ) = _
  rw [hjv τ hτ j hj]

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
# ASMCc (primed TP14f with the chain-B frame `sr2lnkrtTuAsASMCFr` in the post): local-argument chain B (`ModSr2LayNestedKindRamTuAsTP14f`)

Prefix `sr2lnkrtTuAsTP14`. Agent TP14. Copy of `sr2lnkrtTuAsENGBFront_meets` (EN2d) for the local-argument body
`TP8BBody pR pV pZ pJ pO 103 103 8 4 103` (= `TP15BBody hb`): `hbody` is the local body, the frame is `x0 :: (BA1 ++ ... ++ BA5)`.
Only the stage sequencing changes (`GY_cons`/`TP14_last` in place of `ChASeq_cons/_last`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-- The chain-B frame: every cell of `[LayOW, PB)` outside `[LayRCL, LayEnd)` is unchanged. -/
def sr2lnkrtTuAsASMCFr (PB B0 : ℕ) (z : Sr2lnkrtTuSz) (μ μ' : ℕ → ℤ) : Prop :=
  ∀ x, sr2lnkrtTuLayOW B0 ≤ x → x < PB → (x < sr2lnkrtTuLayRCL B0 z ∨ sr2lnkrtTuLayEnd B0 z ≤ x) → μ' x = μ x

set_option maxHeartbeats 16000000 in
/-- **The whole chain B.** -/
theorem sr2lnkrtTuAsASMCENGB_meets {lim : Limits} {P : Program} {d pB : ℕ}
    {pR fpR qR pV fpV qV pZ fpZ qZ pJ q1 q2 pO fpO qO iDiv iPow iLog D : ℕ}
    {Λ : Sr2lnkrexrL} {PB B0 E : ℕ} {μ0 μ : ℕ → ℤ} {z : Sr2lnkrtTuSz} {h : Sr2lnkrtTuHv}
    {P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ}
    (hh : h = sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) (ex : ℕ → ℕ)
    {ks dg : ℕ → ℕ} {Dm : ℕ} (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    {off noff pj cr cn cj : ℕ → ℕ} {qf xv κv bv lv dw k1 : ℕ → ℕ} {mkT mkX : ℕ → ℕ → ℕ}
    {wd nd : ℕ → ℕ → ℕ → ℕ → ℕ}
    (Po : Sr2lnkrtTuChAPost PB D B0 E μ0 μ h z off noff pj qf xv κv bv lv dw k1 mkT mkX wd nd cr cn cj)
    {Tab Meta FTl OTl : List ℕ} {FV FA FT : Sr2lnkrexrF} {J Wm Rm M wm wmV wf nb nbO BQ : ℕ} {c2 : ℕ → ℕ}
    (R : Sr2lnkrtTuChB7I lim.word lim.space Λ FV FT Tab Meta h ks off h.nT h.nI J Dm Wm Rm M wm wmV
      (sr2lnkrtTuChB8Fl h.nI mkX) (sr2lnkrtTuChB8Cl h.nT xv) (sr2lnkrtTuChB8Cl h.nT κv)
      (sr2lnkrtTuChB8Cl h.nT bv) (sr2lnkrtTuChB8Cl h.nT lv) wd c2)
    (R12 : Sr2lnkrtTuChB12I lim.word lim.space Λ FA FT Tab Meta FTl OTl h ks noff pj cn cj h.nT J Dm Wm Rm M wm wmV wf
      (sr2lnkrtTuChB8Cl h.nT lv) (sr2lnkrtTuChB8Cl h.nT k1) (sr2lnkrtTuChB8Cl h.nT bv) nd)
    -- RCL / VOF hypotheses
    (lamx : ℕ → ℕ) {T1 : ℕ} (hmkT : ∀ i < h.nF * h.nI, sr2lnkrtTuChB8Fl h.nI mkT i ≤ T1)
    (hLamT : ∀ i, lamx i ≤ T1) (hbig2 : h.MKT + h.nF * h.nI + 2 * T1 + 2 * h.nTg + h.nF + 2 * h.nI + 10 ≤ M)
    (hT1M : T1 ≤ M) (hLBM : max (ex 37) h.MKT + h.nF * h.nI + 2 * T1 + 2 * h.nTg + h.nF + 2 * h.nI + 10 ≤ M)
    (hLS : ex 37 + h.nTg ≤ lim.space)
    (hLK : Sr2lnkrtTuKeep PB D (sr2lnkrtTuLayRCL B0 z) (h.nI * off h.nT) B0 sr2lnkrtTuLayK (ex 37) h.nTg)
    (hLμ : ∀ i < h.nTg, μ (ex 37 + i) = (lamx i : ℤ))
    (hrclW : ∀ τ < h.nT, ∀ ρ < off (τ + 1) - off τ, ∀ f < h.nI,
      ((sr2lnkrtTuAsGL4RclV Λ FV FT Tab Meta h ks dg mkT mkX xv κv bv wd c2 off lamx τ ρ f : ℕ) : ℤ) ≤ lim.word)
    (hMK : z.nMK = nF * z.nI)
    (hRv1 : ∀ τ < h.nT, ∀ ρ < off (τ + 1) - off τ, ∀ f < h.nI,
      ((sr2lnkrtTuChB7RvC Λ FV FT Tab Meta h ks dg (sr2lnkrtTuChB8Fl h.nI mkX)
          (sr2lnkrtTuChB8Cl h.nT xv) (sr2lnkrtTuChB8Cl h.nT κv) (sr2lnkrtTuChB8Cl h.nT bv) wd c2 off h.nT h.nI
          τ ρ f + 1 : ℕ) : ℤ) ≤ lim.word)
    (hpR : P[pR]? = some (sr2lake3sStBody fpR (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI).length))
    (hfpR : P[fpR]? = some (sr2lake3FillBody qR))
    (hqR : P[qR]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsGLRclE (sr2lnkrtTuAsENB9Row Λ FV FT Tab Meta))))))
    (hpV : P[pV]? = some (sr2lake3sStBody fpV (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI).length))
    (hfpV : P[fpV]? = some (sr2lake3FillBody qV))
    (hqV : P[qV]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuChBVofE (sr2lnkrtTuAsENB9Row Λ FV FT Tab Meta))))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hnb : h.nI * off h.nT ≤ nb)
    (hDR : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsGLRclE (sr2lnkrtTuAsENB9Row Λ FV FT Tab Meta)))) ≤ D)
    (hDV : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuChBVofE (sr2lnkrtTuAsENB9Row Λ FV FT Tab Meta)))) ≤ D)
    (hd : d + 3 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI s : ℕ) : ℤ) ≤ lim.word)
    {BR : ℕ} (hBq : ∀ τ < h.nT, off (τ + 1) - off τ ≤ BR) (hBn : h.nR ≤ BR) (hBP : h.PV ≤ BR)
    (hW16 : 16 * (BR + BR + 2) ≤ M) (hWR : 16 * (Wm + 2 ^ wmV + 2) ≤ M)
    (hW : ((lim.space + 16 * (2 * nb + h.nT + 8) : ℕ) : ℤ) ≤ lim.word)
    -- INV hypotheses
    {numJ nPJ : ℕ} (π : Fin numJ → Fin nPv) (hnInv : z.nInv = (numJ / nPJ + 1) * nPv)
    (hpZ : P[pZ]? = some (sr2lake3sStBody fpZ 4))
    (hfpZ : P[fpZ]? = some (sr2lake3FillBody qZ))
    (hqZ : P[qZ]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (.c 0)))
    (hDZ : 3 + sr2lnkrexDep (.c 0) ≤ D)
    (hpJ : P[pJ]? = some (sr2lnkrtTuSvBody q1 q2))
    (hq1 : P[q1]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuJiAdE))
    (hq2 : P[q2]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuJiValE))
    (hDJ1 : 3 + sr2lnkrexDep sr2lnkrtTuJiAdE ≤ D) (hDJ2 : 3 + sr2lnkrexDep sr2lnkrtTuJiValE ≤ D)
    (hnJ : (numJ : ℤ) ≤ lim.word) (hnP : 1 ≤ nPJ)
    (hWJ : (((numJ / nPJ + 1) * nPv + lim.space + 16 * (numJ + nPJ + nPv + 8) : ℕ) : ℤ) ≤ lim.word)
    (hpool0 : ∀ j < numJ, μ0 (POOL + j) = (sr2lnkrtTuJiPv π j : ℤ) ∧ POOL + j < PB ∧
      (POOL + j < B0 ∨ E ≤ POOL + j))
    -- JOF hypotheses
    (hdl : ∀ τ < h.nT, ∀ ρ < pj (τ + 1) - pj τ,
      sr2lnkrtTuChB12Dp Λ FA FT Tab Meta FTl OTl h ks dg (sr2lnkrtTuChB8Cl h.nT lv) (sr2lnkrtTuChB8Cl h.nT k1) nd τ ρ
        < h.nPv → ρ % h.SL * h.nPv + sr2lnkrtTuChB12Dp Λ FA FT Tab Meta FTl OTl h ks dg
          (sr2lnkrtTuChB8Cl h.nT lv) (sr2lnkrtTuChB8Cl h.nT k1) nd τ ρ < z.nInv)
    (hpO : P[pO]? = some (sr2lake3sStBody fpO (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) (sr2lnkrtTuLayOJ B0 z) h.nT 1).length))
    (hfpO : P[fpO]? = some (sr2lake3FillBody qO))
    (hqO : P[qO]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsTPChBJofE (sr2lnkrtTuAsENDpIE Tab Meta FA FT Λ FTl OTl sr2lnkrtTuLayK sr2lnkrtTuSlFR sr2lnkrtTuSlnT
          sr2lnkrtTuSlnF sr2lnkrtTuSlnB sr2lnkrtTuSlNB sr2lnkrtTuSlNO sr2lnkrtTuSlnW sr2lnkrtTuSlPA sr2lnkrtTuSlSL
          sr2lnkrtTuSlAO))))))
    (hnbO : 1 * pj h.nT ≤ nbO) (hdvnO : 1 ≤ nbO) (hmO : pj h.nT ≤ nbO)
    (hDO : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsTPChBJofE (sr2lnkrtTuAsENDpIE Tab Meta FA FT Λ FTl OTl sr2lnkrtTuLayK sr2lnkrtTuSlFR sr2lnkrtTuSlnT
          sr2lnkrtTuSlnF sr2lnkrtTuSlnB sr2lnkrtTuSlNB sr2lnkrtTuSlNO sr2lnkrtTuSlnW sr2lnkrtTuSlPA sr2lnkrtTuSlSL
          sr2lnkrtTuSlAO)))) ≤ D)
    (hvWO : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx h ex) (sr2lnkrtTuLayOJ B0 z) h.nT 1 s : ℕ) : ℤ) ≤ lim.word)
    (hWO : ((lim.space + 16 * (2 * nbO + h.nT + 8) : ℕ) : ℤ) ≤ lim.word)
    (hρB : ∀ τ < h.nT, ∀ ρ < pj (τ + 1) - pj τ, ρ ≤ BQ) (hSB : h.SL ≤ BQ) (hAB : h.AO ≤ BQ)
    (hW16J : 16 * (BQ + BQ + 2) ≤ M) (hWA : 16 * ((Wm + Dm) + 2 ^ wmV + 2) ≤ M)
    -- the procedure
    (hbody : P[pB]? = some (sr2lnkrtTuAsTP14BBody pR pV pZ pJ pO))
    (x0 : ℤ) (args : List ℤ)
    (hargs : args = x0 :: sr2lnkrtTuAsTP14BA PB B0 z (sr2lnkrtTuAsGXHx h ex) (off h.nT) (pj h.nT) numJ nPJ nPv POOL) :
    Meets lim P pB d args μ
      ((sr2lake3sStArgs (sr2lnkrtTuLayRCL B0 z) (h.nI * off h.nT) B0 PB (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI)).length + 2 +
        sr2lnkrtTuAsENGTR Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV nb BR off +
      ((sr2lake3sStArgs (sr2lnkrtTuLayVOF B0 z) (h.nI * off h.nT) B0 PB (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI)).length + 2 +
        sr2lnkrtTuAsENBFrTV Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV nb BR off +
      ((sr2lake3sStArgs (sr2lnkrtTuLayINV B0 z) ((numJ / nPJ + 1) * nPv) B0 PB [POOL, numJ, nPJ, nPv]).length + 2 +
        sr2lnkrtTuChBInvZT ((numJ / nPJ + 1) * nPv) +
      (([(sr2lnkrtTuLayINV B0 z : ℤ), (numJ : ℤ), (B0 : ℤ), (PB : ℤ)] : List ℤ).length + 2 +
        sr2lnkrtTuXsT numJ (sr2lnkrtTuJiAdT numJ nPJ) +
      ((sr2lake3sStArgs (sr2lnkrtTuLayJOF B0 z) (1 * pj h.nT) B0 PB (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) (sr2lnkrtTuLayOJ B0 z) h.nT 1)).length
        + 2 + sr2lnkrtTuAsENBFrTO Λ FA FT Tab Meta FTl OTl h ks Dm Rm Wm wm wmV wf nbO BQ pj + 2)))))
      (fun r μ' => r = 0 ∧ Sr2lnkrtTuChBPost PB D B0 E μ0 μ' h z off noff pj qf xv κv bv lv dw k1 mkT mkX wd nd cr cn cj
        (sr2lnkrtTuAsGL4RclV Λ FV FT Tab Meta h ks dg mkT mkX xv κv bv wd c2 off lamx)
        (sr2lnkrtTuChBFrVofV Λ FV FT Tab Meta h ks dg mkX xv κv bv wd c2 off)
        (sr2lnkrtTuChBFrInv π nPJ)
        (sr2lnkrtTuChBFrJofV (sr2lnkrtTuChBFrInv π nPJ) Λ FA FT Tab Meta FTl OTl h ks dg lv k1 nd) ∧ sr2lnkrtTuAsASMCFr PB B0 z μ μ')
  := by
  subst hh
  have lay := sr2lnkrtTuLay_mono B0 z
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩ := lay
  have hE := Po.lay.1
  rw [sr2lnkrtTuChAE_eq] at hE
  have eCk : sr2lnkrtTuLayCk B0 z = sr2lnkrtTuLayCx B0 z + z.nT := rfl
  have eCb : sr2lnkrtTuLayCb B0 z = sr2lnkrtTuLayCk B0 z + z.nT := rfl
  have eCl : sr2lnkrtTuLayCl B0 z = sr2lnkrtTuLayCb B0 z + z.nT := rfl
  have eCd : sr2lnkrtTuLayCd B0 z = sr2lnkrtTuLayCl B0 z + z.nT := rfl
  have eCk1 : sr2lnkrtTuLayCk1 B0 z = sr2lnkrtTuLayCd B0 z + z.nT := rfl
  have eRCL : sr2lnkrtTuLayRCL B0 z = sr2lnkrtTuLayMKX B0 z + z.nMK := rfl
  have hEP := C.EPB
  have hB0 := C.BE
  have hoffE : off z.nT = z.totW := Po.offEnd
  have hpjE : pj z.nT = z.totJ := Po.pjEnd
  have hnW : z.nW = 3 * nB := R.hnW
  have hW0 : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hsw
  have hK4 : 4 ≤ sr2lnkrtTuLayK := by decide
  have hle : ∀ x : ℕ, x ≤ PB → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast (hx.trans (by omega : PB ≤ lim.space))) hsw
  have hd0 : d < lim.depth := by omega
  have hnbw : (nb : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : nb ≤ lim.space + 16 * (2 * nb + z.nT + 8))) hW
  have hnbOw : (nbO : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : nbO ≤ lim.space + 16 * (2 * nbO + z.nT + 8))) hWO
  have hLH : (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR).O
      (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR).nT (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR).nI).length = sr2lnkrtTuLayK := sr2lnkrtTuHvL_len _ _ _ _
  have hLH2 : (sr2lnkrtTuHvL (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR)
      (sr2lnkrtTuLayOJ B0 z) (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR).nT 1).length = sr2lnkrtTuLayK := sr2lnkrtTuHvL_len _ _ _ _
  have hPOOLw : (POOL : ℤ) ≤ lim.word := by have h23 := hvW 23 (by decide); exact h23
  have hAPK : sr2lnkrtTuLayINV B0 z + (numJ / nPJ + 1) * nPv ≤ PB := by rw [← hnInv]; omega
  have hK : (numJ / nPJ + 1) * nPv ≤ PB := by omega
  have hAEK : sr2lnkrtTuLayINV B0 z + (numJ / nPJ + 1) * nPv ≤ sr2lnkrtTuLayEnd B0 z := by rw [← hnInv]; omega
  -- stage 1: RCL
  have hS1 := sr2lnkrtTuAsENGB9Rcl_meets (d := d + 1) (hh := rfl) ex C hsp hsw Po R lamx hmkT hLamT hbig2 hT1M hLBM hLS hLK hLμ
    (fun τ hτ ρ hρ f hf => hrclW τ hτ ρ hρ f hf) hMK hpR hfpR hqR hdiv hpow hlog hnb hDR
    (by omega) hvW hBq hBn hBP hW16 hWR hW
  have ok1 := sr2lnkrtTuChBFr_ok (W := lim.word) (A := sr2lnkrtTuLayRCL B0 z) (n := z.nI * off z.nT) (H := B0)
    (PB := PB) (hle _ (by omega)) (le_trans (by exact_mod_cast hnb) hnbw) (hle _ (by omega)) (hle _ le_rfl)
    (sr2lnkrtTuChBFr_hvL _ _ _ _ hvW)
  refine Meets.of_body hbody ?_
  unfold sr2lnkrtTuAsTP14BBody
  have hf0 : ∀ x, x ≠ 0 → frame args x = frame args x := fun _ _ => rfl
  refine sr2lnkrtTuAsGY_cons (sr2lnkrtTuAsTP14_locs5 hargs hf0).1 hS1 hd0 (fun r μ1 hR1 => ?_)
  have hr1 := hR1.1
  subst hr1
  have Po1 := sr2lnkrtTuChB10_step Po hEP hB0 (A := sr2lnkrtTuLayRCL B0 z) (n := z.nI * off z.nT) (r := 0) hR1 (sr2lnkrtTuHvL_len _ _ _ _) le_rfl (by rw [hoffE]; omega) hMK hnW
  -- stage 2: VOF
  have hS2 := sr2lnkrtTuAsENGB11Vof_meets ex (d := d + 1) (hh := rfl) (sr2lnkrtTuAsGX_ctx_ex C ex) hsp hsw (sr2lnkrtTuAsGX_post_ex Po1 ex) (sr2lnkrtTuAsGX_b7i_ex R ex) hRv1 hMK hpV hfpV hqV hdiv hpow hlog
    hnb hDV (by omega) hvW hBq hBn hBP hW16 hWR hW
  have ok2 := sr2lnkrtTuChBFr_ok (W := lim.word) (A := sr2lnkrtTuLayVOF B0 z) (n := z.nI * off z.nT) (H := B0)
    (PB := PB) (hle _ (by omega)) (le_trans (by exact_mod_cast hnb) hnbw) (hle _ (by omega)) (hle _ le_rfl)
    (sr2lnkrtTuChBFr_hvL _ _ _ _ hvW)
  refine sr2lnkrtTuAsGY_cons (sr2lnkrtTuAsTP14_locs5 hargs (sr2lnkrtTuAsTP14_upd hf0 _)).2.1 hS2 hd0 (fun r μ2 hR2 => ?_)
  have hr2 := hR2.1
  subst hr2
  have Po2 := sr2lnkrtTuChB10_step Po1 hEP hB0 (A := sr2lnkrtTuLayVOF B0 z) (n := z.nI * off z.nT) (r := 0) hR2 hLH (by omega) (by rw [hoffE]; omega) hMK hnW
  -- stage 3: INV zero
  have hS3 := sr2lnkrtTuChBInvZ_meets (d := d + 1) hpZ hfpZ hqZ hdiv hpow hlog (μ := μ2)
    (A := sr2lnkrtTuLayINV B0 z) (H := B0) (PB := PB) (POOL := POOL) (numJ := numJ) (nP := nPJ) (nPv := nPv)
    hAPK (by omega) hDZ hsp hsw (Or.inl (by omega)) (by omega)
  have ok3 := sr2lnkrtTuChBFr_ok (W := lim.word) (A := sr2lnkrtTuLayINV B0 z) (n := (numJ / nPJ + 1) * nPv)
    (H := B0) (PB := PB) (hle _ (by omega)) (hle _ hK) (hle _ (by omega)) (hle _ le_rfl)
    (hv := [POOL, numJ, nPJ, nPv]) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      have h2 : numJ + nPJ + nPv ≤ (numJ / nPJ + 1) * nPv + lim.space + 16 * (numJ + nPJ + nPv + 8) := by omega
      have h3 := le_trans (Int.ofNat_le.mpr h2) hWJ
      rcases hx with rfl | rfl | rfl | rfl
      · exact hPOOLw
      · exact le_trans (Int.ofNat_le.mpr (by omega)) hWJ
      · exact le_trans (Int.ofNat_le.mpr (by omega)) hWJ
      · exact le_trans (Int.ofNat_le.mpr (by omega)) hWJ)
  refine sr2lnkrtTuAsGY_cons (sr2lnkrtTuAsTP14_locs5 hargs (sr2lnkrtTuAsTP14_upd (sr2lnkrtTuAsTP14_upd hf0 _) _)).2.2.1 hS3 hd0 (fun r μ3 hR3 => ?_)
  obtain ⟨-, hH3, hz3, hk3⟩ := hR3
  have Po3 := sr2lnkrtTuChB15_step_fr Po2 hEP hB0 (A := sr2lnkrtTuLayINV B0 z) (n := (numJ / nPJ + 1) * nPv) (L := 4) hk3 hK4 (by omega) (by omega) hMK hnW
  have hpool2 : ∀ j < numJ, μ2 (POOL + j) = (sr2lnkrtTuJiPv π j : ℤ) ∧ POOL + j < PB ∧
      (POOL + j < B0 ∨ B0 + 4 ≤ POOL + j) ∧
      (POOL + j < sr2lnkrtTuLayINV B0 z ∨ sr2lnkrtTuLayINV B0 z + (numJ / nPJ + 1) * nPv ≤ POOL + j) := by
    intro j hj
    obtain ⟨e1, e2, e3⟩ := hpool0 j hj
    refine ⟨by rw [Po2.ext (POOL + j) (Or.inl e2) e3]; exact e1, e2, ?_, ?_⟩
    · rcases e3 with e3 | e3 <;> [left; right] <;> omega
    · rcases e3 with e3 | e3 <;> [left; right] <;> omega
  have hji := sr2lnkrtTuChB15_jihyp π (PB := PB) (D := D) (A := sr2lnkrtTuLayINV B0 z) (H := B0) (POOL := POOL)
    (nP' := nPJ) hH3 hz3 hk3 (by omega) (Or.inl (by omega)) hpool2
  -- stage 4: INV scatter
  have hS4 := sr2lnkrtTuChB14Ji_meets π (d := d + 1) hpJ hq1 hq2 hdiv hpow hlog (μ := μ3)
    (A := sr2lnkrtTuLayINV B0 z) (H := B0) (PB := PB) (POOL := POOL) (nP' := nPJ) hDJ1 hDJ2
    (by omega) hsp hsw hnJ (by omega) hnP hWJ hji.1 hji.2 hz3
  have ok4 : Sr2lnkrtTuChASeqOk lim.word [(sr2lnkrtTuLayINV B0 z : ℤ), (numJ : ℤ), (B0 : ℤ), (PB : ℤ)] := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨Int.natCast_nonneg _, hle _ (by omega)⟩
    · exact ⟨Int.natCast_nonneg _, hnJ⟩
    · exact ⟨Int.natCast_nonneg _, hle _ (by omega)⟩
    · exact ⟨Int.natCast_nonneg _, hle _ le_rfl⟩
  refine sr2lnkrtTuAsGY_cons (sr2lnkrtTuAsTP14_locs5 hargs (sr2lnkrtTuAsTP14_upd (sr2lnkrtTuAsTP14_upd (sr2lnkrtTuAsTP14_upd hf0 _) _) _)).2.2.2.1 hS4 hd0 (fun r μ4 hR4 => ?_)
  obtain ⟨-, hc4, hk4⟩ := hR4
  have Po4 := sr2lnkrtTuChB15_step_fr Po3 hEP hB0 (A := sr2lnkrtTuLayINV B0 z) (n := (numJ / nPJ + 1) * nPv) (L := 0) (fun x hx _ hxA => hk4 x hx hxA) (by omega)
    (by omega) (by omega) hMK hnW
  -- the INV table
  have hI : ∀ x < z.nInv, μ4 (sr2lnkrtTuLayINV B0 z + x) = (sr2lnkrtTuChBFrInv π nPJ x : ℕ) := by
    intro x hx
    have hx' : x < (numJ / nPJ + 1) * nPv := by omega
    have hpos : 0 < nPv := by
      rcases Nat.eq_zero_or_pos nPv with h0 | h0
      · rw [h0] at hx'; simp at hx'
      · exact h0
    have hs : x / nPv ≤ numJ / nPJ := by
      have := (Nat.div_lt_iff_lt_mul hpos).2 hx'
      omega
    have := hc4 (x / nPv) hs (x % nPv) (Nat.mod_lt _ hpos)
    rw [Nat.div_add_mod'] at this
    exact_mod_cast this
  have hyW : ∀ x < z.nInv, (sr2lnkrtTuChBFrInv π nPJ x : ℤ) ≤ lim.word := fun x _ =>
    le_trans (by exact_mod_cast sr2lnkrtTuChBFr_inv_le π nPJ x) hnJ
  have hlT : ∀ τ < z.nT, lv τ < z.nTg := by
    intro τ hτ; have := R.hlT τ hτ; simpa [sr2lnkrtTuChB8Cl, sr2lnkrtTuLayHv, hτ] using this
  have hk1F : ∀ τ < z.nT, k1 τ < nF := by
    intro τ hτ; have := R12.hκF τ hτ; simpa [sr2lnkrtTuChB8Cl, sr2lnkrtTuLayHv, hτ] using this
  -- stage 5: JOF
  have hS5 := sr2lnkrtTuAsENGB13Jof_meets ex (d := d + 1) (hh := rfl) (sr2lnkrtTuAsGX_ctx_ex C ex) hsp hsw (sr2lnkrtTuAsGX_post_ex Po4 ex) (sr2lnkrtTuAsGX_b12i_ex R12 ex) hk1F hlT (sr2lnkrtTuChBFrInv π nPJ)
    (nInv := z.nInv) hI hyW (by (try dsimp only [sr2lnkrtTuLayHv, sr2lnkrtTuAsGXHx]); omega) hdl hpO hfpO hqO hdiv hpow hlog hnbO hdvnO hmO hDO (by omega) hvWO hWO hρB hSB hAB hW16J hWA
  have ok5 := sr2lnkrtTuChBFr_ok (W := lim.word) (A := sr2lnkrtTuLayJOF B0 z) (n := 1 * pj z.nT) (H := B0)
    (PB := PB) (hle _ (by omega)) (le_trans (by exact_mod_cast hnbO) hnbOw) (hle _ (by omega)) (hle _ le_rfl)
    (sr2lnkrtTuChBFr_hvL _ _ _ _ hvWO)
  refine sr2lnkrtTuAsTP14_last (sr2lnkrtTuAsTP14_locs5 hargs (sr2lnkrtTuAsTP14_upd (sr2lnkrtTuAsTP14_upd (sr2lnkrtTuAsTP14_upd (sr2lnkrtTuAsTP14_upd hf0 _) _) _) _)).2.2.2.2 hS5 hd0 hW0 (fun r μ5 hR5 => ?_)
  have hr5 := hR5.1
  subst hr5
  have Po5 := sr2lnkrtTuChB10_step Po4 hEP hB0 (A := sr2lnkrtTuLayJOF B0 z) (n := 1 * pj z.nT) (r := 0) hR5 hLH2 (by omega) (by rw [hpjE]; omega) hMK hnW
  have hoffm : z.nI * off z.nT = z.nI * z.totW := by rw [hoffE]
  -- frames, in uniform form
  have F2 : ∀ x, x < PB → sr2lnkrtTuLayOW B0 + 0 ≤ x → (x < sr2lnkrtTuLayVOF B0 z ∨ sr2lnkrtTuLayVOF B0 z + z.nI * off z.nT ≤ x) →
      μ2 x = μ1 x := fun x h1 h2 h3 =>
    hR2.2.2.2 x (Or.inl h1) (Or.inr (by rw [sr2lnkrtTuHvL_len]; omega)) h3
  have F3 : ∀ x, x < PB → sr2lnkrtTuLayOW B0 + 0 ≤ x →
      (x < sr2lnkrtTuLayINV B0 z ∨ sr2lnkrtTuLayINV B0 z + (numJ / nPJ + 1) * nPv ≤ x) → μ3 x = μ2 x :=
    fun x h1 h2 h3 => hk3 x (Or.inl h1) (Or.inr (by omega)) h3
  have F4 : ∀ x, x < PB → (x < sr2lnkrtTuLayINV B0 z ∨ sr2lnkrtTuLayINV B0 z + (numJ / nPJ + 1) * nPv ≤ x) →
      μ4 x = μ3 x := fun x h1 h3 => hk4 x (Or.inl h1) h3
  have F5 : ∀ x, x < PB → sr2lnkrtTuLayOW B0 + 0 ≤ x →
      (x < sr2lnkrtTuLayJOF B0 z ∨ sr2lnkrtTuLayJOF B0 z + 1 * pj z.nT ≤ x) → μ5 x = μ4 x :=
    fun x h1 h2 h3 => hR5.2.2.2 x (Or.inl h1) (Or.inr (by rw [sr2lnkrtTuHvL_len]; omega)) h3
  refine ⟨rfl, ⟨Po5, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals dsimp only
  · intro τ hτ ρ hρ f hf
    have hlt : off τ + ρ + 1 ≤ z.totW := by
      have := Po.offMono (show τ + 1 ≤ z.nT from hτ); omega
    have hc := sr2lnkrtTuChBFr_cell (nI := z.nI) hlt hf
    show μ5 (sr2lnkrtTuLayRCL B0 z + ((off τ + ρ) * z.nI + f)) = _
    have hc0 : sr2lnkrtTuLayRCL B0 z ≤ sr2lnkrtTuLayRCL B0 z + ((off τ + ρ) * z.nI + f) := by omega
    rw [F5 _ (by omega) (by omega) (by omega), F4 _ (by omega) (by omega), F3 _ (by omega) (by omega) (by omega),
      F2 _ (by omega) (by omega) (by omega)]
    exact sr2lnkrtTuBqS_post Po.offMono _ rfl hR1 hτ hρ hf
  · intro τ hτ ρ hρ f hf
    have hlt : off τ + ρ + 1 ≤ z.totW := by
      have := Po.offMono (show τ + 1 ≤ z.nT from hτ); omega
    have hc := sr2lnkrtTuChBFr_cell (nI := z.nI) hlt hf
    show μ5 (sr2lnkrtTuLayVOF B0 z + ((off τ + ρ) * z.nI + f)) = _
    rw [F5 _ (by omega) (by omega) (by omega), F4 _ (by omega) (by omega), F3 _ (by omega) (by omega) (by omega)]
    exact sr2lnkrtTuBqS_post Po.offMono _ rfl hR2 hτ hρ hf
  · intro x hx
    rw [F5 _ (by omega) (by omega) (by omega)]
    exact hI x hx
  · intro τ hτ j hj
    have := sr2lnkrtTuBqS_post (dv := 1) Po.pjMono _ rfl hR5 hτ hj (Nat.lt_one_iff.2 rfl)
    rw [show (pj τ + j) * 1 + 0 = pj τ + j by ring] at this
    exact this
  · intro x h2o h1 h3
    have F1 : ∀ x, x < PB → sr2lnkrtTuLayOW B0 + 0 ≤ x → (x < sr2lnkrtTuLayRCL B0 z ∨ sr2lnkrtTuLayRCL B0 z + z.nI * off z.nT ≤ x) →
        μ1 x = μ x := fun x h1 h2 h3 =>
      hR1.2.2.2 x (Or.inl h1) (Or.inr (by rw [sr2lnkrtTuHvL_len]; omega)) h3
    have h2' : sr2lnkrtTuLayOW B0 + 0 ≤ x := by omega
    have c5 : x < sr2lnkrtTuLayJOF B0 z ∨ sr2lnkrtTuLayJOF B0 z + 1 * pj z.nT ≤ x := by omega
    have c4 : x < sr2lnkrtTuLayINV B0 z ∨ sr2lnkrtTuLayINV B0 z + (numJ / nPJ + 1) * nPv ≤ x := by omega
    have c2 : x < sr2lnkrtTuLayVOF B0 z ∨ sr2lnkrtTuLayVOF B0 z + z.nI * off z.nT ≤ x := by omega
    have c1 : x < sr2lnkrtTuLayRCL B0 z ∨ sr2lnkrtTuLayRCL B0 z + z.nI * off z.nT ≤ x := by omega
    rw [F5 _ h1 h2' c5, F4 _ h1 c4, F3 _ h1 h2' c4, F2 _ h1 h2' c2, F1 _ h1 h2' c1]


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
# TP14g: local-argument copy of `TQ3a` (chain B wrapper); `hbody` is `TP14BBody`, `hargs` the local frame. Agent TP14.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 16000000 in
theorem sr2lnkrtTuAsASMCEBchain {lim : Limits} {P : Program} {d pB : ℕ}
    {pR fpR qR pV fpV qV pZ fpZ qZ pJ q1 q2 pO fpO qO iDiv iPow iLog D : ℕ}
    {Λ : Sr2lnkrexrL} {PB B0 E : ℕ} {μ0 μ : ℕ → ℤ} {z : Sr2lnkrtTuSz} {h : Sr2lnkrtTuHv}
    {P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ}
    (hh : h = sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) (ex : ℕ → ℕ)
    {ks dg : ℕ → ℕ} {Dm : ℕ} (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    {off noff pj cr cn cj : ℕ → ℕ} {qf xv κv bv lv dw k1 : ℕ → ℕ} {mkT mkX : ℕ → ℕ → ℕ}
    {wd nd : ℕ → ℕ → ℕ → ℕ → ℕ}
    (Po : Sr2lnkrtTuChAPost PB D B0 E μ0 μ h z off noff pj qf xv κv bv lv dw k1 mkT mkX wd nd cr cn cj)
    {Tab Meta FTl OTl : List ℕ} {FV FA FT : Sr2lnkrexrF} {J Wm Rm wm wmV wf nb nbO : ℕ} {c2 : ℕ → ℕ}
    {W : ℤ} {S Zb totW totN totJ : ℕ} {Ds : List Sr2lnkrexE} (hlim : lim.space = S) (hword : lim.word = W)
    (hzW : z.totW = totW) (hzN : z.totN = totN) (hzJ : z.totJ = totJ)
    (hnbE : nb = h.nI * totW + h.nI) (hnbOE : nbO = totJ + 1) {nPJ numJ : ℕ} {π : Fin numJ → Fin nPv}
    (B : Sr2lnkrtTuBNum W S Zb Λ FV FT FA h ks Dm Wm wm wmV wf FTl OTl totW totN totJ numJ nPJ nPv)
    {M : ℕ} (A : Sr2lnkrtTuAsB4At M Λ FV FT FA h ks Dm Wm wm wmV wf FTl OTl totW totN totJ numJ nPJ nPv)
    (hZb : Zb = 4 * M ^ 3) (hc2Z : ∀ τ < h.nT, c2 τ ≤ Zb) (hSLeq : SL = numJ / nPJ + 1)
    (N : Sr2lnkrtTuFNum W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    -- row rule / pool-decode rule structure
    (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm (S + 4000 * Zb)) (hJ : 6 * Λ.G ≤ J)
    (hnW : z.nW = 3 * nB) (hPV1 : 1 ≤ h.PV) (hSL1 : 1 ≤ h.SL) (hAO1 : 1 ≤ h.AO)
    (hc2 : ∀ τ < h.nT, 1 ≤ c2 τ ∧ off (τ + 1) = off τ + c2 τ * (h.nR / h.PV + 1))
    (hcj : ∀ τ < h.nT, cj τ = h.SL * (h.AO * cn τ))
    (hxT : ∀ τ < h.nT, xv τ < h.nTg) (hmkX : ∀ i < h.nF * h.nI, sr2lnkrtTuChB8Fl h.nI mkX i < h.nTg)
    (hlT : ∀ τ < h.nT, lv τ < h.nTg) (hbb : ∀ τ < h.nT, bv τ ≤ 1) (hκF : ∀ τ < h.nT, κv τ < h.nF)
    (hk1F : ∀ τ < h.nT, k1 τ < h.nF)
    (hwl : ∀ y ∈ FT.wl, y ≤ wm) (hwlV : ∀ y ∈ FV.wl, y ≤ wmV) (hwlA : ∀ y ∈ FA.wl, y ≤ wmV)
    (hdD : ∀ x < h.nTg, ∀ j, incSplitDigit (FT.bs Λ h.t h.Kc ks) x j ≤ Dm)
    (hFTl : ∀ y ∈ FTl, y ≤ wf) (hOTl : ∀ y ∈ OTl, y ≤ wf)
    (wdW : ∀ τ ρ β k, wd τ ρ β k ≤ Wm) (ndW : ∀ τ ρ β k, nd τ ρ β k ≤ Wm)
    -- RCL / VOF hypotheses
    (lamx : ℕ → ℕ) {T1 : ℕ} (hmkT : ∀ i < h.nF * h.nI, sr2lnkrtTuChB8Fl h.nI mkT i ≤ T1)
    (hLamT : ∀ i, lamx i ≤ T1) (hT1Z : T1 ≤ Zb)
    (hexS : ∀ i < 64, ex i ≤ S)
    (hLS : ex 37 + h.nTg ≤ lim.space)
    (hLK : Sr2lnkrtTuKeep PB D (sr2lnkrtTuLayRCL B0 z) (h.nI * off h.nT) B0 sr2lnkrtTuLayK (ex 37) h.nTg)
    (hLμ : ∀ i < h.nTg, μ (ex 37 + i) = (lamx i : ℤ))
    (hMK : z.nMK = nF * z.nI)
    (hpR : P[pR]? = some (sr2lake3sStBody fpR (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI).length))
    (hfpR : P[fpR]? = some (sr2lake3FillBody qR))
    (hqR : P[qR]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsGLRclE (sr2lnkrtTuAsENB9Row Λ FV FT Tab Meta))))))
    (hpV : P[pV]? = some (sr2lake3sStBody fpV (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI).length))
    (hfpV : P[fpV]? = some (sr2lake3FillBody qV))
    (hqV : P[qV]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuChBVofE (sr2lnkrtTuAsENB9Row Λ FV FT Tab Meta))))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hDR : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsGLRclE (sr2lnkrtTuAsENB9Row Λ FV FT Tab Meta)))) ≤ D)
    (hDV : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuChBVofE (sr2lnkrtTuAsENB9Row Λ FV FT Tab Meta)))) ≤ D)
    (hd : d + 3 < lim.depth)
    -- INV hypotheses
    (hnInv : z.nInv = (numJ / nPJ + 1) * nPv)
    (hpZ : P[pZ]? = some (sr2lake3sStBody fpZ 4))
    (hfpZ : P[fpZ]? = some (sr2lake3FillBody qZ))
    (hqZ : P[qZ]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (.c 0)))
    (hDZ : 3 + sr2lnkrexDep (.c 0) ≤ D)
    (hpJ : P[pJ]? = some (sr2lnkrtTuSvBody q1 q2))
    (hq1 : P[q1]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuJiAdE))
    (hq2 : P[q2]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuJiValE))
    (hDJ1 : 3 + sr2lnkrexDep sr2lnkrtTuJiAdE ≤ D) (hDJ2 : 3 + sr2lnkrexDep sr2lnkrtTuJiValE ≤ D)
    (hnP : 1 ≤ nPJ)
    (hpool0 : ∀ j < numJ, μ0 (POOL + j) = (sr2lnkrtTuJiPv π j : ℤ) ∧ POOL + j < PB ∧
      (POOL + j < B0 ∨ E ≤ POOL + j))
    -- JOF hypotheses
    (hpO : P[pO]? = some (sr2lake3sStBody fpO (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) (sr2lnkrtTuLayOJ B0 z) h.nT 1).length))
    (hfpO : P[fpO]? = some (sr2lake3FillBody qO))
    (hqO : P[qO]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsTPChBJofE (sr2lnkrtTuAsENDpIE Tab Meta FA FT Λ FTl OTl sr2lnkrtTuLayK sr2lnkrtTuSlFR sr2lnkrtTuSlnT
          sr2lnkrtTuSlnF sr2lnkrtTuSlnB sr2lnkrtTuSlNB sr2lnkrtTuSlNO sr2lnkrtTuSlnW sr2lnkrtTuSlPA sr2lnkrtTuSlSL
          sr2lnkrtTuSlAO))))))
    (hDO : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsTPChBJofE (sr2lnkrtTuAsENDpIE Tab Meta FA FT Λ FTl OTl sr2lnkrtTuLayK sr2lnkrtTuSlFR sr2lnkrtTuSlnT
          sr2lnkrtTuSlnF sr2lnkrtTuSlnB sr2lnkrtTuSlNB sr2lnkrtTuSlNO sr2lnkrtTuSlnW sr2lnkrtTuSlPA sr2lnkrtTuSlSL
          sr2lnkrtTuSlAO)))) ≤ D)
    -- the procedure
    (hbody : P[pB]? = some (sr2lnkrtTuAsTP14BBody pR pV pZ pJ pO))
    (x0 : ℤ) (args : List ℤ)
    (hargs : args = x0 :: sr2lnkrtTuAsTP14BA PB B0 z (sr2lnkrtTuAsGXHx h ex) (off h.nT) (pj h.nT) numJ nPJ nPv POOL) :
    Meets lim P pB d args μ
      ((sr2lake3sStArgs (sr2lnkrtTuLayRCL B0 z) (h.nI * off h.nT) B0 PB (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI)).length + 2 +
        sr2lnkrtTuAsENGTR Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV nb Zb off +
      ((sr2lake3sStArgs (sr2lnkrtTuLayVOF B0 z) (h.nI * off h.nT) B0 PB (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI)).length + 2 +
        sr2lnkrtTuAsENBFrTV Λ FV FT Tab Meta h ks Dm Rm Wm wm wmV nb Zb off +
      ((sr2lake3sStArgs (sr2lnkrtTuLayINV B0 z) ((numJ / nPJ + 1) * nPv) B0 PB [POOL, numJ, nPJ, nPv]).length + 2 +
        sr2lnkrtTuChBInvZT ((numJ / nPJ + 1) * nPv) +
      (([(sr2lnkrtTuLayINV B0 z : ℤ), (numJ : ℤ), (B0 : ℤ), (PB : ℤ)] : List ℤ).length + 2 +
        sr2lnkrtTuXsT numJ (sr2lnkrtTuJiAdT numJ nPJ) +
      ((sr2lake3sStArgs (sr2lnkrtTuLayJOF B0 z) (1 * pj h.nT) B0 PB (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) (sr2lnkrtTuLayOJ B0 z) h.nT 1)).length
        + 2 + sr2lnkrtTuAsENBFrTO Λ FA FT Tab Meta FTl OTl h ks Dm Rm Wm wm wmV wf nbO Zb pj + 2)))))
      (fun r μ' => r = 0 ∧ Sr2lnkrtTuChBPost PB D B0 E μ0 μ' h z off noff pj qf xv κv bv lv dw k1 mkT mkX wd nd cr cn cj
        (sr2lnkrtTuAsGL4RclV Λ FV FT Tab Meta h ks dg mkT mkX xv κv bv wd c2 off lamx)
        (sr2lnkrtTuChBFrVofV Λ FV FT Tab Meta h ks dg mkX xv κv bv wd c2 off)
        (sr2lnkrtTuChBFrInv π nPJ)
        (sr2lnkrtTuChBFrJofV (sr2lnkrtTuChBFrInv π nPJ) Λ FA FT Tab Meta FTl OTl h ks dg lv k1 nd) ∧ sr2lnkrtTuAsASMCFr PB B0 z μ μ')
  := by
  subst hlim hword
  have hnT : h.nT = z.nT := by rw [hh]; rfl
  have hoff : off h.nT = totW := by rw [← hzW]; exact Po.offEnd
  have hnoff : noff h.nT = totN := by rw [← hzN]; exact Po.noffEnd
  have hpjE : pj h.nT = totJ := by rw [← hzJ]; exact Po.pjEnd
  have hcl : ∀ (y : ℕ → ℕ) (τ : ℕ), τ < h.nT → sr2lnkrtTuChB8Cl h.nT y τ = y τ := by
    intro y τ hτ; simp [sr2lnkrtTuChB8Cl, hτ]
  have hnW' : h.nW = 3 * h.nB := by rw [hh]; exact hnW
  have hWM : ((lim.space + 4000 * (4 * M ^ 3) : ℕ) : ℤ) ≤ lim.word := by rw [← hZb]; exact B.hW
  have hT1M : T1 ≤ 4 * M ^ 3 := by rw [← hZb]; exact hT1Z
  have hrclW : ∀ τ < h.nT, ∀ ρ < off (τ + 1) - off τ, ∀ f < h.nI,
      ((sr2lnkrtTuAsGL4RclV Λ FV FT Tab Meta h ks dg mkT mkX xv κv bv wd c2 off lamx τ ρ f : ℕ) : ℤ) ≤ lim.word :=
    fun τ _ ρ _ f _ => sr2lnkrtTuAsTQ_hrclW A hWM hPV1 hc2 hbb hmkT hLamT hT1M τ ρ f
  have hRv1 : ∀ τ < h.nT, ∀ ρ < off (τ + 1) - off τ, ∀ f < h.nI,
      ((sr2lnkrtTuChB7RvC Λ FV FT Tab Meta h ks dg (sr2lnkrtTuChB8Fl h.nI mkX)
          (sr2lnkrtTuChB8Cl h.nT xv) (sr2lnkrtTuChB8Cl h.nT κv) (sr2lnkrtTuChB8Cl h.nT bv) wd c2 off h.nT h.nI
          τ ρ f + 1 : ℕ) : ℤ) ≤ lim.word :=
    fun τ _ ρ _ f _ => sr2lnkrtTuAsTLD_hRv1 A hWM hPV1 hc2 τ ρ f
  have hexW : ∀ i < 64, ((ex i : ℕ) : ℤ) ≤ lim.word := fun i hi =>
    sr2lnkrtTuAsB_cast B.hW (by have := hexS i hi; omega)
  have hvW0 : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h h.O h.nT h.nI s : ℕ) : ℤ) ≤ lim.word := by
    subst hh
    exact N.hvW (off := sr2lnkrtTuLayOW B0) (m := z.nT) (dv := z.nI)
      ((sr2lnkrtTuAsF_lay_le B0 z).1.trans N.aE) N.znT N.znI
  have hvWO0 : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h (sr2lnkrtTuLayOJ B0 z) h.nT 1 s : ℕ) : ℤ) ≤ lim.word := by
    subst hh
    exact N.hvW (off := sr2lnkrtTuLayOJ B0 z) (m := z.nT) (dv := 1)
      ((sr2lnkrtTuAsF_lay_le B0 z).2.2.1.trans N.aE) N.znT N.one
  have hvW := sr2lnkrtTuAsGX_hvW (fun s hs => hvW0 s (by simp only [sr2lnkrtTuLayK]; omega)) hexW
  have hvWO := sr2lnkrtTuAsGX_hvW (fun s hs => hvWO0 s (by simp only [sr2lnkrtTuLayK]; omega)) hexW
  have hBq : ∀ τ < h.nT, off (τ + 1) - off τ ≤ Zb := fun τ hτ => by
    have h1 : off (τ + 1) ≤ off h.nT := Po.offMono (by omega)
    have := B.zW; omega
  have hBn : h.nR ≤ Zb := B.znR
  have hBP : h.PV ≤ Zb := B.zPV
  have hW16 : 16 * (Zb + Zb + 2) ≤ lim.space + 4000 * Zb := by have := B.one; omega
  have hρB : ∀ τ < h.nT, ∀ ρ < pj (τ + 1) - pj τ, ρ ≤ Zb := fun τ hτ ρ hρ => by
    have h1 : pj (τ + 1) ≤ pj h.nT := Po.pjMono (by omega)
    have := B.zJ; omega
  have hSB : h.SL ≤ Zb := B.zSL
  have hAB : h.AO ≤ Zb := B.zAO
  have hdl : ∀ τ < h.nT, ∀ ρ < pj (τ + 1) - pj τ,
      sr2lnkrtTuChB12Dp Λ FA FT Tab Meta FTl OTl h ks dg (sr2lnkrtTuChB8Cl h.nT lv) (sr2lnkrtTuChB8Cl h.nT k1) nd τ ρ
        < h.nPv → ρ % h.SL * h.nPv + sr2lnkrtTuChB12Dp Λ FA FT Tab Meta FTl OTl h ks dg
          (sr2lnkrtTuChB8Cl h.nT lv) (sr2lnkrtTuChB8Cl h.nT k1) nd τ ρ < z.nInv := by
    intro τ hτ ρ hρ hdp
    have hSLh : h.SL = SL := by rw [hh]; rfl
    have hnPvh : h.nPv = nPv := by rw [hh]; rfl
    have hSLle : h.SL ≤ numJ / nPJ + 1 := by rw [hSLh, hSLeq]
    rw [hnPvh] at hdp ⊢
    exact Sr2lnkrtTuBNum.hdl' hSLle hnInv (Nat.mod_lt _ (by omega)) hdp
  have R := sr2lnkrtTuAsTS_B7I B (off := off) (mkx := sr2lnkrtTuChB8Fl h.nI mkX) (xv := sr2lnkrtTuChB8Cl h.nT xv)
    (κv := sr2lnkrtTuChB8Cl h.nT κv) (bv := sr2lnkrtTuChB8Cl h.nT bv) (lv := sr2lnkrtTuChB8Cl h.nT lv) (wd := wd) (c2 := c2)
    hoff HT hJ hnW' hPV1 hc2 (fun τ hτ => by rw [hcl _ _ hτ]; exact hxT τ hτ) hmkX
    (fun τ hτ => by rw [hcl _ _ hτ]; exact hlT τ hτ) (fun τ hτ => by rw [hcl _ _ hτ]; exact hbb τ hτ)
    (fun τ hτ => by rw [hcl _ _ hτ]; exact hκF τ hτ) hwl hwlV hdD wdW
  have R12 := sr2lnkrtTuAsTS_B12I B (noff := noff) (pj := pj) (cn := cn) (cj := cj)
    (xv := sr2lnkrtTuChB8Cl h.nT lv) (κv := sr2lnkrtTuChB8Cl h.nT k1) (bv := sr2lnkrtTuChB8Cl h.nT bv) (nd := nd)
    hnoff hpjE HT hJ hnW' hSL1 hAO1 hcj (fun τ hτ => by rw [hcl _ _ hτ]; exact hlT τ hτ)
    (fun τ hτ => by rw [hcl _ _ hτ]; exact hk1F τ hτ) (fun τ hτ => by rw [hcl _ _ hτ]; exact hbb τ hτ)
    hwl hwlA hdD hFTl hOTl ndW
  have hnbZ : nb ≤ 2 * Zb := by
    have := B.znIW; have := B.znI; rw [hnbE]; omega
  have hnbOZ : nbO ≤ Zb + 1 := by
    have := B.zJ; rw [hnbOE]; omega
  have hZ1 := B.one
  have hWR : 16 * (Wm + 2 ^ wmV + 2) ≤ lim.space + 4000 * Zb := by
    have := B.one; have := B.zWm; have := B.z2wmV; omega
  have hWA : 16 * ((Wm + Dm) + 2 ^ wmV + 2) ≤ lim.space + 4000 * Zb := by
    have := B.one; have := B.zWm; have := B.z2wmV; have := B.zDm; omega
  have cst : ∀ x : ℕ, x ≤ lim.space + 4000 * Zb → (x : ℤ) ≤ lim.word := fun x hx => sr2lnkrtTuAsB_cast B.hW hx
  have haMKT := B.aMKT
  have hLBM : max (ex 37) h.MKT + h.nF * h.nI + 2 * T1 + 2 * h.nTg + h.nF + 2 * h.nI + 10 ≤ lim.space + 4000 * Zb := by
    have := B.one; have := B.znFI; have := B.znTg; have := B.znF; have := B.znI
    omega
  have hnb1 : h.nI * off h.nT ≤ nb := by rw [hoff, hnbE]; omega
  have hnb2 : h.nI ≤ nb := by rw [hnbE]; omega
  have hnbO1 : 1 * pj h.nT ≤ nbO := by rw [hpjE, hnbOE]; omega
  have hnbO2 : 1 ≤ nbO := by rw [hnbOE]; omega
  have hnbO3 : pj h.nT ≤ nbO := by rw [hpjE, hnbOE]; omega
  have hWn : ((lim.space + 16 * (2 * nb + h.nT + 8) : ℕ) : ℤ) ≤ lim.word := cst _ (by have := B.znT; omega)
  have hWnO : ((lim.space + 16 * (2 * nbO + h.nT + 8) : ℕ) : ℤ) ≤ lim.word := cst _ (by have := B.znT; omega)
  exact sr2lnkrtTuAsASMCENGB_meets hh ex C hsp hsw Po R R12 lamx hmkT hLamT (B.hbig2 hT1Z)
    (le_trans hT1Z (by omega)) hLBM hLS hLK hLμ hrclW hMK hRv1 hpR hfpR hqR hpV hfpV hqV hdiv hpow hlog hnb1
    hDR hDV hd hvW hBq hBn hBP hW16 hWR hWn π hnInv hpZ hfpZ hqZ hDZ hpJ hq1 hq2 hDJ1 hDJ2 B.hnJ hnP B.hWJ hpool0 hdl
    hpO hfpO hqO hnbO1 hnbO2 hnbO3 hDO hvWO hWnO hρB hSB hAB hW16 hWA hbody x0 args hargs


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
# TP14h: local-argument copy of `TQ3b` (chain B wrapper); `hbody` is `TP14BBody`, `hargs` the local frame. Agent TP14.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option linter.unusedVariables false

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem sr2lnkrtTuAsASMC_ebchain {S0 : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S0 L)
    (nc : ℕ) (om : Sr2lnkxOm L nc) {η : ℚ} {N : ℕ} {es : List ℕ}
    (hnc : 0 < nc) (hη : 0 ≤ η) (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) (hdom : S0.dom (es.map (srExchRate N)))
    {numR numI numJ w nP nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (lst : List (Sr2lcEdge numR numJ nPv))
    (φ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es) →
      Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es))
    {lim : Limits} {P : Program} {d pB : ℕ}
    {pR fpR qR pV fpV qV pZ fpZ qZ pJ q1 q2 pO fpO qO iDiv iPow iLog D : ℕ}
    {PB B0 E : ℕ} {μ0 μ : ℕ → ℤ} {z : Sr2lnkrtTuSz} {h : Sr2lnkrtTuHv}
    {P0 FR nF nB PV PA SL AO EDGE POOL nE nI : ℕ} {cn : ℕ → ℕ}
    (hz : z = (sr2lnkrtTuAsPSz (sr2lnktLab (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F 0 (L.np - 1) nP) cn nE nB nI nF numJ nP nPv ((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es))))
    (hh : h = (sr2lnkrtTuLayHv B0 z P0 (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc FR nF nB PV PA SL AO nPv EDGE POOL numR)) (ex : ℕ → ℕ)
    (hPV : PV = (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es))
    (hSL : SL = sr2lvgSL numJ nP) (hAO : AO = sr2lnktAO (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) nPv)
    {dg : ℕ → ℕ} (C : Sr2lnkrtTuCtx (sr2lnkrtTuAsASMΛt L) lim.word lim.space PB D B0 E μ0 h (sr2lnkreΓ hk hL nc om η N es).ks dg (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)))
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    {off noff pj cr cj : ℕ → ℕ} {qf dw : ℕ → ℕ} {mkT mkX : ℕ → ℕ → ℕ}
    {wd0 nd0 : ℕ → ℕ → ℕ → ℕ → ℕ}
    (Po : Sr2lnkrtTuChAPost PB D B0 E μ0 μ h z off noff pj qf (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf)
      (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf)
      dw (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) mkT mkX wd0 nd0 cr cn cj)
    (hcrL : cr = ((sr2lnktLab (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F 0 (L.np - 1) nP)).cR) (hcjL : cj = ((sr2lnktLab (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F 0 (L.np - 1) nP)).cJ)
    (hcnL : ∀ τ < h.nT, cn τ = 2 ^ (sr2lnktNS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card)
    (hnF : nF = (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es))
    (hmkXE : ∀ κ g, mkX κ g = (sr2lnkreZ hk hL nc om η N es).tagIx (sr2lnksT L nc η N es) (sr2lnktMk (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) κ g))
    (hw : ∀ τ < h.nT, ∀ ρ < off (τ + 1) - off τ, ∀ β < h.nB, ∀ k < 3,
      wd0 τ ρ β k = sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ)) τ ρ (3 * β + k))
    (hn : ∀ τ < h.nT, ∀ ρ < noff (τ + 1) - noff τ, ∀ β < h.nB, ∀ k < 3,
      nd0 τ ρ β k = sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ)) τ ρ (3 * β + k))
    {FTl OTl : List ℕ} (hFTn : FTl.length = L.nb) (hOTn : OTl.length = L.nb)
    (hFTg : ∀ g < L.nb, FTl.getD g 0 = (sr2lnkreΓ hk hL nc om η N es).fT g) (hOTg : ∀ g < L.nb, OTl.getD g 0 = (sr2lnkreΓ hk hL nc om η N es).oT g)
    {W : ℤ} {S Zb totW totN totJ : ℕ} {Ds : List Sr2lnkrexE} (hlim : lim.space = S) (hword : lim.word = W)
    (hzW : z.totW = totW) (hzN : z.totN = totN) (hzJ : z.totJ = totJ)
    {nb nbO : ℕ} (hnbE : nb = h.nI * totW + h.nI) (hnbOE : nbO = totJ + 1)
    (B : Sr2lnkrtTuBNum W S Zb (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc) h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) FTl OTl totW totN totJ numJ nP nPv)
    (A : Sr2lnkrtTuAsB4At (N ^ sr2lnkrtTuAsTSK L nc om η) (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc) h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) FTl OTl totW totN totJ numJ nP nPv)
    (hZb : Zb = 4 * (N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3)
    (N' : Sr2lnkrtTuFNum W S Zb B0 P0 (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    (hPV1 : 1 ≤ h.PV) (hSL1 : 1 ≤ h.SL) (hAO1 : 1 ≤ h.AO)
    (lamx : ℕ → ℕ) {T1 : ℕ} (hmkT : ∀ i < h.nF * h.nI, sr2lnkrtTuChB8Fl h.nI mkT i ≤ T1)
    (hLamT : ∀ i, lamx i ≤ T1) (hT1Z : T1 ≤ Zb)
    (hexS : ∀ i < 64, ex i ≤ S)
    (hLS : ex 37 + h.nTg ≤ lim.space)
    (hLK : Sr2lnkrtTuKeep PB D (sr2lnkrtTuLayRCL B0 z) (h.nI * off h.nT) B0 sr2lnkrtTuLayK (ex 37) h.nTg)
    (hLμ : ∀ i < h.nTg, μ (ex 37 + i) = (lamx i : ℤ))
    (hMK : z.nMK = nF * z.nI)
    (hpR : P[pR]? = some (sr2lake3sStBody fpR (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI).length))
    (hfpR : P[fpR]? = some (sr2lake3FillBody qR))
    (hqR : P[qR]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsGLRclE (sr2lnkrtTuAsENB9Row (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc)))))))
    (hpV : P[pV]? = some (sr2lake3sStBody fpV (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI).length))
    (hfpV : P[fpV]? = some (sr2lake3FillBody qV))
    (hqV : P[qV]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuChBVofE (sr2lnkrtTuAsENB9Row (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc)))))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hDR : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsGLRclE (sr2lnkrtTuAsENB9Row (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc))))) ≤ D)
    (hDV : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuChBVofE (sr2lnkrtTuAsENB9Row (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc))))) ≤ D)
    (hd : d + 3 < lim.depth)
    -- INV hypotheses
    (hnInv : z.nInv = (numJ / nP + 1) * nPv)
    (hpZ : P[pZ]? = some (sr2lake3sStBody fpZ 4))
    (hfpZ : P[fpZ]? = some (sr2lake3FillBody qZ))
    (hqZ : P[qZ]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (.c 0)))
    (hDZ : 3 + sr2lnkrexDep (.c 0) ≤ D)
    (hpJ : P[pJ]? = some (sr2lnkrtTuSvBody q1 q2))
    (hq1 : P[q1]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuJiAdE))
    (hq2 : P[q2]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuJiValE))
    (hDJ1 : 3 + sr2lnkrexDep sr2lnkrtTuJiAdE ≤ D) (hDJ2 : 3 + sr2lnkrexDep sr2lnkrtTuJiValE ≤ D)
    (hnP : 1 ≤ nP)
    (hpool0 : ∀ j < numJ, μ0 (POOL + j) = (sr2lnkrtTuJiPv π j : ℤ) ∧ POOL + j < PB ∧
      (POOL + j < B0 ∨ E ≤ POOL + j))
    -- JOF hypotheses
    (hpO : P[pO]? = some (sr2lake3sStBody fpO (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) (sr2lnkrtTuLayOJ B0 z) h.nT 1).length))
    (hfpO : P[fpO]? = some (sr2lake3FillBody qO))
    (hqO : P[qO]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsTPChBJofE (sr2lnkrtTuAsENDpIE (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrtTuAsASMΛt L) FTl OTl sr2lnkrtTuLayK sr2lnkrtTuSlFR sr2lnkrtTuSlnT
          sr2lnkrtTuSlnF sr2lnkrtTuSlnB sr2lnkrtTuSlNB sr2lnkrtTuSlNO sr2lnkrtTuSlnW sr2lnkrtTuSlPA sr2lnkrtTuSlSL
          sr2lnkrtTuSlAO))))))
    (hDO : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsTPChBJofE (sr2lnkrtTuAsENDpIE (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrtTuAsASMΛt L) FTl OTl sr2lnkrtTuLayK sr2lnkrtTuSlFR sr2lnkrtTuSlnT
          sr2lnkrtTuSlnF sr2lnkrtTuSlnB sr2lnkrtTuSlNB sr2lnkrtTuSlNO sr2lnkrtTuSlnW sr2lnkrtTuSlPA sr2lnkrtTuSlSL
          sr2lnkrtTuSlAO)))) ≤ D)
    -- the procedure
    (hbody : P[pB]? = some (sr2lnkrtTuAsTP14BBody pR pV pZ pJ pO))
    (x0 : ℤ) (args : List ℤ)
    (hargs : args = x0 :: sr2lnkrtTuAsTP14BA PB B0 z (sr2lnkrtTuAsGXHx h ex) (off h.nT) (pj h.nT) numJ nP nPv POOL) :
    Meets lim P pB d args μ
      ((sr2lake3sStArgs (sr2lnkrtTuLayRCL B0 z) (h.nI * off h.nT) B0 PB (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI)).length + 2 +
        sr2lnkrtTuAsENGTR (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreTbR L nc) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) nb Zb off +
      ((sr2lake3sStArgs (sr2lnkrtTuLayVOF B0 z) (h.nI * off h.nT) B0 PB (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI)).length + 2 +
        sr2lnkrtTuAsENBFrTV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreTbR L nc) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) nb Zb off +
      ((sr2lake3sStArgs (sr2lnkrtTuLayINV B0 z) ((numJ / nP + 1) * nPv) B0 PB [POOL, numJ, nP, nPv]).length + 2 +
        sr2lnkrtTuChBInvZT ((numJ / nP + 1) * nPv) +
      (([(sr2lnkrtTuLayINV B0 z : ℤ), (numJ : ℤ), (B0 : ℤ), (PB : ℤ)] : List ℤ).length + 2 +
        sr2lnkrtTuXsT numJ (sr2lnkrtTuJiAdT numJ nP) +
      ((sr2lake3sStArgs (sr2lnkrtTuLayJOF B0 z) (1 * pj h.nT) B0 PB (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) (sr2lnkrtTuLayOJ B0 z) h.nT 1)).length
        + 2 + sr2lnkrtTuAsENBFrTO (sr2lnkrtTuAsASMΛt L) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) FTl OTl h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreTbR L nc) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) nbO Zb pj + 2)))))
      (fun r μ' => r = 0 ∧ Sr2lnkrtTuChBPost PB D B0 E μ0 μ' h z off noff pj qf (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) dw (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) mkT mkX (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) (fun τ ρ β k => sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) cr cn cj
        (sr2lnkrtTuAsGL4RclV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks dg mkT mkX (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card) off lamx)
        (sr2lnkrtTuChBFrVofV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks dg mkX (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card) off)
        (sr2lnkrtTuChBFrInv π nP)
        (sr2lnkrtTuChBFrJofV (sr2lnkrtTuChBFrInv π nP) (sr2lnkrtTuAsASMΛt L) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) FTl OTl h (sr2lnkreΓ hk hL nc om η N es).ks dg (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k))) ∧ sr2lnkrtTuAsASMCFr PB B0 z μ μ')
  := by
  have hN1 : 1 ≤ N := by
    have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
    have : 1 ≤ sr2lnkK L * sr2lnkBp L nc := Nat.mul_pos (sr2lnkK_pos L) hbp
    exact le_trans (Nat.one_le_two_pow) hN
  have hN2 : 2 ≤ N := by
    have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
    have : 1 ≤ sr2lnkK L * sr2lnkBp L nc := Nat.mul_pos (sr2lnkK_pos L) hbp
    exact le_trans (by calc 2 = 2 ^ 1 := rfl
                         _ ≤ _ := Nat.pow_le_pow_right two_pos this) hN
  have eSL : h.SL = SL := by rw [hh]; rfl
  have eAO : h.AO = AO := by rw [hh]; rfl
  have ePV : h.PV = PV := by rw [hh]; rfl
  have enR : h.nR = numR := by rw [hh]; rfl
  have enF : h.nF = nF := by rw [hh]; rfl
  have enTg : h.nTg = (sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es) := by rw [hh, hz]; rfl
  have hnW : z.nW = 3 * nB := by rw [hz]; rfl
  have hSLeq : SL = numJ / nP + 1 := by rw [hSL]; rfl
  have hc2Z := fun {c : ℕ} (hc : 2 ^ c ≤ 2 ^ (sr2lnkreΓ hk hL nc om η N es).nktNPos (sr2lnksT L nc η N es)) => sr2lnkrtTuAsTFB_c2Z hk hL nc om hnc hη hN hdom hZb hc
  have hGpos : 0 < sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es) := by
    rw [sr2lnks_G]; exact hL.nb_pos
  have hwdW := fun f s g c k (hg : g < sr2lnklG (sr2lnksEnt L (sr2lnkpN L nc) nc η N es)) hk3 =>
    sr2lnkrtTuAsTLB_wdW hk hL nc om (η := η) (N := N) (es := es) f s g c k (by rw [sr2lnks_G] at hg; exact hg) hk3
  have Po' := sr2lnkrtTuAsTLF_post_congr Po hw hn
  have hTb : sr2lnkreTbK L nc om 0 ≤ N ^ sr2lnkrtTuAsTSK L nc om η :=
    (sr2lnkrtTuAsTS_pow_ge hN2).trans (Nat.pow_le_pow_right hN1 (by unfold sr2lnkrtTuAsTSK; omega))
  have hT : sr2lnkreTbW L nc om ≤ sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es) := by
    unfold sr2lnkrtTuAsTSWm; omega
  have HT := sr2lnkrtTuAsTS_HT L nc om (S := S) A.zDm A.zWm hTb hT A.one
  unfold sr2lnkrtTuAsB4Zb at HT
  rw [← hZb] at HT
  refine sr2lnkrtTuAsASMCEBchain (d := d) (π := π) (nPJ := nP) (numJ := numJ) (pB := pB) (pR := pR) (fpR := fpR) (qR := qR) (pV := pV) (fpV := fpV) (qV := qV) (pZ := pZ) (fpZ := fpZ) (qZ := qZ) (pJ := pJ) (q1 := q1) (q2 := q2) (pO := pO) (fpO := fpO) (qO := qO) (iDiv := iDiv) (iPow := iPow) (iLog := iLog) (Tab := sr2lnkrfTab L nc om) (Meta := sr2lnkrfMeta L nc) (FV := sr2lnkreFV L nc) (FT := sr2lnkreFT L nc) (FA := sr2lnkreFA L nc) (FTl := FTl) (OTl := OTl) (Rm := sr2lnkreTbR L nc) (wm := sr2lnkreWm L nc) (wmV := sr2lnkreWm L nc) (wf := sr2lnkreWm L nc) (nb := nb) (nbO := nbO) (Wm := sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (Dm := sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (M := N ^ sr2lnkrtTuAsTSK L nc om η) (W := W) (S := S) (Zb := Zb) (totW := totW) (totN := totN) (totJ := totJ) (Ds := Ds) (T1 := T1) (c2 := fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
      ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
      (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ))
      (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
        ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
        (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ))
        inst π F τ).1
      (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
        ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
        (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ))
        inst π F τ).2.1
      (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
        ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
        (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ))
        inst π F τ).2.2.1).card)
    hh ex C hsp hsw Po' hlim hword hzW hzN hzJ hnbE hnbOE B A hZb
    (fun τ _ => hc2Z (sr2lnkrtTuAsB4_RS_pow (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) _ _ _)) hSLeq N' HT (le_of_eq (by rw [sr2lnkrtTuAsASMΛt_G, sr2lnkreΛ_G])) hnW hPV1 hSL1 hAO1
    ?hc2 ?hcj ?hxT ?hmkX ?hlT ?hbb ?hκF ?hk1F
    (fun y hy => sr2lnkreFT_le nc hy) (fun y hy => sr2lnkreFV_le nc hy) (fun y hy => sr2lnkreFA_le nc hy) ?hdD
    (sr2lnkrtTuAsTFB_hFl hk hL nc om hFTn hFTg) (sr2lnkrtTuAsTFB_hOl hk hL nc om hOTn hOTg)
    (fun τ ρ β k => sr2lnkrtTuAsTLD_wr_le hGpos hwdW _ _ _ _ _) (fun τ ρ β k => sr2lnkrtTuAsTLD_nr_le hGpos hwdW _ _ _ _ _)
    lamx hmkT hLamT hT1Z hexS hLS hLK hLμ hMK
    hpR hfpR hqR hpV hfpV hqV hdiv hpow hlog hDR hDV hd hnInv hpZ hfpZ hqZ hDZ hpJ hq1 hq2 hDJ1 hDJ2 hnP hpool0
    hpO hfpO hqO hDO hbody x0 args hargs
  case hc2 =>
    intro τ hτ
    refine sr2lnkrtTuAsTLD_hc2 (k := fun τ => (sr2lnktRS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
      ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
      (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ))
      (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
        ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
        (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ))
        inst π F τ).1
      (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
        ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
        (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ))
        inst π F τ).2.1
      (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es)
        ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)
        (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ))
        inst π F τ).2.2.1).card) (nR := h.nR) (PV := h.PV) Po.offStep ?_ τ hτ
    intro τ' _
    rw [hcrL, enR, ePV, hPV]
    rfl
  case hcj =>
    intro τ hτ
    rw [hcjL, eSL, eAO, hSL, hAO, hcnL τ hτ]
    rfl
  case hxT => exact fun τ _ => by rw [enTg]; exact sr2lnkrtTuAsTLD_hxT (lst := lst) (qf := qf) _ _ rfl τ
  case hmkX => exact fun i _ => by rw [enTg]; exact sr2lnkrtTuAsTLD_hmkX _ _ rfl mkX hmkXE i
  case hlT => exact fun τ _ => by rw [enTg]; exact sr2lnkrtTuAsTLD_hlT (lst := lst) (qf := qf) (π := π) _ _ rfl τ
  case hbb => exact fun τ _ => sr2lnkrtTuAsTLD_hbb _ _ _ _ _ τ
  case hκF => exact fun τ _ => by rw [enF]; exact sr2lnkrtTuAsTLD_hκF (lst := lst) (qf := qf) _ _ hnF τ
  case hk1F => exact fun τ _ => by rw [enF]; exact sr2lnkrtTuAsTLD_hk1F (lst := lst) (qf := qf) (π := π) _ _ hnF τ
  case hdD =>
    refine sr2lnkrtTuAsTS_hdD ?_
    rw [enTg]
    unfold sr2lnkrtTuAsTSDm
    rw [sr2lnkre_nTag_prod hk hL nc om η N es]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# TP14i: local-argument copy of `TQ3c` (chain B wrapper); `hbody` is `TP14BBody`, `hargs` the local frame. Agent TP14.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option linter.unusedVariables false

set_option maxHeartbeats 16000000 in
theorem sr2lnkrtTuAsASMC_etoB
    {S0 : Sr2NodeSpec}
    {L : Sr2LaySpec}
    (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S0 L)
    (nc : ℕ)
    (om : Sr2lnkxOm L nc)
    {η : ℚ}
    {N : ℕ}
    {es : List ℕ}
    (hnc : 0 < nc)
    (hη : 0 ≤ η)
    (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N)
    (hdom : S0.dom (es.map (srExchRate N)))
    {numR numI numJ w nP nPv : ℕ}
    (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv)
    (lst : List (Sr2lcEdge numR numJ nPv))
    (φ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es) →
      Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es))
    {lim : Limits}
    {P : Program}
    {d pB : ℕ}
    {pR fpR qR pV fpV qV pZ fpZ qZ pJ q1 q2 pO fpO qO iDiv iPow iLog D : ℕ}
    {PB B0 E : ℕ}
    {μ0 : ℕ → ℤ}
    {z : Sr2lnkrtTuSz}
    {h : Sr2lnkrtTuHv}
    {P0 FR nF nB PV PA SL AO EDGE POOL nE nI : ℕ}
    (Q : Sr2lnkrtTuAsTLFDat) {tau : ℕ → ℕ}
    (hz : z = (sr2lnkrtTuAsPSz (sr2lnktLab (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F 0 (L.np - 1) nP) Q.cn nE nB nI nF numJ nP nPv ((sr2lnkreZ hk hL nc om η N es).nTag (sr2lnksT L nc η N es))))
    (hh : h = (sr2lnkrtTuLayHv B0 z P0 (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc FR nF nB PV PA SL AO nPv EDGE POOL numR))
    (ex : ℕ → ℕ)
    (hPV : PV = (sr2lnkreΓ hk hL nc om η N es).PV (sr2lnksT L nc η N es))
    (hSL : SL = sr2lvgSL numJ nP)
    (hAO : AO = sr2lnktAO (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) nPv)
    {dg : ℕ → ℕ}
    (C : Sr2lnkrtTuCtx (sr2lnkrtTuAsASMΛt L) lim.word lim.space PB D B0 E μ0 h (sr2lnkreΓ hk hL nc om η N es).ks dg (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)))
    (hsp : PB + D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hcrL : Q.cr = ((sr2lnktLab (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F 0 (L.np - 1) nP)).cR)
    (hcjL : Q.cj = ((sr2lnktLab (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F 0 (L.np - 1) nP)).cJ)
    (hcnL : ∀ τ < h.nT, Q.cn τ = 2 ^ (sr2lnktNS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card)
    (hnF : nF = (sr2lnkreZ hk hL nc om η N es).nFam (sr2lnksT L nc η N es))
    {FTl OTl : List ℕ}
    (hFTn : FTl.length = L.nb)
    (hOTn : OTl.length = L.nb)
    (hFTg : ∀ g < L.nb, FTl.getD g 0 = (sr2lnkreΓ hk hL nc om η N es).fT g)
    (hOTg : ∀ g < L.nb, OTl.getD g 0 = (sr2lnkreΓ hk hL nc om η N es).oT g)
    {W : ℤ}
    {S Zb totW totN totJ : ℕ}
    {Ds : List Sr2lnkrexE}
    (hlim : lim.space = S)
    (hword : lim.word = W)
    (hzW : z.totW = totW)
    (hzN : z.totN = totN)
    (hzJ : z.totJ = totJ)
    {nb nbO : ℕ}
    (hnbE : nb = h.nI * totW + h.nI)
    (hnbOE : nbO = totJ + 1)
    (B : Sr2lnkrtTuBNum W S Zb (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc) h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) FTl OTl totW totN totJ numJ nP nPv)
    (A : Sr2lnkrtTuAsB4At (N ^ sr2lnkrtTuAsTSK L nc om η) (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc) h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) FTl OTl totW totN totJ numJ nP nPv)
    (hZb : Zb = 4 * (N ^ sr2lnkrtTuAsTSK L nc om η) ^ 3)
    (N' : Sr2lnkrtTuFNum W S Zb B0 P0 (sr2lnksT L nc η N es) (sr2lnkreΓ hk hL nc om η N es).Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    (hPV1 : 1 ≤ h.PV)
    (hSL1 : 1 ≤ h.SL)
    (hAO1 : 1 ≤ h.AO)
    (lamx : ℕ → ℕ)
    {T1 : ℕ}
    (hLamT : ∀ i, lamx i ≤ T1)
    (hT1Z : T1 ≤ Zb)
    (hexS : ∀ i < 64, ex i ≤ S)
    (hLS : ex 37 + h.nTg ≤ lim.space)
    (hLK : Sr2lnkrtTuKeep PB D (sr2lnkrtTuLayRCL B0 z) (h.nI * sr2lnkrtTuXpV Q.cr (fun _ => 1) h.nT) B0 sr2lnkrtTuLayK (ex 37) h.nTg)
    (hMK : z.nMK = nF * z.nI)
    (hQx : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Q.xv qf = sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf)
    (hQk : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Q.κv qf = sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf)
    (hQb : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Q.bv qf = sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf)
    (hQl : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Q.lv qf = sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf)
    (hQ1 : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → Q.k1 qf = sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf)
    (hQw : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → ∀ τ < h.nT, ∀ ρ < (sr2lnkrtTuXpV Q.cr fun _ => 1) (τ + 1) - (sr2lnkrtTuXpV Q.cr fun _ => 1) τ, ∀ β < h.nB, ∀ k < 3,
      Q.wV qf τ ρ (3 * β + k) = sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ)) τ ρ (3 * β + k))
    (hQn : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → ∀ τ < h.nT, ∀ ρ < (sr2lnkrtTuXpV Q.cn fun _ => 1) (τ + 1) - (sr2lnkrtTuXpV Q.cn fun _ => 1) τ, ∀ β < h.nB, ∀ k < 3,
      Q.nV qf τ ρ (3 * β + k) = sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ)) τ ρ (3 * β + k))
    (hQmk : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → ∀ κ g, Q.mkX qf κ g = (sr2lnkreZ hk hL nc om η N es).tagIx (sr2lnksT L nc η N es) (sr2lnktMk (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) κ g))
    (hmkTq : ∀ qf, sr2lnkrtTuAsTFBV z tau qf → ∀ i < h.nF * h.nI, sr2lnkrtTuChB8Fl h.nI (Q.mkT qf) i ≤ T1)
    (hpR : P[pR]? = some (sr2lake3sStBody fpR (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI).length))
    (hfpR : P[fpR]? = some (sr2lake3FillBody qR))
    (hqR : P[qR]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsGLRclE (sr2lnkrtTuAsENB9Row (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc)))))))
    (hpV : P[pV]? = some (sr2lake3sStBody fpV (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI).length))
    (hfpV : P[fpV]? = some (sr2lake3FillBody qV))
    (hqV : P[qV]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuChBVofE (sr2lnkrtTuAsENB9Row (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc)))))))
    (hdiv : P[iDiv]? = some srDivNatBody)
    (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hDR : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsGLRclE (sr2lnkrtTuAsENB9Row (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc))))) ≤ D)
    (hDV : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuChBVofE (sr2lnkrtTuAsENB9Row (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc))))) ≤ D)
    (hd : d + 3 < lim.depth)
    (hnInv : z.nInv = (numJ / nP + 1) * nPv)
    (hpZ : P[pZ]? = some (sr2lake3sStBody fpZ 4))
    (hfpZ : P[fpZ]? = some (sr2lake3FillBody qZ))
    (hqZ : P[qZ]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (.c 0)))
    (hDZ : 3 + sr2lnkrexDep (.c 0) ≤ D)
    (hpJ : P[pJ]? = some (sr2lnkrtTuSvBody q1 q2))
    (hq1 : P[q1]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuJiAdE))
    (hq2 : P[q2]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuJiValE))
    (hDJ1 : 3 + sr2lnkrexDep sr2lnkrtTuJiAdE ≤ D)
    (hDJ2 : 3 + sr2lnkrexDep sr2lnkrtTuJiValE ≤ D)
    (hnP : 1 ≤ nP)
    (hpool0 : ∀ j < numJ, μ0 (POOL + j) = (sr2lnkrtTuJiPv π j : ℤ) ∧ POOL + j < PB ∧
      (POOL + j < B0 ∨ E ≤ POOL + j))
    (hpO : P[pO]? = some (sr2lake3sStBody fpO (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) (sr2lnkrtTuLayOJ B0 z) h.nT 1).length))
    (hfpO : P[fpO]? = some (sr2lake3FillBody qO))
    (hqO : P[qO]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsTPChBJofE (sr2lnkrtTuAsENDpIE (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrtTuAsASMΛt L) FTl OTl sr2lnkrtTuLayK sr2lnkrtTuSlFR sr2lnkrtTuSlnT
          sr2lnkrtTuSlnF sr2lnkrtTuSlnB sr2lnkrtTuSlNB sr2lnkrtTuSlNO sr2lnkrtTuSlnW sr2lnkrtTuSlPA sr2lnkrtTuSlSL
          sr2lnkrtTuSlAO))))))
    (hDO : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsTPChBJofE (sr2lnkrtTuAsENDpIE (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrtTuAsASMΛt L) FTl OTl sr2lnkrtTuLayK sr2lnkrtTuSlFR sr2lnkrtTuSlnT
          sr2lnkrtTuSlnF sr2lnkrtTuSlnB sr2lnkrtTuSlNB sr2lnkrtTuSlNO sr2lnkrtTuSlnW sr2lnkrtTuSlPA sr2lnkrtTuSlSL
          sr2lnkrtTuSlAO)))) ≤ D)
    (hbody : P[pB]? = some (sr2lnkrtTuAsTP14BBody pR pV pZ pJ pO))
    (x0 : ℤ) (args : List ℤ)
    (hargs : args = x0 :: sr2lnkrtTuAsTP14BA PB B0 z (sr2lnkrtTuAsGXHx h ex) (sr2lnkrtTuXpV Q.cr (fun _ => 1) h.nT) (sr2lnkrtTuXpV Q.cj (fun _ => 1) h.nT) numJ nP nPv POOL)
    :
    ∀ (r0 : ℤ) (μ' : ℕ → ℤ), (∀ i < h.nTg, μ' (ex 37 + i) = (lamx i : ℤ)) → (r0 = 0 ∧ ∃ qf : ℕ → ℕ, (∀ τ < z.nT, qf τ < z.nE ∧ tau (qf τ) = τ) ∧ (∀ τ, z.nT ≤ τ → qf τ = 0) ∧
        Sr2lnkrtTuChAPost PB D B0 E μ0 μ' h z
          (sr2lnkrtTuXpV Q.cr fun _ => 1) (sr2lnkrtTuXpV Q.cn fun _ => 1) (sr2lnkrtTuXpV Q.cj fun _ => 1)
          qf (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) (Q.k1 qf) (Q.mkT qf) (Q.mkX qf)
          (fun τ ρ β k => Q.wV qf τ ρ (3 * β + k)) (fun τ ρ β k => Q.nV qf τ ρ (3 * β + k)) Q.cr Q.cn Q.cj) →
    Meets lim P pB d args μ'
      ((sr2lake3sStArgs (sr2lnkrtTuLayRCL B0 z) (h.nI * (sr2lnkrtTuXpV Q.cr fun _ => 1) h.nT) B0 PB (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI)).length + 2 +
        sr2lnkrtTuAsENGTR (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreTbR L nc) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) nb Zb (sr2lnkrtTuXpV Q.cr fun _ => 1) +
      ((sr2lake3sStArgs (sr2lnkrtTuLayVOF B0 z) (h.nI * (sr2lnkrtTuXpV Q.cr fun _ => 1) h.nT) B0 PB (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI)).length + 2 +
        sr2lnkrtTuAsENBFrTV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreTbR L nc) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) nb Zb (sr2lnkrtTuXpV Q.cr fun _ => 1) +
      ((sr2lake3sStArgs (sr2lnkrtTuLayINV B0 z) ((numJ / nP + 1) * nPv) B0 PB [POOL, numJ, nP, nPv]).length + 2 +
        sr2lnkrtTuChBInvZT ((numJ / nP + 1) * nPv) +
      (([(sr2lnkrtTuLayINV B0 z : ℤ), (numJ : ℤ), (B0 : ℤ), (PB : ℤ)] : List ℤ).length + 2 +
        sr2lnkrtTuXsT numJ (sr2lnkrtTuJiAdT numJ nP) +
      ((sr2lake3sStArgs (sr2lnkrtTuLayJOF B0 z) (1 * (sr2lnkrtTuXpV Q.cj fun _ => 1) h.nT) B0 PB (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) (sr2lnkrtTuLayOJ B0 z) h.nT 1)).length
        + 2 + sr2lnkrtTuAsENBFrTO (sr2lnkrtTuAsASMΛt L) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) FTl OTl h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreTbR L nc) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) nbO Zb (sr2lnkrtTuXpV Q.cj fun _ => 1) + 2)))))
      (fun r μ'' => r = 0 ∧ ∃ qf : ℕ → ℕ, (∀ τ < z.nT, qf τ < z.nE ∧ tau (qf τ) = τ) ∧ (∀ τ, z.nT ≤ τ → qf τ = 0) ∧ Sr2lnkrtTuChBPost PB D B0 E μ0 μ'' h z (sr2lnkrtTuXpV Q.cr fun _ => 1) (sr2lnkrtTuXpV Q.cn fun _ => 1) (sr2lnkrtTuXpV Q.cj fun _ => 1) qf (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (Q.mkT qf) (Q.mkX qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) (fun τ ρ β k => sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) Q.cr Q.cn Q.cj
        (sr2lnkrtTuAsGL4RclV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks dg (Q.mkT qf) (Q.mkX qf) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card) (sr2lnkrtTuXpV Q.cr fun _ => 1) lamx)
        (sr2lnkrtTuChBFrVofV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks dg (Q.mkX qf) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card) (sr2lnkrtTuXpV Q.cr fun _ => 1))
        (sr2lnkrtTuChBFrInv π nP)
        (sr2lnkrtTuChBFrJofV (sr2lnkrtTuChBFrInv π nP) (sr2lnkrtTuAsASMΛt L) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) FTl OTl h (sr2lnkreΓ hk hL nc om η N es).ks dg (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k))) ∧ sr2lnkrtTuAsASMCFr PB B0 z μ' μ'' ∧ (∀ τ < h.nT, μ' (h.REP + τ) = (qf τ : ℤ)))
  := by
  intro r0 μ' hLμ hr
  obtain ⟨_, qf, hqa, hqb, hP⟩ := hr
  have hv : sr2lnkrtTuAsTFBV z tau qf := ⟨hqa, hqb⟩
  rw [hQx qf hv, hQk qf hv, hQb qf hv, hQl qf hv, hQ1 qf hv] at hP
  have R := sr2lnkrtTuAsASMC_ebchain (S0 := S0) (L := L) (hk := hk) (hL := hL) (nc := nc) (om := om) (η := η) (N := N) (es := es) (hnc := hnc) (hη := hη) (hN := hN) (hdom := hdom) (numR := numR) (numI := numI) (numJ := numJ) (w := w) (nP := nP) (nPv := nPv) (inst := inst) (π := π) (F := F) (lst := lst) (φ := φ) (lim := lim) (P := P) (d := d) (pB := pB) (pR := pR) (fpR := fpR) (qR := qR) (pV := pV) (fpV := fpV) (qV := qV) (pZ := pZ) (fpZ := fpZ) (qZ := qZ) (pJ := pJ) (q1 := q1) (q2 := q2) (pO := pO) (fpO := fpO) (qO := qO) (iDiv := iDiv) (iPow := iPow) (iLog := iLog) (D := D) (PB := PB) (B0 := B0) (E := E) (μ0 := μ0) (z := z) (h := h) (P0 := P0) (FR := FR) (nF := nF) (nB := nB) (PV := PV) (PA := PA) (SL := SL) (AO := AO) (EDGE := EDGE) (POOL := POOL) (nE := nE) (nI := nI) (hz := hz) (hh := hh) (ex := ex) (hPV := hPV) (hSL := hSL) (hAO := hAO) (dg := dg) (C := C) (hsp := hsp) (hsw := hsw) (hcrL := hcrL) (hcjL := hcjL) (hcnL := hcnL) (hnF := hnF) (FTl := FTl) (OTl := OTl) (hFTn := hFTn) (hOTn := hOTn) (hFTg := hFTg) (hOTg := hOTg) (W := W) (S := S) (Zb := Zb) (totW := totW) (totN := totN) (totJ := totJ) (Ds := Ds) (hlim := hlim) (hword := hword) (hzW := hzW) (hzN := hzN) (hzJ := hzJ) (hnbE := hnbE) (hnbOE := hnbOE) (nb := nb) (nbO := nbO) (B := B) (A := A) (hZb := hZb) (N' := N') (hPV1 := hPV1) (hSL1 := hSL1) (hAO1 := hAO1) (lamx := lamx) (T1 := T1) (hLamT := hLamT) (hT1Z := hT1Z) (hexS := hexS) (hLS := hLS) (hLK := hLK) (hLμ := hLμ) (hMK := hMK) (hpR := hpR) (hfpR := hfpR) (hqR := hqR) (hpV := hpV) (hfpV := hfpV) (hqV := hqV) (hdiv := hdiv) (hpow := hpow) (hlog := hlog) (hDR := hDR) (hDV := hDV) (hd := hd) (hnInv := hnInv) (hpZ := hpZ) (hfpZ := hfpZ) (hqZ := hqZ) (hDZ := hDZ) (hpJ := hpJ) (hq1 := hq1) (hq2 := hq2) (hDJ1 := hDJ1) (hDJ2 := hDJ2) (hnP := hnP) (hpool0 := hpool0) (hpO := hpO) (hfpO := hfpO) (hqO := hqO) (hDO := hDO) (hbody := hbody) (x0 := x0) (hargs := hargs) (args := args) (μ := μ') (Po := hP) (hw := hQw qf hv) (hn := hQn qf hv)
    (hmkXE := hQmk qf hv) (hmkT := hmkTq qf hv)
  exact Meets.mono R le_rfl (fun r μ'' h => ⟨h.1, qf, hqa, hqb, h.2.1, h.2.2, hP.hREP⟩)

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
# ASM-C b: REP stage with the canonical (last-write) value (`ModSr2LayNestedKindRamTuAsASMCb`)

`Qf0 tau nE τ` = closed form `SvC` with `c0 = 0` (the last edge `i < nE` with `tau i = τ`). `_qr'` / `_rep_meets'` = `ChAQz_qr` / `ChARep_meets` with the extra conjunct
`∀ τ < nT, (∃ i < nE, tau i = τ) → μ' (REP + τ) = Qf0 tau nE τ`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The canonical REP value (independent of the start memory). -/
def sr2lnkrtTuAsASMCQf0 (tau : ℕ → ℕ) (nE τ : ℕ) : ℤ :=
  sr2lnkrtTuSvC tau (fun i => ((i : ℕ) : ℤ)) (fun _ => 0) nE τ

/-- The scatter value does not depend on the start cells when the cell is written. -/
theorem sr2lnkrtTuAsASMCSvC_indep {adr : ℕ → ℕ} {val : ℕ → ℤ} {c0 c1 : ℕ → ℤ} {x : ℕ} :
    ∀ n, (∃ i < n, adr i = x) → sr2lnkrtTuSvC adr val c0 n x = sr2lnkrtTuSvC adr val c1 n x
  | 0, ⟨_, hi, _⟩ => absurd hi (Nat.not_lt_zero _)
  | n + 1, ⟨i, hi, hx⟩ => by
    simp only [sr2lnkrtTuSvC]
    by_cases h : adr n = x
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      exact sr2lnkrtTuAsASMCSvC_indep n ⟨i, by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
        · exact h1
        · subst h1; exact absurd hx h, hx⟩

set_option maxHeartbeats 2000000 in
theorem sr2lnkrtTuAsASMCQz_qr' {lim : Limits} {P : Program} {p fp d q₁ q₂ iDiv iPow iLog D : ℕ}
    (hp : P[p]? = some (sr2lake3sStBody fp 1))
    (hfp : P[fp]? = some (sr2lnkrtTuSvBody q₁ q₂))
    (hq₁ : P[q₁]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuRpAE))
    (hq₂ : P[q₂]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (.v 2)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {REP nE nT H PB EDG : ℕ}
    (tau : ℕ → ℕ) (hAP : REP + nT ≤ PB) (hH : H < PB) (hHR : H < REP ∨ REP + nT ≤ H)
    (hD₁ : 3 + sr2lnkrexDep sr2lnkrtTuRpAE ≤ D) (hD₂ : 3 + sr2lnkrexDep (.v 2) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hW8 : (8 : ℤ) ≤ lim.word)
    (hd : d + 2 < lim.depth)
    (hed : ∀ i < nE, EDG + 1 + 5 * i + 4 < PB ∧ EDG + 1 + 5 * i + 4 ≠ H ∧
      (EDG + 1 + 5 * i + 4 < REP ∨ REP + nT ≤ EDG + 1 + 5 * i + 4) ∧
      μ (EDG + 1 + 5 * i + 4) = (tau i : ℤ) ∧ tau i < nT) :
    Meets lim P p d (sr2lake3sStArgs REP nE H PB [EDG]) μ (sr2lnkrtTuQrT nE) fun r μ' =>
      r = 0 ∧ μ' H = EDG ∧
        (∀ τ < nT, (∃ i < nE, tau i = τ) → ∃ i < nE, tau i = τ ∧ μ' (REP + τ) = (i : ℤ)) ∧
        (∀ τ < nT, (∃ i < nE, tau i = τ) → μ' (REP + τ) = sr2lnkrtTuAsASMCQf0 tau nE τ) ∧
        ∀ x, sr2lnkrtTuXzO PB D x → x ≠ H → (x < REP ∨ REP + nT ≤ x) → μ' x = μ x := by
  have hPW : ∀ x ≤ lim.space, (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hnE : nE ≤ PB := by
    rcases Nat.eq_zero_or_pos nE with h | h
    · omega
    · have := (hed (nE - 1) (by omega)).1; omega
  refine sr2lake3s_st_meets (hv := [EDG]) hp ?_ (by simp; omega) hsw (by omega)
  intro μ1 h1 h1o
  have hH1 : μ1 H = EDG := by simpa using h1 0 (by simp)
  have hXs := sr2lnkrtTuChAQz_xs (lim := lim) (P := P) (p := fp) (d := d + 1) (μ := μ1)
    (A := REP) (n := nE) (K := nT) (H := H) (PB := PB) (tq := 200) hfp hq₁ hq₂ hdiv hpow hlog
    tau id (Or.inl hAP) (by omega) hD₁ hD₂ hsp hsw (hPW nE (by omega)) (by omega)
    (fun i hi => (hed i hi).2.2.2.2) ?_
  · refine hXs.mono le_rfl fun r μ' ⟨hr, hA, hfr⟩ => ⟨hr, ?_, ?_, ?_, ?_⟩
    · rw [hfr H (Or.inl hH) hHR, hH1]
    · intro τ hτ hex
      obtain ⟨i, hi, hia, hiv⟩ := sr2lnkrtTuRp_some (adr := tau) (val := fun i => ((id i : ℕ) : ℤ))
        (c0 := fun x => μ1 (REP + x)) (x := τ) nE hex
      exact ⟨i, hi, hia, by rw [hA τ hτ, hiv]; rfl⟩
    · intro τ hτ hex
      rw [hA τ hτ]
      exact sr2lnkrtTuAsASMCSvC_indep _ hex
    · intro x hx hxH hxR
      rw [hfr x hx hxR]
      exact h1o x (by simp; omega)
  · intro i hi ν hν
    obtain ⟨e1, e2, e3, e4, e5⟩ := hed i hi
    refine ⟨?_, (Sr2lnkrexG.sr2lnkrtTuRp_V (hPW i (by omega))).mono (by norm_num)⟩
    refine Sr2lnkrexG.sr2lnkrtTuRp_A hH (by omega) hsw hW8 ?_ e1 ?_ (hPW _ (by omega))
    · rw [hν H (Or.inl hH) hHR, hH1]
    · rw [hν _ (Or.inl e1) e3, h1o _ (by simp; omega), e4]

set_option maxHeartbeats 2000000 in
theorem sr2lnkrtTuAsASMCRep_meets' {lim : Limits} {P : Program} {p fp d q₁ q₂ iDiv iPow iLog D : ℕ}
    {PB B0 E : ℕ} {μ0 μ : ℕ → ℤ} {h : Sr2lnkrtTuHv} (hx : Sr2lnkrtTuExt PB D B0 E μ0 μ)
    (hEPB : E ≤ PB) {H nE : ℕ} (hH : B0 ≤ H ∧ H + 1 ≤ E)
    (hAr : B0 ≤ h.REP ∧ h.REP + h.nT ≤ E) (hHR : H < h.REP ∨ h.REP + h.nT ≤ H)
    (tau : ℕ → ℕ)
    (hp : P[p]? = some (sr2lake3sStBody fp 1))
    (hfp : P[fp]? = some (sr2lnkrtTuSvBody q₁ q₂))
    (hq₁ : P[q₁]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog sr2lnkrtTuRpAE))
    (hq₂ : P[q₂]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (.v 2)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hD₁ : 3 + sr2lnkrexDep sr2lnkrtTuRpAE ≤ D) (hD₂ : 3 + sr2lnkrexDep (.v 2) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hW8 : (8 : ℤ) ≤ lim.word)
    (hd : d + 2 < lim.depth)
    (hed : ∀ i < nE, (h.EDGE + 1 + 5 * i + 4 < B0 ∨ E ≤ h.EDGE + 1 + 5 * i + 4) ∧
      h.EDGE + 1 + 5 * i + 4 < PB ∧ μ0 (h.EDGE + 1 + 5 * i + 4) = (tau i : ℤ) ∧ tau i < h.nT) :
    Meets lim P p d (sr2lake3sStArgs h.REP nE H PB [h.EDGE]) μ (sr2lnkrtTuQrT nE) fun r μ' =>
      r = 0 ∧ Sr2lnkrtTuExt PB D B0 E μ0 μ' ∧ μ' H = h.EDGE ∧
        (∀ τ < h.nT, (∃ i < nE, tau i = τ) → ∃ i < nE, tau i = τ ∧ μ' (h.REP + τ) = (i : ℤ)) ∧
        (∀ τ < h.nT, (∃ i < nE, tau i = τ) → μ' (h.REP + τ) = sr2lnkrtTuAsASMCQf0 tau nE τ) ∧
        ∀ x, sr2lnkrtTuXzO PB D x → x ≠ H → (x < h.REP ∨ h.REP + h.nT ≤ x) → μ' x = μ x := by
  have hH' : H < PB := by omega
  refine (sr2lnkrtTuAsASMCQz_qr' (EDG := h.EDGE) (REP := h.REP) (nE := nE) (nT := h.nT) (H := H) (PB := PB)
    (D := D) (μ := μ) hp hfp hq₁ hq₂ hdiv hpow hlog tau (by omega) hH' hHR hD₁ hD₂ hsp hsw hW8 hd ?_).mono
    le_rfl ?_
  · intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := hed i hi
    have hx' := hx _ (Or.inl h2) h1
    exact ⟨h2, by omega, by omega, by rw [hx', h3], h4⟩
  · rintro r μ' ⟨hr, hH1, hREP, hqc, hfr⟩
    refine ⟨hr, fun x hxO hxe => ?_, hH1, hREP, hqc, hfr⟩
    rw [hfr x hxO (by omega) (by omega)]
    exact hx x hxO hxe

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
# ASMC g (primed TP9b, REP value `Qf0` and ID cells added to hRep/post): the split front `Meets` (abstract in the record lists) (`ModSr2LayNestedKindRamTuAsTP9b`)

Prefix `sr2lnkrtTuAsTP9`. Agent TP9, 2026-12-24.

`sr2lnkrtTuAsASMCfront0` = TF5 `sr2lnkrtTuAsTLF_front0` for the SPLIT local-argument body
`TDCall pRep jsRep ;; GYStmt (TDPSets fl ;; GYStmt (.set 0 (k 0)) Lp2 J2) Lp1 J1` of `pF`: the lists `L1 L2 : (ℕ → ℕ) → List Stg` (provisional stages 0..13 at layout end
`E1 = ChAE B0 z0`, real stages 14..18 at `E = ChAE B0 z`) are abstract, tied by `hL : (L1 qf).map tab ++ (L2 qf).map tab = FinTabs.tail`.
Hypotheses: `hRep` (Rep call at `E1`), `hok1`, `hok2`, `hfix`, `hloc1`, `hlrep` (all about the frame `frame args`). Post and the layout of the post: exactly TF5's.
-/

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 4000000 in
theorem sr2lnkrtTuAsASMCfront0 {lim : Limits} {P : Program} {d pF pRep PB D B0 E E1 : ℕ} {μ0 : ℕ → ℤ}
    {z : Sr2lnkrtTuSz} {P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ}
    (hE : E = sr2lnkrtTuChAE B0 z) (hEE : E1 ≤ E) (hd : d < lim.depth) (hW0 : (0 : ℤ) ≤ lim.word)
    {nE : ℕ} {Hrep : ℕ} {tau : ℕ → ℕ}
    (dweV : (ℕ → ℕ) → ℕ → ℕ) (wV nV : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ) (xv κv bv lv dw k1 : (ℕ → ℕ) → ℕ → ℕ) (cr cn cj : ℕ → ℕ)
    (mkT mkX : (ℕ → ℕ) → ℕ → ℕ → ℕ)
    (hhas : ∀ τ < z.nT, ∃ i < nE, tau i = τ)
    (aRep : List ℤ) (jsRep : List ℕ) (Trep : ℕ)
    (hRep : Meets lim P pRep (d + 1) aRep μ0 Trep
      (fun r μ' => r = 0 ∧ Sr2lnkrtTuExt PB D B0 E1 μ0 μ' ∧ μ' Hrep = EDGE ∧
        (∀ τ < z.nT, (∃ i < nE, tau i = τ) → ∃ i < nE, tau i = τ ∧ μ' (sr2lnkrtTuLayREP B0 z + τ) = (i : ℤ)) ∧
        (∀ τ < z.nT, (∃ i < nE, tau i = τ) → μ' (sr2lnkrtTuLayREP B0 z + τ) = sr2lnkrtTuAsASMCQf0 tau nE τ) ∧
        ∀ x, sr2lnkrtTuXzO PB D x → x ≠ Hrep →
          (x < sr2lnkrtTuLayREP B0 z ∨ sr2lnkrtTuLayREP B0 z + z.nT ≤ x) → μ' x = μ0 x))
    (L1 L2 : (ℕ → ℕ) → List Sr2lnkrtTuChAStg) (Lp1 Lp2 : List Sr2lnkrtTuChAStg) (J1 J2 : List (List ℕ))
    (fl : List (ℕ × Expr))
    (hL : ∀ qf, (L1 qf).map sr2lnkrtTuChACTab ++ (L2 qf).map sr2lnkrtTuChACTab =
      (sr2lnkrtTuChAFinTabs B0 z (dweV qf) (wV qf) (nV qf) qf (xv qf) (κv qf) (bv qf) (lv qf) (dw qf) (k1 qf) cr cn cj (mkT qf) (mkX qf)).tail)
    (hp1 : ∀ qf, (L1 qf).map Sr2lnkrtTuChAStg.p = Lp1.map Sr2lnkrtTuChAStg.p ∧
      ∀ x, sr2lnkrtTuAsTLT PB x (L1 qf) = sr2lnkrtTuAsTLT PB x Lp1)
    (hp2 : ∀ qf, (L2 qf).map Sr2lnkrtTuChAStg.p = Lp2.map Sr2lnkrtTuChAStg.p ∧
      ∀ x, sr2lnkrtTuAsTLT PB x (L2 qf) = sr2lnkrtTuAsTLT PB x Lp2)
    (args : List ℤ) (hlrep : Sr2lnkrtTuAsTDLocs (frame args) jsRep aRep)
    (hloc1 : ∀ qf, Sr2lnkrtTuAsGYLocs PB (frame args) (L1 qf) J1)
    (hok1 : ∀ qf : ℕ → ℕ, (∀ τ < z.nT, qf τ < nE ∧ tau (qf τ) = τ) → (∀ τ, z.nT ≤ τ → qf τ = 0) →
      Sr2lnkrtTuChAC_ok lim P d PB D B0 E1 μ0 (L1 qf) [(sr2lnkrtTuLayREP B0 z, z.nT, qf)])
    (hfix : ∀ qf : ℕ → ℕ, (∀ τ < z.nT, qf τ < nE ∧ tau (qf τ) = τ) → (∀ τ, z.nT ≤ τ → qf τ = 0) →
      ∀ (loc' μ' : ℕ → ℤ), (∀ x, x ≠ 0 → loc' x = frame args x) → Sr2lnkrtTuExt PB D B0 E1 μ0 μ' →
      Sr2lnkrtTuChACHolds μ' ((L1 qf).reverse.map sr2lnkrtTuChACTab ++ [(sr2lnkrtTuLayREP B0 z, z.nT, qf)]) →
      ∃ (tgt : ℕ → ℤ) (known : List ℕ), (∀ x ∈ known, loc' x = tgt x) ∧ sr2lnkrtTuAsTDPOk lim tgt μ' fl known ∧
        ∀ loc'' : ℕ → ℤ, (∀ x ∈ fl.map Prod.fst ++ known, loc'' x = tgt x) → (∀ i, i ∉ fl.map Prod.fst → loc'' i = loc' i) →
          Sr2lnkrtTuAsGYLocs PB loc'' (L2 qf) J2)
    (hok2 : ∀ qf : ℕ → ℕ, (∀ τ < z.nT, qf τ < nE ∧ tau (qf τ) = τ) → (∀ τ, z.nT ≤ τ → qf τ = 0) →
      Sr2lnkrtTuChAC_ok lim P d PB D B0 E μ0 (L2 qf) ((L1 qf).reverse.map sr2lnkrtTuChACTab ++ [(sr2lnkrtTuLayREP B0 z, z.nT, qf)]))
    (hbody : P[pF]? = some (sr2lnkrtTuAsTDCall pRep jsRep ;;
      sr2lnkrtTuAsGYStmt (sr2lnkrtTuAsTDPSets fl ;; sr2lnkrtTuAsGYStmt (.set 0 (k 0)) Lp2 J2) Lp1 J1))
    (hW : sr2lnkrtTuXpV cr (fun _ => 1) z.nT = z.totW) (hN : sr2lnkrtTuXpV cn (fun _ => 1) z.nT = z.totN)
    (hJ : sr2lnkrtTuXpV cj (fun _ => 1) z.nT = z.totJ) (hnW : z.nW = 3 * nB) (hMK : z.nMK = nF * z.nI) :
    Meets lim P pF d args μ0
      (aRep.length + 2 + Trep + sr2lnkrtTuAsTLT PB (sr2lnkrtTuAsTDPCost fl + sr2lnkrtTuAsTLT PB 2 Lp2) Lp1)
      (fun r μ' => r = 0 ∧ ∃ qf : ℕ → ℕ, (∀ τ < z.nT, qf τ < nE ∧ tau (qf τ) = τ) ∧ (∀ τ, z.nT ≤ τ → qf τ = 0) ∧ (∀ τ < z.nT, (qf τ : ℤ) = sr2lnkrtTuAsASMCQf0 tau nE τ) ∧
        Sr2lnkrtTuChAPost PB D B0 E μ0 μ'
          (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) z
          (sr2lnkrtTuXpV cr fun _ => 1) (sr2lnkrtTuXpV cn fun _ => 1) (sr2lnkrtTuXpV cj fun _ => 1)
          qf (xv qf) (κv qf) (bv qf) (lv qf) (dw qf) (k1 qf) (mkT qf) (mkX qf) (fun τ ρ β k => wV qf τ ρ (3 * β + k)) (fun τ ρ β k => nV qf τ ρ (3 * β + k))
          cr cn cj ∧ (∀ c ≤ z.nT, μ' (sr2lnkrtTuChAID B0 z + c) = (c : ℤ)) ∧ Sr2lnkrtTuChACHolds μ' (sr2lnkrtTuChAFinTabs B0 z (dweV qf) (wV qf) (nV qf) qf (xv qf) (κv qf) (bv qf) (lv qf) (dw qf) (k1 qf) cr cn cj (mkT qf) (mkX qf))) := by
  let QOK : (ℕ → ℕ) → Prop := fun qf => ((∀ τ < z.nT, qf τ < nE ∧ tau (qf τ) = τ) ∧ (∀ τ, z.nT ≤ τ → qf τ = 0)) ∧ (∀ τ < z.nT, (qf τ : ℤ) = sr2lnkrtTuAsASMCQf0 tau nE τ)
  refine Meets.of_body hbody ?_
  have key := sr2lnkrtTuAsTP9_ends (lim := lim) (P := P) (d := d) (PB := PB) (D := D) (B0 := B0) (E := E) (E1 := E1) (μ0 := μ0)
    hd hW0 hEE L1 L2 Lp1 Lp2 J1 J2 pRep jsRep aRep Trep
    (fun r μ' => r = 0 ∧ Sr2lnkrtTuExt PB D B0 E1 μ0 μ' ∧ μ' Hrep = EDGE ∧
        (∀ τ < z.nT, (∃ i < nE, tau i = τ) → ∃ i < nE, tau i = τ ∧ μ' (sr2lnkrtTuLayREP B0 z + τ) = (i : ℤ)) ∧
        (∀ τ < z.nT, (∃ i < nE, tau i = τ) → μ' (sr2lnkrtTuLayREP B0 z + τ) = sr2lnkrtTuAsASMCQf0 tau nE τ) ∧
        ∀ x, sr2lnkrtTuXzO PB D x → x ≠ Hrep →
          (x < sr2lnkrtTuLayREP B0 z ∨ sr2lnkrtTuLayREP B0 z + z.nT ≤ x) → μ' x = μ0 x)
    (fun qf => (sr2lnkrtTuLayREP B0 z, z.nT, qf)) QOK fl
    (fun qf μ' => Sr2lnkrtTuChAPost PB D B0 E μ0 μ'
          (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) z
          (sr2lnkrtTuXpV cr fun _ => 1) (sr2lnkrtTuXpV cn fun _ => 1) (sr2lnkrtTuXpV cj fun _ => 1)
          qf (xv qf) (κv qf) (bv qf) (lv qf) (dw qf) (k1 qf) (mkT qf) (mkX qf) (fun τ ρ β k => wV qf τ ρ (3 * β + k)) (fun τ ρ β k => nV qf τ ρ (3 * β + k))
          cr cn cj ∧ (∀ c ≤ z.nT, μ' (sr2lnkrtTuChAID B0 z + c) = (c : ℤ)) ∧ Sr2lnkrtTuChACHolds μ' (sr2lnkrtTuChAFinTabs B0 z (dweV qf) (wV qf) (nV qf) qf (xv qf) (κv qf) (bv qf) (lv qf) (dw qf) (k1 qf) cr cn cj (mkT qf) (mkX qf)))
    hRep ?_ (fun qf _ => hp1 qf) (fun qf _ => hp2 qf) (frame args) hlrep (fun qf _ => hloc1 qf)
    (fun qf hq => hok1 qf hq.1.1 hq.1.2) (fun qf hq => hfix qf hq.1.1 hq.1.2) (fun qf hq => hok2 qf hq.1.1 hq.1.2) ?_
  · exact key.mono le_rfl fun σ ⟨h0, qf, hq, hp⟩ => ⟨h0, qf, hq.1.1, hq.1.2, hq.2, hp⟩
  · -- hrep
    rintro r μ' ⟨hr, hx, -, hrep, hqc, -⟩
    choose! qf0 hqf using fun τ (hτ : τ < z.nT) => hrep τ hτ (hhas τ hτ)
    let qf : ℕ → ℕ := fun τ => if τ < z.nT then qf0 τ else 0
    have hqfe : ∀ τ < z.nT, qf τ = qf0 τ := fun τ hτ => by simp [qf, hτ]
    refine ⟨qf, ⟨⟨fun τ hτ => ?_, fun τ hτ => by simp [qf, not_lt.2 hτ]⟩, fun τ hτ => ?_⟩, hx, ?_⟩
    · rw [hqfe τ hτ]; exact ⟨(hqf τ hτ).1, (hqf τ hτ).2.1⟩
    · rw [hqfe τ hτ, ← hqc τ hτ (hhas τ hτ), ← (hqf τ hτ).2.2]
    · intro t' ht' i hi
      rw [List.mem_singleton] at ht'
      subst ht'
      show μ' (sr2lnkrtTuLayREP B0 z + i) = ((qf i : ℕ) : ℤ)
      rw [hqfe i hi]
      exact (hqf i hi).2.2
  · -- hpost
    intro qf hq μ' hx h3
    suffices hH : Sr2lnkrtTuChACHolds μ' (sr2lnkrtTuChAFinTabs B0 z (dweV qf) (wV qf) (nV qf) qf (xv qf) (κv qf) (bv qf) (lv qf) (dw qf) (k1 qf) cr cn cj (mkT qf) (mkX qf)) from
      ⟨sr2lnkrtTuChAFin_post hx hE (dweV qf) (wV qf) (nV qf) qf (xv qf) (κv qf) (bv qf) (lv qf) (dw qf) (k1 qf) cr cn cj (mkT qf) (mkX qf) hH hW hN hJ hnW hMK,
       fun c hc => by simpa using hH (sr2lnkrtTuChAID B0 z, z.nT + 1, fun i => i) (by simp [sr2lnkrtTuChAFinTabs]) c (by show c < z.nT + 1; omega), hH⟩
    intro t' ht' i hi
    refine h3 t' ?_ i hi
    have hF : sr2lnkrtTuChAFinTabs B0 z (dweV qf) (wV qf) (nV qf) qf (xv qf) (κv qf) (bv qf) (lv qf) (dw qf) (k1 qf) cr cn cj (mkT qf) (mkX qf) =
        (sr2lnkrtTuLayREP B0 z, z.nT, qf) :: ((L1 qf).map sr2lnkrtTuChACTab ++ (L2 qf).map sr2lnkrtTuChACTab) := by
      rw [hL qf]; simp [sr2lnkrtTuChAFinTabs]
    rw [hF] at ht'
    rcases List.mem_cons.1 ht' with rfl | ht'
    · simp
    · rcases List.mem_append.1 ht' with ht' | ht'
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht'
        exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨s, List.mem_reverse.2 hs, rfl⟩))
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ht'
        exact List.mem_append_left _ (List.mem_map.2 ⟨s, List.mem_reverse.2 hs, rfl⟩)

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
# TP14d: the front `Meets` of the primed `pF` (`ModSr2LayNestedKindRamTuAsTP14d`)

Prefix `sr2lnkrtTuAsTP14`. Agent TP14. `sr2lnkrtTuAsASMC_front`: `Meets lim Pg (hb + 61) d args μ0 T Post` for the primed body `TP14FBody`, from the GX11 hypotheses at `z` (stage data `R1`, `h15..h19`),
the stage data at `z0, E1` (`R0`), `hprov`, and `FrOk args`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkrtTuAsASMC_front {W : ℤ} {S Zb : ℕ} {Ds : List Sr2lnkrexE} (ex : ℕ → ℕ) (hex : ∀ i < 64, ((ex i : ℕ) : ℤ) ≤ W)
    {lim : Limits} {Pg : Program} {d PB D B0 E : ℕ} {μ0 : ℕ → ℤ}
    {z : Sr2lnkrtTuSz} {P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ}
    (N : Sr2lnkrtTuFNum W S Zb B0 P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR PB D z Ds)
    (hlim : lim.space = S) (hword : lim.word = W)
    (hE : E = sr2lnkrtTuChAE B0 z) (hd : d + 3 < lim.depth) {tau : ℕ → ℕ}
    (Q : Sr2lnkrtTuAsTLFDat)
    (hhas : ∀ τ < z.nT, ∃ i < z.nE, tau i = τ)
    (sp : Sr2lnkrtTuAsHSpec) (hb : ℕ) {nl : ℕ} (hnl : nl = sp.nl) (hlib : Sr2lnkrtTuAsHLib Pg nl) {Bb : Stmt}
    (hP : ∀ j < (sr2lnkrtTuAsTP14H sp hb (sr2lnkrtTuAsTP14FBody PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q) Bb).length, Pg[hb + j]? = (sr2lnkrtTuAsTP14H sp hb (sr2lnkrtTuAsTP14FBody PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q) Bb)[j]?)
    (hnE : z.nE ≤ lim.space)
    (hed : ∀ i < z.nE, (EDGE + 1 + 5 * i + 4 < B0 ∨ E ≤ EDGE + 1 + 5 * i + 4) ∧
      EDGE + 1 + 5 * i + 4 < PB ∧ μ0 (EDGE + 1 + 5 * i + 4) = (tau i : ℤ) ∧ tau i < z.nT)
    (hW : sr2lnkrtTuXpV Q.cr (fun _ => 1) z.nT = z.totW) (hN : sr2lnkrtTuXpV Q.cn (fun _ => 1) z.nT = z.totN)
    (hJ : sr2lnkrtTuXpV Q.cj (fun _ => 1) z.nT = z.totJ) (hnW : z.nW = 3 * nB) (hMK : z.nMK = nF * z.nI)
    {Λ : Sr2lnkrexrL} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ks dg Dm)
    (hDs : ∀ (i : ℕ) (hi : i < 19) {hl : ℕ} {e : Sr2lnkrexE},
      (sr2lnkrtTuAsHFrontShs sp.fx)[i]'(by rw [sr2lnkrtTuAsHFrontShs_len]; exact hi) = .s3 hl e → e ∈ Ds)
    (hfxbd : sp.fx.bd = sr2lnkrtTuPtDE sr2lnkrtTuSlDWE sr2lnkrtTuSlnW (3 + sr2lnkrtTuLayK))
    (R0 : Sr2lnkrtTuAsTP14Stg lim S Zb PB D B0 (sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z)) μ0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks)
    (R1 : Sr2lnkrtTuAsTP14Stg lim S Zb PB D B0 E μ0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR ex tau Q sp Λ ks)
    (h15 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim Pg d PB D B0 E μ0
      (sr2lnkrtTuAsTLFsDwe B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 14) (Q.dweV qf) Q.tDw) (sr2lnkrtTuAsTLFIPre B0 z Q qf 15))
    (h16 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim Pg d PB D B0 E μ0
      (sr2lnkrtTuAsTLFsWb B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 15) Q.cr (Q.wV qf) Q.nbW Q.tWb) (sr2lnkrtTuAsTLFIPre B0 z Q qf 16))
    (h17 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim Pg d PB D B0 E μ0
      (sr2lnkrtTuAsTLFsNb B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 16) Q.cn (Q.nV qf) Q.nbN Q.tNb) (sr2lnkrtTuAsTLFIPre B0 z Q qf 17))
    (h18 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim Pg d PB D B0 E μ0
      (sr2lnkrtTuAsTLFsMkx B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 17) (Q.mkX qf) Q.tMkx) (sr2lnkrtTuAsTLFIPre B0 z Q qf 18))
    (h19 : ∀ qf (hv : sr2lnkrtTuAsTFBV z tau qf), Sr2lnkrtTuChAIG lim Pg d PB D B0 E μ0
      (sr2lnkrtTuAsTLFsMkt B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (hb + 4 + 3 * 18) (Q.mkT qf) Q.tMkt) (sr2lnkrtTuAsTLFIPre B0 z Q qf 19))
    (args : List ℤ) (qf0 : ℕ → ℕ)
    (hargs : Sr2lnkrtTuAsTP12FrOk PB B0 EDGE (sr2lnkrtTuAsTP10z0 z) (sr2lnkrtTuAsTLFL B0 (sr2lnkrtTuAsTP10z0 z) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf0) args)
    (hprov : ∀ qf, ∀ i < 515, sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q + i ∉
        (sr2lnkrtTuAsTP11fl (sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)).map Prod.fst →
      frame args (sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q + i) =
        (sr2lnkrtTuAsTP11Flat PB (List.drop 14 (sr2lnkrtTuAsTLFL B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf))).getD i 0) :
    Meets lim Pg (hb + 61) d args μ0
      ((sr2lake3sStArgs (sr2lnkrtTuLayREP B0 z) z.nE B0 PB [EDGE]).length + 2 + sr2lnkrtTuQrT z.nE +
        sr2lnkrtTuAsTLT PB (sr2lnkrtTuAsTDPCost (sr2lnkrtTuAsTP11fl (sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)) +
          sr2lnkrtTuAsTLT PB 2 (sr2lnkrtTuAsTP14Lp2 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)) (sr2lnkrtTuAsTP14Lp1 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q))
      (fun r μ' => r = 0 ∧ ∃ qf : ℕ → ℕ, (∀ τ < z.nT, qf τ < z.nE ∧ tau (qf τ) = τ) ∧ (∀ τ, z.nT ≤ τ → qf τ = 0) ∧ (∀ τ < z.nT, (qf τ : ℤ) = sr2lnkrtTuAsASMCQf0 tau z.nE τ) ∧
        Sr2lnkrtTuChAPost PB D B0 E μ0 μ' (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) z
          (sr2lnkrtTuXpV Q.cr fun _ => 1) (sr2lnkrtTuXpV Q.cn fun _ => 1) (sr2lnkrtTuXpV Q.cj fun _ => 1)
          qf (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) (Q.k1 qf) (Q.mkT qf) (Q.mkX qf)
          (fun τ ρ β k => Q.wV qf τ ρ (3 * β + k)) (fun τ ρ β k => Q.nV qf τ ρ (3 * β + k))
          Q.cr Q.cn Q.cj ∧ (∀ c ≤ z.nT, μ' (sr2lnkrtTuChAID B0 z + c) = (c : ℤ)) ∧
        Sr2lnkrtTuChACHolds μ' (sr2lnkrtTuChAFinTabs B0 z (Q.dweV qf) (Q.wV qf) (Q.nV qf) qf (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) (Q.k1 qf) Q.cr Q.cn Q.cj (Q.mkT qf) (Q.mkX qf))) := by
  obtain ⟨x0, hargsE⟩ := hargs
  have hEE : (sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z)) ≤ E := by rw [hE]; exact sr2lnkrtTuAsTP10_ChAE_le B0 z
  have hEPB : E ≤ PB := by rw [hE]; exact N.hEPB
  have hEPB1 : (sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z)) ≤ PB := le_trans hEE hEPB
  have hsp : PB + D ≤ lim.space := by rw [hlim]; exact N.hPD
  have hW8 : (8 : ℤ) ≤ lim.word := by
    rw [hword]; have := N.one; exact N.cast (x := 8) (by omega)
  have hsw := N.hsw hlim hword
  have hREP : sr2lnkrtTuLayREP B0 z + z.nT ≤ (sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z)) := by
    simp only [sr2lnkrtTuAsTP10z0, sr2lnkrtTuLayREP, sr2lnkrtTuLayOW, sr2lnkrtTuLayH, sr2lnkrtTuLayON, sr2lnkrtTuLayOJ,
      sr2lnkrtTuLayK, sr2lnkrtTuChAE, sr2lnkrtTuChAONES, sr2lnkrtTuChACJ, sr2lnkrtTuChACN, sr2lnkrtTuChACR,
      sr2lnkrtTuChAID, sr2lnkrtTuLayEnd, sr2lnkrtTuLayJOF, sr2lnkrtTuLayINV, sr2lnkrtTuLayVOF, sr2lnkrtTuLayRCL,
      sr2lnkrtTuLayMKX, sr2lnkrtTuLayMKT, sr2lnkrtTuLayNB, sr2lnkrtTuLayWB, sr2lnkrtTuLayDWE, sr2lnkrtTuLayCk1,
      sr2lnkrtTuLayCd, sr2lnkrtTuLayCl, sr2lnkrtTuLayCb, sr2lnkrtTuLayCk, sr2lnkrtTuLayCx]
    omega
  have hB0 : B0 + 35 ≤ sr2lnkrtTuLayREP B0 z := by
    simp only [sr2lnkrtTuLayREP, sr2lnkrtTuLayOW, sr2lnkrtTuLayH, sr2lnkrtTuLayON, sr2lnkrtTuLayOJ, sr2lnkrtTuLayK]
    omega
  obtain ⟨hp, hfp, hq₁, hq₂, hdiv, hpow, hlog, hD₁, hD₂⟩ := sr2lnkrtTuAsTP14_rep N sp hb hnl hlib hP
  have hRep : Meets lim Pg hb (d + 1) (sr2lake3sStArgs (sr2lnkrtTuLayREP B0 z) z.nE B0 PB [EDGE]) μ0
      (sr2lnkrtTuQrT z.nE) (fun r μ' => r = 0 ∧ Sr2lnkrtTuExt PB D B0 (sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z)) μ0 μ' ∧ μ' B0 = EDGE ∧
        (∀ τ < z.nT, (∃ i < z.nE, tau i = τ) → ∃ i < z.nE, tau i = τ ∧ μ' (sr2lnkrtTuLayREP B0 z + τ) = (i : ℤ)) ∧
        (∀ τ < z.nT, (∃ i < z.nE, tau i = τ) → μ' (sr2lnkrtTuLayREP B0 z + τ) = sr2lnkrtTuAsASMCQf0 tau z.nE τ) ∧
        ∀ x, sr2lnkrtTuXzO PB D x → x ≠ B0 →
          (x < sr2lnkrtTuLayREP B0 z ∨ sr2lnkrtTuLayREP B0 z + z.nT ≤ x) → μ' x = μ0 x) :=
    sr2lnkrtTuAsASMCRep_meets' (lim := lim) (P := Pg) (p := hb) (fp := hb + 1) (d := d + 1) (q₁ := hb + 2) (q₂ := hb + 3) (D := D)
      (PB := PB) (B0 := B0) (E := (sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z))) (μ0 := μ0) (μ := μ0) (h := (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex))
      (fun x _ _ => rfl) hEPB1 (H := B0) (nE := z.nE) ⟨le_rfl, by omega⟩ ⟨by show B0 ≤ sr2lnkrtTuLayREP B0 z; omega, by show sr2lnkrtTuLayREP B0 z + z.nT ≤ (sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z)); exact hREP⟩
      (Or.inl (by show B0 < sr2lnkrtTuLayREP B0 z; omega)) tau hp hfp hq₁ hq₂
      hdiv hpow hlog hD₁ hD₂ hsp hsw hW8 (by omega)
      (fun i hi => by
        obtain ⟨a1, a2, a3, a4⟩ := hed i hi
        refine ⟨?_, a2, a3, a4⟩
        rcases a1 with a1 | a1
        · exact Or.inl a1
        · exact Or.inr (le_trans hEE a1))
  have hbody := sr2lnkrtTuAsTP14_loc_pF sp hb hP
  have hsub : ∀ qf : ℕ → ℕ, sr2lnkrtTuAsTP10As PB (sr2lnkrtTuAsTP10L1 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf) =
      sr2lnkrtTuAsTP10As PB (sr2lnkrtTuAsTP10L1 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf0) := fun _ => rfl
  have hall : sr2lnkrtTuAsTLFL B0 (sr2lnkrtTuAsTP10z0 z) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf0 =
      sr2lnkrtTuAsTP10L1 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf0 ++ sr2lnkrtTuAsTP10L2 B0 (sr2lnkrtTuAsTP10z0 z) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf0 := by
    rw [sr2lnkrtTuAsTP10L1, sr2lnkrtTuAsTP10L2, List.take_append_drop]
  have hflat : sr2lnkrtTuAsTP12FrArgs PB B0 EDGE (sr2lnkrtTuAsTP10z0 z) (sr2lnkrtTuAsTLFL B0 (sr2lnkrtTuAsTP10z0 z) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf0) =
      sr2lake3sStArgs (sr2lnkrtTuLayREP B0 z) z.nE B0 PB [EDGE] ++
        (sr2lnkrtTuAsTP10As PB (sr2lnkrtTuAsTP10L1 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf0) ++
          sr2lnkrtTuAsTP10As PB (sr2lnkrtTuAsTP10L2 B0 (sr2lnkrtTuAsTP10z0 z) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf0)) := by
    rw [sr2lnkrtTuAsTP12FrArgs, hall]
    simp only [sr2lnkrtTuAsTP10As, List.map_append, List.flatten_append]
    rfl
  rw [sr2lnkrtTuAsTP12FrArgs] at hargsE
  have hargs' : args = x0 :: (sr2lake3sStArgs (sr2lnkrtTuLayREP B0 z) z.nE B0 PB [EDGE] ++
        (sr2lnkrtTuAsTP10As PB (sr2lnkrtTuAsTP10L1 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf0) ++
          sr2lnkrtTuAsTP10As PB (sr2lnkrtTuAsTP10L2 B0 (sr2lnkrtTuAsTP10z0 z) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf0))) := by
    rw [hargsE, ← hflat, sr2lnkrtTuAsTP12FrArgs]
  have hlrep : Sr2lnkrtTuAsTDLocs (frame args) (List.range' 1 5) (sr2lake3sStArgs (sr2lnkrtTuLayREP B0 z) z.nE B0 PB [EDGE]) := by
    have := sr2lnkrtTuAsTP10_slice x0 [] (sr2lake3sStArgs (sr2lnkrtTuLayREP B0 z) z.nE B0 PB [EDGE])
      (sr2lnkrtTuAsTP10As PB (sr2lnkrtTuAsTP10L1 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf0) ++
          sr2lnkrtTuAsTP10As PB (sr2lnkrtTuAsTP10L2 B0 (sr2lnkrtTuAsTP10z0 z) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf0))
    rw [hargs']
    simpa [Sr2lnkrtTuAsTDLocs, sr2lake3sStArgs] using this
  have hloc1 : ∀ qf : ℕ → ℕ, Sr2lnkrtTuAsGYLocs PB (frame args) (sr2lnkrtTuAsTP10L1 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf)
      (sr2lnkrtTuAsTP10Rg (1 + 5) (sr2lnkrtTuAsTP10lens PB (sr2lnkrtTuAsTP14Lp1 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q))) := by
    intro qf
    have := sr2lnkrtTuAsTP10_locs1 PB x0 (sr2lake3sStArgs (sr2lnkrtTuLayREP B0 z) z.nE B0 PB [EDGE])
      (sr2lnkrtTuAsTP10L1 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf0) (sr2lnkrtTuAsTP10L2 B0 (sr2lnkrtTuAsTP10z0 z) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf0)
    rw [hargs']
    exact this
  have hN0 := sr2lnkrtTuAsTP10_fnum N
  have hBE : B0 ≤ (sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z)) := by
    have h := sr2lnkrtTuAsF_lay_le B0 (sr2lnkrtTuAsTP10z0 z)
    omega
  have hC0 : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 (sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z)) μ0
      (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ks dg Dm :=
    sr2lnkrtTuAsTP14_ctx_inv ex (sr2lnkrtTuAsTP10_ctx ex hEE hBE (sr2lnkrtTuAsGX_ctx_ex C ex))
  have hok1 : ∀ qf : ℕ → ℕ, (∀ τ < z.nT, qf τ < z.nE ∧ tau (qf τ) = τ) → (∀ τ, z.nT ≤ τ → qf τ = 0) →
      Sr2lnkrtTuChAC_ok lim Pg d PB D B0 (sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z)) μ0 (sr2lnkrtTuAsTP10L1 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf) [(sr2lnkrtTuLayREP B0 z, z.nT, qf)] := by
    intro qf hq1 hq2
    have hv : sr2lnkrtTuAsTFBV (sr2lnkrtTuAsTP10z0 z) tau qf := ⟨hq1, hq2⟩
    exact sr2lnkrtTuAsTP14_okAt14 ex hex hN0 hlim hword rfl (by omega) hC0 Q sp hb hnl hlib hP hDs hfxbd
      (fun τ hτ => (hq1 τ hτ).1) hq2 (R0.CD qf hv) (R0.hcx qf hv) (R0.hck qf hv) (R0.hcb qf hv) (R0.hcl qf hv) (R0.hc1 qf hv)
      (R0.hxZ qf hv) (R0.hκZ qf hv) (R0.hbZ qf hv) (R0.hlZ qf hv) (R0.h1Z qf hv)
      (R0.VR qf) (R0.VN qf) (R0.VJ qf) (R0.hVR qf hv) (R0.hVN qf hv) (R0.hVJ qf hv)
      (R0.hbR qf hv) (R0.hbN qf hv) (R0.hbJ qf hv) R0.hcrZ R0.hcnZ R0.hcjZ R0.hsR R0.hsN R0.hsJ
  have hok2 : ∀ qf : ℕ → ℕ, (∀ τ < z.nT, qf τ < z.nE ∧ tau (qf τ) = τ) → (∀ τ, z.nT ≤ τ → qf τ = 0) →
      Sr2lnkrtTuChAC_ok lim Pg d PB D B0 E μ0 (sr2lnkrtTuAsTP10L2 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf)
        ((sr2lnkrtTuAsTP10L1 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf).reverse.map sr2lnkrtTuChACTab ++ [(sr2lnkrtTuLayREP B0 z, z.nT, qf)]) := by
    intro qf hq1 hq2
    have hv : sr2lnkrtTuAsTFBV z tau qf := ⟨hq1, hq2⟩
    exact sr2lnkrtTuAsTP10_hok2 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf _
      (sr2lnkrtTuAsTP14_okAt ex hex N hlim hword hE (by omega) C Q sp hb hnl hlib hP hDs hfxbd
        (fun τ hτ => (hq1 τ hτ).1) hq2 (R1.CD qf hv) (R1.hcx qf hv) (R1.hck qf hv) (R1.hcb qf hv) (R1.hcl qf hv) (R1.hc1 qf hv)
        (R1.hxZ qf hv) (R1.hκZ qf hv) (R1.hbZ qf hv) (R1.hlZ qf hv) (R1.h1Z qf hv)
        (R1.VR qf) (R1.VN qf) (R1.VJ qf) (R1.hVR qf hv) (R1.hVN qf hv) (R1.hVJ qf hv)
        (R1.hbR qf hv) (R1.hbN qf hv) (R1.hbJ qf hv) R1.hcrZ R1.hcnZ R1.hcjZ R1.hsR R1.hsN R1.hsJ
        (h15 qf hv) (h16 qf hv) (h17 qf hv) (h18 qf hv) (h19 qf hv))
  have hEnd : (sr2lnkrtTuLayEnd B0 z : ℤ) ≤ lim.word := by
    have h1 : sr2lnkrtTuLayEnd B0 z ≤ sr2lnkrtTuChAE B0 z := by
      simp only [sr2lnkrtTuChAE, sr2lnkrtTuChAONES, sr2lnkrtTuChACJ, sr2lnkrtTuChACN, sr2lnkrtTuChACR, sr2lnkrtTuChAID]; omega
    have h2 := N.aE
    have h3 := N.hW
    have h4 : sr2lnkrtTuLayEnd B0 z ≤ S + 4000 * Zb := by omega
    rw [hword]; exact le_trans (by exact_mod_cast h4) h3
  have hEndS : sr2lnkrtTuLayEnd B0 z ≤ lim.space := by
    have h1 : sr2lnkrtTuLayEnd B0 z ≤ sr2lnkrtTuChAE B0 z := by
      simp only [sr2lnkrtTuChAE, sr2lnkrtTuChAONES, sr2lnkrtTuChACJ, sr2lnkrtTuChACN, sr2lnkrtTuChACR, sr2lnkrtTuChAID]; omega
    have h2 := N.aE
    omega
  have hT11 : ∀ qf : ℕ → ℕ, (sr2lnkrtTuLayOW B0, z.nT + 1, sr2lnkrtTuXpV Q.cr (fun _ => 1)) ∈
      (sr2lnkrtTuAsTP10L1 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf).map sr2lnkrtTuChACTab := by
    intro qf
    refine List.mem_map.2 ⟨sr2lnkrtTuAsTLFsPk B0 (sr2lnkrtTuAsTP10z0 z) (hb + 4 + 3 * 11) (sr2lnkrtTuLayOW B0) (sr2lnkrtTuChACR B0 (sr2lnkrtTuAsTP10z0 z)) (sr2lnkrtTuChAONES B0 (sr2lnkrtTuAsTP10z0 z)) Q.cr (fun _ => 1), ?_, rfl⟩
    simp [sr2lnkrtTuAsTP10L1, sr2lnkrtTuAsTLFL]
  have hT12 : ∀ qf : ℕ → ℕ, (sr2lnkrtTuLayON B0 z, z.nT + 1, sr2lnkrtTuXpV Q.cn (fun _ => 1)) ∈
      (sr2lnkrtTuAsTP10L1 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf).map sr2lnkrtTuChACTab := by
    intro qf
    refine List.mem_map.2 ⟨sr2lnkrtTuAsTLFsPk B0 (sr2lnkrtTuAsTP10z0 z) (hb + 4 + 3 * 12) (sr2lnkrtTuLayON B0 (sr2lnkrtTuAsTP10z0 z)) (sr2lnkrtTuChACN B0 (sr2lnkrtTuAsTP10z0 z)) (sr2lnkrtTuChAONES B0 (sr2lnkrtTuAsTP10z0 z)) Q.cn (fun _ => 1), ?_, rfl⟩
    simp [sr2lnkrtTuAsTP10L1, sr2lnkrtTuAsTLFL]
  have hfix : ∀ qf : ℕ → ℕ, (∀ τ < z.nT, qf τ < z.nE ∧ tau (qf τ) = τ) → (∀ τ, z.nT ≤ τ → qf τ = 0) →
      ∀ (loc' μ' : ℕ → ℤ), (∀ x, x ≠ 0 → loc' x = frame args x) → Sr2lnkrtTuExt PB D B0 (sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z)) μ0 μ' →
      Sr2lnkrtTuChACHolds μ' ((sr2lnkrtTuAsTP10L1 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf).reverse.map sr2lnkrtTuChACTab ++ [(sr2lnkrtTuLayREP B0 z, z.nT, qf)]) →
      ∃ (tgt : ℕ → ℤ) (known : List ℕ), (∀ x ∈ known, loc' x = tgt x) ∧
        sr2lnkrtTuAsTDPOk lim tgt μ' (sr2lnkrtTuAsTP11fl (sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)) known ∧
        ∀ loc'' : ℕ → ℤ, (∀ x ∈ (sr2lnkrtTuAsTP11fl (sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)).map Prod.fst ++ known, loc'' x = tgt x) →
          (∀ i, i ∉ (sr2lnkrtTuAsTP11fl (sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)).map Prod.fst → loc'' i = loc' i) →
          Sr2lnkrtTuAsGYLocs PB loc'' (sr2lnkrtTuAsTP14Lp2 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)
            (sr2lnkrtTuAsTP11Rg (sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q) (sr2lnkrtTuAsTP10lens PB (sr2lnkrtTuAsTP14Lp2 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q))) := by
    intro qf hq1 hq2 loc' μ' hloc hext hh
    exact sr2lnkrtTuAsTP11_hfix (lim := lim) (PB := PB) (D := D) (B0 := B0) (E1 := (sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z))) (hb := hb)
      (b2 := sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q) (μ0 := μ0) (z := z) (h := (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex)) (Q := Q)
      (fun qf => sr2lnkrtTuAsTP10L1 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf) (fun _ => (sr2lnkrtTuLayREP B0 z, z.nT, 0)) args
      (by unfold sr2lnkrtTuAsTP14b2; omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hMK hW hN hT11 hT12 hEnd hEndS hprov qf _ loc' μ' hloc hh
  exact sr2lnkrtTuAsASMCfront0 (lim := lim) (P := Pg) (d := d) (pF := hb + 61) (pRep := hb) (PB := PB) (D := D) (B0 := B0) (E := E)
    (E1 := (sr2lnkrtTuChAE B0 (sr2lnkrtTuAsTP10z0 z))) (μ0 := μ0) (z := z) hE hEE (by omega) (le_trans (by positivity) hsw)
    (nE := z.nE) (Hrep := B0) (tau := tau)
    Q.dweV Q.wV Q.nV Q.xv Q.κv Q.bv Q.lv (fun qf τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) Q.k1 Q.cr Q.cn Q.cj Q.mkT Q.mkX hhas
    (sr2lake3sStArgs (sr2lnkrtTuLayREP B0 z) z.nE B0 PB [EDGE]) (List.range' 1 5) (sr2lnkrtTuQrT z.nE) hRep
    (fun qf => sr2lnkrtTuAsTP10L1 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf) (fun qf => sr2lnkrtTuAsTP10L2 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q qf)
    (sr2lnkrtTuAsTP14Lp1 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q) (sr2lnkrtTuAsTP14Lp2 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)
    (sr2lnkrtTuAsTP10Rg (1 + 5) (sr2lnkrtTuAsTP10lens PB (sr2lnkrtTuAsTP14Lp1 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)))
    (sr2lnkrtTuAsTP11Rg (sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q) (sr2lnkrtTuAsTP10lens PB (sr2lnkrtTuAsTP14Lp2 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q)))
    (sr2lnkrtTuAsTP11fl (sr2lnkrtTuAsTP14b2 PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q))
    (fun qf => sr2lnkrtTuAsTP10_hL B0 z ex hb Q qf)
    (fun qf => sr2lnkrtTuAsTP10_hp1 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 (sr2lnkrtTuAsTP10z0 z) P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q PB qf) (fun qf => sr2lnkrtTuAsTP10_hp2 B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) hb Q PB qf)
    args hlrep hloc1 hok1 hfix hok2 hbody hW hN hJ hnW hMK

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
# ASM-C i: primed `TP14BRes`/`TP14Res` and `hFr`/`hB` wrappers (`ModSr2LayNestedKindRamTuAsASMCi`)

Changes vs TP14j: `mbIn` takes the front post with `qf = Qf0` and the ID cells at `μ2`; `BRes.mtIn` takes the chain-B post of `ASMC_etoB` (`qf = same`, frame `ASMCFr μ2 μ3`, `μ2 (REP+τ) = qf τ`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 16000000

namespace APSPResearch.Modular.SharedRows

open Light

/-- Back-end residuals for the start memory `μ1` of the front call and the memory `μ2` after it. -/
structure Sr2lnkrtTuAsASMCBRes (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (Mt : (ℕ → ℤ) → Prop) (Tb : ℕ) (μ1 μ2 : ℕ → ℤ) : Type where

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
  C : Sr2lnkrtTuCtx (sr2lnkrtTuAsASMΛt L) lim.word lim.space PB D B0 E μ1 h (sr2lnkreΓ hk hL nc om η N es).ks dg (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es))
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
  B : Sr2lnkrtTuBNum W S Zb (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc) h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) FTl OTl totW totN totJ numJ nP nPv
  A : Sr2lnkrtTuAsB4At (N ^ sr2lnkrtTuAsTSK L nc om η) (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkreFA L nc) h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) FTl OTl totW totN totJ numJ nP nPv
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
        (sr2lnkrtTuAsGLRclE (sr2lnkrtTuAsENB9Row (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc))))))
  hpV : P[pV]? = some (sr2lake3sStBody fpV (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI).length)
  hfpV : P[fpV]? = some (sr2lake3FillBody qV)
  hqV : P[qV]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuChBVofE (sr2lnkrtTuAsENB9Row (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc))))))
  hdiv : P[iDiv]? = some srDivNatBody
  hpow : P[iPow]? = some paPow2Body
  hlog : P[iLog]? = some srLog2Body
  hDR : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsGLRclE (sr2lnkrtTuAsENB9Row (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc))))) ≤ D
  hDV : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCx) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuChBVofE (sr2lnkrtTuAsENB9Row (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc))))) ≤ D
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
        (sr2lnkrtTuAsTPChBJofE (sr2lnkrtTuAsENDpIE (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrtTuAsASMΛt L) FTl OTl sr2lnkrtTuLayK sr2lnkrtTuSlFR sr2lnkrtTuSlnT
          sr2lnkrtTuSlnF sr2lnkrtTuSlnB sr2lnkrtTuSlNB sr2lnkrtTuSlNO sr2lnkrtTuSlnW sr2lnkrtTuSlPA sr2lnkrtTuSlSL
          sr2lnkrtTuSlAO)))))
  hDO : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsTPChBJofE (sr2lnkrtTuAsENDpIE (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrtTuAsASMΛt L) FTl OTl sr2lnkrtTuLayK sr2lnkrtTuSlFR sr2lnkrtTuSlnT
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
        sr2lnkrtTuAsENGTR (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreTbR L nc) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) nb Zb (sr2lnkrtTuXpV Q.cr fun _ => 1) +
      ((sr2lake3sStArgs (sr2lnkrtTuLayVOF B0 z) (h.nI * (sr2lnkrtTuXpV Q.cr fun _ => 1) h.nT) B0 PB (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) h.O h.nT h.nI)).length + 2 +
        sr2lnkrtTuAsENBFrTV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreTbR L nc) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) nb Zb (sr2lnkrtTuXpV Q.cr fun _ => 1) +
      ((sr2lake3sStArgs (sr2lnkrtTuLayINV B0 z) ((numJ / nP + 1) * nPv) B0 PB [POOL, numJ, nP, nPv]).length + 2 +
        sr2lnkrtTuChBInvZT ((numJ / nP + 1) * nPv) +
      (([(sr2lnkrtTuLayINV B0 z : ℤ), (numJ : ℤ), (B0 : ℤ), (PB : ℤ)] : List ℤ).length + 2 +
        sr2lnkrtTuXsT numJ (sr2lnkrtTuJiAdT numJ nP) +
      ((sr2lake3sStArgs (sr2lnkrtTuLayJOF B0 z) (1 * (sr2lnkrtTuXpV Q.cj fun _ => 1) h.nT) B0 PB (sr2lnkrtTuHvL (sr2lnkrtTuAsGXHx h ex) (sr2lnkrtTuLayOJ B0 z) h.nT 1)).length
        + 2 + sr2lnkrtTuAsENBFrTO (sr2lnkrtTuAsASMΛt L) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) FTl OTl h (sr2lnkreΓ hk hL nc om η N es).ks (sr2lnkrtTuAsTSDm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreTbR L nc) (sr2lnkrtTuAsTSWm hk hL nc om (η := η) (N := N) (es := es)) (sr2lnkreWm L nc) (sr2lnkreWm L nc) (sr2lnkreWm L nc) nbO Zb (sr2lnkrtTuXpV Q.cj fun _ => 1) + 2))))) ≤ Tb
  mtIn : ∀ (μ3 : ℕ → ℤ), (∃ qf : ℕ → ℕ, (∀ τ < z.nT, qf τ < z.nE ∧ tau (qf τ) = τ) ∧ (∀ τ, z.nT ≤ τ → qf τ = 0) ∧ Sr2lnkrtTuChBPost PB D B0 E μ1 μ3 h z (sr2lnkrtTuXpV Q.cr fun _ => 1) (sr2lnkrtTuXpV Q.cn fun _ => 1) (sr2lnkrtTuXpV Q.cj fun _ => 1) qf (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (Q.mkT qf) (Q.mkX qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) (fun τ ρ β k => sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) Q.cr Q.cn Q.cj
        (sr2lnkrtTuAsGL4RclV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks dg (Q.mkT qf) (Q.mkX qf) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card) (sr2lnkrtTuXpV Q.cr fun _ => 1) lamx)
        (sr2lnkrtTuChBFrVofV (sr2lnkrtTuAsASMΛt L) (sr2lnkreFV L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) h (sr2lnkreΓ hk hL nc om η N es).ks dg (Q.mkX qf) (sr2lnkrtTuAsTLBXv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBKv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) lst qf) (sr2lnkrtTuAsTLBBv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDwr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k)) (fun τ => 2 ^ (sr2lnktRS (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card) (sr2lnkrtTuXpV Q.cr fun _ => 1))
        (sr2lnkrtTuChBFrInv π nP)
        (sr2lnkrtTuChBFrJofV (sr2lnkrtTuChBFrInv π nP) (sr2lnkrtTuAsASMΛt L) (sr2lnkreFA L nc) (sr2lnkreFT L nc) (sr2lnkrfTab L nc om) (sr2lnkrfMeta L nc) FTl OTl h (sr2lnkreΓ hk hL nc om η N es).ks dg (sr2lnkrtTuAsTLBLv (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (sr2lnkrtTuAsTLBK1 (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) π lst qf) (fun τ ρ β k => sr2lnkrtTuAsTLDnr (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) ((sr2lnkreZ hk hL nc om η N es).nBlk (sr2lnksT L nc η N es)) (fun τ => sr2lnktTr (sr2lnkreΓ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkreZ hk hL nc om η N es) (sr2lnksT L nc η N es) ((sr2lnkreZ hk hL nc om η N es).fp (sr2lnksT L nc η N es) φ)) inst π F τ) τ ρ (3 * β + k))) ∧ sr2lnkrtTuAsASMCFr PB B0 z μ2 μ3 ∧ (∀ τ < h.nT, μ2 (h.REP + τ) = (qf τ : ℤ))) → Mt μ3

/-- **The one residual structure of TP14.** -/
structure Sr2lnkrtTuAsASMCRes (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (Mfr Mb Mt : (ℕ → ℤ) → Prop) (Tfr Tb : ℕ) : Type where
  hd4 : d + 4 < lim.depth
  fr : ∀ μ1, Mfr μ1 → Sr2lnkrtTuAsTP14FrRes W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb μ1 Tfr
  mbIn : ∀ (μ1 μ2 : ℕ → ℤ), Mfr μ1 → (
    ∃ qf : ℕ → ℕ, (∀ τ < z.nT, qf τ < z.nE ∧ tau (qf τ) = τ) ∧ (∀ τ, z.nT ≤ τ → qf τ = 0) ∧ (∀ τ < z.nT, (qf τ : ℤ) = sr2lnkrtTuAsASMCQf0 tau z.nE τ) ∧
        Sr2lnkrtTuChAPost PB D B0 E μ1 μ2 (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) z
          (sr2lnkrtTuXpV Q.cr fun _ => 1) (sr2lnkrtTuXpV Q.cn fun _ => 1) (sr2lnkrtTuXpV Q.cj fun _ => 1)
          qf (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) (Q.k1 qf) (Q.mkT qf) (Q.mkX qf)
          (fun τ ρ β k => Q.wV qf τ ρ (3 * β + k)) (fun τ ρ β k => Q.nV qf τ ρ (3 * β + k))
          Q.cr Q.cn Q.cj ∧ (∀ c ≤ z.nT, μ2 (sr2lnkrtTuChAID B0 z + c) = (c : ℤ)) ∧
        Sr2lnkrtTuChACHolds μ2 (sr2lnkrtTuChAFinTabs B0 z (Q.dweV qf) (Q.wV qf) (Q.nV qf) qf (Q.xv qf) (Q.κv qf) (Q.bv qf) (Q.lv qf) (fun τ => sr2lnkrtTuLayDWE B0 z + qf τ * z.nW) (Q.k1 qf) Q.cr Q.cn Q.cj (Q.mkT qf) (Q.mkX qf))) → Mb μ2
  b : ∀ μ2, Mb μ2 → ∃ μ1, Mfr μ1 ∧ Nonempty (Sr2lnkrtTuAsASMCBRes W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb Mt Tb μ1 μ2)


/-- **`hB` of `sr2lnkrtTuAsTP13_meets`**, from the residual structure. -/
theorem sr2lnkrtTuAsASMC_hB (W : ℤ) (S : ℕ) (Zb : ℕ) (Ds : List Sr2lnkrexE) (lim : Limits) (P : Program) (d : ℕ) (pB : ℕ) (PB : ℕ) (D : ℕ) (B0 : ℕ) (E : ℕ) (z : Sr2lnkrtTuSz) (P0 : ℕ) (t : ℕ) (Kc : ℕ) (FR : ℕ) (nF : ℕ) (nB : ℕ) (PV : ℕ) (PA : ℕ) (SL : ℕ) (AO : ℕ) (nPv : ℕ) (EDGE : ℕ) (POOL : ℕ) (numR : ℕ) (numJ : ℕ) (nP : ℕ) (ex : ℕ → ℕ) (tau : ℕ → ℕ) (Q : Sr2lnkrtTuAsTLFDat) (hb : ℕ) (Mfr Mb Mt : (ℕ → ℤ) → Prop) (Tfr Tb : ℕ) (R : Sr2lnkrtTuAsASMCRes W S Zb Ds lim P d pB PB D B0 E z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR numJ nP ex tau Q hb Mfr Mb Mt Tfr Tb) :
    ∀ μ2, Mb μ2 → ∀ args : List ℤ,
      Sr2lnkrtTuAsTP12BOk PB B0 z (sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) numJ nP nPv POOL args →
      Meets lim P pB (d + 1) args μ2 Tb (fun r μ3 => r = 0 ∧ Mt μ3) := by
  intro μ2 hm args hok
  obtain ⟨x0, hargs⟩ := hok
  obtain ⟨μ1, hmf, ⟨b⟩⟩ := R.b μ2 hm
  have hargs' : args = x0 :: sr2lnkrtTuAsTP14BA PB B0 z (sr2lnkrtTuAsGXHx b.h ex)
      (sr2lnkrtTuXpV Q.cr (fun _ => 1) b.h.nT) (sr2lnkrtTuXpV Q.cj (fun _ => 1) b.h.nT) numJ nP nPv POOL := by
    rw [sr2lnkrtTuAsTP14_ba_eq PB B0 z (sr2lnkrtTuAsGXHx b.h ex) _ _ numJ nP nPv POOL b.hoffW b.hoffJ, b.hh]
    exact hargs
  have H := sr2lnkrtTuAsASMC_etoB (S0 := b.S0) (L := b.L) (hk := b.hk) (hL := b.hL) (nc := b.nc) (om := b.om) (η := b.η) (N := b.N) (es := b.es) (hnc := b.hnc) (hη := b.hη) (hN := b.hN) (hdom := b.hdom) (numR := numR) (numI := b.numI) (numJ := numJ) (w := b.w) (nP := nP) (nPv := nPv) (inst := b.inst) (π := b.π) (F := b.F) (lst := b.lst) (φ := b.φ) (lim := lim) (P := P) (d := d + 1) (pB := pB) (pR := b.pR) (fpR := b.fpR) (qR := b.qR) (pV := b.pV) (fpV := b.fpV) (qV := b.qV) (pZ := b.pZ) (fpZ := b.fpZ) (qZ := b.qZ) (pJ := b.pJ) (q1 := b.q1) (q2 := b.q2) (pO := b.pO) (fpO := b.fpO) (qO := b.qO) (iDiv := b.iDiv) (iPow := b.iPow) (iLog := b.iLog) (D := D) (PB := PB) (B0 := B0) (E := E) (μ0 := μ1) (z := z) (h := b.h) (P0 := P0) (FR := FR) (nF := nF) (nB := nB) (PV := PV) (PA := PA) (SL := SL) (AO := AO) (EDGE := EDGE) (POOL := POOL) (nE := b.nE) (nI := b.nI) (Q := Q) (tau := tau) (hz := b.hz) (hh := by rw [b.hh, b.ht, b.hKc]) (ex := ex) (hPV := b.hPV) (hSL := b.hSL) (hAO := b.hAO) (dg := b.dg) (C := b.C) (hsp := b.hsp) (hsw := b.hsw) (hcrL := b.hcrL) (hcjL := b.hcjL) (hcnL := b.hcnL) (hnF := b.hnF) (FTl := b.FTl) (OTl := b.OTl) (hFTn := b.hFTn) (hOTn := b.hOTn) (hFTg := b.hFTg) (hOTg := b.hOTg) (W := W) (S := S) (Zb := Zb) (totW := b.totW) (totN := b.totN) (totJ := b.totJ) (Ds := Ds) (hlim := b.hlim) (hword := b.hword) (hzW := b.hzW) (hzN := b.hzN) (hzJ := b.hzJ) (nb := b.nb) (nbO := b.nbO) (hnbE := b.hnbE) (hnbOE := b.hnbOE) (B := b.B) (A := b.A) (hZb := b.hZb) (N' := b.N') (hPV1 := b.hPV1) (hSL1 := b.hSL1) (hAO1 := b.hAO1) (lamx := b.lamx) (T1 := b.T1) (hLamT := b.hLamT) (hT1Z := b.hT1Z) (hexS := b.hexS) (hLS := b.hLS) (hLK := b.hLK) (hMK := b.hMK) (hQx := b.hQx) (hQk := b.hQk) (hQb := b.hQb) (hQl := b.hQl) (hQ1 := b.hQ1) (hQw := b.hQw) (hQn := b.hQn) (hQmk := b.hQmk) (hmkTq := b.hmkTq) (hpR := b.hpR) (hfpR := b.hfpR) (hqR := b.hqR) (hpV := b.hpV) (hfpV := b.hfpV) (hqV := b.hqV) (hdiv := b.hdiv) (hpow := b.hpow) (hlog := b.hlog) (hDR := b.hDR) (hDV := b.hDV) (hd := by have := R.hd4; omega) (hnInv := b.hnInv) (hpZ := b.hpZ) (hfpZ := b.hfpZ) (hqZ := b.hqZ) (hDZ := b.hDZ) (hpJ := b.hpJ) (hq1 := b.hq1) (hq2 := b.hq2) (hDJ1 := b.hDJ1) (hDJ2 := b.hDJ2) (hnP := b.hnP) (hpool0 := b.hpool0) (hpO := b.hpO) (hfpO := b.hfpO) (hqO := b.hqO) (hDO := b.hDO) (hbody := b.hbody) (x0 := x0) (args := args) (hargs := hargs') 0 μ2 b.hLμ ⟨rfl, b.hpost⟩
  exact Meets.mono H b.hT (fun r μ3 h => ⟨h.1, b.mtIn μ3 h.2⟩)


end APSPResearch.Modular.SharedRows

end
end

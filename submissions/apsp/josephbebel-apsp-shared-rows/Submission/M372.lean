module

public import Submission.M10
public import Submission.M163
public import Submission.M166
public import Submission.M170
public import Submission.M193
public import Submission.M195
public meta import Submission.M3
public import Submission.M346
public import Submission.M349
public import Submission.M351
public import Submission.M368
public import Submission.M370
public import Submission.M371
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section


@[expose] public section

/-!
# Affine wTups, the copy-down fragment (`ModSr2LayAffineKindRamTuAT6b`)

Prefix `sr2lakat6`. Agent AT6.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

/-- **The copy-down fragment** (locals `b = 18 + m` and up; runs right after `sr2lakat4bPro`).
`b` = H, `b+15` = EDG, `b+16` = CLS. Copies the edge table `[EDG, EDG+1+5nE)` to `H+48` and the class
table `[CLS, CLS+1+(1+nb)nC)` right behind it, then sets `A0 := ` end of the copies, `PB := A0 + Tb`,
`EDG := H+48`, `CLS := H+48+1+5nE`. Scratch: `b+19, b+20, b+27, b+28, b+29, b+35`. -/
def sr2lakat6Cd (b nb iCp cT dT : ℕ) : Stmt :=
  .set (b + 19) (v b +' k 48) ;;
  .set (b + 20) (M (v (b + 15)) *' k 5 +' k 1) ;;
  .call iCp [v (b + 15), v (b + 19), v (b + 20)] (b + 27) ;;
  .set (b + 28) (v (b + 19) +' v (b + 20)) ;;
  .set (b + 29) (M (v (b + 16)) *' k (1 + nb) +' k 1) ;;
  .call iCp [v (b + 16), v (b + 28), v (b + 29)] (b + 27) ;;
  .set (b + 2) (v (b + 28) +' v (b + 29)) ;;
  .set (b + 35) (sr2lkrwPolyE cT dT) ;;
  .set (b + 1) (v (b + 2) +' v (b + 35)) ;;
  .set (b + 15) (v (b + 19)) ;;
  .set (b + 16) (v (b + 28))

/-- Time of the fragment, `sE = 1 + 5 nE`, `sC = 1 + (1+nb) nC`. -/
def sr2lakat6CdT (dT sE sC : ℕ) : ℕ := 16 * sE + 16 * sC + 12 * dT + 200

set_option hygiene false in
local macro "c6side" : tactic => `(tactic| (simp (disch := omega) [Expr.Gives, Expr.Safe, Expr.val, Op.eval,
  Function.update_of_ne, abs_le, -abs_mul, Limits.Addr, hH, hE, hC, hmE, hmC] <;> omega))

set_option maxHeartbeats 8000000 in
theorem sr2lakat6_cd_ends {lim : Limits} {P : Program} {d : ℕ} {b nb iCp cT dT : ℕ}
    (hcp : P[iCp]? = some sr2lcmECopyBody) {loc μ : ℕ → ℤ} {H EDG CLS nE nC cc Tb : ℕ} (hcc : (1 + nb) * nC = cc)
    (hH : loc b = (H : ℤ)) (hE : loc (b + 15) = (EDG : ℤ)) (hC : loc (b + 16) = (CLS : ℤ))
    (hmE : μ EDG = (nE : ℤ)) (hmC : μ CLS = (nC : ℤ))
    (hd1 : H + 48 + (1 + 5 * nE) ≤ EDG) (hEC : EDG ≤ CLS)
    (hd2 : H + 48 + (1 + 5 * nE) + (1 + cc) ≤ CLS)
    (hsp1 : EDG + (1 + 5 * nE) ≤ lim.space) (hsp2 : CLS + (1 + cc) ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hdep : d + 1 ≤ lim.depth)
    (hPoly : ∀ (loc' μ' : ℕ → ℤ), (∀ i < 5, loc' i = loc i) →
      (sr2lkrwPolyE cT dT).Gives lim ⟨loc', μ'⟩ (Tb : ℤ))
    (hW : ((H + 48 + (1 + 5 * nE) + (1 + cc) + Tb + nb + 100 : ℕ) : ℤ) ≤ lim.word)
    (hb : 5 ≤ b) :
    Ends lim P d (sr2lakat6Cd b nb iCp cT dT) ⟨loc, μ⟩ (sr2lakat6CdT dT (1 + 5 * nE) (1 + cc))
      (fun σ =>
        (∀ i, i ≠ b + 1 → i ≠ b + 2 → i ≠ b + 15 → i ≠ b + 16 → i ≠ b + 19 → i ≠ b + 20 →
          i ≠ b + 27 → i ≠ b + 28 → i ≠ b + 29 → i ≠ b + 35 → σ.loc i = loc i) ∧
        σ.loc (b + 1) = ((H + 48 + (1 + 5 * nE) + (1 + cc) + Tb : ℕ) : ℤ) ∧
        σ.loc (b + 2) = ((H + 48 + (1 + 5 * nE) + (1 + cc) : ℕ) : ℤ) ∧
        σ.loc (b + 15) = ((H + 48 : ℕ) : ℤ) ∧
        σ.loc (b + 16) = ((H + 48 + (1 + 5 * nE) : ℕ) : ℤ) ∧
        (∀ x < 1 + 5 * nE, σ.mem (H + 48 + x) = μ (EDG + x)) ∧
        (∀ x < 1 + cc, σ.mem (H + 48 + (1 + 5 * nE) + x) = μ (CLS + x)) ∧
        ∀ a, (a < H + 48 ∨ H + 48 + (1 + 5 * nE) + (1 + cc) ≤ a) → σ.mem a = μ a) := by
  unfold sr2lakat6Cd sr2lakat6CdT
  have hcc1 : ((nC : ℤ) * (1 + (nb : ℤ))) = (cc : ℤ) := by rw [← hcc]; push_cast; ring
  have hEw : (EDG : ℤ) < lim.space := by omega
  ram_apply RamLib.Ends.ramStartList
  ram_refine RamLib.Ends.setAdd ((H + 48 : ℕ) : ℤ) (by c6side) ?_
  ram_refine RamLib.Ends.setAdd ((1 + 5 * nE : ℕ) : ℤ) (by c6side) ?_
  have hmE' : (μ (EDG : ℕ)) = (nE : ℤ) := hmE
  have hdisj1 : (1 + 5 * nE) + (H + 48) ≤ EDG := by omega
  obtain ⟨nn1, hn1⟩ : ∃ n, n = 1 + 5 * nE := ⟨_, rfl⟩
  ram_refine RamLib.Ends.callAdd (sr2lcmECopy_meets (p := iCp) (dp := d + 1) hcp (SRC := EDG) (DST := H + 48)
    (n := 1 + 5 * nE) (μ := μ) (by omega) hsp1 hsw) (by omega) (by c6side) ?_
  intro r M1 hR1
  obtain ⟨hc1, hk1⟩ := hR1
  have hM1C : ∀ x, M1 (CLS + x) = μ (CLS + x) := fun x => hk1 _ (Or.inr (by omega))
  ram_refine RamLib.Ends.setAdd ((H + 48 + (1 + 5 * nE) : ℕ) : ℤ) (by c6side) ?_
  have hM1C0 : M1 CLS = (nC : ℤ) := by
    have := hM1C 0
    simp only [Nat.add_zero] at this
    rw [this, hmC]
  ram_refine RamLib.Ends.setAdd ((1 + cc : ℕ) : ℤ) (by
    simp (disch := omega) [Expr.Gives, Expr.Safe, Expr.val, Op.eval, Function.update_of_ne, abs_le,
      -abs_mul, Limits.Addr, hH, hE, hC, hM1C0, hcc1] <;> push_cast <;> omega) ?_
  ram_refine RamLib.Ends.callAdd (sr2lcmECopy_meets (p := iCp) (dp := d + 1) hcp (SRC := CLS) (DST := H + 48 + (1 + 5 * nE))
    (n := 1 + cc) (μ := M1) (by omega) hsp2 hsw) (by omega) (by c6side) ?_
  intro r M2 hR2
  obtain ⟨hc2, hk2⟩ := hR2
  ram_refine RamLib.Ends.setAdd ((H + 48 + (1 + 5 * nE) + (1 + cc) : ℕ) : ℤ) (by c6side) ?_
  ram_refine RamLib.Ends.setAdd (Tb : ℤ) (hPoly _ _ (fun i hi => by
    simp (disch := omega) [Function.update_of_ne])) ?_
  ram_refine RamLib.Ends.setAdd ((H + 48 + (1 + 5 * nE) + (1 + cc) + Tb : ℕ) : ℤ) (by c6side) ?_
  ram_refine RamLib.Ends.setAdd ((H + 48 : ℕ) : ℤ) (by c6side) ?_
  ram_refine Ends.setVal ((H + 48 + (1 + 5 * nE) : ℕ) : ℤ) ?_ (by c6side) le_rfl
  refine ⟨fun i h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => ?_, ?_, ?_, ?_, ?_, fun x hx => ?_, fun x hx => ?_, fun a ha => ?_⟩
  · simp (disch := omega) [Function.update_of_ne]
  · simp (disch := omega) [Function.update_of_ne]
  · simp (disch := omega) [Function.update_of_ne]
  · simp (disch := omega) [Function.update_of_ne]
  · simp (disch := omega) [Function.update_of_ne]
  · show M2 (H + 48 + x) = _
    rw [hk2 _ (Or.inl (by omega)), hc1 x hx]
  · show M2 (H + 48 + (1 + 5 * nE) + x) = _
    rw [hc2 x hx, hM1C]
  · show M2 a = _
    rw [hk2 a (by omega)]
    exact hk1 a (by omega)

  ram_time? [sr2lkrwPolyE_cost]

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
# Affine wTups prep: prologue with the callee facts discharged (`ModSr2LayAffineKindRamTuAT4bB`)

Prefix `sr2lakat4b`.

**Changes w.r.t. AT4a.** (1) `Sr2lake0LayW.meets` needs `PARB + np <= LAY`, false here (`LAY = TUP+G
< PARB`); so the prologue first COPIES the param block `[PARB, PARB+np)` to `Q = TUP+1` (procedure
`sr2lcmECopyBody`, `x.iCp`, time `16 np + 6`, needs `TUP+1+np <= LAY`, i.e. `hnpG : np + 1 <= G`,
a per-value fact: discharge with `G = cG*S^dG >= np + 1`, `np = sr2lake0Np L` a constant of `L`) and
calls layw with `[TUP+5, LAY, O]`. Cells `[TUP+1, TUP+1+np)` are free (wEdges/REL read only below
`TUP`, the digits and the block at `PARB`; `M[TUP] = CLS` is untouched). (2) Layout (main decision):
tables above everything: `A0 = PARB+np+8` (local b+2), `PB = A0 + Tb` (local b+1), `Tb =
sr2lkrwBnd cT dT` (Ix fields `cT dT`, hyps `hbT`, `hWT`, `hPS : PARB+np+8+Tb+P17D <= space`).
(3) 13 AT3 extras (locals below).

**Locals** (`b = 18 + m`; locals `0..17+m` are the top args, frame kept): `b` H = TUP+3G (header
region `H..H+47` free), `b+1` PB, `b+2` A0, `b+3` O = REL, `b+4` WT = FT+OT, `b+5` WS = FS+OS,
`b+6` NTb, `b+7` 17^dZ, `b+8` 17^dX, `b+9` labT, `b+10` labS, `b+11` UT, `b+12` US, `b+13` tgtW,
`b+14` srcW, `b+15` EDG, `b+16` CLS, `b+17` LAY = TUP+G, `b+18` G, `b+21` dX, `b+22` dZ,
`b+23` OS, `b+24` FS, `b+25` OT, `b+26` FT, `b+30` 2^UT, `b+31` numR/tgtW+1, `b+32` 2^US,
`b+33` nP/srcW+1, `b+34` numJ/nP+1; POOL = local 12, nP = local 11, nb = constant `L.nb`.
Scratch (clobbered): `b+19, b+20, b+27, b+28, b+29, b+35`.

**Discharge points.**
* `hLay`: `QL.meets` at `{lim with space := PARB}` on the copied block, lifted by `sr2lvkpae_restrict`
  (kept `>= PARB`). Needs `hokL : (QL.need eta [N]).Ok {lim with space := PARB} (TUP+G+G) (d+1)`.
* `hRel`: `Sr2lake4RelSpec` at `{lim with space := PARB}`, same lift. `Sr2lcPre` at the restricted
  limits: `sr2lakat4b_preR` (clamped moved CSR `sr2lkrcCsr (sr2lcmPreMove ..)`): the sentinel
  `L_VAL' + lOff + 2^(w+1) <= PARB` follows from `L_VAL' + lOff <= TUP` and the hypothesis
  **`hSent : TUP + 2^(w+1) <= PARB`** (a per-value fact; discharged by the package choice `PARB =
  TUP + bnd`, `bnd = c*S^d >= 2*S >= 2^(w+1)`, `c >= 2`, `d >= 1`). Needs `hokR` at the restricted lim.
* `hEd`: field `Sr2lake2WEdges` at the full lim (`needC` Ok at `PARB + np`), `Sr2lcPre` moved along
  agreement below `TUP` (`sr2lcmPreMove_pre`), `EDG + bE = PARB`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- `Sr2lcPre` at the restricted limits `space := PARB`, on a memory agreeing below `TUP`, for the
clamped moved CSR. The sentinel `L_VAL' + lOff + 2^(w+1) ≤ PARB` follows from
`L_VAL' + lOff ≤ TUP` (clamped CSR) and `TUP + 2^(w+1) ≤ PARB`. -/
theorem sr2lakat4b_preR {S : Sr2NodeSpec} {η : ℚ} {N : ℕ} {es : List ℕ} {numR numI numJ w nP : ℕ}
    {inst : SrListInst numR numI numJ w} {μ μ' : ℕ → ℤ} {csr : SrListCsr inst μ} {lim : Limits}
    {π : Fin numJ → Fin nP} {POOL SLOTS TUP PARB : ℕ}
    (hP : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS TUP) (h : ∀ a < TUP, μ' a = μ a)
    (hT : TUP + 2 ^ (w + 1) ≤ PARB) :
    ∃ csr' : SrListCsr inst μ',
      Sr2lcPre S η N es inst μ' csr' { lim with space := PARB } π POOL SLOTS TUP := by
  have hM := sr2lcmPreMove_pre hP h le_rfl
  have hb : ∀ a, sr2stIn (sr2lcmPreMove hP h) a → a < TUP := fun a ha => hP.room.below a ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := sr2lkrc_blw (sr2lcmPreMove hP h) hb
  refine ⟨sr2lkrcCsr (sr2lcmPreMove hP h), ?_⟩
  exact
    { dom := hP.dom
      size := hP.size
      ord := hP.ord
      pool := hM.pool
      room :=
        { below := fun a ha => by
            unfold sr2stIn at ha
            rcases ha with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ <;> omega
          sentinel := by
            show _ ≤ PARB
            omega
          lrange := fun p hp => by
            have hne : (sr2lcmPreMove hP h).lOff (numR * numJ) ≠ 0 := by
              change p < (sr2lcmPreMove hP h).lOff (numR * numJ) at hp; omega
            have e : (sr2lkrcCsr (sr2lcmPreMove hP h)).L_VAL = (sr2lcmPreMove hP h).L_VAL :=
              sr2lkrc_sel_of_ne hne
            show 0 ≤ μ' ((sr2lkrcCsr (sr2lcmPreMove hP h)).L_VAL + p) ∧
              μ' ((sr2lkrcCsr (sr2lcmPreMove hP h)).L_VAL + p) < 2 ^ w
            rw [e]
            exact hM.room.lrange p hp }
      pool_below := hP.pool_below }

/-- **`hLay`** from the layout-writer contract at `{lim with space := PARB}`. The parameter block
copy at `TUP + 1` is the block the writer reads. -/
theorem sr2lakat4b_callLay {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} (QL : Sr2lake0LayW S L n)
    {η : ℚ} {P : Program} {base : ℕ}
    (hcode : ∀ j < (QL.code η base).length, P[base + j]? = (QL.code η base)[j]?)
    {lim : Limits} {d N : ℕ} {es : List ℕ} {μ : ℕ → ℤ} {TUP PARB LAY SC np : ℕ} (hη : 0 < η)
    (hdom : S.dom (es.map (srExchRate N))) (hseg : Seg μ PARB (sr2lake0Par L n η N es))
    (hnp : np = sr2lake0Np L) (hAL : TUP + 1 + np ≤ LAY)
    (hSC : LAY + (sr2lakqLay (sr2lakLay L n η N es)).length ≤ SC) (hPS : PARB ≤ lim.space)
    (hok : (QL.need η [N]).Ok { lim with space := PARB } SC d) :
    ∀ M0 : ℕ → ℤ, (∀ a, (a < TUP + 1 ∨ TUP + 1 + np ≤ a) → M0 a = μ a) →
      (∀ i < np, M0 (TUP + 1 + i) = μ (PARB + i)) →
      Meets lim P base d [((TUP + 5 : ℕ) : ℤ), (LAY : ℤ), (SC : ℤ)] M0 (QL.T η N es)
        (fun _ μ' => Seg μ' LAY (sr2lakqLay (sr2lakLay L n η N es)) ∧ (∀ a < LAY, μ' a = M0 a) ∧
          ∀ a, PARB ≤ a → μ' a = M0 a) := by
  intro M0 _ hc
  have hl : (sr2lakrvPar L n η N es).length ≤ sr2lake0Np L := by
    have := sr2lake0Par_length L n η N es
    simp only [sr2lake0Par, List.length_append] at this
    omega
  have hs0 : Seg M0 (TUP + 1) (sr2lakrvPar L n η N es) := by
    intro i hi
    rw [hc i (by omega)]
    have := hseg i (by simp only [sr2lake0Par, List.length_append]; omega)
    rw [this]
    simp [sr2lake0Par, List.getElem_append_left hi]
  have hrm : TUP + 1 + sr2lakrmNp L.nb ≤ LAY := by
    have : sr2lake0Np L = sr2lakrmNp L.nb + 4 := rfl
    omega
  have := QL.meets η P base hcode { lim with space := PARB } d N es M0 (TUP + 1) LAY SC hη hdom hs0
    hrm hSC hok
  rw [show TUP + 1 + 4 = TUP + 5 from rfl] at this
  refine (sr2lvkpae_restrict hPS this).mono le_rfl ?_
  rintro r μ' ⟨⟨h1, h2⟩, h3⟩
  exact ⟨h1, h2, h3⟩

/-- **`hRel`** from the REL contract at `{lim with space := PARB}`. -/
theorem sr2lakat4b_callRel {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} {η : ℚ}
    {code : ℕ → List Stmt} {need : List ℕ → Need} {T : ℕ → List ℕ → ℕ}
    (hR : Sr2lake4RelSpec S L n η code need T) {P : Program} {b : ℕ}
    (hcode : Sr2lakptCode code P b) {lim : Limits} {d N : ℕ} {es : List ℕ}
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    {csr : SrListCsr inst μ} {π : Fin numJ → Fin nP} {POOL SLOTS TUP PARB FR LAY O : ℕ}
    (hPre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS TUP)
    (φ : Sr2lakDig (sr2lakLay L n η N es))
    (hdig : Sr2lcDigitsAt μ FR (sr2lcDigits φ))
    (hFR : FR + sr2lagND (sr2lakLay L n η N es) ≤ TUP) (hTL : TUP ≤ LAY)
    (hLO : LAY + (sr2lakqLay (sr2lakLay L n η N es)).length ≤ O)
    (hT : TUP + 2 ^ (w + 1) ≤ PARB) (hPS : PARB ≤ lim.space)
    (hok : (need [N, numR, numI, numJ, 2 ^ w]).Ok { lim with space := PARB } O d) :
    ∀ μ1 : ℕ → ℤ, (∀ a < TUP + 1, μ1 a = μ a) → Seg μ1 LAY (sr2lakqLay (sr2lakLay L n η N es)) →
      (∀ a, PARB ≤ a → μ1 a = μ a) →
      Meets lim P b d (sr2lake4RelArgs FR LAY O) μ1 (T N es)
        (fun r μ' => r = (sr2lake4RelEnd (sr2lakLay L n η N es) O : ℤ) ∧
          Sr2lake4RelAt μ' O φ ∧ (∀ a < O, μ' a = μ1 a) ∧ ∀ a, PARB ≤ a → μ' a = μ1 a) := by
  intro μ1 h1 hseg _
  have hb : ∀ a < TUP, μ1 a = μ a := fun a ha => h1 a (by omega)
  obtain ⟨csr', hP'⟩ := sr2lakat4b_preR hPre hb hT
  have hdig1 : Sr2lcDigitsAt μ1 FR (sr2lcDigits φ) := fun s hs => by
    have : (sr2lcDigits φ).length = sr2lagND (sr2lakLay L n η N es) := by simp [sr2lcDigits]
    rw [hb (FR + s) (by omega)]
    exact hdig s hs
  have := hR P b hcode [] { lim with space := PARB } d N es numR numI numJ w nP inst μ1 csr' π POOL
    SLOTS TUP FR LAY O φ hP' (by omega) hdig1
    (by show FR + sr2lagND (sr2lakLay L n η N es) ≤ O; omega) hseg
    (by show LAY + (sr2lakqLay (sr2lakLay L n η N es)).length ≤ O; omega) hok
  rw [List.append_nil] at this
  refine (sr2lvkpae_restrict hPS this).mono le_rfl ?_
  rintro r μ' ⟨⟨h1, h2, h3⟩, h4⟩
  exact ⟨h1, h2, h3, h4⟩

/-- **`hEd`** from the wEdges field contract (at the full limits; `EDG + bE = PARB`). -/
theorem sr2lakat4b_callEd {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} {η : ℚ} {P : Program}
    {iEd np c cd N0 : ℕ} {needC : List ℕ → Need} {Ted : ℕ → List ℕ → ℕ}
    (hE : Sr2lake2WEdges S L n η P iEd np c cd (sr2lake0Par L n η) needC Ted N0)
    {lim : Limits} {d N : ℕ} {es : List ℕ} {numR numI numJ w nP : ℕ}
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} {csr : SrListCsr inst μ}
    {π : Fin numJ → Fin nP} {POOL SLOTS FR TUP EDG PARB : ℕ} (hN0 : N0 ≤ N)
    (hPre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS TUP)
    (φf : Fin (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).rad)
    (hpe : (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φf) ≤
      (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).peB)
    (hdig : Sr2lcDigitsAt μ FR (sr2lcDigits φf))
    (hFR : FR + (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ TUP)
    (hTE : TUP < EDG) (hEDG : EDG + sr2lkrwBnd c cd (sr2lkrwPs N numR numI numJ w) = PARB)
    (hseg : Seg μ PARB (sr2lake0Par L n η N es)) (hnp : np = sr2lake0Np L)
    (hok : (needC (sr2lkrwPs N numR numI numJ w)).Ok lim (PARB + np) d) :
    ∀ μ4 : ℕ → ℤ, (∀ a < TUP, μ4 a = μ a) → (∀ i < np, μ4 (PARB + i) = μ (PARB + i)) →
      Meets lim P iEd d
        (sr2lcArgs csr N nP POOL SLOTS ++ [(FR : ℤ), (TUP : ℤ), (EDG : ℤ)] ++
          es.map (fun e : ℕ => (e : ℤ)) ++ [(PARB : ℤ)]) μ4 (Ted N es)
        (fun r μ' => ∃ CLS END : ℕ, r = (END : ℤ) ∧ μ' TUP = (CLS : ℤ) ∧ EDG ≤ CLS ∧
          CLS ≤ END ∧ END ≤ PARB ∧
          Sr2lcEdgesLoc μ' EDG CLS L.nb END inst
            ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
            ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).frame φf)
            ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).etup φf)
            (((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).tups φf sr2lcξ0).map
              fun c => (c.pop, c.sig)) ∧
          ∀ a < EDG, a ≠ TUP → μ' a = μ4 a) := by
  intro μ4 h4 hp4
  subst hEDG
  have hPre4 := sr2lcmPreMove_pre hPre h4 le_rfl
  have hdig4 : Sr2lcDigitsAt μ4 FR (sr2lcDigits φf) := fun s hs => by
    have : (sr2lcDigits φf).length = (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).nd := by
      simp [sr2lcDigits]
    rw [h4 (FR + s) (by omega)]
    exact hdig s hs
  have hseg4 : Seg μ4 (EDG + sr2lkrwBnd c cd (sr2lkrwPs N numR numI numJ w))
      (sr2lake0Par L n η N es) := fun i hi => by
    have hl : (sr2lake0Par L n η N es).length = np := by rw [sr2lake0Par_length, hnp]
    rw [hp4 i (by omega)]; exact hseg i hi
  have := hE [] lim d N es numR numI numJ w nP inst μ4 (sr2lcmPreMove hPre h4) π POOL SLOTS FR TUP EDG
    φf hN0 hPre4 hpe hdig4 hFR hTE hseg4 hok
  rw [List.append_nil] at this
  exact this

set_option maxHeartbeats 4000000 in
/-- **`sr2lakat4b_pro_meets`**: the prologue with the callee facts discharged. -/
theorem sr2lakat4b_pro_meets {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} {η : ℚ} {lim : Limits} {P : Program} {d : ℕ} (x : Sr2lakat4bIx)
    (hcp : P[x.iCp]? = some sr2lcmECopyBody)
    (hp17 : P[x.iP17]? = some (sr2lnkrexBody 2 1 x.iDiv x.iPow x.iLog sr2lake6P17E))
    (hdiv : P[x.iDiv]? = some srDivNatBody) (hpow : P[x.iPow]? = some paPow2Body)
    (hlog : P[x.iLog]? = some srLog2Body)
    {N numR numI numJ w nP POOL SLOTS FR PH TUP PARB : ℕ} {es : List ℕ} (hm : es.length = x.m)
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    {lay : Sr2lakLay} {φ : Sr2lakDig lay} {RE : (ℕ → ℤ) → ℕ → ℕ → Prop}
    {G bE Tb EDG WB TLay TRel TEd : ℕ}
    (hG : sr2lkrwBnd x.cG x.dG (sr2lkrwPs N numR numI numJ w) = G)
    (hbE : sr2lkrwBnd x.cE x.dE (sr2lkrwPs N numR numI numJ w) = bE)
    (hbT : sr2lkrwBnd x.cT x.dT (sr2lkrwPs N numR numI numJ w) = Tb)
    (hEDG : EDG + bE = PARB)
    (hlabS : 0 < lay.labS) (hlabT : 0 < lay.labT)
    (hlen : (sr2lakqLay lay).length ≤ G) (hnpG : x.np + 1 ≤ G)
    (hrelG : sr2lagNTb lay * sr2lake4WT lay + sr2lake4WT lay ≤ G)
    (hA0 : TUP + 3 * G + 48 ≤ EDG) (hnp : 4 ≤ x.np)
    (hPS : PARB + x.np + 8 + Tb + sr2lake6P17D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 ≤ lim.depth)
    (hWB : PARB + x.np + 8 + Tb + G + numR + numJ + nP + 2 ^ lay.UT + 2 ^ lay.US + 17 ^ lay.dX + 17 ^ lay.dZ + lay.dX + lay.dZ + lay.labS + lay.labT +
      lay.US + lay.OS + lay.FS + lay.UT + lay.OT + lay.FT + sr2lagNTb lay +
      2 ^ (lay.UT + lay.OT + lay.FT) * lay.labT + 2 ^ (lay.US + lay.OS + lay.FS) * lay.labS + 100 ≤ WB)
    (hWn : (WB : ℤ) ≤ lim.word)
    (hWG : (((x.cG + 1) * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ (x.dG + 1) : ℕ) : ℤ) ≤ lim.word)
    (hWE : (((x.cE + 1) * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ (x.dE + 1) : ℕ) : ℤ) ≤ lim.word)
    (hWT : (((x.cT + 1) * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ (x.dT + 1) : ℕ) : ℤ) ≤ lim.word)
    (hη : 0 < η)
    (QL : Sr2lake0LayW S L n)
    (hcodeL : ∀ j < (QL.code η x.iLay).length, P[x.iLay + j]? = (QL.code η x.iLay)[j]?)
    {relCode : ℕ → List Stmt} {relNeed : List ℕ → Need} {TR : ℕ → List ℕ → ℕ}
    (hRelS : Sr2lake4RelSpec S L n η relCode relNeed TR) (hcodeR : Sr2lakptCode relCode P x.iRel)
    {needC : List ℕ → Need} {Ted : ℕ → List ℕ → ℕ} {N0 : ℕ}
    (hE : Sr2lake2WEdges S L n η P x.iEd x.np x.cE x.dE (sr2lake0Par L n η) needC Ted N0)
    (hN0 : N0 ≤ N) (hlay : lay = sr2lakLay L n η N es) (hnpx : x.np = sr2lake0Np L)
    (hTL : TLay = QL.T η N es) (hTR : TRel = TR N es) (hTE : TEd = Ted N es)
    {π : Fin numJ → Fin nP}
    (hPre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS TUP)
    (φf : Fin (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).rad)
    (hpe : (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φf) ≤
      (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).peB)
    (hdigf : Sr2lcDigitsAt μ FR (sr2lcDigits φf))
    (hFRnd : FR + (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ TUP)
    (hdigs : sr2lcDigits φ = sr2lcDigits φf)
    (hRE : RE = fun μ' CLS END => Sr2lcEdgesLoc μ' EDG CLS L.nb END inst
      ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
      ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).frame φf)
      ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).etup φf)
      (((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).tups φf sr2lcξ0).map
        fun c => (c.pop, c.sig)))
    (hseg : Seg μ PARB (sr2lake0Par L n η N es))
    -- the sentinel fact, a per-value fact (discharged by the package choice `PARB = TUP + bnd`)
    (hSent : TUP + 2 ^ (w + 1) ≤ PARB)
    (hokL : (QL.need η [N]).Ok { lim with space := PARB } (TUP + G + G) (d + 1))
    (hokR : (relNeed [N, numR, numI, numJ, 2 ^ w]).Ok { lim with space := PARB } (TUP + G + G) (d + 1))
    (hokE : (needC (sr2lkrwPs N numR numI numJ w)).Ok lim (PARB + x.np) (d + 1)) :
    Ends lim P d (sr2lakat4bPro x)
      ⟨frame (sr2lake3sArgs csr N nP POOL SLOTS FR PH TUP es PARB), μ⟩
      (sr2lakat4bT x TLay TRel TEd lay.dX lay.dZ (lay.UT + lay.OT + lay.FT)
        (lay.US + lay.OS + lay.FS) lay.UT lay.US
        (srDivNatSteps numR (2 ^ (lay.UT + lay.OT + lay.FT) * lay.labT))
        (srDivNatSteps nP (2 ^ (lay.US + lay.OS + lay.FS) * lay.labS)) (srDivNatSteps numJ nP))
      (fun σ => (∀ i < 18 + x.m, σ.loc i =
          frame (sr2lake3sArgs csr N nP POOL SLOTS FR PH TUP es PARB) i) ∧
        σ.loc (18 + x.m) = ((TUP + 3 * G : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 1) = ((PARB + x.np + 8 + Tb : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 2) = ((PARB + x.np + 8 : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 3) = ((TUP + G + G : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 4) = ((lay.FT + lay.OT : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 5) = ((lay.FS + lay.OS : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 6) = ((sr2lagNTb lay : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 7) = ((17 ^ lay.dZ : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 8) = ((17 ^ lay.dX : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 9) = (lay.labT : ℤ) ∧ σ.loc (18 + x.m + 10) = (lay.labS : ℤ) ∧
        σ.loc (18 + x.m + 11) = (lay.UT : ℤ) ∧ σ.loc (18 + x.m + 12) = (lay.US : ℤ) ∧
        σ.loc (18 + x.m + 13) = ((2 ^ (lay.UT + lay.OT + lay.FT) * lay.labT : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 14) = ((2 ^ (lay.US + lay.OS + lay.FS) * lay.labS : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 15) = (EDG : ℤ) ∧ σ.loc (18 + x.m + 17) = ((TUP + G : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 18) = (G : ℤ) ∧
        σ.loc (18 + x.m + 21) = (lay.dX : ℤ) ∧ σ.loc (18 + x.m + 22) = (lay.dZ : ℤ) ∧
        σ.loc (18 + x.m + 23) = (lay.OS : ℤ) ∧ σ.loc (18 + x.m + 24) = (lay.FS : ℤ) ∧
        σ.loc (18 + x.m + 25) = (lay.OT : ℤ) ∧ σ.loc (18 + x.m + 26) = (lay.FT : ℤ) ∧
        σ.loc (18 + x.m + 30) = ((2 ^ lay.UT : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 31) =
          ((numR / (2 ^ (lay.UT + lay.OT + lay.FT) * lay.labT) + 1 : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 32) = ((2 ^ lay.US : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 33) =
          ((nP / (2 ^ (lay.US + lay.OS + lay.FS) * lay.labS) + 1 : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 34) = ((numJ / nP + 1 : ℕ) : ℤ) ∧
        (∃ CLS END : ℕ, σ.loc (18 + x.m + 16) = (CLS : ℤ) ∧ σ.mem TUP = (CLS : ℤ) ∧ EDG ≤ CLS ∧
          CLS ≤ END ∧ END ≤ PARB ∧ RE σ.mem CLS END) ∧
        Seg σ.mem (TUP + G) (sr2lakqLay lay) ∧ Sr2lake4RelAt σ.mem (TUP + G + G) φ ∧
        ∀ a < TUP, σ.mem a = μ a) := by
  subst hlay hTL hTR hTE
  have hPS' : PARB ≤ lim.space := by omega
  have hnd : sr2lagND (sr2lakLay L n η N es) =
      (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).nd := by
    have := congrArg List.length hdigs
    simpa [sr2lcDigits] using this
  have hdigφ : Sr2lcDigitsAt μ FR (sr2lcDigits φ) := by rw [hdigs]; exact hdigf
  have hLay := sr2lakat4b_callLay QL hcodeL (TUP := TUP) (LAY := TUP + G) (SC := TUP + G + G)
    (np := x.np) hη hPre.dom hseg hnpx (by omega) (by omega) hPS' hokL
  have hRel := sr2lakat4b_callRel hRelS hcodeR hPre φ hdigφ (by rw [hnd]; exact hFRnd) (Nat.le_add_right _ _)
    (LAY := TUP + G) (O := TUP + G + G) (by omega) hSent hPS' hokR
  have hEd := sr2lakat4b_callEd (EDG := EDG) (PARB := PARB) (FR := FR) hE hN0 hPre φf hpe hdigf hFRnd (by omega)
    (by rw [hbE]; exact hEDG) hseg hnpx hokE
  subst hRE
  exact sr2lakat4b_pro_core x hcp hp17 hdiv hpow hlog hm csr hG hbE hbT hPre.pool.2.2.2.1 hEDG hlabS hlabT hlen hnpG hrelG
    hA0 hnp hPS hsw hd hWB hWn hWG hWE hWT hLay hRel hEd

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Affine wTups prep: prologue + copy-down (`ModSr2LayAffineKindRamTuAT6c`)

Prefix `sr2lakat6`. Agent AT6.

## Mechanism
After wEdges (output `[EDG, END)`, `END <= PARB = EDG + bE`), the fragment copies the edge table
(`1 + 5 nE` words, `nE = M[EDG]`) to `EDG' = H + 48` (`H = TUP + 3G`, local b) and the class table
(`1 + (1+nb) nC` words, `nC = M[CLS]`) right behind it to `CLS' = EDG' + 1 + 5 nE` (two `sr2lcmECopyBody`
calls, sizes computed at run time), then sets `A0 := CLS' + 1 + (1+nb) nC`, `PB := A0 + Tb`,
local b+15 := EDG', b+16 := CLS'. Scratch locals `b+19,20,27,28,29,35`.
`sr2lakat6_edges_size`: from `Sr2lcEdgesLoc ..` one proves `EDG+1+5nE <= END` and `CLS+1+(1+nb)nC <= END`
(all table cells are casts of naturals, so a cell outside `[EDG,END)` could be set to -1), hence
`1+5nE <= bE`, `1+(1+nb)nC <= bE`.  `sr2lakat6_edgesAt_copy`: transports `Sr2lcEdgesAt` to the copy.

## Post of `sr2lakat6_pro_meets` (time = AT4b time + `32*bE + 12*x.dT + 200`)
`∃ nE nC cc, (1+L.nb)*nC = cc ∧ <AT4b post with>`: locals as in AT4b except
`loc(b+1) = EDG'+(1+5nE)+(1+cc)+Tb` (PB), `loc(b+2) = EDG'+(1+5nE)+(1+cc)` (A0), `loc(b+15) = EDG'`,
`loc(b+16) = CLS' = EDG'+(1+5nE)`, with `EDG' = TUP+3*G+48`; plus
`σ.mem EDG' = nE`, `σ.mem CLS' = nC`, `RE2 σ.mem EDG' CLS'` where
`RE2 = fun μ E C => Sr2lcEdgesAt μ E C L.nb inst (fam.pv π) (fam.frame φf) (fam.etup φf) (tups.map (pop,sig))`
(the readings AT3d `hed0` and AT3e `hpop0/hsg0` need: take `ed q t` := the table words, `pop τ`, `sg τ r` from
`Sr2lcEdgesAt` for `τ < Toff`; this needs `Toff <= nC`, i.e. hypothesis `hCLSA : CLS'+1+(1+nb)*Toff <= A0`
follows from `Toff <= nC`), and `EDG'+(1+5nE)+(1+cc) <= EDG` (A0 <= original EDG).
Kept: `Seg σ.mem (TUP+G) (sr2lakqLay lay)`, `Sr2lake4RelAt σ.mem (TUP+G+G) φ`, `∀ a < TUP, σ.mem a = μ a`.
Not stated: any frame fact for cells `>= EDG` (cells `>= EDG` are arbitrary after wEdges in AT4b's post; the
param block `[PARB, PARB+np)` is NOT claimed preserved; AT3 scratch above `PB` may clobber it).

## Layout hypotheses (new w.r.t. AT4b, replacing `hA0`)
* `hA6 : TUP + 3*G + 48 + 3*bE <= PARB` (with `EDG + bE = PARB`: `EDG >= H+48+2bE`, so copies are disjoint
  from the sources and `A0 <= EDG`),
* `hnbp : L.nb <= x.np` (word bound for the constant `1+nb`; absorbed in `hWB`'s `np+8+100` slack).
Package choice `PARB = TUP + bnd`: `bnd >= 3*G + 48 + 3*bE + Tb` gives `hA6` and `PB = A0 + Tb <=
EDG + Tb <= PARB` (needs `Tb <= bE`-free form: `A0 <= EDG = PARB - bE`, so `PB <= PARB - bE + Tb <= PARB`
if `Tb <= bE`; otherwise take `bnd >= 3G+48+2bE+Tb`).  `fin <= PB` is `fin - A0 <= Tb`, independent of `A0`.
Word bounds: only `hWB` (unchanged; `PB' + nb + 100 <= PARB + Tb + nb + 100`).  Everything is stated per value.

## AT3 hypotheses with `EDG := EDG'`, `CLS := CLS'` (all hold)
`hEDGh: EDG' < H ∨ H+41 <= EDG'` (EDG'=H+48), `hEDGA: EDG' < A0`, `hEDA: EDG'+1+5nE <= A0` (equal to CLS'),
`hCLSr: CLS'+1+(1+nb)Toff <= SIGA ∧ H+41 <= CLS'`, `hHA: H+41 <= A0`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

/-- AT4b's prologue followed by the copy-down fragment (`nb = L.nb`). -/
def sr2lakat6Pro (x : Sr2lakat4bIx) (nb : ℕ) : Stmt :=
  sr2lakat4bPro x ;; sr2lakat6Cd (18 + x.m) nb x.iCp x.cT x.dT


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Affine wTups prep: the result-block readers (`ModSr2LayAffineKindRamTuAT9a`)

Prefix `sr2lakat9`. Agent AT9. The prep body needs three addresses/values that live only in the locals
of the group program `sr2lakat3Body` (`E9 = G 59`, `TTA = G 64`, `SB nT = M[G 49 + G 31]`). The group
program returns only `fin`, so the prep calls `sr2lakat9Pq e` three times (after `pg`), a procedure
with the SAME 31 args whose body is `sr2lakat3Blk1 (sr2lakat3Blk2 (set 0 e))`; it returns `e` and
leaves the memory unchanged. `sr2lakat9_pq_meets` is the contract, generic in `e`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

/-- The reader procedure: recompute the derived locals, return `e`. -/
def sr2lakat9Pq (e : Expr) : Stmt := sr2lakat3Blk1 (sr2lakat3Blk2 (.set 0 e))

set_option maxHeartbeats 16000000 in
theorem sr2lakat9_pq_meets {lim : Limits} {P : Program} {pq d : ℕ} {e : Expr} {z : ℤ}
    (hpq : P[pq]? = some (sr2lakat9Pq e)) (p : Sr2lakat3P) {μ : ℕ → ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (h9 : 9 ≤ lim.space)
    (hfin : p.fin ≤ p.g.PB) (hPB : p.g.PB ≤ lim.space) (hEDG : p.EDG < lim.space)
    (hC2 : ((p.CLS + 2 : ℕ) : ℤ) ≤ lim.word)
    (hnb : ((1 + p.nb : ℕ) : ℤ) ≤ lim.word) (hU : ((p.pU * p.qU : ℕ) : ℤ) ≤ lim.word)
    (hZX : ((p.g.Z * p.g.X : ℕ) : ℤ) ≤ lim.word) (hS : ((p.pS * p.qS : ℕ) : ℤ) ≤ lim.word)
    (hZ1 : ((p.g.Z * p.g.X * p.g.lT : ℕ) : ℤ) ≤ lim.word)
    (hZ2 : ((p.g.Z * p.g.X * p.g.lT * p.g.lS : ℕ) : ℤ) ≤ lim.word)
    (hZ3 : ((p.g.Z * p.g.X * p.g.lT * p.g.lS * p.g.lT : ℕ) : ℤ) ≤ lim.word)
    (hld : μ (p.g.A0 + p.g.NTb) = (p.g.nT : ℤ)) (hnE : μ p.EDG = (p.nE : ℤ))
    (hnV : μ (p.PV + p.g.nT) = (p.nV : ℤ)) (hnJ : μ (p.PJ + p.g.nT) = (p.nJ : ℤ))
    (hec : e.cost + 1 ≤ 200)
    (he : ∀ loc : ℕ → ℤ, (∀ i < 80, loc i = p.G i) → e.Gives lim ⟨loc, μ⟩ z) :
    Meets lim P pq d p.args μ 400 (fun r μ' => r = z ∧ μ' = μ) := by
  have hspw : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hsw
  have hfw : (p.fin : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast hfin.trans hPB) hsw
  have h9w : (9 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h9) hsw
  have hC1 : ((p.CLS + 1 : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.le_succ _) hC2
  have hw := sr2lakat3_hw (lim := lim) p hfw h9w hC2 hC1 hnb hU hZX hS hZ1 hZ2 hZ3
  refine Meets.of_body hpq ?_
  unfold sr2lakat9Pq
  refine sr2lakat3_blk1 p (fun i hi => sr2lakat3_frame_args p i hi) hw ?_ hsw (by omega) hld
    (by omega) ?_
  · unfold_fin at hfin
    omega
  intro loc2 hl2
  refine sr2lakat3_blk2 p (fun i hi => hl2 i hi) (fun i h1 h2 => hw i (by omega) h2) hsw h9 hEDG hnE
    ?_ hnV ?_ hnJ ?_ ?_ (by omega) ?_
  · unfold_fin at hfin; unfold_fin; omega
  · unfold_fin at hfin; unfold_fin; omega
  · exact le_trans (by exact_mod_cast (show p.PV + p.g.nT ≤ lim.space by
      unfold_fin at hfin; unfold_fin; omega)) hsw
  · exact le_trans (by exact_mod_cast (show p.PJ + p.g.nT ≤ lim.space by
      unfold_fin at hfin; unfold_fin; omega)) hsw
  intro loc3 hl3
  have hg := he loc3 hl3
  refine Ends.setLast ⟨?_, ?_⟩ hg.1 (by omega)
  · simp only [Function.update_self]; exact hg.2
  · rfl


/-- The 31 argument expressions of the group program, from the prologue locals (`b = 18 + m`). -/
def sr2lakat9Args (m nb : ℕ) : List Expr :=
  [v (18 + m), v (18 + m + 1), v (18 + m + 2), v (18 + m + 3), v (18 + m + 4), v (18 + m + 5),
    v (18 + m + 6), v (18 + m + 7), v (18 + m + 8), v (18 + m + 9), v (18 + m + 10),
    v (18 + m + 11), v (18 + m + 12), v 1, v 3, v 11, v (18 + m + 13), v (18 + m + 14),
    v (18 + m + 15), v (18 + m + 16), v 12, k nb, v (18 + m + 25), v (18 + m + 26),
    v (18 + m + 23), v (18 + m + 24), v (18 + m + 30), v (18 + m + 31), v (18 + m + 32),
    v (18 + m + 33), v (18 + m + 34)]


theorem sr2lakat9_args_cost (m nb : ℕ) : ((sr2lakat9Args m nb).map Expr.cost).sum = 31 := by
  simp [sr2lakat9Args, Expr.cost]

/-- The args only read locals `< 18 + m + 35` (and the constant `nb`). -/
theorem sr2lakat9_args_inv (m nb : ℕ) {loc1 loc : ℕ → ℤ} {μ1 μ : ℕ → ℤ}
    (h : ∀ i < 18 + m + 35, loc i = loc1 i) :
    (sr2lakat9Args m nb).map (·.val ⟨loc, μ⟩) = (sr2lakat9Args m nb).map (·.val ⟨loc1, μ1⟩) := by
  simp (disch := omega) [sr2lakat9Args, Expr.val, h]


/-- The tail of the prep: the group program, the three readers, the result block `RB = PARB + np`
(`m = |es|`; locals `b + 36..39` hold `fin`, `E9`, `TTA`, `SB nT`). -/
def sr2lakat9Tail (m np nb pg pq1 pq2 pq3 : ℕ) : Stmt :=
  .call pg (sr2lakat9Args m nb) (18 + m + 36) ;;
  .call pq1 (sr2lakat9Args m nb) (18 + m + 37) ;;
  .call pq2 (sr2lakat9Args m nb) (18 + m + 38) ;;
  .call pq3 (sr2lakat9Args m nb) (18 + m + 39) ;;
  .store (v (17 + m) +' k np) (M (v (18 + m + 15))) ;;
  .store (v (17 + m) +' k (np + 1)) (v (18 + m + 37)) ;;
  .store (v (17 + m) +' k (np + 2)) (v (18 + m + 36)) ;;
  .store (v (17 + m) +' k (np + 3)) (v (18 + m + 39)) ;;
  .store (v (17 + m) +' k (np + 4)) (M (v (18 + m + 2) +' v (18 + m + 6))) ;;
  .store (v (17 + m) +' k (np + 5)) (v (18 + m + 38))

theorem sr2lakat9_gstore {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ} {a e : Expr}
    {A : ℕ} {z : ℤ} {s : Stmt} {Q : State → Prop} {T : ℕ}
    (ha : a.Gives lim ⟨loc, μ⟩ (A : ℤ)) (he : e.Gives lim ⟨loc, μ⟩ z) (hA : A < lim.space)
    (hT : a.cost + e.cost + 1 ≤ T)
    (h : Ends lim P d s ⟨loc, Function.update μ A z⟩ (T - (a.cost + e.cost + 1)) Q) :
    Ends lim P d (.store a e ;; s) ⟨loc, μ⟩ T Q := by
  refine Ends.storeThen ?_ ⟨ha.1, he.1, by rw [ha.2]; exact ⟨by positivity, by exact_mod_cast hA⟩⟩ hT
  rw [ha.2, he.2, Int.toNat_natCast]; exact h

theorem sr2lakat9_gstoreLast {lim : Limits} {P : Program} {d : ℕ} {loc μ : ℕ → ℤ} {a e : Expr}
    {A : ℕ} {z : ℤ} {Q : State → Prop} {T : ℕ}
    (ha : a.Gives lim ⟨loc, μ⟩ (A : ℤ)) (he : e.Gives lim ⟨loc, μ⟩ z) (hA : A < lim.space)
    (hT : a.cost + e.cost + 1 ≤ T) (h : Q ⟨loc, Function.update μ A z⟩) :
    Ends lim P d (.store a e) ⟨loc, μ⟩ T Q := by
  refine Ends.storeLast ?_ ⟨ha.1, he.1, by rw [ha.2]; exact ⟨by positivity, by exact_mod_cast hA⟩⟩ hT
  rw [ha.2, he.2, Int.toNat_natCast]; exact h


theorem sr2lakat9_args_safe (m nb : ℕ) {lim : Limits} {σ : State} (h : (nb : ℤ) ≤ lim.word) :
    ∀ e ∈ sr2lakat9Args m nb, e.Safe lim σ := by
  intro e he
  simp only [sr2lakat9Args, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact trivial | exact h

set_option maxHeartbeats 16000000 in
/-- One reader call. -/
theorem sr2lakat9_rdcall {lim : Limits} {P : Program} {d pq dst m : ℕ} {e : Expr} {z : ℤ}
    (hpq : P[pq]? = some (sr2lakat9Pq e)) (p : Sr2lakat3P) {μ : ℕ → ℤ} {loc : ℕ → ℤ}
    {s : Stmt} {Q : State → Prop} {T : ℕ}
    (hargs : (sr2lakat9Args m p.nb).map (·.val ⟨loc, μ⟩) = p.args)
    (hdep : d < lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h9 : 9 ≤ lim.space)
    (hfin : p.fin ≤ p.g.PB) (hPB : p.g.PB ≤ lim.space) (hEDG : p.EDG < lim.space)
    (hC2 : ((p.CLS + 2 : ℕ) : ℤ) ≤ lim.word)
    (hnb : ((1 + p.nb : ℕ) : ℤ) ≤ lim.word) (hU : ((p.pU * p.qU : ℕ) : ℤ) ≤ lim.word)
    (hZX : ((p.g.Z * p.g.X : ℕ) : ℤ) ≤ lim.word) (hS : ((p.pS * p.qS : ℕ) : ℤ) ≤ lim.word)
    (hZ1 : ((p.g.Z * p.g.X * p.g.lT : ℕ) : ℤ) ≤ lim.word)
    (hZ2 : ((p.g.Z * p.g.X * p.g.lT * p.g.lS : ℕ) : ℤ) ≤ lim.word)
    (hZ3 : ((p.g.Z * p.g.X * p.g.lT * p.g.lS * p.g.lT : ℕ) : ℤ) ≤ lim.word)
    (hld : μ (p.g.A0 + p.g.NTb) = (p.g.nT : ℤ)) (hnE : μ p.EDG = (p.nE : ℤ))
    (hnV : μ (p.PV + p.g.nT) = (p.nV : ℤ)) (hnJ : μ (p.PJ + p.g.nT) = (p.nJ : ℤ))
    (hec : e.cost + 1 ≤ 200)
    (he : ∀ loc : ℕ → ℤ, (∀ i < 80, loc i = p.G i) → e.Gives lim ⟨loc, μ⟩ z)
    (hT : 31 + 2 + 400 ≤ T)
    (h : Ends lim P d s ⟨Function.update loc dst z, μ⟩ (T - (31 + 2 + 400)) Q) :
    Ends lim P d (.call pq (sr2lakat9Args m p.nb) dst ;; s) ⟨loc, μ⟩ T Q := by
  have hnbw : ((p.nb : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.le_add_left _ _) hnb
  have hcost : ((sr2lakat9Args m p.nb).map Expr.cost).sum = 31 := sr2lakat9_args_cost m p.nb
  refine Ends.callThen (sr2lakat9_pq_meets (d := d + 1) hpq p hsw h9 hfin hPB hEDG hC2 hnb hU hZX hS
    hZ1 hZ2 hZ3 hld hnE hnV hnJ hec he) (fun r μ' hR => ?_)
    ⟨sr2lakat9_args_safe m p.nb hnbw, hargs⟩ hdep (by rw [hcost]; omega)
  obtain ⟨hr, hμ⟩ := hR
  subst hr hμ
  rw [hcost]
  exact h

set_option maxHeartbeats 16000000 in
/-- The six stores of the result block. -/
theorem sr2lakat9_stores {lim : Limits} {P : Program} {d m np PARB EDG A0 NTb nE nT : ℕ} {fin E9 TT z3 : ℤ}
    {loc μ : ℕ → ℤ} {T : ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (h17 : loc (17 + m) = (PARB : ℤ)) (hE : loc (18 + m + 15) = (EDG : ℤ))
    (hA : loc (18 + m + 2) = (A0 : ℤ)) (hN : loc (18 + m + 6) = (NTb : ℤ))
    (hf : loc (18 + m + 36) = fin) (h9 : loc (18 + m + 37) = E9) (hT : loc (18 + m + 38) = TT)
    (hz : loc (18 + m + 39) = z3)
    (hμE : μ EDG = (nE : ℤ)) (hμT : μ (A0 + NTb) = (nT : ℤ))
    (hEs : EDG < lim.space) (hAs : A0 + NTb < lim.space)
    (hRB : PARB + np + 5 < lim.space) (hAr : A0 + NTb < PARB + np) (hTT : 60 ≤ T)
    :
    Ends lim P d
      (.store (v (17 + m) +' k np) (M (v (18 + m + 15))) ;;
       .store (v (17 + m) +' k (np + 1)) (v (18 + m + 37)) ;;
       .store (v (17 + m) +' k (np + 2)) (v (18 + m + 36)) ;;
       .store (v (17 + m) +' k (np + 3)) (v (18 + m + 39)) ;;
       .store (v (17 + m) +' k (np + 4)) (M (v (18 + m + 2) +' v (18 + m + 6))) ;;
       .store (v (17 + m) +' k (np + 5)) (v (18 + m + 38))) ⟨loc, μ⟩ T
      (fun σ => σ.mem (PARB + np) = (nE : ℤ) ∧ σ.mem (PARB + np + 1) = E9 ∧
        σ.mem (PARB + np + 2) = fin ∧ σ.mem (PARB + np + 3) = z3 ∧
        σ.mem (PARB + np + 4) = (nT : ℤ) ∧ σ.mem (PARB + np + 5) = TT ∧
        ∀ a, (a < PARB + np ∨ PARB + np + 6 ≤ a) → σ.mem a = μ a) := by
  have hspw : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hsw
  have hwa : ∀ (μ' : ℕ → ℤ) (c : ℕ), c ≤ 5 →
      (v (17 + m) +' k (np + c)).Gives lim ⟨loc, μ'⟩ ((PARB + (np + c) : ℕ) : ℤ) :=
    fun μ' c hc => gv_addN (gv_var h17) (gv_const (le_trans (by exact_mod_cast (by omega : np + c ≤ lim.space)) hsw))
      (le_trans (by exact_mod_cast (by omega : PARB + (np + c) ≤ lim.space)) hsw)
  have hv : ∀ (μ' : ℕ → ℤ) (x : ℕ) (z : ℤ), loc x = z → (v x).Gives lim ⟨loc, μ'⟩ z :=
    fun μ' x z h => gv_var h
  have hM1 : ∀ μ' : ℕ → ℤ, μ' EDG = (nE : ℤ) → (M (v (18 + m + 15))).Gives lim ⟨loc, μ'⟩ (nE : ℤ) :=
    fun μ' h => gv_load (gv_var hE) hEs h
  have hM2 : ∀ μ' : ℕ → ℤ, μ' (A0 + NTb) = (nT : ℤ) →
      (M (v (18 + m + 2) +' v (18 + m + 6))).Gives lim ⟨loc, μ'⟩ (nT : ℤ) :=
    fun μ' h => gv_load (gv_addN (gv_var hA) (gv_var hN) (le_trans (by exact_mod_cast hAs.le) hsw)) hAs h
  have hne : ∀ c c' : ℕ, c ≠ c' → PARB + (np + c) ≠ PARB + (np + c') := by intros; omega
  have hc0 : (v (17 + m) +' k (np + 0)) = (v (17 + m) +' k np) := rfl
  refine sr2lakat9_gstore (a := v (17 + m) +' k np) (hwa μ 0 (by omega)) (hM1 μ hμE) (by omega)
    (by simp [Expr.cost]; omega) ?_
  refine sr2lakat9_gstore (hwa _ 1 (by omega)) (hv _ _ _ h9) (by omega) (by simp [Expr.cost]; omega) ?_
  refine sr2lakat9_gstore (hwa _ 2 (by omega)) (hv _ _ _ hf) (by omega) (by simp [Expr.cost]; omega) ?_
  refine sr2lakat9_gstore (hwa _ 3 (by omega)) (hv _ _ _ hz) (by omega) (by simp [Expr.cost]; omega) ?_
  refine sr2lakat9_gstore (hwa _ 4 (by omega)) (hM2 _ ?_) (by omega) (by simp [Expr.cost]; omega) ?_
  · simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact hμT
  refine sr2lakat9_gstoreLast (hwa _ 5 (by omega)) (hv _ _ _ hT) (by omega) (by simp [Expr.cost]; omega) ?_
  simp only [Function.update_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega
  · intro a ha
    split_ifs <;> first | rfl | omega

set_option maxHeartbeats 16000000 in
theorem sr2lakat9_tail {lim : Limits} {P : Program} {d pg pq1 pq2 pq3 m np Tg : ℕ}
    (p : Sr2lakat3P) {Qg : ℤ → (ℕ → ℤ) → Prop} {loc1 μ1 : ℕ → ℤ} {PARB : ℕ}
    (hq1 : P[pq1]? = some (sr2lakat9Pq (v 59))) (hq2 : P[pq2]? = some (sr2lakat9Pq (v 64)))
    (hq3 : P[pq3]? = some (sr2lakat9Pq (M (v 49 +' v 31))))
    (hpgm : Meets lim P pg (d + 1) p.args μ1 Tg Qg)
    (hQ : ∀ r μ', Qg r μ' → r = (p.fin : ℤ) ∧ μ' (p.g.A0 + p.g.NTb) = (p.g.nT : ℤ) ∧
      μ' p.EDG = (p.nE : ℤ) ∧ μ' (p.PV + p.g.nT) = (p.nV : ℤ) ∧ μ' (p.PJ + p.g.nT) = (p.nJ : ℤ))
    (hargs : (sr2lakat9Args m p.nb).map (·.val ⟨loc1, μ1⟩) = p.args)
    (hl1 : loc1 (17 + m) = (PARB : ℤ)) (hl2 : loc1 (18 + m + 15) = (p.EDG : ℤ))
    (hl3 : loc1 (18 + m + 2) = (p.g.A0 : ℤ)) (hl4 : loc1 (18 + m + 6) = (p.g.NTb : ℤ))
    (hd : d < lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h9 : 9 ≤ lim.space)
    (hfin : p.fin ≤ p.g.PB) (hPB : p.g.PB ≤ lim.space) (hEDG : p.EDG < lim.space)
    (hC2 : ((p.CLS + 2 : ℕ) : ℤ) ≤ lim.word)
    (hnb : ((1 + p.nb : ℕ) : ℤ) ≤ lim.word) (hU : ((p.pU * p.qU : ℕ) : ℤ) ≤ lim.word)
    (hZX : ((p.g.Z * p.g.X : ℕ) : ℤ) ≤ lim.word) (hS : ((p.pS * p.qS : ℕ) : ℤ) ≤ lim.word)
    (hZ1 : ((p.g.Z * p.g.X * p.g.lT : ℕ) : ℤ) ≤ lim.word)
    (hZ2 : ((p.g.Z * p.g.X * p.g.lT * p.g.lS : ℕ) : ℤ) ≤ lim.word)
    (hZ3 : ((p.g.Z * p.g.X * p.g.lT * p.g.lS * p.g.lT : ℕ) : ℤ) ≤ lim.word)
    (hRB : PARB + np + 5 < lim.space) (hPBR : p.g.PB ≤ PARB + np) :
    Ends lim P d (sr2lakat9Tail m np p.nb pg pq1 pq2 pq3) ⟨loc1, μ1⟩ (Tg + 1500)
      (fun σ => ∃ μ', Qg (p.fin : ℤ) μ' ∧ σ.mem (PARB + np) = (p.nE : ℤ) ∧
        σ.mem (PARB + np + 1) = (p.E9 : ℤ) ∧ σ.mem (PARB + np + 2) = (p.fin : ℤ) ∧
        σ.mem (PARB + np + 3) = μ' (p.SB + p.g.nT) ∧ σ.mem (PARB + np + 4) = (p.g.nT : ℤ) ∧
        σ.mem (PARB + np + 5) = (p.TTA : ℤ) ∧
        ∀ a, (a < PARB + np ∨ PARB + np + 6 ≤ a) → σ.mem a = μ' a) := by
  have hspw : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hsw
  have hnbw : ((p.nb : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.le_add_left _ _) hnb
  have hsafe : ∀ e ∈ sr2lakat9Args m p.nb, e.Safe lim ⟨loc1, μ1⟩ := sr2lakat9_args_safe m p.nb hnbw
  have hcost : ((sr2lakat9Args m p.nb).map Expr.cost).sum = 31 := sr2lakat9_args_cost m p.nb
  unfold sr2lakat9Tail
  refine Ends.callThen hpgm (fun r μ2 hR => ?_) ⟨hsafe, hargs⟩ hd (by rw [hcost]; omega)
  obtain ⟨hr, hld, hnE, hnV, hnJ⟩ := hQ r μ2 hR
  subst hr
  rw [hcost]
  have hA : ∀ loc' : ℕ → ℤ, (∀ i < 18 + m + 35, loc' i = loc1 i) →
      (sr2lakat9Args m p.nb).map (·.val ⟨loc', μ2⟩) = p.args := fun loc' h => by
    rw [sr2lakat9_args_inv m p.nb (loc1 := loc1) (μ1 := μ1) h]; exact hargs
  have hup : ∀ (loc' : ℕ → ℤ) (x : ℕ) (r : ℤ), (∀ i < 18 + m + 35, loc' i = loc1 i) →
      18 + m + 35 ≤ x → ∀ i < 18 + m + 35, Function.update loc' x r i = loc1 i :=
    fun loc' x r h hx i hi => by rw [Function.update_of_ne (by omega)]; exact h i hi
  have hE9 : ∀ loc : ℕ → ℤ, (∀ i < 80, loc i = p.G i) → (v 59).Gives lim ⟨loc, μ2⟩ (p.E9 : ℤ) :=
    fun loc hl => gv_var (by show loc 59 = _; rw [hl 59 (by norm_num)]; rfl)
  have hTT : ∀ loc : ℕ → ℤ, (∀ i < 80, loc i = p.G i) → (v 64).Gives lim ⟨loc, μ2⟩ (p.TTA : ℤ) :=
    fun loc hl => gv_var (by show loc 64 = _; rw [hl 64 (by norm_num)]; rfl)
  have hSB : ∀ loc : ℕ → ℤ, (∀ i < 80, loc i = p.G i) →
      (M (v 49 +' v 31)).Gives lim ⟨loc, μ2⟩ (μ2 (p.SB + p.g.nT)) := by
    intro loc hl
    have h49 : loc 49 = (p.SB : ℤ) := by rw [hl 49 (by norm_num)]; rfl
    have h31 : loc 31 = (p.g.nT : ℤ) := by rw [hl 31 (by norm_num)]; rfl
    have hsb : p.SB + p.g.nT < p.fin := by unfold_fin; omega
    exact gv_load (gv_addN (gv_var h49) (gv_var h31) (le_trans (by exact_mod_cast hsb.le.trans (hfin.trans hPB)) hsw))
      (by omega) rfl
  have hl0 : ∀ i < 18 + m + 35, loc1 i = loc1 i := fun _ _ => rfl
  have hsp : 400 ≤ 400 := le_rfl
  refine sr2lakat9_rdcall (dst := 18 + m + 37) (z := (p.E9 : ℤ)) hq1 p (hA _ (hup _ _ _ hl0 (by omega)))
    hd hsw h9 hfin hPB hEDG hC2 hnb hU hZX hS hZ1 hZ2 hZ3 hld hnE hnV hnJ (by simp [Expr.cost]) hE9
    (by omega) ?_
  refine sr2lakat9_rdcall (dst := 18 + m + 38) (z := (p.TTA : ℤ)) hq2 p
    (hA _ (hup _ _ _ (hup _ _ _ hl0 (by omega)) (by omega))) hd hsw h9 hfin hPB hEDG hC2 hnb hU hZX hS
    hZ1 hZ2 hZ3 hld hnE hnV hnJ (by simp [Expr.cost]) hTT (by omega) ?_
  refine sr2lakat9_rdcall (dst := 18 + m + 39) (z := μ2 (p.SB + p.g.nT)) hq3 p
    (hA _ (hup _ _ _ (hup _ _ _ (hup _ _ _ hl0 (by omega)) (by omega)) (by omega))) hd hsw h9 hfin hPB
    hEDG hC2 hnb hU hZX hS hZ1 hZ2 hZ3 hld hnE hnV hnJ (by simp [Expr.cost]) hSB (by omega) ?_
  have hnT' : p.g.A0 + p.g.NTb < lim.space := by unfold_fin at hfin; omega
  have hnT2 : p.g.A0 + p.g.NTb < PARB + np := by unfold_fin at hfin; omega
  refine (sr2lakat9_stores (d := d) (m := m) (np := np) (PARB := PARB) (EDG := p.EDG) (A0 := p.g.A0)
    (NTb := p.g.NTb) (nE := p.nE) (nT := p.g.nT) (fin := (p.fin : ℤ)) (E9 := (p.E9 : ℤ))
    (TT := (p.TTA : ℤ)) (z3 := μ2 (p.SB + p.g.nT)) (T := 60) hsw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hnE hld hEDG hnT' hRB
    hnT2 le_rfl).mono (by omega) ?_
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hl1
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hl2
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hl3
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hl4
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_self]
  · intro σ hσ
    exact ⟨μ2, hR, hσ⟩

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

noncomputable def sr2lakat11PP {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    (TUP G Tb POOL nb numR numJ nP nV nJ nE cc : ℕ) : Sr2lakat3P :=
  sr2lakat3PP φ (TUP + 3 * G) (TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc) + Tb)
    (TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc)) (TUP + G + G) numR numJ nP (TUP + 3 * G + 48)
    (TUP + 3 * G + 48 + (1 + 5 * nE)) POOL nb nE nV nJ

/-- The pure hypotheses of `sr2lakat9_tail`. -/
def Sr2lakat11TailH (lim : Limits) (PARB np : ℕ) (p : Sr2lakat3P) : Prop :=
  (lim.space : ℤ) ≤ lim.word ∧ 9 ≤ lim.space ∧ p.fin ≤ p.g.PB ∧ p.g.PB ≤ lim.space ∧
  p.EDG < lim.space ∧ ((p.CLS + 2 : ℕ) : ℤ) ≤ lim.word ∧ ((1 + p.nb : ℕ) : ℤ) ≤ lim.word ∧
  ((p.pU * p.qU : ℕ) : ℤ) ≤ lim.word ∧ ((p.g.Z * p.g.X : ℕ) : ℤ) ≤ lim.word ∧
  ((p.pS * p.qS : ℕ) : ℤ) ≤ lim.word ∧ ((p.g.Z * p.g.X * p.g.lT : ℕ) : ℤ) ≤ lim.word ∧
  ((p.g.Z * p.g.X * p.g.lT * p.g.lS : ℕ) : ℤ) ≤ lim.word ∧
  ((p.g.Z * p.g.X * p.g.lT * p.g.lS * p.g.lT : ℕ) : ℤ) ≤ lim.word ∧
  PARB + np + 5 < lim.space ∧ p.g.PB ≤ PARB + np

/-- The four readings the tail needs, at the final memory of the group program, from the frame clauses
of the four groups (`R1`, `Ra`, `Rb`, `Rc`) and the readings made by `R1` (`nT`), `Ra` (`nV`, `nJ`). -/
theorem sr2lakat11_readings (p : Sr2lakat3P) {μ0 μ1 μ2 μ3 μ' : ℕ → ℤ}
    (hHA : p.g.H + 41 ≤ p.g.A0) (hEDGh : p.EDG < p.g.H ∨ p.g.H + 41 ≤ p.EDG) (hEDGA : p.EDG < p.g.A0)
    (hAP : p.g.End ≤ p.g.PB)
    (hEDG0 : μ0 p.EDG = (p.nE : ℤ)) (hA0 : μ1 (p.g.A0 + p.g.NTb) = (p.g.nT : ℤ))
    (hV : μ2 (p.PV + p.g.nT) = (p.nV : ℤ)) (hJ : μ2 (p.PJ + p.g.nT) = (p.nJ : ℤ))
    (h1 : ∀ x < p.g.PB, (x < p.g.H ∨ p.g.H + 7 ≤ x) → (x < p.g.A0 ∨ p.g.End ≤ x) → μ1 x = μ0 x)
    (hRa : ∀ x < p.g.PB, (x < p.g.H ∨ p.g.H + 41 ≤ x) → (x < p.RC ∨ p.SB + (p.g.nT + 1) ≤ x) →
      μ2 x = μ1 x)
    (hRb : ∀ x < p.g.PB, (x < p.g.H ∨ p.g.H + 41 ≤ x) → (x < p.INV ∨ p.E9 + p.nE * 9 ≤ x) →
      μ3 x = μ2 x)
    (hRc : ∀ x < p.g.PB, (x < p.g.H ∨ p.g.H + 41 ≤ x) → x < p.SIGA → μ' x = μ3 x)
    (hfin : p.fin ≤ p.g.PB) :
    μ' (p.g.A0 + p.g.NTb) = (p.g.nT : ℤ) ∧ μ' p.EDG = (p.nE : ℤ) ∧
      μ' (p.PV + p.g.nT) = (p.nV : ℤ) ∧ μ' (p.PJ + p.g.nT) = (p.nJ : ℤ) := by
  have e1 : p.g.End = p.g.A0 + (p.g.NTb + 1) + p.g.NTb * p.g.WT + p.g.NTb * p.g.WS +
      p.g.NTb * p.g.WS + p.g.nT + p.g.nT + p.g.nT + p.g.nT := by
    unfold Sr2lakat1GP.End Sr2lakat1GP.A7 Sr2lakat1GP.A6 Sr2lakat1GP.A5 Sr2lakat1GP.A4 Sr2lakat1GP.A3
      Sr2lakat1GP.A2 Sr2lakat1GP.A1
    omega
  have e2 : p.RC = p.g.End := rfl
  have e3 : p.PV + p.g.nT < p.PJ := by unfold Sr2lakat3P.PJ; omega
  have e4 : p.PJ + p.g.nT < p.SB := by unfold Sr2lakat3P.SB; omega
  have e5 : p.SB < p.INV := by unfold Sr2lakat3P.INV; omega
  have e6 : p.INV ≤ p.SIGA := by
    unfold Sr2lakat3P.SIGA Sr2lakat3P.E9 Sr2lakat3P.EN Sr2lakat3P.ER; omega
  have e7 : p.RC ≤ p.PV := by
    unfold Sr2lakat3P.PV Sr2lakat3P.PI Sr2lakat3P.PC Sr2lakat3P.RI; omega
  have e8 : p.SIGA ≤ p.fin := by unfold Sr2lakat3P.fin Sr2lakat3P.JOFA Sr2lakat3P.VOFA Sr2lakat3P.TTA; omega
  have hc3 : ∀ x, x < p.INV → x < p.g.PB → (x < p.g.H ∨ p.g.H + 41 ≤ x) → μ' x = μ2 x := by
    intro x hx hxP hxH
    rw [hRc x hxP hxH (by omega), hRb x hxP hxH (Or.inl hx)]
  have hA0l : p.g.A0 + p.g.NTb < p.RC := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc3 _ (by omega) (by omega) (Or.inr (by omega)), hRa _ (by omega) (Or.inr (by omega)) (Or.inl hA0l)]
    exact hA0
  · rw [hc3 _ (by omega) (by omega) (by rcases hEDGh with h | h <;> [exact Or.inl h; exact Or.inr h]),
      hRa _ (by omega) (by rcases hEDGh with h | h <;> [exact Or.inl h; exact Or.inr h]) (Or.inl (by omega)),
      h1 _ (by omega) (by rcases hEDGh with h | h <;> [exact Or.inl h; (right; omega)]) (Or.inl hEDGA)]
    exact hEDG0
  · rw [hc3 _ (by omega) (by omega) (Or.inr (by omega))]; exact hV
  · rw [hc3 _ (by omega) (by omega) (Or.inr (by omega))]; exact hJ

/-- `hQ` of the prep from the group program's post: the post of `sr2lakat8_meets` gives the tail's readings.
`Rc` is the (abstract) post of group 2c; only its frame clause is used. -/
theorem sr2lakat11_hQ {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (v₀ : Fin numR) (j₀ : Fin numJ) (ed : ℕ → ℕ → ℕ) {μ0 : ℕ → ℤ}
    {H PB A0 REL EDG CLS POOL nb nE nV nJ : ℕ} {Rc : (ℕ → ℤ) → ℤ → (ℕ → ℤ) → Prop}
    (hfin : (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).fin ≤ PB)
    (hHA : H + 41 ≤ A0) (hEDGh : EDG < H ∨ H + 41 ≤ EDG) (hEDGA : EDG < A0)
    (hEDG0 : μ0 EDG = (nE : ℤ))
    (hnVe : nV = sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lakat1NT φ))
    (hnJe : nJ = sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lakat1NT φ))
    (hAP : (sr2lakat1GP φ H PB A0 REL numR numJ nP).End ≤ PB)
    (D : Sr2lakat2GbD) (hRc : ∀ μ3 r μ', Rc μ3 r μ' → ∀ x < PB, (x < H ∨ H + 41 ≤ x) →
      x < (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).SIGA → μ' x = μ3 x) :
    ∀ r μ', sr2lakat3Post (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ)
        (sr2lakat1GrpR φ (sr2lakat1GP φ H PB A0 REL numR numJ nP) numR numJ nP μ0)
        (sr2lakat3RaPost H PB (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).RC (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).RI (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PC (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PI (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PV (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PJ (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).SB (sr2lagNTb lay)
          (lay.FT + lay.OT) (lay.FS + lay.OS) lay.OT lay.FT lay.OS lay.FS (sr2lakat1NT φ)
          (sr2lake4Rel φ) (sr2lake3TRv φ) (fun c s => sr2lake3DSt φ c s (lay.FT + lay.OT))
          (sr2lake3SNv φ) (sr2lagLab φ π v₀ j₀).cR (sr2lagLab φ π v₀ j₀).cJ)
        (fun μ2 => sr2lakat8RbPost D H PB (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).INV (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).KI (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).ER (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).EN (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).E9 nE μ2) Rc r μ' →
      r = ((sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).fin : ℤ) ∧ μ' ((sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).g.A0 + (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).g.NTb) = ((sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).g.nT : ℤ) ∧ μ' (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).EDG = (nE : ℤ) ∧
        μ' ((sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PV + (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).g.nT) = (nV : ℤ) ∧ μ' ((sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PJ + (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).g.nT) = (nJ : ℤ) := by
  intro r μ' hp
  obtain ⟨hr, r1, μ1, r2, μ2, r3, μ3, r4, hR1, hRa, hRb, hRcc⟩ := hp
  refine ⟨hr, ?_⟩
  obtain ⟨-, t0, -, -, -, -, -, -, -, hf1⟩ := hR1
  obtain ⟨-, -, -, -, -, hPVt, hPJt, -, hfa⟩ := hRa
  obtain ⟨-, -, -, -, -, hfb⟩ := hRb
  refine sr2lakat11_readings (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ) hHA hEDGh hEDGA hAP hEDG0 (t0 (sr2lagNTb lay) (by omega)) ?_ ?_
    hf1
    hfa (fun x hx hH hI => hfb x hx hH hI) (hRc μ3 r4 μ' hRcc) hfin
  · have := hPVt (sr2lakat1NT φ) (by omega)
    show μ2 ((sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PV + sr2lakat1NT φ) = _
    rw [this, sr2lakat3_ps00]; exact_mod_cast hnVe.symm
  · have := hPJt (sr2lakat1NT φ) (by omega)
    show μ2 ((sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).PJ + sr2lakat1NT φ) = _
    rw [this, sr2lakat3_ps00]; exact_mod_cast hnJe.symm


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

/-- The log threshold: `N0 = 2^(l0+1)`. -/
noncomputable def sr2lakat13l0 (L : Sr2LaySpec) (n : ℕ) : ℕ :=
  ⌈8 * sr2lakznC L n / ((sr2LSlack : ℚ) : ℝ)⌉₊

theorem sr2lakat13_hℓ (L : Sr2LaySpec) (n : ℕ) {N : ℕ} (hN : 2 ^ (sr2lakat13l0 L n + 1) ≤ N) :
    1 ≤ Nat.log2 N ∧ 8 * sr2lakznC L n ≤ (Nat.log2 N : ℝ) * sr2LSlack := by
  have hσ := sr2LSlack_pos
  have hN0 : N ≠ 0 := by have := Nat.one_le_two_pow (n := sr2lakat13l0 L n + 1); omega
  have hlog : sr2lakat13l0 L n + 1 ≤ Nat.log2 N := (Nat.le_log2 hN0).2 hN
  have hσR : (0 : ℝ) < ((sr2LSlack : ℚ) : ℝ) := by exact_mod_cast hσ
  refine ⟨by omega, ?_⟩
  have h1 := Nat.le_ceil (8 * sr2lakznC L n / ((sr2LSlack : ℚ) : ℝ))
  have h2 : ((sr2lakat13l0 L n : ℕ) : ℝ) ≤ (Nat.log2 N : ℝ) := by
    exact_mod_cast (by omega : sr2lakat13l0 L n ≤ Nat.log2 N)
  exact (div_le_iff₀ hσR).1 (h1.trans h2)

section Cnt

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (n : ℕ)

include hk hL in
/-- **The counts at a digit vector** from `Sr2lcPre`. -/
theorem sr2lakat13_cnt (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L)
    {N : ℕ} (hN : 2 ^ (sr2lakat13l0 L n + 1) ≤ N) {es : List ℕ} {lim : Limits}
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    {csr : SrListCsr inst μ} {π : Fin numJ → Fin nP} {POOL SLOTS BASE : ℕ}
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE)
    (v₀ : Fin numR) (j₀ : Fin numJ) (φ : Sr2lakDig (sr2lakLay L n η N es)) :
    Sr2lakat10Cnt S L n η N es numI inst.capA (sr2lagLab φ π v₀ j₀).nT (sr2lagLab φ π v₀ j₀).cR
      (sr2lagLab φ π v₀ j₀).cJ := by
  obtain ⟨hN1, hℓ⟩ := sr2lakat13_hℓ L n hN
  exact sr2lakat10_main hk hL n hset hF hbig hη hηm hN1 hℓ hpre.dom hpre.size.1 hpre.size.2.1
    hpre.size.2.2.2.1 hpre.pool.2.2.1 hpre.pool.2.2.2.2.2.2.2 hpre.pool.2.2.2.2.2.1 v₀ j₀ φ

end Cnt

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


set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

/-- The data and arithmetic facts of the group program at a prep layout `p`, edge data `ed` and class data
`pop sg`: everything `sr2lakat8_meets` needs besides the memory facts (`hed0 hpool0 hpop0 hsg0`, extracted from `RE2`). -/
structure Sr2lakat12GD (lim : Limits) (P : Program) (pg : ℕ) {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (v₀ : Fin numR) (j₀ : Fin numJ)
    (ed : ℕ → ℕ → ℕ) (pop : ℕ → ℕ) (sg : ℕ → ℕ → ℕ) (p : Sr2lakat3P) (Tgb : ℕ) where
  x1 : ℕ
  pa : ℕ
  pb : ℕ
  pc : ℕ
  x : Sr2lakat1Ix
  ixDs : ℕ
  ixPs : ℕ
  pDs : ℕ
  qDs : ℕ
  pPs : ℕ
  qPs : ℕ
  ixF : ℕ
  ixI : ℕ
  ixR : ℕ
  ixN : ℕ
  ix9 : ℕ
  pI : ℕ
  qI : ℕ
  pR : ℕ
  qR : ℕ
  pN : ℕ
  qN : ℕ
  p9 : ℕ
  q9 : ℕ
  ixS : ℕ
  pS : ℕ
  qS : ℕ
  ixT : ℕ
  pT : ℕ
  qT : ℕ
  ixV : ℕ
  pV : ℕ
  qV : ℕ
  ixJ : ℕ
  pJ : ℕ
  qJ : ℕ
  iDiv : ℕ
  iPow : ℕ
  iLog : ℕ
  BD : ℕ
  BV : ℕ
  BJ : ℕ
  BS : ℕ
  Bu : ℕ
  Bi : ℕ
  K : ℕ
  B : ℕ
  Bu' : ℕ
  Bi' : ℕ
  K' : ℕ
  B' : ℕ
  B9 : ℕ
  BT : ℕ
  Bsg : ℕ
  hpg : P[pg]? = some (sr2lakat3Body x1 pa pb pc)
  hx1 : P[x1]? = some (sr2lakat1GrpBody x)
  hc1 : Sr2lakat1Code P x
  hpa : P[pa]? = some (sr2lakat2GaBody ixDs ixPs)
  hxD : P[ixDs]? = some (sr2lake3sStBody pDs 6)
  hpD : P[pDs]? = some (sr2lake3FillBody qDs)
  hqD : P[qDs]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3DsE)
  hxP : P[ixPs]? = some (sr2lake3sStBody pPs 4)
  hpP : P[pPs]? = some (sr2lake3FillBody qPs)
  hqP : P[qPs]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3PsE)
  hdiv : P[iDiv]? = some srDivNatBody
  hpow : P[iPow]? = some paPow2Body
  hlog : P[iLog]? = some srLog2Body
  hpb : P[pb]? = some (sr2lakat8GbBody ixF ixI ixR ixN ix9)
  hxF : P[ixF]? = some sr2lkrtFillBody
  hxI : P[ixI]? = some (sr2lake3sStBody pI 3)
  hpI : P[pI]? = some (sr2lake3ScatBody qI)
  hqI : P[qI]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3vIvE)
  hxR : P[ixR]? = some (sr2lake3sStBody pR 11)
  hpR : P[pR]? = some (sr2lake3FillBody qR)
  hqR : P[qR]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3ErE)
  hxN : P[ixN]? = some (sr2lake3sStBody pN 11)
  hpN : P[pN]? = some (sr2lake3FillBody qN)
  hqN : P[qN]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3EnE)
  hx9 : P[ix9]? = some (sr2lake3sStBody p9 7)
  hp9 : P[p9]? = some (sr2lake3FillBody q9)
  hq9 : P[q9]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3E9E)
  hpc : P[pc]? = some (sr2lakat2GcBody ixS ixT ixV ixJ)
  hxS : P[ixS]? = some (sr2lake3sStBody pS 3)
  hpS : P[pS]? = some (sr2lake3FillBody qS)
  hqS : P[qS]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3CpE)
  hxT : P[ixT]? = some (sr2lake3sStBody pT 41)
  hpT : P[pT]? = some (sr2lake3FillBody qT)
  hqT : P[qT]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3IlE)
  hxV : P[ixV]? = some (sr2lake3sStBody pV 14)
  hpV : P[pV]? = some (sr2lake3FillBody qV)
  hqV : P[qV]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3vVoE)
  hxJ : P[ixJ]? = some (sr2lake3sStBody pJ 14)
  hpJ : P[pJ]? = some (sr2lake3FillBody qJ)
  hqJ : P[qJ]? = some (sr2lake3XBody iDiv iPow iLog sr2lake3vJoE)
  -- common
  hsw : (lim.space : ℤ) ≤ lim.word
  h9 : 9 ≤ lim.space
  hfin : p.fin ≤ p.g.PB
  hPB : p.g.PB ≤ lim.space
  hEDGs : p.EDG < lim.space
  hC2 : ((p.CLS + 2 : ℕ) : ℤ) ≤ lim.word
  hnb : ((1 + p.nb : ℕ) : ℤ) ≤ lim.word
  hU : ((2 ^ lay.UT * (numR / lay.tgtW + 1) : ℕ) : ℤ) ≤ lim.word
  hZX : ((17 ^ lay.dZ * 17 ^ lay.dX : ℕ) : ℤ) ≤ lim.word
  hS : ((2 ^ lay.US * (nP / lay.srcW + 1) : ℕ) : ℤ) ≤ lim.word
  hZ1 : ((17 ^ lay.dZ * 17 ^ lay.dX * lay.labT : ℕ) : ℤ) ≤ lim.word
  hZ2 : ((17 ^ lay.dZ * 17 ^ lay.dX * lay.labT * lay.labS : ℕ) : ℤ) ≤ lim.word
  hZ3 : ((17 ^ lay.dZ * 17 ^ lay.dX * lay.labT * lay.labS * lay.labT : ℕ) : ℤ) ≤ lim.word
  hHA : p.g.H + 41 ≤ p.g.A0
  hEDGh : p.EDG < p.g.H ∨ p.g.H + 41 ≤ p.EDG
  hEDGA : p.EDG < p.g.A0
  hAP : (sr2lakat1GP φ p.g.H p.g.PB p.g.A0 p.g.REL numR numJ nP).End ≤ p.g.PB
  hg : p.g = sr2lakat1GP φ p.g.H p.g.PB p.g.A0 p.g.REL numR numJ nP
  -- group 1
  hRA : sr2lake4RelEnd lay p.g.REL ≤ p.g.A0
  hRelH : sr2lake4RelEnd lay p.g.REL ≤ p.g.H
  hsp : p.g.PB + sr2lakat1GrpD ≤ lim.space
  hW1 : ((sr2lake3ToffB lay lim.space : ℕ) : ℤ) ≤ lim.word
  hW2 : ((16 * (sr2lagNTb lay * (lay.FT + lay.OT) + (lay.FT + lay.OT) + 2) : ℕ) : ℤ) ≤ lim.word
  hW3 : ((16 * (sr2lagNTb lay * (lay.FS + lay.OS) + (lay.FS + lay.OS) +
      4 * (lay.FT + lay.OT) + 4) : ℕ) : ℤ) ≤ lim.word
  hWr : ((sr2lake4W lay : ℕ) : ℤ) ≤ lim.word
  hW4 : ((sr2lake3CrB lay lim.space numR : ℕ) : ℤ) ≤ lim.word
  hW5 : ((sr2lake3CjB lay lim.space numJ nP : ℕ) : ℤ) ≤ lim.word
  hnP : 1 ≤ nP
  -- group 2a
  hEnda : p.SB + (sr2lakat1NT φ + 1) ≤ p.g.PB
  hBDr : ∀ c < sr2lagNTb lay, ∀ r < lay.FT + lay.OT, sr2lake4Rel φ c r ≤ BD
  hBDt : ∀ c < sr2lagNTb lay, ∀ r < lay.FT + lay.OT, sr2lake3TRv φ c r ≤ BD
  hBDs : ∀ c < sr2lagNTb lay, ∀ r < lay.FS + lay.OS, sr2lake3DSt φ c r (lay.FT + lay.OT) ≤ BD
  hBDn : ∀ c < sr2lagNTb lay, ∀ r < lay.FS + lay.OS, sr2lake3SNv φ c r ≤ BD
  hBV : sr2lake3tPsV (sr2lagLab φ π v₀ j₀).cR (sr2lagLab φ π v₀ j₀).cR 0 (sr2lakat1NT φ) ≤ BV ∧
      ∀ j < sr2lakat1NT φ, (sr2lagLab φ π v₀ j₀).cR j ≤ BV
  hBJ : sr2lake3tPsV (sr2lagLab φ π v₀ j₀).cJ (sr2lagLab φ π v₀ j₀).cJ 0 (sr2lakat1NT φ) ≤ BJ ∧
      ∀ j < sr2lakat1NT φ, (sr2lagLab φ π v₀ j₀).cJ j ≤ BJ
  hBS : sr2lake3tPsV (sr2lagLab φ π v₀ j₀).cR (sr2lagLab φ π v₀ j₀).cJ 1 (sr2lakat1NT φ) ≤ BS ∧
      ∀ j < sr2lakat1NT φ, (sr2lagLab φ π v₀ j₀).cR j ≤ BS ∧ (sr2lagLab φ π v₀ j₀).cJ j ≤ BS
  hsp1 : p.g.PB + sr2lakat2DsD ≤ lim.space
  hsp2 : p.g.PB + sr2lake3tPsD ≤ lim.space
  hWD : ((lim.space + 16 * (BD + (sr2lagNTb lay * (lay.FT + lay.OT) +
      sr2lagNTb lay * (lay.FS + lay.OS)) + ((lay.FT + lay.OT) + (lay.FS + lay.OS)) + 8) : ℕ) : ℤ) ≤ lim.word
  hWV : ((lim.space + BV + 0 + sr2lakat1NT φ + 1 : ℕ) : ℤ) ≤ lim.word
  hWJ : ((lim.space + BJ + 0 + sr2lakat1NT φ + 1 : ℕ) : ℤ) ≤ lim.word
  hWS : ((lim.space + BS + 1 + sr2lakat1NT φ + 1 : ℕ) : ℤ) ≤ lim.word
  -- group 2b
  hEDA : p.EDG + 1 + 5 * p.nE ≤ p.g.A0
  hPOA : p.POOL + numJ ≤ p.g.A0
  hEndb : p.E9 + p.nE * 9 ≤ p.g.PB
  hHI : p.g.H + 41 ≤ p.INV
  hPOr : p.POOL + numJ ≤ p.INV ∧ (p.POOL + numJ ≤ p.g.H ∨ p.g.H + 41 ≤ p.POOL)
  hEDr : p.EDG + 1 + 5 * p.nE ≤ p.INV ∧ (p.EDG + 1 + 5 * p.nE ≤ p.g.H ∨ p.g.H + 41 ≤ p.EDG)
  hedT : ∀ q < p.nE, ed q 4 < sr2lakat1NT φ
  hccC : ∀ t < sr2lakat1NT φ, (sr2lake3CodeOf φ) t < sr2lagNTb lay
  hed1 : ∀ q < p.nE, ed q 1 < numJ
  hBIe : ∀ c < sr2lagNTb lay, ∀ k < lay.FT + lay.OT,
      sr2lakat2Dg 1 (lay.FT + lay.OT) lay.OT lay.FT (sr2lake3TRv φ) (sr2lake3TRv φ) c k ≤ Bi
  hxBe : ∀ i < p.nE, ed i 2 < 2 ^ Bu ∧ ed i 2 ≤ B ∧ ed i 4 ≤ B ∧ (sr2lake3CodeOf φ) (ed i 4) ≤ B ∧
      (sr2lake3CodeOf φ) (ed i 4) * (lay.FT + lay.OT) ≤ B
  hUBe : lay.UT + (lay.FT + lay.OT) + 1 ≤ Bu
  hKe : (2 ^ lay.UT * (numR / lay.tgtW + 1) + B) * 2 ^ (lay.FT + lay.OT) + (lay.FT + lay.OT) * 2 ^ Bi ≤ K
  hwe : 1 ≤ lay.tgtW
  hBIn : ∀ c < sr2lagNTb lay, ∀ k < lay.FS + lay.OS,
      sr2lakat2Dg 3 (lay.FS + lay.OS) lay.OS lay.FS (fun c s => sr2lake3DSt φ c s (lay.FT + lay.OT))
        (sr2lake3SNv φ) c k ≤ Bi'
  hxBn : ∀ i < p.nE, sr2lakat2Pool π (ed i 1) < 2 ^ Bu' ∧ sr2lakat2Pool π (ed i 1) ≤ B' ∧
      ed i 1 ≤ B' ∧ ed i 4 ≤ B' ∧ (sr2lake3CodeOf φ) (ed i 4) ≤ B' ∧
      (sr2lake3CodeOf φ) (ed i 4) * (lay.FS + lay.OS) ≤ B'
  hUBn : lay.US + (lay.FS + lay.OS) + 1 ≤ Bu'
  hKn : (B' * (2 ^ lay.US * (nP / lay.srcW + 1)) + (2 ^ lay.US * (nP / lay.srcW + 1) + B')) *
      2 ^ (lay.FS + lay.OS) + (lay.FS + lay.OS) * 2 ^ Bi' ≤ K'
  hwn : 1 ≤ lay.srcW
  hB9 : ∀ q < p.nE, (sr2lakat3D φ π v₀ j₀ ed).sb (ed q 4) +
      (sr2lakat3D φ π v₀ j₀ ed).er q * (sr2lakat3D φ π v₀ j₀ ed).cj (ed q 4) +
      sr2lakat8En (sr2lakat3D φ π v₀ j₀ ed) q ≤ B9 ∧ (sr2lakat3D φ π v₀ j₀ ed).er q ≤ B9 ∧
      (sr2lakat3D φ π v₀ j₀ ed).cj (ed q 4) ≤ B9 ∧ ed q 0 * nP + sr2lakat2Pool π (ed q 1) ≤ B9 ∧
      ed q 2 * nP + ed q 3 ≤ B9
  hnP9 : nP ≤ B9
  hedB : ∀ q < p.nE, ∀ t < 5, ed q t ≤ B9
  hsp1b : p.g.PB + sr2lake3vIvD ≤ lim.space
  hspE : p.g.PB + sr2lakat2ErD ≤ lim.space
  hspN : p.g.PB + sr2lakat2EnD ≤ lim.space
  hsp9 : p.g.PB + sr2lakat2E9D ≤ lim.space
  hWI : ((lim.space + 16 * (numJ + nP + 8) : ℕ) : ℤ) ≤ lim.word
  hWE : ((lim.space + 32 * (K + 2 * 2 ^ Bu + 2 ^ Bi + Bi + numR + lay.tgtW + p.nE + 4 * B + B +
      (lay.FT + lay.OT) + lay.UT + Bu + nP + 8) : ℕ) : ℤ) ≤ lim.word
  hWN : ((lim.space + 32 * (K' + 2 * 2 ^ Bu' + 2 ^ Bi' + Bi' + nP + lay.srcW + p.nE + 4 * B' + B' +
      (lay.FS + lay.OS) + lay.US + Bu' + nP + 8) : ℕ) : ℤ) ≤ lim.word
  hW9 : ((lim.space + 16 * (B9 + p.nE * 9 + 20) : ℕ) : ℤ) ≤ lim.word
  -- group 2c
  hCLSA : p.CLS + 1 + (1 + p.nb) * (sr2lake4Toff φ (sr2lagNTb lay)) ≤ p.g.A0
  hBsg : ∀ τ < sr2lake4Toff φ (sr2lagNTb lay), ∀ r < p.nb, sg τ r ≤ Bsg
  hHS : p.g.H + 41 ≤ p.SIGA
  hCLSr : p.CLS + 1 + (1 + p.nb) * (sr2lake4Toff φ (sr2lagNTb lay)) ≤ p.SIGA ∧
      (p.CLS + 1 + (1 + p.nb) * (sr2lake4Toff φ (sr2lagNTb lay)) ≤ p.g.H ∨ p.g.H + 41 ≤ p.CLS)
  hBT : ∀ τ < sr2lake4Toff φ (sr2lagNTb lay), pop τ + ((sr2lagLab φ π v₀ j₀).cR) τ +
      ((sr2lagLab φ π v₀ j₀).cJ) τ +
      sr2lake3tPsV (sr2lagLab φ π v₀ j₀).cR (sr2lagLab φ π v₀ j₀).cJ 1 τ +
      sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cR) τ + sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cJ) τ +
      p.nb * τ + p.nb + 8 ≤ BT
  hspS : p.g.PB + sr2lake3tCpD ≤ lim.space
  hspT : p.g.PB + sr2lake3tIlD ≤ lim.space
  hspV : p.g.PB + sr2lake3vVoD ≤ lim.space
  hspJ : p.g.PB + sr2lake3vJoD ≤ lim.space
  hWS' : ((lim.space + 16 * (Bsg + (sr2lake4Toff φ (sr2lagNTb lay)) * p.nb + p.nb + 2) : ℕ) : ℤ) ≤ lim.word
  hWT : ((lim.space + 16 * (BT + 8 * (sr2lake4Toff φ (sr2lagNTb lay)) + 10) : ℕ) : ℤ) ≤ lim.word
  hWV' : ((sr2lake3vVoB lay numR (sr2lake4Toff φ (sr2lagNTb lay))
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lake4Toff φ (sr2lagNTb lay))) lim.space : ℕ) : ℤ) ≤ lim.word
  hWJ' : ((sr2lake3vJoB lay nP numJ (sr2lake4Toff φ (sr2lagNTb lay))
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lake4Toff φ (sr2lagNTb lay))) lim.space : ℕ) : ℤ) ≤ lim.word
  -- time
  htime : sr2lakat1GrpT φ numR numJ nP +
    sr2lakat2Tot (sr2lakat2GaSt ixDs ixPs) (sr2lakat2GaTs (sr2lagNTb lay) (lay.FT + lay.OT)
      (lay.FS + lay.OS) (sr2lakat1NT φ) BD) 0 7 +
    sr2lakat2Tot (sr2lakat8GbSt ixF ixI ixR ixN ix9)
      (sr2lakat8GbTs p.KI p.nE numJ nP (lay.FT + lay.OT) lay.UT lay.tgtW numR (lay.FS + lay.OS) lay.US
        lay.srcW Bu Bi Bu' Bi' B') 0 5 +
    sr2lakat2Tot (sr2lakat2GcSt ixS ixT ixV ixJ)
      (sr2lakat2GcTs (sr2lake4Toff φ (sr2lagNTb lay)) p.nb
        (sr2lake3vVoRT lay numR (sr2lake4Toff φ (sr2lagNTb lay))
          (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lake4Toff φ (sr2lagNTb lay))))
        (sr2lake3vJoRT lay nP (sr2lake4Toff φ (sr2lagNTb lay))
          (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lake4Toff φ (sr2lagNTb lay))))) 0 4 + 1000 ≤ Tgb


/-- Cont without INV/ER/EN (same as AT15's `Sr2lakat15Cont`). -/
def Sr2lakat12Cont15 {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (v₀ : Fin numR) (j₀ : Fin numJ) (ed : ℕ → ℕ → ℕ) (pop : ℕ → ℕ) (sg : ℕ → ℕ → ℕ)
    (p : Sr2lakat3P) (μ' : ℕ → ℤ) : Prop :=
  (∀ i < p.nE * 9, μ' (p.E9 + i) = sr2lakat8E9 (sr2lakat3D φ π v₀ j₀ ed) i) ∧
  (∀ i < (sr2lake4Toff φ (sr2lagNTb lay)) * p.nb, μ' (p.SIGA + i) = (sg (i / p.nb) (i % p.nb) : ℤ)) ∧
  (∀ i < 8 * (sr2lake4Toff φ (sr2lagNTb lay)), μ' (p.TTA + i) =
    (sr2lake3tTtV p.nb p.VOFA p.JOFA p.SIGA pop ((sr2lagLab φ π v₀ j₀).cR) ((sr2lagLab φ π v₀ j₀).cJ)
      (sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cR)) (sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cJ))
      (fun t => sr2lake3tPsV (sr2lagLab φ π v₀ j₀).cR (sr2lagLab φ π v₀ j₀).cJ 1 t) (i % 8) (i / 8) : ℤ)) ∧
  (∀ τ < (sr2lake4Toff φ (sr2lagNTb lay)), ∀ ρ < ((sr2lagLab φ π v₀ j₀).cR) τ,
    μ' (p.VOFA + (sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cR) τ + ρ)) =
      ((fun τ ρ => (((sr2lagLab φ π v₀ j₀).vOf τ ρ).val)) τ ρ : ℤ)) ∧
  (∀ τ < (sr2lake4Toff φ (sr2lagNTb lay)), ∀ ρ < ((sr2lagLab φ π v₀ j₀).cJ) τ,
    μ' (p.JOFA + (sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cJ) τ + ρ)) =
      ((fun τ ρ => (((sr2lagLab φ π v₀ j₀).jOf τ ρ).val)) τ ρ : ℤ))

/-- The strengthened post (definitionally AT15's `Sr2lakat15Qg`). -/
def Sr2lakat12Qg15 {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (v₀ : Fin numR) (j₀ : Fin numJ) (RE2 : (ℕ → ℤ) → ℕ → ℕ → Prop) (TUP : ℕ) (μ : ℕ → ℤ)
    (p : Sr2lakat3P) (r : ℤ) (μ' : ℕ → ℤ) : Prop :=
  r = (p.fin : ℤ) ∧ μ' (p.g.A0 + p.g.NTb) = (p.g.nT : ℤ) ∧ μ' p.EDG = (p.nE : ℤ) ∧
  μ' (p.PV + p.g.nT) = (p.nV : ℤ) ∧ μ' (p.PJ + p.g.nT) = (p.nJ : ℤ) ∧
  μ' (p.SB + p.g.nT) = (sr2lkrtSB (sr2lagLab φ π v₀ j₀) (sr2lagLab φ π v₀ j₀).nT : ℤ) ∧
  RE2 μ' p.EDG p.CLS ∧ (∀ a < TUP, μ' a = μ a) ∧
  ∃ (ed : ℕ → ℕ → ℕ) (pop : ℕ → ℕ) (sg : ℕ → ℕ → ℕ),
    Sr2lakat12Cont15 φ π v₀ j₀ ed pop sg p μ' ∧
    (∀ q < p.nE, ∀ t < 5, μ' (p.EDG + 1 + 5 * q + t) = (ed q t : ℤ)) ∧
    (∀ τ < sr2lake4Toff φ (sr2lagNTb lay), μ' (p.CLS + 1 + (1 + p.nb) * τ) = (pop τ : ℤ)) ∧
    (∀ τ < sr2lake4Toff φ (sr2lagNTb lay), ∀ r < p.nb,
      μ' (p.CLS + 1 + (1 + p.nb) * τ + 1 + r) = (sg τ r : ℤ))

set_option maxHeartbeats 16000000 in
/-- **The group program `Meets` (restricted space)**: from the group data `G` and the memory facts at `μ0`. -/
theorem sr2lakat12_grp15 {lim : Limits} {P : Program} {pg d : ℕ} {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) (v₀ : Fin numR) (j₀ : Fin numJ)
    (hj₀ : j₀.val = 0) (hv₀ : v₀.val = 0) {ed : ℕ → ℕ → ℕ} {pop : ℕ → ℕ} {sg : ℕ → ℕ → ℕ}
    {H PB A0 REL EDG CLS POOL nb nE nV nJ Tgb : ℕ} {μ0 : ℕ → ℤ}
    (G : Sr2lakat12GD lim P pg φ π v₀ j₀ ed pop sg
      (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ) Tgb)
    (hd : d + 5 ≤ lim.depth)
    (hrel : Sr2lake4RelAt μ0 REL φ) (hEDG0 : μ0 EDG = (nE : ℤ))
    (hnVe : nV = sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lakat1NT φ))
    (hnJe : nJ = sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lakat1NT φ))
    {RE2 : (ℕ → ℤ) → ℕ → ℕ → Prop} {TUP : ℕ} {μ : ℕ → ℤ} (hREt : ∀ μb : ℕ → ℤ, (∀ a, EDG ≤ a → a < A0 → μb a = μ0 a) → RE2 μb EDG CLS)
    (hEDGH : H + 41 ≤ EDG) (hTUPH : TUP ≤ H) (hlowT : ∀ a < TUP, μ0 a = μ a)
    (hed0 : ∀ q < nE, ∀ t < 5, μ0 (EDG + 1 + 5 * q + t) = (ed q t : ℤ))
    (hpool0 : ∀ j (hj : j < numJ), μ0 (POOL + j) = ((π ⟨j, hj⟩).val : ℤ))
    (hpop0 : ∀ τ < sr2lake4Toff φ (sr2lagNTb lay), μ0 (CLS + 1 + (1 + nb) * τ) = (pop τ : ℤ))
    (hsg0 : ∀ τ < sr2lake4Toff φ (sr2lagNTb lay), ∀ r < nb,
      μ0 (CLS + 1 + (1 + nb) * τ + 1 + r) = (sg τ r : ℤ)) :
    Meets lim P pg d (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ).args μ0 Tgb
      (Sr2lakat12Qg15 φ π v₀ j₀ RE2 TUP μ (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE nV nJ)) := by
  have hHA : H + 41 ≤ A0 := G.hHA
  have hEDGh : EDG < H ∨ H + 41 ≤ EDG := G.hEDGh
  have hEDGA : EDG < A0 := G.hEDGA
  have hAP : (sr2lakat1GP φ H PB A0 REL numR numJ nP).End ≤ PB := G.hAP
  subst hnVe hnJe
  have hEndc := G.hfin
  have key := sr2lakat8_meets (lim := lim) (P := P) (pg := pg) (d := d) (x1 := G.x1) (pa := G.pa)
    (pb := G.pb) (pc := G.pc) G.hpg φ π v₀ j₀ ed (μ0 := μ0) (H := H) (PB := PB) (A0 := A0) (REL := REL)
    (EDG := EDG) (CLS := CLS) (POOL := POOL) (nb := nb) (nE := nE)
    (by omega) G.hsw G.h9 G.hfin G.hPB G.hEDGs G.hC2 G.hnb G.hU G.hZX G.hS G.hZ1 G.hZ2 G.hZ3
    hHA hEDGh hEDGA hEDG0 rfl rfl hAP (sr2lakat3D φ π v₀ j₀ ed) rfl
    (sr2lakat1_grp_meets (d := d + 1) (hpg := G.hx1) (hc := G.hc1) φ (by omega) hrel G.hRA (Or.inr G.hRelH) hAP
      G.hsp G.hsw G.hW1 G.hW2 G.hW3 G.hWr G.hW4 G.hW5 G.hnP (by omega))
    (fun μ1 r1 hr => sr2lakat3_ga_of_g1 (d := d + 1) (hpg := G.hpa) G.hxD G.hpD G.hqD G.hxP G.hpP G.hqP G.hdiv G.hpow
      G.hlog φ π v₀ j₀ hr hrel G.hRelH hHA hAP rfl rfl rfl rfl rfl rfl rfl G.hEnda G.hBDr G.hBDt G.hBDs
      G.hBDn G.hBV G.hBJ G.hBS G.hsp1 G.hsp2 G.hWD G.hWV G.hWJ G.hWS G.hsw (by omega))
    (fun μ1 r1 μ2 r2 h1 h2 => sr2lakat8_gb_of_g1a (d := d + 1) (hpg := G.hpb) (hxF := G.hxF) (hxI := G.hxI)
      (hpI := G.hpI) (hqI := G.hqI) (hxR := G.hxR) (hpR := G.hpR) (hqR := G.hqR) (hxN := G.hxN)
      (hpN := G.hpN) (hqN := G.hqN) (hx9 := G.hx9) (hp9 := G.hp9) (hq9 := G.hq9) (hdiv := G.hdiv)
      (hpow := G.hpow) (hlog := G.hlog) φ π v₀ j₀ ed (sr2lakat3D φ π v₀ j₀ ed) rfl rfl rfl h1 h2
      rfl rfl rfl rfl rfl rfl rfl rfl hHA hAP G.hEDA G.hPOA
      (fun j hj => hpool0 j hj) (fun q hq t ht => ⟨hed0 q hq t ht, G.hedB q hq t ht⟩)
      (hKI := rfl) (hER := rfl) (hEN := rfl) (hE9 := rfl) (hEnd := G.hEndb) (hHI := G.hHI)
      (hnP := G.hnP) (hPOr := G.hPOr) (hEDr := G.hEDr) (hedT := G.hedT) (hccC := G.hccC)
      (hed1 := G.hed1) (hBIe := G.hBIe) (hxBe := G.hxBe) (hUBe := G.hUBe) (hKe := G.hKe)
      (hwe := G.hwe) (hBIn := G.hBIn) (hxBn := G.hxBn) (hUBn := G.hUBn) (hKn := G.hKn)
      (hwn := G.hwn) (hB9 := G.hB9) (hnP9 := G.hnP9) (hsp1 := G.hsp1b) (hspE := G.hspE)
      (hspN := G.hspN) (hsp9 := G.hsp9) (hWI := G.hWI) (hWE := G.hWE) (hWN := G.hWN) (hW9 := G.hW9)
      (hsw := G.hsw) (hd := by omega))
    (fun μ1 r1 μ2 r2 μ3 r3 h1 h2 h3 => sr2lakat8_gc_of_g1ab (d := d + 1) (hpg := G.hpc)
      φ π v₀ j₀ hj₀ hv₀ ed (sr2lakat3D φ π v₀ j₀ ed) rfl pop sg h1 h2 h3 rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl hHA hAP G.hCLSA hpop0 hsg0 G.hxS G.hpS G.hqS G.hxT G.hpT G.hqT G.hxV G.hpV
      G.hqV G.hxJ G.hpJ G.hqJ G.hdiv G.hpow G.hlog rfl rfl rfl hEndc G.hHS G.hBsg G.hCLSr G.hBT G.hspS
      G.hspT G.hspV G.hspJ G.hWS' G.hWT G.hWV' G.hWJ' G.hsw (by omega))
  refine key.mono G.htime ?_
  intro r μ' hp
  have hq := sr2lakat11_hQ φ π v₀ j₀ ed (μ0 := μ0) G.hfin hHA hEDGh hEDGA hEDG0 rfl rfl hAP
    (sr2lakat3D φ π v₀ j₀ ed) (fun μ3 r μ' h x hx hH hS => h.2.2.2.2.2 x hx hH (Or.inl hS)) r μ' hp
  obtain ⟨hr, r1, μ1, r2, μ2, r3, μ3, r4, hR1, hRa, hRb, hRc⟩ := hp
  have hSP : (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lakat1NT φ))
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lakat1NT φ))).SIGA ≤ PB := G.hEndb
  have hHI : H + 41 ≤ (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lakat1NT φ))
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lakat1NT φ))).INV := G.hHI
  have frO : ∀ x, (x < H ∨ H + 41 ≤ x) → x < (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lakat1NT φ))
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lakat1NT φ))).SIGA → μ' x = μ3 x :=
    fun x h1 h2 => hRc.2.2.2.2.2 x (lt_of_lt_of_le h2 hSP) h1 (Or.inl h2)
  have fr : ∀ x, H + 41 ≤ x → x < (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lakat1NT φ))
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lakat1NT φ))).SIGA → μ' x = μ3 x :=
    fun x h1 h2 => frO x (Or.inr h1) h2
  have hfb := hRb.2.2.2.2.2
  obtain ⟨-, t0, -, -, -, -, -, -, -, hf1⟩ := hR1
  obtain ⟨-, -, -, -, -, -, -, hSBt, hfa⟩ := hRa
  have hA0e : A0 ≤ (sr2lakat1GP φ H PB A0 REL numR numJ nP).End := by
    show A0 ≤ A0 + (sr2lagNTb lay + 1) + sr2lagNTb lay * (lay.FT + lay.OT) +
      sr2lagNTb lay * (lay.FS + lay.OS) + sr2lagNTb lay * (lay.FS + lay.OS) + sr2lakat1NT φ +
      sr2lakat1NT φ + sr2lakat1NT φ + sr2lakat1NT φ
    omega
  have hRS : (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lakat1NT φ))
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lakat1NT φ))).RC ≤ (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lakat1NT φ))
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lakat1NT φ))).SIGA := by
    simp only [Sr2lakat3P.SIGA, Sr2lakat3P.E9, Sr2lakat3P.EN, Sr2lakat3P.ER, Sr2lakat3P.INV,
      Sr2lakat3P.SB, Sr2lakat3P.PJ, Sr2lakat3P.PV, Sr2lakat3P.PI, Sr2lakat3P.PC, Sr2lakat3P.RI]
    omega
  have hRI : (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lakat1NT φ))
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lakat1NT φ))).RC ≤ (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lakat1NT φ))
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lakat1NT φ))).INV := by
    simp only [Sr2lakat3P.INV, Sr2lakat3P.SB, Sr2lakat3P.PJ, Sr2lakat3P.PV, Sr2lakat3P.PI,
      Sr2lakat3P.PC, Sr2lakat3P.RI]
    omega
  have hAS : A0 ≤ (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lakat1NT φ))
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lakat1NT φ))).RC := hA0e
  have hA0PB : A0 ≤ PB := le_trans hA0e hAP
  have fr0 : ∀ x, (x < H ∨ H + 41 ≤ x) → x < A0 → μ' x = μ0 x := by
    intro x h1 h2
    have hxS : x < (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lakat1NT φ))
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lakat1NT φ))).SIGA := by omega
    have hxR : x < (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lakat1NT φ))
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lakat1NT φ))).RC := by omega
    rw [frO x h1 hxS]
    rw [hfb x (show x < PB by omega) h1 (Or.inl (lt_of_lt_of_le hxR hRI))]
    rw [hfa x (show x < PB by omega) h1 (Or.inl hxR)]
    exact hf1 x (show x < PB by omega) (by rcases h1 with h | h; exact Or.inl h; exact Or.inr (show H + 7 ≤ x by omega))
      (Or.inl h2)
  have hEDA : EDG + 1 + 5 * nE ≤ A0 := G.hEDA
  have hEDr : EDG + 1 + 5 * nE ≤ H ∨ H + 41 ≤ EDG := G.hEDr.2
  have hCLSA : CLS + 1 + (1 + nb) * sr2lake4Toff φ (sr2lagNTb lay) ≤ A0 := G.hCLSA
  have hCLSr : CLS + 1 + (1 + nb) * sr2lake4Toff φ (sr2lagNTb lay) ≤ H ∨ H + 41 ≤ CLS := G.hCLSr.2
  refine ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2, ?_, ?_, ?_, ed, pop, sg, ⟨?_,
    hRc.2.1, hRc.2.2.1, hRc.2.2.2.1, hRc.2.2.2.2.1⟩, ?_, ?_, ?_⟩
  · -- SB total
    have hnT' : (sr2lagLab φ π v₀ j₀).nT = sr2lakat1NT φ := sr2lake3_tups_len φ
    rw [hnT', ← sr2lakat7_sb_eq]
    have hlt : sr2lakat1NT φ < sr2lakat1NT φ + 1 := Nat.lt_succ_self _
    have h1 := hSBt (sr2lakat1NT φ) hlt
    show μ' ((sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lakat1NT φ))
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lakat1NT φ))).SB + sr2lakat1NT φ) = _
    have hINVS : (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lakat1NT φ))
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lakat1NT φ))).INV ≤ (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lakat1NT φ))
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lakat1NT φ))).SIGA := by
      simp only [Sr2lakat3P.SIGA, Sr2lakat3P.E9, Sr2lakat3P.EN, Sr2lakat3P.ER]; omega
    have hSBR : (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lakat1NT φ))
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lakat1NT φ))).RC ≤ (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lakat1NT φ))
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lakat1NT φ))).SB := by
      simp only [Sr2lakat3P.SB, Sr2lakat3P.PJ, Sr2lakat3P.PV, Sr2lakat3P.PI, Sr2lakat3P.PC, Sr2lakat3P.RI]; omega
    have hSBI : (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lakat1NT φ))
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lakat1NT φ))).SB + sr2lakat1NT φ < (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lakat1NT φ))
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lakat1NT φ))).INV := by
      simp only [Sr2lakat3P.INV]; show _ < _ + (sr2lakat1NT φ + 1); omega
    have hlt2 : (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lakat1NT φ))
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lakat1NT φ))).SB + sr2lakat1NT φ < (sr2lakat3PP φ H PB A0 REL numR numJ nP EDG CLS POOL nb nE
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR (sr2lakat1NT φ))
      (sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ (sr2lakat1NT φ))).SIGA := lt_of_lt_of_le hSBI hINVS
    rw [frO _ (Or.inr (by omega)) hlt2]
    rw [hfb _ (lt_of_lt_of_le hlt2 hSP) (Or.inr (by omega)) (Or.inl hSBI)]
    exact h1
  · exact hREt μ' (fun a h1 h2 => fr0 a (Or.inr (by omega)) h2)
  · intro a ha
    rw [fr0 a (Or.inl (by omega)) (by omega)]; exact hlowT a ha
  · intro i hi
    rw [fr _ (by simp only [Sr2lakat3P.SIGA, Sr2lakat3P.E9, Sr2lakat3P.EN, Sr2lakat3P.ER] at hSP hHI ⊢; omega)
      (by simp only [Sr2lakat3P.SIGA, Sr2lakat3P.E9, Sr2lakat3P.EN, Sr2lakat3P.ER] at hSP hHI ⊢; omega)]
    exact hRb.2.2.2.2.1 i hi
  · intro q hq t ht
    have hq' : q < nE := hq
    have hx : EDG + 1 + 5 * q + t < EDG + 1 + 5 * nE := by omega
    show μ' (EDG + 1 + 5 * q + t) = _
    rw [fr0 (EDG + 1 + 5 * q + t) (by rcases hEDr with h | h; exact Or.inl (by omega); exact Or.inr (by omega)) (by omega)]
    exact hed0 q hq' t ht
  · intro τ hτ
    have hτ' : τ < sr2lake4Toff φ (sr2lagNTb lay) := hτ
    have hm : (1 + nb) * τ + (1 + nb) ≤ (1 + nb) * sr2lake4Toff φ (sr2lagNTb lay) := by
      have := Nat.mul_le_mul_left (1 + nb) hτ; rw [Nat.mul_succ] at this; exact this
    show μ' (CLS + 1 + (1 + nb) * τ) = _
    rw [fr0 (CLS + 1 + (1 + nb) * τ) (by rcases hCLSr with h | h; exact Or.inl (by omega); exact Or.inr (by omega)) (by omega)]
    exact hpop0 τ hτ'
  · intro τ hτ r hr
    have hr' : r < nb := hr
    have hτ' : τ < sr2lake4Toff φ (sr2lagNTb lay) := hτ
    have hm : (1 + nb) * τ + (1 + nb) ≤ (1 + nb) * sr2lake4Toff φ (sr2lagNTb lay) := by
      have := Nat.mul_le_mul_left (1 + nb) hτ; rw [Nat.mul_succ] at this; exact this
    show μ' (CLS + 1 + (1 + nb) * τ + 1 + r) = _
    rw [fr0 (CLS + 1 + (1 + nb) * τ + 1 + r) (by rcases hCLSr with h | h; exact Or.inl (by omega); exact Or.inr (by omega)) (by omega)]
    exact hsg0 τ hτ' r hr'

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
# AT13b: `sr2lakat13_pro_meets` = `sr2lakat6_pro_meets` with time `16 EB + 16 EC + 12 dT + 200` instead of `32 bE + ..`
Extra hypothesis `hcap` (edge/class counts after wEdges are at most `EB`, `EC`). Everything else verbatim.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 16000000 in
theorem sr2lakat13_pro_meets {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} {η : ℚ} {lim : Limits} {P : Program} {d : ℕ} (x : Sr2lakat4bIx)
    (hcp : P[x.iCp]? = some sr2lcmECopyBody)
    (hp17 : P[x.iP17]? = some (sr2lnkrexBody 2 1 x.iDiv x.iPow x.iLog sr2lake6P17E))
    (hdiv : P[x.iDiv]? = some srDivNatBody) (hpow : P[x.iPow]? = some paPow2Body)
    (hlog : P[x.iLog]? = some srLog2Body)
    {N numR numI numJ w nP POOL SLOTS FR PH TUP PARB : ℕ} {es : List ℕ} (hm : es.length = x.m)
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    {lay : Sr2lakLay} {φ : Sr2lakDig lay} {RE : (ℕ → ℤ) → ℕ → ℕ → Prop}
    {RE2 : (ℕ → ℤ) → ℕ → ℕ → Prop} {G bE Tb EDG WB TLay TRel TEd EB EC : ℕ}
    (hG : sr2lkrwBnd x.cG x.dG (sr2lkrwPs N numR numI numJ w) = G)
    (hbE : sr2lkrwBnd x.cE x.dE (sr2lkrwPs N numR numI numJ w) = bE)
    (hbT : sr2lkrwBnd x.cT x.dT (sr2lkrwPs N numR numI numJ w) = Tb)
    (hEDG : EDG + bE = PARB)
    (hlabS : 0 < lay.labS) (hlabT : 0 < lay.labT)
    (hlen : (sr2lakqLay lay).length ≤ G) (hnpG : x.np + 1 ≤ G)
    (hrelG : sr2lagNTb lay * sr2lake4WT lay + sr2lake4WT lay ≤ G)
    (hA6 : TUP + 3 * G + 48 + 3 * bE ≤ PARB) (hnbp : L.nb ≤ x.np) (hnp : 4 ≤ x.np)
    (hPS : PARB + x.np + 8 + Tb + sr2lake6P17D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 ≤ lim.depth)
    (hWB : PARB + x.np + 8 + Tb + G + numR + numJ + nP + 2 ^ lay.UT + 2 ^ lay.US + 17 ^ lay.dX + 17 ^ lay.dZ + lay.dX + lay.dZ + lay.labS + lay.labT +
      lay.US + lay.OS + lay.FS + lay.UT + lay.OT + lay.FT + sr2lagNTb lay +
      2 ^ (lay.UT + lay.OT + lay.FT) * lay.labT + 2 ^ (lay.US + lay.OS + lay.FS) * lay.labS + 100 ≤ WB)
    (hWn : (WB : ℤ) ≤ lim.word)
    (hWG : (((x.cG + 1) * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ (x.dG + 1) : ℕ) : ℤ) ≤ lim.word)
    (hWE : (((x.cE + 1) * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ (x.dE + 1) : ℕ) : ℤ) ≤ lim.word)
    (hWT : (((x.cT + 1) * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ (x.dT + 1) : ℕ) : ℤ) ≤ lim.word)
    (hη : 0 < η)
    (QL : Sr2lake0LayW S L n)
    (hcodeL : ∀ j < (QL.code η x.iLay).length, P[x.iLay + j]? = (QL.code η x.iLay)[j]?)
    {relCode : ℕ → List Stmt} {relNeed : List ℕ → Need} {TR : ℕ → List ℕ → ℕ}
    (hRelS : Sr2lake4RelSpec S L n η relCode relNeed TR) (hcodeR : Sr2lakptCode relCode P x.iRel)
    {needC : List ℕ → Need} {Ted : ℕ → List ℕ → ℕ} {N0 : ℕ}
    (hE : Sr2lake2WEdges S L n η P x.iEd x.np x.cE x.dE (sr2lake0Par L n η) needC Ted N0)
    (hN0 : N0 ≤ N) (hlay : lay = sr2lakLay L n η N es) (hnpx : x.np = sr2lake0Np L)
    (hTL : TLay = QL.T η N es) (hTR : TRel = TR N es) (hTE : TEd = Ted N es)
    {π : Fin numJ → Fin nP}
    (hPre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS TUP)
    (φf : Fin (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).rad)
    (hpe : (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φf) ≤
      (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).peB)
    (hdigf : Sr2lcDigitsAt μ FR (sr2lcDigits φf))
    (hFRnd : FR + (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ TUP)
    (hdigs : sr2lcDigits φ = sr2lcDigits φf)
    (hRE : RE = fun μ' CLS END => Sr2lcEdgesLoc μ' EDG CLS L.nb END inst
      ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
      ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).frame φf)
      ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).etup φf)
      (((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).tups φf sr2lcξ0).map
        fun c => (c.pop, c.sig)))
    (hRE2 : RE2 = fun μ' E C => Sr2lcEdgesAt μ' E C L.nb inst
      ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
      ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).frame φf)
      ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).etup φf)
      (((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).tups φf sr2lcξ0).map
        fun c => (c.pop, c.sig)))
    (hcap : ∀ μ' CLS END, RE μ' CLS END → ∀ nE nC : ℕ, μ' EDG = (nE : ℤ) → μ' CLS = (nC : ℤ) →
      1 + 5 * nE ≤ EB ∧ 1 + (1 + L.nb) * nC ≤ EC)
    (hseg : Seg μ PARB (sr2lake0Par L n η N es))
    -- the sentinel fact, a per-value fact (discharged by the package choice `PARB = TUP + bnd`)
    (hSent : TUP + 2 ^ (w + 1) ≤ PARB)
    (hokL : (QL.need η [N]).Ok { lim with space := PARB } (TUP + G + G) (d + 1))
    (hokR : (relNeed [N, numR, numI, numJ, 2 ^ w]).Ok { lim with space := PARB } (TUP + G + G) (d + 1))
    (hokE : (needC (sr2lkrwPs N numR numI numJ w)).Ok lim (PARB + x.np) (d + 1)) :
    Ends lim P d (sr2lakat6Pro x L.nb)
      ⟨frame (sr2lake3sArgs csr N nP POOL SLOTS FR PH TUP es PARB), μ⟩
      (sr2lakat4bT x TLay TRel TEd lay.dX lay.dZ (lay.UT + lay.OT + lay.FT)
        (lay.US + lay.OS + lay.FS) lay.UT lay.US
        (srDivNatSteps numR (2 ^ (lay.UT + lay.OT + lay.FT) * lay.labT))
        (srDivNatSteps nP (2 ^ (lay.US + lay.OS + lay.FS) * lay.labS)) (srDivNatSteps numJ nP) +
        (16 * EB + 16 * EC + 12 * x.dT + 200))
      (fun σ => ∃ nE nC cc : ℕ, (1 + L.nb) * nC = cc ∧ (∀ i < 18 + x.m, σ.loc i =
          frame (sr2lake3sArgs csr N nP POOL SLOTS FR PH TUP es PARB) i) ∧
        σ.loc (18 + x.m) = ((TUP + 3 * G : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 1) = ((TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc) + Tb : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 2) = ((TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc) : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 3) = ((TUP + G + G : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 4) = ((lay.FT + lay.OT : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 5) = ((lay.FS + lay.OS : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 6) = ((sr2lagNTb lay : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 7) = ((17 ^ lay.dZ : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 8) = ((17 ^ lay.dX : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 9) = (lay.labT : ℤ) ∧ σ.loc (18 + x.m + 10) = (lay.labS : ℤ) ∧
        σ.loc (18 + x.m + 11) = (lay.UT : ℤ) ∧ σ.loc (18 + x.m + 12) = (lay.US : ℤ) ∧
        σ.loc (18 + x.m + 13) = ((2 ^ (lay.UT + lay.OT + lay.FT) * lay.labT : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 14) = ((2 ^ (lay.US + lay.OS + lay.FS) * lay.labS : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 15) = ((TUP + 3 * G + 48 : ℕ) : ℤ) ∧ σ.loc (18 + x.m + 17) = ((TUP + G : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 18) = (G : ℤ) ∧
        σ.loc (18 + x.m + 21) = (lay.dX : ℤ) ∧ σ.loc (18 + x.m + 22) = (lay.dZ : ℤ) ∧
        σ.loc (18 + x.m + 23) = (lay.OS : ℤ) ∧ σ.loc (18 + x.m + 24) = (lay.FS : ℤ) ∧
        σ.loc (18 + x.m + 25) = (lay.OT : ℤ) ∧ σ.loc (18 + x.m + 26) = (lay.FT : ℤ) ∧
        σ.loc (18 + x.m + 30) = ((2 ^ lay.UT : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 31) =
          ((numR / (2 ^ (lay.UT + lay.OT + lay.FT) * lay.labT) + 1 : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 32) = ((2 ^ lay.US : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 33) =
          ((nP / (2 ^ (lay.US + lay.OS + lay.FS) * lay.labS) + 1 : ℕ) : ℤ) ∧
        σ.loc (18 + x.m + 34) = ((numJ / nP + 1 : ℕ) : ℤ) ∧
        (σ.loc (18 + x.m + 16) = ((TUP + 3 * G + 48 + (1 + 5 * nE) : ℕ) : ℤ) ∧
          σ.mem (TUP + 3 * G + 48) = (nE : ℤ) ∧ σ.mem (TUP + 3 * G + 48 + (1 + 5 * nE)) = (nC : ℤ) ∧
          RE2 σ.mem (TUP + 3 * G + 48) (TUP + 3 * G + 48 + (1 + 5 * nE)) ∧
          TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc) ≤ EDG) ∧
        Seg σ.mem (TUP + G) (sr2lakqLay lay) ∧ Sr2lake4RelAt σ.mem (TUP + G + G) φ ∧
        ∀ a < TUP, σ.mem a = μ a) := by
  have hA0 : TUP + 3 * G + 48 ≤ EDG := by omega
  have h4 := sr2lakat4b_pro_meets (PH := PH) x hcp hp17 hdiv hpow hlog hm csr hG hbE hbT hEDG hlabS hlabT hlen hnpG
    hrelG hA0 hnp hPS hsw hd hWB hWn hWG hWE hWT hη QL hcodeL hRelS hcodeR hE hN0 hlay hnpx hTL hTR
    hTE hPre φf hpe hdigf hFRnd hdigs hRE hseg hSent hokL hokR hokE
  have hfr5 : ∀ i < 5, frame (sr2lake3sArgs csr N nP POOL SLOTS FR PH TUP es PARB) i =
      ((sr2lkrwPs N numR numI numJ w).getD i 0 : ℕ) := by
    intro i hi
    interval_cases i <;> simp [frame, sr2lake3sArgs, sr2lcArgs, sr2stCsrArgs, sr2lkrwPs]
  subst hRE hRE2
  refine Ends.seq _ (16 * EB + 16 * EC + 12 * x.dT + 200) (h4.mono le_rfl ?_) le_rfl
  intro σ hσ
  obtain ⟨hl0, hb, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15, hb17,
    hb18, hb21, hb22, hb23, hb24, hb25, hb26, hb30, hb31, hb32, hb33, hb34,
    ⟨CLS, END, hb16, hmT, hEC, hCE, hEP, hREs⟩, hseg', hrel', hbl⟩ := hσ
  obtain ⟨nE, nC, hmE, hmC, hs1, hs2⟩ := sr2lakat6_edges_size hREs
  obtain ⟨cc, hcc⟩ : ∃ cc, (1 + L.nb) * nC = cc := ⟨_, rfl⟩
  rw [hcc] at hs2
  obtain ⟨hnE, hnC⟩ := hcap σ.mem CLS END hREs nE nC hmE hmC
  rw [hcc] at hnC
  have hsE : 1 + 5 * nE ≤ bE := by omega
  have hsC : 1 + cc ≤ bE := by omega
  have hd1 : TUP + 3 * G + 48 + (1 + 5 * nE) ≤ EDG := by omega
  have hd2 : TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc) ≤ CLS := by omega
  have hsp1 : EDG + (1 + 5 * nE) ≤ lim.space := by omega
  have hsp2 : CLS + (1 + cc) ≤ lim.space := by omega
  have hW : ((TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc) + Tb + L.nb + 100 : ℕ) : ℤ) ≤ lim.word := by
    have : TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc) + Tb + L.nb + 100 ≤ WB := by
      have hA : TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc) ≤ PARB := by omega
      clear * - hA hnbp hWB
      generalize TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc) = A at hA ⊢
      generalize 2 ^ lay.UT = p1 at hWB
      generalize 2 ^ lay.US = p2 at hWB
      generalize 17 ^ lay.dX = p3 at hWB
      generalize 17 ^ lay.dZ = p4 at hWB
      omega
    exact le_trans (by exact_mod_cast this) hWn
  have hcd := sr2lakat6_cd_ends (lim := lim) (P := P) (d := d) (b := 18 + x.m) (nb := L.nb) (iCp := x.iCp)
    (cT := x.cT) (dT := x.dT) hcp (loc := σ.loc) (μ := σ.mem) (H := TUP + 3 * G) (EDG := EDG)
    (CLS := CLS) (nE := nE) (nC := nC) (cc := cc) (Tb := Tb) hcc hb hb15 hb16 hmE hmC hd1 hEC hd2 hsp1
    hsp2 hsw (by omega) (fun loc' μ' hl => by
      have hh : ∀ i < 5, (⟨loc', μ'⟩ : State).loc i = ((sr2lkrwPs N numR numI numJ w).getD i 0 : ℕ) := by
        intro i hi
        show loc' i = _
        rw [hl i hi, hl0 i (by omega), hfr5 i hi]
      rw [← hbT]
      exact ⟨sr2lkrwPolyE_safe hh _ _ hWT, sr2lkrwPolyE_val hh _ _⟩) hW (by omega)
  refine hcd.mono (by unfold sr2lakat6CdT; omega) ?_
  rintro σ' ⟨hloc, hp1, hp2, hp15, hp16, hcpE, hcpC, hfr⟩
  have hcE : ∀ x < 1 + 5 * nE, σ'.mem (TUP + 3 * G + 48 + x) = σ.mem (EDG + x) := hcpE
  have hcC : ∀ x < 1 + (1 + L.nb) * nC, σ'.mem (TUP + 3 * G + 48 + (1 + 5 * nE) + x) = σ.mem (CLS + x) := by
    rw [hcc]; exact hcpC
  have hl : ∀ i, i ≠ 18 + x.m + 1 → i ≠ 18 + x.m + 2 → i ≠ 18 + x.m + 15 → i ≠ 18 + x.m + 16 →
      i ≠ 18 + x.m + 19 → i ≠ 18 + x.m + 20 → i ≠ 18 + x.m + 27 → i ≠ 18 + x.m + 28 →
      i ≠ 18 + x.m + 29 → i ≠ 18 + x.m + 35 → σ'.loc i = σ.loc i := hloc
  refine ⟨nE, nC, cc, hcc, fun i hi => ?_, ?_, hp1, hp2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hp15, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨hp16, ?_, ?_, ?_, ?_⟩, ?_, ?_, fun a ha => ?_⟩
  · rw [hl i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]
    exact hl0 i hi
  · rw [hl _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact hb
  · rw [hl _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact hb3
  · rw [hl _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact hb4
  · rw [hl _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact hb5
  · rw [hl _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact hb6
  · rw [hl _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact hb7
  · rw [hl _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact hb8
  · rw [hl _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact hb9
  · rw [hl _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact hb10
  · rw [hl _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact hb11
  · rw [hl _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact hb12
  · rw [hl _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact hb13
  · rw [hl _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact hb14
  · rw [hl _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact hb17
  · rw [hl _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact hb18
  · rw [hl _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact hb21
  · rw [hl _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact hb22
  · rw [hl _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact hb23
  · rw [hl _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact hb24
  · rw [hl _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact hb25
  · rw [hl _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact hb26
  · rw [hl _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact hb30
  · rw [hl _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact hb31
  · rw [hl _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact hb32
  · rw [hl _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact hb33
  · rw [hl _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]; exact hb34
  · rw [hcE 0 (by omega)]; simpa using hmE
  · have := hcC 0 (by omega)
    simp only [Nat.add_zero] at this
    rw [this]; exact hmC
  · exact sr2lakat6_edgesAt_copy (hREs σ.mem (fun _ _ _ => rfl)) hmE hmC hcE hcC
  · omega
  · intro i hi
    show σ'.mem (TUP + G + i) = _
    rw [hfr _ (Or.inl (by omega))]
    exact hseg' i hi
  · obtain ⟨r1, r2⟩ := hrel'
    refine ⟨fun c hc k hk => ?_, fun k hk => ?_⟩
    · have := sr2lakat4_addr_lt (REL := TUP + G + G) (n := sr2lagNTb lay) (WT := sr2lake4WT lay) hc hk
      rw [hfr _ (Or.inl (by omega))]
      exact r1 c hc k hk
    · rw [hfr _ (Or.inl (by omega))]
      exact r2 k hk
  · rw [hfr a (by omega)]
    exact hbl a ha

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

/-- The table content of the group program post (as `Sr2lakat12Cont`, without INV/ER/EN). -/
def Sr2lakat15Cont {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (v₀ : Fin numR) (j₀ : Fin numJ) (ed : ℕ → ℕ → ℕ) (pop : ℕ → ℕ) (sg : ℕ → ℕ → ℕ)
    (p : Sr2lakat3P) (μ' : ℕ → ℤ) : Prop :=
  (∀ i < p.nE * 9, μ' (p.E9 + i) = sr2lakat8E9 (sr2lakat3D φ π v₀ j₀ ed) i) ∧
  (∀ i < (sr2lake4Toff φ (sr2lagNTb lay)) * p.nb, μ' (p.SIGA + i) = (sg (i / p.nb) (i % p.nb) : ℤ)) ∧
  (∀ i < 8 * (sr2lake4Toff φ (sr2lagNTb lay)), μ' (p.TTA + i) =
    (sr2lake3tTtV p.nb p.VOFA p.JOFA p.SIGA pop ((sr2lagLab φ π v₀ j₀).cR) ((sr2lagLab φ π v₀ j₀).cJ)
      (sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cR)) (sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cJ))
      (fun t => sr2lake3tPsV (sr2lagLab φ π v₀ j₀).cR (sr2lagLab φ π v₀ j₀).cJ 1 t) (i % 8) (i / 8) : ℤ)) ∧
  (∀ τ < (sr2lake4Toff φ (sr2lagNTb lay)), ∀ ρ < ((sr2lagLab φ π v₀ j₀).cR) τ,
    μ' (p.VOFA + (sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cR) τ + ρ)) =
      ((fun τ ρ => (((sr2lagLab φ π v₀ j₀).vOf τ ρ).val)) τ ρ : ℤ)) ∧
  (∀ τ < (sr2lake4Toff φ (sr2lagNTb lay)), ∀ ρ < ((sr2lagLab φ π v₀ j₀).cJ) τ,
    μ' (p.JOFA + (sr2lake3vPS ((sr2lagLab φ π v₀ j₀).cJ) τ + ρ)) =
      ((fun τ ρ => (((sr2lagLab φ π v₀ j₀).jOf τ ρ).val)) τ ρ : ℤ))

/-- **The strengthened group post `Qg15`** (what the prep needs; `RE2` is the edge/class table predicate at the
pro post, `TUP`, `μ` the memory at the prep call). -/
def Sr2lakat15Qg {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (v₀ : Fin numR) (j₀ : Fin numJ) (RE2 : (ℕ → ℤ) → ℕ → ℕ → Prop) (TUP : ℕ) (μ : ℕ → ℤ)
    (p : Sr2lakat3P) (r : ℤ) (μ' : ℕ → ℤ) : Prop :=
  r = (p.fin : ℤ) ∧ μ' (p.g.A0 + p.g.NTb) = (p.g.nT : ℤ) ∧ μ' p.EDG = (p.nE : ℤ) ∧
  μ' (p.PV + p.g.nT) = (p.nV : ℤ) ∧ μ' (p.PJ + p.g.nT) = (p.nJ : ℤ) ∧
  μ' (p.SB + p.g.nT) = (sr2lkrtSB (sr2lagLab φ π v₀ j₀) (sr2lagLab φ π v₀ j₀).nT : ℤ) ∧
  RE2 μ' p.EDG p.CLS ∧ (∀ a < TUP, μ' a = μ a) ∧
  ∃ (ed : ℕ → ℕ → ℕ) (pop : ℕ → ℕ) (sg : ℕ → ℕ → ℕ),
    Sr2lakat15Cont φ π v₀ j₀ ed pop sg p μ' ∧
    (∀ q < p.nE, ∀ t < 5, μ' (p.EDG + 1 + 5 * q + t) = (ed q t : ℤ)) ∧
    (∀ τ < sr2lake4Toff φ (sr2lagNTb lay), μ' (p.CLS + 1 + (1 + p.nb) * τ) = (pop τ : ℤ)) ∧
    (∀ τ < sr2lake4Toff φ (sr2lagNTb lay), ∀ r < p.nb,
      μ' (p.CLS + 1 + (1 + p.nb) * τ + 1 + r) = (sg τ r : ℤ))


variable {numR numI numJ w nP : ℕ}

set_option maxHeartbeats 8000000 in
/-- **Step 3 bridge**: the prep post (`Sr2lakat15Qg` at `μ'`, result block and frame at `μf`) gives `Sr2lake3sPost`. -/
theorem sr2lakat15_bridge {lim : Limits} {inst : SrListInst numR numI numJ w} {μ0 μ' μf : ℕ → ℤ}
    (csr : SrListCsr inst μ0) (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP)
    {lay : Sr2lakLay} (φ : Sr2lakDig lay) (v₀ : Fin numR) (j₀ : Fin numJ)
    (hlab : Sr2lvtLabOK inst π F (sr2lagLab φ π v₀ j₀))
    (hcls : ∀ (x : Fin numR) (a : Fin nP), (F.cls (x, a)).val = x.val * nP + a.val)
    {RE2 : (ℕ → ℤ) → ℕ → ℕ → Prop} {TUP PARB np BND TC : ℕ} {p : Sr2lakat3P} {r : ℤ}
    (hQ : Sr2lakat15Qg φ π v₀ j₀ RE2 TUP μ0 p r μ')
    (hRE : ∀ μ'' E C, RE2 μ'' E C → ∃ lst : List (Sr2lcEdge numR numJ nP), lst.Nodup ∧
      lst.toFinset = sr2lcEdges inst π F ∧ μ'' E = (lst.length : ℤ) ∧
      (∀ q (hq : q < lst.length),
        μ'' (E + 1 + 5 * q) = ((lst[q]).1.val : ℤ) ∧ μ'' (E + 1 + 5 * q + 1) = ((lst[q]).2.1.val : ℤ) ∧
        μ'' (E + 1 + 5 * q + 2) = ((lst[q]).2.2.1.val : ℤ) ∧ μ'' (E + 1 + 5 * q + 3) = ((lst[q]).2.2.2.val : ℤ) ∧
        μ'' (E + 1 + 5 * q + 4) = ((sr2lagLab φ π v₀ j₀).etup lst[q] : ℤ)) ∧
      (∀ τ < (sr2lagLab φ π v₀ j₀).nT, ((sr2lagLab φ π v₀ j₀).sig τ).length = p.nb) ∧
      (∀ τ < (sr2lagLab φ π v₀ j₀).nT, μ'' (C + 1 + (1 + p.nb) * τ) = ((sr2lagLab φ π v₀ j₀).pop τ : ℤ) ∧
        ∀ r < p.nb, μ'' (C + 1 + (1 + p.nb) * τ + 1 + r) = ((((sr2lagLab φ π v₀ j₀).sig τ).getD r 0 : ℕ) : ℤ)))
    (hEb : ∀ (lst : List (Sr2lcEdge numR numJ nP)), lst.toFinset = sr2lcEdges inst π F →
      ∀ x ∈ lst, Sr2lakat7Eb φ π v₀ j₀ x)
    (hnT : (sr2lagLab φ π v₀ j₀).nT = p.g.nT)
    (hNT : sr2lake4Toff φ (sr2lagNTb lay) = p.g.nT)
    (hnV : p.nV = sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR p.g.nT)
    (hnJ : p.nJ = sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ p.g.nT)
    (hE9lo : TUP + 1 + 16 * p.g.nT ≤ p.E9)
    (hfin : p.fin ≤ PARB + np)
    (hμ : ∀ a, (a < PARB + np ∨ PARB + np + 6 ≤ a) → μf a = μ' a)
    (hRB : μf (PARB + np) = (p.nE : ℤ) ∧ μf (PARB + np + 1) = (p.E9 : ℤ) ∧ μf (PARB + np + 2) = (p.fin : ℤ) ∧
      μf (PARB + np + 3) = μ' (p.SB + p.g.nT) ∧ μf (PARB + np + 4) = (p.g.nT : ℤ) ∧
      μf (PARB + np + 5) = (p.TTA : ℤ))
    (hEw : ∀ (lst : List (Sr2lcEdge numR numJ nP)), lst.Nodup → lst.toFinset = sr2lcEdges inst π F → ∀ q, q < lst.length → ∀ f < 9,
      (sr2lkrtEd π F (sr2lagLab φ π v₀ j₀) lst q f : ℤ) ≤ lim.word)
    (hTE : ∀ lst : List (Sr2lcEdge numR numJ nP), lst.Nodup → lst.toFinset = sr2lcEdges inst π F → sr2lkrtTEnd csr (sr2lagLab φ π v₀ j₀) lst p.fin ≤ BND)
    (hTEs : ∀ lst : List (Sr2lcEdge numR numJ nP), lst.Nodup → lst.toFinset = sr2lcEdges inst π F → sr2lkrtTEnd csr (sr2lagLab φ π v₀ j₀) lst p.fin ≤ lim.space)
    (hTC : ∀ lst : List (Sr2lcEdge numR numJ nP), lst.Nodup → lst.toFinset = sr2lcEdges inst π F → sr2lkrtCoreT csr (sr2lagLab φ π v₀ j₀) lst ≤ TC) :
    Sr2lake3sPost lim csr π F (sr2lagLab φ π v₀ j₀) μf TUP (PARB + np) BND TC := by
  obtain ⟨-, hA0, hEDG, -, -, hSBt, hre, hlow, ed, pop, sg, hC, hed, hpop, hsg⟩ := hQ
  obtain ⟨lst, hnd, hset, hl0, hlf, hsl, hcl⟩ := hRE μ' _ _ hre
  have hlen : lst.length = p.nE := by rw [hEDG] at hl0; exact_mod_cast hl0.symm
  obtain ⟨hC1, hC2, hC3, hC4, hC5⟩ := hC
  have hfinE : p.E9 + 9 * lst.length = p.SIGA := by rw [hlen]; unfold Sr2lakat3P.SIGA; ring
  have hlay1 : p.SIGA + p.g.nT * p.nb = p.TTA := rfl
  have hlay2 : p.TTA + 8 * p.g.nT = p.VOFA := rfl
  have hlay3 : p.VOFA + sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR p.g.nT = p.JOFA := by rw [← hnV]; rfl
  have hlay4 : p.JOFA + sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ p.g.nT = p.fin := by rw [← hnJ]; rfl
  have hle1 : p.E9 ≤ p.SIGA := by rw [← hfinE]; omega
  have hle2 : p.SIGA ≤ p.TTA := by rw [← hlay1]; omega
  have hle3 : p.TTA ≤ p.VOFA := by rw [← hlay2]; omega
  have hle4 : p.VOFA ≤ p.JOFA := by rw [← hlay3]; omega
  have hle5 : p.JOFA ≤ p.fin := by rw [← hlay4]; omega
  have hf : ∀ a, a < p.fin → μf a = μ' a := fun a ha => hμ a (Or.inl (by omega))
  have hnTT := hnT
  have hCt : ∀ τ, τ < p.g.nT → τ < sr2lake4Toff φ (sr2lagNTb lay) := fun τ h => by rw [hNT]; exact h
  have hEb' := hEb lst hset
  have hed' : ∀ q (hq : q < lst.length), ed q 0 = lst[q].1.val ∧ ed q 1 = lst[q].2.1.val ∧
      ed q 2 = lst[q].2.2.1.val ∧ ed q 3 = lst[q].2.2.2.val ∧
      ed q 4 = (sr2lagLab φ π v₀ j₀).etup lst[q] := by
    intro q hq
    have hqE : q < p.nE := by omega
    have e0 : μ' (p.EDG + 1 + 5 * q) = (ed q 0 : ℤ) := hed q hqE 0 (by norm_num)
    have e1 : μ' (p.EDG + 1 + 5 * q + 1) = (ed q 1 : ℤ) := hed q hqE 1 (by norm_num)
    have e2 : μ' (p.EDG + 1 + 5 * q + 2) = (ed q 2 : ℤ) := hed q hqE 2 (by norm_num)
    have e3 : μ' (p.EDG + 1 + 5 * q + 3) = (ed q 3 : ℤ) := hed q hqE 3 (by norm_num)
    have e4 : μ' (p.EDG + 1 + 5 * q + 4) = (ed q 4 : ℤ) := hed q hqE 4 (by norm_num)
    obtain ⟨f0, f1, f2, f3, f4⟩ := hlf q hq
    exact ⟨by exact_mod_cast e0.symm.trans f0, by exact_mod_cast e1.symm.trans f1,
      by exact_mod_cast e2.symm.trans f2, by exact_mod_cast e3.symm.trans f3,
      by exact_mod_cast e4.symm.trans f4⟩
  refine sr2lakat7_post (pop := pop) (sg := sg) (μ0 := μ0) (TUP := TUP) (RB := PARB + np) (BND := BND) (TC := TC) (E9 := p.E9)
    (SIGA := p.SIGA) (TTA := p.TTA) (VOFA := p.VOFA) (JOFA := p.JOFA) csr π F φ v₀ j₀ lst hnd hset hlab hcls hnT
    (fun τ hτ => by rw [← hnT] at hτ; exact hsl τ hτ) hEb' hE9lo (by omega) (by omega) (by omega) hlay3.symm
    ed (sr2lakat3D φ π v₀ j₀ ed).er (sr2lakat8En (sr2lakat3D φ π v₀ j₀ ed))
    (fun t => sr2lake3tPsV (sr2lagLab φ π v₀ j₀).cR (sr2lagLab φ π v₀ j₀).cJ 1 t)
    (sr2lagLab φ π v₀ j₀).cJ (sr2lakat2Pool π) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hEw lst hnd hset) (by rw [hlay4]; exact hTE lst hnd hset) (by rw [hlay4]; exact hTEs lst hnd hset) (hTC lst hnd hset) ?_
  · intro i hi
    rw [hf _ (by omega)]
    exact hC1 i (by rw [← hlen]; exact hi)
  · exact hed'
  · intro q hq
    obtain ⟨h0, h1, h2, h3, h4⟩ := hed' q hq
    exact sr2lakat7_er_eq φ π v₀ j₀ ed (hEb' _ (List.getElem_mem hq)) h4 h2
  · intro q hq
    obtain ⟨h0, h1, h2, h3, h4⟩ := hed' q hq
    exact sr2lakat7_en_eq φ π v₀ j₀ ed (hEb' _ (List.getElem_mem hq)) h4 h1
  · intro τ _; exact sr2lakat7_sb_eq _ τ
  · intro τ _; rfl
  · intro q hq
    obtain ⟨h0, h1, h2, h3, h4⟩ := hed' q hq
    rw [h1]; simp [sr2lakat2Pool, (lst[q]).2.1.isLt]
  · intro τ h
    have := hcl τ (by rw [hnT]; exact h)
    exact_mod_cast (hpop τ (hCt τ h)).symm.trans this.1
  · intro τ h r hr
    have := (hcl τ (by rw [hnT]; exact h)).2 r hr
    exact_mod_cast (hsg τ (hCt τ h) r hr).symm.trans this
  · intro i hi
    rw [hf _ (by omega)]
    exact hC2 i (by rw [hNT]; exact hi)
  · intro i hi
    rw [hf _ (by omega)]
    exact hC3 i (by rw [hNT]; exact hi)
  · intro τ hτ ρ hρ
    have := sr2lakat7_ps_succ_le (sr2lagLab φ π v₀ j₀).cR hτ
    rw [hf _ (by omega)]
    exact hC4 τ (hCt τ hτ) ρ hρ
  · intro τ hτ ρ hρ
    have := sr2lakat7_ps_succ_le (sr2lagLab φ π v₀ j₀).cJ hτ
    rw [hf _ (by omega)]
    exact hC5 τ (hCt τ hτ) ρ hρ
  · obtain ⟨b0, b1, b2, b3, b4, b5⟩ := hRB
    refine ⟨by rw [b0, hlen], b1, ?_, ?_, b4, b5⟩
    · rw [b2, ← hlay4]
    · rw [b3, hSBt, hnT]
  · intro a ha
    rw [hμ a (Or.inl (by omega)), hlow a ha]


/-- The bridge hypotheses other than `hQ` and the memory facts, packaged (for one `p`). -/
structure Sr2lakat15BH {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ} (lim : Limits)
    (csr : SrListCsr inst μ0) (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP)
    {lay : Sr2lakLay} (φ : Sr2lakDig lay) (v₀ : Fin numR) (j₀ : Fin numJ)
    (RE2 : (ℕ → ℤ) → ℕ → ℕ → Prop) (TUP PARB np BND TC : ℕ) (p : Sr2lakat3P) : Prop where
  hRE : ∀ μ'' E C, RE2 μ'' E C → ∃ lst : List (Sr2lcEdge numR numJ nP), lst.Nodup ∧
      lst.toFinset = sr2lcEdges inst π F ∧ μ'' E = (lst.length : ℤ) ∧
      (∀ q (hq : q < lst.length),
        μ'' (E + 1 + 5 * q) = ((lst[q]).1.val : ℤ) ∧ μ'' (E + 1 + 5 * q + 1) = ((lst[q]).2.1.val : ℤ) ∧
        μ'' (E + 1 + 5 * q + 2) = ((lst[q]).2.2.1.val : ℤ) ∧ μ'' (E + 1 + 5 * q + 3) = ((lst[q]).2.2.2.val : ℤ) ∧
        μ'' (E + 1 + 5 * q + 4) = ((sr2lagLab φ π v₀ j₀).etup lst[q] : ℤ)) ∧
      (∀ τ < (sr2lagLab φ π v₀ j₀).nT, ((sr2lagLab φ π v₀ j₀).sig τ).length = p.nb) ∧
      (∀ τ < (sr2lagLab φ π v₀ j₀).nT, μ'' (C + 1 + (1 + p.nb) * τ) = ((sr2lagLab φ π v₀ j₀).pop τ : ℤ) ∧
        ∀ r < p.nb, μ'' (C + 1 + (1 + p.nb) * τ + 1 + r) = ((((sr2lagLab φ π v₀ j₀).sig τ).getD r 0 : ℕ) : ℤ))
  hEb : ∀ (lst : List (Sr2lcEdge numR numJ nP)), lst.toFinset = sr2lcEdges inst π F →
      ∀ x ∈ lst, Sr2lakat7Eb φ π v₀ j₀ x
  hnT : (sr2lagLab φ π v₀ j₀).nT = p.g.nT
  hNT : sr2lake4Toff φ (sr2lagNTb lay) = p.g.nT
  hnV : p.nV = sr2lake3vPS (sr2lagLab φ π v₀ j₀).cR p.g.nT
  hnJ : p.nJ = sr2lake3vPS (sr2lagLab φ π v₀ j₀).cJ p.g.nT
  hE9lo : TUP + 1 + 16 * p.g.nT ≤ p.E9
  hfin : p.fin ≤ PARB + np
  hEw : ∀ (lst : List (Sr2lcEdge numR numJ nP)), lst.Nodup → lst.toFinset = sr2lcEdges inst π F → ∀ q, q < lst.length → ∀ f < 9,
      (sr2lkrtEd π F (sr2lagLab φ π v₀ j₀) lst q f : ℤ) ≤ lim.word
  hTE : ∀ lst : List (Sr2lcEdge numR numJ nP), lst.Nodup → lst.toFinset = sr2lcEdges inst π F → sr2lkrtTEnd csr (sr2lagLab φ π v₀ j₀) lst p.fin ≤ BND
  hTEs : ∀ lst : List (Sr2lcEdge numR numJ nP), lst.Nodup → lst.toFinset = sr2lcEdges inst π F → sr2lkrtTEnd csr (sr2lagLab φ π v₀ j₀) lst p.fin ≤ lim.space
  hTC : ∀ lst : List (Sr2lcEdge numR numJ nP), lst.Nodup → lst.toFinset = sr2lcEdges inst π F → sr2lkrtCoreT csr (sr2lagLab φ π v₀ j₀) lst ≤ TC

/-- **Step 3, prep `Meets`**: from the `Ends` of the prep body with the `Qg15` post to the `Meets` with `Sr2lake3sPost`
(the `hpos` clause of `sr2lake3s_top_meets`). `pF nE nC cc` is `sr2lakat11PP ..`, `Side` the pro-post side facts. -/
theorem sr2lakat15_prep_meets {lim : Limits} {P : Program} {pp d : ℕ} {body : Stmt}
    {inst : SrListInst numR numI numJ w} {μ0 : ℕ → ℤ} (csr : SrListCsr inst μ0)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP)
    {lay : Sr2lakLay} (φ : Sr2lakDig lay) (v₀ : Fin numR) (j₀ : Fin numJ)
    (hlab : Sr2lvtLabOK inst π F (sr2lagLab φ π v₀ j₀))
    (hcls : ∀ (x : Fin numR) (a : Fin nP), (F.cls (x, a)).val = x.val * nP + a.val)
    {RE2 : (ℕ → ℤ) → ℕ → ℕ → Prop} {TUP PARB np BND TC Tp : ℕ} {args : List ℤ}
    (pF : ℕ → ℕ → ℕ → Sr2lakat3P) (Side : ℕ → ℕ → ℕ → Prop)
    (hp : P[pp]? = some body)
    (hEnds : Ends lim P d body ⟨frame args, μ0⟩ Tp (fun σ => ∃ nE nC cc : ℕ, Side nE nC cc ∧
      ∃ μ', Sr2lakat15Qg φ π v₀ j₀ RE2 TUP μ0 (pF nE nC cc) ((pF nE nC cc).fin : ℤ) μ' ∧
        σ.mem (PARB + np) = ((pF nE nC cc).nE : ℤ) ∧ σ.mem (PARB + np + 1) = ((pF nE nC cc).E9 : ℤ) ∧
        σ.mem (PARB + np + 2) = ((pF nE nC cc).fin : ℤ) ∧
        σ.mem (PARB + np + 3) = μ' ((pF nE nC cc).SB + (pF nE nC cc).g.nT) ∧
        σ.mem (PARB + np + 4) = ((pF nE nC cc).g.nT : ℤ) ∧ σ.mem (PARB + np + 5) = ((pF nE nC cc).TTA : ℤ) ∧
        ∀ a, (a < PARB + np ∨ PARB + np + 6 ≤ a) → σ.mem a = μ' a))
    (hBH : ∀ nE nC cc, Side nE nC cc →
      Sr2lakat15BH lim csr π F φ v₀ j₀ RE2 TUP PARB np BND TC (pF nE nC cc)) :
    Meets lim P pp d args μ0 Tp (fun _ μf => Sr2lake3sPost lim csr π F (sr2lagLab φ π v₀ j₀) μf TUP (PARB + np) BND TC) := by
  refine Meets.of_body hp (hEnds.mono le_rfl ?_)
  rintro σ ⟨nE, nC, cc, hs, μ', hQ, b0, b1, b2, b3, b4, b5, hfr⟩
  have H := hBH nE nC cc hs
  exact sr2lakat15_bridge csr π F φ v₀ j₀ hlab hcls hQ H.hRE H.hEb H.hnT H.hNT H.hnV H.hnJ H.hE9lo H.hfin hfr
    ⟨b0, b1, b2, b3, b4, b5⟩ H.hEw H.hTE H.hTEs H.hTC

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


variable {numR numI numJ w nP : ℕ}

/-- (copy of DoneF, which does not typecheck) degenerate tuples. -/
theorem sr2lakat16_tups_deg (geo : Sr2lakGeoMap) (η : ℚ) (N : ℕ) (es : List ℕ)
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)
    (h : ¬ (0 < numR ∧ 0 < numJ))
    (φ : Fin (sr2lakFam geo η N es inst π rd).nd → Fin (sr2lakFam geo η N es inst π rd).rad)
    (ξ : ℕ → ZMod (2 ^ w)) : (sr2lakFam geo η N es inst π rd).tups φ ξ = [] := by
  have key : ∀ (F : Sr2lcFam numR numJ w nP), F = sr2lakDegFam (geo.deg η N es inst π rd) π →
      ∀ φ' : Fin F.nd → Fin F.rad, F.tups φ' ξ = [] := by
    rintro F rfl φ'; rfl
  exact key _ (sr2lakFam_deg geo η N es inst π rd h) φ

/-- positive tuples; frame only through `nCls` (the frame types differ propositionally). -/
theorem sr2lakat16_tups_pos (geo : Sr2lakGeoMap) (η : ℚ) (N : ℕ) (es : List ℕ)
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w)
    (hR : 0 < numR) (hJ : 0 < numJ)
    (φ : Fin (sr2lakFam geo η N es inst π rd).nd → Fin (sr2lakFam geo η N es inst π rd).rad)
    (ξ : ℕ → ZMod (2 ^ w)) :
    ∃ φ' : Fin (geo.fd η N es inst π rd hR hJ).nd → Fin (geo.fd η N es inst π rd hR hJ).rad,
      (sr2lakFam geo η N es inst π rd).tups φ ξ =
        sr2lvtTups inst π (((geo.fd η N es inst π rd hR hJ).dat φ').frame π) rd ξ
          ((geo.fd η N es inst π rd hR hJ).dat φ').lab ∧
      ((sr2lakFam geo η N es inst π rd).frame φ).nCls = (((geo.fd η N es inst π rd hR hJ).dat φ').frame π).nCls ∧
      sr2lcDigits φ' = sr2lcDigits φ := by
  have key : ∀ (F : Sr2lcFam numR numJ w nP), F = sr2lakFamOf (geo.fd η N es inst π rd hR hJ) inst π rd →
      ∀ φ0 : Fin F.nd → Fin F.rad,
        ∃ φ' : Fin (geo.fd η N es inst π rd hR hJ).nd → Fin (geo.fd η N es inst π rd hR hJ).rad,
          F.tups φ0 ξ = sr2lvtTups inst π (((geo.fd η N es inst π rd hR hJ).dat φ').frame π) rd ξ
            ((geo.fd η N es inst π rd hR hJ).dat φ').lab ∧
          (F.frame φ0).nCls = (((geo.fd η N es inst π rd hR hJ).dat φ').frame π).nCls ∧
          sr2lcDigits φ' = sr2lcDigits φ0 := by
    rintro F rfl φ0; exact ⟨φ0, rfl, rfl, rfl⟩
  exact key _ (sr2lakFam_pos geo η N es inst π rd hR hJ) φ

set_option maxHeartbeats 8000000 in
/-- **The top at the affine family.** `hprep` is the prep `Meets` at the datum labelling (from `sr2lakat15_prep_meets`). -/
theorem sr2lakat16_top {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} {η : ℚ}
    {lim : Limits} {P : Program} {p d : ℕ} (x : Sr2lake3sTopIx)
    {m np : ℕ} (hp : P[p]? = some (sr2lake3sTopBody x m np))
    (hsel : P[x.sel]? = some sr2lkrcSelBody) (hpc : P[x.pcore]? = some (sr2lkrtCoreBody x.core))
    (hx : Sr2lkrtCoreAt P x.core) (hd : d + 7 < lim.depth) (hstd : Std lim)
    {numR numI numJ w nP : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    {N POOL SLOTS FR PH TUP PARB : ℕ} {es : List ℕ} (hm : es.length = m)
    {π : Fin numJ → Fin nP} {ξ : ℕ → ZMod (2 ^ w)}
    {BND Tp TC : ℕ}
    (hb : ∀ a, sr2stIn csr a → a < TUP) (hlr : Sr2lkrtLR csr)
    (hRB : PARB + np + 6 ≤ lim.space) (hTP : TUP ≤ PARB)
    (hwv : ((numR + numJ + numI + 2 ^ w : ℕ) : ℤ) ≤ lim.word ∧ 2 * ((2 ^ w : ℕ) : ℤ) ≤ lim.word ∧
      ((numR * numJ : ℕ) : ℤ) ≤ lim.word ∧ ((numI * numJ : ℕ) : ℤ) ≤ lim.word ∧
      ((PARB + np + 6 : ℕ) : ℤ) ≤ lim.word)
    (hPre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS TUP)
    (φ : Fin (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).rad)
    (hpe : (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φ) ≤
      (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).peB)
    (hph : Sr2lcPhasesAt μ PH ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).frame φ).nCls ξ)
    (hPH : PH + ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).frame φ).nCls ≤ TUP)
    (hBND : TUP + 1 ≤ BND) (hTUPs : TUP < lim.space)
    (hlayOK : Sr2lagLayOK ((sr2laktrRc S L n).lay η N es) ((sr2laktrRc S L n).M η N es))
    (hgoodInj : ∀ (hR : 0 < numR) (hJ : 0 < numJ),
      Sr2lakaGoodInj (sr2laktrRc S L n) η N es inst π (Sr2lcRd.ofCsr csr) hR hJ)
    (hprep : ∀ (hR : 0 < numR) (hJ : 0 < numJ)
      (φ' : Fin ((sr2lagGeoMap (sr2laktrRc S L n)).fd η N es inst π (Sr2lcRd.ofCsr csr) hR hJ).nd →
        Fin ((sr2lagGeoMap (sr2laktrRc S L n)).fd η N es inst π (Sr2lcRd.ofCsr csr) hR hJ).rad),
      sr2lcDigits φ' = sr2lcDigits φ →
      Meets lim P x.prep (d + 1) (sr2lake3sArgs csr N nP POOL SLOTS FR PH TUP es PARB) μ Tp
        (fun _ μ' => Sr2lake3sPost lim csr π
          ((((sr2lagGeoMap (sr2laktrRc S L n)).fd η N es inst π (Sr2lcRd.ofCsr csr) hR hJ).dat φ').frame π)
          ((((sr2lagGeoMap (sr2laktrRc S L n)).fd η N es inst π (Sr2lcRd.ofCsr csr) hR hJ).dat φ').lab)
          μ' TUP (PARB + np) BND TC)) :
    Meets lim P p d (sr2lake3sArgs csr N nP POOL SLOTS FR PH TUP es PARB) μ
      (sr2lake3sTopT m Tp TC) fun res μ' => ∃ TEND : ℕ, res = (TEND : ℤ) ∧ TUP ≤ TEND ∧
        TEND ≤ BND ∧ Sr2TupMemLoc μ' TUP TEND
          ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).tups φ ξ) ∧ ∀ a < TUP, μ' a = μ a := by
  refine sr2lake3s_top_meets (π := π) (ξ := ξ) x hp hsel hpc hx hd hstd csr hm hb hlr hRB hTP hwv ?_ ?_
  · intro h
    exact ⟨sr2lakat16_tups_deg (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π _ h φ ξ, hBND, hTUPs⟩
  · intro hR hJ
    obtain ⟨φ', htups, hfr, hdig⟩ :=
      sr2lakat16_tups_pos (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π (Sr2lcRd.ofCsr csr) hR hJ φ ξ
    have hpe' : ((sr2lagGeoMap (sr2laktrRc S L n)).fd η N es inst π (Sr2lcRd.ofCsr csr) hR hJ).pe
        (sr2lcDigits φ') ≤
        ((sr2lagGeoMap (sr2laktrRc S L n)).fd η N es inst π (Sr2lcRd.ofCsr csr) hR hJ).peB := by
      rw [hdig]
      have := hpe
      have e := sr2lakFam_pos (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π (Sr2lcRd.ofCsr csr) hR hJ
      change (sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π (Sr2lcRd.ofCsr csr)).pe _ ≤
        (sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π (Sr2lcRd.ofCsr csr)).peB at this
      generalize sr2lcDigits φ = ds at this ⊢
      rw [e] at this
      exact this
    have hrk : ∀ P' : Fin numR × Fin nP,
        sr2lagRankB φ' (sr2lagCB φ' (sr2lagU φ' P'.1.val P'.2.val) (sr2lagV φ' P'.1.val P'.2.val)) <
          sr2lagRKr ((sr2laktrRc S L n).lay η N es) :=
      fun _ => sr2lag_rankB_lt hlayOK φ' (hgoodInj hR hJ φ' hpe').1 _ _
    obtain ⟨hl, hrp⟩ := sr2lakog_lab (sr2laktrRc S L n) hR hJ hlayOK
      (fun φ'' _ _ => sr2lag_rankB_lt hlayOK φ'' (hgoodInj hR hJ φ'' ‹_›).1 _ _) hPre.pool.2.1 φ' hpe'
    refine ⟨((sr2lagGeoMap (sr2laktrRc S L n)).fd η N es inst π (Sr2lcRd.ofCsr csr) hR hJ).dat φ' |>.frame π,
      ((sr2lagGeoMap (sr2laktrRc S L n)).fd η N es inst π (Sr2lcRd.ofCsr csr) hR hJ).dat φ' |>.lab,
      htups, hl, hrp, ?_, ?_, hprep hR hJ φ' hdig⟩
    · rw [← hfr]; exact hph
    · rw [← hfr]; exact hPH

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
# AT12b: AT13c `sr2lakat13_prep_ends` with `htl` also given the pro-post facts (needed: `fin <= PB` uses `RE2`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 16000000 in
theorem sr2lakat12_prep_ends {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} {η : ℚ} {lim : Limits} {P : Program} {d : ℕ} (x : Sr2lakat4bIx)
    (hcp : P[x.iCp]? = some sr2lcmECopyBody)
    (hp17 : P[x.iP17]? = some (sr2lnkrexBody 2 1 x.iDiv x.iPow x.iLog sr2lake6P17E))
    (hdiv : P[x.iDiv]? = some srDivNatBody) (hpow : P[x.iPow]? = some paPow2Body)
    (hlog : P[x.iLog]? = some srLog2Body)
    {N numR numI numJ w nP POOL SLOTS FR PH TUP PARB : ℕ} {es : List ℕ} (hm : es.length = x.m)
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    {lay : Sr2lakLay} {φ : Sr2lakDig lay} {RE : (ℕ → ℤ) → ℕ → ℕ → Prop}
    {RE2 : (ℕ → ℤ) → ℕ → ℕ → Prop} {G bE Tb EDG WB TLay TRel TEd EB EC : ℕ}
    (hG : sr2lkrwBnd x.cG x.dG (sr2lkrwPs N numR numI numJ w) = G)
    (hbE : sr2lkrwBnd x.cE x.dE (sr2lkrwPs N numR numI numJ w) = bE)
    (hbT : sr2lkrwBnd x.cT x.dT (sr2lkrwPs N numR numI numJ w) = Tb)
    (hEDG : EDG + bE = PARB)
    (hlabS : 0 < lay.labS) (hlabT : 0 < lay.labT)
    (hlen : (sr2lakqLay lay).length ≤ G) (hnpG : x.np + 1 ≤ G)
    (hrelG : sr2lagNTb lay * sr2lake4WT lay + sr2lake4WT lay ≤ G)
    (hA6 : TUP + 3 * G + 48 + 3 * bE ≤ PARB) (hnbp : L.nb ≤ x.np) (hnp : 4 ≤ x.np)
    (hPS : PARB + x.np + 8 + Tb + sr2lake6P17D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 ≤ lim.depth)
    (hWB : PARB + x.np + 8 + Tb + G + numR + numJ + nP + 2 ^ lay.UT + 2 ^ lay.US + 17 ^ lay.dX + 17 ^ lay.dZ + lay.dX + lay.dZ + lay.labS + lay.labT +
      lay.US + lay.OS + lay.FS + lay.UT + lay.OT + lay.FT + sr2lagNTb lay +
      2 ^ (lay.UT + lay.OT + lay.FT) * lay.labT + 2 ^ (lay.US + lay.OS + lay.FS) * lay.labS + 100 ≤ WB)
    (hWn : (WB : ℤ) ≤ lim.word)
    (hWG : (((x.cG + 1) * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ (x.dG + 1) : ℕ) : ℤ) ≤ lim.word)
    (hWE : (((x.cE + 1) * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ (x.dE + 1) : ℕ) : ℤ) ≤ lim.word)
    (hWT : (((x.cT + 1) * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ (x.dT + 1) : ℕ) : ℤ) ≤ lim.word)
    (hη : 0 < η)
    (QL : Sr2lake0LayW S L n)
    (hcodeL : ∀ j < (QL.code η x.iLay).length, P[x.iLay + j]? = (QL.code η x.iLay)[j]?)
    {relCode : ℕ → List Stmt} {relNeed : List ℕ → Need} {TR : ℕ → List ℕ → ℕ}
    (hRelS : Sr2lake4RelSpec S L n η relCode relNeed TR) (hcodeR : Sr2lakptCode relCode P x.iRel)
    {needC : List ℕ → Need} {Ted : ℕ → List ℕ → ℕ} {N0 : ℕ}
    (hE : Sr2lake2WEdges S L n η P x.iEd x.np x.cE x.dE (sr2lake0Par L n η) needC Ted N0)
    (hN0 : N0 ≤ N) (hlay : lay = sr2lakLay L n η N es) (hnpx : x.np = sr2lake0Np L)
    (hTL : TLay = QL.T η N es) (hTR : TRel = TR N es) (hTE : TEd = Ted N es)
    {π : Fin numJ → Fin nP}
    (hPre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS TUP)
    (φf : Fin (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).rad)
    (hpe : (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φf) ≤
      (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).peB)
    (hdigf : Sr2lcDigitsAt μ FR (sr2lcDigits φf))
    (hFRnd : FR + (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ TUP)
    (hdigs : sr2lcDigits φ = sr2lcDigits φf)
    (hRE : RE = fun μ' CLS END => Sr2lcEdgesLoc μ' EDG CLS L.nb END inst
      ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
      ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).frame φf)
      ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).etup φf)
      (((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).tups φf sr2lcξ0).map
        fun c => (c.pop, c.sig)))
    (hRE2 : RE2 = fun μ' E C => Sr2lcEdgesAt μ' E C L.nb inst
      ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
      ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).frame φf)
      ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).etup φf)
      (((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).tups φf sr2lcξ0).map
        fun c => (c.pop, c.sig)))
    (hcap : ∀ μ' CLS END, RE μ' CLS END → ∀ nE nC : ℕ, μ' EDG = (nE : ℤ) → μ' CLS = (nC : ℤ) →
      1 + 5 * nE ≤ EB ∧ 1 + (1 + L.nb) * nC ≤ EC)
    (hseg : Seg μ PARB (sr2lake0Par L n η N es))
    -- the sentinel fact, a per-value fact (discharged by the package choice `PARB = TUP + bnd`)
    (hSent : TUP + 2 ^ (w + 1) ≤ PARB)
    (hokL : (QL.need η [N]).Ok { lim with space := PARB } (TUP + G + G) (d + 1))
    (hokR : (relNeed [N, numR, numI, numJ, 2 ^ w]).Ok { lim with space := PARB } (TUP + G + G) (d + 1))
    (hokE : (needC (sr2lkrwPs N numR numI numJ w)).Ok lim (PARB + x.np) (d + 1))
    {nV nJ pg pq1 pq2 pq3 : ℕ} {Tg : ℕ → ℕ → ℕ} {Qg : ℕ → ℕ → ℤ → (ℕ → ℤ) → Prop} {Tgb : ℕ}
    (hq1 : P[pq1]? = some (sr2lakat9Pq (v 59))) (hq2 : P[pq2]? = some (sr2lakat9Pq (v 64)))
    (hq3 : P[pq3]? = some (sr2lakat9Pq (M (v 49 +' v 31))))
    (hpgm : ∀ (nE nC cc : ℕ) (μ1 : ℕ → ℤ), (1 + L.nb) * nC = cc →
      μ1 (TUP + 3 * G + 48) = (nE : ℤ) → μ1 (TUP + 3 * G + 48 + (1 + 5 * nE)) = (nC : ℤ) →
      RE2 μ1 (TUP + 3 * G + 48) (TUP + 3 * G + 48 + (1 + 5 * nE)) →
      TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc) ≤ EDG →
      Seg μ1 (TUP + G) (sr2lakqLay lay) → Sr2lake4RelAt μ1 (TUP + G + G) φ →
      (∀ a < TUP, μ1 a = μ a) →
      Meets lim P pg (d + 1) (sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).args μ1 (Tg nE nC) (Qg nE nC))
    (hTg : ∀ nE nC, Tg nE nC ≤ Tgb)
    (hQ : ∀ nE nC cc r μ', (1 + L.nb) * nC = cc → Qg nE nC r μ' →
      r = ((sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).fin : ℤ) ∧ μ' ((sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).g.A0 + (sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).g.NTb) = ((sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).g.nT : ℤ) ∧
      μ' (sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).EDG = (nE : ℤ) ∧ μ' ((sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).PV + (sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).g.nT) = (nV : ℤ) ∧
      μ' ((sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).PJ + (sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).g.nT) = (nJ : ℤ))
    (htl : ∀ (nE nC cc : ℕ) (μ1 : ℕ → ℤ), (1 + L.nb) * nC = cc →
      μ1 (TUP + 3 * G + 48) = (nE : ℤ) → μ1 (TUP + 3 * G + 48 + (1 + 5 * nE)) = (nC : ℤ) →
      RE2 μ1 (TUP + 3 * G + 48) (TUP + 3 * G + 48 + (1 + 5 * nE)) →
      TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc) ≤ EDG →
      Seg μ1 (TUP + G) (sr2lakqLay lay) → Sr2lake4RelAt μ1 (TUP + G + G) φ →
      (∀ a < TUP, μ1 a = μ a) →
      Sr2lakat11TailH lim PARB x.np (sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc)) :
    Ends lim P d (sr2lakat6Pro x L.nb ;; sr2lakat9Tail x.m x.np L.nb pg pq1 pq2 pq3)
      ⟨frame (sr2lake3sArgs csr N nP POOL SLOTS FR PH TUP es PARB), μ⟩
      ((sr2lakat4bT x TLay TRel TEd lay.dX lay.dZ (lay.UT + lay.OT + lay.FT)
        (lay.US + lay.OS + lay.FS) lay.UT lay.US
        (srDivNatSteps numR (2 ^ (lay.UT + lay.OT + lay.FT) * lay.labT))
        (srDivNatSteps nP (2 ^ (lay.US + lay.OS + lay.FS) * lay.labS)) (srDivNatSteps numJ nP) +
        (16 * EB + 16 * EC + 12 * x.dT + 200)) + (Tgb + 1500))
      (fun σ => ∃ nE nC cc : ℕ, (1 + L.nb) * nC = cc ∧
        TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc) ≤ EDG ∧
        ∃ μ', Qg nE nC ((sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).fin : ℤ) μ' ∧
        σ.mem (PARB + x.np) = (nE : ℤ) ∧ σ.mem (PARB + x.np + 1) = ((sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).E9 : ℤ) ∧
        σ.mem (PARB + x.np + 2) = ((sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).fin : ℤ) ∧
        σ.mem (PARB + x.np + 3) = μ' ((sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).SB + (sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).g.nT) ∧
        σ.mem (PARB + x.np + 4) = ((sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).g.nT : ℤ) ∧ σ.mem (PARB + x.np + 5) = ((sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).TTA : ℤ) ∧
        ∀ a, (a < PARB + x.np ∨ PARB + x.np + 6 ≤ a) → σ.mem a = μ' a) := by
  have h6 := sr2lakat13_pro_meets (PH := PH) x hcp hp17 hdiv hpow hlog hm csr hG hbE hbT hEDG hlabS hlabT hlen hnpG
    hrelG hA6 hnbp hnp hPS hsw hd hWB hWn hWG hWE hWT hη QL hcodeL hRelS hcodeR hE hN0 hlay hnpx hTL hTR
    hTE hPre φf hpe hdigf hFRnd hdigs hRE hRE2 hcap hseg hSent hokL hokR hokE
  have hfP : frame (sr2lake3sArgs csr N nP POOL SLOTS FR PH TUP es PARB) (17 + x.m) = (PARB : ℤ) := by
    have := (sr2lake3s_frame csr N nP POOL SLOTS FR PH TUP es PARB).2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hm] at this; exact this
  have hf1 : frame (sr2lake3sArgs csr N nP POOL SLOTS FR PH TUP es PARB) 1 = (numR : ℤ) := by
    simp [frame, sr2lake3sArgs, sr2lcArgs, sr2stCsrArgs]
  have hf3 : frame (sr2lake3sArgs csr N nP POOL SLOTS FR PH TUP es PARB) 3 = (numJ : ℤ) := by
    simp [frame, sr2lake3sArgs, sr2lcArgs, sr2stCsrArgs]
  have hf11 : frame (sr2lake3sArgs csr N nP POOL SLOTS FR PH TUP es PARB) 11 = (nP : ℤ) := by
    simp [frame, sr2lake3sArgs, sr2lcArgs, sr2stCsrArgs]
  have hf12 : frame (sr2lake3sArgs csr N nP POOL SLOTS FR PH TUP es PARB) 12 = (POOL : ℤ) := by
    simp [frame, sr2lake3sArgs, sr2lcArgs, sr2stCsrArgs]
  refine Ends.seq _ (Tgb + 1500) (h6.mono le_rfl ?_) le_rfl
  rintro ⟨loc1, μ1⟩ ⟨nE, nC, cc, hcc, hfr, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11,
    hb12, hb13, hb14, hb15, hb17, hb18, hb21, hb22, hb23, hb24, hb25, hb26, hb30, hb31, hb32, hb33, hb34,
    ⟨hb16, hmE, hmC, hRE2', hle⟩, hSeg, hRel, hlow⟩
  simp only at hfr hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15 hb16 hb17 hb18 hb21 hb22 hb23 hb24 hb25 hb26 hb30 hb31 hb32 hb33 hb34 hmE hmC hRE2' hSeg hRel hlow
  have hargs : (sr2lakat9Args x.m L.nb).map (·.val ⟨loc1, μ1⟩) =
      (sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).args := by
    have h1 : loc1 1 = (numR : ℤ) := by rw [hfr 1 (by omega)]; exact hf1
    have h3 : loc1 3 = (numJ : ℤ) := by rw [hfr 3 (by omega)]; exact hf3
    have h11 : loc1 11 = (nP : ℤ) := by rw [hfr 11 (by omega)]; exact hf11
    have h12 : loc1 12 = (POOL : ℤ) := by rw [hfr 12 (by omega)]; exact hf12
    simp [sr2lakat9Args, Expr.val, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14,
      hb15, hb16, hb23, hb24, hb25, hb26, hb30, hb31, hb32, hb33, hb34, h1, h3, h11, h12]
    have htw : (2 : ℤ) ^ (lay.UT + lay.OT + lay.FT) * (lay.labT : ℤ) = lay.tgtW := by
      unfold Sr2lakLay.tgtW; push_cast; rw [pow_add, pow_add]
    have hsw' : (2 : ℤ) ^ (lay.US + lay.OS + lay.FS) * (lay.labS : ℤ) = lay.srcW := by
      unfold Sr2lakLay.srcW; push_cast; rw [pow_add, pow_add]
    simp [htw, hsw', sr2lakat11PP, sr2lakat3PP, sr2lakat1GP, Sr2lakat3P.args, Sr2lakat3P.G, Sr2lakat3P.L,
      Sr2lakat1GP.args, Sr2lakat1GP.G, List.range_succ]

  obtain ⟨hsw', h9, hfin, hPB, hEDGs, hC2, hnb, hU, hZX, hS, hZ1, hZ2, hZ3, hRB, hPBR⟩ :=
    htl nE nC cc μ1 hcc hmE hmC hRE2' hle hSeg hRel hlow
  have hd' : d < lim.depth := by omega
  have hl1 : loc1 (17 + x.m) = (PARB : ℤ) := by rw [hfr (17 + x.m) (by omega)]; exact hfP
  have ht := sr2lakat9_tail (P := P) (d := d) (pg := pg) (pq1 := pq1) (pq2 := pq2) (pq3 := pq3)
    (m := x.m) (np := x.np) (PARB := PARB) (sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc)
    hq1 hq2 hq3 (hpgm nE nC cc μ1 hcc hmE hmC hRE2' hle hSeg hRel hlow) (fun r μ' h => hQ nE nC cc r μ' hcc h) hargs hl1 hb15 hb2 hb6
    hd' hsw' h9 hfin hPB hEDGs hC2 hnb hU hZX hS hZ1 hZ2 hZ3 hRB hPBR
  refine ht.mono (by have := hTg nE nC; omega) ?_
  rintro σ ⟨μ', hq, hrest⟩
  exact ⟨nE, nC, cc, hcc, hle, μ', hq, hrest⟩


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
# AT26b (copy of AT25b: `hFOK` replaced by the four facts `hetup hpopl hsigl hsigle`, `K0*(log2 N+1)` by `K`)
# AT12c (prep meets): AT13c `sr2lakat13_prep_ends` with `htl` also given the pro-post facts (needed: `fin <= PB` uses `RE2`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows

open Light


set_option maxHeartbeats 16000000 in
theorem sr2lakat26_prep_meets {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} {η : ℚ} {lim : Limits} {P : Program} {d : ℕ} (x : Sr2lakat4bIx)
    (hcp : P[x.iCp]? = some sr2lcmECopyBody)
    (hp17 : P[x.iP17]? = some (sr2lnkrexBody 2 1 x.iDiv x.iPow x.iLog sr2lake6P17E))
    (hdiv : P[x.iDiv]? = some srDivNatBody) (hpow : P[x.iPow]? = some paPow2Body)
    (hlog : P[x.iLog]? = some srLog2Body)
    {N numR numI numJ w nP POOL SLOTS FR PH TUP PARB : ℕ} {es : List ℕ} (hm : es.length = x.m)
    {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)
    {lay : Sr2lakLay} {φ : Sr2lakDig lay} {RE : (ℕ → ℤ) → ℕ → ℕ → Prop}
    {RE2 : (ℕ → ℤ) → ℕ → ℕ → Prop} {G bE Tb EDG WB TLay TRel TEd EB EC : ℕ}
    (hG : sr2lkrwBnd x.cG x.dG (sr2lkrwPs N numR numI numJ w) = G)
    (hbE : sr2lkrwBnd x.cE x.dE (sr2lkrwPs N numR numI numJ w) = bE)
    (hbT : sr2lkrwBnd x.cT x.dT (sr2lkrwPs N numR numI numJ w) = Tb)
    (hEDG : EDG + bE = PARB)
    (hlabS : 0 < lay.labS) (hlabT : 0 < lay.labT)
    (hlen : (sr2lakqLay lay).length ≤ G) (hnpG : x.np + 1 ≤ G)
    (hrelG : sr2lagNTb lay * sr2lake4WT lay + sr2lake4WT lay ≤ G)
    (hA6 : TUP + 3 * G + 48 + 3 * bE ≤ PARB) (hnbp : L.nb ≤ x.np) (hnp : 4 ≤ x.np)
    (hPS : PARB + x.np + 8 + Tb + sr2lake6P17D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 ≤ lim.depth)
    (hWB : PARB + x.np + 8 + Tb + G + numR + numJ + nP + 2 ^ lay.UT + 2 ^ lay.US + 17 ^ lay.dX + 17 ^ lay.dZ + lay.dX + lay.dZ + lay.labS + lay.labT +
      lay.US + lay.OS + lay.FS + lay.UT + lay.OT + lay.FT + sr2lagNTb lay +
      2 ^ (lay.UT + lay.OT + lay.FT) * lay.labT + 2 ^ (lay.US + lay.OS + lay.FS) * lay.labS + 100 ≤ WB)
    (hWn : (WB : ℤ) ≤ lim.word)
    (hWG : (((x.cG + 1) * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ (x.dG + 1) : ℕ) : ℤ) ≤ lim.word)
    (hWE : (((x.cE + 1) * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ (x.dE + 1) : ℕ) : ℤ) ≤ lim.word)
    (hWT : (((x.cT + 1) * sr2lkrwSum (sr2lkrwPs N numR numI numJ w) ^ (x.dT + 1) : ℕ) : ℤ) ≤ lim.word)
    (hη : 0 < η)
    (QL : Sr2lake0LayW S L n)
    (hcodeL : ∀ j < (QL.code η x.iLay).length, P[x.iLay + j]? = (QL.code η x.iLay)[j]?)
    {relCode : ℕ → List Stmt} {relNeed : List ℕ → Need} {TR : ℕ → List ℕ → ℕ}
    (hRelS : Sr2lake4RelSpec S L n η relCode relNeed TR) (hcodeR : Sr2lakptCode relCode P x.iRel)
    {needC : List ℕ → Need} {Ted : ℕ → List ℕ → ℕ} {N0 : ℕ}
    (hE : Sr2lake2WEdges S L n η P x.iEd x.np x.cE x.dE (sr2lake0Par L n η) needC Ted N0)
    (hN0 : N0 ≤ N) (hlay : lay = sr2lakLay L n η N es) (hnpx : x.np = sr2lake0Np L)
    (hTL : TLay = QL.T η N es) (hTR : TRel = TR N es) (hTE : TEd = Ted N es)
    {π : Fin numJ → Fin nP}
    (hPre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS TUP)
    (φf : Fin (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).nd →
      Fin (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).rad)
    (hpe : (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pe (sr2lcDigits φf) ≤
      (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).peB)
    (hdigf : Sr2lcDigitsAt μ FR (sr2lcDigits φf))
    (hFRnd : FR + (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).nd ≤ TUP)
    (hdigs : sr2lcDigits φ = sr2lcDigits φf)
    (hRE : RE = fun μ' CLS END => Sr2lcEdgesLoc μ' EDG CLS L.nb END inst
      ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
      ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).frame φf)
      ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).etup φf)
      (((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).tups φf sr2lcξ0).map
        fun c => (c.pop, c.sig)))
    (hRE2 : RE2 = fun μ' E C => Sr2lcEdgesAt μ' E C L.nb inst
      ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pv π)
      ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).frame φf)
      ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).etup φf)
      (((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).tups φf sr2lcξ0).map
        fun c => (c.pop, c.sig)))
    (hcap : ∀ μ' CLS END, RE μ' CLS END → ∀ nE nC : ℕ, μ' EDG = (nE : ℤ) → μ' CLS = (nC : ℤ) →
      1 + 5 * nE ≤ EB ∧ 1 + (1 + L.nb) * nC ≤ EC)
    (hseg : Seg μ PARB (sr2lake0Par L n η N es))
    -- the sentinel fact, a per-value fact (discharged by the package choice `PARB = TUP + bnd`)
    (hSent : TUP + 2 ^ (w + 1) ≤ PARB)
    (hokL : (QL.need η [N]).Ok { lim with space := PARB } (TUP + G + G) (d + 1))
    (hokR : (relNeed [N, numR, numI, numJ, 2 ^ w]).Ok { lim with space := PARB } (TUP + G + G) (d + 1))
    (hokE : (needC (sr2lkrwPs N numR numI numJ w)).Ok lim (PARB + x.np) (d + 1))
    {nV nJ pg pq1 pq2 pq3 : ℕ} {Tgb S' : ℕ}
    (hq1 : P[pq1]? = some (sr2lakat9Pq (v 59))) (hq2 : P[pq2]? = some (sr2lakat9Pq (v 64)))
    (hq3 : P[pq3]? = some (sr2lakat9Pq (M (v 49 +' v 31))))
    (hS' : S' ≤ lim.space) (hdg : d + 6 ≤ lim.depth) (hR0 : 0 < numR) (hJ0 : 0 < numJ)
    (hnVe : nV = sr2lake3vPS (sr2lagLab φ π ⟨0, hR0⟩ ⟨0, hJ0⟩).cR (sr2lakat1NT φ))
    (hnJe : nJ = sr2lake3vPS (sr2lagLab φ π ⟨0, hR0⟩ ⟨0, hJ0⟩).cJ (sr2lakat1NT φ))
    (hToff : sr2lake4Toff φ (sr2lagNTb lay) ≤
      (((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).tups φf sr2lcξ0).map
        fun c => (c.pop, c.sig)).length)
    {K Cn : ℕ}
    (hetup : ∀ x ∈ sr2lcEdges inst ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).pv π) ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).frame φf), (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).etup φf x < ((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).tups φf sr2lcξ0).length)
    (hpopl : ∀ c ∈ (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).tups φf sr2lcξ0, c.pop < L.np)
    (hsigl : ∀ c ∈ (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).tups φf sr2lcξ0, c.sig.length = L.nb)
    (hsigle : ∀ c ∈ (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).tups φf sr2lcξ0, ∀ σ ∈ c.sig, σ ≤ K)
    (hEC : ∀ (nE nC : ℕ) (μ1 : ℕ → ℤ), μ1 (TUP + 3 * G + 48) = (nE : ℤ) → μ1 (TUP + 3 * G + 48 + (1 + 5 * nE)) = (nC : ℤ) →
      RE2 μ1 (TUP + 3 * G + 48) (TUP + 3 * G + 48 + (1 + 5 * nE)) → nE ≤ Cn)
    -- the group data (package-level): for every pro post and LINKED edge/class data
    (hGr : ∀ (nE nC cc : ℕ) (μ1 : ℕ → ℤ) (ed : ℕ → ℕ → ℕ) (pop : ℕ → ℕ) (sg : ℕ → ℕ → ℕ),
      (1 + L.nb) * nC = cc →
      μ1 (TUP + 3 * G + 48) = (nE : ℤ) → μ1 (TUP + 3 * G + 48 + (1 + 5 * nE)) = (nC : ℤ) →
      RE2 μ1 (TUP + 3 * G + 48) (TUP + 3 * G + 48 + (1 + 5 * nE)) →
      TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc) ≤ EDG →
      Seg μ1 (TUP + G) (sr2lakqLay lay) → Sr2lake4RelAt μ1 (TUP + G + G) φ →
      (∀ a < TUP, μ1 a = μ a) →
      (∀ q < nE, ∀ t < 5, μ1 (TUP + 3 * G + 48 + 1 + 5 * q + t) = (ed q t : ℤ)) →
      (∀ τ < nC, μ1 (TUP + 3 * G + 48 + (1 + 5 * nE) + 1 + (1 + L.nb) * τ) = (pop τ : ℤ)) →
      (∀ τ < nC, ∀ r < L.nb, μ1 (TUP + 3 * G + 48 + (1 + 5 * nE) + 1 + (1 + L.nb) * τ + 1 + r) = (sg τ r : ℤ)) →
      (∀ q < nE, ed q 0 < numR ∧ ed q 1 < numJ ∧ ed q 2 < numR ∧ ed q 3 < (sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).nPv ∧ ed q 4 < nC) →
      (∀ τ < nC, pop τ < L.np) → (∀ τ < nC, ∀ r < L.nb, sg τ r ≤ K) → nE ≤ Cn →
      Nonempty (Sr2lakat12GD { lim with space := S' } P pg φ π ⟨0, hR0⟩ ⟨0, hJ0⟩ ed pop sg
        (sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc) Tgb))
    (hTbE : Tb ≤ bE)
    (hfinT : ∀ (nE nC cc : ℕ) (μ1 : ℕ → ℤ), (1 + L.nb) * nC = cc →
      μ1 (TUP + 3 * G + 48) = (nE : ℤ) → μ1 (TUP + 3 * G + 48 + (1 + 5 * nE)) = (nC : ℤ) →
      RE2 μ1 (TUP + 3 * G + 48) (TUP + 3 * G + 48 + (1 + 5 * nE)) →
      TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc) ≤ EDG →
      (sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).fin ≤
        (sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).g.PB)
    (hWd : ((1 + L.nb : ℕ) : ℤ) ≤ lim.word ∧
      ((2 ^ lay.UT * (numR / lay.tgtW + 1) : ℕ) : ℤ) ≤ lim.word ∧
      ((17 ^ lay.dZ * 17 ^ lay.dX : ℕ) : ℤ) ≤ lim.word ∧
      ((2 ^ lay.US * (nP / lay.srcW + 1) : ℕ) : ℤ) ≤ lim.word ∧
      ((17 ^ lay.dZ * 17 ^ lay.dX * lay.labT : ℕ) : ℤ) ≤ lim.word ∧
      ((17 ^ lay.dZ * 17 ^ lay.dX * lay.labT * lay.labS : ℕ) : ℤ) ≤ lim.word ∧
      ((17 ^ lay.dZ * 17 ^ lay.dX * lay.labT * lay.labS * lay.labT : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d (sr2lakat6Pro x L.nb ;; sr2lakat9Tail x.m x.np L.nb pg pq1 pq2 pq3)
      ⟨frame (sr2lake3sArgs csr N nP POOL SLOTS FR PH TUP es PARB), μ⟩
      ((sr2lakat4bT x TLay TRel TEd lay.dX lay.dZ (lay.UT + lay.OT + lay.FT)
        (lay.US + lay.OS + lay.FS) lay.UT lay.US
        (srDivNatSteps numR (2 ^ (lay.UT + lay.OT + lay.FT) * lay.labT))
        (srDivNatSteps nP (2 ^ (lay.US + lay.OS + lay.FS) * lay.labS)) (srDivNatSteps numJ nP) +
        (16 * EB + 16 * EC + 12 * x.dT + 200)) + (Tgb + 1500))
      (fun σ => ∃ nE nC cc : ℕ, (1 + L.nb) * nC = cc ∧
        TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc) ≤ EDG ∧
        ∃ μ', Sr2lakat12Qg15 φ π ⟨0, hR0⟩ ⟨0, hJ0⟩ RE2 TUP μ (sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc) ((sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).fin : ℤ) μ' ∧
        σ.mem (PARB + x.np) = (nE : ℤ) ∧ σ.mem (PARB + x.np + 1) = ((sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).E9 : ℤ) ∧
        σ.mem (PARB + x.np + 2) = ((sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).fin : ℤ) ∧
        σ.mem (PARB + x.np + 3) = μ' ((sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).SB + (sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).g.nT) ∧
        σ.mem (PARB + x.np + 4) = ((sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).g.nT : ℤ) ∧ σ.mem (PARB + x.np + 5) = ((sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).TTA : ℤ) ∧
        ∀ a, (a < PARB + x.np ∨ PARB + x.np + 6 ≤ a) → σ.mem a = μ' a)  := by
  have hpgm : ∀ (nE nC cc : ℕ) (μ1 : ℕ → ℤ), (1 + L.nb) * nC = cc →
      μ1 (TUP + 3 * G + 48) = (nE : ℤ) → μ1 (TUP + 3 * G + 48 + (1 + 5 * nE)) = (nC : ℤ) →
      RE2 μ1 (TUP + 3 * G + 48) (TUP + 3 * G + 48 + (1 + 5 * nE)) →
      TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc) ≤ EDG →
      Seg μ1 (TUP + G) (sr2lakqLay lay) → Sr2lake4RelAt μ1 (TUP + G + G) φ →
      (∀ a < TUP, μ1 a = μ a) →
      Meets lim P pg (d + 1) (sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).args μ1
        ((fun _ _ => Tgb) nE nC) ((fun nE nC => Sr2lakat12Qg15 φ π ⟨0, hR0⟩ ⟨0, hJ0⟩ RE2 TUP μ
          (sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE ((1 + L.nb) * nC))) nE nC) := by
    intro nE nC cc μ1 hcc hmE hmC hRE2' hle hSeg hRel hlow
    subst hcc
    have hE2 := hRE2'
    rw [hRE2] at hE2
    obtain ⟨hnC, ed, pop, sg, hed0, hpop0, hsg0, hedb, hpopb, hsgb⟩ :=
      sr2lakat25_extract (np := L.np) (K := K) hE2 hmE hmC
        (fun x hx => by simpa using hetup x hx)
        (fun c hc => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
          exact hpopl t ht)
        (fun c hc => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hc
          exact ⟨hsigl t ht, hsigle t ht⟩)
    obtain ⟨Gd⟩ := hGr nE nC _ μ1 ed pop sg rfl hmE hmC hRE2' hle hSeg hRel hlow hed0 hpop0 hsg0 hedb hpopb hsgb
      (hEC nE nC μ1 hmE hmC hRE2')
    have hclsl : ((1 + L.nb) * nC) = (1 + L.nb) * (((sr2lake2Fam S L n η N es inst π (Sr2lcRd.ofCsr csr)).tups φf sr2lcξ0).map
        fun c => (c.pop, c.sig)).length := by rw [← hnC]
    have hT : sr2lake4Toff φ (sr2lagNTb lay) ≤ nC := hnC ▸ hToff
    have key := sr2lakat12_grp15 (lim := { lim with space := S' }) (P := P) (pg := pg) (d := d + 1) φ π
      ⟨0, hR0⟩ ⟨0, hJ0⟩ rfl rfl Gd (by show d + 1 + 5 ≤ lim.depth; clear * - hdg; omega) hRel hmE hnVe hnJe
      (RE2 := RE2) (TUP := TUP) (μ := μ)
      (fun μb hb => by
        rw [hRE2]
        exact sr2lakat12_edges_congr (A := TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + (1 + L.nb) * nC)) hE2 hmE (by clear * -; omega)
          (by rw [← hclsl]; exact le_of_eq (by ring)) (fun a h1 h2 => hb a h1 h2))
      (Nat.add_le_add_left (by norm_num) _) (Nat.le_add_right _ _) hlow hed0
      (fun j hj => by
        rw [hlow (POOL + j) (lt_of_lt_of_le (Nat.add_lt_add_left hj _) hPre.pool_below)]
        exact hPre.pool.1 ⟨j, hj⟩)
      (fun τ hτ => hpop0 τ (lt_of_lt_of_le hτ hT))
      (fun τ hτ r hr => hsg0 τ (lt_of_lt_of_le hτ hT) r hr)
    exact (sr2lvkpae_restrict hS' key).mono le_rfl (fun r μ' h => h.1)
  have hQ : ∀ nE nC cc r μ', (1 + L.nb) * nC = cc → Sr2lakat12Qg15 φ π ⟨0, hR0⟩ ⟨0, hJ0⟩ RE2 TUP μ
      (sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE ((1 + L.nb) * nC)) r μ' →
      r = ((sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).fin : ℤ) ∧
      μ' ((sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).g.A0 + (sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).g.NTb) = ((sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).g.nT : ℤ) ∧
      μ' (sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).EDG = (nE : ℤ) ∧ μ' ((sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).PV + (sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).g.nT) = (nV : ℤ) ∧
      μ' ((sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).PJ + (sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc).g.nT) = (nJ : ℤ) := by
    intro nE nC cc r μ' hcc h
    subst hcc
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  have htl : ∀ (nE nC cc : ℕ) (μ1 : ℕ → ℤ), (1 + L.nb) * nC = cc →
      μ1 (TUP + 3 * G + 48) = (nE : ℤ) → μ1 (TUP + 3 * G + 48 + (1 + 5 * nE)) = (nC : ℤ) →
      RE2 μ1 (TUP + 3 * G + 48) (TUP + 3 * G + 48 + (1 + 5 * nE)) →
      TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc) ≤ EDG →
      Seg μ1 (TUP + G) (sr2lakqLay lay) → Sr2lake4RelAt μ1 (TUP + G + G) φ →
      (∀ a < TUP, μ1 a = μ a) →
      Sr2lakat11TailH lim PARB x.np (sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE cc) := by
    intro nE nC cc μ1 hcc hmE hmC hRE2' hle hSeg hRel hlow
    have hfin := hfinT nE nC cc μ1 hcc hmE hmC hRE2' hle
    obtain ⟨hw1, hw2, hw3, hw4, hw5, hw6, hw7⟩ := hWd
    have hspw : ∀ k : ℕ, k ≤ lim.space → (k : ℤ) ≤ lim.word := fun k hk => le_trans (by exact_mod_cast hk) hsw
    refine ⟨hsw, ?_, hfin, ?_, ?_, ?_, hw1, hw2, hw3, hw4, hw5, hw6, hw7, ?_, ?_⟩
    · clear * - hPS hnp; omega
    · show TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc) + Tb ≤ lim.space
      clear * - hPS hle hEDG hTbE; omega
    · show TUP + 3 * G + 48 < lim.space
      clear * - hPS hle hEDG hTbE; omega
    · apply hspw
      show TUP + 3 * G + 48 + (1 + 5 * nE) + 2 ≤ lim.space
      clear * - hPS hle hEDG hTbE; omega
    · clear * - hPS; omega
    · show TUP + 3 * G + 48 + (1 + 5 * nE) + (1 + cc) + Tb ≤ PARB + x.np
      clear * - hPS hle hEDG hTbE; omega
  refine ((sr2lakat12_prep_ends (Tg := fun _ _ => Tgb) (Qg := fun nE nC => Sr2lakat12Qg15 φ π ⟨0, hR0⟩ ⟨0, hJ0⟩ RE2 TUP μ (sr2lakat11PP φ TUP G Tb POOL L.nb numR numJ nP nV nJ nE ((1 + L.nb) * nC))) (Tgb := Tgb) x (hcp := hcp) (hp17 := hp17) (hdiv := hdiv) (hpow := hpow) (hlog := hlog) (hm := hm) (csr := csr) (hG := hG) (hbE := hbE) (hbT := hbT) (hEDG := hEDG) (hlabS := hlabS) (hlabT := hlabT) (hlen := hlen) (hnpG := hnpG) (hrelG := hrelG) (hA6 := hA6) (hnbp := hnbp) (hnp := hnp) (hPS := hPS) (hsw := hsw) (hd := hd) (hWB := hWB) (hWn := hWn) (hWG := hWG) (hWE := hWE) (hWT := hWT) (hη := hη) (QL := QL) (hcodeL := hcodeL) (hRelS := hRelS) (hcodeR := hcodeR) (hE := hE) (hN0 := hN0) (hlay := hlay) (hnpx := hnpx) (hTL := hTL) (hTR := hTR) (hTE := hTE) (hPre := hPre) (φf := φf) (hpe := hpe) (hdigf := hdigf) (hFRnd := hFRnd) (hdigs := hdigs) (hRE := hRE) (hRE2 := hRE2) (hcap := hcap) (hseg := hseg) (hSent := hSent) (hokL := hokL) (hokR := hokR) (hokE := hokE) (hq1 := hq1) (hq2 := hq2) (hq3 := hq3) (hpgm := hpgm) (hTg := fun _ _ => le_rfl) (hQ := hQ) (htl := htl))).mono le_rfl ?_
  rintro σ ⟨nE, nC, cc, hcc, hle, μ', hq, hrest⟩
  subst hcc
  exact ⟨nE, nC, _, rfl, hle, μ', hq, hrest⟩

end APSPResearch.Modular.SharedRows

end
end
